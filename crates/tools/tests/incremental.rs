use anyhow::Result;
use serde_json::json;
use std::{fs, path::PathBuf};

struct Fixture(PathBuf);
impl Fixture {
    fn new(name: &str) -> Result<Self> {
        let root = std::env::temp_dir().join(format!("{name}-{}", std::process::id()));
        if root.exists() {
            fs::remove_dir_all(&root)?;
        }
        fs::create_dir_all(root.join("source"))?;
        Ok(Self(root))
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
#[ignore = "requires the configured Delphi toolchain; compiles only, never executes the fixture"]
fn incremental_dcc_retries_preserve_valid_units_and_handle_reverts() -> Result<()> {
    use pasmatch::compiler::{build, worker};
    use pasmatch::native::image::Image;
    use std::{thread, time::Duration};

    struct Worker<'a> {
        toolchain: &'a worker::Toolchain,
        thread: Option<thread::JoinHandle<Result<()>>>,
    }
    impl Drop for Worker<'_> {
        fn drop(&mut self) {
            if let Some(thread) = self.thread.take() {
                let _ = self
                    .toolchain
                    .request("stop", json!({}), Duration::from_secs(5));
                let _ = thread.join();
            }
        }
    }

    let fixture = Fixture::new("dcc-incremental")?;
    let root = PathBuf::from(std::env::var_os("PASMATCH_TEST_PROJECT").ok_or_else(|| {
        anyhow::anyhow!("Set PASMATCH_TEST_PROJECT to a configured Delphi project")
    })?);
    let mut tc = worker::Toolchain::load(&root, None)?;
    // Project builds can require -B. Keep this test's flags and worker identity
    // together without changing the running project worker or its cache.
    tc.flags.retain(|flag| !flag.eq_ignore_ascii_case("-B"));
    tc.cache = fixture.0.clone();
    let owned = tc.clone();
    let mut server = Worker {
        toolchain: &tc,
        thread: Some(thread::spawn(move || pasmatch_tools::worker::serve(owned))),
    };
    while tc.status().is_none() {
        if server.thread.as_ref().unwrap().is_finished() {
            server
                .thread
                .take()
                .unwrap()
                .join()
                .map_err(|_| anyhow::anyhow!("Compiler worker panicked"))??;
            anyhow::bail!("Compiler worker stopped before accepting requests");
        }
        thread::sleep(Duration::from_millis(100));
    }
    let source = fixture.0.join("source/Retry.dpr");
    let directory = fixture.0.join("build");
    let provider = fixture.0.join("source/Provider.pas");
    let consumer = fixture.0.join("source/Consumer.pas");
    let provider_text = "unit Provider; interface function ReadValue: Integer; implementation function ReadValue: Integer; begin Result := 1; end; end.\n";
    let consumer_text = "unit Consumer; interface function ReadConsumer: Integer; implementation uses Provider; function ReadConsumer: Integer; begin Result := ReadValue; end; end.\n";
    fs::write(
        &source,
        "program Retry; uses Provider, Consumer; begin Writeln(ReadConsumer); end.\n",
    )?;
    fs::write(&provider, provider_text)?;
    fs::write(&consumer, consumer_text)?;
    let compile = || build::source(&tc, &source, &[], Some(&directory));
    let original = compile()?;
    assert_eq!(original.status, 0, "{}", original.output);
    let provider_dcu = fs::read(directory.join("Provider.dcu"))?;
    fs::write(
        &provider,
        provider_text.replace("Result := 1", "Result := 2"),
    )?;
    fs::write(
        &consumer,
        consumer_text.replace("Result := ReadValue", "Result := MissingIdentifier"),
    )?;
    let failed = compile()?;
    assert_eq!(failed.status, 1, "{}", failed.output);
    assert_ne!(fs::read(directory.join("Provider.dcu"))?, provider_dcu);
    let state: serde_json::Value =
        serde_json::from_slice(&fs::read(directory.join("Retry.compiler-state.json"))?)?;
    assert_eq!(state["result"]["rebuild"], false);
    // Revert immediately, including within Delphi's two-second timestamp window.
    fs::write(&provider, provider_text)?;
    fs::write(&consumer, consumer_text)?;
    let restored = compile()?;
    assert_eq!(restored.status, 0, "{}", restored.output);
    let state: serde_json::Value =
        serde_json::from_slice(&fs::read(directory.join("Retry.compiler-state.json"))?)?;
    assert_eq!(state["result"]["rebuild"], false);
    let code = |bytes| -> Result<Vec<u8>> {
        let image = Image::parse(bytes)?;
        let section = image.sections.iter().find(|s| s.flags & 0x20 != 0).unwrap();
        Ok(image
            .read_exact(section.address, section.virtual_size as usize)?
            .to_vec())
    };
    assert_eq!(code(original.image_data)?, code(restored.image_data)?);
    assert!(compile()?.reused);
    println!(
        "DCC32: initial {:.3}s; diagnostic {:.3}s; repaired {:.3}s",
        original.seconds, failed.seconds, restored.seconds
    );
    Ok(())
}
