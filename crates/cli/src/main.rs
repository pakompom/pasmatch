mod cli;
use anyhow::Result;
use std::path::Path;

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().collect();
    if args.get(1).map(String::as_str) == Some("worker-serve") && args.len() == 4 {
        return pasmatch_tools::worker::serve(pasmatch::compiler::worker::Toolchain::load(
            Path::new(&args[2]),
            Some(&args[3]),
        )?);
    }
    let status = cli::run(&std::env::current_dir()?, &args[1..])?;
    std::process::exit(status);
}
