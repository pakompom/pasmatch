"""Portable TPF0/resource serialization regressions (no game binary needed)."""
import importlib.util
from pathlib import Path
import struct
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / 'adapters/resources/dfm.py'
SPEC = importlib.util.spec_from_file_location('dfm_exporter', SCRIPT)
dfm = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(dfm)


def component(name='Form1', cls='TForm', props=None, children=None, flags=0, position=None):
    return dict(class_name=cls, name=name, properties=props or [], children=children or [],
                flags=flags, prefix=bool(flags), position=position)


class DfmTests(unittest.TestCase):
    def test_complete_memory_image_keeps_resource_bytes_beyond_stale_sections(self):
        data = bytearray(0x3000)
        struct.pack_into('<I', data, 0x3c, 0x80)
        data[0x80:0x84] = b'PE\0\0'
        struct.pack_into('<HH', data, 0x84, 0x14c, 1)
        struct.pack_into('<H', data, 0x94, 224)
        struct.pack_into('<H', data, 0x98, 0x10b)
        struct.pack_into('<I', data, 0xb4, 0x400000)
        struct.pack_into('<I', data, 0xb8, 0x1000)
        struct.pack_into('<II', data, 0xd0, len(data), 0x200)
        data[0x178:0x180] = b'.rsrc\0\0\0'
        struct.pack_into('<IIII', data, 0x180, 0x100, 0x1000, 0x100, 0x1000)
        data[0x1800:0x1804] = b'TPF0'
        image = dfm.PE(data)
        self.assertTrue(image.memory_dump)
        self.assertEqual(image.read(0x401800, 4), b'TPF0')
        with self.assertRaises(dfm.DecodeError):
            image.read(0x402fff, 2)
        for invalid in [data[:-1], bytearray(data)]:
            if len(invalid) == len(data):
                struct.pack_into('<I', invalid, 0x18c, 0x200)
            strict = dfm.PE(invalid)
            self.assertFalse(strict.memory_dump)
            with self.assertRaises(dfm.DecodeError):
                strict.read(0x401800, 4)

    def test_binary_images_ansi_and_nested_collections_roundtrip(self):
        pixels = bytes(range(256)) * 3
        form = component(props=[
            ('Caption', (6, 'Генерал'.encode('cp1251'))),
            ('Items', (1, [(6, b'one'), (6, b'two')])),
            ('Glyph.Data', (10, pixels)),
            ('Options', (11, [b'alpha', b'beta'])),
            ('Series', (14, [(None, [('Value', (4, 100000))]),
                            ((2, 3), [('Title', (12, b'long text'))])])),
        ], children=[component('Panel1', 'TPanel', [('Visible', (8, None))],
                               flags=3, position=(2, 4))])
        raw = dfm.encode(form)
        parsed = dfm.parse(raw)
        self.assertEqual(dfm.encode(parsed), raw)
        self.assertEqual(parsed, form)
        text = '\n'.join(dfm.render(parsed))
        self.assertIn("Caption = 'Генерал'", text)
        self.assertIn('inherited Panel1: TPanel [4]', text)
        self.assertIn('item [3]', text)
        self.assertIn(pixels[:32].hex().upper(), text)
        self.assertEqual(text.encode('cp1251').decode('cp1251'), text)

    def test_every_delphi_value_encoding_is_preserved(self):
        tags = [
            (0, None), (1, []), (2, -128), (3, -32000), (4, -2000000000),
            (5, struct.pack('<QH', (1 << 63) + 1, 0x3fff)),
            (6, b'a'), (7, b'clWindow'), (8, None), (9, None), (10, b'\0\xff'),
            (11, []), (12, b'abc'), (13, None), (14, []),
            (15, struct.pack('<f', 0.5)), (16, struct.pack('<q', 1234567)),
            (17, struct.pack('<d', 45000.25)), (18, '東京'.encode('utf-16le')),
            (19, -(1 << 60)), (20, 'é'.encode('utf-8')), (21, struct.pack('<d', 1.125)),
        ]
        form = component(props=[('P' + str(i), v) for i, v in enumerate(tags)])
        raw = dfm.encode(form)
        self.assertEqual(dfm.encode(dfm.parse(raw)), raw)
        text = '\n'.join(dfm.render(form))
        self.assertIn('1.000000000000000000108420', text)
        self.assertIn("P18 = #26481#20140", text)
        self.assertIn("P20 = #233", text)

    def test_truncated_and_malformed_streams_fail(self):
        raw = dfm.encode(component(props=[('Image.Data', (10, bytes(range(32))))]))
        for length in range(len(raw)):
            with self.subTest(length=length), self.assertRaises(dfm.DecodeError):
                dfm.parse(raw[:length])
        with self.assertRaisesRegex(dfm.DecodeError, 'Trailing'):
            dfm.parse(raw + b'\0')
        with self.assertRaisesRegex(dfm.DecodeError, 'Unknown TValueType'):
            dfm.parse(b'TPF0\x05TForm\x05Form1\x01P\xff\0\0')

    def test_zero_and_reserved_prefix_flags_are_preserved(self):
        # TReader.ReadPrefix retains all four low bits, including reserved bit8.
        # A text form can describe the known bits; the binary archive keeps all.
        for flag in (0xf0, 0xf8, 0xf9):
            raw = b'TPF0' + bytes([flag]) + b'\x05TForm\x05Form1\0\0'
            parsed = dfm.parse(raw)
            self.assertTrue(parsed['prefix'])
            self.assertEqual(parsed['flags'], flag & 15)
            self.assertEqual(dfm.encode(parsed), raw)
        self.assertTrue(dfm.render(dfm.parse(b'TPF0\xf9\x05TForm\x05Form1\0\0'))[0].startswith('inherited '))

    def test_res_entries_keep_names_language_and_padding(self):
        row = dict(kind=10, name='TFORM1', language=0x419, data=b'abc')
        raw = dfm.resource_entry(row)
        size, header = struct.unpack_from('<II', raw)
        self.assertEqual(size, 3)
        self.assertEqual(header % 4, 0)
        self.assertEqual(raw[header:header+size], b'abc')
        self.assertEqual(raw[-1], 0)
        self.assertIn('TFORM1'.encode('utf-16le'), raw[:header])
        self.assertEqual(struct.unpack_from('<H', raw, header-10)[0], 0x419)


if __name__ == '__main__':
    unittest.main()
