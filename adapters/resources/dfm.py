#!/usr/bin/env python3
"""Export PE resource leaves and lossless Delphi TPF0 form streams.

No Windows runtime or third-party Python packages are required. ANSI bytes are
interpreted with the requested codepage. Original streams, field/method RTTI and
resource leaves remain separate evidence; missing RTTI is never synthesized.
"""
from __future__ import annotations
import argparse
import decimal
import hashlib
import json
from pathlib import Path
import struct


class DecodeError(ValueError):
    pass


class Reader:
    def __init__(self, data: bytes, codepage: str):
        self.data, self.pos, self.codepage = data, 0, codepage

    def read(self, n):
        if n < 0 or self.pos + n > len(self.data):
            raise DecodeError(f"Truncated stream at {self.pos:#x}, need {n} bytes")
        result = self.data[self.pos:self.pos+n]
        self.pos += n
        return result

    def unpack(self, fmt):
        return struct.unpack(fmt, self.read(struct.calcsize(fmt)))[0]

    def byte(self):
        return self.unpack('<B')

    def peek(self):
        if self.pos == len(self.data):
            raise DecodeError('Unexpected end of stream')
        return self.data[self.pos]

    def short(self):
        return self.read(self.byte())

    def name(self):
        return self.short().decode(self.codepage)

    def value(self, depth=0):
        if depth > 256:
            raise DecodeError('DFM nesting exceeds 256')
        tag = self.byte()
        if tag in (0, 8, 9, 13):
            value = None
        elif tag == 1:
            value = []
            while self.peek() != 0:
                value.append(self.value(depth + 1))
            self.byte()
        elif tag in (2, 3, 4, 19):
            value = self.unpack({2:'<b', 3:'<h', 4:'<i', 19:'<q'}[tag])
        elif tag in (5, 15, 16, 17, 21):
            value = self.read({5:10, 15:4, 16:8, 17:8, 21:8}[tag])
        elif tag in (6, 7):
            value = self.short()
        elif tag in (10, 12, 20):
            value = self.read(self.unpack('<I'))
        elif tag == 11:
            value = []
            while self.peek() != 0:
                value.append(self.short())
            self.byte()
        elif tag == 14:
            value = []
            while self.peek() != 0:
                index = None
                if self.peek() != 1:
                    index = self.value(depth + 1)
                    if index[0] not in (2, 3, 4, 19):
                        raise DecodeError('Invalid collection item index')
                if self.byte() != 1:
                    raise DecodeError('Collection item is not a list')
                value.append((index, self.properties(depth + 1)))
            self.byte()
        elif tag == 18:
            value = self.read(2 * self.unpack('<I'))
        else:
            raise DecodeError(f'Unknown TValueType {tag} at {self.pos-1:#x}')
        return (tag, value)

    def properties(self, depth=0):
        result = []
        while self.peek() != 0:
            name = self.name()
            result.append((name, self.value(depth)))
        self.byte()
        return result

    def component(self, depth=0):
        if depth > 256:
            raise DecodeError('Component nesting exceeds 256')
        flags = 0
        position = None
        prefix = self.peek() >= 0xf0
        if prefix:
            flags = self.byte() & 15
            if flags & 2:
                position = self.value(depth + 1)
                if position[0] not in (2, 3, 4):
                    raise DecodeError('Invalid component child position')
        cls, name = self.name(), self.name()
        if not cls:
            raise DecodeError('Empty component class')
        props = self.properties(depth + 1)
        children = []
        while self.peek() != 0:
            children.append(self.component(depth + 1))
        self.byte()
        return dict(class_name=cls, name=name, flags=flags, prefix=prefix, position=position,
                    properties=props, children=children)


def parse(data: bytes, codepage='cp1251'):
    r = Reader(data, codepage)
    if r.read(4) != b'TPF0':
        raise DecodeError('Not a TPF0 stream')
    form = r.component()
    if r.pos != len(data):
        raise DecodeError(f'Trailing DFM bytes at {r.pos:#x}')
    return form


def short(value: bytes):
    if len(value) > 255:
        raise DecodeError('ShortString too long')
    return bytes([len(value)]) + value


def encode_value(item, codepage):
    tag, value = item
    out = bytes([tag])
    if tag in (0, 8, 9, 13):
        return out
    if tag == 1:
        return out + b''.join(encode_value(v, codepage) for v in value) + b'\0'
    if tag in (2, 3, 4, 19):
        return out + struct.pack({2:'<b', 3:'<h', 4:'<i', 19:'<q'}[tag], value)
    if tag in (5, 15, 16, 17, 21):
        return out + value
    if tag in (6, 7):
        return out + short(value)
    if tag in (10, 12, 20):
        return out + struct.pack('<I', len(value)) + value
    if tag == 11:
        return out + b''.join(short(v) for v in value) + b'\0'
    if tag == 14:
        for index, props in value:
            if index is not None:
                out += encode_value(index, codepage)
            out += b'\x01' + encode_properties(props, codepage)
        return out + b'\0'
    if tag == 18:
        return out + struct.pack('<I', len(value)//2) + value
    raise DecodeError(f'Unknown value tag {tag}')


def encode_properties(props, codepage):
    return b''.join(short(n.encode(codepage)) + encode_value(v, codepage)
                    for n, v in props) + b'\0'


def encode_component(c, codepage):
    out = b''
    if c.get('prefix', bool(c['flags'])):
        out += bytes([0xf0 | c['flags']])
        if c['flags'] & 2:
            out += encode_value(c['position'], codepage)
    out += short(c['class_name'].encode(codepage)) + short(c['name'].encode(codepage))
    out += encode_properties(c['properties'], codepage)
    return out + b''.join(encode_component(x, codepage) for x in c['children']) + b'\0'


def encode(c, codepage='cp1251'):
    return b'TPF0' + encode_component(c, codepage)


def quote(text, wide=False):
    """Delphi text string: literal printable text and decimal escapes."""
    if wide:
        units = text.encode('utf-16le', errors='surrogatepass')
        text = ''.join(chr(struct.unpack_from('<H', units, i)[0]) for i in range(0, len(units), 2))
    pieces, literal = [], []
    def flush():
        if literal:
            pieces.append("'" + ''.join(literal).replace("'", "''") + "'")
            literal.clear()
    for ch in text:
        if ord(ch) >= 32 and ch != '\x7f' and (not wide or ord(ch) < 128):
            literal.append(ch)
        else:
            flush()
            pieces.append('#' + str(ord(ch)))
    flush()
    return ''.join(pieces) or "''"


def extended(data):
    significand, word = struct.unpack('<QH', data)
    negative = bool(word & 0x8000)
    exponent = word & 0x7fff
    if exponent == 0x7fff:
        raise DecodeError('Non-finite Extended has no Delphi DFM decimal representation')
    if not significand:
        return '-0.0' if negative else '0.0'
    # 25 significant decimal digits exceed the 64-bit Extended significand;
    # decimal conversion is performed without passing through host float64.
    with decimal.localcontext() as ctx:
        ctx.prec = 25
        power = (exponent or 1) - 16383 - 63
        v = decimal.Decimal(significand) * (decimal.Decimal(2) ** power)
        if negative:
            v = -v
        text = str(v)
        return text if '.' in text or 'E' in text else text + '.0'


def scalar(item, codepage):
    tag, v = item
    if tag == 0: return 'nil'
    if tag in (2,3,4,19): return str(v)
    if tag == 5: return extended(v)
    if tag in (6,12): return quote(v.decode(codepage))
    if tag == 7: return v.decode(codepage)
    if tag == 8: return 'False'
    if tag == 9: return 'True'
    if tag == 11: return '[' + ', '.join(x.decode(codepage) for x in v) + ']'
    if tag == 13: return 'nil'
    if tag == 15: return repr(struct.unpack('<f',v)[0]) + 's'
    if tag == 16: return str(struct.unpack('<q',v)[0]) + 'c'
    if tag == 17: return repr(struct.unpack('<d',v)[0]) + 'd'
    if tag == 21: return repr(struct.unpack('<d',v)[0])
    if tag == 18: return quote(v.decode('utf-16le'), wide=True)
    if tag == 20: return quote(v.decode('utf-8'), wide=True)
    raise DecodeError(f'Value {tag} is not a scalar')


def render_value(item, prefix, indent, codepage):
    tag, v = item
    if tag == 10:
        hx = v.hex().upper()
        if not hx: return [prefix + '{}']
        lines = [prefix + '{']
        lines.extend(indent + '  ' + hx[i:i+64] for i in range(0,len(hx),64))
        lines[-1] += '}'
        return lines
    if tag == 1:
        lines = [prefix + '(']
        for value in v:
            lines.extend(render_value(value, indent + '  ', indent + '  ', codepage))
        lines[-1 if v else 0] += ')'
        return lines
    if tag == 14:
        lines = [prefix + '<']
        for index, props in v:
            idx = '' if index is None else ' [' + scalar(index,codepage) + ']'
            lines.append(indent + '  item' + idx)
            lines.extend(render_props(props, indent + '    ', codepage))
            lines.append(indent + '  end')
        lines[-1] += '>'
        return lines
    return [prefix + scalar(item,codepage)]


def render_props(props, indent, codepage):
    out = []
    for name, value in props:
        out.extend(render_value(value, indent + name + ' = ', indent, codepage))
    return out


def render(c, codepage='cp1251', level=0):
    indent = '  '*level
    kind = 'inherited' if c['flags'] & 1 else 'inline' if c['flags'] & 4 else 'object'
    pos = '' if c['position'] is None else ' [' + scalar(c['position'],codepage) + ']'
    title = (c['name'] + ": " if c['name'] else "") + c['class_name']
    lines = [indent + kind + " " + title + pos]
    lines.extend(render_props(c['properties'], indent+'  ', codepage))
    for child in c['children']:
        lines.extend(render(child, codepage, level+1))
    lines.append(indent + 'end')
    return lines


class PE:
    def __init__(self, data):
        self.data = data
        nt = self.at('<I',0x3c)
        if data[nt:nt+4] != b'PE\0\0': raise DecodeError('Not a PE image')
        coff = nt+4
        if self.at('<H',coff) != 0x14c: raise DecodeError('Expected Win32 x86')
        opt = coff+20
        if self.at('<H',opt) != 0x10b: raise DecodeError('Expected PE32')
        self.base = self.at('<I',opt+28)
        self.sections = []
        sh = opt + self.at('<H',coff+16)
        for i in range(self.at('<H',coff+2)):
            name = data[sh+40*i:sh+40*i+8].split(b'\0')[0].decode('ascii')
            vs,rva,sz,pos = struct.unpack_from('<IIII',data,sh+40*i+8)
            self.sections.append((name,vs,rva,sz,pos))
        # A complete unpacked memory image can retain stale section extents.
        # Only the identity RVA/file layout permits reading its existing gap
        # bytes; ordinary or truncated PE files keep section-backed addressing.
        image_size = self.at('<I',opt+56)
        headers = self.at('<I',opt+60)
        self.memory_dump = (
            image_size == len(data) and self.at('<I',opt+32) >= 0x1000
            and headers <= image_size and sh + len(self.sections)*40 <= headers
            and any(sz for _,vs,rva,sz,pos in self.sections)
            and all(rva + max(vs,sz) <= image_size and
                    (not sz or pos == rva and rva >= headers)
                    for _,vs,rva,sz,pos in self.sections)
        )
        self.resource_rva,self.resource_size = struct.unpack_from('<II',data,opt+112)
        self.reloc_rva,self.reloc_size = struct.unpack_from('<II',data,opt+136)

    def at(self,fmt,pos):
        if pos < 0 or pos+struct.calcsize(fmt)>len(self.data):
            raise DecodeError('Truncated PE')
        return struct.unpack_from(fmt,self.data,pos)[0]

    def offset(self,address):
        rva = address - self.base
        if self.memory_dump and 0 <= rva < len(self.data): return rva
        for name,vs,start,sz,pos in self.sections:
            if start <= rva < start+max(vs,sz):
                if rva-start >= sz: raise DecodeError('PE address is not file-backed')
                return pos+rva-start
        raise DecodeError(f'Unmapped PE address {address:#x}')

    def read(self,address,n):
        o = self.offset(address)
        d = self.data[o:o+n]
        if len(d)!=n: raise DecodeError('Truncated PE read')
        return d

    def u32(self,address): return struct.unpack('<I',self.read(address,4))[0]
    def u16(self,address): return struct.unpack('<H',self.read(address,2))[0]
    def name(self,address):
        return self.read(address+1,self.read(address,1)[0]).decode('ascii')

    def resources(self):
        root = self.offset(self.base+self.resource_rva)
        def key(v):
            if v & 0x80000000:
                p=root+(v&0x7fffffff);n=self.at('<H',p)
                return self.data[p+2:p+2+2*n].decode('utf-16le')
            return v
        def walk(d,path):
            p=root+d;count=self.at('<H',p+12)+self.at('<H',p+14)
            for i in range(count):
                k,v=struct.unpack_from('<II',self.data,p+16+8*i)
                keys=path+[key(k)]
                if v & 0x80000000:
                    yield from walk(v&0x7fffffff,keys)
                else:
                    rva,size,cp,reserved=struct.unpack_from('<IIII',self.data,root+v)
                    if len(keys)!=3:raise DecodeError('Invalid resource tree depth')
                    yield dict(kind=keys[0],name=keys[1],language=keys[2],
                               address=self.base+rva,codepage=cp,
                               data=self.read(self.base+rva,size))
        return list(walk(0,[]))

    def classes(self):
        result = {}
        p,end=self.base+self.reloc_rva,self.base+self.reloc_rva+self.reloc_size
        while p+8<=end:
            page,block_size=self.u32(p),self.u32(p+4)
            if not block_size:break
            if block_size<8 or block_size%2 or p+block_size>end:raise DecodeError('Invalid reloc block')
            for q in range(p+8,p+block_size,2):
                entry=self.u16(q)
                if entry>>12 != 3:continue
                cell=self.base+page+(entry&0xfff)
                try:
                    vmt=cell+76
                    if self.u32(cell)!=vmt:continue
                    name=self.name(self.u32(vmt-44))
                    if not name or not name.replace('_','a').isalnum():continue
                    size=self.u32(vmt-40)
                    if size<4 or size>=0x80000000:continue
                    parent_ref=self.u32(vmt-36)
                    parent=self.u32(parent_ref) if parent_ref else None
                    ti=self.u32(vmt-60)
                    unit=None
                    if ti and self.read(ti,1)==b'\x07':
                        td=ti+2+self.read(ti+1,1)[0]
                        unit=self.name(td+10)
                    result[vmt]=dict(name=name,vmt=vmt,instance_size=size,parent_vmt=parent,
                                     unit=unit,type_info=ti,
                                     field_table=self.u32(vmt-56),method_table=self.u32(vmt-52))
                except (DecodeError,UnicodeError):continue
            p+=block_size
        return result

    def fields(self,c):
        ft=c['field_table']
        if not ft:return []
        count,ct=self.u16(ft),self.u32(ft+2)
        p=ft+6;out=[]
        for i in range(count):
            offset,idx=self.u32(p),self.u16(p+4);name=self.name(p+6)
            ref=self.u32(ct+2+4*idx);vmt=self.u32(ref)
            out.append(dict(name=name,class_name=self.name(self.u32(vmt-44)),
                            offset=offset,vmt=vmt))
            p+=7+len(name)
        return out

    def methods(self,c):
        mt=c['method_table']
        if not mt:return []
        p=mt+2;out=[]
        for i in range(self.u16(mt)):
            n=self.u16(p)
            if n<7:raise DecodeError('Invalid published method record')
            out.append(dict(name=self.name(p+6),address=self.u32(p+2)))
            p+=n
        return out

    def properties(self,c):
        ti=c['type_info']
        if not ti:return []
        if self.read(ti,1)!=b'\x07':return []
        td=ti+2+self.read(ti+1,1)[0]
        p=td+11+self.read(td+10,1)[0]
        count=self.u16(p);p+=2;out=[]
        for i in range(count):
            type_ref=self.u32(p);prop_ti=self.u32(type_ref)
            name=self.name(p+26)
            type_kind=self.read(prop_ti,1)[0];type_name=self.name(prop_ti+1)
            row=dict(name=name,type_name=type_name,type_kind=type_kind,type_info=prop_ti)
            if type_kind==8:
                row['signature']=self.method_type(prop_ti)
            out.append(row)
            p+=27+len(name)
        return out

    def method_type(self,ti):
        name=self.name(ti+1);td=ti+2+len(name)
        kind,count=self.read(td,1)[0],self.read(td+1,1)[0]
        p=td+2;params=[]
        for i in range(count):
            flags=self.read(p,1)[0];nm=self.name(p+1);p+=2+len(nm)
            typ=self.name(p);p+=1+len(typ)
            params.append(dict(name=nm,type=typ,flags=flags))
        result=None
        if kind in (1,3,5,7):result=self.name(p)
        return dict(type_name=name,kind=kind,parameters=params,result=result)


def component_metadata(c):
    events=[];binary=[]
    for name,(tag,value) in c['properties']:
        if name.startswith('On') and tag==7:
            events.append(dict(property=name,handler=value.decode('ascii')))
        if tag==10:
            binary.append(dict(property=name,size=len(value)))
    return dict(name=c['name'],class_name=c['class_name'],flags=c['flags'],prefix=c['prefix'],
                events=events,binary_properties=binary,
                children=[component_metadata(x) for x in c['children']])


def resource_key(key):
    if isinstance(key,int):return b'\xff\xff'+struct.pack('<H',key)
    return key.encode('utf-16le')+b'\0\0'


def resource_entry(row):
    # Standard Microsoft .res file entry, suitable for Delphi {$R file.res}.
    header=resource_key(row['kind'])+resource_key(row['name'])
    header+=b'\0'*((-len(header))%4)
    header+=struct.pack('<IHHII',0,row.get('memory_flags',0x1030),row['language'],0,0)
    data=row['data']
    return struct.pack('<II',len(data),len(header)+8)+header+data+b'\0'*((-len(data))%4)


def export(binary,source,reference,codepage='cp1251'):
    source,reference=Path(source),Path(reference)
    program_resource = Path(binary).stem + '.res'
    source.mkdir(parents=True,exist_ok=True);reference.mkdir(parents=True,exist_ok=True)
    pe=PE(Path(binary).read_bytes());resources=pe.resources();classes=pe.classes()
    byname={c['name']:c for c in classes.values()}
    for c in classes.values():
        c['fields']=pe.fields(c);c['methods']=pe.methods(c)
        c['properties']=pe.properties(c)
    inventory=[];forms=[];nonforms=[]
    for row in resources:
        stem='-'.join(str(row[x]) for x in ('kind','name','language'))
        if any(ch in stem for ch in '/\\'):raise DecodeError('Unsafe resource name')
        is_form=row['data'].startswith(b'TPF0')
        raw_file=stem+('.dfm.bin' if is_form else '.bin')
        (reference/raw_file).write_bytes(row['data'])
        info={k:v for k,v in row.items() if k!='data'}
        info.update(size=len(row['data']),file=raw_file)
        inventory.append(info)
        if not is_form:
            nonforms.append(row);continue
        parsed=parse(row['data'],codepage)
        if encode(parsed,codepage)!=row['data']:raise DecodeError(f'DFM roundtrip mismatch: {stem}')
        native=byname.get(parsed['class_name'])
        unit=native['unit'] if native else None
        text_file=(unit or parsed['class_name'])+'.dfm'
        text='\r\n'.join(render(parsed,codepage))+'\r\n'
        (source/text_file).write_bytes(text.encode(codepage))
        envelope_file = stem + '.dfm.res'
        null_entry = dict(kind=0,name=0,language=0,data=b'',memory_flags=0)
        (reference/envelope_file).write_bytes(resource_entry(null_entry) + resource_entry(row))
        canonical_text = text.replace('\r\n', '\n').replace('\r', '\n')
        fingerprint = hashlib.sha256(canonical_text.encode('utf-8')).hexdigest()
        metadata=dict(resource=info,source_file=text_file,unit=unit,
                      resource_envelope_file=envelope_file,source_text_sha256=fingerprint,
                      component=component_metadata(parsed),native_class=native,
                      binary_roundtrip=True,text_encoding=codepage)
        # Resolve event types through component-class ancestors. The declared
        # event type, including reference parameter flags, is native RTTI.
        def attach(component):
            cls=byname.get(component['class_name']);props={}
            while cls:
                for prop in cls['properties']:props.setdefault(prop['name'],prop)
                cls=classes.get(cls['parent_vmt'])
            for event in component['events']:
                prop=props.get(event['property'])
                if prop and 'signature' in prop:event['signature']=prop['signature']
            for child in component['children']:attach(child)
        attach(metadata['component'])
        forms.append(metadata)
        if native is None:
            # Keep orphan forms in the program resource too: no retained class
            # exists from which a source unit could safely be reconstructed.
            nonforms.append(row)
    null=dict(kind=0,name=0,language=0,data=b'',memory_flags=0)
    (reference/program_resource).write_bytes(resource_entry(null)+b''.join(resource_entry(r) for r in nonforms))
    # Delphi regenerates PACKAGEINFO/DVCLAL. Retained forms own {$R *.dfm};
    # orphan form streams have no retained class and stay in program resources.
    application_resources = [r for r in nonforms if not (r['kind'] == 10 and
                             str(r['name']).upper() in ('PACKAGEINFO', 'DVCLAL'))]
    (source/program_resource).write_bytes(resource_entry(null) +
                                   b''.join(resource_entry(r) for r in application_resources))
    (reference/'resources.json').write_text(json.dumps(dict(binary=str(binary),resources=inventory),ensure_ascii=False,indent=2)+'\n')
    (reference/'forms.json').write_text(json.dumps(forms,ensure_ascii=False,indent=2)+'\n')
    (reference/'classes.json').write_text(json.dumps(list(classes.values()),ensure_ascii=False,indent=2)+'\n')
    return dict(resources=len(resources),forms=len(forms),form_bytes=sum(f['resource']['size'] for f in forms),
                native_form_classes=sum(f['native_class'] is not None for f in forms),
                published_fields=sum(len(f['native_class']['fields']) for f in forms if f['native_class']),
                published_methods=sum(len(f['native_class']['methods']) for f in forms if f['native_class']),
                codepage=codepage,source=str(source),reference=str(reference))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary');parser.add_argument('--source',required=True)
    parser.add_argument('--reference',required=True);parser.add_argument('--codepage',default='cp1251')
    args=parser.parse_args()
    print(json.dumps(export(args.binary,args.source,args.reference,args.codepage),indent=2))


if __name__=='__main__':main()
