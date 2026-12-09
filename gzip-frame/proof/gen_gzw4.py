# Generates gzw4.bend: dts.bend's e16.ge and VS with 8 bytes of room
# (16 -> 8). Run from this directory: python3 gen_gzw4.py
src = open('../../deflate/proof/dts.bend').read().split('\n')

def grab(name):
    i = next(k for k, l in enumerate(src) if l.startswith('def ' + name + '('))
    j = i + 1
    while j < len(src) and src[j].strip() != '':
        j += 1
    return '\n'.join(src[i:j])

e = grab('e16.ge').replace('e16.ge', 'e8.ge').replace('16n', '8n')
v = grab('VS').replace('def VS(', 'def VS8(').replace('16n', '8n').replace('e16.ge(', 'e8.ge(').replace('pn.le(', 'Ds.pn.le(')
hdr = '''# Multi-member gzip, part 4: the reader's view of a member's deflate data
# with 8 bytes of room past the file (dts.bend's VS has 16): VS8, generated
# from it by gen_gzw4.py (16 -> 8).
import Base
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/rbits.bend as RB
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/dsz.bend as Z
import ../../deflate/proof/dts.bend as Ds
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../byte-words/lists.bend as BL

'''
open('gzw4.bend', 'w').write(hdr + e + '\n\n' + v + '\n')
