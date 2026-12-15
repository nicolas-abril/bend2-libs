# bound what clang inlines into one function: bottom-up, any spin whose
# inlined body passes TH characters is kept out of line
import re,sys,os
sys.setrecursionlimit(10000)
p=sys.argv[1]; TH=int(sys.argv[2]); s=open(p).read(); lines=s.split('\n'); fs={}; i=0
while i<len(lines):
    L=lines[i]
    if L and L[0] not in ' \t#}/' and L.rstrip().endswith('{'):
        j=i+1
        while j<len(lines) and not lines[j].startswith('}') and not (lines[j] and lines[j].startswith('WL_CASE')): j+=1
        m=re.search(r'\b(spin_\w+)\(',L) or re.search(r'WL_CASE\((\w+)\)',L)
        if m: fs[m.group(1)]='\n'.join(lines[i+1:j])
        i=j; continue
    i+=1
out={}; memo={}
_k=list(re.finditer(r'(?m)^.*WL_CASE\(FID',s)); wi=_k[0].start(); WL=set(re.findall(r'\b(spin_\w+)\(',s[wi:s.index('\n}\n',_k[-1].end())]))
def size(n,st=()):
    if n in memo: return memo[n]
    t=len(fs[n])
    for c in re.findall(r'\b(spin_\w+)\(',fs[n]):
        if c!=n and c in fs and c not in st: t+=size(c,st+(n,))
    memo[n]=t
    if t>(4000 if n in WL or re.search(r'chain_|reader_|find_ct|window_wd_|seg_pre|pair_pre|huf_build|hs_rich|resw_tl|crc32_crc32_f|crc32_ft',n) else TH) and n.startswith('spin_'): out[n]=t; memo[n]=60
    return memo[n]
for n in list(fs): size(n)
if os.environ.get("ALL"): out={n:1 for n in fs if n.startswith("spin_")}
print('in the work loop',len(WL),sum(size(n) for n in WL)); print('funcs',len(fs),'largest left',sorted(((v,k) for k,v in memo.items()),reverse=True)[:8]); print('own',sorted(((len(b),k) for k,b in fs.items()),reverse=True)[:6])
for n in out:
    s=re.sub(r'(?m)^((?:\w+ |__attribute__\(\(\w+\)\) )*?)(Term|u32|u64|void) '+n+r'\(',r'static __attribute__((noinline)) \2 '+n+'(',s)
s=re.sub(r'\bHOT (if \(+!?(spin_\w+)\()',lambda m: m.group(1) if m.group(2) in out else m.group(0),s)
open(p,'w').write(s); print('out of line',len(out),sorted(out.items(),key=lambda x:-x[1])[:12])
