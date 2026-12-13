# Prints proof/bs14.bend's BLKG (the last def of the file).
# prints BLKG: Hd.block's bytes from its pieces' equations
names=['m','u','g','s','mt','l','un','gn','mj','mn']
Ns=['M','Uu','G','S','MT','L','UN','GN','MJ','MN']
LT='List<&2, U32>'
def args(k):
    # arguments of bsd_block after replacing the first k string args
    out=[]
    for i,(n,N) in enumerate(zip(names,Ns)):
        out.append(N if i<k else f'BL.str_bytes({n})')
    a=out
    return f'{a[0]}, {a[1]}, {a[2]}, {a[3]}, {a[4]}, t, {a[5]}, {a[6]}, {a[7]}, {a[8]}, {a[9]}'
params=', '.join(f'+{n}: String' for n in names[:5])+', +t: U32, '+', '.join(f'+{n}: String' for n in names[5:])
params2=', '.join(f'+{N}: {LT}' for N in Ns)
eqs=', '.join(f'+e{n}: {{BL.str_bytes({n}) == {N} : {LT}}}' for n,N in zip(names,Ns))
hdargs=', '.join(names[:5])+', t, '+', '.join(names[5:])
print(f'def BLKG(sp: Hd.Sp, {params}, +SP: U.Split, +esp: {{B7.spm(sp) == SP : U.Split}}, {params2}, {eqs}) -> {{BL.str_bytes(Hd.block(sp, {hdargs})) == U.bsd_block(SP, {args(10)}) : {LT}}}:')
print('  match sp:')
print('    case Hd.Sp{+f, +p, +n}:')
start=f'U.bsd_block(U.Split{{f, BL.str_bytes(p), BL.str_bytes(n)}}, {args(0)})'
lhs=f'BL.str_bytes(Hd.block(Hd.Sp{{f, p, n}}, {hdargs}))'
# step 0: sp -> SP
steps=[]
steps.append((f'U.bsd_block(SP, {args(0)})', f'Equal.cong(U.Split, {LT}, z => U.bsd_block(z, {args(0)}), U.Split{{f, BL.str_bytes(p), BL.str_bytes(n)}}, SP, esp)'))
for k in range(10):
    a=args(k).split(', '); 
    # position in arg list: indices 0..4 strings, 5 is t, 6.. strings
    pos=k if k<5 else k+1
    a2=list(a); a2[pos]='z'
    lam=f'z => U.bsd_block(SP, {", ".join(a2)})'
    steps.append((f'U.bsd_block(SP, {args(k+1)})', f'Equal.cong({LT}, {LT}, {lam}, BL.str_bytes({names[k]}), {Ns[k]}, e{names[k]})'))
# build nested trans: trans(lhs, start, end, BLK(...), trans(start, s1, end, c1, ...))
end=steps[-1][0]
blk=f'B6.BLK(f, f, n, {hdargs}, p)'
def chain(cur, i):
    if i==len(steps)-1:
        return steps[i][1]
    nxt=steps[i][0]
    return f'Equal.trans({LT}, {cur}, {nxt}, {end}, {steps[i][1]}, {chain(nxt, i+1)})'
print(f'      Equal.trans({LT}, {lhs}, {start}, {end}, {blk}, {chain(start,0)})')
