# Generic level-chain bound for HG(K_{m,m}) with q colours. Prints the lower bound on the last level set.
# A contradiction (q colours lose) follows if q * bound > q^m.
import itertools, numpy as np, math, sys
m,q=int(sys.argv[1]),int(sys.argv[2])
N=q**m
def setparts(k):
    def rec(pre,mx):
        if len(pre)==k: yield tuple(pre); return
        for v in range(min(mx+2,q)): yield from rec(pre+[v],max(mx,v))
    yield from rec([0],0)
cols=list(setparts(q))
X=np.array(list(itertools.product(range(q),repeat=m)))
BOX=(X[:,None,:]!=X[None,:,:]).all(2).astype(np.int32); bs=(q-1)**m
rows=set()
for combo in itertools.combinations_with_replacement(range(len(cols)),m):
    P=np.array([cols[j] for j in combo]).T
    mu=(X[:,None,:]!=P[None,:,:]).all(2).sum(1); M=(mu>=2).astype(np.int32)
    prof=tuple(int((mu==j).sum()) for j in range(q+1)); d=bs-int((M@BOX).max())
    rows.add((prof,int(M.sum()),d))
profs=sorted({r[0] for r in rows}); pairs=sorted({(r[1],r[2]) for r in rows})
def lost(p,D):
    L=0
    for j in range(2,q+1):
        c=j-1; k=min(p[j],D//c); L+=k; D-=k*c
    return L
def A(D): return min(sum(p[2:])-lost(p,D) for p in profs)
def cnt(S): return math.ceil((S-N)/(q-1))
INF=10**9
# level-1 sets: list of (size lower bound, deficiency upper bound) pairs, exact
lev=[(s,d) for s,d in pairs]
print("level 1 min size",min(s for s,d in lev))
def combine(lev):
    maxD=q*bs; bestS={0:0}
    for _ in range(q):
        nb={}
        for D,S in bestS.items():
            for s,d in lev:
                k=min(D+d,maxD); v=S+s
                if v<nb.get(k,INF): nb[k]=v
        bestS=nb
    return bestS
for level in range(2,m):
    bestS=combine(lev); new={}
    if level==2:
        for prof,Msz,dr in rows:
            for D,S in bestS.items():
                l=lost(prof,D); sig=max(Msz-l,cnt(S)); e=min(bs,dr+l)
                if new.get(e,INF)>sig: new[e]=sig
    else:
        # deficiency of a level>=3 set is not tracked: allow anything (e=bs)
        sig=min(max(A(D),cnt(S)) for D,S in bestS.items()); new={bs:sig}
    lev=[(s,e) for e,s in new.items()]
    print("level",level,"min size bound",min(s for s,e in lev))
fin=min(s for s,e in lev)
print(f"m={m} q={q}: level-{m-1} bound {fin}; q*bound={q*fin} vs space {N} ->", "LOSES (proof)" if q*fin>N else "no contradiction")
