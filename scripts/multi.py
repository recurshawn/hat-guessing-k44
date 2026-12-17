# min over q boxes B(p_0..p_{q-1}) in [q]^m of |{x : x lies in >=2 of the boxes}|
import itertools, numpy as np, sys
m,q=map(int,sys.argv[1:3])
def setparts(k):   # restricted growth strings of length k
    def rec(pre,mx):
        if len(pre)==k: yield tuple(pre); return
        for v in range(mx+2):
            if v<q: yield from rec(pre+[v],max(mx,v))
    yield from rec([0],0)
cols=list(setparts(q))   # column: colour of coordinate i for each box c
X=np.array(list(itertools.product(range(q),repeat=m)))
res={}
best=None
for combo in itertools.combinations_with_replacement(range(len(cols)),m):
    P=np.array([cols[j] for j in combo]).T     # q boxes x m coords
    mu=(X[:,None,:]!=P[None,:,:]).all(2).sum(1)
    v=int((mu>=2).sum())
    res[v]=res.get(v,0)+1
    if best is None or v<best[0]: best=(v,P.tolist())
print("min",best); print(sorted(res.items())[:12])
