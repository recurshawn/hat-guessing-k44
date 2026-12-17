# Enumerate all M-sets in [5]^4 up to symmetry: M = {x : x in >=2 of the boxes B(p_0..p_4)}.
# For each: size and box deficiency d = 256 - max_p |B(p) & M|.
import itertools, numpy as np, json
m,q=4,5
def setparts(k):
    def rec(pre,mx):
        if len(pre)==k: yield tuple(pre); return
        for v in range(min(mx+2,q)): yield from rec(pre+[v],max(mx,v))
    yield from rec([0],0)
cols=list(setparts(q))
X=np.array(list(itertools.product(range(q),repeat=m)))
BOX=(X[:,None,:]!=X[None,:,:]).all(2).astype(np.int32)   # BOX[x,p]
stats={}
for combo in itertools.combinations_with_replacement(range(len(cols)),m):
    P=np.array([cols[j] for j in combo]).T
    mu=(X[:,None,:]!=P[None,:,:]).all(2).sum(1); M=(mu>=2).astype(np.int32)
    size=int(M.sum()); cov=int((M@BOX).max()); d=256-cov
    stats[(size,d)]=stats.get((size,d),0)+1
json.dump(sorted([[k[0],k[1],v] for k,v in stats.items()]),open("mtypes_stats.json","w"))
for k in sorted(stats)[:60]: print(k,stats[k])
print("max d",max(k[1] for k in stats), "pairs",len(stats))
