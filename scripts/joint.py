# For every 5-box configuration up to symmetry: (multiplicity profile n0..n5, |M|, box deficiency d of M)
import itertools, numpy as np, json
m,q=4,5
def setparts(k):
    def rec(pre,mx):
        if len(pre)==k: yield tuple(pre); return
        for v in range(min(mx+2,q)): yield from rec(pre+[v],max(mx,v))
    yield from rec([0],0)
cols=list(setparts(q))
X=np.array(list(itertools.product(range(q),repeat=m)))
BOX=(X[:,None,:]!=X[None,:,:]).all(2).astype(np.int32)
out={}
for combo in itertools.combinations_with_replacement(range(len(cols)),m):
    P=np.array([cols[j] for j in combo]).T
    mu=(X[:,None,:]!=P[None,:,:]).all(2).sum(1); M=(mu>=2).astype(np.int32)
    prof=tuple(int((mu==j).sum()) for j in range(6)); d=256-int((M@BOX).max())
    out[(prof,d)]=1
json.dump([list(k[0])+[k[1]] for k in out],open("joint.json","w")); print(len(out))
