# For every 5-tuple of boxes in [5]^4 up to symmetry: multiplicity profile n_j=#{x: x in exactly j boxes}, j=0..5.
import itertools, numpy as np, json
m,q=4,5
def setparts(k):
    def rec(pre,mx):
        if len(pre)==k: yield tuple(pre); return
        for v in range(min(mx+2,q)): yield from rec(pre+[v],max(mx,v))
    yield from rec([0],0)
cols=list(setparts(q))
X=np.array(list(itertools.product(range(q),repeat=m)))
prof=set()
for combo in itertools.combinations_with_replacement(range(len(cols)),m):
    P=np.array([cols[j] for j in combo]).T
    mu=(X[:,None,:]!=P[None,:,:]).all(2).sum(1)
    prof.add(tuple(int((mu==j).sum()) for j in range(6)))
json.dump(sorted(prof),open("rprof.json","w")); print(len(prof),"profiles")
