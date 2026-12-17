# exact min over 4 M-sets in [4]^3 of |points in >=2 of them|, M = points in >=2 of 4 boxes
import itertools
m,q=3,4; X=list(itertools.product(range(q),repeat=m)); NP=len(X)
box={}
for p in X:
    box[p]=sum(1<<i for i,x in enumerate(X) if all(x[k]!=p[k] for k in range(m)))
def T(sets):
    t=0;n=len(sets)
    for a in range(n):
        for b in range(a+1,n): t|=sets[a]&sets[b]
    return t
Ms=set()
for ps in itertools.combinations_with_replacement(X,4):
    Ms.add(T([box[p] for p in ps]))
Ms=sorted(Ms,key=lambda s:bin(s).count("1"))
sz=[bin(s).count("1") for s in Ms]
print("distinct M-sets",len(Ms),"min size",sz[0])
from collections import Counter; print(sorted(Counter(sz).items())[:12])
import pickle; pickle.dump(Ms,open("k33_Msets.pkl","wb"))
