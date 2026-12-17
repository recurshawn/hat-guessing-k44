# Search winning strategies on K_{m,n} (q=4) where the n-side plays linear forms over F_4 or Z_4.
import itertools, numpy as np, sys
m,n,ring=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; q=4
X=np.array(list(itertools.product(range(q),repeat=m))); Y=np.array(list(itertools.product(range(q),repeat=n)))
PERP=(X[:,None,:]!=X[None,:,:]).all(2).astype(np.int32)
# F_4 = {0,1,a=2,a^2=3}, addition xor, multiplication table
MUL=np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]])
def form(a):
    if ring=="F4":
        v=np.zeros(len(X),dtype=int)
        for i in range(m): v^=MUL[a[i]][X[:,i]]
        return v
    return (X@np.array(a))%4
if ring=="F4":   # projective representatives: first nonzero coord =1
    coeffs=[a for a in itertools.product(range(4),repeat=m) if any(a) and a[next(i for i in range(m) if a[i])]==1]
else:
    coeffs=[a for a in itertools.product(range(4),repeat=m) if any(a)]
cols={a:form(a) for a in coeffs}
def lose_count(gs):
    g=np.stack(gs,1)
    Z=(g[:,None,:]!=Y[None,:,:]).all(2).astype(np.int32)
    hit=PERP.T@Z
    return int((hit.min(0)>0).sum())
best=None; cnt=0
for combo in itertools.combinations_with_replacement(coeffs,n):
    cnt+=1
    lc=lose_count([cols[a] for a in combo])
    if best is None or lc<best[0]:
        best=(lc,combo); print(best,flush=True)
    if lc==0: break
print("checked",cnt,"best",best)
