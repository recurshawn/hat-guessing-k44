import numpy as np, itertools, sys
m,n,q,iters,restarts=map(int,sys.argv[1:6])
X=np.array(list(itertools.product(range(q),repeat=m))); Y=np.array(list(itertools.product(range(q),repeat=n)))
PX=(X[:,None,:]!=X[None,:,:]).all(2).astype(np.int32)  # x perp x'
PY=(Y[:,None,:]!=Y[None,:,:]).all(2).astype(np.int32)
rng=np.random.default_rng(int(sys.argv[6]) if len(sys.argv)>6 else 0)
best=10**9
for r in range(restarts):
    f=rng.integers(len(X),size=len(Y)); g=rng.integers(len(Y),size=len(X))
    prev=None
    for it in range(iters):
        # lose[x,y]=PX[x,f[y]]*PY[y,g[x]]
        Cf=PX.T@PY[:,g].T     # Cf[p,y]=sum_x PX[x,p]*PY[y,g[x]]
        # noise: random tie-break
        f=np.argmin(Cf+rng.random(Cf.shape)*0.5,axis=0)
        Cg=PY.T@PX[:,f].T     # Cg[z,x]=sum_y PY[y,z]*PX[x,f[y]]
        g=np.argmin(Cg+rng.random(Cg.shape)*0.5,axis=0)
        lose=int((PX[:,f]*PY[:,g].T).sum())
        if lose==0: break
    best=min(best,lose); print(r,lose,flush=True)
    if lose==0:
        np.savez(f"win_K{m}{n}q{q}.npz",f=f,g=g); break
print("best",best)
