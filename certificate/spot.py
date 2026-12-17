# Spot-check the level-2 lemma on random configurations (uniform and clustered).
import numpy as np, itertools, random
X=np.array(list(itertools.product(range(5),repeat=4)))
BOX=(X[:,None,:]!=X[None,:,:]).all(2)      # BOX[x,p]
def T(sets): 
    c=np.sum(sets,axis=0); return c>=2
def removable(n,budget):
    out=0
    for j in range(2,6):
        k=min(n[j],budget//(j-1)); out+=k; budget-=k*(j-1)
    return out
rng=random.Random(1); bad=0; worst=999
for trial in range(3000):
    base=[rng.randrange(625) for _ in range(rng.choice([1,2,5,25]))]
    def pick():
        p=list(X[rng.choice(base)])
        for i in range(4):
            if rng.random()<0.25: p[i]=rng.randrange(5)
        return int(((p[0]*5+p[1])*5+p[2])*5+p[3])
    P=[[pick() for a in range(5)] for b in range(5)]
    Ms=[T([BOX[:,p] for p in P[b]]) for b in range(5)]
    L2=T(Ms)
    r=[];D=0
    for M in Ms:
        cov=(BOX & M[:,None]).sum(0); rb=int(cov.argmax()); r.append(rb); D+=256-int(cov.max())
    mu=BOX[:,r].sum(1); n=[int((mu==j).sum()) for j in range(6)]; Mr=mu>=2
    dr=256-int((BOX & Mr[:,None]).sum(0).max()); l=removable(n,D)
    eL2=256-int((BOX & L2[:,None]).sum(0).max())
    ok = L2.sum()>=Mr.sum()-l and eL2<=dr+l and 4*L2.sum()>=sum(int(M.sum()) for M in Ms)-625
    worst=min(worst,int(L2.sum()))
    if not ok: bad+=1; print("VIOLATION",trial)
print("trials 3000, violations",bad,"smallest |L2| seen",worst)
