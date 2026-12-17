# CEGAR for ordinary hat guessing on K_{m,n} with q colours.
# Unknown: n colourings g_k:[q]^m->[q] (strategies of the n-side, which see the m-side).
# Win  <=>  for every y in [q]^n the set Z(y)={x : g_k(x)!=y_k for all k} is NOT blocking
#           (blocking = meets every box B(p)={x: x_i!=p_i for all i}).
# Equivalently every blocking set W has some k with g_k(W)=[q]. We add such constraints lazily.
import itertools, sys, time, json, random
import numpy as np
from pysat.solvers import Cadical153
from pysat.formula import IDPool
m,n,q=map(int,sys.argv[1:4]); seed=int(sys.argv[4]) if len(sys.argv)>4 else 0
tag=f"K{m}{n}q{q}"
random.seed(seed)
X=np.array(list(itertools.product(range(q),repeat=m))); NX=len(X)
Yl=list(itertools.product(range(q),repeat=n)); Y=np.array(Yl)
PERP=(X[:,None,:]!=X[None,:,:]).all(2)      # PERP[x,p]: x in B(p)
pool=IDPool(); S=Cadical153()
G=[[[pool.id(('g',x,k,c)) for c in range(q)] for k in range(n)] for x in range(NX)]
for x in range(NX):
    for k in range(n):
        S.add_clause(G[x][k])
        for a in range(q):
            for b in range(a+1,q): S.add_clause([-G[x][k][a],-G[x][k][b]])
for k in range(n): S.add_clause([G[0][k][0]])      # colour relabelling of each n-side vertex
cons=[]
def add(W):
    W=tuple(sorted(W)); L=[]
    for k in range(n):
        l=pool.id(('L',W,k)); L.append(l)
        for c in range(q): S.add_clause([-l]+[G[x][k][c] for x in W])
    S.add_clause(L); cons.append(W)
def minimize(W):
    W=list(W); random.shuffle(W)
    cov=PERP[W].sum(0)          # for each p, number of w in W with w perp p
    keep=[]
    for i,w in enumerate(W):
        # can remove w if every p still covered
        if (cov-PERP[w]).min()>=1: cov=cov-PERP[w]
        else: keep.append(w)
    return keep
# seed with Latin sets if m==n... skip; pure lazy
t0=time.time(); it=0
while True:
    it+=1
    if not S.solve():
        print(f"UNSAT after {it} iterations, {len(cons)} blocking-set constraints, {time.time()-t0:.0f}s",flush=True)
        json.dump({"m":m,"n":n,"q":q,"blocking_sets":[[list(map(int,X[x])) for x in W] for W in cons]},open(f"cegar_{tag}_cons.json","w"))
        break
    mdl=S.get_model(); pos=set(l for l in mdl if l>0)
    g=np.array([[next(c for c in range(q) if G[x][k][c] in pos) for k in range(n)] for x in range(NX)])
    # Z(y) membership: g(x) perp y
    Z=(g[:,None,:]!=Y[None,:,:]).all(2)      # Z[x,y]
    # blocking test: for each y, every p has some x in Z(y) with PERP[x,p]
    hit=(PERP.T.astype(np.int32) @ Z.astype(np.int32))   # hit[p,y]
    bad=np.where(hit.min(0)>0)[0]
    if len(bad)==0:
        print(f"WIN found after {it} iterations",flush=True)
        json.dump({"m":m,"n":n,"q":q,"g":g.tolist()},open(f"cegar_{tag}_win.json","w")); break
    new=0
    for y in bad[:200]:
        W=minimize(np.where(Z[:,y])[0]); add(W); new+=1
    if it%1==0: print(f"it {it}: bad y {len(bad)}, cons {len(cons)}, last |W|={len(W)}, {time.time()-t0:.0f}s",flush=True)
