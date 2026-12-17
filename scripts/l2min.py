# Is there a configuration of 5x5 boxes in [5]^4 with |L2| <= K?
#  M_b = {x in >=2 of B(p_{b,0..4})},  L2 = {x in >=2 of M_0..M_4}.   level=1: only one M-set, |M|<=K?
import itertools, sys, time
from ortools.sat.python import cp_model
level,K,tl=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]); W=int(sys.argv[4]) if len(sys.argv)>4 else 4
m,q=4,5; X=list(itertools.product(range(q),repeat=m))
nb=5 if level==2 else 1
Mo=cp_model.CpModel()
P=[[[[Mo.NewBoolVar("") for c in range(q)] for i in range(m)] for a in range(5)] for b in range(nb)]
for b in range(nb):
    for a in range(5):
        for i in range(m): Mo.AddExactlyOne(P[b][a][i])
box=[[[Mo.NewBoolVar("") for x in X] for a in range(5)] for b in range(nb)]
Mb=[[Mo.NewBoolVar("") for x in X] for b in range(nb)]
for b in range(nb):
    for a in range(5):
        for xi,x in enumerate(X):
            Mo.AddBoolOr([box[b][a][xi]]+[P[b][a][i][x[i]] for i in range(m)])
    for xi in range(len(X)):
        for a in range(5):
            for a2 in range(a+1,5):
                Mo.AddBoolOr([box[b][a][xi].Not(),box[b][a2][xi].Not(),Mb[b][xi]])
if level==1:
    Mo.Add(sum(Mb[0])<=K)
else:
    L=[Mo.NewBoolVar("") for x in X]
    for xi in range(len(X)):
        for b in range(5):
            for b2 in range(b+1,5): Mo.AddBoolOr([Mb[b][xi].Not(),Mb[b2][xi].Not(),L[xi]])
    Mo.Add(sum(L)<=K)
# symmetry breaking: first box of first group is the zero point
for i in range(m): Mo.Add(P[0][0][i][0]==1)
sv=cp_model.CpSolver(); sv.parameters.max_time_in_seconds=tl; sv.parameters.num_workers=W
sv.parameters.symmetry_level=4
t=time.time(); r=sv.Solve(Mo); print(f"level {level} K={K}: {sv.StatusName(r)} {time.time()-t:.0f}s",flush=True)
