import json, math, sys
from ortools.linear_solver import pywraplp
from multiprocessing import Pool
prof=json.load(open("rprof.json")); mt=json.load(open("mtypes_stats.json"))
pairs=sorted({(s,d) for s,d,c in mt}); dmax=max(d for s,d in pairs)
INF=10**9; maxD=5*dmax
best=[INF]*(maxD+1); best[0]=0
for _ in range(5):
    nb=[INF]*(maxD+1)
    for D in range(maxD+1):
        if best[D]<INF:
            for s,d in pairs:
                if D+d<=maxD and best[D]+s<nb[D+d]: nb[D+d]=best[D]+s
    best=nb
def lp(P,D,F):
    s=pywraplp.Solver.CreateSolver("GLOP")
    r={j:s.NumVar(0,P[j],"") for j in range(2,6)}
    a0=s.NumVar(0,P[0],""); a1=s.NumVar(0,P[1],""); u=s.NumVar(0,s.infinity(),"")
    A0=sum(P[2:]); C0=sum(P[j]*(5-j) for j in range(2,6))+P[0]
    s.Add(sum((j-1)*r[j] for j in r)+u<=D)
    s.Add(C0-sum((5-j)*r[j] for j in r)+4*a0+4*a1+u>=F)
    s.Add(u<=4*(P[1]-a1)+sum((5-j)*r[j] for j in r))
    s.Minimize(A0-sum(r.values())+a0+a1)
    st=s.Solve()
    if st!=pywraplp.Solver.OPTIMAL: return 10**6  # infeasible -> no such configuration
    return s.Objective().Value()
def work(D):
    if best[D]>=INF: return (D,None)
    F=best[D]-1280+D
    v=min(lp(P,D,F) for P in prof)
    return (D, max(math.ceil(v-1e-7), math.ceil((best[D]-625)/4)), v, best[D])
if __name__=="__main__":
    with Pool(4) as pool: res=pool.map(work, range(maxD+1))
    res=[r for r in res if r[1] is not None]
    json.dump(res,open("l2lp_res.json","w"))
    w=min(res,key=lambda r:r[1]); print("worst",w)
    for r in res[::10]: print(r)
