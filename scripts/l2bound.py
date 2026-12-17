import json, math
prof=json.load(open("rprof.json"))            # (n0..n5)
mt=json.load(open("mtypes_stats.json"))         # [size, d, count]
pairs=sorted({(s,d) for s,d,c in mt})
def lost(p,D):   # max points of M(r) removable with budget D; a point in j boxes costs j-1
    L=0
    for j in range(2,6):
        c=j-1; k=min(p[j],D//c); L+=k; D-=k*c
        if D<c: pass
    return L
def A(D): return min(sum(p[2:])-lost(p,D) for p in prof)
# DP: min total size S over 5 M-types with total deficiency exactly D
INF=10**9; maxD=5*max(d for s,d in pairs)
best=[INF]*(maxD+1); best[0]=0
for step in range(5):
    nb=[INF]*(maxD+1)
    for D in range(maxD+1):
        if best[D]==INF: continue
        for s,d in pairs:
            if best[D]+s<nb[D+d]: nb[D+d]=best[D]+s
    best=nb
worst=None
for D in range(maxD+1):
    if best[D]==INF: continue
    b=max(A(D), math.ceil((best[D]-625)/4))
    if worst is None or b<worst[0]: worst=(b,D,best[D],A(D))
print("min over configurations of the |L2| lower bound:",worst)
for D in [0,5,10,20,30,40,60,80]: 
    if best[D]<INF: print(D,best[D],A(D))
