import json, math
prof=json.load(open("rprof.json")); mt=json.load(open("mtypes_stats.json"))
pairs=sorted({(s,d) for s,d,c in mt}); dmax=max(d for s,d in pairs)
def lost(p,D):
    L=0
    for j in range(2,6):
        c=j-1; k=min(p[j],D//c); L+=k; D-=k*c
    return L
Amemo={}
def A(D):
    if D not in Amemo: Amemo[D]=min(sum(p[2:])-lost(p,D) for p in prof)
    return Amemo[D]
def maxlost(D): return max(lost(p,D) for p in prof)
INF=10**9; maxD=5*dmax
best=[INF]*(maxD+1); best[0]=0
for _ in range(5):
    nb=[INF]*(maxD+1)
    for D in range(maxD+1):
        if best[D]<INF:
            for s,d in pairs:
                if D+d<=maxD and best[D]+s<nb[D+d]: nb[D+d]=best[D]+s
    best=nb
f={};e={}
for D in range(maxD+1):
    if best[D]<INF:
        f[D]=max(A(D),math.ceil((best[D]-625)/4)); e[D]=min(256,dmax+maxlost(D))
print("min L2 bound",min(f.values()))
# DP over five L2 sets: total deficiency E -> minimal total size
minF={0:0}
for _ in range(5):
    nm={}
    for E,F in minF.items():
        for D in f:
            k=E+e[D]; v=F+f[D]
            if v<nm.get(k,INF): nm[k]=v
    minF=nm
bad=[(E,F,A(E)) for E,F in sorted(minF.items()) if max(A(E),math.ceil((F-625)/4))<126]
print("level-3 failures:",len(bad), bad[:10])
print("worst L3 bound", min((max(A(E),math.ceil((F-625)/4)),E,F) for E,F in minF.items()))
