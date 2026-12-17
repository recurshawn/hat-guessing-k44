import json, math
J=json.load(open("joint.json"))            # n0..n5, d
prof=json.load(open("rprof.json")); mt=json.load(open("mtypes_stats.json"))
pairs=sorted({(s,d) for s,d,c in mt}); dmax=max(d for s,d in pairs)
def lost(p,D):
    L=0
    for j in range(2,6):
        c=j-1; k=min(p[j],D//c); L+=k; D-=k*c
    return L
INF=10**9; maxD=5*dmax
best=[INF]*(maxD+1); best[0]=0
for _ in range(5):
    nb=[INF]*(maxD+1)
    for D in range(maxD+1):
        if best[D]<INF:
            for s,d in pairs:
                if D+d<=maxD and best[D]+s<nb[D+d]: nb[D+d]=best[D]+s
    best=nb
Ds=[D for D in range(maxD+1) if best[D]<INF]
# (sigma, e) pairs for an L2-set
pe={}
for row in J:
    p=row[:6]; dr=row[6]; Msz=sum(p[2:])
    for D in Ds:
        l=lost(p,D); sig=max(Msz-l, math.ceil((best[D]-625)/4)); e=min(256,dr+l)
        if pe.get(e,INF)>sig: pe[e]=sig
# Pareto: for each e, min sigma among pairs with e'>=e
es=sorted(pe); 
print("L2 (min size given deficiency >= e):", [(e,min(pe[x] for x in es if x>=e)) for e in range(0,257,8) if any(x>=e for x in es)])
Amemo={}
def A(D):
    if D not in Amemo: Amemo[D]=min(sum(p[2:])-lost(p,D) for p in prof)
    return Amemo[D]
minF={0:0}
for _ in range(5):
    nm={}
    for E,F in minF.items():
        for e,s in pe.items():
            k=min(E+e,1280); v=F+s
            if v<nm.get(k,INF): nm[k]=v
    minF=nm
res=min((max(A(E),math.ceil((F-625)/4)),E,F) for E,F in minF.items())
print("worst L3 lower bound:",res, "need 126")
