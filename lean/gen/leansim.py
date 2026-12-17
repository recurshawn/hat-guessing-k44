# Simulate exactly the checks planned for Lean, with ell_max = min(msz, min_t floor((D+P_t)/t)).
import sys
rows=set()
for l in open(sys.argv[1]):
    n0,n1,n2,n3,n4,n5,ms,d=map(int,l.split())
    rows.add((ms,0,n2,2*n2+n3,3*n2+2*n3+n4,d))
rows=sorted(rows)
def ellmax(R,D):
    ms=R[0]; v=ms
    for t in range(1,5): v=min(v,(D+R[t])//t)
    return v
def greedy(R,D,n):  # check equality with greedy
    pass
BIG=10**6
assert all(R[5]<=34 for R in rows)
pairs=sorted({(R[0],R[5]) for R in rows})
F=[[BIG]*(171) for _ in range(6)]; F[0][0]=0
for k in range(5):
    for D in range(171):
        if F[k][D]<BIG:
            for s,d in pairs:
                if D+d<=170 and F[k][D]+s<F[k+1][D+d]: F[k+1][D+d]=F[k][D]+s
def F5(D): return F[5][D]
def rhs(R,D):
    l=ellmax(R,D); return max(R[0]-l, max(0,F5(D)-625+3)//4)
Graw=[BIG]*257
for R in rows:
    for D in range(171):
        e=min(256,R[5]+ellmax(R,D)); v=rhs(R,D)
        if v<Graw[e]: Graw[e]=v
G=[0]*257; cur=BIG
for e in range(256,-1,-1): cur=min(cur,Graw[e]); G[e]=cur
print("G[0..]",G[0],G[40],G[100],G[256])
K=[[BIG]*1281 for _ in range(6)]; K[0][0]=0
for k in range(5):
    for E in range(1281):
        if K[k][E]<BIG:
            for e in range(257):
                if E+e<=1280 and K[k][E]+G[e]<K[k+1][E+e]: K[k+1][E+e]=K[k][E]+G[e]
worst=min(max(R[0]-ellmax(R,E), max(0,K[5][E]-625+3)//4) for R in rows for E in range(1281))
print("final bound",worst)
