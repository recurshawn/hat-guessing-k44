import pickle, numpy as np, itertools
Ms=pickle.load(open("k33_Msets.pkl","rb"))
def pc(a):  # popcount uint64 array
    a=a.copy(); c=np.zeros(a.shape,dtype=np.int64)
    for s in range(0,64,8): c+=np.array([bin(int(v)).count("1") for v in []]) if False else 0
    return np.array([bin(int(v)).count("1") for v in a])
# use numpy bit counting
def popcnt(a):
    a=a.astype(np.uint64)
    b=a.view(np.uint8).reshape(-1,8)
    return np.unpackbits(b,axis=1).sum(1)
arr=np.array(Ms,dtype=np.uint64); sz=popcnt(arr)
import sys; K=int(sys.argv[1])
order=np.argsort(sz,kind="stable"); arr=arr[order]; sz=sz[order]
found=None; checked=0
idx0=np.where(sz<=28)[0]
# M0: only orbit representatives needed, but take all of size 26 and 27 cheaply? use one of each size (each size class is one orbit - verify)
reps=[idx0[sz[idx0]==26][0], idx0[sz[idx0]==27][0]]
for i0 in reps:
    M0=arr[i0]; s0=sz[i0]
    c1=np.where((sz>=s0)&(sz*3+s0<=64+3*K))[0]
    c1=c1[popcnt(arr[c1]&M0)<=K]
    for i1 in c1:
        M1=arr[i1]; s1=sz[i1]; T01=M0&M1; U01=M0|M1
        c2=np.where((sz>=s1)&(s0+s1+2*sz<=64+3*K))[0]
        T=T01|(arr[c2]&U01); ok=popcnt(T)<=K; c2=c2[ok]; T=T[ok]
        for i2,T012 in zip(c2,T):
            s2=sz[i2]; U=U01|arr[i2]
            c3=np.where((sz>=s2)&(s0+s1+s2+sz<=64+3*K))[0]
            TT=T012|(arr[c3]&U); good=c3[popcnt(TT)<=K]; checked+=len(c3)
            if len(good): found=(i0,i1,i2,good[0]); break
        if found: break
    if found: break
print("checked",checked,"found",found)
for i0 in reps:
    M0=arr[i0]; c=np.where(sz<=28)[0]; print("rep size",sz[i0],"inter sizes with small sets:",np.bincount(popcnt(arr[c]&M0)))
print("min pairwise inter over all small sets (sample):")
small=arr[sz<=34]; print(len(small))
