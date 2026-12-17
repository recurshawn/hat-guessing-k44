import pickle,itertools,numpy as np
m,q=3,4; X=list(itertools.product(range(q),repeat=m)); ix={x:i for i,x in enumerate(X)}
Ms=pickle.load(open("k33_Msets.pkl","rb")); S=set(Ms)
gens=[]
for i in range(m):
    for perm in [(1,0,2,3),(1,2,3,0)]:
        gens.append([ix[tuple(perm[x[k]] if k==i else x[k] for k in range(m))] for x in X])
gens.append([ix[(x[1],x[0],x[2])] for x in X]); gens.append([ix[(x[1],x[2],x[0])] for x in X])
def app(g,s): return sum(1<<g[i] for i in range(len(X)) if s>>i&1)
pc=lambda s:bin(s).count("1")
for size in (26,27):
    cls=[s for s in Ms if pc(s)==size]; seen={cls[0]}; fr=[cls[0]]
    while fr:
        nf=[]
        for s in fr:
            for g in gens:
                t=app(g,s)
                if t not in seen: seen.add(t); nf.append(t)
        fr=nf
    print(size,len(cls),"orbit of first:",len(seen), "all in class:", seen<=set(cls))
