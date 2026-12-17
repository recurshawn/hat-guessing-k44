# Search for a winning strategy on K_{m,n} with q colours, invariant under a chosen group.
# Vertices 0..m-1 (side A), m..m+n-1 (side B). Guess var V[v][config of nbrs][c].
import itertools, sys, argparse, subprocess
ap=argparse.ArgumentParser(); ap.add_argument("m",type=int); ap.add_argument("n",type=int); ap.add_argument("q",type=int)
ap.add_argument("--gens",default=""); ap.add_argument("--solver",default="cadical"); ap.add_argument("--timeout",type=int,default=600)
A=ap.parse_args(); m,n,q=A.m,A.n,A.q; N=m+n
nb=[list(range(m,N)) if v<m else list(range(m)) for v in range(N)]
cfgs={v:list(itertools.product(range(q),repeat=len(nb[v]))) for v in range(N)}
vid={}; 
for v in range(N):
    for cf in cfgs[v]:
        for c in range(q): vid[(v,cf,c)]=len(vid)+1
par=list(range(len(vid)+1))
def find(a):
    while par[a]!=a: par[a]=par[par[a]]; a=par[a]
    return a
def union(a,b):
    a,b=find(a),find(b)
    if a!=b: par[a]=b
# generator = (vertex perm list, colour map per vertex: list of lists)
gens=[]
ident=list(range(q))
def mk(g):
    if g=="rotA": vp=[(i+1)%m for i in range(m)]+list(range(m,N)); cm=[ident]*N
    elif g=="rotB": vp=list(range(m))+[m+(j+1-m)%n for j in range(m,N)] if False else list(range(m))+[m+((j-m+1)%n) for j in range(m,N)]; cm=[ident]*N
    elif g=="rotAB": vp=[(i+1)%m for i in range(m)]+[m+((j-m+1)%n) for j in range(m,N)]; cm=[ident]*N
    elif g=="swapA": vp=[1,0]+list(range(2,N)); cm=[ident]*N
    elif g=="swapB": vp=list(range(m))+[m+1,m]+list(range(m+2,N)); cm=[ident]*N
    elif g=="side": vp=[i+m for i in range(m)]+[j-m for j in range(m,N)]; cm=[ident]*N   # needs m==n
    elif g=="tr": vp=list(range(N)); cm=[[(c+1)%q for c in range(q)]]*N
    elif g=="trA": vp=list(range(N)); cm=[[(c+1)%q for c in range(q)]]*m+[ident]*n
    elif g=="trB": vp=list(range(N)); cm=[ident]*m+[[(c+1)%q for c in range(q)]]*n
    elif g=="xor1": vp=list(range(N)); cm=[[c^1 for c in range(q)]]*N
    elif g=="xor2": vp=list(range(N)); cm=[[c^2 for c in range(q)]]*N
    elif g=="neg": vp=list(range(N)); cm=[[(-c)%q for c in range(q)]]*N
    else: raise SystemExit("bad gen "+g)
    return vp,cm
for G in A.gens.split(","):
    if not G: continue
    vp=list(range(N)); cm=[ident]*N
    for g in G.split("+"):
        vp2,cm2=mk(g)   # apply current then g: vertex u -> vp2[vp[u]], colour cm2[vp[u]][cm[u][c]]
        cm=[[cm2[vp[u]][cm[u][c]] for c in range(q)] for u in range(N)]; vp=[vp2[vp[u]] for u in range(N)]
    gens.append((vp,cm))
for vp,cm in gens:
    for v in range(N):
        w=vp[v]
        for cf in cfgs[v]:
            full={u:cf[t] for t,u in enumerate(nb[v])}
            # transformed colouring: vertex vp[u] gets cm[u][col]
            tf={vp[u]:cm[u][col] for u,col in full.items()}
            cf2=tuple(tf[u] for u in nb[w])
            for c in range(q): union(vid[(v,cf,c)],vid[(w,cf2,cm[v][c])])
reps={}
def lit(key):
    r=find(vid[key])
    if r not in reps: reps[r]=len(reps)+1
    return reps[r]
cl=set()
for v in range(N):
    for cf in cfgs[v]:
        ls=[lit((v,cf,c)) for c in range(q)]
        cl.add(tuple(sorted(set(ls))))
        for a in range(q):
            for b in range(a+1,q):
                if ls[a]==ls[b]: cl.add((-ls[a],)); continue
                cl.add(tuple(sorted({-ls[a],-ls[b]})))
for col in itertools.product(range(q),repeat=N):
    c=set()
    for v in range(N): c.add(lit((v,tuple(col[u] for u in nb[v]),col[v])))
    cl.add(tuple(sorted(c)))
fn=f"sym_K{m}{n}q{q}_{A.gens.replace(',','_').replace('+','p') or 'none'}.cnf"
with open(fn,"w") as fh:
    fh.write(f"p cnf {len(reps)} {len(cl)}\n")
    for c in cl: fh.write(" ".join(map(str,c))+" 0\n")
print(fn,len(reps),"vars",len(cl),"clauses",flush=True)
try:
    r=subprocess.run(["cadical","-q",fn],capture_output=True,text=True,timeout=A.timeout)
    print(r.stdout.splitlines()[0] if r.stdout else r.stderr[:200])
    if "s SATISFIABLE" in r.stdout:
        open(fn+".sol","w").write(r.stdout)
        val=set()
        for line in r.stdout.splitlines():
            if line.startswith("v "): val|={int(t) for t in line[2:].split() if int(t)>0}
        strat={}
        for v in range(N):
            tab={}
            for cf in cfgs[v]:
                gs=[c for c in range(q) if lit((v,cf,c)) in val]
                tab["".join(map(str,cf))]=gs[0]
            strat[str(v)]=tab
        import json
        json.dump({"m":m,"n":n,"q":q,"gens":A.gens,"A_vertices":list(range(m)),"B_vertices":list(range(m,N)),
                   "note":"strategy[v][s] = guess of vertex v when its neighbours (other side, in increasing order) wear colours s",
                   "strategy":strat},open(fn.replace(".cnf",".json"),"w"))
        print("saved",fn.replace(".cnf",".json"))
except subprocess.TimeoutExpired: print("TIMEOUT")
