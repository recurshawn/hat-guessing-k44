# Full SAT instance: ordinary hat guessing on K_{4,4} with 4 colours, with sound symmetry breaking.
import itertools, sys
q=4; P=list(itertools.product(range(q),repeat=4)); N=len(P)
def F(i,y,c): return 1+((i*N+y)*q+c)
def G(k,x,c): return 1+4*N*q+((k*N+x)*q+c)
nv=8*N*q; cl=[]
for i in range(4):
    for y in range(N):
        cl.append([F(i,y,c) for c in range(q)])
        cl += [[-F(i,y,a),-F(i,y,b)] for a in range(q) for b in range(a+1,q)]
        cl.append([G(i,y,c) for c in range(q)])
        cl += [[-G(i,y,a),-G(i,y,b)] for a in range(q) for b in range(a+1,q)]
for xi,x in enumerate(P):
    for yi,y in enumerate(P):
        cl.append([F(i,yi,x[i]) for i in range(4)]+[G(k,xi,y[k]) for k in range(4)])
brk = sys.argv[1] if len(sys.argv)>1 else "1"
if brk!="0":
    for k in range(4): cl.append([G(k,0,0)])            # relabel B colours: g(0000)=0000
    for i in range(4): cl += [[-F(i,0,2)],[-F(i,0,3)]]  # relabel A colours fixing 0: f_i(0000) in {0,1}
    for i in range(3): cl.append([-F(i+1,0,1),F(i,0,1)]) # permute A vertices: f(0000) = 1..10..0
print(f"p cnf {nv} {len(cl)}")
print("\n".join(" ".join(map(str,c))+" 0" for c in cl))
