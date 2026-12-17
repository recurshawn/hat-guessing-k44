import itertools, sys
n=int(sys.argv[1]); q=int(sys.argv[2]); brk=sys.argv[3] if len(sys.argv)>3 else "1"
P=list(itertools.product(range(q),repeat=n)); N=len(P)
def F(i,y,c): return 1+((i*N+y)*q+c)
def G(k,x,c): return 1+n*N*q+((k*N+x)*q+c)
cl=[]
for i in range(n):
    for y in range(N):
        for V in (F,G):
            cl.append([V(i,y,c) for c in range(q)]); cl += [[-V(i,y,a),-V(i,y,b)] for a in range(q) for b in range(a+1,q)]
for xi,x in enumerate(P):
    for yi,y in enumerate(P):
        cl.append([F(i,yi,x[i]) for i in range(n)]+[G(k,xi,y[k]) for k in range(n)])
if brk!="0":
    for k in range(n): cl.append([G(k,0,0)])
    for i in range(n): cl += [[-F(i,0,c)] for c in range(2,q)]
    for i in range(n-1): cl.append([-F(i+1,0,1),F(i,0,1)])
print(f"p cnf {2*n*N*q} {len(cl)}"); print("\n".join(" ".join(map(str,c))+" 0" for c in cl))
