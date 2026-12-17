import json,itertools,sys
d=json.load(open(sys.argv[1])); S=d['strategy']; q=d['q']
P=list(itertools.product(range(q),repeat=4))
f=[[S[str(v)][''.join(map(str,y))] for y in P] for v in range(4)]
g=[[S[str(v)][''.join(map(str,x))] for x in P] for v in range(4,8)]
bad=sum(1 for xi,x in enumerate(P) for yi,y in enumerate(P) if not (any(f[i][yi]==x[i] for i in range(4)) or any(g[k][xi]==y[k] for k in range(4))))
print(sys.argv[1],"losing colourings:",bad)
