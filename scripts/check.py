# Independent brute-force check of a hat-guessing strategy on K_{m,n}: every colouring has a correct guess.
import json, itertools, sys
d=json.load(open(sys.argv[1])); m,n,q=d["m"],d["n"],d["q"]; S=d["strategy"]; N=m+n
assert len(S)==N
for v in range(N):
    k=n if v<m else m
    assert len(S[str(v)])==q**k and all(0<=g<q for g in S[str(v)].values())
bad=0
for col in itertools.product(range(q),repeat=N):
    a="".join(map(str,col[:m])); b="".join(map(str,col[m:]))
    if not any(S[str(v)][b if v<m else a]==col[v] for v in range(N)): bad+=1
print(f"K_{{{m},{n}}} q={q}: {q**N} colourings checked, {bad} with no correct guess ->", "WIN" if bad==0 else "NOT A WIN")
