# Independent brute-force check of the 4-colour winning strategy on K_{4,4}.
# Vertices 0-3 are one side, 4-7 the other. strategy[v][s] is v's guess when its
# neighbours (the other side, in increasing order) wear colours s.
import json, sys
S = json.load(open(sys.argv[1] if len(sys.argv) > 1 else "win_strategy_K44_q4.json"))["strategy"]
lose = 0
for n in range(4 ** 8):
    col = [(n >> (2 * t)) & 3 for t in range(8)]
    A, B = col[:4], col[4:]
    sA, sB = "".join(map(str, A)), "".join(map(str, B))
    right = sum(S[str(v)][sB] == A[v] for v in range(4)) + sum(S[str(4 + k)][sA] == B[k] for k in range(4))
    lose += right == 0
print("colourings where nobody guesses right:", lose, "of", 4 ** 8)
