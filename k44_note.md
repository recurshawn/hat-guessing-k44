# Hat guessing on K_{4,4}: HG(K_{4,4}) = 4 (16-17 Dec 2026)

Shawn Pereira

Code, data and Lean proof: https://github.com/recurshawn/hat-guessing-k44

**Theorem (computer-assisted).** HG(K_{4,4}) = 4. The game on K_{4,4} can be won with 4 colours (section 7) and cannot be won with 5 (sections 1-6).

So the n = 4 case of the conjecture of He, Ido and Przybocki (arXiv:2010.13249) that HG(K_{n,n}) <= n for every n >= 3 holds, with equality. Before this, only n = 3 was known for small n. Ranđelović (arXiv:2611.38352) proves the conjecture for sufficiently large n. As of 17 Dec 2026, searches of arXiv, the web and GitHub found no earlier claim of either bound for K_{4,4}.

Status: the upper bound was checked by two independently written enumeration programs and a separate checker, and its Lean proof (section 6) relies on four native_decide computations. The 4-colour win is checked in Lean by the kernel alone, with no native code. The final inequality has little slack (630 against 625), so it should be read as a computer proof and checked as one.

## 1. Setup

Side A sees y in [5]^4 and side B sees x in [5]^4. B-vertex k guesses g_k(x), where g_k : [5]^4 -> [5]. For p in [5]^4, let B(p) = {x : x_i != p_i for all i}. B(p) is the set where A's guess p is wrong everywhere, and |B(p)| = 4^4 = 256.

The strategy wins if and only if, for every y, the union over k of g_k^{-1}(y_k) contains some box B(p). (A then guesses f(y) = p.)

For sets S_1..S_5, let T(S_1..S_5) be the set of points lying in at least two of them, counting repeated sets separately. Two facts are used throughout:

- **Counting:** |T| >= (|S_1| + ... + |S_5| - 625)/4. This holds because points outside T have multiplicity at most 1.
- **Disjointness:** if S_c is contained in P_c ∪ V for each c, and the P_c are pairwise disjoint, then T(S_1..S_5) is contained in V.

## 2. Peeling (the levels)

Suppose some strategy wins.

1. Fix y_2, y_3 and y_4. For each value of y_1, g_1^{-1}(y_1) together with the other three classes contains a box. The g_1-classes are disjoint, so the union V of the other three classes contains an **M-set** M = T(5 boxes).
2. Fix y_3 and y_4. Then g_3^{-1}(y_3) ∪ g_4^{-1}(y_4) contains an **L2-set** = T(5 M-sets).
3. Fix y_4. Then g_4^{-1}(y_4) contains an **L3-set** = T(5 L2-sets).
4. The 5 classes of g_4 are disjoint and each contains an L3-set. So it is enough to show that every L3-set has at least 126 points, since 5 * 126 > 625.

## 3. Bounding L2- and L3-sets

For a set S, let its box deficiency be d(S) = 256 - max over p of |S ∩ B(p)|.

**Lemma A (box part).** Let S_1..S_5 be sets with S_b ⊇ B(r_b) \ E_b, where |E_b| = e_b and the sum of the e_b is D. Then T(S) ⊇ M(r) minus at most removable(n(r), D) points. Here:

- M(r) = T(B(r_1),...,B(r_5)).
- n(r) gives, for each j, the number of points lying in exactly j of these boxes.
- A point in j boxes leaves T only if at least j - 1 of the E_b contain it. removable(n, D) is the largest number of points that removals of total size D can take out of T, found by taking the cheapest points first.

Lemma A gives |T(S)| >= |M(r)| - l, where l <= removable(n(r), D). Also, if M(r) has box deficiency d_r, then d(T(S)) <= d_r + l.

**Level 2.** For each M-set M_b, take r_b to be a best box, so e_b = d(M_b). Write D for the sum of the d(M_b). Then:

- |L2| >= max(|M(r)| - l, ceil((min total size of five M-sets with deficiencies summing to D - 625)/4)).
- d(L2) <= d_r + l.

Taking the largest l gives a finite list of (size lower bound, deficiency upper bound) pairs, one of which covers every L2-set. On its own this gives |L2| >= 219, which is the old dead end.

**Level 3.** Apply Lemma A to the five L2-sets using their own best boxes. Then:

- |L3| >= min over 5-box configurations of (|M(s)| - removable(n(s), sum of the d(L2_c))).
- |L3| >= ceil((sum of |L2_c| - 625)/4).

Minimising over all choices of five pairs from the level-2 list gives **|L3| >= 126**. The worst case has total deficiency 288 and total size 1128, where both bounds equal exactly 126.

What made the difference: an L2-set can only be small (near 219) if it lost many points, and losing points also pushes it away from every box. At level 3, the counting bound and the box bound then cannot both be weak at once. The bound was 117.5 when level 2 tracked only sizes.

## 4. The finite data and how to check it

The only computed input is the table of all 5-box configurations in [5]^4. For each configuration it lists the multiplicity profile n_0..n_5, the size |M|, and the box deficiency d(M). Column-wise colour relabelling is a symmetry, so each coordinate column is a restricted growth string (52 choices), giving 52^4 = 7,311,616 configurations and 4123 distinct rows.

- `certificate/enum.c` enumerates every ordered 4-tuple of columns with no other symmetry reduction and writes `rows.txt` (sha256 b898e7fb…5bfdca). It runs in about 30 s.
- `scripts/joint.py`, `mtypes.py` and `rprof.py` are separately written numpy enumerations that also use coordinate-permutation symmetry. They produce exactly the same profiles, (size, d) pairs and rows.
- `certificate/verify_q5.py` reads only `rows.txt`. It recomputes level 1 (min |M| = 255, max d = 34), the level-2 list and the level-3 minimum, and asserts that 5 * 126 > 625.
- `certificate/spot.py` tests the level-2 lemma on 3000 random and clustered configurations, with no violations. In those tests the smallest actual L2-set had 256 points.

To check:
```
gcc -O3 -o enum certificate/enum.c && ./enum > rows.txt
python3 certificate/verify_q5.py rows.txt
```

## 5. Check of the method on cases with known answers

`scripts/pipeline.py` runs the same chain for small cases:

- **(m, q) = (2, 3), (3, 3), (4, 3):** these games are winnable, and the chain correctly finds no contradiction.
- **(3, 4):** the chain proves that 4 colours lose on K_{3,3}, the known HG(K_{3,3}) = 3. An exact search (`scripts/k33exact2.py`) also gives min |L2| >= 18 there.
- **(4, 4):** the bound is 0, so the method says nothing about 4 colours.

Winning 3-colour strategies for K_{2,2} and K_{3,3} were also found by a SAT search (`scripts/cegar.py`, saved as `scripts/cegar_K22q3_win.json` and `scripts/cegar_K33q3_win.json`), and a brute-force check confirms that each wins on every colouring. Together with the (3, 4) run above, this reproduces the known values HG(K_{2,2}) = 3 and HG(K_{3,3}) = 3 with the same tools.

## 6. Lean proof

`lean/` holds a Lean 4 proof (Lean v4.37.0-rc2, Mathlib at the commit in `lake-manifest.json`) of

```
theorem K44.hatGuessingNumber_K44_le : hatGuessingNumber K44G ≤ 4
```

where `K44G = completeBipartiteGraph (Fin 4) (Fin 4)`, a strategy gives each vertex a guess from the colours of its neighbours, and a strategy wins if every colouring has a vertex that guesses its own colour. The supporting result `K44.no_winning_five` says no 5-colour strategy wins.

- `K44.lean` proves by hand the peeling step, the counting bound Σ|S_c| ≤ 625 + 4|T|, Lemma A, the deficiency and size bounds, invariance of the row key under colour relabelling in each coordinate and under coordinate permutations, the reduction of every configuration to a canonical one, the dynamic-programming steps for levels 2 and 3, and the final count 5 · 126 = 630 > 625.
- `K44Fast.lean` and `K44FastData.lean` contain the finite checks, compiled natively. `K44Checks.lean` runs four of them with `native_decide`: every canonical configuration (341,055 after sorting columns) has its key in the row table, every column reduces to one of the 52 canonical columns, every table row passes the level-2 and level-3 inequalities, and the DP tables satisfy their step inequalities.
- `gen/gen.py` writes `K44FastData.lean` from `gen/rr.txt` (rows from `wit2.c`). `gen/leansim.py` recomputes the same formulas in Python and also gets 126.

`#print axioms` (in `build_output.txt`) shows propext, Classical.choice and Quot.sound, plus one axiom for each of the four `native_decide` calls. So the proof trusts the Lean compiler for those four computations, as well as the kernel. Building from scratch takes about 7 minutes for the checks once Mathlib is built.

To check:
```
cd lean && lake build K44 && lake env lean Ax.lean
```

## 7. A winning strategy with 4 colours

`q4/win_strategy_K44_q4.json` gives each of the 8 vertices a table of 256 guesses, one for each colouring of its 4 neighbours. In every one of the 4^8 = 65,536 colourings, at least one vertex guesses its own colour. The number of right guesses per colouring ranges from 1 to 5.

- **How it was found:** a SAT search over strategies that don't change when every colour c is replaced by c xor 1, or by c xor 2, on all vertices at once (`q4/symsearch.py 4 4 4 --gens xor1,xor2`, 2,048 variables, solved by CaDiCaL in minutes). Without that symmetry, the full SAT instance and local search found nothing in about 30 minutes each. With other symmetry groups (rotating the vertices, swapping the sides) the instances were unsatisfiable.
- **Checks:** `q4/check_win.py` is a plain brute force over all 65,536 colourings, and `q4/verify.py` is a second, separately written checker. Both find no losing colouring.
- **Lean:** `lean/K44Win.lean` stores the tables as base-4 numbers and proves `strat_wins` by `decide +kernel`, so this half uses only propext, Classical.choice and Quot.sound. It then combines this with section 6 to prove

```
theorem K44Win.hatGuessingNumber_K44 : hatGuessingNumber K44G = 4
```

## 8. What is still open

- HG(K_{n,n}) for n >= 5, and whether the conjecture HG(K_{n,n}) <= n holds in general. Ranđelović proves it only for large n.
- HG(K_{3,4}). It is 3 or 4, since K_{3,3} is a subgraph and K_{3,4} is a subgraph of K_{4,4}, and we found no published value. A 4-colour win on K_{3,4} was searched for but not settled: strategies invariant under rotating and transposing each side, with or without colour negation, and strategies invariant under negation alone, have no win, and the search over strategies invariant under xor 1 timed out after 5 minutes (`scripts/symbatch_K34_K44.log`). On 17 Dec the xor 1 and xor 2 symmetry that gave the K_{4,4} win was tried on K_{3,4}: adding any one of rotate A, rotate B, swap two A vertices, swap two B vertices, both swaps, or negation gives no win, while the xor 1 and xor 2 search itself and the shift-by-one colour search ran about 64 and 40 minutes with no answer (`scripts/symsearch_K34_xor.log`).
- A human-readable description of the 4-colour strategy. Only the tables and their xor symmetry are known so far.

Earlier dead ends and search scripts are kept in `scripts/` and `q4/`.
