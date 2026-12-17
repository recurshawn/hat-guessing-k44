# Hat guessing on K_{4,4}: HG(K_{4,4}) = 4

This repository proves that the hat guessing number of the complete bipartite graph K_{4,4} is 4.

- With **4 colours** the players have a winning strategy. It is given explicitly in `q4/win_strategy_K44_q4.json`.
- With **5 colours** (or more) no strategy wins.

This settles the n = 4 case of the conjecture of Xiaoyu He, Yuzu Ido and Benjamin Przybocki that HG(K_{n,n}) ≤ n for every n ≥ 3 (Conjecture 5.1 in "Hat Guessing on Books and Windmills", arXiv:2010.13249; Conjecture 28 in the Electronic Journal of Combinatorics version). Before this, the only small case known was n = 3, HG(K_{3,3}) = 3, from that paper.

Both halves are proved in Lean 4. The full write-up, with the argument for the 5-colour half, is in `k44_note.md`.

## The game

Each vertex of a graph gets a hat in one of q colours. A vertex sees the colours of its neighbours but not its own, and guesses its own colour by a rule fixed in advance. The players win if, for every colouring, at least one vertex guesses right. HG(G) is the largest q for which they can win.

In Lean (`lean/K44.lean`):

```lean
def Strategy (G : SimpleGraph V) (q : ℕ) : Type _ :=
  (v : V) → (G.neighborSet v → Fin q) → Fin q

def Strategy.IsWinning (s : Strategy G q) : Prop :=
  ∀ c : V → Fin q, ∃ v, s v (fun u => c u) = c v

noncomputable def hatGuessingNumber (G : SimpleGraph V) : ℕ :=
  sSup {q | ∃ s : Strategy G q, s.IsWinning}

abbrev K44G := completeBipartiteGraph (Fin 4) (Fin 4)
```

The main theorem, in `lean/K44Win.lean`:

```lean
theorem K44Win.hatGuessingNumber_K44 : hatGuessingNumber K44G = 4
```

## What the proof trusts

| Part | Lean statement | Axioms |
|---|---|---|
| 4 colours win | `K44Win.strat_wins` | propext, Classical.choice, Quot.sound only (checked by the kernel with `decide +kernel`) |
| 5 colours lose | `K44.hatGuessingNumber_K44_le` | the three above, plus four `native_decide` checks |
| HG = 4 | `K44Win.hatGuessingNumber_K44` | the union of both |

The 5-colour half reduces the problem by hand to four finite checks, in `lean/K44Checks.lean`. Those checks run as compiled code with `native_decide`, so this half also trusts the Lean compiler, not only the kernel. Making it kernel-only is still to do. The axiom lists are in `lean/build_output.txt` and `lean/build_output_win.txt`.

## How to check it

### Quick checks in Python (seconds to minutes)

```
python3 q4/check_win.py q4/win_strategy_K44_q4.json   # brute force over all 4^8 colourings
python3 q4/verify.py q4/win_strategy_K44_q4.json      # a second, separately written checker
```

Both should report that no colouring is lost.

For the 5-colour half, the finite data behind the counting argument can be rebuilt and checked outside Lean:

```
gcc -O3 -o enum certificate/enum.c && ./enum > rows_out.txt
cmp rows_out.txt certificate/rows.txt
python3 certificate/verify_q5.py certificate/rows.txt
```

### The Lean proof

You need [elan](https://github.com/leanprover/elan). The project pins Lean `v4.37.0-rc2` and a fixed Mathlib commit (see `lean/lake-manifest.json`).

```
cd lean
lake exe cache get        # downloads prebuilt Mathlib, if available for this commit
lake build                # the four native checks take about 7 minutes
lake env lean Ax.lean     # prints the axioms of the 5-colour half
lake env lean Ax2.lean    # prints the axioms of the main theorem
```

If the Mathlib cache isn't available, `lake build` builds Mathlib from source first, which takes much longer.

## Files

- `k44_note.md`: the write-up.
- `lean/`: the Lean project. `K44.lean` is the 5-colour argument, `K44Fast.lean`, `K44FastData.lean` and `K44Checks.lean` are the finite checks, and `K44Win.lean` is the 4-colour strategy and the main theorem. `gen/` has the scripts that produced `K44FastData.lean`.
- `certificate/`: an independent C enumeration of the finite data and a Python checker for the 5-colour counting argument.
- `q4/`: the 4-colour winning strategy, two checkers, and the searches used to find it. The strategy was found by a SAT search over strategies that stay the same when every colour c is replaced by c xor 1, or by c xor 2.
- `scripts/`: the exploratory scripts and the other complete bipartite cases below.

## Other complete bipartite cases

The same tools were run on smaller cases as a check.

- **K_{2,2} and K_{3,3}:** winning 3-colour strategies were found (`scripts/cegar_K22q3_win.json`, `scripts/cegar_K33q3_win.json`), and the counting method shows again that 4 colours lose on K_{3,3} (`scripts/pipeline.py`). This reproduces the known values HG(K_{2,2}) = 3 and HG(K_{3,3}) = 3.
- **K_{3,4}:** not settled. HG(K_{3,4}) is 3 or 4. No 4-colour win was found: several symmetry classes, including the xor symmetry that gave the K_{4,4} win combined with one more symmetry, have no win, and the searches that remained ran out of time (`scripts/symbatch_K34_K44.log`, `scripts/symsearch_K34_xor.log`).

## Still open

- HG(K_{n,n}) for n ≥ 5, and the conjecture in general. Ranđelović (arXiv:2611.38352) proves it for large n.
- HG(K_{3,4}).
- A human-readable description of the 4-colour strategy.
- A kernel-only proof of the 5-colour half.

## Licence

The code, data and Lean proof in this repository are released under the Apache License 2.0, the same licence as Mathlib. See [LICENSE](LICENSE). The PDF of the note on Zenodo is released under CC BY 4.0.
