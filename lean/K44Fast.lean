import K44FastData

/-!
# Fast finite checks for the `K_{4,4}` proof

Everything here uses only Lean core, so that this module can be compiled to native code
(`precompileModules`) and the `native_decide` calls in `K44.lean` run quickly. The file
`K44.lean` proves that the quantities computed here agree with the mathematical definitions.
-/

namespace K44Fast

/-- A point of `[5]^4`. -/
abbrev Pt := Fin 4 → Fin 5

@[inline] def sum5 (f : Fin 5 → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4

def mk4 (a b c d : Fin 5) : Pt := fun i =>
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

/-- Sum of `h` over all of `[5]^4`. -/
def sumPt (h : Pt → Nat) : Nat :=
  sum5 fun a => sum5 fun b => sum5 fun c => sum5 fun d => h (mk4 a b c d)

/-- `x` lies in the box of `p`: it differs from `p` in every coordinate. -/
def InB (p x : Pt) : Prop := x 0 ≠ p 0 ∧ x 1 ≠ p 1 ∧ x 2 ≠ p 2 ∧ x 3 ≠ p 3

instance (p x : Pt) : Decidable (InB p x) := by unfold InB; infer_instance

/-- Number of the five boxes `B(r c)` containing `x`. -/
def multC (r : Fin 5 → Pt) (x : Pt) : Nat := sum5 fun c => if InB (r c) x then 1 else 0

def mszC (r : Fin 5 → Pt) : Nat := sumPt fun x => if 2 ≤ multC r x then 1 else 0

def QC (t : Nat) (r : Fin 5 → Pt) : Nat :=
  sumPt fun x => if 2 ≤ multC r x then t + 1 - multC r x else 0

def defC (r : Fin 5 → Pt) (w : Pt) : Nat :=
  sumPt fun x => if InB w x ∧ ¬ 2 ≤ multC r x then 1 else 0

/-- The row of a configuration together with a witness box. -/
def keyC (r : Fin 5 → Pt) (w : Pt) : Nat × Nat × Nat × Nat × Nat :=
  (mszC r, QC 2 r, QC 3 r, QC 4 r, defC r w)

/-- All five sums at once, packed in base `4096`, so that the multiplicities are computed once. -/
def packed (r : Fin 5 → Pt) (w : Pt) (x : Pt) : Nat :=
  if 2 ≤ multC r x then
    1 + 4096 * (3 - multC r x) + 16777216 * (4 - multC r x) + 68719476736 * (5 - multC r x)
  else if InB w x then 281474976710656 else 0

def unpack (P : Nat) : Nat × Nat × Nat × Nat × Nat :=
  (P % 4096, P / 4096 % 4096, P / 16777216 % 4096, P / 68719476736 % 4096, P / 281474976710656)

def keyF (r : Fin 5 → Pt) (w : Pt) : Nat × Nat × Nat × Nat × Nat := unpack (sumPt (packed r w))

/-- Value `c` of the restricted growth string number `j`. -/
def rg (j : Nat) (c : Fin 5) : Fin 5 := ⟨(rgsA[j]!)[c.val]! % 5, Nat.mod_lt _ (by decide)⟩

/-- The configuration whose four columns are the restricted growth strings `a, b, c, d`,
as a table of 20 entries (entry `4 * cc + i` is coordinate `i` of box `cc`). -/
def cfgA (a b c d : Nat) : Array (Fin 5) := Array.ofFn (n := 20) fun k =>
  rg (#[a, b, c, d][k.val % 4]!) ⟨k.val / 4 % 5, Nat.mod_lt _ (by decide)⟩

def cfgOf (t : Array (Fin 5)) : Fin 5 → Pt := fun cc i => t[cc.val * 4 + i.val]!

/-- A point stored as an array of four numbers. -/
def ofA (w : Array Nat) : Pt := fun i => ⟨w[i.val]! % 5, Nat.mod_lt _ (by decide)⟩

def dec (k : Nat) : Pt :=
  mk4 ⟨k % 5, Nat.mod_lt _ (by decide)⟩ ⟨k / 5 % 5, Nat.mod_lt _ (by decide)⟩
    ⟨k / 25 % 5, Nat.mod_lt _ (by decide)⟩ ⟨k / 125 % 5, Nat.mod_lt _ (by decide)⟩

/-- A witness box: the best of the five configuration boxes and the box built from the least
frequent value in each coordinate. Only its deficiency matters, and that is recomputed by
`defC` in the check, so nothing needs to be proved about this function. -/
def witA (r : Fin 5 → Pt) : Array Nat := Id.run do
  let mut cnt : Array Nat := Array.replicate 20 0
  let mut mv : Array Bool := Array.replicate 625 false
  for k in [0:625] do
    if 2 ≤ multC r (dec k) then
      mv := mv.set! k true
      cnt := cnt.modify (k % 5) (· + 1)
      cnt := cnt.modify (5 + k / 5 % 5) (· + 1)
      cnt := cnt.modify (10 + k / 25 % 5) (· + 1)
      cnt := cnt.modify (15 + k / 125 % 5) (· + 1)
  let mut s2 : Array Nat := Array.replicate 4 0
  for i in [0:4] do
    let mut best := 0
    for v in [1:5] do
      if cnt[5 * i + v]! < cnt[5 * i + best]! then best := v
    s2 := s2.set! i best
  let s2p : Pt := fun i => ⟨s2[i.val]! % 5, Nat.mod_lt _ (by decide)⟩
  let defi : Pt → Nat := fun p => Id.run do
    let mut n := 0
    for k in [0:625] do
      if InB p (dec k) ∧ mv[k]! = false then n := n + 1
    return n
  let mut bp : Array Nat := s2
  let mut bd := defi s2p
  for c in [0:5] do
    let p := r ⟨c % 5, Nat.mod_lt _ (by decide)⟩
    let dp := defi p
    if dp < bd then
      bp := #[(p 0).val, (p 1).val, (p 2).val, (p 3).val]
      bd := dp
  return bp

def okCfg (a b c d : Nat) : Bool :=
  let t := cfgA a b c d
  let r := cfgOf t
  let w := ofA (witA r)
  decide (∀ cc : Fin 5, r cc 0 = rg a cc ∧ r cc 1 = rg b cc ∧ r cc 2 = rg c cc ∧ r cc 3 = rg d cc) &&
  decide (keyF r w ∈ ROWS)

/-- The table check over all sorted quadruples `a ≤ b ≤ c ≤ d < n` of restricted growth strings. -/
def allOKn (n : Nat) : Bool :=
  (List.range n).all fun a => (List.range n).all fun b => (List.range n).all fun c =>
    (List.range n).all fun d => if a ≤ b ∧ b ≤ c ∧ c ≤ d then okCfg a b c d else true

def allOK (_ : Unit) : Bool := allOKn 52

/-! ### Canonical form of one column -/

def decCol (n : Nat) : Fin 5 → Fin 5 := fun c => ⟨n / 5 ^ c.val % 5, Nat.mod_lt _ (by decide)⟩

/-- Relabel the values of a column in order of first appearance; returns the relabelling table
(values not used get the remaining labels) and the index of the resulting string. -/
def canon (col : Fin 5 → Fin 5) : Array Nat × Nat := Id.run do
  let mut L : Array Nat := Array.replicate 5 5
  let mut nxt := 0
  for c in [0:5] do
    let v := (col ⟨c % 5, Nat.mod_lt _ (by decide)⟩).val
    if L[v]! = 5 then
      L := L.set! v nxt
      nxt := nxt + 1
  for v in [0:5] do
    if L[v]! = 5 then
      L := L.set! v nxt
      nxt := nxt + 1
  let s : Array Nat := (List.range 5).toArray.map fun c => L[(col ⟨c % 5, Nat.mod_lt _ (by decide)⟩).val]!
  let mut j := 52
  for i in [0:52] do
    if rgsA[i]! = s then j := i
  return (L, j)

def lab (L : Array Nat) (v : Fin 5) : Fin 5 := ⟨L[v.val]! % 5, Nat.mod_lt _ (by decide)⟩

def colGood (col : Fin 5 → Fin 5) : Bool :=
  decide ((canon col).2 < 52 ∧ (∀ u v : Fin 5, lab (canon col).1 u = lab (canon col).1 v → u = v) ∧
    ∀ c, lab (canon col).1 (col c) = rg (canon col).2 c)

def colsOK (_ : Unit) : Bool := (List.range 3125).all fun n => colGood (decCol n)

/-! ### Row checks and the two dynamic programmes -/

def ell (m q2 q3 q4 X : Nat) : Nat :=
  min m (min X (min ((X + q2) / 2) (min ((X + q3) / 3) ((X + q4) / 4))))

def rowOK : Nat × Nat × Nat × Nat × Nat → Bool
  | (m, q2, q3, q4, d) =>
    decide (d ≤ 34) && decide (F1[d]! ≤ m) &&
    (List.range 171).all (fun D =>
      decide (G[min 256 (d + ell m q2 q3 q4 D)]! ≤
        max (m - ell m q2 q3 q4 D) ((F5[D]! - 625 + 3) / 4))) &&
    (List.range 1281).all (fun E =>
      decide (126 ≤ max (m - ell m q2 q3 q4 E) ((K5[E]! - 625 + 3) / 4)))

def rowsOK (_ : Unit) : Bool := ROWS.all rowOK

def FA : Array (Array Nat) := #[#[], F1, F2, F3, F4, F5]
def KA : Array (Array Nat) := #[#[], K1, K2, K3, K4, K5]

def stepOK (A : Array (Array Nat)) (N nb : Nat) : Bool :=
  [1, 2, 3, 4].all fun k => (List.range (N + 1)).all fun a => (List.range nb).all fun b =>
    if a + b ≤ N then decide (A[k + 1]![a + b]! ≤ A[k]![a]! + A[1]![b]!) else true

def dpOK (_ : Unit) : Bool :=
  stepOK FA 170 35 && stepOK KA 1280 257 && (List.range 257).all fun b => decide (K1[b]! = G[b]!)

end K44Fast
