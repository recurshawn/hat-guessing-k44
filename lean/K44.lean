import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import K44Checks

/-!
# Five colours lose the hat guessing game on `K_{4,4}`

We prove that in the ordinary hat guessing game on the complete bipartite graph `K_{4,4}` with
5 colours there is no winning strategy, so `HG(K_{4,4}) ≤ 4`.

## The argument

Write `[5]^4` for the hat colourings of one side. Left vertex `i` guesses `f i y` from the right
colouring `y`, right vertex `k` guesses `g k x` from the left colouring `x`. Fix `y`. The left
colourings on which no left vertex is right form the box `B(p) = {x | ∀ i, x i ≠ p i}` with
`p i = f i y`, so this box must lie in `⋃ k, {x | g k x = y k}`.

For five finsets `S c`, let `T S` be the set of points that lie in at least two of them.
*Peeling*: if `S c ⊆ P c ∪ V` with the `P c` pairwise disjoint, then `T S ⊆ V`. Peeling off the
right vertices 3, 2 and 1 in turn shows that `{x | g 0 x = a}` contains a set of the form
`T (b ↦ T (e ↦ T (c ↦ B(r b e c))))`. We show every such set has at least 126 points
(`level3`). The five sets `{x | g 0 x = a}` are disjoint, so `5 * 126 = 630 ≤ 625`, which is
false.

The bound 126 combines
* the count `∑ c, |S c| ≤ 625 + 4 |T S|` (`sum_card_le`),
* a bound on how much of `M(r) = T (c ↦ B(r c))` is lost when each box `B(r c)` is replaced by a
  set that misses few of its points (`lossA`, `lost_le`), and
* a finite table of all possible `(|M(r)|, Q₂, Q₃, Q₄, d)`, checked by computer
  (`exists_key`, using the checks in `K44Checks`).

The finite checks are run by `native_decide` on natively compiled code, so the proof depends on
the axiom `Lean.ofReduceBool` as well as the usual three.
-/

open Finset K44Fast

namespace K44

/-! ### Basic definitions -/

/-- The box of `p`: the points that differ from `p` in every coordinate. -/
def box (p : Pt) : Finset Pt := univ.filter fun x => ∀ i, x i ≠ p i

/-- In how many of the five sets `x` lies. -/
def mult (S : Fin 5 → Finset Pt) (x : Pt) : ℕ := (univ.filter fun c => x ∈ S c).card

/-- The points lying in at least two of the five sets. -/
def T (S : Fin 5 → Finset Pt) : Finset Pt := univ.filter fun x => 2 ≤ mult S x

/-- The points lying in at least two of the boxes `B(r c)`. -/
def M (r : Fin 5 → Pt) : Finset Pt := T fun c => box (r c)

/-- `Q t r = ∑_{x ∈ M r} (t + 1 - mult x)`. -/
def Q (t : ℕ) (r : Fin 5 → Pt) : ℕ := ∑ x ∈ M r, (t + 1 - mult (fun c => box (r c)) x)

/-- The row of `r` with witness box `w`: `(|M r|, Q 2 r, Q 3 r, Q 4 r, |B(w) \ M r|)`. -/
def key (r : Fin 5 → Pt) (w : Pt) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((M r).card, Q 2 r, Q 3 r, Q 4 r, (box w \ M r).card)

theorem mem_box {p x : Pt} : x ∈ box p ↔ ∀ i, x i ≠ p i := by simp [box]

theorem mem_T {S : Fin 5 → Finset Pt} {x : Pt} : x ∈ T S ↔ 2 ≤ mult S x := by simp [T]

theorem card_univ_pt : (univ : Finset Pt).card = 625 := by
  simp [Finset.card_univ]

theorem card_box (p : Pt) : (box p).card = 256 := by
  have : box p = Fintype.piFinset fun i => univ.erase (p i) := by
    ext x; simp [box, Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  simp [Finset.card_erase_of_mem]

theorem mult_le (S : Fin 5 → Finset Pt) (x : Pt) : mult S x ≤ 5 :=
  (card_le_univ _).trans (by simp)

theorem card_eq_sum_ite (s : Finset Pt) : s.card = ∑ x, if x ∈ s then 1 else 0 := by
  rw [Finset.sum_boole]; simp

/-! ### Peeling and counting -/

/-- If `S c ⊆ P c ∪ V` with the `P c` pairwise disjoint, every point in two of the `S c` is in `V`. -/
theorem peel (S P : Fin 5 → Finset Pt) (V : Finset Pt) (hS : ∀ c, S c ⊆ P c ∪ V)
    (hP : ∀ c c', c ≠ c' → Disjoint (P c) (P c')) : T S ⊆ V := by
  intro x hx
  rw [mem_T, mult] at hx
  obtain ⟨c, hc, c', hc', hne⟩ := Finset.one_lt_card.1 hx
  simp only [mem_filter, mem_univ, true_and] at hc hc'
  by_contra hxV
  have h1 : x ∈ P c := by
    have := hS c hc; rw [mem_union] at this; tauto
  have h2 : x ∈ P c' := by
    have := hS c' hc'; rw [mem_union] at this; tauto
  exact Finset.disjoint_left.1 (hP c c' hne) h1 h2

theorem sum_card_eq_sum_mult (S : Fin 5 → Finset Pt) : ∑ c, (S c).card = ∑ x, mult S x := by
  simp only [mult, card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => card_eq_sum_ite _

/-- The counting bound `∑ c, |S c| ≤ 625 + 4 |T S|`. -/
theorem sum_card_le (S : Fin 5 → Finset Pt) : ∑ c, (S c).card ≤ 625 + 4 * (T S).card := by
  rw [sum_card_eq_sum_mult, card_eq_sum_ite (T S), Finset.mul_sum]
  have h : ∀ x, mult S x ≤ 1 + 4 * (if x ∈ T S then 1 else 0) := by
    intro x
    have := mult_le S x
    by_cases hx : x ∈ T S
    · simp [hx]; omega
    · rw [mem_T] at hx; simp [mem_T, hx]; omega
  calc ∑ x, mult S x ≤ ∑ x, (1 + 4 * (if x ∈ T S then 1 else 0)) := Finset.sum_le_sum fun x _ => h x
    _ = 625 + ∑ x, 4 * (if x ∈ T S then 1 else 0) := by
      rw [Finset.sum_add_distrib]; simp

theorem le_card_T (S : Fin 5 → Finset Pt) (X : ℕ) (hX : X ≤ ∑ c, (S c).card) :
    (X - 625 + 3) / 4 ≤ (T S).card := by
  have := sum_card_le S; omega

/-! ### What is lost when the boxes are replaced by smaller sets -/

theorem lossA (r : Fin 5 → Pt) (S : Fin 5 → Finset Pt) (t : ℕ) :
    t * (M r \ T S).card ≤
      ∑ b, (box (r b) \ S b).card + ∑ x ∈ M r, (t + 1 - mult (fun c => box (r c)) x) := by
  set k : Pt → ℕ := fun x => (univ.filter fun b => x ∈ box (r b) ∧ x ∉ S b).card with hk
  have hsum : ∑ b, (box (r b) \ S b).card = ∑ x, k x := by
    simp only [hk, card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [card_eq_sum_ite]; simp [mem_sdiff]
  have hpt : ∀ x ∈ M r \ T S, t ≤ k x + (t + 1 - mult (fun c => box (r c)) x) := by
    intro x hx
    rw [mem_sdiff, M, mem_T, mem_T] at hx
    have h1 : mult (fun c => box (r c)) x ≤ k x + mult S x := by
      simp only [mult, hk]
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro b hb
      simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
      by_cases hbS : x ∈ S b
      · exact Or.inr hbS
      · exact Or.inl ⟨hb, hbS⟩
    omega
  rw [hsum]
  calc t * (M r \ T S).card = ∑ x ∈ M r \ T S, t := by simp [mul_comm]
    _ ≤ ∑ x ∈ M r \ T S, (k x + (t + 1 - mult (fun c => box (r c)) x)) := Finset.sum_le_sum hpt
    _ = ∑ x ∈ M r \ T S, k x + ∑ x ∈ M r \ T S, (t + 1 - mult (fun c => box (r c)) x) :=
      Finset.sum_add_distrib
    _ ≤ ∑ x, k x + ∑ x ∈ M r, (t + 1 - mult (fun c => box (r c)) x) :=
      add_le_add (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
        (Finset.sum_le_sum_of_subset sdiff_subset)

theorem Q_one (r : Fin 5 → Pt) : ∑ x ∈ M r, (1 + 1 - mult (fun c => box (r c)) x) = 0 := by
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [M, mem_T] at hx; omega

theorem lost_le (r : Fin 5 → Pt) (S : Fin 5 → Finset Pt) (D : ℕ)
    (hD : ∑ b, (box (r b) \ S b).card ≤ D) :
    (M r \ T S).card ≤ ell (M r).card (Q 2 r) (Q 3 r) (Q 4 r) D := by
  have h1 := lossA r S 1
  have h2 := lossA r S 2
  have h3 := lossA r S 3
  have h4 := lossA r S 4
  rw [Q_one] at h1
  have hc : (M r \ T S).card ≤ (M r).card := card_le_card sdiff_subset
  simp only [ell]
  refine le_min hc (le_min (by omega) (le_min ?_ (le_min ?_ ?_)))
  · rw [Nat.le_div_iff_mul_le (by norm_num)]; simp only [Q] at *; linarith
  · rw [Nat.le_div_iff_mul_le (by norm_num)]; simp only [Q] at *; linarith
  · rw [Nat.le_div_iff_mul_le (by norm_num)]; simp only [Q] at *; linarith

theorem defic_le (r : Fin 5 → Pt) (S : Fin 5 → Finset Pt) (w : Pt) :
    (box w \ T S).card ≤ (box w \ M r).card + (M r \ T S).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  rw [mem_sdiff] at hx
  rw [mem_union, mem_sdiff, mem_sdiff]
  by_cases h : x ∈ M r
  · exact Or.inr ⟨h, hx.2⟩
  · exact Or.inl ⟨hx.1, h⟩

theorem size_le (r : Fin 5 → Pt) (S : Fin 5 → Finset Pt) :
    (M r).card - (M r \ T S).card ≤ (T S).card := by
  have := card_sdiff_add_card_inter (M r) (T S)
  have : (M r ∩ T S).card ≤ (T S).card := card_le_card inter_subset_right
  omega

theorem defic_le_256 (w : Pt) (L : Finset Pt) : (box w \ L).card ≤ 256 :=
  (card_le_card sdiff_subset).trans (card_box w).le

/-! ### Linking the definitions to the compiled checks -/

theorem mem_box_iff_InB {p x : Pt} : x ∈ box p ↔ InB p x := by
  rw [mem_box]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> assumption

theorem sum_fin5 (f : Fin 5 → ℕ) : ∑ i, f i = sum5 f := by
  simp [sum5, Fin.sum_univ_five]

/-- `[5]^4` as a product of four copies of `[5]`. -/
def e4 : Fin 5 × Fin 5 × Fin 5 × Fin 5 ≃ Pt where
  toFun p := mk4 p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv p := by obtain ⟨a, b, c, d⟩ := p; simp [mk4]
  right_inv x := by funext i; fin_cases i <;> simp [mk4]

theorem sum_pt (h : Pt → ℕ) : ∑ x, h x = sumPt h := by
  rw [← Fintype.sum_equiv e4 (fun p => h (e4 p)) h (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, sum_fin5]
  rfl

theorem mult_eq (r : Fin 5 → Pt) (x : Pt) : mult (fun c => box (r c)) x = multC r x := by
  rw [mult, card_filter, sum_fin5, multC]
  simp only [mem_box_iff_InB]

theorem M_eq (r : Fin 5 → Pt) : M r = univ.filter fun x => 2 ≤ multC r x := by
  ext x; simp [M, mem_T, mult_eq]

theorem Q_le (t : ℕ) (r : Fin 5 → Pt) : Q t r ≤ (t - 1) * (M r).card := by
  rw [Q, mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
  rw [M, mem_T] at hx; omega

theorem card_M_le (r : Fin 5 → Pt) : (M r).card ≤ 625 := card_univ_pt ▸ card_le_univ _

theorem unpack_eq (A B C D E : ℕ) (hA : A < 4096) (hB : B < 4096) (hC : C < 4096)
    (hD : D < 4096) :
    unpack (A + 4096 * B + 16777216 * C + 68719476736 * D + 281474976710656 * E) =
      (A, B, C, D, E) := by
  simp only [unpack]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> dsimp only <;> omega

theorem sum_lin5 (a b c d e : Pt → ℕ) (k1 k2 k3 k4 : ℕ) :
    ∑ x, (a x + k1 * b x + k2 * c x + k3 * d x + k4 * e x) =
      ∑ x, a x + k1 * ∑ x, b x + k2 * ∑ x, c x + k3 * ∑ x, d x + k4 * ∑ x, e x := by
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

set_option maxRecDepth 100000 in
theorem keyF_eq (r : Fin 5 → Pt) (w : Pt) : keyF r w = key r w := by
  have hpt : ∀ x, packed r w x =
      (if 2 ≤ multC r x then 1 else 0) + 4096 * (if 2 ≤ multC r x then 3 - multC r x else 0) +
      16777216 * (if 2 ≤ multC r x then 4 - multC r x else 0) +
      68719476736 * (if 2 ≤ multC r x then 5 - multC r x else 0) +
      281474976710656 * (if InB w x ∧ ¬ 2 ≤ multC r x then 1 else 0) := by
    intro x
    unfold packed
    by_cases h : 2 ≤ multC r x
    · simp [h]
    · by_cases hb : InB w x <;> simp [h, hb]
  have hA : ∑ x, (if 2 ≤ multC r x then 1 else 0) = (M r).card := by
    rw [M_eq, Finset.sum_boole, Nat.cast_id]
  have hQ : ∀ t, ∑ x, (if 2 ≤ multC r x then t + 1 - multC r x else 0) = Q t r := by
    intro t
    rw [Q, M_eq, Finset.sum_filter]
    simp only [mult_eq]
  have hE : ∑ x, (if InB w x ∧ ¬ 2 ≤ multC r x then 1 else 0) = (box w \ M r).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    refine congrArg Finset.card ?_
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, M_eq, mem_box_iff_InB]
  have hsum : sumPt (packed r w) = (M r).card + 4096 * Q 2 r + 16777216 * Q 3 r +
      68719476736 * Q 4 r + 281474976710656 * (box w \ M r).card := by
    rw [← sum_pt (packed r w), Finset.sum_congr rfl fun x _ => hpt x, sum_lin5, hA, hE,
      hQ 2, hQ 3, hQ 4]
  have b1 := card_M_le r
  have b2 := Q_le 2 r
  have b3 := Q_le 3 r
  have b4 := Q_le 4 r
  have b5 := defic_le_256 w (M r)
  norm_num at b2 b3 b4
  rw [keyF, hsum, unpack_eq _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  rfl

/-! ### Symmetry: relabelling colours in each coordinate, and permuting coordinates -/

section Symmetry

variable (φ : Pt ≃ Pt) (hφ : ∀ p x : Pt, (∀ i, φ x i ≠ φ p i) ↔ (∀ i, x i ≠ p i))
include hφ

theorem mult_map (r : Fin 5 → Pt) (x : Pt) :
    mult (fun c => box (φ (r c))) (φ x) = mult (fun c => box (r c)) x := by
  simp only [mult, mem_box, hφ]

theorem box_map (p : Pt) : box (φ p) = (box p).map φ.toEmbedding := by
  ext y
  rw [Finset.mem_map_equiv, ← φ.apply_symm_apply y, mem_box, hφ, φ.symm_apply_apply, mem_box]

theorem M_map (r : Fin 5 → Pt) : M (fun c => φ (r c)) = (M r).map φ.toEmbedding := by
  ext y
  rw [Finset.mem_map_equiv, M, mem_T, ← φ.apply_symm_apply y, mult_map φ hφ, φ.symm_apply_apply,
    M, mem_T]

theorem key_map (r : Fin 5 → Pt) (w : Pt) : key (fun c => φ (r c)) (φ w) = key r w := by
  simp only [key, Q, M_map φ hφ, card_map, Finset.sum_map, Equiv.coe_toEmbedding, mult_map φ hφ]
  rw [box_map φ hφ, ← Finset.map_sdiff, card_map]

end Symmetry

/-- Relabel the colours of each coordinate. -/
def valPerm (σ : Fin 4 → Equiv.Perm (Fin 5)) : Pt ≃ Pt := Equiv.piCongrRight σ

theorem valPerm_spec (σ : Fin 4 → Equiv.Perm (Fin 5)) (p x : Pt) :
    (∀ i, valPerm σ x i ≠ valPerm σ p i) ↔ (∀ i, x i ≠ p i) := by
  simp [valPerm, Equiv.piCongrRight_apply, (σ _).injective.ne_iff]

/-- Permute the coordinates. -/
def coordPerm (τ : Equiv.Perm (Fin 4)) : Pt ≃ Pt where
  toFun x := x ∘ τ
  invFun x := x ∘ τ.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem coordPerm_spec (τ : Equiv.Perm (Fin 4)) (p x : Pt) :
    (∀ i, coordPerm τ x i ≠ coordPerm τ p i) ↔ (∀ i, x i ≠ p i) := by
  simp only [coordPerm, Equiv.coe_fn_mk, Function.comp]
  exact ⟨fun h i => by simpa using h (τ.symm i), fun h i => h _⟩

/-! ### The finite table -/

theorem cols_spec (col : Fin 5 → Fin 5) :
    ∃ σ : Equiv.Perm (Fin 5), ∃ j, j < 52 ∧ ∀ c, σ (col c) = rg j c := by
  have hall := colsOK_true
  simp only [colsOK, List.all_eq_true, List.mem_range] at hall
  set n := (col 0).val + 5 * (col 1).val + 25 * (col 2).val + 125 * (col 3).val +
    625 * (col 4).val with hn
  have hlt : n < 3125 := by
    have := (col 0).isLt; have := (col 1).isLt; have := (col 2).isLt; have := (col 3).isLt
    have := (col 4).isLt; omega
  have hdec : decCol n = col := by
    have := (col 0).isLt; have := (col 1).isLt; have := (col 2).isLt; have := (col 3).isLt
    have := (col 4).isLt
    funext c; apply Fin.ext
    fin_cases c <;> simp [decCol] <;> omega
  have hg := hall n hlt
  rw [hdec] at hg
  simp only [colGood, decide_eq_true_eq] at hg
  obtain ⟨hj, hinj, hcol⟩ := hg
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 fun u v h => hinj u v h),
    (canon col).2, hj, fun c => hcol c⟩

theorem allOK_spec (a b c d : ℕ) (ha : a < 52) (hb : b < 52) (hc : c < 52) (hd : d < 52)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : okCfg a b c d = true := by
  have h := allOK_true
  simp only [allOK, allOKn, List.all_eq_true, List.mem_range] at h
  have := h a ha b hb c hc d hd
  simpa [hab, hbc, hcd] using this

theorem okCfg_spec {a b c d : ℕ} (h : okCfg a b c d = true) :
    (∀ cc : Fin 5, cfgOf (cfgA a b c d) cc 0 = rg a cc ∧ cfgOf (cfgA a b c d) cc 1 = rg b cc ∧
      cfgOf (cfgA a b c d) cc 2 = rg c cc ∧ cfgOf (cfgA a b c d) cc 3 = rg d cc) ∧
    keyF (cfgOf (cfgA a b c d)) (ofA (witA (cfgOf (cfgA a b c d)))) ∈ ROWS := by
  simpa [okCfg] using h

/-- Every configuration of five boxes has a witness box whose row is in the table. -/
theorem exists_key (r : Fin 5 → Pt) : ∃ w, key r w ∈ ROWS := by
  choose σ j hj hσ using fun i => cols_spec (fun c => r c i)
  set r1 : Fin 5 → Pt := fun c => valPerm σ (r c) with hr1def
  have hr1 : ∀ c i, r1 c i = rg (j i) c := fun c i => hσ i c
  let jn : Fin 4 → ℕ := fun i => j i
  set τ := Tuple.sort jn with hτ
  have hmono : Monotone (jn ∘ τ) := Tuple.monotone_sort jn
  set r2 : Fin 5 → Pt := fun c => coordPerm τ (r1 c) with hr2def
  have hr2 : ∀ c i, r2 c i = rg (j (τ i)) c := fun c i => hr1 c (τ i)
  have h01 : j (τ 0) ≤ j (τ 1) := hmono (by decide : (0 : Fin 4) ≤ 1)
  have h12 : j (τ 1) ≤ j (τ 2) := hmono (by decide : (1 : Fin 4) ≤ 2)
  have h23 : j (τ 2) ≤ j (τ 3) := hmono (by decide : (2 : Fin 4) ≤ 3)
  obtain ⟨hcfg, hkey⟩ := okCfg_spec (allOK_spec _ _ _ _ (hj _) (hj _) (hj _) (hj _) h01 h12 h23)
  have hr2eq : r2 = cfgOf (cfgA (j (τ 0)) (j (τ 1)) (j (τ 2)) (j (τ 3))) := by
    funext cc i
    obtain ⟨e0, e1, e2, e3⟩ := hcfg cc
    fin_cases i
    · exact (hr2 cc 0).trans e0.symm
    · exact (hr2 cc 1).trans e1.symm
    · exact (hr2 cc 2).trans e2.symm
    · exact (hr2 cc 3).trans e3.symm
  set w2 := ofA (witA (cfgOf (cfgA (j (τ 0)) (j (τ 1)) (j (τ 2)) (j (τ 3)))))
  refine ⟨(valPerm σ).symm ((coordPerm τ).symm w2), ?_⟩
  rw [← key_map (valPerm σ) (valPerm_spec σ), Equiv.apply_symm_apply,
    ← key_map (coordPerm τ) (coordPerm_spec τ), Equiv.apply_symm_apply]
  change key r2 w2 ∈ ROWS
  rw [hr2eq, ← keyF_eq]
  exact hkey

theorem row_spec {m q2 q3 q4 d : ℕ} (h : (m, q2, q3, q4, d) ∈ ROWS) :
    d ≤ 34 ∧ F1[d]! ≤ m ∧
    (∀ D ≤ 170, G[min 256 (d + ell m q2 q3 q4 D)]! ≤
      max (m - ell m q2 q3 q4 D) ((F5[D]! - 625 + 3) / 4)) ∧
    (∀ E ≤ 1280, 126 ≤ max (m - ell m q2 q3 q4 E) ((K5[E]! - 625 + 3) / 4)) := by
  have hall := rowsOK_true
  simp only [rowsOK, List.all_eq_true] at hall
  have h1 := hall _ h
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h1
  obtain ⟨⟨⟨hd, hF⟩, hD⟩, hE⟩ := h1
  exact ⟨hd, hF, fun D hD' => hD D (by omega), fun E hE' => hE E (by omega)⟩

theorem step_spec {A : Array (Array ℕ)} {N nb : ℕ} (h : stepOK A N nb = true) :
    ∀ k, 1 ≤ k → k ≤ 4 → ∀ a b, b < nb → a + b ≤ N → (A[k + 1]!)[a + b]! ≤ (A[k]!)[a]! + (A[1]!)[b]! := by
  intro k hk1 hk4 a b hb hab
  simp only [stepOK, List.all_eq_true, List.mem_cons, List.mem_range] at h
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have := h k (by simp at hk ⊢; omega) a (by omega) b hb
  simpa [hab] using this

/-- Five-fold chaining of a dynamic programme. -/
theorem chain {A : Array (Array ℕ)} {N nb : ℕ} (h : stepOK A N nb = true) (d v : Fin 5 → ℕ)
    (hd : ∀ c, d c < nb) (hv : ∀ c, (A[1]!)[d c]! ≤ v c) (hN : ∑ c, d c ≤ N) :
    (A[5]!)[∑ c, d c]! ≤ ∑ c, v c := by
  have hs := step_spec h
  rw [Fin.sum_univ_five] at hN ⊢
  rw [Fin.sum_univ_five]
  have s1 := hs 1 le_rfl (by norm_num) (d 0) (d 1) (hd 1) (by omega)
  have s2 := hs 2 (by norm_num) (by norm_num) (d 0 + d 1) (d 2) (hd 2) (by omega)
  have s3 := hs 3 (by norm_num) (by norm_num) (d 0 + d 1 + d 2) (d 3) (hd 3) (by omega)
  have s4 := hs 4 (by norm_num) (by norm_num) (d 0 + d 1 + d 2 + d 3) (d 4) (hd 4) (by omega)
  have := hv 0; have := hv 1; have := hv 2; have := hv 3; have := hv 4
  norm_num at s1 s2 s3 s4
  omega

theorem dp_spec : stepOK FA 170 35 = true ∧ stepOK KA 1280 257 = true ∧
    ∀ b < 257, K1[b]! = G[b]! := by
  have h := dpOK_true
  simp only [dpOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem FA1 : FA[1]! = F1 := rfl
theorem FA5 : FA[5]! = F5 := rfl
theorem KA1 : KA[1]! = K1 := rfl
theorem KA5 : KA[5]! = K5 := rfl

/-! ### Levels two and three -/

/-- Every second-level set `T (c ↦ M (R c))` has a box missing at most `e` of its points and at
least `G[e]` points. -/
theorem level2 (R : Fin 5 → Fin 5 → Pt) :
    ∃ w e, e ≤ 256 ∧ (box w \ T fun c => M (R c)).card ≤ e ∧
      G[e]! ≤ (T fun c => M (R c)).card := by
  choose ws hws using fun c => exists_key (R c)
  have hrow := fun c => row_spec (hws c)
  obtain ⟨w, hw⟩ := exists_key ws
  obtain ⟨hd, -, hD, -⟩ := row_spec hw
  set S : Fin 5 → Finset Pt := fun c => M (R c)
  set D := ∑ c, (box (ws c) \ M (R c)).card with hDdef
  have hD170 : D ≤ 170 := by
    have : ∀ c ∈ univ, (box (ws c) \ M (R c)).card ≤ 34 := fun c _ => (hrow c).1
    have := Finset.sum_le_card_nsmul univ _ 34 this
    simpa using this
  have hlost := lost_le ws S D le_rfl
  set l := ell (M ws).card (Q 2 ws) (Q 3 ws) (Q 4 ws) D
  have hsize1 := size_le ws S
  have hF := chain dp_spec.1 (fun c => (box (ws c) \ M (R c)).card) (fun c => (M (R c)).card)
    (fun c => by have := (hrow c).1; omega) (fun c => by rw [FA1]; exact (hrow c).2.1) hD170
  rw [FA5] at hF
  have hsize2 := le_card_T S _ hF
  have hdef := defic_le ws S w
  refine ⟨w, min 256 ((box w \ M ws).card + l), min_le_left _ _, ?_, ?_⟩
  · exact le_min (defic_le_256 _ _) (by omega)
  · have := hD D hD170
    refine this.trans ?_
    rw [max_le_iff]; constructor <;> omega

/-- Every third-level set has at least 126 points. -/
theorem level3 (R : Fin 5 → Fin 5 → Fin 5 → Pt) :
    126 ≤ (T fun b => T fun c => M (R b c)).card := by
  choose ws es hes hdef hG using fun b => level2 (R b)
  obtain ⟨w, hw⟩ := exists_key ws
  obtain ⟨-, -, -, hfin⟩ := row_spec hw
  set S : Fin 5 → Finset Pt := fun b => T fun c => M (R b c)
  set E := ∑ b, es b with hEdef
  have hE : E ≤ 1280 := by
    have := Finset.sum_le_card_nsmul univ es 256 (fun b _ => hes b)
    simpa using this
  have hsum : ∑ b, (box (ws b) \ S b).card ≤ E := Finset.sum_le_sum fun b _ => hdef b
  have hlost := lost_le ws S E hsum
  have hsize1 := size_le ws S
  have hK := chain dp_spec.2.1 es (fun b => (S b).card) (fun b => by have := hes b; omega)
    (fun b => by rw [KA1, dp_spec.2.2 _ (by have := hes b; omega)]; exact hG b) hE
  rw [KA5] at hK
  have hsize2 := le_card_T S _ hK
  have := hfin E hE
  refine this.trans ?_
  rw [max_le_iff]; constructor <;> omega

/-! ### The game -/

/-- With 5 colours on `K_{4,4}` (left guesses `f`, right guesses `g`) some pair of colourings
defeats every vertex. -/
theorem not_winning (f g : Fin 4 → Pt → Fin 5) :
    ¬ ∀ x y : Pt, (∃ i, f i y = x i) ∨ (∃ k, g k x = y k) := by
  intro hwin
  set U : Fin 4 → Fin 5 → Finset Pt := fun k v => univ.filter fun x => g k x = v with hU
  have hdisj : ∀ k (v v' : Fin 5), v ≠ v' → Disjoint (U k v) (U k v') := by
    intro k v v' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [hU, mem_filter, mem_univ, true_and] at hx hx'
    exact hne (hx.symm.trans hx')
  have hcover : ∀ y x, x ∈ box (fun i => f i y) → ∃ k, x ∈ U k (y k) := by
    intro y x hx
    rw [mem_box] at hx
    rcases hwin x y with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact absurd hi.symm (hx i)
    · exact ⟨k, by simp [hU, hk]⟩
  let R : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Pt := fun a b e c i => f i (mk4 a b e c)
  have h1 : ∀ a b e, M (R a b e) ⊆ U 0 a ∪ U 1 b ∪ U 2 e := by
    intro a b e
    refine peel _ (U 3) _ (fun c x hx => ?_) (hdisj 3)
    obtain ⟨k, hk⟩ := hcover (mk4 a b e c) x hx
    simp only [mem_union]
    fin_cases k <;> simp_all [mk4]
  have h2 : ∀ a b, (T fun e => M (R a b e)) ⊆ U 0 a ∪ U 1 b := by
    intro a b
    refine peel _ (U 2) _ (fun e x hx => ?_) (hdisj 2)
    have := h1 a b e hx
    simp only [mem_union] at this ⊢
    tauto
  have h3 : ∀ a, (T fun b => T fun e => M (R a b e)) ⊆ U 0 a := by
    intro a
    refine peel _ (U 1) _ (fun b x hx => ?_) (hdisj 1)
    have := h2 a b hx
    simp only [mem_union] at this ⊢
    tauto
  have htot : ∑ a, (U 0 a).card = 625 := by
    rw [← card_univ_pt, Finset.card_eq_sum_card_fiberwise (f := g 0) (t := univ)
      (fun _ _ => mem_univ _)]
  have : ∑ _a : Fin 5, 126 ≤ ∑ a, (U 0 a).card :=
    Finset.sum_le_sum fun a _ => (level3 (R a)).trans (card_le_card (h3 a))
  simp [htot] at this

/-! ### Hat guessing numbers -/

/-- A strategy for the `q`-colour hat guessing game on `G`: each vertex guesses its own colour
from the colours of its neighbours. -/
def Strategy {V : Type*} (G : SimpleGraph V) (q : ℕ) : Type _ :=
  (v : V) → (G.neighborSet v → Fin q) → Fin q

/-- A strategy wins if for every colouring some vertex guesses its own colour. -/
def Strategy.IsWinning {V : Type*} {G : SimpleGraph V} {q : ℕ} (s : Strategy G q) : Prop :=
  ∀ c : V → Fin q, ∃ v, s v (fun u => c u) = c v

/-- The hat guessing number of `G`. -/
noncomputable def hatGuessingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {q | ∃ s : Strategy G q, s.IsWinning}

theorem exists_winning_of_le {V : Type*} {G : SimpleGraph V} {q q' : ℕ} (hq : q' ≤ q)
    (hq' : 0 < q') (s : Strategy G q) (hs : s.IsWinning) : ∃ s' : Strategy G q', s'.IsWinning := by
  refine ⟨fun v view =>
    if h : (s v (fun u => Fin.castLE hq (view u))).val < q' then ⟨_, h⟩ else ⟨0, hq'⟩, ?_⟩
  intro c
  obtain ⟨v, hv⟩ := hs fun u => Fin.castLE hq (c u)
  refine ⟨v, ?_⟩
  have hlt : (s v (fun u => Fin.castLE hq (c u))).val < q' := by
    rw [hv]; exact (c v).isLt
  dsimp only
  rw [dif_pos hlt]
  apply Fin.ext
  simp [hv]

abbrev K44G : SimpleGraph (Fin 4 ⊕ Fin 4) := completeBipartiteGraph (Fin 4) (Fin 4)

theorem no_winning_five : ¬ ∃ s : Strategy K44G 5, s.IsWinning := by
  rintro ⟨s, hs⟩
  apply not_winning (fun i y => s (Sum.inl i) fun u => Sum.elim (fun _ => 0) y u.1)
    (fun k x => s (Sum.inr k) fun u => Sum.elim x (fun _ => 0) u.1)
  intro x y
  obtain ⟨v, hv⟩ := hs (Sum.elim x y)
  rcases v with i | k
  · left
    refine ⟨i, ?_⟩
    have hview : (fun u : K44G.neighborSet (Sum.inl i) => Sum.elim (fun _ => (0 : Fin 5)) y u.1) =
        fun u => Sum.elim x y u.1 := by
      funext ⟨u, hu⟩
      rcases u with j | k
      · simp [SimpleGraph.mem_neighborSet, completeBipartiteGraph] at hu
      · rfl
    show s (Sum.inl i) _ = x i
    rw [hview]
    exact hv
  · right
    refine ⟨k, ?_⟩
    have hview : (fun u : K44G.neighborSet (Sum.inr k) => Sum.elim x (fun _ => (0 : Fin 5)) u.1) =
        fun u => Sum.elim x y u.1 := by
      funext ⟨u, hu⟩
      rcases u with j | l
      · rfl
      · simp [SimpleGraph.mem_neighborSet, completeBipartiteGraph] at hu
    show s (Sum.inr k) _ = y k
    rw [hview]
    exact hv

/-- **Main theorem.** With 5 or more colours there is no winning strategy on `K_{4,4}`. -/
theorem no_winning (q : ℕ) (hq : 5 ≤ q) : ¬ ∃ s : Strategy K44G q, s.IsWinning := by
  rintro ⟨s, hs⟩
  exact no_winning_five (exists_winning_of_le hq (by norm_num) s hs)

/-- **Main theorem.** `HG(K_{4,4}) ≤ 4`. -/
theorem hatGuessingNumber_K44_le : hatGuessingNumber K44G ≤ 4 := by
  refine csSup_le' fun q hq => ?_
  by_contra h
  exact no_winning q (by omega) hq

end K44
