import K44

/-! # A winning 4-colour strategy on K_{4,4}, so HG(K_{4,4}) = 4

Vertex `v` (0..3 on the left, 4..7 on the right) looks up its guess in the base-4 table `tab v`,
at the index formed by its neighbours' colours read as a base-4 number (first neighbour most significant).
Found by a SAT search for strategies unchanged by the colour maps c ↦ c xor 1 and c ↦ c xor 2. -/

open K44

namespace K44Win

/-- Packed strategy tables, two bits per entry. -/
def tab : Nat → Nat
  | 0 => 5570347310878936936735572060272045348942190769007851333743089463617665433992314730741289242498361551849554428264284598915215965368630757904395721592674902
  | 1 => 56300711168696532243070309751145793960687928287463847618291849181292726344441319069379867305126076690570708299278225175512411268271741412024655535094719
  | 2 => 8906014095794116088850480613367658429007355229968415688603778536156478631256310820245162617149856940673980543161819550482741032484598835303344828530630485
  | 3 => 423938580106074593811601343410324501047052360995298020890664781721256634035735497176821805456062836226825227186001584718577695854213855778647114597784543
  | 4 => 13391644811473232577916809600223984452501786826986316434705387328786498413180800835844994711483956590347332472454546927715756493831132112940287040598110464
  | 5 => 4472406495327001009972256887827373665274419804431654731183749677253135914701231719991180751525556025436856131561512526309170504525274169032193563812030122
  | 6 => 13392545392225713694847245785762410420549937454358902078348801509164033694384473774529675866638314831066824315625399899900835485373169790918337900606562560
  | 7 => 6677512046117813497429309223590175100474711032746024926685838652375856231041109692452429278086778532771990343686123523569554614443422079891768892888990210
  | _ => 0

/-- Guess of vertex `v` when its neighbours' colours have base-4 index `n`. -/
def look (v n : Nat) : Nat := tab v / 4 ^ n % 4

/-- Base-4 index of a colouring of four vertices. -/
def idx (x : Fin 4 → Fin 4) : Nat := 64 * (x 0).val + 16 * (x 1).val + 4 * (x 2).val + (x 3).val

/-- Digit `j` (0 = most significant) of a base-4 number below 256. -/
def dig (n j : Nat) : Nat := n / 4 ^ (3 - j) % 4

/-- The finite check: in every colouring someone guesses right. -/
def check : Bool :=
  (List.range 256).all fun a => (List.range 256).all fun b =>
    (List.range 4).any (fun i => look i b == dig a i) ||
    (List.range 4).any (fun k => look (4 + k) a == dig b k)

theorem check_true : check = true := by decide +kernel

theorem dig_idx (x : Fin 4 → Fin 4) (j : Fin 4) : dig (idx x) j = (x j).val := by
  have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt; have h3 := (x 3).isLt
  fin_cases j <;> simp [dig, idx] <;> omega

theorem idx_lt (x : Fin 4 → Fin 4) : idx x < 256 := by
  have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt; have h3 := (x 3).isLt
  simp only [idx]; omega

theorem look_lt (v n : Nat) : look v n < 4 := Nat.mod_lt _ (by norm_num)

theorem adjLR (i k : Fin 4) : K44G.Adj (Sum.inl i) (Sum.inr k) := by
  simp [K44G, completeBipartiteGraph]

theorem adjRL (i k : Fin 4) : K44G.Adj (Sum.inr k) (Sum.inl i) := (adjLR i k).symm

/-- The strategy read from the tables. -/
def strat : Strategy K44G 4
  | Sum.inl i, view => ⟨look i (idx fun k => view ⟨Sum.inr k, adjLR i k⟩), look_lt _ _⟩
  | Sum.inr k, view => ⟨look (4 + k) (idx fun i => view ⟨Sum.inl i, adjRL i k⟩), look_lt _ _⟩

theorem strat_wins : strat.IsWinning := by
  intro c
  have h := check_true
  simp only [check, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  obtain h | ⟨k, hk, hkv⟩ := h (idx fun i => c (Sum.inl i)) (idx_lt _) (idx fun k => c (Sum.inr k))
    (idx_lt _)
  · obtain ⟨i, hi, hiv⟩ := h
    refine ⟨Sum.inl ⟨i, hi⟩, Fin.ext ?_⟩
    have := dig_idx (fun i => c (Sum.inl i)) ⟨i, hi⟩
    simp only [strat] at hiv ⊢
    rw [hiv, this]
  · refine ⟨Sum.inr ⟨k, hk⟩, Fin.ext ?_⟩
    have := dig_idx (fun k => c (Sum.inr k)) ⟨k, hk⟩
    simp only [strat] at hkv ⊢
    rw [hkv, this]

/-- **Main theorem.** `HG(K_{4,4}) = 4`. -/
theorem hatGuessingNumber_K44 : hatGuessingNumber K44G = 4 := by
  apply le_antisymm hatGuessingNumber_K44_le
  apply le_csSup
  · refine ⟨4, fun q hq => ?_⟩
    by_contra h
    exact no_winning q (by omega) hq
  · exact ⟨strat, strat_wins⟩

end K44Win
