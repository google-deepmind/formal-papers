module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bipartite Independence Numbers, Bi-Holes, and Sparse Bounded-Degree Constructions

This module develops bi-holes and bipartite independence numbers on bipartite simple graphs
modeled as subgraphs `G ≤ completeBipartiteGraph V W` on `V ⊕ W`, and proves the
Axenovich–Sereni–Snyder–Weber upper bound on bipartite independence numbers of sparse bipartite
graphs with bounded left degree.

## Main declarations

- `SimpleGraph.IsBiHole`, `SimpleGraph.isBiHole_def`, `SimpleGraph.isBiHole_iff`,
  `SimpleGraph.IsBiHole.subset`, `SimpleGraph.IsBiHole.mono_graph`,
  `SimpleGraph.IsBiHole.swap`
- `SimpleGraph.HasBiHole`, `SimpleGraph.hasBiHole_def`, `SimpleGraph.hasBiHole_iff`,
  `SimpleGraph.hasBiHole_iff_exists_le`, `SimpleGraph.HasBiHole.anti`,
  `SimpleGraph.HasBiHole.mono_graph`, `SimpleGraph.hasBiHole_zero`
- `SimpleGraph.bipartiteIndependenceNumber`, `SimpleGraph.bipartiteIndependenceNumber_def`,
  `SimpleGraph.bipartiteIndependenceNumber_le_min_card`,
  `SimpleGraph.hasBiHole_bipartiteIndependenceNumber`,
  `SimpleGraph.hasBiHole_iff_le_bipartiteIndependenceNumber`
- `SimpleGraph.not_hasBiHole_completeBipartiteGraph`, `SimpleGraph.hasBiHole_bot`,
  `SimpleGraph.bipartiteIndependenceNumber_completeBipartiteGraph`,
  `SimpleGraph.bipartiteIndependenceNumber_bot`
- `SimpleGraph.exists_bipartite_maxDegree_inl_le_and_not_isBiHole`,
  `SimpleGraph.exists_bipartite_maxDegree_inl_le_and_not_hasBiHole`

## References

* Guillaume Aubian, Marthe Bonamy, Romain Bourneuf, Oscar Fontaine, Lucas Picasarri-Arrieta, *On
  cuts of small chromatic number in sparse graphs*, arXiv:2510.01791 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Bi-Holes and Bipartite Independence Numbers -/

section BiHole

variable {V W V' W' : Type*}

/-- A pair `(A', B')` with `A' : Finset V` and `B' : Finset W` is a **bi-hole of size `k`** in a
graph `G` on `V ⊕ W` if `min A'.card B'.card = k` and `G` has no edges between `Sum.inl '' A'`
and `Sum.inr '' B'`. -/
def IsBiHole (G : SimpleGraph (V ⊕ W)) (A' : Finset V) (B' : Finset W) (k : ℕ) : Prop :=
  min A'.card B'.card = k ∧ ∀ a ∈ A', ∀ b ∈ B', ¬ G.Adj (Sum.inl a) (Sum.inr b)

/-- Definitional expansion of `SimpleGraph.IsBiHole`. -/
theorem isBiHole_def (G : SimpleGraph (V ⊕ W)) (A' : Finset V) (B' : Finset W) (k : ℕ) :
    G.IsBiHole A' B' k =
      (min A'.card B'.card = k ∧ ∀ a ∈ A', ∀ b ∈ B', ¬ G.Adj (Sum.inl a) (Sum.inr b)) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsBiHole`. -/
@[simp, grind =]
theorem isBiHole_iff {G : SimpleGraph (V ⊕ W)} {A' : Finset V} {B' : Finset W} {k : ℕ} :
    G.IsBiHole A' B' k ↔
      min A'.card B'.card = k ∧ ∀ a ∈ A', ∀ b ∈ B', ¬ G.Adj (Sum.inl a) (Sum.inr b) :=
  Iff.rfl

/-- Subsets of a bi-hole form a bi-hole of their corresponding minimum cardinality. -/
theorem IsBiHole.subset {G : SimpleGraph (V ⊕ W)} {A' A'' : Finset V} {B' B'' : Finset W} {k : ℕ}
    (h : G.IsBiHole A' B' k) (hA : A'' ⊆ A') (hB : B'' ⊆ B') :
    G.IsBiHole A'' B'' (min A''.card B''.card) :=
  ⟨rfl, fun a ha b hb ↦ h.2 a (hA ha) b (hB hb)⟩

/-- Monotonicity of `SimpleGraph.IsBiHole` under passing to a spanning subgraph. -/
theorem IsBiHole.mono_graph {H G : SimpleGraph (V ⊕ W)} {A' : Finset V} {B' : Finset W} {k : ℕ}
    (hHG : H ≤ G) (h : G.IsBiHole A' B' k) : H.IsBiHole A' B' k :=
  ⟨h.1, fun a ha b hb hadj ↦ h.2 a ha b hb (hHG hadj)⟩

/-- Swapping the two vertex parts maps bi-holes of `G` to bi-holes of the swapped graph
`G.map (Equiv.sumComm V W)`. -/
theorem IsBiHole.swap {G : SimpleGraph (V ⊕ W)} {A' : Finset V} {B' : Finset W} {k : ℕ}
    (h : G.IsBiHole A' B' k) : (G.map (Equiv.sumComm V W)).IsBiHole B' A' k := by
  refine ⟨by rw [min_comm]; exact h.1, fun b hb a ha hadj ↦ ?_⟩
  rcases hadj with ⟨_, x, y, hxy, hx, hy⟩
  cases x with
  | inl x => cases y with
    | inl y => simp at hx
    | inr y => simp at hx
  | inr x => cases y with
    | inl y =>
      have hxb : x = b := Sum.inl.inj hx
      have hya : y = a := Sum.inr.inj hy
      exact h.2 a ha b hb ((hxb ▸ hya ▸ hxy).symm)
    | inr y => simp at hy

/-- A graph `G` on `V ⊕ W` **has a bi-hole of size `k`** if there exist `A' : Finset V` and
`B' : Finset W` forming a bi-hole of size `k`. -/
def HasBiHole (G : SimpleGraph (V ⊕ W)) (k : ℕ) : Prop :=
  ∃ (A' : Finset V) (B' : Finset W), G.IsBiHole A' B' k

/-- Definitional expansion of `SimpleGraph.HasBiHole`. -/
theorem hasBiHole_def (G : SimpleGraph (V ⊕ W)) (k : ℕ) :
    G.HasBiHole k = ∃ (A' : Finset V) (B' : Finset W), G.IsBiHole A' B' k :=
  rfl

/-- Logical characterization of `SimpleGraph.HasBiHole`. -/
@[simp, grind =]
theorem hasBiHole_iff {G : SimpleGraph (V ⊕ W)} {k : ℕ} :
    G.HasBiHole k ↔ ∃ (A' : Finset V) (B' : Finset W), G.IsBiHole A' B' k :=
  Iff.rfl

/-- Having a bi-hole of size `k` is equivalent to admitting subsets `A', B'` of size at least `k`
with no edges between `Sum.inl '' A'` and `Sum.inr '' B'`. -/
theorem hasBiHole_iff_exists_le {G : SimpleGraph (V ⊕ W)} {k : ℕ} :
    G.HasBiHole k ↔
      ∃ (A' : Finset V) (B' : Finset W),
        k ≤ min A'.card B'.card ∧ ∀ a ∈ A', ∀ b ∈ B', ¬ G.Adj (Sum.inl a) (Sum.inr b) := by
  constructor
  · rintro ⟨A', B', hmin, hadj⟩
    exact ⟨A', B', hmin.ge, hadj⟩
  · rintro ⟨A', B', hmin, hadj⟩
    have hAk : k ≤ A'.card := hmin.trans (min_le_left _ _)
    have hBk : k ≤ B'.card := hmin.trans (min_le_right _ _)
    obtain ⟨A'', hA'', hAcard⟩ := Finset.exists_subset_card_eq hAk
    obtain ⟨B'', hB'', hBcard⟩ := Finset.exists_subset_card_eq hBk
    exact ⟨A'', B'', by simp [hAcard, hBcard], fun a ha b hb ↦ hadj a (hA'' ha) b (hB'' hb)⟩

/-- Downward monotonicity of `SimpleGraph.HasBiHole` in the bi-hole size `k`. -/
theorem HasBiHole.anti {G : SimpleGraph (V ⊕ W)} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : G.HasBiHole k₂) : G.HasBiHole k₁ := by
  rw [hasBiHole_iff_exists_le] at h ⊢
  obtain ⟨A', B', hmin, hadj⟩ := h
  exact ⟨A', B', hle.trans hmin, hadj⟩

/-- Passing to a spanning subgraph preserves `SimpleGraph.HasBiHole`. -/
theorem HasBiHole.mono_graph {H G : SimpleGraph (V ⊕ W)} {k : ℕ}
    (hHG : H ≤ G) (h : G.HasBiHole k) : H.HasBiHole k :=
  let ⟨A', B', hbi⟩ := h
  ⟨A', B', hbi.mono_graph hHG⟩

/-- Every bipartite graph has a bi-hole of size `0`. -/
theorem hasBiHole_zero (G : SimpleGraph (V ⊕ W)) : G.HasBiHole 0 :=
  ⟨∅, ∅, by simp⟩

/-- The **bipartite independence number** of a graph `G` on `V ⊕ W`, defined as the supremum of
all natural numbers `k` for which `G` contains a bi-hole of size `k` (defaulting to `0` on
infinite graphs with unbounded bi-holes via `Nat.sSup`). -/
noncomputable def bipartiteIndependenceNumber (G : SimpleGraph (V ⊕ W)) : ℕ :=
  sSup {k : ℕ | G.HasBiHole k}

/-- Definitional expansion of `SimpleGraph.bipartiteIndependenceNumber`. -/
theorem bipartiteIndependenceNumber_def (G : SimpleGraph (V ⊕ W)) :
    G.bipartiteIndependenceNumber = sSup {k : ℕ | G.HasBiHole k} :=
  rfl

private theorem hasBiHole_bddAbove [Finite V] [Finite W] (G : SimpleGraph (V ⊕ W)) :
    BddAbove {k : ℕ | G.HasBiHole k} := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  refine ⟨min (Fintype.card V) (Fintype.card W), fun k ⟨A', B', hmin, _⟩ ↦ ?_⟩
  rw [← hmin]
  exact min_le_min (Finset.card_le_univ A') (Finset.card_le_univ B')

/-- On finite vertex parts, `G.bipartiteIndependenceNumber ≤ min |V| |W|`. -/
theorem bipartiteIndependenceNumber_le_min_card [Fintype V] [Fintype W]
    (G : SimpleGraph (V ⊕ W)) :
    G.bipartiteIndependenceNumber ≤ min (Fintype.card V) (Fintype.card W) := by
  refine csSup_le ⟨0, G.hasBiHole_zero⟩ fun k ⟨A', B', hmin, _⟩ ↦ ?_
  rw [← hmin]
  exact min_le_min (Finset.card_le_univ A') (Finset.card_le_univ B')

/-- A finite graph `G` on `V ⊕ W` attains a bi-hole of size `G.bipartiteIndependenceNumber`. -/
theorem hasBiHole_bipartiteIndependenceNumber [Finite V] [Finite W]
    (G : SimpleGraph (V ⊕ W)) :
    G.HasBiHole G.bipartiteIndependenceNumber :=
  Nat.sSup_mem ⟨0, G.hasBiHole_zero⟩ (hasBiHole_bddAbove G)

/-- For finite vertex parts, `G.HasBiHole k ↔ k ≤ G.bipartiteIndependenceNumber`. -/
theorem hasBiHole_iff_le_bipartiteIndependenceNumber [Finite V] [Finite W]
    {G : SimpleGraph (V ⊕ W)} {k : ℕ} :
    G.HasBiHole k ↔ k ≤ G.bipartiteIndependenceNumber :=
  ⟨fun hk ↦ le_csSup (hasBiHole_bddAbove G) hk,
    fun hk ↦ G.hasBiHole_bipartiteIndependenceNumber.anti hk⟩

/-! ### 2. Benchmark Witnesses for Complete and Empty Bipartite Graphs -/

/-- The complete bipartite graph `completeBipartiteGraph V W` has no bi-hole of positive size. -/
theorem not_hasBiHole_completeBipartiteGraph {k : ℕ} (hk : 0 < k) :
    ¬ (completeBipartiteGraph V W).HasBiHole k := by
  rintro ⟨A', B', hmin, hadj⟩
  have hA : A'.Nonempty := Finset.card_pos.mp (hk.trans_le (hmin.ge.trans (min_le_left _ _)))
  have hB : B'.Nonempty := Finset.card_pos.mp (hk.trans_le (hmin.ge.trans (min_le_right _ _)))
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  exact hadj a ha b hb (by simp)

/-- The edgeless graph `⊥` on `V ⊕ W` has a bi-hole of every size `k ≤ min |V| |W|`. -/
theorem hasBiHole_bot [Fintype V] [Fintype W] {k : ℕ}
    (hk : k ≤ min (Fintype.card V) (Fintype.card W)) :
    (⊥ : SimpleGraph (V ⊕ W)).HasBiHole k :=
  hasBiHole_iff_exists_le.mpr
    ⟨Finset.univ, Finset.univ, by simpa using hk, fun _ _ _ _ h ↦ h⟩

/-- The bipartite independence number of `completeBipartiteGraph V W` is `0`. -/
@[simp]
theorem bipartiteIndependenceNumber_completeBipartiteGraph :
    (completeBipartiteGraph V W).bipartiteIndependenceNumber = 0 := by
  have hset : {k : ℕ | (completeBipartiteGraph V W).HasBiHole k} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hk
      by_contra hk0
      exact not_hasBiHole_completeBipartiteGraph (Nat.pos_of_ne_zero hk0) hk
    · rintro rfl
      exact (completeBipartiteGraph V W).hasBiHole_zero
  rw [bipartiteIndependenceNumber_def, hset, csSup_singleton]

/-- The bipartite independence number of `⊥ : SimpleGraph (V ⊕ W)` is `min |V| |W|`. -/
@[simp]
theorem bipartiteIndependenceNumber_bot [Fintype V] [Fintype W] :
    (⊥ : SimpleGraph (V ⊕ W)).bipartiteIndependenceNumber =
      min (Fintype.card V) (Fintype.card W) :=
  le_antisymm (bipartiteIndependenceNumber_le_min_card _)
    (hasBiHole_iff_le_bipartiteIndependenceNumber.mp (hasBiHole_bot le_rfl))

end BiHole

/-! ### 3. Axenovich–Sereni–Snyder–Weber Bounded-Degree Bi-Hole Theorem -/

section ASSW

private lemma three_lt_log_of_le_27 {Δ : ℕ} (hΔ : 27 ≤ Δ) : (3 : ℝ) < Real.log Δ := by
  have h3 : Real.exp 3 < (27 : ℝ) := by
    have h1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    have hpow_lt : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    have hnum : (2.72 : ℝ) ^ 3 < 27 := by norm_num
    linarith
  have hle : (27 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_of_lt_of_le h3 hle)

private lemma eight_mul_log_lt_of_le_27 {Δ : ℕ} (hΔ : 27 ≤ Δ) :
    8 * Real.log Δ < (Δ : ℝ) := by
  have h27 : (27 : ℝ) ^ 8 < Real.exp 27 := by
    have h1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow3_lt : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have h20 : (20 : ℝ) < (2.718 : ℝ) ^ 3 := by norm_num
    have hpow3 : (20 : ℝ) < (Real.exp 1) ^ 3 := lt_trans h20 hpow3_lt
    have hpow27 : (20 : ℝ) ^ 9 < (Real.exp 1) ^ 27 := by
      have : (Real.exp 1) ^ 27 = ((Real.exp 1) ^ 3) ^ 9 := by ring
      rw [this]
      exact pow_lt_pow_left₀ hpow3 (by positivity) (by norm_num)
    have hnum : (27 : ℝ) ^ 8 < (20 : ℝ) ^ 9 := by norm_num
    have hexp : Real.exp 27 = (Real.exp 1) ^ 27 := by rw [← Real.exp_natCast_mul]; norm_num
    linarith
  have hlog27 : 8 * Real.log 27 < 27 := by
    have h := (Real.log_lt_iff_lt_exp (by positivity)).mpr h27
    rwa [Real.log_pow] at h
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hconc : Real.log ((Δ : ℝ) / 27) ≤ (Δ : ℝ) / 27 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hΔ_pos.ne' (by norm_num)] at hconc
  have hΔ_real : (27 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  linarith

private lemma exp_half_div_two_pow_lt_half {Δ : ℕ} (hΔ : 27 ≤ Δ) :
    Real.exp ((Δ : ℝ) / 2) / (2 : ℝ) ^ Δ < 1 / 2 := by
  have h2 : Real.exp 2 < 8 := by
    have h1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    have hpow_lt : (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    have hnum : (2.72 : ℝ) ^ 2 < 8 := by norm_num
    linarith
  have hpow4 : (Real.exp ((Δ : ℝ) / 2) / (2 : ℝ) ^ Δ) ^ 4 < (1 / 2 : ℝ) ^ 4 := by
    have hlhs : (Real.exp ((Δ : ℝ) / 2) / (2 : ℝ) ^ Δ) ^ 4 =
        (Real.exp 2 / 16) ^ Δ := by
      rw [div_pow, ← Real.exp_natCast_mul, ← pow_mul]
      have hexp : (4 : ℕ) * ((Δ : ℝ) / 2) = (Δ : ℕ) * (2 : ℝ) := by push_cast; ring
      rw [hexp, Real.exp_natCast_mul, div_pow]
      congr 1
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul, mul_comm Δ 4]
    rw [hlhs]
    have hbase : Real.exp 2 / 16 < 1 / 2 := by linarith
    have hbase_pos : 0 ≤ Real.exp 2 / 16 := by positivity
    have h1 : (Real.exp 2 / 16) ^ Δ < (1 / 2 : ℝ) ^ Δ :=
      pow_lt_pow_left₀ hbase hbase_pos (by omega)
    have h2' : (1 / 2 : ℝ) ^ Δ ≤ (1 / 2 : ℝ) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact lt_of_lt_of_le h1 h2'
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow4

private lemma sum_weightProd {α : Type*} [Fintype α] [DecidableEq α] (f g : α → ℝ) :
    ∑ S : Finset α, (∏ e : α, if e ∈ S then f e else g e) = ∏ e : α, (f e + g e) := by
  rw [Finset.prod_add]
  have hpow : (Finset.univ : Finset α).powerset = Finset.univ := by
    ext S; simp
  rw [hpow]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_ite]
  have hf1 : Finset.univ.filter (fun e ↦ e ∈ S) = S := by
    ext e; simp
  have hf2 : Finset.univ.filter (fun e ↦ e ∉ S) = Finset.univ \ S := by
    ext e; simp
  rw [hf1, hf2]

private noncomputable def bernoulliWeight {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (S : Finset α) : ℝ :=
  ∏ e : α, if e ∈ S then p else 1 - p

private lemma bernoulliWeight_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) :
    0 ≤ bernoulliWeight p S :=
  Finset.prod_nonneg fun e _ ↦ by split_ifs <;> linarith

private lemma sum_bernoulliWeight {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ S : Finset α, bernoulliWeight p S = 1 := by
  simpa [bernoulliWeight] using sum_weightProd (fun _ : α ↦ p) (fun _ : α ↦ 1 - p)

private lemma sum_two_pow_row_mul_bernoulliWeight (m : ℕ) (p : ℝ) (a : Fin m) :
    ∑ S : Finset (Fin m × Fin m),
        (2 : ℝ) ^ #(S.filter (·.1 = a)) * bernoulliWeight p S =
      (1 + p) ^ m := by
  let f : Fin m × Fin m → ℝ := fun e ↦ if e.1 = a then 2 * p else p
  let g : Fin m × Fin m → ℝ := fun _ ↦ 1 - p
  have hterm : ∀ S : Finset (Fin m × Fin m),
      (2 : ℝ) ^ #(S.filter (·.1 = a)) * bernoulliWeight p S =
        ∏ e : Fin m × Fin m, if e ∈ S then f e else g e := by
    intro S
    have hsplit : ∀ e : Fin m × Fin m,
        (if e ∈ S then f e else g e) =
          (if e ∈ S ∧ e.1 = a then (2 : ℝ) else 1) * (if e ∈ S then p else 1 - p) := by
      intro e
      by_cases he : e ∈ S <;> by_cases ha : e.1 = a <;> simp [f, g, he, ha]
    simp_rw [hsplit, Finset.prod_mul_distrib, bernoulliWeight]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2
    ext e
    simp [Finset.mem_filter]
  simp_rw [hterm, sum_weightProd]
  have hprod : ∏ e : Fin m × Fin m, (f e + g e) =
      ∏ e : Fin m × Fin m, if e.1 = a then 1 + p else 1 := by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases ha : e.1 = a <;> simp [f, g, ha]; ring
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hcard : #(Finset.univ.filter fun e : Fin m × Fin m ↦ e.1 = a) = m := by
    trans #(Finset.univ : Finset (Fin m))
    · refine Finset.card_bij (fun e _ ↦ e.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro e₁ he₁ e₂ he₂ h2
        exact Prod.ext ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) h2
      · intro b _
        exact ⟨(a, b), by simp, rfl⟩
    · exact Finset.card_fin m
  rw [hcard]

private lemma sum_disjoint_rect_bernoulliWeight {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (R : Finset α) :
    ∑ S : Finset α, (if Disjoint S R then bernoulliWeight p S else 0) =
      (1 - p) ^ #R := by
  let f : α → ℝ := fun e ↦ if e ∈ R then 0 else p
  let g : α → ℝ := fun _ ↦ 1 - p
  have hterm : ∀ S : Finset α,
      (if Disjoint S R then bernoulliWeight p S else 0) =
        ∏ e : α, if e ∈ S then f e else g e := by
    intro S
    by_cases hdisj : Disjoint S R
    · simp only [hdisj, ↓reduceIte, bernoulliWeight]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases he : e ∈ S
      · have heR : e ∉ R := Finset.disjoint_left.mp hdisj he
        simp [f, he, heR]
      · simp [g, he]
    · simp only [hdisj, ↓reduceIte]
      obtain ⟨e, heS, heR⟩ := Finset.not_disjoint_iff.mp hdisj
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [f, heS, heR])
  simp_rw [hterm, sum_weightProd]
  have hprod : ∏ e : α, (f e + g e) = ∏ e : α, if e ∈ R then 1 - p else 1 := by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ R <;> simp [f, g, he]
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilt : (Finset.univ.filter fun e : α ↦ e ∈ R) = R := by ext e; simp
  rw [hfilt]

private lemma nat_choose_cast_le_exp_div_pow {N t : ℕ} (ht : 0 < t) (hN : t ≤ N) :
    ((N.choose t : ℝ)) ≤ (Real.exp 1 * N / t) ^ t := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (ht.trans_le hN)
  set x : ℝ := (t : ℝ) / (N : ℝ)
  have hx_pos : 0 < x := by positivity
  have hterm_le : x ^ t * (N.choose t : ℝ) ≤ (1 + x) ^ N := by
    have hpow : (1 + x) ^ N =
        ∑ k ∈ Finset.range (N + 1), x ^ k * (N.choose k : ℝ) := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    rw [hpow]
    exact Finset.single_le_sum (f := fun k ↦ x ^ k * (N.choose k : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))
  have hexp : (1 + x) ^ N ≤ Real.exp t := by
    have h1 : 1 + x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
    have h2 : (1 + x) ^ N ≤ (Real.exp x) ^ N := pow_le_pow_left₀ (by positivity) h1 N
    refine h2.trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    simp [x, mul_div_cancel₀ _ hN_pos.ne']
  have hle_exp : x ^ t * (N.choose t : ℝ) ≤ Real.exp t := hterm_le.trans hexp
  have hxt_pos : 0 < x ^ t := pow_pos hx_pos t
  calc
    (N.choose t : ℝ) ≤ Real.exp t / x ^ t := (le_div_iff₀' hxt_pos).mpr hle_exp
    _ = (Real.exp 1 * N / t) ^ t := by
      have hexp_t : Real.exp t = (Real.exp 1) ^ t := by
        simpa [mul_one] using Real.exp_natCast_mul t 1
      rw [hexp_t]
      dsimp only [x]
      rw [div_pow, div_pow, mul_pow]
      have ht_ne : (t : ℝ) ≠ 0 := by positivity
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      field_simp [ht_ne, hN_ne]

/-- **Axenovich–Sereni–Snyder–Weber Theorem (`ASSW21`)**: for every integer `Δ ≥ 27` and every
integer `n ≥ Δ / ln Δ`, there exists an `n × n` bipartite graph `G ≤ completeBipartiteGraph (Fin n)
(Fin n)` in which every vertex `Sum.inl a` has degree at most `Δ` and every bi-hole has size
strictly less than `8 * (ln Δ / Δ) * n`. -/
theorem exists_bipartite_maxDegree_inl_le_and_not_isBiHole {Δ n : ℕ} (hΔ : 27 ≤ Δ)
    (hn : (Δ : ℝ) / Real.log Δ ≤ n) :
    ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj),
      G ≤ completeBipartiteGraph (Fin n) (Fin n) ∧
        (∀ a : Fin n, G.degree (Sum.inl a) ≤ Δ) ∧
        ∀ (A' B' : Finset (Fin n)) (k : ℕ),
          G.IsBiHole A' B' k → (k : ℝ) < 8 * (Real.log Δ / Δ) * n := by
  classical
  have hlog_pos : 0 < Real.log Δ := lt_trans (by norm_num) (three_lt_log_of_le_27 hΔ)
  have hn_pos : 0 < n := by
    have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  by_cases hn_le : n ≤ Δ
  · refine ⟨completeBipartiteGraph (Fin n) (Fin n), inferInstance, le_rfl, fun a ↦ ?_,
      fun A' B' k hbi ↦ ?_⟩
    · have hle : (completeBipartiteGraph (Fin n) (Fin n)).degree (Sum.inl a) ≤ n := by
        rw [← card_neighborFinset_eq_degree]
        have hsub : (completeBipartiteGraph (Fin n) (Fin n)).neighborFinset (Sum.inl a) ⊆
            Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          intro x hx
          rcases x with b | b
          · simp at hx
          · exact Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩
        exact (Finset.card_le_card hsub).trans (by simp)
      exact hle.trans hn_le
    · have hk0 : k = 0 := by
        by_contra hk_ne
        exact not_hasBiHole_completeBipartiteGraph (Nat.pos_of_ne_zero hk_ne) ⟨A', B', hbi⟩
      subst hk0
      simp only [Nat.cast_zero]
      have hn_real : (0 : ℝ) < n := by exact_mod_cast hn_pos
      positivity
  · have hΔ_lt_n : Δ < n := not_le.mp hn_le
    let t : ℕ := Nat.ceil (8 * (Real.log Δ / Δ) * n)
    have ht_ge_eight : 8 ≤ t := by
      have hdiv : (8 : ℝ) ≤ 8 * (Real.log Δ / Δ) * n := by
        have h1 : (Δ : ℝ) ≤ Real.log Δ * n := by
          rw [mul_comm]
          exact (div_le_iff₀ hlog_pos).mp hn
        calc
          (8 : ℝ) = 8 * ((Δ : ℝ) / Δ) := by
            have : (Δ : ℝ) ≠ 0 := by positivity
            rw [div_self this, mul_one]
          _ ≤ 8 * (Real.log Δ * n / Δ) := by gcongr
          _ = 8 * (Real.log Δ / Δ) * n := by ring
      exact_mod_cast (hdiv.trans (Nat.le_ceil _))
    have ht_le_n : t ≤ n := by
      refine Nat.ceil_le.mpr ?_
      have h8 : 8 * (Real.log Δ / Δ) < 1 := by
        have hlt := eight_mul_log_lt_of_le_27 hΔ
        calc
          8 * (Real.log Δ / Δ) = (8 * Real.log Δ) / Δ := by ring
          _ < Δ / Δ := by gcongr
          _ = 1 := div_self (by positivity)
      have hn_real : (0 : ℝ) < n := by exact_mod_cast hn_pos
      nlinarith
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht_ge_eight
    let p : ℝ := (Δ : ℝ) / (4 * n)
    have hp_pos : 0 < p := by positivity
    have hp_lt_one : p < 1 := by
      dsimp [p]
      rw [div_lt_one (by positivity)]
      have : (Δ : ℝ) < n := by exact_mod_cast hΔ_lt_n
      linarith
    let badDeg (S : Finset (Fin (2 * n) × Fin (2 * n))) : Prop :=
      n < #(Finset.univ.filter fun a : Fin (2 * n) ↦ Δ + 1 ≤ #(S.filter (·.1 = a)))
    let badBiHole (S : Finset (Fin (2 * n) × Fin (2 * n))) : Prop :=
      ∃ (A' B' : Finset (Fin (2 * n))),
        A'.card = t ∧ B'.card = t ∧ Disjoint S (A' ×ˢ B')
    have hbadDeg_prob :
        (∑ S : Finset (Fin (2 * n) × Fin (2 * n)),
          if badDeg S then bernoulliWeight p S else 0) < 1 / 2 := by
      have hmarkov : ∀ S : Finset (Fin (2 * n) × Fin (2 * n)),
          (if badDeg S then bernoulliWeight p S else 0) ≤
            (∑ a : Fin (2 * n), (2 : ℝ) ^ #(S.filter (·.1 = a))) /
              ((n + 1 : ℝ) * (2 : ℝ) ^ (Δ + 1)) * bernoulliWeight p S := by
        intro S
        have hw : 0 ≤ bernoulliWeight p S :=
          bernoulliWeight_nonneg hp_pos.le hp_lt_one.le S
        by_cases hbd : badDeg S
        · simp only [hbd, ↓reduceIte]
          have hcount : ((n + 1 : ℝ)) ≤
              ∑ a : Fin (2 * n),
                if Δ + 1 ≤ #(S.filter (·.1 = a)) then (1 : ℝ) else 0 := by
            have hnat : n + 1 ≤
                ∑ a : Fin (2 * n), if Δ + 1 ≤ #(S.filter (·.1 = a)) then 1 else 0 := by
              rw [← Finset.card_filter]
              exact Nat.succ_le_of_lt hbd
            exact_mod_cast hnat
          have hpow_le : ∀ a : Fin (2 * n),
              (if Δ + 1 ≤ #(S.filter (·.1 = a)) then (1 : ℝ) else 0) ≤
                (2 : ℝ) ^ #(S.filter (·.1 = a)) / (2 : ℝ) ^ (Δ + 1) := by
            intro a
            split_ifs with ha
            · rw [one_le_div (by positivity)]
              exact pow_le_pow_right₀ (by norm_num) ha
            · positivity
          have hsum_le : ((n + 1 : ℝ)) ≤
              (∑ a : Fin (2 * n), (2 : ℝ) ^ #(S.filter (·.1 = a))) /
                (2 : ℝ) ^ (Δ + 1) := by
            calc
              ((n + 1 : ℝ)) ≤ ∑ a : Fin (2 * n),
                  (2 : ℝ) ^ #(S.filter (·.1 = a)) / (2 : ℝ) ^ (Δ + 1) :=
                hcount.trans (Finset.sum_le_sum fun a _ ↦ hpow_le a)
              _ = _ := by simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          have h1 : 1 ≤ (∑ a : Fin (2 * n), (2 : ℝ) ^ #(S.filter (·.1 = a))) /
              ((n + 1 : ℝ) * (2 : ℝ) ^ (Δ + 1)) := by
            rw [one_le_div (by positivity)]
            exact (le_div_iff₀ (by positivity)).mp hsum_le
          simpa using mul_le_mul_of_nonneg_right h1 hw
        · simp only [hbd, ↓reduceIte]
          positivity
      have hsum_bound :
          (∑ S : Finset (Fin (2 * n) × Fin (2 * n)),
            if badDeg S then bernoulliWeight p S else 0) ≤
            (2 * n : ℝ) * (1 + p) ^ (2 * n) / ((n + 1 : ℝ) * (2 : ℝ) ^ (Δ + 1)) := by
        calc
          (∑ S : Finset (Fin (2 * n) × Fin (2 * n)),
              if badDeg S then bernoulliWeight p S else 0)
            ≤ ∑ S : Finset (Fin (2 * n) × Fin (2 * n)),
                (∑ a : Fin (2 * n), (2 : ℝ) ^ #(S.filter (·.1 = a))) /
                  ((n + 1 : ℝ) * (2 : ℝ) ^ (Δ + 1)) * bernoulliWeight p S :=
              Finset.sum_le_sum fun S _ ↦ hmarkov S
          _ = (∑ a : Fin (2 * n), ∑ S : Finset (Fin (2 * n) × Fin (2 * n)),
                (2 : ℝ) ^ #(S.filter (·.1 = a)) * bernoulliWeight p S) /
                  ((n + 1 : ℝ) * (2 : ℝ) ^ (Δ + 1)) := by
              simp_rw [div_eq_mul_inv, Finset.sum_mul, mul_right_comm _ _⁻¹]
              exact Finset.sum_comm
          _ = (2 * n : ℝ) * (1 + p) ^ (2 * n) / ((n + 1 : ℝ) * (2 : ℝ) ^ (Δ + 1)) := by
              simp_rw [sum_two_pow_row_mul_bernoulliWeight]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              ring
      have hexp_bound : (1 + p) ^ (2 * n) ≤ Real.exp ((Δ : ℝ) / 2) := by
        have h1 : 1 + p ≤ Real.exp p := by simpa [add_comm] using Real.add_one_le_exp p
        have h2 : (1 + p) ^ (2 * n) ≤ (Real.exp p) ^ (2 * n) :=
          pow_le_pow_left₀ (by positivity) h1 (2 * n)
        refine h2.trans_eq ?_
        rw [← Real.exp_natCast_mul]
        congr 1
        dsimp [p]
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hn_ne]
        ring
      have hratio : (2 * n : ℝ) / ((n + 1 : ℝ) * (2 : ℝ) ^ (Δ + 1)) < 1 / (2 : ℝ) ^ Δ := by
        have hn1 : (n : ℝ) < n + 1 := by linarith
        calc
          (2 * n : ℝ) / ((n + 1 : ℝ) * (2 : ℝ) ^ (Δ + 1))
            = ((n : ℝ) / (n + 1)) * (1 / (2 : ℝ) ^ Δ) := by
              rw [pow_succ]; field_simp
          _ < 1 * (1 / (2 : ℝ) ^ Δ) := by
              gcongr
              exact (div_lt_one (by positivity)).mpr hn1
          _ = 1 / (2 : ℝ) ^ Δ := one_mul _
      calc
        (∑ S : Finset (Fin (2 * n) × Fin (2 * n)),
            if badDeg S then bernoulliWeight p S else 0)
          ≤ (2 * n : ℝ) * (1 + p) ^ (2 * n) / ((n + 1 : ℝ) * (2 : ℝ) ^ (Δ + 1)) :=
            hsum_bound
        _ ≤ (2 * n : ℝ) * Real.exp ((Δ : ℝ) / 2) / ((n + 1 : ℝ) * (2 : ℝ) ^ (Δ + 1)) := by
            gcongr
        _ = ((2 * n : ℝ) / ((n + 1 : ℝ) * (2 : ℝ) ^ (Δ + 1))) * Real.exp ((Δ : ℝ) / 2) := by
            ring
        _ < (1 / (2 : ℝ) ^ Δ) * Real.exp ((Δ : ℝ) / 2) := by
            gcongr
        _ = Real.exp ((Δ : ℝ) / 2) / (2 : ℝ) ^ Δ := by ring
        _ < 1 / 2 := exp_half_div_two_pow_lt_half hΔ
    have hbadBiHole_prob :
        (∑ S : Finset (Fin (2 * n) × Fin (2 * n)),
          if badBiHole S then bernoulliWeight p S else 0) < 1 / 2 := by
      let pairs : Finset (Finset (Fin (2 * n)) × Finset (Fin (2 * n))) :=
        (Finset.univ.powersetCard t) ×ˢ (Finset.univ.powersetCard t)
      have hunion : ∀ S : Finset (Fin (2 * n) × Fin (2 * n)),
          (if badBiHole S then bernoulliWeight p S else 0) ≤
            ∑ ab ∈ pairs, if Disjoint S (ab.1 ×ˢ ab.2) then bernoulliWeight p S else 0 := by
        intro S
        have hw : 0 ≤ bernoulliWeight p S :=
          bernoulliWeight_nonneg hp_pos.le hp_lt_one.le S
        by_cases hbh : badBiHole S
        · simp only [hbh, ↓reduceIte]
          obtain ⟨A', B', hAc, hBc, hdisj⟩ := hbh
          have hmem : (A', B') ∈ pairs :=
            Finset.mem_product.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩,
               Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBc⟩⟩
          exact (Finset.single_le_sum
            (fun ab _ ↦ by split_ifs <;> linarith) hmem).trans_eq' (by simp [hdisj])
        · simp only [hbh, ↓reduceIte]
          exact Finset.sum_nonneg fun ab _ ↦ by split_ifs <;> linarith
      have hsum_union :
          (∑ S : Finset (Fin (2 * n) × Fin (2 * n)),
            if badBiHole S then bernoulliWeight p S else 0) ≤
            (((2 * n).choose t : ℝ) ^ 2) * (1 - p) ^ (t * t) := by
        calc
          (∑ S : Finset (Fin (2 * n) × Fin (2 * n)),
              if badBiHole S then bernoulliWeight p S else 0)
            ≤ ∑ S : Finset (Fin (2 * n) × Fin (2 * n)),
                ∑ ab ∈ pairs,
                  if Disjoint S (ab.1 ×ˢ ab.2) then bernoulliWeight p S else 0 :=
              Finset.sum_le_sum fun S _ ↦ hunion S
          _ = ∑ ab ∈ pairs, ∑ S : Finset (Fin (2 * n) × Fin (2 * n)),
                if Disjoint S (ab.1 ×ˢ ab.2) then bernoulliWeight p S else 0 :=
              Finset.sum_comm
          _ = ∑ ab ∈ pairs, (1 - p) ^ #(ab.1 ×ˢ ab.2) := by
              refine Finset.sum_congr rfl fun ab _ ↦ ?_
              exact sum_disjoint_rect_bernoulliWeight p (ab.1 ×ˢ ab.2)
          _ = ∑ _ab ∈ pairs, (1 - p) ^ (t * t) := by
              refine Finset.sum_congr rfl fun ab hab ↦ ?_
              have h1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hab).1).2
              have h2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hab).2).2
              rw [Finset.card_product, h1, h2]
          _ = (((2 * n).choose t : ℝ) ^ 2) * (1 - p) ^ (t * t) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : pairs.card = ((2 * n).choose t) ^ 2 := by
                simp [pairs, Finset.card_product, Finset.card_powersetCard, sq]
              rw [hcard]
              push_cast
              rfl
      have hchoose_sq :
          (((2 * n).choose t : ℝ) ^ 2) ≤ (Real.exp 1 * (2 * n : ℕ) / t) ^ (2 * t) := by
        have h1 := nat_choose_cast_le_exp_div_pow ht_pos (by omega : t ≤ 2 * n)
        have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        simpa [pow_mul, mul_comm 2 t] using h2
      have h1mp : (1 - p) ^ (t * t) ≤ Real.exp (-p * t * t) := by
        have h1 : 1 - p ≤ Real.exp (-p) := by
          simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p)
        have h2 : (1 - p) ^ (t * t) ≤ (Real.exp (-p)) ^ (t * t) :=
          pow_le_pow_left₀ (by linarith) h1 (t * t)
        refine h2.trans_eq ?_
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      have hexp_arg :
          (Real.exp 1 * (2 * n : ℕ) / t) ^ (2 * t) * Real.exp (-p * t * t) < 1 / 2 := by
        have hbase_pos : 0 < Real.exp 1 * (2 * n : ℕ) / t := by positivity
        have hpow_exp :
            (Real.exp 1 * (2 * n : ℕ) / t) ^ (2 * t) =
              Real.exp (2 * t * Real.log (Real.exp 1 * (2 * n : ℕ) / t)) := by
          conv_lhs => rw [← Real.exp_log hbase_pos]
          rw [← Real.exp_natCast_mul]
          congr 1
          push_cast
          ring
        rw [hpow_exp, ← Real.exp_add]
        have ht_ge_real : 8 * (Real.log Δ / Δ) * n ≤ t := Nat.le_ceil _
        have hpt : 2 * Real.log Δ ≤ p * t := by
          calc
            2 * Real.log Δ = (Δ / (4 * n)) * (8 * (Real.log Δ / Δ) * n) := by
              have hΔ_ne : (Δ : ℝ) ≠ 0 := by positivity
              have hn_ne : (n : ℝ) ≠ 0 := by positivity
              field_simp [hΔ_ne, hn_ne]
              ring
            _ ≤ p * t := mul_le_mul_of_nonneg_left ht_ge_real hp_pos.le
        have hratio_le : Real.exp 1 * (2 * n : ℕ) / t ≤ (Δ : ℝ) / 4 := by
          have he_lt_log : Real.exp 1 < Real.log Δ :=
            lt_trans (lt_trans Real.exp_one_lt_d9 (by norm_num)) (three_lt_log_of_le_27 hΔ)
          have hn_real : (n : ℝ) ≠ 0 := by positivity
          have h1 : Real.exp 1 * (2 * n : ℕ) / t ≤
              Real.exp 1 * (2 * n : ℕ) / (8 * (Real.log Δ / Δ) * n) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) ht_ge_real
          have h2 : Real.exp 1 * (2 * n : ℕ) / (8 * (Real.log Δ / Δ) * n) =
              (Real.exp 1 / Real.log Δ) * (Δ / 4) := by
            push_cast
            field_simp [hn_real, hlog_pos.ne']
            ring
          have h3 : Real.exp 1 / Real.log Δ ≤ 1 := (div_le_one hlog_pos).mpr he_lt_log.le
          calc
            Real.exp 1 * (2 * n : ℕ) / t ≤ (Real.exp 1 / Real.log Δ) * (Δ / 4) :=
              h2 ▸ h1
            _ ≤ 1 * (Δ / 4) := by gcongr
            _ = (Δ : ℝ) / 4 := one_mul _
        have hlog_ratio : Real.log (Real.exp 1 * (2 * n : ℕ) / t) ≤ Real.log Δ - Real.log 4 := by
          calc
            Real.log (Real.exp 1 * (2 * n : ℕ) / t) ≤ Real.log ((Δ : ℝ) / 4) :=
              Real.log_le_log hbase_pos hratio_le
            _ = Real.log Δ - Real.log 4 := Real.log_div (by positivity) (by norm_num)
        have hlog4 : (1 : ℝ) < Real.log 4 :=
          (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have hinner : 2 * Real.log (Real.exp 1 * (2 * n : ℕ) / t) - p * t ≤ -2 := by linarith
        have hneg1 : 2 * t * Real.log (Real.exp 1 * (2 * n : ℕ) / t) + (-p * t * t) < -1 := by
          have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht_pos
          have hfact : 2 * (t : ℝ) * Real.log (Real.exp 1 * (2 * n : ℕ) / t) + (-p * t * t) =
              (t : ℝ) * (2 * Real.log (Real.exp 1 * (2 * n : ℕ) / t) - p * t) := by ring
          rw [hfact]
          nlinarith
        have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
          have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          rw [Real.exp_neg, one_div]
          exact inv_strictAnti₀ (by norm_num) he2
        exact (Real.exp_lt_exp.mpr hneg1).trans hexp_neg1
      calc
        (∑ S : Finset (Fin (2 * n) × Fin (2 * n)),
            if badBiHole S then bernoulliWeight p S else 0)
          ≤ (((2 * n).choose t : ℝ) ^ 2) * (1 - p) ^ (t * t) := hsum_union
        _ ≤ (Real.exp 1 * (2 * n : ℕ) / t) ^ (2 * t) * Real.exp (-p * t * t) := by
            gcongr
        _ < 1 / 2 := hexp_arg
    have hgood : ∃ S : Finset (Fin (2 * n) × Fin (2 * n)), ¬ badDeg S ∧ ¬ badBiHole S := by
      by_contra hnone
      push Not at hnone
      have hle1 : (1 : ℝ) = ∑ S : Finset (Fin (2 * n) × Fin (2 * n)), bernoulliWeight p S :=
        (sum_bernoulliWeight p).symm
      have hterm : ∀ S : Finset (Fin (2 * n) × Fin (2 * n)),
          bernoulliWeight p S ≤
            (if badDeg S then bernoulliWeight p S else 0) +
              (if badBiHole S then bernoulliWeight p S else 0) := by
        intro S
        have hw : 0 ≤ bernoulliWeight p S :=
          bernoulliWeight_nonneg hp_pos.le hp_lt_one.le S
        by_cases hd : badDeg S
        · simp only [hd, ↓reduceIte]
          split_ifs <;> linarith
        · have hb : badBiHole S := hnone S hd
          simp [hd, hb]
      have hlt : ∑ S : Finset (Fin (2 * n) × Fin (2 * n)), bernoulliWeight p S < 1 := by
        calc
          ∑ S : Finset (Fin (2 * n) × Fin (2 * n)), bernoulliWeight p S
            ≤ ∑ S : Finset (Fin (2 * n) × Fin (2 * n)),
                ((if badDeg S then bernoulliWeight p S else 0) +
                  (if badBiHole S then bernoulliWeight p S else 0)) :=
              Finset.sum_le_sum fun S _ ↦ hterm S
          _ = (∑ S : Finset (Fin (2 * n) × Fin (2 * n)),
                if badDeg S then bernoulliWeight p S else 0) +
              (∑ S : Finset (Fin (2 * n) × Fin (2 * n)),
                if badBiHole S then bernoulliWeight p S else 0) := Finset.sum_add_distrib
          _ < 1 / 2 + 1 / 2 := add_lt_add hbadDeg_prob hbadBiHole_prob
          _ = 1 := by norm_num
      linarith
    obtain ⟨S, hdeg, hbi⟩ := hgood
    let goodA : Finset (Fin (2 * n)) :=
      Finset.univ.filter fun a : Fin (2 * n) ↦ #(S.filter (·.1 = a)) ≤ Δ
    have hgoodA_card : n ≤ goodA.card := by
      have hbad_le : #(Finset.univ.filter fun a : Fin (2 * n) ↦ Δ + 1 ≤ #(S.filter (·.1 = a))) ≤
          n := not_lt.mp hdeg
      have hpart : goodA.card +
          #(Finset.univ.filter fun a : Fin (2 * n) ↦ Δ + 1 ≤ #(S.filter (·.1 = a))) = 2 * n := by
        have hun : goodA ∪
            (Finset.univ.filter fun a : Fin (2 * n) ↦ Δ + 1 ≤ #(S.filter (·.1 = a))) =
              Finset.univ := by
          ext a; simp [goodA]; omega
        have hdisj : Disjoint goodA
            (Finset.univ.filter fun a : Fin (2 * n) ↦ Δ + 1 ≤ #(S.filter (·.1 = a))) := by
          rw [Finset.disjoint_left]
          intro a ha hb
          simp only [goodA, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          omega
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hgoodA_card
    let eA : Fin n ↪ Fin (2 * n) := (A.orderEmbOfFin hA_card).toEmbedding
    let eB : Fin n ↪ Fin (2 * n) := Fin.castLEEmb (by omega)
    let G : SimpleGraph (Fin n ⊕ Fin n) :=
      { Adj := fun x y ↦ match x, y with
          | Sum.inl i, Sum.inr j => (eA i, eB j) ∈ S
          | Sum.inr j, Sum.inl i => (eA i, eB j) ∈ S
          | _, _ => False
        symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
        loopless := ⟨by rintro (i | j) h <;> exact h⟩ }
    refine ⟨G, inferInstance, ?_, fun a ↦ ?_, fun A' B' k hbiG ↦ ?_⟩
    · intro x y hxy
      rcases x with i | j <;> rcases y with i' | j'
      · exact False.elim hxy
      · simp [completeBipartiteGraph_adj]
      · simp [completeBipartiteGraph_adj]
      · exact False.elim hxy
    · have ha_mem : eA a ∈ goodA := hA_sub (A.orderEmbOfFin_mem hA_card a)
      have ha_deg : #(S.filter (·.1 = eA a)) ≤ Δ :=
        (Finset.mem_filter.mp ha_mem).2
      rw [← card_neighborFinset_eq_degree]
      have hcard_le : #(G.neighborFinset (Sum.inl a)) ≤ #(S.filter (·.1 = eA a)) := by
        refine Finset.card_le_card_of_injOn
          (fun x ↦ match x with | Sum.inr j => (eA a, eB j) | Sum.inl _ => (eA a, eB a))
          (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
        · rcases x with i | j
          · simp [G] at hx
          · rw [Finset.mem_coe, mem_neighborFinset] at hx
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hx, rfl⟩)
        · rcases x₁ with i₁ | j₁ <;> rcases x₂ with i₂ | j₂
          · simp [G] at hx₁
          · simp [G] at hx₁
          · simp [G] at hx₂
          · exact congrArg Sum.inr (eB.injective (Prod.ext_iff.mp heq).2)
      exact hcard_le.trans ha_deg
    · by_contra! hk_ge
      have ht_le_k : t ≤ k := Nat.ceil_le.mpr hk_ge
      have hAk : t ≤ A'.card := ht_le_k.trans (hbiG.1.ge.trans (min_le_left _ _))
      have hBk : t ≤ B'.card := ht_le_k.trans (hbiG.1.ge.trans (min_le_right _ _))
      obtain ⟨A'', hA''_sub, hA''_card⟩ := Finset.exists_subset_card_eq hAk
      obtain ⟨B'', hB''_sub, hB''_card⟩ := Finset.exists_subset_card_eq hBk
      apply hbi
      refine ⟨A''.map eA, B''.map eB, by simpa using hA''_card, by simpa using hB''_card, ?_⟩
      rw [Finset.disjoint_left]
      intro e heS heRect
      rcases Finset.mem_product.mp heRect with ⟨he1, he2⟩
      obtain ⟨i, hi, hi_eq⟩ := Finset.mem_map.mp he1
      obtain ⟨j, hj, hj_eq⟩ := Finset.mem_map.mp he2
      have hij : (eA i, eB j) ∈ S := by
        have hpair : (eA i, eB j) = e := Prod.ext hi_eq hj_eq
        rwa [hpair]
      exact hbiG.2 i (hA''_sub hi) j (hB''_sub hj) hij

/-- Bi-hole existence formulation of the Axenovich–Sereni–Snyder–Weber theorem: under `27 ≤ Δ`
and `Δ / ln Δ ≤ n`, there exists an `n × n` bipartite graph with left degrees at most `Δ` that
has no bi-hole of size `k` whenever `8 * (ln Δ / Δ) * n ≤ k`. -/
theorem exists_bipartite_maxDegree_inl_le_and_not_hasBiHole {Δ n : ℕ} (hΔ : 27 ≤ Δ)
    (hn : (Δ : ℝ) / Real.log Δ ≤ n) :
    ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj),
      G ≤ completeBipartiteGraph (Fin n) (Fin n) ∧
        (∀ a : Fin n, G.degree (Sum.inl a) ≤ Δ) ∧
        ∀ k : ℕ, 8 * (Real.log Δ / Δ) * n ≤ k → ¬ G.HasBiHole k := by
  obtain ⟨G, inst, hG, hdeg, hbi⟩ := exists_bipartite_maxDegree_inl_le_and_not_isBiHole hΔ hn
  refine ⟨G, inst, hG, hdeg, fun k hk ⟨A', B', h⟩ ↦ ?_⟩
  exact (hbi A' B' k h).not_ge hk

end ASSW

end SimpleGraph
