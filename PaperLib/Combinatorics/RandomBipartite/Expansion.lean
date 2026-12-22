module

public import PaperLib.Combinatorics.RandomBipartite.Basic
public import PaperLib.Combinatorics.RandomBipartite.Threshold
public import PaperLib.Combinatorics.RandomBipartite.LocalSearchAllocation

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.Moments.Variance

/-!
# Bipartite Expansion of Subcritical Random $k$-Left-Regular Graphs

Develops the deterministic theory of vertex expansion in bipartite simple graphs
`G : SimpleGraph (U ⊕ V)` and proves asymptotic almost-sure vertex expansion for random
$k$-left-regular bipartite graphs (`k ≥ 3`).

First, we define `SimpleGraph.HasBipartiteExpansion G c`, give its finset-neighborhood
characterization, monotonicity under edge addition and parameter decrease, the Hall matching
consequence for `1 ≤ c`, the specialization to `KLeftRegularConfig.toGraph`, and concrete
unmarked witnesses under standard Lean axioms. Second, we prove under standard Lean axioms
that for `k ≥ 3` and `m(n) ≤ α n` with `α < 1`, a random $k$-left-regular configuration
expands all subsets of size at most `n / 8000` by a factor of `5 / 4` asymptotically almost
surely. Third, combining this small-set expansion estimate with a conditional sprinkling
argument using `SimpleGraph.KLeftRegularConfig.tendsto_lsa_linear_prob`, we deduce that for
`k ≥ 3` and any subcritical density `0 ≤ α < c^*_k`, there exists `η > 0` such that `ω.toGraph`
is a `(1 + η)`-bipartite expander asymptotically almost surely.

## Main declarations

- **General bipartite expansion (`SimpleGraph`)**:
  `SimpleGraph.HasBipartiteExpansion`, `SimpleGraph.hasBipartiteExpansion_def`,
  `SimpleGraph.hasBipartiteExpansion_iff`, `SimpleGraph.hasBipartiteExpansion_iff_finset`,
  `SimpleGraph.HasBipartiteExpansion.mono`,
  `SimpleGraph.HasBipartiteExpansion.hasLeftPerfectMatching`,
  `SimpleGraph.KLeftRegularConfig.toGraph_hasBipartiteExpansion_iff`.
- **Concrete unmarked witnesses**:
  `SimpleGraph.hasBipartiteExpansion_witnessLeftMatchingConfig`,
  `SimpleGraph.not_hasBipartiteExpansion_witnessUniformNoLeftMatchingConfig`,
  `SimpleGraph.nontrivial_kLeftRegularConfig_three_six_three`,
  `SimpleGraph.witnessThreeExpandingConfig`,
  `SimpleGraph.witnessThreeExpandingConfig_apply`,
  `SimpleGraph.hasBipartiteExpansion_witnessThreeExpandingConfig`.
- **Small-set expansion under standard Lean axioms**:
  `SimpleGraph.KLeftRegularConfig.tendsto_small_set_expansion_prob`.
- **Subcritical `(1 + η)`-expansion corollary**:
  `SimpleGraph.KLeftRegularConfig.exists_expansion_prob_tendsto`.

## References

* Megha Khosla, Avishek Anand, *Revisiting the Auction Algorithm for Weighted Bipartite Perfect
  Matchings*, arXiv:2101.07155 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Nat Topology

namespace SimpleGraph

/-! ### 1. General bipartite vertex expansion -/

section BipartiteExpansion

/-- A simple graph `G` on `U ⊕ V` has *bipartite expansion* `c : ℝ` if every finite subset
`S : Finset U` of the left part has at least `c * S.card` neighbors in `V`. -/
def HasBipartiteExpansion {U V : Type*} (G : SimpleGraph (U ⊕ V)) (c : ℝ) : Prop :=
  ∀ S : Finset U, c * (S.card : ℝ) ≤ ({v : V | ∃ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)}.ncard : ℝ)

/-- Definitional unfolding of `SimpleGraph.HasBipartiteExpansion`. -/
theorem hasBipartiteExpansion_def {U V : Type*} (G : SimpleGraph (U ⊕ V)) (c : ℝ) :
    G.HasBipartiteExpansion c =
      (∀ S : Finset U,
        c * (S.card : ℝ) ≤
          ({v : V | ∃ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)}.ncard : ℝ)) := by
  unfold HasBipartiteExpansion
  rfl

/-- Logical characterization of `SimpleGraph.HasBipartiteExpansion`. -/
@[grind =]
theorem hasBipartiteExpansion_iff {U V : Type*} (G : SimpleGraph (U ⊕ V)) (c : ℝ) :
    G.HasBipartiteExpansion c ↔
      ∀ S : Finset U,
        c * (S.card : ℝ) ≤
          ({v : V | ∃ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)}.ncard : ℝ) := by
  rw [hasBipartiteExpansion_def]

/-- Finset-neighborhood characterization of `SimpleGraph.HasBipartiteExpansion` when `V` is finite
and `G.Adj` is decidable. -/
theorem hasBipartiteExpansion_iff_finset {U V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (c : ℝ) :
    G.HasBipartiteExpansion c ↔
      ∀ S : Finset U, c * (S.card : ℝ) ≤ ((S.biUnion fun u ↦ leftNeighbors G u).card : ℝ) := by
  rw [hasBipartiteExpansion_iff]
  refine forall_congr' fun S ↦ ?_
  have hset : ((S.biUnion fun u ↦ leftNeighbors G u : Finset V) : Set V) =
      {v : V | ∃ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)} := by
    ext v
    simp
  rw [← hset, Set.ncard_coe_finset]

/-- Monotonicity of `HasBipartiteExpansion`: adding edges or decreasing the expansion factor
preserves bipartite expansion when `V` is finite. -/
theorem HasBipartiteExpansion.mono {U V : Type*} [Finite V] {G H : SimpleGraph (U ⊕ V)}
    (hGH : G ≤ H) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (hG : G.HasBipartiteExpansion c₂) :
    H.HasBipartiteExpansion c₁ := by
  rw [hasBipartiteExpansion_iff] at hG ⊢
  intro S
  have hsub : {v : V | ∃ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)} ⊆
      {v : V | ∃ u ∈ S, H.Adj (Sum.inl u) (Sum.inr v)} := by
    rintro v ⟨u, hu, hadj⟩
    exact ⟨u, hu, hGH hadj⟩
  have hncard : {v : V | ∃ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)}.ncard ≤
      {v : V | ∃ u ∈ S, H.Adj (Sum.inl u) (Sum.inr v)}.ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hmul : c₁ * (S.card : ℝ) ≤ c₂ * (S.card : ℝ) :=
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
  exact hmul.trans ((hG S).trans (Nat.cast_le.mpr hncard))

/-- Any finite bipartite graph with bipartite expansion `c ≥ 1` admits a left-perfect matching. -/
theorem HasBipartiteExpansion.hasLeftPerfectMatching {U V : Type*} [Finite U] [Finite V]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {c : ℝ} (hc : 1 ≤ c) (hexp : G.HasBipartiteExpansion c) :
    G.HasLeftPerfectMatching := by
  rw [hasLeftPerfectMatching_iff_hall G hbip]
  intro S
  rw [hasBipartiteExpansion_iff] at hexp
  have hle : (S.card : ℝ) ≤ ({v : V | ∃ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)}.ncard : ℝ) :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hc).trans (hexp S)
  exact_mod_cast hle

/-- Specialization of `SimpleGraph.HasBipartiteExpansion` to the graph `ω.toGraph` of a
$k$-left-regular configuration `ω`. -/
theorem KLeftRegularConfig.toGraph_hasBipartiteExpansion_iff {m n k : ℕ}
    (ω : KLeftRegularConfig m n k) (c : ℝ) :
    ω.toGraph.HasBipartiteExpansion c ↔
      ∀ S : Finset (Fin m), c * (S.card : ℝ) ≤ ((S.biUnion fun u ↦ (ω u).val).card : ℝ) := by
  rw [hasBipartiteExpansion_iff_finset]
  refine forall_congr' fun S ↦ ?_
  simp only [KLeftRegularConfig.leftNeighbors_toGraph]

end BipartiteExpansion

/-! ### 2. Concrete unmarked witnesses -/

section ConcreteWitnesses

/-- The $2$-left-regular configuration `witnessLeftMatchingConfig` on `Fin 2 ⊕ Fin 3` has
bipartite expansion `3 / 2`. -/
theorem hasBipartiteExpansion_witnessLeftMatchingConfig :
    witnessLeftMatchingConfig.toGraph.HasBipartiteExpansion (3 / 2 : ℝ) := by
  rw [KLeftRegularConfig.toGraph_hasBipartiteExpansion_iff]
  intro S
  have hnat : 3 * S.card ≤ 2 * (S.biUnion fun u ↦ (witnessLeftMatchingConfig u).val).card := by
    revert S
    decide
  have hreal : (3 : ℝ) * (S.card : ℝ) ≤
      2 * ((S.biUnion fun u ↦ (witnessLeftMatchingConfig u).val).card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- The uniform configuration `witnessUniformNoLeftMatchingConfig` on `Fin 3 ⊕ Fin 3` fails
bipartite expansion `1` since it admits no left-perfect matching. -/
theorem not_hasBipartiteExpansion_witnessUniformNoLeftMatchingConfig :
    ¬ witnessUniformNoLeftMatchingConfig.toGraph.HasBipartiteExpansion 1 :=
  fun hexp ↦ not_hasLeftPerfectMatching_witnessUniformNoLeftMatchingConfig
    (hexp.hasLeftPerfectMatching
      witnessUniformNoLeftMatchingConfig.toGraph_isBipartiteWith le_rfl)

/-- `KLeftRegularConfig 3 6 3` is nontrivial. -/
theorem nontrivial_kLeftRegularConfig_three_six_three : Nontrivial (KLeftRegularConfig 3 6 3) :=
  nontrivial_kLeftRegularConfig_iff.mpr (by decide)

/-- Explicit $3$-left-regular configuration in `KLeftRegularConfig 3 6 3` assigning `{0, 1, 2}`,
`{2, 3, 4}`, and `{4, 5, 0}` to the three left vertices. -/
def witnessThreeExpandingConfig : KLeftRegularConfig 3 6 3 :=
  fun u ↦ match u with
    | 0 => ⟨{0, 1, 2}, by decide⟩
    | 1 => ⟨{2, 3, 4}, by decide⟩
    | 2 => ⟨{4, 5, 0}, by decide⟩

/-- Explicit right-neighborhood evaluation for `witnessThreeExpandingConfig`. -/
@[simp]
theorem witnessThreeExpandingConfig_apply (u : Fin 3) :
    (witnessThreeExpandingConfig u).val =
      match u with
      | 0 => {0, 1, 2}
      | 1 => {2, 3, 4}
      | 2 => {4, 5, 0} := by
  fin_cases u <;> rfl

/-- `witnessThreeExpandingConfig.toGraph` has bipartite expansion `5 / 4` (in fact `3 / 2`). -/
theorem hasBipartiteExpansion_witnessThreeExpandingConfig :
    witnessThreeExpandingConfig.toGraph.HasBipartiteExpansion (5 / 4 : ℝ) := by
  rw [KLeftRegularConfig.toGraph_hasBipartiteExpansion_iff]
  intro S
  have hnat : 5 * S.card ≤ 4 * (S.biUnion fun u ↦ (witnessThreeExpandingConfig u).val).card := by
    revert S
    decide
  have hreal : (5 : ℝ) * (S.card : ℝ) ≤
      4 * ((S.biUnion fun u ↦ (witnessThreeExpandingConfig u).val).card : ℝ) := by
    exact_mod_cast hnat
  linarith

end ConcreteWitnesses

/-! ### 3. Elementary small-set expansion under standard Lean axioms -/

section SmallSetExpansion

private lemma card_kSubset_filter_subset (n k : ℕ) (T : Finset (Fin n)) :
    (Finset.univ.filter fun A : KSubset n k ↦ A.val ⊆ T).card = T.card.choose k := by
  rw [← Finset.card_powersetCard k T]
  refine Finset.card_bij (fun A _ ↦ A.val) (fun A hA ↦ ?_) (fun _ _ _ _ h ↦ KSubset.ext h)
    (fun B hB ↦ ?_)
  · exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hA).2, A.card_eq⟩
  · rw [Finset.mem_powersetCard] at hB
    exact ⟨⟨B, hB.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.1⟩, rfl⟩

private lemma kSubsetUniformPMF_measure_subset (n k : ℕ) (hkn : k ≤ n) (T : Finset (Fin n)) :
    (kSubsetUniformPMF n k hkn).toMeasure {A : KSubset n k | A.val ⊆ T} =
      (T.card.choose k : ℝ≥0∞) / (n.choose k : ℝ≥0∞) := by
  classical
  let F : Finset (KSubset n k) := Finset.univ.filter fun A ↦ A.val ⊆ T
  have hF : (F : Set (KSubset n k)) = {A : KSubset n k | A.val ⊆ T} := by
    ext A
    simp [F]
  have hU : (F : Set (KSubset n k)) = ⋃ A ∈ F, ({A} : Set (KSubset n k)) := by
    ext A
    simp
  rw [← hF, hU, measure_biUnion_finset (fun A₁ _ A₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun A _ ↦ measurableSet_singleton A)]
  rw [Finset.sum_congr rfl (fun A _ ↦ kSubsetUniformPMF_toMeasure_singleton n k hkn A),
    Finset.sum_const, nsmul_eq_mul, card_kSubset_filter_subset, div_eq_mul_inv]

private lemma kSubsetUniformPMF_real_subset (n k : ℕ) (hkn : k ≤ n) (T : Finset (Fin n)) :
    ((kSubsetUniformPMF n k hkn).toMeasure).real {A : KSubset n k | A.val ⊆ T} =
      (T.card.choose k : ℝ) / (n.choose k : ℝ) := by
  rw [measureReal_def, kSubsetUniformPMF_measure_subset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma kLeftRegularMeasure_real_all_subset (m n k : ℕ) (hkn : k ≤ n)
    (S : Finset (Fin m)) (T : Finset (Fin n)) :
    (kLeftRegularMeasure m n k hkn).real {ω | ∀ u ∈ S, (ω u).val ⊆ T} =
      ((T.card.choose k : ℝ) / (n.choose k : ℝ)) ^ S.card := by
  classical
  let A : Set (KLeftRegularConfig m n k) := {ω | ∀ u ∈ S, (ω u).val ⊆ T}
  let F : Fin m → Finset (KSubset n k) := fun u ↦
    if u ∈ S then Finset.univ.filter fun B : KSubset n k ↦ B.val ⊆ T else Finset.univ
  have hA_card : A.toFinset.card = ∏ u : Fin m, (F u).card := by
    rw [← Finset.card_pi]
    refine Finset.card_bij (fun ω _ u _ ↦ ω u) (fun ω hω ↦ ?_)
      (fun _ _ _ _ h ↦ funext fun u ↦ congrFun (congrFun h u) (Finset.mem_univ u))
      (fun g hg ↦ ?_)
    · rw [Set.mem_toFinset] at hω
      rw [Finset.mem_pi]
      intro u _
      dsimp only [F]
      split_ifs with hu
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω u hu⟩
      · exact Finset.mem_univ _
    · rw [Finset.mem_pi] at hg
      refine ⟨fun u ↦ g u (Finset.mem_univ u), ?_, rfl⟩
      rw [Set.mem_toFinset]
      intro u hu
      have hgu := hg u (Finset.mem_univ u)
      dsimp only [F] at hgu
      split_ifs at hgu
      exact (Finset.mem_filter.mp hgu).2
  have hterm : ∀ u : Fin m,
      ((F u).card : ℝ) / (n.choose k : ℝ) =
        if u ∈ S then (T.card.choose k : ℝ) / (n.choose k : ℝ) else 1 := by
    intro u
    dsimp only [F]
    split_ifs with hu
    · rw [card_kSubset_filter_subset]
    · have hchoose_pos : (n.choose k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
      rw [Finset.card_univ, Fintype.card_kSubset, div_self hchoose_pos]
  rw [show {ω : KLeftRegularConfig m n k | ∀ u ∈ S, (ω u).val ⊆ T} = A from rfl,
    kLeftRegularMeasure_real_apply, hA_card, Nat.cast_prod,
    show ((n.choose k : ℝ) ^ m) = ∏ _u : Fin m, (n.choose k : ℝ) from by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
    ← Finset.prod_div_distrib, Finset.prod_congr rfl fun u _ ↦ hterm u,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private lemma real_compl_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_compl hs, measureReal_def μ Set.univ, measure_univ, ENNReal.toReal_one]

private lemma descFactorial_mul_pow_le {t n : ℕ} (htn : t ≤ n) (j : ℕ) :
    t.descFactorial j * n ^ j ≤ n.descFactorial j * t ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have hstep : (t - j) * n ≤ (n - j) * t := by
      rcases le_or_gt t j with h | h
      · simp [Nat.sub_eq_zero_of_le h]
      · have hjle : j ≤ t := h.le
        have hjn : j ≤ n := hjle.trans htn
        zify [hjle, hjn]
        nlinarith
    calc
      ((t - j) * t.descFactorial j) * (n ^ j * n)
          = (t.descFactorial j * n ^ j) * ((t - j) * n) := by ring
      _ ≤ (n.descFactorial j * t ^ j) * ((n - j) * t) := Nat.mul_le_mul ih hstep
      _ = ((n - j) * n.descFactorial j) * (t ^ j * t) := by ring

private lemma choose_div_choose_le_pow {t n k : ℕ} (htn : t ≤ n) (hkn : k ≤ n) :
    (t.choose k : ℝ) / (n.choose k : ℝ) ≤ ((t : ℝ) / (n : ℝ)) ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k = 0 := by omega
    have ht0 : t = 0 := by omega
    subst hk0 ht0
    simp
  · have hdesc : t.descFactorial k * n ^ k ≤ n.descFactorial k * t ^ k :=
      descFactorial_mul_pow_le htn k
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      at hdesc
    have hnat : t.choose k * n ^ k ≤ n.choose k * t ^ k := by
      have hfac : 0 < k ! := Nat.factorial_pos k
      have hdesc' : k ! * (t.choose k * n ^ k) ≤ k ! * (n.choose k * t ^ k) := by
        linarith
      exact Nat.le_of_mul_le_mul_left hdesc' hfac
    have hreal : (t.choose k : ℝ) * (n : ℝ) ^ k ≤ (n.choose k : ℝ) * (t : ℝ) ^ k := by
      exact_mod_cast hnat
    have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hkn)
    have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hn) k
    rw [div_pow, div_le_div_iff₀ hchoose_pos hn_pow_pos]
    exact hreal.trans_eq (mul_comm _ _)

private lemma nat_choose_le_three_mul_div_pow (n r : ℕ) (hr : 1 ≤ r) :
    (n.choose r : ℝ) ≤ (3 * (n : ℝ) / (r : ℝ)) ^ r := by
  have h1 : (n.choose r : ℝ) ≤ (n : ℝ) ^ r / (r ! : ℝ) := Nat.choose_le_pow_div r n
  have h2 : (r : ℝ) ^ r / (r ! : ℝ) ≤ Real.exp (r : ℝ) := by
    have hsum : (r : ℝ) ^ r / (r ! : ℝ) ≤
        ∑ i ∈ Finset.range (r + 1), (r : ℝ) ^ i / (i ! : ℝ) :=
      Finset.single_le_sum (f := fun i ↦ (r : ℝ) ^ i / (i ! : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self r))
    exact hsum.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg r) (r + 1))
  have hexp : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by
    rw [← Real.exp_natCast_mul, mul_one]
  have h3 : (Real.exp 1) ^ r ≤ (3 : ℝ) ^ r :=
    pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le r
  have hfac_pos : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hrpow_pos : (0 : ℝ) < (r : ℝ) ^ r := pow_pos hr_pos r
  have hbound : (r : ℝ) ^ r ≤ (3 : ℝ) ^ r * (r ! : ℝ) := by
    have htmp : (r : ℝ) ^ r / (r ! : ℝ) ≤ (3 : ℝ) ^ r := h2.trans (hexp ▸ h3)
    exact (div_le_iff₀ hfac_pos).mp htmp
  have hinv : (1 : ℝ) / (r ! : ℝ) ≤ (3 / (r : ℝ)) ^ r := by
    rw [div_pow, div_le_div_iff₀ hfac_pos hrpow_pos]
    simpa using hbound
  calc
    (n.choose r : ℝ) ≤ (n : ℝ) ^ r / (r ! : ℝ) := h1
    _ = (n : ℝ) ^ r * ((1 : ℝ) / (r ! : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ r * (3 / (r : ℝ)) ^ r :=
      mul_le_mul_of_nonneg_left hinv (pow_nonneg (Nat.cast_nonneg n) r)
    _ = (3 * (n : ℝ) / (r : ℝ)) ^ r := by rw [← mul_pow]; ring_nf

private lemma nat_cast_le_three_halves_pow : ∀ s : ℕ, (s : ℝ) ≤ ((3 : ℝ) / 2) ^ s
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | s + 3 => by
    have ih := nat_cast_le_three_halves_pow (s + 2)
    have h1 : ((s + 3 : ℕ) : ℝ) ≤ ((3 : ℝ) / 2) * ((s + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    calc
      ((s + 3 : ℕ) : ℝ) ≤ ((3 : ℝ) / 2) * ((s + 2 : ℕ) : ℝ) := h1
      _ ≤ ((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (s + 2) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ((3 : ℝ) / 2) ^ (s + 3) := by rw [← pow_succ']

private lemma small_set_term_bound {m n k s : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) (hmn : m ≤ n)
    (hs3 : 3 ≤ s) (hsn : 8000 * s ≤ n) :
    let t := (5 * s) / 4
    (m.choose s : ℝ) * (n.choose t : ℝ) * ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s ≤
      (5 / (4 * (n : ℝ))) * ((3 : ℝ) / 4) ^ s := by
  intro t
  have ht_ge_s : s ≤ t := by
    change s ≤ (5 * s) / 4
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have ht_le_two_s : t ≤ 2 * s := by
    have h4t : 4 * t ≤ 5 * s := Nat.mul_div_le (5 * s) 4
    omega
  have ht_le_n : t ≤ n := by omega
  have ht1 : 1 ≤ t := by omega
  have hs1 : 1 ≤ s := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  set x : ℝ := (5 * (s : ℝ)) / (4 * (n : ℝ))
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 1 / 6400 := by
    have hsn' : 8000 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
    dsimp only [x]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hm_choose : (m.choose s : ℝ) ≤ (3 * (n : ℝ) / (s : ℝ)) ^ s := by
    have hle : (m.choose s : ℝ) ≤ (n.choose s : ℝ) := by
      exact_mod_cast Nat.choose_le_choose s hmn
    exact hle.trans (nat_choose_le_three_mul_div_pow n s hs1)
  have ht_choose : (n.choose t : ℝ) ≤ (3 * (n : ℝ) / (t : ℝ)) ^ t :=
    nat_choose_le_three_mul_div_pow n t ht1
  have hprob : ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s ≤ x ^ (3 * s) := by
    have hbase1 : (t.choose k : ℝ) / (n.choose k : ℝ) ≤ ((t : ℝ) / (n : ℝ)) ^ k :=
      choose_div_choose_le_pow ht_le_n hkn
    have htn_nonneg : 0 ≤ (t : ℝ) / (n : ℝ) := by positivity
    have htn_le_one : (t : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast ht_le_n
    have hbase2 : ((t : ℝ) / (n : ℝ)) ^ k ≤ ((t : ℝ) / (n : ℝ)) ^ 3 :=
      pow_le_pow_of_le_one htn_nonneg htn_le_one hk
    have htx : (t : ℝ) / (n : ℝ) ≤ x := by
      have h4t : (4 * (t : ℝ)) ≤ 5 * (s : ℝ) := by
        exact_mod_cast Nat.mul_div_le (5 * s) 4
      dsimp only [x]
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      nlinarith
    have hbase3 : ((t : ℝ) / (n : ℝ)) ^ 3 ≤ x ^ 3 :=
      pow_le_pow_left₀ htn_nonneg htx 3
    have hbase : (t.choose k : ℝ) / (n.choose k : ℝ) ≤ x ^ 3 :=
      hbase1.trans (hbase2.trans hbase3)
    have hnonneg : 0 ≤ (t.choose k : ℝ) / (n.choose k : ℝ) := by positivity
    calc
      ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s ≤ (x ^ 3) ^ s := pow_le_pow_left₀ hnonneg hbase s
      _ = x ^ (3 * s) := by rw [← pow_mul]
  have hsplit : x ^ (3 * s) = x ^ s * x ^ t * x ^ (2 * s - t) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hpart1 : (3 * (n : ℝ) / (s : ℝ)) ^ s * x ^ s = ((15 : ℝ) / 4) ^ s := by
    rw [← mul_pow]
    congr 1
    dsimp only [x]
    field_simp [hs_pos.ne', hn_pos.ne']
    ring
  have hpart2 : (3 * (n : ℝ) / (t : ℝ)) ^ t * x ^ t ≤ ((15 : ℝ) / 4) ^ t := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ t
    have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge_s
    dsimp only [x]
    calc
      3 * (n : ℝ) / (t : ℝ) * (5 * (s : ℝ) / (4 * (n : ℝ)))
          = (15 / 4 : ℝ) * ((s : ℝ) / (t : ℝ)) := by
            field_simp [ht_pos.ne', hn_pos.ne']
            ring
      _ ≤ (15 / 4 : ℝ) * 1 := by
        refine mul_le_mul_of_nonneg_left ((div_le_one ht_pos).mpr hst') (by norm_num)
      _ = 15 / 4 := mul_one _
  have hpow34 : ((15 : ℝ) / 4) ^ (s + t) ≤ (34 : ℝ) ^ s := by
    have h4st : 4 * (s + t) ≤ 9 * s := by
      have h4t : 4 * t ≤ 5 * s := Nat.mul_div_le (5 * s) 4
      omega
    have h4th : (((15 : ℝ) / 4) ^ (s + t)) ^ 4 ≤ ((34 : ℝ) ^ s) ^ 4 := by
      have h1 : (((15 : ℝ) / 4) ^ (s + t)) ^ 4 = ((15 : ℝ) / 4) ^ (4 * (s + t)) := by
        rw [← pow_mul, mul_comm]
      have h2 : ((15 : ℝ) / 4) ^ (4 * (s + t)) ≤ ((15 : ℝ) / 4) ^ (9 * s) :=
        pow_le_pow_right₀ (by norm_num) h4st
      have h3 : ((15 : ℝ) / 4) ^ (9 * s) = (((15 : ℝ) / 4) ^ 9) ^ s := by rw [pow_mul]
      have h4 : (((15 : ℝ) / 4) ^ 9) ^ s ≤ ((34 : ℝ) ^ 4) ^ s :=
        pow_le_pow_left₀ (by positivity) (by norm_num) s
      have h5 : ((34 : ℝ) ^ 4) ^ s = ((34 : ℝ) ^ s) ^ 4 := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      exact h1.trans_le (h2.trans (h3.trans_le (h4.trans_eq h5)))
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4th
  have hterm : (m.choose s : ℝ) * (n.choose t : ℝ) * ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s ≤
      (34 : ℝ) ^ s * x ^ (2 * s - t) := by
    calc
      (m.choose s : ℝ) * (n.choose t : ℝ) * ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s
          ≤ (3 * (n : ℝ) / (s : ℝ)) ^ s * (3 * (n : ℝ) / (t : ℝ)) ^ t * x ^ (3 * s) := by
            refine mul_le_mul (mul_le_mul hm_choose ht_choose (by positivity) (by positivity))
              hprob (by positivity) (by positivity)
      _ = ((3 * (n : ℝ) / (s : ℝ)) ^ s * x ^ s) *
            ((3 * (n : ℝ) / (t : ℝ)) ^ t * x ^ t) * x ^ (2 * s - t) := by
            rw [hsplit]
            ring
      _ ≤ ((15 : ℝ) / 4) ^ s * ((15 : ℝ) / 4) ^ t * x ^ (2 * s - t) := by
            refine mul_le_mul
              (mul_le_mul (le_of_eq hpart1) hpart2 (by positivity) (by positivity))
              le_rfl (by positivity) (by positivity)
      _ = ((15 : ℝ) / 4) ^ (s + t) * x ^ (2 * s - t) := by rw [← pow_add]
      _ ≤ (34 : ℝ) ^ s * x ^ (2 * s - t) :=
            mul_le_mul_of_nonneg_right hpow34 (by positivity)
  have hexp_ge : s + 2 ≤ 2 * (2 * s - t) := by
    have h4t : 4 * t ≤ 5 * s := Nat.mul_div_le (5 * s) 4
    omega
  have hx_le_one : x ≤ 1 := hx_le.trans (by norm_num)
  have hsq : ((m.choose s : ℝ) * (n.choose t : ℝ) *
      ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s) ^ 2 ≤ (x * ((1 : ℝ) / 2) ^ s) ^ 2 := by
    have h1 : ((m.choose s : ℝ) * (n.choose t : ℝ) *
        ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s) ^ 2 ≤ ((34 : ℝ) ^ s * x ^ (2 * s - t)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hterm 2
    have h2 : ((34 : ℝ) ^ s * x ^ (2 * s - t)) ^ 2 =
        (1156 : ℝ) ^ s * x ^ (2 * (2 * s - t)) := by
      rw [mul_pow, pow_right_comm (34 : ℝ) s 2, ← pow_mul x (2 * s - t) 2, mul_comm (2 * s - t) 2]
      norm_num [show (34 : ℝ) ^ 2 = 1156 by norm_num]
    have h3 : (1156 : ℝ) ^ s * x ^ (2 * (2 * s - t)) ≤ (1156 : ℝ) ^ s * x ^ (s + 2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx_pos.le hx_le_one hexp_ge) (by positivity)
    have h4 : (1156 : ℝ) ^ s * x ^ (s + 2) = x ^ 2 * ((1156 : ℝ) * x) ^ s := by
      rw [pow_add, mul_pow]
      ring
    have h5 : x ^ 2 * ((1156 : ℝ) * x) ^ s ≤ x ^ 2 * ((1 : ℝ) / 4) ^ s := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ s) (by positivity)
      linarith
    have h6 : x ^ 2 * ((1 : ℝ) / 4) ^ s = (x * ((1 : ℝ) / 2) ^ s) ^ 2 := by
      rw [mul_pow, pow_right_comm _ s 2]
      norm_num
    exact h1.trans (h2.trans_le (h3.trans (h4.trans_le (h5.trans_eq h6))))
  have hroot : (m.choose s : ℝ) * (n.choose t : ℝ) *
      ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s ≤ x * ((1 : ℝ) / 2) ^ s :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  calc
    (m.choose s : ℝ) * (n.choose t : ℝ) * ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s
        ≤ x * ((1 : ℝ) / 2) ^ s := hroot
    _ = (5 / (4 * (n : ℝ))) * (s : ℝ) * ((1 : ℝ) / 2) ^ s := by
          dsimp only [x]
          ring
    _ ≤ (5 / (4 * (n : ℝ))) * (((3 : ℝ) / 2) ^ s) * ((1 : ℝ) / 2) ^ s := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (nat_cast_le_three_halves_pow s) (by positivity))
            (by positivity)
    _ = (5 / (4 * (n : ℝ))) * ((3 : ℝ) / 4) ^ s := by
          rw [mul_assoc, ← mul_pow]
          norm_num

private lemma small_set_fail_prob_le {m n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) (hmn : m ≤ n) :
    (kLeftRegularMeasure m n k hkn).real
      {ω : KLeftRegularConfig m n k | ∃ S : Finset (Fin m),
        (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) ∧
        ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (5 / 4 : ℝ) * (S.card : ℝ)} ≤
      5 / (n : ℝ) := by
  classical
  let sMax := Nat.min m (n / 8000)
  let bad : Set (KLeftRegularConfig m n k) :=
    {ω | ∃ S : Finset (Fin m),
      (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) ∧
      ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (5 / 4 : ℝ) * (S.card : ℝ)}
  let cover : Set (KLeftRegularConfig m n k) :=
    ⋃ s ∈ Finset.Icc 3 sMax,
      ⋃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
      ⋃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ((5 * s) / 4),
        {ω : KLeftRegularConfig m n k | ∀ u ∈ S, (ω u).val ⊆ T}
  have hsub : bad ⊆ cover := by
    intro ω ⟨S, hScard, hSfail⟩
    set s := S.card
    have hs3 : 3 ≤ s := by
      by_contra hlt
      have hsle2 : s ≤ 2 := by omega
      rcases Nat.eq_zero_or_pos s with hs0 | hspos
      · have hS0 : S = ∅ := Finset.card_eq_zero.mp hs0
        simp [hS0, hs0] at hSfail
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp hspos
        have hsub_u : (ω u).val ⊆ S.biUnion fun u' ↦ (ω u').val :=
          Finset.subset_biUnion_of_mem (fun u' ↦ (ω u').val) hu
        have hk_le : k ≤ (S.biUnion fun u' ↦ (ω u').val).card := by
          simpa only [KSubset.card_coe] using Finset.card_le_card hsub_u
        have hk_real : (k : ℝ) ≤ ((S.biUnion fun u' ↦ (ω u').val).card : ℝ) := by
          exact_mod_cast hk_le
        have hs_real : (s : ℝ) ≤ 2 := by exact_mod_cast hsle2
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
    have hsm : s ≤ m := by
      simpa [s] using Finset.card_le_univ S
    have hsn : 8000 * s ≤ n := by
      have h8000 : (8000 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast h8000
    have hsdiv : s ≤ n / 8000 :=
      (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith [hsn])
    have hs_mem : s ∈ Finset.Icc 3 sMax := Finset.mem_Icc.mpr ⟨hs3, le_min hsm hsdiv⟩
    have hS_mem : S ∈ (Finset.univ : Finset (Fin m)).powersetCard s :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩
    let t := (5 * s) / 4
    have hbi_le_t : (S.biUnion fun u ↦ (ω u).val).card ≤ t := by
      have h4 : (4 : ℝ) * ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < 5 * (s : ℝ) := by
        linarith
      have h4nat : 4 * (S.biUnion fun u ↦ (ω u).val).card < 5 * s := by exact_mod_cast h4
      have hle' : 4 * (S.biUnion fun u ↦ (ω u).val).card ≤ 5 * s := h4nat.le
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith [hle'])
    have ht_le_n : t ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      have h4t : 4 * t ≤ 5 * s := Nat.mul_div_le (5 * s) 4
      omega
    obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hbi_le_t ht_le_n
    have hT_mem : T ∈ (Finset.univ : Finset (Fin n)).powersetCard t :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩
    refine Set.mem_iUnion₂.mpr ⟨s, hs_mem, Set.mem_iUnion₂.mpr ⟨S, hS_mem,
      Set.mem_iUnion₂.mpr ⟨T, hT_mem, fun u hu ↦ (Finset.subset_biUnion_of_mem _ hu).trans hST⟩⟩⟩
  have hmeas_le : (kLeftRegularMeasure m n k hkn).real bad ≤
      (kLeftRegularMeasure m n k hkn).real cover :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hunion : (kLeftRegularMeasure m n k hkn).real cover ≤
      ∑ s ∈ Finset.Icc 3 sMax,
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ((5 * s) / 4),
            (kLeftRegularMeasure m n k hkn).real {ω | ∀ u ∈ S, (ω u).val ⊆ T} := by
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
    exact measureReal_biUnion_finset_le _ _
  have hsum_eval :
      (∑ s ∈ Finset.Icc 3 sMax,
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ((5 * s) / 4),
            (kLeftRegularMeasure m n k hkn).real {ω | ∀ u ∈ S, (ω u).val ⊆ T}) =
      ∑ s ∈ Finset.Icc 3 sMax,
        (m.choose s : ℝ) * (n.choose ((5 * s) / 4) : ℝ) *
          ((((5 * s) / 4).choose k : ℝ) / (n.choose k : ℝ)) ^ s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hinner :
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ((5 * s) / 4),
            (kLeftRegularMeasure m n k hkn).real {ω | ∀ u ∈ S, (ω u).val ⊆ T}) =
        ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          (n.choose ((5 * s) / 4) : ℝ) *
            ((((5 * s) / 4).choose k : ℝ) / (n.choose k : ℝ)) ^ s := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.mem_powersetCard] at hS
      have hTsum :
          (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ((5 * s) / 4),
            (kLeftRegularMeasure m n k hkn).real {ω | ∀ u ∈ S, (ω u).val ⊆ T}) =
          ∑ _T ∈ (Finset.univ : Finset (Fin n)).powersetCard ((5 * s) / 4),
            ((((5 * s) / 4).choose k : ℝ) / (n.choose k : ℝ)) ^ s := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [Finset.mem_powersetCard] at hT
        rw [kLeftRegularMeasure_real_all_subset, hS.2, hT.2]
      rw [hTsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hterm_sum :
      (∑ s ∈ Finset.Icc 3 sMax,
        (m.choose s : ℝ) * (n.choose ((5 * s) / 4) : ℝ) *
          ((((5 * s) / 4).choose k : ℝ) / (n.choose k : ℝ)) ^ s) ≤
      ∑ s ∈ Finset.Icc 3 sMax, (5 / (4 * (n : ℝ))) * ((3 : ℝ) / 4) ^ s := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [Finset.mem_Icc] at hs
    have hsdiv : s ≤ n / 8000 := hs.2.trans (Nat.min_le_right m (n / 8000))
    have hsn : 8000 * s ≤ n := by linarith [(Nat.le_div_iff_mul_le (by norm_num)).mp hsdiv]
    exact small_set_term_bound hk hkn hmn hs.1 hsn
  have hgeom :
      (∑ s ∈ Finset.Icc 3 sMax, (5 / (4 * (n : ℝ))) * ((3 : ℝ) / 4) ^ s) ≤ 5 / (n : ℝ) := by
    rw [← Finset.mul_sum]
    have hsub_ico : Finset.Icc 3 sMax ⊆ Finset.Ico 3 (sMax + 1) := fun x hx ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hx ⊢
      omega
    have hsum_ico : ∑ s ∈ Finset.Icc 3 sMax, ((3 : ℝ) / 4) ^ s ≤
        ∑ s ∈ Finset.Ico 3 (sMax + 1), ((3 : ℝ) / 4) ^ s :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun _ _ _ ↦ by positivity
    have hico : ∑ s ∈ Finset.Ico 3 (sMax + 1), ((3 : ℝ) / 4) ^ s ≤
        ((3 : ℝ) / 4) ^ 3 / (1 - (3 : ℝ) / 4) :=
      geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    have hle4 : ((3 : ℝ) / 4) ^ 3 / (1 - (3 : ℝ) / 4) ≤ 4 := by norm_num
    have hcoef : 0 ≤ 5 / (4 * (n : ℝ)) := by positivity
    calc
      (5 / (4 * (n : ℝ))) * ∑ s ∈ Finset.Icc 3 sMax, ((3 : ℝ) / 4) ^ s
          ≤ (5 / (4 * (n : ℝ))) * 4 :=
            mul_le_mul_of_nonneg_left (hsum_ico.trans (hico.trans hle4)) hcoef
      _ = 5 / (n : ℝ) := by
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · simp
          · field_simp
  exact hmeas_le.trans (hunion.trans (hsum_eval.symm ▸ hterm_sum.trans hgeom))

/-- Asymptotic almost-sure small-set expansion under standard Lean axioms: for `k ≥ 3` and
`m(n) ≤ α n` with `α < 1`, every left subset `S` of size `|S| ≤ n / 8000` expands by at least
`5 / 4` with probability tending to `1` as `n → ∞`. -/
theorem KLeftRegularConfig.tendsto_small_set_expansion_prob
    {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_lt : α < 1)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ if hkn : k ≤ n then
        (ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn).real
          {ω | ∀ S : Finset (Fin (m n)),
            (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) →
            (5 / 4 : ℝ) * (S.card : ℝ) ≤ ((S.biUnion fun u ↦ (ω u).val).card : ℝ)}
        else 0)
      Filter.atTop (nhds 1) := by
  classical
  have hm_le_n : ∀ᶠ n in Filter.atTop, m n ≤ n := by
    filter_upwards [hm] with n hn
    have hαn : (m n : ℝ) ≤ (n : ℝ) :=
      hn.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hα_lt.le)
    exact_mod_cast hαn
  have hfive_div : Filter.Tendsto (fun n : ℕ ↦ (5 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow : Filter.Tendsto (fun n : ℕ ↦ 1 - (5 : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hfive_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop k, hm_le_n] with n hkn hmn
    split_ifs with h_if
    · let good : Set (KLeftRegularConfig (m n) n k) :=
        {ω | ∀ S : Finset (Fin (m n)),
          (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) →
          (5 / 4 : ℝ) * (S.card : ℝ) ≤ ((S.biUnion fun u ↦ (ω u).val).card : ℝ)}
      have hmeas : MeasurableSet good := (Set.toFinite good).measurableSet
      have hcompl_eq : goodᶜ =
          {ω : KLeftRegularConfig (m n) n k | ∃ S : Finset (Fin (m n)),
            (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) ∧
            ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (5 / 4 : ℝ) * (S.card : ℝ)} := by
        ext ω
        simp [good]
      have hprob_good : (kLeftRegularMeasure (m n) n k h_if).real good =
          1 - (kLeftRegularMeasure (m n) n k h_if).real goodᶜ := by
        have hcomp := real_compl_prob (kLeftRegularMeasure (m n) n k h_if) hmeas
        linarith
      have hfail := small_set_fail_prob_le hk h_if hmn
      rw [← hcompl_eq] at hfail
      dsimp only [good] at hprob_good
      linarith
    · exact absurd hkn h_if
  · filter_upwards [Filter.eventually_ge_atTop k] with n hkn
    split_ifs with h_if
    · rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    · exact absurd hkn h_if

end SmallSetExpansion

/-! ### 4. Subcritical `(1 + η)`-expansion via conditional sprinkling -/

section SubcriticalExpansion

private lemma choose_div_choose_ge_of_large {n k t : ℕ} (h16k : 16000 * k ≤ n)
    (hT : (1 / 8000 : ℝ) * (n : ℝ) < (t : ℝ)) :
    ((1 : ℝ) / 16000) ^ k ≤ (t.choose k : ℝ) / (n.choose k : ℝ) := by
  have hk_le_n : k ≤ n := by omega
  have h16k_real : (16000 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h16k
  have ht_gt_2k : (2 : ℝ) * (k : ℝ) < (t : ℝ) := by linarith
  have htk : k ≤ t := by
    have : (k : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  have hdesc_t : t.descFactorial k = ∏ i ∈ Finset.range k, (t - i) :=
    Nat.descFactorial_eq_prod_range t k
  have hdesc_n : n.descFactorial k = ∏ i ∈ Finset.range k, (n - i) :=
    Nat.descFactorial_eq_prod_range n k
  have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hchoose_n_pos : (0 : ℝ) < (n.choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk_le_n)
  have hratio : (t.choose k : ℝ) / (n.choose k : ℝ) =
      ∏ i ∈ Finset.range k, ((t - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ) := by
    have hnum : (t.choose k : ℝ) * (k ! : ℝ) = ∏ i ∈ Finset.range k, ((t - i : ℕ) : ℝ) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose t k
      rw [hdesc_t] at h1
      have h2 : t.choose k * k ! = ∏ i ∈ Finset.range k, (t - i) := by linarith
      have h3 : ((t.choose k * k ! : ℕ) : ℝ) = ((∏ i ∈ Finset.range k, (t - i) : ℕ) : ℝ) :=
        congrArg Nat.cast h2
      simpa [Nat.cast_mul, Nat.cast_prod] using h3
    have hden : (n.choose k : ℝ) * (k ! : ℝ) = ∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose n k
      rw [hdesc_n] at h1
      have h2 : n.choose k * k ! = ∏ i ∈ Finset.range k, (n - i) := by linarith
      have h3 : ((n.choose k * k ! : ℕ) : ℝ) = ((∏ i ∈ Finset.range k, (n - i) : ℕ) : ℝ) :=
        congrArg Nat.cast h2
      simpa [Nat.cast_mul, Nat.cast_prod] using h3
    rw [Finset.prod_div_distrib, ← hnum, ← hden]
    field_simp [hfac_pos.ne', hchoose_n_pos.ne']
  rw [hratio]
  have hprod_const : ((1 : ℝ) / 16000) ^ k = ∏ _i ∈ Finset.range k, ((1 : ℝ) / 16000) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hprod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hin : i ≤ n := hi.le.trans hk_le_n
  have hit : i ≤ t := hi.le.trans htk
  have hn_pos : (0 : ℝ) < ((n - i : ℕ) : ℝ) := by
    have : 0 < n - i := Nat.sub_pos_of_lt (hi.trans_le hk_le_n)
    exact_mod_cast this
  have hnum_ge : (1 / 16000 : ℝ) * ((n - i : ℕ) : ℝ) ≤ ((t - i : ℕ) : ℝ) := by
    rw [Nat.cast_sub hin, Nat.cast_sub hit]
    have hi_real : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi.le
    have h1 : (1 / 16000 : ℝ) * ((n : ℝ) - (i : ℝ)) ≤ (1 / 16000 : ℝ) * (n : ℝ) := by
      have : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    have h2 : (1 / 16000 : ℝ) * (n : ℝ) ≤ (t : ℝ) - (k : ℝ) := by linarith
    have h3 : (t : ℝ) - (k : ℝ) ≤ (t : ℝ) - (i : ℝ) := by linarith
    exact h1.trans (h2.trans h3)
  exact (le_div_iff₀ hn_pos).mpr hnum_ge

private lemma sprinkling_chebyshev_lower_bound {n k d : ℕ} (hkn : k ≤ n)
    (h16k : 16000 * k ≤ n) (T : Finset (Fin n)) (hT : (1 / 8000 : ℝ) * (n : ℝ) < (T.card : ℝ))
    (threshold : ℝ) (hthresh : threshold < (d : ℝ) * ((1 : ℝ) / 16000) ^ k / 2)
    (hd : 8 ≤ (d : ℝ) * ((1 : ℝ) / 16000) ^ k) :
    (1 / 2 : ℝ) ≤ (kLeftRegularMeasure d n k hkn).real
      {ω_ex : KLeftRegularConfig d n k |
        threshold < ((Finset.univ.filter fun i : Fin d ↦ (ω_ex i).val ⊆ T).card : ℝ)} := by
  classical
  let μ₀ : Measure (KSubset n k) := (kSubsetUniformPMF n k hkn).toMeasure
  let μ_d : Measure (KLeftRegularConfig d n k) := kLeftRegularMeasure d n k hkn
  let X_coord : KSubset n k → ℝ := fun A ↦ if A.val ⊆ T then 1 else 0
  let X : KLeftRegularConfig d n k → ℝ := ∑ i : Fin d, fun ω_ex ↦ X_coord (ω_ex i)
  have hX_coord_meas : AEStronglyMeasurable X_coord μ₀ := AEStronglyMeasurable.of_discrete
  have hX_coord_memLp : MemLp X_coord 2 μ₀ :=
    MemLp.of_bound hX_coord_meas 1 (Filter.Eventually.of_forall fun A ↦ by
      dsimp only [X_coord]
      split_ifs <;> norm_num)
  have hX_comp_memLp : ∀ i : Fin d,
      MemLp (fun ω_ex : KLeftRegularConfig d n k ↦ X_coord (ω_ex i)) 2 μ_d := fun i ↦
    hX_coord_memLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin d ↦ μ₀) i)
  have hX_memLp : MemLp X 2 μ_d :=
    Finset.sum_induction (fun i (ω_ex : KLeftRegularConfig d n k) ↦ X_coord (ω_ex i))
      (fun f ↦ MemLp f 2 μ_d) (fun _ _ ha hb ↦ ha.add hb) MemLp.zero
      fun i _ ↦ hX_comp_memLp i
  set p : ℝ := (T.card.choose k : ℝ) / (n.choose k : ℝ)
  have hp₀_le_p : ((1 : ℝ) / 16000) ^ k ≤ p :=
    choose_div_choose_ge_of_large h16k hT
  have hp_nonneg : 0 ≤ p := by positivity
  have h_int_coord : μ₀[X_coord] = p := by
    let F : Set (KSubset n k) := {A : KSubset n k | A.val ⊆ T}
    have hX_eq : X_coord = F.indicator 1 := by
      ext A
      simp [X_coord, F, Set.indicator]
    have hmeasF : MeasurableSet F := (Set.toFinite F).measurableSet
    rw [hX_eq, integral_indicator_one hmeasF, kSubsetUniformPMF_real_subset]
  have h_int_X : μ_d[X] = (d : ℝ) * p := by
    simp_rw [X, Finset.sum_apply]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hX_comp_memLp i).integrable one_le_two]
    have hterm : ∀ i : Fin d, ∫ ω_ex, X_coord (ω_ex i) ∂μ_d = p := fun i ↦ by
      have mp : MeasurePreserving (fun f : KLeftRegularConfig d n k ↦ f i) μ_d μ₀ :=
        measurePreserving_eval (fun _ : Fin d ↦ μ₀) i
      have hfm : AEStronglyMeasurable X_coord
          (Measure.map (fun f : KLeftRegularConfig d n k ↦ f i) μ_d) := by
        rw [mp.map_eq]
        exact hX_coord_meas
      have him := integral_map (μ := μ_d) (measurable_pi_apply i).aemeasurable hfm
      rw [mp.map_eq] at him
      exact him.symm.trans h_int_coord
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_var_coord : variance X_coord μ₀ ≤ p := by
    have hle := variance_le_sub_mul_sub (μ := μ₀) (a := 0) (b := 1)
      (Filter.Eventually.of_forall fun A ↦ by
        dsimp only [X_coord]
        split_ifs <;> norm_num)
      hX_coord_meas.aemeasurable
    rw [h_int_coord, sub_zero] at hle
    have hmul : (1 - p) * p ≤ 1 * p :=
      mul_le_mul_of_nonneg_right (by linarith) hp_nonneg
    linarith
  have h_var_X : variance X μ_d ≤ (d : ℝ) * p := by
    have hv : variance X μ_d = ∑ _i : Fin d, variance X_coord μ₀ :=
      variance_sum_pi (μ := fun _ : Fin d ↦ μ₀) (fun _ ↦ hX_coord_memLp)
    rw [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left h_var_coord (Nat.cast_nonneg d)
  have h_dp_ge : 8 ≤ (d : ℝ) * p := by
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    exact hd.trans (mul_le_mul_of_nonneg_left hp₀_le_p hd_nonneg)
  have h_ex_pos : 0 < μ_d[X] := by linarith
  have h_c_pos : 0 < μ_d[X] / 2 := by linarith
  have h_thresh_le : threshold ≤ μ_d[X] / 2 := by
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have h1 : (d : ℝ) * ((1 : ℝ) / 16000) ^ k / 2 ≤ (d : ℝ) * p / 2 := by
      have := mul_le_mul_of_nonneg_left hp₀_le_p hd_nonneg
      linarith
    linarith [h_int_X]
  have hX_eval : ∀ ω_ex : KLeftRegularConfig d n k,
      X ω_ex = ((Finset.univ.filter fun i : Fin d ↦ (ω_ex i).val ⊆ T).card : ℝ) := by
    intro ω_ex
    simp only [X, Finset.sum_apply, X_coord, Finset.sum_boole]
  let failSet : Set (KLeftRegularConfig d n k) :=
    {ω_ex | ((Finset.univ.filter fun i : Fin d ↦ (ω_ex i).val ⊆ T).card : ℝ) ≤ threshold}
  let devSet : Set (KLeftRegularConfig d n k) := {ω_ex | μ_d[X] / 2 ≤ |X ω_ex - μ_d[X]|}
  have hsub : failSet ⊆ devSet := by
    intro ω_ex hω
    change ((Finset.univ.filter fun i : Fin d ↦ (ω_ex i).val ⊆ T).card : ℝ) ≤ threshold at hω
    change μ_d[X] / 2 ≤ |X ω_ex - μ_d[X]|
    rw [← hX_eval ω_ex] at hω
    have hle : X ω_ex ≤ μ_d[X] / 2 := hω.trans h_thresh_le
    have hneg : μ_d[X] / 2 ≤ -(X ω_ex - μ_d[X]) := by linarith
    exact hneg.trans (neg_le_abs _)
  have hcheb : μ_d devSet ≤ ENNReal.ofReal (variance X μ_d / (μ_d[X] / 2) ^ 2) :=
    meas_ge_le_variance_div_sq hX_memLp h_c_pos
  have hcheb_real : μ_d.real devSet ≤ variance X μ_d / (μ_d[X] / 2) ^ 2 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg X μ_d) (sq_nonneg _)))
  have hratio_le : variance X μ_d / (μ_d[X] / 2) ^ 2 ≤ 1 / 2 := by
    have h1 : variance X μ_d / (μ_d[X] / 2) ^ 2 ≤ μ_d[X] / (μ_d[X] / 2) ^ 2 :=
      div_le_div_of_nonneg_right (h_var_X.trans_eq h_int_X.symm) (sq_nonneg _)
    have h2 : μ_d[X] / (μ_d[X] / 2) ^ 2 = 4 / μ_d[X] := by
      field_simp [h_ex_pos.ne']
      ring
    have h3 : 4 / μ_d[X] ≤ 1 / 2 := by
      rw [h_int_X, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact h1.trans (h2.le.trans h3)
  have hfail_le : μ_d.real failSet ≤ 1 / 2 :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (hcheb_real.trans hratio_le)
  have hmeas_fail : MeasurableSet failSet := (Set.toFinite failSet).measurableSet
  have hcomp_eq : failSetᶜ =
      {ω_ex : KLeftRegularConfig d n k |
        threshold < ((Finset.univ.filter fun i : Fin d ↦ (ω_ex i).val ⊆ T).card : ℝ)} := by
    ext ω_ex
    simp [failSet, not_le]
  have hcompl := real_compl_prob μ_d hmeas_fail
  rw [hcomp_eq] at hcompl
  dsimp only [μ_d] at hcompl hfail_le
  linarith

private noncomputable def mergeMeasurableEquiv (m d m' n k : ℕ) (hmd : m + d = m') :
    KLeftRegularConfig m' n k ≃ᵐ KLeftRegularConfig m n k × KLeftRegularConfig d n k :=
  let e : Fin m ⊕ Fin d ≃ Fin m' := finSumFinEquiv.trans (finCongr hmd)
  (MeasurableEquiv.piCongrLeft (fun _ : Fin m' ↦ KSubset n k) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin d ↦ KSubset n k))

private lemma measurePreserving_mergeSymm (m d m' n k : ℕ) (hkn : k ≤ n) (hmd : m + d = m') :
    MeasurePreserving (mergeMeasurableEquiv m d m' n k hmd).symm
      ((kLeftRegularMeasure m n k hkn).prod (kLeftRegularMeasure d n k hkn))
      (kLeftRegularMeasure m' n k hkn) := by
  let e : Fin m ⊕ Fin d ≃ Fin m' := finSumFinEquiv.trans (finCongr hmd)
  let μ₀ : Measure (KSubset n k) := (kSubsetUniformPMF n k hkn).toMeasure
  have mp1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m' ↦ KSubset n k) e)
      (Measure.pi fun _ : Fin m ⊕ Fin d ↦ μ₀) (Measure.pi fun _ : Fin m' ↦ μ₀) :=
    measurePreserving_piCongrLeft (fun _ : Fin m' ↦ μ₀) e
  have mp2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin d ↦ KSubset n k))
      (Measure.pi fun _ : Fin m ⊕ Fin d ↦ μ₀)
      ((Measure.pi fun _ : Fin m ↦ μ₀).prod (Measure.pi fun _ : Fin d ↦ μ₀)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin d ↦ μ₀)
  exact (mp2.comp mp1.symm).symm

private lemma mergeSymm_apply_inl {m d m' n k : ℕ} (hmd : m + d = m')
    (ω : KLeftRegularConfig m n k) (ω_ex : KLeftRegularConfig d n k) (u : Fin m) :
    (mergeMeasurableEquiv m d m' n k hmd).symm (ω, ω_ex)
      ((finSumFinEquiv.trans (finCongr hmd)) (.inl u)) = ω u := by
  let Φ := mergeMeasurableEquiv m d m' n k hmd
  have h := congrArg (fun p ↦ p.1 u) (Φ.apply_symm_apply (ω, ω_ex))
  exact h

private lemma mergeSymm_apply_inr {m d m' n k : ℕ} (hmd : m + d = m')
    (ω : KLeftRegularConfig m n k) (ω_ex : KLeftRegularConfig d n k) (i : Fin d) :
    (mergeMeasurableEquiv m d m' n k hmd).symm (ω, ω_ex)
      ((finSumFinEquiv.trans (finCongr hmd)) (.inr i)) = ω_ex i := by
  let Φ := mergeMeasurableEquiv m d m' n k hmd
  have h := congrArg (fun p ↦ p.2 i) (Φ.apply_symm_apply (ω, ω_ex))
  exact h

private lemma noLPM_prob_le_sprinkled {m d m' n k : ℕ} (hkn : k ≤ n) (hmd : m + d = m') :
    (kLeftRegularMeasure m n k hkn).real
        {ω : KLeftRegularConfig m n k | ¬ ω.toGraph.HasLeftPerfectMatching} ≤
      (kLeftRegularMeasure m' n k hkn).real
        {ω' : KLeftRegularConfig m' n k | ¬ ω'.toGraph.HasLeftPerfectMatching} := by
  classical
  let μ_m := kLeftRegularMeasure m n k hkn
  let μ_d := kLeftRegularMeasure d n k hkn
  let μ_m' := kLeftRegularMeasure m' n k hkn
  let e : Fin m ⊕ Fin d ≃ Fin m' := finSumFinEquiv.trans (finCongr hmd)
  let merge := (mergeMeasurableEquiv m d m' n k hmd).symm
  let noLPM : Set (KLeftRegularConfig m n k) :=
    {ω | ¬ ω.toGraph.HasLeftPerfectMatching}
  let noLPM' : Set (KLeftRegularConfig m' n k) :=
    {ω' | ¬ ω'.toGraph.HasLeftPerfectMatching}
  have hsub : noLPM ×ˢ (Set.univ : Set (KLeftRegularConfig d n k)) ⊆ merge ⁻¹' noLPM' := by
    rintro ⟨ω, ω_ex⟩ ⟨hω, -⟩
    change ¬ ω.toGraph.HasLeftPerfectMatching at hω
    change ¬ (merge (ω, ω_ex)).toGraph.HasLeftPerfectMatching
    rw [KLeftRegularConfig.toGraph_hasLeftPerfectMatching_iff_hall] at hω ⊢
    push Not at hω ⊢
    obtain ⟨S, hS⟩ := hω
    let emb : Fin m ↪ Fin m' := ⟨fun u ↦ e (.inl u), e.injective.comp Sum.inl_injective⟩
    refine ⟨S.map emb, ?_⟩
    have hbi : ((S.map emb).biUnion fun u' ↦ (merge (ω, ω_ex) u').val) =
        S.biUnion fun u ↦ (ω u).val := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_map, exists_exists_and_eq_and]
      refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
      change v ∈ (merge (ω, ω_ex) (e (.inl u))).val ↔ v ∈ (ω u).val
      rw [mergeSymm_apply_inl hmd ω ω_ex u]
    rw [hbi, Finset.card_map]
    exact hS
  have mp := measurePreserving_mergeSymm m d m' n k hkn hmd
  have hmeas' : MeasurableSet noLPM' := (Set.toFinite noLPM').measurableSet
  have h1 : μ_m noLPM = (μ_m.prod μ_d) (noLPM ×ˢ Set.univ) := by
    rw [Measure.prod_prod, measure_univ, mul_one]
  have h2 : (μ_m.prod μ_d) (noLPM ×ˢ Set.univ) ≤ (μ_m.prod μ_d) (merge ⁻¹' noLPM') :=
    measure_mono hsub
  have h3 : (μ_m.prod μ_d) (merge ⁻¹' noLPM') = μ_m' noLPM' :=
    mp.measure_preimage hmeas'.nullMeasurableSet
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top μ_m' noLPM') (h1.trans_le (h2.trans_eq h3))

private lemma caseB_prob_le_two_mul_sprinkled {m d m' n k : ℕ} (hkn : k ≤ n)
    (h16k : 16000 * k ≤ n) (hmn : m ≤ n) (hmd : m + d = m')
    {η : ℝ} (hη_nonneg : 0 ≤ η)
    (hd : 8 ≤ (d : ℝ) * ((1 : ℝ) / 16000) ^ k)
    (hη_bound : η * (n : ℝ) < (d : ℝ) * ((1 : ℝ) / 16000) ^ k / 2) :
    (kLeftRegularMeasure m n k hkn).real
        {ω : KLeftRegularConfig m n k |
          ω.toGraph.HasLeftPerfectMatching ∧
          ∃ S : Finset (Fin m), (1 / 8000 : ℝ) * (n : ℝ) < (S.card : ℝ) ∧
            ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (1 + η) * (S.card : ℝ)} ≤
      2 * (kLeftRegularMeasure m' n k hkn).real
        {ω' : KLeftRegularConfig m' n k | ¬ ω'.toGraph.HasLeftPerfectMatching} := by
  classical
  let μ_m := kLeftRegularMeasure m n k hkn
  let μ_d := kLeftRegularMeasure d n k hkn
  let μ_m' := kLeftRegularMeasure m' n k hkn
  let e : Fin m ⊕ Fin d ≃ Fin m' := finSumFinEquiv.trans (finCongr hmd)
  let merge := (mergeMeasurableEquiv m d m' n k hmd).symm
  let caseB : Set (KLeftRegularConfig m n k) :=
    {ω | ω.toGraph.HasLeftPerfectMatching ∧
      ∃ S : Finset (Fin m), (1 / 8000 : ℝ) * (n : ℝ) < (S.card : ℝ) ∧
        ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (1 + η) * (S.card : ℝ)}
  let noLPM' : Set (KLeftRegularConfig m' n k) :=
    {ω' | ¬ ω'.toGraph.HasLeftPerfectMatching}
  let witnessS : KLeftRegularConfig m n k → Finset (Fin m) := fun ω ↦
    if h : ∃ S : Finset (Fin m), (1 / 8000 : ℝ) * (n : ℝ) < (S.card : ℝ) ∧
        ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (1 + η) * (S.card : ℝ) then
      h.choose
    else ∅
  let witnessT : KLeftRegularConfig m n k → Finset (Fin n) := fun ω ↦
    (witnessS ω).biUnion fun u ↦ (ω u).val
  have h_witness : ∀ ω ∈ caseB,
      (1 / 8000 : ℝ) * (n : ℝ) < ((witnessS ω).card : ℝ) ∧
      ((witnessS ω).card : ℝ) ≤ ((witnessT ω).card : ℝ) ∧
      ((witnessT ω).card : ℝ) - ((witnessS ω).card : ℝ) < η * ((witnessS ω).card : ℝ) := by
    intro ω ⟨hlpm, hex⟩
    have hSdef : witnessS ω = hex.choose := by
      dsimp only [witnessS]
      split_ifs
      rfl
    have hspec := hex.choose_spec
    rw [← hSdef] at hspec
    have hhall : (witnessS ω).card ≤ (witnessT ω).card := by
      rw [KLeftRegularConfig.toGraph_hasLeftPerfectMatching_iff_hall] at hlpm
      exact hlpm (witnessS ω)
    have hhall_real : ((witnessS ω).card : ℝ) ≤ ((witnessT ω).card : ℝ) := by
      exact_mod_cast hhall
    exact ⟨hspec.1, hhall_real, by linarith [hspec.2]⟩
  let goodPair : Set (KLeftRegularConfig m n k × KLeftRegularConfig d n k) :=
    {p | p.1 ∈ caseB ∧
      ((witnessT p.1).card : ℝ) - ((witnessS p.1).card : ℝ) <
        ((Finset.univ.filter fun i : Fin d ↦ (p.2 i).val ⊆ witnessT p.1).card : ℝ)}
  have hsub : goodPair ⊆ merge ⁻¹' noLPM' := by
    rintro ⟨ω, ω_ex⟩ ⟨hω, hX⟩
    change ¬ (merge (ω, ω_ex)).toGraph.HasLeftPerfectMatching
    rw [KLeftRegularConfig.toGraph_hasLeftPerfectMatching_iff_hall]
    push Not
    obtain ⟨_, hS_le_T, _⟩ := h_witness ω hω
    let I_ex : Finset (Fin d) := Finset.univ.filter fun i ↦ (ω_ex i).val ⊆ witnessT ω
    let embL : Fin m ↪ Fin m' := ⟨fun u ↦ e (.inl u), e.injective.comp Sum.inl_injective⟩
    let embR : Fin d ↪ Fin m' := ⟨fun i ↦ e (.inr i), e.injective.comp Sum.inr_injective⟩
    let S' : Finset (Fin m') := (witnessS ω).map embL ∪ I_ex.map embR
    have hdisj : Disjoint ((witnessS ω).map embL) (I_ex.map embR) := by
      rw [Finset.disjoint_left]
      intro u' huL huR
      rcases Finset.mem_map.mp huL with ⟨u, -, rfl⟩
      rcases Finset.mem_map.mp huR with ⟨i, -, heq⟩
      have heq' : Sum.inr i = Sum.inl u := e.injective heq
      cases heq'
    have hcard_S' : S'.card = (witnessS ω).card + I_ex.card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    have hbi_sub : (S'.biUnion fun u' ↦ (merge (ω, ω_ex) u').val) ⊆ witnessT ω := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨u', hu', hvu'⟩
      rcases Finset.mem_union.mp hu' with huL | huR
      · rcases Finset.mem_map.mp huL with ⟨u, hu, rfl⟩
        have hmem : v ∈ (ω u).val := by
          change v ∈ (merge (ω, ω_ex) (e (.inl u))).val at hvu'
          rwa [mergeSymm_apply_inl hmd ω ω_ex u] at hvu'
        exact Finset.mem_biUnion.mpr ⟨u, hu, hmem⟩
      · rcases Finset.mem_map.mp huR with ⟨i, hi, rfl⟩
        have hmem : v ∈ (ω_ex i).val := by
          change v ∈ (merge (ω, ω_ex) (e (.inr i))).val at hvu'
          rwa [mergeSymm_apply_inr hmd ω ω_ex i] at hvu'
        exact (Finset.mem_filter.mp hi).2 hmem
    have hbi_card : (S'.biUnion fun u' ↦ (merge (ω, ω_ex) u').val).card ≤ (witnessT ω).card :=
      Finset.card_le_card hbi_sub
    have hT_lt_S' : (witnessT ω).card < S'.card := by
      have hreal_lt : ((witnessT ω).card : ℝ) < ((witnessS ω).card : ℝ) + (I_ex.card : ℝ) := by
        linarith
      have hnat_lt : (witnessT ω).card < (witnessS ω).card + I_ex.card := by
        exact_mod_cast hreal_lt
      exact hnat_lt.trans_eq hcard_S'.symm
    exact ⟨S', hbi_card.trans_lt hT_lt_S'⟩
  have hslice : ∀ ω ∈ caseB, (1 / 2 : ℝ≥0∞) ≤ μ_d (Prod.mk ω ⁻¹' goodPair) := by
    intro ω hω
    obtain ⟨hS_gt, _, hT_sub_S⟩ := h_witness ω hω
    have hT_gt : (1 / 8000 : ℝ) * (n : ℝ) < ((witnessT ω).card : ℝ) := by
      have := (h_witness ω hω).2.1
      linarith
    have hS_le_n : ((witnessS ω).card : ℝ) ≤ (n : ℝ) := by
      have : (witnessS ω).card ≤ m := by simpa using Finset.card_le_univ (witnessS ω)
      exact_mod_cast this.trans hmn
    have hthresh : ((witnessT ω).card : ℝ) - ((witnessS ω).card : ℝ) <
        (d : ℝ) * ((1 : ℝ) / 16000) ^ k / 2 := by
      have h1 : η * ((witnessS ω).card : ℝ) ≤ η * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hS_le_n hη_nonneg
      linarith
    have hreal := sprinkling_chebyshev_lower_bound hkn h16k (witnessT ω) hT_gt
      (((witnessT ω).card : ℝ) - ((witnessS ω).card : ℝ)) hthresh hd
    have hpre : Prod.mk ω ⁻¹' goodPair =
        {ω_ex : KLeftRegularConfig d n k |
          ((witnessT ω).card : ℝ) - ((witnessS ω).card : ℝ) <
            ((Finset.univ.filter fun i : Fin d ↦ (ω_ex i).val ⊆ witnessT ω).card : ℝ)} := by
      ext ω_ex
      simp [goodPair, hω]
    rw [hpre]
    have h_ofReal : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rw [h_ofReal]
    rw [measureReal_def] at hreal
    exact ENNReal.ofReal_le_of_le_toReal hreal
  have hmeas_gp : MeasurableSet goodPair := (Set.toFinite goodPair).measurableSet
  have hprod_eval : (μ_m.prod μ_d) goodPair = ∫⁻ ω, μ_d (Prod.mk ω ⁻¹' goodPair) ∂μ_m :=
    Measure.prod_apply hmeas_gp
  have h_lower_prod : (1 / 2 : ℝ≥0∞) * μ_m caseB ≤ (μ_m.prod μ_d) goodPair := by
    have hmeas_caseB : MeasurableSet caseB := (Set.toFinite caseB).measurableSet
    have hind : ∀ ω, Set.indicator caseB (fun _ ↦ (1 / 2 : ℝ≥0∞)) ω ≤
        μ_d (Prod.mk ω ⁻¹' goodPair) := by
      intro ω
      by_cases hω : ω ∈ caseB
      · rw [Set.indicator_of_mem hω]
        exact hslice ω hω
      · rw [Set.indicator_of_notMem hω]
        exact bot_le
    have hlint : (1 / 2 : ℝ≥0∞) * μ_m caseB =
        ∫⁻ ω, Set.indicator caseB (fun _ ↦ (1 / 2 : ℝ≥0∞)) ω ∂μ_m := by
      rw [lintegral_indicator hmeas_caseB, setLIntegral_const]
    exact hlint.le.trans (hprod_eval ▸ lintegral_mono hind)
  have mp := measurePreserving_mergeSymm m d m' n k hkn hmd
  have hmeas' : MeasurableSet noLPM' := (Set.toFinite noLPM').measurableSet
  have h_upper_prod : (μ_m.prod μ_d) goodPair ≤ μ_m' noLPM' :=
    (measure_mono hsub).trans_eq (mp.measure_preimage hmeas'.nullMeasurableSet)
  have h_enn : (1 / 2 : ℝ≥0∞) * μ_m caseB ≤ μ_m' noLPM' := h_lower_prod.trans h_upper_prod
  have h_real : ((1 / 2 : ℝ≥0∞) * μ_m caseB).toReal ≤ (μ_m' noLPM').toReal :=
    ENNReal.toReal_mono (measure_ne_top μ_m' noLPM') h_enn
  rw [ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
    ← measureReal_def, ← measureReal_def] at h_real
  dsimp only [μ_m, μ_m', caseB, noLPM'] at h_real
  linarith

/-- For `k ≥ 3` and any subcritical density `0 ≤ α < c^*_k`, if `m(n) ≤ α n` eventually, then
there exists `η > 0` such that the random $k$-left-regular graph `ω.toGraph` satisfies
`HasBipartiteExpansion (1 + η)` with probability tending to `1` as `n → ∞`. -/
theorem KLeftRegularConfig.exists_expansion_prob_tendsto
    {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_lt : α < cuckooThreshold k)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ)) :
    ∃ η : ℝ, 0 < η ∧
      Filter.Tendsto
        (fun n : ℕ ↦ if hkn : k ≤ n then
          (ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn).real
            {ω | ω.toGraph.HasBipartiteExpansion (1 + η)}
          else 0)
        Filter.atTop (nhds 1) := by
  classical
  set α' : ℝ := (α + cuckooThreshold k) / 2
  have hα_lt_α' : α < α' := by dsimp only [α']; linarith
  have hα'_lt : α' < cuckooThreshold k := by dsimp only [α']; linarith
  have hα'_pos : 0 < α' := hα_nonneg.trans_lt hα_lt_α'
  have hα_lt_one : α < 1 := hα_lt.trans (cuckooThreshold_lt_one hk)
  set γ : ℝ := (α' - α) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  set p₀ : ℝ := ((1 : ℝ) / 16000) ^ k
  have hp₀_pos : 0 < p₀ := by positivity
  set η : ℝ := min (1 / 4 : ℝ) (γ * p₀ / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_le_gp : η ≤ γ * p₀ / 2 := min_le_right _ _
  let m' : ℕ → ℕ := fun n ↦ Nat.floor (α' * (n : ℝ))
  let d : ℕ → ℕ := fun n ↦ m' n - m n
  have hm' : ∀ᶠ n in Filter.atTop, (m' n : ℝ) ≤ α' * (n : ℝ) :=
    Filter.Eventually.of_forall fun n ↦
      Nat.floor_le (mul_nonneg hα'_pos.le (Nat.cast_nonneg n))
  have hm_le_n : ∀ᶠ n in Filter.atTop, m n ≤ n := by
    filter_upwards [hm] with n hn
    have : (m n : ℝ) ≤ (n : ℝ) :=
      hn.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hα_lt_one.le)
    exact_mod_cast this
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (show 0 < γ from hγ_pos)
  have h_gap : ∀ᶠ n in Filter.atTop, m n + d n = m' n ∧ γ * (n : ℝ) < (d n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (N₀ + 1), hm] with n hn_ge hm_n
    have h1_le_γn : 1 ≤ γ * (n : ℝ) := by
      have hn_real : (N₀ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_ge
      have := mul_le_mul_of_nonneg_left hn_real hγ_pos.le
      have hdiv : 1 ≤ γ * ((N₀ : ℝ) + 1) := by
        rw [← div_le_iff₀ (show (0 : ℝ) < (N₀ : ℝ) + 1 by positivity)]
        exact hN₀.le
      exact hdiv.trans this
    have hm'_gt : α' * (n : ℝ) - 1 < (m' n : ℝ) := by
      have := Nat.lt_floor_add_one (α' * (n : ℝ))
      dsimp only [m']
      linarith
    have hdiff : (m n : ℝ) + γ * (n : ℝ) < (m' n : ℝ) := by
      have : α' - γ = α + γ := by dsimp only [γ]; ring
      nlinarith
    have hmn_le : m n ≤ m' n := by
      have : (m n : ℝ) ≤ (m' n : ℝ) := by linarith [mul_nonneg hγ_pos.le (Nat.cast_nonneg n)]
      exact_mod_cast this
    refine ⟨Nat.add_sub_of_le hmn_le, ?_⟩
    have hd_real : (d n : ℝ) = (m' n : ℝ) - (m n : ℝ) := by
      dsimp only [d]
      rw [Nat.cast_sub hmn_le]
    linarith
  have h_small := KLeftRegularConfig.tendsto_small_set_expansion_prob hk hα_lt_one hm
  obtain ⟨C, _, h_lsa⟩ := KLeftRegularConfig.tendsto_lsa_linear_prob hk hα'_pos.le hα'_lt hm'
    (B := fun n ↦ n) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    ⟨1, Filter.Eventually.of_forall fun n ↦ by omega⟩
  let p_small : ℕ → ℝ := fun n ↦ if hkn : k ≤ n then
    (kLeftRegularMeasure (m n) n k hkn).real
      {ω | ∃ S : Finset (Fin (m n)),
        (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) ∧
        ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (5 / 4 : ℝ) * (S.card : ℝ)}
    else 0
  let p_lpm' : ℕ → ℝ := fun n ↦ if hkn : k ≤ n then
    (kLeftRegularMeasure (m' n) n k hkn).real
      {ω' | ¬ ω'.toGraph.HasLeftPerfectMatching}
    else 0
  have hp_small_tendsto : Filter.Tendsto p_small Filter.atTop (nhds 0) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h_small
    have h1' : Filter.Tendsto (fun n ↦ 1 - (if hkn : k ≤ n then
        (kLeftRegularMeasure (m n) n k hkn).real
          {ω | ∀ S : Finset (Fin (m n)),
            (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) →
            (5 / 4 : ℝ) * (S.card : ℝ) ≤ ((S.biUnion fun u ↦ (ω u).val).card : ℝ)}
        else 0)) Filter.atTop (nhds 0) := by simpa using h1
    refine h1'.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k] with n hkn
    simp only [p_small, hkn, dite_true]
    let good : Set (KLeftRegularConfig (m n) n k) :=
      {ω | ∀ S : Finset (Fin (m n)),
        (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) →
        (5 / 4 : ℝ) * (S.card : ℝ) ≤ ((S.biUnion fun u ↦ (ω u).val).card : ℝ)}
    have hmeas : MeasurableSet good := (Set.toFinite good).measurableSet
    have hcompl := real_compl_prob (kLeftRegularMeasure (m n) n k hkn) hmeas
    have hceq : goodᶜ = {ω : KLeftRegularConfig (m n) n k | ∃ S : Finset (Fin (m n)),
        (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) ∧
        ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (5 / 4 : ℝ) * (S.card : ℝ)} := by
      ext ω
      simp [good]
    rw [hceq] at hcompl
    dsimp only [good] at hcompl
    linarith
  have hp_lpm'_tendsto : Filter.Tendsto p_lpm' Filter.atTop (nhds 0) := by
    have h_lpm'_ge : Filter.Tendsto (fun n : ℕ ↦ if hkn : k ≤ n then
        (kLeftRegularMeasure (m' n) n k hkn).real
          {ω' | ω'.toGraph.HasLeftPerfectMatching}
        else 0) Filter.atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lsa tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop k] with n hkn
        split_ifs with h_if
        · exact measureReal_mono (fun ω' h ↦ h.1) (measure_ne_top _ _)
        · exact absurd hkn h_if
      · filter_upwards [Filter.eventually_ge_atTop k] with n hkn
        split_ifs with h_if
        · rw [measureReal_def]
          exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
        · exact absurd hkn h_if
    have h1' : Filter.Tendsto (fun n ↦ 1 - (if hkn : k ≤ n then
        (kLeftRegularMeasure (m' n) n k hkn).real
          {ω' | ω'.toGraph.HasLeftPerfectMatching}
        else 0)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_lpm'_ge
    refine h1'.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k] with n hkn
    simp only [p_lpm', hkn, dite_true]
    let lpmSet : Set (KLeftRegularConfig (m' n) n k) :=
      {ω' | ω'.toGraph.HasLeftPerfectMatching}
    have hmeas : MeasurableSet lpmSet := (Set.toFinite lpmSet).measurableSet
    have hcompl := real_compl_prob (kLeftRegularMeasure (m' n) n k hkn) hmeas
    have hceq : lpmSetᶜ = {ω' : KLeftRegularConfig (m' n) n k |
        ¬ ω'.toGraph.HasLeftPerfectMatching} := by
      ext ω'
      simp [lpmSet]
    rw [hceq] at hcompl
    dsimp only [lpmSet] at hcompl
    linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (show 0 < γ * p₀ / 8 by positivity)
  let p_fail : ℕ → ℝ := fun n ↦ if hkn : k ≤ n then
    (kLeftRegularMeasure (m n) n k hkn).real
      {ω | ¬ ω.toGraph.HasBipartiteExpansion (1 + η)}
    else 0
  have hp_fail_le : ∀ᶠ n in Filter.atTop, p_fail n ≤ p_small n + 3 * p_lpm' n := by
    filter_upwards [Filter.eventually_ge_atTop (max k (max (16000 * k) (N₁ + 1))),
      hm_le_n, h_gap] with n hn hmn ⟨hmd, hdn⟩
    have hkn : k ≤ n := le_trans (le_max_left _ _) hn
    have h16k : 16000 * k ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnN₁ : N₁ + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have h8_le : 8 ≤ (d n : ℝ) * p₀ := by
      have hn_real : (N₁ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnN₁
      have h1 : 1 / (γ * p₀ / 8) < (N₁ : ℝ) + 1 :=
        (one_div_lt (by positivity) (by positivity)).mp hN₁
      have h2 : 8 ≤ γ * p₀ * (n : ℝ) := by
        have : 1 < (γ * p₀ / 8) * (n : ℝ) := by
          have := mul_lt_mul_of_pos_left (h1.trans_le hn_real) (show 0 < γ * p₀ / 8 by positivity)
          rwa [mul_one_div_cancel (by positivity)] at this
        linarith
      have h3 : γ * p₀ * (n : ℝ) ≤ (d n : ℝ) * p₀ := by
        calc
          γ * p₀ * (n : ℝ) = (γ * (n : ℝ)) * p₀ := by ring
          _ ≤ (d n : ℝ) * p₀ := mul_le_mul_of_nonneg_right hdn.le hp₀_pos.le
      exact h2.trans h3
    have hη_bound : η * (n : ℝ) < (d n : ℝ) * p₀ / 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := by omega
        exact_mod_cast this
      have h1 : η * (n : ℝ) ≤ (γ * p₀ / 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hη_le_gp hn_pos.le
      have h2 : (γ * p₀ / 2) * (n : ℝ) < (d n : ℝ) * p₀ / 2 := by
        have := mul_lt_mul_of_pos_right hdn hp₀_pos
        linarith
      exact h1.trans_lt h2
    simp only [p_fail, p_small, p_lpm', hkn, dite_true]
    let failSet : Set (KLeftRegularConfig (m n) n k) :=
      {ω | ¬ ω.toGraph.HasBipartiteExpansion (1 + η)}
    let smallFail : Set (KLeftRegularConfig (m n) n k) :=
      {ω | ∃ S : Finset (Fin (m n)),
        (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) ∧
        ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (5 / 4 : ℝ) * (S.card : ℝ)}
    let noLPM : Set (KLeftRegularConfig (m n) n k) :=
      {ω | ¬ ω.toGraph.HasLeftPerfectMatching}
    let caseB : Set (KLeftRegularConfig (m n) n k) :=
      {ω | ω.toGraph.HasLeftPerfectMatching ∧
        ∃ S : Finset (Fin (m n)), (1 / 8000 : ℝ) * (n : ℝ) < (S.card : ℝ) ∧
          ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (1 + η) * (S.card : ℝ)}
    have hcov : failSet ⊆ smallFail ∪ (noLPM ∪ caseB) := by
      intro ω hω
      change ¬ ω.toGraph.HasBipartiteExpansion (1 + η) at hω
      rw [KLeftRegularConfig.toGraph_hasBipartiteExpansion_iff] at hω
      push Not at hω
      obtain ⟨S, hS⟩ := hω
      by_cases hS_small : (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ)
      · refine Or.inl ⟨S, hS_small, ?_⟩
        have hmul : (1 + η) * (S.card : ℝ) ≤ (5 / 4 : ℝ) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        exact hS.trans_le hmul
      · push Not at hS_small
        by_cases hlpm : ω.toGraph.HasLeftPerfectMatching
        · exact Or.inr (Or.inr ⟨hlpm, S, hS_small, hS⟩)
        · exact Or.inr (Or.inl hlpm)
    have hμ_cov : (kLeftRegularMeasure (m n) n k hkn).real failSet ≤
        (kLeftRegularMeasure (m n) n k hkn).real smallFail +
        (kLeftRegularMeasure (m n) n k hkn).real noLPM +
        (kLeftRegularMeasure (m n) n k hkn).real caseB := by
      have h1 := measureReal_mono (μ := kLeftRegularMeasure (m n) n k hkn) hcov
        (measure_ne_top _ _)
      have h2 := measureReal_union_le (μ := kLeftRegularMeasure (m n) n k hkn)
        smallFail (noLPM ∪ caseB)
      have h3 := measureReal_union_le (μ := kLeftRegularMeasure (m n) n k hkn) noLPM caseB
      linarith
    have h_noLPM := noLPM_prob_le_sprinkled (m := m n) (d := d n) (m' := m' n) (n := n) (k := k)
      hkn hmd
    have h_caseB := caseB_prob_le_two_mul_sprinkled (m := m n) (d := d n) (m' := m' n)
      (n := n) (k := k) hkn h16k hmn hmd hη_pos.le h8_le hη_bound
    dsimp only [failSet, smallFail, noLPM, caseB] at hμ_cov
    linarith
  have hp_fail_tendsto : Filter.Tendsto p_fail Filter.atTop (nhds 0) := by
    have hsum : Filter.Tendsto (fun n ↦ p_small n + 3 * p_lpm' n) Filter.atTop (nhds 0) := by
      simpa using hp_small_tendsto.add ((tendsto_const_nhds (x := (3 : ℝ))).mul hp_lpm'_tendsto)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ hp_fail_le
    filter_upwards with n
    dsimp only [p_fail]
    split_ifs
    · exact measureReal_nonneg
    · exact le_rfl
  refine ⟨η, hη_pos, ?_⟩
  have h_one_sub : Filter.Tendsto (fun n ↦ 1 - p_fail n) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_fail_tendsto
  refine h_one_sub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k] with n hkn
  simp only [p_fail, hkn, dite_true]
  let expSet : Set (KLeftRegularConfig (m n) n k) :=
    {ω | ω.toGraph.HasBipartiteExpansion (1 + η)}
  have hmeas : MeasurableSet expSet := (Set.toFinite expSet).measurableSet
  have hcompl := real_compl_prob (kLeftRegularMeasure (m n) n k hkn) hmeas
  have hceq : expSetᶜ = {ω : KLeftRegularConfig (m n) n k |
      ¬ ω.toGraph.HasBipartiteExpansion (1 + η)} := by
    ext ω
    simp [expSet]
  rw [hceq] at hcompl
  dsimp only [expSet] at hcompl
  linarith

end SubcriticalExpansion

end SimpleGraph
