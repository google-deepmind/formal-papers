module

public import PaperLib.Combinatorics.RandomBipartite.Basic
public import PaperLib.Combinatorics.RandomBipartite.Threshold
public import PaperLib.Combinatorics.RandomBipartite.SmallSetSprinkling
public import PaperLib.Combinatorics.RandomBipartite.TwoCoreStructure
public import PaperLib.Combinatorics.RandomBipartite.TwoCoreCounting
public import PaperLib.Combinatorics.RandomBipartite.TwoCorePeeling
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Subcritical Orientability and Quantitative Expansion of Random $k$-Left-Regular Graphs

Combines small-set expansion (`SmallSetSprinkling`), 2-core structural reduction and exact
conditional uniformity (`TwoCoreStructure`), first-moment exponential Hall-violator bounds
(`TwoCoreCounting`), and peeling trajectory concentration (`TwoCorePeeling`) to prove, under
standard Lean axioms:

1. `SimpleGraph.KLeftRegularConfig.exists_subcritical_noLPM_prob_le`: for `k ≥ 3` and
   `0 ≤ α < c^*_k`, there exists `α₁ ∈ (α, c^*_k)` such that the probability that a random
   $k$-left-regular bipartite graph on `⌊α₁ n⌋` left vertices and `n` right vertices fails to
   admit a left-perfect matching is `O(1 / n)`.
2. `SimpleGraph.KLeftRegularConfig.exists_subcritical_expansion_fail_prob_le`: for `k ≥ 3`,
   `0 ≤ α < c^*_k`, and `m(n) ≤ α n` eventually, there exist `η > 0` and `A > 0` such that the
   probability of failing `(1 + η)`-bipartite expansion is eventually at most `A / n`.
3. `SimpleGraph.integral_le_of_good_event`: elementary finite-space expectation splitting bound
   `∫ f ∂μ ≤ c₁ + c₂ * μ.real Eᶜ`.

## References

* Megha Khosla, Avishek Anand, *Revisiting the Auction Algorithm for Weighted Bipartite Perfect
  Matchings*, arXiv:2101.07155 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory

namespace SimpleGraph

open PaperLib.Combinatorics.RandomBipartite

/-! ### 1. Subcritical $O(1/n)$ orientability failure bound -/

private lemma exp_neg_mul_le_inv_of_large {C c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, C * Real.exp (-c * (n : ℝ)) ≤ 1 / (n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / c ^ 2)
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_nonneg : 0 ≤ c * (n : ℝ) := by positivity
  have hexp_ge : (c * (n : ℝ)) ^ 2 / 2 ≤ Real.exp (c * (n : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg hx_nonneg 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    linarith
  have hexp_pos : 0 < Real.exp (c * (n : ℝ)) := Real.exp_pos _
  have h1 : C * Real.exp (-c * (n : ℝ)) = C / Real.exp (c * (n : ℝ)) := by
    rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, Real.exp_neg, div_eq_mul_inv]
  rw [h1, div_le_div_iff₀ hexp_pos hn_pos]
  have h2 : 2 * C / c ^ 2 < (n : ℝ) := lt_of_lt_of_le hN hnN
  have h3 : 2 * C < (n : ℝ) * c ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hc)).mp h2
  have h4 : C * (n : ℝ) ≤ (c * (n : ℝ)) ^ 2 / 2 := by nlinarith
  simpa only [one_mul] using h4.trans hexp_ge

/-- Subcritical $O(1/n)$ orientability bound under standard Lean axioms: for `k ≥ 3` and
`0 ≤ α < c^*_k`, there exist `α₁ ∈ (α, c^*_k)` and `A ≥ 0` such that for all sufficiently large
`n` (with `k ≤ n`), the probability that `ω : KLeftRegularConfig ⌊α₁ n⌋ n k` lacks a left-perfect
matching is at most `A / n`. -/
theorem KLeftRegularConfig.exists_subcritical_noLPM_prob_le
    {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_lt : α < cuckooThreshold k) :
    ∃ α₁ A : ℝ, α < α₁ ∧ α₁ < cuckooThreshold k ∧ 0 ≤ A ∧
      ∀ᶠ n in Filter.atTop, ∀ (hkn : k ≤ n),
        (ProbabilityTheory.kLeftRegularMeasure (Nat.floor (α₁ * (n : ℝ))) n k hkn).real
          {ω | ¬ ω.toGraph.HasLeftPerfectMatching} ≤ A / (n : ℝ) := by
  classical
  obtain ⟨α₁, c₀, βMin, ε₀, A_peel, hα_lt_α₁, hα₁_lt, hc₀, hβMin, hε₀, _, hA_peel, hpeel⟩ :=
    KLeftRegularConfig.exists_subcritical_twoCore_typical_prob_le hk hα_nonneg hα_lt
  obtain ⟨C_cnt, c_exp, V₀, hC_cnt, hc_exp, hcnt⟩ :=
    exists_twoCore_large_violator_ratio_le hk hβMin hε₀ (x_min := (1 / 8000 : ℝ))
      (by norm_num) (by norm_num)
  have hα₁_lt_one : α₁ < 1 := hα₁_lt.trans (cuckooThreshold_lt_one hk)
  have hα₁_pos : 0 < α₁ := lt_of_le_of_lt hα_nonneg hα_lt_α₁
  obtain ⟨N_v, hN_v⟩ := exists_nat_gt ((V₀ : ℝ) / c₀)
  refine ⟨α₁, A_peel + 6, hα_lt_α₁, hα₁_lt, by linarith, ?_⟩
  filter_upwards [hpeel, exp_neg_mul_le_inv_of_large (C := C_cnt) (mul_pos hc_exp hc₀),
    Filter.eventually_ge_atTop (max N_v 1)] with n hpeel_n hexp_n hn hkn
  set m := Nat.floor (α₁ * (n : ℝ))
  set μ := ProbabilityTheory.kLeftRegularMeasure m n k hkn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn : m ≤ n := by
    have h1 : (m : ℝ) ≤ α₁ * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : α₁ * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left hn_pos.le hα₁_lt_one.le
    exact_mod_cast h1.trans h2
  have hV₀_le : (V₀ : ℝ) ≤ c₀ * (n : ℝ) := by
    have hnN : (N_v : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
    linarith [(div_lt_iff₀ hc₀).mp (lt_of_lt_of_le hN_v hnN)]
  set s_min : ℕ := Nat.floor ((1 / 8000 : ℝ) * (n : ℝ)) + 1
  let Q : ℕ → ℕ → Prop := fun e v ↦
    c₀ * (n : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ (n : ℝ) ∧
      βMin * (v : ℝ) ≤ (e : ℝ) ∧ (e : ℝ) ≤ (1 - ε₀) * (v : ℝ)
  let E₁ : Set (KLeftRegularConfig m n k) :=
    {ω | ¬ (c₀ * (n : ℝ) ≤ ((twoCoreRight ω).card : ℝ) ∧
      βMin * ((twoCoreRight ω).card : ℝ) ≤ ((twoCoreLeft ω).card : ℝ) ∧
      ((twoCoreLeft ω).card : ℝ) ≤ (1 - ε₀) * ((twoCoreRight ω).card : ℝ))}
  let E₂ : Set (KLeftRegularConfig m n k) :=
    {ω | ¬ ω.toGraph.HasLeftPerfectMatching ∧ ∃ S : Finset (Fin m),
      (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) ∧
      (S.biUnion fun u ↦ (ω u).val).card < S.card}
  let E₃ : Set (KLeftRegularConfig m n k) :=
    {ω | Q (twoCoreLeft ω).card (twoCoreRight ω).card ∧
      ¬ ω.toGraph.HasLeftPerfectMatching ∧
      ∀ S : Finset (Fin m), (S.biUnion fun u ↦ (ω u).val).card < S.card → s_min ≤ S.card}
  have hcov : {ω : KLeftRegularConfig m n k | ¬ ω.toGraph.HasLeftPerfectMatching} ⊆
      E₁ ∪ (E₂ ∪ E₃) := by
    intro ω hno
    by_cases htyp : c₀ * (n : ℝ) ≤ ((twoCoreRight ω).card : ℝ) ∧
        βMin * ((twoCoreRight ω).card : ℝ) ≤ ((twoCoreLeft ω).card : ℝ) ∧
        ((twoCoreLeft ω).card : ℝ) ≤ (1 - ε₀) * ((twoCoreRight ω).card : ℝ)
    · by_cases hsmall : ∃ S : Finset (Fin m), (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) ∧
          (S.biUnion fun u ↦ (ω u).val).card < S.card
      · exact Or.inr (Or.inl ⟨hno, hsmall⟩)
      · refine Or.inr (Or.inr ⟨⟨htyp.1, ?_, htyp.2.1, htyp.2.2⟩, hno, ?_⟩)
        · exact_mod_cast (Finset.card_le_univ (twoCoreRight ω)).trans_eq (Fintype.card_fin n)
        · intro S hS
          have hgt : (1 / 8000 : ℝ) * (n : ℝ) < (S.card : ℝ) := by
            by_contra hle; push Not at hle; exact hsmall ⟨S, hle, hS⟩
          have hfl : Nat.floor ((1 / 8000 : ℝ) * (n : ℝ)) < S.card :=
            (Nat.floor_lt (by positivity)).mpr hgt
          exact hfl
    · exact Or.inl htyp
  have h1 := measureReal_mono (μ := μ) hcov (measure_ne_top _ _)
  have h2 := measureReal_union_le (μ := μ) E₁ (E₂ ∪ E₃)
  have h3 := measureReal_union_le (μ := μ) E₂ E₃
  have hE₁ : μ.real E₁ ≤ A_peel / (n : ℝ) := hpeel_n hkn
  have hE₂ : μ.real E₂ ≤ 5 / (n : ℝ) :=
    (measureReal_mono (μ := μ)
      KLeftRegularConfig.small_hall_violator_subset_small_expansion_fail
      (measure_ne_top _ _)).trans
      (KLeftRegularConfig.small_set_expansion_fail_prob_le hk hkn hmn)
  have hE₃ : μ.real E₃ ≤ 1 / (n : ℝ) := by
    have hp_nn : 0 ≤ C_cnt * Real.exp (-(c_exp * c₀) * (n : ℝ)) := by positivity
    have hsum := kLeftRegularMeasure_twoCore_violator_sum_le
      (m := m) (n := n) hkn Q s_min (C_cnt * Real.exp (-(c_exp * c₀) * (n : ℝ))) hp_nn
      fun e v ⟨hv_lo, hv_hi, he_lo, he_hi⟩ ↦ by
        have hv_ge : V₀ ≤ v := by exact_mod_cast hV₀_le.trans hv_lo
        have hs_ge : (1 / 8000 : ℝ) * (v : ℝ) ≤ (s_min : ℝ) := by
          have h1 : (1 / 8000 : ℝ) * (v : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) := by linarith
          have h2 : (1 / 8000 : ℝ) * (n : ℝ) < (s_min : ℝ) := by
            dsimp only [s_min]; push_cast; exact Nat.lt_floor_add_one _
          exact h1.trans h2.le
        have hstep := hcnt hv_ge he_lo he_hi hs_ge
        have hexp_mono : Real.exp (-c_exp * (v : ℝ)) ≤ Real.exp (-(c_exp * c₀) * (n : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact hstep.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_mono hC_cnt.le) (Nat.cast_nonneg _))
    exact hsum.trans hexp_n
  have hcomb : A_peel / (n : ℝ) + (5 / (n : ℝ) + 1 / (n : ℝ)) = (A_peel + 6) / (n : ℝ) := by ring
  linarith

/-! ### 2. Quantitative $O(1/n)$ subcritical bipartite expansion -/

/-- Quantitative subcritical expansion bound under standard Lean axioms: for `k ≥ 3`,
`0 ≤ α < c^*_k`, and `m(n) ≤ α n` eventually, there exist `η > 0` and `A' > 0` such that the
probability that `ω : KLeftRegularConfig (m n) n k` fails `(1 + η)`-expansion is eventually at
most `A' / n`. -/
theorem KLeftRegularConfig.exists_subcritical_expansion_fail_prob_le
    {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_lt : α < cuckooThreshold k)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ)) :
    ∃ η : ℝ, 0 < η ∧ ∃ A' : ℝ, 0 < A' ∧
      ∀ᶠ n in Filter.atTop, ∀ (hkn : k ≤ n),
        (ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn).real
          {ω | ∃ S : Finset (Fin (m n)),
            ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (1 + η) * (S.card : ℝ)} ≤
          A' / (n : ℝ) := by
  obtain ⟨α₁, A, hα_lt_α₁, hα₁_lt, hA, hlpm⟩ :=
    KLeftRegularConfig.exists_subcritical_noLPM_prob_le hk hα_nonneg hα_lt
  exact KLeftRegularConfig.exists_expansion_fail_prob_le_of_lpm_bound hk hα_lt_α₁
    (hα₁_lt.trans (cuckooThreshold_lt_one hk)) hm hA hlpm

/-! ### 3. Finite-space expectation splitting bound -/

/-- Expectation splitting on a finite probability space: if `f` is bounded by `c₁ ≥ 0` on `E` and
by `c₂ ≥ 0` everywhere, then `∫ ω, f ω ∂μ ≤ c₁ + c₂ * μ.real Eᶜ`. -/
theorem integral_le_of_good_event {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    {E : Set α} {f : α → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hf_good : ∀ ω ∈ E, f ω ≤ c₁) (hf_all : ∀ ω, f ω ≤ c₂) :
    ∫ ω, f ω ∂μ ≤ c₁ + c₂ * μ.real Eᶜ := by
  let g : α → ℝ := fun ω ↦ c₁ + Set.indicator Eᶜ (fun _ ↦ c₂) ω
  have hle : ∀ ω, f ω ≤ g ω := fun ω ↦ by
    dsimp only [g]
    by_cases hω : ω ∈ E
    · have hnot : ω ∉ Eᶜ := fun h ↦ h hω
      rw [Set.indicator_of_notMem hnot, add_zero]
      exact hf_good ω hω
    · rw [Set.indicator_of_mem hω]
      linarith [hf_all ω]
  have hint_f : Integrable f μ := Integrable.of_finite
  have hint_c₁ : Integrable (fun _ : α ↦ c₁) μ := integrable_const c₁
  have hint_ind : Integrable (Set.indicator Eᶜ (fun _ : α ↦ c₂)) μ := Integrable.of_finite
  have hmono : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ :=
    integral_mono hint_f (hint_c₁.add hint_ind) hle
  have hmeas : MeasurableSet Eᶜ := Eᶜ.toFinite.measurableSet
  have heval : ∫ ω, g ω ∂μ = c₁ + c₂ * μ.real Eᶜ := by
    dsimp only [g]
    rw [integral_add hint_c₁ hint_ind, integral_const, probReal_univ, one_smul,
      integral_indicator_const c₂ hmeas, smul_eq_mul, mul_comm]
  linarith

/-- Generic subcritical linear-cost and high-probability transfer from `(1 + η)`-expansion:
for any algorithm cost `cost n ω` bounded by `((1 + η) / η) * n` on `(1 + η)`-expanders and
worst-case bounded by `n * (B n + 1)` everywhere, and any event `good n ω` implied by
`HasLeftPerfectMatching` when `n ≤ B n`, both high-probability `1 - n ^ (-δ)` success and linear
expected cost `O(n)` hold for `k ≥ 3`, `0 ≤ α < c^*_k`, `m(n) ≤ α n`, and `n ≤ B(n) ≤ C_B n`. -/
theorem KLeftRegularConfig.exists_linear_bound_of_subcritical_expansion
    {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_lt : α < cuckooThreshold k)
    {m B : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ))
    (hB_lower : ∀ᶠ n in Filter.atTop, n ≤ B n)
    (hB_upper : ∃ C_B : ℕ, ∀ᶠ n in Filter.atTop, B n ≤ C_B * n)
    (good : ∀ n, KLeftRegularConfig (m n) n k → Prop)
    (cost : ∀ n, KLeftRegularConfig (m n) n k → ℕ)
    (hgood : ∀ n (ω : KLeftRegularConfig (m n) n k), n ≤ B n →
      ω.toGraph.HasLeftPerfectMatching → good n ω)
    (hcost_exp : ∀ (η : ℝ), 0 < η → ∀ n (ω : KLeftRegularConfig (m n) n k),
      (∀ S : Finset (Fin (m n)), (1 + η) * (S.card : ℝ) ≤
        ((S.biUnion fun u ↦ (ω u).val).card : ℝ)) →
      (cost n ω : ℝ) ≤ ((1 + η) / η) * (n : ℝ))
    (hcost_all : ∀ n (ω : KLeftRegularConfig (m n) n k), cost n ω ≤ n * (B n + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in Filter.atTop, ∀ (hkn : k ≤ n),
        (ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn).real
          {ω | ω.toGraph.HasLeftPerfectMatching ∧ good n ω ∧ (cost n ω : ℝ) ≤ C * (n : ℝ)} ≥
          1 - (n : ℝ) ^ (-δ) ∧
        (∫ ω, (cost n ω : ℝ)
          ∂ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn) ≤ C * (n : ℝ) := by
  classical
  obtain ⟨C_B, hB_up⟩ := hB_upper
  obtain ⟨η, hη, A', hA', hexp_fail⟩ :=
    KLeftRegularConfig.exists_subcritical_expansion_fail_prob_le hk hα_nonneg hα_lt hm
  set c₁ : ℝ := (1 + η) / η
  set C : ℝ := c₁ + ((C_B : ℝ) + 1) * A'
  have hc₁_pos : 0 < c₁ := div_pos (by linarith) hη
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  obtain ⟨N_A, hN_A⟩ := exists_nat_gt (A' ^ 2)
  refine ⟨C, hC_pos, 1 / 2, by norm_num, ?_⟩
  filter_upwards [hexp_fail, hB_lower, hB_up, Filter.eventually_ge_atTop (max N_A 1)]
    with n hfail_n hBlo hBhi hn hkn
  set μ := ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let E_exp : Set (KLeftRegularConfig (m n) n k) :=
    {ω | ∀ S : Finset (Fin (m n)),
      (1 + η) * (S.card : ℝ) ≤ ((S.biUnion fun u ↦ (ω u).val).card : ℝ)}
  let E_good : Set (KLeftRegularConfig (m n) n k) :=
    {ω | ω.toGraph.HasLeftPerfectMatching ∧ good n ω ∧ (cost n ω : ℝ) ≤ C * (n : ℝ)}
  have hcompl_eq : E_expᶜ = {ω : KLeftRegularConfig (m n) n k |
      ∃ S : Finset (Fin (m n)),
        ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (1 + η) * (S.card : ℝ)} := by
    ext ω; simp [E_exp]
  have hfail : μ.real E_expᶜ ≤ A' / (n : ℝ) := hcompl_eq ▸ hfail_n hkn
  have hsub : E_exp ⊆ E_good := fun ω hω ↦ by
    have hlpm : ω.toGraph.HasLeftPerfectMatching := by
      rw [ω.toGraph_hasLeftPerfectMatching_iff_hall]
      intro S
      exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by linarith : (1 : ℝ) ≤ 1 + η)).trans (hω S)
    have hcost : (cost n ω : ℝ) ≤ c₁ * (n : ℝ) := hcost_exp η hη n ω hω
    have hC_ge : c₁ ≤ C := by
      dsimp only [C]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (C_B : ℝ) + 1) hA'.le]
    exact ⟨hlpm, hgood n ω hBlo hlpm,
      hcost.trans (mul_le_mul_of_nonneg_right hC_ge hn_pos.le)⟩
  have hprob_ge : μ.real E_good ≥ 1 - (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hmeas : MeasurableSet E_exp := E_exp.toFinite.measurableSet
    have hcompl_sum : μ.real E_exp + μ.real E_expᶜ = 1 := by
      rw [measureReal_compl hmeas, probReal_univ]; ring
    have hmono : μ.real E_exp ≤ μ.real E_good := measureReal_mono hsub (measure_ne_top _ _)
    have hpow : A' / (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hnN : A' ^ 2 < (n : ℝ) :=
        lt_of_lt_of_le hN_A (by exact_mod_cast le_trans (le_max_left _ _) hn)
      have hsq : A' ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq hA'.le]; exact Real.sqrt_le_sqrt hnN.le
      rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by rfl, Real.rpow_neg hn_pos.le,
        ← Real.sqrt_eq_rpow, div_le_iff₀ hn_pos, inv_mul_eq_div,
        le_div_iff₀ (Real.sqrt_pos.mpr hn_pos)]
      simpa only [Real.mul_self_sqrt hn_pos.le] using
        mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (n : ℝ))
    linarith
  have hexp_bound : (∫ ω, (cost n ω : ℝ) ∂μ) ≤ C * (n : ℝ) := by
    have hall : ∀ ω : KLeftRegularConfig (m n) n k,
        (cost n ω : ℝ) ≤ ((C_B : ℝ) + 1) * (n : ℝ) ^ 2 := fun ω ↦ by
      have h1 : (cost n ω : ℝ) ≤ (n : ℝ) * ((B n : ℝ) + 1) := by exact_mod_cast hcost_all n ω
      have h2 : (B n : ℝ) + 1 ≤ ((C_B : ℝ) + 1) * (n : ℝ) := by
        have hB' : (B n : ℝ) ≤ (C_B : ℝ) * (n : ℝ) := by exact_mod_cast hBhi
        have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith
      nlinarith
    have hsp := integral_le_of_good_event μ (E := E_exp) (by positivity)
      (fun ω hω ↦ hcost_exp η hη n ω hω) hall
    have hmul : ((C_B : ℝ) + 1) * (n : ℝ) ^ 2 * μ.real E_expᶜ ≤
        ((C_B : ℝ) + 1) * A' * (n : ℝ) := by
      calc ((C_B : ℝ) + 1) * (n : ℝ) ^ 2 * μ.real E_expᶜ
          ≤ ((C_B : ℝ) + 1) * (n : ℝ) ^ 2 * (A' / (n : ℝ)) := by gcongr
        _ = ((C_B : ℝ) + 1) * A' * (n : ℝ) := by field_simp [hn_pos.ne']
    have hCeq : c₁ * (n : ℝ) + ((C_B : ℝ) + 1) * A' * (n : ℝ) = C * (n : ℝ) := by
      dsimp only [C]; ring
    linarith
  exact ⟨hprob_ge, hexp_bound⟩

end SimpleGraph
