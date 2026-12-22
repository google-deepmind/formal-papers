module

public import Mathlib.MeasureTheory.VectorMeasure.Variation.Semivariation

import PaperLib.MeasureTheory.VectorMeasure.FrechetNikodym
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Nikodym's Convergence and Uniform Boundedness Theorems for Vector Measures

This module establishes Nikodym's convergence theorem and Nikodym's uniform boundedness theorem for
countably additive vector measures on a measurable space $(X, \Sigma)$ without assuming finite
total variation or completeness of the target space:

1. **Nikodym's convergence theorem (`MeasureTheory.VectorMeasure.ofTendsto`,
   `MeasureTheory.VectorMeasure.nikodymLimit`)**: pulling back disjoint sequences along the
   strictly positive dyadic measure on $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ and applying the
   Vitali–Hahn–Saks theorem shows that setwise Cauchy sequences of vector measures on $\Sigma$ are
   uniformly sequentially continuous along $S_k \downarrow \emptyset$, and setwise limits on
   $\Sigma$ are automatically countably additive. The sequence $\delta_{n, 1}$ on finite subsets of
   $\mathbb{N}$ witnesses necessity of setwise convergence on the full $\sigma$-algebra.
2. **Nikodym's uniform boundedness theorem (`MeasureTheory.VectorMeasure.nikodym_boundedness`)**:
   via signed-measure gliding-hump diagonalization and Banach–Steinhaus on the complete dual space
   $E^*$ (without assuming completeness of $E$), setwise bounded families of vector measures on
   $\Sigma$ are uniformly bounded in norm and semivariation across all indices and subsets of $X$.

## Main declarations

- `MeasureTheory.VectorMeasure.tendsto_uniform_of_antitone_iInter_empty`
- `MeasureTheory.VectorMeasure.tendsto_iSup_enorm_of_antitone_iInter_empty`
- `MeasureTheory.VectorMeasure.hasSum_limit_of_tendsto`
- `MeasureTheory.VectorMeasure.ofTendsto`
- `MeasureTheory.VectorMeasure.nikodymLimit`
- `MeasureTheory.VectorMeasure.tendsto_dirac_nat_of_finite_and_apply_univ`
- `MeasureTheory.VectorMeasure.nikodym_boundedness`
- `MeasureTheory.VectorMeasure.exists_semivariation_le_of_forall_measurableSet_norm_le`
- `MeasureTheory.VectorMeasure.exists_measurableSet_unbounded_of_unbounded`
- `MeasureTheory.VectorMeasure.exists_unbounded_dirac_family`

## Source correspondence

- Subsection:
  - Theorem:
    `MeasureTheory.VectorMeasure.tendsto_uniform_of_antitone_iInter_empty`,
    `MeasureTheory.VectorMeasure.tendsto_iSup_enorm_of_antitone_iInter_empty`,
    `MeasureTheory.VectorMeasure.hasSum_limit_of_tendsto`,
    `MeasureTheory.VectorMeasure.ofTendsto`, `MeasureTheory.VectorMeasure.ofTendsto_def`,
    `MeasureTheory.VectorMeasure.ofTendsto_apply`, `MeasureTheory.VectorMeasure.tendsto_ofTendsto`,
    `MeasureTheory.VectorMeasure.nikodymLimit`, `MeasureTheory.VectorMeasure.nikodymLimit_def`,
    `MeasureTheory.VectorMeasure.nikodymLimit_apply`,
    `MeasureTheory.VectorMeasure.tendsto_nikodymLimit`,
    `MeasureTheory.VectorMeasure.tendsto_dirac_nat_of_finite_and_apply_univ`
  - Theorem:
    `MeasureTheory.VectorMeasure.nikodym_boundedness`,
    `MeasureTheory.VectorMeasure.exists_semivariation_le_of_forall_measurableSet_norm_le`,
    `MeasureTheory.VectorMeasure.exists_measurableSet_unbounded_of_unbounded`,
    `MeasureTheory.VectorMeasure.exists_unbounded_dirac_family`
-/

public section

open scoped ENNReal Topology NNReal Function
open Set Filter

namespace MeasureTheory.VectorMeasure

section PullbackAndDyadic

private lemma measurableSet_nat (J : Set ℕ) : MeasurableSet J := trivial

private noncomputable def pullbackDisjoint {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : VectorMeasure X E) {A : ℕ → Set X} (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise (Disjoint on A)) : VectorMeasure ℕ E where
  measureOf' J := μ (⋃ k ∈ J, A k)
  empty' := by simp
  not_measurable' J hJ := (hJ (measurableSet_nat J)).elim
  m_iUnion' f _ hf_disj := by
    have h_meas_biUnion (J : Set ℕ) : MeasurableSet (⋃ k ∈ J, A k) :=
      MeasurableSet.biUnion J.to_countable fun k _ ↦ hA_meas k
    have h_disj_biUnion : Pairwise (Disjoint on fun i ↦ ⋃ k ∈ f i, A k) := fun i j hij ↦ by
      simp only [Function.onFun, disjoint_iUnion_left, disjoint_iUnion_right]
      exact fun m hm k hk ↦ hA_disj fun hkm ↦ Set.disjoint_left.1 (hf_disj hij) hk (hkm ▸ hm)
    have h_eq : (⋃ i, ⋃ k ∈ f i, A k) = ⋃ k ∈ ⋃ i, f i, A k := by
      ext x; simp only [mem_iUnion, exists_prop]; tauto
    exact h_eq ▸ μ.m_iUnion (fun i ↦ h_meas_biUnion (f i)) h_disj_biUnion

private noncomputable def dyadicNatMeasure : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) • Measure.dirac k

private lemma dyadicNatMeasure_eq_zero_iff {J : Set ℕ} :
    dyadicNatMeasure J = 0 ↔ J = ∅ := by
  rw [dyadicNatMeasure, Measure.sum_apply _ (measurableSet_nat J), tsum_eq_zero_iff]
  refine ⟨fun h ↦ eq_empty_of_forall_notMem fun k hk ↦ ?_, by rintro rfl k; simp⟩
  have hk0 := h k
  rw [smul_apply, Measure.dirac_apply' _ (measurableSet_nat J), Set.indicator_of_mem hk,
    Pi.one_apply, smul_eq_mul, mul_one] at hk0
  exact (ENNReal.pow_pos (by simp) (k + 1)).ne' hk0

end PullbackAndDyadic

section NikodymConvergence

private lemma uniform_compl_of_disjoint_cauchy {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : ℕ → VectorMeasure X E}
    (h_cauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s))
    {A : ℕ → Set X} (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise (Disjoint on A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ J : Set ℕ, Disjoint J (Iio K) → ∀ n : ℕ, ‖μ n (⋃ j ∈ J, A j)‖ < ε := by
  let ν_seq : ℕ → VectorMeasure ℕ E := fun n ↦ pullbackDisjoint (μ n) hA_meas hA_disj
  have h_ac (n : ℕ) : ν_seq n ≪ᵥ dyadicNatMeasure.toENNRealVectorMeasure :=
    AbsolutelyContinuous.mk fun J _ h0 ↦ by
      rw [Measure.toENNRealVectorMeasure_apply_measurable (measurableSet_nat J),
        dyadicNatMeasure_eq_zero_iff] at h0
      simp [ν_seq, pullbackDisjoint, h0]
  have h_ν_cauchy (J : Set ℕ) (_ : MeasurableSet J) : CauchySeq (fun n ↦ ν_seq n J) :=
    h_cauchy (⋃ k ∈ J, A k) (MeasurableSet.biUnion J.to_countable fun k _ ↦ hA_meas k)
  obtain ⟨δ, hδ_pos, hδ⟩ := vitali_hahn_saks_ennreal h_ac h_ν_cauchy hε
  have h_tail_zero : Tendsto (fun K : ℕ ↦ dyadicNatMeasure (Ici K)) atTop (𝓝 0) := by
    have h_univ : dyadicNatMeasure Set.univ ≠ ∞ := by
      rw [dyadicNatMeasure, Measure.sum_apply _ (measurableSet_nat Set.univ)]
      have h_term (k : ℕ) : (((2⁻¹ : ℝ≥0∞) ^ (k + 1)) • Measure.dirac k) Set.univ =
          (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k := by
        rw [smul_apply, Measure.dirac_apply' _ (measurableSet_nat Set.univ),
          Set.indicator_of_mem (mem_univ k), Pi.one_apply, smul_eq_mul, mul_one, pow_succ']
      simp_rw [h_term]; rw [ENNReal.tsum_mul_left]
      exact (ENNReal.mul_lt_top (by simp) (by simp)).ne
    have h_inter : (⋂ K : ℕ, Ici K) = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      (Nat.lt_succ_self x).not_ge (mem_iInter.mp hx (x + 1))
    have h_lim := tendsto_measure_iInter_atTop
      (fun K ↦ (measurableSet_nat (Ici K)).nullMeasurableSet)
      (fun a b hab _ hx ↦ le_trans hab hx)
      ⟨0, ne_top_of_le_ne_top h_univ (measure_mono (subset_univ _))⟩
    rwa [h_inter, measure_empty] at h_lim
  obtain ⟨K, hK⟩ := eventually_atTop.mp (h_tail_zero.eventually (gt_mem_nhds hδ_pos))
  refine ⟨K, fun J hJ_disj n ↦ ?_⟩
  have hJ_sub : J ⊆ Ici K := fun x hx ↦
    mem_Ici.mpr (le_of_not_gt fun hlt : x < K ↦ Set.disjoint_left.1 hJ_disj hx hlt)
  exact hδ n (measurableSet_nat J) ((measure_mono hJ_sub).trans_lt (hK K le_rfl))

/-- **Nikodym's Convergence Theorem (Uniform Sequential Continuity at $\emptyset$)**:
If $(\mu_n)_{n \in \mathbb{N}}$ is a setwise Cauchy sequence of vector measures on $(X, \Sigma)$,
then for every decreasing sequence $(S_k)_{k \in \mathbb{N}}$ in $\Sigma$ with
$\bigcap_{k=0}^\infty S_k = \emptyset$ and every $\varepsilon > 0$, there exists $K \in \mathbb{N}$
such that $\lVert \mu_n(S_k) \rVert < \varepsilon$ for all $k \ge K$ and all $n \in \mathbb{N}$. -/
theorem tendsto_uniform_of_antitone_iInter_empty {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : ℕ → VectorMeasure X E}
    (h_cauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s))
    {S : ℕ → Set X} (hS_anti : Antitone S) (hS_meas : ∀ k, MeasurableSet (S k))
    (hS_empty : ⋂ k, S k = ∅) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, ‖μ n (S k)‖ < ε := by
  let A : ℕ → Set X := fun j ↦ S j \ S (j + 1)
  have hA_meas (j : ℕ) : MeasurableSet (A j) := (hS_meas j).diff (hS_meas (j + 1))
  have hA_disj : Pairwise (Disjoint on A) := (pairwise_disjoint_on _).2 fun i j hij ↦
    disjoint_sdiff_left.mono_right (sdiff_subset.trans (hS_anti hij))
  have hS_eq (m : ℕ) : S m = ⋃ j ∈ Ici m, A j := by
    ext x; simp only [A, mem_iUnion, mem_Ici, Set.mem_sdiff, exists_prop]
    refine ⟨fun hxm ↦ ?_, fun h ↦ let ⟨j, hjm, hxj⟩ := h; hS_anti hjm hxj.1⟩
    have hx_not_all : ¬ ∀ k, x ∈ S k := fun hall ↦ by
      have hx_emp : x ∈ ⋂ k, S k := mem_iInter.mpr hall
      rw [hS_empty] at hx_emp; exact hx_emp
    push Not at hx_not_all; classical
    let k₀ := Nat.find hx_not_all
    have hk₀_not : x ∉ S k₀ := Nat.find_spec hx_not_all
    have hm_lt : m < k₀ := by by_contra! hle; exact hk₀_not (hS_anti hle hxm)
    have hx_prev : x ∈ S (k₀ - 1) := by
      by_contra hnp; exact Nat.find_min hx_not_all (by omega : k₀ - 1 < k₀) hnp
    exact ⟨k₀ - 1, by omega, hx_prev, (Nat.sub_add_cancel (by omega : 1 ≤ k₀)).symm ▸ hk₀_not⟩
  obtain ⟨K, hK⟩ := uniform_compl_of_disjoint_cauchy h_cauchy hA_meas hA_disj hε
  refine ⟨K, fun k hk n ↦ hS_eq k ▸ hK (Ici k) (Set.disjoint_left.mpr fun j hj hlt ↦ ?_) n⟩
  simp only [mem_Ici, mem_Iio] at hj hlt; omega

/-- Extended-norm supremum form of Nikodym's uniform sequential continuity at $\emptyset$:
for a setwise Cauchy sequence $(\mu_n)_{n \in \mathbb{N}}$ of vector measures on $(X, \Sigma)$,
$\lim_{k \to \infty} \sup_{n \in \mathbb{N}} \lVert \mu_n(S_k) \rVert_e = 0$ along any decreasing
sequence $S_k \downarrow \emptyset$ in $\Sigma$. -/
theorem tendsto_iSup_enorm_of_antitone_iInter_empty {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : ℕ → VectorMeasure X E}
    (h_cauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s))
    {S : ℕ → Set X} (hS_anti : Antitone S) (hS_meas : ∀ k, MeasurableSet (S k))
    (hS_empty : ⋂ k, S k = ∅) :
    Tendsto (fun k ↦ ⨆ n : ℕ, ‖μ n (S k)‖ₑ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let m : ℝ≥0∞ := min 1 ε
  have hm_top : m ≠ ∞ := ((min_le_left 1 ε).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨K, hK⟩ := tendsto_uniform_of_antitone_iInter_empty h_cauchy hS_anti hS_meas hS_empty
    (ENNReal.toReal_pos (lt_min zero_lt_one hε).ne' hm_top)
  refine eventually_atTop.mpr ⟨K, fun k hk ↦
    (iSup_le (a := m) fun n ↦ ?_).trans (min_le_right 1 ε)⟩
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hm_top]
  exact ENNReal.ofReal_le_ofReal (hK k hk n).le

/-- **Nikodym's Convergence Theorem (Countable Additivity of the Setwise Limit)**:
If a sequence $(\mu_n)_{n \in \mathbb{N}}$ of vector measures converges setwise on $\Sigma$ to
$\mu_0 : \mathcal{P}(X) \to E$, then $\mu_0$ is countably additive on pairwise disjoint sequences
in $\Sigma$. -/
theorem hasSum_limit_of_tendsto {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : ℕ → VectorMeasure X E} {μ₀ : Set X → E}
    (h_tendsto : ∀ s, MeasurableSet s → Tendsto (fun n ↦ μ n s) atTop (𝓝 (μ₀ s)))
    {A : ℕ → Set X} (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise (Disjoint on A)) :
    HasSum (fun k ↦ μ₀ (A k)) (μ₀ (⋃ k, A k)) := by
  have h_fin_add {U V : Set X} (hUV : Disjoint U V)
      (hU : MeasurableSet U) (hV : MeasurableSet V) : μ₀ (U ∪ V) = μ₀ U + μ₀ V := by
    have h1 := h_tendsto (U ∪ V) (hU.union hV)
    simp_rw [VectorMeasure.of_union hUV hU hV] at h1
    exact tendsto_nhds_unique h1 ((h_tendsto U hU).add (h_tendsto V hV))
  have h_empty : μ₀ ∅ = 0 := by
    have h1 := h_tendsto ∅ MeasurableSet.empty
    simp_rw [VectorMeasure.empty] at h1; exact tendsto_nhds_unique h1 tendsto_const_nhds
  have h_finset_sum (s : Finset ℕ) : ∑ j ∈ s, μ₀ (A j) = μ₀ (⋃ j ∈ s, A j) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [h_empty]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, Finset.set_biUnion_insert,
        h_fin_add (disjoint_iUnion₂_right.mpr fun j hj ↦ hA_disj (ne_of_mem_of_not_mem hj ha).symm)
          (hA_meas a) (MeasurableSet.biUnion s.countable_toSet fun j _ ↦ hA_meas j)]
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := uniform_compl_of_disjoint_cauchy
    (fun s hs ↦ (h_tendsto s hs).cauchySeq) hA_meas hA_disj (half_pos hε)
  refine ⟨Finset.range K, fun s hs ↦ ?_⟩
  let J : Set ℕ := (s : Set ℕ)ᶜ
  have hJ_disj : Disjoint J (Iio K) :=
    Set.disjoint_left.mpr fun x hx hlt ↦ hx (hs (Finset.mem_range.mpr hlt))
  have h_split : (⋃ k, A k) = (⋃ j ∈ s, A j) ∪ (⋃ j ∈ J, A j) := by
    ext x; simp only [J, mem_iUnion, mem_compl_iff, Finset.mem_coe, exists_prop, mem_union]
    exact ⟨fun ⟨k, hk⟩ ↦ if hks : k ∈ s then Or.inl ⟨k, hks, hk⟩ else Or.inr ⟨k, hks, hk⟩,
      by rintro (⟨k, _, hk⟩ | ⟨k, _, hk⟩) <;> exact ⟨k, hk⟩⟩
  have h_disj_sJ : Disjoint (⋃ j ∈ s, A j) (⋃ j ∈ J, A j) := by
    simp only [J, disjoint_iUnion_left, disjoint_iUnion_right, mem_compl_iff, Finset.mem_coe]
    exact fun m hm k hk ↦ hA_disj fun hkm ↦ hm (hkm ▸ hk)
  have h_meas_s : MeasurableSet (⋃ j ∈ s, A j) :=
    MeasurableSet.biUnion s.countable_toSet fun j _ ↦ hA_meas j
  have h_meas_J : MeasurableSet (⋃ j ∈ J, A j) :=
    MeasurableSet.biUnion J.to_countable fun j _ ↦ hA_meas j
  have h_diff_eq : (∑ j ∈ s, μ₀ (A j)) - μ₀ (⋃ k, A k) = -μ₀ (⋃ j ∈ J, A j) := by
    rw [h_finset_sum s, h_split, h_fin_add h_disj_sJ h_meas_s h_meas_J]; abel
  rw [dist_eq_norm, h_diff_eq, norm_neg]
  linarith [le_of_tendsto' (h_tendsto (⋃ j ∈ J, A j) h_meas_J).norm fun n ↦ (hK J hJ_disj n).le]

/-- **Nikodym's Convergence Theorem**: Given $(\mu_n)_{n \in \mathbb{N}}$ converging setwise on
$\Sigma$ to $\mu_0 : \mathcal{P}(X) \to E$ vanishing outside $\Sigma$, `ofTendsto` packages $\mu_0$
as a countably additive `VectorMeasure X E`. -/
noncomputable def ofTendsto {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : ℕ → VectorMeasure X E) (μ₀ : Set X → E)
    (h_not_meas : ∀ s, ¬ MeasurableSet s → μ₀ s = 0)
    (h_tendsto : ∀ s, MeasurableSet s → Tendsto (fun n ↦ μ n s) atTop (𝓝 (μ₀ s))) :
    VectorMeasure X E where
  measureOf' := μ₀
  empty' := by
    have h1 := h_tendsto ∅ MeasurableSet.empty
    simp_rw [VectorMeasure.empty] at h1; exact tendsto_nhds_unique h1 tendsto_const_nhds
  not_measurable' s hs := h_not_meas s hs
  m_iUnion' f hf_meas hf_disj := hasSum_limit_of_tendsto h_tendsto hf_meas hf_disj

/-- Definitional coercion identity for `ofTendsto`. -/
lemma ofTendsto_def {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : ℕ → VectorMeasure X E) (μ₀ : Set X → E)
    (h_not_meas : ∀ s, ¬ MeasurableSet s → μ₀ s = 0)
    (h_tendsto : ∀ s, MeasurableSet s → Tendsto (fun n ↦ μ n s) atTop (𝓝 (μ₀ s))) :
    (ofTendsto μ μ₀ h_not_meas h_tendsto : Set X → E) = μ₀ := by rfl

/-- Evaluating `ofTendsto` on a subset $s \subseteq X$ yields $\mu_0(s)$. -/
@[simp, grind =]
lemma ofTendsto_apply {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : ℕ → VectorMeasure X E) (μ₀ : Set X → E)
    (h_not_meas : ∀ s, ¬ MeasurableSet s → μ₀ s = 0)
    (h_tendsto : ∀ s, MeasurableSet s → Tendsto (fun n ↦ μ n s) atTop (𝓝 (μ₀ s))) (s : Set X) :
    ofTendsto μ μ₀ h_not_meas h_tendsto s = μ₀ s := by rfl

/-- For every subset $s \subseteq X$, $\mu_n(s)$ converges to
`ofTendsto μ μ₀ h_not_meas h_tendsto s`. -/
theorem tendsto_ofTendsto {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : ℕ → VectorMeasure X E} {μ₀ : Set X → E}
    (h_not_meas : ∀ s, ¬ MeasurableSet s → μ₀ s = 0)
    (h_tendsto : ∀ s, MeasurableSet s → Tendsto (fun n ↦ μ n s) atTop (𝓝 (μ₀ s))) (s : Set X) :
    Tendsto (fun n ↦ μ n s) atTop (𝓝 (ofTendsto μ μ₀ h_not_meas h_tendsto s)) := by
  by_cases hs : MeasurableSet s
  · exact h_tendsto s hs
  · rw [ofTendsto_apply, h_not_meas s hs]; simp [not_measurable _ hs]

/-- **Nikodym Limit Measure in a Banach Space**: When $E$ is complete and $(\mu_n(s))_{n \in
\mathbb{N}}$ is Cauchy for every $s \in \Sigma$, the setwise limit
$s \mapsto \lim_{n \to \infty} \mu_n(s)$ is a countably additive `VectorMeasure X E`. -/
noncomputable def nikodymLimit {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [CompleteSpace E] (μ : ℕ → VectorMeasure X E)
    (h_cauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s)) : VectorMeasure X E :=
  ofTendsto μ (fun s ↦ limUnder atTop (fun n ↦ μ n s))
    (fun s hs ↦ by simp [not_measurable _ hs, tendsto_const_nhds.limUnder_eq])
    (fun s hs ↦ tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h_cauchy s hs)))

/-- Definitional coercion identity for `nikodymLimit` in terms of `limUnder`. -/
lemma nikodymLimit_def {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [CompleteSpace E] (μ : ℕ → VectorMeasure X E)
    (h_cauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s)) :
    (nikodymLimit μ h_cauchy : Set X → E) = fun s ↦ limUnder atTop (fun n ↦ μ n s) := by rfl

/-- Evaluating `nikodymLimit` on $s \subseteq X$ equals $\lim_{n \to \infty} \mu_n(s)$. -/
@[simp, grind =]
lemma nikodymLimit_apply {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [CompleteSpace E] (μ : ℕ → VectorMeasure X E)
    (h_cauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s)) (s : Set X) :
    nikodymLimit μ h_cauchy s = limUnder atTop (fun n ↦ μ n s) := by rfl

/-- The sequence $(\mu_n)_{n \in \mathbb{N}}$ converges setwise on all subsets $s \subseteq X$ to
`MeasureTheory.VectorMeasure.nikodymLimit μ h_cauchy`. -/
theorem tendsto_nikodymLimit {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [CompleteSpace E] (μ : ℕ → VectorMeasure X E)
    (h_cauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s)) (s : Set X) :
    Tendsto (fun n ↦ μ n s) atTop (𝓝 (nikodymLimit μ h_cauchy s)) :=
  tendsto_ofTendsto _ _ s

/-- **Necessity of the $\sigma$-algebra in Nikodym's Convergence Theorem**:
On $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$, $n \mapsto \delta_{n, 1}$ converges setwise to $0$ on
all finite subsets $F \subseteq \mathbb{N}$, whereas $\delta_{n, 1}(\mathbb{N}) = 1$ for all $n$. -/
theorem tendsto_dirac_nat_of_finite_and_apply_univ :
    (∀ F : Set ℕ, F.Finite → Tendsto (fun n : ℕ ↦ dirac n (1 : ℝ) F) atTop (𝓝 0)) ∧
      (∀ n : ℕ, dirac n (1 : ℝ) Set.univ = 1) := by
  refine ⟨fun F hF ↦ ?_, fun n ↦ by simp⟩
  obtain ⟨B, hB⟩ := hF.bddAbove
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨B + 1, fun n hn ↦ ?_⟩)
  have hnF : n ∉ F := fun hmem ↦ by have := hB hmem; omega
  simp [dirac_apply_of_notMem hnF]

end NikodymConvergence

section NikodymBoundedness

private lemma signedMeasure_nikodym_nat {ι : Type*} (ν_fam : ι → SignedMeasure ℕ)
    (h_bdd : ∀ J : Set ℕ, ∃ C : ℝ, ∀ i : ι, |ν_fam i J| ≤ C)
    {seq : ℕ → ι} (h_large : ∀ n : ℕ, (n : ℝ) < |ν_fam (seq n) {n}|) : False := by
  let μ : ℕ → SignedMeasure ℕ := fun n ↦ ν_fam (seq n)
  choose C _ hC_le using fun J : Set ℕ ↦
    let ⟨C, hC⟩ := h_bdd J
    (⟨max C 0, le_max_right _ _, fun n ↦ (hC (seq n)).trans (le_max_left _ _)⟩ :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |μ n J| ≤ C)
  have h_tail_decay (k : ℕ) : ∃ N > k, (μ k).totalVariation (Ici N) < 1 := by
    have h_inter : (⋂ N : ℕ, Ici N) = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      (Nat.lt_succ_self x).not_ge (mem_iInter.mp hx (x + 1))
    have h_lim := tendsto_measure_iInter_atTop
      (fun N ↦ (measurableSet_nat (Ici N)).nullMeasurableSet)
      (fun a b hab _ hx ↦ le_trans hab hx) ⟨0, measure_ne_top (μ k).totalVariation _⟩
    rw [h_inter, measure_empty] at h_lim
    obtain ⟨M, hM⟩ := eventually_atTop.mp (h_lim.eventually (gt_mem_nhds zero_lt_one))
    exact ⟨max M (k + 1), by omega, hM _ (le_max_left _ _)⟩
  choose tailCut htail_gt htail_lt using h_tail_decay
  let step : ℕ → ℕ × ℝ := fun r ↦ Nat.recOn r (1, (0 : ℝ)) fun r p ↦
    (max (tailCut p.1) (Nat.ceil (p.2 + C {p.1} + (r : ℝ) + 3)), p.2 + C {p.1})
  let k : ℕ → ℕ := fun r ↦ (step r).1
  let B : ℕ → ℝ := fun r ↦ (step r).2
  have hB_eq (r : ℕ) : B r = ∑ j ∈ Finset.range r, C {k j} := by
    induction r with | zero => simp [B, step] | succ r ih => rw [Finset.sum_range_succ, ← ih]
  have hk_tail (r : ℕ) : tailCut (k r) ≤ k (r + 1) := le_max_left _ _
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun r ↦
    lt_of_lt_of_le (htail_gt (k r)) (hk_tail r)
  have hk_bound (r : ℕ) : B (r + 1) + (r : ℝ) + 3 ≤ (k (r + 1) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _ : _ ≤ k (r + 1)))
  let J_star : Set ℕ := Set.range k
  have h_unbdd (m : ℕ) : (m : ℝ) + 2 < |μ (k (m + 1)) J_star| := by
    let r := m + 1
    let S_prev : Set ℕ := ⋃ j ∈ Finset.range r, ({k j} : Set ℕ)
    let S_curr : Set ℕ := {k r}
    let S_tail : Set ℕ := ⋃ u > r, {k u}
    have hJ_split : J_star = S_prev ∪ S_curr ∪ S_tail := by
      ext x; simp only [J_star, mem_range, S_prev, Finset.mem_range, S_curr, mem_singleton_iff,
        S_tail, mem_iUnion, exists_prop, mem_union]
      refine ⟨fun ⟨u, hu⟩ ↦ ?_, ?_⟩
      · subst hu; rcases lt_trichotomy u r with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨u, hlt, rfl⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨u, hgt, rfl⟩
      · rintro ((⟨u, _, hxu⟩ | rfl) | ⟨u, _, hxu⟩)
        · exact ⟨u, hxu.symm⟩
        · exact ⟨r, rfl⟩
        · exact ⟨u, hxu.symm⟩
    have h_disj1 : Disjoint S_prev S_curr := by
      simp only [S_prev, S_curr, disjoint_iUnion_left, Finset.mem_range, disjoint_singleton]
      exact fun u hu ↦ hk_strict.injective.ne (ne_of_lt hu)
    have h_disj2 : Disjoint (S_prev ∪ S_curr) S_tail := disjoint_union_left.mpr
      ⟨disjoint_iUnion₂_left.mpr fun u hu ↦ disjoint_iUnion₂_right.mpr fun v hv ↦
        disjoint_singleton.mpr (hk_strict.injective.ne
          (ne_of_lt ((Finset.mem_range.mp hu).trans hv))),
       disjoint_iUnion₂_right.mpr fun u hu ↦
        disjoint_singleton.mpr (hk_strict.injective.ne (ne_of_lt hu))⟩
    have h_val : μ (k r) J_star = μ (k r) S_prev + μ (k r) S_curr + μ (k r) S_tail := by
      rw [hJ_split, VectorMeasure.of_union h_disj2 (measurableSet_nat _) (measurableSet_nat _),
        VectorMeasure.of_union h_disj1 (measurableSet_nat _) (measurableSet_nat _)]
    have h_prev_le : |μ (k r) S_prev| ≤ B r := by
      rw [VectorMeasure.of_biUnion_finset
        (fun i _ j _ hij ↦ disjoint_singleton.mpr (hk_strict.injective.ne hij))
        (fun j _ ↦ measurableSet_nat {k j}), hB_eq r]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hC_le {k j} (k r))
    have h_tail_le : |μ (k r) S_tail| ≤ 1 := by
      have h_sub : S_tail ⊆ Ici (tailCut (k r)) := fun x hx ↦ by
        simp only [S_tail, mem_iUnion, mem_singleton_iff, exists_prop] at hx
        rcases hx with ⟨u, hu, rfl⟩
        exact (hk_tail r).trans (hk_strict.monotone (by exact hu : r + 1 ≤ u))
      have h_le_tv : |μ (k r) S_tail| ≤ ((μ (k r)).totalVariation S_tail).toReal := by
        simpa [Real.norm_eq_abs, measureReal_def] using (μ (k r)).norm_le_totalVariation S_tail
      have h1 : (μ (k r)).totalVariation S_tail < 1 :=
        (measure_mono h_sub).trans_lt (htail_lt (k r))
      exact h_le_tv.trans (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1.le))
    have h_curr_gt : B r + (m : ℝ) + 3 < |μ (k r) S_curr| :=
      lt_of_le_of_lt (hk_bound m) (h_large (k r))
    have h_tri : |μ (k r) S_curr| ≤ |μ (k r) J_star| + |μ (k r) S_prev| + |μ (k r) S_tail| := by
      have heq : μ (k r) S_curr = μ (k r) J_star - μ (k r) S_prev - μ (k r) S_tail := by linarith
      exact heq ▸ (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    linarith
  let m₀ : ℕ := Nat.ceil (C J_star)
  linarith [Nat.le_ceil (C J_star), h_unbdd m₀, hC_le J_star (k (m₀ + 1))]

private lemma signedMeasure_nikodym_boundedness {X ι : Type*} [MeasurableSpace X]
    (σ : ι → SignedMeasure X)
    (h_bdd : ∀ s : Set X, MeasurableSet s → ∃ C : ℝ, ∀ i : ι, |σ i s| ≤ C) :
    ∃ M : ℝ, ∀ (i : ι) (s : Set X), |σ i s| ≤ M := by
  by_contra! H
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨i, -⟩ := H 0; exact hι.false i
  have : Nonempty ι := hι
  choose! C hC_nonneg hC_le using fun s (hs : MeasurableSet s) ↦
    let ⟨C, hC⟩ := h_bdd s hs
    (⟨max C 0, le_max_right _ _, fun i ↦ (hC i).trans (le_max_left _ _)⟩ :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ι, |σ i s| ≤ C)
  let IsUnbdd : Set X → Prop := fun A ↦
    MeasurableSet A ∧ ∀ M : ℝ, ∃ (i : ι) (B : Set X), MeasurableSet B ∧ B ⊆ A ∧ M < |σ i B|
  have hUniv : IsUnbdd Set.univ := ⟨MeasurableSet.univ, fun M ↦ by
    obtain ⟨i, s, hsM⟩ := H (max M 0)
    by_cases hs : MeasurableSet s
    · exact ⟨i, s, hs, subset_univ s, (le_max_left M 0).trans_lt hsM⟩
    · rw [VectorMeasure.not_measurable (σ i) hs, abs_zero] at hsM
      linarith [le_max_right M 0]⟩
  have h_split : ∀ (A : Set X) (K : ℝ), IsUnbdd A →
      ∃ (i : ι) (D A' : Set X), MeasurableSet D ∧ D ⊆ A ∧ A' ⊆ A ∧ Disjoint D A' ∧
        IsUnbdd A' ∧ K < |σ i D| := by
    intro A K ⟨hA_meas, hA_unbdd⟩
    obtain ⟨i, B, hB_meas, hBA, hB_gt⟩ := hA_unbdd (max K 0 + C A + 1)
    by_cases h_diff_unbdd : IsUnbdd (A \ B)
    · exact ⟨i, B, A \ B, hB_meas, hBA, sdiff_subset, disjoint_sdiff_self_right, h_diff_unbdd,
        by linarith [le_max_left K 0, hC_nonneg A hA_meas]⟩
    · have hB_unbdd : IsUnbdd B := ⟨hB_meas, by
        by_contra! hB_bdd
        obtain ⟨M₁, hM₁⟩ := hB_bdd
        have h_not : ¬ (∀ M : ℝ, ∃ (i : ι) (E_sub : Set X),
            MeasurableSet E_sub ∧ E_sub ⊆ A \ B ∧ M < |σ i E_sub|) :=
          fun h ↦ h_diff_unbdd ⟨hA_meas.diff hB_meas, h⟩
        push Not at h_not; obtain ⟨M₂, hM₂⟩ := h_not
        obtain ⟨j, E_sub, hE_meas, hEA, hE_gt⟩ := hA_unbdd (max M₁ 0 + max M₂ 0)
        have hE1 : |σ j (E_sub ∩ B)| ≤ max M₁ 0 :=
          (hM₁ j (E_sub ∩ B) (hE_meas.inter hB_meas) inter_subset_right).trans (le_max_left M₁ 0)
        have hE2 : |σ j (E_sub \ B)| ≤ max M₂ 0 :=
          (hM₂ j (E_sub \ B) (hE_meas.diff hB_meas) (sdiff_le_sdiff_right hEA)).trans
            (le_max_left M₂ 0)
        have h_eq : σ j E_sub = σ j (E_sub ∩ B) + σ j (E_sub \ B) := by
          rw [← VectorMeasure.of_union disjoint_inf_sdiff (hE_meas.inter hB_meas)
            (hE_meas.diff hB_meas), inter_union_sdiff]
        linarith [(h_eq ▸ abs_add_le (σ j (E_sub ∩ B)) (σ j (E_sub \ B))).trans
          (add_le_add hE1 hE2)]⟩
      refine ⟨i, A \ B, B, hA_meas.diff hB_meas, sdiff_subset, hBA,
        disjoint_sdiff_self_left, hB_unbdd, ?_⟩
      rw [VectorMeasure.of_sdiff hB_meas hA_meas hBA, abs_sub_comm]
      linarith [abs_sub_abs_le_abs_sub (σ i B) (σ i A), hC_le A hA_meas i, le_max_left K 0]
  choose! idx_fn D_fn A_next hD_meas hD_sub hA_sub hDA_disj hA_unbdd hD_gt using h_split
  let A_seq : ℕ → Set X := fun n ↦ Nat.recOn n Set.univ fun n A_cur ↦ A_next A_cur n
  have hA_seq_unbdd (n : ℕ) : IsUnbdd (A_seq n) := by
    induction n with | zero => exact hUniv | succ n ih => exact hA_unbdd (A_seq n) n ih
  have hA_seq_anti : Antitone A_seq := antitone_nat_of_succ_le fun n ↦
    hA_sub (A_seq n) n (hA_seq_unbdd n)
  let D : ℕ → Set X := fun n ↦ D_fn (A_seq n) n
  let seq : ℕ → ι := fun n ↦ idx_fn (A_seq n) n
  have hD_seq_meas (n : ℕ) : MeasurableSet (D n) := hD_meas (A_seq n) n (hA_seq_unbdd n)
  have hD_seq_disj : Pairwise (Disjoint on D) := (pairwise_disjoint_on _).2 fun m n hmn ↦
    (hDA_disj (A_seq m) m (hA_seq_unbdd m)).mono_right
      ((hD_sub (A_seq n) n (hA_seq_unbdd n)).trans (hA_seq_anti hmn))
  let ν_fam : ι → SignedMeasure ℕ := fun i ↦ pullbackDisjoint (σ i) hD_seq_meas hD_seq_disj
  have h_fam_bdd (J : Set ℕ) : ∃ C_J : ℝ, ∀ i : ι, |ν_fam i J| ≤ C_J :=
    h_bdd (⋃ k ∈ J, D k) (MeasurableSet.biUnion J.to_countable fun k _ ↦ hD_seq_meas k)
  have h_fam_large (n : ℕ) : (n : ℝ) < |ν_fam (seq n) {n}| := by
    have h_eq : (⋃ k ∈ ({n} : Set ℕ), D k) = D n := by simp
    change (n : ℝ) < |σ (seq n) (⋃ k ∈ ({n} : Set ℕ), D k)|
    exact h_eq ▸ hD_gt (A_seq n) n (hA_seq_unbdd n)
  exact signedMeasure_nikodym_nat ν_fam h_fam_bdd h_fam_large

/-- **Nikodym's Uniform Boundedness Theorem**: Let $E$ be a normed space over $\mathbb{R}$ (not
assumed complete) and let $(\mu_i)_{i \in \iota}$ be an indexed family of $E$-valued vector
measures on $(X, \Sigma)$ that is setwise bounded on $\Sigma$. Then $(\mu_i)$ is uniformly bounded
in norm over all $i \in \iota$ and all $S \subseteq X$ by some $M \ge 0$, and the global
semivariations satisfy $\lVert \mu_i \rVert_{\mathrm{sv}}(X) \le 2M$. -/
theorem nikodym_boundedness {X E ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : ι → VectorMeasure X E}
    (h_bdd : ∀ s : Set X, MeasurableSet s → ∃ C : ℝ, ∀ i : ι, ‖μ i s‖ ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ (i : ι) (s : Set X), ‖μ i s‖ ≤ M) ∧
      (∀ i : ι, ((μ i).semivariation Set.univ).toReal ≤ 2 * M) := by
  have h_scalar (ℓ : StrongDual ℝ E) : ∃ M_ℓ : ℝ, ∀ p : ι × Set X, ‖ℓ (μ p.1 p.2)‖ ≤ M_ℓ := by
    let σ : ι → SignedMeasure X := fun i ↦ (μ i).mapRange ℓ.toAddMonoidHom ℓ.continuous
    have hσ_bdd : ∀ s : Set X, MeasurableSet s → ∃ C : ℝ, ∀ i : ι, |σ i s| ≤ C := fun s hs ↦ by
      obtain ⟨C, hC⟩ := h_bdd s hs
      exact ⟨‖ℓ‖ * max C 0, fun i ↦ (ℓ.le_opNorm (μ i s)).trans
        (mul_le_mul_of_nonneg_left ((hC i).trans (le_max_left _ _)) (norm_nonneg ℓ))⟩
    obtain ⟨M_ℓ, hM_ℓ⟩ := signedMeasure_nikodym_boundedness σ hσ_bdd
    exact ⟨M_ℓ, fun p ↦ hM_ℓ p.1 p.2⟩
  let g : (ι × Set X) → StrongDual ℝ (StrongDual ℝ E) :=
    fun p ↦ NormedSpace.inclusionInDoubleDual ℝ E (μ p.1 p.2)
  obtain ⟨M₀, hM₀⟩ := banach_steinhaus (g := g) h_scalar
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have h_norm_le (i : ι) (s : Set X) : ‖μ i s‖ ≤ M :=
    (NormedSpace.inclusionInDoubleDualLi ℝ).norm_map (μ i s) ▸
      (hM₀ (i, s)).trans (le_max_left M₀ 0)
  refine ⟨M, hM_nonneg, h_norm_le, fun i ↦ ?_⟩
  have h_sv_le : (μ i).semivariation Set.univ ≤ 2 * ENNReal.ofReal M := by
    by_contra! h_gt
    obtain ⟨t, -, -, ht⟩ :=
      exists_subset_lt_eNorm_apply_of_lt_semivariation MeasurableSet.univ h_gt
    have h_enorm : 2 * ‖μ i t‖ₑ ≤ 2 * ENNReal.ofReal M := by
      gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h_norm_le i t)
    exact (ht.trans_le h_enorm).false
  calc ((μ i).semivariation Set.univ).toReal
    _ ≤ (2 * ENNReal.ofReal M).toReal := ENNReal.toReal_mono (by finiteness) h_sv_le
    _ = 2 * M := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hM_nonneg]

/-- Finite `ℝ≥0` semivariation formulation of Nikodym's uniform boundedness theorem: a setwise
bounded family of vector measures has uniformly bounded semivariation `(μ i).semivariation s ≤ K`
for all $i \in \iota$ and all $s \subseteq X$. -/
theorem exists_semivariation_le_of_forall_measurableSet_norm_le {X E ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : ι → VectorMeasure X E}
    (h_bdd : ∀ s : Set X, MeasurableSet s → ∃ C : ℝ, ∀ i : ι, ‖μ i s‖ ≤ C) :
    ∃ K : ℝ≥0, ∀ (i : ι) (s : Set X), (μ i).semivariation s ≤ K := by
  obtain ⟨M, hM_nonneg, -, h_sv⟩ := nikodym_boundedness h_bdd
  refine ⟨Real.toNNReal (2 * M), fun i s ↦ (semivariation_mono (subset_univ s)).trans ?_⟩
  have h_fin : (μ i).semivariation Set.univ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top semivariation_apply_le_bound
  rw [← ENNReal.ofReal_toReal h_fin, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal (2 * M) (mul_nonneg zero_le_two hM_nonneg)]
  exact ENNReal.ofReal_le_ofReal (h_sv i)

/-- **Contrapositive of Nikodym's Uniform Boundedness Theorem**: If an indexed family
$(\mu_i)_{i \in \iota}$ of vector measures into a real normed space $E$ is not uniformly bounded
over $\iota \times \mathcal{P}(X)$, then there exists a single measurable set $s_0 \in \Sigma$ on
which $\sup_{i \in \iota} \lVert \mu_i(s_0) \rVert = \infty$. -/
theorem exists_measurableSet_unbounded_of_unbounded {X E ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : ι → VectorMeasure X E}
    (h_unbdd : ∀ M : ℝ, ∃ (i : ι) (s : Set X), M < ‖μ i s‖) :
    ∃ s₀ : Set X, MeasurableSet s₀ ∧ ∀ C : ℝ, ∃ i : ι, C < ‖μ i s₀‖ := by
  by_contra! h_all_bdd
  obtain ⟨M, -, hM_le, -⟩ := nikodym_boundedness h_all_bdd
  obtain ⟨i, s, h_gt⟩ := h_unbdd M
  exact (hM_le i s).not_gt h_gt

/-- Non-vacuity witness for `exists_measurableSet_unbounded_of_unbounded` (and non-tautology
witness for `nikodym_boundedness`): on any nonempty measurable space $(X, \Sigma)$ and nontrivial
real normed space $E$, scaling a nonzero Dirac vector measure by $n \in \mathbb{N}$ yields a
sequence $(\mu_n)_{n \in \mathbb{N}}$ of vector measures that is unbounded over
$\mathbb{N} \times \Sigma$. -/
theorem exists_unbounded_dirac_family (X E : Type*) [MeasurableSpace X] [Nonempty X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ μ : ℕ → VectorMeasure X E,
      ∀ M : ℝ, ∃ (n : ℕ) (s : Set X), MeasurableSet s ∧ M < ‖μ n s‖ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun n : ℕ ↦ (n : ℝ) • dirac x v, fun M ↦ ?_⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨n, hn⟩ := exists_nat_gt (M / ‖v‖)
  refine ⟨n, Set.univ, MeasurableSet.univ, ?_⟩
  rw [_root_.smul_apply, dirac_apply_of_mem MeasurableSet.univ (mem_univ x), norm_smul,
    Real.norm_natCast]
  exact (div_lt_iff₀ hv_pos).mp hn

end NikodymBoundedness
end VectorMeasure
end MeasureTheory
