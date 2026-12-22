module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.SubGaussian

/-!
# Empirical Frequency and Stretched-Exponential Concentration Toolkit

This module develops concentration inequalities for empirical frequencies and stretched-exponential
moments on finite i.i.d. product spaces $(X^K, \bigotimes_{k < K} \mu)$:

1. **Empirical frequencies and Hoeffding / disjoint-union $\ell_1$ concentration**:
   - `empiricalFreq` computes the empirical frequency $K^{-1} \sum_{k < K} \mathbf{1}_S(\omega_k)$
     of a set $S \subseteq X$ along a finite sample $\omega : \mathrm{Fin}\,K \to X$, together with
     nonnegativity, unit upper bound, complement, finite disjoint union, and measurability lemmas.
   - `measureReal_abs_empiricalFreq_sub_ge_le` establishes Hoeffding's two-sided deviation bound
     $\mu^{\otimes K}(\{|\hat{\mu}_\omega(S) - \mu(S)| \ge t\}) \le 2 \exp(-2 K t^2)$ via
     sub-Gaussian moment-generating function bounds.
   - `measureReal_sum_abs_empiricalFreq_sub_gt_le` extends Hoeffding's inequality to the $\ell_1$
     deviation $\sum_{u \in \iota} |\hat{\mu}_\omega(S_u) - \mu(S_u)|$ of any finite family of
     pairwise disjoint measurable sets $(S_u)_{u \in \iota}$ by reduction to subset unions.
2. **Stretched-exponential deterministic and empirical tail bounds**:
   - Under $\int_E \exp(\|x\|^a)\,d\mu(x) \le A$ with $a > 1$ on a seminormed group $E$,
     `setIntegral_norm_gt_closedBall_le` bounds the exterior first moment
     $\int_{\overline{B}(0, R)^c} \|x\|\,d\mu(x) \le 2 A \exp(-R^a / 2)$ for $R \ge 1$.
   - `measureReal_empirical_tail_norm_ge_le` bounds upper deviations of the truncated empirical
     tail norm $K^{-1} \sum_{k < K} \|\omega_k\| \mathbf{1}_{\overline{B}(0, R)^c}(\omega_k)$
     via exponential tilting at scale $s = \frac{1}{2} R^{a - 1}$ and product Fubini integration.
   - `measureReal_empirical_mean_norm_ge_le` bounds upper deviations of the full empirical average
     norm $K^{-1} \sum_{k < K} \|\omega_k\|$ via Young's conjugate inequality and exponential
     Markov bounds.
3. **Concrete tail witness**:
   - `concentrated_tail_witness` verifies the empirical frequency identity, stretched-exponential
     integrability, and product concentration bound on $\delta_0$ over $\mathbb{R}$.

## Main declarations

- `MeasureTheory.empiricalFreq`, `MeasureTheory.empiricalFreq_def`,
  `MeasureTheory.empiricalFreq_empty`, `MeasureTheory.empiricalFreq_univ`,
  `MeasureTheory.empiricalFreq_nonneg`, `MeasureTheory.empiricalFreq_le_one`,
  `MeasureTheory.empiricalFreq_compl`, `MeasureTheory.empiricalFreq_biUnion_of_pairwiseDisjoint`,
  `MeasureTheory.measurable_empiricalFreq`.
- `MeasureTheory.measureReal_abs_empiricalFreq_sub_ge_le`,
  `MeasureTheory.measureReal_sum_abs_empiricalFreq_sub_gt_le`.
- `MeasureTheory.setIntegral_norm_gt_closedBall_le`,
  `MeasureTheory.measureReal_empirical_tail_norm_ge_le`,
  `MeasureTheory.measureReal_empirical_mean_norm_ge_le`.
- `MeasureTheory.concentrated_tail_witness`.

## References

* Francesco Micheli, Anastasios Tsiamis, John Lygeros, *Data-Driven Distributionally Robust
  System Level Synthesis*, arXiv:2405.18142 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal Function NNReal Topology

namespace MeasureTheory

/-! ### Empirical Frequencies and Hoeffding / Disjoint-Union $\ell_1$ Concentration -/

section EmpiricalFreq

/-- Empirical frequency $K^{-1} \sum_{k < K} \mathbf{1}_S(\omega_k)$ of a set $S \subseteq X$
evaluated along a finite sample $\omega : \mathrm{Fin}\,K \to X$. -/
noncomputable def empiricalFreq {X : Type*} (S : Set X) {K : ℕ} (ω : Fin K → X) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, S.indicator (fun _ ↦ (1 : ℝ)) (ω k)

/-- Definitional unfolding of `empiricalFreq`. -/
theorem empiricalFreq_def {X : Type*} (S : Set X) {K : ℕ} (ω : Fin K → X) :
    empiricalFreq S ω = (K : ℝ)⁻¹ * ∑ k : Fin K, S.indicator (fun _ ↦ (1 : ℝ)) (ω k) :=
  rfl

/-- The empirical frequency of the empty set is $0$. -/
@[simp, grind =]
theorem empiricalFreq_empty {X : Type*} {K : ℕ} (ω : Fin K → X) :
    empiricalFreq (∅ : Set X) ω = 0 := by
  simp [empiricalFreq]

/-- For $0 < K$, the empirical frequency of `Set.univ` is $1$. -/
@[simp, grind =]
theorem empiricalFreq_univ {X : Type*} {K : ℕ} (hK : 0 < K) (ω : Fin K → X) :
    empiricalFreq (Set.univ : Set X) ω = 1 := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  simp [empiricalFreq, inv_mul_cancel₀ hK']

/-- `empiricalFreq` is always nonnegative. -/
theorem empiricalFreq_nonneg {X : Type*} (S : Set X) {K : ℕ} (ω : Fin K → X) :
    0 ≤ empiricalFreq S ω := by
  rw [empiricalFreq_def]
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg K)) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- `empiricalFreq` is always at most $1$. -/
theorem empiricalFreq_le_one {X : Type*} (S : Set X) {K : ℕ} (ω : Fin K → X) :
    empiricalFreq S ω ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [empiricalFreq]
  · rw [empiricalFreq_def]
    have hsum : ∑ k : Fin K, S.indicator (fun _ ↦ (1 : ℝ)) (ω k) ≤ (K : ℝ) := by
      calc ∑ k : Fin K, S.indicator (fun _ ↦ (1 : ℝ)) (ω k)
          ≤ ∑ _ : Fin K, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
        _ = (K : ℝ) := by simp
    have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
    calc (K : ℝ)⁻¹ * ∑ k : Fin K, S.indicator (fun _ ↦ (1 : ℝ)) (ω k)
        ≤ (K : ℝ)⁻¹ * (K : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hK'.le)
      _ = 1 := inv_mul_cancel₀ hK'.ne'

/-- Complement rule for empirical frequencies when $0 < K$. -/
theorem empiricalFreq_compl {X : Type*} (S : Set X) {K : ℕ} (hK : 0 < K) (ω : Fin K → X) :
    empiricalFreq Sᶜ ω = 1 - empiricalFreq S ω := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  rw [empiricalFreq_def, empiricalFreq_def]
  have hsum : ∑ k : Fin K, Sᶜ.indicator (fun _ ↦ (1 : ℝ)) (ω k) =
      (K : ℝ) - ∑ k : Fin K, S.indicator (fun _ ↦ (1 : ℝ)) (ω k) := by
    simp_rw [Set.indicator_compl]
    simp [Finset.sum_sub_distrib]
  rw [hsum, mul_sub, inv_mul_cancel₀ hK']

/-- Finite additivity of `empiricalFreq` over pairwise disjoint sets. -/
theorem empiricalFreq_biUnion_of_pairwiseDisjoint {X ι : Type*} {J : Finset ι} {S : ι → Set X}
    (hdisj : (J : Set ι).PairwiseDisjoint S) {K : ℕ} (ω : Fin K → X) :
    empiricalFreq (⋃ u ∈ J, S u) ω = ∑ u ∈ J, empiricalFreq (S u) ω := by
  classical
  simp_rw [empiricalFreq_def, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  induction J using Finset.induction_on with
  | empty => simp
  | insert u J hu ih =>
    have hdisj_u : Disjoint (S u) (⋃ v ∈ J, S v) :=
      Set.disjoint_iUnion₂_right.2 fun v hv ↦ hdisj (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hv) (ne_of_mem_of_not_mem hv hu).symm
    rw [Finset.set_biUnion_insert, Set.indicator_union_of_disjoint hdisj_u, Finset.sum_insert hu]
    dsimp only
    rw [ih (hdisj.subset (Finset.subset_insert _ _))]

/-- `empiricalFreq S` is measurable whenever $S$ is a measurable set. -/
theorem measurable_empiricalFreq {X : Type*} [MeasurableSpace X] {S : Set X}
    (hS : MeasurableSet S) (K : ℕ) :
    Measurable (empiricalFreq S (K := K)) := by
  unfold empiricalFreq
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  exact (measurable_const.indicator hS).comp (measurable_pi_apply k)

private lemma exists_finset_half_sum_le_abs_sum {ι : Type*} [Fintype ι] (a : ι → ℝ) {t : ℝ}
    (ht : t < ∑ u : ι, |a u|) :
    ∃ J : Finset ι, t / 2 ≤ |∑ u ∈ J, a u| := by
  classical
  let Jpos : Finset ι := Finset.univ.filter fun u ↦ 0 ≤ a u
  let Jneg : Finset ι := Finset.univ.filter fun u ↦ a u < 0
  have hsplit : ∑ u : ι, |a u| = (∑ u ∈ Jpos, a u) - ∑ u ∈ Jneg, a u := by
    have hcomp : Jneg = Finset.univ \ Jpos := by
      ext u
      simp [Jpos, Jneg, not_le]
    rw [← Finset.sum_sdiff (Finset.subset_univ Jpos), ← hcomp]
    have h1 : ∑ u ∈ Jpos, |a u| = ∑ u ∈ Jpos, a u :=
      Finset.sum_congr rfl fun u hu ↦ abs_of_nonneg (Finset.mem_filter.1 hu).2
    have h2 : ∑ u ∈ Jneg, |a u| = -∑ u ∈ Jneg, a u := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u hu ↦ abs_of_neg (Finset.mem_filter.1 hu).2
    rw [h1, h2]
    ring
  have hle : ∑ u : ι, |a u| ≤ |∑ u ∈ Jpos, a u| + |∑ u ∈ Jneg, a u| := by
    rw [hsplit]
    have hpos : ∑ u ∈ Jpos, a u ≤ |∑ u ∈ Jpos, a u| := le_abs_self _
    have hneg : -(∑ u ∈ Jneg, a u) ≤ |∑ u ∈ Jneg, a u| := neg_le_abs _
    linarith
  by_cases hJ : t / 2 ≤ |∑ u ∈ Jpos, a u|
  · exact ⟨Jpos, hJ⟩
  · refine ⟨Jneg, ?_⟩
    push Not at hJ
    linarith

/-- **Hoeffding concentration inequality for empirical frequencies.** For a probability measure
$\mu$ on $X$, a measurable set $S \subseteq X$, sample size $0 < K$, and deviation threshold
$0 \le t$,
$$(\mu^{\otimes K})\{\omega \in X^K : t \le |\hat{\mu}_\omega(S) - \mu(S)|\}
  \le 2 \exp(-2 K t^2).$$ -/
theorem measureReal_abs_empiricalFreq_sub_ge_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {S : Set X} (hS : MeasurableSet S)
    {K : ℕ} (hK : 0 < K) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin K ↦ μ).real {ω | t ≤ |empiricalFreq S ω - μ.real S|} ≤
      2 * Real.exp (-2 * (K : ℝ) * t ^ 2) := by
  let P : Measure (Fin K → X) := Measure.pi fun _ : Fin K ↦ μ
  let f : X → ℝ := fun x ↦ S.indicator (fun _ ↦ (1 : ℝ)) x - μ.real S
  have hf_meas : Measurable f := (measurable_const.indicator hS).sub measurable_const
  have hf_int : ∫ x, f x ∂μ = 0 := by
    have hind : Integrable (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ)) x) μ :=
      (integrable_const (1 : ℝ)).indicator hS
    rw [integral_sub hind (integrable_const _), integral_indicator_const 1 hS, integral_const,
      probReal_univ, smul_eq_mul, smul_eq_mul, mul_one, one_mul, sub_self]
  have hf_mem : ∀ x, f x ∈ Set.Icc (-μ.real S) (1 - μ.real S) := by
    intro x
    have h0 : 0 ≤ S.indicator (fun _ ↦ (1 : ℝ)) x :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have h1 : S.indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 :=
      Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
    exact ⟨by simp only [f]; linarith, by simp only [f]; linarith⟩
  have hsubG_f : ProbabilityTheory.HasSubgaussianMGF f ((1 / 2 : ℝ≥0) ^ 2) μ := by
    have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      hf_meas.aemeasurable (ae_of_all _ hf_mem) hf_int
    have hw : (‖(1 - μ.real S) - -μ.real S‖₊ / 2 : ℝ≥0) ^ 2 = (1 / 2 : ℝ≥0) ^ 2 := by
      have hdiff : (1 - μ.real S) - -μ.real S = 1 := by ring
      rw [hdiff, nnNorm_one]
    rwa [hw] at h
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hKt : 0 ≤ (K : ℝ) * t := mul_nonneg hK_pos.le ht
  have hexp_eq : -((K : ℝ) * t) ^ 2 / (2 * ↑(∑ _ : Fin K, ((1 / 2 : ℝ≥0) ^ 2))) =
      -2 * (K : ℝ) * t ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp [hK_pos.ne']
  have htail_signed (g : X → ℝ) (hg_meas : Measurable g)
      (hg_subG : ProbabilityTheory.HasSubgaussianMGF g ((1 / 2 : ℝ≥0) ^ 2) μ) :
      P.real {ω | (K : ℝ) * t ≤ ∑ k : Fin K, g (ω k)} ≤ Real.exp (-2 * (K : ℝ) * t ^ 2) := by
    have hindep : ProbabilityTheory.iIndepFun (fun (k : Fin K) (ω : Fin K → X) ↦ g (ω k)) P :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ hg_meas.aemeasurable
    have hcoord : ∀ k : Fin K,
        ProbabilityTheory.HasSubgaussianMGF (fun ω : Fin K → X ↦ g (ω k)) ((1 / 2 : ℝ≥0) ^ 2) P :=
      fun k ↦ ProbabilityTheory.HasSubgaussianMGF.of_map (X := g)
        (measurable_pi_apply k).aemeasurable
        (by rwa [(measurePreserving_eval (fun _ : Fin K ↦ μ) k).map_eq])
    exact (ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      hindep (fun k _ ↦ hcoord k) hKt).trans_eq (by rw [hexp_eq])
  have hpos_tail : P.real {ω | t ≤ empiricalFreq S ω - μ.real S} ≤
      Real.exp (-2 * (K : ℝ) * t ^ 2) := by
    have heq : {ω : Fin K → X | t ≤ empiricalFreq S ω - μ.real S} =
        {ω : Fin K → X | (K : ℝ) * t ≤ ∑ k : Fin K, f (ω k)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, empiricalFreq_def, f, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      constructor
      · intro h
        have hmul := mul_le_mul_of_nonneg_left h hK_pos.le
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at hmul
        linarith
      · intro h
        have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hK_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul, mul_sub, ← mul_assoc,
          inv_mul_cancel₀ hK_pos.ne', one_mul] at hmul
        linarith
    rw [heq]
    exact htail_signed f hf_meas hsubG_f
  have hneg_tail : P.real {ω | t ≤ -(empiricalFreq S ω - μ.real S)} ≤
      Real.exp (-2 * (K : ℝ) * t ^ 2) := by
    have heq : {ω : Fin K → X | t ≤ -(empiricalFreq S ω - μ.real S)} =
        {ω : Fin K → X | (K : ℝ) * t ≤ ∑ k : Fin K, (-f) (ω k)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, empiricalFreq_def, Pi.neg_apply, f, Finset.sum_neg_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      constructor
      · intro h
        have hmul := mul_le_mul_of_nonneg_left h hK_pos.le
        rw [mul_neg, mul_sub, ← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at hmul
        linarith
      · intro h
        have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hK_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul, mul_neg, mul_sub, ← mul_assoc,
          inv_mul_cancel₀ hK_pos.ne', one_mul] at hmul
        linarith
    rw [heq]
    exact htail_signed (-f) hf_meas.neg hsubG_f.neg
  have hsub : {ω : Fin K → X | t ≤ |empiricalFreq S ω - μ.real S|} ⊆
      {ω : Fin K → X | t ≤ empiricalFreq S ω - μ.real S} ∪
        {ω : Fin K → X | t ≤ -(empiricalFreq S ω - μ.real S)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_total 0 (empiricalFreq S ω - μ.real S) with hnonneg | hnonpos
    · left
      rwa [abs_of_nonneg hnonneg] at hω
    · right
      rwa [abs_of_nonpos hnonpos] at hω
  calc P.real {ω | t ≤ |empiricalFreq S ω - μ.real S|}
      ≤ P.real ({ω | t ≤ empiricalFreq S ω - μ.real S} ∪
          {ω | t ≤ -(empiricalFreq S ω - μ.real S)}) := measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ empiricalFreq S ω - μ.real S} +
          P.real {ω | t ≤ -(empiricalFreq S ω - μ.real S)} := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (K : ℝ) * t ^ 2) + Real.exp (-2 * (K : ℝ) * t ^ 2) :=
        add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-2 * (K : ℝ) * t ^ 2) := by ring

/-- **Multinomial $\ell_1$ concentration inequality for pairwise disjoint events.** For any finite
family $(S_u)_{u \in \iota}$ of pairwise disjoint measurable subsets of $X$, sample size $0 < K$,
and deviation threshold $0 \le t$,
$$(\mu^{\otimes K})\Bigl\{\omega \in X^K :
  t < \sum_{u \in \iota} |\hat{\mu}_\omega(S_u) - \mu(S_u)|\Bigr\}
  \le 2 \cdot 2^{|\iota|} \exp\bigl(-2 K (t / 2)^2\bigr).$$ -/
theorem measureReal_sum_abs_empiricalFreq_sub_gt_le {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ] {S : ι → Set X}
    (hS : ∀ u, MeasurableSet (S u)) (hdisj : Pairwise (Disjoint on S))
    {K : ℕ} (hK : 0 < K) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin K ↦ μ).real
      {ω | t < ∑ u : ι, |empiricalFreq (S u) ω - μ.real (S u)|} ≤
      2 * (2 : ℝ) ^ Fintype.card ι * Real.exp (-2 * (K : ℝ) * (t / 2) ^ 2) := by
  let P : Measure (Fin K → X) := Measure.pi fun _ : Fin K ↦ μ
  let U : Finset ι → Set X := fun J ↦ ⋃ u ∈ J, S u
  have hsub : {ω : Fin K → X | t < ∑ u : ι, |empiricalFreq (S u) ω - μ.real (S u)|} ⊆
      ⋃ J : Finset ι, {ω : Fin K → X | t / 2 ≤ |empiricalFreq (U J) ω - μ.real (U J)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    obtain ⟨J, hJ⟩ := exists_finset_half_sum_le_abs_sum
      (fun u ↦ empiricalFreq (S u) ω - μ.real (S u)) hω
    refine ⟨J, ?_⟩
    have hdisjJ : (J : Set ι).PairwiseDisjoint S := fun u _ v _ huv ↦ hdisj huv
    have hfreq : empiricalFreq (U J) ω = ∑ u ∈ J, empiricalFreq (S u) ω :=
      empiricalFreq_biUnion_of_pairwiseDisjoint hdisjJ ω
    have hmeasJ : μ.real (U J) = ∑ u ∈ J, μ.real (S u) :=
      measureReal_biUnion_finset hdisjJ (fun u _ ↦ hS u)
    rw [hfreq, hmeasJ, ← Finset.sum_sub_distrib]
    exact hJ
  have hsingle : ∀ J : Finset ι,
      P.real {ω | t / 2 ≤ |empiricalFreq (U J) ω - μ.real (U J)|} ≤
        2 * Real.exp (-2 * (K : ℝ) * (t / 2) ^ 2) := fun J ↦
    measureReal_abs_empiricalFreq_sub_ge_le μ
      (Finset.measurableSet_biUnion J fun u _ ↦ hS u) hK (by linarith)
  calc P.real {ω | t < ∑ u : ι, |empiricalFreq (S u) ω - μ.real (S u)|}
      ≤ P.real (⋃ J : Finset ι, {ω | t / 2 ≤ |empiricalFreq (U J) ω - μ.real (U J)|}) :=
        measureReal_mono hsub
    _ ≤ ∑ J : Finset ι, P.real {ω | t / 2 ≤ |empiricalFreq (U J) ω - μ.real (U J)|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Finset ι, 2 * Real.exp (-2 * (K : ℝ) * (t / 2) ^ 2) :=
        Finset.sum_le_sum fun J _ ↦ hsingle J
    _ = 2 * (2 : ℝ) ^ Fintype.card ι * Real.exp (-2 * (K : ℝ) * (t / 2) ^ 2) := by
        simp [Fintype.card_finset]
        ring

end EmpiricalFreq

/-! ### Stretched-Exponential Deterministic and Empirical Tail Bounds -/

section StretchedExponential

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma norm_le_exp_rpow {a : ℝ} (ha : 1 < a) (x : E) :
    ‖x‖ ≤ Real.exp (‖x‖ ^ a) := by
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have hya : 0 ≤ ‖x‖ ^ a := Real.rpow_nonneg hx a
  have hexp : ‖x‖ ^ a ≤ Real.exp (‖x‖ ^ a) := by
    have := Real.add_one_le_exp (‖x‖ ^ a)
    linarith
  by_cases hx1 : ‖x‖ ≤ 1
  · exact hx1.trans (Real.one_le_exp hya)
  · have hx1' : 1 ≤ ‖x‖ := (not_le.1 hx1).le
    have hrpow : ‖x‖ ≤ ‖x‖ ^ a := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1' ha.le
    exact hrpow.trans hexp

private lemma norm_le_two_mul_exp_sub_half_rpow {a R : ℝ} (ha : 1 < a) (hR : 1 ≤ R)
    {x : E} (hx : R ≤ ‖x‖) :
    ‖x‖ ≤ 2 * Real.exp (-R ^ a / 2) * Real.exp (‖x‖ ^ a) := by
  have hx1 : 1 ≤ ‖x‖ := hR.trans hx
  have hr1 : ‖x‖ ≤ ‖x‖ ^ a := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 ha.le
  have hr2 : ‖x‖ ^ a ≤ 2 * Real.exp (‖x‖ ^ a / 2) := by
    have := Real.add_one_le_exp (‖x‖ ^ a / 2)
    linarith
  have hRa : R ^ a ≤ ‖x‖ ^ a :=
    Real.rpow_le_rpow (zero_le_one.trans hR) hx (zero_le_one.trans ha.le)
  have hexp : Real.exp (‖x‖ ^ a / 2) ≤ Real.exp (-R ^ a / 2) * Real.exp (‖x‖ ^ a) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc ‖x‖ ≤ ‖x‖ ^ a := hr1
    _ ≤ 2 * Real.exp (‖x‖ ^ a / 2) := hr2
    _ ≤ 2 * (Real.exp (-R ^ a / 2) * Real.exp (‖x‖ ^ a)) :=
        mul_le_mul_of_nonneg_left hexp zero_le_two
    _ = 2 * Real.exp (-R ^ a / 2) * Real.exp (‖x‖ ^ a) := by ring

private lemma exp_tail_indicator_sub_one_le {a R : ℝ} (ha : 1 < a) (hR : 0 < R) (x : E) :
    Real.exp (((1 / 2 : ℝ) * R ^ (a - 1)) *
      (Metric.closedBall (0 : E) R)ᶜ.indicator (fun y ↦ ‖y‖) x) - 1 ≤
      Real.exp (-R ^ a / 2) * Real.exp (‖x‖ ^ a) := by
  by_cases hx : x ∈ Metric.closedBall (0 : E) R
  · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx), mul_zero, Real.exp_zero,
      sub_self]
    positivity
  · have hRx : R < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx_pos : 0 < ‖x‖ := hR.trans hRx
    have hrpow1 : R ^ (a - 1) ≤ ‖x‖ ^ (a - 1) :=
      Real.rpow_le_rpow hR.le hRx.le (sub_pos.2 ha).le
    have hmul_norm : ‖x‖ ^ (a - 1) * ‖x‖ = ‖x‖ ^ a := by
      conv_rhs => rw [show a = (a - 1) + 1 by ring]
      rw [Real.rpow_add hx_pos, Real.rpow_one]
    have hRa : R ^ a ≤ ‖x‖ ^ a :=
      Real.rpow_le_rpow hR.le hRx.le (zero_le_one.trans ha.le)
    have hlin : (1 / 2 : ℝ) * R ^ (a - 1) * ‖x‖ ≤ ‖x‖ ^ a - R ^ a / 2 := by
      have h1 : (1 / 2 : ℝ) * R ^ (a - 1) * ‖x‖ ≤ (1 / 2 : ℝ) * (‖x‖ ^ (a - 1) * ‖x‖) := by
        rw [mul_assoc]
        gcongr
      rw [hmul_norm] at h1
      linarith
    have hexp : Real.exp ((1 / 2 : ℝ) * R ^ (a - 1) * ‖x‖) ≤
        Real.exp (-R ^ a / 2) * Real.exp (‖x‖ ^ a) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    rw [Set.indicator_of_mem (Set.mem_compl hx)]
    linarith

private lemma exp_young_norm_le {a t : ℝ} (ha : 1 < a) (ht : 0 < t) (x : E) :
    Real.exp (((t / 2) ^ (a - 1)) * ‖x‖) ≤
      Real.exp (((a - 1) / a) * (t / 2) ^ a) * Real.exp (‖x‖ ^ a) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ha1 : 0 < a - 1 := sub_pos.2 ha
  have hpq : a.HolderConjugate (a / (a - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨ha, ?_⟩
    field_simp [ha0.ne', ha1.ne']
    ring
  have ht2 : 0 ≤ t / 2 := by linarith
  have hθ : 0 ≤ (t / 2) ^ (a - 1) := Real.rpow_nonneg ht2 (a - 1)
  have hyoung := Real.young_inequality_of_nonneg (norm_nonneg x) hθ hpq
  rw [mul_comm ‖x‖] at hyoung
  have hθ_pow : ((t / 2) ^ (a - 1)) ^ (a / (a - 1)) = (t / 2) ^ a := by
    rw [← Real.rpow_mul ht2]
    congr 1
    field_simp [ha1.ne']
  have hy_le : ‖x‖ ^ a / a ≤ ‖x‖ ^ a :=
    div_le_self (Real.rpow_nonneg (norm_nonneg x) a) ha.le
  have hq_inv : ((t / 2) ^ (a - 1)) ^ (a / (a - 1)) / (a / (a - 1)) =
      ((a - 1) / a) * (t / 2) ^ a := by
    rw [hθ_pow, div_div_eq_mul_div]
    ring
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith

variable [MeasurableSpace E] [OpensMeasurableSpace E]

private lemma integrable_norm_of_integrable_exp_rpow {μ : Measure E} {a : ℝ} (ha : 1 < a)
    (hint : Integrable (fun x ↦ Real.exp (‖x‖ ^ a)) μ) :
    Integrable (fun x ↦ ‖x‖) μ := by
  refine hint.mono' continuous_norm.measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
  exact norm_le_exp_rpow ha x

/-- **Deterministic stretched-exponential tail moment bound.** If $\mu$ is a measure on a
seminormed group $E$ with $\int_E \exp(\|x\|^a)\,d\mu(x) \le A$ for $a > 1$, then for every
$R \ge 1$,
$$\int_{\overline{B}(0, R)^c} \|x\|\,d\mu(x) \le 2 A \exp(-R^a / 2).$$ -/
theorem setIntegral_norm_gt_closedBall_le (μ : Measure E)
    {a A R : ℝ} (ha : 1 < a) (hint : Integrable (fun x ↦ Real.exp (‖x‖ ^ a)) μ)
    (hA : ∫ x, Real.exp (‖x‖ ^ a) ∂μ ≤ A) (hR : 1 ≤ R) :
    ∫ x in (Metric.closedBall (0 : E) R)ᶜ, ‖x‖ ∂μ ≤ 2 * A * Real.exp (-R ^ a / 2) := by
  let S : Set E := (Metric.closedBall (0 : E) R)ᶜ
  have hS : MeasurableSet S := measurableSet_closedBall.compl
  have hnorm_int : IntegrableOn (fun x ↦ ‖x‖) S μ :=
    (integrable_norm_of_integrable_exp_rpow ha hint).integrableOn
  have hrhs_int : IntegrableOn (fun x ↦ 2 * Real.exp (-R ^ a / 2) * Real.exp (‖x‖ ^ a)) S μ :=
    (hint.const_mul _).integrableOn
  have hmono : ∫ x in S, ‖x‖ ∂μ ≤
      ∫ x in S, 2 * Real.exp (-R ^ a / 2) * Real.exp (‖x‖ ^ a) ∂μ := by
    refine setIntegral_mono_on hnorm_int hrhs_int hS fun x hx ↦ ?_
    have hRx : R < ‖x‖ := by
      simpa [S, Metric.mem_closedBall, dist_zero_right] using hx
    exact norm_le_two_mul_exp_sub_half_rpow ha hR hRx.le
  have hset_le : ∫ x in S, Real.exp (‖x‖ ^ a) ∂μ ≤ A :=
    (setIntegral_le_integral hint (ae_of_all _ fun x ↦ (Real.exp_pos _).le)).trans hA
  calc ∫ x in S, ‖x‖ ∂μ
      ≤ ∫ x in S, 2 * Real.exp (-R ^ a / 2) * Real.exp (‖x‖ ^ a) ∂μ := hmono
    _ = 2 * Real.exp (-R ^ a / 2) * ∫ x in S, Real.exp (‖x‖ ^ a) ∂μ :=
        integral_const_mul _ _
    _ ≤ 2 * Real.exp (-R ^ a / 2) * A :=
        mul_le_mul_of_nonneg_left hset_le (by positivity)
    _ = 2 * A * Real.exp (-R ^ a / 2) := by ring

/-- **Empirical truncated-tail deviation bound under stretched-exponential moments.** If $\mu$
satisfies $\int_E \exp(\|x\|^a)\,d\mu(x) \le A$ with $a > 1$, then for every $R > 0$,
$u \in \mathbb{R}$, and $K \ge 1$,
$$(\mu^{\otimes K})\Bigl\{\omega \in E^K :
  u \le \frac{1}{K} \sum_{k < K} \|\omega_k\| \mathbf{1}_{\overline{B}(0, R)^c}(\omega_k)\Bigr\}
  \le \exp\Bigl(-\frac{1}{2} K u R^{a - 1} + K A \exp(-R^a / 2)\Bigr).$$ -/
theorem measureReal_empirical_tail_norm_ge_le (μ : Measure E) [IsProbabilityMeasure μ]
    {a A R u : ℝ} (ha : 1 < a) (hint : Integrable (fun x ↦ Real.exp (‖x‖ ^ a)) μ)
    (hA : ∫ x, Real.exp (‖x‖ ^ a) ∂μ ≤ A) (hR : 0 < R)
    {K : ℕ} (hK : 1 ≤ K) :
    (Measure.pi fun _ : Fin K ↦ μ).real
      {ω | u ≤ (K : ℝ)⁻¹ *
        ∑ k : Fin K, (Metric.closedBall (0 : E) R)ᶜ.indicator (fun x ↦ ‖x‖) (ω k)} ≤
      Real.exp (-(1 / 2) * (K : ℝ) * u * R ^ (a - 1) + (K : ℝ) * A * Real.exp (-R ^ a / 2)) := by
  let P : Measure (Fin K → E) := Measure.pi fun _ : Fin K ↦ μ
  let Y : E → ℝ := (Metric.closedBall (0 : E) R)ᶜ.indicator (fun x ↦ ‖x‖)
  let s : ℝ := (1 / 2 : ℝ) * R ^ (a - 1)
  have hs_pos : 0 < s := by
    have : 0 < R ^ (a - 1) := Real.rpow_pos_of_pos hR (a - 1)
    positivity
  have hY_meas : Measurable Y :=
    continuous_norm.measurable.indicator measurableSet_closedBall.compl
  have h1_int : Integrable (fun x ↦ Real.exp (s * Y x)) μ := by
    have hdom : Integrable (fun x ↦ 1 + Real.exp (-R ^ a / 2) * Real.exp (‖x‖ ^ a)) μ :=
      (integrable_const 1).add (hint.const_mul _)
    refine hdom.mono' (hY_meas.const_mul s).exp.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hpt := exp_tail_indicator_sub_one_le ha hR x
    dsimp only [s, Y]
    linarith
  have h1_mgf : ∫ x, Real.exp (s * Y x) ∂μ ≤ Real.exp (A * Real.exp (-R ^ a / 2)) := by
    have hsub_int : ∫ x, (Real.exp (s * Y x) - 1) ∂μ ≤ A * Real.exp (-R ^ a / 2) := by
      calc ∫ x, (Real.exp (s * Y x) - 1) ∂μ
          ≤ ∫ x, Real.exp (-R ^ a / 2) * Real.exp (‖x‖ ^ a) ∂μ :=
            integral_mono (h1_int.sub (integrable_const 1)) (hint.const_mul _)
              (exp_tail_indicator_sub_one_le ha hR)
        _ = Real.exp (-R ^ a / 2) * ∫ x, Real.exp (‖x‖ ^ a) ∂μ := integral_const_mul _ _
        _ ≤ Real.exp (-R ^ a / 2) * A :=
            mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
        _ = A * Real.exp (-R ^ a / 2) := mul_comm _ _
    rw [integral_sub h1_int (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hsub_int
    have hadd := Real.add_one_le_exp (A * Real.exp (-R ^ a / 2))
    linarith
  have hprod_eq : (fun ω : Fin K → E ↦ Real.exp (s * ∑ k : Fin K, Y (ω k))) =
      fun ω : Fin K → E ↦ ∏ k : Fin K, Real.exp (s * Y (ω k)) := by
    ext ω
    rw [Finset.mul_sum, Real.exp_sum]
  have hprod_int : Integrable (fun ω : Fin K → E ↦ Real.exp (s * ∑ k : Fin K, Y (ω k))) P := by
    rw [hprod_eq]
    exact Integrable.fintype_prod fun _ ↦ h1_int
  have hprod_mgf : ProbabilityTheory.mgf (fun ω : Fin K → E ↦ ∑ k : Fin K, Y (ω k)) P s ≤
      Real.exp ((K : ℝ) * A * Real.exp (-R ^ a / 2)) := by
    rw [ProbabilityTheory.mgf, hprod_eq]
    dsimp only [P]
    rw [integral_fintype_prod_eq_pow (fun x ↦ Real.exp (s * Y x)), Fintype.card_fin]
    calc (∫ x, Real.exp (s * Y x) ∂μ) ^ K
        ≤ (Real.exp (A * Real.exp (-R ^ a / 2))) ^ K :=
          pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) h1_mgf K
      _ = Real.exp ((K : ℝ) * (A * Real.exp (-R ^ a / 2))) := by
          rw [← Real.exp_natCast_mul]
      _ = Real.exp ((K : ℝ) * A * Real.exp (-R ^ a / 2)) := by ring_nf
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.zero_lt_of_lt hK)
  have hevent : {ω : Fin K → E | u ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, Y (ω k)} =
      {ω : Fin K → E | (K : ℝ) * u ≤ ∑ k : Fin K, Y (ω k)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h hK_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at hmul
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hK_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul] at hmul
  change P.real {ω | u ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, Y (ω k)} ≤ _
  rw [hevent]
  have hmarkov := ProbabilityTheory.measure_ge_le_exp_mul_mgf ((K : ℝ) * u) hs_pos.le hprod_int
  calc P.real {ω | (K : ℝ) * u ≤ ∑ k : Fin K, Y (ω k)}
      ≤ Real.exp (-s * ((K : ℝ) * u)) *
          ProbabilityTheory.mgf (fun ω : Fin K → E ↦ ∑ k : Fin K, Y (ω k)) P s := hmarkov
    _ ≤ Real.exp (-s * ((K : ℝ) * u)) * Real.exp ((K : ℝ) * A * Real.exp (-R ^ a / 2)) :=
        mul_le_mul_of_nonneg_left hprod_mgf (Real.exp_pos _).le
    _ = Real.exp (-s * ((K : ℝ) * u) + (K : ℝ) * A * Real.exp (-R ^ a / 2)) :=
        (Real.exp_add _ _).symm
    _ = Real.exp (-(1 / 2) * (K : ℝ) * u * R ^ (a - 1) +
          (K : ℝ) * A * Real.exp (-R ^ a / 2)) := by
        dsimp only [s]
        ring_nf

/-- **Large-deviation empirical average norm bound under stretched-exponential moments.** If $\mu$
satisfies $\int_E \exp(\|x\|^a)\,d\mu(x) \le A$ with $a > 1$, then for every $t > 0$ and $K \ge 1$,
$$(\mu^{\otimes K})\Bigl\{\omega \in E^K : t \le \frac{1}{K} \sum_{k < K} \|\omega_k\|\Bigr\}
  \le A^K \exp\Bigl(-\frac{a + 1}{a \cdot 2^a} K t^a\Bigr).$$ -/
theorem measureReal_empirical_mean_norm_ge_le (μ : Measure E) [IsProbabilityMeasure μ]
    {a A t : ℝ} (ha : 1 < a) (hint : Integrable (fun x ↦ Real.exp (‖x‖ ^ a)) μ)
    (hA : ∫ x, Real.exp (‖x‖ ^ a) ∂μ ≤ A) (ht : 0 < t) {K : ℕ} (hK : 1 ≤ K) :
    (Measure.pi fun _ : Fin K ↦ μ).real {ω | t ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖ω k‖} ≤
      A ^ K * Real.exp (-((a + 1) / (a * (2 : ℝ) ^ a)) * (K : ℝ) * t ^ a) := by
  let P : Measure (Fin K → E) := Measure.pi fun _ : Fin K ↦ μ
  let θ : ℝ := (t / 2) ^ (a - 1)
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ht2 : 0 < t / 2 := half_pos ht
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos ht2 (a - 1)
  have hA_nonneg : 0 ≤ A :=
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le).trans hA
  have h1_int : Integrable (fun x ↦ Real.exp (θ * ‖x‖)) μ := by
    refine (hint.const_mul (Real.exp (((a - 1) / a) * (t / 2) ^ a))).mono'
      (continuous_norm.measurable.const_mul θ).exp.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_young_norm_le ha ht x
  have h1_mgf : ∫ x, Real.exp (θ * ‖x‖) ∂μ ≤
      A * Real.exp (((a - 1) / a) * (t / 2) ^ a) := by
    calc ∫ x, Real.exp (θ * ‖x‖) ∂μ
        ≤ ∫ x, Real.exp (((a - 1) / a) * (t / 2) ^ a) * Real.exp (‖x‖ ^ a) ∂μ :=
          integral_mono h1_int (hint.const_mul _) (exp_young_norm_le ha ht)
      _ = Real.exp (((a - 1) / a) * (t / 2) ^ a) * ∫ x, Real.exp (‖x‖ ^ a) ∂μ :=
          integral_const_mul _ _
      _ ≤ Real.exp (((a - 1) / a) * (t / 2) ^ a) * A :=
          mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
      _ = A * Real.exp (((a - 1) / a) * (t / 2) ^ a) := mul_comm _ _
  have hprod_eq : (fun ω : Fin K → E ↦ Real.exp (θ * ∑ k : Fin K, ‖ω k‖)) =
      fun ω : Fin K → E ↦ ∏ k : Fin K, Real.exp (θ * ‖ω k‖) := by
    ext ω
    rw [Finset.mul_sum, Real.exp_sum]
  have hprod_int : Integrable (fun ω : Fin K → E ↦ Real.exp (θ * ∑ k : Fin K, ‖ω k‖)) P := by
    rw [hprod_eq]
    exact Integrable.fintype_prod fun _ ↦ h1_int
  have hprod_mgf : ProbabilityTheory.mgf (fun ω : Fin K → E ↦ ∑ k : Fin K, ‖ω k‖) P θ ≤
      A ^ K * Real.exp ((K : ℝ) * ((a - 1) / a) * (t / 2) ^ a) := by
    rw [ProbabilityTheory.mgf, hprod_eq]
    dsimp only [P]
    rw [integral_fintype_prod_eq_pow (fun x ↦ Real.exp (θ * ‖x‖)), Fintype.card_fin]
    calc (∫ x, Real.exp (θ * ‖x‖) ∂μ) ^ K
        ≤ (A * Real.exp (((a - 1) / a) * (t / 2) ^ a)) ^ K :=
          pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) h1_mgf K
      _ = A ^ K * (Real.exp (((a - 1) / a) * (t / 2) ^ a)) ^ K := mul_pow _ _ _
      _ = A ^ K * Real.exp ((K : ℝ) * (((a - 1) / a) * (t / 2) ^ a)) := by
          rw [← Real.exp_natCast_mul]
      _ = A ^ K * Real.exp ((K : ℝ) * ((a - 1) / a) * (t / 2) ^ a) := by ring_nf
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.zero_lt_of_lt hK)
  have hevent : {ω : Fin K → E | t ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖ω k‖} =
      {ω : Fin K → E | (K : ℝ) * t ≤ ∑ k : Fin K, ‖ω k‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h hK_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at hmul
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hK_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul] at hmul
  have hexp_simpl : -θ * ((K : ℝ) * t) + (K : ℝ) * ((a - 1) / a) * (t / 2) ^ a =
      -((a + 1) / (a * (2 : ℝ) ^ a)) * (K : ℝ) * t ^ a := by
    have hθt : θ * t = 2 * (t / 2) ^ a := by
      have hpow : (t / 2) ^ (a - 1) * (t / 2) = (t / 2) ^ a := by
        conv_rhs => rw [show a = (a - 1) + 1 by ring]
        rw [Real.rpow_add ht2, Real.rpow_one]
      dsimp only [θ]
      linarith
    have ht_div : (t / 2) ^ a = t ^ a / (2 : ℝ) ^ a :=
      Real.div_rpow ht.le zero_le_two a
    calc -θ * ((K : ℝ) * t) + (K : ℝ) * ((a - 1) / a) * (t / 2) ^ a
        = -(K : ℝ) * (θ * t) + (K : ℝ) * ((a - 1) / a) * (t / 2) ^ a := by ring
      _ = -(K : ℝ) * (2 * (t / 2) ^ a) + (K : ℝ) * ((a - 1) / a) * (t / 2) ^ a := by rw [hθt]
      _ = (K : ℝ) * (-(a + 1) / a) * (t / 2) ^ a := by
          field_simp [ha0.ne']
          ring
      _ = (K : ℝ) * (-(a + 1) / a) * (t ^ a / (2 : ℝ) ^ a) := by rw [ht_div]
      _ = -((a + 1) / (a * (2 : ℝ) ^ a)) * (K : ℝ) * t ^ a := by
          field_simp [ha0.ne', (Real.rpow_pos_of_pos zero_lt_two a).ne']
  change P.real {ω | t ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖ω k‖} ≤ _
  rw [hevent]
  have hmarkov := ProbabilityTheory.measure_ge_le_exp_mul_mgf ((K : ℝ) * t) hθ_pos.le hprod_int
  calc P.real {ω | (K : ℝ) * t ≤ ∑ k : Fin K, ‖ω k‖}
      ≤ Real.exp (-θ * ((K : ℝ) * t)) *
          ProbabilityTheory.mgf (fun ω : Fin K → E ↦ ∑ k : Fin K, ‖ω k‖) P θ := hmarkov
    _ ≤ Real.exp (-θ * ((K : ℝ) * t)) *
          (A ^ K * Real.exp ((K : ℝ) * ((a - 1) / a) * (t / 2) ^ a)) :=
        mul_le_mul_of_nonneg_left hprod_mgf (Real.exp_pos _).le
    _ = A ^ K * (Real.exp (-θ * ((K : ℝ) * t)) *
          Real.exp ((K : ℝ) * ((a - 1) / a) * (t / 2) ^ a)) := by ring
    _ = A ^ K * Real.exp (-θ * ((K : ℝ) * t) + (K : ℝ) * ((a - 1) / a) * (t / 2) ^ a) := by
        rw [← Real.exp_add]
    _ = A ^ K * Real.exp (-((a + 1) / (a * (2 : ℝ) ^ a)) * (K : ℝ) * t ^ a) := by
        rw [hexp_simpl]

end StretchedExponential

/-! ### Concrete Tail Witness -/

section Witnesses

/-- Concrete sanity witness on $\mathbb{R}$ equipped with the Dirac mass $\mu = \delta_0$:
for every $0 < K$, the empirical frequency of $[-1, 1]$ on the all-zero sample is $1$, the
stretched-exponential moment $\int \exp(\|x\|^2)\,d\delta_0(x)$ is bounded by $1$, and the
product Hoeffding deviation bound holds at $t = 1 / 2$. -/
theorem concentrated_tail_witness {K : ℕ} (hK : 0 < K) :
    empiricalFreq (Set.Icc (-1 : ℝ) 1) (fun _ : Fin K ↦ (0 : ℝ)) = 1 ∧
      (∫ x : ℝ, Real.exp (‖x‖ ^ (2 : ℝ)) ∂(Measure.dirac (0 : ℝ)) ≤ 1) ∧
      (Measure.pi fun _ : Fin K ↦ Measure.dirac (0 : ℝ)).real
        {ω | (1 / 2 : ℝ) ≤ |empiricalFreq (Set.Icc (-1 : ℝ) 1) ω -
          (Measure.dirac (0 : ℝ)).real (Set.Icc (-1 : ℝ) 1)|} ≤
        2 * Real.exp (-2 * (K : ℝ) * (1 / 2 : ℝ) ^ 2) := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  refine ⟨?_, ?_, ?_⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by simp
    simp [empiricalFreq, hmem, inv_mul_cancel₀ hK']
  · simp
  · exact measureReal_abs_empiricalFreq_sub_ge_le (Measure.dirac (0 : ℝ))
      measurableSet_Icc hK (by norm_num)

end Witnesses

end MeasureTheory
