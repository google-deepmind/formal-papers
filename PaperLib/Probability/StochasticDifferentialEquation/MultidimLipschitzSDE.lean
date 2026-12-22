module

public import PaperLib.Probability.StochasticDifferentialEquation.MultidimMomentEstimate

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Strong Existence and Pathwise Uniqueness for Multidimensional Lipschitz Itô SDEs

Global strong existence and pathwise $L^2$ uniqueness for multidimensional autonomous Itô SDEs on
`EuclideanSpace ℝ (Fin d)` driven by a finite family of filtered continuous Brownian motions
$(B^{(k)})_{k \in \kappa}$, proved via Picard–Lindelöf successive approximations and $L^2$ maximal
estimates following K. Itô, *On a stochastic integral equation* (Proc. Japan Acad. 22, 1946,
32–35), I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus* (2nd ed.,
Springer, 1991, Chapter 5), and X. Mao, *Stochastic Differential Equations and Applications*
(2nd ed., Horwood, 2008, Chapter 2).

## Main declarations
* `ProbabilityTheory.exists_isMultiItoSDESolution_of_lipschitz`
* `ProbabilityTheory.existsUnique_isMultiItoSDESolution_of_lipschitz`
* `ProbabilityTheory.exists_isMultiItoSDESolution_const_of_lipschitz`
* `ProbabilityTheory.exists_family_isMultiItoSDESolution_of_lipschitz`
* `ProbabilityTheory.exists_ornsteinUhlenbeck_isMultiItoSDESolution`
* `ProbabilityTheory.exists_not_indist_isMultiItoSDESolution_without_lipschitz`

## References

* Alberto Lanconelli, Ramiro Scorolli, *A small time approximation for the solution to the Zakai
  Equation*, arXiv:2105.12416 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory
local notation "Euc(" n ")" => EuclideanSpace ℝ (Fin n)

/-! ### 1. Private Euclidean, $L^2$, and Predictable Time-Integral Helpers -/

private lemma cont_ofLp {d : ℕ} (i : Fin d) : Continuous fun v : Euc(d) ↦ v.ofLp i :=
  (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ).continuous

private lemma eq_sum_single {α : Type*} {d : ℕ} (f : α → Euc(d)) :
    f = fun x ↦ ∑ i : Fin d, (f x).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext x j; simp [EuclideanSpace.single, Pi.single_apply]

private lemma norm_sq_eq_sum_sq {d : ℕ} (v : Euc(d)) : ‖v‖ ^ 2 = ∑ i : Fin d, (v.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact sum_congr rfl fun _ _ ↦ by simp [sq_abs]

private lemma memLp_ofLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    {f : α → Euc(d)} (hf : MemLp f 2 μ) (i : Fin d) : MemLp (fun x ↦ (f x).ofLp i) 2 μ :=
  (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ).comp_memLp' hf

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, Real.sqrt (x ^ n) = (Real.sqrt x) ^ n
  | 0 => by simp | m + 1 => by rw [pow_succ, Real.sqrt_mul (pow_nonneg hx m), sqrt_pow_eq hx m,
    pow_succ]

private lemma sum_int_le {α ι : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
    {f : ι → α → ℝ} {w : α → ℝ} {C : ℝ} (hf : ∀ i, Integrable (f i) μ) (hw : Integrable w μ)
    (hle : ∀ x, ∑ i : ι, f i x ≤ C * w x) : ∑ i : ι, ∫ x, f i x ∂μ ≤ C * ∫ x, w x ∂μ := by
  rw [← integral_finsetSum univ fun i _ ↦ hf i, ← integral_const_mul]
  exact integral_mono_ae (integrable_finsetSum univ fun i _ ↦ hf i) (hw.const_mul C)
    (.of_forall hle)

private lemma tendsto_eLp_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : ℕ → α → E} {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0))
    (hle : ∀ m, eLpNorm (f m) 2 μ ≤ u m) : Tendsto (fun m ↦ eLpNorm (f m) 2 μ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ ↦ zero_le) hle

private lemma ae_int_cont {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, (∀ T : ℝ≥0, IntegrableOn (fun s ↦ H s ω) (Ioc 0 T) nnvolume) ∧
      Continuous (fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, H s ω ∂nnvolume) := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ (by filter_upwards
    [((hH.memLp_timeMeasure n).integrable one_le_two).prod_left_ae] with _ hω; simpa only
      [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict, Function.uncurry] using hω :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ H s ω) (Ioc 0 (n : ℝ≥0)) nnvolume)] with ω hω
  have hint (T : ℝ≥0) := let ⟨n, hn⟩ := exists_nat_ge T; (hω n).mono_set (Ioc_subset_Ioc_right hn)
  exact ⟨hint, continuous_integral_Ioc_of_forall_integrable hint⟩

private lemma memLp_int_Ioc_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (t : ℝ≥0) : MemLp (fun ω ↦ ∫ s in Ioc 0 t, H s ω ∂nnvolume) 2 P ∧
      ∫ ω, (∫ s in Ioc 0 t, H s ω ∂nnvolume) ^ 2 ∂P ≤
        (t : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
  have hsq_p : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
    (hH.memLp_timeMeasure t).integrable_sq
  have hsq_i : Integrable (fun ω ↦ ∫ s in Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hsq_p.integral_prod_right
  have hm : AEStronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 t, H s ω ∂nnvolume) P :=
    (((isStronglyPredictable_integral_Ioc hH.isStronglyPredictable).stronglyAdapted t).mono
      (ℱ.le t)).aestronglyMeasurable
  have hae : ∀ᵐ ω ∂P, (∫ s in Ioc 0 t, H s ω ∂nnvolume) ^ 2 ≤
      (t : ℝ) * ∫ s in Ioc 0 t, (H s ω) ^ 2 ∂nnvolume := by
    filter_upwards [hsq_p.prod_left_ae,
      ((hH.memLp_timeMeasure t).integrable one_le_two).prod_left_ae] with ω hsq hm2
    have hn : |∫ s in Ioc 0 t, H s ω ∂nnvolume| ≤ ∫ s in Ioc 0 t, |H s ω| ∂nnvolume := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm fun s ↦ H s ω
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hn 2).trans (sq_setIntegral_Ioc_abs_le
      ((memLp_two_iff_integrable_sq hm2.aestronglyMeasurable).mpr hsq))
  have hsq : Integrable (fun ω ↦ (∫ s in Ioc 0 t, H s ω ∂nnvolume) ^ 2) P :=
    (hsq_i.const_mul (t : ℝ)).mono' (hm.pow 2)
      (hae.mono fun _ hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hsq,
    (integral_mono_ae hsq (hsq_i.const_mul _) hae).trans_eq ?_⟩
  rw [integral_const_mul]; simp only [← timeMeasure_eq_nnvolume_restrict]
  rw [integral_prod_symm _ hsq_p]

private lemma ito_sub {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hB : ∀ k : κ, IsFilteredPreBrownianReal ℱ (B k) P} {X Y : ℝ≥0 → Ω → ℝ} {X₀ Y₀ : Ω → ℝ}
    {a₁ a₂ : ℝ≥0 → Ω → ℝ} {b₁ b₂ : κ → ℝ≥0 → Ω → ℝ} (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (B k · ω))
    (hX : IsMultiItoProcess ℱ B P hB X X₀ a₁ b₁) (hY : IsMultiItoProcess ℱ B P hB Y Y₀ a₂ b₂) :
    IsMultiItoProcess ℱ B P hB (fun t ω ↦ X t ω - Y t ω) (fun ω ↦ X₀ ω - Y₀ ω)
      (fun t ω ↦ a₁ t ω - a₂ t ω) (fun k t ω ↦ b₁ k t ω - b₂ k t ω) := by
  refine isMultiItoProcess_iff.mpr ⟨hX.stronglyMeasurable_init.sub hY.stronglyMeasurable_init,
    hX.memLp_init.sub hY.memLp_init, hX.isStronglyPredictable_X.sub hY.isStronglyPredictable_X,
    (hX.ae_continuous_X.and hY.ae_continuous_X).mono fun _ ⟨hx, hy⟩ ↦ hx.sub hy,
    fun t ↦ (hX.memLp_X t).sub (hY.memLp_X t), hX.brownianIntegrable_drift.sub
    hY.brownianIntegrable_drift, fun k ↦ (hX.brownianIntegrable_diff k).sub
    (hY.brownianIntegrable_diff k), fun t ↦ ?_⟩
  filter_upwards [hX.ae_eq t, hY.ae_eq t,
    ((hX.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two).prod_left_ae,
    ((hY.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two).prod_left_ae,
    ae_all_iff.mpr fun k ↦ ((hB k).itoIntegral_sub_indist (hB_cont k)
      (hX.brownianIntegrable_diff k) (hY.brownianIntegrable_diff k)).ae_eq_eval t]
    with ω hx hy hi₁ hi₂ hib
  simp only [timeMeasure_eq_nnvolume_restrict, Function.uncurry] at hi₁ hi₂
  rw [hx, hy, integral_sub hi₁ hi₂, show ∑ k : κ, (hB k).itoIntegral (fun s ω' ↦ b₁ k s ω' -
      b₂ k s ω') t ω = (∑ k : κ, (hB k).itoIntegral (b₁ k) t ω) - ∑ k : κ, (hB k).itoIntegral
      (b₂ k) t ω by rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ ↦ hib k]; ring

/-! ### 2. Private Picard–Lindelöf Iteration and Vector $L^2$ Convergence -/

section PicardIteration
variable {κ : Type*} [Fintype κ] {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
private def GoodProcess (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → Euc(d)) : Prop :=
  IsStronglyPredictable ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
    (∀ t : ℝ≥0, MemLp (X t) 2 P) ∧ (∀ T : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ C)
section Ops
variable (hB : ∀ k : κ, IsFilteredPreBrownianReal ℱ (B k) P) (b : Euc(d) → Euc(d))
  (σ : Euc(d) → Matrix (Fin d) κ ℝ) (ξ₀ : Ω → Euc(d))
private def picardNext (X : ℝ≥0 → Ω → Euc(d)) (t : ℝ≥0) (ω : Ω) : Euc(d) :=
  WithLp.toLp 2 fun i ↦ (ξ₀ ω).ofLp i + (∫ s in Ioc 0 t, (b (X s ω)).ofLp i ∂nnvolume) +
    ∑ k : κ, (hB k).itoIntegral (fun s ω' ↦ σ (X s ω') i k) t ω

private def picardIter : ℕ → ℝ≥0 → Ω → Euc(d)
  | 0 => fun _ ω ↦ ξ₀ ω | n + 1 => picardNext hB b σ ξ₀ (picardIter n)

private def picardDiff (n : ℕ) (t : ℝ≥0) (ω : Ω) : Euc(d) :=
  picardIter hB b σ ξ₀ (n + 1) t ω - picardIter hB b σ ξ₀ n t ω

private def picardLimit (t : ℝ≥0) (ω : Ω) : Euc(d) :=
  WithLp.toLp 2 fun i ↦ limUnder atTop fun n ↦ (picardIter hB b σ ξ₀ n t ω).ofLp i

private lemma iter_eq_sum (m : ℕ) (t : ℝ≥0) (ω : Ω) :
    picardIter hB b σ ξ₀ m t ω = ξ₀ ω + ∑ n ∈ range m, picardDiff hB b σ ξ₀ n t ω := by
  induction m with
  | zero => simp [picardIter]
  | succ m' ih => rw [sum_range_succ, ← add_assoc, ← ih]; simp [picardDiff, picardIter]
end Ops
private def coordSupSq (Z : ℝ≥0 → Ω → Euc(d)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin d, (sSup ((fun s ↦ |(Z s ω).ofLp i|) '' Icc 0 t)) ^ 2

private lemma norm_sq_le_supSq {Z : ℝ≥0 → Ω → Euc(d)} {t s : ℝ≥0} {ω : Ω}
    (hcont : Continuous (fun u ↦ Z u ω)) (hs : s ∈ Icc 0 t) : ‖Z s ω‖ ^ 2 ≤ coordSupSq Z t ω := by
  rw [norm_sq_eq_sum_sq]; refine sum_le_sum fun i _ ↦ ?_; rw [← sq_abs ((Z s ω).ofLp i)]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (le_csSup (isCompact_Icc.image ((cont_ofLp i).comp hcont).abs).bddAbove ⟨s, hs, rfl⟩) 2

private lemma bi_comp_gp [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → Euc(d)} (hX : GoodProcess ℱ P X)
    {g : Euc(d) → ℝ} {L : ℝ} (hg : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) :
    BrownianIntegrable ℱ P (fun t ω ↦ g (X t ω)) := by
  have hgc : Continuous g := (LipschitzWith.of_dist_le' (K := L) fun x y ↦ by
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hg x y).continuous
  have hpred : IsStronglyPredictable ℱ (fun t ω ↦ g (X t ω)) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact hgc.comp_stronglyMeasurable hX.1
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨C, _, hC⟩ := hX.2.2.2 T
  have hm : AEStronglyMeasurable (Function.uncurry fun t ω ↦ g (X t ω))
      ((timeMeasure T).prod P) := (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod (fun p ↦ ‖(Function.uncurry fun t ω ↦ g (X t ω)) p ^ 2‖ₑ)
    (hm.pow 2).eNorm]
  refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (2 * (g 0) ^ 2 + 2 * L ^ 2 * C))
    ?_).trans_lt (by
      rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  rw [timeMeasure_eq_nnvolume_restrict]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hsq (x : Euc(d)) : (g x) ^ 2 ≤ 2 * (g 0) ^ 2 + 2 * L ^ 2 * ‖x‖ ^ 2 := by
    have h1 := hg x 0; rw [sub_zero] at h1
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_sub_abs_le_abs_sub (g x) (g 0)] :
      |g x| ≤ |g 0| + L * ‖x‖) 2, sq_abs (g x), sq_abs (g 0), sq_nonneg (|g 0| - L * ‖x‖)]
  have hni := (memLp_two_iff_integrable_sq_norm (hX.2.2.1 t).aestronglyMeasurable).mp (hX.2.2.1 t)
  have hdom : Integrable (fun ω ↦ 2 * (g 0) ^ 2 + 2 * L ^ 2 * ‖X t ω‖ ^ 2) P :=
    (integrable_const _).add (hni.const_mul _)
  have hi : Integrable (fun ω ↦ (g (X t ω)) ^ 2) P := hdom.mono' ((hgc.comp_aestronglyMeasurable
    (hX.2.2.1 t).aestronglyMeasurable).pow 2) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq (X t ω))
  simpa only [Function.uncurry, Real.eNorm_eq_ofReal (sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ sq_nonneg _)] using
    ENNReal.ofReal_le_ofReal ((integral_mono_ae hi hdom (.of_forall fun ω ↦ hsq _)).trans (by
      rw [integral_add (integrable_const _) (hni.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul]; gcongr; exact hC t ht.2))

section WithLipschitzData
variable [IsProbabilityMeasure P] (hB : ∀ k : κ, IsFilteredPreBrownianReal ℱ (B k) P)
  (hB_cont : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) {b : Euc(d) → Euc(d)}
  {σ : Euc(d) → Matrix (Fin d) κ ℝ} {L : ℝ}
  (hlip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖ ∧ ∀ i k, |σ x i k - σ y i k| ≤ L * ‖x - y‖)
  {ξ₀ : Ω → Euc(d)} (hξ₀_meas : StronglyMeasurable[ℱ 0] ξ₀) (hξ₀_lp : MemLp ξ₀ 2 P)
include hB_cont hlip hξ₀_meas hξ₀_lp

private lemma ito_picardNext {X : ℝ≥0 → Ω → Euc(d)} (hX : GoodProcess ℱ P X) (i : Fin d) :
    IsMultiItoProcess ℱ B P hB (fun t ω ↦ (picardNext hB b σ ξ₀ X t ω).ofLp i)
      (fun ω ↦ (ξ₀ ω).ofLp i) (fun t ω ↦ (b (X t ω)).ofLp i) (fun k t ω ↦ σ (X t ω) i k) := by
  have hbi_b := bi_comp_gp hX fun x y ↦ (PiLp.norm_apply_le (b x - b y) i).trans (hlip x y).1
  have hbi_σ (k : κ) := bi_comp_gp hX fun x y ↦ (hlip x y).2 i k
  have hinit_m : StronglyMeasurable[ℱ 0] (fun ω ↦ (ξ₀ ω).ofLp i) := by
    let _ : MeasurableSpace Ω := ℱ 0; exact (cont_ofLp i).comp_stronglyMeasurable hξ₀_meas
  refine isMultiItoProcess_iff.mpr ⟨hinit_m, memLp_ofLp hξ₀_lp i,
    ((StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ hinit_m.mono (ℱ.mono zero_le))
      (fun _ ↦ continuous_const)).add (isStronglyPredictable_integral_Ioc
        hbi_b.isStronglyPredictable)).add (by
          change StronglyMeasurable[ℱ.predictable] _; let _ : MeasurableSpace (ℝ≥0 × Ω) :=
            ℱ.predictable; exact stronglyMeasurable_fun_sum univ fun k _ ↦
            (hB k).isStronglyPredictable_itoIntegral (hB_cont k) (hbi_σ k)),
    ((ae_int_cont hbi_b).and (ae_all_iff.mpr fun k ↦ (hB k).ae_continuous_itoIntegral (hB_cont k)
      (hbi_σ k))).mono (fun _ ⟨hb, hσ⟩ ↦ (continuous_const.add hb.2).add
        (continuous_finsetSum univ fun k _ ↦ hσ k)),
    fun t ↦ ((memLp_ofLp hξ₀_lp i).add (memLp_int_Ioc_le hbi_b t).1).add
      (memLp_finsetSum univ fun k _ ↦ (hB k).memLp_itoIntegral (hB_cont k) (hbi_σ k) t),
    hbi_b, hbi_σ, fun _ ↦ EventuallyEq.rfl⟩

private lemma gp_iter (n : ℕ) : GoodProcess ℱ P (picardIter hB b σ ξ₀ n) := by
  induction n with
  | zero => exact ⟨StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ hξ₀_meas.mono (ℱ.mono zero_le)) (fun _ ↦ continuous_const), .of_forall fun _ ↦
        continuous_const, fun _ ↦ hξ₀_lp, fun _ ↦ ⟨∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P,
        integral_nonneg fun _ ↦ sq_nonneg _, fun _ _ ↦ le_rfl⟩⟩
  | succ m ih =>
    let Y := picardNext hB b σ ξ₀ (picardIter hB b σ ξ₀ m)
    have hp (i : Fin d) := ito_picardNext hB hB_cont hlip hξ₀_meas hξ₀_lp ih i
    refine ⟨?_, (ae_all_iff.mpr fun i : Fin d ↦ (hp i).ae_continuous_X).mono fun ω hω ↦ ?_,
      fun t ↦ ?_, fun T ↦ ?_⟩
    · change StronglyMeasurable[ℱ.predictable] (Function.uncurry Y)
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; rw [eq_sum_single (Function.uncurry Y)]
      exact stronglyMeasurable_fun_sum univ fun i _ ↦
        (hp i).isStronglyPredictable_X.smul_const (EuclideanSpace.single i 1)
    · change Continuous fun t ↦ Y t ω; rw [eq_sum_single (fun t ↦ Y t ω)]
      exact continuous_finsetSum univ fun i _ ↦ (hω i).smul continuous_const
    · change MemLp (Y t) 2 P; rw [eq_sum_single (Y t)]
      exact memLp_finsetSum univ fun i _ ↦ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (EuclideanSpace.single i 1)).comp_memLp' ((hp i).memLp_X t)
    · refine ⟨_, sum_nonneg (s := univ) fun i _ ↦ (integral_nonneg fun _ ↦ sq_nonneg _).trans
          ((hp i).integral_sq_le_of_le hB_cont (zero_le : 0 ≤ T)), fun t ht ↦ ?_⟩
      simp_rw [norm_sq_eq_sum_sq]; exact (integral_finsetSum univ fun i _ ↦
        ((hp i).memLp_X t).integrable_sq).trans_le
          (sum_le_sum fun i _ ↦ (hp i).integral_sq_le_of_le hB_cont ht)

private lemma diff_fac_bound (T : ℝ≥0) : ∃ C_T K_T : ℝ, 0 ≤ C_T ∧ 0 ≤ K_T ∧ ∀ n : ℕ, ∀ t ≤ T,
      (∀ i : Fin d, MemLp (fun ω ↦
        sSup ((fun s ↦ |(picardDiff hB b σ ξ₀ n s ω).ofLp i|) '' Icc 0 t)) 2 P) ∧
      ∫ ω, coordSupSq (picardDiff hB b σ ξ₀ n) t ω ∂P ≤
        C_T * (K_T * (t : ℝ)) ^ n / (n.factorial : ℝ) := by
  let X := picardIter hB b σ ξ₀; let Δ := picardDiff hB b σ ξ₀
  let C₀ := ∫ ω, coordSupSq (Δ 0) T ω ∂P; have hgp := gp_iter hB hB_cont hlip hξ₀_meas hξ₀_lp
  have hp_Δ0 (i : Fin d) : IsMultiItoProcess ℱ B P hB (fun t ω ↦ (Δ 0 t ω).ofLp i) (fun _ ↦ 0)
      (fun t ω ↦ (b (X 0 t ω)).ofLp i) (fun k t ω ↦ σ (X 0 t ω) i k) := by
    rw [show (fun t ω ↦ (Δ 0 t ω).ofLp i) = fun t ω ↦ (picardNext hB b σ 0 (X 0) t ω).ofLp i by
        ext t ω; simp only [Δ, X, picardDiff, picardIter, picardNext, PiLp.sub_apply,
          WithLp.ofLp_toLp, Pi.zero_apply, PiLp.zero_apply]; ring,
      show (fun _ : Ω ↦ (0 : ℝ)) = fun ω ↦ ((0 : Ω → Euc(d)) ω).ofLp i by ext; simp]
    exact ito_picardNext hB hB_cont hlip stronglyMeasurable_zero MemLp.zero (hgp 0) i
  have hp_Δs (m : ℕ) (i : Fin d) : IsMultiItoProcess ℱ B P hB (fun t ω ↦ (Δ (m + 1) t ω).ofLp i)
      (fun _ ↦ 0) (fun t ω ↦ (b (X (m + 1) t ω)).ofLp i - (b (X m t ω)).ofLp i)
      (fun k t ω ↦ σ (X (m + 1) t ω) i k - σ (X m t ω) i k) := by
    simpa only [Δ, X, picardDiff, picardIter, PiLp.sub_apply, sub_self] using ito_sub hB_cont
      (ito_picardNext hB hB_cont hlip hξ₀_meas hξ₀_lp (hgp (m + 1)) i)
      (ito_picardNext hB hB_cont hlip hξ₀_meas hξ₀_lp (hgp m) i)
  set K_T : ℝ := (3 * (T : ℝ) + 12 * (d : ℝ) * (Fintype.card κ : ℝ) ^ 2) * L ^ 2
  refine ⟨C₀, K_T, integral_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _,
    by positivity, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro t ht; have hlp (i : Fin d) := (hp_Δ0 i).memLp_sSup_abs_Icc hB_cont t; refine ⟨hlp, ?_⟩
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact integral_mono_ae (integrable_finsetSum univ fun i _ ↦ (hlp i).integrable_sq)
      (integrable_finsetSum univ fun i _ ↦ ((hp_Δ0 i).memLp_sSup_abs_Icc hB_cont T).integrable_sq)
      ((ae_all_iff.mpr fun i : Fin d ↦ (hp_Δ0 i).ae_continuous_X).mono fun ω hω ↦
        sum_le_sum fun i _ ↦ pow_le_pow_left₀ ((abs_nonneg _).trans (le_csSup (isCompact_Icc.image
          (hω i).abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)) (csSup_le_csSup (isCompact_Icc.image
          (hω i).abs).bddAbove ⟨|(Δ 0 0 ω).ofLp i|, 0, ⟨le_rfl, zero_le⟩, rfl⟩
          (image_mono (Icc_subset_Icc_right ht))) 2)
  | succ m ih =>
    intro t ht; have hlp_t (i : Fin d) := (hp_Δs m i).memLp_sSup_abs_Icc hB_cont t
    let μ := (timeMeasure t).prod P
    have hΔm_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖Δ m p.1 p.2‖ ^ 2) μ := by
      refine (integrable_finsetSum univ fun (i : Fin d) _ ↦ ?_).congr
        (.of_forall fun p ↦ (norm_sq_eq_sum_sq (Δ m p.1 p.2)).symm)
      cases m with
      | zero => exact ((hp_Δ0 i).memLp_timeMeasure hB_cont t).integrable_sq
      | succ m' => exact ((hp_Δs m' i).memLp_timeMeasure hB_cont t).integrable_sq
    have hstep_le : ∫ ω, coordSupSq (Δ (m + 1)) t ω ∂P ≤ K_T * ∫ p, ‖Δ m p.1 p.2‖ ^ 2 ∂μ := by
      have htot := (integral_finsetSum univ fun i _ ↦ (hlp_t i).integrable_sq).trans_le
        (sum_le_sum (s := univ) fun (i : Fin d) _ ↦ by simpa only [zero_pow two_ne_zero,
          integral_zero, mul_zero, zero_add] using (hp_Δs m i).integral_sq_sSup_abs_le hB_cont t)
      simp only [sum_add_distrib, ← mul_sum] at htot
      have hda := sum_int_le (μ := μ) (C := L ^ 2) (f := fun i p ↦
          ((b (X (m + 1) p.1 p.2)).ofLp i - (b (X m p.1 p.2)).ofLp i) ^ 2)
        (fun i ↦ ((hp_Δs m i).brownianIntegrable_drift.memLp_timeMeasure t).integrable_sq)
        hΔm_int fun p ↦ by
          rw [show ∑ i : Fin d, ((b (X (m + 1) p.1 p.2)).ofLp i - (b (X m p.1 p.2)).ofLp i) ^ 2
            = ‖b (X (m + 1) p.1 p.2) - b (X m p.1 p.2)‖ ^ 2 by rw [norm_sq_eq_sum_sq]; rfl,
            ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hlip _ _).1 2
      have hdg := sum_int_le (μ := μ) (C := (d : ℝ) * (Fintype.card κ : ℝ) * L ^ 2)
        (f := fun (q : Fin d × κ) p ↦ (σ (X (m + 1) p.1 p.2) q.1 q.2 -
          σ (X m p.1 p.2) q.1 q.2) ^ 2) (fun q ↦
        (((hp_Δs m q.1).brownianIntegrable_diff q.2).memLp_timeMeasure t).integrable_sq)
        hΔm_int fun p ↦ (sum_le_sum (s := univ) (g := fun _ ↦ L ^ 2 * ‖Δ m p.1 p.2‖ ^ 2)
          fun q _ ↦ by
            rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
              ((hlip _ _).2 q.1 q.2) 2).trans_eq (by simp only [sum_const, card_univ,
          Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul]; ring)
      rw [Fintype.sum_prod_type] at hdg
      have hda_nn : 0 ≤ ∑ i : Fin d, ∫ p, ((b (X (m + 1) p.1 p.2)).ofLp i -
          (b (X m p.1 p.2)).ofLp i) ^ 2 ∂μ := sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
        sq_nonneg _
      dsimp only [coordSupSq, μ, K_T] at htot hda hdg hda_nn ⊢
      nlinarith [mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) hda_nn, T.coe_nonneg,
        (Nat.cast_nonneg (Fintype.card κ) : (0 : ℝ) ≤ Fintype.card κ)]
    have hprod_le : ∫ p, ‖Δ m p.1 p.2‖ ^ 2 ∂μ ≤
        C₀ * K_T ^ m * ((t : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) / (m.factorial : ℝ) := by
      rw [integral_prod _ hΔm_int]
      have hdom : Integrable (fun s : ℝ≥0 ↦ C₀ * (K_T * (s : ℝ)) ^ m / (m.factorial : ℝ))
          (timeMeasure t) := by
        rw [timeMeasure_eq_nnvolume_restrict]
        refine (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      refine (integral_mono_ae hΔm_int.integral_prod_left hdom ?_).trans_eq ?_
      · rw [timeMeasure_eq_nnvolume_restrict]; filter_upwards [ae_restrict_mem measurableSet_Ioc]
          with s hs
        have hlp_s : MemLp (Δ m s) 2 P := ((hgp (m + 1)).2.2.1 s).sub ((hgp m).2.2.1 s)
        exact (integral_mono_ae ((memLp_two_iff_integrable_sq_norm hlp_s.aestronglyMeasurable).mp
          hlp_s) (integrable_finsetSum univ fun i _ ↦ ((ih s (hs.2.trans ht)).1 i).integrable_sq)
          (((hgp (m + 1)).2.1.and (hgp m).2.1).mono fun _ ⟨h1, h2⟩ ↦ norm_sq_le_supSq
            (h1.sub h2) ⟨zero_le, le_rfl⟩)).trans (ih s (hs.2.trans ht)).2
      · rw [show ∫ s, (C₀ * (K_T * (s : ℝ)) ^ m / (m.factorial : ℝ)) ∂(timeMeasure t) = (C₀ *
              K_T ^ m / (m.factorial : ℝ)) * ∫ s in Ioc 0 t, (s : ℝ) ^ m ∂nnvolume by
            rw [← integral_const_mul]; simp only [timeMeasure_eq_nnvolume_restrict]
            exact integral_congr_ae (.of_forall fun s ↦ by dsimp only; rw [mul_pow]; ring),
          setIntegral_Ioc_coe_pow_nnvolume t m]; ring
    refine ⟨hlp_t, (hstep_le.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))).trans_eq
      ?_⟩
    rw [Nat.factorial_succ, Nat.cast_mul, mul_pow K_T (t : ℝ) (m + 1), pow_succ' K_T m]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp

private lemma ae_unif_iter (T : ℝ≥0) : ∀ᵐ ω ∂P, TendstoUniformlyOn (fun m t ↦
    picardIter hB b σ ξ₀ m t ω) (fun t ↦ picardLimit hB b σ ξ₀ t ω) atTop (Icc 0 T) := by
  let X := picardIter hB b σ ξ₀; let Δ := picardDiff hB b σ ξ₀
  let S (n : ℕ) (ω : Ω) : ℝ := Real.sqrt (coordSupSq (Δ n) T ω)
  have hgp := gp_iter hB hB_cont hlip hξ₀_meas hξ₀_lp
  obtain ⟨C_T, K_T, hCT_nn, _, hfac⟩ := diff_fac_bound hB hB_cont hlip hξ₀_meas hξ₀_lp T
  have hS_lp (n : ℕ) : MemLp (S n) 2 P :=
    have hsq := integrable_finsetSum univ fun i _ ↦ ((hfac n T le_rfl).1 i).integrable_sq
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hsq.aestronglyMeasurable)).mpr (hsq.congr (.of_forall fun _ ↦
        (Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)).symm))
  have hL1_le (n : ℕ) : ∫ ω, S n ω ∂P ≤
      Real.sqrt C_T * ((Real.sqrt (K_T * (T : ℝ))) ^ n / Real.sqrt (n.factorial : ℝ)) := by
    have hv := variance_nonneg (S n) P; rw [variance_eq_sub (hS_lp n), sub_nonneg] at hv
    have hcs := Real.sqrt_le_sqrt (hv.trans_eq (integral_congr_ae (.of_forall fun _ ↦
      Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _))))
    rw [Real.sqrt_sq (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)] at hcs
    refine hcs.trans ((Real.sqrt_le_sqrt (hfac n T le_rfl).2).trans_eq ?_)
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hCT_nn, sqrt_pow_eq (by positivity)]; ring
  have hlt_top : ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (S n ω) ∂P < ∞ := by
    rw [lintegral_tsum fun n ↦ (hS_lp n).aestronglyMeasurable.aemeasurable.ennreal_ofReal,
      show (fun n ↦ ∫⁻ ω, ENNReal.ofReal (S n ω) ∂P) = fun n ↦ ENNReal.ofReal (∫ ω, S n ω ∂P) from
        funext fun n ↦ (ofReal_integral_eq_lintegral_ofReal ((hS_lp n).integrable one_le_two)
          (.of_forall fun _ ↦ Real.sqrt_nonneg _)).symm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ Real.sqrt_nonneg _)
        (.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ Real.sqrt_nonneg _) hL1_le
          ((summable_pow_div_sqrt_factorial (Real.sqrt_nonneg _)).mul_left _))]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ (hgp n).2.1, ae_lt_top' (AEMeasurable.tsum fun n ↦
    (hS_lp n).aestronglyMeasurable.aemeasurable.ennreal_ofReal) hlt_top.ne] with ω hcont hω
  have hsum : Summable (fun n ↦ S n ω) := summable_of_sum_le (fun _ ↦ Real.sqrt_nonneg _)
    (c := (∑' n : ℕ, ENNReal.ofReal (S n ω)).toReal) fun s ↦ by
      rw [← ENNReal.toReal_ofReal (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _]
      exact ENNReal.toReal_mono hω.ne (sum_le_tsum s)
  have htu : TendstoUniformlyOn (fun m t ↦ ξ₀ ω + ∑ n ∈ range m, Δ n t ω)
      (fun t ↦ ξ₀ ω + ∑' n : ℕ, Δ n t ω) atTop (Icc 0 T) := by
    simpa only [Metric.tendstoUniformlyOn_iff, dist_add_left] using
      Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum_nat hsum fun n t ht ↦
        (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
          (Real.sqrt_le_sqrt (norm_sq_le_supSq ((hcont (n + 1)).sub (hcont n)) ht)))
  rw [show (fun m t ↦ ξ₀ ω + ∑ n ∈ range m, Δ n t ω) = fun m t ↦ X m t ω by ext m t i; exact
    (congrArg (fun v : Euc(d) ↦ v.ofLp i) (iter_eq_sum hB b σ ξ₀ m t ω)).symm] at htu
  exact htu.congr_right fun t ht ↦ by ext i; exact (((cont_ofLp i).tendsto _).comp
    (htu.tendsto_at ht)).limUnder_eq.symm

private lemma picardLimit_props : GoodProcess ℱ P (picardLimit hB b σ ξ₀) ∧
    (∀ t : ℝ≥0, Tendsto (fun m ↦ eLpNorm (fun ω ↦ picardIter hB b σ ξ₀ m t ω -
      picardLimit hB b σ ξ₀ t ω) 2 P) atTop (𝓝 0)) ∧
    (∀ T : ℝ≥0, Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ picardIter hB b σ ξ₀ m p.1 p.2 -
      picardLimit hB b σ ξ₀ p.1 p.2) 2 ((timeMeasure T).prod P)) atTop (𝓝 0)) := by
  let X := picardIter hB b σ ξ₀; let Δ := picardDiff hB b σ ξ₀; let ξ := picardLimit hB b σ ξ₀
  have hgp := gp_iter hB hB_cont hlip hξ₀_meas hξ₀_lp
  have hξ_pred : IsStronglyPredictable ℱ ξ := by
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry ξ)
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; rw [eq_sum_single (Function.uncurry ξ)]
    exact stronglyMeasurable_fun_sum univ fun i _ ↦ (StronglyMeasurable.limUnder fun n ↦
      (cont_ofLp i).comp_stronglyMeasurable (hgp n).1).smul_const (EuclideanSpace.single i 1)
  have hξ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ ξ t ω) := by
    filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ (hgp n).2.1, ae_all_iff.mpr fun k : ℕ ↦
      ae_unif_iter hB hB_cont hlip hξ₀_meas hξ₀_lp (k : ℝ≥0)] with ω hc hu
    rw [continuous_iff_continuousAt]; intro t₀; obtain ⟨k, hk⟩ := exists_nat_gt t₀
    have hco := (hu k).continuousOn (.of_forall fun m ↦ (hc m).continuousOn)
    rw [show Icc (0 : ℝ≥0) (k : ℝ≥0) = Iic (k : ℝ≥0) by ext; simp] at hco
    exact hco.continuousAt (Iic_mem_nhds hk)
  have hL2_T (T : ℝ≥0) : (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, MemLp (ξ t) 2 P ∧ ∫ ω, ‖ξ t ω‖ ^ 2 ∂P ≤ C) ∧
      (∀ t ≤ T, Tendsto (fun m ↦ eLpNorm (fun ω ↦ X m t ω - ξ t ω) 2 P) atTop (𝓝 0)) ∧
      Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ X m p.1 p.2 - ξ p.1 p.2) 2
        ((timeMeasure T).prod P)) atTop (𝓝 0) := by
    obtain ⟨C_T, K_T, hCT_nn, hKT_nn, hfac⟩ := diff_fac_bound hB hB_cont hlip hξ₀_meas hξ₀_lp T
    let f (n : ℕ) :=
      Real.sqrt C_T * ((Real.sqrt (K_T * (T : ℝ))) ^ n / Real.sqrt (n.factorial : ℝ))
    have hsum_f : Summable f := (summable_pow_div_sqrt_factorial (Real.sqrt_nonneg _)).mul_left _
    let R (m : ℕ) : ℝ := ∑' n : ℕ, f (n + m)
    have hterm_eLp (n : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
        eLpNorm (Δ n t) 2 P ≤ ENNReal.ofReal (f n) := by
      have hΔ_lp : MemLp (Δ n t) 2 P := (hgp (n + 1)).2.2.1 t |>.sub ((hgp n).2.2.1 t)
      have hmono : (K_T * (t : ℝ)) ^ n ≤ (K_T * (T : ℝ)) ^ n := pow_le_pow_left₀ (mul_nonneg
        hKT_nn t.coe_nonneg) (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hKT_nn) n
      have hsq_le : ∫ ω, ‖Δ n t ω‖ ^ 2 ∂P ≤ C_T * (K_T * (T : ℝ)) ^ n / (n.factorial : ℝ) :=
        (integral_mono_ae ((memLp_two_iff_integrable_sq_norm hΔ_lp.aestronglyMeasurable).mp hΔ_lp)
          (integrable_finsetSum univ fun i _ ↦ ((hfac n t ht).1 i).integrable_sq)
          (((hgp (n + 1)).2.1.and (hgp n).2.1).mono fun _ ⟨h1, h2⟩ ↦ norm_sq_le_supSq
            (h1.sub h2) ⟨zero_le, le_rfl⟩)).trans ((hfac n t ht).2.trans (by gcongr))
      rw [← ENNReal.ofReal_toReal hΔ_lp.eLpNorm_ne_top, ← eLpNorm_norm _
        hΔ_lp.aestronglyMeasurable, eLpNorm_two_toReal_eq_sqrt hΔ_lp.norm]
      refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt hsq_le).trans_eq ?_)
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hCT_nn, sqrt_pow_eq (by positivity)]
      dsimp only [f]; ring
    have htail_eLp (m : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
        eLpNorm (fun ω ↦ X m t ω - ξ t ω) 2 P ≤ ENNReal.ofReal (R m) := by
      have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun M ↦ X m t ω - X (m + M) t ω) atTop
          (𝓝 (X m t ω - ξ t ω)) := by
        filter_upwards [ae_unif_iter hB hB_cont hlip hξ₀_meas hξ₀_lp T] with ω hω
        exact tendsto_const_nhds.sub ((hω.tendsto_at ⟨zero_le, ht⟩).comp
          (by simpa only [add_comm] using tendsto_add_atTop_nat m))
      have hdiff_le (M : ℕ) :
          eLpNorm (fun ω ↦ X m t ω - X (m + M) t ω) 2 P ≤ ENNReal.ofReal (R m) := by
        rw [show (fun ω ↦ X m t ω - X (m + M) t ω) = -(∑ n ∈ range M, fun ω ↦ Δ (m + n) t ω) by
          ext ω; dsimp only [X, Δ]; rw [iter_eq_sum, iter_eq_sum, sum_range_add]
          simp only [Pi.neg_apply, Finset.sum_apply]; abel_nf, eLpNorm_neg]
        refine (eLpNorm_sum_le one_le_two).trans ((sum_le_sum fun n _ ↦ hterm_eLp (m + n)
          ht).trans ?_)
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        refine ENNReal.ofReal_le_ofReal ?_; dsimp only [R]; simp_rw [add_comm m]
        exact Summable.sum_le_tsum (range M) (fun _ _ ↦ by positivity)
          ((summable_nat_add_iff m).mpr hsum_f)
      exact (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun M ↦ ((hgp m).2.2.1 t |>.sub
        ((hgp (m + M)).2.2.1 t)).aestronglyMeasurable) _ (((hgp m).2.2.1
          t).aestronglyMeasurable.sub (((hξ_pred.stronglyAdapted t).mono
          (ℱ.le t)).aestronglyMeasurable)) hae_lim).trans
        (liminf_le_of_frequently_le' (Eventually.frequently (.of_forall hdiff_le)))
    have htail_zero : Tendsto R atTop (𝓝 0) := by
      rw [show R = fun m ↦ (∑' n : ℕ, f n) - ∑ n ∈ range m, f n from funext fun m ↦ by
        dsimp only [R]; linarith [Summable.sum_add_tsum_nat_add m hsum_f]]
      simpa only [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ, f n)).sub
        hsum_f.hasSum.tendsto_sum_nat
    have hmem_t (t : ℝ≥0) (ht : t ≤ T) : MemLp (ξ t) 2 P ∧
        ∫ ω, ‖ξ t ω‖ ^ 2 ∂P ≤ ((eLpNorm ξ₀ 2 P).toReal + R 0) ^ 2 := by
      have h0 := htail_eLp 0 ht; dsimp only [X, picardIter] at h0
      have hrew : ξ t = ξ₀ - fun ω ↦ ξ₀ ω - ξ t ω := by ext; simp
      have hmem : MemLp (ξ t) 2 P := by
        rw [hrew]
        exact hξ₀_lp.sub <|
          memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (h0.trans_lt ENNReal.ofReal_lt_top)
      refine ⟨hmem, ?_⟩
      have hsqrt_le : Real.sqrt (∫ ω, ‖ξ t ω‖ ^ 2 ∂P) ≤ (eLpNorm ξ₀ 2 P).toReal + R 0 := by
        rw [← eLpNorm_two_toReal_eq_sqrt hmem.norm, eLpNorm_norm _ hmem.aestronglyMeasurable]
        have hle := (eLpNorm_sub_le one_le_two (f := ξ₀) (g := fun ω ↦ ξ₀ ω - ξ t ω)
          (μ := P)).trans (add_le_add_right h0 _)
        rw [← hrew] at hle
        exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hξ₀_lp.eLpNorm_ne_top,
          ENNReal.ofReal_ne_top⟩) hle).trans_eq (by rw [ENNReal.toReal_add hξ₀_lp.eLpNorm_ne_top
            ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)])
      rw [← Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    refine ⟨⟨((eLpNorm ξ₀ 2 P).toReal + R 0) ^ 2, sq_nonneg _, hmem_t⟩, fun t ht ↦
      tendsto_eLp_le (u := fun m ↦ ENNReal.ofReal (R m))
        (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal htail_zero) fun m ↦ htail_eLp m ht,
      tendsto_eLp_le (u := fun m ↦ ENNReal.ofReal (Real.sqrt (T : ℝ) * R m))
        (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal (by
          simpa only [mul_zero] using htail_zero.const_mul (Real.sqrt (T : ℝ)))) fun m ↦ ?_⟩
    have hsm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ X m p.1 p.2 - ξ p.1 p.2)
        ((timeMeasure T).prod P) := (((hgp m).1.sub hξ_pred).mono
          ℱ.predictable_le_prod).aestronglyMeasurable
    rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hsm]
    refine (eLpNorm_mono_eNorm_ae hsm.eLpNorm_prod_right (g := fun _ : ℝ≥0 ↦ ENNReal.ofReal (R m))
      ?_).trans_eq ?_
    · rw [timeMeasure_eq_nnvolume_restrict]; filter_upwards [ae_restrict_mem measurableSet_Ioc]
        with s hs; simpa only [eNorm_eq_self] using htail_eLp m hs.2
    · rw [eLpNorm_const' (ENNReal.ofReal (R m)) two_ne_zero ENNReal.ofNat_ne_top, eNorm_eq_self,
        timeMeasure_univ, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg T.coe_nonneg (by positivity),
        ← ENNReal.ofReal_mul (tsum_nonneg fun _ ↦ by positivity), one_div, mul_comm (R m)]
  exact ⟨⟨hξ_pred, hξ_cont, fun t ↦ ((hL2_T t).1.choose_spec.2 t le_rfl).1,
    fun T ↦ let ⟨C, hC0, hC⟩ := (hL2_T T).1; ⟨C, hC0, fun t ht ↦ (hC t ht).2⟩⟩,
    fun t ↦ (hL2_T t).2.1 t le_rfl, fun T ↦ (hL2_T T).2.2⟩
end WithLipschitzData
end PicardIteration

/-! ### 3. Global Strong Existence, Pathwise Uniqueness, and Spatial Families -/

/-- **Global strong existence for multidimensional Lipschitz Itô SDEs**: on any filtered
probability space carrying continuous filtered pre-Brownian motions `(B k)_{k : κ}`, if the drift
`b` and dispersion matrix `σ` are globally Lipschitz and `ξ₀ ∈ L²(ℱ₀, P)`, there exists a global
strong solution `ξ` satisfying `IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ`. -/
theorem exists_isMultiItoSDESolution_of_lipschitz {κ : Type*} [Fintype κ] {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (B : κ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hB : ∀ k : κ, IsFilteredPreBrownianReal ℱ (B k) P)
    (hB_cont : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) κ ℝ)
    (hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖b x - b y‖ ≤ L * ‖x - y‖ ∧ ∀ i : Fin d, ∀ k : κ, |σ x i k - σ y i k| ≤ L * ‖x - y‖)
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin d)) (hξ₀_meas : StronglyMeasurable[ℱ 0] ξ₀)
    (hξ₀_lp : MemLp ξ₀ 2 P) :
    ∃ ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ := by
  obtain ⟨L, _, hlip_le⟩ := hlip
  let X := picardIter hB b σ ξ₀; let ξ := picardLimit hB b σ ξ₀
  have hgp (n : ℕ) := gp_iter hB hB_cont hlip_le hξ₀_meas hξ₀_lp n
  obtain ⟨hξ_gp, htend_pt, htend_prod⟩ := picardLimit_props hB hB_cont hlip_le hξ₀_meas hξ₀_lp
  refine ⟨ξ, IsMultiItoSDESolution.of_coord fun i ↦ ?_⟩
  have hb_i : ∀ x y, |(b x).ofLp i - (b y).ofLp i| ≤ L * ‖x - y‖ := fun x y ↦
    (PiLp.norm_apply_le (b x - b y) i).trans (hlip_le x y).1
  have hbi_bξ := bi_comp_gp hξ_gp hb_i
  have hbi_σξ (k : κ) := bi_comp_gp hξ_gp fun x y ↦ (hlip_le x y).2 i k
  refine isMultiItoProcess_iff.mpr ⟨by let _ : MeasurableSpace Ω := ℱ 0; exact
      (cont_ofLp i).comp_stronglyMeasurable hξ₀_meas, memLp_ofLp hξ₀_lp i,
    by let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact
      (cont_ofLp i).comp_stronglyMeasurable hξ_gp.1,
    hξ_gp.2.1.mono fun _ ↦ (cont_ofLp i).comp, fun t ↦ memLp_ofLp (hξ_gp.2.2.1 t) i,
    hbi_bξ, hbi_σξ, fun t ↦ ?_⟩
  let μ := (timeMeasure t).prod P
  have hlip_prod {g : Euc(d) → ℝ} (hg : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) : Tendsto
      (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ g (X m p.1 p.2) - g (ξ p.1 p.2)) 2 μ) atTop (𝓝 0) :=
    tendsto_eLp_le (u := fun m ↦ ENNReal.ofReal L *
        eLpNorm (fun p : ℝ≥0 × Ω ↦ X m p.1 p.2 - ξ p.1 p.2) 2 μ)
      (by simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (htend_prod t) (Or.inr ENNReal.ofReal_ne_top)) fun m ↦
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (((bi_comp_gp (hgp m) hg).sub
        (bi_comp_gp hξ_gp hg)).memLp_timeMeasure t).aestronglyMeasurable
        (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hg _ _) 2).trans_eq rfl
  have hdrift_lim : Tendsto (fun m ↦ eLpNorm (fun ω ↦
      (∫ s in Ioc 0 t, (b (X m s ω)).ofLp i ∂nnvolume) -
        ∫ s in Ioc 0 t, (b (ξ s ω)).ofLp i ∂nnvolume) 2 P) atTop (𝓝 0) := by
    refine tendsto_eLp_le (u := fun m ↦ ENNReal.ofReal (Real.sqrt (t : ℝ)) *
        eLpNorm (fun p : ℝ≥0 × Ω ↦ (b (X m p.1 p.2)).ofLp i - (b (ξ p.1 p.2)).ofLp i) 2 μ)
      (by simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (hlip_prod hb_i) (Or.inr ENNReal.ofReal_ne_top)) fun m ↦ ?_
    have hbi_bm := bi_comp_gp (hgp m) hb_i; have hdiff_bi := hbi_bm.sub hbi_bξ
    obtain ⟨hdiff_lp, hdiff_le⟩ := memLp_int_Ioc_le hdiff_bi t
    change MemLp (fun ω ↦ ∫ s in Ioc 0 t, (b (X m s ω)).ofLp i - (b (ξ s ω)).ofLp i ∂nnvolume)
      2 P at hdiff_lp
    have hg : MemLp (fun p : ℝ≥0 × Ω ↦ (b (X m p.1 p.2)).ofLp i - (b (ξ p.1 p.2)).ofLp i)
        2 μ := hdiff_bi.memLp_timeMeasure t
    refine (eLpNorm_congr_ae (((ae_int_cont hbi_bm).and (ae_int_cont hbi_bξ)).mono
      fun _ ⟨h1, h2⟩ ↦ (integral_sub (h1.1 t) (h2.1 t)).symm)).trans_le ?_
    rw [← ENNReal.ofReal_toReal hdiff_lp.eLpNorm_ne_top, eLpNorm_two_toReal_eq_sqrt hdiff_lp,
      ← ENNReal.ofReal_toReal hg.eLpNorm_ne_top, eLpNorm_two_toReal_eq_sqrt hg,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul t.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hdiff_le)
  have hito_lim (k : κ) : Tendsto (fun m ↦ eLpNorm (fun ω ↦
      (hB k).itoIntegral (fun s ω' ↦ σ (X m s ω') i k) t ω -
        (hB k).itoIntegral (fun s ω' ↦ σ (ξ s ω') i k) t ω) 2 P) atTop (𝓝 0) := by
    refine (hlip_prod fun x y ↦ (hlip_le x y).2 i k).congr fun m ↦ ?_
    have hbi_σm := bi_comp_gp (hgp m) fun x y ↦ (hlip_le x y).2 i k
    exact ((hB k).eLpNorm_itoIntegral_eq (hB_cont k) (hbi_σm.sub (hbi_σξ k)) t).symm.trans
      (eLpNorm_congr_ae (((hB k).itoIntegral_sub_indist (hB_cont k) hbi_σm
        (hbi_σξ k)).ae_eq_eval t))
  have hlim2 : Tendsto (fun m ↦ eLpNorm (fun ω ↦ (X (m + 1) t ω).ofLp i - ((ξ₀ ω).ofLp i +
      (∫ s in Ioc 0 t, (b (ξ s ω)).ofLp i ∂nnvolume) +
      ∑ k : κ, (hB k).itoIntegral (fun s ω' ↦ σ (ξ s ω') i k) t ω)) 2 P) atTop (𝓝 0) :=
    tendsto_eLp_le (u := fun m ↦ eLpNorm (fun ω ↦ (∫ s in Ioc 0 t, (b (X m s ω)).ofLp i
        ∂nnvolume) - ∫ s in Ioc 0 t, (b (ξ s ω)).ofLp i ∂nnvolume) 2 P + ∑ k : κ, eLpNorm (fun ω ↦
      (hB k).itoIntegral (fun s ω' ↦ σ (X m s ω') i k) t ω -
        (hB k).itoIntegral (fun s ω' ↦ σ (ξ s ω') i k) t ω) 2 P)
      (by simpa only [sum_const_zero, add_zero] using
        hdrift_lim.add (tendsto_finsetSum univ fun k _ ↦ hito_lim k)) fun m ↦ by
      rw [show (fun ω ↦ (X (m + 1) t ω).ofLp i - ((ξ₀ ω).ofLp i +
            (∫ s in Ioc 0 t, (b (ξ s ω)).ofLp i ∂nnvolume) +
            ∑ k : κ, (hB k).itoIntegral (fun s ω' ↦ σ (ξ s ω') i k) t ω)) =
          (fun ω ↦ (∫ s in Ioc 0 t, (b (X m s ω)).ofLp i ∂nnvolume) -
            ∫ s in Ioc 0 t, (b (ξ s ω)).ofLp i ∂nnvolume) + ∑ k : κ, fun ω ↦
            (hB k).itoIntegral (fun s ω' ↦ σ (X m s ω') i k) t ω -
              (hB k).itoIntegral (fun s ω' ↦ σ (ξ s ω') i k) t ω by
        ext ω; simp only [X, picardIter, picardNext, Pi.add_apply, Finset.sum_apply,
          Finset.sum_sub_distrib]; ring]
      exact (eLpNorm_add_le one_le_two).trans (add_le_add_right (eLpNorm_sum_le one_le_two) _)
  exact ae_eq_of_tendsto_eLpNorm_two (fun m ↦ memLp_ofLp ((hgp (m + 1)).2.2.1 t) i)
    (memLp_ofLp (hξ_gp.2.2.1 t) i) (((memLp_ofLp hξ₀_lp i).add (memLp_int_Ioc_le hbi_bξ t).1).add
      (memLp_finsetSum univ fun k _ ↦ (hB k).memLp_itoIntegral (hB_cont k) (hbi_σξ k) t))
    (tendsto_eLp_le (u := fun m ↦ eLpNorm (fun ω ↦ X (m + 1) t ω - ξ t ω) 2 P)
      ((htend_pt t).comp (tendsto_add_atTop_nat 1)) fun m ↦ eLpNorm_mono_ae
      ((memLp_ofLp ((hgp (m + 1)).2.2.1 t) i).sub
        (memLp_ofLp (hξ_gp.2.2.1 t) i)).aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact PiLp.norm_apply_le (X (m + 1) t ω - ξ t ω) i)) hlim2

/-- **Global strong existence and pathwise $L^2$ uniqueness** for multidimensional Itô SDEs under
globally Lipschitz drift `b` and dispersion `σ`. -/
theorem existsUnique_isMultiItoSDESolution_of_lipschitz {κ : Type*} [Fintype κ] {d : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (B : κ → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (hB : ∀ k : κ, IsFilteredPreBrownianReal ℱ (B k) P)
    (hB_cont : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) κ ℝ)
    (hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖b x - b y‖ ≤ L * ‖x - y‖ ∧ ∀ i : Fin d, ∀ k : κ, |σ x i k - σ y i k| ≤ L * ‖x - y‖)
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin d)) (hξ₀_meas : StronglyMeasurable[ℱ 0] ξ₀)
    (hξ₀_lp : MemLp ξ₀ 2 P) :
    (∃ ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ) ∧
      ∀ ξ₁ ξ₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ₁ →
        IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ₂ → ξ₁ ≡ᵐ[P] ξ₂ :=
  ⟨exists_isMultiItoSDESolution_of_lipschitz ℱ B P hB hB_cont b σ hlip ξ₀ hξ₀_meas hξ₀_lp,
    fun _ _ h₁ h₂ ↦ h₁.indist_of_lipschitz hB_cont hlip h₂ EventuallyEq.rfl⟩

/-- Specialization of `exists_isMultiItoSDESolution_of_lipschitz` to a deterministic constant
initial state `fun _ ↦ x` (`x : EuclideanSpace ℝ (Fin d)`). -/
theorem exists_isMultiItoSDESolution_const_of_lipschitz {κ : Type*} [Fintype κ] {d : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (B : κ → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (hB : ∀ k : κ, IsFilteredPreBrownianReal ℱ (B k) P)
    (hB_cont : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) κ ℝ)
    (hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖b x - b y‖ ≤ L * ‖x - y‖ ∧ ∀ i : Fin d, ∀ k : κ, |σ x i k - σ y i k| ≤ L * ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsMultiItoSDESolution ℱ B P hB b σ (fun _ ↦ x) ξ :=
  exists_isMultiItoSDESolution_of_lipschitz ℱ B P hB hB_cont b σ hlip (fun _ ↦ x)
    stronglyMeasurable_const (memLp_const x)

/-- Existence of a spatial family `x ↦ ξ x` of strong solutions indexed by deterministic initial
states `x : EuclideanSpace ℝ (Fin d)` under globally Lipschitz `b` and `σ`. -/
theorem exists_family_isMultiItoSDESolution_of_lipschitz {κ : Type*} [Fintype κ] {d : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (B : κ → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (hB : ∀ k : κ, IsFilteredPreBrownianReal ℱ (B k) P)
    (hB_cont : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) κ ℝ)
    (hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖b x - b y‖ ≤ L * ‖x - y‖ ∧ ∀ i : Fin d, ∀ k : κ, |σ x i k - σ y i k| ≤ L * ‖x - y‖) :
    ∃ ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      ∀ x : EuclideanSpace ℝ (Fin d), IsMultiItoSDESolution ℱ B P hB b σ (fun _ ↦ x) (ξ x) :=
  ⟨fun x ↦ (exists_isMultiItoSDESolution_const_of_lipschitz ℱ B P hB hB_cont b σ hlip x).choose,
    fun x ↦ (exists_isMultiItoSDESolution_const_of_lipschitz ℱ B P hB hB_cont b σ hlip
      x).choose_spec⟩

/-! ### 4. Ornstein–Uhlenbeck Witness and Non-Lipschitz Uniqueness Sharpness -/

/-- **Positive Wiener-space SDE witness**: on `MultiWienerSpace (Fin d)`, the multidimensional
Ornstein–Uhlenbeck SDE `dξ_t = -ξ_t dt + dB_t` starting at any deterministic `x₀` admits a global
strong solution `IsMultiItoSDESolution`. -/
theorem exists_ornsteinUhlenbeck_isMultiItoSDESolution (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ ξ : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d),
      IsMultiItoSDESolution (multiWienerFiltration (Fin d)) (multiWienerCoord (κ := Fin d))
        (multiWienerMeasure (Fin d)) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
        (fun x ↦ -x) (fun _ ↦ 1) (fun _ ↦ x₀) ξ :=
  exists_isMultiItoSDESolution_const_of_lipschitz (multiWienerFiltration (Fin d))
    (multiWienerCoord (κ := Fin d)) (multiWienerMeasure (Fin d))
    (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
    (fun k ↦ .of_forall (continuous_multiWienerCoord k)) (fun x ↦ -x) (fun _ ↦ 1)
    ⟨1, zero_le_one, fun _ _ ↦ ⟨by rw [one_mul, neg_sub_neg, norm_sub_rev],
      fun _ _ ↦ by rw [sub_self, abs_zero, one_mul]; exact norm_nonneg _⟩⟩ x₀

private lemma sde_det_one {b : Euc(1) → Euc(1)} (hb : Continuous b) {y : ℝ≥0 → ℝ}
    (hy_cont : Continuous y) (hy_eq : ∀ t : ℝ≥0,
      y t = ∫ s in Ioc 0 t, (b (WithLp.toLp 2 fun _ ↦ y s)).ofLp 0 ∂nnvolume) :
    IsMultiItoSDESolution (multiWienerFiltration (Fin 1)) (multiWienerCoord (κ := Fin 1))
      (multiWienerMeasure (Fin 1)) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k) b 0 0
      (fun t _ ↦ WithLp.toLp 2 fun _ ↦ y t) := by
  refine IsMultiItoSDESolution.of_coord fun i ↦ ?_; rcases Subsingleton.elim i 0 with rfl
  have ha_cont : Continuous fun s : ℝ≥0 ↦ (b (WithLp.toLp 2 fun _ ↦ y s)).ofLp 0 :=
    (cont_ofLp 0).comp (hb.comp (by
      rw [eq_sum_single (fun s : ℝ≥0 ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ y s : Euc(1)))]
      exact continuous_finsetSum univ fun _ _ ↦ hy_cont.smul continuous_const))
  refine isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero,
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hy_cont), .of_forall fun _ ↦ hy_cont, fun _ ↦ memLp_const _,
    brownianIntegrable_of_uniform_L2_bound (StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ ha_cont)) (fun T ↦ by
        obtain ⟨M, hM⟩ := ((isCompact_Icc (a := 0) (b := T)).image (ha_cont.pow 2)).bddAbove
        exact ⟨M, fun t ht ↦ ⟨memLp_const _, by
          rw [integral_const, probReal_univ, one_smul]; exact hM ⟨t, ⟨zero_le, ht⟩, rfl⟩⟩⟩),
    fun _ ↦ (brownianIntegrable_const_iff (P := multiWienerMeasure (Fin 1))).mpr
      ⟨stronglyMeasurable_const, memLp_const 0⟩, fun t ↦ by
      filter_upwards [((isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1)
        0).itoIntegral_zero_indist (.of_forall (continuous_multiWienerCoord 0))).ae_eq_eval t]
        with ω hω
      simpa only [Pi.zero_apply, PiLp.zero_apply, zero_add, Fin.sum_univ_one, Matrix.zero_apply,
        show (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) 0).itoIntegral
          (fun _ _ ↦ 0) t ω = 0 from hω, add_zero] using hy_eq t⟩

/-- **Non-Lipschitz uniqueness counterexample**: on `MultiWienerSpace (Fin 1)`, for the continuous
non-Lipschitz drift `b(x) = √(max x₀ 0)` with zero diffusion `σ = 0` and initial state `ξ₀ = 0`,
both `ξ₁ = 0` and `ξ₂(t) = t² / 4` satisfy `IsMultiItoSDESolution` while failing to be
`multiWienerMeasure`-indistinguishable. -/
theorem exists_not_indist_isMultiItoSDESolution_without_lipschitz :
    ∃ (b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ξ₁ ξ₂ : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1)), Continuous b ∧
      IsMultiItoSDESolution (multiWienerFiltration (Fin 1)) (multiWienerCoord (κ := Fin 1))
        (multiWienerMeasure (Fin 1)) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
        b 0 0 ξ₁ ∧
      IsMultiItoSDESolution (multiWienerFiltration (Fin 1)) (multiWienerCoord (κ := Fin 1))
        (multiWienerMeasure (Fin 1)) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
        b 0 0 ξ₂ ∧ ¬ (ξ₁ ≡ᵐ[multiWienerMeasure (Fin 1)] ξ₂) := by
  let b : Euc(1) → Euc(1) := fun x ↦ WithLp.toLp 2 fun _ ↦ Real.sqrt (max (x.ofLp 0) 0)
  have hb_cont : Continuous b := by
    rw [eq_sum_single b]; exact continuous_finsetSum univ fun _ _ ↦
      (Real.continuous_sqrt.comp ((cont_ofLp 0).max continuous_const)).smul continuous_const
  let ξ₁ : ℝ≥0 → MultiWienerSpace (Fin 1) → Euc(1) := fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 0
  let ξ₂ : ℝ≥0 → MultiWienerSpace (Fin 1) → Euc(1) :=
    fun t _ ↦ WithLp.toLp 2 fun _ ↦ (t : ℝ) ^ 2 / 4
  refine ⟨b, ξ₁, ξ₂, hb_cont, sde_det_one hb_cont continuous_const (fun _ ↦ by simp [b]),
    sde_det_one hb_cont (by fun_prop) (fun t ↦ ?_), fun hind ↦ ?_⟩
  · rw [show (fun s : ℝ≥0 ↦ (b (WithLp.toLp 2 fun _ ↦ (s : ℝ) ^ 2 / 4)).ofLp 0) =
        fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * (s : ℝ) ^ 1 by ext s; dsimp only [b]; rw [max_eq_left
          (by positivity : 0 ≤ (s : ℝ) ^ 2 / 4), show (s : ℝ) ^ 2 / 4 = ((s : ℝ) / 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity : 0 ≤ (s : ℝ) / 2)]; ring,
      integral_const_mul, setIntegral_Ioc_coe_pow_nnvolume t 1]; push_cast; ring
  · obtain ⟨ω, hω⟩ := (hind.ae_eq_eval 2).exists
    have h0 := congrArg (fun v : Euc(1) ↦ v.ofLp 0) hω
    simp only [ξ₁, ξ₂, NNReal.coe_ofNat] at h0; norm_num at h0

end ProbabilityTheory
