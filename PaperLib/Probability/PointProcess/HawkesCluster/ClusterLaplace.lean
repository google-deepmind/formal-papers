module

public import PaperLib.Probability.PointProcess.HawkesCluster.PoissonApprox

import PaperLib.Probability.PointProcess.KingmanCharacteristic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Independence.InfinitePi

/-!
# Cluster Excitation Laplace Transform and Backward Nonlinear Volterra Equation

Defines the Laplace transform `clusterExcitationLaplace φ θ A` of `clusterExcitation φ A` under
`hawkesClusterLaw φ`, establishes positivity, unit upper bound, global continuity in `A`, the
causal forward functional equation, the backward nonlinear Volterra equation for
`f_θ(t) = -Real.log (clusterExcitationLaplace φ θ (T - t))`, and the closed-form Laplace
transform of `hawkesOakesIntegratedIntensity μ φ T` under `hawkesOakesLaw μ φ`.

## Main declarations

- `ProbabilityTheory.clusterExcitationLaplace`,
  `ProbabilityTheory.clusterExcitationLaplace_def`,
  `ProbabilityTheory.clusterExcitationLaplace_apply`,
  `ProbabilityTheory.clusterExcitationLaplace_of_nonpos`,
  `ProbabilityTheory.clusterExcitationLaplace_zero_left`
- `ProbabilityTheory.clusterExcitationLaplace_pos`,
  `ProbabilityTheory.clusterExcitationLaplace_le_one`,
  `ProbabilityTheory.continuous_clusterExcitationLaplace`
- `ProbabilityTheory.clusterExcitationLaplace_eq_exp_neg_setIntegral`,
  `ProbabilityTheory.neg_log_clusterExcitationLaplace_eq`,
  `ProbabilityTheory.neg_log_clusterExcitationLaplace_sub_eq_backward_volterra`,
  `ProbabilityTheory.continuousOn_neg_log_clusterExcitationLaplace_sub`
- `ProbabilityTheory.integral_exp_neg_mul_hawkesOakesIntegratedIntensity`
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Definition, Bounds, and Continuity of `clusterExcitationLaplace` -/

/-- Laplace transform `E_{ℚ_φ}[exp (-θ * I_φ(A))]` of the integrated cluster excitation
`clusterExcitation φ A` under `hawkesClusterLaw φ`. -/
def clusterExcitationLaplace (φ : ℝ → ℝ) (θ A : ℝ) : ℝ :=
  ∫ ω, Real.exp (-θ * clusterExcitation φ A ω) ∂hawkesClusterLaw φ

/-- Definitional unfolding of `clusterExcitationLaplace`. -/
theorem clusterExcitationLaplace_def (φ : ℝ → ℝ) (θ A : ℝ) :
    clusterExcitationLaplace φ θ A =
      ∫ ω, Real.exp (-θ * clusterExcitation φ A ω) ∂hawkesClusterLaw φ := (rfl)

/-- Pointwise evaluation of `clusterExcitationLaplace`. -/
@[simp, grind =] theorem clusterExcitationLaplace_apply (φ : ℝ → ℝ) (θ A : ℝ) :
    clusterExcitationLaplace φ θ A =
      ∫ ω, Real.exp (-θ * clusterExcitation φ A ω) ∂hawkesClusterLaw φ := (rfl)

/-- For `A ≤ 0`, `clusterExcitation φ A ω = 0`, so `clusterExcitationLaplace φ θ A = 1`. -/
theorem clusterExcitationLaplace_of_nonpos (φ : ℝ → ℝ) (θ : ℝ) {A : ℝ} (hA : A ≤ 0) :
    clusterExcitationLaplace φ θ A = 1 := by
  rw [clusterExcitationLaplace_apply]
  have heq : (fun ω ↦ Real.exp (-θ * clusterExcitation φ A ω)) = fun _ ↦ (1 : ℝ) :=
    funext fun ω ↦ by rw [clusterExcitation_eq_zero_of_nonpos φ hA ω, mul_zero, Real.exp_zero]
  rw [heq, integral_const, probReal_univ, one_smul]

/-- At `θ = 0`, `clusterExcitationLaplace φ 0 A = 1`. -/
theorem clusterExcitationLaplace_zero_left (φ : ℝ → ℝ) (A : ℝ) :
    clusterExcitationLaplace φ 0 A = 1 := by
  rw [clusterExcitationLaplace_apply]
  simp

private lemma integrable_exp_neg_mul_clusterExcitation {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) {θ : ℝ} (hθ : 0 ≤ θ) (A : ℝ) :
    Integrable (fun ω ↦ Real.exp (-θ * clusterExcitation φ A ω)) (hawkesClusterLaw φ) := by
  refine (integrable_const (1 : ℝ)).mono'
    ((measurable_const.mul (measurable_clusterExcitation hφ hφ₀ A)).exp).aestronglyMeasurable ?_
  filter_upwards with ω
  have hle : -θ * clusterExcitation φ A ω ≤ 0 := by
    nlinarith [clusterExcitation_nonneg hφ₀ A ω]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr hle

/-- Strict positivity `0 < clusterExcitationLaplace φ θ A` whenever `φ` is measurable and
nonnegative on `[0, ∞)` and `θ ≥ 0`. -/
theorem clusterExcitationLaplace_pos {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) {θ : ℝ} (hθ : 0 ≤ θ) (A : ℝ) :
    0 < clusterExcitationLaplace φ θ A := by
  rw [clusterExcitationLaplace_apply]
  refine (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)
    (integrable_exp_neg_mul_clusterExcitation hφ hφ₀ hθ A)).mpr ?_
  have hsupp : Function.support (fun ω ↦ Real.exp (-θ * clusterExcitation φ A ω)) = univ := by
    ext ω; simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Unit upper bound `clusterExcitationLaplace φ θ A ≤ 1` when `φ ≥ 0` on `[0, ∞)` and `θ ≥ 0`. -/
theorem clusterExcitationLaplace_le_one {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) {θ : ℝ} (hθ : 0 ≤ θ) (A : ℝ) :
    clusterExcitationLaplace φ θ A ≤ 1 := by
  rw [clusterExcitationLaplace_apply]
  calc ∫ ω, Real.exp (-θ * clusterExcitation φ A ω) ∂hawkesClusterLaw φ
      ≤ ∫ _ : List ℕ → Measure ℝ≥0, (1 : ℝ) ∂hawkesClusterLaw φ :=
        integral_mono (integrable_exp_neg_mul_clusterExcitation hφ hφ₀ hθ A) (integrable_const 1)
          fun ω ↦ Real.exp_le_one_iff.mpr (by nlinarith [clusterExcitation_nonneg hφ₀ A ω])
    _ = 1 := by simp

private lemma continuous_setIntegral_Ioc_zero {φ : ℝ → ℝ}
    (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0)) :
    Continuous fun x : ℝ ↦ ∫ y in Ioc 0 x, φ y := by
  let g : ℝ → ℝ := (Ici (0 : ℝ)).indicator φ
  have hg_int : Integrable g := (integrable_indicator_iff measurableSet_Ici).mpr hφi
  have hcont : Continuous fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, g y := hg_int.continuous_primitive 0
  have heq : (fun x : ℝ ↦ ∫ y in Ioc 0 x, φ y) =
      fun x : ℝ ↦ max 0 (∫ y in (0 : ℝ)..x, g y) := funext fun x ↦ by
    by_cases hx : 0 ≤ x
    · rw [intervalIntegral.integral_of_le hx]
      have hint : ∫ y in Ioc 0 x, g y = ∫ y in Ioc 0 x, φ y :=
        setIntegral_congr_fun measurableSet_Ioc fun y hy ↦
          Set.indicator_of_mem (mem_Ici.mpr hy.1.le) φ
      have hnn : 0 ≤ ∫ y in Ioc 0 x, φ y := setIntegral_nonneg measurableSet_Ioc fun y hy ↦
        hφ₀ y hy.1.le
      rw [hint, max_eq_right hnn]
    · push Not at hx
      rw [Set.Ioc_eq_empty (not_lt.mpr hx.le), Measure.restrict_empty, integral_zero_measure]
      symm
      rw [max_eq_left]
      rw [intervalIntegral.integral_of_ge hx.le, neg_nonpos]
      exact setIntegral_nonneg measurableSet_Ioc fun y _ ↦
        Set.indicator_nonneg (fun z hz ↦ hφ₀ z (mem_Ici.mp hz)) y
  rw [heq]
  exact continuous_const.max hcont

private lemma continuous_clusterExcitation_of_clusterSizeENN_lt_top {φ : ℝ → ℝ}
    (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    {ω : List ℕ → Measure ℝ≥0} (hfin : clusterSizeENN ω < ∞) :
    Continuous fun A : ℝ ↦ clusterExcitation φ A ω := by
  let F : ℝ → ℝ := fun x ↦ ∫ y in Ioc 0 x, φ y
  have hF_cont : Continuous F := continuous_setIntegral_Ioc_zero hφ₀ hφi
  have hF_nonpos {x : ℝ} (hx : x ≤ 0) : F x = 0 := by
    dsimp only [F]
    rw [Set.Ioc_eq_empty (not_lt.mpr hx), Measure.restrict_empty, integral_zero_measure]
  have hfin_cm : IsFiniteMeasure (clusterMeasure ω) := ⟨by rwa [← clusterSizeENN_def]⟩
  have h_eq (A : ℝ) : clusterExcitation φ A ω =
      ∫ r, F (A - r) ∂clusterMeasure ω := by
    rw [clusterExcitation_apply, ← integral_indicator measurableSet_Ico]
    refine integral_congr_ae ?_
    have hae0 : ∀ᵐ r ∂clusterMeasure ω, 0 ≤ r := by
      rw [ae_iff, show {r : ℝ | ¬ 0 ≤ r} = Iio 0 by ext r; simp, clusterMeasure_Iio_zero]
    filter_upwards [hae0] with r hr
    by_cases hrt : r < A
    · rw [Set.indicator_of_mem (mem_Ico.mpr ⟨hr, hrt⟩)]
    · rw [Set.indicator_of_notMem (fun (h : r ∈ Ico 0 A) ↦ hrt h.2)]
      exact (hF_nonpos (sub_nonpos.mpr (not_lt.mp hrt))).symm
  simp_rw [h_eq]
  set m : ℝ := ∫ t in Ici 0, φ t
  have hm_nn : 0 ≤ m := setIntegral_nonneg measurableSet_Ici hφ₀
  refine continuous_of_dominated (μ := clusterMeasure ω) (bound := fun _ ↦ m) ?_ ?_
    (integrable_const m) ?_
  · intro A
    exact (hF_cont.comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable
  · intro A
    filter_upwards with r
    have hnn : 0 ≤ F (A - r) := setIntegral_nonneg measurableSet_Ioc fun y hy ↦ hφ₀ y hy.1.le
    rw [Real.norm_of_nonneg hnn]
    exact setIntegral_mono_set hφi (ae_restrict_of_forall_mem measurableSet_Ici hφ₀)
      (Eventually.of_forall fun y hy ↦ hy.1.le)
  · filter_upwards with r
    exact hF_cont.comp (continuous_id.sub continuous_const)

/-- Global continuity of `A ↦ clusterExcitationLaplace φ θ A` on `ℝ` in the subcritical regime
`∫ t in Ici 0, φ t < 1`. -/
@[continuity, fun_prop] theorem continuous_clusterExcitationLaplace {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hm : ∫ t in Ici 0, φ t < 1) {θ : ℝ} (hθ : 0 ≤ θ) :
    Continuous (clusterExcitationLaplace φ θ) := by
  have heq : clusterExcitationLaplace φ θ =
      fun A ↦ ∫ ω, Real.exp (-θ * clusterExcitation φ A ω) ∂hawkesClusterLaw φ :=
    funext fun _ ↦ clusterExcitationLaplace_apply _ _ _
  rw [heq]
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro A
    exact ((measurable_const.mul (measurable_clusterExcitation hφ hφ₀ A)).exp).aestronglyMeasurable
  · intro A
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [clusterExcitation_nonneg hφ₀ A ω])
  · filter_upwards [ae_clusterSizeENN_lt_top hφ hφ₀ hφi hm] with ω hfin
    exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_clusterExcitation_of_clusterSizeENN_lt_top hφ₀ hφi hfin))

/-! ### 2. Causal Functional Equation and Backward Volterra Equation -/

private lemma integral_prod_range_eq_of_infinitePi {P : Measure (List ℕ → Measure ℝ≥0)}
    [IsProbabilityMeasure P] {g : ℕ → (List ℕ → Measure ℝ≥0) → ℝ}
    (hg_m : ∀ i, Measurable (g i)) (k : ℕ) :
    ∫ z : ℕ → List ℕ → Measure ℝ≥0, (∏ i ∈ Finset.range k, g i (z i))
        ∂(Measure.infinitePi fun _ : ℕ ↦ P) =
      ∏ i ∈ Finset.range k, ∫ η, g i η ∂P := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ P
  let X : Fin k → (ℕ → List ℕ → Measure ℝ≥0) → (List ℕ → Measure ℝ≥0) :=
    fun i z ↦ z i.val
  have hind : iIndepFun X Q :=
    iIndepFun.precomp Fin.val_injective
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) fun _ ↦ measurable_id)
  have hprod_eq := hind.integral_fun_prod_comp
    (f := fun (i : Fin k) η ↦ g i.val η)
    (fun i ↦ (measurable_pi_apply (i : ℕ)).aemeasurable)
    (fun i ↦ (hg_m i.val).aestronglyMeasurable)
  have hlhs : (fun z : ℕ → List ℕ → Measure ℝ≥0 ↦ ∏ i ∈ Finset.range k, g i (z i)) =
      fun z ↦ ∏ i : Fin k, g i.val (X i z) := funext fun z ↦ (Fin.prod_univ_eq_prod_range
        (fun i ↦ g i (z i)) k).symm
  have hrhs : (∏ i ∈ Finset.range k, ∫ η, g i η ∂P) =
      ∏ i : Fin k, ∫ z, g i.val (X i z) ∂Q := by
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ ∫ η, g i η ∂P) k]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change ∫ η, g i.val η ∂P = ∫ z, g i.val (z i.val) ∂Q
    rw [← integral_map (measurable_pi_apply (i : ℕ)).aemeasurable (hg_m i.val).aestronglyMeasurable,
      Measure.infinitePi_map_eval]
  rw [hlhs, hrhs]
  exact hprod_eq

/-- **Causal functional equation for `clusterExcitationLaplace`:** in the subcritical regime
`∫ t in Ici 0, φ t < 1`, for every `θ ≥ 0` and `A ≥ 0`,
`L(A) = exp (- ∫ y in Ioc 0 A, φ y * (θ + 1 - L(A - y)))`. -/
theorem clusterExcitationLaplace_eq_exp_neg_setIntegral {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hm : ∫ t in Ici 0, φ t < 1) {θ A : ℝ} (hθ : 0 ≤ θ) (hA : 0 ≤ A) :
    clusterExcitationLaplace φ θ A =
      Real.exp (- ∫ y in Ioc 0 A, φ y * (θ + 1 - clusterExcitationLaplace φ θ (A - y))) := by
  let P := hawkesClusterLaw φ
  let Q := Measure.infinitePi fun _ : ℕ ↦ P
  let Λ := offspringIntensity φ
  have := isFiniteMeasure_offspringIntensity hφ hφ₀ hφi
  have hprm := isPoissonRandomMeasure_poissonLaw Λ
  let L : ℝ → ℝ := fun x ↦ clusterExcitationLaplace φ θ x
  have hL_cont : Continuous L := continuous_clusterExcitationLaplace hφ hφ₀ hφi hm hθ
  have hL_pos (x : ℝ) : 0 < L x := clusterExcitationLaplace_pos hφ hφ₀ hθ x
  have hL_le (x : ℝ) : L x ≤ 1 := clusterExcitationLaplace_le_one hφ hφ₀ hθ x
  have hL_nonpos {x : ℝ} (hx : x ≤ 0) : L x = 1 := clusterExcitationLaplace_of_nonpos φ θ hx
  let G : Measure ℝ≥0 → (ℕ → List ℕ → Measure ℝ≥0) → ℝ := fun ν z ↦
    ∏ i ∈ Finset.range ⌊(ν univ).toNNReal⌋₊,
      Real.exp (-θ * clusterExcitation φ (A - (ν.occurrenceTime i).toReal) (z i))
  have hG_m : Measurable (Function.uncurry G) := by
    have hm_floor : Measurable fun ν : Measure ℝ≥0 ↦ ⌊(ν univ).toNNReal⌋₊ :=
      Measurable.nat_floor (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe .univ))
    have heq : Function.uncurry G =
        (fun q : ℕ × (Measure ℝ≥0 × (ℕ → List ℕ → Measure ℝ≥0)) ↦
          ∏ i ∈ Finset.range q.1,
            Real.exp (-θ * clusterExcitation φ (A - (q.2.1.occurrenceTime i).toReal) (q.2.2 i))) ∘
          (fun p ↦ (⌊(p.1 univ).toNNReal⌋₊, p)) := rfl
    rw [heq]
    refine (measurable_from_prod_countable_right fun n ↦
      Finset.measurable_prod (Finset.range n) fun i _ ↦ ?_).comp
        ((hm_floor.comp measurable_fst).prodMk measurable_id)
    have hocc_m : Measurable fun p : Measure ℝ≥0 × (ℕ → List ℕ → Measure ℝ≥0) ↦
        A - (p.1.occurrenceTime i).toReal :=
      measurable_const.sub
        (ENNReal.measurable_toReal.comp ((Measure.measurable_occurrenceTime i).comp measurable_fst))
    exact (measurable_const.mul ((measurable_clusterExcitation_uncurry hφ hφ₀).comp
      (hocc_m.prodMk ((measurable_pi_apply i).comp measurable_snd)))).exp
  have hG_int : Integrable (Function.uncurry G) (Λ.poissonLaw.prod Q) := by
    refine (integrable_const (1 : ℝ)).mono' hG_m.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    have hpos : 0 ≤ Function.uncurry G p := Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hle1 : Function.uncurry G p ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ (Real.exp_pos _).le) fun i _ ↦
        Real.exp_le_one_iff.mpr
          (by nlinarith [clusterExcitation_nonneg hφ₀ (A - (p.1.occurrenceTime i).toReal) (p.2 i)])
    rw [Real.norm_of_nonneg hpos]; exact hle1
  have hm_pair : Measurable fun ω : List ℕ → Measure ℝ≥0 ↦
      (ω [], fun i : ℕ ↦ clusterSubtree i ω) :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr measurable_clusterSubtree)
  have hae_branch :
      (fun ω ↦ Real.exp (-θ * clusterExcitation φ A ω)) =ᵐ[P]
        fun ω ↦ Real.exp (-θ * ∫ y in Ioc 0 A, φ y) *
          G (ω []) (fun i ↦ clusterSubtree i ω) := by
    filter_upwards [ae_clusterExcitation_eq_add_sum_range hφ hφ₀ hφi hm hA] with ω hω
    dsimp only [G]
    rw [hω, mul_add, Real.exp_add, Finset.mul_sum]
    congr 1
    exact Real.exp_sum _ _
  have hL_eq_prod : L A = Real.exp (-θ * ∫ y in Ioc 0 A, φ y) *
      ∫ p : Measure ℝ≥0 × (ℕ → List ℕ → Measure ℝ≥0), G p.1 p.2 ∂(Λ.poissonLaw.prod Q) := by
    change ∫ ω, Real.exp (-θ * clusterExcitation φ A ω) ∂P = _
    rw [integral_congr_ae hae_branch, integral_const_mul]
    congr 1
    rw [← map_root_prod_clusterSubtree φ]
    exact (integral_map hm_pair.aemeasurable hG_m.aestronglyMeasurable).symm
  have hinner_G (ν : Measure ℝ≥0) (hfin : ν univ < ∞) (hint : ν.IsIntegerValued) :
      ∫ z, G ν z ∂Q = Real.exp (- ∫ s : ℝ≥0, (-Real.log (L (A - (s : ℝ)))) ∂ν) := by
    have : IsFiniteMeasure ν := ⟨hfin⟩
    have hprod_z : ∫ z, G ν z ∂Q =
        ∏ i ∈ Finset.range ⌊(ν univ).toNNReal⌋₊,
          L (A - (ν.occurrenceTime i).toReal) := by
      dsimp only [G]
      exact integral_prod_range_eq_of_infinitePi
        (fun i ↦ (measurable_const.mul (measurable_clusterExcitation hφ hφ₀ _)).exp)
        ⌊(ν univ).toNNReal⌋₊
    rw [hprod_z]
    have hpos_prod : ∀ i ∈ Finset.range ⌊(ν univ).toNNReal⌋₊,
        L (A - (ν.occurrenceTime i).toReal) =
          Real.exp (Real.log (L (A - (ν.occurrenceTime i).toReal))) := fun i _ ↦
      (Real.exp_log (hL_pos _)).symm
    rw [Finset.prod_congr rfl hpos_prod, ← Real.exp_sum]
    congr 1
    conv_rhs => rw [eq_sum_range_dirac_occurrenceTime ν hint]
    have hf_m : Measurable fun s : ℝ≥0 ↦ -Real.log (L (A - (s : ℝ))) :=
      (hL_cont.comp (continuous_const.sub NNReal.continuous_coe)).measurable.log.neg
    have hind_int : ∀ i : ↥(Finset.range ⌊(ν univ).toNNReal⌋₊),
        Integrable (fun s : ℝ≥0 ↦ -Real.log (L (A - (s : ℝ))))
          (Measure.dirac (ν.occurrenceTime i.val).toNNReal) := fun i ↦
      integrable_dirac' hf_m.stronglyMeasurable eNorm_lt_top
    have hsum_int : Integrable (fun s : ℝ≥0 ↦ -Real.log (L (A - (s : ℝ))))
        (Measure.sum fun i : ↥(Finset.range ⌊(ν univ).toNNReal⌋₊) ↦
          Measure.dirac (ν.occurrenceTime i.val).toNNReal) :=
      integrable_sum_measure hind_int (Summable.of_finite)
    rw [← Measure.sum_coe_finset, integral_sum_measure hsum_int,
      tsum_fintype, ← Finset.sum_neg_distrib, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_dirac' _ _ hf_m.stronglyMeasurable, ENNReal.coe_toNNReal_eq_toReal, neg_neg]
  have hprod_eval :
      ∫ p : Measure ℝ≥0 × (ℕ → List ℕ → Measure ℝ≥0), G p.1 p.2 ∂(Λ.poissonLaw.prod Q) =
        ∫ ν, Real.exp (- ∫ s : ℝ≥0, (-Real.log (L (A - (s : ℝ)))) ∂ν) ∂Λ.poissonLaw := by
    rw [show (fun p : Measure ℝ≥0 × (ℕ → List ℕ → Measure ℝ≥0) ↦ G p.1 p.2) =
        Function.uncurry G from rfl, integral_prod _ hG_int]
    refine integral_congr_ae ?_
    filter_upwards [hprm.ae_lt_top .univ (measure_lt_top _ _), hprm.ae_isIntegerValued]
      with ν hfin hint
    exact hinner_G ν hfin hint
  let f : ℝ≥0 → ℝ := fun s ↦ -Real.log (L (A - (s : ℝ)))
  have hf_m : Measurable f :=
    (hL_cont.comp (continuous_const.sub NNReal.continuous_coe)).measurable.log.neg
  have hf_nn (s : ℝ≥0) : 0 ≤ f s :=
    neg_nonneg.mpr (Real.log_nonpos (hL_pos _).le (hL_le _))
  have hf_int : Integrable (fun s : ℝ≥0 ↦ min |f s| 1) Λ := by
    refine (integrable_const (1 : ℝ)).mono'
      (((continuous_abs.measurable.comp hf_m).min measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
    exact min_le_right _ _
  have hlap := hprm.laplace_eq_neg hf_m hf_nn hf_int
  dsimp only [id_eq] at hlap
  have hΛ_eq : ∫ s : ℝ≥0, (1 - Real.exp (-f s)) ∂Λ =
      ∫ y in Ioc 0 A, φ y * (1 - L (A - y)) := by
    have hsupp : ∫ s : ℝ≥0, (1 - Real.exp (-f s)) ∂Λ =
        ∫ s : ℝ≥0, φ (s : ℝ) * (1 - L (A - (s : ℝ))) ∂nnvolume := by
      have hdens : Measurable fun s : ℝ≥0 ↦ ENNReal.ofReal (φ (s : ℝ)) :=
        ENNReal.measurable_ofReal.comp (hφ.comp NNReal.continuous_coe.measurable)
      have hf_simp : (fun s : ℝ≥0 ↦ 1 - Real.exp (-f s)) =
          fun s : ℝ≥0 ↦ 1 - L (A - (s : ℝ)) := funext fun s ↦ by
        dsimp only [f]; rw [neg_neg, Real.exp_log (hL_pos _)]
      rw [hf_simp, show Λ = offspringIntensity φ from rfl, offspringIntensity_def,
        integral_withDensity_eq_integral_toReal_smul hdens
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hφ₀ _ s.coe_nonneg)]
    have hmap_nn : ∫ s : ℝ≥0, φ (s : ℝ) * (1 - L (A - (s : ℝ))) ∂nnvolume =
        ∫ y in Ici 0, φ y * (1 - L (A - y)) := by
      rw [← map_coe_nnvolume]
      have hm_sub : Measurable fun y : ℝ ↦ φ y * (1 - L (A - y)) :=
        hφ.mul (measurable_const.sub (hL_cont.comp (continuous_const.sub continuous_id)).measurable)
      exact (integral_map NNReal.continuous_coe.measurable.aemeasurable
        hm_sub.aestronglyMeasurable).symm
    rw [hsupp, hmap_nn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Ioc 0 A
    · have hy0 : y ∈ Ioi (0 : ℝ) := hy.1
      rw [Set.indicator_of_mem hy0, Set.indicator_of_mem hy]
    · by_cases hy0 : 0 < y
      · have hy_pos : y ∈ Ioi (0 : ℝ) := hy0
        have hAy : A - y ≤ 0 := sub_nonpos.mpr (not_le.mp fun hle ↦ hy ⟨hy0, hle⟩).le
        rw [Set.indicator_of_mem hy_pos, Set.indicator_of_notMem hy, hL_nonpos hAy, sub_self,
          mul_zero]
      · rw [Set.indicator_of_notMem hy0, Set.indicator_of_notMem hy]
  have hφ_int_Ioc : IntegrableOn (fun y ↦ φ y * θ) (Ioc 0 A) :=
    ((hφi.mono_set (fun y (hy : y ∈ Ioc 0 A) ↦ hy.1.le)).mul_const θ)
  have hφL_int_Ioc : IntegrableOn (fun y ↦ φ y * (1 - L (A - y))) (Ioc 0 A) := by
    refine (hφi.mono_set (fun y (hy : y ∈ Ioc 0 A) ↦ hy.1.le)).mono'
      ((hφ.mul (measurable_const.sub
        (hL_cont.comp (continuous_const.sub continuous_id)).measurable)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hnn : 0 ≤ 1 - L (A - y) := sub_nonneg.mpr (hL_le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ₀ y hy.1.le), abs_of_nonneg hnn]
    exact mul_le_of_le_one_right (hφ₀ y hy.1.le) (by linarith [hL_pos (A - y)])
  change L A = _
  rw [hL_eq_prod, hprod_eval, hlap, hΛ_eq, ← Real.exp_add]
  congr 1
  have h1 : -θ * ∫ y in Ioc 0 A, φ y = - ∫ y in Ioc 0 A, φ y * θ := by
    rw [integral_mul_const]; ring
  have hrew_add : (fun y ↦ φ y * θ + φ y * (1 - L (A - y))) =
      fun y ↦ φ y * (θ + 1 - clusterExcitationLaplace φ θ (A - y)) := funext fun y ↦ by
    dsimp only [L]; ring
  have hneg : -(∫ y in Ioc 0 A, φ y * θ) + -(∫ y in Ioc 0 A, φ y * (1 - L (A - y))) =
      -∫ y in Ioc 0 A, φ y * (θ + 1 - clusterExcitationLaplace φ θ (A - y)) := by
    rw [← neg_add, ← integral_add hφ_int_Ioc hφL_int_Ioc, hrew_add]
  rw [h1, hneg]

/-- Forward nonlinear Volterra integral equation for
`g_θ(A) := -Real.log (clusterExcitationLaplace φ θ A)`:
for `A ≥ 0`, `-log L(A) = ∫ y in Ioc 0 A, φ y * (θ + 1 - L(A - y))`. -/
theorem neg_log_clusterExcitationLaplace_eq {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hm : ∫ t in Ici 0, φ t < 1) {θ A : ℝ} (hθ : 0 ≤ θ) (hA : 0 ≤ A) :
    -Real.log (clusterExcitationLaplace φ θ A) =
      ∫ y in Ioc 0 A, φ y * (θ + 1 - clusterExcitationLaplace φ θ (A - y)) := by
  rw [clusterExcitationLaplace_eq_exp_neg_setIntegral hφ hφ₀ hφi hm hθ hA, Real.log_exp, neg_neg]

/-- **Backward nonlinear Volterra equation:** for `0 ≤ t ≤ T` and `θ ≥ 0`, setting
`f_θ(t) := -Real.log (clusterExcitationLaplace φ θ (T - t))`, we have
`f_θ(t) = ∫ s in Ioc t T, φ (s - t) * (θ + 1 - Real.exp (-f_θ(s)))`. -/
theorem neg_log_clusterExcitationLaplace_sub_eq_backward_volterra {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hm : ∫ t in Ici 0, φ t < 1) {θ T t : ℝ} (hθ : 0 ≤ θ) (htT : t ≤ T) :
    -Real.log (clusterExcitationLaplace φ θ (T - t)) =
      ∫ s in Ioc t T, φ (s - t) *
        (θ + 1 - Real.exp (-(-Real.log (clusterExcitationLaplace φ θ (T - s))))) := by
  rw [neg_log_clusterExcitationLaplace_eq hφ hφ₀ hφi hm hθ (sub_nonneg.mpr htT),
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
    ← integral_add_right_eq_self _ (-t)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Ioc t T
  · have hy0 : y + -t ∈ Ioc 0 (T - t) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simp only [Set.indicator_of_mem hy0, Set.indicator_of_mem hy]
    rw [neg_neg, Real.exp_log (clusterExcitationLaplace_pos hφ hφ₀ hθ _),
      show y + -t = y - t by ring, show T - t - (y - t) = T - y by ring]
  · have hy0 : y + -t ∉ Ioc 0 (T - t) := fun h ↦ hy ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [Set.indicator_of_notMem hy0, Set.indicator_of_notMem hy]

/-- Continuity of `t ↦ -Real.log (clusterExcitationLaplace φ θ (T - t))` on `ℝ`. -/
@[continuity, fun_prop] theorem continuous_neg_log_clusterExcitationLaplace_sub {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hm : ∫ t in Ici 0, φ t < 1) {θ : ℝ} (hθ : 0 ≤ θ) (T : ℝ) :
    Continuous fun t : ℝ ↦ -Real.log (clusterExcitationLaplace φ θ (T - t)) := by
  refine Continuous.neg (ContinuousOn.comp_continuous continuousOn_log
    ((continuous_clusterExcitationLaplace hφ hφ₀ hφi hm hθ).comp
      (continuous_const.sub continuous_id)) fun t ↦ ?_)
  exact (clusterExcitationLaplace_pos hφ hφ₀ hθ (T - t)).ne'

/-! ### 3. Hawkes–Oakes Integrated Intensity Laplace Transform -/

/-- Closed-form Laplace transform of `hawkesOakesIntegratedIntensity μ φ T` under
`hawkesOakesLaw μ φ`: for every `θ ≥ 0` and `T : ℝ`,
`E_{P_{μ, φ}}[exp (-θ * I_{μ, φ}(T))] = exp (- ∫ s in Ioc 0 T, μ s * (θ + 1 - L_θ(T - s)))`. -/
theorem integral_exp_neg_mul_hawkesOakesIntegratedIntensity {μ φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t)
    (hμ : Measurable μ) (hμ₀ : ∀ t ≥ 0, 0 ≤ μ t)
    {θ : ℝ} (hθ : 0 ≤ θ) (T : ℝ) (hμi : IntegrableOn μ (Ioc 0 T)) :
    ∫ ξ, Real.exp (-θ * hawkesOakesIntegratedIntensity μ φ T ξ) ∂hawkesOakesLaw μ φ =
      Real.exp (- ∫ s in Ioc 0 T,
        μ s * (θ + 1 - clusterExcitationLaplace φ θ (T - s))) := by
  let P := hawkesOakesLaw μ φ
  let Λ := immigrantClusterIntensity μ φ
  have hp : IsPoissonRandomMeasure P id Λ := isPoissonRandomMeasure_hawkesOakesLaw μ φ
  let f : ℝ × (List ℕ → Measure ℝ≥0) → ℝ :=
    (Ioc 0 T ×ˢ univ).indicator fun p ↦ θ * clusterExcitation φ (T - p.1) p.2
  have hf_m : Measurable f :=
    ((measurable_const.mul ((measurable_clusterExcitation_uncurry hφ hφ₀).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)))).indicator
      (measurableSet_Ioc.prod .univ)
  have hf_nn (p : ℝ × (List ℕ → Measure ℝ≥0)) : 0 ≤ f p :=
    Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hθ (clusterExcitation_nonneg hφ₀ _ _)) p
  have hf_int : Integrable (fun p ↦ min |f p| 1) Λ := by
    let B : Set (ℝ × (List ℕ → Measure ℝ≥0)) := Ioc 0 T ×ˢ univ
    have hB_meas : MeasurableSet B := measurableSet_Ioc.prod .univ
    have hB_lt : Λ B < ∞ := by
      rw [show Λ = immigrantClusterIntensity μ φ from rfl, immigrantClusterIntensity_prod]
      have hmu_lt : (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (μ x))
          (Ioc 0 T) < ∞ := by
        rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (Ioc_subset_Ioi_self),
          ← ofReal_integral_eq_lintegral_ofReal hμi
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hμ₀ t ht.1.le)]
        exact ENNReal.ofReal_lt_top
      exact ENNReal.mul_lt_top hmu_lt (measure_lt_top _ _)
    refine ((integrable_indicator_iff hB_meas).mpr
      (integrableOn_const hB_lt.ne : IntegrableOn (fun _ ↦ (1 : ℝ)) B Λ)).mono'
      (((continuous_abs.measurable.comp hf_m).min measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
    by_cases hpB : p ∈ B
    · rw [Set.indicator_of_mem hpB]; exact min_le_right _ _
    · rw [Set.indicator_of_notMem hpB]; simp [f, B, Set.indicator_of_notMem hpB]
  have hlap := hp.laplace_eq_neg hf_m hf_nn hf_int
  dsimp only [id_eq] at hlap
  have hrew : (fun ξ ↦ Real.exp (-θ * hawkesOakesIntegratedIntensity μ φ T ξ)) =
      fun ξ ↦ Real.exp (-θ * ∫ s in Ioc 0 T, μ s) * Real.exp (- ∫ p, f p ∂ξ) := funext fun ξ ↦ by
    rw [hawkesOakesIntegratedIntensity_apply, mul_add, Real.exp_add]
    congr 2
    have heq_f : ∫ p, f p ∂ξ =
        θ * ∫ p in Ioc 0 T ×ˢ univ, clusterExcitation φ (T - p.1) p.2 ∂ξ := by
      rw [← integral_indicator (measurableSet_Ioc.prod .univ), ← integral_const_mul]
      congr 1; ext p
      by_cases hpB : p ∈ Ioc 0 T ×ˢ (univ : Set _)
      · simp [f, Set.indicator_of_mem hpB]
      · simp [f, Set.indicator_of_notMem hpB]
    rw [heq_f]; ring
  have hΛ_eq : ∫ p, (1 - Real.exp (-f p)) ∂Λ =
      ∫ s in Ioc 0 T, μ s * (1 - clusterExcitationLaplace φ θ (T - s)) := by
    let g : ℝ × (List ℕ → Measure ℝ≥0) → ℝ := fun p ↦ 1 - Real.exp (-f p)
    have hg_m : Measurable g := measurable_const.sub hf_m.neg.exp
    have hg_nn (p : ℝ × (List ℕ → Measure ℝ≥0)) : 0 ≤ g p :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf_nn p)))
    have hg_int : Integrable g Λ := integrable_one_sub_exp_neg_of_integrable_min hf_m hf_nn hf_int
    have hg_supp : g = (Ioc 0 T ×ˢ univ).indicator
        (fun p ↦ 1 - Real.exp (-θ * clusterExcitation φ (T - p.1) p.2)) := funext fun p ↦ by
      by_cases hpB : p ∈ Ioc 0 T ×ˢ (univ : Set _)
      · simp [g, f, Set.indicator_of_mem hpB]
      · simp [g, f, Set.indicator_of_notMem hpB]
    have heval := integrable_and_integral_immigrantClusterIntensity_Ioc (φ := φ)
      (f := fun p ↦ 1 - Real.exp (-θ * clusterExcitation φ (T - p.1) p.2))
      hμ hμ₀ hμi (measurable_const.sub ((measurable_const.mul
        ((measurable_clusterExcitation_uncurry hφ hφ₀).comp
          ((measurable_const.sub measurable_fst).prodMk measurable_snd))).exp))
      (fun p ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (by nlinarith [clusterExcitation_nonneg hφ₀ (T - p.1) p.2])))
      1
      (fun t _ ↦ (integrable_const 1).sub
        (integrable_exp_neg_mul_clusterExcitation hφ hφ₀ hθ (T - t)))
      (fun t _ ↦ by
        dsimp only
        rw [integral_sub (integrable_const 1)
          (integrable_exp_neg_mul_clusterExcitation hφ hφ₀ hθ (T - t))]
        simp only [integral_const, probReal_univ, one_smul]
        have hexp_nn : 0 ≤ ∫ a, Real.exp (-θ * clusterExcitation φ (T - t) a) ∂hawkesClusterLaw φ :=
          integral_nonneg fun _ ↦ (Real.exp_pos _).le
        linarith) |>.2
    rw [← hg_supp] at heval
    rw [heval]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only
    rw [integral_sub (integrable_const 1)
      (integrable_exp_neg_mul_clusterExcitation hφ hφ₀ hθ (T - s))]
    simp [clusterExcitationLaplace_apply]
  have hLap_m : Measurable fun s : ℝ ↦ clusterExcitationLaplace φ θ (T - s) := by
    have hm_exp : Measurable fun p : ℝ × (List ℕ → Measure ℝ≥0) ↦
        Real.exp (-θ * clusterExcitation φ (T - p.1) p.2) :=
      (measurable_const.mul ((measurable_clusterExcitation_uncurry hφ hφ₀).comp
        ((measurable_const.sub measurable_fst).prodMk measurable_snd))).exp
    have heq : (fun s : ℝ ↦ clusterExcitationLaplace φ θ (T - s)) =
        fun s ↦ ∫ ω, Real.exp (-θ * clusterExcitation φ (T - s) ω) ∂hawkesClusterLaw φ :=
      funext fun _ ↦ clusterExcitationLaplace_apply _ _ _
    rw [heq]
    exact hm_exp.stronglyMeasurable.integral_prod_right'.measurable
  have h1_int : IntegrableOn (fun s ↦ μ s * (1 - clusterExcitationLaplace φ θ (T - s)))
      (Ioc 0 T) := by
    refine hμi.mono' (hμ.mul (measurable_const.sub hLap_m)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hnn_L : 0 ≤ 1 - clusterExcitationLaplace φ θ (T - s) :=
      sub_nonneg.mpr (clusterExcitationLaplace_le_one hφ hφ₀ hθ _)
    have hle1_L : 1 - clusterExcitationLaplace φ θ (T - s) ≤ 1 := by
      linarith [clusterExcitationLaplace_pos hφ hφ₀ hθ (T - s)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn_L, abs_of_nonneg (hμ₀ s hs.1.le)]
    exact mul_le_of_le_one_right (hμ₀ s hs.1.le) hle1_L
  have hθ_int : IntegrableOn (fun s ↦ μ s * θ) (Ioc 0 T) := hμi.mul_const θ
  have hrew_prod : (fun s ↦ μ s * (θ + 1 - clusterExcitationLaplace φ θ (T - s))) =
      fun s ↦ μ s * θ + μ s * (1 - clusterExcitationLaplace φ θ (T - s)) := funext fun s ↦ by ring
  rw [hrew, integral_const_mul, hlap, hΛ_eq, ← Real.exp_add]
  congr 1
  have hadd_neg : -(∫ s in Ioc 0 T, μ s * θ) +
      -(∫ s in Ioc 0 T, μ s * (1 - clusterExcitationLaplace φ θ (T - s))) =
      -∫ s in Ioc 0 T, μ s * (θ + 1 - clusterExcitationLaplace φ θ (T - s)) := by
    rw [← neg_add, ← integral_add hθ_int h1_int, hrew_prod]
  rw [show -θ * ∫ s in Ioc 0 T, μ s = -∫ s in Ioc 0 T, μ s * θ by rw [integral_mul_const]; ring,
    hadd_neg]

end ProbabilityTheory
