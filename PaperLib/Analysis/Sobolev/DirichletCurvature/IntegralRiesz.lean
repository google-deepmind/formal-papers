module

public import PaperLib.Analysis.Sobolev.DirichletCurvature.GreenIsometry

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Integral Functionals and Twice-Differentiable Riesz Representers

This module constructs bounded weighted integral functionals
$I_w(f) = \int_a^b w(y)\,f(y)\,dy$ on `DirichletCurvature.DirichletCurvatureSpace a b hab` for
$w \in L^1([a, b])$ and establishes their closed-form Green Riesz representers $\eta_w$,
everywhere relative second derivative $H_w(z) = \int_a^b K_{a,b}(y, z)\,w(y)\,dy$, and
boundary-value characterization.

## Main declarations

* Weighted integral functionals & Riesz representers (`thm:dc-integral-riesz`,
  `cor:dc-bvp-criterion`):
  `DirichletCurvature.DirichletCurvatureSpace.abs_apply_le_rpow_mul_norm`,
  `DirichletCurvature.DirichletCurvatureSpace.continuous_coe`,
  `DirichletCurvature.DirichletCurvatureSpace.weightedIntegralFunctional`,
  `DirichletCurvature.DirichletCurvatureSpace.abs_weightedIntegralFunctional_le`,
  `DirichletCurvature.greenWeightedSecondDeriv`,
  `DirichletCurvature.continuousOn_greenWeightedSecondDeriv`,
  `DirichletCurvature.memLp_greenWeightedSecondDeriv`,
  `DirichletCurvature.greenWeightedSecondDerivLp`,
  `DirichletCurvature.DirichletCurvatureSpace.weightedIntegralRiesz`,
  `DirichletCurvature.DirichletCurvatureSpace.inner_weightedIntegralRiesz`,
  `DirichletCurvature.DirichletCurvatureSpace.hasDerivWithinAt_deriv1_weightedIntegralRiesz`,
  `DirichletCurvature.DirichletCurvatureSpace.weightedIntegralRiesz_deriv2`,
  `DirichletCurvature.DirichletCurvatureSpace.eq_weightedIntegralRiesz_of_deriv2_ae`,
  `DirichletCurvature.DirichletCurvatureSpace.apply_eq_weightedIntegralRiesz_of_deriv2_ae`.

## References

* Patricia Díaz de Alba, Luisa Fermo, Federica Pes, Giuseppe Rodriguez, *Regularized
  minimal-norm solution of an overdetermined system of first kind integral equations*,
  arXiv:2201.12054 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace DirichletCurvature


/-! ### Section 2: Weighted integral functionals and twice-differentiable Riesz representers -/

section WeightedIntegralRiesz

namespace DirichletCurvatureSpace

variable {a b : ℝ} {hab : a < b}

/-- Uniform pointwise bound `|f y| ≤ (b - a) ^ (3 / 2 : ℝ) * ‖f‖` for every
`f : DirichletCurvatureSpace a b hab` and `y : Icc a b`. -/
theorem abs_apply_le_rpow_mul_norm (f : DirichletCurvatureSpace a b hab) (y : Icc a b) :
    |f y| ≤ (b - a) ^ (3 / 2 : ℝ) * ‖f‖ := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hnorm_K_sq : ‖greenSecondKernelLp a b hab y‖ ^ 2 ≤ (b - a) ^ 3 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr :
        (fun z ↦ ⟪greenSecondKernelLp a b hab y z, greenSecondKernelLp a b hab y z⟫_ℝ)
          =ᵐ[volume.restrict (Icc a b)]
          fun z ↦ (greenSecondKernel a b y z) ^ 2 := by
      filter_upwards [coeFn_greenSecondKernelLp a b hab y] with z hz
      rw [RCLike.inner_apply, conj_trivial, hz, sq]
    rw [integral_congr_ae hcongr, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab.le]
    have hint : IntervalIntegrable (fun z ↦ (greenSecondKernel a b y z) ^ 2) volume a b :=
      ((continuousOn_greenSecondKernel_snd a b y).pow 2).intervalIntegrable_of_Icc hab.le
    calc
      (∫ z in a..b, (greenSecondKernel a b y z) ^ 2)
          ≤ ∫ _ in a..b, (b - a) ^ 2 := by
            refine intervalIntegral.integral_mono_on hab.le hint intervalIntegrable_const
              fun z _ ↦ ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_greenSecondKernel_le hab.le y z) 2
      _ = (b - a) ^ 3 := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            ring
  have hrpow_sq : ((b - a) ^ (3 / 2 : ℝ)) ^ 2 = (b - a) ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hba_pos.le]
    norm_num
  have hnorm_K : ‖greenSecondKernelLp a b hab y‖ ≤ (b - a) ^ (3 / 2 : ℝ) := by
    nlinarith [hnorm_K_sq, hrpow_sq, norm_nonneg (greenSecondKernelLp a b hab y),
      Real.rpow_nonneg hba_pos.le (3 / 2 : ℝ)]
  calc
    |f y| ≤ ‖greenSecondKernelLp a b hab y‖ * ‖f.secondDerivLp‖ :=
      abs_apply_le_norm_mul_norm f y
    _ = ‖greenSecondKernelLp a b hab y‖ * ‖f‖ := by rw [norm_secondDerivLp]
    _ ≤ (b - a) ^ (3 / 2 : ℝ) * ‖f‖ :=
      mul_le_mul_of_nonneg_right hnorm_K (norm_nonneg f)

/-- Continuity of `zeroExtend a b f` on `Icc a b` for `f : DirichletCurvatureSpace a b hab`. -/
theorem continuousOn_zeroExtend (f : DirichletCurvatureSpace a b hab) :
    ContinuousOn (zeroExtend a b f) (Icc a b) := by
  simpa only [uIcc_of_le hab.le] using f.hasCurvatureSobolev.1.continuousOn

/-- Continuity of `f : Icc a b → ℝ` for `f : DirichletCurvatureSpace a b hab`. -/
theorem continuous_coe (f : DirichletCurvatureSpace a b hab) :
    Continuous (f : Icc a b → ℝ) := by
  have hc : Continuous ((Icc a b).domRestrict (zeroExtend a b f)) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_zeroExtend f)
  exact hc.congr fun x ↦ zeroExtend_coe f x

/-- Interval integrability of `y ↦ w y * zeroExtend a b f y` on `a..b` whenever `w` is integrable
on `Icc a b`. -/
theorem intervalIntegrable_mul_zeroExtend {w : ℝ → ℝ} (hw : IntegrableOn w (Icc a b))
    (f : DirichletCurvatureSpace a b hab) :
    IntervalIntegrable (fun y ↦ w y * zeroExtend a b f y) volume a b := by
  have hw_int : IntervalIntegrable w volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (hw.mono_set Ioc_subset_Icc_self)
  have hf_cont : ContinuousOn (zeroExtend a b f) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact continuousOn_zeroExtend f
  exact hw_int.mul_continuousOn hf_cont

private lemma abs_integral_mul_zeroExtend_le {w : ℝ → ℝ} (hw : IntegrableOn w (Icc a b))
    (f : DirichletCurvatureSpace a b hab) :
    |∫ y in a..b, w y * zeroExtend a b f y| ≤
      (b - a) ^ (3 / 2 : ℝ) * (∫ y in a..b, |w y|) * ‖f‖ := by
  have hw_int : IntervalIntegrable w volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (hw.mono_set Ioc_subset_Icc_self)
  have habs_w : IntervalIntegrable (fun y ↦ |w y|) volume a b := hw_int.abs
  have h1 : |∫ y in a..b, w y * zeroExtend a b f y| ≤
      ∫ y in a..b, |w y * zeroExtend a b f y| :=
    intervalIntegral.abs_integral_le_integral_abs hab.le
  have h2 : (∫ y in a..b, |w y * zeroExtend a b f y|) ≤
      ∫ y in a..b, |w y| * ((b - a) ^ (3 / 2 : ℝ) * ‖f‖) := by
    refine intervalIntegral.integral_mono_on hab.le
      (intervalIntegrable_mul_zeroExtend hw f).abs
      (habs_w.mul_const _) fun y hy ↦ ?_
    rw [abs_mul, zeroExtend_of_mem f hy]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_rpow_mul_norm f ⟨y, hy⟩) (abs_nonneg (w y))
  calc
    |∫ y in a..b, w y * zeroExtend a b f y|
        ≤ ∫ y in a..b, |w y| * ((b - a) ^ (3 / 2 : ℝ) * ‖f‖) := h1.trans h2
    _ = (∫ y in a..b, |w y|) * ((b - a) ^ (3 / 2 : ℝ) * ‖f‖) :=
        intervalIntegral.integral_mul_const _ _
    _ = (b - a) ^ (3 / 2 : ℝ) * (∫ y in a..b, |w y|) * ‖f‖ := by ring

/-- **Weighted integral continuous linear functional** $I_w \colon W([a, b]) \to \mathbb{R}$,
sending $f \in W([a, b])$ to $\int_a^b w(y)\,f(y)\,dy$ for $w \in L^1([a, b])$. -/
def weightedIntegralFunctional (a b : ℝ) (hab : a < b) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc a b)) :
    DirichletCurvatureSpace a b hab →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ y in a..b, w y * zeroExtend a b f y
      map_add' := fun f g ↦ by
        have hcongr : (fun y ↦ w y * zeroExtend a b ⇑(f + g) y) =
            (fun y ↦ w y * zeroExtend a b f y + w y * zeroExtend a b g y) := by
          ext y
          rw [RKHS.coe_add, zeroExtend_add, Pi.add_apply, mul_add]
        rw [hcongr, intervalIntegral.integral_add
          (intervalIntegrable_mul_zeroExtend hw f)
          (intervalIntegrable_mul_zeroExtend hw g)]
      map_smul' := fun c f ↦ by
        have hcongr : (fun y ↦ w y * zeroExtend a b ⇑(c • f) y) =
            fun y ↦ c * (w y * zeroExtend a b f y) := by
          ext y
          rw [RKHS.coe_smul, zeroExtend_smul, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hcongr, intervalIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    ((b - a) ^ (3 / 2 : ℝ) * ∫ y in a..b, |w y|)
    (fun f ↦ by
      rw [Real.norm_eq_abs]
      exact abs_integral_mul_zeroExtend_le hw f)

@[simp]
theorem weightedIntegralFunctional_apply {w : ℝ → ℝ} (hw : IntegrableOn w (Icc a b))
    (f : DirichletCurvatureSpace a b hab) :
    weightedIntegralFunctional a b hab hw f = ∫ y in a..b, w y * zeroExtend a b f y := rfl

/-- Set-integral representation of `weightedIntegralFunctional` directly over the subtype
`Icc a b`. -/
theorem weightedIntegralFunctional_eq_integral_Icc {w : ℝ → ℝ} (hw : IntegrableOn w (Icc a b))
    (f : DirichletCurvatureSpace a b hab) :
    weightedIntegralFunctional a b hab hw f =
      ∫ y in Icc a b, w y * zeroExtend a b f y := by
  rw [weightedIntegralFunctional_apply, intervalIntegral.integral_of_le hab.le,
    integral_Icc_eq_integral_Ioc]

/-- **Norm bound for the weighted integral functional**:
`|weightedIntegralFunctional a b hab hw f| ≤ (b - a) ^ (3 / 2 : ℝ) * (∫ y in a..b, |w y|) * ‖f‖`. -/
theorem abs_weightedIntegralFunctional_le {w : ℝ → ℝ} (hw : IntegrableOn w (Icc a b))
    (f : DirichletCurvatureSpace a b hab) :
    |weightedIntegralFunctional a b hab hw f| ≤
      (b - a) ^ (3 / 2 : ℝ) * (∫ y in a..b, |w y|) * ‖f‖ :=
  abs_integral_mul_zeroExtend_le hw f

end DirichletCurvatureSpace

/-- Green-weighted second-derivative profile $H_w(z) = \int_a^b K_{a,b}(y, z)\,w(y)\,dy$
associated to a weight $w \colon \mathbb{R} \to \mathbb{R}$. -/
def greenWeightedSecondDeriv (a b : ℝ) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ y in a..b, greenSecondKernel a b y z * w y

/-- Definitional unfolding of `greenWeightedSecondDeriv`. -/
theorem greenWeightedSecondDeriv_def (a b : ℝ) (w : ℝ → ℝ) (z : ℝ) :
    greenWeightedSecondDeriv a b w z = ∫ y in a..b, greenSecondKernel a b y z * w y := rfl

@[simp]
theorem greenWeightedSecondDeriv_left (a b : ℝ) (w : ℝ → ℝ) :
    greenWeightedSecondDeriv a b w a = 0 := by
  simp [greenWeightedSecondDeriv]

@[simp]
theorem greenWeightedSecondDeriv_right (a b : ℝ) (w : ℝ → ℝ) :
    greenWeightedSecondDeriv a b w b = 0 := by
  simp [greenWeightedSecondDeriv]

/-- Continuity of `greenWeightedSecondDeriv a b w` on `Icc a b` for `a ≤ b` and
`w` integrable on `Icc a b`. -/
theorem continuousOn_greenWeightedSecondDeriv {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc a b)) :
    ContinuousOn (greenWeightedSecondDeriv a b w) (Icc a b) := by
  have heq : EqOn
      (fun z ↦ ∫ y, greenSecondKernel a b y z * w y ∂(volume.restrict (Icc a b)))
      (greenWeightedSecondDeriv a b w) (Icc a b) :=
    fun z _ ↦ by
      dsimp only
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        ← greenWeightedSecondDeriv_def]
  refine (MeasureTheory.continuousOn_of_dominated
      (F := fun z y ↦ greenSecondKernel a b y z * w y)
      (μ := volume.restrict (Icc a b))
      (bound := fun y ↦ (b - a) * ‖w y‖) ?_ ?_ ?_ ?_).congr heq.symm
  · intro z _
    exact ((continuousOn_greenSecondKernel_fst a b z).aestronglyMeasurable measurableSet_Icc).mul
      hw.aestronglyMeasurable
  · intro z _
    exact Eventually.of_forall fun y ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_greenSecondKernel_le hab y z) (norm_nonneg (w y))
  · exact hw.norm.const_mul (b - a)
  · exact Eventually.of_forall fun y ↦
      (continuousOn_greenSecondKernel_snd a b y).mul continuousOn_const

/-- `L²([a, b])` membership of `greenWeightedSecondDeriv a b w` for `a ≤ b` and
`w` integrable on `Icc a b`. -/
theorem memLp_greenWeightedSecondDeriv {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc a b)) :
    MemLp (greenWeightedSecondDeriv a b w) 2 (volume.restrict (Icc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_greenWeightedSecondDeriv hab hw)
  refine MemLp.of_bound
    ((continuousOn_greenWeightedSecondDeriv hab hw).aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  exact hC z hz

/-- Equivalence class of `greenWeightedSecondDeriv a b w` in `L²([a, b])`. -/
def greenWeightedSecondDerivLp (a b : ℝ) (hab : a < b) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc a b)) :
    Lp ℝ 2 (volume.restrict (Icc a b)) :=
  (memLp_greenWeightedSecondDeriv hab.le hw).toLp (greenWeightedSecondDeriv a b w)

/-- Definitional unfolding of `greenWeightedSecondDerivLp`. -/
theorem greenWeightedSecondDerivLp_def (a b : ℝ) (hab : a < b) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc a b)) :
    greenWeightedSecondDerivLp a b hab hw =
      (memLp_greenWeightedSecondDeriv hab.le hw).toLp (greenWeightedSecondDeriv a b w) := rfl

/-- Almost-everywhere representation of `greenWeightedSecondDerivLp` on `Icc a b`. -/
theorem coeFn_greenWeightedSecondDerivLp (a b : ℝ) (hab : a < b) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc a b)) :
    (greenWeightedSecondDerivLp a b hab hw : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)]
      greenWeightedSecondDeriv a b w :=
  (memLp_greenWeightedSecondDeriv hab.le hw).coeFn_toLp

namespace DirichletCurvatureSpace

variable {a b : ℝ} {hab : a < b}

/-- **Riesz representer of the weighted integral functional** $I_w$ in $W([a, b])$, constructed
explicitly as $\eta_w = S_{a,b}(H_w)$. -/
def weightedIntegralRiesz (a b : ℝ) (hab : a < b) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc a b)) : DirichletCurvatureSpace a b hab :=
  greenSolve a b hab (greenWeightedSecondDerivLp a b hab hw)

/-- Definitional unfolding of `weightedIntegralRiesz`. -/
theorem weightedIntegralRiesz_def (a b : ℝ) (hab : a < b) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc a b)) :
    weightedIntegralRiesz a b hab hw =
      greenSolve a b hab (greenWeightedSecondDerivLp a b hab hw) := rfl

@[simp]
theorem secondDerivLp_weightedIntegralRiesz {w : ℝ → ℝ} (hw : IntegrableOn w (Icc a b)) :
    (weightedIntegralRiesz a b hab hw).secondDerivLp =
      greenWeightedSecondDerivLp a b hab hw :=
  secondDerivLp_greenSolve _

/-- **Riesz representation identity** for `weightedIntegralRiesz`:
`⟪weightedIntegralRiesz a b hab hw, f⟫_ℝ = weightedIntegralFunctional a b hab hw f`
(i.e. `∫ y in a..b, w y * zeroExtend a b f y`). -/
theorem inner_weightedIntegralRiesz {w : ℝ → ℝ} (hw : IntegrableOn w (Icc a b))
    (f : DirichletCurvatureSpace a b hab) :
    ⟪weightedIntegralRiesz a b hab hw, f⟫_ℝ =
      ∫ y in a..b, w y * zeroExtend a b f y := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  change ⟪(weightedIntegralRiesz a b hab hw).secondDerivLp, f.secondDerivLp⟫_ℝ = _
  rw [secondDerivLp_weightedIntegralRiesz, L2.inner_def]
  have hcongr_in :
      (fun z ↦ ⟪greenWeightedSecondDerivLp a b hab hw z, f.secondDerivLp z⟫_ℝ)
        =ᵐ[volume.restrict (Icc a b)]
        fun z ↦ greenWeightedSecondDeriv a b w z * f.deriv2 z := by
    filter_upwards [coeFn_greenWeightedSecondDerivLp a b hab hw,
      coeFn_secondDerivLp f] with z hz1 hz2
    rw [RCLike.inner_apply, conj_trivial, mul_comm, hz1, hz2]
  rw [integral_congr_ae hcongr_in, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le]
  let G : ℝ → ℝ → ℝ := fun y z ↦ greenSecondKernel a b y z * w y * f.deriv2 z
  have hf2_icc : IntegrableOn f.deriv2 (Icc a b) :=
    f.hasCurvatureSobolev.2.2.integrable one_le_two
  have hf2_ioc : IntegrableOn f.deriv2 (Ioc a b) :=
    hf2_icc.mono_set Ioc_subset_Icc_self
  have hw_ioc : IntegrableOn w (Ioc a b) :=
    hw.mono_set Ioc_subset_Icc_self
  have hG_int : IntegrableOn (Function.uncurry G) (uIoc a b ×ˢ uIoc a b) := by
    rw [uIoc_of_le hab.le]
    have hdom : IntegrableOn (fun p : ℝ × ℝ ↦ ((b - a) * ‖w p.1‖) * ‖f.deriv2 p.2‖)
        (Ioc a b ×ˢ Ioc a b) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (hw_ioc.norm.const_mul (b - a)).mul_prod hf2_ioc.norm
    have hmeas_K : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ greenSecondKernel a b p.1 p.2)
        (volume.restrict (Ioc a b ×ˢ Ioc a b)) :=
      ((continuousOn_greenSecondKernel a b).mono
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).aestronglyMeasurable
        (measurableSet_Ioc.prod measurableSet_Ioc)
    have hmeas_w : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ w p.1)
        (volume.restrict (Ioc a b ×ˢ Ioc a b)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hw_ioc.aestronglyMeasurable.comp_fst
    have hmeas_f2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f.deriv2 p.2)
        (volume.restrict (Ioc a b ×ˢ Ioc a b)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hf2_ioc.aestronglyMeasurable.comp_snd
    refine hdom.mono' ((hmeas_K.mul hmeas_w).mul hmeas_f2) ?_
    filter_upwards with p
    dsimp only [Function.uncurry, G]
    rw [norm_mul, norm_mul, Real.norm_eq_abs (greenSecondKernel a b p.1 p.2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_greenSecondKernel_le hab.le p.1 p.2) (norm_nonneg _))
      (norm_nonneg _)
  have hL : (∫ z in a..b, greenWeightedSecondDeriv a b w z * f.deriv2 z) =
      ∫ z in a..b, ∫ y in a..b, G y z := by
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    dsimp only [G, greenWeightedSecondDeriv]
    rw [← intervalIntegral.integral_mul_const]
  have hR : (∫ y in a..b, ∫ z in a..b, G y z) =
      ∫ y in a..b, w y * zeroExtend a b f y := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hab.le] at hy
    dsimp only [G]
    have hpull : (fun z ↦ greenSecondKernel a b y z * w y * f.deriv2 z) =
        fun z ↦ w y * (greenSecondKernel a b y z * f.deriv2 z) := by
      ext z; ring
    rw [hpull, intervalIntegral.integral_const_mul, zeroExtend_of_mem f hy,
      ← apply_eq_integral_greenSecondKernel f ⟨y, hy⟩]
  rw [hL, (MeasureTheory.intervalIntegral_intervalIntegral_swap hG_int).symm, hR]

/-- Identification of `⟪weightedIntegralRiesz a b hab hw, f⟫_ℝ` with
`weightedIntegralFunctional a b hab hw f`. -/
theorem inner_weightedIntegralRiesz_eq_functional {w : ℝ → ℝ} (hw : IntegrableOn w (Icc a b))
    (f : DirichletCurvatureSpace a b hab) :
    ⟪weightedIntegralRiesz a b hab hw, f⟫_ℝ = weightedIntegralFunctional a b hab hw f :=
  inner_weightedIntegralRiesz hw f

/-- Everywhere relative differentiability of `(weightedIntegralRiesz a b hab hw).deriv1` on
`Icc a b` with relative derivative `greenWeightedSecondDeriv a b w z`. -/
theorem hasDerivWithinAt_deriv1_weightedIntegralRiesz {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc a b)) {z : ℝ} (hz : z ∈ Icc a b) :
    HasDerivWithinAt (weightedIntegralRiesz a b hab hw).deriv1
      (greenWeightedSecondDeriv a b w z) (Icc a b) z :=
  (hasDerivWithinAt_deriv1_greenSolve_of_continuousOn
    (greenWeightedSecondDerivLp a b hab hw)
    (continuousOn_greenWeightedSecondDeriv hab.le hw)
    (coeFn_greenWeightedSecondDerivLp a b hab hw)).1 z hz

/-- Everywhere evaluation of `(weightedIntegralRiesz a b hab hw).deriv2` on `Icc a b` as
`greenWeightedSecondDeriv a b w z`. -/
theorem weightedIntegralRiesz_deriv2 {w : ℝ → ℝ} (hw : IntegrableOn w (Icc a b))
    {z : ℝ} (hz : z ∈ Icc a b) :
    (weightedIntegralRiesz a b hab hw).deriv2 z = greenWeightedSecondDeriv a b w z :=
  (hasDerivWithinAt_deriv1_greenSolve_of_continuousOn
    (greenWeightedSecondDerivLp a b hab hw)
    (continuousOn_greenWeightedSecondDeriv hab.le hw)
    (coeFn_greenWeightedSecondDerivLp a b hab hw)).2 z hz

/-- **Boundary-value characterization of closed-form Riesz representers**: if `F : ℝ → ℝ` belongs
to `HasDirichletCurvature a b` and its iterated relative second derivative agrees almost everywhere
on `[a, b]` with `greenWeightedSecondDeriv a b w`, then `ofHasDirichletCurvature hF` equals
`weightedIntegralRiesz a b hab hw`. -/
theorem eq_weightedIntegralRiesz_of_deriv2_ae {w : ℝ → ℝ} (hw : IntegrableOn w (Icc a b))
    {F : ℝ → ℝ} (hF : HasDirichletCurvature a b F)
    (hD2 : derivWithin (derivWithin F (Icc a b)) (Icc a b) =ᵐ[volume.restrict (Icc a b)]
      greenWeightedSecondDeriv a b w) :
    ofHasDirichletCurvature (hab := hab) hF = weightedIntegralRiesz a b hab hw := by
  apply secondDerivLp_injective
  rw [secondDerivLp_ofHasDirichletCurvature, secondDerivLp_weightedIntegralRiesz]
  apply Lp.ext
  exact hF.2.2.2.2.coeFn_toLp.trans
    (hD2.trans (coeFn_greenWeightedSecondDerivLp a b hab hw).symm)

/-- Pointwise form of `eq_weightedIntegralRiesz_of_deriv2_ae` on `Icc a b`. -/
theorem apply_eq_weightedIntegralRiesz_of_deriv2_ae {w : ℝ → ℝ} (hw : IntegrableOn w (Icc a b))
    {F : ℝ → ℝ} (hF : HasDirichletCurvature a b F)
    (hD2 : derivWithin (derivWithin F (Icc a b)) (Icc a b) =ᵐ[volume.restrict (Icc a b)]
      greenWeightedSecondDeriv a b w)
    (t : Icc a b) :
    F t = weightedIntegralRiesz a b hab hw t := by
  rw [← ofHasDirichletCurvature_apply (hab := hab) hF t,
    eq_weightedIntegralRiesz_of_deriv2_ae hw hF hD2]

end DirichletCurvatureSpace

end WeightedIntegralRiesz

end DirichletCurvature
