module

public import PaperLib.Analysis.PDE.FractionalHeatOperator
public import PaperLib.Analysis.PDE.MarchaudAbelIdentity
public import PaperLib.Analysis.PDE.ParabolicHolder
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.PDE.HeatKernel.Derivatives

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# Backward Heat Semigroup and Commutation for the Fractional Heat Operator

For a finite-dimensional real inner product space `E` and fractional order `s ∈ (0, 1)`, this module
develops the backward Gaussian heat semigroup `FractionalHeat.heatBackward`, heat-kernel moment and
$L^1$ time-difference constants, exact commutation with the one-dimensional Marchaud tail operator
`FractionalHeat.marchaudTail`, and space-time smooth mollification stability for
`FractionalHeat.masterOperator`, proved under standard Lean axioms.

## Main declarations

* `FractionalHeat.integral_heatKernel_mul_norm_sq_le`:
  second spatial moment bound for `TauCeti.heatKernel` via `TauCeti.heatKernelMoment`.
* `FractionalHeat.heatSubL1Const`, `FractionalHeat.heatSubL1Const_pos`,
  `FractionalHeat.integral_abs_heatKernel_sub_le`: $L^1$ time-difference constant and bound for
  `TauCeti.heatKernel`.
* `FractionalHeat.heatBackward`, `FractionalHeat.heatBackward_semigroup`,
  `FractionalHeat.abs_heatBackward_le`, `FractionalHeat.abs_heatBackward_sub_self_le`,
  `FractionalHeat.abs_heatBackward_sub_le`, `FractionalHeat.heatBackward_const`: backward heat
  semigroup evolution, contraction, continuity, semigroup composition, and global Lipschitz
  regularity.
* `FractionalHeat.marchaudTail_heatBackward_zero_eq`, `FractionalHeat.marchaudTail_heatBackward_eq`:
  commutation between `marchaudTail s` and `heatBackward`.
* `FractionalHeat.exists_mollify_smooth_bounds`, `FractionalHeat.abs_masterOperator_mollify_le`,
  `FractionalHeat.continuous_masterOperator_of_smooth_bounds`: smooth space-time mollification
  bounds and global `|masterOperator s u_k| ≤ MF` preservation.

## Source correspondence

* Literature references: M. Riesz, *Acta Math.* 81 (1949), 1--223; L. Caffarelli & L. Silvestre,
  in *Advances in Analysis: The Legacy of Elias M. Stein*, Princeton Math. Ser., vol. 50,
  Princeton Univ. Press, 2014, 63--83; P. R. Stinga & J. L. Torrea, *SIAM J. Math. Anal.* 49
  (2017), 3893--3924.
* `FractionalHeat.heatSubL1Const`, `FractionalHeat.heatSubL1Const_def`,
  `FractionalHeat.heatBackward`, `FractionalHeat.heatBackward_def`,
  `FractionalHeat.heatBackward_zero`, `FractionalHeat.heatBackward_pos`.
* `FractionalHeat.integral_heatKernel_mul_norm_sq_le`,
  `FractionalHeat.heatSubL1Const_pos`, `FractionalHeat.integral_abs_heatKernel_sub_le`.
* `FractionalHeat.heatBackward_const`,
  `FractionalHeat.abs_heatBackward_le`, `FractionalHeat.continuous_heatBackward`,
  `FractionalHeat.continuousOn_heatBackward_Ioi_prod`, `FractionalHeat.heatBackward_semigroup`,
  `FractionalHeat.abs_heatBackward_sub_self_le`, `FractionalHeat.abs_heatBackward_sub_le`.
* `FractionalHeat.marchaudTail_heatBackward_zero_eq`,
  `FractionalHeat.marchaudTail_heatBackward_eq`.
* `FractionalHeat.exists_mollify_smooth_bounds`,
  `FractionalHeat.abs_masterOperator_mollify_le`,
  `FractionalHeat.continuous_masterOperator_of_smooth_bounds`.

## References

* Wenxiong Chen, Lingwei Ma, *Gibbons' conjecture for entire solutions of master equations*,
  arXiv:2304.07888 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FractionalHeat

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### Helper Bounds and Heat-Kernel Moment Constants -/

private lemma abs_sub_le_two_mul {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) : |a - b| ≤ 2 * M :=
  abs_le.mpr ⟨by linarith [(abs_le.mp ha).1, (abs_le.mp hb).2],
    by linarith [(abs_le.mp ha).2, (abs_le.mp hb).1]⟩

private lemma abs_two_sub_sub_div_two_le {a b c M : ℝ}
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) : |2 * a - b - c| / 2 ≤ 2 * M := by
  have := abs_le.mp ha; have := abs_le.mp hb; have := abs_le.mp hc
  rw [div_le_iff₀ zero_lt_two]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_symm_split (a b c d : ℝ) :
    |2 * a - b - c| / 2 ≤ |a - d| + |b + c - 2 * d| / 2 := by
  rw [show 2 * a - b - c = 2 * (a - d) - (b + c - 2 * d) by ring]
  have h := (abs_sub (2 * (a - d)) (b + c - 2 * d)).trans_eq
    (by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num])
  linarith

section HeatMoment

/-- $L^1$ time-difference constant for `TauCeti.heatKernel` on `E`, selected from
`TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le`. -/
def heatSubL1Const (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  Classical.choose
    (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (E := E) 0 le_rfl)

/-- Definitional equation for `heatSubL1Const`. -/
theorem heatSubL1Const_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    heatSubL1Const E = Classical.choose
      (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (E := E) 0
        le_rfl) := by
  rfl

/-- Strict positivity of `heatSubL1Const E`. -/
theorem heatSubL1Const_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < heatSubL1Const E :=
  (Classical.choose_spec
    (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (E := E) 0 le_rfl)).1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Second-moment upper bound `∫ y, K_δ(y) * ‖y‖^2 ≤ (TauCeti.heatKernelMoment E 2 : ℝ) * δ`
for `δ > 0`. -/
theorem integral_heatKernel_mul_norm_sq_le {δ : ℝ} (hδ : 0 < δ) :
    ∫ y : E, TauCeti.heatKernel δ y * ‖y‖ ^ 2 ≤ (TauCeti.heatKernelMoment E 2 : ℝ) * δ := by
  have hsc := TauCeti.integral_norm_iteratedFDeriv_heatKernel_mul_rpow (E := E) hδ 0 2
  have heq : ∀ t : ℝ, 0 < t →
      (fun y : E ↦ ‖iteratedFDeriv ℝ 0 (TauCeti.heatKernel t : E → ℝ) y‖ * ‖y‖ ^ (2 : ℝ))
        = fun y : E ↦ TauCeti.heatKernel t y * ‖y‖ ^ 2 := fun t ht ↦ by
    ext y; rw [norm_iteratedFDeriv_zero,
      Real.norm_of_nonneg (TauCeti.heatKernel_pos ht y).le, Real.rpow_two]
  rw [heq δ hδ, heq 1 one_pos, show (((2 : ℝ) - ((0 : ℕ) : ℝ)) / 2) = 1 by norm_num,
    Real.rpow_one, mul_comm] at hsc
  refine hsc.le.trans_eq ?_
  rw [TauCeti.coe_heatKernelMoment]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only; rw [NNReal.coe_ofNat, Real.rpow_two, mul_comm])

/-- $L^1$ time-difference bound for `TauCeti.heatKernel`: for `0 < a ≤ b ≤ 2 * a`,
`∫ y, |K_b(y) - K_a(y)| ≤ heatSubL1Const E * (b - a) * a⁻¹`. -/
theorem integral_abs_heatKernel_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb2 : b ≤ 2 * a) :
    ∫ y : E, |TauCeti.heatKernel b y - TauCeti.heatKernel a y| ≤
      heatSubL1Const E * (b - a) * a⁻¹ := by
  have hb : 0 < b := ha.trans_le hab
  have hspec := (Classical.choose_spec
    (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (E := E) 0
      le_rfl)).2 a b ha hab hb2
  have hpt : ∀ y : E, |TauCeti.heatKernel b y - TauCeti.heatKernel a y| ≤
      ‖iteratedFDeriv ℝ 0 (TauCeti.heatKernel b) y - iteratedFDeriv ℝ 0 (TauCeti.heatKernel a) y‖ *
        ‖y‖ ^ (0 : ℝ) := fun y ↦ by
    have hev : (iteratedFDeriv ℝ 0 (TauCeti.heatKernel b) y -
        iteratedFDeriv ℝ 0 (TauCeti.heatKernel a) y) 0 =
        TauCeti.heatKernel b y - TauCeti.heatKernel a y := by simp [iteratedFDeriv_zero_apply]
    simpa [hev, Real.norm_eq_abs] using ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 0 (TauCeti.heatKernel b) y - iteratedFDeriv ℝ 0 (TauCeti.heatKernel a) y)
      (0 : Fin 0 → E)
  have hint_r : Integrable (fun y : E ↦ ‖iteratedFDeriv ℝ 0 (TauCeti.heatKernel b) y -
      iteratedFDeriv ℝ 0 (TauCeti.heatKernel a) y‖ * ‖y‖ ^ (0 : ℝ)) volume := by
    simp_rw [Real.rpow_zero, mul_one]
    exact ((TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow (E := E) hb 0 le_rfl).add
      (TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow (E := E) ha 0 le_rfl)).mono'
      (((TauCeti.contDiff_heatKernel (k := (⊤ : WithTop ℕ∞)) b).continuous_iteratedFDeriv
        (E := E) (m := 0) (by simp)).sub ((TauCeti.contDiff_heatKernel (k := (⊤ : WithTop ℕ∞))
        a).continuous_iteratedFDeriv (E := E) (m := 0) (by simp))).norm.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        simp_rw [Pi.add_apply, Real.rpow_zero, mul_one, norm_norm]; exact norm_sub_le _ _)
  exact (integral_mono ((TauCeti.integrable_heatKernel (E := E) hb).sub
    (TauCeti.integrable_heatKernel (E := E) ha)).abs hint_r hpt).trans ((by
      rw [show ((0 : ℝ) - (0 : ℕ) - 2) / 2 = -1 by norm_num, Real.rpow_neg_one] :
      a ^ (((0 : ℝ) - (0 : ℕ) - 2) / 2) = a⁻¹) ▸ hspec)

end HeatMoment

/-! ### Backward Heat Semigroup, Commutation, and Mollification -/

section HeatSemigroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_heatKernel (δ : ℝ) : Continuous (TauCeti.heatKernel δ : E → ℝ) :=
  (TauCeti.contDiff_heatKernel (k := 0) δ).continuous

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_sub_slice (x : E) (τ : ℝ) : Continuous (fun y : E ↦ (x - y, τ)) :=
  (continuous_const.sub continuous_id).prodMk continuous_const

/-- Backward Gaussian heat-semigroup evolution on space-time profiles `v : E × ℝ → ℝ`: for
`δ > 0`, `heatBackward v δ (x, t) = ∫ y, K_δ(y) * v (x - y, t - δ)`, and `v (x, t)` for
`δ ≤ 0`. -/
def heatBackward (v : E × ℝ → ℝ) (δ : ℝ) (p : E × ℝ) : ℝ :=
  if 0 < δ then ∫ y : E, TauCeti.heatKernel δ y * v (p.1 - y, p.2 - δ) else v p

/-- Definitional equation for `heatBackward`. -/
theorem heatBackward_def :
    heatBackward (E := E) = fun (v : E × ℝ → ℝ) (δ : ℝ) (p : E × ℝ) ↦
      if 0 < δ then ∫ y : E, TauCeti.heatKernel δ y * v (p.1 - y, p.2 - δ) else v p := by
  rfl

/-- Evaluation of `heatBackward` at step `δ = 0`. -/
@[simp]
theorem heatBackward_zero (v : E × ℝ → ℝ) (p : E × ℝ) : heatBackward v 0 p = v p := by
  simp [heatBackward]

/-- Integral representation of `heatBackward` for `δ > 0`. -/
theorem heatBackward_pos (v : E × ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (p : E × ℝ) :
    heatBackward v δ p = ∫ y : E, TauCeti.heatKernel δ y * v (p.1 - y, p.2 - δ) := by
  simp [heatBackward, hδ]

/-- Constant profiles are fixed points of `heatBackward` for every `δ : ℝ`. -/
theorem heatBackward_const (c δ : ℝ) (p : E × ℝ) :
    heatBackward (fun _ : E × ℝ ↦ c) δ p = c := by
  by_cases hδ : 0 < δ
  · rw [heatBackward_pos _ hδ, integral_mul_const, TauCeti.integral_heatKernel hδ, one_mul]
  · simp [heatBackward, hδ]

private lemma integrable_heatKernel_mul {g : E → ℝ} (hg : Continuous g) {C : ℝ}
    (hbd : ∀ y, |g y| ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun y : E ↦ TauCeti.heatKernel δ y * g y) volume :=
  ((TauCeti.integrable_heatKernel (E := E) hδ).const_mul C).mono'
    ((continuous_heatKernel δ).mul hg).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hδ y), mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd y) (TauCeti.heatKernel_pos hδ y).le)

private lemma abs_integral_heatKernel_mul_le {g : E → ℝ} (hg : Continuous g) {C : ℝ}
    (hbd : ∀ y, |g y| ≤ C) {δ : ℝ} (hδ : 0 < δ) : |∫ y : E, TauCeti.heatKernel δ y * g y| ≤ C :=
  abs_integral_le_integral_abs.trans ((integral_mono (integrable_heatKernel_mul hg hbd hδ).abs
    ((TauCeti.integrable_heatKernel (E := E) hδ).const_mul C) fun y ↦ by
      rw [abs_mul, abs_of_pos (TauCeti.heatKernel_pos hδ y), mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd y) (TauCeti.heatKernel_pos hδ y).le).trans_eq
    (by rw [integral_const_mul, TauCeti.integral_heatKernel hδ, mul_one]))

private lemma integrable_heatBackward_slice {v : E × ℝ → ℝ} (hv_cont : Continuous v)
    {M₀ : ℝ} (hv_bdd : ∀ q, |v q| ≤ M₀) {δ : ℝ} (hδ : 0 < δ) (p : E × ℝ) :
    Integrable (fun y : E ↦ TauCeti.heatKernel δ y * v (p.1 - y, p.2 - δ)) volume :=
  integrable_heatKernel_mul (hv_cont.comp (continuous_sub_slice p.1 (p.2 - δ)))
    (fun _ ↦ hv_bdd _) hδ

private lemma integral_heatKernel_mul_symm (δ : ℝ) {g : E → ℝ}
    (hg_int : Integrable (fun y : E ↦ TauCeti.heatKernel δ y * g y) volume) :
    (∫ y : E, TauCeti.heatKernel δ y * g y) =
      (1 / 2 : ℝ) * ∫ y : E, TauCeti.heatKernel δ y * (g y + g (-y)) := by
  have hneg : ∀ y : E, TauCeti.heatKernel δ (-y) * g (-y) = TauCeti.heatKernel δ y * g (-y) :=
    fun y ↦ by rw [TauCeti.heatKernel_neg]
  have hg_neg : Integrable (fun y : E ↦ TauCeti.heatKernel δ y * g (-y)) volume :=
    (((Measure.measurePreserving_neg (volume : Measure E)).integrable_comp_emb
      (Homeomorph.neg E).measurableEmbedding).mpr hg_int).congr (Eventually.of_forall hneg)
  have hneg_eq : (∫ y : E, TauCeti.heatKernel δ y * g y) =
      ∫ y : E, TauCeti.heatKernel δ y * g (-y) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure E)).integral_comp
      (Homeomorph.neg E).measurableEmbedding (fun y : E ↦ TauCeti.heatKernel δ y * g y)]
    exact integral_congr_ae (Eventually.of_forall hneg)
  have hsum : 2 * (∫ y : E, TauCeti.heatKernel δ y * g y) =
      ∫ y : E, TauCeti.heatKernel δ y * (g y + g (-y)) := by
    rw [two_mul]; nth_rw 2 [hneg_eq]; rw [← integral_add hg_int hg_neg]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  linarith

/-- Uniform $L^\infty$ contraction for `heatBackward`. -/
theorem abs_heatBackward_le {v : E × ℝ → ℝ} (hv_cont : Continuous v)
    {M₀ : ℝ} (hv_bdd : ∀ q, |v q| ≤ M₀) (δ : ℝ) (p : E × ℝ) : |heatBackward v δ p| ≤ M₀ := by
  by_cases hδ : 0 < δ
  · rw [heatBackward_pos v hδ]; exact abs_integral_heatKernel_mul_le
      (hv_cont.comp (continuous_sub_slice p.1 (p.2 - δ))) (fun _ ↦ hv_bdd _) hδ
  · simp only [heatBackward, hδ, ↓reduceIte]; exact hv_bdd p

/-- Continuity of `heatBackward v δ` on `E × ℝ` for fixed `δ > 0`. -/
theorem continuous_heatBackward {v : E × ℝ → ℝ} (hv_cont : Continuous v)
    {M₀ : ℝ} (hv_bdd : ∀ q, |v q| ≤ M₀) {δ : ℝ} (hδ : 0 < δ) : Continuous (heatBackward v δ) := by
  rw [show heatBackward v δ = fun p ↦ ∫ y : E, TauCeti.heatKernel δ y * v (p.1 - y, p.2 - δ) from
    funext (heatBackward_pos v hδ)]
  refine continuous_of_dominated (bound := fun y : E ↦ M₀ * TauCeti.heatKernel δ y)
    (fun p ↦ (integrable_heatBackward_slice hv_cont hv_bdd hδ p).aestronglyMeasurable)
    (fun _ ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hδ y), mul_comm]
      exact mul_le_mul_of_nonneg_right (hv_bdd _) (TauCeti.heatKernel_pos hδ y).le)
    ((TauCeti.integrable_heatKernel (E := E) hδ).const_mul M₀) (Eventually.of_forall fun _ ↦
      continuous_const.mul (hv_cont.comp ((continuous_fst.sub continuous_const).prodMk
        (continuous_snd.sub continuous_const))))

/-- Semigroup composition law `heatBackward (heatBackward v δ₁) δ₂ p = heatBackward v (δ₁ + δ₂) p`
for `δ₁, δ₂ > 0`. -/
theorem heatBackward_semigroup {v : E × ℝ → ℝ} (hv_cont : Continuous v)
    {M₀ : ℝ} (hv_bdd : ∀ q, |v q| ≤ M₀) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (p : E × ℝ) :
    heatBackward (heatBackward v δ₁) δ₂ p = heatBackward v (δ₁ + δ₂) p := by
  rw [heatBackward_pos (heatBackward v δ₁) hδ₂ p, heatBackward_pos v (add_pos hδ₁ hδ₂) p]
  have hk_cont : Continuous (fun zw : E × E ↦
      TauCeti.heatKernel δ₂ zw.1 * TauCeti.heatKernel δ₁ (zw.2 - zw.1)) :=
    ((continuous_heatKernel δ₂).comp continuous_fst).mul
      ((continuous_heatKernel δ₁).comp (continuous_snd.sub continuous_fst))
  have hkern_prod : Integrable (fun zw : E × E ↦
      TauCeti.heatKernel δ₂ zw.1 * TauCeti.heatKernel δ₁ (zw.2 - zw.1)) (volume.prod volume) :=
    (integrable_prod_iff hk_cont.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun z ↦
      ((((measurePreserving_sub_right (volume : Measure E) z).integrable_comp_emb
        (Homeomorph.subRight z).measurableEmbedding).mpr
          (TauCeti.integrable_heatKernel (E := E) hδ₁)).const_mul (TauCeti.heatKernel δ₂ z)).congr
        (Eventually.of_forall fun _ ↦ rfl),
      (TauCeti.integrable_heatKernel (E := E) hδ₂).congr (Eventually.of_forall fun z ↦ by
        simp_rw [Real.norm_of_nonneg (mul_nonneg (TauCeti.heatKernel_pos hδ₂ z).le
          (TauCeti.heatKernel_pos hδ₁ (_ : E)).le), integral_const_mul,
          (measurePreserving_sub_right (volume : Measure E) z).integral_comp
            (Homeomorph.subRight z).measurableEmbedding (TauCeti.heatKernel δ₁ : E → ℝ),
          TauCeti.integral_heatKernel hδ₁, mul_one])⟩
  have hF_int : Integrable (fun zw : E × E ↦ (TauCeti.heatKernel δ₂ zw.1 *
      TauCeti.heatKernel δ₁ (zw.2 - zw.1)) * v (p.1 - zw.2, p.2 - (δ₁ + δ₂)))
      (volume.prod volume) :=
    (hkern_prod.const_mul M₀).mono' (hk_cont.mul (hv_cont.comp
      ((continuous_const.sub continuous_snd).prodMk continuous_const))).aestronglyMeasurable
      (Eventually.of_forall fun zw ↦ by
        have hk := mul_nonneg (TauCeti.heatKernel_pos hδ₂ zw.1).le
          (TauCeti.heatKernel_pos hδ₁ (zw.2 - zw.1)).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk, mul_comm]
        exact mul_le_mul_of_nonneg_right (hv_bdd _) hk)
  have hrewrite : (∫ z : E, TauCeti.heatKernel δ₂ z * heatBackward v δ₁ (p.1 - z, p.2 - δ₂)) =
      ∫ z : E, ∫ w : E, (TauCeti.heatKernel δ₂ z * TauCeti.heatKernel δ₁ (w - z)) *
        v (p.1 - w, p.2 - (δ₁ + δ₂)) := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
    rw [heatBackward_pos v hδ₁, ← integral_const_mul, ← (measurePreserving_sub_right
      (volume : Measure E) z).integral_comp (Homeomorph.subRight z).measurableEmbedding
      (fun y : E ↦ TauCeti.heatKernel δ₂ z * (TauCeti.heatKernel δ₁ y *
        v ((p.1 - z) - y, (p.2 - δ₂) - δ₁)))]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by
      dsimp only; rw [show (p.1 - z) - (w - z) = p.1 - w by abel,
        show (p.2 - δ₂) - δ₁ = p.2 - (δ₁ + δ₂) by ring]; ring)
  rw [hrewrite, integral_integral_swap hF_int]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  have hc := congrFun (TauCeti.heatKernel_convolution_heatKernel (E := E) hδ₂ hδ₁) w
  rw [add_comm δ₂ δ₁] at hc
  have hconv : (∫ z : E, TauCeti.heatKernel δ₂ z * TauCeti.heatKernel δ₁ (w - z)) =
      TauCeti.heatKernel (δ₁ + δ₂) w := by
    simpa [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hc
  dsimp only; rw [integral_mul_const, hconv]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_second_diff_le_of_fderiv_holder {φ : E → ℝ} {x₀ : E} {R β K : ℝ}
    (hβ : 0 < β) (hK : 0 ≤ K) (hdiff : ∀ y ∈ Metric.ball x₀ R, DifferentiableAt ℝ φ y)
    (hhol : ∀ y₁ ∈ Metric.ball x₀ R, ∀ y₂ ∈ Metric.ball x₀ R,
      ‖fderiv ℝ φ y₁ - fderiv ℝ φ y₂‖ ≤ K * ‖y₁ - y₂‖ ^ β) {x z : E} (hx : x ∈ Metric.ball x₀ R)
    (hzp : x + z ∈ Metric.ball x₀ R) (hzm : x - z ∈ Metric.ball x₀ R) :
    |φ (x + z) + φ (x - z) - 2 * φ x| ≤ (2 ^ β * K) * ‖z‖ ^ (β + 1) := by
  let g : ℝ → ℝ := fun θ ↦ φ (x + θ • z) + φ (x - θ • z) - 2 * φ x
  let g' : ℝ → ℝ := fun θ ↦ (fderiv ℝ φ (x + θ • z) - fderiv ℝ φ (x - θ • z)) z
  have hmem : ∀ θ ∈ Icc (0 : ℝ) 1, x + θ • z ∈ Metric.ball x₀ R ∧ x - θ • z ∈ Metric.ball x₀ R :=
    fun θ hθ ↦ ⟨(show x + θ • z = (1 - θ) • x + θ • (x + z) by module) ▸
        (convex_ball x₀ R) hx hzp (by linarith [hθ.2]) hθ.1 (by ring),
      (show x - θ • z = (1 - θ) • x + θ • (x - z) by module) ▸
        (convex_ball x₀ R) hx hzm (by linarith [hθ.2]) hθ.1 (by ring)⟩
  have hderiv : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' θ) (Icc 0 1) θ := fun θ hθ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ φ (x + s • z)) (fderiv ℝ φ (x + θ • z) z) θ :=
      (hdiff _ (hmem θ hθ).1).hasFDerivAt.comp_hasDerivAt θ (by
        simpa only [one_smul] using ((hasDerivAt_id' θ).smul_const z).const_add x)
    have h2 : HasDerivAt (fun s : ℝ ↦ φ (x - s • z)) (fderiv ℝ φ (x - θ • z) (-z)) θ :=
      (hdiff _ (hmem θ hθ).2).hasFDerivAt.comp_hasDerivAt θ
        ((((hasDerivAt_id' θ).smul_const z).const_sub x).congr_deriv (by simp))
    exact ((h1.add h2).sub_const (2 * φ x)).congr_deriv (by
      simp [g', sub_eq_add_neg]) |>.hasDerivWithinAt
  have hbd : ∀ θ ∈ Icc (0 : ℝ) 1, ‖g' θ‖ ≤ (2 ^ β * K) * ‖z‖ ^ (β + 1) := fun θ hθ ↦ by
    have hdist : ‖(x + θ • z) - (x - θ • z)‖ ≤ 2 * ‖z‖ := by
      rw [show (x + θ • z) - (x - θ • z) = (2 * θ) • z by module, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hθ.1])]; nlinarith [hθ.2, norm_nonneg z]
    calc ‖g' θ‖ ≤ ‖fderiv ℝ φ (x + θ • z) - fderiv ℝ φ (x - θ • z)‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm _ z
      _ ≤ (K * (2 * ‖z‖) ^ β) * ‖z‖ := mul_le_mul_of_nonneg_right ((hhol _ (hmem θ hθ).1 _
          (hmem θ hθ).2).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hdist hβ.le) hK)) (norm_nonneg z)
      _ = (2 ^ β * K) * ‖z‖ ^ (β + 1) := by
          rw [Real.mul_rpow zero_le_two (norm_nonneg z), mul_assoc K, mul_assoc (2 ^ β),
            ← Real.rpow_add_one' (norm_nonneg z) (by linarith)]; ring
  simpa [show g 0 = 0 by simp [g]; ring, g, Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_second_diff_le_of_iteratedFDeriv_two_le {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ y : E, ‖iteratedFDeriv ℝ 2 φ y‖ ≤ M) (x z : E) :
    |φ (x + z) + φ (x - z) - 2 * φ x| ≤ 2 * M * ‖z‖ ^ 2 := by
  set R : ℝ := ‖z‖ + 1
  have hfd := (hφ.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp)
  have hhol : ∀ y₁ ∈ Metric.ball x R, ∀ y₂ ∈ Metric.ball x R,
      ‖fderiv ℝ φ y₁ - fderiv ℝ φ y₂‖ ≤ M * ‖y₁ - y₂‖ ^ (1 : ℝ) := fun y₁ hy₁ y₂ hy₂ ↦ by
    simpa only [Real.rpow_one] using (convex_ball x R).norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ ↦ hfd.differentiableAt) (fun y _ ↦ by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]; exact hbdd y) hy₂ hy₁
  simpa [Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using
    abs_second_diff_le_of_fderiv_holder zero_lt_one hM (fun _ _ ↦ (hφ.differentiable
      (by simp)).differentiableAt) hhol (Metric.mem_ball_self (by positivity : 0 < R))
      (by simp [R, Metric.mem_ball]) (by simp [R, Metric.mem_ball])

/-- Short-time error estimate
`|heatBackward v δ p - v p| ≤ (Mt + (TauCeti.heatKernelMoment E 2 : ℝ) * Mxx) * δ`
for bounded, temporally `Mt`-Lipschitz, spatially `C^2`-bounded profiles `v`. -/
theorem abs_heatBackward_sub_self_le {v : E × ℝ → ℝ} (hv_cont : Continuous v)
    {M₀ Mt Mxx : ℝ} (hMxx : 0 ≤ Mxx) (hv_bdd : ∀ q, |v q| ≤ M₀)
    (hv_t : ∀ x : E, ∀ t₁ t₂ : ℝ, |v (x, t₁) - v (x, t₂)| ≤ Mt * |t₁ - t₂|)
    (hv_xsmooth : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ v (y, t)))
    (hv_xx : ∀ y : E, ∀ t : ℝ, ‖iteratedFDeriv ℝ 2 (fun y' : E ↦ v (y', t)) y‖ ≤ Mxx)
    {δ : ℝ} (hδ : 0 ≤ δ) (p : E × ℝ) :
    |heatBackward v δ p - v p| ≤ (Mt + (TauCeti.heatKernelMoment E 2 : ℝ) * Mxx) * δ := by
  rcases eq_or_lt_of_le hδ with rfl | hδ₀; · simp [heatBackward_zero]
  rw [heatBackward_pos v hδ₀]
  have hi_kern := (TauCeti.integrable_heatKernel (E := E) hδ₀).mul_const (v p)
  have hv_p_eq : v p = ∫ y : E, TauCeti.heatKernel δ y * v p := by
    rw [integral_mul_const, TauCeti.integral_heatKernel hδ₀, one_mul]
  have hi_sl := integrable_heatBackward_slice hv_cont hv_bdd hδ₀ p
  have hi_sub' : Integrable (fun y : E ↦ TauCeti.heatKernel δ y * v (p.1 - y, p.2)) volume := by
    simpa only [add_sub_cancel_right] using
      integrable_heatBackward_slice hv_cont hv_bdd hδ₀ (p.1, p.2 + δ)
  have hdt_bd : ∀ y : E, |v (p.1 - y, p.2 - δ) - v (p.1 - y, p.2)| ≤ Mt * δ := fun y ↦ by
    simpa [abs_of_pos hδ₀] using hv_t (p.1 - y) (p.2 - δ) p.2
  have hct_t : Continuous (fun y : E ↦ v (p.1 - y, p.2 - δ) - v (p.1 - y, p.2)) :=
    (hv_cont.comp (continuous_sub_slice p.1 (p.2 - δ))).sub
      (hv_cont.comp (continuous_sub_slice p.1 p.2))
  have hi1 := integrable_heatKernel_mul hct_t hdt_bd hδ₀
  have hi_m : Integrable (fun y : E ↦ TauCeti.heatKernel δ y * (v (p.1 - y, p.2) - v p)) volume :=
    (hi_sub'.sub hi_kern).congr (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
  have hx2 : ∀ y : E, TauCeti.heatKernel δ y * |v (p.1 - y, p.2) + v (p.1 + y, p.2) - 2 * v p| ≤
      (2 * Mxx) * (TauCeti.heatKernel δ y * ‖y‖ ^ 2) := fun y ↦ by
    have h2 := abs_second_diff_le_of_iteratedFDeriv_two_le (hv_xsmooth p.2) hMxx
      (fun z ↦ hv_xx z p.2) p.1 y
    rw [add_comm (v (p.1 - y, p.2))]
    exact (mul_le_mul_of_nonneg_left h2 (TauCeti.heatKernel_pos hδ₀ y).le).trans_eq (by ring)
  have hi_sq : Integrable (fun y : E ↦ (2 * Mxx) * (TauCeti.heatKernel δ y * ‖y‖ ^ 2)) volume :=
    ((TauCeti.integrable_norm_rpow_mul_heatKernel (E := E) hδ₀ zero_le_two).const_mul
      (2 * Mxx)).congr (Eventually.of_forall fun y ↦ by dsimp only; rw [Real.rpow_two]; ring)
  have hi_symm : Integrable (fun y : E ↦
      TauCeti.heatKernel δ y * (v (p.1 - y, p.2) + v (p.1 + y, p.2) - 2 * v p)) volume :=
    hi_sq.mono' ((continuous_heatKernel δ).mul (((hv_cont.comp (continuous_sub_slice p.1 p.2)).add
      (hv_cont.comp ((continuous_const.add continuous_id).prodMk continuous_const))).sub
      continuous_const)).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hδ₀ y)]; exact hx2 y)
  have hspace_le : |∫ y : E, TauCeti.heatKernel δ y * (v (p.1 - y, p.2) - v p)| ≤
      (TauCeti.heatKernelMoment E 2 : ℝ) * Mxx * δ := by
    have hsymm : (∫ y : E, TauCeti.heatKernel δ y * (v (p.1 - y, p.2) - v p)) = (1 / 2 : ℝ) *
        ∫ y : E, TauCeti.heatKernel δ y * (v (p.1 - y, p.2) + v (p.1 + y, p.2) - 2 * v p) :=
      (integral_heatKernel_mul_symm δ hi_m).trans (congrArg _ (integral_congr_ae
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [sub_neg_eq_add]; ring)))
    rw [hsymm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |∫ y : E, TauCeti.heatKernel δ y *
            (v (p.1 - y, p.2) + v (p.1 + y, p.2) - 2 * v p)|
        ≤ (1 / 2 : ℝ) * ∫ y : E, (2 * Mxx) * (TauCeti.heatKernel δ y * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (integral_mono
            hi_symm.abs hi_sq fun y ↦ by
              rw [abs_mul, abs_of_pos (TauCeti.heatKernel_pos hδ₀ y)]; exact hx2 y)) (by norm_num)
      _ = Mxx * ∫ y : E, TauCeti.heatKernel δ y * ‖y‖ ^ 2 := by rw [integral_const_mul]; ring
      _ ≤ Mxx * ((TauCeti.heatKernelMoment E 2 : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left (integral_heatKernel_mul_norm_sq_le hδ₀) hMxx
      _ = (TauCeti.heatKernelMoment E 2 : ℝ) * Mxx * δ := by ring
  have hsplit : (∫ y : E, TauCeti.heatKernel δ y * v (p.1 - y, p.2 - δ)) - v p =
      (∫ y : E, TauCeti.heatKernel δ y * (v (p.1 - y, p.2 - δ) - v (p.1 - y, p.2))) +
        ∫ y : E, TauCeti.heatKernel δ y * (v (p.1 - y, p.2) - v p) := by
    rw [← integral_add hi1 hi_m]; conv_lhs => rw [hv_p_eq, ← integral_sub hi_sl hi_kern]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [hsplit]; exact (abs_add_le _ _).trans ((add_le_add (abs_integral_heatKernel_mul_le hct_t
    hdt_bd hδ₀) hspace_le).trans_eq (by ring))

/-- Global Lipschitz estimate for `δ ↦ heatBackward v δ p` on `[0, ∞)` for bounded, temporally
`Mt`-Lipschitz, spatially `C^2`-bounded profiles `v`. -/
theorem abs_heatBackward_sub_le {v : E × ℝ → ℝ} (hv_cont : Continuous v)
    {M₀ Mt Mxx : ℝ} (hMxx : 0 ≤ Mxx) (hv_bdd : ∀ q, |v q| ≤ M₀)
    (hv_t : ∀ x : E, ∀ t₁ t₂ : ℝ, |v (x, t₁) - v (x, t₂)| ≤ Mt * |t₁ - t₂|)
    (hv_xsmooth : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ v (y, t)))
    (hv_xx : ∀ y : E, ∀ t : ℝ, ‖iteratedFDeriv ℝ 2 (fun y' : E ↦ v (y', t)) y‖ ≤ Mxx)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (p : E × ℝ) :
    |heatBackward v δ₁ p - heatBackward v δ₂ p| ≤
      (Mt + (TauCeti.heatKernelMoment E 2 : ℝ) * Mxx) * |δ₁ - δ₂| := by
  suffices hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |heatBackward v b p - heatBackward v a p| ≤
        (Mt + (TauCeti.heatKernelMoment E 2 : ℝ) * Mxx) * (b - a) by
    rcases le_total δ₁ δ₂ with hle | hle
    · rw [abs_sub_comm (heatBackward v δ₁ p), abs_sub_comm δ₁, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hmono δ₁ δ₂ hδ₁ hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hmono δ₂ δ₁ hδ₂ hle
  intro a b ha hab; rcases eq_or_lt_of_le hab with rfl | hab_lt; · simp
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [heatBackward_zero] using
      abs_heatBackward_sub_self_le hv_cont hMxx hv_bdd hv_t hv_xsmooth hv_xx hab_lt.le p
  set η : ℝ := b - a; have hη_pos : 0 < η := sub_pos.mpr hab_lt
  rw [show b = η + a by dsimp [η]; ring, ← heatBackward_semigroup hv_cont hv_bdd hη_pos ha_pos p,
    heatBackward_pos (heatBackward v η) ha_pos p, heatBackward_pos v ha_pos p,
    ← integral_sub (integrable_heatBackward_slice (continuous_heatBackward hv_cont hv_bdd hη_pos)
      (fun q ↦ abs_heatBackward_le hv_cont hv_bdd η q) ha_pos p)
      (integrable_heatBackward_slice hv_cont hv_bdd ha_pos p),
    show (fun y : E ↦ TauCeti.heatKernel a y * heatBackward v η (p.1 - y, p.2 - a) -
      TauCeti.heatKernel a y * v (p.1 - y, p.2 - a)) = fun y : E ↦ TauCeti.heatKernel a y *
      (heatBackward v η (p.1 - y, p.2 - a) - v (p.1 - y, p.2 - a)) from funext fun _ ↦ by ring]
  exact abs_integral_heatKernel_mul_le ((continuous_heatBackward hv_cont hv_bdd hη_pos).comp
    (continuous_sub_slice p.1 (p.2 - a)) |>.sub (hv_cont.comp (continuous_sub_slice p.1 (p.2 - a))))
    (fun y ↦ abs_heatBackward_sub_self_le hv_cont hMxx hv_bdd hv_t hv_xsmooth hv_xx hη_pos.le
      (p.1 - y, p.2 - a)) ha_pos

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuousOn_masterKernel_Ioi (s : ℝ) :
    ContinuousOn (fun r : E × ℝ ↦ masterKernel s r.2 r.1) (Set.univ ×ˢ Set.Ioi 0) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) / 2 + 1 + s; simp_rw [masterKernel_apply]
  have hnum : ContinuousOn (fun r : E × ℝ ↦ Real.exp (-‖r.1‖ ^ 2 / (4 * r.2)))
      (Set.univ ×ˢ Set.Ioi 0) := Real.continuous_exp.comp_continuousOn
    ((continuous_fst.norm.pow 2).neg.continuousOn.div (continuousOn_const.mul
      (continuousOn_snd (s := Set.univ ×ˢ Set.Ioi 0))) fun _ hr ↦ (mul_pos (by norm_num) hr.2).ne')
  exact hnum.div ((continuousOn_snd (s := Set.univ ×ˢ Set.Ioi 0)).rpow_const
    fun _ hr ↦ Or.inl hr.2.ne') fun _ hr ↦ (Real.rpow_pos_of_pos hr.2 α).ne'

private theorem integrableOn_holder_masterKernel_dom {s β L C₁ C₂ M₀ : ℝ}
    (hs₀ : 0 < s) (hsβ : s < β) (hL : 0 < L) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    IntegrableOn (fun r : E × ℝ ↦ (if r.2 ≤ L then C₁ * r.2 ^ β + C₂ * ‖r.1‖ ^ (2 * β)
      else 2 * M₀) * masterKernel s r.2 r.1) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) volume := by
  set n : ℕ := Module.finrank ℝ E; have hβ₀ : 0 < β := hs₀.trans hsβ
  set Snear : Set (E × ℝ) := Set.univ ×ˢ Set.Ioc (0 : ℝ) L
  set Sfar : Set (E × ℝ) := Set.univ ×ˢ Set.Ioi L
  have hm_near : MeasurableSet Snear := MeasurableSet.univ.prod measurableSet_Ioc
  have hm_far : MeasurableSet Sfar := MeasurableSet.univ.prod measurableSet_Ioi
  have hunion : Snear ∪ Sfar = Set.univ ×ˢ Set.Ioi 0 := by
    ext r; simp only [Snear, Sfar, mem_union, mem_prod, mem_univ, true_and, mem_Ioc, mem_Ioi]
    exact ⟨fun h ↦ h.elim And.left hL.trans, fun h ↦ (le_or_gt r.2 L).imp (⟨h, ·⟩) id⟩
  have hint_near : IntegrableOn (fun r : E × ℝ ↦ (if r.2 ≤ L then
      C₁ * r.2 ^ β + C₂ * ‖r.1‖ ^ (2 * β) else 2 * M₀) * masterKernel s r.2 r.1) Snear volume := by
    let g : E × ℝ → ℝ := fun r ↦ (C₁ * r.2 ^ β + C₂ * ‖r.1‖ ^ (2 * β)) * masterKernel s r.2 r.1
    have hcont : ContinuousOn g Snear := ((continuousOn_const.mul (continuousOn_snd.rpow_const
      fun _ _ ↦ Or.inr hβ₀.le)).add (continuousOn_const.mul
      (continuous_fst.norm.continuousOn.rpow_const fun _ _ ↦ Or.inr (by positivity)))).mul
      ((continuousOn_masterKernel_Ioi (E := E) s).mono (prod_mono Subset.rfl Ioc_subset_Ioi_self))
    have hmeas : AEStronglyMeasurable g (volume.restrict Snear) :=
      hcont.aestronglyMeasurable hm_near
    have hnn : 0 ≤ᵐ[volume.restrict Snear] g := (ae_restrict_iff' hm_near).mpr
      (Eventually.of_forall fun r hr ↦ mul_nonneg (add_nonneg (mul_nonneg hC₁
        (Real.rpow_nonneg hr.2.1.le _)) (mul_nonneg hC₂ (Real.rpow_nonneg (norm_nonneg _) _)))
        (masterKernel_nonneg hr.2.1.le r.1))
    refine IntegrableOn.congr_fun ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
      (fun r hr ↦ by simp [g, hr.2.2]) hm_near
    change ∫⁻ a in Snear, (ENNReal.ofReal ∘ g) a ∂((volume : Measure E).prod volume) < ⊤
    dsimp only [Snear]; rw [setLIntegral_prod_symm (ENNReal.ofReal ∘ g)
      (ENNReal.measurable_ofReal.comp_aemeasurable hmeas.aemeasurable), Measure.restrict_univ]
    set K₀ : ℝ :=
      C₁ * (4 * Real.pi) ^ ((n : ℝ) / 2) + C₂ * ∫ w : E, ‖w‖ ^ (2 * β) * masterKernel s 1 w
    have hK₀_nn : 0 ≤ K₀ := add_nonneg (by positivity) (mul_nonneg hC₂ (integral_nonneg fun w ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg w) _) (masterKernel_nonneg zero_le_one w)))
    have hslice : ∀ δ ∈ Set.Ioc (0 : ℝ) L,
        (∫⁻ z : E, (ENNReal.ofReal ∘ g) (z, δ)) = ENNReal.ofReal (K₀ * δ ^ (β - 1 - s)) := by
      intro δ hδ
      have h1 := (integrable_masterKernel (E := E) s hδ.1).const_mul (C₁ * δ ^ β)
      have h2 := (integrable_norm_rpow_mul_masterKernel (E := E) s
        (by positivity : (0 : ℝ) ≤ 2 * β) hδ.1).const_mul C₂
      have hrew : (fun z : E ↦ g (z, δ)) = fun z : E ↦
          C₁ * δ ^ β * masterKernel s δ z + C₂ * (‖z‖ ^ (2 * β) * masterKernel s δ z) :=
        funext fun _ ↦ by dsimp [g]; ring
      change (∫⁻ z : E, ENNReal.ofReal (g (z, δ))) = _
      rw [← ofReal_integral_eq_lintegral_ofReal (hrew ▸ h1.add h2) (Eventually.of_forall fun z ↦
        mul_nonneg (add_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg hδ.1.le _))
          (mul_nonneg hC₂ (Real.rpow_nonneg (norm_nonneg _) _))) (masterKernel_nonneg hδ.1.le z))]
      congr 1; rw [hrew, integral_add h1 h2, integral_const_mul, integral_const_mul,
        integral_masterKernel s hδ.1, integral_norm_rpow_mul_masterKernel s (by positivity) hδ.1,
        show 2 * β / 2 - 1 - s = β - 1 - s by ring]
      have hp1 : δ ^ β * δ ^ (-(1 + s)) = δ ^ (β - 1 - s) := by
        rw [← Real.rpow_add hδ.1]; congr 1; ring
      dsimp only [K₀]; rw [← hp1]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioc hslice]
    have htime := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < β - 1 - s))).const_mul K₀
    exact (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun δ hδ ↦ mul_nonneg hK₀_nn (Real.rpow_nonneg hδ.1.le _)))).mp htime.2
  have hint_far : IntegrableOn (fun r : E × ℝ ↦ (if r.2 ≤ L then
      C₁ * r.2 ^ β + C₂ * ‖r.1‖ ^ (2 * β) else 2 * M₀) * masterKernel s r.2 r.1) Sfar volume := by
    have h0 : IntegrableOn (fun q : E × ℝ ↦ (2 * M₀) * masterKernel s ((0 : ℝ) - q.2) (-q.1))
        (Set.univ ×ˢ Set.Iio ((0 : ℝ) - (√L) ^ 2)) volume :=
      ((MemSlowlyIncreasing.const (E := E) hs₀ (2 * M₀)).integrableOn_Iio_sub_sq hs₀ ((0 : E), 0)
        (Real.sqrt_pos.mpr hL)).congr_fun (fun _ _ ↦ by dsimp only; rw [zero_sub, zero_sub])
        (MeasurableSet.univ.prod measurableSet_Iio)
    let Φ : E × ℝ ≃ₜ E × ℝ := (Homeomorph.refl E).prodCongr (Homeomorph.neg ℝ)
    have hpre : Φ ⁻¹' (Set.univ ×ˢ Set.Iio ((0 : ℝ) - (√L) ^ 2)) = Sfar := by
      ext r; change Φ r ∈ Set.univ ×ˢ Set.Iio (0 - (√L) ^ 2) ↔ r ∈ Sfar
      simp [Φ, Sfar, Real.sq_sqrt hL.le]
    have h1 : IntegrableOn (fun r : E × ℝ ↦ (2 * M₀) * masterKernel s r.2 r.1) Sfar volume :=
      (hpre ▸ (((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg
        volume)).integrableOn_comp_preimage Φ.measurableEmbedding).mpr h0).congr_fun
        (fun _ _ ↦ by dsimp [Φ]; rw [zero_sub, neg_neg, masterKernel_neg]) hm_far
    exact h1.congr_fun (fun _ hr ↦ by simp [not_le.mpr (mem_Ioi.mp hr.2)]) hm_far
  exact hunion ▸ hint_near.union hint_far

private theorem masterOperator_eq_symm_Ioi {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : E × ℝ → ℝ} (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    {M₀ : ℝ} (hu_bdd : ∀ q, |u q| ≤ M₀) (p : E × ℝ) :
    masterOperator s u p = masterConst (Module.finrank ℝ E) s *
      ∫ r : E × ℝ in Set.univ ×ˢ Set.Ioi (0 : ℝ), ((2 * u p - u (p.1 + r.1, p.2 - r.2) -
        u (p.1 - r.1, p.2 - r.2)) / 2) * masterKernel s r.2 r.1 := by
  rw [masterOperator_eq_symm_integral hs₀ hs₁ hα hu_loc (MemSlowlyIncreasing.of_bounded hs₀
    (continuousOn_univ.mp hu_loc.continuousOn).aestronglyMeasurable hu_bdd) (mem_univ p)]; congr 1
  let Φ : (E × ℝ) ≃ₜ (E × ℝ) := (Homeomorph.refl E).prodCongr (Homeomorph.subLeft p.2)
  have hpre : Φ ⁻¹' (Set.univ ×ˢ Set.Iio p.2) = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by ext r; simp [Φ]
  have hs := ((MeasurePreserving.id volume).prod
    (Measure.measurePreserving_sub_left volume p.2)).setIntegral_preimage_emb Φ.measurableEmbedding
    (fun q : E × ℝ ↦ ((2 * u p - u (p.1 + q.1, q.2) - u (p.1 - q.1, q.2)) / 2) *
      masterKernel s (p.2 - q.2) q.1) (Set.univ ×ˢ Set.Iio p.2)
  change (∫ r in Φ ⁻¹' (Set.univ ×ˢ Set.Iio p.2), _) = (∫ q in Set.univ ×ˢ Set.Iio p.2,
    ((2 * u p - u (p.1 + q.1, q.2) - u (p.1 - q.1, q.2)) / 2) *
      masterKernel s (p.2 - q.2) q.1) at hs
  rw [hpre] at hs; rw [← hs]
  exact setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi) fun _ _ ↦ by
    simp [sub_sub_cancel]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_symm_diff_div_two_mul_masterKernel_le {s : ℝ}
    {v : E × ℝ → ℝ} {M₀ Mt Mxx : ℝ} (hMxx : 0 ≤ Mxx) (hv_bdd : ∀ q, |v q| ≤ M₀)
    (hv_t : ∀ x : E, ∀ t₁ t₂ : ℝ, |v (x, t₁) - v (x, t₂)| ≤ Mt * |t₁ - t₂|)
    (hv_xsmooth : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ v (y, t)))
    (hv_xx : ∀ y : E, ∀ t : ℝ, ‖iteratedFDeriv ℝ 2 (fun y' : E ↦ v (y', t)) y‖ ≤ Mxx)
    (p : E × ℝ) {r : E × ℝ} (hr : r ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)) :
    |((2 * v p - v (p.1 + r.1, p.2 - r.2) - v (p.1 - r.1, p.2 - r.2)) / 2) *
        masterKernel s r.2 r.1| ≤ (if r.2 ≤ 1 then Mt * r.2 ^ (1 : ℝ) + Mxx * ‖r.1‖ ^ (2 * (1 : ℝ))
      else 2 * M₀) * masterKernel s r.2 r.1 := by
  have hk_nn := masterKernel_nonneg (s := s) hr.2.le r.1
  rw [abs_mul, abs_of_nonneg hk_nn]; refine mul_le_mul_of_nonneg_right ?_ hk_nn
  by_cases hle : r.2 ≤ 1
  · simp only [hle, ↓reduceIte, Real.rpow_one, mul_one, Real.rpow_two, abs_div,
      show |(2 : ℝ)| = 2 by norm_num]
    have ht_bd : |v (p.1, p.2) - v (p.1, p.2 - r.2)| ≤ Mt * r.2 := by
      have h := hv_t p.1 p.2 (p.2 - r.2)
      rwa [show p.2 - (p.2 - r.2) = r.2 by ring, abs_of_pos hr.2] at h
    have hx_bd := abs_second_diff_le_of_iteratedFDeriv_two_le (hv_xsmooth (p.2 - r.2)) hMxx
      (fun y ↦ hv_xx y (p.2 - r.2)) p.1 r.1
    exact (abs_symm_split _ _ _ (v (p.1, p.2 - r.2))).trans
      ((add_le_add ht_bd (div_le_div_of_nonneg_right hx_bd zero_le_two)).trans_eq (by ring))
  · simp only [hle, ↓reduceIte, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    exact abs_two_sub_sub_div_two_le (hv_bdd p) (hv_bdd _) (hv_bdd _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuousOn_symm_diff_masterKernel (s : ℝ) {v : E × ℝ → ℝ} (hv : Continuous v)
    (p : E × ℝ) :
    ContinuousOn (fun r : E × ℝ ↦ ((2 * v p - v (p.1 + r.1, p.2 - r.2) -
      v (p.1 - r.1, p.2 - r.2)) / 2) * masterKernel s r.2 r.1) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
  ((((continuousOn_const (c := 2 * v p)).sub (hv.comp ((continuous_const.add continuous_fst).prodMk
    (continuous_const.sub continuous_snd))).continuousOn).sub (hv.comp ((continuous_const.sub
    continuous_fst).prodMk (continuous_const.sub continuous_snd))).continuousOn).div_const 2).mul
    (continuousOn_masterKernel_Ioi (E := E) s)

private lemma integrableOn_symm_diff_masterKernel {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {v : E × ℝ → ℝ} (hv_cont : Continuous v) {M₀ Mt Mxx : ℝ} (hMt : 0 ≤ Mt) (hMxx : 0 ≤ Mxx)
    (hv_bdd : ∀ q, |v q| ≤ M₀)
    (hv_t : ∀ x : E, ∀ t₁ t₂ : ℝ, |v (x, t₁) - v (x, t₂)| ≤ Mt * |t₁ - t₂|)
    (hv_xsmooth : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ v (y, t)))
    (hv_xx : ∀ y : E, ∀ t : ℝ, ‖iteratedFDeriv ℝ 2 (fun y' : E ↦ v (y', t)) y‖ ≤ Mxx)
    (p : E × ℝ) : IntegrableOn (fun r : E × ℝ ↦ ((2 * v p - v (p.1 + r.1, p.2 - r.2) -
      v (p.1 - r.1, p.2 - r.2)) / 2) * masterKernel s r.2 r.1)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) volume :=
  (integrableOn_holder_masterKernel_dom (E := E) hs₀ hs₁ zero_lt_one hMt hMxx (M₀ := M₀)).mono'
    ((continuousOn_symm_diff_masterKernel s hv_cont p).aestronglyMeasurable
      (MeasurableSet.univ.prod measurableSet_Ioi))
    ((ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)).mpr (Eventually.of_forall
      fun _ hr ↦ abs_symm_diff_div_two_mul_masterKernel_le hMxx hv_bdd hv_t hv_xsmooth hv_xx p hr))

/-- Joint continuity of `(p, δ) ↦ heatBackward v δ p` on `(E × ℝ) × (0, ∞)`. -/
theorem continuousOn_heatBackward_Ioi_prod {v : E × ℝ → ℝ} (hv_cont : Continuous v)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hv_bdd : ∀ q, |v q| ≤ M₀) :
    ContinuousOn (fun r : (E × ℝ) × ℝ ↦ heatBackward v r.2 r.1) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  refine (isOpen_univ.prod isOpen_Ioi).continuousOn_iff.mpr fun ⟨p₀, δ₀⟩ hmem ↦ ?_
  have hδ₀ : 0 < δ₀ := hmem.2; let a : ℝ := δ₀ / 2; let b : ℝ := 2 * δ₀
  have hb : 0 < b := by linarith
  set n : ℕ := Module.finrank ℝ E
  have hU_mem : Set.univ ×ˢ Set.Ioo a b ∈ 𝓝 (p₀, δ₀) :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, half_lt_self hδ₀, by linarith⟩
  have hcont_int : ContinuousAt (fun r : (E × ℝ) × ℝ ↦
      ∫ y : E, TauCeti.heatKernel r.2 y * v (r.1.1 - y, r.1.2 - r.2)) (p₀, δ₀) :=
    continuousAt_of_dominated (bound := fun y : E ↦ M₀ * 4 ^ ((n : ℝ) / 2) * TauCeti.heatKernel b y)
      (by filter_upwards [hU_mem] with r _; exact ((continuous_heatKernel r.2).mul (hv_cont.comp
          (continuous_sub_slice r.1.1 (r.1.2 - r.2)))).aestronglyMeasurable)
      (by filter_upwards [hU_mem] with r hr; refine Eventually.of_forall fun y ↦ ?_
          have hδ_pos : 0 < r.2 := (half_pos hδ₀).trans hr.2.1
          have hpow : (b / r.2) ^ ((n : ℝ) / 2) ≤ 4 ^ ((n : ℝ) / 2) := Real.rpow_le_rpow
            (by positivity) ((div_le_iff₀ hδ_pos).mpr (by dsimp [a, b] at hr ⊢; linarith [hr.2.1]))
            (by positivity)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hδ_pos y)]
          calc TauCeti.heatKernel r.2 y * |v (r.1.1 - y, r.1.2 - r.2)|
              ≤ ((b / r.2) ^ ((n : ℝ) / 2) * TauCeti.heatKernel b y) * M₀ := mul_le_mul
                (TauCeti.heatKernel_le_mul_heatKernel hδ_pos hr.2.2.le y) (hv_bdd _) (abs_nonneg _)
                (mul_nonneg (by positivity) (TauCeti.heatKernel_pos hb y).le)
            _ ≤ (4 ^ ((n : ℝ) / 2) * TauCeti.heatKernel b y) * M₀ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpow (TauCeti.heatKernel_pos hb y).le) hM₀
            _ = _ := by ring)
      ((TauCeti.integrable_heatKernel (E := E) hb).const_mul _) (Eventually.of_forall fun _ ↦
        ContinuousAt.mul (by
          simp_rw [TauCeti.heatKernel_apply]
          have h4pi : 4 * Real.pi * (p₀, δ₀).2 ≠ 0 := (mul_pos (by positivity) hδ₀).ne'
          exact ((continuousAt_const.mul continuousAt_snd).rpow_const (Or.inl h4pi)).mul
            (Real.continuous_exp.continuousAt.comp (continuousAt_const.div
              (continuousAt_const.mul continuousAt_snd) (by simpa using h4pi))))
          (hv_cont.continuousAt.comp (((continuousAt_fst.comp continuousAt_fst).sub
            continuousAt_const).prodMk ((continuousAt_snd.comp continuousAt_fst).sub
            continuousAt_snd))))
  exact hcont_int.congr (by filter_upwards [hU_mem] with r hr; exact
    (heatBackward_pos v ((half_pos hδ₀).trans hr.2.1) r.1).symm)

/-- Identity `marchaudTail s (fun δ ↦ heatBackward v δ p) 0 = masterOperator s v p` for bounded,
temporally Lipschitz, spatially `C^2`-bounded smooth profiles `v`. -/
theorem marchaudTail_heatBackward_zero_eq {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {v : E × ℝ → ℝ} (hv_smooth : ContDiff ℝ (⊤ : ℕ∞) v)
    {M₀ Mt Mxx : ℝ} (hMt : 0 ≤ Mt) (hMxx : 0 ≤ Mxx) (hv_bdd : ∀ q, |v q| ≤ M₀)
    (hv_t : ∀ x : E, ∀ t₁ t₂ : ℝ, |v (x, t₁) - v (x, t₂)| ≤ Mt * |t₁ - t₂|)
    (hv_xx : ∀ y : E, ∀ t : ℝ, ‖iteratedFDeriv ℝ 2 (fun y' : E ↦ v (y', t)) y‖ ≤ Mxx)
    (p : E × ℝ) : marchaudTail s (fun δ ↦ heatBackward v δ p) 0 = masterOperator s v p := by
  have hv_cont := hv_smooth.continuous
  have hv_xsmooth : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ v (y, t)) := fun t ↦
    hv_smooth.comp (contDiff_id.prodMk contDiff_const)
  set n : ℕ := Module.finrank ℝ E; set S : Set (E × ℝ) := Set.univ ×ˢ Set.Ioi (0 : ℝ)
  set G : E × ℝ → ℝ := fun r ↦ ((2 * v p - v (p.1 + r.1, p.2 - r.2) -
    v (p.1 - r.1, p.2 - r.2)) / 2) * masterKernel s r.2 r.1
  have hG_int := integrableOn_symm_diff_masterKernel hs₀ hs₁ hv_cont hMt hMxx hv_bdd hv_t hv_xsmooth
    hv_xx p
  have hprod : (volume : Measure E).prod (volume.restrict (Set.Ioi 0)) =
      (volume : Measure (E × ℝ)).restrict S :=
    Measure.restrict_univ (μ := (volume : Measure E)) ▸ Measure.prod_restrict Set.univ (Set.Ioi 0)
  have hfub := integral_prod_symm G (show Integrable G _ by rwa [hprod])
  rw [hprod] at hfub; rw [marchaudTail_apply]; simp_rw [zero_add, heatBackward_zero]
  rw [masterOperator_eq_symm_Ioi hs₀ hs₁ hs₁ (ParabolicHolder.IsLocalParabolicHolder.of_contDiff
    zero_lt_one hv_smooth) hv_bdd p, hfub, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun η hη ↦ ?_
  have hη₀ : 0 < η := mem_Ioi.mp hη; rw [heatBackward_pos v hη₀ p]
  have hi_kern := (TauCeti.integrable_heatKernel (E := E) hη₀).mul_const (v p)
  have hi_sl := integrable_heatBackward_slice hv_cont hv_bdd hη₀ p
  have hi_diff : Integrable (fun y : E ↦ TauCeti.heatKernel η y * (v p - v (p.1 - y, p.2 - η)))
      volume := (hi_kern.sub hi_sl).congr (Eventually.of_forall fun _ ↦ by
        simp only [Pi.sub_apply]; ring)
  have hdiff : v p - ∫ y : E, TauCeti.heatKernel η y * v (p.1 - y, p.2 - η) =
      ∫ y : E, TauCeti.heatKernel η y * (v p - v (p.1 - y, p.2 - η)) := by
    have hv_int : v p = ∫ y : E, TauCeti.heatKernel η y * v p := by
      rw [integral_mul_const, TauCeti.integral_heatKernel hη₀, one_mul]
    conv_lhs => rw [hv_int, ← integral_sub hi_kern hi_sl]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hsymm : v p - ∫ y : E, TauCeti.heatKernel η y * v (p.1 - y, p.2 - η) = (1 / 2 : ℝ) *
      ∫ y : E, TauCeti.heatKernel η y * (2 * v p - v (p.1 + y, p.2 - η) - v (p.1 - y, p.2 - η)) :=
    hdiff.trans ((integral_heatKernel_mul_symm η hi_diff).trans (congrArg _ (integral_congr_ae
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [sub_neg_eq_add]; ring))))
  rw [show |Real.Gamma (-s)|⁻¹ * ((v p - ∫ y : E, TauCeti.heatKernel η y *
      v (p.1 - y, p.2 - η)) / η ^ (1 + s)) = (|Real.Gamma (-s)|⁻¹ * (1 / 2 : ℝ) / η ^ (1 + s)) *
      ∫ y : E, TauCeti.heatKernel η y * (2 * v p - v (p.1 + y, p.2 - η) - v (p.1 - y, p.2 - η))
      by rw [hsymm]; ring, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only [G]
  rw [show masterConst n s * G (y, η) = ((2 * v p - v (p.1 + y, p.2 - η) -
      v (p.1 - y, p.2 - η)) / 2) * (masterConst n s * masterKernel s η y) by ring]
  dsimp only [n]; rw [masterConst_mul_masterKernel_eq (E := E) (s := s) hη₀ y,
    Real.rpow_neg hη₀.le (1 + s)]; ring

/-- Exact commutation identity `marchaudTail s (fun δ ↦ heatBackward v δ p) δ₀ =
heatBackward (masterOperator s v) δ₀ p` for all `δ₀ > 0`. -/
theorem marchaudTail_heatBackward_eq {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {v : E × ℝ → ℝ} (hv_smooth : ContDiff ℝ (⊤ : ℕ∞) v)
    {M₀ Mt Mxx : ℝ} (hM₀ : 0 ≤ M₀) (hMt : 0 ≤ Mt) (hMxx : 0 ≤ Mxx) (hv_bdd : ∀ q, |v q| ≤ M₀)
    (hv_t : ∀ x : E, ∀ t₁ t₂ : ℝ, |v (x, t₁) - v (x, t₂)| ≤ Mt * |t₁ - t₂|)
    (hv_xx : ∀ y : E, ∀ t : ℝ, ‖iteratedFDeriv ℝ 2 (fun y' : E ↦ v (y', t)) y‖ ≤ Mxx)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (p : E × ℝ) :
    marchaudTail s (fun δ ↦ heatBackward v δ p) δ₀ = heatBackward (masterOperator s v) δ₀ p := by
  have hv_cont := hv_smooth.continuous
  have hv_xsmooth : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ v (y, t)) := fun t ↦
    hv_smooth.comp (contDiff_id.prodMk contDiff_const)
  set L_v : ℝ := Mt + (TauCeti.heatKernelMoment E 2 : ℝ) * Mxx
  let F : ℝ → E → ℝ := fun η y ↦ TauCeti.heatKernel δ₀ y *
    ((v (p.1 - y, p.2 - δ₀) - heatBackward v η (p.1 - y, p.2 - δ₀)) / η ^ (1 + s))
  let b_time : ℝ → ℝ := fun η ↦ if η ≤ 1 then L_v * η ^ (-s) else (2 * M₀) * η ^ (-(1 + s))
  have hb_int : Integrable b_time (volume.restrict (Set.Ioi 0)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact IntegrableOn.union
      ((((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s))).const_mul L_v).congr
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ hη ↦ by
          simp [b_time, hη.2])))
      (((integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1) zero_lt_one).const_mul
        (2 * M₀)).congr ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ hη ↦
          by simp [b_time, not_le.mpr (mem_Ioi.mp hη)])))
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (((continuous_heatKernel δ₀).comp continuous_snd).continuousOn).mul ((((hv_cont.comp
      ((continuous_const.sub continuous_snd).prodMk continuous_const)).continuousOn).sub
      ((continuousOn_heatBackward_Ioi_prod hv_cont hM₀ hv_bdd).comp (s := Set.Ioi (0 : ℝ) ×ˢ
        Set.univ) (((continuous_const.sub continuous_snd).prodMk continuous_const).prodMk
        continuous_fst).continuousOn fun _ hq ↦ ⟨mem_univ _, hq.1⟩)).div
      (continuous_fst.continuousOn.rpow_const fun _ hq ↦ Or.inl hq.1.ne')
      fun _ hq ↦ (Real.rpow_pos_of_pos hq.1 _).ne')
  have hprod : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E) =
      (volume : Measure (ℝ × E)).restrict (Set.Ioi 0 ×ˢ Set.univ) :=
    Measure.restrict_univ (μ := (volume : Measure E)) ▸ Measure.prod_restrict (Set.Ioi 0) Set.univ
  have hm_set : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioi 0)).prod volume) := by
    refine (hb_int.mul_prod (TauCeti.integrable_heatKernel (E := E) hδ₀)).mono'
      (hprod ▸ hF_cont.aestronglyMeasurable hm_set) (hprod ▸ ((ae_restrict_iff' hm_set).mpr
      (Eventually.of_forall fun ⟨η, y⟩ hq ↦ ?_)))
    have hη_pos : 0 < η := hq.1; change |F η y| ≤ b_time η * TauCeti.heatKernel δ₀ y
    rw [abs_mul, abs_of_pos (TauCeti.heatKernel_pos hδ₀ y), abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hη_pos (1 + s)), mul_comm (b_time η)]
    refine mul_le_mul_of_nonneg_left ?_ (TauCeti.heatKernel_pos hδ₀ y).le
    by_cases hle : η ≤ 1
    · simp only [b_time, hle, ↓reduceIte]
      have hdiff := abs_heatBackward_sub_self_le hv_cont hMxx hv_bdd hv_t hv_xsmooth hv_xx
        hη_pos.le (p.1 - y, p.2 - δ₀)
      rw [abs_sub_comm] at hdiff
      have hp : η ^ (1 : ℝ) / η ^ (1 + s) = η ^ (-s) := by rw [← Real.rpow_sub hη_pos]; ring_nf
      exact (div_le_div_of_nonneg_right hdiff (Real.rpow_pos_of_pos hη_pos _).le).trans_eq
        (by rw [mul_div_assoc, ← hp, Real.rpow_one])
    · simp only [b_time, hle, ↓reduceIte, Real.rpow_neg hη_pos.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right
        (abs_sub_le_two_mul (hv_bdd _) (abs_heatBackward_le hv_cont hv_bdd η _))
        (Real.rpow_pos_of_pos hη_pos _).le
  rw [marchaudTail_apply]
  have houter : (∫ η in Set.Ioi (0 : ℝ), (heatBackward v δ₀ p - heatBackward v (δ₀ + η) p) /
        η ^ (1 + s)) = ∫ η in Set.Ioi (0 : ℝ), ∫ y : E, F η y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun η hη ↦ ?_
    have hη₀ : 0 < η := mem_Ioi.mp hη
    rw [show heatBackward v (δ₀ + η) p = heatBackward (heatBackward v η) δ₀ p by
        rw [add_comm, ← heatBackward_semigroup hv_cont hv_bdd hη₀ hδ₀ p],
      heatBackward_pos v hδ₀ p, heatBackward_pos (heatBackward v η) hδ₀ p,
      ← integral_sub (integrable_heatBackward_slice hv_cont hv_bdd hδ₀ p)
        (integrable_heatBackward_slice (continuous_heatBackward hv_cont hv_bdd hη₀)
          (fun q ↦ abs_heatBackward_le hv_cont hv_bdd η q) hδ₀ p), div_eq_mul_inv,
      ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [F]; ring)
  rw [houter, integral_integral_swap hF_int, heatBackward_pos (masterOperator s v) hδ₀ p,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only [F]
  have hz := marchaudTail_heatBackward_zero_eq hs₀ hs₁ hv_smooth hMt hMxx hv_bdd hv_t hv_xx
    (p.1 - y, p.2 - δ₀)
  rw [marchaudTail_apply] at hz; simp_rw [zero_add, heatBackward_zero] at hz
  rw [← hz, integral_const_mul]; ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_local_symm_holder_patch {α : ℝ} (hα : 0 < α)
    {u : E × ℝ → ℝ} (hu : ParabolicHolder.IsLocalParabolicHolder α Set.univ u) (q : E × ℝ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ w ∈ Metric.ball q δ, ∀ z : E, ∀ δt : ℝ,
      ‖z‖ < δ → 0 < δt → δt ≤ δ → |2 * u w - u (w.1 + z, w.2 - δt) - u (w.1 - z, w.2 - δt)| / 2 ≤
        C * (δt ^ min α 1 + ‖z‖ ^ (2 * min α 1)) := by
  obtain ⟨_, hloc⟩ := ParabolicHolder.isLocalParabolicHolder_iff.mp hu
  obtain ⟨R, -, a, -, b, -, -, hnh, hQ⟩ := hloc q (mem_univ q)
  rw [nhdsWithin_univ] at hnh; obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hnh
  set δ : ℝ := ε / 4; have hδ : 0 < δ := by positivity
  have h2d : 2 * δ < ε := by dsimp [δ]; linarith
  have mem_Icc_of : ∀ y τ, dist y q.1 < 2 * δ → dist τ q.2 < 2 * δ →
      (y, τ) ∈ Metric.ball q.1 R ×ˢ Set.Icc a b := fun y τ hy hτ ↦
    hsub (Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt (hy.trans h2d) (hτ.trans h2d)))
  have hcyl : ∀ w ∈ Metric.ball q δ, ∀ z : E, ∀ δt : ℝ, ‖z‖ < δ → 0 < δt → δt ≤ δ →
      dist w.1 q.1 < δ ∧ dist w.2 q.2 < δ ∧ dist (w.2 - δt) q.2 < 2 * δ ∧
      dist (w.1 + z) q.1 < 2 * δ ∧ dist (w.1 - z) q.1 < 2 * δ := by
    intro w hw z δt hz hdt₁ hdt₂; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hw
    refine ⟨hw.1, hw.2, (dist_triangle _ w.2 _).trans_lt ?_, (dist_triangle _ w.1 _).trans_lt ?_,
      (dist_triangle _ w.1 _).trans_lt ?_⟩
    · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hdt₁]; linarith [hw.2]
    · rw [dist_eq_norm, add_sub_cancel_left]; linarith [hw.1]
    · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith [hw.1]
  by_cases hhalf : α ≤ 1 / 2
  · rw [min_eq_left (by linarith : α ≤ 1)]
    obtain ⟨C₀, hC₀, hbd⟩ := (ParabolicHolder.isParabolicHolderOn_iff_of_le_half hα hhalf).mp hQ
    refine ⟨δ, hδ, C₀ * 2 ^ (2 * α), by positivity, fun w hw z δt hz hdt₁ hdt₂ ↦ ?_⟩
    obtain ⟨hw1, hw2, hdt, hdzp, hdzm⟩ := hcyl w hw z δt hz hdt₁ hdt₂
    have hwm := mem_Icc_of _ _ (hw1.trans (by linarith)) (hw2.trans (by linarith))
    have hpm := mem_Icc_of _ _ hdzp hdt; have hmm := mem_Icc_of _ _ hdzm hdt
    have hpow : (‖z‖ + δt ^ (1 / 2 : ℝ)) ^ (2 * α) ≤ 2 ^ (2 * α) * (δt ^ α + ‖z‖ ^ (2 * α)) := by
      set m : ℝ := max ‖z‖ (δt ^ (1 / 2 : ℝ))
      have h1 := (Real.rpow_le_rpow (by positivity) ((add_le_add (le_max_left _ _)
        (le_max_right _ _)).trans_eq (two_mul m).symm) (by positivity : 0 ≤ 2 * α)).trans_eq
        (Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg z)))
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rcases max_cases ‖z‖ (δt ^ (1 / 2 : ℝ)) with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
      · dsimp only [m]; rw [hm_eq]; exact le_add_of_nonneg_left (Real.rpow_nonneg hdt₁.le α)
      · dsimp only [m]; rw [hm_eq, ← Real.rpow_mul hdt₁.le, show (1 / 2 : ℝ) * (2 * α) = α by ring]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg z) _)
    have hp := hbd w.1 hwm.1 (w.1 + z) hpm.1 w.2 hwm.2 (w.2 - δt) hpm.2
    have hm := hbd w.1 hwm.1 (w.1 - z) hmm.1 w.2 hwm.2 (w.2 - δt) hmm.2
    rw [sub_add_cancel_left, norm_neg, show w.2 - (w.2 - δt) = δt by ring, abs_of_pos hdt₁] at hp
    rw [show w.1 - (w.1 - z) = z by abel, show w.2 - (w.2 - δt) = δt by ring,
      abs_of_pos hdt₁] at hm
    refine (div_le_iff₀ (zero_lt_two : (0 : ℝ) < 2)).mpr (((show 2 * u w - u (w.1 + z, w.2 - δt) -
      u (w.1 - z, w.2 - δt) = (u w - u (w.1 + z, w.2 - δt)) + (u w - u (w.1 - z, w.2 - δt)) by
      ring) ▸ abs_add_le _ _).trans ((add_le_add hp hm).trans
      (by linarith [mul_le_mul_of_nonneg_left hpow hC₀])))
  · push Not at hhalf; by_cases hα1 : α ≤ 1
    · rw [min_eq_left hα1]
      obtain ⟨hd, ⟨Ct, hCt, hCt_bd⟩, ⟨Cxx, hCxx, hCxx_bd⟩, -⟩ :=
        (ParabolicHolder.isParabolicHolderOn_iff_of_gt_half_le_one hhalf hα1).mp hQ
      refine ⟨δ, hδ, max Ct (2 ^ (2 * α - 1) * Cxx), le_max_of_le_left hCt,
        fun w hw z δt hz hdt₁ hdt₂ ↦ ?_⟩
      obtain ⟨hw1, hw2, hdt, hdzp, hdzm⟩ := hcyl w hw z δt hz hdt₁ hdt₂
      have hwm := mem_Icc_of _ _ (hw1.trans (by linarith)) (hw2.trans (by linarith))
      have hpm := mem_Icc_of _ _ hdzp hdt; have hmm := mem_Icc_of _ _ hdzm hdt
      have hbm := mem_Icc_of _ _ (hw1.trans (by linarith)) hdt
      have ht_le : |u (w.1, w.2) - u (w.1, w.2 - δt)| ≤ Ct * δt ^ α := by
        simpa [abs_of_pos hdt₁] using hCt_bd w.1 hwm.1 w.2 hwm.2 (w.2 - δt) hbm.2
      have hx_le := abs_second_diff_le_of_fderiv_holder (by linarith : 0 < 2 * α - 1) hCxx
        (fun y hy ↦ hd y hy (w.2 - δt) hbm.2) (fun y₁ hy₁ y₂ hy₂ ↦
          hCxx_bd (w.2 - δt) hbm.2 y₁ hy₁ y₂ hy₂) hbm.1 hpm.1 hmm.1
      rw [show 2 * α - 1 + 1 = 2 * α by ring] at hx_le
      refine (abs_symm_split (u w) _ _ (u (w.1, w.2 - δt))).trans ((add_le_add ht_le
        ((div_le_div_of_nonneg_right hx_le zero_le_two).trans (half_le_self (by positivity)))).trans
        ?_)
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left Ct (2 ^ (2 * α - 1) * Cxx))
          (Real.rpow_nonneg hdt₁.le α),
        mul_le_mul_of_nonneg_right (le_max_right Ct (2 ^ (2 * α - 1) * Cxx))
          (Real.rpow_nonneg (norm_nonneg z) (2 * α))]
    · push Not at hα1; rw [min_eq_right hα1.le]
      obtain ⟨ut, hut, -, hd, hut_hol, huxx_hol⟩ :=
        (ParabolicHolder.isParabolicHolderOn_iff_of_gt_one hα1).mp hQ
      set Kq : Set (E × ℝ) := Metric.closedBall q.1 (2 * δ) ×ˢ Set.Icc (q.2 - 2 * δ) (q.2 + 2 * δ)
      have hKq_sub : Kq ⊆ Metric.ball q.1 R ×ˢ Set.Icc a b := fun r hr ↦ hsub (Metric.mem_ball.mpr
        (by rw [Prod.dist_eq, Real.dist_eq]; exact max_lt ((Metric.mem_closedBall.mp hr.1).trans_lt
          h2d) (abs_lt.mpr ⟨by linarith [hr.2.1], by linarith [hr.2.2]⟩)))
      obtain ⟨Mt, hMt⟩ := ((isCompact_closedBall _ _).prod
        isCompact_Icc).exists_bound_of_continuousOn (hut_hol.continuousOn_ball_Icc.mono hKq_sub)
      obtain ⟨Mxx, hMxx⟩ := ((isCompact_closedBall _ _).prod
        isCompact_Icc).exists_bound_of_continuousOn (huxx_hol.continuousOn_ball_Icc.mono hKq_sub)
      have hq_mem : q ∈ Kq := ⟨Metric.mem_closedBall_self (by positivity), by linarith, by linarith⟩
      refine ⟨δ, hδ, max Mt Mxx, le_max_of_le_left ((norm_nonneg _).trans (hMt q hq_mem)),
        fun w hw z δt hz hdt₁ hdt₂ ↦ ?_⟩
      obtain ⟨hw1, hw2, hdt, hdzp, hdzm⟩ := hcyl w hw z δt hz hdt₁ hdt₂
      have hwm := mem_Icc_of _ _ (hw1.trans (by linarith)) (hw2.trans (by linarith))
      have hbm := mem_Icc_of _ _ (hw1.trans (by linarith)) hdt
      have ht_le : |u (w.1, w.2) - u (w.1, w.2 - δt)| ≤ Mt * δt := by
        rw [Real.dist_eq, abs_lt] at hw2
        simpa [Real.norm_eq_abs, abs_of_pos hdt₁] using
          Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun τ ↦ u (w.1, τ))
            (f' := fun τ ↦ ut (w.1, τ)) (s := Set.Icc (w.2 - δt) w.2)
            (fun τ hτ ↦ (hut w.1 hwm.1 τ ⟨hbm.2.1.trans hτ.1, hτ.2.trans hwm.2.2⟩).mono
              fun _ hy ↦ ⟨hbm.2.1.trans hy.1, hy.2.trans hwm.2.2⟩)
            (fun τ hτ ↦ hMt (w.1, τ) ⟨Metric.mem_closedBall.mpr (hw1.le.trans (by linarith)),
              by linarith [hτ.1, hw2.1], by linarith [hτ.2, hw2.2]⟩)
            (convex_Icc _ _) (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      have hd_x : ∀ y ∈ Metric.ball q.1 (2 * δ), DifferentiableAt ℝ (fun y' ↦ u (y', w.2 - δt)) y ∧
          DifferentiableAt ℝ (fderiv ℝ (fun y' ↦ u (y', w.2 - δt))) y := fun y hy ↦
        hd y (mem_Icc_of y (w.2 - δt) (Metric.mem_ball.mp hy) hdt).1 (w.2 - δt) hbm.2
      have hhol_x : ∀ y₁ ∈ Metric.ball q.1 (2 * δ), ∀ y₂ ∈ Metric.ball q.1 (2 * δ),
          ‖fderiv ℝ (fun y ↦ u (y, w.2 - δt)) y₁ - fderiv ℝ (fun y ↦ u (y, w.2 - δt)) y₂‖ ≤
            Mxx * ‖y₁ - y₂‖ ^ (1 : ℝ) := fun y₁ hy₁ y₂ hy₂ ↦ by
        rw [Real.dist_eq, abs_lt] at hdt
        simpa only [Real.rpow_one] using
          ((convex_ball q.1 (2 * δ)).norm_image_sub_le_of_norm_fderiv_le
          (fun y hy ↦ (hd_x y hy).2) (fun y hy ↦ by
            rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
            exact hMxx (y, w.2 - δt) ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp hy).le,
              by linarith [hdt.1], by linarith [hdt.2]⟩) hy₂ hy₁)
      have hx_le := abs_second_diff_le_of_fderiv_holder zero_lt_one
        ((norm_nonneg _).trans (hMxx q hq_mem)) (fun y hy ↦ (hd_x y hy).1) hhol_x
        (hw1.trans (by linarith)) hdzp hdzm
      rw [Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] at hx_le
      rw [Real.rpow_one, mul_one, Real.rpow_two]
      refine (abs_symm_split (u w) _ _ (u (w.1, w.2 - δt))).trans ((add_le_add ht_le
        ((div_le_div_of_nonneg_right hx_le zero_le_two).trans_eq
          (show (2 * Mxx * ‖z‖ ^ 2) / 2 = Mxx * ‖z‖ ^ 2 by ring))).trans ?_)
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left Mt Mxx) hdt₁.le,
        mul_le_mul_of_nonneg_right (le_max_right Mt Mxx) (sq_nonneg ‖z‖)]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_uniform_symm_holder_on_closedBall {α : ℝ} (hα : 0 < α)
    {u : E × ℝ → ℝ} (hu : ParabolicHolder.IsLocalParabolicHolder α Set.univ u) (p : E × ℝ) :
    ∃ r₀ > 0, ∃ C₀ ≥ 0, ∀ w ∈ Metric.closedBall p 1, ∀ z : E, ∀ δt : ℝ,
      ‖z‖ < r₀ → 0 < δt → δt ≤ r₀ ^ 2 →
      |2 * u w - u (w.1 + z, w.2 - δt) - u (w.1 - z, w.2 - δt)| / 2 ≤
        C₀ * (δt ^ min α 1 + ‖z‖ ^ (2 * min α 1)) := by
  let P := fun q ↦ exists_local_symm_holder_patch hα hu q
  let δf : E × ℝ → ℝ := fun q ↦ Classical.choose (P q)
  let Cf : E × ℝ → ℝ := fun q ↦ Classical.choose (Classical.choose_spec (P q)).2
  obtain ⟨_, _, hb_fin, hb_cov⟩ := (isCompact_closedBall p 1).elim_finite_subcover_image
    (fun q _ ↦ Metric.isOpen_ball)
    fun w hw ↦ mem_biUnion hw (Metric.mem_ball_self (Classical.choose_spec (P w)).1)
  let T : Finset (E × ℝ) := hb_fin.toFinset
  have hT_ne : T.Nonempty := by
    obtain ⟨q, hq, _⟩ := mem_iUnion₂.mp (hb_cov (Metric.mem_closedBall_self zero_le_one))
    exact ⟨q, hb_fin.mem_toFinset.mpr hq⟩
  set r₁ : ℝ := T.inf' hT_ne δf
  have hr₁ : 0 < r₁ := (Finset.lt_inf'_iff hT_ne).mpr fun q _ ↦ (Classical.choose_spec (P q)).1
  set r₀ : ℝ := min r₁ (√r₁); have hr₀ : 0 < r₀ := lt_min hr₁ (Real.sqrt_pos.mpr hr₁)
  have ⟨q₀, hq₀⟩ := hT_ne
  refine ⟨r₀, hr₀, T.sup' hT_ne Cf,
    ((Classical.choose_spec (Classical.choose_spec (P q₀)).2).1).trans (Finset.le_sup' Cf hq₀),
    fun w hw z δt hz hdt₁ hdt₂ ↦ ?_⟩
  obtain ⟨q, hqb, hwq⟩ := mem_iUnion₂.mp (hb_cov hw)
  have hqT : q ∈ T := hb_fin.mem_toFinset.mpr hqb
  exact ((Classical.choose_spec (Classical.choose_spec (P q)).2).2 w hwq z δt
    (hz.trans_le ((min_le_left _ _).trans (Finset.inf'_le δf hqT))) hdt₁
    (hdt₂.trans ((pow_le_pow_left₀ hr₀.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hr₁.le)
      |>.trans (Finset.inf'_le δf hqT)))).trans
    (mul_le_mul_of_nonneg_right (Finset.le_sup' Cf hqT) (by positivity))

/-- Smooth space-time mollification `u_k = (ρ.normed volume) ⋆ u` of a continuous globally bounded
profile `|u| ≤ Mu` is `C^∞`, bounded by `Mu`, globally Lipschitz in time, and globally bounded in
spatial second derivative. -/
theorem exists_mollify_smooth_bounds {u : E × ℝ → ℝ} (hu_cont : Continuous u)
    {Mu : ℝ} (hMu : 0 ≤ Mu) (hu_bdd : ∀ q, |u q| ≤ Mu) (ρ : ContDiffBump (0 : E × ℝ)) :
    let uk : E × ℝ → ℝ :=
      MeasureTheory.convolution (ρ.normed volume) u (ContinuousLinearMap.lsmul ℝ ℝ) volume
    ContDiff ℝ (⊤ : ℕ∞) uk ∧ (∀ q, |uk q| ≤ Mu) ∧
      ∃ Mt Mxx : ℝ, 0 ≤ Mt ∧ 0 ≤ Mxx ∧
        (∀ x : E, ∀ t₁ t₂ : ℝ, |uk (x, t₁) - uk (x, t₂)| ≤ Mt * |t₁ - t₂|) ∧
        (∀ y : E, ∀ t : ℝ, ‖iteratedFDeriv ℝ 2 (fun y' : E ↦ uk (y', t)) y‖ ≤ Mxx) := by
  intro uk
  set φ : E × ℝ → ℝ := ρ.normed volume
  have hu_loc : LocallyIntegrable u volume := hu_cont.locallyIntegrable
  have hφ_cpt := ρ.hasCompactSupport_normed (μ := (volume : Measure (E × ℝ)))
  have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ := ρ.contDiff_normed
  have huk_sm := hφ_cpt.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_sm hu_loc
  have huk_bdd : ∀ q, |uk q| ≤ Mu := fun q ↦ by
    simpa [Real.norm_eq_abs, uk, φ] using ρ.norm_normed_convolution_le
      (μ := (volume : Measure (E × ℝ)))
      (Eventually.of_forall fun q' ↦ (Real.norm_eq_abs _).trans_le (hu_bdd q')) q
  set Mt : ℝ := Mu * ∫ y : E × ℝ, ‖fderiv ℝ φ y‖
  have hMt : 0 ≤ Mt := mul_nonneg hMu (integral_nonneg fun _ ↦ norm_nonneg _)
  have huk_t : ∀ x : E, ∀ t₁ t₂ : ℝ, |uk (x, t₁) - uk (x, t₂)| ≤ Mt * |t₁ - t₂| := fun x t₁ t₂ ↦ by
    have h := (hφ_cpt.lipschitzWith_convolution_left (μ := (volume : Measure (E × ℝ)))
      (hφ_sm.of_le (by simp)) hu_loc fun y ↦ (Real.norm_eq_abs _).trans_le
        (hu_bdd y)).dist_le_mul (x, t₁) (x, t₂)
    rwa [Real.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _),
      Real.coe_toNNReal _ hMt] at h
  have huk_flip : uk = MeasureTheory.convolution u φ (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    have hflip := MeasureTheory.convolution_flip (μ := (volume : Measure (E × ℝ)))
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (f := φ) (g := u)
    rw [show (ContinuousLinearMap.lsmul ℝ ℝ).flip = ContinuousLinearMap.lsmul ℝ ℝ from
      by ext; simp] at hflip; exact hflip.symm
  set L2 := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin 2 ↦ E × ℝ) ℝ ℝ ∘SL ContinuousLinearMap.lsmul ℝ ℝ
  have hL2_int : Integrable (fun y : E × ℝ ↦ ‖iteratedFDeriv ℝ 2 φ y‖) volume :=
    (hφ_sm.continuous_iteratedFDeriv (by simp)).norm.integrable_of_hasCompactSupport
      (hφ_cpt.iteratedFDeriv 2).norm
  set Mxx : ℝ := ‖L2‖ * Mu * ∫ y : E × ℝ, ‖iteratedFDeriv ℝ 2 φ y‖
  refine ⟨huk_sm, huk_bdd, Mt, Mxx, hMt, by positivity, huk_t, fun y t ↦ ?_⟩
  let inl := ContinuousLinearMap.inl ℝ E ℝ; let g : E × ℝ → ℝ := fun r ↦ uk (r + ((0 : E), t))
  have hg_sm : ContDiff ℝ 2 g := (huk_sm.comp (contDiff_id.add contDiff_const)).of_le (by simp)
  have hninl : ‖inl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simp [inl, Prod.norm_def]
  rw [show (fun y' : E ↦ uk (y', t)) = g ∘ inl from funext fun _ ↦ by simp [g, inl],
    inl.iteratedFDeriv_comp_right hg_sm y (i := 2) le_rfl,
    show iteratedFDeriv ℝ 2 g (inl y) = iteratedFDeriv ℝ 2 uk (y, t) by
      simpa only [g, show inl y + ((0 : E), t) = (y, t) by ext <;> simp [inl]] using
        iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := uk) 2 ((0 : E), t) (inl y)]
  have hprod_le : (∏ _ : Fin 2, ‖inl‖) ≤ 1 := by
    rw [Fin.prod_univ_two]; exact (mul_le_mul hninl hninl (norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (((mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)).trans_eq (mul_one _)).trans ?_)
  rw [huk_flip, hφ_cpt.iteratedFDeriv_convolution_right _ hu_loc hφ_sm (by simp)]
  dsimp only [MeasureTheory.convolution_def]
  have hint_conv : Integrable
      (fun r : E × ℝ ↦ (‖L2‖ * Mu) * ‖iteratedFDeriv ℝ 2 φ ((y, t) - r)‖) volume :=
    ((Measure.measurePreserving_sub_left (volume : Measure (E × ℝ)) (y, t)).integrable_comp_emb
      (Homeomorph.subLeft (y, t)).measurableEmbedding |>.mpr
        (hL2_int.const_mul (‖L2‖ * Mu))).congr (Eventually.of_forall fun _ ↦ by simp)
  have hbd : ∀ r : E × ℝ, ‖L2 (u r) (iteratedFDeriv ℝ 2 φ ((y, t) - r))‖ ≤
      (‖L2‖ * Mu) * ‖iteratedFDeriv ℝ 2 φ ((y, t) - r)‖ := fun r ↦
    (ContinuousLinearMap.le_opNorm₂ L2 _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).trans_le (hu_bdd r)) (norm_nonneg _))
      (norm_nonneg _))
  have hint_f : Integrable (fun r : E × ℝ ↦ L2 (u r) (iteratedFDeriv ℝ 2 φ ((y, t) - r))) volume :=
    hint_conv.mono' (((L2.continuous.comp hu_cont).clm_apply ((hφ_sm.continuous_iteratedFDeriv
      (by simp)).comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall hbd)
  change ‖∫ r : E × ℝ, L2 (u r) (iteratedFDeriv ℝ 2 φ ((y, t) - r))‖ ≤ Mxx
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hint_f.norm hint_conv hbd).trans_eq ?_)
  rw [integral_const_mul, (Measure.measurePreserving_sub_left (volume : Measure (E × ℝ))
    (y, t)).integral_comp (Homeomorph.subLeft (y, t)).measurableEmbedding
    (fun z : E × ℝ ↦ ‖iteratedFDeriv ℝ 2 φ z‖)]

/-- Preservation of global `masterOperator s` bounds under space-time mollification:
if `|u| ≤ Mu` and `|masterOperator s u| ≤ MF` globally, then `|masterOperator s uk| ≤ MF`
for every normalized bump `ρ` with `ρ.rOut ≤ 1`. -/
theorem abs_masterOperator_mollify_le {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : E × ℝ → ℝ} (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    {Mu MF : ℝ} (hMu : 0 ≤ Mu) (hu_bdd : ∀ q, |u q| ≤ Mu)
    (hF_bdd : ∀ q, |masterOperator s u q| ≤ MF)
    (ρ : ContDiffBump (0 : E × ℝ)) (hρ_out : ρ.rOut ≤ 1) (p : E × ℝ) :
    let uk : E × ℝ → ℝ :=
      MeasureTheory.convolution (ρ.normed volume) u (ContinuousLinearMap.lsmul ℝ ℝ) volume
    |masterOperator s uk p| ≤ MF := by
  intro uk
  let φ : E × ℝ → ℝ := ρ.normed volume
  have hu_cont := continuousOn_univ.mp hu_loc.continuousOn
  obtain ⟨huk_sm, huk_bdd, _⟩ := exists_mollify_smooth_bounds hu_cont hMu hu_bdd ρ
  have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ := ρ.contDiff_normed
  set β : ℝ := min α 1; have hsβ : s < β := lt_min hα hs₁
  obtain ⟨r₀, hr₀, C₀, hC₀, hpatch⟩ :=
    exists_uniform_symm_holder_on_closedBall (hs₀.trans hα) hu_loc p
  set Cn : ℝ := max C₀ (2 * Mu / r₀ ^ (2 * β)); have hCn : 0 ≤ Cn := le_max_of_le_left hC₀
  set B : Set (E × ℝ) := Metric.closedBall 0 1
  set S : Set (E × ℝ) := Set.univ ×ˢ Set.Ioi (0 : ℝ)
  set dom : E × ℝ → ℝ := fun r ↦
    (if r.2 ≤ r₀ ^ 2 then Cn * r.2 ^ β + Cn * ‖r.1‖ ^ (2 * β) else 2 * Mu) *
      masterKernel s r.2 r.1
  have hdom_int := integrableOn_holder_masterKernel_dom (E := E) hs₀ hsβ (sq_pos_of_pos hr₀)
    hCn hCn (M₀ := Mu)
  have hφ_int : Integrable φ (volume.restrict B) :=
    hφ_sm.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  have hsupp_sub : Function.support φ ⊆ B := fun q' hq' ↦ by
    dsimp only [φ] at hq'; rw [ContDiffBump.support_normed_eq] at hq'
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball hρ_out hq')
  let F : (E × ℝ) → (E × ℝ) → ℝ := fun q' r ↦
    φ q' * (((2 * u (p - q') - u ((p - q').1 + r.1, (p - q').2 - r.2) -
      u ((p - q').1 - r.1, (p - q').2 - r.2)) / 2) * masterKernel s r.2 r.1)
  have hm_BS : MeasurableSet (B ×ˢ S) :=
    measurableSet_closedBall.prod (MeasurableSet.univ.prod measurableSet_Ioi)
  have hF_cont : ContinuousOn (Function.uncurry F) (B ×ˢ S) :=
    (hφ_sm.continuous.comp continuous_fst).continuousOn.mul
      (((((continuous_const.mul (hu_cont.comp (continuous_const.sub continuous_fst))).sub
        (hu_cont.comp (((continuous_fst.comp (continuous_const.sub continuous_fst)).add
          (continuous_fst.comp continuous_snd)).prodMk ((continuous_snd.comp
          (continuous_const.sub continuous_fst)).sub (continuous_snd.comp continuous_snd))))).sub
        (hu_cont.comp (((continuous_fst.comp (continuous_const.sub continuous_fst)).sub
          (continuous_fst.comp continuous_snd)).prodMk ((continuous_snd.comp
          (continuous_const.sub continuous_fst)).sub (continuous_snd.comp continuous_snd))))
        ).div_const 2).continuousOn.mul
        ((continuousOn_masterKernel_Ioi (E := E) s).comp continuousOn_snd fun _ h ↦ h.2))
  have hprod_BS : (volume.restrict B).prod (volume.restrict S) =
      (volume : Measure ((E × ℝ) × (E × ℝ))).restrict (B ×ˢ S) := Measure.prod_restrict B S
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.restrict (B ×ˢ S)) :=
    hF_cont.aestronglyMeasurable hm_BS
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict B).prod (volume.restrict S)) := by
    refine (hφ_int.mul_prod hdom_int).mono' (hprod_BS ▸ hF_meas)
      (hprod_BS ▸ ((ae_restrict_iff' hm_BS).mpr (Eventually.of_forall
        fun ⟨q', r⟩ ⟨hq'B, hrS⟩ ↦ ?_)))
    have hφ_nn := ρ.nonneg_normed (μ := (volume : Measure (E × ℝ))) q'
    have hk_nn := masterKernel_nonneg (s := s) hrS.2.le r.1
    change |F q' r| ≤ φ q' * dom r
    rw [abs_mul, abs_of_nonneg hφ_nn, abs_mul, abs_of_nonneg hk_nn]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hk_nn) hφ_nn
    have hpmq : p - q' ∈ Metric.closedBall p 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      simpa [B, Metric.mem_closedBall, dist_zero_right] using hq'B
    have hdiff_bdd := abs_two_sub_sub_div_two_le (hu_bdd (p - q'))
      (hu_bdd ((p - q').1 + r.1, (p - q').2 - r.2)) (hu_bdd ((p - q').1 - r.1, (p - q').2 - r.2))
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    by_cases hrt : r.2 ≤ r₀ ^ 2
    · simp only [hrt, ↓reduceIte]; have hβ₀ : 0 ≤ β := (hs₀.trans hsβ).le
      by_cases hrx : ‖r.1‖ < r₀
      · exact (hpatch (p - q') hpmq r.1 r.2 hrx hrS.2 hrt).trans ((mul_le_mul_of_nonneg_right
          (le_max_left C₀ (2 * Mu / r₀ ^ (2 * β))) (add_nonneg (Real.rpow_nonneg hrS.2.le _)
          (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq (by ring))
      · push Not at hrx
        have hpow_ge : 1 ≤ ‖r.1‖ ^ (2 * β) / r₀ ^ (2 * β) := (one_le_div
          (Real.rpow_pos_of_pos hr₀ _)).mpr (Real.rpow_le_rpow hr₀.le hrx
            (mul_nonneg zero_le_two hβ₀))
        refine (hdiff_bdd.trans (le_mul_of_one_le_right (by positivity) hpow_ge)).trans
          ((by ring : 2 * Mu * (‖r.1‖ ^ (2 * β) / r₀ ^ (2 * β)) =
            (2 * Mu / r₀ ^ (2 * β)) * ‖r.1‖ ^ (2 * β)) ▸ ((mul_le_mul_of_nonneg_right
            (le_max_right C₀ (2 * Mu / r₀ ^ (2 * β))) (Real.rpow_nonneg (norm_nonneg _) _)).trans
            (le_add_of_nonneg_left (mul_nonneg hCn (Real.rpow_nonneg hrS.2.le _)))))
    · simp only [hrt, ↓reduceIte]; exact hdiff_bdd
  have hconv : ∀ q : E × ℝ, uk q = ∫ q' in B, φ q' * u (q - q') := fun q ↦ by
    dsimp only [uk, MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]; exact fun q' hq' ↦ by
      change φ q' * u (q - q') = 0
      rw [Function.notMem_support.mp fun hm ↦ hq' (hsupp_sub hm), zero_mul]
  have hint_f : ∀ g : E × ℝ → E × ℝ, Continuous g →
      Integrable (fun q' : E × ℝ ↦ φ q' * u (g q')) (volume.restrict B) := fun g hg ↦
    (hφ_sm.continuous.mul (hu_cont.comp hg)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  have houter : (∫ r in S, ((2 * uk p - uk (p.1 + r.1, p.2 - r.2) -
        uk (p.1 - r.1, p.2 - r.2)) / 2) * masterKernel s r.2 r.1) =
      ∫ r in S, ∫ q' in B, F q' r := by
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi) fun r _ ↦ ?_
    have hu0 := hint_f (fun q' ↦ p - q') (continuous_const.sub continuous_id)
    have hup := hint_f (fun q' ↦ ((p - q').1 + r.1, (p - q').2 - r.2))
      (((continuous_fst.comp (continuous_const.sub continuous_id)).add continuous_const).prodMk
        ((continuous_snd.comp (continuous_const.sub continuous_id)).sub continuous_const))
    have hum := hint_f (fun q' ↦ ((p - q').1 - r.1, (p - q').2 - r.2))
      (((continuous_fst.comp (continuous_const.sub continuous_id)).sub continuous_const).prodMk
        ((continuous_snd.comp (continuous_const.sub continuous_id)).sub continuous_const))
    rw [hconv p, hconv (p.1 + r.1, p.2 - r.2), hconv (p.1 - r.1, p.2 - r.2)]
    simp_rw [show ∀ q' : E × ℝ, ((p.1 + r.1, p.2 - r.2) - q') = ((p - q').1 + r.1, (p - q').2 - r.2)
        from fun _ ↦ by ext <;> dsimp <;> abel,
      show ∀ q' : E × ℝ, ((p.1 - r.1, p.2 - r.2) - q') = ((p - q').1 - r.1, (p - q').2 - r.2)
        from fun _ ↦ by ext <;> dsimp <;> abel]
    have h1 := integral_sub (hu0.const_mul 2) hup
    have h2 := integral_sub ((hu0.const_mul 2).sub hup) hum; dsimp only [Pi.sub_apply] at h1 h2
    have hF_pull : ∫ q' in B, F q' r =
        (∫ q' in B, 2 * (φ q' * u (p - q')) - φ q' * u ((p - q').1 + r.1, (p - q').2 - r.2) -
          φ q' * u ((p - q').1 - r.1, (p - q').2 - r.2)) * (masterKernel s r.2 r.1 / 2) := by
      rw [← integral_mul_const]
      exact setIntegral_congr_fun measurableSet_closedBall fun _ _ ↦ by dsimp only [F]; ring
    rw [hF_pull, ← integral_const_mul (2 : ℝ), ← h1, ← h2]; ring
  have hm_pt : ∀ q' : E × ℝ,
      masterConst (Module.finrank ℝ E) s * ∫ r in S, F q' r = φ q' * masterOperator s u (p - q') :=
    fun q' ↦ by
      rw [masterOperator_eq_symm_Ioi hs₀ hs₁ hα hu_loc hu_bdd (p - q')]
      dsimp only [S]; rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      exact setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi) fun _ _ ↦ by
        dsimp only [F]; ring
  have heq : masterOperator s uk p = ∫ q' in B, φ q' * masterOperator s u (p - q') := by
    rw [masterOperator_eq_symm_Ioi hs₀ hs₁ hs₁ (ParabolicHolder.IsLocalParabolicHolder.of_contDiff
        zero_lt_one huk_sm) huk_bdd p, houter, ← integral_integral_swap hF_int,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_closedBall fun q' _ ↦ hm_pt q'
  have hint_m : Integrable (fun q' : E × ℝ ↦ φ q' * masterOperator s u (p - q'))
      (volume.restrict B) :=
    (hF_int.integral_prod_left.const_mul (masterConst (Module.finrank ℝ E) s)).congr
      (Eventually.of_forall hm_pt)
  have hφ_one : ∫ q' in B, φ q' = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun q' hq' ↦
      Function.notMem_support.mp fun hm ↦ hq' (hsupp_sub hm)]
    exact ρ.integral_normed
  rw [heq]
  refine abs_integral_le_integral_abs.trans ((integral_mono hint_m.abs (hφ_int.mul_const MF)
    fun q' ↦ by
      rw [abs_mul, abs_of_nonneg (ρ.nonneg_normed q')]
      exact mul_le_mul_of_nonneg_left (hF_bdd (p - q')) (ρ.nonneg_normed q')).trans_eq
    (by rw [integral_mul_const, hφ_one, one_mul]))

/-- Continuity of `masterOperator s v` for bounded, temporally Lipschitz, spatially `C^2`-bounded
smooth profiles `v`. -/
theorem continuous_masterOperator_of_smooth_bounds {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {v : E × ℝ → ℝ} (hv_smooth : ContDiff ℝ (⊤ : ℕ∞) v)
    {M₀ Mt Mxx : ℝ} (hMt : 0 ≤ Mt) (hMxx : 0 ≤ Mxx) (hv_bdd : ∀ q, |v q| ≤ M₀)
    (hv_t : ∀ x : E, ∀ t₁ t₂ : ℝ, |v (x, t₁) - v (x, t₂)| ≤ Mt * |t₁ - t₂|)
    (hv_xx : ∀ y : E, ∀ t : ℝ, ‖iteratedFDeriv ℝ 2 (fun y' : E ↦ v (y', t)) y‖ ≤ Mxx) :
    Continuous (masterOperator s v) := by
  have hv_cont := hv_smooth.continuous
  have hv_xsmooth : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ v (y, t)) := fun t ↦
    hv_smooth.comp (contDiff_id.prodMk contDiff_const)
  rw [show masterOperator s v = fun p ↦ masterConst (Module.finrank ℝ E) s *
      ∫ r in Set.univ ×ˢ Set.Ioi (0 : ℝ),
        ((2 * v p - v (p.1 + r.1, p.2 - r.2) - v (p.1 - r.1, p.2 - r.2)) / 2) *
          masterKernel s r.2 r.1 from funext (masterOperator_eq_symm_Ioi hs₀ hs₁ hs₁
    (ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one hv_smooth) hv_bdd)]
  have hm_S : MeasurableSet ((Set.univ : Set E) ×ˢ Set.Ioi (0 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  refine continuous_const.mul (continuous_of_dominated
    (bound := fun r : E × ℝ ↦
      (if r.2 ≤ 1 then Mt * r.2 ^ (1 : ℝ) + Mxx * ‖r.1‖ ^ (2 * (1 : ℝ)) else 2 * M₀) *
        masterKernel s r.2 r.1)
    (fun p ↦ (continuousOn_symm_diff_masterKernel s hv_cont p).aestronglyMeasurable hm_S)
    (fun p ↦ (ae_restrict_iff' hm_S).mpr (Eventually.of_forall fun r hr ↦
      (Real.norm_eq_abs _).trans_le
        (abs_symm_diff_div_two_mul_masterKernel_le hMxx hv_bdd hv_t hv_xsmooth hv_xx p hr)))
    (integrableOn_holder_masterKernel_dom (E := E) hs₀ hs₁ zero_lt_one hMt hMxx (M₀ := M₀))
    ((ae_restrict_iff' hm_S).mpr (Eventually.of_forall fun _ _ ↦ (((((hv_cont.const_mul 2).sub
      (hv_cont.comp ((continuous_fst.add continuous_const).prodMk
        (continuous_snd.sub continuous_const)))).sub
      (hv_cont.comp ((continuous_fst.sub continuous_const).prodMk
        (continuous_snd.sub continuous_const)))).div_const 2).mul_const _))))

end HeatSemigroup

end FractionalHeat
