module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Wirtinger
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Poincaré, Sobolev–Poincaré, and Periodic-Channel Sobolev Inequalities

This module develops first-order calculus, Poincaré–Wirtinger inequalities, `L¹ → L²`
Sobolev–Poincaré inequalities, and anisotropic `W^{1,1} ↪ L²` Sobolev embeddings on the flat unit
torus `UnitAddTorus (Fin k) = (ℝ / ℤ)^k` and the periodic channel `ℝ × UnitAddCircle` (together
with its transport to `ℝ × UnitAddTorus (Fin 1)`).

## Main declarations

* `TauCeti.UnitAddTorus.torusLift`, `TauCeti.UnitAddTorus.torusPartDeriv`: the `ℤ^k`-periodic lift
  of a function on `UnitAddTorus (Fin k)` to `Fin k → ℝ` and its coordinate partial derivatives.
* `TauCeti.UnitAddTorus.integral_torusPartDeriv_eq_zero`,
  `TauCeti.UnitAddTorus.integral_mul_torusPartDeriv`: vanishing mean of partial derivatives and
  integration by parts on `UnitAddTorus (Fin k)`.
* `TauCeti.UnitAddTorus.integral_unitAddCircle_sub_integral_sq_le`,
  `TauCeti.UnitAddTorus.integral_sub_integral_sq_le_sum_torusPartDeriv_sq`: sharp `L²`
  Poincaré–Wirtinger inequality on `UnitAddCircle` and `UnitAddTorus (Fin k)` for all `k : ℕ`
  with constant `1 / (2π)²`.
* `TauCeti.UnitAddTorus.integral_sub_integral_sq_le_sq_integral_abs_torusPartDeriv_one`,
  `TauCeti.UnitAddTorus.integral_sub_integral_sq_le_sq_integral_sum_abs_torusPartDeriv_two`,
  `TauCeti.UnitAddTorus.integral_sub_integral_sq_le_two_mul_sq_integral_sqrt_sum_torusPartDeriv_sq`:
  `L¹ → L²` Sobolev–Poincaré inequalities on `UnitAddTorus (Fin 1)` and `UnitAddTorus (Fin 2)`.
* `TauCeti.UnitAddTorus.channelLift`, `TauCeti.UnitAddTorus.channelDerivX`,
  `TauCeti.UnitAddTorus.channelDerivY`: lift and coordinate derivatives on `ℝ × UnitAddCircle`.
* `TauCeti.UnitAddTorus.integral_sq_le_mul_integral_channelDeriv`,
  `TauCeti.UnitAddTorus.sqrt_integral_pow_four_le_channel`: Loomis–Whitney `W^{1,1} ↪ L²` and
  `H¹ ↪ L⁴` Sobolev embeddings on `ℝ × UnitAddCircle`, with transport corollaries
  `TauCeti.UnitAddTorus.integral_sq_le_mul_integral_channelTorusOne` and
  `TauCeti.UnitAddTorus.sqrt_integral_pow_four_le_channelTorusOne` to
  `ℝ × UnitAddTorus (Fin 1)` via `TauCeti.UnitAddTorus.channelTorusOneEquiv`.
* `TauCeti.UnitAddTorus.firstHarmonicOne`, `TauCeti.UnitAddTorus.channelGaussian`: sharp equality
  witness for the torus `L²` Wirtinger inequality and nonzero witness for the channel embedding.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Real

namespace TauCeti.UnitAddTorus

/-! ### Shared compact-space helpers -/

private lemma integrable_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma continuous_integral_circle {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [FirstCountableTopology α] {F : α → UnitAddCircle → ℝ}
    (hF : Continuous fun p : α × UnitAddCircle ↦ F p.1 p.2) :
    Continuous fun a ↦ ∫ t : UnitAddCircle, F a t := by
  let M : ℝ := ‖(⟨fun p : α × UnitAddCircle ↦ F p.1 p.2, hF⟩ : C(α × UnitAddCircle, ℝ))‖
  exact continuous_of_dominated (bound := fun _ ↦ M)
    (fun a ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun a ↦ Eventually.of_forall fun t ↦
      (ContinuousMap.mk (fun p : α × UnitAddCircle ↦ F p.1 p.2) hF).norm_coe_le_norm (a, t))
    (integrable_const M)
    (Eventually.of_forall fun t ↦ hF.comp (continuous_id.prodMk continuous_const))

private lemma coe_one_circle : ((1 : ℝ) : UnitAddCircle) = 0 := by
  rw [← QuotientAddGroup.mk_zero, QuotientAddGroup.eq]; simp

private lemma continuous_finCons_torus (m : ℕ) :
    Continuous fun p : UnitAddCircle × UnitAddTorus (Fin m) ↦
      Fin.cons (α := fun _ ↦ UnitAddCircle) p.1 p.2 :=
  continuous_pi fun j ↦ by
    refine Fin.cases ?_ (fun l ↦ ?_) j
    · simpa using continuous_fst
    · change Continuous fun p : UnitAddCircle × UnitAddTorus (Fin m) ↦ p.2 l; fun_prop

private lemma integral_torusOne_eq (f : UnitAddTorus (Fin 1) → ℝ) :
    ∫ x : UnitAddTorus (Fin 1), f x = ∫ t : UnitAddCircle, f (fun _ ↦ t) := by
  have hmp := volume_preserving_funUnique (Fin 1) UnitAddCircle
  exact (hmp.symm.integral_comp' (g := f)).symm

private lemma integral_torusTwo_eq (f : UnitAddTorus (Fin 2) → ℝ) :
    ∫ x : UnitAddTorus (Fin 2), f x =
      ∫ p : UnitAddCircle × UnitAddCircle, f ![p.1, p.2] ∂(volume.prod volume) := by
  have hmp := volume_preserving_finTwoArrow UnitAddCircle
  have he : ∀ p : UnitAddCircle × UnitAddCircle,
      (MeasurableEquiv.finTwoArrow (α := UnitAddCircle)).symm p = ![p.1, p.2] := fun p ↦ by
    ext i; fin_cases i <;> rfl
  rw [← hmp.symm.integral_comp' (g := f)]
  simp_rw [he]; rfl

/-! ### Torus lift and coordinate partial derivatives -/

section TorusCalculus

/-- The `ℤ^k`-periodic lift of a real-valued function on `UnitAddTorus (Fin k)` to `Fin k → ℝ`. -/
def torusLift {k : ℕ} (g : UnitAddTorus (Fin k) → ℝ) (y : Fin k → ℝ) : ℝ :=
  g fun i ↦ (y i : UnitAddCircle)

theorem torusLift_def {k : ℕ} (g : UnitAddTorus (Fin k) → ℝ) :
    torusLift g = fun y ↦ g fun i ↦ (y i : UnitAddCircle) := by rfl

@[simp, grind =]
theorem torusLift_apply {k : ℕ} (g : UnitAddTorus (Fin k) → ℝ) (y : Fin k → ℝ) :
    torusLift g y = g fun i ↦ (y i : UnitAddCircle) := by rfl

/-- The lift `torusLift g` is periodic with every integer vector `m : Fin k → ℤ` as a period. -/
theorem periodic_torusLift {k : ℕ} (g : UnitAddTorus (Fin k) → ℝ) (m : Fin k → ℤ) :
    Function.Periodic (torusLift g) fun i ↦ (m i : ℝ) :=
  periodic_comp_coe g m

/-- The `i`-th coordinate partial derivative of a real-valued function on `UnitAddTorus (Fin k)`. -/
def torusPartDeriv {k : ℕ} (g : UnitAddTorus (Fin k) → ℝ) (i : Fin k)
    (x : UnitAddTorus (Fin k)) : ℝ :=
  deriv (fun s : ℝ ↦ g (x + Pi.single i (s : UnitAddCircle))) 0

theorem torusPartDeriv_def {k : ℕ} (g : UnitAddTorus (Fin k) → ℝ) (i : Fin k) :
    torusPartDeriv g i = fun x ↦ deriv (fun s : ℝ ↦ g (x + Pi.single i (s : UnitAddCircle))) 0 := by
  rfl

@[simp, grind =]
theorem torusPartDeriv_apply {k : ℕ} (g : UnitAddTorus (Fin k) → ℝ) (i : Fin k)
    (x : UnitAddTorus (Fin k)) :
    torusPartDeriv g i x = deriv (fun s : ℝ ↦ g (x + Pi.single i (s : UnitAddCircle))) 0 := by
  rfl

/-- If the lift of `g` is continuous, then `g` is continuous on `UnitAddTorus (Fin k)`. -/
theorem continuous_of_continuous_torusLift {k : ℕ} {g : UnitAddTorus (Fin k) → ℝ}
    (hg : Continuous (torusLift g)) : Continuous g :=
  isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 hg

/-- If the lift of `g` is `C¹`, then `g` is continuous on `UnitAddTorus (Fin k)`. -/
theorem continuous_of_contDiff_torusLift {k : ℕ} {g : UnitAddTorus (Fin k) → ℝ}
    (hg : ContDiff ℝ 1 (torusLift g)) : Continuous g :=
  continuous_of_continuous_torusLift hg.continuous

private lemma coe_add_single_eq_update {k : ℕ} (y : Fin k → ℝ) (i : Fin k) (s : ℝ) :
    (fun j ↦ (y j : UnitAddCircle)) + Pi.single i (s : UnitAddCircle) =
      fun j ↦ (Function.update y i (y i + s) j : UnitAddCircle) := by
  ext j; by_cases hj : j = i
  · subst hj; simp [Pi.single_eq_same, Function.update_self]
  · simp [Pi.single_eq_of_ne hj, Function.update_of_ne hj]

private lemma update_add_eq_add_smul_single {k : ℕ} (y : Fin k → ℝ) (i : Fin k) (s : ℝ) :
    Function.update y i (y i + s) = y + s • Pi.single i (1 : ℝ) := by
  ext j; by_cases hj : j = i
  · subst hj; simp [Pi.single_eq_same, Function.update_self]
  · simp [Pi.single_eq_of_ne hj, Function.update_of_ne hj]

private lemma hasDerivAt_add_smul_single {k : ℕ} (y : Fin k → ℝ) (i : Fin k) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ y + s • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) t :=
  (((hasDerivAt_id' t).smul_const (Pi.single i (1 : ℝ))).const_add y).congr_deriv (one_smul _ _)

/-- At the image of `y : Fin k → ℝ`, `torusPartDeriv g i` is the 1D derivative of `torusLift g`
along the `i`-th coordinate at `y i`. -/
theorem torusPartDeriv_coe {k : ℕ} (g : UnitAddTorus (Fin k) → ℝ) (i : Fin k) (y : Fin k → ℝ) :
    torusPartDeriv g i (fun j ↦ (y j : UnitAddCircle)) =
      deriv (fun s : ℝ ↦ torusLift g (Function.update y i s)) (y i) := by
  rw [torusPartDeriv_apply, show (fun s : ℝ ↦
      g ((fun j ↦ (y j : UnitAddCircle)) + Pi.single i (s : UnitAddCircle))) =
      fun s : ℝ ↦ torusLift g (Function.update y i (y i + s)) from funext fun s ↦ by
    rw [coe_add_single_eq_update, torusLift_apply]]
  simpa only [add_zero] using
    deriv_comp_const_add (fun s : ℝ ↦ torusLift g (Function.update y i s)) (y i) 0

/-- At a differentiability point `y` of `torusLift g`, `torusPartDeriv g i` equals the Fréchet
derivative of `torusLift g` applied to the `i`-th standard basis vector. -/
theorem torusPartDeriv_coe_eq_fderiv {k : ℕ} {g : UnitAddTorus (Fin k) → ℝ} {i : Fin k}
    {y : Fin k → ℝ} (hg : DifferentiableAt ℝ (torusLift g) y) :
    torusPartDeriv g i (fun j ↦ (y j : UnitAddCircle)) =
      fderiv ℝ (torusLift g) y (Pi.single i 1) := by
  rw [torusPartDeriv_apply, show (fun s : ℝ ↦
      g ((fun j ↦ (y j : UnitAddCircle)) + Pi.single i (s : UnitAddCircle))) =
      torusLift g ∘ fun s : ℝ ↦ y + s • Pi.single i (1 : ℝ) from funext fun s ↦ by
    simp [coe_add_single_eq_update, update_add_eq_add_smul_single, torusLift_apply]]
  have hfg : HasFDerivAt (torusLift g) (fderiv ℝ (torusLift g) y)
      (y + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hg.hasFDerivAt
  exact (hfg.comp_hasDerivAt (0 : ℝ) (hasDerivAt_add_smul_single y i 0)).deriv

/-- Along the `i`-th coordinate line through `x`, a `C¹` torus function has derivative
`torusPartDeriv g i`. -/
theorem hasDerivAt_torus_single {k : ℕ} {g : UnitAddTorus (Fin k) → ℝ}
    (hg : ContDiff ℝ 1 (torusLift g)) (i : Fin k) (x : UnitAddTorus (Fin k)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (x + Pi.single i (s : UnitAddCircle)))
      (torusPartDeriv g i (x + Pi.single i (t : UnitAddCircle))) t := by
  obtain ⟨y, rfl⟩ := surjective_coe x
  have hdiff : DifferentiableAt ℝ (torusLift g) (Function.update y i (y i + t)) :=
    hg.differentiable one_ne_zero _
  rw [show (fun s : ℝ ↦ g ((fun j ↦ (y j : UnitAddCircle)) + Pi.single i (s : UnitAddCircle))) =
      torusLift g ∘ fun s : ℝ ↦ y + s • Pi.single i (1 : ℝ) from funext fun s ↦ by
    simp [coe_add_single_eq_update, update_add_eq_add_smul_single, torusLift_apply],
    coe_add_single_eq_update, torusPartDeriv_coe_eq_fderiv hdiff]
  have hfg : HasFDerivAt (torusLift g) (fderiv ℝ (torusLift g) (Function.update y i (y i + t)))
      (y + t • Pi.single i (1 : ℝ)) := update_add_eq_add_smul_single y i t ▸ hdiff.hasFDerivAt
  exact hfg.comp_hasDerivAt t (hasDerivAt_add_smul_single y i t)

/-- If `torusLift g` is `C¹`, then `torusPartDeriv g i` is continuous on `UnitAddTorus (Fin k)`. -/
theorem continuous_torusPartDeriv {k : ℕ} {g : UnitAddTorus (Fin k) → ℝ}
    (hg : ContDiff ℝ 1 (torusLift g)) (i : Fin k) : Continuous (torusPartDeriv g i) := by
  refine continuous_of_continuous_torusLift ?_
  rw [show torusLift (torusPartDeriv g i) =
      fun y ↦ fderiv ℝ (torusLift g) y (Pi.single i (1 : ℝ)) from
    funext fun y ↦ torusPartDeriv_coe_eq_fderiv (hg.differentiable one_ne_zero y)]
  exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Product rule for coordinate partial derivatives on `UnitAddTorus (Fin k)`. -/
theorem torusPartDeriv_mul {k : ℕ} {f g : UnitAddTorus (Fin k) → ℝ}
    (hf : ContDiff ℝ 1 (torusLift f)) (hg : ContDiff ℝ 1 (torusLift g))
    (i : Fin k) (x : UnitAddTorus (Fin k)) :
    torusPartDeriv (fun z ↦ f z * g z) i x =
      torusPartDeriv f i x * g x + f x * torusPartDeriv g i x := by
  have h3 := ((hasDerivAt_torus_single hf i x 0).mul (hasDerivAt_torus_single hg i x 0)).deriv
  rw [Pi.mul_def] at h3
  simpa only [torusPartDeriv_apply, QuotientAddGroup.mk_zero, Pi.single_zero, add_zero] using h3

/-- The mean value of any coordinate partial derivative of a `C¹` function on
`UnitAddTorus (Fin k)` is zero. -/
theorem integral_torusPartDeriv_eq_zero {k : ℕ} {g : UnitAddTorus (Fin k) → ℝ}
    (hg : ContDiff ℝ 1 (torusLift g)) (i : Fin k) :
    ∫ x : UnitAddTorus (Fin k), torusPartDeriv g i x = 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ UnitAddCircle) i
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ UnitAddCircle) i
    rw [← hmp.symm.integral_comp']
    have hsymm : Continuous e.symm := continuous_pi fun j ↦ by
      refine i.succAboveCases (α := fun j ↦
        Continuous fun p : UnitAddCircle × UnitAddTorus (Fin m) ↦ e.symm p j) ?_ (fun l ↦ ?_) j
      · have : (fun p : UnitAddCircle × UnitAddTorus (Fin m) ↦ e.symm p i) = Prod.fst := by
          funext p; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [this]; exact continuous_fst
      · have : (fun p : UnitAddCircle × UnitAddTorus (Fin m) ↦ e.symm p (i.succAbove l)) =
            fun p ↦ p.2 l := by
          funext p; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [this]; fun_prop
    have hint : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin m) ↦
        torusPartDeriv g i (e.symm p)) (volume.prod volume) :=
      integrable_compact ((continuous_torusPartDeriv hg i).comp hsymm)
    change ∫ p : UnitAddCircle × UnitAddTorus (Fin m), torusPartDeriv g i (e.symm p)
      ∂(volume.prod volume) = 0
    rw [integral_prod_symm _ hint]
    have hzero : ∀ z : UnitAddTorus (Fin m),
        ∫ t : UnitAddCircle, torusPartDeriv g i (e.symm (t, z)) = 0 := fun z ↦ by
      rw [← UnitAddCircle.intervalIntegral_preimage 0]
      have h0 : ∀ s : ℝ, e.symm ((s : UnitAddCircle), z) =
          e.symm (0, z) + (Pi.single i (s : UnitAddCircle) : UnitAddTorus (Fin (m + 1))) :=
        fun s ↦ by
          ext j
          refine i.succAboveCases (α := fun j ↦
            e.symm ((s : UnitAddCircle), z) j =
              (e.symm (0, z) +
                (Pi.single i (s : UnitAddCircle) : UnitAddTorus (Fin (m + 1)))) j)
            ?_ (fun l ↦ ?_) j
          · simp [e, Pi.single_eq_same]
          · simp [e]
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun r : ℝ ↦ g (e.symm ((r : UnitAddCircle), z)))
            (torusPartDeriv g i (e.symm ((s : UnitAddCircle), z))) s := fun s _ ↦ by
        simpa only [← h0] using hasDerivAt_torus_single hg i (e.symm (0, z)) s
      have hcont_s : Continuous fun s : ℝ ↦ torusPartDeriv g i (e.symm ((s : UnitAddCircle), z)) :=
        (continuous_torusPartDeriv hg i).comp
          (hsymm.comp (QuotientAddGroup.continuous_mk.prodMk continuous_const))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_s.intervalIntegrable 0 1)
      simpa only [zero_add, coe_one_circle, QuotientAddGroup.mk_zero, sub_self] using hftc
    simp_rw [hzero, integral_zero]

/-- Integration by parts for `C¹` functions on `UnitAddTorus (Fin k)`. -/
theorem integral_mul_torusPartDeriv {k : ℕ} {f g : UnitAddTorus (Fin k) → ℝ}
    (hf : ContDiff ℝ 1 (torusLift f)) (hg : ContDiff ℝ 1 (torusLift g)) (i : Fin k) :
    ∫ x : UnitAddTorus (Fin k), f x * torusPartDeriv g i x =
      -∫ x : UnitAddTorus (Fin k), torusPartDeriv f i x * g x := by
  have h0 := integral_torusPartDeriv_eq_zero (g := fun x ↦ f x * g x) (hf.mul hg) i
  have hrewrite : (fun x ↦ torusPartDeriv (fun z ↦ f z * g z) i x) =
      fun x ↦ torusPartDeriv f i x * g x + f x * torusPartDeriv g i x :=
    funext fun x ↦ torusPartDeriv_mul hf hg i x
  have hc1 : Continuous fun x ↦ torusPartDeriv f i x * g x :=
    (continuous_torusPartDeriv hf i).mul (continuous_of_contDiff_torusLift hg)
  have hc2 : Continuous fun x ↦ f x * torusPartDeriv g i x :=
    (continuous_of_contDiff_torusLift hf).mul (continuous_torusPartDeriv hg i)
  rw [hrewrite, integral_add (integrable_compact hc1) (integrable_compact hc2)] at h0
  linarith

end TorusCalculus

/-! ### Sharp `L²` Poincaré–Wirtinger inequality on `UnitAddCircle` and `UnitAddTorus (Fin k)` -/

section PoincareWirtinger

private lemma deriv_circle_lift (f : UnitAddCircle → ℝ) (s : ℝ) :
    deriv (fun r : ℝ ↦ f (r : UnitAddCircle)) s =
      deriv (fun r : ℝ ↦ f ((s : UnitAddCircle) + (r : UnitAddCircle))) 0 := by
  have hcomp := deriv_comp_const_add (fun r : ℝ ↦ f (r : UnitAddCircle)) s 0
  have heq : (fun r : ℝ ↦ f ((s + r : ℝ) : UnitAddCircle)) =
      fun r : ℝ ↦ f ((s : UnitAddCircle) + (r : UnitAddCircle)) :=
    funext fun r ↦ by simp [QuotientAddGroup.mk_add]
  rw [heq] at hcomp
  simpa only [add_zero] using hcomp.symm

/-- Sharp 1D `L²` Poincaré–Wirtinger inequality on `UnitAddCircle`:
`∫ (f t - ∫ f)² ≤ (2π)⁻² ∫ (f' t)²`. -/
theorem integral_unitAddCircle_sub_integral_sq_le {f : UnitAddCircle → ℝ}
    (hf : ContDiff ℝ 1 fun s : ℝ ↦ f (s : UnitAddCircle)) :
    ∫ t : UnitAddCircle, (f t - ∫ s : UnitAddCircle, f s) ^ 2 ≤
      1 / (2 * π) ^ 2 *
        ∫ t : UnitAddCircle, (deriv (fun s : ℝ ↦ f (t + (s : UnitAddCircle))) 0) ^ 2 := by
  let F : ℝ → ℝ := fun s ↦ f (s : UnitAddCircle)
  have hFderiv : ∀ s : ℝ, HasDerivAt F (deriv F s) s :=
    fun s ↦ (hf.differentiable one_ne_zero s).hasDerivAt
  have hF'cont : Continuous (deriv F) := hf.continuous_deriv le_rfl
  have hFac : AbsolutelyContinuousOnInterval F 0 1 :=
    hf.continuous.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun t _ ↦ hFderiv t) (hF'cont.intervalIntegrable 0 1)
  have hF'L2 : MemLp (deriv F) 2 (volume.restrict (Ioc 0 1)) :=
    hF'cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self 2
  have hF01 : F 0 = F 1 := by simp only [F, QuotientAddGroup.mk_zero, coe_one_circle]
  have hw := TauCeti.integral_norm_sub_average_sq_le (a := (0 : ℝ)) (b := 1) zero_lt_one
    hFac (Eventually.of_forall fun t _ ↦ hFderiv t) hF01 hF'L2
  have havg : ⨍ y in (0 : ℝ)..1, F y = ∫ s : UnitAddCircle, f s := by
    rw [interval_average_eq]; simpa [F] using UnitAddCircle.intervalIntegral_preimage 0 f
  have hlhs : ∫ x in (0 : ℝ)..1, ‖F x - ⨍ y in (0 : ℝ)..1, F y‖ ^ 2 =
      ∫ t : UnitAddCircle, (f t - ∫ s : UnitAddCircle, f s) ^ 2 := by
    rw [havg]; simp_rw [Real.norm_eq_abs, sq_abs]
    have h1 := UnitAddCircle.intervalIntegral_preimage 0
      (fun t : UnitAddCircle ↦ (f t - ∫ s : UnitAddCircle, f s) ^ 2)
    rw [zero_add] at h1; exact h1
  have hrhs : ∫ x in (0 : ℝ)..1, ‖deriv F x‖ ^ 2 =
      ∫ t : UnitAddCircle, (deriv (fun s : ℝ ↦ f (t + (s : UnitAddCircle))) 0) ^ 2 := by
    dsimp only [F]
    simp_rw [Real.norm_eq_abs, sq_abs, deriv_circle_lift f]
    have h1 := UnitAddCircle.intervalIntegral_preimage 0
      (fun t : UnitAddCircle ↦ (deriv (fun s : ℝ ↦ f (t + (s : UnitAddCircle))) 0) ^ 2)
    rw [zero_add] at h1; exact h1
  rw [hlhs, hrhs] at hw
  have hconst : ((1 - 0 : ℝ) / (2 * π)) ^ 2 = 1 / (2 * π) ^ 2 := by ring
  simpa only [hconst] using hw

private lemma sq_integral_le_integral_sq_circle {f : UnitAddCircle → ℝ} (hf : Continuous f) :
    (∫ t : UnitAddCircle, f t) ^ 2 ≤ ∫ t : UnitAddCircle, f t ^ 2 := by
  set m := ∫ t : UnitAddCircle, f t
  have hnonneg : 0 ≤ ∫ t : UnitAddCircle, (f t - m) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun t : UnitAddCircle ↦ (f t - m) ^ 2) =
      fun t ↦ (f t ^ 2 - 2 * m * f t) + m ^ 2 := funext fun t ↦ by ring
  have hc1 : Continuous fun t : UnitAddCircle ↦ f t ^ 2 := by fun_prop
  have hc2 : Continuous fun t : UnitAddCircle ↦ 2 * m * f t := by fun_prop
  have hc12 : Continuous fun t : UnitAddCircle ↦ f t ^ 2 - 2 * m * f t := by fun_prop
  rw [hexp, integral_add (integrable_compact hc12) (integrable_const _),
    integral_sub (integrable_compact hc1) (integrable_compact hc2),
    integral_const_mul, integral_const] at hnonneg
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hnonneg
  nlinarith

private lemma integral_torusSucc_eq {m : ℕ} {f : UnitAddTorus (Fin (m + 1)) → ℝ}
    (hf : Continuous f) :
    ∫ x : UnitAddTorus (Fin (m + 1)), f x =
      ∫ z : UnitAddTorus (Fin m), ∫ t : UnitAddCircle, f (Fin.cons t z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ UnitAddCircle) 0
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ UnitAddCircle) 0
  have he : ∀ p : UnitAddCircle × UnitAddTorus (Fin m),
      e.symm p = Fin.cons (α := fun _ ↦ UnitAddCircle) p.1 p.2 := fun p ↦ by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hcons := continuous_finCons_torus m
  rw [← hmp.symm.integral_comp']
  change ∫ p : UnitAddCircle × UnitAddTorus (Fin m), f (e.symm p) ∂(volume.prod volume) = _
  simp_rw [he]
  exact integral_prod_symm (f := fun p ↦ f (Fin.cons p.1 p.2)) (integrable_compact (by fun_prop))

/-- Conditional variance (Efron–Stein) decomposition along the `0`-th coordinate of
`UnitAddTorus (Fin (m + 1))`. -/
private lemma torus_variance_decomp {m : ℕ} {g : UnitAddTorus (Fin (m + 1)) → ℝ}
    (hg : Continuous g) :
    ∫ x : UnitAddTorus (Fin (m + 1)), (g x - ∫ y, g y) ^ 2 =
      (∫ z : UnitAddTorus (Fin m),
        ∫ t : UnitAddCircle, (g (Fin.cons t z) - ∫ s : UnitAddCircle, g (Fin.cons s z)) ^ 2) +
      ∫ z : UnitAddTorus (Fin m), ((∫ s : UnitAddCircle, g (Fin.cons s z)) - ∫ y, g y) ^ 2 := by
  have hcons := continuous_finCons_torus m
  let gBar : UnitAddTorus (Fin m) → ℝ := fun z ↦ ∫ t : UnitAddCircle, g (Fin.cons t z)
  let μg : ℝ := ∫ y : UnitAddTorus (Fin (m + 1)), g y
  have hgBar_cont : Continuous gBar :=
    continuous_integral_circle (F := fun z t ↦ g (Fin.cons t z))
      (hg.comp (hcons.comp continuous_swap))
  rw [integral_torusSucc_eq (by fun_prop)]
  have hslice : ∀ z : UnitAddTorus (Fin m),
      ∫ t : UnitAddCircle, (g (Fin.cons t z) - μg) ^ 2 =
        (∫ t : UnitAddCircle, (g (Fin.cons t z) - gBar z) ^ 2) + (gBar z - μg) ^ 2 := fun z ↦ by
    have hgz : Continuous fun t : UnitAddCircle ↦ g (Fin.cons t z) := by fun_prop
    have hzero : ∫ t : UnitAddCircle, (g (Fin.cons t z) - gBar z) = 0 := by
      rw [integral_sub (integrable_compact hgz) (integrable_const _)]; simp [gBar, Measure.real]
    have hexp : (fun t : UnitAddCircle ↦ (g (Fin.cons t z) - μg) ^ 2) =
        fun t ↦ ((g (Fin.cons t z) - gBar z) ^ 2 +
          2 * (gBar z - μg) * (g (Fin.cons t z) - gBar z)) + (gBar z - μg) ^ 2 :=
      funext fun t ↦ by ring
    have hc1 : Continuous fun t : UnitAddCircle ↦ (g (Fin.cons t z) - gBar z) ^ 2 := by fun_prop
    have hc2 : Continuous fun t : UnitAddCircle ↦
        2 * (gBar z - μg) * (g (Fin.cons t z) - gBar z) := by fun_prop
    have hc12 : Continuous fun t : UnitAddCircle ↦
        (g (Fin.cons t z) - gBar z) ^ 2 +
          2 * (gBar z - μg) * (g (Fin.cons t z) - gBar z) := by fun_prop
    rw [hexp, integral_add (integrable_compact hc12) (integrable_const _),
      integral_add (integrable_compact hc1) (integrable_compact hc2),
      integral_const_mul, hzero, mul_zero, add_zero, integral_const]
    simp [Measure.real]
  simp_rw [show ∫ y, g y = μg from rfl, hslice]
  have hcA : Continuous fun p : UnitAddCircle × UnitAddTorus (Fin m) ↦
      (g (Fin.cons p.1 p.2) - gBar p.2) ^ 2 := by fun_prop
  have hcB : Continuous fun z : UnitAddTorus (Fin m) ↦ (gBar z - μg) ^ 2 := by fun_prop
  exact integral_add (integrable_compact (μ := volume.prod volume) hcA).integral_prod_right
    (integrable_compact hcB)

/-- Differentiating the marginal average `gBar z = ∫ t, g (Fin.cons t z)` under the integral sign:
its lift is `C¹` and its `j`-th partial derivative is the average of `torusPartDeriv g j.succ`. -/
private lemma contDiff_and_deriv_marginal {m : ℕ} {g : UnitAddTorus (Fin (m + 1)) → ℝ}
    (hg : ContDiff ℝ 1 (torusLift g)) :
    let gBar : UnitAddTorus (Fin m) → ℝ := fun z ↦ ∫ t : UnitAddCircle, g (Fin.cons t z)
    ContDiff ℝ 1 (torusLift gBar) ∧
      ∀ (j : Fin m) (z : UnitAddTorus (Fin m)),
        torusPartDeriv gBar j z = ∫ t : UnitAddCircle, torusPartDeriv g j.succ (Fin.cons t z) := by
  intro gBar
  have hcons := continuous_finCons_torus m
  have hg_cont : Continuous g := continuous_of_contDiff_torusLift hg
  let L : UnitAddCircle → (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ := fun t w ↦
    ∑ j : Fin m, torusPartDeriv g j.succ (Fin.cons t fun l ↦ (w l : UnitAddCircle)) •
      ContinuousLinearMap.proj (R := ℝ) j
  have hL_cont : Continuous fun p : UnitAddCircle × (Fin m → ℝ) ↦ L p.1 p.2 := by
    refine continuous_finsetSum _ fun j _ ↦ ?_
    have harg : Continuous fun p : UnitAddCircle × (Fin m → ℝ) ↦
        Fin.cons (α := fun _ ↦ UnitAddCircle) p.1 (fun l ↦ (p.2 l : UnitAddCircle)) :=
      hcons.comp (continuous_fst.prodMk (continuous_pi fun l ↦ by fun_prop))
    have hc := (continuous_torusPartDeriv hg j.succ).comp harg
    fun_prop
  have hL_fderiv : ∀ (t : UnitAddCircle) (w : Fin m → ℝ),
      HasFDerivAt (fun w' : Fin m → ℝ ↦ g (Fin.cons t fun l ↦ (w' l : UnitAddCircle)))
        (L t w) w := fun t w ↦ by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    have hfun : (fun w' : Fin m → ℝ ↦
          g (Fin.cons (s : UnitAddCircle) fun l ↦ (w' l : UnitAddCircle))) =
        torusLift g ∘ fun w' : Fin m → ℝ ↦ Fin.cons s w' := funext fun w' ↦ by
      simp only [Function.comp_apply, torusLift_apply]; congr 1; ext j
      refine Fin.cases ?_ (fun l ↦ ?_) j <;> simp
    rw [hfun]
    let ι : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) := ContinuousLinearMap.pi fun j ↦
      Fin.cases (0 : (Fin m → ℝ) →L[ℝ] ℝ) (fun l ↦ ContinuousLinearMap.proj (R := ℝ) l) j
    have hcons_deriv : HasFDerivAt (fun w' : Fin m → ℝ ↦ Fin.cons s w') ι w := by
      have heq : (fun w' : Fin m → ℝ ↦ Fin.cons s w') =
          fun w' ↦ Fin.cons s (0 : Fin m → ℝ) + ι w' := funext fun w' ↦ by
        ext j; refine Fin.cases ?_ (fun l ↦ ?_) j <;> simp [ι]
      rw [heq]; exact (ι.hasFDerivAt (x := w)).const_add (Fin.cons s (0 : Fin m → ℝ))
    convert (hg.differentiable one_ne_zero (Fin.cons s w)).hasFDerivAt.comp w hcons_deriv using 1
    ext v
    have hv_eq : ι v = ∑ j : Fin m, v j • Pi.single j.succ (1 : ℝ) := by
      ext i; refine Fin.cases ?_ (fun l ↦ ?_) i <;> simp [ι, Finset.sum_apply, Pi.single_apply]
    rw [ContinuousLinearMap.comp_apply, hv_eq, map_sum]
    simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoe : Fin.cons (α := fun _ ↦ UnitAddCircle) (s : UnitAddCircle)
        (fun l ↦ (w l : UnitAddCircle)) =
        fun i ↦ (Fin.cons (α := fun _ ↦ ℝ) s w i : UnitAddCircle) := by
      ext i; refine Fin.cases ?_ (fun l ↦ ?_) i <;> simp
    change torusPartDeriv g j.succ (Fin.cons (s : UnitAddCircle) fun l ↦ (w l : UnitAddCircle)) *
        v j = v j * fderiv ℝ (torusLift g) (Fin.cons s w) (Pi.single j.succ 1)
    rw [hcoe, torusPartDeriv_coe_eq_fderiv (hg.differentiable one_ne_zero (Fin.cons s w)), mul_comm]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ (t : UnitAddCircle) (w : Fin m → ℝ), ‖L t w‖ ≤ C := by
    let M : Fin m → ℝ := fun j ↦
      ‖(⟨torusPartDeriv g j.succ, continuous_torusPartDeriv hg j.succ⟩ :
        C(UnitAddTorus (Fin (m + 1)), ℝ))‖
    refine ⟨∑ j : Fin m, M j * ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j‖,
      fun t w ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)⟩
    rw [norm_smul, Real.norm_eq_abs]; gcongr
    exact (ContinuousMap.mk (torusPartDeriv g j.succ)
      (continuous_torusPartDeriv hg j.succ)).norm_coe_le_norm _
  have hgBar_fderiv : ∀ w : Fin m → ℝ,
      HasFDerivAt (torusLift gBar) (∫ t : UnitAddCircle, L t w) w := fun w ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
      (F := fun (w' : Fin m → ℝ) (t : UnitAddCircle) ↦
        g (Fin.cons t fun l ↦ (w' l : UnitAddCircle)))
      (F' := fun (w' : Fin m → ℝ) (t : UnitAddCircle) ↦ L t w')
      (bound := fun _ ↦ C) (x₀ := w) (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun w' ↦ (by fun_prop : Continuous fun t : UnitAddCircle ↦
        g (Fin.cons t fun l ↦ (w' l : UnitAddCircle))).aestronglyMeasurable)
      (integrable_compact (by fun_prop))
      ((by fun_prop : Continuous fun t : UnitAddCircle ↦ L t w).aestronglyMeasurable)
      (Eventually.of_forall fun t w' _ ↦ hC t w') (integrable_const C)
      (Eventually.of_forall fun t w' _ ↦ hL_fderiv t w')
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun w ↦ (hgBar_fderiv w).differentiableAt, ?_⟩, fun j z ↦ ?_⟩
  · rw [show fderiv ℝ (torusLift gBar) = fun w ↦ ∫ t : UnitAddCircle, L t w from
      funext fun w ↦ (hgBar_fderiv w).fderiv]
    exact continuous_of_dominated (bound := fun _ ↦ C)
      (fun w ↦ (by fun_prop : Continuous fun t : UnitAddCircle ↦ L t w).aestronglyMeasurable)
      (fun w ↦ Eventually.of_forall fun t ↦ hC t w) (integrable_const C)
      (Eventually.of_forall fun t ↦ by fun_prop)
  · obtain ⟨w, rfl⟩ := surjective_coe z
    have hint_L : Integrable (fun t : UnitAddCircle ↦ L t w) volume :=
      (by fun_prop : Continuous fun t : UnitAddCircle ↦ L t w).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [torusPartDeriv_coe_eq_fderiv (hgBar_fderiv w).differentiableAt, (hgBar_fderiv w).fderiv,
      ContinuousLinearMap.integral_apply hint_L]
    congr 1; funext t; simp [L, Pi.single_apply]

/-- Sharp `L²` Poincaré–Wirtinger inequality on `UnitAddTorus (Fin k)` for all `k : ℕ`:
`∫ (g x - ∫ g)² ≤ (2π)⁻² ∫ ∑ i, (torusPartDeriv g i x)²`. -/
theorem integral_sub_integral_sq_le_sum_torusPartDeriv_sq {k : ℕ} {g : UnitAddTorus (Fin k) → ℝ}
    (hg : ContDiff ℝ 1 (torusLift g)) :
    ∫ x : UnitAddTorus (Fin k), (g x - ∫ y : UnitAddTorus (Fin k), g y) ^ 2 ≤
      1 / (2 * π) ^ 2 *
        ∫ x : UnitAddTorus (Fin k), ∑ i : Fin k, torusPartDeriv g i x ^ 2 := by
  induction k with
  | zero =>
    have hconst : ∀ x : UnitAddTorus (Fin 0), g x = g (fun i ↦ Fin.elim0 i) := fun x ↦
      congrArg g (funext fun i ↦ Fin.elim0 i)
    simp [hconst, Measure.real]
  | succ m ih =>
    have hcons := continuous_finCons_torus m
    have hg_cont : Continuous g := continuous_of_contDiff_torusLift hg
    let gBar : UnitAddTorus (Fin m) → ℝ := fun z ↦ ∫ t : UnitAddCircle, g (Fin.cons t z)
    obtain ⟨hgBar_cd, hgBar_deriv⟩ := contDiff_and_deriv_marginal hg
    have hgBar_cont : Continuous gBar := continuous_of_contDiff_torusLift hgBar_cd
    have hcd0 : Continuous (torusPartDeriv g 0) := continuous_torusPartDeriv hg 0
    have hterm1 : ∫ z : UnitAddTorus (Fin m),
        ∫ t : UnitAddCircle, (g (Fin.cons t z) - gBar z) ^ 2 ≤
          1 / (2 * π) ^ 2 * ∫ x : UnitAddTorus (Fin (m + 1)), torusPartDeriv g 0 x ^ 2 := by
      have hslice : ∀ z : UnitAddTorus (Fin m),
          ∫ t : UnitAddCircle, (g (Fin.cons t z) - gBar z) ^ 2 ≤
            1 / (2 * π) ^ 2 * ∫ t : UnitAddCircle, torusPartDeriv g 0 (Fin.cons t z) ^ 2 := by
        intro z; obtain ⟨w, rfl⟩ := surjective_coe z
        have hcd : ContDiff ℝ 1 fun s : ℝ ↦
            g (Fin.cons (s : UnitAddCircle) fun l ↦ (w l : UnitAddCircle)) := by
          have heq : (fun s : ℝ ↦
              g (Fin.cons (s : UnitAddCircle) fun l ↦ (w l : UnitAddCircle))) =
              fun s ↦ torusLift g (Fin.cons s w) := funext fun s ↦ by
            rw [torusLift_apply]; congr 1; ext j; refine Fin.cases ?_ (fun l ↦ ?_) j <;> simp
          rw [heq]
          exact hg.comp (contDiff_pi.2 fun j ↦ by
            refine Fin.cases ?_ (fun l ↦ ?_) j
            · change ContDiff ℝ 1 (fun s : ℝ ↦ s); fun_prop
            · exact contDiff_const)
        have hderiv : ∀ t : UnitAddCircle,
            deriv (fun s : ℝ ↦ g (Fin.cons (t + (s : UnitAddCircle))
              fun l ↦ (w l : UnitAddCircle))) 0 =
              torusPartDeriv g 0 (Fin.cons t fun l ↦ (w l : UnitAddCircle)) := fun t ↦ by
          rw [torusPartDeriv_apply]; congr 1; funext s; congr 1; ext j
          refine Fin.cases ?_ (fun l ↦ ?_) j <;> simp
        simpa only [gBar, hderiv] using integral_unitAddCircle_sub_integral_sq_le
          (f := fun t : UnitAddCircle ↦ g (Fin.cons t fun l ↦ (w l : UnitAddCircle))) hcd
      have hint_L : Integrable fun z : UnitAddTorus (Fin m) ↦
          ∫ t : UnitAddCircle, (g (Fin.cons t z) - gBar z) ^ 2 :=
        (integrable_compact (μ := volume.prod volume) (by fun_prop : Continuous fun
          p : UnitAddCircle × UnitAddTorus (Fin m) ↦
            (g (Fin.cons p.1 p.2) - gBar p.2) ^ 2)).integral_prod_right
      have hint_R : Integrable fun z : UnitAddTorus (Fin m) ↦
          1 / (2 * π) ^ 2 * ∫ t : UnitAddCircle, torusPartDeriv g 0 (Fin.cons t z) ^ 2 :=
        (integrable_compact (μ := volume.prod volume) (by fun_prop : Continuous fun
          p : UnitAddCircle × UnitAddTorus (Fin m) ↦
            torusPartDeriv g 0 (Fin.cons p.1 p.2) ^ 2)).integral_prod_right.const_mul _
      refine (integral_mono hint_L hint_R hslice).trans_eq ?_
      rw [integral_const_mul, integral_torusSucc_eq (by fun_prop)]
    have hterm2 : ∫ z : UnitAddTorus (Fin m), (gBar z - ∫ y, g y) ^ 2 ≤
        1 / (2 * π) ^ 2 *
          ∫ x : UnitAddTorus (Fin (m + 1)), ∑ j : Fin m, torusPartDeriv g j.succ x ^ 2 := by
      rw [integral_torusSucc_eq hg_cont]
      refine (ih hgBar_cd).trans ?_
      gcongr
      have hcS : Continuous fun x : UnitAddTorus (Fin (m + 1)) ↦
          ∑ j : Fin m, torusPartDeriv g j.succ x ^ 2 :=
        continuous_finsetSum _ fun j _ ↦ (continuous_torusPartDeriv hg j.succ).pow 2
      rw [integral_torusSucc_eq hcS]
      refine integral_mono
        (integrable_compact (continuous_finsetSum _ fun j _ ↦
          (continuous_torusPartDeriv hgBar_cd j).pow 2))
        (integrable_compact (μ := volume.prod volume)
          (hcS.comp hcons)).integral_prod_right fun z ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ by
        have hc := continuous_torusPartDeriv hg j.succ
        exact integrable_compact (by fun_prop : Continuous fun t : UnitAddCircle ↦
          torusPartDeriv g j.succ (Fin.cons t z) ^ 2)]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hgBar_deriv j z]
      have hc := continuous_torusPartDeriv hg j.succ
      exact sq_integral_le_integral_sq_circle (by fun_prop)
    rw [torus_variance_decomp hg_cont]
    have hcS : Continuous fun x : UnitAddTorus (Fin (m + 1)) ↦
        ∑ j : Fin m, torusPartDeriv g j.succ x ^ 2 :=
      continuous_finsetSum _ fun j _ ↦ by
        have hc := continuous_torusPartDeriv hg j.succ; fun_prop
    have hcombine : (∫ x : UnitAddTorus (Fin (m + 1)), torusPartDeriv g 0 x ^ 2) +
        (∫ x : UnitAddTorus (Fin (m + 1)), ∑ j : Fin m, torusPartDeriv g j.succ x ^ 2) =
        ∫ x : UnitAddTorus (Fin (m + 1)), ∑ i : Fin (m + 1), torusPartDeriv g i x ^ 2 := by
      rw [← integral_add (integrable_compact (by fun_prop)) (integrable_compact hcS)]
      exact integral_congr_ae (Eventually.of_forall fun x ↦
        (Fin.sum_univ_succ fun i : Fin (m + 1) ↦ torusPartDeriv g i x ^ 2).symm)
    calc (∫ z : UnitAddTorus (Fin m), ∫ t : UnitAddCircle, (g (Fin.cons t z) - gBar z) ^ 2) +
            ∫ z : UnitAddTorus (Fin m), (gBar z - ∫ y, g y) ^ 2
        ≤ (1 / (2 * π) ^ 2 * ∫ x, torusPartDeriv g 0 x ^ 2) +
            (1 / (2 * π) ^ 2 * ∫ x, ∑ j : Fin m, torusPartDeriv g j.succ x ^ 2) :=
          add_le_add hterm1 hterm2
      _ = 1 / (2 * π) ^ 2 * ∫ x, ∑ i : Fin (m + 1), torusPartDeriv g i x ^ 2 := by
          rw [← mul_add, hcombine]

end PoincareWirtinger

/-! ### `L¹ → L²` Sobolev–Poincaré on `UnitAddTorus (Fin 1)` and `UnitAddTorus (Fin 2)` -/

section TorusSobolevPoincare

/-- Pointwise oscillation bound on `UnitAddCircle`: `|f t₁ - f t₂| ≤ ∫ |f'|`. -/
private lemma abs_sub_le_integral_abs_deriv_circle {f : UnitAddCircle → ℝ}
    (hf : ContDiff ℝ 1 fun s : ℝ ↦ f (s : UnitAddCircle)) (t₁ t₂ : UnitAddCircle) :
    |f t₁ - f t₂| ≤
      ∫ t : UnitAddCircle, |deriv (fun s : ℝ ↦ f (t + (s : UnitAddCircle))) 0| := by
  let F : ℝ → ℝ := fun s ↦ f (s : UnitAddCircle)
  obtain ⟨s₁, rfl⟩ := QuotientAddGroup.mk_surjective t₁
  obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (t₂ - (s₁ : UnitAddCircle))
  let r : ℝ := Int.fract d
  have hr0 : 0 ≤ r := Int.fract_nonneg d
  have hr1 : r ≤ 1 := (Int.fract_lt_one d).le
  have hr_coe : (r : UnitAddCircle) = t₂ - (s₁ : UnitAddCircle) := by
    rw [← hd, QuotientAddGroup.eq]
    refine ⟨⌊d⌋, ?_⟩
    simp only [r, Int.fract, zsmul_eq_mul, mul_one]; ring
  have ht₂ : t₂ = ((s₁ + r : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.mk_add, hr_coe, add_sub_cancel]
  have hF'cont : Continuous (deriv F) := hf.continuous_deriv le_rfl
  have hftc : ∫ s in s₁..(s₁ + r), deriv F s = F (s₁ + r) - F s₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hf.differentiable one_ne_zero s).hasDerivAt)
      (hF'cont.intervalIntegrable s₁ (s₁ + r))
  have hle1 : |f (s₁ : UnitAddCircle) - f t₂| ≤ ∫ s in s₁..(s₁ + r), |deriv F s| := by
    rw [show f (s₁ : UnitAddCircle) - f t₂ = -(F (s₁ + r) - F s₁) by simp [F, ht₂],
      abs_neg, ← hftc]
    exact intervalIntegral.abs_integral_le_integral_abs (by linarith)
  have hle2 : ∫ s in s₁..(s₁ + r), |deriv F s| ≤ ∫ s in s₁..(s₁ + 1), |deriv F s| := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set
      (hF'cont.abs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans (by linarith)⟩)
  have heq3 : ∫ s in s₁..(s₁ + 1), |deriv F s| =
      ∫ t : UnitAddCircle, |deriv (fun s : ℝ ↦ f (t + (s : UnitAddCircle))) 0| := by
    dsimp only [F]
    simp_rw [deriv_circle_lift f]
    exact UnitAddCircle.intervalIntegral_preimage s₁
      (fun t : UnitAddCircle ↦ |deriv (fun s : ℝ ↦ f (t + (s : UnitAddCircle))) 0|)
  exact (hle1.trans hle2).trans_eq heq3

/-- `L¹ → L²` Sobolev–Poincaré inequality on `UnitAddTorus (Fin 1)`:
`∫ (g x - ∫ g)² ≤ (∫ |torusPartDeriv g 0 x|)²`. -/
theorem integral_sub_integral_sq_le_sq_integral_abs_torusPartDeriv_one
    {g : UnitAddTorus (Fin 1) → ℝ} (hg : ContDiff ℝ 1 (torusLift g)) :
    ∫ x : UnitAddTorus (Fin 1), (g x - ∫ y : UnitAddTorus (Fin 1), g y) ^ 2 ≤
      (∫ x : UnitAddTorus (Fin 1), |torusPartDeriv g 0 x|) ^ 2 := by
  let f : UnitAddCircle → ℝ := fun t ↦ g fun _ ↦ t
  have hf_cd : ContDiff ℝ 1 fun s : ℝ ↦ f (s : UnitAddCircle) :=
    hg.comp (contDiff_pi.2 fun _ ↦ by change ContDiff ℝ 1 (fun s : ℝ ↦ s); fun_prop)
  have hf_cont : Continuous f :=
    (continuous_of_contDiff_torusLift hg).comp (continuous_pi fun _ ↦ continuous_id)
  have hderiv_eq : ∀ t : UnitAddCircle,
      deriv (fun s : ℝ ↦ f (t + (s : UnitAddCircle))) 0 = torusPartDeriv g 0 (fun _ ↦ t) := by
    intro t; rw [torusPartDeriv_apply]; congr 1; funext s
    change g (fun _ ↦ t + (s : UnitAddCircle)) = g ((fun _ ↦ t) + Pi.single 0 (s : UnitAddCircle))
    congr 1; ext i; fin_cases i; simp [Pi.single_eq_same]
  have hpt : ∀ t : UnitAddCircle,
      |f t - ∫ s : UnitAddCircle, f s| ≤
        ∫ s : UnitAddCircle, |deriv (fun r : ℝ ↦ f (s + (r : UnitAddCircle))) 0| := fun t ↦ by
    have hsub : f t - ∫ s : UnitAddCircle, f s = ∫ s : UnitAddCircle, (f t - f s) := by
      rw [integral_sub (integrable_const _) (integrable_compact hf_cont), integral_const]
      simp [Measure.real]
    rw [hsub]
    calc |∫ s : UnitAddCircle, (f t - f s)|
        ≤ ∫ s : UnitAddCircle, |f t - f s| := abs_integral_le_integral_abs
      _ ≤ ∫ _s : UnitAddCircle,
            ∫ r : UnitAddCircle, |deriv (fun u : ℝ ↦ f (r + (u : UnitAddCircle))) 0| :=
          integral_mono (integrable_compact (by fun_prop)) (integrable_const _)
            (fun s ↦ abs_sub_le_integral_abs_deriv_circle hf_cd t s)
      _ = _ := by simp [Measure.real]
  rw [integral_torusOne_eq, integral_torusOne_eq, integral_torusOne_eq]
  simp_rw [← hderiv_eq]
  have hle : ∫ t : UnitAddCircle, (f t - ∫ s : UnitAddCircle, f s) ^ 2 ≤
      ∫ _t : UnitAddCircle,
        (∫ r : UnitAddCircle, |deriv (fun u : ℝ ↦ f (r + (u : UnitAddCircle))) 0|) ^ 2 :=
    integral_mono (integrable_compact (by fun_prop)) (integrable_const _) fun t ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt t) 2
  simpa [f, Measure.real] using hle

/-- Pointwise Loomis–Whitney slice bound on `UnitAddCircle × UnitAddCircle`: if `h` is continuous
with mean `0` and satisfies coordinate oscillation bounds `A`, `B`, then `|h(s, t)| ≤ A t + ∫ B`. -/
private lemma abs_le_osc_add_integral_of_mean_zero {h : UnitAddCircle × UnitAddCircle → ℝ}
    {A B : UnitAddCircle → ℝ} (hh : Continuous h) (hB : Continuous B)
    (hmean : ∫ s : UnitAddCircle, ∫ t : UnitAddCircle, h (s, t) = 0)
    (hosc : ∀ s s' t t' : UnitAddCircle, |h (s, t) - h (s', t')| ≤ A t + B s')
    (s t : UnitAddCircle) :
    |h (s, t)| ≤ A t + ∫ s' : UnitAddCircle, B s' := by
  have hrepr : h (s, t) = ∫ s' : UnitAddCircle, ∫ t' : UnitAddCircle, (h (s, t) - h (s', t')) := by
    have hinner : ∀ s' : UnitAddCircle,
        ∫ t' : UnitAddCircle, (h (s, t) - h (s', t')) =
          h (s, t) - ∫ t' : UnitAddCircle, h (s', t') := fun s' ↦ by
      rw [integral_sub (integrable_const _) (integrable_compact (by fun_prop)), integral_const]
      simp [Measure.real]
    simp_rw [hinner]
    rw [integral_sub (integrable_const _)
      (integrable_compact (μ := volume.prod volume) hh).integral_prod_left, hmean, integral_const]
    simp [Measure.real]
  rw [hrepr]
  calc |∫ s' : UnitAddCircle, ∫ t' : UnitAddCircle, (h (s, t) - h (s', t'))|
      ≤ ∫ s' : UnitAddCircle, |∫ t' : UnitAddCircle, (h (s, t) - h (s', t'))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ s' : UnitAddCircle, (A t + B s') := by
        refine integral_mono
          ((integrable_compact (μ := volume.prod volume)
            (continuous_const.sub hh)).integral_prod_left.abs)
          (integrable_compact (by fun_prop)) fun s' ↦ ?_
        calc |∫ t' : UnitAddCircle, (h (s, t) - h (s', t'))|
            ≤ ∫ t' : UnitAddCircle, |h (s, t) - h (s', t')| := abs_integral_le_integral_abs
          _ ≤ ∫ _t' : UnitAddCircle, (A t + B s') :=
              integral_mono (integrable_compact (by fun_prop)) (integrable_const _)
                (fun t' ↦ hosc s s' t t')
          _ = A t + B s' := by simp [Measure.real]
    _ = A t + ∫ s' : UnitAddCircle, B s' := by
        rw [integral_add (integrable_const _) (integrable_compact hB), integral_const]
        simp [Measure.real]

/-- `L¹ → L²` Sobolev–Poincaré inequality on `UnitAddTorus (Fin 2)`:
`∫ (g x - ∫ g)² ≤ (∫ (|torusPartDeriv g 0 x| + |torusPartDeriv g 1 x|))²`. -/
theorem integral_sub_integral_sq_le_sq_integral_sum_abs_torusPartDeriv_two
    {g : UnitAddTorus (Fin 2) → ℝ} (hg : ContDiff ℝ 1 (torusLift g)) :
    ∫ x : UnitAddTorus (Fin 2), (g x - ∫ y : UnitAddTorus (Fin 2), g y) ^ 2 ≤
      (∫ x : UnitAddTorus (Fin 2), (|torusPartDeriv g 0 x| + |torusPartDeriv g 1 x|)) ^ 2 := by
  let mk : UnitAddCircle × UnitAddCircle → UnitAddTorus (Fin 2) := fun p ↦ ![p.1, p.2]
  have hmk_cont : Continuous mk := continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  have hg_cont : Continuous g := continuous_of_contDiff_torusLift hg
  have hd0_cont : Continuous (torusPartDeriv g 0) := continuous_torusPartDeriv hg 0
  have hd1_cont : Continuous (torusPartDeriv g 1) := continuous_torusPartDeriv hg 1
  let μg : ℝ := ∫ y : UnitAddTorus (Fin 2), g y
  let h : UnitAddCircle × UnitAddCircle → ℝ := fun p ↦ g (mk p) - μg
  have hh_cont : Continuous h := by fun_prop
  have hh_mean : ∫ s : UnitAddCircle, ∫ t : UnitAddCircle, h (s, t) = 0 := by
    have h1 : ∫ p : UnitAddCircle × UnitAddCircle, h p ∂(volume.prod volume) = 0 := by
      have hc : Continuous fun p : UnitAddCircle × UnitAddCircle ↦ g (mk p) := by fun_prop
      rw [integral_sub (integrable_compact hc) (integrable_const _), ← integral_torusTwo_eq g,
        integral_const]; simp [μg, Measure.real]
    rw [← integral_prod _ (integrable_compact hh_cont), h1]
  let A : UnitAddCircle → ℝ := fun t ↦ ∫ s : UnitAddCircle, |torusPartDeriv g 0 (mk (s, t))|
  let B : UnitAddCircle → ℝ := fun s ↦ ∫ t : UnitAddCircle, |torusPartDeriv g 1 (mk (s, t))|
  let I₀ : ℝ := ∫ x : UnitAddTorus (Fin 2), |torusPartDeriv g 0 x|
  let I₁ : ℝ := ∫ x : UnitAddTorus (Fin 2), |torusPartDeriv g 1 x|
  have hA_int : ∫ t : UnitAddCircle, A t = I₀ := by
    rw [← integral_prod_symm _ (integrable_compact (by fun_prop : Continuous fun
      p : UnitAddCircle × UnitAddCircle ↦ |torusPartDeriv g 0 (mk p)|))]
    exact (integral_torusTwo_eq fun x ↦ |torusPartDeriv g 0 x|).symm
  have hB_int : ∫ s : UnitAddCircle, B s = I₁ := by
    rw [← integral_prod _ (integrable_compact (by fun_prop : Continuous fun
      p : UnitAddCircle × UnitAddCircle ↦ |torusPartDeriv g 1 (mk p)|))]
    exact (integral_torusTwo_eq fun x ↦ |torusPartDeriv g 1 x|).symm
  have hA_cont : Continuous A :=
    continuous_integral_circle (F := fun t s ↦ |torusPartDeriv g 0 (mk (s, t))|) (by fun_prop)
  have hB_cont : Continuous B :=
    continuous_integral_circle (F := fun s t ↦ |torusPartDeriv g 1 (mk (s, t))|) (by fun_prop)
  have hosc0 : ∀ s s' t : UnitAddCircle, |h (s, t) - h (s', t)| ≤ A t := fun s s' t ↦ by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    have hcd : ContDiff ℝ 1 fun u : ℝ ↦ g (mk ((u : UnitAddCircle), (r : UnitAddCircle))) := by
      rw [show (fun u : ℝ ↦ g (mk ((u : UnitAddCircle), (r : UnitAddCircle)))) =
          fun u ↦ torusLift g ![u, r] from funext fun u ↦ by
        rw [torusLift_apply]; congr 1; ext i; fin_cases i <;> rfl]
      exact hg.comp (contDiff_pi.2 fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
    have hderiv : ∀ u : UnitAddCircle,
        deriv (fun v : ℝ ↦ g (mk (u + (v : UnitAddCircle), (r : UnitAddCircle)))) 0 =
          torusPartDeriv g 0 (mk (u, (r : UnitAddCircle))) := fun u ↦ by
      rw [torusPartDeriv_apply]; congr 1; funext v; congr 1; ext i; fin_cases i <;> simp [mk]
    simpa only [h, sub_sub_sub_cancel_right, A, hderiv] using abs_sub_le_integral_abs_deriv_circle
      (f := fun u : UnitAddCircle ↦ g (mk (u, (r : UnitAddCircle)))) hcd s s'
  have hosc1 : ∀ s t t' : UnitAddCircle, |h (s, t) - h (s, t')| ≤ B s := fun s t t' ↦ by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective s
    have hcd : ContDiff ℝ 1 fun u : ℝ ↦ g (mk ((r : UnitAddCircle), (u : UnitAddCircle))) := by
      rw [show (fun u : ℝ ↦ g (mk ((r : UnitAddCircle), (u : UnitAddCircle)))) =
          fun u ↦ torusLift g ![r, u] from funext fun u ↦ by
        rw [torusLift_apply]; congr 1; ext i; fin_cases i <;> rfl]
      exact hg.comp (contDiff_pi.2 fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
    have hderiv : ∀ u : UnitAddCircle,
        deriv (fun v : ℝ ↦ g (mk ((r : UnitAddCircle), u + (v : UnitAddCircle)))) 0 =
          torusPartDeriv g 1 (mk ((r : UnitAddCircle), u)) := fun u ↦ by
      rw [torusPartDeriv_apply]; congr 1; funext v; congr 1; ext i; fin_cases i <;> simp [mk]
    simpa only [h, sub_sub_sub_cancel_right, B, hderiv] using abs_sub_le_integral_abs_deriv_circle
      (f := fun u : UnitAddCircle ↦ g (mk ((r : UnitAddCircle), u))) hcd t t'
  have htri : ∀ x y z : ℝ, |x - z| ≤ |x - y| + |y - z| := fun x y z ↦ by
    simpa only [sub_add_sub_cancel] using abs_add_le (x - y) (y - z)
  have hbd1 : ∀ s t : UnitAddCircle, |h (s, t)| ≤ A t + I₁ := fun s t ↦ hB_int ▸
    abs_le_osc_add_integral_of_mean_zero hh_cont hB_cont hh_mean (fun s s' t t' ↦
      (htri _ (h (s', t)) _).trans (add_le_add (hosc0 s s' t) (hosc1 s' t t'))) s t
  have hbd2 : ∀ s t : UnitAddCircle, |h (s, t)| ≤ B s + I₀ := fun s t ↦ by
    rw [← hA_int]
    have hswap : ∫ t' : UnitAddCircle, ∫ s' : UnitAddCircle, h (s', t') = 0 := by
      rw [← integral_prod_symm _ (integrable_compact hh_cont),
        integral_prod _ (integrable_compact hh_cont), hh_mean]
    exact abs_le_osc_add_integral_of_mean_zero (h := fun p ↦ h (p.2, p.1))
      (hh_cont.comp continuous_swap) hA_cont hswap (fun t t' s s' ↦
        (htri _ (h (s, t')) _).trans (add_le_add (hosc1 s t t') (hosc0 s s' t'))) t s
  rw [integral_add (integrable_compact (by fun_prop)) (integrable_compact (by fun_prop)),
    integral_torusTwo_eq]
  refine (integral_mono (integrable_compact (by fun_prop))
    (integrable_compact (f := fun p : UnitAddCircle × UnitAddCircle ↦ (B p.1 + I₀) * (A p.2 + I₁))
      (by fun_prop)) fun p ↦ ?_).trans_eq ?_
  · rw [← sq_abs, sq]
    exact mul_le_mul (hbd2 p.1 p.2) (hbd1 p.1 p.2) (abs_nonneg _)
      ((abs_nonneg _).trans (hbd2 p.1 p.2))
  · rw [integral_prod_mul (f := fun s ↦ B s + I₀) (g := fun t ↦ A t + I₁),
      integral_add (integrable_compact hB_cont) (integrable_const _),
      integral_add (integrable_compact hA_cont) (integrable_const _),
      hB_int, hA_int, integral_const, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]; ring

/-- Unified `L¹ → L²` Sobolev–Poincaré inequality on `UnitAddTorus (Fin k)` for `k = 1` or `k = 2`
in terms of the Euclidean gradient norm `√(∑ i, (torusPartDeriv g i x)²)`. -/
theorem integral_sub_integral_sq_le_two_mul_sq_integral_sqrt_sum_torusPartDeriv_sq
    {k : ℕ} (hk : k = 1 ∨ k = 2) {g : UnitAddTorus (Fin k) → ℝ}
    (hg : ContDiff ℝ 1 (torusLift g)) :
    ∫ x : UnitAddTorus (Fin k), (g x - ∫ y : UnitAddTorus (Fin k), g y) ^ 2 ≤
      2 * (∫ x : UnitAddTorus (Fin k), √(∑ i : Fin k, torusPartDeriv g i x ^ 2)) ^ 2 := by
  rcases hk with rfl | rfl
  · have h1 := integral_sub_integral_sq_le_sq_integral_abs_torusPartDeriv_one hg
    have heq : (fun x : UnitAddTorus (Fin 1) ↦ √(∑ i : Fin 1, torusPartDeriv g i x ^ 2)) =
        fun x ↦ |torusPartDeriv g 0 x| := funext fun x ↦ by simp [Real.sqrt_sq_eq_abs]
    rw [heq]; nlinarith [sq_nonneg (∫ x : UnitAddTorus (Fin 1), |torusPartDeriv g 0 x|)]
  · have h2 := integral_sub_integral_sq_le_sq_integral_sum_abs_torusPartDeriv_two hg
    have hpt : ∀ x : UnitAddTorus (Fin 2),
        |torusPartDeriv g 0 x| + |torusPartDeriv g 1 x| ≤
          √2 * √(∑ i : Fin 2, torusPartDeriv g i x ^ 2) := fun x ↦ by
      rw [Fin.sum_univ_two, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : (|torusPartDeriv g 0 x| + |torusPartDeriv g 1 x|) ^ 2 ≤
          2 * (|torusPartDeriv g 0 x| ^ 2 + |torusPartDeriv g 1 x| ^ 2) := by
        nlinarith [sq_nonneg (|torusPartDeriv g 0 x| - |torusPartDeriv g 1 x|)]
      simpa only [sq_abs] using hsq
    have hcont_rhs : Continuous fun x : UnitAddTorus (Fin 2) ↦
        √(∑ i : Fin 2, torusPartDeriv g i x ^ 2) :=
      Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ ↦
        (continuous_torusPartDeriv hg i).pow 2)
    have hint_le : ∫ x : UnitAddTorus (Fin 2), (|torusPartDeriv g 0 x| + |torusPartDeriv g 1 x|) ≤
        √2 * ∫ x : UnitAddTorus (Fin 2), √(∑ i : Fin 2, torusPartDeriv g i x ^ 2) := by
      rw [← integral_const_mul]
      exact integral_mono (integrable_compact ((continuous_torusPartDeriv hg 0).abs.add
        (continuous_torusPartDeriv hg 1).abs)) (integrable_compact (continuous_const.mul hcont_rhs))
        hpt
    have hnonneg : 0 ≤ ∫ x : UnitAddTorus (Fin 2),
        (|torusPartDeriv g 0 x| + |torusPartDeriv g 1 x|) :=
      integral_nonneg fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    refine h2.trans ((pow_le_pow_left₀ hnonneg hint_le 2).trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]

end TorusSobolevPoincare

/-! ### 2D periodic channel `W^{1,1}(ℝ × 𝕋) ↪ L²(ℝ × 𝕋)` Sobolev embedding -/

section PeriodicChannel

/-- Lift of a function on the periodic channel `ℝ × UnitAddCircle` to `ℝ × ℝ`. -/
def channelLift (h : ℝ × UnitAddCircle → ℝ) (p : ℝ × ℝ) : ℝ := h (p.1, (p.2 : UnitAddCircle))

theorem channelLift_def (h : ℝ × UnitAddCircle → ℝ) :
    channelLift h = fun p ↦ h (p.1, (p.2 : UnitAddCircle)) := by rfl

@[simp, grind =]
theorem channelLift_apply (h : ℝ × UnitAddCircle → ℝ) (p : ℝ × ℝ) :
    channelLift h p = h (p.1, (p.2 : UnitAddCircle)) := by rfl

/-- The lift `channelLift h` is `1`-periodic in its second coordinate. -/
theorem periodic_channelLift (h : ℝ × UnitAddCircle → ℝ) (x : ℝ) :
    Function.Periodic (fun y : ℝ ↦ channelLift h (x, y)) 1 := fun y ↦ by
  simp only [channelLift_apply]; congr 2; rw [QuotientAddGroup.mk_add, coe_one_circle, add_zero]

/-- Axial (`x`) partial derivative of a function on the periodic channel `ℝ × UnitAddCircle`. -/
def channelDerivX (h : ℝ × UnitAddCircle → ℝ) (p : ℝ × UnitAddCircle) : ℝ :=
  deriv (fun s : ℝ ↦ h (s, p.2)) p.1

theorem channelDerivX_def (h : ℝ × UnitAddCircle → ℝ) :
    channelDerivX h = fun p ↦ deriv (fun s : ℝ ↦ h (s, p.2)) p.1 := by rfl

@[simp, grind =]
theorem channelDerivX_apply (h : ℝ × UnitAddCircle → ℝ) (p : ℝ × UnitAddCircle) :
    channelDerivX h p = deriv (fun s : ℝ ↦ h (s, p.2)) p.1 := by rfl

/-- Periodic (`y`) partial derivative of a function on the periodic channel `ℝ × UnitAddCircle`. -/
def channelDerivY (h : ℝ × UnitAddCircle → ℝ) (p : ℝ × UnitAddCircle) : ℝ :=
  deriv (fun s : ℝ ↦ h (p.1, p.2 + (s : UnitAddCircle))) 0

theorem channelDerivY_def (h : ℝ × UnitAddCircle → ℝ) :
    channelDerivY h = fun p ↦ deriv (fun s : ℝ ↦ h (p.1, p.2 + (s : UnitAddCircle))) 0 := by rfl

@[simp, grind =]
theorem channelDerivY_apply (h : ℝ × UnitAddCircle → ℝ) (p : ℝ × UnitAddCircle) :
    channelDerivY h p = deriv (fun s : ℝ ↦ h (p.1, p.2 + (s : UnitAddCircle))) 0 := by rfl

private lemma isOpenQuotientMap_channelQuot :
    IsOpenQuotientMap fun p : ℝ × ℝ ↦ (p.1, (p.2 : UnitAddCircle)) :=
  IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk

/-- If `channelLift h` is continuous, then `h` is continuous on `ℝ × UnitAddCircle`. -/
theorem continuous_of_continuous_channelLift {h : ℝ × UnitAddCircle → ℝ}
    (hh : Continuous (channelLift h)) : Continuous h :=
  isOpenQuotientMap_channelQuot.isQuotientMap.continuous_iff.2 hh

/-- If `channelLift h` is `C¹`, then `h` is continuous on `ℝ × UnitAddCircle`. -/
theorem continuous_of_contDiff_channelLift {h : ℝ × UnitAddCircle → ℝ}
    (hh : ContDiff ℝ 1 (channelLift h)) : Continuous h :=
  continuous_of_continuous_channelLift hh.continuous

/-- At a differentiability point `(x, y)` of `channelLift h`, `channelDerivX h` equals
`fderiv ℝ (channelLift h) (x, y) (1, 0)`. -/
theorem channelDerivX_coe_eq_fderiv {h : ℝ × UnitAddCircle → ℝ} {p : ℝ × ℝ}
    (hh : DifferentiableAt ℝ (channelLift h) p) :
    channelDerivX h (p.1, (p.2 : UnitAddCircle)) = fderiv ℝ (channelLift h) p (1, 0) := by
  have hline : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hh.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv

/-- At a differentiability point `(x, y)` of `channelLift h`, `channelDerivY h` equals
`fderiv ℝ (channelLift h) (x, y) (0, 1)`. -/
theorem channelDerivY_coe_eq_fderiv {h : ℝ × UnitAddCircle → ℝ} {p : ℝ × ℝ}
    (hh : DifferentiableAt ℝ (channelLift h) p) :
    channelDerivY h (p.1, (p.2 : UnitAddCircle)) = fderiv ℝ (channelLift h) p (0, 1) := by
  rw [channelDerivY_apply, show (fun s : ℝ ↦ h (p.1, (p.2 : UnitAddCircle) + (s : UnitAddCircle))) =
      channelLift h ∘ fun s : ℝ ↦ (p.1, p.2 + s) from funext fun s ↦ by
    simp [channelLift_apply, QuotientAddGroup.mk_add]]
  have hline : HasDerivAt (fun s : ℝ ↦ (p.1, p.2 + s)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add p.2)
  have hf : HasFDerivAt (channelLift h) (fderiv ℝ (channelLift h) p) (p.1, p.2 + 0) := by
    simpa only [add_zero] using hh.hasFDerivAt
  exact (hf.comp_hasDerivAt (0 : ℝ) hline).deriv

/-- If `channelLift h` is `C¹`, then `channelDerivX h` is continuous on `ℝ × UnitAddCircle`. -/
theorem continuous_channelDerivX {h : ℝ × UnitAddCircle → ℝ}
    (hh : ContDiff ℝ 1 (channelLift h)) : Continuous (channelDerivX h) := by
  refine continuous_of_continuous_channelLift ?_
  rw [show channelLift (channelDerivX h) = fun p ↦ fderiv ℝ (channelLift h) p (1, 0) from
    funext fun p ↦ channelDerivX_coe_eq_fderiv (hh.differentiable one_ne_zero p)]
  exact (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- If `channelLift h` is `C¹`, then `channelDerivY h` is continuous on `ℝ × UnitAddCircle`. -/
theorem continuous_channelDerivY {h : ℝ × UnitAddCircle → ℝ}
    (hh : ContDiff ℝ 1 (channelLift h)) : Continuous (channelDerivY h) := by
  refine continuous_of_continuous_channelLift ?_
  rw [show channelLift (channelDerivY h) = fun p ↦ fderiv ℝ (channelLift h) p (0, 1) from
    funext fun p ↦ channelDerivY_coe_eq_fderiv (hh.differentiable one_ne_zero p)]
  exact (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasDerivAt_channelX {h : ℝ × UnitAddCircle → ℝ} (hh : ContDiff ℝ 1 (channelLift h))
    (x : ℝ) (y : UnitAddCircle) :
    HasDerivAt (fun s : ℝ ↦ h (s, y)) (channelDerivX h (x, y)) x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hline : HasDerivAt (fun s : ℝ ↦ (s, r)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x r)
  rw [channelDerivX_coe_eq_fderiv (hh.differentiable one_ne_zero (x, r))]
  exact (hh.differentiable one_ne_zero (x, r)).hasFDerivAt.comp_hasDerivAt x hline

private lemma hasDerivAt_channelY {h : ℝ × UnitAddCircle → ℝ} (hh : ContDiff ℝ 1 (channelLift h))
    (x : ℝ) (y : UnitAddCircle) :
    HasDerivAt (fun s : ℝ ↦ h (x, y + (s : UnitAddCircle))) (channelDerivY h (x, y)) 0 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [show (fun s : ℝ ↦ h (x, (r : UnitAddCircle) + (s : UnitAddCircle))) =
      channelLift h ∘ fun s : ℝ ↦ (x, r + s) from funext fun s ↦ by
    simp [channelLift_apply, QuotientAddGroup.mk_add],
    channelDerivY_coe_eq_fderiv (hh.differentiable one_ne_zero (x, r))]
  have hline : HasDerivAt (fun s : ℝ ↦ (x, r + s)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) x).prodMk ((hasDerivAt_id (0 : ℝ)).const_add r)
  have hf : HasFDerivAt (channelLift h) (fderiv ℝ (channelLift h) (x, r)) (x, r + 0) := by
    simpa only [add_zero] using (hh.differentiable one_ne_zero (x, r)).hasFDerivAt
  exact hf.comp_hasDerivAt (0 : ℝ) hline

/-- Elementary Cauchy–Schwarz inequality for `L²` functions on an arbitrary measure space. -/
private lemma integral_abs_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    ∫ x, |f x * g x| ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have hfg_int : Integrable (fun x ↦ |f x * g x|) μ := by
    refine ((hf2.add hg2).div_const 2).mono' (continuous_abs.comp_aestronglyMeasurable (hf.mul hg))
      (Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x), abs_mul (f x) (g x)]
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, g x ^ 2 ∂μ
  set C := ∫ x, |f x * g x| ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ abs_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have hnonneg : 0 ≤ ∫ x, (t * |f x| - |g x|) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * |f x| - |g x|) ^ 2) =
        fun x ↦ (t ^ 2 * f x ^ 2 - 2 * t * |f x * g x|) + g x ^ 2 := funext fun x ↦ by
      rw [abs_mul]; nlinarith [sq_abs (f x), sq_abs (g x)]
    have hsub_int : Integrable (fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * |f x * g x|) μ :=
      (hf2.const_mul (t ^ 2)).sub (hfg_int.const_mul (2 * t))
    rw [hexp, integral_add hsub_int hg2,
      integral_sub (hf2.const_mul (t ^ 2)) (hfg_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnonneg
    exact hnonneg
  have hsq : C ^ 2 ≤ A * B := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · rw [← hA0, zero_mul]
      by_contra hpos; push Not at hpos
      have hCpos : 0 < C := by nlinarith
      have h := hquad ((B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_sub] at h
      have hcancel : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp
      linarith
    · have h := hquad (C / A)
      rw [show (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A by field_simp; ring] at h
      rw [mul_comm]; exact (div_le_iff₀ hApos).1 (by linarith)
  exact Real.sqrt_mul hA B ▸ Real.le_sqrt_of_sq_le hsq

/-- **Loomis–Whitney `W^{1,1}(ℝ × 𝕋) ↪ L²(ℝ × 𝕋)` Sobolev embedding** on the periodic channel
`ℝ × UnitAddCircle`: if `channelLift h` is `C¹`, `h (x, y) → 0` as `x → +∞` for every `y`, and
`h`, `∂_x h`, `∂_y h` are integrable, then `h²` is integrable and
`∫ h² ≤ (∫ |∂_x h|) * (∫ |h| + ∫ |∂_y h|)`. -/
theorem integral_sq_le_mul_integral_channelDeriv {h : ℝ × UnitAddCircle → ℝ}
    (hh : ContDiff ℝ 1 (channelLift h))
    (hlim : ∀ y : UnitAddCircle, Tendsto (fun x : ℝ ↦ h (x, y)) atTop (𝓝 0))
    (h_int : Integrable h) (hx_int : Integrable (channelDerivX h))
    (hy_int : Integrable (channelDerivY h)) :
    Integrable (fun p : ℝ × UnitAddCircle ↦ h p ^ 2) ∧
      ∫ p : ℝ × UnitAddCircle, h p ^ 2 ≤
        (∫ p : ℝ × UnitAddCircle, |channelDerivX h p|) *
          ((∫ p : ℝ × UnitAddCircle, |h p|) +
            ∫ p : ℝ × UnitAddCircle, |channelDerivY h p|) := by
  let A : UnitAddCircle → ℝ := fun y ↦ ∫ x : ℝ, |channelDerivX h (x, y)|
  let B : ℝ → ℝ := fun x ↦
    (∫ y : UnitAddCircle, |h (x, y)|) + ∫ y : UnitAddCircle, |channelDerivY h (x, y)|
  have hh_cont : Continuous h := continuous_of_contDiff_channelLift hh
  have hx_cont : Continuous (channelDerivX h) := continuous_channelDerivX hh
  have h_abs : Integrable (fun p : ℝ × UnitAddCircle ↦ |h p|) := by
    simpa only [Real.norm_eq_abs] using h_int.norm
  have hx_abs : Integrable (fun p : ℝ × UnitAddCircle ↦ |channelDerivX h p|) := by
    simpa only [Real.norm_eq_abs] using hx_int.norm
  have hy_abs : Integrable (fun p : ℝ × UnitAddCircle ↦ |channelDerivY h p|) := by
    simpa only [Real.norm_eq_abs] using hy_int.norm
  have hbd_A : ∀ᵐ y : UnitAddCircle, ∀ x : ℝ, |h (x, y)| ≤ A y := by
    filter_upwards [hx_abs.prod_left_ae] with y hy_int_x x
    have hR : ∀ᶠ R : ℝ in atTop, |h (x, y) - h (R, y)| ≤ A y := by
      filter_upwards [eventually_ge_atTop x] with R hxR
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_channelX hh s y)
        ((hx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable x R)
      calc |h (x, y) - h (R, y)|
          = |∫ s in x..R, channelDerivX h (s, y)| := by rw [hftc, abs_sub_comm]
        _ ≤ ∫ s in x..R, |channelDerivX h (s, y)| :=
            intervalIntegral.abs_integral_le_integral_abs hxR
        _ = ∫ s in Ioc x R, |channelDerivX h (s, y)| := intervalIntegral.integral_of_le hxR
        _ ≤ A y := setIntegral_le_integral hy_int_x (Eventually.of_forall fun _ ↦ abs_nonneg _)
    exact le_of_tendsto (by simpa only [sub_zero] using (tendsto_const_nhds.sub (hlim y)).abs) hR
  have hbd_B : ∀ (x : ℝ) (y : UnitAddCircle), |h (x, y)| ≤ B x := fun x y ↦ by
    have hcd_y : ContDiff ℝ 1 fun s : ℝ ↦ h (x, (s : UnitAddCircle)) :=
      hh.comp (contDiff_const.prodMk (by fun_prop))
    have hpt : ∀ y' : UnitAddCircle,
        |h (x, y)| ≤ |h (x, y')| + ∫ t : UnitAddCircle, |channelDerivY h (x, t)| := fun y' ↦ by
      have hosc := abs_sub_le_integral_abs_deriv_circle
        (f := fun t : UnitAddCircle ↦ h (x, t)) hcd_y y y'
      calc |h (x, y)| = |(h (x, y) - h (x, y')) + h (x, y')| := by ring_nf
        _ ≤ |h (x, y) - h (x, y')| + |h (x, y')| := abs_add_le _ _
        _ ≤ (∫ t : UnitAddCircle, |channelDerivY h (x, t)|) + |h (x, y')| :=
            add_le_add hosc le_rfl
        _ = |h (x, y')| + ∫ t : UnitAddCircle, |channelDerivY h (x, t)| := add_comm _ _
    have hcont_slice : Continuous fun y' : UnitAddCircle ↦ |h (x, y')| := by fun_prop
    have hcont_sum : Continuous fun y' : UnitAddCircle ↦
        |h (x, y')| + ∫ t : UnitAddCircle, |channelDerivY h (x, t)| := by fun_prop
    have hle := integral_mono (μ := volume) (integrable_const |h (x, y)|)
      (integrable_compact hcont_sum) hpt
    rw [integral_const, integral_add (integrable_compact hcont_slice) (integrable_const _),
      integral_const] at hle
    simpa [B, Measure.real] using hle
  have hprod_int : Integrable (fun p : ℝ × UnitAddCircle ↦ B p.1 * A p.2) :=
    (h_abs.integral_prod_left.add hy_abs.integral_prod_left).mul_prod hx_abs.integral_prod_right
  have hdom : ∀ᵐ p : ℝ × UnitAddCircle, ‖h p ^ 2‖ ≤ B p.1 * A p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hbd_A] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h p)), ← sq_abs, sq]
    exact mul_le_mul (hbd_B p.1 p.2) (hp p.1) (abs_nonneg _)
      ((abs_nonneg _).trans (hbd_B p.1 p.2))
  have hh2_int : Integrable (fun p : ℝ × UnitAddCircle ↦ h p ^ 2) :=
    hprod_int.mono' (hh_cont.pow 2).aestronglyMeasurable hdom
  refine ⟨hh2_int, ?_⟩
  have hle : ∫ p : ℝ × UnitAddCircle, h p ^ 2 ≤ ∫ p : ℝ × UnitAddCircle, B p.1 * A p.2 :=
    integral_mono_ae hh2_int hprod_int (by
      filter_upwards [hdom] with p hp
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h p))] using hp)
  refine hle.trans_eq ?_
  change ∫ p : ℝ × UnitAddCircle, B p.1 * A p.2 ∂(volume.prod volume) = _
  rw [integral_prod_mul]
  have hA_eq : ∫ y : UnitAddCircle, A y = ∫ p : ℝ × UnitAddCircle, |channelDerivX h p| :=
    (integral_prod_symm _ hx_abs).symm
  have hB_eq : ∫ x : ℝ, B x =
      (∫ p : ℝ × UnitAddCircle, |h p|) + ∫ p : ℝ × UnitAddCircle, |channelDerivY h p| := by
    rw [integral_add h_abs.integral_prod_left hy_abs.integral_prod_left,
      ← integral_prod _ h_abs, ← integral_prod _ hy_abs]; rfl
  rw [hA_eq, hB_eq, mul_comm]

private lemma integrable_two_mul_of_sq {v w : ℝ × UnitAddCircle → ℝ}
    (hvw : Continuous fun p ↦ 2 * v p * w p)
    (hv2 : Integrable fun p ↦ v p ^ 2) (hw2 : Integrable fun p ↦ w p ^ 2) :
    Integrable fun p ↦ 2 * v p * w p := by
  refine (hv2.add hw2).mono' hvw.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  nlinarith [sq_nonneg (|v p| - |w p|), sq_abs (v p), sq_abs (w p)]

/-- **`H¹(ℝ × 𝕋) ↪ L⁴(ℝ × 𝕋)` Sobolev embedding** on the periodic channel `ℝ × UnitAddCircle`:
applying `integral_sq_le_mul_integral_channelDeriv` to `h = v²` yields
`‖v‖_{L⁴}² ≤ ‖v‖_{L²}² + 2 ‖v‖_{L²} (‖∂_x v‖_{L²} + ‖∂_y v‖_{L²})`. -/
theorem sqrt_integral_pow_four_le_channel {v : ℝ × UnitAddCircle → ℝ}
    (hv : ContDiff ℝ 1 (channelLift v))
    (hlim : ∀ y : UnitAddCircle, Tendsto (fun x : ℝ ↦ v (x, y)) atTop (𝓝 0))
    (hv2 : Integrable fun p : ℝ × UnitAddCircle ↦ v p ^ 2)
    (hvx2 : Integrable fun p : ℝ × UnitAddCircle ↦ channelDerivX v p ^ 2)
    (hvy2 : Integrable fun p : ℝ × UnitAddCircle ↦ channelDerivY v p ^ 2) :
    Integrable (fun p : ℝ × UnitAddCircle ↦ v p ^ 4) ∧
      √(∫ p : ℝ × UnitAddCircle, v p ^ 4) ≤
        (∫ p : ℝ × UnitAddCircle, v p ^ 2) +
          2 * √(∫ p : ℝ × UnitAddCircle, v p ^ 2) *
            (√(∫ p : ℝ × UnitAddCircle, channelDerivX v p ^ 2) +
              √(∫ p : ℝ × UnitAddCircle, channelDerivY v p ^ 2)) := by
  let h : ℝ × UnitAddCircle → ℝ := fun p ↦ v p ^ 2
  have hh_cd : ContDiff ℝ 1 (channelLift h) := hv.pow 2
  have hv_cont : Continuous v := continuous_of_contDiff_channelLift hv
  have hvx_cont : Continuous (channelDerivX v) := continuous_channelDerivX hv
  have hvy_cont : Continuous (channelDerivY v) := continuous_channelDerivY hv
  have hh_dx : channelDerivX h = fun p ↦ 2 * v p * channelDerivX v p := funext fun ⟨x, y⟩ ↦ by
    have h3 := ((hasDerivAt_channelX hv x y).pow 2).deriv
    rw [Pi.pow_def] at h3; simpa [h, channelDerivX_apply, mul_assoc] using h3
  have hh_dy : channelDerivY h = fun p ↦ 2 * v p * channelDerivY v p := funext fun ⟨x, y⟩ ↦ by
    have h3 := ((hasDerivAt_channelY hv x y).pow 2).deriv
    rw [Pi.pow_def] at h3
    have h0 : y + ((0 : ℝ) : UnitAddCircle) = y := by simp
    simpa [h, channelDerivY_apply, h0, mul_assoc] using h3
  have hhx_int : Integrable (channelDerivX h) := by
    rw [hh_dx]; exact integrable_two_mul_of_sq (by fun_prop) hv2 hvx2
  have hhy_int : Integrable (channelDerivY h) := by
    rw [hh_dy]; exact integrable_two_mul_of_sq (by fun_prop) hv2 hvy2
  obtain ⟨hh2_int, hh2_le⟩ := integral_sq_le_mul_integral_channelDeriv hh_cd
    (fun y ↦ by simpa using (hlim y).pow 2) hv2 hhx_int hhy_int
  have hpow4 : (fun p : ℝ × UnitAddCircle ↦ h p ^ 2) = fun p ↦ v p ^ 4 :=
    funext fun p ↦ by simp only [h]; ring
  rw [hpow4] at hh2_int hh2_le
  refine ⟨hh2_int, ?_⟩
  have hcs : ∀ {w : ℝ × UnitAddCircle → ℝ}, Continuous w → Integrable (fun p ↦ w p ^ 2) →
      ∫ p : ℝ × UnitAddCircle, |2 * v p * w p| ≤
        2 * √(∫ p : ℝ × UnitAddCircle, v p ^ 2) * √(∫ p : ℝ × UnitAddCircle, w p ^ 2) :=
    fun {w} hw hw2 ↦ by
      have heq : (fun p : ℝ × UnitAddCircle ↦ |2 * v p * w p|) = fun p ↦ 2 * |v p * w p| :=
        funext fun p ↦ by rw [mul_assoc, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      rw [heq, integral_const_mul, mul_assoc]; gcongr
      exact integral_abs_mul_le_sqrt_mul_sqrt hv_cont.aestronglyMeasurable
        hw.aestronglyMeasurable hv2 hw2
  have hcs_x : ∫ p : ℝ × UnitAddCircle, |channelDerivX h p| ≤
      2 * √(∫ p : ℝ × UnitAddCircle, v p ^ 2) *
        √(∫ p : ℝ × UnitAddCircle, channelDerivX v p ^ 2) := by
    rw [hh_dx]; exact hcs hvx_cont hvx2
  have hcs_y : ∫ p : ℝ × UnitAddCircle, |channelDerivY h p| ≤
      2 * √(∫ p : ℝ × UnitAddCircle, v p ^ 2) *
        √(∫ p : ℝ × UnitAddCircle, channelDerivY v p ^ 2) := by
    rw [hh_dy]; exact hcs hvy_cont hvy2
  have habs_h : ∫ p : ℝ × UnitAddCircle, |h p| = ∫ p : ℝ × UnitAddCircle, v p ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun p ↦ abs_of_nonneg (sq_nonneg (v p)))
  rw [habs_h] at hh2_le
  set V := ∫ p : ℝ × UnitAddCircle, v p ^ 2
  set X := √(∫ p : ℝ × UnitAddCircle, channelDerivX v p ^ 2)
  set Y := √(∫ p : ℝ × UnitAddCircle, channelDerivY v p ^ 2)
  have hV : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hprod_le : ∫ p : ℝ × UnitAddCircle, v p ^ 4 ≤ (2 * √V * X) * (V + 2 * √V * Y) :=
    hh2_le.trans (mul_le_mul hcs_x (add_le_add le_rfl hcs_y)
      (add_nonneg hV (integral_nonneg fun _ ↦ abs_nonneg _)) (by positivity))
  refine Real.sqrt_le_iff.2 ⟨by positivity, hprod_le.trans ?_⟩
  have ha : 0 ≤ 2 * √V * X := by positivity
  have hb : 0 ≤ V + 2 * √V * Y := by positivity
  nlinarith

/-! #### Transport to `ℝ × UnitAddTorus (Fin 1)` -/

/-- Canonical measure-preserving measurable equivalence between `ℝ × UnitAddTorus (Fin 1)` and
`ℝ × UnitAddCircle`. -/
def channelTorusOneEquiv : ℝ × UnitAddTorus (Fin 1) ≃ᵐ ℝ × UnitAddCircle :=
  (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle)

theorem channelTorusOneEquiv_def :
    channelTorusOneEquiv =
      (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle) := by
  rfl

@[simp, grind =]
theorem channelTorusOneEquiv_apply (p : ℝ × UnitAddTorus (Fin 1)) :
    channelTorusOneEquiv p = (p.1, p.2 0) := by rfl

@[simp, grind =]
theorem channelTorusOneEquiv_symm_apply (p : ℝ × UnitAddCircle) :
    channelTorusOneEquiv.symm p = (p.1, fun _ ↦ p.2) := by rfl

/-- `channelTorusOneEquiv` preserves `volume`. -/
theorem measurePreserving_channelTorusOneEquiv :
    MeasurePreserving channelTorusOneEquiv volume volume :=
  (MeasurePreserving.id volume).prod (volume_preserving_funUnique (Fin 1) UnitAddCircle)

private lemma channelDerivY_comp_channelTorusOneEquiv (h : ℝ × UnitAddTorus (Fin 1) → ℝ) :
    channelDerivY (h ∘ channelTorusOneEquiv.symm) =
      (fun p : ℝ × UnitAddTorus (Fin 1) ↦ torusPartDeriv (fun z ↦ h (p.1, z)) 0 p.2) ∘
        channelTorusOneEquiv.symm := funext fun p ↦ by
  simp only [channelDerivY_apply, Function.comp_apply, channelTorusOneEquiv_symm_apply,
    torusPartDeriv_apply]
  congr 1; funext s; congr 2; ext i; fin_cases i; simp [Pi.single_eq_same]

private lemma integrable_comp_channelTorusOneEquiv_symm_iff
    {f : ℝ × UnitAddTorus (Fin 1) → ℝ} :
    Integrable (f ∘ channelTorusOneEquiv.symm) ↔ Integrable f :=
  measurePreserving_channelTorusOneEquiv.symm.integrable_comp_emb
    channelTorusOneEquiv.symm.measurableEmbedding

private lemma integral_comp_channelTorusOneEquiv_symm (f : ℝ × UnitAddTorus (Fin 1) → ℝ) :
    ∫ p : ℝ × UnitAddCircle, f (channelTorusOneEquiv.symm p) =
      ∫ p : ℝ × UnitAddTorus (Fin 1), f p :=
  measurePreserving_channelTorusOneEquiv.symm.integral_comp' f

/-- Transport of `integral_sq_le_mul_integral_channelDeriv` to `ℝ × UnitAddTorus (Fin 1)`. -/
theorem integral_sq_le_mul_integral_channelTorusOne {h : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hh : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ h (p.1, fun _ ↦ (p.2 : UnitAddCircle)))
    (hlim : ∀ z : UnitAddTorus (Fin 1), Tendsto (fun x : ℝ ↦ h (x, z)) atTop (𝓝 0))
    (h_int : Integrable h)
    (hx_int : Integrable fun p : ℝ × UnitAddTorus (Fin 1) ↦ deriv (fun s : ℝ ↦ h (s, p.2)) p.1)
    (hy_int : Integrable fun p : ℝ × UnitAddTorus (Fin 1) ↦
      torusPartDeriv (fun z ↦ h (p.1, z)) 0 p.2) :
    Integrable (fun p : ℝ × UnitAddTorus (Fin 1) ↦ h p ^ 2) ∧
      ∫ p : ℝ × UnitAddTorus (Fin 1), h p ^ 2 ≤
        (∫ p : ℝ × UnitAddTorus (Fin 1), |deriv (fun s : ℝ ↦ h (s, p.2)) p.1|) *
          ((∫ p : ℝ × UnitAddTorus (Fin 1), |h p|) +
            ∫ p : ℝ × UnitAddTorus (Fin 1), |torusPartDeriv (fun z ↦ h (p.1, z)) 0 p.2|) := by
  let h' : ℝ × UnitAddCircle → ℝ := h ∘ channelTorusOneEquiv.symm
  have hdx_eq : channelDerivX h' =
      (fun p : ℝ × UnitAddTorus (Fin 1) ↦ deriv (fun s : ℝ ↦ h (s, p.2)) p.1) ∘
        channelTorusOneEquiv.symm := rfl
  have hdy_eq := channelDerivY_comp_channelTorusOneEquiv h
  obtain ⟨hint', hle'⟩ := integral_sq_le_mul_integral_channelDeriv (h := h') hh
    (fun y ↦ hlim (fun _ ↦ y)) (integrable_comp_channelTorusOneEquiv_symm_iff.2 h_int)
    (hdx_eq ▸ integrable_comp_channelTorusOneEquiv_symm_iff.2 hx_int)
    (hdy_eq ▸ integrable_comp_channelTorusOneEquiv_symm_iff.2 hy_int)
  refine ⟨integrable_comp_channelTorusOneEquiv_symm_iff.1 hint', ?_⟩
  simp_rw [← integral_comp_channelTorusOneEquiv_symm]
  simpa only [hdx_eq, hdy_eq, Function.comp_apply, h'] using hle'

/-- Transport of `sqrt_integral_pow_four_le_channel` to `ℝ × UnitAddTorus (Fin 1)`. -/
theorem sqrt_integral_pow_four_le_channelTorusOne {v : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hv : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ v (p.1, fun _ ↦ (p.2 : UnitAddCircle)))
    (hlim : ∀ z : UnitAddTorus (Fin 1), Tendsto (fun x : ℝ ↦ v (x, z)) atTop (𝓝 0))
    (hv2 : Integrable fun p : ℝ × UnitAddTorus (Fin 1) ↦ v p ^ 2)
    (hvx2 : Integrable fun p : ℝ × UnitAddTorus (Fin 1) ↦
      deriv (fun s : ℝ ↦ v (s, p.2)) p.1 ^ 2)
    (hvy2 : Integrable fun p : ℝ × UnitAddTorus (Fin 1) ↦
      torusPartDeriv (fun z ↦ v (p.1, z)) 0 p.2 ^ 2) :
    Integrable (fun p : ℝ × UnitAddTorus (Fin 1) ↦ v p ^ 4) ∧
      √(∫ p : ℝ × UnitAddTorus (Fin 1), v p ^ 4) ≤
        (∫ p : ℝ × UnitAddTorus (Fin 1), v p ^ 2) +
          2 * √(∫ p : ℝ × UnitAddTorus (Fin 1), v p ^ 2) *
            (√(∫ p : ℝ × UnitAddTorus (Fin 1), deriv (fun s : ℝ ↦ v (s, p.2)) p.1 ^ 2) +
              √(∫ p : ℝ × UnitAddTorus (Fin 1),
                torusPartDeriv (fun z ↦ v (p.1, z)) 0 p.2 ^ 2)) := by
  let v' : ℝ × UnitAddCircle → ℝ := v ∘ channelTorusOneEquiv.symm
  have hdx_eq : channelDerivX v' =
      (fun p : ℝ × UnitAddTorus (Fin 1) ↦ deriv (fun s : ℝ ↦ v (s, p.2)) p.1) ∘
        channelTorusOneEquiv.symm := rfl
  have hdy_eq := channelDerivY_comp_channelTorusOneEquiv v
  obtain ⟨hint', hle'⟩ := sqrt_integral_pow_four_le_channel (v := v') hv
    (fun y ↦ hlim (fun _ ↦ y)) (integrable_comp_channelTorusOneEquiv_symm_iff.2 hv2)
    (hdx_eq ▸ integrable_comp_channelTorusOneEquiv_symm_iff.2 hvx2)
    (hdy_eq ▸ integrable_comp_channelTorusOneEquiv_symm_iff.2 hvy2)
  refine ⟨integrable_comp_channelTorusOneEquiv_symm_iff.1 hint', ?_⟩
  simp_rw [← integral_comp_channelTorusOneEquiv_symm]
  simpa only [hdx_eq, hdy_eq, Function.comp_apply, v'] using hle'

end PeriodicChannel

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

/-- First cosine harmonic `x ↦ cos(2π x₀)` on `UnitAddTorus (Fin 1)`, attaining sharp equality in
the `L²` Poincaré–Wirtinger inequality. -/
def firstHarmonicOne (x : UnitAddTorus (Fin 1)) : ℝ := (AddCircle.toCircle (x 0) : ℂ).re

theorem firstHarmonicOne_def : firstHarmonicOne = fun x ↦ (AddCircle.toCircle (x 0) : ℂ).re := by
  rfl

@[simp, grind =]
theorem firstHarmonicOne_apply (x : UnitAddTorus (Fin 1)) :
    firstHarmonicOne x = (AddCircle.toCircle (x 0) : ℂ).re := by rfl

/-- The lift of `firstHarmonicOne` is `y ↦ cos(2π y₀)`. -/
theorem torusLift_firstHarmonicOne (y : Fin 1 → ℝ) :
    torusLift firstHarmonicOne y = Real.cos (2 * π * y 0) := by
  rw [torusLift_apply, firstHarmonicOne_apply]
  have h := AddCircle.fourier_coe_apply (T := (1 : ℝ)) (n := (1 : ℤ)) (x := y 0)
  rw [AddCircle.fourier_one] at h
  rw [show (AddCircle.toCircle (y 0 : UnitAddCircle) : ℂ) =
      Complex.exp ((2 * π * y 0 : ℝ) * Complex.I) by rw [h]; congr 1; push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- `torusLift firstHarmonicOne` is `C¹`. -/
theorem contDiff_torusLift_firstHarmonicOne : ContDiff ℝ 1 (torusLift firstHarmonicOne) := by
  rw [show torusLift firstHarmonicOne = fun y : Fin 1 → ℝ ↦ Real.cos (2 * π * y 0) from
    funext torusLift_firstHarmonicOne]
  exact Real.contDiff_cos.comp
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)))

private lemma integral_cos_mul_two_pi_eq_zero (n : ℕ) (hn : n ≠ 0) :
    ∫ s in (0 : ℝ)..1, Real.cos (2 * (n : ℝ) * π * s) = 0 := by
  have hc : (2 * (n : ℝ) * π) ≠ 0 := by positivity
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ Real.sin (2 * (n : ℝ) * π * r) / (2 * (n : ℝ) * π))
        (Real.cos (2 * (n : ℝ) * π * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * (n : ℝ) * π * r) (2 * (n : ℝ) * π) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * (n : ℝ) * π)
    simpa [mul_div_cancel_right₀ _ hc] using
      ((Real.hasDerivAt_sin (2 * (n : ℝ) * π * s)).comp s h1).div_const (2 * (n : ℝ) * π)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  have hsin : Real.sin (2 * (n : ℝ) * π) = 0 := by
    rw [show (2 * (n : ℝ) * π : ℝ) = ((2 * n : ℤ) : ℝ) * π by push_cast; ring]
    exact Real.sin_int_mul_pi (2 * n)
  simp [hsin]

/-- **Sharpness and non-vacuity of the torus `L²` Poincaré–Wirtinger inequality**:
`firstHarmonicOne` satisfies exact equality with constant `1 / (2π)²` and strictly positive
variance `1 / 2`. -/
theorem integral_sub_integral_sq_eq_firstHarmonicOne :
    ∫ x : UnitAddTorus (Fin 1),
        (firstHarmonicOne x - ∫ y : UnitAddTorus (Fin 1), firstHarmonicOne y) ^ 2 =
      1 / (2 * π) ^ 2 *
        ∫ x : UnitAddTorus (Fin 1), ∑ i : Fin 1, torusPartDeriv firstHarmonicOne i x ^ 2 ∧
    0 < ∫ x : UnitAddTorus (Fin 1),
        (firstHarmonicOne x - ∫ y : UnitAddTorus (Fin 1), firstHarmonicOne y) ^ 2 := by
  have hmean : ∫ y : UnitAddTorus (Fin 1), firstHarmonicOne y = 0 := by
    rw [integral_torusOne_eq, ← UnitAddCircle.intervalIntegral_preimage 0, zero_add,
      show (fun s : ℝ ↦ firstHarmonicOne (fun _ ↦ (s : UnitAddCircle))) =
        fun s ↦ Real.cos (2 * ((1 : ℕ) : ℝ) * π * s) from
        funext fun s ↦ by simpa using torusLift_firstHarmonicOne (fun _ ↦ s)]
    exact integral_cos_mul_two_pi_eq_zero 1 one_ne_zero
  have hcos4 : ∫ s in (0 : ℝ)..1, Real.cos (4 * π * s) = 0 := by
    rw [show (fun s : ℝ ↦ Real.cos (4 * π * s)) = fun s ↦ Real.cos (2 * ((2 : ℕ) : ℝ) * π * s) from
      funext fun s ↦ by congr 1; push_cast; ring]
    exact integral_cos_mul_two_pi_eq_zero 2 (by norm_num)
  have hlhs : ∫ x : UnitAddTorus (Fin 1), firstHarmonicOne x ^ 2 = 1 / 2 := by
    rw [integral_torusOne_eq, ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
    have heq : (fun s : ℝ ↦ firstHarmonicOne (fun _ ↦ (s : UnitAddCircle)) ^ 2) =
        fun s ↦ (1 / 2 : ℝ) + Real.cos (4 * π * s) / 2 := funext fun s ↦ by
      rw [show firstHarmonicOne (fun _ ↦ (s : UnitAddCircle)) = Real.cos (2 * π * s) from
        torusLift_firstHarmonicOne (fun _ ↦ s)]
      have hsq := Real.cos_sq (2 * π * s)
      rw [show 2 * (2 * π * s) = 4 * π * s by ring] at hsq; linarith
    rw [heq, intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.cos (4 * π * s) / 2).intervalIntegrable 0 1),
      intervalIntegral.integral_div 2 (fun s ↦ Real.cos (4 * π * s)), hcos4, zero_div, add_zero]
    simp
  have hderiv_val : ∀ s : ℝ, torusPartDeriv firstHarmonicOne 0 (fun _ ↦ (s : UnitAddCircle)) =
      -(2 * π) * Real.sin (2 * π * s) := fun s ↦ by
    rw [torusPartDeriv_coe, show (fun r : ℝ ↦ torusLift firstHarmonicOne
        (Function.update (fun _ ↦ s) 0 r)) = Real.cos ∘ fun r : ℝ ↦ 2 * π * r from funext fun r ↦ by
      rw [torusLift_firstHarmonicOne, Function.comp_apply, Function.update_self]]
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * π * r) (2 * π) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * π)
    exact (((Real.hasDerivAt_cos (2 * π * s)).comp s h1).congr_deriv (by ring)).deriv
  have hrhs : ∫ x : UnitAddTorus (Fin 1),
      ∑ i : Fin 1, torusPartDeriv firstHarmonicOne i x ^ 2 = (2 * π) ^ 2 / 2 := by
    simp_rw [Fin.sum_univ_one]
    rw [integral_torusOne_eq, ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
    have heq : (fun s : ℝ ↦ torusPartDeriv firstHarmonicOne 0 (fun _ ↦ (s : UnitAddCircle)) ^ 2) =
        fun s ↦ (2 * π) ^ 2 * ((1 / 2 : ℝ) - Real.cos (4 * π * s) / 2) := funext fun s ↦ by
      rw [hderiv_val s]
      have hsq := Real.sin_sq_add_cos_sq (2 * π * s)
      have hcos := Real.cos_sq (2 * π * s)
      rw [show 2 * (2 * π * s) = 4 * π * s by ring] at hcos; nlinarith
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.cos (4 * π * s) / 2).intervalIntegrable 0 1),
      intervalIntegral.integral_div 2 (fun s ↦ Real.cos (4 * π * s)), hcos4, zero_div, sub_zero,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]; ring
  rw [hmean]; simp only [sub_zero, hlhs, hrhs]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  exact ⟨by field_simp, by norm_num⟩

/-- Gaussian channel profile `(x, y) ↦ exp(-x²)` on `ℝ × UnitAddCircle`, serving as a nonzero
witness for the `W^{1,1} ↪ L²` and `H¹ ↪ L⁴` channel Sobolev embeddings. -/
def channelGaussian (p : ℝ × UnitAddCircle) : ℝ := Real.exp (-p.1 ^ 2)

theorem channelGaussian_def : channelGaussian = fun p ↦ Real.exp (-p.1 ^ 2) := by rfl

@[simp, grind =]
theorem channelGaussian_apply (p : ℝ × UnitAddCircle) :
    channelGaussian p = Real.exp (-p.1 ^ 2) := by rfl

/-- `channelLift channelGaussian` is `C¹`. -/
theorem contDiff_channelLift_channelGaussian : ContDiff ℝ 1 (channelLift channelGaussian) :=
  Real.contDiff_exp.comp ((contDiff_fst.pow 2).neg)

/-- `channelGaussian (x, y) → 0` as `x → +∞` for every `y`. -/
theorem tendsto_channelGaussian_atTop (y : UnitAddCircle) :
    Tendsto (fun x : ℝ ↦ channelGaussian (x, y)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))

/-- Explicit axial derivative of `channelGaussian`. -/
theorem channelDerivX_channelGaussian (p : ℝ × UnitAddCircle) :
    channelDerivX channelGaussian p = -2 * p.1 * Real.exp (-p.1 ^ 2) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-2 * p.1) p.1 :=
    ((hasDerivAt_pow 2 p.1).neg).congr_deriv (by ring)
  exact (((Real.hasDerivAt_exp (-p.1 ^ 2)).comp p.1 h1).congr_deriv (by ring)).deriv

/-- The periodic derivative of `channelGaussian` vanishes identically. -/
theorem channelDerivY_channelGaussian (p : ℝ × UnitAddCircle) :
    channelDerivY channelGaussian p = 0 := by
  simp [channelDerivY_apply, channelGaussian_apply]

/-- `channelGaussian` is integrable on `ℝ × UnitAddCircle`. -/
theorem integrable_channelGaussian : Integrable channelGaussian := by
  have hprod := (integrable_exp_neg_mul_sq zero_lt_one).mul_prod
    (integrable_const (1 : ℝ) : Integrable (fun _ : UnitAddCircle ↦ (1 : ℝ)) volume)
  convert hprod using 1; funext p; simp [channelGaussian_apply]

/-- `channelDerivX channelGaussian` is integrable on `ℝ × UnitAddCircle`. -/
theorem integrable_channelDerivX_channelGaussian : Integrable (channelDerivX channelGaussian) := by
  have h1 : Integrable fun x : ℝ ↦ -2 * x * Real.exp (-x ^ 2) := by
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2).mono'
      (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos (Real.exp_pos _), mul_assoc,
      show Real.exp (-x ^ 2) = Real.exp (-(1 / 2) * x ^ 2) * Real.exp (-(1 / 2) * x ^ 2) by
        rw [← Real.exp_add]; congr 1; ring,
      ← mul_assoc]
    have hexp_ge : |x| ≤ Real.exp ((1 / 2) * x ^ 2) := by
      have := Real.add_one_le_exp ((1 / 2) * x ^ 2)
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    have hprod_le : |x| * Real.exp (-(1 / 2) * x ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hexp_ge (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add]; simp)
    nlinarith [Real.exp_nonneg (-(1 / 2) * x ^ 2)]
  have hprod := h1.mul_prod
    (integrable_const (1 : ℝ) : Integrable (fun _ : UnitAddCircle ↦ (1 : ℝ)) volume)
  convert hprod using 1; funext p; rw [channelDerivX_channelGaussian]; ring

/-- `channelDerivY channelGaussian` is integrable on `ℝ × UnitAddCircle`. -/
theorem integrable_channelDerivY_channelGaussian : Integrable (channelDerivY channelGaussian) := by
  rw [show channelDerivY channelGaussian = fun _ ↦ (0 : ℝ) from
    funext channelDerivY_channelGaussian]
  exact integrable_zero (ℝ × UnitAddCircle) ℝ volume

/-- **Non-vacuity witness for the periodic-channel Sobolev embedding**: `channelGaussian` satisfies
all hypotheses of `integral_sq_le_mul_integral_channelDeriv` and has strictly positive `L²` norm
`∫ channelGaussian² = √(π / 2) > 0`. -/
theorem pos_integral_channelGaussian_sq :
    0 < ∫ p : ℝ × UnitAddCircle, channelGaussian p ^ 2 := by
  rw [show (fun p : ℝ × UnitAddCircle ↦ channelGaussian p ^ 2) =
      fun p ↦ Real.exp (-2 * p.1 ^ 2) * (1 : ℝ) from funext fun p ↦ by
    rw [channelGaussian_apply, mul_one, ← Real.exp_natCast_mul]; congr 1; push_cast; ring]
  change 0 < ∫ p : ℝ × UnitAddCircle, Real.exp (-2 * p.1 ^ 2) * (1 : ℝ) ∂(volume.prod volume)
  rw [integral_prod_mul (f := fun x : ℝ ↦ Real.exp (-2 * x ^ 2))
    (g := fun _ : UnitAddCircle ↦ (1 : ℝ)), integral_gaussian, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mul_one]
  exact Real.sqrt_pos.2 (by positivity)

end Witnesses

end TauCeti.UnitAddTorus
