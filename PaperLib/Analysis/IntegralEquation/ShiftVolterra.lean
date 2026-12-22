module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

import PaperLib.Analysis.ODE.HarmonicOscillator
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shift-Invariant Upper-Limit Volterra Backstepping Operators

Shift-invariant upper-limit Volterra backstepping operators with boundary coupling $\vartheta$ at
$s \in \mathbb{R}$, linear/harmonic resolvent pair (guarded by `0 ≤ Kbar` and `0 < Kbar` against
`Real.sqrt` and `1 / 0` totalization), linear equivalence on $C([0, s], \mathbb{R}) \times
\mathbb{R}$, spatial derivatives and algebraic inversions, uniform $H^1([0, s]) \times \mathbb{R}$
energy equivalence with weighted decay transfer, and non-vacuity witnesses.

## Main declarations
`shiftVolterraFwd`, `shiftVolterraInv`, `IsShiftVolterraInversePair`,
`shiftVolterraInv_shiftVolterraFwd`, `shiftVolterraFwd_shiftVolterraInv`,
`eqOn_shiftVolterraFwd_iff`, `linearVolterraKernel`, `harmonicVolterraKernel`,
`eq_harmonicVolterraKernel_iff_gain_ode`, `deriv_harmonicVolterraKernel_sub_eq_gain_mul`,
`harmonicVolterraKernel_eq_mul_sqrt_one_div_sin`, `isShiftVolterraInversePair_linear_harmonic`,
`not_forall_deriv_harmonicVolterraKernel_eq`, `extendIccZero`,
`IsShiftVolterraInversePair.linearEquiv`, `shiftVolterraLinearEquiv`, `shiftVolterraFwdLinearX`,
`shiftVolterraInvHarmonicX`, `shiftVolterraInvHarmonicX_shiftVolterraFwd_linear`,
`hasDerivAt_shiftVolterraFwd_linear`, `hasDerivAt_shiftVolterraFwdX_linear`,
`hasDerivAt_shiftVolterraInv_harmonic`, `hasDerivAt_shiftVolterraInvX_harmonic`,
`hasDerivAt_deriv_shiftVolterraInv_harmonic`, `coupledH1Energy`, `weightedCoupledH1Energy`,
`linearHarmonicFwdConst`, `linearHarmonicInvConst`, `coupledH1Energy_shiftVolterraFwd_linear_le`,
`coupledH1Energy_shiftVolterraInv_harmonic_le`, `coupledH1Energy_le_mul_shiftVolterraFwd_linear`,
`coupledH1Energy_decay_transfer_of_weighted`, `not_isShiftVolterraInversePair_linear_zero`.

## References

* Mauricio Linhares Galvao, Tiago Roux Oliveira, Miroslav Krstic, *Extremum Seeking for Stefan
  PDE with Moving Boundary*, arXiv:2311.06680 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set intervalIntegral

namespace PaperLib.MeasureTheory

/-! ### 1. Shift-Invariant Upper-Limit Volterra Backstepping Operators -/

section ShiftOps
variable (K k : ℝ → ℝ) (s c : ℝ) (u w : ℝ → ℝ) (ϑ x : ℝ)
/-- Forward shift-invariant upper-limit Volterra backstepping transformation anchored at `s`. -/
@[expose]
noncomputable def shiftVolterraFwd : ℝ := u x - (∫ σ in x..s, K (x - σ) * u σ) - K (x - s) * ϑ

theorem shiftVolterraFwd_def : shiftVolterraFwd K s u ϑ =
    fun y ↦ u y - (∫ σ in y..s, K (y - σ) * u σ) - K (y - s) * ϑ := rfl

@[simp, grind =] theorem shiftVolterraFwd_apply : shiftVolterraFwd K s u ϑ x =
    u x - (∫ σ in x..s, K (x - σ) * u σ) - K (x - s) * ϑ := rfl

theorem shiftVolterraFwd_self : shiftVolterraFwd K s u ϑ s = u s - K 0 * ϑ := by
  simp

theorem shiftVolterraFwd_zero_kernel : shiftVolterraFwd 0 s u ϑ x = u x := by simp

theorem shiftVolterraFwd_zero_state : shiftVolterraFwd K s 0 0 x = 0 := by simp

theorem shiftVolterraFwd_smul :
    shiftVolterraFwd K s (c • u) (c * ϑ) x = c * shiftVolterraFwd K s u ϑ x := by
  rw [shiftVolterraFwd_apply, shiftVolterraFwd_apply, Pi.smul_apply, smul_eq_mul,
    show (fun σ ↦ K (x - σ) * (c • u) σ) = fun σ ↦ c * (K (x - σ) * u σ) from
      funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring,
    intervalIntegral.integral_const_mul]; ring

theorem shiftVolterraFwd_neg :
    shiftVolterraFwd K s (-u) (-ϑ) x = -shiftVolterraFwd K s u ϑ x := by
  simpa [neg_one_smul] using shiftVolterraFwd_smul K s (-1) u ϑ x

/-- Inverse shift-invariant upper-limit Volterra backstepping transformation anchored at `s`. -/
@[expose]
noncomputable def shiftVolterraInv : ℝ := w x + (∫ σ in x..s, k (x - σ) * w σ) + k (x - s) * ϑ

theorem shiftVolterraInv_def : shiftVolterraInv k s w ϑ =
    fun y ↦ w y + (∫ σ in y..s, k (y - σ) * w σ) + k (y - s) * ϑ := rfl

@[simp, grind =] theorem shiftVolterraInv_apply : shiftVolterraInv k s w ϑ x =
    w x + (∫ σ in x..s, k (x - σ) * w σ) + k (x - s) * ϑ := rfl

/-- Sign-duality bridge: `shiftVolterraInv k` equals `shiftVolterraFwd (-k)`. -/
theorem shiftVolterraInv_eq_fwd_neg : shiftVolterraInv k s w ϑ x = shiftVolterraFwd (-k) s w ϑ x :=
  by rw [shiftVolterraInv_apply, shiftVolterraFwd_apply, Pi.neg_apply,
    show (fun σ ↦ (-k) (x - σ) * w σ) = fun σ ↦ -(k (x - σ) * w σ) from funext fun _ ↦ by simp,
    intervalIntegral.integral_neg]; ring

theorem shiftVolterraInv_self : shiftVolterraInv k s w ϑ s = w s + k 0 * ϑ := by
  simp

theorem shiftVolterraInv_zero_kernel : shiftVolterraInv 0 s w ϑ x = w x := by simp

theorem shiftVolterraInv_zero_state : shiftVolterraInv k s 0 0 x = 0 := by simp

theorem shiftVolterraInv_smul :
    shiftVolterraInv k s (c • w) (c * ϑ) x = c * shiftVolterraInv k s w ϑ x := by
  simpa only [shiftVolterraInv_eq_fwd_neg] using shiftVolterraFwd_smul (-k) s c w ϑ x

theorem shiftVolterraInv_neg :
    shiftVolterraInv k s (-w) (-ϑ) x = -shiftVolterraInv k s w ϑ x := by
  simpa only [shiftVolterraInv_eq_fwd_neg] using shiftVolterraFwd_neg (-k) s w ϑ x
end ShiftOps

section ShiftOpsLin
variable {K k : ℝ → ℝ} {s : ℝ} {u₁ u₂ w₁ w₂ : ℝ → ℝ} {ϑ₁ ϑ₂ ϑ x : ℝ}
theorem shiftVolterraFwd_add (h₁ : IntervalIntegrable (fun σ ↦ K (x - σ) * u₁ σ) volume x s)
    (h₂ : IntervalIntegrable (fun σ ↦ K (x - σ) * u₂ σ) volume x s) :
    shiftVolterraFwd K s (u₁ + u₂) (ϑ₁ + ϑ₂) x =
      shiftVolterraFwd K s u₁ ϑ₁ x + shiftVolterraFwd K s u₂ ϑ₂ x := by
  rw [shiftVolterraFwd_apply, shiftVolterraFwd_apply, shiftVolterraFwd_apply, Pi.add_apply,
    show (fun σ ↦ K (x - σ) * (u₁ + u₂) σ) = fun σ ↦ K (x - σ) * u₁ σ + K (x - σ) * u₂ σ from
      funext fun _ ↦ mul_add _ _ _, intervalIntegral.integral_add h₁ h₂]; ring

theorem shiftVolterraFwd_sub (h₁ : IntervalIntegrable (fun σ ↦ K (x - σ) * u₁ σ) volume x s)
    (h₂ : IntervalIntegrable (fun σ ↦ K (x - σ) * u₂ σ) volume x s) :
    shiftVolterraFwd K s (u₁ - u₂) (ϑ₁ - ϑ₂) x =
      shiftVolterraFwd K s u₁ ϑ₁ x - shiftVolterraFwd K s u₂ ϑ₂ x := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, shiftVolterraFwd_add h₁
    ((show (fun σ ↦ K (x - σ) * (-u₂) σ) = -fun σ ↦ K (x - σ) * u₂ σ from
      funext fun _ ↦ mul_neg _ _) ▸ h₂.neg), shiftVolterraFwd_neg]

theorem shiftVolterraFwd_congr_eqOn (h : EqOn u₁ u₂ (uIcc x s)) :
    shiftVolterraFwd K s u₁ ϑ x = shiftVolterraFwd K s u₂ ϑ x := by
  rw [shiftVolterraFwd_apply, shiftVolterraFwd_apply, h left_mem_uIcc,
    integral_congr fun _ hσ ↦ by rw [h hσ]]

private lemma intervalIntegrable_neg_kernel {w : ℝ → ℝ}
    (h : IntervalIntegrable (fun σ ↦ k (x - σ) * w σ) volume x s) :
    IntervalIntegrable (fun σ ↦ (-k) (x - σ) * w σ) volume x s :=
  (show (fun σ ↦ (-k) (x - σ) * w σ) = -fun σ ↦ k (x - σ) * w σ from
    funext fun _ ↦ neg_mul _ _) ▸ h.neg

theorem shiftVolterraInv_add (h₁ : IntervalIntegrable (fun σ ↦ k (x - σ) * w₁ σ) volume x s)
    (h₂ : IntervalIntegrable (fun σ ↦ k (x - σ) * w₂ σ) volume x s) :
    shiftVolterraInv k s (w₁ + w₂) (ϑ₁ + ϑ₂) x =
      shiftVolterraInv k s w₁ ϑ₁ x + shiftVolterraInv k s w₂ ϑ₂ x := by
  simpa only [shiftVolterraInv_eq_fwd_neg] using
    shiftVolterraFwd_add (intervalIntegrable_neg_kernel h₁) (intervalIntegrable_neg_kernel h₂)

theorem shiftVolterraInv_sub (h₁ : IntervalIntegrable (fun σ ↦ k (x - σ) * w₁ σ) volume x s)
    (h₂ : IntervalIntegrable (fun σ ↦ k (x - σ) * w₂ σ) volume x s) :
    shiftVolterraInv k s (w₁ - w₂) (ϑ₁ - ϑ₂) x =
      shiftVolterraInv k s w₁ ϑ₁ x - shiftVolterraInv k s w₂ ϑ₂ x := by
  simpa only [shiftVolterraInv_eq_fwd_neg] using
    shiftVolterraFwd_sub (intervalIntegrable_neg_kernel h₁) (intervalIntegrable_neg_kernel h₂)

theorem shiftVolterraInv_congr_eqOn (h : EqOn w₁ w₂ (uIcc x s)) :
    shiftVolterraInv k s w₁ ϑ x = shiftVolterraInv k s w₂ ϑ x := by
  simpa only [shiftVolterraInv_eq_fwd_neg] using shiftVolterraFwd_congr_eqOn (K := -k) h
end ShiftOpsLin
private lemma intervalIntegrable_shift_mul {K u : ℝ → ℝ} (hK : Continuous K) {x s : ℝ}
    (hu : ContinuousOn u (uIcc x s)) : IntervalIntegrable (fun σ ↦ K (x - σ) * u σ) volume x s :=
  ((hK.comp (continuous_const.sub continuous_id)).continuousOn.mul hu).intervalIntegrable

private lemma continuousOn_shift_integral {K u : ℝ → ℝ} {a b s : ℝ} (hK : Continuous K)
    (hs : s ∈ Icc a b) (hu : ContinuousOn u (Icc a b)) :
    ContinuousOn (fun x ↦ ∫ σ in x..s, K (x - σ) * u σ) (Icc a b) :=
  continuousOn_integral_of_continuousOn
    ((hK.comp (continuous_snd.sub continuous_fst)).continuousOn.mul
      (hu.comp continuousOn_fst fun _ hp ↦ hp.1))
    continuousOn_id continuousOn_const (mapsTo_id _) fun _ _ ↦ hs

theorem continuousOn_shiftVolterraFwd {K u : ℝ → ℝ} {a b s : ℝ} (hK : Continuous K)
    (hs : s ∈ Icc a b) (hu : ContinuousOn u (Icc a b)) (ϑ : ℝ) :
    ContinuousOn (shiftVolterraFwd K s u ϑ) (Icc a b) :=
  (hu.sub (continuousOn_shift_integral hK hs hu)).sub
    ((hK.comp (continuous_id.sub continuous_const)).mul continuous_const).continuousOn

theorem continuousOn_shiftVolterraInv {k w : ℝ → ℝ} {a b s : ℝ} (hk : Continuous k)
    (hs : s ∈ Icc a b) (hw : ContinuousOn w (Icc a b)) (ϑ : ℝ) :
    ContinuousOn (shiftVolterraInv k s w ϑ) (Icc a b) :=
  (continuousOn_shiftVolterraFwd hk.neg hs hw ϑ).congr fun _ _ ↦ shiftVolterraInv_eq_fwd_neg ..

private lemma intervalIntegral_triangular_swap_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc a b)) :
    (∫ σ in a..b, ∫ τ in σ..b, g σ τ) = ∫ τ in a..b, ∫ σ in a..τ, g σ τ := by
  classical
  let H : ℝ → ℝ → ℝ := fun σ τ ↦ if σ ≤ τ then g σ τ else 0
  have hH_int : IntegrableOn (Function.uncurry H) (uIoc a b ×ˢ uIoc a b) volume :=
    (show Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (Function.uncurry g) = Function.uncurry H from by
      ext ⟨σ, τ⟩; simp [H, Set.indicator_apply]) ▸
    ((hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono
      (uIoc_of_le hab ▸ Ioc_subset_Icc_self) (uIoc_of_le hab ▸ Ioc_subset_Icc_self))).indicator
        (isClosed_le continuous_fst continuous_snd).measurableSet
  have hL : (∫ σ in a..b, ∫ τ in a..b, H σ τ) = ∫ σ in a..b, ∫ τ in σ..b, g σ τ :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun σ hσ ↦ by
      rw [uIoc_of_le hab] at hσ; rw [integral_of_le hab, integral_of_le hσ.2,
        ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hσ.1.le),
        ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [ae_iff.2 (show volume {τ : ℝ | ¬ τ ≠ σ} = 0 by simp)] with τ hne hτ
      by_cases hle : σ ≤ τ
      · simp [H, hle, lt_of_le_of_ne hle hne.symm, hτ.2]
      · simp [H, hle, show ¬ σ < τ from fun h ↦ hle h.le])
  have hR : (∫ τ in a..b, ∫ σ in a..b, H σ τ) = ∫ τ in a..b, ∫ σ in a..τ, g σ τ :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ by
      rw [uIoc_of_le hab] at hτ; rw [integral_of_le hab, integral_of_le hτ.1.le,
        ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hτ.2),
        ← setIntegral_indicator measurableSet_Ioc]
      exact setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun σ hσ ↦ by
        by_cases hle : σ ≤ τ <;> simp [H, hle, hσ.1]))
  rw [← hL, ← hR, intervalIntegral_intervalIntegral_swap (F := H) hH_int]

private lemma intervalIntegral_triangular_swap_uIcc {x s : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (uIcc x s ×ˢ uIcc x s)) :
    (∫ σ in x..s, ∫ τ in σ..s, g σ τ) = ∫ τ in x..s, ∫ σ in x..τ, g σ τ := by
  rcases le_total x s with hxs | hsx
  · exact intervalIntegral_triangular_swap_le hxs (uIcc_of_le hxs ▸ hg)
  · rw [integral_symm s x, show (∫ σ in s..x, ∫ τ in σ..s, g σ τ) =
        -(∫ σ in s..x, ∫ τ in s..σ, g σ τ) from
          (intervalIntegral.integral_neg (f := fun σ ↦ ∫ τ in s..σ, g σ τ)).symm ▸
            integral_congr fun σ _ ↦ integral_symm s σ, neg_neg,
      (intervalIntegral_triangular_swap_le hsx ((uIcc_of_ge hsx ▸ hg).comp
        continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩)).symm,
      integral_symm x s, ← intervalIntegral.integral_neg]
    exact integral_congr fun τ _ ↦ by rw [integral_symm x τ, neg_neg]

private lemma integral_mul_shiftVolterraFwd {a b u : ℝ → ℝ} {s x ϑ : ℝ}
    (ha : Continuous a) (hb : Continuous b) (hu : ContinuousOn u (uIcc x s)) :
    (∫ σ in x..s, a (x - σ) * shiftVolterraFwd b s u ϑ σ) = (∫ σ in x..s, a (x - σ) * u σ) -
      (∫ τ in x..s, (∫ σ in x..τ, a (x - σ) * b (σ - τ)) * u τ) -
      (∫ σ in x..s, a (x - σ) * b (σ - s)) * ϑ := by
  have hg : ContinuousOn (Function.uncurry fun σ τ ↦ a (x - σ) * (b (σ - τ) * u τ))
      (uIcc x s ×ˢ uIcc x s) := (ha.comp (continuous_const.sub continuous_fst)).continuousOn.mul
    ((hb.comp (continuous_fst.sub continuous_snd)).continuousOn.mul
      (hu.comp continuousOn_snd fun _ hp ↦ hp.2))
  have hi_u := intervalIntegrable_shift_mul ha hu
  have hi_d := intervalIntegrable_shift_mul ha (continuousOn_shift_integral hb right_mem_uIcc hu)
  have hi_b : IntervalIntegrable (fun σ ↦ a (x - σ) * (b (σ - s) * ϑ)) volume x s :=
    intervalIntegrable_shift_mul ha
      ((hb.comp (continuous_id.sub continuous_const)).mul continuous_const).continuousOn
  rw [show (fun σ ↦ a (x - σ) * shiftVolterraFwd b s u ϑ σ) = fun σ ↦ a (x - σ) * u σ -
        a (x - σ) * (∫ τ in σ..s, b (σ - τ) * u τ) - a (x - σ) * (b (σ - s) * ϑ) from
          funext fun _ ↦ by simp [shiftVolterraFwd_apply]; ring,
    intervalIntegral.integral_sub (hi_u.sub hi_d) hi_b, intervalIntegral.integral_sub hi_u hi_d,
    show (∫ σ in x..s, a (x - σ) * ∫ τ in σ..s, b (σ - τ) * u τ) =
        ∫ τ in x..s, (∫ σ in x..τ, a (x - σ) * b (σ - τ)) * u τ from by
      rw [integral_congr (g := fun σ ↦ ∫ τ in σ..s, a (x - σ) * (b (σ - τ) * u τ)) fun σ _ ↦
          (intervalIntegral.integral_const_mul (a (x - σ)) _).symm,
        intervalIntegral_triangular_swap_uIcc hg]
      exact integral_congr fun τ _ ↦ by
        rw [← intervalIntegral.integral_mul_const]; exact integral_congr fun _ _ ↦ by ring,
    show (∫ σ in x..s, a (x - σ) * (b (σ - s) * ϑ)) = (∫ σ in x..s, a (x - σ) * b (σ - s)) * ϑ
      from (integral_congr (g := fun σ ↦ (a (x - σ) * b (σ - s)) * ϑ) fun _ _ ↦
        (mul_assoc _ _ _).symm).trans (intervalIntegral.integral_mul_const ϑ _)]

/-- Shift-invariant Volterra resolvent inverse pair `(K, k)`. -/
@[expose]
def IsShiftVolterraInversePair (K k : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, K z - k z = ∫ τ in (0 : ℝ)..z, K τ * k (z - τ)

theorem isShiftVolterraInversePair_def (K k : ℝ → ℝ) : IsShiftVolterraInversePair K k =
    (∀ z : ℝ, K z - k z = ∫ τ in (0 : ℝ)..z, K τ * k (z - τ)) := rfl

@[grind =] theorem isShiftVolterraInversePair_iff {K k : ℝ → ℝ} :
    IsShiftVolterraInversePair K k ↔ ∀ z : ℝ, K z - k z = ∫ τ in (0 : ℝ)..z, K τ * k (z - τ) :=
  Iff.rfl

theorem isShiftVolterraInversePair_zero : IsShiftVolterraInversePair 0 0 := fun _ ↦ by simp

/-- Commutativity of shift-invariant convolution `∫ τ in 0..z, K τ * k (z - τ)`. -/
theorem integral_shift_conv_comm (K k : ℝ → ℝ) (z : ℝ) :
    (∫ τ in (0 : ℝ)..z, K τ * k (z - τ)) = ∫ τ in (0 : ℝ)..z, k τ * K (z - τ) := by
  have h := integral_comp_sub_left (fun r ↦ K r * k (z - r)) z (a := 0) (b := z)
  simp only [sub_zero, sub_self, sub_sub_cancel] at h
  rw [← h]; exact integral_congr fun _ _ ↦ mul_comm _ _

/-- Sign-reversal symmetry of `IsShiftVolterraInversePair`: `(K, k) → (-k, -K)`. -/
theorem IsShiftVolterraInversePair.symm_neg {K k : ℝ → ℝ} (h : IsShiftVolterraInversePair K k) :
    IsShiftVolterraInversePair (-k) (-K) := fun z ↦ by
  have hz := h z; have hc := integral_shift_conv_comm K k z
  simp only [Pi.neg_apply, neg_mul, mul_neg, neg_neg, sub_neg_eq_add]; linarith

private lemma integral_kernel_conv_sub {K k : ℝ → ℝ} (h : IsShiftVolterraInversePair K k)
    (x t : ℝ) : (∫ σ in x..t, k (x - σ) * K (σ - t)) = k (x - t) - K (x - t) := by
  have hsub := integral_comp_sub_right (fun r ↦ k ((x - t) - r) * K r) t (a := x) (b := t)
  simp only [sub_self, sub_sub_sub_cancel_right] at hsub
  rw [hsub, integral_symm 0 (x - t),
    show (∫ r in (0 : ℝ)..(x - t), k (x - t - r) * K r) = K (x - t) - k (x - t) from by
      rw [h (x - t)]; exact integral_congr fun _ _ ↦ mul_comm _ _]; ring
section Inversion
variable {K k : ℝ → ℝ} (hpair : IsShiftVolterraInversePair K k) (hK : Continuous K)
  (hk : Continuous k)
include hpair hK hk
/-- Left-after-right inversion for a continuous inverse pair `(K, k)` and continuous `u`. -/
theorem shiftVolterraInv_shiftVolterraFwd {s : ℝ} {u : ℝ → ℝ} (ϑ : ℝ) {x : ℝ}
    (hu : ContinuousOn u (uIcc x s)) : shiftVolterraInv k s (shiftVolterraFwd K s u ϑ) ϑ x = u x :=
  by rw [shiftVolterraInv_apply, integral_mul_shiftVolterraFwd hk hK hu,
    integral_kernel_conv_sub hpair x s, shiftVolterraFwd_apply,
    show (∫ τ in x..s, (∫ σ in x..τ, k (x - σ) * K (σ - τ)) * u τ) =
      (∫ τ in x..s, k (x - τ) * u τ) - ∫ τ in x..s, K (x - τ) * u τ from by
        rw [← intervalIntegral.integral_sub (intervalIntegrable_shift_mul hk hu)
          (intervalIntegrable_shift_mul hK hu)]
        exact integral_congr fun τ _ ↦ by rw [integral_kernel_conv_sub hpair x τ]; ring]; ring

/-- Right-after-left inversion for a continuous inverse pair `(K, k)` and continuous `w`. -/
theorem shiftVolterraFwd_shiftVolterraInv {s : ℝ} {w : ℝ → ℝ} (ϑ : ℝ) {x : ℝ}
    (hw : ContinuousOn w (uIcc x s)) : shiftVolterraFwd K s (shiftVolterraInv k s w ϑ) ϑ x = w x :=
  by have h := shiftVolterraInv_shiftVolterraFwd hpair.symm_neg hk.neg hK.neg ϑ hw
     rwa [show shiftVolterraFwd (-k) s w ϑ = shiftVolterraInv k s w ϑ from
       funext fun y ↦ (shiftVolterraInv_eq_fwd_neg k s w ϑ y).symm,
       shiftVolterraInv_eq_fwd_neg, neg_neg] at h

/-- Mutual equivalence on `[a, b]` (`s ∈ [a, b]`) between forward and inverse Volterra relations. -/
theorem eqOn_shiftVolterraFwd_iff {a b s : ℝ} (hs : s ∈ Icc a b) {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (hw : ContinuousOn w (Icc a b)) (ϑ : ℝ) :
    EqOn w (shiftVolterraFwd K s u ϑ) (Icc a b) ↔ EqOn u (shiftVolterraInv k s w ϑ) (Icc a b) :=
  ⟨fun h x hx ↦ by
    rw [shiftVolterraInv_congr_eqOn (h.mono (uIcc_subset_Icc hx hs))]
    exact (shiftVolterraInv_shiftVolterraFwd hpair hK hk ϑ (hu.mono (uIcc_subset_Icc hx hs))).symm,
   fun h x hx ↦ by
    rw [shiftVolterraFwd_congr_eqOn (h.mono (uIcc_subset_Icc hx hs))]
    exact (shiftVolterraFwd_shiftVolterraInv hpair hK hk ϑ (hw.mono (uIcc_subset_Icc hx hs))).symm⟩
end Inversion

/-! ### 2. Linear and Harmonic Backstepping Kernels -/

section Kernels
variable (Kbar z : ℝ)
/-- Linear shift-invariant Volterra kernel `K(z) = Kbar * z`. -/
@[expose]
def linearVolterraKernel : ℝ := Kbar * z

theorem linearVolterraKernel_def : linearVolterraKernel Kbar = fun y ↦ Kbar * y := rfl

@[simp, grind =] theorem linearVolterraKernel_apply : linearVolterraKernel Kbar z = Kbar * z := rfl

theorem linearVolterraKernel_zero : linearVolterraKernel Kbar 0 = 0 := by simp

theorem linearVolterraKernel_zero_gain : linearVolterraKernel 0 z = 0 := by simp

theorem continuous_linearVolterraKernel : Continuous (linearVolterraKernel Kbar) :=
  continuous_const.mul continuous_id

theorem hasDerivAt_linearVolterraKernel : HasDerivAt (linearVolterraKernel Kbar) Kbar z := by
  simpa [linearVolterraKernel_def] using (hasDerivAt_id z).const_mul Kbar

@[simp, grind =] theorem deriv_linearVolterraKernel : deriv (linearVolterraKernel Kbar) z = Kbar :=
  (hasDerivAt_linearVolterraKernel Kbar z).deriv

/-- Harmonic inverse backstepping kernel `k(z) = √Kbar * sin(√Kbar * z)` (`0 ≤ Kbar`). -/
@[expose]
noncomputable def harmonicVolterraKernel : ℝ := Real.sqrt Kbar * Real.sin (Real.sqrt Kbar * z)

theorem harmonicVolterraKernel_def :
    harmonicVolterraKernel Kbar = fun y ↦ Real.sqrt Kbar * Real.sin (Real.sqrt Kbar * y) := rfl

@[simp, grind =] theorem harmonicVolterraKernel_apply :
    harmonicVolterraKernel Kbar z = Real.sqrt Kbar * Real.sin (Real.sqrt Kbar * z) := rfl

theorem harmonicVolterraKernel_zero : harmonicVolterraKernel 0 z = 0 := by simp

theorem harmonicVolterraKernel_eval_zero : harmonicVolterraKernel Kbar 0 = 0 := by
  simp

theorem continuous_harmonicVolterraKernel : Continuous (harmonicVolterraKernel Kbar) :=
  continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
end Kernels
private lemma continuous_cos_mul_sqrt (Kbar : ℝ) :
    Continuous (fun z : ℝ ↦ Real.cos (Real.sqrt Kbar * z)) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)
section HarmonicKernels
variable {Kbar : ℝ} (hK : 0 ≤ Kbar)
include hK
/-- First derivative of `PaperLib.MeasureTheory.harmonicVolterraKernel` for `0 ≤ Kbar`. -/
theorem hasDerivAt_harmonicVolterraKernel (z : ℝ) :
    HasDerivAt (harmonicVolterraKernel Kbar) (Kbar * Real.cos (Real.sqrt Kbar * z)) z :=
  (((hasDerivAt_id' z).const_mul (Real.sqrt Kbar)).sin.const_mul (Real.sqrt Kbar)).congr_deriv (by
    linear_combination Real.cos (Real.sqrt Kbar * z) * Real.mul_self_sqrt hK)

theorem deriv_harmonicVolterraKernel (z : ℝ) :
    deriv (harmonicVolterraKernel Kbar) z = Kbar * Real.cos (Real.sqrt Kbar * z) :=
  (hasDerivAt_harmonicVolterraKernel hK z).deriv

/-- Second derivative of `PaperLib.MeasureTheory.harmonicVolterraKernel` for `0 ≤ Kbar`. -/
theorem hasDerivAt_deriv_harmonicVolterraKernel (z : ℝ) :
    HasDerivAt (deriv (harmonicVolterraKernel Kbar)) (-Kbar * harmonicVolterraKernel Kbar z) z := by
  rw [show deriv (harmonicVolterraKernel Kbar) = fun r ↦ Kbar * Real.cos (Real.sqrt Kbar * r) from
    funext (deriv_harmonicVolterraKernel hK)]
  exact (((hasDerivAt_id' z).const_mul (Real.sqrt Kbar)).cos.const_mul Kbar).congr_deriv (by
    rw [harmonicVolterraKernel_apply]; ring)

/-- Two-sided IVP characterization of `PaperLib.MeasureTheory.harmonicVolterraKernel` for
`0 ≤ Kbar`. -/
theorem eq_harmonicVolterraKernel_iff_gain_ode {φ φ' : ℝ → ℝ} :
    ((∀ z, HasDerivAt φ (φ' z) z) ∧ (∀ z, HasDerivAt φ' (-Kbar * φ z) z) ∧
        φ 0 = 0 ∧ φ' 0 = Kbar) ↔
      φ = harmonicVolterraKernel Kbar ∧ φ' = fun z ↦ Kbar * Real.cos (Real.sqrt Kbar * z) := by
  refine ⟨fun ⟨hφ, hφ', h0, h'0⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸
    ⟨hasDerivAt_harmonicVolterraKernel hK, fun z ↦
      (funext fun r ↦ (deriv_harmonicVolterraKernel hK r).symm) ▸
        hasDerivAt_deriv_harmonicVolterraKernel hK z, harmonicVolterraKernel_eval_zero _, by simp⟩⟩
  have hs₁ : PaperLib.ODE.IsForcedHarmonicSol (Real.sqrt Kbar) 0 0 Kbar φ :=
    ⟨φ', hφ, fun z ↦ by simpa [Real.sq_sqrt hK] using hφ' z, h0, h'0⟩
  have hEq := hs₁.eq_of_isForcedHarmonicSol
    ⟨deriv (harmonicVolterraKernel Kbar),
      fun z ↦ deriv_harmonicVolterraKernel hK z ▸ hasDerivAt_harmonicVolterraKernel hK z,
      fun z ↦ by simpa [Real.sq_sqrt hK] using hasDerivAt_deriv_harmonicVolterraKernel hK z,
      harmonicVolterraKernel_eval_zero Kbar, by simp [deriv_harmonicVolterraKernel hK]⟩
  exact ⟨hEq, funext fun z ↦ (hEq ▸ hφ z).unique (hasDerivAt_harmonicVolterraKernel hK z)⟩

/-- Moving-boundary integral identity for `deriv (harmonicVolterraKernel Kbar)` (`0 ≤ Kbar`). -/
theorem deriv_harmonicVolterraKernel_sub_eq_gain_mul (x s : ℝ) :
    deriv (harmonicVolterraKernel Kbar) (x - s) =
      Kbar * (1 + ∫ σ in x..s, harmonicVolterraKernel Kbar (x - σ)) := by
  rw [deriv_harmonicVolterraKernel hK, integral_eq_sub_of_hasDerivAt
    (f := fun r ↦ Real.cos (Real.sqrt Kbar * (x - r)))
    (fun σ _ ↦ (((hasDerivAt_id' σ).const_sub x).const_mul (Real.sqrt Kbar)).cos.congr_deriv
      (by simp [harmonicVolterraKernel_apply]; ring))
    ((show Continuous (fun σ ↦ harmonicVolterraKernel Kbar (x - σ)) from
      (continuous_harmonicVolterraKernel Kbar).comp
        (continuous_const.sub continuous_id)).intervalIntegrable x s)]
  simp only [sub_self, mul_zero, Real.cos_zero]; ring

theorem mul_cos_sub_eq_gain_mul_integral_harmonic (x s : ℝ) :
    Kbar * Real.cos (Real.sqrt Kbar * (x - s)) =
      Kbar * (1 + ∫ σ in x..s, harmonicVolterraKernel Kbar (x - σ)) := by
  rw [← deriv_harmonicVolterraKernel hK, deriv_harmonicVolterraKernel_sub_eq_gain_mul hK]

/-- For `0 ≤ Kbar`, `(linearVolterraKernel Kbar, harmonicVolterraKernel Kbar)` is a resolvent pair.
-/
theorem isShiftVolterraInversePair_linear_harmonic :
    IsShiftVolterraInversePair (linearVolterraKernel Kbar) (harmonicVolterraKernel Kbar) := by
  intro z; let ω := Real.sqrt Kbar
  rw [integral_eq_sub_of_hasDerivAt (f := fun τ ↦ Kbar * τ * Real.cos (ω * (z - τ)) +
      ω * Real.sin (ω * (z - τ)))
    (fun τ _ ↦ by
      have hin := ((hasDerivAt_id' τ).const_sub z).const_mul ω
      exact ((((hasDerivAt_id' τ).const_mul Kbar).mul hin.cos).add
        (hin.sin.const_mul ω)).congr_deriv (by
          rw [linearVolterraKernel_apply, harmonicVolterraKernel_apply]
          linear_combination -Real.cos (ω * (z - τ)) * Real.mul_self_sqrt hK))
    ((show Continuous (fun τ ↦ linearVolterraKernel Kbar τ * harmonicVolterraKernel Kbar (z - τ))
      from (continuous_linearVolterraKernel Kbar).mul
        ((continuous_harmonicVolterraKernel Kbar).comp
          (continuous_const.sub continuous_id))).intervalIntegrable 0 z)]
  simp only [sub_self, mul_zero, Real.cos_zero, Real.sin_zero, sub_zero, linearVolterraKernel,
    harmonicVolterraKernel, ω]; ring
end HarmonicKernels
/-- Unsimplified gain-kernel representation for `0 < Kbar` (guarding against `1 / 0 = 0`). -/
theorem harmonicVolterraKernel_eq_mul_sqrt_one_div_sin {Kbar : ℝ} (hK : 0 < Kbar) (z : ℝ) :
    harmonicVolterraKernel Kbar z =
      Kbar * Real.sqrt (1 / Kbar) * Real.sin (Real.sqrt Kbar * z) := by
  rw [harmonicVolterraKernel_apply, one_div, Real.sqrt_inv, show Kbar * (Real.sqrt Kbar)⁻¹ =
    Real.sqrt Kbar from mul_right_cancel₀ (Real.sqrt_pos.mpr hK).ne' (by
      rw [mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hK).ne', mul_one,
        Real.mul_self_sqrt hK.le])]

/-- Sharpness: for `0 < Kbar`, `deriv (harmonicVolterraKernel Kbar)` is not identically `Kbar`. -/
theorem not_forall_deriv_harmonicVolterraKernel_eq {Kbar : ℝ} (hK : 0 < Kbar) :
    ¬ ∀ x : ℝ, deriv (harmonicVolterraKernel Kbar) x = Kbar := fun hall ↦ by
  have hx := hall (Real.pi / Real.sqrt Kbar)
  rw [deriv_harmonicVolterraKernel hK.le, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hK).ne',
    Real.cos_pi] at hx; linarith

/-! ### 3. Canonical Linear Equivalence on `C(Icc 0 s, ℝ) × ℝ` -/

section ExtendIcc
variable {s : ℝ} (hs : 0 ≤ s) (f : C(Icc (0 : ℝ) s, ℝ))
/-- Continuous clamping extension of `f ∈ C([0, s], ℝ)` (`0 ≤ s`) to `ℝ` via `Set.projIcc`. -/
@[expose]
noncomputable def extendIccZero (x : ℝ) : ℝ := f (Set.projIcc 0 s hs x)

theorem extendIccZero_def : extendIccZero hs f = fun x ↦ f (Set.projIcc 0 s hs x) := rfl

@[simp, grind =] theorem extendIccZero_apply (x : ℝ) :
    extendIccZero hs f x = f (Set.projIcc 0 s hs x) := rfl

theorem extendIccZero_of_mem {x : ℝ} (hx : x ∈ Icc 0 s) : extendIccZero hs f x = f ⟨x, hx⟩ := by
  rw [extendIccZero_apply, Set.projIcc_of_mem hs hx]

theorem continuous_extendIccZero : Continuous (extendIccZero hs f) :=
  f.continuous.comp continuous_projIcc
end ExtendIcc
/-- Canonical `ℝ`-linear equivalence on `C([0, s], ℝ) × ℝ` (`0 ≤ s`) for any continuous `(K, k)`. -/
@[expose]
noncomputable def IsShiftVolterraInversePair.linearEquiv {K k : ℝ → ℝ}
    (hpair : IsShiftVolterraInversePair K k) (hK : Continuous K) (hk : Continuous k)
    {s : ℝ} (hs : 0 ≤ s) : (C(Icc (0 : ℝ) s, ℝ) × ℝ) ≃ₗ[ℝ] (C(Icc (0 : ℝ) s, ℝ) × ℝ) where
  toFun p := (⟨fun x ↦ shiftVolterraFwd K s (extendIccZero hs p.1) p.2 x.val,
    (continuousOn_shiftVolterraFwd hK ⟨hs, le_rfl⟩
      (continuous_extendIccZero hs p.1).continuousOn p.2).domRestrict⟩, p.2)
  map_add' p q := Prod.ext (ContinuousMap.ext fun x ↦ shiftVolterraFwd_add
    ((hK.comp (continuous_const.sub continuous_id)).mul
      (continuous_extendIccZero hs p.1)).continuousOn.intervalIntegrable
    ((hK.comp (continuous_const.sub continuous_id)).mul
      (continuous_extendIccZero hs q.1)).continuousOn.intervalIntegrable) rfl
  map_smul' c p := Prod.ext (ContinuousMap.ext fun x ↦
    shiftVolterraFwd_smul K s c (extendIccZero hs p.1) p.2 x.val) (by simp)
  invFun q := (⟨fun x ↦ shiftVolterraInv k s (extendIccZero hs q.1) q.2 x.val,
    (continuousOn_shiftVolterraInv hk ⟨hs, le_rfl⟩
      (continuous_extendIccZero hs q.1).continuousOn q.2).domRestrict⟩, q.2)
  left_inv p := Prod.ext (ContinuousMap.ext fun x ↦ by
    let g : C(Icc (0 : ℝ) s, ℝ) := ⟨fun y ↦ shiftVolterraFwd K s (extendIccZero hs p.1) p.2 y.val,
      (continuousOn_shiftVolterraFwd hK ⟨hs, le_rfl⟩
        (continuous_extendIccZero hs p.1).continuousOn p.2).domRestrict⟩
    change shiftVolterraInv k s (extendIccZero hs g) p.2 x.val = p.1 x
    rw [shiftVolterraInv_congr_eqOn (w₂ := shiftVolterraFwd K s (extendIccZero hs p.1) p.2)
        (fun y hy ↦ extendIccZero_of_mem hs g (uIcc_subset_Icc x.property ⟨hs, le_rfl⟩ hy)),
      shiftVolterraInv_shiftVolterraFwd hpair hK hk p.2
        (continuous_extendIccZero hs p.1).continuousOn, extendIccZero_of_mem hs p.1 x.property]) rfl
  right_inv q := Prod.ext (ContinuousMap.ext fun x ↦ by
    let g : C(Icc (0 : ℝ) s, ℝ) := ⟨fun y ↦ shiftVolterraInv k s (extendIccZero hs q.1) q.2 y.val,
      (continuousOn_shiftVolterraInv hk ⟨hs, le_rfl⟩
        (continuous_extendIccZero hs q.1).continuousOn q.2).domRestrict⟩
    change shiftVolterraFwd K s (extendIccZero hs g) q.2 x.val = q.1 x
    rw [shiftVolterraFwd_congr_eqOn (u₂ := shiftVolterraInv k s (extendIccZero hs q.1) q.2)
        (fun y hy ↦ extendIccZero_of_mem hs g (uIcc_subset_Icc x.property ⟨hs, le_rfl⟩ hy)),
      shiftVolterraFwd_shiftVolterraInv hpair hK hk q.2
        (continuous_extendIccZero hs q.1).continuousOn, extendIccZero_of_mem hs q.1 x.property]) rfl
section LinearEquivSimp
variable {K k : ℝ → ℝ} (hp : IsShiftVolterraInversePair K k) (hK : Continuous K)
  (hk : Continuous k) {s : ℝ} (hs : 0 ≤ s) (p q : C(Icc (0 : ℝ) s, ℝ) × ℝ) (x : Icc (0 : ℝ) s)
@[simp, grind =] theorem IsShiftVolterraInversePair.linearEquiv_fst_apply :
    (hp.linearEquiv hK hk hs p).1 x = shiftVolterraFwd K s (extendIccZero hs p.1) p.2 x.val := rfl

@[simp, grind =] theorem IsShiftVolterraInversePair.linearEquiv_snd_apply :
    (hp.linearEquiv hK hk hs p).2 = p.2 := rfl

@[simp, grind =] theorem IsShiftVolterraInversePair.linearEquiv_symm_fst_apply :
    ((hp.linearEquiv hK hk hs).symm q).1 x =
      shiftVolterraInv k s (extendIccZero hs q.1) q.2 x.val :=
  rfl

@[simp, grind =] theorem IsShiftVolterraInversePair.linearEquiv_symm_snd_apply :
    ((hp.linearEquiv hK hk hs).symm q).2 = q.2 := rfl
end LinearEquivSimp
/-- Canonical `ℝ`-linear equivalence on `C([0, s], ℝ) × ℝ` (`0 ≤ Kbar`, `0 ≤ s`). -/
@[expose]
noncomputable def shiftVolterraLinearEquiv {Kbar s : ℝ} (hK : 0 ≤ Kbar) (hs : 0 ≤ s) :
    (C(Icc (0 : ℝ) s, ℝ) × ℝ) ≃ₗ[ℝ] (C(Icc (0 : ℝ) s, ℝ) × ℝ) :=
  (isShiftVolterraInversePair_linear_harmonic hK).linearEquiv
    (continuous_linearVolterraKernel Kbar) (continuous_harmonicVolterraKernel Kbar) hs
section ShiftLinearEquivSimp
variable {Kbar s : ℝ} (hK : 0 ≤ Kbar) (hs : 0 ≤ s) (p q : C(Icc (0 : ℝ) s, ℝ) × ℝ)
  (x : Icc (0 : ℝ) s)
theorem shiftVolterraLinearEquiv_def : shiftVolterraLinearEquiv hK hs =
    (isShiftVolterraInversePair_linear_harmonic hK).linearEquiv
      (continuous_linearVolterraKernel Kbar) (continuous_harmonicVolterraKernel Kbar) hs := rfl

@[simp, grind =] theorem shiftVolterraLinearEquiv_apply_fst : (shiftVolterraLinearEquiv hK hs p).1 x
    = shiftVolterraFwd (linearVolterraKernel Kbar) s (extendIccZero hs p.1) p.2 x.val := rfl

@[simp, grind =] theorem shiftVolterraLinearEquiv_apply_snd :
    (shiftVolterraLinearEquiv hK hs p).2 = p.2 := rfl

@[simp, grind =] theorem shiftVolterraLinearEquiv_symm_apply_fst :
    ((shiftVolterraLinearEquiv hK hs).symm q).1 x =
      shiftVolterraInv (harmonicVolterraKernel Kbar) s (extendIccZero hs q.1) q.2 x.val := rfl

@[simp, grind =] theorem shiftVolterraLinearEquiv_symm_apply_snd :
    ((shiftVolterraLinearEquiv hK hs).symm q).2 = q.2 := rfl
end ShiftLinearEquivSimp

/-! ### 4. Spatial Derivatives of Forward Linear and Inverse Harmonic Transforms -/

section ShiftDerivs
variable (Kbar s : ℝ) (u ux w wx : ℝ → ℝ) (ϑ x : ℝ)
/-- Spatial first-derivative profile of the forward linear Volterra transform. -/
@[expose]
noncomputable def shiftVolterraFwdLinearX : ℝ := ux x - Kbar * (∫ σ in x..s, u σ) - Kbar * ϑ

theorem shiftVolterraFwdLinearX_def : shiftVolterraFwdLinearX Kbar s u ux ϑ =
    fun y ↦ ux y - Kbar * (∫ σ in y..s, u σ) - Kbar * ϑ := rfl

@[simp, grind =] theorem shiftVolterraFwdLinearX_apply :
    shiftVolterraFwdLinearX Kbar s u ux ϑ x = ux x - Kbar * (∫ σ in x..s, u σ) - Kbar * ϑ := rfl

theorem shiftVolterraFwdLinearX_self :
    shiftVolterraFwdLinearX Kbar s u ux ϑ s = ux s - Kbar * ϑ := by simp

/-- Spatial first-derivative profile of the inverse harmonic Volterra transform. -/
@[expose]
noncomputable def shiftVolterraInvHarmonicX : ℝ :=
  wx x + Kbar * (∫ σ in x..s, Real.cos (Real.sqrt Kbar * (x - σ)) * w σ) +
    Kbar * Real.cos (Real.sqrt Kbar * (x - s)) * ϑ

theorem shiftVolterraInvHarmonicX_def : shiftVolterraInvHarmonicX Kbar s w wx ϑ = fun y ↦
    wx y + Kbar * (∫ σ in y..s, Real.cos (Real.sqrt Kbar * (y - σ)) * w σ) +
      Kbar * Real.cos (Real.sqrt Kbar * (y - s)) * ϑ := rfl

@[simp, grind =] theorem shiftVolterraInvHarmonicX_apply :
    shiftVolterraInvHarmonicX Kbar s w wx ϑ x =
      wx x + Kbar * (∫ σ in x..s, Real.cos (Real.sqrt Kbar * (x - σ)) * w σ) +
        Kbar * Real.cos (Real.sqrt Kbar * (x - s)) * ϑ := rfl

theorem shiftVolterraInvHarmonicX_self :
    shiftVolterraInvHarmonicX Kbar s w wx ϑ s = wx s + Kbar * ϑ := by simp
end ShiftDerivs
theorem continuousOn_shiftVolterraFwdLinearX (Kbar : ℝ) {s : ℝ} (hs : 0 ≤ s) {u ux : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 s)) (hux : ContinuousOn ux (Icc 0 s)) (ϑ : ℝ) :
    ContinuousOn (shiftVolterraFwdLinearX Kbar s u ux ϑ) (Icc 0 s) :=
  (hux.sub (continuousOn_const.mul ((continuousOn_shift_integral (K := fun _ ↦ (1 : ℝ))
    continuous_const ⟨hs, le_rfl⟩ hu).congr fun _ _ ↦ by simp))).sub continuousOn_const

theorem continuousOn_shiftVolterraInvHarmonicX (Kbar : ℝ) {s : ℝ} (hs : 0 ≤ s) {w wx : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 s)) (hwx : ContinuousOn wx (Icc 0 s)) (ϑ : ℝ) :
    ContinuousOn (shiftVolterraInvHarmonicX Kbar s w wx ϑ) (Icc 0 s) :=
  (hwx.add (continuousOn_const.mul (continuousOn_shift_integral (continuous_cos_mul_sqrt Kbar)
    ⟨hs, le_rfl⟩ hw))).add ((continuous_const.mul ((continuous_cos_mul_sqrt Kbar).comp
      (continuous_id.sub continuous_const))).mul continuous_const).continuousOn

private lemma integral_cos_mul_sub_eq {Kbar : ℝ} (hK : 0 ≤ Kbar) (x t : ℝ) :
    Kbar * (∫ σ in x..t, Real.cos (Real.sqrt Kbar * (x - σ)) * (σ - t)) =
      Real.cos (Real.sqrt Kbar * (x - t)) - 1 := by
  let ω := Real.sqrt Kbar
  rw [← intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt
    (f := fun σ ↦ -(σ - t) * ω * Real.sin (ω * (x - σ)) + Real.cos (ω * (x - σ)))
    (fun σ _ ↦ by
      have hin := ((hasDerivAt_id' σ).const_sub x).const_mul ω
      exact (((((hasDerivAt_id' σ).sub_const t).const_mul (-1) |>.mul_const ω).mul hin.sin).add
        hin.cos).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only [Pi.add_apply, Pi.mul_apply]; ring_nf) |>.congr_deriv
          (by linear_combination (σ - t) * Real.cos (ω * (x - σ)) * Real.mul_self_sqrt hK))
    ((show Continuous (fun σ ↦ Kbar * (Real.cos (ω * (x - σ)) * (σ - t))) from
      continuous_const.mul (((continuous_cos_mul_sqrt Kbar).comp (continuous_const.sub
        continuous_id)).mul (continuous_id.sub continuous_const))).intervalIntegrable x t)]
  simp [ω]

/-- Exact algebraic inversion of derivative profiles (forward-then-inverse) for `0 ≤ Kbar`. -/
theorem shiftVolterraInvHarmonicX_shiftVolterraFwd_linear {Kbar : ℝ} (hK : 0 ≤ Kbar) {s : ℝ}
    {u ux : ℝ → ℝ} (ϑ : ℝ) {x : ℝ} (hu : ContinuousOn u (uIcc x s)) :
    shiftVolterraInvHarmonicX Kbar s (shiftVolterraFwd (linearVolterraKernel Kbar) s u ϑ)
      (shiftVolterraFwdLinearX Kbar s u ux ϑ) ϑ x = ux x := by
  let c : ℝ → ℝ := fun z ↦ Real.cos (Real.sqrt Kbar * z)
  have hconv : ∀ t : ℝ, (∫ σ in x..t, c (x - σ) * linearVolterraKernel Kbar (σ - t)) =
      c (x - t) - 1 := fun t ↦ by
    rw [show (fun σ ↦ c (x - σ) * linearVolterraKernel Kbar (σ - t)) =
      fun σ ↦ Kbar * (c (x - σ) * (σ - t)) from funext fun _ ↦ by simp [linearVolterraKernel]; ring,
      intervalIntegral.integral_const_mul]; exact integral_cos_mul_sub_eq hK x t
  rw [shiftVolterraInvHarmonicX_apply, shiftVolterraFwdLinearX_apply]
  change ux x - Kbar * (∫ σ in x..s, u σ) - Kbar * ϑ + Kbar * (∫ σ in x..s,
    c (x - σ) * shiftVolterraFwd (linearVolterraKernel Kbar) s u ϑ σ) + Kbar * c (x - s) * ϑ = ux x
  rw [integral_mul_shiftVolterraFwd (continuous_cos_mul_sqrt Kbar)
      (continuous_linearVolterraKernel Kbar) hu, hconv s,
    show (∫ τ in x..s, (∫ σ in x..τ, c (x - σ) * linearVolterraKernel Kbar (σ - τ)) * u τ) =
      (∫ τ in x..s, c (x - τ) * u τ) - ∫ τ in x..s, u τ from by
        rw [← intervalIntegral.integral_sub
          (intervalIntegrable_shift_mul (continuous_cos_mul_sqrt Kbar) hu) hu.intervalIntegrable]
        exact integral_congr fun τ _ ↦ by rw [hconv τ]; ring]; ring

/-- Exact algebraic inversion of derivative profiles (inverse-then-forward) for `0 ≤ Kbar`. -/
theorem shiftVolterraFwdLinearX_shiftVolterraInv_harmonic {Kbar : ℝ} (hK : 0 ≤ Kbar) {s : ℝ}
    {w wx : ℝ → ℝ} (ϑ : ℝ) {x : ℝ} (hw : ContinuousOn w (uIcc x s)) :
    shiftVolterraFwdLinearX Kbar s (shiftVolterraInv (harmonicVolterraKernel Kbar) s w ϑ)
      (shiftVolterraInvHarmonicX Kbar s w wx ϑ) ϑ x = wx x := by
  let kh := harmonicVolterraKernel Kbar
  have hconv : ∀ t : ℝ, Kbar * (∫ σ in x..t, kh (σ - t)) =
      Kbar * Real.cos (Real.sqrt Kbar * (x - t)) - Kbar := fun t ↦ by
    have h := integral_comp_sub_left (fun r ↦ kh (r - t)) (x + t) (a := x) (b := t)
    rw [add_sub_cancel_left, add_sub_cancel_right] at h
    rw [show (∫ σ in x..t, kh (σ - t)) = ∫ r in x..t, kh (x - r) from
      h.symm.trans (integral_congr fun _ _ ↦ by congr 1; ring)]
    linarith [mul_cos_sub_eq_gain_mul_integral_harmonic hK x t]
  rw [shiftVolterraFwdLinearX_apply, shiftVolterraInvHarmonicX_apply,
    show (∫ σ in x..s, shiftVolterraInv kh s w ϑ σ) =
      ∫ σ in x..s, (1 : ℝ) * shiftVolterraFwd (-kh) s w ϑ σ from
        integral_congr fun _ _ ↦ by rw [one_mul, shiftVolterraInv_eq_fwd_neg],
    integral_mul_shiftVolterraFwd (a := fun _ ↦ (1 : ℝ)) continuous_const
      (continuous_harmonicVolterraKernel Kbar).neg hw]
  simp only [one_mul, Pi.neg_apply, intervalIntegral.integral_neg, neg_mul, sub_neg_eq_add]
  rw [mul_add, mul_add, ← mul_assoc, hconv s,
    show Kbar * (∫ τ in x..s, (∫ σ in x..τ, kh (σ - τ)) * w τ) =
      Kbar * (∫ τ in x..s, Real.cos (Real.sqrt Kbar * (x - τ)) * w τ) - Kbar * ∫ τ in x..s, w τ
      from by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
            ((intervalIntegrable_shift_mul (continuous_cos_mul_sqrt Kbar) hw).const_mul Kbar)
            (hw.intervalIntegrable.const_mul Kbar)]
        exact integral_congr fun τ _ ↦ by rw [← mul_assoc, hconv τ]; ring]; ring

private lemma hasDerivAt_shift_sub {K : ℝ → ℝ} {d s x : ℝ} (h : HasDerivAt K d (x - s)) :
    HasDerivAt (fun y ↦ K (y - s)) d x :=
  ((h.comp x ((hasDerivAt_id' x).sub_const s)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one d)

private lemma hasDerivWithinAt_shift_integral {K K' v : ℝ → ℝ} {s x : ℝ}
    (hK : Continuous K) (hK' : Continuous K') (hd : ∀ z, HasDerivAt K (K' z) z)
    (hv : ContinuousOn v (Icc 0 s)) (hx : x ∈ Icc 0 s) :
    HasDerivWithinAt (fun y ↦ ∫ σ in y..s, K (y - σ) * v σ)
      (-K 0 * v x + ∫ σ in x..s, K' (x - σ) * v σ) (Icc 0 s) x := by
  simpa only [sub_self] using hasDerivWithinAt_integral_kernel_mul_lower
    (K := fun y σ ↦ K (y - σ)) (Kx := fun y σ ↦ K' (y - σ))
    (hK.comp (continuous_fst.sub continuous_snd)).continuousOn
    (hK'.comp (continuous_fst.sub continuous_snd)).continuousOn
    (fun y _ σ _ ↦ (hasDerivAt_shift_sub (hd (y - σ))).hasDerivWithinAt) hv
    ⟨hx.1.trans hx.2, le_rfl⟩ hx

section LinearDerivs
variable (Kbar : ℝ) {s : ℝ} {u ux uxx : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 s)) {x : ℝ}
include hu
/-- Relative spatial first derivative of the forward linear Volterra transform on `[0, s]`. -/
theorem hasDerivWithinAt_shiftVolterraFwd_linear (hx : x ∈ Icc 0 s)
    (hux : HasDerivWithinAt u (ux x) (Icc 0 s) x) (ϑ : ℝ) :
    HasDerivWithinAt (shiftVolterraFwd (linearVolterraKernel Kbar) s u ϑ)
      (shiftVolterraFwdLinearX Kbar s u ux ϑ x) (Icc 0 s) x :=
  ((hux.sub (hasDerivWithinAt_shift_integral (continuous_linearVolterraKernel Kbar)
    continuous_const (hasDerivAt_linearVolterraKernel Kbar) hu hx)).sub
    ((hasDerivAt_shift_sub (hasDerivAt_linearVolterraKernel Kbar (x - s))).mul_const
      ϑ).hasDerivWithinAt).congr_deriv (by simp [intervalIntegral.integral_const_mul])

theorem hasDerivAt_shiftVolterraFwd_linear (hx : x ∈ Ioo 0 s) (hux : HasDerivAt u (ux x) x)
    (ϑ : ℝ) : HasDerivAt (shiftVolterraFwd (linearVolterraKernel Kbar) s u ϑ)
      (shiftVolterraFwdLinearX Kbar s u ux ϑ x) x :=
  (hasDerivWithinAt_shiftVolterraFwd_linear Kbar hu (Ioo_subset_Icc_self hx)
    hux.hasDerivWithinAt ϑ).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Relative spatial second derivative of the forward linear transform on `[0, s]`. -/
theorem hasDerivWithinAt_shiftVolterraFwdX_linear (hx : x ∈ Icc 0 s)
    (huxx : HasDerivWithinAt ux (uxx x) (Icc 0 s) x) (ϑ : ℝ) :
    HasDerivWithinAt (shiftVolterraFwdLinearX Kbar s u ux ϑ) (uxx x + Kbar * u x) (Icc 0 s) x :=
  ((huxx.sub ((((hasDerivWithinAt_shift_integral (K := fun _ ↦ (1 : ℝ)) (K' := fun _ ↦ (0 : ℝ))
    continuous_const continuous_const (fun z ↦ hasDerivAt_const z (1 : ℝ)) hu hx).congr
      (fun _ _ ↦ by simp) (by simp)).congr_deriv (by simp) :
    HasDerivWithinAt (fun y ↦ ∫ σ in y..s, u σ) (-u x) (Icc 0 s) x).const_mul Kbar)).sub_const
    (Kbar * ϑ)).congr_deriv (by ring)

theorem hasDerivAt_shiftVolterraFwdX_linear (hx : x ∈ Ioo 0 s) (huxx : HasDerivAt ux (uxx x) x)
    (ϑ : ℝ) : HasDerivAt (shiftVolterraFwdLinearX Kbar s u ux ϑ) (uxx x + Kbar * u x) x :=
  (hasDerivWithinAt_shiftVolterraFwdX_linear Kbar hu (Ioo_subset_Icc_self hx)
    huxx.hasDerivWithinAt ϑ).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
end LinearDerivs

section HarmonicDerivs
variable {Kbar : ℝ} (hK : 0 ≤ Kbar) {s : ℝ} {w wx wxx : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 s))
  {x : ℝ}
include hK hw
/-- Relative spatial first derivative of the inverse harmonic transform on `[0, s]` (`0 ≤ Kbar`). -/
theorem hasDerivWithinAt_shiftVolterraInv_harmonic (hx : x ∈ Icc 0 s)
    (hwx : HasDerivWithinAt w (wx x) (Icc 0 s) x) (ϑ : ℝ) :
    HasDerivWithinAt (shiftVolterraInv (harmonicVolterraKernel Kbar) s w ϑ)
      (shiftVolterraInvHarmonicX Kbar s w wx ϑ x) (Icc 0 s) x := by
  refine ((hwx.add (hasDerivWithinAt_shift_integral (continuous_harmonicVolterraKernel Kbar)
    (show Continuous (fun z ↦ Kbar * Real.cos (Real.sqrt Kbar * z)) from
      continuous_const.mul (continuous_cos_mul_sqrt Kbar))
    (hasDerivAt_harmonicVolterraKernel hK) hw hx)).add ((hasDerivAt_shift_sub
    (hasDerivAt_harmonicVolterraKernel hK (x - s))).mul_const ϑ).hasDerivWithinAt).congr_deriv ?_
  rw [show (fun σ ↦ Kbar * Real.cos (Real.sqrt Kbar * (x - σ)) * w σ) =
      fun σ ↦ Kbar * (Real.cos (Real.sqrt Kbar * (x - σ)) * w σ) from funext fun _ ↦ mul_assoc ..]
  simp only [harmonicVolterraKernel_eval_zero, neg_zero, zero_mul, zero_add,
    intervalIntegral.integral_const_mul, shiftVolterraInvHarmonicX_apply]

theorem hasDerivAt_shiftVolterraInv_harmonic (hx : x ∈ Ioo 0 s) (hwx : HasDerivAt w (wx x) x)
    (ϑ : ℝ) : HasDerivAt (shiftVolterraInv (harmonicVolterraKernel Kbar) s w ϑ)
      (shiftVolterraInvHarmonicX Kbar s w wx ϑ x) x :=
  (hasDerivWithinAt_shiftVolterraInv_harmonic hK hw (Ioo_subset_Icc_self hx)
    hwx.hasDerivWithinAt ϑ).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Relative spatial second derivative of the inverse harmonic transform on `[0, s]` (`0 ≤ Kbar`).
-/
theorem hasDerivWithinAt_shiftVolterraInvX_harmonic (hx : x ∈ Icc 0 s)
    (hwxx : HasDerivWithinAt wx (wxx x) (Icc 0 s) x) (ϑ : ℝ) :
    HasDerivWithinAt (shiftVolterraInvHarmonicX Kbar s w wx ϑ)
      (wxx x - Kbar * shiftVolterraInv (harmonicVolterraKernel Kbar) s w ϑ x) (Icc 0 s) x := by
  have hd_eq : deriv (harmonicVolterraKernel Kbar) =
      fun z ↦ Kbar * Real.cos (Real.sqrt Kbar * z) := funext (deriv_harmonicVolterraKernel hK)
  have hcongr : EqOn (fun y ↦ wx y + (∫ σ in y..s, deriv (harmonicVolterraKernel Kbar) (y - σ) *
        w σ) + deriv (harmonicVolterraKernel Kbar) (y - s) * ϑ)
      (shiftVolterraInvHarmonicX Kbar s w wx ϑ) (Icc 0 s) := fun y _ ↦ by
    dsimp only; rw [shiftVolterraInvHarmonicX_apply, hd_eq, ← intervalIntegral.integral_const_mul]
    congr 2; exact integral_congr fun _ _ ↦ by ring
  refine (((hwxx.add (hasDerivWithinAt_shift_integral
      (hd_eq ▸ continuous_const.mul (continuous_cos_mul_sqrt Kbar))
      (show Continuous (fun z ↦ -Kbar * harmonicVolterraKernel Kbar z) from
        continuous_const.mul (continuous_harmonicVolterraKernel Kbar))
      (hasDerivAt_deriv_harmonicVolterraKernel hK) hw hx)).add ((hasDerivAt_shift_sub
      (hasDerivAt_deriv_harmonicVolterraKernel hK (x - s))).mul_const ϑ).hasDerivWithinAt).congr
    hcongr.symm (hcongr hx).symm).congr_deriv ?_
  rw [show deriv (harmonicVolterraKernel Kbar) 0 = Kbar by simp [hd_eq],
    show (∫ σ in x..s, -Kbar * harmonicVolterraKernel Kbar (x - σ) * w σ) =
      -Kbar * ∫ σ in x..s, harmonicVolterraKernel Kbar (x - σ) * w σ from by
        rw [← intervalIntegral.integral_const_mul]; exact integral_congr fun _ _ ↦ by ring,
    shiftVolterraInv_apply]; ring

theorem hasDerivAt_shiftVolterraInvX_harmonic (hx : x ∈ Ioo 0 s) (hwxx : HasDerivAt wx (wxx x) x)
    (ϑ : ℝ) : HasDerivAt (shiftVolterraInvHarmonicX Kbar s w wx ϑ)
      (wxx x - Kbar * shiftVolterraInv (harmonicVolterraKernel Kbar) s w ϑ x) x :=
  (hasDerivWithinAt_shiftVolterraInvX_harmonic hK hw (Ioo_subset_Icc_self hx)
    hwxx.hasDerivWithinAt ϑ).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Interior second derivative of `shiftVolterraInv (harmonicVolterraKernel Kbar)` via `deriv`. -/
theorem hasDerivAt_deriv_shiftVolterraInv_harmonic
    (hw' : ∀ y ∈ Ioo 0 s, HasDerivAt w (wx y) y) (hx : x ∈ Ioo 0 s)
    (hwxx : HasDerivAt wx (wxx x) x) (ϑ : ℝ) :
    HasDerivAt (deriv (shiftVolterraInv (harmonicVolterraKernel Kbar) s w ϑ))
      (wxx x - Kbar * shiftVolterraInv (harmonicVolterraKernel Kbar) s w ϑ x) x :=
  (hasDerivAt_shiftVolterraInvX_harmonic hK hw hx hwxx ϑ).congr_of_eventuallyEq
    (by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact (hasDerivAt_shiftVolterraInv_harmonic hK hw hy (hw' y hy) ϑ).deriv)
end HarmonicDerivs

/-! ### 5. Coupled `H¹([0, s]) × ℝ` Energy and Uniform Norm Equivalence -/

section EnergyDefs
variable (ρ s : ℝ) (u ux : ℝ → ℝ) (ϑ : ℝ)
/-- Canonical coupled `H¹([0, s]) × ℝ` squared energy. -/
@[expose]
noncomputable def coupledH1Energy : ℝ :=
  (∫ x in (0 : ℝ)..s, u x ^ 2) + (∫ x in (0 : ℝ)..s, ux x ^ 2) + ϑ ^ 2

@[grind =] theorem coupledH1Energy_def : coupledH1Energy s u ux ϑ =
    (∫ x in (0 : ℝ)..s, u x ^ 2) + (∫ x in (0 : ℝ)..s, ux x ^ 2) + ϑ ^ 2 := rfl

theorem coupledH1Energy_zero_length : coupledH1Energy 0 u ux ϑ = ϑ ^ 2 := by
  simp [coupledH1Energy_def]

/-- Weighted coupled `H¹([0, s]) × ℝ` squared energy. -/
@[expose]
noncomputable def weightedCoupledH1Energy : ℝ :=
  (∫ x in (0 : ℝ)..s, u x ^ 2) + (∫ x in (0 : ℝ)..s, ux x ^ 2) + ρ * ϑ ^ 2

@[grind =] theorem weightedCoupledH1Energy_def : weightedCoupledH1Energy ρ s u ux ϑ =
    (∫ x in (0 : ℝ)..s, u x ^ 2) + (∫ x in (0 : ℝ)..s, ux x ^ 2) + ρ * ϑ ^ 2 := rfl

theorem weightedCoupledH1Energy_one :
    weightedCoupledH1Energy 1 s u ux ϑ = coupledH1Energy s u ux ϑ := by
  simp [coupledH1Energy_def, weightedCoupledH1Energy_def]
end EnergyDefs
private lemma integral_sq_nonneg {s : ℝ} (hs : 0 ≤ s) (f : ℝ → ℝ) :
    0 ≤ ∫ x in (0 : ℝ)..s, f x ^ 2 := intervalIntegral.integral_nonneg hs fun _ _ ↦ sq_nonneg _
section EnergyProps
variable {ρ s : ℝ} (u ux : ℝ → ℝ) (ϑ : ℝ)
theorem coupledH1Energy_nonneg (hs : 0 ≤ s) : 0 ≤ coupledH1Energy s u ux ϑ :=
  add_nonneg (add_nonneg (integral_sq_nonneg hs u) (integral_sq_nonneg hs ux)) (sq_nonneg ϑ)

theorem coupledH1Energy_congr_eqOn {u₁ u₂ ux₁ ux₂ : ℝ → ℝ} (hu : EqOn u₁ u₂ (uIcc 0 s))
    (hux : EqOn ux₁ ux₂ (uIcc 0 s)) : coupledH1Energy s u₁ ux₁ ϑ = coupledH1Energy s u₂ ux₂ ϑ := by
  simp only [coupledH1Energy_def, integral_congr fun _ hx ↦ congrArg (· ^ 2) (hu hx),
    integral_congr fun _ hx ↦ congrArg (· ^ 2) (hux hx)]

theorem weightedCoupledH1Energy_nonneg (hρ : 0 ≤ ρ) (hs : 0 ≤ s) :
    0 ≤ weightedCoupledH1Energy ρ s u ux ϑ :=
  add_nonneg (add_nonneg (integral_sq_nonneg hs u) (integral_sq_nonneg hs ux))
    (mul_nonneg hρ (sq_nonneg ϑ))

theorem weightedCoupledH1Energy_mono_weight {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    weightedCoupledH1Energy ρ₁ s u ux ϑ ≤ weightedCoupledH1Energy ρ₂ s u ux ϑ := by
  simp only [weightedCoupledH1Energy_def]; nlinarith [sq_nonneg ϑ]

theorem min_mul_coupledH1Energy_le_weighted (hs : 0 ≤ s) :
    min 1 ρ * coupledH1Energy s u ux ϑ ≤ weightedCoupledH1Energy ρ s u ux ϑ := by
  simp only [coupledH1Energy_def, weightedCoupledH1Energy_def]
  nlinarith [integral_sq_nonneg hs u, integral_sq_nonneg hs ux,
    min_le_left (1 : ℝ) ρ, min_le_right (1 : ℝ) ρ, sq_nonneg ϑ]

theorem weightedCoupledH1Energy_le_max_mul (hs : 0 ≤ s) :
    weightedCoupledH1Energy ρ s u ux ϑ ≤ max 1 ρ * coupledH1Energy s u ux ϑ := by
  simp only [coupledH1Energy_def, weightedCoupledH1Energy_def]
  nlinarith [integral_sq_nonneg hs u, integral_sq_nonneg hs ux,
    le_max_left (1 : ℝ) ρ, le_max_right (1 : ℝ) ρ, sq_nonneg ϑ]
end EnergyProps
/-- Explicit positive constant bounding `coupledH1Energy` across the forward linear transform. -/
@[expose]
def linearHarmonicFwdConst (Kbar sMax : ℝ) : ℝ :=
  3 + 3 * Kbar ^ 2 * (sMax ^ 4 + sMax ^ 3 + sMax ^ 2 + sMax)

theorem linearHarmonicFwdConst_def (Kbar sMax : ℝ) : linearHarmonicFwdConst Kbar sMax =
    3 + 3 * Kbar ^ 2 * (sMax ^ 4 + sMax ^ 3 + sMax ^ 2 + sMax) := rfl

theorem linearHarmonicFwdConst_pos (Kbar : ℝ) {sMax : ℝ} (hsMax : 0 ≤ sMax) :
    0 < linearHarmonicFwdConst Kbar sMax := by rw [linearHarmonicFwdConst_def]; positivity

/-- Explicit positive constant bounding `coupledH1Energy` across the inverse harmonic transform. -/
@[expose]
def linearHarmonicInvConst (Kbar sMax : ℝ) : ℝ := 3 + 3 * (Kbar + Kbar ^ 2) * (sMax ^ 2 + sMax)

theorem linearHarmonicInvConst_def (Kbar sMax : ℝ) : linearHarmonicInvConst Kbar sMax =
    3 + 3 * (Kbar + Kbar ^ 2) * (sMax ^ 2 + sMax) := rfl

theorem linearHarmonicInvConst_pos {Kbar sMax : ℝ} (hK : 0 ≤ Kbar) (hsMax : 0 ≤ sMax) :
    0 < linearHarmonicInvConst Kbar sMax := by rw [linearHarmonicInvConst_def]; positivity

private lemma sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : (∫ σ in a..b, f σ) ^ 2 ≤ (b - a) * ∫ σ in a..b, f σ ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · set L := b - a; set I := ∫ σ in a..b, f σ
    have hfi : IntervalIntegrable f volume a b := (uIcc_of_le hab ▸ hf).intervalIntegrable
    have hf2i : IntervalIntegrable (fun σ ↦ f σ ^ 2) volume a b :=
      (uIcc_of_le hab ▸ hf.pow 2).intervalIntegrable
    have hnn : 0 ≤ ∫ σ in a..b, (L * f σ - I) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    rw [show (fun σ ↦ (L * f σ - I) ^ 2) = fun σ ↦ L ^ 2 * f σ ^ 2 - 2 * L * I * f σ + I ^ 2
        from funext fun _ ↦ by ring,
      intervalIntegral.integral_add ((hf2i.const_mul _).sub (hfi.const_mul _))
        intervalIntegrable_const, intervalIntegral.integral_sub (hf2i.const_mul _)
        (hfi.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
    nlinarith [sub_pos.mpr hlt]

private lemma integral_sq_shift_op_le {s M ϑ : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M) {base u K : ℝ → ℝ}
    (hbase : ContinuousOn base (Icc 0 s)) (hu : ContinuousOn u (Icc 0 s)) (hK : Continuous K)
    (hK_bd : ∀ z ∈ Icc (-s) 0, K z ^ 2 ≤ M) :
    (∫ x in (0 : ℝ)..s, (base x - (∫ σ in x..s, K (x - σ) * u σ) - K (x - s) * ϑ) ^ 2) ≤
      3 * (∫ x in (0 : ℝ)..s, base x ^ 2) + 3 * s ^ 2 * M * (∫ x in (0 : ℝ)..s, u x ^ 2) +
        3 * s * M * ϑ ^ 2 := by
  set U := ∫ x in (0 : ℝ)..s, u x ^ 2
  set F : ℝ → ℝ := fun x ↦ base x - (∫ σ in x..s, K (x - σ) * u σ) - K (x - s) * ϑ
  have hF : ContinuousOn F (Icc 0 s) := (hbase.sub (continuousOn_shift_integral hK ⟨hs, le_rfl⟩ hu))
    |>.sub ((hK.comp (continuous_id.sub continuous_const)).mul continuous_const).continuousOn
  have hpt : ∀ x ∈ Icc 0 s, F x ^ 2 ≤ 3 * (base x ^ 2 + s * M * U + M * ϑ ^ 2) := fun x hx ↦ by
    have hKx := (hK.comp (continuous_const (y := x).sub continuous_id)).continuousOn (s := Icc x s)
    have hux := hu.mono (Icc_subset_Icc_left hx.1)
    have hmono : (∫ σ in x..s, (K (x - σ) * u σ) ^ 2) ≤ M * ∫ σ in x..s, u σ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_mono_on hx.2 (((hKx.mul hux).pow 2).intervalIntegrable_of_Icc hx.2)
        (((hux.pow 2).intervalIntegrable_of_Icc hx.2).const_mul M) fun σ hσ ↦ by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right
            (hK_bd (x - σ) ⟨by linarith [hx.1, hσ.2], by linarith [hσ.1]⟩) (sq_nonneg _)
    have hsub : (∫ σ in x..s, u σ ^ 2) ≤ U := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (((hu.mono (Icc_subset_Icc_right hx.2)).pow 2).intervalIntegrable_of_Icc hx.1)
        ((hux.pow 2).intervalIntegrable_of_Icc hx.2)
      simp only [Pi.pow_apply] at hadj; linarith [integral_sq_nonneg hx.1 u, hadj]
    have hint_le : (∫ σ in x..s, K (x - σ) * u σ) ^ 2 ≤ s * M * U := by
      refine (sq_intervalIntegral_le hx.2 (hKx.mul hux)).trans
        ((mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hx.2)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hx.1] : s - x ≤ s) hM)
        hsub (intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _) (mul_nonneg hs hM)
    have hbd : (K (x - s) * ϑ) ^ 2 ≤ M * ϑ ^ 2 := (mul_pow _ _ _).trans_le
      (mul_le_mul_of_nonneg_right (hK_bd (x - s) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (sq_nonneg _))
    nlinarith [sq_nonneg (base x + ∫ σ in x..s, K (x - σ) * u σ),
      sq_nonneg ((∫ σ in x..s, K (x - σ) * u σ) - K (x - s) * ϑ),
      sq_nonneg (K (x - s) * ϑ + base x)]
  have hb_i : IntervalIntegrable (fun x ↦ base x ^ 2) volume 0 s :=
    (hbase.pow 2).intervalIntegrable_of_Icc hs
  have hc1 : IntervalIntegrable (fun _ : ℝ ↦ s * M * U) volume 0 s := intervalIntegrable_const
  have hc2 : IntervalIntegrable (fun _ : ℝ ↦ M * ϑ ^ 2) volume 0 s := intervalIntegrable_const
  have h := integral_mono_on (μ := volume) hs ((hF.pow 2).intervalIntegrable_of_Icc hs)
    (((hb_i.add hc1).add hc2).const_mul 3) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hb_i.add hc1) hc2,
    intervalIntegral.integral_add hb_i hc1, intervalIntegral.integral_const,
    intervalIntegral.integral_const] at h
  simp only [sub_zero, smul_eq_mul] at h; exact h.trans_eq (by ring)

private lemma integral_sq_shift_op_add_le {s M ϑ : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M) {base u K : ℝ → ℝ}
    (hbase : ContinuousOn base (Icc 0 s)) (hu : ContinuousOn u (Icc 0 s)) (hK : Continuous K)
    (hK_bd : ∀ z ∈ Icc (-s) 0, K z ^ 2 ≤ M) :
    (∫ x in (0 : ℝ)..s, (base x + (∫ σ in x..s, K (x - σ) * u σ) + K (x - s) * ϑ) ^ 2) ≤
      3 * (∫ x in (0 : ℝ)..s, base x ^ 2) + 3 * s ^ 2 * M * (∫ x in (0 : ℝ)..s, u x ^ 2) +
        3 * s * M * ϑ ^ 2 := by
  refine (le_of_eq (integral_congr fun x _ ↦ ?_)).trans (integral_sq_shift_op_le (K := -K)
    (ϑ := ϑ) hs hM hbase hu hK.neg fun z hz ↦ by simpa [Pi.neg_apply] using hK_bd z hz)
  simp only [Pi.neg_apply, show (fun σ ↦ -K (x - σ) * u σ) = fun σ ↦ -(K (x - σ) * u σ) from
    funext fun _ ↦ neg_mul _ _, intervalIntegral.integral_neg]; ring_nf

private lemma energy_combine {A B C U Ux θ2 cU cT : ℝ} (hU : 0 ≤ U) (hUx : 0 ≤ Ux) (hθ : 0 ≤ θ2)
    (h1 : A + B + θ2 ≤ cU * U + 3 * Ux + cT * θ2) (hcU : cU ≤ C) (h3 : 3 ≤ C) (hcT : cT ≤ C) :
    A + B + θ2 ≤ C * (U + Ux + θ2) := by
  linarith [show cU * U + 3 * Ux + cT * θ2 ≤ C * U + C * Ux + C * θ2 by gcongr]

/-- Uniform `H¹([0, s]) × ℝ` energy bound for the forward linear transform (`0 ≤ s ≤ sMax`). -/
theorem coupledH1Energy_shiftVolterraFwd_linear_le {Kbar s sMax : ℝ} (hs : 0 ≤ s)
    (hsMax : s ≤ sMax) {u ux : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 s))
    (hux : ContinuousOn ux (Icc 0 s)) (ϑ : ℝ) :
    coupledH1Energy s (shiftVolterraFwd (linearVolterraKernel Kbar) s u ϑ)
        (shiftVolterraFwdLinearX Kbar s u ux ϑ) ϑ ≤
      linearHarmonicFwdConst Kbar sMax * coupledH1Energy s u ux ϑ := by
  have hw := integral_sq_shift_op_le (M := Kbar ^ 2 * s ^ 2) (ϑ := ϑ) hs (by positivity) hu hu
    (continuous_linearVolterraKernel Kbar) fun z hz ↦ by
      rw [linearVolterraKernel_apply, mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [hz.1, hz.2]) (sq_nonneg _)
  have hwx := integral_sq_shift_op_le (K := fun _ ↦ Kbar) (M := Kbar ^ 2) (ϑ := ϑ) hs
    (sq_nonneg _) hux hu continuous_const fun _ _ ↦ le_rfl
  have hs2 := pow_le_pow_left₀ hs hsMax 2; have hs3 := pow_le_pow_left₀ hs hsMax 3
  have hs4 := pow_le_pow_left₀ hs hsMax 4; have hsM := hs.trans hsMax
  rw [coupledH1Energy_def, coupledH1Energy_def, linearHarmonicFwdConst_def, shiftVolterraFwd_def,
    show (∫ x in (0 : ℝ)..s, shiftVolterraFwdLinearX Kbar s u ux ϑ x ^ 2) =
      ∫ x in (0 : ℝ)..s, (ux x - (∫ σ in x..s, Kbar * u σ) - Kbar * ϑ) ^ 2 from
        integral_congr fun _ _ ↦ by
          rw [shiftVolterraFwdLinearX_apply, intervalIntegral.integral_const_mul]]
  exact energy_combine (integral_sq_nonneg hs u) (integral_sq_nonneg hs ux) (sq_nonneg ϑ)
    (show _ ≤ (3 + 3 * Kbar ^ 2 * (s ^ 4 + s ^ 2)) * (∫ x in (0 : ℝ)..s, u x ^ 2) +
      3 * (∫ x in (0 : ℝ)..s, ux x ^ 2) + (1 + 3 * Kbar ^ 2 * (s ^ 3 + s)) * ϑ ^ 2 by
        linarith [hw, hwx])
    (by nlinarith [sq_nonneg Kbar, pow_nonneg hsM 3])
    (by linarith [show 0 ≤ 3 * Kbar ^ 2 * (sMax ^ 4 + sMax ^ 3 + sMax ^ 2 + sMax) by positivity])
    (by nlinarith [sq_nonneg Kbar, pow_nonneg hsM 4, pow_nonneg hsM 2])

/-- Uniform `H¹([0, s]) × ℝ` energy bound for the inverse harmonic transform. -/
theorem coupledH1Energy_shiftVolterraInv_harmonic_le {Kbar s sMax : ℝ} (hK : 0 ≤ Kbar)
    (hs : 0 ≤ s) (hsMax : s ≤ sMax) {w wx : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 s))
    (hwx : ContinuousOn wx (Icc 0 s)) (ϑ : ℝ) :
    coupledH1Energy s (shiftVolterraInv (harmonicVolterraKernel Kbar) s w ϑ)
        (shiftVolterraInvHarmonicX Kbar s w wx ϑ) ϑ ≤
      linearHarmonicInvConst Kbar sMax * coupledH1Energy s w wx ϑ := by
  have hu := integral_sq_shift_op_add_le (M := Kbar) (ϑ := ϑ) hs hK hw hw
    (continuous_harmonicVolterraKernel Kbar) fun z _ ↦ by
      rw [harmonicVolterraKernel_apply, mul_pow, Real.sq_sqrt hK]
      nlinarith [Real.sin_sq_add_cos_sq (Real.sqrt Kbar * z),
        sq_nonneg (Real.cos (Real.sqrt Kbar * z))]
  have hux := integral_sq_shift_op_add_le (K := fun z ↦ Kbar * Real.cos (Real.sqrt Kbar * z))
    (M := Kbar ^ 2) (ϑ := ϑ) hs (sq_nonneg _) hwx hw
    (continuous_const.mul (continuous_cos_mul_sqrt Kbar)) fun z _ ↦ by
      rw [mul_pow]; nlinarith [Real.sin_sq_add_cos_sq (Real.sqrt Kbar * z),
        sq_nonneg (Real.sin (Real.sqrt Kbar * z)), sq_nonneg Kbar]
  have hs2 := pow_le_pow_left₀ hs hsMax 2; have hsM := hs.trans hsMax
  rw [coupledH1Energy_def, coupledH1Energy_def, linearHarmonicInvConst_def, shiftVolterraInv_def,
    show (∫ x in (0 : ℝ)..s, shiftVolterraInvHarmonicX Kbar s w wx ϑ x ^ 2) =
      ∫ x in (0 : ℝ)..s, (wx x + (∫ σ in x..s, Kbar * Real.cos (Real.sqrt Kbar * (x - σ)) * w σ) +
        Kbar * Real.cos (Real.sqrt Kbar * (x - s)) * ϑ) ^ 2 from integral_congr fun x _ ↦ by
          rw [shiftVolterraInvHarmonicX_apply, ← intervalIntegral.integral_const_mul,
            show (fun σ ↦ Kbar * (Real.cos (Real.sqrt Kbar * (x - σ)) * w σ)) = _ from
              funext fun _ ↦ (mul_assoc _ _ _).symm]]
  exact energy_combine (integral_sq_nonneg hs w) (integral_sq_nonneg hs wx) (sq_nonneg ϑ)
    (show _ ≤ (3 + 3 * (Kbar + Kbar ^ 2) * s ^ 2) * (∫ x in (0 : ℝ)..s, w x ^ 2) +
      3 * (∫ x in (0 : ℝ)..s, wx x ^ 2) + (1 + 3 * (Kbar + Kbar ^ 2) * s) * ϑ ^ 2 by
        linarith [hu, hux])
    (by
      have hKnn : 0 ≤ 3 * (Kbar + Kbar ^ 2) := by positivity
      linarith [mul_le_mul_of_nonneg_left (show s ^ 2 ≤ sMax ^ 2 + sMax by linarith) hKnn])
    (by
      have hKnn : 0 ≤ 3 * (Kbar + Kbar ^ 2) := by positivity
      linarith [mul_nonneg hKnn (show 0 ≤ sMax ^ 2 + sMax by positivity)])
    (by
      have hKnn : 0 ≤ 3 * (Kbar + Kbar ^ 2) := by positivity
      linarith [mul_le_mul_of_nonneg_left
        (show s ≤ sMax ^ 2 + sMax by nlinarith [sq_nonneg sMax]) hKnn])

/-- Reverse energy bound recovering `coupledH1Energy s u ux ϑ` from the forward linear transform. -/
theorem coupledH1Energy_le_mul_shiftVolterraFwd_linear {Kbar s sMax : ℝ} (hK : 0 ≤ Kbar)
    (hs : 0 ≤ s) (hsMax : s ≤ sMax) {u ux : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 s))
    (hux : ContinuousOn ux (Icc 0 s)) (ϑ : ℝ) :
    coupledH1Energy s u ux ϑ ≤ linearHarmonicInvConst Kbar sMax *
      coupledH1Energy s (shiftVolterraFwd (linearVolterraKernel Kbar) s u ϑ)
        (shiftVolterraFwdLinearX Kbar s u ux ϑ) ϑ := by
  rw [coupledH1Energy_congr_eqOn ϑ
    (fun _ hx ↦ (shiftVolterraInv_shiftVolterraFwd (isShiftVolterraInversePair_linear_harmonic hK)
      (continuous_linearVolterraKernel Kbar) (continuous_harmonicVolterraKernel Kbar) ϑ
      (hu.mono (uIcc_subset_Icc (uIcc_of_le hs ▸ hx) ⟨hs, le_rfl⟩))).symm)
    (fun _ hx ↦ (shiftVolterraInvHarmonicX_shiftVolterraFwd_linear hK ϑ
      (hu.mono (uIcc_subset_Icc (uIcc_of_le hs ▸ hx) ⟨hs, le_rfl⟩))).symm)]
  exact coupledH1Energy_shiftVolterraInv_harmonic_le hK hs hsMax
    (continuousOn_shiftVolterraFwd (continuous_linearVolterraKernel Kbar) ⟨hs, le_rfl⟩ hu ϑ)
    (continuousOn_shiftVolterraFwdLinearX Kbar hs hu hux ϑ) ϑ

/-- Exponential decay transfer from weighted target `H¹([0, s]) × ℝ` energy to unweighted energy. -/
theorem coupledH1Energy_decay_transfer_of_weighted {Kbar ρ s₀ s sMax C m t : ℝ}
    (hK : 0 ≤ Kbar) (hρ : 0 < ρ) (hs₀ : 0 ≤ s₀) (hs₀_le : s₀ ≤ sMax) (hs : 0 ≤ s)
    (hs_le : s ≤ sMax) (hC : 0 ≤ C) {u₀ ux₀ u ux : ℝ → ℝ} (ϑ₀ ϑ : ℝ)
    (hu₀ : ContinuousOn u₀ (Icc 0 s₀)) (hux₀ : ContinuousOn ux₀ (Icc 0 s₀))
    (hu : ContinuousOn u (Icc 0 s)) (hux : ContinuousOn ux (Icc 0 s))
    (hdecay : weightedCoupledH1Energy ρ s (shiftVolterraFwd (linearVolterraKernel Kbar) s u ϑ)
        (shiftVolterraFwdLinearX Kbar s u ux ϑ) ϑ ≤
      C * weightedCoupledH1Energy ρ s₀ (shiftVolterraFwd (linearVolterraKernel Kbar) s₀ u₀ ϑ₀)
        (shiftVolterraFwdLinearX Kbar s₀ u₀ ux₀ ϑ₀) ϑ₀ * Real.exp (-m * t)) :
    coupledH1Energy s u ux ϑ ≤ (linearHarmonicInvConst Kbar sMax * (max 1 ρ / min 1 ρ) * C *
      linearHarmonicFwdConst Kbar sMax) * coupledH1Energy s₀ u₀ ux₀ ϑ₀ * Real.exp (-m * t) := by
  let w := shiftVolterraFwd (linearVolterraKernel Kbar) s u ϑ
  let wx := shiftVolterraFwdLinearX Kbar s u ux ϑ
  let w₀ := shiftVolterraFwd (linearVolterraKernel Kbar) s₀ u₀ ϑ₀
  let wx₀ := shiftVolterraFwdLinearX Kbar s₀ u₀ ux₀ ϑ₀
  have hmin : 0 < min 1 ρ := lt_min zero_lt_one hρ
  have hinv := (linearHarmonicInvConst_pos hK (hs.trans hs_le)).le
  have hlo : coupledH1Energy s w wx ϑ ≤ (min 1 ρ)⁻¹ * weightedCoupledH1Energy ρ s w wx ϑ := by
    rw [inv_mul_eq_div, le_div_iff₀' hmin]; exact min_mul_coupledH1Energy_le_weighted w wx ϑ hs
  have hhi : weightedCoupledH1Energy ρ s₀ w₀ wx₀ ϑ₀ ≤
      max 1 ρ * (linearHarmonicFwdConst Kbar sMax * coupledH1Energy s₀ u₀ ux₀ ϑ₀) :=
    (weightedCoupledH1Energy_le_max_mul w₀ wx₀ ϑ₀ hs₀).trans (mul_le_mul_of_nonneg_left
      (coupledH1Energy_shiftVolterraFwd_linear_le hs₀ hs₀_le hu₀ hux₀ ϑ₀)
      (le_trans zero_le_one (le_max_left _ _)))
  have h1 := (coupledH1Energy_le_mul_shiftVolterraFwd_linear hK hs hs_le hu hux ϑ).trans
    (mul_le_mul_of_nonneg_left (hlo.trans (mul_le_mul_of_nonneg_left
      (hdecay.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hC)
        (Real.exp_pos _).le)) (inv_nonneg.mpr hmin.le))) hinv)
  exact h1.trans_eq (by rw [div_eq_mul_inv]; ring)

/-! ### 6. Non-Vacuity Positive and Negative Witnesses -/

-- Positive nontrivial witness on `C([0, 1], ℝ) × ℝ`: at `Kbar = 1`, `s = 1`, `u(x) = 1 - x`,
-- `ϑ = 1`, `p = (u, 1)` is nonzero, `e p ≠ 0`, `(e p).1 0 = 13 / 6`, and `e.symm (e p) = p`.
example :
    let u₀ : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ 1 - x.val, continuous_const.sub continuous_subtypeVal⟩
    let p : C(Icc (0 : ℝ) 1, ℝ) × ℝ := (u₀, 1)
    let e := shiftVolterraLinearEquiv (Kbar := 1) (s := 1) zero_le_one zero_le_one
    p ≠ 0 ∧ e p ≠ 0 ∧ (e p).1 ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 13 / 6 ∧ e.symm (e p) = p := by
  intro u₀ p e
  have hval : (e p).1 ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 13 / 6 := by
    rw [shiftVolterraLinearEquiv_apply_fst, shiftVolterraFwd_apply,
      extendIccZero_of_mem zero_le_one u₀ ⟨le_rfl, zero_le_one⟩,
      integral_congr (g := fun σ ↦ σ * σ - σ) fun σ hσ ↦ by
        dsimp only; rw [linearVolterraKernel_apply,
          extendIccZero_of_mem zero_le_one u₀ (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hσ)]
        change 1 * (0 - σ) * (1 - σ) = σ * σ - σ; ring,
      show (∫ σ in (0 : ℝ)..1, σ * σ - σ) = -(1 / 6 : ℝ) from by
        have hid : ∀ σ : ℝ, HasDerivAt (fun r : ℝ ↦ r * r * r / 3 - r * r / 2) (σ * σ - σ) σ :=
          fun σ ↦ (((((hasDerivAt_id' σ).mul (hasDerivAt_id' σ)).mul (hasDerivAt_id' σ)).div_const
            3).sub (((hasDerivAt_id' σ).mul (hasDerivAt_id' σ)).div_const 2)).congr_deriv
              (by dsimp only [Pi.mul_apply]; ring)
        rw [integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hid σ)
          (((continuous_id.mul continuous_id).sub continuous_id).intervalIntegrable 0 1)]
        norm_num, linearVolterraKernel_apply]
    change (1 - 0 : ℝ) - -(1 / 6) - 1 * (0 - 1) * 1 = 13 / 6; norm_num
  exact ⟨fun hp ↦ by have : (1 : ℝ) = 0 := congrArg Prod.snd hp; norm_num at this,
    fun hep ↦ by
      have h10 : (1 : ℝ) = 0 := (shiftVolterraLinearEquiv_apply_snd _ _ p).symm.trans
        (congrArg Prod.snd hep)
      norm_num at h10,
    hval, e.symm_apply_apply p⟩

/-- Negative witness: `IsShiftVolterraInversePair` fails for `(linearVolterraKernel 1, 0)`. -/
theorem not_isShiftVolterraInversePair_linear_zero :
    ¬ IsShiftVolterraInversePair (linearVolterraKernel 1) 0 := fun h ↦ by
  have h1 := h 1; simp [linearVolterraKernel_apply] at h1
end PaperLib.MeasureTheory
