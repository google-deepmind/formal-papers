module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Vertical Fourier Modes and Cutoffs on $[-1, 1]$

Orthonormal sine and cosine Fourier bases on the vertical channel interval $[-1, 1]$, their
expansion coefficients, integration-by-parts identities, one-dimensional Parseval identities via
odd and even periodic extensions on $(-2, 2]$, high-frequency spectral tail bounds, and a symmetric
smooth vertical cutoff function (standard Lean axioms).

## Main declarations

* `PaperLib.NavierSlip.vertSinMode`, `PaperLib.NavierSlip.vertCosMode`: vertical sine and cosine
  modes on $[-1, 1]$ with smoothness, Dirichlet boundary vanishing of sine modes, and explicit
  derivatives.
* `PaperLib.NavierSlip.vertSinCoeff`, `PaperLib.NavierSlip.vertCosCoeff`: sine and cosine expansion
  coefficients, linearity (`_add`, `_smul`), and integration-by-parts identities
  (`vertCosCoeff_succ_eq`, `vertSinCoeff_eq_of_bdry_zero`).
* `PaperLib.NavierSlip.parseval_vertSin`, `PaperLib.NavierSlip.parseval_vertCos`: one-dimensional
  $L^2([-1, 1])$ Parseval identities via `AddCircle 4` extensions.
* `PaperLib.NavierSlip.vertCos_tail_le`, `PaperLib.NavierSlip.vertSin_tail_le`: spectral tail bounds
  for $H^1$ functions on $[-1, 1]$.
* `PaperLib.NavierSlip.vertCutoff`: symmetric smooth cutoff equal to $1$ on
  $[-(1 - \delta), 1 - \delta]$ and $0$ outside $[-(1 - \delta/2), 1 - \delta/2]$, with derivative
  bound `C_cut / δ`.

## References

* S. Ding, Q. Li, and Z. Xin, *Stability analysis for the incompressible Navier–Stokes equations
  with Navier boundary conditions*, J. Math. Fluid Mech. **20** (2018), no. 2, 603–629.
* Tien-Tai Nguyen, *A nonlinear instability result to the Navier-Stokes equations with Navier
  slip boundary conditions*, arXiv:2512.23946 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PaperLib.NavierSlip

open Complex Filter MeasureTheory Set
open scoped Topology

/-! ### Vertical Fourier modes on `[-1, 1]` -/

/-- The $m$-th vertical Dirichlet sine mode $\sin\bigl((m + 1)\pi(y + 1)/2\bigr)$ on $[-1, 1]$. -/
def vertSinMode (m : ℕ) (y : ℝ) : ℝ :=
  Real.sin (((m : ℝ) + 1) * Real.pi * (y + 1) / 2)

theorem vertSinMode_def :
    vertSinMode = fun (m : ℕ) (y : ℝ) ↦ Real.sin (((m : ℝ) + 1) * Real.pi * (y + 1) / 2) := by
  unfold vertSinMode; rfl

@[simp, grind =]
theorem vertSinMode_apply (m : ℕ) (y : ℝ) :
    vertSinMode m y = Real.sin (((m : ℝ) + 1) * Real.pi * (y + 1) / 2) := by
  unfold vertSinMode; rfl

/-- The $m$-th vertical Neumann cosine mode $\cos\bigl(m\pi(y + 1)/2\bigr)$ on $[-1, 1]$. -/
def vertCosMode (m : ℕ) (y : ℝ) : ℝ :=
  Real.cos ((m : ℝ) * Real.pi * (y + 1) / 2)

theorem vertCosMode_def :
    vertCosMode = fun (m : ℕ) (y : ℝ) ↦ Real.cos ((m : ℝ) * Real.pi * (y + 1) / 2) := by
  unfold vertCosMode; rfl

@[simp, grind =]
theorem vertCosMode_apply (m : ℕ) (y : ℝ) :
    vertCosMode m y = Real.cos ((m : ℝ) * Real.pi * (y + 1) / 2) := by
  unfold vertCosMode; rfl

/-- Smoothness (`C^∞`) of the $m$-th vertical sine mode. -/
theorem vertSinMode_contDiff (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (vertSinMode m) := by
  rw [vertSinMode_def]
  exact Real.contDiff_sin.comp ((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const 2)

/-- Smoothness (`C^∞`) of the $m$-th vertical cosine mode. -/
theorem vertCosMode_contDiff (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (vertCosMode m) := by
  rw [vertCosMode_def]
  exact Real.contDiff_cos.comp ((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const 2)

/-- Each vertical sine mode vanishes at the lower channel wall $y = -1$. -/
theorem vertSinMode_neg_one (m : ℕ) : vertSinMode m (-1) = 0 := by
  simp [vertSinMode_apply]

/-- Each vertical sine mode vanishes at the upper channel wall $y = 1$. -/
theorem vertSinMode_one (m : ℕ) : vertSinMode m 1 = 0 := by
  rw [vertSinMode_apply, show (((m : ℝ) + 1) * Real.pi * (1 + 1) / 2) =
    (((m + 1 : ℕ) : ℝ) * Real.pi) by push_cast; ring, Real.sin_nat_mul_pi]

/-- Derivative of the $m$-th vertical sine mode. -/
theorem hasDerivAt_vertSinMode (m : ℕ) (y : ℝ) :
    HasDerivAt (vertSinMode m) ((((m : ℝ) + 1) * Real.pi / 2) * vertCosMode (m + 1) y) y := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ((m : ℝ) + 1) * Real.pi * (t + 1) / 2)
      (((m : ℝ) + 1) * Real.pi * 1 / 2) y :=
    (((hasDerivAt_id y).add_const 1).const_mul (((m : ℝ) + 1) * Real.pi)).div_const 2
  rw [mul_one] at hlin
  simpa [vertSinMode_def, vertCosMode_apply, mul_comm] using hlin.sin

/-- Derivative of the $m$-th vertical cosine mode. -/
theorem hasDerivAt_vertCosMode (m : ℕ) (y : ℝ) :
    HasDerivAt (vertCosMode m)
      (-((m : ℝ) * Real.pi / 2) * Real.sin ((m : ℝ) * Real.pi * (y + 1) / 2)) y := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * Real.pi * (t + 1) / 2)
      ((m : ℝ) * Real.pi * 1 / 2) y :=
    (((hasDerivAt_id y).add_const 1).const_mul ((m : ℝ) * Real.pi)).div_const 2
  rw [mul_one] at hlin
  simpa [vertCosMode_def, mul_comm, neg_mul] using hlin.cos

/-- Derivative of the $(m + 1)$-th vertical cosine mode expressed in terms of `vertSinMode m`. -/
theorem hasDerivAt_vertCosMode_succ (m : ℕ) (y : ℝ) :
    HasDerivAt (vertCosMode (m + 1))
      (-(((m : ℝ) + 1) * Real.pi / 2) * vertSinMode m y) y := by
  simpa [vertSinMode_apply] using hasDerivAt_vertCosMode (m + 1) y

/-! ### Sine and cosine coefficients and integration by parts -/

/-- The $m$-th vertical sine coefficient $\int_{-1}^1 \sin\bigl((m+1)\pi(y+1)/2\bigr) g(y)\,dy$. -/
def vertSinCoeff (g : ℝ → ℂ) (m : ℕ) : ℂ :=
  ∫ y in (-1 : ℝ)..1, (vertSinMode m y : ℂ) * g y

theorem vertSinCoeff_def :
    vertSinCoeff = fun g m ↦ ∫ y in (-1 : ℝ)..1, (vertSinMode m y : ℂ) * g y := by
  unfold vertSinCoeff; rfl

@[simp, grind =]
theorem vertSinCoeff_apply (g : ℝ → ℂ) (m : ℕ) :
    vertSinCoeff g m = ∫ y in (-1 : ℝ)..1, (vertSinMode m y : ℂ) * g y := by
  unfold vertSinCoeff; rfl

/-- The $m$-th vertical cosine coefficient $\int_{-1}^1 \cos\bigl(m\pi(y+1)/2\bigr) g(y)\,dy$. -/
def vertCosCoeff (g : ℝ → ℂ) (m : ℕ) : ℂ :=
  ∫ y in (-1 : ℝ)..1, (vertCosMode m y : ℂ) * g y

theorem vertCosCoeff_def :
    vertCosCoeff = fun g m ↦ ∫ y in (-1 : ℝ)..1, (vertCosMode m y : ℂ) * g y := by
  unfold vertCosCoeff; rfl

@[simp, grind =]
theorem vertCosCoeff_apply (g : ℝ → ℂ) (m : ℕ) :
    vertCosCoeff g m = ∫ y in (-1 : ℝ)..1, (vertCosMode m y : ℂ) * g y := by
  unfold vertCosCoeff; rfl

private theorem intervalIntegrable_real_mul {f : ℝ → ℝ} {g : ℝ → ℂ} {a b : ℝ}
    (hf : Continuous f) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun y ↦ (f y : ℂ) * g y) volume a b :=
  hg.continuousOn_mul (Complex.continuous_ofReal.comp hf).continuousOn

/-- Additivity of vertical sine coefficients. -/
theorem vertSinCoeff_add {g₁ g₂ : ℝ → ℂ} (hg₁ : IntervalIntegrable g₁ volume (-1) 1)
    (hg₂ : IntervalIntegrable g₂ volume (-1) 1) (m : ℕ) :
    vertSinCoeff (g₁ + g₂) m = vertSinCoeff g₁ m + vertSinCoeff g₂ m := by
  have h1 : IntervalIntegrable (fun y ↦ (vertSinMode m y : ℂ) * g₁ y) volume (-1) 1 :=
    intervalIntegrable_real_mul (vertSinMode_contDiff m).continuous hg₁
  have h2 : IntervalIntegrable (fun y ↦ (vertSinMode m y : ℂ) * g₂ y) volume (-1) 1 :=
    intervalIntegrable_real_mul (vertSinMode_contDiff m).continuous hg₂
  simp only [vertSinCoeff_apply, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add h1 h2

/-- Scalar homogeneity of vertical sine coefficients. -/
theorem vertSinCoeff_smul (c : ℂ) (g : ℝ → ℂ) (m : ℕ) :
    vertSinCoeff (c • g) m = c * vertSinCoeff g m := by
  simp only [vertSinCoeff_apply, Pi.smul_apply, smul_eq_mul,
    show ∀ y : ℝ, (vertSinMode m y : ℂ) * (c * g y) = c * ((vertSinMode m y : ℂ) * g y) from
      fun _ ↦ by ring]
  exact intervalIntegral.integral_const_mul c _

/-- Additivity of vertical cosine coefficients. -/
theorem vertCosCoeff_add {g₁ g₂ : ℝ → ℂ} (hg₁ : IntervalIntegrable g₁ volume (-1) 1)
    (hg₂ : IntervalIntegrable g₂ volume (-1) 1) (m : ℕ) :
    vertCosCoeff (g₁ + g₂) m = vertCosCoeff g₁ m + vertCosCoeff g₂ m := by
  have h1 : IntervalIntegrable (fun y ↦ (vertCosMode m y : ℂ) * g₁ y) volume (-1) 1 :=
    intervalIntegrable_real_mul (vertCosMode_contDiff m).continuous hg₁
  have h2 : IntervalIntegrable (fun y ↦ (vertCosMode m y : ℂ) * g₂ y) volume (-1) 1 :=
    intervalIntegrable_real_mul (vertCosMode_contDiff m).continuous hg₂
  simp only [vertCosCoeff_apply, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add h1 h2

/-- Scalar homogeneity of vertical cosine coefficients. -/
theorem vertCosCoeff_smul (c : ℂ) (g : ℝ → ℂ) (m : ℕ) :
    vertCosCoeff (c • g) m = c * vertCosCoeff g m := by
  simp only [vertCosCoeff_apply, Pi.smul_apply, smul_eq_mul,
    show ∀ y : ℝ, (vertCosMode m y : ℂ) * (c * g y) = c * ((vertCosMode m y : ℂ) * g y) from
      fun _ ↦ by ring]
  exact intervalIntegral.integral_const_mul c _

/-- Integration by parts for $(m + 1)$-th vertical cosine coefficients without boundary conditions
on $g$, using the Dirichlet vanishing of `vertSinMode m` at $y = \pm 1$. -/
theorem vertCosCoeff_succ_eq {g g' : ℝ → ℂ} (hg' : ContinuousOn g' (Icc (-1) 1))
    (hderiv : ∀ y ∈ Icc (-1) 1, HasDerivAt g (g' y) y) (m : ℕ) :
    vertCosCoeff g (m + 1) =
      -((2 / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * vertSinCoeff g' m := by
  let c : ℝ := 2 / (((m : ℝ) + 1) * Real.pi)
  let v : ℝ → ℂ := fun y ↦ (c * vertSinMode m y : ℝ)
  let v' : ℝ → ℂ := fun y ↦ (vertCosMode (m + 1) y : ℝ)
  have hc_ne : ((m : ℝ) + 1) * Real.pi ≠ 0 := by positivity
  have hv_deriv : ∀ y ∈ uIcc (-1 : ℝ) 1, HasDerivAt v (v' y) y := fun y _ ↦ by
    have hr := (hasDerivAt_vertSinMode m y).const_mul c
    rw [show c * ((((m : ℝ) + 1) * Real.pi / 2) * vertCosMode (m + 1) y) =
      vertCosMode (m + 1) y by dsimp [c]; field_simp [hc_ne]] at hr
    exact hr.ofReal_comp
  have hg'_int : IntervalIntegrable g' volume (-1) 1 := by
    rw [← uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hg'
    exact hg'.intervalIntegrable
  have hv'_int : IntervalIntegrable v' volume (-1) 1 :=
    (Complex.continuous_ofReal.comp (vertCosMode_contDiff (m + 1)).continuous).intervalIntegrable
      (-1) 1
  have hu : ∀ y ∈ uIcc (-1 : ℝ) 1, HasDerivAt g (g' y) y := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hderiv
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv_deriv hg'_int hv'_int
  have hv1 : v 1 = 0 := by
    simp only [v, vertSinMode_one, mul_zero, Complex.ofReal_zero]
  have hvm1 : v (-1) = 0 := by
    simp only [v, vertSinMode_neg_one, mul_zero, Complex.ofReal_zero]
  rw [hv1, hvm1, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hlhs : ∫ y in (-1 : ℝ)..1, g y * v' y = vertCosCoeff g (m + 1) := by
    rw [vertCosCoeff_apply]
    refine intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
  have hrhs : ∫ y in (-1 : ℝ)..1, g' y * v y = (c : ℂ) * vertSinCoeff g' m := by
    rw [vertSinCoeff_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp [v]
    push_cast
    ring
  rw [hlhs, hrhs] at hibp
  simpa [c, neg_mul] using hibp

/-- Integration by parts for vertical sine coefficients when $g(\pm 1) = 0$. -/
theorem vertSinCoeff_eq_of_bdry_zero {g g' : ℝ → ℂ} (hg' : ContinuousOn g' (Icc (-1) 1))
    (hderiv : ∀ y ∈ Icc (-1) 1, HasDerivAt g (g' y) y) (hm1 : g (-1) = 0) (hp1 : g 1 = 0)
    (m : ℕ) :
    vertSinCoeff g m = ((2 / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * vertCosCoeff g' (m + 1) := by
  let c : ℝ := 2 / (((m : ℝ) + 1) * Real.pi)
  let v : ℝ → ℂ := fun y ↦ (-c * vertCosMode (m + 1) y : ℝ)
  let v' : ℝ → ℂ := fun y ↦ (vertSinMode m y : ℝ)
  have hc_ne : ((m : ℝ) + 1) * Real.pi ≠ 0 := by positivity
  have hv_deriv : ∀ y ∈ uIcc (-1 : ℝ) 1, HasDerivAt v (v' y) y := fun y _ ↦ by
    have hr := (hasDerivAt_vertCosMode_succ m y).const_mul (-c)
    rw [show -c * (-(((m : ℝ) + 1) * Real.pi / 2) * vertSinMode m y) =
      vertSinMode m y by dsimp [c]; field_simp [hc_ne]] at hr
    exact hr.ofReal_comp
  have hg'_int : IntervalIntegrable g' volume (-1) 1 := by
    rw [← uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hg'
    exact hg'.intervalIntegrable
  have hv'_int : IntervalIntegrable v' volume (-1) 1 :=
    (Complex.continuous_ofReal.comp (vertSinMode_contDiff m).continuous).intervalIntegrable (-1) 1
  have hu : ∀ y ∈ uIcc (-1 : ℝ) 1, HasDerivAt g (g' y) y := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hderiv
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv_deriv hg'_int hv'_int
  rw [hp1, hm1, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hlhs : ∫ y in (-1 : ℝ)..1, g y * v' y = vertSinCoeff g m := by
    rw [vertSinCoeff_apply]
    refine intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
  have hrhs : ∫ y in (-1 : ℝ)..1, g' y * v y = -(c : ℂ) * vertCosCoeff g' (m + 1) := by
    rw [vertCosCoeff_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp [v]
    push_cast
    ring
  rw [hlhs, hrhs] at hibp
  simpa [c, neg_mul, neg_neg] using hibp

/-! ### One-dimensional Parseval identities on `[-1, 1]` -/

private def intSplitEquiv : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℤ where
  toFun
    | .inl () => 0
    | .inr (.inl m) => (m : ℤ) + 1
    | .inr (.inr m) => -((m : ℤ) + 1)
  invFun
    | 0 => .inl ()
    | .ofNat (m + 1) => .inr (.inl m)
    | .negSucc m => .inr (.inr m)
  left_inv
    | .inl () => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl
  right_inv
    | 0 => rfl
    | .ofNat (_ + 1) => rfl
    | .negSucc _ => rfl

private def vertExt (g : ℝ → ℂ) (s : ℂ) (x : ℝ) : ℂ :=
  if x < 0 then s * g (-x - 1) else g (x - 1)

private theorem memLp_vertExt {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (-1) 1)) (s : ℂ) :
    MemLp (vertExt g s) 2 (volume.restrict (Ioc (-2) 2)) := by
  have hcomp : IsCompact (norm ∘ g '' Icc (-1 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hg.norm
  obtain ⟨C, hC⟩ := hcomp.bddAbove
  have hbound : ∀ x ∈ Ioc (-2 : ℝ) 2, ‖vertExt g s x‖ ≤ max (‖s‖ * C) C := by
    intro x hx
    dsimp only [vertExt]
    split_ifs with hx0
    · have hy : -x - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx0], by linarith [hx.1]⟩
      have hgy : ‖g (-x - 1)‖ ≤ C := hC ⟨-x - 1, hy, rfl⟩
      exact (norm_mul_le s _).trans ((mul_le_mul_of_nonneg_left hgy (norm_nonneg s)).trans
        (le_max_left _ _))
    · have hy : x - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [not_lt.1 hx0], by linarith [hx.2]⟩
      have hgy : ‖g (x - 1)‖ ≤ C := hC ⟨x - 1, hy, rfl⟩
      exact hgy.trans (le_max_right _ _)
  have hcontL : ContinuousOn (fun x : ℝ ↦ s * g (-x - 1)) (Icc (-2) 0) :=
    continuousOn_const.mul (hg.comp (Continuous.continuousOn (by fun_prop))
      fun x hx ↦ show -x - 1 ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hcontR : ContinuousOn (fun x : ℝ ↦ g (x - 1)) (Icc 0 2) :=
    hg.comp (Continuous.continuousOn (by fun_prop))
      fun x hx ↦ show x - 1 ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmeasL : AEStronglyMeasurable (fun x : ℝ ↦ s * g (-x - 1))
      ((volume.restrict (Ioc (-2) 2)).restrict (Iio 0)) := by
    rw [Measure.restrict_restrict measurableSet_Iio]
    have hsub : Iio (0 : ℝ) ∩ Ioc (-2) 2 ⊆ Icc (-2) 0 := fun x hx ↦ ⟨hx.2.1.le, hx.1.le⟩
    exact (hcontL.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hmeasR : AEStronglyMeasurable (fun x : ℝ ↦ g (x - 1))
      ((volume.restrict (Ioc (-2) 2)).restrict (Iio 0)ᶜ) := by
    rw [Measure.restrict_restrict measurableSet_Iio.compl]
    have hsub : (Iio (0 : ℝ))ᶜ ∩ Ioc (-2) 2 ⊆ Icc 0 2 :=
      fun x hx ↦ ⟨not_lt.1 hx.1, hx.2.2⟩
    exact (hcontR.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hmeas : AEStronglyMeasurable (vertExt g s) (volume.restrict (Ioc (-2) 2)) := by
    have hpw : vertExt g s = (Iio (0 : ℝ)).piecewise (fun x ↦ s * g (-x - 1)) (fun x ↦ g (x - 1)) :=
      funext fun x ↦ by simp [vertExt, Set.piecewise]
    rw [hpw]
    exact AEStronglyMeasurable.piecewise measurableSet_Iio.nullMeasurableSet hmeasL hmeasR
  exact MemLp.of_bound hmeas (max (‖s‖ * C) C)
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hbound x hx)

private theorem intervalIntegral_norm_sq_vertExt {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (-1) 1))
    {s : ℂ} (hs : ‖s‖ = 1) :
    ∫ x in (-2 : ℝ)..2, ‖vertExt g s x‖ ^ 2 = 2 * ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2 := by
  have hmem := memLp_vertExt hg s
  have hint2 : Integrable (fun x ↦ ‖vertExt g s x‖ ^ (2 : ℝ)) (volume.restrict (Ioc (-2) 2)) :=
    hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hint2' : Integrable (fun x ↦ ‖vertExt g s x‖ ^ 2) (volume.restrict (Ioc (-2) 2)) := by
    simpa using hint2
  have hint_tot : IntervalIntegrable (fun x ↦ ‖vertExt g s x‖ ^ 2) volume (-2) 2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 hint2'
  have hintL : IntervalIntegrable (fun x ↦ ‖vertExt g s x‖ ^ 2) volume (-2) 0 :=
    hint_tot.mono_set (uIcc_subset_uIcc_left (by norm_num))
  have hintR : IntervalIntegrable (fun x ↦ ‖vertExt g s x‖ ^ 2) volume 0 2 :=
    hint_tot.mono_set (uIcc_subset_uIcc_right (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR]
  have hI_L : ∫ x in (-2 : ℝ)..0, ‖vertExt g s x‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2 := by
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc (-2 : ℝ) 0 →
        ‖vertExt g s x‖ ^ 2 = ‖g (-x - 1)‖ ^ 2 := by
      have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := mem_ae_iff.2 (by simp)
      filter_upwards [hne0] with x hx0 hx
      rw [uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 0)] at hx
      have hxlt : x < 0 := lt_of_le_of_ne hx.2 hx0
      simp [vertExt, hxlt, hs]
    rw [intervalIntegral.integral_congr_ae hae]
    have hcomp : ∫ x in (-2 : ℝ)..0, ‖g (-x - 1)‖ ^ 2 =
        ∫ u in (-1 : ℝ)..1, ‖g (-u)‖ ^ 2 := by
      calc ∫ x in (-2 : ℝ)..0, ‖g (-x - 1)‖ ^ 2
          = ∫ x in (-2 : ℝ)..0, ‖g (-(x + 1))‖ ^ 2 :=
            intervalIntegral.integral_congr fun x _ ↦ by ring_nf
        _ = ∫ u in (-2 + 1 : ℝ)..(0 + 1), ‖g (-u)‖ ^ 2 :=
            intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ ‖g (-u)‖ ^ 2) 1
        _ = ∫ u in (-1 : ℝ)..1, ‖g (-u)‖ ^ 2 := by norm_num
    rw [hcomp, intervalIntegral.integral_comp_neg (f := fun y : ℝ ↦ ‖g y‖ ^ 2)]
    simp
  have hI_R : ∫ x in (0 : ℝ)..2, ‖vertExt g s x‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2 := by
    have heq : ∫ x in (0 : ℝ)..2, ‖vertExt g s x‖ ^ 2 = ∫ x in (0 : ℝ)..2, ‖g (x - 1)‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
      simp [vertExt, not_lt.2 hx.1]
    rw [heq, intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ ‖g y‖ ^ 2) 1]
    norm_num
  rw [hI_L, hI_R, two_mul]

private theorem fourierCoeffOn_vertExt {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (-1) 1)) (s : ℂ)
    (n : ℤ) :
    AddCircle.fourierCoeffOn (by norm_num : (-2 : ℝ) < 2) (vertExt g s) n =
      (1 / 4 : ℂ) * ∫ y in (-1 : ℝ)..1,
        (Complex.exp (-Complex.I * (((n : ℝ) * Real.pi * (y + 1) / 2 : ℝ) : ℂ)) +
          s * Complex.exp (Complex.I * (((n : ℝ) * Real.pi * (y + 1) / 2 : ℝ) : ℂ))) *
          g y := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  have hf_int : IntervalIntegrable
      (fun x : ℝ ↦ AddCircle.fourier (-n) ((x : ℝ) : AddCircle ((2 : ℝ) - (-2))) • vertExt g s x)
      volume (-2) 2 := by
    have hmem := memLp_vertExt hg s
    have hv_int0 : Integrable (vertExt g s) (volume.restrict (Ioc (-2) 2)) :=
      hmem.integrable one_le_two
    have hv_int : IntervalIntegrable (vertExt g s) volume (-2) 2 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 hv_int0
    exact hv_int.fourier_smul ((2 : ℝ) - (-2)) (-n)
  have hL : IntervalIntegrable
      (fun x : ℝ ↦ AddCircle.fourier (-n) ((x : ℝ) : AddCircle ((2 : ℝ) - (-2))) • vertExt g s x)
      volume (-2) 0 :=
    hf_int.mono_set (uIcc_subset_uIcc_left (by norm_num))
  have hR : IntervalIntegrable
      (fun x : ℝ ↦ AddCircle.fourier (-n) ((x : ℝ) : AddCircle ((2 : ℝ) - (-2))) • vertExt g s x)
      volume 0 2 :=
    hf_int.mono_set (uIcc_subset_uIcc_right (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals hL hR]
  have hfourier : ∀ x : ℝ, AddCircle.fourier (-n) ((x : ℝ) : AddCircle ((2 : ℝ) - (-2))) =
      Complex.exp (-Complex.I * (((n : ℝ) * Real.pi * x / 2 : ℝ) : ℂ)) := fun x ↦ by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    ring
  have hI_L : ∫ x in (-2 : ℝ)..0,
        AddCircle.fourier (-n) ((x : ℝ) : AddCircle ((2 : ℝ) - (-2))) • vertExt g s x =
      ∫ y in (-1 : ℝ)..1,
        s * Complex.exp (Complex.I * (((n : ℝ) * Real.pi * (y + 1) / 2 : ℝ) : ℂ)) * g y := by
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc (-2 : ℝ) 0 →
        AddCircle.fourier (-n) ((x : ℝ) : AddCircle ((2 : ℝ) - (-2))) • vertExt g s x =
          s * Complex.exp (-Complex.I * (((n : ℝ) * Real.pi * x / 2 : ℝ) : ℂ)) * g (-x - 1) := by
      have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := mem_ae_iff.2 (by simp)
      filter_upwards [hne0] with x hx0 hx
      rw [uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 0)] at hx
      have hxlt : x < 0 := lt_of_le_of_ne hx.2 hx0
      rw [smul_eq_mul, hfourier, vertExt]
      split_ifs
      ring
    rw [intervalIntegral.integral_congr_ae hae]
    have hcomp : ∫ x in (-2 : ℝ)..0,
          s * Complex.exp (-Complex.I * (((n : ℝ) * Real.pi * x / 2 : ℝ) : ℂ)) * g (-x - 1) =
        ∫ u in (-1 : ℝ)..1,
          s * Complex.exp (Complex.I * (((n : ℝ) * Real.pi * (-u + 1) / 2 : ℝ) : ℂ)) *
            g (-u) := by
      calc ∫ x in (-2 : ℝ)..0,
            s * Complex.exp (-Complex.I * (((n : ℝ) * Real.pi * x / 2 : ℝ) : ℂ)) * g (-x - 1)
          = ∫ x in (-2 : ℝ)..0,
              s * Complex.exp (Complex.I * (((n : ℝ) * Real.pi * (-(x + 1) + 1) / 2 : ℝ) : ℂ)) *
                g (-(x + 1)) := by
            refine intervalIntegral.integral_congr fun x _ ↦ ?_
            congr 2
            · congr 1; push_cast; ring
            · ring
        _ = ∫ u in (-2 + 1 : ℝ)..(0 + 1),
              s * Complex.exp (Complex.I * (((n : ℝ) * Real.pi * (-u + 1) / 2 : ℝ) : ℂ)) *
                g (-u) :=
            intervalIntegral.integral_comp_add_right
              (fun u : ℝ ↦
                s * Complex.exp (Complex.I * (((n : ℝ) * Real.pi * (-u + 1) / 2 : ℝ) : ℂ)) *
                  g (-u)) 1
        _ = ∫ u in (-1 : ℝ)..1,
              s * Complex.exp (Complex.I * (((n : ℝ) * Real.pi * (-u + 1) / 2 : ℝ) : ℂ)) *
                g (-u) := by norm_num
    rw [hcomp, intervalIntegral.integral_comp_neg
      (f := fun y : ℝ ↦
        s * Complex.exp (Complex.I * (((n : ℝ) * Real.pi * (y + 1) / 2 : ℝ) : ℂ)) * g y)]
    norm_num
  have hI_R : ∫ x in (0 : ℝ)..2,
        AddCircle.fourier (-n) ((x : ℝ) : AddCircle ((2 : ℝ) - (-2))) • vertExt g s x =
      ∫ y in (-1 : ℝ)..1,
        Complex.exp (-Complex.I * (((n : ℝ) * Real.pi * (y + 1) / 2 : ℝ) : ℂ)) * g y := by
    have heq : ∫ x in (0 : ℝ)..2,
          AddCircle.fourier (-n) ((x : ℝ) : AddCircle ((2 : ℝ) - (-2))) • vertExt g s x =
        ∫ x in (0 : ℝ)..2,
          Complex.exp (-Complex.I * (((n : ℝ) * Real.pi * x / 2 : ℝ) : ℂ)) * g (x - 1) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
      rw [smul_eq_mul, hfourier, vertExt]
      split_ifs with hlt
      · exact absurd hlt (not_lt.2 hx.1)
      · rfl
    rw [heq]
    have h0 := intervalIntegral.integral_comp_sub_right
      (fun y : ℝ ↦
        Complex.exp (-Complex.I * (((n : ℝ) * Real.pi * (y + 1) / 2 : ℝ) : ℂ)) * g y)
      1 (a := (0 : ℝ)) (b := 2)
    norm_num at h0
    simpa [show ∀ y : ℝ, (y - 1) + 1 = y from fun _ ↦ by ring] using h0
  rw [hI_L, hI_R]
  have hint1 : IntervalIntegrable (fun y : ℝ ↦
      s * Complex.exp (Complex.I * (((n : ℝ) * Real.pi * (y + 1) / 2 : ℝ) : ℂ)) * g y)
      volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    refine (ContinuousOn.mul (continuousOn_const.mul ?_) hg).integrableOn_Icc
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_id.add
        continuous_const)).div_const 2)))).continuousOn
  have hint2 : IntervalIntegrable (fun y : ℝ ↦
      Complex.exp (-Complex.I * (((n : ℝ) * Real.pi * (y + 1) / 2 : ℝ) : ℂ)) * g y)
      volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    refine (ContinuousOn.mul ?_ hg).integrableOn_Icc
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_id.add
        continuous_const)).div_const 2)))).continuousOn
  rw [← intervalIntegral.integral_add hint1 hint2, real_smul]
  rw [show (1 / (2 - (-2 : ℝ)) : ℝ) = (1 / 4 : ℝ) by norm_num]
  push_cast
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  ring

private theorem fourierCoeffOn_vertExt_neg {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (-1) 1))
    (n : ℤ) :
    AddCircle.fourierCoeffOn (by norm_num : (-2 : ℝ) < 2) (vertExt g (-1)) n =
      (-Complex.I / 2) *
        ∫ y in (-1 : ℝ)..1, (Real.sin ((n : ℝ) * Real.pi * (y + 1) / 2) : ℂ) * g y := by
  rw [fourierCoeffOn_vertExt hg (-1) n, ← intervalIntegral.integral_const_mul (1 / 4 : ℂ),
    ← intervalIntegral.integral_const_mul (-Complex.I / 2)]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  set θ : ℝ := (n : ℝ) * Real.pi * (y + 1) / 2
  have h1 : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp
    ring
  have h2 : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    simp
  rw [h1, h2]
  ring

private theorem fourierCoeffOn_vertExt_pos {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (-1) 1))
    (n : ℤ) :
    AddCircle.fourierCoeffOn (by norm_num : (-2 : ℝ) < 2) (vertExt g 1) n =
      (1 / 2 : ℂ) *
        ∫ y in (-1 : ℝ)..1, (Real.cos ((n : ℝ) * Real.pi * (y + 1) / 2) : ℂ) * g y := by
  rw [fourierCoeffOn_vertExt hg 1 n, ← intervalIntegral.integral_const_mul (1 / 4 : ℂ),
    ← intervalIntegral.integral_const_mul (1 / 2 : ℂ)]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  set θ : ℝ := (n : ℝ) * Real.pi * (y + 1) / 2
  have h1 : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp
    ring
  have h2 : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    simp
  rw [h1, h2]
  ring

private theorem intSplitEquiv_inl (x : Unit) : intSplitEquiv (.inl x) = 0 := by
  cases x; rfl

private theorem intSplitEquiv_inr_inl (m : ℕ) :
    intSplitEquiv (.inr (.inl m)) = (m : ℤ) + 1 := rfl

private theorem intSplitEquiv_inr_inr (m : ℕ) :
    intSplitEquiv (.inr (.inr m)) = -((m : ℤ) + 1) := rfl

private theorem hasSum_int_split {f : ℤ → ℝ} {S : ℝ} (h : HasSum f S) :
    Summable (fun m : ℕ ↦ f ((m : ℤ) + 1)) ∧
      Summable (fun m : ℕ ↦ f (-((m : ℤ) + 1))) ∧
      S = f 0 + (∑' m : ℕ, f ((m : ℤ) + 1) + ∑' m : ℕ, f (-((m : ℤ) + 1))) := by
  have hsum1 : Summable (fun m : ℕ ↦ f ((m : ℤ) + 1)) :=
    h.summable.comp_injective fun _ _ h' ↦ by omega
  have hsum2 : Summable (fun m : ℕ ↦ f (-((m : ℤ) + 1))) :=
    h.summable.comp_injective fun _ _ h' ↦ by omega
  have heq : HasSum (fun x : Unit ⊕ (ℕ ⊕ ℕ) ↦ f (intSplitEquiv x)) S :=
    (Equiv.hasSum_iff intSplitEquiv).2 h
  have hsumR1 : Summable (fun m : ℕ ↦ f (intSplitEquiv (.inr (.inl m)))) := by
    simpa only [intSplitEquiv_inr_inl] using hsum1
  have hsumR2 : Summable (fun m : ℕ ↦ f (intSplitEquiv (.inr (.inr m)))) := by
    simpa only [intSplitEquiv_inr_inr] using hsum2
  have hsumR : Summable (fun x : ℕ ⊕ ℕ ↦ f (intSplitEquiv (.inr x))) :=
    Summable.sum _ hsumR1 hsumR2
  have hsumL : Summable (fun x : Unit ↦ f (intSplitEquiv (.inl x))) :=
    Summable.of_finite
  have htsum1 : ∑' x : Unit ⊕ (ℕ ⊕ ℕ), f (intSplitEquiv x) =
      (∑' x : Unit, f (intSplitEquiv (.inl x))) +
        ∑' x : ℕ ⊕ ℕ, f (intSplitEquiv (.inr x)) :=
    Summable.tsum_sum hsumL hsumR
  have htsum2 : ∑' x : ℕ ⊕ ℕ, f (intSplitEquiv (.inr x)) =
      (∑' m : ℕ, f (intSplitEquiv (.inr (.inl m)))) +
        ∑' m : ℕ, f (intSplitEquiv (.inr (.inr m))) :=
    Summable.tsum_sum hsumR1 hsumR2
  have htsum0 : ∑' x : Unit, f (intSplitEquiv (.inl x)) = f 0 := by
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    simp [intSplitEquiv_inl]
  refine ⟨hsum1, hsum2, ?_⟩
  rw [← heq.tsum_eq, htsum1, htsum0, htsum2]
  simp only [intSplitEquiv_inr_inl, intSplitEquiv_inr_inr]

/-- One-dimensional Parseval identity on $[-1, 1]$ for the vertical sine basis. -/
theorem parseval_vertSin {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (-1) 1)) :
    Summable (fun m : ℕ ↦ ‖vertSinCoeff g m‖ ^ 2) ∧
      ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2 = ∑' m : ℕ, ‖vertSinCoeff g m‖ ^ 2 := by
  have h4 : (-2 : ℝ) < 2 := by norm_num
  have hs := AddCircle.hasSum_sq_fourierCoeffOn h4 (memLp_vertExt hg (-1))
  rw [intervalIntegral_norm_sq_vertExt hg (by norm_num : ‖(-1 : ℂ)‖ = 1)] at hs
  have hscal : (2 - (-2 : ℝ))⁻¹ • (2 * ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2) =
      (1 / 2 : ℝ) * ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2 := by
    rw [smul_eq_mul]; ring
  rw [hscal] at hs
  obtain ⟨hsum_pos, _, htsum⟩ := hasSum_int_split hs
  have h0 : ‖AddCircle.fourierCoeffOn h4 (vertExt g (-1)) 0‖ ^ 2 = 0 := by
    rw [fourierCoeffOn_vertExt_neg hg 0]
    simp
  have hnorm_I2 : ‖(-Complex.I / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by
    rw [div_eq_mul_inv, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_inv,
      Complex.norm_ofNat]
    norm_num
  have hpos : ∀ m : ℕ,
      ‖AddCircle.fourierCoeffOn h4 (vertExt g (-1)) ((m : ℤ) + 1)‖ ^ 2 =
        (1 / 4 : ℝ) * ‖vertSinCoeff g m‖ ^ 2 := fun m ↦ by
    rw [fourierCoeffOn_vertExt_neg hg ((m : ℤ) + 1)]
    have heq : ∫ y in (-1 : ℝ)..1,
        (Real.sin ((((m : ℤ) + 1 : ℤ) : ℝ) * Real.pi * (y + 1) / 2) : ℂ) * g y =
        vertSinCoeff g m := by
      rw [vertSinCoeff_apply]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp [vertSinMode_apply]
    rw [heq, norm_mul, mul_pow, hnorm_I2]
  have hneg : ∀ m : ℕ,
      ‖AddCircle.fourierCoeffOn h4 (vertExt g (-1)) (-((m : ℤ) + 1))‖ ^ 2 =
        (1 / 4 : ℝ) * ‖vertSinCoeff g m‖ ^ 2 := fun m ↦ by
    rw [fourierCoeffOn_vertExt_neg hg (-((m : ℤ) + 1))]
    have heq : ∫ y in (-1 : ℝ)..1,
        (Real.sin (((-((m : ℤ) + 1) : ℤ) : ℝ) * Real.pi * (y + 1) / 2) : ℂ) * g y =
        -vertSinCoeff g m := by
      rw [vertSinCoeff_apply, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have harg : (((-((m : ℤ) + 1) : ℤ) : ℝ) * Real.pi * (y + 1) / 2) =
          -(((m : ℝ) + 1) * Real.pi * (y + 1) / 2) := by push_cast; ring
      rw [harg, Real.sin_neg]
      simp [vertSinMode_apply]
    rw [heq, mul_neg, norm_neg, norm_mul, mul_pow, hnorm_I2]
  simp_rw [h0, hpos, hneg] at hsum_pos htsum
  have hsum_sin : Summable (fun m : ℕ ↦ ‖vertSinCoeff g m‖ ^ 2) := by
    have h := hsum_pos.mul_left (4 : ℝ)
    simpa [mul_assoc] using h
  refine ⟨hsum_sin, ?_⟩
  rw [tsum_mul_left] at htsum
  linarith

/-- One-dimensional Parseval identity on $[-1, 1]$ for the vertical cosine basis. -/
theorem parseval_vertCos {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (-1) 1)) :
    Summable (fun m : ℕ ↦ ‖vertCosCoeff g (m + 1)‖ ^ 2) ∧
      ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2 =
        (1 / 2 : ℝ) * ‖vertCosCoeff g 0‖ ^ 2 + ∑' m : ℕ, ‖vertCosCoeff g (m + 1)‖ ^ 2 := by
  have h4 : (-2 : ℝ) < 2 := by norm_num
  have hs := AddCircle.hasSum_sq_fourierCoeffOn h4 (memLp_vertExt hg 1)
  rw [intervalIntegral_norm_sq_vertExt hg (by norm_num : ‖(1 : ℂ)‖ = 1)] at hs
  have hscal : (2 - (-2 : ℝ))⁻¹ • (2 * ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2) =
      (1 / 2 : ℝ) * ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2 := by
    rw [smul_eq_mul]; ring
  rw [hscal] at hs
  obtain ⟨hsum_pos, _, htsum⟩ := hasSum_int_split hs
  have hnorm_half : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
  have h0 : ‖AddCircle.fourierCoeffOn h4 (vertExt g 1) 0‖ ^ 2 =
      (1 / 4 : ℝ) * ‖vertCosCoeff g 0‖ ^ 2 := by
    rw [fourierCoeffOn_vertExt_pos hg 0]
    have heq : ∫ y in (-1 : ℝ)..1,
        (Real.cos (((0 : ℤ) : ℝ) * Real.pi * (y + 1) / 2) : ℂ) * g y = vertCosCoeff g 0 := by
      rw [vertCosCoeff_apply]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp [vertCosMode_apply]
    rw [heq, norm_mul, mul_pow, hnorm_half]
  have hpos : ∀ m : ℕ,
      ‖AddCircle.fourierCoeffOn h4 (vertExt g 1) ((m : ℤ) + 1)‖ ^ 2 =
        (1 / 4 : ℝ) * ‖vertCosCoeff g (m + 1)‖ ^ 2 := fun m ↦ by
    rw [fourierCoeffOn_vertExt_pos hg ((m : ℤ) + 1)]
    have heq : ∫ y in (-1 : ℝ)..1,
        (Real.cos ((((m : ℤ) + 1 : ℤ) : ℝ) * Real.pi * (y + 1) / 2) : ℂ) * g y =
        vertCosCoeff g (m + 1) := by
      rw [vertCosCoeff_apply]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp [vertCosMode_apply]
    rw [heq, norm_mul, mul_pow, hnorm_half]
  have hneg : ∀ m : ℕ,
      ‖AddCircle.fourierCoeffOn h4 (vertExt g 1) (-((m : ℤ) + 1))‖ ^ 2 =
        (1 / 4 : ℝ) * ‖vertCosCoeff g (m + 1)‖ ^ 2 := fun m ↦ by
    rw [fourierCoeffOn_vertExt_pos hg (-((m : ℤ) + 1))]
    have heq : ∫ y in (-1 : ℝ)..1,
        (Real.cos (((-((m : ℤ) + 1) : ℤ) : ℝ) * Real.pi * (y + 1) / 2) : ℂ) * g y =
        vertCosCoeff g (m + 1) := by
      rw [vertCosCoeff_apply]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have harg : (((-((m : ℤ) + 1) : ℤ) : ℝ) * Real.pi * (y + 1) / 2) =
          -(((m + 1 : ℕ) : ℝ) * Real.pi * (y + 1) / 2) := by push_cast; ring
      rw [harg, Real.cos_neg]
      simp [vertCosMode_apply]
    rw [heq, norm_mul, mul_pow, hnorm_half]
  simp_rw [h0, hpos, hneg] at hsum_pos htsum
  have hsum_cos : Summable (fun m : ℕ ↦ ‖vertCosCoeff g (m + 1)‖ ^ 2) := by
    have h := hsum_pos.mul_left (4 : ℝ)
    simpa [mul_assoc] using h
  refine ⟨hsum_cos, ?_⟩
  rw [tsum_mul_left] at htsum
  linarith

/-! ### High-frequency spectral tail bounds -/

private theorem tsum_nat_shift_le {f : ℕ → ℝ} (hf_sum : Summable f) (hf_nn : ∀ n, 0 ≤ f n)
    (M : ℕ) :
    ∑' m : ℕ, f (m + M) ≤ ∑' n : ℕ, f n := by
  have hsplit := hf_sum.sum_add_tsum_nat_add M
  have hshift : (∑' m : ℕ, f (m + M)) = ∑' m : ℕ, f (M + m) := by
    refine tsum_congr fun m ↦ by rw [add_comm]
  rw [hshift]
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range M, f i := Finset.sum_nonneg fun i _ ↦ hf_nn i
  linarith

/-- Spectral tail estimate for vertical cosine coefficients of an $H^1([-1, 1])$ function. -/
theorem vertCos_tail_le {g g' : ℝ → ℂ} (hg' : ContinuousOn g' (Icc (-1) 1))
    (hderiv : ∀ y ∈ Icc (-1) 1, HasDerivAt g (g' y) y) (M : ℕ) :
    ∑' m : ℕ, ‖vertCosCoeff g (m + M + 1)‖ ^ 2 ≤
      (2 / (((M : ℝ) + 1) * Real.pi)) ^ 2 * ∫ y in (-1 : ℝ)..1, ‖g' y‖ ^ 2 := by
  obtain ⟨hsum_sin, hparseval⟩ := parseval_vertSin hg'
  have hbound : ∀ m : ℕ,
      ‖vertCosCoeff g (m + M + 1)‖ ^ 2 ≤
        (2 / (((M : ℝ) + 1) * Real.pi)) ^ 2 * ‖vertSinCoeff g' (m + M)‖ ^ 2 := fun m ↦ by
    rw [show m + M + 1 = (m + M) + 1 by ring, vertCosCoeff_succ_eq hg' hderiv (m + M),
      norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    have hdiv : 2 / ((((m + M : ℕ) : ℝ) + 1) * Real.pi) ≤ 2 / (((M : ℝ) + 1) * Real.pi) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      refine mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le
      push_cast
      linarith
    have hsq : (2 / ((((m + M : ℕ) : ℝ) + 1) * Real.pi)) ^ 2 ≤
        (2 / (((M : ℝ) + 1) * Real.pi)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hsum_tail : Summable (fun m : ℕ ↦ ‖vertSinCoeff g' (m + M)‖ ^ 2) :=
    hsum_sin.comp_injective fun _ _ h ↦ by omega
  have hsum_lhs : Summable (fun m : ℕ ↦ ‖vertCosCoeff g (m + M + 1)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbound
      (hsum_tail.mul_left ((2 / (((M : ℝ) + 1) * Real.pi)) ^ 2))
  have hle1 : ∑' m : ℕ, ‖vertCosCoeff g (m + M + 1)‖ ^ 2 ≤
      ∑' m : ℕ, (2 / (((M : ℝ) + 1) * Real.pi)) ^ 2 * ‖vertSinCoeff g' (m + M)‖ ^ 2 :=
    hsum_lhs.tsum_le_tsum hbound (hsum_tail.mul_left _)
  rw [tsum_mul_left] at hle1
  have hle2 := tsum_nat_shift_le hsum_sin (fun _ ↦ sq_nonneg _) M
  rw [← hparseval] at hle2
  exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (sq_nonneg _))

/-- Spectral tail estimate for vertical sine coefficients of an $H^1_0([-1, 1])$ function. -/
theorem vertSin_tail_le {g g' : ℝ → ℂ} (hg' : ContinuousOn g' (Icc (-1) 1))
    (hderiv : ∀ y ∈ Icc (-1) 1, HasDerivAt g (g' y) y) (hm1 : g (-1) = 0) (hp1 : g 1 = 0)
    (M : ℕ) :
    ∑' m : ℕ, ‖vertSinCoeff g (m + M)‖ ^ 2 ≤
      (2 / (((M : ℝ) + 1) * Real.pi)) ^ 2 * ∫ y in (-1 : ℝ)..1, ‖g' y‖ ^ 2 := by
  obtain ⟨hsum_cos, hparseval⟩ := parseval_vertCos hg'
  have hbound : ∀ m : ℕ,
      ‖vertSinCoeff g (m + M)‖ ^ 2 ≤
        (2 / (((M : ℝ) + 1) * Real.pi)) ^ 2 * ‖vertCosCoeff g' (m + M + 1)‖ ^ 2 := fun m ↦ by
    rw [vertSinCoeff_eq_of_bdry_zero hg' hderiv hm1 hp1 (m + M),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    have hdiv : 2 / ((((m + M : ℕ) : ℝ) + 1) * Real.pi) ≤ 2 / (((M : ℝ) + 1) * Real.pi) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      refine mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le
      push_cast
      linarith
    have hsq : (2 / ((((m + M : ℕ) : ℝ) + 1) * Real.pi)) ^ 2 ≤
        (2 / (((M : ℝ) + 1) * Real.pi)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hsum_tail : Summable (fun m : ℕ ↦ ‖vertCosCoeff g' (m + M + 1)‖ ^ 2) := by
    have h : (fun m : ℕ ↦ ‖vertCosCoeff g' (m + M + 1)‖ ^ 2) =
        fun m : ℕ ↦ ‖vertCosCoeff g' ((m + M) + 1)‖ ^ 2 := rfl
    rw [h]
    exact hsum_cos.comp_injective fun _ _ h' ↦ by omega
  have hsum_lhs : Summable (fun m : ℕ ↦ ‖vertSinCoeff g (m + M)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbound
      (hsum_tail.mul_left ((2 / (((M : ℝ) + 1) * Real.pi)) ^ 2))
  have hle1 : ∑' m : ℕ, ‖vertSinCoeff g (m + M)‖ ^ 2 ≤
      ∑' m : ℕ, (2 / (((M : ℝ) + 1) * Real.pi)) ^ 2 * ‖vertCosCoeff g' (m + M + 1)‖ ^ 2 :=
    hsum_lhs.tsum_le_tsum hbound (hsum_tail.mul_left _)
  rw [tsum_mul_left] at hle1
  have hle2 : ∑' m : ℕ, ‖vertCosCoeff g' (m + M + 1)‖ ^ 2 ≤
      ∑' k : ℕ, ‖vertCosCoeff g' (k + 1)‖ ^ 2 :=
    tsum_nat_shift_le hsum_cos (fun _ ↦ sq_nonneg _) M
  have hle3 : ∑' k : ℕ, ‖vertCosCoeff g' (k + 1)‖ ^ 2 ≤ ∫ y in (-1 : ℝ)..1, ‖g' y‖ ^ 2 := by
    have h0 : 0 ≤ (1 / 2 : ℝ) * ‖vertCosCoeff g' 0‖ ^ 2 := by positivity
    linarith
  exact hle1.trans (mul_le_mul_of_nonneg_left (hle2.trans hle3) (sq_nonneg _))

/-! ### Symmetric smooth vertical cutoff -/

/-- Symmetric smooth vertical cutoff equal to $1$ on $[-(1 - \delta), 1 - \delta]$ and $0$
for $|y| \ge 1 - \delta / 2$. -/
def vertCutoff (δ y : ℝ) : ℝ :=
  Real.smoothTransition ((1 - y) / (δ / 2) - 1) *
    Real.smoothTransition ((1 + y) / (δ / 2) - 1)

theorem vertCutoff_def :
    vertCutoff = fun δ y ↦
      Real.smoothTransition ((1 - y) / (δ / 2) - 1) *
        Real.smoothTransition ((1 + y) / (δ / 2) - 1) := by
  unfold vertCutoff; rfl

@[simp, grind =]
theorem vertCutoff_apply (δ y : ℝ) :
    vertCutoff δ y =
      Real.smoothTransition ((1 - y) / (δ / 2) - 1) *
        Real.smoothTransition ((1 + y) / (δ / 2) - 1) := by
  unfold vertCutoff; rfl

/-- Smoothness (`C^∞`) of the vertical cutoff `vertCutoff δ`. -/
theorem vertCutoff_contDiff (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (vertCutoff δ) := by
  rw [vertCutoff_def]
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ (1 - y) / (δ / 2) - 1) :=
    ((contDiff_const.sub contDiff_id).div_const (δ / 2)).sub contDiff_const
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ (1 + y) / (δ / 2) - 1) :=
    ((contDiff_const.add contDiff_id).div_const (δ / 2)).sub contDiff_const
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

/-- The vertical cutoff takes values in $[0, 1]$. -/
theorem vertCutoff_mem_Icc (δ y : ℝ) : 0 ≤ vertCutoff δ y ∧ vertCutoff δ y ≤ 1 := by
  rw [vertCutoff_apply]
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  calc
    Real.smoothTransition ((1 - y) / (δ / 2) - 1) *
        Real.smoothTransition ((1 + y) / (δ / 2) - 1)
        ≤ 1 * Real.smoothTransition ((1 + y) / (δ / 2) - 1) :=
          mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
            (Real.smoothTransition.nonneg _)
    _ ≤ 1 := by simpa using Real.smoothTransition.le_one ((1 + y) / (δ / 2) - 1)

/-- The vertical cutoff equals $1$ on $|y| \le 1 - \delta$ whenever $0 < \delta$. -/
theorem vertCutoff_one_of_abs_le {δ y : ℝ} (hδ : 0 < δ) (hy : |y| ≤ 1 - δ) :
    vertCutoff δ y = 1 := by
  have hy_pair := abs_le.1 hy
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have h1 : 1 ≤ (1 - y) / (δ / 2) - 1 := by
    rw [le_sub_iff_add_le, show (1 : ℝ) + 1 = 2 by norm_num, le_div_iff₀ hδ2]
    linarith [hy_pair.2]
  have h2 : 1 ≤ (1 + y) / (δ / 2) - 1 := by
    rw [le_sub_iff_add_le, show (1 : ℝ) + 1 = 2 by norm_num, le_div_iff₀ hδ2]
    linarith [hy_pair.1]
  rw [vertCutoff_apply, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2, mul_one]

/-- The vertical cutoff vanishes on $1 - \delta / 2 \le |y|$ whenever $0 < \delta$. -/
theorem vertCutoff_zero_of_abs_ge {δ y : ℝ} (hδ : 0 < δ) (hy : 1 - δ / 2 ≤ |y|) :
    vertCutoff δ y = 0 := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  rw [vertCutoff_apply]
  rcases le_abs.1 hy with hy_pos | hy_neg
  · have h1 : (1 - y) / (δ / 2) - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hδ2]
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]
  · have h2 : (1 + y) / (δ / 2) - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hδ2]
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

/-- Uniform derivative bound `|deriv (vertCutoff δ) y| ≤ C_cut / δ` for `δ ∈ (0, 1/2)`. -/
theorem exists_bound_deriv_vertCutoff :
    ∃ C_cut : ℝ, 0 < C_cut ∧ ∀ δ ∈ Ioo (0 : ℝ) (1 / 2 : ℝ),
      ∀ y : ℝ, |deriv (vertCutoff δ) y| ≤ C_cut / δ := by
  have hcont_d : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  have hcomp : IsCompact ((fun x ↦ |deriv Real.smoothTransition x|) '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn hcont_d.abs.continuousOn
  obtain ⟨M₀, hM₀⟩ := hcomp.bddAbove
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_ge : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M := fun x ↦ by
    by_cases hx0 : x < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds hx0) fun z hz ↦
          Real.smoothTransition.zero_of_nonpos hz.le
      rw [hev.deriv_eq]
      simp [hM_pos.le]
    · by_cases hx1 : 1 < x
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] 1 :=
          Filter.eventually_of_mem (Ioi_mem_nhds hx1) fun z hz ↦
            Real.smoothTransition.one_of_one_le hz.le
        rw [hev.deriv_eq]
        simp [hM_pos.le]
      · exact (hM₀ ⟨x, ⟨not_lt.1 hx0, not_lt.1 hx1⟩, rfl⟩).trans (le_max_left _ _)
  refine ⟨4 * M, by positivity, fun δ hδ y ↦ ?_⟩
  have hδpos : 0 < δ := hδ.1
  have hdiff_st : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by decide)
  have hu1_raw :=
    (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).div_const (δ / 2)).sub_const 1
  rw [show (0 - 1) / (δ / 2) = -(2 / δ) by field_simp [hδpos.ne']; ring] at hu1_raw
  have hu2_raw :=
    (((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).div_const (δ / 2)).sub_const 1
  rw [show (0 + 1) / (δ / 2) = 2 / δ by field_simp [hδpos.ne']; ring] at hu2_raw
  have hc1 := (hdiff_st ((1 - y) / (δ / 2) - 1)).hasDerivAt.comp y hu1_raw
  have hc2 := (hdiff_st ((1 + y) / (δ / 2) - 1)).hasDerivAt.comp y hu2_raw
  have hprod_raw := hc1.mul hc2
  have hprod : HasDerivAt (vertCutoff δ)
      ((deriv Real.smoothTransition ((1 - y) / (δ / 2) - 1) * (-(2 / δ))) *
          Real.smoothTransition ((1 + y) / (δ / 2) - 1) +
        Real.smoothTransition ((1 - y) / (δ / 2) - 1) *
          (deriv Real.smoothTransition ((1 + y) / (δ / 2) - 1) * (2 / δ))) y := by
    rw [vertCutoff_def]
    exact hprod_raw
  rw [hprod.deriv]
  have ha1 : |Real.smoothTransition ((1 + y) / (δ / 2) - 1)| ≤ 1 :=
    abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg ((1 + y) / (δ / 2) - 1)],
      Real.smoothTransition.le_one _⟩
  have ha2 : |Real.smoothTransition ((1 - y) / (δ / 2) - 1)| ≤ 1 :=
    abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg ((1 - y) / (δ / 2) - 1)],
      Real.smoothTransition.le_one _⟩
  have h2δ : |-(2 / δ)| = 2 / δ := by rw [abs_neg, abs_of_pos (by positivity)]
  have h2δ' : |2 / δ| = 2 / δ := abs_of_pos (by positivity)
  have ht1 :
      |deriv Real.smoothTransition ((1 - y) / (δ / 2) - 1) * (-(2 / δ)) *
        Real.smoothTransition ((1 + y) / (δ / 2) - 1)| ≤ M * (2 / δ) := by
    rw [abs_mul, abs_mul, h2δ]
    calc
      |deriv Real.smoothTransition ((1 - y) / (δ / 2) - 1)| * (2 / δ) *
          |Real.smoothTransition ((1 + y) / (δ / 2) - 1)|
          ≤ M * (2 / δ) * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (hM_ge _) (by positivity))
              ha1 (abs_nonneg _) (by positivity)
      _ = M * (2 / δ) := mul_one _
  have ht2 :
      |Real.smoothTransition ((1 - y) / (δ / 2) - 1) *
        (deriv Real.smoothTransition ((1 + y) / (δ / 2) - 1) * (2 / δ))| ≤ M * (2 / δ) := by
    rw [abs_mul, abs_mul, h2δ']
    calc
      |Real.smoothTransition ((1 - y) / (δ / 2) - 1)| *
          (|deriv Real.smoothTransition ((1 + y) / (δ / 2) - 1)| * (2 / δ))
          ≤ 1 * (M * (2 / δ)) := by
            refine mul_le_mul ha2 (mul_le_mul_of_nonneg_right (hM_ge _) (by positivity))
              (by positivity) zero_le_one
      _ = M * (2 / δ) := one_mul _
  calc
    |(deriv Real.smoothTransition ((1 - y) / (δ / 2) - 1) * (-(2 / δ))) *
        Real.smoothTransition ((1 + y) / (δ / 2) - 1) +
      Real.smoothTransition ((1 - y) / (δ / 2) - 1) *
        (deriv Real.smoothTransition ((1 + y) / (δ / 2) - 1) * (2 / δ))|
        ≤ |deriv Real.smoothTransition ((1 - y) / (δ / 2) - 1) * (-(2 / δ)) *
            Real.smoothTransition ((1 + y) / (δ / 2) - 1)| +
          |Real.smoothTransition ((1 - y) / (δ / 2) - 1) *
            (deriv Real.smoothTransition ((1 + y) / (δ / 2) - 1) * (2 / δ))| := abs_add_le _ _
    _ ≤ M * (2 / δ) + M * (2 / δ) := add_le_add ht1 ht2
    _ = (4 * M) / δ := by ring

end PaperLib.NavierSlip
