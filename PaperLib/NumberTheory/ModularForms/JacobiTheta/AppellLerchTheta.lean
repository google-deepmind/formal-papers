module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.Characteristics
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.AppellLerch

import PaperLib.NumberTheory.ModularForms.AppellLerch.DenominatorIdentity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Higher-Level Appell–Lerch Functions, Elliptic Uniqueness, and Theta Quotient Formula

This module defines the level-$M$ Appell–Lerch function $\Psi^{[M, m; s; \varepsilon]}_{j, k}$
(`ModularForm.appellPsi`), proves Cauchy-rectangle and Fourier elliptic uniqueness theorems on
$\mathbb{C}$ under standard Lean axioms, and deduces the exact Dedekind-eta and Jacobi-theta
formula for $\Phi^{[1, s]}$ and $\Psi^{[M, 1; s; \varepsilon]}_{j, k}$ away from poles from
`PaperLib.UpperHalfPlane.appellPhi_one_zero_eq`.

## Main declarations

- `ModularForm.appellPsi`, `ModularForm.appellPsi_def`, `ModularForm.appellPsi_eq_exp_mul_zero`,
  `ModularForm.appellPsi_one_zero_eps_add_one`, `ModularForm.appellPsi_one_int_eq_zero`,
  `ModularForm.appellPsi_one_int_eps_add_one`: level-$M$ Appell–Lerch function $\Psi$ and basic
  properties.
- `ModularForm.eq_zero_of_quasiPeriodic`, `ModularForm.eq_intervalIntegral_of_doublyPeriodic`,
  `ModularForm.eq_eval_zero_of_doublyPeriodic`: Cauchy-rectangle and Fourier elliptic uniqueness
  theorems.
- `ModularForm.hasDerivAt_jacobiTheta11_affine`, `ModularForm.tendsto_div_jacobiTheta11_affine`:
  affine theta derivative and removable-singularity quotient limit.
- `ModularForm.appellPhi_one_zero_eq_eta_cube_mul_jacobiTheta11`,
  `ModularForm.appellPhi_one_int_eq_eta_cube_mul_jacobiTheta11`,
  `ModularForm.appellPsi_one_int_eq`: Dedekind-eta and Jacobi-theta formulas for $\Phi^{[1, s]}$ and
  $\Psi^{[M, 1; s; \varepsilon]}_{j, k}$.

## References

* Minoru Wakimoto, *On the characters of a certain series of N=4 superconformal modules*,
  arXiv:2301.04028 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real ModularForm

namespace ModularForm

/-! ### 1. Positivity Helper and Definition of `ModularForm.appellPsi` -/

/-- For `0 < M` and `0 < τ.im`, the rescaled period `M * τ` lies in the upper half-plane. -/
lemma im_natCast_mul_pos {M : ℕ} (hM : 0 < M) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((M : ℂ) * τ).im := by
  rw [show (M : ℂ) * τ = ((M : ℝ) : ℂ) * τ by push_cast; rfl, im_ofReal_mul]
  exact mul_pos (Nat.cast_pos.mpr hM) hτ

private lemma mem_lattice_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    z ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice ↔ ∃ a b : ℤ, (a : ℂ) * τ + b = z := by
  simp [PeriodPair.mem_lattice, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]

private lemma notMem_lattice_of_add {τ w w' : ℂ} (hτ : 0 < τ.im) (a b : ℤ)
    (heq : w' = w + a * τ + b) (hw : w ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    w' ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := fun h ↦ by
  obtain ⟨x, y, hxy⟩ := (mem_lattice_iff hτ _).mp h
  exact hw ((mem_lattice_iff hτ _).mpr ⟨x - a, y - b, by push_cast; linear_combination hxy + heq⟩)

/-- The higher-level Appell–Lerch mock theta function
$\Psi^{[M, m; s; \varepsilon]}_{j, k}(\tau, z_1, z_2, t)$. -/
@[expose] def appellPsi (M : ℕ) (m s ε j k : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  cexp (2 * π * I * ((m : ℂ) / M) * (j * k) * τ +
      2 * π * I * ((m : ℂ) / M) * (k * z₁ + j * z₂)) *
    appellPhi m s (M * τ) (z₁ + j * τ + ε) (z₂ + k * τ - ε) (t / M)

/-- Definitional unfolding of `ModularForm.appellPsi`. -/
theorem appellPsi_def (M : ℕ) (m s ε j k : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPsi M m s ε j k τ z₁ z₂ t =
      cexp (2 * π * I * ((m : ℂ) / M) * (j * k) * τ +
          2 * π * I * ((m : ℂ) / M) * (k * z₁ + j * z₂)) *
        appellPhi m s (M * τ) (z₁ + j * τ + ε) (z₂ + k * τ - ε) (t / M) :=
  rfl

/-- Factoring out the elliptic variable $t$ from `appellPsi`. -/
theorem appellPsi_eq_exp_mul_zero (M : ℕ) (m s ε j k : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPsi M m s ε j k τ z₁ z₂ t =
      cexp (-2 * π * I * ((m : ℂ) / M) * t) * appellPsi M m s ε j k τ z₁ z₂ 0 := by
  rw [appellPsi_def, appellPsi_def, appellPhi_eq_exp_mul_zero m s (M * τ) _ _ (t / M),
    show cexp (-2 * π * I * m * (t / M)) = cexp (-2 * π * I * ((m : ℂ) / M) * t) by congr 1; ring,
    mul_left_comm, zero_div]

/-- Unit shift invariance $\varepsilon \mapsto \varepsilon + 1$ for
$\Psi^{[M, 1; 0; \varepsilon]}_{j, k}$, unconditionally in all arguments. -/
@[simp]
theorem appellPsi_one_zero_eps_add_one (M : ℕ) (ε j k : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPsi M 1 0 (ε + 1) j k τ z₁ z₂ t = appellPsi M 1 0 ε j k τ z₁ z₂ t := by
  rw [appellPsi_def, appellPsi_def]; congr 1
  rw [show z₁ + j * τ + ((ε + 1 : ℝ) : ℂ) = (z₁ + j * τ + ε) + 1 by push_cast; ring,
    appellPhi_one_zero_add_one_left]
  conv_rhs => rw [show z₂ + k * τ - ε = (z₂ + k * τ - ((ε + 1 : ℝ) : ℂ)) + 1 by push_cast; ring,
    appellPhi_one_zero_add_one_right]

/-- Integer shift invariance in $s \in \mathbb{Z}$ for
$\Psi^{[M, 1; s; \varepsilon]}_{j, k}$ away from the lattice poles. -/
theorem appellPsi_one_int_eq_zero {M : ℕ} (hM : 0 < M) (s : ℤ) (ε j k : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ + j * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₂ + k * τ - ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 (s : ℝ) ε j k τ z₁ z₂ t = appellPsi M 1 0 ε j k τ z₁ z₂ t := by
  have hMτ := im_natCast_mul_pos hM hτ
  rw [appellPsi_def, appellPsi_def, appellPhi_one_int hMτ s _ _ _
    ((forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice hMτ _).mpr hz₁)
    ((forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice hMτ _).mpr hz₂)]

/-- Unit shift invariance $\varepsilon \mapsto \varepsilon + 1$ for
$\Psi^{[M, 1; s; \varepsilon]}_{j, k}$ when $s \in \mathbb{Z}$ away from the lattice poles. -/
theorem appellPsi_one_int_eps_add_one {M : ℕ} (hM : 0 < M) (s : ℤ) (ε j k : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ + j * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₂ + k * τ - ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 (s : ℝ) (ε + 1) j k τ z₁ z₂ t = appellPsi M 1 (s : ℝ) ε j k τ z₁ z₂ t := by
  have hMτ := im_natCast_mul_pos hM hτ
  rw [appellPsi_one_int_eq_zero hM s (ε + 1) j k hτ z₁ z₂ t
      (notMem_lattice_of_add hMτ 0 1 (by push_cast; ring) hz₁)
      (notMem_lattice_of_add hMτ 0 (-1) (by push_cast; ring) hz₂),
    appellPsi_one_int_eq_zero hM s ε j k hτ z₁ z₂ t hz₁ hz₂, appellPsi_one_zero_eps_add_one]

/-! ### 2. Cauchy-Rectangle and Fourier Series Elliptic Uniqueness -/

private lemma rect_horizontal_eq {g : ℂ → ℂ} {s : Set ℂ} (hc : Continuous g) (hs : s.Countable)
    (hd : ∀ w ∉ s, DifferentiableAt ℂ g w) (hper : ∀ w, g (w + 1) = g w) (y₀ y₁ : ℝ) :
    (∫ x : ℝ in (0 : ℝ)..1, g (x + y₀ * I)) = ∫ x : ℝ in (0 : ℝ)..1, g (x + y₁ * I) := by
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g
    (y₀ * I) (1 + y₁ * I) s hs hc.continuousOn (fun x hx ↦ hd x hx.2)
  rw [show (y₀ * I).re = 0 by simp, show (y₀ * I).im = y₀ by simp,
    show (1 + y₁ * I).re = 1 by simp, show (1 + y₁ * I).im = y₁ by simp] at hrect
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at hrect
  have hvert : (∫ y : ℝ in y₀..y₁, g (1 + y * I)) = ∫ y : ℝ in y₀..y₁, g (0 + y * I) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [show (1 : ℂ) + y * I = (0 + y * I) + 1 by ring, hper]
  rw [hvert, add_sub_cancel_right] at hrect; simpa using sub_eq_zero.mp hrect

private lemma fourier_integral_rect_eq {f : ℂ → ℂ} {s : Set ℂ} {τ' μ : ℂ}
    (hc : Continuous f) (hs : s.Countable) (hd : ∀ w ∉ s, DifferentiableAt ℂ f w)
    (hper : ∀ w, f (w + 1) = f w) (hquasi : ∀ w, f (w + τ') = μ * f w) (n : ℤ) (y₀ : ℝ) :
    (∫ x : ℝ in (0 : ℝ)..1, cexp (-2 * π * I * n * (x + y₀ * I)) * f (x + y₀ * I)) =
      (μ * cexp (-2 * π * I * n * τ')) *
        ∫ x : ℝ in (0 : ℝ)..1, cexp (-2 * π * I * n * (x + y₀ * I)) * f (x + y₀ * I) := by
  let g : ℂ → ℂ := fun w ↦ cexp (-2 * π * I * n * w) * f w
  have hg_cont : Continuous g := (by fun_prop : Continuous fun w : ℂ ↦ cexp _).mul hc
  have hg_diff : ∀ w ∉ s, DifferentiableAt ℂ g w := fun w hw ↦
    ((differentiableAt_id.const_mul (-2 * π * I * (n : ℂ))).cexp).mul (hd w hw)
  have hg_per : ∀ w, g (w + 1) = g w := fun w ↦ by
    simp only [g, hper w]
    rw [show -2 * π * I * (n : ℂ) * (w + 1) = -2 * π * I * n * w + ((-n : ℤ) : ℂ) * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hg_quasi : ∀ w, g (w + τ') = (μ * cexp (-2 * π * I * n * τ')) * g w := fun w ↦ by
    simp only [g, hquasi w, mul_add, Complex.exp_add]; ring
  have hbot := rect_horizontal_eq hg_cont hs hg_diff hg_per y₀ (y₀ + τ'.im); push_cast at hbot
  have hfun : (fun x : ℝ ↦ g (x + (y₀ + τ'.im) * I)) =
      fun x : ℝ ↦ (μ * cexp (-2 * π * I * n * τ')) * g (((x - τ'.re : ℝ) : ℂ) + y₀ * I) :=
    funext fun x ↦ by rw [show (x : ℂ) + (y₀ + τ'.im) * I =
      ((x - τ'.re : ℝ) : ℂ) + y₀ * I + τ' from Complex.ext (by simp) (by simp), hg_quasi]
  have hperR : Function.Periodic (fun x : ℝ ↦ g (x + y₀ * I)) 1 := fun x ↦ by
    dsimp only; rw [Complex.ofReal_add, Complex.ofReal_one, add_right_comm, hg_per]
  change (∫ x : ℝ in (0 : ℝ)..1, g (x + y₀ * I)) = _
  conv_lhs => rw [hbot, hfun, intervalIntegral.integral_const_mul]
  congr 1; rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ g (x + y₀ * I)) τ'.re,
    zero_sub]
  simpa only [sub_eq_add_neg, add_comm (1 : ℝ) (-τ'.re), zero_add] using
    hperR.intervalIntegral_add_eq (-τ'.re) 0

private lemma liftIco_fourierCoeff_eq (f : ℂ → ℂ) (y₀ : ℝ) (n : ℤ) :
    AddCircle.fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ f (x + y₀ * I))) n =
      cexp (2 * π * I * n * (y₀ * I)) *
        ∫ x : ℝ in (0 : ℝ)..1, cexp (-2 * π * I * n * (x + y₀ * I)) * f (x + y₀ * I) := by
  rw [AddCircle.fourierCoeff_liftIco_eq, AddCircle.fourierCoeffOn_eq_integral]
  simp only [zero_add, sub_zero, div_one, one_smul, smul_eq_mul, AddCircle.fourier_coe_apply,
    Complex.ofReal_one, Int.cast_neg, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring

private lemma eval_eq_liftIco_of_periodic {f : ℂ → ℂ} (hper : ∀ w, f (w + 1) = f w) (w : ℂ) :
    f w = AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ f (x + w.im * I))
      ((Int.fract w.re : ℝ) : AddCircle (1 : ℝ)) := by
  rw [AddCircle.liftIco_coe_apply
    (by rw [zero_add]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)]
  have hw : w = ((Int.fract w.re : ℝ) : ℂ) + w.im * I + (⌊w.re⌋ : ℤ) * (1 : ℂ) :=
    Complex.ext (by simp [Int.fract_add_floor]) (by simp)
  have hper' : Function.Periodic (fun u : ℝ ↦ f (((Int.fract w.re : ℝ) : ℂ) + w.im * I + u)) 1 :=
    fun u ↦ by dsimp only; rw [Complex.ofReal_add, Complex.ofReal_one, ← add_assoc, hper]
  have hint := hper'.int_mul ⌊w.re⌋ 0; simp only [mul_one, zero_add, Complex.ofReal_intCast,
    Complex.ofReal_zero, add_zero] at hint; conv_lhs => rw [hw, mul_one, hint]

private lemma continuous_liftIco_slice {f : ℂ → ℂ} (hc : Continuous f)
    (hper : ∀ w, f (w + 1) = f w) (y₀ : ℝ) :
    Continuous (AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ f (x + y₀ * I))) :=
  AddCircle.liftIco_zero_continuous (by simp [add_comm, hper])
    (hc.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn

private lemma fourierCoeff_liftIco_eq_zero_of_rect {f : ℂ → ℂ} {s : Set ℂ} {τ' μ : ℂ}
    (hc : Continuous f) (hs : s.Countable) (hd : ∀ w ∉ s, DifferentiableAt ℂ f w)
    (hper : ∀ w, f (w + 1) = f w) (hquasi : ∀ w, f (w + τ') = μ * f w)
    (n : ℤ) (hn : μ * cexp (-2 * π * I * n * τ') ≠ 1) (y₀ : ℝ) :
    AddCircle.fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ f (x + y₀ * I))) n = 0 := by
  have hmul : (1 - μ * cexp (-2 * π * I * n * τ')) *
      (∫ x : ℝ in (0 : ℝ)..1, cexp (-2 * π * I * n * (x + y₀ * I)) * f (x + y₀ * I)) = 0 := by
    linear_combination fourier_integral_rect_eq hc hs hd hper hquasi n y₀
  rw [liftIco_fourierCoeff_eq, (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hn.symm),
    mul_zero]

/-- **Cauchy-rectangle and Fourier elliptic uniqueness (non-unit multiplier case).**
If $f \colon \mathbb{C} \to \mathbb{C}$ is continuous on $\mathbb{C}$, differentiable off a
countable set $S$, $1$-periodic, and satisfies $f(w + \tau') = \mu\,f(w)$ for some
$\tau', \mu \in \mathbb{C}$ with $\mu e^{-2\pi i n \tau'} \ne 1$ for every $n \in \mathbb{Z}$,
then $f \equiv 0$. -/
theorem eq_zero_of_quasiPeriodic {f : ℂ → ℂ} {s : Set ℂ} {τ' μ : ℂ}
    (hc : Continuous f) (hs : s.Countable) (hd : ∀ w ∉ s, DifferentiableAt ℂ f w)
    (hper : ∀ w, f (w + 1) = f w) (hquasi : ∀ w, f (w + τ') = μ * f w)
    (hμ : ∀ n : ℤ, μ * cexp (-2 * π * I * n * τ') ≠ 1) : ∀ w : ℂ, f w = 0 := fun w ↦ by
  let φ : AddCircle (1 : ℝ) → ℂ := AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ f (x + w.im * I))
  have hcoeff : ∀ n : ℤ, AddCircle.fourierCoeff φ n = 0 := fun n ↦
    fourierCoeff_liftIco_eq_zero_of_rect hc hs hd hper hquasi n (hμ n) w.im
  have hpt := AddCircle.hasSum_fourier_series_apply_of_summable
    (f := (⟨φ, continuous_liftIco_slice hc hper w.im⟩ : C(AddCircle (1 : ℝ), ℂ)))
    ((summable_zero : Summable fun _ : ℤ ↦ (0 : ℂ)).congr fun n ↦ (hcoeff n).symm)
    ((Int.fract w.re : ℝ) : AddCircle (1 : ℝ))
  rw [eval_eq_liftIco_of_periodic hper w]; exact hpt.unique (by simp [hcoeff])

/-- **Cauchy-rectangle and Fourier elliptic uniqueness (doubly periodic case).**
If $f \colon \mathbb{C} \to \mathbb{C}$ is continuous on $\mathbb{C}$, differentiable off a
countable set $S$, $1$-periodic, and $\tau'$-periodic with $\mathrm{Im}\,\tau' > 0$, then
$f(w) = \int_0^1 f(x)\,\mathrm{d}x$ for every $w \in \mathbb{C}$. -/
theorem eq_intervalIntegral_of_doublyPeriodic {f : ℂ → ℂ} {s : Set ℂ} {τ' : ℂ}
    (hτ' : 0 < τ'.im) (hc : Continuous f) (hs : s.Countable)
    (hd : ∀ w ∉ s, DifferentiableAt ℂ f w) (hper₁ : ∀ w, f (w + 1) = f w)
    (hper₂ : ∀ w, f (w + τ') = f w) : ∀ w : ℂ, f w = ∫ x in (0 : ℝ)..1, f x := fun w ↦ by
  have hμ_ne : ∀ n : ℤ, n ≠ 0 → 1 * cexp (-2 * π * I * n * τ') ≠ 1 := fun n hn heq ↦ by
    have hnorm : ‖cexp (-2 * π * I * n * τ')‖ = 1 := by rw [one_mul] at heq; rw [heq, norm_one]
    have hre : (-2 * π * I * (n : ℂ) * τ').re = 2 * π * n * τ'.im := by
      rw [show -2 * π * I * (n : ℂ) * τ' = ((2 * π * (n : ℝ) : ℝ) : ℂ) * (-I * τ') by
        push_cast; ring, Complex.re_ofReal_mul]; simp
    rw [Complex.norm_exp, hre, Real.exp_eq_one_iff] at hnorm
    exact (mul_eq_zero.mp (by linarith : (n : ℝ) * (2 * π * τ'.im) = 0)).elim
      (fun h ↦ hn (Int.cast_eq_zero.mp h))
      (fun h ↦ by linarith [show 0 < 2 * π * τ'.im by positivity])
  let φ : AddCircle (1 : ℝ) → ℂ := AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ f (x + w.im * I))
  have hcoeff_ne : ∀ n : ℤ, n ≠ 0 → AddCircle.fourierCoeff φ n = 0 := fun n hn ↦
    fourierCoeff_liftIco_eq_zero_of_rect hc hs hd hper₁ (fun u ↦ by rw [one_mul, hper₂])
      n (hμ_ne n hn) w.im
  have heq := (AddCircle.hasSum_fourier_series_apply_of_summable
    (f := (⟨φ, continuous_liftIco_slice hc hper₁ w.im⟩ : C(AddCircle (1 : ℝ), ℂ)))
    (summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun n hn ↦ hcoeff_ne n (by simpa using hn))
    ((Int.fract w.re : ℝ) : AddCircle (1 : ℝ))).unique
    (hasSum_single (0 : ℤ) fun n hn ↦ by simp [hcoeff_ne n hn])
  rw [AddCircle.fourier_zero, smul_eq_mul, mul_one] at heq; dsimp only [ContinuousMap.coe_mk, φ]
      at heq
  rw [eval_eq_liftIco_of_periodic hper₁ w, heq,
    show AddCircle.fourierCoeff φ 0 = ∫ x in (0 : ℝ)..1, f (x + w.im * I) by
      simpa using liftIco_fourierCoeff_eq f w.im 0]
  simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
    (rect_horizontal_eq hc hs hd hper₁ 0 w.im).symm

/-- **Constancy of doubly periodic functions holomorphic off a countable set.** -/
theorem eq_eval_zero_of_doublyPeriodic {f : ℂ → ℂ} {s : Set ℂ} {τ' : ℂ}
    (hτ' : 0 < τ'.im) (hc : Continuous f) (hs : s.Countable)
    (hd : ∀ w ∉ s, DifferentiableAt ℂ f w) (hper₁ : ∀ w, f (w + 1) = f w)
    (hper₂ : ∀ w, f (w + τ') = f w) : ∀ w : ℂ, f w = f 0 := fun w ↦
  (eq_intervalIntegral_of_doublyPeriodic hτ' hc hs hd hper₁ hper₂ w).trans
    (eq_intervalIntegral_of_doublyPeriodic hτ' hc hs hd hper₁ hper₂ 0).symm

/-! ### 3. Exact Theta Quotient Formulas for `appellPhi` and `appellPsi` -/

/-- Derivative of $\vartheta_{11}(\sigma, a w + c)$ at a simple zero $a w_0 + c = l \in \mathbb{Z}$.
-/
theorem hasDerivAt_jacobiTheta11_affine {σ : ℂ} (hσ : 0 < σ.im) (a c w₀ : ℂ) (l : ℤ)
    (h0 : a * w₀ + c = l) :
    HasDerivAt (fun w ↦ jacobiTheta11 σ (a * w + c))
      ((-1 : ℂ) ^ l * (-2 * π * η σ ^ 3) * a) w₀ := by
  have hlin : HasDerivAt (fun w : ℂ ↦ a * (w - w₀)) a w₀ :=
    (((hasDerivAt_id' w₀).sub_const w₀).const_mul a).congr_deriv (mul_one a)
  refine ((((hasDerivAt_jacobiTheta11_zero hσ).comp_of_eq w₀ hlin (by simp)).const_mul
    ((-1 : ℂ) ^ l)).congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  dsimp only [Function.comp_def]
  rw [show a * w + c = a * (w - w₀) + (l : ℂ) by linear_combination h0, jacobiTheta11_add_int]

/-- Removable-singularity limit of $N(w) / \vartheta_{11}(\sigma, a w + c)$ at a simple zero
$a w_0 + c = l \in \mathbb{Z}$ when $N(w_0) = 0$. -/
theorem tendsto_div_jacobiTheta11_affine {σ : ℂ} (hσ : 0 < σ.im) {N : ℂ → ℂ} {a c w₀ : ℂ}
    {l : ℤ} (ha : a ≠ 0) (h0 : a * w₀ + c = l) (hN : DifferentiableAt ℂ N w₀) (hN0 : N w₀ = 0) :
    Tendsto (fun w ↦ N w / jacobiTheta11 σ (a * w + c)) (𝓝[≠] w₀)
      (𝓝 (deriv N w₀ / ((-1 : ℂ) ^ l * (-2 * π * η σ ^ 3) * a))) := by
  have hd_ne : (-1 : ℂ) ^ l * (-2 * π * η σ ^ 3) * a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num))
      (mul_ne_zero (by simp [Real.pi_ne_zero]) (pow_ne_zero 3 (eta_ne_zero hσ)))) ha
  have hth_l : jacobiTheta11 σ (l : ℂ) = 0 := by
    rw [← zero_add (l : ℂ), jacobiTheta11_add_int, jacobiTheta11_zero, mul_zero]
  have hN_s : Tendsto (fun w ↦ N w / (w - w₀)) (𝓝[≠] w₀) (𝓝 (deriv N w₀)) :=
    (hN.hasDerivAt.tendsto_slope).congr fun w ↦ by simp [slope_def_field, hN0, div_eq_inv_mul]
  have hD_s : Tendsto (fun w ↦ jacobiTheta11 σ (a * w + c) / (w - w₀)) (𝓝[≠] w₀)
      (𝓝 ((-1 : ℂ) ^ l * (-2 * π * η σ ^ 3) * a)) :=
    ((hasDerivAt_jacobiTheta11_affine hσ a c w₀ l h0).tendsto_slope).congr
      fun w ↦ by simp [slope_def_field, h0, hth_l, div_eq_inv_mul]
  refine (hN_s.div hD_s hd_ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hw) _ _

private lemma theta11_eq_jacobiTheta11 (τ : _root_.UpperHalfPlane) (z : ℂ) :
    PaperLib.UpperHalfPlane.theta11 τ z = jacobiTheta11 (τ : ℂ) z := by
  rw [PaperLib.UpperHalfPlane.theta11_def, PaperLib.UpperHalfPlane.jacobiThetaChar_def,
    jacobiTheta11_def]
  congr 2 <;> [congr 1; congr 1] <;> ring

/-- Exact theta-function formula for $\Phi^{[1, 0]}$ away from the lattice poles:
$\Phi^{[1, 0]}(\tau, z_1, z_2, t) =
-i e^{-2\pi i t}\,\frac{\eta(\tau)^3\,\vartheta_{11}(\tau, z_1 + z_2)}
{\vartheta_{11}(\tau, z_1)\,\vartheta_{11}(\tau, z_2)}$. -/
theorem appellPhi_one_zero_eq_eta_cube_mul_jacobiTheta11 {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz₂ : z₂ ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    appellPhi 1 0 τ z₁ z₂ t =
      -I * cexp (-2 * π * I * t) *
        (η τ ^ 3 * jacobiTheta11 τ (z₁ + z₂) / (jacobiTheta11 τ z₁ * jacobiTheta11 τ z₂)) := by
  rw [appellPhi_eq_exp_mul_zero]
  have h0 : appellPhi 1 0 τ z₁ z₂ 0 =
      -I * (η τ ^ 3 * jacobiTheta11 τ (z₁ + z₂) / (jacobiTheta11 τ z₁ * jacobiTheta11 τ z₂)) := by
    change PaperLib.UpperHalfPlane.appellPhi 1 1 0 (⟨τ, hτ⟩ : _root_.UpperHalfPlane) z₁ z₂ 0 = _
    rw [PaperLib.UpperHalfPlane.appellPhi_one_zero_eq ⟨τ, hτ⟩ hz₁ hz₂,
      theta11_eq_jacobiTheta11, theta11_eq_jacobiTheta11, theta11_eq_jacobiTheta11]
    ring
  rw [h0]
  simp only [Complex.ofReal_one, mul_one]
  ring

/-- Exact theta-function formula for $\Phi^{[1, s]}$ ($s \in \mathbb{Z}$) away from the lattice
poles. -/
theorem appellPhi_one_int_eq_eta_cube_mul_jacobiTheta11 {τ : ℂ} (hτ : 0 < τ.im) (s : ℤ)
    (z₁ z₂ t : ℂ)
    (hz₁ : z₁ ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz₂ : z₂ ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    appellPhi 1 (s : ℝ) τ z₁ z₂ t =
      -I * cexp (-2 * π * I * t) *
        (η τ ^ 3 * jacobiTheta11 τ (z₁ + z₂) / (jacobiTheta11 τ z₁ * jacobiTheta11 τ z₂)) := by
  rw [appellPhi_one_int hτ s z₁ z₂ t
      ((forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice hτ _).mpr hz₁)
      ((forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice hτ _).mpr hz₂),
    appellPhi_one_zero_eq_eta_cube_mul_jacobiTheta11 hτ z₁ z₂ t hz₁ hz₂]

/-- Exact theta-function quotient formula for $\Psi^{[M, 1; s; \varepsilon]}_{j, k}$ when
$s \in \mathbb{Z}$ away from the lattice poles. -/
theorem appellPsi_one_int_eq {M : ℕ} (hM : 0 < M) (s : ℤ) (ε j k : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ + j * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₂ + k * τ - ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 (s : ℝ) ε j k τ z₁ z₂ t =
      -I * cexp (2 * π * I * (j * k * τ + k * z₁ + j * z₂ - t) / M) *
        (η (M * τ) ^ 3 * jacobiTheta11 (M * τ) (z₁ + z₂ + (j + k) * τ) /
          (jacobiTheta11 (M * τ) (z₁ + j * τ + ε) *
            jacobiTheta11 (M * τ) (z₂ + k * τ - ε))) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [appellPsi_def, appellPhi_one_int_eq_eta_cube_mul_jacobiTheta11
    (im_natCast_mul_pos hM hτ) s _ _ _ hz₁ hz₂,
    show (z₁ + j * τ + ε) + (z₂ + k * τ - ε) = z₁ + z₂ + (j + k) * τ by ring]
  have hexp : cexp (2 * π * I * (((1 : ℝ) : ℂ) / M) * (j * k) * τ +
        2 * π * I * (((1 : ℝ) : ℂ) / M) * (k * z₁ + j * z₂)) * cexp (-2 * π * I * (t / M)) =
      cexp (2 * π * I * (j * k * τ + k * z₁ + j * z₂ - t) / M) := by
    rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hM0]; ring
  rw [← hexp]; ring


end ModularForm

end
