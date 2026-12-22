module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import PaperLib.NumberTheory.ModularForms.MumfordTheta.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Jacobi Theta Functions with Half-Integer Characteristics

This module provides complex-argument wrappers `ModularForm.jacobiTheta00`,
`ModularForm.jacobiTheta01`, `ModularForm.jacobiTheta10`, and `ModularForm.jacobiTheta11` for
Mumford's four classical theta functions with half-integer characteristics
(`PaperLib.UpperHalfPlane.theta00`, `PaperLib.UpperHalfPlane.theta01`,
`PaperLib.UpperHalfPlane.theta10`, `PaperLib.UpperHalfPlane.theta11`), extended by $0$ for
$\mathrm{Im}\,\tau \le 0$ to match Mathlib's `jacobiTheta₂`, and forwards their series expansions,
parity, holomorphy, quasi-periodicity, half-period shifts, Jacobi triple product identities,
derivative at $z = 0$, and exact zero loci.

## Main declarations

- `ModularForm.jacobiTheta00`, `ModularForm.jacobiTheta01`,
  `ModularForm.jacobiTheta10`, `ModularForm.jacobiTheta11`: complex-argument wrappers around
  `PaperLib.UpperHalfPlane.theta00`, `theta01`, `theta10`, and `theta11`, with bridges
  `jacobiTheta00_eq_theta00`, `jacobiTheta01_eq_theta01`, `jacobiTheta10_eq_theta10`,
  `jacobiTheta11_eq_theta11`, `jacobiTheta₂` unfolding theorems `*_def`, and Mumford series
  expansions `*_eq_tsum`.
- Parity, holomorphy, and shifts: `jacobiTheta00_neg`, `jacobiTheta01_neg`,
  `jacobiTheta10_neg`, `jacobiTheta11_neg`, `jacobiTheta11_zero`,
  `differentiable_jacobiTheta00`, `differentiable_jacobiTheta01`,
  `differentiable_jacobiTheta10`, `differentiable_jacobiTheta11`,
  integer shifts (`*_add_one_right`, `*_add_int`), half-period shifts
  (`*_add_half`, `*_sub_half`), quasi-periodicity (`*_add_tau`, `*_add_int_mul_tau`),
  and half-tau shifts (`*_add_half_tau`, `*_sub_half_tau`).
- Jacobi triple product and zero loci: `jacobiTheta11_eq_exp_mul_eta_mul_qTheta`,
  `jacobiTheta00_eq_tprod`, `jacobiTheta01_eq_tprod`, `jacobiTheta10_eq_tprod`,
  `jacobiTheta11_eq_tprod`, `jacobiTheta11_eq_tprod_alt`,
  `hasDerivAt_jacobiTheta11_zero`, exact zero-locus equivalences `*_eq_zero_iff`,
  nonvanishing away from the zero lattice `*_ne_zero`, and theta-nullwerte
  nonvanishing at $z = 0$ (`*_zero_ne_zero`).

## References

* Minoru Wakimoto, *On the characters of a certain series of N=4 superconformal modules*,
  arXiv:2301.04028 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter Topology
open scoped Real ModularForm

namespace ModularForm

/-! ### 1. Definitions, Canonical Bridges, and Mumford Series Expansions -/

/-- Jacobi/Mumford theta function $\vartheta_{00}(\tau, z) = \theta(z, \tau)$, factored onto
`PaperLib.UpperHalfPlane.theta00` on $\mathbb{H}$ and extended by $0$ for $\mathrm{Im}\,\tau \le 0$.
-/
def jacobiTheta00 (τ z : ℂ) : ℂ :=
  if hτ : 0 < τ.im then PaperLib.UpperHalfPlane.theta00 ⟨τ, hτ⟩ z else 0

/-- Jacobi/Mumford theta function $\vartheta_{01}(\tau, z) = \theta(z + 1/2, \tau)$, factored onto
`PaperLib.UpperHalfPlane.theta01` on $\mathbb{H}$ and extended by $0$ for $\mathrm{Im}\,\tau \le 0$.
-/
def jacobiTheta01 (τ z : ℂ) : ℂ :=
  if hτ : 0 < τ.im then PaperLib.UpperHalfPlane.theta01 ⟨τ, hτ⟩ z else 0

/-- Jacobi/Mumford theta function
$\vartheta_{10}(\tau, z) = e^{\pi i \tau / 4 + \pi i z} \theta(z + \tau / 2, \tau)$, factored onto
`PaperLib.UpperHalfPlane.theta10` on $\mathbb{H}$ and extended by $0$ for $\mathrm{Im}\,\tau \le 0$.
-/
def jacobiTheta10 (τ z : ℂ) : ℂ :=
  if hτ : 0 < τ.im then PaperLib.UpperHalfPlane.theta10 ⟨τ, hτ⟩ z else 0

/-- Jacobi/Mumford theta function
$\vartheta_{11}(\tau, z) = e^{\pi i \tau / 4 + \pi i (z + 1/2)}
\theta(z + \tau / 2 + 1/2, \tau)$, factored onto `PaperLib.UpperHalfPlane.theta11` on $\mathbb{H}$
and extended by $0$ for $\mathrm{Im}\,\tau \le 0$. -/
def jacobiTheta11 (τ z : ℂ) : ℂ :=
  if hτ : 0 < τ.im then PaperLib.UpperHalfPlane.theta11 ⟨τ, hτ⟩ z else 0

/-- Bridge from `ModularForm.jacobiTheta00` to `PaperLib.UpperHalfPlane.theta00` on $\mathbb{H}$. -/
theorem jacobiTheta00_eq_theta00 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 τ z = PaperLib.UpperHalfPlane.theta00 ⟨τ, hτ⟩ z := by
  simp [jacobiTheta00, hτ]

/-- Bridge from `ModularForm.jacobiTheta01` to `PaperLib.UpperHalfPlane.theta01` on $\mathbb{H}$. -/
theorem jacobiTheta01_eq_theta01 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 τ z = PaperLib.UpperHalfPlane.theta01 ⟨τ, hτ⟩ z := by
  simp [jacobiTheta01, hτ]

/-- Bridge from `ModularForm.jacobiTheta10` to `PaperLib.UpperHalfPlane.theta10` on $\mathbb{H}$. -/
theorem jacobiTheta10_eq_theta10 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta10 τ z = PaperLib.UpperHalfPlane.theta10 ⟨τ, hτ⟩ z := by
  simp [jacobiTheta10, hτ]

/-- Bridge from `ModularForm.jacobiTheta11` to `PaperLib.UpperHalfPlane.theta11` on $\mathbb{H}$. -/
theorem jacobiTheta11_eq_theta11 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta11 τ z = PaperLib.UpperHalfPlane.theta11 ⟨τ, hτ⟩ z := by
  simp [jacobiTheta11, hτ]

/-- Definitional unfolding of `ModularForm.jacobiTheta00`. -/
theorem jacobiTheta00_def (τ z : ℂ) : jacobiTheta00 τ z = jacobiTheta₂ z τ := by
  by_cases hτ : 0 < τ.im
  · rw [jacobiTheta00_eq_theta00 hτ, PaperLib.UpperHalfPlane.theta00_eq_jacobiTheta₂]
  · simp [jacobiTheta00, hτ, jacobiTheta₂_undef _ (not_lt.mp hτ)]

/-- Definitional unfolding of `ModularForm.jacobiTheta01`. -/
theorem jacobiTheta01_def (τ z : ℂ) : jacobiTheta01 τ z = jacobiTheta₂ (z + 1 / 2) τ := by
  by_cases hτ : 0 < τ.im
  · rw [jacobiTheta01_eq_theta01 hτ, PaperLib.UpperHalfPlane.theta01_eq_jacobiTheta₂]
  · simp [jacobiTheta01, hτ, jacobiTheta₂_undef _ (not_lt.mp hτ)]

/-- Definitional unfolding of `ModularForm.jacobiTheta10`. -/
theorem jacobiTheta10_def (τ z : ℂ) :
    jacobiTheta10 τ z = cexp (π * I * τ / 4 + π * I * z) * jacobiTheta₂ (z + τ / 2) τ := by
  by_cases hτ : 0 < τ.im
  · rw [jacobiTheta10_eq_theta10 hτ, PaperLib.UpperHalfPlane.theta10_def,
      PaperLib.UpperHalfPlane.jacobiThetaChar_def]
    congr 2 <;> [ring; ring]
  · simp [jacobiTheta10, hτ, jacobiTheta₂_undef _ (not_lt.mp hτ)]

/-- Definitional unfolding of `ModularForm.jacobiTheta11`. -/
theorem jacobiTheta11_def (τ z : ℂ) :
    jacobiTheta11 τ z =
      cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) * jacobiTheta₂ (z + τ / 2 + 1 / 2) τ := by
  by_cases hτ : 0 < τ.im
  · rw [jacobiTheta11_eq_theta11 hτ, PaperLib.UpperHalfPlane.theta11_def,
      PaperLib.UpperHalfPlane.jacobiThetaChar_def]
    congr 2 <;> [ring; ring]
  · simp [jacobiTheta11, hτ, jacobiTheta₂_undef _ (not_lt.mp hτ)]

private lemma tsum_theta_char_eq_zero_of_im_nonpos {τ : ℂ} (hτ : τ.im ≤ 0) (a b z : ℂ) :
    ∑' n : ℤ, cexp (π * I * ((n : ℂ) + a) ^ 2 * τ + 2 * π * I * ((n : ℂ) + a) * (z + b)) = 0 := by
  apply tsum_eq_zero_of_not_summable
  intro hs
  have hs' := hs.mul_left (cexp (-(π * I * a ^ 2 * τ + 2 * π * I * a * (z + b))))
  have hterm :
      (fun n : ℤ ↦ cexp (-(π * I * a ^ 2 * τ + 2 * π * I * a * (z + b))) *
        cexp (π * I * ((n : ℂ) + a) ^ 2 * τ + 2 * π * I * ((n : ℂ) + a) * (z + b))) =
        fun n ↦ jacobiTheta₂_term n (z + a * τ + b) τ := by
    ext n; rw [← Complex.exp_add, jacobiTheta₂_term]; congr 1; ring
  rw [hterm, summable_jacobiTheta₂_term_iff] at hs'
  linarith

/-- Mumford series expansion of $\vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta00_eq_tsum (τ z : ℂ) :
    jacobiTheta00 τ z = ∑' n : ℤ, cexp (π * I * (n : ℂ) ^ 2 * τ + 2 * π * I * n * z) := by
  by_cases hτ : 0 < τ.im
  · rw [jacobiTheta00_eq_theta00 hτ]
    exact (PaperLib.UpperHalfPlane.hasSum_theta00 ⟨τ, hτ⟩ z).tsum_eq.symm
  · simpa [jacobiTheta00, hτ] using
      (tsum_theta_char_eq_zero_of_im_nonpos (not_lt.mp hτ) 0 0 z).symm

/-- Mumford series expansion of $\vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta01_eq_tsum (τ z : ℂ) :
    jacobiTheta01 τ z =
      ∑' n : ℤ, cexp (π * I * (n : ℂ) ^ 2 * τ + 2 * π * I * n * (z + 1 / 2)) := by
  by_cases hτ : 0 < τ.im
  · rw [jacobiTheta01_eq_theta01 hτ]
    exact (PaperLib.UpperHalfPlane.hasSum_theta01 ⟨τ, hτ⟩ z).tsum_eq.symm
  · simpa [jacobiTheta01, hτ] using
      (tsum_theta_char_eq_zero_of_im_nonpos (not_lt.mp hτ) 0 (1 / 2) z).symm

/-- Mumford series expansion of $\vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta10_eq_tsum (τ z : ℂ) :
    jacobiTheta10 τ z =
      ∑' n : ℤ,
        cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((n : ℂ) + 1 / 2) * z) := by
  by_cases hτ : 0 < τ.im
  · rw [jacobiTheta10_eq_theta10 hτ]
    exact (PaperLib.UpperHalfPlane.hasSum_theta10 ⟨τ, hτ⟩ z).tsum_eq.symm
  · simpa [jacobiTheta10, hτ] using
      (tsum_theta_char_eq_zero_of_im_nonpos (not_lt.mp hτ) (1 / 2) 0 z).symm

/-- Mumford series expansion of $\vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta11_eq_tsum (τ z : ℂ) :
    jacobiTheta11 τ z =
      ∑' n : ℤ,
        cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
          2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) := by
  by_cases hτ : 0 < τ.im
  · rw [jacobiTheta11_eq_theta11 hτ]
    exact (PaperLib.UpperHalfPlane.hasSum_theta11 ⟨τ, hτ⟩ z).tsum_eq.symm
  · simpa [jacobiTheta11, hτ] using
      (tsum_theta_char_eq_zero_of_im_nonpos (not_lt.mp hτ) (1 / 2) (1 / 2) z).symm

/-! ### 2. Parity, Holomorphy, Periodicity, and Half-Period Shifts in `z` -/

/-- $\vartheta_{00}(\tau, z)$ is even in $z$. -/
@[simp]
theorem jacobiTheta00_neg (τ z : ℂ) : jacobiTheta00 τ (-z) = jacobiTheta00 τ z := by
  by_cases hτ : 0 < τ.im
  · simp [jacobiTheta00_eq_theta00 hτ]
  · simp [jacobiTheta00, hτ]

/-- $\vartheta_{01}(\tau, z)$ is even in $z$. -/
@[simp]
theorem jacobiTheta01_neg (τ z : ℂ) : jacobiTheta01 τ (-z) = jacobiTheta01 τ z := by
  by_cases hτ : 0 < τ.im
  · simp [jacobiTheta01_eq_theta01 hτ]
  · simp [jacobiTheta01, hτ]

/-- $\vartheta_{10}(\tau, z)$ is even in $z$. -/
@[simp]
theorem jacobiTheta10_neg (τ z : ℂ) : jacobiTheta10 τ (-z) = jacobiTheta10 τ z := by
  by_cases hτ : 0 < τ.im
  · simp [jacobiTheta10_eq_theta10 hτ]
  · simp [jacobiTheta10, hτ]

/-- $\vartheta_{11}(\tau, z)$ is odd in $z$. -/
@[simp]
theorem jacobiTheta11_neg (τ z : ℂ) : jacobiTheta11 τ (-z) = -jacobiTheta11 τ z := by
  by_cases hτ : 0 < τ.im
  · simp [jacobiTheta11_eq_theta11 hτ]
  · simp [jacobiTheta11, hτ]

/-- $\vartheta_{11}(\tau, 0) = 0$. -/
@[simp]
theorem jacobiTheta11_zero (τ : ℂ) : jacobiTheta11 τ 0 = 0 := by
  by_cases hτ : 0 < τ.im
  · simp [jacobiTheta11_eq_theta11 hτ]
  · simp [jacobiTheta11, hτ]

/-- For fixed $\tau$ with $\mathrm{Im}\,\tau > 0$, $z \mapsto \vartheta_{00}(\tau, z)$ is entire. -/
theorem differentiable_jacobiTheta00 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (jacobiTheta00 τ) := by
  simpa only [funext (jacobiTheta00_eq_theta00 hτ)] using
    PaperLib.UpperHalfPlane.differentiable_theta00 ⟨τ, hτ⟩

/-- For fixed $\tau$ with $\mathrm{Im}\,\tau > 0$, $z \mapsto \vartheta_{01}(\tau, z)$ is entire. -/
theorem differentiable_jacobiTheta01 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (jacobiTheta01 τ) := by
  simpa only [funext (jacobiTheta01_eq_theta01 hτ)] using
    PaperLib.UpperHalfPlane.differentiable_theta01 ⟨τ, hτ⟩

/-- For fixed $\tau$ with $\mathrm{Im}\,\tau > 0$, $z \mapsto \vartheta_{10}(\tau, z)$ is entire. -/
theorem differentiable_jacobiTheta10 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (jacobiTheta10 τ) := by
  simpa only [funext (jacobiTheta10_eq_theta10 hτ)] using
    PaperLib.UpperHalfPlane.differentiable_theta10 ⟨τ, hτ⟩

/-- For fixed $\tau$ with $\mathrm{Im}\,\tau > 0$, $z \mapsto \vartheta_{11}(\tau, z)$ is entire. -/
theorem differentiable_jacobiTheta11 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (jacobiTheta11 τ) := by
  simpa only [funext (jacobiTheta11_eq_theta11 hτ)] using
    PaperLib.UpperHalfPlane.differentiable_theta11 ⟨τ, hτ⟩

/-- Periodicity in $z$: $\vartheta_{00}(\tau, z + 1) = \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta00_add_one_right (τ z : ℂ) : jacobiTheta00 τ (z + 1) = jacobiTheta00 τ z := by
  by_cases hτ : 0 < τ.im
  · simp [jacobiTheta00_eq_theta00 hτ]
  · simp [jacobiTheta00, hτ]

/-- Periodicity in $z$: $\vartheta_{01}(\tau, z + 1) = \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta01_add_one_right (τ z : ℂ) : jacobiTheta01 τ (z + 1) = jacobiTheta01 τ z := by
  by_cases hτ : 0 < τ.im
  · simp [jacobiTheta01_eq_theta01 hτ]
  · simp [jacobiTheta01, hτ]

/-- Anti-periodicity in $z$: $\vartheta_{10}(\tau, z + 1) = -\vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta10_add_one_right (τ z : ℂ) : jacobiTheta10 τ (z + 1) = -jacobiTheta10 τ z := by
  by_cases hτ : 0 < τ.im
  · simp [jacobiTheta10_eq_theta10 hτ]
  · simp [jacobiTheta10, hτ]

/-- Anti-periodicity in $z$: $\vartheta_{11}(\tau, z + 1) = -\vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta11_add_one_right (τ z : ℂ) : jacobiTheta11 τ (z + 1) = -jacobiTheta11 τ z := by
  by_cases hτ : 0 < τ.im
  · simp [jacobiTheta11_eq_theta11 hτ]
  · simp [jacobiTheta11, hτ]

/-- Integer shift in $z$: $\vartheta_{00}(\tau, z + n) = \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta00_add_int (τ z : ℂ) (n : ℤ) :
    jacobiTheta00 τ (z + n) = jacobiTheta00 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta00_eq_theta00 hτ] using
      PaperLib.UpperHalfPlane.theta00_add_int_mul_tau_add_int ⟨τ, hτ⟩ z 0 n
  · simp [jacobiTheta00, hτ]

/-- Integer shift in $z$: $\vartheta_{01}(\tau, z + n) = \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta01_add_int (τ z : ℂ) (n : ℤ) :
    jacobiTheta01 τ (z + n) = jacobiTheta01 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta01_eq_theta01 hτ] using
      PaperLib.UpperHalfPlane.theta01_add_int_mul_tau_add_int ⟨τ, hτ⟩ z 0 n
  · simp [jacobiTheta01, hτ]

/-- Integer shift in $z$: $\vartheta_{10}(\tau, z + n) = (-1)^n \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta10_add_int (τ z : ℂ) (n : ℤ) :
    jacobiTheta10 τ (z + n) = (-1 : ℂ) ^ n * jacobiTheta10 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta10_eq_theta10 hτ] using
      PaperLib.UpperHalfPlane.theta10_add_int_mul_tau_add_int ⟨τ, hτ⟩ z 0 n
  · simp [jacobiTheta10, hτ]

/-- Integer shift in $z$: $\vartheta_{11}(\tau, z + n) = (-1)^n \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta11_add_int (τ z : ℂ) (n : ℤ) :
    jacobiTheta11 τ (z + n) = (-1 : ℂ) ^ n * jacobiTheta11 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta11_eq_theta11 hτ] using
      PaperLib.UpperHalfPlane.theta11_add_int_mul_tau_add_int ⟨τ, hτ⟩ z 0 n
  · simp [jacobiTheta11, hτ]

/-- Half-period shift: $\vartheta_{00}(\tau, z + 1/2) = \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta00_add_half (τ z : ℂ) : jacobiTheta00 τ (z + 1 / 2) = jacobiTheta01 τ z := by
  by_cases hτ : 0 < τ.im
  · rw [jacobiTheta00_eq_theta00 hτ, jacobiTheta01_eq_theta01 hτ,
      PaperLib.UpperHalfPlane.theta00_add_half]
  · simp [jacobiTheta00, jacobiTheta01, hτ]

/-- Half-period shift: $\vartheta_{01}(\tau, z + 1/2) = \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta01_add_half (τ z : ℂ) : jacobiTheta01 τ (z + 1 / 2) = jacobiTheta00 τ z := by
  by_cases hτ : 0 < τ.im
  · rw [jacobiTheta01_eq_theta01 hτ, jacobiTheta00_eq_theta00 hτ,
      PaperLib.UpperHalfPlane.theta01_add_half]
  · simp [jacobiTheta00, jacobiTheta01, hτ]

/-- Half-period shift: $\vartheta_{10}(\tau, z + 1/2) = \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta10_add_half (τ z : ℂ) : jacobiTheta10 τ (z + 1 / 2) = jacobiTheta11 τ z := by
  by_cases hτ : 0 < τ.im
  · rw [jacobiTheta10_eq_theta10 hτ, jacobiTheta11_eq_theta11 hτ,
      PaperLib.UpperHalfPlane.theta10_add_half]
  · simp [jacobiTheta10, jacobiTheta11, hτ]

/-- Half-period shift: $\vartheta_{11}(\tau, z + 1/2) = -\vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta11_add_half (τ z : ℂ) : jacobiTheta11 τ (z + 1 / 2) = -jacobiTheta10 τ z := by
  by_cases hτ : 0 < τ.im
  · rw [jacobiTheta11_eq_theta11 hτ, jacobiTheta10_eq_theta10 hτ,
      PaperLib.UpperHalfPlane.theta11_add_half]
  · simp [jacobiTheta10, jacobiTheta11, hτ]

/-- Half-period shift: $\vartheta_{00}(\tau, z - 1/2) = \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta00_sub_half (τ z : ℂ) : jacobiTheta00 τ (z - 1 / 2) = jacobiTheta01 τ z := by
  simpa using (jacobiTheta01_add_half τ (z - 1 / 2)).symm

/-- Half-period shift: $\vartheta_{01}(\tau, z - 1/2) = \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta01_sub_half (τ z : ℂ) : jacobiTheta01 τ (z - 1 / 2) = jacobiTheta00 τ z := by
  simpa using (jacobiTheta00_add_half τ (z - 1 / 2)).symm

/-- Half-period shift: $\vartheta_{10}(\tau, z - 1/2) = -\vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta10_sub_half (τ z : ℂ) : jacobiTheta10 τ (z - 1 / 2) = -jacobiTheta11 τ z := by
  have h := jacobiTheta11_add_half τ (z - 1 / 2)
  rw [sub_add_cancel] at h
  linear_combination h

/-- Half-period shift: $\vartheta_{11}(\tau, z - 1/2) = \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta11_sub_half (τ z : ℂ) : jacobiTheta11 τ (z - 1 / 2) = jacobiTheta10 τ z := by
  simpa using (jacobiTheta10_add_half τ (z - 1 / 2)).symm

/-- Quasi-periodicity:
$\vartheta_{00}(\tau, z + \tau) = e^{-\pi i \tau - 2\pi i z} \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta00_add_tau (τ z : ℂ) :
    jacobiTheta00 τ (z + τ) = cexp (-π * I * τ - 2 * π * I * z) * jacobiTheta00 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta00_eq_theta00 hτ] using PaperLib.UpperHalfPlane.theta00_add_tau ⟨τ, hτ⟩ z
  · simp [jacobiTheta00, hτ]

/-- Quasi-periodicity:
$\vartheta_{01}(\tau, z + \tau) = -e^{-\pi i \tau - 2\pi i z} \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta01_add_tau (τ z : ℂ) :
    jacobiTheta01 τ (z + τ) = -cexp (-π * I * τ - 2 * π * I * z) * jacobiTheta01 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta01_eq_theta01 hτ] using PaperLib.UpperHalfPlane.theta01_add_tau ⟨τ, hτ⟩ z
  · simp [jacobiTheta01, hτ]

/-- Quasi-periodicity:
$\vartheta_{10}(\tau, z + \tau) = e^{-\pi i \tau - 2\pi i z} \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta10_add_tau (τ z : ℂ) :
    jacobiTheta10 τ (z + τ) = cexp (-π * I * τ - 2 * π * I * z) * jacobiTheta10 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta10_eq_theta10 hτ] using PaperLib.UpperHalfPlane.theta10_add_tau ⟨τ, hτ⟩ z
  · simp [jacobiTheta10, hτ]

/-- Quasi-periodicity:
$\vartheta_{11}(\tau, z + \tau) = -e^{-\pi i \tau - 2\pi i z} \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta11_add_tau (τ z : ℂ) :
    jacobiTheta11 τ (z + τ) = -cexp (-π * I * τ - 2 * π * I * z) * jacobiTheta11 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta11_eq_theta11 hτ] using PaperLib.UpperHalfPlane.theta11_add_tau ⟨τ, hτ⟩ z
  · simp [jacobiTheta11, hτ]

/-- Quasi-periodicity under $z \mapsto z + n \tau$ for $\vartheta_{00}$. -/
theorem jacobiTheta00_add_int_mul_tau (τ z : ℂ) (n : ℤ) :
    jacobiTheta00 τ (z + n * τ) =
      cexp (-π * I * (n : ℂ) ^ 2 * τ - 2 * π * I * n * z) * jacobiTheta00 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta00_eq_theta00 hτ] using
      PaperLib.UpperHalfPlane.theta00_add_int_mul_tau_add_int ⟨τ, hτ⟩ z n 0
  · simp [jacobiTheta00, hτ]

/-- Quasi-periodicity under $z \mapsto z + n \tau$ for $\vartheta_{01}$. -/
theorem jacobiTheta01_add_int_mul_tau (τ z : ℂ) (n : ℤ) :
    jacobiTheta01 τ (z + n * τ) = (-1 : ℂ) ^ n *
      cexp (-π * I * (n : ℂ) ^ 2 * τ - 2 * π * I * n * z) * jacobiTheta01 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta01_eq_theta01 hτ] using
      PaperLib.UpperHalfPlane.theta01_add_int_mul_tau_add_int ⟨τ, hτ⟩ z n 0
  · simp [jacobiTheta01, hτ]

/-- Quasi-periodicity under $z \mapsto z + n \tau$ for $\vartheta_{10}$. -/
theorem jacobiTheta10_add_int_mul_tau (τ z : ℂ) (n : ℤ) :
    jacobiTheta10 τ (z + n * τ) =
      cexp (-π * I * (n : ℂ) ^ 2 * τ - 2 * π * I * n * z) * jacobiTheta10 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta10_eq_theta10 hτ] using
      PaperLib.UpperHalfPlane.theta10_add_int_mul_tau_add_int ⟨τ, hτ⟩ z n 0
  · simp [jacobiTheta10, hτ]

/-- Quasi-periodicity under $z \mapsto z + n \tau$ for $\vartheta_{11}$. -/
theorem jacobiTheta11_add_int_mul_tau (τ z : ℂ) (n : ℤ) :
    jacobiTheta11 τ (z + n * τ) = (-1 : ℂ) ^ n *
      cexp (-π * I * (n : ℂ) ^ 2 * τ - 2 * π * I * n * z) * jacobiTheta11 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta11_eq_theta11 hτ] using
      PaperLib.UpperHalfPlane.theta11_add_int_mul_tau_add_int ⟨τ, hτ⟩ z n 0
  · simp [jacobiTheta11, hτ]

/-- Half-tau shift:
$\vartheta_{00}(\tau, z + \tau/2) = e^{-\pi i \tau / 4 - \pi i z} \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta00_add_half_tau (τ z : ℂ) :
    jacobiTheta00 τ (z + τ / 2) = cexp (-π * I * τ / 4 - π * I * z) * jacobiTheta10 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta00_eq_theta00 hτ, jacobiTheta10_eq_theta10 hτ] using
      PaperLib.UpperHalfPlane.theta00_add_half_tau ⟨τ, hτ⟩ z
  · simp [jacobiTheta00, jacobiTheta10, hτ]

/-- Half-tau shift:
$\vartheta_{01}(\tau, z + \tau/2) = -i e^{-\pi i \tau / 4 - \pi i z} \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta01_add_half_tau (τ z : ℂ) :
    jacobiTheta01 τ (z + τ / 2) =
      -I * cexp (-π * I * τ / 4 - π * I * z) * jacobiTheta11 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta01_eq_theta01 hτ, jacobiTheta11_eq_theta11 hτ] using
      PaperLib.UpperHalfPlane.theta01_add_half_tau ⟨τ, hτ⟩ z
  · simp [jacobiTheta01, jacobiTheta11, hτ]

/-- Half-tau shift:
$\vartheta_{10}(\tau, z + \tau/2) = e^{-\pi i \tau / 4 - \pi i z} \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta10_add_half_tau (τ z : ℂ) :
    jacobiTheta10 τ (z + τ / 2) = cexp (-π * I * τ / 4 - π * I * z) * jacobiTheta00 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta10_eq_theta10 hτ, jacobiTheta00_eq_theta00 hτ] using
      PaperLib.UpperHalfPlane.theta10_add_half_tau ⟨τ, hτ⟩ z
  · simp [jacobiTheta10, jacobiTheta00, hτ]

/-- Half-tau shift:
$\vartheta_{11}(\tau, z + \tau/2) = -i e^{-\pi i \tau / 4 - \pi i z} \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta11_add_half_tau (τ z : ℂ) :
    jacobiTheta11 τ (z + τ / 2) =
      -I * cexp (-π * I * τ / 4 - π * I * z) * jacobiTheta01 τ z := by
  by_cases hτ : 0 < τ.im
  · simpa [jacobiTheta11_eq_theta11 hτ, jacobiTheta01_eq_theta01 hτ] using
      PaperLib.UpperHalfPlane.theta11_add_half_tau ⟨τ, hτ⟩ z
  · simp [jacobiTheta11, jacobiTheta01, hτ]

/-- Negative half-tau shift:
$\vartheta_{00}(\tau, z - \tau/2) = e^{-\pi i \tau / 4 + \pi i z} \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta00_sub_half_tau (τ z : ℂ) :
    jacobiTheta00 τ (z - τ / 2) = cexp (-π * I * τ / 4 + π * I * z) * jacobiTheta10 τ z := by
  have h := jacobiTheta00_add_half_tau τ (-z)
  rw [show -z + τ / 2 = -(z - τ / 2) by ring, jacobiTheta00_neg, jacobiTheta10_neg] at h
  convert h using 3; ring

/-- Negative half-tau shift:
$\vartheta_{01}(\tau, z - \tau/2) = i e^{-\pi i \tau / 4 + \pi i z} \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta01_sub_half_tau (τ z : ℂ) :
    jacobiTheta01 τ (z - τ / 2) =
      I * cexp (-π * I * τ / 4 + π * I * z) * jacobiTheta11 τ z := by
  have h := jacobiTheta01_add_half_tau τ (-z)
  rw [show -z + τ / 2 = -(z - τ / 2) by ring, jacobiTheta01_neg, jacobiTheta11_neg] at h
  rw [h, show -π * I * τ / 4 - π * I * -z = -π * I * τ / 4 + π * I * z by ring]; ring

/-- Negative half-tau shift:
$\vartheta_{10}(\tau, z - \tau/2) = e^{-\pi i \tau / 4 + \pi i z} \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta10_sub_half_tau (τ z : ℂ) :
    jacobiTheta10 τ (z - τ / 2) = cexp (-π * I * τ / 4 + π * I * z) * jacobiTheta00 τ z := by
  have h := jacobiTheta10_add_half_tau τ (-z)
  rw [show -z + τ / 2 = -(z - τ / 2) by ring, jacobiTheta10_neg, jacobiTheta00_neg] at h
  convert h using 3; ring

/-- Negative half-tau shift:
$\vartheta_{11}(\tau, z - \tau/2) = i e^{-\pi i \tau / 4 + \pi i z} \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta11_sub_half_tau (τ z : ℂ) :
    jacobiTheta11 τ (z - τ / 2) =
      I * cexp (-π * I * τ / 4 + π * I * z) * jacobiTheta01 τ z := by
  have h := jacobiTheta11_add_half_tau τ (-z)
  rw [show -z + τ / 2 = -(z - τ / 2) by ring, jacobiTheta11_neg, jacobiTheta01_neg] at h
  rw [show jacobiTheta11 τ (z - τ / 2) = -(-jacobiTheta11 τ (z - τ / 2)) by ring, h,
    show -π * I * τ / 4 - π * I * -z = -π * I * τ / 4 + π * I * z by ring]; ring

/-! ### 3. Jacobi Triple Product, Derivative at Zero, and Zero Loci -/

/-- **Jacobi triple product formula for $\vartheta_{11}$** in terms of Dedekind's $\eta$ and
`TauCeti.qTheta`. -/
theorem jacobiTheta11_eq_exp_mul_eta_mul_qTheta {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta11 τ z =
      -I * cexp (π * I * τ / 6 - π * I * z) * η τ *
        TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) := by
  rw [jacobiTheta11_eq_theta11 hτ]
  exact PaperLib.UpperHalfPlane.theta11_eq_exp_mul_eta_mul_qTheta ⟨τ, hτ⟩ z

/-- **Jacobi triple product formula for $\vartheta_{00}$**. -/
theorem jacobiTheta00_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 τ z =
      ∏' n : ℕ,
        (1 - cexp (2 * π * I * τ) ^ (n + 1)) *
          (1 + cexp (π * I * τ) ^ (2 * n + 1) * cexp (2 * π * I * z)) *
          (1 + cexp (π * I * τ) ^ (2 * n + 1) * (cexp (2 * π * I * z))⁻¹) := by
  rw [jacobiTheta00_eq_theta00 hτ]
  exact PaperLib.UpperHalfPlane.theta00_eq_tprod ⟨τ, hτ⟩ z

/-- **Jacobi triple product formula for $\vartheta_{01}$**. -/
theorem jacobiTheta01_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 τ z =
      ∏' n : ℕ,
        (1 - cexp (2 * π * I * τ) ^ (n + 1)) *
          (1 - cexp (π * I * τ) ^ (2 * n + 1) * cexp (2 * π * I * z)) *
          (1 - cexp (π * I * τ) ^ (2 * n + 1) * (cexp (2 * π * I * z))⁻¹) := by
  rw [jacobiTheta01_eq_theta01 hτ]
  exact PaperLib.UpperHalfPlane.theta01_eq_tprod ⟨τ, hτ⟩ z

/-- **Jacobi triple product formula for $\vartheta_{11}$** as a single infinite product. -/
theorem jacobiTheta11_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta11 τ z =
      -I * cexp (π * I * τ / 4 - π * I * z) * (1 - cexp (2 * π * I * z)) *
        ∏' n : ℕ,
          (1 - cexp (2 * π * I * τ) ^ (n + 1)) *
            (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * z)) *
            (1 - cexp (2 * π * I * τ) ^ (n + 1) * (cexp (2 * π * I * z))⁻¹) := by
  rw [jacobiTheta11_eq_theta11 hτ]
  exact PaperLib.UpperHalfPlane.theta11_eq_tprod ⟨τ, hτ⟩ z

/-- **Jacobi triple product formula for $\vartheta_{10}$** as a single infinite product. -/
theorem jacobiTheta10_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta10 τ z =
      cexp (π * I * τ / 4 - π * I * z) * (1 + cexp (2 * π * I * z)) *
        ∏' n : ℕ,
          (1 - cexp (2 * π * I * τ) ^ (n + 1)) *
            (1 + cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * z)) *
            (1 + cexp (2 * π * I * τ) ^ (n + 1) * (cexp (2 * π * I * z))⁻¹) := by
  rw [jacobiTheta10_eq_theta10 hτ]
  exact PaperLib.UpperHalfPlane.theta10_eq_tprod ⟨τ, hτ⟩ z

/-- **Trigonometric Jacobi triple product formula for $\vartheta_{11}$**. -/
theorem jacobiTheta11_eq_tprod_alt {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta11 τ z =
      -2 * Complex.sin (π * z) * cexp (π * I * τ / 4) *
        ∏' n : ℕ,
          (1 - cexp (2 * π * I * τ) ^ (n + 1)) *
            (1 - 2 * cexp (2 * π * I * τ) ^ (n + 1) * Complex.cos (2 * π * z) +
              cexp (2 * π * I * τ) ^ (2 * (n + 1))) := by
  rw [jacobiTheta11_eq_theta11 hτ]
  exact PaperLib.UpperHalfPlane.theta11_eq_tprod_alt ⟨τ, hτ⟩ z

/-- Derivative of $z \mapsto \vartheta_{11}(\tau, z)$ at $z = 0$:
$\vartheta_{11}'(\tau, 0) = -2\pi \eta(\tau)^3$. -/
theorem hasDerivAt_jacobiTheta11_zero {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (jacobiTheta11 τ) (-2 * π * η τ ^ 3) 0 := by
  simpa only [funext (jacobiTheta11_eq_theta11 hτ)] using
    PaperLib.UpperHalfPlane.hasDerivAt_theta11_zero ⟨τ, hτ⟩

/-- Exact zero locus of $\vartheta_{00}$:
$\vartheta_{00}(\tau, z) = 0 \iff z + (1 + \tau)/2 \in \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem jacobiTheta00_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 τ z = 0 ↔
      z + (1 + τ) / 2 ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  rw [jacobiTheta00_eq_theta00 hτ]
  exact PaperLib.UpperHalfPlane.theta00_eq_zero_iff ⟨τ, hτ⟩ z

/-- Exact zero locus of $\vartheta_{01}$:
$\vartheta_{01}(\tau, z) = 0 \iff z + \tau/2 \in \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem jacobiTheta01_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 τ z = 0 ↔ z + τ / 2 ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  rw [jacobiTheta01_eq_theta01 hτ]
  exact PaperLib.UpperHalfPlane.theta01_eq_zero_iff ⟨τ, hτ⟩ z

/-- Exact zero locus of $\vartheta_{10}$:
$\vartheta_{10}(\tau, z) = 0 \iff z + 1/2 \in \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem jacobiTheta10_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta10 τ z = 0 ↔ z + 1 / 2 ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  rw [jacobiTheta10_eq_theta10 hτ]
  exact PaperLib.UpperHalfPlane.theta10_eq_zero_iff ⟨τ, hτ⟩ z

/-- Exact zero locus of $\vartheta_{11}$:
$\vartheta_{11}(\tau, z) = 0 \iff z \in \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem jacobiTheta11_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta11 τ z = 0 ↔ z ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  rw [jacobiTheta11_eq_theta11 hτ]
  exact PaperLib.UpperHalfPlane.theta11_eq_zero_iff ⟨τ, hτ⟩ z

/-- Nonvanishing of $\vartheta_{00}(\tau, z)$ off $(1+\tau)/2 + (\mathbb{Z}\tau + \mathbb{Z})$. -/
theorem jacobiTheta00_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z + (1 + τ) / 2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    jacobiTheta00 τ z ≠ 0 := (jacobiTheta00_eq_zero_iff hτ z).not.mpr hz

/-- Nonvanishing of $\vartheta_{01}(\tau, z)$ off $\tau/2 + (\mathbb{Z}\tau + \mathbb{Z})$. -/
theorem jacobiTheta01_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z + τ / 2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    jacobiTheta01 τ z ≠ 0 := (jacobiTheta01_eq_zero_iff hτ z).not.mpr hz

/-- Nonvanishing of $\vartheta_{10}(\tau, z)$ off $1/2 + (\mathbb{Z}\tau + \mathbb{Z})$. -/
theorem jacobiTheta10_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z + 1 / 2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    jacobiTheta10 τ z ≠ 0 := (jacobiTheta10_eq_zero_iff hτ z).not.mpr hz

/-- Nonvanishing of $\vartheta_{11}(\tau, z)$ off $\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem jacobiTheta11_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    jacobiTheta11 τ z ≠ 0 := (jacobiTheta11_eq_zero_iff hτ z).not.mpr hz

/-- Nonvanishing of $\vartheta_{00}(\tau, 0) \neq 0$ for $\mathrm{Im}\,\tau > 0$. -/
theorem jacobiTheta00_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta00 τ 0 ≠ 0 := by
  rw [jacobiTheta00_eq_theta00 hτ]
  exact PaperLib.UpperHalfPlane.theta00_zero_ne_zero ⟨τ, hτ⟩

/-- Nonvanishing of $\vartheta_{01}(\tau, 0) \neq 0$ for $\mathrm{Im}\,\tau > 0$. -/
theorem jacobiTheta01_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta01 τ 0 ≠ 0 := by
  rw [jacobiTheta01_eq_theta01 hτ]
  exact PaperLib.UpperHalfPlane.theta01_zero_ne_zero ⟨τ, hτ⟩

/-- Nonvanishing of $\vartheta_{10}(\tau, 0) \neq 0$ for $\mathrm{Im}\,\tau > 0$. -/
theorem jacobiTheta10_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta10 τ 0 ≠ 0 := by
  rw [jacobiTheta10_eq_theta10 hτ]
  exact PaperLib.UpperHalfPlane.theta10_zero_ne_zero ⟨τ, hτ⟩

end ModularForm

end
