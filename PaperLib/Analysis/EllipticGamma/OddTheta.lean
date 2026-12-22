module

public import PaperLib.Analysis.EllipticGamma.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.QTheta
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

/-!
# Additive Odd Jacobi Theta Function, Riemann's Addition Formula, and Appell–Humbert Cocycle

This module develops the additive odd Jacobi theta function
$[u] = q^{u^2 / r - u} \Theta_p(q^{2u})$ with $p = e^{-2\pi i / \tau}$ and
$q = e^{-\pi i / (r \tau)}$ for scale $r \in \mathbb{C}^\times$ and modular parameter
$\tau \in \mathbb{H}$, together with its modular identification via
`TauCeti.qTheta_exp_neg_one_div`, entirety, simple zero lattice
$r \mathbb{Z} + r \tau \mathbb{Z}$, quasi-periodicity, Riemann's three-term addition identity,
and the multivariable Appell–Humbert $1$-cocycle and lattice action on
$\mathbb{C}^M \times \mathbb{C}$.

## Main declarations

* `EllipticGamma.oddTheta`: additive odd Jacobi theta function $[u]$ parameterized by $(r, \tau)$,
  with defining formula `oddTheta_def`, scaling reduction `oddTheta_scale`, modular bridge
  `oddTheta_eq_qTheta` (via `TauCeti.qTheta_exp_neg_one_div`), entirety `differentiable_oddTheta`,
  simple zero derivative `hasDerivAt_oddTheta_zero` and `deriv_oddTheta_zero_ne_zero`, oddness
  `oddTheta_neg`, quasi-periodicity `oddTheta_add_period` and `oddTheta_add_quasiPeriod`, and
  exact zero lattice `oddTheta_eq_zero_iff`.
* `EllipticGamma.oddTheta_riemann_addition`: Riemann's three-term addition identity
  `[u+v][u-v][w+z][w-z] = [u+w][u-w][v+z][v-z] - [u+z][u-z][v+w][v-w]`
  for all $u, v, w, z \in \mathbb{C}$ when $r \ne 0$ and $\mathrm{Im} \tau > 0$.
* `EllipticGamma.latticeShift`, `EllipticGamma.appellHumbertCocycle`,
  `EllipticGamma.appellHumbertAction`: lattice translation $n r + m r \tau \in \mathbb{C}^M$,
  Appell–Humbert $1$-cocycle $e_{n r + m r \tau}(x) = (-1)^{n^T N n} (-e^{\pi i \tau})^{m^T N m}
  e^{\frac{2\pi i}{r} m^T (N x + \xi)}$, and group action on $\mathbb{C}^M \times \mathbb{C}$,
  with normalization `appellHumbertCocycle_zero`, nonvanishing `appellHumbertCocycle_ne_zero`,
  inversion `appellHumbertCocycle_neg`, exact $1$-cocycle identity `appellHumbertCocycle_add`,
  group action associativity `appellHumbertAction_add`, and lattice quasi-periodicity bridge
  `oddTheta_add_lattice`.
* `EllipticGamma.exists_oddTheta_ne_zero_and_eq_zero`,
  `EllipticGamma.exists_appellHumbertCocycle_ne_one_and_eq_one`: domain-authentic positive and
  negative non-vacuity witnesses on $\mathbb{C}$.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

namespace EllipticGamma

/-! ### Additive odd Jacobi theta function -/

section OddTheta

/-- The additive odd Jacobi theta function
$[u] = \exp\!\left(-\frac{\pi i}{r \tau}\left(\frac{u^2}{r} - u\right)\right)
\Theta_{e^{-2\pi i / \tau}}\!\left(e^{-2\pi i u / (r \tau)}\right)$, corresponding to
$[u] = q^{u^2 / r - u} \Theta_p(q^{2u})$ with $q = e^{-\pi i / (r \tau)}$ and
$p = e^{-2\pi i / \tau}$. -/
noncomputable def oddTheta (r τ u : ℂ) : ℂ :=
  cexp (-(π * I / (r * τ)) * (u ^ 2 / r - u)) *
    jacobiThetaProd (cexp (-2 * π * I / τ)) (cexp (-2 * π * I * u / (r * τ)))

/-- Explicit defining formula for `oddTheta`. -/
theorem oddTheta_def (r τ u : ℂ) :
    oddTheta r τ u =
      cexp (-(π * I / (r * τ)) * (u ^ 2 / r - u)) *
        jacobiThetaProd (cexp (-2 * π * I / τ)) (cexp (-2 * π * I * u / (r * τ))) :=
  rfl

private theorem norm_exp_neg_two_pi_I_div_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (-2 * π * I / τ)‖ < 1 := by
  have h := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨-1 / τ, by
    simpa [neg_div, inv_neg] using UpperHalfPlane.im_inv_neg_coe_pos ⟨τ, hτ⟩⟩
  simpa [show 2 * π * I * (-1 / τ) = -2 * π * I / τ by ring] using h

private theorem ne_zero_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) : τ ≠ 0 := by
  intro h0
  simp [h0] at hτ

/-- Scale reduction $[u]_{r, \tau} = [u / r]_{1, \tau}$ for $r \ne 0$. -/
theorem oddTheta_scale {r : ℂ} (hr : r ≠ 0) (τ u : ℂ) :
    oddTheta r τ u = oddTheta 1 τ (u / r) := by
  rw [oddTheta_def, oddTheta_def]
  have h₁ : -(π * I / (r * τ)) * (u ^ 2 / r - u) =
      -(π * I / (1 * τ)) * ((u / r) ^ 2 / 1 - u / r) := by
    field_simp [hr]
  have h₂ : -2 * π * I * u / (r * τ) = -2 * π * I * (u / r) / (1 * τ) := by
    field_simp [hr]
  rw [h₁, h₂]

/-- Vanishing at the origin: $[0] = 0$. -/
@[simp, grind =]
theorem oddTheta_zero (r τ : ℂ) : oddTheta r τ 0 = 0 := by
  simp [oddTheta_def]

/-- Modular identification of `oddTheta` with `TauCeti.qTheta` at nome $e^{2\pi i \tau}$ via
Jacobi's imaginary transformation `TauCeti.qTheta_exp_neg_one_div`. -/
theorem oddTheta_eq_qTheta {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (u : ℂ) :
    oddTheta r τ u =
      -I * cexp (π * I * (1 / 6 / τ + τ / 6)) *
        (∏' n : ℕ, (1 - cexp (-2 * π * I / τ) ^ (n + 1))) *
        cexp (π * I * u / r) *
        TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (-2 * π * I * u / r)) := by
  have hτ₀ : τ ≠ 0 := ne_zero_of_im_pos hτ
  have hmod := TauCeti.qTheta_exp_neg_one_div hτ (-(u / r))
  have hp : 2 * π * I * (-1 / τ) = -2 * π * I / τ := by ring
  have hz : 2 * π * I * (-(u / r) / τ) = -2 * π * I * u / (r * τ) := by
    field_simp [hr, hτ₀]
  have hw : 2 * π * I * (-(u / r)) = -2 * π * I * u / r := by
    field_simp [hr]
  rw [hp, hz, hw] at hmod
  rw [oddTheta_def, jacobiThetaProd_def, hmod]
  have hexp : cexp (-(π * I / (r * τ)) * (u ^ 2 / r - u)) *
      cexp (π * I * (((-(u / r)) ^ 2 + -(u / r) + 1 / 6) / τ + τ / 6 - -(u / r))) =
      cexp (π * I * (1 / 6 / τ + τ / 6)) * cexp (π * I * u / r) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp [hr, hτ₀]
    ring
  calc cexp (-(π * I / (r * τ)) * (u ^ 2 / r - u)) *
        (-I * cexp (π * I * (((-(u / r)) ^ 2 + -(u / r) + 1 / 6) / τ + τ / 6 - -(u / r))) *
          TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (-2 * π * I * u / r)) *
          ∏' n : ℕ, (1 - cexp (-2 * π * I / τ) ^ (n + 1)))
      = -I * (cexp (-(π * I / (r * τ)) * (u ^ 2 / r - u)) *
          cexp (π * I * (((-(u / r)) ^ 2 + -(u / r) + 1 / 6) / τ + τ / 6 - -(u / r)))) *
          (∏' n : ℕ, (1 - cexp (-2 * π * I / τ) ^ (n + 1))) *
          TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (-2 * π * I * u / r)) := by ring
    _ = -I * cexp (π * I * (1 / 6 / τ + τ / 6)) *
          (∏' n : ℕ, (1 - cexp (-2 * π * I / τ) ^ (n + 1))) *
          cexp (π * I * u / r) *
          TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (-2 * π * I * u / r)) := by
        rw [hexp]
        ring

/-- For $r \ne 0$ and $\mathrm{Im} \tau > 0$, the additive odd Jacobi theta function
$u \mapsto [u]$ is entire on $\mathbb{C}$. -/
theorem differentiable_oddTheta {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) :
    Differentiable ℂ (oddTheta r τ) := by
  have hQ : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hfun : oddTheta r τ = fun u ↦
      -I * cexp (π * I * (1 / 6 / τ + τ / 6)) *
        (∏' n : ℕ, (1 - cexp (-2 * π * I / τ) ^ (n + 1))) *
        cexp (π * I * u / r) *
        TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * (-u / r))) := by
    ext u
    rw [oddTheta_eq_qTheta hr hτ u]
    congr 2
    field_simp [hr]
  rw [hfun]
  have htheta : Differentiable ℂ fun u : ℂ ↦
      TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * (-u / r))) :=
    (TauCeti.differentiable_qTheta_exp hQ).comp (differentiable_id.neg.div_const r)
  have hpre : Differentiable ℂ fun u : ℂ ↦
      -I * cexp (π * I * (1 / 6 / τ + τ / 6)) *
        (∏' n : ℕ, (1 - cexp (-2 * π * I / τ) ^ (n + 1))) *
        cexp (π * I * u / r) := by
    fun_prop
  exact hpre.mul htheta

/-- For $r \ne 0$ and $\mathrm{Im} \tau > 0$, the additive odd Jacobi theta function
$u \mapsto [u]$ is continuous on $\mathbb{C}$. -/
theorem continuous_oddTheta {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) :
    Continuous (oddTheta r τ) :=
  (differentiable_oddTheta hr hτ).continuous

/-- Derivative of `oddTheta r τ` at the origin:
$[u]'|_{u=0} =
\frac{2\pi i}{r \tau} \left(\prod_{n=1}^\infty (1 - e^{-2\pi i n / \tau})\right)^3$. -/
theorem hasDerivAt_oddTheta_zero {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) :
    HasDerivAt (oddTheta r τ)
      (2 * π * I / (r * τ) * (∏' n : ℕ, (1 - cexp (-2 * π * I / τ) ^ (n + 1))) ^ 3) 0 := by
  have hp : ‖cexp (-2 * π * I / τ)‖ < 1 := norm_exp_neg_two_pi_I_div_lt_one hτ
  have hpre : DifferentiableAt ℂ
      (fun u : ℂ ↦ cexp (-(π * I / (r * τ)) * (u ^ 2 / r - u))) 0 := by
    fun_prop
  have hexp : HasDerivAt (fun u : ℂ ↦ cexp (-2 * π * I * u / (r * τ)))
      (-2 * π * I / (r * τ)) 0 := by
    have hlin : HasDerivAt (fun u : ℂ ↦ (-2 * π * I / (r * τ)) * u)
        (-2 * π * I / (r * τ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-2 * π * I / (r * τ))
    convert hlin.cexp using 1
    · ext u
      congr 1
      ring
    · simp
  have htheta : HasDerivAt
      (fun u : ℂ ↦ jacobiThetaProd (cexp (-2 * π * I / τ)) (cexp (-2 * π * I * u / (r * τ))))
      (-(∏' n : ℕ, (1 - cexp (-2 * π * I / τ) ^ (n + 1))) ^ 3 * (-2 * π * I / (r * τ))) 0 :=
    (hasDerivAt_jacobiThetaProd_one hp).comp_of_eq (0 : ℂ) hexp (by simp)
  have hmul := hpre.hasDerivAt.mul htheta
  have hscale :
      (-(∏' n : ℕ, (1 - cexp (-2 * π * I / τ) ^ (n + 1))) ^ 3 * (-2 * π * I / (r * τ))) =
        (2 * π * I / (r * τ) * (∏' n : ℕ, (1 - cexp (-2 * π * I / τ) ^ (n + 1))) ^ 3) := by
    field_simp [hr]
  convert hmul using 1
  · ext u
    exact oddTheta_def r τ u
  · simp only [zero_pow two_ne_zero, zero_div, sub_zero, mul_zero, Complex.exp_zero,
      jacobiThetaProd_one, one_mul, zero_add]
    exact hscale.symm

/-- The origin is a simple zero of `oddTheta r τ` whenever $r \ne 0$ and
$\mathrm{Im} \tau > 0$. -/
theorem deriv_oddTheta_zero_ne_zero {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) :
    deriv (oddTheta r τ) 0 ≠ 0 := by
  rw [(hasDerivAt_oddTheta_zero hr hτ).deriv]
  have hτ₀ : τ ≠ 0 := ne_zero_of_im_pos hτ
  have hcoeff : 2 * π * I / (r * τ) ≠ 0 :=
    div_ne_zero (by simp [Real.pi_ne_zero, I_ne_zero]) (mul_ne_zero hr hτ₀)
  exact mul_ne_zero hcoeff
    (pow_ne_zero 3 (TauCeti.tprod_one_sub_pow_ne_zero (norm_exp_neg_two_pi_I_div_lt_one hτ)))

/-- Oddness $[-u] = -[u]$ of the additive Jacobi theta function for all $r, \tau, u \in \mathbb{C}$.
-/
theorem oddTheta_neg (r τ u : ℂ) : oddTheta r τ (-u) = -oddTheta r τ u := by
  by_cases hrt : r * τ = 0
  · rw [oddTheta_def, oddTheta_def, hrt]
    simp [div_zero, Complex.exp_zero, jacobiThetaProd_one]
  · have harg : cexp (-2 * π * I * -u / (r * τ)) = (cexp (-2 * π * I * u / (r * τ)))⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1
      ring
    rw [oddTheta_def, oddTheta_def, harg, jacobiThetaProd_inv _ (exp_ne_zero _)]
    have hexp : cexp (-(π * I / (r * τ)) * ((-u) ^ 2 / r - -u)) *
        -(cexp (-2 * π * I * u / (r * τ)))⁻¹ =
        -cexp (-(π * I / (r * τ)) * (u ^ 2 / r - u)) := by
      rw [mul_neg, ← Complex.exp_neg, ← Complex.exp_add]
      congr 2
      field_simp [hrt]
      ring
    calc cexp (-(π * I / (r * τ)) * ((-u) ^ 2 / r - -u)) *
          (-(cexp (-2 * π * I * u / (r * τ)))⁻¹ *
            jacobiThetaProd (cexp (-2 * π * I / τ)) (cexp (-2 * π * I * u / (r * τ))))
        = (cexp (-(π * I / (r * τ)) * ((-u) ^ 2 / r - -u)) *
            -(cexp (-2 * π * I * u / (r * τ)))⁻¹) *
            jacobiThetaProd (cexp (-2 * π * I / τ)) (cexp (-2 * π * I * u / (r * τ))) := by ring
      _ = -(cexp (-(π * I / (r * τ)) * (u ^ 2 / r - u)) *
            jacobiThetaProd (cexp (-2 * π * I / τ)) (cexp (-2 * π * I * u / (r * τ)))) := by
          rw [hexp]
          ring

/-- First quasi-periodicity $[u + r] = -[u]$ for $r \ne 0$ and $\mathrm{Im} \tau > 0$. -/
theorem oddTheta_add_period {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (u : ℂ) :
    oddTheta r τ (u + r) = -oddTheta r τ u := by
  have hτ₀ : τ ≠ 0 := ne_zero_of_im_pos hτ
  have hp : ‖cexp (-2 * π * I / τ)‖ < 1 := norm_exp_neg_two_pi_I_div_lt_one hτ
  have harg : cexp (-2 * π * I * (u + r) / (r * τ)) =
      cexp (-2 * π * I / τ) * cexp (-2 * π * I * u / (r * τ)) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp [hr, hτ₀]
    ring
  rw [oddTheta_def, oddTheta_def, harg, jacobiThetaProd_mul_left hp (exp_ne_zero _) (exp_ne_zero _)]
  have hexp : cexp (-(π * I / (r * τ)) * ((u + r) ^ 2 / r - (u + r))) *
      -(cexp (-2 * π * I * u / (r * τ)))⁻¹ =
      -cexp (-(π * I / (r * τ)) * (u ^ 2 / r - u)) := by
    rw [mul_neg, ← Complex.exp_neg, ← Complex.exp_add]
    congr 2
    field_simp [hr, hτ₀]
    ring
  calc cexp (-(π * I / (r * τ)) * ((u + r) ^ 2 / r - (u + r))) *
        (-(cexp (-2 * π * I * u / (r * τ)))⁻¹ *
          jacobiThetaProd (cexp (-2 * π * I / τ)) (cexp (-2 * π * I * u / (r * τ))))
      = (cexp (-(π * I / (r * τ)) * ((u + r) ^ 2 / r - (u + r))) *
          -(cexp (-2 * π * I * u / (r * τ)))⁻¹) *
          jacobiThetaProd (cexp (-2 * π * I / τ)) (cexp (-2 * π * I * u / (r * τ))) := by ring
    _ = -(cexp (-(π * I / (r * τ)) * (u ^ 2 / r - u)) *
          jacobiThetaProd (cexp (-2 * π * I / τ)) (cexp (-2 * π * I * u / (r * τ)))) := by
        rw [hexp]
        ring

/-- Second quasi-periodicity $[u + r \tau] = -e^{-\pi i \tau} e^{-2\pi i u / r} [u]$ for
$r \ne 0$ and $\mathrm{Im} \tau > 0$. -/
theorem oddTheta_add_quasiPeriod {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (u : ℂ) :
    oddTheta r τ (u + r * τ) =
      -cexp (-π * I * τ) * cexp (-2 * π * I * u / r) * oddTheta r τ u := by
  have hτ₀ : τ ≠ 0 := ne_zero_of_im_pos hτ
  have harg : cexp (-2 * π * I * (u + r * τ) / (r * τ)) = cexp (-2 * π * I * u / (r * τ)) := by
    rw [show -2 * π * I * (u + r * τ) / (r * τ) = -2 * π * I * u / (r * τ) + -(2 * π * I) by
      field_simp [hr, hτ₀]; ring, Complex.exp_add, Complex.exp_neg, exp_two_pi_mul_I, inv_one,
      mul_one]
  have hexp : cexp (-(π * I / (r * τ)) * ((u + r * τ) ^ 2 / r - (u + r * τ))) =
      -cexp (-π * I * τ) * cexp (-2 * π * I * u / r) *
        cexp (-(π * I / (r * τ)) * (u ^ 2 / r - u)) := by
    rw [show -(π * I / (r * τ)) * ((u + r * τ) ^ 2 / r - (u + r * τ)) =
        π * I + (-π * I * τ) + (-2 * π * I * u / r) + -(π * I / (r * τ)) * (u ^ 2 / r - u) by
      field_simp [hr, hτ₀]; ring]
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, exp_pi_mul_I]
    ring
  rw [oddTheta_def, oddTheta_def, harg, hexp]
  ring

/-- Exact zero lattice characterization of `oddTheta`: for $r \ne 0$ and
$\mathrm{Im} \tau > 0$, $[u] = 0$ if and only if $u = m r + n r \tau$ for some
$m, n \in \mathbb{Z}$. -/
theorem oddTheta_eq_zero_iff {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (u : ℂ) :
    oddTheta r τ u = 0 ↔ ∃ m n : ℤ, u = (m : ℂ) * r + (n : ℂ) * r * τ := by
  have hτ₀ : τ ≠ 0 := ne_zero_of_im_pos hτ
  have hp : ‖cexp (-2 * π * I / τ)‖ < 1 := norm_exp_neg_two_pi_I_div_lt_one hτ
  rw [oddTheta_def, mul_eq_zero, or_iff_right (exp_ne_zero _),
    jacobiThetaProd_eq_zero_iff hp (exp_ne_zero _)]
  constructor
  · rintro ⟨m, hm⟩
    rw [← exp_intCast_mul] at hm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hm
    refine ⟨m, -n, ?_⟩
    have hrt : r * τ ≠ 0 := mul_ne_zero hr hτ₀
    have h' := congrArg (· * (r * τ)) hn
    field_simp [hr, hτ₀, hrt] at h'
    push_cast
    linear_combination -h'
  · rintro ⟨m, n, rfl⟩
    refine ⟨m, ?_⟩
    rw [← exp_intCast_mul]
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨-n, ?_⟩
    push_cast
    field_simp [hr, hτ₀]
    ring

/-- The half-period $r / 2$ is not a zero of `oddTheta r τ` whenever $r \ne 0$ and
$\mathrm{Im} \tau > 0$. -/
theorem oddTheta_ne_zero_half_period {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) :
    oddTheta r τ (r / 2) ≠ 0 := by
  rw [ne_eq, oddTheta_eq_zero_iff hr hτ]
  rintro ⟨m, n, hmn⟩
  have hdiv : (1 / 2 : ℂ) = (m : ℂ) + (n : ℂ) * τ := by
    apply mul_right_cancel₀ hr
    calc (1 / 2 : ℂ) * r = r / 2 := by ring
      _ = (m : ℂ) * r + (n : ℂ) * r * τ := hmn
      _ = ((m : ℂ) + (n : ℂ) * τ) * r := by ring
  have him : (0 : ℝ) = (n : ℝ) * τ.im := by
    have h := congrArg Complex.im hdiv
    simpa [Complex.add_im, Complex.mul_im] using h
  have hn0 : (n : ℝ) = 0 := (mul_eq_zero.mp him.symm).resolve_right hτ.ne'
  have hre : (1 / 2 : ℝ) = (m : ℝ) := by
    have h := congrArg Complex.re hdiv
    simpa [hn0, Complex.add_re, Complex.mul_re] using h
  have h2m : (2 * m : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℝ) * (m : ℝ) = 1 by linarith)
  omega

end OddTheta

/-! ### Riemann's three-term addition identity -/

section RiemannAddition

private theorem oddTheta_one_add_one {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    oddTheta 1 τ (u + 1) = -oddTheta 1 τ u :=
  oddTheta_add_period one_ne_zero hτ u

private theorem oddTheta_one_add_tau {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    oddTheta 1 τ (u + τ) = -cexp (-π * I * τ) * cexp (-2 * π * I * u) * oddTheta 1 τ u := by
  simpa using oddTheta_add_quasiPeriod one_ne_zero hτ u

private theorem oddTheta_one_pair_add_one {τ : ℂ} (hτ : 0 < τ.im) (u a : ℂ) :
    oddTheta 1 τ (u + 1 + a) * oddTheta 1 τ (u + 1 - a) =
      oddTheta 1 τ (u + a) * oddTheta 1 τ (u - a) := by
  rw [show u + 1 + a = (u + a) + 1 by ring, show u + 1 - a = (u - a) + 1 by ring,
    oddTheta_one_add_one hτ, oddTheta_one_add_one hτ]
  ring

private theorem oddTheta_one_pair_add_tau {τ : ℂ} (hτ : 0 < τ.im) (u a : ℂ) :
    oddTheta 1 τ (u + τ + a) * oddTheta 1 τ (u + τ - a) =
      cexp (-2 * π * I * τ - 4 * π * I * u) * (oddTheta 1 τ (u + a) * oddTheta 1 τ (u - a)) := by
  rw [show u + τ + a = (u + a) + τ by ring, show u + τ - a = (u - a) + τ by ring,
    oddTheta_one_add_tau hτ, oddTheta_one_add_tau hτ]
  have hexp : (-cexp (-π * I * τ) * cexp (-2 * π * I * (u + a))) *
      (-cexp (-π * I * τ) * cexp (-2 * π * I * (u - a))) =
      cexp (-2 * π * I * τ - 4 * π * I * u) := by
    calc (-cexp (-π * I * τ) * cexp (-2 * π * I * (u + a))) *
          (-cexp (-π * I * τ) * cexp (-2 * π * I * (u - a)))
        = (cexp (-π * I * τ) * cexp (-π * I * τ)) *
            (cexp (-2 * π * I * (u + a)) * cexp (-2 * π * I * (u - a))) := by ring
      _ = cexp (-2 * π * I * τ - 4 * π * I * u) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          ring
  calc -cexp (-π * I * τ) * cexp (-2 * π * I * (u + a)) * oddTheta 1 τ (u + a) *
        (-cexp (-π * I * τ) * cexp (-2 * π * I * (u - a)) * oddTheta 1 τ (u - a))
      = ((-cexp (-π * I * τ) * cexp (-2 * π * I * (u + a))) *
          (-cexp (-π * I * τ) * cexp (-2 * π * I * (u - a)))) *
          (oddTheta 1 τ (u + a) * oddTheta 1 τ (u - a)) := by ring
    _ = cexp (-2 * π * I * τ - 4 * π * I * u) *
          (oddTheta 1 τ (u + a) * oddTheta 1 τ (u - a)) := by rw [hexp]

private theorem oddTheta_one_eq_zero_iff_mem_lattice {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    oddTheta 1 τ u = 0 ↔ u ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  rw [oddTheta_eq_zero_iff one_ne_zero hτ u, PeriodPair.mem_lattice]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by ring⟩
  · rintro ⟨n, m, rfl⟩
    exact ⟨m, n, by ring⟩

private theorem oddTheta_riemann_addition_one_generic {τ : ℂ} (hτ : 0 < τ.im) {v w z : ℂ}
    (hw2 : 2 * w ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hvw₁ : v + w ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hvw₂ : v - w ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (u : ℂ) :
    oddTheta 1 τ (u + v) * oddTheta 1 τ (u - v) * oddTheta 1 τ (w + z) * oddTheta 1 τ (w - z) -
      oddTheta 1 τ (u + w) * oddTheta 1 τ (u - w) * oddTheta 1 τ (v + z) * oddTheta 1 τ (v - z) +
      oddTheta 1 τ (u + z) * oddTheta 1 τ (u - z) * oddTheta 1 τ (v + w) *
        oddTheta 1 τ (v - w) = 0 := by
  classical
  set L := UpperHalfPlane.periodPair ⟨τ, hτ⟩ with hL
  have hω₁ : L.ω₁ = τ := by rw [hL, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.coe_mk]
  have hω₂ : L.ω₂ = 1 := by rw [hL, UpperHalfPlane.periodPair_ω₂]
  set θ := oddTheta 1 τ
  have hθdiff : Differentiable ℂ θ := differentiable_oddTheta one_ne_zero hτ
  have hθ0 : θ 0 = 0 := oddTheta_zero 1 τ
  have hθd0 : deriv θ 0 ≠ 0 := deriv_oddTheta_zero_ne_zero one_ne_zero hτ
  have hθzero : ∀ x : ℂ, θ x = 0 ↔ x ∈ L.lattice := oddTheta_one_eq_zero_iff_mem_lattice hτ
  let F : ℂ → ℂ := fun x ↦
    θ (x + v) * θ (x - v) * θ (w + z) * θ (w - z) -
      θ (x + w) * θ (x - w) * θ (v + z) * θ (v - z) +
      θ (x + z) * θ (x - z) * θ (v + w) * θ (v - w)
  let D : ℂ → ℂ := fun x ↦ θ (x + w) * θ (x - w)
  have hFdiff : Differentiable ℂ F := by
    have hp (a : ℂ) : Differentiable ℂ fun x ↦ θ (x + a) * θ (x - a) :=
      (hθdiff.comp (differentiable_id.add_const a)).mul
        (hθdiff.comp (differentiable_id.sub_const a))
    exact (((hp v).mul_const _).mul_const _).sub (((hp w).mul_const _).mul_const _) |>.add
      (((hp z).mul_const _).mul_const _)
  have hDdiff : Differentiable ℂ D :=
    (hθdiff.comp (differentiable_id.add_const w)).mul (hθdiff.comp (differentiable_id.sub_const w))
  have hF1 : ∀ x, F (x + 1) = F x := fun x ↦ by
    simp only [F]
    rw [oddTheta_one_pair_add_one hτ x v, oddTheta_one_pair_add_one hτ x w,
      oddTheta_one_pair_add_one hτ x z]
  have hD1 : ∀ x, D (x + 1) = D x := fun x ↦ oddTheta_one_pair_add_one hτ x w
  have hFτ : ∀ x, F (x + τ) = cexp (-2 * π * I * τ - 4 * π * I * x) * F x := fun x ↦ by
    simp only [F]
    rw [oddTheta_one_pair_add_tau hτ x v, oddTheta_one_pair_add_tau hτ x w,
      oddTheta_one_pair_add_tau hτ x z]
    ring
  have hDτ : ∀ x, D (x + τ) = cexp (-2 * π * I * τ - 4 * π * I * x) * D x := fun x ↦
    oddTheta_one_pair_add_tau hτ x w
  have hθneg (x : ℂ) : θ (-x) = -θ x := oddTheta_neg 1 τ x
  have hFw : F w = 0 := by
    simp only [F, sub_self, hθ0, mul_zero, zero_mul, sub_zero]
    rw [show w - v = -(v - w) by ring, hθneg (v - w), show w + v = v + w by ring]
    ring
  have hFnegw : F (-w) = 0 := by
    simp only [F, neg_add_cancel, hθ0, zero_mul, sub_zero]
    rw [show -w + v = v - w by ring, show -w - v = -(v + w) by ring, hθneg (v + w),
      show -w + z = -(w - z) by ring, hθneg (w - z),
      show -w - z = -(w + z) by ring, hθneg (w + z)]
    ring
  have hFv : F v = 0 := by
    simp only [F, sub_self, hθ0, mul_zero, zero_mul, zero_sub]
    ring
  have hDw : D w = 0 := by simp [D, hθ0]
  have hDnegw : D (-w) = 0 := by simp [D, hθ0]
  have hθ2w : θ (2 * w) ≠ 0 := fun h ↦ hw2 ((hθzero (2 * w)).mp h)
  have hθneg2w : θ (-2 * w) ≠ 0 := by
    rw [show -2 * w = -(2 * w) by ring, hθneg (2 * w)]
    exact neg_ne_zero.mpr hθ2w
  have hdDw : HasDerivAt D (θ (2 * w) * deriv θ 0) w := by
    have hg₁ : HasDerivAt (fun x : ℂ ↦ x + w) 1 w := by
      simpa using (hasDerivAt_id w).add_const w
    have hg₂ : HasDerivAt (fun x : ℂ ↦ x - w) 1 w := by
      simpa using (hasDerivAt_id w).sub_const w
    have h₁ : HasDerivAt (fun x ↦ θ (x + w)) (deriv θ (w + w)) w := by
      have h' := (hθdiff (w + w)).hasDerivAt.comp_of_eq w hg₁ rfl
      exact h'.congr_deriv (mul_one _)
    have h₂ : HasDerivAt (fun x ↦ θ (x - w)) (deriv θ 0) w := by
      have h' := (hθdiff 0).hasDerivAt.comp_of_eq w hg₂ (sub_self w).symm
      exact h'.congr_deriv (mul_one _)
    convert h₁.mul h₂ using 1
    simp [hθ0, show w + w = 2 * w by ring]
  have hdDnegw : HasDerivAt D (deriv θ 0 * θ (-2 * w)) (-w) := by
    have hg₃ : HasDerivAt (fun x : ℂ ↦ x + w) 1 (-w) := by
      simpa using (hasDerivAt_id (-w)).add_const w
    have hg₄ : HasDerivAt (fun x : ℂ ↦ x - w) 1 (-w) := by
      simpa using (hasDerivAt_id (-w)).sub_const w
    have h₁ : HasDerivAt (fun x ↦ θ (x + w)) (deriv θ 0) (-w) := by
      have h' := (hθdiff 0).hasDerivAt.comp_of_eq (-w) hg₃ (neg_add_cancel w).symm
      exact h'.congr_deriv (mul_one _)
    have h₂ : HasDerivAt (fun x ↦ θ (x - w)) (deriv θ (-w - w)) (-w) := by
      have h' := (hθdiff (-w - w)).hasDerivAt.comp (-w) hg₄
      exact h'.congr_deriv (mul_one _)
    convert h₁.mul h₂ using 1
    simp [hθ0, show -w - w = -2 * w by ring]
  have hdDw_ne : θ (2 * w) * deriv θ 0 ≠ 0 := mul_ne_zero hθ2w hθd0
  have hdDnegw_ne : deriv θ 0 * θ (-2 * w) ≠ 0 := mul_ne_zero hθd0 hθneg2w
  let S₁ : Set ℂ := {x | x - w ∈ L.lattice}
  let S₂ : Set ℂ := {x | x + w ∈ L.lattice}
  have hS₁_closed : IsClosed S₁ := L.isClosed_lattice.preimage (continuous_id.sub continuous_const)
  have hS₂_closed : IsClosed S₂ := L.isClosed_lattice.preimage (continuous_id.add continuous_const)
  have hS₁_add (l : ℂ) (hl : l ∈ L.lattice) (x : ℂ) : x + l ∈ S₁ ↔ x ∈ S₁ := by
    simp only [S₁, Set.mem_ofPred_eq, add_sub_right_comm, L.lattice.add_mem_iff_left hl]
  have hS₂_add (l : ℂ) (hl : l ∈ L.lattice) (x : ℂ) : x + l ∈ S₂ ↔ x ∈ S₂ := by
    simp only [S₂, Set.mem_ofPred_eq, add_right_comm, L.lattice.add_mem_iff_left hl]
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hw2 <| by
    have hsub : (x + w) - (x - w) ∈ L.lattice := L.lattice.sub_mem hx₂ hx₁
    simpa [two_mul] using hsub
  have hDne : ∀ x, x ∉ S₁ → x ∉ S₂ → D x ≠ 0 := fun x hx₁ hx₂ h0 ↦ by
    rcases mul_eq_zero.mp h0 with h | h
    · exact hx₂ ((hθzero (x + w)).mp h)
    · exact hx₁ ((hθzero (x - w)).mp h)
  let c₁ : ℂ := deriv F w / (θ (2 * w) * deriv θ 0)
  let c₂ : ℂ := deriv F (-w) / (deriv θ 0 * θ (-2 * w))
  let H : ℂ → ℂ := fun x ↦ if x ∈ S₁ then c₁ else if x ∈ S₂ then c₂ else F x / D x
  have hper₁ : Function.Periodic H 1 := fun x ↦ by
    have h1L : (1 : ℂ) ∈ L.lattice := hω₂ ▸ L.ω₂_mem_lattice
    simp only [H, hS₁_add 1 h1L, hS₂_add 1 h1L, hF1, hD1]
  have hperτ : Function.Periodic H τ := fun x ↦ by
    have hτL : τ ∈ L.lattice := hω₁ ▸ L.ω₁_mem_lattice
    simp only [H, hS₁_add τ hτL, hS₂_add τ hτL, hFτ, hDτ,
      mul_div_mul_left _ _ (exp_ne_zero _)]
  have hperL : ∀ l ∈ L.lattice, Function.Periodic H l := fun l hl ↦ by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hl
    rw [hω₁, hω₂]
    exact hperτ.int_mul_add_int_mul hper₁ m n
  have hHw : DifferentiableAt ℂ H w := by
    have hwS₁ : w ∈ S₁ := by simp [S₁, L.lattice.zero_mem]
    have hwS₂ : w ∉ S₂ := Set.disjoint_left.mp hdisj hwS₁
    have hev₁ : ∀ᶠ x in 𝓝[≠] w, x ∉ S₁ := by
      have h0 := L.eventually_notMem_lattice 0
      have hlim : Tendsto (fun x : ℂ ↦ x - w) (𝓝[≠] w) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous fun x : ℂ ↦ x - w := continuous_id.sub continuous_const
          simpa using (hc.tendsto w).mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun x hx ↦ sub_ne_zero.mpr hx
      exact hlim.eventually h0
    have hev₂ : ∀ᶠ x in 𝓝[≠] w, x ∉ S₂ :=
      nhdsWithin_le_nhds (hS₂_closed.isOpen_compl.mem_nhds hwS₂)
    refine TauCeti.differentiableAt_of_eventuallyEq_div (c := c₁) (hFdiff.analyticAt w)
      (hDdiff.analyticAt w) hFw hDw ?_ hdDw hdDw_ne ?_ ?_
    · dsimp only [c₁]
      rw [div_mul_cancel₀ _ hdDw_ne]
      exact (hFdiff w).hasDerivAt
    · simp [H, hwS₁]
    · filter_upwards [hev₁, hev₂] with x hx₁ hx₂
      simp [H, hx₁, hx₂]
  have hHnegw : DifferentiableAt ℂ H (-w) := by
    have hnegwS₂ : -w ∈ S₂ := by simp [S₂, L.lattice.zero_mem]
    have hnegwS₁ : -w ∉ S₁ := Set.disjoint_right.mp hdisj hnegwS₂
    have hev₂ : ∀ᶠ x in 𝓝[≠] (-w), x ∉ S₂ := by
      have h0 := L.eventually_notMem_lattice 0
      have hlim : Tendsto (fun x : ℂ ↦ x + w) (𝓝[≠] (-w)) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous fun x : ℂ ↦ x + w := continuous_id.add continuous_const
          simpa using (hc.tendsto (-w)).mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun x hx h0 ↦
            hx (eq_neg_of_add_eq_zero_left h0)
      exact hlim.eventually h0
    have hev₁ : ∀ᶠ x in 𝓝[≠] (-w), x ∉ S₁ :=
      nhdsWithin_le_nhds (hS₁_closed.isOpen_compl.mem_nhds hnegwS₁)
    refine TauCeti.differentiableAt_of_eventuallyEq_div (c := c₂) (hFdiff.analyticAt (-w))
      (hDdiff.analyticAt (-w)) hFnegw hDnegw ?_ hdDnegw hdDnegw_ne ?_ ?_
    · dsimp only [c₂]
      rw [div_mul_cancel₀ _ hdDnegw_ne]
      exact (hFdiff (-w)).hasDerivAt
    · simp [H, hnegwS₁, hnegwS₂]
    · filter_upwards [hev₁, hev₂] with x hx₁ hx₂
      simp [H, hx₁, hx₂]
  have hHdiff : Differentiable ℂ H := fun x ↦ by
    by_cases hx₁ : x ∈ S₁
    · have hl : x - w ∈ L.lattice := hx₁
      have hcomp : H = fun y ↦ H (y - (x - w)) := funext fun y ↦ by
        rw [← hperL (x - w) hl (y - (x - w)), sub_add_cancel]
      rw [hcomp]
      exact differentiableAt_comp_sub_const.mpr (by simpa [sub_sub_cancel] using hHw)
    · by_cases hx₂ : x ∈ S₂
      · have hl : x + w ∈ L.lattice := hx₂
        have hcomp : H = fun y ↦ H (y - (x + w)) := funext fun y ↦ by
          rw [← hperL (x + w) hl (y - (x + w)), sub_add_cancel]
        rw [hcomp]
        exact differentiableAt_comp_sub_const.mpr (by simpa [sub_add_cancel_left] using hHnegw)
      · refine ((hFdiff x).div (hDdiff x) (hDne x hx₁ hx₂)).congr_of_eventuallyEq ?_
        have hopen : IsOpen (S₁ ∪ S₂)ᶜ := (hS₁_closed.union hS₂_closed).isOpen_compl
        filter_upwards [hopen.mem_nhds (by simp [hx₁, hx₂])] with y hy
        simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hy
        simp [H, hy.1, hy.2]
  have hconst : ∀ x : ℂ, H x = 0 := fun x ↦ by
    have heq := hHdiff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L.lattice H hHdiff.continuous
        fun y l hl ↦ hperL l hl y).isBounded x v
    have hHv : H v = 0 := by
      have hv₁ : v ∉ S₁ := hvw₂
      have hv₂ : v ∉ S₂ := hvw₁
      simp [H, hv₁, hv₂, hFv]
    rwa [hHv] at heq
  have hoff : ∀ x ∈ (S₁ ∪ S₂)ᶜ, F x = 0 := fun x hx ↦ by
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hx
    have h0 := hconst x
    simp only [H, hx.1, hx.2, ↓reduceIte] at h0
    exact (div_eq_zero_iff.mp h0).resolve_right (hDne x hx.1 hx.2)
  have hcount : (S₁ ∪ S₂).Countable := by
    have h₁ : S₁.Countable := by
      have h : S₁ = (fun y ↦ y + w) '' (L.lattice : Set ℂ) := by
        ext x
        simp only [S₁, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
        exact ⟨fun hx ↦ ⟨x - w, hx, sub_add_cancel x w⟩,
          fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
      rw [h]
      exact L.countable_lattice.image _
    have h₂ : S₂.Countable := by
      have h : S₂ = (fun y ↦ y - w) '' (L.lattice : Set ℂ) := by
        ext x
        simp only [S₂, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
        exact ⟨fun hx ↦ ⟨x + w, hx, add_sub_cancel_right x w⟩,
          fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
      rw [h]
      exact L.countable_lattice.image _
    exact h₁.union h₂
  exact congrFun (hFdiff.continuous.ext_on (hcount.dense_compl ℂ) continuous_const hoff) u

private theorem oddTheta_riemann_addition_one {τ : ℂ} (hτ : 0 < τ.im) (u v w z : ℂ) :
    oddTheta 1 τ (u + v) * oddTheta 1 τ (u - v) * oddTheta 1 τ (w + z) * oddTheta 1 τ (w - z) =
      oddTheta 1 τ (u + w) * oddTheta 1 τ (u - w) * oddTheta 1 τ (v + z) * oddTheta 1 τ (v - z) -
        oddTheta 1 τ (u + z) * oddTheta 1 τ (u - z) * oddTheta 1 τ (v + w) *
          oddTheta 1 τ (v - w) := by
  set L := UpperHalfPlane.periodPair ⟨τ, hτ⟩
  set θ := oddTheta 1 τ
  have hθcont : Continuous θ := continuous_oddTheta one_ne_zero hτ
  have hstep1 : ∀ w' : ℂ, 2 * w' ∉ L.lattice → ∀ v' : ℂ,
      θ (u + v') * θ (u - v') * θ (w' + z) * θ (w' - z) -
        θ (u + w') * θ (u - w') * θ (v' + z) * θ (v' - z) +
        θ (u + z) * θ (u - z) * θ (v' + w') * θ (v' - w') = 0 := fun w' hw' v' ↦ by
    let B : Set ℂ := {x | x + w' ∈ L.lattice} ∪ {x | x - w' ∈ L.lattice}
    have hBcount : B.Countable := by
      have h₁ : ({x : ℂ | x + w' ∈ L.lattice}).Countable := by
        have h : {x : ℂ | x + w' ∈ L.lattice} = (fun y ↦ y - w') '' (L.lattice : Set ℂ) := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
          exact ⟨fun hx ↦ ⟨x + w', hx, add_sub_cancel_right x w'⟩,
            fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
        rw [h]
        exact L.countable_lattice.image _
      have h₂ : ({x : ℂ | x - w' ∈ L.lattice}).Countable := by
        have h : {x : ℂ | x - w' ∈ L.lattice} = (fun y ↦ y + w') '' (L.lattice : Set ℂ) := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
          exact ⟨fun hx ↦ ⟨x - w', hx, sub_add_cancel x w'⟩,
            fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
        rw [h]
        exact L.countable_lattice.image _
      exact h₁.union h₂
    have hcont : Continuous fun x : ℂ ↦
        θ (u + x) * θ (u - x) * θ (w' + z) * θ (w' - z) -
          θ (u + w') * θ (u - w') * θ (x + z) * θ (x - z) +
          θ (u + z) * θ (u - z) * θ (x + w') * θ (x - w') := by
      fun_prop
    exact congrFun (hcont.ext_on (hBcount.dense_compl ℂ) continuous_const fun x hx ↦ by
      simp only [Set.mem_compl_iff, B, Set.mem_union, Set.mem_ofPred_eq, not_or] at hx
      exact oddTheta_riemann_addition_one_generic hτ hw' hx.1 hx.2 u) v'
  have hstep2 : θ (u + v) * θ (u - v) * θ (w + z) * θ (w - z) -
      θ (u + w) * θ (u - w) * θ (v + z) * θ (v - z) +
      θ (u + z) * θ (u - z) * θ (v + w) * θ (v - w) = 0 := by
    let C : Set ℂ := {x | 2 * x ∈ L.lattice}
    have hCcount : C.Countable := by
      have h : C = (fun y ↦ y / 2) '' (L.lattice : Set ℂ) := by
        ext x
        simp only [C, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
        exact ⟨fun hx ↦ ⟨2 * x, hx, by ring⟩, fun ⟨y, hy, hyx⟩ ↦ by
          have hy' : 2 * (y / 2) = y := by ring
          rwa [← hyx, hy']⟩
      rw [h]
      exact L.countable_lattice.image _
    have hcont : Continuous fun x : ℂ ↦
        θ (u + v) * θ (u - v) * θ (x + z) * θ (x - z) -
          θ (u + x) * θ (u - x) * θ (v + z) * θ (v - z) +
          θ (u + z) * θ (u - z) * θ (v + x) * θ (v - x) := by
      fun_prop
    exact congrFun (hcont.ext_on (hCcount.dense_compl ℂ) continuous_const fun x hx ↦
      hstep1 x hx v) w
  linear_combination hstep2

/-- **Riemann's three-term addition identity** for the additive odd Jacobi theta function:
for $r \ne 0$, $\mathrm{Im} \tau > 0$, and all $u, v, w, z \in \mathbb{C}$,
`[u+v][u-v][w+z][w-z] = [u+w][u-w][v+z][v-z] - [u+z][u-z][v+w][v-w]`. -/
theorem oddTheta_riemann_addition {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (u v w z : ℂ) :
    oddTheta r τ (u + v) * oddTheta r τ (u - v) * oddTheta r τ (w + z) * oddTheta r τ (w - z) =
      oddTheta r τ (u + w) * oddTheta r τ (u - w) * oddTheta r τ (v + z) * oddTheta r τ (v - z) -
        oddTheta r τ (u + z) * oddTheta r τ (u - z) * oddTheta r τ (v + w) *
          oddTheta r τ (v - w) := by
  simp only [oddTheta_scale hr, add_div, sub_div]
  exact oddTheta_riemann_addition_one hτ (u / r) (v / r) (w / r) (z / r)

end RiemannAddition

/-! ### Appell–Humbert 1-cocycle and lattice action -/

section AppellHumbert

/-- Lattice vector $n r + m r \tau \in \Lambda^M \subset \mathbb{C}^M$ associated to integer
coordinate tuples $n, m \in \mathbb{Z}^M$, where $\Lambda = r \mathbb{Z} + r \tau \mathbb{Z}$. -/
def latticeShift {M : ℕ} (r τ : ℂ) (n m : Fin M → ℤ) : Fin M → ℂ :=
  fun i ↦ (n i : ℂ) * r + (m i : ℂ) * r * τ

/-- Defining formula for `latticeShift`. -/
theorem latticeShift_def {M : ℕ} (r τ : ℂ) (n m : Fin M → ℤ) :
    latticeShift r τ n m = fun i ↦ (n i : ℂ) * r + (m i : ℂ) * r * τ :=
  rfl

/-- Coordinate evaluation of `latticeShift`. -/
@[simp, grind =]
theorem latticeShift_apply {M : ℕ} (r τ : ℂ) (n m : Fin M → ℤ) (i : Fin M) :
    latticeShift r τ n m i = (n i : ℂ) * r + (m i : ℂ) * r * τ :=
  rfl

/-- Zero lattice shift vanishes. -/
@[simp, grind =]
theorem latticeShift_zero {M : ℕ} (r τ : ℂ) :
    latticeShift r τ (0 : Fin M → ℤ) 0 = 0 := by
  ext i
  simp

/-- Additivity of `latticeShift` in $(n, m) \in \mathbb{Z}^M \times \mathbb{Z}^M$. -/
theorem latticeShift_add {M : ℕ} (r τ : ℂ) (n₁ n₂ m₁ m₂ : Fin M → ℤ) :
    latticeShift r τ (n₁ + n₂) (m₁ + m₂) =
      latticeShift r τ n₁ m₁ + latticeShift r τ n₂ m₂ := by
  ext i
  simp only [latticeShift_apply, Pi.add_apply, Int.cast_add]
  ring

/-- The Appell–Humbert $1$-cocycle for $\Lambda^M = (r \mathbb{Z} + r \tau \mathbb{Z})^M$,
integral matrix $N \in M_M(\mathbb{Z})$, and shift $\xi \in \mathbb{C}^M$:
$e_{n r + m r \tau}(x) = (-1)^{n^T N n} (-e^{\pi i \tau})^{m^T N m}
e^{\frac{2\pi i}{r} m^T (N x + \xi)}$. -/
noncomputable def appellHumbertCocycle {M : ℕ} (r τ : ℂ) (N : Matrix (Fin M) (Fin M) ℤ)
    (ξ : Fin M → ℂ) (n m : Fin M → ℤ) (x : Fin M → ℂ) : ℂ :=
  (-1 : ℂ) ^ dotProduct n (N.mulVec n) *
    (-cexp (π * I * τ)) ^ dotProduct m (N.mulVec m) *
    cexp ((2 * π * I / r) *
      dotProduct (fun i ↦ (m i : ℂ)) ((N.map (Int.cast : ℤ → ℂ)).mulVec x + ξ))

/-- Defining formula for `appellHumbertCocycle`. -/
theorem appellHumbertCocycle_def {M : ℕ} (r τ : ℂ) (N : Matrix (Fin M) (Fin M) ℤ)
    (ξ : Fin M → ℂ) (n m : Fin M → ℤ) (x : Fin M → ℂ) :
    appellHumbertCocycle r τ N ξ n m x =
      (-1 : ℂ) ^ dotProduct n (N.mulVec n) *
        (-cexp (π * I * τ)) ^ dotProduct m (N.mulVec m) *
        cexp ((2 * π * I / r) *
          dotProduct (fun i ↦ (m i : ℂ)) ((N.map (Int.cast : ℤ → ℂ)).mulVec x + ξ)) :=
  rfl

/-- Normalization at the zero lattice element: $e_0(x) = 1$. -/
@[simp, grind =]
theorem appellHumbertCocycle_zero {M : ℕ} (r τ : ℂ) (N : Matrix (Fin M) (Fin M) ℤ)
    (ξ : Fin M → ℂ) (x : Fin M → ℂ) :
    appellHumbertCocycle r τ N ξ 0 0 x = 1 := by
  simp [appellHumbertCocycle_def]

/-- The Appell–Humbert cocycle is everywhere nonvanishing. -/
theorem appellHumbertCocycle_ne_zero {M : ℕ} (r τ : ℂ) (N : Matrix (Fin M) (Fin M) ℤ)
    (ξ : Fin M → ℂ) (n m : Fin M → ℤ) (x : Fin M → ℂ) :
    appellHumbertCocycle r τ N ξ n m x ≠ 0 := by
  rw [appellHumbertCocycle_def]
  exact mul_ne_zero
    (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (neg_ne_zero.mpr (exp_ne_zero _))))
    (exp_ne_zero _)

/-- Negating the Appell–Humbert pair $(N, \xi)$ inverts the cocycle:
$e_{n r + m r \tau}^{(-N, -\xi)}(x) = (e_{n r + m r \tau}^{(N, \xi)}(x))^{-1}$. -/
theorem appellHumbertCocycle_neg {M : ℕ} (r τ : ℂ) (N : Matrix (Fin M) (Fin M) ℤ)
    (ξ : Fin M → ℂ) (n m : Fin M → ℤ) (x : Fin M → ℂ) :
    appellHumbertCocycle r τ (-N) (-ξ) n m x = (appellHumbertCocycle r τ N ξ n m x)⁻¹ := by
  rw [appellHumbertCocycle_def, appellHumbertCocycle_def]
  have hmap : (-N).map (Int.cast : ℤ → ℂ) = -(N.map (Int.cast : ℤ → ℂ)) := by
    ext i j
    simp
  rw [Matrix.neg_mulVec, Matrix.neg_mulVec, dotProduct_neg, dotProduct_neg, hmap,
    Matrix.neg_mulVec, show -(N.map (Int.cast : ℤ → ℂ)).mulVec x + -ξ =
      -((N.map (Int.cast : ℤ → ℂ)).mulVec x + ξ) by ext i; simp; ring,
    dotProduct_neg, mul_neg, Complex.exp_neg, zpow_neg, zpow_neg, mul_inv, mul_inv]

private theorem quadForm_add_of_isSymm {M : ℕ} {N : Matrix (Fin M) (Fin M) ℤ} (hN : N.IsSymm)
    (a b : Fin M → ℤ) :
    dotProduct (a + b) (N.mulVec (a + b)) =
      dotProduct a (N.mulVec a) + dotProduct b (N.mulVec b) + 2 * dotProduct a (N.mulVec b) := by
  have hcross : dotProduct b (N.mulVec a) = dotProduct a (N.mulVec b) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hN.eq]
  rw [Matrix.mulVec_add, add_dotProduct]
  have hda : dotProduct a (N.mulVec a + N.mulVec b) =
      dotProduct a (N.mulVec a) + dotProduct a (N.mulVec b) :=
    dotProduct_add a (N.mulVec a) (N.mulVec b)
  have hdb : dotProduct b (N.mulVec a + N.mulVec b) =
      dotProduct b (N.mulVec a) + dotProduct b (N.mulVec b) :=
    dotProduct_add b (N.mulVec a) (N.mulVec b)
  rw [hda, hdb, hcross]
  ring

private theorem dotProduct_cast_mulVec_latticeShift {M : ℕ} (r τ : ℂ)
    (N : Matrix (Fin M) (Fin M) ℤ) (m₁ n₂ m₂ : Fin M → ℤ) :
    dotProduct (fun i ↦ (m₁ i : ℂ))
        ((N.map (Int.cast : ℤ → ℂ)).mulVec (latticeShift r τ n₂ m₂)) =
      ((dotProduct m₁ (N.mulVec n₂) : ℤ) : ℂ) * r +
        ((dotProduct m₁ (N.mulVec m₂) : ℤ) : ℂ) * r * τ := by
  have hcast (v : Fin M → ℤ) :
      (N.map (Int.cast : ℤ → ℂ)).mulVec (fun j ↦ (v j : ℂ)) =
        fun i ↦ ((N.mulVec v i : ℤ) : ℂ) := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  have hlin : (latticeShift r τ n₂ m₂ : Fin M → ℂ) =
      r • (fun j ↦ (n₂ j : ℂ)) + (r * τ) • (fun j ↦ (m₂ j : ℂ)) := by
    ext j
    simp [latticeShift_apply]
    ring
  rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_smul, dotProduct_smul, hcast n₂, hcast m₂, smul_eq_mul, smul_eq_mul]
  simp only [dotProduct]
  push_cast
  ring

private theorem neg_one_zpow_two_mul (k : ℤ) : (-1 : ℂ) ^ (2 * k) = 1 := by
  rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

private theorem neg_exp_zpow_two_mul (τ : ℂ) (k : ℤ) :
    (-cexp (π * I * τ)) ^ (2 * k) = cexp ((k : ℂ) * (2 * π * I * τ)) := by
  rw [zpow_mul, show (-cexp (π * I * τ)) ^ (2 : ℤ) = cexp (2 * π * I * τ) by
    rw [zpow_two, neg_mul_neg, ← Complex.exp_add]; congr 1; ring,
    ← exp_intCast_mul]

/-- **Appell–Humbert $1$-cocycle identity**: for any symmetric integral matrix
$N \in M_M(\mathbb{Z})$, shift vector $\xi \in \mathbb{C}^M$, and $r \ne 0$,
$e_{\omega_1 + \omega_2}(x) = e_{\omega_1}(x + \omega_2) e_{\omega_2}(x)$ for all
$\omega_1, \omega_2 \in \Lambda^M$ and $x \in \mathbb{C}^M$. -/
theorem appellHumbertCocycle_add {M : ℕ} {r : ℂ} (hr : r ≠ 0) (τ : ℂ)
    {N : Matrix (Fin M) (Fin M) ℤ} (hN : N.IsSymm) (ξ : Fin M → ℂ)
    (n₁ n₂ m₁ m₂ : Fin M → ℤ) (x : Fin M → ℂ) :
    appellHumbertCocycle r τ N ξ (n₁ + n₂) (m₁ + m₂) x =
      appellHumbertCocycle r τ N ξ n₁ m₁ (x + latticeShift r τ n₂ m₂) *
        appellHumbertCocycle r τ N ξ n₂ m₂ x := by
  rw [appellHumbertCocycle_def, appellHumbertCocycle_def, appellHumbertCocycle_def]
  have hq₁ := quadForm_add_of_isSymm hN n₁ n₂
  have hq₂ := quadForm_add_of_isSymm hN m₁ m₂
  have hz₁ : (-1 : ℂ) ^ dotProduct (n₁ + n₂) (N.mulVec (n₁ + n₂)) =
      (-1 : ℂ) ^ dotProduct n₁ (N.mulVec n₁) * (-1 : ℂ) ^ dotProduct n₂ (N.mulVec n₂) := by
    rw [hq₁, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), neg_one_zpow_two_mul, mul_one]
  have hne : -cexp (π * I * τ) ≠ 0 := neg_ne_zero.mpr (exp_ne_zero _)
  have hz₂ : (-cexp (π * I * τ)) ^ dotProduct (m₁ + m₂) (N.mulVec (m₁ + m₂)) =
      (-cexp (π * I * τ)) ^ dotProduct m₁ (N.mulVec m₁) *
        (-cexp (π * I * τ)) ^ dotProduct m₂ (N.mulVec m₂) *
        cexp (((dotProduct m₁ (N.mulVec m₂) : ℤ) : ℂ) * (2 * π * I * τ)) := by
    rw [hq₂, zpow_add₀ hne, zpow_add₀ hne, neg_exp_zpow_two_mul]
  have hexp :
      cexp ((2 * π * I / r) *
          dotProduct (fun i ↦ (m₁ i : ℂ))
            ((N.map (Int.cast : ℤ → ℂ)).mulVec (x + latticeShift r τ n₂ m₂) + ξ)) *
        cexp ((2 * π * I / r) *
          dotProduct (fun i ↦ (m₂ i : ℂ)) ((N.map (Int.cast : ℤ → ℂ)).mulVec x + ξ)) =
      cexp (((dotProduct m₁ (N.mulVec m₂) : ℤ) : ℂ) * (2 * π * I * τ)) *
        cexp ((2 * π * I / r) *
          dotProduct (fun i ↦ ((m₁ + m₂) i : ℂ)) ((N.map (Int.cast : ℤ → ℂ)).mulVec x + ξ)) := by
    have hdot₁ :
        dotProduct (fun i ↦ (m₁ i : ℂ))
            ((N.map (Int.cast : ℤ → ℂ)).mulVec x +
              (N.map (Int.cast : ℤ → ℂ)).mulVec (latticeShift r τ n₂ m₂) + ξ) =
          dotProduct (fun i ↦ (m₁ i : ℂ)) ((N.map (Int.cast : ℤ → ℂ)).mulVec x + ξ) +
            dotProduct (fun i ↦ (m₁ i : ℂ))
              ((N.map (Int.cast : ℤ → ℂ)).mulVec (latticeShift r τ n₂ m₂)) := by
      rw [add_right_comm]
      exact dotProduct_add (fun i ↦ (m₁ i : ℂ))
        ((N.map (Int.cast : ℤ → ℂ)).mulVec x + ξ)
        ((N.map (Int.cast : ℤ → ℂ)).mulVec (latticeShift r τ n₂ m₂))
    rw [Matrix.mulVec_add, hdot₁, dotProduct_cast_mulVec_latticeShift r τ N m₁ n₂ m₂]
    have hsum : dotProduct (fun i ↦ ((m₁ + m₂) i : ℂ)) ((N.map (Int.cast : ℤ → ℂ)).mulVec x + ξ) =
        dotProduct (fun i ↦ (m₁ i : ℂ)) ((N.map (Int.cast : ℤ → ℂ)).mulVec x + ξ) +
          dotProduct (fun i ↦ (m₂ i : ℂ)) ((N.map (Int.cast : ℤ → ℂ)).mulVec x + ξ) := by
      simp only [Pi.add_apply, Int.cast_add]
      exact add_dotProduct _ _ _
    rw [hsum, mul_add, Complex.exp_add,
      show (2 * π * I / r) *
          (((dotProduct m₁ (N.mulVec n₂) : ℤ) : ℂ) * r +
            ((dotProduct m₁ (N.mulVec m₂) : ℤ) : ℂ) * r * τ) =
        ((dotProduct m₁ (N.mulVec n₂) : ℤ) : ℂ) * (2 * π * I) +
          ((dotProduct m₁ (N.mulVec m₂) : ℤ) : ℂ) * (2 * π * I * τ) by field_simp [hr],
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, mul_add, Complex.exp_add]
    ring
  rw [hz₁, hz₂]
  calc (-1 : ℂ) ^ dotProduct n₁ (N.mulVec n₁) * (-1 : ℂ) ^ dotProduct n₂ (N.mulVec n₂) *
        ((-cexp (π * I * τ)) ^ dotProduct m₁ (N.mulVec m₁) *
          (-cexp (π * I * τ)) ^ dotProduct m₂ (N.mulVec m₂) *
          cexp (((dotProduct m₁ (N.mulVec m₂) : ℤ) : ℂ) * (2 * π * I * τ))) *
        cexp ((2 * π * I / r) *
          dotProduct (fun i ↦ ((m₁ + m₂) i : ℂ)) ((N.map (Int.cast : ℤ → ℂ)).mulVec x + ξ))
      = (-1 : ℂ) ^ dotProduct n₁ (N.mulVec n₁) * (-cexp (π * I * τ)) ^ dotProduct m₁ (N.mulVec m₁) *
          ((-1 : ℂ) ^ dotProduct n₂ (N.mulVec n₂) *
            (-cexp (π * I * τ)) ^ dotProduct m₂ (N.mulVec m₂)) *
          (cexp (((dotProduct m₁ (N.mulVec m₂) : ℤ) : ℂ) * (2 * π * I * τ)) *
            cexp ((2 * π * I / r) *
              dotProduct (fun i ↦ ((m₁ + m₂) i : ℂ))
                ((N.map (Int.cast : ℤ → ℂ)).mulVec x + ξ))) := by ring
    _ = _ := by
        rw [← hexp]
        ring

/-- The Appell–Humbert lattice action $\omega \cdot (x, \eta) = (x + \omega, e_\omega(x) \eta)$
of $\Lambda^M \cong \mathbb{Z}^M \times \mathbb{Z}^M$ on $\mathbb{C}^M \times \mathbb{C}$, whose
quotient is the line bundle $\mathcal{L}(N, \xi)$. -/
noncomputable def appellHumbertAction {M : ℕ} (r τ : ℂ) (N : Matrix (Fin M) (Fin M) ℤ)
    (ξ : Fin M → ℂ) (n m : Fin M → ℤ) (p : (Fin M → ℂ) × ℂ) : (Fin M → ℂ) × ℂ :=
  (p.1 + latticeShift r τ n m, appellHumbertCocycle r τ N ξ n m p.1 * p.2)

/-- Defining formula for `appellHumbertAction`. -/
theorem appellHumbertAction_def {M : ℕ} (r τ : ℂ) (N : Matrix (Fin M) (Fin M) ℤ)
    (ξ : Fin M → ℂ) (n m : Fin M → ℤ) (p : (Fin M → ℂ) × ℂ) :
    appellHumbertAction r τ N ξ n m p =
      (p.1 + latticeShift r τ n m, appellHumbertCocycle r τ N ξ n m p.1 * p.2) :=
  rfl

/-- Base projection of `appellHumbertAction`. -/
@[simp, grind =]
theorem appellHumbertAction_fst {M : ℕ} (r τ : ℂ) (N : Matrix (Fin M) (Fin M) ℤ)
    (ξ : Fin M → ℂ) (n m : Fin M → ℤ) (p : (Fin M → ℂ) × ℂ) :
    (appellHumbertAction r τ N ξ n m p).1 = p.1 + latticeShift r τ n m :=
  rfl

/-- Fiber projection of `appellHumbertAction`. -/
@[simp, grind =]
theorem appellHumbertAction_snd {M : ℕ} (r τ : ℂ) (N : Matrix (Fin M) (Fin M) ℤ)
    (ξ : Fin M → ℂ) (n m : Fin M → ℤ) (p : (Fin M → ℂ) × ℂ) :
    (appellHumbertAction r τ N ξ n m p).2 = appellHumbertCocycle r τ N ξ n m p.1 * p.2 :=
  rfl

/-- Identity law for `appellHumbertAction`. -/
@[simp, grind =]
theorem appellHumbertAction_zero {M : ℕ} (r τ : ℂ) (N : Matrix (Fin M) (Fin M) ℤ)
    (ξ : Fin M → ℂ) (p : (Fin M → ℂ) × ℂ) :
    appellHumbertAction r τ N ξ 0 0 p = p := by
  ext <;> simp

/-- Group action law $(\omega_1 + \omega_2) \cdot p = \omega_1 \cdot (\omega_2 \cdot p)$ for
`appellHumbertAction` when $N$ is symmetric and $r \ne 0$. -/
theorem appellHumbertAction_add {M : ℕ} {r : ℂ} (hr : r ≠ 0) (τ : ℂ)
    {N : Matrix (Fin M) (Fin M) ℤ} (hN : N.IsSymm) (ξ : Fin M → ℂ)
    (n₁ n₂ m₁ m₂ : Fin M → ℤ) (p : (Fin M → ℂ) × ℂ) :
    appellHumbertAction r τ N ξ (n₁ + n₂) (m₁ + m₂) p =
      appellHumbertAction r τ N ξ n₁ m₁ (appellHumbertAction r τ N ξ n₂ m₂ p) := by
  refine Prod.ext ?_ ?_
  · simp only [appellHumbertAction_fst, latticeShift_add]
    abel
  · simp only [appellHumbertAction_snd, appellHumbertAction_fst,
      appellHumbertCocycle_add hr τ hN ξ n₁ n₂ m₁ m₂ p.1, mul_assoc]

/-- Full lattice quasi-periodicity of `oddTheta r τ` expressed directly as a section of the
rank-$1$ Appell–Humbert line bundle with $(N, \xi) = (-1, 0)$:
$[u + n r + m r \tau] = e_{n r + m r \tau}^{(-1, 0)}(u) [u]$ for all $n, m \in \mathbb{Z}$. -/
theorem oddTheta_add_lattice {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (n m : ℤ) (u : ℂ) :
    oddTheta r τ (u + (n : ℂ) * r + (m : ℂ) * r * τ) =
      appellHumbertCocycle r τ (-(1 : Matrix (Fin 1) (Fin 1) ℤ)) 0
        (fun _ ↦ n) (fun _ ↦ m) (fun _ ↦ u) * oddTheta r τ u := by
  let N₁ : Matrix (Fin 1) (Fin 1) ℤ := -(1 : Matrix (Fin 1) (Fin 1) ℤ)
  have hN₁ : N₁.IsSymm := by
    ext i j
    simp [N₁, Matrix.one_apply, eq_comm]
  have hgen_n (x : Fin 1 → ℂ) :
      appellHumbertCocycle r τ N₁ 0 (fun _ ↦ (1 : ℤ)) 0 x = -1 := by
    simp [appellHumbertCocycle_def, N₁, dotProduct, Matrix.mulVec]
  have hstep_n : ∀ k : ℤ, ∀ v : ℂ,
      oddTheta r τ (v + (k : ℂ) * r) =
        appellHumbertCocycle r τ N₁ 0 (fun _ ↦ k) 0 (fun _ ↦ v) * oddTheta r τ v := by
    intro k
    induction k using Int.induction_on with
    | zero => intro v; simp [show (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 from rfl]
    | succ k ih =>
      intro v
      have hcoc := appellHumbertCocycle_add hr τ hN₁ 0 (fun _ ↦ (1 : ℤ)) (fun _ ↦ (k : ℤ)) 0 0
        (fun _ ↦ v)
      have hsum : (fun _ : Fin 1 ↦ (1 : ℤ)) + (fun _ : Fin 1 ↦ (k : ℤ)) =
          fun _ ↦ ((k : ℤ) + 1) := by ext; simp [add_comm]
      rw [hsum, zero_add, hgen_n] at hcoc
      have hih : oddTheta r τ (v + (k : ℂ) * r) =
          appellHumbertCocycle r τ N₁ 0 (fun _ ↦ (k : ℤ)) 0 (fun _ ↦ v) * oddTheta r τ v := by
        simpa using ih v
      calc oddTheta r τ (v + (((k : ℤ) + 1 : ℤ) : ℂ) * r)
          = oddTheta r τ ((v + (k : ℂ) * r) + r) := by push_cast; ring_nf
        _ = -oddTheta r τ (v + (k : ℂ) * r) := oddTheta_add_period hr hτ _
        _ = (-1) * (appellHumbertCocycle r τ N₁ 0 (fun _ ↦ (k : ℤ)) 0 (fun _ ↦ v) *
              oddTheta r τ v) := by rw [hih]; ring
        _ = appellHumbertCocycle r τ N₁ 0 (fun _ ↦ ((k : ℤ) + 1)) 0 (fun _ ↦ v) *
              oddTheta r τ v := by rw [← mul_assoc, ← hcoc]
    | pred k ih =>
      intro v
      have hper := oddTheta_add_period hr hτ (v + ((-(k : ℤ) - 1 : ℤ) : ℂ) * r)
      have hadd : v + ((-(k : ℤ) - 1 : ℤ) : ℂ) * r + r = v + (-(k : ℤ) : ℂ) * r := by
        push_cast
        ring
      have hih : oddTheta r τ (v + (-(k : ℤ) : ℂ) * r) =
          appellHumbertCocycle r τ N₁ 0 (fun _ ↦ -(k : ℤ)) 0 (fun _ ↦ v) * oddTheta r τ v := by
        simpa using ih v
      rw [hadd, hih] at hper
      have hcoc := appellHumbertCocycle_add hr τ hN₁ 0 (fun _ ↦ (1 : ℤ))
        (fun _ ↦ (-(k : ℤ) - 1)) 0 0 (fun _ ↦ v)
      have hsum : (fun _ : Fin 1 ↦ (1 : ℤ)) + (fun _ : Fin 1 ↦ (-(k : ℤ) - 1)) =
          fun _ ↦ -(k : ℤ) := by ext; simp
      rw [hsum, zero_add, hgen_n] at hcoc
      calc oddTheta r τ (v + ((-(k : ℤ) - 1 : ℤ) : ℂ) * r)
          = -(appellHumbertCocycle r τ N₁ 0 (fun _ ↦ -(k : ℤ)) 0 (fun _ ↦ v) *
              oddTheta r τ v) := neg_eq_iff_eq_neg.mp hper.symm
        _ = appellHumbertCocycle r τ N₁ 0 (fun _ ↦ -(k : ℤ) - 1) 0 (fun _ ↦ v) *
              oddTheta r τ v := by rw [hcoc]; ring
  have hgen_m (w : ℂ) :
      appellHumbertCocycle r τ N₁ 0 0 (fun _ ↦ (1 : ℤ)) (fun _ ↦ w) =
        -cexp (-π * I * τ) * cexp (-2 * π * I * w / r) := by
    simp only [appellHumbertCocycle_def, N₁, dotProduct, Fin.sum_univ_one, Matrix.mulVec,
      Pi.zero_apply, zero_mul, zpow_zero, one_mul, Matrix.neg_apply, Matrix.one_apply_eq,
      neg_mul, mul_one, zpow_neg_one, add_zero, Matrix.map_apply, Int.cast_neg, Int.cast_one]
    rw [inv_neg, ← Complex.exp_neg, show -(π * I * τ) = -π * I * τ by ring,
      show 2 * (π : ℂ) * I / r * -w = -(2 * π * I * w) / r by ring, neg_mul]
  have hstep_m : ∀ k : ℤ, ∀ v : ℂ,
      oddTheta r τ (v + (k : ℂ) * r * τ) =
        appellHumbertCocycle r τ N₁ 0 0 (fun _ ↦ k) (fun _ ↦ v) * oddTheta r τ v := by
    intro k
    induction k using Int.induction_on with
    | zero => intro v; simp [show (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 from rfl]
    | succ k ih =>
      intro v
      have hcoc := appellHumbertCocycle_add hr τ hN₁ 0 0 0 (fun _ ↦ (1 : ℤ)) (fun _ ↦ (k : ℤ))
        (fun _ ↦ v)
      have hshift : (fun _ : Fin 1 ↦ v) + latticeShift r τ 0 (fun _ ↦ (k : ℤ)) =
          fun _ ↦ v + (k : ℂ) * r * τ := by
        ext
        simp [latticeShift_apply]
      have hsum : (fun _ : Fin 1 ↦ (1 : ℤ)) + (fun _ : Fin 1 ↦ (k : ℤ)) =
          fun _ ↦ ((k : ℤ) + 1) := by ext; simp [add_comm]
      rw [hsum, hshift, hgen_m, zero_add] at hcoc
      have hih : oddTheta r τ (v + (k : ℂ) * r * τ) =
          appellHumbertCocycle r τ N₁ 0 0 (fun _ ↦ (k : ℤ)) (fun _ ↦ v) * oddTheta r τ v := by
        simpa using ih v
      calc oddTheta r τ (v + (((k : ℤ) + 1 : ℤ) : ℂ) * r * τ)
          = oddTheta r τ ((v + (k : ℂ) * r * τ) + r * τ) := by push_cast; ring_nf
        _ = -cexp (-π * I * τ) * cexp (-2 * π * I * (v + (k : ℂ) * r * τ) / r) *
              oddTheta r τ (v + (k : ℂ) * r * τ) := oddTheta_add_quasiPeriod hr hτ _
        _ = (-cexp (-π * I * τ) * cexp (-2 * π * I * (v + (k : ℂ) * r * τ) / r) *
              appellHumbertCocycle r τ N₁ 0 0 (fun _ ↦ (k : ℤ)) (fun _ ↦ v)) *
              oddTheta r τ v := by rw [hih]; ring
        _ = appellHumbertCocycle r τ N₁ 0 0 (fun _ ↦ ((k : ℤ) + 1)) (fun _ ↦ v) *
              oddTheta r τ v := by rw [← hcoc]
    | pred k ih =>
      intro v
      set w := v + ((-(k : ℤ) - 1 : ℤ) : ℂ) * r * τ
      have hqp := oddTheta_add_quasiPeriod hr hτ w
      have hadd : w + r * τ = v + (-(k : ℤ) : ℂ) * r * τ := by
        simp only [w]
        push_cast
        ring
      have hih : oddTheta r τ (v + (-(k : ℤ) : ℂ) * r * τ) =
          appellHumbertCocycle r τ N₁ 0 0 (fun _ ↦ -(k : ℤ)) (fun _ ↦ v) * oddTheta r τ v := by
        simpa using ih v
      rw [hadd, hih] at hqp
      have hcoc := appellHumbertCocycle_add hr τ hN₁ 0 0 0 (fun _ ↦ (1 : ℤ))
        (fun _ ↦ (-(k : ℤ) - 1)) (fun _ ↦ v)
      have hshift : (fun _ : Fin 1 ↦ v) + latticeShift r τ 0 (fun _ ↦ (-(k : ℤ) - 1)) =
          fun _ ↦ w := by
        ext
        simp [w, latticeShift_apply]
      have hsum : (fun _ : Fin 1 ↦ (1 : ℤ)) + (fun _ : Fin 1 ↦ (-(k : ℤ) - 1)) =
          fun _ ↦ -(k : ℤ) := by ext; simp
      rw [hsum, hshift, hgen_m, zero_add] at hcoc
      have hfac_ne : -cexp (-π * I * τ) * cexp (-2 * π * I * w / r) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (exp_ne_zero _)) (exp_ne_zero _)
      apply mul_left_cancel₀ hfac_ne
      rw [← hqp, hcoc, mul_assoc]
  have hcoc := appellHumbertCocycle_add hr τ hN₁ 0 (fun _ ↦ n) 0 0 (fun _ ↦ m) (fun _ ↦ u)
  simp only [add_zero, zero_add] at hcoc
  have hshift_eq : (fun _ : Fin 1 ↦ u) + latticeShift r τ 0 (fun _ ↦ m) =
      fun _ ↦ u + (m : ℂ) * r * τ := by
    ext i
    simp [latticeShift_apply]
  rw [hshift_eq] at hcoc
  calc oddTheta r τ (u + (n : ℂ) * r + (m : ℂ) * r * τ)
      = oddTheta r τ ((u + (m : ℂ) * r * τ) + (n : ℂ) * r) := by ring_nf
    _ = appellHumbertCocycle r τ N₁ 0 (fun _ ↦ n) 0 (fun _ ↦ u + (m : ℂ) * r * τ) *
          oddTheta r τ (u + (m : ℂ) * r * τ) := hstep_n n _
    _ = appellHumbertCocycle r τ N₁ 0 (fun _ ↦ n) 0 (fun _ ↦ u + (m : ℂ) * r * τ) *
          (appellHumbertCocycle r τ N₁ 0 0 (fun _ ↦ m) (fun _ ↦ u) * oddTheta r τ u) := by
        rw [hstep_m m u]
    _ = appellHumbertCocycle r τ N₁ 0 (fun _ ↦ n) (fun _ ↦ m) (fun _ ↦ u) *
          oddTheta r τ u := by rw [← mul_assoc, ← hcoc]

end AppellHumbert

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Concrete non-vacuity and non-tautology witness on $\mathbb{C}$ showing that
$u \mapsto [u]_{1, i}$ takes both nonzero and zero values. -/
theorem exists_oddTheta_ne_zero_and_eq_zero :
    (∃ u : ℂ, oddTheta 1 I u ≠ 0) ∧ (∃ u : ℂ, oddTheta 1 I u = 0) :=
  ⟨⟨1 / 2, oddTheta_ne_zero_half_period one_ne_zero (by simp)⟩, ⟨0, oddTheta_zero 1 I⟩⟩

/-- Concrete non-vacuity and non-tautology witness showing that the Appell–Humbert $1$-cocycle for
$(M, r, \tau, N, \xi) = (1, 1, i, 1, 0)$ takes both trivial value $1$ and nontrivial value
$-1 \ne 1$. -/
theorem exists_appellHumbertCocycle_ne_one_and_eq_one :
    (∃ n m : Fin 1 → ℤ, appellHumbertCocycle 1 I (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 n m 0 ≠ 1) ∧
      (∃ n m : Fin 1 → ℤ, appellHumbertCocycle 1 I (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 n m 0 = 1) := by
  refine ⟨⟨fun _ ↦ 1, 0, ?_⟩, ⟨0, 0, appellHumbertCocycle_zero 1 I 1 0 0⟩⟩
  simp [appellHumbertCocycle_def, dotProduct]
  norm_num

end Witnesses

end EllipticGamma
