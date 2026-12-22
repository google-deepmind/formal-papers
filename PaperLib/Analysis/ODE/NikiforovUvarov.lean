module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Polynomial

/-!
# Nikiforov–Uvarov Method for Hypergeometric-Type ODEs

Develops the classical Nikiforov–Uvarov method for second-order linear ODEs of generalized
hypergeometric type
`σ(z)² Ψ''(z) + σ(z) τ̃(z) Ψ'(z) + σ̃(z) Ψ(z) = 0`,
including the exact gauge reduction `Ψ = ψ · φ` to hypergeometric form, the polynomial
quantization eigenvalue formula `λ_n = -n τ'(0) - (1 / 2) n (n - 1) σ''(0)`, the Pearson weight
and Jacobi Rodrigues representation on `(0, 1)`, the exact closed-form three-parameter Jacobi
solution of
`Ψ''(z) + z⁻¹ Ψ'(z) + (-A₁ - A₂ z - A₃ z²) / (z² (1 - z)²) Ψ(z) = 0`,
and its exponential pullback `z(r) = c · exp (-β r)` to radial ODEs on `(0, ∞)` with exact
derivative formulas and `L²((0, ∞))` bound-state decay.

## Main declarations

* `NikiforovUvarov.generalizedHypergeomOp`, `NikiforovUvarov.hypergeomOp`,
  `NikiforovUvarov.gaugeReduction_eq`, `NikiforovUvarov.generalizedHypergeomOp_eq_zero_iff`:
  operator definitions and exact Nikiforov–Uvarov gauge reduction.
* `NikiforovUvarov.eigenvalue_eq_of_poly_hypergeom`: polynomial quantization eigenvalue formula.
* `NikiforovUvarov.pearsonWeight`, `NikiforovUvarov.hasDerivAt_sigma_mul_pearsonWeight`,
  `NikiforovUvarov.rodrigues_eq_factorial_mul_jacobiPoly`,
  `NikiforovUvarov.jacobiPoly_one_sub_two_mul_hypergeomOp`: Pearson differential equation,
  Rodrigues formula, and hypergeometric ODE for `P_n^{(α, β)}(1 - 2 z)`.
* `NikiforovUvarov.canonicalSol`, `NikiforovUvarov.canonical_riccati_identity`,
  `NikiforovUvarov.canonicalSol_ode`, `NikiforovUvarov.canonicalSol_quantization_linear`,
  `NikiforovUvarov.canonicalSol_p_eq`: exact three-parameter Jacobi solution on `(0, 1)` and
  linear quantization relation.
* `NikiforovUvarov.expCoord`, `NikiforovUvarov.radialCanonicalSol`,
  `NikiforovUvarov.hasDerivAt_comp_expCoord`, `NikiforovUvarov.hasDerivAt_deriv_comp_expCoord`,
  `NikiforovUvarov.differentiableAt_radialCanonicalSol`,
  `NikiforovUvarov.differentiableAt_deriv_radialCanonicalSol`,
  `NikiforovUvarov.radialCanonicalSol_ode`, `NikiforovUvarov.hasDerivAt_radialCanonicalSol_succ`,
  `NikiforovUvarov.hasDerivAt_radialCanonicalSol_zero`,
  `NikiforovUvarov.tendsto_radialCanonicalSol_atTop`,
  `NikiforovUvarov.tendsto_radialCanonicalSol_zero_right`,
  `NikiforovUvarov.memLp_radialCanonicalSol`: exponential coordinate pullback, regularity, radial
  ODE verification, exact radial derivative formulas, boundary decay, and `L²((0, ∞))`
  integrability.

## References

* Altug Arda, Ramazan Sever, *Pseudospin and Spin Symmetric Solutions of Dirac Equation:
  Hellmann Potential, Wei Hua Potential, Varshni Potential*, arXiv:1403.6936 (2014) (source
  licensed under CC BY 3.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Nat Topology

namespace NikiforovUvarov

section Helpers

private lemma hasDerivAt_one_sub (z : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z := by
  have h := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_one_sub_two_mul (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) z := by
  have h := (hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).const_mul 2)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_eval_one_sub_two_mul (P : ℝ[X]) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ P.eval (1 - 2 * t)) (-2 * P.derivative.eval (1 - 2 * z)) z := by
  have h : HasDerivAt ((fun x : ℝ ↦ P.eval x) ∘ (fun t : ℝ ↦ 1 - 2 * t))
      (P.derivative.eval (1 - 2 * z) * (-2)) z :=
    (P.hasDerivAt (1 - 2 * z)).comp z (hasDerivAt_one_sub_two_mul z)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_one_sub_rpow {q z : ℝ} (hz1 : z < 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ q) (-q * (1 - z) ^ (q - 1)) z := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have h : HasDerivAt ((fun u : ℝ ↦ u ^ q) ∘ (fun t : ℝ ↦ 1 - t))
      (q * (1 - z) ^ (q - 1) * (-1)) z :=
    (Real.hasDerivAt_rpow_const (Or.inl h1z.ne')).comp z (hasDerivAt_one_sub z)
  exact h.congr_deriv (by ring)

end Helpers

section GaugeReduction

/-- The generalized hypergeometric-type differential operator
`σ(z)² f''(z) + σ(z) τ̃(z) f'(z) + σ̃(z) f(z)` evaluated at `z`. -/
def generalizedHypergeomOp (σ tauTilde sigmaTilde : ℝ[X]) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  (σ.eval z) ^ 2 * deriv (deriv f) z + σ.eval z * tauTilde.eval z * deriv f z +
    sigmaTilde.eval z * f z

/-- Definitional expansion of `generalizedHypergeomOp`. -/
theorem generalizedHypergeomOp_def (σ tauTilde sigmaTilde : ℝ[X]) (f : ℝ → ℝ) (z : ℝ) :
    generalizedHypergeomOp σ tauTilde sigmaTilde f z =
      (σ.eval z) ^ 2 * deriv (deriv f) z + σ.eval z * tauTilde.eval z * deriv f z +
        sigmaTilde.eval z * f z :=
  rfl

@[simp, grind =]
theorem generalizedHypergeomOp_zero_fun (σ tauTilde sigmaTilde : ℝ[X]) (z : ℝ) :
    generalizedHypergeomOp σ tauTilde sigmaTilde 0 z = 0 := by
  have h0 : deriv (0 : ℝ → ℝ) = 0 := by
    funext t
    exact deriv_const t (0 : ℝ)
  simp [generalizedHypergeomOp_def, h0]

/-- The standard hypergeometric-type differential operator
`σ(z) u''(z) + τ(z) u'(z) + λ u(z)` evaluated at `z`. -/
def hypergeomOp (σ τ : ℝ[X]) (lam : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  σ.eval z * deriv (deriv u) z + τ.eval z * deriv u z + lam * u z

/-- Definitional expansion of `hypergeomOp`. -/
theorem hypergeomOp_def (σ τ : ℝ[X]) (lam : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    hypergeomOp σ τ lam u z = σ.eval z * deriv (deriv u) z + τ.eval z * deriv u z + lam * u z :=
  rfl

@[simp, grind =]
theorem hypergeomOp_zero_fun (σ τ : ℝ[X]) (lam z : ℝ) :
    hypergeomOp σ τ lam 0 z = 0 := by
  have h0 : deriv (0 : ℝ → ℝ) = 0 := by
    funext t
    exact deriv_const t (0 : ℝ)
  simp [hypergeomOp_def, h0]

/-- Exact Nikiforov–Uvarov gauge reduction identity on an open set `U`: if `π` satisfies the
polynomial Riccati relation `π² + π (τ̃ - σ') + σ̃ = C k · σ` and `σ · ψ' = π · ψ` on `U`, then
the generalized hypergeometric operator on `Ψ = ψ · u` factors as
`σ(z) ψ(z) · (σ(z) u''(z) + (τ̃ + 2 π)(z) u'(z) + (k + π'(z)) u(z))`. -/
theorem gaugeReduction_eq {σ tauTilde sigmaTilde piPoly : ℝ[X]} {k : ℝ} {U : Set ℝ}
    {ψ u : ℝ → ℝ} {z : ℝ}
    (hU : IsOpen U) (hz : z ∈ U)
    (hRiccati : piPoly ^ 2 + piPoly * (tauTilde - σ.derivative) + sigmaTilde = C k * σ)
    (hψ1 : DifferentiableOn ℝ ψ U) (hψ2 : DifferentiableOn ℝ (deriv ψ) U)
    (hu1 : DifferentiableOn ℝ u U) (hu2 : DifferentiableOn ℝ (deriv u) U)
    (hgauge : ∀ w ∈ U, σ.eval w * deriv ψ w = piPoly.eval w * ψ w) :
    generalizedHypergeomOp σ tauTilde sigmaTilde (fun w ↦ ψ w * u w) z =
      σ.eval z * ψ z *
        hypergeomOp σ (tauTilde + C 2 * piPoly) (k + piPoly.derivative.eval z) u z := by
  have hψd : DifferentiableAt ℝ ψ z := hψ1.differentiableAt (hU.mem_nhds hz)
  have hψd2 : DifferentiableAt ℝ (deriv ψ) z := hψ2.differentiableAt (hU.mem_nhds hz)
  have hud : DifferentiableAt ℝ u z := hu1.differentiableAt (hU.mem_nhds hz)
  have hud2 : DifferentiableAt ℝ (deriv u) z := hu2.differentiableAt (hU.mem_nhds hz)
  have hprod1 : ∀ w ∈ U, deriv (fun t ↦ ψ t * u t) w = deriv ψ w * u w + ψ w * deriv u w := by
    intro w hw
    have h1 := hψ1.differentiableAt (hU.mem_nhds hw)
    have h2 := hu1.differentiableAt (hU.mem_nhds hw)
    exact (h1.hasDerivAt.mul h2.hasDerivAt).deriv
  have hderiv1 : deriv (fun t ↦ ψ t * u t) z = deriv ψ z * u z + ψ z * deriv u z :=
    hprod1 z hz
  have hderiv2 : deriv (deriv (fun t ↦ ψ t * u t)) z =
      deriv (deriv ψ) z * u z + 2 * deriv ψ z * deriv u z + ψ z * deriv (deriv u) z := by
    have hev : deriv (fun t ↦ ψ t * u t) =ᶠ[𝓝 z] fun w ↦ deriv ψ w * u w + ψ w * deriv u w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) hprod1
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun w ↦ deriv ψ w * u w + ψ w * deriv u w)
        ((deriv (deriv ψ) z * u z + deriv ψ z * deriv u z) +
          (deriv ψ z * deriv u z + ψ z * deriv (deriv u) z)) z :=
      (hψd2.hasDerivAt.mul hud.hasDerivAt).add (hψd.hasDerivAt.mul hud2.hasDerivAt)
    rw [hd.deriv]; ring
  have hgauge_d : σ.derivative.eval z * deriv ψ z + σ.eval z * deriv (deriv ψ) z =
      piPoly.derivative.eval z * ψ z + piPoly.eval z * deriv ψ z := by
    have hev : (fun w ↦ σ.eval w * deriv ψ w) =ᶠ[𝓝 z] (fun w ↦ piPoly.eval w * ψ w) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) hgauge
    have hL : HasDerivAt (fun w ↦ σ.eval w * deriv ψ w)
        (σ.derivative.eval z * deriv ψ z + σ.eval z * deriv (deriv ψ) z) z :=
      (σ.hasDerivAt z).mul hψd2.hasDerivAt
    have hR : HasDerivAt (fun w ↦ piPoly.eval w * ψ w)
        (piPoly.derivative.eval z * ψ z + piPoly.eval z * deriv ψ z) z :=
      (piPoly.hasDerivAt z).mul hψd.hasDerivAt
    exact hL.unique (hR.congr_of_eventuallyEq hev)
  have hgz : σ.eval z * deriv ψ z = piPoly.eval z * ψ z := hgauge z hz
  have hric : (piPoly.eval z) ^ 2 + piPoly.eval z * (tauTilde.eval z - σ.derivative.eval z) +
      sigmaTilde.eval z = k * σ.eval z := by
    have := congrArg (eval z) hRiccati
    simpa [eval_add, eval_sub, eval_mul, eval_pow, eval_C] using this
  rw [generalizedHypergeomOp_def, hypergeomOp_def, hderiv1, hderiv2]
  simp only [eval_add, eval_mul, eval_C]
  linear_combination
    (σ.eval z * u z) * hgauge_d
    + (tauTilde.eval z * u z + 2 * σ.eval z * deriv u z +
        (piPoly.eval z - σ.derivative.eval z) * u z) * hgz
    + (ψ z * u z) * hric

/-- Under the hypotheses of `gaugeReduction_eq`, when `σ(z) ≠ 0` and `ψ(z) ≠ 0`, `Ψ = ψ · u`
solves the generalized hypergeometric equation at `z` if and only if `u` solves the reduced
hypergeometric equation at `z`. -/
theorem generalizedHypergeomOp_eq_zero_iff {σ tauTilde sigmaTilde piPoly : ℝ[X]} {k : ℝ}
    {U : Set ℝ} {ψ u : ℝ → ℝ} {z : ℝ} (hU : IsOpen U) (hz : z ∈ U)
    (hRiccati : piPoly ^ 2 + piPoly * (tauTilde - σ.derivative) + sigmaTilde = C k * σ)
    (hψ1 : DifferentiableOn ℝ ψ U) (hψ2 : DifferentiableOn ℝ (deriv ψ) U)
    (hu1 : DifferentiableOn ℝ u U) (hu2 : DifferentiableOn ℝ (deriv u) U)
    (hgauge : ∀ w ∈ U, σ.eval w * deriv ψ w = piPoly.eval w * ψ w)
    (hσz : σ.eval z ≠ 0) (hψz : ψ z ≠ 0) :
    generalizedHypergeomOp σ tauTilde sigmaTilde (fun w ↦ ψ w * u w) z = 0 ↔
      hypergeomOp σ (tauTilde + C 2 * piPoly) (k + piPoly.derivative.eval z) u z = 0 := by
  rw [gaugeReduction_eq hU hz hRiccati hψ1 hψ2 hu1 hu2 hgauge]
  simp [mul_eq_zero, hσz, hψz]

end GaugeReduction

section Quantization

private lemma coeff_X_mul_derivative (P : ℝ[X]) (n : ℕ) :
    (X * P.derivative).coeff n = (n : ℝ) * P.coeff n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast; ring

private lemma coeff_X_sq_mul_derivative_derivative (P : ℝ[X]) (n : ℕ) :
    (X ^ 2 * P.derivative.derivative).coeff n = (n : ℝ) * ((n : ℝ) - 1) * P.coeff n := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      rw [show (X ^ 2 : ℝ[X]) = X * X by ring, mul_assoc, coeff_X_mul, coeff_X_mul_zero]
      simp
    | succ k =>
      rw [show (X ^ 2 : ℝ[X]) = X * X by ring, mul_assoc, coeff_X_mul, coeff_X_mul,
        coeff_derivative, coeff_derivative]
      push_cast; ring

/-- Nikiforov–Uvarov polynomial quantization condition: if `σ(X) = s₂ X² + s₁ X + s₀` and
`τ(X) = t₁ X + t₀` satisfy `σ · P'' + τ · P' + C λ · P = 0` for a polynomial `P` of exact
degree `n`, then `λ = -n · t₁ - n (n - 1) · s₂`. -/
theorem eigenvalue_eq_of_poly_hypergeom {s₂ s₁ s₀ t₁ t₀ lam : ℝ} {P : ℝ[X]} {n : ℕ}
    (hdeg : P.natDegree = n) (hP : P ≠ 0)
    (hode : (C s₂ * X ^ 2 + C s₁ * X + C s₀) * P.derivative.derivative +
      (C t₁ * X + C t₀) * P.derivative + C lam * P = 0) :
    lam = -(n : ℝ) * t₁ - (n : ℝ) * ((n : ℝ) - 1) * s₂ := by
  have hlc : P.coeff n ≠ 0 := hdeg ▸ leadingCoeff_ne_zero.mpr hP
  have h0 : ((C s₂ * X ^ 2 + C s₁ * X + C s₀) * P.derivative.derivative +
      (C t₁ * X + C t₀) * P.derivative + C lam * P).coeff n = 0 := by
    rw [hode, coeff_zero]
  have hP1 : P.derivative.coeff n = 0 := by
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega)]; ring
  have hP2 : P.derivative.derivative.coeff n = 0 := by
    rw [coeff_derivative, coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega)]; ring
  have hXP2 : (X * P.derivative.derivative).coeff n = 0 := by
    rw [coeff_X_mul_derivative, hP1, mul_zero]
  have hXP1 : (X * P.derivative).coeff n = (n : ℝ) * P.coeff n := coeff_X_mul_derivative P n
  have hX2P2 : (X ^ 2 * P.derivative.derivative).coeff n =
      (n : ℝ) * ((n : ℝ) - 1) * P.coeff n := coeff_X_sq_mul_derivative_derivative P n
  have hexpand : ((C s₂ * X ^ 2 + C s₁ * X + C s₀) * P.derivative.derivative +
      (C t₁ * X + C t₀) * P.derivative + C lam * P).coeff n =
      (s₂ * ((n : ℝ) * ((n : ℝ) - 1)) + t₁ * (n : ℝ) + lam) * P.coeff n := by
    have hsplit : (C s₂ * X ^ 2 + C s₁ * X + C s₀) * P.derivative.derivative +
        (C t₁ * X + C t₀) * P.derivative + C lam * P =
        C s₂ * (X ^ 2 * P.derivative.derivative) + C s₁ * (X * P.derivative.derivative) +
        C s₀ * P.derivative.derivative + C t₁ * (X * P.derivative) +
        C t₀ * P.derivative + C lam * P := by ring
    rw [hsplit]
    simp only [coeff_add, coeff_C_mul, hX2P2, hXP2, hP2, hXP1, hP1]
    ring
  rw [hexpand] at h0
  have hfac : s₂ * ((n : ℝ) * ((n : ℝ) - 1)) + t₁ * (n : ℝ) + lam = 0 :=
    (mul_eq_zero.mp h0).resolve_right hlc
  linarith

end Quantization

section PearsonRodrigues

/-- The canonical Jacobi-type Pearson weight `ρ(z) = z ^ α * (1 - z) ^ β` on `(0, 1)`. -/
def pearsonWeight (α β z : ℝ) : ℝ := z ^ α * (1 - z) ^ β

/-- Definitional expansion of `pearsonWeight`. -/
theorem pearsonWeight_def (α β z : ℝ) : pearsonWeight α β z = z ^ α * (1 - z) ^ β := rfl

@[simp, grind =]
theorem pearsonWeight_zero_zero (z : ℝ) : pearsonWeight 0 0 z = 1 := by
  simp [pearsonWeight_def]

/-- Positivity of `pearsonWeight α β z` for `z ∈ (0, 1)`. -/
theorem pearsonWeight_pos (α β : ℝ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    0 < pearsonWeight α β z := by
  rw [pearsonWeight_def]
  exact mul_pos (Real.rpow_pos_of_pos hz0 α) (Real.rpow_pos_of_pos (sub_pos.mpr hz1) β)

/-- Pearson differential equation `(σ · ρ)'(z) = τ(z) · ρ(z)` for `σ(z) = z (1 - z)` and
`τ(z) = (α + 1) - (α + β + 2) z` on `(0, 1)`. -/
theorem hasDerivAt_sigma_mul_pearsonWeight (α β : ℝ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (fun t ↦ t * (1 - t) * pearsonWeight α β t)
      (((α + 1) - (α + β + 2) * z) * pearsonWeight α β z) z := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have heq : (fun t ↦ t * (1 - t) * pearsonWeight α β t) =ᶠ[𝓝 z]
      (fun t ↦ t ^ (α + 1) * (1 - t) ^ (β + 1)) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds hz0 hz1) fun t ht ↦ ?_
    dsimp only
    rw [pearsonWeight_def, Real.rpow_add ht.1, Real.rpow_add (sub_pos.mpr ht.2),
      Real.rpow_one, Real.rpow_one]
    ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (α + 1)) ((α + 1) * z ^ α) z := by
    simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hz0.ne')
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (β + 1)) (-(β + 1) * (1 - z) ^ β) z := by
    simpa [add_sub_cancel_right] using hasDerivAt_one_sub_rpow (q := β + 1) hz1
  refine ((hd1.mul hd2).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [pearsonWeight_def, Real.rpow_add hz0, Real.rpow_add h1z, Real.rpow_one, Real.rpow_one]
  ring

/-- Rodrigues formula on `(0, 1)`:
`ρ(z)⁻¹ · (d^n / dz^n) [z^(n + α) (1 - z)^(n + β)] = n! · P_n^{(α, β)}(1 - 2 z)`. -/
theorem rodrigues_eq_factorial_mul_jacobiPoly (α β : ℝ) (n : ℕ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) :
    (pearsonWeight α β z)⁻¹ *
        iteratedDeriv n (fun t : ℝ ↦ t ^ ((n : ℝ) + α) * (1 - t) ^ ((n : ℝ) + β)) z =
      (n ! : ℝ) * (jacobiPoly ℝ α β n).eval (1 - 2 * z) := by
  have hfn : (fun t : ℝ ↦ t ^ ((n : ℝ) + α) * (1 - t) ^ ((n : ℝ) + β)) =
      (fun t : ℝ ↦ t ^ ((α + 1) + (n : ℝ) - 1) * (1 - t) ^ ((β + 1) + (n : ℝ) - 1)) := by
    funext t; congr 2 <;> ring
  rw [hfn, iteratedDeriv_beta_pow_eq_shiftedJacobiPoly (α + 1) (β + 1) n hz0 hz1,
    shiftedJacobiPoly_def]
  have hne : pearsonWeight α β z ≠ 0 := (pearsonWeight_pos α β hz0 hz1).ne'
  have href : (jacobiPoly ℝ (β + 1 - 1) (α + 1 - 1) n).eval (2 * z - 1) =
      (-1 : ℝ) ^ n * (jacobiPoly ℝ α β n).eval (1 - 2 * z) := by
    rw [add_sub_cancel_right, add_sub_cancel_right,
      show 2 * z - 1 = -(1 - 2 * z) by ring, jacobiPoly_eval_neg]
  have hmul : (eval z ((jacobiPoly ℝ (β + 1 - 1) (α + 1 - 1) n).comp (C 2 * X - 1))) =
      (-1 : ℝ) ^ n * (jacobiPoly ℝ α β n).eval (1 - 2 * z) := by
    simpa [eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one] using href
  rw [hmul, show z ^ (α + 1 - 1) * (1 - z) ^ (β + 1 - 1) = pearsonWeight α β z by
    rw [pearsonWeight_def, add_sub_cancel_right, add_sub_cancel_right]]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  calc (pearsonWeight α β z)⁻¹ *
      ((-1 : ℝ) ^ n * (n ! : ℝ) * pearsonWeight α β z *
        ((-1 : ℝ) ^ n * (jacobiPoly ℝ α β n).eval (1 - 2 * z)))
      = ((pearsonWeight α β z)⁻¹ * pearsonWeight α β z) *
        ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((n ! : ℝ) * (jacobiPoly ℝ α β n).eval (1 - 2 * z)) := by
          ring
    _ = (n ! : ℝ) * (jacobiPoly ℝ α β n).eval (1 - 2 * z) := by
          rw [inv_mul_cancel₀ hne, hsign, one_mul, one_mul]

/-- The shifted Jacobi function `z ↦ P_n^{(α, β)}(1 - 2 z)` solves the hypergeometric-type ODE
with `σ(z) = z (1 - z)`, `τ(z) = (α + 1) - (α + β + 2) z`, and `λ = n (n + α + β + 1)`. -/
theorem jacobiPoly_one_sub_two_mul_hypergeomOp (α β : ℝ) (n : ℕ) (z : ℝ) :
    hypergeomOp (X * (1 - X)) (C (α + 1) - C (α + β + 2) * X)
      ((n : ℝ) * ((n : ℝ) + α + β + 1))
      (fun t ↦ (jacobiPoly ℝ α β n).eval (1 - 2 * t)) z = 0 := by
  let P : ℝ[X] := jacobiPoly ℝ α β n
  have hd1 : ∀ t : ℝ, deriv (fun s ↦ P.eval (1 - 2 * s)) t =
      -2 * P.derivative.eval (1 - 2 * t) := fun t ↦ (hasDerivAt_eval_one_sub_two_mul P t).deriv
  have hd2 : deriv (deriv (fun s ↦ P.eval (1 - 2 * s))) z =
      4 * P.derivative.derivative.eval (1 - 2 * z) := by
    have hfun : deriv (fun s ↦ P.eval (1 - 2 * s)) =
        fun t ↦ -2 * P.derivative.eval (1 - 2 * t) := funext hd1
    rw [hfun]
    have hcomp := (hasDerivAt_eval_one_sub_two_mul P.derivative z).const_mul (-2)
    rw [hcomp.deriv]; ring
  have hode := congrArg (eval (1 - 2 * z)) (jacobiPoly_ode ℝ α β n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero] at hode
  rw [hypergeomOp_def, hd1 z, hd2]
  simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one]
  linear_combination hode

end PearsonRodrigues

section CanonicalSolution

/-- The canonical Nikiforov–Uvarov Jacobi eigenfunction
`z^p · (1 - z)^q · P_n^{(2 p, 2 q - 1)}(1 - 2 z)` on `(0, 1)`. -/
def canonicalSol (p q : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  z ^ p * (1 - z) ^ q * (jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * z)

/-- Definitional expansion of `canonicalSol`. -/
theorem canonicalSol_def (p q : ℝ) (n : ℕ) (z : ℝ) :
    canonicalSol p q n z =
      z ^ p * (1 - z) ^ q * (jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * z) := rfl

@[simp, grind =]
theorem canonicalSol_zero (p q z : ℝ) :
    canonicalSol p q 0 z = z ^ p * (1 - z) ^ q := by
  simp [canonicalSol_def]

/-- Exact polynomial Riccati identity for the canonical three-parameter Nikiforov–Uvarov
equation on `(0, 1)`. -/
theorem canonical_riccati_identity {A₁ A₂ A₃ p q : ℝ}
    (hp : p ^ 2 = A₁) (hq : q * (q - 1) = A₁ + A₂ + A₃) :
    (C p - C (p + q) * X) ^ 2 +
      (C p - C (p + q) * X) * (((1 : ℝ[X]) - X) - (X * ((1 : ℝ[X]) - X)).derivative) +
      (-C A₁ - C A₂ * X - C A₃ * X ^ 2) =
      C (A₃ - (p + q) ^ 2 + (p + q)) * (X * ((1 : ℝ[X]) - X)) := by
  have hder : (X * ((1 : ℝ[X]) - X)).derivative = (1 : ℝ[X]) - C 2 * X := by
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_one, map_ofNat]
    ring
  rw [hder]
  have hA₁ : A₁ = p ^ 2 := hp.symm
  have hA₂ : A₂ = q * (q - 1) - p ^ 2 - A₃ := by linarith
  subst hA₁; subst hA₂
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  ring

/-- Exact three-parameter Nikiforov–Uvarov ODE solution theorem on `(0, 1)`: whenever
`p² = A₁`, `q (q - 1) = A₁ + A₂ + A₃`, and `(n + p + q)² = A₃`, the function
`canonicalSol p q n` solves
`Ψ''(z) + z⁻¹ Ψ'(z) + (-A₁ - A₂ z - A₃ z²) / (z² (1 - z)²) Ψ(z) = 0` at every `z ∈ (0, 1)`. -/
theorem canonicalSol_ode {A₁ A₂ A₃ p q : ℝ} {n : ℕ} {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (hp : p ^ 2 = A₁) (hq : q * (q - 1) = A₁ + A₂ + A₃)
    (hquant : ((n : ℝ) + p + q) ^ 2 = A₃) :
    deriv (deriv (canonicalSol p q n)) z + z⁻¹ * deriv (canonicalSol p q n) z +
      (-A₁ - A₂ * z - A₃ * z ^ 2) / (z ^ 2 * (1 - z) ^ 2) * canonicalSol p q n z = 0 := by
  let σ : ℝ[X] := X * (1 - X)
  let tauTilde : ℝ[X] := 1 - X
  let sigmaTilde : ℝ[X] := -C A₁ - C A₂ * X - C A₃ * X ^ 2
  let piPoly : ℝ[X] := C p - C (p + q) * X
  let k : ℝ := A₃ - (p + q) ^ 2 + (p + q)
  let ψ : ℝ → ℝ := fun t ↦ t ^ p * (1 - t) ^ q
  let u : ℝ → ℝ := fun t ↦ (jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * t)
  have hU : IsOpen (Ioo (0 : ℝ) 1) := isOpen_Ioo
  have hzU : z ∈ Ioo (0 : ℝ) 1 := ⟨hz0, hz1⟩
  have hψ_deriv : ∀ w ∈ Ioo (0 : ℝ) 1,
      HasDerivAt ψ ((p * w ^ (p - 1)) * (1 - w) ^ q + w ^ p * (-q * (1 - w) ^ (q - 1))) w := by
    intro w hw
    exact (Real.hasDerivAt_rpow_const (Or.inl hw.1.ne')).mul (hasDerivAt_one_sub_rpow hw.2)
  have hψ1 : DifferentiableOn ℝ ψ (Ioo 0 1) :=
    fun w hw ↦ (hψ_deriv w hw).differentiableAt.differentiableWithinAt
  have hψ2 : DifferentiableOn ℝ (deriv ψ) (Ioo 0 1) := by
    intro w hw
    have hev : deriv ψ =ᶠ[𝓝 w] fun t ↦
        p * t ^ (p - 1) * (1 - t) ^ q + t ^ p * (-q * (1 - t) ^ (q - 1)) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hw.1 hw.2) fun t ht ↦ (hψ_deriv t ht).deriv
    refine DifferentiableAt.differentiableWithinAt ?_
    rw [hev.differentiableAt_iff]
    have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ (p - 1)) w :=
      (Real.hasDerivAt_rpow_const (Or.inl hw.1.ne')).differentiableAt
    have h2 : DifferentiableAt ℝ (fun t : ℝ ↦ (1 - t) ^ q) w :=
      (hasDerivAt_one_sub_rpow hw.2).differentiableAt
    have h3 : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ p) w :=
      (Real.hasDerivAt_rpow_const (Or.inl hw.1.ne')).differentiableAt
    have h4 : DifferentiableAt ℝ (fun t : ℝ ↦ (1 - t) ^ (q - 1)) w :=
      (hasDerivAt_one_sub_rpow hw.2).differentiableAt
    exact ((h1.const_mul p).mul h2).add (h3.mul (h4.const_mul (-q)))
  have hu1 : DifferentiableOn ℝ u (Ioo 0 1) :=
    fun w _ ↦ (hasDerivAt_eval_one_sub_two_mul
      (jacobiPoly ℝ (2 * p) (2 * q - 1) n) w).differentiableAt.differentiableWithinAt
  have hu2 : DifferentiableOn ℝ (deriv u) (Ioo 0 1) := by
    have hfun : deriv u = fun t ↦
        -2 * (jacobiPoly ℝ (2 * p) (2 * q - 1) n).derivative.eval (1 - 2 * t) :=
      funext fun t ↦ (hasDerivAt_eval_one_sub_two_mul (jacobiPoly ℝ (2 * p) (2 * q - 1) n) t).deriv
    rw [hfun]
    intro w _
    exact ((hasDerivAt_eval_one_sub_two_mul
      (jacobiPoly ℝ (2 * p) (2 * q - 1) n).derivative w).const_mul
      (-2)).differentiableAt.differentiableWithinAt
  have hgauge : ∀ w ∈ Ioo (0 : ℝ) 1, σ.eval w * deriv ψ w = piPoly.eval w * ψ w := by
    intro w hw
    have hw1 : 0 < 1 - w := sub_pos.mpr hw.2
    rw [(hψ_deriv w hw).deriv]
    simp only [σ, piPoly, ψ, eval_sub, eval_mul, eval_C, eval_X, eval_one]
    have hp_id : w * w ^ (p - 1) = w ^ p := by
      rw [Real.rpow_sub hw.1, Real.rpow_one, mul_div_cancel₀ _ hw.1.ne']
    have hq_id : (1 - w) * (1 - w) ^ (q - 1) = (1 - w) ^ q := by
      rw [Real.rpow_sub hw1, Real.rpow_one, mul_div_cancel₀ _ hw1.ne']
    calc w * (1 - w) * (p * w ^ (p - 1) * (1 - w) ^ q + w ^ p * (-q * (1 - w) ^ (q - 1)))
        = p * (w * w ^ (p - 1)) * (1 - w) * (1 - w) ^ q -
          q * w * w ^ p * ((1 - w) * (1 - w) ^ (q - 1)) := by ring
      _ = p * w ^ p * (1 - w) * (1 - w) ^ q - q * w * w ^ p * (1 - w) ^ q := by
          rw [hp_id, hq_id]
      _ = (p - (p + q) * w) * (w ^ p * (1 - w) ^ q) := by ring
  have hred := gaugeReduction_eq hU hzU (canonical_riccati_identity hp hq)
    hψ1 hψ2 hu1 hu2 hgauge
  have hτ_eq : tauTilde + C 2 * piPoly = C (2 * p + 1) - C (2 * p + (2 * q - 1) + 2) * X := by
    simp only [tauTilde, piPoly, map_add, map_sub, map_mul, map_ofNat, map_one]
    ring
  have hπd : piPoly.derivative.eval z = -(p + q) := by
    simp [piPoly]
  have hlam_eq : k + piPoly.derivative.eval z = (n : ℝ) * ((n : ℝ) + 2 * p + (2 * q - 1) + 1) := by
    rw [hπd]; dsimp only [k]; linear_combination -hquant
  have hhyp0 : hypergeomOp σ (tauTilde + C 2 * piPoly) (k + piPoly.derivative.eval z) u z = 0 := by
    rw [hτ_eq, hlam_eq]
    exact jacobiPoly_one_sub_two_mul_hypergeomOp (2 * p) (2 * q - 1) n z
  have hgen0 : generalizedHypergeomOp σ tauTilde sigmaTilde (canonicalSol p q n) z = 0 := by
    have hfun : (fun w ↦ ψ w * u w) = canonicalSol p q n := rfl
    rw [← hfun, hred, hhyp0, mul_zero]
  rw [generalizedHypergeomOp_def] at hgen0
  simp only [σ, tauTilde, sigmaTilde, eval_sub, eval_mul, eval_pow, eval_neg, eval_C, eval_X,
    eval_one] at hgen0
  have hz_ne : z ≠ 0 := hz0.ne'
  have h1z_ne : 1 - z ≠ 0 := (sub_pos.mpr hz1).ne'
  have hden : z ^ 2 * (1 - z) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hz_ne) (pow_ne_zero 2 h1z_ne)
  field_simp [hz_ne, h1z_ne, hden]
  linear_combination hgen0

/-- Linear quantization identity relating `p`, `q`, `n`, `A₁`, and `A₃`:
if `p² = A₁` and `(n + p + q)² = A₃`, then `2 (n + q) p = A₃ - A₁ - (n + q)²`. -/
theorem canonicalSol_quantization_linear {A₁ A₃ p q : ℝ} {n : ℕ}
    (hp : p ^ 2 = A₁) (hquant : ((n : ℝ) + p + q) ^ 2 = A₃) :
    2 * ((n : ℝ) + q) * p = A₃ - A₁ - ((n : ℝ) + q) ^ 2 := by
  linear_combination hquant - hp

/-- Explicit formula for `p` when `n + q ≠ 0` under `p² = A₁` and `(n + p + q)² = A₃`. -/
theorem canonicalSol_p_eq {A₁ A₃ p q : ℝ} {n : ℕ}
    (hp : p ^ 2 = A₁) (hquant : ((n : ℝ) + p + q) ^ 2 = A₃) (hnq : (n : ℝ) + q ≠ 0) :
    p = (A₃ - A₁ - ((n : ℝ) + q) ^ 2) / (2 * ((n : ℝ) + q)) := by
  have hlin := canonicalSol_quantization_linear hp hquant
  have h2 : 2 * ((n : ℝ) + q) ≠ 0 := mul_ne_zero two_ne_zero hnq
  field_simp [h2]
  linarith

end CanonicalSolution

section ExponentialPullback

/-- The exponential change of variable `z(r) = c · exp (-β r)`. -/
def expCoord (c β r : ℝ) : ℝ := c * Real.exp (-β * r)

/-- Definitional expansion of `expCoord`. -/
theorem expCoord_def (c β r : ℝ) : expCoord c β r = c * Real.exp (-β * r) := rfl

@[simp, grind =]
theorem expCoord_zero (c β : ℝ) : expCoord c β 0 = c := by
  simp [expCoord_def]

@[simp, grind =]
theorem expCoord_zero_left (β r : ℝ) : expCoord 0 β r = 0 := by
  simp [expCoord_def]

@[simp, grind =]
theorem expCoord_zero_mid (c r : ℝ) : expCoord c 0 r = c := by
  simp [expCoord_def]

/-- Positivity of `expCoord c β r` for `0 < c`. -/
theorem expCoord_pos {c : ℝ} (hc : 0 < c) (β r : ℝ) : 0 < expCoord c β r :=
  mul_pos hc (Real.exp_pos _)

/-- `expCoord c β r < 1` whenever `0 < c ≤ 1`, `0 < β`, and `0 < r`. -/
theorem expCoord_lt_one {c β r : ℝ} (hc1 : c ≤ 1) (hβ : 0 < β) (hr : 0 < r) :
    expCoord c β r < 1 := by
  rw [expCoord_def]
  have hexp : Real.exp (-β * r) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  nlinarith [Real.exp_pos (-β * r)]

/-- Derivative of `expCoord c β` at `r`: `z'(r) = -β · z(r)`. -/
theorem hasDerivAt_expCoord (c β r : ℝ) :
    HasDerivAt (expCoord c β) (-β * expCoord c β r) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -β * t) (-β) r := by
    simpa using (hasDerivAt_id r).const_mul (-β)
  have h2 : HasDerivAt (fun t : ℝ ↦ c * Real.exp (-β * t)) (c * (Real.exp (-β * r) * (-β))) r :=
    (h1.exp).const_mul c
  refine h2.congr_deriv ?_
  rw [expCoord_def]; ring

/-- First derivative of `F(r) = Y(expCoord c β r)`: `F'(r) = -β · z(r) · Y'(z(r))`. -/
theorem hasDerivAt_comp_expCoord {Y : ℝ → ℝ} {c β r : ℝ}
    (hY : DifferentiableAt ℝ Y (expCoord c β r)) :
    HasDerivAt (fun t ↦ Y (expCoord c β t))
      (-β * expCoord c β r * deriv Y (expCoord c β r)) r := by
  have hcomp : HasDerivAt (Y ∘ expCoord c β)
      (deriv Y (expCoord c β r) * (-β * expCoord c β r)) r :=
    hY.hasDerivAt.comp r (hasDerivAt_expCoord c β r)
  exact hcomp.congr_deriv (by ring)

/-- Second derivative of `F(r) = Y(expCoord c β r)`:
`F''(r) = β² z(r)² (Y''(z(r)) + z(r)⁻¹ Y'(z(r)))`. -/
theorem hasDerivAt_deriv_comp_expCoord {Y : ℝ → ℝ} {c β r : ℝ}
    (hc : 0 < c) (hY1 : ∀ᶠ w in 𝓝 (expCoord c β r), DifferentiableAt ℝ Y w)
    (hY2 : DifferentiableAt ℝ (deriv Y) (expCoord c β r)) :
    HasDerivAt (deriv (fun t ↦ Y (expCoord c β t)))
      (β ^ 2 * (expCoord c β r) ^ 2 *
        (deriv (deriv Y) (expCoord c β r) + (expCoord c β r)⁻¹ * deriv Y (expCoord c β r))) r := by
  have hcont : ContinuousAt (expCoord c β) r := (hasDerivAt_expCoord c β r).continuousAt
  have hev : deriv (fun t ↦ Y (expCoord c β t)) =ᶠ[𝓝 r]
      fun t ↦ -β * expCoord c β t * deriv Y (expCoord c β t) := by
    filter_upwards [hcont.preimage_mem_nhds hY1] with t ht
    exact (hasDerivAt_comp_expCoord ht).deriv
  have hd_z : HasDerivAt (fun t ↦ -β * expCoord c β t) (β ^ 2 * expCoord c β r) r :=
    ((hasDerivAt_expCoord c β r).const_mul (-β)).congr_deriv (by ring)
  have hd_Yp : HasDerivAt (fun t ↦ deriv Y (expCoord c β t))
      (-β * expCoord c β r * deriv (deriv Y) (expCoord c β r)) r := by
    have hcomp : HasDerivAt ((deriv Y) ∘ expCoord c β)
        (deriv (deriv Y) (expCoord c β r) * (-β * expCoord c β r)) r :=
      hY2.hasDerivAt.comp r (hasDerivAt_expCoord c β r)
    exact hcomp.congr_deriv (by ring)
  refine ((hd_z.mul hd_Yp).congr_of_eventuallyEq hev).congr_deriv ?_
  have hz_ne : expCoord c β r ≠ 0 := (expCoord_pos hc β r).ne'
  field_simp [hz_ne]
  ring

/-- The radial Nikiforov–Uvarov Jacobi eigenfunction
`r ↦ canonicalSol p q n (c · exp (-β r))` on `(0, ∞)`. -/
def radialCanonicalSol (c β p q : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  canonicalSol p q n (expCoord c β r)

/-- Definitional expansion of `radialCanonicalSol`. -/
theorem radialCanonicalSol_def (c β p q : ℝ) (n : ℕ) (r : ℝ) :
    radialCanonicalSol c β p q n r = canonicalSol p q n (expCoord c β r) := rfl

@[simp, grind =]
theorem radialCanonicalSol_zero (c β p q r : ℝ) :
    radialCanonicalSol c β p q 0 r = (expCoord c β r) ^ p * (1 - expCoord c β r) ^ q := by
  simp [radialCanonicalSol_def]

private lemma differentiableAt_canonicalSol {p q : ℝ} {n : ℕ} {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) : DifferentiableAt ℝ (canonicalSol p q n) z := by
  have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ p) z :=
    (Real.hasDerivAt_rpow_const (Or.inl hz0.ne')).differentiableAt
  have h2 : DifferentiableAt ℝ (fun t : ℝ ↦ (1 - t) ^ q) z :=
    (hasDerivAt_one_sub_rpow hz1).differentiableAt
  have h3 : DifferentiableAt ℝ
      (fun t : ℝ ↦ (jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * t)) z :=
    (hasDerivAt_eval_one_sub_two_mul (jacobiPoly ℝ (2 * p) (2 * q - 1) n) z).differentiableAt
  exact (h1.mul h2).mul h3

private lemma hasDerivAt_canonicalSol_aux (p q : ℝ) (n : ℕ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (canonicalSol p q n)
      (z ^ p * (1 - z) ^ q *
        ((p / z - q / (1 - z)) * (jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * z) +
          (-2) * (jacobiPoly ℝ (2 * p) (2 * q - 1) n).derivative.eval (1 - 2 * z))) z := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * z ^ (p - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz0.ne')
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ q) (-q * (1 - z) ^ (q - 1)) z :=
    hasDerivAt_one_sub_rpow hz1
  have hd3 : HasDerivAt (fun t : ℝ ↦ (jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * t))
      (-2 * (jacobiPoly ℝ (2 * p) (2 * q - 1) n).derivative.eval (1 - 2 * z)) z :=
    hasDerivAt_eval_one_sub_two_mul (jacobiPoly ℝ (2 * p) (2 * q - 1) n) z
  have hmul : HasDerivAt (fun t : ℝ ↦ (t ^ p * (1 - t) ^ q) *
      (jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * t))
      (((p * z ^ (p - 1)) * (1 - z) ^ q + z ^ p * (-q * (1 - z) ^ (q - 1))) *
          (jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * z) +
        (z ^ p * (1 - z) ^ q) *
          (-2 * (jacobiPoly ℝ (2 * p) (2 * q - 1) n).derivative.eval (1 - 2 * z))) z :=
    (hd1.mul hd2).mul hd3
  refine hmul.congr_deriv ?_
  have hp_id : z ^ (p - 1) = z ^ p / z := by
    rw [Real.rpow_sub hz0, Real.rpow_one]
  have hq_id : (1 - z) ^ (q - 1) = (1 - z) ^ q / (1 - z) := by
    rw [Real.rpow_sub h1z, Real.rpow_one]
  rw [hp_id, hq_id]
  field_simp [hz0.ne', h1z.ne']
  ring

private lemma differentiableAt_deriv_canonicalSol {p q : ℝ} {n : ℕ} {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) : DifferentiableAt ℝ (deriv (canonicalSol p q n)) z := by
  have hev : deriv (canonicalSol p q n) =ᶠ[𝓝 z] fun t ↦
      t ^ p * (1 - t) ^ q *
        ((p / t - q / (1 - t)) * (jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * t) +
          (-2) * (jacobiPoly ℝ (2 * p) (2 * q - 1) n).derivative.eval (1 - 2 * t)) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hz0 hz1) fun t ht ↦
      (hasDerivAt_canonicalSol_aux p q n ht.1 ht.2).deriv
  rw [hev.differentiableAt_iff]
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have hzp : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ p) z :=
    (Real.hasDerivAt_rpow_const (Or.inl hz0.ne')).differentiableAt
  have h1zq : DifferentiableAt ℝ (fun t : ℝ ↦ (1 - t) ^ q) z :=
    (hasDerivAt_one_sub_rpow hz1).differentiableAt
  have hdiv1 : DifferentiableAt ℝ (fun t : ℝ ↦ p / t) z :=
    (differentiableAt_const p).div differentiableAt_id hz0.ne'
  have hdiv2 : DifferentiableAt ℝ (fun t : ℝ ↦ q / (1 - t)) z :=
    (differentiableAt_const q).div ((differentiableAt_const 1).sub differentiableAt_id) h1z.ne'
  have hP1 : DifferentiableAt ℝ
      (fun t : ℝ ↦ (jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * t)) z :=
    (hasDerivAt_eval_one_sub_two_mul (jacobiPoly ℝ (2 * p) (2 * q - 1) n) z).differentiableAt
  have hP2 : DifferentiableAt ℝ
      (fun t : ℝ ↦ (jacobiPoly ℝ (2 * p) (2 * q - 1) n).derivative.eval (1 - 2 * t)) z :=
    (hasDerivAt_eval_one_sub_two_mul
      (jacobiPoly ℝ (2 * p) (2 * q - 1) n).derivative z).differentiableAt
  exact (hzp.mul h1zq).mul (((hdiv1.sub hdiv2).mul hP1).add (hP2.const_mul (-2)))

/-- `radialCanonicalSol c β p q n` is differentiable at every `r > 0` whenever `0 < c ≤ 1`
and `β > 0`. -/
theorem differentiableAt_radialCanonicalSol {c β p q : ℝ} {n : ℕ} {r : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hβ : 0 < β) (hr : 0 < r) :
    DifferentiableAt ℝ (radialCanonicalSol c β p q n) r :=
  (differentiableAt_canonicalSol (expCoord_pos hc0 β r)
    (expCoord_lt_one hc1 hβ hr)).comp r (hasDerivAt_expCoord c β r).differentiableAt

/-- The first radial derivative `deriv (radialCanonicalSol c β p q n)` is differentiable at every
`r > 0` whenever `0 < c ≤ 1` and `β > 0`. -/
theorem differentiableAt_deriv_radialCanonicalSol {c β p q : ℝ} {n : ℕ} {r : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hβ : 0 < β) (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (radialCanonicalSol c β p q n)) r := by
  have hev : deriv (radialCanonicalSol c β p q n) =ᶠ[𝓝 r]
      fun t ↦ -β * expCoord c β t * deriv (canonicalSol p q n) (expCoord c β t) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht ↦ ?_
    exact (hasDerivAt_comp_expCoord
      (differentiableAt_canonicalSol (expCoord_pos hc0 β t)
        (expCoord_lt_one hc1 hβ ht))).deriv
  rw [hev.differentiableAt_iff]
  have hz0 : 0 < expCoord c β r := expCoord_pos hc0 β r
  have hz1 : expCoord c β r < 1 := expCoord_lt_one hc1 hβ hr
  have h1 : DifferentiableAt ℝ (fun t ↦ -β * expCoord c β t) r :=
    (hasDerivAt_expCoord c β r).differentiableAt.const_mul (-β)
  have h2 : DifferentiableAt ℝ (fun t ↦ deriv (canonicalSol p q n) (expCoord c β t)) r :=
    (differentiableAt_deriv_canonicalSol hz0 hz1).comp r
      (hasDerivAt_expCoord c β r).differentiableAt
  exact h1.mul h2

/-- Exact radial ODE solved by `radialCanonicalSol c β p q n` on `(0, ∞)`:
under `p² = A₁`, `q (q - 1) = A₁ + A₂ + A₃`, and `(n + p + q)² = A₃`, for every `r > 0`,
`F''(r) + β² (-A₁ - A₂ z(r) - A₃ z(r)²) / (1 - z(r))² · F(r) = 0`. -/
theorem radialCanonicalSol_ode {c β A₁ A₂ A₃ p q : ℝ} {n : ℕ} {r : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hβ : 0 < β) (hr : 0 < r)
    (hp : p ^ 2 = A₁) (hq : q * (q - 1) = A₁ + A₂ + A₃)
    (hquant : ((n : ℝ) + p + q) ^ 2 = A₃) :
    deriv (deriv (radialCanonicalSol c β p q n)) r +
      β ^ 2 * (-A₁ - A₂ * expCoord c β r - A₃ * (expCoord c β r) ^ 2) /
        (1 - expCoord c β r) ^ 2 * radialCanonicalSol c β p q n r = 0 := by
  have hz0 : 0 < expCoord c β r := expCoord_pos hc0 β r
  have hz1 : expCoord c β r < 1 := expCoord_lt_one hc1 hβ hr
  have hY1 : ∀ᶠ w in 𝓝 (expCoord c β r), DifferentiableAt ℝ (canonicalSol p q n) w :=
    Filter.eventually_of_mem (Ioo_mem_nhds hz0 hz1) fun w hw ↦
      differentiableAt_canonicalSol hw.1 hw.2
  have hY2 : DifferentiableAt ℝ (deriv (canonicalSol p q n)) (expCoord c β r) :=
    differentiableAt_deriv_canonicalSol hz0 hz1
  have hd2 := (hasDerivAt_deriv_comp_expCoord hc0 hY1 hY2).deriv
  have hode := canonicalSol_ode hz0 hz1 hp hq hquant
  rw [show radialCanonicalSol c β p q n = fun t ↦ canonicalSol p q n (expCoord c β t) from rfl,
    hd2]
  have hz_ne : expCoord c β r ≠ 0 := hz0.ne'
  have h1z_ne : 1 - expCoord c β r ≠ 0 := (sub_pos.mpr hz1).ne'
  have hden : (expCoord c β r) ^ 2 * (1 - expCoord c β r) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hz_ne) (pow_ne_zero 2 h1z_ne)
  have hscale := congrArg (fun x ↦ β ^ 2 * (expCoord c β r) ^ 2 * x) hode
  simp only [mul_zero] at hscale
  rw [← hscale]
  field_simp [hz_ne, h1z_ne, hden]

/-- Exact radial derivative formula for `radialCanonicalSol c β p q (n + 1)` at `r > 0`, using
the Jacobi derivative identity
`d/dx P_{n+1}^{(α, β)}(x) = ((n + α + β + 2) / 2) P_n^{(α+1, β+1)}(x)`. -/
theorem hasDerivAt_radialCanonicalSol_succ {c β p q : ℝ} (n : ℕ) {r : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hβ : 0 < β) (hr : 0 < r) :
    HasDerivAt (radialCanonicalSol c β p q (n + 1))
      ((expCoord c β r) ^ p * (1 - expCoord c β r) ^ q *
        (β * (-p + q * expCoord c β r / (1 - expCoord c β r)) *
          (jacobiPoly ℝ (2 * p) (2 * q - 1) (n + 1)).eval (1 - 2 * expCoord c β r) +
        β * expCoord c β r * (((n + 1 : ℕ) : ℝ) + 2 * p + 2 * q) *
          (jacobiPoly ℝ (2 * p + 1) (2 * q) n).eval (1 - 2 * expCoord c β r))) r := by
  have hz0 : 0 < expCoord c β r := expCoord_pos hc0 β r
  have hz1 : expCoord c β r < 1 := expCoord_lt_one hc1 hβ hr
  have hcomp : HasDerivAt (canonicalSol p q (n + 1) ∘ expCoord c β) _ r :=
    (hasDerivAt_canonicalSol_aux p q (n + 1) hz0 hz1).comp r (hasDerivAt_expCoord c β r)
  refine hcomp.congr_deriv ?_
  have hjd := congrArg (eval (1 - 2 * expCoord c β r))
    (derivative_jacobiPoly_succ ℝ (2 * p) (2 * q - 1) n)
  simp only [eval_mul, eval_C] at hjd
  rw [hjd, show 2 * q - 1 + 1 = 2 * q by ring]
  have hz_ne : expCoord c β r ≠ 0 := hz0.ne'
  have h1z_ne : 1 - expCoord c β r ≠ 0 := (sub_pos.mpr hz1).ne'
  push_cast
  field_simp [hz_ne, h1z_ne]
  ring

/-- Exact radial derivative formula for the ground-state (`n = 0`) eigenfunction
`radialCanonicalSol c β p q 0` at `r > 0`. -/
theorem hasDerivAt_radialCanonicalSol_zero {c β p q : ℝ} {r : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hβ : 0 < β) (hr : 0 < r) :
    HasDerivAt (radialCanonicalSol c β p q 0)
      ((expCoord c β r) ^ p * (1 - expCoord c β r) ^ q *
        (β * (-p + q * expCoord c β r / (1 - expCoord c β r)))) r := by
  have hz0 : 0 < expCoord c β r := expCoord_pos hc0 β r
  have hz1 : expCoord c β r < 1 := expCoord_lt_one hc1 hβ hr
  have hcomp : HasDerivAt (canonicalSol p q 0 ∘ expCoord c β) _ r :=
    (hasDerivAt_canonicalSol_aux p q 0 hz0 hz1).comp r (hasDerivAt_expCoord c β r)
  refine hcomp.congr_deriv ?_
  simp only [jacobiPoly_zero, eval_one, derivative_one, eval_zero, mul_one, mul_zero, add_zero]
  have hz_ne : expCoord c β r ≠ 0 := hz0.ne'
  have h1z_ne : 1 - expCoord c β r ≠ 0 := (sub_pos.mpr hz1).ne'
  field_simp [hz_ne, h1z_ne]
  ring

private lemma exists_bound_radialCanonicalSol {c β p q : ℝ} (n : ℕ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hβ : 0 < β) (hqc : 0 ≤ q ∨ c < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioi (0 : ℝ),
      |radialCanonicalSol c β p q n r| ≤ M * Real.exp (-(β * p) * r) := by
  have hPcont : ContinuousOn
      (fun x : ℝ ↦ |(jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * x)|) (Icc 0 1) :=
    ((jacobiPoly ℝ (2 * p) (2 * q - 1) n).continuous.comp
      (continuous_const.sub (continuous_const.mul continuous_id))).abs.continuousOn
  obtain ⟨xP, _, hxP⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hPcont
  set MP := |(jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * xP)|
  have hMP : 0 ≤ MP := abs_nonneg _
  have hQbound : ∃ MQ : ℝ, 0 ≤ MQ ∧ ∀ r ∈ Ioi (0 : ℝ), |(1 - expCoord c β r) ^ q| ≤ MQ := by
    rcases hqc with hq0 | hc_lt
    · refine ⟨1, zero_le_one, fun r hr ↦ ?_⟩
      have hz0 : 0 < expCoord c β r := expCoord_pos hc0 β r
      have hz1 : expCoord c β r < 1 := expCoord_lt_one hc1 hβ hr
      have h1z_pos : 0 < 1 - expCoord c β r := sub_pos.mpr hz1
      rw [abs_of_pos (Real.rpow_pos_of_pos h1z_pos q)]
      exact Real.rpow_le_one h1z_pos.le (by linarith) hq0
    · have hcontQ : ContinuousOn (fun x : ℝ ↦ |(1 - x) ^ q|) (Icc 0 c) := by
        refine (ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn ?_).abs
        intro x hx
        exact Or.inl (by change 1 - x ≠ 0; linarith [hx.2])
      obtain ⟨xQ, _, hxQ⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hc0.le) hcontQ
      refine ⟨|(1 - xQ) ^ q|, abs_nonneg _, fun r hr ↦ ?_⟩
      have hz0 : 0 < expCoord c β r := expCoord_pos hc0 β r
      have hzc : expCoord c β r ≤ c := by
        rw [expCoord_def]
        have hexp : Real.exp (-β * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.out])
        nlinarith
      exact hxQ ⟨hz0.le, hzc⟩
  obtain ⟨MQ, hMQ, hQ⟩ := hQbound
  refine ⟨c ^ p * MQ * MP, by positivity, fun r hr ↦ ?_⟩
  have hz0 : 0 < expCoord c β r := expCoord_pos hc0 β r
  have hz1 : expCoord c β r < 1 := expCoord_lt_one hc1 hβ hr
  rw [radialCanonicalSol_def, canonicalSol_def, abs_mul, abs_mul]
  have hzp : |(expCoord c β r) ^ p| = c ^ p * Real.exp (-(β * p) * r) := by
    rw [abs_of_pos (Real.rpow_pos_of_pos hz0 p), expCoord_def,
      Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  have hPb : |(jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * expCoord c β r)| ≤ MP :=
    hxP ⟨hz0.le, hz1.le⟩
  have hQb : |(1 - expCoord c β r) ^ q| ≤ MQ := hQ r hr
  calc |(expCoord c β r) ^ p| * |(1 - expCoord c β r) ^ q| *
      |(jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * expCoord c β r)|
      ≤ (c ^ p * Real.exp (-(β * p) * r)) * MQ * MP := by
        rw [hzp]
        gcongr
    _ = c ^ p * MQ * MP * Real.exp (-(β * p) * r) := by ring

/-- Exponential decay at infinity: when `0 < c ≤ 1`, `0 < β`, `0 < p`, and either `0 ≤ q` or
`c < 1`, `radialCanonicalSol c β p q n r → 0` as `r → ∞`. -/
theorem tendsto_radialCanonicalSol_atTop {c β p q : ℝ} (n : ℕ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hβ : 0 < β) (hp : 0 < p) (hqc : 0 ≤ q ∨ c < 1) :
    Tendsto (radialCanonicalSol c β p q n) atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := exists_bound_radialCanonicalSol n hc0 hc1 hβ hqc
  have hexp0 : Tendsto (fun r : ℝ ↦ M * Real.exp (-(β * p) * r)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ -(β * p) * r) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos hβ hp)) tendsto_id
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul M
  refine squeeze_zero_norm' ?_ hexp0
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simpa [Real.norm_eq_abs] using hM r hr

/-- Regular vanishing at the origin: when `c = 1` and `0 < q`,
`radialCanonicalSol 1 β p q n r → 0` as `r → 0⁺`. -/
theorem tendsto_radialCanonicalSol_zero_right {β p q : ℝ} (n : ℕ)
    (hq : 0 < q) :
    Tendsto (radialCanonicalSol 1 β p q n) (𝓝[>] 0) (𝓝 0) := by
  have hz_tend : Tendsto (expCoord 1 β) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (expCoord 1 β) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have ht : Tendsto (expCoord 1 β) (𝓝[>] 0) (𝓝 (expCoord 1 β 0)) :=
      hc.continuousWithinAt.tendsto
    have h0 : expCoord 1 β 0 = 1 := by simp [expCoord_def]
    rwa [h0] at ht
  have h1 : Tendsto (fun r ↦ (expCoord 1 β r) ^ p) (𝓝[>] 0) (𝓝 1) := by
    have ht := (Real.continuousAt_rpow_const (1 : ℝ) p (Or.inl one_ne_zero)).tendsto.comp hz_tend
    simpa only [Function.comp_def, Real.one_rpow] using ht
  have h2 : Tendsto (fun r ↦ (1 - expCoord 1 β r) ^ q) (𝓝[>] 0) (𝓝 0) := by
    have hsub : Tendsto (fun r : ℝ ↦ 1 - expCoord 1 β r) (𝓝[>] 0) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hz_tend
    rw [sub_self] at hsub
    have ht := (Real.continuous_rpow_const hq.le).continuousAt.tendsto.comp hsub
    simpa only [Function.comp_def, Real.zero_rpow hq.ne'] using ht
  have h3 : Tendsto (fun r ↦ (jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * expCoord 1 β r))
      (𝓝[>] 0) (𝓝 ((jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * 1))) := by
    have hpoly : Continuous fun x : ℝ ↦ (jacobiPoly ℝ (2 * p) (2 * q - 1) n).eval (1 - 2 * x) :=
      (jacobiPoly ℝ (2 * p) (2 * q - 1) n).continuous.comp
        (continuous_const.sub (continuous_const.mul continuous_id))
    exact hpoly.continuousAt.tendsto.comp hz_tend
  have hprod := (h1.mul h2).mul h3
  simp only [mul_zero, zero_mul] at hprod
  exact hprod

/-- `L²((0, ∞))` bound-state square-integrability of `radialCanonicalSol c β p q n` whenever
`0 < c ≤ 1`, `0 < β`, `0 < p`, and either `0 ≤ q` or `c < 1`. -/
theorem memLp_radialCanonicalSol {c β p q : ℝ} (n : ℕ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hβ : 0 < β) (hp : 0 < p) (hqc : 0 ≤ q ∨ c < 1) :
    MemLp (radialCanonicalSol c β p q n) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_radialCanonicalSol n hc0 hc1 hβ hqc
  have hcont : ContinuousOn (radialCanonicalSol c β p q n) (Ioi (0 : ℝ)) := by
    intro r hr
    have hz0 : 0 < expCoord c β r := expCoord_pos hc0 β r
    have hz1 : expCoord c β r < 1 := expCoord_lt_one hc1 hβ hr
    exact ((differentiableAt_canonicalSol hz0 hz1).comp r
      (hasDerivAt_expCoord c β r).differentiableAt).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable (radialCanonicalSol c β p q n)
      (volume.restrict (Ioi (0 : ℝ))) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have hint_exp : IntegrableOn (fun r : ℝ ↦ M ^ 2 * Real.exp (-(2 * β * p) * r)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0).const_mul (M ^ 2)
  have hint_sq : Integrable (fun r ↦ ‖radialCanonicalSol c β p q n r‖ ^ 2)
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine hint_exp.mono' (hmeas.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hbr := hM r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    calc |radialCanonicalSol c β p q n r| ^ 2
        ≤ (M * Real.exp (-(β * p) * r)) ^ 2 := by
          gcongr
      _ = M ^ 2 * Real.exp (-(2 * β * p) * r) := by
          rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hint_sq

end ExponentialPullback

end NikiforovUvarov
