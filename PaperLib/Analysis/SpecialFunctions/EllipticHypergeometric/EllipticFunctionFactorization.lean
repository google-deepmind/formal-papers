module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import PaperLib.Geometry.EuclideanConeSurface.EllipticResidue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.Meromorphic.RCLike
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Contour.Cycle.Polygon
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Contour.Winding.Number.Segment.Bounds
import TauCeti.Analysis.Meromorphic.Basic
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Factorization of Elliptic Functions as Balanced Theta Products

This module establishes the theta-product characterization of elliptic (doubly periodic
meromorphic) functions on `ℂ`: every meromorphic function on `ℂ` with periods `σ⁻¹` and
`τ * σ⁻¹` (for `σ ≠ 0` and `0 < τ.im`), and in particular every meromorphic function with
multiplicative-coordinate periods `2 * π * I / Complex.log q` and
`Complex.log p / Complex.log q` (`0 < ‖p‖ < 1`, `q ≠ 0, 1`), is represented in meromorphic normal
form as a constant times a balanced ratio of Jacobi theta products `TauCeti.qTheta`. Conversely,
every balanced theta-product ratio (`∏ i, a i = ∏ i, b i` with `a i ≠ 0`, `b i ≠ 0`) is
meromorphic on `ℂ` and doubly periodic with the corresponding period lattice.

## Main declarations

* `PaperLib.EllipticHypergeometric.thetaRatioExp`,
  `PaperLib.EllipticHypergeometric.thetaRatioExp_def`,
  `PaperLib.EllipticHypergeometric.thetaRatioExp_zero`,
  `PaperLib.EllipticHypergeometric.thetaRatioExp_zero_coeff`,
  `PaperLib.EllipticHypergeometric.thetaRatioExp_fin_zero`: exponential-coordinate theta-product
  ratios.
* `PaperLib.EllipticHypergeometric.thetaRatio`, `PaperLib.EllipticHypergeometric.thetaRatio_def`,
  `PaperLib.EllipticHypergeometric.thetaRatio_zero`,
  `PaperLib.EllipticHypergeometric.thetaRatio_zero_coeff`,
  `PaperLib.EllipticHypergeometric.thetaRatio_fin_zero`,
  `PaperLib.EllipticHypergeometric.thetaRatioExp_eq_thetaRatio`: `q ^ x`-coordinate theta ratios.
* `PaperLib.EllipticHypergeometric.thetaRatioExp_periodic_inv`,
  `PaperLib.EllipticHypergeometric.thetaRatioExp_periodic_mul_inv`,
  `PaperLib.EllipticHypergeometric.meromorphicAt_thetaRatioExp`: double periodicity and meromorphy
  of balanced `thetaRatioExp`.
* `PaperLib.EllipticHypergeometric.thetaRatio_periodic_left`,
  `PaperLib.EllipticHypergeometric.thetaRatio_periodic_right`,
  `PaperLib.EllipticHypergeometric.meromorphicAt_thetaRatio`: double periodicity and meromorphy of
  `thetaRatio`.
* `PaperLib.EllipticHypergeometric.exists_thetaRatioExp_normalized`,
  `PaperLib.EllipticHypergeometric.exists_thetaRatioExp_of_doubly_periodic`,
  `PaperLib.EllipticHypergeometric.exists_thetaRatio_of_doubly_periodic`: theta-product
  factorization of arbitrary doubly periodic meromorphic functions on `ℂ`.

## References

* H. Rosengren, *Elliptic Hypergeometric Functions*, in *Lectures on Orthogonal Polynomials and
  Special Functions*, LMS Lecture Note Series 464, Cambridge University Press, 2020, pp. 213--279,
  DOI: 10.1017/9781108908993.005 (Theorem 1.3.3).
* Gaurav Bhatnagar, Archna Kumari, Michael J. Schlosser, *An esoteric identity with many
  parameters and other elliptic extensions of elementary identities*, arXiv:2310.20219 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Set Topology
open scoped Real UpperHalfPlane

namespace PaperLib.EllipticHypergeometric

section Defs

/-- Exponential-coordinate ratio of Jacobi theta products:
`c * (∏ i, TauCeti.qTheta p (a i * exp (2 * π * I * σ * x))) /`
`(∏ i, TauCeti.qTheta p (b i * exp (2 * π * I * σ * x)))`. -/
noncomputable def thetaRatioExp (p σ c : ℂ) {r : ℕ} (a b : Fin r → ℂ) (x : ℂ) : ℂ :=
  c * (∏ i, TauCeti.qTheta p (a i * Complex.exp (2 * Real.pi * Complex.I * σ * x))) /
    (∏ i, TauCeti.qTheta p (b i * Complex.exp (2 * Real.pi * Complex.I * σ * x)))

/-- Defining formula for `thetaRatioExp`. -/
theorem thetaRatioExp_def (p σ c : ℂ) {r : ℕ} (a b : Fin r → ℂ) (x : ℂ) :
    thetaRatioExp p σ c a b x =
      c * (∏ i, TauCeti.qTheta p (a i * Complex.exp (2 * Real.pi * Complex.I * σ * x))) /
        (∏ i, TauCeti.qTheta p (b i * Complex.exp (2 * Real.pi * Complex.I * σ * x))) := by
  rfl

/-- Evaluation of `thetaRatioExp` at `x = 0`. -/
@[simp, grind =]
theorem thetaRatioExp_zero (p σ c : ℂ) {r : ℕ} (a b : Fin r → ℂ) :
    thetaRatioExp p σ c a b 0 =
      c * (∏ i, TauCeti.qTheta p (a i)) / (∏ i, TauCeti.qTheta p (b i)) := by
  simp [thetaRatioExp_def]

/-- Vanishing of `thetaRatioExp` when the prefactor is zero. -/
@[simp, grind =] theorem thetaRatioExp_zero_coeff (p σ : ℂ) {r : ℕ} (a b : Fin r → ℂ) (x : ℂ) :
    thetaRatioExp p σ 0 a b x = 0 := by simp [thetaRatioExp_def]

/-- Evaluation of `thetaRatioExp` when `r = 0`. -/
@[simp, grind =] theorem thetaRatioExp_fin_zero (p σ c : ℂ) (a b : Fin 0 → ℂ) (x : ℂ) :
    thetaRatioExp p σ c a b x = c := by simp [thetaRatioExp_def]

/-- Multiplicative-coordinate (`q ^ x`) ratio of Jacobi theta products:
`c * (∏ i, TauCeti.qTheta p (a i * q ^ x)) / (∏ i, TauCeti.qTheta p (b i * q ^ x))`. -/
noncomputable def thetaRatio (p q c : ℂ) {r : ℕ} (a b : Fin r → ℂ) (x : ℂ) : ℂ :=
  c * (∏ i, TauCeti.qTheta p (a i * q ^ x)) / (∏ i, TauCeti.qTheta p (b i * q ^ x))

/-- Defining formula for `thetaRatio`. -/
theorem thetaRatio_def (p q c : ℂ) {r : ℕ} (a b : Fin r → ℂ) (x : ℂ) :
    thetaRatio p q c a b x =
      c * (∏ i, TauCeti.qTheta p (a i * q ^ x)) / (∏ i, TauCeti.qTheta p (b i * q ^ x)) := by
  rfl

/-- Evaluation of `thetaRatio` at `x = 0`. -/
@[simp, grind =] theorem thetaRatio_zero (p q c : ℂ) {r : ℕ} (a b : Fin r → ℂ) :
    thetaRatio p q c a b 0 =
      c * (∏ i, TauCeti.qTheta p (a i)) / (∏ i, TauCeti.qTheta p (b i)) := by simp [thetaRatio_def]

/-- Vanishing of `thetaRatio` when the prefactor is zero. -/
@[simp, grind =] theorem thetaRatio_zero_coeff (p q : ℂ) {r : ℕ} (a b : Fin r → ℂ) (x : ℂ) :
    thetaRatio p q 0 a b x = 0 := by simp [thetaRatio_def]

/-- Evaluation of `thetaRatio` when `r = 0`. -/
@[simp, grind =] theorem thetaRatio_fin_zero (p q c : ℂ) (a b : Fin 0 → ℂ) (x : ℂ) :
    thetaRatio p q c a b x = c := by simp [thetaRatio_def]

/-- Identification between `thetaRatioExp` and `thetaRatio` for `q ≠ 0` and
`σ = Complex.log q / (2 * π * I)`. -/
theorem thetaRatioExp_eq_thetaRatio {p q σ c : ℂ} (hq : q ≠ 0)
    (hσ : σ = Complex.log q / (2 * Real.pi * Complex.I)) {r : ℕ} (a b : Fin r → ℂ) (x : ℂ) :
    thetaRatioExp p σ c a b x = thetaRatio p q c a b x := by
  rw [thetaRatioExp_def, thetaRatio_def, show Complex.exp (2 * Real.pi * Complex.I * σ * x) =
    q ^ x by
    rw [hσ, Complex.cpow_def_of_ne_zero hq]; congr 1; field_simp [Complex.two_pi_I_ne_zero]]

end Defs

/-! ### Converse direction: double periodicity and meromorphy of balanced ratios -/

section Converse

/-- Periodicity of `thetaRatioExp p σ c a b` with period `σ⁻¹` whenever `σ ≠ 0`. -/
theorem thetaRatioExp_periodic_inv (p : ℂ) {σ : ℂ} (hσ : σ ≠ 0) (c : ℂ) {r : ℕ}
    (a b : Fin r → ℂ) : Function.Periodic (thetaRatioExp p σ c a b) σ⁻¹ := fun x ↦ by
  rw [thetaRatioExp_def, thetaRatioExp_def,
    show Complex.exp (2 * Real.pi * Complex.I * σ * (x + σ⁻¹)) =
      Complex.exp (2 * Real.pi * Complex.I * σ * x) by
    rw [show 2 * Real.pi * Complex.I * σ * (x + σ⁻¹) =
        2 * Real.pi * Complex.I * σ * x + 2 * Real.pi * Complex.I by field_simp [hσ],
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]]

private theorem norm_exp_two_pi_I_lt_one_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩

/-- Periodicity of `thetaRatioExp p σ c a b` with period `τ * σ⁻¹` under `0 < τ.im`,
`p = exp (2 * π * I * τ)`, nonzero parameters `a, b`, and the elliptic balancing condition
`∏ i, a i = ∏ i, b i`. -/
theorem thetaRatioExp_periodic_mul_inv {p σ τ : ℂ} (hσ : σ ≠ 0) (hτ : 0 < τ.im)
    (hp : p = Complex.exp (2 * Real.pi * Complex.I * τ)) (c : ℂ) {r : ℕ} {a b : Fin r → ℂ}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (hbal : ∏ i, a i = ∏ i, b i) :
    Function.Periodic (thetaRatioExp p σ c a b) (τ * σ⁻¹) := by
  intro x
  have hp_norm : ‖p‖ < 1 := hp ▸ norm_exp_two_pi_I_lt_one_of_im_pos hτ
  have hp_ne : p ≠ 0 := hp ▸ Complex.exp_ne_zero _
  set E : ℂ := Complex.exp (2 * Real.pi * Complex.I * σ * x)
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hE_shift : Complex.exp (2 * Real.pi * Complex.I * σ * (x + τ * σ⁻¹)) = p * E := by
    rw [hp, ← Complex.exp_add]; congr 1; field_simp [hσ]; ring
  have hprod_shift : ∀ d : Fin r → ℂ, (∀ i, d i ≠ 0) →
      (∏ i : Fin r, TauCeti.qTheta p (d i * (p * E))) =
        ((-1 : ℂ) ^ r * E⁻¹ ^ r * (∏ i : Fin r, d i)⁻¹) *
          ∏ i : Fin r, TauCeti.qTheta p (d i * E) := fun d hd ↦ by
    have hfac : ∀ i, TauCeti.qTheta p (d i * (p * E)) = -(d i * E)⁻¹ * TauCeti.qTheta p (d i * E) :=
      fun i ↦ by
        rw [show d i * (p * E) = p * (d i * E) by ring]
        exact TauCeti.qTheta_mul_left hp_norm hp_ne (mul_ne_zero (hd i) hE)
    rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_mul_distrib]; congr 1
    simp_rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, mul_inv,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib]; ring
  have hk_ne : (-1 : ℂ) ^ r * E⁻¹ ^ r * (∏ i : Fin r, b i)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (inv_ne_zero hE)))
      (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb i))
  rw [thetaRatioExp_def, thetaRatioExp_def, hE_shift, hprod_shift a ha, hprod_shift b hb, hbal,
    show c * (((-1 : ℂ) ^ r * E⁻¹ ^ r * (∏ i : Fin r, b i)⁻¹) *
      ∏ i : Fin r, TauCeti.qTheta p (a i * E)) =
      ((-1 : ℂ) ^ r * E⁻¹ ^ r * (∏ i : Fin r, b i)⁻¹) *
        (c * ∏ i : Fin r, TauCeti.qTheta p (a i * E)) by ring, mul_div_mul_left _ _ hk_ne]

private theorem differentiable_qTheta_const_mul_exp {p : ℂ} (hp : ‖p‖ < 1) (α σ : ℂ) :
    Differentiable ℂ fun x : ℂ ↦
      TauCeti.qTheta p (α * Complex.exp (2 * Real.pi * Complex.I * σ * x)) := by
  by_cases hα : α = 0
  · simp [hα]
  · exact fun x ↦ ((TauCeti.differentiableOn_qTheta hp).differentiableAt
      (isOpen_compl_singleton.mem_nhds (mul_ne_zero hα (Complex.exp_ne_zero _)))).comp x
      (by fun_prop)

/-- Meromorphy of `thetaRatioExp p σ c a b` everywhere on `ℂ` for `‖p‖ < 1`. -/
theorem meromorphicAt_thetaRatioExp {p : ℂ} (hp : ‖p‖ < 1) (σ c : ℂ) {r : ℕ}
    (a b : Fin r → ℂ) (x : ℂ) : MeromorphicAt (thetaRatioExp p σ c a b) x := by
  have hnum : Differentiable ℂ fun w : ℂ ↦
      c * ∏ i : Fin r, TauCeti.qTheta p (a i * Complex.exp (2 * Real.pi * Complex.I * σ * w)) :=
    (differentiable_const c).mul
      (Differentiable.fun_finsetProd fun i _ ↦ differentiable_qTheta_const_mul_exp hp (a i) σ)
  have hden : Differentiable ℂ fun w : ℂ ↦
      ∏ i : Fin r, TauCeti.qTheta p (b i * Complex.exp (2 * Real.pi * Complex.I * σ * w)) :=
    Differentiable.fun_finsetProd fun i _ ↦ differentiable_qTheta_const_mul_exp hp (b i) σ
  rw [show thetaRatioExp p σ c a b = fun w ↦
      (c * ∏ i : Fin r, TauCeti.qTheta p (a i * Complex.exp (2 * Real.pi * Complex.I * σ * w))) /
        (∏ i : Fin r, TauCeti.qTheta p (b i * Complex.exp (2 * Real.pi * Complex.I * σ * w))) from
    funext (thetaRatioExp_def p σ c a b)]
  exact (hnum.analyticAt x).meromorphicAt.div (hden.analyticAt x).meromorphicAt

private theorem log_ne_zero_of_ne_zero_of_ne_one {q : ℂ} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) :
    Complex.log q ≠ 0 := fun hlog ↦ hq₁ (by rw [← Complex.exp_log hq₀, hlog, Complex.exp_zero])

private theorem im_log_div_two_pi_I_pos {p : ℂ} (hp₀ : 0 < ‖p‖) (hp₁ : ‖p‖ < 1) :
    0 < (Complex.log p / (2 * Real.pi * Complex.I)).im := by
  have him : (Complex.log p / (2 * Real.pi * Complex.I)).im = -Real.log ‖p‖ / (2 * Real.pi) := by
    rw [Complex.div_im, show Complex.normSq (2 * (Real.pi : ℂ) * Complex.I) = (2 * Real.pi) ^ 2 by
      rw [Complex.normSq_apply]; simp; ring]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    simp [Complex.log_re]; field_simp [hpi]
  rw [him]; exact div_pos (neg_pos.mpr (Real.log_neg hp₀ hp₁)) (by positivity)

/-- Periodicity of `thetaRatio p q c a b` with period `2 * π * I / Complex.log q` for `q ≠ 0`. -/
theorem thetaRatio_periodic_left (p : ℂ) {q : ℂ} (hq : q ≠ 0) (c : ℂ) {r : ℕ}
    (a b : Fin r → ℂ) :
    Function.Periodic (thetaRatio p q c a b) (2 * Real.pi * Complex.I / Complex.log q) := by
  by_cases hq₁ : q = 1
  · subst hq₁; simp [Function.Periodic]
  · set σ := Complex.log q / (2 * Real.pi * Complex.I)
    have hσ : σ ≠ 0 :=
      div_ne_zero (log_ne_zero_of_ne_zero_of_ne_one hq hq₁) Complex.two_pi_I_ne_zero
    intro x
    rw [show 2 * Real.pi * Complex.I / Complex.log q = σ⁻¹ by simp [σ],
      ← thetaRatioExp_eq_thetaRatio hq rfl, ← thetaRatioExp_eq_thetaRatio hq rfl]
    exact thetaRatioExp_periodic_inv p hσ c a b x

/-- Periodicity of `thetaRatio p q c a b` with period `Complex.log p / Complex.log q` under
`0 < ‖p‖ < 1`, `q ≠ 0`, nonzero parameters `a, b`, and the balancing condition
`∏ i, a i = ∏ i, b i`. -/
theorem thetaRatio_periodic_right {p q : ℂ} (hp₀ : 0 < ‖p‖) (hp₁ : ‖p‖ < 1) (hq : q ≠ 0)
    (c : ℂ) {r : ℕ} {a b : Fin r → ℂ} (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hbal : ∏ i, a i = ∏ i, b i) :
    Function.Periodic (thetaRatio p q c a b) (Complex.log p / Complex.log q) := by
  by_cases hq₁ : q = 1
  · subst hq₁; simp [Function.Periodic]
  · have hlogq := log_ne_zero_of_ne_zero_of_ne_one hq hq₁
    set σ := Complex.log q / (2 * Real.pi * Complex.I)
    set τ := Complex.log p / (2 * Real.pi * Complex.I)
    have hp_exp : p = Complex.exp (2 * Real.pi * Complex.I * τ) := by
      rw [show 2 * Real.pi * Complex.I * τ = Complex.log p by
        dsimp only [τ]; field_simp [Complex.two_pi_I_ne_zero],
        Complex.exp_log (norm_pos_iff.mp hp₀)]
    intro x
    rw [show Complex.log p / Complex.log q = τ * σ⁻¹ by
        dsimp only [τ, σ]; field_simp [Complex.two_pi_I_ne_zero, hlogq],
      ← thetaRatioExp_eq_thetaRatio hq rfl, ← thetaRatioExp_eq_thetaRatio hq rfl]
    exact thetaRatioExp_periodic_mul_inv (div_ne_zero hlogq Complex.two_pi_I_ne_zero)
      (im_log_div_two_pi_I_pos hp₀ hp₁) hp_exp c ha hb hbal x

/-- Meromorphy of `thetaRatio p q c a b` everywhere on `ℂ` for `‖p‖ < 1` and `q ≠ 0`. -/
theorem meromorphicAt_thetaRatio {p q : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0) (c : ℂ) {r : ℕ}
    (a b : Fin r → ℂ) (x : ℂ) : MeromorphicAt (thetaRatio p q c a b) x := by
  rw [show thetaRatio p q c a b = thetaRatioExp p (Complex.log q / (2 * Real.pi * Complex.I)) c a b
    from funext fun w ↦ (thetaRatioExp_eq_thetaRatio hq rfl a b w).symm]
  exact meromorphicAt_thetaRatioExp hp _ c a b x

end Converse

/-! ### Private analytic and geometric infrastructure for Rosengren's factorization -/

section Helpers

private noncomputable def basicTheta (τ : ℍ) (z : ℂ) : ℂ :=
  TauCeti.qTheta (cexp (2 * π * I * (τ : ℂ))) (cexp (2 * π * I * z))

private theorem basicTheta_differentiable (τ : ℍ) : Differentiable ℂ (basicTheta τ) :=
  TauCeti.differentiable_qTheta_exp (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)

private theorem basicTheta_eq_zero_iff (τ : ℍ) (z : ℂ) :
    basicTheta τ z = 0 ↔ z ∈ periodLattice τ := by
  rw [basicTheta,
    TauCeti.qTheta_eq_zero_iff (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ) (exp_ne_zero _)]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hz ↦ ?_⟩
  · rw [← exp_intCast_mul, ← mul_assoc, mul_comm (k : ℂ), mul_assoc] at hk
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp hk
    rw [mem_periodLattice_iff]
    exact ⟨n, k, mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination -hn)⟩
  · obtain ⟨m, n, hmn⟩ := mem_periodLattice_iff.mp hz
    exact ⟨n, by
      rw [← exp_intCast_mul]
      exact exp_eq_exp_iff_exists_int.mpr ⟨m, by rw [← hmn]; ring⟩⟩

private theorem basicTheta_add_tau (τ : ℍ) (z : ℂ) :
    basicTheta τ (z + (τ : ℂ)) = -cexp (-2 * π * I * z) * basicTheta τ z := by
  have hq := TauCeti.qTheta_mul_left (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)
    (exp_ne_zero _) (exp_ne_zero (2 * π * I * z))
  rwa [← Complex.exp_add, show 2 * π * I * (τ : ℂ) + 2 * π * I * z = 2 * π * I * (z + (τ : ℂ)) by
    ring, ← Complex.exp_neg, show -(2 * π * I * z) = -2 * π * I * z by ring] at hq

private theorem basicTheta_sub_tau (τ : ℍ) (z : ℂ) :
    basicTheta τ (z - (τ : ℂ)) = -cexp (2 * π * I * (z - (τ : ℂ))) * basicTheta τ z := by
  have h := basicTheta_add_tau τ (z - (τ : ℂ)); rw [sub_add_cancel] at h
  have hmul : cexp (2 * π * I * (z - (τ : ℂ))) * cexp (-2 * π * I * (z - (τ : ℂ))) = 1 := by
    rw [← Complex.exp_add, show 2 * π * I * (z - (τ : ℂ)) + -2 * π * I * (z - (τ : ℂ)) = 0 by ring,
      Complex.exp_zero]
  calc basicTheta τ (z - (τ : ℂ))
      = (cexp (2 * π * I * (z - (τ : ℂ))) * cexp (-2 * π * I * (z - (τ : ℂ)))) *
          basicTheta τ (z - (τ : ℂ)) := by rw [hmul, one_mul]
    _ = -cexp (2 * π * I * (z - (τ : ℂ))) * basicTheta τ z := by rw [h]; ring

private theorem exists_analyticAt_basicTheta_add_lattice (τ : ℍ) {l : ℂ}
    (hl : l ∈ periodLattice τ) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 ≠ 0 ∧
      ∀ u : ℂ, basicTheta τ (u + l) = h u * basicTheta τ u := by
  obtain ⟨m, n, hmn⟩ := mem_periodLattice_iff.mp hl
  have hstep_m : ∀ (k : ℤ) (w : ℂ), basicTheta τ (w + (k : ℂ)) = basicTheta τ w := fun k w ↦ by
    rw [basicTheta, basicTheta, mul_add, Complex.exp_add, mul_comm (2 * π * I) k,
      exp_int_mul_two_pi_mul_I, mul_one]
  have hstep_n : ∀ k : ℤ, ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 ≠ 0 ∧
      ∀ u : ℂ, basicTheta τ (u + (k : ℂ) * (τ : ℂ)) = h u * basicTheta τ u := fun k ↦ by
    induction k using Int.induction_on with
    | zero => exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, fun u ↦ by simp⟩
    | succ k ih =>
      obtain ⟨h, ha, h0, heq⟩ := ih
      refine ⟨fun u ↦ -cexp (-2 * π * I * (u + ((k : ℤ) : ℂ) * (τ : ℂ))) * h u,
        (by fun_prop : Differentiable ℂ fun u : ℂ ↦
          -cexp (-2 * π * I * (u + ((k : ℤ) : ℂ) * (τ : ℂ)))).analyticAt 0 |>.mul ha,
        mul_ne_zero (neg_ne_zero.mpr (exp_ne_zero _)) h0, fun u ↦ ?_⟩
      have hu := heq u
      rw [show u + (((k : ℤ) + 1 : ℤ) : ℂ) * (τ : ℂ) =
          (u + ((k : ℤ) : ℂ) * (τ : ℂ)) + (τ : ℂ) by push_cast; ring,
        basicTheta_add_tau τ _, hu]; ring
    | pred k ih =>
      obtain ⟨h, ha, h0, heq⟩ := ih
      refine ⟨fun u ↦ -cexp (2 * π * I * (u + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ))) * h u,
        (by fun_prop : Differentiable ℂ fun u : ℂ ↦
          -cexp (2 * π * I * (u + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ)))).analyticAt 0 |>.mul ha,
        mul_ne_zero (neg_ne_zero.mpr (exp_ne_zero _)) h0, fun u ↦ ?_⟩
      have hu := heq u
      rw [show u + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ) =
          (u + ((-(k : ℤ) : ℤ) : ℂ) * (τ : ℂ)) - (τ : ℂ) by push_cast; ring,
        basicTheta_sub_tau τ _, hu, show u + ((-(k : ℤ) : ℤ) : ℂ) * (τ : ℂ) - (τ : ℂ) =
          u + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ) by push_cast; ring]; ring
  obtain ⟨h, ha, h0, heq⟩ := hstep_n n
  exact ⟨h, ha, h0, fun u ↦ by
    rw [← hmn, show u + ((m : ℂ) + (n : ℂ) * (τ : ℂ)) = (u + (n : ℂ) * (τ : ℂ)) + (m : ℂ) by ring,
      hstep_m m, heq u]⟩

private theorem meromorphicOrderAt_basicTheta_zero (τ : ℍ) :
    meromorphicOrderAt (basicTheta τ) 0 = 1 := by
  have hp := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hd0 : deriv (basicTheta τ) 0 ≠ 0 := by
    change deriv (fun z : ℂ ↦
      TauCeti.qTheta (cexp (2 * π * I * (τ : ℂ))) (cexp (2 * π * I * z))) 0 ≠ 0
    rw [(TauCeti.hasDerivAt_qTheta_exp_zero hp).deriv]
    exact mul_ne_zero (neg_ne_zero.mpr two_pi_I_ne_zero)
      (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hp))
  have hat := (basicTheta_differentiable τ).analyticAt 0
  rw [hat.meromorphicOrderAt_eq,
    hat.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [basicTheta]) hd0]; rfl

private theorem meromorphicOrderAt_qTheta_shift_of_mem (τ : ℍ) {α z : ℂ}
    (hz : z - α ∈ periodLattice τ) :
    meromorphicOrderAt (fun w : ℂ ↦ TauCeti.qTheta (cexp (2 * π * I * (τ : ℂ)))
      (cexp (-2 * π * I * α) * cexp (2 * π * I * w))) z = 1 := by
  rw [show (fun w : ℂ ↦ TauCeti.qTheta (cexp (2 * π * I * (τ : ℂ)))
      (cexp (-2 * π * I * α) * cexp (2 * π * I * w))) = fun w : ℂ ↦ basicTheta τ (w - α) from
    funext fun w ↦ by rw [basicTheta, ← Complex.exp_add]; congr 2; ring,
    meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt]
  obtain ⟨h, ha, h0, heq⟩ := exists_analyticAt_basicTheta_add_lattice τ hz
  have hshift : meromorphicOrderAt (basicTheta τ) (z - α) =
      meromorphicOrderAt (fun u : ℂ ↦ basicTheta τ (u + (z - α))) 0 := by
    rw [← zero_add (z - α), ← meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt
      (f := basicTheta τ) (c := z - α) (x := 0), zero_add]
  rw [hshift, show (fun u : ℂ ↦ basicTheta τ (u + (z - α))) = h * basicTheta τ from funext heq,
    meromorphicOrderAt_mul ha.meromorphicAt
      ((basicTheta_differentiable τ).analyticAt 0).meromorphicAt,
    ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr h0, ENat.map_zero,
    Nat.cast_zero, WithTop.coe_zero, zero_add, meromorphicOrderAt_basicTheta_zero τ]

private theorem meromorphicOrderAt_qTheta_shift_of_notMem (τ : ℍ) {α z : ℂ}
    (hz : z - α ∉ periodLattice τ) :
    meromorphicOrderAt (fun w : ℂ ↦ TauCeti.qTheta (cexp (2 * π * I * (τ : ℂ)))
      (cexp (-2 * π * I * α) * cexp (2 * π * I * w))) z = 0 := by
  have hfun : (fun w : ℂ ↦ TauCeti.qTheta (cexp (2 * π * I * (τ : ℂ)))
      (cexp (-2 * π * I * α) * cexp (2 * π * I * w))) = fun w : ℂ ↦ basicTheta τ (w - α) :=
    funext fun w ↦ by rw [basicTheta, ← Complex.exp_add]; congr 2; ring
  have ha : AnalyticAt ℂ (fun w ↦ basicTheta τ (w - α)) z :=
    ((basicTheta_differentiable τ).comp (differentiable_id.sub_const α)).analyticAt z
  rw [hfun, ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr
    fun h0 ↦ hz ((basicTheta_eq_zero_iff τ _).mp h0)]; rfl

private def closedParallelogram (τ : ℍ) (z₀ : ℂ) : Set ℂ :=
  {z : ℂ | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
    z = z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)}

private lemma exists_unique_periodCoords (τ : ℍ) (z₀ z : ℂ) :
    ∃ s t : ℝ, z = z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ) :=
  ⟨(z - z₀).re - ((z - z₀).im / τ.im) * τ.re, (z - z₀).im / τ.im,
    Complex.ext (by simp; ring) (by simp [div_mul_cancel₀ _ τ.im_pos.ne'])⟩

private lemma periodCoords_inj (τ : ℍ) (z₀ : ℂ) {s₁ t₁ s₂ t₂ : ℝ}
    (h : z₀ + (s₁ : ℂ) + (t₁ : ℂ) * (τ : ℂ) = z₀ + (s₂ : ℂ) + (t₂ : ℂ) * (τ : ℂ)) :
    s₁ = s₂ ∧ t₁ = t₂ := by
  have ht : t₁ = t₂ := mul_right_cancel₀ τ.im_pos.ne' (by
    have harg := congrArg Complex.im h
    simp only [add_im, ofReal_im, add_zero, mul_im, ofReal_re, zero_mul] at harg
    rw [UpperHalfPlane.im]; linarith)
  have hre := congrArg Complex.re h
  simp only [add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero, ht] at hre
  exact ⟨by linarith, ht⟩

private lemma mem_edgeSet_periodParallelogram {τ : ℍ} {z₀ z : ℂ} (i : Fin 4) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hz : z = AffineMap.lineMap (k := ℝ) (periodParallelogram τ z₀ i)
      (periodParallelogram τ z₀ (finRotate 4 i)) u) :
    z ∈ (periodParallelogram τ z₀).boundary ℝ :=
  Set.mem_iUnion.mpr ⟨i, by rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨u, hu, hz.symm⟩⟩

private lemma mem_boundary_periodParallelogram_iff (τ : ℍ) (z₀ z : ℂ) :
    z ∈ (periodParallelogram τ z₀).boundary ℝ ↔
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        (s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) ∧ z = z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ) := by
  refine ⟨fun hz ↦ ?_, fun ⟨s, hs, t, ht, hor, hEq⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz; rw [Polygon.edgeSet_eq_image_edgePath] at hi
    obtain ⟨u, hu, rfl⟩ := hi
    fin_cases i
    · exact ⟨u, hu, 0, ⟨le_rfl, zero_le_one⟩, Or.inr (Or.inr (Or.inl rfl)),
        by simp [Polygon.edgePath, AffineMap.lineMap_apply_module', real_smul]; ring⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, u, hu, Or.inr (Or.inl rfl),
        by simp [Polygon.edgePath, AffineMap.lineMap_apply_module', real_smul]; ring⟩
    · exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, 1, ⟨zero_le_one, le_rfl⟩,
        Or.inr (Or.inr (Or.inr rfl)),
        by simp [Polygon.edgePath, AffineMap.lineMap_apply_module', real_smul]; ring⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩,
        Or.inl rfl, by simp [Polygon.edgePath, AffineMap.lineMap_apply_module', real_smul]; ring⟩
  · rcases hor with rfl | rfl | rfl | rfl
    · exact mem_edgeSet_periodParallelogram 3 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        (by rw [hEq]; simp [AffineMap.lineMap_apply_module', real_smul]; ring)
    · exact mem_edgeSet_periodParallelogram 1 t ht
        (by rw [hEq]; simp [AffineMap.lineMap_apply_module', real_smul]; ring)
    · exact mem_edgeSet_periodParallelogram 0 s hs
        (by rw [hEq]; simp [AffineMap.lineMap_apply_module', real_smul]; ring)
    · exact mem_edgeSet_periodParallelogram 2 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        (by rw [hEq]; simp [AffineMap.lineMap_apply_module', real_smul]; ring)

private lemma open_subset_closedParallelogram (τ : ℍ) (z₀ : ℂ) :
    openPeriodParallelogram τ z₀ ⊆ closedParallelogram τ z₀ := by
  rintro _ ⟨s, hs, t, ht, rfl⟩
  exact ⟨s, Set.Ioo_subset_Icc_self hs, t, Set.Ioo_subset_Icc_self ht, rfl⟩

private lemma boundary_periodParallelogram_subset_closed (τ : ℍ) (z₀ : ℂ) :
    (periodParallelogram τ z₀).boundary ℝ ⊆ closedParallelogram τ z₀ := fun z hz ↦ by
  obtain ⟨s, hs, t, ht, -, rfl⟩ := (mem_boundary_periodParallelogram_iff τ z₀ z).mp hz
  exact ⟨s, hs, t, ht, rfl⟩

private lemma open_disjoint_boundary_periodParallelogram (τ : ℍ) (z₀ : ℂ) :
    Disjoint (openPeriodParallelogram τ z₀) ((periodParallelogram τ z₀).boundary ℝ) := by
  rw [Set.disjoint_left]; rintro z hz hbd
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_openPeriodParallelogram_iff.mp hz
  obtain ⟨s', -, t', -, hor, hEq⟩ := (mem_boundary_periodParallelogram_iff τ z₀ _).mp hbd
  obtain ⟨rfl, rfl⟩ := periodCoords_inj τ z₀ hEq
  rcases hor with rfl | rfl | rfl | rfl <;> linarith [hs.1, hs.2, ht.1, ht.2]

private lemma mem_boundary_of_closed_not_open (τ : ℍ) (z₀ : ℂ) {z : ℂ}
    (hcl : z ∈ closedParallelogram τ z₀) (hnop : z ∉ openPeriodParallelogram τ z₀) :
    z ∈ (periodParallelogram τ z₀).boundary ℝ := by
  obtain ⟨s, hs, t, ht, rfl⟩ := hcl
  refine (mem_boundary_periodParallelogram_iff τ z₀ _).mpr ⟨s, hs, t, ht, by_contra fun h ↦ ?_, rfl⟩
  push Not at h
  exact hnop (mem_openPeriodParallelogram_iff.mpr
    ⟨s, ⟨lt_of_le_of_ne hs.1 (Ne.symm h.1), lt_of_le_of_ne hs.2 h.2.1⟩,
      t, ⟨lt_of_le_of_ne ht.1 (Ne.symm h.2.2.1), lt_of_le_of_ne ht.2 h.2.2.2⟩, rfl⟩)

private lemma isCompact_closedParallelogram (τ : ℍ) (z₀ : ℂ) :
    IsCompact (closedParallelogram τ z₀) := by
  have heq : closedParallelogram τ z₀ =
      (fun p : ℝ × ℝ ↦ z₀ + (p.1 : ℂ) + (p.2 : ℂ) * (τ : ℂ)) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext z
    simp only [closedParallelogram, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨fun ⟨s, hs, t, ht, hz⟩ ↦ ⟨s, t, ⟨hs, ht⟩, hz.symm⟩,
      fun ⟨s, t, ⟨hs, ht⟩, hz⟩ ↦ ⟨s, hs, t, ht, hz.symm⟩⟩
  rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

private lemma windingNumber_periodParallelogram_of_mem_open (τ : ℍ) (z₀ : ℂ) {z : ℂ}
    (hz : z ∈ openPeriodParallelogram τ z₀) :
    TauCeti.Contour.Cycle.windingNumber z (periodParallelogram τ z₀).contourCycle = 1 := by
  have hnot_bd : z ∉ (periodParallelogram τ z₀).boundary ℝ :=
    Set.disjoint_left.mp (open_disjoint_boundary_periodParallelogram τ z₀) hz
  obtain ⟨n, hn⟩ := TauCeti.Contour.Cycle.exists_int_windingNumber_of_not_mem_trace
    (periodParallelogram τ z₀).contourCycle (by rw [Polygon.trace_contourCycle]; exact hnot_bd)
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_openPeriodParallelogram_iff.mp hz
  have hsum := congrArg Complex.re (Polygon.windingNumber_contourCycle
    (periodParallelogram τ z₀) hnot_bd)
  rw [hn, intCast_re, Fin.sum_univ_four, add_re, add_re, add_re] at hsum
  have hinv_im : ((τ : ℂ)⁻¹).im = -τ.im / normSq (τ : ℂ) := by rw [inv_im, UpperHalfPlane.im]
  have hedge_eq : ∀ i : Fin 4, (periodParallelogram τ z₀).edgePath ℝ i =
      fun u : ℝ ↦ periodParallelogram τ z₀ i +
        u • (periodParallelogram τ z₀ (finRotate 4 i) - periodParallelogram τ z₀ i) := fun i ↦ by
    ext u; simp [Polygon.edgePath, AffineMap.lineMap_apply_module', add_comm]
  have he0 := TauCeti.Contour.windingNumber_segment_re_mem_Ioo (p := z₀) (q := z₀ + 1)
    (z := z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) (by
      rw [show ((z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) - z₀) / ((z₀ + 1) - z₀) =
        (s : ℂ) + (t : ℂ) * (τ : ℂ) by ring]
      simpa [add_im, mul_im] using mul_pos ht.1 τ.im_pos)
  have he1 := TauCeti.Contour.windingNumber_segment_re_mem_Ioo (p := z₀ + 1)
    (q := z₀ + 1 + (τ : ℂ)) (z := z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) (by
      rw [show ((z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) - (z₀ + 1)) / ((z₀ + 1 + (τ : ℂ)) - (z₀ + 1)) =
          ((s - 1 : ℝ) : ℂ) * (τ : ℂ)⁻¹ + (t : ℂ) by field_simp [τ.ne_zero]; push_cast; ring,
        add_im, ofReal_im, add_zero, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, hinv_im,
        show (s - 1) * (-τ.im / normSq (τ : ℂ)) = (1 - s) * τ.im / normSq (τ : ℂ) by ring]
      exact div_pos (mul_pos (sub_pos.mpr hs.2) τ.im_pos) (normSq_pos.mpr τ.ne_zero))
  have he2 := TauCeti.Contour.windingNumber_segment_re_mem_Ioo (p := z₀ + 1 + (τ : ℂ))
    (q := z₀ + (τ : ℂ)) (z := z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) (by
      rw [show ((z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) - (z₀ + 1 + (τ : ℂ))) /
          ((z₀ + (τ : ℂ)) - (z₀ + 1 + (τ : ℂ))) =
          ((1 - s : ℝ) : ℂ) + ((1 - t : ℝ) : ℂ) * (τ : ℂ) by push_cast; ring]
      simpa [add_im, mul_im] using mul_pos (sub_pos.mpr ht.2) τ.im_pos)
  have he3 := TauCeti.Contour.windingNumber_segment_re_mem_Ioo (p := z₀ + (τ : ℂ)) (q := z₀)
    (z := z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) (by
      rw [show ((z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) - (z₀ + (τ : ℂ))) / (z₀ - (z₀ + (τ : ℂ))) =
          (-(s : ℂ)) * (τ : ℂ)⁻¹ + ((1 - t : ℝ) : ℂ) by field_simp [τ.ne_zero]; push_cast; ring,
        add_im, ofReal_im, add_zero, mul_im, neg_re, ofReal_re, neg_im, ofReal_im, neg_zero,
        zero_mul, add_zero, hinv_im,
        show -s * (-τ.im / normSq (τ : ℂ)) = s * τ.im / normSq (τ : ℂ) by ring]
      exact div_pos (mul_pos hs.1 τ.im_pos) (normSq_pos.mpr τ.ne_zero))
  rw [hedge_eq 0, hedge_eq 1, hedge_eq 2, hedge_eq 3] at hsum
  change (n : ℝ) =
    (TauCeti.Contour.windingNumber (fun u : ℝ ↦ z₀ + u • ((z₀ + 1) - z₀)) 0 1 _).re +
    (TauCeti.Contour.windingNumber
      (fun u : ℝ ↦ (z₀ + 1) + u • ((z₀ + 1 + (τ : ℂ)) - (z₀ + 1))) 0 1 _).re +
    (TauCeti.Contour.windingNumber
      (fun u : ℝ ↦ (z₀ + 1 + (τ : ℂ)) + u • ((z₀ + (τ : ℂ)) - (z₀ + 1 + (τ : ℂ)))) 0 1 _).re +
    (TauCeti.Contour.windingNumber
      (fun u : ℝ ↦ (z₀ + (τ : ℂ)) + u • (z₀ - (z₀ + (τ : ℂ)))) 0 1 _).re at hsum
  have hnp : (0 : ℤ) < n := by
    exact_mod_cast (by linarith [he0.1, he1.1, he2.1, he3.1] : (0 : ℝ) < n)
  have hnl : n < (2 : ℤ) := by
    exact_mod_cast (by linarith [he0.2, he1.2, he2.2, he3.2] : (n : ℝ) < 2)
  rw [hn, show n = 1 by omega, Int.cast_one]

private lemma windingNumber_periodParallelogram_of_not_mem_closed (τ : ℍ) (z₀ : ℂ) {z : ℂ}
    (hz : z ∉ closedParallelogram τ z₀) :
    TauCeti.Contour.Cycle.windingNumber z (periodParallelogram τ z₀).contourCycle = 0 := by
  obtain ⟨s, t, rfl⟩ := exists_unique_periodCoords τ z₀ z
  have hnot : ¬ (s ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ Set.Icc (0 : ℝ) 1) :=
    fun hst ↦ hz ⟨s, hst.1, t, hst.2, rfl⟩
  have hray : ∃ d : ℂ, d ≠ 0 ∧ ∀ r : ℝ, 0 ≤ r →
      z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ) + (r : ℂ) * d ∉ closedParallelogram τ z₀ := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with (hs | hs) | (ht | ht)
    · refine ⟨-1, by norm_num, fun r hr ⟨s', hs', t', _, hEq⟩ ↦ ?_⟩
      linarith [(periodCoords_inj τ z₀ (show z₀ + ((s - r : ℝ) : ℂ) + (t : ℂ) * (τ : ℂ) =
        z₀ + (s' : ℂ) + (t' : ℂ) * (τ : ℂ) by rw [← hEq]; push_cast; ring)).1, hs'.1]
    · refine ⟨1, one_ne_zero, fun r hr ⟨s', hs', t', _, hEq⟩ ↦ ?_⟩
      linarith [(periodCoords_inj τ z₀ (show z₀ + ((s + r : ℝ) : ℂ) + (t : ℂ) * (τ : ℂ) =
        z₀ + (s' : ℂ) + (t' : ℂ) * (τ : ℂ) by rw [← hEq]; push_cast; ring)).1, hs'.2]
    · refine ⟨-(τ : ℂ), neg_ne_zero.mpr τ.ne_zero, fun r hr ⟨s', _, t', ht', hEq⟩ ↦ ?_⟩
      linarith [(periodCoords_inj τ z₀ (show z₀ + (s : ℂ) + ((t - r : ℝ) : ℂ) * (τ : ℂ) =
        z₀ + (s' : ℂ) + (t' : ℂ) * (τ : ℂ) by rw [← hEq]; push_cast; ring)).2, ht'.1]
    · refine ⟨(τ : ℂ), τ.ne_zero, fun r hr ⟨s', _, t', ht', hEq⟩ ↦ ?_⟩
      linarith [(periodCoords_inj τ z₀ (show z₀ + (s : ℂ) + ((t + r : ℝ) : ℂ) * (τ : ℂ) =
        z₀ + (s' : ℂ) + (t' : ℂ) * (τ : ℂ) by rw [← hEq]; push_cast; ring)).2, ht'.2]
  obtain ⟨d, hd_ne, hd_out⟩ := hray
  apply TauCeti.Contour.Cycle.windingNumber_eq_zero_of_unbounded_component
  intro hbdd
  have hsub_comp : ((fun r : ℝ ↦ z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ) + (r : ℂ) * d) ''
      Set.Ici (0 : ℝ)) ⊆ connectedComponentIn
        (TauCeti.Contour.Cycle.trace (periodParallelogram τ z₀).contourCycle)ᶜ
        (z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) :=
    (isPreconnected_Ici.image _ (by fun_prop)).subset_connectedComponentIn ⟨0, le_rfl, by simp⟩
      (by rintro _ ⟨r, hr, rfl⟩ hmem
          have hbd : z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ) + (r : ℂ) * d ∈
              (periodParallelogram τ z₀).boundary ℝ := by rwa [Polygon.trace_contourCycle] at hmem
          exact hd_out r hr (boundary_periodParallelogram_subset_closed τ z₀ hbd))
  obtain ⟨R, hR⟩ := (hbdd.subset hsub_comp).subset_closedBall (z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ))
  let r := (max R 0 + 1) / ‖d‖; have hr : 0 ≤ r := by positivity
  have hmem := hR ⟨r, hr, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
    Real.norm_of_nonneg hr, div_mul_cancel₀ _ (norm_pos_iff.mpr hd_ne).ne'] at hmem
  linarith [le_max_left R 0]

private lemma toMeromorphicNFOn_periodic {f : ℂ → ℂ} (hf : ∀ z, MeromorphicAt f z)
    {c : ℂ} (hper : ∀ z, f (z + c) = f z) (z : ℂ) :
    toMeromorphicNFOn f Set.univ (z + c) = toMeromorphicNFOn f Set.univ z := by
  have hfOn : MeromorphicOn f Set.univ := fun w _ ↦ hf w
  have hshift : Tendsto (· + c) (𝓝[≠] z) (𝓝[≠] (z + c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_add_const c).tendsto z |>.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with w hw heq; exact hw (add_right_cancel heq))
  refine ((meromorphicNFAt_comp_add_const_iff_meromorphicNFAt.mpr
    (meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ (z + c)))
      |>.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ z))).mp ?_).eq_of_nhds
  filter_upwards [hshift.eventually (hfOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ _)),
    hfOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)] with w hw1 hw2
  simp only [Function.comp_apply] at hw1 ⊢; rw [hw1, hper w, ← hw2]

private lemma exists_base_boundary_order_eq_zero (τ : ℍ) {f : ℂ → ℂ}
    (hf : ∀ z, MeromorphicAt f z) (hfin : ∀ z, meromorphicOrderAt f z ≠ ⊤) :
    ∃ z₀ : ℂ, ∀ z ∈ (periodParallelogram τ z₀).boundary ℝ, meromorphicOrderAt f z = 0 := by
  have hfOn : MeromorphicOn f Set.univ := fun z _ ↦ hf z
  let Z : Set ℂ := {z : ℂ | meromorphicOrderAt f z ≠ 0}
  have hZ_count : Z.Countable := by
    rw [show Z = Function.support (MeromorphicOn.divisor f Set.univ) by
      ext z; simp only [Z, Set.mem_ofPred_eq, Function.mem_support,
        hfOn.divisor_apply (Set.mem_univ z), WithTop.untop₀_eq_zero, ne_eq, not_or]
      exact ⟨fun hne ↦ ⟨hne, hfin z⟩, fun h ↦ h.1⟩,
      show Function.support (MeromorphicOn.divisor f Set.univ) = ⋃ n : ℕ,
        Metric.closedBall (0 : ℂ) n ∩ Function.support (MeromorphicOn.divisor f Set.univ) by
      ext z; simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun hz ↦ ⟨⌈‖z‖⌉₊, Nat.le_ceil ‖z‖, hz⟩, fun ⟨_, _, hz⟩ ↦ hz⟩]
    exact Set.countable_iUnion fun n ↦
      (MeromorphicOn.divisor_finite_inter_support_of_isCompact
        (isCompact_closedBall 0 n) (Set.subset_univ _) Set.Subset.rfl).countable
  let c₁ : ℂ → ℝ := fun z ↦ z.re - (z.im / τ.im) * τ.re; let c₂ : ℂ → ℝ := fun z ↦ z.im / τ.im
  have exists_notMem_real : ∀ {S : Set ℝ}, S.Countable → ∃ r : ℝ, r ∉ S := fun {S} hS ↦
    (Set.ne_univ_iff_exists_notMem S).mp fun h ↦ Set.not_countable_univ (h ▸ hS)
  obtain ⟨x, hx⟩ :=
    exists_notMem_real ((hZ_count.image c₁).union ((hZ_count.image c₁).image (· - 1)))
  obtain ⟨y, hy⟩ :=
    exists_notMem_real ((hZ_count.image c₂).union ((hZ_count.image c₂).image (· - 1)))
  refine ⟨(x : ℂ) + (y : ℂ) * (τ : ℂ), fun z hz ↦ by_contra fun hz0 ↦ ?_⟩
  obtain ⟨s, -, t, -, hor, hEq⟩ := (mem_boundary_periodParallelogram_iff τ _ z).mp hz
  have hz_repr : z = (0 : ℂ) + ((x + s : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * (τ : ℂ) := by
    rw [hEq]; push_cast; ring
  have hz_coords : z = (0 : ℂ) + (c₁ z : ℂ) + (c₂ z : ℂ) * (τ : ℂ) :=
    Complex.ext (by simp [c₁, c₂]) (by simp [c₁, c₂, div_mul_cancel₀ _ τ.im_pos.ne'])
  have hcs := periodCoords_inj τ 0 (hz_repr.symm.trans hz_coords)
  rcases hor with rfl | rfl | rfl | rfl
  · exact hx (Or.inl ⟨z, hz0, by linarith [hcs.1]⟩)
  · exact hx (Or.inr ⟨c₁ z, ⟨z, hz0, rfl⟩, by linarith [hcs.1]⟩)
  · exact hy (Or.inl ⟨z, hz0, by linarith [hcs.2]⟩)
  · exact hy (Or.inr ⟨c₂ z, ⟨z, hz0, rfl⟩, by linarith [hcs.2]⟩)

private lemma logDeriv_periodic {g : ℂ → ℂ} {ω : ℂ} (hper : ∀ z, g (z + ω) = g z) (z : ℂ) :
    logDeriv g (z + ω) = logDeriv g z := by
  have hd : deriv g (z + ω) = deriv g z := by
    simpa [show (fun w : ℂ ↦ g (w + ω)) = g from funext hper] using
      (deriv_comp_add_const g ω z).symm
  rw [logDeriv_apply, logDeriv_apply, hd, hper z]

private lemma residue_id_mul_logDeriv {g : ℂ → ℂ} {s : ℂ} {n : ℤ}
    (hg : MeromorphicAt g s) (hn : meromorphicOrderAt g s = (n : WithTop ℤ)) :
    TauCeti.Contour.residue (fun z ↦ z * logDeriv g z) s = s * (n : ℂ) := by
  obtain ⟨h, hh_an, hh_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart hg hn
  have hsplit : (fun z ↦ z * logDeriv g z) =ᶠ[𝓝[≠] s]
      (fun z ↦ (s * (n : ℂ)) * (z - s)⁻¹) + (fun z ↦ (n : ℂ) + z * logDeriv h z) := by
    filter_upwards [hgerm, self_mem_nhdsWithin] with z hz (hzs : z ≠ s)
    rw [Pi.add_apply, hz]
    calc z * ((n : ℂ) * (z - s)⁻¹ + logDeriv h z)
        = (s * (n : ℂ)) * (z - s)⁻¹ + (n : ℂ) * ((z - s) * (z - s)⁻¹) + z * logDeriv h z := by ring
      _ = (s * (n : ℂ)) * (z - s)⁻¹ + ((n : ℂ) + z * logDeriv h z) := by
          rw [mul_inv_cancel₀ (sub_ne_zero.mpr hzs), mul_one]; ring
  have hB_an : AnalyticAt ℂ (fun z ↦ (n : ℂ) + z * logDeriv h z) s :=
    analyticAt_const.add (analyticAt_id.mul
      (AnalyticAt.logDeriv hh_an hh_ne))
  have hA_mero : MeromorphicAt (fun z ↦ (s * (n : ℂ)) * (z - s)⁻¹) s := by fun_prop
  rw [TauCeti.Contour.residue_congr_nhdsNE hsplit,
    TauCeti.Contour.residue_add hA_mero.eventually_differentiableAt
      hB_an.meromorphicAt.eventually_differentiableAt,
    TauCeti.Contour.residue_const_mul_sub_inv,
    TauCeti.Contour.residue_eq_zero_of_analyticAt hB_an, add_zero]

private lemma integral_periodParallelogram_mul_logDeriv (τ : ℍ) (z₀ : ℂ) {g : ℂ → ℂ}
    (hg_per1 : ∀ z, g (z + 1) = g z) (hg_perτ : ∀ z, g (z + (τ : ℂ)) = g z)
    (hg_an : ∀ z ∈ (periodParallelogram τ z₀).boundary ℝ, AnalyticAt ℂ g z)
    (hg_ne : ∀ z ∈ (periodParallelogram τ z₀).boundary ℝ, g z ≠ 0) :
    TauCeti.Contour.Cycle.integral (fun z ↦ z * logDeriv g z)
      (periodParallelogram τ z₀).contourCycle =
        (τ : ℂ) * (∫ u in (0 : ℝ)..1, logDeriv g (z₀ + (u : ℂ) * (τ : ℂ))) -
          (τ : ℂ) * (∫ u in (0 : ℝ)..1, logDeriv g (z₀ + (u : ℂ))) := by
  let P := periodParallelogram τ z₀; let L := logDeriv g
  have hu01 : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  have hL_cont : ContinuousOn L (P.boundary ℝ) := fun z hz ↦
    (AnalyticAt.logDeriv (hg_an z hz)
      (hg_ne z hz)).continuousAt.continuousWithinAt
  have hzL_cont : ContinuousOn (fun z ↦ z * L z) (P.boundary ℝ) := continuousOn_id.mul hL_cont
  have hInt_bd : ∀ (γ : ℝ → ℂ), Continuous γ →
      (∀ u ∈ Set.uIcc (0 : ℝ) 1, γ u ∈ P.boundary ℝ) →
      IntervalIntegrable (fun u ↦ L (γ u)) MeasureTheory.volume 0 1 ∧
        IntervalIntegrable (fun u ↦ γ u * L (γ u)) MeasureTheory.volume 0 1 := fun γ hγ hmem ↦
    ⟨(hL_cont.comp hγ.continuousOn hmem).intervalIntegrable,
      (hzL_cont.comp hγ.continuousOn hmem).intervalIntegrable⟩
  obtain ⟨hL0_int, hzL0_int⟩ := hInt_bd (fun u : ℝ ↦ z₀ + (u : ℂ)) (by fun_prop) fun u hu ↦
    (mem_boundary_periodParallelogram_iff τ z₀ _).mpr
      ⟨u, hu01 ▸ hu, 0, ⟨le_rfl, zero_le_one⟩, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
  obtain ⟨hL3_int, hzL3_int⟩ := hInt_bd (fun u : ℝ ↦ z₀ + (u : ℂ) * (τ : ℂ)) (by fun_prop)
    fun u hu ↦ (mem_boundary_periodParallelogram_iff τ z₀ _).mpr
      ⟨0, ⟨le_rfl, zero_le_one⟩, u, hu01 ▸ hu, Or.inl rfl, by simp⟩
  have hL_per1 : ∀ z, L (z + 1) = L z := logDeriv_periodic hg_per1
  have hL_perτ : ∀ z, L (z + (τ : ℂ)) = L z := logDeriv_periodic hg_perτ
  have hT0 : (∫ u in (0 : ℝ)..1, P.edgePath ℝ 0 u * L (P.edgePath ℝ 0 u)) =
      ∫ u in (0 : ℝ)..1, (z₀ + (u : ℂ)) * L (z₀ + (u : ℂ)) :=
    intervalIntegral.integral_congr fun u _ ↦ by
      simp [P, Polygon.edgePath, AffineMap.lineMap_apply_module', real_smul, add_comm]
  have hT1 : (∫ u in (0 : ℝ)..1, P.edgePath ℝ 1 u * L (P.edgePath ℝ 1 u)) =
      (∫ u in (0 : ℝ)..1, L (z₀ + (u : ℂ) * (τ : ℂ))) +
        ∫ u in (0 : ℝ)..1, (z₀ + (u : ℂ) * (τ : ℂ)) * L (z₀ + (u : ℂ) * (τ : ℂ)) := by
    rw [intervalIntegral.integral_congr fun u _ ↦ show P.edgePath ℝ 1 u * L (P.edgePath ℝ 1 u) =
        L (z₀ + (u : ℂ) * (τ : ℂ)) + (z₀ + (u : ℂ) * (τ : ℂ)) * L (z₀ + (u : ℂ) * (τ : ℂ)) by
      have hep : P.edgePath ℝ 1 u = (z₀ + (u : ℂ) * (τ : ℂ)) + 1 := by
        simp [P, Polygon.edgePath, AffineMap.lineMap_apply_module', real_smul]; ring
      rw [hep, hL_per1]; ring, intervalIntegral.integral_add hL3_int hzL3_int]
  have hT2 : (∫ u in (0 : ℝ)..1, P.edgePath ℝ 2 u * L (P.edgePath ℝ 2 u)) =
      (∫ u in (0 : ℝ)..1, (z₀ + (u : ℂ)) * L (z₀ + (u : ℂ))) +
        (τ : ℂ) * ∫ u in (0 : ℝ)..1, L (z₀ + (u : ℂ)) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦ (z₀ + (u : ℂ) + (τ : ℂ)) * L (z₀ + (u : ℂ))) (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_zero, sub_self] at hsub
    rw [intervalIntegral.integral_congr (fun u _ ↦ by
      have hep : P.edgePath ℝ 2 u = z₀ + ((1 - u : ℝ) : ℂ) + (τ : ℂ) := by
        simp [P, Polygon.edgePath, AffineMap.lineMap_apply_module', real_smul]; ring
      rw [hep, hL_perτ]), hsub, intervalIntegral.integral_congr (fun u _ ↦ by ring :
        EqOn (fun u : ℝ ↦ (z₀ + (u : ℂ) + (τ : ℂ)) * L (z₀ + (u : ℂ)))
          (fun u : ℝ ↦ (z₀ + (u : ℂ)) * L (z₀ + (u : ℂ)) + (τ : ℂ) * L (z₀ + (u : ℂ))) _),
      intervalIntegral.integral_add hzL0_int (hL0_int.const_mul _),
      intervalIntegral.integral_const_mul]
  have hT3 : (∫ u in (0 : ℝ)..1, P.edgePath ℝ 3 u * L (P.edgePath ℝ 3 u)) =
      ∫ u in (0 : ℝ)..1, (z₀ + (u : ℂ) * (τ : ℂ)) * L (z₀ + (u : ℂ) * (τ : ℂ)) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦ (z₀ + (u : ℂ) * (τ : ℂ)) * L (z₀ + (u : ℂ) * (τ : ℂ)))
      (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_zero, sub_self] at hsub
    exact (intervalIntegral.integral_congr fun u _ ↦ by
      rw [show P.edgePath ℝ 3 u = z₀ + ((1 - u : ℝ) : ℂ) * (τ : ℂ) by
        simp [P, Polygon.edgePath, AffineMap.lineMap_apply_module', real_smul]; ring]).trans hsub
  rw [Polygon.integral_contourCycle P hzL_cont, Fin.sum_univ_four,
    show P (finRotate 4 0) - P 0 = 1 by simp [P],
    show P (finRotate 4 1) - P 1 = (τ : ℂ) by simp [P],
    show P (finRotate 4 2) - P 2 = -1 by simp [P],
    show P (finRotate 4 3) - P 3 = -(τ : ℂ) by simp [P]]
  simp only [smul_eq_mul, L]; rw [hT0, hT1, hT2, hT3]; ring

private lemma sum_order_and_weighted_sum_mem_periodLattice (τ : ℍ) (z₀ : ℂ) {f : ℂ → ℂ}
    (hf : ∀ z, MeromorphicAt f z) (hfin : ∀ z, meromorphicOrderAt f z ≠ ⊤)
    (hper1 : ∀ z, f (z + 1) = f z) (hperτ : ∀ z, f (z + (τ : ℂ)) = f z)
    (hbd : ∀ z ∈ (periodParallelogram τ z₀).boundary ℝ, meromorphicOrderAt f z = 0) :
    ∃ S : Finset ℂ, (∀ s ∈ S, s ∈ openPeriodParallelogram τ z₀) ∧
      (∀ z ∈ openPeriodParallelogram τ z₀, meromorphicOrderAt f z ≠ 0 → z ∈ S) ∧
      (∑ s ∈ S, (meromorphicOrderAt f s).untop₀ = 0) ∧
      (∑ s ∈ S, s * ((meromorphicOrderAt f s).untop₀ : ℂ)) ∈ periodLattice τ := by
  classical
  let g := toMeromorphicNFOn f Set.univ
  have hfOn : MeromorphicOn f Set.univ := fun z _ ↦ hf z
  have hg_nf := meromorphicNFOn_toMeromorphicNFOn f Set.univ
  have hg_ord : ∀ z, meromorphicOrderAt g z = meromorphicOrderAt f z := fun z ↦
    meromorphicOrderAt_toMeromorphicNFOn hfOn (Set.mem_univ z)
  have hg_per1 := toMeromorphicNFOn_periodic hf hper1
  have hg_perτ := toMeromorphicNFOn_periodic hf hperτ
  have hg_an_ne : ∀ z, meromorphicOrderAt f z = 0 → AnalyticAt ℂ g z ∧ g z ≠ 0 := fun z hz ↦
    ⟨(hg_nf (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hg_ord z, hz]),
      (hg_nf (Set.mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp (by rw [hg_ord z, hz])⟩
  obtain ⟨R, hR⟩ := (isCompact_closedParallelogram τ z₀).isBounded.subset_ball (0 : ℂ)
  let U := Metric.ball (0 : ℂ) R
  let T : Finset ℂ := ((MeromorphicOn.divisor_finite_inter_support_of_isCompact (f := f)
    (isCompact_closedBall 0 R) (Set.subset_univ _) Set.Subset.rfl).subset
    (Set.inter_subset_inter_left _ Metric.ball_subset_closedBall)).toFinset
  have hT_mem : ∀ z, z ∈ T ↔ z ∈ U ∧ meromorphicOrderAt f z ≠ 0 := fun z ↦ by
    simp only [T, Set.Finite.mem_toFinset, Set.mem_inter_iff, Function.mem_support,
      hfOn.divisor_apply (Set.mem_univ z), WithTop.untop₀_eq_zero, ne_eq, not_or]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hfin z⟩⟩
  let S := T.filter (· ∈ openPeriodParallelogram τ z₀)
  have hS_sub : ∀ s ∈ S, s ∈ openPeriodParallelogram τ z₀ := fun s hs ↦ (Finset.mem_filter.mp hs).2
  have hS_supp : ∀ z ∈ openPeriodParallelogram τ z₀, meromorphicOrderAt f z ≠ 0 → z ∈ S :=
    fun z hz hne ↦ Finset.mem_filter.mpr
      ⟨(hT_mem z).mpr ⟨hR (open_subset_closedParallelogram τ z₀ hz), hne⟩, hz⟩
  have hsum_zero : ∑ s ∈ S, (meromorphicOrderAt f s).untop₀ = 0 := by
    have hres := sum_residue_eq_zero_of_periodic_periodLattice τ z₀
      (f := logDeriv g) (fun z ↦ (hg_nf (Set.mem_univ z)).meromorphicAt.logDeriv)
      (logDeriv_periodic hg_per1) (logDeriv_periodic hg_perτ)
      (fun z hz ↦ (AnalyticAt.logDeriv
        (hg_an_ne z (hbd z hz)).1 (hg_an_ne z (hbd z hz)).2).meromorphicOrderAt_nonneg)
      hS_sub (fun z hz hlt ↦ hS_supp z hz fun h0 ↦ not_lt.mpr
        (AnalyticAt.logDeriv
          (hg_an_ne z h0).1 (hg_an_ne z h0).2).meromorphicOrderAt_nonneg hlt)
    rw [Finset.sum_congr rfl fun s _ ↦ TauCeti.Contour.residue_logDeriv_eq_meromorphicOrderAt
      ((hg_nf (Set.mem_univ s)).meromorphicAt)
      (by rw [hg_ord s, WithTop.coe_untop₀_of_ne_top (hfin s)]), ← Int.cast_sum] at hres
    exact_mod_cast hres
  have hT_off : ∀ s ∈ T, s ∉ TauCeti.Contour.Cycle.trace (periodParallelogram τ z₀).contourCycle :=
    fun s hs htr ↦ ((hT_mem s).mp hs).2
      (hbd s (Polygon.trace_contourCycle (periodParallelogram τ z₀) ▸ htr))
  have hres_thm := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous
    (f := fun z ↦ z * logDeriv g z) (S := T) (U := U) Metric.isOpen_ball
    (fun z ⟨hzU, hzT⟩ ↦
      have hz0 : meromorphicOrderAt f z = 0 := by_contra fun hne ↦ hzT ((hT_mem z).mpr ⟨hzU, hne⟩)
      (analyticAt_id.mul (AnalyticAt.logDeriv
        (hg_an_ne z hz0).1 (hg_an_ne z hz0).2)).differentiableAt.differentiableWithinAt)
    (by rw [TauCeti.Contour.Cycle.isIn_iff, Polygon.trace_contourCycle]
        exact (boundary_periodParallelogram_subset_closed τ z₀).trans hR) hT_off
    (TauCeti.Contour.Cycle.isNullHomologous_iff.mpr fun z hzU ↦
      windingNumber_periodParallelogram_of_not_mem_closed τ z₀ fun hcl ↦ hzU (hR hcl))
  have hsum_res_eq : ∑ s ∈ T, TauCeti.Contour.Cycle.windingNumber s
      (periodParallelogram τ z₀).contourCycle *
      TauCeti.Contour.residue (fun z ↦ z * logDeriv g z) s =
      ∑ s ∈ S, s * ((meromorphicOrderAt f s).untop₀ : ℂ) := by
    rw [(Finset.sum_filter_of_ne fun s hs hne ↦ by_contra fun hnot_op ↦ hne <| by
      rw [windingNumber_periodParallelogram_of_not_mem_closed τ z₀ (fun hcl ↦ hT_off s hs
        ((Polygon.trace_contourCycle (periodParallelogram τ z₀)).symm ▸
          mem_boundary_of_closed_not_open τ z₀ hcl hnot_op)), zero_mul]).symm]
    exact Finset.sum_congr rfl fun s hs ↦ by
      rw [windingNumber_periodParallelogram_of_mem_open τ z₀ (hS_sub s hs), one_mul,
        residue_id_mul_logDeriv ((hg_nf (Set.mem_univ s)).meromorphicAt)
          (by rw [hg_ord s, WithTop.coe_untop₀_of_ne_top (hfin s)])]
  obtain ⟨k₁, hk₁⟩ := TauCeti.Contour.exists_int_mul_integral_logDeriv_segment (b := z₀) (ω := 1)
    (hg_per1 z₀)
    (fun u hu ↦ (hg_an_ne _ (hbd _ ((mem_boundary_periodParallelogram_iff τ z₀ _).mpr
      ⟨u, hu, 0, ⟨le_rfl, zero_le_one⟩, Or.inr (Or.inr (Or.inl rfl)), by simp⟩))).1)
    (fun u hu ↦ (hg_an_ne _ (hbd _ ((mem_boundary_periodParallelogram_iff τ z₀ _).mpr
      ⟨u, hu, 0, ⟨le_rfl, zero_le_one⟩, Or.inr (Or.inr (Or.inl rfl)), by simp⟩))).2)
  obtain ⟨k₂, hk₂⟩ := TauCeti.Contour.exists_int_mul_integral_logDeriv_segment (b := z₀)
    (ω := (τ : ℂ)) (hg_perτ z₀)
    (fun u hu ↦ (hg_an_ne _ (hbd _ ((mem_boundary_periodParallelogram_iff τ z₀ _).mpr
      ⟨0, ⟨le_rfl, zero_le_one⟩, u, hu, Or.inl rfl, by simp⟩))).1)
    (fun u hu ↦ (hg_an_ne _ (hbd _ ((mem_boundary_periodParallelogram_iff τ z₀ _).mpr
      ⟨0, ⟨le_rfl, zero_le_one⟩, u, hu, Or.inl rfl, by simp⟩))).2)
  simp only [mul_one, one_mul] at hk₁
  have hint_eq := integral_periodParallelogram_mul_logDeriv τ z₀ hg_per1 hg_perτ
    (fun z hz ↦ (hg_an_ne z (hbd z hz)).1) (fun z hz ↦ (hg_an_ne z (hbd z hz)).2)
  rw [hres_thm] at hint_eq
  simp only [smul_eq_mul] at hint_eq
  rw [hsum_res_eq, hk₁, hk₂] at hint_eq
  refine ⟨S, hS_sub, hS_supp, hsum_zero, ?_⟩
  rw [show ∑ s ∈ S, s * ((meromorphicOrderAt f s).untop₀ : ℂ) =
      (k₂ : ℂ) + ((-k₁ : ℤ) : ℂ) * (τ : ℂ) from
    mul_left_cancel₀ two_pi_I_ne_zero (by push_cast; linear_combination hint_eq),
    mem_periodLattice_iff]
  exact ⟨k₂, -k₁, rfl⟩

private lemma sum_map_replicate_finset {M : Type*} [AddCommMonoid M] (T : Finset ℂ) (φ : ℂ → M)
    (c : ℂ → ℕ) : ((∑ s ∈ T, Multiset.replicate (c s) s).map φ).sum = ∑ s ∈ T, c s • φ s := by
  classical
  induction T using Finset.induction_on with | empty => simp | insert a s ha ih => simp [ha, ih]

private lemma sum_list_get_cast {M : Type*} [AddCommMonoid M] {r : ℕ} (φ : ℂ → M) (L : List ℂ)
    (hlen : r = L.length) :
    (∑ i : Fin r, φ (L.get (Fin.cast hlen i))) = ((L : Multiset ℂ).map φ).sum := by
  subst hlen; have hcomp : (fun i : Fin L.length ↦ φ (L.get (Fin.cast rfl i))) = φ ∘ L.get := rfl
  rw [← List.sum_ofFn, hcomp, ← List.map_ofFn, List.ofFn_get, Multiset.map_coe, Multiset.sum_coe]

private lemma exists_balanced_tuples_of_sum_zero (τ : ℍ) (S : Finset ℂ) (m : ℂ → ℤ)
    [DecidablePred (· ∈ periodLattice τ)]
    (hsum_zero : ∑ s ∈ S, m s = 0) (hsum_lat : (∑ s ∈ S, s * (m s : ℂ)) ∈ periodLattice τ) :
    ∃ (r : ℕ) (α β β' : Fin r → ℂ),
      (∀ i, α i ∈ S) ∧ (∀ j, β j ∈ S) ∧ (∀ i j, α i ≠ β j) ∧
      (∀ j, β' j - β j ∈ periodLattice τ) ∧ (∑ i, α i = ∑ j, β' j) ∧
      (∀ z : ℂ,
        (∑ i : Fin r, (if z - α i ∈ periodLattice τ then (1 : ℤ) else 0)) -
          (∑ j : Fin r, (if z - β' j ∈ periodLattice τ then (1 : ℤ) else 0)) =
          ∑ s ∈ S, (if z - s ∈ periodLattice τ then m s else 0)) := by
  let M_pos := ∑ s ∈ S, Multiset.replicate (m s).toNat s
  let M_neg := ∑ s ∈ S, Multiset.replicate (-m s).toNat s
  have hcard_eq : M_pos.card = M_neg.card := by
    have hdiff : (M_pos.card : ℤ) - (M_neg.card : ℤ) = 0 := by
      simp only [M_pos, M_neg, Multiset.card_sum, Multiset.card_replicate, Nat.cast_sum]
      rw [← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun s _ ↦ (by omega : ((m s).toNat : ℤ) - ((-m s).toNat : ℤ) = m s),
        hsum_zero]
    omega
  let r := M_pos.card; let L_pos := M_pos.toList; let L_neg := M_neg.toList
  have hL_pos_len : r = L_pos.length := (Multiset.length_toList M_pos).symm
  have hL_neg_len : r = L_neg.length := hcard_eq.trans (Multiset.length_toList M_neg).symm
  let α : Fin r → ℂ := fun i ↦ L_pos.get (Fin.cast hL_pos_len i)
  let β : Fin r → ℂ := fun j ↦ L_neg.get (Fin.cast hL_neg_len j)
  have hα_mem : ∀ i, α i ∈ S ∧ 0 < m (α i) := fun i ↦ by
    have hmem : α i ∈ M_pos := Multiset.mem_toList.mp (List.get_mem _ _)
    obtain ⟨s, hs, hrep⟩ := Multiset.mem_sum.mp hmem
    obtain ⟨hne, hs_eq⟩ := Multiset.mem_replicate.mp hrep; rw [hs_eq]; exact ⟨hs, by omega⟩
  have hβ_mem : ∀ j, β j ∈ S ∧ m (β j) < 0 := fun j ↦ by
    have hmem : β j ∈ M_neg := Multiset.mem_toList.mp (List.get_mem _ _)
    obtain ⟨s, hs, hrep⟩ := Multiset.mem_sum.mp hmem
    obtain ⟨hne, hs_eq⟩ := Multiset.mem_replicate.mp hrep; rw [hs_eq]; exact ⟨hs, by omega⟩
  have hsum_α_fn : ∀ {M : Type} [AddCommMonoid M] (φ : ℂ → M),
      ∑ i : Fin r, φ (α i) = ∑ s ∈ S, (m s).toNat • φ s := fun φ ↦
    (sum_list_get_cast φ L_pos hL_pos_len).trans <| by
      rw [show (L_pos : Multiset ℂ) = M_pos from Multiset.coe_toList M_pos]
      exact sum_map_replicate_finset S φ (fun s ↦ (m s).toNat)
  have hsum_β_fn : ∀ {M : Type} [AddCommMonoid M] (φ : ℂ → M),
      ∑ j : Fin r, φ (β j) = ∑ s ∈ S, (-m s).toNat • φ s := fun φ ↦
    (sum_list_get_cast φ L_neg hL_neg_len).trans <| by
      rw [show (L_neg : Multiset ℂ) = M_neg from Multiset.coe_toList M_neg]
      exact sum_map_replicate_finset S φ (fun s ↦ (-m s).toNat)
  have hdiff_sum : ∑ i : Fin r, α i - ∑ j : Fin r, β j = ∑ s ∈ S, s * (m s : ℂ) := by
    rw [hsum_α_fn (fun w : ℂ ↦ w), hsum_β_fn (fun w : ℂ ↦ w), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; simp only [nsmul_eq_mul]
    rw [show (m s : ℂ) = ((m s).toNat : ℂ) - ((-m s).toNat : ℂ) by
      exact_mod_cast (by omega : m s = ((m s).toNat : ℤ) - ((-m s).toNat : ℤ))]; ring
  let Δ := ∑ i : Fin r, α i - ∑ j : Fin r, β j
  have hΔ_lat : Δ ∈ periodLattice τ := by
    change ∑ i : Fin r, α i - ∑ j : Fin r, β j ∈ periodLattice τ; rw [hdiff_sum]; exact hsum_lat
  let β' : Fin r → ℂ := fun j ↦ if j.val = 0 then β j + Δ else β j
  have hβ'_diff : ∀ j, β' j - β j ∈ periodLattice τ := fun j ↦ by
    dsimp only [β']; split_ifs <;> simp [hΔ_lat, (periodLattice τ).zero_mem]
  have hβ'_sum : ∑ i : Fin r, α i = ∑ j : Fin r, β' j := by
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · have hzero : ∀ _ : Fin r, False := fun i ↦ Nat.not_lt_zero i.val (hr0 ▸ i.isLt)
      rw [Finset.sum_eq_zero fun i _ ↦ (hzero i).elim,
        Finset.sum_eq_zero fun j _ ↦ (hzero j).elim]
    · let j₀ : Fin r := ⟨0, hrpos⟩
      rw [Finset.sum_congr rfl fun j _ ↦ show β' j = β j + if j = j₀ then Δ else 0 by
          by_cases hj : j = j₀
          · subst hj; simp [β', j₀]
          · have hv : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
            simp [β', hj, hv],
        Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, Δ]; ring
  refine ⟨r, α, β, β', fun i ↦ (hα_mem i).1, fun j ↦ (hβ_mem j).1,
    fun i j hEq ↦ by have h1 := (hα_mem i).2; have h2 := (hβ_mem j).2; rw [hEq] at h1; omega,
    hβ'_diff, hβ'_sum, fun z ↦ ?_⟩
  have hcong : ∀ j : Fin r, (z - β' j ∈ periodLattice τ) ↔ (z - β j ∈ periodLattice τ) := fun j ↦
    ⟨fun h ↦ (show (z - β' j) + (β' j - β j) = z - β j by ring) ▸
      (periodLattice τ).add_mem h (hβ'_diff j),
     fun h ↦ (show (z - β j) - (β' j - β j) = z - β' j by ring) ▸
      (periodLattice τ).sub_mem h (hβ'_diff j)⟩
  rw [Finset.sum_congr rfl fun j _ ↦ if_congr (hcong j) rfl rfl,
    hsum_α_fn (fun w ↦ if z - w ∈ periodLattice τ then (1 : ℤ) else 0),
    hsum_β_fn (fun w ↦ if z - w ∈ periodLattice τ then (1 : ℤ) else 0), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hzs : z - s ∈ periodLattice τ
  · simp only [hzs, ↓reduceIte, nsmul_eq_mul, mul_one]; omega
  · simp [hzs]

private lemma int_eq_zero_of_interval_sub {a b : ℝ} {m : ℤ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (h : a - b = m) : m = 0 := by
  have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
  have h2 : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
  omega

private lemma mem_periodLattice_sub_iff_of_openPeriodParallelogram (τ : ℍ) (z₀ : ℂ) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ openPeriodParallelogram τ z₀) (hw₂ : w₂ ∈ openPeriodParallelogram τ z₀) :
    w₁ - w₂ ∈ periodLattice τ ↔ w₁ = w₂ := by
  refine ⟨fun hsub ↦ ?_, fun hEq ↦ by simp [hEq, (periodLattice τ).zero_mem]⟩
  obtain ⟨s₁, hs₁, t₁, ht₁, rfl⟩ := mem_openPeriodParallelogram_iff.mp hw₁
  obtain ⟨s₂, hs₂, t₂, ht₂, rfl⟩ := mem_openPeriodParallelogram_iff.mp hw₂
  obtain ⟨m, n, hmn⟩ := mem_periodLattice_iff.mp hsub
  obtain ⟨hsm, htn⟩ := periodCoords_inj τ 0 (show (0 : ℂ) + ((s₁ - s₂ : ℝ) : ℂ) +
      ((t₁ - t₂ : ℝ) : ℂ) * (τ : ℂ) = (0 : ℂ) + ((m : ℝ) : ℂ) + ((n : ℝ) : ℂ) * (τ : ℂ) by
    push_cast; linear_combination -hmn)
  have hm0 := int_eq_zero_of_interval_sub hs₁.1.le hs₁.2 hs₂.1 hs₂.2 hsm
  have hn0 := int_eq_zero_of_interval_sub ht₁.1.le ht₁.2 ht₂.1 ht₂.2 htn
  rw [show s₁ = s₂ by linarith [show (m : ℝ) = 0 by exact_mod_cast hm0],
    show t₁ = t₂ by linarith [show (n : ℝ) = 0 by exact_mod_cast hn0]]

private lemma exists_shift_halfOpen_periodParallelogram (τ : ℍ) (z₀ z : ℂ) :
    ∃ z' : ℂ, z - z' ∈ periodLattice τ ∧
      (z' ∈ openPeriodParallelogram τ z₀ ∨ z' ∈ (periodParallelogram τ z₀).boundary ℝ) ∧
      ∀ w ∈ openPeriodParallelogram τ z₀, (z - w ∈ periodLattice τ ↔ z' = w) := by
  obtain ⟨s, t, hz_eq⟩ := exists_unique_periodCoords τ z₀ z
  let s' := Int.fract s; let t' := Int.fract t; let z' := z₀ + (s' : ℂ) + (t' : ℂ) * (τ : ℂ)
  have hsub_lat : z - z' ∈ periodLattice τ := by
    rw [mem_periodLattice_iff]; refine ⟨⌊s⌋, ⌊t⌋, ?_⟩
    rw [hz_eq, show (s : ℂ) = (⌊s⌋ : ℂ) + (s' : ℂ) from by
        exact_mod_cast (Int.floor_add_fract s).symm,
      show (t : ℂ) = (⌊t⌋ : ℂ) + (t' : ℂ) from by exact_mod_cast (Int.floor_add_fract t).symm]
    dsimp only [z']; ring
  have hcl : z' ∈ closedParallelogram τ z₀ :=
    ⟨s', ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      t', ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩
  refine ⟨z', hsub_lat, (em (z' ∈ openPeriodParallelogram τ z₀)).imp_right
      (mem_boundary_of_closed_not_open τ z₀ hcl),
    fun w hw ↦ ⟨fun hzw ↦ ?_, fun hEq ↦ hEq ▸ hsub_lat⟩⟩
  have hz'w : z' - w ∈ periodLattice τ := by
    rw [show z' - w = (z - w) - (z - z') by ring]; exact (periodLattice τ).sub_mem hzw hsub_lat
  obtain ⟨s₁, hs₁, t₁, ht₁, rfl⟩ := mem_openPeriodParallelogram_iff.mp hw
  obtain ⟨m, n, hmn⟩ := mem_periodLattice_iff.mp hz'w
  obtain ⟨hsm, htn⟩ := periodCoords_inj τ z₀ (show z₀ + (s' : ℂ) + (t' : ℂ) * (τ : ℂ) =
      z₀ + ((s₁ + m : ℝ) : ℂ) + ((t₁ + n : ℝ) : ℂ) * (τ : ℂ) by
    dsimp only [z'] at hmn ⊢; push_cast; linear_combination -hmn)
  have hm0 := int_eq_zero_of_interval_sub (m := m) (Int.fract_nonneg s) (Int.fract_lt_one s)
    hs₁.1 hs₁.2 (by linarith)
  have hn0 := int_eq_zero_of_interval_sub (m := n) (Int.fract_nonneg t) (Int.fract_lt_one t)
    ht₁.1 ht₁.2 (by linarith)
  dsimp only [z']
  rw [show s' = s₁ by linarith [show (m : ℝ) = 0 by exact_mod_cast hm0],
    show t' = t₁ by linarith [show (n : ℝ) = 0 by exact_mod_cast hn0]]

private lemma sum_ite_withTop_coe {r : ℕ} (P : Fin r → Prop) [DecidablePred P] :
    (∑ i : Fin r, (if P i then ((1 : ℤ) : WithTop ℤ) else 0)) =
      ((∑ i : Fin r, if P i then (1 : ℤ) else 0 : ℤ) : WithTop ℤ) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ih]
    by_cases h : P (Fin.last n) <;> simp only [h, ↓reduceIte, WithTop.coe_add, add_zero]

private lemma meromorphicOrderAt_periodic_lattice (τ : ℍ) {f : ℂ → ℂ}
    (hper1 : ∀ z, f (z + 1) = f z) (hperτ : ∀ z, f (z + (τ : ℂ)) = f z)
    {l : ℂ} (hl : l ∈ periodLattice τ) (z : ℂ) :
    meromorphicOrderAt f (z + l) = meromorphicOrderAt f z := by
  obtain ⟨m, n, rfl⟩ := mem_periodLattice_iff.mp hl
  have hper : Function.Periodic f ((m : ℂ) + (n : ℂ) * (τ : ℂ)) := by
    simpa [add_comm] using Function.Periodic.int_mul_add_int_mul hperτ hper1 n m
  simpa [show f ∘ (· + ((m : ℂ) + (n : ℂ) * (τ : ℂ))) = f from funext hper] using
    (meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := f)
      (c := (m : ℂ) + (n : ℂ) * (τ : ℂ)) (x := z)).symm

private lemma analyticAt_thetaRatioExp_unit {p : ℂ} (hp : ‖p‖ < 1) {r : ℕ} {a b : Fin r → ℂ}
    {z : ℂ} (hden : (∏ j : Fin r, TauCeti.qTheta p (b j * cexp (2 * π * I * z))) ≠ 0) :
    AnalyticAt ℂ (thetaRatioExp p 1 1 a b) z := by
  have hfac : ∀ d : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ TauCeti.qTheta p (d * cexp (2 * π * I * w))) z :=
    fun d ↦ by simpa only [mul_one] using (differentiable_qTheta_const_mul_exp hp d 1).analyticAt z
  exact (((analyticAt_const (v := (1 : ℂ))).mul
    (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hfac (a i))).div
    (Finset.analyticAt_fun_prod Finset.univ fun j _ ↦ hfac (b j)) hden).congr
    (Filter.Eventually.of_forall fun w ↦ by simp [thetaRatioExp_def])

end Helpers

/-! ### Main characterization theorems (Rosengren's theta-product factorization) -/

section MainCharacterization

/-- **Normalized theta-product characterization of elliptic functions**: every meromorphic function
`f : ℂ → ℂ` with periods `1` and `τ` (`τ : ℍ`, `p = exp (2 * π * I * τ)`) equals in normal form
`thetaRatioExp p 1 c a b` for some `r : ℕ`, `c : ℂ`, and nonzero parameters `a, b : Fin r → ℂ`
satisfying the elliptic balancing condition `∏ i, a i = ∏ i, b i` and disjoint divisor condition
`∀ i j k, a i ≠ p ^ k * b j`. At every point where `f` is analytic, `f` agrees directly with
`thetaRatioExp p 1 c a b` and the denominator theta product does not vanish. -/
theorem exists_thetaRatioExp_normalized (τ : UpperHalfPlane) {p : ℂ}
    (hp : p = Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)))
    {f : ℂ → ℂ} (hf : ∀ z, MeromorphicAt f z)
    (hper1 : ∀ z, f (z + 1) = f z) (hperτ : ∀ z, f (z + (τ : ℂ)) = f z) :
    ∃ (r : ℕ) (c : ℂ) (a b : Fin r → ℂ),
      (∀ i, a i ≠ 0) ∧ (∀ i, b i ≠ 0) ∧ (∏ i, a i = ∏ i, b i) ∧
      (∀ i j, ∀ k : ℤ, a i ≠ p ^ k * b j) ∧
      (∀ z, toMeromorphicNFOn f Set.univ z = thetaRatioExp p 1 c a b z) ∧
      (∀ z, AnalyticAt ℂ f z → f z = thetaRatioExp p 1 c a b z ∧
        ∏ i, TauCeti.qTheta p (b i * Complex.exp (2 * Real.pi * Complex.I * z)) ≠ 0) := by
  classical
  have hf_mero : Meromorphic f := hf; have hfOn : MeromorphicOn f Set.univ := fun z _ ↦ hf z
  by_cases htop : ∃ z : ℂ, meromorphicOrderAt f z = ⊤
  · have htop_all : ∀ z : ℂ, meromorphicOrderAt f z = ⊤ :=
      hf_mero.exists_meromorphicOrderAt_eq_top_iff_forall.mp htop
    have hnf0 : ∀ z, toMeromorphicNFOn f Set.univ z = 0 := fun z ↦ by
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hfOn (Set.mem_univ z),
        toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero (by rw [htop_all z]; simp)]
    refine ⟨0, 0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp,
      fun i ↦ Fin.elim0 i, fun z ↦ by rw [hnf0 z, thetaRatioExp_zero_coeff], fun z hzan ↦ ?_⟩
    have hfz_eq : f z = toMeromorphicNFOn f Set.univ z := by
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hfOn (Set.mem_univ z),
        toMeromorphicNFAt_eq_self.mpr hzan.meromorphicNFAt]
    exact ⟨by rw [hfz_eq, hnf0 z, thetaRatioExp_zero_coeff], by simp⟩
  · push Not at htop
    obtain ⟨z₀, hz₀_bd⟩ := exists_base_boundary_order_eq_zero τ hf htop
    obtain ⟨S, hS_sub, hS_supp, hsum_zero, hsum_lat⟩ :=
      sum_order_and_weighted_sum_mem_periodLattice τ z₀ hf htop hper1 hperτ hz₀_bd
    let m : ℂ → ℤ := fun s ↦ (meromorphicOrderAt f s).untop₀
    obtain ⟨r, α, β, β', hα_S, hβ_S, hαβ_ne, hβ'_diff, hbal_sum, hcount⟩ :=
      exists_balanced_tuples_of_sum_zero τ S m hsum_zero hsum_lat
    let a : Fin r → ℂ := fun i ↦ cexp (-2 * π * I * α i)
    let b : Fin r → ℂ := fun j ↦ cexp (-2 * π * I * β' j)
    have ha_ne : ∀ i, a i ≠ 0 := fun i ↦ exp_ne_zero _
    have hb_ne : ∀ j, b j ≠ 0 := fun j ↦ exp_ne_zero _
    have hbal : ∏ i, a i = ∏ j, b j := by
      simp only [a, b, ← Complex.exp_sum, ← Finset.mul_sum, hbal_sum]
    have hdisj_ab : ∀ i j, ∀ k : ℤ, a i ≠ p ^ k * b j := fun i j k hEq ↦ by
      rw [hp, ← exp_intCast_mul, ← Complex.exp_add] at hEq
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp hEq
      have hlat1 : β' j - α i ∈ periodLattice τ := by
        rw [mem_periodLattice_iff]
        exact ⟨n, k, mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination -hn)⟩
      exact hαβ_ne i j ((mem_periodLattice_sub_iff_of_openPeriodParallelogram τ z₀
        (hS_sub _ (hβ_S j)) (hS_sub _ (hα_S i))).mp <| by
          rw [show β j - α i = (β' j - α i) - (β' j - β j) by ring]
          exact (periodLattice τ).sub_mem hlat1 (hβ'_diff j)).symm
    let G := thetaRatioExp p 1 1 a b
    have hp_norm : ‖p‖ < 1 := hp ▸ UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
    have hG_mero : ∀ z, MeromorphicAt G z := meromorphicAt_thetaRatioExp hp_norm 1 1 a b
    have hG_per1 : ∀ z, G (z + 1) = G z := by
      simpa using thetaRatioExp_periodic_inv p one_ne_zero 1 a b
    have hG_perτ : ∀ z, G (z + (τ : ℂ)) = G z := by
      simpa using thetaRatioExp_periodic_mul_inv one_ne_zero τ.im_pos hp 1 ha_ne hb_ne hbal
    have hord_shift : ∀ w₀ z : ℂ, meromorphicOrderAt
        (fun w : ℂ ↦ TauCeti.qTheta p (cexp (-2 * π * I * w₀) * cexp (2 * π * I * w))) z =
        ((if z - w₀ ∈ periodLattice τ then (1 : ℤ) else 0) : WithTop ℤ) := fun w₀ z ↦ by
      rw [hp]; by_cases hz : z - w₀ ∈ periodLattice τ
      · rw [ite_eq_left hz]; exact meromorphicOrderAt_qTheta_shift_of_mem τ hz
      · rw [ite_eq_right hz]; exact meromorphicOrderAt_qTheta_shift_of_notMem τ hz
    have hmero_shift : ∀ d z : ℂ, MeromorphicAt
        (fun w : ℂ ↦ TauCeti.qTheta p (d * cexp (2 * π * I * w))) z := fun d z ↦ by
      simpa only [mul_one] using
        ((differentiable_qTheta_const_mul_exp hp_norm d 1).analyticAt z).meromorphicAt
    have hG_ord_formula : ∀ z : ℂ, meromorphicOrderAt G z =
        (((∑ i : Fin r, (if z - α i ∈ periodLattice τ then (1 : ℤ) else 0)) -
          (∑ j : Fin r, (if z - β' j ∈ periodLattice τ then (1 : ℤ) else 0)) : ℤ) :
            WithTop ℤ) := fun z ↦ by
      rw [show G = (fun w : ℂ ↦ ∏ i : Fin r, TauCeti.qTheta p (a i * cexp (2 * π * I * w))) /
          (fun w : ℂ ↦ ∏ j : Fin r, TauCeti.qTheta p (b j * cexp (2 * π * I * w))) from
        funext fun w ↦ by simp [G, thetaRatioExp_def],
        meromorphicOrderAt_div (MeromorphicAt.fun_prod fun i _ ↦ hmero_shift (a i) z)
        (MeromorphicAt.fun_prod fun j _ ↦ hmero_shift (b j) z),
        meromorphicOrderAt_fun_prod fun i _ ↦ hmero_shift (a i) z,
        meromorphicOrderAt_fun_prod fun j _ ↦ hmero_shift (b j) z,
        Finset.sum_congr rfl fun i _ ↦ hord_shift (α i) z,
        Finset.sum_congr rfl fun j _ ↦ hord_shift (β' j) z,
        sum_ite_withTop_coe, sum_ite_withTop_coe]
      rfl
    have hG_ord_eq : ∀ z : ℂ, meromorphicOrderAt G z = meromorphicOrderAt f z := fun z ↦ by
      rw [hG_ord_formula z, hcount z]
      obtain ⟨z', hzz', hz'_mem, hz'_iff⟩ := exists_shift_halfOpen_periodParallelogram τ z₀ z
      have hcongr : (∑ s ∈ S, (if z - s ∈ periodLattice τ then m s else 0)) =
          ∑ s ∈ S, (if z' = s then m s else 0) :=
        Finset.sum_congr rfl fun s hs ↦ if_congr (hz'_iff s (hS_sub s hs)) rfl rfl
      have hcollapse : (∑ s ∈ S, (if z' = s then m s else 0)) =
          (meromorphicOrderAt f z').untop₀ := by
        rw [Finset.sum_ite_eq]; split_ifs with hz'S
        · rfl
        · rcases hz'_mem with hz'_op | hz'_bd
          · by_contra hne; exact hz'S (hS_supp z' hz'_op fun h0 ↦ hne (by simp [h0]))
          · simp [hz₀_bd z' hz'_bd]
      rw [hcongr, hcollapse, WithTop.coe_untop₀_of_ne_top (htop z')]
      exact (meromorphicOrderAt_periodic_lattice τ hper1 hperτ hzz' z').symm.trans
        (by rw [show z' + (z - z') = z by ring])
    let H := toMeromorphicNFOn (fun z ↦ f z / G z) Set.univ
    have hq_mero : ∀ z, MeromorphicAt (fun w ↦ f w / G w) z := fun z ↦ (hf z).div (hG_mero z)
    have hq_on : MeromorphicOn (fun z ↦ f z / G z) Set.univ := fun z _ ↦ hq_mero z
    have hH_nf := meromorphicNFOn_toMeromorphicNFOn (fun z ↦ f z / G z) Set.univ
    have hH_ord : ∀ z : ℂ, meromorphicOrderAt H z = 0 := fun z ↦ by
      dsimp only [H]; rw [meromorphicOrderAt_toMeromorphicNFOn hq_on (Set.mem_univ z)]
      change meromorphicOrderAt (f / G) z = 0
      rw [meromorphicOrderAt_div (hf z) (hG_mero z), ← hG_ord_eq z]
      lift meromorphicOrderAt G z to ℤ using (by rw [hG_ord_eq z]; exact htop z) with k hk; simp
    have hH_diff : Differentiable ℂ H := fun z ↦
      ((hH_nf (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
        (by rw [hH_ord z])).differentiableAt
    have hH_per1 : ∀ z, H (z + 1) = H z :=
      toMeromorphicNFOn_periodic hq_mero fun z ↦ by rw [hper1, hG_per1]
    have hH_perτ : ∀ z, H (z + (τ : ℂ)) = H z :=
      toMeromorphicNFOn_periodic hq_mero fun z ↦ by rw [hperτ, hG_perτ]
    have hH_perL : ∀ z w, w ∈ periodLattice τ → H (z + w) = H z := fun z w hw ↦ by
      obtain ⟨m, n, rfl⟩ := mem_periodLattice_iff.mp hw
      have hper : Function.Periodic H ((m : ℂ) + (n : ℂ) * (τ : ℂ)) := by
        simpa [add_comm] using Function.Periodic.int_mul_add_int_mul hH_perτ hH_per1 n m
      exact hper z
    let c := H 0
    have hH_const : ∀ z : ℂ, H z = c := fun z ↦ hH_diff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic (periodLattice τ) H hH_diff.continuous
        hH_perL).isBounded z 0
    have hden_ne_of_ord_nonneg : ∀ z : ℂ, 0 ≤ meromorphicOrderAt f z →
        (∏ j : Fin r, TauCeti.qTheta p (b j * cexp (2 * π * I * z))) ≠ 0 := fun z hz_ord h0 ↦ by
      rw [Finset.prod_eq_zero_iff] at h0; obtain ⟨j₀, -, hj₀⟩ := h0
      rw [hp, show b j₀ * cexp (2 * π * I * z) = cexp (2 * π * I * (z - β' j₀)) by
        simp only [b, ← Complex.exp_add]; congr 1; ring] at hj₀
      have hj₀_lat : z - β' j₀ ∈ periodLattice τ := (basicTheta_eq_zero_iff τ _).mp hj₀
      have hdisj_i : ∀ i : Fin r, z - α i ∉ periodLattice τ := fun i hi ↦
        hαβ_ne i j₀ ((mem_periodLattice_sub_iff_of_openPeriodParallelogram τ z₀
          (hS_sub _ (hα_S i)) (hS_sub _ (hβ_S j₀))).mp <| by
            rw [show α i - β j₀ = (z - β' j₀) - (z - α i) + (β' j₀ - β j₀) by ring]
            exact (periodLattice τ).add_mem ((periodLattice τ).sub_mem hj₀_lat hi) (hβ'_diff j₀))
      have hsum_num : (∑ i : Fin r, if z - α i ∈ periodLattice τ then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hdisj_i i]
      have hsum_den_pos : 1 ≤ ∑ j : Fin r, if z - β' j ∈ periodLattice τ then (1 : ℤ) else 0 := by
        simpa [hj₀_lat] using Finset.single_le_sum (f := fun j : Fin r ↦
          if z - β' j ∈ periodLattice τ then (1 : ℤ) else 0)
          (fun j _ ↦ by split_ifs <;> decide) (Finset.mem_univ j₀)
      exact not_lt.mpr hz_ord (hG_ord_eq z ▸ by
        rw [hG_ord_formula z, hsum_num]; exact WithTop.coe_lt_zero.mpr (by omega))
    have hnf_eq : ∀ z : ℂ, toMeromorphicNFOn f Set.univ z = thetaRatioExp p 1 c a b z := fun z ↦ by
      rw [show thetaRatioExp p 1 c a b z = c * G z by simp [G, thetaRatioExp_def, mul_div_assoc]]
      by_cases hz_ord : meromorphicOrderAt f z = 0
      · have hG_an : AnalyticAt ℂ G z :=
          analyticAt_thetaRatioExp_unit hp_norm (hden_ne_of_ord_nonneg z hz_ord.symm.le)
        have hnf_an : AnalyticAt ℂ (toMeromorphicNFOn f Set.univ) z :=
          ((meromorphicNFOn_toMeromorphicNFOn f Set.univ)
            (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
            (by rw [meromorphicOrderAt_toMeromorphicNFOn hfOn (Set.mem_univ z), hz_ord])
        have hev : toMeromorphicNFOn f Set.univ =ᶠ[𝓝[≠] z] fun w ↦ c * G w := by
          filter_upwards [hfOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z),
            hq_on.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z),
            (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hG_mero z)).mp
              (hG_ord_eq z ▸ htop z)] with w hw_nf hw_H hw_G
          have hH_w : H w = f w / G w := hw_H
          rw [hH_const w] at hH_w; rw [hw_nf, hH_w, div_mul_cancel₀ _ hw_G]
        exact ((hnf_an.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
          (analyticAt_const.mul hG_an).continuousAt).mp hev).eq_of_nhds
      · rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hfOn (Set.mem_univ z),
          toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero hz_ord]
        have hG0 : G z = 0 := by
          rcases lt_or_gt_of_ne hz_ord with hz_lt | hz_gt
          · have hden0 : (∏ j : Fin r, TauCeti.qTheta p (b j * cexp (2 * π * I * z))) = 0 :=
              by_contra fun hden_ne ↦ not_lt.mpr (analyticAt_thetaRatioExp_unit hp_norm
                hden_ne (a := a)).meromorphicOrderAt_nonneg (hG_ord_eq z ▸ hz_lt)
            simp [G, thetaRatioExp_def, hden0]
          · have hG_an : AnalyticAt ℂ G z :=
              analyticAt_thetaRatioExp_unit hp_norm (hden_ne_of_ord_nonneg z hz_gt.le)
            exact apply_eq_zero_of_analyticOrderAt_ne_zero fun h0 ↦
              hz_ord (by rw [← hG_ord_eq z, hG_an.meromorphicOrderAt_eq, h0]; rfl)
        rw [hG0, mul_zero]
    refine ⟨r, c, a, b, ha_ne, hb_ne, hbal, hdisj_ab, hnf_eq, fun z hzan ↦ ?_⟩
    have hfz_eq : f z = toMeromorphicNFOn f Set.univ z := by
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hfOn (Set.mem_univ z),
        toMeromorphicNFAt_eq_self.mpr hzan.meromorphicNFAt]
    exact ⟨hfz_eq.trans (hnf_eq z), hden_ne_of_ord_nonneg z hzan.meromorphicOrderAt_nonneg⟩

private lemma toMeromorphicNFOn_comp_mul {f g : ℂ → ℂ} {σ : ℂ} (hσ : σ ≠ 0)
    (hg : ∀ x, MeromorphicAt g x) (hfg : ∀ x, g x = f (σ * x)) (x : ℂ) :
    toMeromorphicNFOn g Set.univ x = toMeromorphicNFOn f Set.univ (σ * x) := by
  have hf : ∀ z, MeromorphicAt f z := fun z ↦ by
    rw [show f = g ∘ fun w ↦ w * σ⁻¹ from funext fun w ↦ by
      rw [Function.comp_apply, hfg (w * σ⁻¹), mul_comm σ (w * σ⁻¹), mul_assoc,
        inv_mul_cancel₀ hσ, mul_one]]
    exact (hg (z * σ⁻¹)).comp_analyticAt (g := fun w : ℂ ↦ w * σ⁻¹)
      (analyticAt_id.fun_mul analyticAt_const)
  have hfOn : MeromorphicOn f Set.univ := fun z _ ↦ hf z
  have hgOn : MeromorphicOn g Set.univ := fun w _ ↦ hg w
  have hmul_deriv : deriv (fun w : ℂ ↦ σ * w) x ≠ 0 := by
    have hd : HasDerivAt (fun w : ℂ ↦ σ * w) σ x := by simpa using (hasDerivAt_id x).const_mul σ
    rwa [hd.deriv]
  have hord : meromorphicOrderAt g x = meromorphicOrderAt f (σ * x) := by
    rw [show g = f ∘ (fun w : ℂ ↦ σ * w) from funext hfg]
    exact meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop) hmul_deriv
  by_cases h0 : meromorphicOrderAt g x = 0
  · have hgan : AnalyticAt ℂ (toMeromorphicNFOn g Set.univ) x :=
      ((meromorphicNFOn_toMeromorphicNFOn g Set.univ)
        (Set.mem_univ x)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
        (by rw [meromorphicOrderAt_toMeromorphicNFOn hgOn (Set.mem_univ x), h0])
    have hfan : AnalyticAt ℂ (toMeromorphicNFOn f Set.univ) (σ * x) :=
      ((meromorphicNFOn_toMeromorphicNFOn f Set.univ)
        (Set.mem_univ (σ * x))).meromorphicOrderAt_nonneg_iff_analyticAt.mp
        (by rw [meromorphicOrderAt_toMeromorphicNFOn hfOn (Set.mem_univ (σ * x)), ← hord, h0])
    have htend : Tendsto (fun w : ℂ ↦ σ * w) (𝓝[≠] x) (𝓝[≠] (σ * x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const_mul σ).tendsto x |>.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with w hw heq; exact hw (mul_left_cancel₀ hσ heq))
    have hev : toMeromorphicNFOn g Set.univ =ᶠ[𝓝[≠] x]
        fun w ↦ toMeromorphicNFOn f Set.univ (σ * w) := by
      filter_upwards [hgOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ x),
        htend.eventually (hfOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ (σ * x)))]
        with w hw1 hw2; rw [hw1, hfg w, ← hw2]
    exact ((hgan.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hfan.comp (by fun_prop)).continuousAt).mp hev).eq_of_nhds
  · rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hgOn (Set.mem_univ x),
      toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero h0,
      toMeromorphicNFOn_eq_toMeromorphicNFAt hfOn (Set.mem_univ (σ * x)),
      toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero (hord ▸ h0)]

/-- **General additive-lattice theta-product characterization**: every meromorphic function
`g : ℂ → ℂ` with periods `σ⁻¹` and `τ * σ⁻¹` (`σ ≠ 0`, `0 < τ.im`, `p = exp (2 * π * I * τ)`)
equals in normal form `thetaRatioExp p σ c a b` for some `r : ℕ`, `c : ℂ`, and nonzero parameters
`a, b : Fin r → ℂ` satisfying `∏ i, a i = ∏ i, b i` and `∀ i j k, a i ≠ p ^ k * b j`. At every
analytic point of `g`, `g` equals `thetaRatioExp p σ c a b` and the denominator does not vanish. -/
theorem exists_thetaRatioExp_of_doubly_periodic {p σ τ : ℂ} (hσ : σ ≠ 0) (hτ : 0 < τ.im)
    (hp : p = Complex.exp (2 * Real.pi * Complex.I * τ)) {g : ℂ → ℂ} (hg : ∀ x, MeromorphicAt g x)
    (hper1 : ∀ x, g (x + σ⁻¹) = g x) (hperτ : ∀ x, g (x + τ * σ⁻¹) = g x) :
    ∃ (r : ℕ) (c : ℂ) (a b : Fin r → ℂ),
      (∀ i, a i ≠ 0) ∧ (∀ i, b i ≠ 0) ∧ (∏ i, a i = ∏ i, b i) ∧
      (∀ i j, ∀ k : ℤ, a i ≠ p ^ k * b j) ∧
      (∀ x, toMeromorphicNFOn g Set.univ x = thetaRatioExp p σ c a b x) ∧
      (∀ x, AnalyticAt ℂ g x → g x = thetaRatioExp p σ c a b x ∧
        ∏ i, TauCeti.qTheta p (b i * Complex.exp (2 * Real.pi * Complex.I * σ * x)) ≠ 0) := by
  let τ' : ℍ := ⟨τ, hτ⟩; let f : ℂ → ℂ := fun z ↦ g (z * σ⁻¹)
  have hf : ∀ z, MeromorphicAt f z := fun z ↦
    (hg (z * σ⁻¹)).comp_analyticAt (g := fun w : ℂ ↦ w * σ⁻¹)
      (analyticAt_id.fun_mul analyticAt_const)
  obtain ⟨r, c, a, b, ha, hb, hbal, hdisj, hnf, han⟩ := exists_thetaRatioExp_normalized τ' hp hf
    (fun z ↦ by dsimp only [f]; rw [add_mul, one_mul, hper1])
    (fun z ↦ by dsimp only [f, τ']; rw [add_mul, hperτ])
  have hfg : ∀ x, g x = f (σ * x) := fun x ↦ by
    dsimp only [f]; rw [mul_comm σ x, mul_assoc, mul_inv_cancel₀ hσ, mul_one]
  have htheta_scale : ∀ x : ℂ, thetaRatioExp p 1 c a b (σ * x) = thetaRatioExp p σ c a b x :=
    fun x ↦ by simp only [thetaRatioExp_def, mul_one, mul_assoc]
  refine ⟨r, c, a, b, ha, hb, hbal, hdisj, fun x ↦ ?_, fun x hxan ↦ ?_⟩
  · rw [toMeromorphicNFOn_comp_mul hσ hg hfg x, hnf (σ * x), htheta_scale x]
  · have hfan : AnalyticAt ℂ f (σ * x) := by
      have hsub : (σ * x) * σ⁻¹ = x := by rw [mul_comm σ x, mul_assoc, mul_inv_cancel₀ hσ, mul_one]
      exact AnalyticAt.comp (g := g) (f := fun w : ℂ ↦ w * σ⁻¹)
        (by rwa [hsub]) (analyticAt_id.fun_mul analyticAt_const)
    obtain ⟨hval, hden⟩ := han (σ * x) hfan
    exact ⟨by rw [hfg x, hval, htheta_scale x], by simpa [mul_assoc] using hden⟩

/-- **Rosengren's theta-product characterization of elliptic functions**: for `0 < ‖p‖ < 1` and
`q ≠ 0, 1`, every meromorphic function `g : ℂ → ℂ` with periods `2 * π * I / Complex.log q` and
`Complex.log p / Complex.log q` equals in normal form `thetaRatio p q c a b` for some `r : ℕ`,
`c : ℂ`, and nonzero parameters `a, b : Fin r → ℂ` satisfying the balancing condition
`∏ i, a i = ∏ i, b i` and disjoint divisor condition `∀ i j k, a i ≠ p ^ k * b j`. At every
analytic point of `g`, `g` equals `thetaRatio p q c a b` and the denominator theta product does not
vanish. -/
theorem exists_thetaRatio_of_doubly_periodic {p q : ℂ} (hp₀ : 0 < ‖p‖) (hp₁ : ‖p‖ < 1)
    (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) {g : ℂ → ℂ} (hg : ∀ x, MeromorphicAt g x)
    (hper1 : ∀ x, g (x + 2 * Real.pi * Complex.I / Complex.log q) = g x)
    (hper2 : ∀ x, g (x + Complex.log p / Complex.log q) = g x) :
    ∃ (r : ℕ) (c : ℂ) (a b : Fin r → ℂ),
      (∀ i, a i ≠ 0) ∧ (∀ i, b i ≠ 0) ∧ (∏ i, a i = ∏ i, b i) ∧
      (∀ i j, ∀ k : ℤ, a i ≠ p ^ k * b j) ∧
      (∀ x, toMeromorphicNFOn g Set.univ x = thetaRatio p q c a b x) ∧
      (∀ x, AnalyticAt ℂ g x →
        g x = thetaRatio p q c a b x ∧ ∏ i, TauCeti.qTheta p (b i * q ^ x) ≠ 0) := by
  have hlogq := log_ne_zero_of_ne_zero_of_ne_one hq₀ hq₁
  set σ := Complex.log q / (2 * Real.pi * Complex.I)
  set τ := Complex.log p / (2 * Real.pi * Complex.I)
  have hp_exp : p = Complex.exp (2 * Real.pi * Complex.I * τ) := by
    rw [show 2 * Real.pi * Complex.I * τ = Complex.log p by
      dsimp only [τ]; field_simp [Complex.two_pi_I_ne_zero], Complex.exp_log (norm_pos_iff.mp hp₀)]
  obtain ⟨r, c, a, b, ha, hb, hbal, hdisj, hnf, han⟩ :=
    exists_thetaRatioExp_of_doubly_periodic (div_ne_zero hlogq Complex.two_pi_I_ne_zero)
      (im_log_div_two_pi_I_pos hp₀ hp₁) hp_exp hg
      (by rwa [show σ⁻¹ = 2 * Real.pi * Complex.I / Complex.log q by simp [σ]])
      (by rwa [show τ * σ⁻¹ = Complex.log p / Complex.log q by
        dsimp only [τ, σ]; field_simp [Complex.two_pi_I_ne_zero, hlogq]])
  have hexp_eq : ∀ x : ℂ, Complex.exp (2 * Real.pi * Complex.I * σ * x) = q ^ x := fun x ↦ by
    rw [Complex.cpow_def_of_ne_zero hq₀]; congr 1; dsimp only [σ]
    field_simp [Complex.two_pi_I_ne_zero]
  refine ⟨r, c, a, b, ha, hb, hbal, hdisj, fun x ↦ ?_, fun x hxan ↦ ?_⟩
  · rw [hnf x, thetaRatioExp_eq_thetaRatio hq₀ rfl]
  · obtain ⟨hval, hden⟩ := han x hxan
    rw [thetaRatioExp_eq_thetaRatio hq₀ rfl] at hval; rw [hexp_eq x] at hden; exact ⟨hval, hden⟩

end MainCharacterization

/-! ### Concrete positive, negative, and joint-satisfiability witnesses -/

section Witnesses

private theorem qTheta_ne_zero_of_norm_one_pow_four_ne_one {p u : ℂ} (hp₀ : 0 < ‖p‖)
    (hp₁ : ‖p‖ < 1) (hu_norm : ‖u‖ = 1) (hu_pow : u ^ 4 ≠ 1) : TauCeti.qTheta p u ≠ 0 := by
  refine TauCeti.qTheta_ne_zero hp₁ fun k hk ↦ ?_
  by_cases hk0 : k = 0
  · subst hk0; rw [zpow_zero] at hk; exact hu_pow (by rw [hk, one_pow])
  · have hnorm_pk : ‖p ^ k‖ ≠ 1 := by
      rw [norm_zpow]
      rcases lt_or_gt_of_ne hk0 with hneg | hpos
      · rw [show k = -((-k).toNat : ℤ) by omega, zpow_neg, zpow_natCast]
        exact ne_of_gt (one_lt_inv₀ (pow_pos hp₀ _) |>.mpr (pow_lt_one₀ hp₀.le hp₁ (by omega)))
      · rw [show k = (k.toNat : ℤ) by omega, zpow_natCast]
        exact ne_of_lt (pow_lt_one₀ hp₀.le hp₁ (by omega))
    exact hnorm_pk (by rw [← hk, hu_norm])

private theorem qTheta_mul_eighth_ne_zero {p d : ℂ} (hp₀ : 0 < ‖p‖) (hp₁ : ‖p‖ < 1)
    (hd4 : d ^ 4 = 1) (hdnorm : ‖d‖ = 1) :
    TauCeti.qTheta p (d * cexp (2 * π * I * 1 * (1 / 8))) ≠ 0 := by
  let w := cexp (2 * π * I * 1 * (1 / 8))
  have hw_eq : w = cexp ((π / 4 : ℝ) * I) := by dsimp only [w]; congr 1; push_cast; ring
  have hw_norm : ‖w‖ = 1 := hw_eq ▸ norm_exp_ofReal_mul_I (π / 4)
  have hw_pow : w ^ 4 = -1 := by
    rw [hw_eq, ← exp_natCast_mul, show (4 : ℕ) * ((π / 4 : ℝ) * I) = π * I by push_cast; ring,
      exp_pi_mul_I]
  exact qTheta_ne_zero_of_norm_one_pow_four_ne_one hp₀ hp₁
    (by rw [norm_mul, hdnorm, hw_norm, mul_one]) (by rw [mul_pow, hd4, one_mul, hw_pow]; norm_num)

private theorem I_pow_four : Complex.I ^ 4 = 1 := by
  rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num

/-- Concrete positive witness: the balanced theta ratio with `τ = I`, `σ = 1`, `r = 2`,
`a = ![1, -1]`, `b = ![I, I]` is meromorphic on `ℂ`, doubly periodic with periods `1` and `I`,
and nonconstant (vanishing at `0` and nonzero at `1 / 8`). -/
private theorem balanced_thetaRatioExp_periodic_and_nonconstant :
    let p : ℂ := Complex.exp (2 * Real.pi * Complex.I * Complex.I)
    let a : Fin 2 → ℂ := ![1, -1]
    let b : Fin 2 → ℂ := ![Complex.I, Complex.I]
    let f : ℂ → ℂ := thetaRatioExp p 1 1 a b
    Function.Periodic f 1 ∧ Function.Periodic f Complex.I ∧
      (∀ x, MeromorphicAt f x) ∧ f 0 = 0 ∧ f (1 / 8) ≠ 0 := by
  let p := cexp (2 * π * I * I); let a : Fin 2 → ℂ := ![1, -1]; let b : Fin 2 → ℂ := ![I, I]
  let f := thetaRatioExp p 1 1 a b
  have hp₀ : 0 < ‖p‖ := norm_pos_iff.mpr (exp_ne_zero _)
  have hp₁ : ‖p‖ < 1 := norm_exp_two_pi_I_lt_one_of_im_pos (by simp)
  have ha : ∀ i, a i ≠ 0 := fun i ↦ by fin_cases i <;> simp [a]
  have hb : ∀ i, b i ≠ 0 := fun i ↦ by fin_cases i <;> simp [b, I_ne_zero]
  have hbal : ∏ i, a i = ∏ i, b i := by simp [a, b, Fin.prod_univ_two, I_mul_I]
  have hne : f (1 / 8) ≠ 0 := by
    rw [show f (1 / 8) = 1 * (∏ i, TauCeti.qTheta p (a i * cexp (2 * π * I * 1 * (1 / 8)))) /
        (∏ i, TauCeti.qTheta p (b i * cexp (2 * π * I * 1 * (1 / 8)))) from
      thetaRatioExp_def p 1 1 a b (1 / 8)]
    refine div_ne_zero (mul_ne_zero one_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    · fin_cases i
      · dsimp only [a]; exact qTheta_mul_eighth_ne_zero hp₀ hp₁ (by norm_num) (by norm_num)
      · dsimp only [a]; exact qTheta_mul_eighth_ne_zero hp₀ hp₁ (by norm_num) (by norm_num)
    · fin_cases i <;> · dsimp only [b]; exact qTheta_mul_eighth_ne_zero hp₀ hp₁ I_pow_four (by simp)
  exact ⟨by simpa using thetaRatioExp_periodic_inv p one_ne_zero 1 a b,
    by simpa using thetaRatioExp_periodic_mul_inv one_ne_zero (by simp) rfl 1 ha hb hbal,
    meromorphicAt_thetaRatioExp hp₁ 1 1 a b, by simp [Fin.prod_univ_two], hne⟩

-- Negative / sharpness witness: without the elliptic balancing condition `∏ i, a i = ∏ i, b i`,
-- `thetaRatioExp` fails `τ`-periodicity (`a = ![1]`, `b = ![I]`, `τ = I`, `σ = 1`).
example :
    let p : ℂ := Complex.exp (2 * Real.pi * Complex.I * Complex.I)
    let a : Fin 1 → ℂ := ![1]
    let b : Fin 1 → ℂ := ![Complex.I]
    ¬ Function.Periodic (thetaRatioExp p 1 1 a b) Complex.I := by
  intro p a b hper
  have hp₀ : 0 < ‖p‖ := norm_pos_iff.mpr (exp_ne_zero _)
  have hp₁ : ‖p‖ < 1 := norm_exp_two_pi_I_lt_one_of_im_pos (by simp)
  have hp_ne : p ≠ 0 := exp_ne_zero _
  let w := cexp (2 * π * I * 1 * (1 / 8)); have hw_ne : w ≠ 0 := exp_ne_zero _
  have hqw_ne : TauCeti.qTheta p w ≠ 0 := by
    simpa [w] using qTheta_mul_eighth_ne_zero hp₀ hp₁ (d := 1) (by norm_num) (by norm_num)
  have hqIw_ne : TauCeti.qTheta p (I * w) ≠ 0 :=
    qTheta_mul_eighth_ne_zero hp₀ hp₁ I_pow_four (by simp)
  have hval := hper (1 / 8)
  rw [thetaRatioExp_def, thetaRatioExp_def, show cexp (2 * π * I * 1 * (1 / 8 : ℂ)) = w from rfl,
    show cexp (2 * π * I * 1 * ((1 / 8 : ℂ) + I)) = p * w by
      rw [show 2 * π * I * 1 * ((1 / 8 : ℂ) + I) = 2 * π * I * I + 2 * π * I * 1 * (1 / 8) by ring,
        Complex.exp_add]] at hval
  simp only [a, b, Fin.prod_univ_one, Matrix.cons_val_zero, one_mul] at hval
  rw [TauCeti.qTheta_mul_left hp₁ hp_ne hw_ne, show I * (p * w) = p * (I * w) by ring,
    TauCeti.qTheta_mul_left hp₁ hp_ne (mul_ne_zero I_ne_zero hw_ne)] at hval
  have hfac : (-w⁻¹) / (-(I * w)⁻¹) = I := by rw [mul_inv, inv_I]; field_simp [hw_ne]; simp [I_sq]
  rw [show (-w⁻¹ * TauCeti.qTheta p w) / (-(I * w)⁻¹ * TauCeti.qTheta p (I * w)) =
      I * (TauCeti.qTheta p w / TauCeti.qTheta p (I * w)) by rw [← div_mul_div_comm, hfac]] at hval
  have hI1 : I = 1 := mul_right_cancel₀ (div_ne_zero hqw_ne hqIw_ne) (by simpa [one_mul] using hval)
  exact absurd (congrArg Complex.im hI1) (by simp)

-- Joint-satisfiability witness on `ℂ` for `exists_thetaRatio_of_doubly_periodic`: a concrete
-- nonconstant doubly periodic meromorphic function satisfying `0 < ‖p‖ < 1`, `q ≠ 0, 1`, and both
-- periodicity hypotheses.
example :
    let p : ℂ := (Real.exp (-2 * Real.pi) : ℂ)
    let q : ℂ := 2
    let a : Fin 2 → ℂ := ![1, -1]
    let b : Fin 2 → ℂ := ![Complex.I, Complex.I]
    let g : ℂ → ℂ := thetaRatio p q 1 a b
    0 < ‖p‖ ∧ ‖p‖ < 1 ∧ q ≠ 0 ∧ q ≠ 1 ∧ (∀ x, MeromorphicAt g x) ∧
      Function.Periodic g (2 * Real.pi * Complex.I / Complex.log q) ∧
      Function.Periodic g (Complex.log p / Complex.log q) ∧
      g 0 ≠ g ((1 / 8 : ℂ) * (2 * Real.pi * Complex.I / Complex.log q)) := by
  let p := (Real.exp (-2 * Real.pi) : ℂ); let q : ℂ := 2
  let a : Fin 2 → ℂ := ![1, -1]; let b : Fin 2 → ℂ := ![I, I]; let g := thetaRatio p q 1 a b
  have hp_eq : p = cexp (2 * π * I * I) := by
    dsimp only [p]; rw [ofReal_exp, show (2 * π * I * I : ℂ) = ((-2 * π : ℝ) : ℂ) by
      push_cast; linear_combination 2 * π * I_sq]
  have hp₀ : 0 < ‖p‖ := hp_eq ▸ norm_pos_iff.mpr (exp_ne_zero _)
  have hp₁ : ‖p‖ < 1 := hp_eq ▸ norm_exp_two_pi_I_lt_one_of_im_pos (by simp)
  have hq₀ : q ≠ 0 := by norm_num [q]
  have hq₁ : q ≠ 1 := by norm_num [q]
  have hbal : ∏ i, a i = ∏ i, b i := by simp [a, b, Fin.prod_univ_two, I_mul_I]
  have hlogq : Complex.log q ≠ 0 := log_ne_zero_of_ne_zero_of_ne_one hq₀ hq₁
  have hg_eq : ∀ x : ℂ, g ((2 * π * I / Complex.log q) * x) = thetaRatioExp p 1 1 a b x :=
    fun x ↦ by
      dsimp only [g]
      rw [← thetaRatioExp_eq_thetaRatio hq₀ rfl, thetaRatioExp_def, thetaRatioExp_def]
      simp_rw [show 2 * π * I * (Complex.log q / (2 * π * I)) * (2 * π * I / Complex.log q * x) =
        2 * π * I * 1 * x by field_simp [two_pi_I_ne_zero, hlogq]]
  obtain ⟨-, -, -, hf0, hf8⟩ := balanced_thetaRatioExp_periodic_and_nonconstant
  have h0 := hg_eq 0; rw [mul_zero] at h0
  have h8 := hg_eq (1 / 8); rw [mul_comm] at h8
  refine ⟨hp₀, hp₁, hq₀, hq₁, meromorphicAt_thetaRatio hp₁ hq₀ 1 a b,
    thetaRatio_periodic_left p hq₀ 1 a b,
    thetaRatio_periodic_right hp₀ hp₁ hq₀ 1 (fun i ↦ by fin_cases i <;> simp)
      (fun i ↦ by fin_cases i <;> simp [I_ne_zero]) hbal, ?_⟩
  change g 0 ≠ g ((1 / 8 : ℂ) * (2 * π * I / Complex.log q))
  rw [h0, h8, hp_eq, hf0]; exact hf8.symm

end Witnesses

end PaperLib.EllipticHypergeometric
