module

public import PaperLib.Analysis.OrthogonalPolynomials.Zernike.Orthogonality
public import PaperLib.Analysis.OrthogonalPolynomials.Zernike.Radial
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Complex Zernike Unit-Disk Basis and $L^2$ Completeness

This module defines the $L^2$-normalized complex Zernike basis functions $Z_n^m(z)$ on the closed
unit disk $\overline{\mathbb{D}} = \{z \in \mathbb{C} : |z| \le 1\}$, proves their global
$C^\infty$ smoothness, polar representation, symmetries, unit-disk $L^2$ orthonormality, and
completeness as a `HilbertBasis` of $L^2(\overline{\mathbb{D}}, \mathrm{d}A)$, factored onto the
canonical weighted-disk development in
`PaperLib.Analysis.OrthogonalPolynomials.Zernike.Orthogonality`:

1. **Admissible Zernike indices and globally smooth disk basis**: `Zernike.Admissible`,
   `Zernike.Index`, and `Zernike.basis` factored onto `Complex.orthonormalZernike 0`, satisfying
   $$Z_n^m(z) = \sqrt{\frac{n+1}{\pi}}\, P_n^{|m|}(|z|^2) \cdot
     \begin{cases} z^m, & m \ge 0, \\ \bar{z}^{|m|}, & m < 0, \end{cases}$$
   with global smoothness `Zernike.contDiff_basis`, polar identity `Zernike.basis_circleMap`,
   conjugation `Zernike.basis_conj`, parity `Zernike.basis_neg`, and rotation equivariance
   `Zernike.basis_rot`.
2. **Zernike moments**: `Zernike.moment` as the $L^2(\overline{\mathbb{D}})$ inner-product
   pairing $\int_{\overline{\mathbb{D}}} f(z)\,\overline{Z_n^m(z)}\,\mathrm{d}A(z)$, its polar
   decomposition `Zernike.moment_eq_circleMap`, rotation equivariance `Zernike.moment_rot`, and
   conjugate symmetry for real-valued functions `Zernike.moment_conj_of_realValued`.
3. **Unit-disk $L^2$ orthonormality**: `Zernike.integral_conj_basis_mul_basis` and
   `Zernike.integral_conj_basis_mul_basis_general` via
   `Complex.integral_orthonormalZernike_mul_conj`.
4. **Uniform polynomial density and $L^2$ Hilbert basis**: `Zernike.basisContinuousMap`,
   `Zernike.basisLp`, Stone–Weierstrass density
   `Zernike.topologicalClosure_span_basisContinuousMap_eq_top`, trivial orthogonal complement
   `Zernike.orthogonal_span_basisLp_eq_bot`, and `Zernike.hilbertBasis` via
   `Complex.zernikeHilbertBasis` with unconditional expansion `Zernike.hasSum_repr`.

## Main declarations

* `Zernike.Admissible`, `Zernike.admissible_def`, `Zernike.admissible_iff`,
  `Zernike.admissible_neg`, `Zernike.Index`.
* `Zernike.basis`, `Zernike.basis_def`, `Zernike.basis_apply`, `Zernike.basis_of_not_admissible`,
  `Zernike.contDiff_basis`, `Zernike.continuous_basis`, `Zernike.basis_circleMap`,
  `Zernike.basis_conj`, `Zernike.basis_neg`, `Zernike.basis_rot`.
* `Zernike.moment`, `Zernike.moment_def`, `Zernike.moment_eq_circleMap`, `Zernike.moment_rot`,
  `Zernike.moment_conj_of_realValued`.
* `Zernike.integral_conj_basis_mul_basis`, `Zernike.integral_conj_basis_mul_basis_general`.
* `Zernike.basisContinuousMap`, `Zernike.basisLp`, `Zernike.orthonormal_basisLp`,
  `Zernike.topologicalClosure_span_basisContinuousMap_eq_top`,
  `Zernike.orthogonal_span_basisLp_eq_bot`, `Zernike.hilbertBasis`, `Zernike.coe_hilbertBasis`,
  `Zernike.hasSum_repr`, `Zernike.inner_basisLp_eq_moment`.
* `Zernike.basis_zero_zero`, `Zernike.normSq_basis_zero_zero_integral_eq_one`,
  `Zernike.basis_one_zero_eq_zero`.

## References

* Patrice Koehl, Stephan Tillmann, *An Edge-Based Formulation for the Exact Computation of
  High-Order Zernike Moments of 2D Shapes and Images*, arXiv:2607.11158 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace Zernike

/-! ### Section 1: Valid Indices and Smooth Complex Zernike Basis -/

/-- Admissibility condition for Zernike indices `(n, m) : ℕ × ℤ`: $|m| \le n$ and $n - |m|$ is
even. -/
@[expose] def Admissible (n : ℕ) (m : ℤ) : Prop :=
  Complex.zernikeValidIndex n m

/-- Unapplied definitional expansion of `Zernike.Admissible`. -/
theorem admissible_def :
    Admissible = fun (n : ℕ) (m : ℤ) ↦ m.natAbs ≤ n ∧ Even (n - m.natAbs) := by
  funext n m
  exact propext (and_congr_right fun _ ↦ Nat.even_iff.symm)

/-- Characterization of `Zernike.Admissible n m`. -/
@[simp, grind =]
theorem admissible_iff (n : ℕ) (m : ℤ) :
    Admissible n m ↔ m.natAbs ≤ n ∧ Even (n - m.natAbs) := by
  rw [admissible_def]

/-- Negating the azimuthal index preserves `Zernike.Admissible`. -/
@[grind =]
theorem admissible_neg (n : ℕ) (m : ℤ) : Admissible n (-m) ↔ Admissible n m := by
  simp

/-- Decidability of `Zernike.Admissible n m`. -/
instance instDecidableAdmissible (n : ℕ) (m : ℤ) : Decidable (Admissible n m) :=
  decidable_of_iff (m.natAbs ≤ n ∧ Even (n - m.natAbs)) (admissible_iff n m).symm

/-- The subtype of valid Zernike index pairs `(n, m) : ℕ × ℤ`. -/
abbrev Index : Type :=
  { p : ℕ × ℤ // Admissible p.1 p.2 }

/-- The $L^2$-normalized complex Zernike disk basis function $Z_n^m(z)$ on $\mathbb{C}$,
factored onto `Complex.orthonormalZernike 0`. -/
@[expose] def basis (n : ℕ) (m : ℤ) (z : ℂ) : ℂ :=
  if h : Admissible n m then
    Complex.orthonormalZernike 0 (Complex.zernikeValidIndexEquiv ⟨n, m, h⟩) z
  else 0

private lemma basis_of_admissible {n : ℕ} {m : ℤ} (h : Admissible n m) (z : ℂ) :
    basis n m z =
      Complex.orthonormalZernike 0 (Complex.zernikeValidIndexEquiv ⟨n, m, h⟩) z := by
  dsimp [basis]
  split_ifs
  rfl

private lemma eval_radialSqPart_eq_jacobiPoly {n : ℕ} {m : ℤ}
    (hm : m.natAbs ≤ n) (he : Even (n - m.natAbs)) {x : ℝ} (hx : 0 ≤ x) :
    (radialSqPart ℝ n m).eval x =
      (-1 : ℝ) ^ ((n - m.natAbs) / 2) *
        (Polynomial.jacobiPoly ℝ (m.natAbs : ℝ) 0 ((n - m.natAbs) / 2)).eval (1 - 2 * x) := by
  have heqOn : Set.EqOn
      (fun t : ℝ ↦ (radialSqPart ℝ n m).eval t)
      (fun t : ℝ ↦ (-1 : ℝ) ^ ((n - m.natAbs) / 2) *
        (Polynomial.jacobiPoly ℝ (m.natAbs : ℝ) 0 ((n - m.natAbs) / 2)).eval (1 - 2 * t))
      (Set.Ioi (0 : ℝ)) := by
    intro t ht
    set r : ℝ := Real.sqrt t
    have hr_pos : 0 < r := Real.sqrt_pos.mpr ht
    have hr_sq : r ^ 2 = t := Real.sq_sqrt ht.le
    have h1 : (radialPoly ℝ n m).eval r =
        r ^ m.natAbs * (radialSqPart ℝ n m).eval (r ^ 2) := by
      rw [radialPoly_eq_X_pow_mul_sqPart ℝ n m, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
    have h2 : (radialPoly ℝ n m).eval r =
        (-1 : ℝ) ^ ((n - m.natAbs) / 2) * r ^ m.natAbs *
          (Polynomial.jacobiPoly ℝ (m.natAbs : ℝ) 0 ((n - m.natAbs) / 2)).eval
            (1 - 2 * r ^ 2) := by
      rw [radialPoly_eq_jacobiPoly ℝ hm he, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_pow, Polynomial.eval_X]
    have hpow_ne : r ^ m.natAbs ≠ 0 := pow_ne_zero _ hr_pos.ne'
    have heq := h1.symm.trans h2
    rw [hr_sq] at heq
    exact mul_left_cancel₀ hpow_ne (heq.trans (by ring))
  have hc1 : Continuous (fun t : ℝ ↦ (radialSqPart ℝ n m).eval t) := Polynomial.continuous _
  have hc2 : Continuous (fun t : ℝ ↦ (-1 : ℝ) ^ ((n - m.natAbs) / 2) *
      (Polynomial.jacobiPoly ℝ (m.natAbs : ℝ) 0 ((n - m.natAbs) / 2)).eval (1 - 2 * t)) :=
    continuous_const.mul ((Polynomial.continuous _).comp (by fun_prop))
  have hcl := heqOn.closure hc1 hc2
  rw [closure_Ioi] at hcl
  exact hcl hx

/-- Unapplied definitional expansion of `Zernike.basis`. -/
theorem basis_def (n : ℕ) (m : ℤ) :
    basis n m = fun z : ℂ ↦
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) *
          (radialSqPart ℝ n m).eval (Complex.normSq z) : ℝ) : ℂ) *
        (if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs) := by
  ext z
  by_cases h : Admissible n m
  · have h' := (admissible_iff n m).mp h
    rw [basis_of_admissible h z]
    set p := (Complex.zernikeValidIndexEquiv ⟨n, m, h⟩).1
    set q := (Complex.zernikeValidIndexEquiv ⟨n, m, h⟩).2
    have hsq := eval_radialSqPart_eq_jacobiPoly h'.1 h'.2 (Complex.normSq_nonneg z)
    rw [Complex.normSq_eq_norm_sq] at hsq ⊢
    by_cases hm : 0 ≤ m
    · have hpq : p ≤ q := by dsimp [p, q, Complex.zernikeValidIndexEquiv]; simp [hm]; omega
      have hp_eq : p = (n - m.natAbs) / 2 := by
        dsimp [p, Complex.zernikeValidIndexEquiv]; simp [hm]
      have hqp_eq : q - p = m.natAbs := by
        dsimp [p, q, Complex.zernikeValidIndexEquiv]; simp [hm]; omega
      have hadd_eq : (p : ℝ) + (q : ℝ) = (n : ℝ) := by
        exact_mod_cast Complex.zernikeValidIndexEquiv_fst_add_snd ⟨n, m, h⟩
      rw [Complex.orthonormalZernike_zero_eq_of_le hpq z, ite_eq_left_iff.mpr (by tauto),
        hsq, ← hp_eq, hqp_eq, hadd_eq, Complex.ofReal_mul]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      ring
    · have hqp : q ≤ p := by dsimp [p, q, Complex.zernikeValidIndexEquiv]; simp [hm]; omega
      have hq_eq : q = (n - m.natAbs) / 2 := by
        dsimp [q, Complex.zernikeValidIndexEquiv]; simp [hm]
      have hpq_eq : p - q = m.natAbs := by
        dsimp [p, q, Complex.zernikeValidIndexEquiv]; simp [hm]; omega
      have hadd_eq : (p : ℝ) + (q : ℝ) = (n : ℝ) := by
        exact_mod_cast Complex.zernikeValidIndexEquiv_fst_add_snd ⟨n, m, h⟩
      rw [Complex.orthonormalZernike_zero_eq_of_ge hqp z, ite_eq_right_iff.mpr (by tauto),
        hsq, ← hq_eq, hpq_eq, hadd_eq]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      ring
  · rw [basis, dite_eq_right_iff.mpr (fun hc ↦ absurd hc h),
      radialSqPart_of_not_valid ℝ (mt (admissible_iff n m).mpr h)]
    simp

/-- Pointwise evaluation formula for `Zernike.basis`. -/
@[simp, grind =]
theorem basis_apply (n : ℕ) (m : ℤ) (z : ℂ) :
    basis n m z =
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        (((radialSqPart ℝ n m).eval (Complex.normSq z) : ℝ) : ℂ) *
        (if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs) := by
  simp [basis_def, Complex.ofReal_mul]

/-- Vanishing of `Zernike.basis n m` outside the admissible index regime
`Zernike.Admissible n m`. -/
theorem basis_of_not_admissible {n : ℕ} {m : ℤ} (h : ¬ Admissible n m) (z : ℂ) :
    basis n m z = 0 := by
  dsimp [basis]
  split_ifs
  rfl

/-- Global $C^\infty$ smoothness of `Zernike.basis n m` on $\mathbb{C}$ over $\mathbb{R}$. -/
theorem contDiff_basis (n : ℕ) (m : ℤ) : ContDiff ℝ ∞ (basis n m) := by
  by_cases h : Admissible n m
  · have heq : basis n m = fun z ↦
        ((Real.sqrt (Complex.zernikeNormSq 0
          (Complex.zernikeValidIndexEquiv ⟨n, m, h⟩).1
          (Complex.zernikeValidIndexEquiv ⟨n, m, h⟩).2))⁻¹ : ℂ) *
          Complex.zernikePoly 0
            (Complex.zernikeValidIndexEquiv ⟨n, m, h⟩).1
            (Complex.zernikeValidIndexEquiv ⟨n, m, h⟩).2 z := by
      ext z
      rw [basis_of_admissible h z, Complex.orthonormalZernike_def]
    rw [heq]
    exact contDiff_const.mul (Complex.contDiff_zernikePoly 0 _ _)
  · rw [show basis n m = fun _ ↦ 0 from funext (basis_of_not_admissible h)]
    exact contDiff_const

/-- Continuity of `Zernike.basis n m` on $\mathbb{C}$. -/
theorem continuous_basis (n : ℕ) (m : ℤ) : Continuous (basis n m) :=
  (contDiff_basis n m).continuous

/-- Polar coordinate formula
$Z_n^m(r e^{i\theta}) = \sqrt{\frac{n+1}{\pi}}\, R_n^{|m|}(r)\, e^{i m \theta}$ for $r \ge 0$. -/
theorem basis_circleMap {n : ℕ} {m : ℤ} {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    basis n m (circleMap 0 r θ) =
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) *
          (radialPoly ℝ n m).eval r : ℝ) : ℂ) *
        Complex.exp (Complex.I * m * θ) := by
  let _ := hr
  have hnormSq : Complex.normSq (circleMap 0 r θ) = r ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_circleMap_zero, sq_abs]
  have hrad : (radialPoly ℝ n m).eval r =
      r ^ m.natAbs * (radialSqPart ℝ n m).eval (r ^ 2) := by
    rw [radialPoly_eq_X_pow_mul_sqPart ℝ n m, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_X]
  have haz : (if 0 ≤ m then (circleMap 0 r θ) ^ m.natAbs
        else (starRingEnd ℂ (circleMap 0 r θ)) ^ m.natAbs) =
      ((r ^ m.natAbs : ℝ) : ℂ) * Complex.exp (Complex.I * m * θ) := by
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte, circleMap_zero, mul_pow, ← Complex.ofReal_pow,
        ← Complex.exp_natCast_mul]
      have hmcast : ((m.natAbs : ℕ) : ℂ) = (m : ℂ) :=
        congrArg (Int.cast : ℤ → ℂ) (Int.natAbs_of_nonneg hm)
      rw [hmcast]
      ring_nf
    · simp only [hm, ↓reduceIte, circleMap_zero, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_I, mul_pow, ← Complex.ofReal_pow,
        ← Complex.exp_natCast_mul]
      have hmcast : -((m.natAbs : ℕ) : ℂ) = (m : ℂ) := by
        have h1 : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hm)
        exact_mod_cast (show -((m.natAbs : ℕ) : ℤ) = m by omega)
      congr 1
      calc Complex.exp ((m.natAbs : ℂ) * ((θ : ℂ) * -Complex.I))
          = Complex.exp (Complex.I * (-((m.natAbs : ℕ) : ℂ)) * (θ : ℂ)) := by ring_nf
        _ = Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by rw [hmcast]
  rw [basis_def]
  dsimp only
  rw [hnormSq, hrad, haz]
  simp only [Complex.ofReal_mul]
  ring

/-- Complex conjugation symmetry $\overline{Z_n^m(z)} = Z_n^{-m}(z)$. -/
theorem basis_conj (n : ℕ) (m : ℤ) (z : ℂ) :
    starRingEnd ℂ (basis n m z) = basis n (-m) z := by
  by_cases h : Admissible n m
  · have hn : Admissible n (-m) := (admissible_neg n m).mpr h
    have hp : Complex.zernikeValidIndexEquiv ⟨n, -m, hn⟩ =
        ((Complex.zernikeValidIndexEquiv ⟨n, m, h⟩).2,
         (Complex.zernikeValidIndexEquiv ⟨n, m, h⟩).1) := by
      by_cases hm : 0 ≤ m <;> simp [Complex.zernikeValidIndexEquiv, hm] <;> omega
    rw [basis_of_admissible h z, basis_of_admissible hn z, Complex.conj_orthonormalZernike, hp]
  · have hn : ¬ Admissible n (-m) := mt (admissible_neg n m).mp h
    rw [basis_of_not_admissible h, basis_of_not_admissible hn, map_zero]

/-- Spatial parity $Z_n^m(-z) = (-1)^n Z_n^m(z)$. -/
theorem basis_neg (n : ℕ) (m : ℤ) (z : ℂ) :
    basis n m (-z) = (-1 : ℂ) ^ n * basis n m z := by
  by_cases hv : Admissible n m
  · have hv' := (admissible_iff n m).mp hv
    rw [basis_def]
    dsimp only
    rw [Complex.normSq_neg]
    have hpar : (-1 : ℂ) ^ m.natAbs = (-1 : ℂ) ^ n := by
      have h1 := hv'.1
      obtain ⟨k, hk⟩ := hv'.2
      have hnk : n = m.natAbs + 2 * k := by omega
      rw [hnk, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    have haz : (if 0 ≤ m then (-z) ^ m.natAbs else (starRingEnd ℂ (-z)) ^ m.natAbs) =
        (-1 : ℂ) ^ m.natAbs *
          (if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs) := by
      split_ifs
      · rw [neg_eq_neg_one_mul, mul_pow]
      · rw [map_neg, neg_eq_neg_one_mul, mul_pow]
    rw [haz, hpar]
    ring
  · rw [basis_of_not_admissible hv, basis_of_not_admissible hv, mul_zero]

/-- Rotational equivariance $Z_n^m(e^{i\alpha} z) = e^{i m \alpha} Z_n^m(z)$. -/
theorem basis_rot (n : ℕ) (m : ℤ) (α : ℝ) (z : ℂ) :
    basis n m (Complex.exp (Complex.I * α) * z) =
      Complex.exp (Complex.I * m * α) * basis n m z := by
  have hnormSq : Complex.normSq (Complex.exp (Complex.I * α) * z) = Complex.normSq z := by
    rw [map_mul, Complex.normSq_eq_norm_sq, mul_comm (Complex.I : ℂ),
      Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  rw [basis_def]
  dsimp only
  rw [hnormSq]
  have haz : (if 0 ≤ m then (Complex.exp (Complex.I * α) * z) ^ m.natAbs
        else (starRingEnd ℂ (Complex.exp (Complex.I * α) * z)) ^ m.natAbs) =
      Complex.exp (Complex.I * m * α) *
        (if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs) := by
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte, mul_pow, ← Complex.exp_natCast_mul]
      have hmcast : ((m.natAbs : ℕ) : ℂ) = (m : ℂ) :=
        congrArg (Int.cast : ℤ → ℂ) (Int.natAbs_of_nonneg hm)
      rw [hmcast]
      ring_nf
    · simp only [hm, ↓reduceIte, map_mul, ← Complex.exp_conj, Complex.conj_I,
        Complex.conj_ofReal, mul_pow, ← Complex.exp_natCast_mul]
      have hmcast : -((m.natAbs : ℕ) : ℂ) = (m : ℂ) := by
        have h1 : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hm)
        exact_mod_cast (show -((m.natAbs : ℕ) : ℤ) = m by omega)
      congr 1
      calc Complex.exp ((m.natAbs : ℂ) * (-Complex.I * (α : ℂ)))
          = Complex.exp (Complex.I * (-((m.natAbs : ℕ) : ℂ)) * (α : ℂ)) := by ring_nf
        _ = Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) := by rw [hmcast]
  rw [haz]
  ring

/-! ### Section 2: Continuous Zernike Moments -/

/-- The $(n, m)$-th Zernike moment of $f \colon \mathbb{C} \to \mathbb{C}$ over the closed unit
disk: $c_n^m(f) = \int_{|z| \le 1} f(z)\,\overline{Z_n^m(z)}\,\mathrm{d}A(z)$. -/
@[expose] def moment (n : ℕ) (m : ℤ) (f : ℂ → ℂ) : ℂ :=
  ∫ z in Metric.closedBall (0 : ℂ) 1, f z * starRingEnd ℂ (basis n m z)

/-- Definitional expansion of `Zernike.moment`. -/
theorem moment_def (n : ℕ) (m : ℤ) (f : ℂ → ℂ) :
    moment n m f =
      ∫ z in Metric.closedBall (0 : ℂ) 1, f z * starRingEnd ℂ (basis n m z) :=
  rfl

private lemma closedBall_zero_eq_annulus (R : ℝ) :
    Metric.closedBall (0 : ℂ) R = {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R} := by
  ext z
  simp [dist_eq_norm]

/-- Polar integral representation of `Zernike.moment n m f` for functions continuous on the
closed unit disk. -/
theorem moment_eq_circleMap {n : ℕ} {m : ℤ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) 1)) :
    moment n m f =
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        ∫ r in (0 : ℝ)..1,
          (r * (radialPoly ℝ n m).eval r : ℝ) •
            ∫ θ in -Real.pi..Real.pi,
              f (circleMap 0 r θ) * Complex.exp (-Complex.I * m * θ) := by
  have hcont0 : ContinuousOn (fun z : ℂ ↦ f z * starRingEnd ℂ (basis n m z))
      (Metric.closedBall (0 : ℂ) 1) :=
    ContinuousOn.mul hf
      (Complex.conjCLE.continuous.comp (continuous_basis n m)).continuousOn
  rw [moment_def, closedBall_zero_eq_annulus]
  have hint : IntegrableOn (fun z : ℂ ↦ f z * starRingEnd ℂ (basis n m z))
      {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1} := by
    rw [← closedBall_zero_eq_annulus]
    exact hcont0.integrableOn_compact (isCompact_closedBall 0 1)
  rw [TauCeti.integral_annulus_eq_integral_circleMap (le_rfl (a := (0 : ℝ))) zero_le_one hint]
  have hcongr : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      r • (∫ θ in -Real.pi..Real.pi,
        f (circleMap 0 r θ) * starRingEnd ℂ (basis n m (circleMap 0 r θ))) =
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        ((r * (radialPoly ℝ n m).eval r : ℝ) •
          ∫ θ in -Real.pi..Real.pi,
            f (circleMap 0 r θ) * Complex.exp (-Complex.I * m * θ)) := by
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    have hθ : (fun θ : ℝ ↦
          f (circleMap 0 r θ) * starRingEnd ℂ (basis n m (circleMap 0 r θ))) =
        fun θ : ℝ ↦
          (((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
              (((radialPoly ℝ n m).eval r : ℝ) : ℂ)) *
            (f (circleMap 0 r θ) * Complex.exp (-Complex.I * m * θ)) := by
      ext θ
      rw [basis_circleMap hr.1 θ, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
        ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
      ring_nf
    rw [hθ, intervalIntegral.integral_const_mul, Complex.real_smul, Complex.real_smul,
      Complex.ofReal_mul]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]

private def rotEquiv (α : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := Complex.exp (Complex.I * α) * z
  invFun z := Complex.exp (-Complex.I * α) * z
  left_inv z := by
    simp only [← mul_assoc, ← Complex.exp_add]
    ring_nf
    simp
  right_inv z := by
    simp only [← mul_assoc, ← Complex.exp_add]
    ring_nf
    simp
  map_add' z w := mul_add _ _ _
  map_smul' r z := by
    simp only [Complex.real_smul, RingHom.id_apply]
    ring
  norm_map' z := by
    dsimp
    rw [norm_mul, mul_comm (Complex.I : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Rotational equivariance of Zernike moments:
$c_n^m(z \mapsto f(e^{-i\alpha} z)) = e^{-i m \alpha} c_n^m(f)$. -/
theorem moment_rot (n : ℕ) (m : ℤ) (α : ℝ) (f : ℂ → ℂ) :
    moment n m (fun z ↦ f (Complex.exp (-Complex.I * α) * z)) =
      Complex.exp (-Complex.I * m * α) * moment n m f := by
  let e := rotEquiv (-α)
  have hemp : MeasurePreserving e volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpre : e ⁻¹' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, e, rotEquiv,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_mul, mul_comm (Complex.I : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  let g : ℂ → ℂ := fun w ↦
    Complex.exp (-Complex.I * m * α) * (f w * starRingEnd ℂ (basis n m w))
  have hset := hemp.setIntegral_preimage_emb hemb g (Metric.closedBall (0 : ℂ) 1)
  rw [hpre] at hset
  rw [moment_def, moment_def, ← integral_const_mul]
  refine Eq.trans ?_ hset
  refine setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
  have hez : e z = Complex.exp (-Complex.I * α) * z := by
    simp [e, rotEquiv]
  have hz : z = Complex.exp (Complex.I * α) * (e z) := by
    rw [hez]
    simp only [← mul_assoc, ← Complex.exp_add]
    ring_nf
    simp
  have hbas : starRingEnd ℂ (basis n m z) =
      Complex.exp (-Complex.I * m * α) * starRingEnd ℂ (basis n m (e z)) := by
    conv_lhs => rw [hz]
    rw [basis_rot, map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
  rw [hbas]
  dsimp [g]
  rw [hez]
  ring

/-- Conjugate symmetry of Zernike moments for real-valued functions: if $(f(z)).\mathrm{im} = 0$
for all $z$, then $c_n^{-m}(f) = \overline{c_n^m(f)}$. -/
theorem moment_conj_of_realValued (n : ℕ) (m : ℤ) {f : ℂ → ℂ} (hf : ∀ z, (f z).im = 0) :
    moment n (-m) f = starRingEnd ℂ (moment n m f) := by
  rw [moment_def, moment_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
  have hfconj : starRingEnd ℂ (f z) = f z := Complex.conj_eq_iff_im.mpr (hf z)
  rw [map_mul, hfconj, ← basis_conj, Complex.conj_conj]

/-! ### Section 3: Unit-Disk $L^2$ Orthonormality -/

/-- **Unit-disk $L^2$ orthonormality** of valid Zernike basis functions:
$$\int_{|z| \le 1} \overline{Z_n^m(z)}\, Z_p^q(z)\,\mathrm{d}A(z) =
\delta_{n, p}\,\delta_{m, q}.$$ -/
theorem integral_conj_basis_mul_basis {n p : ℕ} {m q : ℤ}
    (hn : Admissible n m) (hp : Admissible p q) :
    (∫ z in Metric.closedBall (0 : ℂ) 1, starRingEnd ℂ (basis n m z) * basis p q z) =
      if n = p ∧ m = q then 1 else 0 := by
  have heq_int : (∫ z in Metric.closedBall (0 : ℂ) 1,
        starRingEnd ℂ (basis n m z) * basis p q z) =
      ∫ z, Complex.orthonormalZernike 0 (Complex.zernikeValidIndexEquiv ⟨p, q, hp⟩) z *
        starRingEnd ℂ
          (Complex.orthonormalZernike 0 (Complex.zernikeValidIndexEquiv ⟨n, m, hn⟩) z)
        ∂Complex.zernikeDiskMeasure 0 := by
    rw [Complex.zernikeDiskMeasure_zero_eq_closedBall]
    congr 1
    ext z
    rw [basis_of_admissible hn z, basis_of_admissible hp z, mul_comm]
  rw [heq_int, Complex.integral_orthonormalZernike_mul_conj (by norm_num : (-1 : ℝ) < 0)]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    have hinj := Complex.zernikeValidIndexEquiv.injective h1
    exact h2 ⟨(congrArg Complex.ZernikeValidIndex.deg hinj).symm,
      (congrArg Complex.ZernikeValidIndex.order hinj).symm⟩
  · exfalso
    rcases h2 with ⟨rfl, rfl⟩
    exact h1 rfl
  · rfl

/-- Unconditional unit-disk $L^2$ inner-product formula for `Zernike.basis` for arbitrary indices
`n, p : ℕ` and `m, q : ℤ` (vanishing automatically if either index pair is inadmissible). -/
theorem integral_conj_basis_mul_basis_general (n p : ℕ) (m q : ℤ) :
    (∫ z in Metric.closedBall (0 : ℂ) 1, starRingEnd ℂ (basis n m z) * basis p q z) =
      if Admissible n m ∧ n = p ∧ m = q then 1 else 0 := by
  by_cases hn : Admissible n m
  · by_cases hp : Admissible p q
    · rw [integral_conj_basis_mul_basis hn hp]
      split_ifs with h1 h2 <;> simp_all
    · have hzero : ∀ z : ℂ, starRingEnd ℂ (basis n m z) * basis p q z = 0 := fun z ↦ by
        rw [basis_of_not_admissible hp, mul_zero]
      simp_rw [hzero]
      rw [integral_zero, ite_eq_right_iff.mpr]
      rintro ⟨_, rfl, rfl⟩
      exact False.elim (hp hn)
  · have hzero : ∀ z : ℂ, starRingEnd ℂ (basis n m z) * basis p q z = 0 := fun z ↦ by
      rw [basis_of_not_admissible hn, map_zero, zero_mul]
    simp_rw [hzero]
    rw [integral_zero, ite_eq_right_iff.mpr (fun h ↦ False.elim (hn h.1))]

/-! ### Section 4: Uniform Polynomial Density and $L^2$ Hilbert Basis -/

/-- Restriction of `Zernike.basis n m` to the compact closed unit disk
`Metric.closedBall (0 : ℂ) 1` as a continuous map. -/
@[expose] def basisContinuousMap (n : ℕ) (m : ℤ) : C(Metric.closedBall (0 : ℂ) 1, ℂ) where
  toFun z := basis n m z
  continuous_toFun := (continuous_basis n m).comp continuous_subtypeVal

/-- Pointwise evaluation of `Zernike.basisContinuousMap`. -/
@[simp, grind =]
theorem basisContinuousMap_apply (n : ℕ) (m : ℤ) (z : Metric.closedBall (0 : ℂ) 1) :
    basisContinuousMap n m z = basis n m z :=
  rfl

/-- Square-integrability of `Zernike.basis n m` on the compact closed unit disk. -/
theorem memLp_basis (n : ℕ) (m : ℤ) :
    MemLp (basis n m) 2 (volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
  (continuous_basis n m).continuousOn.memLp_restrict_of_subset_isCompact
    (isCompact_closedBall 0 1) measurableSet_closedBall Subset.rfl 2

/-- The $L^2(\overline{\mathbb{D}})$ element represented by `Zernike.basis idx.1.1 idx.1.2`. -/
@[expose] def basisLp (idx : Index) : Lp ℂ 2 (volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
  (memLp_basis idx.val.1 idx.val.2).toLp (basis idx.val.1 idx.val.2)

/-- Almost-everywhere representative of `Zernike.basisLp idx`. -/
theorem coeFn_basisLp (idx : Index) :
    ⇑(basisLp idx) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) 1)]
      basis idx.val.1 idx.val.2 :=
  (memLp_basis idx.val.1 idx.val.2).coeFn_toLp

/-- Inner product of two Zernike $L^2(\overline{\mathbb{D}})$ basis vectors. -/
theorem inner_basisLp_basisLp (i j : Index) :
    ⟪basisLp i, basisLp j⟫_ℂ = if i = j then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr : (fun z : ℂ ↦ ⟪basisLp i z, basisLp j z⟫_ℂ) =ᵐ[
        volume.restrict (Metric.closedBall (0 : ℂ) 1)]
      fun z : ℂ ↦ starRingEnd ℂ (basis i.val.1 i.val.2 z) * basis j.val.1 j.val.2 z := by
    filter_upwards [coeFn_basisLp i, coeFn_basisLp j] with z hzi hzj
    rw [hzi, hzj, RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hcongr, integral_conj_basis_mul_basis i.property j.property]
  by_cases hij : i = j
  · subst hij
    simp
  · have hpair : ¬ (i.val.1 = j.val.1 ∧ i.val.2 = j.val.2) := by
      rintro ⟨h1, h2⟩
      exact hij (Subtype.ext (Prod.ext h1 h2))
    simp [hij, hpair]

/-- Orthonormality of `Zernike.basisLp` in $L^2(\overline{\mathbb{D}})$. -/
theorem orthonormal_basisLp :
    Orthonormal ℂ basisLp := by
  rw [orthonormal_iff_ite]
  intro i j
  exact inner_basisLp_basisLp i j

/-- **Uniform Stone–Weierstrass density** of the complex linear span of valid Zernike basis
functions in $C(\overline{\mathbb{D}}, \mathbb{C})$. -/
theorem topologicalClosure_span_basisContinuousMap_eq_top :
    (Submodule.span ℂ
      (Set.range fun idx : Index ↦ basisContinuousMap idx.val.1 idx.val.2)).topologicalClosure =
      ⊤ := by
  classical
  set K : Set ℂ := Metric.closedBall (0 : ℂ) 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  set S : Submodule ℂ C(K, ℂ) :=
    Submodule.span ℂ (Set.range fun idx : Index ↦ basisContinuousMap idx.val.1 idx.val.2)
  let mon : ℕ → ℕ → C(K, ℂ) := fun a b ↦
    ⟨fun w ↦ starRingEnd ℂ (w : ℂ) ^ a * (w : ℂ) ^ b,
      ((Complex.conjCLE.continuous.comp continuous_subtypeVal).pow a).mul
        (continuous_subtypeVal.pow b)⟩
  have hmon_mem : ∀ a b : ℕ, mon a b ∈ S := fun a b ↦ by
    have hsp := Complex.conj_pow_mul_pow_mem_span_zernikePoly (by norm_num : (-1 : ℝ) < 0) a b
    have hex : ∃ g ∈ S, ∀ z : K, (starRingEnd ℂ (z : ℂ) ^ a * (z : ℂ) ^ b) = g z := by
      refine Submodule.span_induction
        (p := fun f _ ↦ ∃ g ∈ S, ∀ z : K, f (z : ℂ) = g z) ?_ ?_ ?_ ?_ hsp
      · rintro _ ⟨m, n, _, rfl⟩
        set idx' : Complex.ZernikeValidIndex := Complex.zernikeValidIndexEquiv.symm (m, n)
        set idx : Index := ⟨(idx'.deg, idx'.order), idx'.valid⟩
        refine ⟨((Real.sqrt (Complex.zernikeNormSq 0 m n) : ℝ) : ℂ) •
            basisContinuousMap idx.val.1 idx.val.2,
          S.smul_mem _ (Submodule.subset_span ⟨idx, rfl⟩), fun z ↦ ?_⟩
        rw [smul_apply, basisContinuousMap_apply, basis_of_admissible idx.property z,
          smul_eq_mul]
        have heqv : Complex.zernikeValidIndexEquiv ⟨idx.val.1, idx.val.2, idx.property⟩ = (m, n) :=
          Complex.zernikeValidIndexEquiv.apply_symm_apply (m, n)
        rw [heqv, Complex.orthonormalZernike_def]
        dsimp only
        have hsq_ne : (Real.sqrt (Complex.zernikeNormSq 0 m n) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr
            (Real.sqrt_pos.mpr (Complex.zernikeNormSq_pos (by norm_num : (-1 : ℝ) < 0) m n)).ne'
        rw [← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul]
      · exact ⟨0, S.zero_mem, fun _ ↦ rfl⟩
      · rintro _ _ _ _ ⟨gx, hgx, hfx⟩ ⟨gy, hgy, hfy⟩
        exact ⟨gx + gy, S.add_mem hgx hgy, fun z ↦ by simp [hfx z, hfy z]⟩
      · rintro c _ _ ⟨gx, hgx, hfx⟩
        exact ⟨c • gx, S.smul_mem c hgx, fun z ↦ by simp [hfx z]⟩
    rcases hex with ⟨g, hgS, hg⟩
    rwa [show mon a b = g from ContinuousMap.ext hg]
  have hmul_mon : ∀ a b a' b' : ℕ, mon a b * mon a' b' = mon (a + a') (b + b') := by
    intro a b a' b'
    ext w
    change (starRingEnd ℂ (w : ℂ) ^ a * (w : ℂ) ^ b) *
        (starRingEnd ℂ (w : ℂ) ^ a' * (w : ℂ) ^ b') =
      starRingEnd ℂ (w : ℂ) ^ (a + a') * (w : ℂ) ^ (b + b')
    simp only [pow_add]
    ring
  set M := Submodule.span ℂ {F : C(K, ℂ) | ∃ a b : ℕ, F = mon a b}
  have hM_le : M ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    exact hmon_mem a b
  have hmul_M : ∀ f ∈ M, ∀ g ∈ M, f * g ∈ M := fun f hf ↦ by
    refine Submodule.span_induction ?_ (fun _ _ ↦ by simp)
      (fun x y _ _ hx hy g hg ↦ by rw [add_mul]; exact M.add_mem (hx g hg) (hy g hg))
      (fun c x _ hx g hg ↦ by rw [smul_mul_assoc]; exact M.smul_mem c (hx g hg)) hf
    rintro _ ⟨a, b, rfl⟩ g hg
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [mul_add]; exact M.add_mem hx hy)
      (fun c x _ hx ↦ by rw [mul_smul_comm]; exact M.smul_mem c hx) hg
    rintro _ ⟨a', b', rfl⟩
    rw [hmul_mon]
    exact Submodule.subset_span ⟨a + a', b + b', rfl⟩
  have hstar_le : ((polynomialFunctions K).starClosure : Set C(K, ℂ)) ⊆
      (M : Set C(K, ℂ)) := by
    intro f hf
    rw [polynomialFunctions.starClosure_eq_adjoin_X] at hf
    induction hf using Algebra.adjoin_induction with
    | mem g hg =>
      push _ ∈ _ at hg
      rw [star_eq_iff_star_eq, eq_comm (b := g)] at hg
      obtain (rfl | rfl) := hg
      · rw [show Polynomial.toContinuousMapOnAlgHom K Polynomial.X = mon 0 1 by
          ext w; simp [mon]]
        exact Submodule.subset_span ⟨0, 1, rfl⟩
      · rw [show star (Polynomial.toContinuousMapOnAlgHom K Polynomial.X) = mon 1 0 by
          ext w; simp [mon]]
        exact Submodule.subset_span ⟨1, 0, rfl⟩
    | algebraMap r =>
      rw [show algebraMap ℂ C(K, ℂ) r = r • mon 0 0 by
        ext w; simp [Algebra.algebraMap_eq_smul_one, mon]]
      exact M.smul_mem r (Submodule.subset_span ⟨0, 0, rfl⟩)
    | add _ _ _ _ hx hy => exact M.add_mem hx hy
    | mul _ _ _ _ hx hy => exact hmul_M _ hx _ hy
  rw [eq_top_iff]
  rintro f -
  have hf_top : f ∈ (polynomialFunctions K).starClosure.topologicalClosure := by
    rw [polynomialFunctions.starClosure_topologicalClosure K]
    trivial
  rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe] at hf_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact closure_mono (hstar_le.trans hM_le) hf_top

/-- **Completeness of Zernike basis functions in $L^2(\overline{\mathbb{D}})$**: the orthogonal
complement of their complex linear span is trivial. -/
theorem orthogonal_span_basisLp_eq_bot :
    (Submodule.span ℂ (Set.range basisLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  let b := Complex.zernikeHilbertBasis (by norm_num : (-1 : ℝ) < 0)
  let G : Lp ℂ 2 (Complex.zernikeDiskMeasure 0) := Complex.lpZeroEquivClosedBall.symm g
  have hrepr : b.repr G = 0 := by
    ext p
    rw [b.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply]
    set idx' : Complex.ZernikeValidIndex := Complex.zernikeValidIndexEquiv.symm p
    set idx : Index := ⟨(idx'.deg, idx'.order), idx'.valid⟩
    have hcoe : ⇑(b p) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) 1)]
        Complex.orthonormalZernike 0 p := by
      rw [← Complex.zernikeDiskMeasure_zero_eq_closedBall]
      exact Complex.coeFn_zernikeHilbertBasis (by norm_num : (-1 : ℝ) < 0) p
    have hmap : Complex.lpZeroEquivClosedBall (b p) = basisLp idx := by
      refine MeasureTheory.Lp.ext ?_
      filter_upwards [Complex.lpZeroEquivClosedBall_apply (b p), hcoe,
        coeFn_basisLp idx] with z hz1 hz2 hz3
      rw [hz1, hz2, hz3, basis_of_admissible idx.property z,
        show Complex.zernikeValidIndexEquiv ⟨idx.val.1, idx.val.2, idx.property⟩ = p from
          Complex.zernikeValidIndexEquiv.apply_symm_apply p]
    have hinn : ⟪b p, G⟫_ℂ = ⟪basisLp idx, g⟫_ℂ := by
      rw [← hmap, ← Complex.lpZeroEquivClosedBall.inner_map_map (b p) G]
      simp [G]
    rw [hinn]
    exact (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨idx, rfl⟩)
  have hG : G = 0 := b.repr.injective (hrepr.trans (map_zero b.repr).symm)
  simpa [G] using congrArg Complex.lpZeroEquivClosedBall hG

/-- Complete orthonormal Hilbert basis of $L^2(\overline{\mathbb{D}}, \mathrm{d}A)$ consisting
of the complex Zernike disk functions $Z_n^m$ for valid indices $(n, m)$. -/
@[expose] def hilbertBasis :
    HilbertBasis Index ℂ (Lp ℂ 2 (volume.restrict (Metric.closedBall (0 : ℂ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_basisLp orthogonal_span_basisLp_eq_bot

/-- Coercion of `Zernike.hilbertBasis` to a family of $L^2(\overline{\mathbb{D}})$ vectors
coincides with `Zernike.basisLp`. -/
@[simp, grind =]
theorem coe_hilbertBasis : ⇑hilbertBasis = basisLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_basisLp orthogonal_span_basisLp_eq_bot

/-- Inner product with `Zernike.basisLp idx` equals the Zernike moment `Zernike.moment`. -/
theorem inner_basisLp_eq_moment (idx : Index)
    (f : Lp ℂ 2 (volume.restrict (Metric.closedBall (0 : ℂ) 1))) :
    ⟪basisLp idx, f⟫_ℂ = moment idx.val.1 idx.val.2 f := by
  rw [MeasureTheory.L2.inner_def, moment_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_basisLp idx] with z hz
  rw [hz, RCLike.inner_apply, mul_comm]

/-- Unconditional $L^2(\overline{\mathbb{D}})$ Zernike expansion: every
$f \in L^2(\overline{\mathbb{D}})$ equals $\sum_{(n, m)} c_n^m(f)\, Z_n^m$ unconditionally in
$L^2(\overline{\mathbb{D}})$. -/
theorem hasSum_repr (f : Lp ℂ 2 (volume.restrict (Metric.closedBall (0 : ℂ) 1))) :
    HasSum (fun idx : Index ↦ moment idx.val.1 idx.val.2 f • basisLp idx) f := by
  have h := hilbertBasis.hasSum_repr f
  have hfn : (fun idx : Index ↦ hilbertBasis.repr f idx • hilbertBasis idx) =
      fun idx : Index ↦ moment idx.val.1 idx.val.2 f • basisLp idx := by
    ext idx
    rw [hilbertBasis.repr_apply_apply, coe_hilbertBasis, inner_basisLp_eq_moment]
  rwa [hfn] at h

/-! ### Section 5: Explicit Witnesses -/

/-- Explicit piston mode $Z_0^0(z) = \sqrt{\pi^{-1}}$. -/
theorem basis_zero_zero (z : ℂ) :
    basis 0 0 z = ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) := by
  rw [basis_def]
  dsimp only
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, radialSqPart_self]
  simp

/-- Unit $L^2(\overline{\mathbb{D}})$ norm witness for the piston mode $Z_0^0$. -/
theorem normSq_basis_zero_zero_integral_eq_one :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
      starRingEnd ℂ (basis 0 0 z) * basis 0 0 z) = 1 := by
  simpa using integral_conj_basis_mul_basis (n := 0) (p := 0) (m := 0) (q := 0)
    ((admissible_iff 0 0).mpr (by decide)) ((admissible_iff 0 0).mpr (by decide))

/-- Parity-forbidden vanishing witness $Z_1^0(z) = 0$. -/
theorem basis_one_zero_eq_zero (z : ℂ) :
    basis 1 0 z = 0 :=
  basis_of_not_admissible (fun h ↦ by have := (admissible_iff 1 0).mp h; simp at this) z

end Zernike
