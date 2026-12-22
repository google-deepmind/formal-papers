module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Complex Andréief Identity, Gamma--Pochhammer Determinant, and Circular Morris Integral
Under standard Lean axioms, evaluation of the circular Morris integral at $\gamma = 1$, the
complex-valued Andréief
identity on `SigmaFinite` measures, the algebraic Gamma--Pochhammer determinant $D_N(A, B)$, the
1D circular power Fourier integral via direct FTC, the Keating--Snaith unitary torus integral,
and the holomorphic binomial variant.

## Main declarations
* Complex Andréief & Vandermonde: `andreief_integral_eq_det_measure_complex`,
  `det_unitCircle_vandermonde_mul_conj`, `andreief_vandermonde_unitCircle` (+ integrability).
* Pochhammer & reciprocal-Gamma determinants: `morrisPolyMatrix`, `det_morrisPolyMatrix`,
  `det_inv_Gamma_mul_inv_Gamma`.
* 1D circular power Fourier integral: `circularPowerFourierIntegral` (`_zero`, `_add_one`, `_neg`,
  `_eq`), `integrable_circularPower_mul_exp`, `norm_one_add_exp_I_mul`.
* Torus measures & circular Morris integrals: `negPiPiProbMeasure`, `zeroTwoPiProbMeasure`,
  `circularMorrisIntegral_eq`, `circularMorrisIntegral_zeroTwoPi_eq`,
  `circularMorrisIntegral_sub_eq`, `circularMorrisIntegral_sub_zeroTwoPi_eq`,
  `keatingSnaith_torus_integral`, `keatingSnaith_torus_integral_zeroTwoPi`,
  `circularBinomialMorrisIntegral_eq`, `circularBinomialMorrisIntegral_sub_eq`, and witnesses.

## References

* Roozbeh Gharakhloo, Nicholas S. Witte, *The $2j-k$ and $j-2k$ Bi-orthogonal Polynomials on the
  Unit Circle: Further Properties and Riemann-Hilbert Characterizations*, arXiv:2607.00231
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Polynomial

namespace ProbabilityTheory

/-! ### Part 1: Complex-valued Andréief identity and unit-circle Vandermonde specialization -/

private lemma det_mul_det_eq_perm_sum_complex {α : Type*} {N : ℕ} (f g : Fin N → α → ℂ)
    (x : Fin N → α) :
    (Matrix.of fun i j : Fin N ↦ f j (x i)).det * (Matrix.of fun i j : Fin N ↦ g j (x i)).det =
      ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ∏ i : Fin N, (f (σ i) (x i) * g (τ i) (x i)) := by
  rw [← Matrix.det_transpose (Matrix.of fun i j : Fin N ↦ f j (x i)),
    ← Matrix.det_transpose (Matrix.of fun i j : Fin N ↦ g j (x i)),
    Matrix.det_apply, Matrix.det_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul,
        Finset.prod_mul_distrib]; ring

private lemma sign_mul_eq_sign_mul_inv_complex {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) =
      ((Equiv.Perm.sign (τ * σ⁻¹) : ℤ) : ℂ) := by
  rw [map_mul, map_inv, Units.val_mul, Int.cast_mul, mul_comm,
    show (((Equiv.Perm.sign σ)⁻¹ : ℤˣ) : ℤ) = (Equiv.Perm.sign σ : ℤ) by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]]

section ComplexAndreief

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- Integrability of the product of two complex Slater determinants under
`Measure.pi (fun _ ↦ μ)`. -/
theorem integrable_det_mul_det_measure_complex {N : ℕ} {f g : Fin N → α → ℂ}
    (hfg : ∀ i j, Integrable (fun t ↦ f i t * g j t) μ) :
    Integrable (fun x : Fin N → α ↦ (Matrix.of fun i j : Fin N ↦ f j (x i)).det *
      (Matrix.of fun i j : Fin N ↦ g j (x i)).det) (Measure.pi fun _ : Fin N ↦ μ) := by
  rw [show (fun x : Fin N → α ↦ (Matrix.of fun i j : Fin N ↦ f j (x i)).det *
      (Matrix.of fun i j : Fin N ↦ g j (x i)).det) = _ from
      funext (det_mul_det_eq_perm_sum_complex f g)]
  exact integrable_finsetSum Finset.univ fun σ _ ↦ integrable_finsetSum Finset.univ fun τ _ ↦
    (Integrable.fintype_prod fun i ↦ hfg (σ i) (τ i)).const_mul _

/-- Unnormalized complex **Andréief identity**:
`∫ det[f_j(x_i)] det[g_j(x_i)] = N! · det[∫ f_i g_j]`. -/
theorem integral_det_mul_det_measure_complex {N : ℕ} {f g : Fin N → α → ℂ}
    (hfg : ∀ i j, Integrable (fun t ↦ f i t * g j t) μ) :
    ∫ x : Fin N → α, (Matrix.of fun i j : Fin N ↦ f j (x i)).det *
        (Matrix.of fun i j : Fin N ↦ g j (x i)).det ∂(Measure.pi fun _ : Fin N ↦ μ) =
      (N.factorial : ℂ) * (Matrix.of fun i j : Fin N ↦ ∫ t, f i t * g j t ∂μ).det := by
  have hint (σ τ : Equiv.Perm (Fin N)) := (Integrable.fintype_prod (μ := fun _ : Fin N ↦ μ)
    fun i ↦ hfg (σ i) (τ i)).const_mul
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ))
  rw [show (fun x : Fin N → α ↦ (Matrix.of fun i j : Fin N ↦ f j (x i)).det *
      (Matrix.of fun i j : Fin N ↦ g j (x i)).det) = _ from
      funext (det_mul_det_eq_perm_sum_complex f g),
    integral_finsetSum Finset.univ fun σ _ ↦ integrable_finsetSum Finset.univ fun τ _ ↦ hint σ τ]
  have hterm (σ : Equiv.Perm (Fin N)) :
      ∫ x : Fin N → α, (∑ τ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ∏ i : Fin N, (f (σ i) (x i) * g (τ i) (x i))) ∂(Measure.pi fun _ : Fin N ↦ μ) =
      (Matrix.of fun i j : Fin N ↦ ∫ t, f i t * g j t ∂μ).det := by
    rw [integral_finsetSum Finset.univ fun τ _ ↦ hint σ τ,
      Finset.sum_congr rfl fun τ _ ↦ by
        rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod
          (μ := fun _ : Fin N ↦ μ) (f := fun i t ↦ f (σ i) t * g (τ i) t)],
      ← Matrix.det_transpose, Matrix.det_apply]
    refine Fintype.sum_equiv (Equiv.mulRight σ).symm _ _ fun τ ↦ ?_
    simp only [Equiv.mulRight_symm_apply, Matrix.transpose_apply, Matrix.of_apply,
      Units.smul_def, zsmul_eq_mul]
    rw [sign_mul_eq_sign_mul_inv_complex σ τ]
    congr 1; exact Fintype.prod_equiv σ _ _ fun _ ↦ by simp
  simp [hterm, Fintype.card_perm, Fintype.card_fin]

/-- Complex **Andréief integral identity** on any `SigmaFinite` measure `μ`:
`(N!)⁻¹ ∫ det[f_j(x_i)] det[g_j(x_i)] = det[∫ f_i g_j]`. -/
theorem andreief_integral_eq_det_measure_complex {N : ℕ} {f g : Fin N → α → ℂ}
    (hfg : ∀ i j, Integrable (fun t ↦ f i t * g j t) μ) :
    (N.factorial : ℂ)⁻¹ * ∫ x : Fin N → α, (Matrix.of fun i j : Fin N ↦ f j (x i)).det *
        (Matrix.of fun i j : Fin N ↦ g j (x i)).det ∂(Measure.pi fun _ : Fin N ↦ μ) =
      (Matrix.of fun i j : Fin N ↦ ∫ t, f i t * g j t ∂μ).det := by
  rw [integral_det_mul_det_measure_complex hfg, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_mul]

end ComplexAndreief

/-- Pointwise unit-circle Vandermonde identity: factoring out row weights `w (x i)` and pairing
`exp (I * j * x i)` with its complex conjugate `exp (-I * j * x i)` yields the squared
Vandermonde modulus `∏_{i < j} ‖e^{i x_i} - e^{i x_j}‖^2`. -/
theorem det_unitCircle_vandermonde_mul_conj {N : ℕ} (w : ℝ → ℂ) (x : Fin N → ℝ) :
    (Matrix.of fun i j : Fin N ↦ w (x i) * Complex.exp (Complex.I * (j.val : ℂ) * (x i : ℂ))).det *
        (Matrix.of fun i j : Fin N ↦ Complex.exp (-Complex.I * (j.val : ℂ) * (x i : ℂ))).det =
      (∏ i : Fin N, w (x i)) *
        ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
          ‖Complex.exp (Complex.I * (x i : ℂ)) -
            Complex.exp (Complex.I * (x j : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  let v : Fin N → ℂ := fun i ↦ Complex.exp (Complex.I * (x i : ℂ))
  have h1 : (Matrix.of fun i j : Fin N ↦
        w (x i) * Complex.exp (Complex.I * (j.val : ℂ) * (x i : ℂ))).det =
      (∏ i : Fin N, w (x i)) * (Matrix.vandermonde v).det := by
    rw [show (Matrix.of fun i j : Fin N ↦
        w (x i) * Complex.exp (Complex.I * (j.val : ℂ) * (x i : ℂ))) =
        Matrix.of fun i j : Fin N ↦ w (x i) * Matrix.vandermonde v i j by
      ext i j; simp only [Matrix.of_apply, Matrix.vandermonde_apply, v, ← Complex.exp_natCast_mul]
      congr 2; ring]
    exact Matrix.det_mul_column (fun i ↦ w (x i)) (Matrix.vandermonde v)
  have h2 : (Matrix.of fun i j : Fin N ↦
        Complex.exp (-Complex.I * (j.val : ℂ) * (x i : ℂ))).det =
      starRingEnd ℂ (Matrix.vandermonde v).det := by
    rw [RingHom.map_det]; congr 1; ext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.vandermonde_apply, v, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_natCast_mul, map_natCast]; congr 1; ring
  rw [h1, h2, mul_assoc]; congr 1
  rw [Matrix.det_vandermonde, map_prod]
  simp only [map_prod, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show Finset.Ioi i = Finset.univ.filter (i < ·) by ext j; simp]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_sub_rev]

private lemma integrable_weight_mul_exp_pair {μ : Measure ℝ} {w : ℝ → ℂ} (hw : Integrable w μ)
    {N : ℕ} (j k : Fin N) :
    Integrable (fun t : ℝ ↦ (w t * Complex.exp (Complex.I * (j.val : ℂ) * (t : ℂ))) *
      Complex.exp (-Complex.I * (k.val : ℂ) * (t : ℂ))) μ := by
  have hm : Integrable (fun t : ℝ ↦
      w t * Complex.exp (Complex.I * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) * (t : ℂ))) μ := by
    refine hw.norm.mono' (hw.aestronglyMeasurable.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, show Complex.I * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) * (t : ℂ) =
        ↑((((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * t) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  refine hm.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [mul_assoc (w t), ← Complex.exp_add]; congr 2; push_cast; ring

/-- Integrability of the weighted squared unit-circle Vandermonde integrand under
`Measure.pi (fun _ ↦ μ)` whenever the 1D complex weight `w` is `μ`-integrable. -/
theorem integrable_vandermonde_unitCircle_mul {μ : Measure ℝ} [SigmaFinite μ] {N : ℕ}
    {w : ℝ → ℂ} (hw : Integrable w μ) :
    Integrable (fun x : Fin N → ℝ ↦ (∏ i : Fin N, w (x i)) *
      ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
        ‖Complex.exp (Complex.I * (x i : ℂ)) -
          Complex.exp (Complex.I * (x j : ℂ))‖ ^ 2 : ℝ) : ℂ))
      (Measure.pi fun _ : Fin N ↦ μ) :=
  (integrable_det_mul_det_measure_complex (integrable_weight_mul_exp_pair hw)).congr
    (Filter.Eventually.of_forall fun x ↦ det_unitCircle_vandermonde_mul_conj w x)

/-- Unit-circle Vandermonde specialization of the complex Andréief identity:
`(N!)⁻¹ ∫ (∏ w(x_i)) (∏_{i < j} ‖e^{i x_i} - e^{i x_j}‖^2) = det [∫ w(t) e^{i (j - k) t} dμ(t)]`. -/
theorem andreief_vandermonde_unitCircle {μ : Measure ℝ} [SigmaFinite μ] {N : ℕ}
    {w : ℝ → ℂ} (hw : Integrable w μ) :
    (N.factorial : ℂ)⁻¹ * ∫ x : Fin N → ℝ, (∏ i : Fin N, w (x i)) *
        ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
          ‖Complex.exp (Complex.I * (x i : ℂ)) -
            Complex.exp (Complex.I * (x j : ℂ))‖ ^ 2 : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Fin N ↦ μ) =
      (Matrix.of fun j k : Fin N ↦
        ∫ t, w t * Complex.exp
          (Complex.I * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) * (t : ℂ)) ∂μ).det := by
  rw [show (fun x : Fin N → ℝ ↦ (∏ i : Fin N, w (x i)) *
        ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
          ‖Complex.exp (Complex.I * (x i : ℂ)) -
            Complex.exp (Complex.I * (x j : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
      fun x ↦ (Matrix.of fun i j : Fin N ↦
        w (x i) * Complex.exp (Complex.I * (j.val : ℂ) * (x i : ℂ))).det *
        (Matrix.of fun i j : Fin N ↦
          Complex.exp (-Complex.I * (j.val : ℂ) * (x i : ℂ))).det from
      funext fun x ↦ (det_unitCircle_vandermonde_mul_conj w x).symm,
    andreief_integral_eq_det_measure_complex (integrable_weight_mul_exp_pair hw)]
  congr 1; ext j k; simp only [Matrix.of_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [mul_assoc (w t), ← Complex.exp_add]; congr 2; push_cast; ring

/-! ### Part 2: Pure algebraic Pochhammer and reciprocal-Gamma determinants -/

section PochhammerDet

variable {R : Type*} [CommRing R]

/-- The `N × N` polynomial Morris--Pochhammer matrix over any commutative ring `R`, with `(j, k)`
entry `∏_{t < k} (A + j - 1 - t) · ∏_{t < N - 1 - k} (B - j + k + t)`. -/
def morrisPolyMatrix (N : ℕ) (A B : R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun j k ↦ (∏ t ∈ Finset.range k.val, (A + (j.val : R) - 1 - (t : R))) *
    (∏ t ∈ Finset.range (N - 1 - k.val), (B - (j.val : R) + (k.val : R) + (t : R)))

theorem morrisPolyMatrix_def (N : ℕ) (A B : R) :
    morrisPolyMatrix N A B = Matrix.of fun j k ↦
      (∏ t ∈ Finset.range k.val, (A + (j.val : R) - 1 - (t : R))) *
      (∏ t ∈ Finset.range (N - 1 - k.val), (B - (j.val : R) + (k.val : R) + (t : R))) := by rfl

@[simp, grind =]
theorem morrisPolyMatrix_apply (N : ℕ) (A B : R) (j k : Fin N) :
    morrisPolyMatrix N A B j k =
      (∏ t ∈ Finset.range k.val, (A + (j.val : R) - 1 - (t : R))) *
      (∏ t ∈ Finset.range (N - 1 - k.val), (B - (j.val : R) + (k.val : R) + (t : R))) := by rfl

private def fwdDiff (p : R[X]) : R[X] := p.comp (Polynomial.X + 1) - p

private lemma fwdDiff_iterate_eval_zero (n : ℕ) (p : R[X]) :
    ((fwdDiff^[n] p).eval 0) =
      ∑ r ∈ Finset.range (n + 1), (-1 : R) ^ (n - r) * (n.choose r : R) * p.eval (r : R) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (fwdDiff p)]
    simp_rw [show ∀ x, (fwdDiff p).eval x = p.eval (x + 1) - p.eval x from
      fun x ↦ by simp [fwdDiff, Polynomial.eval_comp], mul_sub, Finset.sum_sub_distrib]
    let f1 : ℕ → R := fun r ↦ (-1 : R) ^ (n - r) * (n.choose r : R) * p.eval ((r : R) + 1)
    let f2 : ℕ → R := fun r ↦ (-1 : R) ^ (n - r) * (n.choose r : R) * p.eval (r : R)
    let f3 : ℕ → R := fun r ↦ (-1 : R) ^ (n + 1 - r) * ((n + 1).choose r : R) * p.eval (r : R)
    change (∑ r ∈ Finset.range (n + 1), f1 r) - (∑ r ∈ Finset.range (n + 1), f2 r) =
      ∑ r ∈ Finset.range (n + 2), f3 r
    rw [Finset.sum_range_succ f1, Finset.sum_range_succ' f2, Finset.sum_range_succ f3,
      Finset.sum_range_succ' f3]
    simp only [f1, f2, f3, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_zero, Nat.choose_zero_right, mul_one, Nat.cast_zero, Nat.cast_add]
    have hmid :
        (∑ r ∈ Finset.range n, (-1 : R) ^ (n - r) * (n.choose r : R) * p.eval ((r : R) + 1)) -
        (∑ r ∈ Finset.range n,
          (-1 : R) ^ (n - (r + 1)) * (n.choose (r + 1) : R) * p.eval ((r : R) + 1)) =
        ∑ r ∈ Finset.range n,
          (-1 : R) ^ (n + 1 - (r + 1)) * ((n + 1).choose (r + 1) : R) * p.eval ((r : R) + 1) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrn : r < n := Finset.mem_range.mp hr
      rw [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add,
        show (-1 : R) ^ (n - r) = -((-1 : R) ^ (n - (r + 1))) by
          rw [show n - r = (n - (r + 1)) + 1 by omega, pow_succ]; ring]; ring
    rw [show (-1 : R) ^ (n + 1) = -((-1 : R) ^ n) by rw [pow_succ]; ring, ← hmid]; ring

private lemma fwdDiff_natDegree_le {n : ℕ} {p : R[X]} (hp : p.natDegree ≤ n + 1) :
    (fwdDiff p).natDegree ≤ n ∧ (fwdDiff p).coeff n = ((n + 1 : ℕ) : R) * p.coeff (n + 1) := by
  have hX (d : ℕ) : fwdDiff ((Polynomial.X : R[X]) ^ d) =
      ∑ k ∈ Finset.range d, Polynomial.C (d.choose k : R) * Polynomial.X ^ k := by
    rw [fwdDiff, Polynomial.X_pow_comp, add_pow, Finset.sum_range_succ]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm, Polynomial.C_eq_natCast]
  have hlin : ∀ s : Finset ℕ, ∀ f : ℕ → R[X], fwdDiff (∑ d ∈ s, f d) = ∑ d ∈ s, fwdDiff (f d) := by
    intro s f; classical
    refine Finset.induction_on s (by simp [fwdDiff]) fun a s ha ih ↦ by
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [fwdDiff, Polynomial.add_comp]; ring
  have hfd : fwdDiff p = ∑ d ∈ Finset.range (n + 2), Polynomial.C (p.coeff d) *
      ∑ k ∈ Finset.range d, Polynomial.C (d.choose k : R) * Polynomial.X ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (show p.natDegree < n + 2 by omega)]
    rw [hlin]; exact Finset.sum_congr rfl fun d _ ↦ by
      rw [show fwdDiff (Polynomial.C (p.coeff d) * Polynomial.X ^ d) =
        Polynomial.C (p.coeff d) * fwdDiff (Polynomial.X ^ d) by
          simp only [fwdDiff, Polynomial.mul_comp, Polynomial.C_comp]; ring, hX]
  have hcoeff_in (d : ℕ) :
      (∑ k ∈ Finset.range d, Polynomial.C (d.choose k : R) * Polynomial.X ^ k).coeff n =
        if n < d then (d.choose n : R) else 0 := by
    have hs : (∑ k ∈ Finset.range d, Polynomial.C (d.choose k : R) * Polynomial.X ^ k).coeff n =
        ∑ k ∈ Finset.range d, (Polynomial.C (d.choose k : R) * Polynomial.X ^ k).coeff n :=
      map_sum (Polynomial.lcoeff R n) _ _
    rw [hs]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hnd : n < d
    · rw [Finset.sum_eq_single n (fun _ _ hk ↦ by simp [hk.symm])
        (fun hn ↦ absurd (Finset.mem_range.mpr hnd) hn)]; simp [hnd]
    · simp only [hnd, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have := Finset.mem_range.mp hk; simp [show n ≠ k by omega]
  rw [hfd]; constructor
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦
      (Polynomial.natDegree_C_mul_le _ _).trans <|
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have := Finset.mem_range.mp hd; have := Finset.mem_range.mp hk
    exact ((Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_X_pow_le k)).trans (by omega)
  · have hs : (∑ d ∈ Finset.range (n + 2), Polynomial.C (p.coeff d) *
          ∑ k ∈ Finset.range d, Polynomial.C (d.choose k : R) * Polynomial.X ^ k).coeff n =
        ∑ d ∈ Finset.range (n + 2), (Polynomial.C (p.coeff d) *
          ∑ k ∈ Finset.range d, Polynomial.C (d.choose k : R) * Polynomial.X ^ k).coeff n :=
      map_sum (Polynomial.lcoeff R n) _ _
    rw [hs, Finset.sum_range_succ, Finset.sum_eq_zero fun d hd ↦ by
        have := Finset.mem_range.mp hd
        rw [Polynomial.coeff_C_mul, hcoeff_in, ite_eq_right_iff.mpr (by omega), mul_zero],
      zero_add, Polynomial.coeff_C_mul, hcoeff_in, ite_eq_left_iff.mpr (by omega),
      Nat.choose_succ_self_right]; ring

private lemma finite_diff_poly_eval (n : ℕ) (p : R[X]) (hp : p.natDegree ≤ n) :
    ∑ r ∈ Finset.range (n + 1), (-1 : R) ^ (n - r) * (n.choose r : R) * p.eval (r : R) =
      (n.factorial : R) * p.coeff n := by
  rw [← fwdDiff_iterate_eval_zero]
  induction n generalizing p with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp),
      Polynomial.eval_C, Polynomial.coeff_C_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply]; obtain ⟨hdeg, hcoeff⟩ := fwdDiff_natDegree_le hp
    rw [ih (fwdDiff p) hdeg, hcoeff, Nat.factorial_succ, Nat.cast_mul]; ring

private lemma natDegree_prod_linear_le {ι : Type*} (s : Finset ι) (a b : ι → R) :
    (∏ i ∈ s, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).natDegree ≤ s.card := by
  classical
  refine Finset.induction_on s (by simp) fun i s hi ih ↦ ?_
  rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
  have hlin : (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
  exact Polynomial.natDegree_mul_le.trans (by omega)

private lemma natDegree_prod_X_add_C [Nontrivial R] (s : Finset ℕ) (c : ℕ → R) :
    (∏ t ∈ s, (Polynomial.X + Polynomial.C (c t))).natDegree = s.card := by
  classical
  refine Finset.induction_on s (by simp) fun i s hi ih ↦ ?_
  rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
    (Polynomial.monic_X_add_C (c i)).natDegree_mul
      (Polynomial.monic_prod_of_monic _ _ fun t _ ↦ Polynomial.monic_X_add_C (c t)),
    Polynomial.natDegree_X_add_C, ih, add_comm]

private lemma morrisPolyMatrix_col_add (N : ℕ) (A B : R) (j : Fin (N + 1)) (k : Fin N) :
    morrisPolyMatrix (N + 1) A B j k.castSucc + morrisPolyMatrix (N + 1) A B j k.succ =
      (A + B - 1) * ((∏ t ∈ Finset.range k.val, (A + (j.val : R) - 1 - (t : R))) *
        (∏ t ∈ Finset.range (N - 1 - k.val), (B + 1 - (j.val : R) + (k.val : R) + (t : R)))) := by
  simp only [morrisPolyMatrix_apply, Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel]
  rw [show N - k.val = (N - 1 - k.val) + 1 by omega, show N - (k.val + 1) = N - 1 - k.val by omega,
    Finset.prod_range_succ', Finset.prod_range_succ,
    Finset.prod_congr (s₂ := Finset.range (N - 1 - k.val)) rfl
      (f := fun x ↦ B - (j.val : R) + (k.val : R) + ((x + 1 : ℕ) : R))
      (g := fun t ↦ B + 1 - (j.val : R) + (k.val : R) + (t : R)) (fun _ _ ↦ by push_cast; ring),
    Finset.prod_congr (s₂ := Finset.range (N - 1 - k.val)) rfl
      (f := fun x ↦ B - (j.val : R) + ((k.val + 1 : ℕ) : R) + (x : R))
      (g := fun t ↦ B + 1 - (j.val : R) + (k.val : R) + (t : R)) (fun _ _ ↦ by push_cast; ring)]
  simp only [Nat.cast_zero, add_zero]; ring

/-- Closed-form determinant of `morrisPolyMatrix N A B` over any commutative ring `R`:
`det Q^{(N)}(A, B) = ∏_{j < N} j! · ∏_{t < j} (A + B - 1 + t)`. -/
theorem det_morrisPolyMatrix (N : ℕ) (A B : R) :
    (morrisPolyMatrix N A B).det =
      ∏ j ∈ Finset.range N, ((j.factorial : R) * ∏ t ∈ Finset.range j, (A + B - 1 + (t : R))) := by
  nontriviality R
  induction N generalizing A B with
  | zero => simp
  | succ N ih =>
    classical
    let Q := morrisPolyMatrix (N + 1) A B
    let Lcol : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
      Matrix.of fun m k ↦ if m = k then 1 else if m.val = k.val + 1 then 1 else 0
    let Lrow : Matrix (Fin (N + 1)) (Fin (N + 1)) R := Matrix.of fun i r ↦
      if i = Fin.last N then (-1 : R) ^ (N - r.val) * (N.choose r.val : R) else if i =
        r then 1 else 0
    have hLcol_det : Lcol.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular Lcol fun i j
          (hij : OrderDual.toDual j < OrderDual.toDual i) ↦ by
        have hlt : i < j := hij; simp [Lcol, ne_of_lt hlt, show i.val ≠ j.val + 1 by omega]]
      exact Finset.prod_eq_one fun i _ ↦ by simp [Lcol]
    have hLrow_det : Lrow.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular Lrow fun i j
          (hij : OrderDual.toDual j < OrderDual.toDual i) ↦ by
        have hlt : i < j := hij
        simp [Lrow, ne_of_lt hlt, ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last j))]]
      exact Finset.prod_eq_one fun i _ ↦ by by_cases hi : i = Fin.last N <;> simp [Lrow, hi]
    let M := Lrow * (Q * Lcol)
    have hQL_lt (j : Fin (N + 1)) (k : Fin N) : (Q * Lcol) j k.castSucc =
        (A + B - 1) * ((∏ t ∈ Finset.range k.val, (A + (j.val : R) - 1 - (t : R))) *
          (∏ t ∈ Finset.range (N - 1 - k.val), (B + 1 - (j.val : R) + (k.val : R) + (t : R)))) := by
      rw [← morrisPolyMatrix_col_add N A B j k, Matrix.mul_apply]
      have hne : k.castSucc ≠ k.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
      rw [Finset.sum_eq_add k.castSucc k.succ hne (fun m _ ⟨h1, h2⟩ ↦ by
          simp only [Lcol, Matrix.of_apply, h1, ↓reduceIte, Fin.val_castSucc,
            show m.val ≠ k.val + 1 from fun heq ↦ h2 (Fin.ext heq), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Lcol, Matrix.of_apply, ↓reduceIte, hne.symm, Fin.val_succ, Fin.val_castSucc,
        mul_one, Q]
    have hQL_last (j : Fin (N + 1)) :
        (Q * Lcol) j (Fin.last N) = ∏ t ∈ Finset.range N, (A + (j.val : R) - 1 - (t : R)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last N) (fun m _ hm ↦ by
          simp only [Lcol, Matrix.of_apply, hm, ↓reduceIte, Fin.val_last,
            show m.val ≠ N + 1 by omega, mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [Lcol, Q, morrisPolyMatrix_apply]
    have hM_top (i k : Fin N) :
        M i.castSucc k.castSucc = (A + B - 1) * morrisPolyMatrix N A (B + 1) i k := by
      rw [show M i.castSucc k.castSucc =
          ∑ r : Fin (N + 1), Lrow i.castSucc r * (Q * Lcol) r k.castSucc from Matrix.mul_apply,
        Finset.sum_eq_single i.castSucc
          (fun r _ hr ↦ by simp [Lrow, Fin.castSucc_ne_last i, hr.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Lrow, Matrix.of_apply, Fin.castSucc_ne_last i, ↓reduceIte, one_mul, hQL_lt,
        Fin.val_castSucc, morrisPolyMatrix_apply]
    have hM_bot_lt (k : Fin N) : M (Fin.last N) k.castSucc = 0 := by
      change ∑ r : Fin (N + 1), Lrow (Fin.last N) r * (Q * Lcol) r k.castSucc = 0
      simp only [Lrow, Matrix.of_apply, ↓reduceIte, hQL_lt]
      let p : R[X] :=
        (∏ t ∈ Finset.range k.val, (Polynomial.C (1 : R) * Polynomial.X +
          Polynomial.C (A - 1 - t))) *
        (∏ t ∈ Finset.range (N - 1 - k.val),
          (Polynomial.C (-1 : R) * Polynomial.X + Polynomial.C (B + 1 + k.val + t)))
      have hp_eval (r : ℕ) : p.eval (r : R) =
          (∏ t ∈ Finset.range k.val, (A + (r : R) - 1 - (t : R))) *
          (∏ t ∈ Finset.range (N - 1 - k.val), (B + 1 - (r : R) + (k.val : R) + (t : R))) := by
        simp only [p, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, one_mul, neg_mul]
        congr 1 <;> exact Finset.prod_congr rfl fun _ _ ↦ by ring
      have hp_deg : p.natDegree ≤ N - 1 := by
        have h1 := natDegree_prod_linear_le (Finset.range k.val) (fun _ ↦ (1 : R)) (fun t ↦ A - 1 -
          t)
        have h2 := natDegree_prod_linear_le (Finset.range (N - 1 - k.val))
          (fun _ ↦ (-1 : R)) (fun t ↦ B + 1 + k.val + t)
        simp only [Finset.card_range] at h1 h2; exact Polynomial.natDegree_mul_le.trans (by omega)
      simp_rw [← hp_eval]
      rw [show ∑ r : Fin (N + 1), (-1 : R) ^ (N - r.val) * (N.choose r.val : R) *
            ((A + B - 1) * p.eval (r.val : R)) = (A + B - 1) * ∑ r ∈ Finset.range (N + 1),
            (-1 : R) ^ (N - r) * (N.choose r : R) * p.eval (r : R) by
          rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        finite_diff_poly_eval N p (hp_deg.trans (Nat.sub_le N 1)),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt hp_deg (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le k.val) k.isLt) one_pos)),
        mul_zero, mul_zero]
    have hM_bot_last : M (Fin.last N) (Fin.last N) = (N.factorial : R) := by
      change ∑ r : Fin (N + 1), Lrow (Fin.last N) r * (Q * Lcol) r (Fin.last N) = _
      simp only [Lrow, Matrix.of_apply, ↓reduceIte, hQL_last]
      let p : R[X] := ∏ t ∈ Finset.range N, (Polynomial.X + Polynomial.C (A - 1 - (t : R)))
      have hp_eval (r : ℕ) : p.eval (r : R) = ∏ t ∈ Finset.range N, (A + (r : R) - 1 - (t : R)) :=
        by simp only [p, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
      have hp_deg : p.natDegree = N := by
        simpa only [Finset.card_range] using
          natDegree_prod_X_add_C (Finset.range N) (fun t ↦ A - 1 - (t : R))
      have hp_coeff : p.coeff N = 1 := by
        rw [← hp_deg]; exact (Polynomial.monic_prod_of_monic (Finset.range N)
          (fun t ↦ Polynomial.X + Polynomial.C (A - 1 - (t : R)))
          fun t _ ↦ Polynomial.monic_X_add_C (A - 1 - (t : R))).leadingCoeff
      simp_rw [← hp_eval]
      rw [Fin.sum_univ_eq_sum_range
          (fun r ↦ (-1 : R) ^ (N - r) * (N.choose r : R) * p.eval (r : R)),
        finite_diff_poly_eval N p hp_deg.le, hp_coeff, mul_one]
    have hM_det : Q.det =
        (N.factorial : R) * (A + B - 1) ^ N * (morrisPolyMatrix N A (B + 1)).det := by
      rw [show Q.det = M.det by simp [M, Matrix.det_mul, hLrow_det, hLcol_det],
        Matrix.det_succ_row M (Fin.last N), Fin.sum_univ_castSucc,
        Finset.sum_eq_zero (fun k _ ↦ by simp [hM_bot_lt k]), zero_add, hM_bot_last,
        show (-1 : R) ^ ((Fin.last N : Fin (N + 1)).val + (Fin.last N : Fin (N + 1)).val) = 1 by
          rw [← two_mul, pow_mul]; norm_num, one_mul,
        show M.submatrix (Fin.last N).succAbove (Fin.last N).succAbove =
          (A + B - 1) • morrisPolyMatrix N A (B + 1) by
            ext i k; simp [Fin.succAbove_last, hM_top i k],
        Matrix.det_smul, Fintype.card_fin]; ring
    rw [show (morrisPolyMatrix (N + 1) A B).det = Q.det from rfl, hM_det, ih A (B + 1),
      Finset.prod_mul_distrib]
    have hshift : ∏ k ∈ Finset.range N, ∏ t ∈ Finset.range (k + 1), (A + B - 1 + (t : R)) =
        ∏ k ∈ Finset.range N,
          ((A + B - 1) * ∏ t ∈ Finset.range k, (A + (B + 1) - 1 + (t : R))) :=
      Finset.prod_congr rfl fun k _ ↦ by
        rw [Finset.prod_range_succ']; simp only [Nat.cast_zero, add_zero]
        rw [mul_comm]; congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
    rw [Finset.prod_mul_distrib, Finset.prod_range_succ (fun j ↦ (j.factorial : R)),
      Finset.prod_range_succ' (fun j ↦ ∏ t ∈ Finset.range j, (A + B - 1 + (t : R))),
      Finset.range_zero, Finset.prod_empty, mul_one, hshift,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]; ring

end PochhammerDet

private lemma inv_Gamma_eq_prod_mul_inv_Gamma_add (z : ℂ) (m : ℕ) :
    (Complex.Gamma z)⁻¹ = (∏ t ∈ Finset.range m, (z + (t : ℂ))) * (Complex.Gamma (z + m))⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, Finset.prod_range_succ, mul_assoc,
      show (z + (m : ℂ)) * (Complex.Gamma (z + ((m + 1 : ℕ) : ℂ)))⁻¹ =
        (Complex.Gamma (z + (m : ℂ)))⁻¹ by
        rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z + m)]
        congr 3; push_cast; ring]

private lemma prod_range_reflect {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ t ∈ Finset.range n, f (n - 1 - t) = ∏ t ∈ Finset.range n, f t :=
  Finset.prod_bij (fun t _ ↦ n - 1 - t)
    (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
    (fun t₁ ht₁ t₂ ht₂ h ↦ by
      have := Finset.mem_range.mp ht₁; have := Finset.mem_range.mp ht₂; omega)
    (fun t ht ↦ ⟨n - 1 - t, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega),
      by have := Finset.mem_range.mp ht; omega⟩) (fun _ _ ↦ rfl)

/-- Unconditional algebraic **reciprocal-Gamma determinant identity** `D_N(A, B)` valid for all
`N : ℕ` and all `A, B : ℂ` (including Gamma poles). -/
theorem det_inv_Gamma_mul_inv_Gamma (N : ℕ) (A B : ℂ) :
    (Matrix.of fun j k : Fin N ↦
        (Complex.Gamma (A + (j.val : ℂ) - (k.val : ℂ)))⁻¹ *
        (Complex.Gamma (B - (j.val : ℂ) + (k.val : ℂ)))⁻¹).det =
      ∏ j ∈ Finset.range N,
        ((j.factorial : ℂ) * (∏ t ∈ Finset.range j, (A + B - 1 + (t : ℂ))) *
          (Complex.Gamma (A + (j : ℂ)))⁻¹ * (Complex.Gamma (B + (j : ℂ)))⁻¹) := by
  have hentry (j k : Fin N) :
      (Complex.Gamma (A + (j.val : ℂ) - (k.val : ℂ)))⁻¹ *
          (Complex.Gamma (B - (j.val : ℂ) + (k.val : ℂ)))⁻¹ =
        ((Complex.Gamma (A + (j.val : ℂ)))⁻¹ *
          (Complex.Gamma (B + ((N - 1 - j.val : ℕ) : ℂ)))⁻¹) * morrisPolyMatrix N A B j k := by
    have hA : (Complex.Gamma (A + (j.val : ℂ) - (k.val : ℂ)))⁻¹ =
        (∏ t ∈ Finset.range k.val, (A + (j.val : ℂ) - 1 - (t : ℂ))) *
          (Complex.Gamma (A + (j.val : ℂ)))⁻¹ := by
      rw [inv_Gamma_eq_prod_mul_inv_Gamma_add (A + (j.val : ℂ) - (k.val : ℂ)) k.val,
        show A + (j.val : ℂ) - (k.val : ℂ) + (k.val : ℂ) = A + (j.val : ℂ) by ring,
        ← prod_range_reflect k.val (fun t ↦ A + (j.val : ℂ) - (k.val : ℂ) + (t : ℂ))]
      congr 1; refine Finset.prod_congr rfl fun t ht ↦ ?_; have := Finset.mem_range.mp ht
      rw [show ((k.val - 1 - t : ℕ) : ℂ) = (k.val : ℂ) - 1 - (t : ℂ) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]]; ring
    have hB : (Complex.Gamma (B - (j.val : ℂ) + (k.val : ℂ)))⁻¹ =
        (∏ t ∈ Finset.range (N - 1 - k.val), (B - (j.val : ℂ) + (k.val : ℂ) + (t : ℂ))) *
          (Complex.Gamma (B + ((N - 1 - j.val : ℕ) : ℂ)))⁻¹ := by
      rw [inv_Gamma_eq_prod_mul_inv_Gamma_add (B - (j.val : ℂ) + (k.val : ℂ)) (N - 1 - k.val)]
      congr 3; have h1N : 1 ≤ N := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le k.val) k.isLt)
      simp only [Nat.cast_sub (Nat.le_sub_one_of_lt k.isLt),
        Nat.cast_sub (Nat.le_sub_one_of_lt j.isLt), Nat.cast_sub h1N, Nat.cast_one]; ring
    rw [hA, hB, morrisPolyMatrix_apply]; ring
  rw [show (Matrix.of fun j k : Fin N ↦
        (Complex.Gamma (A + (j.val : ℂ) - (k.val : ℂ)))⁻¹ *
        (Complex.Gamma (B - (j.val : ℂ) + (k.val : ℂ)))⁻¹) =
      Matrix.of fun j k : Fin N ↦
        ((Complex.Gamma (A + (j.val : ℂ)))⁻¹ *
          (Complex.Gamma (B + ((N - 1 - j.val : ℕ) : ℂ)))⁻¹) *
        morrisPolyMatrix N A B j k by ext j k; exact hentry j k,
    Matrix.det_mul_column, det_morrisPolyMatrix, Fin.prod_univ_eq_prod_range
      (fun j ↦ (Complex.Gamma (A + (j : ℂ)))⁻¹ * (Complex.Gamma (B + ((N - 1 - j : ℕ) : ℂ)))⁻¹),
    Finset.prod_mul_distrib, prod_range_reflect N (fun j ↦ (Complex.Gamma (B + (j : ℂ)))⁻¹)]
  simp only [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-! ### Part 3: 1D circular power Fourier integral via direct FTC -/

/-- The `m`-th Fourier coefficient `(2π)⁻¹ ∫_{-π}^{π} (2 cos (t / 2)) ^ s · exp (i m t) dt`. -/
def circularPowerFourierIntegral (s : ℂ) (m : ℤ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
    ((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))

theorem circularPowerFourierIntegral_def (s : ℂ) (m : ℤ) :
    circularPowerFourierIntegral s m = (2 * Real.pi : ℂ)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
      ((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) := by rfl

private lemma sin_sq_half_hasDerivAt (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (Real.sin (x / 2)) ^ 2) (Real.sin (t / 2) * Real.cos (t / 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.sin (x / 2)) (Real.cos (t / 2) * (1 / 2)) t := by
    convert ((hasDerivAt_id' t).div_const 2).sin using 1
  convert h1.pow 2 using 1; ring

private lemma sin_sq_half_injOn : InjOn (fun t : ℝ ↦ (Real.sin (t / 2)) ^ 2) (Ioo 0 Real.pi) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have h1 := Real.sin_pos_of_pos_of_lt_pi (half_pos ht₁.1) (by linarith [ht₁.2, Real.pi_pos])
  have h2 := Real.sin_pos_of_pos_of_lt_pi (half_pos ht₂.1) (by linarith [ht₂.2, Real.pi_pos])
  have hsin : Real.sin (t₁ / 2) = Real.sin (t₂ / 2) := by
    have : Real.sin (t₁ / 2) ^ 2 = Real.sin (t₂ / 2) ^ 2 := heq; nlinarith
  linarith [Real.strictMonoOn_sin.injOn ⟨by linarith [ht₁.1, Real.pi_pos], by linarith [ht₁.2]⟩
    ⟨by linarith [ht₂.1, Real.pi_pos], by linarith [ht₂.2]⟩ hsin]

private lemma sin_sq_half_image_Ioo :
    (fun t : ℝ ↦ (Real.sin (t / 2)) ^ 2) '' Ioo 0 Real.pi = Ioo 0 1 := by
  ext x; constructor
  · rintro ⟨t, ht, rfl⟩
    have hpos := Real.sin_pos_of_pos_of_lt_pi (half_pos ht.1) (by linarith [ht.2, Real.pi_pos])
    have hlt1 : Real.sin (t / 2) < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.strictMonoOn_sin ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [ht.2])
    exact ⟨sq_pos_of_pos hpos, by nlinarith⟩
  · intro hx
    refine ⟨2 * Real.arcsin (Real.sqrt x),
      ⟨by linarith [Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hx.1)],
       by linarith [Real.arcsin_lt_pi_div_two.mpr ((Real.sqrt_lt' one_pos).mpr
         (by simpa using hx.2))]⟩, ?_⟩
    dsimp only; rw [mul_div_cancel_left₀ _ two_ne_zero,
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg x]) (Real.sqrt_le_one.mpr hx.2.le),
      Real.sq_sqrt hx.1.le]

private lemma beta_change_of_var_integrand (s : ℂ) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    |Real.sin (t / 2) * Real.cos (t / 2)| •
        ((((Real.sin (t / 2)) ^ 2 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) *
          (1 - (((Real.sin (t / 2)) ^ 2 : ℝ) : ℂ)) ^ (((s + 1) / 2 : ℂ) - 1)) =
      (Real.cos (t / 2) : ℂ) ^ s := by
  have hsq {u : ℝ} (hu : 0 < u) (z : ℂ) : ((u ^ 2 : ℝ) : ℂ) ^ z = (u : ℂ) ^ (2 * z) := by
    rw [sq, Complex.ofReal_mul, Complex.ofReal_mul_cpow hu.le,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne'), two_mul]
  have hsin := Real.sin_pos_of_pos_of_lt_pi (half_pos ht.1) (by linarith [ht.2, Real.pi_pos])
  have hcos : 0 < Real.cos (t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
  have h1sub : (1 : ℂ) - (((Real.sin (t / 2)) ^ 2 : ℝ) : ℂ) =
      (((Real.cos (t / 2)) ^ 2 : ℝ) : ℂ) := by norm_cast; linarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [abs_of_pos (mul_pos hsin hcos), Complex.real_smul, Complex.ofReal_mul, h1sub, hsq hsin,
    hsq hcos, show (2 : ℂ) * ((1 / 2 : ℂ) - 1) = -1 by ring,
    show (2 : ℂ) * (((s + 1) / 2 : ℂ) - 1) = s - 1 by ring, Complex.cpow_neg_one,
    show (Real.sin (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ) *
        ((Real.sin (t / 2) : ℂ)⁻¹ * (Real.cos (t / 2) : ℂ) ^ (s - 1)) =
      ((Real.sin (t / 2) : ℂ) * (Real.sin (t / 2) : ℂ)⁻¹) *
        ((Real.cos (t / 2) : ℂ) ^ (1 : ℂ) * (Real.cos (t / 2) : ℂ) ^ (s - 1)) by
        rw [Complex.cpow_one]; ring,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hsin.ne'), one_mul,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hcos.ne'), add_sub_cancel]

private lemma integrable_two_cos_half_cpow {s : ℂ} (hs : -1 < s.re) :
    IntervalIntegrable (fun t : ℝ ↦ ((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s)
      volume (-Real.pi) Real.pi := by
  have hv : 0 < ((s + 1) / 2).re := by simp [Complex.div_ofNat_re]; linarith
  have hcos_int : IntegrableOn (fun t : ℝ ↦ (Real.cos (t / 2) : ℂ) ^ s) (Ioo 0 Real.pi) volume := by
    have hbeta : IntegrableOn (fun x : ℝ ↦
        (x : ℂ) ^ ((1 / 2 : ℂ) - 1) * (1 - (x : ℂ)) ^ (((s + 1) / 2 : ℂ) - 1)) (Ioo 0 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (Complex.betaIntegral_convergent (by norm_num) hv)).mono_set Ioo_subset_Ioc_self
    rw [← sin_sq_half_image_Ioo,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (fun t _ ↦ (sin_sq_half_hasDerivAt t).hasDerivWithinAt) sin_sq_half_injOn] at hbeta
    exact hbeta.congr_fun (fun t ht ↦ beta_change_of_var_integrand s ht) measurableSet_Ioo
  have hpos : IntervalIntegrable (fun t : ℝ ↦ ((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s)
      volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le,
      IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine integrableOn_congr_fun (fun t _ ↦ ?_) measurableSet_Ioo |>.mpr
      (hcos_int.const_mul ((2 : ℂ) ^ s))
    rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow zero_le_two, Complex.ofReal_ofNat]
  have hneg : IntervalIntegrable (fun t : ℝ ↦ ((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s)
      volume (-Real.pi) 0 := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ ((2 * Real.cos (-t / 2) : ℝ) : ℂ) ^ s)
        volume (-Real.pi) 0 := by
      simpa only [neg_zero] using (IntervalIntegrable.iff_comp_neg
        (f := fun t : ℝ ↦ ((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s)
        (a := Real.pi) (b := 0)).mp hpos.symm
    exact h1.congr fun t _ ↦ by simp only [neg_div, Real.cos_neg]
  exact hneg.trans hpos

/-- For `-1 < s.re` and every `m : ℤ`, `(2 cos (t / 2)) ^ s · exp (i m t)` is interval integrable
on `[-π, π]`. -/
theorem integrable_circularPower_mul_exp {s : ℂ} (hs : -1 < s.re) (m : ℤ) :
    IntervalIntegrable (fun t : ℝ ↦ ((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s *
        Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) volume (-Real.pi) Real.pi :=
  (integrable_two_cos_half_cpow hs).mul_continuousOn
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn

/-- Zero-mode evaluation of `circularPowerFourierIntegral`: for `-1 < s.re`,
`(2π)⁻¹ ∫_{-π}^{π} (2 cos (t / 2)) ^ s dt = Γ(s + 1) · (Γ(s / 2 + 1))⁻¹ ^ 2`. -/
theorem circularPowerFourierIntegral_zero {s : ℂ} (hs : -1 < s.re) :
    circularPowerFourierIntegral s 0 =
      Complex.Gamma (s + 1) * ((Complex.Gamma (s / 2 + 1))⁻¹) ^ 2 := by
  have hint := integrable_two_cos_half_cpow hs
  have h0mem : (0 : ℝ) ∈ Set.uIcc (-Real.pi) Real.pi :=
    Set.mem_uIcc.mpr (Or.inl ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩)
  have heven : ∫ t in (-Real.pi)..0, ((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s =
      ∫ t in (0 : ℝ)..Real.pi, ((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s := by
    have h := intervalIntegral.integral_comp_neg
      (fun t : ℝ ↦ ((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s) (a := -Real.pi) (b := 0)
    simp only [neg_neg, neg_zero] at h
    rw [← h]; exact intervalIntegral.integral_congr fun t _ ↦ by rw [neg_div, Real.cos_neg]
  have hhalf : ∫ t in (0 : ℝ)..Real.pi, ((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s =
      (2 : ℂ) ^ s * Complex.betaIntegral (1 / 2) ((s + 1) / 2) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← sin_sq_half_image_Ioo,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun t _ ↦ (sin_sq_half_hasDerivAt t).hasDerivWithinAt) sin_sq_half_injOn,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [beta_change_of_var_integrand s ht, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow zero_le_two, Complex.ofReal_ofNat]
  rw [circularPowerFourierIntegral_def]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc_left h0mem))
      (hint.mono_set (Set.uIcc_subset_uIcc_right h0mem)), heven, ← two_mul, hhalf]
  have hv : 0 < ((s + 1) / 2).re := by simp [Complex.div_ofNat_re]; linarith
  have hs2 : 0 < (s / 2 + 1).re := by simp [Complex.div_ofNat_re]; linarith
  rw [Complex.betaIntegral_eq_Gamma_mul_div (1 / 2) ((s + 1) / 2) (by norm_num) hv,
    Complex.Gamma_one_half_eq, show (1 / 2 : ℂ) + (s + 1) / 2 = s / 2 + 1 by ring,
    show (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (√Real.pi : ℂ) by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl]
  have hdup := Complex.Gamma_mul_Gamma_add_half ((s + 1) / 2)
  rw [show (s + 1) / 2 + 1 / 2 = s / 2 + 1 by ring, show 2 * ((s + 1) / 2) = s + 1 by ring,
    show 1 - (s + 1) = -s by ring] at hdup
  set G2 := Complex.Gamma (s / 2 + 1)
  have hG2 : G2 ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs2
  have hnum : (2 : ℂ) ^ s * ((√Real.pi : ℂ) * Complex.Gamma ((s + 1) / 2)) * G2 =
      (Real.pi : ℂ) * Complex.Gamma (s + 1) := by
    have h2 : (2 : ℂ) ^ s * (2 : ℂ) ^ (-s) = 1 := by
      rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
    have hpi : (√Real.pi : ℂ) * (√Real.pi : ℂ) = (Real.pi : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    linear_combination (2 : ℂ) ^ s * (√Real.pi : ℂ) * hdup +
      Complex.Gamma (s + 1) * (Real.pi : ℂ) * h2 +
      Complex.Gamma (s + 1) * (2 : ℂ) ^ s * (2 : ℂ) ^ (-s) * hpi
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hG2]; linear_combination hnum

/-- Direct FTC recurrence for `circularPowerFourierIntegral` (no analytic continuation): for
`-1 < s.re` and every `m : ℤ`, `(s / 2 + 1 + m) · I(s, m + 1) = (s / 2 - m) · I(s, m)`. -/
theorem circularPowerFourierIntegral_add_one {s : ℂ} (hs : -1 < s.re) (m : ℤ) :
    (s / 2 + 1 + (m : ℂ)) * circularPowerFourierIntegral s (m + 1) =
      (s / 2 - (m : ℂ)) * circularPowerFourierIntegral s m := by
  let G : ℝ → ℂ := fun t ↦ ((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ (s + 1) *
    Complex.exp (Complex.I * ((m : ℂ) + 1 / 2) * (t : ℂ))
  let F : ℝ → ℂ := fun t ↦ Complex.I * ((s / 2 + 1 + (m : ℂ)) *
    (((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s *
      Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (t : ℂ))) -
    (s / 2 - (m : ℂ)) * (((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s *
      Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))))
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have hs1_ne : s + 1 ≠ 0 := fun h ↦ by simp [h] at hs1
  have hcont : ContinuousOn G (Icc (-Real.pi) Real.pi) := by
    refine (continuousOn_of_forall_continuousAt fun t ht ↦ ?_).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by
      rw [Complex.ofReal_re]
      linarith [Real.cos_nonneg_of_mem_Icc (⟨by linarith [ht.1], by linarith [ht.2]⟩ :
        t / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))])) hs1).comp
      (Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2)))).continuousAt
  have hderiv : ∀ t ∈ Ioo (-Real.pi) Real.pi, HasDerivAt G (F t) t := fun t ht ↦ by
    have hcos_pos : 0 < 2 * Real.cos (t / 2) := by
      linarith [Real.cos_pos_of_mem_Ioo (⟨by linarith [ht.1], by linarith [ht.2]⟩ :
        t / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))]
    have hbase : HasDerivAt (fun x : ℝ ↦ ((2 * Real.cos (x / 2) : ℝ) : ℂ))
        (-(Real.sin (t / 2) : ℂ)) t := by
      have hr : HasDerivAt (fun x : ℝ ↦ 2 * Real.cos (x / 2)) (-Real.sin (t / 2)) t := by
        convert (((hasDerivAt_id' t).div_const 2).cos).const_mul 2 using 1; ring
      simpa using hr.ofReal_comp
    have hcp : HasDerivAt (fun z : ℂ ↦ z ^ (s + 1))
        ((s + 1) * ((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s) ((2 * Real.cos (t / 2) : ℝ) : ℂ) := by
      simpa only [add_sub_cancel_right, id_eq, mul_one] using
        HasDerivAt.cpow_const (hasDerivAt_id ((2 * Real.cos (t / 2) : ℝ) : ℂ))
          (c := s + 1) (Complex.ofReal_mem_slitPlane.mpr hcos_pos)
    have hl : HasDerivAt (fun x : ℝ ↦ Complex.I * ((m : ℂ) + 1 / 2) * (x : ℂ))
        (Complex.I * ((m : ℂ) + 1 / 2)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * ((m : ℂ) + 1 / 2))
    refine (((hcp.scomp t hbase).congr_deriv (by rw [smul_eq_mul, mul_comm])).mul
      hl.cexp).congr_deriv ?_
    have hcos_exp : ((2 * Real.cos (t / 2) : ℝ) : ℂ) =
        Complex.exp (Complex.I * ((t : ℂ) / 2)) + Complex.exp (-Complex.I * ((t : ℂ) / 2)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
        Complex.ofReal_div, Complex.ofReal_ofNat,
        show (t : ℂ) / 2 * Complex.I = Complex.I * ((t : ℂ) / 2) by ring,
        show -((t : ℂ) / 2) * Complex.I = -Complex.I * ((t : ℂ) / 2) by ring]; ring
    have hsin_exp : -(Real.sin (t / 2) : ℂ) = (Complex.I / 2) *
        (Complex.exp (Complex.I * ((t : ℂ) / 2)) - Complex.exp (-Complex.I * ((t : ℂ) / 2))) := by
      rw [Complex.ofReal_sin, Complex.sin, Complex.ofReal_div, Complex.ofReal_ofNat,
        show (t : ℂ) / 2 * Complex.I = Complex.I * ((t : ℂ) / 2) by ring,
        show -((t : ℂ) / 2) * Complex.I = -Complex.I * ((t : ℂ) / 2) by ring]; ring
    have he1 : Complex.exp (Complex.I * ((m : ℂ) + 1 / 2) * (t : ℂ)) *
        Complex.exp (Complex.I * ((t : ℂ) / 2)) =
        Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (Complex.I * ((m : ℂ) + 1 / 2) * (t : ℂ)) *
        Complex.exp (-Complex.I * ((t : ℂ) / 2)) =
        Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
    dsimp only [Function.comp_def, F]
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hcos_pos.ne'), Complex.cpow_one]
    set c : ℂ := ((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s; rw [hsin_exp, hcos_exp]
    linear_combination c * Complex.I * (s / 2 + 1 + (m : ℂ)) * he1 -
      c * Complex.I * (s / 2 - (m : ℂ)) * he2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi) hcont hderiv
    ((((integrable_circularPower_mul_exp hs (m + 1)).const_mul _).sub
      ((integrable_circularPower_mul_exp hs m).const_mul _)).const_mul Complex.I)
  rw [show G Real.pi = 0 by simp [G, Complex.zero_cpow hs1_ne],
    show G (-Real.pi) = 0 by simp [G, neg_div, Complex.zero_cpow hs1_ne], sub_self] at hftc
  dsimp only [F] at hftc
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((integrable_circularPower_mul_exp hs (m + 1)).const_mul _)
      ((integrable_circularPower_mul_exp hs m).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_eq_zero] at hftc
  have hmul := congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) (hftc.resolve_left Complex.I_ne_zero)
  simp only [mul_zero] at hmul
  rw [circularPowerFourierIntegral_def, circularPowerFourierIntegral_def]; linear_combination hmul

/-- Evenness of `circularPowerFourierIntegral` in the Fourier index `m : ℤ`. -/
theorem circularPowerFourierIntegral_neg (s : ℂ) (m : ℤ) :
    circularPowerFourierIntegral s (-m) = circularPowerFourierIntegral s m := by
  rw [circularPowerFourierIntegral_def, circularPowerFourierIntegral_def]; congr 1
  have h := intervalIntegral.integral_comp_neg (fun t : ℝ ↦ ((2 * Real.cos (t / 2) : ℝ) : ℂ) ^ s *
    Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) (a := -Real.pi) (b := Real.pi)
  simp only [neg_neg] at h
  rw [← h]; exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [neg_div, Real.cos_neg]; congr 2; push_cast; ring

/-- Exact closed-form evaluation of `circularPowerFourierIntegral s m` for `-1 < s.re` and all
`m : ℤ`: `I(s, m) = Γ(s + 1) · (Γ(s / 2 + 1 + m))⁻¹ · (Γ(s / 2 + 1 - m))⁻¹`. -/
theorem circularPowerFourierIntegral_eq {s : ℂ} (hs : -1 < s.re) (m : ℤ) :
    circularPowerFourierIntegral s m =
      Complex.Gamma (s + 1) * (Complex.Gamma (s / 2 + 1 + (m : ℂ)))⁻¹ *
        (Complex.Gamma (s / 2 + 1 - (m : ℂ)))⁻¹ := by
  have hnat (n : ℕ) : circularPowerFourierIntegral s (n : ℤ) =
      Complex.Gamma (s + 1) * (Complex.Gamma (s / 2 + 1 + (n : ℂ)))⁻¹ *
        (Complex.Gamma (s / 2 + 1 - (n : ℂ)))⁻¹ := by
    induction n with
    | zero => simp only [Nat.cast_zero, add_zero, sub_zero]
              rw [circularPowerFourierIntegral_zero hs, sq, mul_assoc]
    | succ n ih =>
      have hne : s / 2 + 1 + (n : ℂ) ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re,
          Complex.zero_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
      apply mul_left_cancel₀ hne; have hrec := circularPowerFourierIntegral_add_one hs (n : ℤ)
      push_cast at hrec ⊢
      rw [hrec, ih, show (Complex.Gamma (s / 2 + 1 - ((n : ℂ) + 1)))⁻¹ =
          (s / 2 - (n : ℂ)) * (Complex.Gamma (s / 2 + 1 - (n : ℂ)))⁻¹ by
          rw [show s / 2 + 1 - ((n : ℂ) + 1) = s / 2 - (n : ℂ) by ring,
            Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s / 2 - (n : ℂ)),
            show s / 2 - (n : ℂ) + 1 = s / 2 + 1 - (n : ℂ) by ring],
        show (Complex.Gamma (s / 2 + 1 + (n : ℂ)))⁻¹ =
          (s / 2 + 1 + (n : ℂ)) * (Complex.Gamma (s / 2 + 1 + ((n : ℂ) + 1)))⁻¹ by
          rw [show s / 2 + 1 + ((n : ℂ) + 1) = (s / 2 + 1 + (n : ℂ)) + 1 by ring,
            ← Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]]; ring
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact hnat n
  · rw [circularPowerFourierIntegral_neg, hnat n]
    simp only [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add, ← sub_eq_add_neg]; ring

/-- Bridge identity on `[-π, π]`: `‖1 + exp (i t)‖ = 2 cos (t / 2)`. -/
theorem norm_one_add_exp_I_mul {t : ℝ} (ht : t ∈ Icc (-Real.pi) Real.pi) :
    ‖(1 : ℂ) + Complex.exp (Complex.I * (t : ℂ))‖ = 2 * Real.cos (t / 2) := by
  have hcos : 0 ≤ Real.cos (t / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfac : (1 : ℂ) + Complex.exp (Complex.I * (t : ℂ)) =
      Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * ((2 * Real.cos (t / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    have h1 : Complex.exp (Complex.I * ((t : ℂ) / 2)) * Complex.exp ((t : ℂ) / 2 * Complex.I) =
        Complex.exp (Complex.I * (t : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (Complex.I * ((t : ℂ) / 2)) *
        Complex.exp (-((t : ℂ) / 2) * Complex.I) = 1 := by
      rw [← Complex.exp_add,
        show Complex.I * ((t : ℂ) / 2) + -((t : ℂ) / 2) * Complex.I = 0 by ring, Complex.exp_zero]
    linear_combination -h1 - h2
  rw [hfac, norm_mul, show Complex.I * ((t / 2 : ℝ) : ℂ) = ((t / 2 : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_of_nonneg (by linarith)]

/-! ### Part 4: Normalized torus measures, circular Morris integral, and binomial variant -/

private lemma integrable_uniform_Ioc_iff {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {f : ℝ → E}
    (hab : a < b) :
    Integrable f ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Ioc a b)) ↔
      IntervalIntegrable f volume a b := by
  rw [integrable_smul_measure (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'),
    intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le, IntegrableOn]

private lemma integral_uniform_Ioc {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℂ) :
    ∫ t, f t ∂((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Ioc a b)) =
      ((b - a : ℝ) : ℂ)⁻¹ * ∫ t in a..b, f t := by
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    intervalIntegral.integral_of_le hab, Complex.real_smul]; push_cast; rfl

/-- Normalized uniform probability measure `(2π)⁻¹ dθ` on `(-π, π]`. -/
def negPiPiProbMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ioc (-Real.pi) Real.pi)

theorem negPiPiProbMeasure_def : negPiPiProbMeasure =
    (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ioc (-Real.pi) Real.pi) := by rfl

/-- Normalized uniform probability measure `(2π)⁻¹ dθ` on `(0, 2π]`. -/
def zeroTwoPiProbMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))

theorem zeroTwoPiProbMeasure_def : zeroTwoPiProbMeasure =
    (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi)) := by rfl

instance isProbabilityMeasure_negPiPiProbMeasure : IsProbabilityMeasure negPiPiProbMeasure := ⟨by
  rw [negPiPiProbMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_neg_eq_add, ← two_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]⟩

instance isProbabilityMeasure_zeroTwoPiProbMeasure :
    IsProbabilityMeasure zeroTwoPiProbMeasure := ⟨by
  rw [zeroTwoPiProbMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]⟩

/-- Integrability against `negPiPiProbMeasure` is equivalent to `IntervalIntegrable` on `[-π, π]`.
-/
theorem integrable_negPiPiProbMeasure_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    Integrable f negPiPiProbMeasure ↔ IntervalIntegrable f volume (-Real.pi) Real.pi := by
  simpa only [negPiPiProbMeasure_def, sub_neg_eq_add, ← two_mul] using
    integrable_uniform_Ioc_iff (f := f) (by linarith [Real.pi_pos] : -Real.pi < Real.pi)

/-- Integrability against `zeroTwoPiProbMeasure` is equivalent to `IntervalIntegrable` on `[0, 2π]`.
-/
theorem integrable_zeroTwoPiProbMeasure_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    Integrable f zeroTwoPiProbMeasure ↔ IntervalIntegrable f volume 0 (2 * Real.pi) := by
  simpa only [zeroTwoPiProbMeasure_def, sub_zero] using
    integrable_uniform_Ioc_iff (f := f) (by positivity : (0 : ℝ) < 2 * Real.pi)

/-- Bochner integral against `negPiPiProbMeasure` equals `(2π)⁻¹ ∫_{-π}^{π} f(t) dt`. -/
theorem integral_negPiPiProbMeasure (f : ℝ → ℂ) :
    ∫ t, f t ∂negPiPiProbMeasure = (2 * Real.pi : ℂ)⁻¹ * ∫ t in (-Real.pi)..Real.pi, f t := by
  simpa only [negPiPiProbMeasure_def, sub_neg_eq_add, ← two_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat] using
    integral_uniform_Ioc (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi) f

/-- Bochner integral against `zeroTwoPiProbMeasure` equals `(2π)⁻¹ ∫_{0}^{2π} f(t) dt`. -/
theorem integral_zeroTwoPiProbMeasure (f : ℝ → ℂ) :
    ∫ t, f t ∂zeroTwoPiProbMeasure = (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
  simpa only [zeroTwoPiProbMeasure_def, sub_zero, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    integral_uniform_Ioc (by positivity : (0 : ℝ) ≤ 2 * Real.pi) f

/-- For any `2π`-periodic function `f`, integrability under `zeroTwoPiProbMeasure` and
`negPiPiProbMeasure` are equivalent. -/
theorem integrable_zeroTwoPiProbMeasure_iff_negPiPiProbMeasure {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Function.Periodic f (2 * Real.pi)) :
    Integrable f zeroTwoPiProbMeasure ↔ Integrable f negPiPiProbMeasure := by
  rw [integrable_zeroTwoPiProbMeasure_iff, integrable_negPiPiProbMeasure_iff]
  simpa only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    hf.intervalIntegrable_iff (t₁ := 0) (t₂ := -Real.pi)

/-- For any `2π`-periodic function `f : ℝ → ℂ`, its integrals against `zeroTwoPiProbMeasure` and
`negPiPiProbMeasure` coincide. -/
theorem integral_zeroTwoPiProbMeasure_eq_negPiPiProbMeasure {f : ℝ → ℂ}
    (hf : Function.Periodic f (2 * Real.pi)) :
    ∫ t, f t ∂zeroTwoPiProbMeasure = ∫ t, f t ∂negPiPiProbMeasure := by
  rw [integral_zeroTwoPiProbMeasure, integral_negPiPiProbMeasure]; congr 1
  simpa only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    hf.intervalIntegral_add_eq 0 (-Real.pi)

private lemma exp_I_mul_two_pi_periodic (m : ℤ) :
    Function.Periodic (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) (2 * Real.pi) :=
  fun t ↦ by
    dsimp only; rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private lemma neg_one_zpow_mul_self (m : ℤ) : ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by
  rw [← zpow_add₀ (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)), ← two_mul, zpow_mul]; norm_num

private lemma exp_I_mul_pi_zpow (m : ℤ) :
    Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ m := by
  rw [show Complex.I * (m : ℂ) * (Real.pi : ℂ) = (m : ℂ) * (Real.pi * Complex.I) by ring,
    Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

private abbrev unitCircleVandSq {N : ℕ} (θ : Fin N → ℝ) : ℂ :=
  ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
    ‖Complex.exp (Complex.I * (θ i : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ)

private lemma andreief_zeroTwoPi_eq_negPiPi {N : ℕ} {w : ℝ → ℂ}
    (hper : Function.Periodic w (2 * Real.pi)) (hw : Integrable w negPiPiProbMeasure) :
    (N.factorial : ℂ)⁻¹ * ∫ θ : Fin N → ℝ, (∏ i, w (θ i)) * unitCircleVandSq θ
        ∂(Measure.pi fun _ : Fin N ↦ zeroTwoPiProbMeasure) =
      (N.factorial : ℂ)⁻¹ * ∫ θ : Fin N → ℝ, (∏ i, w (θ i)) * unitCircleVandSq θ
        ∂(Measure.pi fun _ : Fin N ↦ negPiPiProbMeasure) := by
  rw [andreief_vandermonde_unitCircle
      ((integrable_zeroTwoPiProbMeasure_iff_negPiPiProbMeasure hper).mpr hw),
    andreief_vandermonde_unitCircle hw]
  congr 1; ext j k; simp only [Matrix.of_apply]
  exact integral_zeroTwoPiProbMeasure_eq_negPiPiProbMeasure
    (hper.mul (exp_I_mul_two_pi_periodic ((j.val : ℤ) - (k.val : ℤ))))

private lemma vandermonde_shift_pi_negPiPi {N : ℕ} {w w' : ℝ → ℂ} (c : ℂ)
    (hper : Function.Periodic w (2 * Real.pi)) (hw : Integrable w negPiPiProbMeasure)
    (hw' : Integrable w' negPiPiProbMeasure) (hrel : ∀ t, w' t = c * w (t + Real.pi)) :
    (N.factorial : ℂ)⁻¹ * ∫ θ : Fin N → ℝ, (∏ i, w' (θ i)) * unitCircleVandSq θ
        ∂(Measure.pi fun _ : Fin N ↦ negPiPiProbMeasure) =
      c ^ N * ((N.factorial : ℂ)⁻¹ * ∫ θ : Fin N → ℝ, (∏ i, w (θ i)) * unitCircleVandSq θ
        ∂(Measure.pi fun _ : Fin N ↦ negPiPiProbMeasure)) := by
  rw [andreief_vandermonde_unitCircle hw', andreief_vandermonde_unitCircle hw]
  have hsh (m : ℤ) :
      ∫ t, w (t + Real.pi) * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) ∂negPiPiProbMeasure =
        ((-1 : ℂ) ^ m) *
          ∫ t, w t * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) ∂negPiPiProbMeasure := by
    have hpt (t : ℝ) : w (t + Real.pi) * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
        ((-1 : ℂ) ^ m) *
          (w (t + Real.pi) * Complex.exp (Complex.I * (m : ℂ) * ((t + Real.pi : ℝ) : ℂ))) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_mul_pi_zpow m]
      linear_combination -(w (t + Real.pi) *
        Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) * neg_one_zpow_mul_self m
    simp_rw [hpt, integral_const_mul]; congr 1
    let g : ℝ → ℂ := fun t ↦ w t * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))
    change ∫ t, g (t + Real.pi) ∂negPiPiProbMeasure = ∫ t, g t ∂negPiPiProbMeasure
    rw [integral_negPiPiProbMeasure, intervalIntegral.integral_comp_add_right,
      show -Real.pi + Real.pi = 0 by ring, show Real.pi + Real.pi = 2 * Real.pi by ring,
      ← integral_zeroTwoPiProbMeasure]
    exact integral_zeroTwoPiProbMeasure_eq_negPiPiProbMeasure
      (hper.mul (exp_I_mul_two_pi_periodic m))
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun j k ↦
    ∫ t, w t * Complex.exp (Complex.I * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) * (t : ℂ))
      ∂negPiPiProbMeasure
  have hmat : (Matrix.of fun j k : Fin N ↦
        ∫ t, w' t * Complex.exp (Complex.I * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) * (t : ℂ))
          ∂negPiPiProbMeasure) =
      c • Matrix.of fun j k : Fin N ↦ (-1 : ℂ) ^ j.val *
        ((Matrix.of fun j k : Fin N ↦ (-1 : ℂ) ^ k.val * A j k) j k) := by
    ext j k
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hrel, mul_assoc, integral_const_mul]
    rw [show (∫ a, w (a + Real.pi) *
          Complex.exp (Complex.I * ((((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) * (a : ℂ)))
          ∂negPiPiProbMeasure) = ∫ t, w (t + Real.pi) *
          Complex.exp (Complex.I * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) * (t : ℂ))
          ∂negPiPiProbMeasure by simp_rw [mul_assoc],
      hsh ((j.val : ℤ) - (k.val : ℤ)), zpow_sub₀ (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)),
      div_eq_mul_inv, inv_eq_of_mul_eq_one_right (neg_one_zpow_mul_self _),
      zpow_natCast, zpow_natCast]
    simp only [A, Matrix.of_apply]; ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul_column, Matrix.det_mul_row,
    ← mul_assoc (∏ i, _), ← Finset.prod_mul_distrib,
    Finset.prod_eq_one (fun j _ ↦ by rw [← pow_add, ← two_mul, pow_mul]; norm_num), one_mul]

private lemma periodic_weight_of_exp {f : ℂ → ℂ} (ℓ : ℤ) :
    Function.Periodic (fun t : ℝ ↦
      f (Complex.exp (Complex.I * (t : ℂ))) *
        Complex.exp (-Complex.I * (ℓ : ℂ) * (t : ℂ))) (2 * Real.pi) :=
  fun t ↦ by
    dsimp only
    rw [show Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (t : ℂ)) by
          simpa only [Int.cast_one, mul_one] using exp_I_mul_two_pi_periodic 1 t,
      show Complex.exp (-Complex.I * (ℓ : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (ℓ : ℂ) * (t : ℂ)) by
          simpa only [Int.cast_neg, mul_neg, neg_mul] using exp_I_mul_two_pi_periodic (-ℓ) t]

private lemma shift_pi_weight_of_exp {f : ℂ → ℂ} (ℓ : ℤ) (t : ℝ) :
    f (-Complex.exp (Complex.I * (t : ℂ))) * Complex.exp (-Complex.I * (ℓ : ℂ) * (t : ℂ)) =
      ((-1 : ℂ) ^ ℓ) * (f (Complex.exp (Complex.I * ((t + Real.pi : ℝ) : ℂ))) *
        Complex.exp (-Complex.I * (ℓ : ℂ) * ((t + Real.pi : ℝ) : ℂ))) := by
  have h1 : Complex.exp (Complex.I * ((t + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (t : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I]; ring
  have h2 : Complex.exp (-Complex.I * (ℓ : ℂ) * ((t + Real.pi : ℝ) : ℂ)) =
      ((-1 : ℂ) ^ ℓ) * Complex.exp (-Complex.I * (ℓ : ℂ) * (t : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show -Complex.I * (ℓ : ℂ) * (Real.pi : ℂ) = Complex.I * ((-ℓ : ℤ) : ℂ) * (Real.pi : ℂ) by
        push_cast; ring, exp_I_mul_pi_zpow (-ℓ), zpow_neg,
      inv_eq_of_mul_eq_one_right (neg_one_zpow_mul_self ℓ), mul_comm]
  rw [h1, h2]
  linear_combination -(f (-Complex.exp (Complex.I * (t : ℂ))) *
    Complex.exp (-Complex.I * (ℓ : ℂ) * (t : ℂ))) * neg_one_zpow_mul_self ℓ

private lemma integrable_morris_add_weight_negPiPi {s : ℂ} (hs : -1 < s.re) (ℓ : ℤ) :
    Integrable (fun t : ℝ ↦ ((‖(1 : ℂ) + Complex.exp (Complex.I * (t : ℂ))‖ : ℝ) : ℂ) ^ s *
        Complex.exp (-Complex.I * (ℓ : ℂ) * (t : ℂ))) negPiPiProbMeasure := by
  rw [integrable_negPiPiProbMeasure_iff]
  refine (integrable_circularPower_mul_exp hs (-ℓ)).congr fun t ht ↦ ?_
  rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
  rw [norm_one_add_exp_I_mul (Ioc_subset_Icc_self ht)]; congr 2; push_cast; ring

private lemma integrable_morris_sub_weight_negPiPi {s : ℂ} (hs : -1 < s.re) (ℓ : ℤ) :
    Integrable (fun t : ℝ ↦ ((‖(1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))‖ : ℝ) : ℂ) ^ s *
        Complex.exp (-Complex.I * (ℓ : ℂ) * (t : ℂ))) negPiPiProbMeasure := by
  have h0 := integrable_zeroTwoPiProbMeasure_iff.mp <|
    (integrable_zeroTwoPiProbMeasure_iff_negPiPiProbMeasure
      (periodic_weight_of_exp (f := fun z ↦ ((‖(1 : ℂ) + z‖ : ℝ) : ℂ) ^ s) ℓ)).mpr
      (integrable_morris_add_weight_negPiPi hs ℓ)
  have hsh : Integrable (fun t : ℝ ↦
      ((‖(1 : ℂ) + Complex.exp (Complex.I * ((t + Real.pi : ℝ) : ℂ))‖ : ℝ) : ℂ) ^ s *
        Complex.exp (-Complex.I * (ℓ : ℂ) * ((t + Real.pi : ℝ) : ℂ))) negPiPiProbMeasure := by
    rw [integrable_negPiPiProbMeasure_iff]
    simpa only [show (0 : ℝ) - Real.pi = -Real.pi by ring,
      show 2 * Real.pi - Real.pi = Real.pi by ring] using h0.comp_add_right Real.pi
  refine (hsh.const_mul ((-1 : ℂ) ^ ℓ)).congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simpa only [← sub_eq_add_neg] using
    (shift_pi_weight_of_exp (f := fun z ↦ ((‖(1 : ℂ) + z‖ : ℝ) : ℂ) ^ s) ℓ t).symm

private lemma Gamma_mul_prod_range_eq {s : ℂ} (hs : -1 < s.re) (j : ℕ) :
    Complex.Gamma (s + 1) * ∏ t ∈ Finset.range j, (s + 1 + (t : ℂ)) =
      Complex.Gamma (s + 1 + (j : ℂ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have hne : s + 1 + (j : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [show s + 1 + ((j + 1 : ℕ) : ℂ) = (s + 1 + (j : ℂ)) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hne, mul_comm]

/-- Integrability of the `1 + e^{iθ}` circular Morris integrand on `(-π, π]^N`. -/
theorem integrable_circularMorris_integrand {s : ℂ} (hs : -1 < s.re) (ℓ : ℤ) (N : ℕ) :
    Integrable (fun θ : Fin N → ℝ ↦
      (∏ i : Fin N, ((‖(1 : ℂ) + Complex.exp (Complex.I * (θ i : ℂ))‖ : ℝ) : ℂ) ^ s *
          Complex.exp (-Complex.I * (ℓ : ℂ) * (θ i : ℂ))) *
        ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
          ‖Complex.exp (Complex.I * (θ i : ℂ)) -
            Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ))
      (Measure.pi fun _ : Fin N ↦ negPiPiProbMeasure) :=
  integrable_vandermonde_unitCircle_mul (integrable_morris_add_weight_negPiPi hs ℓ)

/-- Integrability of the `1 + e^{iθ}` circular Morris integrand on `(0, 2π]^N`. -/
theorem integrable_circularMorris_integrand_zeroTwoPi {s : ℂ} (hs : -1 < s.re) (ℓ : ℤ) (N : ℕ) :
    Integrable (fun θ : Fin N → ℝ ↦
      (∏ i : Fin N, ((‖(1 : ℂ) + Complex.exp (Complex.I * (θ i : ℂ))‖ : ℝ) : ℂ) ^ s *
          Complex.exp (-Complex.I * (ℓ : ℂ) * (θ i : ℂ))) *
        ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
          ‖Complex.exp (Complex.I * (θ i : ℂ)) -
            Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ))
      (Measure.pi fun _ : Fin N ↦ zeroTwoPiProbMeasure) :=
  integrable_vandermonde_unitCircle_mul ((integrable_zeroTwoPiProbMeasure_iff_negPiPiProbMeasure
    (periodic_weight_of_exp (f := fun z ↦ ((‖(1 : ℂ) + z‖ : ℝ) : ℂ) ^ s) ℓ)).mpr
    (integrable_morris_add_weight_negPiPi hs ℓ))

/-- Integrability of the `1 - e^{iθ}` circular Morris integrand on `(-π, π]^N`. -/
theorem integrable_circularMorris_sub_integrand {s : ℂ} (hs : -1 < s.re) (ℓ : ℤ) (N : ℕ) :
    Integrable (fun θ : Fin N → ℝ ↦
      (∏ i : Fin N, ((‖(1 : ℂ) - Complex.exp (Complex.I * (θ i : ℂ))‖ : ℝ) : ℂ) ^ s *
          Complex.exp (-Complex.I * (ℓ : ℂ) * (θ i : ℂ))) *
        ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
          ‖Complex.exp (Complex.I * (θ i : ℂ)) -
            Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ))
      (Measure.pi fun _ : Fin N ↦ negPiPiProbMeasure) :=
  integrable_vandermonde_unitCircle_mul (integrable_morris_sub_weight_negPiPi hs ℓ)

/-- Integrability of the `1 - e^{iθ}` circular Morris integrand on `(0, 2π]^N`. -/
theorem integrable_circularMorris_sub_integrand_zeroTwoPi {s : ℂ} (hs : -1 < s.re) (ℓ : ℤ) (N : ℕ) :
    Integrable (fun θ : Fin N → ℝ ↦
      (∏ i : Fin N, ((‖(1 : ℂ) - Complex.exp (Complex.I * (θ i : ℂ))‖ : ℝ) : ℂ) ^ s *
          Complex.exp (-Complex.I * (ℓ : ℂ) * (θ i : ℂ))) *
        ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
          ‖Complex.exp (Complex.I * (θ i : ℂ)) -
            Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ))
      (Measure.pi fun _ : Fin N ↦ zeroTwoPiProbMeasure) :=
  integrable_vandermonde_unitCircle_mul ((integrable_zeroTwoPiProbMeasure_iff_negPiPiProbMeasure
    (periodic_weight_of_exp (f := fun z ↦ ((‖(1 : ℂ) - z‖ : ℝ) : ℂ) ^ s) ℓ)).mpr
    (integrable_morris_sub_weight_negPiPi hs ℓ))

private lemma det_toeplitz_gamma_eval {μ : Measure ℝ} [SigmaFinite μ] {N : ℕ} {w : ℝ → ℂ}
    {s A B : ℂ} (hs : -1 < s.re) (hAB : A + B - 1 = s + 1) (hw : Integrable w μ)
    (hcoeff : ∀ j k : Fin N,
      ∫ t, w t * Complex.exp (Complex.I * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) * (t : ℂ)) ∂μ =
        Complex.Gamma (s + 1) * (Complex.Gamma (A + (j.val : ℂ) - (k.val : ℂ)))⁻¹ *
          (Complex.Gamma (B - (j.val : ℂ) + (k.val : ℂ)))⁻¹) :
    (N.factorial : ℂ)⁻¹ * ∫ θ : Fin N → ℝ, (∏ i, w (θ i)) * unitCircleVandSq θ
        ∂(Measure.pi fun _ : Fin N ↦ μ) =
      ∏ j ∈ Finset.range N, (j.factorial : ℂ) * Complex.Gamma (s + 1 + (j : ℂ)) *
        (Complex.Gamma (A + (j : ℂ)))⁻¹ * (Complex.Gamma (B + (j : ℂ)))⁻¹ := by
  rw [andreief_vandermonde_unitCircle hw,
    show (Matrix.of fun j k : Fin N ↦
        ∫ t, w t * Complex.exp (Complex.I * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) * (t : ℂ)) ∂μ) =
      Complex.Gamma (s + 1) • Matrix.of fun j k : Fin N ↦
        (Complex.Gamma (A + (j.val : ℂ) - (k.val : ℂ)))⁻¹ *
        (Complex.Gamma (B - (j.val : ℂ) + (k.val : ℂ)))⁻¹ by
      ext j k; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hcoeff, ← mul_assoc],
    Matrix.det_smul, Fintype.card_fin, det_inv_Gamma_mul_inv_Gamma N A B,
    show Complex.Gamma (s + 1) ^ N = ∏ _ ∈ Finset.range N, Complex.Gamma (s + 1) by simp,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [hAB, ← Gamma_mul_prod_range_eq hs j]; ring

/-- **Circular Morris integral** (`γ = 1`, `1 + e^{iθ}` form) on `(-π, π]^N`. -/
theorem circularMorrisIntegral_eq {s : ℂ} (hs : -1 < s.re) (ℓ : ℤ) (N : ℕ) :
    (N.factorial : ℂ)⁻¹ * ∫ θ : Fin N → ℝ,
        (∏ i : Fin N, ((‖(1 : ℂ) + Complex.exp (Complex.I * (θ i : ℂ))‖ : ℝ) : ℂ) ^ s *
            Complex.exp (-Complex.I * (ℓ : ℂ) * (θ i : ℂ))) *
          ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
            ‖Complex.exp (Complex.I * (θ i : ℂ)) -
              Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Fin N ↦ negPiPiProbMeasure) =
      ∏ j ∈ Finset.range N, (j.factorial : ℂ) * Complex.Gamma (s + 1 + (j : ℂ)) *
        (Complex.Gamma (s / 2 + 1 - (ℓ : ℂ) + (j : ℂ)))⁻¹ *
        (Complex.Gamma (s / 2 + 1 + (ℓ : ℂ) + (j : ℂ)))⁻¹ := by
  refine det_toeplitz_gamma_eval hs (by ring) (integrable_morris_add_weight_negPiPi hs ℓ)
    fun j k ↦ ?_
  rw [integral_negPiPiProbMeasure,
    show (2 * Real.pi : ℂ)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
        (((‖(1 : ℂ) + Complex.exp (Complex.I * (t : ℂ))‖ : ℝ) : ℂ) ^ s *
          Complex.exp (-Complex.I * (ℓ : ℂ) * (t : ℂ))) *
        Complex.exp (Complex.I * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) * (t : ℂ)) =
      circularPowerFourierIntegral s ((j.val : ℤ) - (k.val : ℤ) - ℓ) by
      rw [circularPowerFourierIntegral_def]; congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
      rw [norm_one_add_exp_I_mul ht, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring,
    circularPowerFourierIntegral_eq hs ((j.val : ℤ) - (k.val : ℤ) - ℓ),
    show s / 2 + 1 + (((j.val : ℤ) - (k.val : ℤ) - ℓ : ℤ) : ℂ) =
      s / 2 + 1 - (ℓ : ℂ) + (j.val : ℂ) - (k.val : ℂ) by push_cast; ring,
    show s / 2 + 1 - (((j.val : ℤ) - (k.val : ℤ) - ℓ : ℤ) : ℂ) =
      s / 2 + 1 + (ℓ : ℂ) - (j.val : ℂ) + (k.val : ℂ) by push_cast; ring]

/-- **Circular Morris integral** (`γ = 1`, `1 + e^{iθ}` form) on `(0, 2π]^N`. -/
theorem circularMorrisIntegral_zeroTwoPi_eq {s : ℂ} (hs : -1 < s.re) (ℓ : ℤ) (N : ℕ) :
    (N.factorial : ℂ)⁻¹ * ∫ θ : Fin N → ℝ,
        (∏ i : Fin N, ((‖(1 : ℂ) + Complex.exp (Complex.I * (θ i : ℂ))‖ : ℝ) : ℂ) ^ s *
            Complex.exp (-Complex.I * (ℓ : ℂ) * (θ i : ℂ))) *
          ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
            ‖Complex.exp (Complex.I * (θ i : ℂ)) -
              Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Fin N ↦ zeroTwoPiProbMeasure) =
      ∏ j ∈ Finset.range N, (j.factorial : ℂ) * Complex.Gamma (s + 1 + (j : ℂ)) *
        (Complex.Gamma (s / 2 + 1 - (ℓ : ℂ) + (j : ℂ)))⁻¹ *
        (Complex.Gamma (s / 2 + 1 + (ℓ : ℂ) + (j : ℂ)))⁻¹ :=
  (andreief_zeroTwoPi_eq_negPiPi
    (periodic_weight_of_exp (f := fun z ↦ ((‖(1 : ℂ) + z‖ : ℝ) : ℂ) ^ s) ℓ)
    (integrable_morris_add_weight_negPiPi hs ℓ)).trans (circularMorrisIntegral_eq hs ℓ N)

/-- **Circular Morris integral** (`γ = 1`, `1 - e^{iθ}` form) on `(-π, π]^N`, carrying the phase
factor `((-1 : ℂ) ^ ℓ) ^ N` from `θ ↦ θ + π`. -/
theorem circularMorrisIntegral_sub_eq {s : ℂ} (hs : -1 < s.re) (ℓ : ℤ) (N : ℕ) :
    (N.factorial : ℂ)⁻¹ * ∫ θ : Fin N → ℝ,
        (∏ i : Fin N, ((‖(1 : ℂ) - Complex.exp (Complex.I * (θ i : ℂ))‖ : ℝ) : ℂ) ^ s *
            Complex.exp (-Complex.I * (ℓ : ℂ) * (θ i : ℂ))) *
          ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
            ‖Complex.exp (Complex.I * (θ i : ℂ)) -
              Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Fin N ↦ negPiPiProbMeasure) =
      ((-1 : ℂ) ^ ℓ) ^ N * ∏ j ∈ Finset.range N,
        (j.factorial : ℂ) * Complex.Gamma (s + 1 + (j : ℂ)) *
          (Complex.Gamma (s / 2 + 1 - (ℓ : ℂ) + (j : ℂ)))⁻¹ *
          (Complex.Gamma (s / 2 + 1 + (ℓ : ℂ) + (j : ℂ)))⁻¹ := by
  rw [vandermonde_shift_pi_negPiPi ((-1 : ℂ) ^ ℓ)
      (periodic_weight_of_exp (f := fun z ↦ ((‖(1 : ℂ) + z‖ : ℝ) : ℂ) ^ s) ℓ)
      (integrable_morris_add_weight_negPiPi hs ℓ) (integrable_morris_sub_weight_negPiPi hs ℓ)
      (fun t ↦ by simpa only [← sub_eq_add_neg] using
        shift_pi_weight_of_exp (f := fun z ↦ ((‖(1 : ℂ) + z‖ : ℝ) : ℂ) ^ s) ℓ t),
    circularMorrisIntegral_eq hs ℓ N]

/-- **Circular Morris integral** (`γ = 1`, `1 - e^{iθ}` form) on `(0, 2π]^N`. -/
theorem circularMorrisIntegral_sub_zeroTwoPi_eq {s : ℂ} (hs : -1 < s.re) (ℓ : ℤ) (N : ℕ) :
    (N.factorial : ℂ)⁻¹ * ∫ θ : Fin N → ℝ,
        (∏ i : Fin N, ((‖(1 : ℂ) - Complex.exp (Complex.I * (θ i : ℂ))‖ : ℝ) : ℂ) ^ s *
            Complex.exp (-Complex.I * (ℓ : ℂ) * (θ i : ℂ))) *
          ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
            ‖Complex.exp (Complex.I * (θ i : ℂ)) -
              Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Fin N ↦ zeroTwoPiProbMeasure) =
      ((-1 : ℂ) ^ ℓ) ^ N * ∏ j ∈ Finset.range N,
        (j.factorial : ℂ) * Complex.Gamma (s + 1 + (j : ℂ)) *
          (Complex.Gamma (s / 2 + 1 - (ℓ : ℂ) + (j : ℂ)))⁻¹ *
          (Complex.Gamma (s / 2 + 1 + (ℓ : ℂ) + (j : ℂ)))⁻¹ :=
  (andreief_zeroTwoPi_eq_negPiPi
    (periodic_weight_of_exp (f := fun z ↦ ((‖(1 : ℂ) - z‖ : ℝ) : ℂ) ^ s) ℓ)
    (integrable_morris_sub_weight_negPiPi hs ℓ)).trans (circularMorrisIntegral_sub_eq hs ℓ N)

/-- **Keating--Snaith torus integral** (`ℓ = 0` specialization of the circular Morris integral) on
`(-π, π]^N`. -/
theorem keatingSnaith_torus_integral {s : ℂ} (hs : -1 < s.re) (N : ℕ) :
    (N.factorial : ℂ)⁻¹ * ∫ θ : Fin N → ℝ,
        (∏ i : Fin N, ((‖(1 : ℂ) + Complex.exp (Complex.I * (θ i : ℂ))‖ : ℝ) : ℂ) ^ s) *
          ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
            ‖Complex.exp (Complex.I * (θ i : ℂ)) -
              Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Fin N ↦ negPiPiProbMeasure) =
      ∏ j ∈ Finset.range N, (j.factorial : ℂ) * Complex.Gamma (s + 1 + (j : ℂ)) *
        ((Complex.Gamma (s / 2 + 1 + (j : ℂ)))⁻¹) ^ 2 := by
  have h := circularMorrisIntegral_eq hs 0 N
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, sub_zero, add_zero] at h
  rw [h]; exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- **Keating--Snaith torus integral** (`ℓ = 0` specialization) on `(0, 2π]^N`. -/
theorem keatingSnaith_torus_integral_zeroTwoPi {s : ℂ} (hs : -1 < s.re) (N : ℕ) :
    (N.factorial : ℂ)⁻¹ * ∫ θ : Fin N → ℝ,
        (∏ i : Fin N, ((‖(1 : ℂ) + Complex.exp (Complex.I * (θ i : ℂ))‖ : ℝ) : ℂ) ^ s) *
          ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
            ‖Complex.exp (Complex.I * (θ i : ℂ)) -
              Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Fin N ↦ zeroTwoPiProbMeasure) =
      ∏ j ∈ Finset.range N, (j.factorial : ℂ) * Complex.Gamma (s + 1 + (j : ℂ)) *
        ((Complex.Gamma (s / 2 + 1 + (j : ℂ)))⁻¹) ^ 2 := by
  have h := circularMorrisIntegral_zeroTwoPi_eq hs 0 N
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, sub_zero, add_zero] at h
  rw [h]; exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-! #### Holomorphic binomial Morris variant (`s : ℕ`) -/

lemma integral_exp_I_mul_zeroTwoPi (n : ℤ) :
    ∫ t, Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) ∂zeroTwoPiProbMeasure =
      if n = 0 then 1 else 0 := by
  rw [integral_zeroTwoPiProbMeasure]
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_zero, Complex.real_smul, mul_one, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  · simp only [hn, ↓reduceIte]
    have hne : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ ↦ (Complex.I * (n : ℂ))⁻¹ *
            Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)))
          (Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) t := fun t _ ↦ by
      have hl : HasDerivAt (fun x : ℝ ↦ Complex.I * (n : ℂ) * (x : ℂ)) (Complex.I * (n : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (n : ℂ))
      convert (hl.cexp.const_mul (Complex.I * (n : ℂ))⁻¹) using 1; field_simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _),
      show Complex.exp (Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 by
        rw [show Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
            (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]]; simp

private lemma integral_one_add_exp_pow_mul_exp (s : ℕ) (m : ℤ) :
    ∫ t, (1 + Complex.exp (Complex.I * (t : ℂ))) ^ s *
        Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) ∂zeroTwoPiProbMeasure =
      (s.factorial : ℂ) * (Complex.Gamma ((s : ℂ) + (m : ℂ) + 1))⁻¹ *
        (Complex.Gamma (-(m : ℂ) + 1))⁻¹ := by
  have hexp (t : ℝ) : (1 + Complex.exp (Complex.I * (t : ℂ))) ^ s *
        Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      ∑ r ∈ Finset.range (s + 1), (s.choose r : ℂ) *
        Complex.exp (Complex.I * (((r : ℤ) + m : ℤ) : ℂ) * (t : ℂ)) := by
    rw [add_comm, add_pow, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, ← Complex.exp_natCast_mul, mul_comm _ (s.choose r : ℂ), mul_assoc,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  have hint : ∀ r ∈ Finset.range (s + 1), Integrable (fun t : ℝ ↦ (s.choose r : ℂ) *
      Complex.exp (Complex.I * (((r : ℤ) + m : ℤ) : ℂ) * (t : ℂ))) zeroTwoPiProbMeasure :=
    fun r _ ↦ integrable_zeroTwoPiProbMeasure_iff.mpr <|
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  simp_rw [hexp]; rw [integral_finsetSum _ hint]
  simp_rw [integral_const_mul, integral_exp_I_mul_zeroTwoPi]
  by_cases h1 : 0 ≤ -m ∧ -m ≤ (s : ℤ)
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h1.1
    have hrs : r ≤ s := by omega
    have hm : m = -(r : ℤ) := by omega
    rw [Finset.sum_eq_single r (fun k _ hkr ↦ by simp [show (k : ℤ) + m ≠ 0 by omega])
      (fun hr' ↦ absurd (Finset.mem_range.mpr (by omega)) hr')]
    simp only [hm, add_neg_cancel, ↓reduceIte, mul_one, Int.cast_neg, Int.cast_natCast, neg_neg]
    rw [show (s : ℂ) + -(r : ℂ) + 1 = ((s - r : ℕ) : ℂ) + 1 by rw [Nat.cast_sub hrs]; ring,
      Complex.Gamma_nat_eq_factorial (s - r), Complex.Gamma_nat_eq_factorial r]
    have hchC : (s.choose r : ℂ) * (r.factorial : ℂ) * ((s - r).factorial : ℂ) =
        (s.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrs
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - r))]; linear_combination hchC
  · rw [Finset.sum_eq_zero fun r hr ↦ by
      have hrs : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp [show (r : ℤ) + m ≠ 0 by omega]]
    rcases lt_or_ge (-m) 0 with hlt | hge
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - 1 by omega)
      rw [show -(m : ℂ) + 1 = -(k : ℂ) by exact_mod_cast (show (-m + 1 : ℤ) = -(k : ℤ) by omega),
        Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(s : ℤ) - m - 1 by omega)
      rw [show (s : ℂ) + (m : ℂ) + 1 = -(k : ℂ) by
          exact_mod_cast (show ((s : ℤ) + m + 1 : ℤ) = -(k : ℤ) by omega),
        Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero, zero_mul]

/-- **Holomorphic binomial circular Morris integral** (`(1 + e^{iθ})^s e^{-iℓθ}`) on `(0, 2π]^N`
for all `s : ℕ`, `ℓ : ℤ`, and `N : ℕ`. -/
theorem circularBinomialMorrisIntegral_eq (s : ℕ) (ℓ : ℤ) (N : ℕ) :
    (N.factorial : ℂ)⁻¹ * ∫ θ : Fin N → ℝ,
        (∏ i : Fin N, (1 + Complex.exp (Complex.I * (θ i : ℂ))) ^ s *
            Complex.exp (-Complex.I * (ℓ : ℂ) * (θ i : ℂ))) *
          ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
            ‖Complex.exp (Complex.I * (θ i : ℂ)) -
              Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Fin N ↦ zeroTwoPiProbMeasure) =
      ∏ j ∈ Finset.range N, (j.factorial : ℂ) * ((s + j).factorial : ℂ) *
        (Complex.Gamma ((s : ℂ) - (ℓ : ℂ) + 1 + (j : ℂ)))⁻¹ *
        (Complex.Gamma ((ℓ : ℂ) + 1 + (j : ℂ)))⁻¹ := by
  have hw : Integrable (fun t : ℝ ↦ (1 + Complex.exp (Complex.I * (t : ℂ))) ^ s *
      Complex.exp (-Complex.I * (ℓ : ℂ) * (t : ℂ))) zeroTwoPiProbMeasure :=
    integrable_zeroTwoPiProbMeasure_iff.mpr <| (((continuous_const.add (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).pow s).mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have h := det_toeplitz_gamma_eval (N := N) (s := (s : ℂ)) (A := (s : ℂ) - (ℓ : ℂ) + 1)
    (B := (ℓ : ℂ) + 1) (by simp; linarith [Nat.cast_nonneg (α := ℝ) s]) (by ring) hw fun j k ↦ by
      rw [show (∫ t, ((1 + Complex.exp (Complex.I * (t : ℂ))) ^ s *
            Complex.exp (-Complex.I * (ℓ : ℂ) * (t : ℂ))) *
          Complex.exp (Complex.I * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) * (t : ℂ))
          ∂zeroTwoPiProbMeasure) =
          ∫ t, (1 + Complex.exp (Complex.I * (t : ℂ))) ^ s *
            Complex.exp (Complex.I * (((j.val : ℤ) - (k.val : ℤ) - ℓ : ℤ) : ℂ) * (t : ℂ))
            ∂zeroTwoPiProbMeasure from integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
            dsimp only; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring),
        integral_one_add_exp_pow_mul_exp s ((j.val : ℤ) - (k.val : ℤ) - ℓ),
        Complex.Gamma_nat_eq_factorial s,
        show (s : ℂ) + (((j.val : ℤ) - (k.val : ℤ) - ℓ : ℤ) : ℂ) + 1 =
          (s : ℂ) - (ℓ : ℂ) + 1 + (j.val : ℂ) - (k.val : ℂ) by push_cast; ring,
        show -(((j.val : ℤ) - (k.val : ℤ) - ℓ : ℤ) : ℂ) + 1 =
          (ℓ : ℂ) + 1 - (j.val : ℂ) + (k.val : ℂ) by push_cast; ring]
  rw [h]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show (s : ℂ) + 1 + (j : ℂ) = ((s + j : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial (s + j)]

/-- **Holomorphic binomial circular Morris integral** (`(1 - e^{iθ})^s e^{-iℓθ}`) on `(0, 2π]^N`,
carrying the phase factor `((-1 : ℂ) ^ ℓ) ^ N` from `θ ↦ θ + π`. -/
theorem circularBinomialMorrisIntegral_sub_eq (s : ℕ) (ℓ : ℤ) (N : ℕ) :
    (N.factorial : ℂ)⁻¹ * ∫ θ : Fin N → ℝ,
        (∏ i : Fin N, (1 - Complex.exp (Complex.I * (θ i : ℂ))) ^ s *
            Complex.exp (-Complex.I * (ℓ : ℂ) * (θ i : ℂ))) *
          ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
            ‖Complex.exp (Complex.I * (θ i : ℂ)) -
              Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Fin N ↦ zeroTwoPiProbMeasure) =
      ((-1 : ℂ) ^ ℓ) ^ N * ∏ j ∈ Finset.range N, (j.factorial : ℂ) * ((s + j).factorial : ℂ) *
        (Complex.Gamma ((s : ℂ) - (ℓ : ℂ) + 1 + (j : ℂ)))⁻¹ *
        (Complex.Gamma ((ℓ : ℂ) + 1 + (j : ℂ)))⁻¹ := by
  have hint (ε : ℂ) : Integrable (fun t : ℝ ↦ (1 + ε * Complex.exp (Complex.I * (t : ℂ))) ^ s *
      Complex.exp (-Complex.I * (ℓ : ℂ) * (t : ℂ))) negPiPiProbMeasure :=
    integrable_negPiPiProbMeasure_iff.mpr <| (((continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).pow s).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hw_add : Integrable (fun t : ℝ ↦ (1 + Complex.exp (Complex.I * (t : ℂ))) ^ s *
      Complex.exp (-Complex.I * (ℓ : ℂ) * (t : ℂ))) negPiPiProbMeasure := by
    simpa only [one_mul] using hint 1
  have hw_sub : Integrable (fun t : ℝ ↦ (1 - Complex.exp (Complex.I * (t : ℂ))) ^ s *
      Complex.exp (-Complex.I * (ℓ : ℂ) * (t : ℂ))) negPiPiProbMeasure := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using hint (-1)
  rw [andreief_zeroTwoPi_eq_negPiPi (periodic_weight_of_exp (f := fun z ↦ (1 - z) ^ s) ℓ) hw_sub,
    vandermonde_shift_pi_negPiPi ((-1 : ℂ) ^ ℓ)
      (periodic_weight_of_exp (f := fun z ↦ (1 + z) ^ s) ℓ) hw_add hw_sub (fun t ↦ by
        simpa only [← sub_eq_add_neg] using shift_pi_weight_of_exp (f := fun z ↦ (1 + z) ^ s) ℓ t),
    ← andreief_zeroTwoPi_eq_negPiPi (periodic_weight_of_exp (f := fun z ↦ (1 + z) ^ s) ℓ) hw_add,
    circularBinomialMorrisIntegral_eq s ℓ N]

/-! ### Concrete small-`N` witnesses -/

/-- Concrete `N = 2` witness over `ℤ`: `det (morrisPolyMatrix 2 A B) = A + B - 1`. -/
theorem det_morrisPolyMatrix_witness_two (A B : ℤ) :
    (morrisPolyMatrix 2 A B).det = A + B - 1 := by
  rw [det_morrisPolyMatrix]; simp [Finset.prod_range_succ]

/-- Concrete `N = 1` witness for the Keating--Snaith integral at `s = 2`. -/
theorem circularMorrisIntegral_witness_one :
    ((1 : ℕ).factorial : ℂ)⁻¹ * ∫ θ : Fin 1 → ℝ,
        (∏ i : Fin 1, ((‖(1 : ℂ) + Complex.exp (Complex.I * (θ i : ℂ))‖ : ℝ) : ℂ) ^ (2 : ℂ)) *
          ((∏ i : Fin 1, ∏ j ∈ Finset.univ.filter (i < ·),
            ‖Complex.exp (Complex.I * (θ i : ℂ)) -
              Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Fin 1 ↦ negPiPiProbMeasure) = 2 := by
  rw [keatingSnaith_torus_integral (by norm_num : (-1 : ℝ) < (2 : ℂ).re) 1]
  simp only [Finset.prod_range_one, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero,
    add_zero]
  rw [show (2 : ℂ) + 1 = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial 2,
    show (2 : ℂ) / 2 + 1 = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial 1]
  norm_num

/-- Concrete `N = 2` witness for the Keating--Snaith integral at `s = 2`. -/
theorem circularMorrisIntegral_witness_two :
    ((2 : ℕ).factorial : ℂ)⁻¹ * ∫ θ : Fin 2 → ℝ,
        (∏ i : Fin 2, ((‖(1 : ℂ) + Complex.exp (Complex.I * (θ i : ℂ))‖ : ℝ) : ℂ) ^ (2 : ℂ)) *
          ((∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (i < ·),
            ‖Complex.exp (Complex.I * (θ i : ℂ)) -
              Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Fin 2 ↦ negPiPiProbMeasure) = 3 := by
  rw [keatingSnaith_torus_integral (by norm_num : (-1 : ℝ) < (2 : ℂ).re) 2]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, Nat.cast_zero, add_zero]
  rw [show (2 : ℂ) + 1 + 1 = ((3 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial 3,
    show (2 : ℂ) + 1 = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial 2,
    show (2 : ℂ) / 2 + 1 + 1 = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial 2,
    show (2 : ℂ) / 2 + 1 = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial 1]
  norm_num [Nat.factorial]

/-- Concrete `N = 1` witness for the `1 - e^{iθ}` binomial variant at `s = 2, ℓ = 1`. -/
theorem circularBinomialMorrisIntegral_sub_witness_one :
    ((1 : ℕ).factorial : ℂ)⁻¹ * ∫ θ : Fin 1 → ℝ,
        (∏ i : Fin 1, (1 - Complex.exp (Complex.I * (θ i : ℂ))) ^ (2 : ℕ) *
            Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (θ i : ℂ))) *
          ((∏ i : Fin 1, ∏ j ∈ Finset.univ.filter (i < ·),
            ‖Complex.exp (Complex.I * (θ i : ℂ)) -
              Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Fin 1 ↦ zeroTwoPiProbMeasure) = -2 := by
  rw [circularBinomialMorrisIntegral_sub_eq 2 1 1]
  simp only [Finset.prod_range_one, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero,
    add_zero, zpow_one, pow_one, Int.cast_one]
  rw [show ((2 : ℕ) : ℂ) - 1 + 1 = ((1 : ℕ) : ℂ) + 1 by norm_num,
    show (1 : ℂ) + 1 = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial 1]
  norm_num [Nat.factorial]

end ProbabilityTheory

end
