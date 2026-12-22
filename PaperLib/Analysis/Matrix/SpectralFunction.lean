module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.ContDiff.Star
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Functions, the Daleckii–Krein Fréchet Derivative, and Jordan–Wielandt Dilation

First- and second-order Fréchet calculus for $A \mapsto f(A)$ and $\Phi_f(A) = \mathrm{tr}(f(A))$ on
`selfAdjoint (Matrix ι ι 𝕜)` ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$), and the Jordan–Wielandt
Hermitian block dilation $S(X) = \begin{pmatrix} 0 & X \\ X^* & 0 \end{pmatrix}$.

## Main declarations

- `Matrix.dividedDiffMatrix`, `Matrix.dividedDiffMatrix_eq_integral`,
  `Matrix.dividedDiffMatrix_le_half_add_of_convexOn`.
- `Matrix.spectralFun`, `Matrix.daleckiiKreinCLM`, `Matrix.hasFDerivAt_spectralFun*`.
- `Matrix.traceSpectralFun`, `Matrix.traceSpectralGradCLM`, `Matrix.hasFDerivAt_traceSpectralFun*`,
  `Matrix.traceSpectralHessianCLM`, `Matrix.hasFDerivAt_traceSpectralGradCLM*`,
  `Matrix.hasFDerivAt_fderiv_traceSpectralFun`, `Matrix.re_traceSpectralHessianCLM_self_*`.
- `Matrix.blockDilation`, `Matrix.l2_opNorm_blockDilation`,
  `Matrix.trace_cfc_blockDilation_of_even`, `Matrix.nuclear_toEuclideanLin_blockDilation`.

## Source correspondence

- `dividedDiffMatrix*`, `isHermitian_dividedDiffMatrix`.
- `spectralFun*`, `daleckiiKreinCLM*`, `hasFDerivAt_spectralFun*`.
- `traceSpectralFun*`, `traceSpectralGradCLM*`,
  `hasFDerivAt_traceSpectralFun*`.
- `traceSpectralHessianCLM*`, `re_traceSpectralHessianCLM_*`,
  `hasFDerivAt_traceSpectralGradCLM*`, `hasFDerivAt_fderiv_traceSpectralFun`.
- `blockDilation*`, `frobenius_*_blockDilation`,
  `l2_opNorm_blockDilation`, `trace_cfc_blockDilation_of_even`,
  `nuclear_toEuclideanLin_blockDilation`.
-/
public section
open Filter Polynomial Topology
open scoped Matrix InnerProductSpace
namespace Matrix
noncomputable section

/-! ### Private Scalar, Algebraic, and Approximation Helpers -/

private lemma dslope_pow (n : ℕ) (a b : ℝ) :
    dslope (fun x : ℝ ↦ x ^ n) a b = ∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k) := by
  rcases eq_or_ne b a with rfl | hne
  · rw [dslope_same, deriv_pow_field]; rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl fun k hk ↦ (pow_add b k (m - k)).symm.trans
        (by rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))])]; simp
  · rw [dslope_of_ne _ hne, slope_def_field, div_eq_iff (sub_ne_zero.mpr hne)]
    linear_combination geom_sum₂_mul a b n

private lemma dslope_eq_integral_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' (a + t * (b - a))) (a + t * (b - a)))
    (hcont : ContinuousOn (fun t : ℝ ↦ f' (a + t * (b - a))) (Set.Icc 0 1)) :
    dslope f a b = ∫ t in (0 : ℝ)..1, f' ((1 - t) * a + t * b) := by
  simp_rw [show ∀ t : ℝ, (1 - t) * a + t * b = a + t * (b - a) by intro; ring]
  have hftc := intervalIntegral.integral_unitInterval_deriv_eq_sub hcont hdiff
  simp only [smul_eq_mul, add_sub_cancel] at hftc
  rcases eq_or_ne b a with rfl | hne
  · have h0 := (hdiff 0 ⟨le_rfl, zero_le_one⟩).deriv
    simp only [sub_self, mul_zero, add_zero] at h0 ⊢; rw [dslope_same, h0]; simp
  · rw [dslope_of_ne f hne, slope_def_field, div_eq_iff (sub_ne_zero.mpr hne)]
    simpa only [mul_comm] using hftc.symm

private lemma dslope_eq_integral_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 1 f s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    dslope f a b = ∫ t in (0 : ℝ)..1, deriv f ((1 - t) * a + t * b) := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t * (b - a) ∈ s := fun t ht ↦ by
    rw [show a + t * (b - a) = (1 - t) * a + t * b by ring]
    exact hs_conv ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
  exact dslope_eq_integral_of_hasDerivAt (fun t ht ↦ ((hf.differentiableOn (by simp)
    ).differentiableAt (hs_open.mem_nhds (hseg t ht))).hasDerivAt)
    ((hf.deriv_of_isOpen hs_open (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.comp
      (by fun_prop) fun _ ht ↦ hseg _ ht)

private lemma exists_poly_c1_approx_Icc {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ} (hs_open : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s) (hIcc : Set.Icc a b ⊆ s) (n : ℕ) :
    ∃ p : ℝ[X], (∀ x ∈ Set.Icc a b, |p.derivative.eval x - deriv f x| ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ x ∈ Set.Icc a b, |p.eval x - f x| ≤ (b - a) / ((n : ℝ) + 1)) := by
  have hdc : ContinuousOn (deriv f) (Set.Icc a b) :=
    (hf.deriv_of_isOpen hs_open (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.mono hIcc
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn a b (deriv f) hdc
    (1 / ((n : ℝ) + 1)) (by positivity)
  let P : ℝ[X] := q.sum fun k c ↦ Polynomial.C (c / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)
  let p : ℝ[X] := P + Polynomial.C (f a - P.eval a)
  have hpd : p.derivative = q := by
    rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero]
    dsimp only [P]; rw [Polynomial.sum_def, map_sum]; conv_rhs => rw [q.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_C_mul_X_pow]
    simp [div_mul_cancel₀ _ (show ((k : ℝ) + 1) ≠ 0 by positivity)]
  refine ⟨p, fun x hx ↦ hpd ▸ (hq x hx).le, fun x hx ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := x)
    (f := fun u ↦ p.eval u - f u) (fun t ht ↦ by
      rw [Set.uIcc_of_le hx.1] at ht
      exact (hpd ▸ p.hasDerivAt t).sub (((hf.differentiableOn (by simp)).differentiableAt
        (hs_open.mem_nhds (hIcc ⟨ht.1, ht.2.trans hx.2⟩))).hasDerivAt))
    ((by rw [Set.uIcc_of_le hx.1]
         exact q.continuous.continuousOn.sub (hdc.mono fun _ ht ↦ ⟨ht.1, ht.2.trans hx.2⟩) :
      ContinuousOn (fun t ↦ q.eval t - deriv f t) (Set.uIcc a x)).intervalIntegrable)
  rw [show p.eval a = f a by simp [p], sub_self, sub_zero] at hftc
  rw [← hftc, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
    rw [Set.uIoc_of_le hx.1] at ht; rw [Real.norm_eq_abs]
    exact (hq t ⟨ht.1.le, ht.2.trans hx.2⟩).le).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1), one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hx.2 a) (by positivity)

private lemma exists_nat_div_lt {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ n ≥ N, C / ((n : ℝ) + 1) < ε := by
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hC1)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1n : (1 : ℝ) / ((n : ℝ) + 1) < ε / (C + 1) := (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
  calc C / ((n : ℝ) + 1) ≤ (C + 1) * (1 / ((n : ℝ) + 1)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left h1n hC1
    _ = ε := mul_div_cancel₀ ε hC1.ne'

section UnitaryHelpers
variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
private lemma trace_conj_mul_eq (U D B : Matrix ι ι 𝕜) :
    (U * D * Uᴴ * B).trace = (D * (Uᴴ * B * U)).trace := by
  rw [Matrix.mul_assoc U, Matrix.mul_assoc U, trace_mul_comm]; simp only [Matrix.mul_assoc]

private lemma isHermitian_conj_unitary (U : Matrix ι ι 𝕜) (H : selfAdjoint (Matrix ι ι 𝕜)) :
    (Uᴴ * (H : Matrix ι ι 𝕜) * U).IsHermitian := by
  have hH : (H : Matrix ι ι 𝕜)ᴴ = H := isHermitian_iff_isSelfAdjoint.mpr H.property
  simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
variable [DecidableEq ι]
private lemma eigUnitary_conj_mul {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ * (hA.eigenvectorUnitary : Matrix ι ι 𝕜) = 1 := by
  simpa only [Unitary.coe_star, star_eq_conjTranspose] using
    Unitary.coe_star_mul_self hA.eigenvectorUnitary

private lemma eigUnitary_mul_conj {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι 𝕜) * (hA.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ = 1 := by
  simpa only [Unitary.coe_star, star_eq_conjTranspose] using
    Unitary.coe_mul_star_self hA.eigenvectorUnitary

private lemma l2_opNorm_conj_unitary {U : Matrix ι ι 𝕜} (hU : U ∈ unitary (Matrix ι ι 𝕜))
    (B : Matrix ι ι 𝕜) : open scoped Matrix.Norms.L2Operator in ‖Uᴴ * B * U‖ = ‖B‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [CStarRing.norm_mul_mem_unitary _ hU,
    CStarRing.norm_mem_unitary_mul _ (by simpa [star_eq_conjTranspose] using Unitary.star_mem hU)]

private lemma abs_eigenvalues_sub_le_l2_opNorm {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : ι) :
    open scoped Matrix.Norms.L2Operator in |hB.eigenvalues i - hA.eigenvalues i| ≤ ‖B - A‖ := by
  open scoped Matrix.Norms.L2Operator in
  exact hB.abs_eigenvalues₀_sub_le_norm hA
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm i)
end UnitaryHelpers

/-! ### Section 1: Divided Difference Matrix -/

section DividedDiffMatrix
variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The real symmetric matrix of first divided differences of `f : ℝ → ℝ` at the eigenvalues of
`A`: $\Gamma(f, A)_{ij} = f[\lambda_i(A), \lambda_j(A)]$. -/
def dividedDiffMatrix (f : ℝ → ℝ) (A : Matrix ι ι 𝕜) (hA : A.IsHermitian) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ dslope f (hA.eigenvalues i) (hA.eigenvalues j)

theorem dividedDiffMatrix_def (f : ℝ → ℝ) (A : Matrix ι ι 𝕜) (hA : A.IsHermitian) :
    dividedDiffMatrix f A hA =
      Matrix.of fun i j ↦ dslope f (hA.eigenvalues i) (hA.eigenvalues j) := by rfl

@[simp, grind =] theorem dividedDiffMatrix_apply (f : ℝ → ℝ) (A : Matrix ι ι 𝕜)
    (hA : A.IsHermitian) (i j : ι) :
    dividedDiffMatrix f A hA i j = dslope f (hA.eigenvalues i) (hA.eigenvalues j) := by rfl

theorem dividedDiffMatrix_apply_diag (f : ℝ → ℝ) (A : Matrix ι ι 𝕜) (hA : A.IsHermitian) (i : ι) :
    dividedDiffMatrix f A hA i i = deriv f (hA.eigenvalues i) := by simp [dslope_same]

theorem dividedDiffMatrix_apply_of_ne (f : ℝ → ℝ) (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    {i j : ι} (hne : hA.eigenvalues i ≠ hA.eigenvalues j) :
    dividedDiffMatrix f A hA i j =
      (f (hA.eigenvalues j) - f (hA.eigenvalues i)) / (hA.eigenvalues j - hA.eigenvalues i) := by
  rw [dividedDiffMatrix_apply, dslope_of_ne f hne.symm, slope_def_field]

@[simp] theorem dividedDiffMatrix_transpose (f : ℝ → ℝ) (A : Matrix ι ι 𝕜) (hA : A.IsHermitian) :
    (dividedDiffMatrix f A hA)ᵀ = dividedDiffMatrix f A hA := by
  ext i j; simp only [transpose_apply, dividedDiffMatrix_apply]
  rcases eq_or_ne (hA.eigenvalues i) (hA.eigenvalues j) with h | h
  · rw [h]
  · rw [dslope_of_ne f h, dslope_of_ne f h.symm, slope_comm]

theorem isHermitian_dividedDiffMatrix (f : ℝ → ℝ) (A : Matrix ι ι 𝕜) (hA : A.IsHermitian) :
    (dividedDiffMatrix f A hA).IsHermitian := by
  simp [IsHermitian, conjTranspose_eq_transpose_of_trivial]

theorem dividedDiffMatrix_pow (n : ℕ) (A : Matrix ι ι 𝕜) (hA : A.IsHermitian) (i j : ι) :
    dividedDiffMatrix (fun x : ℝ ↦ x ^ n) A hA i j =
      ∑ k ∈ Finset.range n, hA.eigenvalues i ^ k * hA.eigenvalues j ^ (n - 1 - k) :=
  dslope_pow n (hA.eigenvalues i) (hA.eigenvalues j)

theorem dividedDiffMatrix_eq_integral {f : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 1 f s) (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    (hspec : spectrum ℝ A ⊆ s) (i j : ι) : dividedDiffMatrix f A hA i j =
      ∫ t in (0 : ℝ)..1, deriv f ((1 - t) * hA.eigenvalues i + t * hA.eigenvalues j) :=
  dslope_eq_integral_of_contDiffOn hs_open hs_conv hf
    (hspec (hA.eigenvalues_mem_spectrum_real i)) (hspec (hA.eigenvalues_mem_spectrum_real j))

private lemma eig_seg_mem {s : Set ℝ} (hs_conv : Convex ℝ s) {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hspec : spectrum ℝ A ⊆ s) (i j : ι) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (1 - t) * hA.eigenvalues i + t * hA.eigenvalues j ∈ s :=
  hs_conv (hspec (hA.eigenvalues_mem_spectrum_real i))
    (hspec (hA.eigenvalues_mem_spectrum_real j)) (sub_nonneg.mpr ht.2) ht.1 (by ring)

private lemma dividedDiffMatrix_seg_int {f : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 1 f s) (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    (hspec : spectrum ℝ A ⊆ s) (i j : ι) : IntervalIntegrable
      (fun t : ℝ ↦ deriv f ((1 - t) * hA.eigenvalues i + t * hA.eigenvalues j))
      MeasureTheory.volume 0 1 := ContinuousOn.intervalIntegrable_of_Icc zero_le_one <|
    (hf.deriv_of_isOpen hs_open (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.comp
      (by fun_prop) fun _ ht ↦ eig_seg_mem hs_conv hA hspec i j ht

theorem dividedDiffMatrix_le_of_deriv_le {f : ℝ → ℝ} {s : Set ℝ} {M : ℝ} (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 1 f s) (hM : ∀ x ∈ s, deriv f x ≤ M)
    (A : Matrix ι ι 𝕜) (hA : A.IsHermitian) (hspec : spectrum ℝ A ⊆ s) (i j : ι) :
    dividedDiffMatrix f A hA i j ≤ M := by
  rw [dividedDiffMatrix_eq_integral hs_open hs_conv hf A hA hspec i j]
  exact (intervalIntegral.integral_mono_on zero_le_one
    (dividedDiffMatrix_seg_int hs_open hs_conv hf A hA hspec i j) intervalIntegrable_const
    fun _ ht ↦ hM _ (eig_seg_mem hs_conv hA hspec i j ht)).trans_eq (by simp)

theorem le_dividedDiffMatrix_of_le_deriv {f : ℝ → ℝ} {s : Set ℝ} {m : ℝ} (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 1 f s) (hm : ∀ x ∈ s, m ≤ deriv f x)
    (A : Matrix ι ι 𝕜) (hA : A.IsHermitian) (hspec : spectrum ℝ A ⊆ s) (i j : ι) :
    m ≤ dividedDiffMatrix f A hA i j := by
  rw [dividedDiffMatrix_eq_integral hs_open hs_conv hf A hA hspec i j]
  exact (by simp : m = ∫ _ in (0 : ℝ)..1, m).trans_le (intervalIntegral.integral_mono_on
    zero_le_one intervalIntegrable_const
    (dividedDiffMatrix_seg_int hs_open hs_conv hf A hA hspec i j)
    fun _ ht ↦ hm _ (eig_seg_mem hs_conv hA hspec i j ht))

/-- When `deriv f` is convex on open convex `s ⊇ spectrum ℝ A`,
$\Gamma(f, A)_{ij} \le \tfrac{1}{2}(f'(\lambda_i(A)) + f'(\lambda_j(A)))$. -/
theorem dividedDiffMatrix_le_half_add_of_convexOn {f : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 1 f s) (hconv : ConvexOn ℝ s (deriv f))
    (A : Matrix ι ι 𝕜) (hA : A.IsHermitian) (hspec : spectrum ℝ A ⊆ s) (i j : ι) :
    dividedDiffMatrix f A hA i j ≤
      (deriv f (hA.eigenvalues i) + deriv f (hA.eigenvalues j)) / 2 := by
  rw [dividedDiffMatrix_eq_integral hs_open hs_conv hf A hA hspec i j]
  have hlin : Continuous (fun t : ℝ ↦ (1 - t) * deriv f (hA.eigenvalues i) +
      t * deriv f (hA.eigenvalues j)) := by fun_prop
  refine (intervalIntegral.integral_mono_on zero_le_one
    (dividedDiffMatrix_seg_int hs_open hs_conv hf A hA hspec i j) (hlin.intervalIntegrable _ _)
    fun _ ht ↦ by
      simpa only [smul_eq_mul] using hconv.2 (hspec (hA.eigenvalues_mem_spectrum_real i))
        (hspec (hA.eigenvalues_mem_spectrum_real j)) (sub_nonneg.mpr ht.2) ht.1 (by ring)).trans_eq
    ?_
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, integral_id]
  simp only [sub_zero, one_smul]; ring
end DividedDiffMatrix

/-! ### Section 2: Daleckii–Krein Fréchet Derivative Theorem -/

section DaleckiiKrein
variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The matrix spectral function `X ↦ cfc f X` on `selfAdjoint (Matrix ι ι 𝕜)`. -/
def spectralFun (f : ℝ → ℝ) (A : selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜 :=
  cfc f (A : Matrix ι ι 𝕜)

@[simp, grind =] theorem spectralFun_def (f : ℝ → ℝ) (A : selfAdjoint (Matrix ι ι 𝕜)) :
    spectralFun f A = cfc f (A : Matrix ι ι 𝕜) := by rfl

theorem isHermitian_spectralFun (f : ℝ → ℝ) (A : selfAdjoint (Matrix ι ι 𝕜)) :
    (spectralFun f A).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f (A : Matrix ι ι 𝕜))

/-- The Daleckii–Krein Schur-multiplier continuous `ℝ`-linear map at `A`:
$H \mapsto U (\Gamma(f, A) \odot (U^* H U)) U^*$. -/
def daleckiiKreinCLM (f : ℝ → ℝ) (A : selfAdjoint (Matrix ι ι 𝕜)) :
    selfAdjoint (Matrix ι ι 𝕜) →L[ℝ] Matrix ι ι 𝕜 :=
  let hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
  let U : Matrix ι ι 𝕜 := hA.eigenvectorUnitary
  let Γ : Matrix ι ι ℝ := dividedDiffMatrix f (A : Matrix ι ι 𝕜) hA
  { toFun := fun H ↦ U * (Γ.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (H : Matrix ι ι 𝕜) * U)) * Uᴴ
    map_add' := fun _ _ ↦ by simp only [AddSubgroup.coe_add, mul_add, add_mul, hadamard_add]
    map_smul' := fun r H ↦ by
      have hcoe : ((r • H : selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜) = r • H := rfl
      simp only [hcoe, RingHom.id_apply, mul_smul_comm, smul_mul_assoc, hadamard_smul]
    cont := (continuous_const.matrix_mul (continuous_matrix fun i j ↦ continuous_const.mul
      (((continuous_const.matrix_mul continuous_subtypeVal).matrix_mul
        continuous_const).matrix_elem i j))).matrix_mul continuous_const }

@[simp, grind =] theorem daleckiiKreinCLM_apply (f : ℝ → ℝ) (A H : selfAdjoint (Matrix ι ι 𝕜)) :
    daleckiiKreinCLM f A H =
      let hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
      let U : Matrix ι ι 𝕜 := hA.eigenvectorUnitary
      U * ((dividedDiffMatrix f (A : Matrix ι ι 𝕜) hA).map (algebraMap ℝ 𝕜) ⊙
        (Uᴴ * (H : Matrix ι ι 𝕜) * U)) * Uᴴ := by rfl

private lemma l2_opNorm_hadamard_map_le (Γ : Matrix ι ι ℝ) (M : Matrix ι ι 𝕜)
    {C : ℝ} (hC : 0 ≤ C) (hΓ : ∀ i j, |Γ i j| ≤ C) : open scoped Matrix.Norms.L2Operator in
    ‖Γ.map (algebraMap ℝ 𝕜) ⊙ M‖ ≤ C * (Fintype.card ι : ℝ) * ‖M‖ := by
  open scoped Matrix.Norms.L2Operator in
  refine Matrix.l2_opNorm_def (Γ.map (algebraMap ℝ 𝕜) ⊙ M) ▸
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  change ‖(Γ.map (algebraMap ℝ 𝕜) ⊙ M).toEuclideanLin y‖ ^ 2 ≤ _; rw [EuclideanSpace.norm_sq_eq]
  have hrow (i : ι) : ‖((Γ.map (algebraMap ℝ 𝕜) ⊙ M).toEuclideanLin y).ofLp i‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * (C * ‖M‖) ^ 2 * ‖y‖ ^ 2 :=
    calc _ = ‖∑ j : ι, (Γ i j : 𝕜) * M i j * y.ofLp j‖ ^ 2 := by
            simp [toLpLin_apply, mulVec, dotProduct]
      _ ≤ (∑ j : ι, (C * ‖M‖) * ‖y.ofLp j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            simp only [norm_mul, RCLike.norm_ofReal]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (hΓ i j)
              (norm_apply_le_l2_opNorm M i j) (norm_nonneg _) hC) (norm_nonneg _))) 2
      _ ≤ (∑ _j : ι, (C * ‖M‖) ^ 2) * ∑ j : ι, ‖y.ofLp j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq ..
      _ = _ := by simp [EuclideanSpace.norm_sq_eq]
  exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by simp; ring)

private lemma l2_opNorm_daleckiiKreinCLM_sub_le (f g : ℝ → ℝ) (A : selfAdjoint (Matrix ι ι 𝕜))
    {C : ℝ} (hC : 0 ≤ C) (hfg : ∀ i j,
      let hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
      |dslope f (hA.eigenvalues i) (hA.eigenvalues j) -
        dslope g (hA.eigenvalues i) (hA.eigenvalues j)| ≤ C) :
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
    ‖daleckiiKreinCLM f A - daleckiiKreinCLM g A‖ ≤ C * (Fintype.card ι : ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H ↦ ?_
  set hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
  set U : Matrix ι ι 𝕜 := ↑hA.eigenvectorUnitary
  have hU : U ∈ unitary (Matrix ι ι 𝕜) := hA.eigenvectorUnitary.property
  rw [show (daleckiiKreinCLM f A - daleckiiKreinCLM g A) H = U *
        ((dividedDiffMatrix f (A : Matrix ι ι 𝕜) hA - dividedDiffMatrix g (A : Matrix ι ι 𝕜) hA
          ).map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (H : Matrix ι ι 𝕜) * U)) * Uᴴ by
      change daleckiiKreinCLM f A H - daleckiiKreinCLM g A H = _
      simp only [daleckiiKreinCLM_apply, U]; rw [← sub_mul, ← mul_sub]
      congr 2; ext i j; simp [sub_mul],
    CStarRing.norm_mul_mem_unitary _ (by simpa [star_eq_conjTranspose] using Unitary.star_mem hU),
    CStarRing.norm_mem_unitary_mul _ hU]
  exact (l2_opNorm_hadamard_map_le _ _ hC hfg).trans_eq (by rw [l2_opNorm_conj_unitary hU]; rfl)

private lemma hasFDerivAt_pow_matrix (n : ℕ) (A : Matrix ι ι 𝕜) :
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
    ∃ L : Matrix ι ι 𝕜 →L[ℝ] Matrix ι ι 𝕜, HasFDerivAt (fun X : Matrix ι ι 𝕜 ↦ X ^ n) L A ∧
      ∀ H, L H = ∑ k ∈ Finset.range n, A ^ k * H * A ^ (n - 1 - k) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  refine ⟨(Finset.range n).sum fun k ↦ (ContinuousLinearMap.mul ℝ (Matrix ι ι 𝕜) (A ^ k)).comp
      ((ContinuousLinearMap.mul ℝ (Matrix ι ι 𝕜)).flip (A ^ (n - 1 - k))), ?_,
    fun _ ↦ by simp [Matrix.mul_assoc]⟩
  induction n with
  | zero => simpa only [pow_zero, Finset.range_zero, Finset.sum_empty] using
      hasFDerivAt_const (𝕜 := ℝ) (1 : Matrix ι ι 𝕜) A
  | succ n ih =>
    convert ih.mul' (hasFDerivAt_id (𝕜 := ℝ) A) using 1
    · funext X; exact pow_succ X n
    · refine ContinuousLinearMap.ext fun H ↦ ?_; rw [Finset.sum_range_succ, add_comm]
      simp only [FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, id_eq, Finset.sum_mul,
        Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : 1 ≤ n - k := by have := Finset.mem_range.mp hk; omega
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← pow_succ, Nat.sub_sub, Nat.add_comm 1 k,
        ← Nat.sub_sub, Nat.sub_add_cancel hkn]

private lemma daleckiiKreinCLM_pow_eq_sum (n : ℕ) (A H : selfAdjoint (Matrix ι ι 𝕜)) :
    daleckiiKreinCLM (fun x : ℝ ↦ x ^ n) A H = ∑ k ∈ Finset.range n,
      (A : Matrix ι ι 𝕜) ^ k * (H : Matrix ι ι 𝕜) * (A : Matrix ι ι 𝕜) ^ (n - 1 - k) := by
  set hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
  set U : Matrix ι ι 𝕜 := ↑hA.eigenvectorUnitary
  set D : Matrix ι ι 𝕜 := diagonal (fun i ↦ (hA.eigenvalues i : 𝕜))
  have hApow : ∀ m : ℕ, (A : Matrix ι ι 𝕜) ^ m = U * D ^ m * Uᴴ := fun m ↦ by
    induction m with
    | zero => simp [U, eigUnitary_mul_conj hA]
    | succ m ih =>
      have hA_eq : (A : Matrix ι ι 𝕜) = U * D * Uᴴ := by
        simpa only [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
          Function.comp_def] using hA.spectral_theorem
      rw [pow_succ, pow_succ, ih, hA_eq]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, eigUnitary_conj_mul hA, one_mul, ← Matrix.mul_assoc (D ^ m)]
  rw [show ∑ k ∈ Finset.range n, (A : Matrix ι ι 𝕜) ^ k * (H : Matrix ι ι 𝕜) *
        (A : Matrix ι ι 𝕜) ^ (n - 1 - k) = U * (∑ k ∈ Finset.range n,
        D ^ k * (Uᴴ * (H : Matrix ι ι 𝕜) * U) * D ^ (n - 1 - k)) * Uᴴ by
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hApow k, hApow (n - 1 - k)]; simp [Matrix.mul_assoc]]
  change U * ((dividedDiffMatrix (fun x : ℝ ↦ x ^ n) (A : Matrix ι ι 𝕜) hA).map
    (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (H : Matrix ι ι 𝕜) * U)) * Uᴴ = _
  congr 2; ext i j
  simp only [D, hadamard_apply, map_apply, dividedDiffMatrix_pow, RCLike.algebraMap_eq_ofReal,
    Matrix.sum_apply, diagonal_pow, diagonal_mul, mul_diagonal, Pi.pow_apply, map_sum,
    RCLike.ofReal_mul, RCLike.ofReal_pow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma daleckiiKreinCLM_linear (a b : ℝ) {f g : ℝ → ℝ} (A : selfAdjoint (Matrix ι ι 𝕜))
    (hf : ∀ x, DifferentiableAt ℝ f x) (hg : ∀ x, DifferentiableAt ℝ g x) :
    daleckiiKreinCLM (fun x ↦ a * f x + b * g x) A =
      a • daleckiiKreinCLM f A + b • daleckiiKreinCLM g A := by
  refine ContinuousLinearMap.ext fun H ↦ ?_
  let hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
  let U : Matrix ι ι 𝕜 := hA.eigenvectorUnitary; let M : Matrix ι ι 𝕜 := Uᴴ * (H : Matrix ι ι 𝕜) * U
  change U * ((dividedDiffMatrix (fun x ↦ a * f x + b * g x) (A : Matrix ι ι 𝕜) hA).map
      (algebraMap ℝ 𝕜) ⊙ M) * Uᴴ =
    a • (U * ((dividedDiffMatrix f (A : Matrix ι ι 𝕜) hA).map (algebraMap ℝ 𝕜) ⊙ M) * Uᴴ) +
    b • (U * ((dividedDiffMatrix g (A : Matrix ι ι 𝕜) hA).map (algebraMap ℝ 𝕜) ⊙ M) * Uᴴ)
  rw [← smul_mul_assoc, ← mul_smul_comm, ← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add]
  congr 2; ext i j
  simp only [hadamard_apply, map_apply, dividedDiffMatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, RCLike.algebraMap_eq_ofReal]
  have hd : dslope (fun x ↦ a * f x + b * g x) (hA.eigenvalues i) (hA.eigenvalues j) =
      a * dslope f (hA.eigenvalues i) (hA.eigenvalues j) +
      b * dslope g (hA.eigenvalues i) (hA.eigenvalues j) := by
    rcases eq_or_ne (hA.eigenvalues j) (hA.eigenvalues i) with h | h
    · simp only [h, dslope_same, deriv_fun_add ((hf _).const_mul a) ((hg _).const_mul b),
        deriv_const_mul _ (hf _), deriv_const_mul _ (hg _)]
    · simp only [dslope_of_ne _ h, slope_def_field]; ring
  rw [hd, RCLike.ofReal_add, RCLike.ofReal_mul, RCLike.ofReal_mul, RCLike.real_smul_eq_coe_mul,
    RCLike.real_smul_eq_coe_mul]; ring

private lemma hasFDerivAt_spectralFun_polynomial (p : ℝ[X]) (A : selfAdjoint (Matrix ι ι 𝕜)) :
    HasFDerivAt (spectralFun (fun x : ℝ ↦ p.eval x))
      (daleckiiKreinCLM (fun x : ℝ ↦ p.eval x) A) A := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    · funext X; simp only [Pi.add_apply, spectralFun_def, Polynomial.eval_add]
      exact cfc_add (X : Matrix ι ι 𝕜) _ _ ((X : Matrix ι ι 𝕜).finite_real_spectrum.continuousOn _)
        ((X : Matrix ι ι 𝕜).finite_real_spectrum.continuousOn _)
    · simpa only [Polynomial.eval_add, one_mul, one_smul] using
        daleckiiKreinCLM_linear 1 1 A (fun _ ↦ p.differentiableAt) (fun _ ↦ q.differentiableAt)
  | monomial n c =>
    obtain ⟨L, hL, hL_apply⟩ := hasFDerivAt_pow_matrix n (A : Matrix ι ι 𝕜)
    have hpow : HasFDerivAt (spectralFun (fun x : ℝ ↦ x ^ n))
        (daleckiiKreinCLM (fun x : ℝ ↦ x ^ n) A) A := by
      convert hL.comp A ((selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)).subtypeL.hasFDerivAt (x := A))
        using 1
      · funext X; exact cfc_pow_id (R := ℝ) (X : Matrix ι ι 𝕜) n X.property
      · refine ContinuousLinearMap.ext fun H ↦ ?_
        change daleckiiKreinCLM (fun x : ℝ ↦ x ^ n) A H = L (H : Matrix ι ι 𝕜)
        rw [daleckiiKreinCLM_pow_eq_sum, hL_apply]
    convert hpow.const_smul c using 1
    · funext X; simp only [Pi.smul_apply, spectralFun_def, Polynomial.eval_monomial]
      exact cfc_const_mul c _ (X : Matrix ι ι 𝕜)
        ((X : Matrix ι ι 𝕜).finite_real_spectrum.continuousOn _)
    · simpa only [Polynomial.eval_monomial, zero_mul, add_zero, zero_smul] using
        daleckiiKreinCLM_linear c 0 A (fun _ ↦ differentiableAt_pow n)
          (fun _ ↦ differentiableAt_const 0)

/-- **Daleckii–Krein Fréchet Derivative Theorem (local $C^1$ form)** (Bhatia, *Matrix Analysis*,
Theorem V.3.3). If `f : ℝ → ℝ` is $C^1$ on open convex `s ⊇ spectrum ℝ A`, then `spectralFun f`
has Fréchet derivative `daleckiiKreinCLM f A` at `A`. -/
theorem hasFDerivAt_spectralFun_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 1 f s)
    {A : selfAdjoint (Matrix ι ι 𝕜)} (hspec : spectrum ℝ (A : Matrix ι ι 𝕜) ⊆ s) :
    HasFDerivAt (spectralFun f) (daleckiiKreinCLM f A) A := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  rcases isEmpty_or_nonempty ι with hι | hι
  · convert hasFDerivAt_const (0 : Matrix ι ι 𝕜) A using 1
    · funext _; exact Matrix.ext fun i ↦ hι.elim i
    · exact ContinuousLinearMap.ext fun _ ↦ Matrix.ext fun i ↦ hι.elim i
  set hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
  obtain ⟨ia, -, hia⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
  obtain ⟨ib, -, hib⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
  have hmem (i : ι) := hspec (hA.eigenvalues_mem_spectrum_real i)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hs_open _ (hmem ia)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp hs_open _ (hmem ib)
  let δ : ℝ := min δ₁ δ₂ / 2; have hδ_pos : 0 < δ := by positivity
  let a : ℝ := hA.eigenvalues ia - δ; let b : ℝ := hA.eigenvalues ib + δ
  have hIcc_sub : Set.Icc a b ⊆ s := fun _ hx ↦ hs_conv.ordConnected.out
    (hb₁ <| by rw [Metric.mem_ball, Real.dist_eq, show a - hA.eigenvalues ia = -δ by ring,
      abs_neg, abs_of_pos hδ_pos]; dsimp [δ]; linarith [min_le_left δ₁ δ₂])
    (hb₂ <| by rw [Metric.mem_ball, Real.dist_eq, show b - hA.eigenvalues ib = δ by ring,
      abs_of_pos hδ_pos]; dsimp [δ]; linarith [min_le_right δ₁ δ₂]) hx
  have hab : a ≤ b := by
    linarith [hia.symm.trans_le ((Finset.inf'_le hA.eigenvalues (Finset.mem_univ ia)).trans
      ((Finset.le_sup' hA.eigenvalues (Finset.mem_univ ia)).trans_eq hib))]
  have hderiv_cont : ContinuousOn (deriv f) (Set.Icc a b) :=
    (hf.deriv_of_isOpen hs_open (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.mono hIcc_sub
  choose p hp_deriv hp_val using exists_poly_c1_approx_Icc hs_open hf hIcc_sub
  have heig_mem : ∀ X ∈ Metric.ball A (δ / 2), ∀ i : ι,
      (isHermitian_iff_isSelfAdjoint.mpr X.property).eigenvalues i ∈ Set.Icc a b := fun X hX i ↦ by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hX
    have hweyl := abs_lt.mp <| (abs_eigenvalues_sub_le_l2_opNorm hA
      (isHermitian_iff_isSelfAdjoint.mpr X.property) i).trans_lt hX
    exact ⟨by linarith [hia ▸ Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)],
      by linarith [hib ▸ Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)]⟩
  refine hasFDerivAt_of_tendstoUniformlyOn (l := atTop) (s := Metric.ball A (δ / 2))
    Metric.isOpen_ball (f := fun n X ↦ spectralFun (p n).eval X)
    (f' := fun n X ↦ daleckiiKreinCLM (p n).eval X) ?_
    (fun n X _ ↦ hasFDerivAt_spectralFun_polynomial (p n) X) ?_
    (Metric.mem_ball_self (by positivity))
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_div_lt hε (Nat.cast_nonneg (Fintype.card ι))
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn X hX ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine ((l2_opNorm_daleckiiKreinCLM_sub_le (p n).eval f X (C := 1 / ((n : ℝ) + 1))
      (by positivity) fun i j ↦ ?_).trans_eq (by ring)).trans_lt (hN n hn)
    dsimp only; have hxi := heig_mem X hX i; have hxj := heig_mem X hX j
    have hcont_f : ContinuousOn (fun t : ℝ ↦ deriv f
        ((1 - t) * (isHermitian_iff_isSelfAdjoint.mpr X.property).eigenvalues i +
          t * (isHermitian_iff_isSelfAdjoint.mpr X.property).eigenvalues j)) (Set.Icc 0 1) :=
      hderiv_cont.comp (by fun_prop) fun _ ht ↦ by
        simpa only [smul_eq_mul] using convex_Icc a b hxi hxj (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rw [dslope_eq_integral_of_hasDerivAt (f' := (p n).derivative.eval)
          (fun _ _ ↦ (p n).hasDerivAt _) (by fun_prop),
      dslope_eq_integral_of_contDiffOn hs_open hs_conv hf (hIcc_sub hxi) (hIcc_sub hxj),
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (hcont_f.intervalIntegrable_of_Icc zero_le_one), ← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun _ ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht; rw [Real.norm_eq_abs]
      exact hp_deriv n _ (convex_Icc a b hxi hxj (sub_nonneg.mpr ht.2) ht.1.le (by ring))
      ).trans_eq (by simp)
  · intro X hX; set hX' : (X : Matrix ι ι 𝕜).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr X.property
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_div_lt hε (sub_nonneg.mpr hab); refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, spectralFun_def, spectralFun_def,
      ← cfc_sub (f := (p n).eval) (g := f) (a := (X : Matrix ι ι 𝕜))
        ((X : Matrix ι ι 𝕜).finite_real_spectrum.continuousOn _)
        ((X : Matrix ι ι 𝕜).finite_real_spectrum.continuousOn _),
      hX'.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hX'.eigenvectorUnitary.property),
      CStarRing.norm_mem_unitary_mul _ hX'.eigenvectorUnitary.property, l2_opNorm_diagonal]
    refine ((pi_norm_le_iff_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity))).mpr
      fun i ↦ ?_).trans_lt (hN n hn)
    simpa only [Function.comp_apply, RCLike.norm_ofReal] using hp_val n _ (heig_mem X hX i)

/-- **Daleckii–Krein Fréchet Derivative Theorem (global $C^1$ form)**. -/
theorem hasFDerivAt_spectralFun {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (A : selfAdjoint (Matrix ι ι 𝕜)) : HasFDerivAt (spectralFun f) (daleckiiKreinCLM f A) A :=
  hasFDerivAt_spectralFun_of_contDiffOn isOpen_univ convex_univ hf.contDiffOn (Set.subset_univ _)

/-! ### Section 3: Trace Spectral Function — First Fréchet Derivative -/

/-- The trace spectral function $\Phi_f(A) = \mathrm{tr}(f(A)) = \sum_i f(\lambda_i(A))$. -/
def traceSpectralFun (f : ℝ → ℝ) (A : selfAdjoint (Matrix ι ι 𝕜)) : 𝕜 :=
  (cfc f (A : Matrix ι ι 𝕜)).trace

@[simp, grind =] theorem traceSpectralFun_def (f : ℝ → ℝ) (A : selfAdjoint (Matrix ι ι 𝕜)) :
    traceSpectralFun f A = (cfc f (A : Matrix ι ι 𝕜)).trace := by rfl

theorem traceSpectralFun_eq_sum_eigenvalues (f : ℝ → ℝ) (A : selfAdjoint (Matrix ι ι 𝕜)) :
    traceSpectralFun f A =
      ∑ i : ι, (f ((isHermitian_iff_isSelfAdjoint.mpr A.property).eigenvalues i) : 𝕜) :=
  (isHermitian_iff_isSelfAdjoint.mpr A.property).trace_cfc f

private def matrixTraceCLM : Matrix ι ι 𝕜 →L[ℝ] 𝕜 where
  toFun := Matrix.trace; map_add' := trace_add
  map_smul' _ _ := by simp [RCLike.real_smul_eq_coe_mul]
  cont := by unfold Matrix.trace; fun_prop

private def traceMulLeftCLM : Matrix ι ι 𝕜 →L[ℝ] (selfAdjoint (Matrix ι ι 𝕜) →L[ℝ] 𝕜) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  refine LinearMap.mkContinuous
    { toFun := fun M ↦
        { toFun := fun H ↦ (M * (H : Matrix ι ι 𝕜)).trace
          map_add' := fun _ _ ↦ by simp [mul_add]
          map_smul' := fun r H ↦ by
            change (M * (r • (H : Matrix ι ι 𝕜))).trace = _; simp [RCLike.real_smul_eq_coe_mul]
          cont := (matrixTraceCLM (ι := ι) (𝕜 := 𝕜)).continuous.comp
            (continuous_const.matrix_mul continuous_subtypeVal) }
      map_add' := fun M₁ M₂ ↦ ContinuousLinearMap.ext fun H ↦ by
        change ((M₁ + M₂) * (H : Matrix ι ι 𝕜)).trace = _ + _; simp [add_mul]
      map_smul' := fun r M ↦ ContinuousLinearMap.ext fun H ↦ by
        change ((r • M) * (H : Matrix ι ι 𝕜)).trace = r • _; simp [RCLike.real_smul_eq_coe_mul] }
    (Fintype.card ι : ℝ) fun M ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H ↦ by
      change ‖(M * (H : Matrix ι ι 𝕜)).trace‖ ≤ (Fintype.card ι : ℝ) * ‖M‖ * ‖H‖
      exact (norm_trace_le_card_mul_l2_opNorm _).trans <| by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_mul_le M (H : Matrix ι ι 𝕜))
          (by positivity)

/-- The gradient functional $H \mapsto \mathrm{tr}(f'(A) H)$ of `Matrix.traceSpectralFun f`. -/
def traceSpectralGradCLM (f : ℝ → ℝ) (A : selfAdjoint (Matrix ι ι 𝕜)) :
    selfAdjoint (Matrix ι ι 𝕜) →L[ℝ] 𝕜 := traceMulLeftCLM (spectralFun (deriv f) A)

@[simp, grind =] theorem traceSpectralGradCLM_apply (f : ℝ → ℝ)
    (A H : selfAdjoint (Matrix ι ι 𝕜)) : traceSpectralGradCLM f A H =
      (cfc (deriv f) (A : Matrix ι ι 𝕜) * (H : Matrix ι ι 𝕜)).trace := by rfl

theorem traceSpectralGradCLM_eq_inner (f : ℝ → ℝ) (A H : selfAdjoint (Matrix ι ι 𝕜)) :
    open scoped Matrix.Norms.Frobenius in
    traceSpectralGradCLM f A H = ⟪cfc (deriv f) (A : Matrix ι ι 𝕜), (H : Matrix ι ι 𝕜)⟫_𝕜 := by
  open scoped Matrix.Norms.Frobenius in
  rw [traceSpectralGradCLM_apply, frobenius_inner_eq_trace_conjTranspose_mul,
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate (deriv f) (A : Matrix ι ι 𝕜))]

theorem trace_daleckiiKreinCLM (f : ℝ → ℝ) (A H : selfAdjoint (Matrix ι ι 𝕜)) :
    (daleckiiKreinCLM f A H).trace =
      (cfc (deriv f) (A : Matrix ι ι 𝕜) * (H : Matrix ι ι 𝕜)).trace := by
  set hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
  set U : Matrix ι ι 𝕜 := ↑hA.eigenvectorUnitary
  change (U * ((dividedDiffMatrix f (A : Matrix ι ι 𝕜) hA).map (algebraMap ℝ 𝕜) ⊙
    (Uᴴ * (H : Matrix ι ι 𝕜) * U)) * Uᴴ).trace = _
  rw [trace_mul_cycle, eigUnitary_conj_mul hA, one_mul, hA.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  change _ = (U * diagonal (RCLike.ofReal ∘ deriv f ∘ hA.eigenvalues) * Uᴴ *
    (H : Matrix ι ι 𝕜)).trace
  rw [trace_conj_mul_eq]
  simp only [trace, diag_apply, hadamard_apply, map_apply, dividedDiffMatrix_apply_diag,
    RCLike.algebraMap_eq_ofReal, diagonal_mul, Function.comp_apply]

/-- **First Fréchet derivative of the trace spectral function (local $C^1$ form)**:
$D\Phi_f(A)(H) = \mathrm{tr}(f'(A) H) = \langle f'(A), H \rangle_{\mathrm{F}}$. -/
theorem hasFDerivAt_traceSpectralFun_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 1 f s)
    {A : selfAdjoint (Matrix ι ι 𝕜)} (hspec : spectrum ℝ (A : Matrix ι ι 𝕜) ⊆ s) :
    HasFDerivAt (traceSpectralFun f) (traceSpectralGradCLM f A) A := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  rw [show traceSpectralGradCLM f A =
        (matrixTraceCLM (ι := ι) (𝕜 := 𝕜)).comp (daleckiiKreinCLM f A) from
      ContinuousLinearMap.ext fun H ↦ (trace_daleckiiKreinCLM f A H).symm]
  exact (matrixTraceCLM (ι := ι) (𝕜 := 𝕜)).hasFDerivAt.comp A
    (hasFDerivAt_spectralFun_of_contDiffOn hs_open hs_conv hf hspec)

theorem hasFDerivAt_traceSpectralFun {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (A : selfAdjoint (Matrix ι ι 𝕜)) :
    HasFDerivAt (traceSpectralFun f) (traceSpectralGradCLM f A) A :=
  hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_univ convex_univ hf.contDiffOn
    (Set.subset_univ _)

/-! ### Section 4: Trace Spectral Function — Second Fréchet Derivative & Hessian Bounds -/

/-- The bilinear Hessian $D^2 \Phi_f(A)(G, H) = \mathrm{tr}(D(f')(A)(G) \cdot H)$. -/
def traceSpectralHessianCLM (f : ℝ → ℝ) (A : selfAdjoint (Matrix ι ι 𝕜)) :
    selfAdjoint (Matrix ι ι 𝕜) →L[ℝ] (selfAdjoint (Matrix ι ι 𝕜) →L[ℝ] 𝕜) :=
  (traceMulLeftCLM (ι := ι) (𝕜 := 𝕜)).comp (daleckiiKreinCLM (deriv f) A)

@[simp, grind =] theorem traceSpectralHessianCLM_apply (f : ℝ → ℝ)
    (A G H : selfAdjoint (Matrix ι ι 𝕜)) : traceSpectralHessianCLM f A G H =
      (daleckiiKreinCLM (deriv f) A G * (H : Matrix ι ι 𝕜)).trace := by rfl

/-- Eigenbasis entrywise formula:
$D^2 \Phi_f(A)(G, H) = \sum_{i, j} f'[\lambda_i(A), \lambda_j(A)]
(U^* G U)_{ij} (U^* H U)_{ji}$. -/
theorem traceSpectralHessianCLM_apply_eq_sum (f : ℝ → ℝ) (A G H : selfAdjoint (Matrix ι ι 𝕜)) :
    traceSpectralHessianCLM f A G H =
      let hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
      let U : Matrix ι ι 𝕜 := hA.eigenvectorUnitary
      ∑ i : ι, ∑ j : ι, ((dslope (deriv f) (hA.eigenvalues i) (hA.eigenvalues j) : ℝ) : 𝕜) *
        (Uᴴ * (G : Matrix ι ι 𝕜) * U) i j * (Uᴴ * (H : Matrix ι ι 𝕜) * U) j i := by
  set hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
  set U : Matrix ι ι 𝕜 := ↑hA.eigenvectorUnitary
  change (U * ((dividedDiffMatrix (deriv f) (A : Matrix ι ι 𝕜) hA).map (algebraMap ℝ 𝕜) ⊙
    (Uᴴ * (G : Matrix ι ι 𝕜) * U)) * Uᴴ * (H : Matrix ι ι 𝕜)).trace = _
  rw [trace_conj_mul_eq]
  simp only [trace, diag_apply, Matrix.mul_apply, hadamard_apply, map_apply,
    dividedDiffMatrix_apply, RCLike.algebraMap_eq_ofReal]; rfl

/-- Diagonal quadratic form: $\mathrm{Re}\, D^2 \Phi_f(A)(H, H) =
\sum_{i, j} f'[\lambda_i(A), \lambda_j(A)] \|(U^* H U)_{ij}\|^2$. -/
theorem re_traceSpectralHessianCLM_self_eq_sum (f : ℝ → ℝ) (A H : selfAdjoint (Matrix ι ι 𝕜)) :
    RCLike.re (traceSpectralHessianCLM f A H H) =
      let hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
      let U : Matrix ι ι 𝕜 := hA.eigenvectorUnitary
      ∑ i : ι, ∑ j : ι, dslope (deriv f) (hA.eigenvalues i) (hA.eigenvalues j) *
        ‖(Uᴴ * (H : Matrix ι ι 𝕜) * U) i j‖ ^ 2 := by
  rw [traceSpectralHessianCLM_apply_eq_sum]
  set hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
  set U : Matrix ι ι 𝕜 := ↑hA.eigenvectorUnitary; simp only [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [((isHermitian_conj_unitary U H).apply j i).symm, mul_assoc, RCLike.star_def,
      RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]

theorem traceSpectralHessianCLM_self_real_eq_sum (f : ℝ → ℝ) (A H : selfAdjoint (Matrix ι ι ℝ)) :
    traceSpectralHessianCLM f A H H =
      let hA : (A : Matrix ι ι ℝ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
      let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
      ∑ i : ι, ∑ j : ι, dslope (deriv f) (hA.eigenvalues i) (hA.eigenvalues j) *
        (Uᵀ * (H : Matrix ι ι ℝ) * U) i j ^ 2 := by
  simpa only [RCLike.re_to_real, Real.norm_eq_abs, sq_abs,
    conjTranspose_eq_transpose_of_trivial] using re_traceSpectralHessianCLM_self_eq_sum f A H

/-- **Second Fréchet derivative of the trace spectral function (local $C^2$ form)**. -/
theorem hasFDerivAt_traceSpectralGradCLM_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 2 f s)
    {A : selfAdjoint (Matrix ι ι 𝕜)} (hspec : spectrum ℝ (A : Matrix ι ι 𝕜) ⊆ s) :
    HasFDerivAt (traceSpectralGradCLM f) (traceSpectralHessianCLM f A) A := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  exact (traceMulLeftCLM (ι := ι) (𝕜 := 𝕜)).hasFDerivAt.comp A
    (hasFDerivAt_spectralFun_of_contDiffOn hs_open hs_conv
      (hf.deriv_of_isOpen hs_open (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)) hspec)

theorem hasFDerivAt_traceSpectralGradCLM {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (A : selfAdjoint (Matrix ι ι 𝕜)) :
    HasFDerivAt (traceSpectralGradCLM f) (traceSpectralHessianCLM f A) A :=
  hasFDerivAt_traceSpectralGradCLM_of_contDiffOn isOpen_univ convex_univ hf.contDiffOn
    (Set.subset_univ _)

/-- **Second Fréchet derivative in terms of `fderiv ℝ` (global $C^2$ form)**. -/
theorem hasFDerivAt_fderiv_traceSpectralFun {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (A : selfAdjoint (Matrix ι ι 𝕜)) :
    HasFDerivAt (fderiv ℝ (traceSpectralFun f)) (traceSpectralHessianCLM f A) A := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  exact (hasFDerivAt_traceSpectralGradCLM hf A).congr_of_eventuallyEq <|
    Filter.Eventually.of_forall fun X ↦
      (hasFDerivAt_traceSpectralFun (hf.of_le (by norm_num)) X).fderiv

theorem re_traceSpectralHessianCLM_self_nonneg {f : ℝ → ℝ} {A : selfAdjoint (Matrix ι ι 𝕜)}
    (hnonneg : ∀ i j,
      let hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
      0 ≤ dslope (deriv f) (hA.eigenvalues i) (hA.eigenvalues j))
    (H : selfAdjoint (Matrix ι ι 𝕜)) : 0 ≤ RCLike.re (traceSpectralHessianCLM f A H H) := by
  rw [re_traceSpectralHessianCLM_self_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hnonneg i j) (sq_nonneg _)

private lemma re_trace_cfc_mul_sq_eq_sum (g : ℝ → ℝ) (A H : selfAdjoint (Matrix ι ι 𝕜)) :
    let hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
    let U : Matrix ι ι 𝕜 := hA.eigenvectorUnitary
    RCLike.re (cfc g (A : Matrix ι ι 𝕜) * (H : Matrix ι ι 𝕜) ^ 2).trace =
      ∑ i : ι, g (hA.eigenvalues i) * ∑ j : ι, ‖(Uᴴ * (H : Matrix ι ι 𝕜) * U) i j‖ ^ 2 := by
  set hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
  set U : Matrix ι ι 𝕜 := ↑hA.eigenvectorUnitary; set B : Matrix ι ι 𝕜 := (H : Matrix ι ι 𝕜)
  have hsq : (Uᴴ * B * U) * (Uᴴ * B * U) = Uᴴ * B ^ 2 * U := by
    rw [sq, Matrix.mul_assoc (Uᴴ * B) U, ← Matrix.mul_assoc U (Uᴴ * B), ← Matrix.mul_assoc U Uᴴ,
      eigUnitary_mul_conj hA, one_mul, ← Matrix.mul_assoc (Uᴴ * B), Matrix.mul_assoc Uᴴ]
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  change RCLike.re ((U * diagonal (RCLike.ofReal ∘ g ∘ hA.eigenvalues) * Uᴴ) * B ^ 2).trace = _
  rw [trace_conj_mul_eq, ← hsq]
  simp only [trace, diag_apply, diagonal_mul, Function.comp_apply, map_sum, RCLike.re_ofReal_mul]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (g (hA.eigenvalues i) * ·) ?_
  rw [Matrix.mul_apply, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [((isHermitian_conj_unitary U H).apply j i).symm, RCLike.star_def, RCLike.mul_conj,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Separable trace upper bound: if
$f'[\lambda_i(A), \lambda_j(A)] \le \tfrac{1}{2}(g(\lambda_i(A)) + g(\lambda_j(A)))$, then
$\mathrm{Re}\, D^2 \Phi_f(A)(H, H) \le \mathrm{Re}\,\mathrm{tr}(g(A) H^2)$. -/
theorem re_traceSpectralHessianCLM_self_le_trace_cfc_mul_sq {f g : ℝ → ℝ}
    {A : selfAdjoint (Matrix ι ι 𝕜)}
    (hbound : ∀ i j,
      let hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
      dslope (deriv f) (hA.eigenvalues i) (hA.eigenvalues j) ≤
        (g (hA.eigenvalues i) + g (hA.eigenvalues j)) / 2)
    (H : selfAdjoint (Matrix ι ι 𝕜)) :
    RCLike.re (traceSpectralHessianCLM f A H H) ≤
      RCLike.re (cfc g (A : Matrix ι ι 𝕜) * (H : Matrix ι ι 𝕜) ^ 2).trace := by
  rw [re_traceSpectralHessianCLM_self_eq_sum, re_trace_cfc_mul_sq_eq_sum]
  set hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
  set U : Matrix ι ι 𝕜 := ↑hA.eigenvectorUnitary
  set M : Matrix ι ι 𝕜 := Uᴴ * (H : Matrix ι ι 𝕜) * U
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hbound i j) (sq_nonneg _)).trans_eq ?_
  simp_rw [add_div, add_mul, Finset.sum_add_distrib]
  rw [show ∑ i : ι, ∑ j : ι, g (hA.eigenvalues j) / 2 * ‖M i j‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, g (hA.eigenvalues i) / 2 * ‖M i j‖ ^ 2 by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [M]; rw [((isHermitian_conj_unitary U H).apply j i).symm, norm_star],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Uniform Frobenius upper bound:
$\mathrm{Re}\, D^2 \Phi_f(A)(H, H) \le M \|H\|_{\mathrm{F}}^2$. -/
theorem re_traceSpectralHessianCLM_self_le_const_mul {f : ℝ → ℝ}
    {A : selfAdjoint (Matrix ι ι 𝕜)} {M : ℝ}
    (hM : ∀ i j,
      let hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
      dslope (deriv f) (hA.eigenvalues i) (hA.eigenvalues j) ≤ M)
    (H : selfAdjoint (Matrix ι ι 𝕜)) : open scoped Matrix.Norms.Frobenius in
    RCLike.re (traceSpectralHessianCLM f A H H) ≤ M * ‖(H : Matrix ι ι 𝕜)‖ ^ 2 := by
  have hle := re_traceSpectralHessianCLM_self_le_trace_cfc_mul_sq (f := f) (g := fun _ ↦ M)
    (fun i j ↦ by simpa only [add_self_div_two] using hM i j) H
  have htr : RCLike.re (cfc (fun _ : ℝ ↦ M) (A : Matrix ι ι 𝕜) * (H : Matrix ι ι 𝕜) ^ 2).trace =
      M * RCLike.re ((H : Matrix ι ι 𝕜)ᴴ * (H : Matrix ι ι 𝕜)).trace := by
    have hH : (H : Matrix ι ι 𝕜)ᴴ = H := isHermitian_iff_isSelfAdjoint.mpr H.property
    have hcfc : cfc (fun _ : ℝ ↦ M) (A : Matrix ι ι 𝕜) = algebraMap ℝ (Matrix ι ι 𝕜) M :=
      cfc_const M (A : Matrix ι ι 𝕜) A.property
    rw [hcfc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, trace_smul,
      RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, sq, hH]
  open scoped Matrix.Norms.Frobenius in
  exact (hle.trans_eq htr).trans_eq <| by
    rw [← frobenius_inner_eq_trace_conjTranspose_mul, norm_sq_eq_re_inner (𝕜 := 𝕜)]

/-- Spectral-norm trace upper bound:
$\mathrm{Re}\, D^2 \Phi_f(A)(H, H) \le \|H\|_{2 \to 2}^2 \sum_i g(\lambda_i(A))$. -/
theorem re_traceSpectralHessianCLM_self_le_l2_opNorm_sq_mul {f g : ℝ → ℝ}
    {A : selfAdjoint (Matrix ι ι 𝕜)}
    (hbound : ∀ i j,
      let hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
      dslope (deriv f) (hA.eigenvalues i) (hA.eigenvalues j) ≤
        (g (hA.eigenvalues i) + g (hA.eigenvalues j)) / 2)
    (hg_nonneg : ∀ i,
      let hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
      0 ≤ g (hA.eigenvalues i))
    (H : selfAdjoint (Matrix ι ι 𝕜)) : open scoped Matrix.Norms.L2Operator in
    RCLike.re (traceSpectralHessianCLM f A H H) ≤ ‖(H : Matrix ι ι 𝕜)‖ ^ 2 *
      ∑ i : ι, g ((isHermitian_iff_isSelfAdjoint.mpr A.property).eigenvalues i) := by
  open scoped Matrix.Norms.L2Operator in
  set hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
  set U : Matrix ι ι 𝕜 := ↑hA.eigenvectorUnitary
  set M : Matrix ι ι 𝕜 := Uᴴ * (H : Matrix ι ι 𝕜) * U
  have hrow_le (i : ι) : ∑ j : ι, ‖M i j‖ ^ 2 ≤ ‖(H : Matrix ι ι 𝕜)‖ ^ 2 := by
    rw [show ∑ j : ι, ‖M i j‖ ^ 2 = ‖M.toEuclideanLin (PiLp.single 2 i (1 : 𝕜))‖ ^ 2 by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [ofLp_toLpLin, PiLp.ofLp_single, mulVec_single, MulOpposite.op_one, Pi.smul_apply,
          col_apply, one_smul]
        dsimp only [M]; rw [← (isHermitian_conj_unitary U H).apply i j, norm_star],
      ← l2_opNorm_conj_unitary hA.eigenvectorUnitary.property (H : Matrix ι ι 𝕜)]
    have h := M.l2_opNorm_mulVec (PiLp.single 2 i (1 : 𝕜))
    rw [PiLp.norm_single, norm_one, mul_one] at h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  exact ((re_traceSpectralHessianCLM_self_le_trace_cfc_mul_sq hbound H).trans_eq
    (re_trace_cfc_mul_sq_eq_sum g A H)).trans <|
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow_le i) (hg_nonneg i)).trans_eq
      (by rw [← Finset.sum_mul, mul_comm])
end DaleckiiKrein

/-! ### Section 5: Jordan–Wielandt Hermitian Block Dilation -/

section JordanWielandt
variable {m n 𝕜 : Type*}

section BlockDef
variable {R : Type*} [Zero R] [Star R]
/-- The Jordan–Wielandt Hermitian block dilation
$S(X) = \begin{pmatrix} 0 & X \\ X^* & 0 \end{pmatrix}$ of a rectangular matrix `X`. -/
def blockDilation (X : Matrix m n R) : Matrix (m ⊕ n) (m ⊕ n) R := fromBlocks 0 X Xᴴ 0

theorem blockDilation_def (X : Matrix m n R) : blockDilation X = fromBlocks 0 X Xᴴ 0 := by rfl

@[simp, grind =] theorem blockDilation_apply_inl_inl (X : Matrix m n R) (i j : m) :
    blockDilation X (Sum.inl i) (Sum.inl j) = 0 := by rfl

@[simp, grind =] theorem blockDilation_apply_inl_inr (X : Matrix m n R) (i : m) (j : n) :
    blockDilation X (Sum.inl i) (Sum.inr j) = X i j := by rfl

@[simp, grind =] theorem blockDilation_apply_inr_inl (X : Matrix m n R) (i : n) (j : m) :
    blockDilation X (Sum.inr i) (Sum.inl j) = star (X j i) := by rfl

@[simp, grind =] theorem blockDilation_apply_inr_inr (X : Matrix m n R) (i j : n) :
    blockDilation X (Sum.inr i) (Sum.inr j) = 0 := by rfl
end BlockDef

section BlockAlg
variable {R : Type*} [AddMonoid R] [StarAddMonoid R]
@[simp] theorem blockDilation_zero :
    blockDilation (0 : Matrix m n R) = 0 := by ext (i | i) (j | j) <;> simp

@[simp] theorem blockDilation_add (X Y : Matrix m n R) :
    blockDilation (X + Y) = blockDilation X + blockDilation Y := by ext (i | i) (j | j) <;> simp

@[simp] theorem blockDilation_smul [SMulZeroClass ℝ R] [StarModule ℝ R] (r : ℝ) (X : Matrix m n R) :
    blockDilation (r • X) = r • blockDilation X := by ext (i | i) (j | j) <;> simp [star_smul]

theorem isHermitian_blockDilation (X : Matrix m n R) : (blockDilation X).IsHermitian := by
  simp only [IsHermitian, blockDilation_def, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_conjTranspose]
end BlockAlg
theorem blockDilation_sq {R : Type*} [Semiring R] [Star R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n R) :
    blockDilation X ^ 2 = fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
  simp only [sq, blockDilation_def, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero]

section FrobeniusDilation
open scoped Matrix.Norms.Frobenius
variable [RCLike 𝕜] [Fintype m] [Fintype n]
theorem frobenius_re_inner_blockDilation (X Y : Matrix m n 𝕜) :
    RCLike.re ⟪blockDilation X, blockDilation Y⟫_𝕜 = 2 * RCLike.re ⟪X, Y⟫_𝕜 := by
  rw [frobenius_inner_eq_sum_conj_mul, frobenius_inner_eq_sum_conj_mul]
  simp only [Fintype.sum_sum_type, blockDilation_apply_inl_inl, blockDilation_apply_inl_inr,
    blockDilation_apply_inr_inl, blockDilation_apply_inr_inr, map_zero, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, RCLike.star_def, RingHomCompTriple.comp_apply,
    RingHom.id_apply, map_add, map_sum]
  rw [show ∑ i : n, ∑ j : m, RCLike.re (X j i * (starRingEnd 𝕜) (Y j i)) =
      ∑ i : m, ∑ j : n, RCLike.re ((starRingEnd 𝕜) (X i j) * Y i j) by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← RCLike.conj_re (X i j * (starRingEnd 𝕜) (Y i j)), map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply], two_mul]

theorem frobenius_real_inner_blockDilation (X Y : Matrix m n ℝ) :
    ⟪blockDilation X, blockDilation Y⟫_ℝ = 2 * ⟪X, Y⟫_ℝ := by
  simpa only [RCLike.re_to_real] using frobenius_re_inner_blockDilation X Y

theorem frobenius_norm_sq_blockDilation (X : Matrix m n 𝕜) :
    ‖blockDilation X‖ ^ 2 = 2 * ‖X‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_re_inner_blockDilation]
end FrobeniusDilation

section L2OpNormDilation
open scoped Matrix.Norms.L2Operator
variable [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The Euclidean spectral norm is preserved by block dilation:
$\|S(X)\|_{2\to 2} = \|X\|_{2\to 2}$. -/
@[simp] theorem l2_opNorm_blockDilation (X : Matrix m n 𝕜) : ‖blockDilation X‖ = ‖X‖ := by
  refine le_antisymm (Matrix.l2_opNorm_def (blockDilation X) ▸
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun z ↦
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg X) (norm_nonneg z))).mp ?_)
    (Matrix.l2_opNorm_def X ▸ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
  · let u : EuclideanSpace 𝕜 m := WithLp.toLp 2 fun i ↦ z.ofLp (Sum.inl i)
    let v : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun j ↦ z.ofLp (Sum.inr j)
    change ‖(blockDilation X).toEuclideanLin z‖ ^ 2 ≤ (‖X‖ * ‖z‖) ^ 2
    rw [mul_pow, show ‖z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 by
          simp [u, v, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type],
      show ‖(blockDilation X).toEuclideanLin z‖ ^ 2 =
          ‖X.toEuclideanLin v‖ ^ 2 + ‖Xᴴ.toEuclideanLin u‖ ^ 2 by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fintype.sum_sum_type]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ congrArg (‖·‖ ^ 2) <| by
            simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, v])
          (Finset.sum_congr rfl fun _ _ ↦ congrArg (‖·‖ ^ 2) <| by
            simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, u, conjTranspose_apply]),
      mul_add]
    have hXv : ‖X.toEuclideanLin v‖ ≤ ‖X‖ * ‖v‖ := X.l2_opNorm_mulVec v
    have hXu : ‖Xᴴ.toEuclideanLin u‖ ≤ ‖X‖ * ‖u‖ :=
      (Xᴴ.l2_opNorm_mulVec u).trans_eq (by rw [l2_opNorm_conjTranspose])
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hXv 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hXu 2; rw [mul_pow] at h1 h2; linarith
  · let z : EuclideanSpace 𝕜 (m ⊕ n) := WithLp.toLp 2 (Sum.elim 0 v.ofLp)
    have hz : ‖z‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp [z, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hact : ‖(blockDilation X).toEuclideanLin z‖ = ‖X.toEuclideanLin v‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
          show ∑ j : n, ‖((blockDilation X).toEuclideanLin z).ofLp (Sum.inr j)‖ ^ 2 = 0 from
            Finset.sum_eq_zero fun _ _ ↦ by
              simp [z, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type], add_zero]
        exact Finset.sum_congr rfl fun _ _ ↦ congrArg (‖·‖ ^ 2) <| by
          simp [z, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type]
    change ‖X.toEuclideanLin v‖ ≤ ‖blockDilation X‖ * ‖v‖
    rw [← hact, ← hz]; exact (blockDilation X).l2_opNorm_mulVec z
end L2OpNormDilation
section SpectralDilation
open TauCeti.UnitarilyInvariantSeminorm
variable [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
private lemma isSymmetric_eigenvalues_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {T₁ T₂ : E →ₗ[𝕜] E} (hT : T₁ = T₂)
    (h₁ : T₁.IsSymmetric) (h₂ : T₂.IsSymmetric) {d : ℕ} (hd : Module.finrank 𝕜 E = d) (i : Fin d) :
    h₁.eigenvalues hd i = h₂.eigenvalues hd i := by subst hT; rfl

private lemma cfc_fromBlocks_diag {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (g : ℝ → ℝ) :
    cfc g (fromBlocks A 0 0 B) = fromBlocks (cfc g A) 0 0 (cfc g B) := by
  have hAB : (fromBlocks A 0 0 B).IsHermitian := by
    simp only [IsHermitian, fromBlocks_conjTranspose, hA.eq, hB.eq, conjTranspose_zero]
  let P₁ : Matrix (m ⊕ n) m 𝕜 := Matrix.of fun p j ↦
    Sum.casesOn p (fun i ↦ if i = j then 1 else 0) (fun _ ↦ 0)
  let P₂ : Matrix (m ⊕ n) n 𝕜 := Matrix.of fun p j ↦
    Sum.casesOn p (fun _ ↦ 0) (fun i ↦ if i = j then 1 else 0)
  have hc1 := hAB.cfc_mul_eq_mul_cfc hA (show fromBlocks A 0 0 B * P₁ = P₁ * A by
    ext (i | i) j <;> simp [P₁, Matrix.mul_apply, Fintype.sum_sum_type]) g
  have hc2 := hAB.cfc_mul_eq_mul_cfc hB (show fromBlocks A 0 0 B * P₂ = P₂ * B by
    ext (i | i) j <;> simp [P₂, Matrix.mul_apply, Fintype.sum_sum_type]) g
  ext (i | i) (j | j)
  · simpa [P₁, Matrix.mul_apply, Fintype.sum_sum_type] using congrFun (congrFun hc1 (Sum.inl i)) j
  · simpa [P₂, Matrix.mul_apply, Fintype.sum_sum_type] using congrFun (congrFun hc2 (Sum.inl i)) j
  · simpa [P₁, Matrix.mul_apply, Fintype.sum_sum_type] using congrFun (congrFun hc1 (Sum.inr i)) j
  · simpa [P₂, Matrix.mul_apply, Fintype.sum_sum_type] using congrFun (congrFun hc2 (Sum.inr i)) j

omit [DecidableEq m] in
private lemma trace_cfc_conjTranspose_mul_self (X : Matrix m n 𝕜) (g : ℝ → ℝ) (hg0 : g 0 = 0) :
    (cfc g (Xᴴ * X)).trace =
      (((toEuclideanLin X).singularValues.sum fun _ s ↦ g (s ^ 2) : ℝ) : 𝕜) := by
  classical
  have hG := isHermitian_conjTranspose_mul_self X
  rw [hG.trace_cfc g, ← RCLike.ofReal_sum]; congr 1
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hfin : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  have hgram : (Xᴴ * X).toEuclideanLin = (toEuclideanLin X).adjoint ∘ₗ toEuclideanLin X := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]; ext x; simp [toEuclideanLin]
  rw [← e.sum_comp, show (fun i : Fin (Fintype.card n) ↦ g (hG.eigenvalues (e i))) =
      fun i : Fin (Fintype.card n) ↦ g ((toEuclideanLin X).singularValues i ^ 2) from
    funext fun i ↦ congrArg g <| by
      change hG.eigenvalues₀ (e.symm (e i)) = _
      rw [Equiv.symm_apply_apply, (toEuclideanLin X).sq_singularValues_of_lt hfin i.isLt]
      exact isSymmetric_eigenvalues_congr hgram _ _ hfin i,
    ← (toEuclideanLin X).sum_fin_singularValues (fun s ↦ g (s ^ 2)) (by simpa using hg0)]
  exact (Fintype.sum_equiv (finCongr hfin) _ _ fun _ ↦ rfl).symm

/-- **Trace of an even spectral function on the Jordan–Wielandt block dilation**: for even
$f : \mathbb{R} \to \mathbb{R}$ with $f(0) = 0$, $\mathrm{tr}(f(S(X))) = 2\sum_i f(\sigma_i(X))$. -/
theorem trace_cfc_blockDilation_of_even (X : Matrix m n 𝕜) {f : ℝ → ℝ}
    (heven : ∀ x, f (-x) = f x) (hf0 : f 0 = 0) : (cfc f (blockDilation X)).trace =
      ((2 * (toEuclideanLin X).singularValues.sum fun _ s ↦ f s : ℝ) : 𝕜) := by
  let g : ℝ → ℝ := fun t ↦ f (Real.sqrt t); have hg0 : g 0 = 0 := by simp [g, hf0]
  have hsq : ((toEuclideanLin X).singularValues.sum fun _ s ↦ g (s ^ 2)) =
      (toEuclideanLin X).singularValues.sum fun _ s ↦ f s := Finsupp.sum_congr fun i _ ↦ by
    simp [g, Real.sqrt_sq ((toEuclideanLin X).singularValues_nonneg i)]
  rw [cfc_congr (f := f) (g := fun x ↦ g (x ^ 2)) fun x _ ↦ by
        rcases le_total 0 x with h | h
        · simp [g, Real.sqrt_sq_eq_abs, abs_of_nonneg h]
        · simp [g, Real.sqrt_sq_eq_abs, abs_of_nonpos h, heven],
    cfc_comp_pow g 2 (blockDilation X) (((blockDilation X).finite_real_spectrum.image _
      ).continuousOn _) (isHermitian_blockDilation X).isSelfAdjoint,
    blockDilation_sq, cfc_fromBlocks_diag (isHermitian_mul_conjTranspose_self X)
      (isHermitian_conjTranspose_mul_self X) g,
    show (fromBlocks (cfc g (X * Xᴴ)) 0 0 (cfc g (Xᴴ * X))).trace =
        (cfc g (X * Xᴴ)).trace + (cfc g (Xᴴ * X)).trace by
      simp only [trace, diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂],
    show X * Xᴴ = Xᴴᴴ * Xᴴ by rw [conjTranspose_conjTranspose],
    trace_cfc_conjTranspose_mul_self Xᴴ g hg0, trace_cfc_conjTranspose_mul_self X g hg0,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint, hsq,
    ← RCLike.ofReal_add, two_mul]

/-- For any Hermitian matrix `B`, its nuclear norm equals `RCLike.re (cfc abs B).trace`. -/
theorem nuclear_toEuclideanLin_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) :
    nuclear 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι) (toEuclideanLin B) =
      RCLike.re (cfc (abs : ℝ → ℝ) B).trace := by
  rw [show cfc (abs : ℝ → ℝ) B = cfc Real.sqrt (Bᴴ * B) by
      rw [hB.eq, ← sq, cfc_congr (f := (abs : ℝ → ℝ)) (g := fun x : ℝ ↦ Real.sqrt (x ^ 2))
          (fun x _ ↦ (Real.sqrt_sq_eq_abs x).symm),
        cfc_comp_pow Real.sqrt 2 B ((B.finite_real_spectrum.image _).continuousOn _)
          hB.isSelfAdjoint],
    trace_cfc_conjTranspose_mul_self B Real.sqrt Real.sqrt_zero, RCLike.ofReal_re, nuclear_apply]
  exact Finsupp.sum_congr fun i _ ↦ (Real.sqrt_sq ((toEuclideanLin B).singularValues_nonneg i)).symm

/-- **Nuclear norm of the Jordan–Wielandt block dilation**: $\|S(X)\|_1 = 2 \|X\|_1$. -/
theorem nuclear_toEuclideanLin_blockDilation (X : Matrix m n 𝕜) :
    nuclear 𝕜 (EuclideanSpace 𝕜 (m ⊕ n)) (EuclideanSpace 𝕜 (m ⊕ n))
      (toEuclideanLin (blockDilation X)) =
      2 * nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) (toEuclideanLin X) := by
  rw [nuclear_toEuclideanLin_of_isHermitian (isHermitian_blockDilation X),
    trace_cfc_blockDilation_of_even X abs_neg abs_zero, RCLike.ofReal_re, nuclear_apply]
  exact congrArg (2 * ·) <| Finsupp.sum_congr fun i _ ↦
    abs_of_nonneg ((toEuclideanLin X).singularValues_nonneg i)
end SpectralDilation
end JordanWielandt
end
end Matrix
