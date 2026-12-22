module

public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Matrix.Basic

/-!
# Algebraic Dual Polynomial Functionals and $d$-Orthogonality

This module develops the algebraic calculus of univariate polynomial linear functionals over a
commutative ring `R`, including left polynomial multiplication, distributional differentiation and
its Leibniz rule, matrix multiplication on $d$-tuples of functionals, monic degree-graded sequences
and their canonical dual sequences, Maroni's finite dual-expansion lemma, and $d$-orthogonality.

## Main declarations

* `Polynomial.leftMulFunctional`, `Polynomial.distributionalDeriv`,
  `Polynomial.distributionalDeriv_leftMulFunctional`, `Polynomial.matMulFunctional`,
  `Polynomial.normalizedDerivSeq`: algebraic operations on `R[X] →ₗ[R] R` and normalized
  derivatives of polynomial sequences over `ℚ`-algebras.
* `Polynomial.IsMonicDegSeq`, `Polynomial.IsDualSeq`, `Polynomial.linearMap_ext_of_isMonicDegSeq`,
  `Polynomial.dual_unique`, `Polynomial.dualFunctionalOfMonic`,
  `Polynomial.exists_isDualSeq_of_isMonicDegSeq`: monic degree-graded polynomial sequences and
  constructive existence and uniqueness of their dual sequences.
* `Polynomial.distributionalDeriv_isDualSeq`, `Polynomial.eq_sum_isDualSeq_of_forall_ge`,
  `Polynomial.exists_eq_sum_isDualSeq_iff`: dual sequence of normalized derivatives and Maroni's
  finite dual-expansion lemma.
* `Polynomial.IsDOrthogonal`, `Polynomial.isDOrthogonal_iff_X_pow`: Maroni–Van Iseghem
  $d$-orthogonality and its monomial characterization.
* `Polynomial.evalCoeffFunctional`, `Polynomial.isDualSeq_X_pow_evalCoeffFunctional`,
  `Polynomial.distributionalDeriv_evalCoeffFunctional_zero`, `Polynomial.not_isDualSeq_zero`,
  `Polynomial.shiftDOrthogonalPoly`, `Polynomial.isDOrthogonal_shiftDOrthogonalPoly`: positive
  and negative witnesses in Lean with standard axioms.

## References

* Khalfa Douak, Pascal Maroni, *On a new class of 2-orthogonal polynomials, II : The integral
  representations*, arXiv:2212.11949 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open PaperLib.Polynomial

noncomputable section

namespace Polynomial

/-! ### 1. Left Multiplication, Distributional Derivative, and Matrix Action -/

section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- Left multiplication of a polynomial linear functional `u : R[X] →ₗ[R] R` by `h : R[X]`,
defined by `⟨h u, f⟩ = ⟨u, h f⟩`. -/
def leftMulFunctional (h : R[X]) (u : R[X] →ₗ[R] R) : R[X] →ₗ[R] R :=
  u.comp (LinearMap.mulLeft R h)

/-- Definitional unfolding of `leftMulFunctional`. -/
theorem leftMulFunctional_def (h : R[X]) (u : R[X] →ₗ[R] R) :
    leftMulFunctional h u = u.comp (LinearMap.mulLeft R h) := rfl

/-- Evaluation of `leftMulFunctional h u` on `f : R[X]`. -/
@[simp, grind =]
theorem leftMulFunctional_apply (h : R[X]) (u : R[X] →ₗ[R] R) (f : R[X]) :
    leftMulFunctional h u f = u (h * f) := rfl

/-- Left multiplication by `1` acts as the identity on polynomial linear functionals. -/
@[simp]
theorem leftMulFunctional_one (u : R[X] →ₗ[R] R) : leftMulFunctional 1 u = u := by
  ext f; simp

/-- Left multiplication by `0` annihilates every polynomial linear functional. -/
@[simp]
theorem leftMulFunctional_zero (u : R[X] →ₗ[R] R) : leftMulFunctional 0 u = 0 := by
  ext f; simp

/-- Left multiplication by any polynomial annihilates the zero functional. -/
@[simp]
theorem leftMulFunctional_zero_right (h : R[X]) :
    leftMulFunctional h (0 : R[X] →ₗ[R] R) = 0 := by
  ext f; simp

/-- Left multiplication is associative: `leftMulFunctional (h * g) u =
leftMulFunctional h (leftMulFunctional g u)`. -/
theorem leftMulFunctional_mul (h g : R[X]) (u : R[X] →ₗ[R] R) :
    leftMulFunctional (h * g) u = leftMulFunctional h (leftMulFunctional g u) := by
  ext f; simp [mul_left_comm, mul_assoc]

/-- Left multiplication distributes over addition in the polynomial factor. -/
theorem leftMulFunctional_add_left (h g : R[X]) (u : R[X] →ₗ[R] R) :
    leftMulFunctional (h + g) u = leftMulFunctional h u + leftMulFunctional g u := by
  ext f; simp [add_mul]

/-- Left multiplication distributes over addition in the functional argument. -/
theorem leftMulFunctional_add_right (h : R[X]) (u v : R[X] →ₗ[R] R) :
    leftMulFunctional h (u + v) = leftMulFunctional h u + leftMulFunctional h v := by
  ext f; simp

/-- Left multiplication commutes with scalar multiplication in the polynomial factor. -/
theorem leftMulFunctional_smul_left (c : R) (h : R[X]) (u : R[X] →ₗ[R] R) :
    leftMulFunctional (c • h) u = c • leftMulFunctional h u := by
  ext f; simp

/-- Left multiplication commutes with scalar multiplication in the functional argument. -/
theorem leftMulFunctional_smul_right (c : R) (h : R[X]) (u : R[X] →ₗ[R] R) :
    leftMulFunctional h (c • u) = c • leftMulFunctional h u := by
  ext f; simp

/-- Matrix multiplication of a `d × d` matrix of polynomials `Φ` on a `d`-tuple of linear
functionals `U`, sending `i` to `∑ j, leftMulFunctional (Φ i j) (U j)`. -/
def matMulFunctional {d : ℕ} (Φ : Matrix (Fin d) (Fin d) R[X])
    (U : Fin d → (R[X] →ₗ[R] R)) : Fin d → (R[X] →ₗ[R] R) :=
  fun i ↦ ∑ j : Fin d, leftMulFunctional (Φ i j) (U j)

/-- Definitional unfolding of `matMulFunctional`. -/
theorem matMulFunctional_def {d : ℕ} (Φ : Matrix (Fin d) (Fin d) R[X])
    (U : Fin d → (R[X] →ₗ[R] R)) :
    matMulFunctional Φ U = fun i ↦ ∑ j : Fin d, leftMulFunctional (Φ i j) (U j) := rfl

/-- Componentwise evaluation of `matMulFunctional`. -/
@[simp, grind =]
theorem matMulFunctional_apply {d : ℕ} (Φ : Matrix (Fin d) (Fin d) R[X])
    (U : Fin d → (R[X] →ₗ[R] R)) (i : Fin d) :
    matMulFunctional Φ U i = ∑ j : Fin d, leftMulFunctional (Φ i j) (U j) := rfl

/-- Pointwise polynomial evaluation of `matMulFunctional Φ U i f`. -/
theorem matMulFunctional_apply_eval {d : ℕ} (Φ : Matrix (Fin d) (Fin d) R[X])
    (U : Fin d → (R[X] →ₗ[R] R)) (i : Fin d) (f : R[X]) :
    matMulFunctional Φ U i f = ∑ j : Fin d, U j (Φ i j * f) := by
  simp [matMulFunctional_apply]

/-- The identity matrix acts as the identity on tuples of polynomial linear functionals. -/
@[simp]
theorem matMulFunctional_one {d : ℕ} (U : Fin d → (R[X] →ₗ[R] R)) :
    matMulFunctional (1 : Matrix (Fin d) (Fin d) R[X]) U = U := by
  funext i
  refine LinearMap.ext fun f ↦ ?_
  rw [matMulFunctional_apply_eval]
  simp [Matrix.one_apply, apply_ite]

/-- Matrix multiplication of polynomial matrices corresponds to composition of
`matMulFunctional`. -/
theorem matMulFunctional_mul {d : ℕ} (Φ Ψ : Matrix (Fin d) (Fin d) R[X])
    (U : Fin d → (R[X] →ₗ[R] R)) :
    matMulFunctional (Φ * Ψ) U = matMulFunctional Φ (matMulFunctional Ψ U) := by
  funext i
  refine LinearMap.ext fun f ↦ ?_
  simp only [matMulFunctional_apply_eval, Matrix.mul_apply, Finset.sum_mul, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, mul_left_comm]

end CommSemiring

section CommRing
variable {R : Type*} [CommRing R]

/-- The distributional derivative `u'` of a polynomial linear functional `u : R[X] →ₗ[R] R`,
defined by `⟨u', f⟩ = -⟨u, f'⟩`. -/
def distributionalDeriv (u : R[X] →ₗ[R] R) : R[X] →ₗ[R] R :=
  -(u.comp (derivative : R[X] →ₗ[R] R[X]))

/-- Definitional unfolding of `distributionalDeriv`. -/
theorem distributionalDeriv_def (u : R[X] →ₗ[R] R) :
    distributionalDeriv u = -(u.comp (derivative : R[X] →ₗ[R] R[X])) := rfl

/-- Evaluation of `distributionalDeriv u` on a polynomial `f`. -/
@[simp, grind =]
theorem distributionalDeriv_apply (u : R[X] →ₗ[R] R) (f : R[X]) :
    distributionalDeriv u f = -(u (derivative f)) := rfl

/-- Distributional differentiation is additive. -/
theorem distributionalDeriv_add (u v : R[X] →ₗ[R] R) :
    distributionalDeriv (u + v) = distributionalDeriv u + distributionalDeriv v := by
  refine LinearMap.ext fun f ↦ ?_
  simp [add_comm]

/-- Distributional differentiation commutes with `R`-scalar multiplication. -/
theorem distributionalDeriv_smul (c : R) (u : R[X] →ₗ[R] R) :
    distributionalDeriv (c • u) = c • distributionalDeriv u := by
  ext f; simp

/-- The distributional derivative of the zero functional is zero. -/
@[simp]
theorem distributionalDeriv_zero :
    distributionalDeriv (0 : R[X] →ₗ[R] R) = 0 := by
  ext f; simp

/-- **Distributional Leibniz rule**: `(h u)' = h u' + h' u`. -/
theorem distributionalDeriv_leftMulFunctional (h : R[X]) (u : R[X] →ₗ[R] R) :
    distributionalDeriv (leftMulFunctional h u) =
      leftMulFunctional h (distributionalDeriv u) + leftMulFunctional (derivative h) u := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [distributionalDeriv_apply, leftMulFunctional_apply, LinearMap.add_apply,
    derivative_mul, map_add]
  abel

/-- Over a `ℚ`-algebra `R`, the normalized derivative sequence `Q n = (n + 1)⁻¹ • P' (n + 1)`. -/
def normalizedDerivSeq [Algebra ℚ R] (P : ℕ → R[X]) (n : ℕ) : R[X] :=
  algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • derivative (P (n + 1))

/-- Definitional unfolding of `normalizedDerivSeq`. -/
theorem normalizedDerivSeq_def [Algebra ℚ R] (P : ℕ → R[X]) (n : ℕ) :
    normalizedDerivSeq P n = algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • derivative (P (n + 1)) := rfl

/-- Clearing the denominator `(n + 1)⁻¹` from `normalizedDerivSeq`:
`(n + 1) • Q n = (P (n + 1))'`. -/
theorem natCast_add_one_smul_normalizedDerivSeq [Algebra ℚ R] (P : ℕ → R[X]) (n : ℕ) :
    (n + 1 : R) • normalizedDerivSeq P n = derivative (P (n + 1)) := by
  rw [normalizedDerivSeq_def, smul_smul]
  have hcast : (n + 1 : R) = algebraMap ℚ R (n + 1 : ℚ) := by simp
  rw [hcast, ← map_mul, mul_inv_cancel₀ (by positivity), map_one, one_smul]

end CommRing

/-! ### 2. Monic Degree-Graded Sequences and Dual Sequences -/

section MonicDegSeq
variable {R : Type*} [Semiring R]

/-- A polynomial sequence `P : ℕ → R[X]` is monic degree-graded if each `P n` is monic and
has `natDegree` equal to `n`. -/
def IsMonicDegSeq (P : ℕ → R[X]) : Prop :=
  ∀ n : ℕ, (P n).Monic ∧ (P n).natDegree = n

/-- Definitional unfolding of `IsMonicDegSeq`. -/
theorem isMonicDegSeq_def (P : ℕ → R[X]) :
    IsMonicDegSeq P = ∀ n : ℕ, (P n).Monic ∧ (P n).natDegree = n := rfl

/-- Characterization of `IsMonicDegSeq`. -/
@[simp, grind =]
theorem isMonicDegSeq_iff {P : ℕ → R[X]} :
    IsMonicDegSeq P ↔ ∀ n : ℕ, (P n).Monic ∧ (P n).natDegree = n := Iff.rfl

namespace IsMonicDegSeq

variable {P : ℕ → R[X]} (hP : IsMonicDegSeq P)
include hP

/-- Each polynomial `P n` in a monic degree-graded sequence is monic. -/
theorem monic (n : ℕ) : (P n).Monic := (hP n).1

/-- Each polynomial `P n` in a monic degree-graded sequence has `natDegree = n`. -/
theorem natDegree (n : ℕ) : (P n).natDegree = n := (hP n).2

/-- The existence of a monic degree-graded sequence forces `R` to be nontrivial. -/
theorem nontrivial : Nontrivial R := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h1 := hP.natDegree 1
  rw [Subsingleton.elim (P 1) 0, natDegree_zero] at h1
  exact one_ne_zero h1.symm

/-- Every polynomial `P n` in a monic degree-graded sequence is nonzero. -/
theorem ne_zero (n : ℕ) : P n ≠ 0 :=
  have := hP.nontrivial
  (hP.monic n).ne_zero

/-- Every polynomial `P n` has leading coefficient `1`. -/
theorem leadingCoeff (n : ℕ) : (P n).leadingCoeff = 1 :=
  (hP.monic n).leadingCoeff

/-- The `n`-th coefficient of `P n` is `1`. -/
theorem coeff_self (n : ℕ) : (P n).coeff n = 1 := by
  have h := (hP.monic n).coeff_natDegree
  rwa [hP.natDegree n] at h

/-- All coefficients of `P n` above degree `n` vanish. -/
theorem coeff_eq_zero_of_lt {n k : ℕ} (hnk : n < k) : (P n).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt ((hP.natDegree n).symm ▸ hnk)

/-- The degree-zero polynomial `P 0` is `1`. -/
theorem zero_eq_one : P 0 = 1 :=
  eq_one_of_monic_natDegree_zero (hP.monic 0) (hP.natDegree 0)

/-- The `WithBot ℕ`-valued degree of `P n` is `n`. -/
theorem degree_eq (n : ℕ) : (P n).degree = n :=
  (degree_eq_natDegree (hP.ne_zero n)).trans (congrArg Nat.cast (hP.natDegree n))

end IsMonicDegSeq

end MonicDegSeq

section MonicDegSeqRing
variable {R : Type*} [Ring R]

/-- Uniqueness of coefficients in an `R`-linear combination of `{P 0, ..., P (N - 1)}`. -/
theorem IsMonicDegSeq.eq_of_sum_range_eq {P : ℕ → R[X]} (hP : IsMonicDegSeq P)
    {N : ℕ} {c d : ℕ → R}
    (h : ∑ k ∈ Finset.range N, c k • P k = ∑ k ∈ Finset.range N, d k • P k) :
    ∀ k < N, c k = d k := by
  induction N with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    have hcoeff := congrArg (lcoeff R m) h
    simp only [Finset.sum_range_succ, map_add, map_smul, lcoeff_apply, smul_eq_mul,
      hP.coeff_self, mul_one] at hcoeff
    have hlow : ∀ c' : ℕ → R, (∑ k ∈ Finset.range m, c' k • P k).coeff m = 0 := fun c' ↦ by
      rw [← lcoeff_apply, map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [map_smul, lcoeff_apply, smul_eq_mul,
        hP.coeff_eq_zero_of_lt (Finset.mem_range.mp hk), mul_zero]
    rw [hlow c, hlow d, zero_add, zero_add] at hcoeff
    have hsum : ∑ k ∈ Finset.range m, c k • P k = ∑ k ∈ Finset.range m, d k • P k := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact add_right_cancel h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hsum k hlt
    · exact hcoeff

/-- Every polynomial `f` with `f.degree < N` (including `f = 0` for any `N`) is a finite
`R`-linear combination of `P 0, ..., P (N - 1)`. -/
theorem IsMonicDegSeq.exists_sum_repr {P : ℕ → R[X]} (hP : IsMonicDegSeq P)
    {f : R[X]} {N : ℕ} (hf : f.degree < N) :
    ∃ c : ℕ → R, f = ∑ k ∈ Finset.range N, c k • P k := by
  induction N generalizing f with
  | zero =>
    have hf0 : f = 0 := by
      by_contra hne
      have h0 : ((0 : ℕ) : WithBot ℕ) ≤ f.degree := by
        rw [degree_eq_natDegree hne]
        exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
      exact absurd (lt_of_le_of_lt h0 hf) (lt_irrefl _)
    exact ⟨fun _ ↦ 0, by simp [hf0]⟩
  | succ n ih =>
    let a : R := f.coeff n
    let g : R[X] := f - a • P n
    have hg_deg : g.degree < n := by
      rw [degree_lt_iff_coeff_zero]
      intro k hk
      simp only [g, coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [hP.coeff_self, mul_one, sub_self]
      · have hfk : f.coeff k = 0 := coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hf (WithBot.coe_le_coe.mpr (Nat.succ_le_of_lt hlt)))
        have hPk : (P n).coeff k = 0 := hP.coeff_eq_zero_of_lt hlt
        rw [hfk, hPk, mul_zero, sub_zero]
    obtain ⟨c', hc'⟩ := ih hg_deg
    refine ⟨fun k ↦ if k = n then a else c' k, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [ite_eq_left rfl]
    have hsum : ∑ k ∈ Finset.range n, (if k = n then a else c' k) • P k = g := by
      rw [hc']
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hk))]
    rw [hsum]
    simp [g]

end MonicDegSeqRing

section NormalizedDerivMonic
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Over a `ℚ`-algebra `R`, the normalized derivative sequence of a monic degree-graded
sequence is again monic degree-graded. -/
theorem IsMonicDegSeq.normalizedDerivSeq {P : ℕ → R[X]} (hP : IsMonicDegSeq P) :
    IsMonicDegSeq (Polynomial.normalizedDerivSeq P) := by
  have := hP.nontrivial
  intro n
  have hcoeff_n : (Polynomial.normalizedDerivSeq P n).coeff n = 1 := by
    rw [normalizedDerivSeq_def, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_derivative,
      hP.coeff_self, one_mul]
    have hcast : (n + 1 : R) = algebraMap ℚ R (n + 1 : ℚ) := by simp
    rw [hcast, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hdeg_le : (Polynomial.normalizedDerivSeq P n).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [normalizedDerivSeq_def, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_derivative,
      hP.coeff_eq_zero_of_lt (Nat.succ_lt_succ hk), zero_mul, mul_zero]
  have hdeg : (Polynomial.normalizedDerivSeq P n).natDegree = n := by
    refine le_antisymm hdeg_le (le_natDegree_of_ne_zero ?_)
    rw [hcoeff_n]
    exact one_ne_zero
  refine ⟨?_, hdeg⟩
  rw [Monic, _root_.Polynomial.leadingCoeff, hdeg, hcoeff_n]

end NormalizedDerivMonic

section DualSeq
variable {R : Type*} [CommRing R]

/-- A sequence of linear functionals `u : ℕ → (R[X] →ₗ[R] R)` is dual to `P : ℕ → R[X]` if
`⟨u n, P m⟩ = δ_{n, m}` for all `n, m : ℕ`. -/
def IsDualSeq (P : ℕ → R[X]) (u : ℕ → (R[X] →ₗ[R] R)) : Prop :=
  ∀ n m : ℕ, u n (P m) = if n = m then 1 else 0

/-- Definitional unfolding of `IsDualSeq`. -/
theorem isDualSeq_def (P : ℕ → R[X]) (u : ℕ → (R[X] →ₗ[R] R)) :
    IsDualSeq P u = ∀ n m : ℕ, u n (P m) = if n = m then 1 else 0 := rfl

/-- Characterization of `IsDualSeq`. -/
@[simp, grind =]
theorem isDualSeq_iff {P : ℕ → R[X]} {u : ℕ → (R[X] →ₗ[R] R)} :
    IsDualSeq P u ↔ ∀ n m : ℕ, u n (P m) = if n = m then 1 else 0 := Iff.rfl

/-- Diagonal evaluation of a dual sequence: `⟨u n, P n⟩ = 1`. -/
theorem IsDualSeq.apply_self {P : ℕ → R[X]} {u : ℕ → (R[X] →ₗ[R] R)}
    (hu : IsDualSeq P u) (n : ℕ) : u n (P n) = 1 := by
  simpa using hu n n

/-- Off-diagonal evaluation of a dual sequence: `⟨u n, P m⟩ = 0` for `n ≠ m`. -/
theorem IsDualSeq.apply_ne {P : ℕ → R[X]} {u : ℕ → (R[X] →ₗ[R] R)}
    (hu : IsDualSeq P u) {n m : ℕ} (hnm : n ≠ m) : u n (P m) = 0 := by
  simpa [hnm] using hu n m

/-- Evaluating `u k` on a finite `R`-linear combination `∑ j ∈ Finset.range N, c j • P j`
extracts `c k` for `k < N` and gives `0` for `N ≤ k`. -/
theorem IsDualSeq.apply_sum_range {P : ℕ → R[X]} {u : ℕ → (R[X] →ₗ[R] R)}
    (hu : IsDualSeq P u) (c : ℕ → R) (N k : ℕ) :
    u k (∑ j ∈ Finset.range N, c j • P j) = if k < N then c k else 0 := by
  simp only [map_sum, map_smul, smul_eq_mul, hu k]
  by_cases hk : k < N
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := fun h ↦ hk (h ▸ Finset.mem_range.mp hj)
    simp [hjk]

/-- Two `R`-linear functionals on `R[X]` agree if and only if they agree on all elements of a
monic degree-graded sequence `P`. -/
theorem linearMap_ext_of_isMonicDegSeq {P : ℕ → R[X]} (hP : IsMonicDegSeq P)
    {L₁ L₂ : R[X] →ₗ[R] R} (h : ∀ n : ℕ, L₁ (P n) = L₂ (P n)) : L₁ = L₂ := by
  refine LinearMap.ext fun f ↦ ?_
  have hf : f.degree < (f.natDegree + 1 : ℕ) := by
    by_cases hf0 : f = 0
    · subst hf0; simp
    · rw [degree_eq_natDegree hf0]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  obtain ⟨c, hc⟩ := hP.exists_sum_repr hf
  rw [hc]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h k]

/-- Expansion of any polynomial `f` with `f.degree < N` in a monic degree-graded sequence `P`
with coefficients given by the dual sequence `u`. -/
theorem IsDualSeq.eq_sum_range_of_degree_lt {P : ℕ → R[X]} (hP : IsMonicDegSeq P)
    {u : ℕ → (R[X] →ₗ[R] R)} (hu : IsDualSeq P u) {f : R[X]} {N : ℕ} (hf : f.degree < N) :
    f = ∑ k ∈ Finset.range N, u k f • P k := by
  obtain ⟨c, hc⟩ := hP.exists_sum_repr hf
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hc, hu.apply_sum_range c N k, ite_eq_left (Finset.mem_range.mp hk)]

/-- Uniqueness of the dual sequence attached to a monic degree-graded sequence. -/
theorem dual_unique {P : ℕ → R[X]} (hP : IsMonicDegSeq P)
    {u v : ℕ → (R[X] →ₗ[R] R)} (hu : IsDualSeq P u) (hv : IsDualSeq P v) : u = v := by
  funext n
  exact linearMap_ext_of_isMonicDegSeq hP fun m ↦ (hu n m).trans (hv n m).symm

/-- Moment values `⟨u n, X ^ m⟩` defining the canonical dual functional of a monic
degree-graded sequence `P` by strong recursion on `m`. -/
def dualMoment (P : ℕ → R[X]) (n : ℕ) : ℕ → R :=
  WellFounded.fix Nat.lt_wfRel.wf fun m rec ↦
    if m < n then 0
    else if m = n then 1
    else - ∑ j ∈ (Finset.range m).attach,
      (P m).coeff j.val * rec j.val (Finset.mem_range.mp j.property)

private theorem dualMoment_eq (P : ℕ → R[X]) (n m : ℕ) :
    dualMoment P n m =
      if m < n then 0
      else if m = n then 1
      else - ∑ j ∈ Finset.range m, (P m).coeff j * dualMoment P n j := by
  conv_lhs => rw [dualMoment, WellFounded.fix_eq]
  split_ifs with h1 h2
  · rfl
  · rfl
  · congr 1
    rw [← Finset.sum_attach (Finset.range m)]
    rfl

/-- Canonical dual linear functional `u_n` attached to a monic degree-graded sequence `P`. -/
def dualFunctionalOfMonic (P : ℕ → R[X]) (n : ℕ) : R[X] →ₗ[R] R :=
  momentFunctional (dualMoment P n)

/-- Definitional unfolding of `dualFunctionalOfMonic`. -/
theorem dualFunctionalOfMonic_def (P : ℕ → R[X]) (n : ℕ) :
    dualFunctionalOfMonic P n = momentFunctional (dualMoment P n) := rfl

/-- Evaluation of `dualFunctionalOfMonic P n` on monomials `X ^ m`. -/
@[simp, grind =]
theorem dualFunctionalOfMonic_X_pow (P : ℕ → R[X]) (n m : ℕ) :
    dualFunctionalOfMonic P n (X ^ m) = dualMoment P n m :=
  momentFunctional_X_pow _ m

/-- `dualFunctionalOfMonic P` is a dual sequence whenever `P` is monic degree-graded. -/
theorem isDualSeq_dualFunctionalOfMonic {P : ℕ → R[X]} (hP : IsMonicDegSeq P) :
    IsDualSeq P (dualFunctionalOfMonic P) := by
  intro n m
  have hPm : P m = ∑ j ∈ Finset.range (m + 1), C ((P m).coeff j) * X ^ j :=
    as_sum_range_C_mul_X_pow' (P m) (Nat.lt_succ_of_le (hP.natDegree m).le)
  have heval : dualFunctionalOfMonic P n (P m) =
      (∑ j ∈ Finset.range m, (P m).coeff j * dualMoment P n j) + dualMoment P n m := by
    conv_lhs => rw [hPm]
    simp only [map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul, dualFunctionalOfMonic_X_pow]
    rw [Finset.sum_range_succ, hP.coeff_self, one_mul]
  rw [heval]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne', dualMoment_eq, ite_eq_left hlt, add_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [dualMoment_eq, ite_eq_left ((Finset.mem_range.mp hj).trans hlt), mul_zero]
  · rw [ite_eq_left rfl, dualMoment_eq, ite_eq_right (lt_irrefl m), ite_eq_left rfl]
    have hzero : ∑ j ∈ Finset.range m, (P m).coeff j * dualMoment P m j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [dualMoment_eq, ite_eq_left (Finset.mem_range.mp hj), mul_zero]
    rw [hzero, zero_add]
  · rw [ite_eq_right hgt.ne, dualMoment_eq, ite_eq_right (not_lt_of_gt hgt),
      ite_eq_right hgt.ne', add_neg_cancel]

/-- Constructive existence of a dual sequence for any monic degree-graded sequence `P`. -/
theorem exists_isDualSeq_of_isMonicDegSeq {P : ℕ → R[X]} (hP : IsMonicDegSeq P) :
    ∃ u : ℕ → (R[X] →ₗ[R] R), IsDualSeq P u :=
  ⟨dualFunctionalOfMonic P, isDualSeq_dualFunctionalOfMonic hP⟩

/-! ### 3. Derivative of Dual Sequences and Maroni's Finite Dual-Expansion Lemma -/

/-- **Dual sequence of normalized derivatives**: over a `ℚ`-algebra `R`, if `u` is dual to `P`
and `v` is dual to `normalizedDerivSeq P`, then `v' n = -(n + 1) • u (n + 1)`. -/
theorem distributionalDeriv_isDualSeq [Algebra ℚ R] {P : ℕ → R[X]} (hP : IsMonicDegSeq P)
    {u v : ℕ → (R[X] →ₗ[R] R)} (hu : IsDualSeq P u)
    (hv : IsDualSeq (normalizedDerivSeq P) v) (n : ℕ) :
    distributionalDeriv (v n) = -((n + 1 : R) • u (n + 1)) := by
  refine linearMap_ext_of_isMonicDegSeq hP fun k ↦ ?_
  cases k with
  | zero =>
    rw [distributionalDeriv_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
      hu.apply_ne (Nat.succ_ne_zero n), mul_zero, neg_zero, hP.zero_eq_one, derivative_one,
      map_zero, neg_zero]
  | succ m =>
    simp only [distributionalDeriv_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
      ← natCast_add_one_smul_normalizedDerivSeq, map_smul, hv n m, hu (n + 1) (m + 1)]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [hnm]

/-- **Maroni's finite dual-expansion lemma (explicit form)**: if `u` is dual to a monic
degree-graded sequence `P` and `L (P n) = 0` for all `n ≥ m`, then
`L = ∑ ν ∈ Finset.range m, L (P ν) • u ν`. -/
theorem eq_sum_isDualSeq_of_forall_ge {P : ℕ → R[X]} (hP : IsMonicDegSeq P)
    {u : ℕ → (R[X] →ₗ[R] R)} (hu : IsDualSeq P u) {L : R[X] →ₗ[R] R} {m : ℕ}
    (hL : ∀ n ≥ m, L (P n) = 0) :
    L = ∑ ν ∈ Finset.range m, L (P ν) • u ν := by
  refine linearMap_ext_of_isMonicDegSeq hP fun k ↦ ?_
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, hu _ k]
  by_cases hkm : k < m
  · rw [Finset.sum_eq_single k]
    · simp
    · intro ν _ hνk; simp [hνk]
    · intro hk; exact absurd (Finset.mem_range.mpr hkm) hk
  · have hm_le : m ≤ k := Nat.le_of_not_lt hkm
    rw [hL k hm_le]
    symm
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    have hνk : ν ≠ k := Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hν) hm_le)
    simp [hνk]

/-- **Maroni's finite dual-expansion lemma (characterization)**: for `1 ≤ m`, a functional `L`
satisfies `L (P (m - 1)) ≠ 0` and `L (P n) = 0` for all `n ≥ m` if and only if
`L = ∑ ν ∈ Finset.range m, c ν • u ν` for some scalars `c` with `c (m - 1) ≠ 0`. -/
theorem exists_eq_sum_isDualSeq_iff {P : ℕ → R[X]} (hP : IsMonicDegSeq P)
    {u : ℕ → (R[X] →ₗ[R] R)} (hu : IsDualSeq P u) {L : R[X] →ₗ[R] R} {m : ℕ} (hm : 1 ≤ m) :
    (L (P (m - 1)) ≠ 0 ∧ ∀ n ≥ m, L (P n) = 0) ↔
      ∃ c : ℕ → R, c (m - 1) ≠ 0 ∧ L = ∑ ν ∈ Finset.range m, c ν • u ν := by
  constructor
  · rintro ⟨hm1, hge⟩
    exact ⟨fun ν ↦ L (P ν), hm1, eq_sum_isDualSeq_of_forall_ge hP hu hge⟩
  · rintro ⟨c, hcm, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        hu _ (m - 1)]
      rw [Finset.sum_eq_single (m - 1)]
      · simpa using hcm
      · intro ν _ hν; simp [hν]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · intro n hn
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, hu _ n]
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      have hνn : ν ≠ n := Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hν) hn)
      simp [hνn]

/-! ### 4. $d$-Orthogonality and Monomial Equivalence -/

/-- A polynomial sequence `P : ℕ → R[X]` is **$d$-orthogonal** (`d ≥ 1`) with respect to a
$d$-tuple of functionals `U : Fin d → (R[X] →ₗ[R] R)` if `P` is monic degree-graded,
`⟨U r, P m * P n⟩ = 0` whenever `d * n + r < m`, and `⟨U r, P (d * n + r) * P n⟩ ≠ 0` for
all `r : Fin d` and `n : ℕ`. -/
def IsDOrthogonal (d : ℕ) (P : ℕ → R[X]) (U : Fin d → (R[X] →ₗ[R] R)) : Prop :=
  1 ≤ d ∧ IsMonicDegSeq P ∧
    (∀ r : Fin d, ∀ m n : ℕ, d * n + (r : ℕ) < m → U r (P m * P n) = 0) ∧
    ∀ r : Fin d, ∀ n : ℕ, U r (P (d * n + (r : ℕ)) * P n) ≠ 0

/-- Definitional unfolding of `IsDOrthogonal`. -/
theorem isDOrthogonal_def (d : ℕ) (P : ℕ → R[X]) (U : Fin d → (R[X] →ₗ[R] R)) :
    IsDOrthogonal d P U = (1 ≤ d ∧ IsMonicDegSeq P ∧
      (∀ r : Fin d, ∀ m n : ℕ, d * n + (r : ℕ) < m → U r (P m * P n) = 0) ∧
      ∀ r : Fin d, ∀ n : ℕ, U r (P (d * n + (r : ℕ)) * P n) ≠ 0) := rfl

/-- Characterization of `IsDOrthogonal`. -/
@[simp, grind =]
theorem isDOrthogonal_iff {d : ℕ} {P : ℕ → R[X]} {U : Fin d → (R[X] →ₗ[R] R)} :
    IsDOrthogonal d P U ↔ 1 ≤ d ∧ IsMonicDegSeq P ∧
      (∀ r : Fin d, ∀ m n : ℕ, d * n + (r : ℕ) < m → U r (P m * P n) = 0) ∧
      ∀ r : Fin d, ∀ n : ℕ, U r (P (d * n + (r : ℕ)) * P n) ≠ 0 := Iff.rfl

private theorem isDOrthogonal_ortho_iff_X_pow {d : ℕ} {P : ℕ → R[X]} (hP : IsMonicDegSeq P)
    {U : Fin d → (R[X] →ₗ[R] R)} :
    (∀ r : Fin d, ∀ m n : ℕ, d * n + (r : ℕ) < m → U r (P m * P n) = 0) ↔
      (∀ r : Fin d, ∀ m n : ℕ, d * m + (r : ℕ) < n → U r (X ^ m * P n) = 0) := by
  have := hP.nontrivial
  constructor
  · intro h r m n hmn
    have hdeg : (X ^ m : R[X]).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)
    obtain ⟨c, hc⟩ := hP.exists_sum_repr hdeg
    rw [hc, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkn : d * k + (r : ℕ) < n := lt_of_le_of_lt (by gcongr) hmn
    rw [smul_mul_assoc, map_smul, mul_comm (P k) (P n), h r n k hkn, smul_zero]
  · intro h r m n hnm
    have hPn : P n = ∑ k ∈ Finset.range (n + 1), C ((P n).coeff k) * X ^ k :=
      as_sum_range_C_mul_X_pow' (P n) (Nat.lt_succ_of_le (hP.natDegree n).le)
    rw [hPn, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkm : d * k + (r : ℕ) < m := lt_of_le_of_lt (by gcongr) hnm
    rw [← smul_eq_C_mul, mul_smul_comm, map_smul, mul_comm (P m) (X ^ k), h r k m hkm, smul_zero]

/-- **Monomial equivalence for $d$-orthogonality**: `IsDOrthogonal d P U` holds if and only if
`1 ≤ d`, `IsMonicDegSeq P`, `⟨U r, X ^ m * P n⟩ = 0` for all `d * m + r < n`, and
`⟨U r, X ^ n * P (d * n + r)⟩ ≠ 0` for all `r : Fin d` and `n : ℕ`. -/
theorem isDOrthogonal_iff_X_pow {d : ℕ} {P : ℕ → R[X]} {U : Fin d → (R[X] →ₗ[R] R)} :
    IsDOrthogonal d P U ↔ 1 ≤ d ∧ IsMonicDegSeq P ∧
      (∀ r : Fin d, ∀ m n : ℕ, d * m + (r : ℕ) < n → U r (X ^ m * P n) = 0) ∧
      ∀ r : Fin d, ∀ n : ℕ, U r (X ^ n * P (d * n + (r : ℕ))) ≠ 0 := by
  rw [isDOrthogonal_iff]
  refine and_congr_right fun hd ↦ and_congr_right fun hP ↦ ?_
  have hortho := isDOrthogonal_ortho_iff_X_pow hP (U := U)
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨hortho.mp h1, fun r n ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hortho.mpr h1, fun r n ↦ ?_⟩⟩
  · have hdeg : (P n - X ^ n).degree < (n : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]
      intro k hk
      rw [coeff_sub, coeff_X_pow]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [hP.coeff_self, ite_eq_left rfl, sub_self]
      · rw [hP.coeff_eq_zero_of_lt hlt, ite_eq_right hlt.ne', sub_self]
    obtain ⟨c, hc⟩ := hP.exists_sum_repr hdeg
    have hdiff : U r (P (d * n + (r : ℕ)) * (P n - X ^ n)) = 0 := by
      rw [hc, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hlt : d * k + (r : ℕ) < d * n + (r : ℕ) := by
        have := Nat.mul_lt_mul_of_pos_left hkn (Nat.pos_of_ne_zero (by omega : d ≠ 0))
        omega
      rw [mul_smul_comm, map_smul, h1 r (d * n + (r : ℕ)) k hlt, smul_zero]
    rw [mul_sub, map_sub, sub_eq_zero, mul_comm (P (d * n + (r : ℕ))) (X ^ n)] at hdiff
    rw [← hdiff]
    exact h2 r n
  · have hdeg : (P n - X ^ n).degree < (n : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]
      intro k hk
      rw [coeff_sub, coeff_X_pow]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [hP.coeff_self, ite_eq_left rfl, sub_self]
      · rw [hP.coeff_eq_zero_of_lt hlt, ite_eq_right hlt.ne', sub_self]
    obtain ⟨c, hc⟩ := hP.exists_sum_repr hdeg
    have hdiff : U r (P (d * n + (r : ℕ)) * (P n - X ^ n)) = 0 := by
      rw [hc, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hlt : d * k + (r : ℕ) < d * n + (r : ℕ) := by
        have := Nat.mul_lt_mul_of_pos_left hkn (Nat.pos_of_ne_zero (by omega : d ≠ 0))
        omega
      rw [mul_smul_comm, map_smul, (hortho.mpr h1) r (d * n + (r : ℕ)) k hlt, smul_zero]
    rw [mul_sub, map_sub, sub_eq_zero, mul_comm (P (d * n + (r : ℕ))) (X ^ n)] at hdiff
    rw [hdiff]
    exact h2 r n

end DualSeq

/-! ### 5. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Coefficient-extraction functional `f ↦ f.coeff n` on `R[X]`. -/
def evalCoeffFunctional {R : Type*} [Semiring R] (n : ℕ) : R[X] →ₗ[R] R :=
  lcoeff R n

/-- Definitional unfolding of `evalCoeffFunctional`. -/
theorem evalCoeffFunctional_def {R : Type*} [Semiring R] (n : ℕ) :
    (evalCoeffFunctional n : R[X] →ₗ[R] R) = lcoeff R n := rfl

/-- Evaluation of `evalCoeffFunctional n` on `f : R[X]` extracts `f.coeff n`. -/
@[simp, grind =]
theorem evalCoeffFunctional_apply {R : Type*} [Semiring R] (n : ℕ) (f : R[X]) :
    evalCoeffFunctional n f = f.coeff n := rfl

/-- Positive witness: over any nontrivial semiring `R`, the monomial basis `n ↦ X ^ n` is
monic degree-graded. -/
theorem isMonicDegSeq_X_pow {R : Type*} [Semiring R] [Nontrivial R] :
    IsMonicDegSeq (fun n : ℕ ↦ (X ^ n : R[X])) :=
  fun n ↦ ⟨monic_X_pow n, natDegree_X_pow n⟩

/-- Positive witness: `evalCoeffFunctional` is the dual sequence to the monomial basis `X ^ n`. -/
theorem isDualSeq_X_pow_evalCoeffFunctional {R : Type*} [CommRing R] :
    IsDualSeq (fun n : ℕ ↦ (X ^ n : R[X])) (evalCoeffFunctional (R := R)) := by
  intro n m
  simp [coeff_X_pow]

/-- Distributional derivative of `evalCoeffFunctional n`:
`(evalCoeffFunctional n)' = -((n + 1 : R) • evalCoeffFunctional (n + 1))`. -/
theorem distributionalDeriv_evalCoeffFunctional {R : Type*} [CommRing R] (n : ℕ) :
    distributionalDeriv (evalCoeffFunctional (R := R) n) =
      -((n + 1 : R) • evalCoeffFunctional (R := R) (n + 1)) := by
  ext f
  simp [coeff_derivative, mul_comm]

/-- Concrete witness for the monomial dual basis: `(u_0)' = -u_1`. -/
theorem distributionalDeriv_evalCoeffFunctional_zero {R : Type*} [CommRing R] :
    distributionalDeriv (evalCoeffFunctional (R := R) 0) =
      -(evalCoeffFunctional (R := R) 1) := by
  simpa using distributionalDeriv_evalCoeffFunctional (R := R) 0

/-- Negative witness: over a nontrivial commutative ring, the zero sequence of functionals is
never dual to any polynomial sequence. -/
theorem not_isDualSeq_zero {R : Type*} [CommRing R] [Nontrivial R] (P : ℕ → R[X]) :
    ¬ IsDualSeq P (0 : ℕ → (R[X] →ₗ[R] R)) := fun h ↦
  one_ne_zero (h 0 0).symm

/-- Negative witness: `IsDOrthogonal 0` is impossible because `d ≥ 1` is required. -/
theorem not_isDOrthogonal_zero_dim {R : Type*} [CommRing R] (P : ℕ → R[X])
    (U : Fin 0 → (R[X] →ₗ[R] R)) : ¬ IsDOrthogonal 0 P U :=
  fun h ↦ Nat.not_succ_le_zero 0 h.1

/-- Negative witness: the zero $d$-tuple of functionals is never $d$-orthogonal. -/
theorem not_isDOrthogonal_zero_tuple {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (P : ℕ → R[X]) : ¬ IsDOrthogonal d P (0 : Fin d → (R[X] →ₗ[R] R)) := by
  intro h
  have hne := h.2.2.2 ⟨0, hd⟩ 0
  simp at hne

/-- Monic $d$-orthogonal Faber/shift-recurrence sequence over `R` defined by
`P n = X ^ n` for `n ≤ d` and `P (n + 1) = X * P n - P (n - d)` for `n ≥ d`. -/
def shiftDOrthogonalPoly {R : Type*} [CommRing R] (d n : ℕ) : R[X] :=
  if _ : n ≤ d then X ^ n
  else X * shiftDOrthogonalPoly d (n - 1) - shiftDOrthogonalPoly d (n - (d + 1))
termination_by n
decreasing_by all_goals omega

private theorem shiftDOrthogonalPoly_of_le {R : Type*} [CommRing R] {d n : ℕ} (hn : n ≤ d) :
    shiftDOrthogonalPoly (R := R) d n = X ^ n := by
  rw [shiftDOrthogonalPoly, dite_eq_left hn]

private theorem shiftDOrthogonalPoly_of_gt {R : Type*} [CommRing R] {d n : ℕ} (hn : d < n) :
    shiftDOrthogonalPoly (R := R) d n =
      X * shiftDOrthogonalPoly d (n - 1) - shiftDOrthogonalPoly d (n - (d + 1)) := by
  conv_lhs => rw [shiftDOrthogonalPoly]
  rw [dite_eq_right (not_le_of_gt hn)]

private theorem shiftDOrthogonalPoly_X_mul {R : Type*} [CommRing R] {d : ℕ} (m : ℕ) :
    X * shiftDOrthogonalPoly (R := R) d m =
      if m < d then shiftDOrthogonalPoly d (m + 1)
      else shiftDOrthogonalPoly d (m + 1) + shiftDOrthogonalPoly d (m - d) := by
  split_ifs with hmd
  · rw [shiftDOrthogonalPoly_of_le hmd.le, shiftDOrthogonalPoly_of_le (by omega), pow_succ']
  · have hgt : d < m + 1 := by omega
    rw [shiftDOrthogonalPoly_of_gt hgt]
    simp only [Nat.add_sub_cancel, show m + 1 - (d + 1) = m - d by omega]
    ring

/-- For every `d ≥ 1` and nontrivial commutative ring `R`, `shiftDOrthogonalPoly d` is
monic degree-graded. -/
theorem isMonicDegSeq_shiftDOrthogonalPoly {R : Type*} [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 1 ≤ d) : IsMonicDegSeq (shiftDOrthogonalPoly (R := R) d) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n ≤ d
    · rw [shiftDOrthogonalPoly_of_le hn]
      exact ⟨monic_X_pow n, natDegree_X_pow n⟩
    · have hgt : d < n := Nat.lt_of_not_le hn
      rw [shiftDOrthogonalPoly_of_gt hgt]
      have ih1 := ih (n - 1) (by omega)
      have ih2 := ih (n - (d + 1)) (by omega)
      have hX_monic : (X * shiftDOrthogonalPoly (R := R) d (n - 1)).Monic :=
        monic_X.mul ih1.1
      have hX_deg : (X * shiftDOrthogonalPoly (R := R) d (n - 1)).natDegree = n := by
        rw [natDegree_X_mul ih1.1.ne_zero, ih1.2]
        omega
      have hX_deg_bot : (X * shiftDOrthogonalPoly (R := R) d (n - 1)).degree = (n : WithBot ℕ) := by
        rw [degree_eq_natDegree hX_monic.ne_zero, hX_deg]
      have hlt : (shiftDOrthogonalPoly (R := R) d (n - (d + 1))).degree <
          (X * shiftDOrthogonalPoly (R := R) d (n - 1)).degree := by
        rw [hX_deg_bot]
        exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by rw [ih2.2]; omega))
      refine ⟨hX_monic.sub_of_left hlt, ?_⟩
      have hdeg_eq : (X * shiftDOrthogonalPoly (R := R) d (n - 1) -
            shiftDOrthogonalPoly (R := R) d (n - (d + 1))).degree =
          (X * shiftDOrthogonalPoly (R := R) d (n - 1)).degree :=
        degree_sub_eq_left_of_degree_lt hlt
      rw [hX_deg_bot] at hdeg_eq
      exact natDegree_eq_of_degree_eq_some hdeg_eq

private theorem dualFunctionalOfMonic_shiftDOrthogonalPoly_X_pow {R : Type*} [CommRing R]
    [Nontrivial R] {d : ℕ} (hd : 1 ≤ d) (r : Fin d) (n : ℕ) :
    (∀ m : ℕ, d * n + (r : ℕ) < m →
      dualFunctionalOfMonic (shiftDOrthogonalPoly (R := R) d) r.val
        (X ^ n * shiftDOrthogonalPoly d m) = 0) ∧
    dualFunctionalOfMonic (shiftDOrthogonalPoly (R := R) d) r.val
      (X ^ n * shiftDOrthogonalPoly d (d * n + (r : ℕ))) = 1 := by
  have hP := isMonicDegSeq_shiftDOrthogonalPoly (R := R) hd
  have hu := isDualSeq_dualFunctionalOfMonic hP
  induction n with
  | zero =>
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · simpa using hu.apply_ne (show r.val ≠ m by omega)
    · simpa using hu.apply_self r.val
  | succ k ih =>
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [mul_add, mul_one] at hm
      rw [pow_succ, mul_assoc, shiftDOrthogonalPoly_X_mul m]
      split_ifs with hmd
      · exfalso; have := r.isLt; omega
      · rw [mul_add, map_add, ih.1 (m + 1) (by omega), ih.1 (m - d) (by omega), add_zero]
    · have hge : ¬ d * (k + 1) + (r : ℕ) < d :=
        not_lt.mpr (le_trans (Nat.le_mul_of_pos_right d (Nat.succ_pos k)) (Nat.le_add_right _ _))
      have hsub : d * (k + 1) + (r : ℕ) - d = d * k + (r : ℕ) := by
        rw [mul_add, mul_one, add_assoc, add_comm d (r : ℕ), ← add_assoc, Nat.add_sub_cancel]
      have hlt : d * k + (r : ℕ) < d * (k + 1) + (r : ℕ) + 1 := by
        rw [mul_add, mul_one]; omega
      rw [pow_succ, mul_assoc, shiftDOrthogonalPoly_X_mul, ite_eq_right hge, mul_add, map_add,
        ih.1 (d * (k + 1) + (r : ℕ) + 1) hlt, hsub, ih.2, zero_add]

/-- Positive witness: for every `d ≥ 1` and nontrivial commutative ring `R`,
`shiftDOrthogonalPoly d` is `d`-orthogonal with respect to the first `d` canonical dual
functionals `r ↦ dualFunctionalOfMonic (shiftDOrthogonalPoly d) r.1`. -/
theorem isDOrthogonal_shiftDOrthogonalPoly {R : Type*} [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 1 ≤ d) :
    IsDOrthogonal d (shiftDOrthogonalPoly (R := R) d)
      (fun r : Fin d ↦ dualFunctionalOfMonic (shiftDOrthogonalPoly d) r.val) := by
  rw [isDOrthogonal_iff_X_pow]
  refine ⟨hd, isMonicDegSeq_shiftDOrthogonalPoly hd,
    fun r m n hmn ↦ (dualFunctionalOfMonic_shiftDOrthogonalPoly_X_pow hd r m).1 n hmn,
    fun r n ↦ ?_⟩
  rw [(dualFunctionalOfMonic_shiftDOrthogonalPoly_X_pow hd r n).2]
  exact one_ne_zero

/-- Concrete 2-orthogonal witness over `ℚ`. -/
theorem isDOrthogonal_two_shiftDOrthogonalPoly_rat :
    IsDOrthogonal 2 (shiftDOrthogonalPoly (R := ℚ) 2)
      (fun r : Fin 2 ↦ dualFunctionalOfMonic (shiftDOrthogonalPoly 2) r.val) :=
  isDOrthogonal_shiftDOrthogonalPoly (by decide)

end Witnesses

end Polynomial

end
