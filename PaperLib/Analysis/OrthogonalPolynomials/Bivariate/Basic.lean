module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Bivariate Orthogonal Polynomial Systems: Monomial Shifts, Monic Systems, and Weights

Foundational algebraic and measure-theoretic infrastructure for bivariate orthogonal polynomial
systems on measurable planar domains `Ω ⊆ ℝ × ℝ` with respect to nonnegative weight functions `W`.

## Main declarations

* **Monomial basis & shifts**: `BivariateOrthogonal.bivariateXVec`,
  `BivariateOrthogonal.totalDegree_bivariateXVec`,
  `BivariateOrthogonal.linearIndependent_bivariateXVec`,
  `BivariateOrthogonal.bivariateShiftMat₁`, `BivariateOrthogonal.bivariateShiftMat₂`,
  `BivariateOrthogonal.bivariateShiftMat`, `BivariateOrthogonal.bivariateShiftMat_mul_transpose`,
  `BivariateOrthogonal.bivariateShiftMat_rank`,
  `BivariateOrthogonal.bivariateShiftMat_mulVec_bivariateXVec`.
* **Monic systems**: `BivariateOrthogonal.IsBivariateMonicPS`,
  `BivariateOrthogonal.isBivariateMonicPS_def`, `BivariateOrthogonal.isBivariateMonicPS_zero`,
  `BivariateOrthogonal.isBivariateMonicPS_bivariateXVec`,
  `BivariateOrthogonal.IsBivariateMonicPS.totalDegree_eq`,
  `BivariateOrthogonal.IsBivariateMonicPS.ne_zero`,
  `BivariateOrthogonal.IsBivariateMonicPS.mem_restrictTotalDegree`,
  `BivariateOrthogonal.IsBivariateMonicPS.exists_sum_repr`,
  `BivariateOrthogonal.IsBivariateMonicPS.leading_linearComb_ne_zero`,
  `BivariateOrthogonal.IsBivariateMonicPS.sum_eq_zero_iff`.
* **Evaluation, weights, & MOPS**: `BivariateOrthogonal.eval2Prod`,
  `BivariateOrthogonal.continuous_eval2Prod`, `BivariateOrthogonal.measurable_eval2Prod`,
  `BivariateOrthogonal.bivariateInner`, `BivariateOrthogonal.bivariateGram`,
  `BivariateOrthogonal.IsBivariateWeight`,
  `BivariateOrthogonal.isBivariateWeight_of_nonneg_pos_integral`,
  `BivariateOrthogonal.IsBivariateMonicOPS`,
  `BivariateOrthogonal.IsBivariateMonicOPS.bivariateGram_eq`,
  `BivariateOrthogonal.IsBivariateMonicOPS.bivariateGram_ne`,
  `BivariateOrthogonal.IsBivariateMonicOPS.bivariateInner_eval_mul_eq_zero_of_totalDegree_lt`,
  `BivariateOrthogonal.IsBivariateMonicOPS.bivariateGram_linear_map_left`,
  `BivariateOrthogonal.IsBivariateMonicOPS.bivariateGram_linear_map_right`,
  `BivariateOrthogonal.IsBivariateMonicOPS.isUnit_gram`,
  `BivariateOrthogonal.IsBivariateMonicOPS.gram_mul_gram_inv`,
  `BivariateOrthogonal.IsBivariateMonicOPS.exists_sum_repr`,
  `BivariateOrthogonal.IsBivariateMonicOPS.eq_sum_proj`, and witnesses
  `BivariateOrthogonal.isBivariateWeight_Icc_unitSquare`,
  `BivariateOrthogonal.exists_isBivariateMonicOPS`,
  `BivariateOrthogonal.not_isBivariateWeight_zero`,
  `BivariateOrthogonal.not_isBivariateMonicOPS_zero_weight`.

## Source correspondence

Standard bivariate orthogonal polynomial framework (Dunkl–Xu, Ch. 3; Branquinho–Foulquié
Moreno–Pérez, Section 2).

## References

* Amílcar Branquinho, Ana Foulquié Moreno, Teresa E. Pérez, *Quadratic decomposition of
  bivariate orthogonal polynomials*, arXiv:2202.09575 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Finset MeasureTheory MvPolynomial
open scoped Matrix

namespace BivariateOrthogonal

private lemma mem_restrictTotalDegree_biv {R : Type*} [CommSemiring R] {m : ℕ}
    {p : MvPolynomial (Fin 2) R} : p ∈ restrictTotalDegree (Fin 2) R m ↔ p.totalDegree ≤ m :=
  MvPolynomial.mem_restrictTotalDegree (Fin 2) m p

private lemma restrictTotalDegree_mono_biv {R : Type*} [CommSemiring R] {m n : ℕ} (h : m ≤ n) :
    restrictTotalDegree (Fin 2) R m ≤ restrictTotalDegree (Fin 2) R n :=
  fun _ hp ↦ mem_restrictTotalDegree_biv.2 ((mem_restrictTotalDegree_biv.1 hp).trans h)

/-! ### 1. Canonical Bivariate Monomial Basis and Shift Matrices -/

section BivariateMonomialBasis

/-- Canonical degree-`n` bivariate monomial vector `[X₀^n, X₀^(n-1) X₁, ..., X₁^n]`. -/
@[expose] def bivariateXVec (R : Type*) [CommSemiring R] (n : ℕ) :
    Fin (n + 1) → MvPolynomial (Fin 2) R :=
  fun j ↦ X 0 ^ (n - j.val) * X 1 ^ j.val

theorem bivariateXVec_def (R : Type*) [CommSemiring R] (n : ℕ) :
    bivariateXVec R n = fun j ↦ X 0 ^ (n - j.val) * X 1 ^ j.val := rfl

@[simp, grind =] theorem bivariateXVec_apply {R : Type*} [CommSemiring R] (n : ℕ)
    (j : Fin (n + 1)) : bivariateXVec R n j = X 0 ^ (n - j.val) * X 1 ^ j.val := rfl

/-- At degree `0`, `bivariateXVec R 0 0 = 1`. -/
theorem bivariateXVec_zero {R : Type*} [CommSemiring R] : bivariateXVec R 0 0 = 1 := by simp

private def bivarExp (n : ℕ) (j : Fin (n + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (n - j.val) + Finsupp.single 1 j.val

private lemma bivarExp_sum (n : ℕ) (j : Fin (n + 1)) : (bivarExp n j).sum (fun _ e ↦ e) = n := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp [bivarExp]; omega

private lemma bivarExp_injective :
    Function.Injective (fun p : (m : ℕ) × Fin (m + 1) ↦ bivarExp p.1 p.2) := by
  rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ h
  have h0 : m₁ - j₁.val = m₂ - j₂.val := by simpa [bivarExp] using congrArg (fun f ↦ f 0) h
  have h1 : j₁.val = j₂.val := by simpa [bivarExp] using congrArg (fun f ↦ f 1) h
  have hm : m₁ = m₂ := by omega
  subst hm; congr 1; exact Fin.ext h1

private lemma bivariateXVec_eq_bivarExp {R : Type*} [CommSemiring R] (n : ℕ)
    (j : Fin (n + 1)) : bivariateXVec R n j = monomial (bivarExp n j) 1 := by
  rw [bivariateXVec_apply, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    bivarExp]

private lemma coeff_bivariateXVec_bivarExp {R : Type*} [CommSemiring R] (n : ℕ)
    (j k : Fin (n + 1)) :
    (bivariateXVec R n j).coeff (bivarExp n k) = if j = k then 1 else 0 := by
  classical
  rw [bivariateXVec_eq_bivarExp, coeff_monomial]
  have heq : bivarExp n k = bivarExp n j ↔ j = k :=
    ⟨fun h ↦ by simpa using bivarExp_injective (a₁ := ⟨n, j⟩) (a₂ := ⟨n, k⟩) h.symm,
      fun h ↦ by rw [h]⟩
  simp [heq]

/-- Each `bivariateXVec R n j` equals `monomial (single 0 (n - j.1) + single 1 j.1) 1`. -/
theorem bivariateXVec_eq_monomial {R : Type*} [CommSemiring R] (n : ℕ) (j : Fin (n + 1)) :
    bivariateXVec R n j = monomial (Finsupp.single 0 (n - j.val) + Finsupp.single 1 j.val) 1 :=
  bivariateXVec_eq_bivarExp n j

/-- Over any commutative semiring, `(bivariateXVec R n j).totalDegree ≤ n`. -/
theorem totalDegree_bivariateXVec_le {R : Type*} [CommSemiring R] (n : ℕ) (j : Fin (n + 1)) :
    (bivariateXVec R n j).totalDegree ≤ n := by
  rw [bivariateXVec_eq_bivarExp]; exact (totalDegree_monomial_le _ _).trans_eq (bivarExp_sum n j)

/-- Every `bivariateXVec R n j` lies in `restrictTotalDegree (Fin 2) R n`. -/
theorem bivariateXVec_mem_restrictTotalDegree {R : Type*} [CommSemiring R]
    (n : ℕ) (j : Fin (n + 1)) : bivariateXVec R n j ∈ restrictTotalDegree (Fin 2) R n :=
  mem_restrictTotalDegree_biv.2 (totalDegree_bivariateXVec_le n j)

/-- Over a nontrivial commutative semiring, `(bivariateXVec R n j).totalDegree = n`. -/
@[grind =] theorem totalDegree_bivariateXVec {R : Type*} [CommSemiring R] [Nontrivial R]
    (n : ℕ) (j : Fin (n + 1)) : (bivariateXVec R n j).totalDegree = n := by
  rw [bivariateXVec_eq_bivarExp, totalDegree_monomial _ one_ne_zero]; exact bivarExp_sum n j

/-- Over a nontrivial commutative semiring, every entry of `bivariateXVec R n` is nonzero. -/
theorem bivariateXVec_ne_zero {R : Type*} [CommSemiring R] [Nontrivial R]
    (n : ℕ) (j : Fin (n + 1)) : bivariateXVec R n j ≠ 0 := by
  intro h; have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (bivarExp n j)) h
  rw [coeff_bivariateXVec_bivarExp] at hc; simp at hc

/-- All canonical bivariate monomials across all degrees are `R`-linearly independent. -/
theorem linearIndependent_bivariateXVec_sigma (R : Type*) [CommSemiring R] :
    LinearIndependent R (fun p : (m : ℕ) × Fin (m + 1) ↦ bivariateXVec R p.1 p.2) := by
  have hfun : (fun p : (m : ℕ) × Fin (m + 1) ↦ bivariateXVec R p.1 p.2) =
      (basisMonomials (Fin 2) R) ∘ (fun p : (m : ℕ) × Fin (m + 1) ↦ bivarExp p.1 p.2) := by
    funext p; rw [Function.comp_apply, coe_basisMonomials, bivariateXVec_eq_bivarExp]
  rw [hfun]; exact (basisMonomials (Fin 2) R).linearIndependent.comp _ bivarExp_injective

/-- Degree-`n` canonical bivariate monomials `bivariateXVec R n` are `R`-linearly independent. -/
theorem linearIndependent_bivariateXVec (R : Type*) [CommSemiring R] (n : ℕ) :
    LinearIndependent R (bivariateXVec R n) :=
  (linearIndependent_bivariateXVec_sigma R).comp (fun j ↦ ⟨n, j⟩) fun _ _ h ↦ by simpa using h
end BivariateMonomialBasis

section BivariateShiftMatrices
/-- Shift matrix `L_{n,1}` of size `(n + 1) × (n + 2)` with `1` at `i.1 = j.1`. -/
@[expose] def bivariateShiftMat₁ (R : Type*) [Semiring R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 2)) R := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

theorem bivariateShiftMat₁_def (R : Type*) [Semiring R] (n : ℕ) :
    bivariateShiftMat₁ R n = Matrix.of fun i j ↦ if i.val = j.val then 1 else 0 := rfl

@[simp, grind =] theorem bivariateShiftMat₁_apply {R : Type*} [Semiring R] (n : ℕ)
    (i : Fin (n + 1)) (j : Fin (n + 2)) :
    bivariateShiftMat₁ R n i j = if i.val = j.val then 1 else 0 := rfl

/-- Shift matrix `L_{n,2}` of size `(n + 1) × (n + 2)` with `1` at `i.1 + 1 = j.1`. -/
@[expose] def bivariateShiftMat₂ (R : Type*) [Semiring R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 2)) R := Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0

theorem bivariateShiftMat₂_def (R : Type*) [Semiring R] (n : ℕ) :
    bivariateShiftMat₂ R n = Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0 := rfl

@[simp, grind =] theorem bivariateShiftMat₂_apply {R : Type*} [Semiring R] (n : ℕ)
    (i : Fin (n + 1)) (j : Fin (n + 2)) :
    bivariateShiftMat₂ R n i j = if i.val + 1 = j.val then 1 else 0 := rfl

/-- Unified coordinate shift matrix `L_{n,k}` (`k = 0` gives `L_{n,1}`, `k = 1` gives `L_{n,2}`). -/
@[expose] def bivariateShiftMat (R : Type*) [Semiring R] (k : Fin 2) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 2)) R :=
  if k = 0 then bivariateShiftMat₁ R n else bivariateShiftMat₂ R n

theorem bivariateShiftMat_def (R : Type*) [Semiring R] (k : Fin 2) (n : ℕ) :
    bivariateShiftMat R k n =
      if k = 0 then bivariateShiftMat₁ R n else bivariateShiftMat₂ R n := rfl

@[simp, grind =] theorem bivariateShiftMat_zero (R : Type*) [Semiring R] (n : ℕ) :
    bivariateShiftMat R 0 n = bivariateShiftMat₁ R n := rfl

@[simp, grind =] theorem bivariateShiftMat_one (R : Type*) [Semiring R] (n : ℕ) :
    bivariateShiftMat R 1 n = bivariateShiftMat₂ R n := by simp [bivariateShiftMat_def]

theorem bivariateShiftMat_apply {R : Type*} [Semiring R] (k : Fin 2) (n : ℕ)
    (i : Fin (n + 1)) (j : Fin (n + 2)) : bivariateShiftMat R k n i j =
      if k = 0 then (if i.val = j.val then 1 else 0) else (if i.val + 1 = j.val then 1 else 0) := by
  fin_cases k <;> simp

/-- Right-pseudoinverse identity `L_{n,1} * L_{n,1}ᵀ = 1`. -/
@[simp] theorem bivariateShiftMat₁_mul_transpose (R : Type*) [Semiring R] (n : ℕ) :
    bivariateShiftMat₁ R n * (bivariateShiftMat₁ R n)ᵀ = 1 := by
  classical
  ext i k; rw [Matrix.mul_apply, Finset.sum_eq_single i.castSucc]
  · simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  · intro j _ hj; simp [show i.val ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]
  · simp

/-- Right-pseudoinverse identity `L_{n,2} * L_{n,2}ᵀ = 1`. -/
@[simp] theorem bivariateShiftMat₂_mul_transpose (R : Type*) [Semiring R] (n : ℕ) :
    bivariateShiftMat₂ R n * (bivariateShiftMat₂ R n)ᵀ = 1 := by
  classical
  ext i k; rw [Matrix.mul_apply, Finset.sum_eq_single i.succ]
  · simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  · intro j _ hj; simp [show i.val + 1 ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]
  · simp

/-- Right-pseudoinverse identity `L_{n,k} * L_{n,k}ᵀ = 1` for `k : Fin 2`. -/
@[simp] theorem bivariateShiftMat_mul_transpose (R : Type*) [Semiring R] (k : Fin 2) (n : ℕ) :
    bivariateShiftMat R k n * (bivariateShiftMat R k n)ᵀ = 1 := by fin_cases k <;> simp

/-- Each shift matrix `bivariateShiftMat R k n` has full row rank `n + 1`. -/
theorem bivariateShiftMat_rank (R : Type*) [CommSemiring R] [StrongRankCondition R]
    (k : Fin 2) (n : ℕ) : (bivariateShiftMat R k n).rank = n + 1 := by
  classical
  refine le_antisymm (by simpa using (bivariateShiftMat R k n).rank_le_height) ?_
  calc n + 1 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R).rank := by simp
    _ = (bivariateShiftMat R k n * (bivariateShiftMat R k n)ᵀ).rank := by
      rw [bivariateShiftMat_mul_transpose]
    _ ≤ (bivariateShiftMat R k n).rank := Matrix.rank_mul_le_left _ _

/-- Multiplication by the first variable: `L_{n,1} *ᵥ 𝕏_{n+1} = X₀ * 𝕏_n`. -/
theorem bivariateShiftMat₁_mulVec_bivariateXVec (R : Type*) [CommSemiring R] (n : ℕ) :
    ((bivariateShiftMat₁ R n).map C) *ᵥ bivariateXVec R (n + 1) =
      fun i ↦ X 0 * bivariateXVec R n i := by
  ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i.castSucc]
  · simp only [Matrix.map_apply, bivariateShiftMat₁_apply, Fin.val_castSucc, ↓reduceIte,
      map_one, one_mul, bivariateXVec_apply]
    rw [show n + 1 - i.val = (n - i.val) + 1 by omega, pow_succ', mul_assoc]
  · intro j _ hj; simp [show i.val ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]
  · simp

/-- Multiplication by the second variable: `L_{n,2} *ᵥ 𝕏_{n+1} = X₁ * 𝕏_n`. -/
theorem bivariateShiftMat₂_mulVec_bivariateXVec (R : Type*) [CommSemiring R] (n : ℕ) :
    ((bivariateShiftMat₂ R n).map C) *ᵥ bivariateXVec R (n + 1) =
      fun i ↦ X 1 * bivariateXVec R n i := by
  ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i.succ]
  · simp only [Matrix.map_apply, bivariateShiftMat₂_apply, Fin.val_succ, ↓reduceIte,
      map_one, one_mul, bivariateXVec_apply]
    rw [show n + 1 - (i.val + 1) = n - i.val by omega, pow_succ', mul_left_comm]
  · intro j _ hj; simp [show i.val + 1 ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]
  · simp

/-- Unified coordinate multiplication: `L_{n,k} *ᵥ 𝕏_{n+1} = X_k * 𝕏_n` for `k : Fin 2`. -/
theorem bivariateShiftMat_mulVec_bivariateXVec (R : Type*) [CommSemiring R] (k : Fin 2) (n : ℕ) :
    ((bivariateShiftMat R k n).map C) *ᵥ bivariateXVec R (n + 1) =
      fun i ↦ X k * bivariateXVec R n i := by
  fin_cases k
  · exact bivariateShiftMat₁_mulVec_bivariateXVec R n
  · exact bivariateShiftMat₂_mulVec_bivariateXVec R n
end BivariateShiftMatrices
/-! ### 2. Bivariate Monic Polynomial Systems -/
section BivariateMonicPS
/-- A family `P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) R` is a **bivariate monic
polynomial system** if `P 0 0 = 1` and `P (n + 1) k - bivariateXVec R (n + 1) k` has total
degree at most `n`. -/
@[expose] def IsBivariateMonicPS {R : Type*} [CommRing R]
    (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) R) : Prop :=
  P 0 0 = 1 ∧ ∀ n : ℕ, ∀ k : Fin (n + 2),
    P (n + 1) k - bivariateXVec R (n + 1) k ∈ restrictTotalDegree (Fin 2) R n

theorem isBivariateMonicPS_def {R : Type*} [CommRing R]
    (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) R) :
    IsBivariateMonicPS P = (P 0 0 = 1 ∧ ∀ n : ℕ, ∀ k : Fin (n + 2),
      P (n + 1) k - bivariateXVec R (n + 1) k ∈ restrictTotalDegree (Fin 2) R n) := rfl

@[simp, grind =] theorem isBivariateMonicPS_iff {R : Type*} [CommRing R]
    {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) R} :
    IsBivariateMonicPS P ↔ (P 0 0 = 1 ∧ ∀ n : ℕ, ∀ k : Fin (n + 2),
      P (n + 1) k - bivariateXVec R (n + 1) k ∈ restrictTotalDegree (Fin 2) R n) := Iff.rfl

/-- The canonical monomial basis `bivariateXVec R` is a bivariate monic polynomial system. -/
theorem isBivariateMonicPS_bivariateXVec (R : Type*) [CommRing R] :
    IsBivariateMonicPS (bivariateXVec R) :=
  ⟨bivariateXVec_zero, fun _ _ ↦ by rw [sub_self]; exact Submodule.zero_mem _⟩
variable {R : Type*} [CommRing R]

/-- The degree-`0` member of a bivariate monic polynomial system is `1`. -/
theorem isBivariateMonicPS_zero {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) R}
    (hP : IsBivariateMonicPS P) : P 0 0 = 1 := hP.1

/-- Each `P (n + 1) k` differs from `bivariateXVec R (n + 1) k` by degree at most `n`. -/
theorem IsBivariateMonicPS.sub_mem_restrictTotalDegree
    {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) R} (hP : IsBivariateMonicPS P)
    (n : ℕ) (k : Fin (n + 2)) :
    P (n + 1) k - bivariateXVec R (n + 1) k ∈ restrictTotalDegree (Fin 2) R n := hP.2 n k

/-- Every `P n k` in a bivariate monic polynomial system has total degree at most `n`. -/
theorem IsBivariateMonicPS.mem_restrictTotalDegree
    {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) R} (hP : IsBivariateMonicPS P)
    (n : ℕ) (k : Fin (n + 1)) : P n k ∈ restrictTotalDegree (Fin 2) R n := by
  cases n with
  | zero => rw [Fin.eq_zero k, isBivariateMonicPS_zero hP, mem_restrictTotalDegree_biv]; simp
  | succ m =>
    have hsub := mem_restrictTotalDegree_biv.1 (hP.sub_mem_restrictTotalDegree m k)
    rw [mem_restrictTotalDegree_biv, show P (m + 1) k =
      (P (m + 1) k - bivariateXVec R (m + 1) k) + bivariateXVec R (m + 1) k by ring]
    exact (totalDegree_add _ _).trans
      (max_le (hsub.trans (Nat.le_succ m)) (totalDegree_bivariateXVec_le (m + 1) k))

/-- Over a nontrivial commutative ring, every `P n k` has total degree `n`. -/
theorem IsBivariateMonicPS.totalDegree_eq [Nontrivial R]
    {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) R} (hP : IsBivariateMonicPS P)
    (n : ℕ) (k : Fin (n + 1)) : (P n k).totalDegree = n := by
  cases n with
  | zero => rw [Fin.eq_zero k, isBivariateMonicPS_zero hP, totalDegree_one]
  | succ m =>
    have hlt : (P (m + 1) k - bivariateXVec R (m + 1) k).totalDegree <
        (bivariateXVec R (m + 1) k).totalDegree := by
      rw [totalDegree_bivariateXVec]
      exact (mem_restrictTotalDegree_biv.1 (hP.sub_mem_restrictTotalDegree m k)).trans_lt
        (Nat.lt_succ_self m)
    rw [show P (m + 1) k =
      bivariateXVec R (m + 1) k + (P (m + 1) k - bivariateXVec R (m + 1) k) by ring,
      totalDegree_add_eq_left_of_totalDegree_lt hlt, totalDegree_bivariateXVec]

/-- Over a nontrivial commutative ring, every `P n k` is nonzero. -/
theorem IsBivariateMonicPS.ne_zero [Nontrivial R]
    {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) R} (hP : IsBivariateMonicPS P)
    (n : ℕ) (k : Fin (n + 1)) : P n k ≠ 0 := by
  cases n with
  | zero => rw [Fin.eq_zero k, isBivariateMonicPS_zero hP]; exact one_ne_zero
  | succ m =>
    intro hz; have hdeg := hP.totalDegree_eq (m + 1) k; rw [hz, totalDegree_zero] at hdeg; omega

private lemma coeff_add_biv (p q : MvPolynomial (Fin 2) R) (s : Fin 2 →₀ ℕ) :
    (p + q).coeff s = p.coeff s + q.coeff s := DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) s

private lemma coeff_sum_bivariateXVec {n : ℕ} (a : Fin (n + 1) → R) (k₀ : Fin (n + 1)) :
    (∑ k : Fin (n + 1), C (a k) * bivariateXVec R n k).coeff (bivarExp n k₀) = a k₀ := by
  rw [coeff_sum, Finset.sum_eq_single k₀]
  · rw [coeff_C_mul, coeff_bivariateXVec_bivarExp]; simp
  · intro k _ hk; rw [coeff_C_mul, coeff_bivariateXVec_bivarExp]; simp [hk]
  · simp

private lemma sub_sum_bivariateXVec_mem_restrictTotalDegree {d : ℕ} {p : MvPolynomial (Fin 2) R}
    (hp : p ∈ restrictTotalDegree (Fin 2) R (d + 1)) :
    p - ∑ k : Fin (d + 2), C (p.coeff (bivarExp (d + 1) k)) * bivariateXVec R (d + 1) k ∈
      restrictTotalDegree (Fin 2) R d := by
  classical
  rw [mem_restrictTotalDegree_biv, totalDegree, Finset.sup_le_iff]; intro s hs; by_contra! hgt
  have hsum_le : s.sum (fun _ e ↦ e) ≤ d + 1 := by
    rcases Finset.mem_union.mp (MvPolynomial.support_sub (Fin 2) p _ hs) with hsp | hsx
    · exact (le_totalDegree hsp).trans (mem_restrictTotalDegree_biv.1 hp)
    · exact (le_totalDegree hsx).trans (totalDegree_finsetSum_le fun k _ ↦
        (totalDegree_mul _ _).trans
          (by rw [totalDegree_C, zero_add]; exact totalDegree_bivariateXVec_le (d + 1) k))
  have hsd : s.sum (fun _ e ↦ e) = d + 1 := by omega
  have hs1 : s 1 < d + 2 := by
    have : s 1 ≤ s.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; omega
    omega
  let k₀ : Fin (d + 2) := ⟨s 1, hs1⟩
  have hs_eq : s = bivarExp (d + 1) k₀ := by
    ext i; fin_cases i
    · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hsd
      simp [bivarExp, k₀]; omega
    · simp [bivarExp, k₀]
  have hcoeff :
      (∑ k : Fin (d + 2), C (p.coeff (bivarExp (d + 1) k)) * bivariateXVec R (d + 1) k).coeff s =
        p.coeff s := by
    rw [hs_eq, coeff_sum_bivariateXVec]
  rw [mem_support_iff, DFunLike.congr_fun (AddMonoidAlgebra.coeff_sub _ _) s, sub_apply,
    hcoeff, sub_self] at hs
  exact hs rfl

/-- Every polynomial of total degree at most `d` is an `R`-linear combination of `P m k` for
`m ≤ d` and `k : Fin (m + 1)`. -/
theorem IsBivariateMonicPS.exists_sum_repr
    {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) R} (hP : IsBivariateMonicPS P)
    {d : ℕ} {p : MvPolynomial (Fin 2) R} (hp : p ∈ restrictTotalDegree (Fin 2) R d) :
    ∃ c : ∀ m : ℕ, Fin (m + 1) → R,
      p = ∑ m ∈ Finset.range (d + 1), ∑ k : Fin (m + 1), C (c m k) * P m k := by
  induction d generalizing p with
  | zero =>
    have hp0 : p.totalDegree = 0 := Nat.eq_zero_of_le_zero (mem_restrictTotalDegree_biv.1 hp)
    refine ⟨fun _ _ ↦ p.coeff 0, ?_⟩
    simp [Finset.range_one, isBivariateMonicPS_zero hP, ← totalDegree_eq_zero_iff_eq_C.mp hp0]
  | succ d ih =>
    let a : Fin (d + 2) → R := fun k ↦ p.coeff (bivarExp (d + 1) k)
    let q : MvPolynomial (Fin 2) R := p - ∑ k : Fin (d + 2), C (a k) * P (d + 1) k
    have hq_mem : q ∈ restrictTotalDegree (Fin 2) R d := by
      rw [show q = (p - ∑ k : Fin (d + 2), C (a k) * bivariateXVec R (d + 1) k) -
          ∑ k : Fin (d + 2), C (a k) * (P (d + 1) k - bivariateXVec R (d + 1) k) by
        simp only [q, mul_sub, Finset.sum_sub_distrib]; ring]
      exact Submodule.sub_mem _ (sub_sum_bivariateXVec_mem_restrictTotalDegree hp)
        (Submodule.sum_mem _ fun k _ ↦ by
          rw [← smul_eq_C_mul]
          exact Submodule.smul_mem _ (a k) (hP.sub_mem_restrictTotalDegree d k))
    obtain ⟨c', hc'⟩ := ih hq_mem
    refine ⟨fun m k ↦ if h : m = d + 1 then a ⟨k.val, by omega⟩ else c' m k, ?_⟩
    rw [Finset.sum_range_succ, show ∑ m ∈ Finset.range (d + 1), ∑ k : Fin (m + 1),
        C (if h : m = d + 1 then a ⟨k.val, by omega⟩ else c' m k) * P m k = q by
      rw [hc']; exact Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_range.mp hm).ne],
      show ∑ k : Fin (d + 2), C (if h : d + 1 = d + 1 then a ⟨k.val, by omega⟩ else c' (d + 1) k) *
        P (d + 1) k = ∑ k : Fin (d + 2), C (a k) * P (d + 1) k from
      Finset.sum_congr rfl fun k _ ↦ by simp only [↓reduceDIte]]
    simp [q]

private lemma coeff_bivarExp_linearComb {n : ℕ}
    {P : ∀ m : ℕ, Fin (m + 1) → MvPolynomial (Fin 2) R} (hP : IsBivariateMonicPS P)
    (c : Fin (n + 1) → R) (k₀ : Fin (n + 1)) :
    (∑ k : Fin (n + 1), C (c k) * P n k).coeff (bivarExp n k₀) = c k₀ := by
  cases n with
  | zero => rw [Fin.eq_zero k₀]; simp [isBivariateMonicPS_zero hP, bivarExp]
  | succ m =>
    have hsplit : ∑ k : Fin (m + 2), C (c k) * P (m + 1) k =
        (∑ k : Fin (m + 2), C (c k) * bivariateXVec R (m + 1) k) +
          ∑ k : Fin (m + 2), C (c k) * (P (m + 1) k - bivariateXVec R (m + 1) k) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    have htail_mem : (∑ k : Fin (m + 2), C (c k) * (P (m + 1) k - bivariateXVec R (m + 1) k)) ∈
        restrictTotalDegree (Fin 2) R m := Submodule.sum_mem _ fun k _ ↦ by
      rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ (c k) (hP.sub_mem_restrictTotalDegree m k)
    have htail_coeff : (∑ k : Fin (m + 2), C (c k) *
        (P (m + 1) k - bivariateXVec R (m + 1) k)).coeff (bivarExp (m + 1) k₀) = 0 := by
      refine coeff_eq_zero_of_totalDegree_lt ?_
      have hdeg := mem_restrictTotalDegree_biv.1 htail_mem
      have hsum_deg : ∑ i ∈ (bivarExp (m + 1) k₀).support, bivarExp (m + 1) k₀ i = m + 1 := by
        simpa [Finsupp.sum] using bivarExp_sum (m + 1) k₀
      omega
    rw [hsplit, coeff_add_biv, htail_coeff, add_zero, coeff_sum_bivariateXVec]

/-- Any nonzero linear combination of `P n` is nonzero. -/
theorem IsBivariateMonicPS.leading_linearComb_ne_zero
    {P : ∀ m : ℕ, Fin (m + 1) → MvPolynomial (Fin 2) R} (hP : IsBivariateMonicPS P)
    {n : ℕ} {c : Fin (n + 1) → R} (hc : c ≠ 0) : ∑ k : Fin (n + 1), C (c k) * P n k ≠ 0 := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hc; intro hz
  have hcoeff := coeff_bivarExp_linearComb hP c k₀
  rw [hz] at hcoeff; simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at hcoeff
  exact hk₀ hcoeff.symm

/-- Any nonzero linear combination of `P n` has total degree `n`. -/
theorem IsBivariateMonicPS.totalDegree_leading_linearComb
    {P : ∀ m : ℕ, Fin (m + 1) → MvPolynomial (Fin 2) R} (hP : IsBivariateMonicPS P)
    {n : ℕ} {c : Fin (n + 1) → R} (hc : c ≠ 0) :
    (∑ k : Fin (n + 1), C (c k) * P n k).totalDegree = n := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hc
  refine le_antisymm (totalDegree_finsetSum_le fun k _ ↦ (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]
    exact mem_restrictTotalDegree_biv.1 (hP.mem_restrictTotalDegree n k))) ?_
  have hmem : bivarExp n k₀ ∈ (∑ k : Fin (n + 1), C (c k) * P n k).support := by
    rw [mem_support_iff, coeff_bivarExp_linearComb hP c k₀]; exact hk₀
  exact (bivarExp_sum n k₀).symm.trans_le (le_totalDegree hmem)

/-- Linear independence up to degree `d`: a linear combination of `P m k` (`m ≤ d`) vanishes
iff all coefficients vanish. -/
theorem IsBivariateMonicPS.sum_eq_zero_iff
    {P : ∀ m : ℕ, Fin (m + 1) → MvPolynomial (Fin 2) R} (hP : IsBivariateMonicPS P)
    (d : ℕ) (c : ∀ m : ℕ, Fin (m + 1) → R) :
    ∑ m ∈ Finset.range (d + 1), ∑ k : Fin (m + 1), C (c m k) * P m k = 0 ↔
      ∀ m ≤ d, ∀ k : Fin (m + 1), c m k = 0 := by
  refine ⟨fun hsum ↦ ?_, fun hzero ↦ Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun k _ ↦ by
    rw [hzero m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) k, map_zero, zero_mul]⟩
  induction d with
  | zero =>
    intro m hm k; have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm; subst hm0; rw [Fin.eq_zero k]
    rw [Finset.range_one, Finset.sum_singleton, Fin.sum_univ_one,
      isBivariateMonicPS_zero hP, mul_one] at hsum
    simpa using congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff 0) hsum
  | succ d ih =>
    have htop_zero : c (d + 1) = 0 := by
      by_contra hne; have hdeg := hP.totalDegree_leading_linearComb hne
      have hlow_mem : (∑ m ∈ Finset.range (d + 1), ∑ k : Fin (m + 1), C (c m k) * P m k) ∈
          restrictTotalDegree (Fin 2) R d :=
        Submodule.sum_mem _ fun m hm ↦ Submodule.sum_mem _ fun k _ ↦ by
          rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ (c m k) (restrictTotalDegree_mono_biv
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) (hP.mem_restrictTotalDegree m k))
      have htop_le : (∑ k : Fin (d + 2), C (c (d + 1) k) * P (d + 1) k).totalDegree ≤ d := by
        rw [Finset.sum_range_succ] at hsum; rw [eq_neg_of_add_eq_zero_right hsum]
        exact mem_restrictTotalDegree_biv.1 (Submodule.neg_mem _ hlow_mem)
      rw [hdeg] at htop_le; omega
    have hlow_sum : ∑ m ∈ Finset.range (d + 1), ∑ k : Fin (m + 1), C (c m k) * P m k = 0 := by
      rw [Finset.sum_range_succ, htop_zero] at hsum; simpa using hsum
    intro m hm k; rcases Nat.lt_or_eq_of_le hm with hlt | heq
    · exact ih hlow_sum m (Nat.lt_succ_iff.mp hlt) k
    · subst heq; exact congrFun htop_zero k

/-- All members of a bivariate monic polynomial system are `R`-linearly independent. -/
theorem IsBivariateMonicPS.linearIndependent
    {P : ∀ m : ℕ, Fin (m + 1) → MvPolynomial (Fin 2) R} (hP : IsBivariateMonicPS P) :
    LinearIndependent R (fun p : (m : ℕ) × Fin (m + 1) ↦ P p.1 p.2) := by
  classical
  rw [linearIndependent_iff]; intro l hl; ext ⟨m, k⟩
  let d : ℕ := max m (l.support.sup Sigma.fst)
  have hsum : ∑ i ∈ Finset.range (d + 1), ∑ j : Fin (i + 1), C (l ⟨i, j⟩) * P i j = 0 := by
    rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum]
    let S : Finset ((i : ℕ) × Fin (i + 1)) :=
      (Finset.range (d + 1)).sigma fun i ↦ (Finset.univ : Finset (Fin (i + 1)))
    have hsub : l.support ⊆ S := fun ⟨i, j⟩ hij ↦ Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.le_sup (f := Sigma.fst) hij).trans (le_max_right m _))), Finset.mem_univ j⟩
    rw [Finset.sum_subset hsub fun x _ hnot ↦ by simp [Finsupp.notMem_support_iff.mp hnot],
      Finset.sum_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (smul_eq_C_mul _ _).symm
  exact (hP.sum_eq_zero_iff d (fun i j ↦ l ⟨i, j⟩)).1 hsum m (le_max_left _ _) k

/-- The degree-`n` slice `P n` is `R`-linearly independent. -/
theorem IsBivariateMonicPS.linearIndependent_level
    {P : ∀ m : ℕ, Fin (m + 1) → MvPolynomial (Fin 2) R} (hP : IsBivariateMonicPS P) (n : ℕ) :
    LinearIndependent R (P n) :=
  hP.linearIndependent.comp (fun k ↦ ⟨n, k⟩) fun _ _ h ↦ by simpa using h

/-- Top-degree cancellation under coordinate shifts for a bivariate monic PS: for any `k : Fin 2`,
`n : ℕ`, and `i : Fin (n + 1)`, `X k * P n i - ((bivariateShiftMat R k n).map C *ᵥ P (n + 1)) i`
lies in `restrictTotalDegree (Fin 2) R n`. -/
theorem IsBivariateMonicPS.X_mul_sub_bivariateShiftMat_mulVec_mem
    {P : ∀ m : ℕ, Fin (m + 1) → MvPolynomial (Fin 2) R} (hP : IsBivariateMonicPS P)
    (k : Fin 2) (n : ℕ) (i : Fin (n + 1)) :
    X k * P n i - (((bivariateShiftMat R k n).map C) *ᵥ P (n + 1)) i ∈
      restrictTotalDegree (Fin 2) R n := by
  have hshift :
      (((bivariateShiftMat R k n).map C) *ᵥ bivariateXVec R (n + 1)) i =
        X k * bivariateXVec R n i :=
    congrFun (bivariateShiftMat_mulVec_bivariateXVec R k n) i
  have hsplit :
      X k * P n i - (((bivariateShiftMat R k n).map C) *ᵥ P (n + 1)) i =
        X k * (P n i - bivariateXVec R n i) -
          (((bivariateShiftMat R k n).map C) *ᵥ
            fun j ↦ P (n + 1) j - bivariateXVec R (n + 1) j) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_sub, Finset.sum_sub_distrib]
    rw [← hshift]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    ring
  rw [hsplit]
  refine Submodule.sub_mem _ ?_ ?_
  · cases n with
    | zero =>
      rw [Fin.eq_zero i, isBivariateMonicPS_zero hP, bivariateXVec_zero, sub_self, mul_zero]
      exact Submodule.zero_mem _
    | succ m =>
      rw [mem_restrictTotalDegree_biv]
      have hdeg := mem_restrictTotalDegree_biv.1 (hP.sub_mem_restrictTotalDegree m i)
      exact (totalDegree_mul _ _).trans (by
        have hX : (X k : MvPolynomial (Fin 2) R).totalDegree ≤ 1 := by
          rw [X]; exact (totalDegree_monomial_le _ _).trans (by simp)
        omega)
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← smul_eq_C_mul]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hP.sub_mem_restrictTotalDegree n j)
end BivariateMonicPS

/-! ### 3. Evaluation, Weighted Inner Products, Weights, and Bivariate MOPS -/

section EvalAndInner

/-- Evaluate a real bivariate polynomial `p : MvPolynomial (Fin 2) ℝ` at `z : ℝ × ℝ`. -/
@[expose] def eval2Prod (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![z.1, z.2] p

theorem eval2Prod_def (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    eval2Prod p z = MvPolynomial.eval ![z.1, z.2] p := rfl

@[simp, grind =] theorem eval2Prod_C (a : ℝ) (z : ℝ × ℝ) : eval2Prod (C a) z = a := by
  simp [eval2Prod_def]

@[simp, grind =] theorem eval2Prod_X_zero (z : ℝ × ℝ) : eval2Prod (X 0) z = z.1 := by
  simp [eval2Prod_def]

@[simp, grind =] theorem eval2Prod_X_one (z : ℝ × ℝ) : eval2Prod (X 1) z = z.2 := by
  simp [eval2Prod_def]

@[simp, grind =] theorem eval2Prod_zero (z : ℝ × ℝ) : eval2Prod 0 z = 0 := by simp [eval2Prod_def]

@[simp, grind =] theorem eval2Prod_one (z : ℝ × ℝ) : eval2Prod 1 z = 1 := by simp [eval2Prod_def]

@[simp, grind =] theorem eval2Prod_neg (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    eval2Prod (-p) z = -eval2Prod p z := by simp [eval2Prod_def]

@[simp, grind =] theorem eval2Prod_add (p q : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    eval2Prod (p + q) z = eval2Prod p z + eval2Prod q z := by simp [eval2Prod_def]

@[simp, grind =] theorem eval2Prod_sub (p q : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    eval2Prod (p - q) z = eval2Prod p z - eval2Prod q z := by simp [eval2Prod_def]

@[simp, grind =] theorem eval2Prod_mul (p q : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    eval2Prod (p * q) z = eval2Prod p z * eval2Prod q z := by simp [eval2Prod_def]

@[simp, grind =] theorem eval2Prod_pow (p : MvPolynomial (Fin 2) ℝ) (n : ℕ) (z : ℝ × ℝ) :
    eval2Prod (p ^ n) z = eval2Prod p z ^ n := by simp [eval2Prod_def]

@[simp, grind =] theorem eval2Prod_smul (a : ℝ) (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    eval2Prod (a • p) z = a * eval2Prod p z := by simp [eval2Prod_def, smul_eq_C_mul]

@[simp] theorem eval2Prod_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ)
    (z : ℝ × ℝ) : eval2Prod (∑ i ∈ s, f i) z = ∑ i ∈ s, eval2Prod (f i) z := by
  simp [eval2Prod_def]

/-- Evaluation `eval2Prod p` is continuous on `ℝ × ℝ`. -/
theorem continuous_eval2Prod (p : MvPolynomial (Fin 2) ℝ) : Continuous (eval2Prod p) :=
  (MvPolynomial.continuous_eval p).comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])

/-- Evaluation `eval2Prod p` is measurable on `ℝ × ℝ`. -/
theorem measurable_eval2Prod (p : MvPolynomial (Fin 2) ℝ) : Measurable (eval2Prod p) :=
  (continuous_eval2Prod p).measurable

/-- Weighted `L²(Ω, W)` inner product of two real bivariate polynomials. -/
@[expose] def bivariateInner (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) (p q : MvPolynomial (Fin 2) ℝ) : ℝ :=
  ∫ z in Ω, eval2Prod p z * eval2Prod q z * W z

theorem bivariateInner_def (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) (p q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W p q = ∫ z in Ω, eval2Prod p z * eval2Prod q z * W z := rfl

/-- Symmetry of `BivariateOrthogonal.bivariateInner`. -/
theorem bivariateInner_comm (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) (p q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W p q = bivariateInner Ω W q p := by
  simp only [bivariateInner_def]; congr 1; ext z; ring

@[simp] theorem bivariateInner_zero_left (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (q : MvPolynomial (Fin 2) ℝ) : bivariateInner Ω W 0 q = 0 := by simp [bivariateInner_def]

@[simp] theorem bivariateInner_zero_right (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (p : MvPolynomial (Fin 2) ℝ) : bivariateInner Ω W p 0 = 0 := by simp [bivariateInner_def]

/-- Left scalar linearity of `BivariateOrthogonal.bivariateInner`. -/
theorem bivariateInner_smul_left (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (a : ℝ) (p q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W (a • p) q = a * bivariateInner Ω W p q := by
  simp only [bivariateInner_def]
  rw [show (fun z : ℝ × ℝ ↦ eval2Prod (a • p) z * eval2Prod q z * W z) =
      fun z ↦ a * (eval2Prod p z * eval2Prod q z * W z) by ext z; simp [mul_assoc],
    integral_const_mul]

/-- Right scalar linearity of `BivariateOrthogonal.bivariateInner`. -/
theorem bivariateInner_smul_right (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (a : ℝ) (p q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W p (a • q) = a * bivariateInner Ω W p q := by
  rw [bivariateInner_comm, bivariateInner_smul_left, bivariateInner_comm]

private lemma bivariateInner_add_left_of_integrableOn {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {p₁ p₂ q : MvPolynomial (Fin 2) ℝ}
    (hp₁ : IntegrableOn (fun z ↦ eval2Prod p₁ z * eval2Prod q z * W z) Ω)
    (hp₂ : IntegrableOn (fun z ↦ eval2Prod p₂ z * eval2Prod q z * W z) Ω) :
    bivariateInner Ω W (p₁ + p₂) q = bivariateInner Ω W p₁ q + bivariateInner Ω W p₂ q := by
  simp only [bivariateInner_def]
  rw [show (fun z : ℝ × ℝ ↦ eval2Prod (p₁ + p₂) z * eval2Prod q z * W z) =
    fun z ↦ eval2Prod p₁ z * eval2Prod q z * W z + eval2Prod p₂ z * eval2Prod q z * W z by
      ext z; simp [add_mul], integral_add hp₁ hp₂]

private lemma bivariateInner_sum_left_of_integrableOn {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ) (q : MvPolynomial (Fin 2) ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (fun z ↦ eval2Prod (f i) z * eval2Prod q z * W z) Ω) :
    bivariateInner Ω W (∑ i ∈ s, f i) q = ∑ i ∈ s, bivariateInner Ω W (f i) q := by
  simp only [bivariateInner_def]
  rw [show (fun z : ℝ × ℝ ↦ eval2Prod (∑ i ∈ s, f i) z * eval2Prod q z * W z) =
    fun z ↦ ∑ i ∈ s, eval2Prod (f i) z * eval2Prod q z * W z by ext z; simp [Finset.sum_mul],
    integral_finsetSum s hf]

/-- Gram matrix of bivariate inner products between finite polynomial vectors `v` and `w`. -/
@[expose] def bivariateGram (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) {r s : ℕ}
    (v : Fin r → MvPolynomial (Fin 2) ℝ) (w : Fin s → MvPolynomial (Fin 2) ℝ) :
    Matrix (Fin r) (Fin s) ℝ := Matrix.of fun i j ↦ bivariateInner Ω W (v i) (w j)

theorem bivariateGram_def (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) {r s : ℕ}
    (v : Fin r → MvPolynomial (Fin 2) ℝ) (w : Fin s → MvPolynomial (Fin 2) ℝ) :
    bivariateGram Ω W v w = Matrix.of fun i j ↦ bivariateInner Ω W (v i) (w j) := rfl

@[simp, grind =] theorem bivariateGram_apply (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) {r s : ℕ}
    (v : Fin r → MvPolynomial (Fin 2) ℝ) (w : Fin s → MvPolynomial (Fin 2) ℝ)
    (i : Fin r) (j : Fin s) : bivariateGram Ω W v w i j = bivariateInner Ω W (v i) (w j) := rfl

/-- Transposing a bivariate Gram matrix swaps its two vector arguments. -/
theorem bivariateGram_transpose (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) {r s : ℕ}
    (v : Fin r → MvPolynomial (Fin 2) ℝ) (w : Fin s → MvPolynomial (Fin 2) ℝ) :
    (bivariateGram Ω W v w)ᵀ = bivariateGram Ω W w v := by ext i j; simp [bivariateInner_comm]

private lemma bivariateGram_mulVec_left_of_integrableOn {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    (hint : ∀ p q : MvPolynomial (Fin 2) ℝ,
      IntegrableOn (fun z ↦ eval2Prod p z * eval2Prod q z * W z) Ω)
    {m r s : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) (v : Fin r → MvPolynomial (Fin 2) ℝ)
    (w : Fin s → MvPolynomial (Fin 2) ℝ) :
    bivariateGram Ω W ((A.map C) *ᵥ v) w = A * bivariateGram Ω W v w := by
  ext i j; rw [bivariateGram_apply, Matrix.mulVec, dotProduct]; simp only [Matrix.map_apply]
  rw [bivariateInner_sum_left_of_integrableOn _ _ _ (fun _ _ ↦ hint _ _), Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← smul_eq_C_mul, bivariateInner_smul_left, bivariateGram_apply]

private lemma bivariateGram_mulVec_right_of_integrableOn {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    (hint : ∀ p q : MvPolynomial (Fin 2) ℝ,
      IntegrableOn (fun z ↦ eval2Prod p z * eval2Prod q z * W z) Ω)
    {r s m : ℕ} (B : Matrix (Fin m) (Fin s) ℝ) (v : Fin r → MvPolynomial (Fin 2) ℝ)
    (w : Fin s → MvPolynomial (Fin 2) ℝ) :
    bivariateGram Ω W v ((B.map C) *ᵥ w) = bivariateGram Ω W v w * Bᵀ := by
  rw [← Matrix.transpose_inj, bivariateGram_transpose,
    bivariateGram_mulVec_left_of_integrableOn hint, Matrix.transpose_mul,
    Matrix.transpose_transpose, bivariateGram_transpose]
end EvalAndInner

section BivariateWeight

/-- A nonnegative weight function `W` on a measurable planar set `Ω ⊆ ℝ × ℝ` with all finite
moments and positive-definite polynomial `L²(Ω, W)` inner product. -/
structure IsBivariateWeight (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) : Prop where
  /-- The support domain `Ω` is Lebesgue measurable. -/
  measurableSet : MeasurableSet Ω
  /-- The weight function `W` is pointwise nonnegative on `Ω`. -/
  nonneg : ∀ z ∈ Ω, 0 ≤ W z
  /-- Every bivariate monomial moment `z₁^h z₂^k W(z)` is integrable on `Ω`. -/
  integrable_moments : ∀ h k : ℕ, IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ h * z.2 ^ k * W z) Ω
  /-- The weighted `L²` inner product is positive definite on nonzero polynomials. -/
  posDef : ∀ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 → 0 < bivariateInner Ω W p p

private lemma integrableOn_eval_mul_weight_of_moments {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    (hmom : ∀ h k : ℕ, IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ h * z.2 ^ k * W z) Ω)
    (p : MvPolynomial (Fin 2) ℝ) : IntegrableOn (fun z ↦ eval2Prod p z * W z) Ω := by
  classical
  rw [show (fun z : ℝ × ℝ ↦ eval2Prod p z * W z) =
      fun z ↦ ∑ s ∈ p.support, p.coeff s * (z.1 ^ s 0 * z.2 ^ s 1 * W z) by
    ext z; rw [eval2Prod_def, eval_eq']
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring]
  exact integrable_finsetSum p.support fun s _ ↦ (hmom (s 0) (s 1)).const_mul (p.coeff s)
variable {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
/-- For a bivariate weight `W` on `Ω`, `eval2Prod p * W` is integrable on `Ω`. -/
theorem IsBivariateWeight.integrableOn_eval_mul_weight (hW : IsBivariateWeight Ω W)
    (p : MvPolynomial (Fin 2) ℝ) : IntegrableOn (fun z ↦ eval2Prod p z * W z) Ω :=
  integrableOn_eval_mul_weight_of_moments hW.integrable_moments p

/-- For a bivariate weight `W` on `Ω`, `eval2Prod p * eval2Prod q * W` is integrable on `Ω`. -/
theorem IsBivariateWeight.integrableOn_eval_mul_eval_mul_weight (hW : IsBivariateWeight Ω W)
    (p q : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun z ↦ eval2Prod p z * eval2Prod q z * W z) Ω := by
  simpa [eval2Prod_mul, mul_assoc] using hW.integrableOn_eval_mul_weight (p * q)

/-- Left additivity of `bivariateInner` for a bivariate weight. -/
theorem IsBivariateWeight.bivariateInner_add_left (hW : IsBivariateWeight Ω W)
    (p₁ p₂ q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W (p₁ + p₂) q = bivariateInner Ω W p₁ q + bivariateInner Ω W p₂ q :=
  bivariateInner_add_left_of_integrableOn (hW.integrableOn_eval_mul_eval_mul_weight p₁ q)
    (hW.integrableOn_eval_mul_eval_mul_weight p₂ q)

/-- Left scalar linearity of `bivariateInner` for a bivariate weight. -/
theorem IsBivariateWeight.bivariateInner_smul_left (_ : IsBivariateWeight Ω W)
    (a : ℝ) (p q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W (a • p) q = a * bivariateInner Ω W p q :=
  BivariateOrthogonal.bivariateInner_smul_left Ω W a p q

/-- Left finite-sum linearity of `bivariateInner` for a bivariate weight. -/
theorem IsBivariateWeight.bivariateInner_sum_left (hW : IsBivariateWeight Ω W) {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ) (q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W (∑ i ∈ s, f i) q = ∑ i ∈ s, bivariateInner Ω W (f i) q :=
  bivariateInner_sum_left_of_integrableOn s f q fun i _ ↦
    hW.integrableOn_eval_mul_eval_mul_weight (f i) q

/-- Right finite-sum linearity of `bivariateInner` for a bivariate weight. -/
theorem IsBivariateWeight.bivariateInner_sum_right (hW : IsBivariateWeight Ω W) {ι : Type*}
    (s : Finset ι) (p : MvPolynomial (Fin 2) ℝ) (g : ι → MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W p (∑ i ∈ s, g i) = ∑ i ∈ s, bivariateInner Ω W p (g i) := by
  simp_rw [bivariateInner_comm _ _ p]; exact hW.bivariateInner_sum_left s g p

/-- Action of a left matrix linear combination on `bivariateGram` for a bivariate weight. -/
theorem IsBivariateWeight.bivariateGram_mulVec_left (hW : IsBivariateWeight Ω W) {m r s : ℕ}
    (A : Matrix (Fin m) (Fin r) ℝ) (v : Fin r → MvPolynomial (Fin 2) ℝ)
    (w : Fin s → MvPolynomial (Fin 2) ℝ) :
    bivariateGram Ω W ((A.map C) *ᵥ v) w = A * bivariateGram Ω W v w :=
  bivariateGram_mulVec_left_of_integrableOn hW.integrableOn_eval_mul_eval_mul_weight A v w

/-- Action of a right matrix linear combination on `bivariateGram` for a bivariate weight. -/
theorem IsBivariateWeight.bivariateGram_mulVec_right (hW : IsBivariateWeight Ω W) {r s m : ℕ}
    (B : Matrix (Fin m) (Fin s) ℝ) (v : Fin r → MvPolynomial (Fin 2) ℝ)
    (w : Fin s → MvPolynomial (Fin 2) ℝ) :
    bivariateGram Ω W v ((B.map C) *ᵥ w) = bivariateGram Ω W v w * Bᵀ :=
  bivariateGram_mulVec_right_of_integrableOn hW.integrableOn_eval_mul_eval_mul_weight B v w

/-- For a bivariate weight, the Gram matrix of any linearly independent tuple is positive
definite. -/
theorem IsBivariateWeight.gram_posDef (hW : IsBivariateWeight Ω W) {r : ℕ}
    {v : Fin r → MvPolynomial (Fin 2) ℝ} (hv : LinearIndependent ℝ v) :
    (bivariateGram Ω W v v).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; simp [bivariateInner_comm]) ?_
  intro x hx
  have hpos := hW.posDef (∑ i : Fin r, x i • v i) fun h0 ↦
    hx (funext fun i ↦ linearIndependent_iff'.mp hv Finset.univ x h0 i (Finset.mem_univ i))
  have hlhs : star x ⬝ᵥ (bivariateGram Ω W v v *ᵥ x) =
      ∑ i : Fin r, ∑ j : Fin r, x i * x j * bivariateInner Ω W (v i) (v j) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, bivariateGram_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs : bivariateInner Ω W (∑ i : Fin r, x i • v i) (∑ j : Fin r, x j • v j) =
      ∑ i : Fin r, ∑ j : Fin r, x i * x j * bivariateInner Ω W (v i) (v j) := by
    rw [hW.bivariateInner_sum_left]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hW.bivariateInner_sum_right]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [BivariateOrthogonal.bivariateInner_smul_left, bivariateInner_smul_right]; ring
  rwa [hlhs, ← hrhs]

private lemma volume_eval2Prod_eq_zero {p : MvPolynomial (Fin 2) ℝ} (hp : p ≠ 0) :
    volume {z : ℝ × ℝ | eval2Prod p z = 0} = 0 := by
  let Z : Set (ℝ × ℝ) := {z : ℝ × ℝ | eval2Prod p z = 0}
  have hZ_meas : MeasurableSet Z :=
    (isClosed_singleton.preimage (continuous_eval2Prod p)).measurableSet
  let q : Polynomial (MvPolynomial (Fin 1) ℝ) := finSuccEquiv ℝ 1 p
  have hq_ne : q ≠ 0 := fun h ↦ hp ((finSuccEquiv ℝ 1).injective (by simpa [q] using h))
  let r : MvPolynomial (Fin 1) ℝ := q.coeff q.natDegree
  have hr_ne : r ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  let r₀ : Polynomial ℝ := Polynomial.map (eval Fin.elim0) (finSuccEquiv ℝ 0 r)
  have hr₀_ne : r₀ ≠ 0 :=
    (Polynomial.map_ne_zero_iff fun a b hab ↦ by
      have hc (u : MvPolynomial (Fin 0) ℝ) : u = C (u.coeff 0) :=
        totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ ↦ by
          have hs : s = 0 := Finsupp.ext fun i ↦ Fin.elim0 i; simp [hs]))
      rw [hc a, hc b, eval_C, eval_C] at hab; rw [hc a, hc b, hab]).2
      fun h ↦ hr_ne ((finSuccEquiv ℝ 0).injective (by simpa using h))
  have hae_y : ∀ᵐ y ∂(volume : Measure ℝ), eval ![y] r ≠ 0 := by
    rw [ae_iff]; simpa only [not_not] using ((r₀.roots.toFinset.finite_toSet).subset fun y hy ↦ by
      have hcons : (Fin.cons y Fin.elim0 : Fin 1 → ℝ) = ![y] := by ext i; fin_cases i; rfl
      simp only [Set.mem_ofPred_eq] at hy; rw [← hcons, eval_eq_eval_mv_eval'] at hy
      simpa using (Polynomial.mem_roots hr₀_ne).2 hy).measure_zero volume
  have hswap_null : volume (Prod.swap ⁻¹' Z) = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null (measurable_swap hZ_meas)]
    filter_upwards [hae_y] with y hy
    have hqy_ne : Polynomial.map (eval ![y]) q ≠ 0 := fun h0 ↦
      hy (by simpa [r] using congrArg (fun f : Polynomial ℝ ↦ f.coeff q.natDegree) h0)
    refine ((Polynomial.map (eval ![y]) q).roots.toFinset.finite_toSet.subset
        fun x hx ↦ ?_).measure_zero volume
    have hcons : (Fin.cons x ![y] : Fin 2 → ℝ) = ![x, y] := by ext i; fin_cases i <;> rfl
    simp only [Set.mem_preimage, Prod.swap_prod_mk, Z, Set.mem_ofPred_eq, eval2Prod_def] at hx
    rw [← hcons, eval_eq_eval_mv_eval' ![y] x p] at hx
    simpa using (Polynomial.mem_roots hqy_ne).2 hx
  have hpres : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  simpa [hpres.measure_preimage hZ_meas.nullMeasurableSet] using hswap_null

/-- Any nonnegative measurable weight on `Ω` with finite moments and `0 < ∫ z in Ω, W z` is a
bivariate weight. -/
theorem isBivariateWeight_of_nonneg_pos_integral (hΩ : MeasurableSet Ω)
    (hW_nonneg : ∀ z ∈ Ω, 0 ≤ W z)
    (hW_int : ∀ h k : ℕ, IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ h * z.2 ^ k * W z) Ω)
    (hW_pos : 0 < ∫ z in Ω, W z) : IsBivariateWeight Ω W where
  measurableSet := hΩ; nonneg := hW_nonneg; integrable_moments := hW_int
  posDef p hp := by
    let f : ℝ × ℝ → ℝ := fun z ↦ eval2Prod p z * eval2Prod p z * W z
    have hf_int : IntegrableOn f Ω := by
      simpa [f, eval2Prod_mul, mul_assoc] using
        integrableOn_eval_mul_weight_of_moments hW_int (p * p)
    have hsuppW : 0 < volume (Function.support W ∩ Ω) :=
      (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem hΩ hW_nonneg)
        (by simpa using hW_int 0 0)).1 hW_pos
    have hsub : Function.support W ∩ Ω ⊆
        (Function.support f ∩ Ω) ∪ {z : ℝ × ℝ | eval2Prod p z = 0} := by
      intro z ⟨hWz, hzΩ⟩
      exact if hpz : eval2Prod p z = 0 then Or.inr hpz else Or.inl ⟨by simp [f, hpz, hWz], hzΩ⟩
    have hmeas_le : volume (Function.support W ∩ Ω) ≤
        volume (Function.support f ∩ Ω) + volume {z : ℝ × ℝ | eval2Prod p z = 0} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [volume_eval2Prod_eq_zero hp, add_zero] at hmeas_le
    exact (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem hΩ fun z hz ↦
      mul_nonneg (mul_self_nonneg _) (hW_nonneg z hz)) hf_int).2 (hsuppW.trans_le hmeas_le)
end BivariateWeight
section BivariateMonicOPS
/-- A bivariate monic polynomial system `P` is an **orthogonal polynomial system (MOPS)** on
`Ω ⊆ ℝ × ℝ` with respect to `W` and Gram sequence `G` if `P` is a monic PS, all pairwise and
coordinate-shifted inner products are integrable on `Ω`, each `G n` is positive definite, and
`(P m, P n) = G n` for `m = n` and `0` for `m ≠ n`. -/
structure IsBivariateMonicOPS (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop where
  /-- `P` is a bivariate monic polynomial system. -/
  monicPS : IsBivariateMonicPS P
  /-- All pairwise weighted products `P m i * P n j * W` are integrable on `Ω`. -/
  integrable : ∀ m n : ℕ, ∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
    IntegrableOn (fun z ↦ eval2Prod (P m i) z * eval2Prod (P n j) z * W z) Ω
  /-- All coordinate-shifted weighted products `(X k * P m i) * P n j * W` are integrable on `Ω`. -/
  integrable_mul_x : ∀ m n : ℕ, ∀ (k : Fin 2) (i : Fin (m + 1)) (j : Fin (n + 1)),
    IntegrableOn (fun z ↦ eval2Prod (X k * P m i) z * eval2Prod (P n j) z * W z) Ω
  /-- Each degree-`n` Gram matrix `G n` is symmetric positive definite. -/
  posDef : ∀ n : ℕ, (G n).PosDef
  /-- Block orthogonality: diagonal Gram blocks equal `G n`, off-diagonal blocks vanish. -/
  ortho : (∀ n : ℕ, bivariateGram Ω W (P n) (P n) = G n) ∧
    ∀ m n : ℕ, m ≠ n → bivariateGram Ω W (P m) (P n) = 0
namespace IsBivariateMonicOPS
variable {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
  {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
  {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
/-- Diagonal Gram block identity `(P n, P n) = G n`. -/
theorem bivariateGram_eq (hP : IsBivariateMonicOPS Ω W P G) (n : ℕ) :
    bivariateGram Ω W (P n) (P n) = G n := hP.ortho.1 n

/-- Off-diagonal Gram block vanishing `(P m, P n) = 0` for `m ≠ n`. -/
theorem bivariateGram_ne (hP : IsBivariateMonicOPS Ω W P G) {m n : ℕ} (hmn : m ≠ n) :
    bivariateGram Ω W (P m) (P n) = 0 := hP.ortho.2 m n hmn

/-- Entrywise orthogonality `bivariateInner Ω W (P m i) (P n j) = 0` for `m ≠ n`. -/
theorem bivariateInner_ne (hP : IsBivariateMonicOPS Ω W P G) {m n : ℕ} (hmn : m ≠ n)
    (i : Fin (m + 1)) (j : Fin (n + 1)) : bivariateInner Ω W (P m i) (P n j) = 0 := by
  simpa using congrArg (fun M : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ ↦ M i j)
    (hP.bivariateGram_ne hmn)

/-- Every polynomial pair `eval2Prod p * eval2Prod q * W` is integrable on `Ω` for a MOPS. -/
theorem integrableOn_eval_mul_eval_mul_weight (hP : IsBivariateMonicOPS Ω W P G)
    (p q : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun z ↦ eval2Prod p z * eval2Prod q z * W z) Ω := by
  obtain ⟨a, ha⟩ := hP.monicPS.exists_sum_repr
    (mem_restrictTotalDegree_biv.2 (le_rfl : p.totalDegree ≤ _))
  obtain ⟨b, hb⟩ := hP.monicPS.exists_sum_repr
    (mem_restrictTotalDegree_biv.2 (le_rfl : q.totalDegree ≤ _))
  rw [show (fun z : ℝ × ℝ ↦ eval2Prod p z * eval2Prod q z * W z) =
      fun z ↦ ∑ m ∈ Finset.range (p.totalDegree + 1), ∑ i : Fin (m + 1),
        ∑ n ∈ Finset.range (q.totalDegree + 1), ∑ j : Fin (n + 1),
          (a m i * b n j) * (eval2Prod (P m i) z * eval2Prod (P n j) z * W z) by
    ext z; conv_lhs => rw [ha, hb]; simp only [eval2Prod_sum, ← smul_eq_C_mul, eval2Prod_smul]
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  exact integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun j _ ↦
      (hP.integrable m n i j).const_mul _

/-- Every polynomial weighted product `eval2Prod p * W` is integrable on `Ω` for a MOPS. -/
theorem integrableOn_eval_mul_weight (hP : IsBivariateMonicOPS Ω W P G)
    (p : MvPolynomial (Fin 2) ℝ) : IntegrableOn (fun z ↦ eval2Prod p z * W z) Ω := by
  simpa using hP.integrableOn_eval_mul_eval_mul_weight p 1

/-- Left additivity of `bivariateInner` for a MOPS. -/
theorem bivariateInner_add_left (hP : IsBivariateMonicOPS Ω W P G)
    (p₁ p₂ q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W (p₁ + p₂) q = bivariateInner Ω W p₁ q + bivariateInner Ω W p₂ q :=
  bivariateInner_add_left_of_integrableOn (hP.integrableOn_eval_mul_eval_mul_weight p₁ q)
    (hP.integrableOn_eval_mul_eval_mul_weight p₂ q)

/-- Left finite-sum linearity of `bivariateInner` for a MOPS. -/
theorem bivariateInner_sum_left (hP : IsBivariateMonicOPS Ω W P G) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℝ) (q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W (∑ i ∈ s, f i) q = ∑ i ∈ s, bivariateInner Ω W (f i) q :=
  bivariateInner_sum_left_of_integrableOn s f q fun i _ ↦
    hP.integrableOn_eval_mul_eval_mul_weight (f i) q

/-- Right finite-sum linearity of `bivariateInner` for a MOPS. -/
theorem bivariateInner_sum_right (hP : IsBivariateMonicOPS Ω W P G) {ι : Type*} (s : Finset ι)
    (p : MvPolynomial (Fin 2) ℝ) (g : ι → MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W p (∑ i ∈ s, g i) = ∑ i ∈ s, bivariateInner Ω W p (g i) := by
  simp_rw [bivariateInner_comm _ _ p]; exact hP.bivariateInner_sum_left s g p

/-- Every `P n i` is orthogonal to every polynomial `q` of strictly lower total degree. -/
theorem bivariateInner_eval_mul_eq_zero_of_totalDegree_lt (hP : IsBivariateMonicOPS Ω W P G)
    {n : ℕ} (i : Fin (n + 1)) {q : MvPolynomial (Fin 2) ℝ} (hq : q.totalDegree < n) :
    bivariateInner Ω W (P n i) q = 0 := by
  cases n with
  | zero => exact absurd hq (Nat.not_lt_zero _)
  | succ m =>
    obtain ⟨c, hc⟩ := hP.monicPS.exists_sum_repr
      (mem_restrictTotalDegree_biv.2 (Nat.lt_succ_iff.mp hq))
    rw [hc, hP.bivariateInner_sum_right]; refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [hP.bivariateInner_sum_right]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← smul_eq_C_mul, bivariateInner_smul_right,
      hP.bivariateInner_ne (Nat.ne_of_gt (Finset.mem_range.mp hd)) i j, mul_zero]

/-- Action of a left matrix linear combination on `bivariateGram` for a MOPS. -/
theorem bivariateGram_linear_map_left (hP : IsBivariateMonicOPS Ω W P G)
    {m r s : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (v : Fin r → MvPolynomial (Fin 2) ℝ) (w : Fin s → MvPolynomial (Fin 2) ℝ) :
    bivariateGram Ω W ((A.map C) *ᵥ v) w = A * bivariateGram Ω W v w :=
  bivariateGram_mulVec_left_of_integrableOn hP.integrableOn_eval_mul_eval_mul_weight A v w

/-- Action of a right matrix linear combination on `bivariateGram` for a MOPS. -/
theorem bivariateGram_linear_map_right (hP : IsBivariateMonicOPS Ω W P G)
    {r s m : ℕ} (B : Matrix (Fin m) (Fin s) ℝ)
    (v : Fin r → MvPolynomial (Fin 2) ℝ) (w : Fin s → MvPolynomial (Fin 2) ℝ) :
    bivariateGram Ω W v ((B.map C) *ᵥ w) = bivariateGram Ω W v w * Bᵀ :=
  bivariateGram_mulVec_right_of_integrableOn hP.integrableOn_eval_mul_eval_mul_weight B v w

/-- Each Gram matrix `G n` of a MOPS is invertible. -/
theorem isUnit_gram (hP : IsBivariateMonicOPS Ω W P G) (n : ℕ) : IsUnit (G n) :=
  (hP.posDef n).isUnit

/-- Right inverse identity `G n * (G n)⁻¹ = 1`. -/
theorem gram_mul_gram_inv (hP : IsBivariateMonicOPS Ω W P G) (n : ℕ) : G n * (G n)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hP.isUnit_gram n))

/-- Left inverse identity `(G n)⁻¹ * G n = 1`. -/
theorem gram_inv_mul_gram (hP : IsBivariateMonicOPS Ω W P G) (n : ℕ) : (G n)⁻¹ * G n = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hP.isUnit_gram n))

/-- Every Gram matrix `G n` of a MOPS is symmetric. -/
theorem isSymm_gram (hP : IsBivariateMonicOPS Ω W P G) (n : ℕ) : (G n)ᵀ = G n :=
  (hP.posDef n).isHermitian

/-- Spanning property of a MOPS on `restrictTotalDegree (Fin 2) ℝ d`. -/
theorem exists_sum_repr (hP : IsBivariateMonicOPS Ω W P G) {d : ℕ}
    {p : MvPolynomial (Fin 2) ℝ} (hp : p ∈ restrictTotalDegree (Fin 2) ℝ d) :
    ∃ c : ∀ m : ℕ, Fin (m + 1) → ℝ,
      p = ∑ m ∈ Finset.range (d + 1), ∑ k : Fin (m + 1), C (c m k) * P m k :=
  hP.monicPS.exists_sum_repr hp

/-- Explicit Fourier–Gram projection expansion for every polynomial of degree at most `d`. -/
theorem eq_sum_proj (hP : IsBivariateMonicOPS Ω W P G) {d : ℕ}
    {p : MvPolynomial (Fin 2) ℝ} (hp : p ∈ restrictTotalDegree (Fin 2) ℝ d) :
    p = ∑ m ∈ Finset.range (d + 1), ∑ k : Fin (m + 1),
      C (((G m)⁻¹ *ᵥ (fun j ↦ bivariateInner Ω W p (P m j))) k) * P m k := by
  obtain ⟨a, ha⟩ := hP.exists_sum_repr hp; conv_lhs => rw [ha]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hinner : (fun j : Fin (m + 1) ↦ bivariateInner Ω W p (P m j)) = G m *ᵥ a m := by
    ext j
    rw [show bivariateInner Ω W p (P m j) =
        bivariateInner Ω W (∑ n ∈ Finset.range (d + 1), ∑ k : Fin (n + 1), C (a n k) * P n k)
          (P m j) by rw [← ha], hP.bivariateInner_sum_left, Finset.sum_eq_single m]
    · rw [hP.bivariateInner_sum_left, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← smul_eq_C_mul, bivariateInner_smul_left]
      have hG : bivariateInner Ω W (P m k) (P m j) = G m j k := by
        have h1 := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦ M k j)
          (hP.bivariateGram_eq m)
        simpa [bivariateGram_apply] using h1.trans (congrArg (fun M ↦ M j k) (hP.isSymm_gram m))
      rw [hG, mul_comm]
    · intro n _ hnm; rw [hP.bivariateInner_sum_left]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← smul_eq_C_mul, bivariateInner_smul_left, hP.bivariateInner_ne hnm k j, mul_zero]
    · intro hnot; exact absurd hm hnot
  rw [show (G m)⁻¹ *ᵥ (fun j ↦ bivariateInner Ω W p (P m j)) = a m by
    rw [hinner, Matrix.mulVec_mulVec, hP.gram_inv_mul_gram m, Matrix.one_mulVec]]
end IsBivariateMonicOPS
/-- Construct an `IsBivariateMonicOPS` from a bivariate weight `W` and an orthogonal monic
polynomial system `P`. -/
theorem isBivariateMonicOPS_of_isBivariateWeight {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    (hW : IsBivariateWeight Ω W) {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hP : IsBivariateMonicPS P)
    (hortho : ∀ m n : ℕ, m ≠ n → bivariateGram Ω W (P m) (P n) = 0) :
    IsBivariateMonicOPS Ω W P (fun n ↦ bivariateGram Ω W (P n) (P n)) where
  monicPS := hP; integrable m n i j := hW.integrableOn_eval_mul_eval_mul_weight (P m i) (P n j)
  integrable_mul_x m n k i j := hW.integrableOn_eval_mul_eval_mul_weight (X k * P m i) (P n j)
  posDef n := hW.gram_posDef (hP.linearIndependent_level n); ortho := ⟨fun _ ↦ rfl, hortho⟩
end BivariateMonicOPS
section NonVacuityWitnesses
/-- The unit square `[0, 1] × [0, 1]` with constant weight `1` is a bivariate weight. -/
theorem isBivariateWeight_Icc_unitSquare :
    IsBivariateWeight (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (fun _ ↦ 1) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  refine isBivariateWeight_of_nonneg_pos_integral (measurableSet_Icc.prod measurableSet_Icc)
    (fun _ _ ↦ zero_le_one) (fun h k ↦ (show Continuous (fun z : ℝ × ℝ ↦
      z.1 ^ h * z.2 ^ k * (1 : ℝ)) by fun_prop).continuousOn.integrableOn_compact hcomp) ?_
  simp only [setIntegral_const, smul_eq_mul, mul_one]
  rw [Measure.volume_eq_prod, measureReal_def, Measure.prod_prod]; simp [Real.volume_Icc]

private lemma exists_ortho_lift {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ} (hW : IsBivariateWeight Ω W)
    (m r : ℕ) (B : Fin r → MvPolynomial (Fin 2) ℝ) (hB_li : LinearIndependent ℝ B)
    (hB_mem : ∀ a, B a ∈ restrictTotalDegree (Fin 2) ℝ m)
    (hB_span : ∀ q ∈ restrictTotalDegree (Fin 2) ℝ m, ∃ α : Fin r → ℝ, q = ∑ a, C (α a) * B a)
    (k : Fin (m + 2)) :
    ∃ p : MvPolynomial (Fin 2) ℝ, p - bivariateXVec ℝ (m + 1) k ∈ restrictTotalDegree (Fin 2) ℝ m ∧
      ∀ q ∈ restrictTotalDegree (Fin 2) ℝ m, bivariateInner Ω W p q = 0 := by
  let M := bivariateGram Ω W B B
  let u : Fin r → ℝ := fun a ↦ bivariateInner Ω W (bivariateXVec ℝ (m + 1) k) (B a)
  let c : Fin r → ℝ := M⁻¹ *ᵥ u
  refine ⟨bivariateXVec ℝ (m + 1) k - ∑ a, C (c a) * B a, ?_, ?_⟩
  · rw [sub_sub_cancel_left]; refine Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ ↦ ?_)
    rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (hB_mem a)
  · have hM_pos : M.PosDef := hW.gram_posDef hB_li
    have hM_inv : M * M⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM_pos.isUnit)
    have hB_orth (b : Fin r) :
        bivariateInner Ω W (bivariateXVec ℝ (m + 1) k - ∑ a, C (c a) * B a) (B b) = 0 := by
      rw [show bivariateXVec ℝ (m + 1) k - ∑ a, C (c a) * B a =
          bivariateXVec ℝ (m + 1) k + (-1 : ℝ) • ∑ a, C (c a) * B a by
          rw [neg_one_smul, sub_eq_add_neg],
        hW.bivariateInner_add_left, hW.bivariateInner_smul_left, hW.bivariateInner_sum_left]
      have hsum : ∑ a, bivariateInner Ω W (C (c a) * B a) (B b) = u b := by
        have hterm (a : Fin r) : bivariateInner Ω W (C (c a) * B a) (B b) = M b a * c a := by
          rw [← smul_eq_C_mul, hW.bivariateInner_smul_left,
            show bivariateInner Ω W (B a) (B b) = M b a from
              congrArg (fun X ↦ X b a) hM_pos.isHermitian, mul_comm]
        simp_rw [hterm]; change (M *ᵥ (M⁻¹ *ᵥ u)) b = u b
        rw [Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec]
      rw [hsum]; ring
    intro q hq; obtain ⟨α, hα⟩ := hB_span q hq
    rw [hα, hW.bivariateInner_sum_right]
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [← smul_eq_C_mul, bivariateInner_smul_right, hB_orth a, mul_zero]

/-- Every bivariate weight `(Ω, W)` admits a bivariate monic orthogonal polynomial system
`(P, G)`. -/
theorem exists_isBivariateMonicOPS {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    (hW : IsBivariateWeight Ω W) :
    ∃ (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
      (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), IsBivariateMonicOPS Ω W P G := by
  classical
  have hstep (m : ℕ) (k : Fin (m + 2)) :
      ∃ p : MvPolynomial (Fin 2) ℝ,
        p - bivariateXVec ℝ (m + 1) k ∈ restrictTotalDegree (Fin 2) ℝ m ∧
          ∀ q ∈ restrictTotalDegree (Fin 2) ℝ m, bivariateInner Ω W p q = 0 := by
    let b := Module.finBasis ℝ (restrictTotalDegree (Fin 2) ℝ m)
    refine exists_ortho_lift hW m _ (fun a ↦ (b a : MvPolynomial (Fin 2) ℝ))
      (b.linearIndependent.map' (restrictTotalDegree (Fin 2) ℝ m).subtype
        (Submodule.ker_subtype _))
      (fun a ↦ (b a).property) (fun q hq ↦ ⟨fun a ↦ b.repr ⟨q, hq⟩ a, ?_⟩) k
    have hrep := congrArg Subtype.val (b.sum_repr ⟨q, hq⟩)
    rw [Submodule.coe_sum] at hrep
    simp only [SetLike.val_smul] at hrep
    conv_lhs => rw [← hrep]
    simp [smul_eq_C_mul]
  let P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ
    | 0 => fun _ ↦ 1
    | m + 1 => fun k ↦ (hstep m k).choose
  have hP_monic : IsBivariateMonicPS P := ⟨rfl, fun m k ↦ (hstep m k).choose_spec.1⟩
  have hP_ortho : ∀ m n : ℕ, m ≠ n → bivariateGram Ω W (P m) (P n) = 0 := by
    intro m n hmn; ext i j; rw [bivariateGram_apply, Matrix.zero_apply]
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · cases n with | zero => omega | succ n' =>
      rw [bivariateInner_comm]
      exact (hstep n' j).choose_spec.2 _ (restrictTotalDegree_mono_biv
        (Nat.lt_succ_iff.mp hlt) (hP_monic.mem_restrictTotalDegree m i))
    · cases m with | zero => omega | succ m' =>
      exact (hstep m' i).choose_spec.2 _ (restrictTotalDegree_mono_biv
        (Nat.lt_succ_iff.mp hgt) (hP_monic.mem_restrictTotalDegree n j))
  exact ⟨P, fun n ↦ bivariateGram Ω W (P n) (P n),
    isBivariateMonicOPS_of_isBivariateWeight hW hP_monic hP_ortho⟩

/-- Non-vacuity positive witness: `[0, 1] × [0, 1]` with weight `1` admits a bivariate MOPS. -/
theorem exists_isBivariateMonicOPS_Icc_unitSquare :
    ∃ (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
      (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      IsBivariateMonicOPS (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (fun _ ↦ 1) P G :=
  exists_isBivariateMonicOPS isBivariateWeight_Icc_unitSquare

/-- Negative witness: the identically zero weight is never a bivariate weight. -/
theorem not_isBivariateWeight_zero (Ω : Set (ℝ × ℝ)) : ¬ IsBivariateWeight Ω (fun _ ↦ 0) := by
  intro hW; have hpos := hW.posDef 1 one_ne_zero; simp [bivariateInner_def] at hpos

/-- Negative witness: no `(P, G)` is a bivariate MOPS with respect to the zero weight. -/
theorem not_isBivariateMonicOPS_zero_weight (Ω : Set (ℝ × ℝ))
    (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ¬ IsBivariateMonicOPS Ω (fun _ ↦ 0) P G := by
  intro hP; have hdiag : 0 < G 0 0 0 := (hP.posDef 0).diag_pos
  have hG0 : G 0 0 0 = 0 := by
    simpa [bivariateGram_apply, bivariateInner_def] using
      congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) (hP.bivariateGram_eq 0).symm
  linarith
end NonVacuityWitnesses
end BivariateOrthogonal
