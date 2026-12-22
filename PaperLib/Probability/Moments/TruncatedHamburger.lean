module

public import PaperLib.Analysis.TotalPositivity.PosDefCriterion
public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
public import PaperLib.Probability.Moments.Hamburger
public import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# The Truncated Hamburger Moment Problem and Factorial Hankel Positivity

This module develops the truncated Hamburger moment theorem on $\mathbb{R}$, factorial Hankel
determinant positivity, and independent realization on atomless standard Borel probability spaces:

1. **Factorial Hankel factorization and positive definiteness**: the lower-triangular
   binomial-factorial matrix $L_{i, m} = \binom{i}{m}^2 (i - m)!$ yields the exact congruence
   $H_N((k!)_{k \ge 0}) = L \mathrm{diag}((m!)^2) L^{\mathsf{T}}$, proving
   $\det H_N((k!)) = \prod_{m=0}^{N-1} (m!)^2$ and strict positive definiteness via Sylvester's
   leading-minor criterion.
2. **Truncated Hamburger moment theorem**: a finite tuple $(x_1, \dots, x_n) \in \mathbb{R}^n$
   is the moment sequence up to order $n$ of a Borel probability measure with finite $n$-th moment
   if and only if there exists a sequence $s : \mathbb{N} \to \mathbb{R}$ with $s_0 = 1$,
   $s_\ell = x_\ell$ ($1 \le \ell \le n$), and positive semidefinite Hankel matrix
   $H_{\lfloor n / 2 \rfloor + 2}(s)$ (equivalently, extending $(1, x_1, \dots, x_n)$ by one real
   parameter when $n$ is odd or two when $n$ is even).
3. **Independent realization and sharpness witnesses**: on any atomless standard Borel probability
   space, two truncated Hamburger moment tuples of order $n$ are realized by independent $L^n$
   random variables, separated from non-moment tuples by factorial, `(0, 0, 0, 1)`, and `(2, 1)`
   witnesses.

## Main declarations

- `MeasureTheory.factorialHankelL`, `MeasureTheory.factorialHankelL_def`,
  `MeasureTheory.factorialHankelL_apply`, `MeasureTheory.isLowerTriangular_factorialHankelL`,
  `MeasureTheory.det_factorialHankelL`,
  `MeasureTheory.factorialHankel_eq_mul_diagonal_mul_transpose`,
  `MeasureTheory.det_factorialHankel`,
  `MeasureTheory.hankelMatrix_factorial_eq_mul_diagonal_mul_transpose`,
  `MeasureTheory.det_hankelMatrix_factorial`, `MeasureTheory.posDef_hankelMatrix_factorial`.
- `MeasureTheory.hankelMatrix_congr`, `MeasureTheory.leadingPrincipalSubmatrix_hankelMatrix`.
- `ProbabilityTheory.IsTruncatedHamburgerMoment`,
  `ProbabilityTheory.isTruncatedHamburgerMoment_def`,
  `ProbabilityTheory.isTruncatedHamburgerMoment_iff`,
  `ProbabilityTheory.isTruncatedHamburgerMoment_zero`,
  `ProbabilityTheory.isTruncatedHamburgerMoment_mono`, `ProbabilityTheory.integrable_pow_of_memLp`.
- `ProbabilityTheory.exists_finset_supported_probabilityMeasure_of_isTruncatedHamburgerMoment`,
  `ProbabilityTheory.isTruncatedHamburgerMoment_implies_exists_posSemidef`,
  `ProbabilityTheory.exists_isTruncatedHamburgerMoment_of_posSemidef`,
  `ProbabilityTheory.isTruncatedHamburgerMoment_iff_exists_posSemidef`,
  `ProbabilityTheory.isTruncatedHamburgerMoment_iff_exists_fin_posSemidef`.
- `ProbabilityTheory.exists_indepFun_memLp_of_isTruncatedHamburgerMoment`,
  `ProbabilityTheory.exists_truncatedHamburger_witness`.

## References

* Sofia de la Cerda, *A Characterization of the Cumulants as Continuous Moment-Based
  Statistics*, arXiv:2606.29615 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

section FactorialHankel

namespace MeasureTheory

/-- Lower-triangular binomial-factorial matrix `L` of size `N × N` over a commutative ring `R`,
with `(i, m)`-entry `(i.choose m) ^ 2 * (i - m)!`. -/
def factorialHankelL (N : ℕ) (R : Type*) [CommRing R] : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i m ↦ ((i.val.choose m.val) ^ 2 * (i.val - m.val).factorial : R)

/-- Definitional unfolding of `MeasureTheory.factorialHankelL`. -/
lemma factorialHankelL_def (N : ℕ) (R : Type*) [CommRing R] :
    factorialHankelL N R =
      Matrix.of fun (i m : Fin N) ↦ ((i.val.choose m.val) ^ 2 * (i.val -
          m.val).factorial : R) := rfl

/-- The `(i, m)`-entry of `factorialHankelL N R` is `(i.choose m) ^ 2 * (i - m)!`. -/
@[simp, grind =]
theorem factorialHankelL_apply {N : ℕ} {R : Type*} [CommRing R] (i m : Fin N) :
    factorialHankelL N R i m = ((i.val.choose m.val) ^ 2 * (i.val - m.val).factorial : R) := rfl

/-- The binomial-factorial factor `factorialHankelL N R` is lower triangular. -/
theorem isLowerTriangular_factorialHankelL (N : ℕ) (R : Type*) [CommRing R] :
    (factorialHankelL N R).IsLowerTriangular := by
  intro i m him
  have hlt : i.val < m.val := Fin.lt_def.mp him
  simp [factorialHankelL_apply, Nat.choose_eq_zero_of_lt hlt]

/-- Every diagonal entry of `factorialHankelL N R` equals `1`, hence its determinant is `1`. -/
theorem det_factorialHankelL (N : ℕ) (R : Type*) [CommRing R] :
    (factorialHankelL N R).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (factorialHankelL N R)
    (isLowerTriangular_factorialHankelL N R)]
  exact Finset.prod_eq_one fun i _ ↦ by simp [factorialHankelL_apply]

private lemma nat_factorial_term_eq (i j m : ℕ) :
    ((i.choose m) ^ 2 * (i - m).factorial) * (m.factorial ^ 2) *
        ((j.choose m) ^ 2 * (j - m).factorial) =
      i.factorial * j.factorial * (i.choose m * j.choose m) := by
  rcases le_or_gt m i with hmi | hmi
  · rcases le_or_gt m j with hmj | hmj
    · have hi := Nat.choose_mul_factorial_mul_factorial hmi
      have hj := Nat.choose_mul_factorial_mul_factorial hmj
      calc
        ((i.choose m) ^ 2 * (i - m).factorial) * (m.factorial ^ 2) *
            ((j.choose m) ^ 2 * (j - m).factorial)
          = (i.choose m * m.factorial * (i - m).factorial) *
              (j.choose m * m.factorial * (j - m).factorial) *
              (i.choose m * j.choose m) := by ring
        _ = i.factorial * j.factorial * (i.choose m * j.choose m) := by rw [hi, hj]
    · simp [Nat.choose_eq_zero_of_lt hmj]
  · simp [Nat.choose_eq_zero_of_lt hmi]

private lemma sum_choose_mul_choose_eq {N : ℕ} (i j : Fin N) :
    ∑ m : Fin N, i.val.choose m.val * j.val.choose m.val = (i.val + j.val).choose i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ i.val.choose m * j.val.choose m) N]
  have hsub : Finset.range (i.val + 1) ⊆ Finset.range N := Finset.range_mono i.isLt
  rw [← Finset.sum_subset hsub fun m _ hm ↦ by
    rw [Finset.mem_range, not_lt] at hm
    rw [Nat.choose_eq_zero_of_lt hm, zero_mul]]
  have hsymm : ∑ m ∈ Finset.range (i.val + 1), i.val.choose m * j.val.choose m =
      ∑ m ∈ Finset.range (i.val + 1), j.val.choose m * i.val.choose (i.val - m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hm
    rw [Nat.choose_symm hm, mul_comm]
  rw [hsymm]
  symm
  rw [Nat.add_comm i.val j.val, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- **Congruence factorization of the factorial Hankel matrix** over any commutative ring `R`:
`((i + j)!)_{i, j < N} = L * diag((m!)^2) * Lᵀ` with `L = factorialHankelL N R`. -/
theorem factorialHankel_eq_mul_diagonal_mul_transpose (N : ℕ) (R : Type*) [CommRing R] :
    Matrix.of (fun i j : Fin N ↦ ((i.val + j.val).factorial : R)) =
      factorialHankelL N R * Matrix.diagonal (fun m : Fin N ↦ (m.val.factorial : R) ^ 2) *
        (factorialHankelL N R)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply,
    factorialHankelL_apply]
  have hnat : ∑ m : Fin N, (((i.val.choose m.val) ^ 2 * (i.val - m.val).factorial) *
      (m.val.factorial ^ 2) * ((j.val.choose m.val) ^ 2 * (j.val - m.val).factorial)) =
      (i.val + j.val).factorial := by
    simp_rw [nat_factorial_term_eq, ← Finset.mul_sum, sum_choose_mul_choose_eq]
    have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i.val j.val)
    rw [Nat.add_sub_cancel_left] at hmul
    calc
      i.val.factorial * j.val.factorial * (i.val + j.val).choose i.val
        = (i.val + j.val).choose i.val * i.val.factorial * j.val.factorial := by ring
      _ = (i.val + j.val).factorial := hmul
  have hcast := congrArg (Nat.cast : ℕ → R) hnat
  push_cast at hcast
  exact hcast.symm

/-- **Determinant of the factorial Hankel matrix** over any commutative ring `R`:
`det ((i + j)!)_{i, j < N} = ∏ m < N, (m!) ^ 2`. -/
theorem det_factorialHankel (N : ℕ) (R : Type*) [CommRing R] :
    (Matrix.of (fun i j : Fin N ↦ ((i.val + j.val).factorial : R))).det =
      ∏ m : Fin N, (m.val.factorial : R) ^ 2 := by
  rw [factorialHankel_eq_mul_diagonal_mul_transpose N R, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_factorialHankelL, Matrix.det_diagonal, one_mul, mul_one]

/-- **Congruence factorization of `hankelMatrix (fun ℓ ↦ (ℓ! : ℝ)) N`**:
`H_N((ℓ!)) = L * diag((m!)^2) * Lᵀ`. -/
theorem hankelMatrix_factorial_eq_mul_diagonal_mul_transpose (N : ℕ) :
    hankelMatrix (fun ℓ ↦ (ℓ.factorial : ℝ)) N =
      factorialHankelL N ℝ * Matrix.diagonal (fun m : Fin N ↦ (m.val.factorial : ℝ) ^ 2) *
        (factorialHankelL N ℝ)ᵀ :=
  factorialHankel_eq_mul_diagonal_mul_transpose N ℝ

/-- **Determinant of `hankelMatrix (fun ℓ ↦ (ℓ! : ℝ)) N`**:
`det H_N((ℓ!)) = ∏ m : Fin N, (m!) ^ 2`. -/
theorem det_hankelMatrix_factorial (N : ℕ) :
    (hankelMatrix (fun ℓ ↦ (ℓ.factorial : ℝ)) N).det =
      ∏ m : Fin N, (m.val.factorial : ℝ) ^ 2 :=
  det_factorialHankel N ℝ

/-- Congruence lemma: `hankelMatrix s N` depends only on `s 0, ..., s (2 * N - 2)`. -/
theorem hankelMatrix_congr {s t : ℕ → ℝ} {N : ℕ}
    (h : ∀ ℓ : ℕ, ℓ ≤ 2 * N - 2 → s ℓ = t ℓ) :
    hankelMatrix s N = hankelMatrix t N := by
  ext j k
  exact h _ (by have := j.isLt; have := k.isLt; omega)

/-- Every leading `p × p` principal submatrix of `hankelMatrix s N` (`p ≤ N`) equals
`hankelMatrix s p`. -/
theorem leadingPrincipalSubmatrix_hankelMatrix (s : ℕ → ℝ) {p N : ℕ} (hp : p ≤ N) :
    (hankelMatrix s N).leadingPrincipalSubmatrix hp = hankelMatrix s p := by
  ext i j
  rfl

/-- **Positive definiteness of the factorial Hankel matrix** for every order `N : ℕ`, proved via
Sylvester's leading-principal-minor criterion. -/
theorem posDef_hankelMatrix_factorial (N : ℕ) :
    (hankelMatrix (fun ℓ ↦ (ℓ.factorial : ℝ)) N).PosDef := by
  rw [(isHermitian_hankelMatrix _ N).posDef_iff_leadingPrincipalMinor_pos]
  intro p hp
  rw [Matrix.leadingPrincipalMinor_def, leadingPrincipalSubmatrix_hankelMatrix _ hp,
    det_hankelMatrix_factorial p]
  exact Finset.prod_pos fun m _ ↦ sq_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m.val))

end MeasureTheory

end FactorialHankel

section TruncatedHamburger

namespace ProbabilityTheory

open Polynomial

/-- A real sequence `x : ℕ → ℝ` is a **truncated Hamburger moment sequence of order `n`** if
there exists a Borel probability measure `μ` on `ℝ` with `id ∈ L^n(μ)` and
`∫ t, t ^ ℓ ∂μ = x ℓ` for every `1 ≤ ℓ ≤ n`. -/
def IsTruncatedHamburgerMoment (n : ℕ) (x : ℕ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ MemLp (id : ℝ → ℝ) n μ ∧
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n → ∫ t : ℝ, t ^ ℓ ∂μ = x ℓ

/-- Definitional unfolding of `ProbabilityTheory.IsTruncatedHamburgerMoment`. -/
lemma isTruncatedHamburgerMoment_def (n : ℕ) (x : ℕ → ℝ) :
    IsTruncatedHamburgerMoment n x =
      (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ MemLp (id : ℝ → ℝ) n μ ∧
        ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n → ∫ t : ℝ, t ^ ℓ ∂μ = x ℓ) := rfl

/-- Characterization of `ProbabilityTheory.IsTruncatedHamburgerMoment`. -/
@[simp, grind =]
theorem isTruncatedHamburgerMoment_iff {n : ℕ} {x : ℕ → ℝ} :
    IsTruncatedHamburgerMoment n x ↔
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ MemLp (id : ℝ → ℝ) n μ ∧
        ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n → ∫ t : ℝ, t ^ ℓ ∂μ = x ℓ := Iff.rfl

/-- Every sequence is a truncated Hamburger moment sequence of order `0` (witnessed by
`Measure.dirac 0`). -/
theorem isTruncatedHamburgerMoment_zero (x : ℕ → ℝ) : IsTruncatedHamburgerMoment 0 x :=
  ⟨Measure.dirac 0, inferInstance,
    memLp_dirac (by simp),
    fun _ h1 h0 ↦ absurd (h1.trans h0) (by decide)⟩

/-- Monotonicity of truncated Hamburger moment sequences in the truncation order. -/
theorem isTruncatedHamburgerMoment_mono {m n : ℕ} (hmn : m ≤ n) {x : ℕ → ℝ}
    (hx : IsTruncatedHamburgerMoment n x) : IsTruncatedHamburgerMoment m x := by
  obtain ⟨μ, hprob, hmem, hmom⟩ := hx
  exact ⟨μ, hprob, hmem.mono_exponent (by exact_mod_cast hmn),
    fun ℓ h1 hm ↦ hmom ℓ h1 (hm.trans hmn)⟩

/-- On any finite measure space, `MemLp X n P` implies integrability of every monomial `X ^ ℓ`
for `ℓ ≤ n`. -/
theorem integrable_pow_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {n ℓ : ℕ} (hX : MemLp X n P) (hℓ : ℓ ≤ n) :
    Integrable (fun ω ↦ X ω ^ ℓ) P := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · simp
  · have hXℓ : MemLp X ℓ P := hX.mono_exponent (by exact_mod_cast hℓ)
    have hnorm : Integrable (fun ω ↦ ‖X ω‖ ^ ℓ) P := hXℓ.integrable_norm_pow hℓ_pos.ne'
    have hmeas : AEStronglyMeasurable (fun ω ↦ X ω ^ ℓ) P :=
      (continuous_pow ℓ).comp_aestronglyMeasurable hX.aestronglyMeasurable
    exact hnorm.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ by simp [norm_pow])

private lemma moment_curve_interior_nonempty (n : ℕ) :
    let γ : ℝ → (Fin n → ℝ) := fun t i ↦ t ^ (i.val + 1)
    (interior (convexHull ℝ (Set.range γ))).Nonempty := by
  intro γ
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ((j.val : ℝ) + 1) ^ (i.val + 1)
  have hMT : Mᵀ = Matrix.diagonal (fun j : Fin n ↦ (j.val : ℝ) + 1) *
      Matrix.vandermonde (fun j : Fin n ↦ (j.val : ℝ) + 1) := by
    ext j i
    simp only [Matrix.transpose_apply, M, Matrix.of_apply, Matrix.diagonal_mul,
      Matrix.vandermonde_apply, pow_succ']
  have hinj : Function.Injective (fun j : Fin n ↦ (j.val : ℝ) + 1) := by
    intro a b hab
    have hab' : (a.val : ℝ) = (b.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hab')
  have hM_det : M.det ≠ 0 := by
    rw [← Matrix.det_transpose, hMT, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity) ?_
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hM_det_unit : IsUnit M.det := hM_det.isUnit
  have hMM' : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det_unit
  have hM'M : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_det_unit
  let eLin : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := M.mulVec
      invFun := M⁻¹.mulVec
      map_add' x y := Matrix.mulVec_add M x y
      map_smul' r x := Matrix.mulVec_smul M r x
      left_inv x := by rw [Matrix.mulVec_mulVec, hM'M, Matrix.one_mulVec]
      right_inv x := by rw [Matrix.mulVec_mulVec, hMM', Matrix.one_mulVec] }
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := eLin.toContinuousLinearEquiv
  let S : Set (Fin n → ℝ) := {c | (∀ j : Fin n, 0 < c j) ∧ ∑ j : Fin n, c j < 1}
  have hS_open : IsOpen S := by
    have h1 : IsOpen (⋂ j : Fin n, (fun c : Fin n → ℝ ↦ c j) ⁻¹' Set.Ioi 0) :=
      isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)
    have h2 : IsOpen ((fun c : Fin n → ℝ ↦ ∑ j : Fin n, c j) ⁻¹' Set.Iio 1) :=
      isOpen_Iio.preimage (continuous_finsetSum _ fun j _ ↦ continuous_apply j)
    have hS_eq : S = (⋂ j : Fin n, (fun c : Fin n → ℝ ↦ c j) ⁻¹' Set.Ioi 0) ∩
        ((fun c : Fin n → ℝ ↦ ∑ j : Fin n, c j) ⁻¹' Set.Iio 1) := by
      ext c
      simp [S]
    rw [hS_eq]
    exact h1.inter h2
  let c₀ : Fin n → ℝ := fun _ ↦ 1 / ((n : ℝ) + 1)
  have hc₀ : c₀ ∈ S := by
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp only [c₀, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div]
    exact (div_lt_one (by positivity)).mpr (lt_add_one (n : ℝ))
  have hS_sub : e '' S ⊆ convexHull ℝ (Set.range γ) := by
    rintro y ⟨c, hc, rfl⟩
    let w : Option (Fin n) → ℝ := fun o ↦ o.elim (1 - ∑ j : Fin n, c j) c
    let z : Option (Fin n) → (Fin n → ℝ) :=
      fun o ↦ o.elim (γ 0) (fun j ↦ γ ((j.val : ℝ) + 1))
    refine mem_convexHull_of_exists_fintype w z ?_ ?_ ?_ ?_
    · rintro (_ | j)
      · exact sub_nonneg.mpr hc.2.le
      · exact (hc.1 j).le
    · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, w]
      ring
    · rintro (_ | j)
      · exact ⟨0, rfl⟩
      · exact ⟨(j.val : ℝ) + 1, rfl⟩
    · have hγ0 : γ 0 = 0 := by
        ext i
        simp [γ, zero_pow (Nat.succ_ne_zero i.val)]
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, w, z, hγ0, smul_zero,
        zero_add]
      ext i
      change (∑ j : Fin n, c j • γ ((j.val : ℝ) + 1)) i = M.mulVec c i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, γ, Matrix.mulVec, dotProduct,
        M, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨e c₀, interior_maximal hS_sub (e.isOpenMap S hS_open) ⟨c₀, hc₀, rfl⟩⟩

private lemma integrable_pow_of_finset_null {S : Finset ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hνS : ν (Sᶜ : Set ℝ) = 0) (ℓ : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ ℓ) ν := by
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ν Set.univ = 0 := by simp [h] at hνS
    exact absurd h0 (by simp)
  let B : ℝ := S.sup' hSne (fun r ↦ |r|)
  have hB : ∀ t ∈ S, |t| ≤ B := fun t ht ↦ Finset.le_sup' (fun r ↦ |r|) ht
  have hae : ∀ᵐ t ∂ν, t ∈ (S : Set ℝ) := by
    rw [ae_iff, show {t : ℝ | ¬ t ∈ (S : Set ℝ)} = (Sᶜ : Set ℝ) from rfl]
    exact hνS
  refine (integrable_const (B ^ ℓ)).mono' (continuous_id.pow ℓ).aestronglyMeasurable ?_
  filter_upwards [hae] with t ht
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg t) (hB t ht) ℓ

/-- **Finite-support reduction (Carathéodory–Tchakaloff representation)**: every truncated
Hamburger moment tuple of order `n` is realized by a probability measure concentrated on a finite
set `S : Finset ℝ`, hence admitting finite moments of every order. -/
theorem exists_finset_supported_probabilityMeasure_of_isTruncatedHamburgerMoment {n : ℕ}
    {x : ℕ → ℝ} (hx : IsTruncatedHamburgerMoment n x) :
    ∃ (S : Finset ℝ) (ν : Measure ℝ), IsProbabilityMeasure ν ∧ ν (Sᶜ : Set ℝ) = 0 ∧
      (∀ ℓ : ℕ, Integrable (fun t : ℝ ↦ t ^ ℓ) ν) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n → ∫ t : ℝ, t ^ ℓ ∂ν = x ℓ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨{0}, Measure.dirac 0, inferInstance, ?_, fun ℓ ↦ integrable_dirac (by simp),
      fun _ h1 h0 ↦ absurd (h1.trans h0) (by decide)⟩
    rw [Measure.dirac_apply' _ (Finset.measurableSet _).compl]
    simp
  · obtain ⟨μ, hμ_prob, hμ_mem, hμ_mom⟩ := hx
    let γ : ℝ → (Fin n → ℝ) := fun t i ↦ t ^ (i.val + 1)
    let C : Set (Fin n → ℝ) := convexHull ℝ (Set.range γ)
    let v : Fin n → ℝ := fun i ↦ x (i.val + 1)
    have hC_int : (interior C).Nonempty := moment_curve_interior_nonempty n
    by_cases hv : v ∈ interior C
    · obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hcomb⟩ :=
        mem_convexHull_iff_exists_fintype.mp (interior_subset hv)
      choose t ht using hz
      classical
      let c : ι → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (w i)
      let ν : Measure ℝ := Measure.sum (fun i ↦ c i • Measure.dirac (t i))
      have hν_prob : IsProbabilityMeasure ν := by
        refine ⟨?_⟩
        rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
        simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, c]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw₀ i), hw₁, ENNReal.ofReal_one]
      let S : Finset ℝ := Finset.univ.image t
      have hνS : ν (Sᶜ : Set ℝ) = 0 := by
        rw [Measure.sum_apply _ (Finset.measurableSet S).compl, tsum_fintype]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : t i ∈ S := Finset.mem_image_of_mem t (Finset.mem_univ i)
        simp [hi]
      have hint : ∀ ℓ : ℕ, Integrable (fun u : ℝ ↦ u ^ ℓ) ν :=
        fun ℓ ↦ integrable_pow_of_finset_null hνS ℓ
      refine ⟨S, ν, hν_prob, hνS, hint, fun ℓ hℓ1 hℓn ↦ ?_⟩
      have hc_top : ∀ i, c i ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
      rw [integral_sum_dirac hc_top, tsum_fintype]
      have hcreal : ∀ i, (c i).toReal = w i := fun i ↦ ENNReal.toReal_ofReal (hw₀ i)
      simp_rw [hcreal, smul_eq_mul]
      let idx : Fin n := ⟨ℓ - 1, by omega⟩
      have hidx : idx.val + 1 = ℓ := by dsimp [idx]; omega
      have hcoord := congrFun hcomb idx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
      rw [← hidx]
      convert hcoord using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ht i]
    · obtain ⟨L, hL_open⟩ := geometric_hahn_banach_open_point
        (convex_convexHull ℝ (Set.range γ)).interior isOpen_interior hv
      have hL_le : ∀ y ∈ C, L y ≤ L v := by
        intro y hy
        have hclos : y ∈ closure (interior C) := by
          rw [(convex_convexHull ℝ (Set.range γ)).closure_interior_eq_closure_of_nonempty_interior
            hC_int]
          exact subset_closure hy
        exact (isClosed_Iic.preimage L.continuous).closure_subset_iff.mpr
          (fun z hz ↦ (hL_open z hz).le) hclos
      have hL_ne : L ≠ 0 := by
        intro h0
        obtain ⟨y, hy⟩ := hC_int
        have hbad := hL_open y hy
        simp [h0] at hbad
      let α : Fin n → ℝ := fun i ↦ L (Pi.single i 1)
      have hα_ne : ∃ i₀ : Fin n, α i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hL_ne
        ext w
        have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : ℝ) := by
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw]
        simp [map_sum, map_smul, α, hall]
      obtain ⟨i₀, hi₀⟩ := hα_ne
      let P : ℝ[X] := Polynomial.C (L v) - ∑ i : Fin n, Polynomial.C (α i) * X ^ (i.val + 1)
      have hP_ne : P ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun Q : ℝ[X] ↦ Q.coeff (i₀.val + 1)) h0
        have hC0 : (Polynomial.C (L v)).coeff (i₀.val + 1) = 0 :=
          Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero _)
        have hsum : (∑ i : Fin n, Polynomial.C (α i) * X ^ (i.val + 1)).coeff (i₀.val + 1) =
            α i₀ := by
          change (Polynomial.lcoeff ℝ (i₀.val + 1))
            (∑ i : Fin n, Polynomial.C (α i) * X ^ (i.val + 1)) = α i₀
          rw [map_sum]
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro i _ hi
            simp only [lcoeff_apply, coeff_C_mul_X_pow]
            exact ite_eq_right (fun h ↦ hi (Fin.ext (by omega)))
          · intro hnot
            exact absurd (Finset.mem_univ i₀) hnot
        simp only [P, coeff_sub, hC0, hsum, zero_sub, coeff_zero, neg_eq_zero] at hcoeff
        exact hi₀ hcoeff
      have hL_eval : ∀ w : Fin n → ℝ, L w = ∑ i : Fin n, α i * w i := by
        intro w
        have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : ℝ) := by
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw]
        simp only [map_sum, map_smul, smul_eq_mul, α]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hP_eval : ∀ t : ℝ, P.eval t = L v - ∑ i : Fin n, α i * t ^ (i.val + 1) := by
        intro t
        have hsum : (∑ i : Fin n, Polynomial.C (α i) * X ^ (i.val + 1)).eval t =
            ∑ i : Fin n, α i * t ^ (i.val + 1) := by
          change (Polynomial.evalRingHom t)
            (∑ i : Fin n, Polynomial.C (α i) * X ^ (i.val + 1)) = _
          rw [map_sum]
          simp
        simp only [P, eval_sub, eval_C, hsum]
      have hP_nonneg : ∀ t : ℝ, 0 ≤ P.eval t := by
        intro t
        rw [hP_eval t]
        have hLt : L (γ t) = ∑ i : Fin n, α i * t ^ (i.val + 1) := hL_eval (γ t)
        rw [← hLt]
        exact sub_nonneg.mpr (hL_le (γ t) (subset_convexHull ℝ (Set.range γ) ⟨t, rfl⟩))
      have hsum_int : Integrable (fun t : ℝ ↦ ∑ i : Fin n, α i * t ^ (i.val + 1)) μ :=
        integrable_finsetSum _ fun i _ ↦
          (integrable_pow_of_memLp hμ_mem (by omega)).const_mul (α i)
      have hP_int : Integrable (fun t : ℝ ↦ P.eval t) μ := by
        rw [show (fun t : ℝ ↦ P.eval t) = fun t ↦ L v - ∑ i : Fin n, α i * t ^ (i.val + 1) from
          funext hP_eval]
        exact (integrable_const (L v)).sub hsum_int
      have hP_int_zero : ∫ t : ℝ, P.eval t ∂μ = 0 := by
        rw [show (fun t : ℝ ↦ P.eval t) = fun t ↦ L v - ∑ i : Fin n, α i * t ^ (i.val + 1) from
          funext hP_eval]
        rw [integral_sub (integrable_const (L v)) hsum_int, integral_const, probReal_univ,
          smul_eq_mul, one_mul, integral_finsetSum Finset.univ
            (f := fun i t ↦ α i * t ^ (i.val + 1)) fun i _ ↦
              (integrable_pow_of_memLp hμ_mem (by omega)).const_mul (α i)]
        have hterm : ∀ i : Fin n, ∫ t : ℝ, α i * t ^ (i.val + 1) ∂μ = α i * v i := fun i ↦ by
          rw [integral_const_mul, hμ_mom (i.val + 1) (by omega) (by omega)]
        simp_rw [hterm, ← hL_eval v, sub_self]
      have hae_root : ∀ᵐ t ∂μ, P.eval t = 0 :=
        (integral_eq_zero_iff_of_nonneg hP_nonneg hP_int).mp hP_int_zero
      let S : Finset ℝ := P.roots.toFinset
      have hμS : μ (Sᶜ : Set ℝ) = 0 := by
        rw [show (Sᶜ : Set ℝ) = {t : ℝ | ¬ t ∈ (S : Set ℝ)} from rfl, ← ae_iff]
        filter_upwards [hae_root] with t ht
        simpa [S, Multiset.mem_toFinset, mem_roots hP_ne] using ht
      exact ⟨S, μ, hμ_prob, hμS, fun ℓ ↦ integrable_pow_of_finset_null hμS ℓ, hμ_mom⟩

/-- **Forward direction of the truncated Hamburger moment theorem**: any truncated Hamburger
moment sequence `x` of order `n` admits a sequence `s : ℕ → ℝ` with `s 0 = 1`, `s ℓ = x ℓ` for
`1 ≤ ℓ ≤ n`, and `(hankelMatrix s (n / 2 + 2)).PosSemidef`. -/
theorem isTruncatedHamburgerMoment_implies_exists_posSemidef {n : ℕ} {x : ℕ → ℝ}
    (hx : IsTruncatedHamburgerMoment n x) :
    ∃ s : ℕ → ℝ, s 0 = 1 ∧ (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n → s ℓ = x ℓ) ∧
      (hankelMatrix s (n / 2 + 2)).PosSemidef := by
  obtain ⟨_, ν, hν_prob, _, hν_int, hν_mom⟩ :=
    exists_finset_supported_probabilityMeasure_of_isTruncatedHamburgerMoment hx
  let s : ℕ → ℝ := fun ℓ ↦ ∫ t : ℝ, t ^ ℓ ∂ν
  have hrep : RepresentsHamburgerMoment ν s := ⟨inferInstance, fun ℓ ↦ ⟨hν_int ℓ, rfl⟩⟩
  refine ⟨s, by simp [s], hν_mom, ?_⟩
  exact isHankelPosSemidef_iff_posSemidef_hankelMatrix.mp hrep.isHankelPosSemidef (n / 2 + 2)

private noncomputable def extendHankelSeq (N : ℕ) (s : ℕ → ℝ) (m : ℕ) : ℝ :=
  if hm : m ≤ 2 * N - 2 then s m
  else if m % 2 = 1 then 0
  else
    let k := m / 2
    let prev := fun ℓ ↦ if _hℓ : ℓ < m then extendHankelSeq N s ℓ else 0
    let Hk := hankelMatrix prev k
    let u : Fin k → ℝ := fun i ↦ prev (i.val + k)
    1 + u ⬝ᵥ (Hk⁻¹ *ᵥ u)
termination_by m
decreasing_by omega

private lemma extendHankelSeq_le {N : ℕ} (s : ℕ → ℝ) {m : ℕ} (hm : m ≤ 2 * N - 2) :
    extendHankelSeq N s m = s m := by
  rw [extendHankelSeq, dite_eq_left hm]

private lemma extendHankelSeq_two_mul {N k : ℕ} (s : ℕ → ℝ) (hN : 2 ≤ N) (hk : N ≤ k) :
    let s' := extendHankelSeq N s
    let Hk := hankelMatrix s' k
    let u : Fin k → ℝ := fun i ↦ s' (i.val + k)
    s' (2 * k) = 1 + u ⬝ᵥ (Hk⁻¹ *ᵥ u) := by
  have hm : ¬ 2 * k ≤ 2 * N - 2 := by omega
  have hodd : ¬ (2 * k) % 2 = 1 := by omega
  dsimp only
  rw [extendHankelSeq, dite_eq_right hm, ite_eq_right hodd]
  have hdiv : 2 * k / 2 = k := by omega
  have h_gen : ∀ m : ℕ, k = m →
      (1 + (fun i : Fin m ↦
          if _h : i.val + m < 2 * k then extendHankelSeq N s (i.val + m) else 0) ⬝ᵥ
        ((hankelMatrix
          (fun ℓ ↦ if _hℓ : ℓ < 2 * k then extendHankelSeq N s ℓ else 0) m)⁻¹ *ᵥ
          fun i : Fin m ↦
            if _h : i.val + m < 2 * k then extendHankelSeq N s (i.val + m) else 0)) =
      1 + (fun i : Fin k ↦ extendHankelSeq N s (i.val + k)) ⬝ᵥ
        ((hankelMatrix (extendHankelSeq N s) k)⁻¹ *ᵥ
          (fun i : Fin k ↦ extendHankelSeq N s (i.val + k))) := by
    rintro _ rfl
    have hHk :
        hankelMatrix (fun ℓ ↦ if _hℓ : ℓ < 2 * k then extendHankelSeq N s ℓ else 0) k =
          hankelMatrix (extendHankelSeq N s) k := by
      ext i j
      simp only [hankelMatrix_apply]
      exact dite_eq_left (by have := i.isLt; have := j.isLt; omega)
    have hu :
        (fun i : Fin k ↦ if _h : i.val + k < 2 * k then extendHankelSeq N s (i.val + k) else 0) =
          fun i : Fin k ↦ extendHankelSeq N s (i.val + k) := by
      ext i
      exact dite_eq_left (by have := i.isLt; omega)
    rw [hHk, hu]
  exact h_gen (2 * k / 2) hdiv.symm

private lemma hankelMatrix_succ_submatrix_finSumUnitEquiv (s : ℕ → ℝ) (k : ℕ) :
    (hankelMatrix s (k + 1)).submatrix (TauCeti.finSumUnitEquiv k) (TauCeti.finSumUnitEquiv k) =
      Matrix.blockBorder (hankelMatrix s k) (fun i : Fin k ↦ s (i.val + k)) (s (2 * k)) := by
  ext (i | i) (j | j) <;>
    simp [Matrix.blockBorder_apply_inl_inl, Matrix.blockBorder_apply_inl_inr,
      Matrix.blockBorder_apply_inr_inl, Matrix.blockBorder_apply_inr_inr,
      hankelMatrix_apply, two_mul, add_comm]

private lemma posDef_extendHankelSeq {N : ℕ} {s : ℕ → ℝ} (hN : 2 ≤ N)
    (hHN : (hankelMatrix s N).PosDef) :
    ∀ m : ℕ, (hankelMatrix (extendHankelSeq N s) m).PosDef := by
  have hge : ∀ r : ℕ, (hankelMatrix (extendHankelSeq N s) (N + r)).PosDef := by
    intro r
    induction r with
    | zero =>
      rw [Nat.add_zero, hankelMatrix_congr (s := extendHankelSeq N s) (t := s)
        (fun ℓ hℓ ↦ extendHankelSeq_le s hℓ)]
      exact hHN
    | succ r ih =>
      let k := N + r
      have hk : N ≤ k := Nat.le_add_right N r
      have heq := hankelMatrix_succ_submatrix_finSumUnitEquiv (extendHankelSeq N s) k
      have hschur := extendHankelSeq_two_mul s hN hk
      dsimp only at hschur
      have hblk_pd :
          (Matrix.blockBorder (hankelMatrix (extendHankelSeq N s) k)
            (fun i : Fin k ↦ extendHankelSeq N s (i.val + k))
            (extendHankelSeq N s (2 * k))).PosDef := by
        rw [hschur, Matrix.posDef_blockBorder_schur_iff]
        exact ⟨ih, zero_lt_one⟩
      rw [← heq] at hblk_pd
      have hback := hblk_pd.submatrix (TauCeti.finSumUnitEquiv k).symm.injective
      rw [show N + (r + 1) = k + 1 from rfl]
      simpa [Matrix.submatrix_submatrix] using hback
  intro m
  rcases le_or_gt m N with hm | hm
  · rw [← leadingPrincipalSubmatrix_hankelMatrix (extendHankelSeq N s) hm]
    exact (hge 0).leadingPrincipalSubmatrix hm
  · rw [← Nat.add_sub_cancel' hm.le]
    exact hge (m - N)

private lemma momentLinearMap_mul_eq_dotProduct_hankelMatrix (s : ℕ → ℝ) (N : ℕ)
    (p q : Fin N → ℝ) :
    momentLinearMap s
      ((∑ i : Fin N, C (p i) * X ^ i.val) * (∑ j : Fin N, C (q j) * X ^ j.val)) =
      p ⬝ᵥ (hankelMatrix s N *ᵥ q) := by
  have hprod : (∑ i : Fin N, C (p i) * X ^ i.val) * (∑ j : Fin N, C (q j) * X ^ j.val) =
      ∑ i : Fin N, ∑ j : Fin N, (p i * q j) • X ^ (i.val + j.val) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_C_mul, C.map_mul, pow_add]
    ring
  rw [hprod, map_sum]
  simp_rw [map_sum, map_smul, momentLinearMap_X_pow, smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, hankelMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma mulVec_hankelMatrix_eq_zero_of_momentLinearMap_sq_zero {s : ℕ → ℝ} {N : ℕ}
    (hH : (hankelMatrix s N).PosSemidef) {Q : ℝ[X]} (hQN : Q.natDegree < N)
    (hsq : momentLinearMap s (Q ^ 2) = 0) :
    ∀ r : ℕ, r < N → momentLinearMap s (X ^ r * Q) = 0 := by
  let q : Fin N → ℝ := fun j ↦ Q.coeff j.val
  have hQ_eq : Q = ∑ j : Fin N, C (q j) * X ^ j.val := by
    dsimp only [q]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ C (Q.coeff j) * X ^ j) N]
    exact Q.as_sum_range_C_mul_X_pow' hQN
  have hquad : star q ⬝ᵥ (hankelMatrix s N *ᵥ q) = 0 := by
    rw [star_trivial, ← momentLinearMap_mul_eq_dotProduct_hankelMatrix s N q q, ← hQ_eq, ← sq]
    exact hsq
  have hmul0 : hankelMatrix s N *ᵥ q = 0 := hH.dotProduct_mulVec_zero_iff.mp hquad
  intro r hr
  let idx : Fin N := ⟨r, hr⟩
  have hXr : (X ^ r : ℝ[X]) =
      ∑ i : Fin N, C ((Pi.single idx (1 : ℝ) : Fin N → ℝ) i) * X ^ i.val := by
    rw [Finset.sum_eq_single idx]
    · simp [idx]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro hnot
      exact absurd (Finset.mem_univ idx) hnot
  rw [hXr, hQ_eq, momentLinearMap_mul_eq_dotProduct_hankelMatrix, hmul0, dotProduct_zero]

private def recurSeq (k : ℕ) (c : Fin k → ℝ) (s : ℕ → ℝ) : ℕ → ℝ
  | ℓ =>
    if _hℓ : ℓ < k then s ℓ
    else - ∑ j : Fin k, c j * recurSeq k c s (ℓ - k + j.val)
termination_by ℓ => ℓ
decreasing_by omega

private lemma recurSeq_lt {k : ℕ} (c : Fin k → ℝ) (s : ℕ → ℝ) {ℓ : ℕ} (hℓ : ℓ < k) :
    recurSeq k c s ℓ = s ℓ := by
  rw [recurSeq, dite_eq_left hℓ]

private lemma recurSeq_add {k : ℕ} (c : Fin k → ℝ) (s : ℕ → ℝ) (i : ℕ) :
    recurSeq k c s (i + k) = - ∑ j : Fin k, c j * recurSeq k c s (i + j.val) := by
  have hnot : ¬ i + k < k := by omega
  rw [recurSeq, dite_eq_right hnot]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_sub_cancel]

/-- **Reverse direction of the truncated Hamburger moment theorem**: if `s : ℕ → ℝ` satisfies
`s 0 = 1` and `(hankelMatrix s (n / 2 + 2)).PosSemidef`, then `s` is a truncated Hamburger moment
sequence of order `n`. -/
theorem exists_isTruncatedHamburgerMoment_of_posSemidef {n : ℕ} {s : ℕ → ℝ} (hs0 : s 0 = 1)
    (hH : (hankelMatrix s (n / 2 + 2)).PosSemidef) :
    IsTruncatedHamburgerMoment n s := by
  let N := n / 2 + 2
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hn_le : n ≤ 2 * N - 3 := by dsimp [N]; omega
  by_cases hPD : (hankelMatrix s N).PosDef
  · let s' := extendHankelSeq N s
    have hs'_psd : IsHankelPosSemidef s' :=
      isHankelPosSemidef_iff_posSemidef_hankelMatrix.mpr fun m ↦
        (posDef_extendHankelSeq hN hPD m).posSemidef
    have hs'0 : s' 0 = 1 := by rw [← hs0]; exact extendHankelSeq_le s (by omega)
    obtain ⟨μ, hμ_prob, hμ_rep⟩ :=
      exists_isProbabilityMeasure_representsHamburgerMoment_iff.mpr ⟨hs'_psd, hs'0⟩
    have hmem2n : MemLp (id : ℝ → ℝ) ((2 * n : ℕ) : ℝ≥0∞) μ := by
      refine memLp_id_of_integrable_abs_pow ?_
      simpa only [show ∀ t : ℝ, |t| ^ (2 * n) = t ^ (2 * n) from
        fun t ↦ by rw [pow_mul, sq_abs, ← pow_mul]] using hμ_rep.integrable_pow (2 * n)
    refine ⟨μ, hμ_prob, hmem2n.mono_exponent (by exact_mod_cast (by omega : n ≤ 2 * n)),
      fun ℓ hℓ1 hℓn ↦ ?_⟩
    rw [hμ_rep.integral_pow_eq ℓ]
    exact extendHankelSeq_le s (by omega)
  · have hH1 : (hankelMatrix s 1).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_hankelMatrix s 1) fun x hx ↦ ?_
      have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
      have hquad : star x ⬝ᵥ hankelMatrix s 1 *ᵥ x = (x 0) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, hankelMatrix_apply, hs0, sq]
      rw [hquad]
      exact sq_pos_of_ne_zero hx0
    have hk_ex : ∃ k : ℕ, 1 ≤ k ∧ k + 1 ≤ N ∧
        (hankelMatrix s k).PosDef ∧ ¬ (hankelMatrix s (k + 1)).PosDef := by
      by_contra hall
      push Not at hall
      have hup : ∀ m : ℕ, 1 ≤ m → m ≤ N → (hankelMatrix s m).PosDef := by
        intro m hm1 hmN
        induction m with
        | zero => omega
        | succ m ih =>
          rcases eq_or_lt_of_le (by omega : 1 ≤ m + 1) with h1 | hgt
          · rw [← h1]; exact hH1
          · exact hall m (by omega) hmN (ih (by omega) (by omega))
      exact hPD (hup N (by omega) le_rfl)
    obtain ⟨k, hk1, hkN, hHk_pd, hHk1_npd⟩ := hk_ex
    have hHk1_psd : (hankelMatrix s (k + 1)).PosSemidef := by
      rw [← leadingPrincipalSubmatrix_hankelMatrix s hkN]
      exact hH.submatrix (Fin.castLE hkN)
    let e := TauCeti.finSumUnitEquiv k
    let u : Fin k → ℝ := fun i ↦ s (i.val + k)
    let Mblk := Matrix.blockBorder (hankelMatrix s k) u (s (2 * k))
    have hMblk_eq : (hankelMatrix s (k + 1)).submatrix e e = Mblk :=
      hankelMatrix_succ_submatrix_finSumUnitEquiv s k
    have hMblk_psd : Mblk.PosSemidef := hMblk_eq ▸ hHk1_psd.submatrix e
    have hMblk_npd : ¬ Mblk.PosDef := fun hpd ↦ by
      rw [← hMblk_eq] at hpd
      exact hHk1_npd (by simpa [Matrix.submatrix_submatrix] using hpd.submatrix e.symm.injective)
    have hschur0 : Matrix.schurComplementScalar (hankelMatrix s k) u (s (2 * k)) = 0 := by
      have hge := (Matrix.posSemidef_blockBorder_iff_of_posDef hHk_pd u (s (2 * k))).mp hMblk_psd
      have hngt : ¬ 0 < Matrix.schurComplementScalar (hankelMatrix s k) u (s (2 * k)) := by
        intro hgt
        exact hMblk_npd (Matrix.posDef_blockBorder_iff.mpr ⟨hHk_pd, hgt⟩)
      linarith
    let c : Fin k → ℝ := -((hankelMatrix s k)⁻¹ *ᵥ u)
    let vblk : Fin k ⊕ Unit → ℝ := Sum.elim c (fun _ ↦ 1)
    have hvblk_quad : star vblk ⬝ᵥ Mblk *ᵥ vblk = 0 := by
      rw [star_trivial]
      have hsymm := Matrix.isHermitian_iff_isSymm.mp hHk_pd.isHermitian
      have hdet : IsUnit (hankelMatrix s k).det := hHk_pd.det_pos.ne'.isUnit
      rw [Matrix.dotProduct_blockBorder_mulVec_eq_add_sq hsymm hdet u (s (2 * k)) c 1]
      simp [c, hschur0]
    have hvblk_zero : Mblk *ᵥ vblk = 0 := hMblk_psd.dotProduct_mulVec_zero_iff.mp hvblk_quad
    let w : Fin (k + 1) → ℝ := vblk ∘ e.symm
    have hw_zero : hankelMatrix s (k + 1) *ᵥ w = 0 := by
      ext i
      have hi := congrFun hvblk_zero (e.symm i)
      rw [← hMblk_eq] at hi
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply,
        Pi.zero_apply] at hi
      simp only [Matrix.mulVec, dotProduct, w, Function.comp_apply, Pi.zero_apply]
      rw [← Equiv.sum_comp e (fun j ↦ hankelMatrix s (k + 1) i j * vblk (e.symm j))]
      simpa using hi
    have hw_last : w (Fin.last k) = 1 := by simp [w, vblk, e]
    have hw_castSucc : ∀ j : Fin k, w j.castSucc = c j := fun j ↦ by simp [w, vblk, e]
    let P : ℝ[X] := X ^ k + ∑ j : Fin k, C (c j) * X ^ j.val
    have hP_eq_w : P = ∑ j : Fin (k + 1), C (w j) * X ^ j.val := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [hw_castSucc, Fin.val_castSucc, hw_last, Fin.val_last, C.map_one, one_mul, add_comm]
      rfl
    have hP_deg_lt : (∑ j : Fin k, C (c j) * X ^ j.val).degree < (X ^ k : ℝ[X]).degree := by
      rw [degree_X_pow]
      refine (degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j _ ↦ ?_
      exact (degree_C_mul_X_pow_le j.val (c j)).trans_lt (WithBot.coe_lt_coe.mpr j.isLt)
    have hP_monic : P.Monic := (monic_X_pow k).add_of_left hP_deg_lt
    have hP_natDeg : P.natDegree = k := by
      have hdeg := degree_add_eq_left_of_degree_lt hP_deg_lt
      rw [degree_X_pow] at hdeg
      exact natDegree_eq_of_degree_eq_some hdeg
    have hP_ne_one : P ≠ 1 := fun h1 ↦ by
      have := congrArg natDegree h1
      rw [hP_natDeg, natDegree_one] at this
      omega
    have hL_eval : ∀ (t : ℕ → ℝ) (i : ℕ),
        momentLinearMap t (X ^ i * P) = ∑ j : Fin (k + 1), w j * t (i + j.val) := by
      intro t i
      rw [hP_eq_w, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show X ^ i * (C (w j) * X ^ j.val) = w j • X ^ (i + j.val) by
        rw [smul_eq_C_mul, pow_add]; ring, map_smul, momentLinearMap_X_pow, smul_eq_mul]
    have hbase : ∀ i : ℕ, i ≤ k → momentLinearMap s (X ^ i * P) = 0 := by
      intro i hi
      rw [hL_eval s i]
      have hi_lt : i < k + 1 := by omega
      have hrow := congrFun hw_zero ⟨i, hi_lt⟩
      simpa only [Matrix.mulVec, dotProduct, hankelMatrix_apply, Pi.zero_apply,
        mul_comm (s (i + _)) (w _)] using hrow
    have hprop : ∀ i : ℕ, i ≤ 2 * N - 3 - k → momentLinearMap s (X ^ i * P) = 0 := by
      rcases eq_or_lt_of_le (by omega : k ≤ N - 1) with hk_top | hk_lt
      · intro i hi
        exact hbase i (by omega)
      · have hstep0 : ∀ i : ℕ, i ≤ N - 1 → momentLinearMap s (X ^ i * P) = 0 := by
          have hPsq : momentLinearMap s (P ^ 2) = 0 := by
            rw [sq, hP_eq_w, Finset.sum_mul, map_sum]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [mul_assoc, ← hP_eq_w, ← smul_eq_C_mul, map_smul, hbase j.val (by omega), smul_zero]
          intro i hi
          exact mulVec_hankelMatrix_eq_zero_of_momentLinearMap_sq_zero hH
            (by rw [hP_natDeg]; omega) hPsq i (by omega)
        have hind : ∀ m : ℕ, m ≤ N - 2 - k →
            ∀ i : ℕ, i ≤ N - 1 + m → momentLinearMap s (X ^ i * P) = 0 := by
          intro m
          induction m with
          | zero =>
            intro _ i hi
            exact hstep0 i (by simpa using hi)
          | succ m ihm =>
            intro hm i hi
            have hm_le : m ≤ N - 2 - k := by omega
            have hIH := ihm hm_le
            rcases le_or_gt i (N - 1 + m) with hle | hgt
            · exact hIH i hle
            · have hi_eq : i = (N - 1) + (m + 1) := by omega
              let Q : ℝ[X] := X ^ (m + 1) * P
              have hQ_deg : Q.natDegree < N := by
                have hd : Q.natDegree ≤ (X ^ (m + 1) : ℝ[X]).natDegree + P.natDegree :=
                  natDegree_mul_le
                rw [natDegree_X_pow, hP_natDeg] at hd
                omega
              have hQsq : momentLinearMap s (Q ^ 2) = 0 := by
                have hQ2 : Q ^ 2 = ∑ j : Fin (k + 1), w j • (X ^ (2 * (m + 1) + j.val) * P) := by
                  calc
                    Q ^ 2 = (X ^ (m + 1) * P) * (X ^ (m + 1) * P) := sq Q
                    _ = X ^ (2 * (m + 1)) * P * P := by rw [two_mul, pow_add]; ring
                    _ = X ^ (2 * (m + 1)) * (∑ j : Fin (k + 1), C (w j) * X ^ j.val) * P := by
                        rw [← hP_eq_w]
                    _ = ∑ j : Fin (k + 1), w j • (X ^ (2 * (m + 1) + j.val) * P) := by
                        rw [Finset.mul_sum, Finset.sum_mul]
                        refine Finset.sum_congr rfl fun j _ ↦ ?_
                        rw [smul_eq_C_mul, pow_add]; ring
                rw [hQ2, map_sum]
                refine Finset.sum_eq_zero fun j _ ↦ ?_
                rw [map_smul, hIH (2 * (m + 1) + j.val) (by have := j.isLt; omega), smul_zero]
              have hres := mulVec_hankelMatrix_eq_zero_of_momentLinearMap_sq_zero hH hQ_deg
                hQsq (N - 1) (by omega)
              rw [hi_eq, pow_add, mul_assoc]
              exact hres
        intro i hi
        exact hind (N - 2 - k) le_rfl i (by omega)
    let s' := recurSeq k c s
    have hs_rec : ∀ i : ℕ, i ≤ 2 * N - 3 - k →
        s (i + k) = - ∑ j : Fin k, c j * s (i + j.val) := by
      intro i hi
      have h0 := hprop i hi
      rw [hL_eval s i, Fin.sum_univ_castSucc] at h0
      simp_rw [hw_castSucc, Fin.val_castSucc, hw_last, Fin.val_last, one_mul] at h0
      linarith
    have hs'_eq : ∀ ℓ : ℕ, ℓ ≤ 2 * N - 3 → s' ℓ = s ℓ := by
      intro ℓ
      induction ℓ using Nat.strong_induction_on with
      | ind ℓ ih =>
        intro hℓ
        rcases lt_or_ge ℓ k with hlt | hge
        · exact recurSeq_lt c s hlt
        · obtain ⟨i, rfl⟩ : ∃ i, ℓ = i + k := ⟨ℓ - k, by omega⟩
          dsimp only [s']
          rw [recurSeq_add, hs_rec i (by omega)]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change c j * s' (i + j.val) = c j * s (i + j.val)
          rw [ih (i + j.val) (by omega) (by omega)]
    have hs'_P_zero : ∀ i : ℕ, momentLinearMap s' (X ^ i * P) = 0 := by
      intro i
      rw [hL_eval s' i, Fin.sum_univ_castSucc]
      simp_rw [hw_castSucc, Fin.val_castSucc, hw_last, Fin.val_last, one_mul]
      dsimp only [s']
      rw [recurSeq_add]
      ring
    have hs'_mul_P : ∀ G : ℝ[X], momentLinearMap s' (P * G) = 0 := by
      intro G
      conv_lhs => rw [G.as_sum_range_C_mul_X_pow]
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [show P * (C (G.coeff i) * X ^ i) = G.coeff i • (X ^ i * P) by
        rw [smul_eq_C_mul]; ring, map_smul, hs'_P_zero i, smul_zero]
    have hs'_psd : IsHankelPosSemidef s' := by
      rw [isHankelPosSemidef_iff_momentLinearMap_sq_nonneg]
      intro Q
      have hdiv := Polynomial.modByMonic_add_div Q P
      let R := Q %ₘ P
      let D := Q /ₘ P
      have hQ_sq : Q ^ 2 = R ^ 2 + P * (2 * R * D + P * D ^ 2) := by
        calc
          Q ^ 2 = (R + P * D) ^ 2 := by rw [hdiv]
          _ = R ^ 2 + P * (2 * R * D + P * D ^ 2) := by ring
      rw [hQ_sq, map_add, hs'_mul_P, add_zero]
      have hR_deg : R.natDegree < k := by
        rw [← hP_natDeg]
        exact Polynomial.natDegree_modByMonic_lt Q hP_monic hP_ne_one
      let r : Fin k → ℝ := fun j ↦ R.coeff j.val
      have hR_eq : R = ∑ j : Fin k, C (r j) * X ^ j.val := by
        dsimp only [r]
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ C (R.coeff j) * X ^ j) k]
        exact R.as_sum_range_C_mul_X_pow' hR_deg
      rw [sq, hR_eq, momentLinearMap_mul_eq_dotProduct_hankelMatrix]
      have hHk_congr : hankelMatrix s' k = hankelMatrix s k :=
        hankelMatrix_congr fun ℓ hℓ ↦ hs'_eq ℓ (by omega)
      rw [hHk_congr]
      simpa [star_trivial] using hHk_pd.posSemidef.dotProduct_mulVec_nonneg r
    have hs'0 : s' 0 = 1 := by
      rw [hs'_eq 0 (by omega), hs0]
    obtain ⟨μ, hμ_prob, hμ_rep⟩ :=
      exists_isProbabilityMeasure_representsHamburgerMoment_iff.mpr ⟨hs'_psd, hs'0⟩
    have hmem2n : MemLp (id : ℝ → ℝ) ((2 * n : ℕ) : ℝ≥0∞) μ := by
      refine memLp_id_of_integrable_abs_pow ?_
      simpa only [show ∀ t : ℝ, |t| ^ (2 * n) = t ^ (2 * n) from
        fun t ↦ by rw [pow_mul, sq_abs, ← pow_mul]] using hμ_rep.integrable_pow (2 * n)
    refine ⟨μ, hμ_prob, hmem2n.mono_exponent (by exact_mod_cast (by omega : n ≤ 2 * n)),
      fun ℓ hℓ1 hℓn ↦ ?_⟩
    rw [hμ_rep.integral_pow_eq ℓ, hs'_eq ℓ (by omega)]

/-- **Truncated Hamburger moment theorem**: `x : ℕ → ℝ` is a truncated Hamburger moment sequence
of order `n` if and only if there exists `s : ℕ → ℝ` extending `(1, x 1, ..., x n)` whose
`(n / 2 + 2) × (n / 2 + 2)` Hankel matrix `hankelMatrix s (n / 2 + 2)` is positive semidefinite.
-/
theorem isTruncatedHamburgerMoment_iff_exists_posSemidef {n : ℕ} {x : ℕ → ℝ} :
    IsTruncatedHamburgerMoment n x ↔
      ∃ s : ℕ → ℝ, s 0 = 1 ∧ (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n → s ℓ = x ℓ) ∧
        (hankelMatrix s (n / 2 + 2)).PosSemidef := by
  refine ⟨isTruncatedHamburgerMoment_implies_exists_posSemidef, ?_⟩
  rintro ⟨s, hs0, hsx, hH⟩
  obtain ⟨μ, hprob, hmem, hmom⟩ := exists_isTruncatedHamburgerMoment_of_posSemidef hs0 hH
  exact ⟨μ, hprob, hmem, fun ℓ h1 hln ↦ (hmom ℓ h1 hln).trans (hsx ℓ h1 hln)⟩

/-- **Explicit finite-extension form of the truncated Hamburger moment theorem**: `x` is a
truncated Hamburger moment sequence of order `n` if and only if `(1, x 1, ..., x n)` can be
extended by two real parameters `(x_{n+1}, x_{n+2})` when `n` is even, or by one real parameter
`x_{n+1}` when `n` is odd, so that `hankelMatrix s (n / 2 + 2)` is positive semidefinite. -/
theorem isTruncatedHamburgerMoment_iff_exists_fin_posSemidef {n : ℕ} {x : ℕ → ℝ} :
    IsTruncatedHamburgerMoment n x ↔
      if n % 2 = 0 then
        ∃ y z : ℝ,
          (hankelMatrix
            (fun ℓ ↦ if ℓ = 0 then 1 else if ℓ ≤ n then x ℓ
              else if ℓ = n + 1 then y else z) (n / 2 + 2)).PosSemidef
      else
        ∃ y : ℝ,
          (hankelMatrix
            (fun ℓ ↦ if ℓ = 0 then 1 else if ℓ ≤ n then x ℓ else y)
            (n / 2 + 2)).PosSemidef := by
  rw [isTruncatedHamburgerMoment_iff_exists_posSemidef]
  split_ifs with heven
  · constructor
    · rintro ⟨s, hs0, hsx, hH⟩
      refine ⟨s (n + 1), s (n + 2), ?_⟩
      have hcongr : hankelMatrix (fun ℓ ↦ if ℓ = 0 then 1 else if ℓ ≤ n then x ℓ
          else if ℓ = n + 1 then s (n + 1) else s (n + 2)) (n / 2 + 2) =
          hankelMatrix s (n / 2 + 2) := by
        refine hankelMatrix_congr fun ℓ hℓ ↦ ?_
        have hℓ_le : ℓ ≤ n + 2 := by omega
        split_ifs with h0 hln h1
        · subst h0; exact hs0.symm
        · exact (hsx ℓ (by omega) hln).symm
        · subst h1; rfl
        · have : ℓ = n + 2 := by omega
          subst this; rfl
      rwa [hcongr]
    · rintro ⟨y, z, hH⟩
      refine ⟨fun ℓ ↦ if ℓ = 0 then 1 else if ℓ ≤ n then x ℓ else if ℓ = n + 1 then y else z,
        rfl, fun ℓ h1 hln ↦ ?_, hH⟩
      simp [show ℓ ≠ 0 by omega, hln]
  · constructor
    · rintro ⟨s, hs0, hsx, hH⟩
      refine ⟨s (n + 1), ?_⟩
      have hcongr : hankelMatrix (fun ℓ ↦ if ℓ = 0 then 1 else if ℓ ≤ n then x ℓ
          else s (n + 1)) (n / 2 + 2) = hankelMatrix s (n / 2 + 2) := by
        refine hankelMatrix_congr fun ℓ hℓ ↦ ?_
        have hℓ_le : ℓ ≤ n + 1 := by omega
        split_ifs with h0 hln
        · subst h0; exact hs0.symm
        · exact (hsx ℓ (by omega) hln).symm
        · have : ℓ = n + 1 := by omega
          subst this; rfl
      rwa [hcongr]
    · rintro ⟨y, hH⟩
      refine ⟨fun ℓ ↦ if ℓ = 0 then 1 else if ℓ ≤ n then x ℓ else y, rfl,
        fun ℓ h1 hln ↦ ?_, hH⟩
      simp [show ℓ ≠ 0 by omega, hln]

end ProbabilityTheory

end TruncatedHamburger

section IndependentRealizationAndWitnesses

namespace ProbabilityTheory

/-- **Independent realization of truncated Hamburger moment sequences**: on any atomless standard
Borel probability space `(Ω, P)`, two truncated Hamburger moment tuples `x` and `y` of order `n`
are simultaneously realized by independent random variables `X, Y ∈ L^n(P)`. -/
theorem exists_indepFun_memLp_of_isTruncatedHamburgerMoment {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {n : ℕ} {x y : ℕ → ℝ}
    (hx : IsTruncatedHamburgerMoment n x) (hy : IsTruncatedHamburgerMoment n y) :
    ∃ X Y : Ω → ℝ, MemLp X n P ∧ MemLp Y n P ∧ IndepFun X Y P ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n → ∫ ω, X ω ^ ℓ ∂P = x ℓ) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n → ∫ ω, Y ω ^ ℓ ∂P = y ℓ) := by
  obtain ⟨μ, hμ_prob, hμ_mem, hμ_mom⟩ := hx
  obtain ⟨ν, hν_prob, hν_mem, hν_mom⟩ := hy
  obtain ⟨T, hT⟩ := Measure.exists_measurePreserving_of_nullSingleton P (μ.prod ν)
  let X : Ω → ℝ := fun ω ↦ (T ω).1
  let Y : Ω → ℝ := fun ω ↦ (T ω).2
  have hX_mp : MeasurePreserving X P μ := measurePreserving_fst.comp hT
  have hY_mp : MeasurePreserving Y P ν := measurePreserving_snd.comp hT
  have hX_mem : MemLp X n P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX_mp.aemeasurable).mp
      (hX_mp.map_eq.symm ▸ hμ_mem)
  have hY_mem : MemLp Y n P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hY_mp.aemeasurable).mp
      (hY_mp.map_eq.symm ▸ hν_mem)
  have hXY_indep : IndepFun X Y P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hX_mp.aemeasurable hY_mp.aemeasurable]
    change P.map T = (P.map X).prod (P.map Y)
    rw [hT.map_eq, hX_mp.map_eq, hY_mp.map_eq]
  refine ⟨X, Y, hX_mem, hY_mem, hXY_indep, fun ℓ h1 hℓn ↦ ?_, fun ℓ h1 hℓn ↦ ?_⟩
  · have hm := integral_map hX_mp.aemeasurable (f := fun t : ℝ ↦ t ^ ℓ)
      (continuous_id.pow ℓ).aestronglyMeasurable
    rw [hX_mp.map_eq] at hm
    exact hm.symm.trans (hμ_mom ℓ h1 hℓn)
  · have hm := integral_map hY_mp.aemeasurable (f := fun t : ℝ ↦ t ^ ℓ)
      (continuous_id.pow ℓ).aestronglyMeasurable
    rw [hY_mp.map_eq] at hm
    exact hm.symm.trans (hν_mom ℓ h1 hℓn)

/-- **Non-vacuity and sharpness witnesses for the truncated Hamburger moment theorem**:
1. the factorial sequence `ℓ ↦ ℓ!` is a truncated Hamburger moment sequence of every order `n`
   (realized by the unit-rate exponential law);
2. the tuple `(0, 0, 0, 1)` fails `IsTruncatedHamburgerMoment 4` even though the `3 × 3` Hankel
   matrix of `(1, 0, 0, 0, 1)` is positive semidefinite (demonstrating sharpness of extending to
   size `n / 2 + 2`);
3. `(2, 1)` (`MeasureTheory.oneTwoOneSeq`) fails `IsTruncatedHamburgerMoment 2`. -/
theorem exists_truncatedHamburger_witness :
    (∀ n : ℕ, IsTruncatedHamburgerMoment n (fun ℓ ↦ (ℓ.factorial : ℝ))) ∧
      ((MeasureTheory.hankelMatrix (fun ℓ ↦ if ℓ = 0 ∨ ℓ = 4 then (1 : ℝ) else 0) 3).PosSemidef ∧
        ¬ IsTruncatedHamburgerMoment 4
          (fun ℓ ↦ if ℓ = 0 ∨ ℓ = 4 then (1 : ℝ) else 0)) ∧
      ¬ IsTruncatedHamburgerMoment 2 MeasureTheory.oneTwoOneSeq := by
  refine ⟨fun n ↦ ?_, ⟨?_, ?_⟩, ?_⟩
  · have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure one_pos
    have hmem2n : MemLp (id : ℝ → ℝ) ((2 * n : ℕ) : ℝ≥0∞) (expMeasure (1 : ℝ)) := by
      refine memLp_id_of_integrable_abs_pow ?_
      simpa only [show ∀ t : ℝ, |t| ^ (2 * n) = t ^ (2 * n) from
        fun t ↦ by rw [pow_mul, sq_abs, ← pow_mul]] using
        TauCeti.Probability.integrable_pow_expMeasure one_pos (2 * n)
    refine ⟨expMeasure 1, hprob, hmem2n.mono_exponent (by exact_mod_cast (by omega : n ≤ 2 * n)),
      fun ℓ _ _ ↦ ?_⟩
    simp
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (MeasureTheory.isHermitian_hankelMatrix _ 3) fun v ↦ ?_
    have hquad : star v ⬝ᵥ MeasureTheory.hankelMatrix
        (fun ℓ ↦ if ℓ = 0 ∨ ℓ = 4 then (1 : ℝ) else 0) 3 *ᵥ v = (v 0) ^ 2 + (v 2) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, MeasureTheory.hankelMatrix_apply, Fin.sum_univ_three]
      ring
    rw [hquad]
    positivity
  · rintro ⟨μ, _, hmem, hmom⟩
    have h2 : ∫ t : ℝ, t ^ 2 ∂μ = 0 := by
      simpa using hmom 2 (by omega) (by omega)
    have h4 : ∫ t : ℝ, t ^ 4 ∂μ = 1 := by
      simpa using hmom 4 (by omega) (by omega)
    have hint2 : Integrable (fun t : ℝ ↦ t ^ 2) μ := integrable_pow_of_memLp hmem (by omega)
    have hae0 : ∀ᵐ t ∂μ, t ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun t ↦ sq_nonneg t) hint2).mp h2
    have hae4 : ∀ᵐ t ∂μ, t ^ 4 = (0 : ℝ) := by
      filter_upwards [hae0] with t ht
      rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht, zero_pow two_ne_zero]
    have h0 : ∫ t : ℝ, t ^ 4 ∂μ = 0 := by
      rw [integral_congr_ae hae4, integral_zero]
    linarith
  · rintro ⟨μ, _, hmem, hmom⟩
    have h1 : ∫ t : ℝ, t ∂μ = 2 := by
      simpa using hmom 1 (by omega) (by omega)
    have h2 : ∫ t : ℝ, t ^ 2 ∂μ = 1 := by
      simpa using hmom 2 (by omega) (by omega)
    have hint1 : Integrable (fun t : ℝ ↦ t ^ 1) μ := integrable_pow_of_memLp hmem (by omega)
    have hint2 : Integrable (fun t : ℝ ↦ t ^ 2) μ := integrable_pow_of_memLp hmem (by omega)
    have hsq_nonneg : 0 ≤ ∫ t : ℝ, (t - 2) ^ 2 ∂μ := integral_nonneg fun t ↦ sq_nonneg _
    have hint_sub : Integrable (fun t : ℝ ↦ t ^ 2 - 4 * t ^ 1) μ :=
      hint2.sub (hint1.const_mul 4)
    have hrew : ∫ t : ℝ, (t - 2) ^ 2 ∂μ =
        ∫ t : ℝ, (t ^ 2 - 4 * t ^ 1) ∂μ + ∫ _ : ℝ, (4 : ℝ) ∂μ := by
      rw [show (fun t : ℝ ↦ (t - 2) ^ 2) = fun t ↦ (t ^ 2 - 4 * t ^ 1) + (4 : ℝ) from
        funext fun t ↦ by ring]
      exact integral_add hint_sub (integrable_const 4)
    have hsub_eq : ∫ t : ℝ, (t ^ 2 - 4 * t ^ 1) ∂μ =
        ∫ t : ℝ, t ^ 2 ∂μ - 4 * ∫ t : ℝ, t ^ 1 ∂μ := by
      rw [integral_sub hint2 (hint1.const_mul 4), integral_const_mul]
    have h1' : ∫ t : ℝ, t ^ 1 ∂μ = 2 := by simpa using h1
    rw [hrew, hsub_eq, integral_const, probReal_univ, smul_eq_mul, h2, h1'] at hsq_nonneg
    norm_num at hsq_nonneg

end ProbabilityTheory

end IndependentRealizationAndWitnesses
