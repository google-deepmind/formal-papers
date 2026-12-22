module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.RingTheory.PowerSeries.Inverse

import PaperLib.LinearAlgebra.Matrix.Adjugate

/-!
# Frobenius and Baker Padé Approximants, Toeplitz Determinants, and Matrix Inequalities

Algebraic and matrix-analytic theory of univariate Padé approximants $P_{mn} / Q_{mn}$ to formal
power series, their Toeplitz linear systems and Cramer–determinantal formulas, Baker duality,
Cauchy–Binet minor expansions, and the Hilbert–Schmidt–AM–GM determinant inequality.

## Main declarations

* `PowerSeries.IsFrobeniusPadeApprox`, `PowerSeries.IsBakerPadeApprox`,
  `PowerSeries.isBakerPadeApprox_iff_invOfUnit`, `PowerSeries.isBakerPadeApprox_iff_inv`:
  Frobenius and Baker $[m/n]$-Padé approximation conditions over commutative rings and fields.
* `PowerSeries.seqCoeff`, `PowerSeries.padeCMatrix`, `PowerSeries.padeTMatrix`,
  `PowerSeries.padeAMatrix`, `PowerSeries.padeTMatrix_submatrix_succ`,
  `PowerSeries.padeTMatrix_submatrix_castSucc`, `PowerSeries.coeff_mul_mk_sub_eq_zero_iff_mulVec`:
  doubly-infinite zero-padded sequence indexing, the Toeplitz matrices $C_m^{(n)}$, $T_m^{(n)}$,
  and $A_m^{(n)}$, and the exact equivalence with the Frobenius linear system.
* `PowerSeries.padeDenVec`, `PowerSeries.padeDenPoly`, `PowerSeries.padeNumVec`,
  `PowerSeries.padeNumPoly`, `PowerSeries.eval_zero_padeDenPoly`,
  `PowerSeries.coeff_n_padeDenPoly`, `PowerSeries.coeff_zero_padeNumPoly`,
  `PowerSeries.coeff_m_padeNumPoly`, `PowerSeries.isBakerPadeApprox_padeNumPoly_padeDenPoly`,
  `PowerSeries.eq_smul_padeDenPoly_of_isFrobeniusPadeApprox`,
  `PowerSeries.eq_smul_padeNumPoly_of_isFrobeniusPadeApprox`:
  explicit determinantal formulas and uniqueness under $\det A_m^{(n)} \neq 0$.
* `PowerSeries.IsBakerPadeApprox.inv`, `PowerSeries.padeNumPoly_inv_eq_smul_padeDenPoly`,
  `PowerSeries.padeDenPoly_inv_eq_smul_padeNumPoly`: Baker duality $Q_{mn}^{(f)} = P_{nm}^{(1/f)}$.
* `Matrix.det_mul_eq_sum_succAbove`, `Matrix.re_det_mul_conjTranspose_eq_sum_sq_submatrix`,
  `Matrix.norm_det_mul_conjTranspose_eq_sum_sq_submatrix`,
  `Matrix.re_det_mul_conjTranspose_le_hilbertSchmidt_div_pow`,
  `Matrix.norm_det_sq_le_hilbertSchmidt_div_pow`: codimension-one and complex Gram Cauchy–Binet
  minor expansions and the Hilbert–Schmidt–AM–GM determinant inequality.
* Concrete witnesses under standard Lean axioms on $(1 - X)^{-1}$ and the pathological series
  $1 + \sum_{j \ge 2} X^j$ separating Frobenius and Baker Padé approximation.

## References

* Evgeny Kozik, *Combinatorial summation of Feynman diagrams: Equation of state of the 2D SU(N)
  Hubbard model*, arXiv:2309.13774 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder Matrix Polynomial PowerSeries

namespace PowerSeries

/-! ### 1. Frobenius and Baker Padé approximation conditions -/

section PadeConditions

variable {R : Type*} [CommRing R]

/-- The Frobenius $[m/n]$-Padé approximation condition for `(P, Q)` to a formal power series
`f : R⟦X⟧`: `deg P ≤ m`, `deg Q ≤ n`, `Q ≠ 0`, and `Q * f - P` vanishes in degrees
`< m + n + 1`. -/
def IsFrobeniusPadeApprox (f : R⟦X⟧) (m n : ℕ) (P Q : R[X]) : Prop :=
  P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ Q ≠ 0 ∧
    ∀ k < m + n + 1, ((Q : R⟦X⟧) * f - (P : R⟦X⟧)).coeff k = 0

theorem isFrobeniusPadeApprox_def (f : R⟦X⟧) (m n : ℕ) (P Q : R[X]) :
    IsFrobeniusPadeApprox f m n P Q = (P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ Q ≠ 0 ∧
      ∀ k < m + n + 1, ((Q : R⟦X⟧) * f - (P : R⟦X⟧)).coeff k = 0) := rfl

@[simp, grind =]
theorem isFrobeniusPadeApprox_iff (f : R⟦X⟧) (m n : ℕ) (P Q : R[X]) :
    IsFrobeniusPadeApprox f m n P Q ↔ P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ Q ≠ 0 ∧
      ∀ k < m + n + 1, ((Q : R⟦X⟧) * f - (P : R⟦X⟧)).coeff k = 0 := Iff.rfl

theorem IsFrobeniusPadeApprox.natDegree_num_le {f : R⟦X⟧} {m n : ℕ} {P Q : R[X]}
    (h : IsFrobeniusPadeApprox f m n P Q) : P.natDegree ≤ m := h.1

theorem IsFrobeniusPadeApprox.natDegree_den_le {f : R⟦X⟧} {m n : ℕ} {P Q : R[X]}
    (h : IsFrobeniusPadeApprox f m n P Q) : Q.natDegree ≤ n := h.2.1

theorem IsFrobeniusPadeApprox.den_ne_zero {f : R⟦X⟧} {m n : ℕ} {P Q : R[X]}
    (h : IsFrobeniusPadeApprox f m n P Q) : Q ≠ 0 := h.2.2.1

theorem IsFrobeniusPadeApprox.coeff_sub_eq_zero {f : R⟦X⟧} {m n : ℕ} {P Q : R[X]}
    (h : IsFrobeniusPadeApprox f m n P Q) {k : ℕ} (hk : k < m + n + 1) :
    ((Q : R⟦X⟧) * f - (P : R⟦X⟧)).coeff k = 0 := h.2.2.2 k hk

/-- The Baker $[m/n]$-Padé approximation condition for `(P, Q)` to `f : R⟦X⟧`: `deg P ≤ m`,
`deg Q ≤ n`, `Q(0)` is a unit in `R`, and `Q * f - P` vanishes in degrees `< m + n + 1`. -/
def IsBakerPadeApprox (f : R⟦X⟧) (m n : ℕ) (P Q : R[X]) : Prop :=
  P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ IsUnit (Q.eval 0) ∧
    ∀ k < m + n + 1, ((Q : R⟦X⟧) * f - (P : R⟦X⟧)).coeff k = 0

theorem isBakerPadeApprox_def (f : R⟦X⟧) (m n : ℕ) (P Q : R[X]) :
    IsBakerPadeApprox f m n P Q = (P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ IsUnit (Q.eval 0) ∧
      ∀ k < m + n + 1, ((Q : R⟦X⟧) * f - (P : R⟦X⟧)).coeff k = 0) := rfl

@[simp, grind =]
theorem isBakerPadeApprox_iff (f : R⟦X⟧) (m n : ℕ) (P Q : R[X]) :
    IsBakerPadeApprox f m n P Q ↔
      P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ IsUnit (Q.eval 0) ∧
        ∀ k < m + n + 1, ((Q : R⟦X⟧) * f - (P : R⟦X⟧)).coeff k = 0 := Iff.rfl

theorem IsBakerPadeApprox.natDegree_num_le {f : R⟦X⟧} {m n : ℕ} {P Q : R[X]}
    (h : IsBakerPadeApprox f m n P Q) : P.natDegree ≤ m := h.1

theorem IsBakerPadeApprox.natDegree_den_le {f : R⟦X⟧} {m n : ℕ} {P Q : R[X]}
    (h : IsBakerPadeApprox f m n P Q) : Q.natDegree ≤ n := h.2.1

theorem IsBakerPadeApprox.isUnit_eval_zero {f : R⟦X⟧} {m n : ℕ} {P Q : R[X]}
    (h : IsBakerPadeApprox f m n P Q) : IsUnit (Q.eval 0) := h.2.2.1

theorem IsBakerPadeApprox.coeff_sub_eq_zero {f : R⟦X⟧} {m n : ℕ} {P Q : R[X]}
    (h : IsBakerPadeApprox f m n P Q) {k : ℕ} (hk : k < m + n + 1) :
    ((Q : R⟦X⟧) * f - (P : R⟦X⟧)).coeff k = 0 := h.2.2.2 k hk

/-- Over a nontrivial commutative ring, every Baker Padé approximant is a Frobenius Padé
approximant. -/
theorem IsBakerPadeApprox.isFrobeniusPadeApprox [Nontrivial R] {f : R⟦X⟧} {m n : ℕ}
    {P Q : R[X]} (h : IsBakerPadeApprox f m n P Q) : IsFrobeniusPadeApprox f m n P Q := by
  refine ⟨h.1, h.2.1, fun hQ ↦ ?_, h.2.2.2⟩
  have hu := h.2.2.1
  rw [hQ, Polynomial.eval_zero] at hu
  exact not_isUnit_zero hu

private lemma coeff_mul_eq_zero_of_lt {N : ℕ} (h g : R⟦X⟧)
    (hg : ∀ k < N, g.coeff k = 0) {k : ℕ} (hk : k < N) : (h * g).coeff k = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [hg x.2 (by omega), mul_zero]

/-- If `Q(0) = u` is a unit in `R`, then vanishing of `Q * f - P` below degree `N` is
equivalent to vanishing of `f - P * invOfUnit Q u` below degree `N`. -/
theorem coeff_sub_mul_invOfUnit_eq_zero_iff (f : R⟦X⟧) (P Q : R[X]) (N : ℕ) (u : Rˣ)
    (hu : Q.eval 0 = u) :
    (∀ k < N, ((Q : R⟦X⟧) * f - (P : R⟦X⟧)).coeff k = 0) ↔
      (∀ k < N, (f - (P : R⟦X⟧) * PowerSeries.invOfUnit (Q : R⟦X⟧) u).coeff k = 0) := by
  have hconst : PowerSeries.constantCoeff (Q : R⟦X⟧) = u := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, hu]
  have hmul : (Q : R⟦X⟧) * PowerSeries.invOfUnit (Q : R⟦X⟧) u = 1 :=
    PowerSeries.mul_invOfUnit _ u hconst
  constructor
  · intro h k hk
    have hid : f - (P : R⟦X⟧) * PowerSeries.invOfUnit (Q : R⟦X⟧) u =
        PowerSeries.invOfUnit (Q : R⟦X⟧) u * ((Q : R⟦X⟧) * f - (P : R⟦X⟧)) := by
      rw [mul_sub, ← mul_assoc, PowerSeries.invOfUnit_mul _ u hconst, one_mul,
        mul_comm (P : R⟦X⟧)]
    exact hid ▸ coeff_mul_eq_zero_of_lt _ _ h hk
  · intro h k hk
    have hid : (Q : R⟦X⟧) * f - (P : R⟦X⟧) =
        (Q : R⟦X⟧) * (f - (P : R⟦X⟧) * PowerSeries.invOfUnit (Q : R⟦X⟧) u) := by
      rw [mul_sub, mul_left_comm (Q : R⟦X⟧), hmul, mul_one]
    exact hid ▸ coeff_mul_eq_zero_of_lt _ _ h hk

/-- Equivalence between `PowerSeries.IsBakerPadeApprox` over a commutative ring and the rational
series error condition using `PowerSeries.invOfUnit`. -/
theorem isBakerPadeApprox_iff_invOfUnit (f : R⟦X⟧) (m n : ℕ) (P Q : R[X]) :
    IsBakerPadeApprox f m n P Q ↔
      P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ ∃ u : Rˣ, Q.eval 0 = u ∧
        ∀ k < m + n + 1,
          (f - (P : R⟦X⟧) * PowerSeries.invOfUnit (Q : R⟦X⟧) u).coeff k = 0 :=
  ⟨fun ⟨hP, hQ, hu, hc⟩ ↦ ⟨hP, hQ, hu.unit, hu.unit_spec.symm,
    (coeff_sub_mul_invOfUnit_eq_zero_iff f P Q (m + n + 1) hu.unit hu.unit_spec.symm).mp hc⟩,
   fun ⟨hP, hQ, u, hu, hc⟩ ↦ ⟨hP, hQ, hu ▸ u.isUnit,
    (coeff_sub_mul_invOfUnit_eq_zero_iff f P Q (m + n + 1) u hu).mpr hc⟩⟩

end PadeConditions

section PadeConditionsField

variable {K : Type*} [Field K]

/-- Over a field, `IsBakerPadeApprox f m n P Q` is equivalent to the degree bounds, `Q(0) ≠ 0`,
and vanishing of `f - P * Q⁻¹` in degrees `< m + n + 1`. -/
theorem isBakerPadeApprox_iff_inv (f : K⟦X⟧) (m n : ℕ) (P Q : K[X]) :
    IsBakerPadeApprox f m n P Q ↔
      P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ Q.eval 0 ≠ 0 ∧
        ∀ k < m + n + 1, (f - (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹).coeff k = 0 := by
  have hconst_eq : ∀ hq0 : Q.eval 0 ≠ 0,
      PowerSeries.constantCoeff (Q : K⟦X⟧) = Units.mk0 _ hq0 := fun _ ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]; rfl
  constructor
  · rintro ⟨hP, hQ, hu, hcoeff⟩
    refine ⟨hP, hQ, hu.ne_zero, fun k hk ↦ ?_⟩
    rw [← PowerSeries.invOfUnit_eq' (Q : K⟦X⟧) (Units.mk0 _ hu.ne_zero)
      (hconst_eq hu.ne_zero)]
    exact (coeff_sub_mul_invOfUnit_eq_zero_iff f P Q (m + n + 1)
      (Units.mk0 _ hu.ne_zero) rfl).mp hcoeff k hk
  · rintro ⟨hP, hQ, hq0, hcoeff⟩
    refine ⟨hP, hQ, hq0.isUnit,
      (coeff_sub_mul_invOfUnit_eq_zero_iff f P Q (m + n + 1) (Units.mk0 _ hq0) rfl).mpr
        fun k hk ↦ ?_⟩
    rw [PowerSeries.invOfUnit_eq' (Q : K⟦X⟧) (Units.mk0 _ hq0) (hconst_eq hq0)]
    exact hcoeff k hk

/-- For a Baker Padé approximant over a field, `f - P * Q⁻¹` vanishes in degrees `< m + n + 1`.
-/
theorem IsBakerPadeApprox.coeff_sub_mul_inv_eq_zero {f : K⟦X⟧} {m n : ℕ} {P Q : K[X]}
    (h : IsBakerPadeApprox f m n P Q) {k : ℕ} (hk : k < m + n + 1) :
    (f - (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹).coeff k = 0 :=
  ((isBakerPadeApprox_iff_inv f m n P Q).mp h).2.2.2 k hk

end PadeConditionsField

/-! ### 2. Padé Toeplitz matrices and the Frobenius linear system -/

section SeqCoeff

variable {R : Type*}

/-- Extension of a sequence `a : ℕ → R` to `ℤ` by `0` on negative integers. -/
def seqCoeff [Zero R] (a : ℕ → R) (k : ℤ) : R := if 0 ≤ k then a k.toNat else 0

theorem seqCoeff_def [Zero R] (a : ℕ → R) (k : ℤ) :
    seqCoeff a k = if 0 ≤ k then a k.toNat else 0 := rfl

@[simp, grind =] theorem seqCoeff_of_nonneg [Zero R] (a : ℕ → R) {k : ℤ} (hk : 0 ≤ k) :
    seqCoeff a k = a k.toNat := ite_eq_left hk

@[grind =] theorem seqCoeff_ofNat [Zero R] (a : ℕ → R) (k : ℕ) :
    seqCoeff a (k : ℤ) = a k := by simp [seqCoeff]

@[simp, grind =] theorem seqCoeff_of_neg [Zero R] (a : ℕ → R) {k : ℤ} (hk : k < 0) :
    seqCoeff a k = 0 := ite_eq_right (not_le.mpr hk)

@[simp] theorem seqCoeff_zero [Zero R] (k : ℤ) : seqCoeff (0 : ℕ → R) k = 0 := by
  simp [seqCoeff]

@[simp] theorem seqCoeff_smul {S : Type*} [Zero R] [SMulZeroClass S R] (c : S) (a : ℕ → R)
    (k : ℤ) : seqCoeff (c • a) k = c • seqCoeff a k := by
  by_cases hk : 0 ≤ k <;> simp [seqCoeff, hk]

end SeqCoeff

section PadeMatrices

variable {R : Type*}

/-- The `(m + 1) × (n + 1)` lower-triangular Toeplitz matrix `C_m^{(n)}` with `(i, j)`-entry
`seqCoeff a (i - j)`. -/
def padeCMatrix [Zero R] (a : ℕ → R) (m n : ℕ) : Matrix (Fin (m + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i : Fin (m + 1)) (j : Fin (n + 1)) ↦ seqCoeff a ((i.val : ℤ) - (j.val : ℤ))

theorem padeCMatrix_def [Zero R] (a : ℕ → R) (m n : ℕ) : padeCMatrix a m n =
    Matrix.of fun (i : Fin (m + 1)) (j : Fin (n + 1)) ↦
      seqCoeff a ((i.val : ℤ) - (j.val : ℤ)) := rfl

@[simp, grind =] theorem padeCMatrix_apply [Zero R] (a : ℕ → R) (m n : ℕ) (i : Fin (m + 1))
    (j : Fin (n + 1)) : padeCMatrix a m n i j = seqCoeff a ((i.val : ℤ) - (j.val : ℤ)) := rfl

/-- The `n × (n + 1)` rectangular Toeplitz matrix `T_m^{(n)}` with `(i, j)`-entry
`seqCoeff a (m + 1 + i - j)`. -/
def padeTMatrix [Zero R] (a : ℕ → R) (m n : ℕ) : Matrix (Fin n) (Fin (n + 1)) R :=
  Matrix.of fun (i : Fin n) (j : Fin (n + 1)) ↦
    seqCoeff a ((m + 1 : ℤ) + (i.val : ℤ) - (j.val : ℤ))

theorem padeTMatrix_def [Zero R] (a : ℕ → R) (m n : ℕ) : padeTMatrix a m n =
    Matrix.of fun (i : Fin n) (j : Fin (n + 1)) ↦
      seqCoeff a ((m + 1 : ℤ) + (i.val : ℤ) - (j.val : ℤ)) := rfl

@[simp, grind =] theorem padeTMatrix_apply [Zero R] (a : ℕ → R) (m n : ℕ) (i : Fin n)
    (j : Fin (n + 1)) :
    padeTMatrix a m n i j = seqCoeff a ((m + 1 : ℤ) + (i.val : ℤ) - (j.val : ℤ)) := rfl

/-- The `n × n` square Toeplitz matrix `A_m^{(n)}` with `(i, j)`-entry `seqCoeff a (m + i - j)`. -/
def padeAMatrix [Zero R] (a : ℕ → R) (m n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i : Fin n) (j : Fin n) ↦ seqCoeff a ((m : ℤ) + (i.val : ℤ) - (j.val : ℤ))

theorem padeAMatrix_def [Zero R] (a : ℕ → R) (m n : ℕ) : padeAMatrix a m n =
    Matrix.of fun (i : Fin n) (j : Fin n) ↦
      seqCoeff a ((m : ℤ) + (i.val : ℤ) - (j.val : ℤ)) := rfl

@[simp, grind =] theorem padeAMatrix_apply [Zero R] (a : ℕ → R) (m n : ℕ) (i j : Fin n) :
    padeAMatrix a m n i j = seqCoeff a ((m : ℤ) + (i.val : ℤ) - (j.val : ℤ)) := rfl

/-- Omitting column `0` of `T_m^{(n)}` yields `A_m^{(n)}`. -/
@[simp] theorem padeTMatrix_submatrix_succ [Zero R] (a : ℕ → R) (m n : ℕ) :
    (padeTMatrix a m n).submatrix id Fin.succ = padeAMatrix a m n := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, padeTMatrix_apply, padeAMatrix_apply, Fin.val_succ]
  congr 1; omega

/-- Omitting column `n` of `T_m^{(n)}` yields `A_{m + 1}^{(n)}`. -/
@[simp] theorem padeTMatrix_submatrix_castSucc [Zero R] (a : ℕ → R) (m n : ℕ) :
    (padeTMatrix a m n).submatrix id Fin.castSucc = padeAMatrix a (m + 1) n := by
  ext i j; simp [Matrix.submatrix_apply, padeTMatrix_apply, padeAMatrix_apply, Fin.val_castSucc]

/-- Omitting row `0` and column `k` of `A_m^{(n + 1)}` yields `T_m^{(n)}` with column `k`
omitted. -/
theorem padeAMatrix_succ_submatrix_succ [Zero R] (a : ℕ → R) (m n : ℕ) (k : Fin (n + 1)) :
    (padeAMatrix a m (n + 1)).submatrix Fin.succ k.succAbove =
      (padeTMatrix a m n).submatrix id k.succAbove := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, padeAMatrix_apply, padeTMatrix_apply, Fin.val_succ]
  congr 1; omega

/-- Row `0` of `A_m^{(n + 1)}` equals row `m` of `C_m^{(n)}`. -/
theorem padeAMatrix_succ_zero_eq_padeCMatrix [Zero R] (a : ℕ → R) (m n : ℕ)
    (j : Fin (n + 1)) : padeAMatrix a m (n + 1) 0 j = padeCMatrix a m n (Fin.last m) j := by
  simp [padeAMatrix_apply, padeCMatrix_apply]

end PadeMatrices

section FrobeniusSystem

variable {R : Type*} [CommRing R]

private lemma coeff_mul_mk_eq_sum (a : ℕ → R) {n : ℕ} {Q : R[X]}
    (hQ : Q.natDegree ≤ n) (k : ℕ) :
    ((Q : R⟦X⟧) * PowerSeries.mk a).coeff k =
      ∑ j : Fin (n + 1), seqCoeff a ((k : ℤ) - (j.val : ℤ)) * Q.coeff j := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  have h1 : ∑ j ∈ Finset.range (k + 1), Q.coeff j * a (k - j) =
      ∑ j ∈ Finset.range (n + 1), if j ≤ k then a (k - j) * Q.coeff j else 0 := by
    have hsplit : ∑ j ∈ Finset.range (k + 1), Q.coeff j * a (k - j) =
        ∑ j ∈ Finset.range (k + 1),
          (if j ≤ n then (if j ≤ k then a (k - j) * Q.coeff j else 0) else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjn : j ≤ n
      · simp [hjk, hjn, mul_comm]
      · rw [ite_eq_right hjn,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (by omega)), zero_mul]
    rw [hsplit, ← Finset.sum_filter]
    conv_rhs => rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun j hj ↦ ?_
    · ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · simp only [Finset.mem_filter, Finset.mem_range] at hj; exact ite_eq_left (by omega)
  rw [h1, ← Fin.sum_univ_eq_sum_range (fun j ↦ if j ≤ k then a (k - j) * Q.coeff j else 0)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : (j : ℕ) ≤ k
  · rw [ite_eq_left hjk, seqCoeff_of_nonneg a (by omega),
      show ((k : ℤ) - (j.val : ℤ)).toNat = k - j by omega]
  · rw [ite_eq_right hjk, seqCoeff_of_neg a (by omega), zero_mul]

/-- Exact equivalence between the Frobenius Padé coefficient-vanishing system for `(P, Q)`
and the Toeplitz matrix system `C_m^{(n)} q = p`, `T_m^{(n)} q = 0`. -/
theorem coeff_mul_mk_sub_eq_zero_iff_mulVec (a : ℕ → R) {m n : ℕ} {P Q : R[X]}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) :
    (∀ k < m + n + 1, ((Q : R⟦X⟧) * PowerSeries.mk a - (P : R⟦X⟧)).coeff k = 0) ↔
      padeCMatrix a m n *ᵥ (fun j : Fin (n + 1) ↦ Q.coeff j) =
          (fun i : Fin (m + 1) ↦ P.coeff i) ∧
        padeTMatrix a m n *ᵥ (fun j : Fin (n + 1) ↦ Q.coeff j) = 0 := by
  simp_rw [map_sub, Polynomial.coeff_coe, sub_eq_zero, coeff_mul_mk_eq_sum a hQ]
  constructor
  · intro h; refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simpa [Matrix.mulVec, dotProduct, padeCMatrix_apply] using h i (by omega)
    · have hi := h (m + 1 + i) (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (by omega))] at hi
      simpa [Matrix.mulVec, dotProduct, padeTMatrix_apply, add_assoc] using hi
  · rintro ⟨hC, hT⟩ k hk
    by_cases hkm : k < m + 1
    · simpa [Matrix.mulVec, dotProduct, padeCMatrix_apply] using congrFun hC ⟨k, hkm⟩
    · have hTi := congrFun hT ⟨k - (m + 1), by omega⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (by omega))]
      simpa [Matrix.mulVec, dotProduct, padeTMatrix_apply,
        show (m + 1 : ℤ) + ((k - (m + 1) : ℕ) : ℤ) = (k : ℤ) by omega] using hTi

/-- Matrix characterization of `PowerSeries.IsFrobeniusPadeApprox` for `PowerSeries.mk a`. -/
theorem isFrobeniusPadeApprox_mk_iff_mulVec (a : ℕ → R) (m n : ℕ) (P Q : R[X]) :
    IsFrobeniusPadeApprox (PowerSeries.mk a) m n P Q ↔
      P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ Q ≠ 0 ∧
        padeCMatrix a m n *ᵥ (fun j : Fin (n + 1) ↦ Q.coeff j) =
          (fun i : Fin (m + 1) ↦ P.coeff i) ∧
        padeTMatrix a m n *ᵥ (fun j : Fin (n + 1) ↦ Q.coeff j) = 0 :=
  ⟨fun ⟨hP, hQ, hQ0, hc⟩ ↦
    ⟨hP, hQ, hQ0, (coeff_mul_mk_sub_eq_zero_iff_mulVec a hP hQ).mp hc⟩,
   fun ⟨hP, hQ, hQ0, hC, hT⟩ ↦
    ⟨hP, hQ, hQ0, (coeff_mul_mk_sub_eq_zero_iff_mulVec a hP hQ).mpr ⟨hC, hT⟩⟩⟩

/-- Matrix characterization of `PowerSeries.IsBakerPadeApprox` for `PowerSeries.mk a`. -/
theorem isBakerPadeApprox_mk_iff_mulVec (a : ℕ → R) (m n : ℕ) (P Q : R[X]) :
    IsBakerPadeApprox (PowerSeries.mk a) m n P Q ↔
      P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ IsUnit (Q.eval 0) ∧
        padeCMatrix a m n *ᵥ (fun j : Fin (n + 1) ↦ Q.coeff j) =
          (fun i : Fin (m + 1) ↦ P.coeff i) ∧
        padeTMatrix a m n *ᵥ (fun j : Fin (n + 1) ↦ Q.coeff j) = 0 :=
  ⟨fun ⟨hP, hQ, hQ0, hc⟩ ↦
    ⟨hP, hQ, hQ0, (coeff_mul_mk_sub_eq_zero_iff_mulVec a hP hQ).mp hc⟩,
   fun ⟨hP, hQ, hQ0, hC, hT⟩ ↦
    ⟨hP, hQ, hQ0, (coeff_mul_mk_sub_eq_zero_iff_mulVec a hP hQ).mpr ⟨hC, hT⟩⟩⟩

end FrobeniusSystem

/-! ### 3. Explicit Cramer–Toeplitz Padé polynomials and uniqueness -/

section CramerPade

variable {K : Type*} [Field K]

private lemma coeff_sum_monomial_fin {N : ℕ} (v : Fin N → K) (k : ℕ) :
    (∑ j : Fin N, Polynomial.monomial (j : ℕ) (v j)).coeff k =
      if hk : k < N then v ⟨k, hk⟩ else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hk : k < N
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj; exact ite_eq_right (fun h ↦ hj (Fin.ext h.symm))
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hk]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)

/-- Coefficient vector of the Cramer–Toeplitz $[m/n]$-Padé denominator of `a : ℕ → K`.
Equals `0` when `(padeAMatrix a m n).det = 0`. -/
noncomputable def padeDenVec (a : ℕ → K) (m n : ℕ) : Fin (n + 1) → K :=
  fun k : Fin (n + 1) ↦
    (-1 : K) ^ (k : ℕ) * ((padeTMatrix a m n).submatrix id k.succAbove).det /
      (padeAMatrix a m n).det

theorem padeDenVec_def (a : ℕ → K) (m n : ℕ) : padeDenVec a m n = fun k : Fin (n + 1) ↦
    (-1 : K) ^ (k : ℕ) * ((padeTMatrix a m n).submatrix id k.succAbove).det /
      (padeAMatrix a m n).det := rfl

@[simp, grind =] theorem padeDenVec_apply (a : ℕ → K) (m n : ℕ) (k : Fin (n + 1)) :
    padeDenVec a m n k = (-1 : K) ^ (k : ℕ) *
      ((padeTMatrix a m n).submatrix id k.succAbove).det / (padeAMatrix a m n).det := rfl

/-- Explicit Cramer–Toeplitz $[m/n]$-Padé denominator polynomial $Q_{mn} \in K[X]$. -/
noncomputable def padeDenPoly (a : ℕ → K) (m n : ℕ) : K[X] :=
  ∑ k : Fin (n + 1), Polynomial.monomial (k : ℕ) (padeDenVec a m n k)

theorem padeDenPoly_def (a : ℕ → K) (m n : ℕ) : padeDenPoly a m n =
    ∑ k : Fin (n + 1), Polynomial.monomial (k : ℕ) (padeDenVec a m n k) := rfl

@[simp, grind =] theorem coeff_padeDenPoly (a : ℕ → K) (m n k : ℕ) :
    (padeDenPoly a m n).coeff k = if hk : k < n + 1 then padeDenVec a m n ⟨k, hk⟩ else 0 :=
  coeff_sum_monomial_fin (padeDenVec a m n) k

theorem natDegree_padeDenPoly_le (a : ℕ → K) (m n : ℕ) :
    (padeDenPoly a m n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_padeDenPoly, dite_eq_right (by omega)]

/-- Coefficient vector `C_m^{(n)} q` of the Cramer–Toeplitz $[m/n]$-Padé numerator of `a`. -/
noncomputable def padeNumVec (a : ℕ → K) (m n : ℕ) : Fin (m + 1) → K :=
  padeCMatrix a m n *ᵥ padeDenVec a m n

theorem padeNumVec_def (a : ℕ → K) (m n : ℕ) :
    padeNumVec a m n = padeCMatrix a m n *ᵥ padeDenVec a m n := rfl

/-- Explicit Cramer–Toeplitz $[m/n]$-Padé numerator polynomial $P_{mn} \in K[X]$. -/
noncomputable def padeNumPoly (a : ℕ → K) (m n : ℕ) : K[X] :=
  ∑ i : Fin (m + 1), Polynomial.monomial (i : ℕ) (padeNumVec a m n i)

theorem padeNumPoly_def (a : ℕ → K) (m n : ℕ) : padeNumPoly a m n =
    ∑ i : Fin (m + 1), Polynomial.monomial (i : ℕ) (padeNumVec a m n i) := rfl

@[simp, grind =] theorem coeff_padeNumPoly (a : ℕ → K) (m n k : ℕ) :
    (padeNumPoly a m n).coeff k = if hk : k < m + 1 then padeNumVec a m n ⟨k, hk⟩ else 0 :=
  coeff_sum_monomial_fin (padeNumVec a m n) k

theorem natDegree_padeNumPoly_le (a : ℕ → K) (m n : ℕ) :
    (padeNumPoly a m n).natDegree ≤ m :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_padeNumPoly, dite_eq_right (by omega)]

/-- The constant-term coefficient of `padeDenVec` is `1` whenever `det A_m^{(n)} ≠ 0`. -/
theorem padeDenVec_zero {a : ℕ → K} {m n : ℕ} (hA : (padeAMatrix a m n).det ≠ 0) :
    padeDenVec a m n 0 = 1 := by
  rw [padeDenVec_apply, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero,
    padeTMatrix_submatrix_succ, div_self hA]

/-- The top coefficient of `padeDenVec` is `(-1)^n * det A_{m+1}^{(n)} / det A_m^{(n)}`. -/
theorem padeDenVec_last (a : ℕ → K) (m n : ℕ) : padeDenVec a m n (Fin.last n) =
    (-1 : K) ^ n * (padeAMatrix a (m + 1) n).det / (padeAMatrix a m n).det := by
  rw [padeDenVec_apply, Fin.val_last, Fin.succAbove_last, padeTMatrix_submatrix_castSucc]

/-- Evaluation of `padeDenPoly` at `0` equals `1` when `det A_m^{(n)} ≠ 0`. -/
theorem eval_zero_padeDenPoly {a : ℕ → K} {m n : ℕ} (hA : (padeAMatrix a m n).det ≠ 0) :
    (padeDenPoly a m n).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_padeDenPoly, dite_eq_left (Nat.zero_lt_succ n)]
  exact padeDenVec_zero hA

/-- Top degree-`n` coefficient of `padeDenPoly`. -/
theorem coeff_n_padeDenPoly (a : ℕ → K) (m n : ℕ) : (padeDenPoly a m n).coeff n =
    (-1 : K) ^ n * (padeAMatrix a (m + 1) n).det / (padeAMatrix a m n).det := by
  rw [coeff_padeDenPoly, dite_eq_left (Nat.lt_succ_self n)]; exact padeDenVec_last a m n

/-- Nonvanishing of `padeDenPoly` when `det A_m^{(n)} ≠ 0`. -/
theorem padeDenPoly_ne_zero {a : ℕ → K} {m n : ℕ} (hA : (padeAMatrix a m n).det ≠ 0) :
    padeDenPoly a m n ≠ 0 := by
  intro h; have h1 := eval_zero_padeDenPoly hA; rw [h, Polynomial.eval_zero] at h1
  exact zero_ne_one h1

/-- The Cramer denominator vector always lies in the kernel of `T_m^{(n)}`. -/
theorem padeTMatrix_mulVec_padeDenVec (a : ℕ → K) (m n : ℕ) :
    padeTMatrix a m n *ᵥ padeDenVec a m n = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, padeDenVec_apply, Pi.zero_apply]
  have hdiv : (∑ j : Fin (n + 1), padeTMatrix a m n i j *
      ((-1 : K) ^ (j : ℕ) * ((padeTMatrix a m n).submatrix id j.succAbove).det /
        (padeAMatrix a m n).det)) =
      (∑ j : Fin (n + 1), (-1 : K) ^ (j : ℕ) * padeTMatrix a m n i j *
        ((padeTMatrix a m n).submatrix id j.succAbove).det) / (padeAMatrix a m n).det := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of (Fin.cons (padeTMatrix a m n i) (fun r ↦ padeTMatrix a m n r))
  have hM0 : M.det = 0 := Matrix.det_zero_of_row_eq (i := 0) (j := i.succ)
    (Fin.succ_ne_zero i).symm (by ext j; simp [M])
  have hMexp : M.det = ∑ j : Fin (n + 1), (-1 : K) ^ (j : ℕ) * padeTMatrix a m n i j *
      ((padeTMatrix a m n).submatrix id j.succAbove).det := by
    rw [Matrix.det_succ_row_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have : M.submatrix Fin.succ j.succAbove = (padeTMatrix a m n).submatrix id j.succAbove := rfl
      rw [this]; rfl
  rw [hdiv, ← hMexp, hM0, zero_div]

/-- Constant term of `padeNumPoly` equals `a 0` when `det A_m^{(n)} ≠ 0`. -/
theorem coeff_zero_padeNumPoly {a : ℕ → K} {m n : ℕ} (hA : (padeAMatrix a m n).det ≠ 0) :
    (padeNumPoly a m n).coeff 0 = a 0 := by
  rw [coeff_padeNumPoly, dite_eq_left (Nat.zero_lt_succ m), padeNumVec_def, Matrix.mulVec,
    dotProduct, Finset.sum_eq_single (0 : Fin (n + 1))]
  · rw [padeCMatrix_apply, padeDenVec_zero hA, mul_one]; simp [seqCoeff]
  · intro j _ hj
    have hj0 : (0 : ℤ) - (j.val : ℤ) < 0 := by
      have : 0 < (j : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h)); omega
    change seqCoeff a (((0 : Fin (m + 1)).val : ℤ) - (j.val : ℤ)) * padeDenVec a m n j = 0
    simp only [Fin.val_zero, Nat.cast_zero, seqCoeff_of_neg a hj0, zero_mul]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Evaluation of `padeNumPoly` at `0` equals `a 0` when `det A_m^{(n)} ≠ 0`. -/
theorem eval_zero_padeNumPoly {a : ℕ → K} {m n : ℕ} (hA : (padeAMatrix a m n).det ≠ 0) :
    (padeNumPoly a m n).eval 0 = a 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]; exact coeff_zero_padeNumPoly hA

/-- Top degree-`m` coefficient of `padeNumPoly` equals `det A_m^{(n + 1)} / det A_m^{(n)}`. -/
theorem coeff_m_padeNumPoly (a : ℕ → K) (m n : ℕ) : (padeNumPoly a m n).coeff m =
    (padeAMatrix a m (n + 1)).det / (padeAMatrix a m n).det := by
  rw [coeff_padeNumPoly, dite_eq_left (Nat.lt_succ_self m), padeNumVec_def, Matrix.mulVec,
    dotProduct]
  have hdiv : (∑ j : Fin (n + 1), padeCMatrix a m n (Fin.last m) j * padeDenVec a m n j) =
      (∑ j : Fin (n + 1), (-1 : K) ^ (j : ℕ) * padeAMatrix a m (n + 1) 0 j *
        ((padeAMatrix a m (n + 1)).submatrix Fin.succ j.succAbove).det) /
          (padeAMatrix a m n).det := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [padeDenVec_apply, padeAMatrix_succ_zero_eq_padeCMatrix, padeAMatrix_succ_submatrix_succ]
      ring
  change (∑ j : Fin (n + 1), padeCMatrix a m n (Fin.last m) j * padeDenVec a m n j) = _
  rw [hdiv, ← Matrix.det_succ_row_zero (padeAMatrix a m (n + 1))]

/-- When `det A_m^{(n)} ≠ 0`, `(padeNumPoly a m n, padeDenPoly a m n)` is a Baker
$[m/n]$-Padé approximant to `PowerSeries.mk a`. -/
theorem isBakerPadeApprox_padeNumPoly_padeDenPoly {a : ℕ → K} {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) :
    IsBakerPadeApprox (PowerSeries.mk a) m n (padeNumPoly a m n) (padeDenPoly a m n) := by
  refine (isBakerPadeApprox_mk_iff_mulVec a m n _ _).mpr ?_
  have h1 : (fun j : Fin (n + 1) ↦ (padeDenPoly a m n).coeff j) = padeDenVec a m n :=
    funext fun j ↦ by rw [coeff_padeDenPoly, dite_eq_left j.isLt]
  have h2 : (fun i : Fin (m + 1) ↦ (padeNumPoly a m n).coeff i) = padeNumVec a m n :=
    funext fun i ↦ by rw [coeff_padeNumPoly, dite_eq_left i.isLt]
  refine ⟨natDegree_padeNumPoly_le a m n, natDegree_padeDenPoly_le a m n, ?_, ?_, ?_⟩
  · rw [eval_zero_padeDenPoly hA]; exact isUnit_one
  · rw [h1, h2, padeNumVec_def]
  · rw [h1]; exact padeTMatrix_mulVec_padeDenVec a m n

/-- When `det A_m^{(n)} ≠ 0`, `(padeNumPoly a m n, padeDenPoly a m n)` is a Frobenius
$[m/n]$-Padé approximant to `PowerSeries.mk a`. -/
theorem isFrobeniusPadeApprox_padeNumPoly_padeDenPoly {a : ℕ → K} {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) :
    IsFrobeniusPadeApprox (PowerSeries.mk a) m n (padeNumPoly a m n) (padeDenPoly a m n) :=
  (isBakerPadeApprox_padeNumPoly_padeDenPoly hA).isFrobeniusPadeApprox

private lemma coeff_eq_smul_padeDenVec_of_mulVec {a : ℕ → K} {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) {Q : K[X]}
    (hT : padeTMatrix a m n *ᵥ (fun j : Fin (n + 1) ↦ Q.coeff j) = 0) :
    (fun j : Fin (n + 1) ↦ Q.coeff j) = Q.eval 0 • padeDenVec a m n := by
  let qVec : Fin (n + 1) → K := fun j ↦ Q.coeff j
  let dVec : Fin (n + 1) → K := fun j ↦ qVec j - Q.eval 0 * padeDenVec a m n j
  have hd0 : dVec 0 = 0 := by
    simp only [dVec, qVec, Fin.val_zero, Polynomial.coeff_zero_eq_eval_zero,
      padeDenVec_zero hA, mul_one, sub_self]
  have hdT : padeTMatrix a m n *ᵥ dVec = 0 := by
    change padeTMatrix a m n *ᵥ (qVec - Q.eval 0 • padeDenVec a m n) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hT, padeTMatrix_mulVec_padeDenVec, smul_zero,
      sub_zero]
  have hdA : padeAMatrix a m n *ᵥ (fun j : Fin n ↦ dVec j.succ) = 0 := by
    ext i; have hi := congrFun hdT i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hd0, mul_zero, zero_add] at hi
    rw [Matrix.mulVec, dotProduct]
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [← padeTMatrix_submatrix_succ]; rfl).trans hi
  have htail := Matrix.eq_zero_of_mulVec_eq_zero hA hdA
  ext j; refine Fin.cases ?_ (fun j' ↦ sub_eq_zero.mp (congrFun htail j')) j
  simp only [Fin.val_zero, Polynomial.coeff_zero_eq_eval_zero, Pi.smul_apply,
    padeDenVec_zero hA, smul_eq_mul, mul_one]

/-- Uniqueness of the Padé denominator up to scalar multiple `Q(0)` when `det A_m^{(n)} ≠ 0`. -/
theorem eq_smul_padeDenPoly_of_isFrobeniusPadeApprox {a : ℕ → K} {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) {P Q : K[X]}
    (h : IsFrobeniusPadeApprox (PowerSeries.mk a) m n P Q) :
    Q = Q.eval 0 • padeDenPoly a m n := by
  obtain ⟨-, hQ, -, -, hT⟩ := (isFrobeniusPadeApprox_mk_iff_mulVec a m n P Q).mp h
  have hvec := coeff_eq_smul_padeDenVec_of_mulVec hA hT
  ext k; by_cases hk : k < n + 1
  · simpa [AddMonoidAlgebra.coeff_smul_apply, coeff_padeDenPoly, hk] using congrFun hvec ⟨k, hk⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (by omega)),
      AddMonoidAlgebra.coeff_smul_apply, coeff_padeDenPoly, dite_eq_right hk, smul_zero]

/-- Uniqueness of the Padé numerator up to scalar multiple `Q(0)` when `det A_m^{(n)} ≠ 0`. -/
theorem eq_smul_padeNumPoly_of_isFrobeniusPadeApprox {a : ℕ → K} {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) {P Q : K[X]}
    (h : IsFrobeniusPadeApprox (PowerSeries.mk a) m n P Q) :
    P = Q.eval 0 • padeNumPoly a m n := by
  obtain ⟨hP, -, -, hC, hT⟩ := (isFrobeniusPadeApprox_mk_iff_mulVec a m n P Q).mp h
  have hPvec : (fun i : Fin (m + 1) ↦ P.coeff i) = Q.eval 0 • padeNumVec a m n := by
    rw [← hC, coeff_eq_smul_padeDenVec_of_mulVec hA hT, Matrix.mulVec_smul, padeNumVec_def]
  ext k; by_cases hk : k < m + 1
  · simpa [AddMonoidAlgebra.coeff_smul_apply, coeff_padeNumPoly, hk] using congrFun hPvec ⟨k, hk⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (by omega)),
      AddMonoidAlgebra.coeff_smul_apply, coeff_padeNumPoly, dite_eq_right hk, smul_zero]

/-- Under `det A_m^{(n)} ≠ 0`, any Frobenius Padé denominator has `Q(0) ≠ 0`. -/
theorem eval_zero_ne_zero_of_isFrobeniusPadeApprox {a : ℕ → K} {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) {P Q : K[X]}
    (h : IsFrobeniusPadeApprox (PowerSeries.mk a) m n P Q) : Q.eval 0 ≠ 0 := by
  intro hq0; have hQ := eq_smul_padeDenPoly_of_isFrobeniusPadeApprox hA h
  rw [hq0, zero_smul] at hQ; exact h.den_ne_zero hQ

/-- Under `det A_m^{(n)} ≠ 0`, every Frobenius Padé approximant is a Baker Padé approximant. -/
theorem isBakerPadeApprox_of_isFrobeniusPadeApprox {a : ℕ → K} {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) {P Q : K[X]}
    (h : IsFrobeniusPadeApprox (PowerSeries.mk a) m n P Q) :
    IsBakerPadeApprox (PowerSeries.mk a) m n P Q :=
  ⟨h.1, h.2.1, (eval_zero_ne_zero_of_isFrobeniusPadeApprox hA h).isUnit, h.2.2.2⟩

/-- Exact degree `n` of `padeDenPoly` when both `det A_m^{(n)} ≠ 0` and
`det A_{m+1}^{(n)} ≠ 0`. -/
theorem natDegree_padeDenPoly {a : ℕ → K} {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) (hA1 : (padeAMatrix a (m + 1) n).det ≠ 0) :
    (padeDenPoly a m n).natDegree = n := by
  refine le_antisymm (natDegree_padeDenPoly_le a m n) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_n_padeDenPoly]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) hA1) hA

/-- Exact degree `m` of `padeNumPoly` when both `det A_m^{(n)} ≠ 0` and
`det A_m^{(n+1)} ≠ 0`. -/
theorem natDegree_padeNumPoly {a : ℕ → K} {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) (hA1 : (padeAMatrix a m (n + 1)).det ≠ 0) :
    (padeNumPoly a m n).natDegree = m := by
  refine le_antisymm (natDegree_padeNumPoly_le a m n) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_m_padeNumPoly]; exact div_ne_zero hA1 hA

end CramerPade

/-! ### 4. Baker duality (`Q_{mn}^{(f)} = P_{nm}^{(1/f)}`) -/

section BakerDuality

variable {K : Type*} [Field K]

/-- For a Baker Padé approximant `(P, Q)` to `f` with `f.coeff 0 ≠ 0`, we have
`P(0) = Q(0) * f.coeff 0 ≠ 0`. -/
theorem IsBakerPadeApprox.num_eval_zero_ne_zero {f : K⟦X⟧} {m n : ℕ} {P Q : K[X]}
    (hf : f.coeff 0 ≠ 0) (h : IsBakerPadeApprox f m n P Q) : P.eval 0 ≠ 0 := by
  have hc0 := h.coeff_sub_eq_zero (k := 0) (Nat.zero_lt_succ (m + n))
  rw [map_sub, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_zero_eq_eval_zero, sub_eq_zero] at hc0
  rw [← hc0]; exact mul_ne_zero h.isUnit_eval_zero.ne_zero hf

/-- **Baker duality**: if `(P, Q)` is a Baker `[m/n]`-Padé approximant to `f` and
`f.coeff 0 ≠ 0`, then `((P(0))⁻¹ • Q, (P(0))⁻¹ • P)` is a Baker `[n/m]`-Padé
approximant to `f⁻¹`. -/
theorem IsBakerPadeApprox.inv {f : K⟦X⟧} {m n : ℕ} {P Q : K[X]}
    (hf : f.coeff 0 ≠ 0) (h : IsBakerPadeApprox f m n P Q) :
    IsBakerPadeApprox f⁻¹ n m ((P.eval 0)⁻¹ • Q) ((P.eval 0)⁻¹ • P) := by
  have hP0 : P.eval 0 ≠ 0 := h.num_eval_zero_ne_zero hf
  have hfinv : f * f⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel f (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff])
  refine ⟨(Polynomial.natDegree_smul_le _ _).trans h.natDegree_den_le,
    (Polynomial.natDegree_smul_le _ _).trans h.natDegree_num_le, ?_, fun k hk ↦ ?_⟩
  · rw [Polynomial.eval_smul, smul_eq_mul, inv_mul_cancel₀ hP0]; exact isUnit_one
  · have hid : ((((P.eval 0)⁻¹ • P : K[X]) : K⟦X⟧) * f⁻¹ -
        (((P.eval 0)⁻¹ • Q : K[X]) : K⟦X⟧)) =
        (-PowerSeries.C (P.eval 0)⁻¹ * f⁻¹) * ((Q : K⟦X⟧) * f - (P : K⟦X⟧)) := by
      rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.coe_mul,
        Polynomial.coe_mul, Polynomial.coe_C]
      have h1 : (Q : K⟦X⟧) = (Q : K⟦X⟧) * (f * f⁻¹) := by rw [hfinv, mul_one]
      conv_lhs => rhs; rhs; rw [h1]
      ring
    rw [hid]; exact coeff_mul_eq_zero_of_lt _ _ (fun j hj ↦ h.coeff_sub_eq_zero (by omega)) hk

private lemma isFrobeniusPadeApprox_inv_pade {f : K⟦X⟧} {m n : ℕ} (hf : f.coeff 0 ≠ 0)
    (hA : (padeAMatrix (fun k ↦ f.coeff k) m n).det ≠ 0) :
    IsFrobeniusPadeApprox (PowerSeries.mk fun k ↦ f⁻¹.coeff k) n m
      ((f.coeff 0)⁻¹ • padeDenPoly (fun k ↦ f.coeff k) m n)
      ((f.coeff 0)⁻¹ • padeNumPoly (fun k ↦ f.coeff k) m n) ∧
      ((f.coeff 0)⁻¹ • padeNumPoly (fun k ↦ f.coeff k) m n).eval 0 = 1 := by
  have ha : PowerSeries.mk (fun k ↦ f.coeff k) = f :=
    PowerSeries.ext fun k ↦ PowerSeries.coeff_mk k _
  have hb : PowerSeries.mk (fun k ↦ f⁻¹.coeff k) = f⁻¹ :=
    PowerSeries.ext fun k ↦ PowerSeries.coeff_mk k _
  have hInvBaker := ((ha ▸ isBakerPadeApprox_padeNumPoly_padeDenPoly hA).inv hf)
  rw [eval_zero_padeNumPoly hA] at hInvBaker
  refine ⟨hb.symm ▸ hInvBaker.isFrobeniusPadeApprox, ?_⟩
  rw [Polynomial.eval_smul, smul_eq_mul, eval_zero_padeNumPoly hA, inv_mul_cancel₀ hf]

/-- Under nonvanishing Toeplitz determinants for `f` and `f⁻¹`, the `[n/m]` Padé numerator
polynomial of `f⁻¹` equals `(f.coeff 0)⁻¹ • Q_{mn}^{(f)}`. -/
theorem padeNumPoly_inv_eq_smul_padeDenPoly {f : K⟦X⟧} {m n : ℕ} (hf : f.coeff 0 ≠ 0)
    (hA : (padeAMatrix (fun k ↦ f.coeff k) m n).det ≠ 0)
    (hAinv : (padeAMatrix (fun k ↦ f⁻¹.coeff k) n m).det ≠ 0) :
    padeNumPoly (fun k ↦ f⁻¹.coeff k) n m =
      (f.coeff 0)⁻¹ • padeDenPoly (fun k ↦ f.coeff k) m n := by
  obtain ⟨hFrob, hQeval⟩ := isFrobeniusPadeApprox_inv_pade hf hA
  have huniq := eq_smul_padeNumPoly_of_isFrobeniusPadeApprox hAinv hFrob
  rw [hQeval, one_smul] at huniq; exact huniq.symm

/-- Under nonvanishing Toeplitz determinants for `f` and `f⁻¹`, the `[n/m]` Padé denominator
polynomial of `f⁻¹` equals `(f.coeff 0)⁻¹ • P_{mn}^{(f)}`. -/
theorem padeDenPoly_inv_eq_smul_padeNumPoly {f : K⟦X⟧} {m n : ℕ} (hf : f.coeff 0 ≠ 0)
    (hA : (padeAMatrix (fun k ↦ f.coeff k) m n).det ≠ 0)
    (hAinv : (padeAMatrix (fun k ↦ f⁻¹.coeff k) n m).det ≠ 0) :
    padeDenPoly (fun k ↦ f⁻¹.coeff k) n m =
      (f.coeff 0)⁻¹ • padeNumPoly (fun k ↦ f.coeff k) m n := by
  obtain ⟨hFrob, hQeval⟩ := isFrobeniusPadeApprox_inv_pade hf hA
  have huniq := eq_smul_padeDenPoly_of_isFrobeniusPadeApprox hAinv hFrob
  rw [hQeval, one_smul] at huniq; exact huniq.symm

end BakerDuality

end PowerSeries

/-! ### 5. Cauchy–Binet minor expansions and HS–AM–GM determinant inequalities -/

namespace Matrix

section CauchyBinet

/-- Codimension-one **Cauchy–Binet formula** over any commutative ring `R`, parameterized by
the omitted index `k : Fin (n + 1)` via `k.succAbove`. -/
theorem det_mul_eq_sum_succAbove {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) R) (B : Matrix (Fin (n + 1)) (Fin n) R) : (A * B).det =
      ∑ k : Fin (n + 1), (A.submatrix id k.succAbove).det * (B.submatrix k.succAbove id).det := by
  rw [det_mul_eq_sum_fin_orderEmb]
  refine (Finset.sum_bij (fun k _ ↦ Fin.succAboveOrderEmb k) (fun _ _ ↦ Finset.mem_univ _)
    ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro k₁ _ k₂ _ hk
    have hr := congrArg (fun (e : Fin n ↪o Fin (n + 1)) ↦ Set.range e) hk
    simp only [Fin.range_succAboveOrderEmb] at hr
    by_contra hne
    have hmem : k₁ ∈ ({k₂}ᶜ : Set (Fin (n + 1))) := by simp [hne]
    rw [← hr] at hmem; exact hmem rfl
  · intro e _
    have hcard : (Finset.univ.image (e : Fin n → Fin (n + 1)))ᶜ.card = 1 := by
      rw [Finset.card_compl, Finset.card_image_of_injective _ e.injective, Finset.card_fin,
        Fintype.card_fin]; omega
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
    have himg : Finset.univ.image (e : Fin n → Fin (n + 1)) = {k}ᶜ := by
      rw [← hk, compl_compl]
    refine ⟨k, Finset.mem_univ _, ?_⟩
    rw [← Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb k]
    refine (Finset.orderEmbOfFin_unique' (by simp [Finset.card_compl]) fun i ↦ ?_).symm
    rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- **Complex Cauchy–Binet formula** for `T * Tᴴ` with
`T : Matrix (Fin n) (Fin (n + 1)) ℂ`. -/
theorem re_det_mul_conjTranspose_eq_sum_sq_submatrix {n : ℕ}
    (T : Matrix (Fin n) (Fin (n + 1)) ℂ) :
    ((T * Tᴴ).det).re = ∑ k : Fin (n + 1), ‖(T.submatrix id k.succAbove).det‖ ^ 2 := by
  rw [det_mul_eq_sum_succAbove T Tᴴ, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    have hsub : Tᴴ.submatrix k.succAbove id = (T.submatrix id k.succAbove)ᴴ := rfl
    rw [hsub, det_conjTranspose, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]

/-- Norm version of the complex Cauchy–Binet formula for `T * Tᴴ`. -/
theorem norm_det_mul_conjTranspose_eq_sum_sq_submatrix {n : ℕ}
    (T : Matrix (Fin n) (Fin (n + 1)) ℂ) :
    ‖(T * Tᴴ).det‖ = ∑ k : Fin (n + 1), ‖(T.submatrix id k.succAbove).det‖ ^ 2 := by
  have hre := re_det_mul_conjTranspose_eq_sum_sq_submatrix T
  have him : ((T * Tᴴ).det).im = 0 := by
    rw [det_mul_eq_sum_succAbove T Tᴴ, Complex.im_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have hsub : Tᴴ.submatrix k.succAbove id = (T.submatrix id k.succAbove)ᴴ := rfl
      rw [hsub, det_conjTranspose, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  have hdet_eq : (T * Tᴴ).det = (((T * Tᴴ).det).re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hdet_eq, Complex.norm_real,
    Real.norm_of_nonneg (hre ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hre]

end CauchyBinet

section HSAMGM

/-- **Hilbert–Schmidt–AM–GM inequality** for Gram determinants `(T * Tᴴ).det`:
for `1 ≤ n` and `T : Matrix (Fin n) (Fin m) ℂ`,
`((T * Tᴴ).det).re ≤ ((∑ i, ∑ j, ‖T i j‖ ^ 2) / n) ^ n`. -/
theorem re_det_mul_conjTranspose_le_hilbertSchmidt_div_pow {n m : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin n) (Fin m) ℂ) :
    ((T * Tᴴ).det).re ≤ ((∑ i : Fin n, ∑ j : Fin m, ‖T i j‖ ^ 2) / (n : ℝ)) ^ n := by
  let H : Matrix (Fin n) (Fin n) ℂ := T * Tᴴ
  have hH : H.IsHermitian := isHermitian_mul_conjTranspose_self T
  have hH_psd : H.PosSemidef := posSemidef_self_mul_conjTranspose T
  have heig_nonneg : ∀ i : Fin n, 0 ≤ hH.eigenvalues i := fun i ↦ hH_psd.eigenvalues_nonneg i
  have hdet_eig : H.det.re = ∏ i : Fin n, hH.eigenvalues i := by
    rw [hH.det_eq_prod_eigenvalues]; norm_cast
  have htr_eig : H.trace.re = ∑ i : Fin n, hH.eigenvalues i := by
    rw [hH.trace_eq_sum_eigenvalues]; norm_cast
  have htr_hs : H.trace.re = ∑ i : Fin n, ∑ j : Fin m, ‖T i j‖ ^ 2 := by
    change (∑ i : Fin n, (T * Tᴴ) i i).re = _
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_amgm := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (z := hH.eigenvalues)
    (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) (by simp [hn_pos.ne']) (fun i _ ↦ heig_nonneg i)
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (heig_nonneg i) _) h_amgm n
  have hlhs :
      (∏ i : Fin n, hH.eigenvalues i ^ (n : ℝ)⁻¹) ^ n = ∏ i : Fin n, hH.eigenvalues i := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (heig_nonneg i), inv_mul_cancel₀ hn_pos.ne',
        Real.rpow_one]
  have hrhs : (∑ i : Fin n, (n : ℝ)⁻¹ * hH.eigenvalues i) =
      (∑ i : Fin n, ∑ j : Fin m, ‖T i j‖ ^ 2) / (n : ℝ) := by
    rw [← Finset.mul_sum, ← htr_eig, htr_hs, inv_mul_eq_div]
  rw [hdet_eig, ← hlhs, ← hrhs]; exact hpow

/-- **Hilbert–Schmidt–AM–GM determinant inequality** for square complex matrices:
for `1 ≤ n` and `B : Matrix (Fin n) (Fin n) ℂ`,
`‖B.det‖ ^ 2 ≤ ((∑ i, ∑ j, ‖B i j‖ ^ 2) / n) ^ n`. -/
theorem norm_det_sq_le_hilbertSchmidt_div_pow {n : ℕ} (hn : 1 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    ‖B.det‖ ^ 2 ≤ ((∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2) / (n : ℝ)) ^ n := by
  have hdet : ((B * Bᴴ).det).re = ‖B.det‖ ^ 2 := by
    rw [det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  exact hdet ▸ re_det_mul_conjTranspose_le_hilbertSchmidt_div_pow hn B

end HSAMGM

end Matrix

/-! ### 6. Under standard Lean axioms, concrete witnesses -/

namespace PowerSeries

section Witnesses

/-- Positive witness on `(1 - X)⁻¹`: `(1, 1 - X)` is a Baker `[0/1]`-Padé approximant. -/
theorem isBakerPadeApprox_geom_one_sub :
    IsBakerPadeApprox (PowerSeries.mk fun _ : ℕ ↦ (1 : ℚ)) 0 1 1 (1 - Polynomial.X) := by
  refine ⟨by simp, (Polynomial.natDegree_sub_le _ _).trans (by simp), by simp, fun k _ ↦ ?_⟩
  have hmul : ((1 - Polynomial.X : ℚ[X]) : ℚ⟦X⟧) *
      PowerSeries.mk (fun _ : ℕ ↦ (1 : ℚ)) = 1 := by
    ext j
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sub_mul, one_mul,
      map_sub, PowerSeries.coeff_mk, ← pow_one (X : ℚ⟦X⟧), PowerSeries.coeff_X_pow_mul']
    cases j <;> simp
  rw [Polynomial.coe_one, hmul, sub_self, map_zero]

/-- Positive witness on `(1 - X)⁻¹`: `(1, 1 - X)` is a Frobenius `[0/1]`-Padé approximant. -/
theorem isFrobeniusPadeApprox_geom_one_sub :
    IsFrobeniusPadeApprox (PowerSeries.mk fun _ : ℕ ↦ (1 : ℚ)) 0 1 1 (1 - Polynomial.X) :=
  isBakerPadeApprox_geom_one_sub.isFrobeniusPadeApprox

/-- Explicit Cramer–Toeplitz `[0/1]`-Padé denominator of `(1 - X)⁻¹` is `1 - X`. -/
theorem padeDenPoly_geom_one_sub :
    padeDenPoly (fun _ : ℕ ↦ (1 : ℚ)) 0 1 = 1 - Polynomial.X := by
  have hA : (padeAMatrix (fun _ : ℕ ↦ (1 : ℚ)) 0 1).det ≠ 0 := by simp [padeAMatrix_apply]
  simpa using (eq_smul_padeDenPoly_of_isFrobeniusPadeApprox hA
    isFrobeniusPadeApprox_geom_one_sub).symm

/-- Explicit Cramer–Toeplitz `[0/1]`-Padé numerator of `(1 - X)⁻¹` is `1`. -/
theorem padeNumPoly_geom_one_sub : padeNumPoly (fun _ : ℕ ↦ (1 : ℚ)) 0 1 = 1 := by
  have hA : (padeAMatrix (fun _ : ℕ ↦ (1 : ℚ)) 0 1).det ≠ 0 := by simp [padeAMatrix_apply]
  simpa using (eq_smul_padeNumPoly_of_isFrobeniusPadeApprox hA
    isFrobeniusPadeApprox_geom_one_sub).symm

/-- Non-vacuity witness for `PowerSeries.IsBakerPadeApprox`. -/
theorem exists_isBakerPadeApprox :
    ∃ (f : ℚ⟦X⟧) (m n : ℕ) (P Q : ℚ[X]), IsBakerPadeApprox f m n P Q :=
  ⟨_, 0, 1, 1, 1 - Polynomial.X, isBakerPadeApprox_geom_one_sub⟩

/-- Non-vacuity witness for `PowerSeries.IsFrobeniusPadeApprox`. -/
theorem exists_isFrobeniusPadeApprox :
    ∃ (f : ℚ⟦X⟧) (m n : ℕ) (P Q : ℚ[X]), IsFrobeniusPadeApprox f m n P Q :=
  ⟨_, 0, 1, 1, 1 - Polynomial.X, isFrobeniusPadeApprox_geom_one_sub⟩

/-- Pathological witness on `1 + ∑_{j ≥ 2} X^j`: `(X, X)` is a Frobenius `[1/1]`-Padé
approximant. -/
theorem isFrobeniusPadeApprox_patho_X :
    IsFrobeniusPadeApprox (PowerSeries.mk fun j : ℕ ↦ if j = 1 then (0 : ℚ) else 1)
      1 1 Polynomial.X Polynomial.X := by
  refine ⟨by simp, by simp, Polynomial.X_ne_zero, fun k hk ↦ ?_⟩
  rw [map_sub, Polynomial.coe_X, ← pow_one (X : ℚ⟦X⟧), PowerSeries.coeff_X_pow_mul']
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp [PowerSeries.coeff_X]
  · omega

/-- Pathological witness on `1 + ∑_{j ≥ 2} X^j`: `(X, X)` is NOT a Baker `[1/1]`-Padé
approximant because `X(0) = 0`. -/
theorem not_isBakerPadeApprox_patho_X :
    ¬ IsBakerPadeApprox (PowerSeries.mk fun j : ℕ ↦ if j = 1 then (0 : ℚ) else 1)
      1 1 Polynomial.X Polynomial.X := fun h ↦ by
  have hu := h.isUnit_eval_zero; simp at hu

/-- On `1 + ∑_{j ≥ 2} X^j`, no `[1/1]` Baker Padé approximant `(P, Q)` exists at all. -/
theorem not_exists_isBakerPadeApprox_patho :
    ¬ ∃ P Q : ℚ[X], IsBakerPadeApprox
      (PowerSeries.mk fun j : ℕ ↦ if j = 1 then (0 : ℚ) else 1) 1 1 P Q := by
  rintro ⟨P, Q, h⟩
  obtain ⟨-, -, hu, -, hT⟩ := (isBakerPadeApprox_mk_iff_mulVec
    (fun j : ℕ ↦ if j = 1 then (0 : ℚ) else 1) 1 1 P Q).mp h
  have hT0 := congrFun hT 0
  simp only [Matrix.mulVec, dotProduct, padeTMatrix_apply, Pi.zero_apply, Fin.val_zero] at hT0
  rw [Fin.sum_univ_two] at hT0; norm_num [seqCoeff] at hT0
  rw [← Polynomial.coeff_zero_eq_eval_zero, hT0] at hu
  exact not_isUnit_zero hu

/-- Non-tautology witness for `PowerSeries.IsBakerPadeApprox`. -/
theorem exists_not_isBakerPadeApprox :
    ∃ (f : ℚ⟦X⟧) (m n : ℕ) (P Q : ℚ[X]), ¬ IsBakerPadeApprox f m n P Q :=
  ⟨_, 1, 1, Polynomial.X, Polynomial.X, not_isBakerPadeApprox_patho_X⟩

/-- Non-tautology witness for `PowerSeries.IsFrobeniusPadeApprox`. -/
theorem exists_not_isFrobeniusPadeApprox :
    ∃ (f : ℚ⟦X⟧) (m n : ℕ) (P Q : ℚ[X]), ¬ IsFrobeniusPadeApprox f m n P Q :=
  ⟨PowerSeries.mk fun j : ℕ ↦ if j = 1 then (0 : ℚ) else 1, 1, 1, 1, 1, fun h ↦ by
    have hc2 := h.coeff_sub_eq_zero (k := 2) (by decide); simp at hc2⟩

end Witnesses

end PowerSeries
