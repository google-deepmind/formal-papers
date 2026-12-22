module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hermite–Padé and Hermite–Jacobi Approximations of Systems of Power Series

Algebraic and determinantal theory of simultaneous (type II) Hermite–Padé and Hermite–Jacobi
approximations for a system of $k$ formal power series $f = (f_1, \dots, f_k)$ and a multi-index
$(n, \vec{m})$ with $\vec{m} = (m_1, \dots, m_k) \in \mathbb{N}^k$ and
$m = \sum_{j=1}^k m_j$.

## Main declarations

* `PowerSeries.multiIndexOrder`, `PowerSeries.hermiteNumDeg`: total order $m = \sum_j m_j$ and
  component numerator degree $n_j = n + m - m_j$.
* `PowerSeries.IsHermitePadeApprox`, `PowerSeries.IsHermiteJacobiApprox`: formal Hermite–Padé
  (Problem A) and Hermite–Jacobi approximation conditions for a system of $k$ formal power series.
* `PowerSeries.HermiteRowIndex`, `PowerSeries.hermiteHadamardMatrix`,
  `PowerSeries.hermiteHadamardDet`, `PowerSeries.hermiteFMatrix`,
  `PowerSeries.hermiteDenPoly`, `PowerSeries.hermiteNumPoly`,
  `PowerSeries.hermiteRemainderCoeff`: block Hankel/Hadamard matrix $H_{n,\vec{m}}(f)$,
  augmented matrix $F_{n,\vec{m}}(f)$, determinantal polynomials $D(n,\vec{m}; z)$ and
  $G_j(n,\vec{m}; z)$, and remainder determinants $d^j_{n,\vec{m},l}$.
* `PowerSeries.isHermiteJacobiApprox_hermiteNumPoly_hermiteDenPoly`,
  `PowerSeries.hermitePade_eq_smul_hermiteDen_and_num`,
  `PowerSeries.isHermiteJacobiApprox_of_isHermitePadeApprox_of_det_ne_zero`,
  `PowerSeries.coeff_mul_hermiteDenPoly_sub_hermiteNumPoly_eq_zero`,
  `PowerSeries.coeff_mul_hermiteDenPoly_sub_hermiteNumPoly_add`: multiple analogue of Jacobi's
  theorem, uniqueness, and explicit determinantal representations under $H_{n,\vec{m}}(f) \neq 0$.
* `PowerSeries.exists_isHermitePadeApprox`: existence of a nontrivial Hermite–Padé solution over
  any field.
* `PowerSeries.hermiteDenPoly_map`, `PowerSeries.hermiteNumPoly_map`,
  `PowerSeries.exists_real_hermiteJacobi_of_complex`: reality of Hermite–Padé/Hermite–Jacobi
  polynomials when the input series have real coefficients.

## References

* A. P. Starovoitov, I. V. Kruglikov, *Existence and explicit form of nonlinear
  Hermite-Chebyshev approximations*, arXiv:2502.03880 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial PowerSeries BigOperators

namespace PowerSeries

section BasicDefs

variable {R : Type*} [CommRing R]

/-- The total order $m = \sum_{j : \mathrm{Fin}\, k} m_j$ of a multi-index $\vec{m}$. -/
def multiIndexOrder {k : ℕ} (mVec : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, mVec j

theorem multiIndexOrder_def {k : ℕ} (mVec : Fin k → ℕ) :
    multiIndexOrder mVec = ∑ j : Fin k, mVec j := rfl

/-- The component numerator degree $n_j = n + m - m_j$ associated with index $n$ and
multi-index $\vec{m}$. -/
def hermiteNumDeg {k : ℕ} (n : ℕ) (mVec : Fin k → ℕ) (j : Fin k) : ℕ :=
  n + multiIndexOrder mVec - mVec j

theorem hermiteNumDeg_def {k : ℕ} (n : ℕ) (mVec : Fin k → ℕ) (j : Fin k) :
    hermiteNumDeg n mVec j = n + multiIndexOrder mVec - mVec j := rfl

lemma le_multiIndexOrder {k : ℕ} (mVec : Fin k → ℕ) (j : Fin k) :
    mVec j ≤ multiIndexOrder mVec :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

lemma hermiteNumDeg_add_mVec {k : ℕ} (n : ℕ) (mVec : Fin k → ℕ) (j : Fin k) :
    hermiteNumDeg n mVec j + mVec j = n + multiIndexOrder mVec := by
  have hle : mVec j ≤ n + multiIndexOrder mVec :=
    (le_multiIndexOrder mVec j).trans (Nat.le_add_left _ _)
  exact Nat.sub_add_cancel hle

lemma multiIndexOrder_le_hermiteNumDeg {k : ℕ} {n : ℕ} {mVec : Fin k → ℕ}
    (hn : ∀ j : Fin k, mVec j ≤ n) (j : Fin k) :
    multiIndexOrder mVec ≤ hermiteNumDeg n mVec j := by
  have h1 : mVec j ≤ n := hn j
  rw [hermiteNumDeg_def]
  omega

/-- Doubly-infinite zero-padded sequence indexing of a formal power series: returns `f.coeff p`
for `p ≥ 0` and `0` for `p < 0`. -/
noncomputable def intCoeff (f : R⟦X⟧) (p : ℤ) : R :=
  if 0 ≤ p then f.coeff p.toNat else 0

theorem intCoeff_def (f : R⟦X⟧) (p : ℤ) :
    intCoeff f p = if 0 ≤ p then f.coeff p.toNat else 0 := rfl

@[simp, grind =]
theorem intCoeff_ofNat (f : R⟦X⟧) (p : ℕ) : intCoeff f (p : ℤ) = f.coeff p := by
  simp [intCoeff]

@[simp, grind =]
theorem intCoeff_of_neg (f : R⟦X⟧) {p : ℤ} (hp : p < 0) : intCoeff f p = 0 := by
  simp [intCoeff, not_le.mpr hp]

@[simp]
theorem intCoeff_map {S : Type*} [CommRing S] (φ : R →+* S) (f : R⟦X⟧) (p : ℤ) :
    intCoeff (PowerSeries.map φ f) p = φ (intCoeff f p) := by
  by_cases hp : 0 ≤ p <;> simp [intCoeff, hp]

/-- Formal type II Hermite–Padé approximation condition (Problem A) for a system of $k$ power
series `f : Fin k → R⟦X⟧` and multi-index `(n, mVec)`: `Q ≠ 0`, `deg Q ≤ m`, `deg (P j) ≤ n_j`,
and `(Q * f j - P j)` vanishes in degrees `≤ n + m`. -/
def IsHermitePadeApprox {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (P : Fin k → R[X]) (Q : R[X]) : Prop :=
  Q ≠ 0 ∧ Q.natDegree ≤ multiIndexOrder mVec ∧
    (∀ j : Fin k, (P j).natDegree ≤ hermiteNumDeg n mVec j) ∧
    ∀ j : Fin k, ∀ l ≤ n + multiIndexOrder mVec,
      ((Q : R⟦X⟧) * f j - (P j : R⟦X⟧)).coeff l = 0

theorem isHermitePadeApprox_def {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (P : Fin k → R[X]) (Q : R[X]) :
    IsHermitePadeApprox f n mVec P Q =
      (Q ≠ 0 ∧ Q.natDegree ≤ multiIndexOrder mVec ∧
        (∀ j : Fin k, (P j).natDegree ≤ hermiteNumDeg n mVec j) ∧
        ∀ j : Fin k, ∀ l ≤ n + multiIndexOrder mVec,
          ((Q : R⟦X⟧) * f j - (P j : R⟦X⟧)).coeff l = 0) := rfl

@[simp, grind =]
theorem isHermitePadeApprox_iff {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (P : Fin k → R[X]) (Q : R[X]) :
    IsHermitePadeApprox f n mVec P Q ↔
      Q ≠ 0 ∧ Q.natDegree ≤ multiIndexOrder mVec ∧
        (∀ j : Fin k, (P j).natDegree ≤ hermiteNumDeg n mVec j) ∧
        ∀ j : Fin k, ∀ l ≤ n + multiIndexOrder mVec,
          ((Q : R⟦X⟧) * f j - (P j : R⟦X⟧)).coeff l = 0 := Iff.rfl

/-- Formal Hermite–Jacobi approximation condition for a system of $k$ power series
`f : Fin k → R⟦X⟧` and multi-index `(n, mVec)`: `deg Q ≤ m`, `deg (P j) ≤ n_j`, `Q(0)` is a unit
in `R` (so `Q` is invertible as a formal power series), and `f j - P j * Q⁻¹` vanishes in degrees
`≤ n + m`. -/
def IsHermiteJacobiApprox {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (P : Fin k → R[X]) (Q : R[X]) : Prop :=
  Q.natDegree ≤ multiIndexOrder mVec ∧
    (∀ j : Fin k, (P j).natDegree ≤ hermiteNumDeg n mVec j) ∧
    ∃ u : Rˣ, Q.eval 0 = u ∧
      ∀ j : Fin k, ∀ l ≤ n + multiIndexOrder mVec,
        (f j - (P j : R⟦X⟧) * PowerSeries.invOfUnit (Q : R⟦X⟧) u).coeff l = 0

theorem isHermiteJacobiApprox_def {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (P : Fin k → R[X]) (Q : R[X]) :
    IsHermiteJacobiApprox f n mVec P Q =
      (Q.natDegree ≤ multiIndexOrder mVec ∧
        (∀ j : Fin k, (P j).natDegree ≤ hermiteNumDeg n mVec j) ∧
        ∃ u : Rˣ, Q.eval 0 = u ∧
          ∀ j : Fin k, ∀ l ≤ n + multiIndexOrder mVec,
            (f j - (P j : R⟦X⟧) * PowerSeries.invOfUnit (Q : R⟦X⟧) u).coeff l = 0) := rfl

private lemma coeff_mul_eq_zero_of_forall_le {a b : R⟦X⟧} {N : ℕ}
    (hb : ∀ l ≤ N, b.coeff l = 0) {l : ℕ} (hl : l ≤ N) :
    (a * b).coeff l = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp2 : p.2 ≤ N := by
    have hsum : p.1 + p.2 = l := Finset.mem_antidiagonal.mp hp
    omega
  rw [hb p.2 hp2, mul_zero]

/-- Characterization of `IsHermiteJacobiApprox` via the linearized residual `Q * f j - P j`:
a pair `(P, Q)` is a Hermite–Jacobi approximant iff `deg Q ≤ m`, `deg (P j) ≤ n_j`, `Q(0)` is a
unit, and `(Q * f j - P j)` vanishes in degrees `≤ n + m`. -/
theorem isHermiteJacobiApprox_iff_linearized {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ)
    (mVec : Fin k → ℕ) (P : Fin k → R[X]) (Q : R[X]) :
    IsHermiteJacobiApprox f n mVec P Q ↔
      Q.natDegree ≤ multiIndexOrder mVec ∧
        (∀ j : Fin k, (P j).natDegree ≤ hermiteNumDeg n mVec j) ∧
        IsUnit (Q.eval 0) ∧
        ∀ j : Fin k, ∀ l ≤ n + multiIndexOrder mVec,
          ((Q : R⟦X⟧) * f j - (P j : R⟦X⟧)).coeff l = 0 := by
  constructor
  · rintro ⟨hQdeg, hPdeg, u, hu, hvan⟩
    refine ⟨hQdeg, hPdeg, ⟨u, hu.symm⟩, fun j l hl ↦ ?_⟩
    have hconst : PowerSeries.constantCoeff (Q : R⟦X⟧) = u := by
      simpa [← Polynomial.coeff_zero_eq_eval_zero] using hu
    have hmul : (Q : R⟦X⟧) * PowerSeries.invOfUnit (Q : R⟦X⟧) u = 1 :=
      PowerSeries.mul_invOfUnit (Q : R⟦X⟧) u hconst
    have hEq : (Q : R⟦X⟧) * f j - (P j : R⟦X⟧) =
        (Q : R⟦X⟧) * (f j - (P j : R⟦X⟧) * PowerSeries.invOfUnit (Q : R⟦X⟧) u) := by
      rw [mul_sub]
      congr 1
      calc
        (P j : R⟦X⟧) = (P j : R⟦X⟧) * 1 := (mul_one _).symm
        _ = (P j : R⟦X⟧) * ((Q : R⟦X⟧) * PowerSeries.invOfUnit (Q : R⟦X⟧) u) := by rw [hmul]
        _ = (Q : R⟦X⟧) * ((P j : R⟦X⟧) * PowerSeries.invOfUnit (Q : R⟦X⟧) u) := by ring
    rw [hEq]
    exact coeff_mul_eq_zero_of_forall_le (hvan j) hl
  · rintro ⟨hQdeg, hPdeg, ⟨u, hu⟩, hvan⟩
    refine ⟨hQdeg, hPdeg, u, hu.symm, fun j l hl ↦ ?_⟩
    have hconst : PowerSeries.constantCoeff (Q : R⟦X⟧) = u := by
      simpa [← Polynomial.coeff_zero_eq_eval_zero] using hu.symm
    have hmul : PowerSeries.invOfUnit (Q : R⟦X⟧) u * (Q : R⟦X⟧) = 1 := by
      rw [mul_comm]
      exact PowerSeries.mul_invOfUnit (Q : R⟦X⟧) u hconst
    have hEq : f j - (P j : R⟦X⟧) * PowerSeries.invOfUnit (Q : R⟦X⟧) u =
        PowerSeries.invOfUnit (Q : R⟦X⟧) u * ((Q : R⟦X⟧) * f j - (P j : R⟦X⟧)) := by
      rw [mul_sub, ← mul_assoc, hmul, one_mul, mul_comm (PowerSeries.invOfUnit _ u)]
    rw [hEq]
    exact coeff_mul_eq_zero_of_forall_le (hvan j) hl

/-- Over a nontrivial commutative ring, every Hermite–Jacobi approximant is a Hermite–Padé
approximant. -/
theorem IsHermiteJacobiApprox.isHermitePadeApprox [Nontrivial R] {k : ℕ} {f : Fin k → R⟦X⟧}
    {n : ℕ} {mVec : Fin k → ℕ} {P : Fin k → R[X]} {Q : R[X]}
    (h : IsHermiteJacobiApprox f n mVec P Q) :
    IsHermitePadeApprox f n mVec P Q := by
  rw [isHermiteJacobiApprox_iff_linearized] at h
  rcases h with ⟨hQdeg, hPdeg, hu, hvan⟩
  refine ⟨?_, hQdeg, hPdeg, hvan⟩
  intro hQ0
  rw [hQ0, Polynomial.eval_zero] at hu
  exact not_isUnit_zero hu

/-- Over a field, `IsHermiteJacobiApprox` simplifies to `Q(0) ≠ 0` together with the degree bounds
and vanishing of `f j - P j * Q⁻¹` in degrees `≤ n + m`. -/
theorem isHermiteJacobiApprox_iff_field {K : Type*} [Field K] {k : ℕ} (f : Fin k → K⟦X⟧)
    (n : ℕ) (mVec : Fin k → ℕ) (P : Fin k → K[X]) (Q : K[X]) :
    IsHermiteJacobiApprox f n mVec P Q ↔
      Q.natDegree ≤ multiIndexOrder mVec ∧
        (∀ j : Fin k, (P j).natDegree ≤ hermiteNumDeg n mVec j) ∧
        Q.eval 0 ≠ 0 ∧
        ∀ j : Fin k, ∀ l ≤ n + multiIndexOrder mVec,
          ((Q : K⟦X⟧) * f j - (P j : K⟦X⟧)).coeff l = 0 := by
  rw [isHermiteJacobiApprox_iff_linearized, isUnit_iff_ne_zero]

/-- Over a field, if `(P, Q)` is a Hermite–Jacobi approximant, then `f j - P j * Q⁻¹` vanishes in
all degrees `≤ n + m`. -/
theorem IsHermiteJacobiApprox.coeff_sub_mul_inv_eq_zero {K : Type*} [Field K] {k : ℕ}
    {f : Fin k → K⟦X⟧} {n : ℕ} {mVec : Fin k → ℕ} {P : Fin k → K[X]} {Q : K[X]}
    (h : IsHermiteJacobiApprox f n mVec P Q) (j : Fin k) {l : ℕ}
    (hl : l ≤ n + multiIndexOrder mVec) :
    (f j - (P j : K⟦X⟧) * (Q : K⟦X⟧)⁻¹).coeff l = 0 := by
  rcases h with ⟨_, _, u, hu, hvan⟩
  have hconst : PowerSeries.constantCoeff (Q : K⟦X⟧) = u := by
    simpa [← Polynomial.coeff_zero_eq_eval_zero] using hu
  have hne : PowerSeries.constantCoeff (Q : K⟦X⟧) ≠ 0 := by
    rw [hconst]; exact u.ne_zero
  have hinv : PowerSeries.invOfUnit (Q : K⟦X⟧) u = (Q : K⟦X⟧)⁻¹ := by
    have h1 : (Q : K⟦X⟧) * PowerSeries.invOfUnit (Q : K⟦X⟧) u = 1 :=
      PowerSeries.mul_invOfUnit (Q : K⟦X⟧) u hconst
    have h2 : (Q : K⟦X⟧)⁻¹ * (Q : K⟦X⟧) = 1 :=
      PowerSeries.inv_mul_cancel (Q : K⟦X⟧) hne
    calc
      PowerSeries.invOfUnit (Q : K⟦X⟧) u = 1 * PowerSeries.invOfUnit (Q : K⟦X⟧) u :=
        (one_mul _).symm
      _ = ((Q : K⟦X⟧)⁻¹ * (Q : K⟦X⟧)) * PowerSeries.invOfUnit (Q : K⟦X⟧) u := by rw [h2]
      _ = (Q : K⟦X⟧)⁻¹ * ((Q : K⟦X⟧) * PowerSeries.invOfUnit (Q : K⟦X⟧) u) := by rw [mul_assoc]
      _ = (Q : K⟦X⟧)⁻¹ := by rw [h1, mul_one]
  rw [← hinv]
  exact hvan j l hl

/-- Over a field, rescaling a Hermite–Jacobi approximant by a nonzero scalar preserves
`IsHermiteJacobiApprox`. -/
theorem IsHermiteJacobiApprox.smul {K : Type*} [Field K] {k : ℕ} {f : Fin k → K⟦X⟧}
    {n : ℕ} {mVec : Fin k → ℕ} {P : Fin k → K[X]} {Q : K[X]}
    (h : IsHermiteJacobiApprox f n mVec P Q) {c : K} (hc : c ≠ 0) :
    IsHermiteJacobiApprox f n mVec (fun j ↦ c • P j) (c • Q) := by
  rw [isHermiteJacobiApprox_iff_field] at h ⊢
  rcases h with ⟨hQdeg, hPdeg, hQ0, hvan⟩
  refine ⟨(Polynomial.natDegree_smul_le c Q).trans hQdeg,
    fun j ↦ (Polynomial.natDegree_smul_le c (P j)).trans (hPdeg j),
    by simpa [Polynomial.eval_smul, smul_eq_mul] using mul_ne_zero hc hQ0, fun j l hl ↦ ?_⟩
  have hcoe : (((c • Q : K[X]) : K⟦X⟧) * f j - ((c • P j : K[X]) : K⟦X⟧)) =
      c • ((Q : K⟦X⟧) * f j - (P j : K⟦X⟧)) := by
    ext r
    simp [PowerSeries.coeff_mul, Finset.mul_sum, mul_sub]
  rw [hcoe, map_smul, hvan j l hl, smul_zero]

end BasicDefs

/-! ### Section 2: Block Row Indexing, Hadamard Determinant, and Determinantal Polynomials -/

section DeterminantalFormulas

variable {R : Type*} [CommRing R]

/-- Canonical row index type for the stacked blocks $H^1, \dots, H^k$ (or $F^1, \dots, F^k$):
a pair `⟨j, r⟩` with `j : Fin k` and `r : Fin (mVec j)`. Blocks with `mVec j = 0` contribute
no rows. -/
abbrev HermiteRowIndex {k : ℕ} (mVec : Fin k → ℕ) := (j : Fin k) × Fin (mVec j)

/-- The cardinality of `HermiteRowIndex mVec` equals `multiIndexOrder mVec`. -/
theorem card_hermiteRowIndex {k : ℕ} (mVec : Fin k → ℕ) :
    Fintype.card (HermiteRowIndex mVec) = multiIndexOrder mVec := by
  simp [HermiteRowIndex, multiIndexOrder]

/-- Equivalence between `HermiteRowIndex mVec` and `Fin (multiIndexOrder mVec)` via the canonical
fin-sigma equivalence. -/
noncomputable def hermiteRowEquiv {k : ℕ} (mVec : Fin k → ℕ) :
    HermiteRowIndex mVec ≃ Fin (multiIndexOrder mVec) :=
  Fintype.equivFinOfCardEq (card_hermiteRowIndex mVec)

/-- The rectangular $m \times (m + 1)$ matrix $F_{n,\vec{m}}(f)$ whose block row `⟨j, r⟩`
(for `0 ≤ r < m_j`) and column `c : Fin (m + 1)` has entry
`f^j_{n - m_j + 1 + r + c}` (with `f^j_p = 0` for `p < 0`). -/
noncomputable def hermiteFMatrix {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) :
    Matrix (HermiteRowIndex mVec) (Fin (multiIndexOrder mVec + 1)) R :=
  fun ⟨j, r⟩ c ↦ intCoeff (f j) ((n : ℤ) - (mVec j : ℤ) + 1 + (r.val : ℤ) + (c.val : ℤ))

theorem hermiteFMatrix_apply {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (i : HermiteRowIndex mVec) (c : Fin (multiIndexOrder mVec + 1)) :
    hermiteFMatrix f n mVec i c =
      intCoeff (f i.1) ((n : ℤ) - (mVec i.1 : ℤ) + 1 + (i.2.val : ℤ) + (c.val : ℤ)) := rfl

/-- The square $m \times m$ Hadamard block matrix $H_{n,\vec{m}}(f)$ obtained by taking the first
$m$ columns (`c.castSucc`) of $F_{n,\vec{m}}(f)$, reindexed on `Fin m` via `hermiteRowEquiv`. -/
noncomputable def hermiteHadamardMatrix {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) :
    Matrix (Fin (multiIndexOrder mVec)) (Fin (multiIndexOrder mVec)) R :=
  fun i c ↦ hermiteFMatrix f n mVec ((hermiteRowEquiv mVec).symm i) c.castSucc

/-- The Hadamard determinant $H_{n,\vec{m}}(f) = \det H_{n,\vec{m}}(f)$. -/
noncomputable def hermiteHadamardDet {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) : R :=
  (hermiteHadamardMatrix f n mVec).det

/-- Square `(m + 1) × (m + 1)` matrix obtained by appending a bottom row `row : Fin (m + 1) → A`
to `F_{n,\vec{m}}(f)` mapped via a ring homomorphism `φ : R →+* A`. -/
noncomputable def hermiteBorderedMatrix {A : Type*} [CommRing A] (φ : R →+* A) {k : ℕ}
    (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (row : Fin (multiIndexOrder mVec + 1) → A) :
    Matrix (Fin (multiIndexOrder mVec + 1)) (Fin (multiIndexOrder mVec + 1)) A :=
  fun i c ↦
    Fin.lastCases (row c)
      (fun i₀ ↦ φ (hermiteFMatrix f n mVec ((hermiteRowEquiv mVec).symm i₀) c)) i

/-- The row vector $E(z) = (z^m, z^{m-1}, \dots, z, 1)$ over `R[X]`. -/
noncomputable def hermiteDenRow (m : ℕ) : Fin (m + 1) → R[X] :=
  fun c ↦ Polynomial.X ^ (m - c.val)

/-- The row vector $E_{m_j}(z)$ whose `c`-th entry (`0 ≤ c ≤ m`) is
$\sum_{l=0}^{n - m_j + c} f^j_l z^{m - c + l}$ (empty sum if $n + c < m_j$). -/
noncomputable def hermiteNumRow {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) : Fin (multiIndexOrder mVec + 1) → R[X] :=
  fun c ↦
    if mVec j ≤ n + c.val then
      ∑ l ∈ Finset.range (n + c.val - mVec j + 1),
        Polynomial.C ((f j).coeff l) * Polynomial.X ^ (multiIndexOrder mVec - c.val + l)
    else 0

/-- The determinantal Hermite–Padé denominator polynomial $D(n, \vec{m}; X) \in R[X]$
obtained by appending the row $E(X)$ to $F_{n,\vec{m}}(f)$. -/
noncomputable def hermiteDenPoly {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) : R[X] :=
  (hermiteBorderedMatrix Polynomial.C f n mVec (hermiteDenRow (multiIndexOrder mVec))).det

/-- The determinantal Hermite–Padé numerator polynomial $G_j(n, \vec{m}; X) \in R[X]$
obtained by appending the row $E_{m_j}(X)$ to $F_{n,\vec{m}}(f)$. -/
noncomputable def hermiteNumPoly {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) : R[X] :=
  (hermiteBorderedMatrix Polynomial.C f n mVec (hermiteNumRow f n mVec j)).det

/-- The determinantal remainder coefficient $d^j_{n,\vec{m},l} \in R$ (`l ≥ 1`) defined by
appending the row `(f^j_{n+l}, f^j_{n+l+1}, ..., f^j_{n+m+l})` to $F_{n,\vec{m}}(f)$. -/
noncomputable def hermiteRemainderCoeff {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) (l : ℕ) : R :=
  (hermiteBorderedMatrix (RingHom.id R) f n mVec
    (fun c ↦ (f j).coeff (n + l + c.val))).det

/-- Column cofactor vector of the bottom row of `hermiteBorderedMatrix`: for each column
`c : Fin (m + 1)`, the cofactor `(-1)^(m + c) * det (F with column c removed)`. -/
noncomputable def hermiteCofactor {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (c : Fin (multiIndexOrder mVec + 1)) : R :=
  (-1 : R) ^ (multiIndexOrder mVec + c.val) *
    Matrix.det (fun (i₀ : Fin (multiIndexOrder mVec)) (c₀ : Fin (multiIndexOrder mVec)) ↦
      hermiteFMatrix f n mVec ((hermiteRowEquiv mVec).symm i₀) (c.succAbove c₀))

/-- Laplace expansion along the last row of `hermiteBorderedMatrix`. -/
lemma det_hermiteBorderedMatrix {A : Type*} [CommRing A] (φ : R →+* A) {k : ℕ}
    (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (row : Fin (multiIndexOrder mVec + 1) → A) :
    (hermiteBorderedMatrix φ f n mVec row).det =
      ∑ c : Fin (multiIndexOrder mVec + 1),
        φ (hermiteCofactor f n mVec c) * row c := by
  let m := multiIndexOrder mVec
  rw [Matrix.det_succ_row (hermiteBorderedMatrix φ f n mVec row) (Fin.last (multiIndexOrder mVec))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hlast : hermiteBorderedMatrix φ f n mVec row (Fin.last m) c = row c := by
    dsimp [hermiteBorderedMatrix, m]
    simp [Fin.lastCases_last]
  let M : Matrix (Fin m) (Fin m) R := fun i₀ c₀ ↦
    hermiteFMatrix f n mVec ((hermiteRowEquiv mVec).symm i₀) (c.succAbove c₀)
  have hsub :
      (hermiteBorderedMatrix φ f n mVec row).submatrix (Fin.last m).succAbove c.succAbove =
        RingHom.mapMatrix φ M := by
    ext i₀ c₀
    dsimp [hermiteBorderedMatrix, M, m]
    rw [Fin.succAbove_last]
    simp [Fin.lastCases_castSucc]
    rfl
  rw [hlast, hsub, ← RingHom.map_det, hermiteCofactor]
  simp only [map_mul, map_pow, map_neg, map_one, Fin.val_last]
  ring

/-- The last cofactor `c = m` equals `hermiteHadamardDet f n mVec`. -/
lemma hermiteCofactor_last {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) :
    hermiteCofactor f n mVec (Fin.last (multiIndexOrder mVec)) = hermiteHadamardDet f n mVec := by
  unfold hermiteCofactor hermiteHadamardDet hermiteHadamardMatrix
  have hsign : (-1 : R) ^ (multiIndexOrder mVec + (Fin.last (multiIndexOrder mVec)).val) = 1 := by
    rw [Fin.val_last, ← two_mul, pow_mul]
    norm_num
  rw [hsign, one_mul]
  congr 1
  ext i₀ c₀
  simp [Fin.succAbove_last]

/-- Expansion of `hermiteDenPoly` in the monomial basis:
`D(n, mVec; X) = ∑ c : Fin (m + 1), C (hermiteCofactor c) * X^(m - c)`. -/
theorem hermiteDenPoly_eq_sum {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) :
    hermiteDenPoly f n mVec =
      ∑ c : Fin (multiIndexOrder mVec + 1),
        Polynomial.C (hermiteCofactor f n mVec c) *
          Polynomial.X ^ (multiIndexOrder mVec - c.val) := by
  simpa [hermiteDenPoly, hermiteDenRow] using
    det_hermiteBorderedMatrix Polynomial.C f n mVec (hermiteDenRow (multiIndexOrder mVec))

/-- Expansion of `hermiteNumPoly` via the cofactors `hermiteCofactor`. -/
theorem hermiteNumPoly_eq_sum {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) (j : Fin k) :
    hermiteNumPoly f n mVec j =
      ∑ c : Fin (multiIndexOrder mVec + 1),
        Polynomial.C (hermiteCofactor f n mVec c) * hermiteNumRow f n mVec j c := by
  simpa [hermiteNumPoly] using
    det_hermiteBorderedMatrix Polynomial.C f n mVec (hermiteNumRow f n mVec j)

/-- The degree of `hermiteDenPoly` is at most `m = multiIndexOrder mVec`. -/
theorem natDegree_hermiteDenPoly_le {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) :
    (hermiteDenPoly f n mVec).natDegree ≤ multiIndexOrder mVec := by
  rw [hermiteDenPoly_eq_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun c _ ↦ ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_X_pow_le _).trans (Nat.sub_le _ _)

private lemma eval_finset_sum_ring {ι : Type*} (s : Finset ι) (g : ι → R[X]) (x : R) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x :=
  map_sum (Polynomial.evalRingHom x) g s

/-- The constant term of `hermiteDenPoly` equals the Hadamard determinant `H_{n,\vec{m}}(f)`. -/
theorem eval_zero_hermiteDenPoly {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) :
    (hermiteDenPoly f n mVec).eval 0 = hermiteHadamardDet f n mVec := by
  rw [hermiteDenPoly_eq_sum, eval_finset_sum_ring]
  rw [Finset.sum_eq_single (Fin.last (multiIndexOrder mVec))]
  · simp [hermiteCofactor_last]
  · intro c _ hc
    have hlt : c.val < multiIndexOrder mVec := lt_of_le_of_ne (Nat.lt_succ_iff.mp c.isLt)
      (fun h ↦ hc (Fin.ext h))
    have hpos : multiIndexOrder mVec - c.val ≠ 0 := by omega
    simp [zero_pow hpos]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The degree of `hermiteNumPoly f n mVec j` is at most `n_j = n + m - m_j`. -/
theorem natDegree_hermiteNumPoly_le {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) :
    (hermiteNumPoly f n mVec j).natDegree ≤ hermiteNumDeg n mVec j := by
  rw [hermiteNumPoly_eq_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun c _ ↦ ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  unfold hermiteNumRow
  split_ifs with hle
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun l hl ↦ ?_⟩
    rw [Finset.mem_range] at hl
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_X_pow_le _).trans ?_
    have hc : c.val ≤ multiIndexOrder mVec := Nat.lt_succ_iff.mp c.isLt
    rw [hermiteNumDeg_def]
    omega
  · simp

/-- Orthogonality of the cofactor vector against every row of `hermiteFMatrix`:
for every block `j` and every `0 ≤ r < m_j`,
`∑ c, hermiteCofactor c * f^j_{n - m_j + 1 + r + c} = 0`. -/
lemma sum_hermiteCofactor_mul_hermiteFMatrix {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ)
    (mVec : Fin k → ℕ) (i : HermiteRowIndex mVec) :
    ∑ c : Fin (multiIndexOrder mVec + 1),
      hermiteCofactor f n mVec c * hermiteFMatrix f n mVec i c = 0 := by
  have hdet := det_hermiteBorderedMatrix (RingHom.id R) f n mVec
    (fun c ↦ hermiteFMatrix f n mVec i c)
  simp only [RingHom.id_apply] at hdet
  rw [← hdet]
  let i₀ : Fin (multiIndexOrder mVec) := hermiteRowEquiv mVec i
  refine Matrix.det_zero_of_row_eq (i := i₀.castSucc) (j := Fin.last (multiIndexOrder mVec))
    (Fin.castSucc_ne_last i₀) ?_
  ext c
  simp [hermiteBorderedMatrix, i₀]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → R[X]) (d : ℕ) :
    (∑ i ∈ s, g i).coeff d = ∑ i ∈ s, (g i).coeff d :=
  map_sum (Polynomial.lcoeff R d) g s

/-- Explicit coefficient formula for `hermiteDenPoly`:
`(hermiteDenPoly f n mVec).coeff d = hermiteCofactor f n mVec ⟨m - d, _⟩` for `d ≤ m`. -/
lemma coeff_hermiteDenPoly {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) (d : ℕ) :
    (hermiteDenPoly f n mVec).coeff d =
      ∑ c : Fin (multiIndexOrder mVec + 1),
        if multiIndexOrder mVec - c.val = d then hermiteCofactor f n mVec c else 0 := by
  rw [hermiteDenPoly_eq_sum, coeff_finset_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : multiIndexOrder mVec - c.val = d
  · simp [h]
  · simp [h, Ne.symm h]

/-- Explicit coefficient formula for `hermiteNumRow`: the `p`-th coefficient of `hermiteNumRow j c`
is `intCoeff (f j) (p + c - m)` when `p ≤ n_j` and `0` when `p > n_j`. -/
lemma coeff_hermiteNumRow {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) (j : Fin k)
    (c : Fin (multiIndexOrder mVec + 1)) (p : ℕ) :
    (hermiteNumRow f n mVec j c).coeff p =
      if p ≤ hermiteNumDeg n mVec j then
        intCoeff (f j) ((p : ℤ) + (c.val : ℤ) - (multiIndexOrder mVec : ℤ))
      else 0 := by
  let m := multiIndexOrder mVec
  have hc : c.val ≤ m := Nat.lt_succ_iff.mp c.isLt
  have hnj : hermiteNumDeg n mVec j + mVec j = n + m := hermiteNumDeg_add_mVec n mVec j
  unfold hermiteNumRow
  split_ifs with hle hp hp
  · rw [coeff_finset_sum]
    have hcoeff : ∀ l : ℕ,
        (Polynomial.C ((f j).coeff l) * Polynomial.X ^ (m - c.val + l)).coeff p =
          if m - c.val + l = p then (f j).coeff l else 0 := by
      intro l
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : p = m - c.val + l
      · simp [h]
      · simp [h, Ne.symm h]
    change (∑ l ∈ Finset.range (n + c.val - mVec j + 1),
      (Polynomial.C ((f j).coeff l) * Polynomial.X ^ (m - c.val + l)).coeff p) =
      intCoeff (f j) ((p : ℤ) + (c.val : ℤ) - (m : ℤ))
    simp_rw [hcoeff]
    by_cases hpc : m - c.val ≤ p
    · have hl_mem : p - (m - c.val) ∈ Finset.range (n + c.val - mVec j + 1) := by
        rw [Finset.mem_range]
        rw [hermiteNumDeg_def] at hp
        change p ≤ n + m - mVec j at hp
        omega
      rw [Finset.sum_eq_single (p - (m - c.val))]
      · have heq : m - c.val + (p - (m - c.val)) = p := Nat.add_sub_of_le hpc
        have hint : ((p : ℤ) + (c.val : ℤ) - (m : ℤ)) = ((p - (m - c.val) : ℕ) : ℤ) := by omega
        simp [heq, hint]
      · intro l _ hne
        have hne' : m - c.val + l ≠ p := fun h ↦ hne (by omega)
        simp [hne']
      · intro h; exact absurd hl_mem h
    · rw [Finset.sum_eq_zero]
      · have hneg : (p : ℤ) + (c.val : ℤ) - (m : ℤ) < 0 := by omega
        rw [intCoeff_of_neg (f j) hneg]
      · intro l _
        have hne' : m - c.val + l ≠ p := fun h ↦ hpc (by omega)
        simp [hne']
  · rw [coeff_finset_sum]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    have hne' : multiIndexOrder mVec - c.val + l ≠ p := by
      have hp' : hermiteNumDeg n mVec j < p := not_le.mp hp
      have hn' : n + c.val - mVec j ≤ hermiteNumDeg n mVec j := by
        rw [hermiteNumDeg_def]
        omega
      omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [hne'.symm]
  · simp only [Polynomial.coeff_zero]
    have hlt : n + c.val < mVec j := not_le.mp hle
    have hneg : (p : ℤ) + (c.val : ℤ) - (multiIndexOrder mVec : ℤ) < 0 := by
      rw [hermiteNumDeg_def] at hp
      have hm : mVec j ≤ multiIndexOrder mVec := le_multiIndexOrder mVec j
      omega
    exact (intCoeff_of_neg (f j) hneg).symm
  · simp

/-- Exact coefficient identity for the product `D(n, mVec; X) * f_j(X)` at every degree `p`:
`((hermiteDenPoly f n mVec : R⟦X⟧) * f j).coeff p = ∑ c, cofactor c * intCoeff (f j) (p+c-m)`. -/
lemma coeff_hermiteDenPoly_mul {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) (p : ℕ) :
    ((hermiteDenPoly f n mVec : R⟦X⟧) * f j).coeff p =
      ∑ c : Fin (multiIndexOrder mVec + 1),
        hermiteCofactor f n mVec c *
          intCoeff (f j) ((p : ℤ) + (c.val : ℤ) - (multiIndexOrder mVec : ℤ)) := by
  set m := multiIndexOrder mVec
  rw [PowerSeries.coeff_mul]
  have h1 : ∀ x ∈ Finset.antidiagonal p,
      ((hermiteDenPoly f n mVec : R⟦X⟧).coeff x.1) * (f j).coeff x.2 =
        ∑ c : Fin (m + 1),
          (if m - c.val = x.1 then hermiteCofactor f n mVec c * (f j).coeff x.2 else 0) := by
    intro x _
    rw [Polynomial.coeff_coe, coeff_hermiteDenPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc : c.val ≤ m := Nat.lt_succ_iff.mp c.isLt
  by_cases hpc : m - c.val ≤ p
  · rw [Finset.sum_eq_single (m - c.val, p - (m - c.val))]
    · have hint : ((p : ℤ) + (c.val : ℤ) - (m : ℤ)) = ((p - (m - c.val) : ℕ) : ℤ) := by omega
      simp [hint, m]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      have hne' : m - c.val ≠ x.1 := fun h ↦ hne (Prod.ext h.symm (by omega))
      simp [hne']
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_antidiagonal]
      omega
  · rw [Finset.sum_eq_zero]
    · have hneg : (p : ℤ) + (c.val : ℤ) - (m : ℤ) < 0 := by omega
      rw [intCoeff_of_neg _ hneg, mul_zero]
    · intro x hx
      rw [Finset.mem_antidiagonal] at hx
      have hne' : m - c.val ≠ x.1 := fun h ↦ hpc (by omega)
      simp [hne']

/-- Exact coefficient identity for the Hermite–Padé residual
`D(n, mVec; X) * f_j - G_j(n, mVec; X)`:
for `p ≤ n + m`, the `p`-th coefficient vanishes. -/
theorem coeff_mul_hermiteDenPoly_sub_hermiteNumPoly_eq_zero {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ)
    (mVec : Fin k → ℕ) (j : Fin k) {p : ℕ} (hp : p ≤ n + multiIndexOrder mVec) :
    ((hermiteDenPoly f n mVec : R⟦X⟧) * f j - (hermiteNumPoly f n mVec j : R⟦X⟧)).coeff p = 0 := by
  set m := multiIndexOrder mVec
  rw [map_sub, coeff_hermiteDenPoly_mul, Polynomial.coeff_coe, hermiteNumPoly_eq_sum,
    coeff_finset_sum]
  have hP : ∑ c : Fin (m + 1),
      (Polynomial.C (hermiteCofactor f n mVec c) * hermiteNumRow f n mVec j c).coeff p =
      ∑ c : Fin (m + 1), hermiteCofactor f n mVec c * (hermiteNumRow f n mVec j c).coeff p := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Polynomial.coeff_C_mul]
  rw [hP]
  by_cases hpj : p ≤ hermiteNumDeg n mVec j
  · have hEq : ∀ c : Fin (m + 1),
        (hermiteNumRow f n mVec j c).coeff p =
          intCoeff (f j) ((p : ℤ) + (c.val : ℤ) - (multiIndexOrder mVec : ℤ)) := by
      intro c
      rw [coeff_hermiteNumRow, ite_eq_left]
      exact hpj
    simp_rw [hEq]
    change (∑ c : Fin (m + 1), hermiteCofactor f n mVec c *
      intCoeff (f j) ((p : ℤ) + (c.val : ℤ) - (m : ℤ))) -
      ∑ c : Fin (m + 1), hermiteCofactor f n mVec c *
        intCoeff (f j) ((p : ℤ) + (c.val : ℤ) - (m : ℤ)) = 0
    exact sub_self _
  · have hEq : ∀ c : Fin (m + 1), (hermiteNumRow f n mVec j c).coeff p = 0 := by
      intro c
      rw [coeff_hermiteNumRow]
      simp [hpj]
    simp_rw [hEq, mul_zero, Finset.sum_const_zero, sub_zero]
    have hlt : hermiteNumDeg n mVec j < p := not_le.mp hpj
    have hnj : hermiteNumDeg n mVec j + mVec j = n + m := hermiteNumDeg_add_mVec n mVec j
    have hr_lt : p - hermiteNumDeg n mVec j - 1 < mVec j := by omega
    let r : Fin (mVec j) := ⟨p - hermiteNumDeg n mVec j - 1, hr_lt⟩
    have hrow := sum_hermiteCofactor_mul_hermiteFMatrix f n mVec ⟨j, r⟩
    rw [← hrow]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    rw [hermiteFMatrix_apply]
    congr 1
    have hrval : (r.val : ℤ) = (p : ℤ) - (hermiteNumDeg n mVec j : ℤ) - 1 := by
      dsimp [r]; omega
    have hnjZ : (hermiteNumDeg n mVec j : ℤ) + (mVec j : ℤ) = (n : ℤ) + (m : ℤ) := by
      exact_mod_cast hnj
    linarith

/-- For every `l ≥ 1`, the `(n + m + l)`-th coefficient of `D(n, mVec; X) * f_j - G_j(n, mVec; X)`
equals `hermiteRemainderCoeff f n mVec j l`. -/
theorem coeff_mul_hermiteDenPoly_sub_hermiteNumPoly_add {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ)
    (mVec : Fin k → ℕ) (j : Fin k) {l : ℕ} (hl : 1 ≤ l) :
    ((hermiteDenPoly f n mVec : R⟦X⟧) * f j - (hermiteNumPoly f n mVec j : R⟦X⟧)).coeff
        (n + multiIndexOrder mVec + l) =
      hermiteRemainderCoeff f n mVec j l := by
  set m := multiIndexOrder mVec
  rw [map_sub, coeff_hermiteDenPoly_mul, Polynomial.coeff_coe]
  have hp_gt : ¬ (n + m + l ≤ hermiteNumDeg n mVec j) := by
    have hnj : hermiteNumDeg n mVec j ≤ n + m := Nat.sub_le _ _
    omega
  have hP0 : (hermiteNumPoly f n mVec j).coeff (n + m + l) = 0 := by
    rw [hermiteNumPoly_eq_sum, coeff_finset_sum]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Polynomial.coeff_C_mul, coeff_hermiteNumRow]
    simp [hp_gt]
  rw [hP0, sub_zero, hermiteRemainderCoeff, det_hermiteBorderedMatrix]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [RingHom.id_apply]
  congr 1
  have hint : ((n + m + l : ℕ) : ℤ) + (c.val : ℤ) - (m : ℤ) = ((n + l + c.val : ℕ) : ℤ) := by
    push_cast; ring
  rw [hint, intCoeff_ofNat]

/-- **Multiple analogue of Jacobi's theorem (existence & explicit determinantal formulas)**:
if `hermiteHadamardDet f n mVec` is a unit in `R` (over a field: `H_{n,\vec{m}}(f) ≠ 0`),
then `(hermiteNumPoly f n mVec, hermiteDenPoly f n mVec)` is a Hermite–Jacobi approximant
(and hence also a Hermite–Padé approximant). -/
theorem isHermiteJacobiApprox_hermiteNumPoly_hermiteDenPoly {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ)
    (mVec : Fin k → ℕ) (hdet : IsUnit (hermiteHadamardDet f n mVec)) :
    IsHermiteJacobiApprox f n mVec (hermiteNumPoly f n mVec) (hermiteDenPoly f n mVec) := by
  rw [isHermiteJacobiApprox_iff_linearized]
  refine ⟨natDegree_hermiteDenPoly_le f n mVec,
    fun j ↦ natDegree_hermiteNumPoly_le f n mVec j,
    by rwa [eval_zero_hermiteDenPoly],
    fun j l hl ↦ coeff_mul_hermiteDenPoly_sub_hermiteNumPoly_eq_zero f n mVec j hl⟩

/-- **Uniqueness of Hermite–Padé and Hermite–Jacobi polynomials under `H_{n,\vec{m}}(f) ≠ 0`**:
over a field `K`, if `H_{n,\vec{m}}(f) ≠ 0`, then every solution `(P, Q)` to Problem A satisfies
`Q = (Q.eval 0 / H) • hermiteDenPoly` and `P j = (Q.eval 0 / H) • hermiteNumPoly j`, with
`Q.eval 0 ≠ 0`. -/
theorem hermitePade_eq_smul_hermiteDen_and_num {K : Type*} [Field K] {k : ℕ} (f : Fin k → K⟦X⟧)
    (n : ℕ) (mVec : Fin k → ℕ) (hdet : hermiteHadamardDet f n mVec ≠ 0)
    {P : Fin k → K[X]} {Q : K[X]} (hPQ : IsHermitePadeApprox f n mVec P Q) :
    Q.eval 0 ≠ 0 ∧
      Q = (Q.eval 0 / hermiteHadamardDet f n mVec) • hermiteDenPoly f n mVec ∧
      ∀ j : Fin k, P j = (Q.eval 0 / hermiteHadamardDet f n mVec) • hermiteNumPoly f n mVec j := by
  set m := multiIndexOrder mVec
  set H := hermiteHadamardMatrix f n mVec
  have hHdet : H.det ≠ 0 := hdet
  let v : Fin (m + 1) → K := fun c ↦ Q.coeff (m - c.val)
  let c0 : K := Q.eval 0 / H.det
  let w : Fin (m + 1) → K := fun c ↦ v c - c0 * hermiteCofactor f n mVec c
  have hFv : ∀ i : HermiteRowIndex mVec,
      ∑ c : Fin (m + 1), hermiteFMatrix f n mVec i c * v c = 0 := by
    intro ⟨j, r⟩
    have hnj : hermiteNumDeg n mVec j + mVec j = n + m := hermiteNumDeg_add_mVec n mVec j
    let p : ℕ := hermiteNumDeg n mVec j + 1 + r.val
    have hp_le : p ≤ n + m := by have := r.isLt; omega
    have hp_gt : hermiteNumDeg n mVec j < p := by omega
    have hvan := hPQ.2.2.2 j p hp_le
    rw [map_sub, Polynomial.coeff_coe] at hvan
    have hPj0 : (P j).coeff p = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hPQ.2.2.1 j) hp_gt)
    rw [hPj0, sub_zero] at hvan
    have hmul : ((Q : K⟦X⟧) * f j).coeff p =
        ∑ c : Fin (m + 1), hermiteFMatrix f n mVec ⟨j, r⟩ c * v c := by
      rw [PowerSeries.coeff_mul]
      have hQdeg := hPQ.2.1
      have h1 : ∀ x ∈ Finset.antidiagonal p,
          ((Q : K⟦X⟧).coeff x.1) * (f j).coeff x.2 =
            ∑ c : Fin (m + 1),
              if m - c.val = x.1 then Q.coeff (m - c.val) * (f j).coeff x.2 else 0 := by
        intro x _
        rw [Polynomial.coeff_coe]
        by_cases hx : x.1 ≤ m
        · let c₀ : Fin (m + 1) := ⟨m - x.1, by omega⟩
          rw [Finset.sum_eq_single c₀]
          · have hsub : m - c₀.val = x.1 := by dsimp [c₀]; omega
            simp [hsub]
          · intro c _ hne
            have hne' : m - c.val ≠ x.1 := fun heq ↦ hne (by
              ext; dsimp [c₀]; have hc : c.val ≤ m := Nat.lt_succ_iff.mp c.isLt; omega)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg (not_le.mp hx)),
            zero_mul, Finset.sum_eq_zero]
          intro c _
          have hne' : m - c.val ≠ x.1 := fun h ↦ hx (by omega)
          simp [hne']
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hc : c.val ≤ m := Nat.lt_succ_iff.mp c.isLt
      have hidx : (n : ℤ) - (mVec j : ℤ) + 1 + (r.val : ℤ) + (c.val : ℤ) =
          (p : ℤ) + (c.val : ℤ) - (m : ℤ) := by
        have hnjZ : (hermiteNumDeg n mVec j : ℤ) + (mVec j : ℤ) = (n : ℤ) + (m : ℤ) := by
          exact_mod_cast hnj
        have hpZ : (p : ℤ) = (hermiteNumDeg n mVec j : ℤ) + 1 + (r.val : ℤ) := by
          push_cast [p]; rfl
        linarith
      rw [hermiteFMatrix_apply, hidx]
      by_cases hpc : m - c.val ≤ p
      · rw [Finset.sum_eq_single (m - c.val, p - (m - c.val))]
        · have hint : (p : ℤ) + (c.val : ℤ) - (m : ℤ) = ((p - (m - c.val) : ℕ) : ℤ) := by omega
          rw [hint, intCoeff_ofNat, mul_comm]
          simp [v]
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          have hne' : m - c.val ≠ x.1 := fun h ↦ hne (Prod.ext h.symm (by omega))
          simp [hne']
        · intro hnot
          exfalso; apply hnot
          rw [Finset.mem_antidiagonal]; omega
      · rw [Finset.sum_eq_zero]
        · have hneg : (p : ℤ) + (c.val : ℤ) - (m : ℤ) < 0 := by omega
          rw [intCoeff_of_neg _ hneg, zero_mul]
        · intro x hx
          rw [Finset.mem_antidiagonal] at hx
          have hne' : m - c.val ≠ x.1 := fun h ↦ hpc (by omega)
          simp [hne']
    rw [← hmul]
    exact hvan
  have hw_last : w (Fin.last m) = 0 := by
    dsimp [w, v, c0]
    have hsub : m - (Fin.last m).val = 0 := by simp
    change Q.coeff (m - (Fin.last m).val) -
      Q.eval 0 / H.det * hermiteCofactor f n mVec (Fin.last m) = 0
    rw [hsub, hermiteCofactor_last, Polynomial.coeff_zero_eq_eval_zero]
    have hHdet' : H.det = hermiteHadamardDet f n mVec := rfl
    rw [hHdet', div_mul_cancel₀ _ hdet, sub_self]
  have hHw : H.mulVec (fun c : Fin m ↦ w c.castSucc) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum_all : ∑ c : Fin (m + 1),
        hermiteFMatrix f n mVec ((hermiteRowEquiv mVec).symm i) c * w c = 0 := by
      have h1 := hFv ((hermiteRowEquiv mVec).symm i)
      have h2 := sum_hermiteCofactor_mul_hermiteFMatrix f n mVec ((hermiteRowEquiv mVec).symm i)
      calc
        ∑ c : Fin (m + 1), hermiteFMatrix f n mVec ((hermiteRowEquiv mVec).symm i) c * w c
            = (∑ c : Fin (m + 1), hermiteFMatrix f n mVec ((hermiteRowEquiv mVec).symm i) c * v c) -
                c0 * (∑ c : Fin (m + 1),
                  hermiteCofactor f n mVec c *
                    hermiteFMatrix f n mVec ((hermiteRowEquiv mVec).symm i) c) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              dsimp [w]; ring
        _ = 0 - c0 * 0 := by rw [h1, h2]
        _ = 0 := by ring
    rw [Fin.sum_univ_castSucc, hw_last, mul_zero, add_zero] at hsum_all
    exact hsum_all
  have hw_zero : ∀ c : Fin (m + 1), w c = 0 := by
    have hsub : (fun c : Fin m ↦ w c.castSucc) = 0 := by
      have hinv := congrArg (H⁻¹.mulVec) hHw
      have hunit : IsUnit H.det := isUnit_iff_ne_zero.mpr hHdet
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact hinv
    intro c
    refine Fin.lastCases hw_last (fun c₀ ↦ congrFun hsub c₀) c
  have hQ_eq : Q = c0 • hermiteDenPoly f n mVec := by
    ext d
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_hermiteDenPoly]
    by_cases hd : d ≤ m
    · let c₀ : Fin (m + 1) := ⟨m - d, by omega⟩
      rw [Finset.sum_eq_single c₀]
      · have hsub : m - c₀.val = d := by dsimp [c₀]; omega
        have hwc := hw_zero c₀
        dsimp [w, v] at hwc
        rw [hsub] at hwc
        simp only [m, hsub, ite_true]
        exact sub_eq_zero.mp hwc
      · intro c _ hne
        have hne' : multiIndexOrder mVec - c.val ≠ d := fun heq ↦ hne (by
          ext; dsimp [c₀]; have hc : c.val ≤ m := Nat.lt_succ_iff.mp c.isLt; omega)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPQ.2.1 (not_le.mp hd)),
        Finset.sum_eq_zero, mul_zero]
      intro c _
      have hne' : multiIndexOrder mVec - c.val ≠ d := fun h ↦ hd (by omega)
      simp [hne']
  have hQ0 : Q.eval 0 ≠ 0 := by
    intro h0
    apply hPQ.1
    rw [hQ_eq]
    have hc0 : c0 = 0 := by simp [c0, h0]
    rw [hc0, zero_smul]
  have hP_eq : ∀ j : Fin k, P j = c0 • hermiteNumPoly f n mVec j := by
    intro j
    ext p
    by_cases hp : p ≤ hermiteNumDeg n mVec j
    · have hp_le : p ≤ n + m := hp.trans (Nat.sub_le _ _)
      have h1 := hPQ.2.2.2 j p hp_le
      have h2 := coeff_mul_hermiteDenPoly_sub_hermiteNumPoly_eq_zero f n mVec j hp_le
      rw [map_sub, Polynomial.coeff_coe, sub_eq_zero] at h1 h2
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← h1, ← h2, hQ_eq]
      have hsmul' : (((c0 • hermiteDenPoly f n mVec : K[X]) : K⟦X⟧) * f j) =
          c0 • ((hermiteDenPoly f n mVec : K⟦X⟧) * f j) := by
        ext r
        simp [PowerSeries.coeff_mul, Finset.mul_sum]
      rw [hsmul', map_smul, smul_eq_mul]
    · have hlt : hermiteNumDeg n mVec j < p := not_le.mp hp
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hPQ.2.2.1 j) hlt),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_hermiteNumPoly_le f n mVec j) hlt), mul_zero]
  exact ⟨hQ0, hQ_eq, hP_eq⟩

/-- Corollary: over a field `K`, if `H_{n,\vec{m}}(f) ≠ 0`, then any Hermite–Padé approximant
`(P, Q)` is automatically a Hermite–Jacobi approximant. -/
theorem isHermiteJacobiApprox_of_isHermitePadeApprox_of_det_ne_zero {K : Type*} [Field K] {k : ℕ}
    (f : Fin k → K⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) (hdet : hermiteHadamardDet f n mVec ≠ 0)
    {P : Fin k → K[X]} {Q : K[X]} (hPQ : IsHermitePadeApprox f n mVec P Q) :
    IsHermiteJacobiApprox f n mVec P Q := by
  rcases hermitePade_eq_smul_hermiteDen_and_num f n mVec hdet hPQ with ⟨hQ0, hQ_eq, hP_eq⟩
  have hbase := isHermiteJacobiApprox_hermiteNumPoly_hermiteDenPoly f n mVec
    (isUnit_iff_ne_zero.mpr hdet)
  have hc0 : Q.eval 0 / hermiteHadamardDet f n mVec ≠ 0 := div_ne_zero hQ0 hdet
  have hscaled := hbase.smul hc0
  rwa [← hQ_eq, ← funext hP_eq] at hscaled

/-- **Existence of Hermite–Padé approximations (Problem A)** over any field `K`:
for every multi-index `(n, mVec)` and system `f : Fin k → K⟦X⟧`, there exists a solution
`(P, Q)` to Problem A. -/
theorem exists_isHermitePadeApprox {K : Type*} [Field K] {k : ℕ} (f : Fin k → K⟦X⟧) (n : ℕ)
    (mVec : Fin k → ℕ) :
    ∃ (P : Fin k → K[X]) (Q : K[X]), IsHermitePadeApprox f n mVec P Q := by
  set m := multiIndexOrder mVec
  let L : (Fin (m + 1) → K) →ₗ[K] (Fin m → K) :=
    Matrix.mulVecLin (fun (i : Fin m) (c : Fin (m + 1)) ↦
      hermiteFMatrix f n mVec ((hermiteRowEquiv mVec).symm i) c)
  have hrank : Module.finrank K (Fin m → K) < Module.finrank K (Fin (m + 1) → K) := by
    simp
  have hker_nontriv : ∃ v : Fin (m + 1) → K, v ≠ 0 ∧ L v = 0 := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      by_contra hv0
      exact hno v hv0 hv
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rcases hker_nontriv with ⟨v, hv0, hLv⟩
  let Q : K[X] := ∑ c : Fin (m + 1), Polynomial.C (v c) * Polynomial.X ^ (m - c.val)
  let P : Fin k → K[X] := fun j ↦
    ∑ p ∈ Finset.range (hermiteNumDeg n mVec j + 1),
      Polynomial.C (((Q : K⟦X⟧) * f j).coeff p) * Polynomial.X ^ p
  have hQ_coeff : ∀ d : ℕ, Q.coeff d =
      ∑ c : Fin (m + 1), if m - c.val = d then v c else 0 := by
    intro d
    dsimp [Q]
    rw [coeff_finset_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : m - c.val = d
    · simp [h]
    · simp [h, Ne.symm h]
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    apply hv0
    ext c
    have hc : c.val ≤ m := Nat.lt_succ_iff.mp c.isLt
    have hcd := congrArg (fun p : K[X] ↦ p.coeff (m - c.val)) hQ0
    rw [hQ_coeff, Polynomial.coeff_zero] at hcd
    rw [Finset.sum_eq_single c] at hcd
    · simpa using hcd
    · intro c' _ hne
      have hne' : m - c'.val ≠ m - c.val := fun heq ↦ hne (by
        ext; have hc' : c'.val ≤ m := Nat.lt_succ_iff.mp c'.isLt; omega)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_deg : Q.natDegree ≤ m := by
    dsimp [Q]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun c _ ↦ ?_⟩
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le _).trans (Nat.sub_le _ _))
  have hP_deg : ∀ j : Fin k, (P j).natDegree ≤ hermiteNumDeg n mVec j := by
    intro j
    dsimp [P]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun p hp ↦ ?_⟩
    rw [Finset.mem_range] at hp
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le _).trans (by omega))
  refine ⟨P, Q, hQ_ne, hQ_deg, hP_deg, fun j p hp ↦ ?_⟩
  rw [map_sub, Polynomial.coeff_coe]
  by_cases hpj : p ≤ hermiteNumDeg n mVec j
  · have hPcoeff : (P j).coeff p = ((Q : K⟦X⟧) * f j).coeff p := by
      dsimp [P]
      rw [coeff_finset_sum, Finset.sum_eq_single p]
      · simp
      · intro q _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hpj)) hnot
    rw [hPcoeff, sub_self]
  · have hlt : hermiteNumDeg n mVec j < p := not_le.mp hpj
    have hP0 : (P j).coeff p = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP_deg j) hlt)
    rw [hP0, sub_zero]
    have hnj : hermiteNumDeg n mVec j + mVec j = n + m := hermiteNumDeg_add_mVec n mVec j
    have hr_lt : p - hermiteNumDeg n mVec j - 1 < mVec j := by omega
    let r : Fin (mVec j) := ⟨p - hermiteNumDeg n mVec j - 1, hr_lt⟩
    let i : Fin m := hermiteRowEquiv mVec ⟨j, r⟩
    have hrow : ∑ c : Fin (m + 1), hermiteFMatrix f n mVec ⟨j, r⟩ c * v c = 0 := by
      have h0 : L v i = 0 := congrFun hLv i
      change Matrix.mulVec (fun i₀ c ↦
        hermiteFMatrix f n mVec ((hermiteRowEquiv mVec).symm i₀) c) v i = 0 at h0
      simpa [Matrix.mulVec, dotProduct, i] using h0
    rw [← hrow, PowerSeries.coeff_mul]
    have h1 : ∀ x ∈ Finset.antidiagonal p,
        ((Q : K⟦X⟧).coeff x.1) * (f j).coeff x.2 =
          ∑ c : Fin (m + 1), if m - c.val = x.1 then v c * (f j).coeff x.2 else 0 := by
      intro x _
      rw [Polynomial.coeff_coe, hQ_coeff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc : c.val ≤ m := Nat.lt_succ_iff.mp c.isLt
    have hidx : (n : ℤ) - (mVec j : ℤ) + 1 + (r.val : ℤ) + (c.val : ℤ) =
        (p : ℤ) + (c.val : ℤ) - (m : ℤ) := by
      have hnjZ : (hermiteNumDeg n mVec j : ℤ) + (mVec j : ℤ) = (n : ℤ) + (m : ℤ) := by
        exact_mod_cast hnj
      have hrZ : (r.val : ℤ) = (p : ℤ) - (hermiteNumDeg n mVec j : ℤ) - 1 := by
        dsimp [r]; omega
      linarith
    rw [hermiteFMatrix_apply, hidx]
    by_cases hpc : m - c.val ≤ p
    · rw [Finset.sum_eq_single (m - c.val, p - (m - c.val))]
      · have hint : (p : ℤ) + (c.val : ℤ) - (m : ℤ) = ((p - (m - c.val) : ℕ) : ℤ) := by omega
        simp [hint, mul_comm]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        have hne' : m - c.val ≠ x.1 := fun h ↦ hne (Prod.ext h.symm (by omega))
        simp [hne']
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_antidiagonal]; omega
    · rw [Finset.sum_eq_zero]
      · have hneg : (p : ℤ) + (c.val : ℤ) - (m : ℤ) < 0 := by omega
        rw [intCoeff_of_neg _ hneg, zero_mul]
      · intro x hx
        rw [Finset.mem_antidiagonal] at hx
        have hne' : m - c.val ≠ x.1 := fun h ↦ hpc (by omega)
        simp [hne']

end DeterminantalFormulas

/-! ### Section 3: Base Change and Real Coefficients -/

section BaseChange

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `hermiteFMatrix` commutes with ring homomorphisms applied to power series coefficients. -/
theorem hermiteFMatrix_map (φ : R →+* S) {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (i : HermiteRowIndex mVec) (c : Fin (multiIndexOrder mVec + 1)) :
    hermiteFMatrix (fun j ↦ PowerSeries.map φ (f j)) n mVec i c =
      φ (hermiteFMatrix f n mVec i c) := by
  simp [hermiteFMatrix]

/-- `hermiteHadamardDet` commutes with ring homomorphisms. -/
theorem hermiteHadamardDet_map (φ : R →+* S) {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ)
    (mVec : Fin k → ℕ) :
    hermiteHadamardDet (fun j ↦ PowerSeries.map φ (f j)) n mVec =
      φ (hermiteHadamardDet f n mVec) := by
  unfold hermiteHadamardDet
  have hM : hermiteHadamardMatrix (fun j ↦ PowerSeries.map φ (f j)) n mVec =
      RingHom.mapMatrix φ (hermiteHadamardMatrix f n mVec) := by
    ext i c
    simp [hermiteHadamardMatrix, hermiteFMatrix_map]
  rw [hM, ← RingHom.map_det]

/-- `hermiteCofactor` commutes with ring homomorphisms. -/
theorem hermiteCofactor_map (φ : R →+* S) {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ)
    (mVec : Fin k → ℕ) (c : Fin (multiIndexOrder mVec + 1)) :
    hermiteCofactor (fun j ↦ PowerSeries.map φ (f j)) n mVec c =
      φ (hermiteCofactor f n mVec c) := by
  unfold hermiteCofactor
  let M : Matrix (Fin (multiIndexOrder mVec)) (Fin (multiIndexOrder mVec)) R :=
    fun i₀ c₀ ↦ hermiteFMatrix f n mVec ((hermiteRowEquiv mVec).symm i₀) (c.succAbove c₀)
  have hM : (fun i₀ c₀ ↦ hermiteFMatrix (fun j ↦ PowerSeries.map φ (f j)) n mVec
      ((hermiteRowEquiv mVec).symm i₀) (c.succAbove c₀)) = RingHom.mapMatrix φ M := by
    ext i₀ c₀
    dsimp [M]
    rw [hermiteFMatrix_map]
    rfl
  rw [hM, ← RingHom.map_det]
  simp [M]

/-- `hermiteDenPoly` commutes with `Polynomial.map φ`. -/
theorem hermiteDenPoly_map (φ : R →+* S) {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) :
    hermiteDenPoly (fun j ↦ PowerSeries.map φ (f j)) n mVec =
      (hermiteDenPoly f n mVec).map φ := by
  rw [hermiteDenPoly_eq_sum, hermiteDenPoly_eq_sum, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [hermiteCofactor_map]

/-- `hermiteNumPoly` commutes with `Polynomial.map φ`. -/
theorem hermiteNumPoly_map (φ : R →+* S) {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) :
    hermiteNumPoly (fun i ↦ PowerSeries.map φ (f i)) n mVec j =
      (hermiteNumPoly f n mVec j).map φ := by
  rw [hermiteNumPoly_eq_sum, hermiteNumPoly_eq_sum, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, hermiteCofactor_map]
  congr 1
  unfold hermiteNumRow
  split_ifs with hle
  · rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp
  · simp

/-- `hermiteRemainderCoeff` commutes with ring homomorphisms. -/
theorem hermiteRemainderCoeff_map (φ : R →+* S) {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ)
    (mVec : Fin k → ℕ) (j : Fin k) (l : ℕ) :
    hermiteRemainderCoeff (fun i ↦ PowerSeries.map φ (f i)) n mVec j l =
      φ (hermiteRemainderCoeff f n mVec j l) := by
  unfold hermiteRemainderCoeff
  rw [det_hermiteBorderedMatrix, det_hermiteBorderedMatrix, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [hermiteCofactor_map]

/-- If a real power series system `f : Fin k → ℝ⟦X⟧` has a complex Hermite–Jacobi approximant
`(P, Q)` over `ℂ`, then rescaling `Q` to `Q(0) = 1` and taking real parts of all coefficients
yields a real Hermite–Jacobi approximant `(P_ℝ, Q_ℝ)` over `ℝ` with `Q_ℝ(0) = 1`. -/
theorem exists_real_hermiteJacobi_of_complex {k : ℕ} (f : Fin k → ℝ⟦X⟧) (n : ℕ)
    (mVec : Fin k → ℕ) {P : Fin k → ℂ[X]} {Q : ℂ[X]}
    (hPQ : IsHermiteJacobiApprox (fun j ↦ PowerSeries.map Complex.ofRealHom (f j)) n mVec P Q) :
    ∃ (Pℝ : Fin k → ℝ[X]) (Qℝ : ℝ[X]),
      IsHermiteJacobiApprox f n mVec Pℝ Qℝ ∧ Qℝ.eval 0 = 1 := by
  rw [isHermiteJacobiApprox_iff_field] at hPQ
  rcases hPQ with ⟨hQdeg, hPdeg, hQ0, hvan⟩
  let c : ℂ := (Q.eval 0)⁻¹
  let Q₁ : ℂ[X] := c • Q
  let P₁ : Fin k → ℂ[X] := fun j ↦ c • P j
  let Qℝ : ℝ[X] := ∑ d ∈ Finset.range (multiIndexOrder mVec + 1),
    Polynomial.C (Q₁.coeff d).re * Polynomial.X ^ d
  let Pℝ : Fin k → ℝ[X] := fun j ↦
    ∑ d ∈ Finset.range (hermiteNumDeg n mVec j + 1),
      Polynomial.C ((P₁ j).coeff d).re * Polynomial.X ^ d
  have hQ₁_deg : Q₁.natDegree ≤ multiIndexOrder mVec :=
    (Polynomial.natDegree_smul_le c Q).trans hQdeg
  have hP₁_deg : ∀ j, (P₁ j).natDegree ≤ hermiteNumDeg n mVec j :=
    fun j ↦ (Polynomial.natDegree_smul_le c (P j)).trans (hPdeg j)
  have hQℝ_coeff : ∀ d : ℕ, Qℝ.coeff d = (Q₁.coeff d).re := by
    intro d
    dsimp [Qℝ]
    rw [coeff_finset_sum]
    by_cases hd : d ≤ multiIndexOrder mVec
    · rw [Finset.sum_eq_single d]
      · simp
      · intro r _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) hnot
    · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt hQ₁_deg (not_le.mp hd)), Complex.zero_re]
      intro r hr
      rw [Finset.mem_range] at hr
      have hne' : d ≠ r := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hne']
  have hPℝ_coeff : ∀ j d, (Pℝ j).coeff d = ((P₁ j).coeff d).re := by
    intro j d
    dsimp [Pℝ]
    rw [coeff_finset_sum]
    by_cases hd : d ≤ hermiteNumDeg n mVec j
    · rw [Finset.sum_eq_single d]
      · simp
      · intro r _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) hnot
    · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hP₁_deg j) (not_le.mp hd)), Complex.zero_re]
      intro r hr
      rw [Finset.mem_range] at hr
      have hne' : d ≠ r := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hne']
  have hQℝ_deg : Qℝ.natDegree ≤ multiIndexOrder mVec := by
    dsimp [Qℝ]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun d hd ↦ ?_⟩
    rw [Finset.mem_range] at hd
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le _).trans (by omega))
  have hPℝ_deg : ∀ j, (Pℝ j).natDegree ≤ hermiteNumDeg n mVec j := by
    intro j
    dsimp [Pℝ]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun d hd ↦ ?_⟩
    rw [Finset.mem_range] at hd
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le _).trans (by omega))
  have hQℝ_0 : Qℝ.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQℝ_coeff]
    have hQ₁0 : Q₁.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [Q₁, c, Polynomial.eval_smul, inv_mul_cancel₀ hQ0]
    rw [hQ₁0, Complex.one_re]
  refine ⟨Pℝ, Qℝ, ?_, hQℝ_0⟩
  rw [isHermiteJacobiApprox_iff_field]
  refine ⟨hQℝ_deg, hPℝ_deg, by rw [hQℝ_0]; exact one_ne_zero, fun j l hl ↦ ?_⟩
  have h1 := hvan j l hl
  have h2 : ((Q₁ : ℂ⟦X⟧) * PowerSeries.map Complex.ofRealHom (f j) -
      (P₁ j : ℂ⟦X⟧)).coeff l = 0 := by
    have hsmul : ((Q₁ : ℂ⟦X⟧) * PowerSeries.map Complex.ofRealHom (f j) - (P₁ j : ℂ⟦X⟧)) =
        c • ((Q : ℂ⟦X⟧) * PowerSeries.map Complex.ofRealHom (f j) - (P j : ℂ⟦X⟧)) := by
      ext r
      simp [Q₁, P₁, PowerSeries.coeff_mul, Finset.mul_sum, mul_sub]
    rw [hsmul, map_smul, h1, smul_zero]
  have hre := congrArg Complex.re h2
  simp only [Complex.zero_re, map_sub, PowerSeries.coeff_mul, Polynomial.coeff_coe,
    PowerSeries.coeff_map, Complex.ofRealHom_eq_coe] at hre
  rw [map_sub, PowerSeries.coeff_mul, Polynomial.coeff_coe, ← hre]
  rw [Complex.sub_re, Complex.re_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Polynomial.coeff_coe, hQℝ_coeff]
    simp [Complex.mul_re]
  · exact hPℝ_coeff j l

end BaseChange

/-! ### Section 5: Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete witness: for `k = 1`, `n = 1`, `mVec = ![1]`, and the geometric series
`f₀(X) = ∑ X^l = (1 - X)⁻¹`, the Hadamard determinant `H_{1,(1)}(f)` equals `1 ≠ 0`. -/
theorem hermiteHadamardDet_geom_one_one :
    hermiteHadamardDet (R := ℝ) (fun _ : Fin 1 ↦ PowerSeries.mk (fun _ ↦ (1 : ℝ))) 1 ![1] = 1 := by
  unfold hermiteHadamardDet
  have hcard : multiIndexOrder (![1] : Fin 1 → ℕ) = 1 := by simp [multiIndexOrder]
  rw [Matrix.det_eq_elem_of_card_eq_one (by simp [hcard])]
  · simp only [hermiteHadamardMatrix, hermiteFMatrix_apply]
    let r := (hermiteRowEquiv (![1] : Fin 1 → ℕ)).symm ⟨0, by simp [hcard]⟩
    have h1 : r.1 = 0 := Fin.eq_zero r.1
    have hr1 : ∀ x : Fin 1, (![1] : Fin 1 → ℕ) x = 1 := fun x ↦ by fin_cases x; rfl
    have h2 : (r.2.val : ℤ) = 0 := by
      have hlt : r.2.val < 1 := lt_of_lt_of_eq r.2.isLt (hr1 r.1)
      have hz : r.2.val = 0 := by omega
      exact_mod_cast hz
    have hm : ((![1] : Fin 1 → ℕ) r.1 : ℤ) = 1 := by simp [h1]
    have hc :
        ((⟨0, by simp [hcard]⟩ : Fin (multiIndexOrder (![1] : Fin 1 → ℕ))).castSucc.val : ℤ) =
          0 := rfl
    change (PowerSeries.mk (fun _ ↦ (1 : ℝ))).intCoeff
      ((1 : ℤ) - ((![1] : Fin 1 → ℕ) r.1 : ℤ) + 1 + (r.2.val : ℤ) +
        ((⟨0, by simp [hcard]⟩ : Fin (multiIndexOrder (![1] : Fin 1 → ℕ))).castSucc.val : ℤ)) = 1
    rw [hm, h2, hc]
    norm_num
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, intCoeff_ofNat]
    simp

/-- Non-vacuity witness for `isHermiteJacobiApprox_hermiteNumPoly_hermiteDenPoly` on the
geometric series `(1 - X)⁻¹` with `k = 1, n = 1, mVec = ![1]`. -/
theorem isHermiteJacobiApprox_geom_one_one :
    IsHermiteJacobiApprox (fun _ : Fin 1 ↦ PowerSeries.mk (fun _ ↦ (1 : ℝ))) 1 ![1]
      (hermiteNumPoly (fun _ : Fin 1 ↦ PowerSeries.mk (fun _ ↦ (1 : ℝ))) 1 ![1])
      (hermiteDenPoly (fun _ : Fin 1 ↦ PowerSeries.mk (fun _ ↦ (1 : ℝ))) 1 ![1]) :=
  isHermiteJacobiApprox_hermiteNumPoly_hermiteDenPoly _ 1 ![1]
    (by rw [hermiteHadamardDet_geom_one_one]; exact isUnit_one)

end Witnesses

end PowerSeries
