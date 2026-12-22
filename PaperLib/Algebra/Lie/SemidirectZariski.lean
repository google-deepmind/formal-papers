module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import PaperLib.Algebra.Lie.JordanKronecker
public import PaperLib.Algebra.Lie.SpecialLinearSemidirect

import PaperLib.Algebra.Lie.SemidirectKrylov
import PaperLib.LinearAlgebra.Alternating.KroneckerPencil

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Zariski-Open Kronecker Density Machinery for $\mathfrak{sl}_n(K) \ltimes (K^n)^k$

This module develops the polynomial Zariski-open toolkit for
`SpecialLinearSemidirect (Fin n) (Fin k) K` over an algebraically closed field `K` of
characteristic zero, and proves Vorushilov's Theorem 1 (`1 ≤ n < k`):

1. **Homogeneous Sylvester resultant and polynomial-matrix determinant extraction**:
   `sylvesterMat`, `homogEval`, `evalHomog`, forward nonvanishing and algebraically-closed
   converse for `sylvesterMat`, and homogeneous determinant evaluation for polynomial matrices.
2. **Rational-map image avoidance and `MvPolynomial`-to-`IsKroneckerType` bridge**:
   `exists_mvPolynomial_vanish_rational`, `Coords`, `card_coords`, `coordsOf`, `coordsToPair`,
   `slEntryPoly`, `eval_slEntryPoly`, and `isKroneckerType_of_mvPolynomial`.
3. **Regime 1 (`1 ≤ n < k`)**: `isKroneckerType_of_lt_zariski` via the Sylvester resultant of two
   shifted `n × n` minors of `μ • W₀ + lam • W₁`.

## Source correspondence

Companion exposition
:
* `sylvesterMat`, `homogEval`, `map_sylvesterMat`,
  `exists_homogEval_ne_zero_of_det_sylvesterMat_ne_zero`,
  `det_sylvesterMat_ne_zero_of_no_common_root`, `evalHomog`, `evalHomog_eq_homogEval`,
  `evalHomog_one_lin`, `evalHomog_det`, `natDegree_det_le`, `evalHomog_matMul`,
  `natDegree_matMul_le`, `natDegree_linPoly_le`, `evalHomog_linMatPow`.
* `exists_mvPolynomial_vanish_rational`.
* `Coords`, `card_coords`, `coordsOf`, `coordsToPair`,
  `coordsOf_coordsToPair`, `coordsToPair_coordsOf`, `slEntryPoly`, `eval_slEntryPoly`,
  `isKroneckerType_of_mvPolynomial`.
* `isKroneckerType_of_lt_zariski`.
-/

public section

namespace PaperLib.SemidirectKronecker

open _root_.LieAlgebra _root_.LieAlgebra.SpecialLinearSemidirect PaperLib.LieAlgebra Matrix
open scoped Polynomial

/-! ### 1. Homogeneous Sylvester Resultant and Polynomial-Matrix Determinants -/

section SylvesterAndHomog

/-- Homogeneous degree-`D` Sylvester resultant matrix of two `(D + 1)`-tuples of coefficients. -/
def sylvesterMat {R : Type*} [CommRing R] (D : ℕ) (a b : Fin (D + 1) → R) :
    Matrix (Fin (2 * D)) (Fin (2 * D)) R :=
  Matrix.of fun r c ↦
    if hr : r.val < D then
      if h : r.val ≤ c.val ∧ c.val ≤ r.val + D then a ⟨c.val - r.val, by omega⟩ else 0
    else
      let s := r.val - D
      if h : s ≤ c.val ∧ c.val ≤ s + D then b ⟨c.val - s, by omega⟩ else 0

/-- Homogeneous degree-`D` evaluation `∑ j, a j * μ ^ j * lam ^ (D - j)`. -/
def homogEval {R : Type*} [CommRing R] (D : ℕ) (a : Fin (D + 1) → R) (μ lam : R) : R :=
  ∑ j : Fin (D + 1), a j * μ ^ j.val * lam ^ (D - j.val)

/-- Explicit sum formula for `homogEval`. -/
theorem homogEval_def {R : Type*} [CommRing R] (D : ℕ) (a : Fin (D + 1) → R) (μ lam : R) :
    homogEval D a μ lam = ∑ j : Fin (D + 1), a j * μ ^ j.val * lam ^ (D - j.val) := by
  rfl

/-- Functoriality of `sylvesterMat` under a ring homomorphism. -/
theorem map_sylvesterMat {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (D : ℕ) (a b : Fin (D + 1) → R) :
    (sylvesterMat D a b).map φ = sylvesterMat D (fun j ↦ φ (a j)) (fun j ↦ φ (b j)) := by
  ext r c
  simp only [Matrix.map_apply, sylvesterMat, Matrix.of_apply]
  split_ifs <;> simp

/-- If the Sylvester matrix `sylvesterMat D a b` has nonzero determinant (`1 ≤ D`), then
`homogEval D a` and `homogEval D b` have no common nonzero root `(μ, lam) ≠ (0, 0)`. -/
theorem exists_homogEval_ne_zero_of_det_sylvesterMat_ne_zero {K : Type*} [Field K]
    {D : ℕ} (hD : 1 ≤ D) {a b : Fin (D + 1) → K}
    (hdet : (sylvesterMat D a b).det ≠ 0) {μ lam : K} (hne : (μ, lam) ≠ (0, 0)) :
    homogEval D a μ lam ≠ 0 ∨ homogEval D b μ lam ≠ 0 := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨ha0, hb0⟩
  let v : Fin (2 * D) → K := fun c ↦ μ ^ c.val * lam ^ (2 * D - 1 - c.val)
  have hv_ne : v ≠ 0 := by
    intro hv0
    by_cases hμ : μ ≠ 0
    · have h := congrFun hv0 ⟨2 * D - 1, by omega⟩
      simp only [v, Nat.sub_self, pow_zero, mul_one, Pi.zero_apply] at h
      exact pow_ne_zero (2 * D - 1) hμ h
    · push Not at hμ
      have hlam : lam ≠ 0 := fun hl ↦ hne (Prod.ext hμ hl)
      have h := congrFun hv0 ⟨0, by omega⟩
      simp only [v, pow_zero, one_mul, Nat.sub_zero, Pi.zero_apply] at h
      exact pow_ne_zero (2 * D - 1) hlam h
  have hMv : sylvesterMat D a b *ᵥ v = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, sylvesterMat, Matrix.of_apply, Pi.zero_apply]
    have hrow : ∀ (s : ℕ) (hs : s < D) (f : Fin (D + 1) → K), homogEval D f μ lam = 0 →
        (∑ c : Fin (2 * D),
          (if h : s ≤ c.val ∧ c.val ≤ s + D then f ⟨c.val - s, by omega⟩ else 0) * v c) = 0 := by
      intro s hs f hf
      have hsum : (∑ c : Fin (2 * D),
          (if h : s ≤ c.val ∧ c.val ≤ s + D then f ⟨c.val - s, by omega⟩ else 0) * v c) =
          μ ^ s * lam ^ (D - 1 - s) * homogEval D f μ lam := by
        rw [homogEval, Finset.mul_sum]
        symm
        apply Finset.sum_bij_ne_zero (fun j _ _ ↦ (⟨s + j.val, by omega⟩ : Fin (2 * D)))
        · intro _ _ _; exact Finset.mem_univ _
        · intro j₁ _ _ j₂ _ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
        · intro c _ hne
          have hc : s ≤ c.val ∧ c.val ≤ s + D := by
            by_contra h; exact hne (by simp [h])
          refine ⟨⟨c.val - s, by omega⟩, Finset.mem_univ _, ?_, by ext; dsimp; omega⟩
          intro h0
          apply hne
          simp only [hc, and_self, ↓reduceDIte]
          dsimp only [v]
          have hpow : 2 * D - 1 - c.val = (D - 1 - s) + (D - (c.val - s)) := by omega
          have hμpow : μ ^ c.val = μ ^ s * μ ^ (c.val - s) := by
            rw [← pow_add, Nat.add_sub_of_le hc.1]
          rw [hμpow, hpow, pow_add]
          calc f ⟨c.val - s, by omega⟩ *
                (μ ^ s * μ ^ (c.val - s) * (lam ^ (D - 1 - s) * lam ^ (D - (c.val - s))))
              = μ ^ s * lam ^ (D - 1 - s) *
                (f ⟨c.val - s, by omega⟩ * μ ^ (c.val - s) * lam ^ (D - (c.val - s))) := by ring
            _ = 0 := h0
        · intro j _ _
          have hc : s ≤ s + j.val ∧ s + j.val ≤ s + D := by omega
          simp only [hc, and_self, ↓reduceDIte]
          dsimp only [v]
          have hsub : s + j.val - s = j.val := by omega
          have hpow : 2 * D - 1 - (s + j.val) = (D - 1 - s) + (D - j.val) := by omega
          have hj : (⟨s + j.val - s, by omega⟩ : Fin (D + 1)) = j := Fin.ext hsub
          rw [hj, pow_add, hpow, pow_add]
          ring
      rw [hsum, hf, mul_zero]
    split_ifs with hr
    · exact hrow r.val hr a ha0
    · exact hrow (r.val - D) (by omega) b hb0
  have hunit : IsUnit (sylvesterMat D a b).det := isUnit_iff_ne_zero.mpr hdet
  have hv0 : v = 0 := by
    have hmul := congrArg ((sylvesterMat D a b)⁻¹ *ᵥ ·) hMv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact hmul
  exact hv_ne hv0

/-- Over an algebraically closed field `K`, if `homogEval D a` and `homogEval D b` (`1 ≤ D`) have
no common nonzero root `(μ, lam) ≠ (0, 0)`, then `(sylvesterMat D a b).det ≠ 0`. -/
theorem det_sylvesterMat_ne_zero_of_no_common_root {K : Type*} [Field K] [IsAlgClosed K]
    {D : ℕ} (hD : 1 ≤ D) {a b : Fin (D + 1) → K}
    (hno : ∀ μ lam : K, (μ, lam) ≠ (0, 0) →
      homogEval D a μ lam ≠ 0 ∨ homogEval D b μ lam ≠ 0) :
    (sylvesterMat D a b).det ≠ 0 := by
  classical
  intro hdet
  have hdetT : (sylvesterMat D a b)ᵀ.det = 0 := by rw [Matrix.det_transpose, hdet]
  obtain ⟨w, hw_ne, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  let P : K[X] := ∑ r : Fin D, Polynomial.C (w ⟨r.val, by omega⟩) * Polynomial.X ^ r.val
  let Q : K[X] := ∑ s : Fin D, Polynomial.C (w ⟨D + s.val, by omega⟩) * Polynomial.X ^ s.val
  let F : K[X] := ∑ j : Fin (D + 1), Polynomial.C (a j) * Polynomial.X ^ j.val
  let G : K[X] := ∑ j : Fin (D + 1), Polynomial.C (b j) * Polynomial.X ^ j.val
  have hcoeff_fin : ∀ (m : ℕ) (f : Fin m → K) (k : ℕ),
      (∑ i : Fin m, Polynomial.C (f i) * Polynomial.X ^ i.val).coeff k =
        if h : k < m then f ⟨k, h⟩ else 0 := by
    intro m f k
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro i _ hne
        have hne' : k ≠ i.val := fun h ↦ hne (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Finset.sum_eq_zero
      intro i _
      have hne : k ≠ i.val := by omega
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  have hPF_QG : P * F + Q * G = 0 := by
    ext k
    rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
    by_cases hk : k < 2 * D
    · have hrow := congrFun hMw ⟨k, hk⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sylvesterMat,
        Matrix.of_apply, Pi.zero_apply] at hrow
      have h1 : (∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * F.coeff x.2) =
          ∑ r : Fin D, (if h : r.val ≤ k ∧ k ≤ r.val + D then a ⟨k - r.val, by omega⟩ else 0) *
            w ⟨r.val, by omega⟩ := by
        have hsum : (∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * F.coeff x.2) =
            ∑ i ∈ Finset.range (k + 1), P.coeff i * F.coeff (k - i) :=
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ P.coeff i * F.coeff j) k
        rw [hsum]
        symm
        apply Finset.sum_bij_ne_zero (fun r _ _ ↦ r.val)
        · intro r _ hr
          rw [Finset.mem_range]
          split_ifs at hr with h
          · omega
          · simp at hr
        · intro r₁ _ _ r₂ _ _ h; exact Fin.ext h
        · intro i hi hne
          rw [Finset.mem_range] at hi
          have hiD : i < D := by
            by_contra h
            have h0 : P.coeff i = 0 := by dsimp only [P]; rw [hcoeff_fin]; simp [h]
            exact hne (by rw [h0, zero_mul])
          refine ⟨⟨i, hiD⟩, Finset.mem_univ _, ?_, rfl⟩
          have hki : k - i < D + 1 := by
            by_contra h
            have h0 : F.coeff (k - i) = 0 := by dsimp only [F]; rw [hcoeff_fin]; simp [h]
            exact hne (by rw [h0, mul_zero])
          have hcond : i ≤ k ∧ k ≤ i + D := by omega
          simp only [hcond, and_self, ↓reduceDIte]
          dsimp only [P, F] at hne
          rw [hcoeff_fin D _ i, hcoeff_fin (D + 1) a (k - i)] at hne
          simp only [hiD, hki, ↓reduceDIte] at hne
          rw [mul_comm]; exact hne
        · intro r _ hr
          split_ifs at hr with h
          · have hlt : k - r.val < D + 1 := by omega
            simp only [h, and_self, ↓reduceDIte]
            dsimp only [P, F]
            rw [hcoeff_fin D _ r.val, hcoeff_fin (D + 1) a (k - r.val)]
            simp only [r.isLt, hlt, ↓reduceDIte]
            ring
          · simp at hr
      have h2 : (∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * G.coeff x.2) =
          ∑ s : Fin D, (if h : s.val ≤ k ∧ k ≤ s.val + D then b ⟨k - s.val, by omega⟩ else 0) *
            w ⟨D + s.val, by omega⟩ := by
        have hsum : (∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * G.coeff x.2) =
            ∑ i ∈ Finset.range (k + 1), Q.coeff i * G.coeff (k - i) :=
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Q.coeff i * G.coeff j) k
        rw [hsum]
        symm
        apply Finset.sum_bij_ne_zero (fun s _ _ ↦ s.val)
        · intro s _ hs
          rw [Finset.mem_range]
          split_ifs at hs with h
          · omega
          · simp at hs
        · intro s₁ _ _ s₂ _ _ h; exact Fin.ext h
        · intro i hi hne
          rw [Finset.mem_range] at hi
          have hiD : i < D := by
            by_contra h
            have h0 : Q.coeff i = 0 := by dsimp only [Q]; rw [hcoeff_fin]; simp [h]
            exact hne (by rw [h0, zero_mul])
          refine ⟨⟨i, hiD⟩, Finset.mem_univ _, ?_, rfl⟩
          have hki : k - i < D + 1 := by
            by_contra h
            have h0 : G.coeff (k - i) = 0 := by dsimp only [G]; rw [hcoeff_fin]; simp [h]
            exact hne (by rw [h0, mul_zero])
          have hcond : i ≤ k ∧ k ≤ i + D := by omega
          simp only [hcond, and_self, ↓reduceDIte]
          dsimp only [Q, G] at hne
          rw [hcoeff_fin D _ i, hcoeff_fin (D + 1) b (k - i)] at hne
          simp only [hiD, hki, ↓reduceDIte] at hne
          rw [mul_comm]; exact hne
        · intro s _ hs
          split_ifs at hs with h
          · have hlt : k - s.val < D + 1 := by omega
            simp only [h, and_self, ↓reduceDIte]
            dsimp only [Q, G]
            rw [hcoeff_fin D _ s.val, hcoeff_fin (D + 1) b (k - s.val)]
            simp only [s.isLt, hlt, ↓reduceDIte]
            ring
          · simp at hs
      rw [h1, h2]
      have hsplit := Fin.sum_univ_add (a := D) (b := D)
        (f := fun r : Fin (D + D) ↦
          (if hr : r.val < D then
            if h : r.val ≤ k ∧ k ≤ r.val + D then a ⟨k - r.val, by omega⟩ else 0
          else
            if h : r.val - D ≤ k ∧ k ≤ r.val - D + D then b ⟨k - (r.val - D), by omega⟩ else 0) *
          w ⟨r.val, by omega⟩)
      have hsum_eq : (∑ r : Fin (2 * D),
          (if hr : r.val < D then
            if h : r.val ≤ k ∧ k ≤ r.val + D then a ⟨k - r.val, by omega⟩ else 0
          else
            if h : r.val - D ≤ k ∧ k ≤ r.val - D + D then b ⟨k - (r.val - D), by omega⟩ else 0) *
          w r) =
          (∑ r : Fin D, (if h : r.val ≤ k ∧ k ≤ r.val + D then a ⟨k - r.val, by omega⟩ else 0) *
            w ⟨r.val, by omega⟩) +
          (∑ s : Fin D, (if h : s.val ≤ k ∧ k ≤ s.val + D then b ⟨k - s.val, by omega⟩ else 0) *
            w ⟨D + s.val, by omega⟩) := by
        let e2 : Fin (D + D) ≃ Fin (2 * D) := finCongr (by omega)
        rw [← Equiv.sum_comp e2]
        have hstep : (∑ r : Fin (D + D),
            (if hr : (e2 r).val < D then
              if h : (e2 r).val ≤ k ∧ k ≤ (e2 r).val + D then a ⟨k - (e2 r).val, by omega⟩ else 0
            else
              if h : (e2 r).val - D ≤ k ∧ k ≤ (e2 r).val - D + D then
                b ⟨k - ((e2 r).val - D), by omega⟩
              else 0) * w (e2 r)) =
            (∑ r : Fin (D + D),
              (if hr : r.val < D then
                if h : r.val ≤ k ∧ k ≤ r.val + D then a ⟨k - r.val, by omega⟩ else 0
              else
                if h : r.val - D ≤ k ∧ k ≤ r.val - D + D then
                  b ⟨k - (r.val - D), by omega⟩
                else 0) * w ⟨r.val, by omega⟩) := by
          apply Finset.sum_congr rfl
          intro r _
          have he2 : e2 r = ⟨r.val, by omega⟩ := Fin.ext (by simp [e2])
          simp only [he2]
        rw [hstep, hsplit]
        congr 1
        · apply Finset.sum_congr rfl
          intro r _
          simp only [Fin.val_castAdd, r.isLt, ↓reduceDIte]
        · apply Finset.sum_congr rfl
          intro s _
          have hge : ¬(D + s.val < D) := by omega
          simp only [Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left]
      exact hsum_eq.symm.trans hrow
    · have hzero1 : (∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * F.coeff x.2) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_antidiagonal] at hx
        by_cases h1 : x.1 < D
        · have h2 : ¬(x.2 < D + 1) := by omega
          dsimp only [F]; rw [hcoeff_fin (D + 1) a x.2]; simp [h2]
        · dsimp only [P]; rw [hcoeff_fin D _ x.1]; simp [h1]
      have hzero2 : (∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * G.coeff x.2) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_antidiagonal] at hx
        by_cases h1 : x.1 < D
        · have h2 : ¬(x.2 < D + 1) := by omega
          dsimp only [G]; rw [hcoeff_fin (D + 1) b x.2]; simp [h2]
        · dsimp only [Q]; rw [hcoeff_fin D _ x.1]; simp [h1]
      rw [hzero1, hzero2, add_zero]
  have hPQ_ne : P ≠ 0 ∨ Q ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hw_ne
    ext r
    by_cases hr : r.val < D
    · have h := congrArg (fun p : K[X] ↦ p.coeff r.val) hboth.1
      dsimp only [P] at h
      rw [hcoeff_fin, Polynomial.coeff_zero] at h
      simpa [hr] using h
    · have hrlt := r.isLt
      have hs : r.val - D < D := by omega
      have h := congrArg (fun p : K[X] ↦ p.coeff (r.val - D)) hboth.2
      dsimp only [Q] at h
      rw [hcoeff_fin, Polynomial.coeff_zero] at h
      have hr' : (⟨D + (r.val - D), by omega⟩ : Fin (2 * D)) = r := Fin.ext (by dsimp; omega)
      simpa [hs, hr'] using h
  have hEval : ∀ (f : Fin (D + 1) → K) (t : K),
      (∑ j : Fin (D + 1), Polynomial.C (f j) * Polynomial.X ^ j.val).eval t =
        homogEval D f t 1 := by
    intro f t
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp [homogEval]
  have hno_top : a ⟨D, Nat.lt_succ_self D⟩ ≠ 0 ∨ b ⟨D, Nat.lt_succ_self D⟩ ≠ 0 := by
    have h10 := hno 1 0 (by simp)
    have htop : ∀ f : Fin (D + 1) → K, homogEval D f 1 0 = f ⟨D, Nat.lt_succ_self D⟩ := by
      intro f
      rw [homogEval, Finset.sum_eq_single ⟨D, Nat.lt_succ_self D⟩]
      · simp
      · intro j _ hne
        have hpos : D - j.val ≠ 0 := by
          have := j.isLt; intro h0; apply hne; ext; dsimp; omega
        simp [zero_pow hpos]
      · intro h; exact absurd (Finset.mem_univ _) h
    simpa [htop] using h10
  have hcontra : ∀ (a₁ b₁ : Fin (D + 1) → K) (P₁ Q₁ F₁ G₁ : K[X]),
      a₁ ⟨D, Nat.lt_succ_self D⟩ ≠ 0 →
      (∀ k, F₁.coeff k = if h : k < D + 1 then a₁ ⟨k, h⟩ else 0) →
      (∀ t, F₁.eval t = homogEval D a₁ t 1) →
      (∀ t, G₁.eval t = homogEval D b₁ t 1) →
      (∀ k, D ≤ k → Q₁.coeff k = 0) →
      P₁ * F₁ + Q₁ * G₁ = 0 →
      (P₁ ≠ 0 ∨ Q₁ ≠ 0) →
      (∀ t : K, homogEval D a₁ t 1 ≠ 0 ∨ homogEval D b₁ t 1 ≠ 0) → False := by
    intro a₁ b₁ P₁ Q₁ F₁ G₁ haD hFcoeff hFeval hGeval hQdeg hrel hne_pq hno1
    have hF_ne : F₁ ≠ 0 := by
      intro h0
      have h := hFcoeff D
      rw [h0, Polynomial.coeff_zero] at h
      simp only [Nat.lt_succ_self, ↓reduceDIte] at h
      exact haD h.symm
    have hF_natDeg : F₁.natDegree = D := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        rw [hFcoeff]; simp [show ¬(k < D + 1) by omega]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [hFcoeff]; simpa using haD
    have hQ_ne : Q₁ ≠ 0 := by
      intro hQ0
      rw [hQ0, zero_mul, add_zero] at hrel
      have hP0 : P₁ = 0 := (mul_eq_zero.mp hrel).resolve_right hF_ne
      exact hne_pq.elim (fun h ↦ h hP0) (fun h ↦ h hQ0)
    have hQ_lt : Q₁.natDegree < D := by
      by_contra hge
      push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne (hQdeg _ hge)
    let H : K[X] := EuclideanDomain.gcd F₁ G₁
    have hH_ne : H ≠ 0 := fun h0 ↦ hF_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left F₁ G₁))
    by_cases hHdeg : H.natDegree = 0
    · have hH_unit : IsUnit H := by
        rw [Polynomial.isUnit_iff_degree_eq_zero]
        exact (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp hHdeg).antisymm
          (Polynomial.zero_le_degree_iff.mpr hH_ne)
      obtain ⟨u, hu⟩ := hH_unit
      have hcop : IsCoprime F₁ G₁ := by
        refine ⟨(u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdA F₁ G₁,
          (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdB F₁ G₁, ?_⟩
        have hgab := EuclideanDomain.gcd_eq_gcd_ab F₁ G₁
        change H = _ at hgab
        rw [← hu] at hgab
        have hmul := congrArg (fun p : K[X] ↦ ((u⁻¹ : K[X]ˣ) : K[X]) * p) hgab
        simp only [Units.inv_mul] at hmul
        calc (((u⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcdA F₁ G₁) * F₁ +
              (((u⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcdB F₁ G₁) * G₁
            = ((u⁻¹ : K[X]ˣ) : K[X]) *
                (F₁ * EuclideanDomain.gcdA F₁ G₁ + G₁ * EuclideanDomain.gcdB F₁ G₁) := by ring
          _ = 1 := hmul.symm
      have hdvd : F₁ ∣ Q₁ * G₁ := ⟨-P₁, by linear_combination hrel⟩
      have hdvdQ : F₁ ∣ Q₁ := hcop.dvd_of_dvd_mul_right hdvd
      have hle : F₁.natDegree ≤ Q₁.natDegree := Polynomial.natDegree_le_of_dvd hdvdQ hQ_ne
      omega
    · have hdeg_ne : H.degree ≠ 0 := by
        intro h0
        exact hHdeg (Polynomial.natDegree_eq_of_degree_eq_some h0)
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root H hdeg_ne
      have hFt : F₁.eval t = 0 := by
        obtain ⟨R₁, hR₁⟩ := EuclideanDomain.gcd_dvd_left F₁ G₁
        rw [hR₁, Polynomial.eval_mul, Polynomial.IsRoot.def.mp ht, zero_mul]
      have hGt : G₁.eval t = 0 := by
        obtain ⟨R₂, hR₂⟩ := EuclideanDomain.gcd_dvd_right F₁ G₁
        rw [hR₂, Polynomial.eval_mul, Polynomial.IsRoot.def.mp ht, zero_mul]
      rw [hFeval] at hFt; rw [hGeval] at hGt
      exact (hno1 t).elim (fun h ↦ h hFt) (fun h ↦ h hGt)
  rcases hno_top with haD | hbD
  · exact hcontra a b P Q F G haD (hcoeff_fin (D + 1) a) (hEval a) (hEval b)
      (fun k hk ↦ by rw [hcoeff_fin]; simp [show ¬(k < D) by omega])
      hPF_QG hPQ_ne (fun t ↦ hno t 1 (by simp))
  · exact hcontra b a Q P G F hbD (hcoeff_fin (D + 1) b) (hEval b) (hEval a)
      (fun k hk ↦ by rw [hcoeff_fin]; simp [show ¬(k < D) by omega])
      (by linear_combination hPF_QG) hPQ_ne.symm (fun t ↦ (hno t 1 (by simp)).symm)

/-! #### Homogeneous Evaluation of Polynomial Matrices -/

/-- Homogeneous degree-`d` evaluation of a univariate polynomial `p : R[X]` at `(μ, lam)`. -/
def evalHomog {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) (μ lam : R) : R :=
  ∑ j : Fin (d + 1), p.coeff j.val * μ ^ j.val * lam ^ (d - j.val)

/-- `evalHomog` coincides with `homogEval` applied to the polynomial coefficients. -/
theorem evalHomog_eq_homogEval {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) (μ lam : R) :
    evalHomog d p μ lam = homogEval d (fun j ↦ p.coeff j.val) μ lam := by
  rfl

private lemma evalHomog_add {R : Type*} [CommRing R] (d : ℕ) (p q : R[X]) (μ lam : R) :
    evalHomog d (p + q) μ lam = evalHomog d p μ lam + evalHomog d q μ lam := by
  simp only [evalHomog, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]

private lemma evalHomog_intCast_mul {R : Type*} [CommRing R] (d : ℕ) (z : ℤ) (p : R[X])
    (μ lam : R) :
    evalHomog d ((z : R[X]) * p) μ lam = (z : R) * evalHomog d p μ lam := by
  simp only [evalHomog, Polynomial.coeff_intCast_mul, Finset.mul_sum, mul_assoc]

private lemma evalHomog_sum {R ι : Type*} [CommRing R] (s : Finset ι) (d : ℕ) (f : ι → R[X])
    (μ lam : R) :
    evalHomog d (∑ i ∈ s, f i) μ lam = ∑ i ∈ s, evalHomog d (f i) μ lam := by
  classical
  induction s using Finset.induction with
  | empty => simp [evalHomog]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, evalHomog_add, ih, Finset.sum_insert ha]

private lemma evalHomog_zero_deg {R : Type*} [CommRing R] {p : R[X]} (μ lam : R) :
    evalHomog 0 p μ lam = p.coeff 0 := by
  simp [evalHomog]

/-- Degree-1 homogeneous evaluation of `C b + C a * X` equals `μ * a + lam * b`. -/
theorem evalHomog_one_lin {R : Type*} [CommRing R] (a b μ lam : R) :
    evalHomog 1 (Polynomial.C b + Polynomial.C a * Polynomial.X) μ lam = μ * a + lam * b := by
  simp [evalHomog, Fin.sum_univ_two]
  ring

private lemma evalHomog_mul {R : Type*} [CommRing R] {d₁ d₂ : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) (μ lam : R) :
    evalHomog (d₁ + d₂) (p * q) μ lam = evalHomog d₁ p μ lam * evalHomog d₂ q μ lam := by
  have hp0 : ∀ i, d₁ < i → p.coeff i = 0 := fun i hi ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hi)
  have hq0 : ∀ j, d₂ < j → q.coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hj)
  rw [evalHomog, evalHomog, evalHomog, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hstep : (∑ k : Fin (d₁ + d₂ + 1),
      (p * q).coeff k.val * μ ^ k.val * lam ^ (d₁ + d₂ - k.val)) =
      ∑ k : Fin (d₁ + d₂ + 1), ∑ x ∈ Finset.antidiagonal k.val,
        (p.coeff x.1 * q.coeff x.2) * μ ^ k.val * lam ^ (d₁ + d₂ - k.val) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.coeff_mul, Finset.sum_mul, Finset.sum_mul]
  rw [hstep]
  have hfib : (∑ ij : Fin (d₁ + 1) × Fin (d₂ + 1),
      p.coeff ij.1.val * μ ^ ij.1.val * lam ^ (d₁ - ij.1.val) *
        (q.coeff ij.2.val * μ ^ ij.2.val * lam ^ (d₂ - ij.2.val))) =
      ∑ k : Fin (d₁ + d₂ + 1), ∑ ij ∈ Finset.univ.filter (fun ij : Fin (d₁ + 1) × Fin (d₂ + 1) ↦
        ij.1.val + ij.2.val = k.val),
        p.coeff ij.1.val * μ ^ ij.1.val * lam ^ (d₁ - ij.1.val) *
          (q.coeff ij.2.val * μ ^ ij.2.val * lam ^ (d₂ - ij.2.val)) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun ij : Fin (d₁ + 1) × Fin (d₂ + 1) ↦
        (⟨ij.1.val + ij.2.val, by omega⟩ : Fin (d₁ + d₂ + 1)))
      (fun _ _ ↦ Finset.mem_univ _) _
  rw [Finset.univ_product_univ, hfib]
  apply Finset.sum_congr rfl
  intro k _
  symm
  apply Finset.sum_bij_ne_zero (fun ij _ _ ↦ (ij.1.val, ij.2.val))
  · intro ij hij _
    rw [Finset.mem_filter] at hij
    exact Finset.mem_antidiagonal.mpr hij.2
  · intro ij₁ _ _ ij₂ _ _ h
    exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    have hx1 : x.1 ≤ d₁ := by
      by_contra h; exact hne (by rw [hp0 x.1 (by omega), zero_mul, zero_mul, zero_mul])
    have hx2 : x.2 ≤ d₂ := by
      by_contra h; exact hne (by rw [hq0 x.2 (by omega), mul_zero, zero_mul, zero_mul])
    refine ⟨(⟨x.1, by omega⟩, ⟨x.2, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, ?_, rfl⟩
    intro h0
    apply hne
    have hpow : d₁ + d₂ - k.val = (d₁ - x.1) + (d₂ - x.2) := by omega
    rw [hpow, ← hx, pow_add, pow_add]
    calc p.coeff x.1 * q.coeff x.2 * (μ ^ x.1 * μ ^ x.2) * (lam ^ (d₁ - x.1) * lam ^ (d₂ - x.2))
        = p.coeff x.1 * μ ^ x.1 * lam ^ (d₁ - x.1) *
            (q.coeff x.2 * μ ^ x.2 * lam ^ (d₂ - x.2)) := by ring
      _ = 0 := h0
  · intro ij hij _
    rw [Finset.mem_filter] at hij
    have hpow : d₁ + d₂ - k.val = (d₁ - ij.1.val) + (d₂ - ij.2.val) := by omega
    rw [hpow, ← hij.2, pow_add, pow_add]
    ring

private lemma evalHomog_prod {R ι : Type*} [CommRing R] (s : Finset ι)
    (deg : ι → ℕ) (f : ι → R[X]) (hf : ∀ i ∈ s, (f i).natDegree ≤ deg i) (μ lam : R) :
    evalHomog (∑ i ∈ s, deg i) (∏ i ∈ s, f i) μ lam =
      ∏ i ∈ s, evalHomog (deg i) (f i) μ lam := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, Finset.prod_empty, evalHomog, Fin.sum_univ_one]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hdeg_s : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, deg i :=
      (Polynomial.natDegree_prod_le s f).trans
        (Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [evalHomog_mul (hf a (Finset.mem_insert_self a s)) hdeg_s,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Homogeneous evaluation commutes with determinants of row-degree-bounded polynomial matrices. -/
theorem evalHomog_det {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (M : Matrix ι ι R[X]) (hM : ∀ i j, (M i j).natDegree ≤ deg i) (μ lam : R) :
    evalHomog (∑ i, deg i) M.det μ lam =
      (Matrix.of fun i j ↦ evalHomog (deg i) (M i j) μ lam).det := by
  rw [← Matrix.det_transpose M, ← Matrix.det_transpose (Matrix.of _),
    Matrix.det_apply', Matrix.det_apply', evalHomog_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [evalHomog_intCast_mul]
  congr 1
  exact evalHomog_prod Finset.univ deg (fun i ↦ M i (σ i)) (fun i _ ↦ hM i (σ i)) μ lam

/-- Determinant degree bound for a row-degree-bounded polynomial matrix. -/
theorem natDegree_det_le {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (M : Matrix ι ι R[X]) (hM : ∀ i j, (M i j).natDegree ≤ deg i) :
    M.det.natDegree ≤ ∑ i, deg i := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  simp only [Matrix.transpose_apply]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hsign : ((Equiv.Perm.sign σ : ℤ) : R[X]).natDegree ≤ 0 := by
    simp [Polynomial.natDegree_intCast]
  calc ((Equiv.Perm.sign σ : ℤ) : R[X]).natDegree + (∏ i, M i (σ i)).natDegree
      ≤ 0 + ∑ i, deg i :=
        Nat.add_le_add hsign
          ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hM i (σ i)))
    _ = ∑ i, deg i := Nat.zero_add _

/-- Homogeneous evaluation commutes with multiplication of degree-bounded polynomial matrices. -/
theorem evalHomog_matMul {R ι κ ν : Type*} [CommRing R] [Fintype κ]
    {d₁ d₂ : ℕ} (A : Matrix ι κ R[X]) (B : Matrix κ ν R[X])
    (hA : ∀ i l, (A i l).natDegree ≤ d₁) (hB : ∀ l j, (B l j).natDegree ≤ d₂) (μ lam : R) :
    (Matrix.of fun i j ↦ evalHomog (d₁ + d₂) ((A * B) i j) μ lam) =
      (Matrix.of fun i l ↦ evalHomog d₁ (A i l) μ lam) *
        (Matrix.of fun l j ↦ evalHomog d₂ (B l j) μ lam) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, evalHomog_sum]
  apply Finset.sum_congr rfl
  intro l _
  exact evalHomog_mul (hA i l) (hB l j) μ lam

/-- Entrywise degree bound for the product of two degree-bounded polynomial matrices. -/
theorem natDegree_matMul_le {R ι κ ν : Type*} [CommRing R] [Fintype κ]
    {d₁ d₂ : ℕ} (A : Matrix ι κ R[X]) (B : Matrix κ ν R[X])
    (hA : ∀ i l, (A i l).natDegree ≤ d₁) (hB : ∀ l j, (B l j).natDegree ≤ d₂) (i : ι) (j : ν) :
    ((A * B) i j).natDegree ≤ d₁ + d₂ := by
  rw [Matrix.mul_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ ↦ ?_
  exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add (hA i l) (hB l j))

/-- A linear polynomial `C b + C a * X` has natural degree at most `1`. -/
theorem natDegree_linPoly_le {R : Type*} [CommRing R] (a b : R) :
    (Polynomial.C b + Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_X_le])

/-- Degree bound and homogeneous evaluation for powers of a linear matrix pencil `X₁ + X₀ * X`. -/
theorem evalHomog_linMatPow {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (X₀ X₁ : Matrix ι ι R) (r : ℕ) :
    let Xp : Matrix ι ι R[X] := Matrix.of fun i j ↦
      Polynomial.C (X₁ i j) + Polynomial.C (X₀ i j) * Polynomial.X
    (∀ i j, ((Xp ^ r) i j).natDegree ≤ r) ∧
      ∀ μ lam : R,
        (Matrix.of fun i j ↦ evalHomog r ((Xp ^ r) i j) μ lam) = (μ • X₀ + lam • X₁) ^ r := by
  intro Xp
  have hXp_deg : ∀ i j, (Xp i j).natDegree ≤ 1 := fun i j ↦ natDegree_linPoly_le (X₀ i j) (X₁ i j)
  have hXp_ev : ∀ μ lam : R,
      (Matrix.of fun i j ↦ evalHomog 1 (Xp i j) μ lam) = μ • X₀ + lam • X₁ := by
    intro μ lam; ext i j
    simp [Xp, evalHomog_one_lin]
  induction r with
  | zero =>
    refine ⟨fun i j ↦ ?_, fun μ lam ↦ ?_⟩
    · simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    · ext i j
      simp only [pow_zero, Matrix.of_apply, Matrix.one_apply, evalHomog_zero_deg]
      split_ifs <;> simp
  | succ r ih =>
    rcases ih with ⟨hdeg, hev⟩
    refine ⟨fun i j ↦ ?_, fun μ lam ↦ ?_⟩
    · rw [pow_succ]
      exact natDegree_matMul_le (Xp ^ r) Xp hdeg hXp_deg i j
    · rw [pow_succ, pow_succ]
      have hmul := evalHomog_matMul (Xp ^ r) Xp hdeg hXp_deg μ lam
      rw [hmul, hev μ lam, hXp_ev μ lam]

end SylvesterAndHomog

/-! ### 2. Rational-Map Image Avoidance and `MvPolynomial`-to-`IsKroneckerType` Bridge -/

section RationalAvoidAndBridge

/-- **Rational-map image avoidance**: given `num : κ → MvPolynomial ι K` and
`den : MvPolynomial ι K` over a field `K` with `Fintype.card ι < Fintype.card κ`, there exists a
nonzero polynomial `P : MvPolynomial κ K` vanishing at every point
`fun j ↦ eval t (num j) / eval t den` where `eval t den ≠ 0`. -/
theorem exists_mvPolynomial_vanish_rational {K ι κ : Type*} [Field K]
    [Fintype ι] [Fintype κ]
    (hlt : Fintype.card ι < Fintype.card κ)
    (num : κ → MvPolynomial ι K) (den : MvPolynomial ι K) :
    ∃ P : MvPolynomial κ K, P ≠ 0 ∧
      ∀ t : ι → K, MvPolynomial.eval t den ≠ 0 →
        MvPolynomial.eval (fun j ↦ MvPolynomial.eval t (num j) / MvPolynomial.eval t den) P =
          0 := by
  classical
  set M := Fintype.card ι
  set D := Fintype.card κ
  have hDpos : 1 ≤ D := by omega
  let dmax : ℕ := max 1 (max den.totalDegree (Finset.univ.sup fun j : κ ↦ (num j).totalDegree))
  have hdmax_pos : 1 ≤ dmax := le_max_left _ _
  have hden_deg : den.totalDegree ≤ dmax := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnum_deg : ∀ j : κ, (num j).totalDegree ≤ dmax := fun j ↦
    le_trans (Finset.le_sup (f := fun j : κ ↦ (num j).totalDegree) (Finset.mem_univ j))
      (le_trans (le_max_right _ _) (le_max_right _ _))
  let C : ℕ := D * dmax
  have hCpos : 1 ≤ C := Nat.mul_pos hDpos hdmax_pos
  let N : ℕ := C ^ M
  let B : ℕ := C * N
  let Φ : (κ → Fin (N + 1)) → MvPolynomial ι K := fun e ↦
    (∏ j : κ, num j ^ (e j).val) * den ^ (D * N - ∑ j : κ, (e j).val)
  have hsum_le : ∀ e : κ → Fin (N + 1), ∑ j : κ, (e j).val ≤ D * N := fun e ↦ by
    calc ∑ j : κ, (e j).val ≤ ∑ _j : κ, N :=
        Finset.sum_le_sum fun j _ ↦ Nat.lt_succ_iff.mp (e j).isLt
      _ = D * N := by simp [D]
  have hΦ_deg : ∀ e : κ → Fin (N + 1), (Φ e).totalDegree ≤ B := fun e ↦ by
    dsimp only [Φ]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (∏ j : κ, num j ^ (e j).val).totalDegree ≤ (∑ j : κ, (e j).val) * dmax := by
      have hprod_deg : ∀ s : Finset κ,
          (∏ j ∈ s, num j ^ (e j).val).totalDegree ≤ ∑ j ∈ s, (num j ^ (e j).val).totalDegree := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
      refine (hprod_deg Finset.univ).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦
        (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hnum_deg j))
    have h2 : (den ^ (D * N - ∑ j : κ, (e j).val)).totalDegree ≤
        (D * N - ∑ j : κ, (e j).val) * dmax :=
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hden_deg)
    have hle := hsum_le e
    calc (∏ j : κ, num j ^ (e j).val).totalDegree +
            (den ^ (D * N - ∑ j : κ, (e j).val)).totalDegree
        ≤ (∑ j : κ, (e j).val) * dmax + (D * N - ∑ j : κ, (e j).val) * dmax :=
          Nat.add_le_add h1 h2
      _ = ((∑ j : κ, (e j).val) + (D * N - ∑ j : κ, (e j).val)) * dmax := (add_mul _ _ _).symm
      _ = D * N * dmax := by rw [Nat.add_sub_of_le hle]
      _ = B := by dsimp only [B, C]; ring
  let L : ((κ → Fin (N + 1)) → K) →ₗ[K] ((ι → Fin (B + 1)) → K) :=
    { toFun := fun c α ↦
        (∑ e : κ → Fin (N + 1), MvPolynomial.C (c e) * Φ e).coeff
          (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).val)
      map_add' := fun c₁ c₂ ↦ by
        ext α
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib,
          AddMonoidAlgebra.coeff_add]
        rfl
      map_smul' := fun a c ↦ by
        ext α
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, mul_assoc,
          ← Finset.mul_sum, MvPolynomial.coeff_C_mul] }
  have hdim_lt : Module.finrank K ((ι → Fin (B + 1)) → K) <
      Module.finrank K ((κ → Fin (N + 1)) → K) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    have hB1 : B + 1 ≤ C * (N + 1) := by dsimp only [B]; nlinarith
    have hpow1 : (B + 1) ^ M ≤ (C * (N + 1)) ^ M := Nat.pow_le_pow_left hB1 M
    have hpow2 : (C * (N + 1)) ^ M = N * (N + 1) ^ M := by rw [mul_pow]
    have hpow3 : N * (N + 1) ^ M < (N + 1) ^ (M + 1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self N) (pow_pos (Nat.succ_pos N) M)
    have hpow4 : (N + 1) ^ (M + 1) ≤ (N + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.succ_le_of_lt hlt)
    exact lt_of_le_of_lt (hpow1.trans_eq hpow2) (lt_of_lt_of_le hpow3 hpow4)
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let H : MvPolynomial ι K := ∑ e : κ → Fin (N + 1), MvPolynomial.C (c e) * Φ e
  have hH_zero : H = 0 := by
    ext m
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases hm : ∀ i : ι, m i ≤ B
    · have hL := congrFun (LinearMap.mem_ker.mp hc_mem) (fun i ↦ ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      have heq : (Finsupp.equivFunOnFinite.symm fun i : ι ↦ (⟨m i, Nat.lt_succ_of_le (hm i)⟩ :
          Fin (B + 1)).val) = m := by ext i; rfl
      simpa [L, H, heq] using hL
    · push Not at hm
      obtain ⟨i₀, hi₀⟩ := hm
      have hH_deg : H.totalDegree ≤ B := by
        have hsum_deg : ∀ s : Finset (κ → Fin (N + 1)),
            (∑ e ∈ s, MvPolynomial.C (c e) * Φ e).totalDegree ≤ B := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            have ha_deg : (MvPolynomial.C (c a) * Φ a).totalDegree ≤ B := by
              refine (MvPolynomial.totalDegree_mul _ _).trans ?_
              simp [hΦ_deg a]
            exact (MvPolynomial.totalDegree_add _ _).trans (max_le ha_deg ih)
        exact hsum_deg Finset.univ
      by_contra hne
      have hmem : m ∈ H.support := MvPolynomial.mem_support_iff.mpr hne
      have hle_tot : m.sum (fun _ k ↦ k) ≤ H.totalDegree :=
        Finset.le_sup (f := fun s : ι →₀ ℕ ↦ s.sum fun _ k ↦ k) hmem
      have hi_le : m i₀ ≤ m.sum (fun _ k ↦ k) := by
        by_cases h0 : m i₀ = 0
        · omega
        · exact Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr h0)
      omega
  let P : MvPolynomial κ K :=
    ∑ e : κ → Fin (N + 1), MvPolynomial.C (c e) * ∏ j : κ, MvPolynomial.X j ^ (e j).val
  have hP_ne : P ≠ 0 := by
    have hex : ∃ e₀, c e₀ ≠ 0 := by
      by_contra h; push Not at h; exact hc_ne (funext h)
    obtain ⟨e₀, he₀⟩ := hex
    intro hP0
    let m₀ : κ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ (e₀ j).val
    have hcoeff := congrArg (fun p : MvPolynomial κ K ↦ p.coeff m₀) hP0
    rw [AddMonoidAlgebra.coeff_zero] at hcoeff
    have hprod_mon : ∀ e : κ → Fin (N + 1),
        (∏ j : κ, (MvPolynomial.X j : MvPolynomial κ K) ^ (e j).val) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ (e j).val) 1 := fun e ↦ by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _
        (Finset.subset_univ _)]
      · rfl
      · intro _ _; simp
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, hprod_mon,
      MvPolynomial.coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single e₀] at hcoeff
    · simp only [m₀, ↓reduceIte, mul_one] at hcoeff
      exact he₀ hcoeff
    · intro e _ hne
      have hm_ne : (Finsupp.equivFunOnFinite.symm fun j : κ ↦ (e j).val) ≠ m₀ := by
        intro heq
        apply hne
        ext j
        exact congrArg (fun f : κ →₀ ℕ ↦ f j) heq
      simp [hm_ne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨P, hP_ne, fun t hden ↦ ?_⟩
  set δ := MvPolynomial.eval t den
  have hδ : δ ≠ 0 := hden
  have hmul : δ ^ (D * N) *
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval t (num j) / δ) P = MvPolynomial.eval t H := by
    simp only [P, H, Φ, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have hle := hsum_le e
    have hprod_div : (∏ j : κ, (MvPolynomial.eval t (num j) / δ) ^ (e j).val) =
        (∏ j : κ, MvPolynomial.eval t (num j) ^ (e j).val) / δ ^ (∑ j : κ, (e j).val) := by
      simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod_div]
    have hpow_split :
        δ ^ (D * N) = δ ^ (∑ j : κ, (e j).val) * δ ^ (D * N - ∑ j : κ, (e j).val) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow_split]
    have hδp : δ ^ (∑ j : κ, (e j).val) ≠ 0 := pow_ne_zero _ hδ
    field_simp [hδp]
    ring
  rw [hH_zero, map_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hδ)

/-- Coordinate index type for a dual point `(X, W) ∈ sl (Fin n) K × Matrix (Fin k) (Fin n) K`,
dropping the redundant `(0, 0)` diagonal entry of `X` determined by `X.trace = 0`. -/
abbrev Coords (n k : ℕ) (hn : 1 ≤ n) :=
  Sum {p : Fin n × Fin n // p ≠ (⟨0, hn⟩, ⟨0, hn⟩)} (Fin k × Fin n)

/-- Cardinality of the coordinate index type `Coords n k hn`. -/
theorem card_coords (n k : ℕ) (hn : 1 ≤ n) :
    Fintype.card (Coords n k hn) = (n * n - 1) + k * n := by
  classical
  simp only [Coords, Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_unique]

/-- Extract the `Coords n k hn` coordinate vector of `(X, W)` (for `1 ≤ n`). -/
def coordsOf {K : Type*} {n k : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin n) K) (W : Matrix (Fin k) (Fin n) K) :
    ({p : Fin n × Fin n // p ≠ (⟨0, hn⟩, ⟨0, hn⟩)} ⊕ (Fin k × Fin n)) → K :=
  Sum.elim (fun p ↦ X p.val.1 p.val.2) (fun q ↦ W q.1 q.2)

/-- Coordinate evaluation on the left (`sl_n`) summand. -/
@[simp]
theorem coordsOf_inl {K : Type*} {n k : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin n) K) (W : Matrix (Fin k) (Fin n) K)
    (p : {p : Fin n × Fin n // p ≠ (⟨0, hn⟩, ⟨0, hn⟩)}) :
    coordsOf hn X W (Sum.inl p) = X p.val.1 p.val.2 := by
  rfl

/-- Coordinate evaluation on the right (`W`) summand. -/
@[simp]
theorem coordsOf_inr {K : Type*} {n k : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin n) K) (W : Matrix (Fin k) (Fin n) K)
    (q : Fin k × Fin n) :
    coordsOf hn X W (Sum.inr q) = W q.1 q.2 := by
  rfl

/-- Reconstruct `(X, W) ∈ sl (Fin n) K × Matrix (Fin k) (Fin n) K` from a coordinate vector. -/
def coordsToPair {K : Type*} [CommRing K] {n k : ℕ} (hn : 1 ≤ n)
    (c : ({p : Fin n × Fin n // p ≠ (⟨0, hn⟩, ⟨0, hn⟩)} ⊕ (Fin k × Fin n)) → K) :
    SpecialLinear.sl (Fin n) K × Matrix (Fin k) (Fin n) K :=
  (⟨Matrix.of fun i j : Fin n ↦
      if h : (i, j) = (⟨0, hn⟩, ⟨0, hn⟩) then
        -∑ m ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).attach,
          c (Sum.inl ⟨(m.val, m.val),
            fun heq ↦ (Finset.mem_erase.mp m.property).1 (Prod.mk.inj heq).1⟩)
      else c (Sum.inl ⟨(i, j), h⟩), by
    change Matrix.trace (Matrix.of fun i j : Fin n ↦ _) = 0
    rw [Matrix.trace, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    simp only [Matrix.diag, Matrix.of_apply, ↓reduceDIte]
    have hrest : (∑ m ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
        if h : (m, m) = (⟨0, hn⟩, ⟨0, hn⟩) then
          -∑ m' ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).attach,
            c (Sum.inl ⟨(m'.val, m'.val),
              fun heq ↦ (Finset.mem_erase.mp m'.property).1 (Prod.mk.inj heq).1⟩)
        else c (Sum.inl ⟨(m, m), h⟩)) =
        ∑ m ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).attach,
          c (Sum.inl ⟨(m.val, m.val),
            fun heq ↦ (Finset.mem_erase.mp m.property).1 (Prod.mk.inj heq).1⟩) := by
      rw [← Finset.sum_attach (Finset.univ.erase (⟨0, hn⟩ : Fin n))]
      apply Finset.sum_congr rfl
      intro m _
      have hne : (m.val, m.val) ≠ (⟨0, hn⟩, ⟨0, hn⟩) := fun h ↦
        (Finset.mem_erase.mp m.property).1 (Prod.mk.inj h).1
      simp [hne]
    rw [hrest, neg_add_cancel]⟩,
   Matrix.of fun r s ↦ c (Sum.inr (r, s)))

/-- `coordsToPair` and `coordsOf` are right-inverses on coordinate vectors. -/
theorem coordsOf_coordsToPair {K : Type*} [CommRing K] {n k : ℕ} (hn : 1 ≤ n)
    (c : ({p : Fin n × Fin n // p ≠ (⟨0, hn⟩, ⟨0, hn⟩)} ⊕ (Fin k × Fin n)) → K) :
    coordsOf hn (coordsToPair hn c).1.val (coordsToPair hn c).2 = c := by
  ext x
  rcases x with ⟨⟨i, j⟩, hne⟩ | ⟨r, s⟩
  · simp only [coordsOf, coordsToPair, Sum.elim_inl, Matrix.of_apply]
    split_ifs with h
    · exact absurd h hne
    · rfl
  · simp [coordsOf, coordsToPair]

/-- `coordsToPair` and `coordsOf` are left-inverses on traceless pairs `(X, W)`. -/
theorem coordsToPair_coordsOf {K : Type*} [CommRing K] {n k : ℕ} (hn : 1 ≤ n)
    (X : SpecialLinear.sl (Fin n) K) (W : Matrix (Fin k) (Fin n) K) :
    coordsToPair hn (coordsOf hn X.val W) = (X, W) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · ext i j
    simp only [coordsToPair, Matrix.of_apply]
    split_ifs with h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      have htr : X.val.trace = 0 := X.property
      rw [Matrix.trace, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))] at htr
      simp only [Matrix.diag] at htr
      have hsum : (∑ m ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).attach,
          coordsOf hn X.val W
            (Sum.inl ⟨(m.val, m.val),
              fun heq ↦ (Finset.mem_erase.mp m.property).1 (Prod.mk.inj heq).1⟩)) =
          ∑ m ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), X.val m m := by
        rw [← Finset.sum_attach (Finset.univ.erase (⟨0, hn⟩ : Fin n)) (fun m ↦ X.val m m)]
        rfl
      rw [hsum]
      linear_combination -htr
    · rfl
  · ext r s; rfl

/-- Symbolic `(i, j)`-entry of a traceless `n × n` matrix in `MvPolynomial`. -/
noncomputable def slEntryPoly {K : Type*} [CommRing K] {n k : ℕ} (hn : 1 ≤ n)
    (side : Bool) (i j : Fin n) :
    MvPolynomial
      (({p : Fin n × Fin n // p ≠ (⟨0, hn⟩, ⟨0, hn⟩)} ⊕ (Fin k × Fin n)) ⊕
       ({p : Fin n × Fin n // p ≠ (⟨0, hn⟩, ⟨0, hn⟩)} ⊕ (Fin k × Fin n))) K :=
  if h : (i, j) = (⟨0, hn⟩, ⟨0, hn⟩) then
    -∑ m ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).attach,
      MvPolynomial.X (if side then
        Sum.inr (Sum.inl ⟨(m.val, m.val),
          fun heq ↦ (Finset.mem_erase.mp m.property).1 (Prod.mk.inj heq).1⟩)
      else
        Sum.inl (Sum.inl ⟨(m.val, m.val),
          fun heq ↦ (Finset.mem_erase.mp m.property).1 (Prod.mk.inj heq).1⟩))
  else
    MvPolynomial.X (if side then Sum.inr (Sum.inl ⟨(i, j), h⟩) else Sum.inl (Sum.inl ⟨(i, j), h⟩))

/-- Evaluating `slEntryPoly` at `(coordsOf X₀ W₀, coordsOf X₁ W₁)` recovers `X₀ i j` or `X₁ i j`. -/
theorem eval_slEntryPoly {K : Type*} [CommRing K] {n k : ℕ} (hn : 1 ≤ n)
    (X₀ X₁ : SpecialLinear.sl (Fin n) K) (W₀ W₁ : Matrix (Fin k) (Fin n) K)
    (side : Bool) (i j : Fin n) :
    MvPolynomial.eval (Sum.elim (coordsOf hn X₀.val W₀) (coordsOf hn X₁.val W₁))
      (slEntryPoly hn side i j) = if side then X₁.val i j else X₀.val i j := by
  dsimp only [slEntryPoly]
  by_cases h : (i, j) = (⟨0, hn⟩, ⟨0, hn⟩)
  · simp only [h, ↓reduceDIte]
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, map_neg, map_sum, MvPolynomial.eval_X,
        Sum.elim_inl, coordsOf]
      have htr : X₀.val.trace = 0 := X₀.property
      rw [Matrix.trace, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))] at htr
      simp only [Matrix.diag] at htr
      rw [Finset.sum_attach (Finset.univ.erase (⟨0, hn⟩ : Fin n)) (fun m ↦ X₀.val m m)]
      linear_combination -htr
    · simp only [↓reduceIte, map_neg, map_sum, MvPolynomial.eval_X, Sum.elim_inr,
        Sum.elim_inl, coordsOf]
      have htr : X₁.val.trace = 0 := X₁.property
      rw [Matrix.trace, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))] at htr
      simp only [Matrix.diag] at htr
      rw [Finset.sum_attach (Finset.univ.erase (⟨0, hn⟩ : Fin n)) (fun m ↦ X₁.val m m)]
      linear_combination -htr
  · simp only [h, ↓reduceDIte]
    cases side <;> simp [coordsOf]

private lemma trace_mul_single_one' {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (i j : ι) :
    (M * Matrix.single i j (1 : R)).trace = M j i := by
  rw [Matrix.trace, Finset.sum_eq_single j]
  · simp [Matrix.diag, Matrix.mul_apply, Matrix.single]
  · intro _ _ hk; simp [Matrix.diag, Matrix.mul_apply, Matrix.single, hk.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Master Bridge**: if a nonzero polynomial `P` in the coordinate variables of two dual points
`(X₀, W₀)` and `(X₁, W₁)` ensures that `finrank K (SlRaisKer K (μ • W₀ + lam • W₁)
(μ • X₀ + lam • X₁))` is constant equal to `r` for all `(μ, lam) ≠ (0, 0)`, then
`SpecialLinearSemidirect (Fin n) (Fin k) K` is of Kronecker type. -/
theorem isKroneckerType_of_mvPolynomial
    (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] {n k : ℕ} (hn : 1 ≤ n)
    (P : MvPolynomial
      (({p : Fin n × Fin n // p ≠ (⟨0, hn⟩, ⟨0, hn⟩)} ⊕ (Fin k × Fin n)) ⊕
       ({p : Fin n × Fin n // p ≠ (⟨0, hn⟩, ⟨0, hn⟩)} ⊕ (Fin k × Fin n))) K)
    (hP_ne : P ≠ 0) (r : ℕ)
    (hconst : ∀ (X₀ X₁ : SpecialLinear.sl (Fin n) K) (W₀ W₁ : Matrix (Fin k) (Fin n) K),
      MvPolynomial.eval (Sum.elim (coordsOf hn X₀.val W₀) (coordsOf hn X₁.val W₁)) P ≠ 0 →
      ∀ μ lam : K, (μ, lam) ≠ (0, 0) →
        Module.finrank K (SlRaisKer K (μ • W₀ + lam • W₁) (μ • X₀.val + lam • X₁.val)) = r) :
    IsKroneckerType K (SpecialLinearSemidirect (Fin n) (Fin k) K) := by
  classical
  let _inst : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let L := SpecialLinearSemidirect (Fin n) (Fin k) K
  let coordW : Fin k × Fin n → L := fun q ↦
    inl (Fin n) (Fin k) K (fun r' c' ↦ if r' = q.1 ∧ c' = q.2 then 1 else 0)
  let coordX : Fin n × Fin n → L := fun p ↦
    if h : p.1 = p.2 then
      (n : K)⁻¹ • ∑ m : Fin n, inr (Fin n) (Fin k) K (SpecialLinear.singleSubSingle p.1 m 1)
    else
      inr (Fin n) (Fin k) K (SpecialLinear.single p.2 p.1 (Ne.symm h) 1)
  have hdual_W : ∀ (Y : SpecialLinear.sl (Fin n) K) (W : Matrix (Fin k) (Fin n) K)
      (q : Fin k × Fin n), dualPairing Y (rowCovectors W) (coordW q) = W q.1 q.2 := by
    intro Y W q
    simp only [coordW, dualPairing_apply, inl_right, ZeroMemClass.coe_zero, Matrix.mul_zero,
      Matrix.trace_zero, zero_add, inl_left, dotProduct, rowCovectors_apply]
    rw [Finset.sum_eq_single q.1]
    · rw [Finset.sum_eq_single q.2]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r' _ hr'; exact Finset.sum_eq_zero fun c _ ↦ by simp [hr']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdual_X : ∀ (Y : SpecialLinear.sl (Fin n) K) (W : Matrix (Fin k) (Fin n) K)
      (p : Fin n × Fin n), dualPairing Y (rowCovectors W) (coordX p) = Y.val p.1 p.2 := by
    intro Y W p
    dsimp only [coordX]
    split_ifs with h
    · rw [map_smul, map_sum, smul_eq_mul]
      have hterm : ∀ m : Fin n,
          dualPairing Y (rowCovectors W)
            (inr (Fin n) (Fin k) K (SpecialLinear.singleSubSingle p.1 m 1)) =
            Y.val p.1 p.1 - Y.val m m := fun m ↦ by
        simp only [dualPairing_apply, inr_right, inr_left, Pi.zero_apply, dotProduct_zero,
          Finset.sum_const_zero, add_zero, SpecialLinear.val_singleSubSingle, Matrix.mul_sub,
          Matrix.trace_sub, trace_mul_single_one']
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have htr : ∑ m : Fin n, Y.val m m = 0 := Y.property
      rw [htr, sub_zero, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega)), h]
    · simp only [dualPairing_apply, inr_right, inr_left, Pi.zero_apply, dotProduct_zero,
        Finset.sum_const_zero, add_zero, SpecialLinear.val_single, trace_mul_single_one']
  let coordSingle : ({p : Fin n × Fin n // p ≠ (⟨0, hn⟩, ⟨0, hn⟩)} ⊕ (Fin k × Fin n)) → L :=
    Sum.elim (fun p ↦ coordX p.val) coordW
  let coordPair :
      (({p : Fin n × Fin n // p ≠ (⟨0, hn⟩, ⟨0, hn⟩)} ⊕ (Fin k × Fin n)) ⊕
       ({p : Fin n × Fin n // p ≠ (⟨0, hn⟩, ⟨0, hn⟩)} ⊕ (Fin k × Fin n))) → L × L :=
    Sum.elim (fun v ↦ (coordSingle v, 0)) (fun v ↦ (0, coordSingle v))
  let Q : SymmetricAlgebra K (L × L) :=
    MvPolynomial.aeval (fun v ↦ SymmetricAlgebra.ι K (L × L) (coordPair v)) P
  have hQ_eval : ∀ (X₀ X₁ : SpecialLinear.sl (Fin n) K) (W₀ W₁ : Matrix (Fin k) (Fin n) K),
      SymmetricAlgebra.lift
        ((dualPairing X₀ (rowCovectors W₀)).coprod (dualPairing X₁ (rowCovectors W₁))) Q =
        MvPolynomial.eval (Sum.elim (coordsOf hn X₀.val W₀) (coordsOf hn X₁.val W₁)) P := by
    intro X₀ X₁ W₀ W₁
    let f := (SymmetricAlgebra.lift
      ((dualPairing X₀ (rowCovectors W₀)).coprod (dualPairing X₁ (rowCovectors W₁)))).comp
      (MvPolynomial.aeval (fun v ↦ SymmetricAlgebra.ι K (L × L) (coordPair v)))
    change f P = _
    have hf : f = MvPolynomial.aeval
        (Sum.elim (coordsOf hn X₀.val W₀) (coordsOf hn X₁.val W₁)) := by
      apply MvPolynomial.algHom_ext
      intro v
      dsimp only [f]
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, SymmetricAlgebra.lift_ι_apply,
        MvPolynomial.aeval_X]
      rcases v with (⟨p, hp⟩ | q) | (⟨p, hp⟩ | q)
      · simp only [coordPair, coordSingle, coordsOf, LinearMap.coprod_apply, Sum.elim_inl,
          map_zero, add_zero, hdual_X]
      · simp only [coordPair, coordSingle, coordsOf, LinearMap.coprod_apply, Sum.elim_inl,
          Sum.elim_inr, map_zero, add_zero, hdual_W]
      · simp only [coordPair, coordSingle, coordsOf, LinearMap.coprod_apply, Sum.elim_inr,
          Sum.elim_inl, map_zero, zero_add, hdual_X]
      · simp only [coordPair, coordSingle, coordsOf, LinearMap.coprod_apply, Sum.elim_inr,
          map_zero, zero_add, hdual_W]
    rw [hf, MvPolynomial.aeval_eq_eval₂Hom]
    rfl
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    apply hP_ne
    apply MvPolynomial.funext
    intro c
    rw [map_zero]
    let p₀ := coordsToPair hn (fun v ↦ c (Sum.inl v))
    let p₁ := coordsToPair hn (fun v ↦ c (Sum.inr v))
    have hc_eq : Sum.elim (coordsOf hn p₀.1.val p₀.2) (coordsOf hn p₁.1.val p₁.2) = c := by
      ext v
      cases v with
      | inl v => exact congrFun (coordsOf_coordsToPair hn (fun u ↦ c (Sum.inl u))) v
      | inr v => exact congrFun (coordsOf_coordsToPair hn (fun u ↦ c (Sum.inr u))) v
    rw [← hc_eq, ← hQ_eval p₀.1 p₁.1 p₀.2 p₁.2, hQ0, map_zero]
  rw [isKroneckerType_def]
  refine ⟨Q, hQ_ne, fun x a hxa ↦ ?_⟩
  let eDual := dualEquivCharZero (Fin n) (Fin k) K
  let p₀ := eDual.symm x
  let p₁ := eDual.symm a
  let X₀ := p₀.1
  let W₀ : Matrix (Fin k) (Fin n) K := Matrix.of p₀.2
  let X₁ := p₁.1
  let W₁ : Matrix (Fin k) (Fin n) K := Matrix.of p₁.2
  have hx_eq : x = dualPairing X₀ (rowCovectors W₀) := by
    have h := eDual.apply_symm_apply x
    rw [dualEquivCharZero_apply] at h
    have hW : rowCovectors W₀ = p₀.2 := by ext j i; simp [rowCovectors_apply, W₀]
    rw [hW]
    exact h.symm
  have ha_eq : a = dualPairing X₁ (rowCovectors W₁) := by
    have h := eDual.apply_symm_apply a
    rw [dualEquivCharZero_apply] at h
    have hW : rowCovectors W₁ = p₁.2 := by ext j i; simp [rowCovectors_apply, W₁]
    rw [hW]
    exact h.symm
  have hP_val : MvPolynomial.eval (Sum.elim (coordsOf hn X₀.val W₀) (coordsOf hn X₁.val W₁)) P ≠
      0 := by
    rw [← hQ_eval X₀ X₁ W₀ W₁, ← hx_eq, ← ha_eq]; exact hxa
  have hcard : (Fintype.card (Fin n) : K) ≠ 0 := by
    rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr (by omega)
  apply PaperLib.KroneckerPencil.exists_pureKronecker_of_const_finrank_ker
    x.isAlt_kirillovForm a.isAlt_kirillovForm (r := r)
  intro μ lam hne
  have hcomb : μ • x.kirillovForm + lam • a.kirillovForm =
      (dualPairing (μ • X₀ + lam • X₁) (rowCovectors (μ • W₀ + lam • W₁))).kirillovForm := by
    have hrow_lin : rowCovectors (μ • W₀ + lam • W₁) =
        μ • rowCovectors W₀ + lam • rowCovectors W₁ := by
      ext j i; simp [rowCovectors_apply]
    have hpair : dualPairing (μ • X₀ + lam • X₁) (rowCovectors (μ • W₀ + lam • W₁)) =
        μ • x + lam • a := by
      rw [hrow_lin, dualPairing_add, dualPairing_smul, dualPairing_smul, hx_eq, ha_eq]
    rw [hpair]
    ext u v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.Dual.kirillovForm_apply,
      smul_eq_mul]
  have hshift : tracelessShift hcard (μ • X₀.val + lam • X₁.val) = μ • X₀ + lam • X₁ := by
    have htr₀ : X₀.val.trace = 0 := X₀.property
    have htr₁ : X₁.val.trace = 0 := X₁.property
    apply Subtype.ext
    rw [val_tracelessShift, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      htr₀, htr₁, smul_zero, smul_zero, add_zero, zero_div, zero_smul, sub_zero]
    rfl
  rw [hcomb, ← hshift, (kerKirillovEquivSlRaisKer hcard _ _).finrank_eq]
  exact hconst X₀ X₁ W₀ W₁ hP_val μ lam hne

end RationalAvoidAndBridge

/-! ### 3. Regime 1: `1 ≤ n < k` -/

section RegimeOne

/-- **Vorushilov Regime 1 (`1 ≤ n < k`)**: over an algebraically closed field `K` of characteristic
zero, `SpecialLinearSemidirect (Fin n) (Fin k) K` is of Kronecker type whenever `1 ≤ n < k`. -/
theorem isKroneckerType_of_lt_zariski
    (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] {n k : ℕ}
    (hn : 1 ≤ n) (hlnk : n < k) :
    IsKroneckerType K (SpecialLinearSemidirect (Fin n) (Fin k) K) := by
  let V := ({p : Fin n × Fin n // p ≠ (⟨0, hn⟩, ⟨0, hn⟩)} ⊕ (Fin k × Fin n)) ⊕
    ({p : Fin n × Fin n // p ≠ (⟨0, hn⟩, ⟨0, hn⟩)} ⊕ (Fin k × Fin n))
  let W0p : Matrix (Fin k) (Fin n) (MvPolynomial V K) :=
    Matrix.of fun r c ↦ MvPolynomial.X (Sum.inl (Sum.inr (r, c)))
  let W1p : Matrix (Fin k) (Fin n) (MvPolynomial V K) :=
    Matrix.of fun r c ↦ MvPolynomial.X (Sum.inr (Sum.inr (r, c)))
  let M0 : Matrix (Fin n) (Fin n) (MvPolynomial V K)[X] :=
    Matrix.of fun i j ↦
      Polynomial.C (W1p ⟨i.val, by omega⟩ j) + Polynomial.C (W0p ⟨i.val, by omega⟩ j) * Polynomial.X
  let M1 : Matrix (Fin n) (Fin n) (MvPolynomial V K)[X] :=
    Matrix.of fun i j ↦
      Polynomial.C (W1p ⟨i.val + 1, by omega⟩ j) +
        Polynomial.C (W0p ⟨i.val + 1, by omega⟩ j) * Polynomial.X
  let P : MvPolynomial V K :=
    (sylvesterMat n (fun j ↦ M0.det.coeff j.val) (fun j ↦ M1.det.coeff j.val)).det
  have hsum_deg : (∑ _i : Fin n, (1 : ℕ)) = n := by simp
  have hP_eval : ∀ (X₀ X₁ : SpecialLinear.sl (Fin n) K) (W₀ W₁ : Matrix (Fin k) (Fin n) K),
      let ev := MvPolynomial.eval (Sum.elim (coordsOf hn X₀.val W₀) (coordsOf hn X₁.val W₁))
      let M0_ev : Matrix (Fin n) (Fin n) K[X] :=
        Matrix.of fun i j ↦
          Polynomial.C (W₁ ⟨i.val, by omega⟩ j) +
            Polynomial.C (W₀ ⟨i.val, by omega⟩ j) * Polynomial.X
      let M1_ev : Matrix (Fin n) (Fin n) K[X] :=
        Matrix.of fun i j ↦
          Polynomial.C (W₁ ⟨i.val + 1, by omega⟩ j) +
            Polynomial.C (W₀ ⟨i.val + 1, by omega⟩ j) * Polynomial.X
      ev P =
        (sylvesterMat n (fun j ↦ M0_ev.det.coeff j.val)
          (fun j ↦ M1_ev.det.coeff j.val)).det := by
    intro X₀ X₁ W₀ W₁
    let ev := MvPolynomial.eval (Sum.elim (coordsOf hn X₀.val W₀) (coordsOf hn X₁.val W₁))
    change ev _ = _
    rw [RingHom.map_det]
    change ((sylvesterMat n (fun j ↦ M0.det.coeff j.val)
      (fun j ↦ M1.det.coeff j.val)).map ev).det = _
    rw [map_sylvesterMat]
    have hM0_map : M0.map (Polynomial.mapRingHom ev) =
        Matrix.of fun i j : Fin n ↦
          Polynomial.C (W₁ ⟨i.val, by omega⟩ j) +
            Polynomial.C (W₀ ⟨i.val, by omega⟩ j) * Polynomial.X := by
      ext i l; simp [M0, W0p, W1p, ev, coordsOf]
    have hM1_map : M1.map (Polynomial.mapRingHom ev) =
        Matrix.of fun i j : Fin n ↦
          Polynomial.C (W₁ ⟨i.val + 1, by omega⟩ j) +
            Polynomial.C (W₀ ⟨i.val + 1, by omega⟩ j) * Polynomial.X := by
      ext i l; simp [M1, W0p, W1p, ev, coordsOf]
    congr 1; congr 1
    · funext j
      rw [← Polynomial.coeff_map, ← Polynomial.coe_mapRingHom, RingHom.map_det]
      change (M0.map (Polynomial.mapRingHom ev)).det.coeff j.val = _
      rw [hM0_map]
    · funext j
      rw [← Polynomial.coeff_map, ← Polynomial.coe_mapRingHom, RingHom.map_det]
      change (M1.map (Polynomial.mapRingHom ev)).det.coeff j.val = _
      rw [hM1_map]
  -- Witness: `W₀ = [I_n; 0]`, `W₁ = [0; I_n]` (shifted by 1 row).
  have hP_ne : P ≠ 0 := by
    let W₀ : Matrix (Fin k) (Fin n) K :=
      Matrix.of fun r c ↦ if r.val = c.val then 1 else 0
    let W₁ : Matrix (Fin k) (Fin n) K :=
      Matrix.of fun r c ↦ if r.val = c.val + 1 then 1 else 0
    intro hP0
    have h0 := hP_eval 0 0 W₀ W₁
    dsimp only at h0
    rw [hP0, map_zero] at h0
    let M0_ev : Matrix (Fin n) (Fin n) K[X] :=
      Matrix.of fun i j ↦
        Polynomial.C (W₁ ⟨i.val, by omega⟩ j) + Polynomial.C (W₀ ⟨i.val, by omega⟩ j) * Polynomial.X
    let M1_ev : Matrix (Fin n) (Fin n) K[X] :=
      Matrix.of fun i j ↦
        Polynomial.C (W₁ ⟨i.val + 1, by omega⟩ j) +
          Polynomial.C (W₀ ⟨i.val + 1, by omega⟩ j) * Polynomial.X
    have hdet_ne :
        (sylvesterMat n (fun j ↦ M0_ev.det.coeff j.val)
          (fun j ↦ M1_ev.det.coeff j.val)).det ≠ 0 := by
      apply det_sylvesterMat_ne_zero_of_no_common_root hn
      intro μ lam hne
      have h0ev : homogEval n (fun j ↦ M0_ev.det.coeff j.val) μ lam = μ ^ n := by
        have hdet := evalHomog_det (fun _ : Fin n ↦ 1) M0_ev
          (fun i j ↦ natDegree_linPoly_le _ _) μ lam
        rw [hsum_deg] at hdet
        rw [← evalHomog_eq_homogEval, hdet]
        have htri : (Matrix.of fun i j : Fin n ↦ evalHomog 1 (M0_ev i j) μ lam).IsLowerTriangular :=
          by
          intro i j hij
          have hlt : i.val < j.val := hij
          simp only [Matrix.of_apply, M0_ev, evalHomog_one_lin, W₀, W₁]
          have h1 : i.val ≠ j.val := by omega
          have h2 : i.val ≠ j.val + 1 := by omega
          simp [h1, h2]
        rw [Matrix.det_of_isLowerTriangular _ htri]
        have hdiag : ∀ i : Fin n,
            (Matrix.of fun i j : Fin n ↦ evalHomog 1 (M0_ev i j) μ lam) i i = μ := fun i ↦ by
          simp only [Matrix.of_apply, M0_ev, evalHomog_one_lin, W₀, W₁]
          simp
        simp [hdiag]
      have h1ev : homogEval n (fun j ↦ M1_ev.det.coeff j.val) μ lam = lam ^ n := by
        have hdet := evalHomog_det (fun _ : Fin n ↦ 1) M1_ev
          (fun i j ↦ natDegree_linPoly_le _ _) μ lam
        rw [hsum_deg] at hdet
        rw [← evalHomog_eq_homogEval, hdet]
        have htri : (Matrix.of fun i j : Fin n ↦ evalHomog 1 (M1_ev i j) μ lam).IsUpperTriangular :=
          by
          intro i j hij
          have hlt : j.val < i.val := hij
          simp only [Matrix.of_apply, M1_ev, evalHomog_one_lin, W₀, W₁]
          have h1 : i.val + 1 ≠ j.val := by omega
          have h2 : i.val ≠ j.val := by omega
          simp [h1, h2]
        rw [Matrix.det_of_isUpperTriangular htri]
        have hdiag : ∀ i : Fin n,
            (Matrix.of fun i j : Fin n ↦ evalHomog 1 (M1_ev i j) μ lam) i i = lam := fun i ↦ by
          simp only [Matrix.of_apply, M1_ev, evalHomog_one_lin, W₀, W₁]
          simp
        simp [hdiag]
      rw [h0ev, h1ev]
      by_cases hμ : μ ≠ 0
      · exact Or.inl (pow_ne_zero n hμ)
      · push Not at hμ
        have hlam : lam ≠ 0 := fun hl ↦ hne (Prod.ext hμ hl)
        exact Or.inr (pow_ne_zero n hlam)
    exact hdet_ne h0.symm
  refine isKroneckerType_of_mvPolynomial K hn P hP_ne (k * n - (n ^ 2 - 1)) ?_
  intro X₀ X₁ W₀ W₁ hPv μ lam hne
  let M0_ev : Matrix (Fin n) (Fin n) K[X] :=
    Matrix.of fun i j ↦
      Polynomial.C (W₁ ⟨i.val, by omega⟩ j) + Polynomial.C (W₀ ⟨i.val, by omega⟩ j) * Polynomial.X
  let M1_ev : Matrix (Fin n) (Fin n) K[X] :=
    Matrix.of fun i j ↦
      Polynomial.C (W₁ ⟨i.val + 1, by omega⟩ j) +
        Polynomial.C (W₀ ⟨i.val + 1, by omega⟩ j) * Polynomial.X
  have hPv' : MvPolynomial.eval (Sum.elim (coordsOf hn X₀.val W₀) (coordsOf hn X₁.val W₁)) P =
      (sylvesterMat n (fun j ↦ M0_ev.det.coeff j.val) (fun j ↦ M1_ev.det.coeff j.val)).det :=
    hP_eval X₀ X₁ W₀ W₁
  rw [hPv'] at hPv
  have hnz := exists_homogEval_ne_zero_of_det_sylvesterMat_ne_zero hn hPv hne
  let W := μ • W₀ + lam • W₁
  have hkerW : LinearMap.ker W.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    rcases hnz with h0 | h1
    · have hdet := evalHomog_det (fun _ : Fin n ↦ 1) M0_ev
        (fun i j ↦ natDegree_linPoly_le _ _) μ lam
      rw [hsum_deg] at hdet
      rw [← evalHomog_eq_homogEval, hdet] at h0
      let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ W ⟨i.val, by omega⟩ j
      have hB_eq : (Matrix.of fun i j : Fin n ↦ evalHomog 1 (M0_ev i j) μ lam) = B := by
        ext i j; simp [B, M0_ev, W, evalHomog_one_lin]
      have hB_det : B.det ≠ 0 := by rw [← hB_eq]; exact h0
      have hBv : B *ᵥ v = 0 := by
        ext i; exact congrFun hv ⟨i.val, by omega⟩
      have hmul := congrArg (B⁻¹ *ᵥ ·) hBv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB_det),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul
    · have hdet := evalHomog_det (fun _ : Fin n ↦ 1) M1_ev
        (fun i j ↦ natDegree_linPoly_le _ _) μ lam
      rw [hsum_deg] at hdet
      rw [← evalHomog_eq_homogEval, hdet] at h1
      let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ W ⟨i.val + 1, by omega⟩ j
      have hB_eq : (Matrix.of fun i j : Fin n ↦ evalHomog 1 (M1_ev i j) μ lam) = B := by
        ext i j; simp [B, M1_ev, W, evalHomog_one_lin]
      have hB_det : B.det ≠ 0 := by rw [← hB_eq]; exact h1
      have hBv : B *ᵥ v = 0 := by
        ext i; exact congrFun hv ⟨i.val + 1, by omega⟩
      have hmul := congrArg (B⁻¹ *ᵥ ·) hBv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB_det),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul
  rw [finrank_slRaisKer_of_ker_mulVecLin_eq_bot hn (le_of_lt hlnk)
    (Nat.cast_ne_zero.mpr (by omega)) W (μ • X₀.val + lam • X₁.val) hkerW]
  have h1 : n ^ 2 ≤ k * n := by nlinarith
  have h2 : 1 ≤ n ^ 2 := by nlinarith
  omega

end RegimeOne


end PaperLib.SemidirectKronecker
