/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.EllipticDynamicalRMatrix.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor

/-!
# Desnanot--Jacobi Condensation, the Frobenius Determinant, and Kajihara--Noumi Identities

This module develops the elliptic determinant machinery underlying the Ruijsenaars--Macdonald
difference operators of type $A$: Desnanot--Jacobi (Dodgson) condensation over an arbitrary
commutative ring, the Frobenius Cauchy-type elliptic determinant evaluation for any odd Riemann
theta function, the Kajihara--Noumi shift-generating identity, the `(DD)` kernel sum identity,
and the Noumi--Sano functional key identity.

## Main declarations

* `Matrix.det_mul_det_inner_eq`: Desnanot--Jacobi condensation over any commutative ring.
* `diffProd`, `frobeniusMatrix`: theta difference product $\Delta(x)$ and Frobenius matrix, with
  `_def`, `_apply`, `_zero`, `_one`, `_two`, `_succ`, `_transpose`, and `_submatrix` API lemmas.
* `frobeniusMatrix_det_eq_of_generic`, `frobeniusMatrix_det_eq_complex`: Frobenius's elliptic
  determinant identity over an arbitrary field under generic nonvanishing and over $\mathbb{C}$.
* `frobenius_shift_generating_eq_of_generic`, `frobenius_shift_generating_eq`: Kajihara--Noumi
  shift-generating identity over a generic field and over $\mathbb{C}$.
* `ruijsenaars_kernel_DD_sum_of_generic`, `ruijsenaars_kernel_DD_sum`: the `(DD)` kernel sum
  identity over a generic field with $\lambda$ and over $\mathbb{C}$ without $\lambda$.
* `oddRiemannTheta_key_identity`: Noumi--Sano functional key identity over $\mathbb{C}$ for entire
  odd Riemann theta functions with $f'(0) \ne 0$.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

/-! ### 1. Desnanot--Jacobi condensation -/

namespace Matrix

/-- Equivalence splitting `Fin (n + 2)` into its interior indices `1, ..., n` (`Sum.inl`) and its
two boundary indices `0, n + 1` (`Sum.inr`). -/
private def innerBorderEquiv (n : ℕ) : Fin n ⊕ Fin 2 ≃ Fin (n + 2) where
  toFun
    | Sum.inl i => i.castSucc.succ
    | Sum.inr 0 => 0
    | Sum.inr 1 => Fin.last (n + 1)
  invFun k :=
    if hk0 : k = 0 then Sum.inr 0
    else if hkl : k = Fin.last (n + 1) then Sum.inr 1
    else Sum.inl ⟨k.val - 1, by
      have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h ↦ hk0 (Fin.ext h))
      have hk_lt : k.val < n + 1 :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h ↦ hkl (Fin.ext h))
      omega⟩
  left_inv x := by
    rcases x with i | j
    · have h1 : i.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
      have h2 : i.castSucc.succ ≠ Fin.last (n + 1) := by
        intro h; have hv := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv; omega
      simp [h1, h2]
    · fin_cases j
      · simp
      · simp [Fin.ne_of_gt (Fin.last_pos)]
  right_inv k := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hkl : k = Fin.last (n + 1)
      · simp [hkl]
      · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h ↦ hk0 (Fin.ext h))
        simp only [hk0, ↓reduceDIte, hkl]
        ext; simp only [Fin.val_succ, Fin.val_castSucc]; omega

/-- **Desnanot--Jacobi (Dodgson) condensation identity** over an arbitrary commutative ring `R`:
for any `(n + 2) × (n + 2)` matrix `M`, the product of `det M` with the central `n × n` minor
equals the determinant of the `2 × 2` matrix of corner `(n + 1) × (n + 1)` minors. -/
theorem det_mul_det_inner_eq {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    M.det * (M.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det =
      (M.submatrix Fin.castSucc Fin.castSucc).det * (M.submatrix Fin.succ Fin.succ).det -
        (M.submatrix Fin.castSucc Fin.succ).det * (M.submatrix Fin.succ Fin.castSucc).det := by
  let P := MvPolynomial (Fin (n + 2) × Fin (n + 2)) ℤ
  let K := FractionRing P
  let X : Matrix (Fin (n + 2)) (Fin (n + 2)) P :=
    Matrix.mvPolynomialX (Fin (n + 2)) (Fin (n + 2)) ℤ
  let ι : P →+* K := algebraMap P K
  suffices hX :
      X.det * (X.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det =
        (X.submatrix Fin.castSucc Fin.castSucc).det * (X.submatrix Fin.succ Fin.succ).det -
          (X.submatrix Fin.castSucc Fin.succ).det * (X.submatrix Fin.succ Fin.castSucc).det by
    let ev : P →ₐ[ℤ] R := MvPolynomial.aeval fun p : Fin (n + 2) × Fin (n + 2) ↦ M p.1 p.2
    have hevX : ev.mapMatrix X = M := Matrix.mvPolynomialX_mapMatrix_aeval ℤ M
    have hsub {m' : ℕ} (r c : Fin m' → Fin (n + 2)) :
        ev.mapMatrix (X.submatrix r c) = M.submatrix r c := by
      ext i j; exact congrFun (congrFun hevX (r i)) (c j)
    have hmap := congrArg ev hX
    simp only [map_mul, map_sub, AlgHom.map_det] at hmap
    rw [hevX, hsub, hsub, hsub, hsub, hsub] at hmap
    exact hmap
  let XK : Matrix (Fin (n + 2)) (Fin (n + 2)) K := ι.mapMatrix X
  have hXdet : X.det ≠ 0 := Matrix.det_mvPolynomialX_ne_zero (Fin (n + 2)) ℤ
  have hι_inj : Function.Injective ι := IsFractionRing.injective P K
  have hXKdet : XK.det ≠ 0 := by
    rw [← ι.map_det X]; exact fun h0 ↦ hXdet (hι_inj (h0.trans (map_zero ι).symm))
  have hjac := Matrix.det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl
    XK⁻¹ XK (Matrix.nonsing_inv_mul XK (isUnit_iff_ne_zero.mpr hXKdet))
    (innerBorderEquiv n) (1 : Equiv.Perm (Fin (n + 2))) 1
  simp only [Equiv.Perm.coe_one, Function.id_comp, Equiv.Perm.sign_one, Units.val_one,
    Int.cast_one, one_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hjac
  have hsm : (XK⁻¹).submatrix (innerBorderEquiv n ∘ Sum.inr) (innerBorderEquiv n ∘ Sum.inr) =
      XK.det⁻¹ • (XK.adjugate.submatrix (innerBorderEquiv n ∘ Sum.inr)
        (innerBorderEquiv n ∘ Sum.inr)) := by
    ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hsm, Matrix.det_smul, Fintype.card_fin] at hjac
  have hadj_det : ((XK.adjugate).submatrix (innerBorderEquiv n ∘ Sum.inr)
      (innerBorderEquiv n ∘ Sum.inr)).det =
      XK.det * (XK.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det := by
    have hmul := congrArg (fun t : K ↦ XK.det ^ 2 * t) hjac
    have hsq : XK.det ^ 2 * (XK.det⁻¹ ^ 2 * ((XK.adjugate).submatrix
        (innerBorderEquiv n ∘ Sum.inr) (innerBorderEquiv n ∘ Sum.inr)).det) =
        ((XK.adjugate).submatrix (innerBorderEquiv n ∘ Sum.inr)
          (innerBorderEquiv n ∘ Sum.inr)).det := by field_simp [hXKdet]
    have h1 : XK.det ^ 2 * (XK.det⁻¹ * (XK.submatrix (innerBorderEquiv n ∘ Sum.inl)
        (innerBorderEquiv n ∘ Sum.inl)).det) =
        XK.det * (XK.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det := by
      field_simp [hXKdet]; rfl
    rw [hsq, h1] at hmul; exact hmul
  have hadj_two : ((XK.adjugate).submatrix (innerBorderEquiv n ∘ Sum.inr)
      (innerBorderEquiv n ∘ Sum.inr)).det =
      (XK.submatrix Fin.castSucc Fin.castSucc).det * (XK.submatrix Fin.succ Fin.succ).det -
        (XK.submatrix Fin.castSucc Fin.succ).det * (XK.submatrix Fin.succ Fin.castSucc).det := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Function.comp_apply,
      show innerBorderEquiv n (Sum.inr 0) = 0 from rfl,
      show innerBorderEquiv n (Sum.inr 1) = Fin.last (n + 1) from rfl,
      Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, Fin.succAbove_last,
      Fin.val_zero, add_zero, pow_zero, one_mul, zero_add]
    have hll : ((-1 : K) ^ ((Fin.last (n + 1) : ℕ) + (Fin.last (n + 1) : ℕ))) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hs : ((-1 : K) ^ (Fin.last (n + 1) : ℕ)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [hll, one_mul]
    linear_combination -((XK.submatrix Fin.castSucc Fin.succ).det *
      (XK.submatrix Fin.succ Fin.castSucc).det) * hs
  apply hι_inj
  have hmap_sub {m' : ℕ} (r c : Fin m' → Fin (n + 2)) :
      ι (X.submatrix r c).det = (XK.submatrix r c).det := by rw [ι.map_det]; congr 1
  simp only [map_mul, map_sub, ι.map_det X, hmap_sub]
  exact hadj_det.symm.trans hadj_two

end Matrix

/-! ### 2. Difference products and Frobenius matrices -/

namespace RuijsenaarsMacdonald

section DiffProd

variable {K : Type*} [CommRing K]

/-- The elliptic/algebraic difference product $\Delta(x) = \prod_{i < j} f(x_i - x_j)$ for a
tuple $x : \mathrm{Fin}\,n \to K$. -/
def diffProd {n : ℕ} (f : K → K) (x : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f (x i - x j)

/-- Definitional expansion of `diffProd`. -/
theorem diffProd_def {n : ℕ} (f : K → K) (x : Fin n → K) :
    diffProd f x = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f (x i - x j) := rfl

@[simp, grind =]
theorem diffProd_zero (f : K → K) (x : Fin 0 → K) : diffProd f x = 1 := by
  simp [diffProd_def]

@[simp, grind =]
theorem diffProd_one (f : K → K) (x : Fin 1 → K) : diffProd f x = 1 := by
  simp [diffProd_def]

/-- Explicit formula for `diffProd` on `Fin 2`. -/
theorem diffProd_two (f : K → K) (x : Fin 2 → K) : diffProd f x = f (x 0 - x 1) := by
  rw [diffProd_def, Fin.prod_univ_two]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by ext j; fin_cases j <;> simp
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by ext j; fin_cases j <;> simp
  simp [h0, h1]

/-- Head-tail factorization of `diffProd` on `Fin (n + 1)`. -/
theorem diffProd_succ {n : ℕ} (f : K → K) (x : Fin (n + 1) → K) :
    diffProd f x = (∏ j : Fin n, f (x 0 - x j.succ)) * diffProd f (x ∘ Fin.succ) := by
  rw [diffProd_def, Fin.prod_univ_succ, diffProd_def]
  congr 1
  · refine (Finset.prod_bij (fun (j : Fin n) _ ↦ j.succ)
      (fun j _ ↦ Finset.mem_Ioi.mpr (Fin.succ_pos j))
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
      (fun j hj ↦ ⟨j.pred (ne_of_gt (Finset.mem_Ioi.mp hj)), Finset.mem_univ _,
        Fin.succ_pred _ _⟩) (fun _ _ ↦ rfl)).symm
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine (Finset.prod_bij (fun (j : Fin n) _ ↦ j.succ)
      (fun j hj ↦ Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hj)))
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
    have hj_pos : j ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos i) (Finset.mem_Ioi.mp hj))
    exact ⟨j.pred hj_pos, Finset.mem_Ioi.mpr
      (Fin.succ_lt_succ_iff.mp (by simpa [Fin.succ_pred] using Finset.mem_Ioi.mp hj)),
      Fin.succ_pred _ _⟩

private lemma diffProd_mul_diffProd_inner_eq {n : ℕ} (f : K → K) (x : Fin (n + 2) → K) :
    diffProd f x * diffProd f (x ∘ Fin.succ ∘ Fin.castSucc) =
      f (x 0 - x (Fin.last (n + 1))) *
        diffProd f (x ∘ Fin.castSucc) * diffProd f (x ∘ Fin.succ) := by
  have h1 := diffProd_succ f x
  have h2 := diffProd_succ f (x ∘ Fin.castSucc)
  have hcomp : (x ∘ Fin.castSucc) ∘ Fin.succ = x ∘ Fin.succ ∘ Fin.castSucc := by
    ext i; simp [Function.comp_apply, Fin.castSucc_succ]
  rw [hcomp] at h2
  have hsplit : (∏ j : Fin (n + 1), f (x 0 - x j.succ)) =
      (∏ j : Fin n, f (x 0 - x j.castSucc.succ)) * f (x 0 - x (Fin.last (n + 1))) := by
    rw [Fin.prod_univ_castSucc]; rfl
  simp only [Function.comp_apply, Fin.castSucc_zero, Fin.castSucc_succ] at h2
  rw [h1, hsplit]
  linear_combination -(f (x 0 - x (Fin.last (n + 1))) * diffProd f (x ∘ Fin.succ)) * h2

end DiffProd

private lemma diffProd_ne_zero {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {f : K → K} {x : Fin n → K} (hx : ∀ i j : Fin n, i < j → f (x i - x j) ≠ 0) :
    diffProd f x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hx i j (Finset.mem_Ioi.mp hj)

section FrobeniusMatrix

variable {K : Type*} [Field K]

/-- The $n \times n$ Frobenius elliptic Cauchy-type matrix with entries
$\frac{f(\lambda + z_i + w_j)}{f(\lambda)\,f(z_i + w_j)}$. -/
def frobeniusMatrix {n : ℕ} (f : K → K) (lam : K) (z w : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ f (lam + z i + w j) / (f lam * f (z i + w j))

/-- Definitional expansion of `frobeniusMatrix`. -/
theorem frobeniusMatrix_def {n : ℕ} (f : K → K) (lam : K) (z w : Fin n → K) :
    frobeniusMatrix f lam z w =
      Matrix.of fun i j ↦ f (lam + z i + w j) / (f lam * f (z i + w j)) := rfl

@[simp, grind =]
theorem frobeniusMatrix_apply {n : ℕ} (f : K → K) (lam : K) (z w : Fin n → K) (i j : Fin n) :
    frobeniusMatrix f lam z w i j = f (lam + z i + w j) / (f lam * f (z i + w j)) := rfl

@[simp, grind =]
theorem frobeniusMatrix_transpose {n : ℕ} (f : K → K) (lam : K) (z w : Fin n → K) :
    (frobeniusMatrix f lam z w)ᵀ = frobeniusMatrix f lam w z := by
  ext i j
  simp [frobeniusMatrix_apply, show lam + z j + w i = lam + w i + z j by ring, add_comm]

@[simp, grind =]
theorem frobeniusMatrix_submatrix {m n : ℕ} (f : K → K) (lam : K) (z w : Fin n → K)
    (r c : Fin m → Fin n) :
    (frobeniusMatrix f lam z w).submatrix r c = frobeniusMatrix f lam (z ∘ r) (w ∘ c) := by
  ext i j; simp [frobeniusMatrix_apply]

end FrobeniusMatrix

/-! ### 3. Frobenius determinant identity -/

section FrobeniusDet

private lemma frobenius_fay_num {K : Type*} [Field K]
    (f : K → K) [hθ : EllipticDynamicalRMatrix.IsOddRiemannTheta f]
    (X z₀ z₁ w₀ w₁ : K) :
    f (X + z₀ + w₀) * f (X + z₁ + w₁) * f (z₀ + w₁) * f (z₁ + w₀) -
      f (X + z₀ + w₁) * f (X + z₁ + w₀) * f (z₀ + w₀) * f (z₁ + w₁) =
      f X * f (X + z₀ + z₁ + w₀ + w₁) * f (z₀ - z₁) * f (w₀ - w₁) := by
  have hfay := EllipticDynamicalRMatrix.IsOddRiemannTheta.fay
    f (z₀ + w₀) X (z₁ + w₀) (w₁ - w₀)
  rw [show z₀ + w₀ + X = X + z₀ + w₀ by ring,
    show z₁ + w₀ + (w₁ - w₀) + X = X + z₁ + w₁ by ring,
    show z₁ + w₀ + (w₁ - w₀) + (z₀ + w₀) + X = X + z₀ + z₁ + w₀ + w₁ by ring,
    show z₁ + w₀ + (w₁ - w₀) = z₁ + w₁ by ring,
    show z₁ + w₀ + X = X + z₁ + w₀ by ring,
    show w₁ - w₀ + (z₀ + w₀) + X = X + z₀ + w₁ by ring,
    show w₁ - w₀ + (z₀ + w₀) = z₀ + w₁ by ring,
    show w₁ - w₀ = -(w₀ - w₁) by ring,
    show z₁ + w₀ - (z₀ + w₀) = -(z₀ - z₁) by ring,
    hθ.neg (w₀ - w₁), hθ.neg (z₀ - z₁)] at hfay
  linear_combination hfay

private lemma prod_double_cc_ss {K : Type*} [CommRing K] {n : ℕ}
    (g : Fin (n + 2) → Fin (n + 2) → K) :
    (∏ i : Fin (n + 2), ∏ j : Fin (n + 2), g i j) *
        (∏ i : Fin n, ∏ j : Fin n, g i.castSucc.succ j.castSucc.succ) =
      g 0 (Fin.last (n + 1)) * g (Fin.last (n + 1)) 0 *
        (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), g i.castSucc j.castSucc) *
        (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), g i.succ j.succ) := by
  have hAll : (∏ i : Fin (n + 2), ∏ j : Fin (n + 2), g i j) =
      ((∏ j : Fin (n + 1), g 0 j.castSucc) * g 0 (Fin.last (n + 1))) *
        ((∏ i : Fin (n + 1), g i.succ 0) *
          (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), g i.succ j.succ)) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc (fun j ↦ g 0 j)]
    simp_rw [Fin.prod_univ_succ (fun j ↦ g _ j), Finset.prod_mul_distrib]
  have hCC : (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), g i.castSucc j.castSucc) =
      (∏ j : Fin (n + 1), g 0 j.castSucc) * ((∏ i : Fin n, g i.castSucc.succ 0) *
        (∏ i : Fin n, ∏ j : Fin n, g i.castSucc.succ j.castSucc.succ)) := by
    rw [Fin.prod_univ_succ]; congr 1
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Fin.prod_univ_succ]; simp [Fin.castSucc_succ]
  have hcol0 : (∏ i : Fin (n + 1), g i.succ 0) =
      (∏ i : Fin n, g i.castSucc.succ 0) * g (Fin.last (n + 1)) 0 := by
    rw [Fin.prod_univ_castSucc]; rfl
  rw [hAll, hCC, hcol0]; ring

private lemma prod_double_cs_sc {K : Type*} [CommRing K] {n : ℕ}
    (g : Fin (n + 2) → Fin (n + 2) → K) :
    (∏ i : Fin (n + 2), ∏ j : Fin (n + 2), g i j) *
        (∏ i : Fin n, ∏ j : Fin n, g i.castSucc.succ j.castSucc.succ) =
      g 0 0 * g (Fin.last (n + 1)) (Fin.last (n + 1)) *
        (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), g i.castSucc j.succ) *
        (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), g i.succ j.castSucc) := by
  have hAll : (∏ i : Fin (n + 2), ∏ j : Fin (n + 2), g i j) =
      (g 0 0 * (∏ j : Fin (n + 1), g 0 j.succ)) *
        ((∏ i : Fin (n + 1), ∏ j : Fin (n + 1), g i.succ j.castSucc) *
          (∏ i : Fin (n + 1), g i.succ (Fin.last (n + 1)))) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun j ↦ g 0 j)]
    simp_rw [Fin.prod_univ_castSucc (fun j ↦ g _ j), Finset.prod_mul_distrib]
  have hCS : (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), g i.castSucc j.succ) =
      (∏ j : Fin (n + 1), g 0 j.succ) *
        ((∏ i : Fin n, ∏ j : Fin n, g i.castSucc.succ j.castSucc.succ) *
          (∏ i : Fin n, g i.castSucc.succ (Fin.last (n + 1)))) := by
    rw [Fin.prod_univ_succ]; congr 1
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Fin.prod_univ_castSucc]; simp [Fin.castSucc_succ]
  have hcolLast : (∏ i : Fin (n + 1), g i.succ (Fin.last (n + 1))) =
      (∏ i : Fin n, g i.castSucc.succ (Fin.last (n + 1))) *
        g (Fin.last (n + 1)) (Fin.last (n + 1)) := by
    rw [Fin.prod_univ_castSucc]; rfl
  rw [hAll, hCS, hcolLast]; ring

private lemma sum_fin_split_both {K : Type*} [AddCommMonoid K] {n : ℕ} (x : Fin (n + 2) → K) :
    (∑ i : Fin (n + 2), x i) = x 0 + (∑ i : Fin n, x i.castSucc.succ) + x (Fin.last (n + 1)) := by
  have h1 : (∑ i : Fin (n + 2), x i) = x 0 + ∑ i : Fin (n + 1), x i.succ := Fin.sum_univ_succ x
  have h2 : (∑ i : Fin (n + 1), x i.succ) =
      (∑ i : Fin n, x i.castSucc.succ) + x (Fin.last (n + 1)) := by
    rw [Fin.sum_univ_castSucc (fun i : Fin (n + 1) ↦ x i.succ), Fin.succ_last]
  rw [h1, h2, add_assoc]

/-- **Frobenius determinant identity** over an arbitrary field `K` (including characteristic $2$)
under generic denominator nonvanishing hypotheses. -/
theorem frobeniusMatrix_det_eq_of_generic {K : Type*} [Field K] {n : ℕ}
    {f : K → K} [EllipticDynamicalRMatrix.IsOddRiemannTheta f]
    {lam : K} {z w : Fin n → K}
    (hlam : f lam ≠ 0)
    (hzw : ∀ i j : Fin n, f (z i + w j) ≠ 0)
    (hz : ∀ i j : Fin n, i < j → f (z i - z j) ≠ 0)
    (hw : ∀ i j : Fin n, i < j → f (w i - w j) ≠ 0)
    (hsum : ∀ I J : Finset (Fin n), I.Nonempty → I.card = J.card → I.card + 2 ≤ n →
      f (lam + ∑ i ∈ I, z i + ∑ j ∈ J, w j) ≠ 0) :
    (frobeniusMatrix f lam z w).det =
      f (lam + ∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w /
        (f lam * ∏ i : Fin n, ∏ j : Fin n, f (z i + w j)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · simp only [Matrix.det_isEmpty, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        diffProd_zero, mul_one, Finset.prod_empty]
      field_simp [hlam]
    · rw [Matrix.det_fin_one, frobeniusMatrix_apply, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.prod_univ_one, Fin.prod_univ_one, diffProd_one, diffProd_one, mul_one, mul_one]
    · rw [Matrix.det_fin_two, frobeniusMatrix_apply, frobeniusMatrix_apply,
        frobeniusMatrix_apply, frobeniusMatrix_apply, diffProd_two, diffProd_two,
        Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.prod_univ_two (fun i ↦ ∏ j : Fin 2, f (z i + w j)),
        Fin.prod_univ_two, Fin.prod_univ_two]
      have hnum := frobenius_fay_num f lam (z 0) (z 1) (w 0) (w 1)
      field_simp [hlam, hzw 0 0, hzw 0 1, hzw 1 0, hzw 1 1]
      rw [show lam + (z 0 + z 1) + (w 0 + w 1) = lam + z 0 + z 1 + w 0 + w 1 by ring]
      linear_combination hnum
    · let M := frobeniusMatrix f lam z w
      have hDJ := Matrix.det_mul_det_inner_eq M
      have hsub_map {m : ℕ} (hm : m < n + 3) (r c : Fin m → Fin (n + 3))
          (hr : StrictMono r) (hc : StrictMono c) :
          (M.submatrix r c).det =
            f (lam + ∑ i, z (r i) + ∑ j, w (c j)) *
              diffProd f (z ∘ r) * diffProd f (w ∘ c) /
              (f lam * ∏ i : Fin m, ∏ j : Fin m, f (z (r i) + w (c j))) := by
        rw [frobeniusMatrix_submatrix]
        refine ih m hm (fun i j ↦ hzw (r i) (c j))
          (fun i j hij ↦ hz (r i) (r j) (hr hij))
          (fun i j hij ↦ hw (c i) (c j) (hc hij)) fun I J hI hIJ hcard ↦ ?_
        have hs := hsum (I.image r) (J.image c) (hI.image r)
          (by rw [Finset.card_image_of_injective _ hr.injective,
            Finset.card_image_of_injective _ hc.injective, hIJ])
          (by rw [Finset.card_image_of_injective _ hr.injective]; omega)
        rwa [Finset.sum_image (fun a _ b _ h ↦ hr.injective h),
          Finset.sum_image (fun a _ b _ h ↦ hc.injective h)] at hs
      have hr_in : StrictMono (Fin.succ ∘ Fin.castSucc : Fin (n + 1) → Fin (n + 3)) :=
        Fin.strictMono_succ.comp Fin.strictMono_castSucc
      have hCC := hsub_map (Nat.lt_succ_self (n + 2)) Fin.castSucc Fin.castSucc
        Fin.strictMono_castSucc Fin.strictMono_castSucc
      have hSS := hsub_map (Nat.lt_succ_self (n + 2)) Fin.succ Fin.succ
        Fin.strictMono_succ Fin.strictMono_succ
      have hCS := hsub_map (Nat.lt_succ_self (n + 2)) Fin.castSucc Fin.succ
        Fin.strictMono_castSucc Fin.strictMono_succ
      have hSC := hsub_map (Nat.lt_succ_self (n + 2)) Fin.succ Fin.castSucc
        Fin.strictMono_succ Fin.strictMono_castSucc
      have hIN := hsub_map (by omega) (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)
        hr_in hr_in
      let zIn := ∑ i : Fin (n + 1), z i.castSucc.succ
      let wIn := ∑ j : Fin (n + 1), w j.castSucc.succ
      have hf_in_ne : f (lam + zIn + wIn) ≠ 0 := by
        let I₀ := Finset.image (Fin.succ ∘ Fin.castSucc : Fin (n + 1) → Fin (n + 3)) Finset.univ
        have hs := hsum I₀ I₀ ⟨(0 : Fin (n + 1)).castSucc.succ,
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ rfl
          (by rw [Finset.card_image_of_injective _ hr_in.injective,
            Finset.card_univ, Fintype.card_fin])
        dsimp only [I₀] at hs
        simp_rw [Finset.sum_image (fun a _ b _ h ↦ hr_in.injective h)] at hs
        exact hs
      have hp_ne : ∀ {m : ℕ} (r c : Fin m → Fin (n + 3)),
          (∏ i : Fin m, ∏ j : Fin m, f (z (r i) + w (c j))) ≠ 0 := fun r c ↦
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hzw _ _
      have hMin_ne :
          f (lam + zIn + wIn) * diffProd f (z ∘ Fin.succ ∘ Fin.castSucc) *
            diffProd f (w ∘ Fin.succ ∘ Fin.castSucc) /
            (f lam * ∏ i : Fin (n + 1), ∏ j : Fin (n + 1),
              f (z i.castSucc.succ + w j.castSucc.succ)) ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero hf_in_ne
          (diffProd_ne_zero fun i j hij ↦ hz _ _ (hr_in hij)))
          (diffProd_ne_zero fun i j hij ↦ hw _ _ (hr_in hij)))
          (mul_ne_zero hlam (hp_ne (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)))
      have hz_all := sum_fin_split_both z
      have hw_all := sum_fin_split_both w
      have hz_cc : ∑ i : Fin (n + 2), z i.castSucc = z 0 + zIn := Fin.sum_univ_succ _
      have hw_cc : ∑ j : Fin (n + 2), w j.castSucc = w 0 + wIn := Fin.sum_univ_succ _
      have hz_ss : ∑ i : Fin (n + 2), z i.succ = zIn + z (Fin.last (n + 2)) :=
        Fin.sum_univ_castSucc _
      have hw_ss : ∑ j : Fin (n + 2), w j.succ = wIn + w (Fin.last (n + 2)) :=
        Fin.sum_univ_castSucc _
      rw [hCC, hSS, hCS, hSC, hIN] at hDJ
      dsimp only [Function.comp_apply] at hDJ
      rw [hz_cc, hw_cc, hz_ss, hw_ss] at hDJ
      rw [show lam + (z 0 + zIn) + (w 0 + wIn) = lam + zIn + wIn + z 0 + w 0 by ring,
        show lam + (zIn + z (Fin.last (n + 2))) + (wIn + w (Fin.last (n + 2))) =
          lam + zIn + wIn + z (Fin.last (n + 2)) + w (Fin.last (n + 2)) by ring,
        show lam + (z 0 + zIn) + (wIn + w (Fin.last (n + 2))) =
          lam + zIn + wIn + z 0 + w (Fin.last (n + 2)) by ring,
        show lam + (zIn + z (Fin.last (n + 2))) + (w 0 + wIn) =
          lam + zIn + wIn + z (Fin.last (n + 2)) + w 0 by ring] at hDJ
      rw [hz_all, hw_all, show lam + (z 0 + zIn + z (Fin.last (n + 2))) +
        (w 0 + wIn + w (Fin.last (n + 2))) =
        lam + zIn + wIn + z 0 + z (Fin.last (n + 2)) + w 0 + w (Fin.last (n + 2)) by ring]
      apply mul_right_cancel₀ hMin_ne
      change M.det * _ = _
      rw [hDJ]
      set Pall := ∏ i : Fin (n + 3), ∏ j : Fin (n + 3), f (z i + w j)
      set Pin := ∏ i : Fin (n + 1), ∏ j : Fin (n + 1), f (z i.castSucc.succ + w j.castSucc.succ)
      set Pcc := ∏ i : Fin (n + 2), ∏ j : Fin (n + 2), f (z i.castSucc + w j.castSucc)
      set Pss := ∏ i : Fin (n + 2), ∏ j : Fin (n + 2), f (z i.succ + w j.succ)
      set Pcs := ∏ i : Fin (n + 2), ∏ j : Fin (n + 2), f (z i.castSucc + w j.succ)
      set Psc := ∏ i : Fin (n + 2), ∏ j : Fin (n + 2), f (z i.succ + w j.castSucc)
      have hPall_ne : Pall ≠ 0 := hp_ne id id
      have hPin_ne : Pin ≠ 0 := hp_ne (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)
      have hPcc_ne : Pcc ≠ 0 := hp_ne Fin.castSucc Fin.castSucc
      have hPss_ne : Pss ≠ 0 := hp_ne Fin.succ Fin.succ
      have hPcs_ne : Pcs ≠ 0 := hp_ne Fin.castSucc Fin.succ
      have hPsc_ne : Psc ≠ 0 := hp_ne Fin.succ Fin.castSucc
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hlam) hPall_ne) hPin_ne)
      have hcc_ss : Pall * Pin =
          f (z 0 + w (Fin.last (n + 2))) * f (z (Fin.last (n + 2)) + w 0) * Pcc * Pss :=
        prod_double_cc_ss (fun i j ↦ f (z i + w j))
      have hcs_sc : Pall * Pin =
          f (z 0 + w 0) * f (z (Fin.last (n + 2)) + w (Fin.last (n + 2))) * Pcs * Psc :=
        prod_double_cs_sc (fun i j ↦ f (z i + w j))
      have hT1 : (f lam ^ 2 * Pall * Pin) *
          ((f (lam + zIn + wIn + z 0 + w 0) * diffProd f (z ∘ Fin.castSucc) *
              diffProd f (w ∘ Fin.castSucc) / (f lam * Pcc)) *
            (f (lam + zIn + wIn + z (Fin.last (n + 2)) + w (Fin.last (n + 2))) *
              diffProd f (z ∘ Fin.succ) * diffProd f (w ∘ Fin.succ) / (f lam * Pss))) =
          f (lam + zIn + wIn + z 0 + w 0) *
            f (lam + zIn + wIn + z (Fin.last (n + 2)) + w (Fin.last (n + 2))) *
            f (z 0 + w (Fin.last (n + 2))) * f (z (Fin.last (n + 2)) + w 0) *
            diffProd f (z ∘ Fin.castSucc) * diffProd f (z ∘ Fin.succ) *
            diffProd f (w ∘ Fin.castSucc) * diffProd f (w ∘ Fin.succ) := by
        rw [mul_assoc (f lam ^ 2) Pall Pin, hcc_ss]; field_simp [hlam, hPcc_ne, hPss_ne]
      have hT2 : (f lam ^ 2 * Pall * Pin) *
          ((f (lam + zIn + wIn + z 0 + w (Fin.last (n + 2))) * diffProd f (z ∘ Fin.castSucc) *
              diffProd f (w ∘ Fin.succ) / (f lam * Pcs)) *
            (f (lam + zIn + wIn + z (Fin.last (n + 2)) + w 0) * diffProd f (z ∘ Fin.succ) *
              diffProd f (w ∘ Fin.castSucc) / (f lam * Psc))) =
          f (lam + zIn + wIn + z 0 + w (Fin.last (n + 2))) *
            f (lam + zIn + wIn + z (Fin.last (n + 2)) + w 0) *
            f (z 0 + w 0) * f (z (Fin.last (n + 2)) + w (Fin.last (n + 2))) *
            diffProd f (z ∘ Fin.castSucc) * diffProd f (z ∘ Fin.succ) *
            diffProd f (w ∘ Fin.castSucc) * diffProd f (w ∘ Fin.succ) := by
        rw [mul_assoc (f lam ^ 2) Pall Pin, hcs_sc]; field_simp [hlam, hPcs_ne, hPsc_ne]
      have hTR : (f lam ^ 2 * Pall * Pin) *
          ((f (lam + zIn + wIn + z 0 + z (Fin.last (n + 2)) + w 0 + w (Fin.last (n + 2))) *
              diffProd f z * diffProd f w / (f lam * Pall)) *
            (f (lam + zIn + wIn) * diffProd f (z ∘ Fin.succ ∘ Fin.castSucc) *
              diffProd f (w ∘ Fin.succ ∘ Fin.castSucc) / (f lam * Pin))) =
          f (lam + zIn + wIn) *
            f (lam + zIn + wIn + z 0 + z (Fin.last (n + 2)) + w 0 + w (Fin.last (n + 2))) *
            (diffProd f z * diffProd f (z ∘ Fin.succ ∘ Fin.castSucc)) *
            (diffProd f w * diffProd f (w ∘ Fin.succ ∘ Fin.castSucc)) := by
        field_simp [hlam, hPall_ne, hPin_ne]
      rw [mul_sub, hT1, hT2, hTR, diffProd_mul_diffProd_inner_eq, diffProd_mul_diffProd_inner_eq]
      linear_combination
        diffProd f (z ∘ Fin.castSucc) * diffProd f (z ∘ Fin.succ) *
          diffProd f (w ∘ Fin.castSucc) * diffProd f (w ∘ Fin.succ) *
          frobenius_fay_num f (lam + zIn + wIn)
            (z 0) (z (Fin.last (n + 2))) (w 0) (w (Fin.last (n + 2)))

private lemma isOpen_dense_ne_zero_comp_shift {E : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E]
    [ContinuousAdd E] [ContinuousSMul ℂ E]
    {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f) (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0)
    {L : E → ℂ} (hL_cont : Continuous L) (v : E)
    (hL_shift : ∀ (p : E) (t : ℂ), L (p + t • v) = L p + t) :
    IsOpen {p : E | f (L p) ≠ 0} ∧ Dense {p : E | f (L p) ≠ 0} := by
  refine ⟨isOpen_compl_singleton.preimage (hf_diff.continuous.comp hL_cont), fun p ↦ ?_⟩
  have hf_an : AnalyticOnNhd ℂ f Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hf_diff
  obtain ⟨z₀, hfz₀⟩ := hf_ne
  have hev : ∀ᶠ z in nhdsWithin (L p) {L p}ᶜ, f z ≠ 0 := Filter.not_frequently.mp fun h ↦
    hfz₀ (hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ (L p)) h (Set.mem_univ z₀))
  have htend_add : Filter.Tendsto (fun t : ℂ ↦ L p + t) (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
      (nhdsWithin (L p) {L p}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℂ ↦ L p + t) ?_ ?_
    · have hc : Continuous (fun t : ℂ ↦ L p + t) := continuous_const.add continuous_id
      simpa using (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t ht ↦ by simpa using ht
  have hev_t : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, p + t • v ∈ {q : E | f (L q) ≠ 0} := by
    filter_upwards [htend_add.eventually hev] with t ht
    simpa [Set.mem_ofPred_eq, hL_shift p t] using ht
  have htend_p : Filter.Tendsto (fun t : ℂ ↦ p + t • v) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds p) := by
    have h0 : p + (0 : ℂ) • v = p := by simp
    conv_rhs => rw [← h0]
    exact ((continuous_const.add
      (continuous_id.smul continuous_const)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto htend_p hev_t

private lemma isOpen_dense_biInter {α E : Type*} [TopologicalSpace E]
    (s : Finset α) (P : α → Set E) (h : ∀ a ∈ s, IsOpen (P a) ∧ Dense (P a)) :
    IsOpen (⋂ a ∈ s, P a) ∧ Dense (⋂ a ∈ s, P a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isOpen_univ, dense_univ]
  | @insert a s ha ih =>
    have ha' := h a (Finset.mem_insert_self a s)
    have ih' := ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    have hset : (⋂ x ∈ insert a s, P x) = P a ∩ ⋂ x ∈ s, P x := by ext y; simp
    rw [hset]
    exact ⟨ha'.1.inter ih'.1, ha'.2.inter_of_isOpen_left ih'.2 ha'.1⟩

private lemma continuous_diffProd {n : ℕ} {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous (fun x : Fin n → ℂ ↦ diffProd f x) := by
  simp only [diffProd_def]
  exact continuous_finsetProd Finset.univ fun i _ ↦
    continuous_finsetProd (Finset.Ioi i) fun j _ ↦
      hf.comp ((continuous_apply i).sub (continuous_apply j))

private lemma tendsto_matrix_det {α : Type*} {l : Filter α} {n : ℕ}
    {A : α → Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, Filter.Tendsto (fun t ↦ A t i j) l (nhds (B i j))) :
    Filter.Tendsto (fun t ↦ (A t).det) l (nhds B.det) := by
  simp_rw [Matrix.det_apply]
  exact tendsto_finsetSum _ fun σ _ ↦
    (tendsto_finsetProd _ fun i _ ↦ hA (σ i) i).const_smul _

private lemma isOpen_dense_ne_zero_pi_add {n m : ℕ} {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0) (c : Fin n → Fin m → ℂ) :
    IsOpen {x : Fin n → ℂ | ∀ i j, f (x i + c i j) ≠ 0} ∧
      Dense {x : Fin n → ℂ | ∀ i j, f (x i + c i j) ≠ 0} := by
  classical
  have h := isOpen_dense_biInter (Finset.univ : Finset (Fin n × Fin m))
    (fun ij ↦ {x : Fin n → ℂ | f (x ij.1 + c ij.1 ij.2) ≠ 0}) fun ij _ ↦
    isOpen_dense_ne_zero_comp_shift hf_diff hf_ne
      (L := fun x : Fin n → ℂ ↦ x ij.1 + c ij.1 ij.2)
      ((continuous_apply ij.1).add continuous_const)
      (Function.update (0 : Fin n → ℂ) ij.1 1) fun p t ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self, mul_one]; ring
  have hset : (⋂ ij ∈ (Finset.univ : Finset (Fin n × Fin m)),
      {x : Fin n → ℂ | f (x ij.1 + c ij.1 ij.2) ≠ 0}) =
      {x : Fin n → ℂ | ∀ i j, f (x i + c i j) ≠ 0} := by ext x; simp [Prod.forall]
  rwa [hset] at h

private lemma isOpen_dense_ne_zero_pi_sub {n : ℕ} {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0) :
    IsOpen {x : Fin n → ℂ | ∀ i j, i ≠ j → f (x i - x j) ≠ 0} ∧
      Dense {x : Fin n → ℂ | ∀ i j, i ≠ j → f (x i - x j) ≠ 0} := by
  classical
  have h := isOpen_dense_biInter (Finset.univ : Finset (Fin n × Fin n))
    (fun ij ↦ if ij.1 ≠ ij.2 then {x : Fin n → ℂ | f (x ij.1 - x ij.2) ≠ 0} else Set.univ)
    fun ij _ ↦ by
      by_cases hij : ij.1 ≠ ij.2
      · rw [ite_eq_left hij]
        exact isOpen_dense_ne_zero_comp_shift hf_diff hf_ne
          (L := fun x : Fin n → ℂ ↦ x ij.1 - x ij.2)
          ((continuous_apply ij.1).sub (continuous_apply ij.2))
          (Function.update (0 : Fin n → ℂ) ij.1 1) fun p t ↦ by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self,
              Function.update_of_ne hij.symm, Pi.zero_apply, mul_one, mul_zero, add_zero]; ring
      · rw [ite_eq_right hij]; exact ⟨isOpen_univ, dense_univ⟩
  have hset : (⋂ ij ∈ (Finset.univ : Finset (Fin n × Fin n)),
      if ij.1 ≠ ij.2 then {x : Fin n → ℂ | f (x ij.1 - x ij.2) ≠ 0} else Set.univ) =
      {x : Fin n → ℂ | ∀ i j, i ≠ j → f (x i - x j) ≠ 0} := by ext x; simp [Prod.forall]
  rwa [hset] at h

/-- **Frobenius determinant identity over $\mathbb{C}$** for any nonzero entire odd Riemann theta
function `f`, holding whenever `f lam ≠ 0` and all Cauchy denominators `f (z i + w j)` are
nonzero. -/
theorem frobeniusMatrix_det_eq_complex {n : ℕ}
    {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f) (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0)
    [EllipticDynamicalRMatrix.IsOddRiemannTheta f]
    {lam : ℂ} {z w : Fin n → ℂ}
    (hlam : f lam ≠ 0) (hzw : ∀ i j : Fin n, f (z i + w j) ≠ 0) :
    (frobeniusMatrix f lam z w).det =
      f (lam + ∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w /
        (f lam * ∏ i : Fin n, ∏ j : Fin n, f (z i + w j)) := by
  classical
  have haux : ∀ (z' : Fin n → ℂ) (w' : Fin n → ℂ),
      (∀ i j : Fin n, f (z' i + w' j) ≠ 0) →
      (∀ i j : Fin n, i < j → f (z' i - z' j) ≠ 0) →
      (∀ i j : Fin n, i < j → f (w' i - w' j) ≠ 0) →
      (∀ I J : Finset (Fin n), I.Nonempty → I.card = J.card → I.card + 2 ≤ n →
        f (lam + ∑ i ∈ I, z' i + ∑ j ∈ J, w' j) ≠ 0) →
      (frobeniusMatrix f lam z' w').det =
        f (lam + ∑ i, z' i + ∑ j, w' j) * diffProd f z' * diffProd f w' /
          (f lam * ∏ i : Fin n, ∏ j : Fin n, f (z' i + w' j)) :=
    fun z' w' h1 h2 h3 h4 ↦ frobeniusMatrix_det_eq_of_generic hlam h1 h2 h3 h4
  let S₁ := ⋂ ij ∈ (Finset.univ : Finset (Fin n × Fin n)),
    {p : (Fin n → ℂ) × (Fin n → ℂ) | f (p.1 ij.1 + p.2 ij.2) ≠ 0}
  let Ssub := {x : Fin n → ℂ | ∀ i j, i ≠ j → f (x i - x j) ≠ 0}
  let S₂ : Set ((Fin n → ℂ) × (Fin n → ℂ)) := Ssub ×ˢ Set.univ
  let S₃ : Set ((Fin n → ℂ) × (Fin n → ℂ)) := Set.univ ×ˢ Ssub
  let S₄ := ⋂ IJ ∈ (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))),
    if IJ.1.Nonempty ∧ IJ.1.card = IJ.2.card ∧ IJ.1.card + 2 ≤ n then
      {p : (Fin n → ℂ) × (Fin n → ℂ) | f (lam + ∑ i ∈ IJ.1, p.1 i + ∑ j ∈ IJ.2, p.2 j) ≠ 0}
    else Set.univ
  have hS₁ : IsOpen S₁ ∧ Dense S₁ := isOpen_dense_biInter _ _ fun ij _ ↦
    isOpen_dense_ne_zero_comp_shift hf_diff hf_ne
      (L := fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ p.1 ij.1 + p.2 ij.2)
      (((continuous_apply ij.1).comp continuous_fst).add
        ((continuous_apply ij.2).comp continuous_snd))
      (Function.update (0 : Fin n → ℂ) ij.1 1, (0 : Fin n → ℂ)) fun p t ↦ by
        simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul, smul_zero, add_zero,
          Function.update_self, mul_one]; ring
  have hSsub := isOpen_dense_ne_zero_pi_sub (n := n) hf_diff hf_ne
  have hS₂ : IsOpen S₂ ∧ Dense S₂ := ⟨hSsub.1.prod isOpen_univ, hSsub.2.prod dense_univ⟩
  have hS₃ : IsOpen S₃ ∧ Dense S₃ := ⟨isOpen_univ.prod hSsub.1, dense_univ.prod hSsub.2⟩
  have hS₄ : IsOpen S₄ ∧ Dense S₄ := isOpen_dense_biInter _ _ fun IJ _ ↦ by
    by_cases hIJ : IJ.1.Nonempty ∧ IJ.1.card = IJ.2.card ∧ IJ.1.card + 2 ≤ n
    · rw [ite_eq_left hIJ]
      obtain ⟨i₀, hi₀⟩ := hIJ.1
      refine isOpen_dense_ne_zero_comp_shift hf_diff hf_ne
        (L := fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦
          lam + ∑ i ∈ IJ.1, p.1 i + ∑ j ∈ IJ.2, p.2 j)
        ((continuous_const.add (continuous_finsetSum IJ.1 fun i _ ↦
          (continuous_apply i).comp continuous_fst)).add
          (continuous_finsetSum IJ.2 fun j _ ↦ (continuous_apply j).comp continuous_snd))
        (Function.update (0 : Fin n → ℂ) i₀ 1, (0 : Fin n → ℂ)) fun p t ↦ ?_
      have hs : (∑ i ∈ IJ.1, (p.1 i + t * Function.update (0 : Fin n → ℂ) i₀ 1 i)) =
          (∑ i ∈ IJ.1, p.1 i) + t := by
        rw [Finset.sum_add_distrib]; congr 1
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro b _ hbi; simp [Function.update_of_ne hbi]
        · intro hmem; exact (hmem hi₀).elim
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Prod.snd_add, Prod.smul_snd, Pi.zero_apply, smul_zero, add_zero]
      rw [hs]; ring
    · rw [ite_eq_right hIJ]; exact ⟨isOpen_univ, dense_univ⟩
  have hU_dense : Dense (S₁ ∩ S₂ ∩ S₃ ∩ S₄) :=
    ((hS₁.2.inter_of_isOpen_left hS₂.2 hS₁.1).inter_of_isOpen_left hS₃.2
      (hS₁.1.inter hS₂.1)).inter_of_isOpen_left hS₄.2 ((hS₁.1.inter hS₂.1).inter hS₃.1)
  have hEqOn : Set.EqOn
      (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ (frobeniusMatrix f lam p.1 p.2).det)
      (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦
        f (lam + ∑ i, p.1 i + ∑ j, p.2 j) * diffProd f p.1 * diffProd f p.2 /
          (f lam * ∏ i : Fin n, ∏ j : Fin n, f (p.1 i + p.2 j)))
      (S₁ ∩ S₂ ∩ S₃ ∩ S₄) := by
    rintro p ⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩
    simp only [S₁, S₄, Set.mem_iInter, Finset.mem_univ, forall_true_left] at hp1 hp4
    refine haux p.1 p.2 (fun i j ↦ hp1 (i, j)) (fun i j hij ↦ hp2.1 i j (ne_of_lt hij))
      (fun i j hij ↦ hp3.2 i j (ne_of_lt hij)) fun I J hI hIJ hcard ↦ ?_
    have hm := hp4 (I, J); rw [ite_eq_left ⟨hI, hIJ, hcard⟩] at hm; exact hm
  have hcont_lhs : ContinuousAt
      (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ (frobeniusMatrix f lam p.1 p.2).det) (z, w) := by
    refine tendsto_matrix_det fun i j ↦ ContinuousAt.div ?_ ?_ (mul_ne_zero hlam (hzw i j))
    · exact hf_diff.continuous.continuousAt.comp
        ((continuousAt_const.add ((continuous_apply i).comp continuous_fst).continuousAt).add
          ((continuous_apply j).comp continuous_snd).continuousAt)
    · exact continuousAt_const.mul (hf_diff.continuous.continuousAt.comp
        (((continuous_apply i).comp continuous_fst).continuousAt.add
          ((continuous_apply j).comp continuous_snd).continuousAt))
  have hcont_rhs : ContinuousAt
      (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦
        f (lam + ∑ i, p.1 i + ∑ j, p.2 j) * diffProd f p.1 * diffProd f p.2 /
          (f lam * ∏ i : Fin n, ∏ j : Fin n, f (p.1 i + p.2 j))) (z, w) := by
    refine ContinuousAt.div ?_ ?_ (mul_ne_zero hlam (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hzw i j))
    · refine ((hf_diff.continuous.continuousAt.comp ?_).mul
        ((continuous_diffProd hf_diff.continuous).comp continuous_fst).continuousAt).mul
        ((continuous_diffProd hf_diff.continuous).comp continuous_snd).continuousAt
      exact (continuousAt_const.add (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).comp continuous_fst).continuousAt).add
        (continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_apply j).comp continuous_snd).continuousAt
    · exact (continuous_const.mul (continuous_finsetProd Finset.univ fun i _ ↦
        continuous_finsetProd Finset.univ fun j _ ↦ hf_diff.continuous.comp
          (((continuous_apply i).comp continuous_fst).add
            ((continuous_apply j).comp continuous_snd)))).continuousAt
  have hnebot : (nhdsWithin (z, w) (S₁ ∩ S₂ ∩ S₃ ∩ S₄)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hU_dense (z, w))
  exact tendsto_nhds_unique (hcont_lhs.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.Eventually.mono (eventually_nhdsWithin_of_forall fun _ hp ↦ hEqOn hp)
        fun _ h ↦ h.symm))

end FrobeniusDet

/-! ### 4. Kajihara--Noumi shift-generating identity and `(DD)` kernel sum identity -/

section KajiharaNoumi

private lemma det_add_smul_eq_sum_finset {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (u : R) :
    (A + u • B).det =
      ∑ I : Finset (Fin n),
        u ^ I.card * (Matrix.of fun i j ↦ if i ∈ I then B i j else A i j).det := by
  classical
  let d : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ Fin n → R) R :=
    (Matrix.detRowAlternating : (Fin n → R) [⋀^Fin n]→ₗ[R] R).toMultilinearMap
  let m₁ : Fin n → Fin n → R := u • B
  let m₂ : Fin n → Fin n → R := A
  have hadd : (A + u • B).det = d (m₁ + m₂) := by rw [add_comm]; rfl
  rw [hadd, d.map_add_univ]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if i ∈ I then B i j else A i j
  have hpiece : I.piecewise m₁ m₂ = I.piecewise (fun i ↦ u • M i) M := by
    ext i j; by_cases hi : i ∈ I <;> simp [Finset.piecewise, m₁, m₂, M, hi]
  rw [hpiece, d.map_piecewise_smul (fun _ ↦ u) M I, Finset.prod_const, smul_eq_mul]
  rfl

private lemma sum_shift_finset {K : Type*} [CommRing K] {n : ℕ}
    (z : Fin n → K) (δ : K) (I : Finset (Fin n)) :
    (∑ i : Fin n, if i ∈ I then z i + δ else z i) = (∑ i : Fin n, z i) + (I.card : K) * δ := by
  have hterm : ∀ i : Fin n, (if i ∈ I then z i + δ else z i) = z i + if i ∈ I then δ else 0 :=
    fun i ↦ by by_cases hi : i ∈ I <;> simp [hi]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
  simp

private lemma prod_shift_div_eq {K : Type*} [Field K] {n : ℕ}
    (f : K → K) (z w : Fin n → K) (δ : K) (I : Finset (Fin n))
    (hzw : ∀ i k : Fin n, f (z i + w k) ≠ 0)
    (hzwδ : ∀ i k : Fin n, f (z i + w k + δ) ≠ 0) :
    (∏ i : Fin n, ∏ k : Fin n, f (z i + w k)) /
        (∏ i : Fin n, ∏ k : Fin n, f ((if i ∈ I then z i + δ else z i) + w k)) =
      ∏ i ∈ I, ∏ k : Fin n, f (z i + w k) / f (z i + w k + δ) := by
  rw [← Finset.prod_mul_prod_compl I (fun i ↦ ∏ k : Fin n, f (z i + w k)),
    ← Finset.prod_mul_prod_compl I
      (fun i ↦ ∏ k : Fin n, f ((if i ∈ I then z i + δ else z i) + w k))]
  have hI : (∏ i ∈ I, ∏ k : Fin n, f ((if i ∈ I then z i + δ else z i) + w k)) =
      ∏ i ∈ I, ∏ k : Fin n, f (z i + w k + δ) := by
    refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    rw [ite_eq_left hi, add_right_comm]
  have hIc : (∏ i ∈ Iᶜ, ∏ k : Fin n, f ((if i ∈ I then z i + δ else z i) + w k)) =
      ∏ i ∈ Iᶜ, ∏ k : Fin n, f (z i + w k) := by
    refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    rw [ite_eq_right (Finset.mem_compl.mp hi)]
  have hIc_ne : (∏ i ∈ Iᶜ, ∏ k : Fin n, f (z i + w k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦ hzw i k
  have hIδ_ne : (∏ i ∈ I, ∏ k : Fin n, f (z i + w k + δ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦ hzwδ i k
  rw [hI, hIc, mul_div_mul_right _ _ hIc_ne]
  simp only [← Finset.prod_div_distrib]

private lemma diffProd_shift_div_eq {K : Type*} [Field K] {n : ℕ}
    {f : K → K} [hθ : EllipticDynamicalRMatrix.IsOddRiemannTheta f]
    (z : Fin n → K) (δ : K) (I : Finset (Fin n))
    (hz : ∀ i j : Fin n, i ≠ j → f (z i - z j) ≠ 0) :
    diffProd f (fun i ↦ if i ∈ I then z i + δ else z i) / diffProd f z =
      ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + δ) / f (z i - z j) := by
  classical
  let zI : Fin n → K := fun i ↦ if i ∈ I then z i + δ else z i
  simp only [diffProd_def, ← Finset.prod_div_distrib]
  let h : Fin n → Fin n → K := fun i j ↦ f (z i - z j + δ) / f (z i - z j)
  have hterm : ∀ i j : Fin n, i < j →
      f (zI i - zI j) / f (z i - z j) =
        if i ∈ I ∧ j ∉ I then h i j else if i ∉ I ∧ j ∈ I then h j i else 1 := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · simp [zI, hi, hj, div_self (hz i j hne)]
    · simp [zI, hi, hj, h, show z i + δ - z j = z i - z j + δ by ring]
    · simp only [zI, hi, hj, not_false_eq_true, false_and, ↓reduceIte, true_and, h]
      rw [show z i - (z j + δ) = -(z j - z i + δ) by ring, show z i - z j = -(z j - z i) by ring,
        hθ.neg, hθ.neg, neg_div_neg_eq]
    · simp [zI, hi, hj, div_self (hz i j hne)]
  have hL : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (f (zI i - zI j) / f (z i - z j))) =
      (∏ p : Fin n × Fin n, if p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I then h p.1 p.2 else 1) *
        (∏ p : Fin n × Fin n, if p.1 < p.2 ∧ p.1 ∉ I ∧ p.2 ∈ I then h p.2 p.1 else 1) := by
    rw [← Finset.prod_mul_distrib, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show Finset.Ioi i = Finset.univ.filter (fun j ↦ i < j) by ext; simp, Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · rw [ite_eq_left hij, hterm i j hij]
      by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [hij, hi, hj]
    · simp [hij]
  have hswap : (∏ p : Fin n × Fin n, if p.1 < p.2 ∧ p.1 ∉ I ∧ p.2 ∈ I then h p.2 p.1 else 1) =
      ∏ p : Fin n × Fin n, if p.2 < p.1 ∧ p.1 ∈ I ∧ p.2 ∉ I then h p.1 p.2 else 1 := by
    rw [← Equiv.prod_comp (Equiv.prodComm (Fin n) (Fin n))]
    exact Finset.prod_congr rfl fun p _ ↦ by simp [and_comm]
  rw [hL, hswap, ← Finset.prod_mul_distrib]
  have hR : (∏ p : Fin n × Fin n,
      (if p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I then h p.1 p.2 else 1) *
        (if p.2 < p.1 ∧ p.1 ∈ I ∧ p.2 ∉ I then h p.1 p.2 else 1)) =
      ∏ p : Fin n × Fin n, if p.1 ∈ I ∧ p.2 ∉ I then h p.1 p.2 else 1 := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    by_cases hi : p.1 ∈ I <;> by_cases hj : p.2 ∈ I
    · simp [hi, hj]
    · rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · simp [hi, hj, hlt, not_lt_of_gt hlt]
      · exact (hj (heq ▸ hi)).elim
      · simp [hi, hj, hgt, not_lt_of_gt hgt]
    · simp [hi, hj]
    · simp [hi, hj]
  rw [hR, Fintype.prod_prod_type, show (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, h i j) =
      ∏ i : Fin n, if i ∈ I then ∏ j ∈ Finset.univ \ I, h i j else 1 from by
    rw [← Finset.prod_filter]; congr 1; ext; simp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi, show Finset.univ \ I = Finset.univ.filter (fun j : Fin n ↦ j ∉ I) by
      ext; simp, Finset.prod_filter]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [hi]
  · simp [hi]

private lemma frobeniusMatrix_piecewise {K : Type*} [Field K] {n : ℕ}
    (f : K → K) (lam : K) (z w : Fin n → K) (δ : K) (I : Finset (Fin n)) :
    (Matrix.of fun i j ↦
      if i ∈ I then frobeniusMatrix f lam (fun k ↦ z k + δ) w i j
      else frobeniusMatrix f lam z w i j) =
      frobeniusMatrix f lam (fun i ↦ if i ∈ I then z i + δ else z i) w := by
  ext i j; by_cases hi : i ∈ I <;> simp [frobeniusMatrix_apply, hi]

private lemma frobeniusMatrix_det_shift_eq_of_generic {K : Type*} [Field K] {n : ℕ}
    {f : K → K} [EllipticDynamicalRMatrix.IsOddRiemannTheta f]
    {lam : K} {z w : Fin n → K} (δ : K) (I : Finset (Fin n))
    (hlam : f lam ≠ 0)
    (hz : ∀ i j : Fin n, i ≠ j → f (z i - z j) ≠ 0)
    (hzδ : ∀ i j : Fin n, i ≠ j → f (z i - z j + δ) ≠ 0)
    (hw : ∀ i j : Fin n, i ≠ j → f (w i - w j) ≠ 0)
    (hzw : ∀ i j : Fin n, f (z i + w j) ≠ 0)
    (hzwδ : ∀ i j : Fin n, f (z i + w j + δ) ≠ 0)
    (hinner : ∀ A B : Finset (Fin n), ∀ s : ℕ, s ≤ A.card →
      A.Nonempty → A.card = B.card → A.card + 2 ≤ n →
      f (lam + ∑ i ∈ A, z i + ∑ j ∈ B, w j + (s : K) * δ) ≠ 0) :
    (frobeniusMatrix f lam (fun i ↦ if i ∈ I then z i + δ else z i) w).det =
      f (lam + ∑ i, (if i ∈ I then z i + δ else z i) + ∑ j, w j) *
        diffProd f (fun i ↦ if i ∈ I then z i + δ else z i) * diffProd f w /
        (f lam * ∏ i : Fin n, ∏ j : Fin n, f ((if i ∈ I then z i + δ else z i) + w j)) := by
  refine frobeniusMatrix_det_eq_of_generic hlam ?_ ?_ (fun i j hij ↦ hw i j (ne_of_lt hij)) ?_
  · intro i j
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi, add_right_comm]; exact hzwδ i j
    · rw [ite_eq_right hi]; exact hzw i j
  · intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · simp only [ite_eq_left hi, ite_eq_left hj, add_sub_add_right_eq_sub]; exact hz i j hne
    · simp only [ite_eq_left hi, ite_eq_right hj]
      rw [show z i + δ - z j = z i - z j + δ by ring]; exact hzδ i j hne
    · simp only [ite_eq_right hi, ite_eq_left hj]
      rw [show z i - (z j + δ) = -(z j - z i + δ) by ring,
        EllipticDynamicalRMatrix.IsOddRiemannTheta.map_neg f]
      exact neg_ne_zero.mpr (hzδ j i hne.symm)
    · simp only [ite_eq_right hi, ite_eq_right hj]; exact hz i j hne
  · intro A B hAne hAB hcard
    have hsplit : (∑ i ∈ A, if i ∈ I then z i + δ else z i) =
        (∑ i ∈ A, z i) + ((A ∩ I).card : K) * δ := by
      have ht : ∀ i : Fin n, (if i ∈ I then z i + δ else z i) = z i + if i ∈ I then δ else 0 :=
        fun i ↦ by by_cases hi : i ∈ I <;> simp [hi]
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_filter]; simp [Finset.filter_mem_eq_inter]
    rw [hsplit, show lam + ((∑ i ∈ A, z i) + ((A ∩ I).card : K) * δ) + ∑ j ∈ B, w j =
        lam + ∑ i ∈ A, z i + ∑ j ∈ B, w j + ((A ∩ I).card : K) * δ by ring]
    exact hinner A B (A ∩ I).card (Finset.card_le_card Finset.inter_subset_left) hAne hAB hcard

private lemma frobenius_shift_generating_of_det_eq {K : Type*} [Field K] {n : ℕ}
    {f : K → K} [EllipticDynamicalRMatrix.IsOddRiemannTheta f]
    {lam : K} {z w : Fin n → K} (δ u : K)
    (hlam : f lam ≠ 0) (hsum : f (lam + ∑ i, z i + ∑ j, w j) ≠ 0)
    (hz : ∀ i j : Fin n, i ≠ j → f (z i - z j) ≠ 0)
    (hw : ∀ i j : Fin n, i ≠ j → f (w i - w j) ≠ 0)
    (hzw : ∀ i j : Fin n, f (z i + w j) ≠ 0)
    (hzwδ : ∀ i j : Fin n, f (z i + w j + δ) ≠ 0)
    (hdet : ∀ I : Finset (Fin n),
      (frobeniusMatrix f lam (fun i ↦ if i ∈ I then z i + δ else z i) w).det =
        f (lam + ∑ i, (if i ∈ I then z i + δ else z i) + ∑ j, w j) *
          diffProd f (fun i ↦ if i ∈ I then z i + δ else z i) * diffProd f w /
          (f lam * ∏ i : Fin n, ∏ j : Fin n, f ((if i ∈ I then z i + δ else z i) + w j))) :
    ((f lam * ∏ i : Fin n, ∏ j : Fin n, f (z i + w j)) /
        (f (lam + ∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w)) *
      (frobeniusMatrix f lam z w + u • frobeniusMatrix f lam (fun i ↦ z i + δ) w).det =
      ∑ I : Finset (Fin n),
        u ^ I.card *
          (f (lam + ∑ i, z i + ∑ j, w j + (I.card : K) * δ) / f (lam + ∑ i, z i + ∑ j, w j)) *
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + δ) / f (z i - z j)) *
          (∏ i ∈ I, ∏ k : Fin n, f (z i + w k) / f (z i + w k + δ)) := by
  have hdz_ne : diffProd f z ≠ 0 := diffProd_ne_zero fun i j hij ↦ hz i j (ne_of_lt hij)
  have hdw_ne : diffProd f w ≠ 0 := diffProd_ne_zero fun i j hij ↦ hw i j (ne_of_lt hij)
  rw [det_add_smul_eq_sum_finset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [frobeniusMatrix_piecewise, hdet I, sum_shift_finset,
    show lam + ((∑ i, z i) + (I.card : K) * δ) + ∑ j, w j =
      lam + ∑ i, z i + ∑ j, w j + (I.card : K) * δ by ring,
    ← diffProd_shift_div_eq z δ I hz, ← prod_shift_div_eq f z w δ I hzw hzwδ]
  have hpi_ne : (∏ i : Fin n, ∏ j : Fin n, f ((if i ∈ I then z i + δ else z i) + w j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      by_cases hi : i ∈ I
      · rw [ite_eq_left hi, add_right_comm]; exact hzwδ i j
      · rw [ite_eq_right hi]; exact hzw i j
  field_simp [hlam, hsum, hdz_ne, hdw_ne, hpi_ne]

/-- **Kajihara--Noumi shift-generating identity** over an arbitrary field `K` under generic
nonvanishing hypotheses. -/
theorem frobenius_shift_generating_eq_of_generic {K : Type*} [Field K] {n : ℕ}
    {f : K → K} [EllipticDynamicalRMatrix.IsOddRiemannTheta f]
    {lam : K} {z w : Fin n → K} (δ u : K)
    (hlam : f lam ≠ 0) (hsum : f (lam + ∑ i, z i + ∑ j, w j) ≠ 0)
    (hz : ∀ i j : Fin n, i ≠ j → f (z i - z j) ≠ 0)
    (hzδ : ∀ i j : Fin n, i ≠ j → f (z i - z j + δ) ≠ 0)
    (hw : ∀ i j : Fin n, i ≠ j → f (w i - w j) ≠ 0)
    (hzw : ∀ i j : Fin n, f (z i + w j) ≠ 0)
    (hzwδ : ∀ i j : Fin n, f (z i + w j + δ) ≠ 0)
    (hinner : ∀ A B : Finset (Fin n), ∀ s : ℕ, s ≤ A.card →
      A.Nonempty → A.card = B.card → A.card + 2 ≤ n →
      f (lam + ∑ i ∈ A, z i + ∑ j ∈ B, w j + (s : K) * δ) ≠ 0) :
    ((f lam * ∏ i : Fin n, ∏ j : Fin n, f (z i + w j)) /
        (f (lam + ∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w)) *
      (frobeniusMatrix f lam z w + u • frobeniusMatrix f lam (fun i ↦ z i + δ) w).det =
      ∑ I : Finset (Fin n),
        u ^ I.card *
          (f (lam + ∑ i, z i + ∑ j, w j + (I.card : K) * δ) / f (lam + ∑ i, z i + ∑ j, w j)) *
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + δ) / f (z i - z j)) *
          (∏ i ∈ I, ∏ k : Fin n, f (z i + w k) / f (z i + w k + δ)) :=
  frobenius_shift_generating_of_det_eq δ u hlam hsum hz hw hzw hzwδ fun I ↦
    frobeniusMatrix_det_shift_eq_of_generic δ I hlam hz hzδ hw hzw hzwδ hinner

/-- **Kajihara--Noumi shift-generating identity** over $\mathbb{C}$ for any nonzero entire odd
Riemann theta function `f`. -/
theorem frobenius_shift_generating_eq {n : ℕ}
    {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f) (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0)
    [EllipticDynamicalRMatrix.IsOddRiemannTheta f]
    {lam : ℂ} {z w : Fin n → ℂ} (δ u : ℂ)
    (hlam : f lam ≠ 0) (hsum : f (lam + ∑ i, z i + ∑ j, w j) ≠ 0)
    (hz : ∀ i j : Fin n, i ≠ j → f (z i - z j) ≠ 0)
    (hw : ∀ i j : Fin n, i ≠ j → f (w i - w j) ≠ 0)
    (hzw : ∀ i j : Fin n, f (z i + w j) ≠ 0)
    (hzwδ : ∀ i j : Fin n, f (z i + w j + δ) ≠ 0) :
    ((f lam * ∏ i : Fin n, ∏ j : Fin n, f (z i + w j)) /
        (f (lam + ∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w)) *
      (frobeniusMatrix f lam z w + u • frobeniusMatrix f lam (fun i ↦ z i + δ) w).det =
      ∑ I : Finset (Fin n),
        u ^ I.card *
          (f (lam + ∑ i, z i + ∑ j, w j + (I.card : ℂ) * δ) / f (lam + ∑ i, z i + ∑ j, w j)) *
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + δ) / f (z i - z j)) *
          (∏ i ∈ I, ∏ k : Fin n, f (z i + w k) / f (z i + w k + δ)) :=
  frobenius_shift_generating_of_det_eq δ u hlam hsum hz hw hzw hzwδ fun I ↦
    frobeniusMatrix_det_eq_complex hf_diff hf_ne hlam fun i j ↦ by
      by_cases hi : i ∈ I
      · rw [ite_eq_left hi, add_right_comm]; exact hzwδ i j
      · rw [ite_eq_right hi]; exact hzw i j

private lemma frobenius_det_filter_card_symm {K : Type*} [Field K] {n : ℕ}
    (f : K → K) (lam : K) (z w : Fin n → K) (δ : K) (r : ℕ) :
    ∑ I : Finset (Fin n) with I.card = r,
        (frobeniusMatrix f lam (fun i ↦ if i ∈ I then z i + δ else z i) w).det =
      ∑ Kset : Finset (Fin n) with Kset.card = r,
        (frobeniusMatrix f lam (fun k ↦ if k ∈ Kset then w k + δ else w k) z).det := by
  classical
  let CPoly : K →+* Polynomial K := Polynomial.C
  let A := frobeniusMatrix f lam z w
  let B := frobeniusMatrix f lam (fun i ↦ z i + δ) w
  have htr : (CPoly.mapMatrix A + (Polynomial.X : Polynomial K) • CPoly.mapMatrix B)ᵀ =
      CPoly.mapMatrix (frobeniusMatrix f lam w z) +
        (Polynomial.X : Polynomial K) •
          CPoly.mapMatrix (frobeniusMatrix f lam (fun k ↦ w k + δ) z) := by
    refine Matrix.ext fun k i ↦ ?_
    simp only [A, B, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul]
    have h1 : lam + z i + w k = lam + w k + z i := by ring
    have h2 : z i + w k = w k + z i := add_comm _ _
    have h3 : lam + (z i + δ) + w k = lam + (w k + δ) + z i := by ring
    have h4 : z i + δ + w k = w k + δ + z i := by ring
    simp [frobeniusMatrix_apply, h1, h2, h3, h4]
  have hdet_eq : (CPoly.mapMatrix A + (Polynomial.X : Polynomial K) • CPoly.mapMatrix B).det =
      (CPoly.mapMatrix (frobeniusMatrix f lam w z) +
        (Polynomial.X : Polynomial K) •
          CPoly.mapMatrix (frobeniusMatrix f lam (fun k ↦ w k + δ) z)).det := by
    rw [← Matrix.det_transpose
      (CPoly.mapMatrix A + (Polynomial.X : Polynomial K) • CPoly.mapMatrix B), htr]
  have hcoeff := congrArg (fun p : Polynomial K ↦ p.coeff r) hdet_eq
  rw [det_add_smul_eq_sum_finset, det_add_smul_eq_sum_finset] at hcoeff
  have hside (C D : Matrix (Fin n) (Fin n) K) :
      (∑ I : Finset (Fin n), Polynomial.X ^ I.card *
          (Matrix.of fun i j ↦ if i ∈ I then (CPoly.mapMatrix D) i j
            else (CPoly.mapMatrix C) i j).det).coeff r =
        ∑ I : Finset (Fin n) with I.card = r,
          (Matrix.of fun i j ↦ if i ∈ I then D i j else C i j).det := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hmat : (Matrix.of fun i j ↦ if i ∈ I then (CPoly.mapMatrix D) i j
          else (CPoly.mapMatrix C) i j) =
        CPoly.mapMatrix (Matrix.of fun i j ↦ if i ∈ I then D i j else C i j) := by
      ext i j; by_cases hi : i ∈ I <;> simp [hi]
    rw [hmat, ← RingHom.map_det CPoly, mul_comm, Polynomial.coeff_C_mul_X_pow]
    by_cases hr : r = I.card <;> simp [hr, Ne.symm]
  rw [hside A B, hside (frobeniusMatrix f lam w z)
    (frobeniusMatrix f lam (fun k ↦ w k + δ) z)] at hcoeff
  simpa only [A, B, frobeniusMatrix_piecewise] using hcoeff

private lemma dd_sum_coeff_mul_eq {K : Type*} [Field K] {n : ℕ}
    {f : K → K} [EllipticDynamicalRMatrix.IsOddRiemannTheta f]
    {lam : K} {x y : Fin n → K} (δ : K) (r : ℕ)
    (hlam : f lam ≠ 0) (hsum : f (lam + ∑ i, x i + ∑ j, y j) ≠ 0)
    (hx : ∀ i j : Fin n, i ≠ j → f (x i - x j) ≠ 0)
    (hy : ∀ k l : Fin n, k ≠ l → f (y k - y l) ≠ 0)
    (hxy : ∀ i k : Fin n, f (x i + y k) ≠ 0)
    (hxyδ : ∀ i k : Fin n, f (x i + y k + δ) ≠ 0)
    (hdet : ∀ I : Finset (Fin n),
      (frobeniusMatrix f lam (fun i ↦ if i ∈ I then x i + δ else x i) y).det =
        f (lam + ∑ i, (if i ∈ I then x i + δ else x i) + ∑ j, y j) *
          diffProd f (fun i ↦ if i ∈ I then x i + δ else x i) * diffProd f y /
          (f lam * ∏ i : Fin n, ∏ j : Fin n, f ((if i ∈ I then x i + δ else x i) + y j))) :
    ((f lam * ∏ i : Fin n, ∏ j : Fin n, f (x i + y j)) /
        (f (lam + ∑ i, x i + ∑ j, y j) * diffProd f x * diffProd f y)) *
      (∑ I : Finset (Fin n) with I.card = r,
        (frobeniusMatrix f lam (fun i ↦ if i ∈ I then x i + δ else x i) y).det) =
      (f (lam + ∑ i, x i + ∑ j, y j + (r : K) * δ) / f (lam + ∑ i, x i + ∑ j, y j)) *
        ∑ I : Finset (Fin n) with I.card = r,
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (x i - x j + δ) / f (x i - x j)) *
            (∏ i ∈ I, ∏ k : Fin n, f (x i + y k) / f (x i + y k + δ)) := by
  have hdx_ne : diffProd f x ≠ 0 := diffProd_ne_zero fun i j hij ↦ hx i j (ne_of_lt hij)
  have hdy_ne : diffProd f y ≠ 0 := diffProd_ne_zero fun i j hij ↦ hy i j (ne_of_lt hij)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hcard : I.card = r := (Finset.mem_filter.mp hI).2
  rw [hdet I, sum_shift_finset, show lam + ((∑ i, x i) + (I.card : K) * δ) + ∑ j, y j =
    lam + ∑ i, x i + ∑ j, y j + (r : K) * δ by rw [hcard]; ring,
    ← diffProd_shift_div_eq x δ I hx, ← prod_shift_div_eq f x y δ I hxy hxyδ]
  have hpi_ne : (∏ i : Fin n, ∏ j : Fin n, f ((if i ∈ I then x i + δ else x i) + y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      by_cases hi : i ∈ I
      · rw [ite_eq_left hi, add_right_comm]; exact hxyδ i j
      · rw [ite_eq_right hi]; exact hxy i j
  field_simp [hlam, hsum, hdx_ne, hdy_ne, hpi_ne]

private lemma ruijsenaars_kernel_DD_sum_of_det_eq {K : Type*} [Field K] {n : ℕ}
    {f : K → K} [EllipticDynamicalRMatrix.IsOddRiemannTheta f]
    {lam : K} {z w : Fin n → K} (δ : K) (r : ℕ)
    (hlam : f lam ≠ 0) (hsum : f (lam + ∑ i, z i + ∑ j, w j) ≠ 0)
    (hsumδ : r ≤ n → f (lam + ∑ i, z i + ∑ j, w j + (r : K) * δ) ≠ 0)
    (hz : ∀ i j : Fin n, i ≠ j → f (z i - z j) ≠ 0)
    (hw : ∀ k l : Fin n, k ≠ l → f (w k - w l) ≠ 0)
    (hzw : ∀ i k : Fin n, f (z i + w k) ≠ 0) (hzwδ : ∀ i k : Fin n, f (z i + w k + δ) ≠ 0)
    (hdet_z : ∀ I : Finset (Fin n),
      (frobeniusMatrix f lam (fun i ↦ if i ∈ I then z i + δ else z i) w).det =
        f (lam + ∑ i, (if i ∈ I then z i + δ else z i) + ∑ j, w j) *
          diffProd f (fun i ↦ if i ∈ I then z i + δ else z i) * diffProd f w /
          (f lam * ∏ i : Fin n, ∏ j : Fin n, f ((if i ∈ I then z i + δ else z i) + w j)))
    (hdet_w : ∀ Kset : Finset (Fin n),
      (frobeniusMatrix f lam (fun k ↦ if k ∈ Kset then w k + δ else w k) z).det =
        f (lam + ∑ k, (if k ∈ Kset then w k + δ else w k) + ∑ i, z i) *
          diffProd f (fun k ↦ if k ∈ Kset then w k + δ else w k) * diffProd f z /
          (f lam * ∏ k : Fin n, ∏ i : Fin n,
            f ((if k ∈ Kset then w k + δ else w k) + z i))) :
    ∑ I : Finset (Fin n) with I.card = r,
      (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + δ) / f (z i - z j)) *
        (∏ i ∈ I, ∏ k : Fin n, f (z i + w k) / f (z i + w k + δ)) =
    ∑ Kset : Finset (Fin n) with Kset.card = r,
      (∏ k ∈ Kset, ∏ l ∈ Finset.univ \ Kset, f (w k - w l + δ) / f (w k - w l)) *
        (∏ k ∈ Kset, ∏ i : Fin n, f (w k + z i) / f (w k + z i + δ)) := by
  by_cases hr : r ≤ n
  · have hEq := congrArg
      (fun t ↦ ((f lam * ∏ i : Fin n, ∏ j : Fin n, f (z i + w j)) /
        (f (lam + ∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w)) * t)
      (frobenius_det_filter_card_symm f lam z w δ r)
    have hwz : ∀ k i : Fin n, f (w k + z i) ≠ 0 := fun k i ↦ by rw [add_comm]; exact hzw i k
    have hwzδ : ∀ k i : Fin n, f (w k + z i + δ) ≠ 0 := fun k i ↦ by
      rw [add_comm (w k) (z i)]; exact hzwδ i k
    have hL := dd_sum_coeff_mul_eq δ r hlam hsum hz hw hzw hzwδ hdet_z
    have hR := dd_sum_coeff_mul_eq δ r hlam
      (by rwa [show lam + ∑ k, w k + ∑ i, z i = lam + ∑ i, z i + ∑ j, w j by ring])
      hw hz hwz hwzδ hdet_w
    have hc_symm : (f lam * ∏ i : Fin n, ∏ j : Fin n, f (z i + w j)) /
        (f (lam + ∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w) =
        (f lam * ∏ k : Fin n, ∏ i : Fin n, f (w k + z i)) /
          (f (lam + ∑ k, w k + ∑ i, z i) * diffProd f w * diffProd f z) := by
      have hp : (∏ i : Fin n, ∏ j : Fin n, f (z i + w j)) =
          ∏ k : Fin n, ∏ i : Fin n, f (w k + z i) := by
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ by rw [add_comm]
      rw [hp, show lam + ∑ i, z i + ∑ j, w j = lam + ∑ k, w k + ∑ i, z i by ring]; ring
    rw [hL, hc_symm, hR, show lam + ∑ k, w k + ∑ i, z i = lam + ∑ i, z i + ∑ j, w j by ring] at hEq
    exact mul_left_cancel₀ (div_ne_zero (hsumδ hr) hsum) hEq
  · have hlt : n < r := Nat.lt_of_not_ge hr
    have hemp : (Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card = r)) = ∅ := by
      ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hcard; have hle : I.card ≤ n := by simpa using I.card_le_univ
      omega
    rw [hemp, Finset.sum_empty, Finset.sum_empty]

/-- **`(DD)` kernel sum identity** over an arbitrary field `K` with auxiliary parameter `lam` under
generic nonvanishing hypotheses. -/
theorem ruijsenaars_kernel_DD_sum_of_generic {K : Type*} [Field K] {n : ℕ}
    {f : K → K} [EllipticDynamicalRMatrix.IsOddRiemannTheta f]
    {lam : K} {z w : Fin n → K} (δ : K) (r : ℕ)
    (hlam : f lam ≠ 0) (hsum : f (lam + ∑ i, z i + ∑ j, w j) ≠ 0)
    (hsumδ : r ≤ n → f (lam + ∑ i, z i + ∑ j, w j + (r : K) * δ) ≠ 0)
    (hz : ∀ i j : Fin n, i ≠ j → f (z i - z j) ≠ 0)
    (hzδ : ∀ i j : Fin n, i ≠ j → f (z i - z j + δ) ≠ 0)
    (hw : ∀ k l : Fin n, k ≠ l → f (w k - w l) ≠ 0)
    (hwδ : ∀ k l : Fin n, k ≠ l → f (w k - w l + δ) ≠ 0)
    (hzw : ∀ i k : Fin n, f (z i + w k) ≠ 0) (hzwδ : ∀ i k : Fin n, f (z i + w k + δ) ≠ 0)
    (hinner_z : ∀ A B : Finset (Fin n), ∀ s : ℕ, s ≤ A.card →
      A.Nonempty → A.card = B.card → A.card + 2 ≤ n →
      f (lam + ∑ i ∈ A, z i + ∑ j ∈ B, w j + (s : K) * δ) ≠ 0)
    (hinner_w : ∀ A B : Finset (Fin n), ∀ s : ℕ, s ≤ A.card →
      A.Nonempty → A.card = B.card → A.card + 2 ≤ n →
      f (lam + ∑ k ∈ A, w k + ∑ i ∈ B, z i + (s : K) * δ) ≠ 0) :
    ∑ I : Finset (Fin n) with I.card = r,
      (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + δ) / f (z i - z j)) *
        (∏ i ∈ I, ∏ k : Fin n, f (z i + w k) / f (z i + w k + δ)) =
    ∑ Kset : Finset (Fin n) with Kset.card = r,
      (∏ k ∈ Kset, ∏ l ∈ Finset.univ \ Kset, f (w k - w l + δ) / f (w k - w l)) *
        (∏ k ∈ Kset, ∏ i : Fin n, f (w k + z i) / f (w k + z i + δ)) :=
  ruijsenaars_kernel_DD_sum_of_det_eq δ r hlam hsum hsumδ hz hw hzw hzwδ
    (fun I ↦ frobeniusMatrix_det_shift_eq_of_generic δ I hlam hz hzδ hw hzw hzwδ hinner_z)
    (fun Kset ↦ frobeniusMatrix_det_shift_eq_of_generic δ Kset hlam hw hwδ hz
      (fun k i ↦ by rw [add_comm]; exact hzw i k)
      (fun k i ↦ by rw [add_comm (w k) (z i)]; exact hzwδ i k) hinner_w)

private lemma exists_avoiding_three {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0) (a b c : ℂ) :
    ∃ lam : ℂ, f (lam + a) ≠ 0 ∧ f (lam + b) ≠ 0 ∧ f (lam + c) ≠ 0 := by
  have ha := isOpen_dense_ne_zero_comp_shift hf_diff hf_ne
    (L := fun t : ℂ ↦ t + a) (continuous_id.add continuous_const) (1 : ℂ) fun p t ↦ by simp; ring
  have hb := isOpen_dense_ne_zero_comp_shift hf_diff hf_ne
    (L := fun t : ℂ ↦ t + b) (continuous_id.add continuous_const) (1 : ℂ) fun p t ↦ by simp; ring
  have hc := isOpen_dense_ne_zero_comp_shift hf_diff hf_ne
    (L := fun t : ℂ ↦ t + c) (continuous_id.add continuous_const) (1 : ℂ) fun p t ↦ by simp; ring
  obtain ⟨lam, ⟨h1, h2⟩, h3⟩ := ((ha.2.inter_of_isOpen_left hb.2 ha.1).inter_of_isOpen_left hc.2
    (ha.1.inter hb.1)).nonempty
  exact ⟨lam, h1, h2, h3⟩

/-- **`(DD)` kernel sum identity** over $\mathbb{C}$ without auxiliary $\lambda$ for any nonzero
entire odd Riemann theta function `f`. -/
theorem ruijsenaars_kernel_DD_sum {n : ℕ} {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0)
    [EllipticDynamicalRMatrix.IsOddRiemannTheta f]
    {z w : Fin n → ℂ} {δ : ℂ} (r : ℕ)
    (hz : ∀ i j : Fin n, i ≠ j → f (z i - z j) ≠ 0)
    (hw : ∀ k l : Fin n, k ≠ l → f (w k - w l) ≠ 0)
    (hzwδ : ∀ i k : Fin n, f (z i + w k + δ) ≠ 0) :
    ∑ I : Finset (Fin n) with I.card = r,
      (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + δ) / f (z i - z j)) *
        (∏ i ∈ I, ∏ k : Fin n, f (z i + w k) / f (z i + w k + δ)) =
    ∑ Kset : Finset (Fin n) with Kset.card = r,
      (∏ k ∈ Kset, ∏ l ∈ Finset.univ \ Kset, f (w k - w l + δ) / f (w k - w l)) *
        (∏ k ∈ Kset, ∏ i : Fin n, f (w k + z i) / f (w k + z i + δ)) := by
  have haux : ∀ z' : Fin n → ℂ,
      (∀ i j : Fin n, i ≠ j → f (z' i - z' j) ≠ 0) →
      (∀ i k : Fin n, f (z' i + w k + δ) ≠ 0) → (∀ i k : Fin n, f (z' i + w k) ≠ 0) →
      ∑ I : Finset (Fin n) with I.card = r,
        (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z' i - z' j + δ) / f (z' i - z' j)) *
          (∏ i ∈ I, ∏ k : Fin n, f (z' i + w k) / f (z' i + w k + δ)) =
      ∑ Kset : Finset (Fin n) with Kset.card = r,
        (∏ k ∈ Kset, ∏ l ∈ Finset.univ \ Kset, f (w k - w l + δ) / f (w k - w l)) *
          (∏ k ∈ Kset, ∏ i : Fin n, f (w k + z' i) / f (w k + z' i + δ)) := by
    intro z' hz' hzwδ' hzw'
    obtain ⟨lam, hlam, hsum, hsumδ⟩ := exists_avoiding_three hf_diff hf_ne
      0 (∑ i, z' i + ∑ j, w j) (∑ i, z' i + ∑ j, w j + (r : ℂ) * δ)
    simp only [add_zero, ← add_assoc] at hlam hsum hsumδ
    refine ruijsenaars_kernel_DD_sum_of_det_eq δ r hlam hsum (fun _ ↦ hsumδ)
      hz' hw hzw' hzwδ' ?_ ?_
    · intro I; refine frobeniusMatrix_det_eq_complex hf_diff hf_ne hlam fun i k ↦ ?_
      by_cases hi : i ∈ I
      · rw [ite_eq_left hi, add_right_comm]; exact hzwδ' i k
      · rw [ite_eq_right hi]; exact hzw' i k
    · intro Kset; refine frobeniusMatrix_det_eq_complex hf_diff hf_ne hlam fun k i ↦ ?_
      by_cases hk : k ∈ Kset
      · rw [ite_eq_left hk, add_right_comm, add_comm (w k) (z' i)]; exact hzwδ' i k
      · rw [ite_eq_right hk, add_comm]; exact hzw' i k
  let S₁ := {z' : Fin n → ℂ | ∀ i j, i ≠ j → f (z' i - z' j) ≠ 0}
  let S₂ := {z' : Fin n → ℂ | ∀ i k, f (z' i + (w k + δ)) ≠ 0}
  let S₃ := {z' : Fin n → ℂ | ∀ i k, f (z' i + w k) ≠ 0}
  have hS₁ := isOpen_dense_ne_zero_pi_sub (n := n) hf_diff hf_ne
  have hS₂ := isOpen_dense_ne_zero_pi_add (n := n) (m := n) hf_diff hf_ne (fun _ k ↦ w k + δ)
  have hS₃ := isOpen_dense_ne_zero_pi_add (n := n) (m := n) hf_diff hf_ne (fun _ k ↦ w k)
  have hU_dense : Dense (S₁ ∩ S₂ ∩ S₃) :=
    (hS₁.2.inter_of_isOpen_left hS₂.2 hS₁.1).inter_of_isOpen_left hS₃.2 (hS₁.1.inter hS₂.1)
  have hcont_l : ContinuousAt (fun z' : Fin n → ℂ ↦
      ∑ I : Finset (Fin n) with I.card = r,
        (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z' i - z' j + δ) / f (z' i - z' j)) *
          (∏ i ∈ I, ∏ k : Fin n, f (z' i + w k) / f (z' i + w k + δ))) z := by
    refine tendsto_finsetSum _ fun I _ ↦ ContinuousAt.mul
      (tendsto_finsetProd _ fun i hi ↦ tendsto_finsetProd _ fun j hj ↦ ContinuousAt.div
        (hf_diff.continuous.continuousAt.comp
          ((((continuous_apply i).sub (continuous_apply j)).add continuous_const).continuousAt))
        (hf_diff.continuous.continuousAt.comp
          (((continuous_apply i).sub (continuous_apply j)).continuousAt))
        (hz i j fun heq ↦ (Finset.mem_sdiff.mp hj).2 (heq ▸ hi)))
      (tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun k _ ↦ ContinuousAt.div
        (hf_diff.continuous.continuousAt.comp
          (((continuous_apply i).add continuous_const).continuousAt))
        (hf_diff.continuous.continuousAt.comp
          ((((continuous_apply i).add continuous_const).add continuous_const).continuousAt))
        (hzwδ i k))
  have hcont_r : ContinuousAt (fun z' : Fin n → ℂ ↦
      ∑ Kset : Finset (Fin n) with Kset.card = r,
        (∏ k ∈ Kset, ∏ l ∈ Finset.univ \ Kset, f (w k - w l + δ) / f (w k - w l)) *
          (∏ k ∈ Kset, ∏ i : Fin n, f (w k + z' i) / f (w k + z' i + δ))) z := by
    refine tendsto_finsetSum _ fun Kset _ ↦ continuousAt_const.mul
      (tendsto_finsetProd _ fun k _ ↦ tendsto_finsetProd _ fun i _ ↦ ContinuousAt.div
        (hf_diff.continuous.continuousAt.comp
          ((continuous_const.add (continuous_apply i)).continuousAt))
        (hf_diff.continuous.continuousAt.comp
          (((continuous_const.add (continuous_apply i)).add continuous_const).continuousAt))
        (by rw [add_comm (w k) (z i)]; exact hzwδ i k))
  have hEqOn : ∀ z' ∈ S₁ ∩ S₂ ∩ S₃,
      ∑ I : Finset (Fin n) with I.card = r,
        (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z' i - z' j + δ) / f (z' i - z' j)) *
          (∏ i ∈ I, ∏ k : Fin n, f (z' i + w k) / f (z' i + w k + δ)) =
      ∑ Kset : Finset (Fin n) with Kset.card = r,
        (∏ k ∈ Kset, ∏ l ∈ Finset.univ \ Kset, f (w k - w l + δ) / f (w k - w l)) *
          (∏ k ∈ Kset, ∏ i : Fin n, f (w k + z' i) / f (w k + z' i + δ)) := by
    rintro z' ⟨⟨hz1, hz2⟩, hz3⟩
    exact haux z' hz1 (fun i k ↦ by simpa [S₂, add_assoc] using hz2 i k) hz3
  have hnebot : (nhdsWithin z (S₁ ∩ S₂ ∩ S₃)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hU_dense z)
  exact tendsto_nhds_unique (hcont_l.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont_r.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.Eventually.mono (eventually_nhdsWithin_of_forall fun _ hz' ↦ hEqOn _ hz')
        fun _ h ↦ h.symm))

end KajiharaNoumi

/-! ### 5. Key identity of Noumi--Sano -/

section KeyIdentity

private lemma isOpen_dense_ne_zero_pi_sum_sub {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0) (c : ℂ) :
    IsOpen {x : Fin n → ℂ | f (∑ k, x k - c) ≠ 0} ∧
      Dense {x : Fin n → ℂ | f (∑ k, x k - c) ≠ 0} := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine isOpen_dense_ne_zero_comp_shift hf_diff hf_ne
    (L := fun x : Fin n → ℂ ↦ ∑ k, x k - c)
    ((continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply k).sub continuous_const)
    (Function.update (0 : Fin n → ℂ) i₀ 1) fun p t ↦ ?_
  have hsum : (∑ k : Fin n, (p k + t * Function.update (0 : Fin n → ℂ) i₀ 1 k)) =
      (∑ k : Fin n, p k) + t := by
    rw [Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro b _ hbi; simp [Function.update_of_ne hbi]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hsum]; ring

private lemma oddRiemannTheta_key_identity_aux {n : ℕ}
    {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f) (hf_deriv : deriv f 0 ≠ 0)
    [EllipticDynamicalRMatrix.IsOddRiemannTheta f]
    {z w : Fin n → ℂ} (a : ℂ)
    (hwz : f (∑ k, w k - ∑ i, z i) ≠ 0)
    (hz : ∀ i j : Fin n, i ≠ j → f (z j - z i) ≠ 0)
    (hw : ∀ k l : Fin n, k ≠ l → f (w k - w l) ≠ 0)
    (hzw0 : ∀ i k : Fin n, f (w k - z i) ≠ 0)
    (hwza : ∀ i k : Fin n, f (w k - z i + a) ≠ 0) :
    ∑ I : Finset (Fin n),
      (-1 : ℂ) ^ I.card *
        (f (∑ k, w k - ∑ i, z i + (I.card : ℂ) * a) / f (∑ k, w k - ∑ i, z i)) *
        (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z j - z i + a) / f (z j - z i)) *
        (∏ i ∈ I, ∏ k : Fin n, f (w k - z i) / f (w k - z i + a)) = 0 := by
  have hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf_deriv (by simp [funext h])
  let S : ℂ := ∑ k, w k - ∑ i, z i
  have hS_eq : (∑ i, (-z) i + ∑ k, w k) = S := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, S]; ring
  have hf0 : f 0 = 0 := EllipticDynamicalRMatrix.IsOddRiemannTheta.map_zero f
  have htend_f0 : Filter.Tendsto (fun lam : ℂ ↦ f lam / lam)
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (deriv f 0)) := by
    have hd := (hf_diff 0).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at hd
    exact hd.congr fun t ↦ by rw [slope_def_field, sub_zero, hf0, sub_zero]
  have ht_add : ∀ c : ℂ, Filter.Tendsto (fun lam : ℂ ↦ f (lam + c))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (f c)) := fun c ↦ by
    have hc : Continuous (fun lam : ℂ ↦ f (lam + c)) :=
      hf_diff.continuous.comp (continuous_id.add continuous_const)
    simpa using (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
  have hev_lam_ne0 : ∀ᶠ lam in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, lam ≠ 0 :=
    eventually_nhdsWithin_of_forall fun _ h ↦ h
  have hev_flam : ∀ᶠ lam in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, f lam ≠ 0 :=
    (htend_f0.eventually (isOpen_compl_singleton.mem_nhds hf_deriv)).mono fun _ h ↦
      left_ne_zero_of_mul (by rwa [← div_eq_mul_inv])
  have hev_fS : ∀ᶠ lam in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, f (lam + S) ≠ 0 :=
    (ht_add S).eventually (isOpen_compl_singleton.mem_nhds hwz)
  let pref : ℂ → ℂ := fun lam ↦
    (f lam * ∏ i : Fin n, ∏ k : Fin n, f ((-z) i + w k)) /
      (f (lam + ∑ i, (-z) i + ∑ k, w k) * diffProd f (-z) * diffProd f w)
  let M : ℂ → Matrix (Fin n) (Fin n) ℂ := fun lam ↦
    frobeniusMatrix f lam (-z) w + (-1 : ℂ) • frobeniusMatrix f lam (fun i ↦ (-z) i + a) w
  let rhs : ℂ → ℂ := fun lam ↦
    ∑ I : Finset (Fin n),
      (-1 : ℂ) ^ I.card *
        (f (lam + ∑ i, (-z) i + ∑ k, w k + (I.card : ℂ) * a) /
          f (lam + ∑ i, (-z) i + ∑ k, w k)) *
        (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f ((-z) i - (-z) j + a) / f ((-z) i - (-z) j)) *
        (∏ i ∈ I, ∏ k : Fin n, f ((-z) i + w k) / f ((-z) i + w k + a))
  have hz' : ∀ i j : Fin n, i ≠ j → f ((-z) i - (-z) j) ≠ 0 := fun i j hij ↦ by
    rw [show (-z) i - (-z) j = z j - z i by simp; ring]; exact hz i j hij
  have hzw' : ∀ i k : Fin n, f ((-z) i + w k) ≠ 0 := fun i k ↦ by
    rw [show (-z) i + w k = w k - z i by simp; ring]; exact hzw0 i k
  have hzwδ' : ∀ i k : Fin n, f ((-z) i + w k + a) ≠ 0 := fun i k ↦ by
    rw [show (-z) i + w k + a = w k - z i + a by simp; ring]; exact hwza i k
  have hev_eq : ∀ᶠ lam in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, pref lam * (M lam).det = rhs lam := by
    filter_upwards [hev_flam, hev_fS] with lam hflam hfS
    exact frobenius_shift_generating_eq hf_diff hf_ne a (-1) hflam
      (by rwa [add_assoc, hS_eq]) hz' hw hzw' hzwδ'
  have htend_pref : Filter.Tendsto pref (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds 0) := by
    have ht_f : Filter.Tendsto f (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds 0) := by
      simpa [hf0] using (hf_diff.continuous.continuousAt (x := (0 : ℂ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have ht_num : Filter.Tendsto
        (fun lam : ℂ ↦ f lam * ∏ i : Fin n, ∏ k : Fin n, f ((-z) i + w k))
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds 0) := by simpa using ht_f.mul tendsto_const_nhds
    have ht_fS : Filter.Tendsto (fun lam : ℂ ↦ f (lam + ∑ i, (-z) i + ∑ k, w k))
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (f S)) := by
      convert ht_add S using 2 with lam; rw [add_assoc, hS_eq]
    have ht_den := ((ht_fS.mul tendsto_const_nhds).mul tendsto_const_nhds :
      Filter.Tendsto (fun lam : ℂ ↦
        f (lam + ∑ i, (-z) i + ∑ k, w k) * diffProd f (-z) * diffProd f w)
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (f S * diffProd f (-z) * diffProd f w)))
    have hden_ne : f S * diffProd f (-z) * diffProd f w ≠ 0 := mul_ne_zero
      (mul_ne_zero hwz (diffProd_ne_zero fun i j hij ↦ hz' i j (ne_of_lt hij)))
      (diffProd_ne_zero fun i j hij ↦ hw i j (ne_of_lt hij))
    have hd := ht_num.div ht_den hden_ne
    rw [zero_div] at hd
    exact hd
  let L : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k ↦
    (deriv f 0)⁻¹ *
      (deriv f (w k - z i) / f (w k - z i) - deriv f (w k - z i + a) / f (w k - z i + a))
  have htend_M : Filter.Tendsto (fun lam : ℂ ↦ (M lam).det)
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds L.det) := by
    refine tendsto_matrix_det fun i k ↦ ?_
    have hslope : ∀ c : ℂ, Filter.Tendsto (fun lam : ℂ ↦ (f (c + lam) - f c) / lam)
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (deriv f c)) := fun c ↦ by
      have hd := (hf_diff c).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd
      exact hd.congr fun t ↦ by rw [smul_eq_mul, inv_mul_eq_div]
    have htend_entry : Filter.Tendsto (fun lam : ℂ ↦ (f lam / lam)⁻¹ *
        (((f (w k - z i + lam) - f (w k - z i)) / lam) / f (w k - z i) -
          ((f (w k - z i + a + lam) - f (w k - z i + a)) / lam) / f (w k - z i + a)))
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (L i k)) :=
      (htend_f0.inv₀ hf_deriv).mul
        (((hslope (w k - z i)).div_const (f (w k - z i))).sub
          ((hslope (w k - z i + a)).div_const (f (w k - z i + a))))
    refine htend_entry.congr' ?_
    filter_upwards [hev_lam_ne0, hev_flam] with lam hlam0 hflam
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, frobeniusMatrix_apply,
      Pi.neg_apply]
    rw [show lam + -z i + w k = w k - z i + lam by ring, show -z i + w k = w k - z i by ring,
      show lam + (-z i + a) + w k = w k - z i + a + lam by ring,
      show -z i + a + w k = w k - z i + a by ring]
    field_simp [hlam0, hflam, hzw0 i k, hwza i k]; ring
  have htend_rhs : Filter.Tendsto rhs (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds
      (∑ I : Finset (Fin n),
        (-1 : ℂ) ^ I.card *
          (f (∑ k, w k - ∑ i, z i + (I.card : ℂ) * a) / f (∑ k, w k - ∑ i, z i)) *
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z j - z i + a) / f (z j - z i)) *
          (∏ i ∈ I, ∏ k : Fin n, f (w k - z i) / f (w k - z i + a)))) := by
    have hrhs_eq : rhs = fun lam : ℂ ↦
        ∑ I : Finset (Fin n),
          (-1 : ℂ) ^ I.card * (f (lam + (S + (I.card : ℂ) * a)) / f (lam + S)) *
            (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z j - z i + a) / f (z j - z i)) *
            (∏ i ∈ I, ∏ k : Fin n, f (w k - z i) / f (w k - z i + a)) := by
      ext lam; refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [add_assoc lam (∑ i, (-z) i), hS_eq, add_assoc lam S]
      congr 1
      · congr 1
        refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
        rw [show (-z) i - (-z) j = z j - z i by simp; ring]
      · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
        rw [show (-z) i + w k = w k - z i by simp; ring]
    rw [hrhs_eq]
    refine tendsto_finsetSum _ fun I _ ↦
      ((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds).mul tendsto_const_nhds
    have hd : Filter.Tendsto (fun lam : ℂ ↦ f (lam + (S + (I.card : ℂ) * a)) / f (lam + S))
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (f (S + (I.card : ℂ) * a) / f S)) :=
      (ht_add (S + (I.card : ℂ) * a)).div (ht_add S) hwz
    simpa [S] using hd
  exact tendsto_nhds_unique (htend_rhs.congr' (Filter.Eventually.mono hev_eq fun _ h ↦ h.symm))
    (by simpa using htend_pref.mul htend_M)

/-- **Noumi--Sano functional key identity** over $\mathbb{C}$ for $n \ge 1$ and any entire odd
Riemann theta function `f` with $f'(0) \ne 0$. -/
theorem oddRiemannTheta_key_identity {n : ℕ} (hn : 1 ≤ n)
    {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f) (hf_deriv : deriv f 0 ≠ 0)
    [EllipticDynamicalRMatrix.IsOddRiemannTheta f]
    {z w : Fin n → ℂ} {a : ℂ}
    (hwz : f (∑ k, w k - ∑ i, z i) ≠ 0)
    (hz : ∀ i j : Fin n, i ≠ j → f (z j - z i) ≠ 0)
    (hwza : ∀ i k : Fin n, f (w k - z i + a) ≠ 0) :
    ∑ I : Finset (Fin n),
      (-1 : ℂ) ^ I.card *
        (f (∑ k, w k - ∑ i, z i + (I.card : ℂ) * a) / f (∑ k, w k - ∑ i, z i)) *
        (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z j - z i + a) / f (z j - z i)) *
        (∏ i ∈ I, ∏ k : Fin n, f (w k - z i) / f (w k - z i + a)) = 0 := by
  have hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf_deriv (by simp [funext h])
  let S₁ := {w' : Fin n → ℂ | f (∑ k, w' k - ∑ i, z i) ≠ 0}
  let S₂ := {w' : Fin n → ℂ | ∀ k i, f (w' k + (-z i + a)) ≠ 0}
  let S₃ := {w' : Fin n → ℂ | ∀ k i, f (w' k + (-z i)) ≠ 0}
  let S₄ := {w' : Fin n → ℂ | ∀ k l, k ≠ l → f (w' k - w' l) ≠ 0}
  have hS₁ := isOpen_dense_ne_zero_pi_sum_sub hn hf_diff hf_ne (∑ i, z i)
  have hS₂ := isOpen_dense_ne_zero_pi_add (n := n) (m := n) hf_diff hf_ne (fun _ i ↦ -z i + a)
  have hS₃ := isOpen_dense_ne_zero_pi_add (n := n) (m := n) hf_diff hf_ne (fun _ i ↦ -z i)
  have hS₄ := isOpen_dense_ne_zero_pi_sub (n := n) hf_diff hf_ne
  have hU_dense : Dense (S₁ ∩ S₂ ∩ S₃ ∩ S₄) :=
    ((hS₁.2.inter_of_isOpen_left hS₂.2 hS₁.1).inter_of_isOpen_left hS₃.2
      (hS₁.1.inter hS₂.1)).inter_of_isOpen_left hS₄.2 ((hS₁.1.inter hS₂.1).inter hS₃.1)
  let G : (Fin n → ℂ) → ℂ := fun w' ↦
    ∑ I : Finset (Fin n),
      (-1 : ℂ) ^ I.card *
        (f (∑ k, w' k - ∑ i, z i + (I.card : ℂ) * a) / f (∑ k, w' k - ∑ i, z i)) *
        (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z j - z i + a) / f (z j - z i)) *
        (∏ i ∈ I, ∏ k : Fin n, f (w' k - z i) / f (w' k - z i + a))
  have hcont : ContinuousAt G w := by
    refine tendsto_finsetSum _ fun I _ ↦
      (((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds).mul ?_)
    · refine ContinuousAt.div ?_ ?_ hwz
      · exact hf_diff.continuous.continuousAt.comp
          ((((continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply k).sub
            continuous_const).add continuous_const).continuousAt)
      · exact hf_diff.continuous.continuousAt.comp
          (((continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply k).sub
            continuous_const).continuousAt)
    · refine tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun k _ ↦ ContinuousAt.div ?_ ?_ ?_
      · exact hf_diff.continuous.continuousAt.comp
          (((continuous_apply k).sub continuous_const).continuousAt)
      · exact hf_diff.continuous.continuousAt.comp
          ((((continuous_apply k).sub continuous_const).add continuous_const).continuousAt)
      · exact hwza i k
  have hEqOn : ∀ w' ∈ S₁ ∩ S₂ ∩ S₃ ∩ S₄, G w' = 0 := by
    rintro w' ⟨⟨⟨hw1, hw2⟩, hw3⟩, hw4⟩
    exact oddRiemannTheta_key_identity_aux hf_diff hf_deriv a hw1 hz hw4
      (fun i k ↦ by simpa [S₃, sub_eq_add_neg] using hw3 k i)
      (fun i k ↦ by simpa [S₂, sub_eq_add_neg, add_assoc] using hw2 k i)
  have hnebot : (nhdsWithin w (S₁ ∩ S₂ ∩ S₃ ∩ S₄)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hU_dense w)
  exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (Filter.Eventually.mono
      (eventually_nhdsWithin_of_forall fun _ hw' ↦ hEqOn _ hw') fun _ h ↦ h.symm))

end KeyIdentity

end RuijsenaarsMacdonald
