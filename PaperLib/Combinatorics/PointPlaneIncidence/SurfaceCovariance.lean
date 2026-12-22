/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.PointPlaneIncidence.SurfaceForms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# `GL₄`-Covariance of Surface Fundamental Forms and Divisibility

This module proves that for an irreducible homogeneous surface `V(g) ⊂ ℙ³(K)` of degree `e`
over an algebraically closed field `K` (with `∂₂ g ≠ 0`) and any invertible linear change of
coordinates `T ∈ GL₄(K)` sending `g` to `g' := linearSubst T g`:
- `dvd_surfDisc_linearSubst`: `g ∣ surfDisc g → g' ∣ surfDisc g'`.
- `dvd_surfABC_linearSubst`: `(g ∣ surfA g ∧ g ∣ surfB g ∧ g ∣ surfC g) →`
  `g' ∣ surfA g' ∧ g' ∣ surfB g' ∧ g' ∣ surfC g'`.
- `dvd_surfMinors_linearSubst`: `(g ∣ surfMinor0 g ∧ ... ∧ g ∣ surfMinor3 g) →`
  `g' ∣ surfMinor0 g' ∧ ... ∧ g' ∣ surfMinor3 g'`.
-/

open scoped Finset

namespace Projectivization

/-! ### 1. Basic `GL_n` substitution and degree-divisibility lemmas -/

public lemma linearSubst_irreducible {n : ℕ} {K : Type*} [Field K]
    {T : Matrix (Fin n) (Fin n) K} (hT : IsUnit T.det)
    {g : MvPolynomial (Fin n) K} (hg : Irreducible g) :
    Irreducible (MvPolynomial.linearSubst T g) := by
  have hT' : (Matrix.nonsingInvUnit T hT : Matrix (Fin n) (Fin n) K) = T := rfl
  rw [← hT', ← MvPolynomial.linearSubstAlgEquiv_apply]
  exact (MulEquiv.irreducible_iff
    (MvPolynomial.linearSubstAlgEquiv (Matrix.nonsingInvUnit T hT)).toMulEquiv).mpr hg

public lemma linearSubst_ne_zero {n : ℕ} {K : Type*} [Field K]
    {T : Matrix (Fin n) (Fin n) K} (hT : IsUnit T.det)
    {f : MvPolynomial (Fin n) K} (hf : f ≠ 0) :
    MvPolynomial.linearSubst T f ≠ 0 :=
  (map_ne_zero_iff _ (MvPolynomial.linearSubst_injective hT.ne_zero)).mpr hf

public lemma linearSubst_dvd_iff {n : ℕ} {K : Type*} [Field K]
    {T : Matrix (Fin n) (Fin n) K} (hT : IsUnit T.det)
    {f h : MvPolynomial (Fin n) K} :
    MvPolynomial.linearSubst T f ∣ MvPolynomial.linearSubst T h ↔ f ∣ h := by
  have hT' : (Matrix.nonsingInvUnit T hT : Matrix (Fin n) (Fin n) K) = T := rfl
  rw [← hT', ← MvPolynomial.linearSubstAlgEquiv_apply, ← MvPolynomial.linearSubstAlgEquiv_apply]
  exact map_dvd_iff (MvPolynomial.linearSubstAlgEquiv (Matrix.nonsingInvUnit T hT))

public lemma isHomogeneous_pderiv_of_hom {n d : ℕ} {K : Type*} [Field K]
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) (i : Fin n) :
    (MvPolynomial.pderiv i f).IsHomogeneous (d - 1) :=
  hf.pderiv

public lemma not_dvd_of_hom_lt {n e d : ℕ} {K : Type*} [CommRing K]
    {g h : MvPolynomial (Fin n) K} (hg : g.IsHomogeneous e) (hh : h.IsHomogeneous d)
    (hh_ne : h ≠ 0) (hd : d < e) : ¬ g ∣ h := by
  classical
  rintro ⟨q, hq⟩
  have hex : ∃ u : Fin n →₀ ℕ, h.coeff u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hh_ne (MvPolynomial.ext _ _ fun u ↦ by simpa using hall u)
  obtain ⟨u, hu⟩ := hex
  have hu_deg : u.degree = d := by
    by_contra hne
    exact hu (hh.coeff_eq_zero hne)
  rw [hq, MvPolynomial.coeff_mul] at hu
  obtain ⟨x, hx, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have hg_ne : g.coeff x.1 ≠ 0 := left_ne_zero_of_mul hx_ne
  have hx1_deg : x.1.degree = e := by
    by_contra hne
    exact hg_ne (hg.coeff_eq_zero hne)
  have hadd : u.degree = x.1.degree + x.2.degree := by
    have hsum : x.1 + x.2 = u := Finset.mem_antidiagonal.mp hx
    rw [← hsum]
    change (x.1 + x.2).sum (fun _ k ↦ k) = x.1.sum (fun _ k ↦ k) + x.2.sum (fun _ k ↦ k)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
      Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [add_apply, Finset.sum_add_distrib]
  omega

/-- Discriminant covariance under linear change of variables in a binary quadratic form. -/
public lemma quadDisc_linear_subst {R : Type*} [CommRing R] (a b c p q r u : R) :
    quadDisc (a * p ^ 2 + b * p * r + c * r ^ 2)
      (2 * a * p * q + b * (p * u + q * r) + 2 * c * r * u)
      (a * q ^ 2 + b * q * u + c * u ^ 2) =
      (p * u - q * r) ^ 2 * quadDisc a b c := by
  simp only [quadDisc_def]
  ring

/-! ### 2. Truncated polynomial algebra modulo `X⁴` -/

private lemma coeff_mul_congr_le_three {B : Type*} [CommRing B]
    {P₁ P₂ Q₁ Q₂ : Polynomial B}
    (hP : ∀ k ≤ 3, P₁.coeff k = P₂.coeff k)
    (hQ : ∀ k ≤ 3, Q₁.coeff k = Q₂.coeff k) :
    ∀ k ≤ 3, (P₁ * Q₁).coeff k = (P₂ * Q₂).coeff k := by
  intro k hk
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_antidiagonal.mp hx
  rw [hP x.1 (by omega), hQ x.2 (by omega)]

private lemma eval₂_mod_four {K B : Type*} [CommRing K] [CommRing B]
    (ι : K →+* Polynomial B) (y₁ y₂ : Fin 4 → Polynomial B)
    (hy : ∀ i k, k ≤ 3 → (y₁ i).coeff k = (y₂ i).coeff k)
    (f : MvPolynomial (Fin 4) K) :
    ∀ k ≤ 3,
      (MvPolynomial.eval₂ ι y₁ f).coeff k = (MvPolynomial.eval₂ ι y₂ f).coeff k := by
  induction f using MvPolynomial.induction_on with
  | C c => intro k _; simp
  | add p q hp hq =>
    intro k hk
    simp only [MvPolynomial.eval₂_add, Polynomial.coeff_add, hp k hk, hq k hk]
  | mul_X p i hp =>
    intro k hk
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact coeff_mul_congr_le_three hp (hy i) k hk

private noncomputable def polyC {B : Type*} [CommRing B] (α : B) : Polynomial B :=
  1 - Polynomial.C α * Polynomial.X + Polynomial.C (α ^ 2) * Polynomial.X ^ 2 -
    Polynomial.C (α ^ 3) * Polynomial.X ^ 3

private noncomputable def polyU {B : Type*} [CommRing B] (α : B) : Polynomial B :=
  Polynomial.X - Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C (α ^ 2) * Polynomial.X ^ 3

private lemma coeff_polyC_zero {B : Type*} [CommRing B] (α : B) :
    (polyC α).coeff 0 = 1 := by
  simp [polyC]

private lemma coeff_polyC_one {B : Type*} [CommRing B] (α : B) :
    (polyC α).coeff 1 = -α := by
  simp [polyC, Polynomial.coeff_one, Polynomial.coeff_mul_X_pow']

private lemma coeff_polyC_pow {B : Type*} [CommRing B] (α : B) (e : ℕ) :
    ((polyC α) ^ e).coeff 0 = 1 ∧ ((polyC α) ^ e).coeff 1 = -((e : B) * α) := by
  induction e with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ]
    constructor
    · rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        ih.1, coeff_polyC_zero, mul_one]
    · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ih.1, ih.2,
        coeff_polyC_zero, coeff_polyC_one]
      push_cast
      ring

private lemma coeff_polyU_pow_ge_four {B : Type*} [CommRing B] (α : B)
    {n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ 3) : ((polyU α) ^ n).coeff k = 0 := by
  have hfac : polyU α = Polynomial.X *
      (1 - Polynomial.C α * Polynomial.X + Polynomial.C (α ^ 2) * Polynomial.X ^ 2) := by
    unfold polyU; ring
  rw [hfac, mul_pow, Polynomial.coeff_X_pow_mul']
  split_ifs with hle
  · omega
  · rfl

private lemma coeff_polyU_pow_small {B : Type*} [CommRing B] (α : B) :
    ((polyU α) ^ 1).coeff 0 = 0 ∧ ((polyU α) ^ 1).coeff 1 = 1 ∧
      ((polyU α) ^ 1).coeff 2 = -α ∧ ((polyU α) ^ 1).coeff 3 = α ^ 2 ∧
    ((polyU α) ^ 2).coeff 0 = 0 ∧ ((polyU α) ^ 2).coeff 1 = 0 ∧
      ((polyU α) ^ 2).coeff 2 = 1 ∧ ((polyU α) ^ 2).coeff 3 = -(2 * α) ∧
    ((polyU α) ^ 3).coeff 0 = 0 ∧ ((polyU α) ^ 3).coeff 1 = 0 ∧
      ((polyU α) ^ 3).coeff 2 = 0 ∧ ((polyU α) ^ 3).coeff 3 = 1 := by
  have h1 : (polyU α) ^ 1 =
      Polynomial.C 1 * Polynomial.X ^ 1 + Polynomial.C (-α) * Polynomial.X ^ 2 +
        Polynomial.C (α ^ 2) * Polynomial.X ^ 3 := by
    unfold polyU; simp only [pow_one, map_one, one_mul, map_neg]; ring
  have h2 : (polyU α) ^ 2 =
      Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-(2 * α)) * Polynomial.X ^ 3 +
        Polynomial.X ^ 4 * (Polynomial.C (3 * α ^ 2) - Polynomial.C (2 * α ^ 3) * Polynomial.X +
          Polynomial.C (α ^ 4) * Polynomial.X ^ 2) := by
    unfold polyU
    simp only [map_one, one_mul, map_neg, map_mul, map_ofNat, map_pow]
    ring
  have h3 : (polyU α) ^ 3 =
      Polynomial.C 1 * Polynomial.X ^ 3 +
        Polynomial.X ^ 4 * (Polynomial.C (-(3 * α)) +
          Polynomial.C (6 * α ^ 2) * Polynomial.X -
          Polynomial.C (7 * α ^ 3) * Polynomial.X ^ 2 +
          Polynomial.C (6 * α ^ 4) * Polynomial.X ^ 3 -
          Polynomial.C (3 * α ^ 5) * Polynomial.X ^ 4 +
          Polynomial.C (α ^ 6) * Polynomial.X ^ 5) := by
    unfold polyU
    simp only [map_one, one_mul, map_neg, map_mul, map_ofNat, map_pow]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [h1, h2, h3, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_X_pow_mul'] <;>
    norm_num

private lemma coeff_eval₂_polyU {B : Type*} [CommRing B] (α : B) (P : Polynomial B) :
    (Polynomial.eval₂RingHom Polynomial.C (polyU α) P).coeff 0 = P.coeff 0 ∧
    (Polynomial.eval₂RingHom Polynomial.C (polyU α) P).coeff 1 = P.coeff 1 ∧
    (Polynomial.eval₂RingHom Polynomial.C (polyU α) P).coeff 2 = P.coeff 2 - α * P.coeff 1 ∧
    (Polynomial.eval₂RingHom Polynomial.C (polyU α) P).coeff 3 =
      P.coeff 3 - 2 * α * P.coeff 2 + α ^ 2 * P.coeff 1 := by
  have hu := coeff_polyU_pow_small α
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [map_add, Polynomial.coeff_add, hp.1, hq.1]
    · simp only [map_add, Polynomial.coeff_add, hp.2.1, hq.2.1]
    · simp only [map_add, Polynomial.coeff_add, hp.2.2.1, hq.2.2.1]; ring
    · simp only [map_add, Polynomial.coeff_add, hp.2.2.2, hq.2.2.2]; ring
  | monomial n a =>
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.coeff_C_mul,
      Polynomial.coeff_monomial]
    rcases n with _ | _ | _ | _ | n
    · simp [Polynomial.coeff_one]
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1] <;> norm_num <;> ring
    · refine ⟨by simp [hu.2.2.2.2.1], by simp [hu.2.2.2.2.2.1],
        by simp [hu.2.2.2.2.2.2.1], by simp [hu.2.2.2.2.2.2.2.1]; ring⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (simp only [hu.2.2.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.2.2.1,
          hu.2.2.2.2.2.2.2.2.2.2.2]; norm_num)
    · have h0 := coeff_polyU_pow_ge_four α (n := n + 4) (k := 0) (by omega) (by omega)
      have h1 := coeff_polyU_pow_ge_four α (n := n + 4) (k := 1) (by omega) (by omega)
      have h2 := coeff_polyU_pow_ge_four α (n := n + 4) (k := 2) (by omega) (by omega)
      have h3 := coeff_polyU_pow_ge_four α (n := n + 4) (k := 3) (by omega) (by omega)
      simp [h0, h1, h2, h3]

private lemma polyC_mul_linear_mod_four {B : Type*} [CommRing B] (α a b : B) :
    ∀ k ≤ 3, (polyC α * (Polynomial.C a + Polynomial.X * Polynomial.C (b + α * a))).coeff k =
      (Polynomial.C a + polyU α * Polynomial.C b).coeff k := by
  have hdiff : polyC α * (Polynomial.C a + Polynomial.X * Polynomial.C (b + α * a)) =
      Polynomial.C a + polyU α * Polynomial.C b -
        Polynomial.X ^ 4 * Polynomial.C (α ^ 3 * (b + α * a)) := by
    unfold polyC polyU
    simp only [map_add, map_mul, map_pow]
    ring
  intro k hk
  rw [hdiff, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
  split_ifs with hle
  · omega
  · rw [sub_zero]

/-! ### 3. Pointwise `GL₄`-covariance of `surfP2` and `surfP3` -/

private lemma coeff_m2_C_mul_X {K : Type*} [CommRing K] (c : K) (a b i j : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a *
      MvPolynomial.X (1 : Fin 2) ^ b).coeff (m2 i j) =
      if i = a ∧ j = b then c else 0 := by
  have hX : MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b =
      MvPolynomial.monomial (m2 a b) (1 : K) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]; rfl
  rw [mul_assoc, hX, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  have heq : m2 i j = m2 a b ↔ i = a ∧ j = b := by
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simp only [m2_def, add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
        Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero, zero_add] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [heq, mul_ite, mul_one, mul_zero]

private lemma quad_coeffs_eq {K : Type*} [CommRing K] {a₁ b₁ c₁ a₂ b₂ c₂ : K}
    (h : MvPolynomial.C a₁ * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b₁ * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C c₁ * MvPolynomial.X 1 ^ 2 =
      MvPolynomial.C a₂ * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b₂ * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C c₂ * MvPolynomial.X 1 ^ 2) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hcoeff := fun i j ↦ congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (m2 i j)) h
  have h20 := hcoeff 2 0
  have h11 := hcoeff 1 1
  have h02 := hcoeff 0 2
  have hfmt : ∀ (x y z : K) (i j : ℕ),
      (MvPolynomial.C x * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C y * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C z * MvPolynomial.X 1 ^ 2).coeff (m2 i j) =
      (if i = 2 ∧ j = 0 then x else 0) + (if i = 1 ∧ j = 1 then y else 0) +
        (if i = 0 ∧ j = 2 then z else 0) := fun x y z i j ↦ by
    simp only [AddMonoidAlgebra.coeff_add, add_apply]
    have hx := coeff_m2_C_mul_X x 2 0 i j
    have hy := coeff_m2_C_mul_X y 1 1 i j
    have hz := coeff_m2_C_mul_X z 0 2 i j
    simp only [pow_zero, pow_one, mul_one] at hx hy hz
    rw [hx, hy, hz]
  simp only [hfmt] at h20 h11 h02
  refine ⟨by simpa using h20, by simpa using h11, by simpa using h02⟩

private lemma cubic_coeffs_eq {K : Type*} [CommRing K]
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : K}
    (h : MvPolynomial.C a₁ * MvPolynomial.X (0 : Fin 2) ^ 3 +
        MvPolynomial.C b₁ * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C c₁ * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C d₁ * MvPolynomial.X 1 ^ 3 =
      MvPolynomial.C a₂ * MvPolynomial.X (0 : Fin 2) ^ 3 +
        MvPolynomial.C b₂ * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C c₂ * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C d₂ * MvPolynomial.X 1 ^ 3) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  have hcoeff := fun i j ↦ congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (m2 i j)) h
  have h30 := hcoeff 3 0
  have h21 := hcoeff 2 1
  have h12 := hcoeff 1 2
  have h03 := hcoeff 0 3
  have hfmt : ∀ (w x y z : K) (i j : ℕ),
      (MvPolynomial.C w * MvPolynomial.X (0 : Fin 2) ^ 3 +
        MvPolynomial.C x * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C y * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C z * MvPolynomial.X 1 ^ 3).coeff (m2 i j) =
      (if i = 3 ∧ j = 0 then w else 0) + (if i = 2 ∧ j = 1 then x else 0) +
        (if i = 1 ∧ j = 2 then y else 0) + (if i = 0 ∧ j = 3 then z else 0) := by
    intro w x y z i j
    simp only [AddMonoidAlgebra.coeff_add, add_apply]
    have hw := coeff_m2_C_mul_X w 3 0 i j
    have hx := coeff_m2_C_mul_X x 2 1 i j
    have hy := coeff_m2_C_mul_X y 1 2 i j
    have hz := coeff_m2_C_mul_X z 0 3 i j
    simp only [pow_zero, pow_one, mul_one] at hw hx hy hz
    rw [hw, hx, hy, hz]
  simp only [hfmt] at h30 h21 h12 h03
  refine ⟨by simpa using h30, by simpa using h21, by simpa using h12, by simpa using h03⟩

private lemma map_surfP2_eq {K : Type*} [Field K] {e : ℕ}
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) (v : Fin 4 → K) :
    MvPolynomial.map (MvPolynomial.eval v) (surfP2 g) =
      MvPolynomial.C (MvPolynomial.eval v (surfA g)) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (MvPolynomial.eval v (surfB g)) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C (MvPolynomial.eval v (surfC g)) * MvPolynomial.X 1 ^ 2 := by
  have h := eq_quad_of_isHomogeneous_two (isHomogeneous_surfP2 hg)
  have hm := congrArg (MvPolynomial.map (MvPolynomial.eval v)) h
  simpa only [map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
    surfA_def, surfB_def, surfC_def] using hm

private lemma map_surfP3_eq {K : Type*} [Field K] {e : ℕ}
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) (v : Fin 4 → K) :
    MvPolynomial.map (MvPolynomial.eval v) (surfP3 g) =
      MvPolynomial.C (MvPolynomial.eval v (surfD0 g)) * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C (MvPolynomial.eval v (surfD1 g)) * MvPolynomial.X 0 ^ 2 *
          MvPolynomial.X 1 +
        MvPolynomial.C (MvPolynomial.eval v (surfD2 g)) * MvPolynomial.X 0 *
          MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (MvPolynomial.eval v (surfD3 g)) * MvPolynomial.X 1 ^ 3 := by
  have h := eq_cubic_of_isHomogeneous_three (isHomogeneous_surfP3 hg)
  have hm := congrArg (MvPolynomial.map (MvPolynomial.eval v)) h
  simpa only [map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
    surfD0_def, surfD1_def, surfD2_def, surfD3_def] using hm

/-- Pointwise covariance of the second and third fundamental forms under `T ∈ GL₄(K)`. -/
public theorem surfForms_linearSubst_at_point {K : Type*} [Field K] {e : ℕ}
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e)
    (T : Matrix (Fin 4) (Fin 4) K) (v' : Fin 4 → K)
    (hv' : MvPolynomial.eval v' (MvPolynomial.linearSubst T g) = 0)
    (hv3 : T.mulVec v' 3 ≠ 0)
    (hg2 : MvPolynomial.eval (T.mulVec v') (MvPolynomial.pderiv 2 g) ≠ 0) :
    ∃ p q r u γ₀ γ₁ : K,
      let φ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K :=
        MvPolynomial.eval₂Hom MvPolynomial.C
          ![MvPolynomial.C p * MvPolynomial.X 0 + MvPolynomial.C q * MvPolynomial.X 1,
            MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C u * MvPolynomial.X 1]
      MvPolynomial.map (MvPolynomial.eval v') (surfP2 (MvPolynomial.linearSubst T g)) =
        φ (MvPolynomial.map (MvPolynomial.eval (T.mulVec v')) (surfP2 g)) ∧
      MvPolynomial.map (MvPolynomial.eval v') (surfP3 (MvPolynomial.linearSubst T g)) =
        φ (MvPolynomial.map (MvPolynomial.eval (T.mulVec v')) (surfP3 g)) +
          (MvPolynomial.C γ₀ * MvPolynomial.X 0 + MvPolynomial.C γ₁ * MvPolynomial.X 1) *
            MvPolynomial.map (MvPolynomial.eval v') (surfP2 (MvPolynomial.linearSubst T g)) := by
  let g' := MvPolynomial.linearSubst T g
  let v : Fin 4 → K := T.mulVec v'
  let B := MvPolynomial (Fin 2) K
  let ev' : MvPolynomial (Fin 4) K →+* K := MvPolynomial.eval v'
  let ev : MvPolynomial (Fin 4) K →+* K := MvPolynomial.eval v
  let x' : Fin 4 → B := fun i ↦ MvPolynomial.C (v' i)
  let w' : Fin 4 → B := fun i ↦
    MvPolynomial.X 0 * MvPolynomial.C (ev' (tanVec1 g' i)) +
      MvPolynomial.X 1 * MvPolynomial.C (ev' (tanVec2 g' i))
  let Q' : Polynomial B := lineTaylor MvPolynomial.C x' w' g'
  have hQ'_eq : Q' = (taylorMap g' g').map (MvPolynomial.map ev') := by
    rw [taylorMap_def, lineTaylor_map]
    have h1 : (MvPolynomial.map (σ := Fin 2) ev').comp
        ((MvPolynomial.C (σ := Fin 2) (R := MvPolynomial (Fin 4) K)).comp
          MvPolynomial.C) = MvPolynomial.C := by
      ext c; simp [ev']
    have h2 : (⇑(MvPolynomial.map (σ := Fin 2) ev') ∘
        fun i ↦ MvPolynomial.C (MvPolynomial.X i)) = x' := by
      funext i; simp [x', ev']
    have h3 : (⇑(MvPolynomial.map (σ := Fin 2) ev') ∘ fun i ↦
        MvPolynomial.X (0 : Fin 2) * MvPolynomial.C (tanVec1 g' i) +
          MvPolynomial.X 1 * MvPolynomial.C (tanVec2 g' i)) = w' := by
      funext i; simp [w', ev']
    rw [h1, h2, h3]
  have hQ'_0 : Q'.coeff 0 = 0 := by
    rw [coeff_zero_lineTaylor]
    have hcomp : MvPolynomial.eval₂ MvPolynomial.C x' g' = MvPolynomial.C (ev' g') := by
      have hh : MvPolynomial.eval₂Hom MvPolynomial.C x' = MvPolynomial.C.comp ev' := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [ev']
        · intro i; simp [x', ev']
      exact RingHom.congr_fun hh g'
    rw [hcomp, show ev' g' = 0 from hv', map_zero]
  have hQ'_1 : Q'.coeff 1 = 0 := by
    rw [coeff_one_lineTaylor]
    have hcomp : ∀ i : Fin 4, MvPolynomial.eval₂ MvPolynomial.C x' (MvPolynomial.pderiv i g') =
        MvPolynomial.C (ev' (MvPolynomial.pderiv i g')) := fun i ↦ by
      have hh : MvPolynomial.eval₂Hom MvPolynomial.C x' = MvPolynomial.C.comp ev' := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [ev']
        · intro j; simp [x', ev']
      exact RingHom.congr_fun hh (MvPolynomial.pderiv i g')
    simp_rw [hcomp]
    rw [Fin.sum_univ_four]
    simp only [w', tanVec1_def, tanVec2_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_three,
      map_zero, map_neg, mul_zero, add_zero]
    ring
  let x : Fin 4 → B := fun i ↦ MvPolynomial.C (v i)
  let t1 : Fin 4 → K := fun i ↦ ∑ j : Fin 4, T i j * ev' (tanVec1 g' j)
  let t2 : Fin 4 → K := fun i ↦ ∑ j : Fin 4, T i j * ev' (tanVec2 g' j)
  let Tw' : Fin 4 → B := fun i ↦
    MvPolynomial.C (t1 i) * MvPolynomial.X 0 + MvPolynomial.C (t2 i) * MvPolynomial.X 1
  have hQ'_sub : Q' = lineTaylor MvPolynomial.C x Tw' g := by
    dsimp only [Q', g']
    rw [lineTaylor_linearSubst]
    have hx_eq : (fun i ↦ ∑ j : Fin 4, MvPolynomial.C (T i j) * x' j) = x := by
      funext i
      simp only [x, x', v, Matrix.mulVec, dotProduct, map_sum, map_mul]
    have hw_eq : (fun i ↦ ∑ j : Fin 4, MvPolynomial.C (T i j) * w' j) = Tw' := by
      funext i
      simp only [Tw', t1, t2, w', map_sum, map_mul, Finset.sum_mul,
        mul_add, Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hx_eq, hw_eq]
  let α₀ : K := (v 3)⁻¹ * t1 3
  let α₁ : K := (v 3)⁻¹ * t2 3
  let α : B := MvPolynomial.C α₀ * MvPolynomial.X 0 + MvPolynomial.C α₁ * MvPolynomial.X 1
  let c1 : Fin 4 → K := fun i ↦ t1 i - α₀ * v i
  let c2 : Fin 4 → K := fun i ↦ t2 i - α₁ * v i
  let wT : Fin 4 → B := fun i ↦
    MvPolynomial.C (c1 i) * MvPolynomial.X 0 + MvPolynomial.C (c2 i) * MvPolynomial.X 1
  have hTw'_eq : ∀ i : Fin 4, Tw' i = wT i + α * x i := fun i ↦ by
    simp only [Tw', wT, c1, c2, α, x, map_sub, map_mul]
    ring
  have hwT3 : wT 3 = 0 := by
    have h1 : c1 3 = 0 := by
      dsimp only [c1, α₀]
      rw [mul_comm _ (v 3), ← mul_assoc, mul_inv_cancel₀ hv3, one_mul, sub_self]
    have h2 : c2 3 = 0 := by
      dsimp only [c2, α₁]
      rw [mul_comm _ (v 3), ← mul_assoc, mul_inv_cancel₀ hv3, one_mul, sub_self]
    simp [wT, h1, h2]
  let R : Polynomial B := lineTaylor MvPolynomial.C x wT g
  let compU : Polynomial B →+* Polynomial B := Polynomial.eval₂RingHom Polynomial.C (polyU α)
  have hmod : ∀ k ≤ 3, ((polyC α) ^ e * Q').coeff k = (compU R).coeff k := by
    have hLHS : (polyC α) ^ e * Q' =
        MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
          (fun i ↦ polyC α * (Polynomial.C (x i) + Polynomial.X * Polynomial.C (Tw' i))) g := by
      rw [hQ'_sub]
      exact (eval₂_hom_smul (Polynomial.C.comp MvPolynomial.C) hg_hom (polyC α)
        (fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (Tw' i))).symm
    have hRHS : compU R =
        MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
          (fun i ↦ Polynomial.C (x i) + polyU α * Polynomial.C (wT i)) g := by
      have hh : compU.comp (lineTaylor MvPolynomial.C x wT) =
          MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
            (fun i ↦ Polynomial.C (x i) + polyU α * Polynomial.C (wT i)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [compU, lineTaylor_def]
        · intro i; simp [compU, lineTaylor_def]; ring
      exact RingHom.congr_fun hh g
    rw [hLHS, hRHS]
    refine eval₂_mod_four (Polynomial.C.comp MvPolynomial.C) _ _ (fun i k hk ↦ ?_) g
    rw [hTw'_eq i]
    exact polyC_mul_linear_mod_four α (x i) (wT i) k hk
  have hcompR := coeff_eval₂_polyU α R
  have hcPow := coeff_polyC_pow α e
  have hmul_c : ∀ k ≤ 3, ((polyC α) ^ e * Q').coeff k =
      if k = 0 then 0 else if k = 1 then 0 else if k = 2 then Q'.coeff 2
      else Q'.coeff 3 - (e : B) * α * Q'.coeff 2 := by
    intro k hk
    rcases k with _ | _ | _ | _ | k
    · rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hQ'_0,
        mul_zero]; rfl
    · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, hQ'_0, hQ'_1, mul_zero, mul_zero, add_zero]; rfl
    · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hQ'_0, hQ'_1, hcPow.1]
      simp
    · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        hQ'_0, hQ'_1, hcPow.1, hcPow.2]
      simp only [mul_zero, add_zero, zero_add, one_mul, show (3 : ℕ) ≠ 0 by omega,
        show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
      ring
    · omega
  have hR1 : R.coeff 1 = 0 := by
    have h1 := hmod 1 (by omega)
    rw [hmul_c 1 (by omega), hcompR.2.1] at h1
    simpa using h1.symm
  have hQ2_eq : Q'.coeff 2 = R.coeff 2 := by
    have h2 := hmod 2 (by omega)
    rw [hmul_c 2 (by omega), hcompR.2.2.1, hR1, mul_zero, sub_zero] at h2
    simpa using h2
  have hQ3_eq : Q'.coeff 3 = R.coeff 3 + ((e : B) - 2) * α * R.coeff 2 := by
    have h3 := hmod 3 (by omega)
    rw [hmul_c 3 (by omega), hcompR.2.2.2, hR1, mul_zero, add_zero, hQ2_eq] at h3
    simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at h3
    linear_combination h3
  let lam : K := ev (MvPolynomial.pderiv 2 g)
  have hlam : lam ≠ 0 := hg2
  let p : K := lam⁻¹ * c1 0
  let q : K := lam⁻¹ * c2 0
  let r : K := lam⁻¹ * c1 1
  let u : K := lam⁻¹ * c2 1
  let γ₀ : K := ((e : K) - 2) * α₀
  let γ₁ : K := ((e : K) - 2) * α₁
  let φ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K := MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.C p * MvPolynomial.X 0 + MvPolynomial.C q * MvPolynomial.X 1,
      MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C u * MvPolynomial.X 1]
  have hR_eq : R = ((taylorMap g g).map (MvPolynomial.map ev)).map φ := by
    rw [taylorMap_def, lineTaylor_map, lineTaylor_map]
    have h1 : φ.comp ((MvPolynomial.map (σ := Fin 2) ev).comp
        ((MvPolynomial.C (σ := Fin 2) (R := MvPolynomial (Fin 4) K)).comp
          MvPolynomial.C)) = MvPolynomial.C := by
      ext c; simp [φ, ev]
    have h2 : (⇑φ ∘ (⇑(MvPolynomial.map (σ := Fin 2) ev) ∘
        fun i ↦ MvPolynomial.C (MvPolynomial.X i))) = x := by
      funext i; simp [φ, x, ev]
    have h3 : (⇑φ ∘ (⇑(MvPolynomial.map (σ := Fin 2) ev) ∘ fun i ↦
        MvPolynomial.X (0 : Fin 2) * MvPolynomial.C (tanVec1 g i) +
          MvPolynomial.X 1 * MvPolynomial.C (tanVec2 g i))) = wT := by
      have hder : ∑ i : Fin 4, MvPolynomial.C (ev (MvPolynomial.pderiv i g)) * wT i = 0 := by
        rw [coeff_one_lineTaylor] at hR1
        have hcomp : ∀ i : Fin 4,
            MvPolynomial.eval₂ MvPolynomial.C x (MvPolynomial.pderiv i g) =
              MvPolynomial.C (ev (MvPolynomial.pderiv i g)) := fun i ↦ by
          have hh : MvPolynomial.eval₂Hom MvPolynomial.C x = MvPolynomial.C.comp ev := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [ev]
            · intro j; simp [x, ev]
          exact RingHom.congr_fun hh (MvPolynomial.pderiv i g)
        simpa only [hcomp] using hR1
      rw [Fin.sum_univ_four, hwT3, mul_zero, add_zero] at hder
      have hwT0 : MvPolynomial.C p * MvPolynomial.X 0 + MvPolynomial.C q * MvPolynomial.X 1 =
          MvPolynomial.C lam⁻¹ * wT 0 := by
        simp only [p, q, wT, map_mul]; ring
      have hwT1 : MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C u * MvPolynomial.X 1 =
          MvPolynomial.C lam⁻¹ * wT 1 := by
        simp only [r, u, wT, map_mul]; ring
      funext i
      simp only [Function.comp_apply, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.map_C,
        φ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, hwT0, hwT1]
      have hlamC : MvPolynomial.C lam⁻¹ * MvPolynomial.C lam = (1 : B) := by
        rw [← map_mul, inv_mul_cancel₀ hlam, map_one]
      fin_cases i
      · rw [tanVec1_def, tanVec2_def]; dsimp
        simp only [map_zero, mul_zero, add_zero]
        calc MvPolynomial.C lam⁻¹ * wT 0 * MvPolynomial.C lam
            = (MvPolynomial.C lam⁻¹ * MvPolynomial.C lam) * wT 0 := by ring
          _ = wT 0 := by rw [hlamC, one_mul]
      · rw [tanVec1_def, tanVec2_def]; dsimp
        simp only [map_zero, mul_zero, zero_add]
        calc MvPolynomial.C lam⁻¹ * wT 1 * MvPolynomial.C lam
            = (MvPolynomial.C lam⁻¹ * MvPolynomial.C lam) * wT 1 := by ring
          _ = wT 1 := by rw [hlamC, one_mul]
      · rw [tanVec1_def, tanVec2_def]; dsimp
        simp only [map_neg]
        have h2eq : MvPolynomial.C lam * wT 2 =
            -(MvPolynomial.C (ev (MvPolynomial.pderiv 0 g)) * wT 0 +
              MvPolynomial.C (ev (MvPolynomial.pderiv 1 g)) * wT 1) := by
          linear_combination hder
        calc MvPolynomial.C lam⁻¹ * wT 0 * -MvPolynomial.C (ev (MvPolynomial.pderiv 0 g)) +
              MvPolynomial.C lam⁻¹ * wT 1 * -MvPolynomial.C (ev (MvPolynomial.pderiv 1 g))
            = MvPolynomial.C lam⁻¹ * (MvPolynomial.C lam * wT 2) := by rw [h2eq]; ring
          _ = (MvPolynomial.C lam⁻¹ * MvPolynomial.C lam) * wT 2 := by ring
          _ = wT 2 := by rw [hlamC, one_mul]
      · simp [hwT3]
    rw [h1, h2, h3]
  have hP2' : MvPolynomial.map ev' (surfP2 g') = Q'.coeff 2 := by
    rw [surfP2_def, hQ'_eq, Polynomial.coeff_map]
  have hP2 : φ (MvPolynomial.map ev (surfP2 g)) = R.coeff 2 := by
    rw [surfP2_def, hR_eq, Polynomial.coeff_map, Polynomial.coeff_map]
  have hP3' : MvPolynomial.map ev' (surfP3 g') = Q'.coeff 3 := by
    rw [surfP3_def, hQ'_eq, Polynomial.coeff_map]
  have hP3 : φ (MvPolynomial.map ev (surfP3 g)) = R.coeff 3 := by
    rw [surfP3_def, hR_eq, Polynomial.coeff_map, Polynomial.coeff_map]
  have hγ : MvPolynomial.C γ₀ * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C γ₁ * MvPolynomial.X 1 = ((e : B) - 2) * α := by
    simp only [γ₀, γ₁, α, map_mul, map_sub, map_natCast, map_ofNat]
    ring
  refine ⟨p, q, r, u, γ₀, γ₁, ?_, ?_⟩
  · exact hP2'.trans (hQ2_eq.trans hP2.symm)
  · change MvPolynomial.map ev' (surfP3 g') =
      φ (MvPolynomial.map ev (surfP3 g)) +
        (MvPolynomial.C γ₀ * MvPolynomial.X 0 + MvPolynomial.C γ₁ * MvPolynomial.X 1) *
          MvPolynomial.map ev' (surfP2 g')
    rw [hP3', hP3, hP2', hγ, hQ2_eq, hQ3_eq]

/-! ### 4. Global divisibility invariance under `GL₄(K)` -/

private lemma not_dvd_bad_denom {K : Type*} [Field K] {e : ℕ} (he : 2 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e) (hg_irr : Irreducible g)
    (hp2 : MvPolynomial.pderiv 2 g ≠ 0)
    {T : Matrix (Fin 4) (Fin 4) K} (hT : IsUnit T.det) :
    ¬ MvPolynomial.linearSubst T g ∣
        MvPolynomial.linearSubst T (MvPolynomial.X 3) *
          MvPolynomial.linearSubst T (MvPolynomial.pderiv 2 g) := by
  have hg'_prime : Prime (MvPolynomial.linearSubst T g) :=
    (linearSubst_irreducible hT hg_irr).prime
  intro h
  rcases hg'_prime.dvd_or_dvd h with h1 | h2
  · rw [linearSubst_dvd_iff hT] at h1
    exact not_dvd_of_hom_lt hg_hom (MvPolynomial.isHomogeneous_X K 3)
      (MvPolynomial.X_ne_zero 3) (by omega) h1
  · rw [linearSubst_dvd_iff hT] at h2
    exact not_dvd_of_hom_lt hg_hom hg_hom.pderiv hp2 (by omega) h2

private lemma dvd_of_pointwise_good {K : Type*} [Field K] [IsAlgClosed K] {e : ℕ} (he : 2 ≤ e)
    {g F' : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e) (hg_irr : Irreducible g)
    (hp2 : MvPolynomial.pderiv 2 g ≠ 0)
    {T : Matrix (Fin 4) (Fin 4) K} (hT : IsUnit T.det)
    (hpt : ∀ v' : Fin 4 → K,
      MvPolynomial.eval v' (MvPolynomial.linearSubst T g) = 0 →
      T.mulVec v' 3 ≠ 0 →
      MvPolynomial.eval (T.mulVec v') (MvPolynomial.pderiv 2 g) ≠ 0 →
      MvPolynomial.eval v' F' = 0) :
    MvPolynomial.linearSubst T g ∣ F' := by
  let g' := MvPolynomial.linearSubst T g
  let Bbad := MvPolynomial.linearSubst T (MvPolynomial.X 3) *
    MvPolynomial.linearSubst T (MvPolynomial.pderiv 2 g)
  have hg'_irr : Irreducible g' := linearSubst_irreducible hT hg_irr
  have hdvd : g' ∣ Bbad * F' := by
    refine vanishes_on_zeroSet_imp_dvd (by omega) (hg_hom.linearSubst T) hg'_irr fun v' hv' ↦ ?_
    rw [map_mul]
    by_cases hB : MvPolynomial.eval v' Bbad = 0
    · rw [hB, zero_mul]
    · have hB' : MvPolynomial.eval v' (MvPolynomial.linearSubst T (MvPolynomial.X 3)) ≠ 0 ∧
          MvPolynomial.eval v' (MvPolynomial.linearSubst T (MvPolynomial.pderiv 2 g)) ≠ 0 := by
        simpa [Bbad, map_mul, mul_eq_zero, not_or] using hB
      rw [MvPolynomial.eval_linearSubst, MvPolynomial.eval_X] at hB'
      rw [MvPolynomial.eval_linearSubst] at hB'
      rw [hpt v' hv' hB'.1 hB'.2, mul_zero]
  exact (hg'_irr.prime.dvd_or_dvd hdvd).resolve_left (not_dvd_bad_denom he hg_hom hg_irr hp2 hT)

public theorem dvd_surfDisc_linearSubst {K : Type*} [Field K] [IsAlgClosed K] {e : ℕ}
    (he : 2 ≤ e) {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e)
    (hg_irr : Irreducible g) (hp2 : MvPolynomial.pderiv 2 g ≠ 0)
    {T : Matrix (Fin 4) (Fin 4) K} (hT : IsUnit T.det)
    (hdisc : g ∣ surfDisc g) :
    MvPolynomial.linearSubst T g ∣ surfDisc (MvPolynomial.linearSubst T g) := by
  refine dvd_of_pointwise_good he hg_hom hg_irr hp2 hT fun v' hv' hv3 hg2 ↦ ?_
  obtain ⟨p, q, r, u, _, _, hP2, _⟩ := surfForms_linearSubst_at_point hg_hom T v' hv' hv3 hg2
  let g' := MvPolynomial.linearSubst T g
  let v := T.mulVec v'
  rw [map_surfP2_eq (hg_hom.linearSubst T), map_surfP2_eq hg_hom] at hP2
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one] at hP2
  have hexp :
      MvPolynomial.C (MvPolynomial.eval v (surfA g)) *
          (MvPolynomial.C p * MvPolynomial.X (0 : Fin 2) +
            MvPolynomial.C q * MvPolynomial.X 1) ^ 2 +
        MvPolynomial.C (MvPolynomial.eval v (surfB g)) *
          (MvPolynomial.C p * MvPolynomial.X 0 + MvPolynomial.C q * MvPolynomial.X 1) *
          (MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C u * MvPolynomial.X 1) +
        MvPolynomial.C (MvPolynomial.eval v (surfC g)) *
          (MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C u * MvPolynomial.X 1) ^ 2 =
      MvPolynomial.C (MvPolynomial.eval v (surfA g) * p ^ 2 +
          MvPolynomial.eval v (surfB g) * p * r + MvPolynomial.eval v (surfC g) * r ^ 2) *
          MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C (2 * MvPolynomial.eval v (surfA g) * p * q +
          MvPolynomial.eval v (surfB g) * (p * u + q * r) +
          2 * MvPolynomial.eval v (surfC g) * r * u) *
          MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C (MvPolynomial.eval v (surfA g) * q ^ 2 +
          MvPolynomial.eval v (surfB g) * q * u + MvPolynomial.eval v (surfC g) * u ^ 2) *
          MvPolynomial.X 1 ^ 2 := by
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  rw [hexp] at hP2
  obtain ⟨ha, hb, hc⟩ := quad_coeffs_eq hP2
  have hdv : quadDisc (MvPolynomial.eval v (surfA g)) (MvPolynomial.eval v (surfB g))
      (MvPolynomial.eval v (surfC g)) = 0 := by
    have h0 : MvPolynomial.eval v (surfDisc g) = 0 := by
      obtain ⟨w, hw⟩ := hdisc
      rw [hw, map_mul]
      have hvg : MvPolynomial.eval v g = 0 := by rwa [← MvPolynomial.eval_linearSubst]
      rw [hvg, zero_mul]
    simpa only [surfDisc_def, quadDisc_def, map_sub, map_pow, map_mul, map_ofNat] using h0
  have hev' : MvPolynomial.eval v' (surfDisc g') =
      quadDisc (MvPolynomial.eval v' (surfA g')) (MvPolynomial.eval v' (surfB g'))
        (MvPolynomial.eval v' (surfC g')) := by
    simp only [surfDisc_def, quadDisc_def, map_sub, map_pow, map_mul, map_ofNat]
  rw [hev', ha, hb, hc, quadDisc_linear_subst, hdv, mul_zero]

public theorem dvd_surfABC_linearSubst {K : Type*} [Field K] [IsAlgClosed K] {e : ℕ}
    (he : 2 ≤ e) {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e)
    (hg_irr : Irreducible g) (hp2 : MvPolynomial.pderiv 2 g ≠ 0)
    {T : Matrix (Fin 4) (Fin 4) K} (hT : IsUnit T.det)
    (hABC : g ∣ surfA g ∧ g ∣ surfB g ∧ g ∣ surfC g) :
    MvPolynomial.linearSubst T g ∣ surfA (MvPolynomial.linearSubst T g) ∧
    MvPolynomial.linearSubst T g ∣ surfB (MvPolynomial.linearSubst T g) ∧
    MvPolynomial.linearSubst T g ∣ surfC (MvPolynomial.linearSubst T g) := by
  have hpt : ∀ v' : Fin 4 → K,
      MvPolynomial.eval v' (MvPolynomial.linearSubst T g) = 0 →
      T.mulVec v' 3 ≠ 0 →
      MvPolynomial.eval (T.mulVec v') (MvPolynomial.pderiv 2 g) ≠ 0 →
      MvPolynomial.eval v' (surfA (MvPolynomial.linearSubst T g)) = 0 ∧
      MvPolynomial.eval v' (surfB (MvPolynomial.linearSubst T g)) = 0 ∧
      MvPolynomial.eval v' (surfC (MvPolynomial.linearSubst T g)) = 0 := by
    intro v' hv' hv3 hg2
    obtain ⟨p, q, r, u, _, _, hP2, _⟩ := surfForms_linearSubst_at_point hg_hom T v' hv' hv3 hg2
    have hvg : MvPolynomial.eval (T.mulVec v') g = 0 := by rwa [← MvPolynomial.eval_linearSubst]
    have hvA : MvPolynomial.eval (T.mulVec v') (surfA g) = 0 := by
      obtain ⟨w, hw⟩ := hABC.1; rw [hw, map_mul, hvg, zero_mul]
    have hvB : MvPolynomial.eval (T.mulVec v') (surfB g) = 0 := by
      obtain ⟨w, hw⟩ := hABC.2.1; rw [hw, map_mul, hvg, zero_mul]
    have hvC : MvPolynomial.eval (T.mulVec v') (surfC g) = 0 := by
      obtain ⟨w, hw⟩ := hABC.2.2; rw [hw, map_mul, hvg, zero_mul]
    rw [map_surfP2_eq (hg_hom.linearSubst T), map_surfP2_eq hg_hom, hvA, hvB, hvC] at hP2
    simp only [map_zero, zero_mul, add_zero] at hP2
    have hz : (0 : MvPolynomial (Fin 2) K) =
        MvPolynomial.C 0 * MvPolynomial.X (0 : Fin 2) ^ 2 +
          MvPolynomial.C 0 * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C 0 * MvPolynomial.X 1 ^ 2 := by simp
    rw [hz] at hP2
    exact quad_coeffs_eq hP2
  refine ⟨?_, ?_, ?_⟩
  · exact dvd_of_pointwise_good he hg_hom hg_irr hp2 hT fun v' hv' hv3 hg2 ↦
      (hpt v' hv' hv3 hg2).1
  · exact dvd_of_pointwise_good he hg_hom hg_irr hp2 hT fun v' hv' hv3 hg2 ↦
      (hpt v' hv' hv3 hg2).2.1
  · exact dvd_of_pointwise_good he hg_hom hg_irr hp2 hT fun v' hv' hv3 hg2 ↦
      (hpt v' hv' hv3 hg2).2.2

public theorem dvd_surfMinors_linearSubst {K : Type*} [Field K] [IsAlgClosed K] {e : ℕ}
    (he : 2 ≤ e) {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e)
    (hg_irr : Irreducible g) (hp2 : MvPolynomial.pderiv 2 g ≠ 0)
    {T : Matrix (Fin 4) (Fin 4) K} (hT : IsUnit T.det)
    (hM : g ∣ surfMinor0 g ∧ g ∣ surfMinor1 g ∧ g ∣ surfMinor2 g ∧ g ∣ surfMinor3 g) :
    MvPolynomial.linearSubst T g ∣ surfMinor0 (MvPolynomial.linearSubst T g) ∧
    MvPolynomial.linearSubst T g ∣ surfMinor1 (MvPolynomial.linearSubst T g) ∧
    MvPolynomial.linearSubst T g ∣ surfMinor2 (MvPolynomial.linearSubst T g) ∧
    MvPolynomial.linearSubst T g ∣ surfMinor3 (MvPolynomial.linearSubst T g) := by
  have hpt : ∀ v' : Fin 4 → K,
      MvPolynomial.eval v' (MvPolynomial.linearSubst T g) = 0 →
      T.mulVec v' 3 ≠ 0 →
      MvPolynomial.eval (T.mulVec v') (MvPolynomial.pderiv 2 g) ≠ 0 →
      MvPolynomial.eval v' (surfMinor0 (MvPolynomial.linearSubst T g)) = 0 ∧
      MvPolynomial.eval v' (surfMinor1 (MvPolynomial.linearSubst T g)) = 0 ∧
      MvPolynomial.eval v' (surfMinor2 (MvPolynomial.linearSubst T g)) = 0 ∧
      MvPolynomial.eval v' (surfMinor3 (MvPolynomial.linearSubst T g)) = 0 := by
    intro v' hv' hv3 hg2
    obtain ⟨p, q, r, u, γ₀, γ₁, hP2, hP3⟩ :=
      surfForms_linearSubst_at_point hg_hom T v' hv' hv3 hg2
    let g' := MvPolynomial.linearSubst T g
    let v := T.mulVec v'
    have hvg : MvPolynomial.eval v g = 0 := by rwa [← MvPolynomial.eval_linearSubst]
    have hvan : ∀ F, g ∣ F → MvPolynomial.eval v F = 0 := by
      rintro F ⟨w, rfl⟩; rw [map_mul, hvg, zero_mul]
    have hm_v :
        minor0 (MvPolynomial.eval v (surfA g)) (MvPolynomial.eval v (surfB g))
          (MvPolynomial.eval v (surfC g)) (MvPolynomial.eval v (surfD1 g))
          (MvPolynomial.eval v (surfD2 g)) (MvPolynomial.eval v (surfD3 g)) = 0 ∧
        minor1 (MvPolynomial.eval v (surfA g)) (MvPolynomial.eval v (surfB g))
          (MvPolynomial.eval v (surfC g)) (MvPolynomial.eval v (surfD0 g))
          (MvPolynomial.eval v (surfD2 g)) (MvPolynomial.eval v (surfD3 g)) = 0 ∧
        minor2 (MvPolynomial.eval v (surfA g)) (MvPolynomial.eval v (surfB g))
          (MvPolynomial.eval v (surfC g)) (MvPolynomial.eval v (surfD0 g))
          (MvPolynomial.eval v (surfD1 g)) (MvPolynomial.eval v (surfD3 g)) = 0 ∧
        minor3 (MvPolynomial.eval v (surfA g)) (MvPolynomial.eval v (surfB g))
          (MvPolynomial.eval v (surfC g)) (MvPolynomial.eval v (surfD0 g))
          (MvPolynomial.eval v (surfD1 g)) (MvPolynomial.eval v (surfD2 g)) = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [surfMinor0_def, minor0_def, map_add, map_sub, map_mul, map_pow] using
          hvan _ hM.1
      · simpa only [surfMinor1_def, minor1_def, map_add, map_sub, map_mul, map_pow] using
          hvan _ hM.2.1
      · simpa only [surfMinor2_def, minor2_def, map_add, map_sub, map_mul, map_pow] using
          hvan _ hM.2.2.1
      · simpa only [surfMinor3_def, minor3_def, map_add, map_sub, map_mul, map_pow] using
          hvan _ hM.2.2.2
    rcases (minors_eq_zero_iff_div _ _ _ _ _ _ _).mp hm_v with
      ⟨ha0, hb0, hc0⟩ | ⟨α, β, hd0, hd1, hd2, hd3⟩
    · rw [map_surfP2_eq (hg_hom.linearSubst T), map_surfP2_eq hg_hom, ha0, hb0, hc0] at hP2
      simp only [map_zero, zero_mul, add_zero] at hP2
      have hz : (0 : MvPolynomial (Fin 2) K) =
          MvPolynomial.C 0 * MvPolynomial.X (0 : Fin 2) ^ 2 +
            MvPolynomial.C 0 * MvPolynomial.X 0 * MvPolynomial.X 1 +
            MvPolynomial.C 0 * MvPolynomial.X 1 ^ 2 := by simp
      rw [hz] at hP2
      obtain ⟨ha', hb', hc'⟩ := quad_coeffs_eq hP2
      have hm_v' := (minors_eq_zero_iff_div (MvPolynomial.eval v' (surfA g'))
        (MvPolynomial.eval v' (surfB g')) (MvPolynomial.eval v' (surfC g'))
        (MvPolynomial.eval v' (surfD0 g')) (MvPolynomial.eval v' (surfD1 g'))
        (MvPolynomial.eval v' (surfD2 g')) (MvPolynomial.eval v' (surfD3 g'))).mpr
        (Or.inl ⟨ha', hb', hc'⟩)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [surfMinor0_def, minor0_def, map_add, map_sub, map_mul, map_pow] using hm_v'.1
      · simpa only [surfMinor1_def, minor1_def, map_add, map_sub, map_mul, map_pow] using hm_v'.2.1
      · simpa only [surfMinor2_def, minor2_def, map_add, map_sub, map_mul, map_pow] using
          hm_v'.2.2.1
      · simpa only [surfMinor3_def, minor3_def, map_add, map_sub, map_mul, map_pow] using
          hm_v'.2.2.2
    · have hdiv_v : MvPolynomial.map (MvPolynomial.eval v) (surfP3 g) =
          (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1) *
            MvPolynomial.map (MvPolynomial.eval v) (surfP2 g) := by
        rw [map_surfP3_eq hg_hom, map_surfP2_eq hg_hom, hd0, hd1, hd2, hd3]
        simp only [map_add, map_mul]
        ring
      rw [hdiv_v, map_mul, ← hP2] at hP3
      let α' : K := α * p + β * r + γ₀
      let β' : K := α * q + β * u + γ₁
      have hlin : (MvPolynomial.eval₂Hom MvPolynomial.C
            ![MvPolynomial.C p * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C q * MvPolynomial.X 1,
              MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C u * MvPolynomial.X 1])
          (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1) *
            MvPolynomial.map (MvPolynomial.eval v') (surfP2 g') +
          (MvPolynomial.C γ₀ * MvPolynomial.X 0 + MvPolynomial.C γ₁ * MvPolynomial.X 1) *
            MvPolynomial.map (MvPolynomial.eval v') (surfP2 g') =
          (MvPolynomial.C α' * MvPolynomial.X 0 + MvPolynomial.C β' * MvPolynomial.X 1) *
            MvPolynomial.map (MvPolynomial.eval v') (surfP2 g') := by
        simp only [map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Matrix.cons_val_zero, Matrix.cons_val_one, α', β']
        ring
      rw [hlin, map_surfP3_eq (hg_hom.linearSubst T), map_surfP2_eq (hg_hom.linearSubst T)] at hP3
      have hmul_exp : (MvPolynomial.C α' * MvPolynomial.X (0 : Fin 2) +
            MvPolynomial.C β' * MvPolynomial.X 1) *
          (MvPolynomial.C (MvPolynomial.eval v' (surfA g')) * MvPolynomial.X 0 ^ 2 +
            MvPolynomial.C (MvPolynomial.eval v' (surfB g')) * MvPolynomial.X 0 * MvPolynomial.X 1 +
            MvPolynomial.C (MvPolynomial.eval v' (surfC g')) * MvPolynomial.X 1 ^ 2) =
          MvPolynomial.C (α' * MvPolynomial.eval v' (surfA g')) * MvPolynomial.X 0 ^ 3 +
            MvPolynomial.C (α' * MvPolynomial.eval v' (surfB g') +
              β' * MvPolynomial.eval v' (surfA g')) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
            MvPolynomial.C (α' * MvPolynomial.eval v' (surfC g') +
              β' * MvPolynomial.eval v' (surfB g')) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
            MvPolynomial.C (β' * MvPolynomial.eval v' (surfC g')) * MvPolynomial.X 1 ^ 3 := by
        simp only [map_add, map_mul]; ring
      rw [hmul_exp] at hP3
      obtain ⟨h0', h1', h2', h3'⟩ := cubic_coeffs_eq hP3
      have hm_v' := (minors_eq_zero_iff_div _ _ _ _ _ _ _).mpr (Or.inr ⟨α', β', h0', h1', h2', h3'⟩)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [surfMinor0_def, minor0_def, map_add, map_sub, map_mul, map_pow] using hm_v'.1
      · simpa only [surfMinor1_def, minor1_def, map_add, map_sub, map_mul, map_pow] using hm_v'.2.1
      · simpa only [surfMinor2_def, minor2_def, map_add, map_sub, map_mul, map_pow] using
          hm_v'.2.2.1
      · simpa only [surfMinor3_def, minor3_def, map_add, map_sub, map_mul, map_pow] using
          hm_v'.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dvd_of_pointwise_good he hg_hom hg_irr hp2 hT fun v' hv' hv3 hg2 ↦
      (hpt v' hv' hv3 hg2).1
  · exact dvd_of_pointwise_good he hg_hom hg_irr hp2 hT fun v' hv' hv3 hg2 ↦
      (hpt v' hv' hv3 hg2).2.1
  · exact dvd_of_pointwise_good he hg_hom hg_irr hp2 hT fun v' hv' hv3 hg2 ↦
      (hpt v' hv' hv3 hg2).2.2.1
  · exact dvd_of_pointwise_good he hg_hom hg_irr hp2 hT fun v' hv' hv3 hg2 ↦
      (hpt v' hv' hv3 hg2).2.2.2

end Projectivization
