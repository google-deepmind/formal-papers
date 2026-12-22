/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldPairing
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldSection
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldCoker
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldFiltration
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldFrame
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldSym

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bi-Homogeneous Factorization, Frame Valuations, and Orbifold Twist Weights

Develops bi-homogeneity on `SymPoly = ℂ[X₀, X₁, X₂][T₀, T₁, T₂]`, additive linear-form
valuations `X0Val` and `frameVal`, additive parabolic frame weights `frameWeight`, and the
`orbifoldTwist`. Combines `exists_nonzero_orbifoldSubmodule_neg_one` with UFD factorization in
`SymPoly` to extract an irreducible bi-homogeneous `P` with `eulerDeriv X P = 0` and
`orbifoldTwist A D k P < 0` whenever `3 ∑ r_p² < 4 d²`.
-/

@[expose] public section

namespace Projectivization

open PaperLib.Geometry.ComplexGeometricAnalysis

/-! ### Part 1: Homogeneity of factors and bi-homogeneity in `SymPoly` -/

private lemma fin3_deg_eq_sum (e : Fin 3 →₀ ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ) e = e 0 + e 1 + e 2 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]

private lemma baseM_fin3_inj {M : ℕ} {e₁ e₂ : Fin 3 →₀ ℕ}
    (h1 : e₁ 0 + e₁ 1 + e₁ 2 < M) (h2 : e₂ 0 + e₂ 1 + e₂ 2 < M)
    (heq : (e₁ 0 + e₁ 1 + e₁ 2) * M ^ 2 + e₁ 0 * M + e₁ 1 =
      (e₂ 0 + e₂ 1 + e₂ 2) * M ^ 2 + e₂ 0 * M + e₂ 1) : e₁ = e₂ := by
  have hM : 0 < M := by omega
  have hlow1 : e₁ 0 * M + e₁ 1 < M ^ 2 := by nlinarith
  have hlow2 : e₂ 0 * M + e₂ 1 < M ^ 2 := by nlinarith
  have hsum : e₁ 0 + e₁ 1 + e₁ 2 = e₂ 0 + e₂ 1 + e₂ 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (e₁ 0 + e₁ 1 + e₁ 2 + 1) * M ^ 2 ≤ (e₂ 0 + e₂ 1 + e₂ 2) * M ^ 2 :=
        Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (e₂ 0 + e₂ 1 + e₂ 2 + 1) * M ^ 2 ≤ (e₁ 0 + e₁ 1 + e₁ 2) * M ^ 2 :=
        Nat.mul_le_mul_right _ hgt
      nlinarith
  have hrem : e₁ 0 * M + e₁ 1 = e₂ 0 * M + e₂ 1 := by nlinarith
  have h0 : e₁ 0 = e₂ 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (e₁ 0 + 1) * M ≤ e₂ 0 * M := Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (e₂ 0 + 1) * M ≤ e₁ 0 * M := Nat.mul_le_mul_right _ hgt
      nlinarith
  have h1' : e₁ 1 = e₂ 1 := by nlinarith
  have h2' : e₁ 2 = e₂ 2 := by omega
  ext i; fin_cases i <;> assumption

/-- Any nonzero factors of a homogeneous polynomial in `MvPolynomial (Fin 3) R` over an integral
domain `R` are themselves homogeneous, with degrees summing to the degree of the product. -/
theorem isHomogeneous_of_mul {R : Type*} [CommRing R] [IsDomain R] {N : ℕ}
    {P Q : MvPolynomial (Fin 3) R} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPQ : (P * Q).IsHomogeneous N) :
    ∃ a b : ℕ, a + b = N ∧ P.IsHomogeneous a ∧ Q.IsHomogeneous b := by
  have hPs : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  have hQs : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ
  let M : ℕ := (P.support ∪ Q.support).sup (fun e ↦ e 0 + e 1 + e 2) + 1
  have hM_P : ∀ e ∈ P.support, e 0 + e 1 + e 2 < M := fun e he ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := fun e : Fin 3 →₀ ℕ ↦ e 0 + e 1 + e 2)
      (Finset.mem_union_left _ he))
  have hM_Q : ∀ e ∈ Q.support, e 0 + e 1 + e 2 < M := fun e he ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := fun e : Fin 3 →₀ ℕ ↦ e 0 + e 1 + e 2)
      (Finset.mem_union_right _ he))
  let key : (Fin 3 →₀ ℕ) → ℕ := fun e ↦ (e 0 + e 1 + e 2) * M ^ 2 + e 0 * M + e 1
  have hkey_add : ∀ e₁ e₂ : Fin 3 →₀ ℕ, key (e₁ + e₂) = key e₁ + key e₂ :=
    fun e₁ e₂ ↦ by
      simp only [key, add_apply]; ring
  obtain ⟨pMin, hpMin_mem, hpMin_le⟩ := Finset.exists_min_image P.support key hPs
  obtain ⟨qMin, hqMin_mem, hqMin_le⟩ := Finset.exists_min_image Q.support key hQs
  obtain ⟨pMax, hpMax_mem, hpMax_ge⟩ := Finset.exists_max_image P.support key hPs
  obtain ⟨qMax, hqMax_mem, hqMax_ge⟩ := Finset.exists_max_image Q.support key hQs
  have hmin_ne : (P * Q).coeff (pMin + qMin) ≠ 0 := by
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (pMin, qMin)]
    · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hpMin_mem)
        (MvPolynomial.mem_support_iff.mp hqMin_mem)
    · rintro ⟨a, b⟩ hab hne
      by_cases ha : a ∈ P.support
      · by_cases hb : b ∈ Q.support
        · exfalso
          have heq : a + b = pMin + qMin := Finset.mem_antidiagonal.mp hab
          have hka := hpMin_le a ha
          have hkb := hqMin_le b hb
          have hks : key a + key b = key pMin + key qMin := by
            rw [← hkey_add, heq, hkey_add]
          have ha_key : key a = key pMin := by omega
          have hb_key : key b = key qMin := by omega
          have ha_eq : a = pMin := baseM_fin3_inj (hM_P a ha) (hM_P pMin hpMin_mem) ha_key
          have hb_eq : b = qMin := baseM_fin3_inj (hM_Q b hb) (hM_Q qMin hqMin_mem) hb_key
          exact hne (Prod.ext ha_eq hb_eq)
        · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]
    · intro h; exfalso; rw [Finset.mem_antidiagonal] at h; exact h rfl
  have hmax_ne : (P * Q).coeff (pMax + qMax) ≠ 0 := by
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (pMax, qMax)]
    · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hpMax_mem)
        (MvPolynomial.mem_support_iff.mp hqMax_mem)
    · rintro ⟨a, b⟩ hab hne
      by_cases ha : a ∈ P.support
      · by_cases hb : b ∈ Q.support
        · exfalso
          have heq : a + b = pMax + qMax := Finset.mem_antidiagonal.mp hab
          have hka := hpMax_ge a ha
          have hkb := hqMax_ge b hb
          have hks : key a + key b = key pMax + key qMax := by
            rw [← hkey_add, heq, hkey_add]
          have ha_key : key a = key pMax := by omega
          have hb_key : key b = key qMax := by omega
          have ha_eq : a = pMax := baseM_fin3_inj (hM_P a ha) (hM_P pMax hpMax_mem) ha_key
          have hb_eq : b = qMax := baseM_fin3_inj (hM_Q b hb) (hM_Q qMax hqMax_mem) hb_key
          exact hne (Prod.ext ha_eq hb_eq)
        · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]
    · intro h; exfalso; rw [Finset.mem_antidiagonal] at h; exact h rfl
  have hdeg_le : ∀ {e₁ e₂ : Fin 3 →₀ ℕ},
      e₁ 0 + e₁ 1 + e₁ 2 < M → e₂ 0 + e₂ 1 + e₂ 2 < M →
      key e₁ ≤ key e₂ → e₁ 0 + e₁ 1 + e₁ 2 ≤ e₂ 0 + e₂ 1 + e₂ 2 := by
    intro e₁ e₂ h1 h2 hle
    have hlow1 : e₁ 0 * M + e₁ 1 < M ^ 2 := by nlinarith
    have hlow2 : e₂ 0 * M + e₂ 1 < M ^ 2 := by nlinarith
    by_contra hgt; push Not at hgt
    have : (e₂ 0 + e₂ 1 + e₂ 2 + 1) * M ^ 2 ≤ (e₁ 0 + e₁ 1 + e₁ 2) * M ^ 2 :=
      Nat.mul_le_mul_right _ hgt
    dsimp only [key] at hle
    nlinarith
  have hmin_sum : (pMin 0 + pMin 1 + pMin 2) + (qMin 0 + qMin 1 + qMin 2) = N := by
    have := hPQ hmin_ne
    rw [fin3_deg_eq_sum] at this
    simp only [add_apply] at this; omega
  have hmax_sum : (pMax 0 + pMax 1 + pMax 2) + (qMax 0 + qMax 1 + qMax 2) = N := by
    have := hPQ hmax_ne
    rw [fin3_deg_eq_sum] at this
    simp only [add_apply] at this; omega
  have hp_le : pMin 0 + pMin 1 + pMin 2 ≤ pMax 0 + pMax 1 + pMax 2 :=
    hdeg_le (hM_P pMin hpMin_mem) (hM_P pMax hpMax_mem) (hpMin_le pMax hpMax_mem)
  have hq_le : qMin 0 + qMin 1 + qMin 2 ≤ qMax 0 + qMax 1 + qMax 2 :=
    hdeg_le (hM_Q qMin hqMin_mem) (hM_Q qMax hqMax_mem) (hqMin_le qMax hqMax_mem)
  refine ⟨pMin 0 + pMin 1 + pMin 2, qMin 0 + qMin 1 + qMin 2, hmin_sum, ?_, ?_⟩
  · intro e he
    have hmem := MvPolynomial.mem_support_iff.mpr he
    have h1 := hdeg_le (hM_P pMin hpMin_mem) (hM_P e hmem) (hpMin_le e hmem)
    have h2 := hdeg_le (hM_P e hmem) (hM_P pMax hpMax_mem) (hpMax_ge e hmem)
    rw [fin3_deg_eq_sum]; omega
  · intro e he
    have hmem := MvPolynomial.mem_support_iff.mpr he
    have h1 := hdeg_le (hM_Q qMin hqMin_mem) (hM_Q e hmem) (hqMin_le e hmem)
    have h2 := hdeg_le (hM_Q e hmem) (hM_Q qMax hqMax_mem) (hqMax_ge e hmem)
    rw [fin3_deg_eq_sum]; omega

/-- A polynomial `P : SymPoly` is bi-homogeneous of bidegree `(D, k)` if it is homogeneous of
`T`-degree `k` and every `T`-coefficient is homogeneous of `X`-degree `D`. -/
def IsBiHomog (P : SymPoly) (D k : ℕ) : Prop :=
  P.IsHomogeneous k ∧ ∀ e : Fin 3 →₀ ℕ, (P.coeff e).IsHomogeneous D

theorem isBiHomog_def (P : SymPoly) (D k : ℕ) :
    IsBiHomog P D k ↔
      P.IsHomogeneous k ∧ ∀ e : Fin 3 →₀ ℕ, (P.coeff e).IsHomogeneous D :=
  Iff.rfl

/-- `symSwap P` is `T`-homogeneous of degree `D` iff every `T`-coefficient of `P` is
`X`-homogeneous of degree `D`. -/
theorem symSwap_isHomogeneous_iff (P : SymPoly) (D : ℕ) :
    (symSwap P).IsHomogeneous D ↔ ∀ e : Fin 3 →₀ ℕ, (P.coeff e).IsHomogeneous D := by
  constructor
  · intro h eX eY hne
    have hne' : (symSwap P).coeff eY ≠ 0 := by
      intro h0
      have := congrArg (fun p : Poly3 ↦ p.coeff eX) h0
      rw [symSwap_coeff, AddMonoidAlgebra.coeff_zero, zero_apply] at this
      exact hne this
    exact h hne'
  · intro h eY hne
    have hex : ∃ eX : Fin 3 →₀ ℕ, ((symSwap P).coeff eY).coeff eX ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne; ext eX; rw [AddMonoidAlgebra.coeff_zero, zero_apply]; exact hall eX
    rcases hex with ⟨eX, heX⟩
    rw [symSwap_coeff] at heX
    exact h eX heX

theorem isBiHomog_iff_symSwap (P : SymPoly) (D k : ℕ) :
    IsBiHomog P D k ↔ P.IsHomogeneous k ∧ (symSwap P).IsHomogeneous D := by
  rw [isBiHomog_def, symSwap_isHomogeneous_iff]

theorem IsBiHomog.mul {P Q : SymPoly} {D₁ D₂ k₁ k₂ : ℕ}
    (hP : IsBiHomog P D₁ k₁) (hQ : IsBiHomog Q D₂ k₂) :
    IsBiHomog (P * Q) (D₁ + D₂) (k₁ + k₂) := by
  rw [isBiHomog_iff_symSwap] at hP hQ ⊢
  exact ⟨hP.1.mul hQ.1, by rw [map_mul]; exact hP.2.mul hQ.2⟩

theorem isBiHomog_one : IsBiHomog (1 : SymPoly) 0 0 := by
  rw [isBiHomog_iff_symSwap, map_one]
  exact ⟨MvPolynomial.isHomogeneous_one _ _, MvPolynomial.isHomogeneous_one _ _⟩

theorem isBiHomog_of_mul {P Q : SymPoly} {D k : ℕ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPQ : IsBiHomog (P * Q) D k) :
    ∃ D₁ D₂ k₁ k₂ : ℕ, D₁ + D₂ = D ∧ k₁ + k₂ = k ∧
      IsBiHomog P D₁ k₁ ∧ IsBiHomog Q D₂ k₂ := by
  rw [isBiHomog_iff_symSwap, map_mul] at hPQ
  have hPs : symSwap P ≠ 0 := fun h ↦ hP (by rw [← symSwap_symSwap P, h, map_zero])
  have hQs : symSwap Q ≠ 0 := fun h ↦ hQ (by rw [← symSwap_symSwap Q, h, map_zero])
  obtain ⟨k₁, k₂, hk, hPk, hQk⟩ := isHomogeneous_of_mul hP hQ hPQ.1
  obtain ⟨D₁, D₂, hD, hPD, hQD⟩ := isHomogeneous_of_mul hPs hQs hPQ.2
  exact ⟨D₁, D₂, k₁, k₂, hD, hk, (isBiHomog_iff_symSwap P D₁ k₁).mpr ⟨hPk, hPD⟩,
    (isBiHomog_iff_symSwap Q D₂ k₂).mpr ⟨hQk, hQD⟩⟩

theorem isHomogeneous_unique {R : Type*} [CommRing R] {P : MvPolynomial (Fin 3) R}
    {a b : ℕ} (hP : P ≠ 0) (ha : P.IsHomogeneous a) (hb : P.IsHomogeneous b) : a = b := by
  classical
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hP
  have hne := MvPolynomial.mem_support_iff.mp he
  exact (ha hne).symm.trans (hb hne)

theorem isBiHomog_unique {P : SymPoly} {D₁ D₂ k₁ k₂ : ℕ} (hP : P ≠ 0)
    (h1 : IsBiHomog P D₁ k₁) (h2 : IsBiHomog P D₂ k₂) : D₁ = D₂ ∧ k₁ = k₂ := by
  rw [isBiHomog_iff_symSwap] at h1 h2
  have hPs : symSwap P ≠ 0 := fun h ↦ hP (by rw [← symSwap_symSwap P, h, map_zero])
  exact ⟨isHomogeneous_unique hPs h1.2 h2.2, isHomogeneous_unique hP h1.1 h2.1⟩

theorem eq_C_of_isHomogeneous_zero {R : Type*} [CommRing R] {P : MvPolynomial (Fin 3) R}
    (hP : P.IsHomogeneous 0) : P = MvPolynomial.C (P.coeff 0) := by
  ext e
  rw [MvPolynomial.coeff_C]
  split_ifs with he
  · subst he; rfl
  · by_contra hne
    have hd := hP hne
    rw [fin3_deg_eq_sum] at hd
    exact he (by ext i; fin_cases i <;> simp <;> omega)

theorem isUnit_iff_bidegree_zero {P : SymPoly} {D k : ℕ} (hP : P ≠ 0)
    (hbi : IsBiHomog P D k) : IsUnit P ↔ D = 0 ∧ k = 0 := by
  constructor
  · intro hu
    rcases hu.exists_right_inv with ⟨Q, hQ⟩
    have hQ0 : Q ≠ 0 := fun h ↦ by simp [h] at hQ
    have h1 : IsBiHomog (P * Q) 0 0 := hQ ▸ isBiHomog_one
    obtain ⟨D₁, D₂, k₁, k₂, hD, hk, hP1, _⟩ := isBiHomog_of_mul hP hQ0 h1
    obtain ⟨rfl, rfl⟩ := isBiHomog_unique hP hbi hP1
    omega
  · rintro ⟨rfl, rfl⟩
    have hC1 : P = MvPolynomial.C (P.coeff 0) := eq_C_of_isHomogeneous_zero hbi.1
    have hC2 : P.coeff 0 = MvPolynomial.C ((P.coeff 0).coeff 0) :=
      eq_C_of_isHomogeneous_zero (hbi.2 0)
    let c : ℂ := (P.coeff 0).coeff 0
    have hc : c ≠ 0 := fun h0 ↦ hP (by
      rw [hC1, hC2]
      change MvPolynomial.C (MvPolynomial.C c) = 0
      rw [h0, map_zero, map_zero])
    rw [hC1, hC2]
    exact isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (MvPolynomial.C c⁻¹), by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]⟩

private lemma exists_irreducible_dvd_of_biHomog :
    ∀ (N : ℕ) {D k : ℕ} {P : SymPoly}, D + k = N → 0 < N → P ≠ 0 → IsBiHomog P D k →
      ∃ (p : SymPoly) (dp kp : ℕ),
        Irreducible p ∧ IsBiHomog p dp kp ∧ 0 < dp + kp ∧ p ∣ P := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro D k P hN hpos hP hbi
    by_cases hirr : Irreducible P
    · exact ⟨P, D, k, hirr, hbi, by omega, dvd_refl P⟩
    · have hnu : ¬ IsUnit P := by
        rw [isUnit_iff_bidegree_zero hP hbi]; omega
      have hred : ∃ A B : SymPoly, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
        by_contra hnone; push Not at hnone
        exact hirr ⟨hnu, fun a b hab ↦ by
          by_cases ha : IsUnit a
          · exact Or.inl ha
          · exact Or.inr (hnone a b hab ha)⟩
      rcases hred with ⟨A, B, rfl, hAnu, hBnu⟩
      have hA0 : A ≠ 0 := left_ne_zero_of_mul hP
      have hB0 : B ≠ 0 := right_ne_zero_of_mul hP
      obtain ⟨D₁, D₂, k₁, k₂, hD, hk, hAbi, hBbi⟩ := isBiHomog_of_mul hA0 hB0 hbi
      have hApos : 0 < D₁ + k₁ := by
        by_contra h0
        exact hAnu ((isUnit_iff_bidegree_zero hA0 hAbi).mpr (by omega))
      have hBpos : 0 < D₂ + k₂ := by
        by_contra h0
        exact hBnu ((isUnit_iff_bidegree_zero hB0 hBbi).mpr (by omega))
      obtain ⟨p, dp, kp, hirrp, hpbi, hppos, hdvd⟩ :=
        ih (D₁ + k₁) (by omega) rfl hApos hA0 hAbi
      exact ⟨p, dp, kp, hirrp, hpbi, hppos, hdvd.trans (dvd_mul_right A B)⟩

private lemma eulerDeriv_isHomogeneous {v : Fin 3 → Poly3} {k : ℕ} {P : SymPoly}
    (hP : P.IsHomogeneous k) (hk : 1 ≤ k) :
    (eulerDeriv v P).IsHomogeneous (k - 1) := by
  have hpderiv : ∀ r : Fin 3, (MvPolynomial.pderiv r P).IsHomogeneous (k - 1) := by
    intro r e he
    rw [MvPolynomial.coeff_pderiv] at he
    have hne : P.coeff (e + Finsupp.single r 1) ≠ 0 := left_ne_zero_of_mul he
    have hd := hP hne
    rw [fin3_deg_eq_sum] at hd ⊢
    simp only [add_apply, Finsupp.single_apply] at hd
    fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ↓reduceIte, add_zero] at hd <;> omega
  have hterm : ∀ r : Fin 3,
      (MvPolynomial.C (v r) * MvPolynomial.pderiv r P).IsHomogeneous (k - 1) := fun r ↦ by
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (v r)).mul (hpderiv r)
  rw [eulerDeriv_apply]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

private lemma eulerDeriv_eq_zero_of_irreducible_factor {v : Fin 3 → Poly3}
    {p Q : SymPoly} {dp kp r : ℕ} (hr : 1 ≤ r) (hirr : Irreducible p)
    (hpbi : IsBiHomog p dp kp) (hnot : ¬ p ∣ Q)
    (hE : eulerDeriv v (p ^ r * Q) = 0) :
    eulerDeriv v p = 0 ∧ eulerDeriv v Q = 0 := by
  have hp0 : p ≠ 0 := hirr.ne_zero
  have hpr0 : p ^ (r - 1) ≠ 0 := pow_ne_zero _ hp0
  have hrel : p ^ (r - 1) * ((r : SymPoly) * Q * eulerDeriv v p + p * eulerDeriv v Q) = 0 := by
    have h1 := hE
    rw [eulerDeriv_mul, eulerDeriv_pow] at h1
    have hpow : p ^ r = p ^ (r - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    calc p ^ (r - 1) * ((r : SymPoly) * Q * eulerDeriv v p + p * eulerDeriv v Q)
        = (r : SymPoly) * p ^ (r - 1) * eulerDeriv v p * Q +
          (p ^ (r - 1) * p) * eulerDeriv v Q := by ring
      _ = (r : SymPoly) * p ^ (r - 1) * eulerDeriv v p * Q + p ^ r * eulerDeriv v Q := by
          rw [← hpow]
      _ = 0 := h1
  have hsum0 : (r : SymPoly) * Q * eulerDeriv v p + p * eulerDeriv v Q = 0 :=
    (mul_eq_zero.mp hrel).resolve_left hpr0
  have hdvd : p ∣ (r : SymPoly) * Q * eulerDeriv v p :=
    ⟨-eulerDeriv v Q, by linear_combination hsum0⟩
  have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hnot_r : ¬ p ∣ (r : SymPoly) := by
    intro hpr
    have hru : IsUnit (r : SymPoly) := by
      have hrc : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (MvPolynomial.C (r : ℂ)⁻¹), ?_⟩
      rw [show (r : SymPoly) = MvPolynomial.C (MvPolynomial.C (r : ℂ)) by simp,
        ← map_mul, ← map_mul, mul_inv_cancel₀ hrc, map_one, map_one]
    exact hirr.not_isUnit (isUnit_of_dvd_unit hpr hru)
  have hdvd_ep : p ∣ eulerDeriv v p := by
    rcases hprime.dvd_or_dvd hdvd with h1 | h2
    · rcases hprime.dvd_or_dvd h1 with h1a | h1b
      · exact absurd h1a hnot_r
      · exact absurd h1b hnot
    · exact h2
  have hep0 : eulerDeriv v p = 0 := by
    by_cases hk0 : kp = 0
    · rw [hk0] at hpbi
      rw [eq_C_of_isHomogeneous_zero hpbi.1, eulerDeriv_C]
    · by_contra hne
      rcases hdvd_ep with ⟨S, hS⟩
      have hS0 : S ≠ 0 := right_ne_zero_of_mul (hS ▸ hne)
      have hEhom := eulerDeriv_isHomogeneous (v := v) hpbi.1 (by omega)
      rw [hS] at hEhom
      obtain ⟨a, b, hab, hpa, _⟩ := isHomogeneous_of_mul hp0 hS0 hEhom
      have ha_eq : a = kp := isHomogeneous_unique hp0 hpa hpbi.1
      omega
  rw [hep0, mul_zero, zero_add] at hsum0
  exact ⟨hep0, (mul_eq_zero.mp hsum0).resolve_left hp0⟩

/-! ### Part 2: Linear-form valuations `X0Val`, `frameVal`, and sum-of-valuations degree bound -/

/-- Order of vanishing of `f : Poly3` along `{X₀ = 0}` (defined as `0` for `f = 0`). -/
noncomputable def X0Val (f : Poly3) : ℕ :=
  if h : f.support.Nonempty then f.support.inf' h (fun e ↦ e 0) else 0

@[simp] theorem X0Val_zero : X0Val 0 = 0 := by
  simp [X0Val]

private lemma X0Val_eq_inf' {f : Poly3} (h : f.support.Nonempty) :
    X0Val f = f.support.inf' h (fun e ↦ e 0) := by
  simp only [X0Val, h, ↓reduceDIte]

theorem X_zero_pow_dvd_iff_le_X0Val {f : Poly3} (hf : f ≠ 0) (m : ℕ) :
    MvPolynomial.X 0 ^ m ∣ f ↔ m ≤ X0Val f := by
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  rw [X_pow_dvd_iff, X0Val_eq_inf' hne, Finset.le_inf'_iff]

theorem X0Val_mul {f g : Poly3} (hf : f ≠ 0) (hg : g ≠ 0) :
    X0Val (f * g) = X0Val f + X0Val g := by
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  have hge : X0Val f + X0Val g ≤ X0Val (f * g) := by
    rw [← X_zero_pow_dvd_iff_le_X0Val hfg, pow_add]
    exact mul_dvd_mul ((X_zero_pow_dvd_iff_le_X0Val hf _).mpr le_rfl)
      ((X_zero_pow_dvd_iff_le_X0Val hg _).mpr le_rfl)
  have hle : X0Val (f * g) ≤ X0Val f + X0Val g := by
    by_contra hgt; push Not at hgt
    have hdvd : MvPolynomial.X 0 ^ (X0Val f + X0Val g + 1) ∣ f * g :=
      (X_zero_pow_dvd_iff_le_X0Val hfg _).mpr hgt
    let f' := divXPow 0 (X0Val f) f
    let g' := divXPow 0 (X0Val g) g
    have hf_eq : MvPolynomial.X 0 ^ X0Val f * f' = f :=
      X_pow_mul_divXPow ((X_zero_pow_dvd_iff_le_X0Val hf _).mpr le_rfl)
    have hg_eq : MvPolynomial.X 0 ^ X0Val g * g' = g :=
      X_pow_mul_divXPow ((X_zero_pow_dvd_iff_le_X0Val hg _).mpr le_rfl)
    have hnotf : ¬ MvPolynomial.X 0 ∣ f' := by
      rintro ⟨q, hq⟩
      have h1 : MvPolynomial.X 0 ^ (X0Val f + 1) ∣ f := ⟨q, by
        calc f = MvPolynomial.X 0 ^ X0Val f * f' := hf_eq.symm
          _ = MvPolynomial.X 0 ^ (X0Val f + 1) * q := by rw [hq, pow_succ]; ring⟩
      have := (X_zero_pow_dvd_iff_le_X0Val hf _).mp h1; omega
    have hnotg : ¬ MvPolynomial.X 0 ∣ g' := by
      rintro ⟨q, hq⟩
      have h1 : MvPolynomial.X 0 ^ (X0Val g + 1) ∣ g := ⟨q, by
        calc g = MvPolynomial.X 0 ^ X0Val g * g' := hg_eq.symm
          _ = MvPolynomial.X 0 ^ (X0Val g + 1) * q := by rw [hq, pow_succ]; ring⟩
      have := (X_zero_pow_dvd_iff_le_X0Val hg _).mp h1; omega
    have hevf : evalX0Zero f' ≠ 0 := mt (evalX0Zero_eq_zero_iff f').mp hnotf
    have hevg : evalX0Zero g' ≠ 0 := mt (evalX0Zero_eq_zero_iff g').mp hnotg
    have hnotfg : ¬ MvPolynomial.X 0 ∣ f' * g' := by
      rw [← evalX0Zero_eq_zero_iff, map_mul]
      exact mul_ne_zero hevf hevg
    rcases hdvd with ⟨q, hq⟩
    have hmul : MvPolynomial.X 0 ^ (X0Val f + X0Val g) * (f' * g') =
        MvPolynomial.X 0 ^ (X0Val f + X0Val g) * (MvPolynomial.X 0 * q) := by
      calc MvPolynomial.X 0 ^ (X0Val f + X0Val g) * (f' * g')
          = (MvPolynomial.X 0 ^ X0Val f * f') * (MvPolynomial.X 0 ^ X0Val g * g') := by
              rw [pow_add]; ring
        _ = f * g := by rw [hf_eq, hg_eq]
        _ = MvPolynomial.X 0 ^ (X0Val f + X0Val g + 1) * q := hq
        _ = MvPolynomial.X 0 ^ (X0Val f + X0Val g) * (MvPolynomial.X 0 * q) := by
              rw [pow_succ]; ring
    have hne0 : (MvPolynomial.X 0 : Poly3) ^ (X0Val f + X0Val g) ≠ 0 :=
      pow_ne_zero _ (MvPolynomial.X_ne_zero 0)
    exact hnotfg ⟨q, mul_left_cancel₀ hne0 hmul⟩
  omega

/-- Order of vanishing of `f : Poly3` along the first coordinate form `F.form 0` of a frame `F`. -/
noncomputable def frameVal {a : Fin 3 → ℂ} (F : LinearFrame a) (f : Poly3) : ℕ :=
  X0Val (linearSubst F.B f)

theorem frameVal_def {a : Fin 3 → ℂ} (F : LinearFrame a) (f : Poly3) :
    frameVal F f = X0Val (linearSubst F.B f) := rfl

@[simp] theorem frameVal_zero {a : Fin 3 → ℂ} (F : LinearFrame a) : frameVal F 0 = 0 := by
  simp [frameVal]

theorem form0_pow_dvd_iff_le_frameVal {a : Fin 3 → ℂ} (F : LinearFrame a) {f : Poly3}
    (hf : f ≠ 0) (m : ℕ) : F.form 0 ^ m ∣ f ↔ m ≤ frameVal F f := by
  have hBf : linearSubst F.B f ≠ 0 := fun h ↦
    hf (by rw [← linearSubst_M_B F f, h, map_zero])
  rw [form0_pow_dvd_iff F m f, X_zero_pow_dvd_iff_le_X0Val hBf m, frameVal_def]

theorem frameVal_mul {a : Fin 3 → ℂ} (F : LinearFrame a) {f g : Poly3}
    (hf : f ≠ 0) (hg : g ≠ 0) : frameVal F (f * g) = frameVal F f + frameVal F g := by
  have hBf : linearSubst F.B f ≠ 0 := fun h ↦ hf (by rw [← linearSubst_M_B F f, h, map_zero])
  have hBg : linearSubst F.B g ≠ 0 := fun h ↦ hg (by rw [← linearSubst_M_B F g, h, map_zero])
  rw [frameVal_def, frameVal_def, frameVal_def, map_mul, X0Val_mul hBf hBg]

theorem frameVal_C_ne_zero {a : Fin 3 → ℂ} (F : LinearFrame a) {c : ℂ} (hc : c ≠ 0) :
    frameVal F (MvPolynomial.C c) = 0 := by
  have hne : (MvPolynomial.C c : Poly3) ≠ 0 := MvPolynomial.C_ne_zero.mpr hc
  by_contra hpos
  have h1 : F.form 0 ^ 1 ∣ MvPolynomial.C c :=
    (form0_pow_dvd_iff_le_frameVal F hne 1).mpr (by omega)
  rw [pow_one] at h1
  rcases h1 with ⟨q, hq⟩
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hne)
  have hf0 : F.form 0 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hq; exact hne hq
  have hhom : (F.form 0 * q).IsHomogeneous 0 := hq ▸ MvPolynomial.isHomogeneous_C _ c
  obtain ⟨a', b', hab, hfa, _⟩ := isHomogeneous_of_mul hf0 hq0 hhom
  have ha1 : a' = 1 := isHomogeneous_unique hf0 hfa (F.form_isHomogeneous 0)
  omega

/-- Every nonzero linear form `linearFormPoly a` is prime in `Poly3 = ℂ[X₀, X₁, X₂]`. -/
theorem prime_linearFormPoly {a : Fin 3 → ℂ} (ha : a ≠ 0) : Prime (linearFormPoly a) := by
  let F := linearFrameOfNeZero ha
  have hX0_prime : Prime (MvPolynomial.X 0 : Poly3) := by
    refine ⟨MvPolynomial.X_ne_zero 0, ?_, ?_⟩
    · intro hu
      rcases hu.exists_right_inv with ⟨q, hq⟩
      have h1 := congrArg evalX0Zero hq
      simp only [map_mul, evalX0Zero_X0, zero_mul, map_one] at h1
      exact zero_ne_one h1
    · intro p q hdvd
      rw [← evalX0Zero_eq_zero_iff, map_mul, mul_eq_zero,
        evalX0Zero_eq_zero_iff, evalX0Zero_eq_zero_iff] at hdvd
      exact hdvd
  have hB_eq : linearSubst F.B (linearFormPoly a) = MvPolynomial.X 0 := by
    rw [← F.form_zero, linearSubst_B_form]
  refine ⟨linearFormPoly_ne_zero ha, ?_, ?_⟩
  · intro hu
    exact hX0_prime.not_isUnit (hB_eq ▸ hu.map (linearSubst F.B))
  · intro p q hdvd
    have hB : MvPolynomial.X 0 ∣ linearSubst F.B p * linearSubst F.B q := by
      rw [← hB_eq, ← map_mul]; exact map_dvd (linearSubst F.B) hdvd
    rcases hX0_prime.dvd_or_dvd hB with h1 | h2
    · left
      have hM := map_dvd (linearSubst F.M) h1
      rw [linearSubst_M_B, linearSubst_X] at hM
      simpa only [linearFormPoly_def, F.row0] using hM
    · right
      have hM := map_dvd (linearSubst F.M) h2
      rw [linearSubst_M_B, linearSubst_X] at hM
      simpa only [linearFormPoly_def, F.row0] using hM

private lemma not_dvd_linearFormPoly_of_indep {a b : Fin 3 → ℂ} (ha : a ≠ 0)
    (hind : ∀ c : ℂ, c • a ≠ b) : ¬ linearFormPoly a ∣ linearFormPoly b := by
  rintro ⟨q, hq⟩
  have hb : b ≠ 0 := fun h0 ↦ hind 0 (by simp [h0])
  have hlb : linearFormPoly b ≠ 0 := linearFormPoly_ne_zero hb
  have hla : linearFormPoly a ≠ 0 := linearFormPoly_ne_zero ha
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hlb)
  have hhom : (linearFormPoly a * q).IsHomogeneous 1 := hq ▸ linearFormPoly_isHomogeneous b
  obtain ⟨da, dq, hsum, hda, hdq⟩ := isHomogeneous_of_mul hla hq0 hhom
  have ha1 : da = 1 := isHomogeneous_unique hla hda (linearFormPoly_isHomogeneous a)
  have hq0_deg : dq = 0 := by omega
  rw [hq0_deg] at hdq
  have hqC : q = MvPolynomial.C (q.coeff 0) := eq_C_of_isHomogeneous_zero hdq
  apply hind (q.coeff 0)
  ext j
  have hc := congrArg (fun p : Poly3 ↦ p.coeff (Finsupp.single j 1)) hq
  rw [hqC, mul_comm, MvPolynomial.coeff_C_mul] at hc
  have hcoef : ∀ v : Fin 3 → ℂ, (linearFormPoly v).coeff (Finsupp.single j 1) = v j :=
    fun v ↦ by
    rw [linearFormPoly_def]
    fin_cases j <;>
      simp [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_X,
        Finsupp.single_eq_single_iff]
  rw [hcoef, hcoef] at hc
  exact hc.symm

private lemma pow_mul_dvd_of_prime_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    {p A B : R} (hp : Prime p) (hnot : ¬ p ∣ B) :
    ∀ e : ℕ, p ^ e ∣ A → B ∣ A → p ^ e * B ∣ A := by
  intro e
  induction e generalizing A with
  | zero => intro _ hB; simpa using hB
  | succ e ih =>
    intro hpe hB
    rcases hB with ⟨Q, rfl⟩
    have hp_dvd : p ∣ B * Q := (dvd_pow_self p (Nat.succ_ne_zero e)).trans hpe
    rcases hp.dvd_or_dvd hp_dvd with hpB | hpQ
    · exact absurd hpB hnot
    · rcases hpQ with ⟨Q', rfl⟩
      have hpe' : p ^ e ∣ B * Q' := by
        rcases hpe with ⟨R', hR'⟩
        refine ⟨R', ?_⟩
        have h1 : p * (B * Q') = p * (p ^ e * R') := by
          calc p * (B * Q') = B * (p * Q') := by ring
            _ = p ^ (e + 1) * R' := hR'
            _ = p * (p ^ e * R') := by rw [pow_succ']; ring
        exact mul_left_cancel₀ hp.ne_zero h1
      rcases ih hpe' (dvd_mul_right B Q') with ⟨S, hS⟩
      exact ⟨S, by calc B * (p * Q') = p * (B * Q') := by ring
        _ = p * (p ^ e * B * S) := by rw [hS]
        _ = p ^ (e + 1) * B * S := by rw [pow_succ']; ring⟩

private lemma prime_dvd_finset_prod {R ι : Type*} [CommRing R]
    {p : R} (hp : Prime p) {s : Finset ι} {g : ι → R} (h : p ∣ ∏ i ∈ s, g i) :
    ∃ i ∈ s, p ∣ g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact absurd (isUnit_of_dvd_one h) hp.not_isUnit
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_or_dvd h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

/-- Sum of vanishing orders of a nonzero homogeneous polynomial `f` of degree `D` along any
pairwise linearly independent family of linear forms is at most `D`. -/
theorem sum_frameVal_le_deg {n D : ℕ} {forms : Fin n → (Fin 3 → ℂ)}
    (hne : ∀ i, forms i ≠ 0)
    (hind : ∀ i j, i ≠ j → ∀ c : ℂ, c • forms i ≠ forms j)
    (F : ∀ i, LinearFrame (forms i))
    {f : Poly3} (hf0 : f ≠ 0) (hf : f.IsHomogeneous D) :
    ∑ i : Fin n, frameVal (F i) f ≤ D := by
  have hprod_dvd : ∀ s : Finset (Fin n),
      (∏ i ∈ s, linearFormPoly (forms i) ^ frameVal (F i) f) ∣ f := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hpa : Prime (linearFormPoly (forms a)) := prime_linearFormPoly (hne a)
      have hnot : ¬ linearFormPoly (forms a) ∣
          ∏ i ∈ s, linearFormPoly (forms i) ^ frameVal (F i) f := by
        intro hdvd
        obtain ⟨i, hi, hi_dvd⟩ := prime_dvd_finset_prod hpa hdvd
        have hne_ai : a ≠ i := fun heq ↦ ha (heq ▸ hi)
        exact not_dvd_linearFormPoly_of_indep (hne a) (hind a i hne_ai) (hpa.dvd_of_dvd_pow hi_dvd)
      have ha_dvd : linearFormPoly (forms a) ^ frameVal (F a) f ∣ f := by
        rw [← (F a).form_zero]
        exact (form0_pow_dvd_iff_le_frameVal (F a) hf0 _).mpr le_rfl
      exact pow_mul_dvd_of_prime_not_dvd hpa hnot _ ha_dvd ih
  rcases hprod_dvd Finset.univ with ⟨q, hq⟩
  let P : Poly3 := ∏ i : Fin n, linearFormPoly (forms i) ^ frameVal (F i) f
  have hP0 : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (linearFormPoly_ne_zero (hne i))
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hf0)
  have hPhom : P.IsHomogeneous (∑ i : Fin n, frameVal (F i) f) := by
    have h := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin n ↦ linearFormPoly (forms i) ^ frameVal (F i) f)
      (fun i ↦ frameVal (F i) f) fun i _ ↦ by
        simpa using (linearFormPoly_isHomogeneous (forms i)).pow (frameVal (F i) f)
    exact h
  have hPq : (P * q).IsHomogeneous D := hq ▸ hf
  obtain ⟨dP, dq, hsum, hdP, _⟩ := isHomogeneous_of_mul hP0 hq0 hPq
  have heq := isHomogeneous_unique hP0 hdP hPhom
  omega

/-! ### Part 3: Additive parabolic frame weights `frameWeight` and `orbifoldTwist` -/

/-- Ring endomorphism of `SymPoly` transforming both `X` and `T` variables into frame `F`. -/
noncomputable def framePoly {a : Fin 3 → ℂ} (F : LinearFrame a) : SymPoly →+* SymPoly :=
  (MvPolynomial.map (linearSubst F.B).toRingHom).comp (symSubst F.B).toRingHom

theorem framePoly_coeff {a : Fin 3 → ℂ} (F : LinearFrame a) (P : SymPoly)
    (e : Fin 3 →₀ ℕ) :
    (framePoly F P).coeff e = linearSubst F.B ((symSubst F.B P).coeff e) := by
  simp [framePoly, MvPolynomial.coeff_map]

theorem framePoly_ne_zero {a : Fin 3 → ℂ} (F : LinearFrame a) {P : SymPoly} (hP : P ≠ 0) :
    framePoly F P ≠ 0 := by
  intro h0
  apply hP
  have hQ : symSubst F.B P = 0 := by
    apply MvPolynomial.ext; intro e
    have := congrArg (fun R : SymPoly ↦ R.coeff e) h0
    rw [framePoly_coeff, AddMonoidAlgebra.coeff_zero, zero_apply] at this
    have h1 := congrArg (linearSubst F.M) this
    rw [linearSubst_M_B, map_zero] at h1
    rw [AddMonoidAlgebra.coeff_zero, zero_apply]
    exact h1
  rw [← symSubst_M_B F P, hQ, map_zero]

/-- Joint `(T, X)`-exponent support of a polynomial `R : SymPoly`. -/
noncomputable def biSupp (R : SymPoly) :
    Finset ((Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ)) :=
  R.support.biUnion fun eT ↦ (R.coeff eT).support.image fun eX ↦ (eT, eX)

private lemma mem_biSupp_iff (R : SymPoly) (p : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ)) :
    p ∈ biSupp R ↔ (R.coeff p.1).coeff p.2 ≠ 0 := by
  simp only [biSupp, Finset.mem_biUnion, Finset.mem_image, MvPolynomial.mem_support_iff]
  constructor
  · rintro ⟨eT, _, eX, heX, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact heX
  · intro hne
    refine ⟨p.1, ?_, p.2, hne, rfl⟩
    intro h0; apply hne; rw [h0, AddMonoidAlgebra.coeff_zero, zero_apply]

private lemma biSupp_nonempty_iff (R : SymPoly) : (biSupp R).Nonempty ↔ R ≠ 0 := by
  constructor
  · rintro ⟨p, hp⟩ h0
    have := (mem_biSupp_iff R p).mp hp
    rw [h0, AddMonoidAlgebra.coeff_zero, zero_apply, AddMonoidAlgebra.coeff_zero,
      zero_apply] at this
    exact this rfl
  · intro hR
    have hex1 : ∃ eT : Fin 3 →₀ ℕ, R.coeff eT ≠ 0 := by
      by_contra h; push Not at h
      apply hR
      apply MvPolynomial.ext; intro eT
      rw [AddMonoidAlgebra.coeff_zero, zero_apply]; exact h eT
    rcases hex1 with ⟨eT, heT⟩
    have hex2 : ∃ eX : Fin 3 →₀ ℕ, (R.coeff eT).coeff eX ≠ 0 := by
      by_contra h; push Not at h
      apply heT
      apply MvPolynomial.ext; intro eX
      rw [AddMonoidAlgebra.coeff_zero, zero_apply]; exact h eX
    rcases hex2 with ⟨eX, heX⟩
    exact ⟨(eT, eX), (mem_biSupp_iff R (eT, eX)).mpr heX⟩

/-- Minimum weighted `(X₀, T₀)` degree `d * e_X(0) + 3 * e_T(0)` over `(biSupp R)`. -/
noncomputable def minBiWeight (d : ℕ) (R : SymPoly) : ℕ :=
  if h : (biSupp R).Nonempty then (biSupp R).inf' h (fun p ↦ d * p.2 0 + 3 * p.1 0) else 0

private lemma minBiWeight_eq_inf' (d : ℕ) {R : SymPoly} (h : (biSupp R).Nonempty) :
    minBiWeight d R = (biSupp R).inf' h (fun p ↦ d * p.2 0 + 3 * p.1 0) := by
  simp only [minBiWeight, h, ↓reduceDIte]

private lemma baseM_step {M a₁ a₂ b₁ b₂ : ℕ} (hb1 : b₁ < M) (hb2 : b₂ < M)
    (h : a₁ * M + b₁ = a₂ * M + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hM : 0 < M := by omega
  have h1 : (a₁ * M + b₁) / M = a₁ := by
    rw [mul_comm a₁ M, Nat.mul_add_div hM, Nat.div_eq_of_lt hb1, add_zero]
  have h2 : (a₂ * M + b₂) / M = a₂ := by
    rw [mul_comm a₂ M, Nat.mul_add_div hM, Nat.div_eq_of_lt hb2, add_zero]
  have ha : a₁ = a₂ := by rw [← h1, h, h2]
  exact ⟨ha, by nlinarith⟩

private lemma baseM_le {M a₁ a₂ b₁ b₂ : ℕ} (hb2 : b₂ < M)
    (h : a₁ * M + b₁ ≤ a₂ * M + b₂) : a₁ ≤ a₂ := by
  by_contra hgt; push Not at hgt
  have : (a₂ + 1) * M ≤ a₁ * M := Nat.mul_le_mul_right M hgt
  nlinarith

private lemma minBiWeight_mul (d : ℕ) {R₁ R₂ : SymPoly} (h1 : R₁ ≠ 0) (h2 : R₂ ≠ 0) :
    minBiWeight d (R₁ * R₂) = minBiWeight d R₁ + minBiWeight d R₂ := by
  have h12 : R₁ * R₂ ≠ 0 := mul_ne_zero h1 h2
  have hs1 : (biSupp R₁).Nonempty := (biSupp_nonempty_iff R₁).mpr h1
  have hs2 : (biSupp R₂).Nonempty := (biSupp_nonempty_iff R₂).mpr h2
  have hs12 : (biSupp (R₁ * R₂)).Nonempty := (biSupp_nonempty_iff (R₁ * R₂)).mpr h12
  have hge : minBiWeight d R₁ + minBiWeight d R₂ ≤ minBiWeight d (R₁ * R₂) := by
    rw [minBiWeight_eq_inf' d hs12, Finset.le_inf'_iff]
    intro p hp
    have hne := (mem_biSupp_iff (R₁ * R₂) p).mp hp
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_sum] at hne
    obtain ⟨qT, hqT_mem, hqT_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [MvPolynomial.coeff_mul] at hqT_ne
    obtain ⟨qX, hqX_mem, hqX_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hqT_ne
    have hp1 : (qT.1, qX.1) ∈ biSupp R₁ :=
      (mem_biSupp_iff R₁ _).mpr (left_ne_zero_of_mul hqX_ne)
    have hp2 : (qT.2, qX.2) ∈ biSupp R₂ :=
      (mem_biSupp_iff R₂ _).mpr (right_ne_zero_of_mul hqX_ne)
    have hw1 : minBiWeight d R₁ ≤ d * qX.1 0 + 3 * qT.1 0 := by
      rw [minBiWeight_eq_inf' d hs1]; exact Finset.inf'_le _ hp1
    have hw2 : minBiWeight d R₂ ≤ d * qX.2 0 + 3 * qT.2 0 := by
      rw [minBiWeight_eq_inf' d hs2]; exact Finset.inf'_le _ hp2
    have hT0 : qT.1 0 + qT.2 0 = p.1 0 := by
      simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) (Finset.mem_antidiagonal.mp hqT_mem)
    have hX0 : qX.1 0 + qX.2 0 = p.2 0 := by
      simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) (Finset.mem_antidiagonal.mp hqX_mem)
    have hsum : d * p.2 0 + 3 * p.1 0 = (d * qX.1 0 + 3 * qT.1 0) + (d * qX.2 0 + 3 * qT.2 0) := by
      rw [← hX0, ← hT0]; ring
    omega
  have hle : minBiWeight d (R₁ * R₂) ≤ minBiWeight d R₁ + minBiWeight d R₂ := by
    let bound (p : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ)) : ℕ :=
      p.1 0 + p.1 1 + p.1 2 + p.2 0 + p.2 1 + p.2 2
    let M : ℕ := (biSupp R₁ ∪ biSupp R₂).sup bound + 1
    have hM1 : ∀ p ∈ biSupp R₁, bound p < M := fun p hp ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := bound) (Finset.mem_union_left _ hp))
    have hM2 : ∀ p ∈ biSupp R₂, bound p < M := fun p hp ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := bound) (Finset.mem_union_right _ hp))
    let key (p : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ)) : ℕ :=
      ((((((d * p.2 0 + 3 * p.1 0) * M + p.1 0) * M + p.1 1) * M + p.1 2) * M +
        p.2 0) * M + p.2 1) * M + p.2 2
    have hkey_add : ∀ p q : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ),
        key (p + q) = key p + key q := by
      intro p q; simp only [key, Prod.fst_add, Prod.snd_add, add_apply]; ring
    have hkey_inj : ∀ {p q : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ)},
        bound p < M → bound q < M → key p = key q → p = q := by
      intro p q hp hq heq
      dsimp only [key] at heq
      obtain ⟨heq, hx2⟩ := baseM_step (by dsimp only [bound] at hp; omega)
        (by dsimp only [bound] at hq; omega) heq
      obtain ⟨heq, hx1⟩ := baseM_step (by dsimp only [bound] at hp; omega)
        (by dsimp only [bound] at hq; omega) heq
      obtain ⟨heq, hx0⟩ := baseM_step (by dsimp only [bound] at hp; omega)
        (by dsimp only [bound] at hq; omega) heq
      obtain ⟨heq, ht2⟩ := baseM_step (by dsimp only [bound] at hp; omega)
        (by dsimp only [bound] at hq; omega) heq
      obtain ⟨heq, ht1⟩ := baseM_step (by dsimp only [bound] at hp; omega)
        (by dsimp only [bound] at hq; omega) heq
      obtain ⟨_, ht0⟩ := baseM_step (by dsimp only [bound] at hp; omega)
        (by dsimp only [bound] at hq; omega) heq
      apply Prod.ext
      · ext i; fin_cases i <;> assumption
      · ext i; fin_cases i <;> assumption
    have hkey_wle : ∀ {p q : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ)},
        bound q < M → key p ≤ key q → d * p.2 0 + 3 * p.1 0 ≤ d * q.2 0 + 3 * q.1 0 := by
      intro p q hq hle'
      dsimp only [key] at hle'
      have h1 := baseM_le (by dsimp only [bound] at hq; omega) hle'
      have h2 := baseM_le (by dsimp only [bound] at hq; omega) h1
      have h3 := baseM_le (by dsimp only [bound] at hq; omega) h2
      have h4 := baseM_le (by dsimp only [bound] at hq; omega) h3
      have h5 := baseM_le (by dsimp only [bound] at hq; omega) h4
      exact baseM_le (by dsimp only [bound] at hq; omega) h5
    obtain ⟨p₁, hp₁_mem, hp₁_le⟩ := Finset.exists_min_image (biSupp R₁) key hs1
    obtain ⟨p₂, hp₂_mem, hp₂_le⟩ := Finset.exists_min_image (biSupp R₂) key hs2
    have hsum_mem : p₁ + p₂ ∈ biSupp (R₁ * R₂) := by
      rw [mem_biSupp_iff, Prod.fst_add, Prod.snd_add, MvPolynomial.coeff_mul,
        MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single (p₁.1, p₂.1)]
      · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (p₁.2, p₂.2)]
        · exact mul_ne_zero ((mem_biSupp_iff R₁ p₁).mp hp₁_mem)
            ((mem_biSupp_iff R₂ p₂).mp hp₂_mem)
        · rintro ⟨x₁, x₂⟩ hx hne
          by_cases h1x : (p₁.1, x₁) ∈ biSupp R₁
          · by_cases h2x : (p₂.1, x₂) ∈ biSupp R₂
            · exfalso
              have hx_eq : x₁ + x₂ = p₁.2 + p₂.2 := Finset.mem_antidiagonal.mp hx
              have hpair_eq : (p₁.1, x₁) + (p₂.1, x₂) = p₁ + p₂ := Prod.ext rfl hx_eq
              have hk1 := hp₁_le (p₁.1, x₁) h1x
              have hk2 := hp₂_le (p₂.1, x₂) h2x
              have hks : key (p₁.1, x₁) + key (p₂.1, x₂) = key p₁ + key p₂ := by
                rw [← hkey_add, hpair_eq, hkey_add]
              have he1 := hkey_inj (hM1 _ h1x) (hM1 _ hp₁_mem) (by omega)
              have he2 := hkey_inj (hM2 _ h2x) (hM2 _ hp₂_mem) (by omega)
              have hx1 : x₁ = p₁.2 := congrArg Prod.snd he1
              have hx2 : x₂ = p₂.2 := congrArg Prod.snd he2
              exact hne (Prod.ext hx1 hx2)
            · rw [not_not.mp (mt (mem_biSupp_iff R₂ (p₂.1, x₂)).mpr h2x), mul_zero]
          · rw [not_not.mp (mt (mem_biSupp_iff R₁ (p₁.1, x₁)).mpr h1x), zero_mul]
        · intro h; exfalso; rw [Finset.mem_antidiagonal] at h; exact h rfl
      · rintro ⟨t₁, t₂⟩ ht hne
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        by_cases h1t : (t₁, x.1) ∈ biSupp R₁
        · by_cases h2t : (t₂, x.2) ∈ biSupp R₂
          · exfalso
            have ht_eq : t₁ + t₂ = p₁.1 + p₂.1 := Finset.mem_antidiagonal.mp ht
            have hx_eq : x.1 + x.2 = p₁.2 + p₂.2 := Finset.mem_antidiagonal.mp hx
            have hpair_eq : (t₁, x.1) + (t₂, x.2) = p₁ + p₂ := Prod.ext ht_eq hx_eq
            have hk1 := hp₁_le (t₁, x.1) h1t
            have hk2 := hp₂_le (t₂, x.2) h2t
            have hks : key (t₁, x.1) + key (t₂, x.2) = key p₁ + key p₂ := by
              rw [← hkey_add, hpair_eq, hkey_add]
            have he1 := hkey_inj (hM1 _ h1t) (hM1 _ hp₁_mem) (by omega)
            have he2 := hkey_inj (hM2 _ h2t) (hM2 _ hp₂_mem) (by omega)
            have ht1 : t₁ = p₁.1 := congrArg Prod.fst he1
            have ht2 : t₂ = p₂.1 := congrArg Prod.fst he2
            exact hne (Prod.ext ht1 ht2)
          · rw [not_not.mp (mt (mem_biSupp_iff R₂ (t₂, x.2)).mpr h2t), mul_zero]
        · rw [not_not.mp (mt (mem_biSupp_iff R₁ (t₁, x.1)).mpr h1t), zero_mul]
      · intro h; exfalso; rw [Finset.mem_antidiagonal] at h; exact h rfl
    have hw1 : d * p₁.2 0 + 3 * p₁.1 0 = minBiWeight d R₁ := by
      apply le_antisymm
      · rw [minBiWeight_eq_inf' d hs1, Finset.le_inf'_iff]
        intro q hq; exact hkey_wle (hM1 q hq) (hp₁_le q hq)
      · rw [minBiWeight_eq_inf' d hs1]; exact Finset.inf'_le _ hp₁_mem
    have hw2 : d * p₂.2 0 + 3 * p₂.1 0 = minBiWeight d R₂ := by
      apply le_antisymm
      · rw [minBiWeight_eq_inf' d hs2, Finset.le_inf'_iff]
        intro q hq; exact hkey_wle (hM2 q hq) (hp₂_le q hq)
      · rw [minBiWeight_eq_inf' d hs2]; exact Finset.inf'_le _ hp₂_mem
    have hinf : minBiWeight d (R₁ * R₂) ≤ d * (p₁ + p₂).2 0 + 3 * (p₁ + p₂).1 0 := by
      rw [minBiWeight_eq_inf' d hs12]; exact Finset.inf'_le _ hsum_mem
    have hadd_w : d * (p₁ + p₂).2 0 + 3 * (p₁ + p₂).1 0 =
        (d * p₁.2 0 + 3 * p₁.1 0) + (d * p₂.2 0 + 3 * p₂.1 0) := by
      simp only [Prod.fst_add, Prod.snd_add, add_apply]; ring
    omega
  omega

/-- Parabolic frame weight of a `T`-degree-`k` polynomial `P` along a frame `F`. -/
noncomputable def frameWeight {a : Fin 3 → ℂ} (F : LinearFrame a) (d k : ℕ)
    (P : SymPoly) : ℤ :=
  (minBiWeight d (framePoly F P) : ℤ) - 3 * (k : ℤ)

theorem frameWeight_def {a : Fin 3 → ℂ} (F : LinearFrame a) (d k : ℕ) (P : SymPoly) :
    frameWeight F d k P = (minBiWeight d (framePoly F P) : ℤ) - 3 * (k : ℤ) := rfl

theorem frameWeight_mul {a : Fin 3 → ℂ} (F : LinearFrame a) (d k₁ k₂ : ℕ)
    {P₁ P₂ : SymPoly} (h1 : P₁ ≠ 0) (h2 : P₂ ≠ 0) :
    frameWeight F d (k₁ + k₂) (P₁ * P₂) =
      frameWeight F d k₁ P₁ + frameWeight F d k₂ P₂ := by
  rw [frameWeight_def, frameWeight_def, frameWeight_def, map_mul,
    minBiWeight_mul d (framePoly_ne_zero F h1) (framePoly_ne_zero F h2)]
  push_cast; ring

theorem frameWeight_le_of_coeff_ne_zero {a : Fin 3 → ℂ} (F : LinearFrame a) (d k : ℕ)
    {P : SymPoly} {eT : Fin 3 →₀ ℕ} (hne : (symSubst F.B P).coeff eT ≠ 0) :
    frameWeight F d k P ≤
      (d : ℤ) * (frameVal F ((symSubst F.B P).coeff eT) : ℤ) +
        3 * (eT 0 : ℤ) - 3 * (k : ℤ) := by
  let q := linearSubst F.B ((symSubst F.B P).coeff eT)
  have hq0 : q ≠ 0 := fun h0 ↦ hne (by
    have h1 := congrArg (linearSubst F.M) h0
    rwa [linearSubst_M_B, map_zero] at h1)
  have hqs : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq0
  obtain ⟨eX, heX_mem, heX_le⟩ := Finset.exists_min_image q.support (fun e ↦ e 0) hqs
  have heX0 : eX 0 = frameVal F ((symSubst F.B P).coeff eT) := by
    rw [frameVal_def, X0Val_eq_inf' hqs]
    apply le_antisymm
    · rw [Finset.le_inf'_iff]; exact heX_le
    · exact Finset.inf'_le _ heX_mem
  have hmem : (eT, eX) ∈ biSupp (framePoly F P) := by
    rw [mem_biSupp_iff, framePoly_coeff]
    exact MvPolynomial.mem_support_iff.mp heX_mem
  have hneR : (biSupp (framePoly F P)).Nonempty := ⟨(eT, eX), hmem⟩
  have hinf : minBiWeight d (framePoly F P) ≤ d * eX 0 + 3 * eT 0 := by
    rw [minBiWeight_eq_inf' d hneR]; exact Finset.inf'_le _ hmem
  rw [frameWeight_def, ← heX0]
  have hinfz : (minBiWeight d (framePoly F P) : ℤ) ≤
      (d : ℤ) * (eX 0 : ℤ) + 3 * (eT 0 : ℤ) := by
    exact_mod_cast hinf
  linarith

theorem frameWeight_C_eq {a : Fin 3 → ℂ} (F : LinearFrame a) (d : ℕ) {f : Poly3}
    (hf : f ≠ 0) :
    frameWeight F d 0 (MvPolynomial.C f) = (d : ℤ) * (frameVal F f : ℤ) := by
  have hC : symSubst F.B (MvPolynomial.C f) = MvPolynomial.C f := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  have hR : framePoly F (MvPolynomial.C f) = MvPolynomial.C (linearSubst F.B f) := by
    apply MvPolynomial.ext; intro e
    rw [framePoly_coeff, hC, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
    split_ifs <;> simp
  have hBf : linearSubst F.B f ≠ 0 :=
    fun h0 ↦ hf (by rw [← linearSubst_M_B F f, h0, map_zero])
  have hne : (biSupp (framePoly F (MvPolynomial.C f))).Nonempty :=
    (biSupp_nonempty_iff _).mpr (framePoly_ne_zero F (MvPolynomial.C_ne_zero.mpr hf))
  have hmin : minBiWeight d (framePoly F (MvPolynomial.C f)) = d * frameVal F f := by
    apply le_antisymm
    · have hle := frameWeight_le_of_coeff_ne_zero F d 0 (P := MvPolynomial.C f) (eT := 0)
        (by rw [hC, MvPolynomial.coeff_C]; simpa using hf)
      rw [hC, MvPolynomial.coeff_C] at hle
      simp only [↓reduceIte, zero_apply, Nat.cast_zero, mul_zero, add_zero, sub_zero,
        frameWeight_def] at hle
      exact_mod_cast hle
    · rw [minBiWeight_eq_inf' d hne, Finset.le_inf'_iff]
      intro p hp
      rw [mem_biSupp_iff, hR, MvPolynomial.coeff_C] at hp
      split_ifs at hp with hp1
      · have heX : frameVal F f ≤ p.2 0 := by
          rw [frameVal_def, X0Val_eq_inf' (MvPolynomial.support_nonempty.mpr hBf)]
          exact Finset.inf'_le _ (MvPolynomial.mem_support_iff.mpr hp)
        have hmul : d * frameVal F f ≤ d * p.2 0 := Nat.mul_le_mul_left d heX
        omega
      · rw [AddMonoidAlgebra.coeff_zero, zero_apply] at hp; exact absurd rfl hp
  rw [frameWeight_def, hmin]; push_cast; ring

theorem frameWeight_nonneg_of_mem_orbifoldSubmodule {d n : ℕ} (A : LineArrangementForms d)
    {k : ℤ} {ω : (E0 n).piece k} (hω : ω ∈ (orbifoldSubmodule A n).sub k)
    (hω0 : ω ≠ 0) (i : Fin d) :
    0 ≤ frameWeight (linearFrameWithX2 (A.not_Z i)) d (2 * n) (toSymPoly ω.val) := by
  let F := linearFrameWithX2 (A.not_Z i)
  have hW0 : toSymPoly ω.val ≠ 0 := by
    intro h0; apply hω0; apply Subtype.ext; funext idx; apply Subtype.ext
    have := congrArg (fun P ↦ symCoeff n P idx) h0
    rwa [symCoeff_toSymPoly, symCoeff_def, AddMonoidAlgebra.coeff_zero, zero_apply,
      smul_zero] at this
  have hne : (biSupp (framePoly F (toSymPoly ω.val))).Nonempty :=
    (biSupp_nonempty_iff _).mpr (framePoly_ne_zero F hW0)
  have hmem_i := (mem_lineFiltrationSubmodule_iff_frame (A.ne_zero i) F (2 * n) 3 d k ω).mp
    ((mem_orbifoldSubmodule_iff A n k ω).mp hω i)
  have hge : 3 * (2 * n) ≤ minBiWeight d (framePoly F (toSymPoly ω.val)) := by
    rw [minBiWeight_eq_inf' d hne, Finset.le_inf'_iff]
    intro p hp
    rw [mem_biSupp_iff, framePoly_coeff] at hp
    have hcoeff_ne : (symSubst F.B (toSymPoly ω.val)).coeff p.1 ≠ 0 := fun h0 ↦
      hp (by rw [h0, map_zero, AddMonoidAlgebra.coeff_zero, zero_apply])
    have hdeg := symSubst_isHomogeneous F.B (toSymPoly_isHomogeneous ω.val) hcoeff_ne
    rw [fin3_deg_eq_sum] at hdeg
    let idx : TriIndex (2 * n) := mkTri (2 * n) (p.1 0) (p.1 1) (by omega)
    have hp1_eq : triExp (2 * n) idx = p.1 := by
      ext j; fin_cases j
      · exact triExp_zero _ _
      · exact triExp_one _ _
      · change triExp (2 * n) idx 2 = p.1 2; rw [triExp_two]
        change 2 * n - triA idx - triB idx = p.1 2; dsimp only [idx]
        rw [triA_mkTri, triB_mkTri]; omega
    have hfc : (symSubst F.B (toSymPoly ω.val)).coeff p.1 =
        (triMultinom (2 * n) idx : ℂ) • frameCoeff F ω idx := by
      rw [frameCoeff_def, symCoeff_def, hp1_eq, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (triMultinom_pos _ _).ne'), one_smul]
    let u : Fin (2 * n + 1) := ⟨triA idx, by have := triA_add_triB_add_triC idx; omega⟩
    have hdvd1 : F.form 0 ^ orbifoldExp (2 * n) 3 d u ∣ frameCoeff F ω idx := hmem_i idx
    have hdvd2 : F.form 0 ^ orbifoldExp (2 * n) 3 d u ∣
        (symSubst F.B (toSymPoly ω.val)).coeff p.1 := by
      rw [hfc, Algebra.smul_def]; exact dvd_mul_of_dvd_right hdvd1 _
    have hdvdX : MvPolynomial.X 0 ^ orbifoldExp (2 * n) 3 d u ∣
        linearSubst F.B ((symSubst F.B (toSymPoly ω.val)).coeff p.1) :=
      (form0_pow_dvd_iff F _ _).mp hdvd2
    have hle_x : orbifoldExp (2 * n) 3 d u ≤ p.2 0 :=
      (X_pow_dvd_iff 0 _ _).mp hdvdX p.2 (MvPolynomial.mem_support_iff.mpr hp)
    have hd_pos : 0 < d := by have := A.hd; omega
    have hdiv := Nat.div_add_mod (3 * (2 * n - u.val) + d - 1) d
    have hmod : (3 * (2 * n - u.val) + d - 1) % d < d := Nat.mod_lt _ hd_pos
    have hexp : orbifoldExp (2 * n) 3 d u = (3 * (2 * n - u.val) + d - 1) / d :=
      orbifoldExp_def (2 * n) 3 d u
    have hu1 : u.val = p.1 0 := triA_mkTri (2 * n) (p.1 0) (p.1 1) (by omega)
    have h3 : 3 * (2 * n - p.1 0) ≤ d * orbifoldExp (2 * n) 3 d u := by
      rw [← hu1, hexp]; omega
    have hdx : d * orbifoldExp (2 * n) 3 d u ≤ d * p.2 0 := Nat.mul_le_mul_left d hle_x
    omega
  rw [frameWeight_def]
  have hgez : (3 * (2 * n) : ℤ) ≤ (minBiWeight d (framePoly F (toSymPoly ω.val)) : ℤ) := by
    exact_mod_cast hge
  push_cast at hgez ⊢
  linarith

/-- Orbifold slope twist `T(P) = d (D - 2 k) - ∑_i frameWeight (F_i) d k P`. -/
noncomputable def orbifoldTwist {d : ℕ} (A : LineArrangementForms d) (D k : ℕ)
    (P : SymPoly) : ℤ :=
  (d : ℤ) * ((D : ℤ) - 2 * (k : ℤ)) -
    ∑ i : Fin d, frameWeight (linearFrameWithX2 (A.not_Z i)) d k P

theorem orbifoldTwist_def {d : ℕ} (A : LineArrangementForms d) (D k : ℕ) (P : SymPoly) :
    orbifoldTwist A D k P =
      (d : ℤ) * ((D : ℤ) - 2 * (k : ℤ)) -
        ∑ i : Fin d, frameWeight (linearFrameWithX2 (A.not_Z i)) d k P := rfl

theorem orbifoldTwist_mul {d : ℕ} (A : LineArrangementForms d) (D₁ D₂ k₁ k₂ : ℕ)
    {P₁ P₂ : SymPoly} (h1 : P₁ ≠ 0) (h2 : P₂ ≠ 0) :
    orbifoldTwist A (D₁ + D₂) (k₁ + k₂) (P₁ * P₂) =
      orbifoldTwist A D₁ k₁ P₁ + orbifoldTwist A D₂ k₂ P₂ := by
  simp only [orbifoldTwist_def, frameWeight_mul _ d k₁ k₂ h1 h2, Finset.sum_add_distrib]
  push_cast; ring

theorem orbifoldTwist_pow {d : ℕ} (A : LineArrangementForms d) (D k : ℕ) {P : SymPoly}
    (hP : P ≠ 0) (r : ℕ) (hr : 1 ≤ r) :
    orbifoldTwist A (r * D) (r * k) (P ^ r) = (r : ℤ) * orbifoldTwist A D k P := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [pow_succ, Nat.succ_mul, Nat.succ_mul,
        orbifoldTwist_mul A (r * D) D (r * k) k (pow_ne_zero r hP) hP, ih (by omega)]
      push_cast; ring

private lemma orbifoldTwist_bidegree_zero {d : ℕ} (A : LineArrangementForms d) {P : SymPoly}
    (hP : P ≠ 0) (hbi : IsBiHomog P 0 0) : orbifoldTwist A 0 0 P = 0 := by
  have hC1 : P = MvPolynomial.C (P.coeff 0) := eq_C_of_isHomogeneous_zero hbi.1
  have hC2 : P.coeff 0 = MvPolynomial.C ((P.coeff 0).coeff 0) :=
    eq_C_of_isHomogeneous_zero (hbi.2 0)
  have hc : (P.coeff 0).coeff 0 ≠ 0 := fun h0 ↦ hP (by rw [hC1, hC2, h0, map_zero, map_zero])
  rw [orbifoldTwist_def]
  have hsum0 : ∑ i : Fin d, frameWeight (linearFrameWithX2 (A.not_Z i)) d 0 P = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [hC1, hC2, frameWeight_C_eq _ d (MvPolynomial.C_ne_zero.mpr hc),
        frameVal_C_ne_zero _ hc]
      simp
  rw [hsum0]; simp

private lemma exists_irreducible_neg_twist_aux {d : ℕ} (A : LineArrangementForms d) :
    ∀ (N : ℕ) {D k : ℕ} {P : SymPoly}, D + k = N → P ≠ 0 → IsBiHomog P D k →
      eulerDeriv MvPolynomial.X P = 0 → orbifoldTwist A D k P < 0 →
      ∃ (dp kp : ℕ) (p : SymPoly), Irreducible p ∧ IsBiHomog p dp kp ∧
        eulerDeriv MvPolynomial.X p = 0 ∧ orbifoldTwist A dp kp p < 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro D k P hN hP hbi hE hlt
    have hpos : 0 < N := by
      by_contra h0
      have hDk : D = 0 ∧ k = 0 := by omega
      rcases hDk with ⟨rfl, rfl⟩
      have := orbifoldTwist_bidegree_zero A hP hbi
      omega
    obtain ⟨p, dp, kp, hirr, hpbi, hppos, hdvd⟩ :=
      exists_irreducible_dvd_of_biHomog N hN hpos hP hbi
    have hp0 : p ≠ 0 := hirr.ne_zero
    have hnot_big : ¬ p ^ (N + 1) ∣ P := by
      rintro ⟨Q, hQ⟩
      have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hP)
      have hpr_bi : IsBiHomog (p ^ (N + 1)) ((N + 1) * dp) ((N + 1) * kp) := by
        clear hQ hQ0
        induction (N + 1) with
        | zero => simpa using isBiHomog_one
        | succ m ihm =>
          rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
          exact ihm.mul hpbi
      have hbi' : IsBiHomog (p ^ (N + 1) * Q) D k := hQ ▸ hbi
      obtain ⟨D₁, D₂, k₁, k₂, hD, hk, h1, _⟩ :=
        isBiHomog_of_mul (pow_ne_zero _ hp0) hQ0 hbi'
      obtain ⟨rfl, rfl⟩ := isBiHomog_unique (pow_ne_zero _ hp0) hpr_bi h1
      have hmul_ge : N + 1 ≤ (N + 1) * (dp + kp) := Nat.le_mul_of_pos_right _ hppos
      have : (N + 1) * dp + (N + 1) * kp = (N + 1) * (dp + kp) := by ring
      omega
    classical
    have hex : ∃ m : ℕ, ¬ p ^ (m + 1) ∣ P := ⟨N, hnot_big⟩
    let r : ℕ := Nat.find hex
    have hr_not : ¬ p ^ (r + 1) ∣ P := Nat.find_spec hex
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hr_eq : r = 0 := by omega
      rw [hr_eq, zero_add, pow_one] at hr_not
      exact hr_not hdvd
    have hr_dvd : p ^ r ∣ P := by
      have hlt_r : r - 1 < r := by omega
      have hmin := Nat.find_min hex hlt_r
      push Not at hmin
      rwa [Nat.sub_add_cancel hr_pos] at hmin
    rcases hr_dvd with ⟨Q, hQ⟩
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hP)
    have hnot_Q : ¬ p ∣ Q := by
      rintro ⟨S, rfl⟩
      exact hr_not ⟨S, by rw [hQ, pow_succ]; ring⟩
    have hpr_bi : IsBiHomog (p ^ r) (r * dp) (r * kp) := by
      clear hQ hQ0 hnot_Q hr_not hr_pos
      induction r with
      | zero => simpa using isBiHomog_one
      | succ m ihm =>
        rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
        exact ihm.mul hpbi
    obtain ⟨D₁, D₂, k₁, k₂, hD, hk, h1, hQbi⟩ :=
      isBiHomog_of_mul (pow_ne_zero r hp0) hQ0 (hQ ▸ hbi)
    obtain ⟨rfl, rfl⟩ := isBiHomog_unique (pow_ne_zero r hp0) hpr_bi h1
    have ⟨hEp, hEQ⟩ :=
      eulerDeriv_eq_zero_of_irreducible_factor hr_pos hirr hpbi hnot_Q (hQ ▸ hE)
    have hT_eq : orbifoldTwist A D k P =
        (r : ℤ) * orbifoldTwist A dp kp p + orbifoldTwist A D₂ k₂ Q := by
      rw [← hD, ← hk, hQ,
        orbifoldTwist_mul A (r * dp) D₂ (r * kp) k₂ (pow_ne_zero r hp0) hQ0,
        orbifoldTwist_pow A dp kp hp0 r hr_pos]
    by_cases htp : orbifoldTwist A dp kp p < 0
    · exact ⟨dp, kp, p, hirr, hpbi, hEp, htp⟩
    · have htQ : orbifoldTwist A D₂ k₂ Q < 0 := by
        have hr_nn : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
        have hmul_nn : 0 ≤ (r : ℤ) * orbifoldTwist A dp kp p := mul_nonneg hr_nn (by omega)
        linarith
      have hlt_N : D₂ + k₂ < N := by
        have hmul_pos : 1 ≤ r * (dp + kp) := Nat.mul_pos hr_pos hppos
        have : r * dp + r * kp = r * (dp + kp) := by ring
        omega
      exact ih (D₂ + k₂) hlt_N rfl hQ0 hQbi hEQ htQ

/-- If `3 ∑_{p ∈ A.pts} r_p² < 4 d²`, there exists an irreducible bi-homogeneous polynomial
`P : SymPoly` of bidegree `(D, k)` annihilated by `eulerDeriv X` with strictly negative
`orbifoldTwist A D k P`. -/
theorem exists_irreducible_neg_twist {d : ℕ} (A : LineArrangementForms d)
    (hlt : 3 * ∑ p ∈ A.pts, (A.mult p : ℤ) ^ 2 < 4 * (d : ℤ) ^ 2) :
    ∃ (D k : ℕ) (P : SymPoly), Irreducible P ∧ IsBiHomog P D k ∧
      eulerDeriv MvPolynomial.X P = 0 ∧ orbifoldTwist A D k P < 0 := by
  obtain ⟨m, hm, ω, hω_mem, hω_ne⟩ := exists_nonzero_orbifoldSubmodule_neg_one A hlt
  let n : ℕ := m * d
  have hn_pos : 1 ≤ n := by have := A.hd; exact Nat.mul_pos hm (by omega)
  let W : SymPoly := toSymPoly ω.val
  have hW_ne : W ≠ 0 := by
    intro h0; apply hω_ne; apply Subtype.ext; funext idx; apply Subtype.ext
    have := congrArg (fun P ↦ symCoeff n P idx) h0
    rwa [symCoeff_toSymPoly, symCoeff_def, AddMonoidAlgebra.coeff_zero, zero_apply,
      smul_zero] at this
  have hW_bi : IsBiHomog W (4 * n - 1) (2 * n) := by
    refine ⟨toSymPoly_isHomogeneous ω.val, fun e ↦ ?_⟩
    have hm' := toSymPoly_coeff_mem_homogSubmodule ω.val e
    have hdeg : (-1 : ℤ) + 4 * (n : ℤ) = ((4 * n - 1 : ℕ) : ℤ) := by omega
    rw [hdeg] at hm'
    exact mem_homogSubmodule_iff_isHomogeneous.mp hm'
  have hW_E : eulerDeriv MvPolynomial.X W = 0 := by
    rw [eulerDeriv_eq_zero_iff n MvPolynomial.X (toSymPoly_isHomogeneous ω.val)]
    intro a b c habc
    rw [symCoeff_toSymPoly, symCoeff_toSymPoly, symCoeff_toSymPoly]
    exact ω.property a b c habc
  have hW_twist : orbifoldTwist A (4 * n - 1) (2 * n) W < 0 := by
    rw [orbifoldTwist_def]
    have hsum_nn : 0 ≤ ∑ i : Fin d, frameWeight (linearFrameWithX2 (A.not_Z i)) d (2 * n) W :=
      Finset.sum_nonneg fun i _ ↦ frameWeight_nonneg_of_mem_orbifoldSubmodule A hω_mem hω_ne i
    have hcast : ((4 * n - 1 : ℕ) : ℤ) - 2 * ((2 * n : ℕ) : ℤ) = -1 := by omega
    have hd_pos : (0 : ℤ) < (d : ℤ) := by have := A.hd; omega
    rw [hcast]
    linarith
  exact exists_irreducible_neg_twist_aux A ((4 * n - 1) + 2 * n) rfl hW_ne hW_bi hW_E hW_twist

end Projectivization

end
