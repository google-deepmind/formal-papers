/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SpecialLinearTwo.Automorphisms
public import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
public import Mathlib.GroupTheory.Sylow
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import PaperLib.GroupTheory.SpecialLinearTwo.Burnside
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

/-!
# Parabolic Geometry and Subfield Reconstruction in `SL(2, k)`

This module provides the parabolic Sylow-`p` geometry used in the Dickson / Larsen–Pink
classification of proper subgroups of `SL(2, k)` over a finite field `k` of odd characteristic `p`:

1. Conjugating a nontrivial element into `upperUnipotent k` identifies it as parabolic with
   fixed point `σ • ∞`.
2. Every parabolic element of `PSL(2, k)` has order `p`.
3. Any upper-triangular element fixing `∞` that commutes with a nontrivial upper translation lies
   in `upperUnipotent k`.
4. **Parabolic subfield reconstruction**: if `H < SL(2, k)` has projective image `Hbar ≤ PSL(2, k)`
   of order `(Q + 1) * d * Q` with `Q = p ^ m`, `d ∈ {(Q - 1) / 2, Q - 1}`, two distinct Sylow
   `p`-subgroups fixing `x₁ ≠ x₂` in the same `Hbar`-orbit, and `|Stab_{Hbar}(x₁)| = d * Q`, then
   some subgroup `H' ≤ H` of index at most `60` (in fact at most `2`) is conjugate in `GL(2, k)`
   into `SL(2, k₀)` for a proper subfield `k₀ < k` of cardinality `Q`.

## Main declarations

* `Matrix.SpecialLinearGroup.conj_upperUnipotent_fixedPoint_eq`: parabolicity and fixed-point
  identification for elements conjugate into `upperUnipotent k`.
* `Matrix.SpecialLinearGroup.orderOf_parabolic_eq_char`: every parabolic element `g ∈ PSL(2, k)`
  satisfies `g ^ p = 1` in characteristic `p`.
* `Matrix.SpecialLinearGroup.mem_upperUnipotent_of_smul_infty_and_sq_eq_one`: criterion for an
  element fixing `∞` and centralizing a nonzero translation to lie in `upperUnipotent k`.
* `Matrix.SpecialLinearGroup.exists_subfield_conj_of_parabolic_params`: subfield reconstruction
  from the parabolic Burnside parameters.
-/

public section

open scoped MatrixGroups
open OnePoint

namespace Matrix.SpecialLinearGroup

section ParabolicSubfield

/-- If `g ≠ 1` in `PSL(2, k)` satisfies `σ⁻¹ * g * σ ∈ upperUnipotent k`, then `g` is parabolic
with `parabolicFixedPoint g = σ • ∞`. -/
theorem conj_upperUnipotent_fixedPoint_eq {k : Type*} [Field k] [NeZero (2 : k)]
    [DecidableEq k] {σ : PSL(2, k)} {g : PSL(2, k)} (hg1 : g ≠ 1)
    (hg : σ⁻¹ * g * σ ∈ Matrix.ProjectiveSpecialLinearGroup.upperUnipotent k) :
    Matrix.ProjectiveSpecialLinearGroup.IsParabolic g ∧
      Matrix.ProjectiveSpecialLinearGroup.parabolicFixedPoint g = σ • (∞ : OnePoint k) := by
  obtain ⟨c, hc⟩ := Matrix.ProjectiveSpecialLinearGroup.mem_upperUnipotent_iff.mp hg
  have hc0 : c ≠ 0 := by
    intro h0; subst h0
    have h1 : σ⁻¹ * g * σ = 1 := by simp [← hc]
    exact hg1 (by
      calc g = σ * (σ⁻¹ * g * σ) * σ⁻¹ := by group
        _ = 1 := by rw [h1]; group)
  have hpar_c : Matrix.ProjectiveSpecialLinearGroup.IsParabolic
      (Matrix.ProjectiveSpecialLinearGroup.upperRightHom c) :=
    (Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_eq_upperRightHom
      (Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty c)).mpr ⟨c, hc0, rfl⟩
  have hg_eq : g = σ * Matrix.ProjectiveSpecialLinearGroup.upperRightHom c * σ⁻¹ := by
    rw [hc]; group
  have hpar_g : Matrix.ProjectiveSpecialLinearGroup.IsParabolic g := by
    rw [hg_eq]
    exact (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff σ _).mpr hpar_c
  refine ⟨hpar_g, ?_⟩
  rw [hg_eq, hpar_c.parabolicFixedPoint_conj σ,
    Matrix.ProjectiveSpecialLinearGroup.parabolicFixedPoint_upperRightHom]

/-- Every parabolic element `g ∈ PSL(2, k)` over a field `k` of characteristic `p` (with `2 ≠ 0`)
satisfies `g ^ p = 1`. -/
theorem orderOf_parabolic_eq_char {k : Type*} [Field k] [NeZero (2 : k)]
    (p : ℕ) [CharP k p] {g : PSL(2, k)}
    (hg : Matrix.ProjectiveSpecialLinearGroup.IsParabolic g) :
    g ^ p = 1 := by
  classical
  obtain ⟨σ, c, _, hconj⟩ :=
    Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_conj_upperRightHom.mp hg
  have hcp : (Matrix.ProjectiveSpecialLinearGroup.upperRightHom c) ^ p = 1 := by
    rw [Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply, ← QuotientGroup.mk_pow]
    have hpow : ∀ n : ℕ, (transvection (zero_ne_one' (Fin 2)) c) ^ n =
        transvection (zero_ne_one' (Fin 2)) ((n : k) * c) := by
      intro n
      induction n with
      | zero => simp [transvection_coeff_zero]
      | succ n ih => rw [pow_succ, ih, ← transvection_add]; congr 1; push_cast; ring
    rw [hpow p, CharP.cast_eq_zero k p, zero_mul, transvection_coeff_zero, QuotientGroup.mk_one]
  have hconj' : σ⁻¹ * g * σ = Matrix.ProjectiveSpecialLinearGroup.upperRightHom c := by
    rw [hconj]; group
  have hconj_pow : ∀ m : ℕ, (σ⁻¹ * g * σ) ^ m = σ⁻¹ * g ^ m * σ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, pow_succ]; group
  have : σ⁻¹ * g ^ p * σ = 1 := by rw [← hconj_pow p, hconj', hcp]
  calc g ^ p = σ * (σ⁻¹ * g ^ p * σ) * σ⁻¹ := by group
    _ = 1 := by rw [this]; group

/-- An element `g ∈ PSL(2, k)` fixing `∞` and centralizing a nonzero translation `upperRightHom x`
lies in `upperUnipotent k`. -/
theorem mem_upperUnipotent_of_smul_infty_and_sq_eq_one {k : Type*} [Field k]
    [DecidableEq k] {g : PSL(2, k)} (hg : g • (∞ : OnePoint k) = ∞)
    (hcomm : ∃ x : k, x ≠ 0 ∧
      g * Matrix.ProjectiveSpecialLinearGroup.upperRightHom x * g⁻¹ =
        Matrix.ProjectiveSpecialLinearGroup.upperRightHom x) :
    g ∈ Matrix.ProjectiveSpecialLinearGroup.upperUnipotent k := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  rw [Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff] at hg
  obtain ⟨x, hx0, hx⟩ := hcomm
  rw [Matrix.ProjectiveSpecialLinearGroup.mk_mul_upperRightHom_mul_inv A hg x] at hx
  have hsq : (A : Matrix (Fin 2) (Fin 2) k) 0 0 ^ 2 = 1 :=
    mul_right_cancel₀ hx0
      (by simpa using Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective hx)
  have hdet := A.det_coe
  rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hdet
  have hd : (A : Matrix (Fin 2) (Fin 2) k) 0 0 = (A : Matrix (Fin 2) (Fin 2) k) 1 1 := by
    have h0 : (A : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    exact mul_left_cancel₀ h0 (by rw [← sq, hsq, hdet])
  exact Matrix.ProjectiveSpecialLinearGroup.mem_upperUnipotent_iff.mpr
    ⟨_, (Matrix.ProjectiveSpecialLinearGroup.mk_eq_upperRightHom A hg hd).symm⟩

private abbrev conjPslEquiv {k : Type*} [Field k] (τSL : SL(2, k))
    (D : GL (Fin 2) k) : PSL(2, k) ≃* PSL(2, k) :=
  (MulAut.conj (τSL : PSL(2, k))⁻¹).trans (Matrix.ProjectiveSpecialLinearGroup.conjGL D)

private lemma conj_Hbar_eq {k : Type*} [Field k] (H : Subgroup SL(2, k))
    (τSL : SL(2, k)) (D : GL (Fin 2) k) :
    let π := QuotientGroup.mk' (Subgroup.center SL(2, k))
    let P_tot : GL (Fin 2) k := D * toGL τSL⁻¹
    (H.map (conjGL P_tot).toMonoidHom).map π = (H.map π).map (conjPslEquiv τSL D).toMonoidHom := by
  intro π P_tot
  have heq : ∀ h : SL(2, k), conjPslEquiv τSL D (π h) = π (conjGL P_tot h) := by
    intro h
    have h1 : conjGL P_tot h = conjGL D (τSL⁻¹ * h * τSL) := by
      dsimp only [P_tot]
      rw [conjGL_mul, conjGL_toGL, inv_inv]
    rw [h1]
    simp only [conjPslEquiv, MulEquiv.trans_apply, MulAut.conj_apply, inv_inv, π,
      QuotientGroup.mk'_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
    rw [map_mul, map_mul, map_inv]
    simp [Matrix.ProjectiveSpecialLinearGroup.conjGL_mk]
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨π h, ⟨h, hh, rfl⟩, heq h⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨conjGL P_tot h, ⟨h, hh, rfl⟩, (heq h).symm⟩

private lemma conj_smul_eq {k : Type*} [Field k] [DecidableEq k]
    (τSL : SL(2, k)) (D : GL (Fin 2) k) (g : PSL(2, k)) (y : OnePoint k) :
    let τ : PSL(2, k) := (τSL : PSL(2, k))
    conjPslEquiv τSL D g • (D • (τ⁻¹ • y)) = D • (τ⁻¹ • (g • y)) := by
  intro τ
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
  have h1 : conjPslEquiv τSL D (M : PSL(2, k)) =
      (conjGL D (τSL⁻¹ * M * τSL) : PSL(2, k)) := by
    simp [conjPslEquiv, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [h1, pslMk_smul]
  have hGL : toGL (conjGL D (τSL⁻¹ * M * τSL)) =
      D * (toGL τSL)⁻¹ * toGL M * toGL τSL * D⁻¹ := by
    have hconj : toGL (conjGL D (τSL⁻¹ * M * τSL)) = D * toGL (τSL⁻¹ * M * τSL) * D⁻¹ := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul]
      change ((conjGL D (τSL⁻¹ * M * τSL) : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) =
        (D : Matrix (Fin 2) (Fin 2) k) *
          ((τSL⁻¹ * M * τSL : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) *
          ((D⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)
      rw [coe_conjGL]
    rw [hconj, map_mul, map_mul, map_inv]
    simp only [mul_assoc]
  rw [hGL]
  have hτinv : τ⁻¹ = ((τSL⁻¹ : SL(2, k)) : PSL(2, k)) := by
    simp [τ, QuotientGroup.mk_inv]
  rw [hτinv, pslMk_smul, pslMk_smul, map_inv]
  simp only [mul_smul, smul_inv_smul, inv_smul_smul, pslMk_smul]

private def upperTransAddSubgroup {k : Type*} [Field k] (Hbar : Subgroup PSL(2, k)) :
    AddSubgroup k where
  carrier := { a : k | Matrix.ProjectiveSpecialLinearGroup.upperRightHom a ∈ Hbar }
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change Matrix.ProjectiveSpecialLinearGroup.upperRightHom a ∈ Hbar at ha
    change Matrix.ProjectiveSpecialLinearGroup.upperRightHom b ∈ Hbar at hb
    change Matrix.ProjectiveSpecialLinearGroup.upperRightHom (a + b) ∈ Hbar
    rw [Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply] at ha hb ⊢
    rw [transvection_add, QuotientGroup.mk_mul]
    exact Hbar.mul_mem ha hb
  neg_mem' := by
    intro a ha
    change Matrix.ProjectiveSpecialLinearGroup.upperRightHom a ∈ Hbar at ha
    change Matrix.ProjectiveSpecialLinearGroup.upperRightHom (-a) ∈ Hbar
    rw [Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply] at ha ⊢
    rw [← transvection_inv, QuotientGroup.mk_inv]
    exact Hbar.inv_mem ha

private lemma exists_parabolic_conj_A_card {k : Type*} [Field k] [Finite k]
    [DecidableEq k] [NeZero (2 : k)] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    {H : Subgroup SL(2, k)}
    {P₁ : Sylow p (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))}
    {x₁ x₂ : OnePoint k} (hx_ne : x₂ ≠ x₁)
    (hx₁ : ∀ g ∈ (P₁ : Subgroup (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))),
      (g : PSL(2, k)) ≠ 1 →
      Matrix.ProjectiveSpecialLinearGroup.IsParabolic (g : PSL(2, k)) ∧
        Matrix.ProjectiveSpecialLinearGroup.parabolicFixedPoint (g : PSL(2, k)) = x₁)
    {m d : ℕ} (hm_pos : 0 < m)
    (hQ_card : Nat.card P₁ = p ^ m) (hd_eq : 2 * d = p ^ m - 1 ∨ d = p ^ m - 1)
    (hHbar_card : Nat.card (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))) =
      (p ^ m + 1) * d * p ^ m) :
    ∃ (τSL : SL(2, k)) (a₀ : k) (D : GL (Fin 2) k),
      a₀ ≠ 0 ∧
      (τSL : PSL(2, k)) • ((0 : k) : OnePoint k) = x₂ ∧
      (τSL : PSL(2, k)) • (∞ : OnePoint k) = x₁ ∧
      D • (∞ : OnePoint k) = ∞ ∧
      D • ((0 : k) : OnePoint k) = ((0 : k) : OnePoint k) ∧
      (∀ x : k, Matrix.ProjectiveSpecialLinearGroup.conjGL D
          (Matrix.ProjectiveSpecialLinearGroup.upperRightHom x) =
        Matrix.ProjectiveSpecialLinearGroup.upperRightHom (a₀⁻¹ * x)) ∧
      (∀ y : k, Matrix.ProjectiveSpecialLinearGroup.conjGL D
          (transvection (one_ne_zero' (Fin 2)) y : PSL(2, k)) =
        (transvection (one_ne_zero' (Fin 2)) (a₀ * y) : PSL(2, k))) ∧
      (1 : k) ∈ upperTransAddSubgroup ((H.map (conjGL (D * toGL τSL⁻¹)).toMonoidHom).map
        (QuotientGroup.mk' (Subgroup.center SL(2, k)))) ∧
      Nat.card (upperTransAddSubgroup ((H.map (conjGL (D * toGL τSL⁻¹)).toMonoidHom).map
        (QuotientGroup.mk' (Subgroup.center SL(2, k))))) = p ^ m := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  set Q := p ^ m
  obtain ⟨τGL, hτdet, hτ0, hτinf⟩ := OnePoint.exists_smul_zero_infty_eq hx_ne
  let τSL : SL(2, k) := ⟨(τGL : Matrix (Fin 2) (Fin 2) k), hτdet⟩
  let τ : PSL(2, k) := (τSL : PSL(2, k))
  have hτ_toGL : toGL τSL = τGL := Units.ext rfl
  have hτ_0 : τ • ((0 : k) : OnePoint k) = x₂ := by
    rw [show τ = (τSL : PSL(2, k)) from rfl, pslMk_smul, hτ_toGL]; exact hτ0
  have hτ_inf : τ • (∞ : OnePoint k) = x₁ := by
    rw [show τ = (τSL : PSL(2, k)) from rfl, pslMk_smul, hτ_toGL]; exact hτinf
  let π := QuotientGroup.mk' (Subgroup.center SL(2, k))
  have hP₁_nt : Nontrivial P₁ := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, hQ_card]
    exact Nat.one_lt_pow hm_pos.ne' hp.out.one_lt
  obtain ⟨⟨g₁, hg₁⟩, hg₁_ne1⟩ := exists_ne (1 : P₁)
  have hg₁_psl_ne : (g₁.val : PSL(2, k)) ≠ 1 := fun h ↦
    hg₁_ne1 (Subtype.ext (Subtype.ext h))
  have hg₁_par := hx₁ g₁ hg₁ hg₁_psl_ne
  have hg₁_conj_inf : (τ⁻¹ * g₁.val * τ) • (∞ : OnePoint k) = ∞ := by
    rw [mul_smul, mul_smul, hτ_inf, ← hg₁_par.2, hg₁_par.1.smul_parabolicFixedPoint, hg₁_par.2,
      ← hτ_inf, inv_smul_smul]
  have hg₁_conj_par : Matrix.ProjectiveSpecialLinearGroup.IsParabolic (τ⁻¹ * g₁.val * τ) :=
    (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff' τ g₁.val).mpr hg₁_par.1
  obtain ⟨a₀, ha₀, ha₀_eq⟩ :=
    (Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_eq_upperRightHom
      hg₁_conj_inf).mp hg₁_conj_par
  let D : GL (Fin 2) k :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => a₀⁻¹ | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1)
      (by rw [Matrix.det_fin_two]; simp [ha₀])
  have hD_inv : (((D⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => a₀ | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 := by
    have hmul : (D : Matrix (Fin 2) (Fin 2) k) *
        (Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => a₀ | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1) = 1 := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two, ha₀]
    have h1 : (((D⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)) *
        (D : Matrix (Fin 2) (Fin 2) k) = 1 := Units.inv_mul D
    calc (((D⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k))
        = (((D⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)) * 1 := (Matrix.mul_one _).symm
      _ = (((D⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)) *
          ((D : Matrix (Fin 2) (Fin 2) k) * _) := by rw [hmul]
      _ = ((((D⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)) *
          (D : Matrix (Fin 2) (Fin 2) k)) * _ := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [h1, Matrix.one_mul]
  let Hbar₁ : Subgroup PSL(2, k) := (H.map (conjGL (D * toGL τSL⁻¹)).toMonoidHom).map π
  let e_psl := conjPslEquiv τSL D
  have hHbar₁_eq : Hbar₁ = (H.map π).map e_psl.toMonoidHom := conj_Hbar_eq H τSL D
  have hD_inf : D • (∞ : OnePoint k) = ∞ := by
    rw [OnePoint.smul_infty_eq_self_iff]; simp [D]
  have hD_zero : D • ((0 : k) : OnePoint k) = ((0 : k) : OnePoint k) := by
    rw [OnePoint.smul_some_eq_ite]; simp [D]
  have hD_u : ∀ x : k, Matrix.ProjectiveSpecialLinearGroup.conjGL D
      (Matrix.ProjectiveSpecialLinearGroup.upperRightHom x) =
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom (a₀⁻¹ * x) := by
    intro x
    rw [Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply,
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply,
      Matrix.ProjectiveSpecialLinearGroup.conjGL_mk]
    congr 1; apply Subtype.ext; ext i j
    rw [coe_conjGL, hD_inv]
    fin_cases i <;> fin_cases j <;>
      simp [D, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, ha₀]
  have hD_l : ∀ y : k, Matrix.ProjectiveSpecialLinearGroup.conjGL D
      (transvection (one_ne_zero' (Fin 2)) y : PSL(2, k)) =
      (transvection (one_ne_zero' (Fin 2)) (a₀ * y) : PSL(2, k)) := by
    intro y
    rw [Matrix.ProjectiveSpecialLinearGroup.conjGL_mk]
    congr 1; apply Subtype.ext; ext i j
    rw [coe_conjGL, hD_inv]
    fin_cases i <;> fin_cases j <;>
      simp [D, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, ha₀]
    ring
  let A : AddSubgroup k := upperTransAddSubgroup Hbar₁
  have h1_mem_A : (1 : k) ∈ A := by
    change Matrix.ProjectiveSpecialLinearGroup.upperRightHom 1 ∈ Hbar₁
    have hmem : e_psl g₁.val ∈ Hbar₁ := by
      rw [hHbar₁_eq]; exact Subgroup.mem_map_of_mem _ g₁.property
    have heq1 : e_psl g₁.val = Matrix.ProjectiveSpecialLinearGroup.upperRightHom 1 := by
      simp only [e_psl, MulEquiv.trans_apply, MulAut.conj_apply, inv_inv]
      rw [ha₀_eq, hD_u, inv_mul_cancel₀ ha₀]
    rwa [← heq1]
  have hA_ge_Q : Q ≤ Nat.card A := by
    let f : P₁ → A := fun g ↦
      ⟨if h : (g.val.val : PSL(2, k)) = 1 then 0 else
        Classical.choose
          ((Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_eq_upperRightHom
          (show (τ⁻¹ * g.val.val * τ) • (∞ : OnePoint k) = ∞ by
            have hp := hx₁ g.val g.property h
            rw [mul_smul, mul_smul, hτ_inf, ← hp.2, hp.1.smul_parabolicFixedPoint, hp.2,
              ← hτ_inf, inv_smul_smul])).mp
          ((Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff' τ g.val.val).mpr
            (hx₁ g.val g.property h).1)) * a₀⁻¹, by
        split_ifs with h
        · exact zero_mem A
        · set c := Classical.choose
            ((Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_eq_upperRightHom
              (show (τ⁻¹ * g.val.val * τ) • (∞ : OnePoint k) = ∞ by
                have hp := hx₁ g.val g.property h
                rw [mul_smul, mul_smul, hτ_inf, ← hp.2, hp.1.smul_parabolicFixedPoint, hp.2,
                  ← hτ_inf, inv_smul_smul])).mp
              ((Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff' τ g.val.val).mpr
                (hx₁ g.val g.property h).1))
          have hc_eq : τ⁻¹ * g.val.val * τ = Matrix.ProjectiveSpecialLinearGroup.upperRightHom c :=
            (Classical.choose_spec
              ((Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_eq_upperRightHom
                (show (τ⁻¹ * g.val.val * τ) • (∞ : OnePoint k) = ∞ by
                  have hp := hx₁ g.val g.property h
                  rw [mul_smul, mul_smul, hτ_inf, ← hp.2, hp.1.smul_parabolicFixedPoint, hp.2,
                    ← hτ_inf, inv_smul_smul])).mp
                ((Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff' τ g.val.val).mpr
                  (hx₁ g.val g.property h).1))).2
          change Matrix.ProjectiveSpecialLinearGroup.upperRightHom (c * a₀⁻¹) ∈ Hbar₁
          rw [mul_comm, ← hD_u, ← hc_eq]
          have hmem : e_psl g.val.val ∈ Hbar₁ := by
            rw [hHbar₁_eq]; exact Subgroup.mem_map_of_mem _ g.val.property
          dsimp only [e_psl, conjPslEquiv] at hmem
          rw [MulEquiv.trans_apply, MulAut.conj_apply, inv_inv] at hmem
          exact hmem⟩
    have hf_val : ∀ g : P₁, Matrix.ProjectiveSpecialLinearGroup.upperRightHom (f g).val =
        e_psl g.val.val := by
      intro g
      dsimp only [f]
      split_ifs with h
      · rw [h, map_one]; simp
      · set c := Classical.choose
          ((Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_eq_upperRightHom
            (show (τ⁻¹ * g.val.val * τ) • (∞ : OnePoint k) = ∞ by
              have hp := hx₁ g.val g.property h
              rw [mul_smul, mul_smul, hτ_inf, ← hp.2, hp.1.smul_parabolicFixedPoint, hp.2,
                ← hτ_inf, inv_smul_smul])).mp
            ((Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff' τ g.val.val).mpr
              (hx₁ g.val g.property h).1))
        have hc_eq : τ⁻¹ * g.val.val * τ = Matrix.ProjectiveSpecialLinearGroup.upperRightHom c :=
          (Classical.choose_spec
            ((Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_eq_upperRightHom
              (show (τ⁻¹ * g.val.val * τ) • (∞ : OnePoint k) = ∞ by
                have hp := hx₁ g.val g.property h
                rw [mul_smul, mul_smul, hτ_inf, ← hp.2, hp.1.smul_parabolicFixedPoint, hp.2,
                  ← hτ_inf, inv_smul_smul])).mp
              ((Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff' τ g.val.val).mpr
                (hx₁ g.val g.property h).1))).2
        rw [mul_comm, ← hD_u, ← hc_eq]
        dsimp only [e_psl, conjPslEquiv]
        rw [MulEquiv.trans_apply, MulAut.conj_apply, inv_inv]
    have hf_inj : Function.Injective f := fun x y hxy ↦ by
      have h1 : e_psl x.val.val = e_psl y.val.val := by
        rw [← hf_val x, ← hf_val y, congrArg Subtype.val hxy]
      exact Subtype.ext (Subtype.ext (e_psl.injective h1))
    rw [← hQ_card]
    exact Nat.card_le_card_of_injective f hf_inj
  have hA_le_Q : Nat.card A ≤ Q := by
    let HU : Subgroup PSL(2, k) := Hbar₁ ⊓ Matrix.ProjectiveSpecialLinearGroup.upperUnipotent k
    have hA_p : IsPGroup p HU := by
      have hU_p : IsPGroup p (Matrix.ProjectiveSpecialLinearGroup.upperUnipotent k) := by
        obtain ⟨n', _, hn'⟩ := FiniteField.card k p
        refine IsPGroup.of_card (n := n') ?_
        rw [Matrix.ProjectiveSpecialLinearGroup.natCard_upperUnipotent,
          Nat.card_eq_fintype_card, hn']
      exact hU_p.of_injective (Subgroup.inclusion inf_le_right) (Subgroup.inclusion_injective _)
    have hA_card_eq : Nat.card A = Nat.card HU := by
      exact Nat.card_congr (Equiv.ofBijective
        (fun a : A ↦ (⟨Matrix.ProjectiveSpecialLinearGroup.upperRightHom a.val,
          ⟨a.property, Matrix.ProjectiveSpecialLinearGroup.mem_upperUnipotent_iff.mpr ⟨a.val,
              rfl⟩⟩⟩ :
          HU))
        ⟨fun _ _ h ↦ Subtype.ext (Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective
          (congrArg Subtype.val h)), fun ⟨g, hgH, hgU⟩ ↦ by
          obtain ⟨a, rfl⟩ := Matrix.ProjectiveSpecialLinearGroup.mem_upperUnipotent_iff.mp hgU
          exact ⟨⟨a, hgH⟩, rfl⟩⟩)
    have hcard_Hbar₁ : Nat.card Hbar₁ = (Q + 1) * d * Q := by
      rw [← hHbar_card]
      exact Nat.card_congr (Equiv.ofBijective
        (fun x : H.map π ↦
          (⟨e_psl x.val, hHbar₁_eq ▸ Subgroup.mem_map_of_mem _ x.property⟩ : Hbar₁))
        ⟨fun _ _ h ↦ Subtype.ext (e_psl.injective (congrArg Subtype.val h)),
         fun ⟨y, hy⟩ ↦ by
          rw [hHbar₁_eq] at hy
          obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
          exact ⟨⟨x, hx⟩, rfl⟩⟩).symm
    obtain ⟨r, hr⟩ := hA_p.exists_card_eq
    have hdvd_Hbar₁ : p ^ r ∣ (Q + 1) * d * Q := by
      rw [← hr, ← hcard_Hbar₁]
      let K : Subgroup Hbar₁ := HU.subgroupOf Hbar₁
      have hK_card : Nat.card K = Nat.card HU :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : HU ≤ Hbar₁))
      rw [← hK_card]
      exact Subgroup.card_subgroup_dvd_card K
    have hcop_Q1 : Nat.Coprime p (Q + 1) := by
      rw [Nat.Prime.coprime_iff_not_dvd hp.out]
      intro hd
      have h1 : p ∣ Q := dvd_pow_self p hm_pos.ne'
      have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hd
      exact hp.out.not_dvd_one h2
    have hcop_d : Nat.Coprime p d := by
      rw [Nat.Prime.coprime_iff_not_dvd hp.out]
      intro hd
      have hd_Q1 : d ∣ Q - 1 := by
        rcases hd_eq with h2d | h1d
        · exact ⟨2, by omega⟩
        · exact ⟨1, by omega⟩
      have hp_Q1 : p ∣ Q - 1 := dvd_trans hd hd_Q1
      have hp_Q : p ∣ Q := dvd_pow_self p hm_pos.ne'
      have hp_1 : p ∣ 1 := by
        have hQ_ge : 1 ≤ Q := Nat.one_le_pow m p hp.out.pos
        have hsub : Q - (Q - 1) = 1 := Nat.sub_sub_self hQ_ge
        rw [← hsub]; exact Nat.dvd_sub hp_Q hp_Q1
      exact hp.out.not_dvd_one hp_1
    have hdvd_Q : p ^ r ∣ Q :=
      ((hcop_Q1.mul_right hcop_d).pow_left r).dvd_of_dvd_mul_left hdvd_Hbar₁
    rw [hA_card_eq, hr]
    exact Nat.le_of_dvd (pow_pos hp.out.pos m) hdvd_Q
  exact ⟨τSL, a₀, D, ha₀, hτ_0, hτ_inf, hD_inf, hD_zero, hD_u, hD_l, h1_mem_A,
    le_antisymm hA_le_Q hA_ge_Q⟩

private lemma exists_parabolic_subfield_k₀ {k : Type*} [Field k] [Finite k]
    [DecidableEq k] [NeZero (2 : k)] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    {H : Subgroup SL(2, k)} {x₁ x₂ : OnePoint k}
    {m d : ℕ} (hm_pos : 0 < m) (hd_pos : 0 < d) (hd_eq : 2 * d = p ^ m - 1 ∨ d = p ^ m - 1)
    (hN_card : Nat.card (MulAction.stabilizer
      (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))) x₁) = d * p ^ m)
    (hpar_pts : Nat.card (MulAction.orbit
      (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))) x₁) = p ^ m + 1)
    (hx₂_orb : x₂ ∈ MulAction.orbit
      (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))) x₁)
    (τSL : SL(2, k)) (D : GL (Fin 2) k)
    (hτ_0 : (τSL : PSL(2, k)) • ((0 : k) : OnePoint k) = x₂)
    (hτ_inf : (τSL : PSL(2, k)) • (∞ : OnePoint k) = x₁)
    (hD_inf : D • (∞ : OnePoint k) = ∞)
    (hD_zero : D • ((0 : k) : OnePoint k) = ((0 : k) : OnePoint k))
    (h1_mem_A : (1 : k) ∈ upperTransAddSubgroup ((H.map (conjGL (D * toGL τSL⁻¹)).toMonoidHom).map
      (QuotientGroup.mk' (Subgroup.center SL(2, k)))))
    (hA_card : Nat.card (upperTransAddSubgroup ((H.map (conjGL (D * toGL τSL⁻¹)).toMonoidHom).map
      (QuotientGroup.mk' (Subgroup.center SL(2, k))))) = p ^ m) :
    ∃ k₀ : Subfield k,
      Nat.card k₀ = p ^ m ∧
      (∀ x : k, x ∈ upperTransAddSubgroup ((H.map (conjGL (D * toGL τSL⁻¹)).toMonoidHom).map
        (QuotientGroup.mk' (Subgroup.center SL(2, k)))) ↔ x ∈ k₀) ∧
      (∀ z : k, (z : OnePoint k) ∈ MulAction.orbit
        ((H.map (conjGL (D * toGL τSL⁻¹)).toMonoidHom).map
          (QuotientGroup.mk' (Subgroup.center SL(2, k)))) (∞ : OnePoint k) → z ∈ k₀) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  set Q := p ^ m
  have hp_ne2 : p ≠ 2 := fun h ↦
    NeZero.ne (2 : k) (by simpa [h] using CharP.cast_eq_zero k p)
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hodd_p : Odd p := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left hp_ne2)
  have hodd_Q : Odd Q := hodd_p.pow
  let π := QuotientGroup.mk' (Subgroup.center SL(2, k))
  let τ : PSL(2, k) := (τSL : PSL(2, k))
  let Hbar₁ : Subgroup PSL(2, k) := (H.map (conjGL (D * toGL τSL⁻¹)).toMonoidHom).map π
  let e_psl := conjPslEquiv τSL D
  have hHbar₁_eq : Hbar₁ = (H.map π).map e_psl.toMonoidHom := conj_Hbar_eq H τSL D
  have he_smul : ∀ (g : PSL(2, k)) (y : OnePoint k),
      e_psl g • (D • (τ⁻¹ • y)) = D • (τ⁻¹ • (g • y)) := conj_smul_eq τSL D
  let A : AddSubgroup k := upperTransAddSubgroup Hbar₁
  let orb₁ : Set (OnePoint k) := MulAction.orbit Hbar₁ (∞ : OnePoint k)
  have horb₁_eq : orb₁ = (fun y ↦ D • (τ⁻¹ • y)) '' MulAction.orbit (H.map π) x₁ := by
    ext z
    simp only [orb₁, MulAction.mem_orbit_iff, Set.mem_image, Subtype.exists, hHbar₁_eq,
      Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨_, ⟨g, hgH, rfl⟩, rfl⟩
      refine ⟨g • x₁, ⟨g, hgH, rfl⟩, ?_⟩
      have h1 : D • (τ⁻¹ • x₁) = ∞ := by rw [← hτ_inf, inv_smul_smul, hD_inf]
      have h2 := he_smul g x₁
      rw [h1] at h2
      exact h2.symm
    · rintro ⟨_, ⟨g, hgH, rfl⟩, rfl⟩
      refine ⟨e_psl g, ⟨g, hgH, rfl⟩, ?_⟩
      have h1 : D • (τ⁻¹ • x₁) = ∞ := by rw [← hτ_inf, inv_smul_smul, hD_inf]
      have h2 := he_smul g x₁
      rw [h1] at h2
      exact h2
  have horb₁_card : Nat.card orb₁ = Q + 1 := by
    rw [horb₁_eq, ← hpar_pts]
    let f : OnePoint k → OnePoint k := fun y ↦ D • (τ⁻¹ • y)
    have hf_inj : Function.Injective f := fun a b h ↦
      (MulAction.injective τ⁻¹) ((MulAction.injective D) h)
    exact (Nat.card_congr (Equiv.Set.image f _ hf_inj)).symm
  have h0_mem_orb₁ : ((0 : k) : OnePoint k) ∈ orb₁ := by
    rw [horb₁_eq]
    refine ⟨x₂, hx₂_orb, ?_⟩
    dsimp only
    rw [← hτ_0, inv_smul_smul, hD_zero]
  have horb₁_mem_of_A : ∀ a ∈ A, (a : OnePoint k) ∈ orb₁ := by
    intro a ha
    have hact : (⟨Matrix.ProjectiveSpecialLinearGroup.upperRightHom a, ha⟩ : Hbar₁) •
        ((0 : k) : OnePoint k) = (a : OnePoint k) := by
      change Matrix.ProjectiveSpecialLinearGroup.upperRightHom a • ((0 : k) : OnePoint k) = _
      simp
    obtain ⟨g₀, hg₀⟩ := h0_mem_orb₁
    refine ⟨⟨Matrix.ProjectiveSpecialLinearGroup.upperRightHom a, ha⟩ * g₀, ?_⟩
    dsimp only at hg₀ ⊢
    rw [mul_smul, hg₀, hact]
  have horb₁_subset_A : ∀ z : k, (z : OnePoint k) ∈ orb₁ → z ∈ A := by
    intro z hz
    let S_A : Set (OnePoint k) := insert ∞ ((fun a : k ↦ (a : OnePoint k)) '' (A : Set k))
    have hSA_sub : S_A ⊆ orb₁ := by
      rintro y (rfl | ⟨a, ha, rfl⟩)
      · exact MulAction.mem_orbit_self _
      · exact horb₁_mem_of_A a ha
    have hSA_card : Nat.card S_A = Q + 1 := by
      have hfin : ((fun a : k ↦ (a : OnePoint k)) '' (A : Set k)).Finite := Set.toFinite _
      have hnot : (∞ : OnePoint k) ∉ (fun a : k ↦ (a : OnePoint k)) '' (A : Set k) := by
        rintro ⟨a, _, h⟩; exact OnePoint.coe_ne_infty a h
      rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnot hfin,
        Set.ncard_image_of_injective _ OnePoint.coe_injective, ← Nat.card_coe_set_eq]
      exact congrArg (· + 1) hA_card
    have hEq_set : S_A = orb₁ := by
      have hfin_orb : orb₁.Finite := Set.toFinite _
      exact Set.eq_of_subset_of_ncard_le hSA_sub
        (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hSA_card, horb₁_card]) hfin_orb
    rw [← hEq_set] at hz
    rcases hz with hinf | ⟨a, ha, hza⟩
    · exact absurd hinf (OnePoint.coe_ne_infty z)
    · rwa [← OnePoint.coe_eq_coe.mp hza]
  let N₁ : Subgroup Hbar₁ := MulAction.stabilizer Hbar₁ (∞ : OnePoint k)
  have hN₁_card : Nat.card N₁ = d * Q := by
    rw [← hN_card]
    let eH : H.map π ≃* Hbar₁ :=
      { toFun := fun x ↦ ⟨e_psl x.val, hHbar₁_eq ▸ Subgroup.mem_map_of_mem _ x.property⟩
        invFun := fun y ↦ ⟨e_psl.symm y.val, by
          have hy' : (y : PSL(2, k)) ∈ (H.map π).map e_psl.toMonoidHom := hHbar₁_eq ▸ y.property
          obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp hy'
          simpa [← hxy] using hx⟩
        left_inv := fun x ↦ Subtype.ext (e_psl.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (e_psl.apply_symm_apply y.val)
        map_mul' := fun a b ↦ Subtype.ext (map_mul e_psl a.val b.val) }
    refine (Nat.card_congr (Equiv.ofBijective
      (fun x : MulAction.stabilizer (H.map π) x₁ ↦
        (⟨eH x.val, by
          change e_psl x.val.val • (∞ : OnePoint k) = ∞
          have h1 : D • (τ⁻¹ • x₁) = ∞ := by rw [← hτ_inf, inv_smul_smul, hD_inf]
          have hx : (x.val : PSL(2, k)) • x₁ = x₁ := x.property
          rw [← h1, he_smul, hx]⟩ : N₁))
      ⟨fun _ _ h ↦ Subtype.ext (eH.injective (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ by
        refine ⟨⟨eH.symm y, ?_⟩, Subtype.ext (eH.apply_symm_apply y)⟩
        have h1 : D • (τ⁻¹ • x₁) = ∞ := by rw [← hτ_inf, inv_smul_smul, hD_inf]
        have h2 := he_smul (eH.symm y).val x₁
        have h3 : e_psl (eH.symm y).val = y.val := congrArg Subtype.val (eH.apply_symm_apply y)
        have hy' : (y : PSL(2, k)) • (∞ : OnePoint k) = ∞ := hy
        rw [h1, h3, hy'] at h2
        exact (MulAction.injective τ⁻¹) ((MulAction.injective D) (h2.symm.trans h1.symm))⟩)).symm
  let T : Subgroup N₁ := MulAction.stabilizer N₁ ((0 : k) : OnePoint k)
  have hN₁_orb0_card : Nat.card (MulAction.orbit N₁ ((0 : k) : OnePoint k)) = Q := by
    have hEq_orb : MulAction.orbit N₁ ((0 : k) : OnePoint k) =
        (fun a : k ↦ (a : OnePoint k)) '' (A : Set k) := by
      ext y
      constructor
      · rintro ⟨⟨g, hgN⟩, rfl⟩
        have hy_orb : (g : PSL(2, k)) • ((0 : k) : OnePoint k) ∈ orb₁ := by
          obtain ⟨g₀, hg₀⟩ := h0_mem_orb₁
          refine ⟨g * g₀, ?_⟩
          dsimp only at hg₀ ⊢
          rw [mul_smul, hg₀]
          rfl
        have hy_ne_inf : (g : PSL(2, k)) • ((0 : k) : OnePoint k) ≠ ∞ := by
          intro hinf
          have : (g : PSL(2, k)) • ((0 : k) : OnePoint k) = (g : PSL(2, k)) • (∞ : OnePoint k) :=
            hinf.trans hgN.symm
          exact OnePoint.coe_ne_infty (0 : k) (MulAction.injective (g : PSL(2, k)) this)
        induction hy_val : (g : PSL(2, k)) • ((0 : k) : OnePoint k) using OnePoint.rec with
        | infty => exact (hy_ne_inf hy_val).elim
        | coe z => exact ⟨z, horb₁_subset_A z (hy_val ▸ hy_orb), hy_val.symm⟩
      · rintro ⟨a, haA, rfl⟩
        refine ⟨⟨⟨Matrix.ProjectiveSpecialLinearGroup.upperRightHom a, haA⟩,
          Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty a⟩, ?_⟩
        change Matrix.ProjectiveSpecialLinearGroup.upperRightHom a • ((0 : k) : OnePoint k) = _
        simp
    rw [hEq_orb, Nat.card_coe_set_eq, Set.ncard_image_of_injective _ OnePoint.coe_injective,
      ← Nat.card_coe_set_eq]
    exact hA_card
  have hT_card : Nat.card T = d := by
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N₁ ((0 : k) : OnePoint k)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      hN₁_orb0_card, hN₁_card] at hos
    have hQ_pos : 0 < Q := by omega
    nlinarith
  have hT_conj_u : ∀ g : T, ∃ u : kˣ,
      (g.val.val.val : PSL(2, k)) * Matrix.ProjectiveSpecialLinearGroup.upperRightHom 1 *
        (g.val.val.val : PSL(2, k))⁻¹ =
            Matrix.ProjectiveSpecialLinearGroup.upperRightHom (u : k) := by
    intro g
    obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (g.val.val.val : PSL(2, k))
    have hinf : (M : PSL(2, k)) • (∞ : OnePoint k) = ∞ := by rw [hM]; exact g.val.property
    rw [Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff] at hinf
    have hdet := M.det_coe
    rw [Matrix.det_fin_two, hinf, mul_zero, sub_zero] at hdet
    have ha0 : (M : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    refine ⟨Units.mk0 ((M : Matrix (Fin 2) (Fin 2) k) 0 0 ^ 2) (pow_ne_zero 2 ha0), ?_⟩
    rw [← hM, Matrix.ProjectiveSpecialLinearGroup.mk_mul_upperRightHom_mul_inv M hinf 1, mul_one]
    rfl
  choose φT hφT using hT_conj_u
  have hφT_mul : ∀ g₁ g₂ : T, φT (g₁ * g₂) = φT g₁ * φT g₂ := by
    intro g₁ g₂
    apply Units.ext
    apply Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective
    have h1 := hφT (g₁ * g₂)
    have h2 : ((g₁ * g₂ : T).val.val.val : PSL(2, k)) =
        (g₁.val.val.val : PSL(2, k)) * (g₂.val.val.val : PSL(2, k)) := rfl
    have h1' : (g₁.val.val.val : PSL(2, k)) * ((g₂.val.val.val : PSL(2, k)) *
        Matrix.ProjectiveSpecialLinearGroup.upperRightHom 1 *
        (g₂.val.val.val : PSL(2, k))⁻¹) * (g₁.val.val.val : PSL(2, k))⁻¹ =
        Matrix.ProjectiveSpecialLinearGroup.upperRightHom ((φT (g₁ * g₂) : kˣ) : k) := by
      rw [← h1, h2]; group
    rw [hφT g₂] at h1'
    obtain ⟨M₁, hM₁⟩ := QuotientGroup.mk_surjective (g₁.val.val.val : PSL(2, k))
    have hinf₁ : (M₁ : PSL(2, k)) • (∞ : OnePoint k) = ∞ := by rw [hM₁]; exact g₁.val.property
    rw [Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff] at hinf₁
    have hg₁_1 := hφT g₁
    rw [← hM₁, Matrix.ProjectiveSpecialLinearGroup.mk_mul_upperRightHom_mul_inv M₁ hinf₁ 1,
      mul_one] at hg₁_1
    have hsq1 : (M₁ : Matrix (Fin 2) (Fin 2) k) 0 0 ^ 2 = (φT g₁ : k) :=
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective hg₁_1
    rw [← hM₁,
      Matrix.ProjectiveSpecialLinearGroup.mk_mul_upperRightHom_mul_inv M₁ hinf₁ (φT g₂ : k),
      hsq1] at h1'
    simpa [Units.val_mul] using h1'.symm
  have hφT_inj : Function.Injective φT := by
    intro g₁ g₂ hEq
    have h1 : ((g₁⁻¹ * g₂ : T).val.val.val : PSL(2, k)) *
        Matrix.ProjectiveSpecialLinearGroup.upperRightHom 1 *
        ((g₁⁻¹ * g₂ : T).val.val.val : PSL(2, k))⁻¹ =
        Matrix.ProjectiveSpecialLinearGroup.upperRightHom 1 := by
      have hmul := hφT_mul g₁⁻¹ g₂
      have hinv : φT g₁⁻¹ = (φT g₁)⁻¹ := by
        have h1' := hφT_mul g₁ g₁⁻¹
        have hφ1 : φT 1 = 1 :=
          mul_left_cancel ((hφT_mul 1 1).symm.trans (by rw [one_mul, mul_one]))
        rw [mul_inv_cancel, hφ1] at h1'
        exact eq_inv_of_mul_eq_one_right h1'.symm
      rw [hφT (g₁⁻¹ * g₂), hmul, hinv, hEq, inv_mul_cancel]; rfl
    obtain ⟨c, hc⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_eq_upperRightHom_of_commute
      (one_ne_zero : (1 : k) ≠ 0) (mul_inv_eq_iff_eq_mul.mp h1)
    have hfix0 : Matrix.ProjectiveSpecialLinearGroup.upperRightHom c • ((0 : k) : OnePoint k) =
        ((0 : k) : OnePoint k) := by rw [← hc]; exact (g₁⁻¹ * g₂).property
    simp only [Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_coe, zero_add,
      OnePoint.coe_eq_coe] at hfix0
    have htriv : ((g₁⁻¹ * g₂ : T).val.val.val : PSL(2, k)) = 1 := by
      rw [hc, hfix0]; simp
    exact eq_of_inv_mul_eq_one (by
      rw [Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
      exact htriv)
  let φHom : T →* kˣ :=
    { toFun := φT
      map_one' := mul_left_cancel ((hφT_mul 1 1).symm.trans (by rw [one_mul, mul_one]))
      map_mul' := hφT_mul }
  obtain ⟨n, _, hn_card⟩ := FiniteField.card k p
  have hcard_k : Nat.card k = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hn_card]
  have hd_dvd_k : d ∣ p ^ (n : ℕ) - 1 := by
    have hcard_range : Nat.card φHom.range = d := by
      rw [← hT_card]
      have hφHom_inj : Function.Injective φHom := hφT_inj
      exact (Nat.card_congr (Equiv.ofBijective
        (fun x : T ↦ (⟨φHom x, MonoidHom.mem_range.mpr ⟨x, rfl⟩⟩ : φHom.range))
        ⟨fun _ _ h ↦ hφHom_inj (congrArg Subtype.val h),
         fun y ↦ by obtain ⟨x, hx⟩ :=
             MonoidHom.mem_range.mp y.property; exact ⟨x, Subtype.ext hx⟩⟩)).symm
    have hdvd := Subgroup.card_subgroup_dvd_card φHom.range
    rw [hcard_range, Nat.card_eq_fintype_card, Fintype.card_units, hn_card] at hdvd
    exact hdvd
  have hd_dvd_Q1 : d ∣ Q - 1 := by
    rcases hd_eq with h2d | h1d
    · exact ⟨2, by omega⟩
    · exact ⟨1, by omega⟩
  have hmn : m ∣ (n : ℕ) :=
    dvd_of_half_pow_sub_one_dvd hp3 hm_pos (by omega) hd_dvd_Q1 hd_dvd_k
  let k₀ : Subfield k := subfieldFixedByPow k p m hodd_Q
  have hk₀_card : Nat.card k₀ = Q :=
    natCard_subfieldFixedByPow p m (n : ℕ) hodd_Q hcard_k hm_pos hmn
  have hA_eq_k₀ : ∀ x : k, x ∈ A ↔ x ∈ k₀ := by
    let AK : AddSubgroup A := (A ⊓ k₀.toAddSubgroup).addSubgroupOf A
    have hAK_ge : d + 1 ≤ Nat.card AK := by
      let f : Option T → AK := fun
        | Option.none => ⟨⟨0, zero_mem A⟩, ⟨zero_mem A, zero_mem k₀⟩⟩
        | Option.some g => ⟨⟨(φT g : k), by
            change Matrix.ProjectiveSpecialLinearGroup.upperRightHom (φT g : k) ∈ Hbar₁
            rw [← hφT g]
            exact Hbar₁.mul_mem (Hbar₁.mul_mem g.val.val.property h1_mem_A)
                (Hbar₁.inv_mem g.val.val.property)⟩,
            ⟨by
              change Matrix.ProjectiveSpecialLinearGroup.upperRightHom (φT g : k) ∈ Hbar₁
              rw [← hφT g]
              exact Hbar₁.mul_mem (Hbar₁.mul_mem g.val.val.property h1_mem_A)
                  (Hbar₁.inv_mem g.val.val.property), by
              refine (mem_subfieldFixedByPow_iff p m hodd_Q).mpr ?_
              have hord : orderOf g ∣ d := by
                rw [← hT_card, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
              have hpow_d : (φHom g) ^ d = 1 := by
                rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp hord, map_one]
              obtain ⟨c, hc⟩ := hd_dvd_Q1
              have hpow_Q1 : (φT g) ^ (Q - 1) = 1 := by
                change (φHom g) ^ (Q - 1) = 1
                rw [hc, pow_mul, hpow_d, one_pow]
              have hQ1 : p ^ m = (Q - 1) + 1 := by
                have hQ_ge : 1 ≤ Q := Nat.one_le_pow m p hp.out.pos
                exact (Nat.sub_add_cancel hQ_ge).symm
              change (φT g : k) ^ (p ^ m) = (φT g : k)
              rw [hQ1, pow_succ, ← Units.val_pow_eq_pow_val, hpow_Q1, Units.val_one, one_mul]⟩⟩
      have hf_inj : Function.Injective f := by
        rintro (⟨⟩ | g₁) (⟨⟩ | g₂) h
        · rfl
        · exfalso
          exact (φT g₂).ne_zero (congrArg (fun x : AK ↦ x.val.val) h).symm
        · exfalso
          exact (φT g₁).ne_zero (congrArg (fun x : AK ↦ x.val.val) h)
        · congr 1
          exact hφT_inj (Units.ext (congrArg (fun x : AK ↦ x.val.val) h))
      have hle := Nat.card_le_card_of_injective f hf_inj
      rwa [Nat.card_eq_fintype_card (α := Option T), Fintype.card_option,
        ← Nat.card_eq_fintype_card, hT_card] at hle
    have hAK_dvd : Nat.card AK ∣ Q := by
      rw [← hA_card]
      exact AddSubgroup.card_addSubgroup_dvd_card AK
    have hAK_eq : Nat.card AK = Q := by
      obtain ⟨c, hc⟩ := hAK_dvd
      have hc1 : c = 1 := by
        by_contra hne
        have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hc; omega
        have hc2 : 2 ≤ c := by omega
        have : 2 * (d + 1) ≤ Q := by nlinarith
        omega
      rw [hc1, mul_one] at hc; exact hc.symm
    have hA_le_k₀ : A ≤ k₀.toAddSubgroup := by
      have htop : AK = ⊤ := AddSubgroup.eq_top_of_card_eq AK (by rw [hAK_eq, hA_card])
      intro x hxA
      have hmem : (⟨x, hxA⟩ : A) ∈ AK := by rw [htop]; trivial
      exact hmem.2
    have hA_eq_sub : A = k₀.toAddSubgroup :=
      AddSubgroup.eq_of_le_of_card_ge hA_le_k₀ (by rw [hA_card]; exact hk₀_card.le)
    intro x
    exact ⟨fun hx ↦ hA_le_k₀ hx, fun hx ↦ hA_eq_sub ▸ hx⟩
  exact ⟨k₀, hk₀_card, hA_eq_k₀, fun z hz ↦ (hA_eq_k₀ z).mp (horb₁_subset_A z hz)⟩

/-- **Parabolic subfield reconstruction**: given a proper subgroup `H < SL(2, k)` over a finite
field `k` of odd prime characteristic `p` whose projective image `Hbar ≤ PSL(2, k)` has order
`(Q + 1) * d * Q` (`Q = p ^ m`, `d ∈ {(Q - 1) / 2, Q - 1}`), two Sylow `p`-subgroups `P₁, P₂`
with distinct fixed points `x₁ ≠ x₂` in the same `Hbar`-orbit, and `|Stab_{Hbar}(x₁)| = d * Q`,
there exists `H' ≤ H` of index at most `60` conjugate in `GL(2, k)` into `SL(2, k₀)` for a
proper subfield `k₀ < k`. -/
theorem exists_subfield_conj_of_parabolic_params {k : Type*} [Field k] [Finite k]
    [DecidableEq k] [NeZero (2 : k)] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    {H : Subgroup SL(2, k)} (hH_ne : H ≠ ⊤)
    {P₁ P₂ : Sylow p (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))}
    {x₁ x₂ : OnePoint k} (hx_ne : x₂ ≠ x₁)
    (hx₁ : ∀ g ∈ (P₁ : Subgroup (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))),
      (g : PSL(2, k)) ≠ 1 →
      Matrix.ProjectiveSpecialLinearGroup.IsParabolic (g : PSL(2, k)) ∧
        Matrix.ProjectiveSpecialLinearGroup.parabolicFixedPoint (g : PSL(2, k)) = x₁)
    (hx₂ : ∀ g ∈ (P₂ : Subgroup (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))),
      (g : PSL(2, k)) ≠ 1 →
      Matrix.ProjectiveSpecialLinearGroup.IsParabolic (g : PSL(2, k)) ∧
        Matrix.ProjectiveSpecialLinearGroup.parabolicFixedPoint (g : PSL(2, k)) = x₂)
    {m d : ℕ} (hm_pos : 0 < m)
    (hQ_card : Nat.card P₁ = p ^ m) (hQ_card2 : Nat.card P₂ = p ^ m)
    (hd_pos : 0 < d) (hd_eq : 2 * d = p ^ m - 1 ∨ d = p ^ m - 1)
    (hHbar_card : Nat.card (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))) =
      (p ^ m + 1) * d * p ^ m)
    (hN_card : Nat.card (MulAction.stabilizer
      (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))) x₁) = d * p ^ m)
    (hpar_pts : Nat.card (MulAction.orbit
      (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))) x₁) = p ^ m + 1)
    (hx₂_orb : x₂ ∈ MulAction.orbit
      (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))) x₁) :
    ∃ (H' : Subgroup SL(2, k)), H' ≤ H ∧ H'.relIndex H ≤ 60 ∧
      ∃ (k₀ : Subfield k) (P : GL (Fin 2) k), k₀ ≠ ⊤ ∧
        ∀ h ∈ H', ∀ i j : Fin 2, (conjGL P h : Matrix (Fin 2) (Fin 2) k) i j ∈ k₀ := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  set Q := p ^ m
  have hp_ne2 : p ≠ 2 := fun h ↦
    NeZero.ne (2 : k) (by simpa [h] using CharP.cast_eq_zero k p)
  have hodd_p : Odd p := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left hp_ne2)
  let π := QuotientGroup.mk' (Subgroup.center SL(2, k))
  obtain ⟨τSL, a₀, D, _, hτ_0, hτ_inf, hD_inf, hD_zero, _, hD_l, h1_mem_A, hA_card⟩ :=
    exists_parabolic_conj_A_card p hx_ne hx₁ hm_pos hQ_card hd_eq hHbar_card
  obtain ⟨k₀, hk₀_card, hA_eq_k₀, horb₁_k₀⟩ :=
    exists_parabolic_subfield_k₀ p hm_pos hd_pos hd_eq hN_card hpar_pts hx₂_orb τSL D
      hτ_0 hτ_inf hD_inf hD_zero h1_mem_A hA_card
  let τ : PSL(2, k) := (τSL : PSL(2, k))
  let P_tot : GL (Fin 2) k := D * toGL τSL⁻¹
  let H₁ : Subgroup SL(2, k) := H.map (conjGL P_tot).toMonoidHom
  let Hbar₁ : Subgroup PSL(2, k) := H₁.map π
  let e_psl := conjPslEquiv τSL D
  have hHbar₁_eq : Hbar₁ = (H.map π).map e_psl.toMonoidHom := conj_Hbar_eq H τSL D
  let B : AddSubgroup k :=
    { carrier := { b : k | (transvection (one_ne_zero' (Fin 2)) b : PSL(2, k)) ∈ Hbar₁ }
      zero_mem' := by simp [transvection_coeff_zero]
      add_mem' := by
        intro a b ha hb
        change (transvection (one_ne_zero' (Fin 2)) (a + b) : PSL(2, k)) ∈ Hbar₁
        rw [transvection_add, QuotientGroup.mk_mul]
        exact Hbar₁.mul_mem ha hb
      neg_mem' := by
        intro a ha
        change (transvection (one_ne_zero' (Fin 2)) (-a) : PSL(2, k)) ∈ Hbar₁
        rw [← transvection_inv, QuotientGroup.mk_inv]
        exact Hbar₁.inv_mem ha }
  have hB_le_k₀ : ∀ b ∈ B, b ∈ k₀ := by
    intro b hbB
    by_cases hb0 : b = 0
    · subst hb0; exact zero_mem k₀
    · have hmem_orb : ((b⁻¹ : k) : OnePoint k) ∈ MulAction.orbit Hbar₁ (∞ : OnePoint k) := by
        have hact : (⟨(transvection (one_ne_zero' (Fin 2)) b : PSL(2, k)), hbB⟩ : Hbar₁) •
            (∞ : OnePoint k) = ((b⁻¹ : k) : OnePoint k) := by
          change (transvection (one_ne_zero' (Fin 2)) b : PSL(2, k)) • (∞ : OnePoint k) = _
          rw [Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff]
          simp [transvection_coe, hb0]
        rw [← hact]
        exact MulAction.mem_orbit _ _
      have hbinv_k₀ : b⁻¹ ∈ k₀ := horb₁_k₀ b⁻¹ hmem_orb
      simpa using k₀.inv_mem hbinv_k₀
  have hB_ge_Q : Q ≤ Nat.card B := by
    have hP₂_to_B : ∀ g : P₂, ∃ b : k, e_psl g.val.val =
        (transvection (one_ne_zero' (Fin 2)) b : PSL(2, k)) := by
      intro g
      by_cases hg1 : (g.val.val : PSL(2, k)) = 1
      · refine ⟨0, ?_⟩; rw [hg1, map_one]; simp [transvection_coeff_zero]
      · have hp₂ := hx₂ g.val g.property hg1
        let w₁ : SL(2, k) := ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0, by rw [Matrix.det_fin_two]; norm_num⟩
        have hw₁_smul : (w₁ : PSL(2, k)) • (∞ : OnePoint k) = ((0 : k) : OnePoint k) := by
          rw [Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff]
          simp [w₁]
        have hfix0 : (τ⁻¹ * g.val.val * τ) • ((0 : k) : OnePoint k) = ((0 : k) : OnePoint k) := by
          have hτ0' : τ • ((0 : k) : OnePoint k) = x₂ := hτ_0
          rw [mul_smul, mul_smul, hτ0', ← hp₂.2, hp₂.1.smul_parabolicFixedPoint, hp₂.2,
            ← hτ0', inv_smul_smul]
        have hconj_inf : ((w₁ : PSL(2, k))⁻¹ * (τ⁻¹ * g.val.val * τ) * (w₁ : PSL(2, k))) •
            (∞ : OnePoint k) = ∞ := by
          rw [mul_smul, mul_smul, hw₁_smul, hfix0, ← hw₁_smul, inv_smul_smul]
        have hconj_par : Matrix.ProjectiveSpecialLinearGroup.IsParabolic
            ((w₁ : PSL(2, k))⁻¹ * (τ⁻¹ * g.val.val * τ) * (w₁ : PSL(2, k))) :=
          (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff' (w₁ : PSL(2, k)) _).mpr
            ((Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff' τ g.val.val).mpr hp₂.1)
        obtain ⟨c, _, hc⟩ :=
          (Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_eq_upperRightHom
            hconj_inf).mp hconj_par
        have hτg_eq : τ⁻¹ * g.val.val * τ =
            (transvection (one_ne_zero' (Fin 2)) (-c) : PSL(2, k)) := by
          have h1 : τ⁻¹ * g.val.val * τ =
              (w₁ : PSL(2, k)) * Matrix.ProjectiveSpecialLinearGroup.upperRightHom c *
                (w₁ : PSL(2, k))⁻¹ := by rw [← hc]; group
          rw [h1, Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply,
            ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
          congr 1; apply Subtype.ext
          have hw₁_inv : ((w₁⁻¹ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) =
              Matrix.of fun i j : Fin 2 ↦ match i, j with
                | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0 := by
            rw [coe_inv, Matrix.adjugate_fin_two]
            ext i j; fin_cases i <;> fin_cases j <;> simp [w₁]
          ext i j
          rw [coe_mul, coe_mul, hw₁_inv]
          fin_cases i <;> fin_cases j <;>
            simp [w₁, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]
        refine ⟨a₀ * (-c), ?_⟩
        simp only [e_psl, MulEquiv.trans_apply, MulAut.conj_apply, inv_inv]
        rw [hτg_eq, hD_l]
    choose bFun hbFun using hP₂_to_B
    let fB : P₂ → B := fun g ↦ ⟨bFun g, by
      change (transvection (one_ne_zero' (Fin 2)) (bFun g) : PSL(2, k)) ∈ Hbar₁
      rw [← hbFun g, hHbar₁_eq]; exact Subgroup.mem_map_of_mem _ g.val.property⟩
    have hfB_inj : Function.Injective fB := fun x y hxy ↦ by
      have hbeq : bFun x = bFun y := congrArg Subtype.val hxy
      have h1 : e_psl x.val.val = e_psl y.val.val := by
        rw [hbFun x, hbFun y, hbeq]
      exact Subtype.ext (Subtype.ext (e_psl.injective h1))
    rw [← hQ_card2]
    exact Nat.card_le_card_of_injective fB hfB_inj
  have hB_eq_k₀ : ∀ x : k, x ∈ B ↔ x ∈ k₀ := by
    have hk₀_add : Nat.card k₀.toAddSubgroup = Q := hk₀_card
    have hB_eq_sub : B = k₀.toAddSubgroup :=
      AddSubgroup.eq_of_le_of_card_ge hB_le_k₀ (by rw [hk₀_add]; exact hB_ge_Q)
    intro x
    exact ⟨fun hx ↦ hB_le_k₀ x hx, fun hx ↦ hB_eq_sub ▸ hx⟩
  -- Step 6: Lift transvections over `k₀` into `H₁ ≤ SL(2, k)`, proving `[H₁ : SL(2, k₀)] ≤ 2`.
  have htrans_mem : ∀ {i j : Fin 2} (hij : i ≠ j) {x : k},
      (transvection hij x : PSL(2, k)) ∈ Hbar₁ → transvection hij x ∈ H₁ := by
    intro i j hij x hx
    obtain ⟨M, hMH₁, hMmk⟩ := Subgroup.mem_map.mp hx
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq, mem_center_iff_eq_one_or_eq_neg_one] at hMmk
    rcases hMmk with h1 | hneg
    · have hEq : transvection hij x = M := (inv_mul_eq_one.mp h1).symm
      rwa [hEq]
    · have hEq : M = -transvection hij x := by
        have := congrArg (M * ·) hneg
        have hM_eq : transvection hij x = -M := by simpa [mul_assoc] using this
        rw [hM_eq, neg_neg]
      have hu_pow : (transvection hij x) ^ p = 1 := by
        have hpow : ∀ t : ℕ, (transvection hij x) ^ t = transvection hij ((t : k) * x) := by
          intro t; induction t with
          | zero => simp [transvection_coeff_zero]
          | succ t ih => rw [pow_succ, ih, ← transvection_add]; congr 1; push_cast; ring
        rw [hpow p, CharP.cast_eq_zero k p, zero_mul, transvection_coeff_zero]
      have hneg1_mem : (-1 : SL(2, k)) ∈ H₁ := by
        have hMp : M ^ p = -1 := by
          rw [hEq, hodd_p.neg_pow, hu_pow]
        rw [← hMp]; exact H₁.pow_mem hMH₁ p
      have : transvection hij x = (-1 : SL(2, k)) * M := by rw [hEq]; simp
      rw [this]; exact H₁.mul_mem hneg1_mem hMH₁
  let K_SL : Subgroup SL(2, k) := (map k₀.subtype).range
  have hK_SL_le : K_SL ≤ H₁ := by
    rintro _ ⟨M, rfl⟩
    induction M using Matrix.SL2.transvection_induction with
    | htransvec i j hij t =>
      have hmap_t : map k₀.subtype (transvection hij t) = transvection hij (t : k) := by
        apply Subtype.ext; ext a b
        simp only [map_apply_coe, Matrix.map_apply, transvection_coe,
          Matrix.add_apply, map_add, Matrix.one_apply, Matrix.single_apply]
        split_ifs <;> simp
      rw [hmap_t]
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · have hm : (transvection (zero_ne_one' (Fin 2)) (t : k) : PSL(2, k)) ∈ Hbar₁ := by
          rw [← Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply]
          exact (hA_eq_k₀ t.val).mpr t.property
        exact htrans_mem hij hm
      · have hm : (transvection (one_ne_zero' (Fin 2)) (t : k) : PSL(2, k)) ∈ Hbar₁ :=
          (hB_eq_k₀ t.val).mpr t.property
        exact htrans_mem hij hm
      · exact (hij rfl).elim
    | hmul g₁ g₂ ih₁ ih₂ => rw [map_mul]; exact H₁.mul_mem ih₁ ih₂
  have hk₀_ne_top : k₀ ≠ ⊤ := by
    intro htop
    have hK_top : K_SL = ⊤ := by
      refine eq_top_iff.mpr fun M _ ↦ ?_
      let M₀ : SL(2, k₀) :=
        ⟨Matrix.of fun i j ↦ ⟨(M : Matrix (Fin 2) (Fin 2) k) i j, by rw [htop]; trivial⟩, by
          apply Subtype.ext
          have := M.det_coe
          rw [Matrix.det_fin_two] at this ⊢
          simpa using this⟩
      refine ⟨M₀, ?_⟩
      apply Subtype.ext; ext i j
      change ((map k₀.subtype M₀ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) i j =
        (M : Matrix (Fin 2) (Fin 2) k) i j
      rw [map_apply_coe, Matrix.map_apply]
      simp [M₀]
    have hH₁_top : H₁ = ⊤ := eq_top_iff.mpr (hK_top ▸ hK_SL_le)
    apply hH_ne
    refine eq_top_iff.mpr fun g _ ↦ ?_
    have hmem : conjGL P_tot g ∈ H₁ := by rw [hH₁_top]; trivial
    obtain ⟨h, hh, hgh⟩ := Subgroup.mem_map.mp hmem
    rwa [← (conjGL P_tot).injective hgh]
  have hK_card : Nat.card K_SL = Q * (Q ^ 2 - 1) := by
    have hinj : Function.Injective (map k₀.subtype : SL(2, k₀) → SL(2, k)) :=
      map_injective k₀.subtype_injective
    have heq : Nat.card K_SL = Nat.card SL(2, k₀) :=
      (Nat.card_congr (Equiv.ofBijective
        (fun x : SL(2, k₀) ↦ (⟨map k₀.subtype x, ⟨x, rfl⟩⟩ : K_SL))
        ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩)).symm
    rw [heq, natCard_fin_two, hk₀_card]
  have hH₁_card_le : Nat.card H₁ ≤ 2 * (Q * (Q ^ 2 - 1)) := by
    have hbar_le : Nat.card Hbar₁ ≤ Q * (Q ^ 2 - 1) := by
      have hcard_Hbar₁ : Nat.card Hbar₁ = (Q + 1) * d * Q := by
        rw [hHbar₁_eq, ← hHbar_card]
        exact (Nat.card_congr (Equiv.ofBijective
          (fun x : H.map π ↦ (⟨e_psl x.val, Subgroup.mem_map_of_mem _ x.property⟩ :
            (H.map π).map e_psl.toMonoidHom))
          ⟨fun _ _ h ↦ Subtype.ext (e_psl.injective (congrArg Subtype.val h)),
           fun ⟨_, x, hx, h⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext h⟩⟩)).symm
      rw [hcard_Hbar₁]
      have hQ_ge : 1 ≤ Q := Nat.one_le_pow m p hp.out.pos
      have hQ2_ge : 1 ≤ Q ^ 2 := Nat.one_le_pow 2 Q hQ_ge
      have hQ1 : Q ^ 2 - 1 = (Q + 1) * (Q - 1) := by
        zify [hQ_ge, hQ2_ge]; ring
      rw [hQ1]
      have hd_le : d ≤ Q - 1 := by omega
      calc (Q + 1) * d * Q ≤ (Q + 1) * (Q - 1) * Q := by gcongr
        _ = Q * ((Q + 1) * (Q - 1)) := by ring
    have hker_rel : (π.ker).relIndex H₁ = Nat.card Hbar₁ := Subgroup.relIndex_ker (K := H₁) π
    have hmul := Subgroup.relIndex_mul_card (H := π.ker) (K := H₁)
    rw [hker_rel] at hmul
    have hinf_le : Nat.card ((π.ker ⊓ H₁ : Subgroup SL(2, k))) ≤ 2 := by
      have hle_cent : (π.ker ⊓ H₁ : Subgroup SL(2, k)) ≤ Subgroup.center SL(2, k) := by
        intro x hx; exact (QuotientGroup.ker_mk' _).le hx.1
      calc Nat.card ((π.ker ⊓ H₁ : Subgroup SL(2, k)))
          ≤ Nat.card (Subgroup.center SL(2, k)) :=
            Nat.card_le_card_of_injective (Subgroup.inclusion hle_cent)
              (Subgroup.inclusion_injective _)
        _ ≤ 2 := card_center_le_two
    calc Nat.card H₁
        = Nat.card Hbar₁ * Nat.card (π.ker ⊓ H₁ : Subgroup SL(2, k)) := hmul.symm
      _ ≤ (Q * (Q ^ 2 - 1)) * 2 := Nat.mul_le_mul hbar_le hinf_le
      _ = 2 * (Q * (Q ^ 2 - 1)) := Nat.mul_comm _ _
  have hrel_le : K_SL.relIndex H₁ ≤ 2 := by
    have hmul := Subgroup.relIndex_mul_card (H := K_SL) (K := H₁)
    rw [inf_eq_left.mpr hK_SL_le, hK_card] at hmul
    have hQ_ge2 : 2 ≤ Q := le_trans hp.out.two_le (Nat.le_self_pow hm_pos.ne' p)
    have hQ2_pos : 0 < Q ^ 2 - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide) (by omega))
    have hpos : 0 < Q * (Q ^ 2 - 1) := Nat.mul_pos (by omega) hQ2_pos
    exact Nat.le_of_mul_le_mul_right (hmul.symm ▸ hH₁_card_le) hpos
  let H' : Subgroup SL(2, k) := K_SL.comap (conjGL P_tot).toMonoidHom
  refine ⟨H', ?_, ?_, k₀, P_tot, hk₀_ne_top, ?_⟩
  · intro x hx
    have hxH₁ : conjGL P_tot x ∈ H₁ := hK_SL_le hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hxH₁
    rwa [← (conjGL P_tot).injective hyx]
  · have hidx_eq : H'.relIndex H = K_SL.relIndex H₁ := by
      have hmap_H' : H'.map (conjGL P_tot).toMonoidHom = K_SL := by
        ext y
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, H', Subgroup.mem_comap]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx,
          fun hy ↦ ⟨(conjGL P_tot).symm y,
            by simpa only [MulEquiv.apply_symm_apply], MulEquiv.apply_symm_apply _ _⟩⟩
      rw [← hmap_H', Subgroup.relIndex_map_map_of_injective _ _ (conjGL P_tot).injective]
    omega
  · intro h hh i j
    obtain ⟨M₀, hM₀⟩ := hh
    have hM₀' : (conjGL P_tot) h = map k₀.subtype M₀ := hM₀.symm
    rw [hM₀']
    simp [map_apply_coe]

end ParabolicSubfield

end Matrix.SpecialLinearGroup
