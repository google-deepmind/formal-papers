/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SpecialLinearTwo.BorelSubgroups
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import PaperLib.GroupTheory.SpecialLinearTwo.Automorphisms
import PaperLib.GroupTheory.SpecialLinearTwo.Burnside
import PaperLib.GroupTheory.SpecialLinearTwo.ParabolicSubfield
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.CharP.Two

/-!
# Uniform Parabolic Subfield Recognition (`PSL(2, p ^ m)` and `PGL(2, p ^ m)`)

This module establishes the characteristic-uniform subfield recognition theorem for subgroups of
`PSL(2, k)` over a finite field `k` of cardinality `p ^ s` and arbitrary prime characteristic `p`
(both `p = 2` and odd `p`):

Given a subgroup `H ≤ PSL(2, k)` of order `(p ^ m + 1) * d₀ * p ^ m` (`0 < m`, `0 < d₀`, and
`2 * d₀ = p ^ m - 1` or `d₀ = p ^ m - 1`) admitting two Sylow `p`-subgroups `P₁, P₂` of order
`p ^ m` fixing distinct points `x₁ ≠ x₂ ∈ OnePoint k` in the same `H`-orbit of cardinality
`p ^ m + 1`, with `|Stab_H(x₁)| = d₀ * p ^ m`, there exists a subfield `k₀ ≤ k` of cardinality
`p ^ m` with `m ∣ s` such that either:
* `H ≃* PSL(2, k₀)` (always when `p = 2`, or when `p > 2` and `2 * d₀ = p ^ m - 1`), or
* `2 < p ∧ m ≠ s ∧ H ≃* PGL(2, k₀)` (when `p > 2` and `d₀ = p ^ m - 1`).

## Main declarations

* `Matrix.ProjectiveSpecialLinearGroup.exists_subfield_psl_or_pgl_of_parabolic_params`.

## References

* Barbara Maenhaut, Jeremy Mitchell, Anna Puskas, *An Infinite Family of Connected
  1-Factorisations of Complete 3-Uniform Hypergraphs*, arXiv:2307.13196 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped MatrixGroups
open OnePoint

private noncomputable def mulEquivRangeOfInjective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) : A ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

namespace Matrix.ProjectiveSpecialLinearGroup

section SubfieldRecognition

private lemma inv_conj_pow {G : Type*} [Group G] (g x : G) (n : ℕ) :
    (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ]; group

private lemma nat_gcd_two_pred_prime {p : ℕ} [hp : Fact p.Prime] :
    (p = 2 ∧ Nat.gcd 2 (p - 1) = 1) ∨ (p ≠ 2 ∧ 3 ≤ p ∧ Odd p ∧ Nat.gcd 2 (p - 1) = 2) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact Or.inl ⟨rfl, by decide⟩
  · have hodd : Odd p := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left hp2)
    have ⟨r, hr⟩ := hodd
    have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
    exact Or.inr ⟨hp2, hp3, hodd, Nat.gcd_eq_left ⟨r, by omega⟩⟩

private lemma dvd_exp_of_half_pow_sub_one_dvd {p m s d₀ : ℕ} [hp : Fact p.Prime]
    (hm : 0 < m) (hd_ge : p ^ m - 1 ≤ 2 * d₀) (hd_m : d₀ ∣ p ^ m - 1) (hd_s : d₀ ∣ p ^ s - 1) :
    m ∣ s := by
  rcases nat_gcd_two_pred_prime (p := p) with ⟨rfl, _⟩ | ⟨_, hp3, _, _⟩
  · obtain ⟨c, hc⟩ := hd_m
    have h2m_odd : Odd (2 ^ m - 1) := by
      obtain ⟨k, hk⟩ : Even (2 ^ m) :=
        ⟨2 ^ (m - 1), by
          have : m = m - 1 + 1 := by omega
          nth_rw 1 [this]; rw [pow_succ, mul_two]⟩
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 zero_lt_two
      exact ⟨k - 1, by omega⟩
    have hc_odd : Odd c := by
      rcases Nat.even_or_odd c with ⟨u, hu⟩ | hodd
      · exfalso
        have hev : Even (2 ^ m - 1) := ⟨d₀ * u, by rw [hc, hu]; ring⟩
        exact (Nat.not_odd_iff_even.mpr hev) h2m_odd
      · exact hodd
    have hc1 : c = 1 := by
      have hc_le : c ≤ 2 := by
        have hd_pos : 0 < d₀ := by
          by_contra h0; have : d₀ = 0 := by omega
          rw [this, zero_mul] at hc
          have : 1 < 2 ^ m := one_lt_pow₀ (one_lt_two : 1 < (2 : ℕ)) hm.ne'
          omega
        nlinarith
      obtain ⟨u, hu⟩ := hc_odd; omega
    have hd_eq : d₀ = 2 ^ m - 1 := by rw [hc, hc1, mul_one]
    rw [hd_eq] at hd_s
    set r := s % m
    set q := s / m
    have hdiv : s = m * q + r := (Nat.div_add_mod s m).symm
    have hr_lt : r < m := Nat.mod_lt s hm
    have hpow_mod : ∀ t : ℕ, 2 ^ m - 1 ∣ 2 ^ (m * t) - 1 := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 : 1 ≤ 2 ^ (m * t) := Nat.one_le_pow _ 2 zero_lt_two
        have hpm1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ 2 zero_lt_two
        have h12 : 1 ≤ 2 ^ (m * t) * 2 ^ m := Nat.mul_pos h1 hpm1
        have hsplit : 2 ^ (m * (t + 1)) - 1 = 2 ^ (m * t) * (2 ^ m - 1) + (2 ^ (m * t) - 1) := by
          rw [Nat.mul_add, Nat.mul_one, pow_add]; zify [h1, hpm1, h12]; ring
        rw [hsplit]; exact dvd_add (dvd_mul_left _ _) ih
    have hdvd_r : 2 ^ m - 1 ∣ 2 ^ r - 1 := by
      have hmq1 : 1 ≤ 2 ^ (m * q) := Nat.one_le_pow _ 2 zero_lt_two
      have hr1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ 2 zero_lt_two
      have h12 : 1 ≤ 2 ^ (m * q) * 2 ^ r := Nat.mul_pos hmq1 hr1
      have hsplit : 2 ^ s - 1 = 2 ^ r * (2 ^ (m * q) - 1) + (2 ^ r - 1) := by
        rw [hdiv, pow_add]; zify [hr1, hmq1, h12]; ring
      rw [hsplit] at hd_s
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (hpow_mod q) _)).mp hd_s
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hpos_r : 0 < 2 ^ r - 1 := by
        have := one_lt_pow₀ (one_lt_two : 1 < (2 : ℕ)) hr_ne; omega
      have hle := Nat.le_of_dvd hpos_r hdvd_r
      have hlt : 2 ^ r < 2 ^ m := Nat.pow_lt_pow_right one_lt_two hr_lt
      omega
    exact Nat.dvd_of_mod_eq_zero hr0
  · exact Matrix.SpecialLinearGroup.dvd_of_half_pow_sub_one_dvd hp3 hm hd_ge hd_m hd_s

private def subfieldFixedByPowAny (k : Type*) [Field k] (p m : ℕ) [hp : Fact p.Prime]
    [CharP k p] : Subfield k where
  carrier := { x : k | x ^ (p ^ m) = x }
  zero_mem' := zero_pow (pow_ne_zero m hp.out.ne_zero)
  one_mem' := one_pow _
  add_mem' {a b} ha hb := by
    change a ^ (p ^ m) = a at ha
    change b ^ (p ^ m) = b at hb
    change (a + b) ^ (p ^ m) = a + b
    rw [add_pow_char_pow, ha, hb]
  neg_mem' {a} ha := by
    change a ^ (p ^ m) = a at ha
    change (-a) ^ (p ^ m) = -a
    rcases nat_gcd_two_pred_prime (p := p) with ⟨rfl, _⟩ | ⟨_, _, hodd, _⟩
    · rw [CharTwo.neg_eq]; exact ha
    · rw [(Odd.pow hodd (n := m)).neg_pow, ha]
  mul_mem' {a b} ha hb := by
    change a ^ (p ^ m) = a at ha
    change b ^ (p ^ m) = b at hb
    change (a * b) ^ (p ^ m) = a * b
    rw [mul_pow, ha, hb]
  inv_mem' {a} ha := by
    change a ^ (p ^ m) = a at ha
    change (a⁻¹) ^ (p ^ m) = a⁻¹
    rw [inv_pow, ha]

private lemma natCard_subfieldFixedByPowAny {k : Type*} [Field k] [Finite k] (p m s : ℕ)
    [hp : Fact p.Prime] [CharP k p] (hcard : Nat.card k = p ^ s) (hm : 0 < m) (hms : m ∣ s) :
    Nat.card (subfieldFixedByPowAny k p m) = p ^ m := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  set Q := p ^ m
  have hQ_gt1 : 1 < Q := one_lt_pow₀ hp.out.one_lt hm.ne'
  have hle : Nat.card (subfieldFixedByPowAny k p m) ≤ Q := by
    let P : Polynomial k := Polynomial.X ^ Q - Polynomial.X
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      have hdeg := congrArg (fun f : Polynomial k ↦ f.coeff Q) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_X,
        Polynomial.coeff_zero, hQ_gt1.ne', ↓reduceIte, sub_zero] at hdeg
      exact one_ne_zero hdeg
    have hP_deg : P.natDegree ≤ Q := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X, max_le_iff, le_refl, true_and]
      omega
    have hsub : (Finset.univ.filter fun x : k ↦ x ^ Q = x) ⊆ P.roots.toFinset := fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]; simp [P, hx.2]
    have hcard_eq : Nat.card (subfieldFixedByPowAny k p m) =
        (Finset.univ.filter fun x : k ↦ x ^ Q = x).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    rw [hcard_eq]
    calc (Finset.univ.filter fun x : k ↦ x ^ Q = x).card
        ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ Q := hP_deg
  have hge : Q ≤ Nat.card (subfieldFixedByPowAny k p m) := by
    obtain ⟨t, rfl⟩ := hms
    have hpow_dvd : ∀ r : ℕ, Q - 1 ∣ p ^ (m * r) - 1 := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        have h1 : 1 ≤ p ^ (m * r) := Nat.one_le_pow _ p hp.out.pos
        have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow _ p hp.out.pos
        have h12 : 1 ≤ p ^ (m * r) * p ^ m := Nat.mul_pos h1 hpm1
        have hsplit : p ^ (m * (r + 1)) - 1 = p ^ (m * r) * (Q - 1) + (p ^ (m * r) - 1) := by
          rw [Nat.mul_add, Nat.mul_one, pow_add]; dsimp only [Q]; zify [h1, hpm1, h12]; ring
        rw [hsplit]; exact dvd_add (dvd_mul_left _ _) ih
    have hdvd : Q - 1 ∣ Fintype.card kˣ := by
      rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hcard]; exact hpow_dvd t
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
    have hord_g : orderOf g = Fintype.card kˣ := by
      rw [← Nat.card_eq_fintype_card]; exact orderOf_eq_card_of_forall_mem_zpowers hg
    obtain ⟨c, hc⟩ := hdvd
    let u : kˣ := g ^ c
    have hord_u : orderOf u = Q - 1 := by
      rw [orderOf_pow, hord_g, hc, Nat.gcd_eq_right (dvd_mul_left c (Q - 1))]
      have hc_pos : 0 < c := by
        by_contra h0; have : c = 0 := by omega
        rw [this, mul_zero] at hc; exact Fintype.card_ne_zero hc
      exact Nat.mul_div_cancel _ hc_pos
    let H : Subgroup kˣ := Subgroup.zpowers u
    have hcard_H : Nat.card H = Q - 1 := by rw [Nat.card_zpowers, hord_u]
    let f : Option H → subfieldFixedByPowAny k p m
      | Option.none => ⟨0, zero_mem _⟩
      | Option.some x => ⟨(x.val : k), by
          change ((x.val : kˣ) : k) ^ Q = (x.val : k)
          have hpow1 : x.val ^ (Q - 1) = 1 := by
            have hx_ord : orderOf x.val ∣ Q - 1 := by
              rw [← hcard_H, Nat.card_eq_fintype_card]
              simpa [Subgroup.orderOf_coe] using (orderOf_dvd_card (x := x))
            exact orderOf_dvd_iff_pow_eq_one.mp hx_ord
          have hQ1 : Q = (Q - 1) + 1 := by omega
          rw [hQ1, pow_succ, ← Units.val_pow_eq_pow_val, hpow1, Units.val_one, one_mul]⟩
    have hf_inj : Function.Injective f := by
      rintro (⟨⟩ | x) (⟨⟩ | y) h
      · rfl
      · exact (y.val.ne_zero (congrArg Subtype.val h).symm).elim
      · exact (x.val.ne_zero (congrArg Subtype.val h)).elim
      · congr 1; apply Subtype.ext; apply Units.ext; exact congrArg Subtype.val h
    have hle_opt := Nat.card_le_card_of_injective f hf_inj
    have hopt : Nat.card (Option H) = Q := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, hcard_H]
      omega
    omega
  exact le_antisymm hle hge

private lemma diag_upper_conj_upperRight {k : Type*} [Field k] {A : SL(2, k)}
    (h10 : (A : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) (x : k) :
    (A : PSL(2, k)) * upperRightHom x * (A : PSL(2, k))⁻¹ =
      upperRightHom ((A : Matrix (Fin 2) (Fin 2) k) 0 0 ^ 2 * x) := by
  rw [upperRightHom_apply, upperRightHom_apply,
    ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  have hdet := A.det_coe
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, h10]; norm_num)
  · exact hdet
  · ring
  · linear_combination hdet

private def upperTransAddSubgroup {k : Type*} [Field k] (H : Subgroup PSL(2, k)) :
    AddSubgroup k where
  carrier := { a : k | upperRightHom a ∈ H }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change upperRightHom (a + b) ∈ H
    rw [AddChar.map_add_eq_mul]; exact H.mul_mem ha hb
  neg_mem' {a} ha := by
    change upperRightHom (-a) ∈ H
    rw [AddChar.map_neg_eq_inv]; exact H.inv_mem ha

private def lowerTransAddSubgroup {k : Type*} [Field k] (H : Subgroup PSL(2, k)) :
    AddSubgroup k where
  carrier := { b : k | (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) b :
    PSL(2, k)) ∈ H }
  zero_mem' := by simp [Matrix.SpecialLinearGroup.transvection_coeff_zero]
  add_mem' {a b} ha hb := by
    change (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) (a + b) :
      PSL(2, k)) ∈ H
    rw [Matrix.SpecialLinearGroup.transvection_add, QuotientGroup.mk_mul]
    exact H.mul_mem ha hb
  neg_mem' {a} ha := by
    change (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) (-a) : PSL(2, k)) ∈ H
    rw [← Matrix.SpecialLinearGroup.transvection_inv, QuotientGroup.mk_inv]
    exact H.inv_mem ha

private abbrev conjPslEquiv {k : Type*} [Field k] (τSL : SL(2, k))
    (D : GL (Fin 2) k) : PSL(2, k) ≃* PSL(2, k) :=
  (MulAut.conj (τSL : PSL(2, k))⁻¹).trans (conjGL D)

private lemma conjPslEquiv_smul_eq {k : Type*} [Field k] [DecidableEq k]
    (τSL : SL(2, k)) (D : GL (Fin 2) k) (g : PSL(2, k)) (y : OnePoint k) :
    conjPslEquiv τSL D g • (D • ((τSL : PSL(2, k))⁻¹ • y)) =
      D • ((τSL : PSL(2, k))⁻¹ • (g • y)) := by
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
  have h1 : conjPslEquiv τSL D (M : PSL(2, k)) =
      (Matrix.SpecialLinearGroup.conjGL D (τSL⁻¹ * M * τSL) : PSL(2, k)) := by
    simp [conjPslEquiv, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [h1, OnePoint.pslMk_smul]
  have hGL : Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.conjGL D (τSL⁻¹ * M * τSL)) =
      D * (Matrix.SpecialLinearGroup.toGL τSL)⁻¹ * Matrix.SpecialLinearGroup.toGL M *
        Matrix.SpecialLinearGroup.toGL τSL * D⁻¹ := by
    have hconj : Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.conjGL D (τSL⁻¹ * M * τSL)) =
        D * Matrix.SpecialLinearGroup.toGL (τSL⁻¹ * M * τSL) * D⁻¹ := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul]
      exact Matrix.SpecialLinearGroup.coe_conjGL D (τSL⁻¹ * M * τSL)
    rw [hconj, map_mul, map_mul, map_inv]; simp only [mul_assoc]
  rw [hGL]
  have hτinv : (τSL : PSL(2, k))⁻¹ = ((τSL⁻¹ : SL(2, k)) : PSL(2, k)) := by
    simp [QuotientGroup.mk_inv]
  rw [hτinv, OnePoint.pslMk_smul, OnePoint.pslMk_smul, map_inv]
  simp only [mul_smul, smul_inv_smul, inv_smul_smul, OnePoint.pslMk_smul]

private lemma exists_conj_upperTrans_card {k : Type*} [Field k] [Finite k] [DecidableEq k]
    (p s : ℕ) [hp : Fact p.Prime] [CharP k p] (hcard : Nat.card k = p ^ s)
    {H : Subgroup PSL(2, k)} {P₁ : Sylow p H} {x₁ x₂ : OnePoint k} (hx_ne : x₂ ≠ x₁)
    (hx₁ : ∀ g ∈ (P₁ : Subgroup H), (g : PSL(2, k)) ≠ 1 →
      (g : PSL(2, k)) ^ p = 1 ∧ (g : PSL(2, k)) • x₁ = x₁)
    {m d₀ : ℕ} (hm : 0 < m) (hd₀_eq : 2 * d₀ = p ^ m - 1 ∨ d₀ = p ^ m - 1)
    (hQ₁ : Nat.card P₁ = p ^ m) (hH_card : Nat.card H = (p ^ m + 1) * d₀ * p ^ m) :
    ∃ (τSL : SL(2, k)) (a₀ : k) (D : GL (Fin 2) k),
      (τSL : PSL(2, k)) • ((0 : k) : OnePoint k) = x₂ ∧
      (τSL : PSL(2, k)) • (∞ : OnePoint k) = x₁ ∧
      D • (∞ : OnePoint k) = ∞ ∧ D • ((0 : k) : OnePoint k) = ((0 : k) : OnePoint k) ∧
      (∀ y : k, conjGL D
          (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) y : PSL(2, k)) =
        (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) (a₀ * y) : PSL(2, k))) ∧
      (1 : k) ∈ upperTransAddSubgroup (H.map (conjPslEquiv τSL D).toMonoidHom) ∧
      Nat.card (upperTransAddSubgroup (H.map (conjPslEquiv τSL D).toMonoidHom)) = p ^ m := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let _ : Fintype H := Fintype.ofFinite H
  set Q := p ^ m
  obtain ⟨τGL, hτdet, hτ0, hτinf⟩ := OnePoint.exists_smul_zero_infty_eq hx_ne
  let τSL : SL(2, k) := ⟨(τGL : Matrix (Fin 2) (Fin 2) k), hτdet⟩
  let τ : PSL(2, k) := (τSL : PSL(2, k))
  have hτ_toGL : Matrix.SpecialLinearGroup.toGL τSL = τGL := Units.ext rfl
  have hτ_0 : τ • ((0 : k) : OnePoint k) = x₂ := by
    rw [show τ = (τSL : PSL(2, k)) from rfl, OnePoint.pslMk_smul, hτ_toGL]; exact hτ0
  have hτ_inf : τ • (∞ : OnePoint k) = x₁ := by
    rw [show τ = (τSL : PSL(2, k)) from rfl, OnePoint.pslMk_smul, hτ_toGL]; exact hτinf
  have hP₁_nt : Nontrivial P₁ := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, hQ₁]
    exact Nat.one_lt_pow hm.ne' hp.out.one_lt
  obtain ⟨⟨g₁, hg₁⟩, hg₁_ne1⟩ := exists_ne (1 : P₁)
  have hg₁_ne : (g₁ : PSL(2, k)) ≠ 1 := fun h ↦ hg₁_ne1 (Subtype.ext (Subtype.ext h))
  have hg₁_prop := hx₁ g₁ hg₁ hg₁_ne
  have hg₁_conj_ne : τ⁻¹ * (g₁ : PSL(2, k)) * τ ≠ 1 := fun h ↦ hg₁_ne <| by
    calc (g₁ : PSL(2, k)) = τ * (τ⁻¹ * (g₁ : PSL(2, k)) * τ) * τ⁻¹ := by group
      _ = 1 := by rw [h]; group
  have hg₁_conj_pow : (τ⁻¹ * (g₁ : PSL(2, k)) * τ) ^ p = 1 := by
    rw [inv_conj_pow, hg₁_prop.1]; group
  have hg₁_conj_inf : (τ⁻¹ * (g₁ : PSL(2, k)) * τ) • (∞ : OnePoint k) = ∞ := by
    rw [mul_smul, mul_smul, hτ_inf, hg₁_prop.2, ← hτ_inf, inv_smul_smul]
  obtain ⟨a₀, ha₀, ha₀_eq⟩ :=
    exists_upperRightHom_of_pow_char_eq_one p hg₁_conj_ne hg₁_conj_pow hg₁_conj_inf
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
  have hD_inf : D • (∞ : OnePoint k) = ∞ := by
    rw [OnePoint.smul_infty_eq_self_iff]; simp [D]
  have hD_zero : D • ((0 : k) : OnePoint k) = ((0 : k) : OnePoint k) := by
    rw [OnePoint.smul_some_eq_ite]; simp [D]
  have hD_u : ∀ x : k, conjGL D (upperRightHom x) = upperRightHom (a₀⁻¹ * x) := fun x ↦ by
    rw [upperRightHom_apply, upperRightHom_apply, conjGL_mk]
    congr 1; apply Subtype.ext; ext i j
    rw [Matrix.SpecialLinearGroup.coe_conjGL, hD_inv]
    fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, ha₀]
  have hD_l : ∀ y : k, conjGL D
      (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) y : PSL(2, k)) =
      (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) (a₀ * y) : PSL(2, k)) := by
    intro y
    rw [conjGL_mk]; congr 1; apply Subtype.ext; ext i j
    rw [Matrix.SpecialLinearGroup.coe_conjGL, hD_inv]
    fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, ha₀]
    ring
  let e := conjPslEquiv τSL D
  let H₁ : Subgroup PSL(2, k) := H.map e.toMonoidHom
  let A : AddSubgroup k := upperTransAddSubgroup H₁
  have h1_mem_A : (1 : k) ∈ A := by
    change upperRightHom 1 ∈ H₁
    have hmem : e g₁.val ∈ H₁ := Subgroup.mem_map_of_mem _ g₁.property
    have heq1 : e g₁.val = upperRightHom 1 := by
      simp only [e, conjPslEquiv, MulEquiv.trans_apply, MulAut.conj_apply, inv_inv]
      rw [ha₀_eq, hD_u, inv_mul_cancel₀ ha₀]
    rwa [← heq1]
  have hA_card : Nat.card A = Q := by
    have hge : Q ≤ Nat.card A := by
      have hP₁_to_A : ∀ g : P₁, ∃ a : k, e g.val.val = upperRightHom a := fun g ↦ by
        by_cases hg1 : (g.val : PSL(2, k)) = 1
        · exact ⟨0, by rw [hg1, map_one, AddChar.map_zero_eq_one]⟩
        · have hpr := hx₁ g.val g.property hg1
          have hne : τ⁻¹ * g.val.val * τ ≠ 1 := fun h ↦ hg1 <| by
            calc g.val.val = τ * (τ⁻¹ * g.val.val * τ) * τ⁻¹ := by group
              _ = 1 := by rw [h]; group
          have hpow : (τ⁻¹ * g.val.val * τ) ^ p = 1 := by rw [inv_conj_pow, hpr.1]; group
          have hinf : (τ⁻¹ * g.val.val * τ) • (∞ : OnePoint k) = ∞ := by
            rw [mul_smul, mul_smul, hτ_inf, hpr.2, ← hτ_inf, inv_smul_smul]
          obtain ⟨c, _, hc⟩ := exists_upperRightHom_of_pow_char_eq_one p hne hpow hinf
          refine ⟨a₀⁻¹ * c, ?_⟩
          simp only [e, conjPslEquiv, MulEquiv.trans_apply, MulAut.conj_apply, inv_inv]
          rw [hc, hD_u]
      choose aFun haFun using hP₁_to_A
      let fA : P₁ → A := fun g ↦ ⟨aFun g, by
        change upperRightHom (aFun g) ∈ H₁
        rw [← haFun g]; exact Subgroup.mem_map_of_mem _ g.val.property⟩
      have hfA_inj : Function.Injective fA := fun x y hxy ↦ by
        have ha_eq : aFun x = aFun y := congrArg Subtype.val hxy
        exact Subtype.ext (Subtype.ext (e.injective (by rw [haFun x, haFun y, ha_eq])))
      rw [← hQ₁]; exact Nat.card_le_card_of_injective fA hfA_inj
    have hle : Nat.card A ≤ Q := by
      let HU : Subgroup PSL(2, k) := H₁ ⊓ upperUnipotent k
      have hU_p : IsPGroup p (upperUnipotent k) := IsPGroup.of_card (n := s)
        (by rw [natCard_upperUnipotent, hcard])
      have hHU_p : IsPGroup p HU :=
        hU_p.of_injective (Subgroup.inclusion inf_le_right) (Subgroup.inclusion_injective _)
      have hA_eq_HU : Nat.card A = Nat.card HU := Nat.card_congr <| Equiv.ofBijective
        (fun a : A ↦ ⟨upperRightHom a.val, ⟨a.property, mem_upperUnipotent_iff.mpr ⟨a.val, rfl⟩⟩⟩)
        ⟨fun _ _ h ↦ Subtype.ext (upperRightHom_injective (congrArg Subtype.val h)),
         fun ⟨g, hgH, hgU⟩ ↦ by
          obtain ⟨a, rfl⟩ := mem_upperUnipotent_iff.mp hgU; exact ⟨⟨a, hgH⟩, rfl⟩⟩
      obtain ⟨r, hr⟩ := hHU_p.exists_card_eq
      have hH₁_card : Nat.card H₁ = (Q + 1) * d₀ * Q :=
        (Nat.card_congr (H.equivMapOfInjective e.toMonoidHom e.injective).toEquiv).symm.trans
          hH_card
      have hdvd_H₁ : p ^ r ∣ (Q + 1) * d₀ * Q := by
        rw [← hr, ← hH₁_card]
        have hK_eq : Nat.card (HU.subgroupOf H₁) = Nat.card HU :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : HU ≤ H₁)).toEquiv
        rw [← hK_eq]; exact Subgroup.card_subgroup_dvd_card _
      have hcop_Q1 : Nat.Coprime p (Q + 1) := (hp.out.coprime_iff_not_dvd).mpr fun hd ↦
        hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p hm.ne')).mp hd)
      have hcop_d₀ : Nat.Coprime p d₀ := (hp.out.coprime_iff_not_dvd).mpr fun hd ↦ by
        have hd_Q1 : d₀ ∣ Q - 1 := by
          rcases hd₀_eq with h | h <;> [exact ⟨2, by omega⟩; exact ⟨1, by omega⟩]
        have hQ_ge : 1 ≤ Q := Nat.one_le_pow m p hp.out.pos
        have hsub : Q - (Q - 1) = 1 := Nat.sub_sub_self hQ_ge
        exact hp.out.not_dvd_one (hsub ▸ Nat.dvd_sub (dvd_pow_self p hm.ne') (dvd_trans hd hd_Q1))
      have hdvd_Q : p ^ r ∣ Q :=
        ((hcop_Q1.mul_right hcop_d₀).pow_left r).dvd_of_dvd_mul_left hdvd_H₁
      rw [hA_eq_HU, hr]; exact Nat.le_of_dvd (pow_pos hp.out.pos m) hdvd_Q
    exact le_antisymm hle hge
  exact ⟨τSL, a₀, D, hτ_0, hτ_inf, hD_inf, hD_zero, hD_l, h1_mem_A, hA_card⟩

private lemma exists_subfield_eq_upperTrans {k : Type*} [Field k] [Finite k] [DecidableEq k]
    (p s : ℕ) [hp : Fact p.Prime] [CharP k p] (hcard : Nat.card k = p ^ s)
    {H : Subgroup PSL(2, k)} {x₁ x₂ : OnePoint k}
    {m d₀ : ℕ} (hm : 0 < m) (hd₀_pos : 0 < d₀) (hd₀_eq : 2 * d₀ = p ^ m - 1 ∨ d₀ = p ^ m - 1)
    (hN_card : Nat.card (MulAction.stabilizer H x₁) = d₀ * p ^ m)
    (horb_card : Nat.card (MulAction.orbit H x₁) = p ^ m + 1)
    (hx₂_orb : x₂ ∈ MulAction.orbit H x₁)
    (τSL : SL(2, k)) (D : GL (Fin 2) k)
    (hτ_0 : (τSL : PSL(2, k)) • ((0 : k) : OnePoint k) = x₂)
    (hτ_inf : (τSL : PSL(2, k)) • (∞ : OnePoint k) = x₁)
    (hD_inf : D • (∞ : OnePoint k) = ∞)
    (hD_zero : D • ((0 : k) : OnePoint k) = ((0 : k) : OnePoint k))
    (h1_mem_A : (1 : k) ∈ upperTransAddSubgroup (H.map (conjPslEquiv τSL D).toMonoidHom))
    (hA_card : Nat.card (upperTransAddSubgroup (H.map (conjPslEquiv τSL D).toMonoidHom)) = p ^ m) :
    let H₁ := H.map (conjPslEquiv τSL D).toMonoidHom
    ∃ k₀ : Subfield k,
      m ∣ s ∧ Nat.card k₀ = p ^ m ∧
      (∀ x : k, x ∈ upperTransAddSubgroup H₁ ↔ x ∈ k₀) ∧
      (∀ z : k, (z : OnePoint k) ∈ MulAction.orbit H₁ (∞ : OnePoint k) → z ∈ k₀) ∧
      (Nat.card (MulAction.stabilizer
        (MulAction.stabilizer H₁ (∞ : OnePoint k)) ((0 : k) : OnePoint k)) = d₀) ∧
      (∀ g : MulAction.stabilizer (MulAction.stabilizer H₁ (∞ : OnePoint k)) ((0 : k) : OnePoint k),
        ∃ u : k₀ˣ, g.val.val.val * upperRightHom 1 * g.val.val.val⁻¹ = upperRightHom (u : k)) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let _ : Fintype H := Fintype.ofFinite H
  set Q := p ^ m
  let τ : PSL(2, k) := (τSL : PSL(2, k))
  let e := conjPslEquiv τSL D
  let H₁ : Subgroup PSL(2, k) := H.map e.toMonoidHom
  let eH : H ≃* H₁ := H.equivMapOfInjective e.toMonoidHom e.injective
  have he_smul : ∀ (g : PSL(2, k)) (y : OnePoint k),
      e g • (D • (τ⁻¹ • y)) = D • (τ⁻¹ • (g • y)) := conjPslEquiv_smul_eq τSL D
  let A : AddSubgroup k := upperTransAddSubgroup H₁
  let orb₁ : Set (OnePoint k) := MulAction.orbit H₁ (∞ : OnePoint k)
  have horb₁_eq : orb₁ = (fun y ↦ D • (τ⁻¹ • y)) '' MulAction.orbit H x₁ := by
    ext z
    simp only [orb₁, MulAction.mem_orbit_iff, Set.mem_image, Subtype.exists, H₁, Subgroup.mem_map,
      MulEquiv.coe_toMonoidHom]
    have h1 : D • (τ⁻¹ • x₁) = ∞ := by rw [← hτ_inf, inv_smul_smul, hD_inf]
    constructor
    · rintro ⟨_, ⟨g, hgH, rfl⟩, rfl⟩
      exact ⟨g • x₁, ⟨g, hgH, rfl⟩, by have h2 := he_smul g x₁; rw [h1] at h2; exact h2.symm⟩
    · rintro ⟨_, ⟨g, hgH, rfl⟩, rfl⟩
      exact ⟨e g, ⟨g, hgH, rfl⟩, by have h2 := he_smul g x₁; rw [h1] at h2; exact h2⟩
  have horb₁_card : Nat.card orb₁ = Q + 1 := by
    rw [horb₁_eq, ← horb_card]
    have hf_inj : Function.Injective (fun y : OnePoint k ↦ D • (τ⁻¹ • y)) :=
      fun _ _ h ↦ (MulAction.injective τ⁻¹) ((MulAction.injective D) h)
    exact (Nat.card_congr (Equiv.Set.image _ _ hf_inj)).symm
  have h0_mem_orb₁ : ((0 : k) : OnePoint k) ∈ orb₁ := by
    rw [horb₁_eq]
    refine ⟨x₂, hx₂_orb, ?_⟩
    dsimp only; rw [← hτ_0, inv_smul_smul, hD_zero]
  have horb₁_subset_A : ∀ z : k, (z : OnePoint k) ∈ orb₁ → z ∈ A := by
    intro z hz
    let S_A : Set (OnePoint k) := insert ∞ ((fun a : k ↦ (a : OnePoint k)) '' (A : Set k))
    have hSA_sub : S_A ⊆ orb₁ := by
      rintro y (rfl | ⟨a, ha, rfl⟩)
      · exact MulAction.mem_orbit_self _
      · obtain ⟨g₀, hg₀⟩ := h0_mem_orb₁
        refine ⟨⟨upperRightHom a, ha⟩ * g₀, ?_⟩
        dsimp only at hg₀ ⊢; rw [mul_smul, hg₀]
        change upperRightHom a • ((0 : k) : OnePoint k) = (a : OnePoint k); simp
    have hSA_card : Nat.card S_A = Q + 1 := by
      have hnot : (∞ : OnePoint k) ∉ (fun a : k ↦ (a : OnePoint k)) '' (A : Set k) := by
        rintro ⟨a, _, h⟩; exact OnePoint.coe_ne_infty a h
      rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
        Set.ncard_image_of_injective _ OnePoint.coe_injective, ← Nat.card_coe_set_eq]
      exact congrArg (· + 1) hA_card
    have hEq_set : S_A = orb₁ := Set.eq_of_subset_of_ncard_le hSA_sub
      (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hSA_card, horb₁_card])
      (Set.toFinite _)
    rw [← hEq_set] at hz
    rcases hz with hinf | ⟨a, ha, hza⟩
    · exact absurd hinf (OnePoint.coe_ne_infty z)
    · rwa [← OnePoint.coe_eq_coe.mp hza]
  let N₁ : Subgroup H₁ := MulAction.stabilizer H₁ (∞ : OnePoint k)
  have hN₁_card : Nat.card N₁ = d₀ * Q := by
    rw [← hN_card]
    have h1 : D • (τ⁻¹ • x₁) = ∞ := by rw [← hτ_inf, inv_smul_smul, hD_inf]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun x : MulAction.stabilizer H x₁ ↦ (⟨eH x.val, by
        change e x.val.val • (∞ : OnePoint k) = ∞
        have hx : (x.val : PSL(2, k)) • x₁ = x₁ := x.property
        rw [← h1, he_smul, hx]⟩ : N₁))
      ⟨fun _ _ h ↦ Subtype.ext (eH.injective (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ by
        refine ⟨⟨eH.symm y, ?_⟩, Subtype.ext (eH.apply_symm_apply y)⟩
        have h2 := he_smul (eH.symm y).val x₁
        have h3 : e (eH.symm y).val = y.val := congrArg Subtype.val (eH.apply_symm_apply y)
        have hy' : (y : PSL(2, k)) • (∞ : OnePoint k) = ∞ := hy
        rw [h1, h3, hy'] at h2
        exact (MulAction.injective τ⁻¹) ((MulAction.injective D) (h2.symm.trans h1.symm))⟩)).symm
  let T : Subgroup N₁ := MulAction.stabilizer N₁ ((0 : k) : OnePoint k)
  have hN₁_orb0_card : Nat.card (MulAction.orbit N₁ ((0 : k) : OnePoint k)) = Q := by
    have hEq_orb : MulAction.orbit N₁ ((0 : k) : OnePoint k) =
        (fun a : k ↦ (a : OnePoint k)) '' (A : Set k) := by
      ext y; constructor
      · rintro ⟨⟨g, hgN⟩, rfl⟩
        have hy_orb : (g : PSL(2, k)) • ((0 : k) : OnePoint k) ∈ orb₁ := by
          obtain ⟨g₀, hg₀⟩ := h0_mem_orb₁
          refine ⟨g * g₀, ?_⟩; dsimp only at hg₀ ⊢; rw [mul_smul, hg₀]; rfl
        have hy_ne_inf : (g : PSL(2, k)) • ((0 : k) : OnePoint k) ≠ ∞ := fun hinf ↦
          OnePoint.coe_ne_infty (0 : k) (MulAction.injective (g : PSL(2, k)) (hinf.trans hgN.symm))
        induction hy_val : (g : PSL(2, k)) • ((0 : k) : OnePoint k) using OnePoint.rec with
        | infty => exact (hy_ne_inf hy_val).elim
        | coe z => exact ⟨z, horb₁_subset_A z (hy_val ▸ hy_orb), hy_val.symm⟩
      · rintro ⟨a, haA, rfl⟩
        refine ⟨⟨⟨upperRightHom a, haA⟩, upperRightHom_smul_infty a⟩, ?_⟩
        change upperRightHom a • ((0 : k) : OnePoint k) = (a : OnePoint k); simp
    rw [hEq_orb, Nat.card_coe_set_eq, Set.ncard_image_of_injective _ OnePoint.coe_injective,
      ← Nat.card_coe_set_eq]
    exact hA_card
  have hT_card : Nat.card T = d₀ := by
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N₁ ((0 : k) : OnePoint k)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      hN₁_orb0_card, hN₁_card] at hos
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos m) (hos.trans (mul_comm d₀ Q))
  have hT_conj_u : ∀ g : T, ∃ u : kˣ,
      (g.val.val.val : PSL(2, k)) * upperRightHom 1 * (g.val.val.val : PSL(2, k))⁻¹ =
        upperRightHom (u : k) := fun g ↦ by
    obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (g.val.val.val : PSL(2, k))
    have hinf : (M : PSL(2, k)) • (∞ : OnePoint k) = ∞ := by rw [hM]; exact g.val.property
    rw [mk_smul_infty_eq_infty_iff] at hinf
    have hdet := M.det_coe; rw [Matrix.det_fin_two, hinf, mul_zero, sub_zero] at hdet
    have ha0 : (M : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    refine ⟨Units.mk0 ((M : Matrix (Fin 2) (Fin 2) k) 0 0 ^ 2) (pow_ne_zero 2 ha0), ?_⟩
    rw [← hM, diag_upper_conj_upperRight hinf 1, mul_one]; rfl
  choose φT hφT using hT_conj_u
  have hφT_mul : ∀ g₁ g₂ : T, φT (g₁ * g₂) = φT g₁ * φT g₂ := fun g₁ g₂ ↦ by
    apply Units.ext; apply upperRightHom_injective
    have h1 := hφT (g₁ * g₂)
    have h1' : (g₁.val.val.val : PSL(2, k)) * ((g₂.val.val.val : PSL(2, k)) * upperRightHom 1 *
        (g₂.val.val.val : PSL(2, k))⁻¹) * (g₁.val.val.val : PSL(2, k))⁻¹ =
        upperRightHom ((φT (g₁ * g₂) : kˣ) : k) := by
      rw [← h1]; change _ =
          (g₁.val.val.val * g₂.val.val.val) * _ * (g₁.val.val.val * g₂.val.val.val)⁻¹; group
    rw [hφT g₂] at h1'
    obtain ⟨M₁, hM₁⟩ := QuotientGroup.mk_surjective (g₁.val.val.val : PSL(2, k))
    have hinf₁ : (M₁ : PSL(2, k)) • (∞ : OnePoint k) = ∞ := by rw [hM₁]; exact g₁.val.property
    rw [mk_smul_infty_eq_infty_iff] at hinf₁
    have hg₁_1 := hφT g₁
    rw [← hM₁, diag_upper_conj_upperRight hinf₁ 1, mul_one] at hg₁_1
    have hsq1 : (M₁ : Matrix (Fin 2) (Fin 2) k) 0 0 ^ 2 = (φT g₁ : k) :=
      upperRightHom_injective hg₁_1
    rw [← hM₁, diag_upper_conj_upperRight hinf₁ (φT g₂ : k), hsq1] at h1'
    simpa [Units.val_mul] using h1'.symm
  let φHom : T →* kˣ :=
    { toFun := φT
      map_one' := mul_left_cancel ((hφT_mul 1 1).symm.trans (by rw [one_mul, mul_one]))
      map_mul' := hφT_mul }
  have hφHom_inj : Function.Injective φHom := by
    rw [injective_iff_map_eq_one]; intro g hg
    have h1 : (g.val.val.val : PSL(2, k)) * upperRightHom 1 * (g.val.val.val : PSL(2, k))⁻¹ =
        upperRightHom 1 := by rw [hφT g]; change upperRightHom (φHom g : k) = _; rw [hg]; rfl
    have hU_mem : g.val.val.val ∈ upperUnipotent k :=
      Matrix.SpecialLinearGroup.mem_upperUnipotent_of_smul_infty_and_sq_eq_one g.val.property
        ⟨1, one_ne_zero, h1⟩
    obtain ⟨c, hc⟩ := mem_upperUnipotent_iff.mp hU_mem
    have hfix0 : upperRightHom c • ((0 : k) : OnePoint k) = ((0 : k) : OnePoint k) := by
      rw [hc]; exact g.property
    simp only [upperRightHom_smul_coe, zero_add, OnePoint.coe_eq_coe] at hfix0
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change g.val.val.val = 1; rw [← hc, hfix0, AddChar.map_zero_eq_one]
  have hd₀_dvd_k : d₀ ∣ p ^ s - 1 := by
    have hcr : Nat.card φHom.range = d₀ :=
      (Nat.card_congr (mulEquivRangeOfInjective φHom hφHom_inj).toEquiv).symm.trans hT_card
    have hdvd := Subgroup.card_subgroup_dvd_card φHom.range
    rw [hcr, Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcard]
      at hdvd
    exact hdvd
  have hd₀_dvd_Q1 : d₀ ∣ Q - 1 := by
    rcases hd₀_eq with h | h <;> [exact ⟨2, by omega⟩; exact ⟨1, by omega⟩]
  have hms : m ∣ s := dvd_exp_of_half_pow_sub_one_dvd hm (by omega) hd₀_dvd_Q1 hd₀_dvd_k
  let k₀ : Subfield k := subfieldFixedByPowAny k p m
  have hk₀_card : Nat.card k₀ = Q := natCard_subfieldFixedByPowAny p m s hcard hm hms
  have hφT_mem_k₀ : ∀ g : T, (φT g : k) ∈ k₀ := fun g ↦ by
    change (φT g : k) ^ Q = (φT g : k)
    have hord : orderOf g ∣ d₀ := hT_card ▸ orderOf_dvd_natCard g
    have hpow_d : (φHom g) ^ d₀ = 1 := by
      rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp hord, map_one]
    obtain ⟨c, hc⟩ := hd₀_dvd_Q1
    have hpow_Q1 : (φT g) ^ (Q - 1) = 1 := by
      change (φHom g) ^ (Q - 1) = 1; rw [hc, pow_mul, hpow_d, one_pow]
    have hQ1 : Q = (Q - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow m p hp.out.pos)).symm
    rw [hQ1, pow_succ, ← Units.val_pow_eq_pow_val, hpow_Q1, Units.val_one, one_mul]
  have hA_eq_k₀ : ∀ x : k, x ∈ A ↔ x ∈ k₀ := by
    let AK : AddSubgroup A := (A ⊓ k₀.toAddSubgroup).addSubgroupOf A
    have hAK_ge : d₀ + 1 ≤ Nat.card AK := by
      let f : Option T → AK := fun
        | Option.none => ⟨⟨0, zero_mem A⟩, ⟨zero_mem A, zero_mem k₀⟩⟩
        | Option.some g =>
          have hmemA : (φT g : k) ∈ A := by
            change upperRightHom (φT g : k) ∈ H₁
            rw [← hφT g]
            exact H₁.mul_mem (H₁.mul_mem g.val.val.property h1_mem_A)
                (H₁.inv_mem g.val.val.property)
          ⟨⟨(φT g : k), hmemA⟩, ⟨hmemA, hφT_mem_k₀ g⟩⟩
      have hf_inj : Function.Injective f := by
        rintro (⟨⟩ | g₁) (⟨⟩ | g₂) h
        · rfl
        · exact ((φT g₂).ne_zero (congrArg (fun x : AK ↦ x.val.val) h).symm).elim
        · exact ((φT g₁).ne_zero (congrArg (fun x : AK ↦ x.val.val) h)).elim
        · congr 1; exact hφHom_inj (Units.ext (congrArg (fun x : AK ↦ x.val.val) h))
      have hle := Nat.card_le_card_of_injective f hf_inj
      rwa [Nat.card_eq_fintype_card (α := Option T), Fintype.card_option,
        ← Nat.card_eq_fintype_card, hT_card] at hle
    have hAK_dvd : Nat.card AK ∣ Q := hA_card ▸ AddSubgroup.card_addSubgroup_dvd_card AK
    have hAK_eq : Nat.card AK = Q := by
      obtain ⟨c, hc⟩ := hAK_dvd
      have hc1 : c = 1 := by
        by_contra hne
        have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hc; omega
        have hc2 : 2 ≤ c := by omega
        have : 2 * (d₀ + 1) ≤ Q := by nlinarith
        omega
      rw [hc1, mul_one] at hc; exact hc.symm
    have hA_le_k₀ : A ≤ k₀.toAddSubgroup := by
      have htop : AK = ⊤ := AddSubgroup.eq_top_of_card_eq AK (by rw [hAK_eq, hA_card])
      intro x hxA; exact (show (⟨x, hxA⟩ : A) ∈ AK by rw [htop]; trivial).2
    have hA_eq_sub : A = k₀.toAddSubgroup :=
      AddSubgroup.eq_of_le_of_card_ge hA_le_k₀ (by rw [hA_card]; exact hk₀_card.le)
    intro x; exact ⟨fun hx ↦ hA_le_k₀ hx, fun hx ↦ hA_eq_sub ▸ hx⟩
  refine ⟨k₀, hms, hk₀_card, hA_eq_k₀, fun z hz ↦ (hA_eq_k₀ z).mp (horb₁_subset_A z hz),
    hT_card, fun g ↦ ?_⟩
  have hu0 : (φT g : k) ≠ 0 := (φT g).ne_zero
  exact ⟨Units.mk0 ⟨(φT g : k), hφT_mem_k₀ g⟩ (fun h0 ↦ hu0 (congrArg Subtype.val h0)), hφT g⟩

private lemma lowerTrans_mem_of_sylow_zero {k : Type*} [Field k] [Finite k] [DecidableEq k]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] {H : Subgroup PSL(2, k)} {P₂ : Sylow p H}
    {x₂ : OnePoint k}
    (hx₂ : ∀ g ∈ (P₂ : Subgroup H), (g : PSL(2, k)) ≠ 1 →
      (g : PSL(2, k)) ^ p = 1 ∧ (g : PSL(2, k)) • x₂ = x₂)
    {m : ℕ} (hQ₂ : Nat.card P₂ = p ^ m) (τSL : SL(2, k)) (a₀ : k) (D : GL (Fin 2) k)
    (hτ_0 : (τSL : PSL(2, k)) • ((0 : k) : OnePoint k) = x₂)
    (hD_l : ∀ y : k, conjGL D
        (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) y : PSL(2, k)) =
      (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) (a₀ * y) : PSL(2, k)))
    {k₀ : Subfield k} (hk₀_card : Nat.card k₀ = p ^ m)
    (horb₁_k₀ : ∀ z : k, (z : OnePoint k) ∈
      MulAction.orbit (H.map (conjPslEquiv τSL D).toMonoidHom) (∞ : OnePoint k) → z ∈ k₀) :
    ∀ b : k, b ∈ k₀ →
      (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) b : PSL(2, k)) ∈
        H.map (conjPslEquiv τSL D).toMonoidHom := by
  let e := conjPslEquiv τSL D
  let H₁ : Subgroup PSL(2, k) := H.map e.toMonoidHom
  let B : AddSubgroup k := lowerTransAddSubgroup H₁
  have hB_le_k₀ : ∀ b ∈ B, b ∈ k₀ := fun b hbB ↦ by
    by_cases hb0 : b = 0
    · subst hb0; exact zero_mem k₀
    · have hmem_orb : ((b⁻¹ : k) : OnePoint k) ∈ MulAction.orbit H₁ (∞ : OnePoint k) := by
        have hact : (⟨(Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) b :
            PSL(2, k)), hbB⟩ : H₁) • (∞ : OnePoint k) = ((b⁻¹ : k) : OnePoint k) := by
          change (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) b : PSL(2, k)) •
            (∞ : OnePoint k) = _
          rw [mk_smul_infty_eq_coe_iff]
          simp [Matrix.SpecialLinearGroup.transvection_coe, hb0]
        rw [← hact]; exact MulAction.mem_orbit _ _
      simpa using k₀.inv_mem (horb₁_k₀ b⁻¹ hmem_orb)
  have hB_ge_Q : p ^ m ≤ Nat.card B := by
    let τ : PSL(2, k) := (τSL : PSL(2, k))
    let w₁ : SL(2, k) := ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0, by rw [Matrix.det_fin_two]; norm_num⟩
    have hw₁_smul : (w₁ : PSL(2, k)) • (∞ : OnePoint k) = ((0 : k) : OnePoint k) := by
      rw [mk_smul_infty_eq_coe_iff]; simp [w₁]
    have hw₁_inv : ((w₁⁻¹ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) =
        Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0 := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp [w₁]
    have hP₂_to_B : ∀ g : P₂, ∃ b : k, e g.val.val =
        (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) b : PSL(2, k)) := fun g ↦ by
      by_cases hg1 : (g.val : PSL(2, k)) = 1
      · exact ⟨0, by rw [hg1, map_one]; simp [Matrix.SpecialLinearGroup.transvection_coeff_zero]⟩
      · have hpr := hx₂ g.val g.property hg1
        have hfix0 : (τ⁻¹ * g.val.val * τ) • ((0 : k) : OnePoint k) = ((0 : k) : OnePoint k) := by
          rw [mul_smul, mul_smul, hτ_0, hpr.2, ← hτ_0, inv_smul_smul]
        set γ : PSL(2, k) := (w₁ : PSL(2, k))⁻¹ * (τ⁻¹ * g.val.val * τ) * (w₁ : PSL(2, k))
        have hγ_ne : γ ≠ 1 := fun h ↦ hg1 <| by
          have h1 : τ⁻¹ * g.val.val * τ = 1 := by
            calc τ⁻¹ * g.val.val * τ = (w₁ : PSL(2, k)) * γ * (w₁ : PSL(2, k))⁻¹ := by
                  dsimp only [γ]; group
              _ = 1 := by rw [h]; group
          calc g.val.val = τ * (τ⁻¹ * g.val.val * τ) * τ⁻¹ := by group
            _ = 1 := by rw [h1]; group
        have hγ_pow : γ ^ p = 1 := by
          dsimp only [γ]; rw [inv_conj_pow, inv_conj_pow, hpr.1]; group
        have hγ_inf : γ • (∞ : OnePoint k) = ∞ := by
          dsimp only [γ]; rw [mul_smul, mul_smul, hw₁_smul, hfix0, ← hw₁_smul, inv_smul_smul]
        obtain ⟨c, _, hc⟩ := exists_upperRightHom_of_pow_char_eq_one p hγ_ne hγ_pow hγ_inf
        have hτg_eq : τ⁻¹ * g.val.val * τ =
            (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) (-c) : PSL(2, k)) := by
          have h1 : τ⁻¹ * g.val.val * τ =
              (w₁ : PSL(2, k)) * upperRightHom c * (w₁ : PSL(2, k))⁻¹ := by
            rw [← hc]; dsimp only [γ]; group
          rw [h1, upperRightHom_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
            ← QuotientGroup.mk_mul]
          congr 1; apply Subtype.ext; ext i j
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hw₁_inv]
          fin_cases i <;> fin_cases j <;>
            simp [w₁, Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply,
              Fin.sum_univ_two]
        refine ⟨a₀ * (-c), ?_⟩
        simp only [e, conjPslEquiv, MulEquiv.trans_apply, MulAut.conj_apply, inv_inv]
        rw [hτg_eq, hD_l]
    choose bFun hbFun using hP₂_to_B
    let fB : P₂ → B := fun g ↦ ⟨bFun g, by
      change (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) (bFun g) :
        PSL(2, k)) ∈ H₁
      rw [← hbFun g]; exact Subgroup.mem_map_of_mem _ g.val.property⟩
    have hfB_inj : Function.Injective fB := fun x y hxy ↦ by
      have hb_eq : bFun x = bFun y := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext (e.injective (by rw [hbFun x, hbFun y, hb_eq])))
    rw [← hQ₂]; exact Nat.card_le_card_of_injective fB hfB_inj
  have hB_eq_sub : B = k₀.toAddSubgroup :=
    AddSubgroup.eq_of_le_of_card_ge hB_le_k₀
      (by rw [show Nat.card k₀.toAddSubgroup = p ^ m from hk₀_card]; exact hB_ge_Q)
  intro b hb
  have hbB : b ∈ B := hB_eq_sub.symm ▸ hb
  exact hbB

private lemma mulEquiv_pgl_of_full_torus {k : Type*} [Field k] [Finite k] [DecidableEq k]
    (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {H₁ : Subgroup PSL(2, k)} {k₀ : Subfield k} [NeZero (2 : k₀)]
    {m : ℕ} (hm : 0 < m) (hk₀_card : Nat.card k₀ = p ^ m)
    (hH₁_full : Nat.card H₁ = p ^ m * ((p ^ m) ^ 2 - 1))
    (hι₀_le : (TauCeti.SpecialLinear.projectiveMap 2 k₀.subtype).range ≤ H₁)
    (hT_card : Nat.card (MulAction.stabilizer
      (MulAction.stabilizer H₁ (∞ : OnePoint k)) ((0 : k) : OnePoint k)) = p ^ m - 1)
    (hT_conj : ∀ g : MulAction.stabilizer
        (MulAction.stabilizer H₁ (∞ : OnePoint k)) ((0 : k) : OnePoint k),
      ∃ u : k₀ˣ, g.val.val.val * upperRightHom 1 * g.val.val.val⁻¹ = upperRightHom (u : k)) :
    Nonempty (H₁ ≃* PGL(2, k₀)) := by
  classical
  set Q := p ^ m
  let ι₀ : PSL(2, k₀) →* PSL(2, k) := TauCeti.SpecialLinear.projectiveMap 2 k₀.subtype
  have hι₀_inj : Function.Injective ι₀ :=
    Matrix.SpecialLinearGroup.projectiveMap_injective_of_field k₀.subtype
  have hpsl₀_card : Nat.card ι₀.range = Q * (Q ^ 2 - 1) / 2 := by
    have h1 : Nat.card ι₀.range = Nat.card PSL(2, k₀) :=
      (Nat.card_congr (mulEquivRangeOfInjective ι₀ hι₀_inj).toEquiv).symm
    rw [h1, natCard_fin_two_of_two_ne_zero k₀, hk₀_card]
  let N₁ : Subgroup H₁ := MulAction.stabilizer H₁ (∞ : OnePoint k)
  let T : Subgroup N₁ := MulAction.stabilizer N₁ ((0 : k) : OnePoint k)
  choose uT huT using hT_conj
  have huT_inj : Function.Injective uT := by
    intro g₁ g₂ hEq
    have h1 : (g₁⁻¹ * g₂).val.val.val * upperRightHom 1 * (g₁⁻¹ * g₂).val.val.val⁻¹ =
        upperRightHom 1 := by
      have hc₁ := huT g₁
      have hc₂ := huT g₂
      rw [hEq] at hc₁
      have hmul : (g₁⁻¹ * g₂).val.val.val = g₁.val.val.val⁻¹ * g₂.val.val.val := rfl
      rw [hmul]
      calc g₁.val.val.val⁻¹ * g₂.val.val.val * upperRightHom 1 *
          (g₁.val.val.val⁻¹ * g₂.val.val.val)⁻¹
          = g₁.val.val.val⁻¹ *
              (g₂.val.val.val * upperRightHom 1 * g₂.val.val.val⁻¹) * g₁.val.val.val := by group
        _ = g₁.val.val.val⁻¹ *
            (g₁.val.val.val * upperRightHom 1 * g₁.val.val.val⁻¹) * g₁.val.val.val := by
            rw [hc₂, ← hc₁]
        _ = upperRightHom 1 := by group
    have hU : (g₁⁻¹ * g₂).val.val.val ∈ upperUnipotent k :=
      Matrix.SpecialLinearGroup.mem_upperUnipotent_of_smul_infty_and_sq_eq_one
          (g₁⁻¹ * g₂).val.property
        ⟨1, one_ne_zero, h1⟩
    obtain ⟨c, hc⟩ := mem_upperUnipotent_iff.mp hU
    have hfix0 : upperRightHom c • ((0 : k) : OnePoint k) = ((0 : k) : OnePoint k) := by
      rw [hc]; exact (g₁⁻¹ * g₂).property
    simp only [upperRightHom_smul_coe, zero_add, OnePoint.coe_eq_coe] at hfix0
    exact eq_of_inv_mul_eq_one <| Subtype.ext <| Subtype.ext <| Subtype.ext <| by
      change (g₁⁻¹ * g₂).val.val.val = 1; rw [← hc, hfix0, AddChar.map_zero_eq_one]
  have huT_surj : Function.Surjective uT := by
    let _ : Fintype k₀ := Fintype.ofFinite k₀
    let _ : Fintype T := Fintype.ofFinite T
    let _ : Fintype k₀ˣ := Fintype.ofFinite k₀ˣ
    refine (Fintype.bijective_iff_injective_and_card uT).mpr ⟨huT_inj, ?_⟩ |>.2
    rw [← Nat.card_eq_fintype_card, hT_card, ← Nat.card_eq_fintype_card (α := k₀ˣ),
      Nat.card_units, hk₀_card]
  have hnot_sq_surj : ¬ Function.Surjective (fun v : k₀ˣ ↦ v ^ 2) := fun hsurj ↦ by
    have hinj := Finite.injective_iff_surjective.mpr hsurj
    have hEq : (-1 : k₀ˣ) = 1 := hinj (by simp)
    have hval : (-1 : k₀) = 1 := congrArg Units.val hEq
    exact NeZero.ne (2 : k₀) (by linear_combination -hval)
  have hex_nonsq : ∃ u : k₀ˣ, ∀ v : k₀ˣ, v ^ 2 ≠ u := by
    by_contra hall; push Not at hall; exact hnot_sq_surj fun u ↦ hall u
  obtain ⟨u₀, hu₀_nsq⟩ := hex_nonsq
  obtain ⟨t₀, ht₀_u⟩ := huT_surj u₀
  have ht₀_not_in : t₀.val.val.val ∉ ι₀.range := by
    rintro ⟨g₀, hg₀⟩
    obtain ⟨M₀, rfl⟩ := QuotientGroup.mk_surjective g₀
    rw [TauCeti.SpecialLinear.projectiveMap_mk] at hg₀
    have hM₀_inf : (Matrix.SpecialLinearGroup.map k₀.subtype M₀ : PSL(2, k)) •
        (∞ : OnePoint k) = ∞ := hg₀ ▸ t₀.val.property
    rw [mk_smul_infty_eq_infty_iff] at hM₀_inf
    have hM₀_10 : (M₀ : Matrix (Fin 2) (Fin 2) k₀) 1 0 = 0 := k₀.subtype_injective (by
      simpa [Matrix.SpecialLinearGroup.map_apply_coe] using hM₀_inf)
    have hM₀_det := M₀.det_coe
    rw [Matrix.det_fin_two, hM₀_10, mul_zero, sub_zero] at hM₀_det
    have ha₀_ne : (M₀ : Matrix (Fin 2) (Fin 2) k₀) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hM₀_det
    have hconj := huT t₀
    rw [ht₀_u, ← hg₀, diag_upper_conj_upperRight hM₀_inf 1, mul_one] at hconj
    have hval := upperRightHom_injective hconj
    have hsq : Units.mk0 ((M₀ : Matrix (Fin 2) (Fin 2) k₀) 0 0) ha₀_ne ^ 2 = u₀ := by
      apply Units.ext; apply k₀.subtype_injective
      simpa [Matrix.SpecialLinearGroup.map_apply_coe] using hval
    exact hu₀_nsq _ hsq
  have hgen_H₁ : ι₀.range ⊔ Subgroup.zpowers t₀.val.val.val = H₁ := by
    set K' := ι₀.range ⊔ Subgroup.zpowers t₀.val.val.val
    have hK'_le : K' ≤ H₁ := sup_le hι₀_le (Subgroup.zpowers_le.mpr t₀.val.val.property)
    have hlt : Nat.card ι₀.range < Nat.card K' := by
      have hne : ι₀.range.subgroupOf K' ≠ ⊤ := fun htop ↦
        ht₀_not_in (show (⟨t₀.val.val.val,
          (le_sup_right : Subgroup.zpowers t₀.val.val.val ≤ K') (Subgroup.mem_zpowers _)⟩ : K') ∈
            ι₀.range.subgroupOf K' by rw [htop]; trivial)
      have hidx_gt : 1 < (ι₀.range.subgroupOf K').index := by
        have h0 : (ι₀.range.subgroupOf K').index ≠ 0 := Subgroup.index_ne_zero_of_finite
        have h1 : (ι₀.range.subgroupOf K').index ≠ 1 := mt Subgroup.index_eq_one.mp hne
        omega
      have hmul := (ι₀.range.subgroupOf K').card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : ι₀.range ≤ K')).toEquiv]
        at hmul
      have hpos : 0 < Nat.card ι₀.range := Nat.card_pos
      nlinarith
    have hdvd_H₁ : Nat.card K' ∣ Nat.card H₁ := by
      rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK'_le).toEquiv]
      exact Subgroup.card_subgroup_dvd_card _
    have hH₁_two : Nat.card H₁ = 2 * Nat.card ι₀.range := by
      rw [hpsl₀_card, hH₁_full]
      have hQ_ge2 : 2 ≤ Q := le_trans hp.out.two_le (Nat.le_self_pow hm.ne' p)
      have hQsq : Q ^ 2 - 1 = (Q + 1) * (Q - 1) := by
        have h1 : 1 ≤ Q ^ 2 := Nat.one_le_pow 2 Q (by omega)
        zify [h1, (by omega : 1 ≤ Q)]; ring
      obtain ⟨r, hr⟩ := Odd.pow hodd (n := m)
      have hQm1 : Q - 1 = 2 * r := by change p ^ m - 1 = 2 * r; omega
      have h2dvd : 2 ∣ Q * (Q ^ 2 - 1) := ⟨Q * ((Q + 1) * r), by rw [hQsq, hQm1]; ring⟩
      exact (Nat.mul_div_cancel' h2dvd).symm
    obtain ⟨c, hc⟩ := hdvd_H₁
    have hc1 : c = 1 := by
      by_contra hne
      have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hc; exact Nat.card_pos.ne' hc
      have hc2 : 2 ≤ c := by omega
      have h1 : 2 * Nat.card ι₀.range < 2 * Nat.card K' := by omega
      have h2 : 2 * Nat.card K' ≤ Nat.card K' * c := by nlinarith
      omega
    rw [hc1, mul_one] at hc
    exact Subgroup.eq_of_le_of_card_ge hK'_le hc.le
  let j₀ : PGL(2, k₀) →* PGL(2, k) := Matrix.ProjGenLinGroup.map (n := Fin 2) k₀.subtype
  have hj₀_inj : Function.Injective j₀ := Matrix.ProjGenLinGroup.map_injective_of_field k₀.subtype
  have ht₀_pgl : toPGL t₀.val.val.val ∈ j₀.range := by
    obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective t₀.val.val.val
    have hM10 : (M : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 :=
      (mk_smul_infty_eq_infty_iff M).mp (hM.symm ▸ t₀.val.property)
    have hM01 : (M : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by
      have h0 := (mk_smul_zero_eq_coe_iff (A := M) (e := 0)).mp (hM.symm ▸ t₀.property)
      simpa using h0.2
    have hMdet := M.det_coe
    rw [Matrix.det_fin_two, hM10, mul_zero, sub_zero] at hMdet
    have ha_ne : (M : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hMdet
    have hconj := huT t₀
    rw [ht₀_u, ← hM, diag_upper_conj_upperRight hM10 1, mul_one] at hconj
    have ha_sq : (M : Matrix (Fin 2) (Fin 2) k) 0 0 ^ 2 = (u₀.val : k) :=
      upperRightHom_injective hconj
    let A₀ : GL (Fin 2) k₀ := Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (u₀ : k₀) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1)
      (by rw [Matrix.det_fin_two]; simp [u₀.ne_zero])
    have hA₀_coe : (A₀ : Matrix (Fin 2) (Fin 2) k₀) = Matrix.of (fun i j : Fin 2 ↦
        match i, j with | 0, 0 => (u₀ : k₀) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1) := rfl
    refine ⟨Matrix.ProjGenLinGroup.mk A₀, ?_⟩
    rw [← hM, toPGL_mk]
    change Matrix.ProjGenLinGroup.map k₀.subtype (Matrix.ProjGenLinGroup.mk A₀) =
      Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL M)
    rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨(Units.mk0 ((M : Matrix (Fin 2) (Fin 2) k) 0 0) ha_ne)⁻¹, Units.ext ?_⟩
    ext i j
    have hsc_inv : ((Units.mk0 ((M : Matrix (Fin 2) (Fin 2) k) 0 0) ha_ne)⁻¹ : k) =
        (M : Matrix (Fin 2) (Fin 2) k) 1 1 := by
      apply mul_left_cancel₀ ha_ne
      rw [hMdet]; exact Units.mul_inv (Units.mk0 _ ha_ne)
    fin_cases i <;> fin_cases j <;>
      simp only [Units.val_mul, Matrix.GeneralLinearGroup.map_apply,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
        mul_zero, add_zero, zero_add, hA₀_coe, Matrix.of_apply, Subfield.coe_subtype, hM10, hM01]
    · simp only [← ha_sq, sq]
      rw [show ((((Units.mk0 ((M : Matrix (Fin 2) (Fin 2) k) 0 0) ha_ne)⁻¹ : kˣ) : k)) =
          (M : Matrix (Fin 2) (Fin 2) k) 1 1 by
        simpa [Units.val_inv_eq_inv_val] using hsc_inv, mul_assoc, hMdet, mul_one]
    · rw [ZeroMemClass.coe_zero, zero_mul]
    · rw [ZeroMemClass.coe_zero, zero_mul]
    · rw [OneMemClass.coe_one, one_mul]
      simpa [Units.val_inv_eq_inv_val] using hsc_inv
  have hmap_le : H₁.map toPGL ≤ j₀.range := by
    rw [← hgen_H₁, Subgroup.map_sup]
    refine sup_le ?_ ?_
    · rintro _ ⟨_, ⟨g₀, rfl⟩, rfl⟩
      obtain ⟨M₀, rfl⟩ := QuotientGroup.mk_surjective g₀
      refine ⟨toPGL (M₀ : PSL(2, k₀)), ?_⟩
      rw [TauCeti.SpecialLinear.projectiveMap_mk, toPGL_mk, toPGL_mk]
      change Matrix.ProjGenLinGroup.map k₀.subtype
          (Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL M₀)) =
        Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL
          (Matrix.SpecialLinearGroup.map k₀.subtype M₀))
      rw [Matrix.ProjGenLinGroup.map_mk]
      congr 1; apply Units.ext; ext i j
      simp [Matrix.GeneralLinearGroup.map_apply, Matrix.SpecialLinearGroup.map_apply_coe]
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      rw [map_zpow]
      exact Subgroup.zpow_mem _ ht₀_pgl n
  have hmap_card : Nat.card (H₁.map toPGL) = Nat.card j₀.range := by
    have h1 : Nat.card (H₁.map toPGL) = Nat.card H₁ :=
      (Nat.card_congr (H₁.equivMapOfInjective toPGL toPGL_injective).toEquiv).symm
    have h2 : Nat.card j₀.range = Nat.card PGL(2, k₀) :=
      (Nat.card_congr (mulEquivRangeOfInjective j₀ hj₀_inj).toEquiv).symm
    rw [h1, h2, hH₁_full, Matrix.ProjGenLinGroup.natCard_fin_two k₀, hk₀_card]
  have _ : Finite PGL(2, k₀) := Quotient.finite _
  have _ : Finite j₀.range := Finite.of_equiv _ (mulEquivRangeOfInjective j₀ hj₀_inj).toEquiv
  have hmap_eq : H₁.map toPGL = j₀.range := Subgroup.eq_of_le_of_card_ge hmap_le hmap_card.ge
  exact ⟨((H₁.equivMapOfInjective toPGL toPGL_injective).trans
    (MulEquiv.subgroupCongr hmap_eq)).trans (mulEquivRangeOfInjective j₀ hj₀_inj).symm⟩

/-- **Uniform parabolic subfield recognition (`PSL(2, p ^ m)` or `PGL(2, p ^ m)`).** Over any finite
field `k` of cardinality `p ^ s` and prime characteristic `p`, if `H ≤ PSL(2, k)` has cardinality
`(p ^ m + 1) * d₀ * p ^ m` (`0 < m`, `0 < d₀`, `2 * d₀ = p ^ m - 1` or `d₀ = p ^ m - 1`) with two
Sylow `p`-subgroups `P₁, P₂` fixing distinct points `x₁ ≠ x₂` in the same `H`-orbit of size
`p ^ m + 1` and `|Stab_H(x₁)| = d₀ * p ^ m`, then `H` is isomorphic to `PSL(2, k₀)` or (when
`2 < p` and `m ≠ s`) `PGL(2, k₀)` for a subfield `k₀ ≤ k` of cardinality `p ^ m` with `m ∣ s`. -/
theorem exists_subfield_psl_or_pgl_of_parabolic_params {k : Type*} [Field k] [Finite k]
    [DecidableEq k] (p s : ℕ) [hp : Fact p.Prime] [CharP k p] (hcard : Nat.card k = p ^ s)
    {H : Subgroup PSL(2, k)} {P₁ P₂ : Sylow p H} {x₁ x₂ : OnePoint k} (hx_ne : x₂ ≠ x₁)
    (hx₁ : ∀ g ∈ (P₁ : Subgroup H), (g : PSL(2, k)) ≠ 1 →
      (g : PSL(2, k)) ^ p = 1 ∧ (g : PSL(2, k)) • x₁ = x₁)
    (hx₂ : ∀ g ∈ (P₂ : Subgroup H), (g : PSL(2, k)) ≠ 1 →
      (g : PSL(2, k)) ^ p = 1 ∧ (g : PSL(2, k)) • x₂ = x₂)
    {m d₀ : ℕ} (hm : 0 < m) (hd₀_pos : 0 < d₀)
    (hd₀_eq : 2 * d₀ = p ^ m - 1 ∨ d₀ = p ^ m - 1)
    (hQ₁ : Nat.card P₁ = p ^ m) (hQ₂ : Nat.card P₂ = p ^ m)
    (hH_card : Nat.card H = (p ^ m + 1) * d₀ * p ^ m)
    (hN_card : Nat.card (MulAction.stabilizer H x₁) = d₀ * p ^ m)
    (horb_card : Nat.card (MulAction.orbit H x₁) = p ^ m + 1)
    (hx₂_orb : x₂ ∈ MulAction.orbit H x₁) :
    ∃ k₀ : Subfield k, m ∣ s ∧ Nat.card k₀ = p ^ m ∧
      (Nonempty (H ≃* PSL(2, k₀)) ∨ (2 < p ∧ m ≠ s ∧ Nonempty (H ≃* PGL(2, k₀)))) := by
  classical
  set Q := p ^ m
  obtain ⟨τSL, a₀, D, hτ_0, hτ_inf, hD_inf, hD_zero, hD_l, h1_mem_A, hA_card⟩ :=
    exists_conj_upperTrans_card p s hcard hx_ne hx₁ hm hd₀_eq hQ₁ hH_card
  obtain ⟨k₀, hms, hk₀_card, hA_eq_k₀, horb₁_k₀, hT_card, hT_conj⟩ :=
    exists_subfield_eq_upperTrans p s hcard hm hd₀_pos hd₀_eq hN_card horb_card hx₂_orb τSL D
      hτ_0 hτ_inf hD_inf hD_zero h1_mem_A hA_card
  have hB_mem := lowerTrans_mem_of_sylow_zero p hx₂ hQ₂ τSL a₀ D hτ_0 hD_l hk₀_card horb₁_k₀
  let e := conjPslEquiv τSL D
  let H₁ : Subgroup PSL(2, k) := H.map e.toMonoidHom
  let eH : H ≃* H₁ := H.equivMapOfInjective e.toMonoidHom e.injective
  have hH₁_card : Nat.card H₁ = (Q + 1) * d₀ * Q :=
    (Nat.card_congr eH.toEquiv).symm.trans hH_card
  let ι₀ : PSL(2, k₀) →* PSL(2, k) := TauCeti.SpecialLinear.projectiveMap 2 k₀.subtype
  have hι₀_inj : Function.Injective ι₀ :=
    Matrix.SpecialLinearGroup.projectiveMap_injective_of_field k₀.subtype
  have hι₀_le : ι₀.range ≤ H₁ := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
    rw [TauCeti.SpecialLinear.projectiveMap_mk]
    induction M using Matrix.SL2.transvection_induction with
    | htransvec i j hij t =>
      have hmap_t : Matrix.SpecialLinearGroup.map k₀.subtype
          (Matrix.SpecialLinearGroup.transvection hij t) =
          Matrix.SpecialLinearGroup.transvection hij (t : k) := by
        apply Subtype.ext; ext a b
        simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
          Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply,
          map_add, Matrix.one_apply, Matrix.single_apply]
        split_ifs <;> simp
      rw [hmap_t]
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · rw [← upperRightHom_apply]; exact (hA_eq_k₀ t.val).mpr t.property
      · exact hB_mem t.val t.property
      · exact (hij rfl).elim
    | hmul g₁ g₂ ih₁ ih₂ =>
      rw [map_mul, QuotientGroup.mk_mul]; exact H₁.mul_mem ih₁ ih₂
  have hQ_ge2 : 2 ≤ Q := le_trans hp.out.two_le (Nat.le_self_pow hm.ne' p)
  have hQsq : Q ^ 2 - 1 = (Q + 1) * (Q - 1) := by
    have h1 : 1 ≤ Q ^ 2 := Nat.one_le_pow 2 Q (by omega)
    zify [h1, (by omega : 1 ≤ Q)]; ring
  have _ : CharP k₀ p := ⟨fun n ↦ by
    rw [← Subtype.coe_inj, ZeroMemClass.coe_zero, show ((n : k₀) : k) = (n : k) from map_natCast
      k₀.subtype n, CharP.cast_eq_zero_iff k p]⟩
  have hι₀_card : Nat.card ι₀.range = Nat.card PSL(2, k₀) :=
    (Nat.card_congr (mulEquivRangeOfInjective ι₀ hι₀_inj).toEquiv).symm
  refine ⟨k₀, hms, hk₀_card, ?_⟩
  rcases nat_gcd_two_pred_prime (p := p) with ⟨rfl, _⟩ | ⟨hp2, hp3, hodd, _⟩
  · have hd₀_full : d₀ = Q - 1 := by
      rcases hd₀_eq with h2d | hd
      · exfalso
        have h2m_odd : Odd (Q - 1) := by
          obtain ⟨r, hr⟩ : Even Q := ⟨2 ^ (m - 1), by
            have : m = m - 1 + 1 := by omega
            change 2 ^ m = _; nth_rw 1 [this]; rw [pow_succ, mul_two]⟩
          exact ⟨r - 1, by omega⟩
        exact (Nat.not_odd_iff_even.mpr ⟨d₀, by omega⟩) h2m_odd
      · exact hd
    have hpsl_card : Nat.card ι₀.range = Nat.card H₁ := by
      rw [hι₀_card, natCard_fin_two_of_charTwo k₀, hk₀_card, hQsq, hH₁_card, hd₀_full]; ring
    have heq : ι₀.range = H₁ := Subgroup.eq_of_le_of_card_ge hι₀_le hpsl_card.ge
    exact Or.inl ⟨(eH.trans (MulEquiv.subgroupCongr heq.symm)).trans
      (mulEquivRangeOfInjective ι₀ hι₀_inj).symm⟩
  · have _ : NeZero (2 : k) := ⟨fun h2 ↦ by
      have hdvd := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using h2)
      have hle := Nat.le_of_dvd zero_lt_two hdvd; omega⟩
    have _ : NeZero (2 : k₀) := ⟨fun h2 ↦ by
      have hdvd := (CharP.cast_eq_zero_iff k₀ p 2).mp (by simpa using h2)
      have hle := Nat.le_of_dvd zero_lt_two hdvd; omega⟩
    rcases hd₀_eq with h2d | hd_full
    · have hcard_eq : Nat.card ι₀.range = Nat.card H₁ := by
        rw [hι₀_card, natCard_fin_two_of_two_ne_zero k₀, hk₀_card, hQsq, ← h2d, hH₁_card]
        have hrew : Q * ((Q + 1) * (2 * d₀)) = ((Q + 1) * d₀ * Q) * 2 := by ring
        rw [hrew, Nat.mul_div_cancel _ zero_lt_two]
      have heq : ι₀.range = H₁ := Subgroup.eq_of_le_of_card_ge hι₀_le hcard_eq.ge
      exact Or.inl ⟨(eH.trans (MulEquiv.subgroupCongr heq.symm)).trans
        (mulEquivRangeOfInjective ι₀ hι₀_inj).symm⟩
    · have hH₁_full : Nat.card H₁ = Q * (Q ^ 2 - 1) := by
        rw [hH₁_card, hd_full, hQsq]; ring
      have hm_ne_s : m ≠ s := fun hms_eq ↦ by
        have hle_top : Nat.card H₁ ≤ Nat.card PSL(2, k) :=
          Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H₁)
        rw [hH₁_full, natCard_fin_two_of_two_ne_zero k, hcard, ← hms_eq] at hle_top
        change Q * (Q ^ 2 - 1) ≤ Q * (Q ^ 2 - 1) / 2 at hle_top
        have hpos : 0 < Q * (Q ^ 2 - 1) := Nat.mul_pos (by omega) (by nlinarith)
        omega
      obtain ⟨ePGL⟩ := mulEquiv_pgl_of_full_torus p hodd hm hk₀_card hH₁_full hι₀_le
        (hd_full ▸ hT_card) hT_conj
      exact Or.inr ⟨by omega, hm_ne_s, ⟨eH.trans ePGL⟩⟩

end SubfieldRecognition

end Matrix.ProjectiveSpecialLinearGroup

end
