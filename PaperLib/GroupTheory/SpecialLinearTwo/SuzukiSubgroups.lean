/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SpecialLinearTwo.SubfieldSubgroups
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

import PaperLib.GroupTheory.SpecialLinearTwo.Burnside
import PaperLib.GroupTheory.SpecialLinearTwo.CharTwoSubgroups
import PaperLib.GroupTheory.SpecialLinearTwo.DihedralSubgroups
import PaperLib.GroupTheory.SpecialLinearTwo.ParabolicSubfield
import PaperLib.GroupTheory.SpecialLinearTwo.PlatonicSubgroups
import PaperLib.GroupTheory.SpecialLinearTwo.SemisimpleSubgroups
import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Dickson–Suzuki Subgroup Classification of `PSL(2, k)`

This module proves the complete Dickson–Suzuki classification of all subgroups of `PSL(2, k)` over
any finite field `k` of cardinality `q = p ^ s` and arbitrary prime characteristic `p` (both
`p = 2` and odd `p`):

1. **Coprime-order classification (`p ∤ |H|`)**: every subgroup `H ≤ PSL(2, k)` of order coprime
   to `p` either embeds into `DihedralGroup ((q - 1) / d)` or `DihedralGroup ((q + 1) / d)`
   (`d = Nat.gcd 2 (p - 1)`), or is isomorphic to `A_4`, `S_4`, or `A_5`.
2. **Dickson–Suzuki theorem (`subgroup_classification`)**: every subgroup `H ≤ PSL(2, k)` falls
   into one of four classes:
   * a subgroup of `DihedralGroup ((p ^ s - 1) / d)` or `DihedralGroup ((p ^ s + 1) / d)`;
   * a subgroup of a Borel point stabilizer `K ≤ PSL(2, k)` of order `p ^ s * (p ^ s - 1) / d`
     with normal elementary abelian Sylow `p`-subgroup `Q` of exponent `p` and cyclic quotient
     `K ⧸ Q` of order `(p ^ s - 1) / d`;
   * an exceptional Platonic group isomorphic to `A_4`, `S_4`, or `A_5`;
   * a subfield group isomorphic to `PSL(2, k₀)` or (when `2 < p` and `r ≠ s`) `PGL(2, k₀)` for a
     subfield `k₀ ≤ k` of cardinality `p ^ r` with `0 < r` and `r ∣ s`.
3. **Small-field sharpness check**: `PSL(2, k) ≃* alternatingGroup (Fin 4)` whenever
   `Nat.card k = 3` and `CharP k 3`.

## Main declarations

* `Matrix.ProjectiveSpecialLinearGroup.dihedral_or_platonic_of_not_dvd`.
* `Matrix.ProjectiveSpecialLinearGroup.subgroup_classification`.
* `Matrix.ProjectiveSpecialLinearGroup.mulEquiv_alternating_fin_four_of_natCard_eq_three`.

## Source correspondence

* M. Suzuki, *Group Theory I*, Grundlehren der mathematischen Wissenschaften 247, Springer, 1982,
  Ch. 3, Theorem 6.25.

## References

* Barbara Maenhaut, Jeremy Mitchell, Anna Puskas, *An Infinite Family of Connected
  1-Factorisations of Complete 3-Uniform Hypergraphs*, arXiv:2307.13196 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped MatrixGroups
open OnePoint

namespace Matrix.ProjectiveSpecialLinearGroup

/-! ### 1. Coprime-order (`p ∤ |H|`) subgroup classification -/

section CoprimeClassification

private lemma card_stabilizer_eq_of_quotient_eq {G X : Type*} [Group G] [MulAction G X]
    {x y : X} (h : (Quotient.mk'' x : Quotient (MulAction.orbitRel G X)) = Quotient.mk'' y) :
    Nat.card (MulAction.stabilizer G x) = Nat.card (MulAction.stabilizer G y) := by
  obtain ⟨g, rfl⟩ := Quotient.exact h
  have hconj : MulAction.stabilizer G (g • y) =
      (MulAction.stabilizer G y).map (MulAut.conj g).toMonoidHom := by
    ext a
    simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    exact ⟨fun ha ↦ ⟨g⁻¹ * a * g, by rw [mul_smul, mul_smul, ha, inv_smul_smul], by group⟩,
      fun ⟨b, hb, hab⟩ ↦ by rw [← hab, mul_smul, mul_smul, inv_smul_smul, hb]⟩
  rw [hconj]
  exact (Nat.card_congr
    ((MulAction.stabilizer G y).equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).symm

private lemma three_reciprocals_platonic {N a b c : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hab : a ≤ b) (hbc : b ≤ c)
    (hN : 0 < N) (h3c : 3 * c ≤ N)
    (hsum : (1 : ℚ) / a + 1 / b + 1 / c = 1 + 2 / N) :
    (a = 2 ∧ b = 3 ∧ c = 3 ∧ N = 12) ∨
    (a = 2 ∧ b = 3 ∧ c = 4 ∧ N = 24) ∨
    (a = 2 ∧ b = 3 ∧ c = 5 ∧ N = 60) := by
  have hNne : (N : ℚ) ≠ 0 := by positivity
  have hgt1 : (1 : ℚ) < 1 / a + 1 / b + 1 / c := by
    have : (0 : ℚ) < 2 / N := by positivity
    linarith
  have ha2 : a = 2 := by
    have hlt : a < 3 := by
      by_contra hge; push Not at hge
      have h1 : (1 : ℚ) / a ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge)
      have h2 : (1 : ℚ) / b ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans hge hab))
      have h3 : (1 : ℚ) / c ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans hge (le_trans hab hbc)))
      linarith
    omega
  subst ha2
  have hb_cases : b = 2 ∨ b = 3 := by
    have hlt : b < 4 := by
      by_contra hge; push Not at hge
      have h2 : (1 : ℚ) / b ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge)
      have h3 : (1 : ℚ) / c ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans hge hbc))
      have : (1 : ℚ) < 1 / 2 + 1 / b + 1 / c := by simpa using hgt1
      linarith
    omega
  rcases hb_cases with rfl | rfl
  · exfalso
    norm_num at hsum
    have hcne : (c : ℚ) ≠ 0 := by positivity
    have hEq : (N : ℚ) = 2 * (c : ℚ) := by field_simp [hcne, hNne] at hsum; linarith
    have hN2c : N = 2 * c := by exact_mod_cast hEq
    omega
  · have hc_cases : c = 3 ∨ c = 4 ∨ c = 5 := by
      have hlt : c < 6 := by
        by_contra hge; push Not at hge
        have h3 : (1 : ℚ) / c ≤ 1 / 6 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge)
        have : (1 : ℚ) < 1 / 2 + 1 / 3 + 1 / c := by simpa using hgt1
        linarith
      omega
    rcases hc_cases with rfl | rfl | rfl
    · left; refine ⟨rfl, rfl, rfl, ?_⟩
      exact_mod_cast (show (N : ℚ) = 12 by norm_num at hsum; field_simp [hNne] at hsum; linarith)
    · right; left; refine ⟨rfl, rfl, rfl, ?_⟩
      exact_mod_cast (show (N : ℚ) = 24 by norm_num at hsum; field_simp [hNne] at hsum; linarith)
    · right; right; refine ⟨rfl, rfl, rfl, ?_⟩
      exact_mod_cast (show (N : ℚ) = 60 by norm_num at hsum; field_simp [hNne] at hsum; linarith)

private lemma exists_sorted_triple_of_card_three {α : Type*} [Fintype α] (h3 : Fintype.card α = 3)
    (f : α → ℕ) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ x : α, x = a ∨ x = b ∨ x = c) ∧
      f a ≤ f b ∧ f b ≤ f c := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq h3
  have hfin : ∀ x y z : α, x ≠ y → x ≠ z → y ≠ z → (∀ w : α, w = x ∨ w = y ∨ w = z) →
      ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ w : α, w = a ∨ w = b ∨ w = c) ∧
        f a ≤ f b ∧ f b ≤ f c := by
    intro x y z hxy hxz hyz hall
    rcases le_total (f x) (f y) with h1 | h1
    · rcases le_total (f y) (f z) with h2 | h2
      · exact ⟨x, y, z, hxy, hxz, hyz, hall, h1, h2⟩
      · rcases le_total (f x) (f z) with h3' | h3'
        · exact ⟨x, z, y, hxz, hxy, hyz.symm, fun w ↦ by
            rcases hall w with rfl | rfl | rfl <;> simp, h3', h2⟩
        · exact ⟨z, x, y, hxz.symm, hyz.symm, hxy, fun w ↦ by
            rcases hall w with rfl | rfl | rfl <;> simp, h3', h1⟩
    · rcases le_total (f x) (f z) with h2 | h2
      · exact ⟨y, x, z, hxy.symm, hyz, hxz, fun w ↦ by
          rcases hall w with rfl | rfl | rfl <;> simp, h1, h2⟩
      · rcases le_total (f y) (f z) with h3' | h3'
        · exact ⟨y, z, x, hyz, hxy.symm, hxz.symm, fun w ↦ by
            rcases hall w with rfl | rfl | rfl <;> simp, h3', h2⟩
        · exact ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm, fun w ↦ by
            rcases hall w with rfl | rfl | rfl <;> simp, h3', h1⟩
  refine hfin (e.symm 0) (e.symm 1) (e.symm 2)
    (fun h ↦ by have := e.symm.injective h; revert this; decide)
    (fun h ↦ by have := e.symm.injective h; revert this; decide)
    (fun h ↦ by have := e.symm.injective h; revert this; decide) fun w ↦ ?_
  have hw := e.symm_apply_apply w
  have hlt : (e w).val < 3 := (e w).isLt
  rcases (show (e w).val = 0 ∨ (e w).val = 1 ∨ (e w).val = 2 by omega) with h' | h' | h'
  · left; rw [← hw]; exact congrArg e.symm (Fin.ext h')
  · right; left; rw [← hw]; exact congrArg e.symm (Fin.ext h')
  · right; right; rw [← hw]; exact congrArg e.symm (Fin.ext h')

private lemma platonic_of_three_orbits_fixedBy_two {G S : Type*} [Group G] [Fintype G] [Finite S]
    [MulAction G S]
    (hfix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy S g) = 2)
    (hidx_gt : ∀ x : S, 2 < (MulAction.stabilizer G x).index)
    (hact : ∀ x : S, ∃ g : G, g ≠ 1 ∧ g • x = x)
    (hG2 : 2 ≤ Fintype.card G) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) ∨
    Nonempty (G ≃* Equiv.Perm (Fin 4)) ∨
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let Ω := Quotient (MulAction.orbitRel G S)
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hform := Matrix.SpecialLinearGroup.burnside_generalized_orbit_formula (G := G) (X := S)
    ∅ (by simp) (by simp) (fun g hg _ ↦ hfix2 g hg)
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hform
  have hstab_ge2 : ∀ ω : Ω, 2 ≤ Nat.card (MulAction.stabilizer G ω.out) := fun ω ↦ by
    obtain ⟨g, hg1, hgx⟩ := hact ω.out
    have : Nontrivial (MulAction.stabilizer G ω.out) :=
      ⟨⟨1, one_mem _⟩, ⟨g, hgx⟩, fun h ↦ hg1 (congrArg Subtype.val h).symm⟩
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have h3m_le : ∀ ω : Ω, 3 * Nat.card (MulAction.stabilizer G ω.out) ≤ Fintype.card G := fun ω ↦ by
    have hmul := Subgroup.card_mul_index (MulAction.stabilizer G ω.out)
    rw [Nat.card_eq_fintype_card (α := G)] at hmul
    have := hidx_gt ω.out
    nlinarith
  have hΩ_le3 : Fintype.card Ω ≤ 3 := by
    have hsum_ge : (Fintype.card Ω : ℚ) / 2 ≤
        ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) := by
      calc (Fintype.card Ω : ℚ) / 2 = ∑ _ω : Ω, (1 / 2 : ℚ) := by simp [div_eq_mul_inv]
        _ ≤ _ := Finset.sum_le_sum fun ω _ ↦ by
            have h2 : (2 : ℚ) ≤ Nat.card (MulAction.stabilizer G ω.out) := by
              exact_mod_cast hstab_ge2 ω
            linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) h2]
    have hpos : (0 : ℚ) < 2 / (Fintype.card G : ℚ) := by positivity
    have : Fintype.card Ω < 4 := by exact_mod_cast (show (Fintype.card Ω : ℚ) < 4 by linarith)
    omega
  have hΩ_ge2 : 2 ≤ Fintype.card Ω := by
    by_contra hlt; push Not at hlt
    have hsum_lt : ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) < 1 := by
      rcases (show Fintype.card Ω = 0 ∨ Fintype.card Ω = 1 by omega) with h0 | h1
      · have _ : IsEmpty Ω := Fintype.card_eq_zero_iff.mp h0
        simp
      · obtain ⟨ω₀, hω₀⟩ := Fintype.card_eq_one_iff.mp h1
        have huniv : (Finset.univ : Finset Ω) = {ω₀} := by
          ext ω; simp [hω₀ ω]
        rw [huniv, Finset.sum_singleton]
        have : (0 : ℚ) < 1 / (Nat.card (MulAction.stabilizer G ω₀.out) : ℚ) := by
          have : 0 < Nat.card (MulAction.stabilizer G ω₀.out) := by have := hstab_ge2 ω₀; omega
          positivity
        linarith
    have h2div : (2 : ℚ) / (Fintype.card G : ℚ) ≤ 1 := by
      have hG2q : (2 : ℚ) ≤ Fintype.card G := by exact_mod_cast hG2
      exact (div_le_one (by positivity)).mpr hG2q
    linarith
  have hΩ_ne2 : Fintype.card Ω ≠ 2 := by
    intro h2
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq h2
    have hsum2 : ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) =
        (1 - 1 / (Nat.card (MulAction.stabilizer G (e.symm 0).out) : ℚ)) +
          (1 - 1 / (Nat.card (MulAction.stabilizer G (e.symm 1).out) : ℚ)) := by
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
    rw [hsum2] at hform
    have hlt0 : (1 : ℚ) / Fintype.card G <
        1 / (Nat.card (MulAction.stabilizer G (e.symm 0).out) : ℚ) :=
      one_div_lt_one_div_of_lt (by have := hstab_ge2 (e.symm 0); positivity)
        (by have := h3m_le (e.symm 0); have := hstab_ge2 (e.symm 0); exact_mod_cast (by omega))
    have hlt1 : (1 : ℚ) / Fintype.card G <
        1 / (Nat.card (MulAction.stabilizer G (e.symm 1).out) : ℚ) :=
      one_div_lt_one_div_of_lt (by have := hstab_ge2 (e.symm 1); positivity)
        (by have := h3m_le (e.symm 1); have := hstab_ge2 (e.symm 1); exact_mod_cast (by omega))
    linarith [show (2 : ℚ) / Fintype.card G = 1 / Fintype.card G + 1 / Fintype.card G by ring]
  have hΩ3 : Fintype.card Ω = 3 := by omega
  obtain ⟨ω₀, ω₁, ω₂, h01, h02, h12, hall, hle01, hle12⟩ :=
    exists_sorted_triple_of_card_three hΩ3 fun ω : Ω ↦ Nat.card (MulAction.stabilizer G ω.out)
  set m₀ := Nat.card (MulAction.stabilizer G ω₀.out)
  set m₁ := Nat.card (MulAction.stabilizer G ω₁.out)
  set m₂ := Nat.card (MulAction.stabilizer G ω₂.out)
  have huniv3 : (Finset.univ : Finset Ω) = {ω₀, ω₁, ω₂} := by
    ext ω; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall ω
  have hsum3 : ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) =
      3 - (1 / (m₀ : ℚ) + 1 / (m₁ : ℚ) + 1 / (m₂ : ℚ)) := by
    rw [huniv3, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]; ring
  rw [hsum3] at hform
  have hrecip : (1 : ℚ) / m₀ + 1 / m₁ + 1 / m₂ = 1 + 2 / Fintype.card G := by linarith
  have hstab_mem : ∀ y : S, Nat.card (MulAction.stabilizer G y) = m₀ ∨
      Nat.card (MulAction.stabilizer G y) = m₁ ∨ Nat.card (MulAction.stabilizer G y) = m₂ := by
    intro y
    rcases hall (Quotient.mk'' y) with h | h | h
    · left; exact card_stabilizer_eq_of_quotient_eq (h.trans (Quotient.out_eq ω₀).symm)
    · right; left; exact card_stabilizer_eq_of_quotient_eq (h.trans (Quotient.out_eq ω₁).symm)
    · right; right; exact card_stabilizer_eq_of_quotient_eq (h.trans (Quotient.out_eq ω₂).symm)
  rcases three_reciprocals_platonic (hstab_ge2 ω₀) (hstab_ge2 ω₁) (hstab_ge2 ω₂) hle01 hle12
      Fintype.card_pos (h3m_le ω₂) hrecip with
    ⟨hm₀, hm₁, hm₂, hG12⟩ | ⟨hm₀, hm₁, hm₂, hG24⟩ | ⟨hm₀, hm₁, hm₂, hG60⟩
  · left
    have hG_nat : Nat.card G = 12 := by rw [Nat.card_eq_fintype_card, hG12]
    have horb4 : Nat.card (MulAction.orbit G ω₁.out) = 4 := by
      have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G ω₁.out
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hm₁, hG12] at hos; omega
    refine Equiv.Perm.mulEquiv_alternating_fin_four_of_card_twelve_orbit_four hG_nat horb4
      fun g hg1 ↦ ?_
    have hle : Nat.card (MulAction.fixedBy (MulAction.orbit G ω₁.out) g) ≤
        Nat.card (MulAction.fixedBy S g) :=
      Nat.card_le_card_of_injective
        (fun x ↦ ⟨x.val.val, congrArg Subtype.val x.property⟩)
        (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
    exact hle.trans (hfix2 g hg1).le
  · right; left
    have hG_nat : Nat.card G = 24 := by rw [Nat.card_eq_fintype_card, hG24]
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hfact3 : (Nat.card G).factorization 3 = 1 := by
      rw [hG_nat, show (24 : ℕ) = 3 ^ 1 * 8 by decide,
        Nat.factorization_mul (by decide) (by decide), add_apply,
        Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hSyl3_card : ∀ P : Sylow 3 G, Nat.card P = 3 := fun P ↦ by
      rw [P.card_eq_multiplicity, hfact3, pow_one]
    let O₁ := MulAction.orbit G ω₁.out
    have hO₁_card : Nat.card O₁ = 8 := by
      have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G ω₁.out
      rw [← Nat.card_eq_fintype_card (α := O₁),
        ← Nat.card_eq_fintype_card (α := MulAction.stabilizer G ω₁.out),
        hm₁, hG24] at hos
      omega
    have hO₁_stab : ∀ y : O₁, Nat.card (MulAction.stabilizer G y.val) = 3 := fun ⟨y, g, hg⟩ ↦ by
      rw [← hm₁]
      exact card_stabilizer_eq_of_quotient_eq (Quotient.sound ⟨g, hg⟩)
    let f : O₁ → Sylow 3 G := fun y ↦
      Sylow.ofCard (MulAction.stabilizer G y.val) (by rw [hO₁_stab y, hfact3, pow_one])
    have hfiber : ∀ P : Sylow 3 G, Fintype.card {y : O₁ // f y = P} = 2 := fun P ↦ by
      have hnt : Nontrivial P := by
        rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, hSyl3_card P]
        decide
      obtain ⟨g, hg1⟩ := exists_ne (1 : P)
      have hg_ne : (g : G) ≠ 1 := fun h ↦ hg1 (Subtype.ext h)
      have hg_ord : orderOf (g : G) = 3 := by
        have hdvd : orderOf (g : G) ∣ 3 := by
          have h1 : orderOf (g : G) = orderOf g :=
            Subgroup.orderOf_coe (H := (P : Subgroup G)) g
          have h2 : orderOf g ∣ Nat.card P := orderOf_dvd_natCard g
          rw [hSyl3_card P] at h2
          exact dvd_trans (dvd_of_eq h1) h2
        exact (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left
          (mt orderOf_eq_one_iff.mp hg_ne)
      have hP_eq_zp : (P : Subgroup G) = Subgroup.zpowers (g : G) :=
        (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr g.property)
          (by rw [Nat.card_zpowers, hg_ord, hSyl3_card P])).symm
      have heq : {y : O₁ // f y = P} ≃ MulAction.fixedBy S (g : G) :=
        Equiv.ofBijective
          (fun y ↦ ⟨y.val.val, by
            have hst : MulAction.stabilizer G y.val.val = (P : Subgroup G) :=
              congrArg (fun Q : Sylow 3 G ↦ (Q : Subgroup G)) y.property
            have hmem : (g : G) ∈ MulAction.stabilizer G y.val.val := by rw [hst]; exact g.property
            exact hmem⟩)
          ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)), fun ⟨z, hz⟩ ↦ by
            have h3dvd : 3 ∣ Nat.card (MulAction.stabilizer G z) := by
              have hord : orderOf (g : G) = orderOf (⟨(g : G), hz⟩ : MulAction.stabilizer G z) :=
                Subgroup.orderOf_coe (H := MulAction.stabilizer G z) ⟨(g : G), hz⟩
              have hdvd := orderOf_dvd_natCard (⟨(g : G), hz⟩ : MulAction.stabilizer G z)
              exact dvd_trans (dvd_of_eq (hg_ord.symm.trans hord)) hdvd
            have hzO₁ : z ∈ O₁ := by
              rcases hall (Quotient.mk'' z) with h0 | h1 | h2
              · exfalso
                have hst := card_stabilizer_eq_of_quotient_eq (h0.trans (Quotient.out_eq ω₀).symm)
                rw [hst] at h3dvd; rw [show Nat.card (MulAction.stabilizer G ω₀.out) = 2 from hm₀]
                  at h3dvd
                revert h3dvd; decide
              · exact Quotient.exact (h1.trans (Quotient.out_eq ω₁).symm)
              · exfalso
                have hst := card_stabilizer_eq_of_quotient_eq (h2.trans (Quotient.out_eq ω₂).symm)
                rw [hst] at h3dvd; rw [show Nat.card (MulAction.stabilizer G ω₂.out) = 4 from hm₂]
                  at h3dvd
                revert h3dvd; decide
            refine ⟨⟨⟨z, hzO₁⟩, Sylow.ext ?_⟩, rfl⟩
            change MulAction.stabilizer G z = (P : Subgroup G)
            refine (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm
            · rw [hP_eq_zp, Subgroup.zpowers_le]; exact hz
            · rw [hSyl3_card P, hO₁_stab ⟨z, hzO₁⟩]⟩
      rw [Fintype.card_congr heq, ← Nat.card_eq_fintype_card, hfix2 (g : G) hg_ne]
    have hsyl4 : Nat.card (Sylow 3 G) = 4 := by
      let _ : Fintype (Sylow 3 G) := Fintype.ofFinite (Sylow 3 G)
      have hsum : Fintype.card O₁ = ∑ P : Sylow 3 G, Fintype.card {y : O₁ // f y = P} := by
        rw [← Fintype.card_sigma]
        exact Fintype.card_congr ((Equiv.sigmaFiberEquiv f).symm)
      simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, hO₁_card] at hsum
      omega
    refine Equiv.Perm.mulEquiv_perm_fin_four_of_card_twenty_four_sylow_three hG_nat hsyl4 ?_
    intro z hz2 hzC
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 G))
    obtain ⟨g, hg3⟩ := exists_prime_orderOf_dvd_card' (G := P) 3 ⟨1, by rw [hSyl3_card P, mul_one]⟩
    have hgG : orderOf (g : G) = 3 := (Subgroup.orderOf_coe (H := (P : Subgroup G)) g).trans hg3
    have hcomm : Commute z (g : G) := (Subgroup.mem_center_iff.mp hzC (g : G)).symm
    have hord6 : orderOf (z * (g : G)) = 6 := by
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hz2, hgG]; decide), hz2, hgG]
    have hne1 : z * (g : G) ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hord6; omega
    have hpos : 0 < Nat.card (MulAction.fixedBy S (z * (g : G))) := by rw [hfix2 _ hne1]; decide
    obtain ⟨⟨y, hy⟩⟩ := Nat.card_pos_iff.mp hpos
    have h6dvd : 6 ∣ Nat.card (MulAction.stabilizer G y) := by
      have hord : orderOf (z * (g : G)) =
          orderOf (⟨z * (g : G), hy⟩ : MulAction.stabilizer G y) :=
        Subgroup.orderOf_coe (H := MulAction.stabilizer G y) ⟨z * (g : G), hy⟩
      have hdvd := orderOf_dvd_natCard (⟨z * (g : G), hy⟩ : MulAction.stabilizer G y)
      exact dvd_trans (dvd_of_eq (hord6.symm.trans hord)) hdvd
    rcases hstab_mem y with h | h | h <;> rw [h] at h6dvd
    · rw [show m₀ = 2 from hm₀] at h6dvd; revert h6dvd; decide
    · rw [show m₁ = 3 from hm₁] at h6dvd; revert h6dvd; decide
    · rw [show m₂ = 4 from hm₂] at h6dvd; revert h6dvd; decide
  · right; right
    have hG_nat : Nat.card G = 60 := by rw [Nat.card_eq_fintype_card, hG60]
    refine Equiv.Perm.mulEquiv_alternating_fin_five_of_card_sixty_prime_orders hG_nat fun g hg1 ↦ ?_
    have hpos : 0 < Nat.card (MulAction.fixedBy S g) := by rw [hfix2 g hg1]; decide
    obtain ⟨⟨y, hy⟩⟩ := Nat.card_pos_iff.mp hpos
    have hdvd : orderOf g ∣ Nat.card (MulAction.stabilizer G y) := by
      have hord : orderOf g = orderOf (⟨g, hy⟩ : MulAction.stabilizer G y) :=
        Subgroup.orderOf_coe (H := MulAction.stabilizer G y) ⟨g, hy⟩
      exact dvd_trans (dvd_of_eq hord)
        (orderOf_dvd_natCard (⟨g, hy⟩ : MulAction.stabilizer G y))
    have hne1 : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp hg1
    rcases hstab_mem y with h | h | h <;> rw [h] at hdvd
    · rw [show m₀ = 2 from hm₀] at hdvd
      exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hne1)
    · rw [show m₁ = 3 from hm₁] at hdvd
      exact Or.inr (Or.inl ((Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left hne1))
    · rw [show m₂ = 5 from hm₂] at hdvd
      exact Or.inr (Or.inr ((Nat.dvd_prime Nat.prime_five).mp hdvd |>.resolve_left hne1))

/-- **Coprime-order subgroup classification in `PSL(2, k)`.** Over any finite field `k` of
cardinality `p ^ s` and prime characteristic `p`, every subgroup `H ≤ PSL(2, k)` with
`¬ p ∣ Nat.card H` either embeds into `DihedralGroup ((p ^ s - 1) / d)` or
`DihedralGroup ((p ^ s + 1) / d)` (`d = Nat.gcd 2 (p - 1)`), or is isomorphic to `A_4`, `S_4`, or
`A_5`. -/
theorem dihedral_or_platonic_of_not_dvd {k : Type*} [Field k] [Finite k]
    (p s : ℕ) [hp : Fact p.Prime] [CharP k p] (hcard : Nat.card k = p ^ s)
    {H : Subgroup PSL(2, k)} (hpH : ¬ p ∣ Nat.card H) :
    let d := Nat.gcd 2 (p - 1)
    ((∃ D : Subgroup (DihedralGroup ((p ^ s - 1) / d)), Nonempty (H ≃* D)) ∨
      (∃ D : Subgroup (DihedralGroup ((p ^ s + 1) / d)), Nonempty (H ≃* D))) ∨
    (Nonempty (H ≃* alternatingGroup (Fin 4)) ∨
      Nonempty (H ≃* Equiv.Perm (Fin 4)) ∨
      Nonempty (H ≃* alternatingGroup (Fin 5))) := by
  intro d
  classical
  let L := AlgebraicClosure k
  let ιPSL := TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k L)
  let _ : Fintype H := Fintype.ofFinite H
  by_cases hH1 : Nat.card H = 1
  · left
    have hfix : ∀ g ∈ (⊤ : Subgroup H), ιPSL (g : PSL(2, k)) • (∞ : OnePoint L) = ∞ := by
      intro g _
      have hg1 : g = 1 := by
        have hdvd : orderOf g ∣ 1 := hH1 ▸ orderOf_dvd_natCard g
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)
      rw [hg1, Subgroup.coe_one, map_one, one_smul]
    exact exists_dihedral_of_stab_index_le_two_algClosure p s hcard (C := ⊤)
      (by rw [Subgroup.index_top]; decide)
      (by rwa [Subgroup.card_top]) hfix
  · have hH_ge2 : 2 ≤ Fintype.card H := by
      have hpos : 0 < Nat.card H := Nat.card_pos
      rw [← Nat.card_eq_fintype_card]; omega
    have hfix2_L : ∀ g : H, g ≠ 1 → Nat.card (MulAction.fixedBy (OnePoint L) (ιPSL g.val)) = 2 := by
      intro g hg1
      have hgpsl : (g : PSL(2, k)) ≠ 1 := fun h ↦ hg1 (Subtype.ext h)
      have hgp_ne : (g : PSL(2, k)) ^ p ≠ 1 := fun hgp ↦ by
        have hg_p : g ^ p = 1 := Subtype.ext hgp
        have hord : orderOf g = p :=
          (Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one hg_p) |>.resolve_left
            (mt orderOf_eq_one_iff.mp hg1)
        exact hpH (hord ▸ orderOf_dvd_natCard g)
      exact (natCard_fixedBy_algClosure_of_charP p hgpsl).2 hgp_ne
    let S : Set (OnePoint L) := {x : OnePoint L | ∃ g : H, g ≠ 1 ∧ ιPSL g.val • x = x}
    have hS_fin : S.Finite := by
      have hsub : S ⊆ ⋃ g ∈ ({g : H | g ≠ 1} : Set H),
          MulAction.fixedBy (OnePoint L) (ιPSL g.val) := by
        intro x ⟨g, hg1, hgx⟩; exact Set.mem_biUnion hg1 hgx
      refine Set.Finite.subset (Set.Finite.biUnion (Set.toFinite _) fun g hg ↦ ?_) hsub
      exact Set.finite_of_ncard_pos (by rw [← Nat.card_coe_set_eq, hfix2_L g hg]; decide)
    let _ : Finite S := hS_fin.to_subtype
    let _ : MulAction H S :=
      { smul := fun g x ↦ ⟨ιPSL g.val • x.val, by
          obtain ⟨h, hh1, hhx⟩ := x.property
          refine ⟨g * h * g⁻¹, fun h1 ↦ hh1 (by
            calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
              _ = 1 := by rw [h1]; group), ?_⟩
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_smul,
            inv_smul_smul, hhx]⟩
        one_smul := fun x ↦ Subtype.ext (by change ιPSL (1 : H).val • x.val = x.val; simp)
        mul_smul := fun g₁ g₂ x ↦ Subtype.ext (by
          change ιPSL (g₁ * g₂ : H).val • x.val = ιPSL g₁.val • ιPSL g₂.val • x.val
          simp [mul_smul]) }
    have hS_fix2 : ∀ g : H, g ≠ 1 → Nat.card (MulAction.fixedBy S g) = 2 := fun g hg1 ↦ by
      have heq : MulAction.fixedBy S g ≃ MulAction.fixedBy (OnePoint L) (ιPSL g.val) :=
        Equiv.ofBijective
          (fun x : MulAction.fixedBy S g ↦
            (⟨x.val.val, congrArg Subtype.val x.property⟩ : MulAction.fixedBy (OnePoint L)
                (ιPSL g.val)))
          ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
           fun ⟨x, hx⟩ ↦ ⟨⟨⟨x, g, hg1, hx⟩, Subtype.ext hx⟩, rfl⟩⟩
      rw [Nat.card_congr heq, hfix2_L g hg1]
    by_cases hex : ∃ x : S, (MulAction.stabilizer H x).index ≤ 2
    · left
      obtain ⟨x, hidx⟩ := hex
      refine exists_dihedral_of_stab_index_le_two_algClosure p s hcard hidx
        (fun hpdvd ↦ hpH (dvd_trans hpdvd (Subgroup.card_subgroup_dvd_card _))) (x₀ := x.val) ?_
      intro g hg; exact congrArg Subtype.val hg
    · right
      push Not at hex
      exact platonic_of_three_orbits_fixedBy_two hS_fix2 hex
        (fun x ↦ let ⟨g, hg1, hgx⟩ := x.property; ⟨g, hg1, Subtype.ext hgx⟩) hH_ge2

end CoprimeClassification

/-! ### 2. Parabolic Burnside reduction and Suzuki's Theorem 6.25 -/

section SuzukiClassification

private lemma onePoint_map_fix_iff {k L : Type*} [Field k] [Field L]
    [DecidableEq k] [DecidableEq L] (f : k →+* L) (g : PSL(2, k)) (x : OnePoint k) :
    TauCeti.SpecialLinear.projectiveMap 2 f g • OnePoint.map f x = OnePoint.map f x ↔
      g • x = x := by
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
  rw [TauCeti.SpecialLinear.projectiveMap_mk]
  induction x using OnePoint.rec with
  | infty =>
    change (Matrix.SpecialLinearGroup.map f M : PSL(2, L)) • (∞ : OnePoint L) = ∞ ↔
      (M : PSL(2, k)) • (∞ : OnePoint k) = ∞
    rw [mk_smul_infty_eq_infty_iff, mk_smul_infty_eq_infty_iff]
    simp [Matrix.SpecialLinearGroup.map_apply_coe]
  | coe a =>
    change (Matrix.SpecialLinearGroup.map f M : PSL(2, L)) • (f a : OnePoint L) =
        (f a : OnePoint L) ↔ (M : PSL(2, k)) • (a : OnePoint k) = (a : OnePoint k)
    rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite, OnePoint.pslMk_smul,
      OnePoint.smul_some_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
      Matrix.map_apply]
    by_cases hden : (M : Matrix (Fin 2) (Fin 2) k) 1 0 * a +
        (M : Matrix (Fin 2) (Fin 2) k) 1 1 = 0
    · have hdenL : f ((M : Matrix (Fin 2) (Fin 2) k) 1 0) * f a +
          f ((M : Matrix (Fin 2) (Fin 2) k) 1 1) = 0 := by
        rw [← map_mul, ← map_add, hden, map_zero]
      simp [hden, hdenL]
    · have hdenL : f ((M : Matrix (Fin 2) (Fin 2) k) 1 0) * f a +
          f ((M : Matrix (Fin 2) (Fin 2) k) 1 1) ≠ 0 := by
        rw [← map_mul, ← map_add]; exact (map_ne_zero f).mpr hden
      simp only [hdenL, hden, ↓reduceIte, OnePoint.coe_eq_coe]
      rw [← map_mul, ← map_add, ← map_mul, ← map_add, ← map_div₀]
      exact f.injective.eq_iff

private lemma diophantine_parabolic_burnside_sharp {Q d₀ n_p s₁ : ℕ}
    (hQ3 : 3 ≤ Q) (hd_pos : 0 < d₀) (hd_dvd : d₀ ∣ Q - 1)
    (hnp_ge : Q + 1 ≤ n_p) (hs2 : 2 ≤ s₁)
    (heq : n_p * d₀ * Q = s₁ * (n_p * (Q - 2) + 2)) :
    (n_p = Q + 1 ∧ (2 * d₀ = Q - 1 ∨ d₀ = Q - 1)) ∨
    (Q = 3 ∧ d₀ = 2 ∧ n_p = 10 ∧ s₁ = 5) := by
  have hs_gt_d : d₀ < s₁ := by
    by_contra hle; push Not at hle
    have h1 : s₁ * (n_p * (Q - 2) + 2) ≤ d₀ * (n_p * (Q - 2) + 2) := Nat.mul_le_mul_right _ hle
    have h3 : n_p * (Q - 2) + 2 < n_p * Q := by
      have : n_p * (Q - 2) + 2 * n_p = n_p * Q := by zify [show 2 ≤ Q by omega]; ring
      omega
    have h4 : d₀ * (n_p * (Q - 2) + 2) < d₀ * (n_p * Q) := Nat.mul_lt_mul_of_pos_left h3 hd_pos
    have h2 : n_p * d₀ * Q = d₀ * (n_p * Q) := by ring
    omega
  have hdQ_gt : s₁ * (Q - 2) < d₀ * Q := by
    have h1 : s₁ * n_p * (Q - 2) < n_p * d₀ * Q := by
      have : s₁ * (n_p * (Q - 2) + 2) = s₁ * n_p * (Q - 2) + 2 * s₁ := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left (show n_p * (s₁ * (Q - 2)) < n_p * (d₀ * Q) by nlinarith)
  have h2d_ge : Q - 1 ≤ 2 * d₀ := by
    have h2 : (d₀ + 1) * (Q - 2) < d₀ * Q :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hs_gt_d) hdQ_gt
    zify [show 2 ≤ Q by omega, show 1 ≤ Q by omega] at h2 ⊢; linarith
  obtain ⟨c, hc⟩ := hd_dvd
  have hc_cases : c = 1 ∨ c = 2 := by
    have hc_pos : 0 < c := by
      by_contra h0; have : c = 0 := by omega
      rw [this, mul_zero] at hc; omega
    have hc_lt : c < 3 := by
      by_contra hge; push Not at hge
      have : 3 * d₀ ≤ d₀ * c := by nlinarith
      omega
    omega
  rcases hc_cases with rfl | rfl
  · have hd_eq : d₀ = Q - 1 := by omega
    by_cases hQ3_eq : Q = 3
    · have hd2 : d₀ = 2 := by omega
      rw [hQ3_eq, hd2] at heq; simp only [Nat.reduceSub, mul_one] at heq
      have hs_lt : s₁ < 6 := by nlinarith
      rcases (show s₁ = 3 ∨ s₁ = 4 ∨ s₁ = 5 by omega) with rfl | rfl | rfl
      · omega
      · left; exact ⟨by omega, Or.inr hd_eq⟩
      · right; exact ⟨hQ3_eq, hd2, by omega, rfl⟩
    · have hQ4 : 4 ≤ Q := by omega
      have hs_lt : s₁ < d₀ + 3 := by
        by_contra hge; push Not at hge
        have h1 : (d₀ + 3) * (Q - 2) ≤ s₁ * (Q - 2) := Nat.mul_le_mul_right _ hge
        have h2 : d₀ * Q ≤ (d₀ + 3) * (Q - 2) := by
          zify [show 2 ≤ Q by omega, show 1 ≤ Q by omega] at hd_eq hQ4 ⊢; rw [hd_eq]; nlinarith
        omega
      rcases (show s₁ = d₀ + 1 ∨ s₁ = d₀ + 2 by omega) with hs1 | hs2'
      · exfalso
        have hQ_s : s₁ = Q := by omega
        rw [hQ_s, hd_eq] at heq
        zify [show 2 ≤ Q by omega, show 1 ≤ Q by omega] at heq hnp_ge; nlinarith
      · left
        have hQ1_s : s₁ = Q + 1 := by omega
        refine ⟨?_, Or.inr hd_eq⟩
        rw [hQ1_s, hd_eq] at heq
        zify [show 2 ≤ Q by omega, show 1 ≤ Q by omega] at heq ⊢; nlinarith
  · have h2d_eq : 2 * d₀ = Q - 1 := by omega
    have hs_eq : s₁ = d₀ + 1 := by
      by_contra hne
      have h1 : (d₀ + 2) * (Q - 2) ≤ s₁ * (Q - 2) := Nat.mul_le_mul_right _ (by omega)
      have h2 : d₀ * Q ≤ (d₀ + 2) * (Q - 2) := by
        zify [show 2 ≤ Q by omega, show 1 ≤ Q by omega] at h2d_eq ⊢; nlinarith
      omega
    left
    refine ⟨?_, Or.inl h2d_eq⟩
    rw [hs_eq] at heq
    zify [show 2 ≤ Q by omega, show 1 ≤ Q by omega] at heq h2d_eq ⊢; nlinarith

private lemma inv_conj_pow {G : Type*} [Group G] (g x : G) (n : ℕ) :
    (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ]; group

private lemma parabolic_sylow_geometry {k : Type*} [Field k] [Finite k] [DecidableEq k]
    (p s : ℕ) [hp : Fact p.Prime] [CharP k p] (hcard : Nat.card k = p ^ s)
    {H : Subgroup PSL(2, k)} (hpH : p ∣ Nat.card H) :
    let m := (Nat.card H).factorization p
    ∃ fp : Sylow p H → OnePoint k,
      0 < m ∧
      (∀ P : Sylow p H, Nat.card P = p ^ m) ∧
      (∀ (P : Sylow p H), ∀ g ∈ (P : Subgroup H), (g : PSL(2, k)) ≠ 1 →
        (g : PSL(2, k)) ^ p = 1 ∧ ∀ y : OnePoint k, (g : PSL(2, k)) • y = y ↔ y = fp P) ∧
      Function.Injective fp ∧
      (∀ P₁ P₂ : Sylow p H, P₁ ≠ P₂ → Disjoint (P₁ : Subgroup H) (P₂ : Subgroup H)) ∧
      (∀ (g : H) (P : Sylow p H), fp (g • P) = g.val • fp P) ∧
      (∀ P : Sylow p H,
        MulAction.stabilizer H (fp P) = Subgroup.normalizer ((P : Subgroup H) : Set H)) := by
  intro m
  classical
  let _ : Fintype H := Fintype.ofFinite H
  have hm_pos : 0 < m := hp.out.factorization_pos_of_dvd Nat.card_pos.ne' hpH
  have hSyl_card : ∀ P : Sylow p H, Nat.card P = p ^ m := fun P ↦ P.card_eq_multiplicity
  have hSyl_nt : ∀ P : Sylow p H, Nontrivial P := fun P ↦ by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, hSyl_card P]
    exact Nat.one_lt_pow hm_pos.ne' hp.out.one_lt
  have hSyl_fp : ∀ P : Sylow p H, ∃ x : OnePoint k,
      ∀ g ∈ (P : Subgroup H), (g : PSL(2, k)) ≠ 1 →
        (g : PSL(2, k)) ^ p = 1 ∧ ∀ y : OnePoint k, (g : PSL(2, k)) • y = y ↔ y = x := by
    intro P
    obtain ⟨σ, hσ⟩ := exists_conj_le_upperUnipotent_of_isPGroup_anyChar p (P.isPGroup.map H.subtype)
    refine ⟨σ • (∞ : OnePoint k), fun g hgP hg1 ↦ ?_⟩
    have hmem : σ⁻¹ * (g : PSL(2, k)) * σ ∈ upperUnipotent k := by
      have h1 : (MulAut.conj σ⁻¹) (g : PSL(2, k)) ∈
          ((P : Subgroup H).map H.subtype).map (MulAut.conj σ⁻¹).toMonoidHom :=
        Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ hgP)
      simpa [MulAut.conj_apply] using hσ h1
    obtain ⟨c, hc⟩ := mem_upperUnipotent_iff.mp hmem
    have hgp : (g : PSL(2, k)) ^ p = 1 := by
      have hcp : upperRightHom c ^ p = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero k p, zero_mul,
          AddChar.map_zero_eq_one]
      have hconj_p : (σ⁻¹ * (g : PSL(2, k)) * σ) ^ p = 1 := by rw [← hc, hcp]
      have h1 : σ⁻¹ * (g : PSL(2, k)) ^ p * σ = 1 := by
        rwa [inv_conj_pow σ (g : PSL(2, k)) p] at hconj_p
      calc (g : PSL(2, k)) ^ p = σ * (σ⁻¹ * (g : PSL(2, k)) ^ p * σ) * σ⁻¹ := by group
        _ = 1 := by rw [h1]; group
    have hfix : (g : PSL(2, k)) • (σ • (∞ : OnePoint k)) = σ • (∞ : OnePoint k) := by
      have hge : (g : PSL(2, k)) = σ * upperRightHom c * σ⁻¹ := by rw [hc]; group
      rw [hge, mul_smul, mul_smul, inv_smul_smul, upperRightHom_smul_infty]
    obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_fixedPoint_of_pow_char_eq_one p hg1 hgp
    have hx₀_eq : σ • (∞ : OnePoint k) = x₀ := huniq _ hfix
    exact ⟨hgp, fun y ↦ ⟨fun hy ↦ (huniq y hy).trans hx₀_eq.symm, fun hy ↦ hy ▸ hfix⟩⟩
  choose fp hfp using hSyl_fp
  have hfp_inj : Function.Injective fp := by
    intro P₁ P₂ hEq
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, k) (∞ : OnePoint k) (fp P₁)
    have hle_U : ∀ P : Sylow p H, fp P = fp P₁ →
        ((P : Subgroup H).map H.subtype).map (MulAut.conj σ⁻¹).toMonoidHom ≤
          upperUnipotent k := by
      intro P hPfp
      rintro _ ⟨_, ⟨g, hgP, rfl⟩, rfl⟩
      by_cases hg1 : (g : PSL(2, k)) = 1
      · simp [hg1]
      · have hpr := hfp P g hgP hg1
        have hne : σ⁻¹ * g.val * σ ≠ 1 := fun h ↦ hg1 <| by
          calc g.val = σ * (σ⁻¹ * g.val * σ) * σ⁻¹ := by group
            _ = 1 := by rw [h]; group
        have hpow : (σ⁻¹ * g.val * σ) ^ p = 1 := by
          rw [inv_conj_pow σ g.val p, hpr.1]; group
        have hinf : (σ⁻¹ * g.val * σ) • (∞ : OnePoint k) = ∞ := by
          rw [mul_smul, mul_smul, hσ, ← hPfp, (hpr.2 (fp P)).mpr rfl, hPfp, ← hσ, inv_smul_smul]
        obtain ⟨c, _, hc⟩ := exists_upperRightHom_of_pow_char_eq_one p hne hpow hinf
        simpa [MulAut.conj_apply] using mem_upperUnipotent_iff.mpr ⟨c, hc.symm⟩
    have hsup_le : (((P₁ : Subgroup H) ⊔ (P₂ : Subgroup H) : Subgroup H).map
        H.subtype).map (MulAut.conj σ⁻¹).toMonoidHom ≤ upperUnipotent k := by
      rw [Subgroup.map_sup, Subgroup.map_sup]; exact sup_le (hle_U P₁ rfl) (hle_U P₂ hEq.symm)
    have hU_p : IsPGroup p (upperUnipotent k) :=
      IsPGroup.of_card (n := s) (by rw [natCard_upperUnipotent, hcard])
    let φ : ↥((P₁ : Subgroup H) ⊔ (P₂ : Subgroup H) : Subgroup H) →* upperUnipotent k :=
      { toFun := fun x ↦ ⟨(MulAut.conj σ⁻¹) x.val.val,
          hsup_le (Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ x.property))⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun _ _ ↦ Subtype.ext (by simp [mul_assoc]) }
    have hsup_p : IsPGroup p ((P₁ : Subgroup H) ⊔ (P₂ : Subgroup H) : Subgroup H) :=
      hU_p.of_injective φ fun _ _ h ↦
        Subtype.ext (Subtype.ext ((MulAut.conj σ⁻¹).injective (congrArg Subtype.val h)))
    have hP₂_le : (P₂ : Subgroup H) ≤ (P₁ : Subgroup H) :=
      le_sup_right.trans (P₁.maximal_isPGroup.eq_of_le hsup_p le_sup_left).symm.le
    exact Sylow.ext (Subgroup.eq_of_le_of_card_ge hP₂_le
      (by rw [hSyl_card P₁, hSyl_card P₂])).symm
  have hSyl_disj : ∀ P₁ P₂ : Sylow p H, P₁ ≠ P₂ → Disjoint (P₁ : Subgroup H) (P₂ : Subgroup H) := by
    intro P₁ P₂ hne
    rw [Subgroup.disjoint_def]
    intro g hg₁ hg₂
    by_contra hg1
    have hgpsl : (g : PSL(2, k)) ≠ 1 := fun h ↦ hg1 (Subtype.ext h)
    have h1 := ((hfp P₁ g hg₁ hgpsl).2 (fp P₂)).mp (((hfp P₂ g hg₂ hgpsl).2 (fp P₂)).mpr rfl)
    exact hne (hfp_inj h1.symm)
  have hfp_smul : ∀ (g : H) (P : Sylow p H), fp (g • P) = g.val • fp P := by
    intro g P
    obtain ⟨⟨z, hzP⟩, hz1⟩ := @exists_ne P (hSyl_nt P) 1
    have hz_ne : (z : PSL(2, k)) ≠ 1 := fun h ↦ hz1 (Subtype.ext (Subtype.ext h))
    have hconj_mem : g * z * g⁻¹ ∈ (g • P : Sylow p H) :=
      Subgroup.mem_map_of_mem _ hzP
    have hconj_ne : ((g * z * g⁻¹ : H) : PSL(2, k)) ≠ 1 := fun h ↦ hz_ne <| by
      have h1 : g.val * z.val * g.val⁻¹ = 1 := h
      calc z.val = g.val⁻¹ * (g.val * z.val * g.val⁻¹) * g.val := by group
        _ = 1 := by rw [h1]; group
    have hfix : ((g * z * g⁻¹ : H) : PSL(2, k)) • (g.val • fp P) = g.val • fp P := by
      change (g.val * z.val * g.val⁻¹) • (g.val • fp P) = g.val • fp P
      rw [mul_smul, mul_smul, inv_smul_smul, ((hfp P z hzP hz_ne).2 (fp P)).mpr rfl]
    exact (((hfp (g • P) _ hconj_mem hconj_ne).2 (g.val • fp P)).mp hfix).symm
  have hstab_eq_norm : ∀ P : Sylow p H,
      MulAction.stabilizer H (fp P) = Subgroup.normalizer ((P : Subgroup H) : Set H) := by
    intro P; ext g
    change g.val • fp P = fp P ↔ g ∈ Subgroup.normalizer (P : Set H)
    have hsm := (Sylow.smul_eq_iff_mem_normalizer (P := P) (g := g))
    exact ⟨fun h ↦ hsm.mp (hfp_inj ((hfp_smul g P).trans h)),
      fun h ↦ (hfp_smul g P).symm.trans (by rw [hsm.mpr h])⟩
  exact ⟨fp, hm_pos, hSyl_card, hfp, hfp_inj, hSyl_disj, hfp_smul, hstab_eq_norm⟩

private lemma parabolic_sylow_params {k : Type*} [Field k] [Finite k] [DecidableEq k]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] {H : Subgroup PSL(2, k)}
    {m : ℕ} (_hm_pos : 0 < m) (P₀ : Sylow p H) (fp : Sylow p H → OnePoint k)
    (hSyl_card : ∀ P : Sylow p H, Nat.card P = p ^ m)
    (hfp : ∀ P : Sylow p H, ∀ g ∈ (P : Subgroup H), (g : PSL(2, k)) ≠ 1 →
      (g : PSL(2, k)) ^ p = 1 ∧ ∀ y : OnePoint k, (g : PSL(2, k)) • y = y ↔ y = fp P)
    (hfp_inj : Function.Injective fp)
    (hfp_smul : ∀ (g : H) (P : Sylow p H), fp (g • P) = g.val • fp P)
    (hstab_eq_norm : MulAction.stabilizer H (fp P₀) =
      Subgroup.normalizer ((P₀ : Subgroup H) : Set H))
    (hnp1 : Nat.card (Sylow p H) ≠ 1) :
    p ^ m + 1 ≤ Nat.card (Sylow p H) ∧
      ∃ d₀ : ℕ, Nat.card (Subgroup.normalizer ((P₀ : Subgroup H) : Set H)) = p ^ m * d₀ ∧
        0 < d₀ ∧ d₀ ∣ p ^ m - 1 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  set Q := p ^ m
  set n_p := Nat.card (Sylow p H)
  have hQ_pos : 0 < Q := pow_pos hp.out.pos m
  have hP₀_conj : ∀ g : P₀, (g : H) • P₀ = P₀ := fun g ↦
    Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer g.property)
  have hnp_ge_Q1 : Q + 1 ≤ n_p := by
    have horb_size : ∀ P : Sylow p H, P ≠ P₀ → Fintype.card (MulAction.orbit P₀ P) = Q := by
      intro P hne
      have hstab_bot : MulAction.stabilizer P₀ P = ⊥ := by
        refine eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr ?_
        by_contra hg1
        have hgpsl : (g.val : PSL(2, k)) ≠ 1 := fun h ↦ hg1 (Subtype.ext (Subtype.ext h))
        have hfixP : g.val.val • fp P = fp P := by
          have h1 := hfp_smul g.val P; change (g.val : H) • P =
              P at hg; rw [hg] at h1; exact h1.symm
        exact hne (hfp_inj (((hfp P₀ g.val g.property hgpsl).2 (fp P)).mp hfixP))
      have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group P₀ P
      rw [← Nat.card_eq_fintype_card (α := MulAction.stabilizer P₀ P), hstab_bot,
        Subgroup.card_bot, mul_one, ← Nat.card_eq_fintype_card (α := P₀), hSyl_card P₀] at hos
      exact hos
    let ΩP := Quotient (MulAction.orbitRel P₀ (Sylow p H))
    let ω₀ : ΩP := Quotient.mk'' P₀
    have hω₀_card : Fintype.card (MulAction.orbit P₀ ω₀.out) = 1 := by
      have hout : ω₀.out = P₀ := by
        obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq ω₀); rw [← hg]; exact hP₀_conj g
      rw [hout]
      have horb1 : MulAction.orbit P₀ P₀ = {P₀} := by
        ext P; simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ hP₀_conj g, fun hP ↦ ⟨1, hP ▸ one_smul _ _⟩⟩
      rw [← Nat.card_eq_fintype_card, horb1, Nat.card_coe_set_eq, Set.ncard_singleton]
    have hcard_sum : Fintype.card (Sylow p H) =
        1 + (Finset.univ.erase ω₀).card * Q := by
      rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbits P₀ (Sylow p H)), Fintype.card_sigma,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ ω₀), hω₀_card]
      congr 1
      calc ∑ ω ∈ Finset.univ.erase ω₀, Fintype.card (MulAction.orbit P₀ ω.out)
          = ∑ _ω ∈ Finset.univ.erase ω₀, Q := Finset.sum_congr rfl fun ω hω ↦
              horb_size ω.out fun hEq ↦ Finset.ne_of_mem_erase hω (by rw [← Quotient.out_eq ω, hEq])
        _ = (Finset.univ.erase ω₀).card * Q := by simp
    have hnp_eq : n_p = 1 + (Finset.univ.erase ω₀).card * Q := by
      dsimp only [n_p]; rw [Nat.card_eq_fintype_card, hcard_sum]
    have hcnt_pos : 0 < (Finset.univ.erase ω₀).card := by
      by_contra h0; have : (Finset.univ.erase ω₀).card = 0 := by omega
      rw [this, zero_mul, add_zero] at hnp_eq; exact hnp1 hnp_eq
    nlinarith
  let N₀ := Subgroup.normalizer ((P₀ : Subgroup H) : Set H)
  let P₀N : Subgroup N₀ := (P₀ : Subgroup H).subgroupOf N₀
  have hP₀N_card : Nat.card P₀N = Q :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (Subgroup.le_normalizer (H := (P₀ : Subgroup H)))).toEquiv).trans (hSyl_card P₀)
  obtain ⟨d₀, hd₀_N⟩ : Q ∣ Nat.card N₀ := hP₀N_card ▸ Subgroup.card_subgroup_dvd_card P₀N
  have hd₀_pos : 0 < d₀ := by have := Nat.card_pos (α := N₀); nlinarith
  have hd₀_dvd_Q1 : d₀ ∣ Q - 1 := by
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, k) (∞ : OnePoint k) (fp P₀)
    have hmem_U : ∀ x : P₀, σ⁻¹ * x.val.val * σ ∈ upperUnipotent k := fun x ↦ by
      by_cases hx1 : (x.val : PSL(2, k)) = 1
      · simp [hx1]
      · have hpr := hfp P₀ x.val x.property hx1
        have hne : σ⁻¹ * x.val.val * σ ≠ 1 := fun h ↦ hx1 <| by
          calc x.val.val = σ * (σ⁻¹ * x.val.val * σ) * σ⁻¹ := by group
            _ = 1 := by rw [h]; group
        have hpow : (σ⁻¹ * x.val.val * σ) ^ p = 1 := by
          rw [inv_conj_pow σ x.val.val p, hpr.1]; group
        have hinf : (σ⁻¹ * x.val.val * σ) • (∞ : OnePoint k) = ∞ := by
          rw [mul_smul, mul_smul, hσ, (hpr.2 (fp P₀)).mpr rfl, ← hσ, inv_smul_smul]
        obtain ⟨c, _, hc⟩ := exists_upperRightHom_of_pow_char_eq_one p hne hpow hinf
        exact mem_upperUnipotent_iff.mpr ⟨c, hc.symm⟩
    have hP₀_abel : ∀ a b : P₀, a * b = b * a := fun a b ↦ by
      obtain ⟨ca, hca⟩ := mem_upperUnipotent_iff.mp (hmem_U a)
      obtain ⟨cb, hcb⟩ := mem_upperUnipotent_iff.mp (hmem_U b)
      apply Subtype.ext; apply Subtype.ext
      have h1 : σ⁻¹ * (a.val.val * b.val.val) * σ = σ⁻¹ * (b.val.val * a.val.val) * σ := by
        calc σ⁻¹ * (a.val.val * b.val.val) * σ =
            (σ⁻¹ * a.val.val * σ) * (σ⁻¹ * b.val.val * σ) := by group
          _ = upperRightHom ca * upperRightHom cb := by rw [hca, hcb]
          _ = upperRightHom cb * upperRightHom ca := by
              rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, add_comm]
          _ = (σ⁻¹ * b.val.val * σ) * (σ⁻¹ * a.val.val * σ) := by rw [hca, hcb]
          _ = σ⁻¹ * (b.val.val * a.val.val) * σ := by group
      exact mul_left_cancel (mul_right_cancel h1)
    let X : Type _ := {x : P₀ // x ≠ 1}
    let _ : MulAction N₀ X :=
      { smul := fun g x ↦ ⟨⟨g.val * x.val.val * g.val⁻¹,
          (g.property x.val.val).mp x.val.property⟩, fun h1 ↦ x.property <|
          Subtype.ext <| by
            have h2 : g.val * x.val.val * g.val⁻¹ = 1 := congrArg Subtype.val h1
            calc x.val.val = g.val⁻¹ * (g.val * x.val.val * g.val⁻¹) * g.val := by group
              _ = 1 := by rw [h2]; group⟩
        one_smul := fun x ↦ Subtype.ext (Subtype.ext (by
          change (1 : N₀).val * x.val.val * (1 : N₀).val⁻¹ = x.val.val; simp))
        mul_smul := fun g₁ g₂ x ↦ Subtype.ext (Subtype.ext (by
          dsimp only [HSMul.hSMul, SMul.smul]; simp only [Subgroup.coe_mul]; group)) }
    have hstab_eq_P₀N : ∀ x : X, MulAction.stabilizer N₀ x = P₀N := fun x ↦ by
      ext g; constructor
      · intro hg
        have hcomm : g.val * x.val.val * g.val⁻¹ = x.val.val := congrArg (fun y : X ↦ y.val.val) hg
        obtain ⟨c, hc⟩ := mem_upperUnipotent_iff.mp (hmem_U x.val)
        have hc0 : c ≠ 0 := fun h0 ↦ x.property <| Subtype.ext <| Subtype.ext <| by
          rw [h0, AddChar.map_zero_eq_one] at hc
          calc x.val.val = σ * (σ⁻¹ * x.val.val * σ) * σ⁻¹ := by group
            _ = 1 := by rw [← hc]; group
        have hg_fix : g.val.val • fp P₀ = fp P₀ := by
          have : g.val ∈ MulAction.stabilizer H (fp P₀) := hstab_eq_norm ▸ g.property; exact this
        have hg_conj_inf : (σ⁻¹ * g.val.val * σ) • (∞ : OnePoint k) = ∞ := by
          rw [mul_smul, mul_smul, hσ, hg_fix, ← hσ, inv_smul_smul]
        have hg_comm_c : (σ⁻¹ * g.val.val * σ) * upperRightHom c * (σ⁻¹ * g.val.val * σ)⁻¹ =
            upperRightHom c := by
          rw [hc]
          have h1 : g.val.val * x.val.val.val * g.val.val⁻¹ = x.val.val.val :=
              congrArg Subtype.val hcomm
          calc (σ⁻¹ * g.val.val * σ) * (σ⁻¹ * x.val.val.val * σ) * (σ⁻¹ * g.val.val * σ)⁻¹
              = σ⁻¹ * (g.val.val * x.val.val.val * g.val.val⁻¹) * σ := by group
            _ = σ⁻¹ * x.val.val.val * σ := by rw [h1]
        have hg_U := Matrix.SpecialLinearGroup.mem_upperUnipotent_of_smul_infty_and_sq_eq_one
          hg_conj_inf ⟨c, hc0, hg_comm_c⟩
        by_cases hg1 : g.val = 1
        · rw [Subgroup.mem_subgroupOf, hg1]; exact one_mem _
        · obtain ⟨u, hu⟩ := mem_upperUnipotent_iff.mp hg_U
          have hgp : g.val ^ p = 1 := Subtype.ext <| by
            have hup : upperRightHom u ^ p = 1 := by
              rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero k p, zero_mul,
                AddChar.map_zero_eq_one]
            have h1 : σ⁻¹ * g.val.val ^ p * σ = 1 := by
              rw [← inv_conj_pow σ g.val.val p, ← hu, hup]
            calc g.val.val ^ p = σ * (σ⁻¹ * g.val.val ^ p * σ) * σ⁻¹ := by group
              _ = 1 := by rw [h1]; group
          have hcyc_p : IsPGroup p (Subgroup.zpowers g.val) := IsPGroup.of_card (n := 1) <| by
            rw [Nat.card_zpowers, pow_one]
            exact (Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one hgp) |>.resolve_left
              (mt orderOf_eq_one_iff.mp hg1)
          obtain ⟨P', hP'⟩ := hcyc_p.exists_le_sylow
          have hgP' : g.val ∈ (P' : Subgroup H) := hP' (Subgroup.mem_zpowers g.val)
          have hfp_eq : fp P' = fp P₀ :=
            (((hfp P' g.val hgP' (fun h ↦ hg1 (Subtype.ext h))).2 (fp P₀)).mp hg_fix).symm
          rw [Subgroup.mem_subgroupOf, ← hfp_inj hfp_eq]; exact hgP'
      · intro hgP
        apply Subtype.ext; apply Subtype.ext
        have h1 : g.val * x.val.val = x.val.val * g.val :=
            congrArg Subtype.val (hP₀_abel ⟨g.val, hgP⟩ x.val)
        change g.val * x.val.val * g.val⁻¹ = x.val.val; rw [h1, mul_inv_cancel_right]
    have horb_d : ∀ x : X, Nat.card (MulAction.orbit N₀ x) = d₀ := fun x ↦ by
      have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N₀ x
      rw [← Nat.card_eq_fintype_card (α := MulAction.orbit N₀ x),
        ← Nat.card_eq_fintype_card (α := MulAction.stabilizer N₀ x),
        hstab_eq_P₀N x, hP₀N_card, ← Nat.card_eq_fintype_card (α := N₀), hd₀_N] at hos
      exact Nat.eq_of_mul_eq_mul_right hQ_pos (hos.trans (mul_comm Q d₀))
    have hX_card : Nat.card X = Q - 1 := by
      have h1_card : Fintype.card {x : P₀ // x = 1} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨1, rfl⟩, fun y ↦ Subtype.ext y.property⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, h1_card]
      congr 1; rw [← Nat.card_eq_fintype_card]; exact hSyl_card P₀
    have hsum_X : Nat.card X =
        ∑ ω : Quotient (MulAction.orbitRel N₀ X), Nat.card (MulAction.orbit N₀ ω.out) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr (MulAction.selfEquivSigmaOrbits N₀ X),
        Fintype.card_sigma]
      exact Finset.sum_congr rfl fun _ _ ↦ (Nat.card_eq_fintype_card).symm
    rw [hX_card] at hsum_X
    refine ⟨Fintype.card (Quotient (MulAction.orbitRel N₀ X)), ?_⟩
    rw [hsum_X, Finset.sum_congr rfl fun ω _ ↦ horb_d ω.out, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm]
  exact ⟨hnp_ge_Q1, d₀, hd₀_N, hd₀_pos, hd₀_dvd_Q1⟩

private lemma mulEquiv_a5_of_parabolic_sporadic {k : Type*} [Field k] [Finite k] [DecidableEq k]
    [CharP k 3] [DecidableEq (AlgebraicClosure k)]
    {H : Subgroup PSL(2, k)} {S : Set (OnePoint (AlgebraicClosure k))}
    [MulAction H S]
    (hS_val : ∀ (g : H) (x : S), (g • x).val =
      TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k (AlgebraicClosure k)) g.val • x.val)
    (hS_fix2 : ∀ g : H, g ≠ 1 → g.val ^ 3 ≠ 1 → Nat.card (MulAction.fixedBy S g) = 2)
    (fp : Sylow 3 H → OnePoint k)
    (hfp_smul : ∀ (g : H) (P : Sylow 3 H), fp (g • P) = g.val • fp P)
    (hstab_eq_norm : ∀ P : Sylow 3 H,
      MulAction.stabilizer H (fp P) = Subgroup.normalizer ((P : Subgroup H) : Set H))
    (P₀ : Sylow 3 H) {ω₀ ω₁ : Quotient (MulAction.orbitRel H S)}
    (x₀S : S) (hx₀_val : x₀S.val = OnePoint.map (algebraMap k (AlgebraicClosure k)) (fp P₀))
    (hω₀_eq : ω₀ = Quotient.mk'' x₀S)
    (honly : ∀ ω : Quotient (MulAction.orbitRel H S), ω = ω₀ ∨ ω = ω₁)
    (hH60 : Nat.card H = 60)
    (hN6 : ∀ P : Sylow 3 H, Nat.card (Subgroup.normalizer ((P : Subgroup H) : Set H)) = 6)
    (hω₁_stab : Nat.card (MulAction.stabilizer H ω₁.out) = 5) :
    Nonempty (H ≃* alternatingGroup (Fin 5)) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine Equiv.Perm.mulEquiv_alternating_fin_five_of_card_sixty_prime_orders hH60 fun g hg1 ↦ ?_
  by_cases hg3 : g.val ^ 3 = 1
  · exact Or.inr (Or.inl ((Nat.dvd_prime Nat.prime_three).mp
      (orderOf_dvd_of_pow_eq_one (Subtype.ext hg3)) |>.resolve_left (mt orderOf_eq_one_iff.mp hg1)))
  · have hpos : 0 < Nat.card (MulAction.fixedBy S g) := by rw [hS_fix2 g hg1 hg3]; decide
    obtain ⟨⟨y, hy⟩⟩ := Nat.card_pos_iff.mp hpos
    rcases honly (Quotient.mk'' y) with h0 | h1
    · obtain ⟨h, hh⟩ := Quotient.exact (h0.trans hω₀_eq)
      set P : Sylow 3 H := h • P₀
      have hg_fix_P : g.val • fp P = fp P := by
        have hy_eq : h • x₀S = y := hh
        have hgy : (g • y).val = y.val := congrArg Subtype.val hy
        rw [hS_val] at hgy
        have hpt : y.val = OnePoint.map (algebraMap k (AlgebraicClosure k)) (fp P) := by
          rw [← hy_eq, hS_val, hx₀_val]
          have hsm : OnePoint.map (algebraMap k (AlgebraicClosure k)) (fp P) =
              TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k (AlgebraicClosure k)) h.val •
                OnePoint.map (algebraMap k (AlgebraicClosure k)) (fp P₀) := by
            dsimp only [P]; rw [hfp_smul]
            obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective h.val
            rw [← hM, TauCeti.SpecialLinear.projectiveMap_mk]
            let L := AlgebraicClosure k
            let φ := algebraMap k L
            induction fp P₀ using OnePoint.rec with
            | infty =>
              change OnePoint.map φ ((M : PSL(2, k)) • (∞ : OnePoint k)) =
                (Matrix.SpecialLinearGroup.map φ M : PSL(2, L)) • (∞ : OnePoint L)
              rw [OnePoint.pslMk_smul, OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite,
                OnePoint.smul_infty_eq_ite]
              simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
                Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
              by_cases h10 : (M : Matrix (Fin 2) (Fin 2) k) 1 0 = 0
              · have h10' : φ ((M : Matrix (Fin 2) (Fin 2) k) 1 0) = 0 := by rw [h10, map_zero]
                simp [h10]
              · have h10' : φ ((M : Matrix (Fin 2) (Fin 2) k) 1 0) ≠ 0 :=
                  (map_ne_zero φ).mpr h10
                simp [h10, h10', map_div₀]
            | coe a =>
              change OnePoint.map φ ((M : PSL(2, k)) • (a : OnePoint k)) =
                (Matrix.SpecialLinearGroup.map φ M : PSL(2, L)) • (φ a : OnePoint L)
              rw [OnePoint.pslMk_smul, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite,
                OnePoint.smul_some_eq_ite]
              simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
                Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
              by_cases hden : (M : Matrix (Fin 2) (Fin 2) k) 1 0 * a +
                  (M : Matrix (Fin 2) (Fin 2) k) 1 1 = 0
              · have hden' : φ ((M : Matrix (Fin 2) (Fin 2) k) 1 0) * φ a +
                    φ ((M : Matrix (Fin 2) (Fin 2) k) 1 1) = 0 := by
                  rw [← map_mul, ← map_add, hden, map_zero]
                simp [hden, hden']
              · have hden' : φ ((M : Matrix (Fin 2) (Fin 2) k) 1 0) * φ a +
                    φ ((M : Matrix (Fin 2) (Fin 2) k) 1 1) ≠ 0 := by
                  rw [← map_mul, ← map_add]; exact (map_ne_zero φ).mpr hden
                simp [hden, hden', map_div₀, map_add, map_mul]
          exact hsm.symm
        rw [hpt] at hgy
        exact (onePoint_map_fix_iff (algebraMap k (AlgebraicClosure k)) g.val (fp P)).mp hgy
      have hgN : g ∈ Subgroup.normalizer ((P : Subgroup H) : Set H) := by
        rw [← hstab_eq_norm P]; exact hg_fix_P
      have h6dvd : orderOf g ∣ 6 := by
        have hord : orderOf g = orderOf
            (⟨g, hgN⟩ : Subgroup.normalizer ((P : Subgroup H) : Set H)) :=
          Subgroup.orderOf_coe (H := Subgroup.normalizer ((P : Subgroup H) : Set H)) ⟨g, hgN⟩
        have hd := orderOf_dvd_natCard (⟨g, hgN⟩ : Subgroup.normalizer ((P : Subgroup H) : Set H))
        rw [hN6 P] at hd
        exact dvd_trans (dvd_of_eq hord) hd
      have hne1 : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp hg1
      have hne3 : orderOf g ≠ 3 := fun h3 ↦ hg3 <| by
        have hp3 := pow_orderOf_eq_one g; rw [h3] at hp3; exact congrArg Subtype.val hp3
      have hne6 : orderOf g ≠ 6 := fun h6 ↦ by
        let g₂ : H := g ^ 2
        have hg₂_ord : orderOf g₂ = 3 := by
          dsimp only [g₂]; rw [orderOf_pow, h6]; decide
        have hg₂_ne1 : g₂ ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hg₂_ord; omega
        have hg₂_pow : g₂.val ^ 3 = 1 := by
          have hp3 := pow_orderOf_eq_one g₂; rw [hg₂_ord] at hp3; exact congrArg Subtype.val hp3
        have hg₂_fix : g₂.val • fp P = fp P := by
          change (g.val ^ 2) • fp P = fp P; rw [sq, mul_smul, hg_fix_P, hg_fix_P]
        obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, k) (∞ : OnePoint k) (fp P)
        have hconj_ne : σ⁻¹ * g₂.val * σ ≠ 1 := fun h ↦ hg₂_ne1 <| Subtype.ext <| by
          calc g₂.val = σ * (σ⁻¹ * g₂.val * σ) * σ⁻¹ := by group
            _ = 1 := by rw [h]; group
        have hconj_pow : (σ⁻¹ * g₂.val * σ) ^ 3 = 1 := by
          rw [inv_conj_pow σ g₂.val 3, hg₂_pow]; group
        have hconj_inf : (σ⁻¹ * g₂.val * σ) • (∞ : OnePoint k) = ∞ := by
          rw [mul_smul, mul_smul, hσ, hg₂_fix, ← hσ, inv_smul_smul]
        obtain ⟨c, hc0, hc⟩ :=
          exists_upperRightHom_of_pow_char_eq_one 3 hconj_ne hconj_pow hconj_inf
        have hg_conj_inf : (σ⁻¹ * g.val * σ) • (∞ : OnePoint k) = ∞ := by
          rw [mul_smul, mul_smul, hσ, hg_fix_P, ← hσ, inv_smul_smul]
        have hg_comm : (σ⁻¹ * g.val * σ) * upperRightHom c * (σ⁻¹ * g.val * σ)⁻¹ =
            upperRightHom c := by
          rw [← hc]
          have hc2 : g.val * g₂.val * g.val⁻¹ = g₂.val := by
            dsimp only [g₂]; rw [Subgroup.coe_pow, sq, mul_assoc, mul_inv_cancel_right]
          calc (σ⁻¹ * g.val * σ) * (σ⁻¹ * g₂.val * σ) * (σ⁻¹ * g.val * σ)⁻¹
              = σ⁻¹ * (g.val * g₂.val * g.val⁻¹) * σ := by group
            _ = σ⁻¹ * g₂.val * σ := by rw [hc2]
        obtain ⟨u, hu⟩ := mem_upperUnipotent_iff.mp
          (Matrix.SpecialLinearGroup.mem_upperUnipotent_of_smul_infty_and_sq_eq_one hg_conj_inf
            ⟨c, hc0, hg_comm⟩)
        have hup : upperRightHom u ^ 3 = 1 := by
          rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero k 3, zero_mul,
            AddChar.map_zero_eq_one]
        have h1 : σ⁻¹ * g.val ^ 3 * σ = 1 := by
          rw [← inv_conj_pow σ g.val 3, ← hu, hup]
        exact hg3 (by calc g.val ^ 3 = σ * (σ⁻¹ * g.val ^ 3 * σ) * σ⁻¹ := by group
          _ = 1 := by rw [h1]; group)
      have hle6 : orderOf g ≤ 6 := Nat.le_of_dvd (by decide) h6dvd
      have hpos_g : 0 < orderOf g := orderOf_pos g
      interval_cases hord : orderOf g <;>
        first | exact Or.inl rfl | exact absurd rfl hne1 | exact absurd rfl hne3 |
          exact absurd rfl hne6 | (exfalso; revert h6dvd; decide)
    · have hst5 : Nat.card (MulAction.stabilizer H y) = 5 := by
        rw [← hω₁_stab]
        exact card_stabilizer_eq_of_quotient_eq (h1.trans (Quotient.out_eq ω₁).symm)
      have h5dvd : orderOf g ∣ 5 := by
        have hord : orderOf g = orderOf (⟨g, hy⟩ : MulAction.stabilizer H y) :=
          Subgroup.orderOf_coe (H := MulAction.stabilizer H y) ⟨g, hy⟩
        have hd := orderOf_dvd_natCard (⟨g, hy⟩ : MulAction.stabilizer H y)
        rw [hst5] at hd
        exact dvd_trans (dvd_of_eq hord) hd
      exact Or.inr (Or.inr ((Nat.dvd_prime Nat.prime_five).mp h5dvd |>.resolve_left
        (mt orderOf_eq_one_iff.mp hg1)))

private lemma classification_of_dvd {k : Type*} [Field k] [Finite k]
    (p s : ℕ) [hp : Fact p.Prime] [CharP k p] (hcard : Nat.card k = p ^ s)
    (H : Subgroup PSL(2, k)) (hpH : p ∣ Nat.card H) :
    let d := Nat.gcd 2 (p - 1)
    ((∃ D : Subgroup (DihedralGroup ((p ^ s - 1) / d)), Nonempty (H ≃* D)) ∨
      (∃ D : Subgroup (DihedralGroup ((p ^ s + 1) / d)), Nonempty (H ≃* D))) ∨
    (∃ (K : Subgroup PSL(2, k)) (Q : Sylow p K),
      Nat.card K = p ^ s * (p ^ s - 1) / d ∧
      (Q : Subgroup K).Normal ∧
      IsMulCommutative Q ∧
      (∀ x : Q, x ^ p = 1) ∧
      (∀ [(Q : Subgroup K).Normal], IsCyclic (K ⧸ (Q : Subgroup K))) ∧
      Nat.card (K ⧸ (Q : Subgroup K)) = (p ^ s - 1) / d ∧
      ∃ H' : Subgroup K, Nonempty (H ≃* H')) ∨
    (Nonempty (H ≃* alternatingGroup (Fin 4)) ∨
      Nonempty (H ≃* Equiv.Perm (Fin 4)) ∨
      Nonempty (H ≃* alternatingGroup (Fin 5))) ∨
    (∃ (r : ℕ) (k₀ : Subfield k),
      0 < r ∧ r ∣ s ∧ Nat.card k₀ = p ^ r ∧
      (Nonempty (H ≃* PSL(2, k₀)) ∨ (2 < p ∧ r ≠ s ∧ Nonempty (H ≃* PGL(2, k₀))))) := by
  intro d
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let _ : Fintype H := Fintype.ofFinite H
  set m := (Nat.card H).factorization p
  set Q := p ^ m
  obtain ⟨fp, hm_pos, hSyl_card, hfp, hfp_inj, hSyl_disj, hfp_smul, hstab_eq_norm⟩ :=
    parabolic_sylow_geometry p s hcard hpH
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow p H))
  set n_p := Nat.card (Sylow p H)
  have hnp_eq_idx : n_p = (Subgroup.normalizer ((P₀ : Subgroup H) : Set H)).index :=
    P₀.card_eq_index_normalizer
  by_cases hnp1 : n_p = 1
  · right; left
    have hnorm_top : MulAction.stabilizer H (fp P₀) = ⊤ := by
      rw [hstab_eq_norm P₀]; exact Subgroup.index_eq_one.mp (hnp_eq_idx ▸ hnp1)
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, k) (∞ : OnePoint k) (fp P₀)
    let K := MulAction.stabilizer PSL(2, k) (∞ : OnePoint k)
    obtain ⟨Q_K, hK_card, hQ_norm, hQ_comm, hQ_exp, hQ_cyc, hQ_qcard⟩ := borel_structure p s hcard
    have hle_K : H.map (MulAut.conj σ⁻¹).toMonoidHom ≤ K := by
      rintro _ ⟨g, hgH, rfl⟩
      rw [MulAction.mem_stabilizer_iff, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      have hg_fix : g • fp P₀ = fp P₀ := by
        have : (⟨g, hgH⟩ : H) ∈ MulAction.stabilizer H (fp P₀) := by rw [hnorm_top]; trivial
        exact this
      rw [inv_inv, mul_smul, mul_smul, hσ, hg_fix, ← hσ, inv_smul_smul]
    let H' : Subgroup K := (H.map (MulAut.conj σ⁻¹).toMonoidHom).subgroupOf K
    exact ⟨K, Q_K, hK_card, hQ_norm, hQ_comm, hQ_exp, hQ_cyc, hQ_qcard, H',
      ⟨(H.equivMapOfInjective _ (MulAut.conj σ⁻¹).injective).trans
        (Subgroup.subgroupOfEquivOfLe hle_K).symm⟩⟩
  · obtain ⟨hnp_ge_Q1, d₀, hd₀_N, hd₀_pos, hd₀_dvd_Q1⟩ :=
      parabolic_sylow_params p hm_pos P₀ fp hSyl_card hfp hfp_inj hfp_smul (hstab_eq_norm P₀) hnp1
    have hH_card_eq : Nat.card H = n_p * d₀ * Q := by
      have hmul := Subgroup.card_mul_index (Subgroup.normalizer ((P₀ : Subgroup H) : Set H))
      rw [hd₀_N, ← hnp_eq_idx] at hmul
      calc Nat.card H = Q * d₀ * n_p := hmul.symm
        _ = n_p * d₀ * Q := by ring
    let L := AlgebraicClosure k
    let ιPSL := TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k L)
    let S : Set (OnePoint L) := {x : OnePoint L | ∃ g : H, g ≠ 1 ∧ ιPSL g.val • x = x}
    have hS_fin : S.Finite := by
      have hsub : S ⊆ ⋃ g ∈ ({g : H | g ≠ 1} : Set H),
          MulAction.fixedBy (OnePoint L) (ιPSL g.val) := by
        intro x ⟨g, hg1, hgx⟩; exact Set.mem_biUnion hg1 hgx
      refine Set.Finite.subset (Set.Finite.biUnion (Set.toFinite _) fun g hg ↦ ?_) hsub
      have hpair := natCard_fixedBy_algClosure_of_charP p (show (g : PSL(2, k)) ≠ 1 from
        fun h ↦ hg (Subtype.ext h))
      have hpos : 0 < Nat.card (MulAction.fixedBy (OnePoint L) (ιPSL g.val)) := by
        by_cases hgp : g.val ^ p = 1
        · rw [hpair.1 hgp]; decide
        · rw [hpair.2 hgp]; decide
      exact Set.finite_of_ncard_pos (by rwa [← Nat.card_coe_set_eq])
    let _ : Finite S := hS_fin.to_subtype
    let _ : MulAction H S :=
      { smul := fun g x ↦ ⟨ιPSL g.val • x.val, by
          obtain ⟨h, hh1, hhx⟩ := x.property
          refine ⟨g * h * g⁻¹, fun h1 ↦ hh1 (by
            calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
              _ = 1 := by rw [h1]; group), ?_⟩
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_smul,
            inv_smul_smul, hhx]⟩
        one_smul := fun x ↦ Subtype.ext (by change ιPSL (1 : H).val • x.val = x.val; simp)
        mul_smul := fun g₁ g₂ x ↦ Subtype.ext (by
          change ιPSL (g₁ * g₂ : H).val • x.val = ιPSL g₁.val • ιPSL g₂.val • x.val
          simp [mul_smul]) }
    have hS_fixedBy_card : ∀ g : H, g ≠ 1 →
        Nat.card (MulAction.fixedBy S g) =
          Nat.card (MulAction.fixedBy (OnePoint L) (ιPSL g.val)) := fun g hg1 ↦ by
      have heq : MulAction.fixedBy S g ≃ MulAction.fixedBy (OnePoint L) (ιPSL g.val) :=
        Equiv.ofBijective
          (fun x : MulAction.fixedBy S g ↦
            (⟨x.val.val, congrArg Subtype.val x.property⟩ : MulAction.fixedBy (OnePoint L)
                (ιPSL g.val)))
          ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
           fun ⟨x, hx⟩ ↦ ⟨⟨⟨x, g, hg1, hx⟩, Subtype.ext hx⟩, rfl⟩⟩
      exact Nat.card_congr heq
    let S_par : Finset H := Finset.univ.filter fun g : H ↦ g ≠ 1 ∧ g.val ^ p = 1
    have h1_not_par : (1 : H) ∉ S_par := by simp [S_par]
    have hSpar_card : S_par.card = n_p * (Q - 1) := by
      let f : (Σ P : Sylow p H, {x : P // x ≠ 1}) → H := fun ⟨_, x⟩ ↦ x.val.val
      have hf_inj : Function.Injective f := by
        rintro ⟨P₁, ⟨x₁, hx₁⟩⟩ ⟨P₂, ⟨x₂, hx₂⟩⟩ hEq
        have hEq' : x₁.val = x₂.val := hEq
        have hP_eq : P₁ = P₂ := by
          by_contra hne
          exact hx₁ (Subtype.ext ((Subgroup.disjoint_def.mp (hSyl_disj P₁ P₂ hne))
            x₁.property (hEq' ▸ x₂.property)))
        subst hP_eq; congr 1; exact Subtype.ext (Subtype.ext hEq')
      have hf_range : Finset.univ.image f = S_par := by
        ext g; simp only [Finset.mem_image, Finset.mem_univ, true_and, S_par, Finset.mem_filter]
        constructor
        · rintro ⟨⟨P, ⟨x, hx1⟩⟩, rfl⟩
          have hx_ne : x.val ≠ 1 := fun h ↦ hx1 (Subtype.ext h)
          exact ⟨hx_ne, (hfp P x.val x.property (fun h ↦ hx_ne (Subtype.ext h))).1⟩
        · rintro ⟨hg1, hgp⟩
          have hcyc_p : IsPGroup p (Subgroup.zpowers g) := IsPGroup.of_card (n := 1) <| by
            rw [Nat.card_zpowers, pow_one]
            exact (Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one (Subtype.ext hgp))
              |>.resolve_left (mt orderOf_eq_one_iff.mp hg1)
          obtain ⟨P, hP⟩ := hcyc_p.exists_le_sylow
          exact ⟨⟨P, ⟨⟨g, hP (Subgroup.mem_zpowers g)⟩, fun h ↦ hg1 (congrArg Subtype.val h)⟩⟩, rfl⟩
      rw [← hf_range, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_sigma]
      have hterm : ∀ P : Sylow p H, Fintype.card {x : P // x ≠ 1} = Q - 1 := fun P ↦ by
        have h1_card : Fintype.card {x : P // x = 1} = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨1, rfl⟩, fun y ↦ Subtype.ext y.property⟩
        rw [Fintype.card_subtype_compl, h1_card]; congr 1
        rw [← Nat.card_eq_fintype_card]; exact hSyl_card P
      simp [hterm, n_p, Nat.card_eq_fintype_card]
    let Ω := Quotient (MulAction.orbitRel H S)
    let _ : Fintype Ω := Fintype.ofFinite Ω
    have hform := Matrix.SpecialLinearGroup.burnside_generalized_orbit_formula (G := H) (X := S)
      S_par h1_not_par
      (fun g hg ↦ by
        rw [Finset.mem_filter] at hg
        rw [hS_fixedBy_card g hg.2.1]
        exact (natCard_fixedBy_algClosure_of_charP p (fun h ↦ hg.2.1 (Subtype.ext h))).1 hg.2.2)
      (fun g hg1 hg_not ↦ by
        rw [Finset.mem_filter] at hg_not
        have hgp : g.val ^ p ≠ 1 := fun h ↦ hg_not ⟨Finset.mem_univ g, hg1, h⟩
        rw [hS_fixedBy_card g hg1]
        exact (natCard_fixedBy_algClosure_of_charP p (fun h ↦ hg1 (Subtype.ext h))).2 hgp)
    have hx₀_in_S : OnePoint.map (algebraMap k L) (fp P₀) ∈ S := by
      have hnt : Nontrivial P₀ := by
        rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, hSyl_card P₀]
        exact Nat.one_lt_pow hm_pos.ne' hp.out.one_lt
      obtain ⟨⟨z, hzP⟩, hz1⟩ := exists_ne (1 : P₀)
      have hz_ne : (z : PSL(2, k)) ≠ 1 := fun h ↦ hz1 (Subtype.ext (Subtype.ext h))
      refine ⟨z, fun h ↦ hz1 (Subtype.ext h), ?_⟩
      exact (onePoint_map_fix_iff (algebraMap k L) z.val (fp P₀)).mpr
        (((hfp P₀ z hzP hz_ne).2 (fp P₀)).mpr rfl)
    let x₀S : S := ⟨OnePoint.map (algebraMap k L) (fp P₀), hx₀_in_S⟩
    let ω₀ : Ω := Quotient.mk'' x₀S
    have hω₀_stab_card : Nat.card (MulAction.stabilizer H ω₀.out) = d₀ * Q := by
      rw [card_stabilizer_eq_of_quotient_eq (Quotient.out_eq ω₀)]
      have hstab_x₀ : MulAction.stabilizer H x₀S = MulAction.stabilizer H (fp P₀) := by
        ext h; rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff]
        exact onePoint_map_fix_iff (algebraMap k L) h.val (fp P₀)
      rw [hstab_x₀, hstab_eq_norm P₀, hd₀_N]; ring
    have hQ_ge2 : 2 ≤ Q := le_trans hp.out.two_le (Nat.le_self_pow hm_pos.ne' p)
    have hnp_pos : 0 < n_p := Nat.card_pos
    have hrem : ∑ ω ∈ Finset.univ.erase ω₀,
        (1 - 1 / (Nat.card (MulAction.stabilizer H ω.out) : ℚ)) =
        1 - ((Q : ℚ) - 2 + 2 / (n_p : ℚ)) / ((d₀ : ℚ) * (Q : ℚ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω₀), hω₀_stab_card,
        ← Nat.card_eq_fintype_card, hH_card_eq, hSpar_card] at hform
      have hnp_q : (n_p : ℚ) ≠ 0 := by positivity
      have hd_q : (d₀ : ℚ) ≠ 0 := by positivity
      have hQ_q : (Q : ℚ) ≠ 0 := by positivity
      have hQ1 : ((Q - 1 : ℕ) : ℚ) = (Q : ℚ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
      push_cast [hQ1] at hform
      field_simp [hnp_q, hd_q, hQ_q] at hform ⊢
      linarith
    have hstab_ge2 : ∀ ω : Ω, 2 ≤ Nat.card (MulAction.stabilizer H ω.out) := fun ω ↦ by
      obtain ⟨g, hg1, hgx⟩ := ω.out.property
      have : Nontrivial (MulAction.stabilizer H ω.out) :=
        ⟨⟨1, one_mem _⟩, ⟨g, Subtype.ext hgx⟩, fun h ↦ hg1 (congrArg Subtype.val h).symm⟩
      rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    have hrhs_lt1 : 1 - ((Q : ℚ) - 2 + 2 / (n_p : ℚ)) / ((d₀ : ℚ) * (Q : ℚ)) < 1 := by
      have hnum : (0 : ℚ) < (Q : ℚ) - 2 + 2 / (n_p : ℚ) := by
        have hQ2q : (2 : ℚ) ≤ Q := by exact_mod_cast hQ_ge2
        have : (0 : ℚ) < 2 / (n_p : ℚ) := by positivity
        linarith
      have hden : (0 : ℚ) < (d₀ : ℚ) * (Q : ℚ) := by positivity
      linarith [div_pos hnum hden]
    have hrhs_pos : (0 : ℚ) < 1 - ((Q : ℚ) - 2 + 2 / (n_p : ℚ)) / ((d₀ : ℚ) * (Q : ℚ)) := by
      have hden : (0 : ℚ) < (d₀ : ℚ) * (Q : ℚ) := by positivity
      have hnum_lt : (Q : ℚ) - 2 + 2 / (n_p : ℚ) < (d₀ : ℚ) * (Q : ℚ) := by
        have hd1 : (1 : ℚ) ≤ d₀ := by exact_mod_cast hd₀_pos
        have h2np : (2 : ℚ) / (n_p : ℚ) < 1 := by
          have h2_lt_np : 2 < n_p := by
            have h1 : Q + 1 ≤ n_p := hnp_ge_Q1
            have h2 : 2 ≤ Q := hQ_ge2
            linarith
          exact (div_lt_one (by positivity)).mpr (by exact_mod_cast h2_lt_np)
        have hQpos : (0 : ℚ) < Q := by positivity
        nlinarith
      linarith [(div_lt_one hden).mpr hnum_lt]
    have herase_card : (Finset.univ.erase ω₀).card = 1 := by
      have hle1 : (Finset.univ.erase ω₀).card < 2 := by
        by_contra hge; push Not at hge
        have hge1 : (1 : ℚ) ≤ ∑ ω ∈ Finset.univ.erase ω₀,
            (1 - 1 / (Nat.card (MulAction.stabilizer H ω.out) : ℚ)) := by
          calc (1 : ℚ) ≤ ((Finset.univ.erase ω₀).card : ℚ) * (1 / 2) := by
                have : (2 : ℚ) ≤ (Finset.univ.erase ω₀).card := by exact_mod_cast hge
                linarith
            _ = ∑ _ω ∈ Finset.univ.erase ω₀, (1 / 2 : ℚ) := by simp
            _ ≤ _ := Finset.sum_le_sum fun ω _ ↦ by
                have h2 : (2 : ℚ) ≤ Nat.card (MulAction.stabilizer H ω.out) := by
                  exact_mod_cast hstab_ge2 ω
                linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) h2]
        linarith
      have hne0 : (Finset.univ.erase ω₀).card ≠ 0 := fun h0 ↦ by
        rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hrem; linarith
      omega
    obtain ⟨ω₁, hω₁⟩ := Finset.card_eq_one.mp herase_card
    rw [hω₁, Finset.sum_singleton] at hrem
    set s₁ := Nat.card (MulAction.stabilizer H ω₁.out)
    by_cases hQ2 : Q = 2
    · left
      have hd₀_1 : d₀ = 1 := by
        have h1 : d₀ ∣ 1 := by
          change d₀ ∣ Q - 1 at hd₀_dvd_Q1; rw [hQ2] at hd₀_dvd_Q1; exact hd₀_dvd_Q1
        exact Nat.dvd_one.mp h1
      have hs₁_eq : s₁ = n_p := by
        rw [hQ2, hd₀_1] at hrem
        have hnp_q : (n_p : ℚ) ≠ 0 := by positivity
        have hs_q : (s₁ : ℚ) ≠ 0 := by have := hstab_ge2 ω₁; positivity
        have hq : (s₁ : ℚ) = (n_p : ℚ) := by
          push_cast at hrem; field_simp [hnp_q, hs_q] at hrem; linarith
        exact_mod_cast hq
      have hC_idx : (MulAction.stabilizer H ω₁.out).index = 2 := by
        have hmul := (MulAction.stabilizer H ω₁.out).card_mul_index
        change s₁ * (MulAction.stabilizer H ω₁.out).index = Nat.card H at hmul
        rw [hs₁_eq, hH_card_eq, hd₀_1, hQ2, mul_one] at hmul
        exact Nat.eq_of_mul_eq_mul_left hnp_pos (by linarith)
      have hp_ndvd_np : ¬ p ∣ n_p := by
        have hp_le : p ≤ 2 := calc
          p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ m := Nat.pow_le_pow_right hp.out.pos hm_pos
          _ = 2 := hQ2
        have hp2 : p = 2 := Nat.le_antisymm hp_le hp.out.two_le
        have hm1 : m = 1 := by
          have h2m : 2 ^ m = 2 ^ 1 := by simpa [hp2, Q] using hQ2
          exact Nat.pow_right_injective (le_refl 2) h2m
        intro hpd
        have hfact : m = (Nat.card H).factorization p := rfl
        rw [hH_card_eq, hd₀_1, mul_one, hQ2,
          Nat.factorization_mul hnp_pos.ne' (by decide)] at hfact
        have hnp_f : 0 < n_p.factorization p := hp.out.factorization_pos_of_dvd hnp_pos.ne' hpd
        have h2_f : (2 : ℕ).factorization p = 1 := by
          rw [hp2]; exact Nat.Prime.factorization_self Nat.prime_two
        simp only [add_apply, h2_f] at hfact; omega
      refine exists_dihedral_of_stab_index_le_two_algClosure p s hcard hC_idx.le
        (fun hd ↦ hp_ndvd_np (hs₁_eq ▸ hd)) (x₀ := ω₁.out.val) fun g hg ↦ congrArg Subtype.val hg
    · have hQ3 : 3 ≤ Q := by omega
      have hdioph : n_p * d₀ * Q = s₁ * (n_p * (Q - 2) + 2) := by
        have hnp_q : (n_p : ℚ) ≠ 0 := by positivity
        have hd_q : (d₀ : ℚ) ≠ 0 := by positivity
        have hQ_q : (Q : ℚ) ≠ 0 := by positivity
        have hs_q : (s₁ : ℚ) ≠ 0 := by have := hstab_ge2 ω₁; positivity
        have hq : (n_p : ℚ) * (d₀ : ℚ) * (Q : ℚ) = (s₁ : ℚ) * ((n_p : ℚ) * ((Q : ℚ) - 2) + 2) := by
          field_simp [hnp_q, hd_q, hQ_q, hs_q] at hrem; linarith
        have hQ2' : ((Q - 2 : ℕ) : ℚ) = (Q : ℚ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ Q)]; norm_num
        have hq' : ((n_p * d₀ * Q : ℕ) : ℚ) = ((s₁ * (n_p * (Q - 2) + 2) : ℕ) : ℚ) := by
          push_cast [hQ2']; exact hq
        exact_mod_cast hq'
      rcases diophantine_parabolic_burnside_sharp hQ3 hd₀_pos hd₀_dvd_Q1 hnp_ge_Q1
          (hstab_ge2 ω₁) hdioph with ⟨hnp_eq, hd_cases⟩ | ⟨hQ3_eq, hd2, hnp10, hs₁_5⟩
      · right; right; right
        have hSyl_two : ∃ P₂ : Sylow p H, P₂ ≠ P₀ := by
          by_contra hall; push Not at hall
          have : Subsingleton (Sylow p H) := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
          have : n_p ≤ 1 := by
            dsimp only [n_p]; rw [Nat.card_eq_fintype_card]
            exact Fintype.card_le_one_iff_subsingleton.mpr this
          omega
        obtain ⟨P₂, hP₂_ne⟩ := hSyl_two
        have hx_ne : fp P₂ ≠ fp P₀ := fun h ↦ hP₂_ne (hfp_inj h)
        have hN_card_eq : Nat.card (MulAction.stabilizer H (fp P₀)) = d₀ * Q := by
          rw [hstab_eq_norm P₀, hd₀_N]; ring
        have horb_card_eq : Nat.card (MulAction.orbit H (fp P₀)) = Q + 1 := by
          have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H (fp P₀)
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
            hN_card_eq, hH_card_eq, show n_p = Q + 1 from hnp_eq] at hos
          exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < d₀ * Q)
            (hos.trans (by ring))
        have hx₂_orb : fp P₂ ∈ MulAction.orbit H (fp P₀) := by
          obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H P₀ P₂
          exact ⟨g, by change g.val • fp P₀ = fp P₂; rw [← hfp_smul g P₀, hg]⟩
        obtain ⟨k₀, hms, hk₀_card, hres⟩ := exists_subfield_psl_or_pgl_of_parabolic_params p s hcard
          hx_ne (fun g hg hg1 ↦ ⟨(hfp P₀ g hg hg1).1, ((hfp P₀ g hg hg1).2 _).mpr rfl⟩)
          (fun g hg hg1 ↦ ⟨(hfp P₂ g hg hg1).1, ((hfp P₂ g hg hg1).2 _).mpr rfl⟩)
          hm_pos hd₀_pos hd_cases (hSyl_card P₀) (hSyl_card P₂)
          (calc Nat.card H = n_p * d₀ * Q := hH_card_eq
            _ = (Q + 1) * d₀ * Q := by rw [show n_p = Q + 1 from hnp_eq])
          hN_card_eq horb_card_eq hx₂_orb
        exact ⟨m, k₀, hm_pos, hms, hk₀_card, hres⟩
      · right; right; left; right; right
        have hp3 : p = 3 := by
          have h1 : p ∣ 3 := hQ3_eq ▸ dvd_pow_self p hm_pos.ne'
          exact (Nat.dvd_prime Nat.prime_three).mp h1 |>.resolve_left hp.out.ne_one
        subst hp3
        have hH60 : Nat.card H = 60 := by
          rw [hH_card_eq, show n_p = 10 from hnp10, hd2, hQ3_eq]
        have hN6 : ∀ P : Sylow 3 H, Nat.card (Subgroup.normalizer ((P : Subgroup H) : Set H)) = 6 :=
          fun P ↦ by
            have hm := (Subgroup.normalizer ((P : Subgroup H) : Set H)).card_mul_index
            have hidx : (Subgroup.normalizer ((P : Subgroup H) : Set H)).index = 10 :=
              P.card_eq_index_normalizer.symm.trans hnp10
            rw [hidx, hH60] at hm
            omega
        have honly : ∀ ω : Ω, ω = ω₀ ∨ ω = ω₁ := fun ω ↦ by
          by_cases h0 : ω = ω₀
          · exact Or.inl h0
          · right
            have hmem : ω ∈ Finset.univ.erase ω₀ := Finset.mem_erase.mpr ⟨h0, Finset.mem_univ ω⟩
            rw [hω₁, Finset.mem_singleton] at hmem; exact hmem
        exact mulEquiv_a5_of_parabolic_sporadic (fun _ _ ↦ rfl)
          (fun g hg1 hg3 ↦ by
            rw [hS_fixedBy_card g hg1]
            exact (natCard_fixedBy_algClosure_of_charP 3 (fun h ↦ hg1 (Subtype.ext h))).2 hg3)
          fp hfp_smul hstab_eq_norm P₀ x₀S rfl rfl honly hH60 hN6 hs₁_5

/-- **Dickson–Suzuki Subgroup Classification of `PSL(2, k)`.**
Over any finite field `k` of prime characteristic `p` (both `p = 2` and odd `p`) and cardinality
`q = p ^ s`, let `d = Nat.gcd 2 (p - 1)`. Then every subgroup `H ≤ PSL(2, k)` satisfies at least
one of the following:
1. `H` is isomorphic to a subgroup of `DihedralGroup ((p ^ s - 1) / d)` or
   `DihedralGroup ((p ^ s + 1) / d)`;
2. `H` is isomorphic to a subgroup of a Borel subgroup `K ≤ PSL(2, k)` of order
   `p ^ s * (p ^ s - 1) / d` admitting a normal elementary abelian Sylow `p`-subgroup `Q` of
   exponent `p` with cyclic quotient `K ⧸ Q` of order `(p ^ s - 1) / d`;
3. `H` is isomorphic to `alternatingGroup (Fin 4)`, `Equiv.Perm (Fin 4)`, or
   `alternatingGroup (Fin 5)`;
4. `H` is isomorphic to `PSL(2, k₀)` or (when `2 < p` and `r ≠ s`) `PGL(2, k₀)` for a subfield
   `k₀ ≤ k` of cardinality `p ^ r` with `0 < r` and `r ∣ s`. -/
theorem subgroup_classification {k : Type*} [Field k] [Finite k]
    (p s : ℕ) [hp : Fact p.Prime] [CharP k p] (hcard : Nat.card k = p ^ s)
    (H : Subgroup PSL(2, k)) :
    let d := Nat.gcd 2 (p - 1)
    ((∃ D : Subgroup (DihedralGroup ((p ^ s - 1) / d)), Nonempty (H ≃* D)) ∨
      (∃ D : Subgroup (DihedralGroup ((p ^ s + 1) / d)), Nonempty (H ≃* D))) ∨
    (∃ (K : Subgroup PSL(2, k)) (Q : Sylow p K),
      Nat.card K = p ^ s * (p ^ s - 1) / d ∧
      (Q : Subgroup K).Normal ∧
      IsMulCommutative Q ∧
      (∀ x : Q, x ^ p = 1) ∧
      (∀ [(Q : Subgroup K).Normal], IsCyclic (K ⧸ (Q : Subgroup K))) ∧
      Nat.card (K ⧸ (Q : Subgroup K)) = (p ^ s - 1) / d ∧
      ∃ H' : Subgroup K, Nonempty (H ≃* H')) ∨
    (Nonempty (H ≃* alternatingGroup (Fin 4)) ∨
      Nonempty (H ≃* Equiv.Perm (Fin 4)) ∨
      Nonempty (H ≃* alternatingGroup (Fin 5))) ∨
    (∃ (r : ℕ) (k₀ : Subfield k),
      0 < r ∧ r ∣ s ∧ Nat.card k₀ = p ^ r ∧
      (Nonempty (H ≃* PSL(2, k₀)) ∨ (2 < p ∧ r ≠ s ∧ Nonempty (H ≃* PGL(2, k₀))))) := by
  classical
  by_cases hpH : p ∣ Nat.card H
  · exact classification_of_dvd p s hcard H hpH
  · rcases dihedral_or_platonic_of_not_dvd p s hcard hpH with hD | hP
    · exact Or.inl hD
    · exact Or.inr (Or.inr (Or.inl hP))

end SuzukiClassification

/-! ### 3. Small-field sharpness check (`PSL(2, 𝔽₃) ≃* A₄`) -/

section SmallFieldChecks

/-- Over any finite field `k` of cardinality `3` (and characteristic `3`), `PSL(2, k)` is
isomorphic to `alternatingGroup (Fin 4)`. -/
theorem mulEquiv_alternating_fin_four_of_natCard_eq_three {k : Type*} [Field k] [Finite k]
    [CharP k 3] (hcard : Nat.card k = 3) :
    Nonempty (PSL(2, k) ≃* alternatingGroup (Fin 4)) := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : NeZero (2 : k) := ⟨fun h2 ↦ by
    have := (CharP.cast_eq_zero_iff k 3 2).mp (by simpa using h2); omega⟩
  have hpsl12 : Nat.card PSL(2, k) = 12 := by
    rw [natCard_fin_two_of_two_ne_zero k, hcard]; norm_num
  have horb4 : Nat.card (MulAction.orbit PSL(2, k) (∞ : OnePoint k)) = 4 := by
    let _ : Fintype k := Fintype.ofFinite k
    rw [MulAction.orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ,
      show Nat.card (OnePoint k) = Nat.card (Option k) from rfl,
      Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, hcard]
  refine Equiv.Perm.mulEquiv_alternating_fin_four_of_card_twelve_orbit_four hpsl12 horb4
    fun g hg1 ↦ ?_
  let L := AlgebraicClosure k
  let ιPSL := TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k L)
  have hpair := natCard_fixedBy_algClosure_of_charP (k := k) 3 hg1
  have hfin_L : Finite (MulAction.fixedBy (OnePoint L) (ιPSL g)) := by
    by_cases hg3 : g ^ 3 = 1
    · exact Nat.finite_of_card_ne_zero (by rw [hpair.1 hg3]; decide)
    · exact Nat.finite_of_card_ne_zero (by rw [hpair.2 hg3]; decide)
  have hinj : Function.Injective
      (fun x : MulAction.fixedBy (MulAction.orbit PSL(2, k) (∞ : OnePoint k)) g ↦
        (⟨OnePoint.map (algebraMap k L) x.val.val,
          (onePoint_map_fix_iff (algebraMap k L) g x.val.val).mpr
              (congrArg Subtype.val x.property)⟩ :
            MulAction.fixedBy (OnePoint L) (ιPSL g))) := fun a b hab ↦ by
    have hmap : OnePoint.map (algebraMap k L) a.val.val = OnePoint.map (algebraMap k L) b.val.val :=
      congrArg Subtype.val hab
    have hpt : a.val.val = b.val.val := by
      cases ha : a.val.val <;> cases hb : b.val.val
      · rfl
      · rw [ha, hb] at hmap; cases hmap
      · rw [ha, hb] at hmap; cases hmap
      · rw [ha, hb] at hmap
        exact congrArg OnePoint.some ((algebraMap k L).injective (OnePoint.coe_eq_coe.mp hmap))
    exact Subtype.ext (Subtype.ext hpt)
  have hle : Nat.card (MulAction.fixedBy (MulAction.orbit PSL(2, k) (∞ : OnePoint k)) g) ≤
      Nat.card (MulAction.fixedBy (OnePoint L) (ιPSL g)) :=
    Nat.card_le_card_of_injective _ hinj
  by_cases hg3 : g ^ 3 = 1
  · exact hle.trans (by rw [hpair.1 hg3]; decide)
  · exact hle.trans (hpair.2 hg3).le

end SmallFieldChecks

end Matrix.ProjectiveSpecialLinearGroup

end
