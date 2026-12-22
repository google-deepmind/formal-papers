/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

import PaperLib.GroupTheory.SpecialLinearTwo.Automorphisms
import PaperLib.GroupTheory.SpecialLinearTwo.DihedralSubgroups
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

/-!
# Klein-Four Subgroups of `PSL(2, k)` and Subgroups of `A_4`

This module establishes the foundational Klein-four and alternating-group subgroup results used
to count Klein-four (`V_4 ≅ D_4`) and tetrahedral (`A_4`) subgroups of $\mathrm{PSL}(2, k)$ over
a finite field $k$ of odd characteristic:

1. **Klein-four generation**: any two distinct commuting involutions in a group generate a
   subgroup isomorphic to `DihedralGroup 2` with explicit four-element carrier `{1, x, y, x * y}`.
2. **Subgroups of `A_4`**: every group isomorphic to `alternatingGroup (Fin 4)` has a unique
   subgroup of cardinality `4` (which is normal and isomorphic to `DihedralGroup 2`) and exactly
   `4` subgroups of cardinality `3`.
3. **Involutions and anticommutation in `PSL(2, k)`**: over a field `k` of odd characteristic,
   an element `[A] ∈ PSL(2, k)` has order `2` if and only if `A` has trace `0`, and two trace-zero
   matrices `A, B ∈ SL(2, k)` anticommute if and only if `[A] ≠ [B]` and `[A]` commutes with `[B]`.
4. **Klein-four subgroup count**: over any finite field `k` of odd characteristic and cardinality
   $q = \lvert k \rvert$, $\mathrm{PSL}(2, k)$ contains exactly $q(q^2 - 1)/24$ subgroups
   isomorphic to `DihedralGroup 2`.

All results are proved under standard Lean axioms.

## Main declarations

* `FiniteField.exists_sq_add_mul_sq`.
* `Subgroup.natCard_orderOf_three_eq_two_mul`.
* `Subgroup.kleinFour_of_commuting_involutions`.
* `Subgroup.existsUnique_kleinFour_of_mulEquiv_alternating_fin_four`.
* `Subgroup.natCard_order_three_subgroups_of_mulEquiv_alternating_fin_four`.
* `Matrix.ProjectiveSpecialLinearGroup.orderOf_mk_eq_two_iff_trace_eq_zero`.
* `Matrix.ProjectiveSpecialLinearGroup.anticommute_iff_ne_and_commute`.
* `Matrix.ProjectiveSpecialLinearGroup.natCard_kleinFour_subgroups`.

## References

* Barbara Maenhaut, Jeremy Mitchell, Anna Puskas, *An Infinite Family of Connected
  1-Factorisations of Complete 3-Uniform Hypergraphs*, arXiv:2307.13196 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped MatrixGroups

/-! ### 1. Elementary finite counting, quadratic-form, and `2 × 2` matrix helpers -/

section PrivateHelpers

private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma mat2_det {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by rw [Matrix.det_fin_two]; rfl

private lemma mat2_trace {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).trace = a + d := by rw [Matrix.trace_fin_two]; rfl

private lemma pow_eq_one_of_orderOf {G : Type*} [Group G] {g : G} {n : ℕ} (h : orderOf g = n) :
    g ^ n = 1 := by
  have hp := pow_orderOf_eq_one g; rwa [h] at hp

private lemma ne_one_of_orderOf {G : Type*} [Group G] {g : G} {n : ℕ}
    (h : orderOf g = n) (hn : n ≠ 1) : g ≠ 1 :=
  fun h1 ↦ hn (by rw [h1, orderOf_one] at h; exact h.symm)

private lemma cayley_hamilton_fin_two {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) : A ^ 2 = A.trace • A - 1 := by
  rw [Matrix.det_fin_two] at hdet; rw [sq, Matrix.trace_fin_two]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma natCard_eq_mul_of_fiber_card {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (m : ℕ) (hfib : ∀ b : β, Nat.card {a : α // f a = b} = m) :
    Nat.card α = m * Nat.card β := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have heq : α ≃ Σ b : β, {a : α // f a = b} :=
    ⟨fun a ↦ ⟨f a, ⟨a, rfl⟩⟩, fun p ↦ p.2.val, fun _ ↦ rfl, fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl⟩
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_congr rfl fun b _ ↦ by rw [← Nat.card_eq_fintype_card, hfib b],
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

private lemma finite_subgroup_of_finite {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective

private def subgroupMapEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Subgroup G ≃ Subgroup H where
  toFun K := K.map e.toMonoidHom
  invFun K := K.map e.symm.toMonoidHom
  left_inv K := by
    ext g; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ by rwa [← h, e.symm_apply_apply],
      fun hg ↦ ⟨e g, ⟨g, hg, rfl⟩, e.symm_apply_apply g⟩⟩
  right_inv K := by
    ext h; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, heq⟩ ↦ by rwa [← heq, e.apply_symm_apply],
      fun hh ↦ ⟨e.symm h, ⟨h, hh, rfl⟩, e.apply_symm_apply h⟩⟩

private lemma natCard_ne_one_eq_sub_one {G : Type*} [Group G] [Finite G] :
    Nat.card {x : G // x ≠ 1} = Nat.card G - 1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : Finset.univ.filter (fun x : G ↦ x ≠ 1) = (Finset.univ : Finset G).erase 1 := by ext; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card]

private lemma odd_and_three_le_natCard {k : Type*} [Field k] [Finite k] [NeZero (2 : k)] :
    Odd (Nat.card k) ∧ 3 ≤ Nat.card k := by
  have hnot2 : ¬ 2 ∣ Nat.card k := fun h2 ↦ by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Multiplicative k) 2 h2
    have hx_ne : Multiplicative.toAdd x ≠ 0 := fun h0 ↦
      ne_one_of_orderOf hx (by decide) (by simpa using congrArg Multiplicative.ofAdd h0)
    have hadd : Multiplicative.toAdd x + Multiplicative.toAdd x = 0 := by
      simpa [sq] using congrArg Multiplicative.toAdd (pow_eq_one_of_orderOf hx)
    exact (mul_ne_zero (NeZero.ne 2) hx_ne) (by rw [two_mul]; exact hadd)
  obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp fun h ↦ hnot2 (even_iff_two_dvd.mp h)
  have hgt1 : 1 < Nat.card k := Finite.one_lt_card
  exact ⟨⟨m, hm⟩, by omega⟩

end PrivateHelpers

namespace FiniteField

/-- Over any finite field `k` of odd characteristic, for any nonzero `α : k` and any `d : k`,
the diagonal binary quadratic form `u ^ 2 + α * v ^ 2` represents `d`. -/
theorem exists_sq_add_mul_sq {k : Type*} [Field k] [Finite k] [NeZero (2 : k)]
    {α : k} (hα : α ≠ 0) (d : k) : ∃ u v : k, u ^ 2 + α * v ^ 2 = d := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let S₁ : Finset k := Finset.univ.image (fun u : k ↦ u ^ 2)
  let S₂ : Finset k := S₁.image (fun s : k ↦ d - α * s)
  have h0S₁ : (0 : k) ∈ S₁ := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by ring⟩
  have hS₁_card : 2 * S₁.card = Fintype.card k + 1 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset k)) (t := S₁)
      (f := fun u : k ↦ u ^ 2) (fun x _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x))
    rw [Finset.card_univ, ← Finset.add_sum_erase _ _ h0S₁] at hfib
    have h0fib : ({x ∈ (Finset.univ : Finset k) | x ^ 2 = 0}).card = 1 := by
      rw [show {x ∈ (Finset.univ : Finset k) | x ^ 2 = 0} = ({0} : Finset k) by ext; simp,
        Finset.card_singleton]
    have hnefib : ∀ s ∈ S₁.erase 0, ({x ∈ (Finset.univ : Finset k) | x ^ 2 = s}).card = 2 := by
      intro s hs
      obtain ⟨hs0, hsS₁⟩ := Finset.mem_erase.mp hs
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hsS₁
      have hu0 : u ≠ 0 := fun h0 ↦ hs0 (by rw [← hu, h0]; ring)
      have hune : u ≠ -u := fun h ↦ mul_ne_zero (NeZero.ne 2) hu0 (by linear_combination h)
      have hset : {x ∈ (Finset.univ : Finset k) | x ^ 2 = s} = ({u, -u} : Finset k) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hu, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hset, Finset.card_pair hune]
    rw [h0fib, Finset.sum_congr rfl hnefib, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem h0S₁] at hfib
    have hpos : 1 ≤ S₁.card := Finset.one_le_card.mpr ⟨0, h0S₁⟩
    omega
  have hS₂_card : S₂.card = S₁.card := Finset.card_image_of_injective S₁ fun _ _ h ↦
    mul_left_cancel₀ hα (by linear_combination -h)
  have hnot_disj : ¬ Disjoint S₁ S₂ := fun hdisj ↦ by
    have hle : (S₁ ∪ S₂).card ≤ Fintype.card k := by simpa using Finset.card_le_univ (S₁ ∪ S₂)
    rw [Finset.card_union_of_disjoint hdisj, hS₂_card] at hle; omega
  obtain ⟨c, hc₁, hc₂⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hc₁
  obtain ⟨s, hs, hcs⟩ := Finset.mem_image.mp hc₂
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hs
  exact ⟨u, v, by linear_combination hu - hcs + α * hv⟩

end FiniteField

/-! ### 2. Klein-four generation and subgroups of `alternatingGroup (Fin 4)` -/

namespace Subgroup

/-- In any finite group `G`, the number of elements of order `3` equals twice the number of
subgroups of `G` of cardinality `3`. -/
theorem natCard_orderOf_three_eq_two_mul {G : Type*} [Group G] [Finite G] :
    Nat.card {g : G // orderOf g = 3} = 2 * Nat.card {C : Subgroup G // Nat.card C = 3} := by
  have _ : Finite (Subgroup G) := finite_subgroup_of_finite
  refine natCard_eq_mul_of_fiber_card
    (fun g : {g : G // orderOf g = 3} ↦
      (⟨Subgroup.zpowers g.val, by rw [Nat.card_zpowers, g.property]⟩ : {C : Subgroup G //
          Nat.card C = 3}))
    2 fun ⟨C, hC⟩ ↦ ?_
  have heq : {g : {g : G // orderOf g = 3} //
      (⟨Subgroup.zpowers g.val, by rw [Nat.card_zpowers, g.property]⟩ :
        {C : Subgroup G // Nat.card C = 3}) = ⟨C, hC⟩} ≃ {x : C // x ≠ 1} :=
    { toFun := fun ⟨⟨g, hg⟩, hEq⟩ ↦
        have hCeq : Subgroup.zpowers g = C := congrArg Subtype.val hEq
        ⟨⟨g, hCeq ▸ Subgroup.mem_zpowers g⟩,
         fun h1 ↦ ne_one_of_orderOf hg (by decide) (congrArg Subtype.val h1)⟩
      invFun := fun ⟨x, hx1⟩ ↦
        have hord : orderOf (x : G) = 3 := by
          rw [Subgroup.orderOf_coe]
          rcases Nat.prime_three.eq_one_or_self_of_dvd _ (hC ▸ _root_.orderOf_dvd_natCard x) with
            h1 | h3
          · exact absurd (orderOf_eq_one_iff.mp h1) hx1
          · exact h3
        ⟨⟨x.val, hord⟩, Subtype.ext (Subgroup.eq_of_le_of_card_ge
            (Subgroup.zpowers_le.mpr x.property)
          (by rw [Nat.card_zpowers, hord, hC]))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr heq, natCard_ne_one_eq_sub_one, hC]

/-- Two distinct commuting involutions `x, y` in any group generate a subgroup isomorphic to
`DihedralGroup 2` (`V_4`) whose underlying set is `{1, x, y, x * y}`. -/
theorem kleinFour_of_commuting_involutions {G : Type*} [Group G] {x y : G}
    (hx : orderOf x = 2) (hy : orderOf y = 2) (hne : x ≠ y) (hcomm : Commute x y) :
    Nonempty (Subgroup.closure ({x, y} : Set G) ≃* DihedralGroup 2) ∧
      (Subgroup.closure ({x, y} : Set G) : Set G) = {1, x, y, x * y} := by
  have hx2 : x * x = 1 := by rw [← sq]; exact pow_eq_one_of_orderOf hx
  have hy2 : y * y = 1 := by rw [← sq]; exact pow_eq_one_of_orderOf hy
  have hx1 : x ≠ 1 := ne_one_of_orderOf hx (by decide)
  have hy1 : y ≠ 1 := ne_one_of_orderOf hy (by decide)
  have hxy1 : x * y ≠ 1 := fun h1 ↦ hne (by rw [← mul_one x, ← hy2, ← mul_assoc, h1, one_mul])
  have hxyx : x * y ≠ x := fun h ↦ hy1 (mul_left_cancel (h.trans (mul_one x).symm))
  have hxyy : x * y ≠ y := fun h ↦ hx1 (mul_right_cancel (h.trans (one_mul y).symm))
  have hxy2 : (x * y) * (x * y) = 1 := by
    rw [mul_assoc, ← mul_assoc y, hcomm.eq.symm, mul_assoc x, hy2, mul_one, hx2]
  have hxx_y : x * (x * y) = y := by rw [← mul_assoc, hx2, one_mul]
  have hy_xy : y * (x * y) = x := by rw [← mul_assoc, hcomm.eq.symm, mul_assoc, hy2, mul_one]
  have hxy_x : (x * y) * x = y := by rw [mul_assoc, hcomm.eq.symm, ← mul_assoc, hx2, one_mul]
  have hxy_y : (x * y) * y = x := by rw [mul_assoc, hy2, mul_one]
  let K : Subgroup G :=
    { carrier := {1, x, y, x * y}
      one_mem' := by simp
      mul_mem' := by
        rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, one_mul, mul_one, hx2, hy2, hxy2,
            hxx_y, hy_xy, hxy_x, hxy_y, hcomm.eq.symm, true_or, or_true]
      inv_mem' := by
        rintro a (rfl | rfl | rfl | rfl) <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, inv_one,
            inv_eq_of_mul_eq_one_right hx2, inv_eq_of_mul_eq_one_right hy2,
            inv_eq_of_mul_eq_one_right hxy2, true_or, or_true] }
  have hKeq : Subgroup.closure ({x, y} : Set G) = K :=
    le_antisymm (by rw [Subgroup.closure_le]; rintro g (rfl | rfl) <;> simp [K]) <| by
      rintro g (rfl | rfl | rfl | rfl)
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))
  have hK_fin : Finite K := Set.toFinite ({1, x, y, x * y} : Set G)
  have hK_card : Nat.card K = 4 := by
    classical
    change Nat.card ({1, x, y, x * y} : Set G) = 4
    rw [Nat.card_coe_set_eq,
      Set.ncard_insert_of_notMem (by simp [hx1.symm, hy1.symm, hxy1.symm]),
      Set.ncard_insert_of_notMem (by simp [hne, hxyx.symm]), Set.ncard_pair hxyy.symm]
  let xK : K := ⟨x, by simp [K]⟩; let yK : K := ⟨y, by simp [K]⟩
  let C : Subgroup K := Subgroup.zpowers xK
  have hxK_ord : orderOf xK = 2 := by rw [← Subgroup.orderOf_coe]; exact hx
  have hC_card : Nat.card C = 2 := by rw [Nat.card_zpowers, hxK_ord]
  have hC_idx : C.index = 2 := by have := C.card_mul_index; rw [hC_card, hK_card] at this; omega
  have hyC : yK ∉ C := fun hy_mem ↦ by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hy_mem
    have hmod : xK ^ m = xK ^ (m % (2 : ℤ)) := by rw [← zpow_mod_orderOf, hxK_ord]; rfl
    rw [hmod] at hm
    rcases Int.emod_two_eq_zero_or_one m with h0 | h1
    · rw [h0, zpow_zero] at hm; exact hy1 (congrArg Subtype.val hm).symm
    · rw [h1, zpow_one] at hm; exact hne (congrArg Subtype.val hm)
  have hyK2 : yK ^ 2 = 1 := Subtype.ext (by rw [Subgroup.coe_pow, sq]; exact hy2)
  have hconj : ∀ c ∈ C, yK * c * yK⁻¹ = c⁻¹ := fun c hc ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
    have hcomm_z : yK * xK ^ m = xK ^ m * yK :=
      (Commute.zpow_right (Subtype.ext hcomm.eq.symm) m).eq
    have hxK_inv : xK⁻¹ = xK := inv_eq_of_mul_eq_one_right (Subtype.ext hx2)
    rw [hcomm_z, mul_inv_cancel_right]
    conv_lhs => rw [← hxK_inv]
    rw [inv_zpow]
  obtain ⟨eK⟩ := DihedralGroup.mulEquiv_of_index_two_isCyclic hC_idx hyC hyK2 hconj
  rw [hC_card] at eK
  exact ⟨⟨(MulEquiv.subgroupCongr hKeq).trans eK⟩, by rw [hKeq]; rfl⟩

section AlternatingFinFour

private def mkAlt4 (a b c d : Fin 4) (h1 : a ≠ b) (h2 : c ≠ d) : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap a b * Equiv.swap c d, by
    change Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c d) = 1
    rw [map_mul, Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2]; rfl⟩

private def alt4V1 : alternatingGroup (Fin 4) := mkAlt4 0 1 2 3 (by decide) (by decide)

private def alt4V2 : alternatingGroup (Fin 4) := mkAlt4 0 2 1 3 (by decide) (by decide)

private def alt4V3 : alternatingGroup (Fin 4) := mkAlt4 0 3 1 2 (by decide) (by decide)

private def alt4C3 : alternatingGroup (Fin 4) := mkAlt4 0 1 1 2 (by decide) (by decide)

private lemma alt4_ext {a b : alternatingGroup (Fin 4)}
    (h : ∀ i : Fin 4, a.val i = b.val i) : a = b := Subtype.ext (Equiv.ext h)

private def alt4KleinFour : Subgroup (alternatingGroup (Fin 4)) := Subgroup.closure {alt4V1, alt4V2}

private lemma alt4KleinFour_spec :
    Nonempty (alt4KleinFour ≃* DihedralGroup 2) ∧
      (alt4KleinFour : Set (alternatingGroup (Fin 4))) = {1, alt4V1, alt4V2, alt4V3} := by
  have hord2 : ∀ g : alternatingGroup (Fin 4),
      (∀ i : Fin 4, (g ^ 2).val i = i) → g.val 0 ≠ 0 → orderOf g = 2 := fun g h2 h0 ↦
    orderOf_eq_prime (alt4_ext h2) (fun h1 ↦ h0 (by rw [h1]; rfl))
  have hv1 := hord2 alt4V1 (fun i ↦ by fin_cases i <;> decide) (by decide)
  have hv2 := hord2 alt4V2 (fun i ↦ by fin_cases i <;> decide) (by decide)
  have hv12_ne : alt4V1 ≠ alt4V2 := fun h ↦ by
    have := congrArg (fun g : alternatingGroup (Fin 4) ↦ g.val 0) h; revert this; decide
  have hv12_comm : Commute alt4V1 alt4V2 := alt4_ext fun i ↦ by fin_cases i <;> decide
  have hv12_eq : alt4V1 * alt4V2 = alt4V3 := alt4_ext fun i ↦ by fin_cases i <;> decide
  have h := kleinFour_of_commuting_involutions hv1 hv2 hv12_ne hv12_comm
  rw [hv12_eq] at h; exact h

private lemma alt4_mem_kleinFour_or_orderOf_three (g : alternatingGroup (Fin 4)) :
    g ∈ alt4KleinFour ∨ orderOf g = 3 := by
  have hc_ord : orderOf alt4C3 = 3 := orderOf_eq_prime
    (alt4_ext fun i ↦ by fin_cases i <;> decide) (fun h ↦ by
      have := congrArg (fun x : alternatingGroup (Fin 4) ↦ x.val 0) h; revert this; decide)
  obtain ⟨⟨eV⟩, hcar⟩ := alt4KleinFour_spec
  have hVcard : Nat.card alt4KleinFour = 4 := by
    rw [Nat.card_congr eV.toEquiv, DihedralGroup.nat_card]
  let mulMap : alt4KleinFour × Fin 3 → alternatingGroup (Fin 4) :=
      fun p ↦ p.1.val * alt4C3 ^ p.2.val
  have hmul_inj : Function.Injective mulMap := by
    rintro ⟨v₁, r₁⟩ ⟨v₂, r₂⟩ hEq; dsimp only [mulMap] at hEq
    set w : alt4KleinFour := v₂⁻¹ * v₁
    have hw4 : orderOf w.val ∣ 4 := by
      have hd := _root_.orderOf_dvd_natCard w; rw [hVcard] at hd; rwa [Subgroup.orderOf_coe]
    have hw3 : orderOf w.val ∣ 3 := by
      have hw_eq : w.val = alt4C3 ^ r₂.val * (alt4C3 ^ r₁.val)⁻¹ := by
        change v₂.val⁻¹ * v₁.val = _
        calc v₂.val⁻¹ * v₁.val = v₂.val⁻¹ * (v₁.val * alt4C3 ^ r₁.val) * (alt4C3 ^ r₁.val)⁻¹ :=
            by group
          _ = alt4C3 ^ r₂.val * (alt4C3 ^ r₁.val)⁻¹ := by rw [hEq]; group
      have hw_mem : w.val ∈ Subgroup.zpowers alt4C3 := by
        rw [hw_eq]
        exact (Subgroup.zpowers alt4C3).mul_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
          ((Subgroup.zpowers alt4C3).inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))
      have hd := _root_.orderOf_dvd_natCard (⟨w.val, hw_mem⟩ : Subgroup.zpowers alt4C3)
      rw [Nat.card_zpowers, hc_ord, ← Subgroup.orderOf_coe] at hd; exact hd
    have hv12 : v₁ = v₂ := Subtype.ext (inv_mul_eq_one.mp
      (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd hw4 hw3)))).symm
    subst hv12
    have h1 := congrArg (fun x : alternatingGroup (Fin 4) ↦ x.val 0) (mul_left_cancel hEq)
    refine Prod.ext rfl ?_
    fin_cases r₁ <;> fin_cases r₂ <;> first | rfl | (exfalso; revert h1; decide)
  have hmul_bij : Function.Bijective mulMap := by
    classical
    let _ : Fintype alt4KleinFour := Fintype.ofFinite _
    let _ : Fintype (alternatingGroup (Fin 4)) := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card mulMap).mpr ⟨hmul_inj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hVcard, nat_card_alternatingGroup, Nat.card_fin]; decide
  obtain ⟨⟨⟨v, hv⟩, r⟩, hvr⟩ := hmul_bij.2 g
  subst hvr; dsimp only [mulMap]
  have hv_mem : v ∈ ({1, alt4V1, alt4V2, alt4V3} : Set (alternatingGroup (Fin 4))) := hcar ▸ hv
  have hcheck : ∀ x : alternatingGroup (Fin 4),
      (∀ i : Fin 4, (x ^ 3).val i = i) → (∃ i : Fin 4, x.val i ≠ i) → orderOf x = 3 :=
    fun x h3 ⟨i, hi⟩ ↦ orderOf_eq_prime (alt4_ext h3) (fun h1 ↦ hi (by rw [h1]; rfl))
  fin_cases r
  · left; simpa using hv
  · right; rcases hv_mem with rfl | rfl | rfl | rfl <;>
      exact hcheck _ (fun i ↦ by fin_cases i <;> decide) (by decide)
  · right; rcases hv_mem with rfl | rfl | rfl | rfl <;>
      exact hcheck _ (fun i ↦ by fin_cases i <;> decide) (by decide)

private lemma alt4_mem_kleinFour_iff_pow_four (g : alternatingGroup (Fin 4)) :
    g ∈ alt4KleinFour ↔ g ^ 4 = 1 := by
  refine ⟨fun hg ↦ ?_, fun hg4 ↦ ?_⟩
  · rcases (alt4KleinFour_spec.2 ▸ hg :
        g ∈ ({1, alt4V1, alt4V2, alt4V3} : Set (alternatingGroup (Fin 4)))) with
      rfl | rfl | rfl | rfl <;> exact alt4_ext fun i ↦ by fin_cases i <;> decide
  · rcases alt4_mem_kleinFour_or_orderOf_three g with hmem | hord
    · exact hmem
    · have : 3 ∣ 4 := hord ▸ orderOf_dvd_of_pow_eq_one hg4; omega

private lemma alt4KleinFour_normal : alt4KleinFour.Normal :=
  ⟨fun _ hn _ ↦ (alt4_mem_kleinFour_iff_pow_four _).mpr <| by
    rw [conj_pow, (alt4_mem_kleinFour_iff_pow_four _).mp hn, mul_one, mul_inv_cancel]⟩

private lemma alt4_unique_kleinFour_subgroup (K : Subgroup (alternatingGroup (Fin 4)))
    (hK : Nat.card K = 4) : K = alt4KleinFour := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have hle : K ≤ alt4KleinFour := fun g hg ↦ (alt4_mem_kleinFour_iff_pow_four g).mpr <| by
    have h := pow_card_eq_one (x := (⟨g, hg⟩ : K))
    rw [← Nat.card_eq_fintype_card, hK] at h; exact congrArg Subtype.val h
  obtain ⟨⟨e⟩, _⟩ := alt4KleinFour_spec
  exact Subgroup.eq_of_le_of_card_ge hle
    (by rw [hK, Nat.card_congr e.toEquiv, DihedralGroup.nat_card])

/-- Every group isomorphic to `alternatingGroup (Fin 4)` has a unique subgroup of cardinality `4`;
moreover, that subgroup is normal and isomorphic to `DihedralGroup 2`. -/
theorem existsUnique_kleinFour_of_mulEquiv_alternating_fin_four {G : Type*} [Group G]
    (hG : Nonempty (G ≃* alternatingGroup (Fin 4))) :
    ∃ V : Subgroup G,
      V.Normal ∧ Nonempty (V ≃* DihedralGroup 2) ∧ Nat.card V = 4 ∧
      ∀ W : Subgroup G, Nat.card W = 4 → W = V := by
  obtain ⟨e⟩ := hG
  let V : Subgroup G := alt4KleinFour.map e.symm.toMonoidHom
  obtain ⟨⟨eD⟩, _⟩ := alt4KleinFour_spec
  have hV_iso : Nonempty (V ≃* DihedralGroup 2) :=
    ⟨(e.symm.subgroupMap alt4KleinFour).symm.trans eD⟩
  have hV_card : Nat.card V = 4 := by
    obtain ⟨eV⟩ := hV_iso
    rw [Nat.card_congr eV.toEquiv, DihedralGroup.nat_card]
  have hV_norm : V.Normal := by
    refine ⟨fun a ha b ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp ha
    have hconj : e b * x * (e b)⁻¹ ∈ alt4KleinFour := alt4KleinFour_normal.conj_mem _ hx (e b)
    refine Subgroup.mem_map.mpr ⟨e b * x * (e b)⁻¹, hconj, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, e.symm_apply_apply]
  refine ⟨V, hV_norm, hV_iso, hV_card, fun W hW ↦ ?_⟩
  have hW_card : Nat.card (W.map e.toMonoidHom) = 4 :=
    (Nat.card_congr (e.subgroupMap W).toEquiv).symm.trans hW
  have hEq := alt4_unique_kleinFour_subgroup _ hW_card
  exact ((subgroupMapEquiv e).symm_apply_apply W).symm.trans
    (congrArg (subgroupMapEquiv e).symm hEq)

/-- Every group isomorphic to `alternatingGroup (Fin 4)` has exactly `4` subgroups of
cardinality `3`. -/
theorem natCard_order_three_subgroups_of_mulEquiv_alternating_fin_four {G : Type*} [Group G]
    (hG : Nonempty (G ≃* alternatingGroup (Fin 4))) :
    Nat.card {C : Subgroup G // Nat.card C = 3} = 4 := by
  obtain ⟨e⟩ := hG
  have heq : {C : Subgroup G // Nat.card C = 3} ≃
      {C : Subgroup (alternatingGroup (Fin 4)) // Nat.card C = 3} :=
    { toFun := fun ⟨C, hC⟩ ↦
        ⟨subgroupMapEquiv e C, by rw [← hC]; exact (Nat.card_congr (e.subgroupMap C).toEquiv).symm⟩
      invFun := fun ⟨C, hC⟩ ↦
        ⟨(subgroupMapEquiv e).symm C, by
          rw [← hC]; exact (Nat.card_congr (e.symm.subgroupMap C).toEquiv).symm⟩
      left_inv := fun ⟨C, _⟩ ↦ Subtype.ext ((subgroupMapEquiv e).symm_apply_apply C)
      right_inv := fun ⟨C, _⟩ ↦ Subtype.ext ((subgroupMapEquiv e).apply_symm_apply C) }
  rw [Nat.card_congr heq]
  have htwo := natCard_orderOf_three_eq_two_mul (G := alternatingGroup (Fin 4))
  have h8 : Nat.card {g : alternatingGroup (Fin 4) // orderOf g = 3} = 8 := by
    classical
    have hdisj : ∀ g : alternatingGroup (Fin 4), g ∈ alt4KleinFour → orderOf g ≠ 3 :=
      fun g hg h3 ↦ by
        have h4 := (alt4_mem_kleinFour_iff_pow_four g).mp hg
        have : 3 ∣ 4 := h3 ▸ orderOf_dvd_of_pow_eq_one h4; omega
    have heq_sum : alternatingGroup (Fin 4) ≃
        alt4KleinFour ⊕ {g : alternatingGroup (Fin 4) // orderOf g = 3} :=
      { toFun := fun g ↦
          if hg : g ∈ alt4KleinFour then Sum.inl ⟨g, hg⟩
          else Sum.inr ⟨g, (alt4_mem_kleinFour_or_orderOf_three g).resolve_left hg⟩
        invFun := fun s ↦ match s with | Sum.inl x => x.val | Sum.inr x => x.val
        left_inv := fun g ↦ by by_cases hg : g ∈ alt4KleinFour <;> simp [hg]
        right_inv := fun s ↦ by
          rcases s with ⟨g, hg⟩ | ⟨g, hg⟩
          · simp [hg]
          · simp [show g ∉ alt4KleinFour from fun hm ↦ hdisj g hm hg] }
    obtain ⟨⟨eV⟩, _⟩ := alt4KleinFour_spec
    have hsum := Nat.card_congr heq_sum
    rw [Nat.card_sum, nat_card_alternatingGroup, Nat.card_fin,
      Nat.card_congr eV.toEquiv, DihedralGroup.nat_card] at hsum
    change 24 / 2 = 4 + Nat.card {g : alternatingGroup (Fin 4) // orderOf g = 3} at hsum; omega
  omega

end AlternatingFinFour

end Subgroup

/-! ### 3. Involutions, anticommutation, and Klein-four subgroup count in `PSL(2, k)` -/

namespace Matrix.ProjectiveSpecialLinearGroup

section KleinFourCount

private lemma mk_neg_eq {k : Type*} [Field k] (A : SL(2, k)) :
    ((-A : SL(2, k)) : PSL(2, k)) = (A : PSL(2, k)) :=
  mk_eq_mk_iff.mpr (Or.inr (neg_neg A).symm)

private lemma sl_ne_neg_self {k : Type*} [Field k] [NeZero (2 : k)] (A : SL(2, k)) : A ≠ -A := by
  intro h
  have h2A : (2 : k) • (A : Matrix (Fin 2) (Fin 2) k) = 0 := by
    have hv := congrArg (fun X : SL(2, k) ↦ (X : Matrix (Fin 2) (Fin 2) k)) h
    rw [Matrix.SpecialLinearGroup.coe_neg] at hv; rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hv
  have hA0 := (smul_eq_zero.mp h2A).resolve_left (NeZero.ne 2)
  have hdet := A.det_coe; rw [hA0, Matrix.det_zero] at hdet; exact zero_ne_one hdet

private lemma mk_eq_one_of_eq_smul_one {k : Type*} [Field k] {M : SL(2, k)} {c : k}
    (h : (M : Matrix (Fin 2) (Fin 2) k) = c • (1 : Matrix (Fin 2) (Fin 2) k)) :
    (M : PSL(2, k)) = 1 := by
  have hc2 : c ^ 2 = 1 := by
    have hdet := M.det_coe
    rw [h, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet; exact hdet
  rcases sq_eq_one_iff.mp hc2 with rfl | rfl
  · have : M = 1 := Subtype.ext (by rw [h, one_smul]; rfl); rw [this, QuotientGroup.mk_one]
  · have : M = -1 := Subtype.ext (by rw [h, neg_one_smul]; rfl)
    rw [this, mk_neg_eq, QuotientGroup.mk_one]

private lemma mk_eq_one_of_sq_eq_one {k : Type*} [Field k] [NeZero (2 : k)] {C : SL(2, k)}
    (hC2 : (C : Matrix (Fin 2) (Fin 2) k) ^ 2 = 1) : (C : PSL(2, k)) = 1 := by
  have hch := cayley_hamilton_fin_two (C : Matrix (Fin 2) (Fin 2) k) C.det_coe
  rw [hC2] at hch
  have hsc : (C : Matrix (Fin 2) (Fin 2) k).trace • (C : Matrix (Fin 2) (Fin 2) k) =
      (2 : k) • (1 : Matrix (Fin 2) (Fin 2) k) := by rw [two_smul]; exact eq_add_of_sub_eq hch.symm
  have htr : (C : Matrix (Fin 2) (Fin 2) k).trace ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hsc
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 0) hsc
    simp at h00; exact (NeZero.ne 2) h00.symm
  exact mk_eq_one_of_eq_smul_one (c := (C : Matrix (Fin 2) (Fin 2) k).trace⁻¹ * 2) <| by
    rw [← smul_smul, ← hsc, smul_smul, inv_mul_cancel₀ htr, one_smul]

private lemma card_sl_mk_fiber_eq_two {k : Type*} [Field k] [Finite k] [NeZero (2 : k)]
    {P : SL(2, k) → Prop} (hneg : ∀ A, P A → P (-A)) (A₀ : SL(2, k)) (hA₀ : P A₀) :
    Nat.card {A : {A : SL(2, k) // P A} // (A.val : PSL(2, k)) = (A₀ : PSL(2, k))} = 2 := by
  classical
  let _ : Fintype {A : {A : SL(2, k) // P A} // (A.val : PSL(2, k)) = (A₀ : PSL(2, k))} :=
    Fintype.ofFinite _
  let x₁ : {A : {A : SL(2, k) // P A} // (A.val : PSL(2, k)) = (A₀ : PSL(2, k))} := ⟨⟨A₀, hA₀⟩, rfl⟩
  let x₂ : {A : {A : SL(2, k) // P A} // (A.val : PSL(2, k)) = (A₀ : PSL(2, k))} :=
    ⟨⟨-A₀, hneg A₀ hA₀⟩, mk_neg_eq A₀⟩
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  have huniv : (Finset.univ : Finset _) = {x₁, x₂} := by
    ext ⟨⟨B, hB⟩, hEq⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases mk_eq_mk_iff.mp hEq.symm with rfl | rfl
    · exact Or.inl (Subtype.ext (Subtype.ext rfl))
    · exact Or.inr (Subtype.ext (Subtype.ext rfl))
  rw [huniv, Finset.card_pair (fun h ↦ sl_ne_neg_self A₀ (congrArg (fun x ↦ x.val.val) h))]

private lemma sq_eq_neg_one_of_trace_zero {k : Type*} [Field k] (A : SL(2, k))
    (htr : (A : Matrix (Fin 2) (Fin 2) k).trace = 0) :
    (A : Matrix (Fin 2) (Fin 2) k) ^ 2 = -1 := by
  rw [cayley_hamilton_fin_two _ A.det_coe, htr, zero_smul, zero_sub]

/-- Over a field `k` of odd characteristic, the projective class of `A ∈ SL(2, k)` has order `2`
in `PSL(2, k)` if and only if `A` has trace `0`. -/
theorem orderOf_mk_eq_two_iff_trace_eq_zero {k : Type*} [Field k] [NeZero (2 : k)]
    (A : SL(2, k)) :
    orderOf (A : PSL(2, k)) = 2 ↔ (A : Matrix (Fin 2) (Fin 2) k).trace = 0 := by
  have hch := cayley_hamilton_fin_two (A : Matrix (Fin 2) (Fin 2) k) A.det_coe
  refine ⟨fun hord ↦ ?_, fun htr ↦ ?_⟩
  · have hne1 : (A : PSL(2, k)) ≠ 1 := ne_one_of_orderOf hord (by decide)
    have hsq : (A : PSL(2, k)) ^ 2 = 1 := pow_eq_one_of_orderOf hord
    rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_one, mk_eq_mk_iff] at hsq
    rcases hsq with hA2 | hA2
    · exact absurd (mk_eq_one_of_sq_eq_one (by
        simpa [Matrix.SpecialLinearGroup.coe_pow] using
          congrArg (fun X : SL(2, k) ↦ (X : Matrix (Fin 2) (Fin 2) k)) hA2.symm)) hne1
    · have hA2' : (A : Matrix (Fin 2) (Fin 2) k) ^ 2 = -1 := by
        have h := congrArg (fun X : SL(2, k) ↦ (X : Matrix (Fin 2) (Fin 2) k))
          (neg_eq_iff_eq_neg.mp hA2.symm)
        simpa [Matrix.SpecialLinearGroup.coe_pow] using h
      rw [hA2'] at hch
      have h0 : (A : Matrix (Fin 2) (Fin 2) k).trace • (A : Matrix (Fin 2) (Fin 2) k) = 0 := by
        simpa using eq_add_of_sub_eq hch.symm
      exact (smul_eq_zero.mp h0).resolve_right fun hA0 ↦ by
        have hdet := A.det_coe; rw [hA0, Matrix.det_zero] at hdet; exact zero_ne_one hdet
  · have hA2 : A ^ 2 = -1 := Subtype.ext (by
      rw [Matrix.SpecialLinearGroup.coe_pow]; exact sq_eq_neg_one_of_trace_zero A htr)
    have hsq : (A : PSL(2, k)) ^ 2 = 1 := by
      rw [← QuotientGroup.mk_pow, hA2, mk_neg_eq, QuotientGroup.mk_one]
    refine orderOf_eq_prime hsq fun h1 ↦ ?_
    rw [← QuotientGroup.mk_one, mk_eq_mk_iff] at h1
    rcases h1 with hA1 | hAm1
    · exact NeZero.ne (2 : k)
        ((by rw [← hA1]; simp : (A : Matrix (Fin 2) (Fin 2) k).trace = 2).symm.trans htr)
    · have htr2 : (A : Matrix (Fin 2) (Fin 2) k).trace = -2 := by
        have : A = -1 := by rw [← neg_neg A, hAm1]
        rw [this]; simp
      exact NeZero.ne (2 : k) (by linear_combination -(htr2.symm.trans htr))

private lemma two_mul_natCard_involutions {k : Type*} [Field k] [Finite k] [NeZero (2 : k)] :
    2 * Nat.card {g : PSL(2, k) // orderOf g = 2} =
      Nat.card k * (Nat.card k - 1) + Nat.card {a : k // a ^ 2 = -1} * Nat.card k := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let S₀ := {A : SL(2, k) // (A : Matrix (Fin 2) (Fin 2) k).trace = 0}
  have hproj : Nat.card S₀ = 2 * Nat.card {g : PSL(2, k) // orderOf g = 2} := by
    refine natCard_eq_mul_of_fiber_card
      (fun A : S₀ ↦ (⟨(A.val : PSL(2, k)),
          (orderOf_mk_eq_two_iff_trace_eq_zero A.val).mpr A.property⟩ :
        {g : PSL(2, k) // orderOf g = 2}))
      2 fun ⟨g, hg⟩ ↦ ?_
    obtain ⟨A₀, rfl⟩ := QuotientGroup.mk_surjective g
    have heq : {A : S₀ // (⟨(A.val : PSL(2, k)),
        (orderOf_mk_eq_two_iff_trace_eq_zero A.val).mpr A.property⟩ :
        {g : PSL(2, k) // orderOf g = 2}) = ⟨(A₀ : PSL(2, k)), hg⟩} ≃
        {A : S₀ // (A.val : PSL(2, k)) = (A₀ : PSL(2, k))} :=
      ⟨fun ⟨A, h⟩ ↦ ⟨A, congrArg Subtype.val h⟩, fun ⟨A, h⟩ ↦ ⟨A, Subtype.ext h⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact (Nat.card_congr heq).trans <| card_sl_mk_fiber_eq_two (fun B hB ↦ by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, hB, neg_zero])
      A₀ ((orderOf_mk_eq_two_iff_trace_eq_zero A₀).mp hg)
  rw [← hproj]
  have hsplit : S₀ ≃ (k × kˣ) ⊕ ({a : k // a ^ 2 = -1} × k) :=
    { toFun := fun ⟨A, htr⟩ ↦
        if hb : (A : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 then
          Sum.inr ⟨⟨A 0 0, by
            have h11 : A 1 1 = -A 0 0 := by rw [Matrix.trace_fin_two] at htr; linear_combination htr
            have hdet := A.det_coe; rw [Matrix.det_fin_two, hb, h11, zero_mul, sub_zero] at hdet
            linear_combination -hdet⟩, A 1 0⟩
        else Sum.inl (A 0 0, Units.mk0 _ hb)
      invFun := fun s ↦ match s with
        | Sum.inl (a, b) =>
          ⟨⟨mat2 a b.val (-(a ^ 2 + 1) * (b.val)⁻¹) (-a), by
            rw [mat2_det]; field_simp [b.ne_zero]; ring⟩, by rw [mat2_trace]; ring⟩
        | Sum.inr (⟨a, ha⟩, c) =>
          ⟨⟨mat2 a 0 c (-a), by rw [mat2_det]; linear_combination -ha⟩, by rw [mat2_trace]; ring⟩
      left_inv := fun ⟨A, htr⟩ ↦ by
        have h11 : A 1 1 = -A 0 0 := by rw [Matrix.trace_fin_two] at htr; linear_combination htr
        by_cases hb : (A : Matrix (Fin 2) (Fin 2) k) 0 1 = 0
        · simp only [hb, ↓reduceDIte]; apply Subtype.ext; apply Subtype.ext; ext i j
          fin_cases i <;> fin_cases j <;> simp [mat2, hb, h11]
        · simp only [hb, ↓reduceDIte]
          have hdet := A.det_coe; rw [Matrix.det_fin_two, h11] at hdet
          have hc : -(A 0 0 ^ 2 + 1) * (A 0 1)⁻¹ = A 1 0 := by
            field_simp [hb]; linear_combination hdet
          apply Subtype.ext; apply Subtype.ext; ext i j
          fin_cases i <;> fin_cases j
          · rfl
          · rfl
          · exact hc
          · exact h11.symm
      right_inv := fun s ↦ by
        rcases s with ⟨a, b⟩ | ⟨⟨a, ha⟩, c⟩
        · have hb : (mat2 a b.val (-(a ^ 2 + 1) * b.val⁻¹) (-a)) 0 1 ≠ 0 := b.ne_zero
          simp only [hb, ↓reduceDIte]; exact congrArg Sum.inl (Prod.ext rfl (Units.ext rfl))
        · have hb : (mat2 a (0 : k) c (-a)) 0 1 = 0 := rfl
          simp only [hb, ↓reduceDIte]; rfl }
  rw [Nat.card_congr hsplit, Nat.card_sum, Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card (α := kˣ), Fintype.card_units, ← Nat.card_eq_fintype_card]

/-- Over a field `k` of odd characteristic, two trace-zero matrices `A, B ∈ SL(2, k)` anticommute
if and only if their projective classes in `PSL(2, k)` are distinct and commute. -/
theorem anticommute_iff_ne_and_commute {k : Type*} [Field k] [NeZero (2 : k)]
    {A B : SL(2, k)} (hA : (A : Matrix (Fin 2) (Fin 2) k).trace = 0)
    (hB : (B : Matrix (Fin 2) (Fin 2) k).trace = 0) :
    (A : Matrix (Fin 2) (Fin 2) k) * (B : Matrix (Fin 2) (Fin 2) k) =
        -((B : Matrix (Fin 2) (Fin 2) k) * (A : Matrix (Fin 2) (Fin 2) k)) ↔
      (A : PSL(2, k)) ≠ (B : PSL(2, k)) ∧ Commute (A : PSL(2, k)) (B : PSL(2, k)) := by
  have hA2 := sq_eq_neg_one_of_trace_zero A hA
  have hB2 := sq_eq_neg_one_of_trace_zero B hB
  refine ⟨fun hanti ↦ ?_, fun ⟨hne, hcomm⟩ ↦ ?_⟩
  · have hAB_sl : A * B = -(B * A) := Subtype.ext (by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.SpecialLinearGroup.coe_mul]; exact hanti)
    refine ⟨fun hEq ↦ ?_, ?_⟩
    · have hcomm_mat : (A : Matrix (Fin 2) (Fin 2) k) * B = (B : Matrix (Fin 2) (Fin 2) k) * A := by
        rcases mk_eq_mk_iff.mp hEq with rfl | rfl <;> simp
      have h2AB : (2 : k) • ((A : Matrix (Fin 2) (Fin 2) k) * B) = 0 := by
        rw [two_smul, add_eq_zero_iff_eq_neg]
        exact hanti.trans (congrArg Neg.neg hcomm_mat.symm)
      have hAB0 := (smul_eq_zero.mp h2AB).resolve_left (NeZero.ne 2)
      have hdet : ((A : Matrix (Fin 2) (Fin 2) k) * B).det = 1 := by
        rw [Matrix.det_mul, A.det_coe, B.det_coe, mul_one]
      rw [hAB0, Matrix.det_zero] at hdet; exact zero_ne_one hdet
    · change (A : PSL(2, k)) * (B : PSL(2, k)) = (B : PSL(2, k)) * (A : PSL(2, k))
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hAB_sl, mk_neg_eq]
  · have hmul_eq : ((A * B : SL(2, k)) : PSL(2, k)) = ((B * A : SL(2, k)) : PSL(2, k)) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]; exact hcomm
    rcases mk_eq_mk_iff.mp hmul_eq.symm with hAB | hAB
    · exfalso
      have hABm : (A : Matrix (Fin 2) (Fin 2) k) * B = (B : Matrix (Fin 2) (Fin 2) k) * A :=
        congrArg (fun X : SL(2, k) ↦ (X : Matrix (Fin 2) (Fin 2) k)) hAB
      have hC2 : ((A * B : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) ^ 2 = 1 := by
        calc ((A * B : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) ^ 2
            = (A : Matrix (Fin 2) (Fin 2) k) * ((B : Matrix (Fin 2) (Fin 2) k) * A) * B := by
              rw [sq]; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
          _ = ((A : Matrix (Fin 2) (Fin 2) k) ^ 2) * ((B : Matrix (Fin 2) (Fin 2) k) ^ 2) := by
              rw [← hABm]; simp only [sq, Matrix.mul_assoc]
          _ = 1 := by rw [hA2, hB2, neg_mul_neg, one_mul]
      have hAB1 : (A : PSL(2, k)) * (B : PSL(2, k)) = 1 := by
        simpa [QuotientGroup.mk_mul] using mk_eq_one_of_sq_eq_one hC2
      have hA_sq : (A : PSL(2, k)) ^ 2 = 1 :=
        pow_eq_one_of_orderOf ((orderOf_mk_eq_two_iff_trace_eq_zero A).mpr hA)
      exact hne (by rw [← mul_one (A : PSL(2, k)), ← hAB1, ← mul_assoc, ← sq, hA_sq, one_mul])
    · simpa [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg] using
        congrArg (fun X : SL(2, k) ↦ (X : Matrix (Fin 2) (Fin 2) k)) hAB

private lemma natCard_circle_eq_add_one {k : Type*} [Field k] [Finite k] [NeZero (2 : k)]
    (hnsq : ¬ IsSquare (-1 : k)) :
    Nat.card {p : k × k // p.1 ^ 2 + p.2 ^ 2 = 1} = Nat.card k + 1 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have h2ne : (2 : k) ≠ 0 := NeZero.ne 2
  have hno : ∀ t : k, t ^ 2 + 1 ≠ 0 := fun t ht ↦ hnsq ⟨t, by rw [← sq]; linear_combination -ht⟩
  let toCirc : Option k → {p : k × k // p.1 ^ 2 + p.2 ^ 2 = 1}
    | none => ⟨(-1, 0), by ring⟩
    | some t => ⟨((1 - t ^ 2) * (t ^ 2 + 1)⁻¹, 2 * t * (t ^ 2 + 1)⁻¹), by
        have hd := hno t; field_simp [hd]; ring⟩
  let fromCirc : {p : k × k // p.1 ^ 2 + p.2 ^ 2 = 1} → Option k := fun ⟨(x, y), _⟩ ↦
    if x = -1 then none else some (y * (x + 1)⁻¹)
  have heq : Option k ≃ {p : k × k // p.1 ^ 2 + p.2 ^ 2 = 1} :=
    { toFun := toCirc, invFun := fromCirc
      left_inv := fun o ↦ by
        cases o with
        | none => simp [toCirc, fromCirc]
        | some t =>
          have hd := hno t
          have hx1 : (1 - t ^ 2) * (t ^ 2 + 1)⁻¹ + 1 = 2 * (t ^ 2 + 1)⁻¹ := by
            field_simp [hd]; ring
          have hxne : (1 - t ^ 2) * (t ^ 2 + 1)⁻¹ ≠ -1 := fun h ↦
            mul_ne_zero h2ne (inv_ne_zero hd) (by rw [← hx1]; linear_combination h)
          dsimp only [toCirc, fromCirc]; simp only [hxne, ↓reduceIte, hx1]
          congr 1; field_simp [hd, h2ne]
      right_inv := fun ⟨(x, y), hxy⟩ ↦ by
        dsimp only [fromCirc]
        by_cases hx : x = -1
        · subst hx; simp only [↓reduceIte]
          have hy2 : y ^ 2 = 0 := by linear_combination hxy
          exact Subtype.ext (Prod.ext rfl (eq_zero_of_pow_eq_zero hy2).symm)
        · simp only [hx, ↓reduceIte]
          have hx1 : x + 1 ≠ 0 := fun h ↦ hx (eq_neg_of_add_eq_zero_left h)
          set t := y * (x + 1)⁻¹
          have hden : t ^ 2 + 1 = 2 * (x + 1)⁻¹ := by
            dsimp only [t]; field_simp [hx1]; linear_combination hxy
          refine Subtype.ext (Prod.ext ?_ ?_) <;>
            (dsimp only [toCirc]; rw [hden]; dsimp only [t]; field_simp [hx1, h2ne])
          linear_combination -hxy }
  rw [← Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

private lemma gl_inv_mul_val {k : Type*} [Field k] (P : GL (Fin 2) k) :
    ((P⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) * (P : Matrix (Fin 2) (Fin 2) k) = 1 := by
  change ((P⁻¹ * P : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = 1; rw [inv_mul_cancel]; rfl

private lemma natCard_anticommute_of_conjGL {k : Type*} [Field k]
    (P : GL (Fin 2) k) (A : SL(2, k)) :
    Nat.card {B : SL(2, k) // (B : Matrix (Fin 2) (Fin 2) k).trace = 0 ∧
        (A : Matrix (Fin 2) (Fin 2) k) * (B : Matrix (Fin 2) (Fin 2) k) =
          -((B : Matrix (Fin 2) (Fin 2) k) * (A : Matrix (Fin 2) (Fin 2) k))} =
      Nat.card {B : SL(2, k) // (B : Matrix (Fin 2) (Fin 2) k).trace = 0 ∧
        ((Matrix.SpecialLinearGroup.conjGL P A : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) *
            (B : Matrix (Fin 2) (Fin 2) k) =
          -((B : Matrix (Fin 2) (Fin 2) k) *
            ((Matrix.SpecialLinearGroup.conjGL P A : SL(2, k)) : Matrix (Fin 2) (Fin 2) k))} := by
  have htr_c (Q : GL (Fin 2) k) (M : SL(2, k)) :
      ((Matrix.SpecialLinearGroup.conjGL Q M : SL(2, k)) : Matrix (Fin 2) (Fin 2) k).trace =
        (M : Matrix (Fin 2) (Fin 2) k).trace := by
    rw [Matrix.SpecialLinearGroup.coe_conjGL, Matrix.trace_mul_cycle, gl_inv_mul_val, one_mul]
  have hanti_c (Q : GL (Fin 2) k) (X Y : SL(2, k))
      (h : (X : Matrix (Fin 2) (Fin 2) k) * Y = -((Y : Matrix (Fin 2) (Fin 2) k) * X)) :
      ((Matrix.SpecialLinearGroup.conjGL Q X : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) *
          (Matrix.SpecialLinearGroup.conjGL Q Y : SL(2, k)) =
        -(((Matrix.SpecialLinearGroup.conjGL Q Y : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) *
          (Matrix.SpecialLinearGroup.conjGL Q X : SL(2, k))) := by
    simp only [Matrix.SpecialLinearGroup.coe_conjGL]
    have step (U V : Matrix (Fin 2) (Fin 2) k) :
        (Q : Matrix (Fin 2) (Fin 2) k) * U * (Q⁻¹ : GL (Fin 2) k) * (Q * V * (Q⁻¹ : GL (Fin 2) k)) =
          Q * (U * V) * (Q⁻¹ : GL (Fin 2) k) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Q⁻¹ : GL (Fin 2) k).val Q.val, gl_inv_mul_val, Matrix.one_mul]
    rw [step, step, h, Matrix.mul_neg, Matrix.neg_mul]
  have hinvL (M : SL(2, k)) :
      Matrix.SpecialLinearGroup.conjGL P⁻¹ (Matrix.SpecialLinearGroup.conjGL P M) = M := by
    rw [← Matrix.SpecialLinearGroup.conjGL_symm]
    exact (Matrix.SpecialLinearGroup.conjGL P).symm_apply_apply M
  have hinvR (M : SL(2, k)) :
      Matrix.SpecialLinearGroup.conjGL P (Matrix.SpecialLinearGroup.conjGL P⁻¹ M) = M := by
    rw [← Matrix.SpecialLinearGroup.conjGL_symm]
    exact (Matrix.SpecialLinearGroup.conjGL P).apply_symm_apply M
  refine Nat.card_congr
    { toFun := fun ⟨B, htr, hanti⟩ ↦
        ⟨Matrix.SpecialLinearGroup.conjGL P B, (htr_c P B).trans htr, hanti_c P A B hanti⟩
      invFun := fun ⟨B, htr, hanti⟩ ↦
        ⟨Matrix.SpecialLinearGroup.conjGL P⁻¹ B, (htr_c P⁻¹ B).trans htr, by
          simpa [hinvL A] using hanti_c P⁻¹ (Matrix.SpecialLinearGroup.conjGL P A) B hanti⟩
      left_inv := fun ⟨B, _, _⟩ ↦ Subtype.ext (hinvL B)
      right_inv := fun ⟨B, _, _⟩ ↦ Subtype.ext (hinvR B) }

private lemma conjGL_inv_eq_of_mul_eq {k : Type*} [Field k] {A B : SL(2, k)}
    {Pmat : Matrix (Fin 2) (Fin 2) k} (hPdet : Pmat.det ≠ 0)
    (hAP : (A : Matrix (Fin 2) (Fin 2) k) * Pmat = Pmat * (B : Matrix (Fin 2) (Fin 2) k)) :
    Matrix.SpecialLinearGroup.conjGL (Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hPdet)⁻¹ A =
      B := by
  let P : GL (Fin 2) k := Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hPdet
  have hPinv : ((P⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) * Pmat = 1 := gl_inv_mul_val P
  apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_conjGL, inv_inv]
  change ((P⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) * (A : Matrix (Fin 2) (Fin 2) k) *
      Pmat = (B : Matrix (Fin 2) (Fin 2) k)
  rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hPinv, one_mul]

private lemma natCard_anticommute_of_isSquare_neg_one {k : Type*} [Field k] [Finite k]
    [NeZero (2 : k)] (A : SL(2, k)) (hA : (A : Matrix (Fin 2) (Fin 2) k).trace = 0)
    (hsq : IsSquare (-1 : k)) :
    Nat.card {B : SL(2, k) // (B : Matrix (Fin 2) (Fin 2) k).trace = 0 ∧
        (A : Matrix (Fin 2) (Fin 2) k) * (B : Matrix (Fin 2) (Fin 2) k) =
          -((B : Matrix (Fin 2) (Fin 2) k) * (A : Matrix (Fin 2) (Fin 2) k))} =
      Nat.card k - 1 := by
  have h2ne : (2 : k) ≠ 0 := NeZero.ne 2
  obtain ⟨i, hi⟩ := hsq
  have hi2 : i ^ 2 = -1 := by rw [sq]; exact hi.symm
  have hi0 : i ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at hi2; exact one_ne_zero (neg_eq_zero.mp hi2.symm)
  have h11 : (A : Matrix (Fin 2) (Fin 2) k) 1 1 = -A 0 0 := by
    rw [Matrix.trace_fin_two] at hA; linear_combination hA
  have hdet := A.det_coe; rw [Matrix.det_fin_two, h11] at hdet
  let D : SL(2, k) := ⟨mat2 i 0 0 (-i), by rw [mat2_det]; linear_combination -hi2⟩
  have hexP : ∃ P : GL (Fin 2) k, Matrix.SpecialLinearGroup.conjGL P A = D := by
    by_cases hb : (A : Matrix (Fin 2) (Fin 2) k) 0 1 = 0
    · have ha2 : A 0 0 ^ 2 = i ^ 2 := by
        rw [hb, zero_mul, sub_zero] at hdet; linear_combination -hdet - hi2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha2 with ha | ha
      · let Pmat := mat2 (2 * i) 0 (A 1 0) 1
        have hPdet : Pmat.det ≠ 0 := by rw [mat2_det]; simpa using mul_ne_zero h2ne hi0
        refine ⟨_, conjGL_inv_eq_of_mul_eq hPdet ?_⟩
        ext r j; fin_cases r <;> fin_cases j <;>
          simp [Pmat, D, mat2, Matrix.mul_apply, Fin.sum_univ_two, h11, hb, ha] <;> ring
      · let Pmat := mat2 0 (-(2 * i)) 1 (A 1 0)
        have hPdet : Pmat.det ≠ 0 := by rw [mat2_det]; simpa using mul_ne_zero h2ne hi0
        refine ⟨_, conjGL_inv_eq_of_mul_eq hPdet ?_⟩
        ext r j; fin_cases r <;> fin_cases j <;>
          simp [Pmat, D, mat2, Matrix.mul_apply, Fin.sum_univ_two, h11, hb, ha] <;> ring
    · let Pmat := mat2 (A 0 1) (A 0 1) (i - A 0 0) (-i - A 0 0)
      have hPdet : Pmat.det ≠ 0 := by
        rw [show Pmat.det = -(2 * i * A 0 1) by rw [mat2_det]; ring]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2ne hi0) hb)
      refine ⟨_, conjGL_inv_eq_of_mul_eq hPdet ?_⟩
      ext r j; fin_cases r <;> fin_cases j <;>
        simp [Pmat, D, mat2, Matrix.mul_apply, Fin.sum_univ_two, h11]
      · ring
      · ring
      · linear_combination -hdet - hi2
      · linear_combination -hdet - hi2
  obtain ⟨P, hP⟩ := hexP
  rw [natCard_anticommute_of_conjGL P A, hP]
  have hB00 (B : SL(2, k))
      (hanti : (D : Matrix (Fin 2) (Fin 2) k) * B = -((B : Matrix (Fin 2) (Fin 2) k) * D)) :
      B 0 0 = 0 := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) k ↦ X 0 0) hanti
    simp only [D, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.of_apply,
      zero_mul, add_zero, mul_zero] at h
    exact (mul_eq_zero.mp (by linear_combination h : (2 * i) * B 0 0 = 0)).resolve_left
      (mul_ne_zero h2ne hi0)
  have heq : {B : SL(2, k) // (B : Matrix (Fin 2) (Fin 2) k).trace = 0 ∧
      (D : Matrix (Fin 2) (Fin 2) k) * (B : Matrix (Fin 2) (Fin 2) k) =
        -((B : Matrix (Fin 2) (Fin 2) k) * (D : Matrix (Fin 2) (Fin 2) k))} ≃ kˣ :=
    { toFun := fun ⟨B, _, hanti⟩ ↦ Units.mk0 (B 0 1) fun h0 ↦ by
        have hd := B.det_coe
        rw [Matrix.det_fin_two, hB00 B hanti, h0, zero_mul, zero_mul, sub_zero] at hd
        exact zero_ne_one hd
      invFun := fun u ↦
        ⟨⟨mat2 0 u.val (-u.val⁻¹) 0, by rw [mat2_det]; field_simp [u.ne_zero]; ring⟩,
         by rw [mat2_trace]; ring, by
          ext r j; fin_cases r <;> fin_cases j <;>
            simp [D, mat2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring⟩
      left_inv := fun ⟨B, htr, hanti⟩ ↦ by
        have h00 := hB00 B hanti
        have hB11 : B 1 1 = 0 := by rw [Matrix.trace_fin_two, h00, zero_add] at htr; exact htr
        have hd := B.det_coe; rw [Matrix.det_fin_two, h00, zero_mul, zero_sub] at hd
        have h01 : B 0 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, neg_zero] at hd; exact zero_ne_one hd
        have h10 : -(B 0 1)⁻¹ = B 1 0 := by field_simp [h01]; linear_combination hd
        apply Subtype.ext; apply Subtype.ext; ext r j
        fin_cases r <;> fin_cases j <;> simp [mat2, h00, hB11, h10]
      right_inv := fun _ ↦ by ext; rfl }
  classical
  let _ : Fintype k := Fintype.ofFinite k
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]

private lemma natCard_anticommute_of_not_isSquare_neg_one {k : Type*} [Field k] [Finite k]
    [NeZero (2 : k)] (A : SL(2, k)) (hA : (A : Matrix (Fin 2) (Fin 2) k).trace = 0)
    (hnsq : ¬ IsSquare (-1 : k)) :
    Nat.card {B : SL(2, k) // (B : Matrix (Fin 2) (Fin 2) k).trace = 0 ∧
        (A : Matrix (Fin 2) (Fin 2) k) * (B : Matrix (Fin 2) (Fin 2) k) =
          -((B : Matrix (Fin 2) (Fin 2) k) * (A : Matrix (Fin 2) (Fin 2) k))} =
      Nat.card k + 1 := by
  have h11 : A 1 1 = -A 0 0 := by rw [Matrix.trace_fin_two] at hA; linear_combination hA
  have hdet := A.det_coe; rw [Matrix.det_fin_two, h11] at hdet
  have hA10 : A 1 0 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, sub_zero] at hdet; exact hnsq ⟨A 0 0, by linear_combination hdet⟩
  let Pmat := mat2 1 (A 0 0) 0 (A 1 0)
  have hPdet : Pmat.det ≠ 0 := by rw [mat2_det]; simpa using hA10
  let J : SL(2, k) := ⟨mat2 0 (-1) 1 0, by rw [mat2_det]; ring⟩
  have hconj : Matrix.SpecialLinearGroup.conjGL
      (Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hPdet)⁻¹ A = J :=
    conjGL_inv_eq_of_mul_eq hPdet <| by
      ext r j; fin_cases r <;> fin_cases j <;>
        simp [Pmat, J, mat2, Matrix.mul_apply, Fin.sum_univ_two, h11]
      · linear_combination -hdet
      · ring
  rw [natCard_anticommute_of_conjGL _ A, hconj]
  have hBbc (B : SL(2, k))
      (hanti : (J : Matrix (Fin 2) (Fin 2) k) * B = -((B : Matrix (Fin 2) (Fin 2) k) * J)) :
      B 0 1 = B 1 0 := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) k ↦ X 0 0) hanti
    simp [J, mat2, Matrix.mul_apply, Fin.sum_univ_two] at h; linear_combination -h
  have heq₁ : {B : SL(2, k) // (B : Matrix (Fin 2) (Fin 2) k).trace = 0 ∧
      (J : Matrix (Fin 2) (Fin 2) k) * (B : Matrix (Fin 2) (Fin 2) k) =
        -((B : Matrix (Fin 2) (Fin 2) k) * (J : Matrix (Fin 2) (Fin 2) k))} ≃
      {p : k × k // p.1 ^ 2 + p.2 ^ 2 = -1} :=
    { toFun := fun ⟨B, htr, hanti⟩ ↦ ⟨(B 0 0, B 1 0), by
        have hB11 : B 1 1 = -B 0 0 := by rw [Matrix.trace_fin_two] at htr; linear_combination htr
        have hd := B.det_coe; rw [Matrix.det_fin_two, hB11, hBbc B hanti] at hd
        linear_combination -hd⟩
      invFun := fun ⟨(a, b), hab⟩ ↦
        ⟨⟨mat2 a b b (-a), by rw [mat2_det]; linear_combination -hab⟩,
         by rw [mat2_trace]; ring, by
          ext r j; fin_cases r <;> fin_cases j <;>
            simp [J, mat2, Matrix.mul_apply, Fin.sum_univ_two]⟩
      left_inv := fun ⟨B, htr, hanti⟩ ↦ by
        have hB11 : B 1 1 = -B 0 0 := by rw [Matrix.trace_fin_two] at htr; linear_combination htr
        have hbc := hBbc B hanti
        apply Subtype.ext; apply Subtype.ext; ext r j
        fin_cases r <;> fin_cases j <;> simp [mat2, hB11, hbc]
      right_inv := fun ⟨(_, _), _⟩ ↦ rfl }
  obtain ⟨a₀, b₀, hab₀⟩ := FiniteField.exists_sq_add_mul_sq (k := k) one_ne_zero (-1)
  have hbase : a₀ ^ 2 + b₀ ^ 2 = -1 := by linear_combination hab₀
  have heq₂ : {p : k × k // p.1 ^ 2 + p.2 ^ 2 = -1} ≃ {p : k × k // p.1 ^ 2 + p.2 ^ 2 = 1} :=
    { toFun := fun ⟨(a, b), hab⟩ ↦ ⟨(-(a₀ * a + b₀ * b), -(a₀ * b - b₀ * a)), by
        linear_combination (a ^ 2 + b ^ 2) * hbase - hab⟩
      invFun := fun ⟨(x, y), hxy⟩ ↦ ⟨(a₀ * x - b₀ * y, b₀ * x + a₀ * y), by
        linear_combination (x ^ 2 + y ^ 2) * hbase - hxy⟩
      left_inv := fun ⟨(a, b), _⟩ ↦ Subtype.ext (Prod.ext
        (by linear_combination -a * hbase) (by linear_combination -b * hbase))
      right_inv := fun ⟨(x, y), _⟩ ↦ Subtype.ext (Prod.ext
        (by linear_combination -x * hbase) (by linear_combination -y * hbase)) }
  rw [Nat.card_congr (heq₁.trans heq₂), natCard_circle_eq_add_one hnsq]

private lemma natCard_ordered_pairs_ne_one {V : Type*} [Group V] [Finite V] (hV : Nat.card V = 4) :
    Nat.card {q : V × V // q.1 ≠ 1 ∧ q.2 ≠ 1 ∧ q.1 ≠ q.2} = 6 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hfib := natCard_eq_mul_of_fiber_card
    (fun q : {q : V × V // q.1 ≠ 1 ∧ q.2 ≠ 1 ∧
        q.1 ≠ q.2} ↦ (⟨q.val.1, q.property.1⟩ : {v : V // v ≠ 1}))
    2 fun ⟨v₁, hv₁⟩ ↦ by
      have heq : {q : {q : V × V // q.1 ≠ 1 ∧ q.2 ≠ 1 ∧ q.1 ≠ q.2} //
          (⟨q.val.1, q.property.1⟩ : {v : V // v ≠ 1}) = ⟨v₁, hv₁⟩} ≃ {v : V // v ≠ 1 ∧ v ≠ v₁} :=
        ⟨fun ⟨⟨(_, b), _, hb, hab⟩, hEq⟩ ↦
          ⟨b, hb, fun h ↦ hab ((congrArg Subtype.val hEq).trans h.symm)⟩,
         fun ⟨b, hb, hbv⟩ ↦ ⟨⟨(v₁, b), hv₁, hb, hbv.symm⟩, rfl⟩,
         fun ⟨⟨(_, _), _, _, _⟩, hEq⟩ ↦ by cases hEq; rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype,
        show Finset.univ.filter (fun v : V ↦ v ≠ 1 ∧ v ≠ v₁) =
          ((Finset.univ : Finset V).erase 1).erase v₁ by ext; simp [and_comm],
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv₁, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hV]
  rw [hfib, natCard_ne_one_eq_sub_one, hV]

/-- **Klein-four subgroup count in `PSL(2, k)`.** Over any finite field `k` of odd characteristic,
the number of subgroups of `PSL(2, k)` isomorphic to `DihedralGroup 2` (`V_4`) equals
`Nat.card k * (Nat.card k ^ 2 - 1) / 24`. -/
theorem natCard_kleinFour_subgroups {k : Type*} [Field k] [Finite k] [NeZero (2 : k)] :
    Nat.card {V : Subgroup PSL(2, k) // Nonempty (V ≃* DihedralGroup 2)} =
      Nat.card k * (Nat.card k ^ 2 - 1) / 24 := by
  have _ : Finite (Subgroup PSL(2, k)) := finite_subgroup_of_finite
  let Inv := {g : PSL(2, k) // orderOf g = 2}
  let Pairs := {p : PSL(2, k) × PSL(2, k) //
    orderOf p.1 = 2 ∧ orderOf p.2 = 2 ∧ p.1 ≠ p.2 ∧ Commute p.1 p.2}
  have hfib_pairs : ∀ x : Inv,
      (IsSquare (-1 : k) → 2 * Nat.card {p : Pairs // p.val.1 = x.val} = Nat.card k - 1) ∧
      (¬ IsSquare (-1 : k) → 2 * Nat.card {p : Pairs // p.val.1 = x.val} = Nat.card k + 1) := by
    intro ⟨x, hx⟩
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
    have hAtr := (orderOf_mk_eq_two_iff_trace_eq_zero A).mp hx
    let Anti := {B : SL(2, k) // (B : Matrix (Fin 2) (Fin 2) k).trace = 0 ∧
      (A : Matrix (Fin 2) (Fin 2) k) * (B : Matrix (Fin 2) (Fin 2) k) =
        -((B : Matrix (Fin 2) (Fin 2) k) * (A : Matrix (Fin 2) (Fin 2) k))}
    let toPair : Anti → {p : Pairs // p.val.1 = (A : PSL(2, k))} := fun B ↦
      have hnc := (anticommute_iff_ne_and_commute hAtr B.property.1).mp B.property.2
      ⟨⟨((A : PSL(2, k)), (B.val : PSL(2, k))), hx,
        (orderOf_mk_eq_two_iff_trace_eq_zero B.val).mpr B.property.1, hnc.1, hnc.2⟩, rfl⟩
    have hproj : Nat.card Anti = 2 * Nat.card {p : Pairs // p.val.1 = (A : PSL(2, k))} := by
      refine natCard_eq_mul_of_fiber_card toPair 2 fun ⟨⟨⟨_, y⟩, _, hy', hne', hcomm'⟩, hxx⟩ ↦ ?_
      dsimp only at hxx; subst hxx
      obtain ⟨B₀, rfl⟩ := QuotientGroup.mk_surjective y
      have hBtr := (orderOf_mk_eq_two_iff_trace_eq_zero B₀).mp hy'
      let target : {p : Pairs // p.val.1 = (A : PSL(2, k))} :=
        ⟨⟨((A : PSL(2, k)), (B₀ : PSL(2, k))), hx, hy', hne', hcomm'⟩, rfl⟩
      have heq : {B : Anti // toPair B = target} ≃
          {B : Anti // (B.val : PSL(2, k)) = (B₀ : PSL(2, k))} :=
        ⟨fun ⟨B, h⟩ ↦ ⟨B, congrArg (fun q : {p : Pairs // p.val.1 =
            (A : PSL(2, k))} ↦ q.val.val.2) h⟩,
         fun ⟨B, h⟩ ↦ ⟨B, Subtype.ext (Subtype.ext (Prod.ext rfl h))⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact (Nat.card_congr heq).trans <| card_sl_mk_fiber_eq_two
        (fun B hB ↦ ⟨by rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, hB.1, neg_zero],
          by simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul, hB.2]⟩)
        B₀ ⟨hBtr, (anticommute_iff_ne_and_commute hAtr hBtr).mpr ⟨hne', hcomm'⟩⟩
    rw [← hproj]
    exact ⟨natCard_anticommute_of_isSquare_neg_one A hAtr,
      natCard_anticommute_of_not_isSquare_neg_one A hAtr⟩
  have hpairs_card : 4 * Nat.card Pairs = Nat.card k * (Nat.card k ^ 2 - 1) := by
    have hge1 : 1 ≤ Nat.card k := Nat.card_pos
    have hq2 : 1 ≤ Nat.card k ^ 2 := by nlinarith
    have hInv := two_mul_natCard_involutions (k := k)
    obtain ⟨t, ht⟩ := (odd_and_three_le_natCard (k := k)).1
    have hproj_P (m : ℕ) (hm : ∀ x : Inv, Nat.card {p : Pairs // p.val.1 = x.val} = m) :
        Nat.card Pairs = m * Nat.card Inv :=
      natCard_eq_mul_of_fiber_card (fun p : Pairs ↦ (⟨p.val.1, p.property.1⟩ : Inv)) m fun x ↦
        (Nat.card_congr ⟨fun ⟨p, h⟩ ↦ ⟨p, congrArg Subtype.val h⟩,
          fun ⟨p, h⟩ ↦ ⟨p, Subtype.ext h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (hm x)
    by_cases hsq : IsSquare (-1 : k)
    · obtain ⟨i, hi⟩ := hsq
      have hi2 : i ^ 2 = -1 := by rw [sq]; exact hi.symm
      have hi0 : i ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (by decide)] at hi2; exact one_ne_zero (neg_eq_zero.mp hi2.symm)
      have hroot2 : Nat.card {a : k // a ^ 2 = -1} = 2 := by
        classical
        let _ : Fintype k := Fintype.ofFinite k
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
          show Finset.univ.filter (fun a : k ↦ a ^ 2 = -1) = {i, -i} by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, ← hi2, sq_eq_sq_iff_eq_or_eq_neg],
          Finset.card_pair (fun h ↦ mul_ne_zero (NeZero.ne 2) hi0 (by linear_combination h))]
      have hP := hproj_P t fun x ↦ by have := (hfib_pairs x).1 ⟨i, hi⟩; rw [ht] at this; omega
      have hmul : 4 * Nat.card Pairs = (2 * t) * (2 * Nat.card Inv) := by rw [hP]; ring
      rw [hmul, hInv, hroot2]; zify [hge1, hq2]; rw [ht]; push_cast; ring
    · have hemp : IsEmpty {a : k // a ^ 2 = -1} :=
        ⟨fun ⟨a, ha⟩ ↦ hsq ⟨a, by rw [← sq]; exact ha.symm⟩⟩
      have hP := hproj_P (t + 1) fun x ↦ by have := (hfib_pairs x).2 hsq; rw [ht] at this; omega
      have hmul : 4 * Nat.card Pairs = (2 * (t + 1)) * (2 * Nat.card Inv) := by rw [hP]; ring
      rw [hmul, hInv, Nat.card_eq_zero.mpr (Or.inl hemp), zero_mul, add_zero]
      zify [hge1, hq2]; rw [ht]; push_cast; ring
  have hpairs_to_V : Nat.card Pairs =
      6 * Nat.card {V : Subgroup PSL(2, k) // Nonempty (V ≃* DihedralGroup 2)} := by
    refine natCard_eq_mul_of_fiber_card
      (fun p : Pairs ↦
        (⟨Subgroup.closure ({p.val.1, p.val.2} : Set PSL(2, k)),
          (Subgroup.kleinFour_of_commuting_involutions p.property.1 p.property.2.1
              p.property.2.2.1 p.property.2.2.2).1⟩ :
          {V : Subgroup PSL(2, k) // Nonempty (V ≃* DihedralGroup 2)}))
      6 fun ⟨V, ⟨eV⟩⟩ ↦ ?_
    have hVcard : Nat.card V = 4 := by rw [Nat.card_congr eV.toEquiv, DihedralGroup.nat_card]
    have hD2_inv : ∀ d : DihedralGroup 2, d ≠ 1 → orderOf d = 2 := by
      rintro (i | i) h1 <;> fin_cases i
      · exact absurd rfl h1
      · exact orderOf_eq_prime (by decide) h1
      · exact orderOf_eq_prime (by decide) h1
      · exact orderOf_eq_prime (by decide) h1
    have hD2_comm : ∀ a b : DihedralGroup 2, a * b = b * a := by
      rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
    have heq : {p : Pairs //
        (⟨Subgroup.closure ({p.val.1, p.val.2} : Set PSL(2, k)),
          (Subgroup.kleinFour_of_commuting_involutions p.property.1 p.property.2.1
              p.property.2.2.1 p.property.2.2.2).1⟩ :
          {V : Subgroup PSL(2, k) // Nonempty (V ≃* DihedralGroup 2)}) = ⟨V, ⟨eV⟩⟩} ≃
        {q : V × V // q.1 ≠ 1 ∧ q.2 ≠ 1 ∧ q.1 ≠ q.2} :=
      { toFun := fun ⟨⟨(x, y), hx, hy, hne, _⟩, hcl'⟩ ↦
          have hcl : Subgroup.closure ({x, y} : Set PSL(2, k)) = V := congrArg Subtype.val hcl'
          ⟨(⟨x, hcl ▸ Subgroup.subset_closure (by simp)⟩,
            ⟨y, hcl ▸ Subgroup.subset_closure (by simp)⟩),
           fun h1 ↦ ne_one_of_orderOf hx (by decide) (congrArg Subtype.val h1),
           fun h1 ↦ ne_one_of_orderOf hy (by decide) (congrArg Subtype.val h1),
           fun hEq ↦ hne (congrArg Subtype.val hEq)⟩
        invFun := fun ⟨(a, b), ha1, hb1, hab⟩ ↦
          have hx : orderOf (a : PSL(2, k)) = 2 := by
            rw [Subgroup.orderOf_coe, ← eV.orderOf_eq]
            exact hD2_inv _ (fun h ↦ ha1 (eV.injective (h.trans (map_one eV).symm)))
          have hy : orderOf (b : PSL(2, k)) = 2 := by
            rw [Subgroup.orderOf_coe, ← eV.orderOf_eq]
            exact hD2_inv _ (fun h ↦ hb1 (eV.injective (h.trans (map_one eV).symm)))
          have hne : (a : PSL(2, k)) ≠ (b : PSL(2, k)) := fun h ↦ hab (Subtype.ext h)
          have hcomm : Commute (a : PSL(2, k)) (b : PSL(2, k)) := by
            change (a : PSL(2, k)) * (b : PSL(2, k)) = (b : PSL(2, k)) * (a : PSL(2, k))
            exact congrArg Subtype.val (eV.injective (show eV (a * b) = eV (b * a) by
              rw [map_mul, map_mul, hD2_comm]))
          have hcl : Subgroup.closure ({(a : PSL(2, k)), (b : PSL(2, k))} : Set PSL(2, k)) = V := by
            obtain ⟨⟨eK⟩, _⟩ := Subgroup.kleinFour_of_commuting_involutions hx hy hne hcomm
            refine Subgroup.eq_of_le_of_card_ge
              (by
                rw [Subgroup.closure_le]
                rintro g (rfl | rfl)
                · exact a.property
                · exact b.property)
              (by rw [Nat.card_congr eK.toEquiv, DihedralGroup.nat_card, hVcard])
          ⟨⟨(a.val, b.val), hx, hy, hne, hcomm⟩, Subtype.ext hcl⟩
        left_inv := fun ⟨⟨(_, _), _, _, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _, _, _⟩ ↦ rfl }
    exact (Nat.card_congr heq).trans (natCard_ordered_pairs_ne_one hVcard)
  have h24 : 24 * Nat.card {V : Subgroup PSL(2, k) // Nonempty (V ≃* DihedralGroup 2)} =
      Nat.card k * (Nat.card k ^ 2 - 1) := by
    rw [show 24 * Nat.card {V : Subgroup PSL(2, k) // Nonempty (V ≃* DihedralGroup 2)} =
      4 * (6 * Nat.card {V : Subgroup PSL(2, k) // Nonempty (V ≃* DihedralGroup 2)}) by ring,
      ← hpairs_to_V, hpairs_card]
  omega

end KleinFourCount

end Matrix.ProjectiveSpecialLinearGroup
