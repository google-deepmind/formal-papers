/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Subgroup.InertSubgroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.Subgroup.Schlichting
import Mathlib.Tactic.FieldSimp

/-!
# Uniformly Characteristically Inert Subgroups and Literature Sharpness Witnesses

Combining Bergman–Lenstra and Schlichting's theorem
(`PaperLib.GroupTheory.Subgroup.Schlichting`) with the inertial hierarchy
(`PaperLib.GroupTheory.Subgroup.InertSubgroup`), this module proves Dardano–Dikranjan–Rinauro's
theorem that every uniformly characteristically inert subgroup of a commutative group is
commensurable with a characteristic subgroup, and establishes three classical strictness and
sharpness examples:

1. Kaplansky's cyclic subgroup `⟨(1, 2)⟩ ≤ ZMod 2 × ZMod 8` is characteristic yet not fully
   invariant.
2. In `DihedralGroup 0 × Multiplicative ℤ`, the center is characteristic (hence uniformly
   characteristically inert with bound `1`) yet not fully inert.
3. In `ℚ`, the subgroup `ℤ = AddSubgroup.zmultiples (1 : ℚ)` is fully inert and characteristically
   inert, yet neither uniformly characteristically inert nor commensurable with any characteristic
   or fully invariant subgroup of `ℚ`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `AddSubgroup.kaplanskySubgroup`: Kaplansky's cyclic subgroup `⟨(1, 2)⟩ ≤ ZMod 2 × ZMod 8`.

## Main results

- `Subgroup.IsUniformlyCharacteristicallyInert.exists_characteristic_commensurable`,
  `AddSubgroup.IsUniformlyCharacteristicallyInert.exists_characteristic_commensurable`:
  every uniformly characteristically inert subgroup of a commutative group is commensurable with a
  characteristic subgroup.
- `AddSubgroup.kaplanskySubgroup_def`, `AddSubgroup.mem_kaplanskySubgroup_iff`,
  `AddSubgroup.characteristic_kaplanskySubgroup`,
  `AddSubgroup.not_isFullyInvariant_kaplanskySubgroup`,
  `AddSubgroup.exists_characteristic_not_isFullyInvariant`: Kaplansky's finite abelian witness
  separating characteristic subgroups from fully invariant subgroups.
- `Subgroup.exists_isUniformlyCharacteristicallyInert_not_isFullyInert`: witness in
  `DihedralGroup 0 × Multiplicative ℤ` separating uniform characteristic inertia from full
  inertia.
- `AddSubgroup.isFullyInert_zmultiples_one_rat`,
  `AddSubgroup.characteristic_eq_bot_or_top_rat`,
  `AddSubgroup.not_exists_characteristic_commensurable_zmultiples_one_rat`,
  `AddSubgroup.not_isUniformlyCharacteristicallyInert_zmultiples_one_rat`: sharpness witness
  `ℤ ≤ ℚ` separating full and characteristic inertia from uniform characteristic inertia.

## References

- U. Dardano, D. Dikranjan, and S. Rinauro, *Inertial properties in groups*, Corollary 1.9.
- G. M. Bergman and H. W. Lenstra Jr., *Subgroups close to normal subgroups*; G. Schlichting,
  *Operationen mit periodischen Stabilisatoren*.
- I. Kaplansky, *Infinite Abelian Groups* (characteristic non-fully-invariant subgroup in
  `ℤ/2ℤ × ℤ/8ℤ`).
* Andrey R. Chekhlov, Peter V. Danchev, *Solution to the Uniformly Fully Inert Subgroups Problem
  for Abelian Groups*, arXiv:2307.15932 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Subgroup

section UCISchlichting

variable {G : Type*} [CommGroup G]

/-- **Dardano–Dikranjan–Rinauro Corollary 1.9 (commutative groups)**: every uniformly
characteristically inert subgroup `H` of a commutative group `G` is commensurable with a
characteristic subgroup `K` of `G`. -/
@[to_additive /-- **Dardano–Dikranjan–Rinauro Corollary 1.9 (additive abelian groups)**: every
uniformly characteristically inert subgroup `H` of an additive abelian group `G` is commensurable
with a characteristic subgroup `K` of `G`. -/]
theorem IsUniformlyCharacteristicallyInert.exists_characteristic_commensurable {H : Subgroup G}
    (hH : H.IsUniformlyCharacteristicallyInert) :
    ∃ K : Subgroup G, K.Characteristic ∧ H.Commensurable K := by
  rcases (isUniformlyCharacteristicallyInert_def H).mp hH with ⟨k, hk, hBound⟩
  let ℱ : Set (Subgroup G) := Set.range fun φ : G ≃* G ↦ H.map φ.toMonoidHom
  have hH_mem : H ∈ ℱ := ⟨MulEquiv.refl G, by ext x; simp⟩
  have hAut : ∀ φ : G ≃* G, ∀ L ∈ ℱ, L.map φ.toMonoidHom ∈ ℱ := by
    rintro φ _ ⟨ψ, rfl⟩
    refine ⟨ψ.trans φ, ?_⟩
    ext x
    simp
  have hUnif : ∃ m : ℕ, 0 < m ∧
      ∀ L₁ ∈ ℱ, ∀ L₂ ∈ ℱ, L₂.IsFiniteRelIndex L₁ ∧ L₂.relIndex L₁ ≤ m := by
    refine ⟨k, hk, ?_⟩
    rintro _ ⟨φ₁, rfl⟩ _ ⟨φ₂, rfl⟩
    let ψ : G ≃* G := φ₁.trans φ₂.symm
    have hmap : H.map φ₁.toMonoidHom = (H.map ψ.toMonoidHom).map φ₂.toMonoidHom := by
      ext x
      simp [ψ]
    have hrel : (H.map φ₂.toMonoidHom).relIndex (H.map φ₁.toMonoidHom) =
        H.relIndex (H.map ψ.toMonoidHom) := by
      rw [hmap, relIndex_map_map_of_injective _ _ φ₂.injective]
    obtain ⟨hFinψ, hLeψ⟩ := hBound ψ
    exact ⟨isFiniteRelIndex_iff_relIndex_ne_zero.mpr
      (hrel ▸ hFinψ.relIndex_ne_zero), hrel ▸ hLeψ⟩
  obtain ⟨K, hK_char, hK_comm⟩ :=
    exists_characteristic_commensurable_of_autInvariant_uniform ⟨H, hH_mem⟩ hAut hUnif
  exact ⟨K, hK_char, hK_comm H hH_mem⟩

end UCISchlichting

end Subgroup

/-! ### Literature strictness and non-uniform sharpness witnesses -/

namespace AddSubgroup

section KaplanskyWitness

/-- Kaplansky's cyclic subgroup `⟨(1, 2)⟩` of order `4` inside `ZMod 2 × ZMod 8`. -/
def kaplanskySubgroup : AddSubgroup (ZMod 2 × ZMod 8) :=
  AddSubgroup.zmultiples ((1, 2) : ZMod 2 × ZMod 8)

/-- Definitional specification of `AddSubgroup.kaplanskySubgroup`. -/
theorem kaplanskySubgroup_def :
    kaplanskySubgroup = AddSubgroup.zmultiples ((1, 2) : ZMod 2 × ZMod 8) := by
  rfl

/-- Explicit four-element membership characterization of `AddSubgroup.kaplanskySubgroup`. -/
@[simp]
theorem mem_kaplanskySubgroup_iff {p : ZMod 2 × ZMod 8} :
    p ∈ kaplanskySubgroup ↔
      p = (0, 0) ∨ p = (1, 2) ∨ p = (0, 4) ∨ p = (1, 6) := by
  rw [kaplanskySubgroup_def, mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hk_eq : k = 4 * (k / 4) + k % 4 := by omega
    have h4 : (4 : ℤ) • ((1, 2) : ZMod 2 × ZMod 8) = 0 := by decide
    have hmod_eq : k • ((1, 2) : ZMod 2 × ZMod 8) = (k % 4) • ((1, 2) : ZMod 2 × ZMod 8) := by
      conv_lhs => rw [hk_eq, add_zsmul, mul_comm, mul_zsmul, h4, zsmul_zero, zero_add]
    rw [hmod_eq]
    rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h <;>
      · rw [h]; decide
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩

/-- `AddSubgroup.kaplanskySubgroup` is a characteristic subgroup of `ZMod 2 × ZMod 8`. -/
theorem characteristic_kaplanskySubgroup : kaplanskySubgroup.Characteristic := by
  refine characteristic_iff_map_le.mpr fun φ ↦ ?_
  have hgen : φ (1, 2) ∈ kaplanskySubgroup := by
    let x : ZMod 2 × ZMod 8 := φ (1, 0)
    let y : ZMod 2 × ZMod 8 := φ (0, 1)
    have hx_two : (2 : ℕ) • x = 0 := by
      dsimp only [x]
      rw [← map_nsmul, (by decide : (2 : ℕ) • ((1, 0) : ZMod 2 × ZMod 8) = 0), map_zero]
    have hx_ne : x ≠ 0 := by
      intro hx0
      have h0 : φ (1, 0) = φ 0 := hx0.trans φ.map_zero.symm
      exact (by decide : ((1, 0) : ZMod 2 × ZMod 8) ≠ 0) (φ.injective h0)
    have hy_four_ne : (4 : ℕ) • y ≠ 0 := by
      intro hy0
      dsimp only [y] at hy0
      rw [← map_nsmul] at hy0
      have h0 : φ ((4 : ℕ) • (0, 1)) = φ 0 := hy0.trans φ.map_zero.symm
      exact (by decide : (4 : ℕ) • ((0, 1) : ZMod 2 × ZMod 8) ≠ 0) (φ.injective h0)
    have hx_ne_four_y : x ≠ (4 : ℕ) • y := by
      intro hxy
      dsimp only [x, y] at hxy
      rw [← map_nsmul] at hxy
      exact (by decide : ((1, 0) : ZMod 2 × ZMod 8) ≠ (4 : ℕ) • ((0, 1) : ZMod 2 × ZMod 8))
        (φ.injective hxy)
    have hy_four : (4 : ℕ) • y = (0, 4) := by
      revert hy_four_ne
      generalize y = y'
      revert y'
      decide
    have hy_two : (2 : ℕ) • y = (0, 2) ∨ (2 : ℕ) • y = (0, 6) := by
      revert hy_four
      generalize y = y'
      revert y'
      decide
    have hx_cases : x = (1, 0) ∨ x = (1, 4) ∨ x = (0, 4) := by
      revert hx_two hx_ne
      generalize x = x'
      revert x'
      decide
    have hx_not_04 : x ≠ (0, 4) := hy_four ▸ hx_ne_four_y
    have hφ12 : φ (1, 2) = x + (2 : ℕ) • y := by
      have hsplit : ((1, 2) : ZMod 2 × ZMod 8) = (1, 0) + (2 : ℕ) • (0, 1) := by decide
      calc
        φ (1, 2) = φ ((1, 0) + (2 : ℕ) • (0, 1)) := congrArg φ hsplit
        _ = x + (2 : ℕ) • y := by rw [map_add, map_nsmul]
    rw [hφ12, mem_kaplanskySubgroup_iff]
    rcases hx_cases with hx1 | hx2 | hx3
    · rcases hy_two with hy1 | hy2
      · rw [hx1, hy1]; decide
      · rw [hx1, hy2]; decide
    · rcases hy_two with hy1 | hy2
      · rw [hx2, hy1]; decide
      · rw [hx2, hy2]; decide
    · exact (hx_not_04 hx3).elim
  rintro _ ⟨p, hp, rfl⟩
  change p ∈ kaplanskySubgroup at hp
  rw [kaplanskySubgroup_def, mem_zmultiples_iff] at hp
  rcases hp with ⟨k, rfl⟩
  change φ (k • (1, 2)) ∈ kaplanskySubgroup
  rw [map_zsmul]
  exact zsmul_mem hgen k

/-- `AddSubgroup.kaplanskySubgroup` is not fully invariant in `ZMod 2 × ZMod 8`. -/
theorem not_isFullyInvariant_kaplanskySubgroup : ¬ kaplanskySubgroup.IsFullyInvariant := by
  intro hFI
  let proj : (ZMod 2 × ZMod 8) →+ (ZMod 2 × ZMod 8) :=
    (AddMonoidHom.inl (ZMod 2) (ZMod 8)).comp (AddMonoidHom.fst (ZMod 2) (ZMod 8))
  have hmem12 : ((1, 2) : ZMod 2 × ZMod 8) ∈ kaplanskySubgroup :=
    mem_zmultiples ((1, 2) : ZMod 2 × ZMod 8)
  have himg : proj (1, 2) ∈ kaplanskySubgroup := hFI.apply_mem proj hmem12
  have heval : proj (1, 2) = (1, 0) := rfl
  rw [heval, mem_kaplanskySubgroup_iff] at himg
  revert himg
  decide

/-- There exists a finite abelian group (`ZMod 2 × ZMod 8`) and a characteristic subgroup that is
not fully invariant. -/
theorem exists_characteristic_not_isFullyInvariant :
    ∃ H : AddSubgroup (ZMod 2 × ZMod 8), H.Characteristic ∧ ¬ H.IsFullyInvariant :=
  ⟨kaplanskySubgroup, characteristic_kaplanskySubgroup, not_isFullyInvariant_kaplanskySubgroup⟩

end KaplanskyWitness

section RationalWitness

/-- `ℤ` (`AddSubgroup.zmultiples (1 : ℚ)`) is a fully inert subgroup of the additive group `ℚ`. -/
theorem isFullyInert_zmultiples_one_rat :
    (AddSubgroup.zmultiples (1 : ℚ)).IsFullyInert := by
  let Z : AddSubgroup ℚ := AddSubgroup.zmultiples (1 : ℚ)
  refine (isFullyInert_def Z).mpr fun φ ↦ ?_
  let d : ℕ := (φ 1).den
  have hd_pos : 0 < d := (φ 1).pos
  let D : AddSubgroup ℚ := AddSubgroup.zmultiples (d : ℚ)
  have hDZ : D ≤ Z.comap φ := by
    intro x hx
    rw [mem_zmultiples_iff] at hx
    rcases hx with ⟨k, rfl⟩
    change φ (k • (d : ℚ)) ∈ Z
    have hd1 : (d : ℚ) = (d : ℤ) • (1 : ℚ) := by simp
    have hmul : φ (d : ℚ) = ((φ 1).num : ℚ) := by
      rw [hd1, map_zsmul, zsmul_eq_mul, mul_comm]
      simp [d]
    rw [map_zsmul, hmul]
    exact ⟨k * (φ 1).num, by simp⟩
  have hDFin : D.IsFiniteRelIndex Z := by
    rw [isFiniteRelIndex_iff_finiteIndex, finiteIndex_iff_finite_quotient]
    have : NeZero d := ⟨hd_pos.ne'⟩
    let toQuot : Fin d → ↥Z ⧸ D.addSubgroupOf Z := fun i ↦
      QuotientAddGroup.mk ⟨(i.val : ℚ), ⟨(i.val : ℤ), by simp⟩⟩
    have hsurj : Function.Surjective toQuot := by
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H z =>
        rcases z with ⟨x, hx⟩
        have hx' : x ∈ AddSubgroup.zmultiples (1 : ℚ) := hx
        rw [mem_zmultiples_iff] at hx'
        rcases hx' with ⟨k, rfl⟩
        have hd_int : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
        let q_int : ℤ := k / (d : ℤ)
        let r_int : ℤ := k % (d : ℤ)
        let rem : ℕ := r_int.toNat
        have hrem_nonneg : 0 ≤ r_int := Int.emod_nonneg k hd_int.ne'
        have hrem_lt : rem < d := by
          have hlt : r_int < (d : ℤ) := Int.emod_lt_of_pos k hd_int
          omega
        refine ⟨⟨rem, hrem_lt⟩, ?_⟩
        apply QuotientAddGroup.eq.mpr
        change -(((rem : ℕ) : ℚ)) + k • (1 : ℚ) ∈ D
        have hrem_cast : ((rem : ℤ) : ℚ) = (r_int : ℚ) := by
          congr 1
          omega
        have hk_div : (k : ℚ) - (r_int : ℚ) = (q_int : ℚ) * (d : ℚ) := by
          have h : q_int * (d : ℤ) + r_int = k := Int.ediv_mul_add_emod k (d : ℤ)
          have hq : ((q_int * (d : ℤ) + r_int : ℤ) : ℚ) = (k : ℚ) := congrArg Int.cast h
          push_cast at hq
          linarith
        refine mem_zmultiples_iff.mpr ⟨q_int, ?_⟩
        simp only [zsmul_eq_mul, mul_one]
        calc
          (q_int : ℚ) * (d : ℚ) = (k : ℚ) - (r_int : ℚ) := hk_div.symm
          _ = -(((rem : ℕ) : ℚ)) + (k : ℚ) := by
            rw [← hrem_cast]
            push_cast
            ring
    exact Finite.of_surjective toQuot hsurj
  have hComapFin : (Z.comap φ).IsFiniteRelIndex Z :=
    isFiniteRelIndex_of_le_left Z hDZ
  have hRel : (Z.comap φ).relIndex Z = Z.relIndex (Z.map φ) := Z.relIndex_comap φ Z
  exact isFiniteRelIndex_iff_relIndex_ne_zero.mpr (hRel ▸ hComapFin.relIndex_ne_zero)

/-- Every characteristic subgroup of the additive group `ℚ` is either `⊥` or `⊤`. -/
theorem characteristic_eq_bot_or_top_rat (K : AddSubgroup ℚ) [K.Characteristic] :
    K = ⊥ ∨ K = ⊤ := by
  by_cases hbot : K = ⊥
  · exact Or.inl hbot
  · refine Or.inr (eq_top_iff.mpr fun r _ ↦ ?_)
    obtain ⟨q, hqK, hq0⟩ : ∃ q ∈ K, q ≠ 0 := by
      by_contra hAll
      push Not at hAll
      exact hbot (eq_bot_iff.mpr fun x hx ↦ hAll x hx)
    by_cases hr0 : r = 0
    · exact hr0 ▸ K.zero_mem
    · let scaleAut : ℚ ≃+ ℚ :=
        { toFun := fun x ↦ (r / q) * x
          invFun := fun x ↦ (q / r) * x
          left_inv := fun x ↦ by field_simp
          right_inv := fun x ↦ by field_simp
          map_add' := fun x y ↦ mul_add (r / q) x y }
      have himg : scaleAut q ∈ K :=
        characteristic_iff_le_comap.mp inferInstance scaleAut hqK
      have heval : scaleAut q = r := div_mul_cancel₀ r hq0
      exact heval ▸ himg

private lemma not_finite_zmultiples_one_rat :
    ¬ Finite (AddSubgroup.zmultiples (1 : ℚ)) := by
  intro hFin
  let emb : ℕ → AddSubgroup.zmultiples (1 : ℚ) := fun n ↦
    ⟨(n : ℚ), ⟨(n : ℤ), by simp⟩⟩
  have hinj : Function.Injective emb := by
    intro a b hab
    have hq : (a : ℚ) = (b : ℚ) := congrArg Subtype.val hab
    exact Nat.cast_injective hq
  exact (not_finite_iff_infinite.mpr (Infinite.of_injective emb hinj)) hFin

private lemma not_finiteIndex_zmultiples_one_rat :
    ¬ (AddSubgroup.zmultiples (1 : ℚ)).FiniteIndex := by
  let Z : AddSubgroup ℚ := AddSubgroup.zmultiples (1 : ℚ)
  rw [finiteIndex_iff_finite_quotient]
  intro hFin
  let seq : ℕ → ℚ ⧸ Z := fun n ↦ QuotientAddGroup.mk (1 / ((n + 2 : ℕ) : ℚ))
  have hinj : Function.Injective seq := by
    intro a b hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hab.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hdiff : -(1 / ((a + 2 : ℕ) : ℚ)) + 1 / ((b + 2 : ℕ) : ℚ) ∈ Z :=
      QuotientAddGroup.eq.mp hab
    have hsub : 1 / ((a + 2 : ℕ) : ℚ) - 1 / ((b + 2 : ℕ) : ℚ) ∈ Z := by
      have hneg := neg_mem hdiff
      convert hneg using 1
      ring
    rw [mem_zmultiples_iff] at hsub
    rcases hsub with ⟨k, hk⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    let x : ℚ := ((a + 2 : ℕ) : ℚ)
    let y : ℚ := ((b + 2 : ℕ) : ℚ)
    have hx_ge2 : (2 : ℚ) ≤ x := by
      dsimp only [x]
      have : 2 ≤ a + 2 := by omega
      exact_mod_cast this
    have hxy : x < y := by
      dsimp only [x, y]
      exact_mod_cast Nat.add_lt_add_right hlt 2
    have hx_ne : x ≠ 0 := by linarith
    have hy_ne : y ≠ 0 := by linarith
    have hprod : (k : ℚ) * (x * y) = y - x := by
      have hk' : (k : ℚ) = 1 / x - 1 / y := hk
      rw [hk']
      field_simp
    have hxy_pos : (0 : ℚ) < x * y := mul_pos (by linarith) (by linarith)
    by_cases hk_le : k ≤ 0
    · have hk_q : (k : ℚ) ≤ 0 := by exact_mod_cast hk_le
      have hnonpos : (k : ℚ) * (x * y) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hk_q hxy_pos.le
      linarith
    · have hk_ge1 : (1 : ℤ) ≤ k := by omega
      have hk_q : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk_ge1
      have hge1 : x * y ≤ (k : ℚ) * (x * y) := le_mul_of_one_le_left hxy_pos.le hk_q
      have hge2 : 2 * y ≤ x * y := mul_le_mul_of_nonneg_right hx_ge2 (by linarith)
      linarith
  exact (not_finite_iff_infinite.mpr (Infinite.of_injective seq hinj)) hFin

/-- **Sharpness of uniform characteristic inertia (`ℤ ≤ ℚ`)**: `ℤ` is characteristically and fully
inert in `ℚ`, yet is not commensurable with any characteristic subgroup of `ℚ`. -/
theorem not_exists_characteristic_commensurable_zmultiples_one_rat :
    ¬ ∃ K : AddSubgroup ℚ, K.Characteristic ∧
      (AddSubgroup.zmultiples (1 : ℚ)).Commensurable K := by
  rintro ⟨K, hK_char, hComm⟩
  rcases @characteristic_eq_bot_or_top_rat K hK_char with rfl | rfl
  · rw [AddSubgroup.Commensurable.bot_right_iff] at hComm
    exact not_finite_zmultiples_one_rat hComm
  · rw [AddSubgroup.Commensurable.top_right_iff] at hComm
    exact not_finiteIndex_zmultiples_one_rat hComm

/-- `ℤ` (`AddSubgroup.zmultiples (1 : ℚ)`) is not uniformly characteristically inert in `ℚ`. -/
theorem not_isUniformlyCharacteristicallyInert_zmultiples_one_rat :
    ¬ (AddSubgroup.zmultiples (1 : ℚ)).IsUniformlyCharacteristicallyInert := fun hUCI ↦
  not_exists_characteristic_commensurable_zmultiples_one_rat
    hUCI.exists_characteristic_commensurable

end RationalWitness

end AddSubgroup

/-! ### Uniformly characteristically inert subgroup that is not fully inert -/

namespace Subgroup

section DihedralWitness

private lemma center_dihedralGroup_zero_eq_bot :
    Subgroup.center (DihedralGroup 0) = ⊥ := by
  refine eq_bot_iff.mpr fun z hz ↦ ?_
  rw [Subgroup.mem_bot]
  rcases z with i | i
  · have hcomm := Subgroup.mem_center_iff.mp hz (DihedralGroup.sr 0)
    simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, zero_add, zero_sub] at hcomm
    let j : ℤ := i
    have hj : j = -j := DihedralGroup.sr.inj hcomm
    have hj0 : j = 0 := by omega
    have hi0 : i = 0 := hj0
    subst hi0
    rfl
  · have hcomm := Subgroup.mem_center_iff.mp hz (DihedralGroup.r 1)
    simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hcomm
    let j : ℤ := i
    have hj : j - 1 = j + 1 := DihedralGroup.sr.inj hcomm
    omega

/-- **Strictness between characteristic and full inertia**: in `DihedralGroup 0 × Multiplicative ℤ`,
the center is characteristic (hence uniformly characteristically inert with bound `1`), yet is not
fully inert (hence not uniformly fully inert). -/
theorem exists_isUniformlyCharacteristicallyInert_not_isFullyInert :
    ∃ H : Subgroup (DihedralGroup 0 × Multiplicative ℤ),
      H.Characteristic ∧ H.IsUniformlyCharacteristicallyInert ∧ ¬ H.IsFullyInert := by
  let G := DihedralGroup 0 × Multiplicative ℤ
  let Z : Subgroup G := Subgroup.center G
  refine ⟨Z, inferInstance, isUniformlyCharacteristicallyInert_of_characteristic Z, ?_⟩
  intro hFI
  let rotEnd : G →* G :=
    { toFun := fun p ↦ (DihedralGroup.r (Int.cast (Multiplicative.toAdd p.2)), 1)
      map_one' := rfl
      map_mul' := fun p q ↦ by
        ext
        · change DihedralGroup.r (Int.cast (Multiplicative.toAdd (p.2 * q.2))) =
            DihedralGroup.r (Int.cast (Multiplicative.toAdd p.2)) *
              DihedralGroup.r (Int.cast (Multiplicative.toAdd q.2))
          rw [toAdd_mul, Int.cast_add, DihedralGroup.r_mul_r]
        · rfl }
  have hFinRel : Z.IsFiniteRelIndex (Z.map rotEnd) := (isFullyInert_def Z).mp hFI rotEnd
  have hFinQuot : Finite (↥(Z.map rotEnd) ⧸ Z.subgroupOf (Z.map rotEnd)) :=
    finiteIndex_iff_finite_quotient.mp (isFiniteRelIndex_iff_finiteIndex.mp hFinRel)
  have hz_mem : ∀ n : ℕ, ((1 : DihedralGroup 0), Multiplicative.ofAdd (n : ℤ)) ∈ Z := fun n ↦
    Subgroup.mem_center_iff.mpr fun g ↦ by
      ext
      · simp
      · simp [mul_comm]
  have himg_mem : ∀ n : ℕ,
      ((DihedralGroup.r (Int.cast (n : ℤ)), (1 : Multiplicative ℤ)) : G) ∈ Z.map rotEnd :=
    fun n ↦ ⟨(1, Multiplicative.ofAdd (n : ℤ)), hz_mem n, rfl⟩
  let elt : ℕ → ↥(Z.map rotEnd) := fun n ↦
    ⟨((DihedralGroup.r (Int.cast (n : ℤ)), (1 : Multiplicative ℤ)) : G), himg_mem n⟩
  let seq : ℕ → ↥(Z.map rotEnd) ⧸ Z.subgroupOf (Z.map rotEnd) :=
    fun n ↦ QuotientGroup.mk (elt n)
  have hinj : Function.Injective seq := by
    intro a b hab
    have hab' : (QuotientGroup.mk (elt a) : ↥(Z.map rotEnd) ⧸ Z.subgroupOf (Z.map rotEnd)) =
        QuotientGroup.mk (elt b) := hab
    have hmemSub : (elt a)⁻¹ * elt b ∈ Z.subgroupOf (Z.map rotEnd) := QuotientGroup.eq.mp hab'
    have hmemZ : ((elt a : G)⁻¹ * (elt b : G)) ∈ Z := hmemSub
    have hcenterD :
        DihedralGroup.r (Int.cast ((b : ℤ) - (a : ℤ))) ∈ Subgroup.center (DihedralGroup 0) := by
      refine Subgroup.mem_center_iff.mpr fun d ↦ ?_
      have hcomm := Subgroup.mem_center_iff.mp hmemZ (d, 1)
      have hfst := congrArg Prod.fst hcomm
      change d * ((DihedralGroup.r (Int.cast (a : ℤ)) : DihedralGroup 0)⁻¹ *
          DihedralGroup.r (Int.cast (b : ℤ))) =
        ((DihedralGroup.r (Int.cast (a : ℤ)) : DihedralGroup 0)⁻¹ *
          DihedralGroup.r (Int.cast (b : ℤ))) * d at hfst
      have hinv : ((DihedralGroup.r (Int.cast (a : ℤ)) : DihedralGroup 0))⁻¹ *
          DihedralGroup.r (Int.cast (b : ℤ)) =
          DihedralGroup.r (Int.cast ((b : ℤ) - (a : ℤ))) := by
        change (DihedralGroup.r (-Int.cast (a : ℤ)) : DihedralGroup 0) *
          DihedralGroup.r (Int.cast (b : ℤ)) = _
        rw [DihedralGroup.r_mul_r, Int.cast_sub]
        congr 1
        ring
      rwa [hinv] at hfst
    rw [center_dihedralGroup_zero_eq_bot, Subgroup.mem_bot] at hcenterD
    have h0 : (Int.cast ((b : ℤ) - (a : ℤ)) : ZMod 0) = 0 := DihedralGroup.r.inj hcenterD
    have hdiff : (b : ℤ) - (a : ℤ) = 0 := h0
    omega
  exact (not_finite_iff_infinite.mpr (Infinite.of_injective seq hinj)) hFinQuot

end DihedralWitness

end Subgroup
