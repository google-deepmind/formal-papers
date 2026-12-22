/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SpecificGroups.Semidihedral

import Mathlib.GroupTheory.IndexNormal

/-!
# Solitary Subgroups and the Kaplan–Levy Complete Lattice

A subgroup $H$ of a group $G$ is *solitary* (`Subgroup.IsSolitary H`) if $K \cong H$ implies $K = H$
for every subgroup $K \le G$. This module develops the foundational permanence properties of
solitary subgroups, proves Kaplan and Levy's join-closure and complete-lattice theorem for
arbitrary groups, and establishes non-closure under binary subgroup intersection on the
semidihedral $2$-group $SD_{16}$ (`SemidihedralGroup 0`).

## Main definitions

* `Subgroup.IsSolitary`: predicate asserting that a subgroup `H ≤ G` has no other isomorphic copy
  inside `G`.
* `Subgroup.SolitarySubgroup`: bundled complete lattice of solitary subgroups of `G`, ordered by
  inclusion (`Subgroup.SolitarySubgroup.instCompleteLattice`).

## Main results

* `Subgroup.IsSolitary.map_mulEquiv`, `Subgroup.IsSolitary.comap_mulEquiv`,
  `MulEquiv.isSolitary_map_iff`, `MulEquiv.isSolitary_comap_iff`,
  `Subgroup.IsSolitary.characteristic`, `Subgroup.IsSolitary.normal`,
  `Subgroup.IsSolitary.subgroupOf`: isomorphism invariance, characteristicity, normality, and
  hereditary restriction to intermediate overgroups.
* `Subgroup.isSolitary_bot`, `Subgroup.isSolitary_of_subsingleton`, `Subgroup.isSolitary_top`,
  `Subgroup.not_isSolitary_of_ne_bot_multiplicative_int`,
  `Subgroup.not_isSolitary_top_multiplicative_int`, `Subgroup.isSolitary_of_unique_natCard`,
  `IsCyclic.isSolitary`: extremal subgroups, sharpness of `[Finite G]` on `Multiplicative ℤ`,
  unique-order criterion, and solitarity of every subgroup of a finite cyclic group.
* `Subgroup.isSolitary_sSup`, `Subgroup.isSolitary_iSup`, `Subgroup.IsSolitary.sup`:
  Kaplan–Levy arbitrary subgroup-join closure in any group `G`.
* `Subgroup.SolitarySubgroup.coe_sup`, `Subgroup.SolitarySubgroup.coe_sSup`,
  `Subgroup.SolitarySubgroup.coe_iSup`, `Subgroup.SolitarySubgroup.coe_bot`,
  `Subgroup.SolitarySubgroup.coe_top`, `Subgroup.SolitarySubgroup.coe_top_multiplicative_int`,
  `Subgroup.SolitarySubgroup.coe_inf_le`, `Subgroup.SolitarySubgroup.coe_inf_eq_inf_iff`:
  lattice operation formulas and meet criterion in `Subgroup.SolitarySubgroup G`.
* `SemidihedralGroup.exists_isSolitary_not_isSolitary_inf`,
  `SemidihedralGroup.exists_solitarySubgroup_coe_inf_lt`: concrete witness on `SemidihedralGroup 0`
  ($SD_{16}$) of two solitary subgroups whose subgroup intersection is non-solitary and whose meet
  in `Subgroup.SolitarySubgroup` collapses strictly below their intersection.

## References

* G. Kaplan and D. Levy, *Solitary subgroups*, Comm. Algebra **37** (2009), no. 6, 1873–1883,
  `doi:10.1080/00927870802116554`.
* R. Schmidt, *Subgroup Lattices of Groups*, De Gruyter Expositions in Mathematics **14**,
  Walter de Gruyter, Berlin, 1994, `doi:10.1515/9783110868647`.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics
  **80**, Springer, New York, 1996, `doi:10.1007/978-1-4419-8594-1`.
* Marius Tărnăuceanu, *Finite groups with dense solitary subgroups*, arXiv:2412.08782 (2024)
  (source licensed under CC BY 4.0).

## Tags

solitary subgroup, characteristic subgroup, subgroup lattice, semidihedral group
-/

public section

namespace Subgroup

/-! ### 1. Definition and Basic Equivalence API -/

section Defs

variable {G : Type*} [Group G]

/-- A subgroup `H` of a group `G` is *solitary* if every subgroup `K ≤ G` isomorphic to `H` equals
`H`. -/
@[expose]
def IsSolitary (H : Subgroup G) : Prop :=
  ∀ K : Subgroup G, Nonempty (K ≃* H) → K = H

/-- Definitional expansion of `Subgroup.IsSolitary`. -/
theorem isSolitary_def (H : Subgroup G) :
    H.IsSolitary = ∀ K : Subgroup G, Nonempty (K ≃* H) → K = H := rfl

/-- Characterization of `Subgroup.IsSolitary`. -/
theorem isSolitary_iff {H : Subgroup G} :
    H.IsSolitary ↔ ∀ K : Subgroup G, Nonempty (K ≃* H) → K = H := Iff.rfl

/-- If `H` is solitary in `G` and `K ≃* H`, then `K = H`. -/
theorem IsSolitary.eq_of_mulEquiv {H K : Subgroup G} (hH : H.IsSolitary) (e : K ≃* H) :
    K = H :=
  hH K ⟨e⟩

/-- If `H` is solitary in `G` and `H ≃* K`, then `K = H`. -/
theorem IsSolitary.eq_of_mulEquiv' {H K : Subgroup G} (hH : H.IsSolitary) (e : H ≃* K) :
    K = H :=
  hH K ⟨e.symm⟩

/-- Symmetric characterization of `Subgroup.IsSolitary` via isomorphisms `H ≃* K`. -/
theorem isSolitary_iff_symm {H : Subgroup G} :
    H.IsSolitary ↔ ∀ K : Subgroup G, Nonempty (H ≃* K) → K = H :=
  ⟨fun hH _ ⟨e⟩ ↦ hH.eq_of_mulEquiv' e, fun hH K ⟨e⟩ ↦ hH K ⟨e.symm⟩⟩

end Defs

/-! ### 2. Isomorphism Transport, Characteristicity, Normality, and Hereditary Restriction -/

section Permanence

/-- Transport of `Subgroup.IsSolitary` along a group isomorphism `G₁ ≃* G₂` via `Subgroup.map`. -/
theorem IsSolitary.map_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] {H : Subgroup G₁}
    (hH : H.IsSolitary) (e : G₁ ≃* G₂) : (H.map (e : G₁ →* G₂)).IsSolitary := by
  intro K₂ ⟨φ⟩
  have hmap_eq : K₂.map (e.symm : G₂ →* G₁) = H :=
    hH.eq_of_mulEquiv ((e.symm.subgroupMap K₂).symm.trans (φ.trans (e.subgroupMap H).symm))
  have hcomap : K₂.comap (e : G₁ →* G₂) = H := by
    have heq : K₂.comap (e : G₁ →* G₂) = K₂.map (e.symm : G₂ →* G₁) := by
      simpa using (map_equiv_eq_comap_symm e.symm K₂).symm
    rw [heq, hmap_eq]
  rw [← map_comap_eq_self_of_surjective (f := (e : G₁ →* G₂)) e.surjective K₂, hcomap]

/-- Transport of `Subgroup.IsSolitary` along a group isomorphism `G₁ ≃* G₂` via `Subgroup.comap`. -/
theorem IsSolitary.comap_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] {H : Subgroup G₂}
    (hH : H.IsSolitary) (e : G₁ ≃* G₂) : (H.comap (e : G₁ →* G₂)).IsSolitary := by
  have heq : H.comap (e : G₁ →* G₂) = H.map (e.symm : G₂ →* G₁) := by
    simpa using (map_equiv_eq_comap_symm e.symm H).symm
  rw [heq]
  exact hH.map_mulEquiv e.symm

/-- Group isomorphisms preserve and reflect `Subgroup.IsSolitary` under `Subgroup.map`. -/
@[simp, grind =]
theorem _root_.MulEquiv.isSolitary_map_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₁) :
    (H.map (e : G₁ →* G₂)).IsSolitary ↔ H.IsSolitary := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have hcomap := h.comap_mulEquiv e
  rwa [comap_map_eq_self_of_injective (f := (e : G₁ →* G₂)) e.injective H] at hcomap

/-- Group isomorphisms preserve and reflect `Subgroup.IsSolitary` under `Subgroup.comap`. -/
@[simp, grind =]
theorem _root_.MulEquiv.isSolitary_comap_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₂) :
    (H.comap (e : G₁ →* G₂)).IsSolitary ↔ H.IsSolitary := by
  have heq : H.comap (e : G₁ →* G₂) = H.map (e.symm : G₂ →* G₁) := by
    simpa using (map_equiv_eq_comap_symm e.symm H).symm
  rw [heq, e.symm.isSolitary_map_iff]

/-- Every solitary subgroup of `G` is characteristic in `G`. -/
theorem IsSolitary.characteristic {G : Type*} [Group G] {H : Subgroup G} (hH : H.IsSolitary) :
    H.Characteristic := by
  rw [characteristic_iff_comap_eq]
  intro ϕ
  have heq : H.comap (ϕ : G →* G) = H.map (ϕ.symm : G →* G) := by
    simpa using (map_equiv_eq_comap_symm ϕ.symm H).symm
  rw [MulEquiv.toMonoidHom_eq_coe, heq]
  exact hH.eq_of_mulEquiv (ϕ.symm.subgroupMap H).symm

/-- Every solitary subgroup of `G` is normal in `G`. -/
theorem IsSolitary.normal {G : Type*} [Group G] {H : Subgroup G} (hH : H.IsSolitary) :
    H.Normal := by
  have instChar : H.Characteristic := hH.characteristic
  infer_instance

/-- **Hereditary restriction**: if `H ≤ M ≤ G` and `H` is solitary in `G`, then `H.subgroupOf M`
is solitary in `M`. -/
theorem IsSolitary.subgroupOf {G : Type*} [Group G] {H M : Subgroup G} (hHM : H ≤ M)
    (hH : H.IsSolitary) : (H.subgroupOf M).IsSolitary := by
  intro K ⟨e⟩
  have hmap : K.map M.subtype = H :=
    hH.eq_of_mulEquiv
      ((equivMapOfInjective K M.subtype M.subtype_injective).symm.trans
        (e.trans (subgroupOfEquivOfLe hHM)))
  simpa [comap_map_eq_self_of_injective M.subtype_injective K, subgroupOf] using
    congrArg (comap M.subtype) hmap

end Permanence

/-! ### 3. Extremal Subgroups, Sharpness of Finiteness, and Finite Cyclic Groups -/

section ExtremalAndCyclic

/-- The trivial subgroup `⊥` is solitary in every group `G`. -/
@[simp]
theorem isSolitary_bot {G : Type*} [Group G] : (⊥ : Subgroup G).IsSolitary := by
  intro K ⟨e⟩
  have instSub : Subsingleton K := e.toEquiv.subsingleton
  rw [eq_bot_iff]
  intro x hx
  exact mem_bot.mpr (congrArg Subtype.val (@Subsingleton.elim K instSub ⟨x, hx⟩ 1))

/-- Every subgroup of a subsingleton group is solitary. -/
theorem isSolitary_of_subsingleton {G : Type*} [Group G] [Subsingleton G] (H : Subgroup G) :
    H.IsSolitary :=
  fun K _ ↦ Subsingleton.elim K H

/-- In a finite group `G`, the improper subgroup `⊤` is solitary. -/
@[simp]
theorem isSolitary_top {G : Type*} [Group G] [Finite G] : (⊤ : Subgroup G).IsSolitary := by
  intro K ⟨e⟩
  exact K.card_eq_iff_eq_top.mp
    ((Nat.card_congr e.toEquiv).trans (Nat.card_congr Subgroup.topEquiv.toEquiv))

/-- In the infinite cyclic group `Multiplicative ℤ`, no nontrivial subgroup is solitary. -/
theorem not_isSolitary_of_ne_bot_multiplicative_int {H : Subgroup (Multiplicative ℤ)}
    (hH : H ≠ ⊥) : ¬ H.IsSolitary := by
  intro hsol
  let sqHom : Multiplicative ℤ →* Multiplicative ℤ := powMonoidHom 2
  have hsq_inj : Function.Injective sqHom := by
    intro x y hxy
    apply Multiplicative.toAdd.injective
    have h2 : 2 * Multiplicative.toAdd x = 2 * Multiplicative.toAdd y := by
      simpa [sqHom, powMonoidHom_apply, sq, toAdd_mul, two_mul] using
        congrArg Multiplicative.toAdd hxy
    omega
  have heq : H.map sqHom = H :=
    hsol.eq_of_mulEquiv (equivMapOfInjective H sqHom hsq_inj).symm
  have hne : ∃ n : ℤ, n ≠ 0 ∧ Multiplicative.ofAdd n ∈ H := by
    by_contra! hall
    apply hH
    rw [eq_bot_iff]
    intro x hx
    have h0 : Multiplicative.toAdd x = 0 := by
      by_contra hne0
      exact hall (Multiplicative.toAdd x) hne0 (by simpa using hx)
    exact mem_bot.mpr (Multiplicative.toAdd.injective (by simpa using h0))
  let P : ℕ → Prop := fun m ↦ 0 < m ∧ Multiplicative.ofAdd (m : ℤ) ∈ H
  have hexP : ∃ m : ℕ, P m := by
    obtain ⟨n, hn0, hnH⟩ := hne
    refine ⟨n.natAbs, Int.natAbs_pos.mpr hn0, ?_⟩
    rcases Int.natAbs_eq n with h | h
    · exact h ▸ hnH
    · have : Multiplicative.ofAdd (n.natAbs : ℤ) = (Multiplicative.ofAdd n)⁻¹ := by
        apply Multiplicative.toAdd.injective
        simp [show (n.natAbs : ℤ) = -n by omega]
      exact this ▸ H.inv_mem hnH
  classical
  let m₀ : ℕ := Nat.find hexP
  have hm₀ : P m₀ := Nat.find_spec hexP
  have hmem_map : Multiplicative.ofAdd (m₀ : ℤ) ∈ H.map sqHom := heq.symm ▸ hm₀.2
  obtain ⟨y, hyH, hy_eq⟩ := mem_map.mp hmem_map
  have hy_val : 2 * Multiplicative.toAdd y = (m₀ : ℤ) := by
    simpa [sqHom, powMonoidHom_apply, sq, toAdd_mul, two_mul] using
      congrArg Multiplicative.toAdd hy_eq
  have hy_pos : 0 < Multiplicative.toAdd y := by have := hm₀.1; omega
  let k : ℕ := (Multiplicative.toAdd y).toNat
  have hk_lt : k < m₀ := by omega
  have hk_pos : 0 < k := by omega
  have hk_mem : Multiplicative.ofAdd (k : ℤ) ∈ H := by
    have hkeq : (k : ℤ) = Multiplicative.toAdd y := Int.toNat_of_nonneg hy_pos.le
    simpa [hkeq] using hyH
  exact Nat.find_min hexP hk_lt ⟨hk_pos, hk_mem⟩

/-- Sharpness of `[Finite G]` in `Subgroup.isSolitary_top`: `(⊤ : Subgroup (Multiplicative ℤ))` is
not solitary because `2ℤ ≃ ℤ`. -/
theorem not_isSolitary_top_multiplicative_int :
    ¬ (⊤ : Subgroup (Multiplicative ℤ)).IsSolitary :=
  not_isSolitary_of_ne_bot_multiplicative_int (by
    intro htop
    have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ (⊥ : Subgroup (Multiplicative ℤ)) :=
      htop ▸ mem_top _
    exact absurd (congrArg Multiplicative.toAdd (mem_bot.mp hmem)) (by decide))

/-- **Unique-cardinality criterion**: if `H` is the unique subgroup of `G` with natural-number
cardinality `Nat.card H`, then `H` is solitary in `G`. -/
theorem isSolitary_of_unique_natCard {G : Type*} [Group G] {H : Subgroup G}
    (h : ∀ K : Subgroup G, Nat.card K = Nat.card H → K = H) : H.IsSolitary :=
  fun K ⟨e⟩ ↦ h K (Nat.card_congr e.toEquiv)

/-- Every subgroup of a finite cyclic group is solitary. -/
theorem _root_.IsCyclic.isSolitary {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (H : Subgroup G) : H.IsSolitary :=
  isSolitary_of_unique_natCard fun _ hK ↦ IsCyclic.subgroup_eq_iff_card_eq.mpr hK

end ExtremalAndCyclic

/-! ### 4. Kaplan–Levy Join Closure and Complete Lattice of Solitary Subgroups -/

section CompleteLattice

variable {G : Type*} [Group G]

/-- **Kaplan–Levy join-closure theorem**: in any group `G`, the supremum `sSup S` of an arbitrary
set `S` of solitary subgroups of `G` is solitary in `G`. -/
theorem isSolitary_sSup {S : Set (Subgroup G)} (hS : ∀ H ∈ S, H.IsSolitary) :
    (sSup S).IsSolitary := by
  let J : Subgroup G := sSup S
  intro K ⟨e⟩
  let f : J →* G := K.subtype.comp e.symm.toMonoidHom
  have hf_inj : Function.Injective f := K.subtype_injective.comp e.symm.injective
  have hf_range : f.range = K := by
    ext g
    simp only [MonoidHom.mem_range, f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, coe_subtype]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (e.symm y).property,
      fun hg ↦ ⟨e ⟨g, hg⟩, by simp⟩⟩
  have hmap_eq : ∀ H ∈ S, (H.subgroupOf J).map f = H := fun H hH ↦
    (hS H hH).eq_of_mulEquiv
      ((equivMapOfInjective (H.subgroupOf J) f hf_inj).symm.trans
        (subgroupOfEquivOfLe (le_sSup hH)))
  have hJ_le_K : J ≤ K := sSup_le fun H hH ↦ by
    rw [← hmap_eq H hH, ← hf_range]
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  have hK_le_J : K ≤ J := by
    let M : Subgroup G := (J.comap f).map J.subtype
    have hJ_le_M : J ≤ M := sSup_le fun H hH h hh ↦ by
      have hj : h ∈ J := le_sSup hH hh
      refine ⟨⟨h, hj⟩, ?_, rfl⟩
      have hmem : f ⟨h, hj⟩ ∈ (H.subgroupOf J).map f := mem_map.mpr ⟨⟨h, hj⟩, hh, rfl⟩
      rw [hmap_eq H hH] at hmem
      exact le_sSup hH hmem
    rw [← hf_range]
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz, hzy⟩ := mem_map.mp (hJ_le_M y.property)
    have hzeq : z = y := Subtype.ext hzy
    exact hzeq ▸ hz
  exact le_antisymm hK_le_J hJ_le_K

/-- Indexed supremum closure of solitary subgroups in any group `G`. -/
theorem isSolitary_iSup {ι : Sort*} {f : ι → Subgroup G} (hf : ∀ i, (f i).IsSolitary) :
    (⨆ i, f i).IsSolitary := by
  rw [iSup]
  exact isSolitary_sSup (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- Binary subgroup join closure of solitary subgroups in any group `G`. -/
theorem IsSolitary.sup {H₁ H₂ : Subgroup G} (h₁ : H₁.IsSolitary) (h₂ : H₂.IsSolitary) :
    (H₁ ⊔ H₂).IsSolitary := by
  rw [sup_eq_iSup]
  exact isSolitary_iSup fun b ↦ by cases b <;> assumption

end CompleteLattice

/-- Bundled carrier of solitary subgroups of a group `G`. Under subgroup inclusion,
`Subgroup.SolitarySubgroup G` is a complete lattice whose joins agree with joins in `Subgroup G`. -/
@[ext]
structure SolitarySubgroup (G : Type*) [Group G] where
  /-- The underlying subgroup of `G`. -/
  toSubgroup : Subgroup G
  /-- Proof that `toSubgroup` is solitary in `G`. -/
  isSolitary' : toSubgroup.IsSolitary

namespace SolitarySubgroup

variable {G : Type*} [Group G]

attribute [coe] toSubgroup

/-- Coercion from `Subgroup.SolitarySubgroup G` to `Subgroup G`. -/
instance instCoeOutSubgroup : CoeOut (SolitarySubgroup G) (Subgroup G) :=
  ⟨toSubgroup⟩

/-- `SetLike` instance viewing a bundled solitary subgroup as a subset of `G`. -/
instance instSetLike : SetLike (SolitarySubgroup G) G where
  coe H := (H.toSubgroup : Set G)
  coe_injective _ _ h := SolitarySubgroup.ext (SetLike.coe_injective h)

/-- Partial order on `Subgroup.SolitarySubgroup G` induced by inclusion. -/
instance instPartialOrder : PartialOrder (SolitarySubgroup G) :=
  .ofSetLike (SolitarySubgroup G)

/-- The underlying subgroup of `H : Subgroup.SolitarySubgroup G` is solitary in `G`. -/
theorem isSolitary (H : SolitarySubgroup G) : (H : Subgroup G).IsSolitary :=
  H.isSolitary'

/-- Injectivity of the coercion `Subgroup.SolitarySubgroup G → Subgroup G`. -/
theorem coe_injective : Function.Injective (toSubgroup (G := G)) :=
  fun _ _ ↦ SolitarySubgroup.ext

@[simp, grind =]
theorem coe_inj {H₁ H₂ : SolitarySubgroup G} :
    (H₁ : Subgroup G) = (H₂ : Subgroup G) ↔ H₁ = H₂ :=
  coe_injective.eq_iff

@[simp, grind =]
theorem mem_toSubgroup {H : SolitarySubgroup G} {g : G} :
    g ∈ (H : Subgroup G) ↔ g ∈ H := Iff.rfl

@[simp, grind =]
theorem mem_mk {H : Subgroup G} {hH : H.IsSolitary} {g : G} :
    g ∈ (⟨H, hH⟩ : SolitarySubgroup G) ↔ g ∈ H := Iff.rfl

@[simp]
theorem coe_mk (H : Subgroup G) (hH : H.IsSolitary) :
    ((⟨H, hH⟩ : SolitarySubgroup G) : Subgroup G) = H := rfl

@[simp, grind =]
theorem coe_le_coe {H₁ H₂ : SolitarySubgroup G} :
    (H₁ : Subgroup G) ≤ (H₂ : Subgroup G) ↔ H₁ ≤ H₂ := Iff.rfl

@[simp, grind =]
theorem coe_lt_coe {H₁ H₂ : SolitarySubgroup G} :
    (H₁ : Subgroup G) < (H₂ : Subgroup G) ↔ H₁ < H₂ := Iff.rfl

@[simp, grind =]
theorem mk_le_mk {H₁ H₂ : Subgroup G} {h₁ : H₁.IsSolitary} {h₂ : H₂.IsSolitary} :
    (⟨H₁, h₁⟩ : SolitarySubgroup G) ≤ ⟨H₂, h₂⟩ ↔ H₁ ≤ H₂ := Iff.rfl

/-- Bottom element of `Subgroup.SolitarySubgroup G`, namely `⊥`. -/
instance instBot : Bot (SolitarySubgroup G) where
  bot := ⟨⊥, isSolitary_bot⟩

/-- Top element of `Subgroup.SolitarySubgroup G`, namely the join of all solitary subgroups of
`G`. -/
instance instTop : Top (SolitarySubgroup G) where
  top := ⟨sSup {K : Subgroup G | K.IsSolitary}, isSolitary_sSup fun _ hK ↦ hK⟩

/-- Binary join on `Subgroup.SolitarySubgroup G`, given by subgroup join. -/
instance instMax : Max (SolitarySubgroup G) where
  max H₁ H₂ := ⟨(H₁ : Subgroup G) ⊔ (H₂ : Subgroup G), H₁.isSolitary'.sup H₂.isSolitary'⟩

/-- Binary meet on `Subgroup.SolitarySubgroup G`, defined as the join of all solitary subgroups
contained in both arguments. -/
instance instMin : Min (SolitarySubgroup G) where
  min H₁ H₂ :=
    ⟨sSup {K : Subgroup G | K.IsSolitary ∧ K ≤ (H₁ : Subgroup G) ∧ K ≤ (H₂ : Subgroup G)},
      isSolitary_sSup fun _ hK ↦ hK.1⟩

/-- Arbitrary supremum on `Subgroup.SolitarySubgroup G`, given by subgroup `sSup`. -/
instance instSupSet : SupSet (SolitarySubgroup G) where
  sSup S := ⟨sSup (toSubgroup '' S), isSolitary_sSup (by rintro _ ⟨H, -, rfl⟩; exact H.isSolitary')⟩

/-- Arbitrary infimum on `Subgroup.SolitarySubgroup G`, defined as the join of all solitary
lower bounds. -/
instance instInfSet : InfSet (SolitarySubgroup G) where
  sInf S :=
    ⟨sSup {K : Subgroup G | K.IsSolitary ∧ ∀ H ∈ S, K ≤ (H : Subgroup G)},
      isSolitary_sSup fun _ hK ↦ hK.1⟩

@[simp, grind =]
theorem coe_bot : ((⊥ : SolitarySubgroup G) : Subgroup G) = ⊥ := rfl

/-- Explicit formula for the top element of `Subgroup.SolitarySubgroup G` as the join of all
solitary subgroups of `G`. -/
theorem coe_top_eq_sSup :
    ((⊤ : SolitarySubgroup G) : Subgroup G) = sSup {K : Subgroup G | K.IsSolitary} := rfl

/-- In a finite group `G`, the top element of `Subgroup.SolitarySubgroup G` is `⊤`. -/
@[simp, grind =]
theorem coe_top [Finite G] : ((⊤ : SolitarySubgroup G) : Subgroup G) = ⊤ :=
  eq_top_iff.mpr (le_sSup (s := {K : Subgroup G | K.IsSolitary}) isSolitary_top)

/-- In `Multiplicative ℤ`, the top element of `Subgroup.SolitarySubgroup (Multiplicative ℤ)`
collapses to `⊥`. -/
theorem coe_top_multiplicative_int :
    ((⊤ : SolitarySubgroup (Multiplicative ℤ)) : Subgroup (Multiplicative ℤ)) = ⊥ := by
  rw [coe_top_eq_sSup, sSup_eq_bot]
  intro H hH
  by_contra hne
  exact not_isSolitary_of_ne_bot_multiplicative_int hne hH

@[simp, grind =]
theorem coe_sup (H₁ H₂ : SolitarySubgroup G) :
    ((H₁ ⊔ H₂ : SolitarySubgroup G) : Subgroup G) = (H₁ : Subgroup G) ⊔ (H₂ : Subgroup G) := rfl

/-- Underlying subgroup of `H₁ ⊓ H₂` in `Subgroup.SolitarySubgroup G`. -/
theorem coe_inf (H₁ H₂ : SolitarySubgroup G) :
    ((H₁ ⊓ H₂ : SolitarySubgroup G) : Subgroup G) =
      sSup {K : Subgroup G | K.IsSolitary ∧ K ≤ (H₁ : Subgroup G) ∧ K ≤ (H₂ : Subgroup G)} := rfl

@[simp, grind =]
theorem coe_sSup (S : Set (SolitarySubgroup G)) :
    ((sSup S : SolitarySubgroup G) : Subgroup G) = sSup (toSubgroup '' S) := rfl

/-- Underlying subgroup of `sInf S` in `Subgroup.SolitarySubgroup G`. -/
theorem coe_sInf (S : Set (SolitarySubgroup G)) :
    ((sInf S : SolitarySubgroup G) : Subgroup G) =
      sSup {K : Subgroup G | K.IsSolitary ∧ ∀ H ∈ S, K ≤ (H : Subgroup G)} := rfl

/-- **Kaplan–Levy complete lattice instance** on `Subgroup.SolitarySubgroup G` for any group `G`. -/
instance instCompleteLattice : CompleteLattice (SolitarySubgroup G) where
  __ := instPartialOrder
  sup := (· ⊔ ·)
  le_sup_left _ _ := coe_le_coe.mp le_sup_left
  le_sup_right _ _ := coe_le_coe.mp le_sup_right
  sup_le _ _ _ h₁ h₂ := coe_le_coe.mp (sup_le h₁ h₂)
  inf := (· ⊓ ·)
  inf_le_left H₁ H₂ := coe_le_coe.mp
    (sSup_le (s := {K : Subgroup G | K.IsSolitary ∧ K ≤ ↑H₁ ∧ K ≤ ↑H₂}) fun _ hK ↦ hK.2.1)
  inf_le_right H₁ H₂ := coe_le_coe.mp
    (sSup_le (s := {K : Subgroup G | K.IsSolitary ∧ K ≤ ↑H₁ ∧ K ≤ ↑H₂}) fun _ hK ↦ hK.2.2)
  le_inf X H₁ H₂ h₁ h₂ := coe_le_coe.mp
    (le_sSup (s := {K : Subgroup G | K.IsSolitary ∧ K ≤ ↑H₁ ∧ K ≤ ↑H₂}) ⟨X.isSolitary', h₁, h₂⟩)
  sSup := sSup
  isLUB_sSup S :=
    ⟨fun H hH ↦ coe_le_coe.mp (le_sSup ⟨H, hH, rfl⟩),
      fun _ hU ↦ coe_le_coe.mp (sSup_le (by rintro _ ⟨H, hH, rfl⟩; exact hU hH))⟩
  sInf := sInf
  isGLB_sInf S :=
    ⟨fun H hH ↦ coe_le_coe.mp
        (sSup_le (s := {K : Subgroup G | K.IsSolitary ∧ ∀ M ∈ S, K ≤ ↑M}) fun _ hK ↦ hK.2 H hH),
      fun X hX ↦ coe_le_coe.mp
        (le_sSup (s := {K : Subgroup G | K.IsSolitary ∧ ∀ M ∈ S, K ≤ ↑M}) ⟨X.isSolitary', hX⟩)⟩
  top := ⊤
  le_top H := coe_le_coe.mp (le_sSup (s := {K : Subgroup G | K.IsSolitary}) H.isSolitary')
  bot := ⊥
  bot_le _ := coe_le_coe.mp bot_le

@[simp, grind =]
theorem coe_iSup {ι : Sort*} (f : ι → SolitarySubgroup G) :
    ((⨆ i, f i : SolitarySubgroup G) : Subgroup G) = ⨆ i, (f i : Subgroup G) := by
  rw [iSup, coe_sSup, ← sSup_range]
  congr 1
  ext H
  simp

/-- The meet in `Subgroup.SolitarySubgroup G` is contained in the subgroup intersection in
`Subgroup G`. -/
theorem coe_inf_le (H₁ H₂ : SolitarySubgroup G) :
    ((H₁ ⊓ H₂ : SolitarySubgroup G) : Subgroup G) ≤ (H₁ : Subgroup G) ⊓ (H₂ : Subgroup G) :=
  le_inf (coe_le_coe.mpr inf_le_left) (coe_le_coe.mpr inf_le_right)

/-- The meet of `H₁` and `H₂` in `Subgroup.SolitarySubgroup G` agrees with their subgroup
intersection `(H₁ : Subgroup G) ⊓ (H₂ : Subgroup G)` if and only if that intersection is solitary
in `G`. -/
theorem coe_inf_eq_inf_iff (H₁ H₂ : SolitarySubgroup G) :
    ((H₁ ⊓ H₂ : SolitarySubgroup G) : Subgroup G) = (H₁ : Subgroup G) ⊓ (H₂ : Subgroup G) ↔
      ((H₁ : Subgroup G) ⊓ (H₂ : Subgroup G)).IsSolitary := by
  refine ⟨fun h ↦ h ▸ (H₁ ⊓ H₂).isSolitary, fun hsol ↦ le_antisymm (coe_inf_le H₁ H₂) ?_⟩
  exact le_sSup (s := {K : Subgroup G | K.IsSolitary ∧ K ≤ ↑H₁ ∧ K ≤ ↑H₂})
    ⟨hsol, inf_le_left, inf_le_right⟩

end SolitarySubgroup

end Subgroup

/-! ### 5. Non-Closure Under Intersection on the Semidihedral Group of Order $16$ -/

namespace SemidihedralGroup

private instance instFiniteZero : Finite (SemidihedralGroup 0) :=
  Nat.finite_of_card_ne_zero (by rw [nat_card]; decide)

private def baseMaximalZero : Subgroup (SemidihedralGroup 0) :=
  SplitMetacyclicGroup.baseSubgroup (2 ^ (0 + 3)) 2 (scaleUnit 0) (scaleUnit_sq 0)

private def sumModTwoHom :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) where
  toFun p := p.1 * p.2
  map_one' := mul_one 1
  map_mul' p q := by rw [Prod.fst_mul, Prod.snd_mul]; ac_rfl

private def quatMaximalZero : Subgroup (SemidihedralGroup 0) :=
  (sumModTwoHom.comp (abelianizationHom 0)).ker

private lemma natCard_baseMaximalZero : Nat.card baseMaximalZero = 8 := by
  have hmul := Subgroup.card_mul_index baseMaximalZero
  have hidx : baseMaximalZero.index = 2 :=
    SplitMetacyclicGroup.index_baseSubgroup (2 ^ (0 + 3)) 2 (scaleUnit 0) (scaleUnit_sq 0)
  rw [hidx, nat_card 0] at hmul
  omega

private lemma eq_one_or_eq_ofAdd_one (y : Multiplicative (ZMod 2)) :
    y = 1 ∨ y = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases h (Multiplicative.toAdd y) with h0 | h1
  · exact Or.inl (Multiplicative.toAdd.injective (by simpa using h0))
  · exact Or.inr (Multiplicative.toAdd.injective (by simpa using h1))

private lemma isSolitary_baseMaximalZero : baseMaximalZero.IsSolitary := by
  intro K ⟨e⟩
  have hcardK : Nat.card K = 8 := (Nat.card_congr e.toEquiv).trans natCard_baseMaximalZero
  have hcycB : IsCyclic baseMaximalZero :=
    inferInstanceAs
      (IsCyclic (SplitMetacyclicGroup.baseSubgroup (2 ^ (0 + 3)) 2 (scaleUnit 0) (scaleUnit_sq 0)))
  have hcycK : IsCyclic K := isCyclic_of_surjective e.symm e.symm.surjective
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcycK
  have hord : orderOf (g : SemidihedralGroup 0) = 8 := by
    rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, hg, Subgroup.card_top, hcardK]
  have hg_mem : (g : SemidihedralGroup 0) ∈ baseMaximalZero := by
    rcases g with ⟨⟨x, y⟩, hgK⟩
    change orderOf (⟨x, y⟩ : SemidihedralGroup 0) = 8 at hord
    rcases eq_one_or_eq_ofAdd_one y with rfl | rfl
    · simp [baseMaximalZero, SplitMetacyclicGroup.mem_baseSubgroup_iff]
    · exfalso
      have hxy : (⟨x, Multiplicative.ofAdd 1⟩ : SemidihedralGroup 0) =
          ⟨Multiplicative.ofAdd (Multiplicative.toAdd x), Multiplicative.ofAdd 1⟩ := by simp
      rw [hxy] at hord
      rcases Nat.even_or_odd (Multiplicative.toAdd x).val with hev | hodd
      · rw [orderOf_coset_of_even 0 hev] at hord
        omega
      · rw [orderOf_coset_of_odd 0 hodd] at hord
        omega
  have hle : K ≤ baseMaximalZero := by
    intro z hz
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg.symm ▸ Subgroup.mem_top (⟨z, hz⟩ : K))
    have hz_eq : (g : SemidihedralGroup 0) ^ m = z := congrArg Subtype.val hm
    exact hz_eq ▸ baseMaximalZero.zpow_mem hg_mem m
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcardK, natCard_baseMaximalZero])

private lemma sumModTwo_comp_abelianizationHom_surjective :
    Function.Surjective (sumModTwoHom.comp (abelianizationHom 0)) := by
  intro z
  refine ⟨⟨1, z⟩, ?_⟩
  simp [sumModTwoHom, abelianizationHom_apply]

private lemma index_quatMaximalZero : quatMaximalZero.index = 2 := by
  dsimp only [quatMaximalZero]
  rw [Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr sumModTwo_comp_abelianizationHom_surjective,
    Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma natCard_quatMaximalZero : Nat.card quatMaximalZero = 8 := by
  have hmul := Subgroup.card_mul_index quatMaximalZero
  rw [index_quatMaximalZero, nat_card 0] at hmul
  omega

private lemma not_isMulCommutative_quatMaximalZero : ¬ IsMulCommutative quatMaximalZero := by
  intro hcomm
  let c : SemidihedralGroup 0 :=
    SemidirectProduct.inl (Multiplicative.ofAdd (2 : ZMod (2 ^ (0 + 3))))
  let y : SemidihedralGroup 0 :=
    ⟨Multiplicative.ofAdd (1 : ZMod (2 ^ (0 + 3))), Multiplicative.ofAdd 1⟩
  have hc : c ∈ quatMaximalZero := by
    change sumModTwoHom (abelianizationHom 0 c) = 1
    decide
  have hy : y ∈ quatMaximalZero := by
    change sumModTwoHom (abelianizationHom 0 y) = 1
    decide
  have heq : (⟨y, hy⟩ : quatMaximalZero) * ⟨c, hc⟩ = ⟨c, hc⟩ * ⟨y, hy⟩ :=
    hcomm.is_comm.comm ⟨y, hy⟩ ⟨c, hc⟩
  have hl := congrArg (fun z : SemidihedralGroup 0 ↦ Multiplicative.toAdd z.left)
    (congrArg Subtype.val heq)
  simp only [y, c, Subgroup.coe_mul, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
    toAdd_mul, toAdd_ofAdd, SplitMetacyclicGroup.action_apply_toAdd] at hl
  revert hl
  decide

private lemma zmod_two_eq_one_of_add_one_eq_zero {u : ZMod 2} (h : u + 1 = 0) : u = 1 := by
  revert u h; decide

private lemma zmod_two_eq_one_of_ne_zero {u : ZMod 2} (h : u ≠ 0) : u = 1 := by
  revert u h; decide

private lemma zmod_two_eq_zero_of_add_one_ne_zero {u : ZMod 2} (h : u + 1 ≠ 0) : u = 0 := by
  revert u h; decide

private lemma isUnit_of_castHom_two_eq_one {i : ZMod (2 ^ (0 + 3))}
    (h : ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero 2)) (ZMod 2) i = 1) : IsUnit i := by
  revert i h; decide

private lemma orderOf_eq_two_quatMaximalZero_iff (g : quatMaximalZero) :
    orderOf g = 2 ↔
      (g : SemidihedralGroup 0) =
        SemidirectProduct.inl (Multiplicative.ofAdd (4 : ZMod (2 ^ (0 + 3)))) := by
  rw [← Subgroup.orderOf_coe]
  rcases g with ⟨⟨x, y⟩, hg⟩
  change orderOf (⟨x, y⟩ : SemidihedralGroup 0) = 2 ↔
    (⟨x, y⟩ : SemidihedralGroup 0) =
      SemidirectProduct.inl (Multiplicative.ofAdd (4 : ZMod (2 ^ (0 + 3))))
  rcases eq_one_or_eq_ofAdd_one y with rfl | rfl
  · have instPrime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [orderOf_eq_prime_iff]
    have hx_eq : (⟨x, 1⟩ : SemidihedralGroup 0) =
        SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd x)) := by simp
    rw [hx_eq, ← map_pow, ← SemidirectProduct.inl.map_one, SemidirectProduct.inl_injective.eq_iff,
      SemidirectProduct.inl_injective.ne_iff, SemidirectProduct.inl_injective.eq_iff,
      sq, ← ofAdd_add, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
      Multiplicative.ofAdd.injective.ne_iff, Multiplicative.ofAdd.injective.eq_iff]
    generalize Multiplicative.toAdd x = i
    revert i
    decide
  · have hmem : sumModTwoHom (abelianizationHom 0 ⟨x, Multiplicative.ofAdd 1⟩) = 1 := hg
    have hodd : Odd (Multiplicative.toAdd x).val := by
      have hcast :
          ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero 2)) (ZMod 2)
            (Multiplicative.toAdd x) + 1 = 0 := by
        simpa [sumModTwoHom, abelianizationHom_apply, ← ofAdd_add] using hmem
      have h1 := zmod_two_eq_one_of_add_one_eq_zero hcast
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), map_natCast] at h1
      rw [Nat.odd_iff]
      exact (ZMod.natCast_eq_natCast_iff' _ 1 2).mp h1
    have hxy : (⟨x, Multiplicative.ofAdd 1⟩ : SemidihedralGroup 0) =
        ⟨Multiplicative.ofAdd (Multiplicative.toAdd x), Multiplicative.ofAdd 1⟩ := by simp
    rw [hxy, orderOf_coset_of_odd 0 hodd]
    refine ⟨fun h ↦ by omega, fun h ↦ ?_⟩
    have hr := congrArg SemidirectProduct.right h
    exact absurd (Multiplicative.ofAdd.injective hr) (by decide)

private lemma isSolitary_quatMaximalZero : quatMaximalZero.IsSolitary := by
  intro K ⟨e⟩
  -- Step 1: Since `[SD₁₆ : K] = 2`, `K` is normal with abelian quotient, so `[SD₁₆, SD₁₆] ≤ K`.
  have hcardK : Nat.card K = 8 := (Nat.card_congr e.toEquiv).trans natCard_quatMaximalZero
  have hidxK : K.index = 2 := by
    have hmul := Subgroup.card_mul_index K
    rw [hcardK, nat_card 0] at hmul
    omega
  have hnormK : K.Normal := Subgroup.normal_of_index_eq_two hidxK
  have hcomm_le : commutator (SemidihedralGroup 0) ≤ K := by
    have hcardQ : Nat.card (SemidihedralGroup 0 ⧸ K) = 2 := by
      rw [← Subgroup.index_eq_card, hidxK]
    have hcycQ : IsCyclic (SemidihedralGroup 0 ⧸ K) :=
      @isCyclic_of_prime_card _ _ 2 ⟨Nat.prime_two⟩ hcardQ
    have instCommQ : IsMulCommutative (SemidihedralGroup 0 ⧸ K) := hcycQ.isMulCommutative
    exact (Group.Abelianization.commutator_le_ker (QuotientGroup.mk' K)).trans
      (by rw [QuotientGroup.ker_mk'])
  have ha4_mem :
      SemidirectProduct.inl (Multiplicative.ofAdd (4 : ZMod (2 ^ (0 + 3)))) ∈ K := by
    apply hcomm_le
    rw [commutator_eq_zpowers 0, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
    exact ⟨2, by decide⟩
  -- Step 2: Show `K ≤ quatMaximalZero` by ruling out both ways `g ∈ K \ quatMaximalZero` can occur.
  have hle : K ≤ quatMaximalZero := by
    intro g hgK
    by_contra hg_not
    rcases g with ⟨x, y⟩
    rcases eq_one_or_eq_ofAdd_one y with rfl | rfl
    · -- Case 1: `g = (x, 1)` with odd `x` forces `K = baseMaximalZero`, which is abelian.
      have hnot1 : sumModTwoHom (abelianizationHom 0 ⟨x, 1⟩) ≠ 1 := hg_not
      have hne0 :
          ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero 2)) (ZMod 2)
            (Multiplicative.toAdd x) ≠ 0 := by
        intro h0
        apply hnot1
        simp [sumModTwoHom, abelianizationHom_apply, h0]
      obtain ⟨u, hu⟩ := isUnit_of_castHom_two_eq_one (zmod_two_eq_one_of_ne_zero hne0)
      have ha1_mem :
          SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod (2 ^ (0 + 3)))) ∈ K := by
        have hpow : (⟨x, 1⟩ : SemidihedralGroup 0) ^ ((u⁻¹ : (ZMod (2 ^ (0 + 3)))ˣ).val.val) =
            SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod (2 ^ (0 + 3)))) := by
          have hx_inl : (⟨x, 1⟩ : SemidihedralGroup 0) =
              SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd x)) := by simp
          rw [hx_inl, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← hu]
          congr 2
          rw [ZMod.natCast_zmod_val, Units.inv_mul]
        exact hpow ▸ K.pow_mem hgK _
      have hB_le_K : baseMaximalZero ≤ K := by
        intro b hb
        have hb_right : b.right = 1 :=
          (SplitMetacyclicGroup.mem_baseSubgroup_iff (g := b)).mp hb
        have hb_eq : b = (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod (2 ^ (0 + 3)))) :
            SemidihedralGroup 0) ^ (Multiplicative.toAdd b.left).val := by
          rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
          exact SemidirectProduct.ext rfl hb_right
        exact hb_eq ▸ K.pow_mem ha1_mem _
      have hKB : K = baseMaximalZero :=
        (Subgroup.eq_of_le_of_card_ge hB_le_K (by rw [hcardK, natCard_baseMaximalZero])).symm
      have hcycB : IsCyclic baseMaximalZero :=
        inferInstanceAs
          (IsCyclic
            (SplitMetacyclicGroup.baseSubgroup (2 ^ (0 + 3)) 2 (scaleUnit 0) (scaleUnit_sq 0)))
      have instCommK : IsMulCommutative K := by
        let eqv := MulEquiv.subgroupCongr hKB
        exact ⟨⟨fun a b ↦
          eqv.injective (by rw [map_mul, map_mul, hcycB.isMulCommutative.is_comm.comm])⟩⟩
      have instCommQM : IsMulCommutative quatMaximalZero :=
        ⟨⟨fun a b ↦ e.symm.injective (by rw [map_mul, map_mul, IsMulCommutative.is_comm.comm])⟩⟩
      exact not_isMulCommutative_quatMaximalZero instCommQM
    · -- Case 2: `g = (x, ofAdd 1)` with even `x` gives a second involution alongside `inl 4`.
      have hnot1 : sumModTwoHom (abelianizationHom 0 ⟨x, Multiplicative.ofAdd 1⟩) ≠ 1 := hg_not
      have hev : Even (Multiplicative.toAdd x).val := by
        have hne1 :
            ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero 2)) (ZMod 2)
              (Multiplicative.toAdd x) + 1 ≠ 0 := by
          intro h0
          apply hnot1
          simpa [sumModTwoHom, abelianizationHom_apply, ← ofAdd_add] using h0
        have h0 := zmod_two_eq_zero_of_add_one_ne_zero hne1
        rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), map_natCast] at h0
        exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp h0)
      let k₁ : K := ⟨SemidirectProduct.inl (Multiplicative.ofAdd (4 : ZMod (2 ^ (0 + 3)))),
        ha4_mem⟩
      let k₂ : K := ⟨⟨x, Multiplicative.ofAdd 1⟩, hgK⟩
      have hk₁_ord : orderOf (e k₁) = 2 := by
        rw [MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe]
        change orderOf (SemidirectProduct.inl (Multiplicative.ofAdd (4 : ZMod (2 ^ (0 + 3)))) :
          SemidihedralGroup 0) = 2
        have instPrime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [orderOf_eq_prime_iff, ← map_pow, ← SemidirectProduct.inl.map_one,
          SemidirectProduct.inl_injective.eq_iff, SemidirectProduct.inl_injective.ne_iff,
          sq, ← ofAdd_add, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
          Multiplicative.ofAdd.injective.ne_iff]
        decide
      have hk₂_ord : orderOf (e k₂) = 2 := by
        rw [MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe]
        change orderOf (⟨x, Multiplicative.ofAdd 1⟩ : SemidihedralGroup 0) = 2
        have hxy : (⟨x, Multiplicative.ofAdd 1⟩ : SemidihedralGroup 0) =
            ⟨Multiplicative.ofAdd (Multiplicative.toAdd x), Multiplicative.ofAdd 1⟩ := by simp
        rw [hxy, orderOf_coset_of_even 0 hev]
      have hk_eq : k₁ = k₂ := e.injective (Subtype.ext <|
        ((orderOf_eq_two_quatMaximalZero_iff (e k₁)).mp hk₁_ord).trans
          ((orderOf_eq_two_quatMaximalZero_iff (e k₂)).mp hk₂_ord).symm)
      have hr := congrArg (fun z : K ↦ z.val.right) hk_eq
      exact absurd (Multiplicative.ofAdd.injective hr) (by decide)
  -- Step 3: Equal cardinality `|K| = |quatMaximalZero| = 8` upgrades `K ≤ quatMaximalZero` to `=`.
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcardK, natCard_quatMaximalZero])

private lemma baseMaximalZero_inf_quatMaximalZero_eq_commutator :
    baseMaximalZero ⊓ quatMaximalZero = commutator (SemidihedralGroup 0) := by
  rw [← ker_abelianizationHom 0]
  ext ⟨x, y⟩
  simp only [Subgroup.mem_inf, baseMaximalZero, SplitMetacyclicGroup.mem_baseSubgroup_iff,
    quatMaximalZero, MonoidHom.mem_ker, MonoidHom.comp_apply, sumModTwoHom, MonoidHom.coe_mk,
    OneHom.coe_mk, abelianizationHom_apply, Prod.mk_eq_one]
  exact ⟨fun ⟨hy, hx⟩ ↦ ⟨by simpa [hy] using hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hy, by rw [hx, hy, one_mul]⟩⟩

private noncomputable def zpowersMulEquivZMod {G : Type*} [Group G] {g : G} {n : ℕ} [NeZero n]
    (hord : orderOf g = n) : Multiplicative (ZMod n) ≃* Subgroup.zpowers g :=
  MulEquiv.ofBijective
    ({ toFun := fun t ↦ ⟨g ^ (Multiplicative.toAdd t).val, Subgroup.npow_mem_zpowers g _⟩
       map_one' := by simp
       map_mul' := fun t₁ t₂ ↦ by
         apply Subtype.ext
         change g ^ (Multiplicative.toAdd t₁ + Multiplicative.toAdd t₂).val =
           g ^ (Multiplicative.toAdd t₁).val * g ^ (Multiplicative.toAdd t₂).val
         have hgn : g ^ n = 1 := hord ▸ pow_orderOf_eq_one g
         rw [ZMod.val_add]
         conv_rhs =>
           rw [← pow_add,
             ← Nat.mod_add_div ((Multiplicative.toAdd t₁).val + (Multiplicative.toAdd t₂).val) n,
             pow_add, pow_mul, hgn, one_pow, mul_one] } :
      Multiplicative (ZMod n) →* Subgroup.zpowers g)
    ⟨by
      rw [injective_iff_map_eq_one]
      intro t ht
      have hdvd := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val ht)
      rw [hord] at hdvd
      have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd t).val_lt
      exact Multiplicative.toAdd.injective (ZMod.val_injective n (by simpa using h0)),
      by
      rintro ⟨z, hz⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      refine ⟨Multiplicative.ofAdd (m : ZMod n), Subtype.ext ?_⟩
      change g ^ ((m : ZMod n).val) = g ^ m
      have hmod : ((m : ZMod n).val : ℤ) ≡ m [ZMOD (n : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hord]
      exact hmod⟩

private lemma not_isSolitary_commutator_zero :
    ¬ (commutator (SemidihedralGroup 0)).IsSolitary := by
  intro hsol
  let y : SemidihedralGroup 0 :=
    ⟨Multiplicative.ofAdd (1 : ZMod (2 ^ (0 + 3))), Multiplicative.ofAdd 1⟩
  have hy_ord : orderOf y = 4 := orderOf_coset_of_odd 0 (by decide)
  let c : SemidihedralGroup 0 :=
    SemidirectProduct.inl (Multiplicative.ofAdd (2 : ZMod (2 ^ (0 + 3))))
  have hc_ord : orderOf c = 4 := by
    rw [← Nat.card_zpowers, ← commutator_eq_zpowers 0, natCard_commutator 0]
    rfl
  have heq : Subgroup.zpowers y = commutator (SemidihedralGroup 0) :=
    hsol.eq_of_mulEquiv
      ((zpowersMulEquivZMod hy_ord).symm.trans
        ((zpowersMulEquivZMod hc_ord).trans
          (MulEquiv.subgroupCongr (commutator_eq_zpowers 0).symm)))
  have hy_mem : y ∈ commutator (SemidihedralGroup 0) := heq ▸ Subgroup.mem_zpowers y
  rw [← ker_abelianizationHom 0, MonoidHom.mem_ker, abelianizationHom_apply,
    Prod.mk_eq_one] at hy_mem
  exact absurd (Multiplicative.ofAdd.injective hy_mem.2) (by decide)

/-- **Non-closure of solitary subgroups under binary subgroup intersection**: in
`SemidihedralGroup 0` ($SD_{16}$), there exist two solitary subgroups `H₁` and `H₂` whose subgroup
intersection `H₁ ⊓ H₂` is not solitary. -/
theorem exists_isSolitary_not_isSolitary_inf :
    ∃ H₁ H₂ : Subgroup (SemidihedralGroup 0),
      H₁.IsSolitary ∧ H₂.IsSolitary ∧ ¬ (H₁ ⊓ H₂).IsSolitary :=
  ⟨baseMaximalZero, quatMaximalZero, isSolitary_baseMaximalZero, isSolitary_quatMaximalZero,
    baseMaximalZero_inf_quatMaximalZero_eq_commutator.symm ▸ not_isSolitary_commutator_zero⟩

/-- In `Subgroup.SolitarySubgroup (SemidihedralGroup 0)`, there exist two solitary subgroups `H₁`
and `H₂` whose meet `H₁ ⊓ H₂` in the complete lattice of solitary subgroups is strictly smaller
than their subgroup intersection `(H₁ : Subgroup _) ⊓ (H₂ : Subgroup _)`. -/
theorem exists_solitarySubgroup_coe_inf_lt :
    ∃ H₁ H₂ : Subgroup.SolitarySubgroup (SemidihedralGroup 0),
      ((H₁ ⊓ H₂ : Subgroup.SolitarySubgroup (SemidihedralGroup 0)) :
          Subgroup (SemidihedralGroup 0)) <
        (H₁ : Subgroup (SemidihedralGroup 0)) ⊓ (H₂ : Subgroup (SemidihedralGroup 0)) := by
  let H₁ : Subgroup.SolitarySubgroup (SemidihedralGroup 0) :=
    ⟨baseMaximalZero, isSolitary_baseMaximalZero⟩
  let H₂ : Subgroup.SolitarySubgroup (SemidihedralGroup 0) :=
    ⟨quatMaximalZero, isSolitary_quatMaximalZero⟩
  refine ⟨H₁, H₂, lt_of_le_of_ne (Subgroup.SolitarySubgroup.coe_inf_le H₁ H₂) ?_⟩
  rw [ne_eq, Subgroup.SolitarySubgroup.coe_inf_eq_inf_iff]
  change ¬ (baseMaximalZero ⊓ quatMaximalZero).IsSolitary
  rw [baseMaximalZero_inf_quatMaximalZero_eq_commutator]
  exact not_isSolitary_commutator_zero

end SemidihedralGroup

end
