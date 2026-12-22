/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Subgroup Isomorphism Classes and Comparison with Orbit Types

This module develops the quotient type of subgroups of a group $G$ up to abstract group isomorphism
(`Subgroup.IsoClasses G`, built on `Subgroup.isoSetoid G`), and connects it to the canonical
orbit-type quotient `OrbitType G = Quotient (Subgroup.conjSetoid G)` from
`PaperLib.RepresentationTheory.BurnsideRing.OrbitType`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

Because conjugate subgroups are isomorphic via inner automorphisms, the quotient projection
`Subgroup.IsoClasses.mk` factors through a canonical surjection
`OrbitType.toIsoClasses : OrbitType G → Subgroup.IsoClasses G`. Every group isomorphism
$G \simeq^* H$ induces bijections on orbit types (`MulEquiv.orbitTypeEquiv`) and subgroup
isomorphism classes (`MulEquiv.subgroupIsoClassesEquiv`). For every finite group $G$, this gives
$|\mathrm{IsoClasses}(G)| \le |\mathrm{OrbitType}(G)| \le |\mathrm{Subgroup}(G)|$, with both
inequalities simultaneously strict on $D_8 = \mathrm{DihedralGroup}\,4$ (and the upper step strict
on $\mathrm{Sym}(3)$).

## Main definitions

* `Subgroup.isoSetoid`: the equivalence setoid on `Subgroup G` given by abstract group isomorphism.
* `Subgroup.IsoClasses`, `Subgroup.IsoClasses.mk`: the quotient type of subgroup isomorphism
  classes of $G$ and its canonical projection.
* `OrbitType.toIsoClasses`: canonical surjection from orbit types (subgroup conjugacy classes) to
  subgroup isomorphism classes.
* `MulEquiv.orbitTypeEquiv`, `MulEquiv.subgroupIsoClassesEquiv`: functorial bijections on orbit
  types and subgroup isomorphism classes induced by a group isomorphism $G \simeq^* H$.

## Main results

* `Subgroup.IsoClasses.mk_eq_mk_iff`, `Subgroup.IsoClasses.mk_surjective`,
  `Subgroup.IsoClasses.natCard_le`: characterization, surjectivity, and cardinality bound for
  `Subgroup.IsoClasses`.
* `OrbitType.mk_surjective`, `OrbitType.natCard_le`, `OrbitType.toIsoClasses_surjective`,
  `Subgroup.natCard_isoClasses_le_natCard_orbitType`: surjectivity and the finite cardinality
  hierarchy $|\mathrm{IsoClasses}(G)| \le |\mathrm{OrbitType}(G)| \le |\mathrm{Subgroup}(G)|$.
* `OrbitType.natCard_lt_subgroup_perm_fin_three`,
  `Subgroup.natCard_isoClasses_lt_orbitType_dihedral_four`,
  `OrbitType.natCard_lt_subgroup_dihedral_four`: strict separation witnesses on $\mathrm{Sym}(3)$
  and $D_8 = \mathrm{DihedralGroup}\,4$.

## References

* T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics 8, De Gruyter, 1987,
  doi:10.1515/9783110858372.
* R. Schmidt, *Subgroup Lattices of Groups*, De Gruyter Expositions in Mathematics 14, De Gruyter,
  1994, doi:10.1515/9783110868647.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92, American Mathematical
  Society, 2008, doi:10.1090/gsm/092.
* J. J. Rotman, *An Introduction to the Theory of Groups*, 4th ed., Graduate Texts in Mathematics
  148, Springer, 1995, doi:10.1007/978-1-4612-4176-8.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, doi:10.1007/978-1-4612-0731-3.
* Marius T arn auceanu, *On CLT and non-CLT groups*, arXiv:2403.05774 (2024) (source licensed
  under CC BY 4.0).

## Tags

subgroup, isomorphism classes, conjugacy classes, orbit type, dihedral group
-/

public section

open scoped Pointwise

namespace Subgroup

section IsoClasses

variable {G : Type*} [Group G]

variable (G) in
/-- The equivalence setoid on `Subgroup G` given by abstract group isomorphism
`Nonempty (↥H₁ ≃* ↥H₂)`. -/
@[expose] def isoSetoid : Setoid (Subgroup G) where
  r H₁ H₂ := Nonempty (↥H₁ ≃* ↥H₂)
  iseqv :=
    { refl := fun H ↦ ⟨MulEquiv.refl H⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

variable (G) in
/-- Definitional expansion of `Subgroup.isoSetoid`. -/
theorem isoSetoid_def :
    isoSetoid G =
      { r := fun H₁ H₂ ↦ Nonempty (↥H₁ ≃* ↥H₂)
        iseqv :=
          { refl := fun H ↦ ⟨MulEquiv.refl H⟩
            symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
            trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ } } :=
  rfl

/-- Characterization of `Subgroup.isoSetoid` as existence of a group isomorphism. -/
@[simp, grind =]
theorem isoSetoid_iff (H₁ H₂ : Subgroup G) :
    (isoSetoid G).r H₁ H₂ ↔ Nonempty (↥H₁ ≃* ↥H₂) :=
  Iff.rfl

variable (G) in
/-- The type of isomorphism classes of subgroups of $G$. -/
@[expose] def IsoClasses : Type _ := Quotient (isoSetoid G)

namespace IsoClasses

/-- Quotient projection sending a subgroup $H \le G$ to its isomorphism class. -/
def mk (H : Subgroup G) : IsoClasses G := Quotient.mk (isoSetoid G) H

/-- Definitional expansion of `Subgroup.IsoClasses.mk`. -/
theorem mk_def (H : Subgroup G) : mk H = Quotient.mk (isoSetoid G) H := by rfl

/-- Two subgroups represent the same isomorphism class if and only if they are isomorphic as
groups. -/
@[simp, grind =]
theorem mk_eq_mk_iff {H₁ H₂ : Subgroup G} :
    mk H₁ = mk H₂ ↔ Nonempty (↥H₁ ≃* ↥H₂) := by
  exact Quotient.eq (r := isoSetoid G)

/-- The projection `Subgroup.IsoClasses.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (G := G)) := by exact Quotient.mk_surjective

/-- When $G$ is finite, the type of subgroup isomorphism classes of $G$ is finite. -/
instance instFinite [Finite G] : Finite (IsoClasses G) := Quotient.finite _

/-- A finite group has at most as many subgroup isomorphism classes as subgroups. -/
theorem natCard_le [Finite G] : Nat.card (IsoClasses G) ≤ Nat.card (Subgroup G) :=
  Nat.card_le_card_of_surjective mk mk_surjective

end IsoClasses

end IsoClasses

end Subgroup

namespace OrbitType

variable {G : Type*} [Group G]

/-- The projection `OrbitType.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (G := G)) :=
  fun o ↦ ind (fun H ↦ ⟨H, rfl⟩) o

/-- A finite group has at most as many orbit types (subgroup conjugacy classes) as subgroups. -/
theorem natCard_le [Finite G] : Nat.card (OrbitType G) ≤ Nat.card (Subgroup G) :=
  Nat.card_le_card_of_surjective mk mk_surjective

/-- Canonical projection sending an orbit type (subgroup conjugacy class) to its subgroup
isomorphism class. -/
def toIsoClasses : OrbitType G → Subgroup.IsoClasses G :=
  Quotient.lift (fun H ↦ Subgroup.IsoClasses.mk H) fun H₁ _ h ↦
    let ⟨g, hg⟩ := Subgroup.isConjugate_iff.mp h
    Subgroup.IsoClasses.mk_eq_mk_iff.mpr ⟨(Subgroup.equivSMul (MulAut.conj g) H₁).trans
      (MulEquiv.subgroupCongr hg)⟩

/-- Evaluation of `OrbitType.toIsoClasses` on representatives. -/
@[simp, grind =]
theorem toIsoClasses_mk (H : Subgroup G) :
    (mk H).toIsoClasses = Subgroup.IsoClasses.mk H := by rfl

/-- The canonical projection `OrbitType.toIsoClasses` is surjective. -/
theorem toIsoClasses_surjective :
    Function.Surjective (toIsoClasses (G := G)) := fun c ↦ by
  obtain ⟨H, rfl⟩ := Subgroup.IsoClasses.mk_surjective c
  exact ⟨mk H, toIsoClasses_mk H⟩

end OrbitType

namespace Subgroup

/-- Every finite group has at most as many subgroup isomorphism classes as orbit types (subgroup
conjugacy classes). -/
theorem natCard_isoClasses_le_natCard_orbitType {G : Type*} [Group G] [Finite G] :
    Nat.card (IsoClasses G) ≤ Nat.card (OrbitType G) :=
  Nat.card_le_card_of_surjective OrbitType.toIsoClasses OrbitType.toIsoClasses_surjective

end Subgroup

namespace MulEquiv

private lemma conj_smul_map_equiv {G H : Type*} [Group G] [Group H] (f : G →* H)
    (g : G) (K : Subgroup G) :
    MulAut.conj (f g) • K.map f = (MulAut.conj g • K).map f := by
  change Subgroup.map (MulAut.conj (f g)).toMonoidHom (K.map f) =
    Subgroup.map f (Subgroup.map (MulAut.conj g).toMonoidHom K)
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]

private lemma subgroup_map_comp_symm_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (K : Subgroup G) :
    (K.map e.toMonoidHom).map e.symm.toMonoidHom = K := by
  rw [Subgroup.map_map]
  exact (congrArg (Subgroup.map · K) (MonoidHom.ext e.symm_apply_apply)).trans (Subgroup.map_id K)

private def orbitTypeMap {G H : Type*} [Group G] [Group H] (f : G →* H) :
    OrbitType G → OrbitType H :=
  Quotient.lift (fun K ↦ OrbitType.mk (K.map f)) fun K₁ _ h ↦ by
    obtain ⟨g, hg⟩ := Subgroup.isConjugate_iff.mp h
    exact OrbitType.mk_eq_mk_iff.mpr (Subgroup.isConjugate_iff.mpr
      ⟨f g, (conj_smul_map_equiv f g K₁).trans (congrArg (Subgroup.map f) hg)⟩)

/-- A group isomorphism $G \simeq^* H$ induces a bijection between orbit types (subgroup conjugacy
classes). -/
def orbitTypeEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    OrbitType G ≃ OrbitType H where
  toFun := orbitTypeMap e.toMonoidHom
  invFun := orbitTypeMap e.symm.toMonoidHom
  left_inv := Quotient.ind fun K ↦ congrArg OrbitType.mk (subgroup_map_comp_symm_eq e K)
  right_inv := Quotient.ind fun K ↦ congrArg OrbitType.mk (subgroup_map_comp_symm_eq e.symm K)

/-- Evaluating `MulEquiv.orbitTypeEquiv` on a class representative. -/
@[simp]
theorem orbitTypeEquiv_mk {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (K : Subgroup G) :
    e.orbitTypeEquiv (OrbitType.mk K) = OrbitType.mk (K.map e.toMonoidHom) := by rfl

/-- Evaluating the inverse of `MulEquiv.orbitTypeEquiv` on a class representative. -/
@[simp]
theorem orbitTypeEquiv_symm_mk {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (K : Subgroup H) :
    e.orbitTypeEquiv.symm (OrbitType.mk K) = OrbitType.mk (K.map e.symm.toMonoidHom) := by rfl

private def subgroupIsoClassesMap {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Subgroup.IsoClasses G → Subgroup.IsoClasses H :=
  Quotient.lift (fun K ↦ Subgroup.IsoClasses.mk (K.map e.toMonoidHom)) fun K₁ K₂ h ↦ by
    obtain ⟨φ⟩ := h
    exact Subgroup.IsoClasses.mk_eq_mk_iff.mpr
      ⟨((K₁.equivMapOfInjective e.toMonoidHom e.injective).symm.trans φ).trans
        (K₂.equivMapOfInjective e.toMonoidHom e.injective)⟩

/-- A group isomorphism $G \simeq^* H$ induces a bijection between subgroup isomorphism
classes. -/
def subgroupIsoClassesEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Subgroup.IsoClasses G ≃ Subgroup.IsoClasses H where
  toFun := subgroupIsoClassesMap e
  invFun := subgroupIsoClassesMap e.symm
  left_inv := Quotient.ind fun K ↦ congrArg Subgroup.IsoClasses.mk (subgroup_map_comp_symm_eq e K)
  right_inv :=
    Quotient.ind fun K ↦ congrArg Subgroup.IsoClasses.mk (subgroup_map_comp_symm_eq e.symm K)

/-- Evaluating `MulEquiv.subgroupIsoClassesEquiv` on a class representative. -/
@[simp]
theorem subgroupIsoClassesEquiv_mk {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (K : Subgroup G) :
    e.subgroupIsoClassesEquiv (Subgroup.IsoClasses.mk K) =
      Subgroup.IsoClasses.mk (K.map e.toMonoidHom) := by rfl

/-- Evaluating the inverse of `MulEquiv.subgroupIsoClassesEquiv` on a class representative. -/
@[simp]
theorem subgroupIsoClassesEquiv_symm_mk {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (K : Subgroup H) :
    e.subgroupIsoClassesEquiv.symm (Subgroup.IsoClasses.mk K) =
      Subgroup.IsoClasses.mk (K.map e.symm.toMonoidHom) := by rfl

end MulEquiv

section SeparationWitnesses

private lemma natCard_lt_of_surjective_of_not_injective {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hsurj : Function.Surjective f) (hninj : ¬ Function.Injective f) :
    Nat.card β < Nat.card α := by
  refine lt_of_le_of_ne (Nat.card_le_card_of_surjective f hsurj) fun heq ↦ hninj ?_
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have hfeq : Fintype.card α = Fintype.card β := by
    simpa only [Nat.card_eq_fintype_card] using heq.symm
  exact ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hfeq⟩).1

private lemma mem_zpowers_involution_iff {G : Type*} [Group G] {a x : G} (ha : a ^ 2 = 1) :
    x ∈ Subgroup.zpowers a ↔ x = 1 ∨ x = a := by
  have ha2 : a ^ (2 : ℤ) = 1 := by exact_mod_cast ha
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      rw [hm, ← two_mul, zpow_mul, ha2, one_zpow]
    · right
      rw [hm, zpow_add, zpow_mul, ha2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

private lemma conj_smul_zpowers_involution {G : Type*} [Group G] {a b g : G}
    (hconj : MulAut.conj g a = b) :
    MulAut.conj g • Subgroup.zpowers a = Subgroup.zpowers b := by
  change (Subgroup.zpowers a).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers b
  rw [MonoidHom.map_zpowers, ← hconj]
  rfl

private noncomputable def zpowersInvolutionMulEquiv {G H : Type*} [Group G] [Group H]
    {a : G} {b : H} (ha : a ^ 2 = 1) (ha1 : a ≠ 1) (hb : b ^ 2 = 1) (hb1 : b ≠ 1) :
    Subgroup.zpowers a ≃* Subgroup.zpowers b := by
  classical
  have haa : a * a = 1 := sq a ▸ ha
  have hbb : b * b = 1 := sq b ▸ hb
  refine
    { toFun := fun x ↦ if x.val = 1 then 1 else ⟨b, Subgroup.mem_zpowers b⟩
      invFun := fun y ↦ if y.val = 1 then 1 else ⟨a, Subgroup.mem_zpowers a⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext ?_
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext ?_
      map_mul' := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_ }
  · rcases (mem_zpowers_involution_iff ha).mp hx with rfl | rfl <;> simp [ha1, hb1]
  · rcases (mem_zpowers_involution_iff hb).mp hy with rfl | rfl <;> simp [ha1, hb1]
  · rcases (mem_zpowers_involution_iff ha).mp hx with rfl | rfl <;>
      rcases (mem_zpowers_involution_iff ha).mp hy with rfl | rfl <;> simp [ha1, haa, hbb]

private lemma natCard_orbitType_lt_subgroup_of_conj_involution {G : Type*} [Group G] [Finite G]
    {a b g : G} (ha : a ^ 2 = 1) (hconj : MulAut.conj g a = b) (hb1 : b ≠ 1) (hba : b ≠ a) :
    Nat.card (OrbitType G) < Nat.card (Subgroup G) := by
  refine natCard_lt_of_surjective_of_not_injective OrbitType.mk OrbitType.mk_surjective
    fun hinj ↦ ?_
  have hconj' : OrbitType.mk (Subgroup.zpowers a) = OrbitType.mk (Subgroup.zpowers b) :=
    OrbitType.mk_eq_mk_iff.mpr (Subgroup.isConjugate_iff.mpr
      ⟨g, conj_smul_zpowers_involution hconj⟩)
  have hmem : b ∈ Subgroup.zpowers a := hinj hconj' ▸ Subgroup.mem_zpowers b
  exact ((mem_zpowers_involution_iff ha).mp hmem).elim hb1 hba

namespace OrbitType

/-- In $\mathrm{Sym}(3)$, distinct transposition subgroups are conjugate, so the number of orbit
types (subgroup conjugacy classes) is strictly smaller than the number of subgroups. -/
theorem natCard_lt_subgroup_perm_fin_three :
    Nat.card (OrbitType (Equiv.Perm (Fin 3))) < Nat.card (Subgroup (Equiv.Perm (Fin 3))) :=
  natCard_orbitType_lt_subgroup_of_conj_involution
    (a := Equiv.swap (0 : Fin 3) 1) (b := Equiv.swap (1 : Fin 3) 2)
    (g := Equiv.swap (0 : Fin 3) 2)
    (by decide) (by decide) (by decide) (by decide)

end OrbitType

namespace Subgroup

/-- In the dihedral group $D_8 = \mathrm{DihedralGroup}\,4$, the central involution subgroup and a
reflection subgroup are isomorphic yet non-conjugate, so
$|\mathrm{IsoClasses}(D_8)| < |\mathrm{OrbitType}(D_8)|$. -/
theorem natCard_isoClasses_lt_orbitType_dihedral_four :
    Nat.card (IsoClasses (DihedralGroup 4)) < Nat.card (OrbitType (DihedralGroup 4)) := by
  let H₁ := Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4))
  let H₂ := Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 4))
  refine natCard_lt_of_surjective_of_not_injective OrbitType.toIsoClasses
    OrbitType.toIsoClasses_surjective fun hinj ↦ ?_
  have hr2 : (DihedralGroup.r (2 : ZMod 4)) ^ 2 = 1 := by decide
  have hsr0 : (DihedralGroup.sr (0 : ZMod 4)) ^ 2 = 1 := by decide
  have hiso : OrbitType.toIsoClasses (OrbitType.mk H₁) =
      OrbitType.toIsoClasses (OrbitType.mk H₂) := by
    rw [OrbitType.toIsoClasses_mk, OrbitType.toIsoClasses_mk, IsoClasses.mk_eq_mk_iff]
    exact ⟨zpowersInvolutionMulEquiv hr2 (by decide) hsr0 (by decide)⟩
  obtain ⟨g, hg⟩ := isConjugate_iff.mp (OrbitType.mk_eq_mk_iff.mp (hinj hiso))
  have hcent : ∀ x : DihedralGroup 4, MulAut.conj x (DihedralGroup.r 2) = DihedralGroup.r 2 := by
    decide
  have hfix : MulAut.conj g • H₁ = H₁ := conj_smul_zpowers_involution (hcent g)
  have hmem : DihedralGroup.sr (0 : ZMod 4) ∈ H₁ := (hfix.symm.trans hg) ▸ Subgroup.mem_zpowers _
  exact ((mem_zpowers_involution_iff hr2).mp hmem).elim (by decide) (by decide)

end Subgroup

namespace OrbitType

/-- In the dihedral group $D_8 = \mathrm{DihedralGroup}\,4$, non-central reflection subgroups are
distinct yet conjugate, so $|\mathrm{OrbitType}(D_8)| < |\mathrm{Subgroup}(D_8)|$. -/
theorem natCard_lt_subgroup_dihedral_four :
    Nat.card (OrbitType (DihedralGroup 4)) < Nat.card (Subgroup (DihedralGroup 4)) :=
  natCard_orbitType_lt_subgroup_of_conj_involution
    (a := DihedralGroup.sr (0 : ZMod 4)) (b := DihedralGroup.sr (2 : ZMod 4))
    (g := DihedralGroup.r (1 : ZMod 4))
    (by decide) (by decide) (by decide) (by decide)

end OrbitType

end SeparationWitnesses

end
