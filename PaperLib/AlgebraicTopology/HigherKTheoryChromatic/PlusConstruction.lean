module

public import PaperLib.Algebra.KTheory.SteinbergGroup.Basic
public import PaperLib.Algebra.KTheory.SteinbergGroup.MilnorK2
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.GroupExtension.UniversalCentralExtension

import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup

/-!
# Perfect Radicals, Hypoabelian Quotients, and Quillen's Plus-Construction Algebra

Quillen's plus construction on a group `G` relative to a perfect normal subgroup `N ◁ G` kills `N`
on `π₁` (`π₁(BG⁺_N) ≅ G / N`) while preserving `H₁(BG; ℤ) ≅ Gᵃᵇ`. Every group `G` has a unique
maximal perfect subgroup — its **perfect radical** `Group.perfectRadical G` (`𝒫(G)`) — defined as
the complete join of all perfect subgroups of `G`.

We develop `Group.perfectRadical`, `Group.IsHypoabelian`, `Group.Hypoabelianization` (`G / 𝒫(G)`),
relative plus-quotient invariance of abelianization, the identifications `𝒫(GL_∞(R)) = E_∞(R)` and
`GL_∞(R) / 𝒫(GL_∞(R)) ≃* K₁(R)`, the surjective central extension `St(R) →* E_∞(R)` with kernel
`Z(St(R)) ≃* K₂(R)` and unique lifting from perfect groups, and concrete `[Nontrivial]` separation
witnesses on `S₅`, `A₅`, `Multiplicative ℤ`, `GL_∞(R)`, and `K₁(R)`.

## Main declarations

* `Group.perfectRadical`, `Group.instIsPerfectPerfectRadical`,
  `Group.instCharacteristicPerfectRadical`, `Group.instNormalPerfectRadical`,
  `MulEquiv.perfectRadicalCongr`
* `Group.IsHypoabelian`, `Group.isHypoabelian_iff_forall_isPerfect_eq_bot`,
  `Group.instIsHypoabelianOfIsSolvable`, `Group.IsHypoabelian.of_isNilpotent`,
  `Group.instIsHypoabelianOfIsMulCommutative`
* `Group.Hypoabelianization`, `Group.toHypoabelianization`,
  `Group.instIsHypoabelianHypoabelianization`, `Group.Hypoabelianization.lift`,
  `Group.Hypoabelianization.liftEquiv`, `Group.Hypoabelianization.map`,
  `MulEquiv.hypoabelianizationCongr`
* `Subgroup.le_commutator_of_isPerfect`, `Subgroup.perfectRadical_quotient_of_isPerfect`,
  `Subgroup.quotientHypoabelianizationMulEquiv`, `Subgroup.quotientAbelianizationMulEquiv`
* `MonoidHom.IsCentralExtension.eq_of_comp_eq`,
  `TauCeti.StableGeneralLinearGroup.perfectRadical_eq_elementarySubgroup`,
  `TauCeti.StableGeneralLinearGroup.hypoabelianizationMulEquivK1`
* `PaperLib.Algebra.KTheory.SteinbergGroup.toElementarySubgroup`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.isCentralExtension_toElementarySubgroup`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.kerToElementarySubgroupMulEquivK2`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.eq_of_isCentralExtension_comp_eq`
* `Equiv.Perm.perfectRadical_fin_five`, `Equiv.Perm.not_isPerfect_fin_five`,
  `Equiv.Perm.not_isHypoabelian_fin_five`, `alternatingGroup.instIsPerfectFinFive`,
  `Group.isPerfect_alternatingGroup_five`, `Group.perfectRadical_multiplicative_int`,
  `Group.isHypoabelian_multiplicative_int`, `Group.not_isPerfect_multiplicative_int`,
  `TauCeti.StableGeneralLinearGroup.instNontrivialPerfectRadical`,
  `TauCeti.AlgebraicK1.isHypoabelian`

## References

* Elena Caviglia, Luca Mesiti, Tim Van der Linden, *A two-categorical Snake Lemma*,
  arXiv:2609.06428 (2026) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2609.06428): https://github.com/tvdlinde/snake-lean.
-/

public section

open PaperLib.Algebra.KTheory

open Subgroup
open scoped commutatorElement

/-! ## 1. The Perfect Radical, Closure, and Characteristicity -/

namespace Group
section PerfectRadical
variable {G G' : Type*} [Group G] [Group G']

variable (G) in
/-- The **perfect radical** (or maximal perfect subgroup) `𝒫(G)` of a group `G`, defined as the
complete join of all perfect subgroups of `G`. -/
def perfectRadical : Subgroup G := sSup {H : Subgroup G | IsPerfect H}

variable (G) in
/-- Explicit `sSup` description of `Group.perfectRadical`. -/
theorem perfectRadical_def : perfectRadical G = sSup {H : Subgroup G | IsPerfect H} := (rfl)

variable (G) in
/-- Description of `Group.perfectRadical` as the join of all subgroups `H ≤ G` with `⁅H, H⁆ = H`. -/
theorem perfectRadical_eq_sSup_commutator_eq_self :
    perfectRadical G = sSup {H : Subgroup G | ⁅H, H⁆ = H} := by
  simp_rw [perfectRadical_def, Subgroup.isPerfect_iff]

/-- Every perfect subgroup of `G` is contained in `Group.perfectRadical G`. -/
theorem le_perfectRadical_of_isPerfect (H : Subgroup G) [IsPerfect H] : H ≤ perfectRadical G :=
  le_sSup ‹IsPerfect H›

/-- Any subgroup `H ≤ G` satisfying `⁅H, H⁆ = H` lies in `Group.perfectRadical G`. -/
theorem le_perfectRadical_of_commutator_eq_self {H : Subgroup G} (hH : ⁅H, H⁆ = H) :
    H ≤ perfectRadical G :=
  have : IsPerfect H := Subgroup.isPerfect_iff.mpr hH
  le_perfectRadical_of_isPerfect H

/-- Universal least-upper-bound characterization of `Group.perfectRadical G`. -/
theorem perfectRadical_le_iff {K : Subgroup G} :
    perfectRadical G ≤ K ↔ ∀ H : Subgroup G, IsPerfect H → H ≤ K := sSup_le_iff

variable (G) in
/-- The perfect radical equals its own commutator subgroup: `⁅𝒫(G), 𝒫(G)⁆ = 𝒫(G)`. -/
@[simp, grind =] theorem commutator_perfectRadical_eq_self :
    ⁅perfectRadical G, perfectRadical G⁆ = perfectRadical G := by
  refine le_antisymm (Subgroup.commutator_le_self (perfectRadical G)) (perfectRadical_le_iff.mpr ?_)
  intro H hH
  have : IsPerfect H := hH
  calc
    H = ⁅H, H⁆ := (Subgroup.commutator_eq_self (H := H)).symm
    _ ≤ ⁅perfectRadical G, perfectRadical G⁆ :=
      Subgroup.commutator_mono (le_perfectRadical_of_isPerfect H) (le_perfectRadical_of_isPerfect H)

variable (G) in
/-- The perfect radical `𝒫(G)` of any group `G` is a perfect group. -/
instance instIsPerfectPerfectRadical : IsPerfect (perfectRadical G) :=
  Subgroup.isPerfect_iff.mpr (commutator_perfectRadical_eq_self G)

/-- A subgroup `H ≤ G` lies in `Group.perfectRadical G` iff it lies in some perfect subgroup. -/
theorem le_perfectRadical_iff {H : Subgroup G} :
    H ≤ perfectRadical G ↔ ∃ P : Subgroup G, IsPerfect P ∧ H ≤ P :=
  ⟨fun h ↦ ⟨perfectRadical G, inferInstance, h⟩, fun ⟨P, hP, hHP⟩ ↦ by
    have : IsPerfect P := hP; exact hHP.trans (le_perfectRadical_of_isPerfect P)⟩

/-- An element `g : G` belongs to `Group.perfectRadical G` iff it belongs to some perfect subgroup.
-/
theorem mem_perfectRadical_iff {g : G} :
    g ∈ perfectRadical G ↔ ∃ P : Subgroup G, IsPerfect P ∧ g ∈ P :=
  ⟨fun hg ↦ ⟨perfectRadical G, inferInstance, hg⟩, fun ⟨P, hP, hgP⟩ ↦ by
    have : IsPerfect P := hP; exact le_perfectRadical_of_isPerfect P hgP⟩

variable (G) in
/-- For a perfect group `G`, the perfect radical is the whole group `⊤`. -/
@[simp, grind =] theorem perfectRadical_eq_top [IsPerfect G] : perfectRadical G = ⊤ :=
  top_unique (le_perfectRadical_of_isPerfect (⊤ : Subgroup G))

/-- A group `G` is perfect if and only if its perfect radical equals `⊤`. -/
theorem isPerfect_iff_perfectRadical_eq_top : IsPerfect G ↔ perfectRadical G = ⊤ :=
  ⟨fun h ↦ @perfectRadical_eq_top G _ h, fun h ↦ by
    have htop : IsPerfect (⊤ : Subgroup G) := h ▸ instIsPerfectPerfectRadical G
    exact IsPerfect.top_iff.mp htop⟩

variable (G) in
/-- Idempotence of the perfect radical on `𝒫(G)` viewed as a group: `𝒫(𝒫(G)) = ⊤`. -/
theorem perfectRadical_perfectRadical : perfectRadical (perfectRadical G) = ⊤ :=
  perfectRadical_eq_top (perfectRadical G)

variable (G) in
/-- Extrinsic idempotence of the perfect radical in `G`: mapping `𝒫(𝒫(G))` along `(𝒫(G)).subtype`
yields `𝒫(G)`. -/
theorem map_subtype_perfectRadical_perfectRadical :
    (perfectRadical (perfectRadical G)).map (perfectRadical G).subtype = perfectRadical G := by
  rw [perfectRadical_perfectRadical, Subgroup.map_top, range_subtype]

variable (G) in
/-- The perfect radical of `G` is contained in the derived subgroup `commutator G = ⁅⊤, ⊤⁆`. -/
theorem perfectRadical_le_commutator : perfectRadical G ≤ _root_.commutator G := by
  rw [← commutator_perfectRadical_eq_self G]; exact Subgroup.commutator_mono le_top le_top

variable (G) in
/-- The perfect radical of `G` is contained in every term of the derived series of `G`. -/
theorem perfectRadical_le_derivedSeries (n : ℕ) :
    perfectRadical G ≤ Subgroup.derivedSeries G n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, ← commutator_perfectRadical_eq_self G]
    exact commutator_mono ih ih

/-- Any group homomorphism `f : G →* G'` maps `Group.perfectRadical G` into
`Group.perfectRadical G'`. -/
theorem map_perfectRadical_le (f : G →* G') : (perfectRadical G).map f ≤ perfectRadical G' := by
  have : IsPerfect ((perfectRadical G).map f) := IsPerfect.map f
  exact le_perfectRadical_of_isPerfect _

/-- Adjoint preimage form of `Group.map_perfectRadical_le`. -/
theorem perfectRadical_le_comap (f : G →* G') : perfectRadical G ≤ (perfectRadical G').comap f :=
  Subgroup.map_le_iff_le_comap.mp (map_perfectRadical_le f)

/-- Group homomorphisms preserve membership in the perfect radical. -/
theorem apply_mem_perfectRadical (f : G →* G') {x : G} (hx : x ∈ perfectRadical G) :
    f x ∈ perfectRadical G' := perfectRadical_le_comap f hx

/-- Group isomorphisms map the perfect radical onto the perfect radical. -/
@[simp, grind =] theorem map_perfectRadical_mulEquiv (e : G ≃* G') :
    (perfectRadical G).map (e : G →* G') = perfectRadical G' := by
  refine le_antisymm (map_perfectRadical_le (e : G →* G')) ?_
  have hcomp : (e : G →* G').comp (e.symm : G' →* G) = MonoidHom.id G' := by ext y; simp
  calc
    perfectRadical G' = ((perfectRadical G').map (e.symm : G' →* G)).map (e : G →* G') := by
      rw [Subgroup.map_map, hcomp, Subgroup.map_id]
    _ ≤ (perfectRadical G).map (e : G →* G') :=
      Subgroup.map_mono (map_perfectRadical_le (e.symm : G' →* G))

/-- Group isomorphisms pull back the perfect radical to the perfect radical. -/
@[simp, grind =] theorem comap_perfectRadical_mulEquiv (e : G ≃* G') :
    (perfectRadical G').comap (e : G →* G') = perfectRadical G := by
  ext x; rw [Subgroup.mem_comap, ← map_perfectRadical_mulEquiv e, Subgroup.mem_map]
  exact ⟨fun ⟨y, hy, hye⟩ ↦ e.injective hye ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

variable (G) in
/-- The perfect radical `𝒫(G)` is a characteristic subgroup of `G`. -/
instance instCharacteristicPerfectRadical : (perfectRadical G).Characteristic where
  fixed φ := comap_perfectRadical_mulEquiv φ

variable (G) in
/-- The perfect radical `𝒫(G)` is a normal subgroup of `G`. -/
instance instNormalPerfectRadical : (perfectRadical G).Normal :=
  Subgroup.normal_of_characteristic (perfectRadical G)

end PerfectRadical
end Group

namespace MulEquiv
section PerfectRadicalCongr
variable {G G' G'' : Type*} [Group G] [Group G'] [Group G'']

/-- A group isomorphism `G ≃* G'` restricts to a group isomorphism between perfect radicals
`Group.perfectRadical G ≃* Group.perfectRadical G'`. -/
def perfectRadicalCongr (e : G ≃* G') : Group.perfectRadical G ≃* Group.perfectRadical G' :=
  (e.subgroupMap (Group.perfectRadical G)).trans
    (MulEquiv.subgroupCongr (Group.map_perfectRadical_mulEquiv e))

/-- Coercion of `e.perfectRadicalCongr` agrees with `e`. -/
@[simp, grind =] theorem coe_perfectRadicalCongr_apply (e : G ≃* G') (x : Group.perfectRadical G) :
    (e.perfectRadicalCongr x : G') = e x := (rfl)

/-- Coercion of `e.perfectRadicalCongr.symm` agrees with `e.symm`. -/
theorem coe_perfectRadicalCongr_symm_apply (e : G ≃* G') (y : Group.perfectRadical G') :
    (e.perfectRadicalCongr.symm y : G) = e.symm y := (rfl)

/-- `MulEquiv.perfectRadicalCongr` preserves the identity isomorphism. -/
@[simp] theorem perfectRadicalCongr_refl :
    (MulEquiv.refl G).perfectRadicalCongr = MulEquiv.refl (Group.perfectRadical G) := by ext; rfl

/-- `MulEquiv.perfectRadicalCongr` commutes with taking inverses. -/
@[simp] theorem perfectRadicalCongr_symm (e : G ≃* G') :
    e.perfectRadicalCongr.symm = e.symm.perfectRadicalCongr := by ext; rfl

/-- `MulEquiv.perfectRadicalCongr` preserves composition of group isomorphisms. -/
@[simp] theorem perfectRadicalCongr_trans (e₁ : G ≃* G') (e₂ : G' ≃* G'') :
    (e₁.trans e₂).perfectRadicalCongr = e₁.perfectRadicalCongr.trans e₂.perfectRadicalCongr := by
  ext; rfl

end PerfectRadicalCongr
end MulEquiv

/-! ## 2. Hypoabelian Groups -/

namespace Group

/-- A group `G` is **hypoabelian** if its perfect radical is trivial (`𝒫(G) = ⊥`), equivalently if
`G` contains no nontrivial perfect subgroup. -/
class IsHypoabelian (G : Type*) [Group G] : Prop where
  /-- The perfect radical of a hypoabelian group is the trivial subgroup `⊥`. -/
  perfectRadical_eq_bot' : perfectRadical G = ⊥

section IsHypoabelianAPI
variable {G G' : Type*} [Group G] [Group G']

variable (G) in
/-- Definitional characterization of `Group.IsHypoabelian` via `Group.perfectRadical G = ⊥`. -/
theorem isHypoabelian_def : IsHypoabelian G ↔ perfectRadical G = ⊥ :=
  ⟨fun h ↦ h.perfectRadical_eq_bot', fun h ↦ ⟨h⟩⟩

variable (G) in
/-- The perfect radical of a hypoabelian group equals `⊥`. -/
@[simp, grind =] theorem perfectRadical_eq_bot [IsHypoabelian G] : perfectRadical G = ⊥ :=
  IsHypoabelian.perfectRadical_eq_bot'

/-- A group `G` is hypoabelian if and only if every perfect subgroup of `G` is trivial. -/
@[grind =] theorem isHypoabelian_iff_forall_isPerfect_eq_bot :
    IsHypoabelian G ↔ ∀ H : Subgroup G, IsPerfect H → H = ⊥ := by
  rw [isHypoabelian_def, ← le_bot_iff, perfectRadical_le_iff]; simp_rw [le_bot_iff]

/-- Every perfect subgroup of a hypoabelian group is equal to `⊥`. -/
theorem IsHypoabelian.eq_bot_of_isPerfect [IsHypoabelian G] (H : Subgroup G) [IsPerfect H] :
    H = ⊥ :=
  isHypoabelian_iff_forall_isPerfect_eq_bot.mp ‹IsHypoabelian G› H ‹IsPerfect H›

variable (G) in
/-- Any group that is simultaneously hypoabelian and perfect is trivial. -/
theorem IsHypoabelian.subsingleton_of_isPerfect [IsHypoabelian G] [IsPerfect G] :
    Subsingleton G := by
  have htop : (⊤ : Subgroup G) = ⊥ := by rw [← perfectRadical_eq_top G, perfectRadical_eq_bot G]
  exact ⟨fun a b ↦ (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top a)).trans
    (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top b)).symm⟩

variable (G) in
/-- A nontrivial hypoabelian group is not perfect. -/
theorem IsHypoabelian.not_isPerfect [Nontrivial G] [IsHypoabelian G] : ¬ IsPerfect G := fun hP ↦ by
  have : IsPerfect G := hP; have : Subsingleton G := subsingleton_of_isPerfect G
  exact false_of_nontrivial_of_subsingleton G

variable (G) in
/-- Every subsingleton group is hypoabelian. -/
instance instIsHypoabelianSubsingleton [Subsingleton G] : IsHypoabelian G :=
  ⟨Subsingleton.elim _ _⟩

/-- Hypoabelianity pulls back along injective group homomorphisms. -/
theorem IsHypoabelian.of_injective [IsHypoabelian G'] {f : G →* G'} (hf : Function.Injective f) :
    IsHypoabelian G := by
  rw [isHypoabelian_def, ← Subgroup.map_eq_bot_iff_of_injective _ hf]
  exact eq_bot_iff.mpr ((map_perfectRadical_le f).trans_eq (perfectRadical_eq_bot G'))

/-- Every subgroup of a hypoabelian group is hypoabelian. -/
instance instIsHypoabelianSubgroup [IsHypoabelian G] (K : Subgroup G) : IsHypoabelian K :=
  IsHypoabelian.of_injective K.subtype_injective

/-- Finite products of hypoabelian groups are hypoabelian. -/
instance instIsHypoabelianProd {H : Type*} [Group H] [IsHypoabelian G] [IsHypoabelian H] :
    IsHypoabelian (G × H) := by
  rw [isHypoabelian_def, eq_bot_iff]
  intro p hp
  have hp₁ : p.1 ∈ perfectRadical G := apply_mem_perfectRadical (MonoidHom.fst G H) hp
  have hp₂ : p.2 ∈ perfectRadical H := apply_mem_perfectRadical (MonoidHom.snd G H) hp
  rw [perfectRadical_eq_bot G] at hp₁; rw [perfectRadical_eq_bot H] at hp₂
  exact Subgroup.mem_bot.mpr (Prod.ext (Subgroup.mem_bot.mp hp₁) (Subgroup.mem_bot.mp hp₂))

variable (G) in
/-- Every solvable group is hypoabelian. -/
instance instIsHypoabelianOfIsSolvable [IsSolvable G] : IsHypoabelian G := by
  obtain ⟨n, hn⟩ := ‹IsSolvable G›.solvable
  exact ⟨eq_bot_iff.mpr ((perfectRadical_le_derivedSeries G n).trans_eq hn)⟩

variable (G) in
/-- Every nilpotent group is hypoabelian. -/
theorem IsHypoabelian.of_isNilpotent [IsNilpotent G] : IsHypoabelian G :=
  have : IsSolvable G := Group.IsNilpotent.to_isSolvable; inferInstance

variable (G) in
/-- Every multiplicative commutative group is hypoabelian. -/
instance instIsHypoabelianOfIsMulCommutative [IsMulCommutative G] : IsHypoabelian G := inferInstance

end IsHypoabelianAPI
end Group

/-- Isomorphic groups are simultaneously hypoabelian. -/
theorem MulEquiv.isHypoabelian_iff {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Group.IsHypoabelian G ↔ Group.IsHypoabelian G' :=
  ⟨fun h ↦ @Group.IsHypoabelian.of_injective G' G _ _ h e.symm.toMonoidHom e.symm.injective,
    fun h ↦ @Group.IsHypoabelian.of_injective G G' _ _ h e.toMonoidHom e.injective⟩

/-! ## 3. Hypoabelianization and Algebraic Plus-Quotients -/

namespace Group

/-- The **hypoabelianization** `G / 𝒫(G)` of a group `G`, defined as the quotient of `G` by its
perfect radical `Group.perfectRadical G`. -/
def Hypoabelianization (G : Type*) [Group G] : Type _ := G ⧸ perfectRadical G
deriving Group

/-- Trivial element instance on `Group.Hypoabelianization G`. -/
instance instInhabitedHypoabelianization (G : Type*) [Group G] :
    Inhabited (Hypoabelianization G) := ⟨1⟩

/-- The canonical surjective quotient homomorphism `G →* Group.Hypoabelianization G`. -/
def toHypoabelianization (G : Type*) [Group G] : G →* Hypoabelianization G :=
  QuotientGroup.mk' (perfectRadical G)

section HypoabelianizationProjection
variable {G Q : Type*} [Group G] [Group Q]

variable (G) in
/-- `Group.toHypoabelianization G` is surjective. -/
theorem toHypoabelianization_surjective : Function.Surjective (toHypoabelianization G) :=
  QuotientGroup.mk'_surjective (perfectRadical G)

variable (G) in
/-- The kernel of `Group.toHypoabelianization G` is `Group.perfectRadical G`. -/
@[simp, grind =] theorem ker_toHypoabelianization :
    (toHypoabelianization G).ker = perfectRadical G := QuotientGroup.ker_mk' (perfectRadical G)

/-- An element of `G` maps to `1` in `Group.Hypoabelianization G` iff it lies in `𝒫(G)`. -/
@[simp, grind =] theorem toHypoabelianization_eq_one_iff {x : G} :
    toHypoabelianization G x = 1 ↔ x ∈ perfectRadical G := by
  rw [← MonoidHom.mem_ker, ker_toHypoabelianization]

/-- Two elements of `G` agree in `Group.Hypoabelianization G` iff `x⁻¹ * y ∈ 𝒫(G)`. -/
theorem toHypoabelianization_eq_iff {x y : G} :
    toHypoabelianization G x = toHypoabelianization G y ↔ x⁻¹ * y ∈ perfectRadical G := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, toHypoabelianization_eq_one_iff]

variable (G) in
/-- The hypoabelianization `G / 𝒫(G)` of any group `G` is hypoabelian. -/
instance instIsHypoabelianHypoabelianization : IsHypoabelian (Hypoabelianization G) := by
  rw [isHypoabelian_iff_forall_isPerfect_eq_bot]; intro H hH; have : IsPerfect H := hH
  let q := toHypoabelianization G; let M : Subgroup G := H.comap q
  have hker_le : perfectRadical G ≤ M := by
    rw [← ker_toHypoabelianization G]
    intro x hx; rw [MonoidHom.mem_ker] at hx; rw [Subgroup.mem_comap, hx]; exact H.one_mem
  have hrad_le_comm : perfectRadical G ≤ ⁅M, M⁆ :=
    (commutator_perfectRadical_eq_self G).symm.trans_le (Subgroup.commutator_mono hker_le hker_le)
  have hmap_M : M.map q = H :=
    Subgroup.map_comap_eq_self_of_surjective (toHypoabelianization_surjective G) H
  have hmap_comm : (⁅M, M⁆).map q = H := by
    rw [Subgroup.map_commutator, hmap_M, Subgroup.commutator_eq_self]
  have hM_perf : ⁅M, M⁆ = M := by
    refine le_antisymm (Subgroup.commutator_le_self M) fun m hm ↦ ?_
    have hqm : q m ∈ (⁅M, M⁆).map q := by
      rw [hmap_comm, ← hmap_M]; exact Subgroup.mem_map_of_mem q hm
    obtain ⟨c, hc, hqc⟩ := Subgroup.mem_map.mp hqm
    have hdiff : c⁻¹ * m ∈ perfectRadical G := toHypoabelianization_eq_iff.mp hqc
    simpa only [mul_inv_cancel_left] using (⁅M, M⁆).mul_mem hc (hrad_le_comm hdiff)
  have hM_le_rad : M ≤ perfectRadical G := le_perfectRadical_of_commutator_eq_self hM_perf
  rw [← hmap_M, eq_bot_iff]; rintro _ ⟨m, hm, rfl⟩
  exact Subgroup.mem_bot.mpr (toHypoabelianization_eq_one_iff.mpr (hM_le_rad hm))

/-- Any group homomorphism `f : G →* Q` into a hypoabelian group `Q` kills `Group.perfectRadical G`.
-/
theorem perfectRadical_le_ker [IsHypoabelian Q] (f : G →* Q) : perfectRadical G ≤ f.ker := by
  rw [← Subgroup.map_eq_bot_iff]
  exact eq_bot_iff.mpr ((map_perfectRadical_le f).trans_eq (perfectRadical_eq_bot Q))

end HypoabelianizationProjection

namespace Hypoabelianization
section UniversalProperty
variable {G G' G'' Q : Type*} [Group G] [Group G'] [Group G''] [Group Q]

variable (G) in
/-- Canonical isomorphism identifying `Group.Hypoabelianization G` with
`G ⧸ Group.perfectRadical G`. -/
def quotientMulEquiv : Hypoabelianization G ≃* G ⧸ perfectRadical G :=
  show G ⧸ perfectRadical G ≃* G ⧸ perfectRadical G from MulEquiv.refl (G ⧸ perfectRadical G)

/-- Evaluation of `Group.Hypoabelianization.quotientMulEquiv` on elements of `G`. -/
@[simp, grind =] theorem quotientMulEquiv_apply (x : G) :
    quotientMulEquiv G (toHypoabelianization G x) = (x : G ⧸ perfectRadical G) := (rfl)

/-- Evaluation of `(Group.Hypoabelianization.quotientMulEquiv G).symm` on cosets. -/
@[simp, grind =] theorem quotientMulEquiv_symm_apply (x : G) :
    (quotientMulEquiv G).symm (x : G ⧸ perfectRadical G) = toHypoabelianization G x := (rfl)

/-- Two monoid homomorphisms out of `Group.Hypoabelianization G` are equal if they agree after
precomposition with `Group.toHypoabelianization G`. -/
@[ext] theorem hom_ext {M : Type*} [Monoid M] {φ ψ : Hypoabelianization G →* M}
    (h : φ.comp (toHypoabelianization G) = ψ.comp (toHypoabelianization G)) : φ = ψ :=
  MonoidHom.ext fun x ↦ by
    obtain ⟨g, rfl⟩ := toHypoabelianization_surjective G x; exact DFunLike.congr_fun h g

/-- **Universal property of the hypoabelianization**: any group homomorphism `f : G →* Q` into a
hypoabelian group `Q` descends to `Group.Hypoabelianization G →* Q`. -/
def lift [IsHypoabelian Q] (f : G →* Q) : Hypoabelianization G →* Q :=
  show G ⧸ perfectRadical G →* Q from
    QuotientGroup.lift (perfectRadical G) f (perfectRadical_le_ker f)

/-- Evaluation of `Group.Hypoabelianization.lift f` on the image of an element of `G`. -/
@[simp, grind =] theorem lift_mk [IsHypoabelian Q] (f : G →* Q) (x : G) :
    lift f (toHypoabelianization G x) = f x := (rfl)

/-- `Group.Hypoabelianization.lift f` composed with `Group.toHypoabelianization G` equals `f`. -/
@[simp] theorem lift_comp_toHypoabelianization [IsHypoabelian Q] (f : G →* Q) :
    (lift f).comp (toHypoabelianization G) = f := (rfl)

variable (G) in
/-- Lifting `Group.toHypoabelianization G` yields the identity on `Group.Hypoabelianization G`. -/
@[simp] theorem lift_toHypoabelianization :
    lift (toHypoabelianization G) = MonoidHom.id (Hypoabelianization G) := by ext; rfl

/-- Unique factorization of `f : G →* Q` through `Group.toHypoabelianization G` when `Q` is
hypoabelian. -/
theorem existsUnique_comp_toHypoabelianization [IsHypoabelian Q] (f : G →* Q) :
    ∃! φ : Hypoabelianization G →* Q, φ.comp (toHypoabelianization G) = f :=
  ⟨lift f, lift_comp_toHypoabelianization f, fun _ hφ ↦ hom_ext hφ⟩

/-- Universal bijection `(Group.Hypoabelianization G →* Q) ≃ (G →* Q)` given by precomposing with
`Group.toHypoabelianization G`, with inverse `Group.Hypoabelianization.lift`. -/
def liftEquiv [IsHypoabelian Q] : (Hypoabelianization G →* Q) ≃ (G →* Q) where
  toFun φ := φ.comp (toHypoabelianization G)
  invFun := lift
  left_inv _ := hom_ext (lift_comp_toHypoabelianization _)
  right_inv := lift_comp_toHypoabelianization

/-- Forward evaluation of `Group.Hypoabelianization.liftEquiv`. -/
@[simp, grind =] theorem liftEquiv_apply [IsHypoabelian Q] (φ : Hypoabelianization G →* Q) :
    liftEquiv φ = φ.comp (toHypoabelianization G) := (rfl)

/-- Inverse evaluation of `Group.Hypoabelianization.liftEquiv` agrees with `lift`. -/
@[simp, grind =] theorem liftEquiv_symm_apply [IsHypoabelian Q] (f : G →* Q) :
    liftEquiv.symm f = lift f := (rfl)

variable (G) in
/-- When `G` is already hypoabelian, `Group.toHypoabelianization G` is an isomorphism
`G ≃* Group.Hypoabelianization G`. -/
def equivOfIsHypoabelian [IsHypoabelian G] : G ≃* Hypoabelianization G :=
  MonoidHom.toMulEquiv (toHypoabelianization G) (lift (MonoidHom.id G))
    (lift_comp_toHypoabelianization _) (hom_ext (by ext; simp))

/-- Forward evaluation of `Group.Hypoabelianization.equivOfIsHypoabelian`. -/
@[simp, grind =] theorem equivOfIsHypoabelian_apply [IsHypoabelian G] (x : G) :
    equivOfIsHypoabelian G x = toHypoabelianization G x := (rfl)

/-- Inverse evaluation of `Group.Hypoabelianization.equivOfIsHypoabelian` on images from `G`. -/
@[simp, grind =] theorem equivOfIsHypoabelian_symm_apply [IsHypoabelian G] (x : G) :
    (equivOfIsHypoabelian G).symm (toHypoabelianization G x) = x := (rfl)

/-- Covariant functoriality of `Group.Hypoabelianization` along `f : G →* G'`. -/
def map (f : G →* G') : Hypoabelianization G →* Hypoabelianization G' :=
  lift ((toHypoabelianization G').comp f)

/-- Explicit definition of `Group.Hypoabelianization.map` via `Group.Hypoabelianization.lift`. -/
theorem map_def (f : G →* G') : map f = lift ((toHypoabelianization G').comp f) := (rfl)

/-- Evaluation of `Group.Hypoabelianization.map f` on the image of an element of `G`. -/
@[simp, grind =] theorem map_mk (f : G →* G') (x : G) :
    map f (toHypoabelianization G x) = toHypoabelianization G' (f x) := (rfl)

/-- Naturality of `Group.toHypoabelianization` with respect to `Group.Hypoabelianization.map`. -/
@[simp] theorem map_comp_toHypoabelianization (f : G →* G') :
    (map f).comp (toHypoabelianization G) = (toHypoabelianization G').comp f := (rfl)

variable (G) in
/-- `Group.Hypoabelianization.map` sends the identity homomorphism to the identity. -/
@[simp] theorem map_id : map (MonoidHom.id G) = MonoidHom.id (Hypoabelianization G) := by ext; simp

/-- `Group.Hypoabelianization.map` preserves composition of group homomorphisms. -/
theorem map_comp (f : G →* G') (g : G' →* G'') : map (g.comp f) = (map g).comp (map f) := by
  ext; simp

/-- Pointwise functoriality of `Group.Hypoabelianization.map` under composition. -/
@[simp] theorem map_apply_map (f : G →* G') (g : G' →* G'') (x : Hypoabelianization G) :
    map g (map f x) = map (g.comp f) x := by rw [map_comp, MonoidHom.comp_apply]

end UniversalProperty
end Hypoabelianization
end Group

namespace MulEquiv
section HypoabelianizationCongr
variable {G G' G'' : Type*} [Group G] [Group G'] [Group G'']

/-- Isomorphic groups have canonically isomorphic hypoabelianizations. -/
def hypoabelianizationCongr (e : G ≃* G') :
    Group.Hypoabelianization G ≃* Group.Hypoabelianization G' :=
  MonoidHom.toMulEquiv (Group.Hypoabelianization.map e.toMonoidHom)
    (Group.Hypoabelianization.map e.symm.toMonoidHom) (by ext; simp) (by ext; simp)

/-- Evaluation of `MulEquiv.hypoabelianizationCongr e` on the image of an element of `G`. -/
@[simp, grind =] theorem hypoabelianizationCongr_apply (e : G ≃* G') (x : G) :
    e.hypoabelianizationCongr (Group.toHypoabelianization G x) =
      Group.toHypoabelianization G' (e x) := (rfl)

/-- `MulEquiv.hypoabelianizationCongr` preserves the identity isomorphism. -/
@[simp] theorem hypoabelianizationCongr_refl :
    (MulEquiv.refl G).hypoabelianizationCongr = MulEquiv.refl (Group.Hypoabelianization G) :=
  MulEquiv.toMonoidHom_injective (Group.Hypoabelianization.map_id G)

/-- `MulEquiv.hypoabelianizationCongr` commutes with taking inverses. -/
@[simp] theorem hypoabelianizationCongr_symm (e : G ≃* G') :
    e.hypoabelianizationCongr.symm = e.symm.hypoabelianizationCongr := (rfl)

/-- `MulEquiv.hypoabelianizationCongr` preserves composition of group isomorphisms. -/
@[simp] theorem hypoabelianizationCongr_trans (e₁ : G ≃* G') (e₂ : G' ≃* G'') :
    (e₁.trans e₂).hypoabelianizationCongr =
      e₁.hypoabelianizationCongr.trans e₂.hypoabelianizationCongr :=
  MulEquiv.toMonoidHom_injective (Group.Hypoabelianization.map_comp e₁.toMonoidHom e₂.toMonoidHom)

end HypoabelianizationCongr
end MulEquiv

/-! ### Relative Algebraic Plus-Quotients and Preservation of Abelianization -/

namespace Subgroup
section PlusQuotient
variable {G : Type*} [Group G]

/-- Every perfect subgroup `N ≤ G` is contained in the commutator subgroup `commutator G`. -/
theorem le_commutator_of_isPerfect (N : Subgroup G) [Group.IsPerfect N] : N ≤ _root_.commutator G :=
  (Group.le_perfectRadical_of_isPerfect N).trans (Group.perfectRadical_le_commutator G)

/-- For a perfect normal subgroup `N ◁ G`, the projection `G →* Group.Hypoabelianization G`
descends through the algebraic plus-quotient `G ⧸ N`. -/
def quotientToHypoabelianization (N : Subgroup G) [N.Normal] [Group.IsPerfect N] :
    G ⧸ N →* Group.Hypoabelianization G :=
  QuotientGroup.lift N (Group.toHypoabelianization G)
    ((Group.le_perfectRadical_of_isPerfect N).trans_eq (Group.ker_toHypoabelianization G).symm)

/-- Evaluation of `Subgroup.quotientToHypoabelianization N` on cosets in `G ⧸ N`. -/
@[simp, grind =] theorem quotientToHypoabelianization_mk (N : Subgroup G) [N.Normal]
    [Group.IsPerfect N] (g : G) :
    N.quotientToHypoabelianization (g : G ⧸ N) = Group.toHypoabelianization G g := (rfl)

/-- `Subgroup.quotientToHypoabelianization N` is surjective. -/
theorem quotientToHypoabelianization_surjective (N : Subgroup G) [N.Normal] [Group.IsPerfect N] :
    Function.Surjective N.quotientToHypoabelianization := fun y ↦ by
  obtain ⟨g, rfl⟩ := Group.toHypoabelianization_surjective G y; exact ⟨(g : G ⧸ N), rfl⟩

/-- The kernel of `Subgroup.quotientToHypoabelianization N` is the image of `𝒫(G)` in `G ⧸ N`. -/
@[simp] theorem ker_quotientToHypoabelianization (N : Subgroup G) [N.Normal] [Group.IsPerfect N] :
    N.quotientToHypoabelianization.ker = (Group.perfectRadical G).map (QuotientGroup.mk' N) := by
  rw [quotientToHypoabelianization, QuotientGroup.ker_lift, Group.ker_toHypoabelianization]

/-- Quotienting `G` by a perfect normal subgroup `N ◁ G` maps the perfect radical onto the perfect
radical of `G ⧸ N`: `𝒫(G / N) = 𝒫(G) / N`. -/
theorem perfectRadical_quotient_of_isPerfect (N : Subgroup G) [N.Normal] [Group.IsPerfect N] :
    Group.perfectRadical (G ⧸ N) = (Group.perfectRadical G).map (QuotientGroup.mk' N) := by
  refine le_antisymm ?_ (Group.map_perfectRadical_le (QuotientGroup.mk' N))
  rw [← ker_quotientToHypoabelianization N]; exact Group.perfectRadical_le_ker _

/-- Quotienting `G` by a perfect normal subgroup `N ◁ G` preserves the hypoabelianization up to
canonical isomorphism: `(G / N)_hyp ≃* G_hyp`. -/
def quotientHypoabelianizationMulEquiv (N : Subgroup G) [N.Normal] [Group.IsPerfect N] :
    Group.Hypoabelianization (G ⧸ N) ≃* Group.Hypoabelianization G :=
  MonoidHom.toMulEquiv
    (Group.Hypoabelianization.lift N.quotientToHypoabelianization)
    (Group.Hypoabelianization.map (QuotientGroup.mk' N)) (by ext x; simp) (by ext g; simp)

/-- Forward evaluation of `Subgroup.quotientHypoabelianizationMulEquiv N` on elements of `G`. -/
@[simp, grind =] theorem quotientHypoabelianizationMulEquiv_apply (N : Subgroup G) [N.Normal]
    [Group.IsPerfect N] (g : G) :
    N.quotientHypoabelianizationMulEquiv (Group.toHypoabelianization (G ⧸ N) (g : G ⧸ N)) =
      Group.toHypoabelianization G g := (rfl)

/-- Inverse evaluation of `Subgroup.quotientHypoabelianizationMulEquiv N`. -/
@[simp, grind =] theorem quotientHypoabelianizationMulEquiv_symm_apply (N : Subgroup G) [N.Normal]
    [Group.IsPerfect N] (x : Group.Hypoabelianization G) :
    N.quotientHypoabelianizationMulEquiv.symm x =
      Group.Hypoabelianization.map (QuotientGroup.mk' N) x := (rfl)

/-- **Abelianization invariance under algebraic plus-quotients**: for any perfect normal subgroup
`N ◁ G`, the quotient map `G →* G ⧸ N` induces a canonical group isomorphism
`Abelianization (G ⧸ N) ≃* Abelianization G`. -/
def quotientAbelianizationMulEquiv (N : Subgroup G) [N.Normal] [Group.IsPerfect N] :
    Group.Abelianization (G ⧸ N) ≃* Group.Abelianization G :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift
      (QuotientGroup.lift N (Group.Abelianization.of : G →* Group.Abelianization G)
        ((le_commutator_of_isPerfect N).trans_eq (Group.Abelianization.ker_of G).symm)))
    (Group.Abelianization.map (QuotientGroup.mk' N))
    (Group.Abelianization.hom_ext _ _ (QuotientGroup.monoidHom_ext N rfl))
    (Group.Abelianization.hom_ext _ _ rfl)

/-- Forward evaluation of `Subgroup.quotientAbelianizationMulEquiv N` on generators from `G`. -/
@[simp, grind =] theorem quotientAbelianizationMulEquiv_apply (N : Subgroup G) [N.Normal]
    [Group.IsPerfect N] (g : G) :
    N.quotientAbelianizationMulEquiv (Group.Abelianization.of (g : G ⧸ N)) =
      Group.Abelianization.of g := (rfl)

/-- Inverse evaluation of `Subgroup.quotientAbelianizationMulEquiv N`. -/
@[simp, grind =] theorem quotientAbelianizationMulEquiv_symm_apply (N : Subgroup G) [N.Normal]
    [Group.IsPerfect N] (x : Group.Abelianization G) :
    N.quotientAbelianizationMulEquiv.symm x = Group.Abelianization.map (QuotientGroup.mk' N) x :=
      (rfl)

end PlusQuotient
end Subgroup

namespace Group.Hypoabelianization

/-- Specializing `Subgroup.quotientAbelianizationMulEquiv` at `N = Group.perfectRadical G` yields a
canonical isomorphism `Abelianization (Group.Hypoabelianization G) ≃* Abelianization G`. -/
def abelianizationMulEquiv (G : Type*) [Group G] :
    Group.Abelianization (Group.Hypoabelianization G) ≃* Group.Abelianization G :=
  (quotientMulEquiv G).abelianizationCongr.trans
    (Group.perfectRadical G).quotientAbelianizationMulEquiv

/-- Forward evaluation of `Group.Hypoabelianization.abelianizationMulEquiv` on elements of `G`. -/
@[simp, grind =] theorem abelianizationMulEquiv_apply {G : Type*} [Group G] (g : G) :
    abelianizationMulEquiv G (Group.Abelianization.of (Group.toHypoabelianization G g)) =
      Group.Abelianization.of g := (rfl)

/-- Inverse evaluation of `Group.Hypoabelianization.abelianizationMulEquiv`. -/
@[simp, grind =] theorem abelianizationMulEquiv_symm_apply {G : Type*} [Group G]
    (x : Group.Abelianization G) :
    (abelianizationMulEquiv G).symm x =
      Group.Abelianization.map (Group.toHypoabelianization G) x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (_root_.commutator G) x; rfl

end Group.Hypoabelianization

/-! ## 4. Plus-Construction Identification of `K₁(R)` and Central Extension Bridge to `K₂(R)` -/

namespace MonoidHom.IsCentralExtension

/-- **Uniqueness of lifts from a perfect group into a central extension**: if `p : E →* H` is a
central extension and `P` is a perfect group, any two homomorphisms `f₁, f₂ : P →* E` satisfying
`p.comp f₁ = p.comp f₂` are equal. -/
theorem eq_of_comp_eq {P E H : Type*} [Group P] [Group E] [Group H] [Group.IsPerfect P]
    {p : E →* H} (hp : p.IsCentralExtension) {f₁ f₂ : P →* E} (h : p.comp f₁ = p.comp f₂) :
    f₁ = f₂ := MonoidHom.eq_of_comp_eq_of_ker_le_center hp.ker_le_center h

end MonoidHom.IsCentralExtension

namespace TauCeti
namespace StableGeneralLinearGroup

/-- For any associative unital ring `R`, the stable elementary subgroup `E_∞(R)` is perfect. -/
instance instIsPerfectElementarySubgroup (R : Type*) [Ring R] :
    Group.IsPerfect (elementarySubgroup R) :=
  SteinbergGroup.isPerfect_elementarySubgroup R

/-- **Maximal perfect radical of `GL_∞(R)`**: for every associative unital ring `R`, the perfect
radical of `TauCeti.StableGeneralLinearGroup R` is `elementarySubgroup R`. -/
@[simp] theorem perfectRadical_eq_elementarySubgroup (R : Type*) [Ring R] :
    Group.perfectRadical (StableGeneralLinearGroup R) = elementarySubgroup R := by
  refine le_antisymm ?_ (Group.le_perfectRadical_of_isPerfect (elementarySubgroup R))
  exact (Group.perfectRadical_le_commutator (StableGeneralLinearGroup R)).trans_eq
    elementarySubgroup_eq_commutator.symm

/-- **Plus-construction identification of `K₁(R)`**: the hypoabelianization
`GL_∞(R) / 𝒫(GL_∞(R))` is canonically isomorphic to `TauCeti.AlgebraicK1 R`. -/
noncomputable def hypoabelianizationMulEquivK1 (R : Type*) [Ring R] :
    Group.Hypoabelianization (StableGeneralLinearGroup R) ≃* AlgebraicK1 R :=
  (Group.Hypoabelianization.quotientMulEquiv (StableGeneralLinearGroup R)).trans
    ((QuotientGroup.quotientMulEquivOfEq (perfectRadical_eq_elementarySubgroup R)).trans
      (AlgebraicK1.quotientElementarySubgroupEquiv R))

/-- Forward evaluation of `hypoabelianizationMulEquivK1 R` on elements of `GL_∞(R)`. -/
@[simp, grind =] theorem hypoabelianizationMulEquivK1_apply (R : Type*) [Ring R]
    (x : StableGeneralLinearGroup R) :
    hypoabelianizationMulEquivK1 R (Group.toHypoabelianization (StableGeneralLinearGroup R) x) =
      Group.Abelianization.of x := by
  simp [hypoabelianizationMulEquivK1]

/-- Inverse evaluation of `hypoabelianizationMulEquivK1 R` on generators of `K₁(R)`. -/
@[simp, grind =] theorem hypoabelianizationMulEquivK1_symm_apply (R : Type*) [Ring R]
    (x : StableGeneralLinearGroup R) :
    (hypoabelianizationMulEquivK1 R).symm (Group.Abelianization.of x) =
      Group.toHypoabelianization (StableGeneralLinearGroup R) x :=
  MulEquiv.symm_apply_eq (hypoabelianizationMulEquivK1 R) |>.mpr
    (hypoabelianizationMulEquivK1_apply R x).symm

end StableGeneralLinearGroup

namespace SteinbergGroup
open PaperLib.Algebra.KTheory.SteinbergGroup

/-- Because `PaperLib.Algebra.KTheory.SteinbergGroup R` is perfect, its perfect radical is `⊤`. -/
theorem perfectRadical_eq_top (R : Type*) [Ring R] : Group.perfectRadical (SteinbergGroup R) = ⊤ :=
  Group.perfectRadical_eq_top (SteinbergGroup R)

/-- Codomain restriction `ϕ̂_R : St(R) →* E_∞(R)` of
`PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R` onto its
image `TauCeti.StableGeneralLinearGroup.elementarySubgroup R`. -/
noncomputable def toElementarySubgroup (R : Type*) [Ring R] :
    SteinbergGroup R →* StableGeneralLinearGroup.elementarySubgroup R :=
  (toStableGL R).codRestrict (StableGeneralLinearGroup.elementarySubgroup R) fun x ↦
    range_toStableGL R ▸ ⟨x, rfl⟩

/-- Explicit `codRestrict` formula for `SteinbergGroup.toElementarySubgroup`. -/
theorem toElementarySubgroup_def (R : Type*) [Ring R] :
    toElementarySubgroup R =
      (toStableGL R).codRestrict (StableGeneralLinearGroup.elementarySubgroup R)
        (fun x ↦ range_toStableGL R ▸ ⟨x, rfl⟩) := (rfl)

/-- Coercion of `toElementarySubgroup R x` into `GL_∞(R)` equals `toStableGL R x`. -/
@[simp, grind =] theorem coe_toElementarySubgroup (R : Type*) [Ring R] (x : SteinbergGroup R) :
    (toElementarySubgroup R x : StableGeneralLinearGroup R) = toStableGL R x := (rfl)

/-- Composing `toElementarySubgroup R` with the inclusion of `E_∞(R)` recovers `toStableGL R`. -/
@[simp] theorem subtype_comp_toElementarySubgroup (R : Type*) [Ring R] :
    (StableGeneralLinearGroup.elementarySubgroup R).subtype.comp (toElementarySubgroup R) =
      toStableGL R := (rfl)

/-- `PaperLib.Algebra.KTheory.SteinbergGroup.toElementarySubgroup R` is surjective onto `E_∞(R)`. -/
theorem toElementarySubgroup_surjective (R : Type*) [Ring R] :
    Function.Surjective (toElementarySubgroup R) := fun ⟨y, hy⟩ ↦ by
  obtain ⟨x, rfl⟩ := range_toStableGL R ▸ hy; exact ⟨x, rfl⟩

/-- The range of `PaperLib.Algebra.KTheory.SteinbergGroup.toElementarySubgroup R` is `⊤`. -/
@[simp] theorem range_toElementarySubgroup (R : Type*) [Ring R] :
    (toElementarySubgroup R).range = ⊤ :=
  MonoidHom.range_eq_top.mpr (toElementarySubgroup_surjective R)

/-- The kernel of `toElementarySubgroup R` coincides with the kernel of `toStableGL R`. -/
@[simp, grind =] theorem ker_toElementarySubgroup (R : Type*) [Ring R] :
    (toElementarySubgroup R).ker = (toStableGL R).ker :=
  MonoidHom.ker_codRestrict _ _ _

/-- By Milnor's centrality theorem, `ker(toElementarySubgroup R) = Subgroup.center (St(R))`. -/
theorem ker_toElementarySubgroup_eq_center (R : Type*) [Ring R] :
    (toElementarySubgroup R).ker = Subgroup.center (SteinbergGroup R) :=
  (ker_toElementarySubgroup R).trans (ker_toStableGL_eq_center R)

/-- **Central extension bridge onto `E_∞(R)`**: `toElementarySubgroup R : St(R) →* E_∞(R)` is a
central extension of the perfect group `E_∞(R)`. -/
theorem isCentralExtension_toElementarySubgroup (R : Type*) [Ring R] :
    (toElementarySubgroup R).IsCentralExtension where
  surjective := toElementarySubgroup_surjective R
  ker_le_center := (ker_toElementarySubgroup_eq_center R).le

/-- Canonical group isomorphism identifying `ker(toElementarySubgroup R)` with Milnor's
`PaperLib.Algebra.KTheory.AlgebraicK2 R`. -/
noncomputable def kerToElementarySubgroupMulEquivK2 (R : Type*) [Ring R] :
    (toElementarySubgroup R).ker ≃* AlgebraicK2 R :=
  MulEquiv.subgroupCongr (ker_toElementarySubgroup R)

/-- Coercion of `kerToElementarySubgroupMulEquivK2 R` into `St(R)` is the identity. -/
@[simp, grind =] theorem coe_kerToElementarySubgroupMulEquivK2_apply (R : Type*) [Ring R]
    (x : (toElementarySubgroup R).ker) :
    (kerToElementarySubgroupMulEquivK2 R x : SteinbergGroup R) = x.val := (rfl)

/-- Coercion of `(kerToElementarySubgroupMulEquivK2 R).symm` into `St(R)` is the identity. -/
@[simp, grind =] theorem coe_kerToElementarySubgroupMulEquivK2_symm_apply (R : Type*) [Ring R]
    (x : AlgebraicK2 R) :
    ((kerToElementarySubgroupMulEquivK2 R).symm x : SteinbergGroup R) = x.val := (rfl)

/-- Canonical quotient isomorphism `St(R) ⧸ ker(ϕ_R) ≃* E_∞(R)` induced by `toElementarySubgroup R`.
-/
noncomputable def quotientKerMulEquivElementarySubgroup (R : Type*) [Ring R] :
    SteinbergGroup R ⧸ (toStableGL R).ker ≃* StableGeneralLinearGroup.elementarySubgroup R :=
  (QuotientGroup.quotientMulEquivOfEq (ker_toElementarySubgroup R).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (toElementarySubgroup R)
      (toElementarySubgroup_surjective R))

/-- Evaluation of `quotientKerMulEquivElementarySubgroup R` on cosets in `St(R) ⧸ ker(ϕ_R)`. -/
@[simp, grind =] theorem quotientKerMulEquivElementarySubgroup_apply (R : Type*) [Ring R]
    (x : SteinbergGroup R) :
    quotientKerMulEquivElementarySubgroup R (x : SteinbergGroup R ⧸ (toStableGL R).ker) =
      toElementarySubgroup R x := (rfl)

/-- **Uniqueness of Steinberg lifts into central extensions of `E_∞(R)`**: for any central
extension `p : E →* E_∞(R)`, any two homomorphisms `f₁, f₂ : St(R) →* E` satisfying
`p.comp f₁ = p.comp f₂` are equal. -/
theorem eq_of_isCentralExtension_comp_eq {R E : Type*} [Ring R] [Group E]
    {p : E →* StableGeneralLinearGroup.elementarySubgroup R} (hp : p.IsCentralExtension)
    {f₁ f₂ : SteinbergGroup R →* E} (h : p.comp f₁ = p.comp f₂) : f₁ = f₂ :=
  hp.eq_of_comp_eq h

end SteinbergGroup
end TauCeti

/-! ## 5. Concrete `[Nontrivial]` Separation Witnesses -/

section ConcreteWitnesses

namespace alternatingGroup

private lemma isPerfect_of_five_le_card {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Nat.card α) : Group.IsPerfect (alternatingGroup α) :=
  ⟨commutator_alternatingGroup_eq_top h5⟩

/-- The alternating group `alternatingGroup (Fin 5)` on five letters is a perfect group. -/
scoped instance instIsPerfectFinFive : Group.IsPerfect (alternatingGroup (Fin 5)) :=
  isPerfect_of_five_le_card (by simp)

end alternatingGroup

/-- The alternating group `alternatingGroup (Fin 5)` on five letters is a perfect group. -/
theorem Group.isPerfect_alternatingGroup_five : Group.IsPerfect (alternatingGroup (Fin 5)) :=
  alternatingGroup.instIsPerfectFinFive

/-- Whenever `5 ≤ Nat.card α`, the perfect radical of `Equiv.Perm α` is `alternatingGroup α`. -/
theorem Equiv.Perm.perfectRadical_eq_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Nat.card α) : Group.perfectRadical (Equiv.Perm α) = alternatingGroup α := by
  have : Group.IsPerfect (alternatingGroup α) := alternatingGroup.isPerfect_of_five_le_card h5
  refine le_antisymm ?_ (Group.le_perfectRadical_of_isPerfect (alternatingGroup α))
  exact (Group.perfectRadical_le_commutator (Equiv.Perm α)).trans_eq
    (alternatingGroup.commutator_perm_eq h5)

/-- For the symmetric group `S₅ = Equiv.Perm (Fin 5)`, the perfect radical equals `A₅`. -/
@[simp, grind =] theorem Equiv.Perm.perfectRadical_fin_five :
    Group.perfectRadical (Equiv.Perm (Fin 5)) = alternatingGroup (Fin 5) :=
  Equiv.Perm.perfectRadical_eq_alternatingGroup (by simp)

/-- The symmetric group `Equiv.Perm (Fin 5)` is not perfect (`𝒫(S₅) = A₅ ≠ S₅`). -/
theorem Equiv.Perm.not_isPerfect_fin_five : ¬ Group.IsPerfect (Equiv.Perm (Fin 5)) := by
  rw [Group.isPerfect_iff_perfectRadical_eq_top, Equiv.Perm.perfectRadical_fin_five]
  intro htop; have hidx : (alternatingGroup (Fin 5)).index = 2 := alternatingGroup.index_eq_two
  rw [htop, Subgroup.index_top] at hidx; omega

/-- The symmetric group `Equiv.Perm (Fin 5)` is not hypoabelian (`𝒫(S₅) = A₅ ≠ ⊥`). -/
theorem Equiv.Perm.not_isHypoabelian_fin_five : ¬ Group.IsHypoabelian (Equiv.Perm (Fin 5)) := by
  rw [Group.isHypoabelian_def, Equiv.Perm.perfectRadical_fin_five]
  exact (Subgroup.nontrivial_iff_ne_bot (alternatingGroup (Fin 5))).mp inferInstance

/-- The hypoabelianization of `Equiv.Perm (Fin 5)` is canonically isomorphic to `ℤˣ` (`{±1}`) via
the sign homomorphism `Equiv.Perm.sign`. -/
def Equiv.Perm.hypoabelianizationFinFiveMulEquivUnitsInt :
    Group.Hypoabelianization (Equiv.Perm (Fin 5)) ≃* ℤˣ :=
  MonoidHom.toMulEquiv
    (Group.Hypoabelianization.lift (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ))
    { toFun := fun u ↦
        if u = 1 then 1 else Group.toHypoabelianization (Equiv.Perm (Fin 5)) (Equiv.swap 0 1)
      map_one' := rfl
      map_mul' := by
        have hsq : Group.toHypoabelianization (Equiv.Perm (Fin 5)) (Equiv.swap 0 1) *
            Group.toHypoabelianization (Equiv.Perm (Fin 5)) (Equiv.swap 0 1) = 1 := by
          rw [← map_mul, Equiv.swap_mul_self, map_one]
        intro u v
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          rcases Int.units_eq_one_or v with rfl | rfl <;> simp [hsq] }
    (Group.Hypoabelianization.hom_ext <| MonoidHom.ext fun σ ↦ by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simp only [MonoidHom.comp_apply, Group.Hypoabelianization.lift_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, h, ↓reduceIte, MonoidHom.id_apply]
        exact (Group.toHypoabelianization_eq_one_iff.mpr
          (Equiv.Perm.perfectRadical_fin_five.symm ▸ Equiv.Perm.mem_alternatingGroup.mpr h)).symm
      · have hne : (-1 : ℤˣ) ≠ 1 := by decide
        simp only [MonoidHom.comp_apply, Group.Hypoabelianization.lift_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, h, hne, ↓reduceIte, MonoidHom.id_apply]
        refine Group.toHypoabelianization_eq_iff.mpr ?_
        rw [Equiv.Perm.perfectRadical_fin_five, Equiv.Perm.mem_alternatingGroup, map_mul, map_inv,
          Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1), h]
        decide)
    (MonoidHom.ext fun u ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl
      · rfl
      · have hne : (-1 : ℤˣ) ≠ 1 := by decide
        simp [hne, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1)])

/-- Evaluation of `hypoabelianizationFinFiveMulEquivUnitsInt` on permutations equals `sign`. -/
@[simp, grind =] theorem Equiv.Perm.hypoabelianizationFinFiveMulEquivUnitsInt_apply
    (σ : Equiv.Perm (Fin 5)) :
    Equiv.Perm.hypoabelianizationFinFiveMulEquivUnitsInt
      (Group.toHypoabelianization (Equiv.Perm (Fin 5)) σ) = Equiv.Perm.sign σ := (rfl)

/-- The inverse isomorphism maps `-1 : ℤˣ` to the class of the transposition `Equiv.swap 0 1`. -/
@[simp, grind =] theorem Equiv.Perm.hypoabelianizationFinFiveMulEquivUnitsInt_symm_neg_one :
    Equiv.Perm.hypoabelianizationFinFiveMulEquivUnitsInt.symm (-1 : ℤˣ) =
      Group.toHypoabelianization (Equiv.Perm (Fin 5)) (Equiv.swap 0 1) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp [Equiv.Perm.hypoabelianizationFinFiveMulEquivUnitsInt, hne]

/-- The infinite cyclic group `Multiplicative ℤ` has trivial perfect radical. -/
theorem Group.perfectRadical_multiplicative_int : Group.perfectRadical (Multiplicative ℤ) = ⊥ :=
  Group.perfectRadical_eq_bot (Multiplicative ℤ)

/-- The infinite cyclic group `Multiplicative ℤ` is hypoabelian. -/
theorem Group.isHypoabelian_multiplicative_int : Group.IsHypoabelian (Multiplicative ℤ) :=
  inferInstance

/-- The infinite cyclic group `Multiplicative ℤ` is not perfect. -/
theorem Group.not_isPerfect_multiplicative_int : ¬ Group.IsPerfect (Multiplicative ℤ) :=
  Group.IsHypoabelian.not_isPerfect (Multiplicative ℤ)

namespace TauCeti

/-- Over any nontrivial associative unital ring `R`, the stable elementary subgroup `E_∞(R)` is
nontrivial (witnessed by the elementary transvection `e_{0, 1}(1)`). -/
instance StableGeneralLinearGroup.instNontrivialElementarySubgroup (R : Type*) [Ring R]
    [Nontrivial R] : Nontrivial (StableGeneralLinearGroup.elementarySubgroup R) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let e := StableGeneralLinearGroup.of R 2 (transvectionUnit h01 (1 : R))
  have he : e ∈ StableGeneralLinearGroup.elementarySubgroup R :=
    StableGeneralLinearGroup.of_mem_elementarySubgroup (transvectionUnit_mem_elementarySubgroup _ _)
  refine ⟨⟨1, ⟨e, he⟩, fun h ↦ ?_⟩⟩
  have hval : (1 : StableGeneralLinearGroup R) = e := congrArg Subtype.val h
  have hunit : (1 : Matrix.GeneralLinearGroup (Fin 2) R) = transvectionUnit h01 (1 : R) :=
    StableGeneralLinearGroup.of_injective 2 (by simpa only [map_one] using hval)
  exact zero_ne_one (transvectionUnit_injective h01 ((transvectionUnit_zero h01).trans hunit))

/-- Over any nontrivial associative unital ring `R`, `𝒫(GL_∞(R))` is nontrivial. -/
instance StableGeneralLinearGroup.instNontrivialPerfectRadical (R : Type*) [Ring R]
    [Nontrivial R] : Nontrivial (Group.perfectRadical (StableGeneralLinearGroup R)) := by
  rw [StableGeneralLinearGroup.perfectRadical_eq_elementarySubgroup]; infer_instance

/-- Over any nontrivial associative unital ring `R`, `GL_∞(R)` is not hypoabelian. -/
theorem StableGeneralLinearGroup.not_isHypoabelian (R : Type*) [Ring R] [Nontrivial R] :
    ¬ Group.IsHypoabelian (StableGeneralLinearGroup R) := by
  rw [Group.isHypoabelian_def]
  exact (Subgroup.nontrivial_iff_ne_bot
    (Group.perfectRadical (StableGeneralLinearGroup R))).mp inferInstance

/-- For any associative unital ring `R`, `TauCeti.AlgebraicK1 R` is hypoabelian. -/
theorem AlgebraicK1.isHypoabelian (R : Type*) [Ring R] :
    Group.IsHypoabelian (AlgebraicK1 R) := inferInstance

end TauCeti
end ConcreteWitnesses
