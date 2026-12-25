module

public import PaperLib.CategoryTheory.Equivalence.OuterAut
public import Mathlib.GroupTheory.Abelianization.Defs
public import TauCeti.GroupTheory.QuotientGroup.MulAut

import TauCeti.Algebra.Group.Subgroup.Conjugates
public import TauCeti.Algebra.Group.End

/-!
# Outer Automorphisms, Characteristic Quotients, Outer Isomorphism Torsors, and Mapping Classes

This module develops characteristic quotient automorphisms, inner and outer automorphism exact
sequences, canonical outer actions on centers, abelianizations, and central quotients, outer
isomorphism right torsors, groupoid path-conjugation independence, and peripheral family-preserving
mapping class subgroups, extending `TauCeti.GroupTheory.QuotientGroup.MulAut`,
`TauCeti.Algebra.Group.Subgroup.Conjugates`, and
`PaperLib.CategoryTheory.Equivalence.OuterAut`.

## Main declarations

- `MulAut.mapQuotient_symm_mk`, `MulAut.mapQuotient_symm`,
  `MulAut.mem_ker_mapQuotient_iff_inv_mul_mem`: inverse evaluation and kernel of `mapQuotient`.
- `MulAut.ker_conj_eq_center`,
  `MulAut.quotientCenterMulEquivInnerAut`, `MulAut.outAutMk`, `MulAut.outAutMk_eq_iff`,
  `MulAut.outAutMulEquivOfCommGroup`, `MulAut.abelianizationHom`: exact sequence and abelian case.
- `MulAut.OutAut.congr`, `MulAut.OutAut.toCenterAut`, `MulAut.OutAut.toAbelianizationAut`,
  `MulAut.OutAut.quotientCenterHom`: functoriality and canonical outer actions.
- `MulEquiv.OuterEquiv`, `MulEquiv.outerSetoid`, `MulEquiv.OuterIso`,
  `MulEquiv.OuterIso.selfEquivOutAut`, `MulEquiv.OuterIso.instMulActionMulOppositeOutAut`,
  `MulEquiv.OuterIso.existsUnique_smul_eq`, `CategoryTheory.Groupoid.pathConjMulEquiv`,
  `CategoryTheory.Groupoid.outerIso_pathConjMulEquiv_eq`: outer isomorphism torsors and groupoids.
- `MulAut.PreservesFamilyUpToConj`, `MulAut.familyPreservingSubgroup`,
  `MulAut.innerAut_le_familyPreservingSubgroup`, `MulAut.OutAut.familyPreservingSubgroup`,
  `MulEquiv.preservesFamilyUpToConj_iff`, `MulAut.exists_nontrivial_preservesFamilyUpToConj`,
  `MulAut.exists_nontrivial_not_preservesFamilyUpToConj`: peripheral mapping class subgroups.

## References

* Shiv Narain, Sunil Kumar, Sandeep Kumar, Gaurav Mittal, *Fuzzy Generalizations Of Automorphism
  and Inner Automorphism of Groups*, arXiv:1909.11184 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Characteristic quotient extensions on `MulAut.mapQuotient` -/

namespace MulAut

section CharacteristicQuotient

variable {G : Type*} [Group G]

/-- Evaluating `(MulAut.mapQuotient N φ).symm` on `(x : G ⧸ N)` yields `(φ.symm x : G ⧸ N)`. -/
@[grind =]
theorem mapQuotient_symm_mk (N : Subgroup G) [N.Characteristic] (φ : MulAut G) (x : G) :
    (MulAut.mapQuotient N φ).symm (x : G ⧸ N) = (φ.symm x : G ⧸ N) := by
  apply (MulAut.mapQuotient N φ).injective; simp

/-- `(MulAut.mapQuotient N φ).symm` coincides with `MulAut.mapQuotient N φ⁻¹`. -/
@[simp, grind =]
theorem mapQuotient_symm (N : Subgroup G) [N.Characteristic] (φ : MulAut G) :
    (MulAut.mapQuotient N φ).symm = MulAut.mapQuotient N φ⁻¹ :=
  (map_inv (MulAut.mapQuotient N) φ).symm

/-- An automorphism `φ : MulAut G` belongs to `(MulAut.mapQuotient N).ker` if and only if
`g⁻¹ * φ g ∈ N` for every `g : G`. -/
@[grind =]
theorem mem_ker_mapQuotient_iff_inv_mul_mem (N : Subgroup G) [N.Characteristic] (φ : MulAut G) :
    φ ∈ (MulAut.mapQuotient N).ker ↔ ∀ g : G, g⁻¹ * φ g ∈ N := by
  rw [MulAut.mem_ker_mapQuotient_iff]
  exact forall_congr' fun g ↦ eq_comm.trans QuotientGroup.eq

end CharacteristicQuotient

/-! ### 2. Exact sequence and induced actions of `MulAut.innerAut` and `MulAut.OutAut` -/

section ExactSequence

/-- The kernel of `MulAut.conj : G →* MulAut G` is the center `Subgroup.center G`. -/
@[simp]
theorem ker_conj_eq_center (G : Type*) [Group G] :
    (MulAut.conj (G := G)).ker = Subgroup.center G := by
  ext g; rw [MonoidHom.mem_ker, MulEquiv.ext_iff, Subgroup.mem_center_iff]
  exact forall_congr' fun x ↦ by
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul, eq_comm]

/-- Canonical multiplicative isomorphism `G ⧸ Subgroup.center G ≃* MulAut.innerAut G` induced by
`MulAut.conj : G →* MulAut G`. -/
noncomputable def quotientCenterMulEquivInnerAut (G : Type*) [Group G] :
    G ⧸ Subgroup.center G ≃* MulAut.innerAut G :=
  (QuotientGroup.quotientMulEquivOfEq (ker_conj_eq_center G).symm).trans
    (QuotientGroup.quotientKerEquivRange (MulAut.conj (G := G)))

/-- Definitional formula for `MulAut.quotientCenterMulEquivInnerAut`. -/
theorem quotientCenterMulEquivInnerAut_def (G : Type*) [Group G] :
    quotientCenterMulEquivInnerAut G =
      (QuotientGroup.quotientMulEquivOfEq (ker_conj_eq_center G).symm).trans
        (QuotientGroup.quotientKerEquivRange (MulAut.conj (G := G))) := rfl

/-- `MulAut.quotientCenterMulEquivInnerAut G` maps `(g : G ⧸ Subgroup.center G)` to `conj g`. -/
@[simp, grind =]
theorem quotientCenterMulEquivInnerAut_mk {G : Type*} [Group G] (g : G) :
    (quotientCenterMulEquivInnerAut G (g : G ⧸ Subgroup.center G) : MulAut G) = MulAut.conj g := rfl

/-- Canonical quotient homomorphism `MulAut G →* MulAut.OutAut G` modulo inner automorphisms. -/
def outAutMk (G : Type*) [Group G] : MulAut G →* MulAut.OutAut G :=
  QuotientGroup.mk' (MulAut.innerAut G)

/-- Definitional formula for `MulAut.outAutMk`. -/
theorem outAutMk_def (G : Type*) [Group G] :
    outAutMk G = QuotientGroup.mk' (MulAut.innerAut G) := rfl

/-- `MulAut.outAutMk G` evaluates to `QuotientGroup.mk`. -/
@[simp, grind =]
theorem outAutMk_apply {G : Type*} [Group G] (φ : MulAut G) :
    outAutMk G φ = QuotientGroup.mk φ := rfl

/-- Every inner automorphism `MulAut.conj g` projects to `1` in `MulAut.OutAut G`. -/
@[simp, grind =]
theorem outAut_mk_conj {G : Type*} [Group G] (g : G) :
    (QuotientGroup.mk (MulAut.conj g) : MulAut.OutAut G) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩

/-- Every inner automorphism `MulAut.conj g` maps to `1` under `MulAut.outAutMk G`. -/
@[grind =]
theorem outAutMk_conj {G : Type*} [Group G] (g : G) :
    outAutMk G (MulAut.conj g) = 1 :=
  outAut_mk_conj g

/-- The kernel of `MulAut.outAutMk G` is `MulAut.innerAut G`. -/
@[simp]
theorem ker_outAutMk (G : Type*) [Group G] :
    (outAutMk G).ker = MulAut.innerAut G :=
  QuotientGroup.ker_mk' (MulAut.innerAut G)

/-- The canonical outer projection `MulAut.outAutMk G` is surjective. -/
theorem outAutMk_surjective (G : Type*) [Group G] :
    Function.Surjective (outAutMk G) :=
  QuotientGroup.mk'_surjective (MulAut.innerAut G)

/-- Two automorphisms `φ₁, φ₂ : MulAut G` have equal images in `MulAut.OutAut G` if and only if
they differ by post-composition with inner conjugation `x ↦ g * φ₁ x * g⁻¹`. -/
theorem outAutMk_eq_iff {G : Type*} [Group G] {φ₁ φ₂ : MulAut G} :
    outAutMk G φ₁ = outAutMk G φ₂ ↔ ∃ g : G, ∀ x : G, φ₂ x = g * φ₁ x * g⁻¹ := by
  rw [outAutMk_apply, outAutMk_apply, QuotientGroup.eq, MulAut.mem_innerAut_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨φ₁ g, fun x ↦ ?_⟩, fun ⟨g, hg⟩ ↦ ⟨φ₁.symm g, ?_⟩⟩
  · simpa [MulAut.conj_apply] using (congrArg φ₁ (MulEquiv.congr_fun hg x)).symm
  · ext x; change φ₁.symm g * x * (φ₁.symm g)⁻¹ = φ₁.symm (φ₂ x); rw [hg x]; simp [mul_assoc]

/-- For a commutative group `A`, `MulAut.OutAut A` is canonically isomorphic to `MulAut A`. -/
noncomputable def outAutMulEquivOfCommGroup (A : Type*) [CommGroup A] :
    MulAut.OutAut A ≃* MulAut A :=
  (QuotientGroup.quotientMulEquivOfEq (MulAut.innerAut_eq_bot_of_commGroup A)).trans
    QuotientGroup.quotientBot

/-- Definitional formula for `MulAut.outAutMulEquivOfCommGroup`. -/
theorem outAutMulEquivOfCommGroup_def (A : Type*) [CommGroup A] :
    outAutMulEquivOfCommGroup A =
      (QuotientGroup.quotientMulEquivOfEq (MulAut.innerAut_eq_bot_of_commGroup A)).trans
        QuotientGroup.quotientBot := rfl

/-- Evaluating `MulAut.outAutMulEquivOfCommGroup A` on `QuotientGroup.mk φ` recovers `φ`. -/
@[simp]
theorem outAutMulEquivOfCommGroup_mk {A : Type*} [CommGroup A] (φ : MulAut A) :
    outAutMulEquivOfCommGroup A (QuotientGroup.mk φ) = φ := rfl

/-- `(MulAut.outAutMulEquivOfCommGroup A).symm` sends `φ : MulAut A` to `QuotientGroup.mk φ`. -/
@[simp]
theorem outAutMulEquivOfCommGroup_symm_apply {A : Type*} [CommGroup A] (φ : MulAut A) :
    (outAutMulEquivOfCommGroup A).symm φ = QuotientGroup.mk φ := rfl

/-- Functorial action of `MulAut G` on `Abelianization G` as a group homomorphism. -/
def abelianizationHom (G : Type*) [Group G] :
    MulAut G →* MulAut (Group.Abelianization G) where
  toFun φ := φ.abelianizationCongr
  map_one' := Group.abelianizationCongr_refl
  map_mul' φ ψ := (Group.abelianizationCongr_trans ψ φ).symm

/-- Evaluating `MulAut.abelianizationHom G` on `φ : MulAut G` yields `φ.abelianizationCongr`. -/
@[simp, grind =]
theorem abelianizationHom_apply {G : Type*} [Group G] (φ : MulAut G) :
    abelianizationHom G φ = φ.abelianizationCongr := rfl

end ExactSequence

namespace OutAut

/-- Transporting `MulAut.innerAut G₁` along `MulAut.congr e` yields `MulAut.innerAut G₂`. -/
theorem map_congr_innerAut {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    (MulAut.innerAut G₁).map (MulAut.congr e).toMonoidHom = MulAut.innerAut G₂ := by
  ext ψ; rw [Subgroup.mem_map, MulAut.mem_innerAut_iff]
  exact ⟨by rintro ⟨_, ⟨g₁, rfl⟩, rfl⟩
            exact ⟨e g₁, by ext y; simp [MulAut.congr_apply, MulAut.conj_apply]⟩,
    by rintro ⟨g₂, rfl⟩
       exact ⟨MulAut.conj (e.symm g₂), ⟨e.symm g₂, rfl⟩, by
         ext y; simp [MulAut.congr_apply, MulAut.conj_apply]⟩⟩

/-- Group isomorphism `MulAut.OutAut G₁ ≃* MulAut.OutAut G₂` induced by `e : G₁ ≃* G₂`. -/
def congr {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    MulAut.OutAut G₁ ≃* MulAut.OutAut G₂ :=
  QuotientGroup.congr (MulAut.innerAut G₁) (MulAut.innerAut G₂) (MulAut.congr e)
    (map_congr_innerAut e)

/-- Definitional formula for `MulAut.OutAut.congr`. -/
theorem congr_def {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    congr e =
      QuotientGroup.congr (MulAut.innerAut G₁) (MulAut.innerAut G₂) (MulAut.congr e)
        (map_congr_innerAut e) := rfl

/-- `MulAut.OutAut.congr e` maps `QuotientGroup.mk φ` to `QuotientGroup.mk (MulAut.congr e φ)`. -/
@[simp, grind =]
theorem congr_mk {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (φ : MulAut G₁) :
    congr e (QuotientGroup.mk φ) = QuotientGroup.mk (MulAut.congr e φ) := rfl

/-- Transporting outer automorphisms along `MulEquiv.refl G` yields `MulEquiv.refl`. -/
@[simp]
theorem congr_refl (G : Type*) [Group G] :
    congr (MulEquiv.refl G) = MulEquiv.refl (MulAut.OutAut G) := by
  ext x; rcases QuotientGroup.mk_surjective x with ⟨φ, rfl⟩; rw [congr_mk]; congr 1

/-- Transporting outer automorphisms respects composition of group isomorphisms. -/
theorem congr_trans {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    (e₁ : G₁ ≃* G₂) (e₂ : G₂ ≃* G₃) :
    (congr e₁).trans (congr e₂) = congr (e₁.trans e₂) := by
  ext x; rcases QuotientGroup.mk_surjective x with ⟨φ, rfl⟩
  simp only [MulEquiv.trans_apply, congr_mk]; congr 1

/-- The inverse of `MulAut.OutAut.congr e` is `MulAut.OutAut.congr e.symm`. -/
@[simp]
theorem congr_symm {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    (congr e).symm = congr e.symm := by
  ext x; rcases QuotientGroup.mk_surjective x with ⟨φ, rfl⟩
  apply (congr e).injective
  rw [MulEquiv.apply_symm_apply, ← MulEquiv.trans_apply, congr_trans]
  have he : e.symm.trans e = MulEquiv.refl G₂ := e.symm_trans_self
  rw [he, congr_refl, MulEquiv.refl_apply]

/-- Every inner automorphism acts trivially on `Subgroup.center G`. -/
theorem innerAut_le_ker_characteristic_center (G : Type*) [Group G] :
    MulAut.innerAut G ≤ (MulAut.characteristic (Subgroup.center G)).ker := by
  rintro _ ⟨g, rfl⟩; rw [MonoidHom.mem_ker]; ext ⟨z, hz⟩
  simp only [MulAut.characteristic_apply_apply_coe, MulAut.conj_apply, MulAut.one_apply]
  rw [Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]

/-- Canonical group homomorphism `MulAut.OutAut G →* MulAut (Subgroup.center G)` obtained by
descending `MulAut.characteristic (Subgroup.center G)` modulo inner automorphisms. -/
def toCenterAut (G : Type*) [Group G] : MulAut.OutAut G →* MulAut (Subgroup.center G) :=
  QuotientGroup.lift (MulAut.innerAut G) (MulAut.characteristic (Subgroup.center G))
    (innerAut_le_ker_characteristic_center G)

/-- Definitional formula for `MulAut.OutAut.toCenterAut`. -/
theorem toCenterAut_def (G : Type*) [Group G] :
    toCenterAut G =
      QuotientGroup.lift (MulAut.innerAut G) (MulAut.characteristic (Subgroup.center G))
        (innerAut_le_ker_characteristic_center G) := rfl

/-- `OutAut.toCenterAut G` acts on `[φ]` via `MulAut.characteristic (Subgroup.center G) φ`. -/
@[simp, grind =]
theorem toCenterAut_mk {G : Type*} [Group G] (φ : MulAut G) :
    toCenterAut G (QuotientGroup.mk φ) = MulAut.characteristic (Subgroup.center G) φ := rfl

/-- Uniqueness of `MulAut.OutAut.toCenterAut G` factoring
`MulAut.characteristic (Subgroup.center G)` through `MulAut.outAutMk G`. -/
theorem toCenterAut_unique {G : Type*} [Group G]
    (F : MulAut.OutAut G →* MulAut (Subgroup.center G))
    (hF : F.comp (MulAut.outAutMk G) = MulAut.characteristic (Subgroup.center G)) :
    F = toCenterAut G :=
  MonoidHom.ext ((MulAut.outAutMk_surjective G).forall.mpr fun φ ↦ DFunLike.congr_fun hF φ)

/-- Every inner automorphism acts trivially on `Abelianization G`. -/
theorem innerAut_le_ker_abelianizationHom (G : Type*) [Group G] :
    MulAut.innerAut G ≤ (MulAut.abelianizationHom G).ker := by
  rintro _ ⟨g, rfl⟩; rw [MonoidHom.mem_ker]
  apply MulEquiv.toMonoidHom_injective; apply Group.Abelianization.hom_ext; ext x
  simp [MulAut.abelianizationHom_apply, MulAut.conj_apply, mul_comm (Group.Abelianization.of g)]

/-- Canonical group homomorphism `MulAut.OutAut G →* MulAut (Abelianization G)` obtained by
descending `MulAut.abelianizationHom G` modulo inner automorphisms. -/
def toAbelianizationAut (G : Type*) [Group G] :
    MulAut.OutAut G →* MulAut (Group.Abelianization G) :=
  QuotientGroup.lift (MulAut.innerAut G) (MulAut.abelianizationHom G)
    (innerAut_le_ker_abelianizationHom G)

/-- Definitional formula for `MulAut.OutAut.toAbelianizationAut`. -/
theorem toAbelianizationAut_def (G : Type*) [Group G] :
    toAbelianizationAut G =
      QuotientGroup.lift (MulAut.innerAut G) (MulAut.abelianizationHom G)
        (innerAut_le_ker_abelianizationHom G) := rfl

/-- `MulAut.OutAut.toAbelianizationAut G` acts on `[φ]` via `φ.abelianizationCongr`. -/
@[simp, grind =]
theorem toAbelianizationAut_mk {G : Type*} [Group G] (φ : MulAut G) :
    toAbelianizationAut G (QuotientGroup.mk φ) = φ.abelianizationCongr := rfl

/-- Uniqueness of `MulAut.OutAut.toAbelianizationAut G` factoring `MulAut.abelianizationHom G`
through `MulAut.outAutMk G`. -/
theorem toAbelianizationAut_unique {G : Type*} [Group G]
    (F : MulAut.OutAut G →* MulAut (Group.Abelianization G))
    (hF : F.comp (MulAut.outAutMk G) = MulAut.abelianizationHom G) :
    F = toAbelianizationAut G :=
  MonoidHom.ext ((MulAut.outAutMk_surjective G).forall.mpr fun φ ↦ DFunLike.congr_fun hF φ)

/-- Every inner automorphism of `G` induces an inner automorphism of `G ⧸ Subgroup.center G`. -/
theorem innerAut_le_ker_outAutMk_comp_mapQuotient_center (G : Type*) [Group G] :
    MulAut.innerAut G ≤
      ((MulAut.outAutMk (G ⧸ Subgroup.center G)).comp
        (MulAut.mapQuotient (Subgroup.center G))).ker := by
  rintro _ ⟨g, rfl⟩; rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
  have hconj :
      MulAut.mapQuotient (Subgroup.center G) (MulAut.conj g) =
        MulAut.conj (g : G ⧸ Subgroup.center G) := by
    ext x; rcases QuotientGroup.mk_surjective x with ⟨y, rfl⟩
    rw [MulAut.mapQuotient_mk, MulAut.conj_apply, MulAut.conj_apply,
      QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [hconj, MulAut.outAutMk_conj]

/-- Canonical group homomorphism `MulAut.OutAut G →* MulAut.OutAut (G ⧸ Subgroup.center G)`
descending `MulAut.mapQuotient (Subgroup.center G)` composed with `MulAut.outAutMk`. -/
def quotientCenterHom (G : Type*) [Group G] :
    MulAut.OutAut G →* MulAut.OutAut (G ⧸ Subgroup.center G) :=
  QuotientGroup.lift (MulAut.innerAut G)
    ((MulAut.outAutMk (G ⧸ Subgroup.center G)).comp (MulAut.mapQuotient (Subgroup.center G)))
    (innerAut_le_ker_outAutMk_comp_mapQuotient_center G)

/-- Definitional formula for `MulAut.OutAut.quotientCenterHom`. -/
theorem quotientCenterHom_def (G : Type*) [Group G] :
    quotientCenterHom G =
      QuotientGroup.lift (MulAut.innerAut G)
        ((MulAut.outAutMk (G ⧸ Subgroup.center G)).comp (MulAut.mapQuotient (Subgroup.center G)))
        (innerAut_le_ker_outAutMk_comp_mapQuotient_center G) := rfl

/-- `MulAut.OutAut.quotientCenterHom G` projects `MulAut.mapQuotient (Subgroup.center G) φ`. -/
@[simp, grind =]
theorem quotientCenterHom_mk {G : Type*} [Group G] (φ : MulAut G) :
    quotientCenterHom G (QuotientGroup.mk φ) =
      MulAut.outAutMk (G ⧸ Subgroup.center G) (MulAut.mapQuotient (Subgroup.center G) φ) := rfl

end OutAut

end MulAut

/-! ### 3. Outer isomorphism classes, right torsors, and groupoid path conjugation -/

namespace MulEquiv

section OuterEquiv

/-- Two group isomorphisms `e₁, e₂ : G₁ ≃* G₂` are outer-equivalent if `e₂` differs from `e₁` by
post-composition with inner conjugation in `G₂`. -/
def OuterEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e₁ e₂ : G₁ ≃* G₂) : Prop :=
  ∃ g₂ : G₂, ∀ x : G₁, e₂ x = g₂ * e₁ x * g₂⁻¹

/-- Unfolding characterization of `MulEquiv.OuterEquiv`. -/
@[simp, grind =]
theorem outerEquiv_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e₁ e₂ : G₁ ≃* G₂) :
    OuterEquiv e₁ e₂ ↔ ∃ g₂ : G₂, ∀ x : G₁, e₂ x = g₂ * e₁ x * g₂⁻¹ := Iff.rfl

/-- `MulEquiv.OuterEquiv` is reflexive. -/
theorem outerEquiv_refl {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    OuterEquiv e e := ⟨1, fun x ↦ by simp⟩

/-- `MulEquiv.OuterEquiv` is symmetric. -/
theorem outerEquiv_symm {G₁ G₂ : Type*} [Group G₁] [Group G₂] {e₁ e₂ : G₁ ≃* G₂}
    (h : OuterEquiv e₁ e₂) : OuterEquiv e₂ e₁ := by
  rcases h with ⟨g₂, hg₂⟩; exact ⟨g₂⁻¹, fun x ↦ by rw [hg₂ x]; group⟩

/-- `MulEquiv.OuterEquiv` is transitive. -/
theorem outerEquiv_trans {G₁ G₂ : Type*} [Group G₁] [Group G₂] {e₁ e₂ e₃ : G₁ ≃* G₂}
    (h₁₂ : OuterEquiv e₁ e₂) (h₂₃ : OuterEquiv e₂ e₃) : OuterEquiv e₁ e₃ := by
  rcases h₁₂ with ⟨g₁, hg₁⟩; rcases h₂₃ with ⟨g₂, hg₂⟩
  exact ⟨g₂ * g₁, fun x ↦ by rw [hg₂ x, hg₁ x]; group⟩

/-- On `MulAut G`, `OuterEquiv φ₁ φ₂` holds iff `outAutMk G φ₁ = outAutMk G φ₂`. -/
theorem outerEquiv_iff_outAutMk_eq {G : Type*} [Group G] (φ₁ φ₂ : MulAut G) :
    OuterEquiv φ₁ φ₂ ↔ MulAut.outAutMk G φ₁ = MulAut.outAutMk G φ₂ :=
  MulAut.outAutMk_eq_iff.symm

/-- Every inner automorphism `MulAut.conj g` is outer-equivalent to `MulEquiv.refl G`. -/
theorem outerEquiv_conj_refl {G : Type*} [Group G] (g : G) :
    OuterEquiv (MulAut.conj g) (MulEquiv.refl G) :=
  ⟨g⁻¹, fun x ↦ by simp [MulAut.conj_apply, mul_assoc]⟩

/-- Positive non-vacuity witness for `MulEquiv.OuterEquiv` on `Equiv.Perm (Fin 3)`. -/
theorem exists_nontrivial_outerEquiv :
    ∃ (e₁ e₂ : Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3)),
      e₁ ≠ e₂ ∧ OuterEquiv e₁ e₂ :=
  ⟨MulAut.conj (Equiv.swap (0 : Fin 3) 1), MulEquiv.refl (Equiv.Perm (Fin 3)),
    CategoryTheory.SingleObj.mulAut_conj_swap_perm_fin_three_ne_one,
    outerEquiv_conj_refl (Equiv.swap (0 : Fin 3) 1)⟩

/-- On `A × A` for a nontrivial commutative group `A`, `MulEquiv.prodComm` is not outer-equivalent
to `MulEquiv.refl (A × A)`. -/
theorem not_outerEquiv_prodComm_refl (A : Type*) [CommGroup A] [Nontrivial A] :
    ¬ OuterEquiv (MulEquiv.prodComm : (A × A) ≃* (A × A)) (MulEquiv.refl (A × A)) := by
  obtain ⟨a, ha⟩ := exists_ne (1 : A); rintro ⟨g, hg⟩
  have heval := congrArg Prod.fst (hg (a, 1))
  exact ha (by simpa using heval)

/-- Negative non-tautology witness for `OuterEquiv` on `Multiplicative ℤ × Multiplicative ℤ`. -/
theorem exists_nontrivial_not_outerEquiv :
    ∃ (e₁ e₂ : (Multiplicative ℤ × Multiplicative ℤ) ≃* (Multiplicative ℤ × Multiplicative ℤ)),
      ¬ OuterEquiv e₁ e₂ :=
  ⟨MulEquiv.prodComm, MulEquiv.refl (Multiplicative ℤ × Multiplicative ℤ),
    not_outerEquiv_prodComm_refl (Multiplicative ℤ)⟩

/-- Setoid on group isomorphisms `G₁ ≃* G₂` generated by `MulEquiv.OuterEquiv`. -/
def outerSetoid (G₁ G₂ : Type*) [Group G₁] [Group G₂] : Setoid (G₁ ≃* G₂) where
  r := OuterEquiv
  iseqv := ⟨outerEquiv_refl, outerEquiv_symm, outerEquiv_trans⟩

/-- Relation characterization for `MulEquiv.outerSetoid`. -/
@[simp, grind =]
theorem outerSetoid_rel_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e₁ e₂ : G₁ ≃* G₂) :
    (outerSetoid G₁ G₂).r e₁ e₂ ↔ OuterEquiv e₁ e₂ := Iff.rfl

/-- Quotient type `OuterIso G₁ G₂` of outer isomorphism classes between `G₁` and `G₂`. -/
def OuterIso (G₁ G₂ : Type*) [Group G₁] [Group G₂] : Type _ :=
  Quotient (outerSetoid G₁ G₂)

end OuterEquiv

namespace OuterIso

section Operations

variable {G₁ G₂ G₃ G₄ : Type*} [Group G₁] [Group G₂] [Group G₃] [Group G₄]

/-- Canonical projection sending `e : G₁ ≃* G₂` to its class in `MulEquiv.OuterIso G₁ G₂`. -/
def mk (e : G₁ ≃* G₂) : OuterIso G₁ G₂ :=
  Quotient.mk (outerSetoid G₁ G₂) e

/-- Definitional formula for `MulEquiv.OuterIso.mk`. -/
theorem mk_def (e : G₁ ≃* G₂) :
    mk e = Quotient.mk (outerSetoid G₁ G₂) e := rfl

/-- `MulEquiv.OuterIso.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (@mk G₁ G₂ _ _) :=
  Quotient.mk_surjective

/-- Equality criterion for `MulEquiv.OuterIso.mk` via target conjugation. -/
@[simp, grind =]
theorem mk_eq_mk_iff {e₁ e₂ : G₁ ≃* G₂} :
    mk e₁ = mk e₂ ↔ ∃ g₂ : G₂, ∀ x : G₁, e₂ x = g₂ * e₁ x * g₂⁻¹ :=
  Quotient.eq

/-- Post-composing `e : G₁ ≃* G₂` with `MulAut.conj g₂` preserves its `OuterIso` class. -/
@[simp, grind =]
theorem mk_trans_conj (e : G₁ ≃* G₂) (g₂ : G₂) :
    mk (e.trans (MulAut.conj g₂)) = mk e :=
  mk_eq_mk_iff.mpr ⟨g₂⁻¹, fun x ↦ by simp [MulAut.conj_apply, mul_assoc]⟩

/-- Pre-composing `e : G₁ ≃* G₂` with `MulAut.conj g₁` preserves its `OuterIso` class. -/
@[simp, grind =]
theorem mk_conj_trans (g₁ : G₁) (e : G₁ ≃* G₂) :
    mk ((MulAut.conj g₁).trans e) = mk e :=
  mk_eq_mk_iff.mpr ⟨(e g₁)⁻¹, fun x ↦ by simp [MulAut.conj_apply, mul_assoc]⟩

variable (G₁) in
/-- Identity outer isomorphism class on `G₁`. -/
def refl : OuterIso G₁ G₁ :=
  mk (MulEquiv.refl G₁)

variable (G₁) in
/-- Definitional formula for `MulEquiv.OuterIso.refl`. -/
theorem refl_def : refl G₁ = mk (MulEquiv.refl G₁) := rfl

/-- Composition of outer isomorphism classes induced by `MulEquiv.trans`. -/
def trans : OuterIso G₁ G₂ → OuterIso G₂ G₃ → OuterIso G₁ G₃ :=
  Quotient.lift₂ (fun e₁ e₂ ↦ mk (e₁.trans e₂)) fun _ e₂ _ _ h₁ h₂ ↦ by
    rcases h₁ with ⟨g₂, hg₂⟩; rcases h₂ with ⟨g₃, hg₃⟩
    exact mk_eq_mk_iff.mpr ⟨g₃ * e₂ g₂, fun x ↦ by
      simp only [MulEquiv.trans_apply, hg₃, hg₂, map_mul, map_inv]; group⟩

/-- Inversion of outer isomorphism classes induced by `MulEquiv.symm`. -/
def symm : OuterIso G₁ G₂ → OuterIso G₂ G₁ :=
  Quotient.lift (fun e ↦ mk e.symm) fun e₁ e₂ h ↦ by
    rcases h with ⟨g₂, hg₂⟩
    exact mk_eq_mk_iff.mpr ⟨(e₁.symm g₂)⁻¹, fun y ↦ by
      apply e₂.injective
      rw [MulEquiv.apply_symm_apply, hg₂, mul_assoc]
      have h₁ : e₁ ((e₁.symm g₂)⁻¹ * e₁.symm y * (e₁.symm g₂)⁻¹⁻¹) = g₂⁻¹ * y * g₂ := by
        simp [map_mul, map_inv]
      rw [h₁]; group⟩

/-- Composition of outer isomorphism classes on explicit representatives. -/
@[simp, grind =]
theorem mk_trans_mk (e₁ : G₁ ≃* G₂) (e₂ : G₂ ≃* G₃) :
    (mk e₁).trans (mk e₂) = mk (e₁.trans e₂) := rfl

/-- Inversion of an outer isomorphism class on an explicit representative. -/
@[simp, grind =]
theorem symm_mk (e : G₁ ≃* G₂) : (mk e).symm = mk e.symm := rfl

/-- Left identity law for `MulEquiv.OuterIso.trans`. -/
@[simp]
theorem refl_trans (α : OuterIso G₁ G₂) : (refl G₁).trans α = α := by
  rcases mk_surjective α with ⟨_, rfl⟩; rfl

/-- Right identity law for `MulEquiv.OuterIso.trans`. -/
@[simp]
theorem trans_refl (α : OuterIso G₁ G₂) : α.trans (refl G₂) = α := by
  rcases mk_surjective α with ⟨_, rfl⟩; rfl

/-- Associativity of `MulEquiv.OuterIso.trans`. -/
theorem trans_assoc (α : OuterIso G₁ G₂) (β : OuterIso G₂ G₃) (γ : OuterIso G₃ G₄) :
    (α.trans β).trans γ = α.trans (β.trans γ) := by
  rcases mk_surjective α with ⟨_, rfl⟩
  rcases mk_surjective β with ⟨_, rfl⟩
  rcases mk_surjective γ with ⟨_, rfl⟩; rfl

/-- Composing `α.symm` with `α` yields `MulEquiv.OuterIso.refl G₂`. -/
@[simp]
theorem symm_trans_self (α : OuterIso G₁ G₂) : α.symm.trans α = refl G₂ := by
  rcases mk_surjective α with ⟨e, rfl⟩; exact congrArg mk e.symm_trans_self

/-- Composing `α` with `α.symm` yields `MulEquiv.OuterIso.refl G₁`. -/
@[simp]
theorem self_trans_symm (α : OuterIso G₁ G₂) : α.trans α.symm = refl G₁ := by
  rcases mk_surjective α with ⟨e, rfl⟩; exact congrArg mk e.self_trans_symm

end Operations

section Torsor

/-- Canonical bijection identifying `MulEquiv.OuterIso G G` with `MulAut.OutAut G`. -/
def selfEquivOutAut (G : Type*) [Group G] : OuterIso G G ≃ MulAut.OutAut G where
  toFun := Quotient.lift (fun φ : MulAut G ↦ MulAut.outAutMk G φ) fun φ₁ φ₂ h ↦
    (outerEquiv_iff_outAutMk_eq φ₁ φ₂).mp h
  invFun := Quotient.lift (fun φ : MulAut G ↦ mk φ) fun _ _ h ↦
    mk_eq_mk_iff.mpr (MulAut.outAutMk_eq_iff.mp (Quotient.sound h))
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv := Quotient.ind fun _ ↦ rfl

/-- Definitional formula for `MulEquiv.OuterIso.selfEquivOutAut`. -/
theorem selfEquivOutAut_def (G : Type*) [Group G] (α : OuterIso G G) :
    selfEquivOutAut G α =
      Quotient.lift (fun φ : MulAut G ↦ MulAut.outAutMk G φ)
        (fun φ₁ φ₂ h ↦ (outerEquiv_iff_outAutMk_eq φ₁ φ₂).mp h) α := rfl

/-- `MulEquiv.OuterIso.selfEquivOutAut G` maps `mk φ` to `MulAut.outAutMk G φ`. -/
@[simp]
theorem selfEquivOutAut_mk {G : Type*} [Group G] (φ : MulAut G) :
    selfEquivOutAut G (mk φ) = MulAut.outAutMk G φ := rfl

/-- `(MulEquiv.OuterIso.selfEquivOutAut G).symm` maps `QuotientGroup.mk φ` to `mk φ`. -/
@[simp]
theorem selfEquivOutAut_symm_mk {G : Type*} [Group G] (φ : MulAut G) :
    (selfEquivOutAut G).symm (QuotientGroup.mk φ) = mk φ := rfl

variable {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]

/-- Precomposition action of `(MulAut.OutAut G₁)ᵐᵒᵖ` on `MulEquiv.OuterIso G₁ G₂`. -/
instance instMulActionMulOppositeOutAut :
    MulAction (MulAut.OutAut G₁)ᵐᵒᵖ (OuterIso G₁ G₂) where
  smul ψ α := ((selfEquivOutAut G₁).symm (MulOpposite.unop ψ)).trans α
  one_smul α := refl_trans α
  mul_smul ψ₁ ψ₂ α := by
    rcases QuotientGroup.mk_surjective (MulOpposite.unop ψ₁) with ⟨φ₁, hφ₁⟩
    rcases QuotientGroup.mk_surjective (MulOpposite.unop ψ₂) with ⟨φ₂, hφ₂⟩
    rcases mk_surjective α with ⟨e, rfl⟩
    change ((selfEquivOutAut G₁).symm (MulOpposite.unop ψ₂ * MulOpposite.unop ψ₁)).trans (mk e) =
      ((selfEquivOutAut G₁).symm _).trans (((selfEquivOutAut G₁).symm _).trans (mk e))
    rw [← hφ₁, ← hφ₂, ← QuotientGroup.mk_mul, selfEquivOutAut_symm_mk, selfEquivOutAut_symm_mk,
      selfEquivOutAut_symm_mk, mk_trans_mk, mk_trans_mk, mk_trans_mk]; rfl

/-- Definitional formula for `(MulAut.OutAut G₁)ᵐᵒᵖ` scalar multiplication on `OuterIso G₁ G₂`. -/
theorem smul_def (ψ : (MulAut.OutAut G₁)ᵐᵒᵖ) (α : OuterIso G₁ G₂) :
    ψ • α = ((selfEquivOutAut G₁).symm (MulOpposite.unop ψ)).trans α := rfl

/-- Explicit precomposition formula `MulOpposite.op [φ] • [e] = [φ.trans e]`. -/
@[simp, grind =]
theorem op_mk_smul_mk (φ : MulAut G₁) (e : G₁ ≃* G₂) :
    MulOpposite.op (QuotientGroup.mk φ : MulAut.OutAut G₁) • mk e = mk (φ.trans e) := rfl

/-- Post-composition `MulEquiv.OuterIso.trans` is `(MulAut.OutAut G₁)ᵐᵒᵖ`-equivariant. -/
theorem smul_trans (ψ : (MulAut.OutAut G₁)ᵐᵒᵖ) (α : OuterIso G₁ G₂) (β : OuterIso G₂ G₃) :
    (ψ • α).trans β = ψ • (α.trans β) :=
  trans_assoc _ _ _

/-- Free and transitive right torsor property of `(MulAut.OutAut G₁)ᵐᵒᵖ` on `OuterIso G₁ G₂`. -/
theorem existsUnique_smul_eq (α₀ α : OuterIso G₁ G₂) :
    ∃! ψ : (MulAut.OutAut G₁)ᵐᵒᵖ, ψ • α₀ = α := by
  refine ⟨MulOpposite.op (selfEquivOutAut G₁ (α.trans α₀.symm)), ?_, fun ψ hψ ↦ ?_⟩
  · change ((selfEquivOutAut G₁).symm (selfEquivOutAut G₁ (α.trans α₀.symm))).trans α₀ = α
    rw [Equiv.symm_apply_apply, trans_assoc, symm_trans_self, trans_refl]
  · apply MulOpposite.unop_injective
    apply (selfEquivOutAut G₁).symm.injective
    rw [MulOpposite.unop_op, Equiv.symm_apply_apply]
    have h₁ := congrArg (fun β ↦ β.trans α₀.symm) hψ
    rwa [smul_def, trans_assoc, self_trans_symm, trans_refl] at h₁

end Torsor

end OuterIso

end MulEquiv

namespace CategoryTheory.Groupoid

/-- Groupoid path conjugation `End x ≃* End y` sending `γ` to `p⁻¹ ≫ γ ≫ p` along `p : x ⟶ y`. -/
def pathConjMulEquiv {C : Type*} [Groupoid C] {x y : C} (p : x ⟶ y) :
    End x ≃* End y where
  toFun γ := .of (Groupoid.inv p ≫ γ.asHom ≫ p)
  invFun δ := .of (p ≫ δ.asHom ≫ Groupoid.inv p)
  left_inv γ := by ext; simp
  right_inv δ := by ext; simp
  map_mul' γ₁ γ₂ := by
    ext; simp only [End.mul_asHom, Category.assoc]; congr 2
    rw [← Category.assoc p (Groupoid.inv p), Groupoid.comp_inv, Category.id_comp]

/-- Definitional formula for `CategoryTheory.Groupoid.pathConjMulEquiv`. -/
theorem pathConjMulEquiv_def {C : Type*} [Groupoid C] {x y : C} (p : x ⟶ y) :
    ⇑(pathConjMulEquiv p) = fun γ : End x ↦ .of (Groupoid.inv p ≫ γ.asHom ≫ p) := rfl

/-- Underlying morphism of `pathConjMulEquiv p γ`. -/
@[simp, grind =]
theorem pathConjMulEquiv_apply_asHom {C : Type*} [Groupoid C] {x y : C} (p : x ⟶ y) (γ : End x) :
    (pathConjMulEquiv p γ).asHom = Groupoid.inv p ≫ γ.asHom ≫ p := rfl

/-- Underlying morphism of `(pathConjMulEquiv p).symm δ`. -/
@[simp, grind =]
theorem pathConjMulEquiv_symm_apply_asHom {C : Type*} [Groupoid C] {x y : C}
    (p : x ⟶ y) (δ : End y) :
    ((pathConjMulEquiv p).symm δ).asHom = p ≫ δ.asHom ≫ Groupoid.inv p := rfl

/-- Path conjugation along `𝟙 x` is `MulEquiv.refl (End x)`. -/
@[simp]
theorem pathConjMulEquiv_id {C : Type*} [Groupoid C] (x : C) :
    pathConjMulEquiv (𝟙 x) = MulEquiv.refl (End x) := by ext; simp

/-- Path conjugation respects categorical composition `p ≫ q`. -/
theorem pathConjMulEquiv_comp {C : Type*} [Groupoid C] {x y z : C} (p : x ⟶ y) (q : y ⟶ z) :
    pathConjMulEquiv (p ≫ q) = (pathConjMulEquiv p).trans (pathConjMulEquiv q) := by ext; simp

/-- Path conjugation along `CategoryTheory.inv p` is `(pathConjMulEquiv p).symm`. -/
@[simp]
theorem pathConjMulEquiv_inv {C : Type*} [Groupoid C] {x y : C} (p : x ⟶ y) :
    pathConjMulEquiv (CategoryTheory.inv p) = (pathConjMulEquiv p).symm := by
  rw [← Groupoid.inv_eq_inv]; ext; simp

/-- Independence of `OuterIso.mk (pathConjMulEquiv p)` from the choice of `p : x ⟶ y`. -/
theorem outerIso_pathConjMulEquiv_eq {C : Type*} [Groupoid C] {x y : C} (p q : x ⟶ y) :
    MulEquiv.OuterIso.mk (pathConjMulEquiv p) = MulEquiv.OuterIso.mk (pathConjMulEquiv q) := by
  rw [MulEquiv.OuterIso.mk_eq_mk_iff]; refine ⟨.of (Groupoid.inv p ≫ q), fun γ ↦ ?_⟩
  have hinv : (.of (Groupoid.inv p ≫ q) : End y)⁻¹ = .of (Groupoid.inv q ≫ p) := by
    apply inv_eq_of_mul_eq_one_right; ext; simp
  ext; rw [End.mul_asHom, End.mul_asHom, hinv, pathConjMulEquiv_apply_asHom,
    pathConjMulEquiv_apply_asHom]; simp

end CategoryTheory.Groupoid

/-! ### 4. Peripheral family-preserving automorphisms and mapping class subgroups -/

namespace MulAut

section FamilyPreserving

/-- An automorphism `Φ : MulAut G` preserves a family `ℬ` of subgroups of `G` up to conjugacy if
every `B ∈ ℬ` has both `B.map Φ.toMonoidHom` and `B.map Φ.symm.toMonoidHom` conjugate in `G` to
members of `ℬ`. -/
def PreservesFamilyUpToConj {G : Type*} [Group G] (ℬ : Set (Subgroup G)) (Φ : MulAut G) : Prop :=
  (∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G, (B.map Φ.toMonoidHom).map (MulAut.conj g).toMonoidHom = B') ∧
    (∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G, (B.map Φ.symm.toMonoidHom).map (MulAut.conj g).toMonoidHom = B')

/-- Unfolding characterization of `MulAut.PreservesFamilyUpToConj`. -/
@[simp, grind =]
theorem preservesFamilyUpToConj_iff {G : Type*} [Group G]
    (ℬ : Set (Subgroup G)) (Φ : MulAut G) :
    PreservesFamilyUpToConj ℬ Φ ↔
      (∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G, (B.map Φ.toMonoidHom).map (MulAut.conj g).toMonoidHom = B') ∧
        (∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G,
          (B.map Φ.symm.toMonoidHom).map (MulAut.conj g).toMonoidHom = B') := Iff.rfl

/-- Characterization of `MulAut.PreservesFamilyUpToConj` via `ConjAct G` orbits on `Subgroup G`
using `TauCeti.mem_orbit_conjAct_iff`. -/
theorem preservesFamilyUpToConj_iff_orbit {G : Type*} [Group G]
    (ℬ : Set (Subgroup G)) (Φ : MulAut G) :
    PreservesFamilyUpToConj ℬ Φ ↔
      (∀ B ∈ ℬ, ∃ B' ∈ ℬ, B' ∈ MulAction.orbit (ConjAct G) (B.map Φ.toMonoidHom)) ∧
        (∀ B ∈ ℬ, ∃ B' ∈ ℬ, B' ∈ MulAction.orbit (ConjAct G) (B.map Φ.symm.toMonoidHom)) := by
  simp only [preservesFamilyUpToConj_iff, TauCeti.mem_orbit_conjAct_iff,
    MulEquiv.toMonoidHom_eq_coe]

/-- `MulAut.PreservesFamilyUpToConj ℬ` is closed under multiplication in `MulAut G`. -/
theorem PreservesFamilyUpToConj.mul {G : Type*} [Group G] {ℬ : Set (Subgroup G)} {Φ Ψ : MulAut G}
    (hΦ : PreservesFamilyUpToConj ℬ Φ) (hΨ : PreservesFamilyUpToConj ℬ Ψ) :
    PreservesFamilyUpToConj ℬ (Φ * Ψ) := by
  have step : ∀ {α β : MulAut G},
      (∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G, (B.map α.toMonoidHom).map (MulAut.conj g).toMonoidHom = B') →
      (∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G, (B.map β.toMonoidHom).map (MulAut.conj g).toMonoidHom = B') →
      ∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G,
        (B.map (α * β).toMonoidHom).map (MulAut.conj g).toMonoidHom = B' :=
    fun {α β} hα hβ B hB ↦ by
      rcases hβ B hB with ⟨B₁, hB₁, g₁, hg₁⟩; rcases hα B₁ hB₁ with ⟨B₂, hB₂, g₂, hg₂⟩
      refine ⟨B₂, hB₂, g₂ * α g₁, ?_⟩
      have hm : (B.map (α * β).toMonoidHom).map (MulAut.conj (g₂ * α g₁)).toMonoidHom =
          (((B.map β.toMonoidHom).map (MulAut.conj g₁).toMonoidHom).map α.toMonoidHom).map
            (MulAut.conj g₂).toMonoidHom := by
        ext; simp [Subgroup.map_map, MulAut.conj_apply, mul_assoc]
      rw [hm, hg₁, hg₂]
  have hsymm : (Φ * Ψ).symm = Ψ.symm * Φ.symm := mul_inv_rev Φ Ψ
  exact ⟨step hΦ.1 hΨ.1, hsymm ▸ step hΨ.2 hΦ.2⟩

/-- Subgroup of `MulAut G` preserving a subgroup family `ℬ` up to conjugacy in `G`. -/
def familyPreservingSubgroup {G : Type*} [Group G] (ℬ : Set (Subgroup G)) :
    Subgroup (MulAut G) where
  carrier := {Φ : MulAut G | PreservesFamilyUpToConj ℬ Φ}
  one_mem' := ⟨fun B hB ↦ ⟨B, hB, 1, by ext; simp⟩,
    fun B hB ↦ ⟨B, hB, 1, by change (B.map (1 : MulAut G).toMonoidHom).map _ = B; ext; simp⟩⟩
  mul_mem' hΦ hΨ := hΦ.mul hΨ
  inv_mem' hΦ := ⟨hΦ.2, hΦ.1⟩

/-- Membership characterization for `MulAut.familyPreservingSubgroup`. -/
@[simp, grind =]
theorem mem_familyPreservingSubgroup_iff {G : Type*} [Group G] {ℬ : Set (Subgroup G)}
    {Φ : MulAut G} :
    Φ ∈ familyPreservingSubgroup ℬ ↔ PreservesFamilyUpToConj ℬ Φ := Iff.rfl

/-- Every inner automorphism preserves every subgroup family `ℬ` up to conjugacy. -/
theorem innerAut_le_familyPreservingSubgroup {G : Type*} [Group G] (ℬ : Set (Subgroup G)) :
    MulAut.innerAut G ≤ familyPreservingSubgroup ℬ := by
  rintro _ ⟨g, rfl⟩
  refine ⟨fun B hB ↦ ⟨B, hB, g⁻¹, ?_⟩, fun B hB ↦ ⟨B, hB, g, ?_⟩⟩ <;>
    (ext x; simp [Subgroup.map_map, MulAut.conj_apply, mul_assoc])

end FamilyPreserving

namespace OutAut

/-- Outer mapping class subgroup of `MulAut.OutAut G` preserving `ℬ` up to conjugacy. -/
def familyPreservingSubgroup {G : Type*} [Group G] (ℬ : Set (Subgroup G)) :
    Subgroup (MulAut.OutAut G) :=
  (MulAut.familyPreservingSubgroup ℬ).map (MulAut.outAutMk G)

/-- Definitional formula for `MulAut.OutAut.familyPreservingSubgroup`. -/
theorem familyPreservingSubgroup_def {G : Type*} [Group G] (ℬ : Set (Subgroup G)) :
    familyPreservingSubgroup ℬ = (MulAut.familyPreservingSubgroup ℬ).map (MulAut.outAutMk G) := rfl

/-- `[Φ]` belongs to `OutAut.familyPreservingSubgroup ℬ` iff `Φ` preserves `ℬ` up to conjugacy. -/
@[simp, grind =]
theorem mk_mem_familyPreservingSubgroup_iff {G : Type*} [Group G]
    (ℬ : Set (Subgroup G)) (Φ : MulAut G) :
    (QuotientGroup.mk Φ : MulAut.OutAut G) ∈ familyPreservingSubgroup ℬ ↔
      MulAut.PreservesFamilyUpToConj ℬ Φ := by
  refine ⟨?_, fun hΦ ↦ ⟨Φ, hΦ, rfl⟩⟩
  rintro ⟨Ψ, hΨ, heq⟩
  have hmem := MulAut.innerAut_le_familyPreservingSubgroup ℬ (QuotientGroup.eq.mp heq)
  have hprod := (MulAut.familyPreservingSubgroup ℬ).mul_mem hΨ hmem
  rwa [mul_inv_cancel_left, MulAut.mem_familyPreservingSubgroup_iff] at hprod

/-- `outAutMk G Φ ∈ OutAut.familyPreservingSubgroup ℬ` iff `Φ` preserves `ℬ` up to conjugacy. -/
@[grind =]
theorem outAutMk_mem_familyPreservingSubgroup_iff {G : Type*} [Group G]
    (ℬ : Set (Subgroup G)) (Φ : MulAut G) :
    MulAut.outAutMk G Φ ∈ familyPreservingSubgroup ℬ ↔
      MulAut.PreservesFamilyUpToConj ℬ Φ :=
  mk_mem_familyPreservingSubgroup_iff ℬ Φ

end OutAut

end MulAut

private lemma exists_map_conj_map_eq_iff {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (H₁ H₂ : Subgroup G) :
    (∃ g' : G', (H₁.map e.toMonoidHom).map (MulAut.conj g').toMonoidHom = H₂.map e.toMonoidHom) ↔
      ∃ g : G, H₁.map (MulAut.conj g).toMonoidHom = H₂ := by
  have key := Subgroup.exists_map_conj_comap_eq_iff e.symm H₁ H₂
  rw [Subgroup.comap_equiv_eq_map_symm, Subgroup.comap_equiv_eq_map_symm, MulEquiv.symm_symm] at key
  simpa only [MulEquiv.toMonoidHom_eq_coe] using key

namespace MulEquiv

/-- Transporting `ℬ` and `Φ` along `e : G ≃* G'` preserves `MulAut.PreservesFamilyUpToConj`. -/
theorem preservesFamilyUpToConj_iff {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (ℬ : Set (Subgroup G)) (Φ : MulAut G) :
    MulAut.PreservesFamilyUpToConj ((Subgroup.map e.toMonoidHom) '' ℬ) (e.symm.trans (Φ.trans e)) ↔
      MulAut.PreservesFamilyUpToConj ℬ Φ := by
  have half (Ψ : MulAut G) :
      (∀ C ∈ (Subgroup.map e.toMonoidHom) '' ℬ, ∃ C' ∈ (Subgroup.map e.toMonoidHom) '' ℬ,
        ∃ g', (C.map (e.symm.trans (Ψ.trans e)).toMonoidHom).map (MulAut.conj g').toMonoidHom =
          C') ↔
      ∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g, (B.map Ψ.toMonoidHom).map (MulAut.conj g).toMonoidHom = B' := by
    have hm (B : Subgroup G) : (B.map e.toMonoidHom).map (e.symm.trans (Ψ.trans e)).toMonoidHom =
        (B.map Ψ.toMonoidHom).map e.toMonoidHom := by ext; simp [Subgroup.map_map]
    refine ⟨fun h B hB ↦ ?_, by
      rintro h _ ⟨B, hB, rfl⟩; rcases h B hB with ⟨B', hB', hc⟩
      exact ⟨_, ⟨B', hB', rfl⟩, by rwa [hm B, exists_map_conj_map_eq_iff]⟩⟩
    rcases h _ ⟨B, hB, rfl⟩ with ⟨_, ⟨B', hB', rfl⟩, hc⟩
    exact ⟨B', hB', (exists_map_conj_map_eq_iff e _ _).mp (hm B ▸ hc)⟩
  exact and_congr (half Φ) (half Φ.symm)

end MulEquiv

namespace MulAut

section ProductFactorSwapWitnesses

/-- Isomorphism `e : G ≃* G'` restricts via `OutAut.congr e` to an isomorphism between the outer
mapping class subgroups preserving `ℬ` and `(Subgroup.map (e : G →* G')) '' ℬ`. -/
def OutAut.familyPreservingSubgroupCongr {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (ℬ : Set (Subgroup G)) :
    OutAut.familyPreservingSubgroup ℬ ≃*
      OutAut.familyPreservingSubgroup ((Subgroup.map (e : G →* G')) '' ℬ) where
  toFun x := ⟨OutAut.congr e x.val, by
    rcases QuotientGroup.mk_surjective x.val with ⟨Φ, hΦ⟩
    have hx := x.property; rw [← hΦ, OutAut.mk_mem_familyPreservingSubgroup_iff] at hx
    rw [← hΦ, OutAut.congr_mk, OutAut.mk_mem_familyPreservingSubgroup_iff]
    exact (e.preservesFamilyUpToConj_iff ℬ Φ).mpr hx⟩
  invFun y := ⟨OutAut.congr e.symm y.val, by
    rcases QuotientGroup.mk_surjective y.val with ⟨Ψ, hΨ⟩
    have hy := y.property; rw [← hΨ, OutAut.mk_mem_familyPreservingSubgroup_iff] at hy
    rw [← hΨ, OutAut.congr_mk, OutAut.mk_mem_familyPreservingSubgroup_iff]
    have htr : e.symm.trans ((MulAut.congr e.symm Ψ).trans e) = Ψ := by
      ext z; simp [MulAut.congr_apply]
    exact (e.preservesFamilyUpToConj_iff ℬ (MulAut.congr e.symm Ψ)).mp (htr.symm ▸ hy)⟩
  left_inv x := Subtype.ext <| by
    change OutAut.congr e.symm (OutAut.congr e x.val) = x.val
    rw [← OutAut.congr_symm]; exact (OutAut.congr e).symm_apply_apply x.val
  right_inv y := Subtype.ext <| by
    change OutAut.congr e (OutAut.congr e.symm y.val) = y.val
    rw [← OutAut.congr_symm]; exact (OutAut.congr e).apply_symm_apply y.val
  map_mul' x₁ x₂ := Subtype.ext (map_mul (OutAut.congr e) x₁.val x₂.val)

/-- Evaluating `MulAut.OutAut.familyPreservingSubgroupCongr` coerces via `OutAut.congr e`. -/
@[simp, grind =]
theorem OutAut.coe_familyPreservingSubgroupCongr_apply {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (ℬ : Set (Subgroup G)) (x : OutAut.familyPreservingSubgroup ℬ) :
    (OutAut.familyPreservingSubgroupCongr e ℬ x : MulAut.OutAut G') = OutAut.congr e x.val := rfl

/-- In a nontrivial group `G`, the left factor `(MonoidHom.inl G G).range` is nontrivial. -/
theorem inl_range_ne_bot (G : Type*) [Group G] [Nontrivial G] :
    (MonoidHom.inl G G).range ≠ ⊥ := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G); intro hbot
  exact hg (congrArg Prod.fst (Subgroup.mem_bot.mp (hbot ▸ ⟨g, rfl⟩ : (g, (1 : G)) ∈ ⊥)))

/-- In a nontrivial group `G`, the left factor `(MonoidHom.inl G G).range` is proper. -/
theorem inl_range_ne_top (G : Type*) [Group G] [Nontrivial G] :
    (MonoidHom.inl G G).range ≠ ⊤ := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G); intro htop
  rcases (htop ▸ Subgroup.mem_top _ : ((1 : G), g) ∈ (MonoidHom.inl G G).range) with ⟨_, hx⟩
  exact hg (congrArg Prod.snd hx).symm

/-- In a nontrivial group `G`, the right factor `(MonoidHom.inr G G).range` is nontrivial. -/
theorem inr_range_ne_bot (G : Type*) [Group G] [Nontrivial G] :
    (MonoidHom.inr G G).range ≠ ⊥ := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G); intro hbot
  exact hg (congrArg Prod.snd (Subgroup.mem_bot.mp (hbot ▸ ⟨g, rfl⟩ : ((1 : G), g) ∈ ⊥)))

/-- In a nontrivial group `G`, the right factor `(MonoidHom.inr G G).range` is proper. -/
theorem inr_range_ne_top (G : Type*) [Group G] [Nontrivial G] :
    (MonoidHom.inr G G).range ≠ ⊤ := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G); intro htop
  rcases (htop ▸ Subgroup.mem_top _ : (g, (1 : G)) ∈ (MonoidHom.inr G G).range) with ⟨_, hx⟩
  exact hg (congrArg Prod.fst hx).symm

/-- On `A × A` for a nontrivial commutative group `A`, `MulEquiv.prodComm` is not inner. -/
theorem prodComm_notMem_innerAut (A : Type*) [CommGroup A] [Nontrivial A] :
    (MulEquiv.prodComm : MulAut (A × A)) ∉ MulAut.innerAut (A × A) := by
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  rw [MulAut.mem_innerAut_iff]; rintro ⟨g, hg⟩
  have heval := congrArg (fun φ : MulAut (A × A) ↦ (φ (a, 1)).1) hg
  have hlhs : ((MulAut.conj g) (a, (1 : A))).1 = a := mul_inv_cancel_comm g.1 a
  exact ha (hlhs ▸ heval)

/-- On `G × G`, `MulEquiv.prodComm` preserves `{(MonoidHom.inl G G).range,
(MonoidHom.inr G G).range}` up to conjugacy. -/
theorem preservesFamilyUpToConj_pair_prodComm (G : Type*) [Group G] :
    PreservesFamilyUpToConj
      {(MonoidHom.inl G G).range, (MonoidHom.inr G G).range}
      (MulEquiv.prodComm : MulAut (G × G)) := by
  have hinl : (MonoidHom.inl G G).range.map (MulEquiv.prodComm : MulAut (G × G)).toMonoidHom =
      (MonoidHom.inr G G).range := by ext ⟨x, y⟩; simp [and_comm, eq_comm]
  have hinr : (MonoidHom.inr G G).range.map (MulEquiv.prodComm : MulAut (G × G)).toMonoidHom =
      (MonoidHom.inl G G).range := by ext ⟨x, y⟩; simp [and_comm, eq_comm]
  have hsymm : (MulEquiv.prodComm : MulAut (G × G)).symm = MulEquiv.prodComm := rfl
  have half : ∀ B ∈ ({(MonoidHom.inl G G).range, (MonoidHom.inr G G).range} :
      Set (Subgroup (G × G))),
      ∃ B' ∈ ({(MonoidHom.inl G G).range, (MonoidHom.inr G G).range} : Set (Subgroup (G × G))),
        ∃ g : G × G,
          (B.map (MulEquiv.prodComm : MulAut (G × G)).toMonoidHom).map
            (MulAut.conj g).toMonoidHom = B' := by
    rintro B (rfl | rfl)
    · exact ⟨(MonoidHom.inr G G).range, Or.inr rfl, 1, by rw [hinl]; ext; simp⟩
    · exact ⟨(MonoidHom.inl G G).range, Or.inl rfl, 1, by rw [hinr]; ext; simp⟩
  rw [preservesFamilyUpToConj_iff, hsymm]; exact ⟨half, half⟩

/-- On `A × A` for a nontrivial commutative group `A`, `outAutMk (A × A) MulEquiv.prodComm ≠ 1`. -/
theorem outAutMk_prodComm_ne_one (A : Type*) [CommGroup A] [Nontrivial A] :
    outAutMk (A × A) (MulEquiv.prodComm : MulAut (A × A)) ≠ 1 :=
  fun h ↦ prodComm_notMem_innerAut A ((QuotientGroup.eq_one_iff _).mp h)

/-- On `A × A` for a nontrivial commutative group `A`, the outer mapping class subgroup preserving
`{(MonoidHom.inl A A).range, (MonoidHom.inr A A).range}` is nontrivial. -/
theorem OutAut.nontrivial_familyPreservingSubgroup_pair (A : Type*) [CommGroup A] [Nontrivial A] :
    Nontrivial
      (OutAut.familyPreservingSubgroup {(MonoidHom.inl A A).range, (MonoidHom.inr A A).range}) :=
  ⟨⟨⟨outAutMk (A × A) (MulEquiv.prodComm : MulAut (A × A)),
    (OutAut.outAutMk_mem_familyPreservingSubgroup_iff _ _).mpr
      (preservesFamilyUpToConj_pair_prodComm A)⟩, 1,
    fun h ↦ outAutMk_prodComm_ne_one A (congrArg Subtype.val h)⟩⟩

/-- On `A × A` for a nontrivial commutative group `A`, `MulEquiv.prodComm` does not preserve the
singleton family `{(MonoidHom.inl A A).range}` up to conjugacy. -/
theorem not_preservesFamilyUpToConj_singleton_inl_prodComm
    (A : Type*) [CommGroup A] [Nontrivial A] :
    ¬ PreservesFamilyUpToConj
      {(MonoidHom.inl A A).range}
      (MulEquiv.prodComm : MulAut (A × A)) := by
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  rw [preservesFamilyUpToConj_iff]; rintro ⟨h, -⟩
  rcases h (MonoidHom.inl A A).range rfl with ⟨B', hB', g, hg⟩
  rw [Set.mem_singleton_iff] at hB'; subst hB'
  have hmem : ((1 : A), a) ∈
      ((MonoidHom.inl A A).range.map (MulEquiv.prodComm : MulAut (A × A)).toMonoidHom).map
        (MulAut.conj g).toMonoidHom :=
    ⟨(1, a), ⟨(a, 1), ⟨a, rfl⟩, rfl⟩, by simp [mul_inv_cancel_comm]⟩
  rw [hg] at hmem; rcases hmem with ⟨_, hx⟩
  exact ha (congrArg Prod.snd hx).symm

/-- Positive non-vacuity witness on `Multiplicative ℤ` pairs for `PreservesFamilyUpToConj`. -/
theorem exists_nontrivial_preservesFamilyUpToConj :
    ∃ (ℬ : Set (Subgroup (Multiplicative ℤ × Multiplicative ℤ)))
      (Φ : MulAut (Multiplicative ℤ × Multiplicative ℤ)),
      ℬ.Nonempty ∧ (∀ B ∈ ℬ, B ≠ ⊥) ∧ (∀ B ∈ ℬ, B ≠ ⊤) ∧
        Φ ∉ MulAut.innerAut (Multiplicative ℤ × Multiplicative ℤ) ∧
        PreservesFamilyUpToConj ℬ Φ := by
  let A := Multiplicative ℤ
  refine ⟨{(MonoidHom.inl A A).range, (MonoidHom.inr A A).range}, MulEquiv.prodComm,
    ⟨_, Or.inl rfl⟩, ?_, ?_, prodComm_notMem_innerAut A, preservesFamilyUpToConj_pair_prodComm A⟩
  · rintro B (rfl | rfl)
    exacts [inl_range_ne_bot A, inr_range_ne_bot A]
  · rintro B (rfl | rfl)
    exacts [inl_range_ne_top A, inr_range_ne_top A]

/-- Negative non-tautology witness on `Multiplicative ℤ` pairs for `PreservesFamilyUpToConj`. -/
theorem exists_nontrivial_not_preservesFamilyUpToConj :
    ∃ (ℬ : Set (Subgroup (Multiplicative ℤ × Multiplicative ℤ)))
      (Φ : MulAut (Multiplicative ℤ × Multiplicative ℤ)),
      ℬ.Nonempty ∧ (∀ B ∈ ℬ, B ≠ ⊥) ∧ (∀ B ∈ ℬ, B ≠ ⊤) ∧
        ¬ PreservesFamilyUpToConj ℬ Φ := by
  let A := Multiplicative ℤ
  refine ⟨{(MonoidHom.inl A A).range}, MulEquiv.prodComm, ⟨_, rfl⟩, ?_, ?_,
    not_preservesFamilyUpToConj_singleton_inl_prodComm A⟩
  · rintro B rfl; exact inl_range_ne_bot A
  · rintro B rfl; exact inl_range_ne_top A

end ProductFactorSwapWitnesses

end MulAut
