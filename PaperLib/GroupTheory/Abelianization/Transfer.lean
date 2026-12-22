module

public import Mathlib.GroupTheory.Focal
public import TauCeti.GroupTheory.Abelianization.Basic
public import TauCeti.GroupTheory.Abelianization.Conjugation
public import TauCeti.GroupTheory.Abelianization.Transfer
public import TauCeti.GroupTheory.Perm.FinThree.Basic
public import TauCeti.GroupTheory.Transfer.Basic

import Mathlib.GroupTheory.Abelianization.Finite

/-!
# The Abelianized Transfer (Verlagerung) and Coprime-Index Splitting

For a subgroup `H ≤ G` of finite index, `Group.Abelianization.transfer H : Group.Abelianization G
→* Group.Abelianization H` (from `TauCeti.GroupTheory.Abelianization.Transfer`) is the classical
*Verlagerung* (abelianized transfer).

This module develops additional functoriality, orbit-product and central-power evaluations, and
invertible-index direct-product splittings of `Group.Abelianization.transfer`:

## Main declarations

- `Abelianization.transfer_comp_of`: precomposing `Group.Abelianization.transfer H` with
  `Group.Abelianization.of`.
- `Abelianization.map_top_subtype_comp_transfer`, `Abelianization.transfer_comp_map_top_subtype`,
  `Abelianization.topSubtypeMulEquiv`, `Abelianization.map_equivMapOfInjective_comp_transfer`,
  `Abelianization.transfer_map_of_mulEquiv`: self-transfer on `⊤` and compatibility with ambient
  group isomorphisms `e : G ≃* G'`.
- `Abelianization.transfer_of_coe_eq_prod_smul`,
  `Abelianization.transfer_map_subtype_eq_pow_of_fixed`,
  `Abelianization.pow_index_mem_of_mem_center`, `Abelianization.transfer_of_mem_center`,
  `Abelianization.transfer_of_coe_of_mem_center`,
  `Abelianization.transfer_map_subtype_of_le_center`,
  `Abelianization.transfer_map_subtype_of_focalSubgroup_eq_commutator`,
  `Abelianization.transfer_comp_map_subtype_of_comm`,
  `Abelianization.map_subtype_comp_transfer_of_comm`: quotient-conjugation orbit-product formula
  for normal finite-index subgroups, central-element and focal-triviality power formulas, and
  both `[G : H]`-th power compositions for commutative groups.
- `Abelianization.transferRetraction`, `Abelianization.transferRetraction_comp_map_subtype`,
  `Abelianization.map_subtype_injective_of_bijective_pow`,
  `Abelianization.transfer_surjective_of_bijective_pow`,
  `Abelianization.inf_commutator_eq_of_bijective_pow`,
  `Abelianization.transferSplittingMulEquiv`,
  `Abelianization.transferSplittingMulEquivOfLeCenter`,
  `Abelianization.transferSplittingMulEquivOfCoprime`: normalized transfer retraction, injectivity
  of `Hᵃᵇ →* Gᵃᵇ`, commutator intersection `H ⊓ [G, G] = [H, H]`, and canonical direct-product
  splitting `Gᵃᵇ ≃* Hᵃᵇ × ker(V_{G, H})` when multiplication by `[G : H]` is bijective on `Hᵃᵇ`.
- `Abelianization.transfer_alternatingGroup_fin_three_eq_one`,
  `Abelianization.not_surjective_transfer_alternatingGroup_fin_three`,
  `Abelianization.bijective_transfer_stabilizer_perm_fin_three`,
  `Abelianization.transferStabilizerPermFinThreeMulEquiv`,
  `Abelianization.inf_commutator_stabilizer_perm_fin_three`: non-degenerate sharp witnesses in
  `Equiv.Perm (Fin 3)` contrasting `alternatingGroup (Fin 3)` (index `2`, order `3`, trivial
  transfer) against point stabilizers `MulAction.stabilizer (Equiv.Perm (Fin 3)) a` (index `3`,
  order `2`, bijective transfer isomorphism).
-/

@[expose] public section

open scoped commutatorElement

namespace Abelianization

open Group.Abelianization (transfer transfer_of)

/-! ### 1. Basic Composition Identity -/

section Defs

variable {G : Type*} [Group G] (H : Subgroup G)

/-- Precomposing `Group.Abelianization.transfer H` with `Group.Abelianization.of` yields
`(of : H →* Abelianization H).transfer`. -/
@[simp]
theorem transfer_comp_of [H.FiniteIndex] :
    (transfer H).comp (Group.Abelianization.of : G →* Group.Abelianization G) =
      (Group.Abelianization.of : H →* Group.Abelianization H).transfer := by
  ext g
  exact transfer_of H g

end Defs

/-! ### 2. Self-Transfer and Isomorphism Invariance -/

section FunctorialityAndTower

variable {G : Type*} [Group G]

variable (G) in
/-- Canonical isomorphism `↥(⊤ : Subgroup G)ᵃᵇ ≃* Gᵃᵇ` induced by `(⊤ : Subgroup G).subtype`. -/
def topSubtypeMulEquiv :
    Group.Abelianization (⊤ : Subgroup G) ≃* Group.Abelianization G :=
  Subgroup.topEquiv.abelianizationCongr

variable (G) in
/-- Definitional unfolding of `Abelianization.topSubtypeMulEquiv`. -/
theorem topSubtypeMulEquiv_def :
    topSubtypeMulEquiv G = Subgroup.topEquiv.abelianizationCongr :=
  rfl

/-- Evaluating `Abelianization.topSubtypeMulEquiv G` on `of x` gives `of (x : G)`. -/
@[simp, grind =]
theorem topSubtypeMulEquiv_of (x : (⊤ : Subgroup G)) :
    topSubtypeMulEquiv G (Group.Abelianization.of x) = Group.Abelianization.of (x : G) :=
  rfl

/-- Evaluating `(Abelianization.topSubtypeMulEquiv G).symm` on `of g` gives
`of ⟨g, Subgroup.mem_top g⟩`. -/
@[simp, grind =]
theorem topSubtypeMulEquiv_symm_of (g : G) :
    (topSubtypeMulEquiv G).symm (Group.Abelianization.of g) = Group.Abelianization.of ⟨g,
      Subgroup.mem_top g⟩ :=
  rfl

/-- On the improper subgroup `⊤ ≤ G`, `Group.Abelianization.transfer ⊤` followed by the inclusion
map `Group.Abelianization.map (⊤ : Subgroup G).subtype` is the identity on
`Group.Abelianization G`. -/
theorem map_top_subtype_comp_transfer :
    (Group.Abelianization.map (⊤ : Subgroup G).subtype).comp (transfer (⊤ : Subgroup G)) =
      MonoidHom.id (Group.Abelianization G) := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  apply Group.Abelianization.hom_ext
  ext g
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
  have h1 :=
    (Group.Abelianization.of : (⊤ : Subgroup G)
      →* Group.Abelianization (⊤ : Subgroup G)).transfer_eq_prod_of_bijective
      (fun _ : Unit ↦ (1 : G))
      ⟨fun a b _ ↦ Subsingleton.elim a b, fun q ↦ ⟨(), Subsingleton.elim _ q⟩⟩
      g id (fun _ ↦ Subsingleton.elim _ _)
  rw [transfer_of, h1]
  simp

/-- On the improper subgroup `⊤ ≤ G`, precomposing `Group.Abelianization.transfer ⊤` with
`Group.Abelianization.map (⊤ : Subgroup G).subtype` is the identity on
`Group.Abelianization (⊤ : Subgroup G)`. -/
@[simp]
theorem transfer_comp_map_top_subtype :
    (transfer (⊤ : Subgroup G)).comp (Group.Abelianization.map (⊤ : Subgroup G).subtype) =
      MonoidHom.id (Group.Abelianization (⊤ : Subgroup G)) := by
  apply Group.Abelianization.hom_ext
  ext ⟨g, _⟩
  apply (topSubtypeMulEquiv G).injective
  change Group.Abelianization.map (⊤ : Subgroup G).subtype (transfer (⊤ : Subgroup G)
    (Group.Abelianization.of g)) = Group.Abelianization.of g
  exact DFunLike.congr_fun map_top_subtype_comp_transfer (Group.Abelianization.of g)

/-- **Ambient isomorphism invariance of the abelianized transfer**: for any group isomorphism
`e : G ≃* G'` and finite-index subgroup `H ≤ G`, `H.map e` has finite index in `G'` and the
abelianized transfer commutes with the induced isomorphisms on `Gᵃᵇ` and `Hᵃᵇ`. -/
theorem map_equivMapOfInjective_comp_transfer (H : Subgroup G) [H.FiniteIndex]
    {G' : Type*} [Group G'] (e : G ≃* G') :
    have := Subgroup.FiniteIndex.map_of_surjective (f := (e : G →* G')) H e.surjective
    (Group.Abelianization.map (H.equivMapOfInjective (e : G →* G')
      e.injective).toMonoidHom).comp (transfer H) =
      (transfer (H.map (e : G →* G'))).comp (Group.Abelianization.map (e : G →* G')) := by
  have := Subgroup.FiniteIndex.map_of_surjective (f := (e : G →* G')) H e.surjective
  apply Group.Abelianization.hom_ext
  ext g
  simp only [MonoidHom.comp_apply, Group.Abelianization.map_of, transfer_of]
  let eH : H ≃* H.map (e : G →* G') := H.equivMapOfInjective (e : G →* G') e.injective
  have heq := MonoidHom.transfer_apply_of_mulEquiv
    ((Group.Abelianization.map eH.toMonoidHom).comp
      (Group.Abelianization.of : H →* Group.Abelianization H)) e rfl
    (Group.Abelianization.of : H.map (e : G →* G') →* Group.Abelianization (H.map (e : G →* G')))
    (fun _ ↦ rfl) g
  rw [MonoidHom.transfer_comp] at heq
  exact heq.symm

/-- Pointwise form of `Abelianization.map_equivMapOfInjective_comp_transfer` for an ambient
isomorphism `e : G ≃* G'` carrying `H` onto `H'`. -/
theorem transfer_map_of_mulEquiv {H : Subgroup G} [H.FiniteIndex] {G' : Type*} [Group G']
    (e : G ≃* G') {H' : Subgroup G'} (he : H.map (e : G →* G') = H') (x : Group.Abelianization G) :
    have : H'.FiniteIndex :=
      he ▸ Subgroup.FiniteIndex.map_of_surjective (f := (e : G →* G')) H e.surjective
    transfer H' (Group.Abelianization.map (e : G →* G') x) =
      Group.Abelianization.map ((H.equivMapOfInjective (e : G →* G') e.injective).trans
        (MulEquiv.subgroupCongr he)).toMonoidHom (transfer H x) := by
  subst he
  have h := (DFunLike.congr_fun (map_equivMapOfInjective_comp_transfer H e) x).symm
  have hcongr : ((H.equivMapOfInjective (e : G →* G') e.injective).trans
      (MulEquiv.subgroupCongr (rfl : H.map (e : G →* G') = H.map (e : G →* G')))).toMonoidHom =
      (H.equivMapOfInjective (e : G →* G') e.injective).toMonoidHom := by
    ext y
    rfl
  rw [hcongr]
  exact h

end FunctorialityAndTower

/-! ### 3. Normal Orbit-Product, Central-Power, and Focal Evaluation Formulas -/

section EvaluationFormulas

variable {G : Type*} [Group G]

/-- **Normal subgroup orbit-product formula**: for a normal finite-index subgroup `N ◁ G`,
evaluating `Abelianization.transfer N` on the class of `n ∈ N` in `Gᵃᵇ` equals the product over
`q ∈ G ⧸ N` of the conjugation action `q • of n` in `Nᵃᵇ`. -/
theorem transfer_of_coe_eq_prod_smul (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    [Fintype (G ⧸ N)] (n : N) :
    transfer N (Group.Abelianization.of (n : G)) = ∏ q : G ⧸ N, q • Group.Abelianization.of n := by
  have h1 := (Group.Abelianization.of : N →* Group.Abelianization N).transfer_eq_prod_of_bijective
    (fun q : G ⧸ N ↦ q.out)
    ⟨fun q₁ q₂ hq ↦ by simpa using hq, fun q ↦ ⟨q, QuotientGroup.out_eq' q⟩⟩
    (n : G) id (fun q ↦ by
      simp [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (n : G)).mpr n.property])
  rw [transfer_of, h1]
  refine Fintype.prod_equiv (Equiv.inv (G ⧸ N)) _
    (fun q : G ⧸ N ↦ q • Group.Abelianization.of n) fun q ↦ ?_
  have hq : (q⁻¹ : G ⧸ N) = QuotientGroup.mk (q.out)⁻¹ := by simp
  rw [Equiv.inv_apply, hq, Group.Abelianization.mk_smul_of]
  congr 1
  ext
  simp [mul_assoc]

/-- If `N ◁ G` has finite index and `x ∈ Nᵃᵇ` is fixed by the conjugation action of `G ⧸ N`, then
`transfer N (map N.subtype x) = x ^ N.index`. -/
theorem transfer_map_subtype_eq_pow_of_fixed (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    {x : Group.Abelianization N} (hx : ∀ q : G ⧸ N, q • x = x) :
    transfer N (Group.Abelianization.map N.subtype x) = x ^ N.index := by
  let _ := N.fintypeQuotientOfFiniteIndex
  obtain ⟨n, rfl⟩ : ∃ n : N, Group.Abelianization.of n = x := QuotientGroup.mk'_surjective _ x
  rw [Group.Abelianization.map_of, Subgroup.coe_subtype, transfer_of_coe_eq_prod_smul]
  simp only [hx, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Subgroup.index]

/-- For any subgroup `H ≤ G` and central element `g ∈ Subgroup.center G`, the `H.index`-th power
`g ^ H.index` belongs to `H`. -/
theorem pow_index_mem_of_mem_center (H : Subgroup G) {g : G} (hg : g ∈ Subgroup.center G) :
    g ^ H.index ∈ H :=
  MonoidHom.transfer_eq_pow_aux g fun k g₀ _ ↦ by
    rw [mul_assoc, ← Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hg k) g₀, inv_mul_cancel_left]

/-- **Central-element power formula**: for any finite-index subgroup `H ≤ G` and central element
`g ∈ Subgroup.center G`, `transfer H (of g) = of ⟨g ^ H.index, ...⟩`. -/
theorem transfer_of_mem_center (H : Subgroup G) [H.FiniteIndex] {g : G}
    (hg : g ∈ Subgroup.center G) :
    transfer H (Group.Abelianization.of g) =
      Group.Abelianization.of ⟨g ^ H.index, pow_index_mem_of_mem_center H hg⟩ := by
  rw [transfer_of]
  exact (Group.Abelianization.of : H →* Group.Abelianization H).transfer_eq_pow g fun k g₀ _ ↦ by
    rw [mul_assoc, ← Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hg k) g₀, inv_mul_cancel_left]

/-- For `h ∈ H` lying in `Subgroup.center G`, `transfer H (of h) = (of h) ^ H.index`. -/
theorem transfer_of_coe_of_mem_center (H : Subgroup G) [H.FiniteIndex] {h : H}
    (hh : (h : G) ∈ Subgroup.center G) :
    transfer H (Group.Abelianization.of (h : G)) = (Group.Abelianization.of h) ^ H.index := by
  rw [transfer_of_mem_center H hh, ← map_pow]
  rfl

/-- If `H ≤ Subgroup.center G` has finite index, then `transfer H (map H.subtype u) = u ^ H.index`
for every `u ∈ Abelianization H`. -/
theorem transfer_map_subtype_of_le_center {H : Subgroup G} [H.FiniteIndex]
    (hH : H ≤ Subgroup.center G) (u : Group.Abelianization H) :
    transfer H (Group.Abelianization.map H.subtype u) = u ^ H.index := by
  obtain ⟨h, rfl⟩ : ∃ h : H, Group.Abelianization.of h = u := QuotientGroup.mk'_surjective _ u
  rw [Group.Abelianization.map_of, Subgroup.coe_subtype]
  exact transfer_of_coe_of_mem_center H (hH h.property)

/-- Whenever `H.focalSubgroup ≤ ⁅H, H⁆` (for instance when `H ⊓ commutator G ≤ ⁅H, H⁆`), the
abelianized transfer acts on `Hᵃᵇ` as the `H.index`-th power map `u ↦ u ^ H.index`. -/
theorem transfer_map_subtype_of_focalSubgroup_eq_commutator {H : Subgroup G} [H.FiniteIndex]
    (hfoc : H.focalSubgroup ≤ ⁅H, H⁆) (u : Group.Abelianization H) :
    transfer H (Group.Abelianization.map H.subtype u) = u ^ H.index := by
  obtain ⟨h, rfl⟩ : ∃ h : H, Group.Abelianization.of h = u := QuotientGroup.mk'_surjective _ u
  rw [Group.Abelianization.map_of, Subgroup.coe_subtype, transfer_of]
  have hfocOf : H.focalSubgroupOf ≤ commutator H := by
    rw [← Subgroup.map_subtype_le_map_subtype, H.map_focalSubgroupOf,
      Subgroup.map_subtype_commutator]
    exact hfoc
  let cF : CommGroup (H ⧸ H.focalSubgroupOf) :=
    { toGroup := inferInstance
      mul_comm := IsMulCommutative.is_comm.comm }
  let q : H ⧸ H.focalSubgroupOf →* Group.Abelianization H :=
    QuotientGroup.lift H.focalSubgroupOf Group.Abelianization.of
      (fun x hx ↦ Group.Abelianization.of_eq_one_iff.mpr (hfocOf hx))
  have hq : q.comp (QuotientGroup.mk' H.focalSubgroupOf) =
      (Group.Abelianization.of : H →* Group.Abelianization H) := by
    ext x; rfl
  have htr :
      (@MonoidHom.transfer G _ H (H ⧸ H.focalSubgroupOf) cF
          (QuotientGroup.mk' H.focalSubgroupOf) _) (h : G) =
        (QuotientGroup.mk' H.focalSubgroupOf h) ^ H.index :=
    H.transferFocal_eq_pow h
  have hcomp := @MonoidHom.transfer_comp G _ H (H ⧸ H.focalSubgroupOf) cF
    (QuotientGroup.mk' H.focalSubgroupOf) _ (Group.Abelianization H) _ q
  rw [← hq, hcomp, MonoidHom.comp_apply, htr, map_pow]
  rfl

/-- **Commutative transfer-restriction formula**: when `G` is a commutative group and `H ≤ G` has
finite index, `(transfer H).comp (map H.subtype)` is the `H.index`-th power endomorphism
on `Hᵃᵇ`. -/
@[simp]
theorem transfer_comp_map_subtype_of_comm {G : Type*} [CommGroup G] (H : Subgroup G)
    [H.FiniteIndex] :
    (transfer H).comp (Group.Abelianization.map H.subtype) = powMonoidHom H.index := by
  apply Group.Abelianization.hom_ext
  ext h
  simp only [MonoidHom.comp_apply, powMonoidHom_apply]
  exact transfer_of_coe_of_mem_center H (Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g h.val)

/-- **Commutative restriction-transfer formula**: when `G` is a commutative group and `H ≤ G` has
finite index, `(map H.subtype).comp (transfer H)` is the `H.index`-th power endomorphism
on `Gᵃᵇ`. -/
@[simp]
theorem map_subtype_comp_transfer_of_comm {G : Type*} [CommGroup G] (H : Subgroup G)
    [H.FiniteIndex] :
    (Group.Abelianization.map H.subtype).comp (transfer H) = powMonoidHom H.index := by
  apply Group.Abelianization.hom_ext
  ext g
  simp only [MonoidHom.comp_apply, powMonoidHom_apply]
  rw [transfer_of_mem_center H (Subgroup.mem_center_iff.mpr fun x ↦ mul_comm x g),
    Group.Abelianization.map_of, Subgroup.coe_subtype, Subgroup.coe_mk, map_pow]

end EvaluationFormulas

/-! ### 4. Invertible-Index Transfer Splitting and Commutator Intersection -/

section Splitting

variable {G : Type*} [Group G]

/-- The **normalized transfer retraction** `Gᵃᵇ →* Hᵃᵇ`, defined when the `H.index`-th power
endomorphism on `Abelianization H` is bijective by composing `Abelianization.transfer H` with the
inverse of `powMonoidHom H.index`. -/
noncomputable def transferRetraction (H : Subgroup G) [H.FiniteIndex]
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H)) :
    Group.Abelianization G →* Group.Abelianization H :=
  (MulEquiv.ofBijective (powMonoidHom H.index) hbij).symm.toMonoidHom.comp (transfer H)

/-- Definitional unfolding of `Abelianization.transferRetraction`. -/
theorem transferRetraction_def (H : Subgroup G) [H.FiniteIndex]
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H)) :
    transferRetraction H hbij =
      (MulEquiv.ofBijective (powMonoidHom H.index) hbij).symm.toMonoidHom.comp (transfer H) :=
  rfl

/-- Raising `transferRetraction H hbij x` to the `H.index`-th power recovers `transfer H x`. -/
@[simp]
theorem pow_index_transferRetraction (H : Subgroup G) [H.FiniteIndex]
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H))
    (x : Group.Abelianization G) :
    (transferRetraction H hbij x) ^ H.index = transfer H x :=
  (MulEquiv.ofBijective (powMonoidHom H.index) hbij).apply_symm_apply (transfer H x)

/-- The kernel of `Abelianization.transferRetraction H hbij` coincides with `(transfer H).ker`. -/
@[simp]
theorem ker_transferRetraction (H : Subgroup G) [H.FiniteIndex]
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H)) :
    (transferRetraction H hbij).ker = (transfer H).ker := by
  ext x
  simp only [transferRetraction, MonoidHom.mem_ker, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, map_eq_one_iff _ (MulEquiv.injective _)]

/-- When `transfer H (map H.subtype u) = u ^ H.index` for all `u ∈ Hᵃᵇ` and `powMonoidHom H.index`
is bijective on `Hᵃᵇ`, `transferRetraction H hbij` is a left inverse homomorphism to
`Abelianization.map H.subtype`. -/
@[simp]
theorem transferRetraction_comp_map_subtype (H : Subgroup G) [H.FiniteIndex]
    (hpow : ∀ u : Group.Abelianization H, transfer H (Group.Abelianization.map H.subtype u)
      = u ^ H.index)
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H)) :
    (transferRetraction H hbij).comp (Group.Abelianization.map H.subtype)
      = MonoidHom.id (Group.Abelianization H) := by
  refine MonoidHom.ext fun u ↦ ?_
  simp only [transferRetraction, MonoidHom.comp_apply, MonoidHom.id_apply, hpow u,
    MulEquiv.coe_toMonoidHom]
  exact (MulEquiv.ofBijective (powMonoidHom H.index) hbij).symm_apply_apply u

/-- Pointwise left-inverse identity `transferRetraction H hbij (map H.subtype u) = u`. -/
@[simp]
theorem transferRetraction_map_subtype (H : Subgroup G) [H.FiniteIndex]
    (hpow : ∀ u : Group.Abelianization H, transfer H (Group.Abelianization.map H.subtype u)
      = u ^ H.index)
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H))
    (u : Group.Abelianization H) :
    transferRetraction H hbij (Group.Abelianization.map H.subtype u) = u :=
  DFunLike.congr_fun (transferRetraction_comp_map_subtype H hpow hbij) u

/-- Under the power-evaluation and invertible-index hypotheses, `Abelianization.map H.subtype` is
injective. -/
theorem map_subtype_injective_of_bijective_pow (H : Subgroup G) [H.FiniteIndex]
    (hpow : ∀ u : Group.Abelianization H, transfer H (Group.Abelianization.map H.subtype u)
      = u ^ H.index)
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H)) :
    Function.Injective (Group.Abelianization.map H.subtype) :=
  Function.LeftInverse.injective (transferRetraction_map_subtype H hpow hbij)

/-- Under the power-evaluation and invertible-index hypotheses, `Abelianization.transfer H` is
surjective. -/
theorem transfer_surjective_of_bijective_pow (H : Subgroup G) [H.FiniteIndex]
    (hpow : ∀ u : Group.Abelianization H, transfer H (Group.Abelianization.map H.subtype u)
      = u ^ H.index)
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H)) :
    Function.Surjective (transfer H) := by
  intro v
  obtain ⟨u, hu⟩ := hbij.2 v
  exact ⟨Group.Abelianization.map H.subtype u, (hpow u).trans hu⟩

/-- **Commutator intersection equality**: under the power-evaluation and invertible-index
hypotheses on `H ≤ G`, `H ⊓ commutator G = ⁅H, H⁆` in `G`. -/
theorem inf_commutator_eq_of_bijective_pow (H : Subgroup G) [H.FiniteIndex]
    (hpow : ∀ u : Group.Abelianization H, transfer H (Group.Abelianization.map H.subtype u)
      = u ^ H.index)
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H)) :
    H ⊓ commutator G = ⁅H, H⁆ := by
  have hinj := map_subtype_injective_of_bijective_pow H hpow hbij
  apply le_antisymm
  · intro g ⟨hgH, hgG⟩
    have h1 : Group.Abelianization.map H.subtype (Group.Abelianization.of (⟨g, hgH⟩ : H)) = 1 := by
      rw [Group.Abelianization.map_of, Subgroup.coe_subtype, Group.Abelianization.of_eq_one_iff]
      exact hgG
    have h2 : Group.Abelianization.of (⟨g, hgH⟩ : H) = 1 := hinj (h1.trans (map_one _).symm)
    rw [Group.Abelianization.of_eq_one_iff] at h2
    rw [← Subgroup.map_subtype_commutator]
    exact ⟨⟨g, hgH⟩, h2, rfl⟩
  · exact le_inf (Subgroup.commutator_le_self H) (Subgroup.commutator_mono le_top le_top)

/-- For any `x ∈ Gᵃᵇ`, multiplying `x` by the inverse of
`map H.subtype (transferRetraction H hbij x)`
lands in `(transfer H).ker`. -/
theorem mul_inv_map_subtype_transferRetraction_mem_ker (H : Subgroup G) [H.FiniteIndex]
    (hpow : ∀ u : Group.Abelianization H, transfer H (Group.Abelianization.map H.subtype u)
      = u ^ H.index)
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H))
    (x : Group.Abelianization G) :
    x * (Group.Abelianization.map H.subtype (transferRetraction H hbij x))⁻¹ ∈
      (transfer H).ker := by
  rw [← ker_transferRetraction H hbij, MonoidHom.mem_ker, map_mul, map_inv,
    transferRetraction_map_subtype H hpow hbij, mul_inv_cancel]

/-- **Invertible-index transfer direct-product splitting**: when `transfer H` acts on `Hᵃᵇ` as
`u ↦ u ^ H.index` and `powMonoidHom H.index` is bijective on `Hᵃᵇ`, `Abelianization G` decomposes
canonically as `Abelianization H × ↥(transfer H).ker`. -/
noncomputable def transferSplittingMulEquiv (H : Subgroup G) [H.FiniteIndex]
    (hpow : ∀ u : Group.Abelianization H, transfer H (Group.Abelianization.map H.subtype u)
      = u ^ H.index)
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H)) :
    Group.Abelianization G ≃* Group.Abelianization H × ↥(transfer H).ker where
  toFun x := (transferRetraction H hbij x,
    ⟨x * (Group.Abelianization.map H.subtype (transferRetraction H hbij x))⁻¹,
      mul_inv_map_subtype_transferRetraction_mem_ker H hpow hbij x⟩)
  invFun uk := Group.Abelianization.map H.subtype uk.1 * uk.2.val
  left_inv x := by
    dsimp only
    rw [mul_comm (Group.Abelianization.map H.subtype _), inv_mul_cancel_right]
  right_inv := by
    rintro ⟨u, k, hk⟩
    have hrk : transferRetraction H hbij k = 1 :=
      MonoidHom.mem_ker.mp ((ker_transferRetraction H hbij).symm ▸ hk)
    have hru : transferRetraction H hbij (Group.Abelianization.map H.subtype u) = u :=
      transferRetraction_map_subtype H hpow hbij u
    ext
    · dsimp only
      rw [map_mul, hru, hrk, mul_one]
    · dsimp only
      rw [map_mul, hru, hrk, mul_one, mul_comm (Group.Abelianization.map H.subtype u) k,
        mul_inv_cancel_right]
  map_mul' x y := by
    ext
    · exact map_mul _ x y
    · dsimp only
      rw [map_mul, map_mul, mul_inv_rev]
      calc x * y * ((Group.Abelianization.map H.subtype (transferRetraction H hbij y))⁻¹ *
              (Group.Abelianization.map H.subtype (transferRetraction H hbij x))⁻¹)
          = x * (y * (Group.Abelianization.map H.subtype (transferRetraction H hbij y))⁻¹) *
              (Group.Abelianization.map H.subtype (transferRetraction H hbij x))⁻¹ := by group
        _ = x * ((Group.Abelianization.map H.subtype (transferRetraction H hbij x))⁻¹ *
              (y * (Group.Abelianization.map H.subtype (transferRetraction H hbij y))⁻¹)) := by
            rw [mul_assoc x, mul_comm (y * _) (Group.Abelianization.map H.subtype _ )⁻¹]
        _ = x * (Group.Abelianization.map H.subtype (transferRetraction H hbij x))⁻¹ *
              (y * (Group.Abelianization.map H.subtype (transferRetraction H hbij y))⁻¹) := by group

/-- Definitional unfolding of `Abelianization.transferSplittingMulEquiv` on an element `x`. -/
theorem transferSplittingMulEquiv_def (H : Subgroup G) [H.FiniteIndex]
    (hpow : ∀ u : Group.Abelianization H, transfer H (Group.Abelianization.map H.subtype u)
      = u ^ H.index)
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H))
    (x : Group.Abelianization G) :
    transferSplittingMulEquiv H hpow hbij x =
      (transferRetraction H hbij x,
        ⟨x * (Group.Abelianization.map H.subtype (transferRetraction H hbij x))⁻¹,
          mul_inv_map_subtype_transferRetraction_mem_ker H hpow hbij x⟩) :=
  rfl

/-- The first coordinate of `Abelianization.transferSplittingMulEquiv H hpow hbij x` is
`transferRetraction H hbij x`. -/
@[simp, grind =]
theorem transferSplittingMulEquiv_fst (H : Subgroup G) [H.FiniteIndex]
    (hpow : ∀ u : Group.Abelianization H, transfer H (Group.Abelianization.map H.subtype u)
      = u ^ H.index)
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H))
    (x : Group.Abelianization G) :
    (transferSplittingMulEquiv H hpow hbij x).1 = transferRetraction H hbij x :=
  rfl

/-- The underlying value of the second coordinate of `transferSplittingMulEquiv H hpow hbij x` is
`x * (map H.subtype (transferRetraction H hbij x))⁻¹`. -/
@[simp, grind =]
theorem coe_transferSplittingMulEquiv_snd (H : Subgroup G) [H.FiniteIndex]
    (hpow : ∀ u : Group.Abelianization H, transfer H (Group.Abelianization.map H.subtype u)
      = u ^ H.index)
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H))
    (x : Group.Abelianization G) :
    ((transferSplittingMulEquiv H hpow hbij x).2 : Group.Abelianization G) =
      x * (Group.Abelianization.map H.subtype (transferRetraction H hbij x))⁻¹ :=
  rfl

/-- Evaluating `(Abelianization.transferSplittingMulEquiv H hpow hbij).symm` on `(u, k)` gives
`map H.subtype u * k.1`. -/
@[simp, grind =]
theorem transferSplittingMulEquiv_symm_apply (H : Subgroup G) [H.FiniteIndex]
    (hpow : ∀ u : Group.Abelianization H, transfer H (Group.Abelianization.map H.subtype u)
      = u ^ H.index)
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H))
    (u : Group.Abelianization H) (k : ↥(transfer H).ker) :
    (transferSplittingMulEquiv H hpow hbij).symm (u, k) = Group.Abelianization.map H.subtype u *
      k.val :=
  rfl

/-- Specialization of `Abelianization.transferSplittingMulEquiv` to a central finite-index subgroup
`H ≤ Subgroup.center G` on which `powMonoidHom H.index` is bijective on `Abelianization H`. -/
noncomputable def transferSplittingMulEquivOfLeCenter {H : Subgroup G} [H.FiniteIndex]
    (hH : H ≤ Subgroup.center G)
    (hbij : Function.Bijective
      (powMonoidHom H.index : Group.Abelianization H →* Group.Abelianization H)) :
    Group.Abelianization G ≃* Group.Abelianization H × ↥(transfer H).ker :=
  transferSplittingMulEquiv H (transfer_map_subtype_of_le_center hH) hbij

/-- Specialization of `Abelianization.transferSplittingMulEquiv` when `Nat.card (Abelianization H)`
is coprime to `H.index` and `transfer H` acts as `u ↦ u ^ H.index` on `Abelianization H`. -/
noncomputable def transferSplittingMulEquivOfCoprime (H : Subgroup G) [H.FiniteIndex]
    (hpow : ∀ u : Group.Abelianization H, transfer H (Group.Abelianization.map H.subtype u)
      = u ^ H.index)
    (hcop : (Nat.card (Group.Abelianization H)).Coprime H.index) :
    Group.Abelianization G ≃* Group.Abelianization H × ↥(transfer H).ker :=
  transferSplittingMulEquiv H hpow hcop.pow_left_bijective

end Splitting

/-! ### 5. Non-Degenerate Witnesses and Sharpness in `Equiv.Perm (Fin 3)` -/

section PermFinThreeWitnesses

private theorem mul_comm_alternatingGroup_fin_three
    (x y : ↥(alternatingGroup (Fin 3))) : x * y = y * x := by
  revert x y
  decide

/-- In `Equiv.Perm (Fin 3)`, the abelianized transfer into the index-`2` normal alternating
subgroup `alternatingGroup (Fin 3)` (of order `3`, coprime to `2`) is the trivial homomorphism `1`,
showing that the power-action hypothesis in `Abelianization.transferSplittingMulEquiv` cannot be
omitted when `G ⧸ N` acts nontrivially on `Nᵃᵇ`. -/
@[simp]
theorem transfer_alternatingGroup_fin_three_eq_one :
    transfer (alternatingGroup (Fin 3)) = 1 := by
  classical
  apply Group.Abelianization.hom_ext
  ext g
  simp only [MonoidHom.comp_apply, MonoidHom.one_apply]
  have hexp : (Group.Abelianization.of g) ^ 2 = 1 := by
    rw [← TauCeti.exponent_abelianization_perm_fin_three]
    exact Monoid.pow_exponent_eq_one (Group.Abelianization.of g)
  have hpow2 : (transfer (alternatingGroup (Fin 3)) (Group.Abelianization.of g)) ^ 2 = 1 := by
    rw [← map_pow, hexp, map_one]
  have hcard : Nat.card (Group.Abelianization ↥(alternatingGroup (Fin 3))) = 3 := by
    let cA : CommGroup ↥(alternatingGroup (Fin 3)) :=
      { toGroup := inferInstance
        mul_comm := mul_comm_alternatingGroup_fin_three }
    let e := @Group.Abelianization.equivOfComm ↥(alternatingGroup (Fin 3)) cA
    rw [← Nat.card_congr e.toEquiv]
    exact TauCeti.card_alternatingGroup_fin_three
  have hpow3 : (transfer (alternatingGroup (Fin 3)) (Group.Abelianization.of g)) ^ 3 = 1 := by
    have hfc : Fintype.card (Group.Abelianization ↥(alternatingGroup (Fin 3))) = 3 := by
      rw [← Nat.card_eq_fintype_card, hcard]
    simpa only [hfc] using
      (pow_card_eq_one (x := transfer (alternatingGroup (Fin 3)) (Group.Abelianization.of g)))
  calc transfer (alternatingGroup (Fin 3)) (Group.Abelianization.of g)
      = (transfer (alternatingGroup (Fin 3)) (Group.Abelianization.of g)) ^ 3 *
          ((transfer (alternatingGroup (Fin 3)) (Group.Abelianization.of g)) ^ 2)⁻¹ := by group
    _ = 1 := by rw [hpow3, hpow2, inv_one, mul_one]

/-- The abelianized transfer into `alternatingGroup (Fin 3)` is not surjective, despite
`(Nat.card (Abelianization (alternatingGroup (Fin 3)))).Coprime`
`(alternatingGroup (Fin 3)).index`. -/
theorem not_surjective_transfer_alternatingGroup_fin_three :
    ¬ Function.Surjective (transfer (alternatingGroup (Fin 3))) := by
  rw [transfer_alternatingGroup_fin_three_eq_one]
  intro hsurj
  have hcard : Nat.card (Group.Abelianization ↥(alternatingGroup (Fin 3))) = 3 := by
    let cA : CommGroup ↥(alternatingGroup (Fin 3)) :=
      { toGroup := inferInstance
        mul_comm := mul_comm_alternatingGroup_fin_three }
    let e := @Group.Abelianization.equivOfComm ↥(alternatingGroup (Fin 3)) cA
    rw [← Nat.card_congr e.toEquiv]
    exact TauCeti.card_alternatingGroup_fin_three
  have hnt : Nontrivial (Group.Abelianization ↥(alternatingGroup (Fin 3))) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hy⟩ := exists_ne (1 : Group.Abelianization ↥(alternatingGroup (Fin 3)))
  obtain ⟨x, hx⟩ := hsurj y
  exact hy hx.symm

/-- For every point `a : Fin 3`, the order-`2` transposition stabilizer
`MulAction.stabilizer (Equiv.Perm (Fin 3)) a` intersects `commutator (Equiv.Perm (Fin 3))`
trivially. -/
theorem inf_commutator_stabilizer_perm_fin_three (a : Fin 3) :
    MulAction.stabilizer (Equiv.Perm (Fin 3)) a ⊓ commutator (Equiv.Perm (Fin 3)) = ⊥ := by
  rw [TauCeti.commutator_perm_fin_three_eq_alternatingGroup, eq_bot_iff]
  intro g ⟨hgH, hgA⟩
  rw [Subgroup.mem_bot]
  rcases (TauCeti.mem_stabilizer_perm_fin_three_iff a g).mp hgH with rfl | rfl
  · rfl
  · exfalso
    have hne : a + 1 ≠ a + 2 := by fin_cases a <;> decide
    have hsign : Equiv.Perm.sign (Equiv.swap (a + 1) (a + 2)) = -1 := Equiv.Perm.sign_swap hne
    have hmem : Equiv.Perm.sign (Equiv.swap (a + 1) (a + 2)) = 1 :=
      Equiv.Perm.mem_alternatingGroup.mp hgA
    rw [hsign] at hmem
    revert hmem
    decide

/-- For every point `a : Fin 3`, the abelianized transfer from `Equiv.Perm (Fin 3)` to the
index-`3`, order-`2` subgroup `MulAction.stabilizer (Equiv.Perm (Fin 3)) a` is bijective. -/
theorem bijective_transfer_stabilizer_perm_fin_three (a : Fin 3) :
    Function.Bijective (transfer (MulAction.stabilizer (Equiv.Perm (Fin 3)) a)) := by
  classical
  let H := MulAction.stabilizer (Equiv.Perm (Fin 3)) a
  have hcardH : Nat.card H = 2 := TauCeti.card_stabilizer_perm_fin_three a
  have hcomm_fn : ∀ x y : H, x * y = y * x := by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    apply Subtype.ext
    rcases (TauCeti.mem_stabilizer_perm_fin_three_iff a x).mp hx with rfl | rfl <;>
      rcases (TauCeti.mem_stabilizer_perm_fin_three_iff a y).mp hy with rfl | rfl <;> simp
  let cH : CommGroup H :=
    { toGroup := inferInstance
      mul_comm := hcomm_fn }
  let eH : H ≃* Group.Abelianization H := @Group.Abelianization.equivOfComm H cH
  have hcardAbH : Nat.card (Group.Abelianization H) = 2 := by
    rw [← Nat.card_congr eH.toEquiv, hcardH]
  have hidx : H.index = 3 := by
    have hmul : H.index * Nat.card H = Nat.card (Equiv.Perm (Fin 3)) := H.index_mul_card
    have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      rfl
    rw [hcardH, hcardS3] at hmul
    omega
  have hfoc : H.focalSubgroup ≤ ⁅H, H⁆ := by
    calc H.focalSubgroup ≤ H ⊓ commutator (Equiv.Perm (Fin 3)) :=
          le_inf H.focalSubgroup_le H.focalSubgroup_le_commutator
      _ = ⊥ := inf_commutator_stabilizer_perm_fin_three a
      _ ≤ ⁅H, H⁆ := bot_le
  have hpow : ∀ u : Group.Abelianization H,
      transfer H (Group.Abelianization.map H.subtype u) = u ^ H.index :=
    transfer_map_subtype_of_focalSubgroup_eq_commutator hfoc
  have hcop : (Nat.card (Group.Abelianization H)).Coprime H.index := by
    rw [hcardAbH, hidx]; decide
  have hsurj : Function.Surjective (transfer H) :=
    transfer_surjective_of_bijective_pow H hpow hcop.pow_left_bijective
  have hcardEq : Fintype.card (Group.Abelianization (Equiv.Perm (Fin 3))) =
      Fintype.card (Group.Abelianization H) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      TauCeti.card_abelianization_perm_fin_three, hcardAbH]
  exact (Fintype.bijective_iff_surjective_and_card (transfer H)).mpr ⟨hsurj, hcardEq⟩

/-- The abelianized transfer `Abelianization (Equiv.Perm (Fin 3)) ≃* Abelianization ↥H` as a group
isomorphism for each transposition subgroup `H = MulAction.stabilizer (Equiv.Perm (Fin 3)) a`,
witnessing a non-degenerate `2`-element isomorphism of `Abelianization.transfer`. -/
noncomputable def transferStabilizerPermFinThreeMulEquiv (a : Fin 3) :
    Group.Abelianization (Equiv.Perm (Fin 3)) ≃*
      Group.Abelianization ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) a) :=
  MulEquiv.ofBijective
    (transfer (MulAction.stabilizer (Equiv.Perm (Fin 3)) a))
    (bijective_transfer_stabilizer_perm_fin_three a)

/-- The underlying homomorphism of `Abelianization.transferStabilizerPermFinThreeMulEquiv a` is
`Abelianization.transfer (MulAction.stabilizer (Equiv.Perm (Fin 3)) a)`. -/
theorem transferStabilizerPermFinThreeMulEquiv_def (a : Fin 3) :
    (transferStabilizerPermFinThreeMulEquiv a).toMonoidHom =
      transfer (MulAction.stabilizer (Equiv.Perm (Fin 3)) a) :=
  rfl

/-- Pointwise evaluation of `Abelianization.transferStabilizerPermFinThreeMulEquiv a`. -/
@[simp, grind =]
theorem transferStabilizerPermFinThreeMulEquiv_apply (a : Fin 3)
    (x : Group.Abelianization (Equiv.Perm (Fin 3))) :
    transferStabilizerPermFinThreeMulEquiv a x =
      transfer (MulAction.stabilizer (Equiv.Perm (Fin 3)) a) x :=
  rfl

end PermFinThreeWitnesses

end Abelianization
