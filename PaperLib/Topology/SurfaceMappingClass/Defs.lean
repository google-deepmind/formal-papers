module

public import PaperLib.AlgebraicTopology.FundamentalGroup.Abelianization
public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SurfaceTopology.Annulus
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SurfaceTopology.Defs
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.Topology.Homeomorph.Congr

import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Extended and Oriented Mapping Class Groups, Orientation Characters, and Outer Actions

Functorial calculus of extended and relative mapping class groups, homological orientation
characters and oriented mapping class subgroups on compact connected oriented manifolds, and the
Dehn--Nielsen--Baer outer fundamental-group representation with its abelianized Hurewicz action.

## Main declarations

- `Homeomorph.isotopyIdentitySubgroup`, `Homeomorph.MappingClassGroup`,
  `Homeomorph.relMappingClassGroupEmptyMulEquiv`, `Homeomorph.RelMappingClassGroup.congr`,
  `Homeomorph.MappingClassGroup.congr`, `Homeomorph.RelMappingClassGroup.forget`,
  `Homeomorph.RelMappingClassGroup.toMappingClassGroup`
- `TauCeti.HomologicalOrientation.homeomorphOrientationHom`,
  `TauCeti.HomologicalOrientation.mappingClassOrientationHom`,
  `TauCeti.HomologicalOrientation.relMappingClassOrientationHom`,
  `TauCeti.HomologicalOrientation.orientedMappingClassSubgroup`,
  `TauCeti.HomologicalOrientation.orientedRelMappingClassSubgroup`
- `Homeomorph.fundamentalGroupAutOfPath`, `Homeomorph.toOutFundamentalGroupHom`,
  `Homeomorph.MappingClassGroup.toOutFundamentalGroup`,
  `Homeomorph.MappingClassGroup.toAbelianizationAut`
- `Homeomorph.boolSwapHomeomorph`, `Homeomorph.instNontrivialMappingClassGroupBool`,
  `Homeomorph.instNontrivialMappingClassGroupInt`,
  `Homeomorph.instNontrivialRelMappingClassGroupCompactAnnulus`
-/

public section

open Set Topology
open scoped unitInterval

/-! ### 1. Ambient-Isotopy Identity Subgroup and Extended Mapping Class Group -/

namespace Homeomorph
section AbsoluteMappingClassGroup

/-- The *ambient-isotopy identity subgroup* $\mathrm{Homeo}_0(X) \le \mathrm{Homeo}(X)$ of `X`,
consisting of all `f : X ≃ₜ X` arising as `Φ.finalHomeomorph` for `Φ : TauCeti.AmbientIsotopy X`. -/
def isotopyIdentitySubgroup (X : Type*) [TopologicalSpace X] : Subgroup (X ≃ₜ X) where
  carrier := {f : X ≃ₜ X | ∃ Φ : TauCeti.AmbientIsotopy X, Φ.finalHomeomorph = f}
  one_mem' := ⟨TauCeti.AmbientIsotopy.refl X, TauCeti.AmbientIsotopy.finalHomeomorph_refl⟩
  mul_mem' := by
    rintro f g ⟨Φ, rfl⟩ ⟨Ψ, rfl⟩
    exact ⟨Ψ.trans Φ, TauCeti.AmbientIsotopy.finalHomeomorph_trans Ψ Φ⟩
  inv_mem' := by rintro f ⟨Φ, rfl⟩; exact ⟨Φ.symm, TauCeti.AmbientIsotopy.finalHomeomorph_symm Φ⟩

/-- Definitional unfolding of the carrier of `isotopyIdentitySubgroup X`. -/
theorem isotopyIdentitySubgroup_def (X : Type*) [TopologicalSpace X] :
    (isotopyIdentitySubgroup X : Set (X ≃ₜ X)) =
      {f : X ≃ₜ X | ∃ Φ : TauCeti.AmbientIsotopy X, Φ.finalHomeomorph = f} := by rfl

/-- Membership criterion for `isotopyIdentitySubgroup X` in terms of ambient isotopies. -/
@[grind =] theorem mem_isotopyIdentitySubgroup_iff {X : Type*} [TopologicalSpace X]
    {f : X ≃ₜ X} :
    f ∈ isotopyIdentitySubgroup X ↔ ∃ Φ : TauCeti.AmbientIsotopy X, Φ.finalHomeomorph = f := by rfl

/-- `f ∈ isotopyIdentitySubgroup X` holds if and only if `IsRelIsotopic ∅ 1 f`. -/
theorem mem_isotopyIdentitySubgroup_iff_isRelIsotopic_empty {X : Type*} [TopologicalSpace X]
    {f : X ≃ₜ X} : f ∈ isotopyIdentitySubgroup X ↔ IsRelIsotopic (∅ : Set X) 1 f := by
  rw [mem_isotopyIdentitySubgroup_iff, isRelIsotopic_one_left_iff_exists_ambientIsotopy]
  exact ⟨fun ⟨Φ, hΦ⟩ ↦ ⟨Φ, hΦ, fun _ _ ha ↦ ha.elim⟩, fun ⟨Φ, hΦ, _⟩ ↦ ⟨Φ, hΦ⟩⟩

/-- Every `f ∈ relIsotopyIdentitySubgroup X A` belongs to `isotopyIdentitySubgroup X`. -/
theorem coe_mem_isotopyIdentitySubgroup_of_mem_relIsotopyIdentitySubgroup
    {X : Type*} [TopologicalSpace X] {A : Set X} {f : fixingSubgroup (X ≃ₜ X) A}
    (hf : f ∈ relIsotopyIdentitySubgroup X A) : (f : X ≃ₜ X) ∈ isotopyIdentitySubgroup X := by
  rw [mem_relIsotopyIdentitySubgroup_iff, isRelIsotopic_one_left_iff_exists_ambientIsotopy] at hf
  exact ⟨hf.choose, hf.choose_spec.1⟩

/-- Every `f ∈ isotopyIdentitySubgroup X` is homotopic as a continuous map from `id`. -/
theorem homotopic_id_of_mem_isotopyIdentitySubgroup {X : Type*} [TopologicalSpace X]
    {f : X ≃ₜ X} (hf : f ∈ isotopyIdentitySubgroup X) :
    (ContinuousMap.id X).Homotopic f.toContinuousMap := by
  obtain ⟨Φ, rfl⟩ := hf
  refine ⟨{ toContinuousMap := Φ.toContinuousMap, map_zero_left := Φ.map_zero_left,
            map_one_left := fun x ↦ ?_ }⟩
  change Φ.toContinuousMap (1, x) = Φ.finalHomeomorph x
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]

/-- `isotopyIdentitySubgroup X` is normal in `X ≃ₜ X` via `TauCeti.AmbientIsotopy.conj`. -/
instance instNormalIsotopyIdentitySubgroup (X : Type*) [TopologicalSpace X] :
    (isotopyIdentitySubgroup X).Normal where
  conj_mem _ hf k := by
    obtain ⟨Φ, rfl⟩ := hf; exact ⟨Φ.conj k, TauCeti.AmbientIsotopy.finalHomeomorph_conj Φ k⟩

/-- Extended mapping class group $\mathrm{Mod}^\pm(X) = \mathrm{Homeo}(X)/\mathrm{Homeo}_0(X)$. -/
abbrev MappingClassGroup (X : Type*) [TopologicalSpace X] : Type _ :=
  (X ≃ₜ X) ⧸ isotopyIdentitySubgroup X

namespace MappingClassGroup
/-- Canonical quotient homomorphism from `X ≃ₜ X` onto `MappingClassGroup X`. -/
def mk {X : Type*} [TopologicalSpace X] : (X ≃ₜ X) →* MappingClassGroup X :=
  QuotientGroup.mk' (isotopyIdentitySubgroup X)

/-- Definitional unfolding of `MappingClassGroup.mk`. -/
theorem mk_def (X : Type*) [TopologicalSpace X] :
    (mk (X := X)) = QuotientGroup.mk' (isotopyIdentitySubgroup X) := by rfl

/-- Surjectivity of `MappingClassGroup.mk`. -/
theorem mk_surjective (X : Type*) [TopologicalSpace X] : Function.Surjective (mk (X := X)) :=
  QuotientGroup.mk'_surjective (isotopyIdentitySubgroup X)

/-- `mk f = 1` if and only if `f` is the final homeomorphism of an ambient isotopy of `X`. -/
@[grind =] theorem mk_eq_one_iff {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} :
    mk f = 1 ↔ ∃ Φ : TauCeti.AmbientIsotopy X, Φ.finalHomeomorph = f := by
  rw [mk_def, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_isotopyIdentitySubgroup_iff]

/-- `mk f = mk g` iff `f * g⁻¹` is the time-$1$ homeomorphism of an ambient isotopy of `X`. -/
theorem mk_eq_mk_iff {X : Type*} [TopologicalSpace X] {f g : X ≃ₜ X} :
    mk f = mk g ↔ ∃ Φ : TauCeti.AmbientIsotopy X, Φ.finalHomeomorph = f * g⁻¹ := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, mk_eq_one_iff]

/-- Equivalence of `MappingClassGroup.mk f = MappingClassGroup.mk g` with `IsRelIsotopic ∅ f g`. -/
theorem mk_eq_mk_iff_isRelIsotopic_empty {X : Type*} [TopologicalSpace X] {f g : X ≃ₜ X} :
    mk f = mk g ↔ IsRelIsotopic (∅ : Set X) f g := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, mk_eq_one_iff, ← mem_isotopyIdentitySubgroup_iff,
    mem_isotopyIdentitySubgroup_iff_isRelIsotopic_empty]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hg : IsRelIsotopic (∅ : Set X) g g :=
      IsRelIsotopic.refl_of_mem ((mem_fixingSubgroup_iff (X ≃ₜ X)).mpr fun _ ha ↦ ha.elim)
    exact (by simpa [mul_assoc] using h.mul hg : IsRelIsotopic (∅ : Set X) g f).symm
  · have hg : IsRelIsotopic (∅ : Set X) g⁻¹ g⁻¹ :=
      IsRelIsotopic.refl_of_mem ((mem_fixingSubgroup_iff (X ≃ₜ X)).mpr fun _ ha ↦ ha.elim)
    simpa using h.symm.mul hg
end MappingClassGroup

private def fixingSubgroupEmptyMulEquiv (X : Type*) [TopologicalSpace X] :
    fixingSubgroup (X ≃ₜ X) (∅ : Set X) ≃* (X ≃ₜ X) :=
  { toFun := Subtype.val, invFun := fun f ↦ ⟨f, (mem_fixingSubgroup_iff _).mpr fun _ h ↦ h.elim⟩,
    left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }

private lemma map_fixingSubgroupEmptyMulEquiv_relIsotopyIdentitySubgroup
    (X : Type*) [TopologicalSpace X] :
    (relIsotopyIdentitySubgroup X (∅ : Set X)).map
      (fixingSubgroupEmptyMulEquiv X).toMonoidHom = isotopyIdentitySubgroup X := by
  ext f; rw [Subgroup.mem_map, mem_isotopyIdentitySubgroup_iff_isRelIsotopic_empty]
  exact ⟨fun ⟨g, hg, hgf⟩ ↦ hgf ▸ hg,
    fun hf ↦ ⟨⟨f, (mem_fixingSubgroup_iff (X ≃ₜ X)).mpr fun _ ha ↦ ha.elim⟩, hf, rfl⟩⟩

/-- Canonical group isomorphism $\mathrm{Mod}(X, \varnothing) \simeq^* \mathrm{Mod}^\pm(X)$. -/
noncomputable def relMappingClassGroupEmptyMulEquiv (X : Type*) [TopologicalSpace X] :
    RelMappingClassGroup X (∅ : Set X) ≃* MappingClassGroup X :=
  QuotientGroup.congr (relIsotopyIdentitySubgroup X (∅ : Set X)) (isotopyIdentitySubgroup X)
    (fixingSubgroupEmptyMulEquiv X) (map_fixingSubgroupEmptyMulEquiv_relIsotopyIdentitySubgroup X)

/-- Evaluation of `relMappingClassGroupEmptyMulEquiv X` on a relative mapping class `mk f`. -/
@[simp, grind =] theorem relMappingClassGroupEmptyMulEquiv_apply {X : Type*} [TopologicalSpace X]
    (f : fixingSubgroup (X ≃ₜ X) (∅ : Set X)) :
    relMappingClassGroupEmptyMulEquiv X (RelMappingClassGroup.mk f) =
      MappingClassGroup.mk (f : X ≃ₜ X) := by
  rw [relMappingClassGroupEmptyMulEquiv, RelMappingClassGroup.mk_def, MappingClassGroup.mk_def]; rfl

/-- Inverse evaluation of `relMappingClassGroupEmptyMulEquiv X` on `MappingClassGroup.mk f`. -/
@[simp, grind =] theorem relMappingClassGroupEmptyMulEquiv_symm_apply {X : Type*}
    [TopologicalSpace X] (f : X ≃ₜ X) :
    (relMappingClassGroupEmptyMulEquiv X).symm (MappingClassGroup.mk f) =
      RelMappingClassGroup.mk
        ⟨f, (mem_fixingSubgroup_iff (X ≃ₜ X) (s := ∅)).mpr fun _ ha ↦ ha.elim⟩ := by
  rw [relMappingClassGroupEmptyMulEquiv, RelMappingClassGroup.mk_def, MappingClassGroup.mk_def]; rfl
end AbsoluteMappingClassGroup

/-! ### 2. Conjugation Transport and Subset-Forgetting Homomorphisms -/

section TransportAndForget

private def fixingSubgroupSetCongr {X : Type*} [TopologicalSpace X] {A₁ A₂ : Set X}
    (h : A₁ = A₂) : fixingSubgroup (X ≃ₜ X) A₁ ≃* fixingSubgroup (X ≃ₜ X) A₂ :=
  { toFun := fun f ↦ ⟨f.val, h ▸ f.property⟩, invFun := fun f ↦ ⟨f.val, h.symm ▸ f.property⟩,
    left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl,
    map_mul' := fun _ _ ↦ Subtype.ext rfl }

private lemma map_fixingSubgroupSetCongr_relIsotopyIdentitySubgroup
    {X : Type*} [TopologicalSpace X] {A₁ A₂ : Set X} (h : A₁ = A₂) :
    (relIsotopyIdentitySubgroup X A₁).map (fixingSubgroupSetCongr h).toMonoidHom =
      relIsotopyIdentitySubgroup X A₂ := by subst h; ext f; simp [fixingSubgroupSetCongr]

private lemma homeoCongr_eq_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (f : X ≃ₜ X) :
    homeoCongr e f = (e.symm.trans f).trans e := by ext y; simp [homeoCongr_apply_apply]

/-- Conjugating `f ∈ Homeo(X, A)` by `e : X ≃ₜ Y` lands in `Homeo(Y, e '' A)`. -/
theorem homeoCongr_mem_fixingSubgroup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} (f : fixingSubgroup (X ≃ₜ X) A) :
    homeoCongr e f.val ∈ fixingSubgroup (Y ≃ₜ Y) (e '' A) :=
  (mem_fixingSubgroup_iff (Y ≃ₜ Y)).mpr <| by
    rintro _ ⟨a, ha, rfl⟩; change homeoCongr e f.val (e a) = e a
    rw [homeoCongr_apply_apply, e.symm_apply_apply]
    exact congrArg e ((mem_fixingSubgroup_iff (X ≃ₜ X)).mp f.property a ha)

/-- Conjugating `g ∈ Homeo(Y, e '' A)` by `e.symm` lands in `Homeo(X, A)`. -/
theorem homeoCongr_symm_mem_fixingSubgroup {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {A : Set X} (g : fixingSubgroup (Y ≃ₜ Y) (e '' A)) :
    homeoCongr e.symm g.val ∈ fixingSubgroup (X ≃ₜ X) A :=
  (mem_fixingSubgroup_iff (X ≃ₜ X)).mpr fun a ha ↦ by
    change homeoCongr e.symm g.val a = a
    have hga : g.val (e a) = e a :=
        (mem_fixingSubgroup_iff (Y ≃ₜ Y)).mp g.property (e a) ⟨a, ha, rfl⟩
    rw [homeoCongr_apply_apply, symm_symm, hga, e.symm_apply_apply]

private def fixingSubgroupHomeoCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) :
    fixingSubgroup (X ≃ₜ X) A ≃* fixingSubgroup (Y ≃ₜ Y) (e '' A) :=
  { toFun := fun f ↦ ⟨homeoCongr e f.val, homeoCongr_mem_fixingSubgroup e f⟩,
    invFun := fun g ↦ ⟨homeoCongr e.symm g.val, homeoCongr_symm_mem_fixingSubgroup e g⟩,
    left_inv := fun _ ↦ Subtype.ext <| Homeomorph.ext fun _ ↦ by simp,
    right_inv := fun _ ↦ Subtype.ext <| Homeomorph.ext fun _ ↦ by simp,
    map_mul' := fun f₁ f₂ ↦ Subtype.ext (map_mul (homeoCongr e) f₁.val f₂.val) }

private lemma isRelIsotopic_homeoCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} {f : X ≃ₜ X} (hf : IsRelIsotopic A 1 f) :
    IsRelIsotopic (e '' A) 1 (homeoCongr e f) := by
  rw [isRelIsotopic_one_left_iff_exists_ambientIsotopy] at hf ⊢
  obtain ⟨Φ, rfl, hfix⟩ := hf; refine ⟨Φ.transport e, ?_, ?_⟩
  · rw [TauCeti.AmbientIsotopy.finalHomeomorph_transport, homeoCongr_eq_trans]
  · rintro t _ ⟨a, ha, rfl⟩
    rw [TauCeti.AmbientIsotopy.transport_apply, e.symm_apply_apply, hfix t a ha]

private lemma map_fixingSubgroupHomeoCongr_relIsotopyIdentitySubgroup
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (A : Set X) :
    (relIsotopyIdentitySubgroup X A).map (fixingSubgroupHomeoCongr e A).toMonoidHom =
      relIsotopyIdentitySubgroup Y (e '' A) := by
  ext g; rw [Subgroup.mem_map, mem_relIsotopyIdentitySubgroup_iff]
  refine ⟨fun ⟨f, hf, hfg⟩ ↦ hfg ▸ isRelIsotopic_homeoCongr e hf, fun hg ↦ ?_⟩
  refine ⟨(fixingSubgroupHomeoCongr e A).symm g, ?_,
    (fixingSubgroupHomeoCongr e A).apply_symm_apply g⟩
  rw [mem_relIsotopyIdentitySubgroup_iff]; dsimp only [fixingSubgroupHomeoCongr]
  have hg' := isRelIsotopic_homeoCongr e.symm hg
  have hset : (e.symm : Y → X) '' ((e : X → Y) '' A) = A := by rw [image_image]; simp
  rwa [hset] at hg'

private lemma map_homeoCongr_isotopyIdentitySubgroup
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    (isotopyIdentitySubgroup X).map (homeoCongr e).toMonoidHom = isotopyIdentitySubgroup Y := by
  ext g; rw [Subgroup.mem_map, mem_isotopyIdentitySubgroup_iff]
  refine ⟨?_, fun ⟨Ψ, hΨ⟩ ↦ ?_⟩
  · rintro ⟨_, ⟨Φ, rfl⟩, rfl⟩; refine ⟨Φ.transport e, ?_⟩
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_transport, MulEquiv.coe_toMonoidHom,
      homeoCongr_eq_trans]
  · refine ⟨(homeoCongr e).symm g, ⟨Ψ.transport e.symm, ?_⟩, (homeoCongr e).apply_symm_apply g⟩
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_transport, hΨ, homeoCongr_symm,
      homeoCongr_eq_trans]

namespace RelMappingClassGroup
/-- Group isomorphism `RelMappingClassGroup X A₁ ≃* RelMappingClassGroup X A₂` from `A₁ = A₂`. -/
noncomputable def setCongr {X : Type*} [TopologicalSpace X] {A₁ A₂ : Set X} (h : A₁ = A₂) :
    RelMappingClassGroup X A₁ ≃* RelMappingClassGroup X A₂ :=
  QuotientGroup.congr (relIsotopyIdentitySubgroup X A₁) (relIsotopyIdentitySubgroup X A₂)
    (fixingSubgroupSetCongr h) (map_fixingSubgroupSetCongr_relIsotopyIdentitySubgroup h)

/-- Evaluation of `RelMappingClassGroup.setCongr` on a mapping class `mk f`. -/
@[simp, grind =] theorem setCongr_mk {X : Type*} [TopologicalSpace X] {A₁ A₂ : Set X}
    (h : A₁ = A₂) (f : fixingSubgroup (X ≃ₜ X) A₁) :
    setCongr h (mk f) = mk ⟨f.val, h ▸ f.property⟩ := by rw [setCongr, mk_def, mk_def]; rfl

/-- `RelMappingClassGroup.setCongr rfl` is the identity isomorphism. -/
@[simp] theorem setCongr_refl {X : Type*} [TopologicalSpace X] (A : Set X) :
    setCongr (rfl : A = A) = MulEquiv.refl (RelMappingClassGroup X A) := by
  ext x; obtain ⟨f, rfl⟩ := mk_surjective A x; rw [setCongr_mk, MulEquiv.refl_apply]

/-- The inverse of `RelMappingClassGroup.setCongr h` is `setCongr h.symm`. -/
@[simp] theorem setCongr_symm {X : Type*} [TopologicalSpace X] {A₁ A₂ : Set X} (h : A₁ = A₂) :
    (setCongr h).symm = setCongr h.symm := by subst h; ext x; rw [setCongr_refl]; rfl

/-- Transport isomorphism $e_* : \mathrm{Mod}(X, A) \simeq^* \mathrm{Mod}(Y, e(A))$. -/
noncomputable def congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) :
    RelMappingClassGroup X A ≃* RelMappingClassGroup Y (e '' A) :=
  QuotientGroup.congr (relIsotopyIdentitySubgroup X A) (relIsotopyIdentitySubgroup Y (e '' A))
    (fixingSubgroupHomeoCongr e A) (map_fixingSubgroupHomeoCongr_relIsotopyIdentitySubgroup e A)

/-- Evaluation of `RelMappingClassGroup.congr e A` on a relative mapping class `mk f`. -/
@[simp, grind =] theorem congr_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) (f : fixingSubgroup (X ≃ₜ X) A) :
    congr e A (mk f) = mk ⟨homeoCongr e f.val, homeoCongr_mem_fixingSubgroup e f⟩ := by
  rw [congr, mk_def, mk_def]; rfl

/-- Inverse evaluation of `RelMappingClassGroup.congr e A` on a relative mapping class `mk g`. -/
@[simp] theorem congr_symm_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) (g : fixingSubgroup (Y ≃ₜ Y) (e '' A)) :
    (congr e A).symm (mk g) =
      mk ⟨homeoCongr e.symm g.val, homeoCongr_symm_mem_fixingSubgroup e g⟩ := by
  apply (congr e A).injective; rw [MulEquiv.apply_symm_apply, congr_mk]; congr 1; ext y; simp

/-- Transport along `Homeomorph.refl X` equals `setCongr` along `A = (refl X) '' A`. -/
theorem congr_refl {X : Type*} [TopologicalSpace X] (A : Set X) :
    congr (Homeomorph.refl X) A =
      setCongr (show A = (Homeomorph.refl X : X → X) '' A by simp) := by
  ext x; obtain ⟨f, rfl⟩ := mk_surjective A x
  rw [congr_mk, setCongr_mk]; congr 1; ext y; simp

/-- Transport along `e₁.trans e₂` commutes with `setCongr` along `image_image`. -/
theorem congr_trans {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) (A : Set X) :
    congr (e₁.trans e₂) A =
      ((congr e₁ A).trans (congr e₂ (e₁ '' A))).trans
        (setCongr (show (e₂ : Y → Z) '' ((e₁ : X → Y) '' A) = (e₁.trans e₂ : X → Z) '' A by
          rw [image_image]; rfl)) := by
  ext x; obtain ⟨f, rfl⟩ := mk_surjective A x
  simp only [MulEquiv.trans_apply, congr_mk, setCongr_mk]; congr 1; ext z; simp

/-- Inverse of `RelMappingClassGroup.congr e A` via `congr e.symm (e '' A)` and `setCongr`. -/
theorem congr_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) :
    (congr e A).symm =
      (congr e.symm (e '' A)).trans
        (setCongr (show (e.symm : Y → X) '' ((e : X → Y) '' A) = A by rw [image_image]; simp)) := by
  ext x; obtain ⟨g, rfl⟩ := mk_surjective (e '' A) x
  rw [congr_symm_mk, MulEquiv.trans_apply, congr_mk, setCongr_mk]

/-- Monotone subset-forgetting homomorphism $\mathrm{Mod}(X, B) \to^* \mathrm{Mod}(X, A)$. -/
noncomputable def forget {X : Type*} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B) :
    RelMappingClassGroup X B →* RelMappingClassGroup X A :=
  QuotientGroup.map (relIsotopyIdentitySubgroup X B) (relIsotopyIdentitySubgroup X A)
    (Subgroup.inclusion (fixingSubgroup_antitone (X ≃ₜ X) X hAB))
    (fun _ ⟨Φ, hfst, hfix, h0, h1⟩ ↦ ⟨Φ, hfst, fun t a ha ↦ hfix t a (hAB ha), h0, h1⟩)

/-- Definitional unfolding of `RelMappingClassGroup.forget`. -/
theorem forget_def {X : Type*} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B) :
    forget hAB =
      QuotientGroup.map (relIsotopyIdentitySubgroup X B) (relIsotopyIdentitySubgroup X A)
        (Subgroup.inclusion (fixingSubgroup_antitone (X ≃ₜ X) X hAB))
        (fun _ ⟨Φ, hfst, hfix, h0, h1⟩ ↦
          ⟨Φ, hfst, fun t a ha ↦ hfix t a (hAB ha), h0, h1⟩) := by rfl

/-- Evaluation of `RelMappingClassGroup.forget hAB` on a relative mapping class `mk f`. -/
@[simp, grind =] theorem forget_mk {X : Type*} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    (f : fixingSubgroup (X ≃ₜ X) B) :
    forget hAB (mk f) = mk ⟨f.val, fixingSubgroup_antitone (X ≃ₜ X) X hAB f.property⟩ := by
  rw [forget_def, mk_def, mk_def]; rfl

/-- Forgetting along `Subset.rfl : A ⊆ A` is the identity homomorphism. -/
@[simp] theorem forget_refl {X : Type*} [TopologicalSpace X] (A : Set X) :
    forget (Subset.rfl : A ⊆ A) = MonoidHom.id (RelMappingClassGroup X A) := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := mk_surjective A x; rw [forget_mk, MonoidHom.id_apply]

/-- Functoriality of subset forgetting along nested inclusions `A ⊆ B` and `B ⊆ C`. -/
@[simp] theorem forget_comp {X : Type*} [TopologicalSpace X] {A B C : Set X}
    (hAB : A ⊆ B) (hBC : B ⊆ C) :
    (forget hAB).comp (forget hBC) = forget (hAB.trans hBC) := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := mk_surjective C x; rw [MonoidHom.comp_apply, forget_mk, forget_mk, forget_mk]

/-- Forgetful group homomorphism $\mathrm{Mod}(X, A) \to^* \mathrm{Mod}^\pm(X)$. -/
noncomputable def toMappingClassGroup {X : Type*} [TopologicalSpace X] (A : Set X) :
    RelMappingClassGroup X A →* MappingClassGroup X :=
  QuotientGroup.map (relIsotopyIdentitySubgroup X A) (isotopyIdentitySubgroup X)
    (fixingSubgroup (X ≃ₜ X) A).subtype
    (fun _ hf ↦ coe_mem_isotopyIdentitySubgroup_of_mem_relIsotopyIdentitySubgroup hf)

/-- Definitional unfolding of `RelMappingClassGroup.toMappingClassGroup`. -/
theorem toMappingClassGroup_def {X : Type*} [TopologicalSpace X] (A : Set X) :
    toMappingClassGroup A =
      QuotientGroup.map (relIsotopyIdentitySubgroup X A) (isotopyIdentitySubgroup X)
        (fixingSubgroup (X ≃ₜ X) A).subtype
        (fun _ hf ↦ coe_mem_isotopyIdentitySubgroup_of_mem_relIsotopyIdentitySubgroup hf) := by rfl

/-- Evaluation of `RelMappingClassGroup.toMappingClassGroup A` on a relative mapping class. -/
@[simp, grind =] theorem toMappingClassGroup_mk {X : Type*} [TopologicalSpace X] {A : Set X}
    (f : fixingSubgroup (X ≃ₜ X) A) :
    toMappingClassGroup A (mk f) = MappingClassGroup.mk (f : X ≃ₜ X) := by
  rw [toMappingClassGroup_def, mk_def, MappingClassGroup.mk_def]; rfl

/-- Compatibility of `toMappingClassGroup` with `forget`. -/
@[simp] theorem toMappingClassGroup_comp_forget {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hAB : A ⊆ B) : (toMappingClassGroup A).comp (forget hAB) = toMappingClassGroup B := by
  refine MonoidHom.ext fun x ↦ ?_; obtain ⟨f, rfl⟩ := mk_surjective B x
  rw [MonoidHom.comp_apply, forget_mk, toMappingClassGroup_mk, toMappingClassGroup_mk]

/-- At `A = ∅`, `toMappingClassGroup ∅` agrees with `relMappingClassGroupEmptyMulEquiv X`. -/
@[simp] theorem toMappingClassGroup_empty (X : Type*) [TopologicalSpace X] :
    toMappingClassGroup (∅ : Set X) = (relMappingClassGroupEmptyMulEquiv X).toMonoidHom := by
  refine MonoidHom.ext fun x ↦ ?_; obtain ⟨f, rfl⟩ := mk_surjective (∅ : Set X) x
  rw [toMappingClassGroup_mk, MulEquiv.coe_toMonoidHom, relMappingClassGroupEmptyMulEquiv_apply]

/-- `toMappingClassGroup A` factors through `forget (empty_subset A)`. -/
theorem toMappingClassGroup_eq_emptyMulEquiv_comp_forget {X : Type*} [TopologicalSpace X]
    (A : Set X) :
    toMappingClassGroup A =
      (relMappingClassGroupEmptyMulEquiv X).toMonoidHom.comp (forget (empty_subset A)) := by
  rw [← toMappingClassGroup_empty, toMappingClassGroup_comp_forget]
end RelMappingClassGroup

namespace MappingClassGroup
/-- Extended transport isomorphism $e_* : \mathrm{Mod}^\pm(X) \simeq^* \mathrm{Mod}^\pm(Y)$. -/
noncomputable def congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    MappingClassGroup X ≃* MappingClassGroup Y :=
  QuotientGroup.congr (isotopyIdentitySubgroup X) (isotopyIdentitySubgroup Y)
    (homeoCongr e) (map_homeoCongr_isotopyIdentitySubgroup e)

/-- Evaluation of `MappingClassGroup.congr e` on a mapping class `mk f`. -/
@[simp, grind =] theorem congr_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (f : X ≃ₜ X) : congr e (mk f) = mk (homeoCongr e f) := by
  rw [congr, mk_def, mk_def]; rfl

/-- Transport along `Homeomorph.refl X` is the identity automorphism on `MappingClassGroup X`. -/
@[simp] theorem congr_refl (X : Type*) [TopologicalSpace X] :
    congr (Homeomorph.refl X) = MulEquiv.refl (MappingClassGroup X) := by
  ext x; obtain ⟨f, rfl⟩ := mk_surjective X x; simp

/-- Transport on extended mapping class groups preserves composition of homeomorphisms. -/
@[simp] theorem congr_trans {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) := by
  ext x; obtain ⟨f, rfl⟩ := mk_surjective X x; simp

/-- Transport along `e.symm` is the inverse isomorphism `(congr e).symm`. -/
@[simp, grind =] theorem congr_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : (congr e).symm = congr e.symm := by
  ext x; obtain ⟨g, rfl⟩ := mk_surjective Y x; apply (congr e).injective
  rw [MulEquiv.apply_symm_apply, ← MulEquiv.trans_apply, ← congr_trans, e.symm_trans_self,
    congr_refl, MulEquiv.refl_apply]

/-- Naturality of `RelMappingClassGroup.toMappingClassGroup` under homeomorphism transport `e`. -/
theorem congr_toMappingClassGroup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) (x : RelMappingClassGroup X A) :
    congr e (RelMappingClassGroup.toMappingClassGroup A x) =
      RelMappingClassGroup.toMappingClassGroup (e '' A) (RelMappingClassGroup.congr e A x) := by
  obtain ⟨f, rfl⟩ := RelMappingClassGroup.mk_surjective A x
  rw [RelMappingClassGroup.toMappingClassGroup_mk, congr_mk, RelMappingClassGroup.congr_mk,
    RelMappingClassGroup.toMappingClassGroup_mk]
end MappingClassGroup
end TransportAndForget
end Homeomorph

/-! ### 3. Homological Orientation Character and Oriented Mapping Class Groups -/

namespace TauCeti
namespace HomologicalOrientation

private lemma index_ker_units_int_le_two {G : Type*} [Group G] (φ : G →* ℤˣ) :
    φ.ker.index ≤ 2 := by
  rw [Subgroup.index_ker]
  refine (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ?_
  rw [Nat.card_eq_fintype_card]; decide

private lemma index_ker_units_int_eq_two_iff {G : Type*} [Group G] (φ : G →* ℤˣ) :
    φ.ker.index = 2 ↔ ∃ g : G, φ g = -1 := by
  constructor
  · intro hcard; by_contra! hno
    have hbot : φ.range = ⊥ := by
      ext u; rw [Subgroup.mem_bot]
      refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hu ↦ hu ▸ one_mem φ.range⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · rfl
      · exact (hno g hg).elim
    rw [Subgroup.index_ker, hbot] at hcard
    have h1 : Nat.card (⊥ : Subgroup ℤˣ) = 1 := Nat.card_unique; omega
  · rintro ⟨g, hg⟩
    have htop : φ.range = ⊤ := by
      ext u; simp only [Subgroup.mem_top, iff_true]
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact one_mem φ.range
      · exact ⟨g, hg⟩
    rw [Subgroup.index_ker, htop, Nat.card_congr Subgroup.topEquiv.toEquiv,
      Nat.card_eq_fintype_card]; decide

private lemma sq_mem_ker_units_int {G : Type*} [Group G] (φ : G →* ℤˣ) (g : G) :
    g ^ 2 ∈ φ.ker := by
  rw [MonoidHom.mem_ker, map_pow]
  rcases Int.units_eq_one_or (φ g) with h | h <;> rw [h] <;> decide

section NegDegree
variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hE : Module.finrank ℝ E = n)
/-- Reversing `o` in both domain and codomain leaves `o.degree o hE f` unchanged. -/
theorem degree_self_neg (f : C(M, M)) : (-o).degree (-o) hE f = o.degree o hE f := by
  rw [degree_neg_left o (-o) hE hE f, degree_neg_right o o hE hE f, neg_neg]
end NegDegree

section OrientationCharacter
variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hE : Module.finrank ℝ E = n)

/-- On a compact connected oriented manifold `M`, `degree` is multiplicative on `M ≃ₜ M`. -/
theorem degree_homeomorph_mul (f g : M ≃ₜ M) :
    o.degree o hE (f * g).toContinuousMap =
      o.degree o hE f.toContinuousMap * o.degree o hE g.toContinuousMap := by
  have hc : (f * g).toContinuousMap = f.toContinuousMap.comp g.toContinuousMap := rfl
  rw [hc]; exact o.degree_comp o o hE hE hE f.continuous.isProperMap g.continuous.isProperMap

/-- Every `f : M ≃ₜ M` of a compact connected oriented manifold has degree `1` or `-1`. -/
theorem degree_homeomorph_eq_one_or_neg_one (f : M ≃ₜ M) :
    o.degree o hE f.toContinuousMap = 1 ∨ o.degree o hE f.toContinuousMap = -1 := by
  rw [← Int.isUnit_iff]
  refine ⟨⟨o.degree o hE f.toContinuousMap, o.degree o hE f⁻¹.toContinuousMap, ?_, ?_⟩, rfl⟩
  · rw [← o.degree_homeomorph_mul hE f f⁻¹, mul_inv_cancel]; exact o.degree_id hE
  · rw [← o.degree_homeomorph_mul hE f⁻¹ f, inv_mul_cancel]; exact o.degree_id hE

/-- The *homeomorphism orientation character* `(M ≃ₜ M) →* ℤˣ` via unit homological degree. -/
noncomputable def homeomorphOrientationHom : (M ≃ₜ M) →* ℤˣ where
  toFun f :=
    ⟨o.degree o hE f.toContinuousMap, o.degree o hE f⁻¹.toContinuousMap,
      (o.degree_homeomorph_mul hE f f⁻¹).symm.trans (by rw [mul_inv_cancel]; exact o.degree_id hE),
      (o.degree_homeomorph_mul hE f⁻¹ f).symm.trans (by rw [inv_mul_cancel]; exact o.degree_id hE)⟩
  map_one' := Units.ext (o.degree_id hE)
  map_mul' f g := Units.ext (o.degree_homeomorph_mul hE f g)

/-- The integer sign of `homeomorphOrientationHom o hE f` equals its homological degree. -/
@[simp, grind =] theorem coe_homeomorphOrientationHom_apply (f : M ≃ₜ M) :
    ((homeomorphOrientationHom o hE f : ℤˣ) : ℤ) = o.degree o hE f.toContinuousMap := by rfl

/-- `homeomorphOrientationHom` is invariant under reversing the orientation `o ↦ -o`. -/
@[simp] theorem homeomorphOrientationHom_neg :
    homeomorphOrientationHom (-o) hE = homeomorphOrientationHom o hE :=
  MonoidHom.ext fun f ↦ Units.ext (o.degree_self_neg hE f.toContinuousMap)

/-- Any self-homeomorphism homotopic from `ContinuousMap.id M` has orientation sign `1`. -/
theorem homeomorphOrientationHom_eq_one_of_homotopic_id {f : M ≃ₜ M}
    (hf : (ContinuousMap.id M).Homotopic f.toContinuousMap) :
    homeomorphOrientationHom o hE f = 1 := by
  obtain ⟨H⟩ := hf; apply Units.ext
  rw [coe_homeomorphOrientationHom_apply, Units.val_one,
    ← o.degree_eq_of_homotopy o hE hE H H.continuous.isProperMap, o.degree_id hE]

/-- `Homeomorph.isotopyIdentitySubgroup M` lies in `(homeomorphOrientationHom o hE).ker`. -/
theorem isotopyIdentitySubgroup_le_ker_homeomorphOrientationHom :
    Homeomorph.isotopyIdentitySubgroup M ≤ (homeomorphOrientationHom o hE).ker :=
  fun _ hf ↦ homeomorphOrientationHom_eq_one_of_homotopic_id o hE
    (Homeomorph.homotopic_id_of_mem_isotopyIdentitySubgroup hf)

/-- Restriction of `homeomorphOrientationHom` to `fixingSubgroup (M ≃ₜ M) A`. -/
noncomputable def relHomeomorphOrientationHom (A : Set M) : fixingSubgroup (M ≃ₜ M) A →* ℤˣ :=
  (homeomorphOrientationHom o hE).comp (fixingSubgroup (M ≃ₜ M) A).subtype

/-- Definitional unfolding of `relHomeomorphOrientationHom`. -/
theorem relHomeomorphOrientationHom_def (A : Set M) :
    relHomeomorphOrientationHom o hE A =
      (homeomorphOrientationHom o hE).comp (fixingSubgroup (M ≃ₜ M) A).subtype := by rfl

/-- The underlying integer sign of `relHomeomorphOrientationHom o hE A f` equals its degree. -/
@[simp, grind =] theorem coe_relHomeomorphOrientationHom_apply {A : Set M}
    (f : fixingSubgroup (M ≃ₜ M) A) :
    ((relHomeomorphOrientationHom o hE A f : ℤˣ) : ℤ) =
      o.degree o hE (f : M ≃ₜ M).toContinuousMap := by rfl

/-- `relIsotopyIdentitySubgroup M A` lies in `(relHomeomorphOrientationHom o hE A).ker`. -/
theorem relIsotopyIdentitySubgroup_le_ker_relHomeomorphOrientationHom (A : Set M) :
    Homeomorph.relIsotopyIdentitySubgroup M A ≤ (relHomeomorphOrientationHom o hE A).ker :=
  fun _ hf ↦ isotopyIdentitySubgroup_le_ker_homeomorphOrientationHom o hE
    (Homeomorph.coe_mem_isotopyIdentitySubgroup_of_mem_relIsotopyIdentitySubgroup hf)

/-- Orientation character $\varepsilon_{\mathfrak{o}} : \mathrm{Mod}^\pm(M) \to^* \{\pm 1\}$. -/
noncomputable def mappingClassOrientationHom : Homeomorph.MappingClassGroup M →* ℤˣ :=
  QuotientGroup.lift (Homeomorph.isotopyIdentitySubgroup M) (homeomorphOrientationHom o hE)
    (isotopyIdentitySubgroup_le_ker_homeomorphOrientationHom o hE)

/-- Definitional unfolding of `mappingClassOrientationHom`. -/
theorem mappingClassOrientationHom_def :
    mappingClassOrientationHom o hE =
      QuotientGroup.lift (Homeomorph.isotopyIdentitySubgroup M) (homeomorphOrientationHom o hE)
        (isotopyIdentitySubgroup_le_ker_homeomorphOrientationHom o hE) := by rfl

/-- Evaluation of `mappingClassOrientationHom` on a mapping class `mk f`. -/
@[simp, grind =] theorem mappingClassOrientationHom_mk (f : M ≃ₜ M) :
    mappingClassOrientationHom o hE (Homeomorph.MappingClassGroup.mk f) =
      homeomorphOrientationHom o hE f := by
  rw [mappingClassOrientationHom_def, Homeomorph.MappingClassGroup.mk_def]; rfl

/-- Relative orientation character $\varepsilon_{\mathfrak{o}, A}$ on `RelMappingClassGroup M A`. -/
noncomputable def relMappingClassOrientationHom (A : Set M) :
    Homeomorph.RelMappingClassGroup M A →* ℤˣ :=
  QuotientGroup.lift (Homeomorph.relIsotopyIdentitySubgroup M A)
    (relHomeomorphOrientationHom o hE A)
    (relIsotopyIdentitySubgroup_le_ker_relHomeomorphOrientationHom o hE A)

/-- Definitional unfolding of `relMappingClassOrientationHom`. -/
theorem relMappingClassOrientationHom_def (A : Set M) :
    relMappingClassOrientationHom o hE A =
      QuotientGroup.lift (Homeomorph.relIsotopyIdentitySubgroup M A)
        (relHomeomorphOrientationHom o hE A)
        (relIsotopyIdentitySubgroup_le_ker_relHomeomorphOrientationHom o hE A) := by rfl

/-- Evaluation of `relMappingClassOrientationHom` on a relative mapping class `mk f`. -/
@[simp, grind =] theorem relMappingClassOrientationHom_mk {A : Set M}
    (f : fixingSubgroup (M ≃ₜ M) A) :
    relMappingClassOrientationHom o hE A (Homeomorph.RelMappingClassGroup.mk f) =
      homeomorphOrientationHom o hE (f : M ≃ₜ M) := by
  rw [relMappingClassOrientationHom_def, Homeomorph.RelMappingClassGroup.mk_def]; rfl

/-- `relMappingClassOrientationHom` factors through `toMappingClassGroup A`. -/
theorem relMappingClassOrientationHom_eq_comp_toMappingClassGroup (A : Set M) :
    relMappingClassOrientationHom o hE A =
      (mappingClassOrientationHom o hE).comp
        (Homeomorph.RelMappingClassGroup.toMappingClassGroup A) := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := Homeomorph.RelMappingClassGroup.mk_surjective A x
  rw [MonoidHom.comp_apply, Homeomorph.RelMappingClassGroup.toMappingClassGroup_mk,
    relMappingClassOrientationHom_mk, mappingClassOrientationHom_mk]

/-- Reversing `o ↦ -o` leaves `mappingClassOrientationHom` unchanged. -/
@[simp] theorem mappingClassOrientationHom_neg :
    mappingClassOrientationHom (-o) hE = mappingClassOrientationHom o hE := by
  refine MonoidHom.ext fun x ↦ ?_; obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective M x
  simp

/-- Reversing `o ↦ -o` leaves `relMappingClassOrientationHom` unchanged. -/
@[simp] theorem relMappingClassOrientationHom_neg (A : Set M) :
    relMappingClassOrientationHom (-o) hE A = relMappingClassOrientationHom o hE A := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := Homeomorph.RelMappingClassGroup.mk_surjective A x; simp

/-- The *oriented mapping class subgroup* $\mathrm{Mod}^+(M) = \ker(\varepsilon_{\mathfrak{o}})$. -/
noncomputable def orientedMappingClassSubgroup : Subgroup (Homeomorph.MappingClassGroup M) :=
  (mappingClassOrientationHom o hE).ker

/-- Definitional unfolding of `orientedMappingClassSubgroup`. -/
theorem orientedMappingClassSubgroup_def :
    orientedMappingClassSubgroup o hE = (mappingClassOrientationHom o hE).ker := by rfl

/-- Membership criterion for `orientedMappingClassSubgroup`. -/
@[simp, grind =] theorem mem_orientedMappingClassSubgroup_iff {x : Homeomorph.MappingClassGroup M} :
    x ∈ orientedMappingClassSubgroup o hE ↔ mappingClassOrientationHom o hE x = 1 := by rfl

/-- `[f]` lies in `orientedMappingClassSubgroup` iff `o.degree o hE f = 1`. -/
theorem mk_mem_orientedMappingClassSubgroup_iff {f : M ≃ₜ M} :
    Homeomorph.MappingClassGroup.mk f ∈ orientedMappingClassSubgroup o hE ↔
      o.degree o hE f.toContinuousMap = 1 := by
  rw [mem_orientedMappingClassSubgroup_iff, mappingClassOrientationHom_mk, Units.ext_iff,
    coe_homeomorphOrientationHom_apply, Units.val_one]

/-- `orientedMappingClassSubgroup` is normal in `MappingClassGroup M`. -/
instance instNormalOrientedMappingClassSubgroup :
    (orientedMappingClassSubgroup o hE).Normal := (mappingClassOrientationHom o hE).normal_ker

/-- Oriented relative subgroup $\mathrm{Mod}^+(M, A) = \ker(\varepsilon_{\mathfrak{o}, A})$. -/
noncomputable def orientedRelMappingClassSubgroup (A : Set M) :
    Subgroup (Homeomorph.RelMappingClassGroup M A) := (relMappingClassOrientationHom o hE A).ker

/-- Definitional unfolding of `orientedRelMappingClassSubgroup`. -/
theorem orientedRelMappingClassSubgroup_def (A : Set M) :
    orientedRelMappingClassSubgroup o hE A = (relMappingClassOrientationHom o hE A).ker := by rfl

/-- Membership criterion for `orientedRelMappingClassSubgroup`. -/
@[simp, grind =] theorem mem_orientedRelMappingClassSubgroup_iff {A : Set M}
    {x : Homeomorph.RelMappingClassGroup M A} :
    x ∈ orientedRelMappingClassSubgroup o hE A ↔
      relMappingClassOrientationHom o hE A x = 1 := by rfl

/-- `[f]_A` lies in `orientedRelMappingClassSubgroup` iff `o.degree o hE f = 1`. -/
theorem mk_mem_orientedRelMappingClassSubgroup_iff {A : Set M}
    {f : fixingSubgroup (M ≃ₜ M) A} :
    Homeomorph.RelMappingClassGroup.mk f ∈ orientedRelMappingClassSubgroup o hE A ↔
      o.degree o hE (f : M ≃ₜ M).toContinuousMap = 1 := by
  rw [mem_orientedRelMappingClassSubgroup_iff, relMappingClassOrientationHom_mk, Units.ext_iff,
    coe_homeomorphOrientationHom_apply, Units.val_one]

/-- `orientedRelMappingClassSubgroup` is normal in `RelMappingClassGroup M A`. -/
instance instNormalOrientedRelMappingClassSubgroup (A : Set M) :
    (orientedRelMappingClassSubgroup o hE A).Normal :=
  (relMappingClassOrientationHom o hE A).normal_ker

/-- `orientedMappingClassSubgroup` is independent of reversing `o ↦ -o`. -/
@[simp] theorem orientedMappingClassSubgroup_neg :
    orientedMappingClassSubgroup (-o) hE = orientedMappingClassSubgroup o hE := by
  rw [orientedMappingClassSubgroup_def, orientedMappingClassSubgroup_def,
    mappingClassOrientationHom_neg]

/-- `orientedRelMappingClassSubgroup` is independent of reversing `o ↦ -o`. -/
@[simp] theorem orientedRelMappingClassSubgroup_neg (A : Set M) :
    orientedRelMappingClassSubgroup (-o) hE A = orientedRelMappingClassSubgroup o hE A := by
  rw [orientedRelMappingClassSubgroup_def, orientedRelMappingClassSubgroup_def,
    relMappingClassOrientationHom_neg]

/-- Every square `x ^ 2` in `MappingClassGroup M` lies in `orientedMappingClassSubgroup`. -/
theorem sq_mem_orientedMappingClassSubgroup (x : Homeomorph.MappingClassGroup M) :
    x ^ 2 ∈ orientedMappingClassSubgroup o hE :=
  sq_mem_ker_units_int (mappingClassOrientationHom o hE) x

/-- Every square `x ^ 2` in `RelMappingClassGroup M A` lies in `orientedRelMappingClassSubgroup`. -/
theorem sq_mem_orientedRelMappingClassSubgroup {A : Set M}
    (x : Homeomorph.RelMappingClassGroup M A) :
    x ^ 2 ∈ orientedRelMappingClassSubgroup o hE A :=
  sq_mem_ker_units_int (relMappingClassOrientationHom o hE A) x

/-- `orientedMappingClassSubgroup` has index at most `2` in `MappingClassGroup M`. -/
theorem index_orientedMappingClassSubgroup_le_two :
    (orientedMappingClassSubgroup o hE).index ≤ 2 :=
  index_ker_units_int_le_two (mappingClassOrientationHom o hE)

/-- `orientedRelMappingClassSubgroup` has index at most `2` in `RelMappingClassGroup M A`. -/
theorem index_orientedRelMappingClassSubgroup_le_two (A : Set M) :
    (orientedRelMappingClassSubgroup o hE A).index ≤ 2 :=
  index_ker_units_int_le_two (relMappingClassOrientationHom o hE A)

/-- `(orientedMappingClassSubgroup o hE).index = 2` iff some `f : M ≃ₜ M` has degree `-1`. -/
theorem index_orientedMappingClassSubgroup_eq_two_iff :
    (orientedMappingClassSubgroup o hE).index = 2 ↔
      ∃ f : M ≃ₜ M, o.degree o hE f.toContinuousMap = -1 := by
  rw [orientedMappingClassSubgroup_def, index_ker_units_int_eq_two_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ⟨Homeomorph.MappingClassGroup.mk f, ?_⟩⟩
  · obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective M x
    rw [mappingClassOrientationHom_mk] at hx; exact ⟨f, congrArg Units.val hx⟩
  · rw [mappingClassOrientationHom_mk]; exact Units.ext hf

/-- `(orientedRelMappingClassSubgroup o hE A).index = 2` iff `∃ f ∈ Homeo(M, A)` of degree `-1`. -/
theorem index_orientedRelMappingClassSubgroup_eq_two_iff (A : Set M) :
    (orientedRelMappingClassSubgroup o hE A).index = 2 ↔
      ∃ f : fixingSubgroup (M ≃ₜ M) A, o.degree o hE (f : M ≃ₜ M).toContinuousMap = -1 := by
  rw [orientedRelMappingClassSubgroup_def, index_ker_units_int_eq_two_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ⟨Homeomorph.RelMappingClassGroup.mk f, ?_⟩⟩
  · obtain ⟨f, rfl⟩ := Homeomorph.RelMappingClassGroup.mk_surjective A x
    rw [relMappingClassOrientationHom_mk] at hx; exact ⟨f, congrArg Units.val hx⟩
  · rw [relMappingClassOrientationHom_mk]; exact Units.ext hf
end OrientationCharacter
end HomologicalOrientation
end TauCeti

/-! ### 4. Dehn--Nielsen--Baer Outer Action and Abelianized Hurewicz Representation -/

namespace Homeomorph
section OuterFundamentalGroup
variable {X : Type*} [TopologicalSpace X]

private lemma homeomorphMulEquiv_eq_map (f : X ≃ₜ X) (y : X) (q : FundamentalGroup X y) :
    FundamentalGroup.homeomorphMulEquiv f y q = FundamentalGroup.map f.toContinuousMap y q := by
  rw [FundamentalGroup.homeomorphMulEquiv_apply, FundamentalGroup.mapOfEq_rfl]

/-- Given `f : X ≃ₜ X` and `γ : Path x₀ (f x₀)`, transporting `f_*` back to `x₀` along `γ.symm`
defines the automorphism $\alpha_{f, \gamma} \in \mathrm{Aut}(\pi_1(X, x_0))$. -/
noncomputable def fundamentalGroupAutOfPath (f : X ≃ₜ X) {x₀ : X} (γ : Path x₀ (f x₀)) :
    MulAut (FundamentalGroup X x₀) :=
  (FundamentalGroup.homeomorphMulEquiv f x₀).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm

/-- Definitional unfolding of `fundamentalGroupAutOfPath`. -/
theorem fundamentalGroupAutOfPath_def (f : X ≃ₜ X) {x₀ : X} (γ : Path x₀ (f x₀)) :
    fundamentalGroupAutOfPath f γ =
      (FundamentalGroup.homeomorphMulEquiv f x₀).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm := by rfl

/-- Forward evaluation of `fundamentalGroupAutOfPath f γ`. -/
@[simp, grind =] theorem fundamentalGroupAutOfPath_apply (f : X ≃ₜ X) {x₀ : X}
    (γ : Path x₀ (f x₀)) (g : FundamentalGroup X x₀) :
    fundamentalGroupAutOfPath f γ g =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm
        (FundamentalGroup.homeomorphMulEquiv f x₀ g) := by rfl

/-- Inverse evaluation of `fundamentalGroupAutOfPath f γ`. -/
@[simp, grind =] theorem fundamentalGroupAutOfPath_symm_apply (f : X ≃ₜ X) {x₀ : X}
    (γ : Path x₀ (f x₀)) (g : FundamentalGroup X x₀) :
    (fundamentalGroupAutOfPath f γ).symm g =
      (FundamentalGroup.homeomorphMulEquiv f x₀).symm
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ g) := by rfl

/-- Along `Path.refl x₀`, `fundamentalGroupAutOfPath (Homeomorph.refl X)` is `1`. -/
@[simp] theorem fundamentalGroupAutOfPath_refl (x₀ : X) :
    fundamentalGroupAutOfPath (Homeomorph.refl X) (Path.refl x₀) = 1 := by
  let γ : Path x₀ ((Homeomorph.refl X) x₀) := Path.refl x₀
  change fundamentalGroupAutOfPath (Homeomorph.refl X) γ = 1
  ext g : 1; rw [fundamentalGroupAutOfPath_apply, MulAut.one_apply]
  change (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x₀)).symm
      (FundamentalGroup.homeomorphMulEquiv (Homeomorph.refl X) x₀ g) = g
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
  change (FundamentalGroup.homeomorphMulEquiv (Homeomorph.refl X) x₀) g = g
  rw [FundamentalGroup.homeomorphMulEquiv_apply]; exact FundamentalGroup.mapOfEq_id rfl g

/-- Multiplicativity of `fundamentalGroupAutOfPath` along concatenated basepoint paths. -/
theorem fundamentalGroupAutOfPath_mul (f g : X ≃ₜ X) {x₀ : X}
    (γf : Path x₀ (f x₀)) (γg : Path x₀ (g x₀)) :
    fundamentalGroupAutOfPath (f * g) (γf.trans (γg.map f.continuous)) =
      fundamentalGroupAutOfPath f γf * fundamentalGroupAutOfPath g γg := by
  ext p : 1
  rw [MulAut.mul_apply, fundamentalGroupAutOfPath_apply, fundamentalGroupAutOfPath_apply]
  have hfg : FundamentalGroup.homeomorphMulEquiv (f * g) x₀ p =
      FundamentalGroup.homeomorphMulEquiv f (g x₀)
        (FundamentalGroup.homeomorphMulEquiv g x₀ p) := by
    rw [homeomorphMulEquiv_eq_map, homeomorphMulEquiv_eq_map, homeomorphMulEquiv_eq_map]
    change FundamentalGroup.map (f.toContinuousMap.comp g.toContinuousMap) x₀ p = _
    rw [FundamentalGroup.map_comp, MonoidHom.comp_apply]; rfl
  let τ : Path x₀ (f (g x₀)) := γf.trans (γg.map f.continuous)
  change (FundamentalGroup.fundamentalGroupMulEquivOfPath τ).symm
      (FundamentalGroup.homeomorphMulEquiv (f * g) x₀ p) = _
  rw [hfg]
  have hτ : (FundamentalGroup.fundamentalGroupMulEquivOfPath τ).symm =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (γg.map f.continuous)).symm.trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γf).symm := by
    dsimp only [τ]; rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]; rfl
  rw [hτ, MulEquiv.trans_apply]; congr 1
  rw [fundamentalGroupAutOfPath_apply, homeomorphMulEquiv_eq_map f, homeomorphMulEquiv_eq_map f,
    ← FundamentalGroup.fundamentalGroupMulEquivOfPath_symm,
    ← FundamentalGroup.fundamentalGroupMulEquivOfPath_symm]
  have hsymm_map : (γg.map f.continuous).symm = γg.symm.map f.continuous := rfl
  rw [hsymm_map, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]; rfl

/-- Basepoint-change conjugation formula for `fundamentalGroupAutOfPath` along `δ : Path x₀ x₁`. -/
theorem fundamentalGroupAutOfPath_conj_of_path (f : X ≃ₜ X) {x₀ x₁ : X}
    (δ : Path x₀ x₁) (γ₀ : Path x₀ (f x₀)) :
    fundamentalGroupAutOfPath f ((δ.symm.trans γ₀).trans (δ.map f.continuous)) =
      MulAut.congr (FundamentalGroup.fundamentalGroupMulEquivOfPath δ)
        (fundamentalGroupAutOfPath f γ₀) := by
  ext p : 1
  rw [MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.trans_apply,
    fundamentalGroupAutOfPath_apply, fundamentalGroupAutOfPath_apply,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_symm]
  simp only [MulEquiv.symm_trans_apply, MulEquiv.symm_symm]; congr 2
  rw [homeomorphMulEquiv_eq_map f, homeomorphMulEquiv_eq_map f,
    ← FundamentalGroup.fundamentalGroupMulEquivOfPath_symm,
    ← FundamentalGroup.fundamentalGroupMulEquivOfPath_symm]
  have hsymm_map : (δ.map f.continuous).symm = δ.symm.map f.continuous := rfl
  rw [hsymm_map, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]; rfl

/-- **Path-independence in `Out(π₁(X, x₀))`** of `fundamentalGroupAutOfPath f γ`. -/
theorem outAutMk_fundamentalGroupAutOfPath_eq (f : X ≃ₜ X) {x₀ : X}
    (γ₁ γ₂ : Path x₀ (f x₀)) :
    MulAut.outAutMk (FundamentalGroup X x₀) (fundamentalGroupAutOfPath f γ₁) =
      MulAut.outAutMk (FundamentalGroup X x₀) (fundamentalGroupAutOfPath f γ₂) := by
  rw [MulAut.outAutMk_eq_iff]
  have hloop : (FundamentalGroup.fundamentalGroupMulEquivOfPath γ₁).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ₂).symm =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (γ₁.trans γ₂.symm) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm]
  have hconj := FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_conj (γ₁.trans γ₂.symm)
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₁.trans γ₂.symm)), fun g ↦ ?_⟩
  have heval := DFunLike.congr_fun (hloop.trans hconj) (fundamentalGroupAutOfPath f γ₁ g)
  rwa [MulEquiv.trans_apply, fundamentalGroupAutOfPath_apply, MulEquiv.apply_symm_apply,
    MulAut.conj_apply] at heval

/-- Along the trace path `H.evalAt x₀` of `H : (id X).Homotopy f`, `α_{f, H.evalAt x₀} = 1`. -/
theorem fundamentalGroupAutOfPath_evalAt_eq_one {f : X ≃ₜ X}
    (H : (ContinuousMap.id X).Homotopy f.toContinuousMap) (x₀ : X) :
    fundamentalGroupAutOfPath f (H.evalAt x₀) = 1 := by
  let γ : Path x₀ (f x₀) := H.evalAt x₀
  change fundamentalGroupAutOfPath f γ = 1; ext p : 1
  rw [fundamentalGroupAutOfPath_apply, MulAut.one_apply, MulEquiv.symm_apply_eq]
  have htr : FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      (FundamentalGroup.map (ContinuousMap.id X) x₀ p) =
      FundamentalGroup.map f.toContinuousMap x₀ p :=
    H.fundamentalGroupMulEquivOfPath_evalAt_map x₀ p
  have hid : FundamentalGroup.map (ContinuousMap.id X) x₀ p = p :=
    DFunLike.congr_fun (FundamentalGroup.map_id x₀) p
  rw [hid] at htr; rw [htr, homeomorphMulEquiv_eq_map]
end OuterFundamentalGroup

section PathConnectedOuterAction
variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]

/-- Homomorphism `(X ≃ₜ X) →* MulAut.OutAut (FundamentalGroup X x₀)` sending `f` to `[α_{f, γ}]`. -/
noncomputable def toOutFundamentalGroupHom (x₀ : X) :
    (X ≃ₜ X) →* MulAut.OutAut (FundamentalGroup X x₀) where
  toFun f := MulAut.outAutMk (FundamentalGroup X x₀)
    (fundamentalGroupAutOfPath f (PathConnectedSpace.somePath x₀ (f x₀)))
  map_one' := by
    rw [Homeomorph.one_def,
      outAutMk_fundamentalGroupAutOfPath_eq (Homeomorph.refl X) _ (Path.refl x₀),
      fundamentalGroupAutOfPath_refl, map_one]
  map_mul' f g := by
    let γf := PathConnectedSpace.somePath x₀ (f x₀)
    let γg := PathConnectedSpace.somePath x₀ (g x₀)
    rw [outAutMk_fundamentalGroupAutOfPath_eq (f * g) _ (γf.trans (γg.map f.continuous)),
      fundamentalGroupAutOfPath_mul, map_mul]

/-- Definitional unfolding of `toOutFundamentalGroupHom`. -/
theorem toOutFundamentalGroupHom_def (x₀ : X) (f : X ≃ₜ X) :
    toOutFundamentalGroupHom x₀ f =
      MulAut.outAutMk (FundamentalGroup X x₀)
        (fundamentalGroupAutOfPath f (PathConnectedSpace.somePath x₀ (f x₀))) := by rfl

/-- `toOutFundamentalGroupHom x₀ f = outAutMk _ (fundamentalGroupAutOfPath f γ)` for every `γ`. -/
theorem toOutFundamentalGroupHom_eq_outAutMk {x₀ : X} (f : X ≃ₜ X) (γ : Path x₀ (f x₀)) :
    toOutFundamentalGroupHom x₀ f =
      MulAut.outAutMk (FundamentalGroup X x₀) (fundamentalGroupAutOfPath f γ) :=
  outAutMk_fundamentalGroupAutOfPath_eq f _ γ

/-- Every `f : X ≃ₜ X` with `(ContinuousMap.id X).Homotopic f` maps to `1` in `Out(π₁(X, x₀))`. -/
theorem toOutFundamentalGroupHom_eq_one_of_homotopic_id {x₀ : X} {f : X ≃ₜ X}
    (hf : (ContinuousMap.id X).Homotopic f.toContinuousMap) :
    toOutFundamentalGroupHom x₀ f = 1 := by
  obtain ⟨H⟩ := hf; let γ : Path x₀ (f x₀) := H.evalAt x₀
  have h1 : fundamentalGroupAutOfPath f γ = 1 := fundamentalGroupAutOfPath_evalAt_eq_one H x₀
  rw [toOutFundamentalGroupHom_eq_outAutMk f γ, h1, map_one]

/-- If `f.toContinuousMap.Homotopic (id X)`, then `toOutFundamentalGroupHom x₀ f = 1`. -/
theorem toOutFundamentalGroupHom_eq_one_of_homotopic_id' {x₀ : X} {f : X ≃ₜ X}
    (hf : f.toContinuousMap.Homotopic (ContinuousMap.id X)) :
    toOutFundamentalGroupHom x₀ f = 1 :=
  toOutFundamentalGroupHom_eq_one_of_homotopic_id hf.symm

/-- `isotopyIdentitySubgroup X` lies in the kernel of `toOutFundamentalGroupHom x₀`. -/
theorem isotopyIdentitySubgroup_le_ker_toOutFundamentalGroupHom (x₀ : X) :
    isotopyIdentitySubgroup X ≤ (toOutFundamentalGroupHom x₀).ker :=
  fun _ hf ↦ toOutFundamentalGroupHom_eq_one_of_homotopic_id
    (homotopic_id_of_mem_isotopyIdentitySubgroup hf)

namespace MappingClassGroup
/-- Dehn--Nielsen--Baer outer representation $\Psi_{x_0}$ on `MappingClassGroup X`. -/
noncomputable def toOutFundamentalGroup (x₀ : X) :
    MappingClassGroup X →* MulAut.OutAut (FundamentalGroup X x₀) :=
  QuotientGroup.lift (isotopyIdentitySubgroup X) (toOutFundamentalGroupHom x₀)
    (isotopyIdentitySubgroup_le_ker_toOutFundamentalGroupHom x₀)

/-- Definitional unfolding of `MappingClassGroup.toOutFundamentalGroup`. -/
theorem toOutFundamentalGroup_def (x₀ : X) :
    toOutFundamentalGroup x₀ =
      QuotientGroup.lift (isotopyIdentitySubgroup X) (toOutFundamentalGroupHom x₀)
        (isotopyIdentitySubgroup_le_ker_toOutFundamentalGroupHom x₀) := by rfl

/-- Evaluation of `MappingClassGroup.toOutFundamentalGroup x₀` on `mk f`. -/
@[simp, grind =] theorem toOutFundamentalGroup_mk (x₀ : X) (f : X ≃ₜ X) :
    toOutFundamentalGroup x₀ (mk f) = toOutFundamentalGroupHom x₀ f := by
  rw [toOutFundamentalGroup_def, mk_def]; rfl

/-- Evaluating `toOutFundamentalGroup x₀` on `mk f` using any chosen path `γ : Path x₀ (f x₀)`. -/
theorem toOutFundamentalGroup_mk_eq_outAutMk {x₀ : X} (f : X ≃ₜ X) (γ : Path x₀ (f x₀)) :
    toOutFundamentalGroup x₀ (mk f) =
      MulAut.outAutMk (FundamentalGroup X x₀) (fundamentalGroupAutOfPath f γ) := by
  rw [toOutFundamentalGroup_mk, toOutFundamentalGroupHom_eq_outAutMk f γ]

/-- Basepoint-change intertwining for `toOutFundamentalGroup` along `δ : Path x₀ x₁`. -/
theorem congr_fundamentalGroupMulEquivOfPath_comp_toOutFundamentalGroup {x₀ x₁ : X}
    (δ : Path x₀ x₁) :
    (MulAut.OutAut.congr (FundamentalGroup.fundamentalGroupMulEquivOfPath δ)).toMonoidHom.comp
        (toOutFundamentalGroup x₀) = toOutFundamentalGroup x₁ := by
  refine MonoidHom.ext fun x ↦ ?_; obtain ⟨f, rfl⟩ := mk_surjective X x
  let γ₀ := PathConnectedSpace.somePath x₀ (f x₀)
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    toOutFundamentalGroup_mk_eq_outAutMk f γ₀,
    toOutFundamentalGroup_mk_eq_outAutMk f ((δ.symm.trans γ₀).trans (δ.map f.continuous)),
    fundamentalGroupAutOfPath_conj_of_path f δ γ₀, MulAut.outAutMk_apply, MulAut.outAutMk_apply,
    MulAut.OutAut.congr_mk]

/-- Pointwise form of basepoint-change intertwining for `toOutFundamentalGroup`. -/
@[simp] theorem congr_fundamentalGroupMulEquivOfPath_toOutFundamentalGroup {x₀ x₁ : X}
    (δ : Path x₀ x₁) (x : MappingClassGroup X) :
    MulAut.OutAut.congr (FundamentalGroup.fundamentalGroupMulEquivOfPath δ)
        (toOutFundamentalGroup x₀ x) = toOutFundamentalGroup x₁ x :=
  DFunLike.congr_fun (congr_fundamentalGroupMulEquivOfPath_comp_toOutFundamentalGroup δ) x

/-- Abelianized Hurewicz representation $\rho^{\mathrm{ab}}_{x_0}$ on `MappingClassGroup X`. -/
noncomputable def toAbelianizationAut (x₀ : X) :
    MappingClassGroup X →* MulAut (Group.Abelianization (FundamentalGroup X x₀)) :=
  (MulAut.OutAut.toAbelianizationAut (FundamentalGroup X x₀)).comp (toOutFundamentalGroup x₀)

/-- Definitional unfolding of `MappingClassGroup.toAbelianizationAut`. -/
theorem toAbelianizationAut_def (x₀ : X) :
    toAbelianizationAut x₀ =
      (MulAut.OutAut.toAbelianizationAut (FundamentalGroup X x₀)).comp
        (toOutFundamentalGroup x₀) := by rfl

/-- Agreement of `toAbelianizationAut x₀ (mk f)` with `abelianizationMap` and path transport. -/
@[simp, grind =] theorem toAbelianizationAut_mk_apply (x₀ : X) (f : X ≃ₜ X)
    (c : Group.Abelianization (FundamentalGroup X x₀)) :
    toAbelianizationAut x₀ (mk f) c =
      FundamentalGroup.abelianizationMulEquivOfPathConnected (f.toContinuousMap x₀) x₀
        (FundamentalGroup.abelianizationMap f.toContinuousMap x₀ c) := by
  let γ : Path x₀ (f.toContinuousMap x₀) := PathConnectedSpace.somePath x₀ (f x₀)
  rw [toAbelianizationAut_def, MonoidHom.comp_apply, toOutFundamentalGroup_mk_eq_outAutMk f γ,
    MulAut.outAutMk_apply, MulAut.OutAut.toAbelianizationAut_mk]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ c
  change (fundamentalGroupAutOfPath f γ).abelianizationCongr (Group.Abelianization.of g) =
    FundamentalGroup.abelianizationMulEquivOfPathConnected (f.toContinuousMap x₀) x₀
      (FundamentalGroup.abelianizationMap f.toContinuousMap x₀ (Group.Abelianization.of g))
  rw [FundamentalGroup.abelianizationMulEquivOfPathConnected_eq_ofPath γ.symm,
    FundamentalGroup.abelianizationMulEquivOfPath_symm,
    FundamentalGroup.abelianizationMap_of,
    FundamentalGroup.abelianizationMulEquivOfPath_symm_of,
    Group.abelianizationCongr_of, fundamentalGroupAutOfPath_apply, homeomorphMulEquiv_eq_map]; rfl

/-- Homomorphism-level agreement of `toAbelianizationAut x₀ (mk f)`. -/
theorem toAbelianizationAut_mk_toMonoidHom (x₀ : X) (f : X ≃ₜ X) :
    (toAbelianizationAut x₀ (mk f)).toMonoidHom =
      (FundamentalGroup.abelianizationMulEquivOfPathConnected
          (f.toContinuousMap x₀) x₀).toMonoidHom.comp
        (FundamentalGroup.abelianizationMap f.toContinuousMap x₀) :=
  MonoidHom.ext (toAbelianizationAut_mk_apply x₀ f)

/-- Basepoint-change intertwining for `toAbelianizationAut`. -/
theorem congr_abelianizationMulEquivOfPathConnected_toAbelianizationAut
    (x₀ x₁ : X) (x : MappingClassGroup X) :
    MulAut.congr (FundamentalGroup.abelianizationMulEquivOfPathConnected x₀ x₁)
        (toAbelianizationAut x₀ x) = toAbelianizationAut x₁ x := by
  obtain ⟨f, rfl⟩ := mk_surjective X x; ext c
  rw [MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.trans_apply]
  let δ := PathConnectedSpace.somePath x₀ x₁
  rw [FundamentalGroup.abelianizationMulEquivOfPathConnected_symm,
    toAbelianizationAut_mk_apply, toAbelianizationAut_mk_apply,
    FundamentalGroup.abelianizationMulEquivOfPathConnected_trans_apply,
    FundamentalGroup.abelianizationMulEquivOfPathConnected_eq_ofPath δ.symm,
    FundamentalGroup.abelianizationMap_abelianizationMulEquivOfPath,
    ← FundamentalGroup.abelianizationMulEquivOfPathConnected_eq_ofPath
      (δ.symm.map f.toContinuousMap.continuous),
    FundamentalGroup.abelianizationMulEquivOfPathConnected_trans_apply]
end MappingClassGroup
end PathConnectedOuterAction

/-! ### 5. Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

private lemma eq_of_ambientIsotopy_discrete {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    (Φ : TauCeti.AmbientIsotopy Y) (y : Y) : Φ.finalHomeomorph y = y := by
  have hcont : Continuous (fun t : I ↦ Φ.toContinuousMap (t, y)) :=
    Φ.continuous.comp (continuous_id.prodMk continuous_const)
  have hloc : IsLocallyConstant (fun t : I ↦ Φ.toContinuousMap (t, y)) :=
    (IsLocallyConstant.of_discrete id).comp_continuous hcont
  have heq := hloc.apply_eq_of_preconnectedSpace (1 : I) 0
  rw [← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply] at heq
  exact heq.trans (Φ.map_zero_left y)

/-- Self-homeomorphism of discrete `Bool` swapping `true` and `false`. -/
def boolSwapHomeomorph : Bool ≃ₜ Bool :=
  { Equiv.swap true false with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

/-- Definitional unfolding of `boolSwapHomeomorph`. -/
theorem boolSwapHomeomorph_def :
    (boolSwapHomeomorph : Bool → Bool) = Equiv.swap true false := by rfl

/-- Evaluation of `boolSwapHomeomorph` at a boolean value. -/
@[simp, grind =] theorem boolSwapHomeomorph_apply (b : Bool) :
    boolSwapHomeomorph b = Equiv.swap true false b := by rfl

/-- `boolSwapHomeomorph` is its own inverse homeomorphism. -/
@[simp] theorem boolSwapHomeomorph_symm : boolSwapHomeomorph.symm = boolSwapHomeomorph := by
  ext b; cases b <;> rfl

/-- `boolSwapHomeomorph` does not belong to `isotopyIdentitySubgroup Bool`. -/
theorem boolSwapHomeomorph_notMem_isotopyIdentitySubgroup :
    boolSwapHomeomorph ∉ isotopyIdentitySubgroup Bool := by
  rintro ⟨Φ, hΦ⟩
  have heq := eq_of_ambientIsotopy_discrete Φ true
  rw [hΦ] at heq; exact Bool.noConfusion heq

/-- Positive and negative membership witnesses on `Bool` for `isotopyIdentitySubgroup Bool`. -/
theorem refl_mem_and_boolSwap_notMem_isotopyIdentitySubgroup :
    Homeomorph.refl Bool ∈ isotopyIdentitySubgroup Bool ∧
      boolSwapHomeomorph ∉ isotopyIdentitySubgroup Bool :=
  ⟨one_mem _, boolSwapHomeomorph_notMem_isotopyIdentitySubgroup⟩

/-- `MappingClassGroup Bool` is nontrivial, witnessed by `[boolSwapHomeomorph] ≠ 1`. -/
instance instNontrivialMappingClassGroupBool : Nontrivial (MappingClassGroup Bool) :=
  ⟨⟨MappingClassGroup.mk boolSwapHomeomorph, 1,
    mt MappingClassGroup.mk_eq_one_iff.mp boolSwapHomeomorph_notMem_isotopyIdentitySubgroup⟩⟩

/-- Unit shift `Homeomorph.addRight (1 : ℤ)` does not belong to `isotopyIdentitySubgroup ℤ`. -/
theorem addRight_one_notMem_isotopyIdentitySubgroup_int :
    Homeomorph.addRight (1 : ℤ) ∉ isotopyIdentitySubgroup ℤ := by
  rintro ⟨Φ, hΦ⟩
  have heq := eq_of_ambientIsotopy_discrete Φ (0 : ℤ)
  rw [hΦ] at heq; exact Int.one_ne_zero heq

/-- `MappingClassGroup ℤ` is nontrivial, witnessed by `[Homeomorph.addRight 1] ≠ 1`. -/
instance instNontrivialMappingClassGroupInt : Nontrivial (MappingClassGroup ℤ) :=
  ⟨⟨MappingClassGroup.mk (Homeomorph.addRight (1 : ℤ)), 1,
    mt MappingClassGroup.mk_eq_one_iff.mp addRight_one_notMem_isotopyIdentitySubgroup_int⟩⟩

/-- `RelMappingClassGroup CompactAnnulus annulusBoundary` is nontrivial via `annulusTwist 1`. -/
instance instNontrivialRelMappingClassGroupCompactAnnulus :
    Nontrivial (RelMappingClassGroup TopologicalSpace.CompactAnnulus
      TopologicalSpace.annulusBoundary) :=
  TopologicalSpace.nontrivial_relMappingClassGroup_compactAnnulus

end Witnesses
end Homeomorph
