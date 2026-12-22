module

public import PaperLib.GroupTheory.Amenable.Elementary
public import PaperLib.GroupTheory.Geometric.WreathProduct.Basic

import TauCeti.GroupTheory.Amenable.DirectedUnion
import TauCeti.GroupTheory.Amenable.Extension
import TauCeti.GroupTheory.Amenable.FreeGroup
import TauCeti.GroupTheory.Amenable.Prod

/-!
# Amenability, Følner Sets, and Elementary Amenability of Restricted Wreath Products

This module develops amenability (`TauCeti.Amenable`), counting-measure Følner sets
(`TauCeti.HasFoelnerSets`), and Day's elementary amenability (`Group.IsElementaryAmenable`) for
restricted direct products (`RestrictedBase A I`), permutational restricted wreath products
(`RestrictedWreathProduct A Γ I`), and standard restricted wreath products
(`StandardRestrictedWreathProduct A Γ`).

The base group `RestrictedBase A I` is exhausted by the finite-support subgroups
`{f | f.support ⊆ s}` (`s : Finset I`), each isomorphic to the finite product `s → A`; this
yields `TauCeti.Amenable.restrictedBase` via `TauCeti.Amenable.of_forall_finset_subset_range`,
`TauCeti.HasFoelnerSets.restrictedBase`, and `Group.IsElementaryAmenable.restrictedBase` (via a
universe-lifting permanence lemma `Group.IsElementaryAmenable.ulift`). Applying the split exact
sequence `1 → RestrictedBase A I → RestrictedWreathProduct A Γ I → Γ → 1` together with
`TauCeti.Amenable.of_ker_le_range` and `Group.IsElementaryAmenable.of_ker_le_range` establishes
amenability, Følner sets, and elementary amenability for `RestrictedWreathProduct A Γ I` and
`StandardRestrictedWreathProduct A Γ`. Conversely, when `I` is nonempty, `A` and `Γ` embed
injectively into `RestrictedWreathProduct A Γ I`, giving exact equivalences
`TauCeti.hasFoelnerSets_restrictedWreathProduct_iff` and
`TauCeti.hasFoelnerSets_standardRestrictedWreathProduct_iff`.

We specialize to `(Fin d → Multiplicative ℤ) ≀ Λ` for nilpotent `Λ`, and exhibit `[Nontrivial]`
witnesses on the lamplighter group `(ℤ/2ℤ) ≀ ℤ` (positive) and `ℤ ≀ F₂` (negative).

## Main declarations

* `TauCeti.Amenable.restrictedBase`, `TauCeti.HasFoelnerSets.restrictedBase`,
  `Group.IsElementaryAmenable.ulift`, `Group.IsElementaryAmenable.restrictedBase`.
* `TauCeti.Amenable.restrictedWreathProduct`, `TauCeti.Amenable.standardRestrictedWreathProduct`,
  `TauCeti.HasFoelnerSets.restrictedWreathProduct`,
  `TauCeti.HasFoelnerSets.standardRestrictedWreathProduct`,
  `TauCeti.hasFoelnerSets_restrictedWreathProduct_iff`,
  `TauCeti.hasFoelnerSets_standardRestrictedWreathProduct_iff`,
  `TauCeti.hasFoelnerSets_restrictedWreathProduct_iff_of_isEmpty`,
  `TauCeti.amenable_restrictedWreathProduct_iff`,
  `TauCeti.amenable_standardRestrictedWreathProduct_iff`.
* `Group.IsElementaryAmenable.restrictedWreathProduct`,
  `Group.IsElementaryAmenable.standardRestrictedWreathProduct`,
  `Group.isElementaryAmenable_restrictedWreathProduct_iff`,
  `Group.isElementaryAmenable_standardRestrictedWreathProduct_iff`.
* `Group.IsElementaryAmenable.standardRestrictedWreathProduct_fin_int`,
  `TauCeti.HasFoelnerSets.standardRestrictedWreathProduct_fin_int`,
  `TauCeti.Amenable.standardRestrictedWreathProduct_fin_int`.
* `StandardRestrictedWreathProduct.lamplighter_infinite`,
  `StandardRestrictedWreathProduct.lamplighter_isElementaryAmenable`,
  `StandardRestrictedWreathProduct.lamplighter_hasFoelnerSets`,
  `StandardRestrictedWreathProduct.lamplighter_amenable`,
  `StandardRestrictedWreathProduct.lamplighter_nontrivial_witness`,
  `StandardRestrictedWreathProduct.not_hasFoelnerSets_int_freeGroup_two`,
  `StandardRestrictedWreathProduct.not_isElementaryAmenable_int_freeGroup_two`,
  `StandardRestrictedWreathProduct.not_amenable_int_freeGroup_two`,
  `StandardRestrictedWreathProduct.int_freeGroup_two_nontrivial_witness`.

## References

* Bogdan Stankov, *Exact descriptions of F{\o}lner functions and sets on wreath products and
  Baumslag-Solitar groups*, arXiv:2111.09158 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v w

/-! ### Finite-Support Approximation of the Restricted Base Group -/

private def restrictedBaseSupportSubgroup (A I : Type*) [Group A] (s : Finset I) :
    Subgroup (RestrictedBase A I) where
  carrier := {f : RestrictedBase A I | f.support ⊆ s}
  one_mem' := by simp
  mul_mem' {f₁ f₂} hf₁ hf₂ i hi := by
    rw [RestrictedBase.mem_support_iff, Subgroup.coe_mul, Pi.mul_apply] at hi
    by_contra his
    have h₁ : (f₁ : I → A) i = 1 := by
      by_contra hne
      exact his (hf₁ (RestrictedBase.mem_support_iff.mpr hne))
    have h₂ : (f₂ : I → A) i = 1 := by
      by_contra hne
      exact his (hf₂ (RestrictedBase.mem_support_iff.mpr hne))
    exact hi (by simp [h₁, h₂])
  inv_mem' {f} hf := by simpa using hf

private noncomputable def restrictedBaseFinsetFun {A I : Type*} [Group A] (s : Finset I)
    (g : s → A) : RestrictedBase A I :=
  ⟨fun i ↦ by classical exact if hi : i ∈ s then g ⟨i, hi⟩ else 1,
    Subgroup.mem_restrictedPi.mpr <| s.finite_toSet.subset fun i hi ↦ by
      classical
      rw [Function.mem_mulSupport] at hi
      by_contra his
      have his' : i ∉ s := his
      exact hi (by simp [his'])⟩

private noncomputable def restrictedBaseSupportMulEquiv {A I : Type*} [Group A] (s : Finset I) :
    (s → A) ≃* restrictedBaseSupportSubgroup A I s where
  toFun g := ⟨restrictedBaseFinsetFun s g, fun i hi ↦ by
    classical
    rw [RestrictedBase.mem_support_iff] at hi
    by_contra his
    exact hi (by simp [restrictedBaseFinsetFun, his])⟩
  invFun f i := (f.val : I → A) i.val
  left_inv g := funext fun ⟨i, hi⟩ ↦ by classical simp [restrictedBaseFinsetFun, hi]
  right_inv f := Subtype.ext (RestrictedBase.ext fun i ↦ by
    classical
    change (if hi : i ∈ s then (f.val : I → A) i else 1) = (f.val : I → A) i
    by_cases his : i ∈ s
    · simp [his]
    · simp only [his, ↓reduceDIte]
      symm
      by_contra hne
      exact his (f.property (RestrictedBase.mem_support_iff.mpr hne)))
  map_mul' g₁ g₂ := Subtype.ext (RestrictedBase.ext fun i ↦ by
    classical
    change (if hi : i ∈ s then (g₁ * g₂) ⟨i, hi⟩ else 1) =
      (if hi : i ∈ s then g₁ ⟨i, hi⟩ else 1) * (if hi : i ∈ s then g₂ ⟨i, hi⟩ else 1)
    by_cases his : i ∈ s <;> simp [his])

namespace TauCeti

/-! ### Amenability and Følner Sets for `RestrictedBase` -/

/-- If `A` is a discrete amenable group, then for any index type `I` the restricted direct product
`RestrictedBase A I` is amenable under every topological group topology. -/
theorem Amenable.restrictedBase {A I : Type*} [Group A] [TopologicalSpace A]
    [DiscreteTopology A] [Amenable A]
    [TopologicalSpace (RestrictedBase A I)] [IsTopologicalGroup (RestrictedBase A I)] :
    Amenable (RestrictedBase A I) := by
  classical
  let φ (s : Finset I) : (s → A) →ₜ* RestrictedBase A I :=
    ⟨(restrictedBaseSupportSubgroup A I s).subtype.comp
      (restrictedBaseSupportMulEquiv s).toMonoidHom, continuous_of_discreteTopology⟩
  refine Amenable.of_forall_finset_subset_range φ fun K ↦ ?_
  let s : Finset I := K.biUnion RestrictedBase.support
  refine ⟨s, fun f hf ↦ ?_⟩
  have hfs : f.support ⊆ s := Finset.subset_biUnion_of_mem RestrictedBase.support hf
  refine ⟨fun i ↦ (f : I → A) i.val, ?_⟩
  change (restrictedBaseSupportMulEquiv s (fun j ↦ (f : I → A) j.val) : RestrictedBase A I) = f
  have hinv : (restrictedBaseSupportMulEquiv s).symm ⟨f, hfs⟩ = fun j ↦ (f : I → A) j.val := rfl
  rw [← hinv, MulEquiv.apply_symm_apply]

/-- If `A` admits Følner sets, then for any index type `I` the restricted direct product
`RestrictedBase A I` admits Følner sets. -/
theorem HasFoelnerSets.restrictedBase {A I : Type*} [Group A] (hA : HasFoelnerSets A) :
    HasFoelnerSets (RestrictedBase A I) := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := discreteTopology_bot A
  let : TopologicalSpace (RestrictedBase A I) := ⊥
  have : DiscreteTopology (RestrictedBase A I) := discreteTopology_bot _
  have : Amenable A := amenable_iff_hasFoelnerSets.mpr hA
  have : Amenable (RestrictedBase A I) := Amenable.restrictedBase
  exact Amenable.hasFoelnerSets

end TauCeti

namespace Group

/-! ### Elementary Amenability for `RestrictedBase` -/

/-- Universe-lifting permanence for Day's class `Group.IsElementaryAmenable`. -/
theorem IsElementaryAmenable.ulift {G : Type u} [Group G] (hG : IsElementaryAmenable G) :
    IsElementaryAmenable (ULift.{v} G) := by
  induction hG with
  | of_finite G =>
    have : Finite (ULift.{v} G) := Finite.of_equiv G Equiv.ulift.symm
    exact .of_finite (ULift.{v} G)
  | of_comm G =>
    have : IsMulCommutative (ULift.{v} G) :=
      ⟨⟨fun x y ↦ congrArg ULift.up (mul_comm' x.down y.down)⟩⟩
    exact .of_comm (ULift.{v} G)
  | @of_mulEquiv G' H' _ _ e _ ih =>
    let e' : ULift.{v} H' ≃* ULift.{v} G' :=
      (MulEquiv.ulift (α := H')).trans (e.trans (MulEquiv.ulift (α := G')).symm)
    exact .of_mulEquiv e' ih
  | @subgroup G' _ K _ ih =>
    let K' : Subgroup (ULift.{v} G') := K.comap (MulEquiv.ulift (α := G')).toMonoidHom
    let eK : K' ≃* ULift.{v} K :=
      { toFun := fun x ↦ ⟨⟨x.val.down, x.property⟩⟩
        invFun := fun y ↦ ⟨⟨y.down.val⟩, y.down.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact .of_mulEquiv eK (ih.subgroup K')
  | @of_surjective G' Q' _ _ f hf _ ih =>
    let f' : ULift.{v} G' →* ULift.{v} Q' :=
      (MulEquiv.ulift (α := Q')).symm.toMonoidHom.comp
        (f.comp (MulEquiv.ulift (α := G')).toMonoidHom)
    have hf' : Function.Surjective f' :=
      (MulEquiv.ulift (α := Q')).symm.surjective.comp
        (hf.comp (MulEquiv.ulift (α := G')).surjective)
    exact ih.of_surjective f' hf'
  | @of_extension G' _ N _ _ _ ihN ihQ =>
    let N' : Subgroup (ULift.{v} G') := N.comap (MulEquiv.ulift (α := G')).toMonoidHom
    have : N'.Normal := Subgroup.Normal.comap inferInstance (MulEquiv.ulift (α := G')).toMonoidHom
    let eN : N' ≃* ULift.{v} N :=
      { toFun := fun x ↦ ⟨⟨x.val.down, x.property⟩⟩
        invFun := fun y ↦ ⟨⟨y.down.val⟩, y.down.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let π : ULift.{v} G' →* ULift.{v} (G' ⧸ N) :=
      (MulEquiv.ulift (α := G' ⧸ N)).symm.toMonoidHom.comp
        ((QuotientGroup.mk' N).comp (MulEquiv.ulift (α := G')).toMonoidHom)
    have hπ : Function.Surjective π :=
      (MulEquiv.ulift (α := G' ⧸ N)).symm.surjective.comp
        ((QuotientGroup.mk'_surjective N).comp (MulEquiv.ulift (α := G')).surjective)
    have hker : π.ker = N' := by
      ext x
      simp only [π, N', MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        QuotientGroup.mk'_apply, Subgroup.mem_comap]
      rw [map_eq_one_iff _ (MulEquiv.ulift (α := G' ⧸ N)).symm.injective,
        QuotientGroup.eq_one_iff]
    let eQ : (ULift.{v} G' ⧸ N') ≃* ULift.{v} (G' ⧸ N) :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective π hπ)
    exact .of_extension N' (.of_mulEquiv eN.symm ihN) (.of_mulEquiv eQ.symm ihQ)
  | @of_directedUnion G' _ D hne hdir htop _ ih =>
    let D' : Set (Subgroup (ULift.{v} G')) :=
      Subgroup.comap (MulEquiv.ulift (α := G')).toMonoidHom '' D
    have hne' : D'.Nonempty := hne.image _
    have hdir' : DirectedOn (· ≤ ·) D' := by
      rintro _ ⟨H₁, hH₁, rfl⟩ _ ⟨H₂, hH₂, rfl⟩
      obtain ⟨H₃, hH₃, h13, h23⟩ := hdir H₁ hH₁ H₂ hH₂
      exact ⟨H₃.comap (MulEquiv.ulift (α := G')).toMonoidHom, ⟨H₃, hH₃, rfl⟩,
        Subgroup.comap_mono h13, Subgroup.comap_mono h23⟩
    have htop' : sSup D' = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hx : x.down ∈ sSup D := htop ▸ Subgroup.mem_top x.down
      obtain ⟨H, hHD, hxH⟩ := (Subgroup.mem_sSup_of_directedOn hne hdir).mp hx
      exact le_sSup (s := D') ⟨H, hHD, rfl⟩ hxH
    refine .of_directedUnion hne' hdir' htop' ?_
    rintro _ ⟨H, hHD, rfl⟩
    let eH : H.comap (MulEquiv.ulift (α := G')).toMonoidHom ≃* ULift.{v} H :=
      { toFun := fun x ↦ ⟨⟨x.val.down, x.property⟩⟩
        invFun := fun y ↦ ⟨⟨y.down.val⟩, y.down.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact .of_mulEquiv eH.symm (ih H hHD)

/-- If `A` is elementary amenable, then for any index type `I` the restricted direct product
`RestrictedBase A I` is elementary amenable. -/
theorem IsElementaryAmenable.restrictedBase {A : Type u} {I : Type v} [Group A]
    (hA : IsElementaryAmenable A) : IsElementaryAmenable (RestrictedBase A I) := by
  classical
  let H : Finset I → Subgroup (RestrictedBase A I) := restrictedBaseSupportSubgroup A I
  have hdir : Directed (· ≤ ·) H := fun s₁ s₂ ↦
    ⟨s₁ ∪ s₂, fun _ hf ↦ Finset.Subset.trans hf Finset.subset_union_left,
      fun _ hf ↦ Finset.Subset.trans hf Finset.subset_union_right⟩
  have htop : ⨆ s, H s = ⊤ := eq_top_iff.mpr fun f _ ↦
    Subgroup.mem_iSup_of_mem f.support Finset.Subset.rfl
  refine .of_directed_iSup hdir htop fun s ↦ ?_
  let ι := ULift.{u} ↥s
  let A' := ULift.{v} A
  have : Finite ι := Finite.of_equiv ↥s Equiv.ulift.symm
  have hA' : IsElementaryAmenable A' := hA.ulift
  have hpi : IsElementaryAmenable (ι → A') := .pi fun _ ↦ hA'
  let ePi : (ι → A') ≃* (s → A) :=
    { toFun := fun g i ↦ (g ⟨i⟩).down
      invFun := fun g i ↦ ⟨g i.down⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact .of_mulEquiv (ePi.trans (restrictedBaseSupportMulEquiv s)) hpi

end Group

namespace TauCeti

/-! ### Amenability and Følner Sets for Wreath Products -/

/-- If `A` and `Γ` are discrete amenable groups and `Γ` acts on `I`, then the permutational
restricted wreath product `RestrictedWreathProduct A Γ I` is amenable under every topological group
topology. -/
theorem Amenable.restrictedWreathProduct {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I]
    [TopologicalSpace A] [DiscreteTopology A] [Amenable A]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [Amenable Γ]
    [TopologicalSpace (RestrictedWreathProduct A Γ I)]
    [IsTopologicalGroup (RestrictedWreathProduct A Γ I)] :
    Amenable (RestrictedWreathProduct A Γ I) := by
  refine Amenable.of_discrete ?_
  let : TopologicalSpace (RestrictedWreathProduct A Γ I) := ⊥
  have : DiscreteTopology (RestrictedWreathProduct A Γ I) := discreteTopology_bot _
  let : TopologicalSpace (RestrictedBase A I) := ⊥
  have : DiscreteTopology (RestrictedBase A I) := discreteTopology_bot _
  have : Amenable (RestrictedBase A I) := Amenable.restrictedBase
  exact Amenable.of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom
    SemidirectProduct.range_inl_eq_ker_rightHom.ge

/-- If `A` and `Γ` are discrete amenable groups, then the standard restricted wreath product
`StandardRestrictedWreathProduct A Γ` is amenable under every topological group topology. -/
theorem Amenable.standardRestrictedWreathProduct {A Γ : Type*} [Group A] [Group Γ]
    [TopologicalSpace A] [DiscreteTopology A] [Amenable A]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [Amenable Γ]
    [TopologicalSpace (StandardRestrictedWreathProduct A Γ)]
    [IsTopologicalGroup (StandardRestrictedWreathProduct A Γ)] :
    Amenable (StandardRestrictedWreathProduct A Γ) :=
  Amenable.restrictedWreathProduct

/-- If `A` and `Γ` admit Følner sets and `Γ` acts on `I`, then `RestrictedWreathProduct A Γ I`
admits Følner sets. -/
theorem HasFoelnerSets.restrictedWreathProduct {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I]
    (hA : HasFoelnerSets A) (hΓ : HasFoelnerSets Γ) :
    HasFoelnerSets (RestrictedWreathProduct A Γ I) := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := discreteTopology_bot A
  let : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := discreteTopology_bot Γ
  let : TopologicalSpace (RestrictedWreathProduct A Γ I) := ⊥
  have : DiscreteTopology (RestrictedWreathProduct A Γ I) := discreteTopology_bot _
  have : Amenable A := amenable_iff_hasFoelnerSets.mpr hA
  have : Amenable Γ := amenable_iff_hasFoelnerSets.mpr hΓ
  have : Amenable (RestrictedWreathProduct A Γ I) := Amenable.restrictedWreathProduct
  exact Amenable.hasFoelnerSets

/-- If `A` and `Γ` admit Følner sets, then `StandardRestrictedWreathProduct A Γ` admits Følner
sets. -/
theorem HasFoelnerSets.standardRestrictedWreathProduct {A Γ : Type*} [Group A] [Group Γ]
    (hA : HasFoelnerSets A) (hΓ : HasFoelnerSets Γ) :
    HasFoelnerSets (StandardRestrictedWreathProduct A Γ) :=
  HasFoelnerSets.restrictedWreathProduct hA hΓ

/-- For a nonempty index type `I`, the permutational restricted wreath product
`RestrictedWreathProduct A Γ I` admits Følner sets if and only if both `A` and `Γ` admit Følner
sets. -/
theorem hasFoelnerSets_restrictedWreathProduct_iff {A Γ I : Type*} [Group A] [Group Γ]
    [MulAction Γ I] [Nonempty I] :
    HasFoelnerSets (RestrictedWreathProduct A Γ I) ↔ HasFoelnerSets A ∧ HasFoelnerSets Γ := by
  refine ⟨fun hW ↦ ?_, fun ⟨hA, hΓ⟩ ↦ HasFoelnerSets.restrictedWreathProduct hA hΓ⟩
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := discreteTopology_bot A
  let : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := discreteTopology_bot Γ
  let : TopologicalSpace (RestrictedWreathProduct A Γ I) := ⊥
  have : DiscreteTopology (RestrictedWreathProduct A Γ I) := discreteTopology_bot _
  have : Amenable (RestrictedWreathProduct A Γ I) := amenable_iff_hasFoelnerSets.mpr hW
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have : Amenable A :=
    Amenable.of_injective (RestrictedWreathProduct.single (A := A) (Γ := Γ) i₀)
      (RestrictedWreathProduct.single_injective i₀)
  have : Amenable Γ :=
    Amenable.of_injective
      (SemidirectProduct.inr (N := RestrictedBase A I) (G := Γ)
        (φ := RestrictedBase.shiftHom A Γ I))
      SemidirectProduct.inr_injective
  exact ⟨Amenable.hasFoelnerSets, Amenable.hasFoelnerSets⟩

/-- Over an empty index type `I`, `RestrictedWreathProduct A Γ I` admits Følner sets if and only if
`Γ` admits Følner sets (regardless of `A`). -/
theorem hasFoelnerSets_restrictedWreathProduct_iff_of_isEmpty {A Γ I : Type*} [Group A] [Group Γ]
    [MulAction Γ I] [IsEmpty I] :
    HasFoelnerSets (RestrictedWreathProduct A Γ I) ↔ HasFoelnerSets Γ :=
  (RestrictedWreathProduct.emptyIndexMulEquiv (A := A) (Γ := Γ) (I := I)).hasFoelnerSets_iff

/-- The standard restricted wreath product `StandardRestrictedWreathProduct A Γ` admits Følner sets
if and only if both `A` and `Γ` admit Følner sets. -/
theorem hasFoelnerSets_standardRestrictedWreathProduct_iff {A Γ : Type*} [Group A] [Group Γ] :
    HasFoelnerSets (StandardRestrictedWreathProduct A Γ) ↔ HasFoelnerSets A ∧ HasFoelnerSets Γ :=
  hasFoelnerSets_restrictedWreathProduct_iff

/-- For discrete groups `A` and `Γ` with a left action of `Γ` on a nonempty type `I`, the discrete
permutational restricted wreath product `RestrictedWreathProduct A Γ I` is amenable if and only if
both `A` and `Γ` are amenable. -/
theorem amenable_restrictedWreathProduct_iff {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I]
    [Nonempty I] [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace Γ] [DiscreteTopology Γ]
    [TopologicalSpace (RestrictedWreathProduct A Γ I)]
    [DiscreteTopology (RestrictedWreathProduct A Γ I)] :
    Amenable (RestrictedWreathProduct A Γ I) ↔ Amenable A ∧ Amenable Γ := by
  rw [amenable_iff_hasFoelnerSets, amenable_iff_hasFoelnerSets, amenable_iff_hasFoelnerSets]
  exact hasFoelnerSets_restrictedWreathProduct_iff

/-- For discrete groups `A` and `Γ`, the discrete standard restricted wreath product
`StandardRestrictedWreathProduct A Γ` is amenable if and only if both `A` and `Γ` are amenable. -/
theorem amenable_standardRestrictedWreathProduct_iff {A Γ : Type*} [Group A] [Group Γ]
    [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace Γ] [DiscreteTopology Γ]
    [TopologicalSpace (StandardRestrictedWreathProduct A Γ)]
    [DiscreteTopology (StandardRestrictedWreathProduct A Γ)] :
    Amenable (StandardRestrictedWreathProduct A Γ) ↔ Amenable A ∧ Amenable Γ :=
  amenable_restrictedWreathProduct_iff

end TauCeti

namespace Group

/-! ### Elementary Amenability for Wreath Products -/

/-- If `A` and `Γ` are elementary amenable and `Γ` acts on `I`, then `RestrictedWreathProduct A Γ I`
is elementary amenable. -/
theorem IsElementaryAmenable.restrictedWreathProduct {A : Type u} {Γ : Type v} {I : Type w}
    [Group A] [Group Γ] [MulAction Γ I]
    (hA : IsElementaryAmenable A) (hΓ : IsElementaryAmenable Γ) :
    IsElementaryAmenable (RestrictedWreathProduct A Γ I) := by
  let ψ : ULift.{v} (RestrictedBase A I) →* RestrictedWreathProduct A Γ I :=
    SemidirectProduct.inl.comp (MulEquiv.ulift (α := RestrictedBase A I)).toMonoidHom
  let eΓ : ULift.{max u w} Γ ≃* Γ := MulEquiv.ulift
  let φ : RestrictedWreathProduct A Γ I →* ULift.{max u w} Γ :=
    eΓ.symm.toMonoidHom.comp SemidirectProduct.rightHom
  have hker : φ.ker ≤ ψ.range := fun w hw ↦ by
    have hw' : w ∈ (SemidirectProduct.rightHom : RestrictedWreathProduct A Γ I →* Γ).ker := by
      rw [MonoidHom.mem_ker]
      exact eΓ.symm.injective (by simpa [φ, MonoidHom.mem_ker] using hw)
    obtain ⟨b, rfl⟩ := SemidirectProduct.range_inl_eq_ker_rightHom.ge hw'
    exact ⟨⟨b⟩, rfl⟩
  exact IsElementaryAmenable.of_ker_le_range ψ φ hker
    (IsElementaryAmenable.ulift.{max u w, v} hA.restrictedBase)
    (IsElementaryAmenable.ulift.{v, max u w} hΓ)

/-- If `A` and `Γ` are elementary amenable, then `StandardRestrictedWreathProduct A Γ` is
elementary amenable. -/
theorem IsElementaryAmenable.standardRestrictedWreathProduct {A : Type u} {Γ : Type v}
    [Group A] [Group Γ] (hA : IsElementaryAmenable A) (hΓ : IsElementaryAmenable Γ) :
    IsElementaryAmenable (StandardRestrictedWreathProduct A Γ) :=
  IsElementaryAmenable.restrictedWreathProduct hA hΓ

/-- For same-universe groups `A`, `Γ`, and a nonempty index type `I`,
`RestrictedWreathProduct A Γ I` is elementary amenable if and only if both `A` and `Γ` are
elementary amenable. -/
theorem isElementaryAmenable_restrictedWreathProduct_iff {A Γ I : Type u} [Group A] [Group Γ]
    [MulAction Γ I] [Nonempty I] :
    IsElementaryAmenable (RestrictedWreathProduct A Γ I) ↔
      IsElementaryAmenable A ∧ IsElementaryAmenable Γ := by
  refine ⟨fun hW ↦ ?_, fun ⟨hA, hΓ⟩ ↦ hA.restrictedWreathProduct hΓ⟩
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact ⟨hW.of_injective (RestrictedWreathProduct.single (A := A) (Γ := Γ) i₀)
      (RestrictedWreathProduct.single_injective i₀),
    hW.of_injective SemidirectProduct.inr SemidirectProduct.inr_injective⟩

/-- For same-universe groups `A` and `Γ`, `StandardRestrictedWreathProduct A Γ` is elementary
amenable if and only if both `A` and `Γ` are elementary amenable. -/
theorem isElementaryAmenable_standardRestrictedWreathProduct_iff {A Γ : Type u}
    [Group A] [Group Γ] :
    IsElementaryAmenable (StandardRestrictedWreathProduct A Γ) ↔
      IsElementaryAmenable A ∧ IsElementaryAmenable Γ :=
  isElementaryAmenable_restrictedWreathProduct_iff

/-! ### Specialization to `(Fin d → Multiplicative ℤ) ≀ Λ` for Nilpotent `Λ` -/

/-- For any `d : ℕ` and nilpotent group `Λ`, the standard restricted wreath product
`(Fin d → Multiplicative ℤ) ≀ Λ` is elementary amenable. -/
theorem IsElementaryAmenable.standardRestrictedWreathProduct_fin_int (d : ℕ)
    {Λ : Type*} [Group Λ] [Group.IsNilpotent Λ] :
    IsElementaryAmenable (StandardRestrictedWreathProduct (Fin d → Multiplicative ℤ) Λ) :=
  IsElementaryAmenable.standardRestrictedWreathProduct (.of_commGroup) (.of_isNilpotent)

end Group

namespace TauCeti

/-- For any `d : ℕ` and nilpotent group `Λ`, the standard restricted wreath product
`(Fin d → Multiplicative ℤ) ≀ Λ` admits counting-measure Følner sets. -/
theorem HasFoelnerSets.standardRestrictedWreathProduct_fin_int (d : ℕ)
    {Λ : Type*} [Group Λ] [Group.IsNilpotent Λ] :
    HasFoelnerSets (StandardRestrictedWreathProduct (Fin d → Multiplicative ℤ) Λ) :=
  (Group.IsElementaryAmenable.standardRestrictedWreathProduct_fin_int d).hasFoelnerSets

/-- For any `d : ℕ` and nilpotent group `Λ`, the standard restricted wreath product
`(Fin d → Multiplicative ℤ) ≀ Λ` is amenable under every topological group topology (in
particular, the discrete topology). -/
theorem Amenable.standardRestrictedWreathProduct_fin_int (d : ℕ)
    {Λ : Type*} [Group Λ] [Group.IsNilpotent Λ]
    [TopologicalSpace (StandardRestrictedWreathProduct (Fin d → Multiplicative ℤ) Λ)]
    [IsTopologicalGroup (StandardRestrictedWreathProduct (Fin d → Multiplicative ℤ) Λ)] :
    Amenable (StandardRestrictedWreathProduct (Fin d → Multiplicative ℤ) Λ) :=
  (Group.IsElementaryAmenable.standardRestrictedWreathProduct_fin_int d).amenable

end TauCeti

/-! ### Domain-Authentic `[Nontrivial]` Witnesses -/

namespace StandardRestrictedWreathProduct

/-- **Positive witness (lamplighter group)**: `(ℤ/2ℤ) ≀ ℤ` is infinite. -/
theorem lamplighter_infinite :
    Infinite (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :=
  RestrictedWreathProduct.infinite_iff.mpr (.inl inferInstance)

/-- **Positive witness (lamplighter group)**: `(ℤ/2ℤ) ≀ ℤ` is elementary amenable. -/
theorem lamplighter_isElementaryAmenable :
    Group.IsElementaryAmenable
      (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :=
  Group.IsElementaryAmenable.standardRestrictedWreathProduct (.of_commGroup) (.of_commGroup)

/-- **Positive witness (lamplighter group)**: `(ℤ/2ℤ) ≀ ℤ` admits counting-measure Følner
sets. -/
theorem lamplighter_hasFoelnerSets :
    TauCeti.HasFoelnerSets
      (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :=
  lamplighter_isElementaryAmenable.hasFoelnerSets

/-- **Positive witness (lamplighter group)**: `(ℤ/2ℤ) ≀ ℤ` is amenable under every topological
group topology. -/
theorem lamplighter_amenable
    (t : TopologicalSpace
      (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)))
    (ht : @IsTopologicalGroup
      (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) t _) :
    let _ := t
    @TauCeti.Amenable
      (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) _ t ht :=
  let _ := t
  lamplighter_isElementaryAmenable.amenable

/-- **Negative witness**: `ℤ ≀ F₂` does not admit counting-measure Følner sets. -/
theorem not_hasFoelnerSets_int_freeGroup_two :
    ¬ TauCeti.HasFoelnerSets
      (StandardRestrictedWreathProduct (Multiplicative ℤ) (FreeGroup (Fin 2))) :=
  fun h ↦ by
    have hF : TauCeti.HasFoelnerSets (FreeGroup (Fin 2)) :=
      (TauCeti.hasFoelnerSets_standardRestrictedWreathProduct_iff.mp h).2
    let : TopologicalSpace (FreeGroup (Fin 2)) := ⊥
    have : DiscreteTopology (FreeGroup (Fin 2)) := discreteTopology_bot _
    exact TauCeti.not_amenable_freeGroup (TauCeti.Amenable.of_hasFoelnerSets hF)

/-- **Negative witness**: `ℤ ≀ F₂` is not elementary amenable. -/
theorem not_isElementaryAmenable_int_freeGroup_two :
    ¬ Group.IsElementaryAmenable
      (StandardRestrictedWreathProduct (Multiplicative ℤ) (FreeGroup (Fin 2))) :=
  fun h ↦ not_hasFoelnerSets_int_freeGroup_two h.hasFoelnerSets

/-- **Negative witness**: `ℤ ≀ F₂` with the discrete topology is not amenable. -/
theorem not_amenable_int_freeGroup_two :
    let : TopologicalSpace
      (StandardRestrictedWreathProduct (Multiplicative ℤ) (FreeGroup (Fin 2))) := ⊥
    have : DiscreteTopology
      (StandardRestrictedWreathProduct (Multiplicative ℤ) (FreeGroup (Fin 2))) := ⟨rfl⟩
    ¬ TauCeti.Amenable
      (StandardRestrictedWreathProduct (Multiplicative ℤ) (FreeGroup (Fin 2))) := by
  let : TopologicalSpace
    (StandardRestrictedWreathProduct (Multiplicative ℤ) (FreeGroup (Fin 2))) := ⊥
  have : DiscreteTopology
    (StandardRestrictedWreathProduct (Multiplicative ℤ) (FreeGroup (Fin 2))) := ⟨rfl⟩
  exact fun _ ↦ not_hasFoelnerSets_int_freeGroup_two TauCeti.Amenable.hasFoelnerSets

/-- **Positive `[Nontrivial]` witness (lamplighter group)**: `(ℤ/2ℤ) ≀ ℤ` is nontrivial,
infinite, elementary amenable, and admits Følner sets. -/
theorem lamplighter_nontrivial_witness :
    Nontrivial
        (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ∧
      Infinite
        (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ∧
      Group.IsElementaryAmenable
        (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ∧
      TauCeti.HasFoelnerSets
        (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :=
  ⟨inferInstance, lamplighter_infinite, lamplighter_isElementaryAmenable,
    lamplighter_hasFoelnerSets⟩

/-- **Negative `[Nontrivial]` witness**: `ℤ ≀ F₂` is nontrivial, does not admit Følner sets, and
is not elementary amenable. -/
theorem int_freeGroup_two_nontrivial_witness :
    Nontrivial (StandardRestrictedWreathProduct (Multiplicative ℤ) (FreeGroup (Fin 2))) ∧
      ¬ TauCeti.HasFoelnerSets
        (StandardRestrictedWreathProduct (Multiplicative ℤ) (FreeGroup (Fin 2))) ∧
      ¬ Group.IsElementaryAmenable
        (StandardRestrictedWreathProduct (Multiplicative ℤ) (FreeGroup (Fin 2))) :=
  ⟨inferInstance, not_hasFoelnerSets_int_freeGroup_two, not_isElementaryAmenable_int_freeGroup_two⟩

end StandardRestrictedWreathProduct

end
