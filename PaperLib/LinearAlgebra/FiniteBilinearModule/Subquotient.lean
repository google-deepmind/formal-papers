module

public import PaperLib.LinearAlgebra.FiniteBilinearModule.Hyperbolic

import PaperLib.LinearAlgebra.FiniteBilinearModule.Adjoint

/-!
# Isotropic subgroup correspondence, subquotient tower law, and metabolic reduction

For an isotropic subgroup `H` of a finite bilinear module `A` (or a quadratically isotropic
subgroup `H` of a finite quadratic module `A`), restricting the form to `H⊥` and dividing by `H`
produces the orthogonal quotient `H⊥ / H` (`TauCeti.FiniteBilinearModule.orthogonalQuotient` and
`TauCeti.FiniteQuadraticModule.orthogonalQuotient`). We establish three structural laws:

1. **Isotropic subgroup correspondence**: pullback and pushforward along `π_H : H⊥ →+ H⊥ / H`
   define an order isomorphism between `AddSubgroup (H⊥ / H)` and `{ K : AddSubgroup A // H ≤ K ∧
   K ≤ H⊥ }`, identifying `Kbar⊥ = π_H(K⊥)` and matching bilinear and quadratic isotropy and
   Lagrangianity between `H⊥ / H` and `A`.
2. **Transitive subquotient tower law**: for nested subgroups `H ≤ K ≤ H⊥` (bilinear) or nested
   quadratically isotropic subgroups `H ≤ K` (quadratic) with image `Kbar = π_H(K ∩ H⊥)`,
   descending `π_K` yields an explicit canonical isometry `(H⊥ / H) // Kbar ≅ K⊥ / K`.
3. **Metabolic invariance under isotropic reduction**: if `H⊥ / H` is metabolic for isotropic `H`,
   then `A` is unconditionally metabolic. Conversely, when `A` is nondegenerate, for every
   isotropic `H ≤ A` and Lagrangian `L ≤ A`, `π_H(L ∩ H⊥)` is a Lagrangian of `H⊥ / H`, so
   `H⊥ / H` is metabolic if and only if `A` is metabolic.

## Main declarations

In both `TauCeti.FiniteBilinearModule` and `TauCeti.FiniteQuadraticModule`:
* `orthogonalQuotientSubgroupOrderIso`: order isomorphism between `AddSubgroup (H⊥ / H)` and
  `{ K : AddSubgroup A // H ≤ K ∧ K ≤ H⊥ }` for isotropic `H`.
* `orthogonalComplement_map_orthogonalQuotientMk`, `orthogonalComplement_orthogonalQuotient_eq_map`:
  identification `Kbar⊥ = π_H(K⊥)` for `H ≤ K ≤ H⊥` and its dual starting from `Kbar`.
* `isIsotropic_map_orthogonalQuotientMk_iff`, `isIsotropic_orthogonalQuotientSubgroupOrderIso_iff`,
  `isLagrangian_map_orthogonalQuotientMk_iff`,
  `isLagrangian_orthogonalQuotientSubgroupOrderIso_iff`: isotropic and Lagrangian correspondence
  between `H⊥ / H` and `A`.
* `orthogonalQuotientTowerIsometry`: transitive subquotient tower isometry
  `((H⊥ / H) // Kbar) ≅ (K⊥ / K)` with `@[simp, grind =]` representative formulas.
* `isMetabolic_of_isMetabolic_orthogonalQuotient`,
  `IsNondegenerate.isLagrangian_map_orthogonalQuotientMk`,
  `IsNondegenerate.isMetabolic_orthogonalQuotient_iff`: unconditional metabolic lift, nondegenerate
  Lagrangian descent `π_H(L ∩ H⊥)`, and nondegenerate metabolic invariance under isotropic
  reduction.
* `TauCeti.FiniteQuadraticModule.exists_nontrivial_nested_tower_hyperbolic_zmod_four`,
  `TauCeti.FiniteQuadraticModule.exists_nontrivial_nested_tower_hyperbolic_zmod_eight`,
  `TauCeti.FiniteQuadraticModule.exists_nontrivial_nondegenerate_not_metabolic_subquotient`:
  nontrivial nested isotropic tower and positive/negative subquotient metabolicity witnesses.
-/

public section

namespace TauCeti

universe u
private theorem addSubgroupOf_sup_of_le {G : Type*} [AddCommGroup G] (L : AddSubgroup G)
    {H M : AddSubgroup G} (hHM : H ≤ M) :
    (L ⊔ H).addSubgroupOf M = L.addSubgroupOf M ⊔ H.addSubgroupOf M := by
  apply AddSubgroup.map_injective (AddSubgroup.subtype_injective M)
  rw [AddSubgroup.map_sup, AddSubgroup.addSubgroupOf_map_subtype,
    AddSubgroup.addSubgroupOf_map_subtype, AddSubgroup.addSubgroupOf_map_subtype,
    inf_eq_left.mpr hHM, sup_comm L H, sup_inf_assoc_of_le L hHM, sup_comm H]

private noncomputable def subgroupQuotientOrderIso {A Q : Type*} [AddCommGroup A] [AddCommGroup Q]
    {M H : AddSubgroup A} (π : M →+ Q) (hπ : Function.Surjective π)
    (hker : π.ker = H.addSubgroupOf M) (hHM : H ≤ M) :
    AddSubgroup Q ≃o { K : AddSubgroup A // H ≤ K ∧ K ≤ M } where
  toFun Kbar := ⟨(Kbar.comap π).map M.subtype,
    ⟨fun x hx ↦
      let xM : M := ⟨x, hHM hx⟩
      have hx0 : π xM = 0 := AddMonoidHom.mem_ker.mp (hker.symm ▸ hx)
      ⟨xM, AddSubgroup.mem_comap.mpr (hx0.symm ▸ Kbar.zero_mem), rfl⟩,
      fun _ ⟨z, _, hzy⟩ ↦ hzy ▸ z.property⟩⟩
  invFun K := (K.val.addSubgroupOf M).map π
  left_inv Kbar := by
    change (((Kbar.comap π).map M.subtype).comap M.subtype).map π = Kbar
    rw [AddSubgroup.comap_map_eq_self_of_injective M.subtype_injective,
      AddSubgroup.map_comap_eq_self_of_surjective hπ]
  right_inv := fun ⟨K, hHK, hKM⟩ ↦ Subtype.ext <| by
    change (((K.addSubgroupOf M).map π).comap π).map M.subtype = K
    rw [AddSubgroup.comap_map_eq, hker, sup_eq_left.mpr (AddSubgroup.addSubgroupOf_mono M hHK),
      AddSubgroup.addSubgroupOf_map_subtype, inf_eq_left.mpr hKM]
  map_rel_iff' {Kbar₁ Kbar₂} := by
    change (Kbar₁.comap π).map M.subtype ≤ (Kbar₂.comap π).map M.subtype ↔ Kbar₁ ≤ Kbar₂
    rw [AddSubgroup.map_subtype_le_map_subtype, AddSubgroup.comap_le_comap_of_surjective hπ]

private noncomputable def addEquivOfSurjectiveOfKerEq {G Q₁ Q₂ : Type*}
    [AddCommGroup G] [AddCommGroup Q₁] [AddCommGroup Q₂]
    (f : G →+ Q₁) (hf : Function.Surjective f) (g : G →+ Q₂) (hg : Function.Surjective g)
    (hker : f.ker = g.ker) : Q₁ ≃+ Q₂ :=
  (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g hg))

private theorem addEquivOfSurjectiveOfKerEq_apply {G Q₁ Q₂ : Type*}
    [AddCommGroup G] [AddCommGroup Q₁] [AddCommGroup Q₂]
    (f : G →+ Q₁) (hf : Function.Surjective f) (g : G →+ Q₂) (hg : Function.Surjective g)
    (hker : f.ker = g.ker) (x : G) :
    addEquivOfSurjectiveOfKerEq f hf g hg hker (f x) = g x := by
  have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm (f x) =
      QuotientAddGroup.mk x :=
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm_apply_eq.mpr rfl
  rw [addEquivOfSurjectiveOfKerEq, AddEquiv.trans_apply, AddEquiv.trans_apply, h1]; rfl

/-! ## Bilinear subgroup correspondence, tower law, and metabolic reduction -/

namespace FiniteBilinearModule

section SubgroupCorrespondence
variable {A : FiniteBilinearModule.{u}}

/-- If `K ≤ H⊥`, then `H ≤ K⊥` without any nondegeneracy assumption on `A`. -/
theorem le_orthogonalComplement_of_le_orthogonalComplement {H K : AddSubgroup A}
    (hKH : K ≤ A.orthogonalComplement H) : H ≤ A.orthogonalComplement K :=
  (A.le_orthogonalComplement_orthogonalComplement H).trans (A.orthogonalComplement_anti hKH)

/-- For `H ≤ K`, `x ∈ H⊥` maps into `π_H(K ∩ H⊥)` in `A.orthogonalQuotient H` iff `x ∈ K`. -/
theorem orthogonalQuotientMk_mem_map_addSubgroupOf_iff {H K : AddSubgroup A} (hHK : H ≤ K)
    (x : A.orthogonalComplement H) :
    A.orthogonalQuotientMk H x ∈
        (K.addSubgroupOf (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H) ↔
      (x : A) ∈ K := by
  rw [AddSubgroup.mem_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  simpa only [sub_sub_cancel] using K.sub_mem (AddSubgroup.mem_addSubgroupOf.mp hy)
    (hHK ((A.orthogonalQuotientMk_eq_iff H y x).mp hyx))

/-- Order isomorphism between additive subgroups `Kbar ≤ A.orthogonalQuotient H` and intermediate
subgroups `H ≤ K ≤ H⊥` of `A`, for an isotropic subgroup `H ≤ A`. -/
noncomputable def orthogonalQuotientSubgroupOrderIso {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    AddSubgroup (A.orthogonalQuotient H) ≃o
      { K : AddSubgroup A // H ≤ K ∧ K ≤ A.orthogonalComplement H } :=
  subgroupQuotientOrderIso (A.orthogonalQuotientMk H) (A.orthogonalQuotientMk_surjective H)
    (A.orthogonalQuotientMk_ker H) ((A.isIsotropic_iff_le_orthogonalComplement H).mp hH)

/-- Action of `orthogonalQuotientSubgroupOrderIso` as pullback along `orthogonalQuotientMk` pushed
into `A`. -/
@[simp, grind =] theorem orthogonalQuotientSubgroupOrderIso_apply {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (Kbar : AddSubgroup (A.orthogonalQuotient H)) :
    (orthogonalQuotientSubgroupOrderIso hH Kbar : AddSubgroup A) =
      (Kbar.comap (A.orthogonalQuotientMk H)).map (A.orthogonalComplement H).subtype := by rfl

/-- Inverse action of `orthogonalQuotientSubgroupOrderIso` sending `H ≤ K ≤ H⊥` to `π_H(K ∩ H⊥)`. -/
@[simp, grind =] theorem orthogonalQuotientSubgroupOrderIso_symm_apply {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (K : { K : AddSubgroup A // H ≤ K ∧ K ≤ A.orthogonalComplement H }) :
    (orthogonalQuotientSubgroupOrderIso hH).symm K =
      (K.val.addSubgroupOf (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H) := by rfl

/-- Membership criterion for the intermediate subgroup corresponding to
`Kbar ≤ A.orthogonalQuotient H`. -/
theorem mem_orthogonalQuotientSubgroupOrderIso_iff {H : AddSubgroup A} (hH : A.IsIsotropic H)
    (Kbar : AddSubgroup (A.orthogonalQuotient H)) (x : A) :
    x ∈ (orthogonalQuotientSubgroupOrderIso hH Kbar : AddSubgroup A) ↔
      ∃ hx : x ∈ A.orthogonalComplement H, A.orthogonalQuotientMk H ⟨x, hx⟩ ∈ Kbar := by
  rw [orthogonalQuotientSubgroupOrderIso_apply, AddSubgroup.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨hyx ▸ y.property, by subst hyx; exact hy⟩,
    fun ⟨hx, hmem⟩ ↦ ⟨⟨x, hx⟩, hmem, rfl⟩⟩

/-- For `x ∈ H⊥`, `x` lies in the pullback of `Kbar` if and only if `π_H(x) ∈ Kbar`. -/
theorem coe_mem_orthogonalQuotientSubgroupOrderIso_iff {H : AddSubgroup A} (hH : A.IsIsotropic H)
    (Kbar : AddSubgroup (A.orthogonalQuotient H)) (x : A.orthogonalComplement H) :
    (x : A) ∈ (orthogonalQuotientSubgroupOrderIso hH Kbar : AddSubgroup A) ↔
      A.orthogonalQuotientMk H x ∈ Kbar := by
  rw [mem_orthogonalQuotientSubgroupOrderIso_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.property, h⟩⟩

/-- For arbitrary `H, K ≤ A`, `(π_H(K ∩ H⊥))⊥ = π_H((K ∩ H⊥)⊥ ∩ H⊥)` in `A.orthogonalQuotient H`. -/
theorem orthogonalComplement_map_addSubgroupOf_orthogonalQuotientMk
    (A : FiniteBilinearModule.{u}) (H K : AddSubgroup A) :
    (A.orthogonalQuotient H).orthogonalComplement
        ((K.addSubgroupOf (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H)) =
      ((A.orthogonalComplement (K ⊓ A.orthogonalComplement H)).addSubgroupOf
        (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H) := by
  ext q; induction q using orthogonalQuotient_induction_on with | mk x =>
  rw [(A.orthogonalQuotient H).mem_orthogonalComplement_iff, AddSubgroup.mem_map]
  refine ⟨fun hx ↦ ⟨x, ?_, rfl⟩, ?_⟩
  · rw [AddSubgroup.mem_addSubgroupOf, A.mem_orthogonalComplement_iff]
    exact fun y hy ↦ (A.orthogonalQuotient_pairing_mk H x ⟨y, hy.2⟩).symm.trans
      (hx _ ⟨⟨y, hy.2⟩, hy.1, rfl⟩)
  · rintro ⟨z, hz, hzx⟩ _ ⟨y, hy, rfl⟩; rw [← hzx, A.orthogonalQuotient_pairing_mk]
    exact (A.mem_orthogonalComplement_iff _ z.val).mp hz y.val ⟨hy, y.property⟩

/-- When `K ≤ H⊥`, `(π_H(K))⊥ = π_H(K⊥ ∩ H⊥)` inside `A.orthogonalQuotient H`. -/
theorem orthogonalComplement_map_orthogonalQuotientMk {H K : AddSubgroup A}
    (hKH : K ≤ A.orthogonalComplement H) :
    (A.orthogonalQuotient H).orthogonalComplement
        ((K.addSubgroupOf (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H)) =
      ((A.orthogonalComplement K).addSubgroupOf (A.orthogonalComplement H)).map
        (A.orthogonalQuotientMk H) := by
  rw [A.orthogonalComplement_map_addSubgroupOf_orthogonalQuotientMk H K, inf_eq_left.mpr hKH]

/-- Dual orthogonal-complement formula starting from `Kbar ≤ A.orthogonalQuotient H`. -/
theorem orthogonalComplement_orthogonalQuotient_eq_map {H : AddSubgroup A} (hH : A.IsIsotropic H)
    (Kbar : AddSubgroup (A.orthogonalQuotient H)) :
    (A.orthogonalQuotient H).orthogonalComplement Kbar =
      ((A.orthogonalComplement
          (orthogonalQuotientSubgroupOrderIso hH Kbar : AddSubgroup A)).addSubgroupOf
        (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H) := by
  have hsymm := (orthogonalQuotientSubgroupOrderIso hH).symm_apply_apply Kbar
  rw [orthogonalQuotientSubgroupOrderIso_symm_apply] at hsymm; conv_lhs => rw [← hsymm]
  exact orthogonalComplement_map_orthogonalQuotientMk
    (orthogonalQuotientSubgroupOrderIso hH Kbar).property.2

/-- Pulling back `Kbar⊥` along `orthogonalQuotientSubgroupOrderIso` yields `K⊥`. -/
theorem orthogonalQuotientSubgroupOrderIso_orthogonalComplement {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (Kbar : AddSubgroup (A.orthogonalQuotient H)) :
    (orthogonalQuotientSubgroupOrderIso hH
        ((A.orthogonalQuotient H).orthogonalComplement Kbar) : AddSubgroup A) =
      A.orthogonalComplement (orthogonalQuotientSubgroupOrderIso hH Kbar : AddSubgroup A) := by
  let K := orthogonalQuotientSubgroupOrderIso hH Kbar
  have hHKperp := le_orthogonalComplement_of_le_orthogonalComplement K.property.2
  have hKperpH := A.orthogonalComplement_anti K.property.1
  have heq : (A.orthogonalQuotient H).orthogonalComplement Kbar =
      (orthogonalQuotientSubgroupOrderIso hH).symm
        ⟨A.orthogonalComplement K.val, hHKperp, hKperpH⟩ :=
    (orthogonalComplement_orthogonalQuotient_eq_map hH Kbar).trans
      (orthogonalQuotientSubgroupOrderIso_symm_apply hH ⟨_, hHKperp, hKperpH⟩).symm
  rw [heq, (orthogonalQuotientSubgroupOrderIso hH).apply_symm_apply]

/-- Any element `x ∈ H⊥` lying in `K⊥` projects into the orthogonal complement of `π_H(K ⊓ H⊥)` in
`H⊥ / (H ⊓ H⊥)`. -/
theorem orthogonalQuotientMk_mem_orthogonalComplement_map {H K : AddSubgroup A}
    {x : A.orthogonalComplement H} (hx : (x : A) ∈ A.orthogonalComplement K) :
    A.orthogonalQuotientMk H x ∈ (A.orthogonalQuotient H).orthogonalComplement
      ((K.addSubgroupOf (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H)) := by
  rw [(A.orthogonalQuotient H).mem_orthogonalComplement_iff]
  rintro _ ⟨y, hy, rfl⟩; rw [A.orthogonalQuotient_pairing_mk]
  exact (A.mem_orthogonalComplement_iff K x.val).mp hx y.val hy

/-- For arbitrary `H, K ≤ A`, `π_H(K ∩ H⊥)` is bilinearly isotropic in `A.orthogonalQuotient H`
if and only if `K ∩ H⊥` is bilinearly isotropic in `A`. -/
@[simp, grind =] theorem isIsotropic_map_addSubgroupOf_orthogonalQuotientMk_iff
    (A : FiniteBilinearModule.{u}) (H K : AddSubgroup A) :
    (A.orthogonalQuotient H).IsIsotropic
        ((K.addSubgroupOf (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H)) ↔
      A.IsIsotropic (K ⊓ A.orthogonalComplement H) := by
  rw [(A.orthogonalQuotient H).isIsotropic_def, A.isIsotropic_def]
  refine ⟨fun h x hx y hy ↦ (A.orthogonalQuotient_pairing_mk H ⟨x, hx.2⟩ ⟨y, hy.2⟩).symm.trans
    (h _ ⟨⟨x, hx.2⟩, hx.1, rfl⟩ _ ⟨⟨y, hy.2⟩, hy.1, rfl⟩), ?_⟩
  rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [A.orthogonalQuotient_pairing_mk]
  exact h x.val ⟨hx, x.property⟩ y.val ⟨hy, y.property⟩

/-- For `K ≤ H⊥`, `π_H(K)` is bilinearly isotropic in `A.orthogonalQuotient H` iff `K` is
bilinearly isotropic in `A`. -/
theorem isIsotropic_map_orthogonalQuotientMk_iff {H K : AddSubgroup A}
    (hKH : K ≤ A.orthogonalComplement H) :
    (A.orthogonalQuotient H).IsIsotropic
        ((K.addSubgroupOf (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H)) ↔
      A.IsIsotropic K := by
  rw [A.isIsotropic_map_addSubgroupOf_orthogonalQuotientMk_iff H K, inf_eq_left.mpr hKH]

/-- Under `orthogonalQuotientSubgroupOrderIso`, `Kbar` is bilinearly isotropic in
`A.orthogonalQuotient H` iff its pullback `K` is bilinearly isotropic in `A`. -/
theorem isIsotropic_orthogonalQuotientSubgroupOrderIso_iff {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (Kbar : AddSubgroup (A.orthogonalQuotient H)) :
    A.IsIsotropic (orthogonalQuotientSubgroupOrderIso hH Kbar : AddSubgroup A) ↔
      (A.orthogonalQuotient H).IsIsotropic Kbar := by
  have hsymm := (orthogonalQuotientSubgroupOrderIso hH).symm_apply_apply Kbar
  rw [orthogonalQuotientSubgroupOrderIso_symm_apply] at hsymm; conv_rhs => rw [← hsymm]
  exact (isIsotropic_map_orthogonalQuotientMk_iff
    (orthogonalQuotientSubgroupOrderIso hH Kbar).property.2).symm

/-- Under `orthogonalQuotientSubgroupOrderIso`, `Kbar` is a bilinear Lagrangian of
`A.orthogonalQuotient H` iff its pullback `K` is a bilinear Lagrangian of `A`. -/
theorem isLagrangian_orthogonalQuotientSubgroupOrderIso_iff {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (Kbar : AddSubgroup (A.orthogonalQuotient H)) :
    A.IsLagrangian (orthogonalQuotientSubgroupOrderIso hH Kbar : AddSubgroup A) ↔
      (A.orthogonalQuotient H).IsLagrangian Kbar := by
  rw [A.isLagrangian_def, (A.orthogonalQuotient H).isLagrangian_def,
    ← orthogonalQuotientSubgroupOrderIso_orthogonalComplement hH Kbar,
    Subtype.coe_inj, (orthogonalQuotientSubgroupOrderIso hH).injective.eq_iff]

/-- For `H ≤ K ≤ H⊥`, `π_H(K)` is a bilinear Lagrangian of `A.orthogonalQuotient H` iff `K` is a
bilinear Lagrangian of `A`. -/
theorem isLagrangian_map_orthogonalQuotientMk_iff {H K : AddSubgroup A}
    (hHK : H ≤ K) (hKH : K ≤ A.orthogonalComplement H) :
    (A.orthogonalQuotient H).IsLagrangian
        ((K.addSubgroupOf (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H)) ↔
      A.IsLagrangian K := by
  have hH := (A.isIsotropic_iff_le_orthogonalComplement H).mpr (hHK.trans hKH)
  have h := (isLagrangian_orthogonalQuotientSubgroupOrderIso_iff hH
    ((orthogonalQuotientSubgroupOrderIso hH).symm ⟨K, hHK, hKH⟩)).symm
  rw [(orthogonalQuotientSubgroupOrderIso hH).apply_symm_apply] at h
  rwa [orthogonalQuotientSubgroupOrderIso_symm_apply] at h

end SubgroupCorrespondence

section Tower
variable {A : FiniteBilinearModule.{u}}

private noncomputable def towerProjHom {H K : AddSubgroup A} (hHK : H ≤ K) :
    A.orthogonalComplement K →+ (A.orthogonalQuotient H).orthogonalQuotient
      ((K.addSubgroupOf (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H)) where
  toFun x := (A.orthogonalQuotient H).orthogonalQuotientMk _
    ⟨A.orthogonalQuotientMk H ⟨x.val, A.orthogonalComplement_anti hHK x.property⟩,
      orthogonalQuotientMk_mem_orthogonalComplement_map x.property⟩
  map_zero' := by
    rw [← map_zero ((A.orthogonalQuotient H).orthogonalQuotientMk _)]
    exact congrArg _ (Subtype.ext (map_zero (A.orthogonalQuotientMk H)))
  map_add' x y := by
    rw [← map_add ((A.orthogonalQuotient H).orthogonalQuotientMk _)]
    exact congrArg _ (Subtype.ext (map_add (A.orthogonalQuotientMk H)
      ⟨x.val, A.orthogonalComplement_anti hHK x.property⟩
      ⟨y.val, A.orthogonalComplement_anti hHK y.property⟩))

private theorem towerProjHom_surjective {H K : AddSubgroup A} (hHK : H ≤ K)
    (hKH : K ≤ A.orthogonalComplement H) : Function.Surjective (towerProjHom hHK) := by
  intro q; induction q using orthogonalQuotient_induction_on with | mk z =>
  let zval : A.orthogonalQuotient H := z.val
  have hz : zval ∈ (A.orthogonalQuotient H).orthogonalComplement
      ((K.addSubgroupOf (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H)) := z.property
  rw [orthogonalComplement_map_orthogonalQuotientMk hKH] at hz
  obtain ⟨w, hw, hwz⟩ := AddSubgroup.mem_map.mp hz
  exact ⟨⟨w.val, hw⟩, congrArg ((A.orthogonalQuotient H).orthogonalQuotientMk _) (Subtype.ext hwz)⟩

private theorem towerProjHom_ker {H K : AddSubgroup A} (hHK : H ≤ K) :
    (towerProjHom hHK).ker = (A.orthogonalQuotientMk K).ker := by
  ext x; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, towerProjHom, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, (A.orthogonalQuotient H).orthogonalQuotientMk_eq_zero_iff,
    orthogonalQuotientMk_mem_map_addSubgroupOf_iff hHK, A.orthogonalQuotientMk_eq_zero_iff]

/-- Canonical transitive tower isometry `((A.orthogonalQuotient H).orthogonalQuotient Kbar) ≅
(A.orthogonalQuotient K)` for nested subgroups `H ≤ K ≤ H⊥` of a finite bilinear module `A`,
sending the nested quotient class of `x ∈ K⊥ ≤ H⊥` to `A.orthogonalQuotientMk K x`. -/
noncomputable def orthogonalQuotientTowerIsometry {H K : AddSubgroup A}
    (hHK : H ≤ K) (hKH : K ≤ A.orthogonalComplement H) :
    Isometry ((A.orthogonalQuotient H).orthogonalQuotient
        ((K.addSubgroupOf (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H)))
      (A.orthogonalQuotient K) where
  toAddEquiv := addEquivOfSurjectiveOfKerEq (towerProjHom hHK) (towerProjHom_surjective hHK hKH)
    (A.orthogonalQuotientMk K) (A.orthogonalQuotientMk_surjective K) (towerProjHom_ker hHK)
  map_pairing' q r := by
    obtain ⟨x, rfl⟩ := towerProjHom_surjective hHK hKH q
    obtain ⟨y, rfl⟩ := towerProjHom_surjective hHK hKH r
    rw [addEquivOfSurjectiveOfKerEq_apply, addEquivOfSurjectiveOfKerEq_apply,
      A.orthogonalQuotient_pairing_mk]; symm
    change ((A.orthogonalQuotient H).orthogonalQuotient _).pairing
      ((A.orthogonalQuotient H).orthogonalQuotientMk _ _)
      ((A.orthogonalQuotient H).orthogonalQuotientMk _ _) = A.pairing x.val y.val
    rw [(A.orthogonalQuotient H).orthogonalQuotient_pairing_mk, A.orthogonalQuotient_pairing_mk]

/-- Forward evaluation of `orthogonalQuotientTowerIsometry` on nested quotient representatives. -/
@[simp, grind =] theorem orthogonalQuotientTowerIsometry_apply {H K : AddSubgroup A}
    (hHK : H ≤ K) (hKH : K ≤ A.orthogonalComplement H) (x : A.orthogonalComplement K)
    (hxH : (x : A) ∈ A.orthogonalComplement H := A.orthogonalComplement_anti hHK x.property)
    (hxbar : A.orthogonalQuotientMk H ⟨x.val, hxH⟩ ∈ (A.orthogonalQuotient H).orthogonalComplement
      ((K.addSubgroupOf (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H)) :=
      orthogonalQuotientMk_mem_orthogonalComplement_map x.property) :
    orthogonalQuotientTowerIsometry hHK hKH ((A.orthogonalQuotient H).orthogonalQuotientMk
      ((K.addSubgroupOf (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H))
      ⟨A.orthogonalQuotientMk H ⟨x.val, hxH⟩, hxbar⟩) = A.orthogonalQuotientMk K x :=
  addEquivOfSurjectiveOfKerEq_apply (towerProjHom hHK) (towerProjHom_surjective hHK hKH)
    (A.orthogonalQuotientMk K) (A.orthogonalQuotientMk_surjective K) (towerProjHom_ker hHK) x

/-- Inverse evaluation of `orthogonalQuotientTowerIsometry` on representatives in `K⊥ / K`. -/
@[simp, grind =] theorem orthogonalQuotientTowerIsometry_symm_apply {H K : AddSubgroup A}
    (hHK : H ≤ K) (hKH : K ≤ A.orthogonalComplement H) (x : A.orthogonalComplement K) :
    (orthogonalQuotientTowerIsometry hHK hKH).symm (A.orthogonalQuotientMk K x) =
      (A.orthogonalQuotient H).orthogonalQuotientMk
        ((K.addSubgroupOf (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H))
        ⟨A.orthogonalQuotientMk H ⟨x.val, A.orthogonalComplement_anti hHK x.property⟩,
          orthogonalQuotientMk_mem_orthogonalComplement_map x.property⟩ := by
  apply EquivLike.injective (orthogonalQuotientTowerIsometry hHK hKH)
  rw [(orthogonalQuotientTowerIsometry hHK hKH).apply_symm_apply,
    orthogonalQuotientTowerIsometry_apply]

end Tower

section Metabolic
variable {A : FiniteBilinearModule.{u}}

/-- Unconditional metabolic lift: if `A.orthogonalQuotient H` is metabolic for an isotropic
subgroup `H ≤ A`, then `A` is metabolic (without any nondegeneracy hypothesis on `A`). -/
theorem isMetabolic_of_isMetabolic_orthogonalQuotient {H : AddSubgroup A} (hH : A.IsIsotropic H)
    (hM : (A.orthogonalQuotient H).IsMetabolic) : A.IsMetabolic := by
  obtain ⟨Lbar, hLbar⟩ := (A.orthogonalQuotient H).isMetabolic_def.mp hM
  exact ⟨_, (isLagrangian_orthogonalQuotientSubgroupOrderIso_iff hH Lbar).mpr hLbar⟩

/-- Nondegenerate Lagrangian descent: in a nondegenerate finite bilinear module `A`, for any
isotropic subgroup `H ≤ A` and any Lagrangian `L ≤ A`, `π_H(L ∩ H⊥)` is a Lagrangian of
`A.orthogonalQuotient H`. -/
theorem IsNondegenerate.isLagrangian_map_orthogonalQuotientMk (hA : A.IsNondegenerate)
    {H L : AddSubgroup A} (hH : A.IsIsotropic H) (hL : A.IsLagrangian L) :
    (A.orthogonalQuotient H).IsLagrangian
      (((L ⊓ A.orthogonalComplement H).addSubgroupOf (A.orthogonalComplement H)).map
        (A.orthogonalQuotientMk H)) := by
  rw [(A.orthogonalQuotient H).isLagrangian_def, AddSubgroup.inf_addSubgroupOf_right,
    A.orthogonalComplement_map_addSubgroupOf_orthogonalQuotientMk H L,
    hA.orthogonalComplement_inf L (A.orthogonalComplement H), ← (A.isLagrangian_def L).mp hL,
    hA.orthogonalComplement_orthogonalComplement H,
    addSubgroupOf_sup_of_le L ((A.isIsotropic_iff_le_orthogonalComplement H).mp hH),
    AddSubgroup.map_sup, ← A.orthogonalQuotientMk_ker H, AddSubgroup.map_ker_self, sup_bot_eq]

/-- In a nondegenerate finite bilinear module `A`, for every isotropic subgroup `H ≤ A`,
`A.orthogonalQuotient H` is metabolic if and only if `A` is metabolic. -/
theorem IsNondegenerate.isMetabolic_orthogonalQuotient_iff (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    (A.orthogonalQuotient H).IsMetabolic ↔ A.IsMetabolic :=
  ⟨isMetabolic_of_isMetabolic_orthogonalQuotient hH, fun hM ↦ by
    obtain ⟨L, hL⟩ := A.isMetabolic_def.mp hM
    exact ⟨_, hA.isLagrangian_map_orthogonalQuotientMk hH hL⟩⟩

end Metabolic

end FiniteBilinearModule

/-! ## Quadratic subgroup correspondence, tower law, metabolic reduction, and witnesses -/

namespace FiniteQuadraticModule

section SubgroupCorrespondence
variable {A : FiniteQuadraticModule.{u}}

private noncomputable def qUnderlyingIsometry {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    FiniteBilinearModule.Isometry (A.orthogonalQuotient H hH).toFiniteBilinearModule
      (A.toFiniteBilinearModule.orthogonalQuotient H) where
  toAddEquiv := A.orthogonalQuotientUnderlyingEquiv H hH
  map_pairing' q r := by
    induction q using orthogonalQuotient_induction_on with | mk x =>
    induction r using orthogonalQuotient_induction_on with | mk y =>
    rw [A.orthogonalQuotientUnderlyingEquiv_orthogonalQuotientMk,
      A.orthogonalQuotientUnderlyingEquiv_orthogonalQuotientMk,
      A.toFiniteBilinearModule.orthogonalQuotient_pairing_mk, A.orthogonalQuotient_pairing_mk]

private theorem mem_map_addEquiv {G₁ G₂ : Type*} [AddGroup G₁] [AddGroup G₂] (e : G₁ ≃+ G₂)
    (S : AddSubgroup G₁) (x : G₁) : e x ∈ S.map (e : G₁ →+ G₂) ↔ x ∈ S := by
  simp [AddSubgroup.mem_map]

private theorem qUnderlying_comp_mk {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    ((A.orthogonalQuotientUnderlyingEquiv H hH : _ →+ _).comp (A.orthogonalQuotientMk H hH)) =
      A.toFiniteBilinearModule.orthogonalQuotientMk H := by
  ext x; exact A.orthogonalQuotientUnderlyingEquiv_orthogonalQuotientMk H hH x

private theorem map_qUnderlying_map_mk {H : AddSubgroup A} (hH : A.IsIsotropic H)
    (S : AddSubgroup (A.toFiniteBilinearModule.orthogonalComplement H)) :
    (S.map (A.orthogonalQuotientMk H hH)).map
        (A.orthogonalQuotientUnderlyingEquiv H hH : _ →+ _) =
      S.map (A.toFiniteBilinearModule.orthogonalQuotientMk H) := by
  rw [AddSubgroup.map_map, qUnderlying_comp_mk hH]

/-- For `H ≤ K`, `x ∈ H⊥` maps into `π_H(K ∩ H⊥)` in `A.orthogonalQuotient H hH` iff `x ∈ K`. -/
theorem orthogonalQuotientMk_mem_map_addSubgroupOf_iff {H K : AddSubgroup A}
    (hH : A.IsIsotropic H) (hHK : H ≤ K) (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    A.orthogonalQuotientMk H hH x ∈
      (K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
        (A.orthogonalQuotientMk H hH) ↔ (x : A) ∈ K := by
  rw [← mem_map_addEquiv (A.orthogonalQuotientUnderlyingEquiv H hH),
    A.orthogonalQuotientUnderlyingEquiv_orthogonalQuotientMk, map_qUnderlying_map_mk hH]
  exact FiniteBilinearModule.orthogonalQuotientMk_mem_map_addSubgroupOf_iff hHK x

/-- Order isomorphism between additive subgroups `Kbar ≤ A.orthogonalQuotient H hH` and
intermediate subgroups `H ≤ K ≤ H⊥` of `A`, for a quadratically isotropic subgroup `H ≤ A`. -/
noncomputable def orthogonalQuotientSubgroupOrderIso {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    AddSubgroup (A.orthogonalQuotient H hH) ≃o
      { K : AddSubgroup A // H ≤ K ∧ K ≤ A.toFiniteBilinearModule.orthogonalComplement H } :=
  (A.orthogonalQuotientUnderlyingEquiv H hH).mapAddSubgroup.trans
    (FiniteBilinearModule.orthogonalQuotientSubgroupOrderIso hH.toFiniteBilinearModule)

/-- Action of `FiniteQuadraticModule.orthogonalQuotientSubgroupOrderIso` as pullback along
`orthogonalQuotientMk` pushed into `A`. -/
@[simp, grind =] theorem orthogonalQuotientSubgroupOrderIso_apply {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (Kbar : AddSubgroup (A.orthogonalQuotient H hH)) :
    (orthogonalQuotientSubgroupOrderIso hH Kbar : AddSubgroup A) =
      (Kbar.comap (A.orthogonalQuotientMk H hH)).map
        (A.toFiniteBilinearModule.orthogonalComplement H).subtype := by
  change ((Kbar.map (A.orthogonalQuotientUnderlyingEquiv H hH : _ →+ _)).comap
    (A.toFiniteBilinearModule.orthogonalQuotientMk H)).map _ = _
  rw [← qUnderlying_comp_mk hH, ← AddSubgroup.comap_comap,
    AddSubgroup.comap_map_eq_self_of_injective (A.orthogonalQuotientUnderlyingEquiv H hH).injective]

/-- Inverse action of `FiniteQuadraticModule.orthogonalQuotientSubgroupOrderIso` sending
`H ≤ K ≤ H⊥` to `π_H(K ∩ H⊥)`. -/
@[simp, grind =] theorem orthogonalQuotientSubgroupOrderIso_symm_apply {H : AddSubgroup A}
    (hH : A.IsIsotropic H)
    (K : { K : AddSubgroup A // H ≤ K ∧ K ≤ A.toFiniteBilinearModule.orthogonalComplement H }) :
    (orthogonalQuotientSubgroupOrderIso hH).symm K =
      (K.val.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
        (A.orthogonalQuotientMk H hH) := by
  apply (A.orthogonalQuotientUnderlyingEquiv H hH).mapAddSubgroup.injective
  simp only [orthogonalQuotientSubgroupOrderIso, OrderIso.symm_trans_apply,
    OrderIso.apply_symm_apply, FiniteBilinearModule.orthogonalQuotientSubgroupOrderIso_symm_apply,
    AddEquiv.mapAddSubgroup_apply]
  exact (map_qUnderlying_map_mk hH _).symm

/-- Membership criterion for the intermediate subgroup corresponding to
`Kbar ≤ A.orthogonalQuotient H hH`. -/
theorem mem_orthogonalQuotientSubgroupOrderIso_iff {H : AddSubgroup A} (hH : A.IsIsotropic H)
    (Kbar : AddSubgroup (A.orthogonalQuotient H hH)) (x : A) :
    x ∈ (orthogonalQuotientSubgroupOrderIso hH Kbar : AddSubgroup A) ↔
      ∃ hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H,
        A.orthogonalQuotientMk H hH ⟨x, hx⟩ ∈ Kbar := by
  rw [orthogonalQuotientSubgroupOrderIso, OrderIso.trans_apply,
    FiniteBilinearModule.mem_orthogonalQuotientSubgroupOrderIso_iff]
  refine exists_congr fun hx ↦ ?_
  rw [AddEquiv.mapAddSubgroup_apply,
    ← A.orthogonalQuotientUnderlyingEquiv_orthogonalQuotientMk H hH ⟨x, hx⟩]
  exact mem_map_addEquiv (A.orthogonalQuotientUnderlyingEquiv H hH) Kbar _

/-- For `x ∈ H⊥`, `x` lies in the pullback of `Kbar` if and only if `π_H(x) ∈ Kbar`. -/
theorem coe_mem_orthogonalQuotientSubgroupOrderIso_iff {H : AddSubgroup A} (hH : A.IsIsotropic H)
    (Kbar : AddSubgroup (A.orthogonalQuotient H hH))
    (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    (x : A) ∈ (orthogonalQuotientSubgroupOrderIso hH Kbar : AddSubgroup A) ↔
      A.orthogonalQuotientMk H hH x ∈ Kbar := by
  rw [mem_orthogonalQuotientSubgroupOrderIso_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.property, h⟩⟩

/-- For arbitrary `K ≤ A`, `(π_H(K ∩ H⊥))⊥ = π_H((K ∩ H⊥)⊥ ∩ H⊥)` in `A.orthogonalQuotient H hH`. -/
theorem orthogonalComplement_map_addSubgroupOf_orthogonalQuotientMk {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (K : AddSubgroup A) :
    (A.orthogonalQuotient H hH).toFiniteBilinearModule.orthogonalComplement
        ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
          (A.orthogonalQuotientMk H hH)) =
      ((A.toFiniteBilinearModule.orthogonalComplement
          (K ⊓ A.toFiniteBilinearModule.orthogonalComplement H)).addSubgroupOf
        (A.toFiniteBilinearModule.orthogonalComplement H)).map (A.orthogonalQuotientMk H hH) := by
  apply (A.orthogonalQuotientUnderlyingEquiv H hH).mapAddSubgroup.injective
  simp only [AddEquiv.mapAddSubgroup_apply]
  refine ((qUnderlyingIsometry hH).map_orthogonalComplement (H := _)).trans ?_
  change (A.toFiniteBilinearModule.orthogonalQuotient H).orthogonalComplement
      (((K.addSubgroupOf _).map (A.orthogonalQuotientMk H hH)).map
        (A.orthogonalQuotientUnderlyingEquiv H hH : _ →+ _)) = _
  rw [map_qUnderlying_map_mk hH, map_qUnderlying_map_mk hH]
  exact A.toFiniteBilinearModule.orthogonalComplement_map_addSubgroupOf_orthogonalQuotientMk H K

/-- When `K ≤ H⊥`, `(π_H(K))⊥ = π_H(K⊥ ∩ H⊥)` inside `A.orthogonalQuotient H hH`. -/
theorem orthogonalComplement_map_orthogonalQuotientMk {H K : AddSubgroup A}
    (hH : A.IsIsotropic H) (hKH : K ≤ A.toFiniteBilinearModule.orthogonalComplement H) :
    (A.orthogonalQuotient H hH).toFiniteBilinearModule.orthogonalComplement
        ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
          (A.orthogonalQuotientMk H hH)) =
      ((A.toFiniteBilinearModule.orthogonalComplement K).addSubgroupOf
        (A.toFiniteBilinearModule.orthogonalComplement H)).map (A.orthogonalQuotientMk H hH) := by
  rw [orthogonalComplement_map_addSubgroupOf_orthogonalQuotientMk hH K, inf_eq_left.mpr hKH]

/-- Dual orthogonal-complement formula starting from `Kbar ≤ A.orthogonalQuotient H hH`. -/
theorem orthogonalComplement_orthogonalQuotient_eq_map {H : AddSubgroup A} (hH : A.IsIsotropic H)
    (Kbar : AddSubgroup (A.orthogonalQuotient H hH)) :
    (A.orthogonalQuotient H hH).toFiniteBilinearModule.orthogonalComplement Kbar =
      ((A.toFiniteBilinearModule.orthogonalComplement
          (orthogonalQuotientSubgroupOrderIso hH Kbar : AddSubgroup A)).addSubgroupOf
        (A.toFiniteBilinearModule.orthogonalComplement H)).map (A.orthogonalQuotientMk H hH) := by
  apply (A.orthogonalQuotientUnderlyingEquiv H hH).mapAddSubgroup.injective
  simp only [AddEquiv.mapAddSubgroup_apply]
  refine ((qUnderlyingIsometry hH).map_orthogonalComplement (H := Kbar)).trans ?_
  rw [map_qUnderlying_map_mk hH]
  exact FiniteBilinearModule.orthogonalComplement_orthogonalQuotient_eq_map
    hH.toFiniteBilinearModule (Kbar.map (A.orthogonalQuotientUnderlyingEquiv H hH))

/-- Pulling back `Kbar⊥` along `FiniteQuadraticModule.orthogonalQuotientSubgroupOrderIso` yields
`K⊥`. -/
theorem orthogonalQuotientSubgroupOrderIso_orthogonalComplement {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (Kbar : AddSubgroup (A.orthogonalQuotient H hH)) :
    (orthogonalQuotientSubgroupOrderIso hH
        ((A.orthogonalQuotient H hH).toFiniteBilinearModule.orthogonalComplement Kbar) :
        AddSubgroup A) =
      A.toFiniteBilinearModule.orthogonalComplement
        (orthogonalQuotientSubgroupOrderIso hH Kbar : AddSubgroup A) := by
  change (FiniteBilinearModule.orthogonalQuotientSubgroupOrderIso
      hH.toFiniteBilinearModule
      (((A.orthogonalQuotient H hH).toFiniteBilinearModule.orthogonalComplement Kbar).map
        (qUnderlyingIsometry hH).toAddEquiv) : AddSubgroup A) = _
  rw [(qUnderlyingIsometry hH).map_orthogonalComplement]
  exact FiniteBilinearModule.orthogonalQuotientSubgroupOrderIso_orthogonalComplement
    hH.toFiniteBilinearModule (Kbar.map (A.orthogonalQuotientUnderlyingEquiv H hH))

/-- For quadratic-isotropic `H ≤ A`, any element `x ∈ H⊥` lying in `K⊥` projects into the
orthogonal complement of `π_H(K ⊓ H⊥)` in `H⊥ / H`. -/
theorem orthogonalQuotientMk_mem_orthogonalComplement_map {H K : AddSubgroup A}
    (hH : A.IsIsotropic H) {x : A.toFiniteBilinearModule.orthogonalComplement H}
    (hx : (x : A) ∈ A.toFiniteBilinearModule.orthogonalComplement K) :
    A.orthogonalQuotientMk H hH x ∈
      (A.orthogonalQuotient H hH).toFiniteBilinearModule.orthogonalComplement
        ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
          (A.orthogonalQuotientMk H hH)) := by
  rw [← mem_map_addEquiv (qUnderlyingIsometry hH).toAddEquiv,
    (qUnderlyingIsometry hH).map_orthogonalComplement]
  change (A.orthogonalQuotientUnderlyingEquiv H hH) (A.orthogonalQuotientMk H hH x) ∈
      (A.toFiniteBilinearModule.orthogonalQuotient H).orthogonalComplement
        (((K.addSubgroupOf _).map (A.orthogonalQuotientMk H hH)).map
          (A.orthogonalQuotientUnderlyingEquiv H hH : _ →+ _))
  rw [A.orthogonalQuotientUnderlyingEquiv_orthogonalQuotientMk, map_qUnderlying_map_mk hH]
  exact FiniteBilinearModule.orthogonalQuotientMk_mem_orthogonalComplement_map hx

/-- For arbitrary `K ≤ A`, `π_H(K ∩ H⊥)` is quadratically isotropic in `A.orthogonalQuotient H hH`
if and only if `K ∩ H⊥` is quadratically isotropic in `A`. -/
@[simp, grind =] theorem isIsotropic_map_addSubgroupOf_orthogonalQuotientMk_iff {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (K : AddSubgroup A) :
    (A.orthogonalQuotient H hH).IsIsotropic
        ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
          (A.orthogonalQuotientMk H hH)) ↔
      A.IsIsotropic (K ⊓ A.toFiniteBilinearModule.orthogonalComplement H) := by
  rw [(A.orthogonalQuotient H hH).isIsotropic_def, A.isIsotropic_def]
  refine ⟨fun h x hx ↦ (A.orthogonalQuotient_quadratic_mk H hH ⟨x, hx.2⟩).symm.trans
    (h _ ⟨⟨x, hx.2⟩, hx.1, rfl⟩), ?_⟩
  rintro h _ ⟨x, hx, rfl⟩
  rw [A.orthogonalQuotient_quadratic_mk]; exact h x.val ⟨hx, x.property⟩

/-- The image `π_H(K ∩ H⊥)` of any quadratically isotropic subgroup `K ≤ A` is quadratically
isotropic in `A.orthogonalQuotient H hH`. -/
theorem IsIsotropic.map_orthogonalQuotientMk {H K : AddSubgroup A} (hK : A.IsIsotropic K)
    (hH : A.IsIsotropic H) :
    (A.orthogonalQuotient H hH).IsIsotropic
      ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
        (A.orthogonalQuotientMk H hH)) :=
  (isIsotropic_map_addSubgroupOf_orthogonalQuotientMk_iff hH K).mpr
    (hK.mono inf_le_left)

/-- For `K ≤ H⊥`, `π_H(K)` is quadratically isotropic in `A.orthogonalQuotient H hH` iff `K` is
quadratically isotropic in `A`. -/
theorem isIsotropic_map_orthogonalQuotientMk_iff {H K : AddSubgroup A} (hH : A.IsIsotropic H)
    (hKH : K ≤ A.toFiniteBilinearModule.orthogonalComplement H) :
    (A.orthogonalQuotient H hH).IsIsotropic
        ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
          (A.orthogonalQuotientMk H hH)) ↔ A.IsIsotropic K := by
  rw [isIsotropic_map_addSubgroupOf_orthogonalQuotientMk_iff hH K, inf_eq_left.mpr hKH]

/-- For `K ≤ H⊥` with `H` quadratically isotropic, `π_H(K)` is bilinearly isotropic in
`(A.orthogonalQuotient H hH).toFiniteBilinearModule` iff `K` is bilinearly isotropic in `A`. -/
theorem isIsotropic_toFiniteBilinearModule_map_orthogonalQuotientMk_iff {H K : AddSubgroup A}
    (hH : A.IsIsotropic H) (hKH : K ≤ A.toFiniteBilinearModule.orthogonalComplement H) :
    (A.orthogonalQuotient H hH).toFiniteBilinearModule.IsIsotropic
        ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
          (A.orthogonalQuotientMk H hH)) ↔ A.toFiniteBilinearModule.IsIsotropic K := by
  rw [← (qUnderlyingIsometry hH).isIsotropic_map_iff]
  change (A.toFiniteBilinearModule.orthogonalQuotient H).IsIsotropic
      (((K.addSubgroupOf _).map (A.orthogonalQuotientMk H hH)).map
        (A.orthogonalQuotientUnderlyingEquiv H hH : _ →+ _)) ↔ _
  rw [map_qUnderlying_map_mk hH]
  exact FiniteBilinearModule.isIsotropic_map_orthogonalQuotientMk_iff hKH

/-- Under `FiniteQuadraticModule.orthogonalQuotientSubgroupOrderIso`, `Kbar` is quadratically
isotropic in `A.orthogonalQuotient H hH` iff its pullback `K` is quadratically isotropic in `A`. -/
theorem isIsotropic_orthogonalQuotientSubgroupOrderIso_iff {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (Kbar : AddSubgroup (A.orthogonalQuotient H hH)) :
    A.IsIsotropic (orthogonalQuotientSubgroupOrderIso hH Kbar : AddSubgroup A) ↔
      (A.orthogonalQuotient H hH).IsIsotropic Kbar := by
  have hsymm := (orthogonalQuotientSubgroupOrderIso hH).symm_apply_apply Kbar
  rw [orthogonalQuotientSubgroupOrderIso_symm_apply] at hsymm; conv_rhs => rw [← hsymm]
  exact (isIsotropic_map_orthogonalQuotientMk_iff hH
    (orthogonalQuotientSubgroupOrderIso hH Kbar).property.2).symm

/-- Under `FiniteQuadraticModule.orthogonalQuotientSubgroupOrderIso`, the pullback of `Kbar` is
bilinearly isotropic in `A` iff `Kbar` is bilinearly isotropic in `A.orthogonalQuotient H hH`. -/
theorem isIsotropic_toFiniteBilinearModule_orthogonalQuotientSubgroupOrderIso_iff
    {H : AddSubgroup A} (hH : A.IsIsotropic H) (Kbar : AddSubgroup (A.orthogonalQuotient H hH)) :
    A.toFiniteBilinearModule.IsIsotropic
        (orthogonalQuotientSubgroupOrderIso hH Kbar : AddSubgroup A) ↔
      (A.orthogonalQuotient H hH).toFiniteBilinearModule.IsIsotropic Kbar := by
  rw [← (qUnderlyingIsometry hH).isIsotropic_map_iff]
  exact FiniteBilinearModule.isIsotropic_orthogonalQuotientSubgroupOrderIso_iff
    hH.toFiniteBilinearModule (Kbar.map (A.orthogonalQuotientUnderlyingEquiv H hH))

/-- Under `FiniteQuadraticModule.orthogonalQuotientSubgroupOrderIso`, `Kbar` is a quadratic
Lagrangian of `A.orthogonalQuotient H hH` iff its pullback `K` is a quadratic Lagrangian of `A`. -/
theorem isLagrangian_orthogonalQuotientSubgroupOrderIso_iff {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (Kbar : AddSubgroup (A.orthogonalQuotient H hH)) :
    A.IsLagrangian (orthogonalQuotientSubgroupOrderIso hH Kbar : AddSubgroup A) ↔
      (A.orthogonalQuotient H hH).IsLagrangian Kbar := by
  rw [A.isLagrangian_def, (A.orthogonalQuotient H hH).isLagrangian_def,
    isIsotropic_orthogonalQuotientSubgroupOrderIso_iff hH Kbar,
    ← (qUnderlyingIsometry hH).isLagrangian_map_iff]
  refine and_congr_right fun _ ↦ ?_
  change A.toFiniteBilinearModule.IsLagrangian
      (FiniteBilinearModule.orthogonalQuotientSubgroupOrderIso
        hH.toFiniteBilinearModule
        (Kbar.map ((qUnderlyingIsometry hH).toAddEquiv : _ →+ _)) : AddSubgroup A) ↔ _
  exact FiniteBilinearModule.isLagrangian_orthogonalQuotientSubgroupOrderIso_iff
    hH.toFiniteBilinearModule
    (Kbar.map ((qUnderlyingIsometry hH).toAddEquiv : _ →+ _))

/-- For `H ≤ K ≤ H⊥` with `H` quadratically isotropic, `π_H(K)` is a quadratic Lagrangian of
`A.orthogonalQuotient H hH` iff `K` is a quadratic Lagrangian of `A`. -/
theorem isLagrangian_map_orthogonalQuotientMk_iff {H K : AddSubgroup A} (hH : A.IsIsotropic H)
    (hHK : H ≤ K) (hKH : K ≤ A.toFiniteBilinearModule.orthogonalComplement H) :
    (A.orthogonalQuotient H hH).IsLagrangian
        ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
          (A.orthogonalQuotientMk H hH)) ↔ A.IsLagrangian K := by
  have h := (isLagrangian_orthogonalQuotientSubgroupOrderIso_iff hH
    ((orthogonalQuotientSubgroupOrderIso hH).symm ⟨K, hHK, hKH⟩)).symm
  rw [(orthogonalQuotientSubgroupOrderIso hH).apply_symm_apply] at h
  rwa [orthogonalQuotientSubgroupOrderIso_symm_apply] at h

end SubgroupCorrespondence

section Tower
variable {A : FiniteQuadraticModule.{u}}

/-- For nested quadratically isotropic subgroups `H ≤ K ≤ A`, `K ≤ H⊥` since `K ≤ K⊥ ≤ H⊥`. -/
theorem IsIsotropic.le_orthogonalComplement_of_le {H K : AddSubgroup A} (hK : A.IsIsotropic K)
    (hHK : H ≤ K) : K ≤ A.toFiniteBilinearModule.orthogonalComplement H :=
  hK.le_orthogonalComplement.trans
    (A.toFiniteBilinearModule.orthogonalComplement_anti hHK)

private noncomputable def qTowerBilinearIsometry {H K : AddSubgroup A}
    (hH : A.IsIsotropic H) (hK : A.IsIsotropic K) (hHK : H ≤ K) :
    FiniteBilinearModule.Isometry
      ((A.orthogonalQuotient H hH).orthogonalQuotient
        ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
          (A.orthogonalQuotientMk H hH)) (hK.map_orthogonalQuotientMk hH)).toFiniteBilinearModule
      (A.orthogonalQuotient K hK).toFiniteBilinearModule :=
  ((qUnderlyingIsometry (hK.map_orthogonalQuotientMk hH)).trans
    ((qUnderlyingIsometry hH).orthogonalQuotientEquiv
      (show ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
          (A.orthogonalQuotientMk H hH)).map ((qUnderlyingIsometry hH).toAddEquiv : _ →+ _) =
          (K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
            (A.toFiniteBilinearModule.orthogonalQuotientMk H) from
        map_qUnderlying_map_mk hH _))).trans
    ((FiniteBilinearModule.orthogonalQuotientTowerIsometry hHK
      (hK.le_orthogonalComplement_of_le hHK)).trans (qUnderlyingIsometry hK).symm)

private theorem qTowerBilinearIsometry_apply {H K : AddSubgroup A}
    (hH : A.IsIsotropic H) (hK : A.IsIsotropic K) (hHK : H ≤ K)
    (x : A.toFiniteBilinearModule.orthogonalComplement K)
    (hxH : (x : A) ∈ A.toFiniteBilinearModule.orthogonalComplement H :=
      A.toFiniteBilinearModule.orthogonalComplement_anti hHK x.property)
    (hxbar : A.orthogonalQuotientMk H hH ⟨x.val, hxH⟩ ∈
      (A.orthogonalQuotient H hH).toFiniteBilinearModule.orthogonalComplement
        ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
          (A.orthogonalQuotientMk H hH)) :=
      orthogonalQuotientMk_mem_orthogonalComplement_map hH x.property) :
    qTowerBilinearIsometry hH hK hHK ((A.orthogonalQuotient H hH).orthogonalQuotientMk
      ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
        (A.orthogonalQuotientMk H hH)) (hK.map_orthogonalQuotientMk hH)
      ⟨A.orthogonalQuotientMk H hH ⟨x.val, hxH⟩, hxbar⟩) = A.orthogonalQuotientMk K hK x := by
  simp only [qTowerBilinearIsometry, FiniteBilinearModule.Isometry.trans_apply]
  have h1 : qUnderlyingIsometry (hK.map_orthogonalQuotientMk hH)
      ((A.orthogonalQuotient H hH).orthogonalQuotientMk _ (hK.map_orthogonalQuotientMk hH)
        ⟨A.orthogonalQuotientMk H hH ⟨x.val, hxH⟩, hxbar⟩) =
      (A.orthogonalQuotient H hH).toFiniteBilinearModule.orthogonalQuotientMk _
        ⟨A.orthogonalQuotientMk H hH ⟨x.val, hxH⟩, hxbar⟩ :=
    (A.orthogonalQuotient H hH).orthogonalQuotientUnderlyingEquiv_orthogonalQuotientMk _ _ _
  rw [h1, FiniteBilinearModule.Isometry.orthogonalQuotientEquiv_orthogonalQuotientMk]
  have h2 : (qUnderlyingIsometry hH) (A.orthogonalQuotientMk H hH ⟨x.val, hxH⟩) =
      A.toFiniteBilinearModule.orthogonalQuotientMk H ⟨x.val, hxH⟩ :=
    A.orthogonalQuotientUnderlyingEquiv_orthogonalQuotientMk H hH ⟨x.val, hxH⟩
  simp only [h2]
  rw [FiniteBilinearModule.orthogonalQuotientTowerIsometry_apply hHK
    (hK.le_orthogonalComplement_of_le hHK) x]
  apply (qUnderlyingIsometry hK).toAddEquiv.injective
  change (qUnderlyingIsometry hK) ((qUnderlyingIsometry hK).symm _) =
    (A.orthogonalQuotientUnderlyingEquiv K hK) (A.orthogonalQuotientMk K hK x)
  rw [FiniteBilinearModule.Isometry.apply_symm_apply]
  exact (A.orthogonalQuotientUnderlyingEquiv_orthogonalQuotientMk K hK x).symm

/-- Canonical transitive tower isometry
`((A.orthogonalQuotient H hH).orthogonalQuotient Kbar hKbar) ≅ (A.orthogonalQuotient K hK)`
for nested quadratically isotropic subgroups `H ≤ K` of a finite quadratic module `A`, sending the
nested quotient class of `x ∈ K⊥ ≤ H⊥` to `A.orthogonalQuotientMk K hK x`. -/
noncomputable def orthogonalQuotientTowerIsometry {H K : AddSubgroup A}
    (hH : A.IsIsotropic H) (hK : A.IsIsotropic K) (hHK : H ≤ K) :
    Isometry ((A.orthogonalQuotient H hH).orthogonalQuotient
        ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
          (A.orthogonalQuotientMk H hH)) (hK.map_orthogonalQuotientMk hH))
      (A.orthogonalQuotient K hK) where
  toLinearEquiv := (qTowerBilinearIsometry hH hK hHK).toAddEquiv.toIntLinearEquiv
  map_app' q := by
    induction q using orthogonalQuotient_induction_on with | mk z =>
    rcases z with ⟨z, hz⟩
    have hz' : z ∈ ((A.toFiniteBilinearModule.orthogonalComplement K).addSubgroupOf
        (A.toFiniteBilinearModule.orthogonalComplement H)).map (A.orthogonalQuotientMk H hH) := by
      rwa [← orthogonalComplement_map_orthogonalQuotientMk hH
        (hK.le_orthogonalComplement_of_le hHK)]
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hz'
    change (A.orthogonalQuotient K hK).quadratic
      (qTowerBilinearIsometry hH hK hHK ((A.orthogonalQuotient H hH).orthogonalQuotientMk _ _ _)) =
      _
    rw [qTowerBilinearIsometry_apply hH hK hHK ⟨w.val, hw⟩ w.property,
      A.orthogonalQuotient_quadratic_mk,
      (A.orthogonalQuotient H hH).orthogonalQuotient_quadratic_mk,
      A.orthogonalQuotient_quadratic_mk]

/-- Forward evaluation of `FiniteQuadraticModule.orthogonalQuotientTowerIsometry` on nested
quotient representatives. -/
@[simp, grind =] theorem orthogonalQuotientTowerIsometry_apply {H K : AddSubgroup A}
    (hH : A.IsIsotropic H) (hK : A.IsIsotropic K) (hHK : H ≤ K)
    (x : A.toFiniteBilinearModule.orthogonalComplement K)
    (hxH : (x : A) ∈ A.toFiniteBilinearModule.orthogonalComplement H :=
      A.toFiniteBilinearModule.orthogonalComplement_anti hHK x.property)
    (hxbar : A.orthogonalQuotientMk H hH ⟨x.val, hxH⟩ ∈
      (A.orthogonalQuotient H hH).toFiniteBilinearModule.orthogonalComplement
        ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
          (A.orthogonalQuotientMk H hH)) :=
      orthogonalQuotientMk_mem_orthogonalComplement_map hH x.property) :
    orthogonalQuotientTowerIsometry hH hK hHK ((A.orthogonalQuotient H hH).orthogonalQuotientMk
      ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
        (A.orthogonalQuotientMk H hH)) (hK.map_orthogonalQuotientMk hH)
      ⟨A.orthogonalQuotientMk H hH ⟨x.val, hxH⟩, hxbar⟩) = A.orthogonalQuotientMk K hK x :=
  qTowerBilinearIsometry_apply hH hK hHK x hxH hxbar

/-- Inverse evaluation of `FiniteQuadraticModule.orthogonalQuotientTowerIsometry` on
representatives in `K⊥ / K`. -/
@[simp, grind =] theorem orthogonalQuotientTowerIsometry_symm_apply {H K : AddSubgroup A}
    (hH : A.IsIsotropic H) (hK : A.IsIsotropic K) (hHK : H ≤ K)
    (x : A.toFiniteBilinearModule.orthogonalComplement K) :
    (orthogonalQuotientTowerIsometry hH hK hHK).symm (A.orthogonalQuotientMk K hK x) =
      (A.orthogonalQuotient H hH).orthogonalQuotientMk
        ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
          (A.orthogonalQuotientMk H hH)) (hK.map_orthogonalQuotientMk hH)
        ⟨A.orthogonalQuotientMk H hH
            ⟨x.val, A.toFiniteBilinearModule.orthogonalComplement_anti hHK x.property⟩,
          orthogonalQuotientMk_mem_orthogonalComplement_map hH x.property⟩ := by
  apply EquivLike.injective (orthogonalQuotientTowerIsometry hH hK hHK)
  rw [(orthogonalQuotientTowerIsometry hH hK hHK).apply_symm_apply,
    orthogonalQuotientTowerIsometry_apply]

end Tower

section Metabolic
variable {A : FiniteQuadraticModule.{u}}

/-- Unconditional quadratic metabolic lift: if `A.orthogonalQuotient H hH` is metabolic for a
quadratically isotropic subgroup `H ≤ A`, then `A` is metabolic (without any nondegeneracy
assumption on `A`). -/
theorem isMetabolic_of_isMetabolic_orthogonalQuotient {H : AddSubgroup A} (hH : A.IsIsotropic H)
    (hM : (A.orthogonalQuotient H hH).IsMetabolic) : A.IsMetabolic := by
  obtain ⟨Lbar, hLbar⟩ := (A.orthogonalQuotient H hH).isMetabolic_def.mp hM
  exact A.isMetabolic_def.mpr
    ⟨_, (isLagrangian_orthogonalQuotientSubgroupOrderIso_iff hH Lbar).mpr hLbar⟩

/-- Nondegenerate quadratic Lagrangian descent: in a nondegenerate finite quadratic module `A`, for
every quadratically isotropic subgroup `H ≤ A` and every quadratic Lagrangian `L ≤ A`, `π_H(L ∩ H⊥)`
is a quadratic Lagrangian of `A.orthogonalQuotient H hH`. -/
theorem IsNondegenerate.isLagrangian_map_orthogonalQuotientMk (hA : A.IsNondegenerate)
    {H L : AddSubgroup A} (hH : A.IsIsotropic H) (hL : A.IsLagrangian L) :
    (A.orthogonalQuotient H hH).IsLagrangian
      (((L ⊓ A.toFiniteBilinearModule.orthogonalComplement H).addSubgroupOf
          (A.toFiniteBilinearModule.orthogonalComplement H)).map
        (A.orthogonalQuotientMk H hH)) := by
  rw [(A.orthogonalQuotient H hH).isLagrangian_def]
  refine ⟨(hL.isIsotropic.mono inf_le_left).map_orthogonalQuotientMk hH, ?_⟩
  rw [← (qUnderlyingIsometry hH).isLagrangian_map_iff]
  change (A.toFiniteBilinearModule.orthogonalQuotient H).IsLagrangian
    ((((L ⊓ _).addSubgroupOf _).map (A.orthogonalQuotientMk H hH)).map
      (A.orthogonalQuotientUnderlyingEquiv H hH))
  rw [map_qUnderlying_map_mk hH]
  exact FiniteBilinearModule.IsNondegenerate.isLagrangian_map_orthogonalQuotientMk hA
    hH.toFiniteBilinearModule hL.toFiniteBilinearModule

/-- In a nondegenerate finite quadratic module `A`, for every quadratically isotropic subgroup
`H ≤ A`, `A.orthogonalQuotient H hH` is metabolic if and only if `A` is metabolic. -/
theorem IsNondegenerate.isMetabolic_orthogonalQuotient_iff (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    (A.orthogonalQuotient H hH).IsMetabolic ↔ A.IsMetabolic :=
  ⟨isMetabolic_of_isMetabolic_orthogonalQuotient hH, fun hM ↦ by
    obtain ⟨L, hL⟩ := A.isMetabolic_def.mp hM
    exact (A.orthogonalQuotient H hH).isMetabolic_def.mpr
      ⟨_, hA.isLagrangian_map_orthogonalQuotientMk hH hL⟩⟩

end Metabolic

section Witnesses
private theorem nontrivial_orthogonalQuotient_of_not_le_lagrangian {A : FiniteQuadraticModule.{u}}
    {H L : AddSubgroup A} (hH : A.IsIsotropic H) (hL : A.IsLagrangian L) (hHL : H ≤ L)
    (hnotLH : ¬ L ≤ H) : Nontrivial (A.orthogonalQuotient H hH) := by
  rw [← not_subsingleton_iff_nontrivial]; intro hsub
  have hHLag : A.toFiniteBilinearModule.IsLagrangian H :=
    (A.toFiniteBilinearModule.subsingleton_orthogonalQuotient_iff_isLagrangian
      hH.toFiniteBilinearModule).mp
      (A.orthogonalQuotientUnderlyingEquiv H hH).symm.subsingleton
  refine hnotLH ?_
  rw [(A.toFiniteBilinearModule.isLagrangian_def L).mp hL.toFiniteBilinearModule,
    (A.toFiniteBilinearModule.isLagrangian_def H).mp hHLag]
  exact A.toFiniteBilinearModule.orthogonalComplement_anti hHL

private theorem not_mem_zmultiples_of_mul_eq_zero {n : ℕ} {a b c : ZMod n}
    (hzero : c * a = 0) (hne : c * b ≠ 0) : b ∉ AddSubgroup.zmultiples a := by
  rintro ⟨m, hm⟩
  have hmul : c * (m • a) = c * b := congrArg (c * ·) hm
  rw [zsmul_eq_mul, mul_left_comm, hzero, mul_zero] at hmul; exact hne hmul.symm

/-- Nontrivial nested isotropic tower and positive subquotient metabolicity witness on
`hyperbolic (ZMod 4)`: `H = ⟨2⟩ × {0} < K = ⊤ × {0}` gives a nontrivial nondegenerate metabolic
orthogonal quotient `H⊥ / H` and a tower isometry `(H⊥ / H) // Kbar ≅ K⊥ / K`. -/
theorem exists_nontrivial_nested_tower_hyperbolic_zmod_four :
    ∃ (H K : AddSubgroup (hyperbolic (ZMod 4)))
      (hH : (hyperbolic (ZMod 4)).IsIsotropic H) (hK : (hyperbolic (ZMod 4)).IsIsotropic K),
      Nontrivial H ∧ H < K ∧ Nontrivial ((hyperbolic (ZMod 4)).orthogonalQuotient H hH) ∧
        ((hyperbolic (ZMod 4)).orthogonalQuotient H hH).IsNondegenerate ∧
        ((hyperbolic (ZMod 4)).orthogonalQuotient H hH).IsMetabolic ∧
        Nonempty (Isometry
          (((hyperbolic (ZMod 4)).orthogonalQuotient H hH).orthogonalQuotient
            ((K.addSubgroupOf
                ((hyperbolic (ZMod 4)).toFiniteBilinearModule.orthogonalComplement H)).map
              ((hyperbolic (ZMod 4)).orthogonalQuotientMk H hH)) (hK.map_orthogonalQuotientMk hH))
          ((hyperbolic (ZMod 4)).orthogonalQuotient K hK)) := by
  let A := hyperbolic (ZMod 4)
  let H : AddSubgroup A := (AddSubgroup.zmultiples (2 : ZMod 4)).prod ⊥
  let K : AddSubgroup A := (⊤ : AddSubgroup (ZMod 4)).prod ⊥
  have hKLag := isLagrangian_hyperbolic_top_prod_bot (ZMod 4)
  have hK := hKLag.isIsotropic
  have hHK : H ≤ K := AddSubgroup.prod_mono le_top le_rfl
  have hH := hK.mono hHK
  have h1K : ((1 : ZMod 4), (0 : CharacterModule (ZMod 4))) ∈ K :=
    AddSubgroup.mem_prod.mpr ⟨trivial, AddSubgroup.zero_mem _⟩
  have hnotKH : ¬ K ≤ H := fun hle ↦
    not_mem_zmultiples_of_mul_eq_zero (c := (2 : ZMod 4)) (by decide) (by decide)
      (AddSubgroup.mem_prod.mp (hle h1K)).1
  have hHnt : Nontrivial H := ⟨⟨0, ⟨((2 : ZMod 4), 0), AddSubgroup.mem_prod.mpr
    ⟨AddSubgroup.mem_zmultiples (2 : ZMod 4), AddSubgroup.zero_mem _⟩⟩, fun h ↦
      absurd (congrArg (fun z : H ↦ z.val.1) h : (0 : ZMod 4) = 2) (by decide)⟩⟩
  exact ⟨H, K, hH, hK, hHnt, lt_of_le_not_ge hHK hnotKH,
    nontrivial_orthogonalQuotient_of_not_le_lagrangian hH hKLag hHK hnotKH,
    (isNondegenerate_hyperbolic (ZMod 4)).isNondegenerate_orthogonalQuotient hH,
    ((isNondegenerate_hyperbolic (ZMod 4)).isMetabolic_orthogonalQuotient_iff hH).mpr
      (isMetabolic_hyperbolic (ZMod 4)), ⟨orthogonalQuotientTowerIsometry hH hK hHK⟩⟩

/-- Strict nested isotropic tower on `hyperbolic (ZMod 8)` in which `H = ⟨4⟩ × {0} < K = ⟨2⟩ × {0}`
and every intermediate and terminal subquotient in the tower is nontrivial. -/
theorem exists_nontrivial_nested_tower_hyperbolic_zmod_eight :
    ∃ (H K : AddSubgroup (hyperbolic (ZMod 8)))
      (hH : (hyperbolic (ZMod 8)).IsIsotropic H) (hK : (hyperbolic (ZMod 8)).IsIsotropic K),
      Nontrivial H ∧ H < K ∧ Nontrivial ((hyperbolic (ZMod 8)).orthogonalQuotient H hH) ∧
        Nontrivial ((hyperbolic (ZMod 8)).orthogonalQuotient K hK) ∧
        Nontrivial (((hyperbolic (ZMod 8)).orthogonalQuotient H hH).orthogonalQuotient
          ((K.addSubgroupOf
              ((hyperbolic (ZMod 8)).toFiniteBilinearModule.orthogonalComplement H)).map
            ((hyperbolic (ZMod 8)).orthogonalQuotientMk H hH))
          (hK.map_orthogonalQuotientMk hH)) := by
  let A := hyperbolic (ZMod 8)
  let H : AddSubgroup A := (AddSubgroup.zmultiples (4 : ZMod 8)).prod ⊥
  let K : AddSubgroup A := (AddSubgroup.zmultiples (2 : ZMod 8)).prod ⊥
  let L : AddSubgroup A := (⊤ : AddSubgroup (ZMod 8)).prod ⊥
  have hLLag := isLagrangian_hyperbolic_top_prod_bot (ZMod 8)
  have hKL : K ≤ L := AddSubgroup.prod_mono le_top le_rfl
  have hHK : H ≤ K := AddSubgroup.prod_mono
    (AddSubgroup.zmultiples_le_of_mem (by refine ⟨2, ?_⟩; decide)) le_rfl
  have hK := hLLag.isIsotropic.mono hKL
  have hH := hK.mono hHK
  have h2K : ((2 : ZMod 8), (0 : CharacterModule (ZMod 8))) ∈ K :=
    AddSubgroup.mem_prod.mpr ⟨AddSubgroup.mem_zmultiples (2 : ZMod 8), AddSubgroup.zero_mem _⟩
  have h1L : ((1 : ZMod 8), (0 : CharacterModule (ZMod 8))) ∈ L :=
    AddSubgroup.mem_prod.mpr ⟨trivial, AddSubgroup.zero_mem _⟩
  have hnotKH : ¬ K ≤ H := fun hle ↦
    not_mem_zmultiples_of_mul_eq_zero (c := (2 : ZMod 8)) (by decide) (by decide)
      (AddSubgroup.mem_prod.mp (hle h2K)).1
  have hnotLK : ¬ L ≤ K := fun hle ↦
    not_mem_zmultiples_of_mul_eq_zero (c := (4 : ZMod 8)) (by decide) (by decide)
      (AddSubgroup.mem_prod.mp (hle h1L)).1
  have hHnt : Nontrivial H := ⟨⟨0, ⟨((4 : ZMod 8), 0), AddSubgroup.mem_prod.mpr
    ⟨AddSubgroup.mem_zmultiples (4 : ZMod 8), AddSubgroup.zero_mem _⟩⟩, fun h ↦
      absurd (congrArg (fun z : H ↦ z.val.1) h : (0 : ZMod 8) = 4) (by decide)⟩⟩
  have hQKnt := nontrivial_orthogonalQuotient_of_not_le_lagrangian hK hLLag hKL hnotLK
  exact ⟨H, K, hH, hK, hHnt, lt_of_le_not_ge hHK hnotKH,
    nontrivial_orthogonalQuotient_of_not_le_lagrangian hH hLLag (hHK.trans hKL)
      (fun hle ↦ hnotLK (hle.trans hHK)), hQKnt,
    (Equiv.nontrivial_congr (orthogonalQuotientTowerIsometry hH hK hHK).toLinearEquiv.toEquiv).mpr
      hQKnt⟩

/-- Negative `[Nontrivial]` nondegenerate subquotient metabolicity witness (both quadratic and
polar-bilinear): reducing `(hyperbolic (ZMod 2)).prod (zmodStandard 2 even_two)` along the
nontrivial isotropic subgroup `(⊤ × {0}) × {0}` produces a nontrivial nondegenerate orthogonal
quotient of order `2` that is neither quadratically nor bilinearly metabolic. -/
theorem exists_nontrivial_nondegenerate_not_metabolic_subquotient :
    ∃ (A : FiniteQuadraticModule.{0}) (H : AddSubgroup A) (hH : A.IsIsotropic H),
      Nontrivial H ∧ Nontrivial (A.orthogonalQuotient H hH) ∧ A.IsNondegenerate ∧
        (A.orthogonalQuotient H hH).IsNondegenerate ∧
        ¬ (A.orthogonalQuotient H hH).toFiniteBilinearModule.IsMetabolic ∧
        ¬ (A.orthogonalQuotient H hH).IsMetabolic := by
  let A := (hyperbolic (ZMod 2)).prod (zmodStandard 2 even_two)
  let H₀ : AddSubgroup (hyperbolic (ZMod 2)) :=
    (⊤ : AddSubgroup (ZMod 2)).prod (⊥ : AddSubgroup (CharacterModule (ZMod 2)))
  let H : AddSubgroup A := H₀.prod (⊥ : AddSubgroup (ZMod 2))
  have hH₀ := (isLagrangian_hyperbolic_top_prod_bot (ZMod 2)).isIsotropic
  have hH : A.IsIsotropic H := ((hyperbolic (ZMod 2)).isIsotropic_prod_iff
    (zmodStandard 2 even_two) H₀ ⊥).mpr ⟨hH₀, (zmodStandard 2 even_two).isIsotropic_bot⟩
  have hA : A.IsNondegenerate := ((hyperbolic (ZMod 2)).isNondegenerate_prod
    (zmodStandard 2 even_two)).mpr ⟨isNondegenerate_hyperbolic (ZMod 2),
      isNondegenerate_zmodStandard 2 even_two⟩
  have hcardA : Nat.card A = 8 := by
    change Nat.card (hyperbolic (ZMod 2) × ZMod 2) = 8
    rw [Nat.card_prod, natCard_hyperbolic, Nat.card_zmod]; norm_num
  have hcardH₀ : Nat.card H₀ = 2 := by
    have hsq := (isLagrangian_hyperbolic_top_prod_bot (ZMod 2)).toFiniteBilinearModule.card_sq
      (isNondegenerate_hyperbolic (ZMod 2))
    have hcardHyp : Nat.card (hyperbolic (ZMod 2)).toFiniteBilinearModule = 4 := by
      rw [natCard_hyperbolic, Nat.card_zmod]; norm_num
    rw [hcardHyp] at hsq; nlinarith
  have hcardH : Nat.card H = 2 := by
    rw [Nat.card_congr (AddSubgroup.prodEquiv H₀ (⊥ : AddSubgroup (ZMod 2))).toEquiv,
      Nat.card_prod, hcardH₀]; simp
  have hcardQ : Nat.card (A.orthogonalQuotient H hH) = 2 := by
    have hmul := hA.card_orthogonalQuotient_mul_card_sq hH
    rw [hcardA, hcardH] at hmul; omega
  have hHnt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hQnt : Nontrivial (A.orthogonalQuotient H hH) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hQnd := hA.isNondegenerate_orthogonalQuotient hH
  have hnotBil : ¬ (A.orthogonalQuotient H hH).toFiniteBilinearModule.IsMetabolic := by
    intro hM
    have hsq := hM.isSquare_natCard hQnd
    change IsSquare (Nat.card (A.orthogonalQuotient H hH)) at hsq; rw [hcardQ] at hsq
    rcases hsq with ⟨r, hr⟩
    have hrle : r ≤ 2 := by nlinarith
    interval_cases r <;> omega
  exact ⟨A, H, hH, hHnt, hQnt, hA, hQnd, hnotBil, fun hM ↦ hnotBil hM.toFiniteBilinearModule⟩

end Witnesses

end FiniteQuadraticModule

end TauCeti
