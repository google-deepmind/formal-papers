module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Topology.Algebra.GroupAction.ForcedDiscrete

import Mathlib.Topology.Baire.CompleteMetrizable
public import TauCeti.Topology.Baire.Lemmas

/-!
# Pettis's Theorem, Baire-Measurable Subgroups, and Automatic Continuity

This module develops the interaction between Baire category, sets with the property of Baire
(`BaireMeasurableSet`), and topological group operations.

First, we establish equivariance of set symmetric difference under inversion and group translations
(complementing Mathlib's `Set.smul_set_symmDiff`) together with invariance of nowhere denseness
(`IsNowhereDense`), the `residual` filter, meagre sets (`IsMeagre`), residual eventual equality
(`=ᵇ`), and Baire-measurable sets (`BaireMeasurableSet`) under homeomorphisms, continuous group
actions, left and right group translations, and inversion.

Second, we prove **Pettis's theorem**: in a Baire topological group $G$, if $A =ᵇ U$ and $B =ᵇ V$
for open sets $U, V \subseteq G$, then $U / V \subseteq A / B$, $U^{-1} * V \subseteq A^{-1} * B$,
and $U * V \subseteq A * B$. Thus, for non-meagre Baire-measurable subsets $A, B \subseteq G$, the
pointwise quotient $A / B$ and product $A^{-1} * B$ have nonempty interior, and both $A / A$ and
$A^{-1} * A$ are neighborhoods of the identity $1 \in G$.

Third, we deduce the **meagre-or-clopen dichotomy** for Baire-measurable subgroups of a Baire
topological group: any subgroup $H \le G$ whose carrier has the property of Baire is either meagre
or both open and closed, and in particular is clopen whenever the quotient $G / H$ is countable.

Fourth, we prove **automatic continuity of Baire-measurable and Borel group homomorphisms**: any
homomorphism $f: G \to* H$ from a Baire topological group $G$ into a Lindelöf topological group $H$
for which preimages of open sets are Baire-measurable (for instance, any Borel-measurable
homomorphism when $G$ is a Borel space and $H$ has measurable opens) is automatically continuous.

Finally, we exhibit concrete positive and sharpness witnesses on $\mathbb{R}$ and $\mathbb{Q}$.

## Main declarations

- `Set.sdiff_inv`, `Set.symmDiff_inv`, `Set.image_mul_left_symmDiff`,
  `Set.image_mul_right_symmDiff`: `@[to_additive]` equivariance of `\` and `∆` under inversion and
  translations.
- `Homeomorph.isNowhereDense_image`, `Homeomorph.isNowhereDense_preimage`,
  `Homeomorph.mem_residual_image`, `Homeomorph.mem_residual_preimage`,
  
  `Homeomorph.residualEq_image`, `Homeomorph.residualEq_preimage`,
  `Homeomorph.baireMeasurableSet_image`, `Homeomorph.baireMeasurableSet_preimage`: invariance of
  `IsNowhereDense`, residuality, meagreness, `=ᵇ`, and `BaireMeasurableSet` under homeomorphisms.
- `IsNowhereDense.smul_set`, `isNowhereDense_smul_set_iff`, `IsNowhereDense.inv`,
  `IsNowhereDense.iff_inv`, `isNowhereDense_image_mul_left_iff`,
  `isNowhereDense_image_mul_right_iff`, `Filter.map_smul_residual`, `IsMeagre.smul_set`,
  `isMeagre_smul_set_iff`, `BaireMeasurableSet.smul_set`, `baireMeasurableSet_smul_set_iff`,
  `Filter.map_inv_residual`, `IsMeagre.inv`, `IsMeagre.iff_inv`, `BaireMeasurableSet.inv`,
  `BaireMeasurableSet.iff_inv`, `Filter.map_mul_left_residual`, `Filter.map_mul_right_residual`,
  `IsMeagre.image_mul_left`, `IsMeagre.image_mul_right`, `BaireMeasurableSet.image_mul_left`,
  `BaireMeasurableSet.image_mul_right`: `@[to_additive]` invariance under group actions, inversion,
  and left/right translations.
- `div_subset_div_of_residualEq_isOpen`, `inv_mul_subset_inv_mul_of_residualEq_isOpen`,
  `mul_subset_mul_of_residualEq_isOpen`, `BaireMeasurableSet.nonempty_interior_div`,
  `BaireMeasurableSet.nonempty_interior_inv_mul`, `BaireMeasurableSet.one_mem_interior_div_self`,
  `BaireMeasurableSet.div_self_mem_nhds_one`, `BaireMeasurableSet.one_mem_interior_inv_mul_self`,
  `BaireMeasurableSet.inv_mul_self_mem_nhds_one`: Pettis's difference and product theorems and
  neighborhood-of-identity corollaries (`@[to_additive]`).
- `Subgroup.isOpen_of_baireMeasurableSet_of_not_isMeagre`,
  `Subgroup.isClopen_of_baireMeasurableSet_of_not_isMeagre`,
  `Subgroup.isMeagre_or_isClopen_of_baireMeasurableSet`,
  `Subgroup.not_isMeagre_of_countable_quotient`,
  `Subgroup.isClopen_of_baireMeasurableSet_of_countable_quotient`,
  `Subgroup.isOpen_of_baireMeasurableSet_of_countable_quotient`: openness and clopenness of
  non-meagre or countable-index Baire-measurable subgroups (`@[to_additive]`).
- `MonoidHom.continuous_of_baireMeasurable_preimage`, `MonoidHom.continuous_of_measurable`:
  automatic continuity of Baire-measurable and Borel group homomorphisms (`@[to_additive]`).
- `not_isOpen_Ioo_union_singleton`, `not_isClosed_Ioo_union_singleton`,
  `baireMeasurableSet_Ioo_union_singleton`, `not_isMeagre_Ioo_union_singleton`,
  `sub_self_Ioo_union_singleton_eq`, `zero_mem_interior_sub_self_Ioo_union_singleton`,
  `isMeagre_ratCast_range`, `baireMeasurableSet_ratCast_range`,
  `interior_ratCast_range_eq_empty`, `not_isOpen_ratCast_range`,
  `baireMeasurableSet_preimage_forcedDiscrete_rat`, `measurable_forcedDiscrete_rat`,
  `not_continuousAt_forcedDiscrete_rat`, `not_continuous_forcedDiscrete_rat`: domain-authentic
  positive and sharpness witnesses on $\mathbb{R}$ and $\mathbb{Q}$.

## Source correspondence

- overall subsection organization covering category
  invariance, Pettis's theorem, Baire-measurable subgroups, automatic continuity, and witnesses.
- `Set.sdiff_inv`, `Set.symmDiff_inv`,
  `Set.image_mul_left_symmDiff`, `Set.image_mul_right_symmDiff`,
  `Homeomorph.isNowhereDense_image`, `Homeomorph.isNowhereDense_preimage`,
  `Homeomorph.mem_residual_image`, `Homeomorph.mem_residual_preimage`,
  `Homeomorph.residualEq_image`,
  `Homeomorph.residualEq_preimage`, `Homeomorph.baireMeasurableSet_image`,
  `Homeomorph.baireMeasurableSet_preimage`, `Filter.map_smul_residual`, `Filter.smul_residual`,
  `smul_set_mem_residual_iff`, `preimage_smul_mem_residual_iff`, `IsNowhereDense.smul_set`,
  `isNowhereDense_smul_set_iff`, `isNowhereDense_preimage_smul_iff`, `IsMeagre.smul_set`,
  `isMeagre_smul_set_iff`, `isMeagre_preimage_smul_iff`, `residualEq_smul_set_iff`,
  `BaireMeasurableSet.smul_set`, `baireMeasurableSet_smul_set_iff`,
  `baireMeasurableSet_preimage_smul_iff`, `Filter.map_inv_residual`, `Filter.inv_residual`,
  `inv_mem_residual_iff`, `IsNowhereDense.inv`, `IsNowhereDense.iff_inv`, `IsMeagre.inv`,
  `IsMeagre.iff_inv`, `residualEq_inv_iff`, `BaireMeasurableSet.inv`, `BaireMeasurableSet.iff_inv`,
  `Filter.map_mul_left_residual`, `Filter.map_mul_right_residual`,
  `image_mul_left_mem_residual_iff`, `image_mul_right_mem_residual_iff`,
  `preimage_mul_left_mem_residual_iff`, `preimage_mul_right_mem_residual_iff`,
  `IsNowhereDense.image_mul_left`, `IsNowhereDense.image_mul_right`,
  `isNowhereDense_image_mul_left_iff`, `isNowhereDense_image_mul_right_iff`,
  `isNowhereDense_preimage_mul_left_iff`, `isNowhereDense_preimage_mul_right_iff`,
  `IsMeagre.image_mul_left`, `IsMeagre.image_mul_right`, `isMeagre_image_mul_left_iff`,
  `isMeagre_image_mul_right_iff`, `isMeagre_preimage_mul_left_iff`,
  `isMeagre_preimage_mul_right_iff`, `residualEq_image_mul_left_iff`,
  `residualEq_image_mul_right_iff`, `BaireMeasurableSet.image_mul_left`,
  `BaireMeasurableSet.image_mul_right`, `baireMeasurableSet_image_mul_left_iff`,
  `baireMeasurableSet_image_mul_right_iff`, `baireMeasurableSet_preimage_mul_left_iff`,
  `baireMeasurableSet_preimage_mul_right_iff`.
- `div_subset_div_of_residualEq_isOpen`,
  `inv_mul_subset_inv_mul_of_residualEq_isOpen`, `mul_subset_mul_of_residualEq_isOpen`,
  `BaireMeasurableSet.nonempty_interior_div`, `BaireMeasurableSet.nonempty_interior_inv_mul`,
  `BaireMeasurableSet.nonempty_interior_mul`, `BaireMeasurableSet.one_mem_interior_div_self`,
  `BaireMeasurableSet.div_self_mem_nhds_one`, `BaireMeasurableSet.one_mem_interior_inv_mul_self`,
  `BaireMeasurableSet.inv_mul_self_mem_nhds_one`.
-
  `Subgroup.isOpen_of_baireMeasurableSet_of_not_isMeagre`,
  `Subgroup.isClopen_of_baireMeasurableSet_of_not_isMeagre`,
  `Subgroup.isMeagre_or_isClopen_of_baireMeasurableSet`,
  `Subgroup.not_isMeagre_of_countable_quotient`,
  `Subgroup.isClopen_of_baireMeasurableSet_of_countable_quotient`,
  `Subgroup.isOpen_of_baireMeasurableSet_of_countable_quotient`.
-
  `MonoidHom.continuous_of_baireMeasurable_preimage`, `MonoidHom.continuous_of_measurable`.
- `not_isOpen_Ioo_union_singleton`,
  `not_isClosed_Ioo_union_singleton`, `baireMeasurableSet_Ioo_union_singleton`,
  `not_isMeagre_Ioo_union_singleton`, `sub_self_Ioo_union_singleton_eq`,
  `zero_mem_interior_sub_self_Ioo_union_singleton`, `isMeagre_ratCast_range`,
  `baireMeasurableSet_ratCast_range`, `interior_ratCast_range_eq_empty`,
  `not_isOpen_ratCast_range`, `baireMeasurableSet_preimage_forcedDiscrete_rat`,
  `measurable_forcedDiscrete_rat`, `not_continuousAt_forcedDiscrete_rat`,
  `not_continuous_forcedDiscrete_rat`.

## References

* N. H. Bingham, A. J. Ostaszewski, *The Gołąb-Schinzel and Goldie functional equations in
  Banach algebras*, arXiv:2105.07794 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology Pointwise
open scoped symmDiff

/-! ### Homeomorphism and Topological-Group Invariance of Baire Category -/

namespace Set

section Inv

variable {G : Type*} [Inv G] {s t : Set G}

/-- Pointwise set inversion commutes with set difference. -/
@[to_additive (attr := simp) /-- Pointwise set negation commutes with set difference. -/]
theorem sdiff_inv : (s \ t)⁻¹ = s⁻¹ \ t⁻¹ := rfl

/-- Pointwise set inversion commutes with symmetric difference. -/
@[to_additive (attr := simp) /-- Pointwise set negation commutes with symmetric difference. -/]
theorem symmDiff_inv : (s ∆ t)⁻¹ = s⁻¹ ∆ t⁻¹ := preimage_symmDiff s t

end Inv

section CancelMul

/-- Left multiplication in a left-cancellative magma commutes with symmetric difference. -/
@[to_additive /-- Left addition in a left-cancellative magma commutes with symmetric difference. -/]
theorem image_mul_left_symmDiff {G : Type*} [Mul G] [IsLeftCancelMul G] (g : G) (s t : Set G) :
    (g * ·) '' (s ∆ t) = ((g * ·) '' s) ∆ ((g * ·) '' t) :=
  image_symmDiff (mul_right_injective g) s t

/-- Right multiplication in a right-cancellative magma commutes with symmetric difference. -/
@[to_additive /-- Right addition in a right-cancellative magma commutes with symmetric
difference. -/]
theorem image_mul_right_symmDiff {G : Type*} [Mul G] [IsRightCancelMul G] (g : G) (s t : Set G) :
    (· * g) '' (s ∆ t) = ((· * g) '' s) ∆ ((· * g) '' t) :=
  image_symmDiff (mul_left_injective g) s t

end CancelMul

end Set

section HomeomorphInvariance

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

/-- Images under a homeomorphism preserve `IsNowhereDense`. -/
theorem Homeomorph.isNowhereDense_image (e : α ≃ₜ β) {s : Set α} :
    IsNowhereDense (e '' s) ↔ IsNowhereDense s := by
  refine ⟨fun h ↦ ?_, e.isInducing.isNowhereDense_image⟩
  simpa only [image_image, e.symm_apply_apply, image_id'] using
    e.symm.isInducing.isNowhereDense_image h

/-- Preimages under a homeomorphism preserve `IsNowhereDense`. -/
theorem Homeomorph.isNowhereDense_preimage (e : α ≃ₜ β) {s : Set β} :
    IsNowhereDense (e ⁻¹' s) ↔ IsNowhereDense s := by
  rw [← e.image_symm, e.symm.isNowhereDense_image]

/-- The image of a set under a homeomorphism is residual if and only if the set is residual. -/
theorem Homeomorph.mem_residual_image (e : α ≃ₜ β) {s : Set α} :
    e '' s ∈ residual β ↔ s ∈ residual α := by
  rw [← e.residual_map_eq, Filter.mem_map, e.preimage_image]

/-- The preimage of a set under a homeomorphism is residual if and only if the set is residual. -/
theorem Homeomorph.mem_residual_preimage (e : α ≃ₜ β) {s : Set β} :
    e ⁻¹' s ∈ residual α ↔ s ∈ residual β := by
  rw [← e.residual_map_eq, Filter.mem_map]

/-- Preimages under a homeomorphism preserve residual eventual equality `=ᵇ`. -/
theorem Homeomorph.residualEq_preimage (e : α ≃ₜ β) {s t : Set β} :
    (e ⁻¹' s =ᵇ e ⁻¹' t) ↔ (s =ᵇ t) := by
  rw [Filter.eventuallyEqSet_iff, Filter.eventuallyEqSet_iff, ← e.residual_map_eq,
    Filter.eventually_map]
  rfl

/-- Images under a homeomorphism preserve residual eventual equality `=ᵇ`. -/
theorem Homeomorph.residualEq_image (e : α ≃ₜ β) {s t : Set α} : (e '' s =ᵇ e '' t) ↔ (s =ᵇ t) := by
  rw [Filter.eventuallyEqSet_iff, Filter.eventuallyEqSet_iff, ← e.residual_map_eq,
    Filter.eventually_map]
  simp_rw [e.injective.mem_set_image]

/-- Preimages under a homeomorphism preserve the property of Baire (`BaireMeasurableSet`). -/
theorem Homeomorph.baireMeasurableSet_preimage (e : α ≃ₜ β) {s : Set β} :
    BaireMeasurableSet (e ⁻¹' s) ↔ BaireMeasurableSet s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage e.continuous e.isOpenMap⟩
  simpa only [preimage_preimage, e.apply_symm_apply, preimage_id'] using
    h.preimage e.symm.continuous e.symm.isOpenMap

/-- Images under a homeomorphism preserve the property of Baire (`BaireMeasurableSet`). -/
theorem Homeomorph.baireMeasurableSet_image (e : α ≃ₜ β) {s : Set α} :
    BaireMeasurableSet (e '' s) ↔ BaireMeasurableSet s := by
  rw [← e.baireMeasurableSet_preimage, e.preimage_image]

end HomeomorphInvariance

section SMulInvariance

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Scalar multiplication by a group element preserves `residual X`. -/
@[to_additive /-- Additive action by a group element preserves `residual X`. -/]
theorem Filter.map_smul_residual (g : G) : (residual X).map (g • ·) = residual X :=
  (Homeomorph.smul g).residual_map_eq

/-- Pointwise scalar multiplication of `residual X` by a group element equals `residual X`. -/
@[to_additive (attr := simp) /-- Pointwise additive action on `residual X` equals `residual X`. -/]
theorem Filter.smul_residual (g : G) : g • residual X = residual X := Filter.map_smul_residual g

/-- Pointwise scalar multiplication by a group element preserves membership in `residual X`. -/
@[to_additive (attr := simp) /-- Pointwise additive translation preserves membership in
`residual X`. -/]
theorem smul_set_mem_residual_iff (g : G) {s : Set X} : g • s ∈ residual X ↔ s ∈ residual X :=
  (Homeomorph.smul g).mem_residual_image

/-- Preimage under group scalar multiplication preserves membership in `residual X`. -/
@[to_additive (attr := simp) /-- Preimage under additive action preserves `residual X`. -/]
theorem preimage_smul_mem_residual_iff (g : G) {s : Set X} :
    (g • ·) ⁻¹' s ∈ residual X ↔ s ∈ residual X := (Homeomorph.smul g).mem_residual_preimage

/-- Pointwise scalar multiplication of a nowhere dense set by a group element is nowhere dense. -/
@[to_additive /-- Pointwise additive translation of a nowhere dense set is nowhere dense. -/]
theorem IsNowhereDense.smul_set {s : Set X} (hs : IsNowhereDense s) (g : G) :
    IsNowhereDense (g • s) := ((Homeomorph.smul g).isNowhereDense_image).2 hs

/-- Pointwise scalar multiplication by a group element preserves `IsNowhereDense`. -/
@[to_additive (attr := simp) /-- Pointwise additive translation preserves `IsNowhereDense`. -/]
theorem isNowhereDense_smul_set_iff (g : G) {s : Set X} :
    IsNowhereDense (g • s) ↔ IsNowhereDense s := (Homeomorph.smul g).isNowhereDense_image

/-- Preimage under scalar multiplication by a group element preserves `IsNowhereDense`. -/
@[to_additive (attr := simp) /-- Preimage under additive translation preserves `IsNowhereDense`. -/]
theorem isNowhereDense_preimage_smul_iff (g : G) {s : Set X} :
    IsNowhereDense ((g • ·) ⁻¹' s) ↔ IsNowhereDense s := (Homeomorph.smul g).isNowhereDense_preimage

/-- Pointwise scalar multiplication of a meagre set by a group element is meagre. -/
@[to_additive /-- Pointwise translation of a meagre set by an additive group element is meagre. -/]
theorem IsMeagre.smul_set {s : Set X} (hs : IsMeagre s) (g : G) : IsMeagre (g • s) :=
  ((Homeomorph.smul g).isMeagre_image).2 hs

/-- Pointwise scalar multiplication by a group element preserves meagreness. -/
@[to_additive (attr := simp) /-- Pointwise additive translation preserves meagreness. -/]
theorem isMeagre_smul_set_iff (g : G) {s : Set X} : IsMeagre (g • s) ↔ IsMeagre s :=
  (Homeomorph.smul g).isMeagre_image

/-- Preimage under scalar multiplication by a group element preserves meagreness. -/
@[to_additive (attr := simp) /-- Preimage under additive translation preserves meagreness. -/]
theorem isMeagre_preimage_smul_iff (g : G) {s : Set X} : IsMeagre ((g • ·) ⁻¹' s) ↔ IsMeagre s :=
  (Homeomorph.smul g).isMeagre_preimage

/-- Pointwise scalar multiplication by a group element preserves residual eventual equality `=ᵇ`. -/
@[to_additive /-- Pointwise additive translation preserves residual eventual equality `=ᵇ`. -/]
theorem residualEq_smul_set_iff (g : G) {s t : Set X} : (g • s =ᵇ g • t) ↔ (s =ᵇ t) :=
  (Homeomorph.smul g).residualEq_image

/-- Pointwise scalar multiplication of a Baire-measurable set is Baire measurable. -/
@[to_additive /-- Pointwise additive translation of a Baire-measurable set is Baire measurable. -/]
theorem BaireMeasurableSet.smul_set {s : Set X} (hs : BaireMeasurableSet s) (g : G) :
    BaireMeasurableSet (g • s) := ((Homeomorph.smul g).baireMeasurableSet_image).2 hs

/-- Pointwise scalar multiplication by a group element preserves `BaireMeasurableSet`. -/
@[to_additive (attr := simp) /-- Pointwise additive translation preserves `BaireMeasurableSet`. -/]
theorem baireMeasurableSet_smul_set_iff (g : G) {s : Set X} :
    BaireMeasurableSet (g • s) ↔ BaireMeasurableSet s :=
  (Homeomorph.smul g).baireMeasurableSet_image

/-- Preimage under scalar multiplication by a group element preserves `BaireMeasurableSet`. -/
@[to_additive (attr := simp) /-- Preimage under additive translation preserves
`BaireMeasurableSet`. -/]
theorem baireMeasurableSet_preimage_smul_iff (g : G) {s : Set X} :
    BaireMeasurableSet ((g • ·) ⁻¹' s) ↔ BaireMeasurableSet s :=
  (Homeomorph.smul g).baireMeasurableSet_preimage

end SMulInvariance

section InvInvariance

variable {G : Type*} [TopologicalSpace G] [InvolutiveInv G] [ContinuousInv G]

/-- Continuous involutive inversion preserves the `residual` filter. -/
@[to_additive /-- Continuous involutive negation preserves the `residual` filter. -/]
theorem Filter.map_inv_residual : (residual G).map Inv.inv = residual G :=
  (Homeomorph.inv G).residual_map_eq

/-- Pointwise inverse of `residual G` under continuous involutive inversion equals `residual G`. -/
@[to_additive (attr := simp) /-- Pointwise negation of `residual G` equals `residual G`. -/]
theorem Filter.inv_residual : (residual G)⁻¹ = residual G := Filter.map_inv_residual

/-- Setwise inversion preserves membership in `residual G`. -/
@[to_additive (attr := simp) /-- Setwise negation preserves membership in `residual G`. -/]
theorem inv_mem_residual_iff {s : Set G} : s⁻¹ ∈ residual G ↔ s ∈ residual G :=
  (Homeomorph.inv G).mem_residual_preimage

/-- Setwise inversion under continuous involutive inversion preserves `IsNowhereDense`. -/
@[to_additive /-- Setwise negation under continuous involutive negation preserves
`IsNowhereDense`. -/]
theorem IsNowhereDense.inv {s : Set G} (hs : IsNowhereDense s) : IsNowhereDense s⁻¹ :=
  ((Homeomorph.inv G).isNowhereDense_preimage).2 hs

/-- Setwise inversion preserves `IsNowhereDense` under continuous involutive inversion. -/
@[to_additive (attr := simp) /-- Setwise negation preserves `IsNowhereDense`. -/]
theorem IsNowhereDense.iff_inv {s : Set G} : IsNowhereDense s⁻¹ ↔ IsNowhereDense s :=
  (Homeomorph.inv G).isNowhereDense_preimage

/-- The pointwise inverse of a meagre set under continuous involutive inversion is meagre. -/
@[to_additive /-- The pointwise negation of a meagre set is meagre. -/]
theorem IsMeagre.inv {s : Set G} (hs : IsMeagre s) : IsMeagre s⁻¹ :=
  ((Homeomorph.inv G).isMeagre_preimage).2 hs

/-- Setwise inversion preserves meagreness under continuous involutive inversion. -/
@[to_additive (attr := simp) /-- Setwise negation preserves meagreness. -/]
theorem IsMeagre.iff_inv {s : Set G} : IsMeagre s⁻¹ ↔ IsMeagre s :=
  (Homeomorph.inv G).isMeagre_preimage

/-- Setwise inversion preserves residual eventual equality `=ᵇ`. -/
@[to_additive /-- Setwise negation preserves residual eventual equality `=ᵇ`. -/]
theorem residualEq_inv_iff {s t : Set G} : (s⁻¹ =ᵇ t⁻¹) ↔ (s =ᵇ t) :=
  (Homeomorph.inv G).residualEq_preimage

/-- The pointwise inverse of a Baire-measurable set is Baire measurable. -/
@[to_additive /-- The pointwise negation of a Baire-measurable set is Baire measurable. -/]
theorem BaireMeasurableSet.inv {s : Set G} (hs : BaireMeasurableSet s) : BaireMeasurableSet s⁻¹ :=
  ((Homeomorph.inv G).baireMeasurableSet_preimage).2 hs

/-- Setwise inversion preserves `BaireMeasurableSet` under continuous involutive inversion. -/
@[to_additive (attr := simp) /-- Setwise negation preserves `BaireMeasurableSet`. -/]
theorem BaireMeasurableSet.iff_inv {s : Set G} : BaireMeasurableSet s⁻¹ ↔ BaireMeasurableSet s :=
  (Homeomorph.inv G).baireMeasurableSet_preimage

end InvInvariance

section MulInvariance

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- Left multiplication preserves `residual G`. -/
@[to_additive (attr := simp) /-- Left addition preserves `residual G`. -/]
theorem Filter.map_mul_left_residual (g : G) : (residual G).map (g * ·) = residual G :=
  (Homeomorph.mulLeft g).residual_map_eq

/-- Right multiplication preserves `residual G`. -/
@[to_additive (attr := simp) /-- Right addition preserves `residual G`. -/]
theorem Filter.map_mul_right_residual (g : G) : (residual G).map (· * g) = residual G :=
  (Homeomorph.mulRight g).residual_map_eq

/-- Left translation of a set preserves membership in `residual G`. -/
@[to_additive /-- Left additive translation of a set preserves membership in `residual G`. -/]
theorem image_mul_left_mem_residual_iff (g : G) {s : Set G} :
    (g * ·) '' s ∈ residual G ↔ s ∈ residual G := (Homeomorph.mulLeft g).mem_residual_image

/-- Right translation of a set preserves membership in `residual G`. -/
@[to_additive /-- Right additive translation of a set preserves membership in `residual G`. -/]
theorem image_mul_right_mem_residual_iff (g : G) {s : Set G} :
    (· * g) '' s ∈ residual G ↔ s ∈ residual G := (Homeomorph.mulRight g).mem_residual_image

/-- Preimage under left multiplication preserves membership in `residual G`. -/
@[to_additive (attr := simp) /-- Preimage under left addition preserves `residual G`. -/]
theorem preimage_mul_left_mem_residual_iff (g : G) {s : Set G} :
    (g * ·) ⁻¹' s ∈ residual G ↔ s ∈ residual G := (Homeomorph.mulLeft g).mem_residual_preimage

/-- Preimage under right multiplication preserves membership in `residual G`. -/
@[to_additive (attr := simp) /-- Preimage under right addition preserves `residual G`. -/]
theorem preimage_mul_right_mem_residual_iff (g : G) {s : Set G} :
    (· * g) ⁻¹' s ∈ residual G ↔ s ∈ residual G := (Homeomorph.mulRight g).mem_residual_preimage

/-- Left translation of a nowhere dense subset of $G$ is nowhere dense. -/
@[to_additive /-- Left additive translation of a nowhere dense subset of $G$ is nowhere dense. -/]
theorem IsNowhereDense.image_mul_left {s : Set G} (hs : IsNowhereDense s) (g : G) :
    IsNowhereDense ((g * ·) '' s) := ((Homeomorph.mulLeft g).isNowhereDense_image).2 hs

/-- Right translation of a nowhere dense subset of $G$ is nowhere dense. -/
@[to_additive /-- Right additive translation of a nowhere dense subset of $G$ is nowhere dense. -/]
theorem IsNowhereDense.image_mul_right {s : Set G} (hs : IsNowhereDense s) (g : G) :
    IsNowhereDense ((· * g) '' s) := ((Homeomorph.mulRight g).isNowhereDense_image).2 hs

/-- Left translation preserves nowhere denseness in $G$. -/
@[to_additive /-- Left additive translation preserves nowhere denseness in $G$. -/]
theorem isNowhereDense_image_mul_left_iff (g : G) {s : Set G} :
    IsNowhereDense ((g * ·) '' s) ↔ IsNowhereDense s := (Homeomorph.mulLeft g).isNowhereDense_image

/-- Right translation preserves nowhere denseness in $G$. -/
@[to_additive /-- Right additive translation preserves nowhere denseness in $G$. -/]
theorem isNowhereDense_image_mul_right_iff (g : G) {s : Set G} :
    IsNowhereDense ((· * g) '' s) ↔ IsNowhereDense s := (Homeomorph.mulRight g).isNowhereDense_image

/-- Preimage under left multiplication preserves `IsNowhereDense` in $G$. -/
@[to_additive (attr := simp) /-- Preimage under left addition preserves `IsNowhereDense` in $G$. -/]
theorem isNowhereDense_preimage_mul_left_iff (g : G) {s : Set G} :
    IsNowhereDense ((g * ·) ⁻¹' s) ↔ IsNowhereDense s :=
  (Homeomorph.mulLeft g).isNowhereDense_preimage

/-- Preimage under right multiplication preserves `IsNowhereDense` in $G$. -/
@[to_additive (attr := simp) /-- Preimage under right addition preserves `IsNowhereDense` in
$G$. -/]
theorem isNowhereDense_preimage_mul_right_iff (g : G) {s : Set G} :
    IsNowhereDense ((· * g) ⁻¹' s) ↔ IsNowhereDense s :=
  (Homeomorph.mulRight g).isNowhereDense_preimage

/-- Left translation of a meagre subset of $G$ is meagre. -/
@[to_additive /-- Left additive translation of a meagre subset of $G$ is meagre. -/]
theorem IsMeagre.image_mul_left {s : Set G} (hs : IsMeagre s) (g : G) : IsMeagre ((g * ·) '' s) :=
  ((Homeomorph.mulLeft g).isMeagre_image).2 hs

/-- Right translation of a meagre subset of $G$ is meagre. -/
@[to_additive /-- Right additive translation of a meagre subset of $G$ is meagre. -/]
theorem IsMeagre.image_mul_right {s : Set G} (hs : IsMeagre s) (g : G) : IsMeagre ((· * g) '' s) :=
  ((Homeomorph.mulRight g).isMeagre_image).2 hs

/-- Left translation preserves meagreness in $G$. -/
@[to_additive /-- Left additive translation preserves meagreness in $G$. -/]
theorem isMeagre_image_mul_left_iff (g : G) {s : Set G} : IsMeagre ((g * ·) '' s) ↔ IsMeagre s :=
  (Homeomorph.mulLeft g).isMeagre_image

/-- Right translation preserves meagreness in $G$. -/
@[to_additive /-- Right additive translation preserves meagreness in $G$. -/]
theorem isMeagre_image_mul_right_iff (g : G) {s : Set G} : IsMeagre ((· * g) '' s) ↔ IsMeagre s :=
  (Homeomorph.mulRight g).isMeagre_image

/-- Preimage under left multiplication preserves meagreness in $G$. -/
@[to_additive (attr := simp) /-- Preimage under left addition preserves meagreness in $G$. -/]
theorem isMeagre_preimage_mul_left_iff (g : G) {s : Set G} :
    IsMeagre ((g * ·) ⁻¹' s) ↔ IsMeagre s := (Homeomorph.mulLeft g).isMeagre_preimage

/-- Preimage under right multiplication preserves meagreness in $G$. -/
@[to_additive (attr := simp) /-- Preimage under right addition preserves meagreness in $G$. -/]
theorem isMeagre_preimage_mul_right_iff (g : G) {s : Set G} :
    IsMeagre ((· * g) ⁻¹' s) ↔ IsMeagre s := (Homeomorph.mulRight g).isMeagre_preimage

/-- Left translation preserves residual eventual equality `=ᵇ` in $G$. -/
@[to_additive /-- Left additive translation preserves residual eventual equality `=ᵇ` in $G$. -/]
theorem residualEq_image_mul_left_iff (g : G) {s t : Set G} :
    ((g * ·) '' s =ᵇ (g * ·) '' t) ↔ (s =ᵇ t) := (Homeomorph.mulLeft g).residualEq_image

/-- Right translation preserves residual eventual equality `=ᵇ` in $G$. -/
@[to_additive /-- Right additive translation preserves residual eventual equality `=ᵇ` in $G$. -/]
theorem residualEq_image_mul_right_iff (g : G) {s t : Set G} :
    ((· * g) '' s =ᵇ (· * g) '' t) ↔ (s =ᵇ t) := (Homeomorph.mulRight g).residualEq_image

/-- Left translation of a Baire-measurable subset of $G$ is Baire measurable. -/
@[to_additive /-- Left additive translation of a Baire-measurable set is Baire measurable. -/]
theorem BaireMeasurableSet.image_mul_left {s : Set G} (hs : BaireMeasurableSet s) (g : G) :
    BaireMeasurableSet ((g * ·) '' s) := ((Homeomorph.mulLeft g).baireMeasurableSet_image).2 hs

/-- Right translation of a Baire-measurable subset of $G$ is Baire measurable. -/
@[to_additive /-- Right additive translation of a Baire-measurable set is Baire measurable. -/]
theorem BaireMeasurableSet.image_mul_right {s : Set G} (hs : BaireMeasurableSet s) (g : G) :
    BaireMeasurableSet ((· * g) '' s) := ((Homeomorph.mulRight g).baireMeasurableSet_image).2 hs

/-- Left translation preserves `BaireMeasurableSet` in $G$. -/
@[to_additive /-- Left additive translation preserves `BaireMeasurableSet` in $G$. -/]
theorem baireMeasurableSet_image_mul_left_iff (g : G) {s : Set G} :
    BaireMeasurableSet ((g * ·) '' s) ↔ BaireMeasurableSet s :=
  (Homeomorph.mulLeft g).baireMeasurableSet_image

/-- Right translation preserves `BaireMeasurableSet` in $G$. -/
@[to_additive /-- Right additive translation preserves `BaireMeasurableSet` in $G$. -/]
theorem baireMeasurableSet_image_mul_right_iff (g : G) {s : Set G} :
    BaireMeasurableSet ((· * g) '' s) ↔ BaireMeasurableSet s :=
  (Homeomorph.mulRight g).baireMeasurableSet_image

/-- Preimage under left multiplication preserves `BaireMeasurableSet` in $G$. -/
@[to_additive (attr := simp) /-- Preimage under left addition preserves `BaireMeasurableSet`. -/]
theorem baireMeasurableSet_preimage_mul_left_iff (g : G) {s : Set G} :
    BaireMeasurableSet ((g * ·) ⁻¹' s) ↔ BaireMeasurableSet s :=
  (Homeomorph.mulLeft g).baireMeasurableSet_preimage

/-- Preimage under right multiplication preserves `BaireMeasurableSet` in $G$. -/
@[to_additive (attr := simp) /-- Preimage under right addition preserves `BaireMeasurableSet`. -/]
theorem baireMeasurableSet_preimage_mul_right_iff (g : G) {s : Set G} :
    BaireMeasurableSet ((· * g) ⁻¹' s) ↔ BaireMeasurableSet s :=
  (Homeomorph.mulRight g).baireMeasurableSet_preimage

end MulInvariance

/-! ### Pettis's Difference and Product Theorems -/

section ResidualHelpers

variable {X : Type*} [TopologicalSpace X]

private lemma isMeagre_diff_of_residualEq {s t : Set X} (h : s =ᵇ t) : IsMeagre (t \ s) := by
  rw [IsMeagre]
  filter_upwards [Filter.eventuallyEqSet_iff.mp h] with x hx
  rintro ⟨hxt, hxs⟩
  exact hxs (hx.mpr hxt)

private lemma isMeagre_congr {s t : Set X} (h : s =ᵇ t) : IsMeagre s ↔ IsMeagre t := by
  refine ⟨fun hs ↦ ?_, fun ht ↦ ?_⟩
  · refine (hs.union (isMeagre_diff_of_residualEq h)).mono fun x hx ↦ ?_
    by_cases hxs : x ∈ s
    · exact Or.inl hxs
    · exact Or.inr ⟨hx, hxs⟩
  · refine (ht.union (isMeagre_diff_of_residualEq h.symm)).mono fun x hx ↦ ?_
    by_cases hxt : x ∈ t
    · exact Or.inl hxt
    · exact Or.inr ⟨hx, hxt⟩

end ResidualHelpers

section Pettis

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]

/-- **Pettis's theorem (quotient form)**: in a Baire topological group $G$, if $A =ᵇ U$ and $B =ᵇ V$
for open subsets $U, V \subseteq G$, then the open quotient $U / V$ is contained in $A / B$. -/
@[to_additive /-- **Pettis's theorem (difference form)**: in a Baire additive topological group $G$,
if $A =ᵇ U$ and $B =ᵇ V$ for open subsets $U, V \subseteq G$, then the open difference $U - V$ is
contained in $A - B$. -/]
theorem div_subset_div_of_residualEq_isOpen {A B U V : Set G}
    (hA : A =ᵇ U) (hB : B =ᵇ V) (hU : IsOpen U) (hV : IsOpen V) :
    U / V ⊆ A / B := by
  rintro g ⟨u₀, hu₀, v₀, hv₀, rfl⟩
  let W : Set G := U ∩ (u₀ / v₀ * ·) '' V
  have hW_open : IsOpen W := hU.inter (isOpenMap_mul_left (u₀ / v₀) V hV)
  have hW_nonempty : W.Nonempty := ⟨u₀, hu₀, v₀, hv₀, div_mul_cancel u₀ v₀⟩
  have hW_not_meagre : ¬ IsMeagre W := not_isMeagre_of_isOpen hW_open hW_nonempty
  have hM₁ : IsMeagre (U \ A) := isMeagre_diff_of_residualEq hA
  have hM₂ : IsMeagre ((u₀ / v₀ * ·) '' (V \ B)) :=
    (isMeagre_diff_of_residualEq hB).image_mul_left (u₀ / v₀)
  have h_inter : ((A ∩ U) ∩ (u₀ / v₀ * ·) '' (B ∩ V)).Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    apply hW_not_meagre
    refine (hM₁.union hM₂).mono ?_
    rintro x ⟨hxU, y, hyV, rfl⟩
    by_cases hxA : u₀ / v₀ * y ∈ A
    · right
      refine ⟨y, ⟨hyV, fun hyB ↦ ?_⟩, rfl⟩
      have hmem : u₀ / v₀ * y ∈ (A ∩ U) ∩ (u₀ / v₀ * ·) '' (B ∩ V) :=
        ⟨⟨hxA, hxU⟩, y, ⟨hyB, hyV⟩, rfl⟩
      rw [h_empty] at hmem
      exact hmem
    · exact Or.inl ⟨hxU, hxA⟩
  rcases h_inter with ⟨_, ⟨haA, -⟩, b, ⟨hbB, -⟩, rfl⟩
  exact ⟨u₀ / v₀ * b, haA, b, hbB, mul_div_cancel_right (u₀ / v₀) b⟩

/-- **Pettis's theorem (left-inverse product form)**: in a Baire topological group $G$, if $A =ᵇ U$
and $B =ᵇ V$ for open subsets $U, V \subseteq G$, then $U^{-1} * V \subseteq A^{-1} * B$. -/
@[to_additive /-- **Pettis's theorem (negation-sum form)**: in a Baire additive topological group
$G$, if $A =ᵇ U$ and $B =ᵇ V$ for open sets $U, V \subseteq G$, then $-U + V \subseteq -A + B$. -/]
theorem inv_mul_subset_inv_mul_of_residualEq_isOpen {A B U V : Set G}
    (hA : A =ᵇ U) (hB : B =ᵇ V) (hU : IsOpen U) (hV : IsOpen V) :
    U⁻¹ * V ⊆ A⁻¹ * B := by
  have hA' : A⁻¹ =ᵇ U⁻¹ := residualEq_inv_iff.mpr hA
  have hB' : B⁻¹ =ᵇ V⁻¹ := residualEq_inv_iff.mpr hB
  simpa only [div_eq_mul_inv, inv_inv] using
    div_subset_div_of_residualEq_isOpen hA' hB' hU.inv hV.inv

/-- **Pettis's theorem (product form)**: in a Baire topological group $G$, if $A =ᵇ U$ and $B =ᵇ V$
for open subsets $U, V \subseteq G$, then $U * V \subseteq A * B$. -/
@[to_additive /-- **Pettis's theorem (sum form)**: in a Baire additive topological group $G$, if
$A =ᵇ U$ and $B =ᵇ V$ for open subsets $U, V \subseteq G$, then $U + V \subseteq A + B$. -/]
theorem mul_subset_mul_of_residualEq_isOpen {A B U V : Set G}
    (hA : A =ᵇ U) (hB : B =ᵇ V) (hU : IsOpen U) (hV : IsOpen V) :
    U * V ⊆ A * B := by
  have hB' : B⁻¹ =ᵇ V⁻¹ := residualEq_inv_iff.mpr hB
  simpa only [div_eq_mul_inv, inv_inv] using
    div_subset_div_of_residualEq_isOpen hA hB' hU hV.inv

/-- In a Baire topological group, the pointwise quotient $A / B$ of two non-meagre Baire-measurable
sets has nonempty interior. -/
@[to_additive /-- In a Baire additive topological group, the pointwise difference $A - B$ of two
non-meagre Baire-measurable sets has nonempty interior. -/]
theorem BaireMeasurableSet.nonempty_interior_div {A B : Set G}
    (hA : BaireMeasurableSet A) (hB : BaireMeasurableSet B)
    (hAm : ¬ IsMeagre A) (hBm : ¬ IsMeagre B) :
    (interior (A / B)).Nonempty := by
  rcases hA.residualEq_isOpen with ⟨U, hU, hAU⟩
  rcases hB.residualEq_isOpen with ⟨V, hV, hBV⟩
  have hUne : U.Nonempty := nonempty_of_not_isMeagre fun hUm ↦ hAm ((isMeagre_congr hAU).mpr hUm)
  have hVne : V.Nonempty := nonempty_of_not_isMeagre fun hVm ↦ hBm ((isMeagre_congr hBV).mpr hVm)
  exact (hUne.div hVne).mono <| interior_maximal
    (div_subset_div_of_residualEq_isOpen hAU hBV hU hV) hU.div_right

/-- In a Baire topological group, the pointwise product $A^{-1} * B$ of two non-meagre
Baire-measurable sets has nonempty interior. -/
@[to_additive /-- In a Baire additive topological group, the pointwise sum $-A + B$ of two
non-meagre Baire-measurable sets has nonempty interior. -/]
theorem BaireMeasurableSet.nonempty_interior_inv_mul {A B : Set G}
    (hA : BaireMeasurableSet A) (hB : BaireMeasurableSet B)
    (hAm : ¬ IsMeagre A) (hBm : ¬ IsMeagre B) :
    (interior (A⁻¹ * B)).Nonempty := by
  rcases hA.residualEq_isOpen with ⟨U, hU, hAU⟩
  rcases hB.residualEq_isOpen with ⟨V, hV, hBV⟩
  have hUne : U.Nonempty := nonempty_of_not_isMeagre fun hUm ↦ hAm ((isMeagre_congr hAU).mpr hUm)
  have hVne : V.Nonempty := nonempty_of_not_isMeagre fun hVm ↦ hBm ((isMeagre_congr hBV).mpr hVm)
  exact (hUne.inv.mul hVne).mono <| interior_maximal
    (inv_mul_subset_inv_mul_of_residualEq_isOpen hAU hBV hU hV) hU.inv.mul_right

/-- In a Baire topological group, the pointwise product $A * B$ of two non-meagre Baire-measurable
sets has nonempty interior. -/
@[to_additive /-- In a Baire additive topological group, the pointwise sum $A + B$ of two non-meagre
Baire-measurable sets has nonempty interior. -/]
theorem BaireMeasurableSet.nonempty_interior_mul {A B : Set G}
    (hA : BaireMeasurableSet A) (hB : BaireMeasurableSet B)
    (hAm : ¬ IsMeagre A) (hBm : ¬ IsMeagre B) :
    (interior (A * B)).Nonempty := by
  simpa only [inv_inv] using hA.inv.nonempty_interior_inv_mul hB (mt IsMeagre.iff_inv.mp hAm) hBm

/-- **Pettis's theorem (neighborhood of identity, right quotient)**: if $A$ is a non-meagre
Baire-measurable subset of a Baire topological group $G$, then $1 \in \mathrm{int}(A / A)$. -/
@[to_additive /-- **Pettis's theorem (neighborhood of zero, difference)**: if $A$ is a non-meagre
Baire-measurable set in a Baire additive topological group $G$, then
$0 \in \mathrm{int}(A - A)$. -/]
theorem BaireMeasurableSet.one_mem_interior_div_self {A : Set G}
    (hA : BaireMeasurableSet A) (hAm : ¬ IsMeagre A) :
    (1 : G) ∈ interior (A / A) := by
  rcases hA.residualEq_isOpen with ⟨U, hU, hAU⟩
  obtain ⟨u, hu⟩ : U.Nonempty :=
    nonempty_of_not_isMeagre fun hUm ↦ hAm ((isMeagre_congr hAU).mpr hUm)
  have h1 : (1 : G) ∈ U / U := ⟨u, hu, u, hu, div_self' u⟩
  exact interior_maximal (div_subset_div_of_residualEq_isOpen hAU hAU hU hU) hU.div_right h1

/-- If $A$ is a non-meagre Baire-measurable subset of a Baire topological group $G$, then $A / A$ is
a neighborhood of $1 \in G$. -/
@[to_additive /-- If $A$ is a non-meagre Baire-measurable subset of a Baire additive topological
group $G$, then $A - A$ is a neighborhood of $0 \in G$. -/]
theorem BaireMeasurableSet.div_self_mem_nhds_one {A : Set G}
    (hA : BaireMeasurableSet A) (hAm : ¬ IsMeagre A) :
    A / A ∈ 𝓝 (1 : G) := mem_interior_iff_mem_nhds.mp (hA.one_mem_interior_div_self hAm)

/-- **Pettis's theorem (neighborhood of identity, left quotient)**: if $A$ is a non-meagre
Baire-measurable subset of a Baire topological group $G$, then $1 \in \mathrm{int}(A^{-1} * A)$. -/
@[to_additive /-- **Pettis's theorem (neighborhood of zero, negation-sum)**: if $A$ is a non-meagre
Baire-measurable subset of a Baire additive topological group $G$, then
$0 \in \mathrm{int}(-A + A)$. -/]
theorem BaireMeasurableSet.one_mem_interior_inv_mul_self {A : Set G}
    (hA : BaireMeasurableSet A) (hAm : ¬ IsMeagre A) :
    (1 : G) ∈ interior (A⁻¹ * A) := by
  rcases hA.residualEq_isOpen with ⟨U, hU, hAU⟩
  obtain ⟨u, hu⟩ : U.Nonempty :=
    nonempty_of_not_isMeagre fun hUm ↦ hAm ((isMeagre_congr hAU).mpr hUm)
  have h1 : (1 : G) ∈ U⁻¹ * U := ⟨u⁻¹, Set.inv_mem_inv.mpr hu, u, hu, inv_mul_cancel u⟩
  exact interior_maximal
    (inv_mul_subset_inv_mul_of_residualEq_isOpen hAU hAU hU hU) hU.inv.mul_right h1

/-- If $A$ is a non-meagre Baire-measurable subset of a Baire topological group $G$, then
$A^{-1} * A$ is a neighborhood of $1 \in G$. -/
@[to_additive /-- If $A$ is a non-meagre Baire-measurable subset of a Baire additive topological
group $G$, then $-A + A$ is a neighborhood of $0 \in G$. -/]
theorem BaireMeasurableSet.inv_mul_self_mem_nhds_one {A : Set G}
    (hA : BaireMeasurableSet A) (hAm : ¬ IsMeagre A) :
    A⁻¹ * A ∈ 𝓝 (1 : G) := mem_interior_iff_mem_nhds.mp (hA.one_mem_interior_inv_mul_self hAm)

end Pettis

/-! ### Meagre-or-Clopen Dichotomy for Baire-Measurable Subgroups -/

section Subgroups

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]

/-- Every non-meagre Baire-measurable subgroup of a Baire topological group is open. -/
@[to_additive /-- Every non-meagre Baire-measurable additive subgroup of a Baire additive
topological group is open. -/]
theorem Subgroup.isOpen_of_baireMeasurableSet_of_not_isMeagre (H : Subgroup G)
    (hH : BaireMeasurableSet (H : Set G)) (hHm : ¬ IsMeagre (H : Set G)) :
    IsOpen (H : Set G) := by
  refine H.isOpen_of_mem_nhds (g := 1) ?_
  filter_upwards [hH.div_self_mem_nhds_one hHm] with g hg
  rcases hg with ⟨a, ha, b, hb, rfl⟩
  exact H.div_mem ha hb

/-- Every non-meagre Baire-measurable subgroup of a Baire topological group is clopen (both closed
and open). -/
@[to_additive /-- Every non-meagre Baire-measurable additive subgroup of a Baire additive
topological group is clopen (both closed and open). -/]
theorem Subgroup.isClopen_of_baireMeasurableSet_of_not_isMeagre (H : Subgroup G)
    (hH : BaireMeasurableSet (H : Set G)) (hHm : ¬ IsMeagre (H : Set G)) :
    IsClopen (H : Set G) := by
  have h_open := H.isOpen_of_baireMeasurableSet_of_not_isMeagre hH hHm
  exact ⟨H.isClosed_of_isOpen h_open, h_open⟩

/-- **Meagre-or-clopen dichotomy**: every Baire-measurable subgroup of a Baire topological group is
either meagre or clopen. -/
@[to_additive /-- **Meagre-or-clopen dichotomy**: every Baire-measurable additive subgroup of a
Baire additive topological group is either meagre or clopen. -/]
theorem Subgroup.isMeagre_or_isClopen_of_baireMeasurableSet (H : Subgroup G)
    (hH : BaireMeasurableSet (H : Set G)) :
    IsMeagre (H : Set G) ∨ IsClopen (H : Set G) := by
  by_cases hHm : IsMeagre (H : Set G)
  · exact Or.inl hHm
  · exact Or.inr (H.isClopen_of_baireMeasurableSet_of_not_isMeagre hH hHm)

/-- A subgroup of a Baire topological group with countable coset space $G / H$ is non-meagre. -/
@[to_additive /-- An additive subgroup of a Baire additive topological group with countable quotient
$G / H$ is non-meagre. -/]
theorem Subgroup.not_isMeagre_of_countable_quotient (H : Subgroup G) [Countable (G ⧸ H)] :
    ¬ IsMeagre (H : Set G) := by
  intro hHm
  let rep : G ⧸ H → G := Quotient.out
  have hcover : (univ : Set G) = ⋃ q : G ⧸ H, rep q • (H : Set G) := by
    ext g
    simp only [mem_univ, mem_iUnion, true_iff]
    refine ⟨QuotientGroup.mk g, (rep (QuotientGroup.mk g))⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
    exact QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq (QuotientGroup.mk g)))
  have huniv_meagre : IsMeagre (univ : Set G) := by
    rw [hcover]
    exact isMeagre_iUnion fun q ↦ hHm.smul_set (rep q)
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty huniv_meagre

/-- Every Baire-measurable subgroup of countable index (`Countable (G ⧸ H)`) in a Baire topological
group is clopen. -/
@[to_additive /-- Every Baire-measurable additive subgroup of countable index (`Countable (G ⧸ H)`)
in a Baire additive topological group is clopen. -/]
theorem Subgroup.isClopen_of_baireMeasurableSet_of_countable_quotient (H : Subgroup G)
    [Countable (G ⧸ H)] (hH : BaireMeasurableSet (H : Set G)) :
    IsClopen (H : Set G) :=
  H.isClopen_of_baireMeasurableSet_of_not_isMeagre hH H.not_isMeagre_of_countable_quotient

/-- Every Baire-measurable subgroup of countable index (`Countable (G ⧸ H)`) in a Baire topological
group is open. -/
@[to_additive /-- Every Baire-measurable additive subgroup of countable index (`Countable (G ⧸ H)`)
in a Baire additive topological group is open. -/]
theorem Subgroup.isOpen_of_baireMeasurableSet_of_countable_quotient (H : Subgroup G)
    [Countable (G ⧸ H)] (hH : BaireMeasurableSet (H : Set G)) :
    IsOpen (H : Set G) := (H.isClopen_of_baireMeasurableSet_of_countable_quotient hH).2

end Subgroups

/-! ### Automatic Continuity of Baire-Measurable and Borel Group Homomorphisms -/

section AutomaticContinuity

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LindelofSpace H]

/-- **Automatic continuity of Baire-measurable group homomorphisms**: any group homomorphism
$f : G \to* H$ from a Baire topological group $G$ to a Lindelöf topological group $H$ such that the
preimage of every open subset of $H$ has the property of Baire is continuous. -/
@[to_additive /-- **Automatic continuity of Baire-measurable additive group homomorphisms**: any
additive group homomorphism $f : G \to+ H$ from a Baire additive topological group $G$ to a Lindelöf
additive topological group $H$ whose open preimages have the property of Baire is continuous. -/]
theorem MonoidHom.continuous_of_baireMeasurable_preimage
    (f : G →* H) (hf : ∀ U : Set H, IsOpen U → BaireMeasurableSet (f ⁻¹' U)) :
    Continuous f := by
  refine continuous_of_tendsto_nhds_one f ?_
  rw [tendsto_def]
  intro W hW
  obtain ⟨V, hV_nhds, hVV⟩ := exists_nhds_split_inv hW
  let V₀ : Set H := interior V
  have hV₀_open : IsOpen V₀ := isOpen_interior
  have h1V₀ : (1 : H) ∈ V₀ := mem_interior_iff_mem_nhds.mpr hV_nhds
  obtain ⟨t, htc, hcover⟩ : ∃ t : Set H, t.Countable ∧ ⋃ y ∈ t, (· * y) '' V₀ = univ := by
    refine countable_cover_nhds (U := fun y ↦ (· * y) '' V₀) fun y ↦ ?_
    exact (isOpenMap_mul_right y V₀ hV₀_open).mem_nhds ⟨1, h1V₀, one_mul y⟩
  have hG_cover : ⋃ y ∈ t, f ⁻¹' ((· * y) '' V₀) = univ := by
    rw [← preimage_iUnion₂, hcover, preimage_univ]
  have hG_not_meagre : ¬ IsMeagre (⋃ y ∈ t, f ⁻¹' ((· * y) '' V₀)) := by
    rw [hG_cover]
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  obtain ⟨y, -, hy_not_meagre⟩ := exists_of_not_isMeagre_biUnion htc hG_not_meagre
  have hy_bm : BaireMeasurableSet (f ⁻¹' ((· * y) '' V₀)) :=
    hf _ (isOpenMap_mul_right y V₀ hV₀_open)
  filter_upwards [hy_bm.div_self_mem_nhds_one hy_not_meagre] with g hg
  rcases hg with ⟨a, ha, b, hb, rfl⟩
  rcases ha with ⟨u, hu, hau⟩
  rcases hb with ⟨v, hv, hbv⟩
  have huv : u / v ∈ W := hVV u (interior_subset hu) v (interior_subset hv)
  have heq : f (a / b) = u / v := by
    calc f (a / b) = f a / f b := map_div f a b
      _ = (u * y) / (v * y) := by rw [← hau, ← hbv]
      _ = u / v := by
        rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_assoc u y y⁻¹, mul_inv_cancel, mul_one,
          ← div_eq_mul_inv]
  simpa only [mem_preimage, heq] using huv

/-- **Automatic continuity of Borel-measurable group homomorphisms**: any measurable group
homomorphism $f : G \to* H$ from a Baire Borel group $G$ into a Lindelöf topological group $H$ with
measurable open sets is continuous. -/
@[to_additive /-- **Automatic continuity of Borel-measurable additive group homomorphisms**: any
measurable additive group homomorphism $f : G \to+ H$ from a Baire Borel additive group $G$ into a
Lindelöf additive topological group $H$ with measurable open sets is continuous. -/]
theorem MonoidHom.continuous_of_measurable
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [OpensMeasurableSpace H]
    (f : G →* H) (hf : Measurable f) :
    Continuous f :=
  f.continuous_of_baireMeasurable_preimage fun _ hU ↦ (hf hU.measurableSet).baireMeasurableSet

end AutomaticContinuity

/-! ### Domain-Authentic Positive and Negative Witnesses on $\mathbb{R}$ and $\mathbb{Q}$ -/

section Witnesses

/-- Witness on $\mathbb{R}$: the subset $(0, 1) \cup \{2\}$ is not open in $\mathbb{R}$. -/
theorem not_isOpen_Ioo_union_singleton : ¬ IsOpen (Set.Ioo (0 : ℝ) 1 ∪ {2}) := by
  intro ho
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 2 (Or.inr rfl)
  set r : ℝ := min (ε / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hmem : 2 - r ∈ Set.Ioo (0 : ℝ) 1 ∪ {2} := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, show 2 - r - 2 = -r by ring, abs_neg, abs_of_pos hr_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  rcases hmem with ⟨_, hlt1⟩ | heq
  · have hr_le : r ≤ 1 / 2 := min_le_right _ _
    linarith
  · linarith [mem_singleton_iff.mp heq]

/-- Witness on $\mathbb{R}$: the subset $(0, 1) \cup \{2\}$ is not closed in $\mathbb{R}$. -/
theorem not_isClosed_Ioo_union_singleton : ¬ IsClosed (Set.Ioo (0 : ℝ) 1 ∪ {2}) := by
  intro hc
  have hsub : closure (Set.Ioo (0 : ℝ) 1) ⊆ Set.Ioo (0 : ℝ) 1 ∪ {2} :=
    (closure_mono subset_union_left).trans hc.closure_eq.subset
  rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at hsub
  have h0 : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∪ {2} := hsub ⟨le_rfl, zero_le_one⟩
  norm_num at h0

/-- Positive witness on $\mathbb{R}$: the neither-open-nor-closed set $(0, 1) \cup \{2\}$ has the
property of Baire. -/
theorem baireMeasurableSet_Ioo_union_singleton : BaireMeasurableSet (Set.Ioo (0 : ℝ) 1 ∪ {2}) :=
  isOpen_Ioo.baireMeasurableSet.union isClosed_singleton.measurableSet.baireMeasurableSet

/-- Positive witness on $\mathbb{R}$: the set $(0, 1) \cup \{2\}$ is non-meagre in $\mathbb{R}$. -/
theorem not_isMeagre_Ioo_union_singleton : ¬ IsMeagre (Set.Ioo (0 : ℝ) 1 ∪ {2}) := fun h ↦
  not_isMeagre_of_isOpen isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one) (h.mono subset_union_left)

/-- Exact difference-set computation on $\mathbb{R}$:
$((0, 1) \cup \{2\}) - ((0, 1) \cup \{2\}) = (-2, -1) \cup (-1, 1) \cup (1, 2)$. -/
theorem sub_self_Ioo_union_singleton_eq : (Set.Ioo (0 : ℝ) 1 ∪ {2}) - (Set.Ioo (0 : ℝ) 1 ∪ {2}) =
      Set.Ioo (-2) (-1) ∪ Set.Ioo (-1) 1 ∪ Set.Ioo 1 2 := by
  ext x
  constructor
  · rintro ⟨a, ⟨ha0, ha1⟩ | rfl, b, ⟨hb0, hb1⟩ | rfl, rfl⟩
    · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl (Or.inr ⟨by norm_num, by norm_num⟩)
  · rintro ((⟨hx1, hx2⟩ | ⟨hx1, hx2⟩) | ⟨hx1, hx2⟩)
    · exact ⟨x + 2, Or.inl ⟨by linarith, by linarith⟩, 2, Or.inr rfl, by ring⟩
    · exact ⟨(1 + x) / 2, Or.inl ⟨by linarith, by linarith⟩,
        (1 - x) / 2, Or.inl ⟨by linarith, by linarith⟩, by ring⟩
    · exact ⟨2, Or.inr rfl, 2 - x, Or.inl ⟨by linarith, by linarith⟩, by ring⟩

/-- Positive witness for Pettis's difference theorem on $\mathbb{R}$: $0$ lies in the interior of
$((0, 1) \cup \{2\}) - ((0, 1) \cup \{2\})$. -/
theorem zero_mem_interior_sub_self_Ioo_union_singleton :
    (0 : ℝ) ∈ interior ((Set.Ioo (0 : ℝ) 1 ∪ {2}) - (Set.Ioo (0 : ℝ) 1 ∪ {2})) :=
  baireMeasurableSet_Ioo_union_singleton.zero_mem_interior_sub_self
    not_isMeagre_Ioo_union_singleton

/-- Sharpness of non-meagreness on $\mathbb{R}$: the additive subgroup $\mathbb{Q} \subseteq
\mathbb{R}$ (`(Rat.castHom ℝ).range`) is countable and therefore meagre in $\mathbb{R}$. -/
theorem isMeagre_ratCast_range : IsMeagre ((Rat.castHom ℝ).range : Set ℝ) := by
  have hc : ((Rat.castHom ℝ).range : Set ℝ).Countable := by
    change (Set.range (Rat.cast : ℚ → ℝ)).Countable
    exact countable_range _
  have hsingle : ∀ x : ℝ, IsMeagre ({x} : Set ℝ) := fun x ↦
    (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton x)).isMeagre
  simpa only [biUnion_of_singleton] using isMeagre_biUnion hc fun x _ ↦ hsingle x

/-- The additive subgroup $\mathbb{Q} \subseteq \mathbb{R}$ (`(Rat.castHom ℝ).range`) has the
property of Baire. -/
theorem baireMeasurableSet_ratCast_range : BaireMeasurableSet ((Rat.castHom ℝ).range : Set ℝ) :=
  isMeagre_ratCast_range.baireMeasurableSet

/-- Sharpness of non-meagreness in Pettis's theorem and the subgroup dichotomy: although
$\mathbb{Q} \subseteq \mathbb{R}$ is a Baire-measurable additive subgroup, its interior is empty. -/
theorem interior_ratCast_range_eq_empty : interior ((Rat.castHom ℝ).range : Set ℝ) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  exact not_isMeagre_of_isOpen isOpen_interior ⟨x, hx⟩
    (isMeagre_ratCast_range.mono interior_subset)

/-- Sharpness of non-meagreness in `AddSubgroup.isOpen_of_baireMeasurableSet_of_not_isMeagre`:
the Baire-measurable additive subgroup $\mathbb{Q} \subseteq \mathbb{R}$ is not open. -/
theorem not_isOpen_ratCast_range : ¬ IsOpen ((Rat.castHom ℝ).range : Set ℝ) := by
  intro ho
  have h0 : (0 : ℝ) ∈ ((Rat.castHom ℝ).range : Set ℝ) := (Rat.castHom ℝ).range.zero_mem
  rw [← ho.interior_eq, interior_ratCast_range_eq_empty] at h0
  exact h0

namespace TauCeti.ForcedDiscrete

/-- An additive commutative group `M` equipped with the discrete topology `TauCeti.ForcedDiscrete M`
is countable whenever `M` is countable (hence automatically a `LindelofSpace`). -/
instance instCountable (M : Type*) [AddCommGroup M] [Countable M] :
    Countable (TauCeti.ForcedDiscrete M) :=
  (TauCeti.ForcedDiscrete.addEquiv M).symm.injective.countable

/-- `TauCeti.ForcedDiscrete M` inherits `[Nontrivial]` from `M`. -/
instance instNontrivial (M : Type*) [AddCommGroup M] [Nontrivial M] :
    Nontrivial (TauCeti.ForcedDiscrete M) :=
  (TauCeti.ForcedDiscrete.addEquiv M).symm.toEquiv.nontrivial

/-- Canonical Borel measurable space on `TauCeti.ForcedDiscrete M` (the discrete $\sigma$-algebra
on `M`). -/
instance instMeasurableSpace (M : Type*) : MeasurableSpace (TauCeti.ForcedDiscrete M) :=
  borel (TauCeti.ForcedDiscrete M)

/-- `TauCeti.ForcedDiscrete M` is a Borel space with respect to its discrete topology. -/
instance instBorelSpace (M : Type*) : BorelSpace (TauCeti.ForcedDiscrete M) := ⟨rfl⟩

end TauCeti.ForcedDiscrete

/-- Sharpness of `[BaireSpace G]` in automatic continuity: every subset of discrete $\mathbb{Q}$
(`TauCeti.ForcedDiscrete ℚ`, which is a countable discrete, hence Lindelöf, topological additive
group) has countable—hence Borel and Baire-measurable—preimage in standard $\mathbb{Q}$ under the
identity homomorphism. -/
theorem baireMeasurableSet_preimage_forcedDiscrete_rat
    (U : Set (TauCeti.ForcedDiscrete ℚ)) :
    BaireMeasurableSet (((TauCeti.ForcedDiscrete.addEquiv ℚ).toAddMonoidHom :
      ℚ →+ TauCeti.ForcedDiscrete ℚ) ⁻¹' U) := (Set.to_countable _).measurableSet.baireMeasurableSet

/-- The identity additive group homomorphism from standard $\mathbb{Q}$ to discrete $\mathbb{Q}$
(`TauCeti.ForcedDiscrete ℚ`) is Borel measurable. -/
theorem measurable_forcedDiscrete_rat :
    Measurable ((TauCeti.ForcedDiscrete.addEquiv ℚ).toAddMonoidHom :
      ℚ →+ TauCeti.ForcedDiscrete ℚ) := fun _ _ ↦
  (Set.to_countable _).measurableSet

/-- Sharpness of `[BaireSpace G]` in automatic continuity: the identity additive homomorphism from
standard $\mathbb{Q}$ to discrete $\mathbb{Q}$ (`TauCeti.ForcedDiscrete ℚ`) is nowhere continuous
(discontinuous at every $q \in \mathbb{Q}$). -/
theorem not_continuousAt_forcedDiscrete_rat (q : ℚ) :
    ¬ ContinuousAt ((TauCeti.ForcedDiscrete.addEquiv ℚ).toAddMonoidHom :
      ℚ →+ TauCeti.ForcedDiscrete ℚ) q := by
  intro hc
  let f : ℚ →+ TauCeti.ForcedDiscrete ℚ := (TauCeti.ForcedDiscrete.addEquiv ℚ).toAddMonoidHom
  have hnhds : f ⁻¹' ({f q} : Set (TauCeti.ForcedDiscrete ℚ)) ∈ 𝓝 q :=
    hc ((isOpen_discrete _).mem_nhds rfl)
  have hpre : f ⁻¹' ({f q} : Set (TauCeti.ForcedDiscrete ℚ)) = {q} := by
    ext r
    exact (TauCeti.ForcedDiscrete.addEquiv ℚ).injective.eq_iff
  rw [hpre, ← mem_interior_iff_mem_nhds, interior_singleton] at hnhds
  exact hnhds

/-- Sharpness of `[BaireSpace G]` in `AddMonoidHom.continuous_of_baireMeasurable_preimage` and
`AddMonoidHom.continuous_of_measurable`: the identity additive homomorphism from standard
$\mathbb{Q}$ to discrete $\mathbb{Q}$ (`TauCeti.ForcedDiscrete ℚ`) is Borel and Baire measurable
into a Lindelöf topological group, yet is not continuous. -/
theorem not_continuous_forcedDiscrete_rat :
    ¬ Continuous ((TauCeti.ForcedDiscrete.addEquiv ℚ).toAddMonoidHom :
      ℚ →+ TauCeti.ForcedDiscrete ℚ) :=
  fun hc ↦ not_continuousAt_forcedDiscrete_rat 0 hc.continuousAt

end Witnesses
