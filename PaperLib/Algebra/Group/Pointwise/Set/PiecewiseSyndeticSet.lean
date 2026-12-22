module

public import PaperLib.Combinatorics.CentralSet.PiecewiseSyndetic
public import PaperLib.Combinatorics.IPSet.Multiplicative
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Set.Finite.Lattice

/-!
# Piecewise Syndetic Subsets and Thick-to-$\mathrm{IP}_r$ Bridges in Semigroups and Groups

This module develops pointwise nonempty-finset characterizations, translation and isomorphism
invariance, partition regularity, cofinite stability and infinitude on infinite groups, and
Bowen–Sabok finite-cover thick-syndetic localization for `Set.IsPiecewiseSyndeticSet` and
`Set.IsAddPiecewiseSyndeticSet`, together with the `Finset`-product/sum and thick-to-$\mathrm{IP}_r$
bridges on canonical `Set.IsMulIPrSet`, `Set.IsIPrSet`, `Set.IsMulIPrStar`, and `Set.IsIPrStar`
(`PaperLib.Combinatorics.IPSet.Multiplicative`) over monoids, commutative monoids, and
characteristic-zero semifields.

## Main declarations

- `Set.isThickSet_iff_forall_nonempty_finset_mul_singleton_subset`,
  `Set.isSyndeticSet_iff_exists_nonempty_finset_mul_eq_univ`,
  `Set.isPiecewiseSyndeticSet_iff_exists_nonempty_finset_mul_isThickSet`,
  `Set.isPiecewiseSyndeticSet_iff_exists_finset_mul_isThickSet`,
  `Set.leftPreimageSet_isPiecewiseSyndeticSet_iff`, `Set.isPiecewiseSyndeticSet_mul_singleton_iff`,
  `Set.isPiecewiseSyndeticSet_image_mulEquiv_iff`,
  `Set.isPiecewiseSyndeticSet_preimage_mulEquiv_iff`: pointwise characterizations and
  translation/isomorphism invariance.
- `Set.IsPiecewiseSyndeticSet.of_union`, `Set.IsPiecewiseSyndeticSet.biUnion_finset`,
  `Set.exists_isPiecewiseSyndeticSet_preimage_of_finite`: partition regularity in groups.
- `Set.IsThickSet.diff_finite`, `Set.IsThickSet.infinite`, `Set.IsPiecewiseSyndeticSet.diff_finite`,
  `Set.IsPiecewiseSyndeticSet.infinite`, `Set.not_isPiecewiseSyndeticSet_of_finite`: cofinite
  stability and infinitude in infinite groups.
- `Set.exists_thick_syndetic_localization`, `Set.exists_addThick_addSyndetic_localization`:
  Bowen–Sabok finite-cover thick-syndetic localization.
- `Set.isMulIPrSet_iff_exists_finsetProd`, `Set.isIPrSet_iff_exists_finsetSum`,
  `Set.isMulIPrStar_univ_of_one_le`, `Set.isIPrStar_univ_of_one_le`,
  `Set.IsThickSet.isMulIPrSet`, `Set.IsAddThickSet.isIPrSet`, `Set.IsThickSet.isIPrSet_units_coe`:
  `Finset`-product/sum characterizations and thick-to-$\mathrm{IP}_r$ bridges.
- `Set.isAddPiecewiseSyndeticSet_nonneg_even_int`, `Set.not_isAddSyndeticSet_nonneg_even_int`,
  `Set.not_isAddThickSet_nonneg_even_int`,
  `Set.exists_isAddPiecewiseSyndeticSet_not_isAddSyndeticSet_not_isAddThickSet`:
  concrete separation witnesses on `ℤ`.

## References

* Rongzhong Xiao, *Monochromatic quotients, products and polynomial sums in the rationals*,
  arXiv:2212.09244 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Set

open scoped Pointwise

/-! ### 1. Piecewise Syndetic Subsets in Semigroups and Groups -/

section PiecewiseSyndeticInSemigroups

variable {S : Type*} [Semigroup S]

/-- Right translation $T \cdot \{g\}$ preserves thickness in any semigroup $S$. -/
@[to_additive
  /-- Right translation $T + \{g\}$ preserves additive thickness in any additive semigroup $S$. -/]
theorem IsThickSet.mul_singleton {T : Set S} (hT : IsThickSet T) (g : S) :
    IsThickSet (T * {g}) := by
  rw [isThickSet_iff] at hT ⊢
  intro F
  obtain ⟨s, hs⟩ := hT F
  exact ⟨s * g, fun t ht ↦ ⟨t * s, hs t ht, g, Set.mem_singleton g, mul_assoc t s g⟩⟩

/-- Right translation $A \cdot \{g\}$ preserves piecewise syndeticity in any semigroup $S$. -/
@[to_additive
  /-- Right translation $A + \{g\}$ preserves additive piecewise syndeticity in any additive
  semigroup $S$. -/]
theorem IsPiecewiseSyndeticSet.mul_singleton {A : Set S} (hA : IsPiecewiseSyndeticSet A) (g : S) :
    IsPiecewiseSyndeticSet (A * {g}) := by
  obtain ⟨F, hFne, hF⟩ := isPiecewiseSyndeticSet_iff.mp hA
  refine isPiecewiseSyndeticSet_iff.mpr ⟨F, hFne, (hF.mul_singleton g).mono ?_⟩
  rintro x ⟨y, hy, z, hz, rfl⟩
  rw [Set.mem_singleton_iff.mp hz]
  rcases Set.mem_iUnion₂.mp hy with ⟨t, htF, hty⟩
  exact Set.mem_iUnion₂.mpr ⟨t, htF, mem_leftPreimageSet_iff.mpr
    ⟨t * y, mem_leftPreimageSet_iff.mp hty, g, Set.mem_singleton g, mul_assoc t y g⟩⟩

end PiecewiseSyndeticInSemigroups

section PiecewiseSyndeticInCommSemigroups

variable {S : Type*} [CommSemigroup S]

/-- In a commutative semigroup $S$, left-translation preimages preserve piecewise syndeticity. -/
@[to_additive
  /-- In a commutative additive semigroup $S$, additive left-translation preimages preserve
  additive piecewise syndeticity. -/]
theorem IsPiecewiseSyndeticSet.preimage_mul_left_of_comm {A : Set S}
    (hA : IsPiecewiseSyndeticSet A) (g : S) : IsPiecewiseSyndeticSet (leftPreimageSet g A) := by
  obtain ⟨F, hFne, hF⟩ := isPiecewiseSyndeticSet_iff.mp hA
  refine isPiecewiseSyndeticSet_iff.mpr ⟨F, hFne, (hF.preimage_mul_left g).mono fun x hx ↦ ?_⟩
  rw [mem_leftPreimageSet_iff] at hx
  rcases Set.mem_iUnion₂.mp hx with ⟨t, htF, htx⟩
  rw [mem_leftPreimageSet_iff] at htx
  refine Set.mem_iUnion₂.mpr ⟨t, htF, ?_⟩
  rw [mem_leftPreimageSet_iff, mem_leftPreimageSet_iff, mul_left_comm]
  exact htx

end PiecewiseSyndeticInCommSemigroups

section PiecewiseSyndeticInGroups

variable {G : Type*} [Group G]

/-- Nonempty-finset pointwise characterization of `Set.IsThickSet` in a group $G$. -/
@[to_additive isAddThickSet_iff_forall_nonempty_finset_add_singleton_subset
  /-- Nonempty-finset pointwise characterization of `Set.IsAddThickSet` in an additive group
  $G$. -/]
theorem isThickSet_iff_forall_nonempty_finset_mul_singleton_subset {A : Set G} :
    IsThickSet A ↔ ∀ F : Finset G, F.Nonempty → ∃ x : G, (F : Set G) * {x} ⊆ A := by
  rw [isThickSet_iff_exists_mul_singleton_subset]
  refine ⟨fun h F _ ↦ h F, fun h F ↦ ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact ⟨1, by simp⟩
  · exact h F hF

/-- Nonempty-finset pointwise characterization of `Set.IsSyndeticSet` in a group $G$. -/
@[to_additive isAddSyndeticSet_iff_exists_nonempty_finset_add_eq_univ
  /-- Nonempty-finset pointwise characterization of `Set.IsAddSyndeticSet` in an additive group
  $G$. -/]
theorem isSyndeticSet_iff_exists_nonempty_finset_mul_eq_univ {A : Set G} :
    IsSyndeticSet A ↔ ∃ F : Finset G, F.Nonempty ∧ (F : Set G) * A = Set.univ := by
  rw [isSyndeticSet_iff]
  refine ⟨fun ⟨E, hE⟩ ↦ ?_, fun ⟨F, _, hF⟩ ↦ ?_⟩
  · obtain ⟨t₀, ht₀, _⟩ := hE 1
    refine ⟨E.map (Equiv.inv G).toEmbedding, ⟨t₀⁻¹, Finset.mem_map.mpr ⟨t₀, ht₀, rfl⟩⟩,
      Set.eq_univ_of_forall fun g ↦ ?_⟩
    obtain ⟨t, htE, htg⟩ := hE g
    exact ⟨t⁻¹, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨t, htE, rfl⟩),
      t * g, htg, inv_mul_cancel_left t g⟩
  · refine ⟨F.map (Equiv.inv G).toEmbedding, fun g ↦ ?_⟩
    have hg : g ∈ (F : Set G) * A := hF ▸ Set.mem_univ g
    rcases Set.mem_mul.mp hg with ⟨f, hfF, a, haA, rfl⟩
    exact ⟨f⁻¹, Finset.mem_map.mpr ⟨f, Finset.mem_coe.mp hfF, rfl⟩, by rwa [inv_mul_cancel_left]⟩

@[to_additive]
private lemma biUnion_leftPreimageSet_eq_map_inv_mul (E : Finset G) (A : Set G) :
    (⋃ t ∈ E, leftPreimageSet t A) =
      ((E.map (Equiv.inv G).toEmbedding : Finset G) : Set G) * A := by
  ext x
  simp only [Set.mem_iUnion, mem_leftPreimageSet_iff, exists_prop, Set.mem_mul,
    Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.inv_apply]
  constructor
  · rintro ⟨t, htE, htx⟩
    exact ⟨t⁻¹, ⟨t, htE, rfl⟩, t * x, htx, inv_mul_cancel_left t x⟩
  · rintro ⟨_, ⟨t, htE, rfl⟩, a, haA, hxa⟩
    exact ⟨t, htE, by rwa [← hxa, mul_inv_cancel_left]⟩

/-- Nonempty-finset pointwise characterization of `Set.IsPiecewiseSyndeticSet` in a group $G$. -/
@[to_additive isAddPiecewiseSyndeticSet_iff_exists_nonempty_finset_add_isAddThickSet
  /-- Nonempty-finset pointwise characterization of `Set.IsAddPiecewiseSyndeticSet` in an
  additive group $G$. -/]
theorem isPiecewiseSyndeticSet_iff_exists_nonempty_finset_mul_isThickSet {A : Set G} :
    IsPiecewiseSyndeticSet A ↔ ∃ F : Finset G, F.Nonempty ∧ IsThickSet ((F : Set G) * A) := by
  rw [isPiecewiseSyndeticSet_iff]
  refine ⟨fun ⟨E, hEne, hE⟩ ↦ ⟨E.map (Equiv.inv G).toEmbedding, hEne.map, ?_⟩,
    fun ⟨F, hFne, hF⟩ ↦ ⟨F.map (Equiv.inv G).toEmbedding, hFne.map, ?_⟩⟩
  · rwa [← biUnion_leftPreimageSet_eq_map_inv_mul E A]
  · rw [biUnion_leftPreimageSet_eq_map_inv_mul (F.map (Equiv.inv G).toEmbedding) A]
    simpa [Finset.map_map] using hF

/-- Pointwise product characterization of `Set.IsPiecewiseSyndeticSet` in a group $G$: $A$ is
piecewise syndetic iff $F \cdot A$ is thick for some finite subset $F \subseteq G$. -/
@[to_additive isAddPiecewiseSyndeticSet_iff_exists_finset_add_isAddThickSet
  /-- Pointwise sum characterization of `Set.IsAddPiecewiseSyndeticSet` in an additive group $G$:
  $A$ is additively piecewise syndetic iff $F + A$ is additively thick for some finite subset
  $F \subseteq G$. -/]
theorem isPiecewiseSyndeticSet_iff_exists_finset_mul_isThickSet {A : Set G} :
    IsPiecewiseSyndeticSet A ↔ ∃ F : Finset G, IsThickSet ((F : Set G) * A) := by
  rw [isPiecewiseSyndeticSet_iff_exists_nonempty_finset_mul_isThickSet]
  refine ⟨fun ⟨F, _, hF⟩ ↦ ⟨F, hF⟩, fun ⟨F, hF⟩ ↦ ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp only [Finset.coe_empty, Set.empty_mul] at hF
    exact False.elim (not_isThickSet_empty hF)
  · exact ⟨F, hFne, hF⟩

@[to_additive]
private lemma set_mul_singleton_mul_inv_self (A : Set G) (g : G) : (A * {g}) * {g⁻¹} = A := by
  ext x
  simp only [Set.mem_mul, Set.mem_singleton_iff]
  refine ⟨?_, fun hx ↦ ⟨x * g, ⟨x, hx, g, rfl, rfl⟩, g⁻¹, rfl, mul_inv_cancel_right x g⟩⟩
  rintro ⟨_, ⟨a, ha, _, rfl, rfl⟩, _, rfl, rfl⟩
  simpa only [mul_inv_cancel_right] using ha

/-- In a group $G$, $T \cdot \{g\}$ is thick if and only if $T$ is thick. -/
@[to_additive (attr := grind =) isAddThickSet_add_singleton_iff
  /-- In an additive group $G$, $T + \{g\}$ is additively thick if and only if $T$ is additively
  thick. -/]
theorem isThickSet_mul_singleton_iff {T : Set G} (g : G) : IsThickSet (T * {g}) ↔ IsThickSet T :=
  ⟨fun h ↦ set_mul_singleton_mul_inv_self T g ▸ h.mul_singleton g⁻¹, fun h ↦ h.mul_singleton g⟩

/-- Left-translation invariance of piecewise syndeticity in a group $G$. -/
@[to_additive leftAddPreimageSet
  /-- Additive left-translation invariance of additive piecewise syndeticity in an additive group
  $G$. -/]
theorem IsPiecewiseSyndeticSet.leftPreimageSet {A : Set G} (hA : IsPiecewiseSyndeticSet A)
    (g : G) : IsPiecewiseSyndeticSet (leftPreimageSet g A) := by
  classical
  obtain ⟨F, hFne, hF⟩ := isPiecewiseSyndeticSet_iff.mp hA
  refine isPiecewiseSyndeticSet_iff.mpr
    ⟨F.image (fun t ↦ g⁻¹ * t), hFne.image _, hF.mono fun x hx ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hx with ⟨t, htF, htx⟩
  rw [mem_leftPreimageSet_iff] at htx
  refine Set.mem_iUnion₂.mpr ⟨g⁻¹ * t, Finset.mem_image.mpr ⟨t, htF, rfl⟩, ?_⟩
  rwa [mem_leftPreimageSet_iff, mem_leftPreimageSet_iff, ← mul_assoc, mul_inv_cancel_left]

/-- In a group $G$, $g^{-1} A$ is piecewise syndetic if and only if $A$ is piecewise syndetic. -/
@[to_additive (attr := grind =) leftAddPreimageSet_isAddPiecewiseSyndeticSet_iff
  /-- In an additive group $G$, $-g + A$ is additively piecewise syndetic if and only if $A$ is
  additively piecewise syndetic. -/]
theorem leftPreimageSet_isPiecewiseSyndeticSet_iff {A : Set G} (g : G) :
    IsPiecewiseSyndeticSet (leftPreimageSet g A) ↔ IsPiecewiseSyndeticSet A :=
  ⟨fun h ↦ (h.leftPreimageSet g⁻¹).mono fun _ hx ↦ by
    simpa only [mem_leftPreimageSet_iff, mul_inv_cancel_left] using hx,
   fun h ↦ h.leftPreimageSet g⟩

/-- In a group $G$, $A \cdot \{g\}$ is piecewise syndetic iff $A$ is piecewise syndetic. -/
@[to_additive (attr := grind =) isAddPiecewiseSyndeticSet_add_singleton_iff
  /-- In an additive group $G$, $A + \{g\}$ is additively piecewise syndetic iff $A$ is additively
  piecewise syndetic. -/]
theorem isPiecewiseSyndeticSet_mul_singleton_iff {A : Set G} (g : G) :
    IsPiecewiseSyndeticSet (A * {g}) ↔ IsPiecewiseSyndeticSet A :=
  ⟨fun h ↦ set_mul_singleton_mul_inv_self A g ▸ h.mul_singleton g⁻¹, fun h ↦ h.mul_singleton g⟩

/-- Left pointwise translation $\{g\} \cdot A$ preserves piecewise syndeticity in a group $G$. -/
@[to_additive
  /-- Left pointwise translation $\{g\} + A$ preserves additive piecewise syndeticity in an
  additive group $G$. -/]
theorem IsPiecewiseSyndeticSet.singleton_mul {A : Set G} (hA : IsPiecewiseSyndeticSet A) (g : G) :
    IsPiecewiseSyndeticSet ({g} * A) := by
  have heq : ({g} : Set G) * A = Set.leftPreimageSet g⁻¹ A := by
    rw [leftPreimageSet_eq_singleton_inv_mul, inv_inv]
  exact heq ▸ hA.leftPreimageSet g⁻¹

/-- In a group $G$, $\{g\} \cdot A$ is piecewise syndetic iff $A$ is piecewise syndetic. -/
@[to_additive (attr := grind =) isAddPiecewiseSyndeticSet_singleton_add_iff
  /-- In an additive group $G$, $\{g\} + A$ is additively piecewise syndetic iff $A$ is additively
  piecewise syndetic. -/]
theorem isPiecewiseSyndeticSet_singleton_mul_iff {A : Set G} (g : G) :
    IsPiecewiseSyndeticSet ({g} * A) ↔ IsPiecewiseSyndeticSet A := by
  have heq : ({g} : Set G) * A = leftPreimageSet g⁻¹ A := by
    rw [leftPreimageSet_eq_singleton_inv_mul, inv_inv]
  exact heq ▸ leftPreimageSet_isPiecewiseSyndeticSet_iff g⁻¹

end PiecewiseSyndeticInGroups

section GroupEquivTransfer

variable {G H : Type*} [Group G] [Group H]

@[to_additive]
private lemma preimage_mulEquiv_eq_image_symm (e : G ≃* H) (B : Set H) :
    e ⁻¹' B = e.symm '' B := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image]
  exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨_, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩

/-- Group isomorphisms map thick subsets to thick subsets. -/
@[to_additive
  /-- Additive group isomorphisms map additively thick subsets to additively thick subsets. -/]
theorem IsThickSet.image_mulEquiv (e : G ≃* H) {T : Set G} (hT : IsThickSet T) :
    IsThickSet (e '' T) := by
  classical
  rw [isThickSet_iff] at hT ⊢
  intro F
  obtain ⟨s, hs⟩ := hT (F.image e.symm)
  exact ⟨e s, fun u hu ↦ ⟨e.symm u * s, hs (e.symm u) (Finset.mem_image.mpr ⟨u, hu, rfl⟩),
    by rw [map_mul, MulEquiv.apply_symm_apply]⟩⟩

/-- Thickness is invariant under forward image by a group isomorphism $e : G \simeq^* H$. -/
@[to_additive (attr := grind =) isAddThickSet_image_addEquiv_iff
  /-- Additive thickness is invariant under forward image by $e : G \simeq^+ H$. -/]
theorem isThickSet_image_mulEquiv_iff (e : G ≃* H) {T : Set G} :
    IsThickSet (e '' T) ↔ IsThickSet T :=
  ⟨fun h ↦ by simpa only [Set.image_image, MulEquiv.symm_apply_apply, Set.image_id'] using
    h.image_mulEquiv e.symm, fun h ↦ h.image_mulEquiv e⟩

/-- Thickness is invariant under preimage by a group isomorphism $e : G \simeq^* H$. -/
@[to_additive (attr := grind =) isAddThickSet_preimage_addEquiv_iff
  /-- Additive thickness is invariant under preimage by $e : G \simeq^+ H$. -/]
theorem isThickSet_preimage_mulEquiv_iff (e : G ≃* H) {B : Set H} :
    IsThickSet (e ⁻¹' B) ↔ IsThickSet B := by
  rw [preimage_mulEquiv_eq_image_symm, isThickSet_image_mulEquiv_iff]

/-- Group isomorphisms map syndetic subsets to syndetic subsets. -/
@[to_additive
  /-- Additive group isomorphisms map additively syndetic subsets to additively syndetic
  subsets. -/]
theorem IsSyndeticSet.image_mulEquiv (e : G ≃* H) {A : Set G} (hA : IsSyndeticSet A) :
    IsSyndeticSet (e '' A) := by
  classical
  rw [isSyndeticSet_iff] at hA ⊢
  obtain ⟨F, hF⟩ := hA
  refine ⟨F.image e, fun y ↦ ?_⟩
  obtain ⟨t, htF, hty⟩ := hF (e.symm y)
  exact ⟨e t, Finset.mem_image.mpr ⟨t, htF, rfl⟩,
    ⟨t * e.symm y, hty, by rw [map_mul, MulEquiv.apply_symm_apply]⟩⟩

/-- Syndeticity is invariant under forward image by a group isomorphism $e : G \simeq^* H$. -/
@[to_additive (attr := grind =) isAddSyndeticSet_image_addEquiv_iff
  /-- Additive syndeticity is invariant under forward image by $e : G \simeq^+ H$. -/]
theorem isSyndeticSet_image_mulEquiv_iff (e : G ≃* H) {A : Set G} :
    IsSyndeticSet (e '' A) ↔ IsSyndeticSet A :=
  ⟨fun h ↦ by simpa only [Set.image_image, MulEquiv.symm_apply_apply, Set.image_id'] using
    h.image_mulEquiv e.symm, fun h ↦ h.image_mulEquiv e⟩

/-- Syndeticity is invariant under preimage by a group isomorphism $e : G \simeq^* H$. -/
@[to_additive (attr := grind =) isAddSyndeticSet_preimage_addEquiv_iff
  /-- Additive syndeticity is invariant under preimage by $e : G \simeq^+ H$. -/]
theorem isSyndeticSet_preimage_mulEquiv_iff (e : G ≃* H) {B : Set H} :
    IsSyndeticSet (e ⁻¹' B) ↔ IsSyndeticSet B := by
  rw [preimage_mulEquiv_eq_image_symm, isSyndeticSet_image_mulEquiv_iff]

/-- Group isomorphisms map piecewise syndetic subsets to piecewise syndetic subsets. -/
@[to_additive
  /-- Additive group isomorphisms map additively piecewise syndetic subsets to additively piecewise
  syndetic subsets. -/]
theorem IsPiecewiseSyndeticSet.image_mulEquiv (e : G ≃* H) {A : Set G}
    (hA : IsPiecewiseSyndeticSet A) : IsPiecewiseSyndeticSet (e '' A) := by
  classical
  obtain ⟨F, hF⟩ := isPiecewiseSyndeticSet_iff_exists_finset_mul_isThickSet.mp hA
  refine isPiecewiseSyndeticSet_iff_exists_finset_mul_isThickSet.mpr ⟨F.image e, ?_⟩
  rw [Finset.coe_image, ← Set.image_mul]
  exact hF.image_mulEquiv e

/-- Piecewise syndeticity is invariant under forward image by $e : G \simeq^* H$. -/
@[to_additive (attr := grind =) isAddPiecewiseSyndeticSet_image_addEquiv_iff
  /-- Additive piecewise syndeticity is invariant under forward image by $e : G \simeq^+ H$. -/]
theorem isPiecewiseSyndeticSet_image_mulEquiv_iff (e : G ≃* H) {A : Set G} :
    IsPiecewiseSyndeticSet (e '' A) ↔ IsPiecewiseSyndeticSet A :=
  ⟨fun h ↦ by simpa only [Set.image_image, MulEquiv.symm_apply_apply, Set.image_id'] using
    h.image_mulEquiv e.symm, fun h ↦ h.image_mulEquiv e⟩

/-- Piecewise syndeticity is invariant under preimage by $e : G \simeq^* H$. -/
@[to_additive (attr := grind =) isAddPiecewiseSyndeticSet_preimage_addEquiv_iff
  /-- Additive piecewise syndeticity is invariant under preimage by $e : G \simeq^+ H$. -/]
theorem isPiecewiseSyndeticSet_preimage_mulEquiv_iff (e : G ≃* H) {B : Set H} :
    IsPiecewiseSyndeticSet (e ⁻¹' B) ↔ IsPiecewiseSyndeticSet B := by
  rw [preimage_mulEquiv_eq_image_symm, isPiecewiseSyndeticSet_image_mulEquiv_iff]

end GroupEquivTransfer

/-! ### 2. Partition Regularity, Cofinite Stability, and Bowen–Sabok Localization -/

section PartitionRegularityAndCofiniteStability

variable {G : Type*} [Group G]

/-- If $T_1 \cup T_2$ is thick in a group $G$ and $H \subseteq G$ witnesses that $T_2$ is not
thick, then $H^{-1} \cdot T_1$ is thick in $G$. -/
@[to_additive
  /-- If $T_1 \cup T_2$ is additively thick in an additive group $G$ and $H \subseteq G$ witnesses
  that $T_2$ is not additively thick, then $(-H) + T_1$ is additively thick in $G$. -/]
theorem IsThickSet.inv_mul_of_union {T₁ T₂ : Set G} {H : Finset G}
    (hT : IsThickSet (T₁ ∪ T₂)) (hH : ∀ z : G, ∃ h ∈ H, h * z ∉ T₂) :
    IsThickSet ((H : Set G)⁻¹ * T₁) := by
  classical
  rw [isThickSet_iff] at hT ⊢
  intro K
  obtain ⟨y, hy⟩ := hT ((H ×ˢ K).image fun p ↦ p.1 * p.2)
  refine ⟨y, fun k hk ↦ ?_⟩
  obtain ⟨h, hhH, hnot⟩ := hH (k * y)
  have hmem : h * (k * y) ∈ T₁ ∪ T₂ := by
    rw [← mul_assoc]
    exact hy (h * k) (Finset.mem_image.mpr ⟨(h, k), Finset.mem_product.mpr ⟨hhH, hk⟩, rfl⟩)
  refine ⟨h⁻¹, by simpa only [Set.mem_inv, inv_inv, Finset.mem_coe] using hhH,
    h * (k * y), hmem.resolve_right hnot, inv_mul_cancel_left h (k * y)⟩

/-- Binary union partition regularity of `Set.IsPiecewiseSyndeticSet` in any group $G$. -/
@[to_additive
  /-- Binary union partition regularity of `Set.IsAddPiecewiseSyndeticSet` in any additive group
  $G$. -/]
theorem IsPiecewiseSyndeticSet.of_union {A B : Set G} (h : IsPiecewiseSyndeticSet (A ∪ B)) :
    IsPiecewiseSyndeticSet A ∨ IsPiecewiseSyndeticSet B := by
  classical
  by_cases hB : IsPiecewiseSyndeticSet B
  · exact Or.inr hB
  · left
    obtain ⟨F, hF⟩ := isPiecewiseSyndeticSet_iff_exists_finset_mul_isThickSet.mp h
    have hnot : ¬ IsThickSet ((F : Set G) * B) := fun hFB ↦
      hB (isPiecewiseSyndeticSet_iff_exists_finset_mul_isThickSet.mpr ⟨F, hFB⟩)
    rw [isThickSet_iff] at hnot
    push Not at hnot
    obtain ⟨H, hH⟩ := hnot
    rw [Set.mul_union] at hF
    refine isPiecewiseSyndeticSet_iff_exists_finset_mul_isThickSet.mpr
      ⟨((H.image Inv.inv) ×ˢ F).image fun p ↦ p.1 * p.2,
        (hF.inv_mul_of_union hH).mono fun x hx ↦ ?_⟩
    rcases hx with ⟨hinv, hhinv, _, ⟨f, hfF, a, haA, rfl⟩, rfl⟩
    have hhH : hinv⁻¹ ∈ H := by simpa only [Set.mem_inv, Finset.mem_coe] using hhinv
    exact ⟨hinv * f, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(hinv, f),
      Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨hinv⁻¹, hhH, inv_inv hinv⟩, hfF⟩, rfl⟩),
      a, haA, mul_assoc hinv f a⟩

/-- Finite-union partition regularity of `Set.IsPiecewiseSyndeticSet` in any group $G$. -/
@[to_additive
  /-- Finite-union partition regularity of `Set.IsAddPiecewiseSyndeticSet` in any additive group
  $G$. -/]
theorem IsPiecewiseSyndeticSet.biUnion_finset {ι : Type*} {s : Finset ι} {A : ι → Set G}
    (h : IsPiecewiseSyndeticSet (⋃ i ∈ s, A i)) : ∃ i ∈ s, IsPiecewiseSyndeticSet (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty] at h
    exact False.elim (not_isPiecewiseSyndeticSet_empty h)
  | insert a s _ ih =>
    have hunion : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union, exists_prop, exists_eq_or_imp]
    rw [hunion] at h
    rcases h.of_union with ha_ps | hs_ps
    · exact ⟨a, Finset.mem_insert_self a s, ha_ps⟩
    · obtain ⟨i, his, hi⟩ := ih hs_ps
      exact ⟨i, Finset.mem_insert_of_mem his, hi⟩

/-- Finite-coloring Ramsey theorem for `Set.IsPiecewiseSyndeticSet` in any group $G$. -/
@[to_additive exists_isAddPiecewiseSyndeticSet_preimage_of_finite
  /-- Finite-coloring Ramsey theorem for `Set.IsAddPiecewiseSyndeticSet` in any additive group
  $G$. -/]
theorem exists_isPiecewiseSyndeticSet_preimage_of_finite {κ : Type*} [Finite κ] (c : G → κ) :
    ∃ col : κ, IsPiecewiseSyndeticSet (c ⁻¹' {col}) := by
  have huniv : (⋃ col ∈ (Set.finite_univ : (Set.univ : Set κ).Finite).toFinset,
      c ⁻¹' {col}) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_univ, Set.mem_preimage,
      Set.mem_singleton_iff, exists_true_left, iff_true]
    exact ⟨c g, rfl⟩
  have hps : IsPiecewiseSyndeticSet
      (⋃ col ∈ (Set.finite_univ : (Set.univ : Set κ).Finite).toFinset, c ⁻¹' {col}) :=
    huniv ▸ isPiecewiseSyndeticSet_univ
  obtain ⟨col, _, hcol⟩ := hps.biUnion_finset
  exact ⟨col, hcol⟩

/-- **Bowen–Sabok Finite-Cover Thick-Syndetic Localization**: for any finite cover
$\bigcup_{i < n} C_i = G$ of a group $G$, there exist $k \ge 1$, finite index families
$Y_0, \dots, Y_{k-1} \subseteq \{0, \dots, n-1\}$, and a nonempty finite set $F \subseteq G$ such
that each union $\bigcup_{m \in Y_l} C_m$ is thick in $G$ and every $x \in G$ satisfies
$x \in F \cdot C_m$ for all $m \in Y_l$ for some $l < k$. -/
@[to_additive exists_addThick_addSyndetic_localization
  /-- **Additive Bowen–Sabok Finite-Cover Thick-Syndetic Localization**: for any finite cover
  $\bigcup_{i < n} C_i = G$ of an additive group $G$, there exist $k \ge 1$, finite index
  families $Y_0, \dots, Y_{k-1} \subseteq \{0, \dots, n-1\}$, and a nonempty finite set
  $F \subseteq G$ such that each union $\bigcup_{m \in Y_l} C_m$ is additively thick in $G$ and
  every $x \in G$ satisfies $x \in F + C_m$ for all $m \in Y_l$ for some $l < k$. -/]
theorem exists_thick_syndetic_localization {n : ℕ} (C : Fin n → Set G)
    (hcover : (⋃ i : Fin n, C i) = Set.univ) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (Y : Fin k → Finset (Fin n)) (F : Finset G),
      F.Nonempty ∧
      (∀ l : Fin k, IsThickSet (⋃ m ∈ Y l, C m)) ∧
      (∀ x : G, ∃ l : Fin k, ∀ m ∈ Y l, x ∈ (F : Set G) * C m) := by
  classical
  let bad : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun W ↦ ¬ IsThickSet (⋃ m ∈ W, C m)
  have hbad_witness : ∀ W : Finset (Fin n),
      ∃ K_W : Finset G, ¬ IsThickSet (⋃ m ∈ W, C m) →
        ∀ s : G, ∃ t ∈ K_W, t * s ∉ ⋃ m ∈ W, C m := by
    intro W
    by_cases hW : IsThickSet (⋃ m ∈ W, C m)
    · exact ⟨∅, fun h ↦ False.elim (h hW)⟩
    · have hnot := hW
      rw [isThickSet_iff] at hnot; push Not at hnot
      obtain ⟨K_W, hK_W⟩ := hnot
      exact ⟨K_W, fun _ ↦ hK_W⟩
  choose K_fun hK_fun using hbad_witness
  let K : Finset G := insert 1 (bad.biUnion K_fun)
  let F : Finset G := K.image Inv.inv
  have hFne : F.Nonempty := ⟨(1 : G)⁻¹, Finset.mem_image.mpr ⟨1, Finset.mem_insert_self 1 _, rfl⟩⟩
  let Yx : G → Finset (Fin n) := fun x ↦ Finset.univ.filter fun m ↦ ∃ t ∈ K, t * x ∈ C m
  have hYx_thick : ∀ x : G, IsThickSet (⋃ m ∈ Yx x, C m) := by
    intro x; by_contra hnot
    obtain ⟨t, htK_W, ht_not⟩ := hK_fun (Yx x) hnot x
    have htK : t ∈ K := Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨Yx x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, htK_W⟩)
    obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp (hcover ▸ Set.mem_univ (t * x))
    exact ht_not (Set.mem_iUnion₂.mpr
      ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, t, htK, hm₀⟩, hm₀⟩)
  let good : Finset (Finset (Fin n)) := Finset.univ.filter fun W ↦ IsThickSet (⋃ m ∈ W, C m)
  have hgood_ne : good.Nonempty := ⟨Yx 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYx_thick 1⟩⟩
  let e : good ≃ Fin good.card := good.equivFin
  let Y : Fin good.card → Finset (Fin n) := fun l ↦ (e.symm l).val
  refine ⟨good.card, Nat.succ_le_of_lt (Finset.card_pos.mpr hgood_ne), Y, F, hFne,
    fun l ↦ (Finset.mem_filter.mp (e.symm l).property).2, fun x ↦ ?_⟩
  refine ⟨e ⟨Yx x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYx_thick x⟩⟩, fun m hm ↦ ?_⟩
  have hm' : m ∈ Yx x := by simpa [Y] using hm
  obtain ⟨t, htK, htx⟩ := (Finset.mem_filter.mp hm').2
  exact ⟨t⁻¹, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, htK, rfl⟩),
    t * x, htx, inv_mul_cancel_left t x⟩

section InfiniteGroup

variable [Infinite G]

/-- Removing any finite subset from a thick subset of an infinite group leaves a thick subset. -/
@[to_additive
  /-- Removing any finite subset from an additively thick subset of an infinite additive group
  leaves an additively thick subset. -/]
theorem IsThickSet.sdiff_finset {A : Set G} (hA : IsThickSet A) (F : Finset G) :
    IsThickSet (A \ (F : Set G)) := by
  classical
  rw [isThickSet_iff] at hA ⊢
  intro H
  let B₀ : Finset G := (H ×ˢ F).image fun p ↦ p.1⁻¹ * p.2
  let B₁ : Finset G := (B₀ ×ˢ B₀).image fun p ↦ p.1 * p.2⁻¹
  obtain ⟨g, hg⟩ := _root_.Infinite.exists_notMem_finset B₁
  obtain ⟨y, hy⟩ := hA (H ∪ H.image (· * g))
  by_cases hyF : ∀ h ∈ H, h * y ∉ (F : Set G)
  · exact ⟨y, fun h hhH ↦ ⟨hy h (Finset.mem_union_left _ hhH), hyF h hhH⟩⟩
  · push Not at hyF
    obtain ⟨h₁, hh₁, hf₁⟩ := hyF
    have hyB₀ : y ∈ B₀ := Finset.mem_image.mpr
      ⟨(h₁, h₁ * y), Finset.mem_product.mpr ⟨hh₁, Finset.mem_coe.mp hf₁⟩, inv_mul_cancel_left h₁ y⟩
    refine ⟨g * y, fun h hhH ↦ ⟨?_, fun hmem ↦ ?_⟩⟩
    · rw [← mul_assoc]
      exact hy (h * g) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨h, hhH, rfl⟩))
    · have hgyB₀ : g * y ∈ B₀ := Finset.mem_image.mpr
        ⟨(h, h * (g * y)), Finset.mem_product.mpr ⟨hhH, Finset.mem_coe.mp hmem⟩,
          inv_mul_cancel_left h (g * y)⟩
      exact hg (Finset.mem_image.mpr
        ⟨(g * y, y), Finset.mem_product.mpr ⟨hgyB₀, hyB₀⟩, mul_inv_cancel_right g y⟩)

/-- Removing any finite set from a thick subset of an infinite group leaves a thick subset. -/
@[to_additive
  /-- Removing any finite set from an additively thick subset of an infinite additive group leaves
  an additively thick subset. -/]
theorem IsThickSet.diff_finite {A B : Set G} (hA : IsThickSet A) (hB : B.Finite) :
    IsThickSet (A \ B) := by
  simpa only [hB.coe_toFinset] using hA.sdiff_finset hB.toFinset

/-- Every thick subset of an infinite group is infinite. -/
@[to_additive
  /-- Every additively thick subset of an infinite additive group is infinite. -/]
theorem IsThickSet.infinite {A : Set G} (hA : IsThickSet A) : A.Infinite := fun hfin ↦
  not_isThickSet_empty (by simpa only [Set.sdiff_self] using hA.diff_finite hfin)

/-- Removing any finite set from a piecewise syndetic subset of an infinite group leaves a
piecewise syndetic subset. -/
@[to_additive
  /-- Removing any finite set from an additively piecewise syndetic subset of an infinite additive
  group leaves an additively piecewise syndetic subset. -/]
theorem IsPiecewiseSyndeticSet.diff_finite {A B : Set G} (hA : IsPiecewiseSyndeticSet A)
    (hB : B.Finite) : IsPiecewiseSyndeticSet (A \ B) := by
  obtain ⟨F, hF⟩ := isPiecewiseSyndeticSet_iff_exists_finset_mul_isThickSet.mp hA
  have hFB : ((F : Set G) * B).Finite := by
    have h_eq : (F : Set G) * B = ⋃ f ∈ F, (f * ·) '' B := by
      ext x
      simp only [Set.mem_mul, Finset.mem_coe, Set.mem_iUnion, Set.mem_image, exists_prop]
    exact h_eq ▸ F.finite_toSet.biUnion fun f _ ↦ hB.image (f * ·)
  refine isPiecewiseSyndeticSet_iff_exists_finset_mul_isThickSet.mpr
    ⟨F, (hF.diff_finite hFB).mono ?_⟩
  rintro x ⟨⟨f, hfF, a, haA, rfl⟩, hxFB⟩
  exact ⟨f, hfF, a, ⟨haA, fun haB ↦ hxFB ⟨f, hfF, a, haB, rfl⟩⟩, rfl⟩

/-- Removing any finite subset from a piecewise syndetic subset of an infinite group leaves a
piecewise syndetic subset. -/
@[to_additive
  /-- Removing any finite subset from an additively piecewise syndetic subset of an infinite
  additive group leaves an additively piecewise syndetic subset. -/]
theorem IsPiecewiseSyndeticSet.sdiff_finset {A : Set G} (hA : IsPiecewiseSyndeticSet A)
    (F : Finset G) : IsPiecewiseSyndeticSet (A \ (F : Set G)) :=
  hA.diff_finite F.finite_toSet

/-- Every piecewise syndetic subset of an infinite group is infinite. -/
@[to_additive
  /-- Every additively piecewise syndetic subset of an infinite additive group is infinite. -/]
theorem IsPiecewiseSyndeticSet.infinite {A : Set G} (hA : IsPiecewiseSyndeticSet A) :
    A.Infinite := fun hfin ↦
  not_isPiecewiseSyndeticSet_empty (by simpa only [Set.sdiff_self] using hA.diff_finite hfin)

/-- No finite subset of an infinite group is piecewise syndetic. -/
@[to_additive not_isAddPiecewiseSyndeticSet_of_finite
  /-- No finite subset of an infinite additive group is additively piecewise syndetic. -/]
theorem not_isPiecewiseSyndeticSet_of_finite {A : Set G} (hA : A.Finite) :
    ¬ IsPiecewiseSyndeticSet A :=
  fun hps ↦ hps.infinite hA

end InfiniteGroup

end PartitionRegularityAndCofiniteStability

/-! ### 3. $\mathrm{IP}_r$ Bridges and Thick-to-$\mathrm{IP}_r$ Theorems -/

section IPSubsets

section CommMonoid

variable {M : Type*} [CommMonoid M]

/-- Finite-product characterization of `Set.IsMulIPrSet` in a commutative monoid $M$:
$A$ is a multiplicative $\mathrm{IP}_r$-set iff some $s : \mathrm{Fin}\, r \to M$ has all nonempty
subproducts $\prod_{i \in \alpha} s_i$ in $A$. -/
@[to_additive isIPrSet_iff_exists_finsetSum
  /-- Finite-sum characterization of `Set.IsIPrSet` in an additive commutative monoid $M$:
  $A$ is an additive $\mathrm{IP}_r$-set iff some $s : \mathrm{Fin}\, r \to M$ has all nonempty
  subsums $\sum_{i \in \alpha} s_i$ in $A$. -/]
theorem isMulIPrSet_iff_exists_finsetProd {r : ℕ} {A : Set M} :
    IsMulIPrSet r A ↔
      ∃ s : Fin r → M, ∀ α : Finset (Fin r), α.Nonempty → (∏ i ∈ α, s i) ∈ A := by
  rw [isMulIPrSet_iff]
  refine ⟨fun ⟨s, hs⟩ ↦
      ⟨s, fun α hα ↦ hs _ (Hindman.fpFin_iff_exists_finsetProd.mpr ⟨α, hα, rfl⟩)⟩,
    fun ⟨s, hs⟩ ↦ ⟨s, fun _ hm ↦ ?_⟩⟩
  obtain ⟨α, hα, rfl⟩ := Hindman.fpFin_iff_exists_finsetProd.mp hm
  exact hs α hα

end CommMonoid

section Semigroup

variable {S : Type*} [Semigroup S]

/-- For $1 \le r$, `Set.univ` is a multiplicative $\mathrm{IP}_r^*$-set in any semigroup $S$. -/
@[to_additive isIPrStar_univ_of_one_le
  /-- For $1 \le r$, `Set.univ` is an $\mathrm{IP}_r^*$-set in any additive semigroup $S$. -/]
theorem isMulIPrStar_univ_of_one_le {r : ℕ} (hr : 1 ≤ r) :
    IsMulIPrStar r (Set.univ : Set S) := by
  intro B hB
  obtain ⟨x, hx⟩ := isMulIPrSet_iff.mp hB
  exact ⟨x ⟨0, hr⟩, Set.mem_univ _, hx _ (Hindman.FPFin.singleton x ⟨0, hr⟩)⟩

end Semigroup

section Monoid

variable {M : Type*} [Monoid M]

/-- Every thick subset $A \subseteq M$ of a monoid is a multiplicative $\mathrm{IP}_r$-set for
every $r \in \mathbb{N}$. -/
@[to_additive IsAddThickSet.isIPrSet
  /-- Every additively thick subset $A \subseteq M$ of an additive monoid is an
  $\mathrm{IP}_r$-set for every $r \in \mathbb{N}$. -/]
theorem IsThickSet.isMulIPrSet {A : Set M} (hA : IsThickSet A) (r : ℕ) : IsMulIPrSet r A := by
  classical
  induction r with
  | zero =>
    exact isMulIPrSet_iff.mpr ⟨Fin.elim0, fun s hs ↦ False.elim (Hindman.not_fpFin_zero _ _ hs)⟩
  | succ r ih =>
    obtain ⟨x, hx⟩ := isMulIPrSet_iff.mp ih
    let F : Finset M := insert 1 (Hindman.finite_setOf_fpFin x).toFinset
    obtain ⟨a, ha⟩ := isThickSet_iff.mp hA F
    refine isMulIPrSet_iff.mpr ⟨Fin.snoc (α := fun _ ↦ M) x a, fun m hm ↦ ?_⟩
    rcases Hindman.fpFin_snoc_iff.mp hm with rfl | hxm | ⟨s, hxs, rfl⟩
    · simpa only [one_mul] using ha 1 (Finset.mem_insert_self 1 _)
    · exact hx m hxm
    · exact ha s (Finset.mem_insert_of_mem
        ((Hindman.finite_setOf_fpFin x).mem_toFinset.mpr hxs))

end Monoid

section SemifieldBridge

/-- **Multiplicative-Thick to Additive-$\mathrm{IP}_r$ Bridge**: if $M \subseteq K^\times$ is
multiplicatively thick in the unit group of a characteristic-zero semifield $K$, then the
canonical inclusion of $M$ into $K$ is an additive $\mathrm{IP}_r$-set in $(K, +)$ for every
$r \in \mathbb{N}$. -/
theorem IsThickSet.isIPrSet_units_coe {K : Type*} [Semifield K] [CharZero K]
    {M : Set Kˣ} (hM : IsThickSet M) (r : ℕ) : IsIPrSet r (((↑) : Kˣ → K) '' M) := by
  classical
  have hsum_ne : ∀ α : Finset (Fin r), α.Nonempty → (∑ i ∈ α, (2 : K) ^ (i : ℕ)) ≠ 0 := by
    intro α ⟨i₀, hi₀⟩
    have hnat : (∑ i ∈ α, 2 ^ (i : ℕ)) ≠ 0 := by
      have hsplit := Finset.add_sum_erase α (fun i : Fin r ↦ 2 ^ (i : ℕ)) hi₀
      have hpos : 0 < 2 ^ (i₀ : ℕ) := Nat.two_pow_pos i₀
      omega
    have hcast : (∑ i ∈ α, (2 : K) ^ (i : ℕ)) = ((∑ i ∈ α, 2 ^ (i : ℕ) : ℕ) : K) := by
      push_cast; rfl
    exact hcast ▸ Nat.cast_ne_zero.mpr hnat
  let F : Finset Kˣ := (Finset.univ.filter (Finset.Nonempty (α := Fin r))).image fun α ↦
    if hα : α.Nonempty then Units.mk0 (∑ i ∈ α, (2 : K) ^ (i : ℕ)) (hsum_ne α hα) else 1
  obtain ⟨x, hx⟩ := isThickSet_iff.mp hM F
  refine isIPrSet_iff_exists_finsetSum.mpr ⟨fun i ↦ (2 : K) ^ (i : ℕ) * (x : K), fun α hα ↦ ?_⟩
  let u : Kˣ := Units.mk0 (∑ i ∈ α, (2 : K) ^ (i : ℕ)) (hsum_ne α hα)
  have huF : u ∈ F := by
    refine Finset.mem_image.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩, ?_⟩
    simp only [u]; split_ifs; rfl
  exact ⟨u * x, hx u huF, by rw [Units.val_mul, Units.val_mk0, Finset.sum_mul]⟩

end SemifieldBridge

end IPSubsets

/-! ### 4. Concrete Separation Witnesses on `ℤ` -/

section NonVacuityExamples

private lemma finset_int_upper_bound (H : Finset ℤ) : ∃ M : ℤ, ∀ t ∈ H, t ≤ M := by
  induction H using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons a s _ ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max a M, fun t ht ↦ ?_⟩
    rcases Finset.mem_cons.mp ht with rfl | hts
    · exact le_max_left _ _
    · exact le_trans (hM t hts) (le_max_right _ _)

/-- In $\mathbb{Z}$, the set $\{n \in \mathbb{Z} \mid 0 \le n \land \mathrm{Even}\, n\}$ is
additively piecewise syndetic. -/
theorem isAddPiecewiseSyndeticSet_nonneg_even_int :
    IsAddPiecewiseSyndeticSet {n : ℤ | 0 ≤ n ∧ Even n} := by
  refine isAddPiecewiseSyndeticSet_iff.mpr
    ⟨{0, 1}, ⟨0, by simp⟩, isAddThickSet_iff.mpr fun H ↦ ?_⟩
  obtain ⟨M, hM⟩ := finset_int_upper_bound (H.map (Equiv.neg ℤ).toEmbedding)
  refine ⟨M, fun t htH ↦ ?_⟩
  have hle : -t ≤ M := hM (-t) (Finset.mem_map.mpr ⟨t, htH, rfl⟩)
  have hnonneg : 0 ≤ t + M := by omega
  rcases Int.emod_two_eq_zero_or_one (t + M) with h0 | h1
  · exact Set.mem_iUnion₂.mpr ⟨0, by simp,
      mem_leftAddPreimageSet_iff.mpr ⟨by omega, ⟨(t + M) / 2, by omega⟩⟩⟩
  · exact Set.mem_iUnion₂.mpr ⟨1, by simp,
      mem_leftAddPreimageSet_iff.mpr ⟨by omega, ⟨(t + M + 1) / 2, by omega⟩⟩⟩

/-- In $\mathbb{Z}$, the set $\{n \in \mathbb{Z} \mid 0 \le n \land \mathrm{Even}\, n\}$ is not
additively syndetic. -/
theorem not_isAddSyndeticSet_nonneg_even_int :
    ¬ IsAddSyndeticSet {n : ℤ | 0 ≤ n ∧ Even n} := by
  intro h
  obtain ⟨F, hF⟩ := isAddSyndeticSet_iff.mp h
  obtain ⟨M, hM⟩ := finset_int_upper_bound F
  obtain ⟨t, htF, htmem⟩ := hF (-M - 1)
  have hle : t ≤ M := hM t htF
  have hnonneg : 0 ≤ t + (-M - 1) := htmem.1
  omega

/-- In $\mathbb{Z}$, the set $\{n \in \mathbb{Z} \mid 0 \le n \land \mathrm{Even}\, n\}$ is not
additively thick. -/
theorem not_isAddThickSet_nonneg_even_int :
    ¬ IsAddThickSet {n : ℤ | 0 ≤ n ∧ Even n} := by
  intro h
  obtain ⟨s, hs⟩ := isAddThickSet_iff.mp h {0, 1}
  obtain ⟨_, k₀, hk₀⟩ := hs 0 (by simp)
  obtain ⟨_, k₁, hk₁⟩ := hs 1 (by simp)
  omega

/-- Strict separation witness: on $\mathbb{Z}$, $\{n \in \mathbb{Z} \mid 0 \le n \land
\mathrm{Even}\, n\}$ is additively piecewise syndetic while being neither additively syndetic nor
additively thick. -/
theorem exists_isAddPiecewiseSyndeticSet_not_isAddSyndeticSet_not_isAddThickSet :
    ∃ A : Set ℤ, IsAddPiecewiseSyndeticSet A ∧ ¬ IsAddSyndeticSet A ∧ ¬ IsAddThickSet A :=
  ⟨{n : ℤ | 0 ≤ n ∧ Even n}, isAddPiecewiseSyndeticSet_nonneg_even_int,
    not_isAddSyndeticSet_nonneg_even_int, not_isAddThickSet_nonneg_even_int⟩

end NonVacuityExamples

end Set
