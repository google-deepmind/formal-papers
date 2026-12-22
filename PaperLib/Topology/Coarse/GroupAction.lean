module

public import PaperLib.Topology.Coarse.Basic
public import PaperLib.Topology.Coarse.BoundedGeometry
public import PaperLib.Topology.Coarse.Maps
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Group-Action Coarse Spaces and Protasov's Permutation Representation

This module develops coarse structures induced by group actions (`CoarseSpace.ofMulAction`) and
permutation subgroups (`CoarseSpace.ofPermSubgroup`), together with the compatible permutation group
(`CoarseSpace.compatiblePerm`) and Protasov's representation theorem characterizing uniformly
locally finite coarse spaces as coarse spaces induced by subgroups of permutations.

We establish:
1. **Group-action and permutation-subgroup coarse structures**: `CoarseSpace.ofMulAction`,
   `CoarseSpace.ofPermSubgroup`, monotonicity (`CoarseSpace.ofPermSubgroup_mono`), discrete
   triviality (`CoarseSpace.ofPermSubgroup_bot`), coarse connectivity via pretransitivity
   (`CoarseSpace.isConnected_ofMulAction_iff`, `CoarseSpace.isConnected_ofPermSubgroup_iff`),
   uniform local finiteness (`CoarseSpace.hasCapacityLE_of_subset_smul`,
   `CoarseSpace.isUniformlyLocallyFinite_ofMulAction`,
   `CoarseSpace.isUniformlyLocallyFinite_ofPermSubgroup`), strict separation from the indiscrete
   coarse structure on infinite sets (`CoarseSpace.ofPermSubgroup_top_lt_top_of_infinite`), and
   bornologous / coarse-equivalence invariance under normalizers
   (`CoarseSpace.isBornologous_of_conj_mem_ofPermSubgroup`,
   `CoarseSpace.isCoarseEquiv_of_conj_mem_ofPermSubgroup`).
2. **Compatible permutations and Protasov's representation theorem**: the subgroup
   `CoarseSpace.compatiblePerm` of permutations coarsely close to the identity, the comparison
   `CoarseSpace.ofPermSubgroup_compatiblePerm_le`, transitivity on coarsely connected spaces
   (`CoarseSpace.isPretransitive_compatiblePerm`,
   `CoarseSpace.isPretransitive_compatiblePerm_iff`), and Protasov's representation theorem
   (`CoarseSpace.eq_ofPermSubgroup_compatiblePerm`,
   `CoarseSpace.isUniformlyLocallyFinite_iff_exists_permSubgroup`), proved via finite-subgraph
   greedy `(2 * m)`-edge coloring and Tychonoff compactness.
3. **Concrete integer witnesses**: recovery of the metric coarse structure on `ℤ` from the cyclic
   translation subgroup (`CoarseSpace.ofPermSubgroup_zpowers_add_one`), compatibility of unit
   translation, and strict separation of the even-translation subgroup.

## Main declarations

- `CoarseSpace.ofMulAction`, `CoarseSpace.isControlled_ofMulAction_iff`,
  `CoarseSpace.ofPermSubgroup`, `CoarseSpace.ofPermSubgroup_eq_ofMulAction`,
  `CoarseSpace.isControlled_ofPermSubgroup_iff`,
  `CoarseSpace.isControlled_ofPermSubgroup_iff_subset`, `CoarseSpace.ofPermSubgroup_mono`,
  `CoarseSpace.ofPermSubgroup_bot`.
- `CoarseSpace.isConnected_ofMulAction_iff`, `CoarseSpace.isConnected_ofPermSubgroup_iff`,
  `CoarseSpace.isConnected_ofPermSubgroup_top`, `CoarseSpace.hasCapacityLE_of_subset_smul`,
  `CoarseSpace.isUniformlyLocallyFinite_ofMulAction`,
  `CoarseSpace.isUniformlyLocallyFinite_ofPermSubgroup`,
  `CoarseSpace.ofPermSubgroup_top_lt_top_of_infinite`,
  `CoarseSpace.isBornologous_of_conj_mem_ofPermSubgroup`,
  `CoarseSpace.isCoarseEquiv_of_conj_mem_ofPermSubgroup`.
- `CoarseSpace.compatiblePerm`, `CoarseSpace.mem_compatiblePerm_iff`,
  `CoarseSpace.mem_compatiblePerm_iff_isCoarselyClose`, `CoarseSpace.compatiblePerm_anti`,
  `CoarseSpace.le_compatiblePerm_ofPermSubgroup`, `CoarseSpace.ofPermSubgroup_compatiblePerm_le`,
  `CoarseSpace.swap_mem_compatiblePerm`, `CoarseSpace.isPretransitive_compatiblePerm`,
  `CoarseSpace.isPretransitive_compatiblePerm_iff`,
  `CoarseSpace.eq_ofPermSubgroup_compatiblePerm`,
  `CoarseSpace.isUniformlyLocallyFinite_iff_exists_permSubgroup`.
- `CoarseSpace.ofPermSubgroup_zpowers_add_one`, `CoarseSpace.addRight_one_mem_compatiblePerm_int`,
  `CoarseSpace.not_isConnected_ofPermSubgroup_zpowers_add_two`,
  `CoarseSpace.ofPermSubgroup_zpowers_add_two_lt_add_one`.

## References

* I. V. Protasov, *On asymorphisms of finitary coarse spaces*, arXiv:2110.01375 (2021) (source
  licensed under CC0 1.0).
-/

public section

open Set Filter
open scoped SetRel

namespace CoarseSpace

section GroupActionCoarseSpace

/-- The **group-action coarse structure** on `X` induced by a left action of a group `G`, whose
controlled sets are the binary relations covered by finitely many action graphs `{(x, g • x)}`
for `g ∈ F` with `F : Finset G`. -/
@[instance_reducible] def ofMulAction (G : Type*) (X : Type*) [Group G] [MulAction G X] :
    CoarseSpace X :=
  ofIsControlled {E : SetRel X X | ∃ F : Finset G, ∀ p ∈ E, ∃ g ∈ F, g • p.1 = p.2}
    ⟨{1}, fun p hp ↦ ⟨1, Finset.mem_singleton_self 1, by
      rw [one_smul]; exact SetRel.mem_id.mp hp⟩⟩
    (fun _ _ ⟨F, hF⟩ hFE ↦ ⟨F, fun p hp ↦ hF p (hFE hp)⟩)
    (fun _ _ ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩ ↦ by
      classical
      refine ⟨F₁ ∪ F₂, fun p hp ↦ hp.elim (fun hp₁ ↦ ?_) (fun hp₂ ↦ ?_)⟩
      · obtain ⟨g, hg, hgx⟩ := hF₁ p hp₁
        exact ⟨g, Finset.mem_union_left F₂ hg, hgx⟩
      · obtain ⟨g, hg, hgx⟩ := hF₂ p hp₂
        exact ⟨g, Finset.mem_union_right F₁ hg, hgx⟩)
    (fun _ ⟨F, hF⟩ ↦ by
      classical
      refine ⟨F.image (·⁻¹), fun ⟨x, y⟩ hxy ↦ ?_⟩
      obtain ⟨g, hg, hgy⟩ := hF (y, x) hxy
      refine ⟨g⁻¹, Finset.mem_image_of_mem _ hg, ?_⟩
      dsimp only at hgy ⊢
      rw [← hgy, inv_smul_smul])
    (fun _ _ ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩ ↦ by
      classical
      let mulSwap : G × G → G := fun q ↦ q.2 * q.1
      refine ⟨(F₁ ×ˢ F₂).image mulSwap, fun ⟨x, z⟩ ⟨y, hxy, hyz⟩ ↦ ?_⟩
      obtain ⟨g₁, hg₁, hgx⟩ := hF₁ (x, y) hxy
      obtain ⟨g₂, hg₂, hgy⟩ := hF₂ (y, z) hyz
      refine ⟨mulSwap (g₁, g₂),
        Finset.mem_image_of_mem mulSwap (Finset.mem_product.mpr ⟨hg₁, hg₂⟩), ?_⟩
      dsimp only [mulSwap] at hgx hgy ⊢
      rw [mul_smul, hgx, hgy])

@[simp, grind norm] theorem isControlled_ofMulAction_iff
    {G : Type*} {X : Type*} [Group G] [MulAction G X] {E : SetRel X X} :
    @IsControlled X (ofMulAction G X) E ↔
      ∃ F : Finset G, ∀ p ∈ E, ∃ g ∈ F, g • p.1 = p.2 := Iff.rfl

/-- The **permutation-subgroup coarse structure** on `X` induced by a subgroup
`G ≤ Equiv.Perm X`, whose controlled sets are the binary relations covered by finitely many
permutations in `G`. -/
@[instance_reducible] def ofPermSubgroup {X : Type*} (G : Subgroup (Equiv.Perm X)) :
    CoarseSpace X :=
  ofIsControlled {E : SetRel X X | ∃ F : Finset G, ∀ p ∈ E, ∃ g ∈ F, (g : Equiv.Perm X) p.1 = p.2}
    ⟨{1}, fun p hp ↦ ⟨1, Finset.mem_singleton_self 1, by
      rw [Subgroup.coe_one, Equiv.Perm.coe_one, id_eq]; exact SetRel.mem_id.mp hp⟩⟩
    (fun _ _ ⟨F, hF⟩ hFE ↦ ⟨F, fun p hp ↦ hF p (hFE hp)⟩)
    (fun _ _ ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩ ↦ by
      classical
      refine ⟨F₁ ∪ F₂, fun p hp ↦ hp.elim (fun hp₁ ↦ ?_) (fun hp₂ ↦ ?_)⟩
      · obtain ⟨g, hg, hgx⟩ := hF₁ p hp₁
        exact ⟨g, Finset.mem_union_left F₂ hg, hgx⟩
      · obtain ⟨g, hg, hgx⟩ := hF₂ p hp₂
        exact ⟨g, Finset.mem_union_right F₁ hg, hgx⟩)
    (fun _ ⟨F, hF⟩ ↦ by
      classical
      refine ⟨F.image (·⁻¹), fun ⟨x, y⟩ hxy ↦ ?_⟩
      obtain ⟨g, hg, hgy⟩ := hF (y, x) hxy
      refine ⟨g⁻¹, Finset.mem_image_of_mem _ hg, ?_⟩
      dsimp only at hgy ⊢
      rw [Subgroup.coe_inv, ← hgy]
      exact Equiv.symm_apply_apply (g : Equiv.Perm X) y)
    (fun _ _ ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩ ↦ by
      classical
      let mulSwap : G × G → G := fun q ↦ q.2 * q.1
      refine ⟨(F₁ ×ˢ F₂).image mulSwap, fun ⟨x, z⟩ ⟨y, hxy, hyz⟩ ↦ ?_⟩
      obtain ⟨g₁, hg₁, hgx⟩ := hF₁ (x, y) hxy
      obtain ⟨g₂, hg₂, hgy⟩ := hF₂ (y, z) hyz
      refine ⟨mulSwap (g₁, g₂),
        Finset.mem_image_of_mem mulSwap (Finset.mem_product.mpr ⟨hg₁, hg₂⟩), ?_⟩
      dsimp only [mulSwap] at hgx hgy ⊢
      rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hgx, hgy])

@[grind norm] theorem isControlled_ofPermSubgroup_iff
    {X : Type*} {G : Subgroup (Equiv.Perm X)} {E : SetRel X X} :
    @IsControlled X (ofPermSubgroup G) E ↔
      ∃ F : Finset G, ∀ p ∈ E, ∃ g ∈ F, (g : Equiv.Perm X) p.1 = p.2 := Iff.rfl

/-- Equality of `ofPermSubgroup G` with the group-action coarse structure `ofMulAction G X`. -/
theorem ofPermSubgroup_eq_ofMulAction {X : Type*} (G : Subgroup (Equiv.Perm X)) :
    ofPermSubgroup G = ofMulAction G X := by
  ext E; simp

/-- Characterization of controlled relations in `ofPermSubgroup G` via finite subsets of
`Equiv.Perm X` contained in `G`. -/
theorem isControlled_ofPermSubgroup_iff_subset
    {X : Type*} {G : Subgroup (Equiv.Perm X)} {E : SetRel X X} :
    @IsControlled X (ofPermSubgroup G) E ↔
      ∃ F : Finset (Equiv.Perm X), (F : Set (Equiv.Perm X)) ⊆ G ∧
        ∀ p ∈ E, ∃ g ∈ F, g p.1 = p.2 := by
  classical
  rw [isControlled_ofPermSubgroup_iff]
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨F.image Subtype.val, ?_, ?_⟩, fun ⟨F, hFG, hF⟩ ↦ ?_⟩
  · intro _ hmem
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hmem
    exact g.property
  · intro p hp
    obtain ⟨g, hg, hgp⟩ := hF p hp
    exact ⟨g.val, Finset.mem_image_of_mem _ hg, hgp⟩
  · refine ⟨F.attach.image fun g ↦ ⟨g.val, hFG g.property⟩, fun p hp ↦ ?_⟩
    obtain ⟨g, hg, hgp⟩ := hF p hp
    exact ⟨⟨g, hFG hg⟩, Finset.mem_image_of_mem _ (Finset.mem_attach F ⟨g, hg⟩), hgp⟩

/-- Monotonicity of `CoarseSpace.ofPermSubgroup`: larger permutation subgroups induce coarser
structures. -/
@[gcongr] theorem ofPermSubgroup_mono {X : Type*} {G₁ G₂ : Subgroup (Equiv.Perm X)}
    (h : G₁ ≤ G₂) : ofPermSubgroup G₁ ≤ ofPermSubgroup G₂ := by
  classical
  intro E hE
  obtain ⟨F, hF⟩ := isControlled_ofPermSubgroup_iff.mp hE
  refine isControlled_ofPermSubgroup_iff.mpr ⟨F.image (Subgroup.inclusion h), fun p hp ↦ ?_⟩
  obtain ⟨g, hg, hgp⟩ := hF p hp
  exact ⟨Subgroup.inclusion h g, Finset.mem_image_of_mem _ hg, hgp⟩

/-- The trivial permutation subgroup induces the discrete coarse structure `⊥`. -/
@[simp] theorem ofPermSubgroup_bot (X : Type*) :
    ofPermSubgroup (⊥ : Subgroup (Equiv.Perm X)) = ⊥ := by
  ext E
  rw [isControlled_ofPermSubgroup_iff, isControlled_bot_iff]
  refine ⟨fun ⟨F, hF⟩ p hp ↦ ?_, fun hE ↦ ⟨{1}, fun p hp ↦ ⟨1, Finset.mem_singleton_self 1, ?_⟩⟩⟩
  · obtain ⟨g, _, hgp⟩ := hF p hp
    have hg1 : (g : Equiv.Perm X) = 1 := Subgroup.mem_bot.mp g.property
    rw [SetRel.mem_id, ← hgp, hg1, Equiv.Perm.coe_one, id_eq]
  · exact SetRel.mem_id.mp (hE hp)

/-- A group-action coarse structure `ofMulAction G X` is coarsely connected if and only if `G` acts
pretransitively on `X`. -/
theorem isConnected_ofMulAction_iff (G : Type*) (X : Type*) [Group G] [MulAction G X] :
    @IsConnected X (ofMulAction G X) ↔ MulAction.IsPretransitive G X := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ @IsConnected.mk X (ofMulAction G X) fun x y ↦ ?_⟩
  · obtain ⟨F, hF⟩ := isControlled_ofMulAction_iff.mp (h.isControlled_pair x y)
    obtain ⟨g, _, hgx⟩ := hF (x, y) (mem_singleton (x, y))
    exact ⟨g, hgx⟩
  · obtain ⟨g, hgx⟩ := MulAction.exists_smul_eq G x y
    exact isControlled_ofMulAction_iff.mpr ⟨{g}, fun p hp ↦ by
      rw [mem_singleton_iff.mp hp]; exact ⟨g, Finset.mem_singleton_self g, hgx⟩⟩

/-- A permutation-subgroup coarse structure `ofPermSubgroup G` is coarsely connected if and only if
`G` acts pretransitively on `X`. -/
theorem isConnected_ofPermSubgroup_iff {X : Type*} (G : Subgroup (Equiv.Perm X)) :
    @IsConnected X (ofPermSubgroup G) ↔ MulAction.IsPretransitive G X :=
  ofPermSubgroup_eq_ofMulAction G ▸ isConnected_ofMulAction_iff G X

/-- The full permutation group `⊤ : Subgroup (Equiv.Perm X)` induces a coarsely connected coarse
structure. -/
theorem isConnected_ofPermSubgroup_top (X : Type*) :
    @IsConnected X (ofPermSubgroup (⊤ : Subgroup (Equiv.Perm X))) := by
  classical
  refine (isConnected_ofPermSubgroup_iff (⊤ : Subgroup (Equiv.Perm X))).mpr ⟨fun x y ↦ ?_⟩
  exact ⟨⟨Equiv.swap x y, trivial⟩, Equiv.swap_apply_left x y⟩

/-- Any relation covered by the action graphs of a finite set `F : Finset G` has slice capacity at
most `F.card` on every subset `S ⊆ X`. -/
theorem hasCapacityLE_of_subset_smul {G : Type*} {X : Type*} [Group G] [MulAction G X]
    (F : Finset G) {E : SetRel X X} (hE : ∀ p ∈ E, ∃ g ∈ F, g • p.1 = p.2) (S : Set X) :
    HasCapacityLE E F.card S := by
  intro x
  have hsub : S ∩ E.image {x} ⊆ (fun g : G ↦ g • x) '' (F : Set G) := by
    rintro y ⟨-, z, hz, hzy⟩
    rw [mem_singleton_iff.mp hz] at hzy
    obtain ⟨g, hg, hgx⟩ := hE (x, y) hzy
    exact ⟨g, Finset.mem_coe.mpr hg, hgx⟩
  exact (encard_le_encard hsub).trans
    ((encard_image_le (fun g : G ↦ g • x) (F : Set G)).trans
      (encard_coe_eq_coe_finsetCard F).le)

/-- Every group-action coarse structure `ofMulAction G X` is uniformly locally finite. -/
theorem isUniformlyLocallyFinite_ofMulAction (G : Type*) (X : Type*) [Group G] [MulAction G X] :
    @IsUniformlyLocallyFinite X (ofMulAction G X) := by
  rw [@isUniformlyLocallyFinite_iff X (ofMulAction G X)]
  intro E hE
  obtain ⟨F, hF⟩ := isControlled_ofMulAction_iff.mp hE
  exact ⟨F.card, hasCapacityLE_of_subset_smul F hF Set.univ⟩

/-- Every permutation-subgroup coarse structure `ofPermSubgroup G` is uniformly locally finite. -/
theorem isUniformlyLocallyFinite_ofPermSubgroup {X : Type*} (G : Subgroup (Equiv.Perm X)) :
    @IsUniformlyLocallyFinite X (ofPermSubgroup G) :=
  ofPermSubgroup_eq_ofMulAction G ▸ isUniformlyLocallyFinite_ofMulAction G X

/-- On any infinite type `X`, the full-permutation coarse structure `ofPermSubgroup ⊤` is strictly
finer than the indiscrete coarse structure `⊤`. -/
theorem ofPermSubgroup_top_lt_top_of_infinite (X : Type*) [Infinite X] :
    ofPermSubgroup (⊤ : Subgroup (Equiv.Perm X)) < ⊤ := by
  refine lt_of_le_not_ge le_top fun h ↦ ?_
  have hulf : @IsUniformlyLocallyFinite X ⊤ :=
    @IsUniformlyLocallyFinite.mk X ⊤ fun E _ ↦
      @IsUniformlyLocallyFinite.exists_hasCapacityLE X
        (ofPermSubgroup (⊤ : Subgroup (Equiv.Perm X)))
        (isUniformlyLocallyFinite_ofPermSubgroup (⊤ : Subgroup (Equiv.Perm X))) E
        (h (isControlled_top E))
  have hbnd : @IsBounded X ⊤ (Set.univ : Set X) :=
    ⟨{Classical.arbitrary X}, finite_singleton _, Set.univ, isControlled_top _, fun x _ ↦
      ⟨Classical.arbitrary X, mem_singleton _, trivial⟩⟩
  have hfin : (Set.univ : Set X).Finite := @IsBounded.finite X ⊤ hulf Set.univ hbnd
  exact Set.infinite_univ hfin

/-- Any permutation normalizing `G` (satisfying `h * g * h⁻¹ ∈ G` for all `g ∈ G`) is bornologous
for `ofPermSubgroup G`. -/
theorem isBornologous_of_conj_mem_ofPermSubgroup {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {h : Equiv.Perm X} (hh : ∀ g ∈ G, h * g * h⁻¹ ∈ G) :
    @IsBornologous X X (ofPermSubgroup G) (ofPermSubgroup G) h := by
  classical
  intro E hE
  obtain ⟨F, hF⟩ := isControlled_ofPermSubgroup_iff.mp hE
  let conjG : G → G := fun g ↦ ⟨h * g * h⁻¹, hh g g.property⟩
  refine isControlled_ofPermSubgroup_iff.mpr ⟨F.image conjG, ?_⟩
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  obtain ⟨g, hg, hgx⟩ := hF (x, y) hxy
  refine ⟨conjG g, Finset.mem_image_of_mem _ hg, ?_⟩
  simp [conjG, Equiv.Perm.mul_apply, hgx]

/-- Any permutation whose forward and inverse conjugations preserve `G` is a coarse equivalence for
`ofPermSubgroup G`. -/
theorem isCoarseEquiv_of_conj_mem_ofPermSubgroup {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {h : Equiv.Perm X} (hh : ∀ g ∈ G, h * g * h⁻¹ ∈ G ∧ h⁻¹ * g * h ∈ G) :
    @IsCoarseEquiv X X (ofPermSubgroup G) (ofPermSubgroup G) h := by
  refine ⟨isBornologous_of_conj_mem_ofPermSubgroup fun g hg ↦ (hh g hg).1, h.symm,
    isBornologous_of_conj_mem_ofPermSubgroup (h := h⁻¹) fun g hg ↦ (hh g hg).2, ?_, ?_⟩
  · change @IsCoarselyClose X X (ofPermSubgroup G) (fun x ↦ h.symm (h x)) id
    simp only [Equiv.symm_apply_apply]
    exact @IsCoarselyClose.refl X X (ofPermSubgroup G) id
  · change @IsCoarselyClose X X (ofPermSubgroup G) (fun x ↦ h (h.symm x)) id
    simp only [Equiv.apply_symm_apply]
    exact @IsCoarselyClose.refl X X (ofPermSubgroup G) id

end GroupActionCoarseSpace

section CompatiblePermAndRepresentation

variable {X : Type*}

/-- The **compatible permutation subgroup** of a coarse space `X`, consisting of all permutations
`g : Equiv.Perm X` whose graph `{(x, g x) | x : X}` is controlled in `X` (equivalently,
permutations coarsely close to `id`). -/
def compatiblePerm (X : Type*) [CoarseSpace X] : Subgroup (Equiv.Perm X) where
  carrier := {g : Equiv.Perm X | IsControlled (Set.range fun x : X ↦ (x, g x))}
  one_mem' := isControlled_id.mono <| by
    rintro _ ⟨x, rfl⟩; rfl
  mul_mem' {g₁ g₂} hg₁ hg₂ := (hg₂.comp hg₁).mono <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨g₂ x, ⟨x, rfl⟩, ⟨g₂ x, rfl⟩⟩
  inv_mem' {g} hg := hg.inv.mono <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨g⁻¹ x, by simp⟩

@[simp, grind =] theorem mem_compatiblePerm_iff [CoarseSpace X] {g : Equiv.Perm X} :
    g ∈ compatiblePerm X ↔ IsControlled (Set.range fun x : X ↦ (x, g x)) := Iff.rfl

/-- A permutation `g : Equiv.Perm X` belongs to `compatiblePerm X` if and only if `g` is coarsely
close to `id : X → X`. -/
theorem mem_compatiblePerm_iff_isCoarselyClose [CoarseSpace X] {g : Equiv.Perm X} :
    g ∈ compatiblePerm X ↔ IsCoarselyClose (id : X → X) g := Iff.rfl

/-- Monotonicity of `CoarseSpace.compatiblePerm`: coarser structures admit more compatible
permutations. -/
theorem compatiblePerm_anti {c₁ c₂ : CoarseSpace X} (h : c₁ ≤ c₂) :
    @compatiblePerm X c₁ ≤ @compatiblePerm X c₂ := fun _ hg ↦ h hg

/-- Every subgroup `G ≤ Equiv.Perm X` is contained in the compatible permutation subgroup of
`ofPermSubgroup G`. -/
theorem le_compatiblePerm_ofPermSubgroup (G : Subgroup (Equiv.Perm X)) :
    G ≤ @compatiblePerm X (ofPermSubgroup G) := by
  intro g hg
  refine isControlled_ofPermSubgroup_iff.mpr ⟨{⟨g, hg⟩}, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨g, hg⟩, Finset.mem_singleton_self _, rfl⟩

/-- The permutation-subgroup coarse structure induced by `compatiblePerm X` is always at least as
fine as the ambient coarse structure on `X`. -/
theorem ofPermSubgroup_compatiblePerm_le (X : Type*) [CoarseSpace X] :
    ofPermSubgroup (compatiblePerm X) ≤ ‹CoarseSpace X› := by
  intro E hE
  obtain ⟨F, hF⟩ := isControlled_ofPermSubgroup_iff.mp hE
  refine (IsControlled.biUnion_finset F fun g _ ↦ g.property).mono fun p hp ↦ ?_
  obtain ⟨g, hg, hgp⟩ := hF p hp
  exact mem_iUnion₂.mpr ⟨g, hg, p.1, by simp [hgp]⟩

/-- In a coarsely connected coarse space, every transposition `Equiv.swap x y` belongs to
`compatiblePerm X`. -/
theorem swap_mem_compatiblePerm [CoarseSpace X] [IsConnected X] [DecidableEq X] (x y : X) :
    Equiv.swap x y ∈ compatiblePerm X := by
  rw [mem_compatiblePerm_iff]
  refine ((isControlled_id.union (isControlled_singleton (x, y))).union
    (isControlled_singleton (y, x))).mono ?_
  rintro _ ⟨z, rfl⟩
  dsimp only
  by_cases hzx : z = x
  · subst hzx; rw [Equiv.swap_apply_left]; exact Or.inl (Or.inr rfl)
  · by_cases hzy : z = y
    · subst hzy; rw [Equiv.swap_apply_right]; exact Or.inr rfl
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]; exact Or.inl (Or.inl rfl)

/-- In a coarsely connected coarse space `X`, `compatiblePerm X` acts pretransitively on `X`. -/
theorem isPretransitive_compatiblePerm (X : Type*) [CoarseSpace X] [IsConnected X] :
    MulAction.IsPretransitive (compatiblePerm X) X := by
  classical
  refine ⟨fun x y ↦ ⟨⟨Equiv.swap x y, swap_mem_compatiblePerm x y⟩, Equiv.swap_apply_left x y⟩⟩

/-- `compatiblePerm X` acts pretransitively on `X` if and only if `X` is coarsely connected. -/
theorem isPretransitive_compatiblePerm_iff (X : Type*) [CoarseSpace X] :
    MulAction.IsPretransitive (compatiblePerm X) X ↔ IsConnected X := by
  refine ⟨fun h ↦ @IsConnected.mk X ‹CoarseSpace X› fun x y ↦ ?_, fun _ ↦
    isPretransitive_compatiblePerm X⟩
  obtain ⟨g, hgx⟩ := MulAction.exists_smul_eq (compatiblePerm X) x y
  exact g.property.mono (singleton_subset_iff.mpr ⟨x, Prod.ext rfl hgx⟩)

section EdgeColoringHelpers

/-- The simple graph on `X` whose edges connect distinct points related by a symmetric relation
`E'`. -/
private def relGraph (E' : SetRel X X) [hSymm : E'.IsSymm] : SimpleGraph X where
  Adj x y := x ≠ y ∧ (x, y) ∈ E'
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, hSymm.symm _ _ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Two edges in `(relGraph E').edgeSet` are incident when they share a common endpoint. -/
private def EdgeIncident {E' : SetRel X X} [E'.IsSymm] (e₁ e₂ : (relGraph E').edgeSet) : Prop :=
  ∃ v : X, v ∈ (e₁ : Sym2 X) ∧ v ∈ (e₂ : Sym2 X)

private lemma exists_adj_eq_edge {E' : SetRel X X} [E'.IsSymm] (e : (relGraph E').edgeSet)
    {v : X} (hv : v ∈ (e : Sym2 X)) :
    ∃ w : X, (relGraph E').Adj v w ∧ (e : Sym2 X) = s(v, w) := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨b, (SimpleGraph.mem_edgeSet (G := relGraph E')).mp hz, rfl⟩
    · exact ⟨a, ((SimpleGraph.mem_edgeSet (G := relGraph E')).mp hz).symm, Sym2.eq_swap⟩

private lemma relGraph_neighbors_finset {E' : SetRel X X} [E'.IsSymm] {m : ℕ}
    (hcap : HasCapacityLE E' m Set.univ) (x : X) :
    ∃ F : Finset X, (F : Set X) = {y : X | (relGraph E').Adj x y} ∧ F.card ≤ m := by
  have hsub : {y : X | (relGraph E').Adj x y} ⊆ Set.univ ∩ E'.image {x} :=
    fun y hy ↦ ⟨mem_univ y, x, mem_singleton x, hy.2⟩
  obtain ⟨hfinU, hcardU⟩ := hasCapacityLE_iff_finite_ncard_le.mp hcap x
  have hfin : {y : X | (relGraph E').Adj x y}.Finite := hfinU.subset hsub
  refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_⟩
  rw [← ncard_eq_toFinset_card _ hfin]
  exact (ncard_le_ncard hsub hfinU).trans hcardU

private lemma edgeSet_to_fin_two_mul {E' : SetRel X X} [E'.IsSymm] {m : ℕ}
    (hcap : HasCapacityLE E' m Set.univ) :
    Nonempty ((relGraph E').edgeSet → Fin (2 * m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun e ↦ False.elim ?_⟩
    rcases e with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ u v =>
      have hadj : (relGraph E').Adj u v := (SimpleGraph.mem_edgeSet (G := relGraph E')).mp hz
      obtain ⟨F, hF, hcard⟩ := relGraph_neighbors_finset hcap u
      have hvF : v ∈ F := by rw [← Finset.mem_coe, hF]; exact hadj
      have hpos : 0 < F.card := Finset.card_pos.mpr ⟨v, hvF⟩
      omega
  · exact ⟨fun _ ↦ ⟨0, by omega⟩⟩

private lemma exists_finset_edgeColoring {E' : SetRel X X} [E'.IsSymm] {m : ℕ}
    (hcap : HasCapacityLE E' m Set.univ) (S : Finset (relGraph E').edgeSet) :
    ∃ f : (relGraph E').edgeSet → Fin (2 * m),
      ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → EdgeIncident e₁ e₂ → f e₁ ≠ f e₂ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨f₀⟩ := edgeSet_to_fin_two_mul hcap
    exact ⟨f₀, by simp⟩
  | @insert e₀ S he₀ ih =>
    obtain ⟨f, hf⟩ := ih
    rcases e₀ with ⟨z₀, hz₀⟩
    induction z₀ using Sym2.ind with
    | _ u v =>
      have hadj : (relGraph E').Adj u v := (SimpleGraph.mem_edgeSet (G := relGraph E')).mp hz₀
      obtain ⟨Fu, hFu, hcardu⟩ := relGraph_neighbors_finset hcap u
      obtain ⟨Fv, hFv, hcardv⟩ := relGraph_neighbors_finset hcap v
      have hvFu : v ∈ Fu := by rw [← Finset.mem_coe, hFu]; exact hadj
      have huFv : u ∈ Fv := by rw [← Finset.mem_coe, hFv]; exact hadj.symm
      have hm_pos : 1 ≤ m := (Finset.card_pos.mpr ⟨v, hvFu⟩).trans_le hcardu
      have hFu_erase : (Fu.erase v).card ≤ m - 1 := by
        have h := Finset.card_erase_add_one hvFu; omega
      have hFv_erase : (Fv.erase u).card ≤ m - 1 := by
        have h := Finset.card_erase_add_one huFv; omega
      let N : Finset (relGraph E').edgeSet :=
        S.filter fun e ↦ EdgeIncident ⟨s(u, v), hz₀⟩ e
      have hN_sub : N.image (fun e : (relGraph E').edgeSet ↦ (e : Sym2 X)) ⊆
          (Fu.erase v).image (fun w ↦ s(u, w)) ∪ (Fv.erase u).image (fun w ↦ s(v, w)) := by
        intro z hz
        obtain ⟨e, heN, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨heS, ⟨x, hxu_v, hxe⟩⟩ := Finset.mem_filter.mp heN
        have hne_e : e ≠ ⟨s(u, v), hz₀⟩ := fun h ↦ he₀ (h ▸ heS)
        rcases Sym2.mem_iff.mp hxu_v with rfl | rfl
        · obtain ⟨w, hadjw, hew⟩ := exists_adj_eq_edge e hxe
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, ?_, hew.symm⟩)
          refine Finset.mem_erase.mpr ⟨fun hwv ↦ hne_e (Subtype.ext (hew.trans (hwv ▸ rfl))), ?_⟩
          rw [← Finset.mem_coe, hFu]; exact hadjw
        · obtain ⟨w, hadjw, hew⟩ := exists_adj_eq_edge e hxe
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, ?_, hew.symm⟩)
          refine Finset.mem_erase.mpr ⟨fun hwu ↦ hne_e (Subtype.ext ?_), ?_⟩
          · rw [hew, hwu, Sym2.eq_swap]
          · rw [← Finset.mem_coe, hFv]; exact hadjw
      have hN_card : N.card < 2 * m := by
        have hinj : N.card = (N.image (fun e : (relGraph E').edgeSet ↦ (e : Sym2 X))).card :=
          (Finset.card_image_of_injective N Subtype.val_injective).symm
        have hbound : (N.image (fun e : (relGraph E').edgeSet ↦ (e : Sym2 X))).card ≤
            (Fu.erase v).card + (Fv.erase u).card :=
          (Finset.card_le_card hN_sub).trans
            ((Finset.card_union_le _ _).trans
              (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
        omega
      have hlt_univ : (N.image f).card < (Finset.univ : Finset (Fin (2 * m))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact Finset.card_image_le.trans_lt hN_card
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
      let e₀' : (relGraph E').edgeSet := ⟨s(u, v), hz₀⟩
      refine ⟨Function.update f e₀' c, fun e₁ he₁ e₂ he₂ hne hinc ↦ ?_⟩
      rcases Finset.mem_insert.mp he₁ with rfl | he₁S <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂S
      · exact (hne rfl).elim
      · have he₂N : e₂ ∈ N := Finset.mem_filter.mpr ⟨he₂S, hinc⟩
        rw [Function.update_self, Function.update_of_ne hne.symm]
        exact fun hceq ↦ hc (Finset.mem_image.mpr ⟨e₂, he₂N, hceq.symm⟩)
      · obtain ⟨w, hw₁, hw₂⟩ := hinc
        have he₁N : e₁ ∈ N := Finset.mem_filter.mpr ⟨he₁S, ⟨w, hw₂, hw₁⟩⟩
        rw [Function.update_of_ne hne, Function.update_self]
        exact fun hceq ↦ hc (Finset.mem_image.mpr ⟨e₁, he₁N, hceq⟩)
      · rw [Function.update_of_ne (fun h ↦ by subst h; exact he₀ he₁S),
          Function.update_of_ne (fun h ↦ by subst h; exact he₀ he₂S)]
        exact hf e₁ he₁S e₂ he₂S hne hinc

private lemma exists_edgeColoring {E' : SetRel X X} [E'.IsSymm] {m : ℕ}
    (hcap : HasCapacityLE E' m Set.univ) :
    ∃ c : (relGraph E').edgeSet → Fin (2 * m),
      ∀ e₁ e₂ : (relGraph E').edgeSet, e₁ ≠ e₂ → EdgeIncident e₁ e₂ → c e₁ ≠ c e₂ := by
  let Ω := (relGraph E').edgeSet → Fin (2 * m)
  let K : Finset (relGraph E').edgeSet → Set Ω := fun S ↦
    {f : Ω | ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → EdgeIncident e₁ e₂ → f e₁ ≠ f e₂}
  have hclosed : ∀ S : Finset (relGraph E').edgeSet, IsClosed (K S) := by
    intro S
    have hK_eq : K S = ⋂ e₁ ∈ S, ⋂ e₂ ∈ S, ⋂ (_ : e₁ ≠ e₂), ⋂ (_ : EdgeIncident e₁ e₂),
        {f : Ω | f e₁ ≠ f e₂} := by
      ext f; simp [K]
    rw [hK_eq]
    refine isClosed_biInter fun e₁ _ ↦ isClosed_biInter fun e₂ _ ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
    have hpair : IsClosed {p : Fin (2 * m) × Fin (2 * m) | p.1 ≠ p.2} := isClosed_discrete _
    exact IsClosed.preimage (f := fun f : Ω ↦ (f e₁, f e₂))
      ((continuous_apply e₁).prodMk (continuous_apply e₂)) hpair
  have hdir : Directed (· ⊇ ·) K := fun S₁ S₂ ↦ by
    classical
    refine ⟨S₁ ∪ S₂, fun f hf e₁ he₁ e₂ he₂ hne hinc ↦
      hf e₁ (Finset.mem_union_left S₂ he₁) e₂ (Finset.mem_union_left S₂ he₂) hne hinc,
      fun f hf e₁ he₁ e₂ he₂ hne hinc ↦
      hf e₁ (Finset.mem_union_right S₁ he₁) e₂ (Finset.mem_union_right S₁ he₂) hne hinc⟩
  have hne : ∀ S : Finset (relGraph E').edgeSet, (K S).Nonempty :=
    fun S ↦ exists_finset_edgeColoring hcap S
  obtain ⟨c, hc⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hdir hne
      (fun S ↦ (hclosed S).isCompact) hclosed
  refine ⟨c, fun e₁ e₂ hne12 hinc ↦ ?_⟩
  classical
  have hc12 := mem_iInter.mp hc {e₁, e₂}
  exact hc12 e₁ (Finset.mem_insert_self e₁ {e₂}) e₂
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)) hne12 hinc

private noncomputable def colorMatchingPerm {E' : SetRel X X} [E'.IsSymm] {m : ℕ}
    (c : (relGraph E').edgeSet → Fin (2 * m))
    (hc : ∀ e₁ e₂ : (relGraph E').edgeSet, e₁ ≠ e₂ → EdgeIncident e₁ e₂ → c e₁ ≠ c e₂)
    (i : Fin (2 * m)) : Equiv.Perm X := by
  classical
  let P : X → X → Prop := fun x y ↦ ∃ h : (relGraph E').Adj x y, c ⟨s(x, y), h⟩ = i
  have huniq : ∀ x y₁ y₂ : X, P x y₁ → P x y₂ → y₁ = y₂ := by
    rintro x y₁ y₂ ⟨h₁, hc₁⟩ ⟨h₂, hc₂⟩
    by_contra hyne
    have hene : (⟨s(x, y₁), h₁⟩ : (relGraph E').edgeSet) ≠ ⟨s(x, y₂), h₂⟩ := by
      intro heq
      have hsym : s(x, y₁) = s(x, y₂) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hyne rfl
      · exact h₁.1 rfl
    exact hc _ _ hene ⟨x, Sym2.mem_mk_left x y₁, Sym2.mem_mk_left x y₂⟩ (hc₁.trans hc₂.symm)
  let φ : X → X := fun x ↦ if h : ∃ y, P x y then Classical.choose h else x
  have hφ_of_P : ∀ {x y : X}, P x y → φ x = y := by
    intro x y hP
    dsimp only [φ]
    split_ifs with hex
    · exact huniq x _ y (Classical.choose_spec hex) hP
    · exact (hex ⟨y, hP⟩).elim
  have hinv : Function.Involutive φ := by
    intro x
    by_cases hex : ∃ y, P x y
    · obtain ⟨y, h, hci⟩ := hex
      have hPxy : P x y := ⟨h, hci⟩
      have hPyx : P y x := ⟨h.symm, by
        have hsym : (⟨s(y, x), h.symm⟩ : (relGraph E').edgeSet) = ⟨s(x, y), h⟩ :=
          Subtype.ext Sym2.eq_swap
        rw [hsym]; exact hci⟩
      rw [hφ_of_P hPxy, hφ_of_P hPyx]
    · have hφx : φ x = x := by
        dsimp only [φ]
        split_ifs
        rfl
      rw [hφx, hφx]
  exact ⟨φ, φ, hinv, hinv⟩

private lemma colorMatchingPerm_apply_of_eq {E' : SetRel X X} [E'.IsSymm] {m : ℕ}
    (c : (relGraph E').edgeSet → Fin (2 * m))
    (hc : ∀ e₁ e₂ : (relGraph E').edgeSet, e₁ ≠ e₂ → EdgeIncident e₁ e₂ → c e₁ ≠ c e₂)
    {x y : X} (h : (relGraph E').Adj x y) :
    colorMatchingPerm c hc (c ⟨s(x, y), h⟩) x = y := by
  classical
  dsimp only [colorMatchingPerm, Equiv.coe_fn_mk]
  split_ifs with hex
  · obtain ⟨h', hc'⟩ := Classical.choose_spec hex
    by_contra hyne
    have hene : (⟨s(x, Classical.choose hex), h'⟩ : (relGraph E').edgeSet) ≠ ⟨s(x, y), h⟩ := by
      intro heq
      have hsym : s(x, Classical.choose hex) = s(x, y) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨_, hcy⟩ | ⟨_, hcx⟩
      · exact hyne hcy
      · exact h'.1 hcx.symm
    exact hc _ _ hene ⟨x, Sym2.mem_mk_left x _, Sym2.mem_mk_left x y⟩ hc'
  · exact (hex ⟨y, h, rfl⟩).elim

private lemma colorMatchingPerm_graph_subset {E' : SetRel X X} [hRefl : E'.IsRefl] [E'.IsSymm]
    {m : ℕ} (c : (relGraph E').edgeSet → Fin (2 * m))
    (hc : ∀ e₁ e₂ : (relGraph E').edgeSet, e₁ ≠ e₂ → EdgeIncident e₁ e₂ → c e₁ ≠ c e₂)
    (i : Fin (2 * m)) :
    Set.range (fun x : X ↦ (x, colorMatchingPerm c hc i x)) ⊆ E' := by
  classical
  rintro _ ⟨x, rfl⟩
  dsimp only [colorMatchingPerm, Equiv.coe_fn_mk]
  split_ifs with hex
  · obtain ⟨h, _⟩ := Classical.choose_spec hex
    exact h.2
  · exact hRefl.refl x

end EdgeColoringHelpers

/-- **Protasov's Representation Theorem for Uniformly Locally Finite Coarse Spaces**: every
uniformly locally finite coarse space `X` coincides with `ofPermSubgroup (compatiblePerm X)`. -/
theorem eq_ofPermSubgroup_compatiblePerm (X : Type*) [CoarseSpace X]
    [IsUniformlyLocallyFinite X] :
    ‹CoarseSpace X› = ofPermSubgroup (compatiblePerm X) := by
  classical
  refine le_antisymm ?_ (ofPermSubgroup_compatiblePerm_le X)
  intro E hE
  let E' : SetRel X X := SetRel.id ∪ E ∪ E.inv
  have hE' : IsControlled E' := hE.symm_refl_superset
  have : E'.IsRefl := isRefl_id_union_inv E
  have : E'.IsSymm := isSymm_id_union_inv E
  obtain ⟨m, hcap⟩ := IsUniformlyLocallyFinite.exists_hasCapacityLE hE'
  obtain ⟨c, hc⟩ := exists_edgeColoring hcap
  let g : Fin (2 * m) → compatiblePerm X := fun i ↦
    ⟨colorMatchingPerm c hc i, hE'.mono (colorMatchingPerm_graph_subset c hc i)⟩
  refine isControlled_ofPermSubgroup_iff.mpr
    ⟨insert 1 (Finset.univ.image g), fun ⟨x, y⟩ hxy ↦ ?_⟩
  by_cases hxeq : x = y
  · subst hxeq
    exact ⟨1, Finset.mem_insert_self 1 _, rfl⟩
  · have hadj : (relGraph E').Adj x y := ⟨hxeq, Or.inl (Or.inr hxy)⟩
    refine ⟨g (c ⟨s(x, y), hadj⟩),
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
    exact colorMatchingPerm_apply_of_eq c hc hadj

/-- A coarse space `X` is uniformly locally finite if and only if its coarse structure is induced
by some subgroup `G ≤ Equiv.Perm X`. -/
theorem isUniformlyLocallyFinite_iff_exists_permSubgroup (X : Type*) [CoarseSpace X] :
    IsUniformlyLocallyFinite X ↔
      ∃ G : Subgroup (Equiv.Perm X), ‹CoarseSpace X› = ofPermSubgroup G :=
  ⟨fun _ ↦ ⟨compatiblePerm X, eq_ofPermSubgroup_compatiblePerm X⟩,
    fun ⟨G, hG⟩ ↦ hG ▸ isUniformlyLocallyFinite_ofPermSubgroup G⟩

end CompatiblePermAndRepresentation

section IntegerWitnesses

private lemma addRight_pow_apply (a : ℤ) (m : ℕ) (n : ℤ) :
    ((Equiv.addRight a) ^ m) n = n + (m : ℤ) * a := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.coe_addRight, ih]
    push_cast
    ring

private lemma addRight_zpow_apply (a k n : ℤ) :
    ((Equiv.addRight a) ^ k) n = n + k * a := by
  cases k with
  | ofNat m => exact addRight_pow_apply a m n
  | negSucc m =>
    rw [zpow_negSucc, Equiv.Perm.inv_eq_iff_eq, addRight_pow_apply, Int.negSucc_eq]
    push_cast
    ring

/-- The cyclic translation subgroup `Subgroup.zpowers (Equiv.addRight (1 : ℤ))` induces the
standard bounded metric coarse structure on `ℤ`. -/
theorem ofPermSubgroup_zpowers_add_one :
    ofPermSubgroup (Subgroup.zpowers (Equiv.addRight (1 : ℤ))) = ofPseudoMetricSpace ℤ := by
  classical
  ext E
  rw [isControlled_ofPermSubgroup_iff, isControlled_ofPseudoMetricSpace_iff]
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun ⟨R, hR₀, hR⟩ ↦ ?_⟩
  · let kOf : Subgroup.zpowers (Equiv.addRight (1 : ℤ)) → ℤ := fun g ↦ Classical.choose g.property
    have hkOf : ∀ g, (Equiv.addRight (1 : ℤ)) ^ kOf g = g.val :=
      fun g ↦ Classical.choose_spec g.property
    let N : ℕ := F.sup fun g ↦ (kOf g).natAbs
    refine ⟨(N : ℝ), Nat.cast_nonneg N, fun p hp ↦ ?_⟩
    obtain ⟨g, hg, hgp⟩ := hF p hp
    have hpow : ((Equiv.addRight (1 : ℤ)) ^ kOf g) p.1 = p.2 := by rw [hkOf g]; exact hgp
    have hadd : p.1 + kOf g = p.2 := by
      simpa [addRight_zpow_apply] using hpow
    rw [Int.dist_eq, ← hadd]
    have habs : |(p.1 : ℝ) - ((p.1 + kOf g : ℤ) : ℝ)| = ((kOf g).natAbs : ℝ) := by
      push_cast
      have hsub : (p.1 : ℝ) - ((p.1 : ℝ) + (kOf g : ℝ)) = -(kOf g : ℝ) := by ring
      rw [hsub, abs_neg, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun g ↦ (kOf g).natAbs) hg)
  · let N : ℕ := ⌊R⌋₊
    let shifts : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let toGen : ℤ → Subgroup.zpowers (Equiv.addRight (1 : ℤ)) := fun k ↦
      ⟨(Equiv.addRight (1 : ℤ)) ^ k, ⟨k, rfl⟩⟩
    refine ⟨shifts.image toGen, fun p hp ↦ ?_⟩
    have hd : dist p.1 p.2 ≤ R := hR p hp
    rw [Int.dist_eq, abs_sub_comm] at hd
    rcases abs_le.mp hd with ⟨hlo, hhi⟩
    have hR_lt : R < (N : ℝ) + 1 := Nat.lt_floor_add_one R
    have hlo' : (-(N : ℤ) - 1 : ℤ) < p.2 - p.1 := by
      refine Int.cast_lt (R := ℝ).mp ?_
      push_cast; linarith
    have hhi' : p.2 - p.1 < ((N : ℤ) + 1 : ℤ) := by
      refine Int.cast_lt (R := ℝ).mp ?_
      push_cast; linarith
    have hkmem : p.2 - p.1 ∈ shifts := Finset.mem_Icc.mpr
      ⟨Int.le_of_sub_one_lt hlo', Int.lt_add_one_iff.mp hhi'⟩
    refine ⟨toGen (p.2 - p.1), Finset.mem_image_of_mem _ hkmem, ?_⟩
    dsimp only [toGen]
    rw [addRight_zpow_apply]
    ring

/-- Unit translation `Equiv.addRight (1 : ℤ)` belongs to the compatible permutation subgroup of
`(ℤ, ofPseudoMetricSpace ℤ)`. -/
theorem addRight_one_mem_compatiblePerm_int :
    Equiv.addRight (1 : ℤ) ∈ @compatiblePerm ℤ (ofPseudoMetricSpace ℤ) := by
  rw [← ofPermSubgroup_zpowers_add_one]
  exact le_compatiblePerm_ofPermSubgroup _ (Subgroup.mem_zpowers _)

/-- The even-translation subgroup `Subgroup.zpowers (Equiv.addRight (2 : ℤ))` does not induce a
coarsely connected coarse structure on `ℤ`. -/
theorem not_isConnected_ofPermSubgroup_zpowers_add_two :
    ¬ @IsConnected ℤ (ofPermSubgroup (Subgroup.zpowers (Equiv.addRight (2 : ℤ)))) := by
  rw [isConnected_ofPermSubgroup_iff]
  intro hpre
  obtain ⟨⟨g, k, rfl⟩, h01⟩ := MulAction.exists_smul_eq
    (Subgroup.zpowers (Equiv.addRight (2 : ℤ))) (0 : ℤ) (1 : ℤ)
  change ((Equiv.addRight (2 : ℤ)) ^ k) (0 : ℤ) = (1 : ℤ) at h01
  rw [addRight_zpow_apply] at h01
  omega

/-- On `ℤ`, the coarse structure induced by even translations is strictly finer than the metric
coarse structure induced by unit translations. -/
theorem ofPermSubgroup_zpowers_add_two_lt_add_one :
    ofPermSubgroup (Subgroup.zpowers (Equiv.addRight (2 : ℤ))) <
      ofPermSubgroup (Subgroup.zpowers (Equiv.addRight (1 : ℤ))) := by
  refine lt_of_le_not_ge (ofPermSubgroup_mono ?_) fun h ↦ ?_
  · rw [Subgroup.zpowers_le]
    refine ⟨2, ?_⟩
    ext n
    rw [addRight_zpow_apply, Equiv.coe_addRight]
    ring
  · exact not_isConnected_ofPermSubgroup_zpowers_add_two
      (@IsConnected.mk ℤ (ofPermSubgroup (Subgroup.zpowers (Equiv.addRight (2 : ℤ)))) fun x y ↦
        h ((ofPermSubgroup_zpowers_add_one ▸ isConnected_ofPseudoMetricSpace ℤ).isControlled_pair
          x y))

end IntegerWitnesses

end CoarseSpace
