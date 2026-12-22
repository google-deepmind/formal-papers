module

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import PaperLib.Combinatorics.BlockDesign.PartialSpreadDF

/-!
# Group-Regular and Super-Regular Designs, Partial-Spread Developments, and Steiner Converse

Group-regular (`Finset.IsGroupRegular`, `BlockIncidence.IsGroupRegular`) and super-regular
(`Finset.IsSuperRegular`, `BlockIncidence.IsSuperRegular`) block designs over additive groups,
invariance under additive group isomorphisms and incidence isomorphisms, coset families
`AddSubgroup.cosets`, indexed and simple developments of partial-spread, relative, ordinary, and
additive difference families into `G`-regular and `G`-super-regular BIBDs, and the complete
converse structure theorem characterizing `G`-regular (and `G`-super-regular) Steiner
`2`-`(v, k, 1)` designs over finite abelian groups.

## Main declarations

- `Finset.IsGroupRegular`, `Finset.IsSuperRegular`, `BlockIncidence.IsGroupRegular`,
  `BlockIncidence.IsSuperRegular`, `BlockIncidence.isGroupRegular_coeVal_iff`,
  `BlockIncidence.isSuperRegular_coeVal_iff`, `BlockIncidence.Iso.isGroupRegular_iff_of_addEquiv`,
  `BlockIncidence.Iso.isSuperRegular_iff_of_addEquiv`, `AddEquiv.isGroupRegular_map_iff`,
  `AddEquiv.isSuperRegular_map_iff`: group-regular and super-regular block designs and transport.
- `AddSubgroup.cosets`, `AddSubgroup.mem_cosets_iff`, `AddSubgroup.card_mem_cosets`,
  `AddSubgroup.card_filter_subset_cosets`, `AddSubgroup.sum_mem_cosets_eq_zero`: coset blocks of an
  additive subgroup in a finite abelian group.
- `AddSubgroup.PartialSpreadDevIndex`, `AddSubgroup.partialSpreadDevelopment`,
  `AddSubgroup.isGroupRegular_partialSpreadDevelopment`,
  `AddSubgroup.IsPartialSpreadDF.isBIBD_partialSpreadDevelopment`,
  `AddSubgroup.IsAdditivePartialSpreadDF.isSuperRegular_partialSpreadDevelopment`,
  `AddSubgroup.IsRelativeDF.isBIBD_partialSpreadDevelopment`,
  `AddSubgroup.IsAdditiveRelativeDF.isSuperRegular_partialSpreadDevelopment`: indexed developments
  for general `l ≥ 1`.
- `AddSubgroup.simpleOrdinaryDevelopment`, `AddSubgroup.simplePartialSpreadDevelopment`,
  `AddSubgroup.IsSimpleOrdinaryDF.isBIBD_simpleOrdinaryDevelopment`,
  `AddSubgroup.IsSimplePartialSpreadDF.isBIBD_simplePartialSpreadDevelopment`,
  `AddSubgroup.IsSimpleAdditivePartialSpreadDF.isSuperRegular_simplePartialSpreadDevelopment`:
  simple `Finset` developments for `l = 1`.
- `AddSubgroup.exists_df_of_regular_steiner_design`,
  `AddSubgroup.exists_additive_df_of_superRegular_steiner_design`: converse structure theorems for
  `G`-regular and `G`-super-regular Steiner `2`-`(v, k, 1)` designs.
- `AddSubgroup.fanoZeroOneThreeBlocks`,
  `AddSubgroup.isBIBD_and_isGroupRegular_fanoZeroOneThreeBlocks`, `AddSubgroup.agTwoThreeSpread`,
  `AddSubgroup.agTwoThreeBlocks`, `AddSubgroup.isBIBD_and_isSuperRegular_agTwoThreeBlocks`:
  concrete `ZMod 7` Fano and `ZMod 3 × ZMod 3` affine plane `AG(2, 3)` witnesses.

## References

* Marco Buratti, Anamari Nakić, *Super-regular Steiner 2-designs*, arXiv:2202.04588 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Finset

section GroupRegular

/-- A finite block family `ℬ : Finset (Finset G)` in an additive group `G` is *`G`-regular*
(`Finset.IsGroupRegular`) if right translation `B ↦ B + g` preserves `ℬ` for every `g : G`. -/
def IsGroupRegular (G : Type*) [AddGroup G] (ℬ : Finset (Finset G)) : Prop :=
  ∀ B ∈ ℬ, ∀ g : G, B.map ⟨(· + g), add_left_injective g⟩ ∈ ℬ

/-- Definitional unfolding of `Finset.IsGroupRegular`. -/
lemma isGroupRegular_def (G : Type*) [AddGroup G] (ℬ : Finset (Finset G)) :
    ℬ.IsGroupRegular G = ∀ B ∈ ℬ, ∀ g : G, B.map ⟨(· + g), add_left_injective g⟩ ∈ ℬ := by rfl

/-- Characterization of `Finset.IsGroupRegular` via `Finset.image (· + g)`. -/
@[simp, grind =]
lemma isGroupRegular_iff {G : Type*} [AddGroup G] [DecidableEq G] {ℬ : Finset (Finset G)} :
    ℬ.IsGroupRegular G ↔ ∀ B ∈ ℬ, ∀ g : G, B.image (· + g) ∈ ℬ := by
  simp only [isGroupRegular_def, Finset.map_eq_image, Function.Embedding.coeFn_mk]

/-- A finite block family `ℬ : Finset (Finset G)` in an additive commutative group `G` is
*`G`-super-regular* (`Finset.IsSuperRegular`) if it is `G`-regular and every block has zero sum. -/
def IsSuperRegular (G : Type*) [AddCommGroup G] (ℬ : Finset (Finset G)) : Prop :=
  ℬ.IsGroupRegular G ∧ ℬ.IsZeroSumBlocks

/-- Definitional unfolding of `Finset.IsSuperRegular`. -/
lemma isSuperRegular_def (G : Type*) [AddCommGroup G] (ℬ : Finset (Finset G)) :
    ℬ.IsSuperRegular G = (ℬ.IsGroupRegular G ∧ ℬ.IsZeroSumBlocks) := by rfl

/-- Characterization of `Finset.IsSuperRegular`. -/
@[simp, grind =]
lemma isSuperRegular_iff {G : Type*} [AddCommGroup G] {ℬ : Finset (Finset G)} :
    ℬ.IsSuperRegular G ↔ ℬ.IsGroupRegular G ∧ ℬ.IsZeroSumBlocks := Iff.rfl

/-- Underlying `G`-regularity of a `G`-super-regular design. -/
lemma IsSuperRegular.isGroupRegular {G : Type*} [AddCommGroup G] {ℬ : Finset (Finset G)}
    (h : ℬ.IsSuperRegular G) : ℬ.IsGroupRegular G := h.1

/-- Underlying zero-sum property of a `G`-super-regular design. -/
lemma IsSuperRegular.isZeroSumBlocks {G : Type*} [AddCommGroup G] {ℬ : Finset (Finset G)}
    (h : ℬ.IsSuperRegular G) : ℬ.IsZeroSumBlocks := h.2

/-- Every `G`-super-regular block family is strictly additive. -/
theorem IsSuperRegular.isStrictlyAdditiveDesign {G : Type*} [AddCommGroup G]
    {ℬ : Finset (Finset G)} (h : ℬ.IsSuperRegular G) : ℬ.IsStrictlyAdditiveDesign :=
  h.2.isStrictlyAdditiveDesign

/-- If `ℬ` is `G`-super-regular and `B ∈ ℬ`, then `B.card • g = 0` for all `g : G`. -/
theorem IsSuperRegular.nsmul_eq_zero {G : Type*} [AddCommGroup G] {ℬ : Finset (Finset G)}
    (h : ℬ.IsSuperRegular G) {B : Finset G} (hB : B ∈ ℬ) (g : G) : B.card • g = 0 := by
  classical
  have hsum2 := Finset.isZeroSumBlocks_iff.mp h.2 _ ((isGroupRegular_iff.mp h.1) B hB g)
  rwa [Finset.sum_image_add_right, Finset.isZeroSumBlocks_iff.mp h.2 B hB, zero_add] at hsum2

end GroupRegular

end Finset

namespace BlockIncidence

section GroupRegular

/-- An indexed block family `blocks : B → Finset G` in an additive group `G` is *`G`-regular*
(`BlockIncidence.IsGroupRegular`) if every right translation `· + g` is realized by a block
permutation `σ : Equiv.Perm B`. -/
def IsGroupRegular (G : Type*) [AddGroup G] {B : Type*} (blocks : B → Finset G) : Prop :=
  ∀ g : G, ∃ σ : Equiv.Perm B,
    ∀ b : B, blocks (σ b) = (blocks b).map ⟨(· + g), add_left_injective g⟩

/-- Definitional unfolding of `BlockIncidence.IsGroupRegular`. -/
lemma isGroupRegular_def (G : Type*) [AddGroup G] {B : Type*} (blocks : B → Finset G) :
    IsGroupRegular G blocks = ∀ g : G, ∃ σ : Equiv.Perm B,
      ∀ b : B, blocks (σ b) = (blocks b).map ⟨(· + g), add_left_injective g⟩ := by rfl

/-- Characterization of `BlockIncidence.IsGroupRegular` via `Finset.image (· + g)`. -/
@[simp, grind =]
lemma isGroupRegular_iff (G : Type*) [AddGroup G] [DecidableEq G] {B : Type*}
    {blocks : B → Finset G} : IsGroupRegular G blocks ↔
      ∀ g : G, ∃ σ : Equiv.Perm B, ∀ b : B, blocks (σ b) = (blocks b).image (· + g) := by
  simp only [isGroupRegular_def, Finset.map_eq_image, Function.Embedding.coeFn_mk]

/-- An indexed block family `blocks : B → Finset G` in an additive commutative group `G` is
*`G`-super-regular* (`BlockIncidence.IsSuperRegular`) if it is `G`-regular and every block sums
to `0`. -/
def IsSuperRegular (G : Type*) [AddCommGroup G] {B : Type*} (blocks : B → Finset G) : Prop :=
  IsGroupRegular G blocks ∧ IsZeroSumBlocks blocks

/-- Definitional unfolding of `BlockIncidence.IsSuperRegular`. -/
lemma isSuperRegular_def (G : Type*) [AddCommGroup G] {B : Type*} (blocks : B → Finset G) :
    IsSuperRegular G blocks = (IsGroupRegular G blocks ∧ IsZeroSumBlocks blocks) := by rfl

/-- Characterization of `BlockIncidence.IsSuperRegular`. -/
@[simp, grind =]
lemma isSuperRegular_iff (G : Type*) [AddCommGroup G] {B : Type*} {blocks : B → Finset G} :
    IsSuperRegular G blocks ↔ IsGroupRegular G blocks ∧ IsZeroSumBlocks blocks := Iff.rfl

/-- Underlying `G`-regularity of a `G`-super-regular indexed block family. -/
lemma IsSuperRegular.isGroupRegular {G : Type*} [AddCommGroup G] {B : Type*}
    {blocks : B → Finset G} (h : IsSuperRegular G blocks) : IsGroupRegular G blocks := h.1

/-- Underlying zero-sum property of a `G`-super-regular indexed block family. -/
lemma IsSuperRegular.isZeroSumBlocks {G : Type*} [AddCommGroup G] {B : Type*}
    {blocks : B → Finset G} (h : IsSuperRegular G blocks) : IsZeroSumBlocks blocks := h.2

/-- Every `G`-super-regular indexed block family is strictly additive. -/
theorem IsSuperRegular.isStrictlyAdditiveDesign {G : Type*} [AddCommGroup G] {B : Type*}
    {blocks : B → Finset G} (h : IsSuperRegular G blocks) : IsStrictlyAdditiveDesign blocks :=
  h.2.isStrictlyAdditiveDesign

/-- If `blocks` is `G`-super-regular, then `(blocks b).card • g = 0` for every `b : B` and
`g : G`. -/
theorem IsSuperRegular.nsmul_eq_zero {G : Type*} [AddCommGroup G] {B : Type*}
    {blocks : B → Finset G} (h : IsSuperRegular G blocks) (b : B) (g : G) :
    (blocks b).card • g = 0 := by
  classical
  obtain ⟨σ, hσ⟩ := (isGroupRegular_iff G).mp h.1 g
  have hsum2 := isZeroSumBlocks_iff.mp h.2 (σ b)
  rwa [hσ b, Finset.sum_image_add_right, isZeroSumBlocks_iff.mp h.2 b, zero_add] at hsum2

/-- Bidirectional bridge between `BlockIncidence.IsGroupRegular` on `Subtype.val : ↥ℬ → Finset G`
and `Finset.IsGroupRegular`. -/
theorem isGroupRegular_coeVal_iff {G : Type*} [AddGroup G] (ℬ : Finset (Finset G)) :
    IsGroupRegular G (fun b : ℬ ↦ b.val) ↔ ℬ.IsGroupRegular G := by
  classical
  rw [isGroupRegular_iff, Finset.isGroupRegular_iff]
  refine ⟨fun h B hB g ↦ ?_, fun h g ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := h g; exact hσ ⟨B, hB⟩ ▸ (σ ⟨B, hB⟩).property
  · let f : ℬ → ℬ := fun b ↦ ⟨b.val.image (· + g), h b.val b.property g⟩
    let finv : ℬ → ℬ := fun b ↦ ⟨b.val.image (· + (-g)), h b.val b.property (-g)⟩
    exact ⟨⟨f, finv, fun b ↦ Subtype.ext (by ext x; simp [f, finv]),
      fun b ↦ Subtype.ext (by ext x; simp [f, finv])⟩, fun _ ↦ rfl⟩

/-- Bidirectional bridge between `BlockIncidence.IsSuperRegular` on
`Subtype.val : ↥ℬ → Finset G` and `Finset.IsSuperRegular`. -/
theorem isSuperRegular_coeVal_iff {G : Type*} [AddCommGroup G] (ℬ : Finset (Finset G)) :
    IsSuperRegular G (fun b : ℬ ↦ b.val) ↔ ℬ.IsSuperRegular G := by
  rw [isSuperRegular_iff, Finset.isSuperRegular_iff, isGroupRegular_coeVal_iff,
    Finset.isZeroSumBlocks_iff, isZeroSumBlocks_iff, Subtype.forall]

private lemma isGroupRegular_of_iso_addEquiv {G₁ G₂ B₁ B₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    {blocks₁ : B₁ → Finset G₁} {blocks₂ : B₂ → Finset G₂} (φ : Iso blocks₁ blocks₂)
    (e : G₁ ≃+ G₂) (hφ : ∀ x : G₁, φ.pointEquiv x = e x) (h₁ : IsGroupRegular G₁ blocks₁) :
    IsGroupRegular G₂ blocks₂ := by
  rw [isGroupRegular_def] at h₁ ⊢
  intro g₂
  obtain ⟨σ₁, hσ₁⟩ := h₁ (e.symm g₂)
  refine ⟨(Iso.blockEquiv φ).symm.trans (σ₁.trans (Iso.blockEquiv φ)), fun b₂ ↦ ?_⟩
  set b₁ : B₁ := (Iso.blockEquiv φ).symm b₂
  simp only [Equiv.trans_apply]
  rw [← Iso.blocks_map_eq φ (σ₁ b₁), hσ₁ b₁, ← (Iso.blockEquiv φ).apply_symm_apply b₂,
    ← Iso.blocks_map_eq φ b₁]
  ext y₂; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨φ.pointEquiv x, ⟨x, hx, rfl⟩, by rw [hφ, hφ, map_add, e.apply_symm_apply]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x + e.symm g₂, ⟨x, hx, rfl⟩, by rw [hφ, hφ, map_add, e.apply_symm_apply]⟩

/-- An incidence isomorphism `φ : Iso blocks₁ blocks₂` whose point equivalence agrees with an
additive group isomorphism `e : G₁ ≃+ G₂` preserves and reflects `BlockIncidence.IsGroupRegular`. -/
theorem Iso.isGroupRegular_iff_of_addEquiv {G₁ G₂ B₁ B₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    {blocks₁ : B₁ → Finset G₁} {blocks₂ : B₂ → Finset G₂} (φ : Iso blocks₁ blocks₂)
    (e : G₁ ≃+ G₂) (hφ : ∀ x : G₁, φ.pointEquiv x = e x) :
    IsGroupRegular G₁ blocks₁ ↔ IsGroupRegular G₂ blocks₂ := by
  refine ⟨isGroupRegular_of_iso_addEquiv φ e hφ, isGroupRegular_of_iso_addEquiv φ.symm e.symm ?_⟩
  intro x₂
  apply e.injective
  rw [e.apply_symm_apply]
  exact (hφ (φ.pointEquiv.symm x₂)).symm.trans (φ.pointEquiv.apply_symm_apply x₂)

/-- An incidence isomorphism `φ : Iso blocks₁ blocks₂` whose point equivalence agrees with an
additive group isomorphism `e : G₁ ≃+ G₂` preserves and reflects `BlockIncidence.IsSuperRegular`. -/
theorem Iso.isSuperRegular_iff_of_addEquiv {G₁ G₂ B₁ B₂ : Type*} [AddCommGroup G₁]
    [AddCommGroup G₂] {blocks₁ : B₁ → Finset G₁} {blocks₂ : B₂ → Finset G₂}
    (φ : Iso blocks₁ blocks₂) (e : G₁ ≃+ G₂) (hφ : ∀ x : G₁, φ.pointEquiv x = e x) :
    IsSuperRegular G₁ blocks₁ ↔ IsSuperRegular G₂ blocks₂ := by
  rw [isSuperRegular_iff, isSuperRegular_iff, φ.isGroupRegular_iff_of_addEquiv e hφ]
  refine and_congr_right fun _ ↦ ?_
  rw [isZeroSumBlocks_iff, isZeroSumBlocks_iff]
  refine ⟨fun h₁ b₂ ↦ ?_, fun h₂ b₁ ↦ ?_⟩
  · have hb := Iso.blocks_map_eq φ ((Iso.blockEquiv φ).symm b₂)
    rw [(Iso.blockEquiv φ).apply_symm_apply] at hb
    rw [← hb, Finset.sum_map]
    have hcongr : ∑ x ∈ blocks₁ ((Iso.blockEquiv φ).symm b₂), φ.pointEquiv.toEmbedding x =
        e (∑ x ∈ blocks₁ ((Iso.blockEquiv φ).symm b₂), x) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ ↦ hφ x
    rw [hcongr, h₁ _, map_zero]
  · apply e.injective
    rw [map_sum, map_zero]
    have hsum := h₂ (Iso.blockEquiv φ b₁)
    rw [← Iso.blocks_map_eq φ b₁, Finset.sum_map] at hsum
    exact (Finset.sum_congr rfl fun x _ ↦ (hφ x).symm).trans hsum

end GroupRegular

end BlockIncidence

namespace AddEquiv

section GroupRegularTransport

private lemma map_add_right_map_eq {G G' : Type*} [AddGroup G] [AddGroup G'] (e : G ≃+ G')
    (B : Finset G) (g : G) :
    (B.map e.toEmbedding).map ⟨(· + e g), add_left_injective (e g)⟩ =
      (B.map ⟨(· + g), add_left_injective g⟩).map e.toEmbedding := by
  ext y'
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x + g, ⟨x, hx, rfl⟩, ?_⟩
    change e (x + g) = e x + e g
    exact map_add e x g
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨e.toEmbedding x, ⟨x, hx, rfl⟩, ?_⟩
    change e x + e g = e (x + g)
    exact (map_add e x g).symm

/-- Transport of `Finset.IsGroupRegular` along an additive isomorphism `e : G ≃+ G'`. -/
theorem isGroupRegular_map_iff {G G' : Type*} [AddGroup G] [AddGroup G'] (e : G ≃+ G')
    {ℬ : Finset (Finset G)} :
    (ℬ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).IsGroupRegular G' ↔
      ℬ.IsGroupRegular G := by
  rw [Finset.isGroupRegular_def, Finset.isGroupRegular_def]
  have hcoe : ∀ S : Finset G,
      (Finset.mapEmbedding e.toEmbedding).toEmbedding S = S.map e.toEmbedding := fun _ ↦ rfl
  simp only [Finset.mem_map, hcoe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun h B hB g ↦ ?_, fun h B hB g' ↦ ⟨B.map ⟨(· + e.symm g'), add_left_injective _⟩,
    h B hB (e.symm g'), by rw [← map_add_right_map_eq e B (e.symm g'), e.apply_symm_apply]⟩⟩
  obtain ⟨B', hB', heq⟩ := h B hB (e g)
  rw [map_add_right_map_eq, ← hcoe, ← hcoe,
    (Finset.mapEmbedding e.toEmbedding).toEmbedding.injective.eq_iff] at heq
  exact heq ▸ hB'

/-- Transport of `Finset.IsSuperRegular` along `e : G ≃+ G'`. -/
theorem isSuperRegular_map_iff {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] (e : G ≃+ G')
    {ℬ : Finset (Finset G)} :
    (ℬ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).IsSuperRegular G' ↔
      ℬ.IsSuperRegular G := by
  rw [Finset.isSuperRegular_iff, Finset.isSuperRegular_iff, isGroupRegular_map_iff,
    Finset.isZeroSumBlocks_iff, Finset.isZeroSumBlocks_iff]
  have hcoe : ∀ S : Finset G,
      (Finset.mapEmbedding e.toEmbedding).toEmbedding S = S.map e.toEmbedding := fun _ ↦ rfl
  refine and_congr_right fun _ ↦ ?_
  simp only [Finset.mem_map, hcoe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Finset.sum_map]
  refine forall₂_congr fun B _ ↦ ?_
  change ∑ x ∈ B, e x = 0 ↔ _
  rw [← map_sum e, map_eq_zero_iff e e.injective]

end GroupRegularTransport

end AddEquiv

namespace AddSubgroup

section Cosets

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
private lemma card_filter_mem_subgroup (H : AddSubgroup G) [DecidablePred (· ∈ H)] :
    (Finset.univ.filter (· ∈ H)).card = Nat.card H := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The finite collection of right cosets `H + g` (`g ∈ G`) of an additive subgroup `H ≤ G`. -/
noncomputable def cosets (H : AddSubgroup G) : Finset (Finset G) := by
  classical exact ((Finset.univ : Finset G).filter (· ∈ H)).differenceSetDevelopment

/-- Definitional unfolding of `AddSubgroup.cosets`. -/
lemma cosets_def (H : AddSubgroup G) :
    cosets H =
      (by classical exact ((Finset.univ : Finset G).filter (· ∈ H)).differenceSetDevelopment) :=
  by rfl

/-- Explicit expression for `AddSubgroup.cosets` using `[DecidablePred (· ∈ H)]`. -/
lemma cosets_eq (H : AddSubgroup G) [DecidablePred (· ∈ H)] :
    cosets H = ((Finset.univ : Finset G).filter (· ∈ H)).differenceSetDevelopment := by
  rw [cosets_def]; congr!

/-- Membership characterization for `AddSubgroup.cosets`: `C ∈ cosets H` iff there exists `g : G`
such that `x ∈ C ↔ x - g ∈ H` for all `x : G`. -/
lemma mem_cosets_iff {H : AddSubgroup G} {C : Finset G} :
    C ∈ cosets H ↔ ∃ g : G, ∀ x : G, x ∈ C ↔ x - g ∈ H := by
  classical
  rw [cosets_eq, Finset.mem_differenceSetDevelopment_iff]
  refine exists_congr fun g ↦ ?_
  rw [Finset.ext_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨fun hx ↦ by rcases h.mpr hx with ⟨y, hy, rfl⟩; simpa using hy,
      fun hxg ↦ h.mp ⟨x - g, hxg, sub_add_cancel x g⟩⟩,
    fun h ↦ ⟨fun ⟨y, hy, hyx⟩ ↦ h.mpr (by rw [← hyx, add_sub_cancel_right]; exact hy),
      fun hx ↦ ⟨x - g, h.mp hx, sub_add_cancel x g⟩⟩⟩

/-- The subgroup finset `Finset.univ.filter (· ∈ H)` belongs to `cosets H`. -/
lemma filter_mem_cosets (H : AddSubgroup G) [DecidablePred (· ∈ H)] :
    (Finset.univ.filter (· ∈ H)) ∈ cosets H :=
  mem_cosets_iff.mpr ⟨0, fun x ↦ by simp⟩

/-- Every coset `C ∈ cosets H` has cardinality `Nat.card H`. -/
lemma card_mem_cosets {H : AddSubgroup G} {C : Finset G} (hC : C ∈ cosets H) :
    C.card = Nat.card H := by
  classical
  rw [cosets_eq] at hC
  rcases Finset.mem_differenceSetDevelopment_iff.mp hC with ⟨g, rfl⟩
  rw [Finset.card_image_of_injective _ (add_left_injective g), card_filter_mem_subgroup H]

/-- Right translation preserves `AddSubgroup.cosets H`. -/
lemma image_add_right_mem_cosets {H : AddSubgroup G} {C : Finset G} (hC : C ∈ cosets H) (g : G) :
    C.image (· + g) ∈ cosets H := by
  rcases mem_cosets_iff.mp hC with ⟨g₀, hg₀⟩
  refine mem_cosets_iff.mpr ⟨g₀ + g, fun x ↦ ?_⟩
  rw [Finset.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
      rw [← hyx]; rw [hg₀ y] at hy
      exact (by abel : y + g - (g₀ + g) = y - g₀) ▸ hy,
    fun hx ↦ ⟨x - g, (hg₀ (x - g)).mpr
      ((by abel : x - g - g₀ = x - (g₀ + g)).symm ▸ hx), sub_add_cancel x g⟩⟩

/-- Two subgroups sharing a common coset must be equal. -/
lemma eq_of_mem_cosets_of_mem_cosets {H₁ H₂ : AddSubgroup G} {C : Finset G}
    (h₁ : C ∈ cosets H₁) (h₂ : C ∈ cosets H₂) : H₁ = H₂ := by
  rcases mem_cosets_iff.mp h₁ with ⟨g₁, hg₁⟩
  rcases mem_cosets_iff.mp h₂ with ⟨g₂, hg₂⟩
  have hg₁₂ : g₁ - g₂ ∈ H₂ :=
    (hg₂ g₁).mp ((hg₁ g₁).mpr (by rw [sub_self]; exact H₁.zero_mem))
  ext h
  rw [← add_sub_cancel_right h g₁, ← hg₁ (h + g₁), hg₂ (h + g₁),
    (by abel : h + g₁ - g₂ = (h + g₁ - g₁) + (g₁ - g₂))]
  exact H₂.add_mem_cancel_right hg₁₂

/-- For distinct points `a ≠ b`, the number of cosets `C ∈ cosets H` containing `{a, b}` is
`1` if `a - b ∈ H` and `0` otherwise. -/
lemma card_filter_subset_cosets (H : AddSubgroup G) [DecidablePred (· ∈ H)] {a b : G}
    (_hab : a ≠ b) :
    ((cosets H).filter fun C ↦ ({a, b} : Finset G) ⊆ C).card =
      if a - b ∈ H then 1 else 0 := by
  split_ifs with habH
  · let C₀ : Finset G := (Finset.univ.filter (· ∈ H)).image (· + b)
    have hC₀_mem : C₀ ∈ cosets H := by
      rw [cosets_eq]; exact Finset.mem_differenceSetDevelopment_iff.mpr ⟨b, rfl⟩
    have hC₀_sub : ({a, b} : Finset G) ⊆ C₀ := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hza | hzb
      · rw [hza]
        exact Finset.mem_image.mpr
          ⟨a - b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, habH⟩, sub_add_cancel a b⟩
      · rw [hzb]
        exact Finset.mem_image.mpr
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩, zero_add b⟩
    have hfilt : ((cosets H).filter fun C ↦ ({a, b} : Finset G) ⊆ C) = {C₀} := by
      ext C
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hC, hsub⟩ ↦ ?_, fun h ↦ h ▸ ⟨hC₀_mem, hC₀_sub⟩⟩
      rcases mem_cosets_iff.mp hC with ⟨g, hg⟩
      have hbg : b - g ∈ H :=
        (hg b).mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      ext x
      rw [hg x]
      simp only [C₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hxg ↦ ⟨x - b, (by abel : x - b = (x - g) - (b - g)) ▸ H.sub_mem hxg hbg,
          sub_add_cancel x b⟩,
        fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (by abel : y + b - g = y + (b - g)) ▸ H.add_mem hy hbg⟩
    rw [hfilt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro C hC hsub
    rcases mem_cosets_iff.mp hC with ⟨g, hg⟩
    have haH : a - g ∈ H := (hg a).mp (hsub (Finset.mem_insert_self a {b}))
    have hbH : b - g ∈ H :=
      (hg b).mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
    exact habH ((by abel : a - b = (a - g) - (b - g)) ▸ H.sub_mem haH hbH)

/-- If a subgroup `H` has zero element sum and `Nat.card H` annihilates `G`, then every coset
`C ∈ cosets H` has zero element sum. -/
lemma sum_mem_cosets_eq_zero {H : AddSubgroup G}
    (hsum : ((by classical exact ∑ x : H, (x : G)) : G) = 0)
    (htors : ∀ g : G, Nat.card H • g = 0) {C : Finset G} (hC : C ∈ cosets H) :
    ∑ x ∈ C, x = 0 := by
  classical
  rw [cosets_eq] at hC
  rcases Finset.mem_differenceSetDevelopment_iff.mp hC with ⟨g, rfl⟩
  have hsum' : ∑ x : H, (x : G) = 0 := by convert hsum
  have hHfin : ∑ x ∈ (Finset.univ : Finset G).filter (· ∈ H), x = 0 := by
    rw [← Finset.sum_coe_sort ((Finset.univ : Finset G).filter (· ∈ H))]
    let e : ↥((Finset.univ : Finset G).filter (· ∈ H)) ≃ H :=
      ⟨fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩,
       fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩, fun _ ↦ rfl, fun _
           ↦ rfl⟩
    exact (Fintype.sum_equiv e _ (fun x : H ↦ (x : G)) (fun _ ↦ rfl)).trans hsum'
  rw [Finset.sum_image_add_right, hHfin, zero_add, card_filter_mem_subgroup H, htors g]

private lemma card_filter_image_add_pair (B : Finset G) {a b : G} (hab : a ≠ b) :
    ((Finset.univ : Finset G).filter fun g ↦ ({a, b} : Finset G) ⊆ B.image (· + g)).card =
      B.diffMultiset.count (a - b) := by
  rw [Finset.count_diffMultiset_of_ne B (sub_ne_zero.mpr hab)]
  refine Finset.card_bij (fun g _ ↦ (a - g, b - g)) ?_
    (fun _ _ _ _ heq ↦ sub_right_inj.mp (Prod.mk.inj heq).1) ?_
  · intro g hg
    rw [Finset.mem_filter] at hg
    rcases Finset.mem_image.mp (hg.2 (Finset.mem_insert_self a {b})) with ⟨x, hx, hxa⟩
    rcases Finset.mem_image.mp
      (hg.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) with ⟨y, hy, hyb⟩
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨by rwa [← hxa, add_sub_cancel_right], by rwa [← hyb, add_sub_cancel_right]⟩, ?_⟩
    dsimp only; abel
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    dsimp only at hp
    refine ⟨a - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ ?_⟩,
      Prod.ext (sub_sub_cancel a x) ?_⟩
    · rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hza | hzb
      · rw [hza]; exact Finset.mem_image.mpr ⟨x, hp.1.1, by abel⟩
      · rw [hzb]; exact Finset.mem_image.mpr ⟨y, hp.1.2, by
          calc
            y + (a - x) = a - (x - y) := by abel
            _ = a - (a - b) := by rw [hp.2]
            _ = b := by abel⟩
    · calc
        b - (a - x) = x - (a - b) := by abel
        _ = x - (x - y) := by rw [hp.2]
        _ = y := by abel

end Cosets

section IndexedDevelopment

/-- Index carrier for the indexed partial-spread development of an `ι`-indexed base family with
partial spread `ℋ` and multiplicity `l`: `(ι × G) ⊕ (Fin l × ↥(ℋ.biUnion cosets))`. -/
noncomputable abbrev PartialSpreadDevIndex (ι : Type*) (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (ℋ : Finset (AddSubgroup G)) (l : ℕ) : Type _ :=
  (ι × G) ⊕ (Fin l × ↥(ℋ.biUnion cosets))

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Explicit indexed block family developing `B : ι → Finset G` under `G`-translations together
with `l` copies of the cosets of all subgroups `H ∈ ℋ`. -/
noncomputable def partialSpreadDevelopment {ι : Type*} (B : ι → Finset G)
    (ℋ : Finset (AddSubgroup G)) (l : ℕ) : PartialSpreadDevIndex ι G ℋ l → Finset G
  | Sum.inl (i, g) => (B i).image (· + g)
  | Sum.inr (_, C) => C.val

/-- Evaluation of `AddSubgroup.partialSpreadDevelopment` on a translated base-block index. -/
@[simp, grind =]
lemma partialSpreadDevelopment_inl {ι : Type*} (B : ι → Finset G) (ℋ : Finset (AddSubgroup G))
    (l : ℕ) (i : ι) (g : G) :
    partialSpreadDevelopment B ℋ l (Sum.inl (i, g)) = (B i).image (· + g) := by rfl

/-- Evaluation of `AddSubgroup.partialSpreadDevelopment` on a spread-coset index. -/
@[simp, grind =]
lemma partialSpreadDevelopment_inr {ι : Type*} (B : ι → Finset G) (ℋ : Finset (AddSubgroup G))
    (l : ℕ) (j : Fin l) (C : ↥(ℋ.biUnion cosets)) :
    partialSpreadDevelopment B ℋ l (Sum.inr (j, C)) = C.val := by rfl

private lemma image_add_mem_biUnion_cosets {ℋ : Finset (AddSubgroup G)} {C : Finset G}
    (hC : C ∈ ℋ.biUnion cosets) (g : G) : C.image (· + g) ∈ ℋ.biUnion cosets := by
  rcases Finset.mem_biUnion.mp hC with ⟨H, hH, hCH⟩
  exact Finset.mem_biUnion.mpr ⟨H, hH, image_add_right_mem_cosets hCH g⟩

/-- Every indexed partial-spread development `partialSpreadDevelopment B ℋ l` is `G`-regular. -/
theorem isGroupRegular_partialSpreadDevelopment {ι : Type*} (B : ι → Finset G)
    (ℋ : Finset (AddSubgroup G)) (l : ℕ) :
    BlockIncidence.IsGroupRegular G (partialSpreadDevelopment B ℋ l) := by
  rw [BlockIncidence.isGroupRegular_iff]
  intro g₀
  let σ₁ : Equiv.Perm (ι × G) :=
    ⟨fun p ↦ (p.1, p.2 + g₀), fun p ↦ (p.1, p.2 - g₀),
     fun p ↦ Prod.ext rfl (add_sub_cancel_right p.2 g₀),
     fun p ↦ Prod.ext rfl (sub_add_cancel p.2 g₀)⟩
  let σ₂ : Equiv.Perm (Fin l × ↥(ℋ.biUnion cosets)) :=
    ⟨fun p ↦ (p.1, ⟨p.2.val.image (· + g₀), image_add_mem_biUnion_cosets p.2.property g₀⟩),
     fun p ↦ (p.1, ⟨p.2.val.image (· + (-g₀)), image_add_mem_biUnion_cosets p.2.property (-g₀)⟩),
     fun p ↦ Prod.ext rfl (Subtype.ext (by ext x; simp)),
     fun p ↦ Prod.ext rfl (Subtype.ext (by ext x; simp))⟩
  refine ⟨Equiv.sumCongr σ₁ σ₂, ?_⟩
  rintro (⟨i, g⟩ | ⟨j, C⟩)
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, σ₁, partialSpreadDevelopment_inl]
    ext x; simp [add_assoc]
  · simp [Equiv.sumCongr_apply, σ₂]

private lemma pairwiseDisjoint_cosets (ℋ : Finset (AddSubgroup G)) :
    (ℋ : Set (AddSubgroup G)).PairwiseDisjoint cosets := by
  intro H₁ _ H₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  exact fun _ h₁ h₂ ↦ hne (eq_of_mem_cosets_of_mem_cosets h₁ h₂)

omit [Fintype G] in
private lemma count_bind_map_univ {ι : Type*} [Fintype ι] (B : ι → Finset G) (d : G) :
    (((Finset.univ : Finset ι).val.map B).bind Finset.diffMultiset).count d =
      ∑ i : ι, (B i).diffMultiset.count d := by
  rw [Multiset.count_bind, Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl

private lemma card_filter_sum_eq {α β : Type*} [Fintype α] [Fintype β] (p : α ⊕ β → Prop)
    [DecidablePred p] :
    ((Finset.univ : Finset (α ⊕ β)).filter p).card =
      ((Finset.univ : Finset α).filter (p ∘ Sum.inl)).card +
        ((Finset.univ : Finset β).filter (p ∘ Sum.inr)).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype]
  let e : {x : α ⊕ β // p x} ≃ {a : α // p (Sum.inl a)} ⊕ {b : β // p (Sum.inr b)} :=
    ⟨fun ⟨x, hx⟩ ↦ match x with | Sum.inl a => Sum.inl ⟨a, hx⟩ | Sum.inr b => Sum.inr ⟨b, hx⟩,
     fun y ↦ match y with | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩ | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩,
     fun ⟨x, _⟩ ↦ by cases x <;> rfl, fun y ↦ by rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sum]; rfl

private lemma card_filter_prod_snd_eq {α β : Type*} [Fintype α] [Fintype β] (q : β → Prop)
    [DecidablePred q] :
    ((Finset.univ : Finset (α × β)).filter fun p ↦ q p.2).card =
      Fintype.card α * ((Finset.univ : Finset β).filter q).card := by
  have heq : ((Finset.univ : Finset (α × β)).filter fun p ↦ q p.2) =
      (Finset.univ : Finset α) ×ˢ ((Finset.univ : Finset β).filter q) := by ext ⟨a, b⟩; simp
  rw [heq, Finset.card_product, Finset.card_univ]

private lemma card_filter_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β] (p : α × β → Prop)
    [DecidablePred p] :
    ((Finset.univ : Finset (α × β)).filter p).card =
      ∑ a : α, ((Finset.univ : Finset β).filter fun b ↦ p (a, b)).card := by
  rw [← Fintype.card_subtype]
  let e : {x : α × β // p x} ≃ Σ a : α, {b : β // p (a, b)} :=
    ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, ⟨b, h⟩⟩, fun ⟨a, ⟨b, h⟩⟩ ↦ ⟨(a, b), h⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.card_subtype _

/-- **Indexed Partial-Spread Development Theorem**: if `Finset.univ.val.map B` is a
`(G, ℋ, k, l)`-partial-spread difference family and `ℋ` is a uniform partial spread of type
`{k^s}`, then `partialSpreadDevelopment B ℋ l` is a `(Fintype.card G, k, l)`-BIBD. -/
theorem IsPartialSpreadDF.isBIBD_partialSpreadDevelopment {ι : Type*} [Fintype ι]
    {B : ι → Finset G} {ℋ : Finset (AddSubgroup G)} {k l s : ℕ}
    (hℱ : IsPartialSpreadDF ((Finset.univ : Finset ι).val.map B) ℋ k l)
    (hℋ : IsUniformPartialSpread ℋ k s) :
    BlockIncidence.IsBIBD (partialSpreadDevelopment B ℋ l) (Fintype.card G) k l := by
  classical
  rw [BlockIncidence.isBIBD_iff]
  refine ⟨rfl, hℱ.pos, ?_, fun T hT ↦ ?_⟩
  · rintro (⟨i, g⟩ | ⟨j, C⟩)
    · rw [partialSpreadDevelopment_inl, Finset.card_image_of_injective _ (add_left_injective g)]
      exact hℱ.card_block (Multiset.mem_map_of_mem B (Finset.mem_univ i))
    · rw [partialSpreadDevelopment_inr]
      rcases Finset.mem_biUnion.mp C.property with ⟨H, hH, hCH⟩
      rw [card_mem_cosets hCH, hℋ.natCard_eq hH]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT
    rw [card_filter_sum_eq]
    have hlhs1 :
        ((Finset.univ : Finset (ι × G)).filter
            ((fun idx ↦ ({a, b} : Finset G) ⊆ partialSpreadDevelopment B ℋ l idx) ∘ Sum.inl)).card =
          (((Finset.univ : Finset ι).val.map B).bind Finset.diffMultiset).count (a - b) := by
      rw [card_filter_prod_eq_sum, count_bind_map_univ]
      exact Finset.sum_congr rfl fun i _ ↦ card_filter_image_add_pair (B i) hab
    have hsub_card :
        ((Finset.univ : Finset ↥(ℋ.biUnion cosets)).filter fun C ↦
            ({a, b} : Finset G) ⊆ C.val).card =
          ((ℋ.biUnion cosets).filter fun C ↦ ({a, b} : Finset G) ⊆ C).card :=
      Finset.card_bij (fun C _ ↦ C.val)
        (fun C hC ↦ Finset.mem_filter.mpr ⟨C.property, (Finset.mem_filter.mp hC).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun C hC ↦
          ⟨⟨C, (Finset.mem_filter.mp hC).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hC).2⟩, rfl⟩
    have hlhs2 :
        ((Finset.univ : Finset (Fin l × ↥(ℋ.biUnion cosets))).filter
            ((fun idx ↦ ({a, b} : Finset G) ⊆ partialSpreadDevelopment B ℋ l idx) ∘ Sum.inr)).card =
          l * ∑ H ∈ ℋ, if a - b ∈ H then 1 else 0 := by
      have hprod := card_filter_prod_snd_eq (α := Fin l) (β := ↥(ℋ.biUnion cosets))
        (fun C ↦ ({a, b} : Finset G) ⊆ C.val)
      change ((Finset.univ : Finset (Fin l × ↥(ℋ.biUnion cosets))).filter fun p ↦
          ({a, b} : Finset G) ⊆ p.2.val).card = _
      rw [hprod, Fintype.card_fin, hsub_card, Finset.filter_biUnion,
        Finset.card_biUnion (fun H₁ h₁ H₂ h₂ hne ↦ (pairwiseDisjoint_cosets ℋ h₁ h₂ hne).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      exact congrArg (l * ·) (Finset.sum_congr rfl fun H _ ↦ card_filter_subset_cosets H hab)
    rw [hlhs1, hlhs2]
    by_cases hex : ∃ H ∈ ℋ, a - b ∈ H
    · rcases hex with ⟨H₀, hH₀, habH₀⟩
      rw [hℱ.count_bind_diffMultiset_of_mem hH₀ habH₀, zero_add]
      have hsum1 : (∑ H ∈ ℋ, if a - b ∈ H then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single H₀]
        · exact ite_eq_left_iff.mpr fun h ↦ (h habH₀).elim
        · exact fun H hH hne ↦ ite_eq_right_iff.mpr fun habH ↦
            (hne (hℱ.isPartialSpread.eq_of_mem_of_mem_of_ne_zero
              hH hH₀ habH habH₀ (sub_ne_zero.mpr hab))).elim
        · exact fun hnot ↦ (hnot hH₀).elim
      rw [hsum1, mul_one]
    · push Not at hex
      rw [hℱ.count_bind_diffMultiset_of_forall_notMem hex]
      have hsum0 : (∑ H ∈ ℋ, if a - b ∈ H then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun H hH ↦ ite_eq_right_iff.mpr fun hm ↦ (hex H hH hm).elim
      rw [hsum0, mul_zero, add_zero]

/-- **Indexed Super-Regular Development Theorem**: if `Finset.univ.val.map B` is an additive
partial-spread difference family with uniform partial spread `ℋ` of type `{k^s}` and `k`
annihilates `G`, then `partialSpreadDevelopment B ℋ l` is `G`-super-regular. -/
theorem IsAdditivePartialSpreadDF.isSuperRegular_partialSpreadDevelopment {ι : Type*} [Fintype ι]
    {B : ι → Finset G} {ℋ : Finset (AddSubgroup G)} {k l s : ℕ}
    (hℱ : IsAdditivePartialSpreadDF ((Finset.univ : Finset ι).val.map B) ℋ k l)
    (hℋ : IsUniformPartialSpread ℋ k s) (htors : ∀ g : G, k • g = 0) :
    BlockIncidence.IsSuperRegular G (partialSpreadDevelopment B ℋ l) := by
  refine ⟨isGroupRegular_partialSpreadDevelopment B ℋ l,
    BlockIncidence.isZeroSumBlocks_iff.mpr ?_⟩
  rintro (⟨i, g⟩ | ⟨j, C⟩)
  · have hmem := Multiset.mem_map_of_mem B (Finset.mem_univ i)
    rw [partialSpreadDevelopment_inl, Finset.sum_image_add_right, hℱ.sum_eq_zero hmem, zero_add,
      hℱ.isPartialSpreadDF.card_block hmem, htors g]
  · rw [partialSpreadDevelopment_inr]
    rcases Finset.mem_biUnion.mp C.property with ⟨H, hH, hCH⟩
    exact sum_mem_cosets_eq_zero (hℱ.sum_subgroup_eq_zero hH)
      (fun g ↦ by rw [hℋ.natCard_eq hH]; exact htors g) hCH

/-- Specialization of `isBIBD_partialSpreadDevelopment` to a relative difference family over a
subgroup `H` of order `k`. -/
theorem IsRelativeDF.isBIBD_partialSpreadDevelopment {ι : Type*} [Fintype ι]
    {B : ι → Finset G} {H : AddSubgroup G} {k l : ℕ}
    (hℱ : IsRelativeDF ((Finset.univ : Finset ι).val.map B) H k l) (hH : Nat.card H = k) :
    BlockIncidence.IsBIBD (partialSpreadDevelopment B {H} l) (Fintype.card G) k l :=
  (isRelativeDF_iff.mp hℱ).isBIBD_partialSpreadDevelopment
    (isUniformPartialSpread_iff.mpr ⟨isPartialSpread_singleton H, Finset.card_singleton H,
      fun _ hK ↦ (Finset.mem_singleton.mp hK) ▸ hH⟩)

/-- Specialization of `isSuperRegular_partialSpreadDevelopment` to an additive relative difference
family over a zero-sum subgroup `H` of order `k`. -/
theorem IsAdditiveRelativeDF.isSuperRegular_partialSpreadDevelopment {ι : Type*} [Fintype ι]
    {B : ι → Finset G} {H : AddSubgroup G} {k l : ℕ}
    (hℱ : IsAdditiveRelativeDF ((Finset.univ : Finset ι).val.map B) H k l) (hH : Nat.card H = k)
    (hsumH : ((by classical exact ∑ x : H, (x : G)) : G) = 0) (htors : ∀ g : G, k • g = 0) :
    BlockIncidence.IsSuperRegular G (partialSpreadDevelopment B {H} l) :=
  (isAdditivePartialSpreadDF_singleton_iff.mpr ⟨hℱ, hsumH⟩).isSuperRegular_partialSpreadDevelopment
    (isUniformPartialSpread_iff.mpr ⟨isPartialSpread_singleton H, Finset.card_singleton H,
      fun _ hK ↦ (Finset.mem_singleton.mp hK) ▸ hH⟩) htors

end IndexedDevelopment

section OrbitHelpers

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma image_add_comp (B : Finset G) (g₁ g₂ : G) :
    (B.image (· + g₁)).image (· + g₂) = B.image (· + (g₁ + g₂)) := by
  ext x; simp only [Finset.mem_image]; constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, (add_assoc y g₁ g₂).symm⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y + g₁, ⟨y, hy, rfl⟩, add_assoc y g₁ g₂⟩

private lemma image_add_zero (B : Finset G) : B.image (· + (0 : G)) = B := by ext x; simp

private def blockAddStabilizer (B : Finset G) : AddSubgroup G where
  carrier := {g : G | B.image (· + g) = B}
  zero_mem' := image_add_zero B
  add_mem' {g₁ g₂} h₁ h₂ := by
    change B.image (· + (g₁ + g₂)) = B; rw [← image_add_comp, h₁, h₂]
  neg_mem' {g} hg := by
    change B.image (· + (-g)) = B
    calc
      B.image (· + (-g)) = (B.image (· + g)).image (· + (-g)) := by rw [hg]
      _ = B := by rw [image_add_comp, add_neg_cancel, image_add_zero]

private lemma mem_blockAddStabilizer_iff {B : Finset G} {g : G} :
    g ∈ blockAddStabilizer B ↔ B.image (· + g) = B := Iff.rfl

private lemma blockAddStabilizer_image_add_right (B : Finset G) (g₀ : G) :
    blockAddStabilizer (B.image (· + g₀)) = blockAddStabilizer B := by
  ext g; simp only [mem_blockAddStabilizer_iff]
  rw [image_add_comp, add_comm g₀ g, ← image_add_comp]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hinj := congrArg (fun S : Finset G ↦ S.image (· + (-g₀))) h
  simpa only [image_add_comp, add_assoc, add_neg_cancel, add_zero, Finset.image_id'] using hinj

private lemma card_addStabilizer_eq_one_of_stabilizer_eq_bot {B : Finset G} (hB : B.Nonempty)
    (hbot : blockAddStabilizer B = ⊥) : B.addStabilizer.card = 1 := by
  have heq : B.addStabilizer = {0} := by
    ext g
    rw [Finset.mem_addStabilizer_iff hB, Finset.mem_singleton]
    have hvadd : g +ᵥ B = B.image (· + g) := by
      ext x; simp only [Finset.mem_vadd_finset, vadd_eq_add, Finset.mem_image]
      exact exists_congr fun y ↦ and_congr_right fun _ ↦ by rw [add_comm]
    rw [hvadd, ← mem_blockAddStabilizer_iff, hbot, mem_bot]
  rw [heq, Finset.card_singleton]

private lemma differenceSetDevelopment_eq_or_disjoint [Fintype G] (B₁ B₂ : Finset G) :
    B₁.differenceSetDevelopment = B₂.differenceSetDevelopment ∨
      Disjoint B₁.differenceSetDevelopment B₂.differenceSetDevelopment := by
  by_cases hdisj : Disjoint B₁.differenceSetDevelopment B₂.differenceSetDevelopment
  · exact Or.inr hdisj
  · left
    obtain ⟨β, hβ₁, hβ₂⟩ := Finset.not_disjoint_iff.mp hdisj
    rcases Finset.mem_differenceSetDevelopment_iff.mp hβ₁ with ⟨g₁, rfl⟩
    rcases Finset.mem_differenceSetDevelopment_iff.mp hβ₂ with ⟨g₂, heq⟩
    ext γ; simp only [Finset.mem_differenceSetDevelopment_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g₂ + (g - g₁),
        by rw [← hg, ← image_add_comp, heq, image_add_comp, add_sub_cancel]⟩,
      fun ⟨g, hg⟩ ↦ ⟨g₁ + (g - g₂),
        by rw [← hg, ← image_add_comp, ← heq, image_add_comp, add_sub_cancel]⟩⟩

end OrbitHelpers

section SimpleDevelopment

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Simple `Finset` development of an ordinary difference family `ℱ : Finset (Finset G)`, formed
as the union of `B.differenceSetDevelopment` over `B ∈ ℱ`. -/
def simpleOrdinaryDevelopment (ℱ : Finset (Finset G)) : Finset (Finset G) :=
  ℱ.biUnion Finset.differenceSetDevelopment

/-- Definitional unfolding of `AddSubgroup.simpleOrdinaryDevelopment`. -/
lemma simpleOrdinaryDevelopment_def (ℱ : Finset (Finset G)) :
    simpleOrdinaryDevelopment ℱ = ℱ.biUnion Finset.differenceSetDevelopment := by rfl

/-- Membership characterization for `AddSubgroup.simpleOrdinaryDevelopment`. -/
@[simp, grind =]
lemma mem_simpleOrdinaryDevelopment_iff {ℱ : Finset (Finset G)} {β : Finset G} :
    β ∈ simpleOrdinaryDevelopment ℱ ↔ ∃ B ∈ ℱ, ∃ g : G, B.image (· + g) = β := by
  simp [simpleOrdinaryDevelopment_def, Finset.mem_differenceSetDevelopment_iff]

/-- Every `simpleOrdinaryDevelopment ℱ` is `G`-regular. -/
theorem isGroupRegular_simpleOrdinaryDevelopment (ℱ : Finset (Finset G)) :
    (simpleOrdinaryDevelopment ℱ).IsGroupRegular G := by
  rw [Finset.isGroupRegular_iff]
  intro β hβ g₀
  rcases mem_simpleOrdinaryDevelopment_iff.mp hβ with ⟨B, hB, g, rfl⟩
  exact mem_simpleOrdinaryDevelopment_iff.mpr ⟨B, hB, g + g₀, (image_add_comp B g g₀).symm⟩

/-- Simple `Finset` development of a partial-spread difference family `(ℱ, ℋ)`, formed as the
union of `B.differenceSetDevelopment` (`B ∈ ℱ`) and `cosets H` (`H ∈ ℋ`). -/
noncomputable def simplePartialSpreadDevelopment (ℱ : Finset (Finset G))
    (ℋ : Finset (AddSubgroup G)) : Finset (Finset G) :=
  (ℱ.biUnion Finset.differenceSetDevelopment) ∪ (ℋ.biUnion cosets)

/-- Definitional unfolding of `AddSubgroup.simplePartialSpreadDevelopment`. -/
lemma simplePartialSpreadDevelopment_def (ℱ : Finset (Finset G)) (ℋ : Finset (AddSubgroup G)) :
    simplePartialSpreadDevelopment ℱ ℋ =
      (ℱ.biUnion Finset.differenceSetDevelopment) ∪ (ℋ.biUnion cosets) := by rfl

/-- Membership characterization for `AddSubgroup.simplePartialSpreadDevelopment`. -/
@[simp, grind =]
lemma mem_simplePartialSpreadDevelopment_iff {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {β : Finset G} :
    β ∈ simplePartialSpreadDevelopment ℱ ℋ ↔
      (∃ B ∈ ℱ, ∃ g : G, B.image (· + g) = β) ∨ ∃ H ∈ ℋ, β ∈ cosets H := by
  simp [simplePartialSpreadDevelopment_def, Finset.mem_differenceSetDevelopment_iff]

/-- Every `simplePartialSpreadDevelopment ℱ ℋ` is `G`-regular. -/
theorem isGroupRegular_simplePartialSpreadDevelopment (ℱ : Finset (Finset G))
    (ℋ : Finset (AddSubgroup G)) :
    (simplePartialSpreadDevelopment ℱ ℋ).IsGroupRegular G := by
  rw [Finset.isGroupRegular_iff]
  intro β hβ g₀
  rcases mem_simplePartialSpreadDevelopment_iff.mp hβ with (⟨B, hB, g, rfl⟩ | ⟨H, hH, hβH⟩)
  · exact mem_simplePartialSpreadDevelopment_iff.mpr
      (Or.inl ⟨B, hB, g + g₀, (image_add_comp B g g₀).symm⟩)
  · exact mem_simplePartialSpreadDevelopment_iff.mpr
      (Or.inr ⟨H, hH, image_add_right_mem_cosets hβH g₀⟩)

private lemma count_bind_le_one_of_eq_one {ℱ : Finset (Finset G)} {ℋ : Finset (AddSubgroup G)}
    {k : ℕ} (hℱ : IsSimplePartialSpreadDF ℱ ℋ k 1) (d : G) :
    (ℱ.val.bind Finset.diffMultiset).count d ≤ 1 := by
  by_cases hex : ∃ H ∈ ℋ, d ∈ H
  · rcases hex with ⟨H, hH, hdH⟩
    rw [hℱ.isPartialSpreadDF.count_bind_diffMultiset_of_mem hH hdH]; exact Nat.zero_le 1
  · push Not at hex
    rw [hℱ.isPartialSpreadDF.count_bind_diffMultiset_of_forall_notMem hex]

private lemma image_add_inj_of_isSimplePartialSpreadDF {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k : ℕ} (hℱ : IsSimplePartialSpreadDF ℱ ℋ k 1) (hk : 2 ≤ k)
    {B : Finset G} (hB : B ∈ ℱ) {g₁ g₂ : G} (heq : B.image (· + g₁) = B.image (· + g₂)) :
    g₁ = g₂ := by
  by_contra hne
  set g := g₁ - g₂
  have hg0 : g ≠ 0 := sub_ne_zero.mpr hne
  have hstab : B.image (· + g) = B := by
    have hinj := congrArg (fun S : Finset G ↦ S.image (· + (-g₂))) heq
    rwa [image_add_comp, image_add_comp, add_neg_cancel, image_add_zero, ← sub_eq_add_neg] at hinj
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hℱ.card_block hB]; omega)
  have hxg : x + g ∈ B := hstab ▸ Finset.mem_image_of_mem (· + g) hx
  have hxgg : x + g + g ∈ B := hstab ▸ Finset.mem_image_of_mem (· + g) hxg
  have hp_ne : (x + g, x) ≠ (x + g + g, x + g) := fun h ↦
    hg0 (add_left_cancel (a := x) (by simpa using (Prod.mk.inj h).2.symm))
  have hsub : ({(x + g, x), (x + g + g, x + g)} : Finset (G × G)) ⊆
      (B ×ˢ B).filter fun p ↦ p.1 - p.2 = g := fun p hp ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxg, hx⟩, add_sub_cancel_left x g⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hxgg, hxg⟩, add_sub_cancel_left (x + g) g⟩
  have hge2 : 2 ≤ B.diffMultiset.count g := by
    rw [Finset.count_diffMultiset_of_ne B hg0]
    exact (Finset.card_pair hp_ne).symm ▸ Finset.card_le_card hsub
  have hbind_ge2 : 2 ≤ (ℱ.val.bind Finset.diffMultiset).count g := by
    rw [Multiset.count_bind]
    exact le_trans hge2 (Multiset.le_sum_of_mem
      (Multiset.mem_map_of_mem (fun A : Finset G ↦ A.diffMultiset.count g) hB))
  exact absurd (le_trans hbind_ge2 (count_bind_le_one_of_eq_one hℱ g)) (by omega)

private lemma eq_of_image_add_eq_of_isSimplePartialSpreadDF {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k : ℕ} (hℱ : IsSimplePartialSpreadDF ℱ ℋ k 1) (hk : 2 ≤ k)
    {B₁ B₂ : Finset G} (hB₁ : B₁ ∈ ℱ) (hB₂ : B₂ ∈ ℱ) {g₁ g₂ : G}
    (heq : B₁.image (· + g₁) = B₂.image (· + g₂)) : B₁ = B₂ := by
  by_contra hne
  have hB₂_eq : B₂ = B₁.image (· + (g₁ - g₂)) := by
    have hinj := congrArg (fun S : Finset G ↦ S.image (· + (-g₂))) heq
    rw [image_add_comp, image_add_comp, add_neg_cancel, image_add_zero, ← sub_eq_add_neg] at hinj
    exact hinj.symm
  have hdiff_eq : B₂.diffMultiset = B₁.diffMultiset := by
    rw [hB₂_eq, Finset.diffMultiset_image_add_right]
  have hpos : 0 < B₁.diffMultiset.card := by
    rw [Finset.card_diffMultiset, hℱ.card_block hB₁]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨d, hd⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  have hd1 : 1 ≤ B₁.diffMultiset.count d := Multiset.count_pos.mpr hd
  have hsplit : ℱ.val = B₁ ::ₘ B₂ ::ₘ (ℱ.val.erase B₁).erase B₂ := by
    rw [Multiset.cons_erase ((Multiset.mem_erase_of_ne (Ne.symm hne)).mpr hB₂),
      Multiset.cons_erase hB₁]
  have hbind_ge : 2 ≤ (ℱ.val.bind Finset.diffMultiset).count d := by
    have hceq := congrArg (fun M : Multiset (Finset G) ↦ (M.bind Finset.diffMultiset).count d)
      hsplit
    rw [hceq, Multiset.cons_bind, Multiset.cons_bind, Multiset.count_add, Multiset.count_add,
      hdiff_eq]; omega
  exact absurd (le_trans hbind_ge (count_bind_le_one_of_eq_one hℱ d)) (by omega)

private lemma image_add_notMem_cosets_of_isSimplePartialSpreadDF {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k : ℕ} (hℱ : IsSimplePartialSpreadDF ℱ ℋ k 1) (hk : 2 ≤ k)
    {B : Finset G} (hB : B ∈ ℱ) {H : AddSubgroup G} (hH : H ∈ ℋ) (g : G) :
    B.image (· + g) ∉ cosets H := by
  intro hmem
  rcases mem_cosets_iff.mp hmem with ⟨g₀, hg₀⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [hℱ.card_block hB]; omega)
  have hxH : x + g - g₀ ∈ H := (hg₀ (x + g)).mp (Finset.mem_image_of_mem _ hx)
  have hyH : y + g - g₀ ∈ H := (hg₀ (y + g)).mp (Finset.mem_image_of_mem _ hy)
  exact hxy (hℱ.eq_of_sub_mem hB hH hx hy
    ((by abel : x - y = (x + g - g₀) - (y + g - g₀)) ▸ H.sub_mem hxH hyH))

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
private lemma val_attach_map_eq (ℱ : Finset (Finset G)) :
    (Finset.univ : Finset ↥ℱ).val.map Subtype.val = ℱ.val :=
  congrArg Finset.val (Finset.attach_map_val (s := ℱ))

/-- **Simple Ordinary Development Theorem**: if `ℱ` is a simple `(G, k, 1)`-ordinary difference
family with `2 ≤ k`, then `simpleOrdinaryDevelopment ℱ` is a `(Fintype.card G, k, 1)`-BIBD. -/
theorem IsSimpleOrdinaryDF.isBIBD_simpleOrdinaryDevelopment {ℱ : Finset (Finset G)} {k : ℕ}
    (hℱ : IsSimpleOrdinaryDF ℱ k 1) (hk : 2 ≤ k) :
    (simpleOrdinaryDevelopment ℱ).IsBIBD (Fintype.card G) k 1 := by
  have hps : IsSimplePartialSpreadDF ℱ {⊥} k 1 := isSimpleOrdinaryDF_iff.mp hℱ
  have heq : simpleOrdinaryDevelopment ℱ =
      Finset.univ.biUnion (fun B : ↥ℱ ↦ B.val.differenceSetDevelopment) := by
    ext β
    rw [simpleOrdinaryDevelopment_def, Finset.mem_biUnion, Finset.mem_biUnion]
    exact ⟨fun ⟨B, hB, hβ⟩ ↦ ⟨⟨B, hB⟩, Finset.mem_univ _, hβ⟩, fun ⟨B, _, hβ⟩ ↦ ⟨B.val,
        B.property, hβ⟩⟩
  rw [heq]
  refine Finset.isBIBD_biUnion_differenceSetDevelopment (fun B : ↥ℱ ↦ B.val)
    rfl Nat.zero_lt_one Nat.zero_lt_one (fun B ↦ hps.card_block B.property) (fun B ↦ ?_) ?_ ?_
  · have hne : B.val.Nonempty := Finset.card_pos.mp (by rw [hps.card_block B.property]; omega)
    refine card_addStabilizer_eq_one_of_stabilizer_eq_bot hne (eq_bot_iff.mpr fun g hg ↦ ?_)
    rw [mem_bot]
    exact image_add_inj_of_isSimplePartialSpreadDF hps hk B.property
      ((mem_blockAddStabilizer_iff.mp hg).trans (image_add_zero B.val).symm)
  · intro B₁ _ B₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro β h₁ h₂
    rcases Finset.mem_differenceSetDevelopment_iff.mp h₁ with ⟨g₁, rfl⟩
    rcases Finset.mem_differenceSetDevelopment_iff.mp h₂ with ⟨g₂, heq'⟩
    exact hne (Subtype.ext
      (eq_of_image_add_eq_of_isSimplePartialSpreadDF hps hk B₁.property B₂.property heq'.symm))
  · intro d hd
    have hsum : ∑ B : ↥ℱ, Finset.addDiffCount B.val B.val d =
        (ℱ.val.bind Finset.diffMultiset).count d := by
      rw [← val_attach_map_eq ℱ, count_bind_map_univ]
      exact Finset.sum_congr rfl fun B _ ↦
        (Finset.count_diffMultiset_of_ne_eq_addDiffCount B.val hd).symm
    rw [hsum, mul_one]
    exact hps.isPartialSpreadDF.count_bind_diffMultiset_of_forall_notMem fun H hH hmem ↦
      hd (mem_bot.mp ((Finset.mem_singleton.mp hH) ▸ hmem))

/-- If `ℱ` is a simple `(G, k, 1)`-ordinary difference family of zero-sum blocks and `k`
annihilates `G`, then `simpleOrdinaryDevelopment ℱ` is `G`-super-regular. -/
theorem IsSimpleOrdinaryDF.isSuperRegular_simpleOrdinaryDevelopment {ℱ : Finset (Finset G)}
    {k : ℕ} (hℱ : IsSimpleOrdinaryDF ℱ k 1) (hsum : ∀ B ∈ ℱ, ∑ x ∈ B, x = 0)
    (htors : ∀ g : G, k • g = 0) :
    (simpleOrdinaryDevelopment ℱ).IsSuperRegular G := by
  refine ⟨isGroupRegular_simpleOrdinaryDevelopment ℱ, Finset.isZeroSumBlocks_iff.mpr ?_⟩
  intro β hβ
  rcases mem_simpleOrdinaryDevelopment_iff.mp hβ with ⟨B, hB, g, rfl⟩
  rw [Finset.sum_image_add_right, hsum B hB, zero_add,
    (isSimpleOrdinaryDF_iff.mp hℱ).card_block hB, htors g]

/-- **Simple Partial-Spread Development Theorem**: if `ℱ` is a simple `(G, ℋ, k, 1)`-partial-spread
difference family with uniform partial spread `ℋ` of type `{k^s}` and `2 ≤ k`, then
`simplePartialSpreadDevelopment ℱ ℋ` is a `(Fintype.card G, k, 1)`-BIBD. -/
theorem IsSimplePartialSpreadDF.isBIBD_simplePartialSpreadDevelopment {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k s : ℕ} (hℱ : IsSimplePartialSpreadDF ℱ ℋ k 1)
    (hℋ : IsUniformPartialSpread ℋ k s) (hk : 2 ≤ k) :
    (simplePartialSpreadDevelopment ℱ ℋ).IsBIBD (Fintype.card G) k 1 := by
  have hps : IsPartialSpreadDF ((Finset.univ : Finset ↥ℱ).val.map Subtype.val) ℋ k 1 := by
    rw [val_attach_map_eq]; exact isSimplePartialSpreadDF_iff.mp hℱ
  have hbibd := hps.isBIBD_partialSpreadDevelopment hℋ
  have hsimp : BlockIncidence.IsSimple (partialSpreadDevelopment (Subtype.val : ↥ℱ → _) ℋ 1) := by
    rw [BlockIncidence.isSimple_iff]
    rintro (⟨B₁, g₁⟩ | ⟨j₁, C₁⟩) (⟨B₂, g₂⟩ | ⟨j₂, C₂⟩) heq
    · rw [partialSpreadDevelopment_inl, partialSpreadDevelopment_inl] at heq
      have hBeq : B₁ = B₂ := Subtype.ext
        (eq_of_image_add_eq_of_isSimplePartialSpreadDF hℱ hk B₁.property B₂.property heq)
      subst hBeq
      exact congrArg Sum.inl
        (Prod.ext rfl (image_add_inj_of_isSimplePartialSpreadDF hℱ hk B₁.property heq))
    · rw [partialSpreadDevelopment_inl, partialSpreadDevelopment_inr] at heq
      rcases Finset.mem_biUnion.mp C₂.property with ⟨H, hH, hCH⟩
      exact (image_add_notMem_cosets_of_isSimplePartialSpreadDF hℱ hk B₁.property hH g₁
        (heq ▸ hCH)).elim
    · rw [partialSpreadDevelopment_inr, partialSpreadDevelopment_inl] at heq
      rcases Finset.mem_biUnion.mp C₁.property with ⟨H, hH, hCH⟩
      exact (image_add_notMem_cosets_of_isSimplePartialSpreadDF hℱ hk B₂.property hH g₂
        (heq.symm ▸ hCH)).elim
    · rw [partialSpreadDevelopment_inr, partialSpreadDevelopment_inr] at heq
      exact congrArg Sum.inr (Prod.ext (Subsingleton.elim j₁ j₂) (Subtype.ext heq))
  have himg : Finset.univ.image (partialSpreadDevelopment (Subtype.val : ↥ℱ → _) ℋ 1) =
      simplePartialSpreadDevelopment ℱ ℋ := by
    ext β; rw [Finset.mem_image, mem_simplePartialSpreadDevelopment_iff]; constructor
    · rintro ⟨⟨⟨B, hB⟩, g⟩ | ⟨_, ⟨C, hC⟩⟩, -, rfl⟩
      · exact Or.inl ⟨B, hB, g, rfl⟩
      · exact Or.inr (Finset.mem_biUnion.mp hC)
    · rintro (⟨B, hB, g, rfl⟩ | ⟨H, hH, hβH⟩)
      · exact ⟨Sum.inl (⟨B, hB⟩, g), Finset.mem_univ _, rfl⟩
      · exact ⟨Sum.inr (0, ⟨β, Finset.mem_biUnion.mpr ⟨H, hH, hβH⟩⟩), Finset.mem_univ _, rfl⟩
  exact himg ▸ hbibd.isBIBD_image_of_isSimple hsimp

/-- If `(ℱ, ℋ)` is a simple additive `(G, ℋ, k, 1)`-partial-spread difference family with uniform
partial spread `ℋ` of type `{k^s}` and `k` annihilates `G`, then
`simplePartialSpreadDevelopment ℱ ℋ` is `G`-super-regular. -/
theorem IsSimpleAdditivePartialSpreadDF.isSuperRegular_simplePartialSpreadDevelopment
    {ℱ : Finset (Finset G)} {ℋ : Finset (AddSubgroup G)} {k s : ℕ}
    (hℱ : IsSimpleAdditivePartialSpreadDF ℱ ℋ k 1) (hℋ : IsUniformPartialSpread ℋ k s)
    (htors : ∀ g : G, k • g = 0) :
    (simplePartialSpreadDevelopment ℱ ℋ).IsSuperRegular G := by
  refine ⟨isGroupRegular_simplePartialSpreadDevelopment ℱ ℋ, Finset.isZeroSumBlocks_iff.mpr ?_⟩
  intro β hβ
  rcases mem_simplePartialSpreadDevelopment_iff.mp hβ with (⟨B, hB, g, rfl⟩ | ⟨H, hH, hβH⟩)
  · rw [Finset.sum_image_add_right, hℱ.sum_eq_zero hB, zero_add,
      hℱ.isSimplePartialSpreadDF.card_block hB, htors g]
  · exact sum_mem_cosets_eq_zero (hℱ.sum_subgroup_eq_zero hH)
      (fun g ↦ by rw [hℋ.natCard_eq hH]; exact htors g) hβH

end SimpleDevelopment

private lemma count_filter_univ_val {α : Type*} [Fintype α] [DecidableEq α] (p : α → Prop)
    [inst : DecidablePred p] (a : α) :
    (@Finset.filter α p inst Finset.univ).val.count a = @ite _ (p a) (inst a) 1 0 := by
  rw [@Finset.filter_val α p inst, @Multiset.count_filter α _ p inst,
    Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ a)]

section ConverseStructure

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [AddCommGroup G] [DecidableEq G] in
private lemma eq_of_mem_of_pair_subset_bibd {v k : ℕ} {ℬ : Finset (Finset G)}
    (hℬ : ℬ.IsBIBD v k 1) {B₁ B₂ : Finset G} (h₁ : B₁ ∈ ℬ) (h₂ : B₂ ∈ ℬ) {a b : G}
    (hab : a ≠ b) (ha₁ : a ∈ B₁) (hb₁ : b ∈ B₁) (ha₂ : a ∈ B₂) (hb₂ : b ∈ B₂) : B₁ = B₂ := by
  classical
  have hcard := hℬ.card_filter_subset_eq (Finset.card_pair hab)
  have hsub₁ : ({a, b} : Finset G) ⊆ B₁ := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz
    exacts [ha₁, (Finset.mem_singleton.mp hz) ▸ hb₁]
  have hsub₂ : ({a, b} : Finset G) ⊆ B₂ := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz
    exacts [ha₂, (Finset.mem_singleton.mp hz) ▸ hb₂]
  exact Finset.card_le_one.mp (le_of_eq hcard)
    B₁ (Finset.mem_filter.mpr ⟨h₁, hsub₁⟩) B₂ (Finset.mem_filter.mpr ⟨h₂, hsub₂⟩)

private lemma eq_filter_stabilizer_of_ne_bot {v k : ℕ} {ℬ : Finset (Finset G)}
    (hℬ : ℬ.IsBIBD v k 1) (hreg : ℬ.IsGroupRegular G) {B : Finset G} (hB : B ∈ ℬ)
    (h0 : (0 : G) ∈ B) (hstab : blockAddStabilizer B ≠ ⊥)
    [DecidablePred (· ∈ blockAddStabilizer B)] :
    B = Finset.univ.filter (· ∈ blockAddStabilizer B) := by
  have hex : ∃ g ∈ blockAddStabilizer B, g ≠ 0 := by
    by_contra hall; push Not at hall
    exact hstab (eq_bot_iff.mpr fun g hg ↦ mem_bot.mpr (hall g hg))
  rcases hex with ⟨g, hg, hg0⟩
  have hgB : g ∈ B := by
    have hmem : 0 + g ∈ B.image (· + g) := Finset.mem_image_of_mem (· + g) h0
    rwa [zero_add, mem_blockAddStabilizer_iff.mp hg] at hmem
  ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · rw [mem_blockAddStabilizer_iff]
    have hbgB : b + g ∈ B :=
      (mem_blockAddStabilizer_iff.mp hg) ▸ Finset.mem_image_of_mem (· + g) hb
    have hb_mem : b ∈ B.image (· + b) := by simpa using Finset.mem_image_of_mem (· + b) h0
    have hbg_mem : b + g ∈ B.image (· + b) :=
      add_comm g b ▸ Finset.mem_image_of_mem (· + b) hgB
    have hne : b ≠ b + g := fun h ↦ hg0 (add_left_cancel (a := b) (by simpa using h.symm))
    exact eq_of_mem_of_pair_subset_bibd hℬ ((Finset.isGroupRegular_iff.mp hreg) B hB b) hB
      hne hb_mem hbg_mem hb hbgB
  · have hmem : 0 + b ∈ B.image (· + b) := Finset.mem_image_of_mem (· + b) h0
    rwa [zero_add, mem_blockAddStabilizer_iff.mp hb] at hmem

/-- **Converse Structure Theorem for Regular Steiner `2`-Designs**: if `ℬ` is a `G`-regular
`(v, k, 1)`-BIBD on a finite abelian group `G` with `2 ≤ k`, then either:
1. `v ≡ 1 [MOD k * (k - 1)]` and `ℬ = simpleOrdinaryDevelopment ℱ` for a simple `(G, k, 1)`
   ordinary difference family `ℱ ⊆ ℬ`, or
2. `v ≡ k [MOD k * (k - 1)]` and `ℬ = simplePartialSpreadDevelopment ℱ ℋ` for a nonempty uniform
   partial spread `ℋ` of type `{k^s}` (`s = ℋ.card ≥ 1`) whose subgroups appear as blocks in `ℬ`
   and a simple `(G, ℋ, k, 1)`-partial-spread difference family `ℱ ⊆ ℬ`. -/
theorem exists_df_of_regular_steiner_design {v k : ℕ} {ℬ : Finset (Finset G)}
    (hℬ : ℬ.IsBIBD v k 1) (hreg : ℬ.IsGroupRegular G) (hk : 2 ≤ k) :
    (v ≡ 1 [MOD k * (k - 1)] ∧
      ∃ ℱ : Finset (Finset G),
        IsSimpleOrdinaryDF ℱ k 1 ∧ ℬ = simpleOrdinaryDevelopment ℱ ∧ ∀ B ∈ ℱ, B ∈ ℬ) ∨
    (v ≡ k [MOD k * (k - 1)] ∧
      ∃ (ℱ : Finset (Finset G)) (ℋ : Finset (AddSubgroup G)),
        0 < ℋ.card ∧ IsUniformPartialSpread ℋ k ℋ.card ∧ IsSimplePartialSpreadDF ℱ ℋ k 1 ∧
        ℬ = simplePartialSpreadDevelopment ℱ ℋ ∧ (∀ B ∈ ℱ, B ∈ ℬ) ∧
        ∀ H ∈ ℋ, ((by classical exact Finset.univ.filter (· ∈ H)) : Finset G) ∈ ℬ) := by
  classical
  have hv : Fintype.card G = v := hℬ.card_ground
  let ℋ : Finset (AddSubgroup G) :=
    (ℬ.filter fun B ↦ (0 : G) ∈ B ∧ blockAddStabilizer B ≠ ⊥).image blockAddStabilizer
  have hH_mem_ℬ : ∀ H ∈ ℋ, (Finset.univ.filter (· ∈ H)) ∈ ℬ := fun H hH ↦ by
    rcases Finset.mem_image.mp hH with ⟨B, hB0, rfl⟩
    rcases Finset.mem_filter.mp hB0 with ⟨hB, h0, hne⟩
    rwa [← eq_filter_stabilizer_of_ne_bot hℬ hreg hB h0 hne]
  have hH_card : ∀ H ∈ ℋ, Nat.card H = k := fun H hH ↦ by
    rw [← card_filter_mem_subgroup H]; exact hℬ.card_block (hH_mem_ℬ H hH)
  have hℋ_ps : IsPartialSpread ℋ := isPartialSpread_iff.mpr fun H₁ h₁ H₂ h₂ hne ↦ by
    rw [eq_bot_iff]; intro g hg; rw [mem_bot]; by_contra hg0
    have hB_eq := eq_of_mem_of_pair_subset_bibd hℬ (hH_mem_ℬ H₁ h₁) (hH_mem_ℬ H₂ h₂) hg0
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.1⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, H₁.zero_mem⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.2⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, H₂.zero_mem⟩)
    exact hne (by ext x; simpa using congrArg (x ∈ ·) hB_eq)
  have hℋ_unif : IsUniformPartialSpread ℋ k ℋ.card :=
    isUniformPartialSpread_iff.mpr ⟨hℋ_ps, rfl, hH_card⟩
  have hcosets_sub : ℋ.biUnion cosets ⊆ ℬ := fun C hC ↦ by
    rcases Finset.mem_biUnion.mp hC with ⟨H, hH, hCH⟩
    rw [cosets_eq] at hCH
    rcases Finset.mem_differenceSetDevelopment_iff.mp hCH with ⟨g, rfl⟩
    exact (Finset.isGroupRegular_iff.mp hreg) _ (hH_mem_ℬ H hH) g
  let ℬ_full : Finset (Finset G) := ℬ \ ℋ.biUnion cosets
  have hmem_full_iff : ∀ B : Finset G, B ∈ ℬ_full ↔ B ∈ ℬ ∧ blockAddStabilizer B = ⊥ := fun B ↦ by
    rw [Finset.mem_sdiff]
    refine ⟨fun ⟨hB, hnot⟩ ↦ ⟨hB, ?_⟩, fun ⟨hB, hbot⟩ ↦ ⟨hB, ?_⟩⟩
    · by_contra hne
      obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by rw [hℬ.card_block hB]; omega)
      let B₀ := B.image (· + (-b₀))
      have hB₀ : B₀ ∈ ℬ := (Finset.isGroupRegular_iff.mp hreg) B hB (-b₀)
      have h0B₀ : (0 : G) ∈ B₀ := by simpa [B₀] using Finset.mem_image_of_mem (· + (-b₀)) hb₀
      have hstab₀ : blockAddStabilizer B₀ ≠ ⊥ := by rwa [blockAddStabilizer_image_add_right]
      have hH_in : blockAddStabilizer B₀ ∈ ℋ :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hB₀, h0B₀, hstab₀⟩)
      have hB_eq : B = (Finset.univ.filter (· ∈ blockAddStabilizer B₀)).image (· + b₀) := by
        rw [← eq_filter_stabilizer_of_ne_bot hℬ hreg hB₀ h0B₀ hstab₀,
          image_add_comp, neg_add_cancel, image_add_zero]
      exact hnot (Finset.mem_biUnion.mpr ⟨blockAddStabilizer B₀, hH_in,
        by rw [cosets_eq, hB_eq]; exact Finset.mem_differenceSetDevelopment_iff.mpr ⟨b₀, rfl⟩⟩)
    · intro hmem_cos
      rcases Finset.mem_biUnion.mp hmem_cos with ⟨H, hH, hBH⟩
      rw [cosets_eq] at hBH
      rcases Finset.mem_differenceSetDevelopment_iff.mp hBH with ⟨g₀, rfl⟩
      rw [blockAddStabilizer_image_add_right] at hbot
      have hsub_stab : H ≤ blockAddStabilizer (Finset.univ.filter (· ∈ H)) := fun h hh ↦ by
        rw [mem_blockAddStabilizer_iff]; ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ H.add_mem hy hh,
          fun hx ↦ ⟨x - h, H.sub_mem hx hh, sub_add_cancel x h⟩⟩
      rw [hbot, le_bot_iff] at hsub_stab
      have hcard1 : Nat.card H = 1 := hsub_stab ▸ Nat.card_unique
      rw [hH_card H hH] at hcard1; omega
  have hfull_reg : ∀ B ∈ ℬ_full, ∀ g : G, B.image (· + g) ∈ ℬ_full := fun B hB g ↦ by
    rw [hmem_full_iff] at hB ⊢
    exact ⟨(Finset.isGroupRegular_iff.mp hreg) B hB.1 g,
      (blockAddStabilizer_image_add_right B g).trans hB.2⟩
  let Orbs : Finset (Finset (Finset G)) := ℬ_full.image Finset.differenceSetDevelopment
  have hO_ex : ∀ O ∈ Orbs, O ⊆ ℬ_full ∧ ∃ B ∈ O, B ∈ ℬ_full ∧ B.differenceSetDevelopment = O := by
    intro O hO; rcases Finset.mem_image.mp hO with ⟨B, hB, rfl⟩
    refine ⟨fun β hβ ↦ ?_, B, Finset.mem_differenceSetDevelopment_iff.mpr ⟨0, image_add_zero B⟩,
      hB, rfl⟩
    rcases Finset.mem_differenceSetDevelopment_iff.mp hβ with ⟨g, rfl⟩; exact hfull_reg B hB g
  let pickB : ↥Orbs → Finset G := fun O ↦ (hO_ex O.val O.property).2.choose
  let ℱ : Finset (Finset G) := Orbs.attach.image pickB
  have hpick_spec : ∀ O : ↥Orbs,
      pickB O ∈ O.val ∧ pickB O ∈ ℬ_full ∧ (pickB O).differenceSetDevelopment = O.val :=
    fun O ↦ (hO_ex O.val O.property).2.choose_spec
  have hℱ_sub_full : ∀ B ∈ ℱ, B ∈ ℬ_full := fun B hB ↦ by
    rcases Finset.mem_image.mp hB with ⟨O, _, rfl⟩; exact (hpick_spec O).2.1
  have hℱ_sub_ℬ : ∀ B ∈ ℱ, B ∈ ℬ := fun B hB ↦ ((hmem_full_iff B).mp (hℱ_sub_full B hB)).1
  have hℱ_disj : (ℱ : Set (Finset G)).PairwiseDisjoint Finset.differenceSetDevelopment := by
    intro B₁ h₁ B₂ h₂ hne
    rcases Finset.mem_image.mp h₁ with ⟨O₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨O₂, _, rfl⟩
    rw [Function.onFun, (hpick_spec O₁).2.2, (hpick_spec O₂).2.2]
    rcases Finset.mem_image.mp O₁.property with ⟨A₁, _, hA₁⟩
    rcases Finset.mem_image.mp O₂.property with ⟨A₂, _, hA₂⟩
    rw [← hA₁, ← hA₂]
    rcases differenceSetDevelopment_eq_or_disjoint A₁ A₂ with heq | hdisj
    · exact (hne (congrArg pickB (Subtype.ext (hA₁.symm.trans (heq.trans hA₂))))).elim
    · exact hdisj
  have hℱ_biUnion : ℱ.biUnion Finset.differenceSetDevelopment = ℬ_full := by
    ext β; rw [Finset.mem_biUnion]
    refine ⟨fun ⟨B, hB, hβ⟩ ↦ ?_, fun hβ ↦ ?_⟩
    · rcases Finset.mem_image.mp hB with ⟨O, _, rfl⟩
      rw [(hpick_spec O).2.2] at hβ; exact (hO_ex O.val O.property).1 hβ
    · let O : ↥Orbs := ⟨β.differenceSetDevelopment, Finset.mem_image_of_mem _ hβ⟩
      refine ⟨pickB O, Finset.mem_image_of_mem _ (Finset.mem_attach _ O), ?_⟩
      rw [(hpick_spec O).2.2]
      exact Finset.mem_differenceSetDevelopment_iff.mpr ⟨0, image_add_zero β⟩
  have hℬ_decomp : ℬ = simplePartialSpreadDevelopment ℱ ℋ := by
    rw [simplePartialSpreadDevelopment_def, hℱ_biUnion, Finset.sdiff_union_of_subset hcosets_sub]
  have hcount_diff : ∀ d : G, d ≠ 0 →
      (ℱ.val.bind Finset.diffMultiset).count d + (∑ H ∈ ℋ, if d ∈ H then 1 else 0) = 1 := by
    intro d hd
    have h1 := hℬ.card_filter_subset_eq (Finset.card_pair hd)
    have hdisj_union :
        Disjoint (ℱ.biUnion Finset.differenceSetDevelopment) (ℋ.biUnion cosets) := by
      rw [hℱ_biUnion]; exact Finset.sdiff_disjoint
    rw [hℬ_decomp, simplePartialSpreadDevelopment_def, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj_union.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))] at h1
    have hpart1 : ((ℱ.biUnion Finset.differenceSetDevelopment).filter ({d, 0} ⊆ ·)).card =
        (ℱ.val.bind Finset.diffMultiset).count d := by
      rw [Finset.filter_biUnion, Finset.card_biUnion
        (fun B₁ h₁ B₂ h₂ hne ↦ (hℱ_disj h₁ h₂ hne).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        Multiset.count_bind, ← Finset.sum_eq_multiset_sum]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hB_full := (hmem_full_iff B).mp (hℱ_sub_full B hB)
      have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hℬ.card_block hB_full.1]; omega)
      have hmul := Finset.card_filter_subset_differenceSetDevelopment_mul_card_addStabilizer
        B hB_ne hd
      rwa [card_addStabilizer_eq_one_of_stabilizer_eq_bot hB_ne hB_full.2, mul_one, sub_zero,
        ← Finset.count_diffMultiset_of_ne_eq_addDiffCount B hd] at hmul
    have hpart2 : ((ℋ.biUnion cosets).filter ({d, 0} ⊆ ·)).card =
        ∑ H ∈ ℋ, if d ∈ H then 1 else 0 := by
      rw [Finset.filter_biUnion, Finset.card_biUnion
        (fun H₁ h₁ H₂ h₂ hne ↦ (pairwiseDisjoint_cosets ℋ h₁ h₂ hne).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      exact Finset.sum_congr rfl fun H _ ↦ by simpa [sub_zero] using card_filter_subset_cosets H hd
    rwa [hpart1, hpart2] at h1
  let ℋ' : Finset (AddSubgroup G) := if ℋ = ∅ then {⊥} else ℋ
  have hℋ'_ps : IsPartialSpread ℋ' := by
    dsimp only [ℋ']; split_ifs; exacts [isPartialSpread_singleton ⊥, hℋ_ps]
  have hℋ'_ne : ℋ'.Nonempty := by
    dsimp only [ℋ']; split_ifs with h0
    exacts [Finset.singleton_nonempty ⊥, Finset.ne_empty_iff_nonempty.mp h0]
  have hpsdf' : IsSimplePartialSpreadDF ℱ ℋ' k 1 := by
    rw [isSimplePartialSpreadDF_iff, isPartialSpreadDF_iff]
    refine ⟨hℋ'_ps, Nat.zero_lt_one, fun B hB ↦ hℬ.card_block (hℱ_sub_ℬ B hB), ?_⟩
    ext d; rw [one_smul, count_filter_univ_val]
    by_cases hd : d = 0
    · subst hd
      have h0_lhs : (ℱ.val.bind Finset.diffMultiset).count (0 : G) = 0 := by
        rw [Multiset.count_bind]
        exact Multiset.sum_eq_zero fun c hc ↦ by
          rcases Multiset.mem_map.mp hc with ⟨B, _, rfl⟩; exact Finset.count_diffMultiset_zero B
      rw [h0_lhs]; split_ifs with hm
      · rcases hℋ'_ne with ⟨H₀, hH₀⟩; exact (hm H₀ hH₀ H₀.zero_mem).elim
      · rfl
    · have hcd := hcount_diff d hd
      split_ifs with hm
      · have hsum0 : (∑ H ∈ ℋ, if d ∈ H then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun H hH ↦ ite_eq_right_iff.mpr fun hdH ↦ by
            have hH' : H ∈ ℋ' := by
              dsimp only [ℋ']; split_ifs with hemp
              exacts [(Finset.notMem_empty H (hemp ▸ hH)).elim, hH]
            exact (hm H hH' hdH).elim
        omega
      · push Not at hm; rcases hm with ⟨H₀, hH₀, hdH₀⟩
        have hH₀_in_ℋ : H₀ ∈ ℋ := by
          dsimp only [ℋ'] at hH₀; split_ifs at hH₀ with hemp
          · rw [Finset.mem_singleton] at hH₀; subst hH₀; exact (hd (mem_bot.mp hdH₀)).elim
          · exact hH₀
        have hsum1 : (∑ H ∈ ℋ, if d ∈ H then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single H₀]
          · exact ite_eq_left_iff.mpr fun h ↦ (h hdH₀).elim
          · exact fun H hH hne ↦ ite_eq_right_iff.mpr fun hdH ↦
              (hne (hℋ_ps.eq_of_mem_of_mem_of_ne_zero hH hH₀_in_ℋ hdH hdH₀ hd)).elim
          · exact fun hnot ↦ (hnot hH₀_in_ℋ).elim
        omega
  by_cases hℋ_empty : ℋ = ∅
  · left
    have hord : IsSimpleOrdinaryDF ℱ k 1 := by
      rw [isSimpleOrdinaryDF_iff]; simpa [ℋ', hℋ_empty] using hpsdf'
    have hbind := congrArg Multiset.card
      (isSimpleOrdinaryDF_iff.mp hord).isPartialSpreadDF.bind_diffMultiset
    rw [Multiset.card_bind, one_smul, ← Finset.card_def] at hbind
    have hlhs : (Multiset.map (Multiset.card ∘ Finset.diffMultiset) ℱ.val).sum =
        ℱ.card * (k * (k - 1)) := by
      have hmap : Multiset.map (Multiset.card ∘ Finset.diffMultiset) ℱ.val =
          ℱ.val.map fun _ ↦ k * (k - 1) :=
        Multiset.map_congr rfl fun B hB ↦ by
          dsimp only [Function.comp_apply]
          rw [Finset.card_diffMultiset, hℬ.card_block (hℱ_sub_ℬ B hB)]
      rw [hmap, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, Finset.card_def]
    have hcard_eq : ℱ.card * (k * (k - 1)) = v - 1 :=
      hlhs.symm.trans (hbind.trans ((congrArg Finset.card
        (by ext g; simp : _ = (Finset.univ : Finset G).erase 0)).trans
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hv])))
    have hv1 : 1 ≤ v := hv ▸ Fintype.card_pos
    have heqv : v = 1 + (k * (k - 1)) * ℱ.card := by rw [mul_comm (k * (k - 1))]; omega
    refine ⟨by rw [heqv, Nat.ModEq, Nat.add_mul_mod_self_left], ℱ, hord, ?_, hℱ_sub_ℬ⟩
    rw [hℬ_decomp, hℋ_empty, simplePartialSpreadDevelopment_def, simpleOrdinaryDevelopment_def,
      Finset.biUnion_empty, Finset.union_empty]
  · right
    have hs_pos : 0 < ℋ.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hℋ_empty)
    have hpsdf : IsSimplePartialSpreadDF ℱ ℋ k 1 := by simpa [ℋ', hℋ_empty] using hpsdf'
    set s := ℋ.card
    have hcnt := hpsdf.card_mul_sub_one_eq hℋ_unif hs_pos hv
    have hle : s * (k - 1) ≤ v - 1 := hv ▸ hℋ_unif.mul_sub_one_le_card_sub_one
    have hsmod := hpsdf.spread_card_mod_eq_one hℋ_unif hs_pos hk hv
    have hs_eq : s = k * (s / k) + 1 := by have hdiv := Nat.div_add_mod s k; omega
    have hv1 : 1 ≤ v := hv ▸ Fintype.card_pos
    have heqv : v = k + (k * (k - 1)) * (ℱ.card + s / k) := by
      have h2 : v = 1 + ℱ.card * (k * (k - 1)) + (k * (s / k) + 1) * (k - 1) := by
        rw [← hs_eq]; omega
      calc
        v = 1 + ℱ.card * (k * (k - 1)) + (k * (s / k) + 1) * (k - 1) := h2
        _ = (1 + (k - 1)) + (k * (k - 1)) * (ℱ.card + s / k) := by ring
        _ = k + (k * (k - 1)) * (ℱ.card + s / k) := by omega
    refine ⟨by rw [heqv, Nat.ModEq, Nat.add_mul_mod_self_left], ℱ, ℋ, hs_pos, hℋ_unif, hpsdf,
      hℬ_decomp, hℱ_sub_ℬ, fun H hH ↦ ?_⟩
    convert hH_mem_ℬ H hH

/-- **Super-Regular Converse Corollary**: if `ℬ` is a `G`-super-regular `(v, k, 1)`-BIBD on a
finite abelian group `G` with `2 ≤ k`, then the difference family extracted by
`exists_df_of_regular_steiner_design` is an additive partial-spread difference family (`{⊥}` in the
ordinary branch, `ℋ` in the partial-spread branch). -/
theorem exists_additive_df_of_superRegular_steiner_design {v k : ℕ} {ℬ : Finset (Finset G)}
    (hℬ : ℬ.IsBIBD v k 1) (hsup : ℬ.IsSuperRegular G) (hk : 2 ≤ k) :
    (v ≡ 1 [MOD k * (k - 1)] ∧
      ∃ ℱ : Finset (Finset G),
        IsSimpleAdditivePartialSpreadDF ℱ {⊥} k 1 ∧
        ℬ = simpleOrdinaryDevelopment ℱ ∧ ∀ B ∈ ℱ, B ∈ ℬ) ∨
    (v ≡ k [MOD k * (k - 1)] ∧
      ∃ (ℱ : Finset (Finset G)) (ℋ : Finset (AddSubgroup G)),
        0 < ℋ.card ∧ IsUniformPartialSpread ℋ k ℋ.card ∧
        IsSimpleAdditivePartialSpreadDF ℱ ℋ k 1 ∧
        ℬ = simplePartialSpreadDevelopment ℱ ℋ ∧ (∀ B ∈ ℱ, B ∈ ℬ) ∧
        ∀ H ∈ ℋ, ((by classical exact Finset.univ.filter (· ∈ H)) : Finset G) ∈ ℬ) := by
  rcases exists_df_of_regular_steiner_design hℬ hsup.isGroupRegular hk with
    ⟨hmod, ℱ, hord, hdev, hsub⟩ | ⟨hmod, ℱ, ℋ, hs, hunif, hps, hdev, hsub, hHmem⟩
  · left; refine ⟨hmod, ℱ, ?_, hdev, hsub⟩
    rw [isSimpleAdditivePartialSpreadDF_singleton_bot_iff, isSimpleAdditiveRelativeDF_iff,
      isAdditiveRelativeDF_iff, isRelativeDF_iff, ← isSimplePartialSpreadDF_iff]
    exact ⟨isSimpleOrdinaryDF_iff.mp hord,
      fun B hB ↦ Finset.isZeroSumBlocks_iff.mp hsup.isZeroSumBlocks B (hsub B hB)⟩
  · right; refine ⟨hmod, ℱ, ℋ, hs, hunif, ?_, hdev, hsub, hHmem⟩
    classical
    rw [isSimpleAdditivePartialSpreadDF_iff, isAdditivePartialSpreadDF_iff]
    refine ⟨isSimplePartialSpreadDF_iff.mp hps,
      fun B hB ↦ Finset.isZeroSumBlocks_iff.mp hsup.isZeroSumBlocks B (hsub B hB), fun H hH ↦ ?_⟩
    have hmem : (Finset.univ.filter (· ∈ H)) ∈ ℬ := by convert hHmem H hH
    have hsum0 := Finset.isZeroSumBlocks_iff.mp hsup.isZeroSumBlocks _ hmem
    rw [← Finset.sum_coe_sort ((Finset.univ : Finset G).filter (· ∈ H))] at hsum0
    let e : H ≃ ↥((Finset.univ : Finset G).filter (· ∈ H)) :=
      ⟨fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩,
       fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact (Fintype.sum_equiv e (fun x : H ↦ (x : G)) (fun y ↦ (y : G)) (fun _ ↦ rfl)).trans hsum0

end ConverseStructure

section Witnesses

/-- Development of `{{0, 1, 3}}` in `ZMod 7` into the `7` blocks of a `ZMod 7`-regular Fano
`(7, 3, 1)`-BIBD. -/
def fanoZeroOneThreeBlocks : Finset (Finset (ZMod 7)) :=
  simpleOrdinaryDevelopment ({{0, 1, 3}} : Finset (Finset (ZMod 7)))

/-- `fanoZeroOneThreeBlocks` is a `ZMod 7`-regular `(7, 3, 1)`-BIBD that is not
`ZMod 7`-super-regular. -/
theorem isBIBD_and_isGroupRegular_fanoZeroOneThreeBlocks :
    fanoZeroOneThreeBlocks.IsBIBD 7 3 1 ∧
      fanoZeroOneThreeBlocks.IsGroupRegular (ZMod 7) ∧
      ¬ fanoZeroOneThreeBlocks.IsSuperRegular (ZMod 7) := by
  refine ⟨isSimpleOrdinaryDF_zero_one_three_zmod_seven.isBIBD_simpleOrdinaryDevelopment
      (by decide), isGroupRegular_simpleOrdinaryDevelopment _, fun hsup ↦ ?_⟩
  have hmem : ({0, 1, 3} : Finset (ZMod 7)) ∈ fanoZeroOneThreeBlocks :=
    mem_simpleOrdinaryDevelopment_iff.mpr ⟨{0, 1, 3}, Finset.mem_singleton_self _, 0, by simp⟩
  have hsum : ∑ x ∈ ({0, 1, 3} : Finset (ZMod 7)), x = 0 :=
    Finset.isZeroSumBlocks_iff.mp hsup.isZeroSumBlocks _ hmem
  revert hsum; decide

/-- The full spread of `4` order-`3` subgroups through `(0, 0)` in `ZMod 3 × ZMod 3`. -/
noncomputable def agTwoThreeSpread : Finset (AddSubgroup (ZMod 3 × ZMod 3)) := by
  classical
  exact {AddSubgroup.zmultiples (1, 0), AddSubgroup.zmultiples (0, 1),
    AddSubgroup.zmultiples (1, 1), AddSubgroup.zmultiples (1, 2)}

/-- The `12`-line affine plane `AG(2, 3)` realized as `simplePartialSpreadDevelopment ∅` of
`agTwoThreeSpread` in `ZMod 3 × ZMod 3`. -/
noncomputable def agTwoThreeBlocks : Finset (Finset (ZMod 3 × ZMod 3)) :=
  simplePartialSpreadDevelopment ∅ agTwoThreeSpread

private lemma three_zsmul_zmod_three_prod : ∀ w : ZMod 3 × ZMod 3, (3 : ℤ) • w = 0 := by decide

private lemma mem_zmultiples_zmod_three_prod (v g : ZMod 3 × ZMod 3) :
    g ∈ AddSubgroup.zmultiples v ↔ g = 0 ∨ g = v ∨ g = 2 • v := by
  rw [AddSubgroup.mem_zmultiples_iff]; constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨q, r, rfl, hr⟩ : ∃ q r : ℤ, n = 3 * q + r ∧ (r = 0 ∨ r = 1 ∨ r = 2) :=
      ⟨n / 3, n % 3, by omega, by omega⟩
    rw [add_zsmul, mul_comm, mul_zsmul, three_zsmul_zmod_three_prod v, zsmul_zero, zero_add]
    rcases hr with rfl | rfl | rfl
    exacts [Or.inl (zero_zsmul v), Or.inr (Or.inl (one_zsmul v)), Or.inr (Or.inr rfl)]
  · rintro (rfl | rfl | h2)
    exacts [⟨0, zero_zsmul v⟩, ⟨1, one_zsmul g⟩, ⟨2, h2.symm⟩]

private lemma agTwoThree_card_and_sum :
    ∀ v : ZMod 3 × ZMod 3, v ≠ 0 →
      ({0, v, 2 • v} : Finset (ZMod 3 × ZMod 3)).card = 3 ∧
      ∑ x ∈ ({0, v, 2 • v} : Finset (ZMod 3 × ZMod 3)), x = 0 := by decide

private lemma agTwoThree_disjoint_and_cover :
    (∀ v₁ ∈ ({(1, 0), (0, 1), (1, 1), (1, 2)} : Finset (ZMod 3 × ZMod 3)),
      ∀ v₂ ∈ ({(1, 0), (0, 1), (1, 1), (1, 2)} : Finset (ZMod 3 × ZMod 3)),
      v₁ ≠ v₂ → v₁ ∉ ({0, v₂, 2 • v₂} : Finset (ZMod 3 × ZMod 3)) ∧
        ∀ g : ZMod 3 × ZMod 3,
          g ∈ ({0, v₁, 2 • v₁} : Finset (ZMod 3 × ZMod 3)) →
          g ∈ ({0, v₂, 2 • v₂} : Finset (ZMod 3 × ZMod 3)) → g = 0) ∧
    (∀ g : ZMod 3 × ZMod 3,
      ∃ v : ZMod 3 × ZMod 3,
        v ∈ ({(1, 0), (0, 1), (1, 1), (1, 2)} : Finset (ZMod 3 × ZMod 3)) ∧
          g ∈ ({0, v, 2 • v} : Finset (ZMod 3 × ZMod 3))) := ⟨by decide, by decide⟩

private lemma zmultiples_zmod_three_card_and_sum {v : ZMod 3 × ZMod 3} (hv : v ≠ 0) :
    Nat.card (AddSubgroup.zmultiples v) = 3 ∧
      ((by classical exact ∑ x : AddSubgroup.zmultiples v, (x : ZMod 3 × ZMod 3)) :
        ZMod 3 × ZMod 3) = 0 := by
  classical
  have hfilt : (Finset.univ.filter fun g : ZMod 3 × ZMod 3 ↦ g ∈ AddSubgroup.zmultiples v) =
      ({0, v, 2 • v} : Finset (ZMod 3 × ZMod 3)) := by
    ext g; simp [mem_zmultiples_zmod_three_prod]
  refine ⟨by rw [← card_filter_mem_subgroup, hfilt, (agTwoThree_card_and_sum v hv).1], ?_⟩
  let e : ↥(AddSubgroup.zmultiples v) ≃
      ↥((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter (· ∈ AddSubgroup.zmultiples v)) :=
    ⟨fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩,
     fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine (Fintype.sum_equiv e (fun x : ↥(AddSubgroup.zmultiples v) ↦ (x : ZMod 3 × ZMod 3))
    (fun y ↦ (y : ZMod 3 × ZMod 3)) (fun _ ↦ rfl)).trans ?_
  exact (Finset.sum_coe_sort _ (fun x : ZMod 3 × ZMod 3 ↦ x)).trans
    (hfilt ▸ (agTwoThree_card_and_sum v hv).2)

/-- `agTwoThreeBlocks` is a `ZMod 3 × ZMod 3`-super-regular `(9, 3, 1)`-BIBD realizing the affine
plane `AG(2, 3)` from the uniform partial spread `agTwoThreeSpread` of type `{3^4}`. -/
theorem isBIBD_and_isSuperRegular_agTwoThreeBlocks :
    IsUniformPartialSpread agTwoThreeSpread 3 4 ∧
      IsSimpleAdditivePartialSpreadDF ∅ agTwoThreeSpread 3 1 ∧
      agTwoThreeBlocks.IsBIBD 9 3 1 ∧
      agTwoThreeBlocks.IsSuperRegular (ZMod 3 × ZMod 3) := by
  have hdirs_ne_zero : ∀ v ∈ ({(1, 0), (0, 1), (1, 1), (1, 2)} : Finset (ZMod 3 × ZMod 3)),
      v ≠ 0 := by decide
  have htors : ∀ g : ZMod 3 × ZMod 3, 3 • g = 0 := by decide
  classical
  have hset : agTwoThreeSpread =
      ({AddSubgroup.zmultiples (1, 0), AddSubgroup.zmultiples (0, 1),
        AddSubgroup.zmultiples (1, 1), AddSubgroup.zmultiples (1, 2)} :
        Finset (AddSubgroup (ZMod 3 × ZMod 3))) := by unfold agTwoThreeSpread; congr!
  have hmem_spread : ∀ H : AddSubgroup (ZMod 3 × ZMod 3), H ∈ agTwoThreeSpread ↔
      ∃ v ∈ ({(1, 0), (0, 1), (1, 1), (1, 2)} : Finset (ZMod 3 × ZMod 3)),
        H = AddSubgroup.zmultiples v := fun H ↦ by rw [hset]; simp
  have hps : IsPartialSpread agTwoThreeSpread := isPartialSpread_iff.mpr fun H₁ h₁ H₂ h₂ hne ↦ by
    rcases (hmem_spread H₁).mp h₁ with ⟨v₁, hv₁, rfl⟩
    rcases (hmem_spread H₂).mp h₂ with ⟨v₂, hv₂, rfl⟩
    have hv_ne : v₁ ≠ v₂ := fun h ↦ hne (congrArg AddSubgroup.zmultiples h)
    rw [eq_bot_iff]; intro g hg; rw [mem_bot]
    exact (agTwoThree_disjoint_and_cover.1 v₁ hv₁ v₂ hv₂ hv_ne).2 g
      (by simpa [mem_zmultiples_zmod_three_prod] using hg.1)
      (by simpa [mem_zmultiples_zmod_three_prod] using hg.2)
  have hne_zmult : ∀ u ∈ ({(1, 0), (0, 1), (1, 1), (1, 2)} : Finset (ZMod 3 × ZMod 3)),
      ∀ w ∈ ({(1, 0), (0, 1), (1, 1), (1, 2)} : Finset (ZMod 3 × ZMod 3)),
      u ≠ w → AddSubgroup.zmultiples u ≠ AddSubgroup.zmultiples w := fun u hu w hw huw heq ↦ by
    have hu_mem : u ∈ AddSubgroup.zmultiples w := heq ▸ AddSubgroup.mem_zmultiples u
    exact (agTwoThree_disjoint_and_cover.1 u hu w hw huw).1
      (by simpa [mem_zmultiples_zmod_three_prod] using hu_mem)
  have hcard_spread : agTwoThreeSpread.card = 4 := by
    let dirs : Finset (ZMod 3 × ZMod 3) := {(1, 0), (0, 1), (1, 1), (1, 2)}
    have himg : agTwoThreeSpread = dirs.image AddSubgroup.zmultiples := by rw [hset]; simp [dirs]
    rw [himg, Finset.card_image_of_injOn fun u hu w hw heq ↦
      by_contra fun hne ↦ hne_zmult u hu w hw hne heq]; decide
  have hunif : IsUniformPartialSpread agTwoThreeSpread 3 4 :=
    isUniformPartialSpread_iff.mpr ⟨hps, hcard_spread, fun H hH ↦ by
      rcases (hmem_spread H).mp hH with ⟨v, hv, rfl⟩
      exact (zmultiples_zmod_three_card_and_sum (hdirs_ne_zero v hv)).1⟩
  have hadd : IsSimpleAdditivePartialSpreadDF ∅ agTwoThreeSpread 3 1 := by
    rw [isSimpleAdditivePartialSpreadDF_iff, isAdditivePartialSpreadDF_def, isPartialSpreadDF_iff]
    refine ⟨⟨hps, Nat.zero_lt_one, by simp, ?_⟩, by simp, fun H hH ↦ ?_⟩
    · ext g
      rw [Finset.empty_val, Multiset.zero_bind, Multiset.count_zero, one_smul,
        count_filter_univ_val]
      split_ifs with hm
      · rcases agTwoThree_disjoint_and_cover.2 g with ⟨v, hv, hgv⟩
        have hg_in : g ∈ AddSubgroup.zmultiples v :=
          (mem_zmultiples_zmod_three_prod v g).mpr (by simpa using hgv)
        exact (hm _ ((hmem_spread _).mpr ⟨v, hv, rfl⟩) hg_in).elim
      · rfl
    · rcases (hmem_spread H).mp hH with ⟨v, hv, rfl⟩
      exact (zmultiples_zmod_three_card_and_sum (hdirs_ne_zero v hv)).2
  exact ⟨hunif, hadd,
    (by decide : Fintype.card (ZMod 3 × ZMod 3) = 9) ▸
      hadd.isSimplePartialSpreadDF.isBIBD_simplePartialSpreadDevelopment hunif (by decide),
    hadd.isSuperRegular_simplePartialSpreadDevelopment hunif htors⟩

end Witnesses

end AddSubgroup
