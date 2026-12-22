module

public import PaperLib.Combinatorics.DifferenceFamily.Defs

/-!
# Difference Family Development, Short Orbits, Multipliers, and `ZMod` Automorphisms

This module develops the block-design geometry and symmetry theory of difference families and
short-orbit relative difference families:

1. **Indexed block development (`Finset.DevelopedBlock`)**: for arbitrary `(v, k, l)`, developing a
   difference family `F : ι → Finset G` over `ι × G` produces a `Configuration.IsBlockDesign` of
   cardinality `Fintype.card ι * Fintype.card G` without collapsing repeated translates.
2. **Set-family development (`Finset.differenceFamilyDevelopment`)**: when `l = 1` and `2 ≤ k`, the
   translate map `ι × G → Finset G` is injective and produces a `(v, k, 1)`-BIBD (`Finset.IsBIBD`)
   and Steiner `2`-design (`Configuration.IsSteinerTwoDesign`) with `Fintype.card ι * v` blocks.
3. **Short-orbit / subgroup development (`Finset.subgroupDiffFamilyDevelopment`)**: for a
   `(v, k, k, 1)`-relative difference family relative to `H : AddSubgroup G` with `2 ≤ k`, adjoining
   the `v / k` right cosets `Finset.subgroupBlockCosets H` yields a `(v, k, 1)`-BIBD and Steiner
   `2`-design with `Fintype.card ι * v + v / k` blocks, with an explicit computable coset formula
   for `ZMod.zmodOrderSubgroup v k`.
4. **Multiplier equivalence and multiplier automorphism groups**: `Finset.AreMultiplierEquiv`,
   `Finset.IsDiffFamilyMultiplier`, `Finset.diffFamilyMultiplierAddSubgroup`,
   `Finset.diffFamilyMultiplierSubgroup`, induced `Configuration.Iso` equivalences, and induced
   `Configuration.Collineation` automorphisms on ordinary and `ZMod` short-orbit developments.
5. **`ZMod` unit-automorphism bridge (`ZMod.unitAddEquiv`, `ZMod.unitAddAut`)**: canonical
   equivalence `(ZMod v)ˣ ≃ (ZMod v ≃+ ZMod v)` and multiplicative isomorphism
   `(ZMod v)ˣ ≃* Multiplicative (ZMod v ≃+ ZMod v)`, reducing the order of
   `Finset.diffFamilyMultiplierAddSubgroup F` to a computable unit filter on `(ZMod v)ˣ`.

## Main declarations

- `Finset.DevelopedBlock`, `Finset.mem_developedBlock_iff`, `Finset.card_developedBlock`,
  `Finset.pointCount_developedBlock`, `Finset.pairLineCount_developedBlock`,
  `Finset.IsDifferenceFamily.isBlockDesign_developedBlock`,
  `Finset.IsDifferenceFamily.isSteinerTwoDesign_developedBlock`.
- `Finset.differenceFamilyDevelopment`, `Finset.mem_differenceFamilyDevelopment_iff`,
  `Finset.IsDifferenceFamily.lt_group_card`, `Finset.IsDifferenceFamily.injective_translate`,
  `Finset.IsDifferenceFamily.card_differenceFamilyDevelopment`,
  `Finset.IsDifferenceFamily.isBIBD_differenceFamilyDevelopment`,
  `Finset.IsDifferenceFamily.isBlockDesign_differenceFamilyDevelopment`,
  `Finset.IsDifferenceFamily.isSteinerTwoDesign_differenceFamilyDevelopment`.
- `Finset.subgroupCosetFinset`, `Finset.subgroupBlockCosets`,
  `Finset.subgroupDiffFamilyDevelopment`, `Finset.card_subgroupCosetFinset`,
  `Finset.subgroupCosetFinset_eq_iff`, `Finset.card_subgroupBlockCosets`,
  `Finset.IsRelativeDifferenceFamily.injective_translate`,
  `Finset.IsRelativeDifferenceFamily.disjoint_differenceFamilyDevelopment_subgroupBlockCosets`,
  `Finset.IsRelativeDifferenceFamily.card_subgroupDiffFamilyDevelopment`,
  `Finset.IsRelativeDifferenceFamily.isBIBD_subgroupDiffFamilyDevelopment`,
  `Finset.IsRelativeDifferenceFamily.isSteinerTwoDesign_subgroupDiffFamilyDevelopment`,
  `ZMod.subgroupCosetFinset_zmodOrderSubgroup`, `ZMod.subgroupBlockCosets_zmodOrderSubgroup`.
- `Finset.AreMultiplierEquiv`, `Finset.AreMultiplierEquiv.isDifferenceFamily_iff`,
  `Finset.AreMultiplierEquiv.nonempty_iso_differenceFamilyDevelopment`,
  `Finset.AreMultiplierEquiv.nonempty_iso_zmodSubgroupDiffFamilyDevelopment`,
  `Finset.IsDiffFamilyMultiplier`, `Finset.diffFamilyMultiplierAddSubgroup`,
  `Finset.diffFamilyMultiplierSubgroup`, `Finset.IsDiffFamilyMultiplier.toCollineation`,
  `Finset.IsDiffFamilyMultiplier.toZModSubgroupCollineation`.
- `ZMod.unitAddEquiv`, `ZMod.addEquiv_apply_eq_mul`, `ZMod.unitAddEquiv_injective`,
  `ZMod.exists_unitAddEquiv_eq`, `ZMod.unitAddEquivEquiv`, `ZMod.unitAddAut`,
  `ZMod.card_diffFamilyMultiplierAddSubgroup_eq`,
  `ZMod.card_diffFamilyMultiplierAddSubgroup_eq_card_filter_coprime`.

## References

* Ivan Hetman, *Steiner systems S(2,6,121/126), S(2,7,169) based on difference families*,
  arXiv:2401.08274 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

section AddGroupHelpers
variable {G : Type*} [AddGroup G]
private lemma add_sub_add_right_eq (x y g : G) : (x + g) - (y + g) = x + -y := by
  rw [sub_eq_add_neg, neg_add_rev, add_assoc x g (-g + -y), ← add_assoc g (-g) (-y),
    add_neg_cancel, zero_add]

private lemma sub_sub_right_eq (p₁ p₂ g : G) : (p₁ - g) + -(p₂ - g) = p₁ - p₂ := by
  rw [sub_eq_add_neg p₁ g, sub_eq_add_neg p₂ g, neg_add_rev, neg_neg,
    add_assoc p₁ (-g) (g + -p₂), ← add_assoc (-g) g (-p₂), neg_add_cancel, zero_add,
    ← sub_eq_add_neg]

private lemma neg_sub_add_cancel (p g : G) : -(p - g) + p = g := by
  rw [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, neg_add_cancel, add_zero]

private lemma sub_neg_add_cancel (p x : G) : p - (-x + p) = x := by
  rw [sub_eq_add_neg, neg_add_rev, neg_neg, ← add_assoc, add_neg_cancel, zero_add]

private lemma add_neg_add_of_add_neg_eq {x y p₁ p₂ : G} (h : x + -y = p₁ - p₂) :
    y + (-x + p₁) = p₂ := by
  have hneg : -(x + -y) = -(p₁ - p₂) := congrArg Neg.neg h
  rw [neg_add_rev, neg_neg, sub_eq_add_neg, neg_add_rev, neg_neg] at hneg
  rw [← add_assoc, hneg, add_assoc, neg_add_cancel, add_zero]
end AddGroupHelpers

section DevelopedBlock
/-- An indexed developed block `(i, g)` of a base block family `F : ι → Finset G`, representing the
formal right translate `F i + g` without identifying coinciding subsets across distinct `(i, g)`. -/
@[ext]
structure DevelopedBlock {G ι : Type*} (F : ι → Finset G) where
  /-- Index `i : ι` of the base block `F i`. -/
  index : ι
  /-- Right-translation shift `g : G` applied to `F index`. -/
  shift : G

/-- Canonical equivalence between `Finset.DevelopedBlock F` and `ι × G`. -/
def developedBlockEquivProd {G ι : Type*} (F : ι → Finset G) : DevelopedBlock F ≃ ι × G :=
  ⟨fun b ↦ (b.index, b.shift), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- Forward evaluation of `Finset.developedBlockEquivProd`. -/
@[simp, grind =] lemma developedBlockEquivProd_apply {G ι : Type*} (F : ι → Finset G)
    (b : DevelopedBlock F) : developedBlockEquivProd F b = (b.index, b.shift) := rfl

/-- Inverse evaluation of `Finset.developedBlockEquivProd`. -/
@[simp, grind =] lemma developedBlockEquivProd_symm_apply {G ι : Type*} (F : ι → Finset G)
    (p : ι × G) : (developedBlockEquivProd F).symm p = ⟨p.1, p.2⟩ := rfl

/-- Decidable equality on `Finset.DevelopedBlock F` transferred from `ι × G`. -/
instance instDecidableEqDevelopedBlock {G ι : Type*} [DecidableEq ι] [DecidableEq G]
    (F : ι → Finset G) : DecidableEq (DevelopedBlock F) :=
  Equiv.decidableEq (developedBlockEquivProd F)

/-- Finite enumeration of `Finset.DevelopedBlock F` transferred from `ι × G`. -/
instance instFintypeDevelopedBlock {G ι : Type*} [Fintype ι] [Fintype G] (F : ι → Finset G) :
    Fintype (DevelopedBlock F) :=
  Fintype.ofEquiv (ι × G) (developedBlockEquivProd F).symm

/-- Total block count `Fintype.card (DevelopedBlock F) = Fintype.card ι * Fintype.card G`. -/
@[simp, grind =] theorem card_developedBlock {G ι : Type*} [Fintype ι] [Fintype G]
    (F : ι → Finset G) : Fintype.card (DevelopedBlock F) = Fintype.card ι * Fintype.card G := by
  rw [Fintype.card_congr (developedBlockEquivProd F), Fintype.card_prod]

/-- Point-block incidence on `Finset.DevelopedBlock F`:
`p ∈ b ↔ p ∈ (F b.index).image (· + b.shift)`. -/
instance instMembershipDevelopedBlock {G ι : Type*} [Add G] [DecidableEq G] (F : ι → Finset G) :
    Membership G (DevelopedBlock F) :=
  ⟨fun b p ↦ p ∈ (F b.index).image (· + b.shift)⟩

/-- Point-block membership `p ∈ b` for `b : DevelopedBlock F` unfolds to `(F b.index) + b.shift`. -/
@[simp, grind =] lemma mem_developedBlock_iff {G ι : Type*} [Add G] [DecidableEq G]
    {F : ι → Finset G} {p : G} {b : DevelopedBlock F} :
    p ∈ b ↔ p ∈ (F b.index).image (· + b.shift) := Iff.rfl

/-- Decidable point-block membership on `Finset.DevelopedBlock F`. -/
instance instDecidableMemDevelopedBlock {G ι : Type*} [Add G] [DecidableEq G] (F : ι → Finset G)
    (p : G) (b : DevelopedBlock F) : Decidable (p ∈ b) :=
  inferInstanceAs (Decidable (p ∈ (F b.index).image (· + b.shift)))

/-- Every indexed block `b : Finset.DevelopedBlock F` has `pointCount` equal to `#(F b.index)`. -/
@[simp, grind =] theorem pointCount_developedBlock {G ι : Type*} [AddGroup G] [DecidableEq G]
    (F : ι → Finset G) (b : DevelopedBlock F) : Configuration.pointCount G b = #(F b.index) := by
  rw [Configuration.pointCount,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_developedBlock_iff),
    Nat.card_eq_fintype_card, Fintype.card_coe,
    card_image_of_injective _ (add_left_injective b.shift)]

private def developedBlockPairEquivSigma {G ι : Type*} [AddGroup G] [DecidableEq G]
    (F : ι → Finset G) (p₁ p₂ : G) :
    {b : DevelopedBlock F // p₁ ∈ b ∧ p₂ ∈ b} ≃
      Σ i : ι, {q : G × G // q ∈ (F i ×ˢ F i).filter fun q ↦ q.1 + -q.2 = p₁ - p₂} where
  toFun b :=
    let i := b.val.index; let g := b.val.shift
    ⟨i, ⟨(p₁ - g, p₂ - g), by
      rcases mem_image.mp b.property.1 with ⟨x, hx, hxp⟩; rcases mem_image.mp b.property.2 with
          ⟨y, hy, hyp⟩
      rw [mem_filter, mem_product]; refine ⟨⟨?_, ?_⟩, sub_sub_right_eq p₁ p₂ g⟩
      · dsimp; rwa [← hxp, add_sub_cancel_right]
      · dsimp; rwa [← hyp, add_sub_cancel_right]⟩⟩
  invFun s := ⟨⟨s.1, -s.2.val.1 + p₁⟩, by
    have hs := mem_filter.mp s.2.property; have hprod := mem_product.mp hs.1
    exact ⟨mem_image.mpr ⟨s.2.val.1, hprod.1, add_neg_cancel_left s.2.val.1 p₁⟩,
      mem_image.mpr ⟨s.2.val.2, hprod.2, add_neg_add_of_add_neg_eq hs.2⟩⟩⟩
  left_inv b := Subtype.ext (DevelopedBlock.ext rfl (neg_sub_add_cancel p₁ b.val.shift))
  right_inv := fun ⟨_, ⟨⟨x, y⟩, hxy⟩⟩ ↦ by
    have hs := mem_filter.mp hxy
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext (sub_neg_add_cancel p₁ x) ?_)))
    calc p₂ - (-x + p₁) = (y + (-x + p₁)) - (-x + p₁) := by rw [add_neg_add_of_add_neg_eq hs.2]
      _ = y := add_sub_cancel_right y (-x + p₁)

/-- For any two points `p₁, p₂ : G`, `pairLineCount (DevelopedBlock F) p₁ p₂` equals
`∑ i : ι, addDiffCount (F i) (F i) (p₁ - p₂)`. -/
theorem pairLineCount_developedBlock {G ι : Type*} [AddGroup G] [Finite G] [DecidableEq G]
    [Fintype ι] (F : ι → Finset G) (p₁ p₂ : G) :
    Configuration.pairLineCount (DevelopedBlock F) p₁ p₂ =
      ∑ i : ι, addDiffCount (F i) (F i) (p₁ - p₂) := by
  cases nonempty_fintype G
  rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card,
    Fintype.card_congr (developedBlockPairEquivSigma F p₁ p₂), Fintype.card_sigma]
  exact sum_congr rfl fun i _ ↦ by rw [Fintype.card_coe, addDiffCount_def]

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]
/-- **Indexed BIBD development**: every `(v, k, l)`-difference family `F : ι → Finset G` develops
into a `(k, l)`-block design `(G, Finset.DevelopedBlock F)`. -/
theorem IsDifferenceFamily.isBlockDesign_developedBlock {v k l : ℕ} {F : ι → Finset G}
    (hF : IsDifferenceFamily v k l F) : Configuration.IsBlockDesign G (DevelopedBlock F) k l := by
  rw [Configuration.isBlockDesign_iff]
  refine ⟨⟨fun _ ↦ inferInstance, fun b ↦ (pointCount_developedBlock F b).trans
    (hF.card_block b.index)⟩, fun _ ↦ inferInstance, fun {p₁ p₂} hne ↦ ?_⟩
  rw [pairLineCount_developedBlock]; exact hF.sum_diffCount_eq (sub_ne_zero.mpr hne)

/-- Every `(v, k, 1)`-difference family `F : ι → Finset G` with `2 ≤ k` develops into a Steiner
`2`-design `(G, Finset.DevelopedBlock F)` of block size `k`. -/
theorem IsDifferenceFamily.isSteinerTwoDesign_developedBlock {v k : ℕ} {F : ι → Finset G}
    (hF : IsDifferenceFamily v k 1 F) (hk : 2 ≤ k) :
    Configuration.IsSteinerTwoDesign G (DevelopedBlock F) k :=
  { hF.isBlockDesign_developedBlock with two_le := hk }
end DevelopedBlock

section SetFamilyDevelopment
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]
/-- Set-family development `dev(F) = {F i + g | i : ι, g : G}` as a `Finset (Finset G)`. -/
def differenceFamilyDevelopment (F : ι → Finset G) : Finset (Finset G) :=
  (univ : Finset (ι × G)).image fun p ↦ (F p.1).image (· + p.2)

/-- Definitional unfolding of `Finset.differenceFamilyDevelopment`. -/
lemma differenceFamilyDevelopment_def (F : ι → Finset G) :
    differenceFamilyDevelopment F =
      (univ : Finset (ι × G)).image fun p ↦ (F p.1).image (· + p.2) := rfl

/-- A block `β` belongs to `differenceFamilyDevelopment F` iff `β = F i + g` for some `(i, g)`. -/
@[simp, grind =] lemma mem_differenceFamilyDevelopment_iff {F : ι → Finset G} {β : Finset G} :
    β ∈ differenceFamilyDevelopment F ↔ ∃ (i : ι) (g : G), (F i).image (· + g) = β := by
  simp [differenceFamilyDevelopment, Prod.exists]

/-- When `(i, g) ↦ (F i).image (· + g)` is injective, `(G, DevelopedBlock F)` is canonically
isomorphic to `(G, differenceFamilyDevelopment F)`. -/
noncomputable def isoDevelopedBlockOfInjective {F : ι → Finset G}
    (hinj : Function.Injective fun p : ι × G ↦ (F p.1).image (· + p.2)) :
    Configuration.Iso G (DevelopedBlock F) G (differenceFamilyDevelopment F) :=
  let f : DevelopedBlock F → differenceFamilyDevelopment F := fun b ↦
    ⟨(F b.index).image (· + b.shift),
      mem_differenceFamilyDevelopment_iff.mpr ⟨b.index, b.shift, rfl⟩⟩
  have hf : Function.Bijective f :=
    ⟨fun b₁ b₂ h ↦ by
        have hp : (b₁.index, b₁.shift) = (b₂.index, b₂.shift) := hinj (Subtype.ext_iff.mp h)
        exact DevelopedBlock.ext (Prod.ext_iff.mp hp).1 (Prod.ext_iff.mp hp).2,
      fun β ↦ by
        rcases mem_differenceFamilyDevelopment_iff.mp β.property with ⟨i, g, hg⟩
        exact ⟨⟨i, g⟩, Subtype.ext hg⟩⟩
  { pointEquiv := Equiv.refl G
    lineEquiv := Equiv.ofBijective f hf
    mem_iff' := fun {p b} ↦ by
      change p ∈ (Equiv.ofBijective f hf b).val ↔ p ∈ b; rw [Equiv.ofBijective_apply]; rfl }

private lemma card_filter_pair_differenceFamilyDevelopment_of_injective {F : ι → Finset G}
    (hinj : Function.Injective fun p : ι × G ↦ (F p.1).image (· + p.2)) (p₁ p₂ : G) :
    #((differenceFamilyDevelopment F).filter ({p₁, p₂} ⊆ ·)) =
      ∑ i : ι, addDiffCount (F i) (F i) (p₁ - p₂) := by
  rw [← pairLineCount_blockSubtype_eq_card_filter]
  have hiso := (isoDevelopedBlockOfInjective hinj).pairLineCount_eq p₁ p₂
  change Configuration.pairLineCount (differenceFamilyDevelopment F) p₁ p₂ =
    Configuration.pairLineCount (DevelopedBlock F) p₁ p₂ at hiso
  exact hiso.trans (pairLineCount_developedBlock F p₁ p₂)

/-- A nonempty `(v, k, 1)`-difference family with `2 ≤ k` satisfies `k < v`. -/
theorem IsDifferenceFamily.lt_group_card [Nonempty ι] {v k : ℕ} {F : ι → Finset G}
    (hF : IsDifferenceFamily v k 1 F) (hk : 2 ≤ k) : k < v := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hle : k ≤ v := by
    rw [← hF.card_block i₀, ← hF.card_addGroup, ← card_univ]; exact card_le_card (subset_univ _)
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact hlt
  · have hcnt := hF.counting_eq
    have hmul : k - 1 < Fintype.card ι * (k * (k - 1)) := calc
      k - 1 = 1 * (1 * (k - 1)) := by ring
      _ < 1 * (k * (k - 1)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) Nat.one_pos
      _ ≤ Fintype.card ι * (k * (k - 1)) := Nat.mul_le_mul_right _ Fintype.card_pos
    omega

/-- For any `(v, u, k, 1)`-relative difference family `F` with `2 ≤ k`, the translate map
`(i, g) ↦ (F i).image (· + g)` is injective on `ι × G`. -/
theorem IsRelativeDifferenceFamily.injective_translate {v u k : ℕ} {H : AddSubgroup G}
    {F : ι → Finset G} (hF : IsRelativeDifferenceFamily v u k 1 H F) (hk : 2 ≤ k) :
    Function.Injective fun p : ι × G ↦ (F p.1).image (· + p.2) := by
  rintro ⟨i₁, g₁⟩ ⟨i₂, g₂⟩ heq; dsimp at heq
  have hcard : 1 < #((F i₁).image (· + g₁)) := by
    rw [card_image_of_injective _ (add_left_injective g₁), hF.card_block i₁]; omega
  obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.mp hcard
  have ha₂ : a ∈ (F i₂).image (· + g₂) := heq ▸ ha
  have hb₂ : b ∈ (F i₂).image (· + g₂) := heq ▸ hb
  rcases mem_image.mp ha with ⟨x₁, hx₁, rfl⟩; rcases mem_image.mp hb with ⟨y₁, hy₁, rfl⟩
  rcases mem_image.mp ha₂ with ⟨x₂, hx₂, hx₂eq⟩; rcases mem_image.mp hb₂ with ⟨y₂, hy₂, hy₂eq⟩
  set d : G := (x₁ + g₁) - (y₁ + g₁)
  have hd₁ : x₁ + -y₁ = d := (add_sub_add_right_eq x₁ y₁ g₁).symm
  have hd₂ : x₂ + -y₂ = d := by rw [← add_sub_add_right_eq x₂ y₂ g₂, hx₂eq, hy₂eq]
  have hdH : d ∉ H := fun hmem ↦ hab (by rw [hF.eq_of_sub_mem hx₁ hy₁ (hd₁.symm ▸ hmem)])
  have hsum : ∑ i : ι, addDiffCount (F i) (F i) d = 1 := hF.sum_diffCount_eq_of_notMem hdH
  have hi : i₁ = i₂ := by
    by_contra hne; classical
    have hle : addDiffCount (F i₁) (F i₁) d + addDiffCount (F i₂) (F i₂) d ≤
        ∑ i : ι, addDiffCount (F i) (F i) d := calc
      addDiffCount (F i₁) (F i₁) d + addDiffCount (F i₂) (F i₂) d
        = ∑ i ∈ ({i₁, i₂} : Finset ι), addDiffCount (F i) (F i) d :=
          (sum_pair (f := fun i ↦ addDiffCount (F i) (F i) d) hne).symm
      _ ≤ ∑ i : ι, addDiffCount (F i) (F i) d := sum_le_sum_of_subset (subset_univ _)
    have := addDiffCount_pos_of_mem hx₁ hy₁ hd₁; have := addDiffCount_pos_of_mem hx₂ hy₂ hd₂; omega
  subst hi
  have hle_one : #((F i₁ ×ˢ F i₁).filter fun q ↦ q.1 + -q.2 = d) ≤ 1 := by
    rw [← addDiffCount_def, ← hsum]
    exact single_le_sum (f := fun i ↦ addDiffCount (F i) (F i) d) (fun _ _ ↦ Nat.zero_le _)
      (mem_univ i₁)
  have hp₁ : (x₁, y₁) ∈ (F i₁ ×ˢ F i₁).filter fun q ↦ q.1 + -q.2 = d :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx₁, hy₁⟩, hd₁⟩
  have hp₂ : (x₂, y₂) ∈ (F i₁ ×ˢ F i₁).filter fun q ↦ q.1 + -q.2 = d :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx₂, hy₂⟩, hd₂⟩
  obtain rfl : x₁ = x₂ := (Prod.ext_iff.mp (card_le_one.mp hle_one (x₁, y₁) hp₁ (x₂, y₂) hp₂)).1
  exact Prod.ext rfl (add_left_cancel hx₂eq.symm)

/-- For any `(v, u, k, 1)`-relative difference family `F` with `2 ≤ k`,
`#(differenceFamilyDevelopment F) = Fintype.card ι * v`. -/
theorem IsRelativeDifferenceFamily.card_differenceFamilyDevelopment {v u k : ℕ} {H : AddSubgroup G}
    {F : ι → Finset G} (hF : IsRelativeDifferenceFamily v u k 1 H F) (hk : 2 ≤ k) :
    #(differenceFamilyDevelopment F) = Fintype.card ι * v := by
  rw [differenceFamilyDevelopment_def, card_image_of_injective _ (hF.injective_translate hk),
    card_univ, Fintype.card_prod, hF.card_addGroup]

/-- For any `(v, k, 1)`-difference family `F` with `2 ≤ k`, the translate map
`(i, g) ↦ (F i).image (· + g)` is injective on `ι × G`. -/
theorem IsDifferenceFamily.injective_translate {v k : ℕ} {F : ι → Finset G}
    (hF : IsDifferenceFamily v k 1 F) (hk : 2 ≤ k) :
    Function.Injective fun p : ι × G ↦ (F p.1).image (· + p.2) :=
  (isRelativeDifferenceFamily_bot_iff.mpr hF).injective_translate hk

/-- For any `(v, k, 1)`-difference family `F` with `2 ≤ k`,
`#(differenceFamilyDevelopment F) = Fintype.card ι * v`. -/
theorem IsDifferenceFamily.card_differenceFamilyDevelopment {v k : ℕ} {F : ι → Finset G}
    (hF : IsDifferenceFamily v k 1 F) (hk : 2 ≤ k) :
    #(differenceFamilyDevelopment F) = Fintype.card ι * v :=
  (isRelativeDifferenceFamily_bot_iff.mpr hF).card_differenceFamilyDevelopment hk

/-- **Set-family BIBD development**: every `(v, k, 1)`-difference family `F` with `2 ≤ k` develops
into a `(v, k, 1)`-BIBD `differenceFamilyDevelopment F`. -/
theorem IsDifferenceFamily.isBIBD_differenceFamilyDevelopment {v k : ℕ} {F : ι → Finset G}
    (hF : IsDifferenceFamily v k 1 F) (hk : 2 ≤ k) :
    (differenceFamilyDevelopment F).IsBIBD v k 1 := by
  rw [isBIBD_iff]
  refine ⟨hF.card_addGroup, Nat.one_pos, fun β hβ ↦ ?_, fun T hT ↦ ?_⟩
  · rcases mem_differenceFamilyDevelopment_iff.mp hβ with ⟨i, g, rfl⟩
    rw [card_image_of_injective _ (add_left_injective g), hF.card_block i]
  · obtain ⟨p₁, p₂, hne, rfl⟩ := card_eq_two.mp hT
    rw [card_filter_pair_differenceFamilyDevelopment_of_injective (hF.injective_translate hk)]
    exact hF.sum_diffCount_eq (sub_ne_zero.mpr hne)

/-- Every `(v, k, 1)`-difference family `F` with `2 ≤ k` develops into a `(k, 1)`-block design
`(G, differenceFamilyDevelopment F)`. -/
theorem IsDifferenceFamily.isBlockDesign_differenceFamilyDevelopment {v k : ℕ} {F : ι → Finset G}
    (hF : IsDifferenceFamily v k 1 F) (hk : 2 ≤ k) :
    Configuration.IsBlockDesign G (differenceFamilyDevelopment F) k 1 :=
  (hF.isBIBD_differenceFamilyDevelopment hk).configurationIsBlockDesign

/-- Every `(v, k, 1)`-difference family `F` with `2 ≤ k` develops into a Steiner `2`-design
`(G, differenceFamilyDevelopment F)` of block size `k`. -/
theorem IsDifferenceFamily.isSteinerTwoDesign_differenceFamilyDevelopment {v k : ℕ}
    {F : ι → Finset G} (hF : IsDifferenceFamily v k 1 F) (hk : 2 ≤ k) :
    Configuration.IsSteinerTwoDesign G (differenceFamilyDevelopment F) k :=
  ((isBIBD_one_iff_configurationIsSteinerTwoDesign hk).mp
    (hF.isBIBD_differenceFamilyDevelopment hk)).2
end SetFamilyDevelopment

section SubgroupDevelopment
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
/-- Right coset `H + g` of an additive subgroup `H : AddSubgroup G` as a `Finset G`. -/
noncomputable def subgroupCosetFinset (H : AddSubgroup G) (g : G) : Finset G :=
  by classical exact (univ.filter (· ∈ H)).image (· + g)

/-- Definitional unfolding of `Finset.subgroupCosetFinset`. -/
lemma subgroupCosetFinset_def (H : AddSubgroup G) (g : G) :
    subgroupCosetFinset H g = (by classical exact (univ.filter (· ∈ H)).image (· + g)) := rfl

/-- An element `x : G` belongs to `Finset.subgroupCosetFinset H g` iff `x - g ∈ H`. -/
@[simp, grind =] theorem mem_subgroupCosetFinset_iff {H : AddSubgroup G} {g x : G} :
    x ∈ subgroupCosetFinset H g ↔ x - g ∈ H := by
  rw [subgroupCosetFinset_def]; classical
  simp only [mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨h, hh, hhg⟩ ↦ by rw [← hhg, add_sub_cancel_right]; exact hh,
    fun hx ↦ ⟨x - g, hx, sub_add_cancel x g⟩⟩

/-- Existential characterization of membership in `Finset.subgroupCosetFinset H g`. -/
theorem mem_subgroupCosetFinset_iff_exists {H : AddSubgroup G} {g x : G} :
    x ∈ subgroupCosetFinset H g ↔ ∃ h ∈ H, h + g = x := by
  rw [mem_subgroupCosetFinset_iff]
  exact ⟨fun hx ↦ ⟨x - g, hx, sub_add_cancel x g⟩,
    fun ⟨h, hh, hhg⟩ ↦ by rw [← hhg, add_sub_cancel_right]; exact hh⟩

/-- Every element `g : G` belongs to its own right coset `subgroupCosetFinset H g`. -/
lemma self_mem_subgroupCosetFinset (H : AddSubgroup G) (g : G) : g ∈ subgroupCosetFinset H g := by
  rw [mem_subgroupCosetFinset_iff, sub_self]; exact H.zero_mem

/-- Every right coset `Finset.subgroupCosetFinset H g` has cardinality `Nat.card H`. -/
@[simp, grind =] theorem card_subgroupCosetFinset (H : AddSubgroup G) (g : G) :
    #(subgroupCosetFinset H g) = Nat.card H := by
  rw [← Fintype.card_coe (subgroupCosetFinset H g), ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨x.val - g, mem_subgroupCosetFinset_iff.mp x.property⟩
      invFun := fun h ↦ ⟨h.val + g, mem_subgroupCosetFinset_iff.mpr (by simp [h.property])⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.val g)
      right_inv := fun h ↦ Subtype.ext (add_sub_cancel_right h.val g) }

/-- Two right cosets `H + g₁` and `H + g₂` coincide iff `g₁ - g₂ ∈ H`. -/
@[simp, grind =] theorem subgroupCosetFinset_eq_iff {H : AddSubgroup G} {g₁ g₂ : G} :
    subgroupCosetFinset H g₁ = subgroupCosetFinset H g₂ ↔ g₁ - g₂ ∈ H := by
  refine ⟨fun heq ↦ mem_subgroupCosetFinset_iff.mp (heq ▸ self_mem_subgroupCosetFinset H g₁),
    fun hg ↦ ?_⟩
  ext x; simp only [mem_subgroupCosetFinset_iff]
  refine ⟨fun hx₁ ↦ ?_, fun hx₂ ↦ ?_⟩
  · have hsum := H.add_mem hx₁ hg; rwa [sub_add_sub_cancel] at hsum
  · have hneg : g₂ - g₁ ∈ H := by simpa [neg_sub] using H.neg_mem hg
    have hsum := H.add_mem hx₂ hneg; rwa [sub_add_sub_cancel] at hsum

/-- The `Finset` of all distinct right cosets `H + g` (`g : G`) of `H : AddSubgroup G`. -/
noncomputable def subgroupBlockCosets (H : AddSubgroup G) : Finset (Finset G) :=
  univ.image (subgroupCosetFinset H)

/-- Definitional unfolding of `Finset.subgroupBlockCosets`. -/
lemma subgroupBlockCosets_def (H : AddSubgroup G) :
    subgroupBlockCosets H = univ.image (subgroupCosetFinset H) := rfl

/-- A block `β` lies in `subgroupBlockCosets H` iff `β = subgroupCosetFinset H g` for some `g`. -/
@[simp, grind =] lemma mem_subgroupBlockCosets_iff {H : AddSubgroup G} {β : Finset G} :
    β ∈ subgroupBlockCosets H ↔ ∃ g : G, subgroupCosetFinset H g = β := by
  simp [subgroupBlockCosets]

/-- Lagrange coset-counting identity `Nat.card H * #(subgroupBlockCosets H) = Fintype.card G`. -/
theorem card_subgroupBlockCosets (H : AddSubgroup G) :
    Nat.card H * #(subgroupBlockCosets H) = Fintype.card G := by
  have hpwd : (subgroupBlockCosets H : Set (Finset G)).PairwiseDisjoint id := by
    intro β₁ hβ₁ β₂ hβ₂ hne
    rcases mem_subgroupBlockCosets_iff.mp hβ₁ with ⟨g₁, rfl⟩
    rcases mem_subgroupBlockCosets_iff.mp hβ₂ with ⟨g₂, rfl⟩
    rw [Function.onFun, id_eq, id_eq, disjoint_left]
    intro x hx₁ hx₂; apply hne; rw [subgroupCosetFinset_eq_iff]
    rw [mem_subgroupCosetFinset_iff] at hx₁ hx₂
    have hsub := H.add_mem (H.neg_mem hx₁) hx₂; rwa [neg_sub, sub_add_sub_cancel] at hsub
  have hunion : (subgroupBlockCosets H).biUnion id = (univ : Finset G) := by
    ext x; simp only [mem_biUnion, id_eq, mem_univ, iff_true]
    exact ⟨subgroupCosetFinset H x, mem_subgroupBlockCosets_iff.mpr ⟨x, rfl⟩,
      self_mem_subgroupCosetFinset H x⟩
  have hcard := congrArg Finset.card hunion
  rw [card_biUnion hpwd, card_univ] at hcard; dsimp only [id_eq] at hcard
  have hconst : ∑ β ∈ subgroupBlockCosets H, #β = #(subgroupBlockCosets H) * Nat.card H := by
    rw [sum_congr rfl (g := fun _ ↦ Nat.card H) fun β hβ ↦ by
      rcases mem_subgroupBlockCosets_iff.mp hβ with ⟨g, rfl⟩; exact card_subgroupCosetFinset H g,
      sum_const, smul_eq_mul]
  rw [hconst, Nat.mul_comm] at hcard; exact hcard

private lemma card_filter_pair_subgroupBlockCosets_of_mem {H : AddSubgroup G} {p₁ p₂ : G}
    (hmem : p₁ - p₂ ∈ H) : #((subgroupBlockCosets H).filter ({p₁, p₂} ⊆ ·)) = 1 := by
  have heq : (subgroupBlockCosets H).filter ({p₁, p₂} ⊆ ·) = {subgroupCosetFinset H p₂} := by
    ext β; rw [mem_filter, mem_singleton]
    refine ⟨fun ⟨hβ, hsub⟩ ↦ ?_, ?_⟩
    · rcases mem_subgroupBlockCosets_iff.mp hβ with ⟨g, rfl⟩
      have hp₂ := mem_subgroupCosetFinset_iff.mp (hsub (mem_insert_of_mem (mem_singleton_self p₂)))
      rw [subgroupCosetFinset_eq_iff]; simpa [neg_sub] using H.neg_mem hp₂
    · rintro rfl
      refine ⟨mem_subgroupBlockCosets_iff.mpr ⟨p₂, rfl⟩, fun x hx ↦ ?_⟩
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_subgroupCosetFinset_iff.mpr hmem
      · rw [mem_singleton.mp hx]; exact self_mem_subgroupCosetFinset H p₂
  rw [heq, card_singleton]

private lemma card_filter_pair_subgroupBlockCosets_of_notMem {H : AddSubgroup G} {p₁ p₂ : G}
    (hmem : p₁ - p₂ ∉ H) : #((subgroupBlockCosets H).filter ({p₁, p₂} ⊆ ·)) = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]; intro β hβ hsub
  rcases mem_subgroupBlockCosets_iff.mp hβ with ⟨g, rfl⟩
  have hp₁ : p₁ - g ∈ H := mem_subgroupCosetFinset_iff.mp (hsub (mem_insert_self p₁ {p₂}))
  have hp₂ : p₂ - g ∈ H :=
    mem_subgroupCosetFinset_iff.mp (hsub (mem_insert_of_mem (mem_singleton_self p₂)))
  have hdiff := H.sub_mem hp₁ hp₂; rw [sub_sub_sub_cancel_right] at hdiff; exact hmem hdiff

variable {ι : Type*} [Fintype ι]
/-- Short-orbit / subgroup development `dev(F) ∪ {H + g | g : G}` adjoining the distinct right
cosets of `H : AddSubgroup G` to `Finset.differenceFamilyDevelopment F`. -/
noncomputable def subgroupDiffFamilyDevelopment (H : AddSubgroup G) (F : ι → Finset G) :
    Finset (Finset G) :=
  differenceFamilyDevelopment F ∪ subgroupBlockCosets H

/-- Definitional unfolding of `Finset.subgroupDiffFamilyDevelopment`. -/
lemma subgroupDiffFamilyDevelopment_def (H : AddSubgroup G) (F : ι → Finset G) :
    subgroupDiffFamilyDevelopment H F =
      differenceFamilyDevelopment F ∪ subgroupBlockCosets H := rfl

/-- Membership in `subgroupDiffFamilyDevelopment H F` splits over `differenceFamilyDevelopment F`
and `subgroupBlockCosets H`. -/
@[simp, grind =] lemma mem_subgroupDiffFamilyDevelopment_iff {H : AddSubgroup G}
    {F : ι → Finset G} {β : Finset G} : β ∈ subgroupDiffFamilyDevelopment H F ↔
      β ∈ differenceFamilyDevelopment F ∨ β ∈ subgroupBlockCosets H := mem_union

/-- For any `(v, u, k, l)`-relative difference family `F` relative to `H` with `2 ≤ k`, no
developed base block coincides with a coset of `H`. -/
theorem IsRelativeDifferenceFamily.disjoint_differenceFamilyDevelopment_subgroupBlockCosets
    {v u k l : ℕ} {H : AddSubgroup G} {F : ι → Finset G}
    (hF : IsRelativeDifferenceFamily v u k l H F) (hk : 2 ≤ k) :
    Disjoint (differenceFamilyDevelopment F) (subgroupBlockCosets H) := by
  rw [disjoint_left]; intro β hβF hβH
  rcases mem_differenceFamilyDevelopment_iff.mp hβF with ⟨i, g₁, rfl⟩
  rcases mem_subgroupBlockCosets_iff.mp hβH with ⟨g₂, heq⟩
  have hcard : 1 < #((F i).image (· + g₁)) := by
    rw [card_image_of_injective _ (add_left_injective g₁), hF.card_block i]; omega
  obtain ⟨p₁, p₂, hp₁, hp₂, hne⟩ := one_lt_card_iff.mp hcard
  have hp₁H : p₁ - g₂ ∈ H := mem_subgroupCosetFinset_iff.mp (heq.symm ▸ hp₁)
  have hp₂H : p₂ - g₂ ∈ H := mem_subgroupCosetFinset_iff.mp (heq.symm ▸ hp₂)
  have hdiffH : p₁ - p₂ ∈ H := by
    have hsub := H.sub_mem hp₁H hp₂H; rwa [sub_sub_sub_cancel_right] at hsub
  rcases mem_image.mp hp₁ with ⟨x, hx, rfl⟩; rcases mem_image.mp hp₂ with ⟨y, hy, rfl⟩
  have hxyH : x + -y ∈ H := by rwa [add_sub_add_right_eq] at hdiffH
  exact hne (by rw [hF.eq_of_sub_mem hx hy hxyH])

/-- For any `(v, k, k, 1)`-relative difference family `F` relative to `H` with `2 ≤ k`,
`#(subgroupDiffFamilyDevelopment H F) = Fintype.card ι * v + v / k`. -/
theorem IsRelativeDifferenceFamily.card_subgroupDiffFamilyDevelopment {v k : ℕ}
    {H : AddSubgroup G} {F : ι → Finset G} (hF : IsRelativeDifferenceFamily v k k 1 H F)
    (hk : 2 ≤ k) : #(subgroupDiffFamilyDevelopment H F) = Fintype.card ι * v + v / k := by
  rw [subgroupDiffFamilyDevelopment_def,
    card_union_of_disjoint (hF.disjoint_differenceFamilyDevelopment_subgroupBlockCosets hk),
    hF.card_differenceFamilyDevelopment hk]
  have hcosets := card_subgroupBlockCosets H
  rw [hF.card_addSubgroup, hF.card_addGroup] at hcosets
  rw [← hcosets, Nat.mul_div_cancel_left _ (by omega)]

/-- **Short-orbit BIBD development**: every `(v, k, k, 1)`-relative difference family `F` relative
to `H` with `2 ≤ k` develops via `Finset.subgroupDiffFamilyDevelopment H F` into a `(v, k, 1)`-BIBD.
-/
theorem IsRelativeDifferenceFamily.isBIBD_subgroupDiffFamilyDevelopment {v k : ℕ}
    {H : AddSubgroup G} {F : ι → Finset G} (hF : IsRelativeDifferenceFamily v k k 1 H F)
    (hk : 2 ≤ k) : (subgroupDiffFamilyDevelopment H F).IsBIBD v k 1 := by
  rw [isBIBD_iff]
  have hdisj := hF.disjoint_differenceFamilyDevelopment_subgroupBlockCosets hk
  refine ⟨hF.card_addGroup, Nat.one_pos, fun β hβ ↦ ?_, fun T hT ↦ ?_⟩
  · rcases mem_subgroupDiffFamilyDevelopment_iff.mp hβ with hβF | hβH
    · rcases mem_differenceFamilyDevelopment_iff.mp hβF with ⟨i, g, rfl⟩
      rw [card_image_of_injective _ (add_left_injective g), hF.card_block i]
    · rcases mem_subgroupBlockCosets_iff.mp hβH with ⟨g, rfl⟩
      rw [card_subgroupCosetFinset, hF.card_addSubgroup]
  · obtain ⟨p₁, p₂, hne, rfl⟩ := card_eq_two.mp hT
    have hdisj_flt : Disjoint ((differenceFamilyDevelopment F).filter ({p₁, p₂} ⊆ ·))
        ((subgroupBlockCosets H).filter ({p₁, p₂} ⊆ ·)) :=
      hdisj.mono (filter_subset _ _) (filter_subset _ _)
    rw [subgroupDiffFamilyDevelopment_def, filter_union, card_union_of_disjoint hdisj_flt,
      card_filter_pair_differenceFamilyDevelopment_of_injective (hF.injective_translate hk)]
    have hd0 : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
    by_cases hdH : p₁ - p₂ ∈ H
    · rw [card_filter_pair_subgroupBlockCosets_of_mem hdH, hF.sum_diffCount_eq_zero hd0 hdH]
    · rw [card_filter_pair_subgroupBlockCosets_of_notMem hdH, hF.sum_diffCount_eq_of_notMem hdH]

/-- Every `(v, k, k, 1)`-relative difference family `F` relative to `H` with `2 ≤ k` develops into
a `(k, 1)`-block design `(G, subgroupDiffFamilyDevelopment H F)`. -/
theorem IsRelativeDifferenceFamily.isBlockDesign_subgroupDiffFamilyDevelopment {v k : ℕ}
    {H : AddSubgroup G} {F : ι → Finset G} (hF : IsRelativeDifferenceFamily v k k 1 H F)
    (hk : 2 ≤ k) : Configuration.IsBlockDesign G (subgroupDiffFamilyDevelopment H F) k 1 :=
  (hF.isBIBD_subgroupDiffFamilyDevelopment hk).configurationIsBlockDesign

/-- Every `(v, k, k, 1)`-relative difference family `F` relative to `H` with `2 ≤ k` develops into
a Steiner `2`-design `(G, subgroupDiffFamilyDevelopment H F)` of block size `k`. -/
theorem IsRelativeDifferenceFamily.isSteinerTwoDesign_subgroupDiffFamilyDevelopment {v k : ℕ}
    {H : AddSubgroup G} {F : ι → Finset G} (hF : IsRelativeDifferenceFamily v k k 1 H F)
    (hk : 2 ≤ k) : Configuration.IsSteinerTwoDesign G (subgroupDiffFamilyDevelopment H F) k :=
  ((isBIBD_one_iff_configurationIsSteinerTwoDesign hk).mp
    (hF.isBIBD_subgroupDiffFamilyDevelopment hk)).2
end SubgroupDevelopment

end Finset

namespace ZMod
section ShortOrbitCosets
/-- When `0 < k` and `k ∣ v` in `ZMod v` (`[NeZero v]`), each coset
`Finset.subgroupCosetFinset (zmodOrderSubgroup v k) g` equals `(zmodOrderFinset v k).image (· + g)`.
-/
theorem subgroupCosetFinset_zmodOrderSubgroup {v k : ℕ} [NeZero v] (hk0 : 0 < k) (hk : k ∣ v)
    (g : ZMod v) : Finset.subgroupCosetFinset (zmodOrderSubgroup v k) g =
      (zmodOrderFinset v k).image (· + g) := by
  have hv : 0 < v := NeZero.pos v
  ext x; rw [Finset.mem_subgroupCosetFinset_iff_exists, Finset.mem_image]
  exact ⟨fun ⟨h, hh, hhg⟩ ↦ ⟨h, (mem_zmodOrderFinset_iff hv hk0 hk).mpr hh, hhg⟩,
    fun ⟨h, hh, hhg⟩ ↦ ⟨h, (mem_zmodOrderFinset_iff hv hk0 hk).mp hh, hhg⟩⟩

/-- Computable description of `Finset.subgroupBlockCosets (ZMod.zmodOrderSubgroup v k)` as the
image of `ZMod.zmodOrderFinset v k` under all right shifts in `ZMod v`. -/
theorem subgroupBlockCosets_zmodOrderSubgroup {v k : ℕ} [NeZero v] (hk0 : 0 < k) (hk : k ∣ v) :
    Finset.subgroupBlockCosets (zmodOrderSubgroup v k) =
      Finset.univ.image fun g : ZMod v ↦ (zmodOrderFinset v k).image (· + g) := by
  rw [Finset.subgroupBlockCosets_def]
  congr 1; funext g; exact subgroupCosetFinset_zmodOrderSubgroup hk0 hk g
end ShortOrbitCosets
end ZMod

namespace Finset
section MultiplierEquivAndSubgroups
variable {G : Type*} [AddGroup G] [DecidableEq G]
private lemma image_add_right_image_add_right (A : Finset G) (g₁ g₂ : G) :
    (A.image (· + g₁)).image (· + g₂) = A.image (· + (g₁ + g₂)) := by
  ext x; simp only [mem_image]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, (add_assoc a g₁ g₂).symm⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a + g₁, ⟨a, ha, rfl⟩, add_assoc a g₁ g₂⟩

private lemma image_add_right_neg_cancel (A : Finset G) (g : G) :
    (A.image (· + g)).image (· + -g) = A := by
  rw [image_add_right_image_add_right, add_neg_cancel]; ext x; simp

private lemma map_addEquiv_eq_image (φ : G ≃+ G) (A : Finset G) :
    A.map φ.toEmbedding = A.image φ := by ext x; rw [mem_map, mem_image]; rfl

private lemma map_addEquiv_image_add_right (φ : G ≃+ G) (A : Finset G) (g : G) :
    (A.image (· + g)).map φ.toEmbedding = (A.map φ.toEmbedding).image (· + φ g) := by
  rw [map_addEquiv_eq_image, map_addEquiv_eq_image, image_addEquiv_image_add_right]

private lemma map_symm_eq_image_of_map_eq_image {φ : G ≃+ G} {A B : Finset G} {c : G}
    (h : A.map φ.toEmbedding = B.image (· + c)) :
    B.map φ.symm.toEmbedding = A.image (· + -(φ.symm c)) := by
  have h1 : (A.map φ.toEmbedding).map φ.symm.toEmbedding = A := by ext x; simp
  have h2 := congrArg (fun S : Finset G ↦ S.map φ.symm.toEmbedding) h
  rw [h1, map_addEquiv_image_add_right] at h2
  have h3 := congrArg (fun S : Finset G ↦ S.image (· + -(φ.symm c))) h2
  rwa [image_add_right_neg_cancel, eq_comm] at h3

/-- Two base block families `F₁ : ι₁ → Finset G` and `F₂ : ι₂ → Finset G` are *multiplier
equivalent* if some group automorphism `φ : G ≃+ G`, index bijection `σ : ι₁ ≃ ι₂`, and per-block
shifts `c : ι₁ → G` satisfy `(F₁ i).map φ.toEmbedding = (F₂ (σ i)).image (· + c i)` for all `i`. -/
def AreMultiplierEquiv {ι₁ ι₂ : Type*} (F₁ : ι₁ → Finset G) (F₂ : ι₂ → Finset G) : Prop :=
  ∃ (φ : G ≃+ G) (σ : ι₁ ≃ ι₂) (c : ι₁ → G),
    ∀ i, (F₁ i).map φ.toEmbedding = (F₂ (σ i)).image (· + c i)

/-- Propositional equality unfolding `Finset.AreMultiplierEquiv`. -/
lemma areMultiplierEquiv_def {ι₁ ι₂ : Type*} (F₁ : ι₁ → Finset G) (F₂ : ι₂ → Finset G) :
    AreMultiplierEquiv F₁ F₂ = ∃ (φ : G ≃+ G) (σ : ι₁ ≃ ι₂) (c : ι₁ → G),
      ∀ i, (F₁ i).map φ.toEmbedding = (F₂ (σ i)).image (· + c i) := rfl

/-- Explicit characterization of `Finset.AreMultiplierEquiv`. -/
@[simp, grind =] lemma areMultiplierEquiv_iff {ι₁ ι₂ : Type*} {F₁ : ι₁ → Finset G}
    {F₂ : ι₂ → Finset G} : AreMultiplierEquiv F₁ F₂ ↔ ∃ (φ : G ≃+ G) (σ : ι₁ ≃ ι₂) (c : ι₁ → G),
      ∀ i, (F₁ i).map φ.toEmbedding = (F₂ (σ i)).image (· + c i) := Iff.rfl

/-- Pointwise existential characterization of `Finset.AreMultiplierEquiv` avoiding function-space
enumeration over `ι₁ → G`. -/
theorem areMultiplierEquiv_iff_forall_exists {ι₁ ι₂ : Type*} {F₁ : ι₁ → Finset G}
    {F₂ : ι₂ → Finset G} : AreMultiplierEquiv F₁ F₂ ↔ ∃ (φ : G ≃+ G) (σ : ι₁ ≃ ι₂),
      ∀ i, ∃ c : G, (F₁ i).map φ.toEmbedding = (F₂ (σ i)).image (· + c) := by
  rw [areMultiplierEquiv_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨c, hc⟩ i ↦ ⟨c i, hc i⟩, fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩⟩

/-- Decidable `Finset.AreMultiplierEquiv` on finite groups and finite index types. -/
instance instDecidableAreMultiplierEquiv {ι₁ ι₂ : Type*} [Fintype G] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (F₁ : ι₁ → Finset G) (F₂ : ι₂ → Finset G) :
    Decidable (AreMultiplierEquiv F₁ F₂) :=
  decidable_of_iff _ areMultiplierEquiv_iff_forall_exists.symm

/-- Multiplier equivalence of block families is reflexive. -/
@[refl] theorem AreMultiplierEquiv.refl {ι : Type*} (F : ι → Finset G) : AreMultiplierEquiv F F :=
  ⟨AddEquiv.refl G, Equiv.refl ι, fun _ ↦ 0, fun i ↦ by ext x; simp⟩

/-- Multiplier equivalence of block families is symmetric. -/
@[symm] theorem AreMultiplierEquiv.symm {ι₁ ι₂ : Type*} {F₁ : ι₁ → Finset G} {F₂ : ι₂ → Finset G}
    (h : AreMultiplierEquiv F₁ F₂) : AreMultiplierEquiv F₂ F₁ := by
  rcases h with ⟨φ, σ, c, hc⟩
  refine ⟨φ.symm, σ.symm, fun j ↦ -(φ.symm (c (σ.symm j))), fun j ↦ ?_⟩
  have hj := hc (σ.symm j); rw [σ.apply_symm_apply] at hj
  exact map_symm_eq_image_of_map_eq_image hj

/-- Multiplier equivalence of block families is transitive. -/
@[trans] theorem AreMultiplierEquiv.trans {ι₁ ι₂ ι₃ : Type*} {F₁ : ι₁ → Finset G}
    {F₂ : ι₂ → Finset G} {F₃ : ι₃ → Finset G} (h₁₂ : AreMultiplierEquiv F₁ F₂)
    (h₂₃ : AreMultiplierEquiv F₂ F₃) : AreMultiplierEquiv F₁ F₃ := by
  rcases h₁₂ with ⟨φ₁, σ₁, c₁, hc₁⟩; rcases h₂₃ with ⟨φ₂, σ₂, c₂, hc₂⟩
  refine ⟨φ₁.trans φ₂, σ₁.trans σ₂, fun i ↦ c₂ (σ₁ i) + φ₂ (c₁ i), fun i ↦ ?_⟩
  have hcomp : (F₁ i).map (φ₁.trans φ₂).toEmbedding =
      ((F₁ i).map φ₁.toEmbedding).map φ₂.toEmbedding := by ext x; simp
  rw [hcomp, hc₁ i, map_addEquiv_image_add_right, hc₂ (σ₁ i), image_add_right_image_add_right]; rfl

/-- Per-block right translation produces a multiplier-equivalent block family. -/
theorem areMultiplierEquiv_image_add_right {ι : Type*} (F : ι → Finset G) (c : ι → G) :
    AreMultiplierEquiv (fun i ↦ (F i).image (· + c i)) F :=
  ⟨AddEquiv.refl G, Equiv.refl ι, c, fun i ↦ by ext x; simp⟩

/-- Reindexing along `σ : ι₁ ≃ ι₂` produces a multiplier-equivalent block family. -/
theorem areMultiplierEquiv_comp {ι₁ ι₂ : Type*} (σ : ι₁ ≃ ι₂) (F : ι₂ → Finset G) :
    AreMultiplierEquiv (fun i ↦ F (σ i)) F :=
  ⟨AddEquiv.refl G, σ, fun _ ↦ 0, fun i ↦ by ext x; simp⟩

/-- Applying `φ : G ≃+ G` to every block produces a multiplier-equivalent block family. -/
theorem areMultiplierEquiv_map_addEquiv {ι : Type*} (φ : G ≃+ G) (F : ι → Finset G) :
    AreMultiplierEquiv (fun i ↦ (F i).map φ.toEmbedding) F :=
  ⟨φ.symm, Equiv.refl ι, fun _ ↦ 0, fun i ↦ by ext x; simp⟩

private lemma isDifferenceFamily_of_areMultiplierEquiv [Fintype G] {ι₁ ι₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] {v k l : ℕ} {F₁ : ι₁ → Finset G} {F₂ : ι₂ → Finset G}
    (h : AreMultiplierEquiv F₁ F₂) (hF₂ : IsDifferenceFamily v k l F₂) :
    IsDifferenceFamily v k l F₁ := by
  rcases h with ⟨φ, σ, c, hc⟩
  rw [← φ.isDifferenceFamily_map_iff, show (fun i ↦ (F₁ i).map φ.toEmbedding) =
    fun i ↦ (F₂ (σ i)).image (· + c i) from funext hc]
  have hcomp : IsDifferenceFamily v k l (fun i ↦ F₂ (σ i)) := by
    rw [isDifferenceFamily_iff] at hF₂ ⊢
    refine ⟨hF₂.1, fun i ↦ hF₂.2.1 (σ i), fun g hg ↦ ?_⟩
    rw [Equiv.sum_comp σ (fun i ↦ addDiffCount (F₂ i) (F₂ i) g)]; exact hF₂.2.2 g hg
  exact hcomp.image_add_right c

/-- Multiplier equivalence preserves and reflects `(v, k, l)`-difference families. -/
theorem AreMultiplierEquiv.isDifferenceFamily_iff [Fintype G] {ι₁ ι₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] {v k l : ℕ} {F₁ : ι₁ → Finset G} {F₂ : ι₂ → Finset G}
    (h : AreMultiplierEquiv F₁ F₂) :
    IsDifferenceFamily v k l F₁ ↔ IsDifferenceFamily v k l F₂ :=
  ⟨isDifferenceFamily_of_areMultiplierEquiv h.symm, isDifferenceFamily_of_areMultiplierEquiv h⟩

private lemma isRelativeDifferenceFamily_zmodOrderSubgroup_of_areMultiplierEquiv {v u k l : ℕ}
    [NeZero v] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {F₁ : ι₁ → Finset (ZMod v)}
    {F₂ : ι₂ → Finset (ZMod v)} (h : AreMultiplierEquiv F₁ F₂)
    (hF₂ : IsRelativeDifferenceFamily v u k l (ZMod.zmodOrderSubgroup v u) F₂) :
    IsRelativeDifferenceFamily v u k l (ZMod.zmodOrderSubgroup v u) F₁ := by
  rcases h with ⟨φ, σ, c, hc⟩
  rw [← φ.isRelativeDifferenceFamily_map_iff, φ.map_zmodOrderSubgroup,
    show (fun i ↦ (F₁ i).map φ.toEmbedding) =
      fun i ↦ (F₂ (σ i)).image (· + c i) from funext hc]
  have hcomp : IsRelativeDifferenceFamily v u k l (ZMod.zmodOrderSubgroup v u)
      (fun i ↦ F₂ (σ i)) := by
    rw [isRelativeDifferenceFamily_iff] at hF₂ ⊢
    refine ⟨hF₂.1, hF₂.2.1, fun i ↦ hF₂.2.2.1 (σ i), fun g hg ↦ ?_⟩
    rw [Equiv.sum_comp σ (fun i ↦ addDiffCount (F₂ i) (F₂ i) g)]; exact hF₂.2.2.2 g hg
  exact hcomp.image_add_right c

/-- In `ZMod v`, multiplier equivalence preserves and reflects `(v, u, k, l)`-relative difference
families relative to `ZMod.zmodOrderSubgroup v u`. -/
theorem AreMultiplierEquiv.isRelativeDifferenceFamily_zmodOrderSubgroup_iff {v u k l : ℕ}
    [NeZero v] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {F₁ : ι₁ → Finset (ZMod v)}
    {F₂ : ι₂ → Finset (ZMod v)} (h : AreMultiplierEquiv F₁ F₂) :
    IsRelativeDifferenceFamily v u k l (ZMod.zmodOrderSubgroup v u) F₁ ↔
      IsRelativeDifferenceFamily v u k l (ZMod.zmodOrderSubgroup v u) F₂ :=
  ⟨isRelativeDifferenceFamily_zmodOrderSubgroup_of_areMultiplierEquiv h.symm,
    isRelativeDifferenceFamily_zmodOrderSubgroup_of_areMultiplierEquiv h⟩

private lemma image_mem_differenceFamilyDevelopment_of_forall [Fintype G] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {φ : G ≃+ G} {σ : ι₁ ≃ ι₂} {c : ι₁ → G}
    {F₁ : ι₁ → Finset G} {F₂ : ι₂ → Finset G}
    (hc : ∀ i, (F₁ i).map φ.toEmbedding = (F₂ (σ i)).image (· + c i)) {β : Finset G}
    (hβ : β ∈ differenceFamilyDevelopment F₁) : β.image φ ∈ differenceFamilyDevelopment F₂ := by
  rcases mem_differenceFamilyDevelopment_iff.mp hβ with ⟨i, g, rfl⟩
  rw [image_addEquiv_image_add_right, ← map_addEquiv_eq_image, hc i,
    image_add_right_image_add_right]
  exact mem_differenceFamilyDevelopment_iff.mpr ⟨σ i, c i + φ g, rfl⟩

private lemma image_mem_subgroupBlockCosets_of_map_eq [Fintype G] {H : AddSubgroup G}
    {φ : G ≃+ G} (hH : H.map φ.toAddMonoidHom = H) {β : Finset G}
    (hβ : β ∈ subgroupBlockCosets H) : β.image φ ∈ subgroupBlockCosets H := by
  rcases mem_subgroupBlockCosets_iff.mp hβ with ⟨g, rfl⟩
  refine mem_subgroupBlockCosets_iff.mpr ⟨φ g, ?_⟩
  ext y; rw [mem_subgroupCosetFinset_iff, mem_image]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hmem : φ (φ.symm y - g) ∈ H.map φ.toAddMonoidHom := by
      rw [map_sub, φ.apply_symm_apply, hH]; exact hy
    rcases AddSubgroup.mem_map.mp hmem with ⟨h, hh, hheq⟩
    exact ⟨φ.symm y, mem_subgroupCosetFinset_iff.mpr (φ.injective hheq ▸ hh),
      φ.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩; rw [mem_subgroupCosetFinset_iff] at hx; rw [← map_sub, ← hH]
    exact AddSubgroup.mem_map_of_mem φ.toAddMonoidHom hx

private def isoOfImageMem {B₁ B₂ : Finset (Finset G)} (φ : G ≃+ G)
    (hfwd : ∀ {β}, β ∈ B₁ → β.image φ ∈ B₂) (hrev : ∀ {γ}, γ ∈ B₂ → γ.image φ.symm ∈ B₁) :
    Configuration.Iso G B₁ G B₂ where
  pointEquiv := φ.toEquiv
  lineEquiv := ⟨fun β ↦ ⟨β.val.image φ, hfwd β.property⟩, fun γ ↦ ⟨γ.val.image φ.symm, hrev
      γ.property⟩,
    fun _ ↦ Subtype.ext (by ext x; simp), fun _ ↦ Subtype.ext (by ext x; simp)⟩
  mem_iff' := fun {p β} ↦ by change φ p ∈ β.val.image φ ↔ p ∈ β.val; simp

/-- Multiplier-equivalent block families induce isomorphic set-family developments
`(G, differenceFamilyDevelopment F₁)` and `(G, differenceFamilyDevelopment F₂)`. -/
theorem AreMultiplierEquiv.nonempty_iso_differenceFamilyDevelopment [Fintype G] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {F₁ : ι₁ → Finset G} {F₂ : ι₂ → Finset G}
    (h : AreMultiplierEquiv F₁ F₂) : Nonempty (Configuration.Iso G (differenceFamilyDevelopment F₁)
      G (differenceFamilyDevelopment F₂)) := by
  rcases h with ⟨φ, σ, c, hc⟩
  have hsymm : ∀ j, (F₂ j).map φ.symm.toEmbedding =
      (F₁ (σ.symm j)).image (· + -(φ.symm (c (σ.symm j)))) := fun j ↦ by
    have hj := hc (σ.symm j); rw [σ.apply_symm_apply] at hj
    exact map_symm_eq_image_of_map_eq_image hj
  exact ⟨isoOfImageMem φ (image_mem_differenceFamilyDevelopment_of_forall hc)
    (image_mem_differenceFamilyDevelopment_of_forall hsymm)⟩

/-- Over a characteristic subgroup `H : AddSubgroup G`, multiplier-equivalent block families induce
isomorphic short-orbit developments `(G, subgroupDiffFamilyDevelopment H F₁)` and
`(G, subgroupDiffFamilyDevelopment H F₂)`. -/
theorem AreMultiplierEquiv.nonempty_iso_subgroupDiffFamilyDevelopment [Fintype G] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {H : AddSubgroup G}
    (hchar : ∀ φ : G ≃+ G, H.map φ.toAddMonoidHom = H) {F₁ : ι₁ → Finset G}
    {F₂ : ι₂ → Finset G} (h : AreMultiplierEquiv F₁ F₂) :
    Nonempty (Configuration.Iso G (subgroupDiffFamilyDevelopment H F₁) G
      (subgroupDiffFamilyDevelopment H F₂)) := by
  rcases h with ⟨φ, σ, c, hc⟩
  have hsymm : ∀ j, (F₂ j).map φ.symm.toEmbedding =
      (F₁ (σ.symm j)).image (· + -(φ.symm (c (σ.symm j)))) := fun j ↦ by
    have hj := hc (σ.symm j); rw [σ.apply_symm_apply] at hj
    exact map_symm_eq_image_of_map_eq_image hj
  exact ⟨isoOfImageMem φ
    (fun hβ ↦ (mem_subgroupDiffFamilyDevelopment_iff.mp hβ).elim
      (fun hF ↦ mem_subgroupDiffFamilyDevelopment_iff.mpr
        (Or.inl (image_mem_differenceFamilyDevelopment_of_forall hc hF)))
      (fun hH ↦ mem_subgroupDiffFamilyDevelopment_iff.mpr
        (Or.inr (image_mem_subgroupBlockCosets_of_map_eq (hchar φ) hH))))
    (fun hγ ↦ (mem_subgroupDiffFamilyDevelopment_iff.mp hγ).elim
      (fun hF ↦ mem_subgroupDiffFamilyDevelopment_iff.mpr
        (Or.inl (image_mem_differenceFamilyDevelopment_of_forall hsymm hF)))
      (fun hH ↦ mem_subgroupDiffFamilyDevelopment_iff.mpr
        (Or.inr (image_mem_subgroupBlockCosets_of_map_eq (hchar φ.symm) hH))))⟩

/-- In `ZMod v`, multiplier-equivalent block families induce isomorphic short-orbit developments
relative to `ZMod.zmodOrderSubgroup v k`. -/
theorem AreMultiplierEquiv.nonempty_iso_zmodSubgroupDiffFamilyDevelopment {v k : ℕ} [NeZero v]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {F₁ : ι₁ → Finset (ZMod v)}
    {F₂ : ι₂ → Finset (ZMod v)} (h : AreMultiplierEquiv F₁ F₂) :
    Nonempty (Configuration.Iso (ZMod v)
      (subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup v k) F₁) (ZMod v)
      (subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup v k) F₂)) :=
  h.nonempty_iso_subgroupDiffFamilyDevelopment fun φ ↦ φ.map_zmodOrderSubgroup

/-- An additive group automorphism `φ : G ≃+ G` is a *difference family multiplier* of
`F : ι → Finset G` if it permutes the base blocks of `F` up to right shifts. -/
def IsDiffFamilyMultiplier {ι : Type*} (φ : G ≃+ G) (F : ι → Finset G) : Prop :=
  ∃ (σ : Equiv.Perm ι) (c : ι → G), ∀ i, (F i).map φ.toEmbedding = (F (σ i)).image (· + c i)

/-- Propositional equality unfolding `Finset.IsDiffFamilyMultiplier`. -/
lemma isDiffFamilyMultiplier_def {ι : Type*} (φ : G ≃+ G) (F : ι → Finset G) :
    IsDiffFamilyMultiplier φ F = ∃ (σ : Equiv.Perm ι) (c : ι → G),
      ∀ i, (F i).map φ.toEmbedding = (F (σ i)).image (· + c i) := rfl

/-- Explicit characterization of `Finset.IsDiffFamilyMultiplier`. -/
@[simp, grind =] lemma isDiffFamilyMultiplier_iff {ι : Type*} {φ : G ≃+ G} {F : ι → Finset G} :
    IsDiffFamilyMultiplier φ F ↔ ∃ (σ : Equiv.Perm ι) (c : ι → G),
      ∀ i, (F i).map φ.toEmbedding = (F (σ i)).image (· + c i) := Iff.rfl

/-- Pointwise existential characterization of `Finset.IsDiffFamilyMultiplier` avoiding
enumeration of `ι → G`. -/
theorem isDiffFamilyMultiplier_iff_forall_exists {ι : Type*} {φ : G ≃+ G} {F : ι → Finset G} :
    IsDiffFamilyMultiplier φ F ↔ ∃ σ : Equiv.Perm ι,
      ∀ i, ∃ c : G, (F i).map φ.toEmbedding = (F (σ i)).image (· + c) := by
  rw [isDiffFamilyMultiplier_iff]
  exact exists_congr fun _ ↦
    ⟨fun ⟨c, hc⟩ i ↦ ⟨c i, hc i⟩, fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩⟩

/-- When every block `F i` contains `0`, the shift `c` in `Finset.IsDiffFamilyMultiplier φ F` can
be chosen of the form `φ x` for `x ∈ F i`. -/
theorem isDiffFamilyMultiplier_iff_exists_mem_of_zero_mem {ι : Type*} {φ : G ≃+ G}
    {F : ι → Finset G} (hzero : ∀ i, (0 : G) ∈ F i) :
    IsDiffFamilyMultiplier φ F ↔ ∃ σ : Equiv.Perm ι,
      ∀ i, ∃ x ∈ F i, (F i).map φ.toEmbedding = (F (σ i)).image (· + φ x) := by
  rw [isDiffFamilyMultiplier_iff_forall_exists]
  refine exists_congr fun σ ↦ forall_congr' fun i ↦ ⟨?_, fun ⟨x, _, hx⟩ ↦ ⟨φ x, hx⟩⟩
  rintro ⟨c, hc⟩
  have hc_mem : c ∈ (F i).map φ.toEmbedding := by
    rw [hc]; exact mem_image.mpr ⟨0, hzero (σ i), zero_add c⟩
  rcases mem_map.mp hc_mem with ⟨x, hx, rfl⟩; exact ⟨x, hx, hc⟩

/-- Decidable `Finset.IsDiffFamilyMultiplier` on finite groups and finite index types. -/
instance instDecidableIsDiffFamilyMultiplier {ι : Type*} [Fintype G] [Fintype ι] [DecidableEq ι]
    (φ : G ≃+ G) (F : ι → Finset G) : Decidable (IsDiffFamilyMultiplier φ F) :=
  decidable_of_iff _ isDiffFamilyMultiplier_iff_forall_exists.symm

/-- Every difference family multiplier witnesses `Finset.AreMultiplierEquiv F F`. -/
theorem IsDiffFamilyMultiplier.areMultiplierEquiv {ι : Type*} {φ : G ≃+ G} {F : ι → Finset G}
    (hφ : IsDiffFamilyMultiplier φ F) : AreMultiplierEquiv F F := ⟨φ, hφ⟩

/-- The identity automorphism `AddEquiv.refl G` is a multiplier of every block family `F`. -/
theorem isDiffFamilyMultiplier_refl {ι : Type*} (F : ι → Finset G) :
    IsDiffFamilyMultiplier (AddEquiv.refl G) F :=
  ⟨Equiv.refl ι, fun _ ↦ 0, fun i ↦ by ext x; simp⟩

/-- Composition of two difference family multipliers of `F` is a multiplier of `F`. -/
theorem IsDiffFamilyMultiplier.trans {ι : Type*} {φ ψ : G ≃+ G} {F : ι → Finset G}
    (hφ : IsDiffFamilyMultiplier φ F) (hψ : IsDiffFamilyMultiplier ψ F) :
    IsDiffFamilyMultiplier (φ.trans ψ) F := by
  rcases hφ with ⟨σ₁, c₁, hc₁⟩; rcases hψ with ⟨σ₂, c₂, hc₂⟩
  refine ⟨σ₁.trans σ₂, fun i ↦ c₂ (σ₁ i) + ψ (c₁ i), fun i ↦ ?_⟩
  have hcomp : (F i).map (φ.trans ψ).toEmbedding = ((F i).map φ.toEmbedding).map ψ.toEmbedding := by
    ext x; simp
  rw [hcomp, hc₁ i, map_addEquiv_image_add_right, hc₂ (σ₁ i), image_add_right_image_add_right]; rfl

/-- Inverse of a difference family multiplier of `F` is a multiplier of `F`. -/
theorem IsDiffFamilyMultiplier.symm {ι : Type*} {φ : G ≃+ G} {F : ι → Finset G}
    (hφ : IsDiffFamilyMultiplier φ F) : IsDiffFamilyMultiplier φ.symm F := by
  rcases hφ with ⟨σ, c, hc⟩
  refine ⟨σ.symm, fun j ↦ -(φ.symm (c (σ.symm j))), fun j ↦ ?_⟩
  have hj := hc (σ.symm j); rw [σ.apply_symm_apply] at hj
  exact map_symm_eq_image_of_map_eq_image hj

/-- Additive subgroup of `G ≃+ G` (`AddAut G`) of difference family multipliers of `F`. -/
def diffFamilyMultiplierAddSubgroup {ι : Type*} (F : ι → Finset G) : AddSubgroup (G ≃+ G) where
  carrier := {φ : G ≃+ G | IsDiffFamilyMultiplier φ F}
  add_mem' hφ hψ := by rw [Set.mem_ofPred_eq, AddAut.add_def]; exact hψ.trans hφ
  zero_mem' := by rw [Set.mem_ofPred_eq, AddAut.zero_def]; exact isDiffFamilyMultiplier_refl F
  neg_mem' hφ := by rw [Set.mem_ofPred_eq, AddAut.neg_def]; exact hφ.symm

/-- Carrier equality unfolding `Finset.diffFamilyMultiplierAddSubgroup`. -/
lemma diffFamilyMultiplierAddSubgroup_def {ι : Type*} (F : ι → Finset G) :
    (diffFamilyMultiplierAddSubgroup F : Set (G ≃+ G)) =
      {φ : G ≃+ G | IsDiffFamilyMultiplier φ F} := rfl

/-- Membership in `Finset.diffFamilyMultiplierAddSubgroup F` unfolds to `IsDiffFamilyMultiplier`. -/
@[simp, grind =] lemma mem_diffFamilyMultiplierAddSubgroup_iff {ι : Type*} {φ : G ≃+ G}
    {F : ι → Finset G} : φ ∈ diffFamilyMultiplierAddSubgroup F ↔ IsDiffFamilyMultiplier φ F :=
  Iff.rfl

/-- Decidable membership in `Finset.diffFamilyMultiplierAddSubgroup F` when `G` and `ι` are
finite. -/
instance instDecidableMemDiffFamilyMultiplierAddSubgroup {ι : Type*} [Fintype G] [Fintype ι]
    [DecidableEq ι] (F : ι → Finset G) (φ : G ≃+ G) :
    Decidable (φ ∈ diffFamilyMultiplierAddSubgroup F) :=
  inferInstanceAs (Decidable (IsDiffFamilyMultiplier φ F))

/-- Multiplicative subgroup of `Multiplicative (G ≃+ G)` of difference family multipliers of `F`. -/
def diffFamilyMultiplierSubgroup {ι : Type*} (F : ι → Finset G) :
    Subgroup (Multiplicative (G ≃+ G)) :=
  (diffFamilyMultiplierAddSubgroup F).toSubgroup

/-- Carrier equality unfolding `Finset.diffFamilyMultiplierSubgroup`. -/
lemma diffFamilyMultiplierSubgroup_def {ι : Type*} (F : ι → Finset G) :
    (diffFamilyMultiplierSubgroup F : Set (Multiplicative (G ≃+ G))) =
      {φ : Multiplicative (G ≃+ G) | IsDiffFamilyMultiplier (Multiplicative.toAdd φ) F} := rfl

/-- Membership in `Finset.diffFamilyMultiplierSubgroup F` via `Multiplicative.toAdd`. -/
@[simp, grind =] lemma mem_diffFamilyMultiplierSubgroup_iff {ι : Type*}
    {φ : Multiplicative (G ≃+ G)} {F : ι → Finset G} :
    φ ∈ diffFamilyMultiplierSubgroup F ↔ IsDiffFamilyMultiplier (Multiplicative.toAdd φ) F :=
  Iff.rfl

/-- Compatibility between `diffFamilyMultiplierAddSubgroup` and `diffFamilyMultiplierSubgroup`. -/
theorem toSubgroup_diffFamilyMultiplierAddSubgroup {ι : Type*} (F : ι → Finset G) :
    AddSubgroup.toSubgroup (diffFamilyMultiplierAddSubgroup F) =
      diffFamilyMultiplierSubgroup F := rfl

/-- Decidable membership in `Finset.diffFamilyMultiplierSubgroup F` when `G` and `ι` are finite. -/
instance instDecidableMemDiffFamilyMultiplierSubgroup {ι : Type*} [Fintype G] [Fintype ι]
    [DecidableEq ι] (F : ι → Finset G) (φ : Multiplicative (G ≃+ G)) :
    Decidable (φ ∈ diffFamilyMultiplierSubgroup F) :=
  inferInstanceAs (Decidable (IsDiffFamilyMultiplier (Multiplicative.toAdd φ) F))

section InducedCollineations
variable [Fintype G] {ι : Type*} [Fintype ι]
/-- Every difference family multiplier of `F` maps blocks of `differenceFamilyDevelopment F` into
`differenceFamilyDevelopment F`. -/
theorem IsDiffFamilyMultiplier.image_mem_differenceFamilyDevelopment {φ : G ≃+ G}
    {F : ι → Finset G} (hφ : IsDiffFamilyMultiplier φ F) {β : Finset G}
    (hβ : β ∈ differenceFamilyDevelopment F) : β.image φ ∈ differenceFamilyDevelopment F := by
  rcases hφ with ⟨σ, c, hc⟩; exact image_mem_differenceFamilyDevelopment_of_forall hc hβ

/-- Permutation of `differenceFamilyDevelopment F` induced by a multiplier `φ` of `F`. -/
def IsDiffFamilyMultiplier.developmentEquiv {φ : G ≃+ G} {F : ι → Finset G}
    (hφ : IsDiffFamilyMultiplier φ F) :
    differenceFamilyDevelopment F ≃ differenceFamilyDevelopment F :=
  ⟨fun β ↦ ⟨β.val.image φ, hφ.image_mem_differenceFamilyDevelopment β.property⟩,
    fun β ↦ ⟨β.val.image φ.symm, hφ.symm.image_mem_differenceFamilyDevelopment β.property⟩,
    fun _ ↦ Subtype.ext (by ext x; simp), fun _ ↦ Subtype.ext (by ext x; simp)⟩

/-- Forward block action of `Finset.IsDiffFamilyMultiplier.developmentEquiv`. -/
@[simp, grind =] lemma IsDiffFamilyMultiplier.coe_developmentEquiv {φ : G ≃+ G} {F : ι → Finset G}
    (hφ : IsDiffFamilyMultiplier φ F) (β : differenceFamilyDevelopment F) :
    (hφ.developmentEquiv β : Finset G) = β.val.image φ := rfl

/-- Inverse block action of `Finset.IsDiffFamilyMultiplier.developmentEquiv`. -/
@[simp, grind =] lemma IsDiffFamilyMultiplier.coe_developmentEquiv_symm {φ : G ≃+ G}
    {F : ι → Finset G} (hφ : IsDiffFamilyMultiplier φ F) (β : differenceFamilyDevelopment F) :
    (hφ.developmentEquiv.symm β : Finset G) = β.val.image φ.symm := rfl

/-- Every difference family multiplier `φ` of `F` induces a `Configuration.Collineation` of
`(G, differenceFamilyDevelopment F)`. -/
def IsDiffFamilyMultiplier.toCollineation {φ : G ≃+ G} {F : ι → Finset G}
    (hφ : IsDiffFamilyMultiplier φ F) :
    Configuration.Collineation G (differenceFamilyDevelopment F) where
  pointEquiv := φ.toEquiv
  lineEquiv := hφ.developmentEquiv
  mem_iff' {p l} := by change φ p ∈ l.val.image φ ↔ p ∈ l.val; simp

/-- Definitional unfolding of `Finset.IsDiffFamilyMultiplier.toCollineation`. -/
lemma IsDiffFamilyMultiplier.toCollineation_def {φ : G ≃+ G} {F : ι → Finset G}
    (hφ : IsDiffFamilyMultiplier φ F) :
    hφ.toCollineation = ⟨⟨φ.toEquiv, hφ.developmentEquiv, hφ.toCollineation.mem_iff'⟩⟩ := rfl

/-- Point bijection of `Finset.IsDiffFamilyMultiplier.toCollineation`. -/
@[simp, grind =] lemma IsDiffFamilyMultiplier.toCollineation_pointEquiv {φ : G ≃+ G}
    {F : ι → Finset G} (hφ : IsDiffFamilyMultiplier φ F) :
    hφ.toCollineation.pointEquiv = φ.toEquiv := rfl

/-- Line bijection of `Finset.IsDiffFamilyMultiplier.toCollineation`. -/
@[simp, grind =] lemma IsDiffFamilyMultiplier.toCollineation_lineEquiv {φ : G ≃+ G}
    {F : ι → Finset G} (hφ : IsDiffFamilyMultiplier φ F) :
    hφ.toCollineation.lineEquiv = hφ.developmentEquiv := rfl
end InducedCollineations

section ZModSubgroupCollineations
variable {v k : ℕ} [NeZero v] {ι : Type*} [Fintype ι]
/-- In `ZMod v`, every difference family multiplier of `F` preserves
`subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup v k) F`. -/
theorem IsDiffFamilyMultiplier.image_mem_zmodSubgroupDiffFamilyDevelopment
    {φ : ZMod v ≃+ ZMod v} {F : ι → Finset (ZMod v)} (hφ : IsDiffFamilyMultiplier φ F)
    {β : Finset (ZMod v)}
    (hβ : β ∈ subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup v k) F) :
    β.image φ ∈ subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup v k) F := by
  rcases mem_subgroupDiffFamilyDevelopment_iff.mp hβ with hF | hH
  · exact mem_subgroupDiffFamilyDevelopment_iff.mpr
      (Or.inl (hφ.image_mem_differenceFamilyDevelopment hF))
  · exact mem_subgroupDiffFamilyDevelopment_iff.mpr
      (Or.inr (image_mem_subgroupBlockCosets_of_map_eq φ.map_zmodOrderSubgroup hH))

/-- Permutation of `subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup v k) F` induced by a
difference family multiplier `φ` of `F` in `ZMod v`. -/
def IsDiffFamilyMultiplier.zmodSubgroupDevelopmentEquiv {φ : ZMod v ≃+ ZMod v}
    {F : ι → Finset (ZMod v)} (hφ : IsDiffFamilyMultiplier φ F) :
    subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup v k) F ≃
      subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup v k) F :=
  ⟨fun β ↦ ⟨β.val.image φ, hφ.image_mem_zmodSubgroupDiffFamilyDevelopment β.property⟩,
    fun β ↦ ⟨β.val.image φ.symm, hφ.symm.image_mem_zmodSubgroupDiffFamilyDevelopment β.property⟩,
    fun _ ↦ Subtype.ext (by ext x; simp), fun _ ↦ Subtype.ext (by ext x; simp)⟩

/-- Forward block action of `Finset.IsDiffFamilyMultiplier.zmodSubgroupDevelopmentEquiv`. -/
@[simp, grind =] lemma IsDiffFamilyMultiplier.coe_zmodSubgroupDevelopmentEquiv
    {φ : ZMod v ≃+ ZMod v} {F : ι → Finset (ZMod v)} (hφ : IsDiffFamilyMultiplier φ F)
    (β : subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup v k) F) :
    (hφ.zmodSubgroupDevelopmentEquiv β : Finset (ZMod v)) = β.val.image φ := rfl

/-- Inverse block action of `Finset.IsDiffFamilyMultiplier.zmodSubgroupDevelopmentEquiv`. -/
@[simp, grind =] lemma IsDiffFamilyMultiplier.coe_zmodSubgroupDevelopmentEquiv_symm
    {φ : ZMod v ≃+ ZMod v} {F : ι → Finset (ZMod v)} (hφ : IsDiffFamilyMultiplier φ F)
    (β : subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup v k) F) :
    (hφ.zmodSubgroupDevelopmentEquiv.symm β : Finset (ZMod v)) = β.val.image φ.symm := rfl

/-- Every difference family multiplier `φ` of `F` in `ZMod v` induces a
`Configuration.Collineation` of
`(ZMod v, subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup v k) F)`. -/
def IsDiffFamilyMultiplier.toZModSubgroupCollineation {φ : ZMod v ≃+ ZMod v}
    {F : ι → Finset (ZMod v)} (hφ : IsDiffFamilyMultiplier φ F) :
    Configuration.Collineation (ZMod v)
      (subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup v k) F) where
  pointEquiv := φ.toEquiv
  lineEquiv := hφ.zmodSubgroupDevelopmentEquiv
  mem_iff' {p l} := by change φ p ∈ l.val.image φ ↔ p ∈ l.val; simp

/-- Definitional unfolding of `Finset.IsDiffFamilyMultiplier.toZModSubgroupCollineation`. -/
lemma IsDiffFamilyMultiplier.toZModSubgroupCollineation_def {φ : ZMod v ≃+ ZMod v}
    {F : ι → Finset (ZMod v)} (hφ : IsDiffFamilyMultiplier φ F) :
    hφ.toZModSubgroupCollineation (k := k) =
      ⟨⟨φ.toEquiv, hφ.zmodSubgroupDevelopmentEquiv,
        (hφ.toZModSubgroupCollineation (k := k)).mem_iff'⟩⟩ := rfl

/-- Point bijection of `Finset.IsDiffFamilyMultiplier.toZModSubgroupCollineation`. -/
@[simp, grind =] lemma IsDiffFamilyMultiplier.toZModSubgroupCollineation_pointEquiv
    {φ : ZMod v ≃+ ZMod v} {F : ι → Finset (ZMod v)} (hφ : IsDiffFamilyMultiplier φ F) :
    (hφ.toZModSubgroupCollineation (k := k)).pointEquiv = φ.toEquiv := rfl

/-- Line bijection of `Finset.IsDiffFamilyMultiplier.toZModSubgroupCollineation`. -/
@[simp, grind =] lemma IsDiffFamilyMultiplier.toZModSubgroupCollineation_lineEquiv
    {φ : ZMod v ≃+ ZMod v} {F : ι → Finset (ZMod v)} (hφ : IsDiffFamilyMultiplier φ F) :
    (hφ.toZModSubgroupCollineation (k := k)).lineEquiv = hφ.zmodSubgroupDevelopmentEquiv := rfl
end ZModSubgroupCollineations
end MultiplierEquivAndSubgroups
end Finset

namespace ZMod
section UnitAddAutBridge
/-- Additive group automorphism of `ZMod v` given by left multiplication by `u : (ZMod v)ˣ`. -/
def unitAddEquiv {v : ℕ} (u : (ZMod v)ˣ) : ZMod v ≃+ ZMod v where
  toFun x := (u : ZMod v) * x
  invFun x := (↑u⁻¹ : ZMod v) * x
  left_inv x := by dsimp; rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by dsimp; rw [← mul_assoc, Units.mul_inv, one_mul]
  map_add' x y := mul_add (u : ZMod v) x y

/-- Definitional unfolding of `ZMod.unitAddEquiv`. -/
lemma unitAddEquiv_def {v : ℕ} (u : (ZMod v)ˣ) :
    unitAddEquiv u = ⟨⟨fun x ↦ (u : ZMod v) * x, fun x ↦ (↑u⁻¹ : ZMod v) * x,
      (unitAddEquiv u).left_inv, (unitAddEquiv u).right_inv⟩,
      fun x y ↦ mul_add (u : ZMod v) x y⟩ := rfl

/-- Forward evaluation of `ZMod.unitAddEquiv`. -/
@[simp, grind =] lemma unitAddEquiv_apply {v : ℕ} (u : (ZMod v)ˣ) (x : ZMod v) :
    unitAddEquiv u x = (u : ZMod v) * x := rfl

/-- Inverse evaluation of `ZMod.unitAddEquiv`. -/
@[simp, grind =] lemma unitAddEquiv_symm_apply {v : ℕ} (u : (ZMod v)ˣ) (x : ZMod v) :
    (unitAddEquiv u).symm x = (↑u⁻¹ : ZMod v) * x := rfl

/-- `ZMod.unitAddEquiv` maps `1 : (ZMod v)ˣ` to `AddEquiv.refl (ZMod v)`. -/
@[simp, grind =] lemma unitAddEquiv_one {v : ℕ} :
    unitAddEquiv (1 : (ZMod v)ˣ) = AddEquiv.refl (ZMod v) := by ext x; simp

/-- `ZMod.unitAddEquiv` maps `u⁻¹` to `(unitAddEquiv u).symm`. -/
@[simp, grind =] lemma unitAddEquiv_inv {v : ℕ} (u : (ZMod v)ˣ) :
    unitAddEquiv u⁻¹ = (unitAddEquiv u).symm := by ext x; rfl

/-- `ZMod.unitAddEquiv` converts unit multiplication into composition (`+` in `AddAut (ZMod v)`). -/
theorem unitAddEquiv_mul {v : ℕ} (u₁ u₂ : (ZMod v)ˣ) :
    unitAddEquiv (u₁ * u₂) = unitAddEquiv u₁ + unitAddEquiv u₂ := by
  ext x; rw [unitAddEquiv_apply, Units.val_mul, mul_assoc]; rfl

/-- Every additive automorphism `φ : ZMod v ≃+ ZMod v` acts as left multiplication by `φ 1`. -/
theorem addEquiv_apply_eq_mul {v : ℕ} (φ : ZMod v ≃+ ZMod v) (x : ZMod v) :
    φ x = φ 1 * x := by
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ZMod v) = x := by
    rcases v with _ | v
    · exact ⟨x, Int.cast_id⟩
    · exact ⟨x.val, by rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  calc φ (n : ZMod v) = φ (n • (1 : ZMod v)) := by rw [zsmul_one]
    _ = n • φ 1 := map_zsmul φ n 1
    _ = (n : ZMod v) * φ 1 := by rw [zsmul_eq_mul]
    _ = φ 1 * (n : ZMod v) := mul_comm _ _

/-- `ZMod.unitAddEquiv` is injective on `(ZMod v)ˣ`. -/
theorem unitAddEquiv_injective {v : ℕ} : Function.Injective (unitAddEquiv (v := v)) := by
  intro u₁ u₂ heq; exact Units.ext (by simpa using AddEquiv.congr_fun heq 1)

/-- Every additive automorphism `φ : ZMod v ≃+ ZMod v` has the form `ZMod.unitAddEquiv u` for a
unit `u : (ZMod v)ˣ`. -/
theorem exists_unitAddEquiv_eq {v : ℕ} (φ : ZMod v ≃+ ZMod v) :
    ∃ u : (ZMod v)ˣ, unitAddEquiv u = φ := by
  have hmul : φ 1 * φ.symm 1 = 1 := by
    rw [← addEquiv_apply_eq_mul φ (φ.symm 1), φ.apply_symm_apply]
  exact ⟨⟨φ 1, φ.symm 1, hmul, by rwa [mul_comm]⟩,
    AddEquiv.ext fun x ↦ (addEquiv_apply_eq_mul φ x).symm⟩

/-- Canonical bijection between `(ZMod v)ˣ` and `ZMod v ≃+ ZMod v`. -/
def unitAddEquivEquiv {v : ℕ} : (ZMod v)ˣ ≃ (ZMod v ≃+ ZMod v) where
  toFun := unitAddEquiv
  invFun φ :=
    have hmul : φ 1 * φ.symm 1 = 1 := by
      rw [← addEquiv_apply_eq_mul φ (φ.symm 1), φ.apply_symm_apply]
    ⟨φ 1, φ.symm 1, hmul, by rwa [mul_comm]⟩
  left_inv u := Units.ext (by simp)
  right_inv φ := AddEquiv.ext fun x ↦ (addEquiv_apply_eq_mul φ x).symm

/-- Forward evaluation of `ZMod.unitAddEquivEquiv`. -/
@[simp, grind =] lemma unitAddEquivEquiv_apply {v : ℕ} (u : (ZMod v)ˣ) :
    unitAddEquivEquiv u = unitAddEquiv u := rfl

/-- Inverse evaluation of `ZMod.unitAddEquivEquiv` coerced to `ZMod v`. -/
@[simp, grind =] lemma coe_unitAddEquivEquiv_symm {v : ℕ} (φ : ZMod v ≃+ ZMod v) :
    ((unitAddEquivEquiv.symm φ : (ZMod v)ˣ) : ZMod v) = φ 1 := rfl

/-- Canonical multiplicative group isomorphism `(ZMod v)ˣ ≃* Multiplicative (ZMod v ≃+ ZMod v)`. -/
def unitAddAut (v : ℕ) : (ZMod v)ˣ ≃* Multiplicative (ZMod v ≃+ ZMod v) where
  toFun u := Multiplicative.ofAdd (unitAddEquiv u)
  invFun φ := unitAddEquivEquiv.symm (Multiplicative.toAdd φ)
  left_inv u := unitAddEquivEquiv.left_inv u
  right_inv φ := congrArg Multiplicative.ofAdd
    (unitAddEquivEquiv.right_inv (Multiplicative.toAdd φ))
  map_mul' u₁ u₂ := by rw [unitAddEquiv_mul, ofAdd_add]

/-- Forward evaluation of `ZMod.unitAddAut`. -/
@[simp, grind =] lemma unitAddAut_apply {v : ℕ} (u : (ZMod v)ˣ) :
    unitAddAut v u = Multiplicative.ofAdd (unitAddEquiv u) := rfl

/-- Inverse evaluation of `ZMod.unitAddAut` coerced to `ZMod v`. -/
@[simp, grind =] lemma coe_unitAddAut_symm {v : ℕ} (φ : Multiplicative (ZMod v ≃+ ZMod v)) :
    (((unitAddAut v).symm φ : (ZMod v)ˣ) : ZMod v) = (Multiplicative.toAdd φ) 1 := rfl

/-- The cardinality of `Finset.diffFamilyMultiplierAddSubgroup F` for `F : ι → Finset (ZMod v)`
equals the number of units `u : (ZMod v)ˣ` such that `ZMod.unitAddEquiv u` is a multiplier of
`F`. -/
theorem card_diffFamilyMultiplierAddSubgroup_eq {v : ℕ} [NeZero v] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (F : ι → Finset (ZMod v)) :
    Fintype.card (Finset.diffFamilyMultiplierAddSubgroup F) =
      (Finset.univ.filter fun u : (ZMod v)ˣ ↦
        Finset.IsDiffFamilyMultiplier (unitAddEquiv u) F).card := by
  have hequiv : {u : (ZMod v)ˣ // Finset.IsDiffFamilyMultiplier (unitAddEquiv u) F} ≃
      {φ : ZMod v ≃+ ZMod v // φ ∈ Finset.diffFamilyMultiplierAddSubgroup F} :=
    Equiv.subtypeEquiv unitAddEquivEquiv
      fun _ ↦ Finset.mem_diffFamilyMultiplierAddSubgroup_iff.symm
  rw [← Fintype.card_congr hequiv, Fintype.card_subtype]

/-- Coprime-residue reformulation of `ZMod.card_diffFamilyMultiplierAddSubgroup_eq`, filtering
directly over `Finset.univ : Finset (ZMod v)` rather than `(ZMod v)ˣ`. -/
theorem card_diffFamilyMultiplierAddSubgroup_eq_card_filter_coprime {v : ℕ} [NeZero v]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Finset (ZMod v)) :
    Fintype.card (Finset.diffFamilyMultiplierAddSubgroup F) =
      ((Finset.univ : Finset (ZMod v)).filter fun a : ZMod v ↦
        ∃ h : Nat.Coprime a.val v,
          Finset.IsDiffFamilyMultiplier (unitAddEquiv (ZMod.unitOfCoprime a.val h)) F).card := by
  rw [card_diffFamilyMultiplierAddSubgroup_eq]
  refine Finset.card_bij (fun u _ ↦ (u : ZMod v)) ?_ ?_ ?_
  · intro u hu; rw [Finset.mem_filter] at hu ⊢
    have hcop : Nat.Coprime (u : ZMod v).val v := ZMod.val_coe_unit_coprime u
    have hu_eq : ZMod.unitOfCoprime (u : ZMod v).val hcop = u := by
      ext; simp [ZMod.coe_unitOfCoprime]
    exact ⟨Finset.mem_univ _, hcop, hu_eq.symm ▸ hu.2⟩
  · intro u₁ _ u₂ _ heq; exact Units.ext heq
  · intro a ha; rw [Finset.mem_filter] at ha; rcases ha.2 with ⟨hcop, hmul⟩
    have ha_coe : (ZMod.unitOfCoprime a.val hcop : ZMod v) = a := by
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    exact ⟨ZMod.unitOfCoprime a.val hcop, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmul⟩, ha_coe⟩
end UnitAddAutBridge
end ZMod

namespace Finset
section Witnesses
/-- Indexed development of `![{0, 1, 4}, {0, 2, 7}]` in `ZMod 13` forms a `(3, 1)`-block design on
`26` blocks. -/
theorem isBlockDesign_developedBlock_zmod_thirteen :
    Configuration.IsBlockDesign (ZMod 13)
      (DevelopedBlock ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}]) 3 1 ∧
    Fintype.card (DevelopedBlock ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}]) = 26 := by
  refine ⟨isDifferenceFamily_zmod_thirteen.isBlockDesign_developedBlock, ?_⟩
  rw [card_developedBlock, Fintype.card_fin, ZMod.card 13]

/-- Set-family development of `![{0, 1, 4}, {0, 2, 7}]` in `ZMod 13` is a `(13, 3, 1)`-BIBD and
Steiner `2`-design with `26` blocks. -/
theorem isBIBD_and_steiner_differenceFamilyDevelopment_zmod_thirteen :
    (differenceFamilyDevelopment ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}]).IsBIBD 13 3 1 ∧
    Configuration.IsSteinerTwoDesign (ZMod 13)
      (differenceFamilyDevelopment ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}]) 3 ∧
    #(differenceFamilyDevelopment ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}]) = 26 :=
  ⟨isDifferenceFamily_zmod_thirteen.isBIBD_differenceFamilyDevelopment (by decide),
    isDifferenceFamily_zmod_thirteen.isSteinerTwoDesign_differenceFamilyDevelopment (by decide),
    isDifferenceFamily_zmod_thirteen.card_differenceFamilyDevelopment (by decide)⟩

/-- Short-orbit development of `![{0, 7, 9}, {0, 11, 12}]` relative to
`ZMod.zmodOrderSubgroup 15 3` in `ZMod 15` is a `(15, 3, 1)`-BIBD and Steiner `2`-design with
`35` blocks. -/
theorem isBIBD_and_steiner_subgroupDiffFamilyDevelopment_zmod_fifteen :
    (subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup 15 3)
      ![({0, 7, 9} : Finset (ZMod 15)), {0, 11, 12}]).IsBIBD 15 3 1 ∧
    Configuration.IsSteinerTwoDesign (ZMod 15)
      (subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup 15 3)
        ![({0, 7, 9} : Finset (ZMod 15)), {0, 11, 12}]) 3 ∧
    #(subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup 15 3)
      ![({0, 7, 9} : Finset (ZMod 15)), {0, 11, 12}]) = 35 :=
  ⟨isRelativeDifferenceFamily_zmod_fifteen.isBIBD_subgroupDiffFamilyDevelopment (by decide),
    isRelativeDifferenceFamily_zmod_fifteen.isSteinerTwoDesign_subgroupDiffFamilyDevelopment
      (by decide),
    isRelativeDifferenceFamily_zmod_fifteen.card_subgroupDiffFamilyDevelopment (by decide)⟩

/-- Positive nontrivial witness for `Finset.AreMultiplierEquiv`: `![{0, 1, 4}, {0, 2, 7}]` and its
negated mirror `![{0, 3, 4}, {0, 5, 7}]` in `ZMod 13` are multiplier equivalent via `-1`. -/
theorem areMultiplierEquiv_mirror_zmod_thirteen :
    AreMultiplierEquiv ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}]
      ![({0, 3, 4} : Finset (ZMod 13)), {0, 5, 7}] := by
  refine ⟨ZMod.unitAddEquiv (-1), Equiv.refl (Fin 2), ![9, 6], fun i ↦ ?_⟩; fin_cases i <;> decide

/-- Negative non-tautology witness for `Finset.AreMultiplierEquiv` in `ZMod 13`. -/
theorem not_areMultiplierEquiv_zmod_thirteen :
    ¬ AreMultiplierEquiv ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}]
      ![({0, 1, 2} : Finset (ZMod 13)), {0, 3, 6}] := fun h ↦
  not_isDifferenceFamily_zmod_thirteen
    (h.isDifferenceFamily_iff.mp isDifferenceFamily_zmod_thirteen)

/-- Positive and negative witnesses for `Finset.IsDiffFamilyMultiplier` in `ZMod 13`: `3` is a
multiplier of `![{0, 1, 4}, {0, 2, 7}]`, `-1` is not, and the multiplier group has order `3`. -/
theorem card_diffFamilyMultiplierAddSubgroup_zmod_thirteen :
    IsDiffFamilyMultiplier (ZMod.unitAddEquiv (ZMod.unitOfCoprime 3 (by decide)))
      ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}] ∧
    ¬ IsDiffFamilyMultiplier (ZMod.unitAddEquiv (-1))
      ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}] ∧
    Fintype.card (diffFamilyMultiplierAddSubgroup
      ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}]) = 3 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [ZMod.card_diffFamilyMultiplierAddSubgroup_eq]; decide
end Witnesses
end Finset
