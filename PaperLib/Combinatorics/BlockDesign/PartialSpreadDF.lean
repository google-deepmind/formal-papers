module

public import PaperLib.Combinatorics.BlockDesign.AdditiveDesign
public import Mathlib.Data.Nat.ModEq

/-!
# Partial-Spread, Relative, Ordinary, and Additive Difference Families

Multiset difference lists `Finset.diffMultiset` on additive groups, partial spreads
`AddSubgroup.IsPartialSpread` and uniform partial spreads `AddSubgroup.IsUniformPartialSpread`,
partial-spread, relative, ordinary, and additive difference families
(`AddSubgroup.IsPartialSpreadDF`, `AddSubgroup.IsSimplePartialSpreadDF`,
`AddSubgroup.IsRelativeDF`, `AddSubgroup.IsSimpleRelativeDF`, `AddSubgroup.IsOrdinaryDF`,
`AddSubgroup.IsSimpleOrdinaryDF`, `AddSubgroup.IsAdditivePartialSpreadDF`,
`AddSubgroup.IsSimpleAdditivePartialSpreadDF`, `AddSubgroup.IsAdditiveRelativeDF`,
`AddSubgroup.IsSimpleAdditiveRelativeDF`), necessary arithmetic and `2`-torsion conditions for
`(G, {k^s}, k, 1)`-difference families, transport along additive group isomorphisms, and concrete
non-degenerate witnesses.

## Main declarations

- `Finset.diffMultiset`, `Finset.diffMultiset_def`, `Finset.card_diffMultiset`,
  `Finset.count_diffMultiset_zero`, `Finset.count_diffMultiset_of_ne`,
  `Finset.diffMultiset_image_add_right`, `Finset.diffMultiset_map`,
  `Finset.diffMultiset_map_addEquiv`: multiset difference lists of finite subsets of an additive
  group.
- `AddSubgroup.IsPartialSpread`, `AddSubgroup.IsUniformPartialSpread`,
  `AddSubgroup.IsUniformPartialSpread.card_biUnion_erase_zero`,
  `AddSubgroup.IsUniformPartialSpread.card_filter_exists_mem`,
  `AddSubgroup.IsUniformPartialSpread.card_filter_forall_notMem`: partial spreads and punctured
  union counting.
- `AddSubgroup.IsPartialSpreadDF`, `AddSubgroup.IsSimplePartialSpreadDF`,
  `AddSubgroup.IsPartialSpreadDF.nodup_of_eq_one`, `AddSubgroup.IsRelativeDF`,
  `AddSubgroup.IsSimpleRelativeDF`, `AddSubgroup.IsOrdinaryDF`, `AddSubgroup.IsSimpleOrdinaryDF`,
  `AddSubgroup.IsAdditivePartialSpreadDF`, `AddSubgroup.IsSimpleAdditivePartialSpreadDF`,
  `AddSubgroup.IsAdditiveRelativeDF`, `AddSubgroup.IsSimpleAdditiveRelativeDF`,
  `AddSubgroup.isAdditivePartialSpreadDF_singleton_iff`,
  `AddSubgroup.isSimpleAdditivePartialSpreadDF_singleton_iff`: partial-spread, relative, ordinary,
  and additive difference families and singleton-spread bridge equivalences.
- `AddSubgroup.IsSimplePartialSpreadDF.card_mul_sub_one_eq`,
  `AddSubgroup.IsSimplePartialSpreadDF.dvd_card`,
  `AddSubgroup.IsSimplePartialSpreadDF.sub_one_dvd_div_card_sub_one`,
  `AddSubgroup.IsSimplePartialSpreadDF.div_card_mod_eq_one`,
  `AddSubgroup.IsSimplePartialSpreadDF.spread_card_mod_eq_one`,
  `AddSubgroup.IsSimplePartialSpreadDF.two_torsion_mem_biUnion`: necessary conditions for
  `(G, {k^s}, k, 1)`-difference families.
- `AddEquiv.diffMultiset_map`, `AddEquiv.isPartialSpread_map_iff`,
  `AddEquiv.isUniformPartialSpread_map_iff`, `AddEquiv.isPartialSpreadDF_map_iff`,
  `AddEquiv.isSimplePartialSpreadDF_map_iff`, `AddEquiv.isAdditivePartialSpreadDF_map_iff`,
  `AddEquiv.isAdditiveRelativeDF_map_iff`: invariance under additive group isomorphisms.
- `AddSubgroup.isSimpleOrdinaryDF_zero_one_three_zmod_seven`,
  `AddSubgroup.not_isSimpleAdditivePartialSpreadDF_zero_one_three_zmod_seven`,
  `AddSubgroup.isSimpleAdditivePartialSpreadDF_paleySevenDiffSet`,
  `AddSubgroup.isSimpleRelativeDF_zmod_three_prod`: positive and negative difference-family
  witnesses on `ZMod 7` and `ZMod 3 × ZMod 3`.

## References

* Marco Buratti, Anamari Nakić, *Super-regular Steiner 2-designs*, arXiv:2202.04588 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Finset

section DiffMultiset

variable {G : Type*}

/-- Multiset of nonzero differences `x - y` (`x, y ∈ B`) of a finite subset `B ⊆ G`, defined by
subtracting `B.card` copies of `0` from the multiset of all pairwise differences `p.1 - p.2`. -/
noncomputable def diffMultiset [AddGroup G] (B : Finset G) : Multiset G := by
  classical
  exact ((B.val.product B.val).map fun p ↦ p.1 - p.2) - Multiset.replicate B.card 0

/-- Definitional unfolding of `Finset.diffMultiset`. -/
lemma diffMultiset_def [AddGroup G] (B : Finset G) :
    B.diffMultiset =
      (by classical exact
        ((B.val.product B.val).map fun p ↦ p.1 - p.2) - Multiset.replicate B.card 0) :=
  by rfl

/-- Explicit expression for `Finset.diffMultiset` using an in-context `[DecidableEq G]`. -/
lemma diffMultiset_eq [AddGroup G] [DecidableEq G] (B : Finset G) :
    B.diffMultiset =
      ((B.val.product B.val).map fun p ↦ p.1 - p.2) - Multiset.replicate B.card 0 := by
  rw [diffMultiset_def]
  congr!

private lemma count_map_sub_eq_card_filter [AddGroup G] [DecidableEq G] (B : Finset G) (d : G) :
    (((B.val.product B.val).map fun p ↦ p.1 - p.2).count d) =
      #((B ×ˢ B).filter fun p ↦ p.1 - p.2 = d) := by
  rw [Multiset.count_map]
  change ((B ×ˢ B).val.filter fun p ↦ d = p.1 - p.2).card =
    #((B ×ˢ B).filter fun p ↦ p.1 - p.2 = d)
  rw [← Finset.filter_val]
  congr 1
  exact Finset.val_inj.mpr (Finset.filter_congr fun _ _ ↦ eq_comm)

private lemma count_map_sub_zero [AddGroup G] [DecidableEq G] (B : Finset G) :
    (((B.val.product B.val).map fun p ↦ p.1 - p.2).count 0) = B.card := by
  rw [count_map_sub_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ (rfl : x₁ = x₂)
    rw [mem_filter] at hp₁ hp₂
    exact Prod.ext rfl ((sub_eq_zero.mp hp₁.2).symm.trans (sub_eq_zero.mp hp₂.2))
  · intro x hx
    exact ⟨(x, x), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, sub_self x⟩, rfl⟩

private lemma replicate_card_le_map_sub [AddGroup G] (B : Finset G) :
    Multiset.replicate B.card 0 ≤ (B.val.product B.val).map fun p ↦ p.1 - p.2 := by
  classical
  rw [Multiset.le_iff_count]
  intro d
  by_cases hd : d = 0
  · subst hd
    rw [Multiset.count_replicate_self, count_map_sub_zero]
  · simp [Multiset.count_replicate, Ne.symm hd]

/-- The difference multiset `B.diffMultiset` has cardinality `B.card * (B.card - 1)`. -/
@[simp, grind =]
theorem card_diffMultiset [AddGroup G] (B : Finset G) :
    B.diffMultiset.card = B.card * (B.card - 1) := by
  classical
  rw [diffMultiset_eq, Multiset.card_sub (replicate_card_le_map_sub B), Multiset.card_map,
    Multiset.card_replicate]
  change (B ×ˢ B).val.card - B.card = B.card * (B.card - 1)
  rw [← Finset.card_def, Finset.card_product, Nat.mul_sub_left_distrib, mul_one]

/-- Zero has multiplicity `0` in `B.diffMultiset`. -/
@[simp, grind =]
theorem count_diffMultiset_zero [AddGroup G] [DecidableEq G] (B : Finset G) :
    B.diffMultiset.count 0 = 0 := by
  rw [diffMultiset_eq, Multiset.count_sub, count_map_sub_zero, Multiset.count_replicate_self,
    Nat.sub_self]

/-- For `d ≠ 0`, the multiplicity of `d` in `B.diffMultiset` equals
`#((B ×ˢ B).filter fun p ↦ p.1 - p.2 = d)`. -/
theorem count_diffMultiset_of_ne [AddGroup G] [DecidableEq G] (B : Finset G)
    {d : G} (hd : d ≠ 0) :
    B.diffMultiset.count d = #((B ×ˢ B).filter fun p ↦ p.1 - p.2 = d) := by
  rw [diffMultiset_eq, Multiset.count_sub, count_map_sub_eq_card_filter]
  simp [Multiset.count_replicate, Ne.symm hd]

/-- For `d ≠ 0`, the multiplicity of `d` in `B.diffMultiset` equals `addDiffCount B B d`. -/
lemma count_diffMultiset_of_ne_eq_addDiffCount [AddGroup G] [DecidableEq G] (B : Finset G)
    {d : G} (hd : d ≠ 0) :
    B.diffMultiset.count d = addDiffCount B B d := by
  rw [count_diffMultiset_of_ne B hd, addDiffCount_def]
  congr 2
  ext p
  rw [sub_eq_add_neg]

/-- Membership characterization for `Finset.diffMultiset`: `d ∈ B.diffMultiset` iff `d = x - y` for
distinct `x, y ∈ B`. -/
@[simp, grind =]
lemma mem_diffMultiset_iff [AddGroup G] {B : Finset G} {d : G} :
    d ∈ B.diffMultiset ↔ ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x - y = d := by
  classical
  rw [← Multiset.count_pos]
  by_cases hd : d = 0
  · subst hd
    rw [count_diffMultiset_zero]
    simp only [lt_self_iff_false, false_iff, not_exists, not_and]
    intro x _ y _ hne hsub
    exact hne (sub_eq_zero.mp hsub)
  · rw [count_diffMultiset_of_ne B hd, Finset.card_pos]
    constructor
    · rintro ⟨⟨x, y⟩, hp⟩
      rw [mem_filter, mem_product] at hp
      exact ⟨x, hp.1.1, y, hp.1.2, fun hxy ↦ hd (by rw [← hp.2, hxy, sub_self]), hp.2⟩
    · rintro ⟨x, hx, y, hy, _, hxy⟩
      exact ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hxy⟩⟩

/-- Right translation `B.image (· + g)` preserves `B.diffMultiset` in any additive group. -/
theorem diffMultiset_image_add_right [AddGroup G] [DecidableEq G] (B : Finset G) (g : G) :
    (B.image (· + g)).diffMultiset = B.diffMultiset := by
  ext d
  by_cases hd : d = 0
  · subst hd
    simp only [count_diffMultiset_zero]
  · rw [count_diffMultiset_of_ne _ hd, count_diffMultiset_of_ne _ hd]
    refine Finset.card_bij (fun p _ ↦ (p.1 - g, p.2 - g)) ?_ ?_ ?_
    · rintro ⟨x', y'⟩ hp
      rw [mem_filter, mem_product] at hp ⊢
      rcases mem_image.mp hp.1.1 with ⟨x, hx, rfl⟩
      rcases mem_image.mp hp.1.2 with ⟨y, hy, rfl⟩
      simp only [add_sub_cancel_right]
      exact ⟨⟨hx, hy⟩, by rw [← hp.2, add_sub_add_right_eq_sub]⟩
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      injection heq with hx hy
      exact Prod.ext (sub_left_inj.mp hx) (sub_left_inj.mp hy)
    · rintro ⟨x, y⟩ hp
      rw [mem_filter, mem_product] at hp
      exact ⟨(x + g, y + g), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem _ hp.1.1, mem_image_of_mem _ hp.1.2⟩,
        by dsimp only; rw [add_sub_add_right_eq_sub, hp.2]⟩, by simp⟩

/-- Mapping along an injective `AddMonoidHom` commutes with `Finset.diffMultiset`. -/
theorem diffMultiset_map {H : Type*} [AddGroup G] [AddGroup H]
    (f : G →+ H) (hf : Function.Injective f) (B : Finset G) :
    (B.map ⟨f, hf⟩).diffMultiset = B.diffMultiset.map f := by
  classical
  ext y
  by_cases hy : ∃ d : G, f d = y
  · rcases hy with ⟨d, rfl⟩
    rw [Multiset.count_map_eq_count' f _ hf]
    by_cases hd : d = 0
    · subst hd
      rw [map_zero, count_diffMultiset_zero, count_diffMultiset_zero]
    · have hfd : f d ≠ 0 := fun h0 ↦ hd (hf (h0.trans (map_zero f).symm))
      rw [count_diffMultiset_of_ne _ hfd, count_diffMultiset_of_ne _ hd]
      refine Finset.card_bij (fun p hp ↦
          (Classical.choose (mem_map.mp (mem_product.mp (mem_filter.mp hp).1).1),
           Classical.choose (mem_map.mp (mem_product.mp (mem_filter.mp hp).1).2))) ?_ ?_ ?_
      · rintro ⟨x', y'⟩ hp
        rw [mem_filter, mem_product] at hp ⊢
        have hx := Classical.choose_spec (mem_map.mp hp.1.1)
        have hy' := Classical.choose_spec (mem_map.mp hp.1.2)
        have hx2 : f (Classical.choose (mem_map.mp hp.1.1)) = x' := hx.2
        have hy2 : f (Classical.choose (mem_map.mp hp.1.2)) = y' := hy'.2
        refine ⟨⟨hx.1, hy'.1⟩, hf ?_⟩
        dsimp only
        rw [map_sub, hx2, hy2, hp.2]
      · rintro ⟨x₁', y₁'⟩ hp₁ ⟨x₂', y₂'⟩ hp₂ heq
        rw [mem_filter, mem_product] at hp₁ hp₂
        have hx₁ := Classical.choose_spec (mem_map.mp hp₁.1.1)
        have hy₁ := Classical.choose_spec (mem_map.mp hp₁.1.2)
        have hx₂ := Classical.choose_spec (mem_map.mp hp₂.1.1)
        have hy₂ := Classical.choose_spec (mem_map.mp hp₂.1.2)
        injection heq with hx hy'
        exact Prod.ext (hx₁.2.symm.trans ((congrArg f hx).trans hx₂.2))
          (hy₁.2.symm.trans ((congrArg f hy').trans hy₂.2))
      · rintro ⟨x, y₀⟩ hp
        rw [mem_filter, mem_product] at hp
        refine ⟨(f x, f y₀), mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_map_of_mem _ hp.1.1, mem_map_of_mem _ hp.1.2⟩,
          by dsimp only; rw [← map_sub, hp.2]⟩, ?_⟩
        have hx := Classical.choose_spec (mem_map.mp (mem_map_of_mem ⟨f, hf⟩ hp.1.1))
        have hy₀ := Classical.choose_spec (mem_map.mp (mem_map_of_mem ⟨f, hf⟩ hp.1.2))
        exact Prod.ext (hf hx.2) (hf hy₀.2)
  · have hfilt : (B.diffMultiset.filter fun x ↦ y = f x) = 0 :=
      Multiset.filter_eq_nil.mpr fun x _ hfx ↦ hy ⟨x, hfx.symm⟩
    rw [Multiset.count_map, hfilt, Multiset.card_zero]
    have hy0 : y ≠ 0 := fun h0 ↦ hy ⟨0, h0 ▸ map_zero f⟩
    rw [count_diffMultiset_of_ne _ hy0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x', y'⟩ hp hsub
    rw [mem_product, mem_map, mem_map] at hp
    rcases hp with ⟨⟨x, _, rfl⟩, ⟨y₀, _, rfl⟩⟩
    exact hy ⟨x - y₀, (map_sub f x y₀).trans hsub⟩

/-- Mapping along an `AddEquiv` commutes with `Finset.diffMultiset`. -/
theorem diffMultiset_map_addEquiv {H : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) (B : Finset G) :
    (B.map e.toEmbedding).diffMultiset = B.diffMultiset.map e :=
  diffMultiset_map e.toAddMonoidHom e.injective B

end DiffMultiset

end Finset

namespace AddSubgroup

section PartialSpread

variable {G : Type*}

/-- A finite collection `ℋ : Finset (AddSubgroup G)` is a *partial spread*
(`AddSubgroup.IsPartialSpread`) if distinct subgroups in `ℋ` intersect trivially:
`H₁ ⊓ H₂ = ⊥`. -/
def IsPartialSpread [AddGroup G] (ℋ : Finset (AddSubgroup G)) : Prop :=
  ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, H₁ ≠ H₂ → H₁ ⊓ H₂ = ⊥

/-- Definitional unfolding of `AddSubgroup.IsPartialSpread`. -/
lemma isPartialSpread_def [AddGroup G] (ℋ : Finset (AddSubgroup G)) :
    IsPartialSpread ℋ = ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, H₁ ≠ H₂ → H₁ ⊓ H₂ = ⊥ :=
  by rfl

/-- Characterization of `AddSubgroup.IsPartialSpread`. -/
@[simp, grind =]
lemma isPartialSpread_iff [AddGroup G] {ℋ : Finset (AddSubgroup G)} :
    IsPartialSpread ℋ ↔ ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, H₁ ≠ H₂ → H₁ ⊓ H₂ = ⊥ :=
  Iff.rfl

/-- The empty collection of subgroups is a partial spread. -/
lemma isPartialSpread_empty [AddGroup G] : IsPartialSpread (∅ : Finset (AddSubgroup G)) := by
  simp [isPartialSpread_iff]

/-- Any singleton collection `{H}` of subgroups is a partial spread. -/
lemma isPartialSpread_singleton [AddGroup G] (H : AddSubgroup G) :
    IsPartialSpread ({H} : Finset (AddSubgroup G)) := by
  simp [isPartialSpread_iff]

/-- In a partial spread `ℋ`, any nonzero element lying in both `H₁ ∈ ℋ` and `H₂ ∈ ℋ` forces
`H₁ = H₂`. -/
lemma IsPartialSpread.eq_of_mem_of_mem_of_ne_zero [AddGroup G] {ℋ : Finset (AddSubgroup G)}
    (hℋ : IsPartialSpread ℋ) {H₁ H₂ : AddSubgroup G} (h₁ : H₁ ∈ ℋ) (h₂ : H₂ ∈ ℋ)
    {g : G} (hg₁ : g ∈ H₁) (hg₂ : g ∈ H₂) (hg0 : g ≠ 0) : H₁ = H₂ := by
  by_contra hne
  have hmem : g ∈ H₁ ⊓ H₂ := ⟨hg₁, hg₂⟩
  rw [hℋ H₁ h₁ H₂ h₂ hne, mem_bot] at hmem
  exact hg0 hmem

/-- The punctured sets `(H : Set G) \ {0}` (`H ∈ ℋ`) of a partial spread are pairwise disjoint. -/
lemma IsPartialSpread.pairwiseDisjoint_punctured [AddGroup G] {ℋ : Finset (AddSubgroup G)}
    (hℋ : IsPartialSpread ℋ) :
    (ℋ : Set (AddSubgroup G)).PairwiseDisjoint fun H : AddSubgroup G ↦ (H : Set G) \ {0} := by
  intro H₁ h₁ H₂ h₂ hne
  refine Set.disjoint_left.mpr ?_
  rintro g ⟨hg₁, hg0⟩ ⟨hg₂, -⟩
  exact hne (hℋ.eq_of_mem_of_mem_of_ne_zero h₁ h₂ hg₁ hg₂ hg0)

/-- In a finite group, the punctured finsets `(Finset.univ.filter (· ∈ H)).erase 0` (`H ∈ ℋ`) of
a partial spread are pairwise disjoint. -/
lemma IsPartialSpread.pairwiseDisjoint_erase_zero [AddGroup G] [Fintype G]
    {ℋ : Finset (AddSubgroup G)} (hℋ : IsPartialSpread ℋ) :
    (ℋ : Set (AddSubgroup G)).PairwiseDisjoint
      fun H : AddSubgroup G ↦
        ((by classical exact (Finset.univ.filter (· ∈ H)).erase 0) : Finset G) := by
  classical
  intro H₁ h₁ H₂ h₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro g hg₁ hg₂
  rw [Finset.mem_erase, Finset.mem_filter] at hg₁ hg₂
  exact hne (hℋ.eq_of_mem_of_mem_of_ne_zero h₁ h₂ hg₁.2.2 hg₂.2.2 hg₁.1)

/-- A partial spread `ℋ` is *uniform* of type `{k^s}` (`AddSubgroup.IsUniformPartialSpread ℋ k s`)
if `ℋ.card = s` and every subgroup `H ∈ ℋ` has `Nat.card H = k`. -/
def IsUniformPartialSpread [AddGroup G] (ℋ : Finset (AddSubgroup G)) (k s : ℕ) : Prop :=
  IsPartialSpread ℋ ∧ ℋ.card = s ∧ ∀ H ∈ ℋ, Nat.card H = k

/-- Definitional unfolding of `AddSubgroup.IsUniformPartialSpread`. -/
lemma isUniformPartialSpread_def [AddGroup G] (ℋ : Finset (AddSubgroup G)) (k s : ℕ) :
    IsUniformPartialSpread ℋ k s =
      (IsPartialSpread ℋ ∧ ℋ.card = s ∧ ∀ H ∈ ℋ, Nat.card H = k) :=
  by rfl

/-- Characterization of `AddSubgroup.IsUniformPartialSpread`. -/
@[simp, grind =]
lemma isUniformPartialSpread_iff [AddGroup G] {ℋ : Finset (AddSubgroup G)} {k s : ℕ} :
    IsUniformPartialSpread ℋ k s ↔
      IsPartialSpread ℋ ∧ ℋ.card = s ∧ ∀ H ∈ ℋ, Nat.card H = k :=
  Iff.rfl

/-- Underlying partial-spread property of `AddSubgroup.IsUniformPartialSpread`. -/
lemma IsUniformPartialSpread.isPartialSpread [AddGroup G] {ℋ : Finset (AddSubgroup G)} {k s : ℕ}
    (hℋ : IsUniformPartialSpread ℋ k s) : IsPartialSpread ℋ :=
  hℋ.1

/-- Number of subgroups in a uniform partial spread of type `{k^s}`. -/
lemma IsUniformPartialSpread.card [AddGroup G] {ℋ : Finset (AddSubgroup G)} {k s : ℕ}
    (hℋ : IsUniformPartialSpread ℋ k s) : ℋ.card = s :=
  hℋ.2.1

/-- Order of every subgroup in a uniform partial spread of type `{k^s}`. -/
lemma IsUniformPartialSpread.natCard_eq [AddGroup G] {ℋ : Finset (AddSubgroup G)} {k s : ℕ}
    (hℋ : IsUniformPartialSpread ℋ k s) {H : AddSubgroup G} (hH : H ∈ ℋ) : Nat.card H = k :=
  hℋ.2.2 H hH

private lemma card_filter_mem_subgroup [AddGroup G] [Fintype G] (H : AddSubgroup G)
    [DecidablePred (· ∈ H)] :
    (Finset.univ.filter (· ∈ H)).card = Nat.card H := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- In a finite group, the union of the punctured subgroups `(Finset.univ.filter (· ∈ H)).erase 0`
across a uniform partial spread `ℋ` of type `{k^s}` has cardinality `s * (k - 1)`. -/
theorem IsUniformPartialSpread.card_biUnion_erase_zero [AddGroup G] [Fintype G]
    {ℋ : Finset (AddSubgroup G)} {k s : ℕ} (hℋ : IsUniformPartialSpread ℋ k s) :
    (by
      classical
      exact ℋ.biUnion fun H ↦ (Finset.univ.filter (· ∈ H)).erase 0 : Finset G).card =
      s * (k - 1) := by
  classical
  rw [Finset.card_biUnion hℋ.isPartialSpread.pairwiseDisjoint_erase_zero]
  calc
    ∑ H ∈ ℋ, ((Finset.univ.filter (· ∈ H)).erase 0).card
      = ∑ _H ∈ ℋ, (k - 1) := by
          refine Finset.sum_congr rfl fun H hH ↦ ?_
          have h0 : (0 : G) ∈ Finset.univ.filter (· ∈ H) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩
          rw [Finset.card_erase_of_mem h0, card_filter_mem_subgroup H, hℋ.natCard_eq hH]
    _ = s * (k - 1) := by rw [Finset.sum_const, smul_eq_mul, hℋ.card]

/-- In a general additive group, when `1 ≤ k`, the union `⋃ H ∈ ℋ, ((H : Set G) \ {0})` of the
punctured subgroups of a uniform partial spread of type `{k^s}` has `Nat.card` equal to
`s * (k - 1)`. -/
theorem IsUniformPartialSpread.natCard_biUnion_diff_singleton [AddGroup G]
    {ℋ : Finset (AddSubgroup G)} {k s : ℕ} (hℋ : IsUniformPartialSpread ℋ k s) (hk : 1 ≤ k) :
    Nat.card (⋃ H ∈ ℋ, ((H : Set G) \ {0})) = s * (k - 1) := by
  classical
  have hfinH : ∀ H ∈ ℋ, (H : Set G).Finite := fun H hH ↦ by
    have hfin : Finite H := Nat.finite_of_card_ne_zero (by rw [hℋ.natCard_eq hH]; omega)
    exact Set.finite_coe_iff.mpr hfin
  let Hfin : ∀ H ∈ ℋ, Finset G := fun H hH ↦ (hfinH H hH).toFinset
  have hfinU : (⋃ H ∈ ℋ, ((H : Set G) \ {0})).Finite :=
    ℋ.finite_toSet.biUnion fun H hH ↦ (hfinH H hH).sdiff
  have heq : hfinU.toFinset = ℋ.attach.biUnion fun H ↦ (Hfin H.val H.property).erase 0 := by
    ext g
    simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Set.mem_sdiff, SetLike.mem_coe,
      Set.mem_singleton_iff, exists_prop, Finset.mem_biUnion, Finset.mem_attach,
      Finset.mem_erase, ne_eq, true_and, Subtype.exists, Hfin]
    tauto
  have hdisj : (ℋ.attach : Set ↥ℋ).PairwiseDisjoint fun H ↦ (Hfin H.val H.property).erase 0 := by
    intro H₁ _ H₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hg₁ hg₂
    rw [Finset.mem_erase, Set.Finite.mem_toFinset, SetLike.mem_coe] at hg₁ hg₂
    exact hne (Subtype.ext (hℋ.isPartialSpread.eq_of_mem_of_mem_of_ne_zero
      H₁.property H₂.property hg₁.2 hg₂.2 hg₁.1))
  rw [Nat.card_coe_set_eq, ← hfinU.coe_toFinset, Set.ncard_coe_finset, heq,
    Finset.card_biUnion hdisj]
  calc
    ∑ H ∈ ℋ.attach, ((Hfin H.val H.property).erase 0).card
      = ∑ _H ∈ ℋ.attach, (k - 1) := by
          refine Finset.sum_congr rfl fun H _ ↦ ?_
          have h0 : (0 : G) ∈ Hfin H.val H.property :=
            (Set.Finite.mem_toFinset (hfinH H.val H.property)).mpr H.val.zero_mem
          rw [Finset.card_erase_of_mem h0, ← Set.ncard_coe_finset,
            Set.Finite.coe_toFinset (hfinH H.val H.property)]
          change Nat.card H.val - 1 = k - 1
          rw [hℋ.natCard_eq H.property]
    _ = s * (k - 1) := by simp [hℋ.card]

/-- When `1 ≤ s`, the set `{g : G | ∃ H ∈ ℋ, g ∈ H}` covered by a uniform partial spread of type
`{k^s}` in a finite group has cardinality `1 + s * (k - 1)`. -/
theorem IsUniformPartialSpread.card_filter_exists_mem [AddGroup G] [Fintype G]
    {ℋ : Finset (AddSubgroup G)} {k s : ℕ} (hℋ : IsUniformPartialSpread ℋ k s) (hs : 1 ≤ s) :
    (by
      classical
      exact Finset.univ.filter fun g : G ↦ ∃ H ∈ ℋ, g ∈ H : Finset G).card =
      1 + s * (k - 1) := by
  classical
  have hne : ℋ.Nonempty := Finset.card_pos.mp (hℋ.card.symm ▸ hs)
  rcases hne with ⟨H₀, hH₀⟩
  let P : Finset G := ℋ.biUnion fun H ↦ (Finset.univ.filter (· ∈ H)).erase 0
  have h0P : (0 : G) ∉ P := by
    simp [P]
  have heq : (Finset.univ.filter fun g : G ↦ ∃ H ∈ ℋ, g ∈ H) = insert 0 P := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_erase, ne_eq, P]
    constructor
    · rintro ⟨H, hH, hgH⟩
      by_cases hg0 : g = 0
      · exact Or.inl hg0
      · exact Or.inr ⟨H, hH, hg0, hgH⟩
    · rintro (rfl | ⟨H, hH, _, hgH⟩)
      · exact ⟨H₀, hH₀, H₀.zero_mem⟩
      · exact ⟨H, hH, hgH⟩
  rw [heq, Finset.card_insert_of_notMem h0P, hℋ.card_biUnion_erase_zero, Nat.add_comm]

/-- When `1 ≤ s`, the complement `{g : G | ∀ H ∈ ℋ, g ∉ H}` of a uniform partial spread of type
`{k^s}` in a finite group has cardinality `(Fintype.card G - 1) - s * (k - 1)`. -/
theorem IsUniformPartialSpread.card_filter_forall_notMem [AddGroup G] [Fintype G]
    {ℋ : Finset (AddSubgroup G)} {k s : ℕ} (hℋ : IsUniformPartialSpread ℋ k s) (hs : 1 ≤ s) :
    (by
      classical
      exact Finset.univ.filter fun g : G ↦ ∀ H ∈ ℋ, g ∉ H : Finset G).card =
      (Fintype.card G - 1) - s * (k - 1) := by
  classical
  have hne : ℋ.Nonempty := Finset.card_pos.mp (hℋ.card.symm ▸ hs)
  rcases hne with ⟨H₀, hH₀⟩
  let P : Finset G := ℋ.biUnion fun H ↦ (Finset.univ.filter (· ∈ H)).erase 0
  have hsub : P ⊆ (Finset.univ : Finset G).erase 0 := by
    intro g hg
    rw [Finset.mem_biUnion] at hg
    rcases hg with ⟨H, _, hgH⟩
    rw [Finset.mem_erase] at hgH ⊢
    exact ⟨hgH.1, Finset.mem_univ _⟩
  have hbij : (Finset.univ.filter fun g : G ↦ ∀ H ∈ ℋ, g ∉ H).card =
      ((Finset.univ : Finset G).erase 0 \ P).card := by
    refine Finset.card_bij (fun g _ ↦ g) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro g hg
      rw [Finset.mem_filter] at hg
      rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_biUnion]
      refine ⟨⟨fun hg0 ↦ hg.2 H₀ hH₀ (hg0 ▸ H₀.zero_mem), Finset.mem_univ _⟩, ?_⟩
      rintro ⟨H, hH, hgH⟩
      rw [Finset.mem_erase, Finset.mem_filter] at hgH
      exact hg.2 H hH hgH.2.2
    · intro g hg
      rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_biUnion] at hg
      refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun H hH hgH ↦ ?_⟩, rfl⟩
      exact hg.2 ⟨H, hH, Finset.mem_erase.mpr
        ⟨hg.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgH⟩⟩⟩
  rw [hbij, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, hℋ.card_biUnion_erase_zero]

/-- In a finite group, a uniform partial spread of type `{k^s}` satisfies
`s * (k - 1) ≤ Fintype.card G - 1`. -/
lemma IsUniformPartialSpread.mul_sub_one_le_card_sub_one [AddGroup G] [Fintype G]
    {ℋ : Finset (AddSubgroup G)} {k s : ℕ} (hℋ : IsUniformPartialSpread ℋ k s) :
    s * (k - 1) ≤ Fintype.card G - 1 := by
  classical
  let P : Finset G := ℋ.biUnion fun H ↦ (Finset.univ.filter (· ∈ H)).erase 0
  have hsub : P ⊆ (Finset.univ : Finset G).erase 0 := by
    intro g hg
    rw [Finset.mem_biUnion] at hg
    rcases hg with ⟨H, _, hgH⟩
    rw [Finset.mem_erase] at hgH ⊢
    exact ⟨hgH.1, Finset.mem_univ _⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    hℋ.card_biUnion_erase_zero] at hle

end PartialSpread

section PartialSpreadDFDefs

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A multiset `ℱ : Multiset (Finset G)` of `k`-subsets of a finite abelian group `G` is a
*(G, ℋ, k, l)-partial-spread difference family* (`AddSubgroup.IsPartialSpreadDF`) if `ℋ` is a
partial spread, `0 < l`, every `B ∈ ℱ` has cardinality `k`, and the multiset sum of
`Finset.diffMultiset B` over `B ∈ ℱ` equals `l` copies of `{g : G | ∀ H ∈ ℋ, g ∉ H}`. -/
def IsPartialSpreadDF (ℱ : Multiset (Finset G)) (ℋ : Finset (AddSubgroup G)) (k l : ℕ) :
    Prop :=
  IsPartialSpread ℋ ∧ 0 < l ∧ (∀ B ∈ ℱ, B.card = k) ∧
    (ℱ.bind Finset.diffMultiset) =
      (by classical exact l • (Finset.univ.filter (fun g : G ↦ ∀ H ∈ ℋ, g ∉ H)).val)

/-- Definitional unfolding of `AddSubgroup.IsPartialSpreadDF`. -/
lemma isPartialSpreadDF_def (ℱ : Multiset (Finset G)) (ℋ : Finset (AddSubgroup G)) (k l : ℕ) :
    IsPartialSpreadDF ℱ ℋ k l =
      (IsPartialSpread ℋ ∧ 0 < l ∧ (∀ B ∈ ℱ, B.card = k) ∧
        (ℱ.bind Finset.diffMultiset) =
          (by classical exact l • (Finset.univ.filter (fun g : G ↦ ∀ H ∈ ℋ, g ∉ H)).val)) :=
  by rfl

private lemma count_filter_univ_eq {α : Type*} [Fintype α] [DecidableEq α] (p : α → Prop)
    [DecidablePred p] (a : α) :
    (Finset.univ.filter p).val.count a = if p a then 1 else 0 := by
  rw [Finset.filter_val, Multiset.count_filter,
    Multiset.count_eq_one_of_mem (Finset.univ.nodup) (Finset.mem_univ a)]

/-- Characterization of `AddSubgroup.IsPartialSpreadDF`. -/
@[simp, grind =]
lemma isPartialSpreadDF_iff
    {ℱ : Multiset (Finset G)} {ℋ : Finset (AddSubgroup G)} {k l : ℕ} :
    IsPartialSpreadDF ℱ ℋ k l ↔
      IsPartialSpread ℋ ∧ 0 < l ∧ (∀ B ∈ ℱ, B.card = k) ∧
        (ℱ.bind Finset.diffMultiset) =
          (by classical exact l • (Finset.univ.filter (fun g : G ↦ ∀ H ∈ ℋ, g ∉ H)).val) :=
  Iff.rfl

/-- Underlying partial spread property of a partial-spread difference family. -/
lemma IsPartialSpreadDF.isPartialSpread {ℱ : Multiset (Finset G)} {ℋ : Finset (AddSubgroup G)}
    {k l : ℕ} (hℱ : IsPartialSpreadDF ℱ ℋ k l) : IsPartialSpread ℋ :=
  hℱ.1

/-- Positivity of `l` in a partial-spread difference family. -/
lemma IsPartialSpreadDF.pos {ℱ : Multiset (Finset G)} {ℋ : Finset (AddSubgroup G)} {k l : ℕ}
    (hℱ : IsPartialSpreadDF ℱ ℋ k l) : 0 < l :=
  hℱ.2.1

/-- Every base block `B ∈ ℱ` of a `(G, ℋ, k, l)`-partial-spread difference family has size `k`. -/
lemma IsPartialSpreadDF.card_block {ℱ : Multiset (Finset G)} {ℋ : Finset (AddSubgroup G)}
    {k l : ℕ} (hℱ : IsPartialSpreadDF ℱ ℋ k l) {B : Finset G} (hB : B ∈ ℱ) : B.card = k :=
  hℱ.2.2.1 B hB

/-- Multiset difference identity of a `(G, ℋ, k, l)`-partial-spread difference family. -/
lemma IsPartialSpreadDF.bind_diffMultiset
    {ℱ : Multiset (Finset G)} {ℋ : Finset (AddSubgroup G)} {k l : ℕ}
    (hℱ : IsPartialSpreadDF ℱ ℋ k l) :
    ℱ.bind Finset.diffMultiset =
      (by classical exact l • (Finset.univ.filter (fun g : G ↦ ∀ H ∈ ℋ, g ∉ H)).val) :=
  hℱ.2.2.2

/-- The partial spread `ℋ` of any `(G, ℋ, k, l)`-partial-spread difference family is nonempty
(since `0` has multiplicity `0` in `ℱ.bind Finset.diffMultiset`). -/
lemma IsPartialSpreadDF.nonempty_spread {ℱ : Multiset (Finset G)} {ℋ : Finset (AddSubgroup G)}
    {k l : ℕ} (hℱ : IsPartialSpreadDF ℱ ℋ k l) : ℋ.Nonempty := by
  classical
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hbind := hℱ.2.2.2
  have h0_lhs : (ℱ.bind Finset.diffMultiset).count (0 : G) = 0 := by
    rw [Multiset.count_bind]
    exact Multiset.sum_eq_zero fun c hc ↦ by
      rcases Multiset.mem_map.mp hc with ⟨B, _, rfl⟩
      exact Finset.count_diffMultiset_zero B
  have h0_rhs :
      (l • (Finset.univ.filter (fun g : G ↦ ∀ H ∈ ℋ, g ∉ H)).val).count (0 : G) = l := by
    rw [Multiset.count_nsmul, count_filter_univ_eq]
    simp [hne]
  have h0_eq : (l • (Finset.univ.filter (fun g : G ↦ ∀ H ∈ ℋ, g ∉ H)).val).count (0 : G) =
      (ℱ.bind Finset.diffMultiset).count (0 : G) := by
    rw [hbind]
  have hl0 : l = 0 := h0_rhs.symm.trans (h0_eq.trans h0_lhs)
  exact hℱ.pos.ne' hl0

/-- Any element `d` belonging to some subgroup `H ∈ ℋ` has multiplicity `0` in
`ℱ.bind Finset.diffMultiset`. -/
lemma IsPartialSpreadDF.count_bind_diffMultiset_of_mem [DecidableEq G]
    {ℱ : Multiset (Finset G)} {ℋ : Finset (AddSubgroup G)} {k l : ℕ}
    (hℱ : IsPartialSpreadDF ℱ ℋ k l) {H : AddSubgroup G} (hH : H ∈ ℋ) {d : G} (hd : d ∈ H) :
    (ℱ.bind Finset.diffMultiset).count d = 0 := by
  classical
  rw [hℱ.2.2.2, Multiset.count_nsmul, count_filter_univ_eq]
  have hnot : ¬ ∀ K ∈ ℋ, d ∉ K := fun h ↦ h H hH hd
  simp [hnot]

/-- Any element `d` outside all subgroups in `ℋ` has multiplicity `l` in
`ℱ.bind Finset.diffMultiset`. -/
lemma IsPartialSpreadDF.count_bind_diffMultiset_of_forall_notMem [DecidableEq G]
    {ℱ : Multiset (Finset G)} {ℋ : Finset (AddSubgroup G)} {k l : ℕ}
    (hℱ : IsPartialSpreadDF ℱ ℋ k l) {d : G} (hd : ∀ H ∈ ℋ, d ∉ H) :
    (ℱ.bind Finset.diffMultiset).count d = l := by
  classical
  rw [hℱ.2.2.2, Multiset.count_nsmul, count_filter_univ_eq]
  split_ifs
  exact mul_one l

/-- In any partial-spread difference family `(ℱ, ℋ)`, two elements `x, y` of the same base block
`B ∈ ℱ` with `x - y ∈ H` for some `H ∈ ℋ` must be equal. -/
theorem IsPartialSpreadDF.eq_of_sub_mem {ℱ : Multiset (Finset G)} {ℋ : Finset (AddSubgroup G)}
    {k l : ℕ} (hℱ : IsPartialSpreadDF ℱ ℋ k l) {B : Finset G} (hB : B ∈ ℱ)
    {H : AddSubgroup G} (hH : H ∈ ℋ) {x y : G} (hx : x ∈ B) (hy : y ∈ B)
    (hxy : x - y ∈ H) : x = y := by
  classical
  by_contra hne
  have hmem : x - y ∈ B.diffMultiset :=
    Finset.mem_diffMultiset_iff.mpr ⟨x, hx, y, hy, hne, rfl⟩
  have hpos : 0 < (ℱ.bind Finset.diffMultiset).count (x - y) :=
    Multiset.count_pos.mpr (Multiset.mem_bind.mpr ⟨B, hB, hmem⟩)
  rw [hℱ.count_bind_diffMultiset_of_mem hH hxy] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- Any `(G, ℋ, k, 1)`-partial-spread difference family with `2 ≤ k` has no repeated base blocks
(`ℱ.Nodup`). -/
theorem IsPartialSpreadDF.nodup_of_eq_one {ℱ : Multiset (Finset G)} {ℋ : Finset (AddSubgroup G)}
    {k : ℕ} (hℱ : IsPartialSpreadDF ℱ ℋ k 1) (hk : 2 ≤ k) : ℱ.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro B
  by_contra hgt
  have hge : 2 ≤ ℱ.count B := by omega
  have hB1 : B ∈ ℱ := Multiset.count_pos.mp (by omega)
  have hB2 : B ∈ ℱ.erase B := by
    rw [← Multiset.count_pos, Multiset.count_erase_self]
    omega
  have hcard_pos : 0 < B.diffMultiset.card := by
    rw [Finset.card_diffMultiset, hℱ.card_block hB1]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨d, hd⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
  have hd_pos : 1 ≤ B.diffMultiset.count d := Multiset.count_pos.mpr hd
  have hsplit : ℱ = B ::ₘ (B ::ₘ ((ℱ.erase B).erase B)) := by
    rw [Multiset.cons_erase hB2, Multiset.cons_erase hB1]
  have hbind_eq : ℱ.bind Finset.diffMultiset =
      (B ::ₘ B ::ₘ (ℱ.erase B).erase B).bind Finset.diffMultiset :=
    congrArg (·.bind Finset.diffMultiset) hsplit
  rw [Multiset.cons_bind, Multiset.cons_bind] at hbind_eq
  have hbind_ge : 2 ≤ (ℱ.bind Finset.diffMultiset).count d := by
    rw [hbind_eq, Multiset.count_add, Multiset.count_add]
    omega
  have hbind_le : (ℱ.bind Finset.diffMultiset).count d ≤ 1 := by
    rw [hℱ.2.2.2, one_smul, count_filter_univ_eq]
    split_ifs <;> omega
  omega

/-- A `Finset` of base blocks `ℱ : Finset (Finset G)` is a *simple partial-spread difference
family* (`AddSubgroup.IsSimplePartialSpreadDF`) if `ℱ.val` is an `IsPartialSpreadDF`. -/
def IsSimplePartialSpreadDF (ℱ : Finset (Finset G)) (ℋ : Finset (AddSubgroup G)) (k l : ℕ) :
    Prop :=
  IsPartialSpreadDF ℱ.val ℋ k l

/-- Definitional unfolding of `AddSubgroup.IsSimplePartialSpreadDF`. -/
lemma isSimplePartialSpreadDF_def (ℱ : Finset (Finset G)) (ℋ : Finset (AddSubgroup G))
    (k l : ℕ) :
    IsSimplePartialSpreadDF ℱ ℋ k l = IsPartialSpreadDF ℱ.val ℋ k l :=
  by rfl

/-- Characterization of `AddSubgroup.IsSimplePartialSpreadDF`. -/
@[simp, grind =]
lemma isSimplePartialSpreadDF_iff {ℱ : Finset (Finset G)} {ℋ : Finset (AddSubgroup G)}
    {k l : ℕ} :
    IsSimplePartialSpreadDF ℱ ℋ k l ↔ IsPartialSpreadDF ℱ.val ℋ k l :=
  Iff.rfl

/-- Every `(G, ℋ, k, 1)`-partial-spread difference family with `2 ≤ k` arises from a
`Finset (Finset G)` satisfying `AddSubgroup.IsSimplePartialSpreadDF`. -/
theorem IsPartialSpreadDF.exists_isSimplePartialSpreadDF {ℱ : Multiset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k : ℕ} (hℱ : IsPartialSpreadDF ℱ ℋ k 1) (hk : 2 ≤ k) :
    ∃ ℱ₀ : Finset (Finset G), ℱ₀.val = ℱ ∧ IsSimplePartialSpreadDF ℱ₀ ℋ k 1 :=
  ⟨⟨ℱ, hℱ.nodup_of_eq_one hk⟩, rfl, hℱ⟩

/-- Underlying `IsPartialSpreadDF` of `IsSimplePartialSpreadDF`. -/
lemma IsSimplePartialSpreadDF.isPartialSpreadDF {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} (hℱ : IsSimplePartialSpreadDF ℱ ℋ k l) :
    IsPartialSpreadDF ℱ.val ℋ k l :=
  hℱ

/-- Underlying partial spread property of `IsSimplePartialSpreadDF`. -/
lemma IsSimplePartialSpreadDF.isPartialSpread {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} (hℱ : IsSimplePartialSpreadDF ℱ ℋ k l) :
    IsPartialSpread ℋ :=
  hℱ.1

/-- Every base block `B ∈ ℱ` of a simple partial-spread difference family has size `k`. -/
lemma IsSimplePartialSpreadDF.card_block {ℱ : Finset (Finset G)} {ℋ : Finset (AddSubgroup G)}
    {k l : ℕ} (hℱ : IsSimplePartialSpreadDF ℱ ℋ k l) {B : Finset G} (hB : B ∈ ℱ) :
    B.card = k :=
  hℱ.2.2.1 B hB

/-- Nonemptiness of `ℋ` in `IsSimplePartialSpreadDF`. -/
lemma IsSimplePartialSpreadDF.nonempty_spread {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} (hℱ : IsSimplePartialSpreadDF ℱ ℋ k l) :
    ℋ.Nonempty :=
  hℱ.isPartialSpreadDF.nonempty_spread

/-- Two elements of `B ∈ ℱ` whose difference lies in `H ∈ ℋ` must be equal. -/
theorem IsSimplePartialSpreadDF.eq_of_sub_mem {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} (hℱ : IsSimplePartialSpreadDF ℱ ℋ k l)
    {B : Finset G} (hB : B ∈ ℱ) {H : AddSubgroup G} (hH : H ∈ ℋ) {x y : G}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x - y ∈ H) : x = y :=
  hℱ.isPartialSpreadDF.eq_of_sub_mem hB hH hx hy hxy

/-- A multiset `ℱ : Multiset (Finset G)` is a *relative difference family*
(`AddSubgroup.IsRelativeDF`) relative to `H : AddSubgroup G` if it is a partial-spread difference
family with respect to `{H}`. -/
def IsRelativeDF (ℱ : Multiset (Finset G)) (H : AddSubgroup G) (k l : ℕ) : Prop :=
  IsPartialSpreadDF ℱ {H} k l

/-- Definitional unfolding of `AddSubgroup.IsRelativeDF`. -/
lemma isRelativeDF_def (ℱ : Multiset (Finset G)) (H : AddSubgroup G) (k l : ℕ) :
    IsRelativeDF ℱ H k l = IsPartialSpreadDF ℱ {H} k l :=
  by rfl

/-- Characterization of `AddSubgroup.IsRelativeDF`. -/
@[simp, grind =]
lemma isRelativeDF_iff {ℱ : Multiset (Finset G)} {H : AddSubgroup G} {k l : ℕ} :
    IsRelativeDF ℱ H k l ↔ IsPartialSpreadDF ℱ {H} k l :=
  Iff.rfl

/-- Simple `Finset` version of `AddSubgroup.IsRelativeDF`. -/
def IsSimpleRelativeDF (ℱ : Finset (Finset G)) (H : AddSubgroup G) (k l : ℕ) : Prop :=
  IsSimplePartialSpreadDF ℱ {H} k l

/-- Definitional unfolding of `AddSubgroup.IsSimpleRelativeDF`. -/
lemma isSimpleRelativeDF_def (ℱ : Finset (Finset G)) (H : AddSubgroup G) (k l : ℕ) :
    IsSimpleRelativeDF ℱ H k l = IsSimplePartialSpreadDF ℱ {H} k l :=
  by rfl

/-- Characterization of `AddSubgroup.IsSimpleRelativeDF`. -/
@[simp, grind =]
lemma isSimpleRelativeDF_iff {ℱ : Finset (Finset G)} {H : AddSubgroup G} {k l : ℕ} :
    IsSimpleRelativeDF ℱ H k l ↔ IsSimplePartialSpreadDF ℱ {H} k l :=
  Iff.rfl

/-- A multiset `ℱ : Multiset (Finset G)` is an *ordinary difference family*
(`AddSubgroup.IsOrdinaryDF`) if it is a partial-spread difference family with respect to `{⊥}`. -/
def IsOrdinaryDF (ℱ : Multiset (Finset G)) (k l : ℕ) : Prop :=
  IsPartialSpreadDF ℱ {⊥} k l

/-- Definitional unfolding of `AddSubgroup.IsOrdinaryDF`. -/
lemma isOrdinaryDF_def (ℱ : Multiset (Finset G)) (k l : ℕ) :
    IsOrdinaryDF ℱ k l = IsPartialSpreadDF ℱ {⊥} k l :=
  by rfl

/-- Characterization of `AddSubgroup.IsOrdinaryDF`. -/
@[simp, grind =]
lemma isOrdinaryDF_iff {ℱ : Multiset (Finset G)} {k l : ℕ} :
    IsOrdinaryDF ℱ k l ↔ IsPartialSpreadDF ℱ {⊥} k l :=
  Iff.rfl

/-- Simple `Finset` version of `AddSubgroup.IsOrdinaryDF`. -/
def IsSimpleOrdinaryDF (ℱ : Finset (Finset G)) (k l : ℕ) : Prop :=
  IsSimplePartialSpreadDF ℱ {⊥} k l

/-- Definitional unfolding of `AddSubgroup.IsSimpleOrdinaryDF`. -/
lemma isSimpleOrdinaryDF_def (ℱ : Finset (Finset G)) (k l : ℕ) :
    IsSimpleOrdinaryDF ℱ k l = IsSimplePartialSpreadDF ℱ {⊥} k l :=
  by rfl

/-- Characterization of `AddSubgroup.IsSimpleOrdinaryDF`. -/
@[simp, grind =]
lemma isSimpleOrdinaryDF_iff {ℱ : Finset (Finset G)} {k l : ℕ} :
    IsSimpleOrdinaryDF ℱ k l ↔ IsSimplePartialSpreadDF ℱ {⊥} k l :=
  Iff.rfl

/-- Bridge between singleton `IsSimpleRelativeDF {D} H k l` (with `0 < l`) and
`Finset.IsRelativeDifferenceSet` when `Fintype.card G = m * u` and `Nat.card H = u`. -/
theorem isSimpleRelativeDF_singleton_iff_isRelativeDifferenceSet [DecidableEq G]
    {m u k l : ℕ} (hl : 0 < l) (hG : Fintype.card G = m * u) {H : AddSubgroup G}
    (hH : Nat.card H = u) {D : Finset G} :
    IsSimpleRelativeDF {D} H k l ↔ D.IsRelativeDifferenceSet m u k l H := by
  classical
  rw [isSimpleRelativeDF_iff, isSimplePartialSpreadDF_iff, isPartialSpreadDF_iff,
    Finset.isRelativeDifferenceSet_iff]
  simp only [Finset.singleton_val, Multiset.singleton_bind, Multiset.mem_singleton,
    forall_eq, Finset.mem_singleton, forall_eq]
  refine ⟨fun ⟨_, _, hk, hdiff⟩ ↦ ⟨hG, hH, hk, fun g hg0 ↦ ?_⟩,
    fun ⟨_, _, hk, hdiff⟩ ↦ ⟨isPartialSpread_singleton H, hl, hk, ?_⟩⟩
  · have hcount := congrArg (Multiset.count g) hdiff
    rw [Finset.count_diffMultiset_of_ne_eq_addDiffCount D hg0, Multiset.count_nsmul] at hcount
    by_cases hgH : g ∈ H
    · have hnot : g ∉ Finset.univ.filter (fun x : G ↦ x ∉ H) := by simp [hgH]
      rw [Multiset.count_eq_zero_of_notMem hnot, mul_zero] at hcount
      exact ⟨fun _ ↦ hcount, fun hnot' ↦ (hnot' hgH).elim⟩
    · have hmem : g ∈ Finset.univ.filter (fun x : G ↦ x ∉ H) := by simp [hgH]
      have hc1 : (Finset.univ.filter (fun x : G ↦ x ∉ H)).val.count g = 1 :=
        Multiset.count_eq_one_of_mem (Finset.nodup _) hmem
      rw [hc1, mul_one] at hcount
      exact ⟨fun hgH' ↦ (hgH hgH').elim, fun _ ↦ hcount⟩
  · ext g
    rw [Multiset.count_nsmul]
    by_cases hg0 : g = 0
    · subst hg0
      rw [Finset.count_diffMultiset_zero]
      have hnot : (0 : G) ∉ Finset.univ.filter (fun x : G ↦ x ∉ H) := by simp [H.zero_mem]
      rw [Multiset.count_eq_zero_of_notMem hnot, mul_zero]
    · rw [Finset.count_diffMultiset_of_ne_eq_addDiffCount D hg0]
      by_cases hgH : g ∈ H
      · have hnot : g ∉ Finset.univ.filter (fun x : G ↦ x ∉ H) := by simp [hgH]
        rw [Multiset.count_eq_zero_of_notMem hnot, mul_zero]
        exact (hdiff g hg0).1 hgH
      · have hmem : g ∈ Finset.univ.filter (fun x : G ↦ x ∉ H) := by simp [hgH]
        have hc1 : (Finset.univ.filter (fun x : G ↦ x ∉ H)).val.count g = 1 :=
          Multiset.count_eq_one_of_mem (Finset.nodup _) hmem
        rw [hc1, mul_one]
        exact (hdiff g hg0).2 hgH

/-- A partial-spread difference family `(ℱ, ℋ)` is *additive*
(`AddSubgroup.IsAdditivePartialSpreadDF`) if every base block `B ∈ ℱ` sums to `0` and every
subgroup `H ∈ ℋ` has zero element sum `∑ x : H, (x : G) = 0`. -/
def IsAdditivePartialSpreadDF (ℱ : Multiset (Finset G)) (ℋ : Finset (AddSubgroup G))
    (k l : ℕ) : Prop :=
  IsPartialSpreadDF ℱ ℋ k l ∧
    (∀ B ∈ ℱ, ∑ x ∈ B, x = 0) ∧
    ∀ H ∈ ℋ, ((by classical exact ∑ x : H, (x : G)) : G) = 0

/-- Definitional unfolding of `AddSubgroup.IsAdditivePartialSpreadDF`. -/
lemma isAdditivePartialSpreadDF_def (ℱ : Multiset (Finset G)) (ℋ : Finset (AddSubgroup G))
    (k l : ℕ) :
    IsAdditivePartialSpreadDF ℱ ℋ k l =
      (IsPartialSpreadDF ℱ ℋ k l ∧
        (∀ B ∈ ℱ, ∑ x ∈ B, x = 0) ∧
        ∀ H ∈ ℋ, ((by classical exact ∑ x : H, (x : G)) : G) = 0) :=
  by rfl

/-- Characterization of `AddSubgroup.IsAdditivePartialSpreadDF`. -/
@[simp, grind =]
lemma isAdditivePartialSpreadDF_iff
    {ℱ : Multiset (Finset G)} {ℋ : Finset (AddSubgroup G)} {k l : ℕ} :
    IsAdditivePartialSpreadDF ℱ ℋ k l ↔
      IsPartialSpreadDF ℱ ℋ k l ∧
        (∀ B ∈ ℱ, ∑ x ∈ B, x = 0) ∧
        ∀ H ∈ ℋ, ((by classical exact ∑ x : H, (x : G)) : G) = 0 :=
  Iff.rfl

/-- Simple `Finset` version of `AddSubgroup.IsAdditivePartialSpreadDF`. -/
def IsSimpleAdditivePartialSpreadDF (ℱ : Finset (Finset G)) (ℋ : Finset (AddSubgroup G))
    (k l : ℕ) : Prop :=
  IsAdditivePartialSpreadDF ℱ.val ℋ k l

/-- Definitional unfolding of `AddSubgroup.IsSimpleAdditivePartialSpreadDF`. -/
lemma isSimpleAdditivePartialSpreadDF_def (ℱ : Finset (Finset G)) (ℋ : Finset (AddSubgroup G))
    (k l : ℕ) :
    IsSimpleAdditivePartialSpreadDF ℱ ℋ k l = IsAdditivePartialSpreadDF ℱ.val ℋ k l :=
  by rfl

/-- Characterization of `AddSubgroup.IsSimpleAdditivePartialSpreadDF`. -/
@[simp, grind =]
lemma isSimpleAdditivePartialSpreadDF_iff {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} :
    IsSimpleAdditivePartialSpreadDF ℱ ℋ k l ↔ IsAdditivePartialSpreadDF ℱ.val ℋ k l :=
  Iff.rfl

/-- Underlying `IsPartialSpreadDF` of `IsAdditivePartialSpreadDF`. -/
lemma IsAdditivePartialSpreadDF.isPartialSpreadDF {ℱ : Multiset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} (hℱ : IsAdditivePartialSpreadDF ℱ ℋ k l) :
    IsPartialSpreadDF ℱ ℋ k l := hℱ.1

/-- Zero-sum property of each base block `B ∈ ℱ` in `IsAdditivePartialSpreadDF`. -/
lemma IsAdditivePartialSpreadDF.sum_eq_zero {ℱ : Multiset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} (hℱ : IsAdditivePartialSpreadDF ℱ ℋ k l)
    {B : Finset G} (hB : B ∈ ℱ) : ∑ x ∈ B, x = 0 := hℱ.2.1 B hB

/-- Zero-sum property of each subgroup `H ∈ ℋ` in `IsAdditivePartialSpreadDF`. -/
lemma IsAdditivePartialSpreadDF.sum_subgroup_eq_zero {ℱ : Multiset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} (hℱ : IsAdditivePartialSpreadDF ℱ ℋ k l)
    {H : AddSubgroup G} (hH : H ∈ ℋ) :
    ((by classical exact ∑ x : H, (x : G)) : G) = 0 := hℱ.2.2 H hH

/-- Underlying `IsAdditivePartialSpreadDF` of `IsSimpleAdditivePartialSpreadDF`. -/
lemma IsSimpleAdditivePartialSpreadDF.isAdditivePartialSpreadDF {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} (hℱ : IsSimpleAdditivePartialSpreadDF ℱ ℋ k l) :
    IsAdditivePartialSpreadDF ℱ.val ℋ k l := hℱ

/-- Underlying `IsSimplePartialSpreadDF` of `IsSimpleAdditivePartialSpreadDF`. -/
lemma IsSimpleAdditivePartialSpreadDF.isSimplePartialSpreadDF {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} (hℱ : IsSimpleAdditivePartialSpreadDF ℱ ℋ k l) :
    IsSimplePartialSpreadDF ℱ ℋ k l := hℱ.1

/-- Zero-sum property of each base block `B ∈ ℱ` in `IsSimpleAdditivePartialSpreadDF`. -/
lemma IsSimpleAdditivePartialSpreadDF.sum_eq_zero {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} (hℱ : IsSimpleAdditivePartialSpreadDF ℱ ℋ k l)
    {B : Finset G} (hB : B ∈ ℱ) : ∑ x ∈ B, x = 0 := hℱ.2.1 B hB

/-- Zero-sum property of each subgroup `H ∈ ℋ` in `IsSimpleAdditivePartialSpreadDF`. -/
lemma IsSimpleAdditivePartialSpreadDF.sum_subgroup_eq_zero {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} (hℱ : IsSimpleAdditivePartialSpreadDF ℱ ℋ k l)
    {H : AddSubgroup G} (hH : H ∈ ℋ) :
    ((by classical exact ∑ x : H, (x : G)) : G) = 0 := hℱ.2.2 H hH

/-- A multiset `ℱ : Multiset (Finset G)` is an *additive relative difference family*
(`AddSubgroup.IsAdditiveRelativeDF`) relative to `H : AddSubgroup G` if it is an `IsRelativeDF`
and every base block `B ∈ ℱ` has zero element sum `∑ x ∈ B, x = 0`. -/
def IsAdditiveRelativeDF (ℱ : Multiset (Finset G)) (H : AddSubgroup G) (k l : ℕ) : Prop :=
  IsRelativeDF ℱ H k l ∧ ∀ B ∈ ℱ, ∑ x ∈ B, x = 0

/-- Definitional unfolding of `AddSubgroup.IsAdditiveRelativeDF`. -/
lemma isAdditiveRelativeDF_def (ℱ : Multiset (Finset G)) (H : AddSubgroup G) (k l : ℕ) :
    IsAdditiveRelativeDF ℱ H k l = (IsRelativeDF ℱ H k l ∧ ∀ B ∈ ℱ, ∑ x ∈ B, x = 0) := by rfl

/-- Characterization of `AddSubgroup.IsAdditiveRelativeDF`. -/
@[simp, grind =]
lemma isAdditiveRelativeDF_iff {ℱ : Multiset (Finset G)} {H : AddSubgroup G} {k l : ℕ} :
    IsAdditiveRelativeDF ℱ H k l ↔ IsRelativeDF ℱ H k l ∧ ∀ B ∈ ℱ, ∑ x ∈ B, x = 0 := Iff.rfl

/-- Underlying `IsRelativeDF` of `IsAdditiveRelativeDF`. -/
lemma IsAdditiveRelativeDF.isRelativeDF {ℱ : Multiset (Finset G)} {H : AddSubgroup G} {k l : ℕ}
    (hℱ : IsAdditiveRelativeDF ℱ H k l) : IsRelativeDF ℱ H k l := hℱ.1

/-- Zero-sum property of each base block `B ∈ ℱ` in `IsAdditiveRelativeDF`. -/
lemma IsAdditiveRelativeDF.sum_eq_zero {ℱ : Multiset (Finset G)} {H : AddSubgroup G} {k l : ℕ}
    (hℱ : IsAdditiveRelativeDF ℱ H k l) {B : Finset G} (hB : B ∈ ℱ) : ∑ x ∈ B, x = 0 := hℱ.2 B hB

/-- Simple `Finset` version of `AddSubgroup.IsAdditiveRelativeDF`. -/
def IsSimpleAdditiveRelativeDF (ℱ : Finset (Finset G)) (H : AddSubgroup G) (k l : ℕ) : Prop :=
  IsAdditiveRelativeDF ℱ.val H k l

/-- Definitional unfolding of `AddSubgroup.IsSimpleAdditiveRelativeDF`. -/
lemma isSimpleAdditiveRelativeDF_def (ℱ : Finset (Finset G)) (H : AddSubgroup G) (k l : ℕ) :
    IsSimpleAdditiveRelativeDF ℱ H k l = IsAdditiveRelativeDF ℱ.val H k l := by rfl

/-- Characterization of `AddSubgroup.IsSimpleAdditiveRelativeDF`. -/
@[simp, grind =]
lemma isSimpleAdditiveRelativeDF_iff {ℱ : Finset (Finset G)} {H : AddSubgroup G} {k l : ℕ} :
    IsSimpleAdditiveRelativeDF ℱ H k l ↔ IsAdditiveRelativeDF ℱ.val H k l := Iff.rfl

/-- Underlying `IsAdditiveRelativeDF` of `IsSimpleAdditiveRelativeDF`. -/
lemma IsSimpleAdditiveRelativeDF.isAdditiveRelativeDF {ℱ : Finset (Finset G)} {H : AddSubgroup G}
    {k l : ℕ} (hℱ : IsSimpleAdditiveRelativeDF ℱ H k l) : IsAdditiveRelativeDF ℱ.val H k l := hℱ

/-- Underlying `IsSimpleRelativeDF` of `IsSimpleAdditiveRelativeDF`. -/
lemma IsSimpleAdditiveRelativeDF.isSimpleRelativeDF {ℱ : Finset (Finset G)} {H : AddSubgroup G}
    {k l : ℕ} (hℱ : IsSimpleAdditiveRelativeDF ℱ H k l) : IsSimpleRelativeDF ℱ H k l := hℱ.1

/-- Zero-sum property of each base block `B ∈ ℱ` in `IsSimpleAdditiveRelativeDF`. -/
lemma IsSimpleAdditiveRelativeDF.sum_eq_zero {ℱ : Finset (Finset G)} {H : AddSubgroup G} {k l : ℕ}
    (hℱ : IsSimpleAdditiveRelativeDF ℱ H k l) {B : Finset G} (hB : B ∈ ℱ) : ∑ x ∈ B, x = 0 :=
  hℱ.2 B hB

/-- Bridge between singleton `IsAdditivePartialSpreadDF ℱ {H} k l` and
`IsAdditiveRelativeDF ℱ H k l` paired with zero sum on `H`. -/
theorem isAdditivePartialSpreadDF_singleton_iff {ℱ : Multiset (Finset G)} {H : AddSubgroup G}
    {k l : ℕ} :
    IsAdditivePartialSpreadDF ℱ {H} k l ↔
      IsAdditiveRelativeDF ℱ H k l ∧ ((by classical exact ∑ x : H, (x : G)) : G) = 0 := by
  rw [isAdditivePartialSpreadDF_def, isAdditiveRelativeDF_def, isRelativeDF_def]
  simp [and_assoc]

/-- Simple `Finset` bridge between `IsSimpleAdditivePartialSpreadDF ℱ {H} k l` and
`IsSimpleAdditiveRelativeDF ℱ H k l` paired with zero sum on `H`. -/
theorem isSimpleAdditivePartialSpreadDF_singleton_iff {ℱ : Finset (Finset G)} {H : AddSubgroup G}
    {k l : ℕ} :
    IsSimpleAdditivePartialSpreadDF ℱ {H} k l ↔
      IsSimpleAdditiveRelativeDF ℱ H k l ∧ ((by classical exact ∑ x : H, (x : G)) : G) = 0 := by
  rw [isSimpleAdditivePartialSpreadDF_iff, isAdditivePartialSpreadDF_singleton_iff,
    isSimpleAdditiveRelativeDF_iff]

/-- Over `{⊥}`, `IsAdditivePartialSpreadDF ℱ {⊥} k l` is equivalent to
`IsAdditiveRelativeDF ℱ ⊥ k l` because `⊥` automatically sums to `0`. -/
theorem isAdditivePartialSpreadDF_singleton_bot_iff {ℱ : Multiset (Finset G)} {k l : ℕ} :
    IsAdditivePartialSpreadDF ℱ {⊥} k l ↔ IsAdditiveRelativeDF ℱ ⊥ k l := by
  rw [isAdditivePartialSpreadDF_singleton_iff, and_iff_left_iff_imp]
  intro _
  classical
  exact Finset.sum_eq_zero fun x _ ↦ mem_bot.mp x.property

/-- Simple `Finset` version of `isAdditivePartialSpreadDF_singleton_bot_iff`. -/
theorem isSimpleAdditivePartialSpreadDF_singleton_bot_iff {ℱ : Finset (Finset G)} {k l : ℕ} :
    IsSimpleAdditivePartialSpreadDF ℱ {⊥} k l ↔ IsSimpleAdditiveRelativeDF ℱ ⊥ k l := by
  rw [isSimpleAdditivePartialSpreadDF_iff, isAdditivePartialSpreadDF_singleton_bot_iff,
    isSimpleAdditiveRelativeDF_iff]

end PartialSpreadDFDefs

section NecessaryConditions

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- First parameter identity for a simple `(G, {k^s}, k, 1)`-partial-spread difference family:
`ℱ.card * (k * (k - 1)) = (v - 1) - s * (k - 1)`. -/
theorem IsSimplePartialSpreadDF.card_mul_sub_one_eq {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k s v : ℕ} (hℱ : IsSimplePartialSpreadDF ℱ ℋ k 1)
    (hℋ : IsUniformPartialSpread ℋ k s) (hs : 1 ≤ s) (hv : Fintype.card G = v) :
    ℱ.card * (k * (k - 1)) = (v - 1) - s * (k - 1) := by
  classical
  have hbind := congrArg Multiset.card hℱ.isPartialSpreadDF.bind_diffMultiset
  rw [Multiset.card_bind, one_smul] at hbind
  have hlhs : (ℱ.val.map fun B ↦ B.diffMultiset.card).sum = ℱ.card * (k * (k - 1)) := by
    have hmap : (ℱ.val.map fun B ↦ B.diffMultiset.card) =
        ℱ.val.map fun _ ↦ k * (k - 1) :=
      Multiset.map_congr rfl fun B hB ↦ by
        rw [Finset.card_diffMultiset, hℱ.card_block hB]
    rw [hmap, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, Finset.card_def]
  have hrhs := hℋ.card_filter_forall_notMem hs
  rw [hv] at hrhs
  exact hlhs.symm.trans (hbind.trans (by rw [← Finset.card_def]; convert hrhs))

/-- In any `(G, {k^s}, k, 1)`-partial-spread difference family with `1 ≤ s`, the block size `k`
divides `v = Fintype.card G`. -/
theorem IsSimplePartialSpreadDF.dvd_card {ℱ : Finset (Finset G)} {ℋ : Finset (AddSubgroup G)}
    {k s v : ℕ} (_hℱ : IsSimplePartialSpreadDF ℱ ℋ k 1)
    (hℋ : IsUniformPartialSpread ℋ k s) (hs : 1 ≤ s) (hv : Fintype.card G = v) :
    k ∣ v := by
  obtain ⟨H, hH⟩ := Finset.card_pos.mp (hℋ.card.symm ▸ hs)
  have hdvd := Subgroup.card_subgroup_dvd_card H.toSubgroup
  change Nat.card H ∣ Nat.card G at hdvd
  rwa [hℋ.natCard_eq hH, Nat.card_eq_fintype_card, hv] at hdvd

/-- In any `(G, {k^s}, k, 1)`-partial-spread difference family with `1 ≤ s` and `2 ≤ k`,
`(k - 1) ∣ (v / k - 1)`. -/
theorem IsSimplePartialSpreadDF.sub_one_dvd_div_card_sub_one {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k s v : ℕ} (hℱ : IsSimplePartialSpreadDF ℱ ℋ k 1)
    (hℋ : IsUniformPartialSpread ℋ k s) (hs : 1 ≤ s) (hk : 2 ≤ k)
    (hv : Fintype.card G = v) :
    (k - 1) ∣ (v / k - 1) := by
  have hkdv : k ∣ v := hℱ.dvd_card hℋ hs hv
  have hle : s * (k - 1) ≤ v - 1 := hv ▸ hℋ.mul_sub_one_le_card_sub_one
  have hcnt := hℱ.card_mul_sub_one_eq hℋ hs hv
  have hvpos : 0 < v := hv ▸ Fintype.card_pos
  have hqpos : 1 ≤ v / k := Nat.div_pos (Nat.le_of_dvd hvpos hkdv) (by omega)
  have hk1 : 1 ≤ k := by omega
  have hvk : v = k * (v / k) := (Nat.mul_div_cancel' hkdv).symm
  have hmul_eq : (ℱ.card * k + s) * (k - 1) = k * (v / k - 1) + (k - 1) := by
    zify [hk1, hle, hvpos, hqpos]
    have hvz : (v : ℤ) = (k : ℤ) * ((v / k : ℕ) : ℤ) := by exact_mod_cast hvk
    have hcntz : (ℱ.card : ℤ) * ((k : ℤ) * ((k : ℤ) - 1)) =
        ((v : ℤ) - 1) - (s : ℤ) * ((k : ℤ) - 1) := by
      zify [hk1, hle, hvpos] at hcnt
      exact hcnt
    linarith
  have hdvd_add : (k - 1) ∣ k * (v / k - 1) := by
    have h1 : (k - 1) ∣ (ℱ.card * k + s) * (k - 1) := dvd_mul_left (k - 1) _
    rw [hmul_eq] at h1
    exact (Nat.dvd_add_self_right).mp h1
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hsub : k - 1 = k' := by omega
  rw [hsub, hk'] at hdvd_add ⊢
  have hcop : Nat.Coprime k' (k' + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k')
  exact hcop.dvd_of_dvd_mul_left hdvd_add

/-- In any `(G, {k^s}, k, 1)`-partial-spread difference family with `1 ≤ s` and `3 ≤ k`,
`(v / k) % (k - 1) = 1`. -/
theorem IsSimplePartialSpreadDF.div_card_mod_eq_one {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k s v : ℕ} (hℱ : IsSimplePartialSpreadDF ℱ ℋ k 1)
    (hℋ : IsUniformPartialSpread ℋ k s) (hs : 1 ≤ s) (hk : 3 ≤ k)
    (hv : Fintype.card G = v) :
    (v / k) % (k - 1) = 1 := by
  have hkdv : k ∣ v := hℱ.dvd_card hℋ hs hv
  have hvpos : 0 < v := hv ▸ Fintype.card_pos
  have hqpos : 1 ≤ v / k := Nat.div_pos (Nat.le_of_dvd hvpos hkdv) (by omega)
  obtain ⟨m, hm⟩ := hℱ.sub_one_dvd_div_card_sub_one hℋ hs (by omega) hv
  have hq : v / k = (k - 1) * m + 1 := by omega
  rw [hq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- In any `(G, {k^s}, k, 1)`-partial-spread difference family with `1 ≤ s` and `2 ≤ k`,
`s % k = 1`. -/
theorem IsSimplePartialSpreadDF.spread_card_mod_eq_one {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k s v : ℕ} (hℱ : IsSimplePartialSpreadDF ℱ ℋ k 1)
    (hℋ : IsUniformPartialSpread ℋ k s) (hs : 1 ≤ s) (hk : 2 ≤ k)
    (hv : Fintype.card G = v) :
    s % k = 1 := by
  have hkdv : k ∣ v := hℱ.dvd_card hℋ hs hv
  have hle : s * (k - 1) ≤ v - 1 := hv ▸ hℋ.mul_sub_one_le_card_sub_one
  have hcnt := hℱ.card_mul_sub_one_eq hℋ hs hv
  have hvpos : 0 < v := hv ▸ Fintype.card_pos
  have hk1 : 1 ≤ k := by omega
  have hvk : v = k * (v / k) := (Nat.mul_div_cancel' hkdv).symm
  have hdvd : (k : ℤ) ∣ ((s : ℤ) - 1) := by
    have hcntz : (ℱ.card : ℤ) * ((k : ℤ) * ((k : ℤ) - 1)) =
        ((v : ℤ) - 1) - (s : ℤ) * ((k : ℤ) - 1) := by
      zify [hk1, hle, hvpos] at hcnt
      exact hcnt
    have hvz : (v : ℤ) = (k : ℤ) * ((v / k : ℕ) : ℤ) := by exact_mod_cast hvk
    refine ⟨(ℱ.card : ℤ) * ((k : ℤ) - 1) + (s : ℤ) - ((v / k : ℕ) : ℤ), ?_⟩
    exact (calc
      (k : ℤ) * ((ℱ.card : ℤ) * ((k : ℤ) - 1) + (s : ℤ) - ((v / k : ℕ) : ℤ))
        = (ℱ.card : ℤ) * ((k : ℤ) * ((k : ℤ) - 1)) + (k : ℤ) * (s : ℤ) -
            (k : ℤ) * ((v / k : ℕ) : ℤ) := by ring
      _ = (((v : ℤ) - 1) - (s : ℤ) * ((k : ℤ) - 1)) + (k : ℤ) * (s : ℤ) - (v : ℤ) := by
            rw [hcntz, ← hvz]
      _ = (s : ℤ) - 1 := by ring).symm
  obtain ⟨m, hm⟩ := hdvd
  have hs_eq : (s : ℤ) = (k : ℤ) * m + 1 := by linarith
  have hmod : ((s : ℤ) % (k : ℤ)) = 1 := by
    rw [hs_eq, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hmod_nat : ((s % k : ℕ) : ℤ) = (1 : ℤ) := by
    simpa [Int.natCast_emod] using hmod
  exact Int.ofNat.inj hmod_nat

/-- Every `2`-torsion element `g : G` (`g + g = 0`) of a `(G, ℋ, k, 1)`-partial-spread difference
family belongs to some subgroup `H ∈ ℋ`. -/
theorem IsSimplePartialSpreadDF.two_torsion_mem_biUnion {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k : ℕ} (hℱ : IsSimplePartialSpreadDF ℱ ℋ k 1)
    {g : G} (hg : g + g = 0) : ∃ H ∈ ℋ, g ∈ H := by
  classical
  by_cases hg0 : g = 0
  · subst hg0
    obtain ⟨H, hH⟩ := hℱ.nonempty_spread
    exact ⟨H, hH, H.zero_mem⟩
  · by_contra hnot
    push Not at hnot
    have hcount1 := hℱ.isPartialSpreadDF.count_bind_diffMultiset_of_forall_notMem hnot
    have hmem_bind : g ∈ ℱ.val.bind Finset.diffMultiset :=
      Multiset.count_pos.mp (hcount1 ▸ Nat.zero_lt_one)
    rcases Multiset.mem_bind.mp hmem_bind with ⟨B, hB, hgB⟩
    rcases Finset.mem_diffMultiset_iff.mp hgB with ⟨x, hx, y, hy, hxy_ne, hxy_eq⟩
    have hyx_eq : y - x = g := by
      calc
        y - x = -(x - y) := (neg_sub x y).symm
        _ = -g := congrArg Neg.neg hxy_eq
        _ = g := neg_eq_iff_add_eq_zero.mpr hg
    have hpair_ne : (x, y) ≠ (y, x) := fun h ↦ hxy_ne (Prod.mk.inj h).1
    have hsub : ({(x, y), (y, x)} : Finset (G × G)) ⊆
        (B ×ˢ B).filter fun p ↦ p.1 - p.2 = g := by
      intro p hp
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy_eq⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hyx_eq⟩
    have hB_ge : 2 ≤ B.diffMultiset.count g := by
      rw [Finset.count_diffMultiset_of_ne B hg0]
      calc
        2 = ({(x, y), (y, x)} : Finset (G × G)).card := (Finset.card_pair hpair_ne).symm
        _ ≤ ((B ×ˢ B).filter fun p ↦ p.1 - p.2 = g).card := Finset.card_le_card hsub
    have hbind_ge : 2 ≤ (ℱ.val.bind Finset.diffMultiset).count g := by
      rw [Multiset.count_bind]
      have hmap_mem : B.diffMultiset.count g ∈
          ℱ.val.map (fun A : Finset G ↦ A.diffMultiset.count g) :=
        Multiset.mem_map_of_mem _ hB
      exact le_trans hB_ge (Multiset.le_sum_of_mem hmap_mem)
    omega

end NecessaryConditions

section Witnesses

private lemma mem_zmultiples_one_zero_iff (g : ZMod 3 × ZMod 3) :
    g ∈ AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3) ↔ g.2 = 0 := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    simp
  · intro hg2
    rcases g with ⟨a, b⟩
    dsimp only at hg2
    subst hg2
    refine ⟨a.val, Prod.ext ?_ (by simp)⟩
    simp

/-- The singleton family `{{0, 1, 3}}` in `ZMod 7` is a simple `(7, 3, 1)`-ordinary difference
family. -/
theorem isSimpleOrdinaryDF_zero_one_three_zmod_seven :
    IsSimpleOrdinaryDF ({{0, 1, 3}} : Finset (Finset (ZMod 7))) 3 1 := by
  rw [isSimpleOrdinaryDF_iff, ← isSimpleRelativeDF_iff,
    isSimpleRelativeDF_singleton_iff_isRelativeDifferenceSet Nat.zero_lt_one (m := 7) (u := 1)
      (by decide) Nat.card_unique,
    Finset.isRelativeDifferenceSet_iff]
  refine ⟨by decide, Nat.card_unique, by decide, fun g hg0 ↦ ?_⟩
  rw [mem_bot]
  exact ⟨fun hg ↦ (hg0 hg).elim, fun _ ↦ by revert g hg0; decide⟩

/-- The non-zero-sum translate `{{0, 1, 3}}` in `ZMod 7` fails to be an additive partial-spread
difference family. -/
theorem not_isSimpleAdditivePartialSpreadDF_zero_one_three_zmod_seven :
    ¬ IsSimpleAdditivePartialSpreadDF ({{0, 1, 3}} : Finset (Finset (ZMod 7))) {⊥} 3 1 := by
  intro h
  have hsum : ∑ x ∈ ({0, 1, 3} : Finset (ZMod 7)), x = 0 :=
    h.sum_eq_zero (Finset.mem_singleton_self _)
  revert hsum
  decide

/-- The singleton Paley difference set `{Finset.paleySevenDiffSet}` (`{{1, 2, 4}}`) in `ZMod 7` is
a simple additive partial-spread difference family over `{⊥}` with `k = 3, l = 1`. -/
theorem isSimpleAdditivePartialSpreadDF_paleySevenDiffSet :
    IsSimpleAdditivePartialSpreadDF ({Finset.paleySevenDiffSet} : Finset (Finset (ZMod 7)))
      {⊥} 3 1 := by
  rw [isSimpleAdditivePartialSpreadDF_singleton_bot_iff, isSimpleAdditiveRelativeDF_iff,
    isAdditiveRelativeDF_iff]
  have hrel : IsSimpleRelativeDF ({Finset.paleySevenDiffSet} : Finset (Finset (ZMod 7))) ⊥ 3 1 := by
    rw [isSimpleRelativeDF_singleton_iff_isRelativeDifferenceSet Nat.zero_lt_one (m := 7) (u := 1)
      (by decide) Nat.card_unique, Finset.isRelativeDifferenceSet_iff, Finset.paleySevenDiffSet_def]
    refine ⟨by decide, Nat.card_unique, by decide, fun g hg0 ↦ ?_⟩
    rw [mem_bot]
    exact ⟨fun hg ↦ (hg0 hg).elim, fun _ ↦ by revert g hg0; decide⟩
  refine ⟨hrel, fun B hB ↦ ?_⟩
  rw [Finset.mem_val, Finset.mem_singleton, Finset.paleySevenDiffSet_def] at hB
  subst hB
  decide

/-- In `ZMod 3 × ZMod 3`, `{{(0, 0), (0, 1), (1, 2)}}` is a simple `(9, 3, 3, 1)`-relative
difference family relative to the nontrivial order-`3` subgroup generated by `(1, 0)`. -/
theorem isSimpleRelativeDF_zmod_three_prod :
    IsSimpleRelativeDF ({{(0, 0), (0, 1), (1, 2)}} : Finset (Finset (ZMod 3 × ZMod 3)))
      (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)) 3 1 := by
  have hcardH : Nat.card (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)) = 3 := by
    classical
    rw [← card_filter_mem_subgroup]
    have hfilt : (Finset.univ.filter fun g : ZMod 3 × ZMod 3 ↦
        g ∈ AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)) =
        Finset.univ.filter fun g : ZMod 3 × ZMod 3 ↦ g.2 = 0 := by
      ext g; simp [mem_zmultiples_one_zero_iff]
    rw [hfilt]; decide
  rw [isSimpleRelativeDF_singleton_iff_isRelativeDifferenceSet Nat.zero_lt_one (m := 3) (u := 3)
    (by decide) hcardH, Finset.isRelativeDifferenceSet_iff]
  refine ⟨by decide, hcardH, by decide, fun g hg0 ↦ ?_⟩
  rw [mem_zmultiples_one_zero_iff]
  revert g hg0; decide

end Witnesses

end AddSubgroup

namespace AddEquiv

section PartialSpreadTransport

/-- Mapping a finite block along `e : G ≃+ G'` commutes with `Finset.diffMultiset`. -/
theorem diffMultiset_map {G G' : Type*} [AddGroup G] [AddGroup G'] (e : G ≃+ G') (B : Finset G) :
    (B.map e.toEmbedding).diffMultiset = B.diffMultiset.map e :=
  Finset.diffMultiset_map_addEquiv e B

/-- Transport of `AddSubgroup.IsPartialSpread` along an additive isomorphism `e : G ≃+ G'`. -/
theorem isPartialSpread_map_iff {G G' : Type*} [AddGroup G] [AddGroup G'] (e : G ≃+ G')
    {ℋ : Finset (AddSubgroup G)} :
    AddSubgroup.IsPartialSpread (ℋ.map e.mapAddSubgroup.toEmbedding) ↔
      AddSubgroup.IsPartialSpread ℋ := by
  simp only [AddSubgroup.isPartialSpread_iff, Finset.mem_map, RelIso.coe_toEmbedding,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ne_eq,
    EmbeddingLike.apply_eq_iff_eq, ← map_inf e.mapAddSubgroup, ← map_bot e.mapAddSubgroup]

private def subgroupMapEquiv {G G' : Type*} [AddGroup G] [AddGroup G'] (e : G ≃+ G')
    (H : AddSubgroup G) : ↥H ≃ ↥(e.mapAddSubgroup H) where
  toFun x := ⟨e x.val, by
    rw [AddEquiv.mapAddSubgroup_apply]
    exact AddSubgroup.mem_map_of_mem _ x.property⟩
  invFun y := ⟨e.symm y.val, by
    rcases y with ⟨y₀, hy₀⟩
    rw [AddEquiv.mapAddSubgroup_apply] at hy₀
    exact (AddSubgroup.mem_map_equiv (f := e)).mp hy₀⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

/-- Transport of `AddSubgroup.IsUniformPartialSpread` along `e : G ≃+ G'`. -/
theorem isUniformPartialSpread_map_iff {G G' : Type*} [AddGroup G] [AddGroup G'] (e : G ≃+ G')
    {ℋ : Finset (AddSubgroup G)} {k s : ℕ} :
    AddSubgroup.IsUniformPartialSpread (ℋ.map e.mapAddSubgroup.toEmbedding) k s ↔
      AddSubgroup.IsUniformPartialSpread ℋ k s := by
  rw [AddSubgroup.isUniformPartialSpread_iff, AddSubgroup.isUniformPartialSpread_iff,
    isPartialSpread_map_iff, Finset.card_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [Finset.mem_map, RelIso.coe_toEmbedding, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun H _ ↦ ?_
  rw [← Nat.card_congr (subgroupMapEquiv e H)]

private lemma filter_forall_notMem_map {G G' : Type*} [AddGroup G] [Fintype G]
    [AddGroup G'] [Fintype G'] (e : G ≃+ G') (ℋ : Finset (AddSubgroup G)) :
    (by
      classical
      exact Finset.univ.filter fun g' : G' ↦
        ∀ H' ∈ ℋ.map e.mapAddSubgroup.toEmbedding, g' ∉ H' : Finset G') =
      (by
        classical
        exact (Finset.univ.filter fun g : G ↦ ∀ H ∈ ℋ, g ∉ H).map e.toEmbedding : Finset G') := by
  classical
  ext g'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    RelIso.coe_toEmbedding, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, AddEquiv.mapAddSubgroup_apply]
  exact ⟨fun hg' ↦ ⟨e.symm g', fun H hH hgH ↦ hg' H hH
      ((AddSubgroup.mem_map_equiv (f := e)).mpr hgH), e.apply_symm_apply g'⟩,
    fun ⟨g, hg, heq⟩ H hH hmem ↦ hg H hH
      (by simpa [← heq] using (AddSubgroup.mem_map_equiv (f := e)).mp hmem)⟩

/-- Transport of `AddSubgroup.IsPartialSpreadDF` along an additive isomorphism `e : G ≃+ G'`. -/
theorem isPartialSpreadDF_map_iff {G G' : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup G'] [Fintype G'] (e : G ≃+ G') {ℱ : Multiset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} :
    AddSubgroup.IsPartialSpreadDF (ℱ.map (Finset.map e.toEmbedding))
      (ℋ.map e.mapAddSubgroup.toEmbedding) k l ↔
      AddSubgroup.IsPartialSpreadDF ℱ ℋ k l := by
  classical
  rw [AddSubgroup.isPartialSpreadDF_iff, AddSubgroup.isPartialSpreadDF_iff,
    isPartialSpread_map_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr (by simp [Finset.card_map]) ?_
  have hlhs : (ℱ.map (Finset.map e.toEmbedding)).bind Finset.diffMultiset =
      (ℱ.bind Finset.diffMultiset).map e := by
    rw [Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr fun B _ ↦ Finset.diffMultiset_map_addEquiv e B
  have hcoe : ⇑e.toEmbedding = ⇑e := by ext x; simp
  rw [hlhs, filter_forall_notMem_map e ℋ, Finset.map_val, hcoe, ← Multiset.map_nsmul,
    (Multiset.map_injective e.injective).eq_iff]

/-- Transport of `AddSubgroup.IsSimplePartialSpreadDF` along `e : G ≃+ G'`. -/
theorem isSimplePartialSpreadDF_map_iff {G G' : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup G'] [Fintype G'] (e : G ≃+ G') {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} :
    AddSubgroup.IsSimplePartialSpreadDF
      (ℱ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding)
      (ℋ.map e.mapAddSubgroup.toEmbedding) k l ↔
      AddSubgroup.IsSimplePartialSpreadDF ℱ ℋ k l := by
  rw [AddSubgroup.isSimplePartialSpreadDF_iff, AddSubgroup.isSimplePartialSpreadDF_iff,
    Finset.map_val]
  have hfun : ⇑(Finset.mapEmbedding e.toEmbedding).toEmbedding = Finset.map e.toEmbedding := by
    ext B x; simp
  rw [hfun, isPartialSpreadDF_map_iff]

/-- Transport of `AddSubgroup.IsRelativeDF` along `e : G ≃+ G'`. -/
theorem isRelativeDF_map_iff {G G' : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup G'] [Fintype G'] (e : G ≃+ G') {ℱ : Multiset (Finset G)}
    {H : AddSubgroup G} {k l : ℕ} :
    AddSubgroup.IsRelativeDF (ℱ.map (Finset.map e.toEmbedding)) (e.mapAddSubgroup H) k l ↔
      AddSubgroup.IsRelativeDF ℱ H k l := by
  rw [AddSubgroup.isRelativeDF_iff, AddSubgroup.isRelativeDF_iff, ← isPartialSpreadDF_map_iff e]
  simp

private lemma sum_mapAddSubgroup_eq {G G' : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup G'] [Fintype G'] (e : G ≃+ G') (H : AddSubgroup G) :
    ((by classical exact ∑ y : ↥(e.mapAddSubgroup H), (y : G')) : G') =
      e ((by classical exact ∑ x : ↥H, (x : G)) : G) := by
  classical
  rw [← Fintype.sum_equiv (subgroupMapEquiv e H) (fun x : ↥H ↦ e (x : G)) (fun y ↦ (y : G'))
    (fun _ ↦ rfl), map_sum]

/-- Transport of `AddSubgroup.IsAdditivePartialSpreadDF` along `e : G ≃+ G'`. -/
theorem isAdditivePartialSpreadDF_map_iff {G G' : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup G'] [Fintype G'] (e : G ≃+ G') {ℱ : Multiset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} :
    AddSubgroup.IsAdditivePartialSpreadDF (ℱ.map (Finset.map e.toEmbedding))
      (ℋ.map e.mapAddSubgroup.toEmbedding) k l ↔
      AddSubgroup.IsAdditivePartialSpreadDF ℱ ℋ k l := by
  classical
  rw [AddSubgroup.isAdditivePartialSpreadDF_iff, AddSubgroup.isAdditivePartialSpreadDF_iff,
    isPartialSpreadDF_map_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Finset.sum_map]
    refine forall₂_congr fun B _ ↦ ?_
    change ∑ x ∈ B, e x = 0 ↔ _
    rw [← map_sum e, map_eq_zero_iff e e.injective]
  · simp only [Finset.mem_map, RelIso.coe_toEmbedding, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun H _ ↦ ?_
    rw [sum_mapAddSubgroup_eq e H, map_eq_zero_iff e e.injective]

/-- Transport of `AddSubgroup.IsSimpleAdditivePartialSpreadDF` along `e : G ≃+ G'`. -/
theorem isSimpleAdditivePartialSpreadDF_map_iff {G G' : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup G'] [Fintype G'] (e : G ≃+ G') {ℱ : Finset (Finset G)}
    {ℋ : Finset (AddSubgroup G)} {k l : ℕ} :
    AddSubgroup.IsSimpleAdditivePartialSpreadDF
      (ℱ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding)
      (ℋ.map e.mapAddSubgroup.toEmbedding) k l ↔
      AddSubgroup.IsSimpleAdditivePartialSpreadDF ℱ ℋ k l := by
  rw [AddSubgroup.isSimpleAdditivePartialSpreadDF_iff,
    AddSubgroup.isSimpleAdditivePartialSpreadDF_iff, Finset.map_val]
  have hfun : ⇑(Finset.mapEmbedding e.toEmbedding).toEmbedding = Finset.map e.toEmbedding := by
    ext B x; simp
  rw [hfun, isAdditivePartialSpreadDF_map_iff]

/-- Transport of `AddSubgroup.IsAdditiveRelativeDF` along `e : G ≃+ G'`. -/
theorem isAdditiveRelativeDF_map_iff {G G' : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup G'] [Fintype G'] (e : G ≃+ G') {ℱ : Multiset (Finset G)}
    {H : AddSubgroup G} {k l : ℕ} :
    AddSubgroup.IsAdditiveRelativeDF (ℱ.map (Finset.map e.toEmbedding))
      (e.mapAddSubgroup H) k l ↔
      AddSubgroup.IsAdditiveRelativeDF ℱ H k l := by
  rw [AddSubgroup.isAdditiveRelativeDF_iff, AddSubgroup.isAdditiveRelativeDF_iff,
    isRelativeDF_map_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Finset.sum_map]
  refine forall₂_congr fun B _ ↦ ?_
  change ∑ x ∈ B, e x = 0 ↔ _
  rw [← map_sum e, map_eq_zero_iff e e.injective]

/-- Transport of `AddSubgroup.IsSimpleAdditiveRelativeDF` along `e : G ≃+ G'`. -/
theorem isSimpleAdditiveRelativeDF_map_iff {G G' : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup G'] [Fintype G'] (e : G ≃+ G') {ℱ : Finset (Finset G)}
    {H : AddSubgroup G} {k l : ℕ} :
    AddSubgroup.IsSimpleAdditiveRelativeDF
      (ℱ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) (e.mapAddSubgroup H) k l ↔
      AddSubgroup.IsSimpleAdditiveRelativeDF ℱ H k l := by
  rw [AddSubgroup.isSimpleAdditiveRelativeDF_iff, AddSubgroup.isSimpleAdditiveRelativeDF_iff,
    Finset.map_val]
  have hfun : ⇑(Finset.mapEmbedding e.toEmbedding).toEmbedding = Finset.map e.toEmbedding := by
    ext B x; simp
  rw [hfun, isAdditiveRelativeDF_map_iff]

end PartialSpreadTransport

end AddEquiv
