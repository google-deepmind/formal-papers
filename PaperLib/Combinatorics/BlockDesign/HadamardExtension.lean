module

public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import PaperLib.Combinatorics.BlockDesign.IndexedDesign
public import Mathlib.Logic.Equiv.Option

/-!
# Hadamard `3`-Design Extension, Derived Symmetric `2`-Designs, and Uniqueness

This module develops the Hadamard `3`-design extension `Finset.hadamardExtend` of a symmetric
`(4t - 1, 2t - 1, t - 1)`-BIBD (`2 ≤ t`), the derived design `Finset.derivedDesign` at a point,
equivalence transport along `Equiv.optionCongr` and `BlockIncidence.Iso` invariance, and the
structure and uniqueness theory of Hadamard `3`-designs:

- **Hadamard extension and derived symmetric `2`-designs**: for `2 ≤ t`, extending any symmetric
  `(4t - 1, 2t - 1, t - 1)`-BIBD `B` produces a `3`-`(4t, 2t, t - 1)`-design `B.hadamardExtend`
  with `8t - 2` blocks; conversely, deriving any `3`-`(4t, 2t, t - 1)`-design `E` at any point `p`
  produces a symmetric `(4t - 1, 2t - 1, t - 1)`-BIBD `E.derivedDesign p`, and deriving
  `B.hadamardExtend` at `none` canonically recovers `B`.
- **Cubic variance identity, intersection dichotomy, and complement closure**: for any block `β ∈ E`
  of a `3`-`(4t, 2t, t - 1)`-design (`2 ≤ t`), the intersection sizes with remaining blocks satisfy
  `∑ γ ∈ E.erase β, (#(β ∩ γ) : ℤ) * ((#(β ∩ γ) : ℤ) - t)^2 = 0`, forcing `#(β₁ ∩ β₂) ∈ {0, t}`
  for all distinct `β₁, β₂ ∈ E`, closure under complementation (`univ \ β ∈ E`), and uniqueness of
  the disjoint block `univ \ β`.
- **Canonical reconstruction, extension uniqueness, and derived isomorphism criterion**:
  every Hadamard `3`-design `E` (`2 ≤ t`) is canonically isomorphic to
  `(E.derivedDesign p).hadamardExtend` via `Equiv.optionSubtypeNe p`, any isomorphism between
  derived designs lifts to an isomorphism of the parent `3`-designs (yielding uniqueness of
  extension up to `BlockIncidence.Iso`), and two derived designs `E.derivedDesign i` and
  `E.derivedDesign j` are isomorphic if and only if an automorphism in `BlockIncidence.Aut` maps
  `i` to `j`.
- **Concrete witnesses and `t = 1` sharpness**: extending the Fano `(7, 3, 1)`-BIBD from
  `Matrix.hadamardEight` gives a `3`-`(8, 4, 1)`-design of size `14`, while `t = 1` produces
  parameter index `t - 1 = 0` outside both `Finset.IsSymmetricBIBD` and `Finset.IsTDesign`.

## Main declarations

- `Finset.hadamardExtend`, `Finset.hadamardExtend_def`, `Finset.mem_hadamardExtend_iff`,
  `Finset.mem_hadamardExtend_insert_none`, `Finset.mem_hadamardExtend_sdiff_map`,
  `Finset.mem_hadamardExtend_compl_map`, `Finset.sdiff_mem_hadamardExtend`,
  `Finset.compl_mem_hadamardExtend`, `Finset.mem_hadamardExtend_iff_of_none_mem`,
  `Finset.mem_hadamardExtend_iff_of_none_notMem`, `Finset.card_hadamardExtend`,
  `Finset.map_optionCongr_hadamardExtend`: Hadamard extension, `@[simp]` API, and transport.
- `Finset.derivedDesign`, `Finset.derivedDesign_def`, `Finset.mem_derivedDesign_iff`,
  `Finset.mem_derivedDesign_iff_exists`, `Finset.card_derivedDesign`,
  `BlockIncidence.Iso.ofPointEquiv`, `BlockIncidence.Iso.derivedDesign`,
  `BlockIncidence.Iso.derivedDesign_iso`, `BlockIncidence.Iso.hadamardExtend`,
  `BlockIncidence.Iso.hadamardExtend_iso`: derived designs and `BlockIncidence.Iso` functoriality.
- `Finset.IsSymmetricBIBD.isTDesign_hadamardExtend`,
  `Finset.IsSymmetricBIBD.card_hadamardExtend`, `Finset.IsTDesign.card_blocks_hadamardThree`,
  `Finset.IsTDesign.isBIBD_hadamardThree`, `Finset.IsTDesign.isTDesign_one_hadamardThree`,
  `Finset.IsTDesign.card_filter_mem_hadamardThree`,
  `Finset.IsTDesign.isSymmetricBIBD_derivedDesign`, `Finset.optionSomeNeNoneEquiv`,
  `Finset.derivedDesignHadamardExtendNoneIso`,
  `Finset.nonempty_iso_derivedDesign_hadamardExtend_none`: extension, derivation, and roundtrip
  at `none`.
- `Finset.IsTDesign.sum_card_inter_mul_sub_sq_eq_zero_hadamardThree`,
  `Finset.IsTDesign.card_inter_eq_zero_or_eq_hadamardThree`,
  `Finset.IsTDesign.sdiff_mem_of_mem_hadamardThree`,
  `Finset.IsTDesign.sdiff_mem_iff_mem_hadamardThree`,
  `Finset.IsTDesign.disjoint_iff_eq_sdiff_hadamardThree`,
  `Finset.IsTDesign.filter_disjoint_eq_singleton_hadamardThree`: variance identity, `{0, t}`
  block intersection dichotomy, and complement closure.
- `Finset.IsTDesign.map_hadamardExtend_derivedDesign`,
  `Finset.IsTDesign.hadamardExtendDerivedDesignIso`,
  `Finset.IsTDesign.nonempty_iso_hadamardExtend_derivedDesign`,
  `Finset.IsTDesign.nonempty_iso_of_derivedDesign_iso`,
  `Finset.IsTDesign.nonempty_iso_hadamardExtend_of_derivedDesign_iso`,
  `Finset.IsTDesign.nonempty_iso_derivedDesign_iff_exists_aut`: canonical reconstruction, extension
  uniqueness, and the derived isomorphism criterion.
- `Finset.isTDesign_hadamardExtend_hadamardEight`, `Finset.card_hadamardExtend_hadamardEight`,
  `Finset.exists_nontrivial_hadamardThreeDesign`,
  `Finset.not_isSymmetricBIBD_powersetCard_one_fin_three`,
  `Finset.not_isTDesign_hadamardExtend_powersetCard_one_fin_three`: order-`8` witnesses and `t = 1`
  sharpness.

## References

* Sanja Rukavina, Vladimir D. Tonchev, *Symmetric 2-(35,17,8) designs with an automorphism of
  order 2*, arXiv:2503.13722 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

/-! ### 1. Hadamard Extension, Derived Designs, and Equivalence Transport -/

section HadamardExtendAndDerivedDefs

variable {V W : Type*}

/-- The Hadamard extension of a block family `B : Finset (Finset V)` to `Option V`, obtained by
adjoining `none` to every block of `B` and pairing it with the complements in `V` embedded via
`Option.some`. -/
def hadamardExtend [Fintype V] [DecidableEq V] (B : Finset (Finset V)) :
    Finset (Finset (Option V)) :=
  B.image (fun β ↦ insert none (β.map Function.Embedding.some)) ∪
    B.image (fun β ↦ (univ \ β).map Function.Embedding.some)

/-- Definitional unfolding of `Finset.hadamardExtend`. -/
lemma hadamardExtend_def [Fintype V] [DecidableEq V] (B : Finset (Finset V)) :
    B.hadamardExtend =
      B.image (fun β ↦ insert none (β.map Function.Embedding.some)) ∪
        B.image (fun β ↦ (univ \ β).map Function.Embedding.some) :=
  rfl

/-- Membership characterization for `Finset.hadamardExtend`. -/
lemma mem_hadamardExtend_iff [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    {γ : Finset (Option V)} :
    γ ∈ B.hadamardExtend ↔
      (∃ β ∈ B, insert none (β.map Function.Embedding.some) = γ) ∨
        (∃ β ∈ B, (univ \ β).map Function.Embedding.some = γ) := by
  simp [hadamardExtend_def]

private lemma insert_none_map_some_injective [DecidableEq V] :
    Function.Injective (fun β : Finset V ↦ insert none (β.map Function.Embedding.some)) := by
  intro β₁ β₂ h
  have herase := congrArg (·.erase none) h
  have hn₁ : none ∉ β₁.map Function.Embedding.some := by simp
  have hn₂ : none ∉ β₂.map Function.Embedding.some := by simp
  rw [erase_insert hn₁, erase_insert hn₂] at herase
  exact map_injective Function.Embedding.some herase

private lemma sdiff_map_some_injective [Fintype V] [DecidableEq V] :
    Function.Injective (fun β : Finset V ↦ (univ \ β).map Function.Embedding.some) := by
  intro β₁ β₂ h
  have hs := map_injective Function.Embedding.some h
  have hc := congrArg (fun s : Finset V ↦ univ \ s) hs
  simpa [sdiff_sdiff_eq_self (subset_univ β₁), sdiff_sdiff_eq_self (subset_univ β₂)] using hc

private lemma insert_none_map_some_ne_sdiff_map_some [Fintype V] [DecidableEq V]
    (β₁ β₂ : Finset V) :
    insert none (β₁.map Function.Embedding.some) ≠ (univ \ β₂).map Function.Embedding.some := by
  intro h
  have hmem : none ∈ insert none (β₁.map Function.Embedding.some) := mem_insert_self _ _
  rw [h] at hmem
  simp at hmem

private lemma sdiff_insert_none_map_some [Fintype V] [DecidableEq V] (β : Finset V) :
    univ \ insert none (β.map Function.Embedding.some) =
      (univ \ β).map Function.Embedding.some := by
  ext y
  rcases y with _ | x <;> simp

private lemma sdiff_sdiff_map_some [Fintype V] [DecidableEq V] (β : Finset V) :
    univ \ (univ \ β).map Function.Embedding.some =
      insert none (β.map Function.Embedding.some) := by
  rw [← sdiff_insert_none_map_some, sdiff_sdiff_eq_self (subset_univ _)]

/-- A block `insert none (β.map Function.Embedding.some)` belongs to `B.hadamardExtend` if and
only if `β ∈ B`. -/
@[simp, grind =]
theorem mem_hadamardExtend_insert_none [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    {β : Finset V} :
    insert none (β.map Function.Embedding.some) ∈ B.hadamardExtend ↔ β ∈ B := by
  rw [mem_hadamardExtend_iff]
  refine ⟨?_, fun h ↦ Or.inl ⟨β, h, rfl⟩⟩
  rintro (⟨β', hβ', h⟩ | ⟨β', -, h⟩)
  · rwa [← insert_none_map_some_injective h]
  · exact False.elim (insert_none_map_some_ne_sdiff_map_some β β' h.symm)

/-- A complement block `(univ \ β).map Function.Embedding.some` belongs to `B.hadamardExtend` if
and only if `β ∈ B`. -/
@[simp, grind =]
theorem mem_hadamardExtend_sdiff_map [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    {β : Finset V} :
    (univ \ β).map Function.Embedding.some ∈ B.hadamardExtend ↔ β ∈ B := by
  rw [mem_hadamardExtend_iff]
  refine ⟨?_, fun h ↦ Or.inr ⟨β, h, rfl⟩⟩
  rintro (⟨β', -, h⟩ | ⟨β', hβ', h⟩)
  · exact False.elim (insert_none_map_some_ne_sdiff_map_some β' β h)
  · rwa [← sdiff_map_some_injective h]

/-- A complement block `βᶜ.map Function.Embedding.some` belongs to `B.hadamardExtend` if and only
if `β ∈ B`. -/
@[simp, grind =]
theorem mem_hadamardExtend_compl_map [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    {β : Finset V} :
    βᶜ.map Function.Embedding.some ∈ B.hadamardExtend ↔ β ∈ B := by
  rw [compl_eq_univ_sdiff, mem_hadamardExtend_sdiff_map]

private lemma sdiff_mem_hadamardExtend_of_mem [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    {γ : Finset (Option V)} (hγ : γ ∈ B.hadamardExtend) : univ \ γ ∈ B.hadamardExtend := by
  rcases mem_hadamardExtend_iff.mp hγ with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩
  · rw [sdiff_insert_none_map_some]; exact mem_hadamardExtend_sdiff_map.mpr hβ
  · rw [sdiff_sdiff_map_some]; exact mem_hadamardExtend_insert_none.mpr hβ

/-- `Finset.hadamardExtend B` is closed under taking complements `univ \ γ` in `Option V`. -/
@[simp, grind =]
theorem sdiff_mem_hadamardExtend [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    {γ : Finset (Option V)} :
    univ \ γ ∈ B.hadamardExtend ↔ γ ∈ B.hadamardExtend :=
  ⟨fun h ↦ by simpa [sdiff_sdiff_eq_self (subset_univ γ)] using sdiff_mem_hadamardExtend_of_mem h,
    sdiff_mem_hadamardExtend_of_mem⟩

/-- `Finset.hadamardExtend B` is closed under taking complements `γᶜ` in `Option V`. -/
@[simp, grind =]
theorem compl_mem_hadamardExtend [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    {γ : Finset (Option V)} :
    γᶜ ∈ B.hadamardExtend ↔ γ ∈ B.hadamardExtend := by
  rw [compl_eq_univ_sdiff, sdiff_mem_hadamardExtend]

/-- A subset `γ : Finset (Option V)` containing `none` lies in `B.hadamardExtend` iff its `some`
preimage lies in `B`. -/
theorem mem_hadamardExtend_iff_of_none_mem [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    {γ : Finset (Option V)} (h : none ∈ γ) :
    γ ∈ B.hadamardExtend ↔ γ.preimage Option.some (Option.some_injective V).injOn ∈ B := by
  have heq : insert none ((γ.preimage Option.some (Option.some_injective V).injOn).map
      Function.Embedding.some) = γ := by
    ext y
    rcases y with _ | x
    · simp [h]
    · simp
  conv_lhs => rw [← heq]
  exact mem_hadamardExtend_insert_none

/-- A subset `γ : Finset (Option V)` not containing `none` lies in `B.hadamardExtend` iff the
`some` preimage of `univ \ γ` lies in `B`. -/
theorem mem_hadamardExtend_iff_of_none_notMem [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    {γ : Finset (Option V)} (h : none ∉ γ) :
    γ ∈ B.hadamardExtend ↔
      (univ \ γ).preimage Option.some (Option.some_injective V).injOn ∈ B := by
  rw [← sdiff_mem_hadamardExtend]
  exact mem_hadamardExtend_iff_of_none_mem (by simp [h])

/-- Every block family `B` has Hadamard extension of exact cardinality `2 * #B`. -/
theorem card_hadamardExtend [Fintype V] [DecidableEq V] (B : Finset (Finset V)) :
    #(B.hadamardExtend) = 2 * #B := by
  rw [hadamardExtend_def, card_union_of_disjoint,
    card_image_of_injective B insert_none_map_some_injective,
    card_image_of_injective B sdiff_map_some_injective, two_mul]
  rw [disjoint_left]
  rintro _ h₁ h₂
  rcases mem_image.mp h₁ with ⟨β₁, -, rfl⟩
  rcases mem_image.mp h₂ with ⟨β₂, -, h⟩
  exact insert_none_map_some_ne_sdiff_map_some β₁ β₂ h.symm

/-- Transporting `B.hadamardExtend` along `Equiv.optionCongr e` commutes with transporting `B`
along `e : V ≃ W`. -/
theorem map_optionCongr_hadamardExtend [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) (B : Finset (Finset V)) :
    (B.hadamardExtend).map (Finset.mapEmbedding e.optionCongr.toEmbedding).toEmbedding =
      (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).hadamardExtend := by
  have hsn : e.optionCongr.symm none = none := rfl
  have hss : ∀ w : W, e.optionCongr.symm (some w) = some (e.symm w) := fun _ ↦ rfl
  have h1 : ∀ β : Finset V,
      (insert none (β.map Function.Embedding.some)).map e.optionCongr.toEmbedding =
        insert none ((β.map e.toEmbedding).map Function.Embedding.some) := fun β ↦ by
    ext y; rcases y with _ | w <;> simp [hsn, hss]
  have h2 : ∀ β : Finset V,
      ((univ \ β).map Function.Embedding.some).map e.optionCongr.toEmbedding =
        (univ \ β.map e.toEmbedding).map Function.Embedding.some := fun β ↦ by
    ext y; rcases y with _ | w <;> simp [hsn, hss]
  ext δ
  rw [mem_hadamardExtend_iff]
  simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rcases mem_hadamardExtend_iff.mp hγ with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩
    · exact Or.inl ⟨β.map e.toEmbedding, ⟨β, hβ, rfl⟩, (h1 β).symm⟩
    · exact Or.inr ⟨β.map e.toEmbedding, ⟨β, hβ, rfl⟩, (h2 β).symm⟩
  · rintro (⟨_, ⟨β, hβ, rfl⟩, rfl⟩ | ⟨_, ⟨β, hβ, rfl⟩, rfl⟩)
    · exact ⟨insert none (β.map Function.Embedding.some),
        mem_hadamardExtend_insert_none.mpr hβ, h1 β⟩
    · exact ⟨(univ \ β).map Function.Embedding.some,
        mem_hadamardExtend_sdiff_map.mpr hβ, h2 β⟩

/-- The *derived design* `E.derivedDesign p` of a block family `E : Finset (Finset V)` at a point
`p : V`, consisting of `{β \ {p} | p ∈ β, β ∈ E}` viewed as subsets of `{x : V // x ≠ p}`. -/
def derivedDesign [DecidableEq V] (E : Finset (Finset V)) (p : V) :
    Finset (Finset {x : V // x ≠ p}) :=
  (E.filter (p ∈ ·)).image (fun β ↦ (β.erase p).subtype (· ≠ p))

/-- Definitional unfolding of `Finset.derivedDesign`. -/
lemma derivedDesign_def [DecidableEq V] (E : Finset (Finset V)) (p : V) :
    E.derivedDesign p = (E.filter (p ∈ ·)).image (fun β ↦ (β.erase p).subtype (· ≠ p)) :=
  rfl

/-- Existential membership characterization for `Finset.derivedDesign`. -/
theorem mem_derivedDesign_iff_exists [DecidableEq V] {E : Finset (Finset V)} {p : V}
    {γ : Finset {x : V // x ≠ p}} :
    γ ∈ E.derivedDesign p ↔ ∃ β ∈ E, p ∈ β ∧ (β.erase p).subtype (· ≠ p) = γ := by
  simp [derivedDesign_def, and_assoc]

/-- Canonical membership characterization for `Finset.derivedDesign`: `γ ∈ E.derivedDesign p` iff
re-inserting `p` into the subtype-lifted image of `γ` produces a block of `E`. -/
@[simp, grind =]
theorem mem_derivedDesign_iff [DecidableEq V] {E : Finset (Finset V)} {p : V}
    {γ : Finset {x : V // x ≠ p}} :
    γ ∈ E.derivedDesign p ↔
      insert p (γ.map (Function.Embedding.subtype (· ≠ p))) ∈ E := by
  rw [mem_derivedDesign_iff_exists]
  have hnot : p ∉ γ.map (Function.Embedding.subtype (· ≠ p)) := by simp
  constructor
  · rintro ⟨β, hβ, hp, rfl⟩
    have hmap : ((β.erase p).subtype (· ≠ p)).map (Function.Embedding.subtype (· ≠ p)) =
        β.erase p := by
      ext x
      simp only [mem_map, Function.Embedding.subtype_apply, mem_subtype, mem_erase, ne_eq]
      exact ⟨fun ⟨y, ⟨hne, hβy⟩, hyx⟩ ↦ hyx ▸ ⟨hne, hβy⟩,
        fun ⟨hne, hβx⟩ ↦ ⟨⟨x, hne⟩, ⟨hne, hβx⟩, rfl⟩⟩
    rwa [hmap, insert_erase hp]
  · intro hmem
    refine ⟨insert p (γ.map (Function.Embedding.subtype (· ≠ p))), hmem, mem_insert_self _ _, ?_⟩
    rw [erase_insert hnot]
    ext ⟨x, hx⟩
    simp only [mem_subtype, mem_map, Function.Embedding.subtype_apply]
    exact ⟨fun ⟨⟨y, hy'⟩, hy, heq⟩ ↦ by subst heq; exact hy, fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩

/-- The derived design `E.derivedDesign p` has cardinality equal to the point degree
`#(E.filter (p ∈ ·))`. -/
theorem card_derivedDesign [DecidableEq V] (E : Finset (Finset V)) (p : V) :
    #(E.derivedDesign p) = #(E.filter (p ∈ ·)) := by
  rw [derivedDesign_def, card_image_of_injOn]
  intro β₁ hβ₁ β₂ hβ₂ heq
  have hp₁ : p ∈ β₁ := (mem_filter.mp hβ₁).2
  have hp₂ : p ∈ β₂ := (mem_filter.mp hβ₂).2
  have herase : β₁.erase p = β₂.erase p := by
    ext x
    by_cases hx : x = p
    · subst hx; simp
    · have := congrArg (fun s : Finset {y : V // y ≠ p} ↦ (⟨x, hx⟩ : {y : V // y ≠ p}) ∈ s) heq
      simpa [hx] using this
  rw [← insert_erase hp₁, ← insert_erase hp₂, herase]

end HadamardExtendAndDerivedDefs

end Finset

namespace BlockIncidence

namespace Iso

/-- Construct an incidence isomorphism between set-based block families `B₁` and `B₂` from a
point bijection `f : X₁ ≃ X₂` carrying `B₁` onto `B₂`. -/
def ofPointEquiv {X₁ X₂ : Type*} {B₁ : Finset (Finset X₁)}
    {B₂ : Finset (Finset X₂)} (f : X₁ ≃ X₂)
    (hmem : ∀ γ : Finset X₁, γ ∈ B₁ ↔ γ.map f.toEmbedding ∈ B₂) :
    Iso (fun b : B₁ ↦ b.val) (fun b : B₂ ↦ b.val) :=
  let bEquiv : B₁ ≃ B₂ :=
    { toFun := fun b ↦ ⟨b.val.map f.toEmbedding, (hmem b.val).mp b.property⟩
      invFun := fun b ↦
        ⟨b.val.map f.symm.toEmbedding, (hmem _).mpr (by
          have heq : (b.val.map f.symm.toEmbedding).map f.toEmbedding = b.val := by ext x; simp
          rw [heq]
          exact b.property)⟩
      left_inv := fun b ↦ Subtype.ext (by ext x; simp)
      right_inv := fun b ↦ Subtype.ext (by ext x; simp) }
  Iso.mkOfEquivs f bEquiv fun x b ↦ by simp [bEquiv]

/-- The point bijection of `ofPointEquiv f hmem` is `f`. -/
@[simp, grind =]
lemma ofPointEquiv_pointEquiv {X₁ X₂ : Type*} {B₁ : Finset (Finset X₁)}
    {B₂ : Finset (Finset X₂)} (f : X₁ ≃ X₂)
    (hmem : ∀ γ : Finset X₁, γ ∈ B₁ ↔ γ.map f.toEmbedding ∈ B₂) :
    (ofPointEquiv f hmem).pointEquiv = f :=
  rfl

private lemma mem_map_iff {P₁ P₂ : Type*} {E₁ : Finset (Finset P₁)} {E₂ : Finset (Finset P₂)}
    (e : Iso (fun b : E₁ ↦ b.val) (fun b : E₂ ↦ b.val)) (γ : Finset P₁) :
    γ ∈ E₁ ↔ γ.map e.pointEquiv.toEmbedding ∈ E₂ := by
  constructor
  · intro hγ
    rw [Iso.blocks_map_eq e ⟨γ, hγ⟩]
    exact (Iso.blockEquiv e ⟨γ, hγ⟩).property
  · intro hγ
    have hback := (Iso.blockEquiv e.symm ⟨γ.map e.pointEquiv.toEmbedding, hγ⟩).property
    rw [← Iso.blocks_map_eq e.symm ⟨γ.map e.pointEquiv.toEmbedding, hγ⟩] at hback
    have heq : (γ.map e.pointEquiv.toEmbedding).map e.symm.pointEquiv.toEmbedding = γ := by
      ext x; simp
    exact heq ▸ hback

/-- Transport an incidence isomorphism `e` mapping `p₁` to `p₂` to an explicit incidence
isomorphism between the derived designs `E₁.derivedDesign p₁` and `E₂.derivedDesign p₂`. -/
def derivedDesign {P₁ P₂ : Type*} [DecidableEq P₁] [DecidableEq P₂]
    {E₁ : Finset (Finset P₁)} {E₂ : Finset (Finset P₂)}
    (e : Iso (fun b : E₁ ↦ b.val) (fun b : E₂ ↦ b.val)) {p₁ : P₁} {p₂ : P₂}
    (hp : e.pointEquiv p₁ = p₂) :
    Iso (fun b : E₁.derivedDesign p₁ ↦ b.val) (fun b : E₂.derivedDesign p₂ ↦ b.val) :=
  let f : {x : P₁ // x ≠ p₁} ≃ {y : P₂ // y ≠ p₂} :=
    { toFun := fun x ↦ ⟨e.pointEquiv x.val, fun h ↦ x.property (e.pointEquiv.injective
        (h.trans hp.symm))⟩
      invFun := fun y ↦ ⟨e.pointEquiv.symm y.val,
        fun h ↦ y.property (by
          have h1 : e.pointEquiv (e.pointEquiv.symm y.val) = e.pointEquiv p₁ :=
            congrArg e.pointEquiv h
          rw [e.pointEquiv.apply_symm_apply, hp] at h1
          exact h1)⟩
      left_inv := fun x ↦ Subtype.ext (e.pointEquiv.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.pointEquiv.apply_symm_apply y.val) }
  ofPointEquiv f fun γ ↦ by
    rw [Finset.mem_derivedDesign_iff, Finset.mem_derivedDesign_iff, mem_map_iff e]
    have hmap :
        (insert p₁ (γ.map (Function.Embedding.subtype (· ≠ p₁)))).map e.pointEquiv.toEmbedding =
          insert p₂ ((γ.map f.toEmbedding).map (Function.Embedding.subtype (· ≠ p₂))) := by
      ext y
      simp only [Finset.mem_map, Finset.mem_insert, Function.Embedding.subtype_apply,
        Subtype.exists, Equiv.toEmbedding_apply, f]
      constructor
      · rintro ⟨z, rfl | ⟨x, hx, hmem, rfl⟩, rfl⟩
        · exact Or.inl hp
        · refine Or.inr ⟨e.pointEquiv x, fun h ↦ hx (e.pointEquiv.injective (h.trans hp.symm)),
            ⟨x, hx, hmem, Subtype.ext rfl⟩, rfl⟩
      · rintro (rfl | ⟨z, hz, ⟨x, hx, hmem, heq⟩, rfl⟩)
        · exact ⟨p₁, Or.inl rfl, hp⟩
        · have hz' : z = e.pointEquiv x := congrArg Subtype.val heq.symm
          exact ⟨x, Or.inr ⟨x, hx, hmem, rfl⟩, hz'.symm⟩
    rw [hmap]

/-- An incidence isomorphism `e` sending `p₁` to `p₂` induces an isomorphism between the derived
designs `E₁.derivedDesign p₁` and `E₂.derivedDesign p₂`. -/
theorem derivedDesign_iso {P₁ P₂ : Type*} [DecidableEq P₁] [DecidableEq P₂]
    {E₁ : Finset (Finset P₁)} {E₂ : Finset (Finset P₂)}
    (e : Iso (fun b : E₁ ↦ b.val) (fun b : E₂ ↦ b.val)) {p₁ : P₁} {p₂ : P₂}
    (hp : e.pointEquiv p₁ = p₂) :
    Nonempty (Iso (fun b : E₁.derivedDesign p₁ ↦ b.val) (fun b : E₂.derivedDesign p₂ ↦ b.val)) :=
  ⟨e.derivedDesign hp⟩

/-- Lift an incidence isomorphism `e` between `B₁` and `B₂` to an explicit incidence isomorphism
between `B₁.hadamardExtend` and `B₂.hadamardExtend` with point equivalence
`e.pointEquiv.optionCongr`. -/
def hadamardExtend {P₁ P₂ : Type*} [Fintype P₁] [DecidableEq P₁] [Fintype P₂] [DecidableEq P₂]
    {B₁ : Finset (Finset P₁)} {B₂ : Finset (Finset P₂)}
    (e : Iso (fun b : B₁ ↦ b.val) (fun b : B₂ ↦ b.val)) :
    Iso (fun b : B₁.hadamardExtend ↦ b.val) (fun b : B₂.hadamardExtend ↦ b.val) :=
  ofPointEquiv e.pointEquiv.optionCongr fun γ ↦ by
    have himg : B₁.map (Finset.mapEmbedding e.pointEquiv.toEmbedding).toEmbedding = B₂ := by
      ext β₂
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
      constructor
      · rintro ⟨β₁, hβ₁, rfl⟩; exact (mem_map_iff e β₁).mp hβ₁
      · intro hβ₂
        refine ⟨β₂.map e.pointEquiv.symm.toEmbedding, (mem_map_iff e _).mpr ?_, by ext x; simp⟩
        have heq : (β₂.map e.pointEquiv.symm.toEmbedding).map e.pointEquiv.toEmbedding = β₂ := by
          ext x; simp
        rw [heq]
        exact hβ₂
    have hext := Finset.map_optionCongr_hadamardExtend e.pointEquiv B₁
    rw [himg] at hext
    have hmem : γ ∈ B₁.hadamardExtend ↔
        γ.map e.pointEquiv.optionCongr.toEmbedding ∈
          (B₁.hadamardExtend).map
            (Finset.mapEmbedding e.pointEquiv.optionCongr.toEmbedding).toEmbedding := by
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
      exact ⟨fun h ↦ ⟨γ, h, rfl⟩,
        fun ⟨γ', hγ', heq⟩ ↦ Finset.map_injective e.pointEquiv.optionCongr.toEmbedding heq ▸ hγ'⟩
    exact hmem.trans (by rw [hext])

/-- The point bijection of `e.hadamardExtend` is `e.pointEquiv.optionCongr`. -/
@[simp, grind =]
lemma hadamardExtend_pointEquiv {P₁ P₂ : Type*} [Fintype P₁] [DecidableEq P₁] [Fintype P₂]
    [DecidableEq P₂] {B₁ : Finset (Finset P₁)} {B₂ : Finset (Finset P₂)}
    (e : Iso (fun b : B₁ ↦ b.val) (fun b : B₂ ↦ b.val)) :
    (e.hadamardExtend).pointEquiv = e.pointEquiv.optionCongr :=
  rfl

/-- Isomorphic block families `B₁` and `B₂` have isomorphic Hadamard extensions. -/
theorem hadamardExtend_iso {P₁ P₂ : Type*} [Fintype P₁] [DecidableEq P₁] [Fintype P₂]
    [DecidableEq P₂] {B₁ : Finset (Finset P₁)} {B₂ : Finset (Finset P₂)}
    (h : Nonempty (Iso (fun b : B₁ ↦ b.val) (fun b : B₂ ↦ b.val))) :
    Nonempty (Iso (fun b : B₁.hadamardExtend ↦ b.val) (fun b : B₂.hadamardExtend ↦ b.val)) :=
  let ⟨e⟩ := h
  ⟨e.hadamardExtend⟩

end Iso

end BlockIncidence

namespace Finset

/-! ### 2. Extension and Derived Design Theorems for `2 ≤ t` -/

section ExtendAndDerivedTheorems

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rcases n with _ | _ | n
  · simp
  · simp
  · have hdf := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
      Nat.factorial_zero] at hdf
    rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 0 = n + 2 by omega] at hdf
    rw [show n + 2 - 1 = n + 1 by omega]
    linarith

private lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  rcases n with _ | _ | _ | n
  · decide
  · decide
  · decide
  · have hdf := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
      Nat.factorial_zero] at hdf
    rw [show n + 3 - 2 = n + 1 by omega, show n + 3 - 1 = n + 2 by omega,
      show n + 3 - 0 = n + 3 by omega] at hdf
    rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega]
    linarith

section FintypeOnly

variable {V : Type*} [Fintype V]

/-- Any `3`-`(4t, 2t, t - 1)`-design (`2 ≤ t`) has exactly `8 * t - 2` blocks. -/
theorem IsTDesign.card_blocks_hadamardThree {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) :
    #E = 8 * t - 2 := by
  obtain ⟨k, rfl⟩ := show ∃ k, t = k + 2 from ⟨t - 2, by omega⟩
  have hm := congrArg (6 * ·) hE.card_mul_choose_eq
  have hd2 := six_mul_choose_three (2 * (k + 2))
  have hd4 := six_mul_choose_three (4 * (k + 2))
  have hpos : 0 < 6 * (2 * (k + 2)).choose 3 := by
    have := Nat.choose_pos (by omega : 3 ≤ 2 * (k + 2))
    omega
  have hmul : #E * (6 * (2 * (k + 2)).choose 3) =
      (8 * (k + 2) - 2) * (6 * (2 * (k + 2)).choose 3) := by
    calc #E * (6 * (2 * (k + 2)).choose 3)
        = 6 * (#E * (2 * (k + 2)).choose 3) := by ring
      _ = ((k + 2) - 1) * (6 * (4 * (k + 2)).choose 3) := by rw [hm]; ring
      _ = (8 * (k + 2) - 2) * (6 * (2 * (k + 2)).choose 3) := by
            rw [hd2, hd4]
            have ha : 4 * (k + 2) - 1 = 4 * k + 7 := by omega
            have hb : 4 * (k + 2) - 2 = 4 * k + 6 := by omega
            have hc : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
            have hd : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
            have he : (k + 2) - 1 = k + 1 := by omega
            have hf : 8 * (k + 2) - 2 = 8 * k + 14 := by omega
            rw [ha, hb, hc, hd, he, hf]
            ring
  exact Nat.mul_right_cancel hpos hmul

/-- Any `3`-`(4t, 2t, t - 1)`-design (`2 ≤ t`) reduces to a `(4t, 2t, 2t - 1)`-BIBD. -/
theorem IsTDesign.isBIBD_hadamardThree {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) :
    E.IsBIBD (4 * t) (2 * t) (2 * t - 1) := by
  have hred := hE.isBIBD_of_two_le (by decide) (by omega) (by omega)
  simp only [show 3 - 2 = 1 from rfl, Nat.choose_one_right] at hred
  have hdiv : (t - 1) * (4 * t - 2) / (2 * t - 2) = 2 * t - 1 := by
    have hmul : (t - 1) * (4 * t - 2) = (2 * t - 1) * (2 * t - 2) := by
      obtain ⟨k, rfl⟩ := show ∃ k, t = k + 2 from ⟨t - 2, by omega⟩
      have ha : 4 * (k + 2) - 2 = 4 * k + 6 := by omega
      have hb : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
      have hc : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
      have hd : (k + 2) - 1 = k + 1 := by omega
      rw [ha, hb, hc, hd]
      ring
    rw [hmul, Nat.mul_div_cancel _ (by omega)]
  rwa [hdiv] at hred

/-- Any `3`-`(4t, 2t, t - 1)`-design (`2 ≤ t`) reduces to a `1`-`(4t, 2t, 4t - 1)`-design. -/
theorem IsTDesign.isTDesign_one_hadamardThree {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) :
    E.IsTDesign 1 (4 * t) (2 * t) (4 * t - 1) := by
  have hred := hE.isTDesign_one (by decide) (by omega) (by omega)
  simp only [show 3 - 1 = 2 from rfl] at hred
  have hdiv : (t - 1) * (4 * t - 1).choose 2 / (2 * t - 1).choose 2 = 4 * t - 1 := by
    obtain ⟨k, rfl⟩ := show ∃ k, t = k + 2 from ⟨t - 2, by omega⟩
    have h2 := two_mul_choose_two (2 * (k + 2) - 1)
    have h4 := two_mul_choose_two (4 * (k + 2) - 1)
    have hmul2 : 2 * ((k + 2 - 1) * (4 * (k + 2) - 1).choose 2) =
        2 * ((4 * (k + 2) - 1) * (2 * (k + 2) - 1).choose 2) := by
      rw [show 2 * ((k + 2 - 1) * (4 * (k + 2) - 1).choose 2) =
          (k + 2 - 1) * (2 * (4 * (k + 2) - 1).choose 2) by ring,
        show 2 * ((4 * (k + 2) - 1) * (2 * (k + 2) - 1).choose 2) =
          (4 * (k + 2) - 1) * (2 * (2 * (k + 2) - 1).choose 2) by ring, h4, h2]
      have hb : 4 * (k + 2) - 1 - 1 = 4 * k + 6 := by omega
      have ha : 4 * (k + 2) - 1 = 4 * k + 7 := by omega
      have hd : 2 * (k + 2) - 1 - 1 = 2 * k + 2 := by omega
      have hc : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
      have he : k + 2 - 1 = k + 1 := by omega
      rw [hb, ha, hd, hc, he]
      ring
    have hmul := Nat.mul_left_cancel (by decide : 0 < 2) hmul2
    rw [hmul, Nat.mul_div_cancel _ (Nat.choose_pos (by omega : 2 ≤ 2 * (k + 2) - 1))]
  rwa [hdiv] at hred

end FintypeOnly

section FintypeDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_sdiff_univ_eq {α : Type*} [Fintype α] [DecidableEq α] (β : Finset α) :
    #(univ \ β) = Fintype.card α - #β := by
  have h := card_sdiff_add_card_inter (univ : Finset α) β
  rw [univ_inter, card_univ] at h
  omega

/-- **Hadamard `3`-design extension**: extending a symmetric `(4t - 1, 2t - 1, t - 1)`-BIBD `B`
(`2 ≤ t`) produces a `3`-`(4t, 2t, t - 1)`-design `B.hadamardExtend` on `Option V`. -/
theorem IsSymmetricBIBD.isTDesign_hadamardExtend {t : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD (4 * t - 1) (2 * t - 1) (t - 1)) (ht : 2 ≤ t) :
    (B.hadamardExtend).IsTDesign 3 (4 * t) (2 * t) (t - 1) := by
  have hV : Fintype.card V = 4 * t - 1 := hB.isBIBD.card_ground
  have hVopt : Fintype.card (Option V) = 4 * t := by
    rw [Fintype.card_option, hV]; omega
  rw [isTDesign_iff]
  refine ⟨hVopt, by omega, fun γ hγ ↦ ?_, fun T hT ↦ ?_⟩
  · rcases mem_hadamardExtend_iff.mp hγ with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩
    · have hn : none ∉ β.map Function.Embedding.some := by simp
      rw [card_insert_of_notMem hn, card_map, hB.isBIBD.card_block hβ]
      omega
    · rw [card_map, card_sdiff_univ_eq, hV, hB.isBIBD.card_block hβ]
      omega
  · let B₁ := B.image (fun β ↦ insert none (β.map Function.Embedding.some))
    let B₂ := B.image (fun β ↦ (univ \ β).map Function.Embedding.some)
    have hdisj : Disjoint B₁ B₂ := by
      rw [disjoint_left]
      rintro _ h₁ h₂
      rcases mem_image.mp h₁ with ⟨β₁, -, rfl⟩
      rcases mem_image.mp h₂ with ⟨β₂, -, h⟩
      exact insert_none_map_some_ne_sdiff_map_some β₁ β₂ h.symm
    have hsplit : #((B.hadamardExtend).filter (T ⊆ ·)) =
        #(B₁.filter (T ⊆ ·)) + #(B₂.filter (T ⊆ ·)) := by
      rw [hadamardExtend_def, filter_union]
      exact card_union_of_disjoint
        (hdisj.mono (filter_subset _ _) (filter_subset _ _))
    have hc1 : #(B₁.filter (T ⊆ ·)) =
        #(B.filter (fun β ↦ T ⊆ insert none (β.map Function.Embedding.some))) := by
      rw [filter_image, card_image_of_injOn]
      intro x _ y _ hxy
      exact insert_none_map_some_injective hxy
    have hc2 : #(B₂.filter (T ⊆ ·)) =
        #(B.filter (fun β ↦ T ⊆ (univ \ β).map Function.Embedding.some)) := by
      rw [filter_image, card_image_of_injOn]
      intro x _ y _ hxy
      exact sdiff_map_some_injective hxy
    rw [hsplit, hc1, hc2]
    by_cases hnone : none ∈ T
    · let T₀ : Finset V := T.preimage Option.some (Option.some_injective V).injOn
      have hT_eq : insert none (T₀.map Function.Embedding.some) = T := by
        ext y; rcases y with _ | x <;> simp [T₀, hnone]
      have hT₀_card : #T₀ = 2 := by
        have hnot : none ∉ T₀.map Function.Embedding.some := by simp
        have hc := congrArg card hT_eq
        rw [card_insert_of_notMem hnot, card_map, hT] at hc
        omega
      have hfilt1 : B.filter (fun β ↦ T ⊆ insert none (β.map Function.Embedding.some)) =
          B.filter (T₀ ⊆ ·) := by
        ext β
        simp only [mem_filter]
        refine and_congr_right fun _ ↦ ⟨fun hsub x hx ↦ ?_, fun hsub ↦ ?_⟩
        · have hxT : some x ∈ T := by rw [← hT_eq]; exact mem_insert_of_mem (mem_map_of_mem _ hx)
          simpa using hsub hxT
        · rw [← hT_eq]
          exact insert_subset_insert none (map_subset_map.mpr hsub)
      have hfilt2 : B.filter (fun β ↦ T ⊆ (univ \ β).map Function.Embedding.some) = ∅ := by
        rw [filter_eq_empty_iff]
        intro β _ hsub
        simpa using hsub hnone
      rw [hfilt1, hfilt2, card_empty, add_zero]
      exact hB.isBIBD.card_filter_subset_eq hT₀_card
    · let S : Finset V := T.preimage Option.some (Option.some_injective V).injOn
      have hS_eq : S.map Function.Embedding.some = T := by
        ext y; rcases y with _ | x <;> simp [S, hnone]
      have hS_card : #S = 3 := by simpa [← hS_eq] using hT
      obtain ⟨a, b, c, hab, hac, hbc, hS_abc⟩ := card_eq_three.mp hS_card
      have hfilt1 : B.filter (fun β ↦ T ⊆ insert none (β.map Function.Embedding.some)) =
          B.filter (fun β ↦ a ∈ β ∧ b ∈ β ∧ c ∈ β) := by
        ext β
        simp only [mem_filter]
        refine and_congr_right fun _ ↦ ?_
        rw [← hS_eq, hS_abc]
        simp [insert_subset_iff, singleton_subset_iff]
      have hfilt2 : B.filter (fun β ↦ T ⊆ (univ \ β).map Function.Embedding.some) =
          B.filter (fun β ↦ a ∉ β ∧ b ∉ β ∧ c ∉ β) := by
        ext β
        simp only [mem_filter]
        refine and_congr_right fun _ ↦ ?_
        rw [← hS_eq, hS_abc]
        simp [insert_subset_iff, singleton_subset_iff]
      rw [hfilt1, hfilt2]
      let f : V → Finset V → ℤ := fun x β ↦ if x ∈ β then 1 else 0
      have hpt : ∀ β : Finset V,
          (if a ∈ β ∧ b ∈ β ∧ c ∈ β then (1 : ℤ) else 0) +
              (if a ∉ β ∧ b ∉ β ∧ c ∉ β then (1 : ℤ) else 0) =
            1 - (f a β + f b β + f c β) +
              (f a β * f b β + f a β * f c β + f b β * f c β) := fun β ↦ by
        by_cases ha : a ∈ β <;> by_cases hb : b ∈ β <;> by_cases hc : c ∈ β <;>
          simp [f, ha, hb, hc]
      have hsum_pt :
          ∑ β ∈ B, ((if a ∈ β ∧ b ∈ β ∧ c ∈ β then (1 : ℤ) else 0) +
              (if a ∉ β ∧ b ∉ β ∧ c ∉ β then (1 : ℤ) else 0)) =
            ∑ β ∈ B, (1 - (f a β + f b β + f c β) +
              (f a β * f b β + f a β * f c β + f b β * f c β)) :=
        sum_congr rfl fun β _ ↦ hpt β
      have hf1 : ∀ x : V, ∑ β ∈ B, f x β = (2 * t - 1 : ℤ) := fun x ↦ by
        have hx := hB.card_filter_mem_eq (by omega) x
        have hsum : ∑ β ∈ B, f x β = (#(B.filter (x ∈ ·)) : ℤ) := by
          simp [f, sum_boole]
        rw [hsum, hx]; omega
      have hf2 : ∀ {x y : V}, x ≠ y → ∑ β ∈ B, f x β * f y β = (t - 1 : ℤ) := fun {x y} hxy ↦ by
        have hxyc := hB.isBIBD.card_filter_pair_eq hxy
        have hsum : ∑ β ∈ B, f x β * f y β =
            (#(B.filter (fun β ↦ x ∈ β ∧ y ∈ β)) : ℤ) := by
          have hite : ∀ β : Finset V, f x β * f y β =
              if x ∈ β ∧ y ∈ β then (1 : ℤ) else 0 := fun β ↦ by
            by_cases hx : x ∈ β <;> by_cases hy : y ∈ β <;> simp [f, hx, hy]
          simp_rw [hite, sum_boole]
        rw [hsum, hxyc]; omega
      have hB_card : ∑ _β ∈ B, (1 : ℤ) = (4 * t - 1 : ℤ) := by
        simp [hB.card_blocks]; omega
      rw [sum_add_distrib, sum_boole, sum_boole] at hsum_pt
      simp only [sum_add_distrib, sum_sub_distrib, hB_card, hf1,
        hf2 hab, hf2 hac, hf2 hbc] at hsum_pt
      omega

/-- The Hadamard extension of a symmetric `(4t - 1, 2t - 1, t - 1)`-BIBD has exact block count
`8 * t - 2`. -/
theorem IsSymmetricBIBD.card_hadamardExtend {t : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD (4 * t - 1) (2 * t - 1) (t - 1)) (ht : 2 ≤ t) :
    #(B.hadamardExtend) = 8 * t - 2 := by
  rw [Finset.card_hadamardExtend, hB.card_blocks]; omega

/-- In any `3`-`(4t, 2t, t - 1)`-design (`2 ≤ t`), every point `p : V` lies in `4 * t - 1`
blocks. -/
theorem IsTDesign.card_filter_mem_hadamardThree {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) (p : V) :
    #(E.filter (p ∈ ·)) = 4 * t - 1 := by
  have h1 := hE.isTDesign_one_hadamardThree ht
  have heq : E.filter (p ∈ ·) = E.filter ({p} ⊆ ·) := by ext β; simp
  rw [heq, h1.card_filter_subset_eq (card_singleton p)]

/-- **Derived symmetric `2`-design theorem**: for any `3`-`(4t, 2t, t - 1)`-design `E` (`2 ≤ t`)
and any point `p : V`, `E.derivedDesign p` is a symmetric `(4t - 1, 2t - 1, t - 1)`-BIBD. -/
theorem IsTDesign.isSymmetricBIBD_derivedDesign {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) (p : V) :
    (E.derivedDesign p).IsSymmetricBIBD (4 * t - 1) (2 * t - 1) (t - 1) := by
  have hVsub : Fintype.card {x : V // x ≠ p} = 4 * t - 1 := by
    have hc := Fintype.card_congr (Equiv.optionSubtypeNe p)
    rw [Fintype.card_option, hE.card_ground] at hc
    omega
  rw [isSymmetricBIBD_iff, isBIBD_iff]
  refine ⟨⟨hVsub, by omega, fun γ hγ ↦ ?_, fun T hT ↦ ?_⟩, ?_⟩
  · rw [mem_derivedDesign_iff] at hγ
    have hc := hE.card_block hγ
    have hnot : p ∉ γ.map (Function.Embedding.subtype (· ≠ p)) := by simp
    rw [card_insert_of_notMem hnot, card_map] at hc
    omega
  · let T' : Finset V := insert p (T.map (Function.Embedding.subtype (· ≠ p)))
    have hnotT : p ∉ T.map (Function.Embedding.subtype (· ≠ p)) := by simp
    have hT'_card : #T' = 3 := by
      dsimp [T']; rw [card_insert_of_notMem hnotT, card_map, hT]
    rw [← hE.card_filter_subset_eq hT'_card]
    refine card_bij (fun γ _ ↦ insert p (γ.map (Function.Embedding.subtype (· ≠ p))))
      ?_ ?_ ?_
    · intro γ hγ
      rw [mem_filter, mem_derivedDesign_iff] at hγ
      refine mem_filter.mpr ⟨hγ.1, ?_⟩
      dsimp [T']
      exact insert_subset_insert p (map_subset_map.mpr hγ.2)
    · intro γ₁ _ γ₂ _ heq
      have h1 : p ∉ γ₁.map (Function.Embedding.subtype (· ≠ p)) := by simp
      have h2 : p ∉ γ₂.map (Function.Embedding.subtype (· ≠ p)) := by simp
      have her := congrArg (·.erase p) heq
      rw [erase_insert h1, erase_insert h2] at her
      exact map_injective (Function.Embedding.subtype (· ≠ p)) her
    · intro β hβ
      rw [mem_filter] at hβ
      have hpβ : p ∈ β := hβ.2 (mem_insert_self p _)
      let γ : Finset {x : V // x ≠ p} := (β.erase p).subtype (· ≠ p)
      have hmap : insert p (γ.map (Function.Embedding.subtype (· ≠ p))) = β := by
        have hγm : γ.map (Function.Embedding.subtype (· ≠ p)) = β.erase p := by
          ext x
          simp only [γ, mem_map, Function.Embedding.subtype_apply, mem_subtype, mem_erase, ne_eq]
          exact ⟨fun ⟨y, ⟨hne, hbx⟩, hyx⟩ ↦ hyx ▸ ⟨hne, hbx⟩,
            fun ⟨hne, hbx⟩ ↦ ⟨⟨x, hne⟩, ⟨hne, hbx⟩, rfl⟩⟩
        rw [hγm, insert_erase hpβ]
      refine ⟨γ, mem_filter.mpr ⟨mem_derivedDesign_iff.mpr (hmap ▸ hβ.1), fun x hx ↦ ?_⟩, hmap⟩
      have hx' : (x : V) ∈ T' := mem_insert_of_mem (mem_map_of_mem _ hx)
      exact mem_subtype.mpr (mem_erase.mpr ⟨x.property, hβ.2 hx'⟩)
  · rw [card_derivedDesign, hE.card_filter_mem_hadamardThree ht p]

end FintypeDecidable

section OptionSomeNeNone

/-- Canonical equivalence between `V` and `{x : Option V // x ≠ none}` via `Option.some`. -/
def optionSomeNeNoneEquiv (V : Type*) : V ≃ {x : Option V // x ≠ none} where
  toFun x := ⟨some x, Option.some_ne_none x⟩
  invFun y := y.val.get (Option.ne_none_iff_isSome.mp y.property)
  left_inv _ := rfl
  right_inv y := by
    rcases y with ⟨_ | x, h⟩
    · exact absurd rfl h
    · rfl

/-- Coercing `optionSomeNeNoneEquiv V x` back to `Option V` yields `some x`. -/
@[simp, grind =]
lemma optionSomeNeNoneEquiv_apply {V : Type*} (x : V) :
    (optionSomeNeNoneEquiv V x : Option V) = some x :=
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deriving `B.hadamardExtend` at `none` recovers the `Finset.mapEmbedding` image of `B` under
`optionSomeNeNoneEquiv V`. -/
theorem derivedDesign_hadamardExtend_none (B : Finset (Finset V)) :
    (B.hadamardExtend).derivedDesign none =
      B.map (Finset.mapEmbedding (optionSomeNeNoneEquiv V).toEmbedding).toEmbedding := by
  ext γ
  simp only [mem_derivedDesign_iff, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  have hmem := mem_hadamardExtend_iff_of_none_mem
    (B := B) (γ := insert none (γ.map (Function.Embedding.subtype (· ≠ none))))
    (mem_insert_self _ _)
  rw [hmem]
  have hpre : (insert none (γ.map (Function.Embedding.subtype (· ≠ none)))).preimage
      Option.some (Option.some_injective V).injOn =
      γ.map (optionSomeNeNoneEquiv V).symm.toEmbedding := by
    ext x
    simp only [mem_preimage, mem_insert, Option.some_ne_none, false_or, mem_map,
      Function.Embedding.subtype_apply, Equiv.toEmbedding_apply, Subtype.exists]
    constructor
    · rintro ⟨y, hy, hmemy, hyx⟩
      have hs : some x = some ((optionSomeNeNoneEquiv V).symm ⟨y, hy⟩) := by
        rw [← hyx]
        rcases y with _ | w
        · exact absurd rfl hy
        · rfl
      exact ⟨y, hy, hmemy, Option.some_injective V hs.symm⟩
    · rintro ⟨y, hy, hmemy, rfl⟩
      refine ⟨y, hy, hmemy, ?_⟩
      rcases y with _ | w
      · exact absurd rfl hy
      · rfl
  rw [hpre]
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    ext x; simp
  · rintro ⟨β, hβ, rfl⟩
    have heq : (β.map (optionSomeNeNoneEquiv V).toEmbedding).map
        (optionSomeNeNoneEquiv V).symm.toEmbedding = β := by
      ext x; simp
    rw [heq]
    exact hβ

/-- Explicit canonical isomorphism from `(B.hadamardExtend).derivedDesign none` onto `B`. -/
def derivedDesignHadamardExtendNoneIso (B : Finset (Finset V)) :
    BlockIncidence.Iso (fun b : (B.hadamardExtend).derivedDesign none ↦ b.val)
      (fun b : B ↦ b.val) :=
  BlockIncidence.Iso.ofPointEquiv (optionSomeNeNoneEquiv V).symm fun γ ↦ by
    have himg := derivedDesign_hadamardExtend_none B
    have hmem : γ.map (optionSomeNeNoneEquiv V).symm.toEmbedding ∈ B ↔
        (γ.map (optionSomeNeNoneEquiv V).symm.toEmbedding).map
            (optionSomeNeNoneEquiv V).toEmbedding ∈
          B.map (Finset.mapEmbedding (optionSomeNeNoneEquiv V).toEmbedding).toEmbedding := by
      simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
      exact ⟨fun h ↦ ⟨_, h, rfl⟩,
        fun ⟨β, hβ, heq⟩ ↦ map_injective (optionSomeNeNoneEquiv V).toEmbedding heq ▸ hβ⟩
    have heq : (γ.map (optionSomeNeNoneEquiv V).symm.toEmbedding).map
        (optionSomeNeNoneEquiv V).toEmbedding = γ := by
      ext x; simp
    rw [heq, ← himg] at hmem
    exact hmem.symm

/-- Deriving `B.hadamardExtend` at `none` yields a design canonically isomorphic to `B`. -/
theorem nonempty_iso_derivedDesign_hadamardExtend_none (B : Finset (Finset V)) :
    Nonempty (BlockIncidence.Iso (fun b : (B.hadamardExtend).derivedDesign none ↦ b.val)
      (fun b : B ↦ b.val)) :=
  ⟨derivedDesignHadamardExtendNoneIso B⟩

end OptionSomeNeNone

end ExtendAndDerivedTheorems

/-! ### 3. Cubic Variance Identity, Complement Closure, Uniqueness, and Isomorphism Criterion -/

section StructureAndUniqueness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Subdesign block-intersection moment identity: in any `s`-`(v, k, l)`-design `E` and any
block `β ∈ E`, the `s`-binomial intersection sum over `E.erase β` equals `k.choose s * (l - 1)`. -/
theorem IsTDesign.sum_choose_card_inter_erase {s v k l : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign s v k l) {β : Finset V} (hβ : β ∈ E) :
    ∑ γ ∈ E.erase β, (#(β ∩ γ)).choose s = k.choose s * (l - 1) := by
  have h1 : ∀ γ : Finset V, (#(β ∩ γ)).choose s =
      ∑ T ∈ β.powersetCard s, if T ⊆ γ then 1 else 0 := fun γ ↦ by
    rw [← card_powersetCard s (β ∩ γ)]
    have heq : (β ∩ γ).powersetCard s = (β.powersetCard s).filter (· ⊆ γ) := by
      ext T
      simp only [mem_powersetCard, mem_filter, subset_inter_iff]
      tauto
    rw [heq, card_filter]
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ T ∈ β.powersetCard s,
      ∑ γ ∈ E.erase β, (if T ⊆ γ then 1 else 0) = l - 1 := fun T hT ↦ by
    rw [← card_filter]
    have hTf := mem_powersetCard.mp hT
    have heq : (E.erase β).filter (T ⊆ ·) = (E.filter (T ⊆ ·)).erase β := by
      ext γ; simp only [mem_filter, mem_erase]; tauto
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hβ, hTf.1⟩), hE.card_filter_subset_eq hTf.2]
  rw [sum_congr rfl h2, sum_const, card_powersetCard, hE.card_block hβ, smul_eq_mul]

/-- **Cubic variance identity for Hadamard `3`-designs**: for any block `β ∈ E` of a
`3`-`(4t, 2t, t - 1)`-design (`2 ≤ t`), `∑ γ ∈ E.erase β, a * (a - t)^2 = 0` in `ℤ`, where
`a = #(β ∩ γ)`. -/
theorem IsTDesign.sum_card_inter_mul_sub_sq_eq_zero_hadamardThree {t : ℕ}
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1))
    (ht : 2 ≤ t) {β : Finset V} (hβ : β ∈ E) :
    ∑ γ ∈ E.erase β, (#(β ∩ γ) : ℤ) * ((#(β ∩ γ) : ℤ) - (t : ℤ)) ^ 2 = 0 := by
  obtain ⟨k, rfl⟩ := show ∃ k, t = k + 2 from ⟨t - 2, by omega⟩
  have hE1 := hE.isTDesign_one_hadamardThree ht
  have hE2 := hE.isBIBD_hadamardThree ht
  have hm1_nat := hE1.sum_choose_card_inter_erase hβ
  have hm2_nat := hE2.sum_choose_card_inter_erase hβ
  have hm3_nat := hE.sum_choose_card_inter_erase hβ
  have hm1 : ∑ γ ∈ E.erase β, (#(β ∩ γ) : ℤ) =
      (2 * ((k : ℤ) + 2)) * (4 * ((k : ℤ) + 2) - 2) := by
    have hz := congrArg (Nat.cast (R := ℤ)) hm1_nat
    simp only [Nat.choose_one_right, Nat.cast_sum] at hz
    rw [hz]
    have hb : 4 * (k + 2) - 1 - 1 = 4 * k + 6 := by omega
    rw [hb]
    push_cast
    ring
  have hm2 : ∑ γ ∈ E.erase β, (#(β ∩ γ) : ℤ) * ((#(β ∩ γ) : ℤ) - 1) =
      (2 * ((k : ℤ) + 2)) * (2 * ((k : ℤ) + 2) - 1) * (2 * ((k : ℤ) + 2) - 2) := by
    have h2 : ∀ n : ℕ, ((2 * n.choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := fun n ↦ by
      rw [two_mul_choose_two]
      rcases n with _ | n
      · simp
      · push_cast; ring
    have hz := congrArg (fun m : ℕ ↦ ((2 * m : ℕ) : ℤ)) hm2_nat
    rw [Finset.mul_sum] at hz
    simp only [Nat.cast_sum] at hz
    simp_rw [h2] at hz
    rw [hz]
    have h2' := h2 (2 * (k + 2))
    push_cast at h2' ⊢
    rw [← mul_assoc, h2']
    have ha : 2 * (k + 2) - 1 - 1 = 2 * k + 2 := by omega
    rw [ha]
    push_cast
    ring
  have hm3 : ∑ γ ∈ E.erase β,
        (#(β ∩ γ) : ℤ) * ((#(β ∩ γ) : ℤ) - 1) * ((#(β ∩ γ) : ℤ) - 2) =
      (2 * ((k : ℤ) + 2)) * (2 * ((k : ℤ) + 2) - 1) * (2 * ((k : ℤ) + 2) - 2) *
        (((k : ℤ) + 2) - 2) := by
    have h6 : ∀ n : ℕ, ((6 * n.choose 3 : ℕ) : ℤ) =
        (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := fun n ↦ by
      rw [six_mul_choose_three]
      rcases n with _ | _ | n
      · simp
      · simp
      · push_cast; ring
    have hz := congrArg (fun m : ℕ ↦ ((6 * m : ℕ) : ℤ)) hm3_nat
    rw [Finset.mul_sum] at hz
    simp only [Nat.cast_sum] at hz
    simp_rw [h6] at hz
    rw [hz]
    have h6' := h6 (2 * (k + 2))
    push_cast at h6' ⊢
    rw [← mul_assoc, h6']
    ring
  have hpoly : ∀ x : ℤ, x * (x - ((k : ℤ) + 2)) ^ 2 =
      x * (x - 1) * (x - 2) + (3 - 2 * ((k : ℤ) + 2)) * (x * (x - 1)) +
        (((k : ℤ) + 2) - 1) ^ 2 * x := fun x ↦ by ring
  have hsum : ∑ γ ∈ E.erase β, (#(β ∩ γ) : ℤ) * ((#(β ∩ γ) : ℤ) - ((k : ℤ) + 2)) ^ 2 =
      (∑ γ ∈ E.erase β, (#(β ∩ γ) : ℤ) * ((#(β ∩ γ) : ℤ) - 1) * ((#(β ∩ γ) : ℤ) - 2)) +
        (3 - 2 * ((k : ℤ) + 2)) *
          (∑ γ ∈ E.erase β, (#(β ∩ γ) : ℤ) * ((#(β ∩ γ) : ℤ) - 1)) +
        (((k : ℤ) + 2) - 1) ^ 2 * (∑ γ ∈ E.erase β, (#(β ∩ γ) : ℤ)) := by
    simp_rw [hpoly, sum_add_distrib, ← mul_sum]
  push_cast
  rw [hsum, hm3, hm2, hm1]
  ring

/-- **Block intersection dichotomy**: in any `3`-`(4t, 2t, t - 1)`-design (`2 ≤ t`), any two
distinct blocks intersect in `0` or `t` points. -/
theorem IsTDesign.card_inter_eq_zero_or_eq_hadamardThree {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t)
    {β₁ β₂ : Finset V} (hβ₁ : β₁ ∈ E) (hβ₂ : β₂ ∈ E) (hne : β₁ ≠ β₂) :
    #(β₁ ∩ β₂) = 0 ∨ #(β₁ ∩ β₂) = t := by
  have hsum := hE.sum_card_inter_mul_sub_sq_eq_zero_hadamardThree ht hβ₁
  have hnonneg : ∀ γ ∈ E.erase β₁,
      (0 : ℤ) ≤ (#(β₁ ∩ γ) : ℤ) * ((#(β₁ ∩ γ) : ℤ) - (t : ℤ)) ^ 2 := fun γ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hzero := (sum_eq_zero_iff_of_nonneg hnonneg).mp hsum β₂ (mem_erase.mpr ⟨hne.symm, hβ₂⟩)
  rcases mul_eq_zero.mp hzero with ha | hsq
  · exact Or.inl (by omega)
  · have hsub := sq_eq_zero_iff.mp hsq
    exact Or.inr (by omega)

private lemma sdiff_eq_of_disjoint_hadamard {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) {β γ : Finset V} (hβ : β ∈ E) (hγ : γ ∈ E)
    (hdisj : Disjoint β γ) : γ = univ \ β := by
  have hunion : β ∪ γ = univ := by
    refine eq_univ_of_card (β ∪ γ) ?_
    rw [card_union_of_disjoint hdisj, hE.card_block hβ, hE.card_block hγ, hE.card_ground]
    omega
  ext x
  have hmem := mem_univ x
  rw [← hunion, mem_union] at hmem
  have hnot : x ∈ β → x ∉ γ := fun hx hx' ↦ disjoint_left.mp hdisj hx hx'
  have hnot' : x ∈ γ → x ∉ β := fun hx hx' ↦ disjoint_left.mp hdisj hx' hx
  simp only [mem_sdiff, mem_univ, true_and]
  exact ⟨fun hx ↦ hnot' hx, fun hnx ↦ hmem.resolve_left hnx⟩

/-- **Complement closure**: in any `3`-`(4t, 2t, t - 1)`-design (`2 ≤ t`), the complement
`univ \ β` of every block `β ∈ E` also belongs to `E`. -/
theorem IsTDesign.sdiff_mem_of_mem_hadamardThree {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) {β : Finset V} (hβ : β ∈ E) :
    univ \ β ∈ E := by
  by_contra hnot
  have hall : ∀ γ ∈ E.erase β, #(β ∩ γ) = t := fun γ hγ ↦ by
    have hγE : γ ∈ E := (mem_erase.mp hγ).2
    have hne : β ≠ γ := (mem_erase.mp hγ).1.symm
    rcases hE.card_inter_eq_zero_or_eq_hadamardThree ht hβ hγE hne with h0 | ht'
    · have hdisj : Disjoint β γ := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
      exact absurd (sdiff_eq_of_disjoint_hadamard hE hβ hγE hdisj ▸ hγE) hnot
    · exact ht'
  have hsum_all : ∑ γ ∈ E.erase β, (#(β ∩ γ) : ℤ) = ((8 * t - 3 : ℕ) : ℤ) * (t : ℤ) := by
    have hecard : #(E.erase β) = 8 * t - 3 := by
      rw [card_erase_of_mem hβ, hE.card_blocks_hadamardThree ht]
      omega
    rw [sum_congr rfl fun γ hγ ↦ congrArg (Nat.cast (R := ℤ)) (hall γ hγ), sum_const,
      hecard, nsmul_eq_mul]
  have hsum_m1 : ∑ γ ∈ E.erase β, (#(β ∩ γ) : ℤ) = (2 * (t : ℤ)) * (4 * (t : ℤ) - 2) := by
    have hm1 := hE.isTDesign_one_hadamardThree ht
    have hz := congrArg (Nat.cast (R := ℤ)) (hm1.sum_choose_card_inter_erase hβ)
    simp only [Nat.choose_one_right, Nat.cast_sum] at hz
    rw [hz]
    have hsub1 : ((4 * t - 1 - 1 : ℕ) : ℤ) = 4 * (t : ℤ) - 2 := by omega
    rw [Nat.cast_mul, hsub1]
    push_cast
    ring
  have heq : ((8 * t - 3 : ℕ) : ℤ) * (t : ℤ) = (2 * (t : ℤ)) * (4 * (t : ℤ) - 2) :=
    hsum_all.symm.trans hsum_m1
  have hsub3 : ((8 * t - 3 : ℕ) : ℤ) = 8 * (t : ℤ) - 3 := by omega
  rw [hsub3] at heq
  nlinarith

/-- Complement invariance for blocks of a Hadamard `3`-design (`2 ≤ t`): `univ \ β ∈ E ↔ β ∈ E`. -/
theorem IsTDesign.sdiff_mem_iff_mem_hadamardThree {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) (β : Finset V) :
    univ \ β ∈ E ↔ β ∈ E :=
  ⟨fun h ↦ by
    simpa [sdiff_sdiff_eq_self (subset_univ β)] using hE.sdiff_mem_of_mem_hadamardThree ht h,
    hE.sdiff_mem_of_mem_hadamardThree ht⟩

/-- Complement invariance `βᶜ ∈ E ↔ β ∈ E` for blocks of a Hadamard `3`-design (`2 ≤ t`). -/
theorem IsTDesign.compl_mem_iff_mem_hadamardThree {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) (β : Finset V) :
    βᶜ ∈ E ↔ β ∈ E := by
  rw [compl_eq_univ_sdiff, hE.sdiff_mem_iff_mem_hadamardThree ht]

/-- In a `3`-`(4t, 2t, t - 1)`-design (`2 ≤ t`), two blocks `β₁, β₂ ∈ E` are disjoint iff
`β₂ = univ \ β₁`. -/
theorem IsTDesign.disjoint_iff_eq_sdiff_hadamardThree {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) {β₁ β₂ : Finset V}
    (hβ₁ : β₁ ∈ E) (hβ₂ : β₂ ∈ E) :
    Disjoint β₁ β₂ ↔ β₂ = univ \ β₁ :=
  ⟨fun hdisj ↦ sdiff_eq_of_disjoint_hadamard hE hβ₁ hβ₂ hdisj,
    fun h ↦ h ▸ disjoint_sdiff_self_right⟩

/-- In a `3`-`(4t, 2t, t - 1)`-design (`2 ≤ t`), two blocks `β₁, β₂ ∈ E` satisfy `#(β₁ ∩ β₂) = 0`
iff `β₂ = univ \ β₁`. -/
theorem IsTDesign.card_inter_eq_zero_iff_hadamardThree {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) {β₁ β₂ : Finset V}
    (hβ₁ : β₁ ∈ E) (hβ₂ : β₂ ∈ E) :
    #(β₁ ∩ β₂) = 0 ↔ β₂ = univ \ β₁ := by
  rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
  exact hE.disjoint_iff_eq_sdiff_hadamardThree hβ₁ hβ₂

/-- For any block `β ∈ E` of a `3`-`(4t, 2t, t - 1)`-design (`2 ≤ t`), the unique block in `E`
disjoint from `β` is `univ \ β`. -/
theorem IsTDesign.filter_disjoint_eq_singleton_hadamardThree {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) {β : Finset V} (hβ : β ∈ E) :
    E.filter (Disjoint β ·) = {univ \ β} := by
  ext γ
  simp only [mem_filter, mem_singleton]
  exact ⟨fun ⟨hγ, hdisj⟩ ↦ (hE.disjoint_iff_eq_sdiff_hadamardThree hβ hγ).mp hdisj,
    fun h ↦ h ▸ ⟨hE.sdiff_mem_of_mem_hadamardThree ht hβ, disjoint_sdiff_self_right⟩⟩

/-- **Canonical reconstruction**: for any `3`-`(4t, 2t, t - 1)`-design `E` (`2 ≤ t`) and any
point `p : V`, transporting `(E.derivedDesign p).hadamardExtend` along `Equiv.optionSubtypeNe p`
recovers `E` identically. -/
theorem IsTDesign.map_hadamardExtend_derivedDesign {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) (p : V) :
    ((E.derivedDesign p).hadamardExtend).map
      (Finset.mapEmbedding (Equiv.optionSubtypeNe p).toEmbedding).toEmbedding = E := by
  let e : Option {x : V // x ≠ p} ≃ V := Equiv.optionSubtypeNe p
  have hbranch : ∀ β : Finset V, p ∈ β →
      (β.map e.symm.toEmbedding ∈ (E.derivedDesign p).hadamardExtend ↔ β ∈ E) := by
    intro β hp
    let δ : Finset {x : V // x ≠ p} := (β.erase p).subtype (· ≠ p)
    have heq : β.map e.symm.toEmbedding = insert none (δ.map Function.Embedding.some) := by
      ext y
      rcases y with _ | ⟨x, hx⟩
      · simp [e, hp]
      · simp [e, δ, hx]
    have hback : insert p (δ.map (Function.Embedding.subtype (· ≠ p))) = β := by
      have hmap : δ.map (Function.Embedding.subtype (· ≠ p)) = β.erase p := by
        ext x
        simp only [δ, mem_map, Function.Embedding.subtype_apply, mem_subtype, mem_erase, ne_eq]
        exact ⟨fun ⟨y, ⟨hne, hbx⟩, hyx⟩ ↦ hyx ▸ ⟨hne, hbx⟩,
          fun ⟨hne, hbx⟩ ↦ ⟨⟨x, hne⟩, ⟨hne, hbx⟩, rfl⟩⟩
      rw [hmap, insert_erase hp]
    rw [heq, mem_hadamardExtend_insert_none, mem_derivedDesign_iff, hback]
  have hiff : ∀ β : Finset V,
      β.map e.symm.toEmbedding ∈ (E.derivedDesign p).hadamardExtend ↔ β ∈ E := fun β ↦ by
    by_cases hp : p ∈ β
    · exact hbranch β hp
    · have hp_sdiff : p ∈ univ \ β := by simp [hp]
      have hmap_sdiff :
          (univ \ β).map e.symm.toEmbedding = univ \ β.map e.symm.toEmbedding := by
        ext y; simp
      rw [← sdiff_mem_hadamardExtend, ← hmap_sdiff, hbranch (univ \ β) hp_sdiff,
        hE.sdiff_mem_iff_mem_hadamardThree ht]
  ext β
  simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    have hback : (γ.map e.toEmbedding).map e.symm.toEmbedding = γ := by ext y; simp
    apply (hiff _).mp
    rw [hback]
    exact hγ
  · intro hβ
    refine ⟨β.map e.symm.toEmbedding, (hiff β).mpr hβ, ?_⟩
    ext x
    simp only [mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨y, ⟨z, hzb, hzy⟩, hyx⟩ ↦ (hyx ▸ hzy ▸ e.apply_symm_apply z).symm ▸ hzb,
      fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩

/-- Explicit canonical isomorphism from `(E.derivedDesign p).hadamardExtend` onto `E` with point
bijection `Equiv.optionSubtypeNe p`. -/
def IsTDesign.hadamardExtendDerivedDesignIso {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) (p : V) :
    BlockIncidence.Iso (fun b : (E.derivedDesign p).hadamardExtend ↦ b.val)
      (fun b : E ↦ b.val) :=
  BlockIncidence.Iso.ofPointEquiv (Equiv.optionSubtypeNe p) fun γ ↦ by
    have himg := hE.map_hadamardExtend_derivedDesign ht p
    have hmem : γ ∈ (E.derivedDesign p).hadamardExtend ↔
        γ.map (Equiv.optionSubtypeNe p).toEmbedding ∈
          ((E.derivedDesign p).hadamardExtend).map
            (Finset.mapEmbedding (Equiv.optionSubtypeNe p).toEmbedding).toEmbedding := by
      simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
      exact ⟨fun h ↦ ⟨γ, h, rfl⟩, fun ⟨γ', hγ', heq⟩ ↦
        map_injective (Equiv.optionSubtypeNe p).toEmbedding heq ▸ hγ'⟩
    exact hmem.trans (by rw [himg])

/-- The point bijection of `hadamardExtendDerivedDesignIso` is `Equiv.optionSubtypeNe p`. -/
@[simp, grind =]
lemma IsTDesign.hadamardExtendDerivedDesignIso_pointEquiv {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) (p : V) :
    (hE.hadamardExtendDerivedDesignIso ht p).pointEquiv = Equiv.optionSubtypeNe p :=
  rfl

/-- Every Hadamard `3`-design `E` (`2 ≤ t`) is canonically isomorphic to
`(E.derivedDesign p).hadamardExtend`. -/
theorem IsTDesign.nonempty_iso_hadamardExtend_derivedDesign {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) (p : V) :
    Nonempty (BlockIncidence.Iso (fun b : (E.derivedDesign p).hadamardExtend ↦ b.val)
      (fun b : E ↦ b.val)) :=
  ⟨hE.hadamardExtendDerivedDesignIso ht p⟩

/-- Lifting a derived isomorphism: if `e` is an isomorphism from `E₁.derivedDesign p₁` to
`E₂.derivedDesign p₂`, then `E₁` and `E₂` admit an isomorphism mapping `p₁` to `p₂`. -/
theorem IsTDesign.exists_iso_of_derivedDesign_iso {W : Type*} [Fintype W] [DecidableEq W]
    {t : ℕ} {E₁ : Finset (Finset V)} {E₂ : Finset (Finset W)}
    (hE₁ : E₁.IsTDesign 3 (4 * t) (2 * t) (t - 1))
    (hE₂ : E₂.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t)
    (p₁ : V) (p₂ : W)
    (e : BlockIncidence.Iso (fun b : E₁.derivedDesign p₁ ↦ b.val)
      (fun b : E₂.derivedDesign p₂ ↦ b.val)) :
    ∃ iso : BlockIncidence.Iso (fun b : E₁ ↦ b.val) (fun b : E₂ ↦ b.val),
      iso.pointEquiv p₁ = p₂ := by
  refine ⟨(hE₁.hadamardExtendDerivedDesignIso ht p₁).symm.trans
    (e.hadamardExtend.trans (hE₂.hadamardExtendDerivedDesignIso ht p₂)), ?_⟩
  simp

/-- Two Hadamard `3`-designs (`2 ≤ t`) with isomorphic derived designs at `p₁` and `p₂` are
isomorphic. -/
theorem IsTDesign.nonempty_iso_of_derivedDesign_iso {W : Type*} [Fintype W] [DecidableEq W]
    {t : ℕ} {E₁ : Finset (Finset V)} {E₂ : Finset (Finset W)}
    (hE₁ : E₁.IsTDesign 3 (4 * t) (2 * t) (t - 1))
    (hE₂ : E₂.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t)
    (p₁ : V) (p₂ : W)
    (h : Nonempty (BlockIncidence.Iso (fun b : E₁.derivedDesign p₁ ↦ b.val)
      (fun b : E₂.derivedDesign p₂ ↦ b.val))) :
    Nonempty (BlockIncidence.Iso (fun b : E₁ ↦ b.val) (fun b : E₂ ↦ b.val)) :=
  let ⟨e⟩ := h
  let ⟨iso, _⟩ := hE₁.exists_iso_of_derivedDesign_iso hE₂ ht p₁ p₂ e
  ⟨iso⟩

/-- **Uniqueness of Hadamard `3`-design extension**: if `B` is a symmetric
`(4t - 1, 2t - 1, t - 1)`-BIBD (`2 ≤ t`) and `E` is any `3`-`(4t, 2t, t - 1)`-design whose derived
design at some point `p` is isomorphic to `B`, then `E` is isomorphic to `B.hadamardExtend`. -/
theorem IsTDesign.nonempty_iso_hadamardExtend_of_derivedDesign_iso {W : Type*} [Fintype W]
    [DecidableEq W] {t : ℕ} {B : Finset (Finset V)} {E : Finset (Finset W)}
    (hB : B.IsSymmetricBIBD (4 * t - 1) (2 * t - 1) (t - 1))
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) (p : W)
    (h : Nonempty (BlockIncidence.Iso (fun b : E.derivedDesign p ↦ b.val) (fun b : B ↦ b.val))) :
    Nonempty (BlockIncidence.Iso (fun b : E ↦ b.val) (fun b : B.hadamardExtend ↦ b.val)) := by
  rcases h with ⟨e⟩
  have hE' := hB.isTDesign_hadamardExtend ht
  exact hE.nonempty_iso_of_derivedDesign_iso hE' ht p none
    ⟨e.trans (derivedDesignHadamardExtendNoneIso B).symm⟩

/-- **Derived isomorphism criterion**: for any `3`-`(4t, 2t, t - 1)`-design `E` (`2 ≤ t`) and
points `i, j : V`, the derived designs `E.derivedDesign i` and `E.derivedDesign j` are isomorphic
if and only if some automorphism of `E` maps `i` to `j`. -/
theorem IsTDesign.nonempty_iso_derivedDesign_iff_exists_aut {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) (i j : V) :
    Nonempty (BlockIncidence.Iso (fun b : E.derivedDesign i ↦ b.val)
      (fun b : E.derivedDesign j ↦ b.val)) ↔
      ∃ g : BlockIncidence.Aut (fun b : E ↦ b.val), g.pointEquiv i = j := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨iso, hiso⟩ := hE.exists_iso_of_derivedDesign_iso hE ht i j e
    exact ⟨⟨iso⟩, hiso⟩
  · rintro ⟨g, hg⟩
    exact BlockIncidence.Iso.derivedDesign_iso g.toIso hg

end StructureAndUniqueness

/-! ### 4. Concrete `t = 2` Fano Extension Witnesses and `t = 1` Sharpness -/

section WitnessesAndSharpness

/-- Positive `t = 2` witness: extending the Fano `(7, 3, 1)`-BIBD from `Matrix.hadamardEight`
produces a `3`-`(8, 4, 1)`-design on `Option (Fin 7)`. -/
theorem isTDesign_hadamardExtend_hadamardEight :
    ((Matrix.hadamardDesignFinset (m := 2) Matrix.hadamardEight).hadamardExtend).IsTDesign
      3 8 4 1 :=
  Matrix.isSymmetricBIBD_hadamardEight.isTDesign_hadamardExtend (t := 2) (by decide)

/-- The Hadamard extension of the Fano `(7, 3, 1)`-BIBD has exact block count `14`. -/
theorem card_hadamardExtend_hadamardEight :
    #((Matrix.hadamardDesignFinset (m := 2) Matrix.hadamardEight).hadamardExtend) = 14 :=
  Matrix.isSymmetricBIBD_hadamardEight.card_hadamardExtend (t := 2) (by decide)

/-- Deriving the extended Fano `3`-`(8, 4, 1)`-design at `none` recovers a design isomorphic to
the Fano `(7, 3, 1)`-BIBD. -/
theorem nonempty_iso_derivedDesign_hadamardExtend_hadamardEight_none :
    Nonempty (BlockIncidence.Iso
      (fun b : ((Matrix.hadamardDesignFinset (m := 2) Matrix.hadamardEight).hadamardExtend
        |>.derivedDesign none) ↦ b.val)
      (fun b : Matrix.hadamardDesignFinset (m := 2) Matrix.hadamardEight ↦ b.val)) :=
  nonempty_iso_derivedDesign_hadamardExtend_none _

/-- Concrete `[Nontrivial]` witness of a Hadamard `3`-`(8, 4, 1)`-design with `14` blocks and
`{0, 2}` block intersection dichotomy. -/
theorem exists_nontrivial_hadamardThreeDesign :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (_ : DecidableEq V)
      (E : Finset (Finset V)),
      E.IsTDesign 3 8 4 1 ∧ #E = 14 ∧
        ∀ β₁ ∈ E, ∀ β₂ ∈ E, β₁ ≠ β₂ → #(β₁ ∩ β₂) = 0 ∨ #(β₁ ∩ β₂) = 2 := by
  refine ⟨Option (Fin 7), inferInstance, inferInstance, inferInstance,
    (Matrix.hadamardDesignFinset (m := 2) Matrix.hadamardEight).hadamardExtend,
    isTDesign_hadamardExtend_hadamardEight, card_hadamardExtend_hadamardEight, ?_⟩
  intro β₁ hβ₁ β₂ hβ₂ hne
  exact isTDesign_hadamardExtend_hadamardEight.card_inter_eq_zero_or_eq_hadamardThree
    (by decide) hβ₁ hβ₂ hne

/-- Sharpness at `t = 1`: `(univ : Finset (Fin 3)).powersetCard 1` has `v = 3, k = 1` and fails
`Finset.IsSymmetricBIBD 3 1 0` because `0 < 0` fails. -/
theorem not_isSymmetricBIBD_powersetCard_one_fin_three :
    ¬ ((univ : Finset (Fin 3)).powersetCard 1).IsSymmetricBIBD 3 1 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.isBIBD.pos

/-- Sharpness at `t = 1`: extending `(univ : Finset (Fin 3)).powersetCard 1` yields blocks of size
`2` on `Option (Fin 3)` and is not a `3`-`(4, 2, l)`-design for any `l : ℕ`. -/
theorem not_isTDesign_hadamardExtend_powersetCard_one_fin_three (l : ℕ) :
    ¬ (((univ : Finset (Fin 3)).powersetCard 1).hadamardExtend).IsTDesign 3 4 2 l := by
  intro h
  have hT : #({none, some (0 : Fin 3), some 1} : Finset (Option (Fin 3))) = 3 := by decide
  have hcount := h.card_filter_subset_eq hT
  have hempty : (((univ : Finset (Fin 3)).powersetCard 1).hadamardExtend).filter
      ({none, some (0 : Fin 3), some 1} ⊆ ·) = ∅ := by
    rw [filter_eq_empty_iff]
    intro γ hγ hsub
    have hcard := h.card_block hγ
    have h3 : 3 ≤ #γ := by simpa [hT] using card_le_card hsub
    omega
  rw [hempty, card_empty] at hcount
  have hpos := h.pos
  omega

/-- Negative `[Nontrivial]` non-tautology witness on `Option (Fin 7)`: `∅` is not a
`3`-`(8, 4, 1)`-design. -/
theorem not_isTDesign_empty_option_fin_seven :
    ¬ (∅ : Finset (Finset (Option (Fin 7)))).IsTDesign 3 8 4 1 :=
  not_isTDesign_empty (by decide)

end WitnessesAndSharpness

end Finset
