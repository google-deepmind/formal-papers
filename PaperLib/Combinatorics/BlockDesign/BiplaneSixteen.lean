module

public import PaperLib.Combinatorics.BlockDesign.TDesign

/-!
# Explicit Symmetric `2-(16, 6, 2)` Biplane Design on `Fin 4 × Fin 4`

Explicit construction of the symmetric `2-(16, 6, 2)` biplane (Kummer's `4 × 4` grid biplane) on
`Fin 4 × Fin 4`, where each point `p = (i, j)` defines the `6`-element block
`Finset.biplaneSixteenBlock p` consisting of all points in row `i` or column `j` distinct from `p`.
We prove under standard Lean axioms that the `16` resulting blocks form a symmetric
`(16, 6, 2)`-BIBD (`Finset.isSymmetricBIBD_biplaneSixteenBlocks`), transport the construction to
arbitrary `16`-element subsets `S : Finset α` (`Finset.exists_biplaneSixteen_subsets`), and
establish the complete `6`-subset pair count `Nat.choose 14 4 = 1001` on `16`-element sets
(`Finset.card_powersetCard_six_filter_pair`).

## Main declarations

- `Finset.biplaneSixteenBlock`, `Finset.biplaneSixteenBlock_def`,
  `Finset.mem_biplaneSixteenBlock_iff`, `Finset.mem_biplaneSixteenBlock_comm`,
  `Finset.card_biplaneSixteenBlock`, `Finset.card_inter_biplaneSixteenBlock`,
  `Finset.biplaneSixteenBlock_injective`: `6`-element grid blocks on `Fin 4 × Fin 4`, pairwise
  intersection count `2`, and injectivity.
- `Finset.biplaneSixteenBlocks`, `Finset.biplaneSixteenBlocks_def`,
  `Finset.mem_biplaneSixteenBlocks_iff`, `Finset.card_biplaneSixteenBlocks`,
  `Finset.card_filter_pair_biplaneSixteenBlocks`, `Finset.isSymmetricBIBD_biplaneSixteenBlocks`:
  the `16`-block family on `Fin 4 × Fin 4` as a symmetric `(16, 6, 2)`-BIBD.
- `Finset.exists_biplaneSixteen_subsets`, `Finset.card_powersetCard_six_filter_pair`: transport of
  the `2-(16, 6, 2)` biplane to any `16`-element subset `S : Finset α` and complete `6`-subset pair
  count `1001`.

## References

* Joshua Brakensiek, Venkatesan Guruswami, *Redundancy Is All You Need (for CSP
  Sparsification)*, arXiv:2411.03451 (2026) (source licensed under CC0 1.0).
-/

namespace Finset

section GridBiplaneSixteen

/-- For a point `p = (i, j) : Fin 4 × Fin 4`, the `6`-element biplane block consisting of all
points in row `i` or column `j` other than `p` itself. -/
@[expose]
public def biplaneSixteenBlock (p : Fin 4 × Fin 4) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun q ↦ (q.1 = p.1 ∧ q.2 ≠ p.2) ∨ (q.1 ≠ p.1 ∧ q.2 = p.2)

/-- Definitional unfolding of `Finset.biplaneSixteenBlock`. -/
public lemma biplaneSixteenBlock_def (p : Fin 4 × Fin 4) :
    biplaneSixteenBlock p =
      Finset.univ.filter fun q ↦ (q.1 = p.1 ∧ q.2 ≠ p.2) ∨ (q.1 ≠ p.1 ∧ q.2 = p.2) :=
  rfl

/-- Membership characterization for `Finset.biplaneSixteenBlock`. -/
@[simp, grind =]
public lemma mem_biplaneSixteenBlock_iff {p q : Fin 4 × Fin 4} :
    q ∈ biplaneSixteenBlock p ↔ (q.1 = p.1 ∧ q.2 ≠ p.2) ∨ (q.1 ≠ p.1 ∧ q.2 = p.2) := by
  simp [biplaneSixteenBlock_def]

/-- Symmetry of point-block incidence for `Finset.biplaneSixteenBlock`: `q ∈ biplaneSixteenBlock p`
iff `p ∈ biplaneSixteenBlock q`. -/
public lemma mem_biplaneSixteenBlock_comm (p q : Fin 4 × Fin 4) :
    q ∈ biplaneSixteenBlock p ↔ p ∈ biplaneSixteenBlock q := by
  simp only [mem_biplaneSixteenBlock_iff]
  tauto

/-- Every block `Finset.biplaneSixteenBlock p` on `Fin 4 × Fin 4` has cardinality `6`. -/
public lemma card_biplaneSixteenBlock (p : Fin 4 × Fin 4) : #(biplaneSixteenBlock p) = 6 := by
  revert p
  decide

/-- Any two distinct blocks `Finset.biplaneSixteenBlock p₁` and `Finset.biplaneSixteenBlock p₂`
intersect in `2` points. -/
public lemma card_inter_biplaneSixteenBlock {p₁ p₂ : Fin 4 × Fin 4} (hp : p₁ ≠ p₂) :
    #(biplaneSixteenBlock p₁ ∩ biplaneSixteenBlock p₂) = 2 := by
  revert p₁ p₂ hp
  decide

/-- The block map `p ↦ Finset.biplaneSixteenBlock p` on `Fin 4 × Fin 4` is injective. -/
public theorem biplaneSixteenBlock_injective : Function.Injective biplaneSixteenBlock := by
  intro p₁ p₂ h
  by_contra hp
  have hinter := card_inter_biplaneSixteenBlock hp
  rw [h, inter_self, card_biplaneSixteenBlock] at hinter
  exact absurd hinter (by decide)

/-- The `16`-block family of the explicit symmetric `2-(16, 6, 2)` biplane on `Fin 4 × Fin 4`. -/
@[expose]
public def biplaneSixteenBlocks : Finset (Finset (Fin 4 × Fin 4)) :=
  Finset.univ.image biplaneSixteenBlock

/-- Definitional unfolding of `Finset.biplaneSixteenBlocks`. -/
public lemma biplaneSixteenBlocks_def :
    biplaneSixteenBlocks = Finset.univ.image biplaneSixteenBlock :=
  rfl

/-- Membership characterization for `Finset.biplaneSixteenBlocks`. -/
@[grind =]
public lemma mem_biplaneSixteenBlocks_iff {B : Finset (Fin 4 × Fin 4)} :
    B ∈ biplaneSixteenBlocks ↔ ∃ p : Fin 4 × Fin 4, biplaneSixteenBlock p = B := by
  simp [biplaneSixteenBlocks_def]

/-- The block family `Finset.biplaneSixteenBlocks` has cardinality `16`. -/
public theorem card_biplaneSixteenBlocks : #biplaneSixteenBlocks = 16 := by
  rw [biplaneSixteenBlocks_def, card_image_of_injective _ biplaneSixteenBlock_injective]
  decide

/-- Every pair of distinct points `p₁ ≠ p₂` in `Fin 4 × Fin 4` lies in `2` blocks of
`Finset.biplaneSixteenBlocks`. -/
public theorem card_filter_pair_biplaneSixteenBlocks {p₁ p₂ : Fin 4 × Fin 4} (hp : p₁ ≠ p₂) :
    #(biplaneSixteenBlocks.filter ({p₁, p₂} ⊆ ·)) = 2 := by
  rw [← card_inter_biplaneSixteenBlock hp]
  refine (Finset.card_bij (fun q _ ↦ biplaneSixteenBlock q) ?_ ?_ ?_).symm
  · intro q hq
    rw [mem_inter, mem_biplaneSixteenBlock_comm p₁ q, mem_biplaneSixteenBlock_comm p₂ q] at hq
    refine mem_filter.mpr ⟨mem_biplaneSixteenBlocks_iff.mpr ⟨q, rfl⟩, ?_⟩
    simp [insert_subset_iff, singleton_subset_iff, hq.1, hq.2]
  · intro q₁ _ q₂ _ h
    exact biplaneSixteenBlock_injective h
  · intro B hB
    rw [mem_filter, mem_biplaneSixteenBlocks_iff] at hB
    rcases hB with ⟨⟨q, rfl⟩, hsub⟩
    rw [insert_subset_iff, singleton_subset_iff, ← mem_biplaneSixteenBlock_comm p₁ q,
      ← mem_biplaneSixteenBlock_comm p₂ q] at hsub
    exact ⟨q, mem_inter.mpr hsub, rfl⟩

/-- `Finset.biplaneSixteenBlocks` is a symmetric `(16, 6, 2)`-BIBD on `Fin 4 × Fin 4`. -/
public theorem isSymmetricBIBD_biplaneSixteenBlocks :
    biplaneSixteenBlocks.IsSymmetricBIBD 16 6 2 := by
  rw [isSymmetricBIBD_iff, isBIBD_iff]
  refine ⟨⟨?_, by decide, fun B hB ↦ ?_, fun T hT ↦ ?_⟩, card_biplaneSixteenBlocks⟩
  · simp
  · rcases mem_biplaneSixteenBlocks_iff.mp hB with ⟨p, rfl⟩
    exact card_biplaneSixteenBlock p
  · obtain ⟨p₁, p₂, hp, rfl⟩ := card_eq_two.mp hT
    exact card_filter_pair_biplaneSixteenBlocks hp

end GridBiplaneSixteen

section SubsetTransportAndPairCount

/-- Transport of the symmetric `2-(16, 6, 2)` biplane to any `16`-element finite subset
`S : Finset α`: there exists a `16`-element family `B` of `6`-element subsets of `S` such that
every pair of distinct elements of `S` lies in `2` blocks of `B`. -/
public theorem exists_biplaneSixteen_subsets {α : Type*} [DecidableEq α] (S : Finset α)
    (hS : #S = 16) :
    ∃ B : Finset (Finset α), #B = 16 ∧ (∀ T ∈ B, T ⊆ S ∧ #T = 6) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → #(B.filter (fun T ↦ x ∈ T ∧ y ∈ T)) = 2 := by
  have hcard : Fintype.card (Fin 4 × Fin 4) = Fintype.card S := by
    simp [hS]
  let e : Fin 4 × Fin 4 ≃ S := Fintype.equivOfCardEq hcard
  let f : Fin 4 × Fin 4 ↪ α := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  refine ⟨biplaneSixteenBlocks.map (Finset.mapEmbedding f).toEmbedding, ?_, ?_, ?_⟩
  · rw [card_map, card_biplaneSixteenBlocks]
  · intro T hT
    rcases mem_map.mp hT with ⟨b, hb, rfl⟩
    rcases mem_biplaneSixteenBlocks_iff.mp hb with ⟨p, rfl⟩
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · rcases mem_map.mp hz with ⟨q, _, rfl⟩
      exact (e q).property
    · rw [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map, card_biplaneSixteenBlock]
  · intro x hx y hy hxy
    let p₁ : Fin 4 × Fin 4 := e.symm ⟨x, hx⟩
    let p₂ : Fin 4 × Fin 4 := e.symm ⟨y, hy⟩
    have hp₁ : f p₁ = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    have hp₂ : f p₂ = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    have hp : p₁ ≠ p₂ := by
      intro h
      exact hxy (by rw [← hp₁, ← hp₂, h])
    rw [← card_filter_pair_biplaneSixteenBlocks hp]
    refine (Finset.card_bij (fun b _ ↦ b.map f) ?_ ?_ ?_).symm
    · intro b hb
      rw [mem_filter, insert_subset_iff, singleton_subset_iff] at hb
      refine mem_filter.mpr ⟨mem_map_of_mem _ hb.1, ?_⟩
      rw [← hp₁, ← hp₂, mem_map', mem_map']
      exact hb.2
    · intro b₁ _ b₂ _ h
      exact map_injective f h
    · intro T hT
      rw [mem_filter, mem_map] at hT
      rcases hT with ⟨⟨b, hb, rfl⟩, hxT, hyT⟩
      refine ⟨b, mem_filter.mpr ⟨hb, ?_⟩, rfl⟩
      rw [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, ← hp₁, mem_map'] at hxT
      rw [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, ← hp₂, mem_map'] at hyT
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨hxT, hyT⟩

/-- In any `16`-element finite set `S`, every pair of distinct elements `x ≠ y` lies in
`Nat.choose 14 4 = 1001` subsets of `S` of cardinality `6`. -/
public theorem card_powersetCard_six_filter_pair {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : #S = 16) {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    #((S.powersetCard 6).filter (fun T ↦ x ∈ T ∧ y ∈ T)) = 1001 := by
  have hsub : ({x, y} : Finset α) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
  have hcard2 : #({x, y} : Finset α) = 2 := card_pair hxy
  have hfilter : (S.powersetCard 6).filter (fun T ↦ x ∈ T ∧ y ∈ T) =
      (S.powersetCard 6).filter ({x, y} ⊆ ·) := by
    ext T
    simp only [mem_filter, insert_subset_iff, singleton_subset_iff]
  rw [hfilter, card_filter_powersetCard_subset {x, y} S 6 hsub (hcard2 ▸ (by decide : 2 ≤ 6)),
    hS, hcard2]
  decide

end SubsetTransportAndPairCount

end Finset
