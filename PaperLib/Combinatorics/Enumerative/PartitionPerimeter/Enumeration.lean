module

public import PaperLib.Combinatorics.Enumerative.PartitionPerimeter.Bijection

/-!
# Young Diagram Perimeter Bijection and Fixed-Perimeter Enumeration

This module lifts the composition--partition perimeter bijection to Young diagrams and proves the
exact finite enumeration formula $2^{k - 1}$ for partitions and Young diagrams of perimeter `k`:

1. **Young diagram perimeter bijection (`Composition.toYoungDiagram`,
   `YoungDiagram.toComposition`, `Composition.youngPerimeterEquiv`)**: Associates to each
   composition `c : Composition k` the Young diagram `YoungDiagram.ofPartition c.toPartition`
   of perimeter `k` and row lengths `c.toPartitionRowLens`, defines the inverse
   `μ.toComposition` via `TauCeti.shapePartition μ`, proves the two-sided inverse identities
   `YoungDiagram.toYoungDiagram_toComposition` and `Composition.toComposition_toYoungDiagram`,
   and constructs the equivalence `Composition.youngPerimeterEquiv`.
2. **Fixed-perimeter finsets and $2^{k - 1}$ enumeration (`Nat.Partition.perimeterFinset`,
   `YoungDiagram.perimeterFinset`)**: Uses the quadratic bound `m ≤ p.perimeter ^ 2` to form the
   finite sets of all partitions (of arbitrary size `m`) and Young diagrams of perimeter `k`,
   proves their exact cardinality `2 ^ (k - 1)` for every `k : ℕ`, and supplies explicit
   witnesses in `Composition.partitionPerimeter_witnesses`.

## Main declarations

- `YoungDiagram.ofPartition_sigma_injective`: injectivity of `ofPartition` on dependent pairs
  `Σ m : ℕ, Nat.Partition m`.
- `Composition.toYoungDiagram`, `Composition.toYoungDiagram_def`,
  `Composition.perimeter_toYoungDiagram`, `Composition.card_toYoungDiagram`,
  `Composition.rowLens_toYoungDiagram`: Young diagram associated with a composition and its
  perimeter, cell count, and row lengths.
- `YoungDiagram.toComposition`, `YoungDiagram.toComposition_def`,
  `YoungDiagram.toYoungDiagram_toComposition`, `Composition.toComposition_toYoungDiagram`,
  `Composition.youngPerimeterEquiv`, `Composition.youngPerimeterEquiv_apply`,
  `Composition.youngPerimeterEquiv_symm_apply`: inverse map from Young diagrams to compositions,
  two-sided round-trip identities, and canonical equivalence.
- `Nat.Partition.perimeterFinset`, `Nat.Partition.perimeterFinset_def`,
  `Nat.Partition.mem_perimeterFinset`, `Nat.Partition.card_perimeterFinset`: finite set of
  integer partitions of perimeter `k` and its cardinality `2 ^ (k - 1)`.
- `YoungDiagram.perimeterFinset`, `YoungDiagram.perimeterFinset_def`,
  `YoungDiagram.mem_perimeterFinset`, `YoungDiagram.card_perimeterFinset`,
  `Composition.partitionPerimeter_witnesses`: finite set of Young diagrams of perimeter `k`,
  its cardinality `2 ^ (k - 1)`, and concrete numerical witnesses.

## References

* Hunter Waldron, *A combinatorial proof of a partition perimeter inequality*, arXiv:2302.00645
  (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### Young Diagram Composition Maps and Bijection -/

namespace YoungDiagram

/-- The map sending a partition of arbitrary size `m` to its Young diagram is injective. -/
theorem ofPartition_sigma_injective :
    Function.Injective (fun p : Σ m : ℕ, Nat.Partition m ↦ ofPartition p.2) := by
  rintro ⟨m₁, p₁⟩ ⟨m₂, p₂⟩ h
  have hm : m₁ = m₂ := by
    have hcard := congrArg YoungDiagram.card h
    simpa [card_ofPartition] using hcard
  subst hm
  congr 1
  exact ofPartition_injective h

end YoungDiagram

namespace Composition

/-- The Young diagram associated with a composition `c : Composition k`. -/
def toYoungDiagram {k : ℕ} (c : Composition k) : YoungDiagram :=
  YoungDiagram.ofPartition c.toPartition

/-- Definitional unfolding of `Composition.toYoungDiagram`. -/
theorem toYoungDiagram_def {k : ℕ} (c : Composition k) :
    c.toYoungDiagram = YoungDiagram.ofPartition c.toPartition := by
  rfl

/-- The Young diagram `c.toYoungDiagram` has perimeter `k`. -/
@[simp]
theorem perimeter_toYoungDiagram {k : ℕ} (c : Composition k) :
    c.toYoungDiagram.perimeter = k := by
  rw [toYoungDiagram_def, ← Nat.Partition.perimeter_def, perimeter_toPartition]

/-- The number of cells of `c.toYoungDiagram` equals `c.toPartitionSize`. -/
@[simp]
theorem card_toYoungDiagram {k : ℕ} (c : Composition k) :
    c.toYoungDiagram.card = c.toPartitionSize := by
  rw [toYoungDiagram_def, YoungDiagram.card_ofPartition]

/-- The row-length list of `c.toYoungDiagram` equals `c.toPartitionRowLens`. -/
@[simp]
theorem rowLens_toYoungDiagram {k : ℕ} (c : Composition k) :
    c.toYoungDiagram.rowLens = c.toPartitionRowLens := by
  rw [toYoungDiagram_def, YoungDiagram.rowLens_ofPartition_eq_sort_parts, toPartition_parts_sort]

private theorem cast_toYoungDiagram {m k : ℕ} (c : Composition m) (h : m = k) :
    (c.cast h).toYoungDiagram = c.toYoungDiagram := by
  subst h
  rfl

end Composition

namespace YoungDiagram

/-- The composition of `μ.perimeter` associated with a Young diagram `μ`. -/
def toComposition (μ : YoungDiagram) : Composition μ.perimeter :=
  (TauCeti.shapePartition μ).toComposition.cast (Nat.Partition.perimeter_shapePartition μ)

/-- Definitional unfolding of `YoungDiagram.toComposition`. -/
theorem toComposition_def (μ : YoungDiagram) :
    μ.toComposition =
      (TauCeti.shapePartition μ).toComposition.cast
        (Nat.Partition.perimeter_shapePartition μ) := by
  rfl

/-- Recovering a Young diagram from its associated composition. -/
@[simp]
theorem toYoungDiagram_toComposition (μ : YoungDiagram) :
    μ.toComposition.toYoungDiagram = μ := by
  have hparts : (TauCeti.shapePartition μ).toComposition.toPartition.parts =
      (TauCeti.shapePartition μ).parts := by
    have h := Nat.Partition.toSigmaPartition_toComposition (TauCeti.shapePartition μ)
    rw [Nat.Partition.sigma_eq_iff_parts_eq, Composition.toSigmaPartition_snd_parts,
      ← Composition.toPartition_parts] at h
    exact h
  have hrow : μ.toComposition.toYoungDiagram.rowLens = μ.rowLens := by
    rw [toComposition_def, Composition.cast_toYoungDiagram, Composition.rowLens_toYoungDiagram,
      ← Composition.toPartition_parts_sort, hparts, TauCeti.shapePartition_parts_sort]
  exact YoungDiagram.rowLen_injective (funext fun i ↦ by
    rw [← YoungDiagram.getD_rowLens, ← YoungDiagram.getD_rowLens, hrow])

end YoungDiagram

namespace Composition

/-- Recovering a composition from its associated Young diagram. -/
@[simp]
theorem toComposition_toYoungDiagram {k : ℕ} (c : Composition k) :
    c.toYoungDiagram.toComposition.cast c.perimeter_toYoungDiagram = c := by
  ext1
  rw [Composition.cast_blocks, YoungDiagram.toComposition_def, Composition.cast_blocks]
  have hof :
      YoungDiagram.ofPartition (⟨c.toYoungDiagram.card, TauCeti.shapePartition c.toYoungDiagram⟩ :
          Σ m : ℕ, Nat.Partition m).2 =
        YoungDiagram.ofPartition (⟨c.toPartitionSize, c.toPartition⟩ :
          Σ m : ℕ, Nat.Partition m).2 := by
    rw [TauCeti.ofPartition_shapePartition, ← toYoungDiagram_def]
  have hsig := YoungDiagram.ofPartition_sigma_injective hof
  have hblocks := Nat.Partition.toComposition_blocks_congr hsig
  have hret := congrArg Composition.blocks c.toComposition_toPartition
  rw [Composition.cast_blocks] at hret
  exact hblocks.trans hret

/-- Canonical equivalence between compositions of `k` and Young diagrams of perimeter `k`. -/
def youngPerimeterEquiv (k : ℕ) : Composition k ≃ { μ : YoungDiagram // μ.perimeter = k } where
  toFun c := ⟨c.toYoungDiagram, c.perimeter_toYoungDiagram⟩
  invFun μ := μ.val.toComposition.cast μ.property
  left_inv c := c.toComposition_toYoungDiagram
  right_inv := by
    rintro ⟨μ, hμ⟩
    ext1
    dsimp only
    rw [cast_toYoungDiagram, YoungDiagram.toYoungDiagram_toComposition]

/-- Evaluation of `Composition.youngPerimeterEquiv` on a composition `c`. -/
@[simp]
theorem youngPerimeterEquiv_apply (k : ℕ) (c : Composition k) :
    youngPerimeterEquiv k c = ⟨c.toYoungDiagram, c.perimeter_toYoungDiagram⟩ := by
  rfl

/-- Evaluation of `(Composition.youngPerimeterEquiv k).symm` on a fixed-perimeter Young
diagram. -/
@[simp]
theorem youngPerimeterEquiv_symm_apply (k : ℕ) (μ : { μ : YoungDiagram // μ.perimeter = k }) :
    (youngPerimeterEquiv k).symm μ = μ.val.toComposition.cast μ.property := by
  rfl

end Composition

/-! ### Finite Enumeration of Fixed-Perimeter Partitions and Young Diagrams -/

namespace Nat.Partition

/-- The finite set of all integer partitions (of any size `m`) having perimeter `k`. -/
def perimeterFinset (k : ℕ) : Finset (Σ m : ℕ, Nat.Partition m) :=
  (Finset.range (k ^ 2 + 1)).sigma fun m ↦
    Finset.univ.filter fun p : m.Partition ↦ p.perimeter = k

/-- Definitional unfolding of `Nat.Partition.perimeterFinset`. -/
theorem perimeterFinset_def (k : ℕ) :
    perimeterFinset k =
      (Finset.range (k ^ 2 + 1)).sigma fun m ↦
        Finset.univ.filter fun p : m.Partition ↦ p.perimeter = k := by
  rfl

/-- Membership characterization for `Nat.Partition.perimeterFinset`. -/
@[simp]
theorem mem_perimeterFinset {k : ℕ} {p : Σ m : ℕ, Nat.Partition m} :
    p ∈ perimeterFinset k ↔ p.2.perimeter = k := by
  rcases p with ⟨m, q⟩
  rw [perimeterFinset_def, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro hq
  have hle := q.le_perimeter_sq
  rw [hq] at hle
  omega

/-- For every `k : ℕ`, there are exactly `2 ^ (k - 1)` partitions of perimeter `k`. -/
theorem card_perimeterFinset (k : ℕ) : (perimeterFinset k).card = 2 ^ (k - 1) := by
  have e : perimeterFinset k ≃ { p : Σ m : ℕ, Nat.Partition m // p.2.perimeter = k } :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p, mem_perimeterFinset.mp hp⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨p, mem_perimeterFinset.mpr hp⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr (e.trans (Composition.perimeterEquiv k).symm),
    composition_card]

end Nat.Partition

namespace YoungDiagram

/-- The finite set of all Young diagrams having perimeter `k`. -/
def perimeterFinset (k : ℕ) : Finset YoungDiagram :=
  (Nat.Partition.perimeterFinset k).map ⟨fun p ↦ ofPartition p.2, ofPartition_sigma_injective⟩

/-- Definitional unfolding of `YoungDiagram.perimeterFinset`. -/
theorem perimeterFinset_def (k : ℕ) :
    perimeterFinset k =
      (Nat.Partition.perimeterFinset k).map
        ⟨fun p ↦ ofPartition p.2, ofPartition_sigma_injective⟩ := by
  rfl

/-- Membership characterization for `YoungDiagram.perimeterFinset`. -/
@[simp]
theorem mem_perimeterFinset {k : ℕ} {μ : YoungDiagram} :
    μ ∈ perimeterFinset k ↔ μ.perimeter = k := by
  rw [perimeterFinset_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨m, p⟩, hp, rfl⟩
    rw [Nat.Partition.mem_perimeterFinset] at hp
    simpa [Nat.Partition.perimeter_def] using hp
  · intro hμ
    refine ⟨⟨μ.card, TauCeti.shapePartition μ⟩, ?_, TauCeti.ofPartition_shapePartition μ⟩
    rw [Nat.Partition.mem_perimeterFinset, Nat.Partition.perimeter_shapePartition]
    exact hμ

/-- For every `k : ℕ`, there are exactly `2 ^ (k - 1)` Young diagrams of perimeter `k`. -/
theorem card_perimeterFinset (k : ℕ) : (perimeterFinset k).card = 2 ^ (k - 1) := by
  rw [perimeterFinset_def, Finset.card_map, Nat.Partition.card_perimeterFinset]

end YoungDiagram

namespace Composition

/-- Non-vacuity witnesses for the perimeter bijection and enumeration: the composition
`(3, 1, 2, 4, 2)` of `12` maps to the partition `(8, 6, 6, 5, 2)` of `27` with perimeter `12`
and rounds back to `(3, 1, 2, 4, 2)`, while `#(Nat.Partition.perimeterFinset 4) = 8` and
`#(YoungDiagram.perimeterFinset 4) = 8`. -/
theorem partitionPerimeter_witnesses :
    (let c : Composition 12 := ⟨[3, 1, 2, 4, 2], by decide, by decide⟩
    c.toPartitionRowLens = [8, 6, 6, 5, 2] ∧
      c.toPartitionSize = 27 ∧
      c.toPartition.perimeter = 12 ∧
      c.toPartition.toComposition.blocks = [3, 1, 2, 4, 2] ∧
      c.toYoungDiagram.perimeter = 12 ∧
      c.toYoungDiagram.card = 27) ∧
    (Nat.Partition.perimeterFinset 4).card = 8 ∧
    (YoungDiagram.perimeterFinset 4).card = 8 ∧
    (Nat.Partition.perimeterFinset 0).card = 1 := by
  let c : Composition 12 := ⟨[3, 1, 2, 4, 2], by decide, by decide⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [toPartitionRowLens_def]
    decide
  · rw [toPartitionSize_def, toPartitionRowLens_def]
    decide
  · exact perimeter_toPartition c
  · have h := congrArg Composition.blocks (toComposition_toPartition c)
    rw [Composition.cast_blocks] at h
    exact h
  · exact perimeter_toYoungDiagram c
  · rw [card_toYoungDiagram, toPartitionSize_def, toPartitionRowLens_def]
    decide
  · rw [Nat.Partition.card_perimeterFinset]
    norm_num
  · rw [YoungDiagram.card_perimeterFinset]
    norm_num
  · rw [Nat.Partition.card_perimeterFinset]
    norm_num

end Composition
