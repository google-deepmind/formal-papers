module

public import PaperLib.Combinatorics.BoardTiling.AztecDiamond.RowPyramid
public import Mathlib.Data.Fintype.Sigma

/-!
# Aztec Diamond Pyramids, Simplex Coordinates, and Row Decompositions

This module develops the structural foundation of finite **Aztec diamond pyramids** `AD_k`,
including layer-by-row and three-dimensional simplex stone coordinates, explicit height-preserving
coordinate bijections, intra-row and inter-row downward stability, equivalence with simplex-stable
stone subsets, and row-by-row decomposition and reconstruction via
`Combinatorics.RowPyramidPartition`.

## Main declarations

* `Combinatorics.AztecRowIndex`, `Combinatorics.AztecEvenStone`, `Combinatorics.AztecOddStone`,
  `Combinatorics.SimplexEvenStone`, `Combinatorics.SimplexOddStone`,
  `Combinatorics.heightOfSimplex`, `Combinatorics.aztecEvenSimplexEquiv`, and
  `Combinatorics.aztecOddSimplexEquiv`: layer-by-row and simplex stone coordinates of `AD_k` with
  height-preserving bijections.
* `Combinatorics.AztecPyramidPartition`, `Combinatorics.AztecPyramidPartition.empty`,
  `Combinatorics.AztecPyramidPartition.IsSimplexStable`,
  `Combinatorics.AztecPyramidPartition.ofSimplex`, and
  `Combinatorics.AztecPyramidPartition.simplexEquiv`: downward-stable partitions of `AD_k` and
  equivalence with simplex-stable stone pairs.
* `Combinatorics.AztecPyramidPartition.rowRestriction`,
  `Combinatorics.AztecPyramidPartition.ext_rowRestriction`,
  `Combinatorics.AztecPyramidPartition.IsInterRowStable`,
  `Combinatorics.AztecPyramidPartition.ofRowPartitions`, and
  `Combinatorics.AztecPyramidPartition.rowPartitionsEquiv`: restriction to individual row pyramids
  and equivalence with inter-row-stable families of `RowPyramidPartition`s.

## References

* Grace Zhang, *Stable Cluster Variables*, arXiv:1810.03699 (2018) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics

/-- Row index in the layer-by-row decomposition of `AD_k`: height `h : Fin k` from the top (`0` =
top layer with `1` row of length `k`) and row index `j : Fin (h.val + 1)` within layer `h`. -/
abbrev AztecRowIndex (k : ℕ) : Type :=
  Σ h : Fin k, Fin (h.val + 1)

/-- Even-layer stones of `AD_k`, indexed by `r : AztecRowIndex k` and `i : Fin (k - r.1.val)`. -/
abbrev AztecEvenStone (k : ℕ) : Type :=
  Σ r : AztecRowIndex k, Fin (k - r.1.val)

/-- Odd-layer stones of `AD_k`, indexed by `h : Fin (k - 1)`, `j : Fin (h.val + 1)`, and
`i : Fin (k - 1 - h.val)`. -/
abbrev AztecOddStone (k : ℕ) : Type :=
  Σ h : Fin (k - 1), Σ _ : Fin (h.val + 1), Fin (k - 1 - h.val)

/-- Even-layer stones in simplex coordinates `(i, j, q)` with `i + j + q + 1 ≤ k`. -/
@[ext]
structure SimplexEvenStone (k : ℕ) : Type where
  /-- Simplex coordinate triple `(i, j, q)`. -/
  val : ℕ × ℕ × ℕ
  /-- Simplex upper bound `i + j + q + 1 ≤ k`. -/
  property : val.1 + val.2.1 + val.2.2 + 1 ≤ k
  deriving DecidableEq

/-- Odd-layer stones in simplex coordinates `(i, j, q)` with `i + j + q + 2 ≤ k`. -/
@[ext]
structure SimplexOddStone (k : ℕ) : Type where
  /-- Simplex coordinate triple `(i, j, q)`. -/
  val : ℕ × ℕ × ℕ
  /-- Simplex upper bound `i + j + q + 2 ≤ k`. -/
  property : val.1 + val.2.1 + val.2.2 + 2 ≤ k
  deriving DecidableEq

/-- Height of a simplex triple `(i, j, q)` from the top layer of `AD_k`, equal to `j + q`. -/
def heightOfSimplex (t : ℕ × ℕ × ℕ) : ℕ :=
  t.2.1 + t.2.2

theorem heightOfSimplex_def (t : ℕ × ℕ × ℕ) : heightOfSimplex t = t.2.1 + t.2.2 := by rfl

@[simp, grind =]
theorem heightOfSimplex_mk (i j q : ℕ) : heightOfSimplex (i, j, q) = j + q := by rfl

private lemma aztecEvenStone_ext {k : ℕ} {s₁ s₂ : AztecEvenStone k}
    (hh : s₁.1.1.val = s₂.1.1.val) (hj : s₁.1.2.val = s₂.1.2.val) (hi : s₁.2.val = s₂.2.val) :
    s₁ = s₂ := by
  rcases s₁ with ⟨⟨⟨h₁, hh₁⟩, ⟨j₁, hj₁⟩⟩, ⟨i₁, hi₁⟩⟩
  rcases s₂ with ⟨⟨⟨h₂, hh₂⟩, ⟨j₂, hj₂⟩⟩, ⟨i₂, hi₂⟩⟩
  dsimp only at hh hj hi
  subst hh hj hi
  rfl

private lemma aztecOddStone_ext {k : ℕ} {s₁ s₂ : AztecOddStone k}
    (hh : s₁.1.val = s₂.1.val) (hj : s₁.2.1.val = s₂.2.1.val) (hi : s₁.2.2.val = s₂.2.2.val) :
    s₁ = s₂ := by
  rcases s₁ with ⟨⟨h₁, hh₁⟩, ⟨j₁, hj₁⟩, ⟨i₁, hi₁⟩⟩
  rcases s₂ with ⟨⟨h₂, hh₂⟩, ⟨j₂, hj₂⟩, ⟨i₂, hi₂⟩⟩
  dsimp only at hh hj hi
  subst hh hj hi
  rfl

/-- Explicit bijection between `AztecEvenStone k` and `SimplexEvenStone k`:
`(⟨h, j⟩, i) ↦ (i, j, h - j)` with inverse `(i, j, q) ↦ (⟨j + q, j⟩, i)`. -/
def aztecEvenSimplexEquiv (k : ℕ) : AztecEvenStone k ≃ SimplexEvenStone k where
  toFun s := ⟨(s.2.val, s.1.2.val, s.1.1.val - s.1.2.val), by
    dsimp only
    have h1 := s.1.1.isLt; have h2 := s.1.2.isLt; have h3 := s.2.isLt
    omega⟩
  invFun t :=
    ⟨⟨⟨t.val.2.1 + t.val.2.2, by have := t.property; omega⟩,
      ⟨t.val.2.1, by dsimp only; have := t.property; omega⟩⟩,
     ⟨t.val.1, by dsimp only; have := t.property; omega⟩⟩
  left_inv s := by exact aztecEvenStone_ext (by have := s.1.2.isLt; dsimp only; omega) rfl rfl
  right_inv := fun ⟨⟨i, j, q⟩, ht⟩ ↦
    SimplexEvenStone.ext (Prod.ext rfl (Prod.ext rfl (by dsimp only; omega)))

/-- Finite enumeration of `SimplexEvenStone k` via `aztecEvenSimplexEquiv k`. -/
instance instFintypeSimplexEvenStone (k : ℕ) : Fintype (SimplexEvenStone k) :=
  Fintype.ofEquiv _ (aztecEvenSimplexEquiv k)

@[simp, grind =]
theorem aztecEvenSimplexEquiv_apply (k : ℕ) (s : AztecEvenStone k) :
    (aztecEvenSimplexEquiv k s).val = (s.2.val, s.1.2.val, s.1.1.val - s.1.2.val) := by rfl

@[simp, grind =]
theorem aztecEvenSimplexEquiv_symm_apply_height (k : ℕ) (t : SimplexEvenStone k) :
    ((aztecEvenSimplexEquiv k).symm t).1.1.val = t.val.2.1 + t.val.2.2 := by rfl

@[simp, grind =]
theorem aztecEvenSimplexEquiv_symm_apply_row (k : ℕ) (t : SimplexEvenStone k) :
    ((aztecEvenSimplexEquiv k).symm t).1.2.val = t.val.2.1 := by rfl

@[simp, grind =]
theorem aztecEvenSimplexEquiv_symm_apply_pos (k : ℕ) (t : SimplexEvenStone k) :
    ((aztecEvenSimplexEquiv k).symm t).2.val = t.val.1 := by rfl

/-- Under `aztecEvenSimplexEquiv`, `heightOfSimplex` recovers the layer height `s.1.1.val` of an
even-layer stone `s : AztecEvenStone k`. -/
@[grind =]
theorem heightOfSimplex_aztecEvenSimplexEquiv (k : ℕ) (s : AztecEvenStone k) :
    heightOfSimplex (aztecEvenSimplexEquiv k s).val = s.1.1.val := by
  have hj := s.1.2.isLt
  simp only [heightOfSimplex_def, aztecEvenSimplexEquiv_apply]
  omega

/-- Explicit bijection between `AztecOddStone k` and `SimplexOddStone k`:
`(h, j, i) ↦ (i, j, h - j)` with inverse `(i, j, q) ↦ (j + q, j, i)`. -/
def aztecOddSimplexEquiv (k : ℕ) : AztecOddStone k ≃ SimplexOddStone k where
  toFun s := ⟨(s.2.2.val, s.2.1.val, s.1.val - s.2.1.val), by
    dsimp only
    have h1 := s.1.isLt; have h2 := s.2.1.isLt; have h3 := s.2.2.isLt
    omega⟩
  invFun t :=
    ⟨⟨t.val.2.1 + t.val.2.2, by have := t.property; omega⟩,
     ⟨t.val.2.1, by dsimp only; have := t.property; omega⟩,
     ⟨t.val.1, by dsimp only; have := t.property; omega⟩⟩
  left_inv s := by exact aztecOddStone_ext (by have := s.2.1.isLt; dsimp only; omega) rfl rfl
  right_inv := fun ⟨⟨i, j, q⟩, ht⟩ ↦
    SimplexOddStone.ext (Prod.ext rfl (Prod.ext rfl (by dsimp only; omega)))

/-- Finite enumeration of `SimplexOddStone k` via `aztecOddSimplexEquiv k`. -/
instance instFintypeSimplexOddStone (k : ℕ) : Fintype (SimplexOddStone k) :=
  Fintype.ofEquiv _ (aztecOddSimplexEquiv k)

@[simp, grind =]
theorem aztecOddSimplexEquiv_apply (k : ℕ) (s : AztecOddStone k) :
    (aztecOddSimplexEquiv k s).val = (s.2.2.val, s.2.1.val, s.1.val - s.2.1.val) := by rfl

@[simp, grind =]
theorem aztecOddSimplexEquiv_symm_apply_height (k : ℕ) (t : SimplexOddStone k) :
    ((aztecOddSimplexEquiv k).symm t).1.val = t.val.2.1 + t.val.2.2 := by rfl

@[simp, grind =]
theorem aztecOddSimplexEquiv_symm_apply_row (k : ℕ) (t : SimplexOddStone k) :
    ((aztecOddSimplexEquiv k).symm t).2.1.val = t.val.2.1 := by rfl

@[simp, grind =]
theorem aztecOddSimplexEquiv_symm_apply_pos (k : ℕ) (t : SimplexOddStone k) :
    ((aztecOddSimplexEquiv k).symm t).2.2.val = t.val.1 := by rfl

/-- Under `aztecOddSimplexEquiv`, `heightOfSimplex` recovers the layer height `s.1.val` of an
odd-layer stone `s : AztecOddStone k`. -/
@[grind =]
theorem heightOfSimplex_aztecOddSimplexEquiv (k : ℕ) (s : AztecOddStone k) :
    heightOfSimplex (aztecOddSimplexEquiv k s).val = s.1.val := by
  have hj := s.2.1.isLt
  simp only [heightOfSimplex_def, aztecOddSimplexEquiv_apply]
  omega

/-- A stable pyramid partition of the order-`k` **Aztec diamond pyramid** `AD_k`, closed upward
under intra-row support and inter-row support. -/
@[ext]
structure AztecPyramidPartition (k : ℕ) where
  /-- Removed even-layer stones (`white` in 2-color; `white` or `yellow` in 4-color). -/
  evenRemoved : Finset (AztecEvenStone k)
  /-- Removed odd-layer stones (`black` in 2-color; `black` or `blue` in 4-color). -/
  oddRemoved : Finset (AztecOddStone k)
  /-- Intra-row downward stability: `(h, j, i) ∈ oddRemoved` forces `(⟨h, j⟩, i)` and
  `(⟨h, j⟩, i + 1)` in `evenRemoved`. -/
  is_intra_stable : ∀ (h : Fin (k - 1)) (j : Fin (h.val + 1)) (i : Fin (k - 1 - h.val)),
    (⟨h, j, i⟩ : AztecOddStone k) ∈ oddRemoved →
    (⟨⟨⟨h.val, by have := h.isLt; omega⟩, j⟩,
      ⟨i.val, by dsimp only; have := h.isLt; have := i.isLt; omega⟩⟩ :
      AztecEvenStone k) ∈ evenRemoved ∧
    (⟨⟨⟨h.val, by have := h.isLt; omega⟩, j⟩,
      ⟨i.val + 1, by dsimp only; have := h.isLt; have := i.isLt; omega⟩⟩ :
      AztecEvenStone k) ∈ evenRemoved
  /-- Inter-row downward stability: `(⟨h + 1, j⟩, i) ∈ evenRemoved` forces `(h, j - 1, i)` (when
  `1 ≤ j`) and `(h, j, i)` (when `j ≤ h`) in `oddRemoved`. -/
  is_inter_stable : ∀ (h : Fin (k - 1)) (j : Fin (h.val + 2)) (i : Fin (k - (h.val + 1))),
    (⟨⟨⟨h.val + 1, by have := h.isLt; omega⟩, ⟨j.val, by dsimp only; have := j.isLt; omega⟩⟩,
      ⟨i.val, by dsimp only; have := i.isLt; omega⟩⟩ : AztecEvenStone k) ∈ evenRemoved →
    (1 ≤ j.val →
      (⟨h, ⟨j.val - 1, by have := j.isLt; omega⟩, ⟨i.val, by have := i.isLt; omega⟩⟩ :
        AztecOddStone k) ∈ oddRemoved) ∧
    (∀ hj : j.val ≤ h.val,
      (⟨h, ⟨j.val, by omega⟩, ⟨i.val, by have := i.isLt; omega⟩⟩ : AztecOddStone k) ∈ oddRemoved)
  deriving DecidableEq

namespace AztecPyramidPartition

/-- Equivalence between `AztecPyramidPartition k` and the subtype of stable `(even, odd)` stone
subsets, equipping `AztecPyramidPartition k` with a computable `Fintype` instance. -/
def subtypeEquiv (k : ℕ) :
    AztecPyramidPartition k ≃
      { p : Finset (AztecEvenStone k) × Finset (AztecOddStone k) //
        (∀ (h : Fin (k - 1)) (j : Fin (h.val + 1)) (i : Fin (k - 1 - h.val)),
          (⟨h, j, i⟩ : AztecOddStone k) ∈ p.2 →
          (⟨⟨⟨h.val, by have := h.isLt; omega⟩, j⟩,
            ⟨i.val, by dsimp only; have := h.isLt; have := i.isLt; omega⟩⟩ :
            AztecEvenStone k) ∈ p.1 ∧
          (⟨⟨⟨h.val, by have := h.isLt; omega⟩, j⟩,
            ⟨i.val + 1, by dsimp only; have := h.isLt; have := i.isLt; omega⟩⟩ :
            AztecEvenStone k) ∈ p.1) ∧
        (∀ (h : Fin (k - 1)) (j : Fin (h.val + 2)) (i : Fin (k - (h.val + 1))),
          (⟨⟨⟨h.val + 1, by have := h.isLt; omega⟩,
            ⟨j.val, by dsimp only; have := j.isLt; omega⟩⟩,
            ⟨i.val, by dsimp only; have := i.isLt; omega⟩⟩ : AztecEvenStone k) ∈ p.1 →
          (1 ≤ j.val →
            (⟨h, ⟨j.val - 1, by have := j.isLt; omega⟩, ⟨i.val, by have := i.isLt; omega⟩⟩ :
              AztecOddStone k) ∈ p.2) ∧
          (∀ hj : j.val ≤ h.val,
            (⟨h, ⟨j.val, by omega⟩, ⟨i.val, by have := i.isLt; omega⟩⟩ :
              AztecOddStone k) ∈ p.2)) } where
  toFun P := ⟨(P.evenRemoved, P.oddRemoved), P.is_intra_stable, P.is_inter_stable⟩
  invFun p := ⟨p.val.1, p.val.2, p.property.1, p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration of stable partitions of `AD_k`. -/
instance instFintype (k : ℕ) : Fintype (AztecPyramidPartition k) :=
  let d1 (p : Finset (AztecEvenStone k) × Finset (AztecOddStone k)) :=
    @Fintype.decidableForallFintype (Fin (k - 1)) _ (fun h ↦
      @Fintype.decidableForallFintype (Fin (h.val + 1)) _ (fun _ ↦
        @Fintype.decidableForallFintype (Fin (k - 1 - h.val)) _ (fun _ ↦ inferInstance)
          inferInstance) inferInstance) inferInstance
  let d2 (p : Finset (AztecEvenStone k) × Finset (AztecOddStone k)) :=
    @Fintype.decidableForallFintype (Fin (k - 1)) _ (fun h ↦
      @Fintype.decidableForallFintype (Fin (h.val + 2)) _ (fun j ↦
        @Fintype.decidableForallFintype (Fin (k - (h.val + 1))) _ (fun i ↦
          decidable_of_iff
            ((⟨⟨⟨h.val + 1, by have := h.isLt; omega⟩,
                ⟨j.val, by dsimp only; have := j.isLt; omega⟩⟩,
                ⟨i.val, by dsimp only; have := i.isLt; omega⟩⟩ : AztecEvenStone k) ∈ p.1 →
              (1 ≤ j.val →
                (⟨h, ⟨j.val - 1, by have := j.isLt; omega⟩, ⟨i.val, by have := i.isLt; omega⟩⟩ :
                  AztecOddStone k) ∈ p.2) ∧
              if hj : j.val ≤ h.val then
                (⟨h, ⟨j.val, by omega⟩, ⟨i.val, by have := i.isLt; omega⟩⟩ :
                  AztecOddStone k) ∈ p.2
              else True)
            ⟨fun hfn hmem ↦ ⟨(hfn hmem).1, fun hj ↦ by
                have h2 := (hfn hmem).2; simpa only [hj, ↓reduceDIte] using h2⟩,
             fun hfn hmem ↦ ⟨(hfn hmem).1, by
                split_ifs with hj
                exact (hfn hmem).2 hj⟩⟩)
          inferInstance) inferInstance) inferInstance
  @Fintype.ofEquiv _ _
    (@Subtype.fintype _ _ (fun p ↦ @instDecidableAnd _ _ (d1 p) (d2 p)) inferInstance)
    (subtypeEquiv k).symm

/-- The trivial (unaltered) partition of `AD_k` with no stones removed. -/
def empty (k : ℕ) : AztecPyramidPartition k where
  evenRemoved := ∅
  oddRemoved := ∅
  is_intra_stable _ _ _ hi := False.elim (Finset.notMem_empty _ hi)
  is_inter_stable _ _ _ hi := False.elim (Finset.notMem_empty _ hi)

theorem empty_def (k : ℕ) :
    empty k = ⟨∅, ∅, fun _ _ _ hi ↦ False.elim (Finset.notMem_empty _ hi),
      fun _ _ _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩ := by rfl

@[simp, grind =]
theorem empty_evenRemoved (k : ℕ) : (empty k).evenRemoved = ∅ := by rfl

@[simp, grind =]
theorem empty_oddRemoved (k : ℕ) : (empty k).oddRemoved = ∅ := by rfl

/-- Default inhabitant of `AztecPyramidPartition k` given by `empty k`. -/
instance instInhabited (k : ℕ) : Inhabited (AztecPyramidPartition k) := ⟨empty k⟩

@[simp]
theorem default_eq_empty (k : ℕ) : (default : AztecPyramidPartition k) = empty k := by rfl

/-- `AD_0` has a unique partition (`empty 0`). -/
instance instUniqueZero : Unique (AztecPyramidPartition 0) where
  default := empty 0
  uniq P := by
    ext x
    · exact Fin.elim0 x.1.1
    · exact Fin.elim0 x.1

@[simp]
theorem eq_empty_iff_evenRemoved_eq_empty {k : ℕ} (P : AztecPyramidPartition k) :
    P = empty k ↔ P.evenRemoved = ∅ := by
  refine ⟨fun h ↦ h ▸ rfl, fun hE ↦ ?_⟩
  ext x
  · simp only [hE, empty_evenRemoved]
  · simp only [empty_oddRemoved, Finset.notMem_empty, iff_false]
    intro hx
    exact Finset.notMem_empty _ (hE ▸ (P.is_intra_stable x.1 x.2.1 x.2.2 hx).1)

private lemma mem_map_symm_iff {α β : Type*} (e : α ≃ β)
    (S : Finset β) (a : α) : a ∈ S.map e.symm.toEmbedding ↔ e a ∈ S := by
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨b, hb, h⟩ ↦ h ▸ (e.apply_symm_apply b).symm ▸ hb,
    fun h ↦ ⟨e a, h, e.symm_apply_apply a⟩⟩

private lemma mem_map_toEmbedding_iff {α β : Type*} (e : α ≃ β)
    (S : Finset α) (b : β) : b ∈ S.map e.toEmbedding ↔ e.symm b ∈ S :=
  mem_map_symm_iff e.symm S b

/-- Stability predicate in simplex coordinates `(i, j, q)` for `(X, Y)`. -/
def IsSimplexStable {k : ℕ} (X : Finset (SimplexEvenStone k))
    (Y : Finset (SimplexOddStone k)) : Prop :=
  (∀ i j q : ℕ, ∀ hY : i + j + q + 2 ≤ k,
    (⟨(i, j, q), hY⟩ : SimplexOddStone k) ∈ Y →
    (⟨(i, j, q), by dsimp only; omega⟩ : SimplexEvenStone k) ∈ X ∧
    (⟨(i + 1, j, q), by dsimp only; omega⟩ : SimplexEvenStone k) ∈ X) ∧
  (∀ i j q : ℕ, ∀ hX : i + (j + 1) + q + 1 ≤ k,
    (⟨(i, j + 1, q), hX⟩ : SimplexEvenStone k) ∈ X →
    (⟨(i, j, q), by dsimp only; omega⟩ : SimplexOddStone k) ∈ Y) ∧
  (∀ i j q : ℕ, ∀ hX : i + j + (q + 1) + 1 ≤ k,
    (⟨(i, j, q + 1), hX⟩ : SimplexEvenStone k) ∈ X →
    (⟨(i, j, q), by dsimp only; omega⟩ : SimplexOddStone k) ∈ Y)

theorem isSimplexStable_def {k : ℕ} (X : Finset (SimplexEvenStone k))
    (Y : Finset (SimplexOddStone k)) :
    IsSimplexStable X Y =
      (((∀ i j q : ℕ, ∀ hY : i + j + q + 2 ≤ k,
          (⟨(i, j, q), hY⟩ : SimplexOddStone k) ∈ Y →
          (⟨(i, j, q), by dsimp only; omega⟩ : SimplexEvenStone k) ∈ X ∧
          (⟨(i + 1, j, q), by dsimp only; omega⟩ : SimplexEvenStone k) ∈ X) ∧
        (∀ i j q : ℕ, ∀ hX : i + (j + 1) + q + 1 ≤ k,
          (⟨(i, j + 1, q), hX⟩ : SimplexEvenStone k) ∈ X →
          (⟨(i, j, q), by dsimp only; omega⟩ : SimplexOddStone k) ∈ Y) ∧
        (∀ i j q : ℕ, ∀ hX : i + j + (q + 1) + 1 ≤ k,
          (⟨(i, j, q + 1), hX⟩ : SimplexEvenStone k) ∈ X →
          (⟨(i, j, q), by dsimp only; omega⟩ : SimplexOddStone k) ∈ Y)) : Prop) := by rfl

@[simp, grind =]
theorem isSimplexStable_iff {k : ℕ} (X : Finset (SimplexEvenStone k))
    (Y : Finset (SimplexOddStone k)) :
    IsSimplexStable X Y ↔
      (∀ i j q : ℕ, ∀ hY : i + j + q + 2 ≤ k,
        (⟨(i, j, q), hY⟩ : SimplexOddStone k) ∈ Y →
        (⟨(i, j, q), by dsimp only; omega⟩ : SimplexEvenStone k) ∈ X ∧
        (⟨(i + 1, j, q), by dsimp only; omega⟩ : SimplexEvenStone k) ∈ X) ∧
      (∀ i j q : ℕ, ∀ hX : i + (j + 1) + q + 1 ≤ k,
        (⟨(i, j + 1, q), hX⟩ : SimplexEvenStone k) ∈ X →
        (⟨(i, j, q), by dsimp only; omega⟩ : SimplexOddStone k) ∈ Y) ∧
      (∀ i j q : ℕ, ∀ hX : i + j + (q + 1) + 1 ≤ k,
        (⟨(i, j, q + 1), hX⟩ : SimplexEvenStone k) ∈ X →
        (⟨(i, j, q), by dsimp only; omega⟩ : SimplexOddStone k) ∈ Y) := by rfl

/-- Construct an `AztecPyramidPartition k` from simplex-stable sets `(X, Y)`. -/
def ofSimplex {k : ℕ} (X : Finset (SimplexEvenStone k)) (Y : Finset (SimplexOddStone k))
    (hXY : IsSimplexStable X Y) : AztecPyramidPartition k where
  evenRemoved := X.map (aztecEvenSimplexEquiv k).symm.toEmbedding
  oddRemoved := Y.map (aztecOddSimplexEquiv k).symm.toEmbedding
  is_intra_stable h j i hi := by
    rw [mem_map_symm_iff] at hi
    have hst := hXY.1 i.val j.val (h.val - j.val)
      (by have := h.isLt; have := j.isLt; have := i.isLt; omega) hi
    rw [mem_map_symm_iff, mem_map_symm_iff]
    exact hst
  is_inter_stable h j i hi := by
    rw [mem_map_symm_iff] at hi
    refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
    · rw [mem_map_symm_iff]
      have hi' : (⟨(i.val, (j.val - 1) + 1, h.val - (j.val - 1)),
          by dsimp only; have := h.isLt; have := j.isLt; have := i.isLt; omega⟩ :
          SimplexEvenStone k) ∈ X := by
        convert hi using 1
        ext <;> simp only [aztecEvenSimplexEquiv_apply] <;> omega
      exact hXY.2.1 i.val (j.val - 1) (h.val - (j.val - 1)) _ hi'
    · rw [mem_map_symm_iff]
      have hi' : (⟨(i.val, j.val, (h.val - j.val) + 1),
          by dsimp only; have := h.isLt; have := i.isLt; omega⟩ : SimplexEvenStone k) ∈ X := by
        convert hi using 1
        ext <;> simp only [aztecEvenSimplexEquiv_apply]
        omega
      exact hXY.2.2 i.val j.val (h.val - j.val) _ hi'

theorem ofSimplex_evenRemoved {k : ℕ} (X : Finset (SimplexEvenStone k))
    (Y : Finset (SimplexOddStone k)) (hXY : IsSimplexStable X Y) :
    (ofSimplex X Y hXY).evenRemoved = X.map (aztecEvenSimplexEquiv k).symm.toEmbedding := by rfl

theorem ofSimplex_oddRemoved {k : ℕ} (X : Finset (SimplexEvenStone k))
    (Y : Finset (SimplexOddStone k)) (hXY : IsSimplexStable X Y) :
    (ofSimplex X Y hXY).oddRemoved = Y.map (aztecOddSimplexEquiv k).symm.toEmbedding := by rfl

@[simp, grind =]
theorem mem_ofSimplex_evenRemoved {k : ℕ} (X : Finset (SimplexEvenStone k))
    (Y : Finset (SimplexOddStone k)) (hXY : IsSimplexStable X Y) (s : AztecEvenStone k) :
    s ∈ (ofSimplex X Y hXY).evenRemoved ↔ aztecEvenSimplexEquiv k s ∈ X := by
  exact mem_map_symm_iff _ _ _

@[simp, grind =]
theorem mem_ofSimplex_oddRemoved {k : ℕ} (X : Finset (SimplexEvenStone k))
    (Y : Finset (SimplexOddStone k)) (hXY : IsSimplexStable X Y) (s : AztecOddStone k) :
    s ∈ (ofSimplex X Y hXY).oddRemoved ↔ aztecOddSimplexEquiv k s ∈ Y := by
  exact mem_map_symm_iff _ _ _

/-- Bijection between `AztecPyramidPartition k` and simplex-stable `(X, Y)` stone pairs. -/
def simplexEquiv (k : ℕ) :
    AztecPyramidPartition k ≃
      { p : Finset (SimplexEvenStone k) × Finset (SimplexOddStone k) //
        IsSimplexStable p.1 p.2 } where
  toFun P :=
    ⟨(P.evenRemoved.map (aztecEvenSimplexEquiv k).toEmbedding,
      P.oddRemoved.map (aztecOddSimplexEquiv k).toEmbedding),
     (isSimplexStable_iff _ _).mpr
      ⟨fun i j q hY hmem ↦ by
         rw [mem_map_toEmbedding_iff] at hmem
         have hst := P.is_intra_stable ⟨j + q, by omega⟩
           ⟨j, show j < (j + q) + 1 by omega⟩
           ⟨i, show i < k - 1 - (j + q) by omega⟩ hmem
         rw [mem_map_toEmbedding_iff, mem_map_toEmbedding_iff]
         exact hst,
       fun i j q hX hmem ↦ by
         rw [mem_map_toEmbedding_iff] at hmem ⊢
         have hs : (⟨⟨⟨(j + q) + 1, by omega⟩,
             ⟨j + 1, show j + 1 < ((j + q) + 1) + 1 by omega⟩⟩,
             ⟨i, show i < k - ((j + q) + 1) by omega⟩⟩ : AztecEvenStone k) ∈ P.evenRemoved := by
           convert hmem using 1
           exact aztecEvenStone_ext
             (by simp only [aztecEvenSimplexEquiv_symm_apply_height]; omega) rfl rfl
         exact (P.is_inter_stable ⟨j + q, by omega⟩
           ⟨j + 1, show j + 1 < (j + q) + 2 by omega⟩
           ⟨i, show i < k - ((j + q) + 1) by omega⟩ hs).1 (show 1 ≤ j + 1 by omega),
       fun i j q hX hmem ↦ by
         rw [mem_map_toEmbedding_iff] at hmem ⊢
         exact (P.is_inter_stable ⟨j + q, by omega⟩
           ⟨j, show j < (j + q) + 2 by omega⟩
           ⟨i, show i < k - ((j + q) + 1) by omega⟩ hmem).2 (show j ≤ j + q by omega)⟩⟩
  invFun p := ofSimplex p.val.1 p.val.2 p.property
  left_inv P := by
    ext s <;> simp only [mem_ofSimplex_evenRemoved, mem_ofSimplex_oddRemoved,
      mem_map_toEmbedding_iff, Equiv.symm_apply_apply]
  right_inv p := by
    ext t <;> simp only [mem_map_toEmbedding_iff, mem_ofSimplex_evenRemoved,
      mem_ofSimplex_oddRemoved, Equiv.apply_symm_apply]

@[simp, grind =]
theorem simplexEquiv_apply_fst (k : ℕ) (P : AztecPyramidPartition k) :
    (simplexEquiv k P).val.1 = P.evenRemoved.map (aztecEvenSimplexEquiv k).toEmbedding := by rfl

@[simp, grind =]
theorem simplexEquiv_apply_snd (k : ℕ) (P : AztecPyramidPartition k) :
    (simplexEquiv k P).val.2 = P.oddRemoved.map (aztecOddSimplexEquiv k).toEmbedding := by rfl

theorem mem_simplexEquiv_fst {k : ℕ} (P : AztecPyramidPartition k) (t : SimplexEvenStone k) :
    t ∈ (simplexEquiv k P).val.1 ↔ (aztecEvenSimplexEquiv k).symm t ∈ P.evenRemoved := by
  exact mem_map_toEmbedding_iff _ _ _

theorem mem_simplexEquiv_snd {k : ℕ} (P : AztecPyramidPartition k) (t : SimplexOddStone k) :
    t ∈ (simplexEquiv k P).val.2 ↔ (aztecOddSimplexEquiv k).symm t ∈ P.oddRemoved := by
  exact mem_map_toEmbedding_iff _ _ _

@[simp, grind =]
theorem simplexEquiv_symm_apply {k : ℕ}
    (p : { p : Finset (SimplexEvenStone k) × Finset (SimplexOddStone k) //
      IsSimplexStable p.1 p.2 }) :
    (simplexEquiv k).symm p = ofSimplex p.val.1 p.val.2 p.property := by rfl

/-! ### Row Restrictions and Inter-Row Reconstruction -/

/-- Restriction of an Aztec diamond pyramid partition `P` to row `r : AztecRowIndex k`, yielding a
stable row pyramid partition of length `k - r.1.val`. -/
def rowRestriction {k : ℕ} (P : AztecPyramidPartition k) (r : AztecRowIndex k) :
    RowPyramidPartition (k - r.1.val) where
  whiteRemoved := Finset.univ.filter fun x : Fin (k - r.1.val) ↦
    (⟨r, x⟩ : AztecEvenStone k) ∈ P.evenRemoved
  blackRemoved := Finset.univ.filter fun i : Fin (k - r.1.val - 1) ↦
    (⟨⟨r.1.val, by have := r.1.isLt; have := i.isLt; omega⟩,
      ⟨r.2.val, by dsimp only; exact r.2.isLt⟩,
      ⟨i.val, by dsimp only; have := i.isLt; omega⟩⟩ : AztecOddStone k) ∈ P.oddRemoved
  is_stable i hi := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hst := P.is_intra_stable ⟨r.1.val, by have := r.1.isLt; have := i.isLt; omega⟩
      ⟨r.2.val, by dsimp only; exact r.2.isLt⟩
      ⟨i.val, by dsimp only; have := i.isLt; omega⟩ hi
    have hr : (⟨⟨r.1.val, by have := r.1.isLt; have := i.isLt; omega⟩,
        ⟨r.2.val, by dsimp only; exact r.2.isLt⟩⟩ : AztecRowIndex k) = r := by
      rcases r with ⟨⟨h, hh⟩, ⟨j, hj⟩⟩; rfl
    simpa only [hr] using hst

theorem rowRestriction_whiteRemoved {k : ℕ} (P : AztecPyramidPartition k) (r : AztecRowIndex k) :
    (P.rowRestriction r).whiteRemoved =
      Finset.univ.filter fun x ↦ (⟨r, x⟩ : AztecEvenStone k) ∈ P.evenRemoved := by rfl

theorem rowRestriction_blackRemoved {k : ℕ} (P : AztecPyramidPartition k) (r : AztecRowIndex k) :
    (P.rowRestriction r).blackRemoved =
      Finset.univ.filter fun i : Fin (k - r.1.val - 1) ↦
        (⟨⟨r.1.val, by have := r.1.isLt; have := i.isLt; omega⟩,
          ⟨r.2.val, by dsimp only; exact r.2.isLt⟩,
          ⟨i.val, by dsimp only; have := i.isLt; omega⟩⟩ : AztecOddStone k) ∈ P.oddRemoved := by rfl

@[simp, grind =]
theorem mem_rowRestriction_whiteRemoved {k : ℕ} (P : AztecPyramidPartition k)
    (r : AztecRowIndex k) (x : Fin (k - r.1.val)) :
    x ∈ (P.rowRestriction r).whiteRemoved ↔ (⟨r, x⟩ : AztecEvenStone k) ∈ P.evenRemoved := by
  simp only [rowRestriction, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_rowRestriction_blackRemoved {k : ℕ} (P : AztecPyramidPartition k)
    (r : AztecRowIndex k) (i : Fin (k - r.1.val - 1)) :
    i ∈ (P.rowRestriction r).blackRemoved ↔
      (⟨⟨r.1.val, by have := r.1.isLt; have := i.isLt; omega⟩,
        ⟨r.2.val, by dsimp only; exact r.2.isLt⟩,
        ⟨i.val, by dsimp only; have := i.isLt; omega⟩⟩ : AztecOddStone k) ∈ P.oddRemoved := by
  simp only [rowRestriction, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem rowRestriction_empty (k : ℕ) (r : AztecRowIndex k) :
    (empty k).rowRestriction r = RowPyramidPartition.empty (k - r.1.val) := by
  ext x <;> simp only [mem_rowRestriction_whiteRemoved, mem_rowRestriction_blackRemoved,
    empty_evenRemoved, empty_oddRemoved, RowPyramidPartition.empty_whiteRemoved,
    RowPyramidPartition.empty_blackRemoved, Finset.notMem_empty]

/-- Two Aztec diamond pyramid partitions coincide if their restrictions to every row pyramid
coincide. -/
theorem ext_rowRestriction {k : ℕ} {P Q : AztecPyramidPartition k}
    (h : ∀ r : AztecRowIndex k, P.rowRestriction r = Q.rowRestriction r) : P = Q := by
  ext s
  · rcases s with ⟨r, x⟩
    simpa only [mem_rowRestriction_whiteRemoved] using
      iff_of_eq (congrArg (fun R ↦ x ∈ R.whiteRemoved) (h r))
  · rcases s with ⟨h₀, j₀, ⟨i, hi⟩⟩
    let r : AztecRowIndex k :=
      ⟨⟨h₀.val, by have := h₀.isLt; omega⟩, ⟨j₀.val, by dsimp only; exact j₀.isLt⟩⟩
    let i' : Fin (k - r.1.val - 1) := ⟨i, show i < k - h₀.val - 1 by omega⟩
    have hmem := iff_of_eq (congrArg (fun R ↦ i' ∈ R.blackRemoved) (h r))
    rwa [mem_rowRestriction_blackRemoved, mem_rowRestriction_blackRemoved] at hmem

/-- Inter-row downward stability for a row-indexed family of `RowPyramidPartition`s: every removed
white stone at height `h + 1` in row `j` is supported by removed black stones in rows `j - 1`
(when `1 ≤ j`) and `j` (when `j ≤ h`) at height `h`. -/
def IsInterRowStable {k : ℕ} (P : ∀ r : AztecRowIndex k, RowPyramidPartition (k - r.1.val)) :
    Prop :=
  ∀ (h : Fin (k - 1)) (j : Fin (h.val + 2)) (i : Fin (k - (h.val + 1))),
    i ∈ (P ⟨⟨h.val + 1, by have := h.isLt; omega⟩, ⟨j.val, by dsimp only; omega⟩⟩).whiteRemoved →
    (1 ≤ j.val →
      (⟨i.val, by have := i.isLt; omega⟩ : Fin (k - h.val - 1)) ∈
        (P ⟨⟨h.val, by have := h.isLt; omega⟩,
          ⟨j.val - 1, by dsimp only; have := j.isLt; omega⟩⟩).blackRemoved) ∧
    (∀ hj : j.val ≤ h.val,
      (⟨i.val, by have := i.isLt; omega⟩ : Fin (k - h.val - 1)) ∈
        (P ⟨⟨h.val, by have := h.isLt; omega⟩, ⟨j.val, by dsimp only; omega⟩⟩).blackRemoved)

theorem isInterRowStable_def {k : ℕ}
    (P : ∀ r : AztecRowIndex k, RowPyramidPartition (k - r.1.val)) :
    IsInterRowStable P =
      ((∀ (h : Fin (k - 1)) (j : Fin (h.val + 2)) (i : Fin (k - (h.val + 1))),
        i ∈ (P ⟨⟨h.val + 1, by have := h.isLt; omega⟩,
          ⟨j.val, by dsimp only; omega⟩⟩).whiteRemoved →
        (1 ≤ j.val →
          (⟨i.val, by have := i.isLt; omega⟩ : Fin (k - h.val - 1)) ∈
            (P ⟨⟨h.val, by have := h.isLt; omega⟩,
              ⟨j.val - 1, by dsimp only; have := j.isLt; omega⟩⟩).blackRemoved) ∧
        (∀ hj : j.val ≤ h.val,
          (⟨i.val, by have := i.isLt; omega⟩ : Fin (k - h.val - 1)) ∈
            (P ⟨⟨h.val, by have := h.isLt; omega⟩,
              ⟨j.val, by dsimp only; omega⟩⟩).blackRemoved)) : Prop) := by rfl

@[simp, grind =]
theorem isInterRowStable_iff {k : ℕ}
    (P : ∀ r : AztecRowIndex k, RowPyramidPartition (k - r.1.val)) :
    IsInterRowStable P ↔
      ∀ (h : Fin (k - 1)) (j : Fin (h.val + 2)) (i : Fin (k - (h.val + 1))),
        i ∈ (P ⟨⟨h.val + 1, by have := h.isLt; omega⟩,
          ⟨j.val, by dsimp only; omega⟩⟩).whiteRemoved →
        (1 ≤ j.val →
          (⟨i.val, by have := i.isLt; omega⟩ : Fin (k - h.val - 1)) ∈
            (P ⟨⟨h.val, by have := h.isLt; omega⟩,
              ⟨j.val - 1, by dsimp only; have := j.isLt; omega⟩⟩).blackRemoved) ∧
        (∀ hj : j.val ≤ h.val,
          (⟨i.val, by have := i.isLt; omega⟩ : Fin (k - h.val - 1)) ∈
            (P ⟨⟨h.val, by have := h.isLt; omega⟩,
              ⟨j.val, by dsimp only; omega⟩⟩).blackRemoved) := by rfl

/-- Decidability of `AztecPyramidPartition.IsInterRowStable`. -/
instance instDecidablePredIsInterRowStable (k : ℕ) : DecidablePred (@IsInterRowStable k) :=
  fun P ↦
    let dec : Decidable
        (∀ (h : Fin (k - 1)) (j : Fin (h.val + 2)) (i : Fin (k - (h.val + 1))),
          i ∈ (P ⟨⟨h.val + 1, by have := h.isLt; omega⟩,
            ⟨j.val, by dsimp only; omega⟩⟩).whiteRemoved →
          (1 ≤ j.val →
            (⟨i.val, by have := i.isLt; omega⟩ : Fin (k - h.val - 1)) ∈
              (P ⟨⟨h.val, by have := h.isLt; omega⟩,
                ⟨j.val - 1, by dsimp only; have := j.isLt; omega⟩⟩).blackRemoved) ∧
          if hj : j.val ≤ h.val then
            (⟨i.val, by have := i.isLt; omega⟩ : Fin (k - h.val - 1)) ∈
              (P ⟨⟨h.val, by have := h.isLt; omega⟩, ⟨j.val, by dsimp only; omega⟩⟩).blackRemoved
          else True) := inferInstance
    @decidable_of_iff _ _
      ⟨fun hfn ↦ (isInterRowStable_iff P).mpr fun h j i hmem ↦
        ⟨(hfn h j i hmem).1, fun hj ↦ by
          have h2 := (hfn h j i hmem).2; simpa only [hj, ↓reduceDIte] using h2⟩,
       fun hst h j i hmem ↦
        let h2 := ((isInterRowStable_iff P).mp hst) h j i hmem
        ⟨h2.1, by split_ifs with hj; exact h2.2 hj⟩⟩ dec

/-- Every `AztecPyramidPartition`'s family of `rowRestriction`s satisfies `IsInterRowStable`. -/
theorem isInterRowStable_rowRestriction {k : ℕ} (P : AztecPyramidPartition k) :
    IsInterRowStable P.rowRestriction := by
  rw [isInterRowStable_iff]
  rintro ⟨h₀, hh₀⟩ ⟨j₀, hj₀⟩ ⟨i₀, hi₀⟩ hi
  rw [mem_rowRestriction_whiteRemoved] at hi
  have hst := P.is_inter_stable ⟨h₀, hh₀⟩ ⟨j₀, hj₀⟩ ⟨i₀, hi₀⟩ hi
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · rw [mem_rowRestriction_blackRemoved]
    exact hst.1 hj
  · rw [mem_rowRestriction_blackRemoved]
    exact hst.2 hj

/-- Construct an `AztecPyramidPartition k` from a row-indexed family
`P : ∀ r : AztecRowIndex k, RowPyramidPartition (k - r.1.val)` satisfying inter-row downward
stability. -/
def ofRowPartitions {k : ℕ} (P : ∀ r : AztecRowIndex k, RowPyramidPartition (k - r.1.val))
    (hP : IsInterRowStable P) : AztecPyramidPartition k where
  evenRemoved := Finset.univ.filter fun s : AztecEvenStone k ↦ s.2 ∈ (P s.1).whiteRemoved
  oddRemoved := Finset.univ.filter fun s : AztecOddStone k ↦
    (⟨s.2.2.val, by have := s.2.2.isLt; omega⟩ : Fin (k - s.1.val - 1)) ∈
      (P ⟨⟨s.1.val, by have := s.1.isLt; omega⟩,
        ⟨s.2.1.val, by dsimp only; exact s.2.1.isLt⟩⟩).blackRemoved
  is_intra_stable h j i hi := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (P ⟨⟨h.val, by have := h.isLt; omega⟩, j⟩).is_stable
      ⟨i.val, by dsimp only; have := i.isLt; omega⟩ hi
  is_inter_stable h j i hi := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (isInterRowStable_iff P).mp hP h j i hi

@[simp, grind =]
theorem mem_ofRowPartitions_evenRemoved {k : ℕ}
    (P : ∀ r : AztecRowIndex k, RowPyramidPartition (k - r.1.val)) (hP : IsInterRowStable P)
    (s : AztecEvenStone k) :
    s ∈ (ofRowPartitions P hP).evenRemoved ↔ s.2 ∈ (P s.1).whiteRemoved := by
  simp only [ofRowPartitions, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_ofRowPartitions_oddRemoved {k : ℕ}
    (P : ∀ r : AztecRowIndex k, RowPyramidPartition (k - r.1.val)) (hP : IsInterRowStable P)
    (s : AztecOddStone k) :
    s ∈ (ofRowPartitions P hP).oddRemoved ↔
      (⟨s.2.2.val, by have := s.2.2.isLt; omega⟩ : Fin (k - s.1.val - 1)) ∈
        (P ⟨⟨s.1.val, by have := s.1.isLt; omega⟩,
          ⟨s.2.1.val, by dsimp only; exact s.2.1.isLt⟩⟩).blackRemoved := by
  simp only [ofRowPartitions, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem rowRestriction_ofRowPartitions {k : ℕ}
    (P : ∀ r : AztecRowIndex k, RowPyramidPartition (k - r.1.val)) (hP : IsInterRowStable P)
    (r : AztecRowIndex k) :
    (ofRowPartitions P hP).rowRestriction r = P r := by
  ext x
  · rw [mem_rowRestriction_whiteRemoved, mem_ofRowPartitions_evenRemoved]
  · rw [mem_rowRestriction_blackRemoved, mem_ofRowPartitions_oddRemoved]

@[simp, grind =]
theorem ofRowPartitions_rowRestriction {k : ℕ} (P : AztecPyramidPartition k) :
    ofRowPartitions P.rowRestriction P.isInterRowStable_rowRestriction = P :=
  ext_rowRestriction fun r ↦ rowRestriction_ofRowPartitions _ _ r

/-- Equivalence between `AztecPyramidPartition k` and inter-row-stable families of
`RowPyramidPartition`s indexed by `AztecRowIndex k`. -/
def rowPartitionsEquiv (k : ℕ) :
    AztecPyramidPartition k ≃
      { P : ∀ r : AztecRowIndex k, RowPyramidPartition (k - r.1.val) // IsInterRowStable P } where
  toFun P := ⟨P.rowRestriction, P.isInterRowStable_rowRestriction⟩
  invFun p := ofRowPartitions p.val p.property
  left_inv := ofRowPartitions_rowRestriction
  right_inv p := Subtype.ext (funext (rowRestriction_ofRowPartitions p.val p.property))

@[simp, grind =]
theorem rowPartitionsEquiv_apply_coe {k : ℕ} (P : AztecPyramidPartition k) :
    (rowPartitionsEquiv k P).val = P.rowRestriction := by rfl

@[simp, grind =]
theorem rowPartitionsEquiv_symm_apply {k : ℕ}
    (p : { P : ∀ r : AztecRowIndex k, RowPyramidPartition (k - r.1.val) // IsInterRowStable P }) :
    (rowPartitionsEquiv k).symm p = ofRowPartitions p.val p.property := by rfl

end AztecPyramidPartition

end Combinatorics
