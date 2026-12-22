module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Ultrametric Dissimilarity Spaces, Equidistant Phylogenetic Trees, and Tropical Convexity

This module develops real-valued dissimilarity maps, projective/tropical three-point ultrametrics
on distinct triples, classical nonnegative ultrametric dissimilarities, tropical convexity and
Pareto/co-Pareto preservation of rooted triples, intrinsic-interior constancy of rooted triples,
rooted unweighted phylogenetic trees, and equidistant phylogenetic trees with arbitrary real
pendant leaf lengths and strictly positive internal branch lengths.

## Main declarations

- `PhylogeneticTree.IsDissimilarityMap`, `PhylogeneticTree.IsThreePointUltrametric`,
  `PhylogeneticTree.isThreePointUltrametric_iff_three_point`,
  `PhylogeneticTree.shiftDist`, `PhylogeneticTree.IsThreePointUltrametric.shiftDist`,
  `PhylogeneticTree.isThreePointUltrametric_add_offDiag`,
  `PhylogeneticTree.isThreePointUltrametric_tropSup'`,
  `PhylogeneticTree.isThreePointUltrametric_tropMinNeg'`
- `PhylogeneticTree.IsUltrametricDissimilarity`,
  `PhylogeneticTree.isUltrametricDissimilarity_iff_isThreePointUltrametric_and_nonneg`,
  `PhylogeneticTree.IsUltrametricDissimilarity.toPseudoMetricSpace`,
  `PhylogeneticTree.IsUltrametricDissimilarity.toMetricSpace`
- `PhylogeneticTree.HasRootedTriple`,
  `PhylogeneticTree.hasRootedTriple_of_offDiag_eq_tropSup'_of_forall`,
  `PhylogeneticTree.exists_hasRootedTriple_of_offDiag_eq_tropSup'`,
  `PhylogeneticTree.hasRootedTriple_iff_of_open_segment_ultrametric`,
  `PhylogeneticTree.hasRootedTriple_iff_of_mem_intrinsicInterior`
- `PhylogeneticTree.PhylogeneticTreeGraph`, `PhylogeneticTree.PhylogeneticTreeGraph.Iso`,
  `PhylogeneticTree.PhylogeneticTreeGraph.lca`, `PhylogeneticTree.PhylogeneticTreeGraph.cladeOf`
- `PhylogeneticTree.EquidistantTree`, `PhylogeneticTree.EquidistantTree.branchLength`,
  `PhylogeneticTree.EquidistantTree.sum_branchLength_root_leaf_of_isPath`,
  `PhylogeneticTree.EquidistantTree.treeDist`,
  `PhylogeneticTree.EquidistantTree.treeDist_eq_sum_edges_of_isPath`,
  `PhylogeneticTree.EquidistantTree.isThreePointUltrametric_treeDist`,
  `PhylogeneticTree.EquidistantTree.hasRootedTriple_treeDist_iff`,
  `PhylogeneticTree.EquidistantTree.shiftInternalHeight`,
  `PhylogeneticTree.EquidistantTree.shiftInternalHeight_treeDist`

## References

* Shelby Cox, Mark Curiel, *The tropical polytope is the set of all weighted tropical
  Fermat-Weber points*, arXiv:2310.07732 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PhylogeneticTree

universe u v w

/-! ### 1. Dissimilarity Maps, Three-Point Ultrametrics, Tropical Convexity, and Rooted Triples -/

section Dissimilarity

variable {ι : Type u}

/-- A symmetric zero-diagonal real-valued dissimilarity map on `ι`. -/
def IsDissimilarityMap (d : ι → ι → ℝ) : Prop :=
  (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i)

theorem isDissimilarityMap_def (d : ι → ι → ℝ) :
    IsDissimilarityMap d = ((∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i)) := by rfl

@[simp, grind =]
theorem isDissimilarityMap_iff {d : ι → ι → ℝ} :
    IsDissimilarityMap d ↔ (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) := Iff.rfl

theorem IsDissimilarityMap.diag {d : ι → ι → ℝ} (hd : IsDissimilarityMap d) (i : ι) :
    d i i = 0 := hd.1 i

theorem IsDissimilarityMap.symm {d : ι → ι → ℝ} (hd : IsDissimilarityMap d) (i j : ι) :
    d i j = d j i := hd.2 i j

/-- A projective/tropical three-point ultrametric on `ι`: a dissimilarity map satisfying
`d i k ≤ max (d i j) (d j k)` for all pairwise distinct `i, j, k` (allowing arbitrary real
off-diagonal entries, including zero or negative values). -/
def IsThreePointUltrametric (d : ι → ι → ℝ) : Prop :=
  IsDissimilarityMap d ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k → d i k ≤ max (d i j) (d j k)

theorem isThreePointUltrametric_def (d : ι → ι → ℝ) :
    IsThreePointUltrametric d =
      (IsDissimilarityMap d ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k → d i k ≤ max (d i j) (d j k)) := by
  rfl

@[simp, grind =]
theorem isThreePointUltrametric_iff {d : ι → ι → ℝ} :
    IsThreePointUltrametric d ↔
      IsDissimilarityMap d ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k → d i k ≤ max (d i j) (d j k) :=
  Iff.rfl

theorem IsThreePointUltrametric.isDissimilarityMap {d : ι → ι → ℝ}
    (hd : IsThreePointUltrametric d) : IsDissimilarityMap d := hd.1

theorem IsThreePointUltrametric.diag {d : ι → ι → ℝ} (hd : IsThreePointUltrametric d) (i : ι) :
    d i i = 0 := hd.1.diag i

theorem IsThreePointUltrametric.symm {d : ι → ι → ℝ} (hd : IsThreePointUltrametric d) (i j : ι) :
    d i j = d j i := hd.1.symm i j

theorem IsThreePointUltrametric.triangle_max_of_ne {d : ι → ι → ℝ}
    (hd : IsThreePointUltrametric d) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    d i k ≤ max (d i j) (d j k) := hd.2 i j k hij hik hjk

/-- For pairwise distinct `i, j, k`, if `d i j ≠ d j k` under a three-point ultrametric `d`, then
`d i k = max (d i j) (d j k)`. -/
theorem IsThreePointUltrametric.eq_max_of_ne {d : ι → ι → ℝ}
    (hd : IsThreePointUltrametric d) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hne : d i j ≠ d j k) : d i k = max (d i j) (d j k) := by
  refine le_antisymm (hd.triangle_max_of_ne hij hik hjk) ?_
  rcases hne.lt_or_gt with hlt | hgt
  · rw [max_eq_right hlt.le]
    have htri := hd.triangle_max_of_ne hij.symm hjk hik
    rw [hd.symm j i] at htri
    exact (le_max_iff.mp htri).resolve_left (not_le.mpr hlt)
  · rw [max_eq_left hgt.le]
    have htri := hd.triangle_max_of_ne hik hij hjk.symm
    rw [hd.symm k j] at htri
    exact (le_max_iff.mp htri).resolve_right (not_le.mpr hgt)

private lemma three_point_max_iff {x y z : ℝ} :
    (y ≤ max x z ∧ z ≤ max x y ∧ x ≤ max y z) ↔
      (x = max (max x y) z ∧ y = max (max x y) z) ∨
        (x = max (max x y) z ∧ z = max (max x y) z) ∨
        (y = max (max x y) z ∧ z = max (max x y) z) := by
  constructor
  · rintro ⟨hy, hz, hx⟩
    rcases lt_trichotomy x z with hlt | rfl | hgt
    · have hyz : y = z := le_antisymm (by simpa [max_eq_right hlt.le] using hy)
        ((le_max_iff.mp hz).resolve_left (not_le.mpr hlt))
      have hm : max (max x y) z = z := by rw [hyz, max_eq_right hlt.le, max_self]
      exact Or.inr (Or.inr ⟨hyz.trans hm.symm, hm.symm⟩)
    · have hyx : y ≤ x := by simpa only [max_self] using hy
      have hm : max (max x y) x = x := by rw [max_eq_left hyx, max_self]
      exact Or.inr (Or.inl ⟨hm.symm, hm.symm⟩)
    · have hyx : y = x := le_antisymm (by simpa [max_eq_left hgt.le] using hy)
        ((le_max_iff.mp hx).resolve_right (not_le.mpr hgt))
      have hm : max (max x y) z = x := by rw [hyx, max_self, max_eq_left hgt.le]
      exact Or.inl ⟨hm.symm, hyx.trans hm.symm⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨le_max_of_le_left (h2.trans h1.symm).le,
        le_max_of_le_left ((le_max_right _ _).trans h1.symm.le),
        le_max_of_le_left (h1.trans h2.symm).le⟩
    · exact ⟨le_max_of_le_left ((le_trans (le_max_right _ _) (le_max_left _ _)).trans h1.symm.le),
        le_max_of_le_left (h2.trans h1.symm).le, le_max_of_le_right (h1.trans h2.symm).le⟩
    · exact ⟨le_max_of_le_right (h1.trans h2.symm).le, le_max_of_le_right (h2.trans h1.symm).le,
        le_max_of_le_left ((le_trans (le_max_left _ _) (le_max_left _ _)).trans h1.symm.le)⟩

/-- **Projective Three-Point Condition**: a map `d` is a three-point ultrametric iff `d` is a
dissimilarity map and for every pairwise distinct triple `i, j, k`, the maximum among `d i j`,
`d i k`, and `d j k` is attained at least twice. -/
theorem isThreePointUltrametric_iff_three_point {d : ι → ι → ℝ} :
    IsThreePointUltrametric d ↔
      IsDissimilarityMap d ∧
        ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          (d i j = max (max (d i j) (d i k)) (d j k) ∧
            d i k = max (max (d i j) (d i k)) (d j k)) ∨
          (d i j = max (max (d i j) (d i k)) (d j k) ∧
            d j k = max (max (d i j) (d i k)) (d j k)) ∨
          (d i k = max (max (d i j) (d i k)) (d j k) ∧
            d j k = max (max (d i j) (d i k)) (d j k)) := by
  refine ⟨fun hd ↦ ⟨hd.isDissimilarityMap, fun i j k hij hik hjk ↦ three_point_max_iff.mp
    ⟨hd.triangle_max_of_ne hij hik hjk, ?_, ?_⟩⟩,
    fun ⟨hd, h3⟩ ↦ ⟨hd, fun i j k hij hik hjk ↦ (three_point_max_iff.mpr (h3 i j k hij hik hjk)).1⟩⟩
  · simpa [hd.symm j i] using hd.triangle_max_of_ne hij.symm hjk hik
  · simpa [hd.symm k j] using hd.triangle_max_of_ne hik hij hjk.symm

/-- Any dissimilarity map agreeing off the diagonal with a three-point ultrametric up to an
arbitrary real additive shift `c` is a three-point ultrametric. -/
theorem isThreePointUltrametric_of_offDiag_eq_add {d d' : ι → ι → ℝ}
    (hd : IsThreePointUltrametric d) (hd' : IsDissimilarityMap d') (c : ℝ)
    (h : ∀ a b, a ≠ b → d' a b = d a b + c) : IsThreePointUltrametric d' := by
  refine ⟨hd', fun i j k hij hik hjk ↦ ?_⟩
  rw [h i k hik, h i j hij, h j k hjk, max_add_add_right]
  exact add_le_add (hd.triangle_max_of_ne hij hik hjk) le_rfl

/-- Shift all off-diagonal values of `d` by `c : ℝ`, preserving `0` on the diagonal. -/
@[expose] def shiftDist [DecidableEq ι] (d : ι → ι → ℝ) (c : ℝ) (a b : ι) : ℝ :=
  if a = b then 0 else d a b + c

theorem shiftDist_def [DecidableEq ι] (d : ι → ι → ℝ) (c : ℝ) (a b : ι) :
    shiftDist d c a b = if a = b then 0 else d a b + c := rfl

@[simp, grind =] theorem shiftDist_self [DecidableEq ι] (d : ι → ι → ℝ) (c : ℝ) (a : ι) :
    shiftDist d c a a = 0 := by simp [shiftDist]

@[simp, grind =] theorem shiftDist_of_ne [DecidableEq ι] (d : ι → ι → ℝ) (c : ℝ) {a b : ι}
    (hab : a ≠ b) : shiftDist d c a b = d a b + c := by simp [shiftDist, hab]

theorem shiftDist_zero [DecidableEq ι] {d : ι → ι → ℝ} (hdiag : ∀ a, d a a = 0) :
    shiftDist d 0 = d := by ext a b; by_cases hab : a = b <;> simp [hab, hdiag]

theorem shiftDist_shiftDist [DecidableEq ι] (d : ι → ι → ℝ) (c₁ c₂ : ℝ) :
    shiftDist (shiftDist d c₁) c₂ = shiftDist d (c₁ + c₂) := by
  ext a b; by_cases hab : a = b <;> simp [hab, add_assoc]

/-- Off-diagonal shifting preserves `IsThreePointUltrametric` unconditionally. -/
theorem IsThreePointUltrametric.shiftDist [DecidableEq ι] {d : ι → ι → ℝ}
    (hd : IsThreePointUltrametric d) (c : ℝ) :
    IsThreePointUltrametric (PhylogeneticTree.shiftDist d c) := by
  refine isThreePointUltrametric_of_offDiag_eq_add hd ⟨fun i ↦ by simp, fun i j ↦ ?_⟩ c
    fun a b hab ↦ by simp [hab]
  by_cases hij : i = j <;> [simp [hij]; simp [hij, Ne.symm hij, hd.symm i j]]

theorem isThreePointUltrametric_shiftDist_iff [DecidableEq ι] (d : ι → ι → ℝ) (c : ℝ)
    (hdiag : ∀ a, d a a = 0) :
    IsThreePointUltrametric (shiftDist d c) ↔ IsThreePointUltrametric d :=
  ⟨fun h ↦ by
    have h0 := h.shiftDist (-c)
    rwa [shiftDist_shiftDist, add_neg_cancel, shiftDist_zero hdiag] at h0,
   fun hd ↦ hd.shiftDist c⟩

/-- Shifting all off-diagonal entries of a three-point ultrametric by any real constant `c`
preserves the three-point ultrametric property unconditionally. -/
theorem isThreePointUltrametric_add_offDiag [DecidableEq ι] {d : ι → ι → ℝ}
    (hd : IsThreePointUltrametric d) (c : ℝ) :
    IsThreePointUltrametric (fun i j ↦ if i = j then 0 else d i j + c) :=
  hd.shiftDist c

/-- Nonnegative scalar multiplication preserves three-point ultrametrics. -/
theorem isThreePointUltrametric_smul {d : ι → ι → ℝ} (hd : IsThreePointUltrametric d)
    {c : ℝ} (hc : 0 ≤ c) : IsThreePointUltrametric (c • d) := by
  refine ⟨⟨fun i ↦ by simp [hd.diag i], fun i j ↦ by simp [hd.symm i j]⟩,
    fun i j k hij hik hjk ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (hd.triangle_max_of_ne hij hik hjk) hc).trans_eq
    (mul_max_of_nonneg _ _ hc)

/-- Unconditional max-tropical convexity of three-point ultrametrics: any nonempty finite
max-tropical linear combination (`Finset.sup'`) of three-point ultrametrics, zeroed on the
diagonal, is a three-point ultrametric. -/
theorem isThreePointUltrametric_tropSup' {κ : Type*} [DecidableEq ι]
    (s : Finset κ) (hs : s.Nonempty) (c : κ → ℝ) (d : κ → ι → ι → ℝ)
    (hd : ∀ r ∈ s, IsThreePointUltrametric (d r)) :
    IsThreePointUltrametric
      (fun i j ↦ if i = j then 0 else s.sup' hs fun r ↦ c r + d r i j) := by
  refine ⟨⟨fun i ↦ by simp, fun i j ↦ ?_⟩, fun i j k hij hik hjk ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, Ne.symm hij]
      exact Finset.sup'_congr hs rfl fun r hr ↦ by rw [(hd r hr).symm i j]
  · simp only [hik, hij, hjk, ↓reduceIte, Finset.sup'_le_iff]
    intro r hr
    calc c r + d r i k
        ≤ c r + max (d r i j) (d r j k) :=
          add_le_add le_rfl ((hd r hr).triangle_max_of_ne hij hik hjk)
      _ = max (c r + d r i j) (c r + d r j k) := (max_add_add_left _ _ _).symm
      _ ≤ max (s.sup' hs fun r' ↦ c r' + d r' i j) (s.sup' hs fun r' ↦ c r' + d r' j k) :=
        max_le_max (Finset.le_sup' (fun r' ↦ c r' + d r' i j) hr)
          (Finset.le_sup' (fun r' ↦ c r' + d r' j k) hr)

/-- Unconditional binary max-tropical convexity of three-point ultrametrics. -/
theorem isThreePointUltrametric_tropMax₂ [DecidableEq ι] {d₁ d₂ : ι → ι → ℝ}
    (hd₁ : IsThreePointUltrametric d₁) (hd₂ : IsThreePointUltrametric d₂) (a b : ℝ) :
    IsThreePointUltrametric
      (fun i j ↦ if i = j then 0 else max (a + d₁ i j) (b + d₂ i j)) := by
  have hs : (Finset.univ : Finset Bool).Nonempty := ⟨true, Finset.mem_univ true⟩
  have hsup : (fun i j ↦ if i = j then 0 else
      (Finset.univ : Finset Bool).sup' hs fun r ↦ cond r a b + cond r d₁ d₂ i j) =
      (fun i j ↦ if i = j then 0 else max (a + d₁ i j) (b + d₂ i j)) := by
    ext i j; split_ifs <;> simp [Fintype.univ_bool]
  rw [← hsup]
  exact isThreePointUltrametric_tropSup' Finset.univ hs (fun r ↦ cond r a b)
    (fun r ↦ cond r d₁ d₂) (fun r _ ↦ by cases r; exacts [hd₂, hd₁])

/-- Unconditional negated min-tropical convexity of three-point ultrametrics: negating a finite
min-tropical combination (`Finset.inf'`) of negated three-point ultrametrics yields a three-point
ultrametric. -/
theorem isThreePointUltrametric_tropMinNeg' {κ : Type*} [DecidableEq ι]
    (s : Finset κ) (hs : s.Nonempty) (lam : κ → ℝ) (d : κ → ι → ι → ℝ)
    (hd : ∀ r ∈ s, IsThreePointUltrametric (d r)) :
    IsThreePointUltrametric
      (fun i j ↦ if i = j then 0 else -(s.inf' hs fun r ↦ lam r + (-d r i j))) := by
  have hconv : (fun i j ↦ if i = j then 0 else -(s.inf' hs fun r ↦ lam r + (-d r i j))) =
      (fun i j ↦ if i = j then 0 else s.sup' hs fun r ↦ (-lam r) + d r i j) := by
    ext i j; split_ifs
    · rfl
    · refine le_antisymm (neg_le.mp (Finset.le_inf' hs _ fun r hr ↦ ?_))
        (Finset.sup'_le hs _ fun r hr ↦ ?_)
      · have := Finset.le_sup' (fun r' ↦ -lam r' + d r' i j) hr; linarith
      · have := Finset.inf'_le (fun r' ↦ lam r' + -d r' i j) hr; linarith
  rw [hconv]
  exact isThreePointUltrametric_tropSup' s hs (fun r ↦ -lam r) d hd

/-- A classical ultrametric dissimilarity map on `ι`: a dissimilarity map satisfying the strong
triangle inequality `d i k ≤ max (d i j) (d j k)` for all triples `i, j, k`. -/
def IsUltrametricDissimilarity (d : ι → ι → ℝ) : Prop :=
  IsDissimilarityMap d ∧ ∀ i j k, d i k ≤ max (d i j) (d j k)

theorem isUltrametricDissimilarity_def (d : ι → ι → ℝ) :
    IsUltrametricDissimilarity d =
      (IsDissimilarityMap d ∧ ∀ i j k, d i k ≤ max (d i j) (d j k)) := by rfl

@[simp, grind =]
theorem isUltrametricDissimilarity_iff {d : ι → ι → ℝ} :
    IsUltrametricDissimilarity d ↔ IsDissimilarityMap d ∧ ∀ i j k, d i k ≤ max (d i j) (d j k) :=
  Iff.rfl

theorem IsUltrametricDissimilarity.isDissimilarityMap {d : ι → ι → ℝ}
    (hd : IsUltrametricDissimilarity d) : IsDissimilarityMap d := hd.1

theorem IsUltrametricDissimilarity.isThreePointUltrametric {d : ι → ι → ℝ}
    (hd : IsUltrametricDissimilarity d) : IsThreePointUltrametric d :=
  ⟨hd.1, fun i j k _ _ _ ↦ hd.2 i j k⟩

theorem IsUltrametricDissimilarity.diag {d : ι → ι → ℝ} (hd : IsUltrametricDissimilarity d)
    (i : ι) : d i i = 0 := hd.1.diag i

theorem IsUltrametricDissimilarity.symm {d : ι → ι → ℝ} (hd : IsUltrametricDissimilarity d)
    (i j : ι) : d i j = d j i := hd.1.symm i j

theorem IsUltrametricDissimilarity.triangle_max {d : ι → ι → ℝ}
    (hd : IsUltrametricDissimilarity d) (i j k : ι) : d i k ≤ max (d i j) (d j k) := hd.2 i j k

/-- Every classical ultrametric dissimilarity map is everywhere nonnegative. -/
theorem IsUltrametricDissimilarity.nonneg {d : ι → ι → ℝ} (hd : IsUltrametricDissimilarity d)
    (i j : ι) : 0 ≤ d i j := by
  have h := hd.triangle_max i j i
  rwa [hd.diag i, hd.symm j i, max_self] at h

/-- A map is a classical ultrametric dissimilarity iff it is a three-point ultrametric and all of
its entries are nonnegative. -/
theorem isUltrametricDissimilarity_iff_isThreePointUltrametric_and_nonneg {d : ι → ι → ℝ} :
    IsUltrametricDissimilarity d ↔ IsThreePointUltrametric d ∧ ∀ i j, 0 ≤ d i j := by
  refine ⟨fun hd ↦ ⟨hd.isThreePointUltrametric, hd.nonneg⟩, fun ⟨hd, hnn⟩ ↦
    ⟨hd.isDissimilarityMap, fun i j k ↦ ?_⟩⟩
  by_cases hik : i = k
  · subst hik; rw [hd.diag i]; exact (hnn i j).trans (le_max_left _ _)
  · by_cases hij : i = j
    · subst hij; exact le_max_right _ _
    · by_cases hjk : j = k
      · subst hjk; exact le_max_left _ _
      · exact hd.triangle_max_of_ne hij hik hjk

/-- If two sides of a triangle have unequal ultrametric dissimilarities, the third equals their
maximum. -/
theorem IsUltrametricDissimilarity.eq_max_of_ne {d : ι → ι → ℝ}
    (hd : IsUltrametricDissimilarity d) {i j k : ι} (hne : d i j ≠ d j k) :
    d i k = max (d i j) (d j k) := by
  by_cases hij : i = j
  · subst hij; rw [hd.diag i, max_eq_right (hd.nonneg i k)]
  · by_cases hjk : j = k
    · subst hjk; rw [hd.diag j, max_eq_left (hd.nonneg i j)]
    · by_cases hik : i = k
      · subst hik; exact absurd (hd.symm i j) hne
      · exact hd.isThreePointUltrametric.eq_max_of_ne hij hik hjk hne

/-- **Ultrametric Three-Point Condition**: a dissimilarity map is ultrametric iff for every triple
`i, j, k`, the maximum of `d i j`, `d i k`, and `d j k` is achieved at least twice. -/
theorem isUltrametricDissimilarity_iff_three_point {d : ι → ι → ℝ} :
    IsUltrametricDissimilarity d ↔
      IsDissimilarityMap d ∧
        ∀ i j k,
          (d i j = max (max (d i j) (d i k)) (d j k) ∧
            d i k = max (max (d i j) (d i k)) (d j k)) ∨
          (d i j = max (max (d i j) (d i k)) (d j k) ∧
            d j k = max (max (d i j) (d i k)) (d j k)) ∨
          (d i k = max (max (d i j) (d i k)) (d j k) ∧
            d j k = max (max (d i j) (d i k)) (d j k)) := by
  refine ⟨fun hd ↦ ⟨hd.isDissimilarityMap, fun i j k ↦ three_point_max_iff.mp
    ⟨hd.triangle_max i j k, ?_, ?_⟩⟩,
    fun ⟨hd, h3⟩ ↦ ⟨hd, fun i j k ↦ (three_point_max_iff.mpr (h3 i j k)).1⟩⟩
  · simpa [hd.symm j i] using hd.triangle_max j i k
  · simpa [hd.symm k j] using hd.triangle_max i k j

/-- Canonical `PseudoMetricSpace` on `ι` induced by any ultrametric dissimilarity map `d`. -/
@[instance_reducible]
noncomputable def IsUltrametricDissimilarity.toPseudoMetricSpace {d : ι → ι → ℝ}
    (hd : IsUltrametricDissimilarity d) : PseudoMetricSpace ι where
  dist := d
  dist_self := hd.diag
  dist_comm := hd.symm
  dist_triangle i j k :=
    (hd.triangle_max i j k).trans
      (max_le (le_add_of_nonneg_right (hd.nonneg j k)) (le_add_of_nonneg_left (hd.nonneg i j)))

theorem IsUltrametricDissimilarity.toPseudoMetricSpace_dist {d : ι → ι → ℝ}
    (hd : IsUltrametricDissimilarity d) (i j : ι) :
    @dist ι hd.toPseudoMetricSpace.toDist i j = d i j := by rfl

theorem IsUltrametricDissimilarity.toPseudoMetricSpace_isUltrametricDist {d : ι → ι → ℝ}
    (hd : IsUltrametricDissimilarity d) :
    @IsUltrametricDist ι hd.toPseudoMetricSpace.toDist :=
  @IsUltrametricDist.mk ι hd.toPseudoMetricSpace.toDist hd.triangle_max

/-- Canonical `MetricSpace` on `ι` induced by a strictly off-diagonal positive ultrametric
dissimilarity map `d`. -/
@[instance_reducible]
noncomputable def IsUltrametricDissimilarity.toMetricSpace {d : ι → ι → ℝ}
    (hd : IsUltrametricDissimilarity d) (hpos : ∀ i j, i ≠ j → 0 < d i j) :
    MetricSpace ι where
  dist := d
  dist_self := hd.diag
  dist_comm := hd.symm
  dist_triangle i j k :=
    (hd.triangle_max i j k).trans
      (max_le (le_add_of_nonneg_right (hd.nonneg j k)) (le_add_of_nonneg_left (hd.nonneg i j)))
  eq_of_dist_eq_zero {i j} h := by_contra fun hne ↦ (hpos i j hne).ne' h

theorem IsUltrametricDissimilarity.toMetricSpace_dist {d : ι → ι → ℝ}
    (hd : IsUltrametricDissimilarity d) (hpos : ∀ i j, i ≠ j → 0 < d i j) (i j : ι) :
    @dist ι (hd.toMetricSpace hpos).toDist i j = d i j := by rfl

theorem IsUltrametricDissimilarity.toMetricSpace_isUltrametricDist {d : ι → ι → ℝ}
    (hd : IsUltrametricDissimilarity d) (hpos : ∀ i j, i ≠ j → 0 < d i j) :
    @IsUltrametricDist ι (hd.toMetricSpace hpos).toDist :=
  @IsUltrametricDist.mk ι (hd.toMetricSpace hpos).toDist hd.triangle_max

/-- The distance of any Mathlib ultrametric pseudometric space is an ultrametric dissimilarity. -/
theorem isUltrametricDissimilarity_dist {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X] :
    IsUltrametricDissimilarity (dist : X → X → ℝ) :=
  ⟨⟨dist_self, dist_comm⟩, IsUltrametricDist.dist_triangle_max⟩

/-- Off-diagonal constant shift preserves classical ultrametricity when shifted entries remain
nonnegative. -/
theorem isUltrametricDissimilarity_add_offDiag [DecidableEq ι] {d : ι → ι → ℝ}
    (hd : IsUltrametricDissimilarity d) {c : ℝ} (hnn : ∀ i j, i ≠ j → 0 ≤ d i j + c) :
    IsUltrametricDissimilarity (fun i j ↦ if i = j then 0 else d i j + c) := by
  rw [isUltrametricDissimilarity_iff_isThreePointUltrametric_and_nonneg]
  refine ⟨isThreePointUltrametric_add_offDiag hd.isThreePointUltrametric c, fun i j ↦ ?_⟩
  by_cases hij : i = j <;> [simp [hij]; simpa [hij] using hnn i j hij]

/-- Nonnegative scalar multiplication preserves classical ultrametric dissimilarities. -/
theorem isUltrametricDissimilarity_smul {d : ι → ι → ℝ} (hd : IsUltrametricDissimilarity d)
    {c : ℝ} (hc : 0 ≤ c) : IsUltrametricDissimilarity (c • d) :=
  isUltrametricDissimilarity_iff_isThreePointUltrametric_and_nonneg.mpr
    ⟨isThreePointUltrametric_smul hd.isThreePointUltrametric hc,
      fun i j ↦ mul_nonneg hc (hd.nonneg i j)⟩

/-- Finite max-tropical linear combination (`Finset.sup'`) of ultrametric dissimilarities is a
classical ultrametric whenever all off-diagonal entries are nonnegative. -/
theorem isUltrametricDissimilarity_tropSup' {κ : Type*} [DecidableEq ι]
    (s : Finset κ) (hs : s.Nonempty) (c : κ → ℝ) (d : κ → ι → ι → ℝ)
    (hd : ∀ r ∈ s, IsUltrametricDissimilarity (d r))
    (hnn : ∀ i j, i ≠ j → 0 ≤ s.sup' hs fun r ↦ c r + d r i j) :
    IsUltrametricDissimilarity
      (fun i j ↦ if i = j then 0 else s.sup' hs fun r ↦ c r + d r i j) := by
  rw [isUltrametricDissimilarity_iff_isThreePointUltrametric_and_nonneg]
  refine ⟨isThreePointUltrametric_tropSup' s hs c d
    (fun r hr ↦ (hd r hr).isThreePointUltrametric), fun i j ↦ ?_⟩
  by_cases hij : i = j <;> [simp [hij]; simpa [hij] using hnn i j hij]

/-- Binary max-tropical convexity of classical ultrametric dissimilarities whenever off-diagonal
entries are nonnegative. -/
theorem isUltrametricDissimilarity_tropMax₂ [DecidableEq ι] {d₁ d₂ : ι → ι → ℝ}
    (hd₁ : IsUltrametricDissimilarity d₁) (hd₂ : IsUltrametricDissimilarity d₂)
    (a b : ℝ) (hnn : ∀ i j, i ≠ j → 0 ≤ max (a + d₁ i j) (b + d₂ i j)) :
    IsUltrametricDissimilarity
      (fun i j ↦ if i = j then 0 else max (a + d₁ i j) (b + d₂ i j)) := by
  rw [isUltrametricDissimilarity_iff_isThreePointUltrametric_and_nonneg]
  refine ⟨isThreePointUltrametric_tropMax₂ hd₁.isThreePointUltrametric
    hd₂.isThreePointUltrametric a b, fun i j ↦ ?_⟩
  by_cases hij : i = j <;> [simp [hij]; simpa [hij] using hnn i j hij]

/-- Finite min-tropical combinations on negated ultrametric dissimilarities preserve classical
ultrametricity whenever off-diagonal entries remain nonnegative. -/
theorem isUltrametricDissimilarity_tropMinNeg' {κ : Type*} [DecidableEq ι]
    (s : Finset κ) (hs : s.Nonempty) (c : κ → ℝ) (d : κ → ι → ι → ℝ)
    (hd : ∀ r ∈ s, IsUltrametricDissimilarity (d r))
    (hnn : ∀ i j, i ≠ j → 0 ≤ s.sup' hs fun r ↦ c r + d r i j) :
    IsUltrametricDissimilarity
      (fun i j ↦ if i = j then 0 else -(s.inf' hs fun r ↦ (-c r) + (-d r i j))) := by
  have hconv : (fun i j ↦ if i = j then 0 else -(s.inf' hs fun r ↦ (-c r) + (-d r i j))) =
      (fun i j ↦ if i = j then 0 else s.sup' hs fun r ↦ c r + d r i j) := by
    ext i j; split_ifs
    · rfl
    · refine le_antisymm (neg_le.mp (Finset.le_inf' hs _ fun r hr ↦ ?_))
        (Finset.sup'_le hs _ fun r hr ↦ ?_)
      · have := Finset.le_sup' (fun r' ↦ c r' + d r' i j) hr; linarith
      · have := Finset.inf'_le (fun r' ↦ -c r' + -d r' i j) hr; linarith
  rw [hconv]
  exact isUltrametricDissimilarity_tropSup' s hs c d hd hnn

/-- Rooted triple `ij|k` for a map `d`: `i, j, k` are pairwise distinct and
`d i j < d i k = d j k`. -/
def HasRootedTriple (d : ι → ι → ℝ) (i j k : ι) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ d i j < d i k ∧ d i k = d j k

theorem hasRootedTriple_def (d : ι → ι → ℝ) (i j k : ι) :
    HasRootedTriple d i j k = (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ d i j < d i k ∧ d i k = d j k) := by rfl

@[simp, grind =]
theorem hasRootedTriple_iff {d : ι → ι → ℝ} {i j k : ι} :
    HasRootedTriple d i j k ↔ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ d i j < d i k ∧ d i k = d j k := Iff.rfl

theorem HasRootedTriple.symm {d : ι → ι → ℝ} (hd : IsDissimilarityMap d) {i j k : ι}
    (h : HasRootedTriple d i j k) : HasRootedTriple d j i k :=
  ⟨h.1.symm, h.2.2.1, h.2.1, by rw [hd.symm j i, ← h.2.2.2.2]; exact h.2.2.2.1, h.2.2.2.2.symm⟩

/-- Rooted triples are invariant under any map agreeing up to a constant off-diagonal shift. -/
theorem hasRootedTriple_iff_of_offDiag_eq_add {d d' : ι → ι → ℝ} (c : ℝ)
    (h : ∀ a b, a ≠ b → d' a b = d a b + c) (i j k : ι) :
    HasRootedTriple d' i j k ↔ HasRootedTriple d i j k := by
  simp only [hasRootedTriple_iff]
  constructor <;> rintro ⟨hij, hik, hjk, hlt, heq⟩ <;>
    have h1 := h i j hij <;> have h2 := h i k hik <;> have h3 := h j k hjk <;>
    exact ⟨hij, hik, hjk, by linarith, by linarith⟩

/-- Rooted triples are invariant under `shiftDist`. -/
theorem hasRootedTriple_shiftDist [DecidableEq ι] (d : ι → ι → ℝ) (c : ℝ) (i j k : ι) :
    HasRootedTriple (shiftDist d c) i j k ↔ HasRootedTriple d i j k :=
  hasRootedTriple_iff_of_offDiag_eq_add c (fun _ _ hab ↦ shiftDist_of_ne d c hab) i j k

/-- Rooted triples are invariant under adding a constant `c` off the diagonal. -/
theorem hasRootedTriple_add_offDiag [DecidableEq ι] (d : ι → ι → ℝ) (c : ℝ) (i j k : ι) :
    HasRootedTriple (fun a b ↦ if a = b then 0 else d a b + c) i j k ↔
      HasRootedTriple d i j k :=
  hasRootedTriple_shiftDist d c i j k

/-- **Pareto property on max-tropical combinations**: if every summand `d r` (`r ∈ s`) displays
the rooted triple `ij|k`, then any map `dC` agreeing off-diagonally with the max-tropical
combination `s.sup' hs (fun r ↦ μ r + d r a b)` also displays `ij|k`. -/
theorem hasRootedTriple_of_offDiag_eq_tropSup'_of_forall {κ : Type*}
    (s : Finset κ) (hs : s.Nonempty) (μ : κ → ℝ) (d : κ → ι → ι → ℝ)
    {dC : ι → ι → ℝ} (hC : ∀ a b, a ≠ b → dC a b = s.sup' hs fun r ↦ μ r + d r a b)
    {i j k : ι} (hall : ∀ r ∈ s, HasRootedTriple (d r) i j k) :
    HasRootedTriple dC i j k := by
  have ⟨r₀, hr₀⟩ := hs
  obtain ⟨hij, hik, hjk, -, -⟩ := hall r₀ hr₀
  refine ⟨hij, hik, hjk, ?_, ?_⟩
  · rw [hC i j hij, hC i k hik]
    obtain ⟨r₁, hr₁, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun r ↦ μ r + d r i j)
    rw [hmax]
    have hlt₁ : μ r₁ + d r₁ i j < μ r₁ + d r₁ i k := by linarith [(hall r₁ hr₁).2.2.2.1]
    exact hlt₁.trans_le (Finset.le_sup' (fun r ↦ μ r + d r i k) hr₁)
  · rw [hC i k hik, hC j k hjk]
    exact Finset.sup'_congr hs rfl fun r hr ↦ by rw [(hall r hr).2.2.2.2]

/-- **Co-Pareto property on max-tropical combinations of three-point ultrametrics**: if a map `dC`
agreeing off-diagonally with `s.sup' hs (fun r ↦ μ r + d r a b)` displays the rooted triple `ij|k`,
and each `d r` (`r ∈ s`) is a three-point ultrametric, then at least one summand `d r` (`r ∈ s`)
displays `ij|k`. -/
theorem exists_hasRootedTriple_of_offDiag_eq_tropSup' {κ : Type*}
    (s : Finset κ) (hs : s.Nonempty) (μ : κ → ℝ) (d : κ → ι → ι → ℝ)
    (hd : ∀ r ∈ s, IsThreePointUltrametric (d r))
    {dC : ι → ι → ℝ} (hC : ∀ a b, a ≠ b → dC a b = s.sup' hs fun r ↦ μ r + d r a b)
    {i j k : ι} (h : HasRootedTriple dC i j k) :
    ∃ r ∈ s, HasRootedTriple (d r) i j k := by
  obtain ⟨hij, hik, hjk, hlt, heq⟩ := h
  obtain ⟨r₁, hr₁, hmax_ik⟩ := Finset.exists_mem_eq_sup' hs (fun r ↦ μ r + d r i k)
  have hij_le : μ r₁ + d r₁ i j ≤ dC i j :=
    (hC i j hij).symm ▸ Finset.le_sup' (fun r ↦ μ r + d r i j) hr₁
  have hjk_le : μ r₁ + d r₁ j k ≤ dC j k :=
    (hC j k hjk).symm ▸ Finset.le_sup' (fun r ↦ μ r + d r j k) hr₁
  have hik_eq : dC i k = μ r₁ + d r₁ i k := by rw [hC i k hik, hmax_ik]
  have hij_lt : d r₁ i j < d r₁ i k := by linarith
  have hik_le_jk : d r₁ i k ≤ d r₁ j k :=
    (le_max_iff.mp ((hd r₁ hr₁).triangle_max_of_ne hij hik hjk)).resolve_left (not_le.mpr hij_lt)
  exact ⟨r₁, hr₁, hij, hik, hjk, hij_lt, by linarith⟩

private lemma hasRootedTriple_of_open_segment_ultrametric [DecidableEq ι]
    {d₀ d₁ : ι → ι → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hseg : ∀ t ∈ Set.Ioo (-ε) (1 + ε),
      IsThreePointUltrametric
        (fun a b ↦ if a = b then 0 else (1 - t) * d₀ a b + t * d₁ a b))
    {i j k : ι} (h₀ : HasRootedTriple d₀ i j k) :
    HasRootedTriple d₁ i j k := by
  obtain ⟨hij, hik, hjk, hlt₀, heq₀⟩ := h₀
  have hd₁_eq : d₁ i k = d₁ j k := by
    let δ : ℝ := d₀ i k - d₀ i j
    have hδ : 0 < δ := sub_pos.mpr hlt₀
    let M : ℝ := max 1 |δ - (d₁ i k - d₁ i j)|
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let t₁ : ℝ := min (ε / 2) (min (1 / 2) (δ / (2 * M)))
    have ht₁_pos : 0 < t₁ :=
      lt_min (half_pos hε) (lt_min (by norm_num) (div_pos hδ (by positivity)))
    have ht₁_mem : t₁ ∈ Set.Ioo (-ε) (1 + ε) :=
      ⟨by linarith [min_le_left (ε / 2) (min (1 / 2) (δ / (2 * M)))],
        by linarith [(min_le_right (ε / 2) _).trans (min_le_left (1 / 2) (δ / (2 * M)))]⟩
    have hlt_t₁ : (1 - t₁) * d₀ i j + t₁ * d₁ i j < (1 - t₁) * d₀ i k + t₁ * d₁ i k := by
      have hmul : t₁ * (δ - (d₁ i k - d₁ i j)) ≤ (δ / (2 * M)) * M :=
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_max_right _ _)) ht₁_pos.le).trans
          (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hM_pos.le)
      have hsimp : (δ / (2 * M)) * M = δ / 2 := by field_simp
      dsimp only [δ] at hmul hsimp; linarith
    have hu₁ := hseg t₁ ht₁_mem
    have htri₁ := hu₁.triangle_max_of_ne hij hik hjk
    have htri₂ := hu₁.triangle_max_of_ne hij.symm hjk hik
    have hsymm := hu₁.symm j i
    simp only [hik, hij, hij.symm, hjk, ↓reduceIte] at htri₁ htri₂ hsymm
    rw [hsymm] at htri₂
    have hik_le_jk := (le_max_iff.mp htri₁).resolve_left (not_le.mpr hlt_t₁)
    have heq_t₁ := le_antisymm hik_le_jk
      ((le_max_iff.mp htri₂).resolve_left (not_le.mpr (lt_of_lt_of_le hlt_t₁ hik_le_jk)))
    rw [heq₀] at heq_t₁
    exact mul_left_cancel₀ ht₁_pos.ne' (by linarith)
  refine ⟨hij, hik, hjk, ?_, hd₁_eq⟩
  by_contra hnot_lt
  have hδ₀ : 0 < d₀ i k - d₀ i j := sub_pos.mpr hlt₀
  have hS : 0 < (d₀ i k - d₀ i j) + (d₁ i j - d₁ i k) :=
    add_pos_of_pos_of_nonneg hδ₀ (sub_nonneg.mpr (not_lt.mp hnot_lt))
  let S : ℝ := (d₀ i k - d₀ i j) + (d₁ i j - d₁ i k)
  let t₂ : ℝ := (d₀ i k - d₀ i j) / S + ε / 2
  have htstar_pos : 0 < (d₀ i k - d₀ i j) / S := div_pos hδ₀ hS
  have htstar_le1 : (d₀ i k - d₀ i j) / S ≤ 1 := (div_le_one hS).mpr (by linarith)
  have ht₂_mem : t₂ ∈ Set.Ioo (-ε) (1 + ε) := by dsimp only [t₂]; exact ⟨by linarith, by linarith⟩
  have hgt_t₂ : (1 - t₂) * d₀ i k + t₂ * d₁ i k < (1 - t₂) * d₀ i j + t₂ * d₁ i j := by
    have hmul : ((d₀ i k - d₀ i j) / S) * S = d₀ i k - d₀ i j := div_mul_cancel₀ _ hS.ne'
    have hdiff : ((1 - t₂) * d₀ i j + t₂ * d₁ i j) - ((1 - t₂) * d₀ i k + t₂ * d₁ i k) =
        ((d₀ i k - d₀ i j) / S) * S + (ε / 2) * S - (d₀ i k - d₀ i j) := by
      dsimp only [t₂, S]; ring
    have : 0 < (ε / 2) * S := mul_pos (half_pos hε) hS
    linarith
  have hu₂ := hseg t₂ ht₂_mem
  have htri := hu₂.triangle_max_of_ne hik hij hjk.symm
  have hsymm := hu₂.symm k j
  simp only [hik, hij, hjk, hjk.symm, ↓reduceIte] at htri hsymm
  rw [hsymm, ← heq₀, ← hd₁_eq, max_self] at htri
  linarith

/-- **Open-segment constancy of rooted triples**: if every affine combination
`(1 - t) * d₀ + t * d₁` (zeroed on the diagonal) for `t ∈ (-ε, 1 + ε)` (`ε > 0`) is a three-point
ultrametric, then `d₀` and `d₁` induce the exact same rooted triples. -/
theorem hasRootedTriple_iff_of_open_segment_ultrametric [DecidableEq ι]
    {d₀ d₁ : ι → ι → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hseg : ∀ t ∈ Set.Ioo (-ε) (1 + ε),
      IsThreePointUltrametric
        (fun a b ↦ if a = b then 0 else (1 - t) * d₀ a b + t * d₁ a b))
    (i j k : ι) : HasRootedTriple d₀ i j k ↔ HasRootedTriple d₁ i j k := by
  refine ⟨hasRootedTriple_of_open_segment_ultrametric hε hseg,
    hasRootedTriple_of_open_segment_ultrametric hε fun t ht ↦ ?_⟩
  have heq : (fun a b ↦ if a = b then 0 else (1 - t) * d₁ a b + t * d₀ a b) =
      (fun a b ↦ if a = b then 0 else (1 - (1 - t)) * d₀ a b + (1 - t) * d₁ a b) := by
    ext a b; split_ifs <;> ring
  exact heq ▸ hseg (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **Intrinsic-interior constancy of rooted triples (affine form)**: on any convex subset `C` of
a real normed space `E`, if an affine map `D : E →ᵃ[ℝ] (ι → ι → ℝ)` sends every `z ∈ C` to a
three-point ultrametric off the diagonal, then all points in `intrinsicInterior ℝ C` induce the
exact same rooted triples. -/
theorem hasRootedTriple_iff_of_mem_intrinsicInterior_affine {E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C)
    (D : E →ᵃ[ℝ] (ι → ι → ℝ))
    (hultra : ∀ z ∈ C, IsThreePointUltrametric (fun a b ↦ if a = b then 0 else D z a b))
    {x y : E} (hx : x ∈ intrinsicInterior ℝ C) (hy : y ∈ intrinsicInterior ℝ C) (i j k : ι) :
    HasRootedTriple (D x) i j k ↔ HasRootedTriple (D y) i j k := by
  have hxC : x ∈ C := intrinsicInterior_subset hx
  have hyC : y ∈ C := intrinsicInterior_subset hy
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
    (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx
      (direction_affineSpan ℝ C ▸ vsub_mem_vectorSpan ℝ hxC hyC))
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp
    (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy
      (direction_affineSpan ℝ C ▸ vsub_mem_vectorSpan ℝ hyC hxC))
  have hmin : 0 < min r₁ r₂ := lt_min hr₁_pos hr₂_pos
  refine hasRootedTriple_iff_of_open_segment_ultrametric (half_pos hmin) (fun t ht ↦ ?_) i j k
  have hmem : AffineMap.lineMap x y t ∈ C := by
    rw [AffineMap.lineMap_apply_module']
    by_cases ht0 : t ≤ 0
    · rw [show t • (y - x) + x = x + (-t) • (x - y) by module]
      refine hr₁ (y := -t) ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
      linarith [(half_lt_self hmin).trans_le (min_le_left _ _), ht.1]
    · by_cases ht1 : t ≤ 1
      · rw [show t • (y - x) + x = (1 - t) • x + t • y by module]
        exact hC hxC hyC (by linarith) (by linarith) (by ring)
      · rw [show t • (y - x) + x = y + (t - 1) • (y - x) by module]
        refine hr₂ (y := t - 1) ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
        linarith [(half_lt_self hmin).trans_le (min_le_right _ _), ht.2]
  have hD : (fun a b ↦ if a = b then 0 else (1 - t) * D x a b + t * D y a b) =
      (fun a b ↦ if a = b then 0 else D (AffineMap.lineMap x y t) a b) := by
    ext a b; rw [D.apply_lineMap, AffineMap.lineMap_apply_module']
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  exact hD ▸ hultra _ hmem

/-- **Intrinsic-interior constancy of rooted triples**: on any convex subset `C` of a real normed
space `E`, if a linear map `D : E →ₗ[ℝ] (ι → ι → ℝ)` sends every `z ∈ C` to a three-point
ultrametric off the diagonal, then all points in `intrinsicInterior ℝ C` induce the exact same
rooted triples. -/
theorem hasRootedTriple_iff_of_mem_intrinsicInterior {E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C)
    (D : E →ₗ[ℝ] (ι → ι → ℝ))
    (hultra : ∀ z ∈ C, IsThreePointUltrametric (fun a b ↦ if a = b then 0 else D z a b))
    {x y : E} (hx : x ∈ intrinsicInterior ℝ C) (hy : y ∈ intrinsicInterior ℝ C) (i j k : ι) :
    HasRootedTriple (D x) i j k ↔ HasRootedTriple (D y) i j k :=
  hasRootedTriple_iff_of_mem_intrinsicInterior_affine hC D.toAffineMap hultra hx hy i j k

end Dissimilarity

/-! ### 2. Rooted Unweighted Phylogenetic Trees and Equidistant Trees -/

section PhylogeneticTrees

/-- A finite rooted unweighted phylogenetic `ι`-tree: a finite tree `(V, E)` with a
distinguished root, an injective leaf-labeling `ι ↪ V` covering all non-root vertices of degree
at most `1`, no non-root vertices of degree `2`, and root degree not equal to `1`. -/
structure PhylogeneticTreeGraph (ι : Type u) (V : Type v) where
  /-- Underlying simple graph on vertices `V`. -/
  graph : SimpleGraph V
  /-- `graph` is a tree. -/
  isTree : graph.IsTree
  /-- `V` is finite. -/
  finite_verts : Finite V
  /-- Distinguished root vertex. -/
  root : V
  /-- Injective taxon-to-leaf map. -/
  leaf : ι ↪ V
  /-- Every labeled leaf has degree at most `1`. -/
  leaf_ncard_le_one : ∀ i : ι, (graph.neighborSet (leaf i)).ncard ≤ 1
  /-- No non-root vertex has degree `2`. -/
  no_nonroot_ncard_two : ∀ v : V, v ≠ root → (graph.neighborSet v).ncard ≠ 2
  /-- Every non-root vertex of degree at most `1` is a labeled leaf. -/
  leaves_cover_ncard_le_one :
    ∀ v : V, v ≠ root → (graph.neighborSet v).ncard ≤ 1 → v ∈ Set.range leaf
  /-- The root cannot have degree `1`. -/
  root_ncard_ne_one : (graph.neighborSet root).ncard ≠ 1

/-- Label- and root-preserving graph isomorphism between two rooted phylogenetic `ι`-trees. -/
@[ext]
structure PhylogeneticTreeGraph.Iso {ι : Type u} {V₁ : Type v} {V₂ : Type w}
    (T₁ : PhylogeneticTreeGraph ι V₁) (T₂ : PhylogeneticTreeGraph ι V₂) where
  /-- Underlying simple graph isomorphism. -/
  graphIso : T₁.graph ≃g T₂.graph
  /-- Preservation of the distinguished root. -/
  map_root : graphIso T₁.root = T₂.root
  /-- Preservation of the leaf labeling. -/
  map_leaf : ∀ i : ι, graphIso (T₁.leaf i) = T₂.leaf i

namespace PhylogeneticTreeGraph

section Basic

variable {ι : Type u} {V : Type v} {V₁ : Type v} {V₂ : Type w}

/-- The identity isomorphism on a phylogenetic tree graph. -/
@[expose] def Iso.refl (T : PhylogeneticTreeGraph ι V) : T.Iso T where
  graphIso := SimpleGraph.Iso.refl; map_root := rfl; map_leaf _ := rfl

/-- The inverse of a phylogenetic tree graph isomorphism. -/
@[expose] def Iso.symm {T₁ : PhylogeneticTreeGraph ι V₁} {T₂ : PhylogeneticTreeGraph ι V₂}
    (e : T₁.Iso T₂) : T₂.Iso T₁ where
  graphIso := e.graphIso.symm
  map_root := e.graphIso.symm_apply_eq.mpr e.map_root.symm
  map_leaf i := e.graphIso.symm_apply_eq.mpr (e.map_leaf i).symm

/-- Composition of phylogenetic tree graph isomorphisms. -/
@[expose] def Iso.trans {V₃ : Type*} {T₁ : PhylogeneticTreeGraph ι V₁}
    {T₂ : PhylogeneticTreeGraph ι V₂} {T₃ : PhylogeneticTreeGraph ι V₃}
    (e₁ : T₁.Iso T₂) (e₂ : T₂.Iso T₃) : T₁.Iso T₃ where
  graphIso := e₁.graphIso.trans e₂.graphIso
  map_root := by simp [e₁.map_root, e₂.map_root]
  map_leaf i := by simp [e₁.map_leaf i, e₂.map_leaf i]

theorem finite_taxa (T : PhylogeneticTreeGraph ι V) : Finite ι :=
  have := T.finite_verts; Finite.of_injective T.leaf T.leaf.injective

theorem nonempty_verts (T : PhylogeneticTreeGraph ι V) : Nonempty V :=
  T.isTree.connected.nonempty

theorem leaf_degree_le_one (T : PhylogeneticTreeGraph ι V) (i : ι)
    [Fintype (T.graph.neighborSet (T.leaf i))] : T.graph.degree (T.leaf i) ≤ 1 := by
  simpa [SimpleGraph.ncard_neighborSet] using T.leaf_ncard_le_one i

theorem no_nonroot_deg_two (T : PhylogeneticTreeGraph ι V) {v : V}
    [Fintype (T.graph.neighborSet v)] (hv : v ≠ T.root) : T.graph.degree v ≠ 2 := by
  simpa [SimpleGraph.ncard_neighborSet] using T.no_nonroot_ncard_two v hv

theorem leaves_cover_deg_le_one (T : PhylogeneticTreeGraph ι V) {v : V}
    [Fintype (T.graph.neighborSet v)] (hv : v ≠ T.root)
    (hdeg : T.graph.degree v ≤ 1) : v ∈ Set.range T.leaf :=
  T.leaves_cover_ncard_le_one v hv (by simpa [SimpleGraph.ncard_neighborSet] using hdeg)

/-- When at least two taxa exist, the root has at least two neighbors. -/
theorem root_ncard_ge_two (T : PhylogeneticTreeGraph ι V) (hcard : 2 ≤ Nat.card ι) :
    2 ≤ (T.graph.neighborSet T.root).ncard := by
  classical
  have := T.finite_verts; have := T.finite_taxa
  have := Fintype.ofFinite V; have := Fintype.ofFinite ι
  have hnt_ι : Nontrivial ι := by
    rw [Nat.card_eq_fintype_card] at hcard
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnt_V : Nontrivial V := T.leaf.injective.nontrivial
  obtain ⟨w, hw⟩ := exists_ne T.root
  obtain ⟨p, _⟩ := T.isTree.connected.exists_isPath T.root w
  have hpos : 0 < (T.graph.neighborSet T.root).ncard := by
    rw [SimpleGraph.ncard_neighborSet]
    exact (p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hw.symm)).degree_pos_left
  have := T.root_ncard_ne_one; omega

theorem root_degree_ge_two (T : PhylogeneticTreeGraph ι V) [Fintype ι]
    [Fintype (T.graph.neighborSet T.root)] (hcard : 2 ≤ Fintype.card ι) :
    2 ≤ T.graph.degree T.root := by
  simpa [SimpleGraph.ncard_neighborSet] using
    T.root_ncard_ge_two (by simpa [Nat.card_eq_fintype_card] using hcard)

theorem leaf_ne_root (T : PhylogeneticTreeGraph ι V) (hcard : 2 ≤ Nat.card ι) (i : ι) :
    T.leaf i ≠ T.root := fun heq ↦ by
  have h1 := T.leaf_ncard_le_one i; have h2 := T.root_ncard_ge_two hcard; rw [heq] at h1; omega

/-- If the taxon set is subsingleton, then the vertex set is subsingleton. -/
theorem subsingleton_of_subsingleton_taxa (T : PhylogeneticTreeGraph ι V) [Subsingleton ι] :
    Subsingleton V := by
  by_contra hnot
  rw [not_subsingleton_iff_nontrivial] at hnot
  have := T.finite_verts; have : Finite T.graph.edgeSet := Subtype.finite
  classical
  have : T.graph.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  obtain ⟨u, v, huv, hdu, hdv⟩ := T.isTree.exists_ne_and_degree_eq_one
  have hu : u ≠ T.root := fun h ↦
    T.root_ncard_ne_one (by rwa [h, ← SimpleGraph.ncard_neighborSet] at hdu)
  have hv : v ≠ T.root := fun h ↦
    T.root_ncard_ne_one (by rwa [h, ← SimpleGraph.ncard_neighborSet] at hdv)
  obtain ⟨i, hi⟩ := T.leaves_cover_deg_le_one hu hdu.le
  obtain ⟨j, hj⟩ := T.leaves_cover_deg_le_one hv hdv.le
  exact huv ((Subsingleton.elim i j ▸ hi).symm.trans hj)

end Basic

section ConfluentAndClades

variable {ι : Type u} {V : Type v}

private lemma isAncestor_of_isAncestor_of_dist_le {G : SimpleGraph V} (hG : G.IsTree)
    {o u₁ u₂ v : V} (h₁ : hG.IsAncestor o u₁ v) (h₂ : hG.IsAncestor o u₂ v)
    (hle : G.dist o u₁ ≤ G.dist o u₂) : hG.IsAncestor o u₁ u₂ := by
  have hlen₁ := hG.uniquePath_length_eq_dist o u₁
  have hlen₂ := hG.uniquePath_length_eq_dist o u₂
  have hget₁ : (hG.uniquePath o v).getVert (G.dist o u₁) = u₁ := by
    rw [← hG.uniquePath_append_of_mem_support h₁, SimpleGraph.Walk.getVert_append]; simp [hlen₁]
  have hget₂ : (hG.uniquePath o v).getVert (G.dist o u₁) =
      (hG.uniquePath o u₂).getVert (G.dist o u₁) := by
    rw [← hG.uniquePath_append_of_mem_support h₂, SimpleGraph.Walk.getVert_append]
    simp only [hlen₂]; split_ifs with hlt
    · rfl
    · simp [show G.dist o u₁ = G.dist o u₂ by omega, ← hlen₂]
  rw [hG.isAncestor_def, ← hget₁, hget₂]
  exact (hG.uniquePath o u₂).getVert_mem_support _

/-- Any two ancestors of a common vertex `v` in a rooted tree are linearly ordered by the ancestor
relation. -/
theorem isAncestor_linear_of_isAncestor {G : SimpleGraph V} (hG : G.IsTree)
    {o u₁ u₂ v : V} (h₁ : hG.IsAncestor o u₁ v) (h₂ : hG.IsAncestor o u₂ v) :
    hG.IsAncestor o u₁ u₂ ∨ hG.IsAncestor o u₂ u₁ :=
  (le_total (G.dist o u₁) (G.dist o u₂)).imp
    (isAncestor_of_isAncestor_of_dist_le hG h₁ h₂)
    (isAncestor_of_isAncestor_of_dist_le hG h₂ h₁)

private lemma existsUnique_confluent {G : SimpleGraph V} (hG : G.IsTree) (o v w : V) :
    ∃! c : V, ∀ u : V, hG.IsAncestor o u c ↔ hG.IsAncestor o u v ∧ hG.IsAncestor o u w := by
  classical
  let s : Finset V := hG.ancestorFinset o v ∩ hG.ancestorFinset o w
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image s (G.dist o) ⟨o, by simp [s]⟩
  have hcv : hG.IsAncestor o c v := by simpa [s] using (Finset.mem_inter.mp hc).1
  have hcw : hG.IsAncestor o c w := by simpa [s] using (Finset.mem_inter.mp hc).2
  refine ⟨c, fun u ↦ ⟨fun huc ↦ ⟨hG.isAncestor_trans huc hcv, hG.isAncestor_trans huc hcw⟩,
    fun ⟨huv, huw⟩ ↦ isAncestor_of_isAncestor_of_dist_le hG huv hcv
      (hmax u (by simp [s, huv, huw]))⟩, fun c' hc' ↦ ?_⟩
  have hboth := (hc' c').mp (hG.isAncestor_refl o c')
  exact hG.isAncestor_antisymm
    (isAncestor_of_isAncestor_of_dist_le hG hboth.1 hcv (hmax c' (by simp [s, hboth.1, hboth.2])))
    ((hc' c).mpr ⟨hcv, hcw⟩)

/-- Least common ancestor of two leaves `i` and `j` in a rooted phylogenetic tree `T`. -/
noncomputable def lca (T : PhylogeneticTreeGraph ι V) (i j : ι) : V :=
  Classical.choose (existsUnique_confluent T.isTree T.root (T.leaf i) (T.leaf j))

/-- Universal ancestor property characterizing `T.lca i j`. -/
theorem isAncestor_lca_iff_isAncestor (T : PhylogeneticTreeGraph ι V) {u : V} {i j : ι} :
    T.isTree.IsAncestor T.root u (T.lca i j) ↔
      T.isTree.IsAncestor T.root u (T.leaf i) ∧ T.isTree.IsAncestor T.root u (T.leaf j) :=
  (Classical.choose_spec (existsUnique_confluent T.isTree T.root (T.leaf i) (T.leaf j))).1 u

/-- Universal property of `T.lca i j` expressed via tree graph distances. -/
theorem dist_lca_iff (T : PhylogeneticTreeGraph ι V) (u : V) (i j : ι) :
    T.graph.dist T.root u + T.graph.dist u (T.lca i j) = T.graph.dist T.root (T.lca i j) ↔
      T.graph.dist T.root u + T.graph.dist u (T.leaf i) = T.graph.dist T.root (T.leaf i) ∧
        T.graph.dist T.root u + T.graph.dist u (T.leaf j) = T.graph.dist T.root (T.leaf j) := by
  simp only [← T.isTree.isAncestor_iff_dist_add_dist_eq]; exact isAncestor_lca_iff_isAncestor T

private lemma lca_eq_of_forall_isAncestor (T : PhylogeneticTreeGraph ι V) {i j : ι} {c : V}
    (hc : ∀ u : V, T.isTree.IsAncestor T.root u c ↔
      T.isTree.IsAncestor T.root u (T.leaf i) ∧ T.isTree.IsAncestor T.root u (T.leaf j)) :
    T.lca i j = c :=
  ((Classical.choose_spec
    (existsUnique_confluent T.isTree T.root (T.leaf i) (T.leaf j))).2 c hc).symm

theorem lca_comm (T : PhylogeneticTreeGraph ι V) (i j : ι) : T.lca i j = T.lca j i :=
  lca_eq_of_forall_isAncestor T fun _ ↦ by rw [isAncestor_lca_iff_isAncestor, and_comm]

@[simp, grind =]
theorem lca_self (T : PhylogeneticTreeGraph ι V) (i : ι) : T.lca i i = T.leaf i :=
  lca_eq_of_forall_isAncestor T fun _ ↦ by simp

theorem lca_isAncestor_left (T : PhylogeneticTreeGraph ι V) (i j : ι) :
    T.isTree.IsAncestor T.root (T.lca i j) (T.leaf i) :=
  ((isAncestor_lca_iff_isAncestor T).mp (T.isTree.isAncestor_refl T.root (T.lca i j))).1

theorem lca_isAncestor_right (T : PhylogeneticTreeGraph ι V) (i j : ι) :
    T.isTree.IsAncestor T.root (T.lca i j) (T.leaf j) :=
  ((isAncestor_lca_iff_isAncestor T).mp (T.isTree.isAncestor_refl T.root (T.lca i j))).2

/-- Any strict descendant `v` of `u` in a rooted tree lies in the subtree of some child `c` of
`u`. -/
theorem exists_child_of_isAncestor_ne {G : SimpleGraph V} (hG : G.IsTree) {o u v : V}
    (huv : hG.IsAncestor o u v) (hne : u ≠ v) :
    ∃ c : V, hG.IsChild o u c ∧ hG.IsAncestor o c v := by
  obtain ⟨c, ⟨huc, hcv⟩, -⟩ :=
    (hG.mem_sector_ne_iff_existsUnique_child (o := o) (u := u) (v := v)).mp ⟨huv, hne.symm⟩
  exact ⟨c, huc, hcv⟩

/-- No labeled leaf in a phylogenetic tree graph has a strict descendant. -/
theorem leaf_not_isAncestor_ne (T : PhylogeneticTreeGraph ι V) (k : ι) {v : V}
    (hkv : T.isTree.IsAncestor T.root (T.leaf k) v) : v = T.leaf k := by
  by_contra hne
  have := T.finite_verts; have := T.finite_taxa
  have := Fintype.ofFinite V; have := Fintype.ofFinite ι
  have hcard : 2 ≤ Fintype.card ι := by
    by_contra hle
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have := T.subsingleton_of_subsingleton_taxa
    exact hne (Subsingleton.elim v (T.leaf k))
  have hp := T.isTree.isChild_treeParent
    (T.leaf_ne_root (by simpa [Nat.card_eq_fintype_card] using hcard) k)
  obtain ⟨c, hc, -⟩ := exists_child_of_isAncestor_ne T.isTree hkv (Ne.symm hne)
  have hpc_ne : T.isTree.treeParent T.root (T.leaf k) ≠ c := fun heq ↦ by
    have h1 := hp.vertexLength_eq; have h2 := hc.vertexLength_eq; rw [heq] at h1; omega
  classical
  have : Fintype (T.graph.neighborSet (T.leaf k)) := Fintype.ofFinite _
  have hle1 := T.leaf_degree_le_one k
  have h2le : 2 ≤ (T.graph.neighborFinset (T.leaf k)).card :=
    Finset.one_lt_card.mpr ⟨_, by simpa using hp.adj.symm, _, by simpa using hc.adj, hpc_ne⟩
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h2le; omega

/-- For distinct taxa `i ≠ j`, their least common ancestor `T.lca i j` is an internal vertex. -/
theorem lca_notMem_range_leaf_of_ne (T : PhylogeneticTreeGraph ι V) {i j : ι} (hij : i ≠ j) :
    T.lca i j ∉ Set.range T.leaf := by
  rintro ⟨k, hk⟩
  exact hij ((T.leaf.injective (T.leaf_not_isAncestor_ne k (hk ▸ T.lca_isAncestor_left i j))).trans
    (T.leaf.injective (T.leaf_not_isAncestor_ne k (hk ▸ T.lca_isAncestor_right i j))).symm)

/-- On a nontrivial taxon set, every internal (non-leaf) vertex of `T` has at least two distinct
children. -/
theorem exists_two_children_of_nonleaf (T : PhylogeneticTreeGraph ι V) [Nontrivial ι]
    {u : V} (hu_leaf : u ∉ Set.range T.leaf) :
    ∃ c₁ c₂ : V, T.isTree.IsChild T.root u c₁ ∧ T.isTree.IsChild T.root u c₂ ∧ c₁ ≠ c₂ := by
  have := T.finite_verts; have := T.finite_taxa
  have := Fintype.ofFinite V; have := Fintype.ofFinite ι
  classical
  have : ∀ x : V, Fintype (T.graph.neighborSet x) := fun _ ↦ Fintype.ofFinite _
  by_cases hu : u = T.root
  · subst hu
    have h2 : 2 ≤ (T.graph.neighborFinset T.root).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.ncard_neighborSet]
      exact T.root_ncard_ge_two
        (by simpa [Nat.card_eq_fintype_card] using Nat.succ_le_of_lt Fintype.one_lt_card)
    obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (T.graph.neighborFinset T.root).card)
    exact ⟨c₁, c₂, ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hc₁, T.isTree.isAncestor_root _ _⟩,
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hc₂, T.isTree.isAncestor_root _ _⟩, hne⟩
  · have hpar := T.isTree.isChild_treeParent hu
    have hdeg_ge2 : 2 ≤ (T.graph.neighborFinset u).card := by
      by_contra hlt
      exact hu_leaf (T.leaves_cover_deg_le_one hu (by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; omega))
    have hne2 : (T.graph.neighborFinset u).card ≠ 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.ncard_neighborSet]
      exact T.no_nonroot_ncard_two u hu
    let s := (T.graph.neighborFinset u).erase (T.isTree.treeParent T.root u)
    have hmem_p : T.isTree.treeParent T.root u ∈ T.graph.neighborFinset u := by
      simpa using hpar.adj.symm
    obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp
      (by rw [Finset.card_erase_of_mem hmem_p]; omega : 1 < s.card)
    have to_child : ∀ {c}, c ∈ s → T.isTree.IsChild T.root u c := fun {c} hc ↦
      ((T.isTree.adj_iff_isChild_or_isChild (o := T.root)).mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hc).2)).resolve_right
        fun hup ↦ (Finset.mem_erase.mp hc).1 (T.isTree.isAncestor_treeParent_of_isChild hup).symm
    exact ⟨c₁, c₂, to_child hc₁, to_child hc₂, hne⟩

/-- When `ι` is nonempty, every vertex `v` of `T` is an ancestor of at least one labeled leaf. -/
theorem exists_leaf_isAncestor [Nonempty ι] (T : PhylogeneticTreeGraph ι V) (v : V) :
    ∃ i : ι, T.isTree.IsAncestor T.root v (T.leaf i) := by
  have := T.finite_verts; have := Fintype.ofFinite V
  classical
  have : ∀ x : V, Fintype (T.graph.neighborSet x) := fun _ ↦ Fintype.ofFinite _
  let S : Finset V := Finset.univ.filter fun w ↦ T.isTree.IsAncestor T.root v w
  obtain ⟨w, hwS, hwmax⟩ := Finset.exists_max_image S (T.graph.dist T.root)
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, T.isTree.isAncestor_refl T.root v⟩⟩
  have hvw : T.isTree.IsAncestor T.root v w := (Finset.mem_filter.mp hwS).2
  have hno_child : ∀ c : V, ¬ T.isTree.IsChild T.root w c := fun c hc ↦ by
    have hle := hwmax c (Finset.mem_filter.mpr ⟨Finset.mem_univ c,
      T.isTree.isAncestor_trans hvw hc.isAncestor⟩)
    have hlt := hc.vertexLength_eq
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlt; omega
  by_cases hw_root : w = T.root
  · subst hw_root
    have hsub : Subsingleton V := by
      by_contra hnt
      obtain ⟨x, hx⟩ := @exists_ne V (not_subsingleton_iff_nontrivial.mp hnt) T.root
      obtain ⟨p, _⟩ := T.isTree.connected.exists_isPath T.root x
      exact hno_child _ ⟨p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hx.symm),
        T.isTree.isAncestor_root _ _⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, (Subsingleton.elim v (T.leaf i)) ▸ T.isTree.isAncestor_refl T.root v⟩
  · have hdeg1 : (T.graph.neighborSet w).ncard ≤ 1 := by
      rw [SimpleGraph.ncard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      have get_par : ∀ {x}, x ∈ T.graph.neighborFinset w → T.isTree.IsChild T.root x w := fun hx ↦
        ((T.isTree.adj_iff_isChild_or_isChild (o := T.root)).mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)).resolve_left (hno_child _)
      exact (get_par ha).unique_parent (get_par hb)
    obtain ⟨i, hi⟩ := T.leaves_cover_ncard_le_one w hw_root hdeg1
    exact ⟨i, hi ▸ hvw⟩

/-- The clade (leaf descendant set) of a vertex `v` in a rooted phylogenetic tree `T`. -/
noncomputable def cladeOf [Fintype ι] (T : PhylogeneticTreeGraph ι V) (v : V) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦
    T.graph.dist T.root v + T.graph.dist v (T.leaf i) = T.graph.dist T.root (T.leaf i)

theorem cladeOf_def [Fintype ι] (T : PhylogeneticTreeGraph ι V) (v : V)
    [DecidablePred fun i ↦
      T.graph.dist T.root v + T.graph.dist v (T.leaf i) = T.graph.dist T.root (T.leaf i)] :
    T.cladeOf v = Finset.univ.filter (fun i ↦
      T.graph.dist T.root v + T.graph.dist v (T.leaf i) = T.graph.dist T.root (T.leaf i)) := by
  classical ext i; simp [cladeOf]

@[simp, grind =]
theorem mem_cladeOf_iff [Fintype ι] (T : PhylogeneticTreeGraph ι V) {v : V} {i : ι} :
    i ∈ T.cladeOf v ↔
      T.graph.dist T.root v + T.graph.dist v (T.leaf i) = T.graph.dist T.root (T.leaf i) := by
  classical simp [cladeOf]

/-- Membership in `T.cladeOf v` is equivalent to `v` being an ancestor of `T.leaf i`. -/
theorem mem_cladeOf_iff_isAncestor [Fintype ι] (T : PhylogeneticTreeGraph ι V) {v : V}
    {i : ι} : i ∈ T.cladeOf v ↔ T.isTree.IsAncestor T.root v (T.leaf i) := by
  rw [mem_cladeOf_iff, T.isTree.isAncestor_iff_dist_add_dist_eq]

/-- A taxon `i` belongs to `T.cladeOf v` iff `v` lies on every simple path from `T.root` to
`T.leaf i`. -/
theorem mem_cladeOf_iff_isPath [Fintype ι] (T : PhylogeneticTreeGraph ι V) {v : V} {i : ι} :
    i ∈ T.cladeOf v ↔ ∀ p : T.graph.Walk T.root (T.leaf i), p.IsPath → v ∈ p.support := by
  rw [mem_cladeOf_iff_isAncestor, T.isTree.isAncestor_def]
  exact ⟨fun hv p hp ↦ by rwa [T.isTree.uniquePath_eq_of_isPath hp],
    fun h ↦ h _ (T.isTree.uniquePath_isPath T.root (T.leaf i))⟩

@[simp]
theorem cladeOf_root [Fintype ι] (T : PhylogeneticTreeGraph ι V) :
    T.cladeOf T.root = Finset.univ := by ext i; simp

@[simp]
theorem cladeOf_leaf [Fintype ι] (T : PhylogeneticTreeGraph ι V) (i : ι) :
    T.cladeOf (T.leaf i) = {i} := by
  ext j; rw [mem_cladeOf_iff_isAncestor, Finset.mem_singleton]
  exact ⟨fun h ↦ T.leaf.injective (T.leaf_not_isAncestor_ne i h),
    fun h ↦ h ▸ T.isTree.isAncestor_refl T.root (T.leaf i)⟩

theorem cladeOf_nonempty [Fintype ι] [Nonempty ι] (T : PhylogeneticTreeGraph ι V) (v : V) :
    (T.cladeOf v).Nonempty :=
  let ⟨i, hi⟩ := T.exists_leaf_isAncestor v; ⟨i, (T.mem_cladeOf_iff_isAncestor).mpr hi⟩

/-- Clade inclusion `T.cladeOf v ⊆ T.cladeOf u` holds iff `u` is an ancestor of `v`. -/
theorem cladeOf_subset_iff_isAncestor [Fintype ι] [Nonempty ι]
    (T : PhylogeneticTreeGraph ι V) {u v : V} :
    T.cladeOf v ⊆ T.cladeOf u ↔ T.isTree.IsAncestor T.root u v := by
  constructor
  · intro hsub
    obtain ⟨i, hi⟩ := T.cladeOf_nonempty v
    rcases isAncestor_linear_of_isAncestor T.isTree ((T.mem_cladeOf_iff_isAncestor).mp (hsub hi))
        ((T.mem_cladeOf_iff_isAncestor).mp hi) with huv | hvu
    · exact huv
    · by_cases heq : v = u
      · exact heq ▸ T.isTree.isAncestor_refl T.root v
      · have hnt : Nontrivial ι := by
          by_contra hnot
          have : Subsingleton ι := not_nontrivial_iff_subsingleton.mp hnot
          have := T.subsingleton_of_subsingleton_taxa
          exact heq (Subsingleton.elim v u)
        have hv_leaf : v ∉ Set.range T.leaf := by
          rintro ⟨k, rfl⟩; exact heq (T.leaf_not_isAncestor_ne k hvu).symm
        obtain ⟨c₁, c₂, hc₁, hc₂, hne⟩ := exists_two_children_of_nonleaf T hv_leaf
        classical
        obtain ⟨cu, ⟨hcu, hu_sec⟩, -⟩ :=
          (T.isTree.mem_sector_ne_iff_existsUnique_child (o := T.root) (u := v) (v := u)).mp
            ⟨hvu, Ne.symm heq⟩
        obtain ⟨c, hc, hccu⟩ : ∃ c, T.isTree.IsChild T.root v c ∧ cu ≠ c :=
          if h1 : c₁ = cu then ⟨c₂, hc₂, fun h ↦ hne (h1.trans h)⟩
          else ⟨c₁, hc₁, fun h ↦ h1 h.symm⟩
        obtain ⟨j, hj⟩ := T.exists_leaf_isAncestor c
        have hj_u : T.isTree.IsAncestor T.root u (T.leaf j) :=
          (T.mem_cladeOf_iff_isAncestor).mp (hsub ((T.mem_cladeOf_iff_isAncestor).mpr
            (T.isTree.isAncestor_trans hc.isAncestor hj)))
        exact False.elim (Set.disjoint_left.mp (T.isTree.disjoint_sector_of_isChild_ne hcu hc hccu)
          (T.isTree.isAncestor_trans hu_sec hj_u) hj)
  · intro huv i hi
    rw [mem_cladeOf_iff_isAncestor] at hi ⊢; exact T.isTree.isAncestor_trans huv hi

/-- Distinct vertices of a phylogenetic tree graph on a nonempty taxon set have distinct clades. -/
theorem cladeOf_injective [Fintype ι] [Nonempty ι] (T : PhylogeneticTreeGraph ι V) :
    Function.Injective T.cladeOf := fun _ _ heq ↦
  T.isTree.isAncestor_antisymm ((T.cladeOf_subset_iff_isAncestor).mp heq.symm.subset)
    ((T.cladeOf_subset_iff_isAncestor).mp heq.subset)

end ConfluentAndClades

end PhylogeneticTreeGraph

/-! ### Equidistant Trees with General Pendant Branch Lengths -/

/-- A rooted phylogenetic `ι`-tree equipped with a real vertex-height function assigning `0` to
all leaves and strictly positive lengths `height parent - height child > 0` to all internal edges,
while permitting arbitrary real (positive, zero, or negative) pendant leaf branch lengths. -/
structure EquidistantTree (ι : Type u) (V : Type v) where
  /-- Underlying rooted phylogenetic tree graph. -/
  toGraph : PhylogeneticTreeGraph ι V
  /-- Height of each vertex relative to the leaf level `0`. -/
  height : V → ℝ
  /-- All leaves lie at height `0`. -/
  height_leaf : ∀ i : ι, height (toGraph.leaf i) = 0
  /-- Branch lengths `height u - height v` are strictly positive on all internal parent-child
  edges. -/
  height_lt_of_internal_child :
    ∀ u v : V, toGraph.graph.Adj u v →
      toGraph.graph.dist toGraph.root u < toGraph.graph.dist toGraph.root v →
      v ∉ Set.range toGraph.leaf →
      height v < height u

namespace EquidistantTree

variable {ι : Type u} {V : Type v}

private lemma isAncestor_parent_and_dist {G : SimpleGraph V} (hG : G.IsTree) {o u v : V}
    (h : hG.IsAncestor o u v) (hne : u ≠ v) :
    v ≠ o ∧ hG.IsChild o (hG.treeParent o v) v ∧ hG.IsAncestor o u (hG.treeParent o v) ∧
      G.dist o (hG.treeParent o v) < G.dist o v ∧
      G.dist u v = G.dist u (hG.treeParent o v) + 1 := by
  have hv_root : v ≠ o := fun hvr ↦ by
    rw [hvr] at h; exact hne ((hG.isAncestor_root_iff.mp h).trans hvr.symm)
  have hp_child := hG.isChild_treeParent hv_root
  have hp_anc : hG.IsAncestor o u (hG.treeParent o v) :=
    ((hG.isAncestor_iff_eq_or_isAncestor_treeParent hv_root).mp h).resolve_left fun rfl ↦ hne rfl
  have hd1 := hG.isAncestor_iff_dist_add_dist_eq.mp h
  have hd2 := hG.isAncestor_iff_dist_add_dist_eq.mp hp_anc
  have hd3 := hp_child.vertexLength_eq
  rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hd3
  exact ⟨hv_root, hp_child, hp_anc, by omega, by omega⟩

private lemma notMem_range_leaf_of_isAncestor_internal (T : EquidistantTree ι V) {u v : V}
    (h : T.toGraph.isTree.IsAncestor T.toGraph.root u v)
    (hv_int : v ∉ Set.range T.toGraph.leaf) : u ∉ Set.range T.toGraph.leaf := by
  rintro ⟨k, rfl⟩; exact hv_int ⟨k, (T.toGraph.leaf_not_isAncestor_ne k h).symm⟩

private lemma height_le_of_isAncestor_internal (T : EquidistantTree ι V) {u v : V}
    (h : T.toGraph.isTree.IsAncestor T.toGraph.root u v)
    (hv_int : v ∉ Set.range T.toGraph.leaf) : T.height v ≤ T.height u := by
  obtain ⟨n, hn⟩ : ∃ n, T.toGraph.graph.dist u v = n := ⟨_, rfl⟩
  induction n generalizing v with
  | zero => obtain rfl := T.toGraph.isTree.connected.dist_eq_zero_iff.mp hn; exact le_rfl
  | succ n ih =>
    have hne : u ≠ v := fun heq ↦ by rw [heq, SimpleGraph.dist_self] at hn; omega
    obtain ⟨_, hp_child, hp_anc, hlt, hd⟩ := isAncestor_parent_and_dist T.toGraph.isTree h hne
    exact (T.height_lt_of_internal_child _ v hp_child.adj hlt hv_int).le.trans
      (ih hp_anc (notMem_range_leaf_of_isAncestor_internal T hp_child.isAncestor hv_int) (by omega))

/-- Every strict ancestor `u` of an internal vertex `v` in an equidistant tree satisfies
`T.height v < T.height u`. -/
theorem height_lt_of_isAncestor_ne_internal (T : EquidistantTree ι V) {u v : V}
    (h : T.toGraph.isTree.IsAncestor T.toGraph.root u v) (hne : u ≠ v)
    (hv_int : v ∉ Set.range T.toGraph.leaf) : T.height v < T.height u := by
  obtain ⟨_, hp_child, hp_anc, hlt, _⟩ := isAncestor_parent_and_dist T.toGraph.isTree h hne
  exact (T.height_lt_of_internal_child _ v hp_child.adj hlt hv_int).trans_le
    (T.height_le_of_isAncestor_internal hp_anc
      (notMem_range_leaf_of_isAncestor_internal T hp_child.isAncestor hv_int))

/-- Signed undirected branch length on `Sym2 V`: along any edge between parent `p` (closer to
`T.toGraph.root`) and child `c`, `T.branchLength s(p, c) = T.height p - T.height c`. -/
noncomputable def branchLength (T : EquidistantTree ι V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦
    if T.toGraph.graph.dist T.toGraph.root u < T.toGraph.graph.dist T.toGraph.root v
    then T.height u - T.height v
    else if T.toGraph.graph.dist T.toGraph.root v < T.toGraph.graph.dist T.toGraph.root u
    then T.height v - T.height u else 0,
    fun _ _ ↦ by dsimp only; split_ifs <;> first | rfl | omega⟩

theorem branchLength_def (T : EquidistantTree ι V) :
    T.branchLength = Sym2.lift ⟨fun u v ↦
      if T.toGraph.graph.dist T.toGraph.root u < T.toGraph.graph.dist T.toGraph.root v
      then T.height u - T.height v
      else if T.toGraph.graph.dist T.toGraph.root v < T.toGraph.graph.dist T.toGraph.root u
      then T.height v - T.height u else 0,
      fun _ _ ↦ by dsimp only; split_ifs <;> first | rfl | omega⟩ := by rfl

@[simp, grind =]
theorem branchLength_mk (T : EquidistantTree ι V) (u v : V) :
    T.branchLength s(u, v) =
      if T.toGraph.graph.dist T.toGraph.root u < T.toGraph.graph.dist T.toGraph.root v
      then T.height u - T.height v
      else if T.toGraph.graph.dist T.toGraph.root v < T.toGraph.graph.dist T.toGraph.root u
      then T.height v - T.height u else 0 := by rfl

/-- Whenever `p` is strictly closer to `T.toGraph.root` than `c`, `T.branchLength s(p, c)` equals
`T.height p - T.height c`. -/
theorem branchLength_of_dist_lt (T : EquidistantTree ι V) {p c : V}
    (hlt : T.toGraph.graph.dist T.toGraph.root p < T.toGraph.graph.dist T.toGraph.root c) :
    T.branchLength s(p, c) = T.height p - T.height c := by
  simp [branchLength_mk, hlt]

/-- On any rooted parent-child edge `IsChild root p c`, `T.branchLength s(p, c)` equals
`T.height p - T.height c`. -/
theorem branchLength_of_child (T : EquidistantTree ι V) {p c : V}
    (hc : T.toGraph.isTree.IsChild T.toGraph.root p c) :
    T.branchLength s(p, c) = T.height p - T.height c := by
  have hd := hc.vertexLength_eq
  rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hd
  exact T.branchLength_of_dist_lt (by omega)

/-- On any internal parent-child edge (`c ∉ Set.range T.toGraph.leaf`), `branchLength` is strictly
positive. -/
theorem branchLength_pos_of_internal_child (T : EquidistantTree ι V) {p c : V}
    (hadj : T.toGraph.graph.Adj p c)
    (hlt : T.toGraph.graph.dist T.toGraph.root p < T.toGraph.graph.dist T.toGraph.root c)
    (hc : c ∉ Set.range T.toGraph.leaf) :
    0 < T.branchLength s(p, c) := by
  rw [T.branchLength_of_dist_lt hlt, sub_pos]
  exact T.height_lt_of_internal_child p c hadj hlt hc

private lemma sum_branchLength_uniquePath_of_isAncestor (T : EquidistantTree ι V) {u v : V}
    (h : T.toGraph.isTree.IsAncestor T.toGraph.root u v) :
    ((T.toGraph.isTree.uniquePath u v).edges.map T.branchLength).sum =
      T.height u - T.height v := by
  obtain ⟨n, hn⟩ : ∃ n, T.toGraph.graph.dist u v = n := ⟨_, rfl⟩
  induction n generalizing v with
  | zero => obtain rfl := T.toGraph.isTree.connected.dist_eq_zero_iff.mp hn; simp
  | succ n ih =>
    have hne : u ≠ v := fun heq ↦ by rw [heq, SimpleGraph.dist_self] at hn; omega
    obtain ⟨_, hp_child, hp_anc, _, hd⟩ := isAncestor_parent_and_dist T.toGraph.isTree h hne
    have hp_notMem :
        v ∉ (T.toGraph.isTree.uniquePath u
          (T.toGraph.isTree.treeParent T.toGraph.root v)).support := fun hv_up ↦ by
      have := T.toGraph.isTree.dist_add_dist_eq_of_mem_uniquePath_support hv_up
      have := SimpleGraph.dist_eq_one_iff_adj.mpr hp_child.adj; omega
    have hconcat_uv : T.toGraph.isTree.uniquePath u v =
        (T.toGraph.isTree.uniquePath u (T.toGraph.isTree.treeParent T.toGraph.root v)).concat
          hp_child.adj :=
      (T.toGraph.isTree.uniquePath_eq_of_isPath
        ((T.toGraph.isTree.uniquePath_isPath u _).concat hp_notMem hp_child.adj)).symm
    rw [hconcat_uv, SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton, ih hp_anc (by omega),
      T.branchLength_of_child hp_child]
    ring

/-- **Root-to-leaf equidistance**: along every simple path from `T.toGraph.root` to any leaf
`T.toGraph.leaf i`, the sum of signed branch lengths equals `T.height T.toGraph.root`, independent
of the taxon `i`. -/
theorem sum_branchLength_root_leaf_of_isPath (T : EquidistantTree ι V) (i : ι)
    (p : T.toGraph.graph.Walk T.toGraph.root (T.toGraph.leaf i)) (hp : p.IsPath) :
    (p.edges.map T.branchLength).sum = T.height T.toGraph.root := by
  rw [T.toGraph.isTree.uniquePath_eq_of_isPath hp,
    T.sum_branchLength_uniquePath_of_isAncestor (T.toGraph.isTree.isAncestor_root _ _),
    T.height_leaf i, sub_zero]

/-- The tree distance induced by an equidistant tree `T`: `0` on the diagonal and
`2 * T.height (T.toGraph.lca i j)` for `i ≠ j`. -/
noncomputable def treeDist (T : EquidistantTree ι V) (i j : ι) : ℝ := by
  classical exact if i = j then 0 else 2 * T.height (T.toGraph.lca i j)

theorem treeDist_def (T : EquidistantTree ι V) (i j : ι) [Decidable (i = j)] :
    T.treeDist i j = if i = j then 0 else 2 * T.height (T.toGraph.lca i j) := by
  classical by_cases h : i = j <;> simp [treeDist, h]

@[simp, grind =]
theorem treeDist_self (T : EquidistantTree ι V) (i : ι) : T.treeDist i i = 0 := by
  classical simp [treeDist]

theorem treeDist_of_ne (T : EquidistantTree ι V) {i j : ι} (hij : i ≠ j) :
    T.treeDist i j = 2 * T.height (T.toGraph.lca i j) := by
  classical simp [treeDist, hij]

theorem treeDist_symm (T : EquidistantTree ι V) (i j : ι) : T.treeDist i j = T.treeDist j i := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [T.treeDist_of_ne hij, T.treeDist_of_ne (Ne.symm hij), T.toGraph.lca_comm]

theorem isDissimilarityMap_treeDist (T : EquidistantTree ι V) : IsDissimilarityMap T.treeDist :=
  ⟨T.treeDist_self, T.treeDist_symm⟩

private lemma confluent_mem_uniquePath_support {G : SimpleGraph V} (hG : G.IsTree) (o v w c : V)
    (hc : ∀ u : V, hG.IsAncestor o u c ↔ hG.IsAncestor o u v ∧ hG.IsAncestor o u w) :
    c ∈ (hG.uniquePath v w).support := by
  have hcv : hG.IsAncestor o c v := ((hc c).mp (hG.isAncestor_refl o c)).1
  have hcw : hG.IsAncestor o c w := ((hc c).mp (hG.isAncestor_refl o c)).2
  let p₁ : G.Walk v c := hG.uniquePath v c
  let p₂ : G.Walk c w := hG.uniquePath c w
  have hmem_anc : ∀ {x y : V}, hG.IsAncestor o c y → x ∈ (hG.uniquePath c y).support →
      hG.IsAncestor o c x ∧ hG.IsAncestor o x y := fun {x y} hcy hx ↦ by
    have hxy_anc : hG.IsAncestor o x y := by
      rw [hG.isAncestor_def, ← hG.uniquePath_append_of_mem_support hcy]
      exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr hx)
    have hd1 := hG.isAncestor_iff_dist_add_dist_eq.mp hcy
    have hd2 := hG.isAncestor_iff_dist_add_dist_eq.mp hxy_anc
    have hd3 := hG.dist_add_dist_eq_of_mem_uniquePath_support hx
    exact ⟨hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega), hxy_anc⟩
  have hpath : (p₁.append p₂).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
    have hnodup₂ := (hG.uniquePath_isPath c w).support_nodup
    have hsupp₂ : p₂.support = c :: p₂.support.tail := by cases p₂ <;> rfl
    rw [hsupp₂, List.nodup_cons] at hnodup₂
    refine List.nodup_append.mpr ⟨(hG.uniquePath_isPath v c).support_nodup, hnodup₂.2,
      fun x hx₁ y hy₂ hxy ↦ ?_⟩
    subst hxy
    have hx_cv : x ∈ (hG.uniquePath c v).support := by
      rw [← hG.uniquePath_reverse v c, SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact hx₁
    have hx_cw : x ∈ p₂.support := by rw [hsupp₂]; exact List.mem_cons_of_mem c hy₂
    obtain ⟨hcx, hxv⟩ := hmem_anc hcv hx_cv
    obtain ⟨_, hxw⟩ := hmem_anc hcw hx_cw
    exact hnodup₂.1 ((hG.isAncestor_antisymm ((hc x).mpr ⟨hxv, hxw⟩) hcx) ▸ hy₂)
  rw [← hG.uniquePath_eq_of_isPath hpath]
  exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl p₁.end_mem_support)

/-- Along the unique simple path between leaves `i` and `j`, the sum of signed branch lengths
equals `T.treeDist i j`. -/
theorem treeDist_eq_sum_edges_of_isPath (T : EquidistantTree ι V) {i j : ι}
    (p : T.toGraph.graph.Walk (T.toGraph.leaf i) (T.toGraph.leaf j)) (hp : p.IsPath) :
    (p.edges.map T.branchLength).sum = T.treeDist i j := by
  rw [T.toGraph.isTree.uniquePath_eq_of_isPath hp]
  by_cases hij : i = j
  · subst hij; simp
  · rw [T.treeDist_of_ne hij]
    let c := T.toGraph.lca i j
    have hc_supp := confluent_mem_uniquePath_support T.toGraph.isTree T.toGraph.root
      (T.toGraph.leaf i) (T.toGraph.leaf j) c (fun _ ↦ T.toGraph.isAncestor_lca_iff_isAncestor)
    rw [← T.toGraph.isTree.uniquePath_append_of_mem_support hc_supp,
      SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]
    have hleft :
        ((T.toGraph.isTree.uniquePath (T.toGraph.leaf i) c).edges.map T.branchLength).sum =
          T.height c := by
      rw [← T.toGraph.isTree.uniquePath_reverse c (T.toGraph.leaf i),
        SimpleGraph.Walk.edges_reverse, List.map_reverse, List.sum_reverse,
        T.sum_branchLength_uniquePath_of_isAncestor (T.toGraph.lca_isAncestor_left i j),
        T.height_leaf i, sub_zero]
    have hright :
        ((T.toGraph.isTree.uniquePath c (T.toGraph.leaf j)).edges.map T.branchLength).sum =
          T.height c := by
      rw [T.sum_branchLength_uniquePath_of_isAncestor (T.toGraph.lca_isAncestor_right i j),
        T.height_leaf j, sub_zero]
    rw [hleft, hright, two_mul]

private lemma lca_isAncestor_lca_or_lca (T : EquidistantTree ι V) (i j k : ι) :
    T.toGraph.isTree.IsAncestor T.toGraph.root (T.toGraph.lca i j) (T.toGraph.lca i k) ∨
      T.toGraph.isTree.IsAncestor T.toGraph.root (T.toGraph.lca j k) (T.toGraph.lca i k) := by
  by_contra hnot
  push Not at hnot
  rcases PhylogeneticTreeGraph.isAncestor_linear_of_isAncestor T.toGraph.isTree
      (T.toGraph.lca_isAncestor_right i j) (T.toGraph.lca_isAncestor_left j k) with h12 | h23
  · exact hnot.1 ((T.toGraph.isAncestor_lca_iff_isAncestor).mpr ⟨T.toGraph.lca_isAncestor_left i j,
      T.toGraph.isTree.isAncestor_trans h12 (T.toGraph.lca_isAncestor_right j k)⟩)
  · exact hnot.2 ((T.toGraph.isAncestor_lca_iff_isAncestor).mpr
      ⟨T.toGraph.isTree.isAncestor_trans h23 (T.toGraph.lca_isAncestor_left i j),
        T.toGraph.lca_isAncestor_right j k⟩)

/-- The tree distance of any equidistant tree (regardless of the signs of its pendant leaf branch
lengths) is a three-point ultrametric. -/
theorem isThreePointUltrametric_treeDist (T : EquidistantTree ι V) :
    IsThreePointUltrametric T.treeDist := by
  refine ⟨T.isDissimilarityMap_treeDist, fun i j k hij hik hjk ↦ ?_⟩
  rw [T.treeDist_of_ne hik, T.treeDist_of_ne hij, T.treeDist_of_ne hjk]
  have hik_int := T.toGraph.lca_notMem_range_leaf_of_ne hik
  rcases lca_isAncestor_lca_or_lca T i j k with h12 | h23
  · exact le_max_of_le_left (by linarith [T.height_le_of_isAncestor_internal h12 hik_int])
  · exact le_max_of_le_right (by linarith [T.height_le_of_isAncestor_internal h23 hik_int])

/-- When all vertex heights are nonnegative, `T.treeDist` is a classical ultrametric
dissimilarity. -/
theorem isUltrametricDissimilarity_treeDist_of_height_nonneg (T : EquidistantTree ι V)
    (hnn : ∀ v : V, 0 ≤ T.height v) :
    IsUltrametricDissimilarity T.treeDist := by
  rw [isUltrametricDissimilarity_iff_isThreePointUltrametric_and_nonneg]
  refine ⟨T.isThreePointUltrametric_treeDist, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · simp [hij]
  · exact (T.treeDist_of_ne hij) ▸ mul_nonneg zero_le_two (hnn _)

/-- Purely graph-theoretic characterization of rooted triples in any equidistant tree `T`
(valid for arbitrary real pendant leaf branch lengths). -/
theorem hasRootedTriple_treeDist_iff (T : EquidistantTree ι V) (i j k : ι) :
    HasRootedTriple T.treeDist i j k ↔
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        T.toGraph.graph.dist T.toGraph.root (T.toGraph.lca i k) <
          T.toGraph.graph.dist T.toGraph.root (T.toGraph.lca i j) := by
  constructor
  · rintro ⟨hij, hik, hjk, hlt, _⟩
    refine ⟨hij, hik, hjk, ?_⟩
    rw [T.treeDist_of_ne hij, T.treeDist_of_ne hik] at hlt
    rcases PhylogeneticTreeGraph.isAncestor_linear_of_isAncestor T.toGraph.isTree
        (T.toGraph.lca_isAncestor_left i j) (T.toGraph.lca_isAncestor_left i k) with
      h_12_13 | h_13_12
    · linarith [T.height_le_of_isAncestor_internal h_12_13
        (T.toGraph.lca_notMem_range_leaf_of_ne hik)]
    · exact T.toGraph.isTree.vertexLength_lt_of_isAncestor_ne h_13_12 fun heq ↦ by
        rw [heq] at hlt; exact lt_irrefl _ hlt
  · rintro ⟨hij, hik, hjk, hdist⟩
    have h_13_12 : T.toGraph.isTree.IsAncestor T.toGraph.root
        (T.toGraph.lca i k) (T.toGraph.lca i j) := by
      rcases PhylogeneticTreeGraph.isAncestor_linear_of_isAncestor T.toGraph.isTree
          (T.toGraph.lca_isAncestor_left i j) (T.toGraph.lca_isAncestor_left i k) with h | h
      · have := T.toGraph.isTree.vertexLength_le_of_isAncestor h
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this; omega
      · exact h
    have hne : T.toGraph.lca i k ≠ T.toGraph.lca i j := fun heq ↦ by
      rw [heq] at hdist; exact lt_irrefl _ hdist
    have hlt_h := T.height_lt_of_isAncestor_ne_internal h_13_12 hne
      (T.toGraph.lca_notMem_range_leaf_of_ne hij)
    have h_13_23 : T.toGraph.isTree.IsAncestor T.toGraph.root
        (T.toGraph.lca i k) (T.toGraph.lca j k) :=
      (T.toGraph.isAncestor_lca_iff_isAncestor).mpr
        ⟨T.toGraph.isTree.isAncestor_trans h_13_12 (T.toGraph.lca_isAncestor_right i j),
          T.toGraph.lca_isAncestor_right i k⟩
    have h_23_13 : T.toGraph.isTree.IsAncestor T.toGraph.root
        (T.toGraph.lca j k) (T.toGraph.lca i k) :=
      (lca_isAncestor_lca_or_lca T i j k).resolve_left fun h_12_13 ↦
        hne (T.toGraph.isTree.isAncestor_antisymm h_13_12 h_12_13)
    have heq_lca := T.toGraph.isTree.isAncestor_antisymm h_13_23 h_23_13
    exact ⟨hij, hik, hjk, by rw [T.treeDist_of_ne hij, T.treeDist_of_ne hik]; linarith,
      by rw [T.treeDist_of_ne hik, T.treeDist_of_ne hjk, heq_lca]⟩

/-- Uniformly shifting all internal vertex heights of `T` by `c ∈ ℝ` (equivalently adding `c` to
every pendant leaf branch length while keeping all internal branch lengths unchanged). -/
noncomputable def shiftInternalHeight (T : EquidistantTree ι V) (c : ℝ) : EquidistantTree ι V where
  toGraph := T.toGraph
  height v := by classical exact if v ∈ Set.range T.toGraph.leaf then 0 else T.height v + c
  height_leaf i := by
    classical
    have hmem : T.toGraph.leaf i ∈ Set.range T.toGraph.leaf := ⟨i, rfl⟩
    simp [hmem]
  height_lt_of_internal_child u v hadj hlt hv_int := by
    classical
    have hchild : T.toGraph.isTree.IsChild T.toGraph.root u v :=
      ((T.toGraph.isTree.adj_iff_isChild_or_isChild (o := T.toGraph.root)).mp hadj).resolve_right
        fun hvu ↦ by
          have hd := hvu.vertexLength_eq
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hd; omega
    have hu_int := notMem_range_leaf_of_isAncestor_internal T hchild.isAncestor hv_int
    simp only [hv_int, hu_int, ↓reduceIte]
    linarith [T.height_lt_of_internal_child u v hadj hlt hv_int]

@[simp]
theorem shiftInternalHeight_toGraph (T : EquidistantTree ι V) (c : ℝ) :
    (T.shiftInternalHeight c).toGraph = T.toGraph := by rfl

/-- Height of an internal vertex under `shiftInternalHeight`. -/
theorem shiftInternalHeight_height_of_notMem (T : EquidistantTree ι V) (c : ℝ) {v : V}
    (hv : v ∉ Set.range T.toGraph.leaf) :
    (T.shiftInternalHeight c).height v = T.height v + c := by
  classical
  change (if v ∈ Set.range T.toGraph.leaf then 0 else T.height v + c) = T.height v + c
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hv

/-- Shifting internal heights by `c` shifts all off-diagonal pairwise leaf distances by `2 * c`. -/
theorem shiftInternalHeight_treeDist_of_ne (T : EquidistantTree ι V) (c : ℝ) {i j : ι}
    (hij : i ≠ j) :
    (T.shiftInternalHeight c).treeDist i j = T.treeDist i j + 2 * c := by
  rw [(T.shiftInternalHeight c).treeDist_of_ne hij, T.treeDist_of_ne hij,
    shiftInternalHeight_toGraph,
    T.shiftInternalHeight_height_of_notMem c (T.toGraph.lca_notMem_range_leaf_of_ne hij)]
  ring

@[simp]
theorem shiftInternalHeight_treeDist [DecidableEq ι] (T : EquidistantTree ι V) (c : ℝ) :
    (T.shiftInternalHeight c).treeDist = shiftDist T.treeDist (2 * c) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [shiftInternalHeight_treeDist_of_ne T c hij, shiftDist_of_ne _ _ hij]

end EquidistantTree

end PhylogeneticTrees

end PhylogeneticTree
