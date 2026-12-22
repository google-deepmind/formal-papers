module

public import PaperLib.Combinatorics.PhylogeneticTree.CladeHierarchy

/-! # Equidistant Phylogenetic Trees, Ultrametrics, and Coarse Types

Equidistant phylogenetic trees on a finite taxon type `X` via laminar clade hierarchies, internal
node depths, and leaf height (`PhylogeneticTree.CladeEquidistantTree X`), the three-point condition
(`PhylogeneticTree.IsThreePoint`), the Semple–Steel correspondence, internal depth extrema
(`PhylogeneticTree.CladeEquidistantTree.minInnerDepth`,
`PhylogeneticTree.CladeEquidistantTree.maxInnerDepth`), and the coarse type partition
(`PhylogeneticTree.CladeEquidistantTree.coarseType`). External edges may be negative while internal
edges are strictly positive (`depth_strict_mono`).

This module factors `IsThreePoint`, off-diagonal shifts (`PhylogeneticTree.shiftDist`), closed balls
(`PhylogeneticTree.ultraBall`), and coarse-type / depth-extremum invariants onto the canonical
`PhylogeneticTree.IsThreePointUltrametric` and `PhylogeneticTree.EquidistantTree` carriers in
`PaperLib.Combinatorics.PhylogeneticTree.UltrametricSpace` and
`PaperLib.Combinatorics.PhylogeneticTree.CladeHierarchy`.

## Main declarations

- `PhylogeneticTree.IsThreePoint`, `PhylogeneticTree.isThreePoint_iff_isThreePointUltrametric`,
  `PhylogeneticTree.isThreePoint_iff_max_le`, `PhylogeneticTree.IsThreePoint.shiftDist`,
  `PhylogeneticTree.isThreePoint_iff_ultrametric_of_nonneg`,
  `PhylogeneticTree.IsThreePoint.toPseudoMetricSpace`,
  `PhylogeneticTree.IsThreePoint.toMetricSpace`,
  `PhylogeneticTree.IsThreePoint.toIsUltrametricDist`, `PhylogeneticTree.isThreePoint_dist`.
- `PhylogeneticTree.CladeEquidistantTree`, `PhylogeneticTree.CladeEquidistantTree.toGraph`,
  `PhylogeneticTree.CladeEquidistantTree.toEquidistantTree`,
  `PhylogeneticTree.CladeEquidistantTree.lca`,
  `PhylogeneticTree.CladeEquidistantTree.treeDist`,
  `PhylogeneticTree.CladeEquidistantTree.treeDist_isThreePoint`,
  `PhylogeneticTree.CladeEquidistantTree.maxProperSubclades`,
  `PhylogeneticTree.CladeEquidistantTree.maxProperSubcladesPartition`,
  `PhylogeneticTree.CladeEquidistantTree.IsBinary`,
  `PhylogeneticTree.CladeEquidistantTree.shiftHeight`,
  `PhylogeneticTree.CladeEquidistantTree.ofThreePoint`,
  `PhylogeneticTree.CladeEquidistantTree.equivThreePoint`,
  `PhylogeneticTree.CladeEquidistantTree.shiftSetoid`,
  `PhylogeneticTree.CladeEquidistantTree.distShiftSetoid`,
  `PhylogeneticTree.CladeEquidistantTree.shiftQuotEquiv`.
- `PhylogeneticTree.CladeEquidistantTree.nonRootInnerClades`,
  `PhylogeneticTree.CladeEquidistantTree.innerClades`,
  `PhylogeneticTree.CladeEquidistantTree.minInnerDepth`,
  `PhylogeneticTree.CladeEquidistantTree.maxInnerDepth`,
  `PhylogeneticTree.CladeEquidistantTree.coarseType`,
  `PhylogeneticTree.CladeEquidistantTree.coarseTypePartition`,
  `PhylogeneticTree.CladeEquidistantTree.le_coarseTypePartition`,
  `PhylogeneticTree.CladeEquidistantTree.eq_coarseType_of_treeDist_split`,
  `PhylogeneticTree.CladeEquidistantTree.parts_eq_coarseType_iff`.
- `PhylogeneticTree.CladeEquidistantTree.caterpillarFourTree`,
  `PhylogeneticTree.CladeEquidistantTree.caterpillarFourTree_height`,
  `PhylogeneticTree.CladeEquidistantTree.starTreeThree`,
  `PhylogeneticTree.CladeEquidistantTree.not_isThreePoint_pathThree`,
  `PhylogeneticTree.CladeEquidistantTree.exists_isThreePoint_neg_offDiag`.

## References

* Fabian Lenzen, Lena Weis, *Tropical $k$-means clustering for phylogenetic trees*,
  arXiv:2602.24095 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PhylogeneticTree

/-! ### 1. Three-Point Condition, Shift Invariance, and Ultrametrics -/

section ThreePoint

/-- `d : X → X → ℝ` satisfies the *three-point condition* if it is symmetric, vanishes on the
diagonal, and on every distinct triple `a, b, c` the maximum of `{d a b, d a c, d b c}` is
attained at least twice (negative off-diagonal values allowed). -/
@[expose] def IsThreePoint {X : Type*} (d : X → X → ℝ) : Prop :=
  (∀ a b, d a b = d b a) ∧ (∀ a, d a a = 0) ∧ ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c →
    (d a b = max (d a b) (max (d a c) (d b c)) ∧ d a c = max (d a b) (max (d a c) (d b c))) ∨
    (d a b = max (d a b) (max (d a c) (d b c)) ∧ d b c = max (d a b) (max (d a c) (d b c))) ∨
    (d a c = max (d a b) (max (d a c) (d b c)) ∧ d b c = max (d a b) (max (d a c) (d b c)))

theorem isThreePoint_def {X : Type*} (d : X → X → ℝ) : IsThreePoint d =
    ((∀ a b, d a b = d b a) ∧ (∀ a, d a a = 0) ∧ ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c →
      (d a b = max (d a b) (max (d a c) (d b c)) ∧ d a c = max (d a b) (max (d a c) (d b c))) ∨
      (d a b = max (d a b) (max (d a c) (d b c)) ∧ d b c = max (d a b) (max (d a c) (d b c))) ∨
      (d a c = max (d a b) (max (d a c) (d b c)) ∧ d b c = max (d a b) (max (d a c) (d b c)))) :=
  rfl

@[simp, grind =] theorem isThreePoint_iff {X : Type*} (d : X → X → ℝ) : IsThreePoint d ↔
    (∀ a b, d a b = d b a) ∧ (∀ a, d a a = 0) ∧ ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c →
      (d a b = max (d a b) (max (d a c) (d b c)) ∧ d a c = max (d a b) (max (d a c) (d b c))) ∨
      (d a b = max (d a b) (max (d a c) (d b c)) ∧ d b c = max (d a b) (max (d a c) (d b c))) ∨
      (d a c = max (d a b) (max (d a c) (d b c)) ∧ d b c = max (d a b) (max (d a c) (d b c))) :=
  Iff.rfl

/-- Bridge equivalence between `IsThreePoint d` and the canonical `IsThreePointUltrametric d`. -/
theorem isThreePoint_iff_isThreePointUltrametric {X : Type*} (d : X → X → ℝ) :
    IsThreePoint d ↔ IsThreePointUltrametric d := by
  rw [isThreePointUltrametric_iff_three_point, isDissimilarityMap_iff, isThreePoint_iff]
  refine ⟨fun ⟨hs, hd, h3⟩ ↦ ⟨⟨hd, hs⟩, fun a b c hab hac hbc ↦ ?_⟩,
    fun ⟨⟨hd, hs⟩, h3⟩ ↦ ⟨hs, hd, fun a b c hab hac hbc ↦ ?_⟩⟩
  · simpa only [max_assoc] using h3 a b c hab hac hbc
  · simpa only [max_assoc] using h3 a b c hab hac hbc

theorem IsThreePoint.isThreePointUltrametric {X : Type*} {d : X → X → ℝ}
    (hd : IsThreePoint d) : PhylogeneticTree.IsThreePointUltrametric d :=
  (isThreePoint_iff_isThreePointUltrametric d).mp hd

theorem IsThreePointUltrametric.isThreePoint {X : Type*} {d : X → X → ℝ}
    (hd : PhylogeneticTree.IsThreePointUltrametric d) : IsThreePoint d :=
  (isThreePoint_iff_isThreePointUltrametric d).mpr hd

namespace IsThreePoint
variable {X : Type*} {d : X → X → ℝ}

theorem symm (hd : IsThreePoint d) (a b : X) : d a b = d b a := hd.1 a b

theorem diag (hd : IsThreePoint d) (a : X) : d a a = 0 := hd.2.1 a

/-- Strong triangle inequality on pairwise distinct triples from `IsThreePoint d`. -/
theorem max_le_of_ne (hd : IsThreePoint d) {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : d a c ≤ max (d a b) (d b c) :=
  hd.isThreePointUltrametric.triangle_max_of_ne hab hac hbc

end IsThreePoint

/-- Equivalence between `IsThreePoint d` and the distinct-triple strong triangle inequality. -/
theorem isThreePoint_iff_max_le {X : Type*} (d : X → X → ℝ) :
    IsThreePoint d ↔ (∀ a b, d a b = d b a) ∧ (∀ a, d a a = 0) ∧
      (∀ a b c : X, a ≠ b → a ≠ c → b ≠ c → d a c ≤ max (d a b) (d b c)) := by
  rw [isThreePoint_iff_isThreePointUltrametric, isThreePointUltrametric_iff, isDissimilarityMap_iff]
  exact ⟨fun ⟨⟨hd, hs⟩, ht⟩ ↦ ⟨hs, hd, ht⟩, fun ⟨hs, hd, ht⟩ ↦ ⟨⟨hd, hs⟩, ht⟩⟩

/-- `IsThreePoint` is invariant under shifting all off-diagonal distances by `c : ℝ`. -/
theorem IsThreePoint.shiftDist {X : Type*} [DecidableEq X] {d : X → X → ℝ}
    (hd : IsThreePoint d) (c : ℝ) : IsThreePoint (PhylogeneticTree.shiftDist d c) :=
  (hd.isThreePointUltrametric.shiftDist c).isThreePoint

theorem isThreePoint_shiftDist_iff {X : Type*} [DecidableEq X] (d : X → X → ℝ) (c : ℝ)
    (hdiag : ∀ a, d a a = 0) : IsThreePoint (shiftDist d c) ↔ IsThreePoint d := by
  rw [isThreePoint_iff_isThreePointUltrametric, isThreePoint_iff_isThreePointUltrametric]
  exact isThreePointUltrametric_shiftDist_iff d c hdiag

theorem IsThreePoint.triangle_max_of_nonneg {X : Type*} {d : X → X → ℝ} (hd : IsThreePoint d)
    (hnn : ∀ a b, 0 ≤ d a b) (a b c : X) : d a c ≤ max (d a b) (d b c) :=
  (isUltrametricDissimilarity_iff_isThreePointUltrametric_and_nonneg.mpr
    ⟨hd.isThreePointUltrametric, hnn⟩).triangle_max a b c

/-- For nonnegative symmetric functions vanishing on the diagonal, `IsThreePoint` is equivalent
to the unrestricted ultrametric inequality. -/
theorem isThreePoint_iff_ultrametric_of_nonneg {X : Type*} {d : X → X → ℝ}
    (hsym : ∀ a b, d a b = d b a) (hdiag : ∀ a, d a a = 0) (hnn : ∀ a b, 0 ≤ d a b) :
    IsThreePoint d ↔ ∀ a b c : X, d a c ≤ max (d a b) (d b c) :=
  ⟨fun hd ↦ hd.triangle_max_of_nonneg hnn,
    fun htri ↦ (isThreePoint_iff_max_le d).mpr ⟨hsym, hdiag, fun a b c _ _ _ ↦ htri a b c⟩⟩

theorem isThreePoint_and_nonneg_iff {X : Type*} (d : X → X → ℝ) :
    (IsThreePoint d ∧ ∀ a b, 0 ≤ d a b) ↔
      (∀ a b, d a b = d b a) ∧ (∀ a, d a a = 0) ∧ (∀ a b c : X, d a c ≤ max (d a b) (d b c)) := by
  refine ⟨fun ⟨hd, hnn⟩ ↦ ⟨hd.symm, hd.diag, hd.triangle_max_of_nonneg hnn⟩, fun ⟨hs, hd, ht⟩ ↦ ?_⟩
  have hnn : ∀ a b, 0 ≤ d a b := fun a b ↦ by have h := ht a b a; rwa [hd, hs b a, max_self] at h
  exact ⟨(isThreePoint_iff_ultrametric_of_nonneg hs hd hnn).mpr ht, hnn⟩

private lemma IsThreePoint.toUltrametricDissimilarity {X : Type*} {d : X → X → ℝ}
    (hd : IsThreePoint d) (hnn : ∀ a b, 0 ≤ d a b) : IsUltrametricDissimilarity d :=
  isUltrametricDissimilarity_iff_isThreePointUltrametric_and_nonneg.mpr
    ⟨hd.isThreePointUltrametric, hnn⟩

/-- Nonnegative three-point functions induce a `PseudoMetricSpace` on `X`. -/
@[instance_reducible] noncomputable def IsThreePoint.toPseudoMetricSpace {X : Type*}
    {d : X → X → ℝ} (hd : IsThreePoint d) (hnn : ∀ a b, 0 ≤ d a b) : PseudoMetricSpace X :=
  (hd.toUltrametricDissimilarity hnn).toPseudoMetricSpace

@[simp] theorem IsThreePoint.toPseudoMetricSpace_dist {X : Type*} {d : X → X → ℝ}
    (hd : IsThreePoint d) (hnn : ∀ a b, 0 ≤ d a b) (a b : X) :
    @dist X (hd.toPseudoMetricSpace hnn).toDist a b = d a b :=
  (hd.toUltrametricDissimilarity hnn).toPseudoMetricSpace_dist a b

theorem IsThreePoint.toIsUltrametricDist {X : Type*} {d : X → X → ℝ} (hd : IsThreePoint d)
    (hnn : ∀ a b, 0 ≤ d a b) : @IsUltrametricDist X (hd.toPseudoMetricSpace hnn).toDist :=
  (hd.toUltrametricDissimilarity hnn).toPseudoMetricSpace_isUltrametricDist

/-- Nonnegative positive-definite three-point functions induce a `MetricSpace` on `X`. -/
@[instance_reducible] noncomputable def IsThreePoint.toMetricSpace {X : Type*} {d : X → X → ℝ}
    (hd : IsThreePoint d) (hnn : ∀ a b, 0 ≤ d a b) (hpos : ∀ a b, d a b = 0 → a = b) :
    MetricSpace X :=
  (hd.toUltrametricDissimilarity hnn).toMetricSpace fun a b hab ↦
    lt_of_le_of_ne (hnn a b) fun heq ↦ hab (hpos a b heq.symm)

@[simp] theorem IsThreePoint.toMetricSpace_dist {X : Type*} {d : X → X → ℝ} (hd : IsThreePoint d)
    (hnn : ∀ a b, 0 ≤ d a b) (hpos : ∀ a b, d a b = 0 → a = b) (a b : X) :
    @dist X (hd.toMetricSpace hnn hpos).toDist a b = d a b :=
  (hd.toUltrametricDissimilarity hnn).toMetricSpace_dist _ a b

theorem IsThreePoint.toIsUltrametricDist_of_posDef {X : Type*} {d : X → X → ℝ}
    (hd : IsThreePoint d) (hnn : ∀ a b, 0 ≤ d a b) (hpos : ∀ a b, d a b = 0 → a = b) :
    @IsUltrametricDist X (hd.toMetricSpace hnn hpos).toDist :=
  (hd.toUltrametricDissimilarity hnn).toMetricSpace_isUltrametricDist fun a b hab ↦
    lt_of_le_of_ne (hnn a b) fun heq ↦ hab (hpos a b heq.symm)

/-- The distance function of any ultrametric `PseudoMetricSpace` satisfies `IsThreePoint`. -/
theorem isThreePoint_dist {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X] :
    IsThreePoint (dist : X → X → ℝ) :=
  (isUltrametricDissimilarity_dist (X := X)).isThreePointUltrametric.isThreePoint

end ThreePoint

/-! ### 2. Equidistant Phylogenetic Trees via Laminar Clades and Bridge to `EquidistantTree` -/

/-- An equidistant phylogenetic tree on a finite taxon type `X`, modeled via leaf height, laminar
clade hierarchy, and internal clade depths (`0` outside internal clades). -/
@[ext] structure CladeEquidistantTree (X : Type*) [Fintype X] [DecidableEq X] where
  /-- Common depth of every leaf from the root. -/
  height : ℝ
  /-- Laminar hierarchy of clades (leaf sets of subtrees). -/
  clades : Finset (Finset X)
  /-- Depth of each internal clade from the root (`0` outside internal clades). -/
  innerDepth : Finset X → ℝ
  /-- The full set of taxa is the root clade. -/
  univ_mem : Finset.univ ∈ clades
  /-- Every single taxon forms a leaf clade. -/
  singleton_mem : ∀ x : X, {x} ∈ clades
  /-- Every clade is nonempty. -/
  nonempty_of_mem : ∀ C ∈ clades, C.Nonempty
  /-- Any two clades are comparable by inclusion or disjoint. -/
  laminar : ∀ C₁ ∈ clades, ∀ C₂ ∈ clades, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ ∨ Disjoint C₁ C₂
  /-- Every internal clade has at least two distinct proper subclades. -/
  non_unary : ∀ C ∈ clades, 1 < C.card → ∃ C₁ ∈ clades, ∃ C₂ ∈ clades, C₁ ⊂ C ∧ C₂ ⊂ C ∧ C₁ ≠ C₂
  /-- The root clade has depth `0`. -/
  depth_univ : innerDepth Finset.univ = 0
  /-- Clade depth strictly decreases on strictly larger clades. -/
  depth_strict_mono : ∀ C₁ ∈ clades, ∀ C₂ ∈ clades, 1 < C₁.card → C₁ ⊂ C₂ →
    innerDepth C₂ < innerDepth C₁
  /-- Internal depth vanishes on non-clades and singleton clades. -/
  depth_default : ∀ C, (C ∉ clades ∨ C.card ≤ 1) → innerDepth C = 0

namespace CladeEquidistantTree

section Basic
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem nonempty_taxon (t : CladeEquidistantTree X) : Nonempty X :=
  let ⟨x, _⟩ := t.nonempty_of_mem _ t.univ_mem; ⟨x⟩

theorem innerDepth_nonneg (t : CladeEquidistantTree X) (C : Finset X) : 0 ≤ t.innerDepth C := by
  by_cases hmem : C ∈ t.clades
  · by_cases hcard : 1 < C.card
    · by_cases huniv : C = Finset.univ; · rw [huniv, t.depth_univ]
      have hlt := t.depth_strict_mono C hmem Finset.univ t.univ_mem hcard
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C, huniv⟩)
      rw [t.depth_univ] at hlt; exact hlt.le
    · rw [t.depth_default C (Or.inr (Nat.le_of_not_lt hcard))]
  · rw [t.depth_default C (Or.inl hmem)]

theorem innerDepth_pos_of_mem (t : CladeEquidistantTree X) {C : Finset X} (hC : C ∈ t.clades)
    (hcard : 1 < C.card) (hne : C ≠ Finset.univ) : 0 < t.innerDepth C := by
  have hlt := t.depth_strict_mono C hC Finset.univ t.univ_mem hcard
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C, hne⟩); rwa [t.depth_univ] at hlt

theorem innerDepth_le_of_subset (t : CladeEquidistantTree X) {C₁ C₂ : Finset X} (h₁ : C₁ ∈ t.clades)
    (h₂ : C₂ ∈ t.clades) (hcard : 1 < C₁.card) (hsub : C₁ ⊆ C₂) :
    t.innerDepth C₂ ≤ t.innerDepth C₁ := by
  by_cases heq : C₁ = C₂; · rw [heq]
  exact (t.depth_strict_mono C₁ h₁ C₂ h₂ hcard (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)).le

omit [Fintype X] in
private lemma mem_inf'_of_chain {S : Finset (Finset X)} (hS : S.Nonempty)
    (hchain : ∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁) : S.inf' hS id ∈ S := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton C => simp
  | cons C s hcs hs ih =>
    have hm := ih fun C₁ h₁ C₂ h₂ ↦ hchain C₁ (Finset.mem_cons_of_mem h₁) C₂
      (Finset.mem_cons_of_mem h₂); rw [Finset.inf'_cons hs]
    rcases hchain C (Finset.mem_cons_self _ _) (s.inf' hs id) (Finset.mem_cons_of_mem hm) with h | h
    · exact Finset.mem_cons.mpr (Or.inl (Finset.inter_eq_left.mpr h))
    · exact Finset.mem_cons.mpr (Or.inr (by rwa [id_eq, Finset.inter_eq_right.mpr h]))

/-- Lowest common ancestor clade of two taxa `a, b : X`. -/
def lca (t : CladeEquidistantTree X) (a b : X) : Finset X :=
    (t.clades.filter fun C ↦ a ∈ C ∧ b ∈ C).inf'
  ⟨Finset.univ, Finset.mem_filter.mpr ⟨t.univ_mem, Finset.mem_univ a, Finset.mem_univ b⟩⟩ id

theorem lca_def (t : CladeEquidistantTree X) (a b : X) : t.lca a b =
    (t.clades.filter fun C ↦ a ∈ C ∧ b ∈ C).inf' ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨t.univ_mem, Finset.mem_univ a, Finset.mem_univ b⟩⟩ id := by rfl

private theorem lca_mem_filter (t : CladeEquidistantTree X) (a b : X) :
    t.lca a b ∈ t.clades.filter fun C ↦ a ∈ C ∧ b ∈ C := by
  refine mem_inf'_of_chain _ fun C₁ h₁ C₂ h₂ ↦ ?_; simp only [Finset.mem_filter] at h₁ h₂
  rcases t.laminar C₁ h₁.1 C₂ h₂.1 with h12 | h21 | hdisj
  · exact Or.inl h12
  · exact Or.inr h21
  · exact False.elim (Finset.disjoint_left.mp hdisj h₁.2.1 h₂.2.1)

theorem lca_mem_clades (t : CladeEquidistantTree X) (a b : X) : t.lca a b ∈ t.clades :=
  (Finset.mem_filter.mp (t.lca_mem_filter a b)).1

@[simp] theorem left_mem_lca (t : CladeEquidistantTree X) (a b : X) : a ∈ t.lca a b :=
  (Finset.mem_filter.mp (t.lca_mem_filter a b)).2.1

@[simp] theorem right_mem_lca (t : CladeEquidistantTree X) (a b : X) : b ∈ t.lca a b :=
  (Finset.mem_filter.mp (t.lca_mem_filter a b)).2.2

theorem lca_subset_of_mem (t : CladeEquidistantTree X) {a b : X} {C : Finset X} (hC : C ∈ t.clades)
    (ha : a ∈ C) (hb : b ∈ C) : t.lca a b ⊆ C :=
  Finset.inf'_le id (Finset.mem_filter.mpr ⟨hC, ha, hb⟩)

theorem lca_comm (t : CladeEquidistantTree X) (a b : X) : t.lca a b = t.lca b a :=
  Finset.Subset.antisymm
    (t.lca_subset_of_mem (t.lca_mem_clades b a) (t.right_mem_lca b a) (t.left_mem_lca b a))
    (t.lca_subset_of_mem (t.lca_mem_clades a b) (t.right_mem_lca a b) (t.left_mem_lca a b))

@[simp, grind =] theorem lca_self (t : CladeEquidistantTree X) (a : X) : t.lca a a = {a} :=
  Finset.Subset.antisymm (t.lca_subset_of_mem (t.singleton_mem a) (Finset.mem_singleton_self a)
    (Finset.mem_singleton_self a)) (Finset.singleton_subset_iff.mpr (t.left_mem_lca a a))

theorem one_lt_card_lca_of_ne (t : CladeEquidistantTree X) {a b : X} (hab : a ≠ b) :
    1 < (t.lca a b).card :=
  Finset.one_lt_card.mpr ⟨a, t.left_mem_lca a b, b, t.right_mem_lca a b, hab⟩

theorem lca_subset_or_subset (t : CladeEquidistantTree X) (a b c : X) :
    t.lca a c ⊆ t.lca a b ∨ t.lca a c ⊆ t.lca b c := by
  rcases t.laminar (t.lca a b) (t.lca_mem_clades a b)
    (t.lca b c) (t.lca_mem_clades b c) with h | h | d
  · exact Or.inr (t.lca_subset_of_mem (t.lca_mem_clades b c)
      (h (t.left_mem_lca a b)) (t.right_mem_lca b c))
  · exact Or.inl (t.lca_subset_of_mem (t.lca_mem_clades a b)
      (t.left_mem_lca a b) (h (t.right_mem_lca b c)))
  · exact False.elim (Finset.disjoint_left.mp d (t.right_mem_lca a b) (t.left_mem_lca b c))

/-- Tree distance between taxa `a` and `b` in an equidistant tree `t`. -/
noncomputable def treeDist (t : CladeEquidistantTree X) (a b : X) : ℝ :=
  if a = b then 0 else 2 * (t.height - t.innerDepth (t.lca a b))

theorem treeDist_def (t : CladeEquidistantTree X) (a b : X) :
    t.treeDist a b = if a = b then 0 else 2 * (t.height - t.innerDepth (t.lca a b)) := by rfl

@[simp, grind =] theorem treeDist_self (t : CladeEquidistantTree X) (a : X) :
    t.treeDist a a = 0 := by simp [treeDist]

@[simp, grind =] theorem treeDist_of_ne (t : CladeEquidistantTree X) {a b : X} (hab : a ≠ b) :
    t.treeDist a b = 2 * (t.height - t.innerDepth (t.lca a b)) := by simp [treeDist, hab]

theorem treeDist_comm (t : CladeEquidistantTree X) (a b : X) : t.treeDist a b = t.treeDist b a := by
  by_cases hab : a = b <;> simp [hab, Ne.symm, t.lca_comm a b]

theorem treeDist_le_two_mul_height (t : CladeEquidistantTree X) {a b : X} (hab : a ≠ b) :
    t.treeDist a b ≤ 2 * t.height := by
  rw [t.treeDist_of_ne hab]; linarith [t.innerDepth_nonneg (t.lca a b)]

/-- Canonical rooted phylogenetic tree graph induced by a nontrivial `CladeEquidistantTree`. -/
noncomputable def toGraph [Nontrivial X] (t : CladeEquidistantTree X) :
    PhylogeneticTreeGraph X (PhylogeneticTreeGraph.CladeVert t.clades) :=
  PhylogeneticTreeGraph.ofLaminarClades t.clades t.univ_mem t.singleton_mem t.nonempty_of_mem
    (fun A hA B hB ↦ (t.laminar A hA B hB).elim (fun h ↦ Or.inr (Or.inl h))
      (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inr h)) Or.inl))

/-- Canonical `EquidistantTree` induced by a nontrivial `CladeEquidistantTree`. -/
noncomputable def toEquidistantTree [Nontrivial X] (t : CladeEquidistantTree X) :
    EquidistantTree X (PhylogeneticTreeGraph.CladeVert t.clades) where
  toGraph := t.toGraph
  height v := open scoped Classical in
    if v ∈ Set.range t.toGraph.leaf then 0 else t.height - t.innerDepth v.val
  height_leaf i := by
    classical simp
  height_lt_of_internal_child u v hadj hlt hv_int := by
    classical
    have hchild : t.toGraph.isTree.IsChild t.toGraph.root u v :=
      ((t.toGraph.isTree.adj_iff_isChild_or_isChild (o := t.toGraph.root)).mp hadj).resolve_right
        fun hvu ↦ by
          have hd_eq := hvu.vertexLength_eq
          simp only [SimpleGraph.vertexLength_def] at hd_eq; omega
    have hu_int : u ∉ Set.range t.toGraph.leaf := by
      rintro ⟨i, rfl⟩
      exact hv_int ⟨i, (t.toGraph.leaf_not_isAncestor_ne i hchild.isAncestor).symm⟩
    have hv_ssub : v.val ⊂ u.val := by
      dsimp only [toGraph] at hchild
      exact ((PhylogeneticTreeGraph.ofLaminarClades_isChild_iff _ _ _ _ _).mp hchild).1
    have hcard_v : 1 < v.val.card := by
      have := (t.nonempty_of_mem v.val v.property).card_pos
      by_contra hle; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : v.val.card = 1)
      exact hv_int ⟨i, by
        dsimp only [toGraph]; rw [PhylogeneticTreeGraph.ofLaminarClades_leaf]
        exact Subtype.ext hi.symm⟩
    have := t.depth_strict_mono v.val v.property u.val u.property hcard_v hv_ssub
    simp only [hv_int, hu_int, ↓reduceIte]; linarith

@[simp] theorem toEquidistantTree_toGraph [Nontrivial X] (t : CladeEquidistantTree X) :
    t.toEquidistantTree.toGraph = t.toGraph := by rfl

theorem toEquidistantTree_cladeOf [Nontrivial X] (t : CladeEquidistantTree X)
    (v : PhylogeneticTreeGraph.CladeVert t.clades) :
    t.toEquidistantTree.toGraph.cladeOf v = v.val := by
  rw [toEquidistantTree_toGraph]; dsimp only [toGraph]
  exact PhylogeneticTreeGraph.ofLaminarClades_cladeOf _ _ _ _ _ v

theorem toEquidistantTree_root_height [Nontrivial X] (t : CladeEquidistantTree X) :
    t.toEquidistantTree.height t.toEquidistantTree.toGraph.root = t.height := by
  classical
  have hroot : t.toGraph.root ∉ Set.range t.toGraph.leaf := fun ⟨i, hi⟩ ↦
    t.toGraph.leaf_ne_root (by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card) i hi
  change (if t.toGraph.root ∈ Set.range t.toGraph.leaf then 0
    else t.height - t.innerDepth t.toGraph.root.val) = t.height
  simp only [hroot, ↓reduceIte]
  dsimp only [toGraph]
  rw [PhylogeneticTreeGraph.ofLaminarClades_root, t.depth_univ, sub_zero]

theorem toEquidistantTree_lca [Nontrivial X] (t : CladeEquidistantTree X) (a b : X) :
    (t.toEquidistantTree.toGraph.lca a b).val = t.lca a b := by
  let L : PhylogeneticTreeGraph.CladeVert t.clades := ⟨t.lca a b, t.lca_mem_clades a b⟩
  have hchar : ∀ u : PhylogeneticTreeGraph.CladeVert t.clades,
      t.toGraph.isTree.IsAncestor t.toGraph.root u L ↔
        t.toGraph.isTree.IsAncestor t.toGraph.root u (t.toGraph.leaf a) ∧
        t.toGraph.isTree.IsAncestor t.toGraph.root u (t.toGraph.leaf b) := by
    intro u; dsimp only [toGraph]
    rw [PhylogeneticTreeGraph.ofLaminarClades_isAncestor_iff,
      PhylogeneticTreeGraph.ofLaminarClades_isAncestor_iff,
      PhylogeneticTreeGraph.ofLaminarClades_isAncestor_iff,
      PhylogeneticTreeGraph.ofLaminarClades_leaf, PhylogeneticTreeGraph.ofLaminarClades_leaf]
    change t.lca a b ⊆ u.val ↔ ({a} : Finset X) ⊆ u.val ∧ ({b} : Finset X) ⊆ u.val
    rw [Finset.singleton_subset_iff, Finset.singleton_subset_iff]
    exact ⟨fun h ↦ ⟨h (t.left_mem_lca a b), h (t.right_mem_lca a b)⟩,
      fun ⟨ha, hb⟩ ↦ t.lca_subset_of_mem u.property ha hb⟩
  have hlca : t.toGraph.lca a b = L := t.toGraph.isTree.isAncestor_antisymm
    ((hchar _).mpr ⟨t.toGraph.lca_isAncestor_left a b, t.toGraph.lca_isAncestor_right a b⟩)
    ((t.toGraph.isAncestor_lca_iff_isAncestor).mpr
      ((hchar L).mp (t.toGraph.isTree.isAncestor_refl _ L)))
  exact congrArg Subtype.val hlca

@[simp] theorem toEquidistantTree_treeDist [Nontrivial X] (t : CladeEquidistantTree X) :
    t.toEquidistantTree.treeDist = t.treeDist := by
  classical
  ext a b; rcases eq_or_ne a b with rfl | hab
  · simp
  · have hlca := t.toGraph.lca_notMem_range_leaf_of_ne hab
    rw [t.toEquidistantTree.treeDist_of_ne hab, t.treeDist_of_ne hab]
    change 2 * (if t.toGraph.lca a b ∈ Set.range t.toGraph.leaf then 0
      else t.height - t.innerDepth (t.toGraph.lca a b).val) =
      2 * (t.height - t.innerDepth (t.lca a b))
    simp only [hlca, ↓reduceIte] at *
    have hlca' : (t.toGraph.lca a b).val = t.lca a b := by
      simpa using t.toEquidistantTree_lca a b
    rw [hlca']

/-- The tree distance induced by any equidistant phylogenetic tree satisfies `IsThreePoint`. -/
theorem treeDist_isThreePoint (t : CladeEquidistantTree X) : IsThreePoint t.treeDist := by
  by_cases hsub : Subsingleton X
  · rw [isThreePoint_iff_max_le]
    refine ⟨t.treeDist_comm, t.treeDist_self, fun a b _ hab ↦ absurd (Subsingleton.elim a b) hab⟩
  · have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
    rw [← t.toEquidistantTree_treeDist]
    exact t.toEquidistantTree.isThreePointUltrametric_treeDist.isThreePoint

/-- Maximal proper subclades of a clade `C` in `t.clades`. -/
def maxProperSubclades (t : CladeEquidistantTree X) (C : Finset X) : Finset (Finset X) :=
  t.clades.filter fun D ↦ D ⊂ C ∧ ∀ E ∈ t.clades, E ⊂ C → D ⊆ E → E = D

theorem maxProperSubclades_def (t : CladeEquidistantTree X) (C : Finset X) :
    t.maxProperSubclades C =
      t.clades.filter fun D ↦ D ⊂ C ∧ ∀ E ∈ t.clades, E ⊂ C → D ⊆ E → E = D := by rfl

@[simp, grind =] theorem mem_maxProperSubclades {t : CladeEquidistantTree X} {C D : Finset X} :
    D ∈ t.maxProperSubclades C ↔
      D ∈ t.clades ∧ D ⊂ C ∧ ∀ E ∈ t.clades, E ⊂ C → D ⊆ E → E = D := by simp [maxProperSubclades]

theorem exists_mem_maxProperSubclades_of_ssubset (t : CladeEquidistantTree X) {C D : Finset X}
    (hD : D ∈ t.clades) (hDC : D ⊂ C) : ∃ M ∈ t.maxProperSubclades C, D ⊆ M := by
  let S := t.clades.filter fun E ↦ E ⊂ C ∧ D ⊆ E
  obtain ⟨M, hMS, hmax⟩ := Finset.exists_mem_eq_sup'
    (⟨D, Finset.mem_filter.mpr ⟨hD, hDC, Finset.Subset.rfl⟩⟩ : S.Nonempty) Finset.card
  simp only [Finset.mem_filter, S] at hMS
  refine ⟨M, mem_maxProperSubclades.mpr ⟨hMS.1, hMS.2.1, fun E hE hEC hME ↦ ?_⟩, hMS.2.2⟩
  exact (Finset.eq_of_subset_of_card_le hME (hmax ▸ Finset.le_sup' Finset.card
    (Finset.mem_filter.mpr ⟨hE, hEC, hMS.2.2.trans hME⟩))).symm

theorem exists_mem_maxProperSubclades_of_mem (t : CladeEquidistantTree X) {C : Finset X}
    (hcard : 1 < C.card) {x : X} (hx : x ∈ C) : ∃ M ∈ t.maxProperSubclades C, x ∈ M := by
  obtain ⟨M, hM, hxM⟩ := t.exists_mem_maxProperSubclades_of_ssubset (t.singleton_mem x)
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx,
      fun h ↦ by rw [← h, Finset.card_singleton] at hcard; omega⟩)
  exact ⟨M, hM, Finset.singleton_subset_iff.mp hxM⟩

theorem pairwiseDisjoint_maxProperSubclades (t : CladeEquidistantTree X) (C : Finset X) :
    (t.maxProperSubclades C : Set (Finset X)).PairwiseDisjoint id := by
  intro M₁ h₁ M₂ h₂ hne; simp only [Finset.mem_coe, mem_maxProperSubclades] at h₁ h₂
  rcases t.laminar M₁ h₁.1 M₂ h₂.1 with hsub | hsub | hdisj
  · exact absurd (h₁.2.2 M₂ h₂.1 h₂.2.1 hsub).symm hne
  · exact absurd (h₂.2.2 M₁ h₁.1 h₁.2.1 hsub) hne
  · exact hdisj

/-- The maximal proper subclades of an internal clade `C` form a `Finpartition C`. -/
@[expose] def maxProperSubcladesPartition (t : CladeEquidistantTree X) {C : Finset X}
    (hcard : 1 < C.card) : Finpartition C where
  parts := t.maxProperSubclades C; supIndep := (t.pairwiseDisjoint_maxProperSubclades C).supIndep
  sup_parts := Finset.Subset.antisymm (fun _ hx ↦ let ⟨_, hM, hxM⟩ := Finset.mem_sup.mp hx
    (mem_maxProperSubclades.mp hM).2.1.subset hxM) fun _ hx ↦
    let ⟨M, hM, hxM⟩ := t.exists_mem_maxProperSubclades_of_mem hcard hx
    Finset.mem_sup.mpr ⟨M, hM, hxM⟩
  bot_notMem h := Finset.not_nonempty_empty (t.nonempty_of_mem ∅ (mem_maxProperSubclades.mp h).1)

theorem two_le_card_maxProperSubclades (t : CladeEquidistantTree X) {C : Finset X}
    (hcard : 1 < C.card) : 2 ≤ (t.maxProperSubclades C).card := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  obtain ⟨M₁, hM₁, _⟩ := t.exists_mem_maxProperSubclades_of_mem hcard hx
  obtain ⟨y, hyC, hyM₁⟩ := Finset.exists_of_ssubset (mem_maxProperSubclades.mp hM₁).2.1
  obtain ⟨M₂, hM₂, hyM₂⟩ := t.exists_mem_maxProperSubclades_of_mem hcard hyC
  exact Finset.one_lt_card.mpr ⟨M₁, hM₁, M₂, hM₂, fun heq ↦ hyM₁ (heq ▸ hyM₂)⟩

theorem exists_lca_eq_of_mem_clades (t : CladeEquidistantTree X) {C : Finset X} (hC : C ∈ t.clades)
    (hcard : 1 < C.card) : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ t.lca a b = C := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  obtain ⟨M, hM, hxM⟩ := t.exists_mem_maxProperSubclades_of_mem hcard hx
  obtain ⟨y, hyC, hyM⟩ := Finset.exists_of_ssubset (mem_maxProperSubclades.mp hM).2.1
  refine ⟨x, hx, y, hyC, fun heq ↦ hyM (heq ▸ hxM),
    Finset.Subset.antisymm (t.lca_subset_of_mem hC hx hyC) ?_⟩; by_contra hnsub
  obtain ⟨M', hM', hsub'⟩ := t.exists_mem_maxProperSubclades_of_ssubset (t.lca_mem_clades x y)
    (Finset.ssubset_iff_subset_ne.mpr ⟨t.lca_subset_of_mem hC hx hyC, fun h ↦ hnsub h.symm.subset⟩)
  have hMM' : M = M' := by
    by_contra hne
    exact Finset.disjoint_left.mp (t.pairwiseDisjoint_maxProperSubclades C hM hM' hne)
      hxM (hsub' (t.left_mem_lca x y))
  exact hyM (hMM' ▸ hsub' (t.right_mem_lca x y))

/-- An equidistant tree is *binary* if every internal clade has two maximal proper subclades. -/
@[expose] def IsBinary (t : CladeEquidistantTree X) : Prop :=
  ∀ C ∈ t.clades, 1 < C.card → (t.maxProperSubclades C).card = 2

theorem isBinary_def (t : CladeEquidistantTree X) :
    t.IsBinary = (∀ C ∈ t.clades, 1 < C.card → (t.maxProperSubclades C).card = 2) := rfl

@[simp, grind =] theorem isBinary_iff (t : CladeEquidistantTree X) :
    t.IsBinary ↔ ∀ C ∈ t.clades, 1 < C.card → (t.maxProperSubclades C).card = 2 := Iff.rfl

theorem toEquidistantTree_isBinary_iff [Nontrivial X] (t : CladeEquidistantTree X) :
    t.toEquidistantTree.toGraph.IsBinary ↔ t.IsBinary := by
  rw [PhylogeneticTreeGraph.isBinary_iff, isBinary_iff]
  have hchild_iff : ∀ u v : PhylogeneticTreeGraph.CladeVert t.clades,
      t.toGraph.isTree.IsChild t.toGraph.root u v ↔ v.val ∈ t.maxProperSubclades u.val := by
    intro u v; dsimp only [toGraph]
    rw [PhylogeneticTreeGraph.ofLaminarClades_isChild_iff, mem_maxProperSubclades]
    refine ⟨fun ⟨hvu, hmin⟩ ↦ ⟨v.property, hvu, fun E hE hEu hvE ↦ by_contra fun hne ↦ ?_⟩,
        fun ⟨_, hvu, hmin⟩ ↦ ⟨hvu, fun w hw hvw ↦ ?_⟩⟩
    · exact hEu.not_subset (hmin E hE (Finset.ssubset_iff_subset_ne.mpr ⟨hvE, Ne.symm hne⟩))
    · obtain ⟨a, ha⟩ := t.nonempty_of_mem v.val v.property
      have hndisj := Finset.not_disjoint_iff.mpr ⟨a, hvw.subset ha, hvu.subset ha⟩
      rcases t.laminar w hw u.val u.property with hwu | huw | hdisj
      · exact (eq_or_ne w u.val).elim (fun h ↦ h ▸ Finset.Subset.refl _) fun hne ↦
          absurd (hmin w hw (Finset.ssubset_iff_subset_ne.mpr ⟨hwu, hne⟩) hvw.subset) hvw.ne'
      · exact huw
      · exact absurd hdisj hndisj
  have hint_iff : ∀ v : PhylogeneticTreeGraph.CladeVert t.clades,
      v ∉ Set.range t.toGraph.leaf ↔ 1 < v.val.card := by
    intro v; dsimp only [toGraph]
    simp only [Set.mem_range, PhylogeneticTreeGraph.ofLaminarClades_leaf, not_exists]
    refine ⟨fun hv ↦ ?_, fun hcard i hi ↦ ?_⟩
    · have hpos := (t.nonempty_of_mem v.val v.property).card_pos
      by_contra hle; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : v.val.card = 1)
      exact hv i (Subtype.ext hi.symm)
    · have := congrArg (fun x : PhylogeneticTreeGraph.CladeVert t.clades ↦ x.val.card) hi
      rw [Finset.card_singleton] at this; omega
  constructor
  · intro hb C hC hcard
    obtain ⟨c₁, c₂, hne, hc⟩ := hb ⟨C, hC⟩ ((hint_iff ⟨C, hC⟩).mpr hcard)
    have hparts : t.maxProperSubclades C = {c₁.val, c₂.val} := by
      ext D; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hD ↦ ?_, ?_⟩
      · have hDc : D ∈ t.clades := (mem_maxProperSubclades.mp hD).1
        rcases (hc ⟨D, hDc⟩).mp ((hchild_iff ⟨C, hC⟩ ⟨D, hDc⟩).mpr hD) with h1 | h2
        · exact Or.inl (congrArg Subtype.val h1)
        · exact Or.inr (congrArg Subtype.val h2)
      · rintro (rfl | rfl)
        · exact (hchild_iff ⟨C, hC⟩ c₁).mp ((hc c₁).mpr (Or.inl rfl))
        · exact (hchild_iff ⟨C, hC⟩ c₂).mp ((hc c₂).mpr (Or.inr rfl))
    rw [hparts, Finset.card_pair (fun h ↦ hne (Subtype.ext h))]
  · intro hb v hv
    obtain ⟨M₁, M₂, hne, hparts⟩ := Finset.card_eq_two.mp (hb v.val v.property ((hint_iff v).mp hv))
    have hM₁ : M₁ ∈ t.clades := (mem_maxProperSubclades.mp (by rw [hparts]; simp)).1
    have hM₂ : M₂ ∈ t.clades := (mem_maxProperSubclades.mp (by rw [hparts]; simp)).1
    refine ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩, fun h ↦ hne (congrArg Subtype.val h), fun c ↦ ?_⟩
    rw [toEquidistantTree_toGraph, hchild_iff v c, hparts, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (Subtype.ext h1)) (fun h2 ↦ Or.inr (Subtype.ext h2)),
      fun h ↦ h.elim (fun h1 ↦ Or.inl (congrArg Subtype.val h1))
        (fun h2 ↦ Or.inr (congrArg Subtype.val h2))⟩

/-- Shift leaf height by `lam / 2` (adding `lam` off-diagonal), preserving clades and depths. -/
noncomputable def shiftHeight (t : CladeEquidistantTree X) (lam : ℝ) : CladeEquidistantTree X where
  height := t.height + lam / 2; clades := t.clades; innerDepth := t.innerDepth
  univ_mem := t.univ_mem; singleton_mem := t.singleton_mem; nonempty_of_mem := t.nonempty_of_mem
  laminar := t.laminar; non_unary := t.non_unary; depth_univ := t.depth_univ
  depth_strict_mono := t.depth_strict_mono; depth_default := t.depth_default

@[simp, grind =] theorem shiftHeight_height (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).height = t.height + lam / 2 := by rfl

@[simp, grind =] theorem shiftHeight_clades (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).clades = t.clades := by rfl

@[simp, grind =] theorem shiftHeight_innerDepth (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).innerDepth = t.innerDepth := by rfl

@[simp, grind =] theorem shiftHeight_lca (t : CladeEquidistantTree X) (lam : ℝ) (a b : X) :
    (t.shiftHeight lam).lca a b = t.lca a b := by rfl

@[simp, grind =] theorem shiftHeight_maxProperSubclades (t : CladeEquidistantTree X) (lam : ℝ)
    (C : Finset X) : (t.shiftHeight lam).maxProperSubclades C = t.maxProperSubclades C := by rfl

@[simp] theorem shiftHeight_zero (t : CladeEquidistantTree X) : t.shiftHeight 0 = t := by
  ext <;> simp

theorem shiftHeight_shiftHeight (t : CladeEquidistantTree X) (lam₁ lam₂ : ℝ) :
    (t.shiftHeight lam₁).shiftHeight lam₂ = t.shiftHeight (lam₁ + lam₂) := by
  ext <;> simp [add_assoc, add_div]

@[simp] theorem shiftHeight_treeDist (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).treeDist = shiftDist t.treeDist lam := by
  ext a b; by_cases hab : a = b; · subst hab; simp
  simp only [treeDist_of_ne _ hab, shiftHeight_height, shiftHeight_innerDepth, shiftHeight_lca,
    shiftDist_of_ne _ _ hab]; ring

theorem isBinary_shiftHeight_iff (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).IsBinary ↔ t.IsBinary := by simp [isBinary_iff]
end Basic

/-! ### 3. Semple–Steel Correspondence -/

section SempleSteel
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Closed dissimilarity ball centered at `a` of radius `r`, always containing `a`. -/
noncomputable def threePointBall (d : X → X → ℝ) (a : X) (r : ℝ) : Finset X :=
  let _ := ‹DecidableEq X›
  ultraBall d a r

theorem threePointBall_eq_ultraBall (d : X → X → ℝ) (a : X) (r : ℝ) :
    threePointBall d a r = ultraBall d a r := by rfl

@[simp] theorem mem_threePointBall {d : X → X → ℝ} {a x : X} {r : ℝ} :
    x ∈ threePointBall d a r ↔ x = a ∨ d a x ≤ r := by
  rw [threePointBall_eq_ultraBall, mem_ultraBall_iff]

omit [Fintype X] [DecidableEq X] in
/-- Maximum off-diagonal dissimilarity over a finset `C` (`0` if `C.card ≤ 1`). -/
@[expose] noncomputable def pairDiam (d : X → X → ℝ) (C : Finset X) : ℝ :=
  if h : C.offDiag.Nonempty then C.offDiag.sup' h fun p ↦ d p.1 p.2 else 0

omit [Fintype X] [DecidableEq X] in
private lemma pairDiam_le_of_forall (d : X → X → ℝ) {C : Finset X} {r : ℝ} (h : C.offDiag.Nonempty)
    (hle : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d x y ≤ r) : pairDiam d C ≤ r := by
  simp only [pairDiam, h, ↓reduceDIte]; exact Finset.sup'_le h _ fun p hp ↦
    let ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp hp; hle p.1 hx p.2 hy hxy

omit [Fintype X] [DecidableEq X] in
private lemma le_pairDiam (d : X → X → ℝ) {C : Finset X} {x y : X}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) : d x y ≤ pairDiam d C := by
  have hmem : (x, y) ∈ C.offDiag := Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩
  have hne : C.offDiag.Nonempty := ⟨(x, y), hmem⟩
  simp only [pairDiam, hne, ↓reduceDIte]; exact Finset.le_sup' (fun p : X × X ↦ d p.1 p.2) hmem

private lemma pairDiam_ball_eq {d : X → X → ℝ} (hd : IsThreePoint d) {a b : X} (hab : a ≠ b) :
    pairDiam d (threePointBall d a (d a b)) = d a b := by
  have ha : a ∈ threePointBall d a (d a b) := mem_threePointBall.mpr (Or.inl rfl)
  have hb : b ∈ threePointBall d a (d a b) := mem_threePointBall.mpr (Or.inr le_rfl)
  apply le_antisymm _ (le_pairDiam d ha hb hab)
  refine pairDiam_le_of_forall d ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩ fun
    x hx y hy hxy ↦ ?_
  rw [threePointBall_eq_ultraBall] at hx hy
  rw [← ultraBall_eq_of_mem hd.isThreePointUltrametric hx, mem_ultraBall_iff] at hy
  exact hy.resolve_left (Ne.symm hxy)

/-- Canonical clade family generated by singletons and pairwise closed balls of `d`. -/
noncomputable def threePointClades (d : X → X → ℝ) : Finset (Finset X) :=
  (Finset.univ.image fun a : X ↦ ({a} : Finset X)) ∪
    Finset.univ.offDiag.image fun p : X × X ↦ threePointBall d p.1 (d p.1 p.2)

omit [Fintype X] [DecidableEq X] in
private lemma singleton_ssubset_of_mem {C : Finset X} {x : X} (hx : x ∈ C) (hc : 1 < C.card) :
    ({x} : Finset X) ⊂ C := Finset.ssubset_iff_subset_ne.mpr
  ⟨Finset.singleton_subset_iff.mpr hx, fun h ↦ by rw [← h, Finset.card_singleton] at hc; omega⟩

/-- Reconstruct a `CladeEquidistantTree X` from a three-point dissimilarity function
`d : X → X → ℝ`. -/
noncomputable def ofThreePoint [Nonempty X] (d : X → X → ℝ) (hd : IsThreePoint d) :
    CladeEquidistantTree X where
  height := pairDiam d Finset.univ / 2; clades := threePointClades d
  innerDepth C := if C ∈ threePointClades d ∧ 1 < C.card then
    (pairDiam d Finset.univ - pairDiam d C) / 2 else 0
  univ_mem := by
    by_cases hne : (Finset.univ : Finset X).offDiag.Nonempty
    · obtain ⟨⟨a, b⟩, hp, hmax⟩ := Finset.exists_mem_eq_sup' hne fun q : X × X ↦ d q.1 q.2
      have hball : threePointBall d a (d a b) = Finset.univ := by
        ext x; simp only [Finset.mem_univ, iff_true, mem_threePointBall]
        by_cases hxp : x = a; · exact Or.inl hxp
        have hmem : (a, x) ∈ (Finset.univ : Finset X).offDiag :=
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ x, Ne.symm hxp⟩
        exact Or.inr ((Finset.le_sup' (fun q : X × X ↦ d q.1 q.2) hmem).trans hmax.le)
      exact hball ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    · obtain ⟨a⟩ := ‹Nonempty X›
      have huniv : (Finset.univ : Finset X) = {a} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; by_contra hne_xa
        exact hne ⟨(x, a), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne_xa⟩⟩
      exact huniv ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  singleton_mem a := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  nonempty_of_mem C hC := by
    rcases Finset.mem_union.mp hC with h1 | h2
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1; exact Finset.singleton_nonempty a
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h2; exact ⟨p.1, mem_threePointBall.mpr (Or.inl rfl)⟩
  laminar C₁ h₁ C₂ h₂ := by
    rcases Finset.mem_union.mp h₁ with hs₁ | hb₁
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs₁; by_cases ha : a ∈ C₂
      · exact Or.inl (Finset.singleton_subset_iff.mpr ha)
      · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr ha))
    · rcases Finset.mem_union.mp h₂ with hs₂ | hb₂
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs₂; by_cases hb : b ∈ C₁
        · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hb))
        · exact Or.inr (Or.inr (Finset.disjoint_singleton_right.mpr hb))
      · obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hb₁
        obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hb₂
        simp only [threePointBall_eq_ultraBall]
        rcases le_total (d p₁.1 p₁.2) (d p₂.1 p₂.2) with hle | hle
        · exact (ultraBall_subset_or_disjoint hd.isThreePointUltrametric hle).elim
            (fun hd ↦ Or.inr (Or.inr hd)) Or.inl
        · exact (ultraBall_subset_or_disjoint hd.isThreePointUltrametric hle).elim
            (fun hd ↦ Or.inr (Or.inr hd.symm)) (fun hs ↦ Or.inr (Or.inl hs))
  non_unary C hC hcard := by
    rcases Finset.mem_union.mp hC with hs | hb
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs; simp at hcard
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨{p.1}, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        {p.2}, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        singleton_ssubset_of_mem (mem_threePointBall.mpr (Or.inl rfl)) hcard,
        singleton_ssubset_of_mem (mem_threePointBall.mpr (Or.inr le_rfl)) hcard,
        fun h ↦ (Finset.mem_offDiag.mp hp).2.2 (Finset.singleton_injective h)⟩
  depth_univ := by by_cases hcard : 1 < (Finset.univ : Finset X).card <;> simp
  depth_strict_mono C₁ h₁ C₂ h₂ hcard hss := by
    have hcard₂ : 1 < C₂.card := hcard.trans (Finset.card_lt_card hss)
    simp only [h₁, h₂, hcard, hcard₂, and_self, ↓reduceIte]
    have hball : ∃ a b, a ≠ b ∧ C₁ = threePointBall d a (d a b) := by
      rcases Finset.mem_union.mp h₁ with hs | hb
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs; simp at hcard
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
        exact ⟨p.1, p.2, (Finset.mem_offDiag.mp hp).2.2, rfl⟩
    obtain ⟨a, b, hab, rfl⟩ := hball; obtain ⟨z, hzC₂, hzC₁⟩ := Finset.exists_of_ssubset hss
    have haC₂ : a ∈ C₂ := hss.subset (mem_threePointBall.mpr (Or.inl rfl))
    have hza : z ≠ a := fun h ↦ hzC₁ (h ▸ mem_threePointBall.mpr (Or.inl rfl))
    have hlt : d a b < d a z := by
      by_contra hle; exact hzC₁ (mem_threePointBall.mpr (Or.inr (le_of_not_gt hle)))
    linarith [pairDiam_ball_eq hd hab, le_pairDiam d haC₂ hzC₂ hza.symm]
  depth_default C hC := by
    rcases hC with hmem | hle; · simp [hmem]
    have hnc : ¬ 1 < C.card := Nat.not_lt.mpr hle; simp [hnc]

@[simp] theorem ofThreePoint_height [Nonempty X] (d : X → X → ℝ) (hd : IsThreePoint d) :
    (ofThreePoint d hd).height = pairDiam d Finset.univ / 2 := by rfl

@[simp] theorem ofThreePoint_clades [Nonempty X] (d : X → X → ℝ) (hd : IsThreePoint d) :
    (ofThreePoint d hd).clades = threePointClades d := by rfl

private lemma lca_ofThreePoint [Nonempty X] {d : X → X → ℝ} (hd : IsThreePoint d)
    {a b : X} (hab : a ≠ b) : (ofThreePoint d hd).lca a b = threePointBall d a (d a b) := by
  have hp : (a, b) ∈ (Finset.univ : Finset X).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩
  apply Finset.Subset.antisymm ((ofThreePoint d hd).lca_subset_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    (mem_threePointBall.mpr (Or.inl rfl)) (mem_threePointBall.mpr (Or.inr le_rfl)))
  have hlca := (ofThreePoint d hd).lca_mem_clades a b
  have hcard := (ofThreePoint d hd).one_lt_card_lca_of_ne hab; rw [ofThreePoint_clades] at hlca
  rcases Finset.mem_union.mp hlca with hs | hb
  · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hs; rw [← hx, Finset.card_singleton] at hcard; omega
  · obtain ⟨p, _, heq⟩ := Finset.mem_image.mp hb
    have ha_in : a ∈ ultraBall d p.1 (d p.1 p.2) := by
      rw [← threePointBall_eq_ultraBall, heq]; exact (ofThreePoint d hd).left_mem_lca a b
    have hb_in : b ∈ ultraBall d p.1 (d p.1 p.2) := by
      rw [← threePointBall_eq_ultraBall, heq]; exact (ofThreePoint d hd).right_mem_lca a b
    rw [threePointBall_eq_ultraBall] at heq ⊢
    rw [← heq, ← ultraBall_eq_of_mem hd.isThreePointUltrametric ha_in]
    rw [← ultraBall_eq_of_mem hd.isThreePointUltrametric ha_in, mem_ultraBall_iff] at hb_in
    have hle := hb_in.resolve_left (Ne.symm hab)
    intro z hz; rw [mem_ultraBall_iff] at hz ⊢; exact hz.imp id fun h ↦ h.trans hle

/-- The tree distance of `ofThreePoint d hd` recovers `d` exactly. -/
@[simp] theorem ofThreePoint_treeDist [Nonempty X] (d : X → X → ℝ) (hd : IsThreePoint d) :
    (ofThreePoint d hd).treeDist = d := by
  ext a b; by_cases hab : a = b; · subst hab; simp [hd.diag]
  have hmem := (ofThreePoint d hd).lca_mem_clades a b
  have hcard := (ofThreePoint d hd).one_lt_card_lca_of_ne hab
  rw [ofThreePoint_clades, lca_ofThreePoint hd hab] at hmem; rw [lca_ofThreePoint hd hab] at hcard
  rw [treeDist_of_ne _ hab, ofThreePoint_height]
  change 2 * (pairDiam d Finset.univ / 2 - (if (ofThreePoint d hd).lca a b ∈ threePointClades d ∧
    1 < ((ofThreePoint d hd).lca a b).card then
    (pairDiam d Finset.univ - pairDiam d ((ofThreePoint d hd).lca a b)) / 2 else 0)) = d a b
  rw [lca_ofThreePoint hd hab]; simp only [hmem, hcard, and_self, ↓reduceIte,
    pairDiam_ball_eq hd hab]; ring

private lemma ball_treeDist_eq_lca (t : CladeEquidistantTree X) {a b : X} (hab : a ≠ b) :
    threePointBall t.treeDist a (t.treeDist a b) = t.lca a b := by
  ext x; simp only [mem_threePointBall]
  by_cases hxa : x = a; · rw [hxa]; exact ⟨fun _ ↦ t.left_mem_lca a b, fun _ ↦ Or.inl rfl⟩
  refine ⟨fun h ↦ ?_, fun hx ↦ Or.inr ?_⟩
  · rcases h with hxa' | hle; · exact absurd hxa' hxa
    by_contra hxnot; rcases t.laminar (t.lca a b) (t.lca_mem_clades a b) (t.lca a x)
      (t.lca_mem_clades a x) with hsub | hsub | hdisj
    · have hss : t.lca a b ⊂ t.lca a x := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun heq ↦ hxnot (heq ▸ t.right_mem_lca a x)⟩
      have hlt := t.depth_strict_mono (t.lca a b) (t.lca_mem_clades a b) (t.lca a x)
        (t.lca_mem_clades a x) (t.one_lt_card_lca_of_ne hab) hss
      rw [t.treeDist_of_ne (Ne.symm hxa), t.treeDist_of_ne hab] at hle; linarith
    · exact hxnot (hsub (t.right_mem_lca a x))
    · exact Finset.disjoint_left.mp hdisj (t.left_mem_lca a b) (t.left_mem_lca a x)
  · rw [t.treeDist_of_ne (Ne.symm hxa), t.treeDist_of_ne hab]
    linarith [t.innerDepth_le_of_subset (t.lca_mem_clades a x) (t.lca_mem_clades a b)
      (t.one_lt_card_lca_of_ne (Ne.symm hxa))
      (t.lca_subset_of_mem (t.lca_mem_clades a b) (t.left_mem_lca a b) hx)]

private lemma pairDiam_treeDist_eq (t : CladeEquidistantTree X) {C : Finset X} (hC : C ∈ t.clades)
    (hcard : 1 < C.card) : pairDiam t.treeDist C = 2 * (t.height - t.innerDepth C) := by
  obtain ⟨a, ha, b, hb, hab, hlca⟩ := t.exists_lca_eq_of_mem_clades hC hcard; apply le_antisymm
  · refine pairDiam_le_of_forall t.treeDist ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩ fun
      x hx y hy hxy ↦ ?_
    rw [t.treeDist_of_ne hxy]; linarith [t.innerDepth_le_of_subset (t.lca_mem_clades x y) hC
      (t.one_lt_card_lca_of_ne hxy) (t.lca_subset_of_mem hC hx hy)]
  · have hle := le_pairDiam t.treeDist ha hb hab; rwa [t.treeDist_of_ne hab, hlca] at hle

/-- Every equidistant tree `t` is reconstructed up to a leaf-height shift by `ofThreePoint`. -/
theorem ofThreePoint_treeDist_eq_shiftHeight [Nonempty X] (t : CladeEquidistantTree X) :
    ofThreePoint t.treeDist t.treeDist_isThreePoint = t.shiftHeight
      (2 * ((ofThreePoint t.treeDist t.treeDist_isThreePoint).height - t.height)) := by
  have hclades : threePointClades t.treeDist = t.clades := by
    apply Finset.Subset.antisymm
    · intro C hC; rcases Finset.mem_union.mp hC with hs | hb
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs; exact t.singleton_mem a
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
        rw [ball_treeDist_eq_lca t (Finset.mem_offDiag.mp hp).2.2]; exact t.lca_mem_clades p.1 p.2
    · intro C hC; rcases Nat.lt_trichotomy C.card 1 with h0 | h1 | hgt
      · exfalso; have hpos := Finset.Nonempty.card_pos (t.nonempty_of_mem C hC); omega
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      · obtain ⟨a, _, b, _, hab, hlca⟩ := t.exists_lca_eq_of_mem_clades hC hgt
        rw [← hlca, ← ball_treeDist_eq_lca t hab]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩, rfl⟩)
  ext C; · simp
  · simp [hclades]
  · change (if C ∈ threePointClades t.treeDist ∧ 1 < C.card then
      (pairDiam t.treeDist Finset.univ - pairDiam t.treeDist C) / 2 else 0) = t.innerDepth C
    by_cases hmem : C ∈ t.clades
    · by_cases hcard : 1 < C.card
      · have hdiam_univ : pairDiam t.treeDist Finset.univ = 2 * t.height := by
          rw [pairDiam_treeDist_eq t t.univ_mem (lt_of_lt_of_le hcard (Finset.card_le_univ C)),
            t.depth_univ, sub_zero]
        have hmem' : C ∈ threePointClades t.treeDist := hclades ▸ hmem
        simp only [hmem', hcard, and_self, ↓reduceIte, hdiam_univ,
          pairDiam_treeDist_eq t hmem hcard]; ring
      · simp only [hcard, and_false, ↓reduceIte]
        rw [t.depth_default C (Or.inr (Nat.le_of_not_lt hcard))]
    · have hmem' : C ∉ threePointClades t.treeDist := fun hm ↦ hmem (hclades ▸ hm)
      simp only [hmem', false_and, ↓reduceIte]; rw [t.depth_default C (Or.inl hmem)]

/-- Semple–Steel reconstruction: for `2 ≤ Fintype.card X`, `t` is uniquely determined by
`t.treeDist`. -/
@[simp] theorem ofThreePoint_treeDist_eq [Nonempty X] (t : CladeEquidistantTree X)
    (hcard : 2 ≤ Fintype.card X) : ofThreePoint t.treeDist t.treeDist_isThreePoint = t := by
  have hht : (ofThreePoint t.treeDist t.treeDist_isThreePoint).height = t.height := by
    have huniv : 1 < (Finset.univ : Finset X).card := by rw [Finset.card_univ]; omega
    rw [ofThreePoint_height, pairDiam_treeDist_eq t t.univ_mem huniv, t.depth_univ, sub_zero]; ring
  have hshift := ofThreePoint_treeDist_eq_shiftHeight t
  rwa [hht, sub_self, mul_zero, shiftHeight_zero] at hshift

/-- Semple–Steel correspondence: when `2 ≤ Fintype.card X`, equidistant trees on `X` are in
bijection with three-point dissimilarity maps on `X`. -/
noncomputable def equivThreePoint (hcard : 2 ≤ Fintype.card X) :
    CladeEquidistantTree X ≃ {d : X → X → ℝ // IsThreePoint d} where
  toFun t := ⟨t.treeDist, t.treeDist_isThreePoint⟩
  invFun d := @ofThreePoint X _ _ (Fintype.card_pos_iff.mp (by omega)) d.val d.property
  left_inv t := @ofThreePoint_treeDist_eq X _ _ (Fintype.card_pos_iff.mp (by omega)) t hcard
  right_inv d := Subtype.ext (@ofThreePoint_treeDist X _ _
    (Fintype.card_pos_iff.mp (by omega)) d.val d.property)

@[simp] theorem equivThreePoint_apply (hcard : 2 ≤ Fintype.card X) (t : CladeEquidistantTree X) :
    (equivThreePoint hcard t).val = t.treeDist := by rfl

@[simp] theorem equivThreePoint_symm_apply [Nonempty X] (hcard : 2 ≤ Fintype.card X)
    (d : {d : X → X → ℝ // IsThreePoint d}) :
    (equivThreePoint hcard).symm d = ofThreePoint d.val d.property := by rfl
end SempleSteel

section QuotientEquiv
/-- Setoid on `CladeEquidistantTree X` identifying trees differing by a leaf-height shift. -/
@[expose] noncomputable def shiftSetoid (X : Type*) [Fintype X] [DecidableEq X] :
    Setoid (CladeEquidistantTree X) where
  r t₁ t₂ := ∃ lam : ℝ, t₁.shiftHeight lam = t₂
  iseqv := ⟨fun t ↦ ⟨0, t.shiftHeight_zero⟩, fun ⟨lam, h⟩ ↦ ⟨-lam, by
    rw [← h, CladeEquidistantTree.shiftHeight_shiftHeight, add_neg_cancel,
      CladeEquidistantTree.shiftHeight_zero]⟩, fun ⟨lam₁, h₁⟩ ⟨lam₂, h₂⟩ ↦ ⟨lam₁ + lam₂, by
    rw [← h₂, ← h₁, CladeEquidistantTree.shiftHeight_shiftHeight]⟩⟩

/-- Setoid on three-point functions identifying maps differing by an off-diagonal constant. -/
@[expose] def distShiftSetoid (X : Type*) [DecidableEq X] :
    Setoid {d : X → X → ℝ // IsThreePoint d} where
  r d₁ d₂ := ∃ lam : ℝ, d₂.val = shiftDist d₁.val lam
  iseqv := ⟨fun d ↦ ⟨0, (shiftDist_zero d.property.diag).symm⟩, fun {d₁ _} ⟨lam, h⟩ ↦ ⟨-lam, by
    rw [h, shiftDist_shiftDist, add_neg_cancel, shiftDist_zero d₁.property.diag]⟩,
    fun ⟨lam₁, h₁⟩ ⟨lam₂, h₂⟩ ↦ ⟨lam₁ + lam₂, by rw [h₂, h₁, shiftDist_shiftDist]⟩⟩

/-- Quotient Semple–Steel correspondence modulo constant leaf-height shifts. -/
@[expose] noncomputable def shiftQuotEquiv (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X] :
    Quotient (shiftSetoid X) ≃ Quotient (distShiftSetoid X) where
  toFun := Quotient.lift
    (fun t ↦ Quotient.mk (distShiftSetoid X) ⟨t.treeDist, t.treeDist_isThreePoint⟩)
    fun t₁ t₂ ⟨lam, h⟩ ↦ Quotient.sound ⟨lam, by
      change t₂.treeDist = shiftDist t₁.treeDist lam
      rw [← h, CladeEquidistantTree.shiftHeight_treeDist]⟩
  invFun := Quotient.lift
    (fun d ↦ Quotient.mk (shiftSetoid X) (CladeEquidistantTree.ofThreePoint d.val d.property))
    fun d₁ d₂ ⟨lam, h⟩ ↦ by
      rcases d₂ with ⟨d₂, hd₂⟩; apply Quotient.sound
      let t₁ := (CladeEquidistantTree.ofThreePoint d₁.val d₁.property).shiftHeight lam
      have htree : t₁.treeDist = d₂ := by
        simp only [t₁, CladeEquidistantTree.shiftHeight_treeDist,
          CladeEquidistantTree.ofThreePoint_treeDist, ← h]
      have hsame := congrArg (fun p : {d : X → X → ℝ // IsThreePoint d} ↦
        CladeEquidistantTree.ofThreePoint p.val p.property) (Subtype.ext htree.symm :
        (⟨d₂, hd₂⟩ : {d : X → X → ℝ // IsThreePoint d}) = ⟨t₁.treeDist, t₁.treeDist_isThreePoint⟩)
      dsimp only at hsame; rw [hsame, CladeEquidistantTree.ofThreePoint_treeDist_eq_shiftHeight t₁,
        CladeEquidistantTree.shiftHeight_shiftHeight]; exact ⟨_, rfl⟩
  left_inv := Quotient.ind fun t ↦ Quotient.sound
    ((shiftSetoid X).symm ⟨_, (CladeEquidistantTree.ofThreePoint_treeDist_eq_shiftHeight t).symm⟩)
  right_inv := Quotient.ind fun d ↦ Quotient.sound ⟨0, by simp [shiftDist_zero d.property.diag]⟩
end QuotientEquiv

/-! ### 4. Internal Node Depths and Coarse Type -/

section CoarseType
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Non-root internal clades of an equidistant tree (`1 < C.card` and `C ≠ Finset.univ`). -/
def nonRootInnerClades (t : CladeEquidistantTree X) : Finset (Finset X) :=
  t.clades.filter fun C ↦ 1 < C.card ∧ C ≠ Finset.univ

theorem nonRootInnerClades_def (t : CladeEquidistantTree X) :
    t.nonRootInnerClades = t.clades.filter fun C ↦ 1 < C.card ∧ C ≠ Finset.univ := by rfl

@[simp, grind =] theorem mem_nonRootInnerClades {t : CladeEquidistantTree X} {C : Finset X} :
    C ∈ t.nonRootInnerClades ↔ C ∈ t.clades ∧ 1 < C.card ∧ C ≠ Finset.univ := by
  simp [nonRootInnerClades]

/-- All internal clades of an equidistant tree (`1 < C.card`). -/
def innerClades (t : CladeEquidistantTree X) : Finset (Finset X) :=
  t.clades.filter fun C ↦ 1 < C.card

theorem innerClades_def (t : CladeEquidistantTree X) :
    t.innerClades = t.clades.filter fun C ↦ 1 < C.card := by rfl

@[simp, grind =] theorem mem_innerClades {t : CladeEquidistantTree X} {C : Finset X} :
    C ∈ t.innerClades ↔ C ∈ t.clades ∧ 1 < C.card := by simp [innerClades]

theorem nonRootInnerClades_subset_innerClades (t : CladeEquidistantTree X) :
    t.nonRootInnerClades ⊆ t.innerClades := fun _ hC ↦
  mem_innerClades.mpr ⟨(mem_nonRootInnerClades.mp hC).1, (mem_nonRootInnerClades.mp hC).2.1⟩

theorem three_le_card_of_nonRootInnerClades_nonempty {t : CladeEquidistantTree X}
    (h : t.nonRootInnerClades.Nonempty) : 3 ≤ Fintype.card X := by
  obtain ⟨C, hC⟩ := h; rw [mem_nonRootInnerClades] at hC
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C, hC.2.2⟩)
  rw [Finset.card_univ] at hlt; omega

/-- Minimum depth $\nu(t)$ among non-root internal clades (`0` when there are none). -/
noncomputable def minInnerDepth (t : CladeEquidistantTree X) : ℝ :=
  if h : t.nonRootInnerClades.Nonempty then t.nonRootInnerClades.inf' h t.innerDepth else 0

theorem minInnerDepth_def (t : CladeEquidistantTree X) : t.minInnerDepth =
    if h : t.nonRootInnerClades.Nonempty then t.nonRootInnerClades.inf' h t.innerDepth
    else 0 := by rfl

theorem minInnerDepth_pos (t : CladeEquidistantTree X) (h : t.nonRootInnerClades.Nonempty) :
    0 < t.minInnerDepth := by
  simp only [minInnerDepth, h, ↓reduceDIte, Finset.lt_inf'_iff]
  intro C hC; rcases mem_nonRootInnerClades.mp hC with ⟨hm, hc, hn⟩
  exact t.innerDepth_pos_of_mem hm hc hn

theorem minInnerDepth_le (t : CladeEquidistantTree X)
    {C : Finset X} (hC : C ∈ t.nonRootInnerClades) :
    t.minInnerDepth ≤ t.innerDepth C := by
  have hne : t.nonRootInnerClades.Nonempty := ⟨C, hC⟩
  simp only [minInnerDepth, hne, ↓reduceDIte]; exact Finset.inf'_le t.innerDepth hC

/-- Maximum depth $\eta(t)$ among all internal clades (`0` when there are none). -/
noncomputable def maxInnerDepth (t : CladeEquidistantTree X) : ℝ :=
  if h : t.innerClades.Nonempty then t.innerClades.sup' h t.innerDepth else 0

theorem maxInnerDepth_def (t : CladeEquidistantTree X) : t.maxInnerDepth =
    if h : t.innerClades.Nonempty then t.innerClades.sup' h t.innerDepth else 0 := by rfl

theorem maxInnerDepth_nonneg (t : CladeEquidistantTree X) : 0 ≤ t.maxInnerDepth := by
  by_cases h : t.innerClades.Nonempty
  · simp only [maxInnerDepth, h, ↓reduceDIte]
    obtain ⟨C, hC⟩ := h; exact (t.innerDepth_nonneg C).trans (Finset.le_sup' t.innerDepth hC)
  · simp [maxInnerDepth, h]

theorem le_maxInnerDepth (t : CladeEquidistantTree X) {C : Finset X} (hC : C ∈ t.innerClades) :
    t.innerDepth C ≤ t.maxInnerDepth := by
  have hne : t.innerClades.Nonempty := ⟨C, hC⟩
  simp only [maxInnerDepth, hne, ↓reduceDIte]; exact Finset.le_sup' t.innerDepth hC

theorem minInnerDepth_le_maxInnerDepth (t : CladeEquidistantTree X)
    (h : t.nonRootInnerClades.Nonempty) : t.minInnerDepth ≤ t.maxInnerDepth :=
  let ⟨_, hC⟩ := h; (t.minInnerDepth_le hC).trans
    (t.le_maxInnerDepth (t.nonRootInnerClades_subset_innerClades hC))

theorem maxInnerDepth_pos (t : CladeEquidistantTree X) (h : t.nonRootInnerClades.Nonempty) :
    0 < t.maxInnerDepth := (t.minInnerDepth_pos h).trans_le (t.minInnerDepth_le_maxInnerDepth h)

@[simp] theorem shiftHeight_nonRootInnerClades (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).nonRootInnerClades = t.nonRootInnerClades := by rfl

@[simp] theorem shiftHeight_innerClades (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).innerClades = t.innerClades := by rfl

@[simp, grind =] theorem shiftHeight_minInnerDepth (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).minInnerDepth = t.minInnerDepth := by rfl

@[simp, grind =] theorem shiftHeight_maxInnerDepth (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).maxInnerDepth = t.maxInnerDepth := by rfl

/-- The *coarse type* of an equidistant tree `t`: maximal proper subclades of `Finset.univ`. -/
def coarseType (t : CladeEquidistantTree X) : Finset (Finset X) := t.maxProperSubclades Finset.univ

theorem coarseType_def (t : CladeEquidistantTree X) :
    t.coarseType = t.maxProperSubclades Finset.univ := by rfl

@[simp, grind =] theorem mem_coarseType {t : CladeEquidistantTree X} {P : Finset X} :
    P ∈ t.coarseType ↔
      P ∈ t.clades ∧ P ⊂ Finset.univ ∧ ∀ E ∈ t.clades, E ⊂ Finset.univ → P ⊆ E → E = P :=
  mem_maxProperSubclades

theorem mem_coarseType_nonempty (t : CladeEquidistantTree X)
    {P : Finset X} (hP : P ∈ t.coarseType) :
    P.Nonempty := t.nonempty_of_mem P (mem_coarseType.mp hP).1

theorem pairwiseDisjoint_coarseType (t : CladeEquidistantTree X) :
    (t.coarseType : Set (Finset X)).PairwiseDisjoint id :=
  t.pairwiseDisjoint_maxProperSubclades Finset.univ

theorem biUnion_coarseType (t : CladeEquidistantTree X) (hcard : 2 ≤ Fintype.card X) :
    t.coarseType.biUnion id = Finset.univ :=
  (t.maxProperSubcladesPartition (by rw [Finset.card_univ]; omega)).biUnion_parts

/-- The coarse type of an equidistant tree with at least two taxa as a `Finpartition`. -/
def coarseTypePartition (t : CladeEquidistantTree X) (hcard : 2 ≤ Fintype.card X) :
    Finpartition (Finset.univ : Finset X) :=
  t.maxProperSubcladesPartition (by rw [Finset.card_univ]; omega)

@[simp] theorem parts_coarseTypePartition (t : CladeEquidistantTree X)
    (hcard : 2 ≤ Fintype.card X) :
    (t.coarseTypePartition hcard).parts = t.coarseType := by rfl

@[simp, grind =] theorem shiftHeight_coarseType (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).coarseType = t.coarseType := by rfl

@[simp] theorem toEquidistantTree_innerDepth [Nontrivial X] (t : CladeEquidistantTree X)
    (v : PhylogeneticTreeGraph.CladeVert t.clades) :
    t.toEquidistantTree.innerDepth v = t.innerDepth v.val := by
  classical
  by_cases hv : v ∈ Set.range t.toEquidistantTree.toGraph.leaf
  · obtain ⟨i, rfl⟩ := hv
    rw [t.toEquidistantTree.innerDepth_leaf]
    have hleaf : (t.toEquidistantTree.toGraph.leaf i).val = {i} := by
      rw [toEquidistantTree_toGraph]; dsimp only [toGraph]
      rw [PhylogeneticTreeGraph.ofLaminarClades_leaf]
    rw [hleaf, t.depth_default {i} (Or.inr (by simp))]
  · rw [t.toEquidistantTree.innerDepth_of_notMem_range_leaf hv, t.toEquidistantTree_root_height]
    rw [toEquidistantTree_toGraph] at hv
    change t.height - (if v ∈ Set.range t.toGraph.leaf then 0
      else t.height - t.innerDepth v.val) = t.innerDepth v.val
    simp only [hv, ↓reduceIte]; ring

private lemma toEquidistantTree_mem_innerVerts_iff [Nontrivial X] (t : CladeEquidistantTree X)
    {v : PhylogeneticTreeGraph.CladeVert t.clades} :
    v ∈ t.toEquidistantTree.innerVerts ↔ v.val ∈ t.innerClades := by
  rw [EquidistantTree.mem_innerVerts_iff, mem_innerClades, toEquidistantTree_toGraph]
  dsimp only [toGraph]
  simp only [Set.mem_range, PhylogeneticTreeGraph.ofLaminarClades_leaf, not_exists, v.property,
      true_and]
  refine ⟨fun hv ↦ ?_, fun hcard i hi ↦ ?_⟩
  · have hpos := (t.nonempty_of_mem v.val v.property).card_pos
    by_contra hle; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : v.val.card = 1)
    exact hv i (Subtype.ext hi.symm)
  · have := congrArg (fun x : PhylogeneticTreeGraph.CladeVert t.clades ↦ x.val.card) hi
    rw [Finset.card_singleton] at this; omega

private lemma toEquidistantTree_mem_nonRootInnerVerts_iff [Nontrivial X]
    (t : CladeEquidistantTree X) {v : PhylogeneticTreeGraph.CladeVert t.clades} :
    v ∈ t.toEquidistantTree.nonRootInnerVerts ↔ v.val ∈ t.nonRootInnerClades := by
  have hv_int := t.toEquidistantTree_mem_innerVerts_iff (v := v)
  rw [EquidistantTree.mem_innerVerts_iff, mem_innerClades] at hv_int
  rw [EquidistantTree.mem_nonRootInnerVerts_iff, mem_nonRootInnerClades, hv_int]
  rw [toEquidistantTree_toGraph]; dsimp only [toGraph]
  rw [PhylogeneticTreeGraph.ofLaminarClades_root, ne_eq, Subtype.ext_iff]
  simp only [v.property, true_and, and_comm]

@[simp] theorem toEquidistantTree_minInnerDepth [Nontrivial X] (t : CladeEquidistantTree X) :
    t.toEquidistantTree.minInnerDepth = t.minInnerDepth := by
  classical
  by_cases h : t.nonRootInnerClades.Nonempty
  · have h' : t.toEquidistantTree.nonRootInnerVerts.Nonempty :=
      let ⟨C, hC⟩ := h
      ⟨⟨C, (mem_nonRootInnerClades.mp hC).1⟩,
        t.toEquidistantTree_mem_nonRootInnerVerts_iff.mpr hC⟩
    simp only [EquidistantTree.minInnerDepth_def, minInnerDepth_def, h', h, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]; intro C hC
      exact (Finset.inf'_le t.toEquidistantTree.innerDepth
        (t.toEquidistantTree_mem_nonRootInnerVerts_iff.mpr hC)).trans_eq
        (t.toEquidistantTree_innerDepth ⟨C, (mem_nonRootInnerClades.mp hC).1⟩)
    · rw [Finset.le_inf'_iff]; intro v hv
      rw [t.toEquidistantTree_innerDepth v]
      exact Finset.inf'_le t.innerDepth (t.toEquidistantTree_mem_nonRootInnerVerts_iff.mp hv)
  · have h' : ¬ t.toEquidistantTree.nonRootInnerVerts.Nonempty := fun ⟨v, hv⟩ ↦
      h ⟨v.val, t.toEquidistantTree_mem_nonRootInnerVerts_iff.mp hv⟩
    simp only [EquidistantTree.minInnerDepth_def, minInnerDepth_def, h', h, ↓reduceDIte]

@[simp] theorem toEquidistantTree_maxInnerDepth [Nontrivial X] (t : CladeEquidistantTree X) :
    t.toEquidistantTree.maxInnerDepth = t.maxInnerDepth := by
  classical
  by_cases h : t.innerClades.Nonempty
  · have h' : t.toEquidistantTree.innerVerts.Nonempty :=
      let ⟨C, hC⟩ := h
      ⟨⟨C, (mem_innerClades.mp hC).1⟩, t.toEquidistantTree_mem_innerVerts_iff.mpr hC⟩
    simp only [EquidistantTree.maxInnerDepth_def, maxInnerDepth_def, h', h, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; intro v hv
      rw [t.toEquidistantTree_innerDepth v]
      exact Finset.le_sup' t.innerDepth (t.toEquidistantTree_mem_innerVerts_iff.mp hv)
    · rw [Finset.sup'_le_iff]; intro C hC
      exact (t.toEquidistantTree_innerDepth ⟨C, (mem_innerClades.mp hC).1⟩).symm.trans_le
        (Finset.le_sup' t.toEquidistantTree.innerDepth
          (t.toEquidistantTree_mem_innerVerts_iff.mpr hC))
  · have h' : ¬ t.toEquidistantTree.innerVerts.Nonempty := fun ⟨v, hv⟩ ↦
      h ⟨v.val, t.toEquidistantTree_mem_innerVerts_iff.mp hv⟩
    simp only [EquidistantTree.maxInnerDepth_def, maxInnerDepth_def, h', h, ↓reduceDIte]

@[simp] theorem toEquidistantTree_coarseType [Nontrivial X] (t : CladeEquidistantTree X) :
    t.toEquidistantTree.coarseType = t.coarseType := by
  ext P
  rw [EquidistantTree.coarseType_def, PhylogeneticTreeGraph.mem_coarseType_iff_maxProper,
    mem_coarseType]
  have hclades : ∀ C, C ∈ t.toEquidistantTree.toGraph.clades ↔ C ∈ t.clades := fun C ↦ by
    rw [PhylogeneticTreeGraph.mem_clades_iff]
    refine ⟨?_, fun hC ↦ ⟨⟨C, hC⟩, t.toEquidistantTree_cladeOf ⟨C, hC⟩⟩⟩
    rintro ⟨v, rfl⟩; rw [t.toEquidistantTree_cladeOf v]; exact v.property
  simp only [hclades]

theorem card_coarseType_of_isBinary (t : CladeEquidistantTree X) (hb : t.IsBinary)
    (hcard : 2 ≤ Fintype.card X) : t.coarseType.card = 2 := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp hcard
  rw [← t.toEquidistantTree_coarseType, EquidistantTree.coarseType_def]
  exact t.toEquidistantTree.toGraph.card_coarseType_of_isBinary
    ((t.toEquidistantTree_isBinary_iff).mpr hb) hcard

theorem mem_coarseType_singleton_or_depth_ge (t : CladeEquidistantTree X) {P : Finset X}
    (hP : P ∈ t.coarseType) :
    P.card = 1 ∨ ∃ C ∈ t.clades, P ⊆ C ∧ t.minInnerDepth ≤ t.innerDepth C := by
  have hmem := (mem_coarseType.mp hP).1; have hss := (mem_coarseType.mp hP).2.1
  have hpos := Finset.Nonempty.card_pos (t.nonempty_of_mem P hmem)
  by_cases h1 : P.card = 1; · exact Or.inl h1
  exact Or.inr ⟨P, hmem, Finset.Subset.rfl,
    t.minInnerDepth_le (mem_nonRootInnerClades.mpr ⟨hmem, by omega, hss.ne⟩)⟩

/-- Coarsest-partition property of `coarseType`. -/
theorem le_coarseTypePartition (t : CladeEquidistantTree X) (h : t.nonRootInnerClades.Nonempty)
    (Q : Finpartition (Finset.univ : Finset X))
    (hQ : ∀ P ∈ Q.parts, P.card = 1 ∨ ∃ C ∈ t.clades, P ⊆ C ∧ t.minInnerDepth ≤ t.innerDepth C) :
    Q ≤ t.coarseTypePartition
      (by have := three_le_card_of_nonRootInnerClades_nonempty h; omega) := by
  have hcard : 3 ≤ Fintype.card X := three_le_card_of_nonRootInnerClades_nonempty h
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h' : t.toEquidistantTree.nonRootInnerVerts.Nonempty :=
    let ⟨C, hC⟩ := h
    ⟨⟨C, (mem_nonRootInnerClades.mp hC).1⟩, t.toEquidistantTree_mem_nonRootInnerVerts_iff.mpr hC⟩
  have hQ' : ∀ P ∈ Q.parts, P.card = 1 ∨
      ∃ v, P ⊆ t.toEquidistantTree.toGraph.cladeOf v ∧
        t.toEquidistantTree.minInnerDepth ≤ t.toEquidistantTree.innerDepth v := by
    intro P hP; rcases hQ P hP with h1 | ⟨C, hC, hPC, hdepth⟩
    · exact Or.inl h1
    · refine Or.inr ⟨⟨C, hC⟩, by rwa [t.toEquidistantTree_cladeOf], ?_⟩
      rwa [t.toEquidistantTree_minInnerDepth, t.toEquidistantTree_innerDepth]
  have hle := t.toEquidistantTree.le_coarseTypePartition h' Q hQ'
  intro P hP; obtain ⟨M, hM, hPM⟩ := hle hP
  rw [EquidistantTree.parts_coarseTypePartition, t.toEquidistantTree_coarseType] at hM
  exact ⟨M, hM, hPM⟩

theorem lca_eq_univ_of_mem_coarseType_ne (t : CladeEquidistantTree X) {P Q : Finset X}
    (hP : P ∈ t.coarseType) (hQ : Q ∈ t.coarseType) (hPQ : P ≠ Q)
    {a b : X} (ha : a ∈ P) (hb : b ∈ Q) : t.lca a b = Finset.univ := by
  have hab : a ≠ b := fun heq ↦
    Finset.disjoint_left.mp (t.pairwiseDisjoint_coarseType hP hQ hPQ) ha (heq ▸ hb)
  have : Nontrivial X := ⟨⟨a, b, hab⟩⟩
  rw [← t.toEquidistantTree_lca a b]
  rw [← t.toEquidistantTree_coarseType, EquidistantTree.coarseType_def] at hP hQ
  rw [t.toEquidistantTree.toGraph.lca_eq_root_of_mem_coarseType_ne hP hQ hPQ ha hb,
    t.toEquidistantTree_toGraph]
  dsimp only [toGraph]
  exact congrArg Subtype.val (PhylogeneticTreeGraph.ofLaminarClades_root _ _ _ _ _)

theorem treeDist_lt_of_mem_coarseType (t : CladeEquidistantTree X) (ht : 0 < t.height)
    {P : Finset X} (hP : P ∈ t.coarseType) {a b : X} (ha : a ∈ P) (hb : b ∈ P) :
    t.treeDist a b < 2 * t.height := by
  obtain ⟨c, hc⟩ := Finset.exists_of_ssubset (mem_coarseType.mp hP).2.1
  have : Nontrivial X := ⟨⟨a, c, fun heq ↦ hc.2 (heq ▸ ha)⟩⟩
  rw [← t.toEquidistantTree_treeDist, ← t.toEquidistantTree_root_height]
  rw [← t.toEquidistantTree_root_height] at ht
  rw [← t.toEquidistantTree_coarseType] at hP
  exact t.toEquidistantTree.treeDist_lt_of_mem_coarseType ht hP ha hb

theorem treeDist_eq_of_mem_coarseType_ne (t : CladeEquidistantTree X) {P Q : Finset X}
    (hP : P ∈ t.coarseType) (hQ : Q ∈ t.coarseType) (hPQ : P ≠ Q)
    {a b : X} (ha : a ∈ P) (hb : b ∈ Q) : t.treeDist a b = 2 * t.height := by
  have hab : a ≠ b := fun heq ↦
    Finset.disjoint_left.mp (t.pairwiseDisjoint_coarseType hP hQ hPQ) ha (heq ▸ hb)
  have : Nontrivial X := ⟨⟨a, b, hab⟩⟩
  rw [← t.toEquidistantTree_treeDist, ← t.toEquidistantTree_root_height]
  rw [← t.toEquidistantTree_coarseType] at hP hQ
  exact t.toEquidistantTree.treeDist_eq_of_mem_coarseType_ne hP hQ hPQ ha hb

/-- Normalized height-$\eta(t)$ within-part strict bound. -/
theorem treeDist_shifted_lt_of_mem_coarseType (t : CladeEquidistantTree X)
    (h : t.nonRootInnerClades.Nonempty) {P : Finset X} (hP : P ∈ t.coarseType)
    {a b : X} (ha : a ∈ P) (hb : b ∈ P) :
    (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).treeDist a b < 2 * t.maxInnerDepth := by
  have hht : 0 < (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).height := by
    simp only [shiftHeight_height]; linarith [t.maxInnerDepth_pos h]
  have hlt := (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).treeDist_lt_of_mem_coarseType
    hht (by rw [shiftHeight_coarseType]; exact hP) ha hb; rw [shiftHeight_height] at hlt; linarith

/-- Normalized height-$\eta(t)$ cross-part equality. -/
theorem treeDist_shifted_eq_of_mem_coarseType_ne (t : CladeEquidistantTree X) {P Q : Finset X}
    (hP : P ∈ t.coarseType) (hQ : Q ∈ t.coarseType) (hPQ : P ≠ Q)
    {a b : X} (ha : a ∈ P) (hb : b ∈ Q) :
    (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).treeDist a b = 2 * t.maxInnerDepth := by
  have heq := (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).treeDist_eq_of_mem_coarseType_ne
    (by rw [shiftHeight_coarseType]; exact hP) (by rw [shiftHeight_coarseType]; exact hQ) hPQ ha hb
  rw [shiftHeight_height] at heq; linarith

/-- Converse of the coarse-type split characterization. -/
theorem eq_coarseType_of_treeDist_split (t : CladeEquidistantTree X) (hcard : 2 ≤ Fintype.card X)
    (π : Finpartition (Finset.univ : Finset X)) (hπ : 2 ≤ π.parts.card) (h : ℝ)
    (hwithin : ∀ P ∈ π.parts, ∀ a ∈ P, ∀ b ∈ P, t.treeDist a b < 2 * h)
    (hcross : ∀ P ∈ π.parts, ∀ Q ∈ π.parts, P ≠ Q → ∀ a ∈ P, ∀ b ∈ Q, t.treeDist a b = 2 * h) :
    π.parts = t.coarseType ∧ h = t.height := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp hcard
  rw [← t.toEquidistantTree_treeDist] at hwithin hcross
  rw [← t.toEquidistantTree_coarseType, ← t.toEquidistantTree_root_height]
  exact t.toEquidistantTree.eq_coarseType_of_treeDist_split hcard π hπ h hwithin hcross

/-- Normalized height-$\eta(t)$ converse of the coarse-type split characterization. -/
theorem eq_coarseType_of_shifted_treeDist_split (t : CladeEquidistantTree X)
    (hcard : 2 ≤ Fintype.card X) (π : Finpartition (Finset.univ : Finset X))
    (hπ : 2 ≤ π.parts.card) (h : ℝ)
    (hwithin : ∀ P ∈ π.parts, ∀ a ∈ P, ∀ b ∈ P,
      (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).treeDist a b < 2 * h)
    (hcross : ∀ P ∈ π.parts, ∀ Q ∈ π.parts, P ≠ Q → ∀ a ∈ P, ∀ b ∈ Q,
      (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).treeDist a b = 2 * h) :
    π.parts = t.coarseType ∧ h = t.maxInnerDepth := by
  have res := (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).eq_coarseType_of_treeDist_split
    hcard π hπ h hwithin hcross
  rw [shiftHeight_coarseType, shiftHeight_height] at res; exact ⟨res.1, by linarith [res.2]⟩

/-- Full characterization of `π.parts = t.coarseType` via the height-split condition. -/
theorem parts_eq_coarseType_iff (t : CladeEquidistantTree X) (hcard : 2 ≤ Fintype.card X)
    (ht : 0 < t.height) (π : Finpartition (Finset.univ : Finset X)) (hπ : 2 ≤ π.parts.card) :
    π.parts = t.coarseType ↔ ∃ h : ℝ,
        (∀ P ∈ π.parts, ∀ a ∈ P, ∀ b ∈ P, t.treeDist a b < 2 * h) ∧
        (∀ P ∈ π.parts, ∀ Q ∈ π.parts, P ≠ Q → ∀ a ∈ P, ∀ b ∈ Q, t.treeDist a b = 2 * h) := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp hcard
  rw [← t.toEquidistantTree_coarseType, ← t.toEquidistantTree_treeDist]
  rw [← t.toEquidistantTree_root_height] at ht
  exact t.toEquidistantTree.parts_eq_coarseType_iff hcard ht π hπ
end CoarseType

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Pairwise distance matrix `(2, 4, 6, 4, 6, 6)` on `Fin 4` over `ℕ`. -/
@[expose] def caterpillarFourNatDist (a b : Fin 4) : ℕ :=
  if a = b then 0 else if a.val < 2 ∧ b.val < 2 then 2 else if a.val < 3 ∧ b.val < 3 then 4 else 6

/-- Three-point property for the `(2, 4, 6, 4, 6, 6)` distance matrix on `Fin 4`. -/
theorem caterpillarFourDist_isThreePoint :
    IsThreePoint (fun a b : Fin 4 ↦ (caterpillarFourNatDist a b : ℝ)) := by
  rw [isThreePoint_iff_max_le]
  refine ⟨fun a b ↦ ?_, fun a ↦ by simp [caterpillarFourNatDist], fun a b c hab hac hbc ↦ ?_⟩
  · have h : caterpillarFourNatDist a b = caterpillarFourNatDist b a := by
      dsimp [caterpillarFourNatDist]; by_cases he : a = b; · subst he; simp
      simp only [he, Ne.symm he, ↓reduceIte]
      by_cases h1 : a.val < 2 <;> by_cases h2 : b.val < 2 <;>
        by_cases h3 : a.val < 3 <;> by_cases h4 : b.val < 3 <;> simp [h1, h2, h3, h4]
    exact congrArg Nat.cast h
  · have h : caterpillarFourNatDist a c ≤
        max (caterpillarFourNatDist a b) (caterpillarFourNatDist b c) := by
      dsimp [caterpillarFourNatDist]; simp only [hab, hac, hbc, ↓reduceIte]
      by_cases ha3 : a.val < 3 <;> by_cases hb3 : b.val < 3 <;> by_cases hc3 : c.val < 3
      · by_cases ha2 : a.val < 2 <;> by_cases hb2 : b.val < 2 <;> by_cases hc2 : c.val < 2 <;>
          (split_ifs <;> omega)
      all_goals (split_ifs <;> omega)
    exact_mod_cast h

/-- Concrete 4-taxon binary caterpillar tree of height `3` with distances `(2, 4, 6, 4, 6, 6)`. -/
noncomputable def caterpillarFourTree : CladeEquidistantTree (Fin 4) :=
  ofThreePoint (fun a b : Fin 4 ↦ (caterpillarFourNatDist a b : ℝ))
    caterpillarFourDist_isThreePoint

/-- The leaf height of `caterpillarFourTree` is `3`. -/
theorem caterpillarFourTree_height : caterpillarFourTree.height = 3 := by
  change pairDiam (fun a b : Fin 4 ↦ (caterpillarFourNatDist a b : ℝ)) Finset.univ / 2 = 3
  have hdiam : pairDiam (fun a b : Fin 4 ↦ (caterpillarFourNatDist a b : ℝ)) Finset.univ = 6 := by
    apply le_antisymm
    · refine pairDiam_le_of_forall _
        ⟨((0 : Fin 4), (3 : Fin 4)),
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by decide⟩⟩
        fun x _ y _ _ ↦ ?_
      fin_cases x <;> fin_cases y <;> norm_num [caterpillarFourNatDist]
    · exact (by norm_num [caterpillarFourNatDist] :
          (6 : ℝ) ≤ (caterpillarFourNatDist (0 : Fin 4) (3 : Fin 4) : ℝ)).trans
        (le_pairDiam (fun a b : Fin 4 ↦ (caterpillarFourNatDist a b : ℝ))
          (Finset.mem_univ (0 : Fin 4)) (Finset.mem_univ (3 : Fin 4)) (by decide))
  rw [hdiam]; norm_num

/-- Exact pairwise distance vector `(2, 4, 6, 4, 6, 6)` for `caterpillarFourTree`. -/
theorem caterpillarFourTree_treeDist :
    caterpillarFourTree.treeDist 0 1 = 2 ∧ caterpillarFourTree.treeDist 0 2 = 4 ∧
    caterpillarFourTree.treeDist 0 3 = 6 ∧ caterpillarFourTree.treeDist 1 2 = 4 ∧
    caterpillarFourTree.treeDist 1 3 = 6 ∧ caterpillarFourTree.treeDist 2 3 = 6 := by
  have h := ofThreePoint_treeDist (fun a b : Fin 4 ↦ (caterpillarFourNatDist a b : ℝ))
    caterpillarFourDist_isThreePoint
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [show caterpillarFourTree.treeDist = _ from h]; norm_num [caterpillarFourNatDist]

/-- Shifting `caterpillarFourTree` by `-5` produces negative off-diagonal distances while preserving
`IsThreePoint`. -/
theorem caterpillarFourTree_shifted_negative :
    (caterpillarFourTree.shiftHeight (-5)).treeDist 0 1 < 0 ∧
    IsThreePoint (caterpillarFourTree.shiftHeight (-5)).treeDist := by
  refine ⟨?_, (caterpillarFourTree.shiftHeight (-5)).treeDist_isThreePoint⟩
  rw [shiftHeight_treeDist, shiftDist_of_ne _ _ (by decide), caterpillarFourTree_treeDist.1]
  norm_num

private lemma laminar_singleton_left {X : Type*} (x : X) (C : Finset X) :
    {x} ⊆ C ∨ C ⊆ {x} ∨ Disjoint {x} C := by
  classical
  by_cases hx : x ∈ C
  · exact Or.inl (Finset.singleton_subset_iff.mpr hx)
  · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr hx))

private lemma fin3_singleton_ssubset_univ (x : Fin 3) : ({x} : Finset (Fin 3)) ⊂ Finset.univ := by
  fin_cases x <;> exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
    first
    | (have hm : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := h ▸ Finset.mem_univ 1; simp at hm)
    | (have hm : (0 : Fin 3) ∈ ({1} : Finset (Fin 3)) := h ▸ Finset.mem_univ 0; simp at hm)
    | (have hm : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) := h ▸ Finset.mem_univ 0; simp at hm)⟩

/-- Concrete 3-taxon star tree on `Fin 3` of height `1`. -/
def starTreeThree : CladeEquidistantTree (Fin 3) where
  height := 1; clades := {Finset.univ, {0}, {1}, {2}}; innerDepth _ := 0
  univ_mem := by simp
  singleton_mem x := by fin_cases x <;> simp
  nonempty_of_mem C hC := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · exact ⟨0, Finset.mem_univ _⟩
    · exact ⟨0, Finset.mem_singleton_self _⟩
    · exact ⟨1, Finset.mem_singleton_self _⟩
    · exact ⟨2, Finset.mem_singleton_self _⟩
  laminar C₁ h₁ _ _ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁
    rcases h₁ with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (Finset.subset_univ _))
    all_goals exact laminar_singleton_left _ _
  non_unary C hC hcard := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · exact ⟨{0}, by simp, {1}, by simp, fin3_singleton_ssubset_univ 0,
        fin3_singleton_ssubset_univ 1, by decide⟩
    all_goals simp at hcard
  depth_univ := rfl
  depth_strict_mono C₁ h₁ C₂ _ hcard hss := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁
    rcases h₁ with rfl | rfl | rfl | rfl
    · exact absurd (Finset.card_le_card (Finset.subset_univ C₂))
        (not_le_of_gt (Finset.card_lt_card hss))
    all_goals simp at hcard
  depth_default _ _ := rfl

private lemma starTreeThree_singleton_coarse (x : Fin 3) :
    ({x} : Finset (Fin 3)) ∈ starTreeThree.coarseType := by
  rw [coarseType_def, mem_maxProperSubclades]
  refine ⟨starTreeThree.singleton_mem x, fin3_singleton_ssubset_univ x, fun E hE hss hsub ↦ ?_⟩
  simp only [starTreeThree, Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl; · exact absurd rfl hss.ne
  all_goals fin_cases x <;> first | rfl |
    (exfalso; simp only [Finset.singleton_subset_iff, Finset.mem_singleton] at hsub; revert hsub
     decide)

/-- `starTreeThree` is not binary, has empty `nonRootInnerClades`, zero depth extrema, and
coarse type `{{0}, {1}, {2}}` of cardinality `3`. -/
theorem starTreeThree_invariants :
    ¬ starTreeThree.IsBinary ∧ starTreeThree.nonRootInnerClades = ∅ ∧
    starTreeThree.minInnerDepth = 0 ∧ starTreeThree.maxInnerDepth = 0 ∧
    starTreeThree.coarseType = {{0}, {1}, {2}} ∧ starTreeThree.coarseType.card = 3 := by
  have hcoarse : starTreeThree.coarseType = {{0}, {1}, {2}} := by
    ext D; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro hD; have hmem := (mem_coarseType.mp hD).1; have hss := (mem_coarseType.mp hD).2.1
      simp only [starTreeThree, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl; · exact absurd rfl hss.ne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;> exact starTreeThree_singleton_coarse _
  have hnonroot : starTreeThree.nonRootInnerClades = ∅ := by
    ext C
    simp only [mem_nonRootInnerClades, starTreeThree, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl | rfl | rfl) hcard hne; · exact hne rfl
    all_goals simp at hcard
  have hnotbin : ¬ starTreeThree.IsBinary := fun hb ↦ by
    have hc : starTreeThree.coarseType.card = 2 := hb Finset.univ starTreeThree.univ_mem (by decide)
    rw [hcoarse] at hc; revert hc; decide
  have hmin : starTreeThree.minInnerDepth = 0 := by
    simp only [minInnerDepth, hnonroot, Finset.not_nonempty_empty, ↓reduceDIte]
  have hmax : starTreeThree.maxInnerDepth = 0 := by
    have huniv : Finset.univ ∈ starTreeThree.innerClades :=
      mem_innerClades.mpr ⟨starTreeThree.univ_mem, by decide⟩
    have hne : starTreeThree.innerClades.Nonempty := ⟨Finset.univ, huniv⟩
    simp only [maxInnerDepth, hne, ↓reduceDIte]
    exact le_antisymm (Finset.sup'_le hne _ fun _ _ ↦ rfl.le)
      (Finset.le_sup' starTreeThree.innerDepth huniv)
  exact ⟨hnotbin, hnonroot, hmin, hmax, hcoarse, by rw [hcoarse]; decide⟩

/-- Negative witness: the path metric on `Fin 3` (`0 - 1 - 2` with `d 0 2 = 2`) fails
`IsThreePoint`. -/
theorem not_isThreePoint_pathThree :
    ¬ IsThreePoint (fun a b : Fin 3 ↦ |(a : ℝ) - (b : ℝ)|) := by
  intro h; have hle := h.max_le_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2); norm_num at hle

/-- Sharpness witness: nonnegativity is essential for the unrestricted ultrametric inequality. -/
theorem exists_isThreePoint_neg_offDiag :
    ∃ d : Fin 2 → Fin 2 → ℝ,
      IsThreePoint d ∧ ¬ (∀ a b c : Fin 2, d a c ≤ max (d a b) (d b c)) := by
  refine ⟨fun a b ↦ if a = b then 0 else -2, ?_, fun h ↦ ?_⟩
  · rw [isThreePoint_iff_max_le]; refine ⟨fun a b ↦ by fin_cases a <;> fin_cases b <;> simp,
      fun a ↦ by simp, fun a b c hab hac hbc ↦ by omega⟩
  · have h0 := h 0 1 0; simp at h0; norm_num at h0
end Witnesses
end CladeEquidistantTree

end PhylogeneticTree

end
