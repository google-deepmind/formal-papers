module

public import PaperLib.Combinatorics.DenseGraphLimits.RateFunction
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import Mathlib.Data.Fintype.BigOperators
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Triangle
import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Regularity
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Color-Bucket Edge Partitions and Frieze--Kannan Bucket Estimates

Finite-graph vertex colorings, unordered edge-bucket decompositions of the complete graph on
`Fin n`, color-fiber block-average step graphons, and quantitative binomial tail / diagonal
regularization estimates supporting the Chatterjee--Varadhan upper bound:

1. **Color pairs and unordered edge buckets** (`upperColorPairs`, `edgeColorPair`, `colorPart`,
   `orderedPairEdges`, `colorBucketEdges`): partitioning `(⊤ : SimpleGraph (Fin n)).edgeFinset`
   by ordered color pair `(min (c u) (c v), max (c u) (c v))`, with exact cardinality identities
   on off-diagonal pairs (`a < b`) and diagonal blocks (`(a, a)`).
2. **Regularity colorings and rate evaluation** (`colorStepGraphon`, `weak_regularity_coloring`,
   `graphonRate_colorStepGraphon`): realizing Frieze--Kannan weak regularity as a vertex coloring
   `c : Fin n → Fin (4 ^ ⌈1 / δ ^ 2⌉)` and evaluating `n ^ 2 * graphonRate p (colorStepGraphon ...)`
   over color rectangles.
3. **Color-bucket probability and diagonal error control** (`colorBucketGraphs`,
   `measureReal_binomialRandom_colorBucketGraphs_le`, `sum_upperColorPairs_bernoulliRate_ge`):
   independent binomial product bounds over color buckets and uniform asymptotic control of
   diagonal-block normalization (`k ^ 2` vs `k * (k - 1)`) via uniform continuity of
   `bernoulliRate p` on `[0, 1]`.

## Main declarations

- `TauCeti.DenseGraphLimits.upperColorPairs`, `TauCeti.DenseGraphLimits.edgeColorPair`,
  `TauCeti.DenseGraphLimits.colorPart`, `TauCeti.DenseGraphLimits.orderedPairEdges`,
  `TauCeti.DenseGraphLimits.colorBucketEdges`, `TauCeti.DenseGraphLimits.colorStepGraphon`,
  `TauCeti.DenseGraphLimits.colorBucketGraphs`: color-bucket edge partition and regularity
  coloring definitions.
- `TauCeti.DenseGraphLimits.weak_regularity_coloring`: Frieze--Kannan weak regularity coloring on
  `Fin n` with `4 ^ ⌈1 / δ ^ 2⌉` colors.
- `TauCeti.DenseGraphLimits.measureReal_binomialRandom_colorBucketGraphs_le`: exact
  binomial-bucket probability upper bound under `SimpleGraph.binomialRandom (Fin n) p`.
- `TauCeti.DenseGraphLimits.sum_upperColorPairs_bernoulliRate_ge`: uniform asymptotic comparison
  between `n ^ 2 * graphonRate p (colorStepGraphon n Kmax c G)` and the color-bucket rate sum.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set

open scoped unitInterval

namespace TauCeti

namespace DenseGraphLimits

/-! ### 1. Ordered color pairs, color fibers, and edge buckets -/

section ColorBuckets

/-- Ordered pairs `(a, b) : Fin Kmax × Fin Kmax` with `a ≤ b`. -/
def upperColorPairs (Kmax : ℕ) : Finset (Fin Kmax × Fin Kmax) :=
  Finset.univ.filter fun q ↦ q.1 ≤ q.2

@[simp, grind =]
theorem mem_upperColorPairs {Kmax : ℕ} {q : Fin Kmax × Fin Kmax} :
    q ∈ upperColorPairs Kmax ↔ q.1 ≤ q.2 := by
  simp [upperColorPairs]

/-- Ordered color pair `(min (c u) (c v), max (c u) (c v))` attached to an unordered pair
`s(u, v) : Sym2 (Fin n)`. -/
def edgeColorPair {n Kmax : ℕ} (c : Fin n → Fin Kmax) (e : Sym2 (Fin n)) :
    Fin Kmax × Fin Kmax :=
  Sym2.lift ⟨fun u v ↦ (min (c u) (c v), max (c u) (c v)), fun u v ↦ by
    simp [min_comm, max_comm]⟩ e

@[simp, grind =]
theorem edgeColorPair_mk {n Kmax : ℕ} (c : Fin n → Fin Kmax) (u v : Fin n) :
    edgeColorPair c s(u, v) = (min (c u) (c v), max (c u) (c v)) := by
  rfl

/-- Every edge color pair lies in `upperColorPairs Kmax`. -/
theorem edgeColorPair_mem_upperColorPairs {n Kmax : ℕ} (c : Fin n → Fin Kmax)
    (e : Sym2 (Fin n)) : edgeColorPair c e ∈ upperColorPairs Kmax := by
  induction e using Sym2.ind with
  | _ u v => simp

/-- Color class `{v : Fin n | c v = a}` of vertices assigned color `a`. -/
def colorPart {n Kmax : ℕ} (c : Fin n → Fin Kmax) (a : Fin Kmax) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ c v = a

@[simp, grind =]
theorem mem_colorPart {n Kmax : ℕ} {c : Fin n → Fin Kmax} {a : Fin Kmax} {v : Fin n} :
    v ∈ colorPart c a ↔ c v = a := by
  simp [colorPart]

/-- The sizes of the color classes `colorPart c a` sum to `n`. -/
theorem sum_card_colorPart {n Kmax : ℕ} (c : Fin n → Fin Kmax) :
    ∑ a : Fin Kmax, (colorPart c a).card = n := by
  have h := Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) c (fun _ ↦ (1 : ℕ))
  simpa [colorPart] using h

/-- Number of ordered adjacent pairs `(u, v) ∈ A ×ˢ B` in `G`. -/
def orderedPairEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) : ℕ :=
  ((A ×ˢ B).filter fun z ↦ G.Adj z.1 z.2).card

/-- Ordered-pair edge counts are symmetric in `A` and `B`. -/
theorem orderedPairEdges_comm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) : orderedPairEdges G A B = orderedPairEdges G B A := by
  refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hz ⊢
    exact ⟨⟨hz.1.2, hz.1.1⟩, hz.2.symm⟩
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hz ⊢
    exact ⟨⟨hz.1.2, hz.1.1⟩, hz.2.symm⟩

/-- Ordered-pair edge counts are bounded by `A.card * B.card`. -/
theorem orderedPairEdges_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) : orderedPairEdges G A B ≤ A.card * B.card :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_product A B)

/-- Subset of edges of the complete graph `⊤` on `Fin n` whose endpoints have ordered color pair
`q`. -/
def colorBucketEdges {n Kmax : ℕ} (c : Fin n → Fin Kmax) (q : Fin Kmax × Fin Kmax) :
    Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset.filter fun e ↦ edgeColorPair c e = q

@[simp, grind =]
theorem mem_colorBucketEdges {n Kmax : ℕ} {c : Fin n → Fin Kmax} {q : Fin Kmax × Fin Kmax}
    {e : Sym2 (Fin n)} :
    e ∈ colorBucketEdges c q ↔ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset ∧ edgeColorPair c e = q :=
  Finset.mem_filter

/-- Every color bucket is contained in the edge set of `⊤`. -/
theorem colorBucketEdges_subset_top {n Kmax : ℕ} (c : Fin n → Fin Kmax)
    (q : Fin Kmax × Fin Kmax) : colorBucketEdges c q ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
  Finset.filter_subset _ _

private lemma sym2_out_eq_or_swap {α : Type*} (z : α × α) :
    (s(z.1, z.2)).out = z ∨ (s(z.1, z.2)).out = z.swap := by
  have hmk : s((s(z.1, z.2)).out.1, (s(z.1, z.2)).out.2) = s(z.1, z.2) :=
    Sym2.mk_fst_out_snd_out s(z.1, z.2)
  rw [Sym2.eq_iff] at hmk
  rcases hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Prod.ext h1 h2)

/-- For distinct colors `a < b`, edges of `S` in bucket `(a, b)` are in bijection with ordered
adjacent pairs `(u, v) ∈ colorPart c a ×ˢ colorPart c b`. -/
theorem card_inter_colorBucketEdges_lt {n Kmax : ℕ} (c : Fin n → Fin Kmax)
    (S : SimpleGraph (Fin n)) [DecidableRel S.Adj] {a b : Fin Kmax} (hab : a < b) :
    (S.edgeFinset ∩ colorBucketEdges c (a, b)).card =
      orderedPairEdges S (colorPart c a) (colorPart c b) := by
  refine (Finset.card_nbij' (fun z : Fin n × Fin n ↦ s(z.1, z.2))
    (fun e ↦ if c e.out.1 ≤ c e.out.2 then e.out else e.out.swap) ?_ ?_ ?_ ?_).symm
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_colorPart] at hz
    have hne : z.1 ≠ z.2 := S.ne_of_adj hz.2
    simp only [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_edgeFinset, mem_colorBucketEdges,
      edgeColorPair_mk]
    refine ⟨hz.2, hne, ?_⟩
    rw [hz.1.1, hz.1.2, min_eq_left hab.le, max_eq_right hab.le]
  · intro e he
    rw [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_edgeFinset, mem_colorBucketEdges] at he
    have hrep : s(e.out.1, e.out.2) = e := Sym2.mk_fst_out_snd_out e
    have hadj : S.Adj e.out.1 e.out.2 := by
      have h := he.1
      rwa [← hrep] at h
    have hcol : (min (c e.out.1) (c e.out.2), max (c e.out.1) (c e.out.2)) = (a, b) := by
      have h := he.2.2
      rwa [← hrep, edgeColorPair_mk] at h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_colorPart]
    split_ifs with hle
    · rw [min_eq_left hle, max_eq_right hle, Prod.mk.injEq] at hcol
      exact ⟨hcol, hadj⟩
    · have hlt : c e.out.2 < c e.out.1 := lt_of_not_ge hle
      rw [min_eq_right hlt.le, max_eq_left hlt.le, Prod.mk.injEq] at hcol
      exact ⟨⟨hcol.1, hcol.2⟩, hadj.symm⟩
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_colorPart] at hz
    dsimp only
    rcases sym2_out_eq_or_swap z with h1 | h2
    · rw [h1, ite_eq_left (by rw [hz.1.1, hz.1.2]; exact hab.le)]
    · rw [h2, Prod.fst_swap, Prod.snd_swap,
        ite_eq_right (by rw [hz.1.1, hz.1.2]; exact not_le.2 hab), Prod.swap_swap]
  · intro e _
    dsimp only
    split_ifs
    · exact Sym2.mk_fst_out_snd_out e
    · rw [Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap]
      exact Sym2.mk_fst_out_snd_out e

/-- For `a < b`, the complete-graph bucket `colorBucketEdges c (a, b)` has size
`(colorPart c a).card * (colorPart c b).card`. -/
theorem card_top_colorBucketEdges_lt {n Kmax : ℕ} (c : Fin n → Fin Kmax)
    {a b : Fin Kmax} (hab : a < b) :
    (colorBucketEdges c (a, b)).card = (colorPart c a).card * (colorPart c b).card := by
  have hinter : (⊤ : SimpleGraph (Fin n)).edgeFinset ∩ colorBucketEdges c (a, b) =
      colorBucketEdges c (a, b) :=
    Finset.inter_eq_right.2 (colorBucketEdges_subset_top c (a, b))
  rw [← hinter, card_inter_colorBucketEdges_lt c (⊤ : SimpleGraph (Fin n)) hab, orderedPairEdges]
  have hfilt : ((colorPart c a ×ˢ colorPart c b).filter
      fun z : Fin n × Fin n ↦ (⊤ : SimpleGraph (Fin n)).Adj z.1 z.2) =
      colorPart c a ×ˢ colorPart c b := by
    rw [Finset.filter_eq_self]
    intro z hz heq
    simp only [Finset.mem_product, mem_colorPart] at hz
    exact hab.ne (hz.1.symm.trans ((congrArg c heq).trans hz.2))
  rw [hfilt, Finset.card_product]

/-- On a diagonal color pair `(a, a)`, twice the number of edges of `S` in bucket `(a, a)`
equals the number of ordered adjacent pairs inside `colorPart c a`. -/
theorem two_mul_card_inter_colorBucketEdges_diag {n Kmax : ℕ} (c : Fin n → Fin Kmax)
    (S : SimpleGraph (Fin n)) [DecidableRel S.Adj] (a : Fin Kmax) :
    2 * (S.edgeFinset ∩ colorBucketEdges c (a, a)).card =
      orderedPairEdges S (colorPart c a) (colorPart c a) := by
  let E : Finset (Fin n × Fin n) := (colorPart c a ×ˢ colorPart c a).filter fun z ↦ S.Adj z.1 z.2
  have hlt_gt : (E.filter fun z ↦ z.1 < z.2).card = (E.filter fun z ↦ z.2 < z.1).card := by
    refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter, E, Finset.mem_product] at hz ⊢
      exact ⟨⟨⟨hz.1.1.2, hz.1.1.1⟩, hz.1.2.symm⟩, hz.2⟩
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter, E, Finset.mem_product] at hz ⊢
      exact ⟨⟨⟨hz.1.1.2, hz.1.1.1⟩, hz.1.2.symm⟩, hz.2⟩
  have hsplit : E.card =
      (E.filter fun z ↦ z.1 < z.2).card + (E.filter fun z ↦ z.2 < z.1).card := by
    have hdisj : Disjoint (E.filter fun z ↦ z.1 < z.2) (E.filter fun z ↦ z.2 < z.1) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact (h1.2.trans h2.2).false
    have hunion : (E.filter fun z ↦ z.1 < z.2) ∪ (E.filter fun z ↦ z.2 < z.1) = E := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨?_, fun hz ↦ ?_⟩
      · rintro (h | h) <;> exact h.1
      · rcases lt_trichotomy z.1 z.2 with h1 | hdiag | h2
        · exact Or.inl ⟨hz, h1⟩
        · exact False.elim (S.ne_of_adj (Finset.mem_filter.1 hz).2 hdiag)
        · exact Or.inr ⟨hz, h2⟩
    conv_lhs => rw [← hunion]
    exact Finset.card_union_of_disjoint hdisj
  have hbij : (E.filter fun z ↦ z.1 < z.2).card =
      (S.edgeFinset ∩ colorBucketEdges c (a, a)).card := by
    refine Finset.card_nbij' (fun z ↦ s(z.1, z.2))
      (fun e ↦ if e.out.1 < e.out.2 then e.out else e.out.swap) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter, E, Finset.mem_product, mem_colorPart] at hz
      simp only [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_edgeFinset,
        mem_colorBucketEdges, edgeColorPair_mk]
      exact ⟨hz.1.2, hz.2.ne, by rw [hz.1.1.1, hz.1.1.2, min_self, max_self]⟩
    · intro e he
      rw [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_edgeFinset, mem_colorBucketEdges] at he
      have hrep : s(e.out.1, e.out.2) = e := Sym2.mk_fst_out_snd_out e
      have hcol : (min (c e.out.1) (c e.out.2), max (c e.out.1) (c e.out.2)) = (a, a) := by
        have h := he.2.2
        rwa [← hrep, edgeColorPair_mk] at h
      have hmin : min (c e.out.1) (c e.out.2) = a := (Prod.mk.inj hcol).1
      have hmax : max (c e.out.1) (c e.out.2) = a := (Prod.mk.inj hcol).2
      have hc1 : c e.out.1 = a := le_antisymm (hmax ▸ le_max_left _ _) (hmin ▸ min_le_left _ _)
      have hc2 : c e.out.2 = a := le_antisymm (hmax ▸ le_max_right _ _) (hmin ▸ min_le_right _ _)
      have hadj : S.Adj e.out.1 e.out.2 := by
        have h := he.1
        rwa [← hrep] at h
      have hne : e.out.1 ≠ e.out.2 := S.ne_of_adj hadj
      simp only [Finset.mem_coe, Finset.mem_filter, E, Finset.mem_product, mem_colorPart]
      split_ifs with hlt
      · exact ⟨⟨⟨hc1, hc2⟩, hadj⟩, hlt⟩
      · exact ⟨⟨⟨hc2, hc1⟩, hadj.symm⟩, lt_of_le_of_ne (not_lt.1 hlt) hne.symm⟩
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_filter] at hz
      dsimp only
      rcases sym2_out_eq_or_swap z with h1 | h2
      · rw [h1, ite_eq_left hz.2]
      · rw [h2, Prod.fst_swap, Prod.snd_swap, ite_eq_right (not_lt.2 hz.2.le), Prod.swap_swap]
    · intro e _
      dsimp only
      split_ifs
      · exact Sym2.mk_fst_out_snd_out e
      · rw [Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap]
        exact Sym2.mk_fst_out_snd_out e
  change 2 * (S.edgeFinset ∩ colorBucketEdges c (a, a)).card = E.card
  omega

/-- On a diagonal pair `(a, a)`, twice the complete-graph bucket size equals `k * k - k`, where
`k = (colorPart c a).card`. -/
theorem two_mul_card_top_colorBucketEdges_diag {n Kmax : ℕ} (c : Fin n → Fin Kmax)
    (a : Fin Kmax) :
    2 * (colorBucketEdges c (a, a)).card = (colorPart c a).card * (colorPart c a).card -
      (colorPart c a).card := by
  have hinter : (⊤ : SimpleGraph (Fin n)).edgeFinset ∩ colorBucketEdges c (a, a) =
      colorBucketEdges c (a, a) :=
    Finset.inter_eq_right.2 (colorBucketEdges_subset_top c (a, a))
  rw [← hinter, two_mul_card_inter_colorBucketEdges_diag c (⊤ : SimpleGraph (Fin n)) a,
    orderedPairEdges]
  have hoff : ((colorPart c a ×ˢ colorPart c a).filter
      fun z : Fin n × Fin n ↦ (⊤ : SimpleGraph (Fin n)).Adj z.1 z.2) =
      (colorPart c a).offDiag := by
    ext z
    simp [Finset.mem_offDiag, and_assoc]
  rw [hoff, Finset.offDiag_card]

/-- Distinct color-pair buckets `colorBucketEdges c q` are pairwise disjoint over
`upperColorPairs Kmax`. -/
theorem colorBucketEdges_pairwiseDisjoint {n Kmax : ℕ} (c : Fin n → Fin Kmax) :
    ((upperColorPairs Kmax : Set (Fin Kmax × Fin Kmax))).PairwiseDisjoint (colorBucketEdges c) := by
  intro q₁ _ q₂ _ hne
  exact Finset.disjoint_left.2 fun e h1 h2 ↦ by
    simp only [mem_colorBucketEdges] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- The buckets `colorBucketEdges c q` over `upperColorPairs Kmax` cover all edges of `⊤`. -/
theorem biUnion_colorBucketEdges {n Kmax : ℕ} (c : Fin n → Fin Kmax) :
    (upperColorPairs Kmax).biUnion (colorBucketEdges c) = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
  ext e
  simp only [Finset.mem_biUnion, mem_colorBucketEdges]
  exact ⟨fun ⟨_, _, h1, _⟩ ↦ h1, fun he ↦
    ⟨edgeColorPair c e, edgeColorPair_mem_upperColorPairs c e, he, rfl⟩⟩

end ColorBuckets

/-! ### 2. Weak-regularity vertex colorings and color step graphons -/

section ColorStepGraphons

private lemma ofFibers_coloring_eq_finpartition {n Kmax : ℕ}
    (P : Finpartition (Set.univ : Set (Fin n))) (hP : P.parts.card ≤ Kmax) :
    let c : Fin n → Fin Kmax :=
      fun v ↦ Fin.castLE hP (P.parts.equivFin (P.indexedPartition.index v))
    Finpartition.ofFibers c = P := by
  intro c
  ext s
  have hc_inj : Function.Injective (fun p : P.parts ↦ Fin.castLE hP (P.parts.equivFin p)) :=
    (Fin.castLE_injective hP).comp (P.parts.equivFin.injective)
  rw [Finpartition.mem_ofFibers_parts]
  constructor
  · rintro ⟨x, rfl⟩
    have hpre : c ⁻¹' {c x} = (P.indexedPartition.index x : Set (Fin n)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, c, hc_inj.eq_iff,
        P.indexedPartition.mem_iff_index_eq]
    rw [hpre]
    exact (P.indexedPartition.index x).property
  · intro hs
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.1 (P.ne_bot hs)
    have hidx : P.indexedPartition.index x = ⟨s, hs⟩ := P.indexedPartition.mem_iff_index_eq.1 hx
    refine ⟨x, ?_⟩
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, c, hc_inj.eq_iff, hidx]
    exact P.indexedPartition.mem_iff_index_eq.symm

/-- Block-average step graphon of `finiteGraphGraphonOnFin G` along the fiber partition of vertex
coloring `c : Fin n → Fin Kmax` on `(Fin n, uniformOn Set.univ)`. -/
def colorStepGraphon (n Kmax : ℕ) [NeZero n] (c : Fin n → Fin Kmax) (G : SimpleGraph (Fin n)) :
    Graphon (Fin n) (uniformOn Set.univ) :=
  stepGraphonAvg (Finpartition.ofFibers c) (fun s _ ↦ s.to_countable.measurableSet)
    (finiteGraphGraphonOnFin G)

/-- Definitional unfolding of `colorStepGraphon`. -/
theorem colorStepGraphon_def (n Kmax : ℕ) [NeZero n] (c : Fin n → Fin Kmax)
    (G : SimpleGraph (Fin n)) :
    colorStepGraphon n Kmax c G =
      stepGraphonAvg (Finpartition.ofFibers c) (fun s _ ↦ s.to_countable.measurableSet)
        (finiteGraphGraphonOnFin G) := by
  rfl

/-- **Weak regularity coloring**: every `G` on `Fin n` (`[NeZero n]`) admits a coloring by
`4 ^ ⌈1 / δ ^ 2⌉` colors whose unit-interval `colorStepGraphon` pullback lies within cut distance
`δ` of `[finiteGraphGraphon G]`. -/
theorem weak_regularity_coloring {n : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 < δ)
    (G : SimpleGraph (Fin n)) :
    let Kmax := 4 ^ Nat.ceil (1 / δ ^ 2)
    ∃ c : Fin n → Fin Kmax,
      dist (SeparationQuotient.mk ((colorStepGraphon n Kmax c G).comap
          (unitInterval.cellFin n) unitInterval.measurable_cellFin volume) : GraphonSpaceI)
        (SeparationQuotient.mk (finiteGraphGraphon G)) ≤ δ := by
  classical
  set Kmax : ℕ := 4 ^ Nat.ceil (1 / δ ^ 2)
  obtain ⟨P, hP, hPcard, hcut⟩ := weak_regularity_frieze_kannan
    (uniformOn (Set.univ : Set (Fin n))) (finiteGraphGraphonOnFin G) hδ
  let c : Fin n → Fin Kmax :=
    fun v ↦ Fin.castLE hPcard (P.parts.equivFin (P.indexedPartition.index v))
  have hfib : Finpartition.ofFibers c = P := ofFibers_coloring_eq_finpartition P hPcard
  have hstep_eq : stepGraphonAvg (Finpartition.ofFibers c)
      (fun s _ ↦ s.to_countable.measurableSet) (finiteGraphGraphonOnFin G) =
      stepGraphonAvg P hP (finiteGraphGraphonOnFin G) := by
    have hgen : ∀ {P₁ P₂ : Finpartition (Set.univ : Set (Fin n))}
        (h₁ : ∀ s ∈ P₁.parts, MeasurableSet s) (h₂ : ∀ s ∈ P₂.parts, MeasurableSet s),
        P₁ = P₂ → stepGraphonAvg P₁ h₁ (finiteGraphGraphonOnFin G) =
          stepGraphonAvg P₂ h₂ (finiteGraphGraphonOnFin G) := fun _ _ h ↦ by
      subst h; rfl
    exact hgen _ _ hfib
  refine ⟨c, ?_⟩
  rw [dist_graphonSpace_mk_mk, finiteGraphGraphon_eq_comap G]
  calc cutDist ((colorStepGraphon n Kmax c G).comap
          (unitInterval.cellFin n) unitInterval.measurable_cellFin volume)
        ((finiteGraphGraphonOnFin G).comap
          (unitInterval.cellFin n) unitInterval.measurable_cellFin volume)
      = cutDist (colorStepGraphon n Kmax c G) (finiteGraphGraphonOnFin G) := by
          rw [cutDist_comap_right _ _ unitInterval.measurePreserving_cellFin, cutDist_comm,
            cutDist_comap_right _ _ unitInterval.measurePreserving_cellFin, cutDist_comm]
    _ = cutDist (finiteGraphGraphonOnFin G) (stepGraphonAvg P hP (finiteGraphGraphonOnFin G)) := by
          rw [cutDist_comm, colorStepGraphon_def, hstep_eq]
    _ ≤ cutNorm (uniformOn (Set.univ : Set (Fin n)))
          ((finiteGraphGraphonOnFin G).toSymmKernel -
            (stepGraphonAvg P hP (finiteGraphGraphonOnFin G)).toSymmKernel) :=
          cutDist_le_cutNorm_sub _ _
    _ ≤ δ := hcut

/-- Explicit block-density value of `colorStepGraphon n Kmax c G u v`. -/
theorem colorStepGraphon_apply {n Kmax : ℕ} [NeZero n] (c : Fin n → Fin Kmax)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    colorStepGraphon n Kmax c G u v =
      (orderedPairEdges G (colorPart c (c u)) (colorPart c (c v)) : ℝ) /
        ((colorPart c (c u)).card * (colorPart c (c v)).card : ℝ) := by
  let A := colorPart c (c u)
  let B := colorPart c (c v)
  have huA : u ∈ (A : Set (Fin n)) := by simp [A]
  have hvB : v ∈ (B : Set (Fin n)) := by simp [B]
  have hAp : (A : Set (Fin n)) ∈ (Finpartition.ofFibers c).parts :=
    Finpartition.mem_ofFibers_parts.2 ⟨u, by ext w; simp [A]⟩
  have hBp : (B : Set (Fin n)) ∈ (Finpartition.ofFibers c).parts :=
    Finpartition.mem_ofFibers_parts.2 ⟨v, by ext w; simp [B]⟩
  rw [colorStepGraphon_def, stepGraphonAvg_apply (p := ⟨A, hAp⟩) (q := ⟨B, hBp⟩) _ _ _ huA hvB,
    MeasureTheory.setAverage_eq, measureReal_prod_prod]
  have hmeas_real : ∀ S : Finset (Fin n),
      (uniformOn (Set.univ : Set (Fin n))).real (S : Set (Fin n)) = (S.card : ℝ) / (n : ℝ) := by
    intro S
    rw [← MeasureTheory.sum_measureReal_singleton]
    have hpt : ∀ x : Fin n, (uniformOn (Set.univ : Set (Fin n))).real {x} = (n : ℝ)⁻¹ := fun x ↦ by
      simp [Measure.real, uniformOn_univ, ENNReal.toReal_inv]
    simp [hpt, div_eq_mul_inv]
  have hrect : ∫ z in (A : Set (Fin n)) ×ˢ (B : Set (Fin n)),
      (finiteGraphGraphonOnFin G) z.1 z.2 ∂((uniformOn Set.univ).prod (uniformOn Set.univ)) =
      (orderedPairEdges G A B : ℝ) / (n : ℝ) ^ 2 := by
    have h := SymmKernel.rectIntegral_uniformOn_univ (finiteGraphGraphonOnFin G).toSymmKernel A B
    rw [SymmKernel.rectIntegral_def, Graphon.coe_toSymmKernel, Fintype.card_fin] at h
    rw [h]
    congr 1
    have hsum : (∑ x ∈ A, ∑ y ∈ B, (finiteGraphGraphonOnFin G x y : ℝ)) =
        (orderedPairEdges G A B : ℝ) := by
      simp only [finiteGraphGraphonOnFin_apply]
      rw [← Finset.sum_product', orderedPairEdges, Finset.card_eq_sum_ones, Nat.cast_sum,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs <;> simp
    rw [hsum]
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨u, mem_colorPart.2 rfl⟩)
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨v, mem_colorPart.2 rfl⟩)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [smul_eq_mul, hrect, hmeas_real A, hmeas_real B]
  dsimp only [A, B]
  field_simp

/-- Evaluation of `n ^ 2 * graphonRate p (colorStepGraphon n Kmax c G)` as a double sum over
color pairs `(a, b)`. -/
theorem graphonRate_colorStepGraphon {p : ℝ} {n Kmax : ℕ} [NeZero n]
    (c : Fin n → Fin Kmax) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (n : ℝ) ^ 2 * graphonRate p (colorStepGraphon n Kmax c G) =
      ∑ a : Fin Kmax, ∑ b : Fin Kmax,
        ((colorPart c a).card * (colorPart c b).card : ℝ) *
          bernoulliRate p
            ((orderedPairEdges G (colorPart c a) (colorPart c b) : ℝ) /
              ((colorPart c a).card * (colorPart c b).card : ℝ)) := by
  let W := colorStepGraphon n Kmax c G
  let K : SymmKernel (Fin n) (uniformOn Set.univ) :=
    ⟨fun u v ↦ bernoulliRate p (W u v), fun u v ↦ by simp [W.symm u v], measurable_of_finite _, by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_bernoulliRate p)
      exact ⟨C, fun u v ↦ hC _ (W.mem_Icc u v)⟩⟩
  have hrect := SymmKernel.rectIntegral_uniformOn_univ K Finset.univ Finset.univ
  simp only [SymmKernel.rectIntegral_def, SymmKernel.coe_mk, Finset.coe_univ, Set.univ_prod_univ,
    setIntegral_univ, Fintype.card_fin, K] at hrect
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [graphonRate_def, show ∫ z, bernoulliRate p (W z.1 z.2) ∂((uniformOn Set.univ).prod
      (uniformOn Set.univ)) = (∑ u : Fin n, ∑ v : Fin n, bernoulliRate p (W u v)) / (n : ℝ) ^ 2
      from hrect, mul_div_cancel₀ _ (pow_pos hnpos 2).ne']
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) c fun u ↦
    ∑ v : Fin n, bernoulliRate p (W u v)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hinner : (∑ u ∈ colorPart c a, ∑ v : Fin n, bernoulliRate p (W u v)) =
      ∑ b : Fin Kmax, ∑ u ∈ colorPart c a, ∑ v ∈ colorPart c b, bernoulliRate p (W u v) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_fiberwise Finset.univ c fun v ↦
      ∑ u ∈ colorPart c a, bernoulliRate p (W u v)).symm.trans ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change (∑ x ∈ colorPart c b, ∑ u ∈ colorPart c a, bernoulliRate p (W u x)) =
      ∑ u ∈ colorPart c a, ∑ v ∈ colorPart c b, bernoulliRate p (W u v)
    rw [Finset.sum_comm]
  change (∑ u ∈ colorPart c a, ∑ v : Fin n, bernoulliRate p (W u v)) = _
  rw [hinner]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hconst : ∀ u ∈ colorPart c a, ∀ v ∈ colorPart c b,
      bernoulliRate p (W u v) = bernoulliRate p
        ((orderedPairEdges G (colorPart c a) (colorPart c b) : ℝ) /
          ((colorPart c a).card * (colorPart c b).card : ℝ)) := fun u hu v hv ↦ by
    rw [mem_colorPart] at hu hv
    rw [colorStepGraphon_apply, hu, hv]
  calc ∑ u ∈ colorPart c a, ∑ v ∈ colorPart c b, bernoulliRate p (W u v)
      = ∑ _u ∈ colorPart c a, ∑ _v ∈ colorPart c b,
          bernoulliRate p ((orderedPairEdges G (colorPart c a) (colorPart c b) : ℝ) /
            ((colorPart c a).card * (colorPart c b).card : ℝ)) :=
          Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hconst u hu v hv
    _ = ((colorPart c a).card * (colorPart c b).card : ℝ) *
          bernoulliRate p ((orderedPairEdges G (colorPart c a) (colorPart c b) : ℝ) /
            ((colorPart c a).card * (colorPart c b).card : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end ColorStepGraphons

/-! ### 3. Color-bucket graph classes, binomial probability bounds, and diagonal error -/

section ColorBucketBounds

/-- Finite set of simple graphs on `Fin n` matching edge counts `m q` in every color bucket
`q ∈ upperColorPairs Kmax`. -/
noncomputable def colorBucketGraphs {n Kmax : ℕ} (c : Fin n → Fin Kmax)
    (m : Fin Kmax × Fin Kmax → ℕ) : Finset (SimpleGraph (Fin n)) :=
  @Finset.filter (SimpleGraph (Fin n))
    (fun G ↦ ∀ q ∈ upperColorPairs Kmax,
      (@SimpleGraph.edgeFinset (Fin n) G (Fintype.ofFinite _) ∩ colorBucketEdges c q).card = m q)
    (Classical.decPred _) Finset.univ

@[simp]
theorem mem_colorBucketGraphs {n Kmax : ℕ} {c : Fin n → Fin Kmax}
    {m : Fin Kmax × Fin Kmax → ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    G ∈ colorBucketGraphs c m ↔
      ∀ q ∈ upperColorPairs Kmax, (G.edgeFinset ∩ colorBucketEdges c q).card = m q := by
  classical
  simp only [colorBucketGraphs, Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall₂_congr fun q _ ↦ ?_
  have h : @SimpleGraph.edgeFinset (Fin n) G (Fintype.ofFinite _) = G.edgeFinset := by
    congr 1
    exact Subsingleton.elim _ _
  rw [h]

private lemma edgeFinset_fromEdgeSet_of_subset_top {n : ℕ} (T : Finset (Sym2 (Fin n)))
    (hT : T ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset)
    {inst : Fintype ↑(SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin n)))).edgeSet} :
    @SimpleGraph.edgeFinset (Fin n)
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin n)))) inst = T := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe,
    Sym2.mem_diagSet]
  refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet
    (SimpleGraph.mem_edgeFinset.1 (hT he))⟩⟩

/-- **Color-bucket binomial upper bound**: for `p ∈ (0, 1)` and valid bucket counts `m`, the
`SimpleGraph.binomialRandom (Fin n) p` probability of `colorBucketGraphs c m` is at most
`exp (- ∑ q ∈ upperColorPairs Kmax, 2 * |E_c(q)| * bernoulliRate p (m q / |E_c(q)|))`. -/
theorem measureReal_binomialRandom_colorBucketGraphs_le {p : I}
    (hp : (p : ℝ) ∈ Set.Ioo 0 1) {n Kmax : ℕ} (c : Fin n → Fin Kmax)
    (m : Fin Kmax × Fin Kmax → ℕ)
    (hm : ∀ q ∈ upperColorPairs Kmax, m q ≤ (colorBucketEdges c q).card) :
    (SimpleGraph.binomialRandom (Fin n) p).real
        (colorBucketGraphs c m : Set (SimpleGraph (Fin n))) ≤
      Real.exp (- ∑ q ∈ upperColorPairs Kmax,
        2 * ((colorBucketEdges c q).card : ℝ) *
          bernoulliRate (p : ℝ) ((m q : ℝ) / ((colorBucketEdges c q).card : ℝ))) := by
  classical
  have hsum_top : ∑ q ∈ upperColorPairs Kmax, (colorBucketEdges c q).card = n.choose 2 := by
    rw [← Finset.card_biUnion
        (fun q₁ h1 q₂ h2 hne ↦ colorBucketEdges_pairwiseDisjoint c h1 h2 hne),
      biUnion_colorBucketEdges, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  let P_pi := Fintype.piFinset fun q : upperColorPairs Kmax ↦
    (colorBucketEdges c q.val).powersetCard (m q.val)
  have hbij_card : (colorBucketGraphs c m).card =
      ∏ q ∈ upperColorPairs Kmax, (colorBucketEdges c q).card.choose (m q) := by
    have heq_card : (colorBucketGraphs c m).card = P_pi.card := by
      refine Finset.card_nbij' (fun G (q : upperColorPairs Kmax) ↦
          G.edgeFinset ∩ colorBucketEdges c q.val)
        (fun S ↦ SimpleGraph.fromEdgeSet (Finset.univ.biUnion S : Set (Sym2 (Fin n))))
        ?_ ?_ ?_ ?_
      · intro G hG
        rw [Finset.mem_coe, mem_colorBucketGraphs] at hG
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro q
        exact Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, hG q.val q.property⟩
      · intro S hS
        rw [Finset.mem_coe, Fintype.mem_piFinset] at hS
        have hsub : (Finset.univ.biUnion S : Finset (Sym2 (Fin n))) ⊆
            (⊤ : SimpleGraph (Fin n)).edgeFinset := by
          rw [Finset.biUnion_subset]
          intro q _
          exact ((Finset.mem_powersetCard.1 (hS q)).1).trans (colorBucketEdges_subset_top c q.val)
        rw [Finset.mem_coe, mem_colorBucketGraphs]
        intro q hq
        dsimp only
        rw [edgeFinset_fromEdgeSet_of_subset_top _ hsub]
        have hinter : (Finset.univ.biUnion S) ∩ colorBucketEdges c q = S ⟨q, hq⟩ := by
          ext e
          simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          refine ⟨?_, fun he ↦ ⟨⟨⟨q, hq⟩, he⟩, (Finset.mem_powersetCard.1 (hS ⟨q, hq⟩)).1 he⟩⟩
          rintro ⟨⟨q', heS⟩, heB⟩
          have heB' := (Finset.mem_powersetCard.1 (hS q')).1 heS
          by_cases hqq : q'.val = q
          · obtain rfl : q' = ⟨q, hq⟩ := Subtype.ext hqq
            exact heS
          · exact False.elim ((Finset.disjoint_left.1
              (colorBucketEdges_pairwiseDisjoint c q'.property hq hqq)) heB' heB)
        rw [hinter]
        exact (Finset.mem_powersetCard.1 (hS ⟨q, hq⟩)).2
      · intro G _
        apply SimpleGraph.edgeSet_injective
        have hsub : (Finset.univ.biUnion fun q : upperColorPairs Kmax ↦
            G.edgeFinset ∩ colorBucketEdges c q.val) = G.edgeFinset := by
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
            Subtype.exists, mem_colorBucketEdges]
          refine ⟨fun ⟨_, _, he, _, _⟩ ↦ he, fun he ↦ ?_⟩
          exact ⟨edgeColorPair c e, edgeColorPair_mem_upperColorPairs c e, he,
            SimpleGraph.edgeFinset_mono le_top he, rfl⟩
        rw [SimpleGraph.edgeSet_fromEdgeSet, hsub, SimpleGraph.coe_edgeFinset,
          sdiff_eq_left.2 (Set.disjoint_iff.2 fun e ⟨he1, he2⟩ ↦
            G.not_isDiag_of_mem_edgeSet he1 (Sym2.mem_diagSet.1 he2))]
      · intro S hS
        rw [Finset.mem_coe, Fintype.mem_piFinset] at hS
        funext q
        have hsub : (Finset.univ.biUnion S : Finset (Sym2 (Fin n))) ⊆
            (⊤ : SimpleGraph (Fin n)).edgeFinset := by
          rw [Finset.biUnion_subset]
          intro q' _
          exact ((Finset.mem_powersetCard.1 (hS q')).1).trans
            (colorBucketEdges_subset_top c q'.val)
        dsimp only
        rw [edgeFinset_fromEdgeSet_of_subset_top _ hsub]
        ext e
        simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        refine ⟨?_, fun he ↦ ⟨⟨q, he⟩, (Finset.mem_powersetCard.1 (hS q)).1 he⟩⟩
        rintro ⟨⟨q', heS⟩, heB⟩
        have heB' := (Finset.mem_powersetCard.1 (hS q')).1 heS
        by_cases hqq : q' = q
        · exact hqq ▸ heS
        · exact False.elim ((Finset.disjoint_left.1
            (colorBucketEdges_pairwiseDisjoint c q'.property q.property
              (fun h ↦ hqq (Subtype.ext h))))
            heB' heB)
    rw [heq_card, Fintype.card_piFinset]
    simp only [Finset.card_powersetCard]
    exact (Finset.prod_coe_sort (upperColorPairs Kmax)
      fun q ↦ (colorBucketEdges c q).card.choose (m q))
  have hsingle : ∀ G ∈ colorBucketGraphs c m,
      (SimpleGraph.binomialRandom (Fin n) p).real {G} =
        ∏ q ∈ upperColorPairs Kmax,
          (p : ℝ) ^ (m q) * (1 - (p : ℝ)) ^ ((colorBucketEdges c q).card - m q) := by
    intro G hG
    rw [mem_colorBucketGraphs] at hG
    have he_card : G.edgeSet.ncard = ∑ q ∈ upperColorPairs Kmax, m q := by
      have hdisj : (upperColorPairs Kmax : Set (Fin Kmax × Fin Kmax)).PairwiseDisjoint
          fun q ↦ G.edgeFinset ∩ colorBucketEdges c q := by
        intro q₁ h1 q₂ h2 hne
        exact (colorBucketEdges_pairwiseDisjoint c h1 h2 hne).mono Finset.inter_subset_right
          Finset.inter_subset_right
      have hunion : (upperColorPairs Kmax).biUnion (fun q ↦ G.edgeFinset ∩ colorBucketEdges c q) =
          G.edgeFinset := by
        rw [← Finset.inter_biUnion, biUnion_colorBucketEdges,
          Finset.inter_eq_left.2 (SimpleGraph.edgeFinset_mono le_top)]
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← hunion, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun q hq ↦ hG q hq
    have hrem : (Nat.card (Fin n)).choose 2 - G.edgeSet.ncard =
        ∑ q ∈ upperColorPairs Kmax, ((colorBucketEdges c q).card - m q) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, he_card, ← hsum_top]
      have hadd : ∑ q ∈ upperColorPairs Kmax, ((colorBucketEdges c q).card - m q) +
          ∑ q ∈ upperColorPairs Kmax, m q =
          ∑ q ∈ upperColorPairs Kmax, (colorBucketEdges c q).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q hq ↦ Nat.sub_add_cancel (hm q hq)
      omega
    rw [Measure.real, SimpleGraph.binomialRandom_singleton, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.coe_toReal,
      unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
      hrem, he_card, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum]
  rw [← MeasureTheory.sum_measureReal_singleton, Finset.sum_congr rfl hsingle,
    Finset.sum_const, nsmul_eq_mul, hbij_card, Nat.cast_prod, ← Finset.prod_mul_distrib]
  calc ∏ q ∈ upperColorPairs Kmax,
        (((colorBucketEdges c q).card.choose (m q) : ℝ) *
          ((p : ℝ) ^ (m q) * (1 - (p : ℝ)) ^ ((colorBucketEdges c q).card - m q)))
      = ∏ q ∈ upperColorPairs Kmax,
          (((colorBucketEdges c q).card.choose (m q) : ℝ) *
            (p : ℝ) ^ (m q) * (1 - (p : ℝ)) ^ ((colorBucketEdges c q).card - m q)) := by
          refine Finset.prod_congr rfl fun q _ ↦ by ring
    _ ≤ ∏ q ∈ upperColorPairs Kmax, Real.exp (-2 * ((colorBucketEdges c q).card : ℝ) *
          bernoulliRate (p : ℝ) ((m q : ℝ) / ((colorBucketEdges c q).card : ℝ))) := by
          refine Finset.prod_le_prod₀ (fun q _ ↦ ?_) fun q hq ↦ ?_
          · have h1 : 0 ≤ (p : ℝ) := hp.1.le
            have h2 : 0 ≤ 1 - (p : ℝ) := (sub_pos.2 hp.2).le
            positivity
          · exact binomial_le_exp_neg_two_mul_bernoulliRate hp (hm q hq)
    _ = Real.exp (- ∑ q ∈ upperColorPairs Kmax,
          2 * ((colorBucketEdges c q).card : ℝ) *
            bernoulliRate (p : ℝ) ((m q : ℝ) / ((colorBucketEdges c q).card : ℝ))) := by
          rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ by ring

private lemma sum_prod_symm_eq_upperColorPairs {Kmax : ℕ} (f : Fin Kmax → Fin Kmax → ℝ)
    (hfsym : ∀ a b, f a b = f b a) :
    (∑ a : Fin Kmax, ∑ b : Fin Kmax, f a b) =
      ∑ q ∈ upperColorPairs Kmax, if q.1 = q.2 then f q.1 q.1 else 2 * f q.1 q.2 := by
  have h1 : (∑ a : Fin Kmax, ∑ b : Fin Kmax, f a b) =
      (∑ q ∈ upperColorPairs Kmax with q.1 ≤ q.2 ∧ q.1 = q.2, f q.1 q.2) +
        ((∑ q ∈ upperColorPairs Kmax with q.1 < q.2, f q.1 q.2) +
          ∑ q ∈ upperColorPairs Kmax with q.1 < q.2, f q.1 q.2) := by
    rw [← Finset.sum_product', Finset.univ_product_univ,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin Kmax × Fin Kmax ↦ q.1 ≤ q.2)]
    have hle_part :
        (∑ q : Fin Kmax × Fin Kmax with q.1 ≤ q.2, f q.1 q.2) =
          (∑ q ∈ upperColorPairs Kmax with q.1 ≤ q.2 ∧ q.1 = q.2, f q.1 q.2) +
            ∑ q ∈ upperColorPairs Kmax with q.1 < q.2, f q.1 q.2 := by
      change (∑ q ∈ upperColorPairs Kmax, f q.1 q.2) = _
      rw [← Finset.sum_filter_add_sum_filter_not (upperColorPairs Kmax) (fun q ↦ q.1 = q.2)]
      congr 1
      · refine Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl
      · refine Finset.sum_congr (by
          ext q; simp only [Finset.mem_filter, mem_upperColorPairs]; constructor
          · intro ⟨hle, hne⟩; exact ⟨hle, lt_of_le_of_ne hle hne⟩
          · intro ⟨_, hlt⟩; exact ⟨hlt.le, hlt.ne⟩) fun _ _ ↦ rfl
    have hgt_swap :
        (∑ q : Fin Kmax × Fin Kmax with ¬ q.1 ≤ q.2, f q.1 q.2) =
          ∑ q ∈ upperColorPairs Kmax with q.1 < q.2, f q.1 q.2 := by
      refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
      · intro q hq
        rw [Finset.mem_filter] at hq ⊢
        have hlt : q.2 < q.1 := lt_of_not_ge hq.2
        exact ⟨mem_upperColorPairs.2 hlt.le, hlt⟩
      · intro q hq
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨Finset.mem_univ _, not_le.2 hq.2⟩
      · intro q _
        exact hfsym q.1 q.2
    rw [hle_part, hgt_swap, add_assoc]
  have h2 : (∑ q ∈ upperColorPairs Kmax, if q.1 = q.2 then f q.1 q.1 else 2 * f q.1 q.2) =
      (∑ q ∈ upperColorPairs Kmax with q.1 ≤ q.2 ∧ q.1 = q.2, f q.1 q.2) +
        ((∑ q ∈ upperColorPairs Kmax with q.1 < q.2, f q.1 q.2) +
          ∑ q ∈ upperColorPairs Kmax with q.1 < q.2, f q.1 q.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (upperColorPairs Kmax) (fun q ↦ q.1 = q.2)]
    congr 1
    · refine Finset.sum_nbij' id id ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
      · intro q hq
        simp only [Finset.mem_filter, mem_upperColorPairs] at hq ⊢
        exact ⟨hq.1, hq.1, hq.2⟩
      · intro q hq
        simp only [Finset.mem_filter, mem_upperColorPairs] at hq ⊢
        exact ⟨hq.2.1, hq.2.2⟩
      · intro q hq
        simp only [Finset.mem_filter] at hq
        dsimp only [id]
        rw [ite_eq_left hq.2, hq.2]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_nbij' id id ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
      · intro q hq
        simp only [Finset.mem_filter, mem_upperColorPairs] at hq ⊢
        exact ⟨hq.1, lt_of_le_of_ne hq.1 hq.2⟩
      · intro q hq
        simp only [Finset.mem_filter, mem_upperColorPairs] at hq ⊢
        exact ⟨hq.2.le, hq.2.ne⟩
      · intro q hq
        simp only [Finset.mem_filter] at hq
        dsimp only [id]
        rw [ite_eq_right hq.2, two_mul]
  rw [h1, h2]

private lemma diag_bucket_rate_diff_le {p : I} (hp : (p : ℝ) ∈ Set.Ioo 0 1)
    {ε₀ δ Mp : ℝ} (hε₀ : 0 < ε₀) (hδ_pos : 0 < δ) (hMp_nonneg : 0 ≤ Mp)
    (hMp : ∀ u ∈ Set.Icc (0 : ℝ) 1, bernoulliRate (p : ℝ) u ≤ Mp)
    (huc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      dist x y < δ → dist (bernoulliRate (p : ℝ) x) (bernoulliRate (p : ℝ) y) < ε₀ / 2)
    (M₀ : ℕ) (hM₀_pos : 1 ≤ M₀) (hM₀ : 1 / δ + 1 ≤ (M₀ : ℝ))
    {n Kmax : ℕ} (c : Fin n → Fin Kmax) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin Kmax) :
    ((colorPart c a).card : ℝ) ^ 2 *
        bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c a) (colorPart c a) : ℝ) /
          ((colorPart c a).card : ℝ) ^ 2) -
      2 * ((colorBucketEdges c (a, a)).card : ℝ) *
        bernoulliRate (p : ℝ)
          (((G.edgeFinset ∩ colorBucketEdges c (a, a)).card : ℝ) /
            ((colorBucketEdges c (a, a)).card : ℝ)) ≤
    (ε₀ / 2) * ((colorPart c a).card : ℝ) ^ 2 + Mp * ((colorPart c a).card : ℝ) +
      (M₀ : ℝ) ^ 2 * Mp := by
  let m_aa : ℕ := (G.edgeFinset ∩ colorBucketEdges c (a, a)).card
  set k : ℕ := (colorPart c a).card
  set t : ℕ := orderedPairEdges G (colorPart c a) (colorPart c a)
  have ht_eq : 2 * m_aa = t := two_mul_card_inter_colorBucketEdges_diag c G a
  have hB_eq : 2 * (colorBucketEdges c (a, a)).card = k * k - k :=
    two_mul_card_top_colorBucketEdges_diag c a
  have hm_le : m_aa ≤ (colorBucketEdges c (a, a)).card :=
    Finset.card_le_card Finset.inter_subset_right
  rcases lt_or_ge k 2 with hk2 | hk2
  · have hB0 : (colorBucketEdges c (a, a)).card = 0 := by
      have hk0 : k * k - k = 0 := by
        interval_cases k <;> simp
      omega
    have ht_le : t ≤ k * k := orderedPairEdges_le G _ _
    have hu1_mem : (t : ℝ) / ((k : ℝ) ^ 2) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rcases eq_or_ne k 0 with hk0 | hk0
      · simp [hk0]
      · rw [div_le_one (by positivity)]
        exact_mod_cast ht_le.trans_eq (sq k).symm
    have hr1 := hMp _ hu1_mem
    have hterm1 : (k : ℝ) ^ 2 * bernoulliRate (p : ℝ) ((t : ℝ) / ((k : ℝ) ^ 2)) ≤ Mp := by
      have hk_le1 : (k : ℝ) ^ 2 ≤ 1 := by
        interval_cases k <;> norm_num
      calc (k : ℝ) ^ 2 * bernoulliRate (p : ℝ) ((t : ℝ) / ((k : ℝ) ^ 2))
          ≤ (k : ℝ) ^ 2 * Mp := mul_le_mul_of_nonneg_left hr1 (sq_nonneg _)
        _ ≤ 1 * Mp := mul_le_mul_of_nonneg_right hk_le1 hMp_nonneg
        _ = Mp := one_mul _
    have hM0_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀_pos
      nlinarith
    change (k : ℝ) ^ 2 * bernoulliRate (p : ℝ) ((t : ℝ) / ((k : ℝ) ^ 2)) -
        2 * ((colorBucketEdges c (a, a)).card : ℝ) *
          bernoulliRate (p : ℝ) ((m_aa : ℝ) / ((colorBucketEdges c (a, a)).card : ℝ)) ≤ _
    rw [hB0, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    have hadd1 : 0 ≤ (ε₀ / 2) * (k : ℝ) ^ 2 + Mp * (k : ℝ) := by positivity
    calc (k : ℝ) ^ 2 * bernoulliRate (p : ℝ) ((t : ℝ) / ((k : ℝ) ^ 2)) ≤ Mp := hterm1
      _ ≤ (M₀ : ℝ) ^ 2 * Mp := by nlinarith
      _ ≤ (ε₀ / 2) * (k : ℝ) ^ 2 + Mp * (k : ℝ) + (M₀ : ℝ) ^ 2 * Mp := by linarith
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have hB_real : 2 * ((colorBucketEdges c (a, a)).card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have hcast : (2 * (colorBucketEdges c (a, a)).card : ℝ) = ((k * k - k : ℕ) : ℝ) := by
        exact_mod_cast hB_eq
      rw [Nat.cast_sub (Nat.le_mul_self k), Nat.cast_mul] at hcast
      linarith
    have ht_real : 2 * (m_aa : ℝ) = (t : ℝ) := by exact_mod_cast ht_eq
    set u₁ : ℝ := (t : ℝ) / ((k : ℝ) ^ 2)
    set u₂ : ℝ := (m_aa : ℝ) / ((colorBucketEdges c (a, a)).card : ℝ)
    have hu₂_eq : u₂ = (t : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      dsimp only [u₂]
      rw [← mul_div_mul_left (m_aa : ℝ) ((colorBucketEdges c (a, a)).card : ℝ)
        (by norm_num : (2 : ℝ) ≠ 0), ht_real, hB_real]
    have hm_le_real : (t : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      rw [← ht_real, ← hB_real]
      gcongr
    have hu₁_mem : u₁ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one (sq_pos_of_pos hk_pos)).2 ?_⟩
      nlinarith [hm_le_real]
    have hu₂_mem : u₂ ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hu₂_eq]
      refine ⟨by positivity, (div_le_one (mul_pos hk_pos hkm1_pos)).2 hm_le_real⟩
    have hrate₂ : bernoulliRate (p : ℝ) u₂ ≤ Mp := hMp _ hu₂_mem
    have hdiff_id : (k : ℝ) ^ 2 * bernoulliRate (p : ℝ) u₁ -
        2 * ((colorBucketEdges c (a, a)).card : ℝ) * bernoulliRate (p : ℝ) u₂ =
        (k : ℝ) ^ 2 * (bernoulliRate (p : ℝ) u₁ - bernoulliRate (p : ℝ) u₂) +
          (k : ℝ) * bernoulliRate (p : ℝ) u₂ := by
      rw [hB_real]
      ring
    change (k : ℝ) ^ 2 * bernoulliRate (p : ℝ) u₁ -
        2 * ((colorBucketEdges c (a, a)).card : ℝ) * bernoulliRate (p : ℝ) u₂ ≤ _
    rw [hdiff_id]
    by_cases hkM : k < M₀
    · have hrate₁ : bernoulliRate (p : ℝ) u₁ ≤ Mp := hMp _ hu₁_mem
      have hrate₂_nonneg : 0 ≤ bernoulliRate (p : ℝ) u₂ := bernoulliRate_nonneg hp hu₂_mem
      have hkM_real : (k : ℝ) ^ 2 ≤ (M₀ : ℝ) ^ 2 := by
        have : (k : ℝ) ≤ M₀ := by exact_mod_cast hkM.le
        nlinarith
      have hbnd1 : (k : ℝ) ^ 2 * (bernoulliRate (p : ℝ) u₁ - bernoulliRate (p : ℝ) u₂) ≤
          (M₀ : ℝ) ^ 2 * Mp := by
        calc (k : ℝ) ^ 2 * (bernoulliRate (p : ℝ) u₁ - bernoulliRate (p : ℝ) u₂)
            ≤ (k : ℝ) ^ 2 * bernoulliRate (p : ℝ) u₁ := by
              gcongr; linarith
          _ ≤ (k : ℝ) ^ 2 * Mp := by gcongr
          _ ≤ (M₀ : ℝ) ^ 2 * Mp := by gcongr
      have hbnd2 : (k : ℝ) * bernoulliRate (p : ℝ) u₂ ≤ Mp * (k : ℝ) := by nlinarith
      linarith [show 0 ≤ (ε₀ / 2) * (k : ℝ) ^ 2 by positivity]
    · push Not at hkM
      have hk_ge_M0 : (M₀ : ℝ) ≤ k := by exact_mod_cast hkM
      have hdist_u : dist u₁ u₂ < δ := by
        rw [Real.dist_eq, hu₂_eq]
        have hsub : (t : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) - (t : ℝ) / ((k : ℝ) ^ 2) =
            (t : ℝ) / ((k : ℝ) ^ 2 * ((k : ℝ) - 1)) := by
          field_simp [hk_pos.ne', hkm1_pos.ne']
          ring
        have hnonneg : 0 ≤ (t : ℝ) / ((k : ℝ) ^ 2 * ((k : ℝ) - 1)) := by positivity
        rw [abs_sub_comm, hsub, abs_of_nonneg hnonneg]
        have hle_inv : (t : ℝ) / ((k : ℝ) ^ 2 * ((k : ℝ) - 1)) ≤ 1 / (k : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hk_pos) hkm1_pos) hk_pos]
          nlinarith [hm_le_real]
        have hk_gt : 1 / δ < (k : ℝ) := by linarith
        have h1k_lt : 1 / (k : ℝ) < δ := by
          rw [div_lt_iff₀ hk_pos]
          rw [div_lt_iff₀ hδ_pos] at hk_gt
          linarith
        exact hle_inv.trans_lt h1k_lt
      have hud := huc u₁ hu₁_mem u₂ hu₂_mem hdist_u
      rw [Real.dist_eq] at hud
      have hrate_diff : bernoulliRate (p : ℝ) u₁ - bernoulliRate (p : ℝ) u₂ ≤ ε₀ / 2 :=
        (le_abs_self _).trans hud.le
      have h1 : (k : ℝ) ^ 2 * (bernoulliRate (p : ℝ) u₁ - bernoulliRate (p : ℝ) u₂) ≤
          (ε₀ / 2) * (k : ℝ) ^ 2 := by nlinarith
      have h2 : (k : ℝ) * bernoulliRate (p : ℝ) u₂ ≤ Mp * (k : ℝ) := by nlinarith
      have h3 : 0 ≤ (M₀ : ℝ) ^ 2 * Mp := by positivity
      linarith

/-- **Diagonal regularization bound**: for `p ∈ (0, 1)`, `ε₀ > 0`, and `Kmax : ℕ`, for all
sufficiently large `n`, all colorings `c : Fin n → Fin Kmax`, and all graphs `G` on `Fin n`,
the color-bucket rate sum differs from `n ^ 2 * graphonRate p (colorStepGraphon n Kmax c G)` by
at most `ε₀ * n ^ 2`. -/
theorem sum_upperColorPairs_bernoulliRate_ge {p : I} (hp : (p : ℝ) ∈ Set.Ioo 0 1)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (Kmax : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ [NeZero n] (c : Fin n → Fin Kmax) (G : SimpleGraph (Fin n))
      [DecidableRel G.Adj],
      (n : ℝ) ^ 2 * graphonRate (p : ℝ) (colorStepGraphon n Kmax c G) - ε₀ * (n : ℝ) ^ 2 ≤
        ∑ q ∈ upperColorPairs Kmax,
          2 * ((colorBucketEdges c q).card : ℝ) *
            bernoulliRate (p : ℝ)
              (((G.edgeFinset ∩ colorBucketEdges c q).card : ℝ) /
                ((colorBucketEdges c q).card : ℝ)) := by
  let Mp : ℝ := (1 / 2 : ℝ) * max (-Real.log (p : ℝ)) (-Real.log (1 - (p : ℝ)))
  have hMp_nonneg : 0 ≤ Mp := (bernoulliRate_nonneg hp ⟨le_rfl, zero_le_one⟩).trans
    (bernoulliRate_le_max hp ⟨le_rfl, zero_le_one⟩)
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_bernoulliRate (p : ℝ)))
    (ε₀ / 2) (half_pos hε₀)
  let M₀ : ℕ := Nat.ceil (1 / δ) + 2
  have hM₀_pos : 1 ≤ M₀ := by dsimp [M₀]; omega
  have hM₀ : 1 / δ + 1 ≤ (M₀ : ℝ) := by
    dsimp [M₀]; push_cast; linarith [Nat.le_ceil (1 / δ)]
  let C_err : ℝ := (Kmax : ℝ) * (M₀ : ℝ) ^ 2 * Mp
  have hC_err_nonneg : 0 ≤ C_err := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((Mp + C_err + 1) / (ε₀ / 2))
  refine ⟨max 1 N₀, fun n hn _ c G _ ↦ ?_⟩
  let m : Fin Kmax × Fin Kmax → ℕ := fun q ↦ (G.edgeFinset ∩ colorBucketEdges c q).card
  have hG_off : ∀ {a b : Fin Kmax}, a < b →
      ((colorPart c a).card * (colorPart c b).card : ℝ) *
          bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c a) (colorPart c b) : ℝ) /
            ((colorPart c a).card * (colorPart c b).card : ℝ)) +
        ((colorPart c b).card * (colorPart c a).card : ℝ) *
          bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c b) (colorPart c a) : ℝ) /
            ((colorPart c b).card * (colorPart c a).card : ℝ)) =
      2 * ((colorBucketEdges c (a, b)).card : ℝ) *
        bernoulliRate (p : ℝ) ((m (a, b) : ℝ) / ((colorBucketEdges c (a, b)).card : ℝ)) := by
    intro a b hab
    rw [card_top_colorBucketEdges_lt c hab, show m (a, b) = orderedPairEdges G (colorPart c a)
      (colorPart c b) from card_inter_colorBucketEdges_lt c G hab,
      orderedPairEdges_comm G (colorPart c b) (colorPart c a),
      mul_comm ((colorPart c b).card : ℝ) ((colorPart c a).card : ℝ), Nat.cast_mul]
    ring
  have hsum_rate : (n : ℝ) ^ 2 * graphonRate (p : ℝ) (colorStepGraphon n Kmax c G) -
      ∑ q ∈ upperColorPairs Kmax,
        2 * ((colorBucketEdges c q).card : ℝ) *
          bernoulliRate (p : ℝ) ((m q : ℝ) / ((colorBucketEdges c q).card : ℝ)) =
      ∑ a : Fin Kmax,
        (((colorPart c a).card : ℝ) ^ 2 *
          bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c a) (colorPart c a) : ℝ) /
            (((colorPart c a).card : ℝ) ^ 2)) -
          2 * ((colorBucketEdges c (a, a)).card : ℝ) *
            bernoulliRate (p : ℝ) ((m (a, a) : ℝ) / ((colorBucketEdges c (a, a)).card : ℝ))) := by
    rw [graphonRate_colorStepGraphon]
    have hsym_term : ∀ a b : Fin Kmax,
        ((colorPart c a).card * (colorPart c b).card : ℝ) *
            bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c a) (colorPart c b) : ℝ) /
              ((colorPart c a).card * (colorPart c b).card : ℝ)) =
          ((colorPart c b).card * (colorPart c a).card : ℝ) *
            bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c b) (colorPart c a) : ℝ) /
              ((colorPart c b).card * (colorPart c a).card : ℝ)) := fun a b ↦ by
      rw [orderedPairEdges_comm G (colorPart c a) (colorPart c b),
        mul_comm ((colorPart c a).card : ℝ) ((colorPart c b).card : ℝ)]
    rw [sum_prod_symm_eq_upperColorPairs _ hsym_term, ← Finset.sum_sub_distrib]
    have hdiag_part :
        (∑ q ∈ upperColorPairs Kmax,
          ((if q.1 = q.2 then
            ((colorPart c q.1).card * (colorPart c q.1).card : ℝ) *
              bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c q.1) (colorPart c q.1) : ℝ) /
                ((colorPart c q.1).card * (colorPart c q.1).card : ℝ))
          else
            2 * (((colorPart c q.1).card * (colorPart c q.2).card : ℝ) *
              bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c q.1) (colorPart c q.2) : ℝ) /
                ((colorPart c q.1).card * (colorPart c q.2).card : ℝ)))) -
            2 * ((colorBucketEdges c q).card : ℝ) *
              bernoulliRate (p : ℝ) ((m q : ℝ) / ((colorBucketEdges c q).card : ℝ)))) =
        ∑ q ∈ upperColorPairs Kmax with q.1 = q.2,
          (((colorPart c q.1).card : ℝ) ^ 2 *
            bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c q.1) (colorPart c q.1) : ℝ) /
              ((colorPart c q.1).card : ℝ) ^ 2) -
            2 * ((colorBucketEdges c q).card : ℝ) *
              bernoulliRate (p : ℝ) ((m q : ℝ) / ((colorBucketEdges c q).card : ℝ))) := by
      rw [← Finset.sum_filter_add_sum_filter_not (upperColorPairs Kmax) (fun q ↦ q.1 = q.2)]
      have hzero : (∑ q ∈ (upperColorPairs Kmax).filter (fun q ↦ ¬ q.1 = q.2),
          ((if q.1 = q.2 then
            ((colorPart c q.1).card * (colorPart c q.1).card : ℝ) *
              bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c q.1) (colorPart c q.1) : ℝ) /
                ((colorPart c q.1).card * (colorPart c q.1).card : ℝ))
          else
            2 * (((colorPart c q.1).card * (colorPart c q.2).card : ℝ) *
              bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c q.1) (colorPart c q.2) : ℝ) /
                ((colorPart c q.1).card * (colorPart c q.2).card : ℝ)))) -
            2 * ((colorBucketEdges c q).card : ℝ) *
              bernoulliRate (p : ℝ) ((m q : ℝ) / ((colorBucketEdges c q).card : ℝ)))) = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        rw [Finset.mem_filter] at hq
        have hqle : q.1 ≤ q.2 := (Finset.mem_filter.1 hq.1).2
        have hqlt : q.1 < q.2 := lt_of_le_of_ne hqle hq.2
        rw [ite_eq_right hq.2]
        have h0 := hG_off hqlt
        have h1 : 2 * (((colorPart c q.1).card * (colorPart c q.2).card : ℝ) *
            bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c q.1) (colorPart c q.2) : ℝ) /
              ((colorPart c q.1).card * (colorPart c q.2).card : ℝ))) =
            ((colorPart c q.1).card * (colorPart c q.2).card : ℝ) *
              bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c q.1) (colorPart c q.2) : ℝ) /
                ((colorPart c q.1).card * (colorPart c q.2).card : ℝ)) +
            ((colorPart c q.2).card * (colorPart c q.1).card : ℝ) *
              bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c q.2) (colorPart c q.1) : ℝ) /
                ((colorPart c q.2).card * (colorPart c q.1).card : ℝ)) := by
          rw [orderedPairEdges_comm G (colorPart c q.2) (colorPart c q.1),
            mul_comm ((colorPart c q.2).card : ℝ) ((colorPart c q.1).card : ℝ), two_mul]
        rw [h1, h0, sub_self]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      rw [ite_eq_left hq.2, sq]
    rw [hdiag_part]
    refine Finset.sum_nbij' (fun q ↦ q.1) (fun a ↦ (a, a))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ ↦ Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)
      (fun q hq ↦ Prod.ext rfl (Finset.mem_filter.1 hq).2) (fun _ _ ↦ rfl) fun q hq ↦ ?_
    have heq : q.1 = q.2 := (Finset.mem_filter.1 hq).2
    rw [show (q.1, q.1) = q from Prod.ext rfl heq]
  have hdiag_le : ∀ a : Fin Kmax,
      ((colorPart c a).card : ℝ) ^ 2 *
          bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c a) (colorPart c a) : ℝ) /
            ((colorPart c a).card : ℝ) ^ 2) -
        2 * ((colorBucketEdges c (a, a)).card : ℝ) *
          bernoulliRate (p : ℝ) ((m (a, a) : ℝ) / ((colorBucketEdges c (a, a)).card : ℝ)) ≤
      (ε₀ / 2) * ((colorPart c a).card : ℝ) ^ 2 + Mp * ((colorPart c a).card : ℝ) +
        (M₀ : ℝ) ^ 2 * Mp := fun a ↦
    diag_bucket_rate_diff_le hp hε₀ hδ_pos hMp_nonneg (fun u hu ↦ bernoulliRate_le_max hp hu)
      huc M₀ hM₀_pos hM₀ c G a
  have hsum_err :
      (n : ℝ) ^ 2 * graphonRate (p : ℝ) (colorStepGraphon n Kmax c G) -
        ∑ q ∈ upperColorPairs Kmax,
          2 * ((colorBucketEdges c q).card : ℝ) *
            bernoulliRate (p : ℝ) ((m q : ℝ) / ((colorBucketEdges c q).card : ℝ)) ≤
      (ε₀ / 2) * (n : ℝ) ^ 2 + Mp * (n : ℝ) + C_err := by
    rw [hsum_rate]
    refine (Finset.sum_le_sum fun a _ ↦ hdiag_le a).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_n : ∑ a : Fin Kmax, ((colorPart c a).card : ℝ) = (n : ℝ) := by
      exact_mod_cast sum_card_colorPart c
    have hsum_sq : ∑ a : Fin Kmax, ((colorPart c a).card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [← hsum_n]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _
    rw [hsum_n]
    have hCeq : (Kmax : ℝ) * ((M₀ : ℝ) ^ 2 * Mp) = C_err := by dsimp [C_err]; ring
    rw [hCeq]
    gcongr
  have hnpos : (0 : ℝ) < n :=
    Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N₀).trans hn))
  have hN₀_lt : (Mp + C_err + 1) / (ε₀ / 2) < n :=
    hN₀.trans_le (by exact_mod_cast (le_max_right 1 N₀).trans hn)
  have hquad : Mp * (n : ℝ) + C_err ≤ (ε₀ / 2) * (n : ℝ) ^ 2 := by
    have hmul := (div_lt_iff₀ (half_pos hε₀)).1 hN₀_lt
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left 1 N₀).trans hn
    nlinarith
  linarith [hsum_err]

end ColorBucketBounds

end DenseGraphLimits

end TauCeti
