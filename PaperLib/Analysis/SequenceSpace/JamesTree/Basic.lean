module

public import PaperLib.Analysis.SequenceSpace.JamesTree.DyadicTree
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# The James Tree Banach Space `JamesTree`

This module constructs the James tree Banach space `JamesTree` ($JT$) as the uniform completion of
the normed space `PreJamesTree` of finitely supported real-valued functions on `DyadicTree`
($2^{<\omega}$), and develops its foundational Banach space, coordinate, segment-sum, partition-
norm, and subtree-restriction theory:

1. **Pre-James tree space (`PreJamesTree`, `finsuppSegmentSum`, `finsuppPartitionNormSq`,
   `finsuppNormSq`)**: finitely supported real functions on `DyadicTree` equipped with segment
   sums `finsuppSegmentSum f S`, partition squared norms
   `finsuppPartitionNormSq f P = ∑' S : P.segments, (finsuppSegmentSum f S.1) ^ 2` (including
   summability, finite-sum trace representations, Cauchy--Schwarz upper bounds, and continuity on
   the compact space `TreePartition`), and the James tree norm `‖x‖ = √(finsuppNormSq x.toFinsupp)`.
2. **James tree Banach space (`JamesTree`, `JamesTree.ofFinsupp`, `JamesTree.basisVec`,
   `JamesTree.coordCLM`)**: the Banach space completion of `PreJamesTree`, the dense linear
   embedding `JamesTree.ofFinsupp` of `DyadicTree →₀ ℝ`, canonical unit basis vectors
   `JamesTree.basisVec u`, continuous coordinate functionals `JamesTree.coordCLM u` of norm at most
   `1`, the injective `FunLike JamesTree DyadicTree ℝ` coercion with extensionality
   `JamesTree.ext`, coordinate decay `JamesTree.coord_tendsto_zero`, and the coordinatewise
   `PartialOrder JamesTree`.
3. **Segment functionals and norm-attaining partitions (`JamesTree.segmentSumCLM`,
   `JamesTree.segmentSum`, `JamesTree.partitionNorm`, `JamesTree.exists_normingPartition`)**:
   continuous linear segment-sum functionals on segments `S`, level-ball partial-sum convergence
   `JamesTree.tendsto_segmentSum`, partition norms `JamesTree.partitionNorm x P`, continuity of
   `P ↦ JamesTree.partitionNorm x P` on `TreePartition`, the supremum formula
   `JamesTree.norm_eq_iSup_partitionNorm`, and attainment `JamesTree.exists_normingPartition`.
4. **Complete subtree restrictions and $\ell^2$ domination (`JamesTree.restrictSubtree`,
   `JamesTree.wedgeRestrict`, `JamesTree.l2Norm`)**: contractive projections
   `JamesTree.restrictSubtree K hK` onto complete subtrees `K`, segment-sum and partition-norm
   intertwining, existence of norm-attaining partitions supported in `K`
   (`JamesTree.exists_normingPartition_subset`), upward wedge restrictions
   `JamesTree.wedgeRestrict a`, and the $\ell^2$ norm `JamesTree.l2Norm x ≤ ‖x‖`.

## Main declarations

* `PreJamesTree`, `finsuppSegmentSum`, `finsuppPartitionNormSq`, `finsuppNormSq`.
* `JamesTree`, `JamesTree.ofFinsupp`, `JamesTree.basisVec`, `JamesTree.coordCLM`,
  `JamesTree.ext`, `JamesTree.abs_coord_le_norm`, `JamesTree.coord_tendsto_zero`.
* `JamesTree.segmentSumCLM`, `JamesTree.segmentSum`, `JamesTree.tendsto_segmentSum`,
  `JamesTree.partitionNorm`, `JamesTree.continuous_partitionNorm`,
  `JamesTree.norm_eq_iSup_partitionNorm`, `JamesTree.exists_normingPartition`.
* `JamesTree.restrictSubtree`, `JamesTree.exists_normingPartition_subset`,
  `JamesTree.wedgeRestrict`, `JamesTree.l2Norm`, `JamesTree.partitionNorm_singletons`,
  `JamesTree.l2Norm_le_norm`.

## Source correspondence

* Self-contained reusable Banach-space infrastructure for the James tree space `JT` built on
  `PaperLib.Analysis.SequenceSpace.JamesTree.DyadicTree`.

## References

* Spiros A. Argyros, *A Study of the Extreme Points in the Unit Ball of $JT$*, arXiv:2602.23207
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace PaperLib

/-! ### 1. Pre-James Tree Space and Finitely Supported Norm -/

/-- The vector space of finitely supported real-valued functions on `DyadicTree`, serving as the
dense pre-completion subspace of the James tree space `JamesTree`. -/
@[ext]
structure PreJamesTree where
  /-- The underlying finitely supported function `DyadicTree →₀ ℝ`. -/
  toFinsupp : DyadicTree →₀ ℝ

/-- Sum of values of a finitely supported function `f : DyadicTree →₀ ℝ` over a subset
`S : Set DyadicTree`. -/
def finsuppSegmentSum (f : DyadicTree →₀ ℝ) (S : Set DyadicTree) : ℝ :=
  @Finset.sum DyadicTree ℝ _
    (@Finset.filter DyadicTree (· ∈ S) (fun u ↦ Classical.propDecidable (u ∈ S)) f.support) f

/-- Definitional formula for `finsuppSegmentSum`. -/
theorem finsuppSegmentSum_def (f : DyadicTree →₀ ℝ) (S : Set DyadicTree)
    [DecidablePred (· ∈ S)] :
    finsuppSegmentSum f S = ∑ u ∈ f.support with u ∈ S, f u := by
  unfold finsuppSegmentSum
  congr 1
  exact Finset.filter_congr_decidable f.support (· ∈ S) _

private lemma finsuppSegmentSum_eq_sum_indicator_of_subset (f : DyadicTree →₀ ℝ)
    (S : Set DyadicTree) {F : Finset DyadicTree} (hF : f.support ⊆ F) :
    finsuppSegmentSum f S = ∑ u ∈ F, S.indicator f u := by
  classical
  rw [finsuppSegmentSum_def f S, Finset.sum_filter]
  have hsub : ∑ u ∈ f.support, (if u ∈ S then f u else 0) =
      ∑ u ∈ F, (if u ∈ S then f u else 0) :=
    Finset.sum_subset hF fun u _ hu ↦ by simp [Finsupp.notMem_support_iff.mp hu]
  rw [hsub]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ S <;> simp [hu]

private lemma finsuppSegmentSum_eq_sum_indicator (f : DyadicTree →₀ ℝ) (S : Set DyadicTree) :
    finsuppSegmentSum f S = ∑ u ∈ f.support, S.indicator f u :=
  finsuppSegmentSum_eq_sum_indicator_of_subset f S Subset.rfl

@[simp]
theorem finsuppSegmentSum_zero (S : Set DyadicTree) : finsuppSegmentSum 0 S = 0 := by
  simp [finsuppSegmentSum_eq_sum_indicator]

theorem finsuppSegmentSum_add (f g : DyadicTree →₀ ℝ) (S : Set DyadicTree) :
    finsuppSegmentSum (f + g) S = finsuppSegmentSum f S + finsuppSegmentSum g S := by
  rw [finsuppSegmentSum_eq_sum_indicator_of_subset (f + g) S Finsupp.support_add,
    finsuppSegmentSum_eq_sum_indicator_of_subset f S Finset.subset_union_left,
    finsuppSegmentSum_eq_sum_indicator_of_subset g S Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ S <;> simp [hu]

theorem finsuppSegmentSum_neg (f : DyadicTree →₀ ℝ) (S : Set DyadicTree) :
    finsuppSegmentSum (-f) S = -finsuppSegmentSum f S := by
  rw [finsuppSegmentSum_eq_sum_indicator_of_subset (-f) S (Finsupp.support_neg f).subset,
    finsuppSegmentSum_eq_sum_indicator f S, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ S <;> simp [hu]

theorem finsuppSegmentSum_sub (f g : DyadicTree →₀ ℝ) (S : Set DyadicTree) :
    finsuppSegmentSum (f - g) S = finsuppSegmentSum f S - finsuppSegmentSum g S := by
  rw [sub_eq_add_neg, finsuppSegmentSum_add, finsuppSegmentSum_neg, ← sub_eq_add_neg]

theorem finsuppSegmentSum_smul (c : ℝ) (f : DyadicTree →₀ ℝ) (S : Set DyadicTree) :
    finsuppSegmentSum (c • f) S = c * finsuppSegmentSum f S := by
  rw [finsuppSegmentSum_eq_sum_indicator_of_subset (c • f) S Finsupp.support_smul,
    finsuppSegmentSum_eq_sum_indicator f S, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ S <;> simp [hu]

@[simp]
theorem finsuppSegmentSum_empty (f : DyadicTree →₀ ℝ) : finsuppSegmentSum f ∅ = 0 := by
  simp [finsuppSegmentSum_eq_sum_indicator]

@[simp]
theorem finsuppSegmentSum_singleton (f : DyadicTree →₀ ℝ) (u : DyadicTree) :
    finsuppSegmentSum f {u} = f u := by
  rw [finsuppSegmentSum_eq_sum_indicator_of_subset f {u} (Finset.subset_insert u f.support)]
  simp

theorem finsuppSegmentSum_union_disjoint (f : DyadicTree →₀ ℝ) {S₁ S₂ : Set DyadicTree}
    (hdisj : Disjoint S₁ S₂) :
    finsuppSegmentSum f (S₁ ∪ S₂) = finsuppSegmentSum f S₁ + finsuppSegmentSum f S₂ := by
  rw [finsuppSegmentSum_eq_sum_indicator f (S₁ ∪ S₂), finsuppSegmentSum_eq_sum_indicator f S₁,
    finsuppSegmentSum_eq_sum_indicator f S₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ congrFun (Set.indicator_union_of_disjoint hdisj f) u

theorem finsuppSegmentSum_single (u : DyadicTree) (a : ℝ) (S : Set DyadicTree)
    [Decidable (u ∈ S)] :
    finsuppSegmentSum (Finsupp.single u a) S = if u ∈ S then a else 0 := by
  rw [finsuppSegmentSum_eq_sum_indicator_of_subset (Finsupp.single u a) S
    Finsupp.support_single_subset, Finset.sum_singleton]
  by_cases hu : u ∈ S <;> simp [hu]

private lemma finsuppSegmentSum_filter (f : DyadicTree →₀ ℝ) (S K : Set DyadicTree)
    [DecidablePred (· ∈ K)] :
    finsuppSegmentSum (f.filter (· ∈ K)) S = finsuppSegmentSum f (S ∩ K) := by
  rw [finsuppSegmentSum_eq_sum_indicator_of_subset (f.filter (· ∈ K)) S
    (Finset.filter_subset _ f.support), finsuppSegmentSum_eq_sum_indicator f (S ∩ K)]
  exact Finset.sum_congr rfl fun u _ ↦ by
    by_cases huS : u ∈ S <;> by_cases huK : u ∈ K <;> simp [huS, huK]

/-- Sum of squared segment sums of `f : DyadicTree →₀ ℝ` over a tree partition `P`. -/
def finsuppPartitionNormSq (f : DyadicTree →₀ ℝ) (P : TreePartition) : ℝ :=
  ∑' S : P.segments, (finsuppSegmentSum f S.val) ^ 2

theorem finsuppPartitionNormSq_def (f : DyadicTree →₀ ℝ) (P : TreePartition) :
    finsuppPartitionNormSq f P = ∑' S : P.segments, (finsuppSegmentSum f S.val) ^ 2 := by
  rfl

/-- The finite set of segments in `P` that intersect a finite node set `F : Finset DyadicTree`. -/
def activeSegFinset (P : TreePartition) (F : Finset DyadicTree) : Finset P.segments := by
  classical
  have hfin : {S : P.segments | (S.val ∩ (F : Set DyadicTree)).Nonempty}.Finite := by
    choose g hg using fun S : {S : P.segments | (S.val ∩
        (F : Set DyadicTree)).Nonempty} ↦ S.property
    refine Finite.of_injective (fun S ↦ (⟨g S, (hg S).2⟩ : F)) fun S₁ S₂ h ↦ ?_
    have hval : g S₁ = g S₂ := congrArg Subtype.val h
    have h2 : g S₁ ∈ S₂.val.val := by rw [hval]; exact (hg S₂).1
    exact Subtype.ext (Subtype.ext
      (P.pairwiseDisjoint.eq S₁.val.property S₂.val.property (Set.not_disjoint_iff.mpr ⟨g S₁,
          (hg S₁).1, h2⟩)))
  exact hfin.toFinset

theorem mem_activeSegFinset {P : TreePartition} {F : Finset DyadicTree} {S : P.segments} :
    S ∈ activeSegFinset P F ↔ (S.val ∩ (F : Set DyadicTree)).Nonempty := by
  classical
  exact Set.Finite.mem_toFinset _

private lemma finsuppSegmentSum_eq_zero_of_notMem_activeSegFinset {f : DyadicTree →₀ ℝ}
    {P : TreePartition} {F : Finset DyadicTree} (hF : f.support ⊆ F) {S : P.segments}
    (hS : S ∉ activeSegFinset P F) :
    finsuppSegmentSum f S.val = 0 := by
  rw [mem_activeSegFinset, Set.not_nonempty_iff_eq_empty] at hS
  rw [finsuppSegmentSum_eq_sum_indicator]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  have huS : u ∉ S.val := fun huS ↦ by
    have hmem : u ∈ S.val ∩ (F : Set DyadicTree) := ⟨huS, hF hu⟩
    rw [hS] at hmem
    exact hmem
  simp [huS]

/-- For any finitely supported `f` and partition `P`, the squared segment sums are summable. -/
theorem summable_sq_finsuppSegmentSum (f : DyadicTree →₀ ℝ) (P : TreePartition) :
    Summable (fun S : P.segments ↦ (finsuppSegmentSum f S.val) ^ 2) := by
  refine summable_of_ne_finset_zero (s := activeSegFinset P f.support) fun S hS ↦ ?_
  rw [finsuppSegmentSum_eq_zero_of_notMem_activeSegFinset Subset.rfl hS, sq, mul_zero]

private lemma finsuppPartitionNormSq_eq_sum_of_subset {f : DyadicTree →₀ ℝ} (P : TreePartition)
    {F : Finset DyadicTree} (hF : f.support ⊆ F) :
    finsuppPartitionNormSq f P = ∑ S ∈ activeSegFinset P F, (finsuppSegmentSum f S.val) ^ 2 := by
  rw [finsuppPartitionNormSq]
  refine tsum_eq_sum fun S hS ↦ ?_
  rw [finsuppSegmentSum_eq_zero_of_notMem_activeSegFinset hF hS, sq, mul_zero]

/-- Finite-sum representation of `finsuppPartitionNormSq f P` over segments meeting `f.support`. -/
theorem finsuppPartitionNormSq_eq_sum (f : DyadicTree →₀ ℝ) (P : TreePartition) :
    finsuppPartitionNormSq f P =
      ∑ S ∈ activeSegFinset P f.support, (finsuppSegmentSum f S.val) ^ 2 :=
  finsuppPartitionNormSq_eq_sum_of_subset P Subset.rfl

/-- Cauchy--Schwarz upper bound on `finsuppPartitionNormSq f P`. -/
theorem finsuppPartitionNormSq_le (f : DyadicTree →₀ ℝ) (P : TreePartition) :
    finsuppPartitionNormSq f P ≤ (f.support.card : ℝ) * ∑ u ∈ f.support, (f u) ^ 2 := by
  classical
  rw [finsuppPartitionNormSq_eq_sum]
  let A : P.segments → Finset DyadicTree := fun S ↦ f.support.filter (· ∈ S.val)
  have hsum1 : ∑ S ∈ activeSegFinset P f.support, (finsuppSegmentSum f S.val) ^ 2 ≤
      (f.support.card : ℝ) * ∑ S ∈ activeSegFinset P f.support, ∑ u ∈ A S, (f u) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [finsuppSegmentSum_def f S.val]
    exact (sq_sum_le_card_mul_sum_sq (s := A S) (f := fun u ↦ f u)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hdisj : (activeSegFinset P f.support : Set P.segments).PairwiseDisjoint A :=
    fun S₁ _ S₂ _ hne ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
      rw [Finset.mem_filter] at hu₁ hu₂
      exact hne (Subtype.ext (P.pairwiseDisjoint.eq S₁.property S₂.property
        (Set.not_disjoint_iff.mpr ⟨u, hu₁.2, hu₂.2⟩)))
  have hsub : (activeSegFinset P f.support).biUnion A ⊆ f.support := fun u hu ↦ by
    rcases Finset.mem_biUnion.mp hu with ⟨S, _, huS⟩
    exact (Finset.mem_filter.mp huS).1
  have hsum2 : ∑ S ∈ activeSegFinset P f.support, ∑ u ∈ A S, (f u) ^ 2 ≤
      ∑ u ∈ f.support, (f u) ^ 2 := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  exact hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (Nat.cast_nonneg _))

/-- Continuity of `P ↦ finsuppPartitionNormSq f P` on the compact space `TreePartition`. -/
theorem continuous_finsuppPartitionNormSq (f : DyadicTree →₀ ℝ) :
    Continuous (fun P : TreePartition ↦ finsuppPartitionNormSq f P) := by
  classical
  refine TreePartition.continuous_of_depends_on_finset_trace f.support fun P₁ P₂ htrace ↦ ?_
  let traceSet : TreePartition → Set (Set DyadicTree) :=
    fun P ↦ {T | ∃ S ∈ P.segments, T = S ∩ (f.support : Set DyadicTree) ∧ T.Nonempty}
  have hfin : ∀ P : TreePartition, (traceSet P).Finite := fun P ↦
    (Set.finite_range (fun S : activeSegFinset P f.support ↦
      S.val.val ∩ (f.support : Set DyadicTree))).subset
      (by rintro T ⟨S, hS, rfl, hne⟩; exact ⟨⟨⟨S, hS⟩, mem_activeSegFinset.mpr hne⟩, rfl⟩)
  have hrewrite : ∀ P : TreePartition,
      finsuppPartitionNormSq f P = ∑ T ∈ (hfin P).toFinset, (finsuppSegmentSum f T) ^ 2 := by
    intro P
    rw [finsuppPartitionNormSq_eq_sum]
    refine Finset.sum_bij (fun S _ ↦ S.val ∩ (f.support : Set DyadicTree))
      (fun S hS ↦ (Set.Finite.mem_toFinset _).mpr ⟨S.val, S.property, rfl, mem_activeSegFinset.mp
          hS⟩)
      (fun S₁ hS₁ S₂ _ heq ↦ by
        rcases mem_activeSegFinset.mp hS₁ with ⟨u, hu₁, huF⟩
        have hu₂ : u ∈ S₂.val := by
          have hmem : u ∈ S₂.val ∩ (f.support : Set DyadicTree) := by rw [← heq]; exact ⟨hu₁, huF⟩
          exact hmem.1
        exact Subtype.ext (P.pairwiseDisjoint.eq S₁.property S₂.property
          (Set.not_disjoint_iff.mpr ⟨u, hu₁, hu₂⟩)))
      (fun T hT ↦ by
        rcases (Set.Finite.mem_toFinset _).mp hT with ⟨S, hS, rfl, hne⟩
        exact ⟨⟨S, hS⟩, mem_activeSegFinset.mpr hne, rfl⟩)
      (fun S _ ↦ by
        congr 1
        rw [finsuppSegmentSum_def f S.val,
          finsuppSegmentSum_def f (S.val ∩ (f.support : Set DyadicTree))]
        congr 1; ext u; simp only [Finset.mem_filter, Set.mem_inter_iff, Finset.mem_coe]; tauto)
  rw [hrewrite P₁, hrewrite P₂]
  have hfinset : (hfin P₁).toFinset = (hfin P₂).toFinset := by
    ext T; rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    dsimp only [traceSet]; rw [htrace]
  rw [hfinset]

theorem finsuppPartitionNormSq_nonneg (f : DyadicTree →₀ ℝ) (P : TreePartition) :
    0 ≤ finsuppPartitionNormSq f P :=
  tsum_nonneg fun _ ↦ sq_nonneg _

@[simp]
theorem finsuppPartitionNormSq_zero (P : TreePartition) : finsuppPartitionNormSq 0 P = 0 := by
  simp [finsuppPartitionNormSq]

theorem finsuppPartitionNormSq_neg (f : DyadicTree →₀ ℝ) (P : TreePartition) :
    finsuppPartitionNormSq (-f) P = finsuppPartitionNormSq f P := by
  simp [finsuppPartitionNormSq, finsuppSegmentSum_neg]

theorem finsuppPartitionNormSq_smul (c : ℝ) (f : DyadicTree →₀ ℝ) (P : TreePartition) :
    finsuppPartitionNormSq (c • f) P = c ^ 2 * finsuppPartitionNormSq f P := by
  simp only [finsuppPartitionNormSq, finsuppSegmentSum_smul, mul_pow, tsum_mul_left]

private lemma sqrt_sum_sq_add_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    √(∑ i ∈ s, (a i + b i) ^ 2) ≤ √(∑ i ∈ s, a i ^ 2) + √(∑ i ∈ s, b i ^ 2) := by
  have ha : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hcs : ∑ i ∈ s, a i * b i ≤ √(∑ i ∈ s, a i ^ 2) * √(∑ i ∈ s, b i ^ 2) := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s a b)
  have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
      (∑ i ∈ s, a i ^ 2) + 2 * (∑ i ∈ s, a i * b i) + (∑ i ∈ s, b i ^ 2) := by
    simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

theorem sqrt_finsuppPartitionNormSq_add_le (f g : DyadicTree →₀ ℝ) (P : TreePartition) :
    √(finsuppPartitionNormSq (f + g) P) ≤
      √(finsuppPartitionNormSq f P) + √(finsuppPartitionNormSq g P) := by
  let F : Finset DyadicTree := f.support ∪ g.support
  have h1 : (f + g).support ⊆ F := Finsupp.support_add
  have h2 : f.support ⊆ F := Finset.subset_union_left
  have h3 : g.support ⊆ F := Finset.subset_union_right
  rw [finsuppPartitionNormSq_eq_sum_of_subset P h1, finsuppPartitionNormSq_eq_sum_of_subset P h2,
    finsuppPartitionNormSq_eq_sum_of_subset P h3]
  simp_rw [finsuppSegmentSum_add]
  exact sqrt_sum_sq_add_le (activeSegFinset P F)
    (fun S ↦ finsuppSegmentSum f S.val) (fun S ↦ finsuppSegmentSum g S.val)

/-- The squared James tree norm of a finitely supported function `f : DyadicTree →₀ ℝ`, defined as
the supremum of `finsuppPartitionNormSq f P` over all tree partitions `P : TreePartition`. -/
def finsuppNormSq (f : DyadicTree →₀ ℝ) : ℝ :=
  ⨆ P : TreePartition, finsuppPartitionNormSq f P

theorem finsuppNormSq_def (f : DyadicTree →₀ ℝ) :
    finsuppNormSq f = ⨆ P : TreePartition, finsuppPartitionNormSq f P := by
  rfl

theorem bddAbove_range_finsuppPartitionNormSq (f : DyadicTree →₀ ℝ) :
    BddAbove (Set.range fun P : TreePartition ↦ finsuppPartitionNormSq f P) :=
  ⟨(f.support.card : ℝ) * ∑ u ∈ f.support, (f u) ^ 2,
    fun _ ⟨P, hP⟩ ↦ hP ▸ finsuppPartitionNormSq_le f P⟩

theorem finsuppPartitionNormSq_le_finsuppNormSq (f : DyadicTree →₀ ℝ) (P : TreePartition) :
    finsuppPartitionNormSq f P ≤ finsuppNormSq f :=
  le_ciSup (bddAbove_range_finsuppPartitionNormSq f) P

theorem finsuppNormSq_nonneg (f : DyadicTree →₀ ℝ) : 0 ≤ finsuppNormSq f :=
  (finsuppPartitionNormSq_nonneg f TreePartition.singletons).trans
    (finsuppPartitionNormSq_le_finsuppNormSq f TreePartition.singletons)

@[simp]
theorem finsuppNormSq_zero : finsuppNormSq 0 = 0 := by simp [finsuppNormSq]

theorem finsuppNormSq_neg (f : DyadicTree →₀ ℝ) : finsuppNormSq (-f) = finsuppNormSq f := by
  simp [finsuppNormSq, finsuppPartitionNormSq_neg]

theorem finsuppNormSq_smul (c : ℝ) (f : DyadicTree →₀ ℝ) :
    finsuppNormSq (c • f) = c ^ 2 * finsuppNormSq f := by
  rw [finsuppNormSq, finsuppNormSq]
  simp_rw [finsuppPartitionNormSq_smul]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    refine le_antisymm
      (ciSup_le fun P ↦ mul_le_mul_of_nonneg_left
        (le_ciSup (bddAbove_range_finsuppPartitionNormSq f) P) hc2.le) ?_
    rw [← le_div_iff₀' hc2]
    refine ciSup_le fun P ↦ ?_
    rw [le_div_iff₀' hc2]
    exact le_ciSup (by simpa [finsuppPartitionNormSq_smul] using
      bddAbove_range_finsuppPartitionNormSq (c • f)) P

theorem sqrt_finsuppNormSq_add_le (f g : DyadicTree →₀ ℝ) :
    √(finsuppNormSq (f + g)) ≤ √(finsuppNormSq f) + √(finsuppNormSq g) := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ciSup_le fun P ↦ ?_⟩
  have h1 : √(finsuppPartitionNormSq (f + g) P) ≤ √(finsuppNormSq f) + √(finsuppNormSq g) :=
    (sqrt_finsuppPartitionNormSq_add_le f g P).trans
      (add_le_add (Real.sqrt_le_sqrt (finsuppPartitionNormSq_le_finsuppNormSq f P))
        (Real.sqrt_le_sqrt (finsuppPartitionNormSq_le_finsuppNormSq g P)))
  calc finsuppPartitionNormSq (f + g) P
      = (√(finsuppPartitionNormSq (f + g) P)) ^ 2 :=
        (Real.sq_sqrt (finsuppPartitionNormSq_nonneg _ P)).symm
    _ ≤ (√(finsuppNormSq f) + √(finsuppNormSq g)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2

private def singletonsEquiv : DyadicTree ≃ TreePartition.singletons.segments where
  toFun u := ⟨{u}, ⟨u, rfl⟩⟩
  invFun S := Classical.choose S.property
  left_inv u := by
    have h : ({u} : Set DyadicTree) = {Classical.choose (⟨u, rfl⟩ :
        ∃ v : DyadicTree, ({u} : Set DyadicTree) = {v})} :=
      Classical.choose_spec (⟨u, rfl⟩ : ∃ v : DyadicTree, ({u} : Set DyadicTree) = {v})
    exact (Set.singleton_eq_singleton_iff.mp h).symm
  right_inv S := Subtype.ext (Classical.choose_spec S.property).symm

theorem finsuppPartitionNormSq_singletons (f : DyadicTree →₀ ℝ) :
    finsuppPartitionNormSq f TreePartition.singletons = ∑' u : DyadicTree, (f u) ^ 2 := by
  rw [finsuppPartitionNormSq, ← singletonsEquiv.tsum_eq]
  simp [singletonsEquiv]

theorem abs_finsuppSegmentSum_le (f : DyadicTree →₀ ℝ) {S : Set DyadicTree}
    (hS : DyadicTree.IsSegment S) :
    |finsuppSegmentSum f S| ≤ √(finsuppNormSq f) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [Real.sqrt_nonneg]
  · let P := TreePartition.ofSegment S hS hne
    have h1 : (finsuppSegmentSum f S) ^ 2 = finsuppPartitionNormSq f P := by
      rw [finsuppPartitionNormSq]
      let S₀ : P.segments := ⟨S, rfl⟩
      rw [tsum_eq_single S₀ fun ⟨T, hT⟩ hne' ↦ False.elim (hne' (Subtype.ext hT))]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (h1 ▸ finsuppPartitionNormSq_le_finsuppNormSq f P)

@[simp]
theorem finsuppNormSq_single (u : DyadicTree) (a : ℝ) :
    finsuppNormSq (Finsupp.single u a) = a ^ 2 := by
  classical
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun P ↦ ?_
    by_cases hex : ∃ S : P.segments, u ∈ S.val
    · rcases hex with ⟨S₀, huS₀⟩
      rw [finsuppPartitionNormSq]
      have hother : ∀ S : P.segments, S ≠ S₀ →
          (finsuppSegmentSum (Finsupp.single u a) S.val) ^ 2 = 0 := fun S hne ↦ by
        have huS : u ∉ S.val := fun hu ↦
          hne (Subtype.ext (P.pairwiseDisjoint.eq S.property S₀.property
            (Set.not_disjoint_iff.mpr ⟨u, hu, huS₀⟩)))
        rw [finsuppSegmentSum_single, ite_eq_right huS, sq, mul_zero]
      rw [tsum_eq_single S₀ hother, finsuppSegmentSum_single, ite_eq_left huS₀]
    · push Not at hex
      rw [finsuppPartitionNormSq]
      have hzero : ∀ S : P.segments, (finsuppSegmentSum (Finsupp.single u a) S.val) ^ 2 = 0 :=
        fun S ↦ by rw [finsuppSegmentSum_single, ite_eq_right (hex S), sq, mul_zero]
      simp [hzero, sq_nonneg]
  · have h1 : a ^ 2 = (finsuppSegmentSum (Finsupp.single u a) {u}) ^ 2 := by simp
    have h2 : (finsuppSegmentSum (Finsupp.single u a) {u}) ^ 2 ≤
        finsuppPartitionNormSq (Finsupp.single u a) TreePartition.singletons :=
      Summable.le_tsum (summable_sq_finsuppSegmentSum _ _)
        ⟨{u}, TreePartition.mem_singletons.mpr ⟨u, rfl⟩⟩ fun _ _ ↦ sq_nonneg _
    exact (h1.trans_le h2).trans (finsuppPartitionNormSq_le_finsuppNormSq _ _)

theorem finsuppNormSq_eq_zero_iff (f : DyadicTree →₀ ℝ) : finsuppNormSq f = 0 ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, fun h ↦ h ▸ finsuppNormSq_zero⟩
  ext u
  have h1 : |f u| = |finsuppSegmentSum f {u}| := by simp
  have h2 := abs_finsuppSegmentSum_le f (DyadicTree.isSegment_singleton u)
  rw [hf, Real.sqrt_zero] at h2
  exact abs_nonpos_iff.mp (h1 ▸ h2)

private lemma finsuppNormSq_filter_le (f : DyadicTree →₀ ℝ) {K : Set DyadicTree}
    (hK : DyadicTree.IsCompleteSubtree K) [DecidablePred (· ∈ K)] :
    finsuppNormSq (f.filter (· ∈ K)) ≤ finsuppNormSq f := by
  classical
  refine ciSup_le fun P ↦ ?_
  let P_K := P.restrict K hK
  let F := (f.filter (· ∈ K)).support
  have hmemK : ∀ u ∈ F, u ∈ K := fun u hu ↦ by
    by_contra huK
    exact Finsupp.mem_support_iff.mp hu (Finsupp.filter_apply_neg (· ∈ K) f huK)
  rw [finsuppPartitionNormSq_eq_sum_of_subset P (Subset.rfl : F ⊆ F)]
  let φ : activeSegFinset P F → P_K.segments := fun S ↦
    ⟨S.val.val ∩ K, ⟨S.val.val, S.val.property, rfl, by
      rcases mem_activeSegFinset.mp S.property with ⟨u, huS, huF⟩
      exact ⟨u, huS, hmemK u huF⟩⟩⟩
  have hφ_inj : Function.Injective φ := fun S₁ S₂ heq ↦ by
    rcases mem_activeSegFinset.mp S₁.property with ⟨u, hu₁, huF⟩
    have hval : S₁.val.val ∩ K = S₂.val.val ∩ K := congrArg Subtype.val heq
    have hu₂ : u ∈ S₂.val.val := by
      have hmem : u ∈ S₂.val.val ∩ K := by rw [← hval]; exact ⟨hu₁, hmemK u huF⟩
      exact hmem.1
    exact Subtype.ext (Subtype.ext (P.pairwiseDisjoint.eq S₁.val.property S₂.val.property
      (Set.not_disjoint_iff.mpr ⟨u, hu₁, hu₂⟩)))
  rw [← Finset.sum_coe_sort (activeSegFinset P F)]
  have hterm : ∀ S : activeSegFinset P F,
      (finsuppSegmentSum (f.filter (· ∈ K)) S.val.val) ^ 2 = (finsuppSegmentSum f (φ S).val) ^ 2 :=
    fun S ↦ by rw [finsuppSegmentSum_filter]
  simp_rw [hterm]
  have hsum_le : ∑ S : activeSegFinset P F, (finsuppSegmentSum f (φ S).val) ^ 2 ≤
      finsuppPartitionNormSq f P_K := by
    rw [finsuppPartitionNormSq, ← Finset.sum_image (f := fun T : P_K.segments ↦
      (finsuppSegmentSum f T.val) ^ 2) fun S₁ _ S₂ _ h ↦ hφ_inj h]
    exact Summable.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _) (summable_sq_finsuppSegmentSum f P_K)
  exact hsum_le.trans (finsuppPartitionNormSq_le_finsuppNormSq f P_K)

namespace PreJamesTree

section Setup

/-- Local additive commutative group structure on `PreJamesTree`. -/
local instance instLocalAddCommGroup : AddCommGroup PreJamesTree where
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩
  nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul z x := ⟨z • x.toFinsupp⟩
  add_assoc x y z := by ext u; exact add_assoc _ _ _
  zero_add x := by ext u; exact zero_add _
  add_zero x := by ext u; exact add_zero _
  nsmul_zero x := by change (⟨0 • x.toFinsupp⟩ : PreJamesTree) = ⟨0⟩; rw [zero_smul]
  nsmul_succ n x := by
    change (⟨(n + 1) • x.toFinsupp⟩ : PreJamesTree) = ⟨n • x.toFinsupp + x.toFinsupp⟩
    rw [succ_nsmul]
  zsmul_zero' x := by change (⟨(0 : ℤ) • x.toFinsupp⟩ : PreJamesTree) = ⟨0⟩; rw [zero_smul]
  zsmul_succ' n x := by
    change (⟨(↑n + 1 : ℤ) • x.toFinsupp⟩ : PreJamesTree) = ⟨(↑n : ℤ) • x.toFinsupp + x.toFinsupp⟩
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    change (⟨Int.negSucc n • x.toFinsupp⟩ : PreJamesTree) = ⟨-((n + 1 : ℕ) • x.toFinsupp)⟩
    rw [negSucc_zsmul]
  neg_add_cancel x := by ext u; exact neg_add_cancel _
  add_comm x y := by ext u; exact add_comm _ _
  sub_eq_add_neg x y := by ext u; exact sub_eq_add_neg _ _

/-- Local `ℝ`-module structure on `PreJamesTree`. -/
local instance instLocalModule : Module ℝ PreJamesTree where
  smul c x := ⟨c • x.toFinsupp⟩
  one_smul x := by ext u; exact one_smul _ _
  mul_smul a b x := by ext u; exact mul_smul _ _ _
  smul_zero a := by ext u; exact smul_zero _
  smul_add a x y := by ext u; exact smul_add _ _ _
  add_smul a b x := by ext u; exact add_smul _ _ _
  zero_smul x := by ext u; exact zero_smul _ _

/-- Local norm structure on `PreJamesTree`. -/
local instance instLocalNorm : Norm PreJamesTree where
  norm x := √(finsuppNormSq x.toFinsupp)

theorem normedSpaceCore : NormedSpace.Core ℝ PreJamesTree where
  norm_nonneg x := Real.sqrt_nonneg _
  norm_smul c x := by
    change √(finsuppNormSq (c • x.toFinsupp)) = |c| * √(finsuppNormSq x.toFinsupp)
    rw [finsuppNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  norm_triangle x y := sqrt_finsuppNormSq_add_le x.toFinsupp y.toFinsupp
  norm_eq_zero_iff x := by
    change √(finsuppNormSq x.toFinsupp) = 0 ↔ x = ⟨0⟩
    rw [Real.sqrt_eq_zero (finsuppNormSq_nonneg _), finsuppNormSq_eq_zero_iff,
      PreJamesTree.ext_iff]

instance instNormedAddCommGroup : NormedAddCommGroup PreJamesTree :=
  NormedAddCommGroup.ofCore normedSpaceCore

instance instNormedSpace : NormedSpace ℝ PreJamesTree :=
  NormedSpace.ofCore normedSpaceCore

end Setup

@[simp] theorem toFinsupp_zero : (0 : PreJamesTree).toFinsupp = 0 := by rfl
@[simp] theorem toFinsupp_add (x y : PreJamesTree) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := by rfl
@[simp] theorem toFinsupp_neg (x : PreJamesTree) : (-x).toFinsupp = -x.toFinsupp := by rfl
@[simp] theorem toFinsupp_sub (x y : PreJamesTree) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := by rfl
@[simp] theorem toFinsupp_smul (c : ℝ) (x : PreJamesTree) :
    (c • x).toFinsupp = c • x.toFinsupp := by
  change (instLocalModule.smul c x).toFinsupp = c • x.toFinsupp
  rfl
theorem norm_def (x : PreJamesTree) : ‖x‖ = √(finsuppNormSq x.toFinsupp) := by
  change instLocalNorm.norm x = √(finsuppNormSq x.toFinsupp)
  rfl
theorem norm_sq (x : PreJamesTree) : ‖x‖ ^ 2 = finsuppNormSq x.toFinsupp := by
  rw [norm_def]; exact Real.sq_sqrt (finsuppNormSq_nonneg x.toFinsupp)

end PreJamesTree

/-! ### 2. The James Tree Banach Space, Basis Vectors, Coordinates, and Order -/

/-- The James tree Banach space `JamesTree` ($JT$), defined as the uniform completion of
`PreJamesTree`. -/
structure JamesTree where
  /-- The underlying element in the uniform completion of `PreJamesTree`. -/
  toCompl : UniformSpace.Completion PreJamesTree

namespace JamesTree

lemma toCompl_injective : Function.Injective JamesTree.toCompl := by
  rintro ⟨a⟩ ⟨b⟩ h; cases h; rfl

section Setup

/-- Local additive commutative group structure on `JamesTree`. -/
local instance instLocalAddCommGroup : AddCommGroup JamesTree where
  add x y := ⟨x.toCompl + y.toCompl⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toCompl⟩
  sub x y := ⟨x.toCompl - y.toCompl⟩
  nsmul n x := ⟨n • x.toCompl⟩
  zsmul z x := ⟨z • x.toCompl⟩
  add_assoc x y z := toCompl_injective (add_assoc _ _ _)
  zero_add x := toCompl_injective (zero_add _)
  add_zero x := toCompl_injective (add_zero _)
  nsmul_zero x := toCompl_injective (zero_nsmul _)
  nsmul_succ n x := toCompl_injective (succ_nsmul _ _)
  zsmul_zero' x := toCompl_injective (zero_zsmul _)
  zsmul_succ' n x := by
    change (⟨(↑n + 1 : ℤ) • x.toCompl⟩ : JamesTree) = ⟨(↑n : ℤ) • x.toCompl + x.toCompl⟩
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    change (⟨Int.negSucc n • x.toCompl⟩ : JamesTree) = ⟨-(n.succ • x.toCompl)⟩
    rw [negSucc_zsmul, Nat.succ_eq_add_one]
  neg_add_cancel x := toCompl_injective (neg_add_cancel _)
  add_comm x y := toCompl_injective (add_comm _ _)
  sub_eq_add_neg x y := toCompl_injective (sub_eq_add_neg _ _)

/-- Local `ℝ`-module structure on `JamesTree`. -/
local instance instLocalModule : Module ℝ JamesTree where
  smul c x := ⟨c • x.toCompl⟩
  one_smul x := toCompl_injective (one_smul ℝ x.toCompl)
  mul_smul a b x := toCompl_injective (mul_smul a b x.toCompl)
  smul_zero a := toCompl_injective (smul_zero a)
  smul_add a x y := toCompl_injective (smul_add a x.toCompl y.toCompl)
  add_smul a b x := toCompl_injective (add_smul a b x.toCompl)
  zero_smul x := toCompl_injective (zero_smul ℝ x.toCompl)

/-- Local norm structure on `JamesTree`. -/
local instance instLocalNorm : Norm JamesTree where
  norm x := ‖x.toCompl‖

theorem normedSpaceCore : NormedSpace.Core ℝ JamesTree where
  norm_nonneg x := norm_nonneg x.toCompl
  norm_smul c x := norm_smul c x.toCompl
  norm_triangle x y := norm_add_le x.toCompl y.toCompl
  norm_eq_zero_iff x := by
    change ‖x.toCompl‖ = 0 ↔ x = ⟨0⟩
    rw [norm_eq_zero]
    exact ⟨fun h ↦ toCompl_injective h, fun h ↦ congrArg JamesTree.toCompl h⟩

instance instNormedAddCommGroup : NormedAddCommGroup JamesTree :=
  NormedAddCommGroup.ofCore normedSpaceCore

instance instNormedSpace : NormedSpace ℝ JamesTree :=
  NormedSpace.ofCore normedSpaceCore

end Setup

@[simp] theorem toCompl_zero : (0 : JamesTree).toCompl = 0 := by rfl
@[simp] theorem toCompl_add (x y : JamesTree) : (x + y).toCompl = x.toCompl + y.toCompl := by rfl
@[simp] theorem toCompl_neg (x : JamesTree) : (-x).toCompl = -x.toCompl := by rfl
@[simp] theorem toCompl_sub (x y : JamesTree) : (x - y).toCompl = x.toCompl - y.toCompl := by rfl
@[simp] theorem toCompl_smul (c : ℝ) (x : JamesTree) :
    (c • x).toCompl = c • x.toCompl := by
  change (instLocalModule.smul c x).toCompl = c • x.toCompl
  rfl
@[simp] theorem norm_toCompl (x : JamesTree) : ‖x.toCompl‖ = ‖x‖ := by
  change ‖x.toCompl‖ = instLocalNorm.norm x
  rfl

/-- Linear isometric equivalence between `JamesTree` and `UniformSpace.Completion PreJamesTree`. -/
@[expose] def toComplEquiv : JamesTree ≃ₗᵢ[ℝ] UniformSpace.Completion PreJamesTree where
  toFun := JamesTree.toCompl
  invFun := JamesTree.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := toCompl_smul c x
  norm_map' x := (norm_toCompl x).symm

instance instCompleteSpace : CompleteSpace JamesTree :=
  toComplEquiv.toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Canonical linear embedding of finitely supported functions `DyadicTree →₀ ℝ` into
`JamesTree`. -/
def ofFinsupp : (DyadicTree →₀ ℝ) →ₗ[ℝ] JamesTree where
  toFun f := ⟨((⟨f⟩ : PreJamesTree) : UniformSpace.Completion PreJamesTree)⟩
  map_add' f g :=
    toCompl_injective (UniformSpace.Completion.coe_add (⟨f⟩ : PreJamesTree) (⟨g⟩ : PreJamesTree))
  map_smul' c f :=
    toCompl_injective (UniformSpace.Completion.coe_smul c (⟨f⟩ : PreJamesTree))

theorem ofFinsupp_def (f : DyadicTree →₀ ℝ) :
    ofFinsupp f = ⟨((⟨f⟩ : PreJamesTree) : UniformSpace.Completion PreJamesTree)⟩ := by rfl
theorem ofFinsupp_add (f g : DyadicTree →₀ ℝ) :
    ofFinsupp (f + g) = ofFinsupp f + ofFinsupp g := ofFinsupp.map_add f g
theorem ofFinsupp_smul (c : ℝ) (f : DyadicTree →₀ ℝ) :
    ofFinsupp (c • f) = c • ofFinsupp f := ofFinsupp.map_smul c f
theorem ofFinsupp_zero : ofFinsupp 0 = 0 := ofFinsupp.map_zero
theorem ofFinsupp_neg (f : DyadicTree →₀ ℝ) : ofFinsupp (-f) = -ofFinsupp f := ofFinsupp.map_neg f
theorem ofFinsupp_sub (f g : DyadicTree →₀ ℝ) :
    ofFinsupp (f - g) = ofFinsupp f - ofFinsupp g := ofFinsupp.map_sub f g
theorem norm_ofFinsupp (f : DyadicTree →₀ ℝ) : ‖ofFinsupp f‖ = √(finsuppNormSq f) := by
  rw [ofFinsupp_def, ← norm_toCompl, UniformSpace.Completion.norm_coe, PreJamesTree.norm_def]
theorem ofFinsupp_injective : Function.Injective ofFinsupp := fun _ _ h ↦
  congrArg PreJamesTree.toFinsupp
    (UniformSpace.Completion.coe_injective PreJamesTree (congrArg JamesTree.toCompl h))

theorem denseRange_ofFinsupp : DenseRange ofFinsupp := by
  have hpre : Function.Surjective (PreJamesTree.mk : (DyadicTree →₀ ℝ) → PreJamesTree) :=
    fun ⟨f⟩ ↦ ⟨f, rfl⟩
  have h1 : DenseRange ((fun x : PreJamesTree ↦ (x : UniformSpace.Completion PreJamesTree)) ∘
      PreJamesTree.mk) :=
    UniformSpace.Completion.denseRange_coe.comp hpre.denseRange
      (UniformSpace.Completion.continuous_coe PreJamesTree)
  exact toComplEquiv.symm.toHomeomorph.surjective.denseRange.comp h1
    toComplEquiv.symm.continuous

/-- Density induction principle on `JamesTree`: a closed property holding on `ofFinsupp f` for
all `f : DyadicTree →₀ ℝ` holds on all of `JamesTree`. -/
theorem induction_on {p : JamesTree → Prop} (x : JamesTree) (hp : IsClosed {y | p y})
    (ih : ∀ f : DyadicTree →₀ ℝ, p (ofFinsupp f)) : p x :=
  denseRange_ofFinsupp.induction_on x hp ih

/-- The canonical unit basis vector `e_u` at node `u : DyadicTree` in `JamesTree`. -/
def basisVec (u : DyadicTree) : JamesTree := ofFinsupp (Finsupp.single u 1)

theorem basisVec_def (u : DyadicTree) : basisVec u = ofFinsupp (Finsupp.single u 1) := by rfl

@[simp] theorem norm_basisVec (u : DyadicTree) : ‖basisVec u‖ = 1 := by
  rw [basisVec, norm_ofFinsupp, finsuppNormSq_single]; norm_num

/-- Continuous linear coordinate evaluation functional `x ↦ x.toFinsupp u` on
`PreJamesTree`. -/
def preCoordCLM (u : DyadicTree) : PreJamesTree →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.toFinsupp u
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ by simp }
    1
    fun x ↦ by
      rw [one_mul, PreJamesTree.norm_def]
      have h := abs_finsuppSegmentSum_le x.toFinsupp (DyadicTree.isSegment_singleton u)
      rw [finsuppSegmentSum_singleton] at h
      exact h

/-- The continuous linear coordinate functional `x ↦ x u` on `JamesTree`. -/
def coordCLM (u : DyadicTree) : JamesTree →L[ℝ] ℝ :=
  (preCoordCLM u).fromCompletion.comp toComplEquiv.toContinuousLinearEquiv.toContinuousLinearMap

theorem coordCLM_ofFinsupp (u : DyadicTree) (f : DyadicTree →₀ ℝ) :
    coordCLM u (ofFinsupp f) = f u := by
  change (preCoordCLM u).fromCompletion
    ((⟨f⟩ : PreJamesTree) : UniformSpace.Completion PreJamesTree) = f u
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

theorem norm_coordCLM_le (u : DyadicTree) : ‖coordCLM u‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine induction_on x (isClosed_le (coordCLM u).continuous.norm continuous_norm) fun f ↦ ?_
  rw [coordCLM_ofFinsupp, norm_ofFinsupp]
  simpa using abs_finsuppSegmentSum_le f (DyadicTree.isSegment_singleton u)

theorem coordCLM_basisVec (u v : DyadicTree) :
    coordCLM u (basisVec v) = if v = u then 1 else 0 := by
  rw [basisVec, coordCLM_ofFinsupp, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

private lemma eq_zero_of_forall_coordCLM_eq_zero {x : JamesTree}
    (hx : ∀ u : DyadicTree, coordCLM u x = 0) : x = 0 := by
  classical
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  rcases Metric.mem_closure_range_iff.mp (denseRange_ofFinsupp x) (ε / 4) (by linarith) with
    ⟨f, hf⟩
  rw [dist_eq_norm] at hf
  let K : Set DyadicTree := DyadicTree.completeSubtreeHull (f.support : Set DyadicTree)
  have hK : DyadicTree.IsCompleteSubtree K := DyadicTree.isCompleteSubtree_completeSubtreeHull _
  have hK_fin : K.Finite := by
    have hK_eq : K = ⋃ u ∈ f.support, ⋃ v ∈ f.support, Set.Icc u v := by
      ext w
      rw [DyadicTree.mem_completeSubtreeHull]
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_Icc]
      exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨u, hu, v, hv, h⟩,
        fun ⟨u, hu, v, hv, h⟩ ↦ ⟨u, hu, v, hv, h⟩⟩
    rw [hK_eq]
    exact f.support.finite_toSet.biUnion fun u _ ↦
      f.support.finite_toSet.biUnion fun v _ ↦ DyadicTree.finite_Icc u v
  let K_fin : Finset DyadicTree := hK_fin.toFinset
  let δ : ℝ := (ε / 4) / ((K_fin.card : ℝ) + 1)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  rcases Metric.mem_closure_range_iff.mp (denseRange_ofFinsupp x)
      (min (ε / 4) δ) (lt_min (by linarith) hδ) with ⟨g, hg⟩
  rw [dist_eq_norm] at hg
  let g_K : DyadicTree →₀ ℝ := g.filter (· ∈ K)
  have hsum_eval : ∀ (s : Finset DyadicTree) (h : DyadicTree → DyadicTree →₀ ℝ)
      (v : DyadicTree), (∑ u ∈ s, h u) v = ∑ u ∈ s, h u v := by
    intro s h v
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  have hgK_eq : g_K = ∑ u ∈ K_fin, (g u) • Finsupp.single u 1 := by
    ext v
    rw [hsum_eval]
    by_cases hv : v ∈ K_fin
    · rw [Finsupp.filter_apply_pos (· ∈ K) g (hK_fin.mem_toFinset.mp hv),
        ← Finset.add_sum_erase K_fin _ hv]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one]
      rw [Finset.sum_eq_zero (fun u hu ↦ by
        have huv : u ≠ v := Finset.ne_of_mem_erase hu
        simp [huv]), add_zero]
    · rw [Finsupp.filter_apply_neg (· ∈ K) g (mt hK_fin.mem_toFinset.mpr hv)]
      symm
      exact Finset.sum_eq_zero fun u hu ↦ by
        have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
        simp [huv]
  have hnorm_gK : ‖ofFinsupp g_K‖ ≤ ε / 4 := by
    rw [hgK_eq, map_sum]
    calc ‖∑ u ∈ K_fin, ofFinsupp ((g u) • Finsupp.single u 1)‖
        ≤ ∑ u ∈ K_fin, ‖ofFinsupp ((g u) • Finsupp.single u 1)‖ := norm_sum_le _ _
      _ = ∑ u ∈ K_fin, |g u| := Finset.sum_congr rfl fun u _ ↦ by
          rw [ofFinsupp_smul, norm_smul, Real.norm_eq_abs, ← basisVec_def, norm_basisVec, mul_one]
      _ ≤ ∑ _ ∈ K_fin, δ := Finset.sum_le_sum fun u _ ↦ le_of_lt <| calc
          |g u| = |coordCLM u (ofFinsupp g - x)| := by
                rw [map_sub, coordCLM_ofFinsupp, hx u, sub_zero]
            _ ≤ ‖coordCLM u‖ * ‖ofFinsupp g - x‖ := (coordCLM u).le_opNorm _
            _ ≤ 1 * ‖x - ofFinsupp g‖ := by
                rw [norm_sub_rev]
                exact mul_le_mul_of_nonneg_right (norm_coordCLM_le u) (norm_nonneg _)
            _ < δ := by linarith [lt_of_lt_of_le hg (min_le_right _ _)]
      _ = (K_fin.card : ℝ) * δ := by simp
      _ ≤ ε / 4 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hfgK : f - g_K = (f - g).filter (· ∈ K) := by
    ext u
    simp only [FunLike.coe_sub, Pi.sub_apply, g_K, Finsupp.filter_apply]
    split_ifs with hu
    · rfl
    · have hfu : f u = 0 := by
        by_contra hne
        exact hu (DyadicTree.subset_completeSubtreeHull _ (Finsupp.mem_support_iff.mpr hne))
      simp [hfu]
  have hnorm_fgK : ‖ofFinsupp (f - g_K)‖ ≤ ε / 2 := by
    rw [hfgK, norm_ofFinsupp]
    calc √(finsuppNormSq ((f - g).filter (· ∈ K)))
        ≤ √(finsuppNormSq (f - g)) := Real.sqrt_le_sqrt (finsuppNormSq_filter_le (f - g) hK)
      _ = ‖ofFinsupp f - ofFinsupp g‖ := by rw [← ofFinsupp_sub, norm_ofFinsupp]
      _ ≤ ‖ofFinsupp f - x‖ + ‖x - ofFinsupp g‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 4 + ε / 4 := by
          rw [norm_sub_rev (ofFinsupp f) x]
          exact add_le_add hf.le (hg.trans_le (min_le_left _ _)).le
      _ = ε / 2 := by ring
  have hdecomp : x = (x - ofFinsupp f) + (ofFinsupp (f - g_K) + ofFinsupp g_K) := by
    rw [ofFinsupp_sub, sub_add_cancel, sub_add_cancel]
  calc ‖x‖ = ‖(x - ofFinsupp f) + (ofFinsupp (f - g_K) + ofFinsupp g_K)‖ := by rw [← hdecomp]
    _ ≤ ‖x - ofFinsupp f‖ + ‖ofFinsupp (f - g_K) + ofFinsupp g_K‖ := norm_add_le _ _
    _ ≤ ‖x - ofFinsupp f‖ + (‖ofFinsupp (f - g_K)‖ + ‖ofFinsupp g_K‖) :=
        add_le_add_right (norm_add_le _ _) ‖x - ofFinsupp f‖
    _ ≤ ε / 4 + (ε / 2 + ε / 4) := add_le_add hf.le (add_le_add hnorm_fgK hnorm_gK)
    _ = ε := by ring

instance instFunLike : FunLike JamesTree DyadicTree ℝ where
  coe x u := coordCLM u x
  coe_injective x y h := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_coordCLM_eq_zero fun u ↦ ?_
    rw [map_sub, sub_eq_zero]
    exact congrFun h u

@[simp] theorem coordCLM_apply (u : DyadicTree) (x : JamesTree) : coordCLM u x = x u := by rfl
@[simp] theorem ofFinsupp_apply (f : DyadicTree →₀ ℝ) (u : DyadicTree) :
    (ofFinsupp f) u = f u := coordCLM_ofFinsupp u f
@[simp] theorem basisVec_apply (u v : DyadicTree) : basisVec u v = if v = u then 1 else 0 := by
  change coordCLM v (basisVec u) = _
  rw [coordCLM_basisVec]
  by_cases h : u = v <;> simp [h, eq_comm]
@[simp] theorem zero_apply (u : DyadicTree) : (0 : JamesTree) u = 0 := (coordCLM u).map_zero
@[simp] theorem add_apply (x y : JamesTree) (u : DyadicTree) :
    (x + y) u = x u + y u := (coordCLM u).map_add x y
@[simp] theorem sub_apply (x y : JamesTree) (u : DyadicTree) :
    (x - y) u = x u - y u := (coordCLM u).map_sub x y
@[simp] theorem neg_apply (x : JamesTree) (u : DyadicTree) : (-x) u = -x u := (coordCLM u).map_neg x
@[simp] theorem smul_apply (c : ℝ) (x : JamesTree) (u : DyadicTree) :
    (c • x) u = c * x u := (coordCLM u).map_smul c x

/-- Extensionality for `JamesTree`: two elements are equal if and only if all their coordinates
coincide. -/
@[ext]
theorem ext {x y : JamesTree} (h : ∀ u : DyadicTree, x u = y u) : x = y := DFunLike.ext x y h

/-- Every coordinate `|x u|` of `x : JamesTree` is bounded above by `‖x‖`. -/
theorem abs_coord_le_norm (x : JamesTree) (u : DyadicTree) : |x u| ≤ ‖x‖ := by
  calc |x u| = |coordCLM u x| := rfl
    _ ≤ ‖coordCLM u‖ * ‖x‖ := (coordCLM u).le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_coordCLM_le u) (norm_nonneg x)
    _ = ‖x‖ := one_mul _

/-- The coordinates of any `x : JamesTree` tend to `0` along `cofinite`. -/
theorem coord_tendsto_zero (x : JamesTree) : Tendsto (fun u ↦ x u) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases Metric.mem_closure_range_iff.mp (denseRange_ofFinsupp x) ε hε with ⟨f, hf⟩
  rw [dist_eq_norm] at hf
  rw [Filter.eventually_cofinite]
  refine f.support.finite_toSet.subset fun u hu ↦ ?_
  rw [Set.mem_ofPred_eq, not_lt, Real.dist_eq, sub_zero] at hu
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro hfu
  have hle : |x u| < ε := calc
    |x u| = |(x - ofFinsupp f) u| := by simp [hfu]
    _ ≤ ‖x - ofFinsupp f‖ := abs_coord_le_norm (x - ofFinsupp f) u
    _ < ε := hf
  linarith

/-- Coordinatewise partial order on `JamesTree`: `x ≤ y` iff `∀ u, x u ≤ y u`. -/
instance instPartialOrder : PartialOrder JamesTree where
  le x y := ∀ u : DyadicTree, x u ≤ y u
  le_refl _ _ := le_rfl
  le_trans _ _ _ hxy hyz u := (hxy u).trans (hyz u)
  le_antisymm _ _ hxy hyx := JamesTree.ext fun u ↦ le_antisymm (hxy u) (hyx u)

theorem le_def {x y : JamesTree} : x ≤ y ↔ ∀ u : DyadicTree, x u ≤ y u := by exact Iff.rfl

theorem nonneg_def {x : JamesTree} : 0 ≤ x ↔ ∀ u : DyadicTree, 0 ≤ x u := by simp [le_def]

theorem basisVec_nonneg (u : DyadicTree) : 0 ≤ basisVec u := by
  rw [nonneg_def]; intro v; rw [basisVec_apply]; split_ifs <;> norm_num

/-! ### 3. Segment Sums, Partition Norms, and Norming Partitions -/

/-- Continuous linear segment-sum functional on `PreJamesTree` along segment `S`. -/
def preSegmentSumCLM (S : Set DyadicTree) (hS : DyadicTree.IsSegment S) :
    PreJamesTree →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ finsuppSegmentSum x.toFinsupp S
      map_add' := fun x y ↦ finsuppSegmentSum_add x.toFinsupp y.toFinsupp S
      map_smul' := fun c x ↦ by simpa using finsuppSegmentSum_smul c x.toFinsupp S }
    1
    fun x ↦ by
      rw [one_mul, PreJamesTree.norm_def]
      exact abs_finsuppSegmentSum_le x.toFinsupp hS

/-- The continuous linear segment-sum functional on `JamesTree` associated with a segment
`S : Set DyadicTree`. -/
def segmentSumCLM (S : Set DyadicTree) (hS : DyadicTree.IsSegment S) : JamesTree →L[ℝ] ℝ :=
  (preSegmentSumCLM S hS).fromCompletion.comp
    toComplEquiv.toContinuousLinearEquiv.toContinuousLinearMap

private lemma segmentSumCLM_ofFinsupp (S : Set DyadicTree) (hS : DyadicTree.IsSegment S)
    (f : DyadicTree →₀ ℝ) :
    segmentSumCLM S hS (ofFinsupp f) = finsuppSegmentSum f S := by
  change (preSegmentSumCLM S hS).fromCompletion
    ((⟨f⟩ : PreJamesTree) : UniformSpace.Completion PreJamesTree) = finsuppSegmentSum f S
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

theorem norm_segmentSumCLM_le (S : Set DyadicTree) (hS : DyadicTree.IsSegment S) :
    ‖segmentSumCLM S hS‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine induction_on x (isClosed_le (segmentSumCLM S hS).continuous.norm continuous_norm)
    fun f ↦ ?_
  rw [segmentSumCLM_ofFinsupp, norm_ofFinsupp]
  exact abs_finsuppSegmentSum_le f hS

/-- The sum of coordinates of `x : JamesTree` along a segment `S : Set DyadicTree`. -/
def segmentSum (x : JamesTree) (S : Set DyadicTree) (hS : DyadicTree.IsSegment S) : ℝ :=
  segmentSumCLM S hS x

theorem segmentSum_def (x : JamesTree) (S : Set DyadicTree) (hS : DyadicTree.IsSegment S) :
    segmentSum x S hS = segmentSumCLM S hS x := by rfl

@[simp]
theorem segmentSumCLM_apply (S : Set DyadicTree) (hS : DyadicTree.IsSegment S) (x : JamesTree) :
    segmentSumCLM S hS x = segmentSum x S hS := by rfl

@[simp]
theorem segmentSum_ofFinsupp (f : DyadicTree →₀ ℝ) (S : Set DyadicTree)
    (hS : DyadicTree.IsSegment S) :
    segmentSum (ofFinsupp f) S hS = finsuppSegmentSum f S :=
  segmentSumCLM_ofFinsupp S hS f

theorem abs_segmentSum_le_norm (x : JamesTree) (S : Set DyadicTree)
    (hS : DyadicTree.IsSegment S) : |segmentSum x S hS| ≤ ‖x‖ := by
  calc |segmentSum x S hS| = |segmentSumCLM S hS x| := rfl
    _ ≤ ‖segmentSumCLM S hS‖ * ‖x‖ := (segmentSumCLM S hS).le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_segmentSumCLM_le S hS) (norm_nonneg x)
    _ = ‖x‖ := one_mul _

theorem segmentSum_add (x y : JamesTree) (S : Set DyadicTree) (hS : DyadicTree.IsSegment S) :
    segmentSum (x + y) S hS = segmentSum x S hS + segmentSum y S hS :=
  (segmentSumCLM S hS).map_add x y
theorem segmentSum_sub (x y : JamesTree) (S : Set DyadicTree) (hS : DyadicTree.IsSegment S) :
    segmentSum (x - y) S hS = segmentSum x S hS - segmentSum y S hS :=
  (segmentSumCLM S hS).map_sub x y
theorem segmentSum_smul (c : ℝ) (x : JamesTree) (S : Set DyadicTree)
    (hS : DyadicTree.IsSegment S) :
    segmentSum (c • x) S hS = c * segmentSum x S hS :=
  (segmentSumCLM S hS).map_smul c x
theorem segmentSum_neg (x : JamesTree) (S : Set DyadicTree) (hS : DyadicTree.IsSegment S) :
    segmentSum (-x) S hS = -segmentSum x S hS :=
  (segmentSumCLM S hS).map_neg x
@[simp] theorem segmentSum_zero (S : Set DyadicTree) (hS : DyadicTree.IsSegment S) :
    segmentSum 0 S hS = 0 := (segmentSumCLM S hS).map_zero

@[simp]
theorem segmentSum_empty (x : JamesTree) : segmentSum x ∅ DyadicTree.isSegment_empty = 0 :=
  induction_on x (isClosed_eq (segmentSumCLM _ _).continuous continuous_const) fun f ↦ by simp

@[simp]
theorem segmentSum_singleton (x : JamesTree) (u : DyadicTree) :
    segmentSum x {u} (DyadicTree.isSegment_singleton u) = x u :=
  induction_on x (isClosed_eq (segmentSumCLM _ _).continuous (coordCLM u).continuous)
    fun f ↦ by simp

theorem segmentSum_union_disjoint (x : JamesTree) {S₁ S₂ : Set DyadicTree}
    (hS₁ : DyadicTree.IsSegment S₁) (hS₂ : DyadicTree.IsSegment S₂)
    (hS₁₂ : DyadicTree.IsSegment (S₁ ∪ S₂)) (hdisj : Disjoint S₁ S₂) :
    segmentSum x (S₁ ∪ S₂) hS₁₂ = segmentSum x S₁ hS₁ + segmentSum x S₂ hS₂ :=
  induction_on x (isClosed_eq (segmentSumCLM _ _).continuous
    ((segmentSumCLM _ _).continuous.add (segmentSumCLM _ _).continuous))
    fun f ↦ by simp [finsuppSegmentSum_union_disjoint f hdisj]

private lemma isCompleteSubtree_levelBall (n : ℕ) :
    DyadicTree.IsCompleteSubtree (DyadicTree.levelBall n : Set DyadicTree) := by
  intro _ _ v hv w _ hwv
  rw [Finset.mem_coe, DyadicTree.mem_levelBall] at hv ⊢
  exact (DyadicTree.depth_le_of_le hwv).trans hv

private lemma continuous_finset_sum_coord (s : Finset DyadicTree) :
    Continuous (fun z : JamesTree ↦ ∑ u ∈ s, z u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert u s hu ih => simp_rw [Finset.sum_insert hu]; exact (coordCLM u).continuous.add ih

/-- Level-ball partial sums along a segment `S` converge to `segmentSum x S hS`. -/
theorem tendsto_segmentSum (x : JamesTree) (S : Set DyadicTree) (hS : DyadicTree.IsSegment S)
    [DecidablePred (· ∈ S)] :
    Tendsto (fun n : ℕ ↦ ∑ u ∈ (DyadicTree.levelBall n).filter (· ∈ S), x u)
      atTop (𝓝 (segmentSum x S hS)) := by
  let Sn : ℕ → Set DyadicTree := fun n ↦ S ∩ (DyadicTree.levelBall n : Set DyadicTree)
  have hSn : ∀ n, DyadicTree.IsSegment (Sn n) := fun n ↦
    DyadicTree.isSegment_inter_of_isCompleteSubtree hS (isCompleteSubtree_levelBall n)
  have hpart_eq : ∀ (n : ℕ) (y : JamesTree),
      ∑ u ∈ (DyadicTree.levelBall n).filter (· ∈ S), y u = segmentSum y (Sn n) (hSn n) := by
    intro n y
    refine induction_on y
      (isClosed_eq (continuous_finset_sum_coord _) (segmentSumCLM _ _).continuous) fun f ↦ ?_
    classical
    simp only [segmentSumCLM_apply, segmentSum_ofFinsupp, finsuppSegmentSum_def f (Sn n),
      ofFinsupp_apply]
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ fun u _ _ ↦ rfl
    · intro u hu hnot
      rw [Finset.mem_filter] at hu
      by_cases hsupp : u ∈ f.support
      · exact False.elim (hnot (Finset.mem_filter.mpr ⟨hsupp, hu.2, hu.1⟩))
      · exact Finsupp.notMem_support_iff.mp hsupp
    · intro u hu hnot
      rw [Finset.mem_filter] at hu
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨hu.2.2, hu.2.1⟩))
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.mem_closure_range_iff.mp (denseRange_ofFinsupp x) (ε / 3) (by linarith) with
    ⟨f, hf⟩
  rw [dist_eq_norm] at hf
  refine ⟨f.support.sup DyadicTree.depth, fun n hn ↦ ?_⟩
  have hfinsupp_eq : ∑ u ∈ (DyadicTree.levelBall n).filter (· ∈ S), (ofFinsupp f) u =
      segmentSum (ofFinsupp f) S hS := by
    rw [segmentSum_ofFinsupp, finsuppSegmentSum_def f S]
    simp_rw [ofFinsupp_apply]
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ fun u _ _ ↦ rfl
    · intro u hu hnot
      rw [Finset.mem_filter] at hu
      by_cases hsupp : u ∈ f.support
      · exact False.elim (hnot (Finset.mem_filter.mpr ⟨hsupp, hu.2⟩))
      · exact Finsupp.notMem_support_iff.mp hsupp
    · intro u hu hnot
      rw [Finset.mem_filter] at hu
      exact False.elim (hnot (Finset.mem_filter.mpr
        ⟨DyadicTree.mem_levelBall.mpr ((Finset.le_sup (f := DyadicTree.depth) hu.1).trans hn),
          hu.2⟩))
  have h1 : |(∑ u ∈ (DyadicTree.levelBall n).filter (· ∈ S), x u) -
      ∑ u ∈ (DyadicTree.levelBall n).filter (· ∈ S), (ofFinsupp f) u| ≤ ε / 3 := by
    have hdiff : (∑ u ∈ (DyadicTree.levelBall n).filter (· ∈ S), x u) -
        ∑ u ∈ (DyadicTree.levelBall n).filter (· ∈ S), (ofFinsupp f) u =
        segmentSum (x - ofFinsupp f) (Sn n) (hSn n) := by
      rw [← Finset.sum_sub_distrib, ← hpart_eq n (x - ofFinsupp f)]
      exact Finset.sum_congr rfl fun u _ ↦ (sub_apply x (ofFinsupp f) u).symm
    exact hdiff ▸ (abs_segmentSum_le_norm (x - ofFinsupp f) (Sn n) (hSn n)).trans hf.le
  have h2 : |segmentSum (ofFinsupp f) S hS - segmentSum x S hS| ≤ ε / 3 := by
    rw [← segmentSum_sub]
    exact (abs_segmentSum_le_norm (ofFinsupp f - x) S hS).trans (by rw [norm_sub_rev]; exact hf.le)
  rw [Real.dist_eq]
  calc |(∑ u ∈ (DyadicTree.levelBall n).filter (· ∈ S), x u) - segmentSum x S hS|
      = |((∑ u ∈ (DyadicTree.levelBall n).filter (· ∈ S), x u) -
            ∑ u ∈ (DyadicTree.levelBall n).filter (· ∈ S), (ofFinsupp f) u) +
          (segmentSum (ofFinsupp f) S hS - segmentSum x S hS)| := by
        rw [hfinsupp_eq, sub_add_sub_cancel]
    _ ≤ |(∑ u ∈ (DyadicTree.levelBall n).filter (· ∈ S), x u) -
            ∑ u ∈ (DyadicTree.levelBall n).filter (· ∈ S), (ofFinsupp f) u| +
          |segmentSum (ofFinsupp f) S hS - segmentSum x S hS| := abs_add_le _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add h1 h2
    _ < ε := by linarith

theorem segmentSum_nonneg {x : JamesTree} (hx : 0 ≤ x) (S : Set DyadicTree)
    (hS : DyadicTree.IsSegment S) : 0 ≤ segmentSum x S hS := by
  classical
  exact ge_of_tendsto (tendsto_segmentSum x S hS)
    (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun u _ ↦ by simpa using hx u)

theorem segmentSum_mono {x y : JamesTree} (hxy : x ≤ y) (S : Set DyadicTree)
    (hS : DyadicTree.IsSegment S) : segmentSum x S hS ≤ segmentSum y S hS := by
  have hnonneg : 0 ≤ y - x := by rw [nonneg_def]; intro u; simp [sub_nonneg.mpr (hxy u)]
  have h := segmentSum_nonneg hnonneg S hS
  rw [segmentSum_sub] at h
  linarith

/-- The partition norm `√(∑' S : P.segments, (segmentSum x S.1) ^ 2)` of `x : JamesTree` with
respect to a tree partition `P : TreePartition`. -/
def partitionNorm (x : JamesTree) (P : TreePartition) : ℝ :=
  √(∑' S : P.segments, (segmentSum x S.val (P.isSegment_mem S.val S.property)) ^ 2)

theorem partitionNorm_def (x : JamesTree) (P : TreePartition) :
    partitionNorm x P =
        √(∑' S : P.segments, (segmentSum x S.val (P.isSegment_mem S.val S.property)) ^ 2) := by
  rfl

private lemma finset_sum_sq_segmentSum_le (x : JamesTree) (P : TreePartition)
    (F : Finset P.segments) :
    ∑ S ∈ F, (segmentSum x S.val (P.isSegment_mem S.val S.property)) ^ 2 ≤ ‖x‖ ^ 2 := by
  have hcont : Continuous (fun y : JamesTree ↦
      ∑ S ∈ F, (segmentSum y S.val (P.isSegment_mem S.val S.property)) ^ 2) := by
    simp_rw [← segmentSumCLM_apply]
    fun_prop
  refine induction_on x (isClosed_le hcont (continuous_norm.pow 2)) fun f ↦ ?_
  change ∑ S ∈ F, (segmentSum (ofFinsupp f) S.val (P.isSegment_mem S.val S.property)) ^ 2 ≤
      ‖ofFinsupp f‖ ^ 2
  rw [norm_ofFinsupp, Real.sq_sqrt (finsuppNormSq_nonneg f)]
  simp_rw [segmentSum_ofFinsupp]
  exact (Summable.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
    (summable_sq_finsuppSegmentSum f P)).trans (finsuppPartitionNormSq_le_finsuppNormSq f P)

/-- For any `x : JamesTree` and `P : TreePartition`, the squared segment sums are summable. -/
theorem summable_sq_segmentSum (x : JamesTree) (P : TreePartition) :
    Summable (fun S : P.segments ↦ (segmentSum x S.val (P.isSegment_mem S.val S.property)) ^ 2) :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (finset_sum_sq_segmentSum_le x P)

theorem partitionNorm_sq (x : JamesTree) (P : TreePartition) :
    (partitionNorm x P) ^ 2 =
      ∑' S : P.segments, (segmentSum x S.val (P.isSegment_mem S.val S.property)) ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)

theorem partitionNorm_nonneg (x : JamesTree) (P : TreePartition) : 0 ≤ partitionNorm x P :=
  Real.sqrt_nonneg _

theorem partitionNorm_le_norm (x : JamesTree) (P : TreePartition) : partitionNorm x P ≤ ‖x‖ := by
  rw [partitionNorm, Real.sqrt_le_iff]
  exact ⟨norm_nonneg x, Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _)
    (finset_sum_sq_segmentSum_le x P)⟩

theorem partitionNorm_ofFinsupp (f : DyadicTree →₀ ℝ) (P : TreePartition) :
    partitionNorm (ofFinsupp f) P = √(finsuppPartitionNormSq f P) := by
  rw [partitionNorm, finsuppPartitionNormSq]
  congr 1
  exact tsum_congr fun S ↦ by rw [segmentSum_ofFinsupp]

theorem partitionNorm_add_le (x y : JamesTree) (P : TreePartition) :
    partitionNorm (x + y) P ≤ partitionNorm x P + partitionNorm y P := by
  have hfin : ∀ F : Finset P.segments,
      ∑ S ∈ F, (segmentSum (x + y) S.val (P.isSegment_mem S.val S.property)) ^ 2 ≤
        (partitionNorm x P + partitionNorm y P) ^ 2 := by
    intro F
    have h1 : √(∑ S ∈ F, (segmentSum (x + y) S.val (P.isSegment_mem S.val S.property)) ^ 2) ≤
        partitionNorm x P + partitionNorm y P := by
      simp_rw [segmentSum_add]
      exact (sqrt_sum_sq_add_le F
        (fun S ↦ segmentSum x S.val (P.isSegment_mem S.val S.property))
        (fun S ↦ segmentSum y S.val (P.isSegment_mem S.val S.property))).trans
        (add_le_add
          (Real.sqrt_le_sqrt (Summable.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
            (summable_sq_segmentSum x P)))
          (Real.sqrt_le_sqrt (Summable.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
            (summable_sq_segmentSum y P))))
    calc ∑ S ∈ F, (segmentSum (x + y) S.val (P.isSegment_mem S.val S.property)) ^ 2
        = (√(∑ S ∈ F, (segmentSum (x + y) S.val (P.isSegment_mem S.val S.property)) ^ 2)) ^ 2 :=
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
      _ ≤ (partitionNorm x P + partitionNorm y P) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [partitionNorm, Real.sqrt_le_iff]
  exact ⟨add_nonneg (partitionNorm_nonneg x P) (partitionNorm_nonneg y P),
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin⟩

theorem partitionNorm_neg (x : JamesTree) (P : TreePartition) :
    partitionNorm (-x) P = partitionNorm x P := by
  simp [partitionNorm, segmentSum_neg]

theorem abs_partitionNorm_sub_le (x y : JamesTree) (P : TreePartition) :
    |partitionNorm x P - partitionNorm y P| ≤ partitionNorm (x - y) P := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h := partitionNorm_add_le (x - y) y P; rw [sub_add_cancel] at h; linarith
  · have h := partitionNorm_add_le (y - x) x P
    rw [sub_add_cancel, ← neg_sub x y, partitionNorm_neg] at h; linarith

theorem abs_partitionNorm_sub_le_norm (x y : JamesTree) (P : TreePartition) :
    |partitionNorm x P - partitionNorm y P| ≤ ‖x - y‖ :=
  (abs_partitionNorm_sub_le x y P).trans (partitionNorm_le_norm (x - y) P)

/-- Continuity of `P ↦ partitionNorm x P` on the compact space `TreePartition`. -/
theorem continuous_partitionNorm (x : JamesTree) :
    Continuous (fun P : TreePartition ↦ partitionNorm x P) := by
  classical
  have hex : ∀ n : ℕ, ∃ f : DyadicTree →₀ ℝ, ‖x - ofFinsupp f‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    rcases Metric.mem_closure_range_iff.mp (denseRange_ofFinsupp x)
      (1 / ((n : ℝ) + 1)) (by positivity) with ⟨f, hf⟩
    rw [dist_eq_norm] at hf
    exact ⟨f, hf⟩
  choose f hf using hex
  have hunif :
      TendstoUniformly (fun (n : ℕ) (P : TreePartition) ↦ partitionNorm (ofFinsupp (f n)) P)
        (fun P ↦ partitionNorm x P) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    rw [eventually_atTop]
    refine ⟨N, fun n hn P ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := add_le_add_left (Nat.cast_le.mpr hn) 1
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hle
    have hsub := abs_partitionNorm_sub_le_norm (ofFinsupp (f n)) x P
    rw [norm_sub_rev] at hsub
    exact hsub.trans_lt ((hf n).trans (h1.trans_lt hN))
  refine hunif.continuous (Frequently.of_forall fun n ↦ ?_)
  simp_rw [partitionNorm_ofFinsupp]
  exact (continuous_finsuppPartitionNormSq (f n)).sqrt

theorem bddAbove_range_partitionNorm (x : JamesTree) :
    BddAbove (Set.range fun P : TreePartition ↦ partitionNorm x P) :=
  ⟨‖x‖, fun _ ⟨P, hP⟩ ↦ hP ▸ partitionNorm_le_norm x P⟩

/-- The norm of any `x : JamesTree` is the supremum of `partitionNorm x P` over all tree
partitions `P : TreePartition`. -/
theorem norm_eq_iSup_partitionNorm (x : JamesTree) :
    ‖x‖ = ⨆ P : TreePartition, partitionNorm x P := by
  refine le_antisymm ?_ (ciSup_le (partitionNorm_le_norm x))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases Metric.mem_closure_range_iff.mp (denseRange_ofFinsupp x) (ε / 2) (by linarith) with
    ⟨f, hf⟩
  rw [dist_eq_norm] at hf
  obtain ⟨P₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_finsuppPartitionNormSq f).continuousOn
  have hmax_sq : finsuppNormSq f = finsuppPartitionNormSq f P₀ :=
    le_antisymm (ciSup_le fun P ↦ hmax (Set.mem_univ P))
      (finsuppPartitionNormSq_le_finsuppNormSq f P₀)
  have h1 : ‖ofFinsupp f‖ ≤ partitionNorm x P₀ + ‖x - ofFinsupp f‖ := by
    have hsub := (abs_sub_le_iff.mp (abs_partitionNorm_sub_le_norm (ofFinsupp f) x P₀)).1
    rw [partitionNorm_ofFinsupp, ← hmax_sq, ← norm_ofFinsupp, norm_sub_rev] at hsub
    linarith
  calc ‖x‖ = ‖(x - ofFinsupp f) + ofFinsupp f‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - ofFinsupp f‖ + ‖ofFinsupp f‖ := norm_add_le _ _
    _ ≤ ‖x - ofFinsupp f‖ + (partitionNorm x P₀ + ‖x - ofFinsupp f‖) :=
        add_le_add_right h1 ‖x - ofFinsupp f‖
    _ ≤ (⨆ P : TreePartition, partitionNorm x P) + ε := by
        have hsup : partitionNorm x P₀ ≤ ⨆ P : TreePartition, partitionNorm x P :=
          le_ciSup (bddAbove_range_partitionNorm x) P₀
        linarith

/-- Every element `x : JamesTree` attains its norm on at least one tree partition
`P : TreePartition`. -/
theorem exists_normingPartition (x : JamesTree) :
    ∃ P : TreePartition, partitionNorm x P = ‖x‖ := by
  obtain ⟨P, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_partitionNorm x).continuousOn
  refine ⟨P, le_antisymm (partitionNorm_le_norm x P) ?_⟩
  rw [norm_eq_iSup_partitionNorm]
  exact ciSup_le fun Q ↦ hmax (Set.mem_univ Q)

/-! ### 4. Complete Subtree Restrictions, Wedge Restrictions, and $\ell^2$ Norm -/

/-- Continuous linear restriction operator on `PreJamesTree` onto a complete subtree `K`. -/
def preRestrictSubtree (K : Set DyadicTree)
    (hK : DyadicTree.IsCompleteSubtree K) : PreJamesTree →L[ℝ] PreJamesTree :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨@Finsupp.filter DyadicTree ℝ _ (· ∈ K)
        (fun u ↦ Classical.propDecidable (u ∈ K)) x.toFinsupp⟩
      map_add' := fun x y ↦ by
        classical
        ext u
        change (x.toFinsupp + y.toFinsupp).filter (· ∈ K) u =
          x.toFinsupp.filter (· ∈ K) u + y.toFinsupp.filter (· ∈ K) u
        simp only [Finsupp.filter_apply, FunLike.coe_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        classical
        ext u
        change (c • x.toFinsupp).filter (· ∈ K) u = c * x.toFinsupp.filter (· ∈ K) u
        simp only [Finsupp.filter_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring }
    1
    fun x ↦ by
      classical
      rw [one_mul, PreJamesTree.norm_def, PreJamesTree.norm_def]
      exact Real.sqrt_le_sqrt (finsuppNormSq_filter_le x.toFinsupp hK)

/-- Contractive linear projection `JamesTree →L[ℝ] JamesTree` restricting coordinates to a
complete subtree `K`. -/
def restrictSubtree (K : Set DyadicTree) (hK : DyadicTree.IsCompleteSubtree K) :
    JamesTree →L[ℝ] JamesTree :=
  toComplEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((preRestrictSubtree K hK).completion.comp
      toComplEquiv.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma restrictSubtree_ofFinsupp (K : Set DyadicTree) (hK : DyadicTree.IsCompleteSubtree K)
    (f : DyadicTree →₀ ℝ) [DecidablePred (· ∈ K)] :
    restrictSubtree K hK (ofFinsupp f) = ofFinsupp (f.filter (· ∈ K)) := by
  classical
  apply toCompl_injective
  rw [ofFinsupp_def, ofFinsupp_def]
  change (preRestrictSubtree K hK).completion
      ((⟨f⟩ : PreJamesTree) : UniformSpace.Completion PreJamesTree) =
    ((⟨f.filter (· ∈ K)⟩ : PreJamesTree) : UniformSpace.Completion PreJamesTree)
  rw [ContinuousLinearMap.completion_apply_coe]
  congr 2
  ext u
  change (@Finsupp.filter DyadicTree ℝ _ (· ∈ K)
      (fun u ↦ Classical.propDecidable (u ∈ K)) f) u = (f.filter (· ∈ K)) u
  rw [Finsupp.filter_apply, Finsupp.filter_apply]
  split_ifs <;> rfl

@[simp]
theorem restrictSubtree_apply (K : Set DyadicTree) (hK : DyadicTree.IsCompleteSubtree K)
    (x : JamesTree) (u : DyadicTree) [Decidable (u ∈ K)] :
    restrictSubtree K hK x u = if u ∈ K then x u else 0 := by
  classical
  have hcont : Continuous (fun y : JamesTree ↦ if u ∈ K then y u else 0) := by
    by_cases hu : u ∈ K
    · simp only [ite_eq_left hu]; exact (coordCLM u).continuous
    · simp only [ite_eq_right hu]; exact continuous_const
  refine induction_on x (isClosed_eq ((coordCLM u).comp (restrictSubtree K hK)).continuous hcont)
    fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, restrictSubtree_ofFinsupp K hK f, coordCLM_apply,
    ofFinsupp_apply, ofFinsupp_apply, Finsupp.filter_apply]
  split_ifs <;> rfl

theorem restrictSubtree_apply_of_mem {K : Set DyadicTree} (hK : DyadicTree.IsCompleteSubtree K)
    (x : JamesTree) {u : DyadicTree} (hu : u ∈ K) :
    restrictSubtree K hK x u = x u := by
  classical
  rw [restrictSubtree_apply, ite_eq_left hu]

theorem restrictSubtree_apply_of_notMem {K : Set DyadicTree} (hK : DyadicTree.IsCompleteSubtree K)
    (x : JamesTree) {u : DyadicTree} (hu : u ∉ K) :
    restrictSubtree K hK x u = 0 := by
  classical
  rw [restrictSubtree_apply, ite_eq_right hu]

theorem norm_restrictSubtree_le (K : Set DyadicTree) (hK : DyadicTree.IsCompleteSubtree K)
    (x : JamesTree) : ‖restrictSubtree K hK x‖ ≤ ‖x‖ := by
  classical
  refine induction_on x
    (isClosed_le (restrictSubtree K hK).continuous.norm continuous_norm) fun f ↦ ?_
  rw [restrictSubtree_ofFinsupp K hK f, norm_ofFinsupp, norm_ofFinsupp]
  exact Real.sqrt_le_sqrt (finsuppNormSq_filter_le f hK)

theorem restrictSubtree_of_support_subset {K : Set DyadicTree}
    (hK : DyadicTree.IsCompleteSubtree K) {x : JamesTree} (hx : Function.support x ⊆ K) :
    restrictSubtree K hK x = x := by
  ext u
  by_cases hu : u ∈ K
  · exact restrictSubtree_apply_of_mem hK x hu
  · have hxu : x u = 0 := by by_contra hne; exact hu (hx hne)
    rw [restrictSubtree_apply_of_notMem hK x hu, hxu]

theorem segmentSum_restrictSubtree (K : Set DyadicTree) (hK : DyadicTree.IsCompleteSubtree K)
    (x : JamesTree) (S : Set DyadicTree) (hS : DyadicTree.IsSegment S) :
    segmentSum (restrictSubtree K hK x) S hS =
      segmentSum x (S ∩ K) (DyadicTree.isSegment_inter_of_isCompleteSubtree hS hK) := by
  classical
  refine induction_on x
    (isClosed_eq ((segmentSumCLM S hS).comp (restrictSubtree K hK)).continuous
      (segmentSumCLM _ _).continuous) fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, restrictSubtree_ofFinsupp K hK f, segmentSumCLM_apply,
    segmentSumCLM_apply, segmentSum_ofFinsupp, segmentSum_ofFinsupp, finsuppSegmentSum_filter]

theorem partitionNorm_restrictSubtree (K : Set DyadicTree) (hK : DyadicTree.IsCompleteSubtree K)
    (x : JamesTree) (P : TreePartition) :
    partitionNorm (restrictSubtree K hK x) P = partitionNorm x (P.restrict K hK) := by
  classical
  rw [partitionNorm, partitionNorm]
  congr 1
  let f : P.segments → ℝ := fun S ↦
    (segmentSum x (S.val ∩ K)
      (DyadicTree.isSegment_inter_of_isCompleteSubtree (P.isSegment_mem S.val S.property) hK)) ^ 2
  let g : (P.restrict K hK).segments → ℝ := fun T ↦
    (segmentSum x T.val ((P.restrict K hK).isSegment_mem T.val T.property)) ^ 2
  have hseg : ∀ S : P.segments,
      (segmentSum (restrictSubtree K hK x) S.val (P.isSegment_mem S.val S.property)) ^ 2 = f S :=
    fun S ↦ by rw [segmentSum_restrictSubtree]
  simp_rw [hseg]
  let s : Set P.segments := {S : P.segments | (S.val ∩ K).Nonempty}
  let e : s ≃ (P.restrict K hK).segments :=
    { toFun := fun S ↦ ⟨S.val.val ∩ K, ⟨S.val.val, S.val.property, rfl, S.property⟩⟩
      invFun := fun T ↦
        ⟨⟨Classical.choose T.property, (Classical.choose_spec T.property).1⟩, by
          change (Classical.choose T.property ∩ K).Nonempty
          rw [← (Classical.choose_spec T.property).2.1]
          exact (Classical.choose_spec T.property).2.2⟩
      left_inv := fun S ↦ by
        have hT : S.val.val ∩ K ∈ (P.restrict K hK).segments :=
            ⟨S.val.val, S.val.property, rfl, S.property⟩
        have hspec := Classical.choose_spec hT
        rcases S.property with ⟨u, huS, huK⟩
        have hu_inter : u ∈ Classical.choose hT ∩ K := hspec.2.1 ▸ ⟨huS, huK⟩
        exact Subtype.ext (Subtype.ext (P.pairwiseDisjoint.eq hspec.1 S.val.property
          (Set.not_disjoint_iff.mpr ⟨u, hu_inter.1, huS⟩)))
      right_inv := fun T ↦ Subtype.ext (Classical.choose_spec T.property).2.1.symm }
  have hsum_s : Summable (f ∘ (↑) : s → ℝ) :=
    (e.summable_iff).mpr (summable_sq_segmentSum x (P.restrict K hK))
  have hcompl_zero : ∀ S : ↑sᶜ, f S.val = 0 := fun ⟨S, hS⟩ ↦ by
    have hempty : S.val ∩ K = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    simp only [f, hempty, segmentSum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
  have htsum_s : ∑' S : s, f S.val = ∑' T : (P.restrict K hK).segments, g T := by
    simpa [f, g, e] using e.tsum_eq g
  have hsum_compl : Summable (f ∘ (↑) : ↑sᶜ → ℝ) := by
    rw [show (f ∘ (↑) : ↑sᶜ → ℝ) = 0 from funext hcompl_zero]
    exact summable_zero
  rw [← hsum_s.tsum_add_tsum_compl hsum_compl, htsum_s]
  simp [g, hcompl_zero]

/-- If `x : JamesTree` is supported in a complete subtree `K`, then `x` attains its norm on a
tree partition whose segments are all subsets of `K`. -/
theorem exists_normingPartition_subset (K : Set DyadicTree) (hK : DyadicTree.IsCompleteSubtree K)
    (x : JamesTree) (hx : Function.support x ⊆ K) :
    ∃ P : TreePartition, (∀ S ∈ P.segments, S ⊆ K) ∧ partitionNorm x P = ‖x‖ := by
  obtain ⟨P₀, hP₀⟩ := exists_normingPartition x
  refine ⟨P₀.restrict K hK, fun T hT ↦ ?_, ?_⟩
  · rcases TreePartition.mem_restrict.mp hT with ⟨S, _, rfl, _⟩
    exact Set.inter_subset_right
  · rw [← partitionNorm_restrictSubtree K hK x P₀, restrictSubtree_of_support_subset hK hx, hP₀]

/-- Continuous linear restriction of `JamesTree` onto the upward wedge `DyadicTree.wedge a`. -/
def wedgeRestrict (a : DyadicTree) : JamesTree →L[ℝ] JamesTree :=
  restrictSubtree (DyadicTree.wedge a) (DyadicTree.isCompleteSubtree_wedge a)

theorem wedgeRestrict_def (a : DyadicTree) :
    wedgeRestrict a =
      restrictSubtree (DyadicTree.wedge a) (DyadicTree.isCompleteSubtree_wedge a) := by
  rfl

@[simp] theorem wedgeRestrict_apply (a : DyadicTree) (x : JamesTree) (u : DyadicTree)
    [Decidable (a ≤ u)] : wedgeRestrict a x u = if a ≤ u then x u else 0 := by
  by_cases hu : a ≤ u
  · rw [wedgeRestrict,
      restrictSubtree_apply_of_mem (DyadicTree.isCompleteSubtree_wedge a) x hu, ite_eq_left hu]
  · rw [wedgeRestrict,
      restrictSubtree_apply_of_notMem (DyadicTree.isCompleteSubtree_wedge a) x hu, ite_eq_right hu]

theorem norm_wedgeRestrict_le (a : DyadicTree) (x : JamesTree) : ‖wedgeRestrict a x‖ ≤ ‖x‖ :=
  norm_restrictSubtree_le (DyadicTree.wedge a) (DyadicTree.isCompleteSubtree_wedge a) x

/-- The $\ell^2$ norm `√(∑' u : DyadicTree, (x u) ^ 2)` of an element `x : JamesTree`. -/
def l2Norm (x : JamesTree) : ℝ := √(∑' u : DyadicTree, (x u) ^ 2)

theorem l2Norm_def (x : JamesTree) : l2Norm x = √(∑' u : DyadicTree, (x u) ^ 2) := by rfl

/-- For every `x : JamesTree`, the squared coordinates `(x u) ^ 2` are summable over
`DyadicTree`. -/
theorem summable_sq_coord (x : JamesTree) : Summable (fun u : DyadicTree ↦ (x u) ^ 2) := by
  have h := summable_sq_segmentSum x TreePartition.singletons
  have h' : Summable (fun u : DyadicTree ↦ (segmentSum x (singletonsEquiv u).val
      (TreePartition.singletons.isSegment_mem _ (singletonsEquiv u).property)) ^ 2) :=
    (singletonsEquiv.summable_iff (f := fun S : TreePartition.singletons.segments ↦
      (segmentSum x S.val (TreePartition.singletons.isSegment_mem S.val S.property)) ^ 2)).mpr h
  exact h'.congr fun u ↦ by simp [singletonsEquiv]

theorem l2Norm_sq (x : JamesTree) : (l2Norm x) ^ 2 = ∑' u : DyadicTree, (x u) ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)
theorem l2Norm_nonneg (x : JamesTree) : 0 ≤ l2Norm x := Real.sqrt_nonneg _
@[simp] theorem partitionNorm_singletons (x : JamesTree) :
    partitionNorm x TreePartition.singletons = l2Norm x := by
  rw [partitionNorm, l2Norm, ← singletonsEquiv.tsum_eq]
  exact congrArg Real.sqrt (tsum_congr fun u ↦ by simp [singletonsEquiv])

/-- The $\ell^2$ norm on `JamesTree` is bounded above by the James tree norm. -/
theorem l2Norm_le_norm (x : JamesTree) : l2Norm x ≤ ‖x‖ :=
  partitionNorm_singletons x ▸ partitionNorm_le_norm x TreePartition.singletons

end JamesTree

end PaperLib

end
