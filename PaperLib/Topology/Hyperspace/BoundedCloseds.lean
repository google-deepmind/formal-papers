module

public import PaperLib.Topology.Compactness.SequentialContinuity
public import PaperLib.Topology.FixedPoint.Nadler
public import PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.Basic

/-!
# Extensions, Countably Compact Intersections, and Discrete Witnesses on `NonemptyBoundedCloseds`

Extending the canonical Hausdorff metric space `TopologicalSpace.NonemptyBoundedCloseds`
($\mathcal{B}(\alpha)$) from `PaperLib.Topology.FixedPoint.Nadler` (via `Metric.ClosedBoundeds`)
and the canonical `{0, 1}`-discrete metric space `PaperLib.Metric.DiscreteZeroOne` from
`PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.Basic`, this module supplies:

- The bundled ambient top element `NonemptyBoundedCloseds.univBounded` under
  `[BoundedSpace α] [Nonempty α]`, the bundled closure constructor
  `NonemptyBoundedCloseds.closure`, and order embeddings
  `NonemptyBoundedCloseds.toNonemptyClosedsOrderEmbedding` and
  `NonemptyBoundedCloseds.ofNonemptyCompactsOrderEmbedding`.
- Point-to-set Hausdorff Lipschitz bounds (`lipschitz_infDist_const`, `lipschitz_infDist`).
- Countably compact metric closed-intersection lemmas
  (`Metric.isCompact_iInter_of_antitone_isClosed`, `Metric.nonempty_iInter_of_antitone_isClosed`).
- Boundedness and discrete-separation extensions for `PaperLib.Metric.DiscreteZeroOne`, together
  with concrete witnesses on `ℕ` separating $\mathcal{K}(\mathbb{N})$ from
  $\mathcal{B}(\mathbb{N})$ and demonstrating the sharpness of compactness in antitone Hausdorff
  convergence.

## Main declarations

- `TopologicalSpace.NonemptyBoundedCloseds.univBounded`,
  `TopologicalSpace.NonemptyBoundedCloseds.closure`,
  `TopologicalSpace.NonemptyBoundedCloseds.toNonemptyCloseds`,
  `TopologicalSpace.NonemptyBoundedCloseds.toNonemptyClosedsOrderEmbedding`,
  `TopologicalSpace.NonemptyBoundedCloseds.ofNonemptyCompactsOrderEmbedding`: bounded-space
  ambient element, closure constructor, and order-embedding maps into
  `TopologicalSpace.NonemptyCloseds α` and from `TopologicalSpace.NonemptyCompacts α`.
- `TopologicalSpace.NonemptyBoundedCloseds.lipschitz_infDist_const`,
  `TopologicalSpace.NonemptyBoundedCloseds.lipschitz_infDist`: $1$- and $2$-Lipschitz bounds for
  point-to-set infimum distance `Metric.infDist`.
- `Metric.isCompact_iInter_of_antitone_isClosed`, `Metric.nonempty_iInter_of_antitone_isClosed`:
  compactness and nonemptiness of decreasing closed intersections in countably compact metric
  spaces.
- `PaperLib.Metric.DiscreteZeroOne.boundedSpace`,
  `PaperLib.Metric.DiscreteZeroOne.dist_ofVal_eq_ite`,
  `TopologicalSpace.NonemptyBoundedCloseds.exists_mem_notMem_range_ofNonemptyCompacts_nat`,
  `TopologicalSpace.NonemptyBoundedCloseds.exists_antitone_iInter_eq_empty_not_tendsto_nat`:
  extensions on `PaperLib.Metric.DiscreteZeroOne` and separation / non-convergence witnesses on
  `ℕ`.

## References

* Bogdan-Alexandru Luchian, *Applications of the Tarski-Kantorovitch Fixed-Point Principle to
  the study of Infinite Iterated Function Systems*, arXiv:2110.04650 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Bornology ENNReal Filter Function Metric Set Topology

namespace TopologicalSpace

namespace NonemptyBoundedCloseds

/-! ### Part 1: Ambient Element, Closure Constructor, and Hyperspace Embeddings -/

section Extensions

variable {α : Type*} [MetricSpace α]

/-- The ambient set `Set.univ` as an element of `NonemptyBoundedCloseds α` when `α` is bounded
and nonempty. -/
@[expose] def univBounded [BoundedSpace α] [Nonempty α] : NonemptyBoundedCloseds α :=
  ⟨univ, ⟨univ_nonempty, isClosed_univ, BoundedSpace.bounded_univ⟩⟩

/-- Definitional unfolding of `NonemptyBoundedCloseds.univBounded`. -/
lemma univBounded_def [BoundedSpace α] [Nonempty α] :
    (univBounded : NonemptyBoundedCloseds α) =
      ⟨univ, ⟨univ_nonempty, isClosed_univ, BoundedSpace.bounded_univ⟩⟩ :=
  rfl

@[simp, norm_cast, grind =]
theorem coe_univBounded [BoundedSpace α] [Nonempty α] :
    ((univBounded : NonemptyBoundedCloseds α) : Set α) = univ :=
  rfl

/-- Coercing `univBounded` to `Closeds α` yields `⊤ : Closeds α`. -/
theorem toCloseds_univBounded [BoundedSpace α] [Nonempty α] :
    (univBounded : NonemptyBoundedCloseds α).toCloseds = ⊤ :=
  rfl

/-- Every element of `NonemptyBoundedCloseds α` is bounded above by `univBounded`. -/
theorem le_univBounded [BoundedSpace α] [Nonempty α] (s : NonemptyBoundedCloseds α) :
    s ≤ univBounded :=
  subset_univ _

/-- Bundled closure of a nonempty bounded subset `s ⊆ α` as an element of
`NonemptyBoundedCloseds α`. -/
@[expose] protected def closure (s : Set α) (hne : s.Nonempty) (hbdd : IsBounded s) :
    NonemptyBoundedCloseds α :=
  ⟨_root_.closure s, ⟨hne.closure, isClosed_closure, hbdd.closure⟩⟩

/-- Definitional unfolding of `NonemptyBoundedCloseds.closure`. -/
lemma closure_def (s : Set α) (hne : s.Nonempty) (hbdd : IsBounded s) :
    NonemptyBoundedCloseds.closure s hne hbdd =
      ⟨_root_.closure s, ⟨hne.closure, isClosed_closure, hbdd.closure⟩⟩ :=
  rfl

@[simp, norm_cast, grind =]
theorem coe_closure (s : Set α) (hne : s.Nonempty) (hbdd : IsBounded s) :
    (NonemptyBoundedCloseds.closure s hne hbdd : Set α) = _root_.closure s :=
  rfl

@[simp, grind =]
theorem mem_closure {s : Set α} {hne : s.Nonempty} {hbdd : IsBounded s} {x : α} :
    x ∈ NonemptyBoundedCloseds.closure s hne hbdd ↔ x ∈ _root_.closure s :=
  Iff.rfl

/-- Coercing `NonemptyBoundedCloseds.closure` to `Closeds α` yields `Closeds.closure s`. -/
theorem toCloseds_closure (s : Set α) (hne : s.Nonempty) (hbdd : IsBounded s) :
    (NonemptyBoundedCloseds.closure s hne hbdd).toCloseds = Closeds.closure s :=
  rfl

/-- Universal property of `NonemptyBoundedCloseds.closure`: `closure s ≤ t ↔ s ⊆ t`. -/
theorem closure_le {s : Set α} {hne : s.Nonempty} {hbdd : IsBounded s}
    {t : NonemptyBoundedCloseds α} :
    NonemptyBoundedCloseds.closure s hne hbdd ≤ t ↔ s ⊆ t :=
  t.isClosed.closure_subset_iff

/-- Canonical inclusion $\mathcal{B}(\alpha) \hookrightarrow \mathcal{F}(\alpha)$ forgetting
boundedness while retaining closedness and nonemptiness. -/
@[expose] def toNonemptyCloseds (s : NonemptyBoundedCloseds α) : NonemptyCloseds α :=
  ⟨s.toCloseds, s.nonempty⟩

/-- Definitional unfolding of `NonemptyBoundedCloseds.toNonemptyCloseds`. -/
lemma toNonemptyCloseds_def (s : NonemptyBoundedCloseds α) :
    s.toNonemptyCloseds = ⟨s.toCloseds, s.nonempty⟩ :=
  rfl

@[simp, grind =]
theorem coe_toNonemptyCloseds (s : NonemptyBoundedCloseds α) :
    (s.toNonemptyCloseds : Set α) = s :=
  rfl

@[simp, grind =]
theorem mem_toNonemptyCloseds {x : α} {s : NonemptyBoundedCloseds α} :
    x ∈ s.toNonemptyCloseds ↔ x ∈ s :=
  Iff.rfl

/-- Coercing `s.toNonemptyCloseds` to `Closeds α` agrees with `s.toCloseds`. -/
theorem toCloseds_toNonemptyCloseds (s : NonemptyBoundedCloseds α) :
    s.toNonemptyCloseds.toCloseds = s.toCloseds :=
  rfl

/-- Injectivity of `NonemptyBoundedCloseds.toNonemptyCloseds`. -/
theorem toNonemptyCloseds_injective : Injective (toNonemptyCloseds (α := α)) :=
  .of_comp (f := SetLike.coe) SetLike.coe_injective

/-- `NonemptyBoundedCloseds.toNonemptyCloseds` bundled as an order embedding. -/
@[expose] def toNonemptyClosedsOrderEmbedding :
    NonemptyBoundedCloseds α ↪o NonemptyCloseds α :=
  .ofMapLEIff toNonemptyCloseds fun _ _ ↦ .rfl

@[simp]
theorem coe_toNonemptyClosedsOrderEmbedding :
    ⇑(toNonemptyClosedsOrderEmbedding (α := α)) = toNonemptyCloseds :=
  rfl

/-- `NonemptyCompacts.toClosedBoundeds` bundled as an order embedding. -/
@[expose] def ofNonemptyCompactsOrderEmbedding :
    NonemptyCompacts α ↪o NonemptyBoundedCloseds α :=
  .ofMapLEIff NonemptyCompacts.toClosedBoundeds fun _ _ ↦ .rfl

@[simp]
theorem coe_ofNonemptyCompactsOrderEmbedding :
    ⇑(ofNonemptyCompactsOrderEmbedding (α := α)) = NonemptyCompacts.toClosedBoundeds :=
  rfl

end Extensions

/-! ### Part 2: Point-to-Set Hausdorff Lipschitz Bounds -/

section InfDistLipschitz

variable {α : Type*} [MetricSpace α]

/-- For a fixed point `x : α`, the point-to-set distance `s ↦ Metric.infDist x s` is $1$-Lipschitz
on `NonemptyBoundedCloseds α`. -/
theorem lipschitz_infDist_const (x : α) :
    LipschitzWith 1 fun s : NonemptyBoundedCloseds α ↦ infDist x s :=
  LipschitzWith.of_le_add fun s t ↦ by
    rw [dist_comm, ClosedBoundeds.dist_eq]
    exact infDist_le_infDist_add_hausdorffDist (ClosedBoundeds.hausdorffEDist_ne_top t s)

/-- The joint point-to-set distance `(x, s) ↦ Metric.infDist x s` is $2$-Lipschitz on
`α × NonemptyBoundedCloseds α`. -/
theorem lipschitz_infDist :
    LipschitzWith 2 fun p : α × NonemptyBoundedCloseds α ↦ infDist p.1 p.2 := by
  rw [← one_add_one_eq_two]
  exact LipschitzWith.uncurry
    (fun s : NonemptyBoundedCloseds α ↦ lipschitz_infDist_pt (s : Set α)) lipschitz_infDist_const

end InfDistLipschitz

end NonemptyBoundedCloseds

end TopologicalSpace

/-! ### Part 3: Countably Compact Metric Closed-Intersection Lemmas -/

namespace Metric

section CountablyCompactMetric

variable {α : Type*} [MetricSpace α] [CountablyCompactSpace α]

/-- In a countably compact metric space, every countably compact space is sequentially compact (via
`SequentialSpace` + `CountablyCompactSpace`) and hence compact, so the intersection of any sequence
of closed subsets is compact. -/
theorem isCompact_iInter_of_antitone_isClosed {C : ℕ → Set α} (hcl : ∀ n, IsClosed (C n)) :
    IsCompact (⋂ n, C n) := by
  have hseq : SeqCompactSpace α := inferInstance
  have hcomp_univ : IsCompact (univ : Set α) := isSeqCompact_univ.isCompact
  exact hcomp_univ.of_isClosed_subset (isClosed_iInter hcl) (subset_univ _)

/-- In a countably compact metric space, the intersection of any antitone sequence of nonempty
closed subsets is nonempty. -/
theorem nonempty_iInter_of_antitone_isClosed {C : ℕ → Set α} (hanti : Antitone C)
    (hcl : ∀ n, IsClosed (C n)) (hne : ∀ n, (C n).Nonempty) :
    (⋂ n, C n).Nonempty := by
  have hseq : SeqCompactSpace α := inferInstance
  have hcomp_univ : IsCompact (univ : Set α) := isSeqCompact_univ.isCompact
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n ↦ hanti (Nat.le_succ n)) hne
    (hcomp_univ.of_isClosed_subset (hcl 0) (subset_univ _)) hcl

end CountablyCompactMetric

end Metric

/-! ### Part 4: Boundedness Extensions on `PaperLib.Metric.DiscreteZeroOne` and Witnesses on `ℕ` -/

namespace PaperLib.Metric.DiscreteZeroOne

section Extensions

variable {α : Type*}

/-- Decidable equality on `PaperLib.Metric.DiscreteZeroOne α` inherited from `α`. -/
scoped instance instDecidableEq [DecidableEq α] : DecidableEq (DiscreteZeroOne α) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) ⟨fun h ↦ ext h, fun h ↦ congrArg val h⟩

/-- Nonemptiness of `PaperLib.Metric.DiscreteZeroOne α` inherited from `α`. -/
scoped instance instNonempty [h : Nonempty α] : Nonempty (DiscreteZeroOne α) :=
  h.map ofVal

/-- Infinitude of `PaperLib.Metric.DiscreteZeroOne α` inherited from `α`. -/
scoped instance instInfinite [Infinite α] : Infinite (DiscreteZeroOne α) :=
  Infinite.of_surjective DiscreteZeroOne.val fun a ↦ ⟨ofVal a, rfl⟩

/-- Explicit distance evaluation on `PaperLib.Metric.DiscreteZeroOne.ofVal` under
`[DecidableEq α]`. -/
@[simp]
theorem dist_ofVal_eq_ite [DecidableEq α] (a b : α) :
    dist (ofVal a) (ofVal b) = if a = b then (0 : ℝ) else 1 := by
  by_cases hab : a = b
  · subst hab; simp
  · have hne : ofVal a ≠ ofVal b := fun h ↦ hab (congrArg val h)
    simp [hab, dist_eq_one_of_ne hne]

/-- Every `{0, 1}`-discrete metric space `PaperLib.Metric.DiscreteZeroOne α` is bounded
(diameter `≤ 1`). -/
theorem boundedSpace (α : Type*) : BoundedSpace (DiscreteZeroOne α) := by
  refine boundedSpace_iff.mpr ⟨1, fun x y ↦ ?_⟩
  by_cases h : x = y
  · subst h; norm_num
  · rw [dist_eq_one_of_ne h]

/-- Scoped `BoundedSpace` instance for `PaperLib.Metric.DiscreteZeroOne α`. -/
scoped instance instBoundedSpace : BoundedSpace (DiscreteZeroOne α) :=
  boundedSpace α

end Extensions

end PaperLib.Metric.DiscreteZeroOne

namespace TopologicalSpace.NonemptyBoundedCloseds

section Witnesses

open PaperLib.Metric (DiscreteZeroOne)
open scoped PaperLib.Metric.DiscreteZeroOne

/-- **Separation witness (`B(ℕ) \ K(ℕ) ≠ ∅`)**: on `PaperLib.Metric.DiscreteZeroOne ℕ` (i.e., `ℕ`
equipped with the complete bounded discrete `{0, 1}` metric), `univBounded` belongs to
`NonemptyBoundedCloseds (PaperLib.Metric.DiscreteZeroOne ℕ)` yet lies outside the range of
`TopologicalSpace.NonemptyCompacts.toClosedBoundeds`. -/
theorem exists_mem_notMem_range_ofNonemptyCompacts_nat :
    CompleteSpace (DiscreteZeroOne ℕ) ∧ BoundedSpace (DiscreteZeroOne ℕ) ∧
      (univBounded : NonemptyBoundedCloseds (DiscreteZeroOne ℕ)) ∉
        range (NonemptyCompacts.toClosedBoundeds (X := DiscreteZeroOne ℕ)) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  rintro ⟨K, hK⟩
  have huniv : (K : Set (DiscreteZeroOne ℕ)) = univ := by
    simpa only [NonemptyCompacts.coe_toClosedBoundeds, coe_univBounded] using
      congrArg (SetLike.coe : NonemptyBoundedCloseds (DiscreteZeroOne ℕ) → Set _) hK
  have hfin : (univ : Set (DiscreteZeroOne ℕ)).Finite :=
    huniv ▸ K.isCompact.finite_of_discrete
  exact infinite_univ hfin

/-- **Sharpness witness for antitone compact Hausdorff convergence**: on
`PaperLib.Metric.DiscreteZeroOne ℕ` (`ℕ` equipped with the complete bounded discrete `{0, 1}`
metric), the antitone tail sequence `C n = {x | n ≤ x.val}` in
`NonemptyBoundedCloseds (PaperLib.Metric.DiscreteZeroOne ℕ)` satisfies `⋂ n, C n = ∅`,
`dist (C m) (C n) = 1` for all `m ≠ n`, and fails to converge to any element of
`NonemptyBoundedCloseds (PaperLib.Metric.DiscreteZeroOne ℕ)`. -/
theorem exists_antitone_iInter_eq_empty_not_tendsto_nat :
    CompleteSpace (DiscreteZeroOne ℕ) ∧ BoundedSpace (DiscreteZeroOne ℕ) ∧
      ∃ C : ℕ → NonemptyBoundedCloseds (DiscreteZeroOne ℕ),
        Antitone C ∧
        (⋂ n, (C n : Set (DiscreteZeroOne ℕ))) = ∅ ∧
        (∀ m n, m ≠ n → dist (C m) (C n) = 1) ∧
        ¬ ∃ L : NonemptyBoundedCloseds (DiscreteZeroOne ℕ), Tendsto C atTop (𝓝 L) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  let S : ℕ → Set (DiscreteZeroOne ℕ) := fun n ↦ {x | n ≤ x.val}
  have hS_self : ∀ n, DiscreteZeroOne.ofVal n ∈ S n := fun n ↦ by simp [S]
  have hS_ne : ∀ n, (S n).Nonempty := fun n ↦ ⟨DiscreteZeroOne.ofVal n, hS_self n⟩
  let C : ℕ → NonemptyBoundedCloseds (DiscreteZeroOne ℕ) := fun n ↦
    ⟨S n, ⟨hS_ne n, isClosed_discrete _, BoundedSpace.bounded_univ.subset (subset_univ _)⟩⟩
  have hC_coe : ∀ n, (C n : Set (DiscreteZeroOne ℕ)) = S n := fun _ ↦ rfl
  have hanti : Antitone C := fun m n hmn x hx ↦ hmn.trans (hx : n ≤ x.val)
  have hiInter : (⋂ n, (C n : Set (DiscreteZeroOne ℕ))) = ∅ := by
    ext x
    simp only [hC_coe, S, mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
      not_le]
    exact ⟨x.val + 1, Nat.lt_succ_self x.val⟩
  have hdist_lt : ∀ {m n : ℕ}, m < n → dist (C m) (C n) = 1 := by
    intro m n hmn
    rw [ClosedBoundeds.dist_eq, hC_coe, hC_coe]
    refine le_antisymm ?_ ?_
    · refine hausdorffDist_le_of_mem_dist zero_le_one
        (fun x _ ↦ ⟨DiscreteZeroOne.ofVal n, hS_self n, ?_⟩)
        (fun y _ ↦ ⟨DiscreteZeroOne.ofVal m, hS_self m, ?_⟩)
      · rw [DiscreteZeroOne.dist_eq]; split_ifs <;> norm_num
      · rw [DiscreteZeroOne.dist_eq]; split_ifs <;> norm_num
    · have hfin : hausdorffEDist (S m) (S n) ≠ ⊤ :=
        hausdorffEDist_ne_top_of_nonempty_of_bounded (hS_ne m) (hS_ne n)
          (BoundedSpace.bounded_univ.subset (subset_univ _))
          (BoundedSpace.bounded_univ.subset (subset_univ _))
      have hm_inf : (1 : ℝ) ≤ infDist (DiscreteZeroOne.ofVal m) (S n) := by
        rw [le_infDist (hS_ne n)]
        intro y hy
        have hmy : m ≠ y.val := Nat.ne_of_lt (lt_of_lt_of_le hmn hy)
        have hne : DiscreteZeroOne.ofVal m ≠ y :=
          fun h ↦ hmy (congrArg DiscreteZeroOne.val h)
        exact (DiscreteZeroOne.dist_eq_one_of_ne hne).ge
      exact hm_inf.trans (infDist_le_hausdorffDist_of_mem (hS_self m) hfin)
  have hdist : ∀ m n, m ≠ n → dist (C m) (C n) = 1 := by
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact hdist_lt hlt
    · exact absurd rfl hmn
    · rw [dist_comm]
      exact hdist_lt hgt
  refine ⟨C, hanti, hiInter, hdist, ?_⟩
  rintro ⟨L, hL⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq (1 / 2) (by norm_num)
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [hdist N (N + 1) (Nat.ne_of_lt (Nat.lt_succ_self N))] at hlt
  linarith

end Witnesses

end TopologicalSpace.NonemptyBoundedCloseds
