module

public import PaperLib.Dynamics.IteratedFunctionSystem.Infinite
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Topology.MetricSpace.PiNat
import PaperLib.Topology.FixedPoint.Ostrowski

/-!
# Asymmetric Hausdorff Distance, IIFS Orbits, and Canonical Symbolic Projections

This module extends `PaperLib.Dynamics.IteratedFunctionSystem.Infinite`,
`PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite`, and
`PaperLib.Topology.FixedPoint.Nadler` with three core components:
1. **Asymmetric Hausdorff distances, indexed unions, and decreasing closed-bounded intersections**:
   the asymmetric extended/real Hausdorff distances `Metric.asymmHausdorffEDist` and
   `Metric.asymmHausdorffDist` (with unconditional closure invariance `asymmHausdorffEDist_closure`
   and `asymmHausdorffDist_closure`, complementing Mathlib's `Metric.hausdorffDist_closure`),
   bounded-range indexed-union inequalities `Metric.asymmHausdorffDist_iUnion_le`,
   `Metric.hausdorffDist_iUnion_le`, `Metric.ClosedBoundeds.hausdorffDist_iUnion_le`,
   `Metric.ClosedBoundeds.dist_singleton_singleton`, and the two repaired decreasing-intersection
   Hausdorff convergence theorems `Metric.hausdorffDist_iInter_tendsto_zero_of_diam_tendsto_zero`
   and `Metric.hausdorffDist_iInter_tendsto_zero_of_compact`, together with sharpness
   counterexamples.
2. **Iterated IIFS operator and orbit operator**: the explicit length-$n$ word-union description
   `Dynamics.closedBoundedHutchinsonOp_iterate_eq_closure_iUnion_wordsOfLength` (with
   `Dynamics.wordMap_mem_iterate_closedBoundedHutchinsonOp`), the set- and point-orbit operators
   `Dynamics.ifsOrbit` and `Dynamics.ifsPointOrbit`, forward invariance of `closure (ifsOrbit f B)`
   and `closure (ifsPointOrbit f x)`, and attractor inclusion via sequential Hausdorff membership.
3. **Canonical projection of a hyperbolic IIFS**: for a bounded hyperbolic IIFS `ψ` with
   contraction factor `r < 1` on a nonempty complete metric space, uniform bounded-set convergence
   of `wordMap ψ (seqRestrict α n) x`, nested closed-image singleton characterization
   `Dynamics.iInter_closure_wordMap_iifsAttractor`, the canonical symbolic projection
   `Dynamics.iifsProject`, shift-prepend equivariance `Dynamics.iifsProject_seqPrepend`, attractor
   density `Dynamics.closure_range_iifsProject`, prefix contraction bounds and continuity under
   `PiNat.metricSpace`, finite-alphabet `IsCodingMap` compatibility, and countable/unbounded
   witnesses on $\mathbb{R}$.

## Main declarations

- `Metric.asymmHausdorffEDist`, `Metric.asymmHausdorffDist`,
  `Metric.asymmHausdorffEDist_closure`, `Metric.asymmHausdorffDist_closure`,
  `Metric.asymmHausdorffEDist_iUnion_le`, `Metric.asymmHausdorffDist_iUnion_le`,
  `Metric.hausdorffDist_iUnion_le`, `Metric.ClosedBoundeds.hausdorffDist_iUnion_le`,
  `Metric.ClosedBoundeds.dist_singleton_singleton`,
  `Metric.hausdorffDist_iInter_tendsto_zero_of_diam_tendsto_zero`,
  `Metric.hausdorffDist_iInter_tendsto_zero_of_compact`: asymmetric Hausdorff distances,
  indexed-union inequalities, and decreasing-intersection convergence theorems.
- `Dynamics.closedBoundedHutchinsonOp_iterate_eq_closure_iUnion_wordsOfLength`,
  `Dynamics.wordMap_mem_iterate_closedBoundedHutchinsonOp`, `Dynamics.ifsOrbit`,
  `Dynamics.ifsPointOrbit`, `Dynamics.ifsOrbit_eq_iUnion_iterate_closedBoundedHutchinsonOp`,
  `Dynamics.image_closure_ifsOrbit_subset`, `Dynamics.iifsAttractor_subset_closure_ifsOrbit`:
  iterated closed-bounded Hutchinson operator, IFS orbits, and forward invariance.
- `Dynamics.iifsProject`, `Dynamics.iInter_closure_wordMap_iifsAttractor`,
  `Dynamics.iifsProject_mem_iifsAttractor`, `Dynamics.iifsProject_seqPrepend`,
  `Dynamics.tendstoUniformlyOn_wordMap_seqRestrict_iifsProject`,
  `Dynamics.tendsto_wordMap_seqRestrict_iifsProject`, `Dynamics.closure_range_iifsProject`,
  `Dynamics.dist_iifsProject_le_of_seqRestrict_eq`, `Dynamics.continuous_iifsProject`,
  `Dynamics.continuous_iifsProject_piNat`, `Dynamics.isCodingMap_iifsProject_of_finite`:
  canonical symbolic projection of a hyperbolic IIFS, continuity on sequence space, and
  concrete countable/unbounded witnesses.

## Source correspondence

- `sec:iifs-projection`: module overview.
- `def:asymm-hausdorff`: `Metric.asymmHausdorffEDist`, `Metric.asymmHausdorffEDist_def`,
  `Metric.asymmHausdorffEDist_empty_left`, `Metric.asymmHausdorffEDist_empty_right`,
  `Metric.asymmHausdorffEDist_self`, `Metric.infEDist_le_asymmHausdorffEDist_of_mem`,
  `Metric.asymmHausdorffEDist_le_of_infEDist`, `Metric.asymmHausdorffEDist_le_of_mem_edist`,
  `Metric.exists_edist_lt_of_asymmHausdorffEDist_lt`,
  `Metric.hausdorffEDist_eq_sup_asymmHausdorffEDist`,
  `Metric.asymmHausdorffEDist_le_hausdorffEDist`, `Metric.asymmHausdorffEDist_triangle`,
  `Metric.asymmHausdorffEDist_mono_left`,
  `Metric.asymmHausdorffEDist_anti_right`, `Metric.asymmHausdorffEDist_zero_iff_subset_closure`,
  `Metric.asymmHausdorffDist`, `Metric.asymmHausdorffDist_def`,
  `Metric.asymmHausdorffDist_nonneg`, `Metric.asymmHausdorffDist_self`,
  `Metric.asymmHausdorffDist_empty_left`, `Metric.asymmHausdorffDist_empty_right`,
  `Metric.asymmHausdorffDist_le_hausdorffDist`, `Metric.hausdorffDist_eq_max_asymmHausdorffDist`,
  `Metric.infDist_le_asymmHausdorffDist_of_mem`, `Metric.asymmHausdorffDist_le_of_infDist`,
  `Metric.asymmHausdorffDist_le_of_mem_dist`, `Metric.asymmHausdorffDist_triangle`.
- `prop:asymm-hausdorff-closure-iunion`: `Metric.asymmHausdorffEDist_closure_left`,
  `Metric.asymmHausdorffEDist_closure_right`, `Metric.asymmHausdorffEDist_closure`,
  `Metric.asymmHausdorffDist_closure_left`, `Metric.asymmHausdorffDist_closure_right`,
  `Metric.asymmHausdorffDist_closure`, `Metric.asymmHausdorffEDist_iUnion_le`,
  `Metric.asymmHausdorffDist_iUnion_le`, `Metric.hausdorffDist_iUnion_le_of_bddAbove`,
  `Metric.hausdorffDist_iUnion_le`, `Metric.ClosedBoundeds.hausdorffDist_iUnion_le_of_bddAbove`,
  `Metric.ClosedBoundeds.hausdorffDist_iUnion_le`,
  `Metric.ClosedBoundeds.dist_singleton_singleton`,
  `Metric.exists_not_asymmHausdorffDist_iUnion_le_without_bddAbove`.
- `thm:decreasing-closed-bounded-iinter`: `Metric.nonempty_iInter_of_antitone_isClosed_isBounded`,
  `Metric.hausdorffDist_iInter_le_diam`,
  `Metric.hausdorffDist_iInter_tendsto_zero_of_diam_tendsto_zero`,
  `Metric.hausdorffDist_iInter_tendsto_zero_of_compact`,
  `Metric.ClosedBoundeds.hausdorffDist_iInter_tendsto_zero_of_diam_tendsto_zero`,
  `Metric.ClosedBoundeds.hausdorffDist_iInter_tendsto_zero_of_compact`,
  `Metric.exists_antitone_isClosed_isBounded_not_tendsto_hausdorffDist_iInter`,
  `Metric.exists_antitone_isClosed_diam_tendsto_zero_iInter_empty_incomplete`.
- `def:iifs-orbit`: `Dynamics.closure_iUnion_wordsOfLength_succ`,
  `Dynamics.closedBoundedHutchinsonOp_iterate_eq_closure_iUnion_wordsOfLength`,
  `Dynamics.image_wordMap_subset_iterate_closedBoundedHutchinsonOp`,
  `Dynamics.wordMap_mem_iterate_closedBoundedHutchinsonOp`,
  `Dynamics.iifsAttractor_eq_closure_iUnion_wordsOfLength`, `Dynamics.ifsOrbit`,
  `Dynamics.ifsOrbit_def`, `Dynamics.mem_ifsOrbit_iff`, `Dynamics.closure_subset_ifsOrbit`,
  `Dynamics.subset_ifsOrbit`, `Dynamics.image_wordMap_subset_ifsOrbit`,
  `Dynamics.wordMap_mem_ifsOrbit`, `Dynamics.ifsOrbit_mono`, `Dynamics.ifsOrbit_closure`,
  `Dynamics.ifsPointOrbit`, `Dynamics.ifsPointOrbit_def`, `Dynamics.ifsPointOrbit_eq`,
  `Dynamics.mem_ifsPointOrbit_iff`, `Dynamics.wordMap_mem_ifsPointOrbit`,
  `Dynamics.ifsOrbit_eq_iUnion_iterate_closedBoundedHutchinsonOp`,
  `Dynamics.ifsPointOrbit_eq_iUnion_iterate_closedBoundedHutchinsonOp`,
  `Dynamics.image_ifsOrbit_subset`, `Dynamics.image_closure_ifsOrbit_subset`,
  `Dynamics.image_closure_ifsPointOrbit_subset`, `Dynamics.iifsAttractor_subset_closure_ifsOrbit`,
  `Dynamics.closure_ifsOrbit_eq_iifsAttractor`, `Dynamics.closure_ifsPointOrbit_eq_iifsAttractor`,
  `Dynamics.isBounded_ifsOrbit`.
- `thm:iifs-canonical-projection`: `Dynamics.existsUnique_mem_iInter_closure_wordMap_iifsAttractor`,
  `Dynamics.iifsProject`, `Dynamics.iifsProject_def`,
  `Dynamics.iifsProject_mem_closure_wordMap_iifsAttractor`,
  `Dynamics.iInter_closure_wordMap_iifsAttractor`,
  `Dynamics.eq_iifsProject_of_forall_mem_closure_wordMap`, `Dynamics.iifsProject_mem_iifsAttractor`,
  `Dynamics.iifsProject_seqPrepend`, `Dynamics.iifsProject_seqAppendWord`,
  `Dynamics.iifsProject_eq_wordMap_seqShift`, `Dynamics.dist_wordMap_seqRestrict_iifsProject_le`,
  `Dynamics.dist_wordMap_seqRestrict_iifsProject_le_of_mem`,
  `Dynamics.tendstoUniformlyOn_wordMap_seqRestrict_iifsProject`,
  `Dynamics.tendstoUniformlyOn_wordMap_seqRestrict_const`,
  `Dynamics.tendsto_wordMap_seqRestrict_iifsProject`, `Dynamics.eq_iifsProject_of_tendsto_wordMap`,
  `Dynamics.iifsProject_eq`, `Dynamics.closure_range_iifsProject`.
- `prop:iifs-projection-continuity`: `Dynamics.seqRestrict_eq_iff_mem_cylinder`,
  `Dynamics.dist_iifsProject_le_of_seqRestrict_eq`, `Dynamics.dist_iifsProject_le_of_mem_cylinder`,
  `Dynamics.dist_iifsProject_le_pow_firstDiff`, `Dynamics.continuous_iifsProject`,
  `Dynamics.continuous_iifsProject_piNat`, `Dynamics.isCodingMap_iifsProject_of_finite`.
- `ex:iifs-projection-witnesses`: `Dynamics.iifsProject_harmonicHalfIIFS_const`,
  `Dynamics.zero_mem_iifsAttractor_harmonicHalfIIFS`,
  `Dynamics.zero_notMem_range_iifsProject_harmonicHalfIIFS`,
  `Dynamics.range_iifsProject_harmonicHalfIIFS_ne_attractor`,
  `Dynamics.not_tendsto_wordMap_seqRestrict_unboundedShiftIFS`.

## References

* Bogdan-Cristian Anghelina, Radu Miculescu, Alexandru Mihail, *The canonical projection
  associated with a mixed possibly infinite iterated function system*, arXiv:2505.10688 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Metric

section AsymmHausdorffEDist

open Set ENNReal
open scoped NNReal

variable {X : Type*} [PseudoEMetricSpace X] {s s₁ s₂ t t₁ t₂ u : Set X} {x : X}

/-- Asymmetric Hausdorff extended distance from `s` to `t`, defined as
`⨆ x ∈ s, infEDist x t`. -/
noncomputable def asymmHausdorffEDist (s t : Set X) : ℝ≥0∞ :=
  ⨆ x ∈ s, infEDist x t

/-- Definitional unfolding for `Metric.asymmHausdorffEDist`. -/
lemma asymmHausdorffEDist_def (s t : Set X) :
    asymmHausdorffEDist s t = ⨆ x ∈ s, infEDist x t :=
  rfl

/-- The asymmetric Hausdorff extended distance from the empty set vanishes. -/
@[simp, grind =]
lemma asymmHausdorffEDist_empty_left (t : Set X) : asymmHausdorffEDist ∅ t = 0 := by
  simp [asymmHausdorffEDist_def]

/-- The asymmetric Hausdorff extended distance from a nonempty set to the empty set is `⊤`. -/
lemma asymmHausdorffEDist_empty_right (hs : s.Nonempty) : asymmHausdorffEDist s ∅ = ⊤ := by
  rcases hs with ⟨x, hx⟩
  exact eq_top_iff.mpr
    ((infEDist_empty (x := x)).symm.le.trans (le_iSup₂ (f := fun y _ ↦ infEDist y ∅) x hx))

/-- The asymmetric Hausdorff extended distance from any set to itself is zero. -/
@[simp, grind =]
lemma asymmHausdorffEDist_self (s : Set X) : asymmHausdorffEDist s s = 0 := by
  simp only [asymmHausdorffEDist_def, ENNReal.iSup_eq_zero]
  exact fun _ hx ↦ infEDist_zero_of_mem hx

/-- Point-to-set extended distance is bounded above by `Metric.asymmHausdorffEDist`. -/
lemma infEDist_le_asymmHausdorffEDist_of_mem (hx : x ∈ s) :
    infEDist x t ≤ asymmHausdorffEDist s t :=
  le_iSup₂ (f := fun y _ ↦ infEDist y t) x hx

/-- Bounding `Metric.asymmHausdorffEDist` by uniform point-to-set extended distance bounds. -/
lemma asymmHausdorffEDist_le_of_infEDist {r : ℝ≥0∞} (h : ∀ x ∈ s, infEDist x t ≤ r) :
    asymmHausdorffEDist s t ≤ r :=
  iSup₂_le h

/-- Bounding `Metric.asymmHausdorffEDist` by witnessing points in `t` within `r`. -/
lemma asymmHausdorffEDist_le_of_mem_edist {r : ℝ≥0∞}
    (h : ∀ x ∈ s, ∃ y ∈ t, edist x y ≤ r) : asymmHausdorffEDist s t ≤ r :=
  asymmHausdorffEDist_le_of_infEDist fun x hx ↦
    let ⟨_, hy, hxy⟩ := h x hx
    (infEDist_le_edist_of_mem hy).trans hxy

/-- If `asymmHausdorffEDist s t < r`, then every point of `s` lies within `r` of some point of
`t`. -/
lemma exists_edist_lt_of_asymmHausdorffEDist_lt {r : ℝ≥0∞} (hx : x ∈ s)
    (h : asymmHausdorffEDist s t < r) : ∃ y ∈ t, edist x y < r :=
  infEDist_lt_iff.mp ((infEDist_le_asymmHausdorffEDist_of_mem hx).trans_lt h)

/-- Symmetrization identity: `hausdorffEDist s t` is the supremum of the two directed
asymmetric Hausdorff extended distances. -/
theorem hausdorffEDist_eq_sup_asymmHausdorffEDist (s t : Set X) :
    hausdorffEDist s t = asymmHausdorffEDist s t ⊔ asymmHausdorffEDist t s := by
  rw [hausdorffEDist_def, asymmHausdorffEDist_def, asymmHausdorffEDist_def]

/-- `Metric.asymmHausdorffEDist s t` is bounded above by `Metric.hausdorffEDist s t`. -/
lemma asymmHausdorffEDist_le_hausdorffEDist (s t : Set X) :
    asymmHausdorffEDist s t ≤ hausdorffEDist s t := by
  rw [hausdorffEDist_eq_sup_asymmHausdorffEDist]
  exact le_sup_left

/-- Directed triangle inequality for `Metric.asymmHausdorffEDist`. -/
theorem asymmHausdorffEDist_triangle (s t u : Set X) :
    asymmHausdorffEDist s u ≤ asymmHausdorffEDist s t + asymmHausdorffEDist t u :=
  asymmHausdorffEDist_le_of_infEDist fun x hx ↦
    infEDist_le_infEDist_add_hausdorffEDist_aux x hx
where
  infEDist_le_infEDist_add_hausdorffEDist_aux (x : X) (hx : x ∈ s) :
      infEDist x u ≤ asymmHausdorffEDist s t + asymmHausdorffEDist t u := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
    have hε0 : (ε / 2 : ℝ≥0∞) ≠ 0 := by simpa [pos_iff_ne_zero] using hε
    have h1 : asymmHausdorffEDist s t < asymmHausdorffEDist s t + ε / 2 :=
      ENNReal.lt_add_right (ENNReal.add_lt_top.1 htop).1.ne hε0
    have h1' : infEDist x t < asymmHausdorffEDist s t + ε / 2 :=
      (infEDist_le_asymmHausdorffEDist_of_mem hx).trans_lt h1
    obtain ⟨y, hy, dxy⟩ := infEDist_lt_iff.mp h1'
    have h2 : asymmHausdorffEDist t u < asymmHausdorffEDist t u + ε / 2 :=
      ENNReal.lt_add_right (ENNReal.add_lt_top.1 htop).2.ne hε0
    obtain ⟨z, hz, dyz⟩ := exists_edist_lt_of_asymmHausdorffEDist_lt hy h2
    calc
      infEDist x u ≤ edist x z := infEDist_le_edist_of_mem hz
      _ ≤ edist x y + edist y z := edist_triangle x y z
      _ ≤ (asymmHausdorffEDist s t + ε / 2) + (asymmHausdorffEDist t u + ε / 2) :=
          add_le_add dxy.le dyz.le
      _ = asymmHausdorffEDist s t + asymmHausdorffEDist t u + ε := by
          rw [add_add_add_comm, ENNReal.add_halves]

/-- Monotonicity of `Metric.asymmHausdorffEDist` in the left argument. -/
lemma asymmHausdorffEDist_mono_left (h : s₁ ⊆ s₂) (t : Set X) :
    asymmHausdorffEDist s₁ t ≤ asymmHausdorffEDist s₂ t :=
  asymmHausdorffEDist_le_of_infEDist fun _ hx ↦ infEDist_le_asymmHausdorffEDist_of_mem (h hx)

/-- Antitonicity of `Metric.asymmHausdorffEDist` in the right argument. -/
lemma asymmHausdorffEDist_anti_right (s : Set X) (h : t₁ ⊆ t₂) :
    asymmHausdorffEDist s t₂ ≤ asymmHausdorffEDist s t₁ :=
  asymmHausdorffEDist_le_of_infEDist fun _ hx ↦
    (infEDist_anti h).trans (infEDist_le_asymmHausdorffEDist_of_mem hx)

/-- `asymmHausdorffEDist s t = 0` if and only if `s ⊆ closure t`. -/
theorem asymmHausdorffEDist_zero_iff_subset_closure (s t : Set X) :
    asymmHausdorffEDist s t = 0 ↔ s ⊆ closure t := by
  simp only [asymmHausdorffEDist_def, ENNReal.iSup_eq_zero]
  exact forall₂_congr fun _ _ ↦ mem_closure_iff_infEDist_zero.symm

/-- Unconditional left-closure invariance of `Metric.asymmHausdorffEDist`, proved via
`infEDist_le_infEDist_add_edist`. -/
@[simp]
theorem asymmHausdorffEDist_closure_left (s t : Set X) :
    asymmHausdorffEDist (closure s) t = asymmHausdorffEDist s t := by
  refine le_antisymm ?_ (asymmHausdorffEDist_mono_left subset_closure t)
  refine asymmHausdorffEDist_le_of_infEDist fun x hx ↦
    ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨y, hy, hxy⟩ := EMetric.mem_closure_iff.mp hx (ε : ℝ≥0∞) (ENNReal.coe_pos.mpr hε)
  calc
    infEDist x t ≤ infEDist y t + edist x y := infEDist_le_infEDist_add_edist
    _ ≤ asymmHausdorffEDist s t + ε :=
        add_le_add (infEDist_le_asymmHausdorffEDist_of_mem hy) hxy.le

/-- Unconditional right-closure invariance of `Metric.asymmHausdorffEDist`, proved via
`Metric.infEDist_closure`. -/
@[simp]
theorem asymmHausdorffEDist_closure_right (s t : Set X) :
    asymmHausdorffEDist s (closure t) = asymmHausdorffEDist s t := by
  simp only [asymmHausdorffEDist_def, infEDist_closure]

/-- Unconditional full closure invariance of `Metric.asymmHausdorffEDist`. -/
theorem asymmHausdorffEDist_closure (s t : Set X) :
    asymmHausdorffEDist (closure s) (closure t) = asymmHausdorffEDist s t := by
  simp

/-- Unconditional indexed-union bound for `Metric.asymmHausdorffEDist`. -/
theorem asymmHausdorffEDist_iUnion_le {ι : Sort*} (A B : ι → Set X) :
    asymmHausdorffEDist (⋃ i, A i) (⋃ i, B i) ≤ ⨆ i, asymmHausdorffEDist (A i) (B i) := by
  refine asymmHausdorffEDist_le_of_infEDist fun x hx ↦ ?_
  rcases mem_iUnion.mp hx with ⟨i, hxi⟩
  rw [infEDist_iUnion]
  exact (iInf_le (fun j ↦ infEDist x (B j)) i).trans
    ((infEDist_le_asymmHausdorffEDist_of_mem hxi).trans
      (le_iSup (fun j ↦ asymmHausdorffEDist (A j) (B j)) i))

end AsymmHausdorffEDist

section AsymmHausdorffDist

open Set ENNReal
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X] {s t u : Set X} {x : X}

/-- Asymmetric real-valued Hausdorff distance from `s` to `t`, defined as
`(asymmHausdorffEDist s t).toReal`. -/
noncomputable def asymmHausdorffDist (s t : Set X) : ℝ :=
  (asymmHausdorffEDist s t).toReal

/-- Definitional unfolding for `Metric.asymmHausdorffDist`. -/
lemma asymmHausdorffDist_def (s t : Set X) :
    asymmHausdorffDist s t = (asymmHausdorffEDist s t).toReal :=
  rfl

/-- `Metric.asymmHausdorffDist` is always nonnegative. -/
lemma asymmHausdorffDist_nonneg (s t : Set X) : 0 ≤ asymmHausdorffDist s t :=
  ENNReal.toReal_nonneg

/-- The asymmetric Hausdorff distance from a set to itself vanishes. -/
@[simp, grind =]
lemma asymmHausdorffDist_self (s : Set X) : asymmHausdorffDist s s = 0 := by
  simp [asymmHausdorffDist_def]

/-- The asymmetric Hausdorff distance from the empty set vanishes. -/
@[simp, grind =]
lemma asymmHausdorffDist_empty_left (t : Set X) : asymmHausdorffDist ∅ t = 0 := by
  simp [asymmHausdorffDist_def]

/-- The asymmetric Hausdorff distance to the empty set vanishes by totalization of `ENNReal.toReal`.
-/
@[simp, grind =]
lemma asymmHausdorffDist_empty_right (s : Set X) : asymmHausdorffDist s ∅ = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · simp [asymmHausdorffDist_def, asymmHausdorffEDist_empty_right hs]

/-- Under finite Hausdorff extended distance, `asymmHausdorffDist s t ≤ hausdorffDist s t`. -/
lemma asymmHausdorffDist_le_hausdorffDist (hfin : hausdorffEDist s t ≠ ⊤) :
    asymmHausdorffDist s t ≤ hausdorffDist s t :=
  ENNReal.toReal_mono hfin (asymmHausdorffEDist_le_hausdorffEDist s t)

/-- Under finite Hausdorff extended distance, `hausdorffDist s t` equals the maximum of the two
directed asymmetric Hausdorff distances. -/
theorem hausdorffDist_eq_max_asymmHausdorffDist (hfin : hausdorffEDist s t ≠ ⊤) :
    hausdorffDist s t = max (asymmHausdorffDist s t) (asymmHausdorffDist t s) := by
  have h1 : asymmHausdorffEDist s t ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (asymmHausdorffEDist_le_hausdorffEDist s t)
  have h2 : asymmHausdorffEDist t s ≠ ⊤ := by
    rw [hausdorffEDist_comm] at hfin
    exact ne_top_of_le_ne_top hfin (asymmHausdorffEDist_le_hausdorffEDist t s)
  rw [hausdorffDist, hausdorffEDist_eq_sup_asymmHausdorffEDist,
    ENNReal.toReal_max h1 h2, asymmHausdorffDist_def, asymmHausdorffDist_def]

/-- Point-to-set distance bound `infDist x t ≤ asymmHausdorffDist s t` under finite asymmetric
extended distance. -/
theorem infDist_le_asymmHausdorffDist_of_mem (hx : x ∈ s)
    (hfin : asymmHausdorffEDist s t ≠ ⊤) : infDist x t ≤ asymmHausdorffDist s t :=
  ENNReal.toReal_mono hfin (infEDist_le_asymmHausdorffEDist_of_mem hx)

/-- Bounding `Metric.asymmHausdorffDist` by uniform point-to-set distance bounds. -/
theorem asymmHausdorffDist_le_of_infDist {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ s, infDist x t ≤ r) : asymmHausdorffDist s t ≤ r := by
  rcases s.eq_empty_or_nonempty with rfl | _
  · simpa using hr
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simpa using hr
  have hed : asymmHausdorffEDist s t ≤ ENNReal.ofReal r :=
    asymmHausdorffEDist_le_of_infEDist fun x hx ↦
      (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top ht) hr).mpr (h x hx)
  exact ENNReal.toReal_le_of_le_ofReal hr hed

/-- Bounding `Metric.asymmHausdorffDist` by witnessing points in `t` within `r`. -/
theorem asymmHausdorffDist_le_of_mem_dist {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ r) : asymmHausdorffDist s t ≤ r :=
  asymmHausdorffDist_le_of_infDist hr fun x hx ↦
    let ⟨_, hy, hxy⟩ := h x hx
    (infDist_le_dist_of_mem hy).trans hxy

/-- Directed triangle inequality for `Metric.asymmHausdorffDist` under finiteness. -/
theorem asymmHausdorffDist_triangle (h₁ : asymmHausdorffEDist s t ≠ ⊤)
    (h₂ : asymmHausdorffEDist t u ≠ ⊤) :
    asymmHausdorffDist s u ≤ asymmHausdorffDist s t + asymmHausdorffDist t u := by
  rw [asymmHausdorffDist_def, asymmHausdorffDist_def, asymmHausdorffDist_def]
  exact ENNReal.toReal_le_add (asymmHausdorffEDist_triangle s t u) h₁ h₂

/-- Left-closure invariance of `Metric.asymmHausdorffDist`. -/
@[simp]
theorem asymmHausdorffDist_closure_left (s t : Set X) :
    asymmHausdorffDist (closure s) t = asymmHausdorffDist s t := by
  simp [asymmHausdorffDist_def]

/-- Right-closure invariance of `Metric.asymmHausdorffDist`. -/
@[simp]
theorem asymmHausdorffDist_closure_right (s t : Set X) :
    asymmHausdorffDist s (closure t) = asymmHausdorffDist s t := by
  simp [asymmHausdorffDist_def]

/-- Unconditional closure invariance of `Metric.asymmHausdorffDist`. -/
theorem asymmHausdorffDist_closure (s t : Set X) :
    asymmHausdorffDist (closure s) (closure t) = asymmHausdorffDist s t := by
  simp [asymmHausdorffDist_def]

/-- Real-valued indexed-union bound for `Metric.asymmHausdorffDist`, guarded by finiteness of each
term and `BddAbove` on the range. -/
theorem asymmHausdorffDist_iUnion_le {ι : Sort*} (A B : ι → Set X)
    (hfin : ∀ i, asymmHausdorffEDist (A i) (B i) ≠ ⊤)
    (hbdd : BddAbove (Set.range fun i ↦ asymmHausdorffDist (A i) (B i))) :
    asymmHausdorffDist (⋃ i, A i) (⋃ i, B i) ≤ ⨆ i, asymmHausdorffDist (A i) (B i) := by
  rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
  · have hU : (⋃ i, A i) = ∅ := iUnion_eq_empty.mpr fun i ↦ (IsEmpty.false i).elim
    rw [hU]; simp [iSup_of_empty']
  · have hsup_nonneg : 0 ≤ ⨆ i, asymmHausdorffDist (A i) (B i) :=
      (asymmHausdorffDist_nonneg (A i₀) (B i₀)).trans (le_ciSup hbdd i₀)
    have hed : asymmHausdorffEDist (⋃ i, A i) (⋃ i, B i) ≤
        ENNReal.ofReal (⨆ i, asymmHausdorffDist (A i) (B i)) := by
      refine (asymmHausdorffEDist_iUnion_le A B).trans (iSup_le fun i ↦ ?_)
      rw [← ENNReal.ofReal_toReal (hfin i), ← asymmHausdorffDist_def]
      exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd i)
    exact ENNReal.toReal_le_of_le_ofReal hsup_nonneg hed

end AsymmHausdorffDist

section HausdorffUnionAndClosedBoundeds

open Set ENNReal

/-- Real-valued indexed-union bound for `Metric.hausdorffDist` assuming finiteness and `BddAbove`
on the pairwise Hausdorff distances. -/
theorem hausdorffDist_iUnion_le_of_bddAbove {ι : Sort*} {X : Type*} [PseudoMetricSpace X]
    {A B : ι → Set X} (hfin : ∀ i, hausdorffEDist (A i) (B i) ≠ ⊤)
    (hbdd : BddAbove (Set.range fun i ↦ hausdorffDist (A i) (B i))) :
    hausdorffDist (⋃ i, A i) (⋃ i, B i) ≤ ⨆ i, hausdorffDist (A i) (B i) := by
  rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
  · have hU : (⋃ i, A i) = ∅ := iUnion_eq_empty.mpr fun i ↦ (IsEmpty.false i).elim
    rw [hU]; simp [iSup_of_empty']
  · have hsup_nonneg : 0 ≤ ⨆ i, hausdorffDist (A i) (B i) :=
      hausdorffDist_nonneg.trans (le_ciSup hbdd i₀)
    have hed : hausdorffEDist (⋃ i, A i) (⋃ i, B i) ≤
        ENNReal.ofReal (⨆ i, hausdorffDist (A i) (B i)) := by
      refine hausdorffEDist_iUnion_le.trans (iSup_le fun i ↦ ?_)
      rw [← ENNReal.ofReal_toReal (hfin i), ← hausdorffDist]
      exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd i)
    exact ENNReal.toReal_le_of_le_ofReal hsup_nonneg hed

/-- Indexed-union bound for `Metric.hausdorffDist` on families of nonempty sets whose unions are
bounded. -/
theorem hausdorffDist_iUnion_le {ι : Sort*} {X : Type*} [PseudoMetricSpace X]
    {A B : ι → Set X} (hAne : ∀ i, (A i).Nonempty) (hBne : ∀ i, (B i).Nonempty)
    (hAbdd : Bornology.IsBounded (⋃ i, A i)) (hBbdd : Bornology.IsBounded (⋃ i, B i)) :
    hausdorffDist (⋃ i, A i) (⋃ i, B i) ≤ ⨆ i, hausdorffDist (A i) (B i) := by
  refine hausdorffDist_iUnion_le_of_bddAbove (fun i ↦ ?_) ⟨diam ((⋃ j, A j) ∪ (⋃ j, B j)), ?_⟩
  · exact hausdorffEDist_ne_top_of_nonempty_of_bounded (hAne i) (hBne i)
      (hAbdd.subset (subset_iUnion A i)) (hBbdd.subset (subset_iUnion B i))
  · rintro _ ⟨i, rfl⟩
    refine (hausdorffDist_le_diam (hAne i) (hAbdd.subset (subset_iUnion A i))
      (hBne i) (hBbdd.subset (subset_iUnion B i))).trans ?_
    exact diam_mono (union_subset_union (subset_iUnion A i) (subset_iUnion B i))
      (hAbdd.union hBbdd)

namespace ClosedBoundeds

/-- Indexed-union Hausdorff distance bound in `ClosedBoundeds X` assuming `BddAbove` on the
pairwise distances. -/
theorem hausdorffDist_iUnion_le_of_bddAbove {ι : Sort*} {X : Type*} [PseudoMetricSpace X]
    {A B : ι → ClosedBoundeds X}
    (hbdd : BddAbove (Set.range fun i ↦ dist (A i) (B i))) :
    hausdorffDist (⋃ i, (A i : Set X)) (⋃ i, (B i : Set X)) ≤ ⨆ i, dist (A i) (B i) :=
  Metric.hausdorffDist_iUnion_le_of_bddAbove (fun i ↦ (A i).hausdorffEDist_ne_top (B i)) hbdd

/-- Indexed-union Hausdorff distance bound in `ClosedBoundeds X` when both unions are bounded. -/
theorem hausdorffDist_iUnion_le {ι : Sort*} {X : Type*} [PseudoMetricSpace X]
    {A B : ι → ClosedBoundeds X}
    (hAbdd : Bornology.IsBounded (⋃ i, (A i : Set X)))
    (hBbdd : Bornology.IsBounded (⋃ i, (B i : Set X))) :
    hausdorffDist (⋃ i, (A i : Set X)) (⋃ i, (B i : Set X)) ≤ ⨆ i, dist (A i) (B i) :=
  Metric.hausdorffDist_iUnion_le (fun i ↦ (A i).nonempty) (fun i ↦ (B i).nonempty) hAbdd hBbdd

/-- Distance between braced singletons `{x}` and `{y}` in `ClosedBoundeds X` equals `dist x y`.
-/
theorem dist_singleton_singleton {X : Type*} [PseudoMetricSpace X] [T1Space X] (x y : X) :
    dist ({x} : ClosedBoundeds X) ({y} : ClosedBoundeds X) = dist x y := by
  rw [ClosedBoundeds.singleton_eq, ClosedBoundeds.singleton_eq, ClosedBoundeds.dist_singleton]

end ClosedBoundeds

end HausdorffUnionAndClosedBoundeds

section DecreasingIntersections

open Set Filter
open scoped Topology

/-- Cantor intersection nonemptiness for an antitone sequence of nonempty closed sets on a complete
pseudometric space with bounded `A 0` and vanishing diameters. -/
theorem nonempty_iInter_of_antitone_isClosed_isBounded {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] {A : ℕ → Set X} (hanti : Antitone A) (hne : ∀ n, (A n).Nonempty)
    (hcl : ∀ n, IsClosed (A n)) (hbdd : Bornology.IsBounded (A 0))
    (hdiam : Tendsto (fun n ↦ diam (A n)) atTop (𝓝 0)) : (⋂ m, A m).Nonempty := by
  refine nonempty_iInter_of_nonempty_biInter hcl
    (fun n ↦ hbdd.subset (hanti (Nat.zero_le n))) (fun N ↦ ?_) hdiam
  obtain ⟨x, hx⟩ := hne N
  exact ⟨x, mem_iInter₂.mpr fun n hn ↦ hanti hn hx⟩

/-- Quantitative diameter bound `hausdorffDist (A n) (⋂ m, A m) ≤ diam (A n)` when the
intersection is nonempty and `A 0` is bounded. -/
theorem hausdorffDist_iInter_le_diam {X : Type*} [PseudoMetricSpace X] {A : ℕ → Set X}
    (hanti : Antitone A) (hbdd : Bornology.IsBounded (A 0))
    (hLne : (⋂ m, A m).Nonempty) (n : ℕ) :
    hausdorffDist (A n) (⋂ m, A m) ≤ diam (A n) := by
  obtain ⟨y₀, hy₀⟩ := hLne
  refine hausdorffDist_le_of_infDist diam_nonneg (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · exact (infDist_le_dist_of_mem hy₀).trans
      (dist_le_diam_of_mem (hbdd.subset (hanti (Nat.zero_le n))) hx (mem_iInter.mp hy₀ n))
  · rw [infDist_zero_of_mem (mem_iInter.mp hy n)]
    exact diam_nonneg

/-- Hausdorff convergence of a decreasing sequence of nonempty closed subsets in a complete
pseudometric space with bounded `A 0` and diameters tending to `0`. -/
theorem hausdorffDist_iInter_tendsto_zero_of_diam_tendsto_zero {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] {A : ℕ → Set X} (hanti : Antitone A) (hne : ∀ n, (A n).Nonempty)
    (hcl : ∀ n, IsClosed (A n)) (hbdd : Bornology.IsBounded (A 0))
    (hdiam : Tendsto (fun n ↦ diam (A n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ hausdorffDist (A n) (⋂ m, A m)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ hausdorffDist_nonneg)
    (hausdorffDist_iInter_le_diam hanti hbdd
      (nonempty_iInter_of_antitone_isClosed_isBounded hanti hne hcl hbdd hdiam))
    hdiam

/-- Hausdorff convergence of a decreasing sequence of nonempty closed subsets when `A 0` is
compact. -/
theorem hausdorffDist_iInter_tendsto_zero_of_compact {X : Type*} [PseudoMetricSpace X]
    {A : ℕ → Set X} (hanti : Antitone A) (hne : ∀ n, (A n).Nonempty)
    (hcl : ∀ n, IsClosed (A n)) (hcomp : IsCompact (A 0)) :
    Tendsto (fun n ↦ hausdorffDist (A n) (⋂ m, A m)) atTop (𝓝 0) := by
  let L : Set X := ⋂ m, A m
  have hLne : L.Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      A (fun n ↦ hanti (Nat.le_succ n)) hne hcomp hcl
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsub_open : L ⊆ thickening (ε / 2) L := self_subset_thickening (half_pos hε) L
  have hcov : ⋂ n, (A n \ thickening (ε / 2) L) = ∅ := by
    ext x
    simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_forall]
    by_contra! h
    exact (h 0).2 (hsub_open (mem_iInter.mpr fun n ↦ (h n).1))
  have hN : ∃ N, A N \ thickening (ε / 2) L = ∅ := by
    by_contra! hne_diff
    have hstep : ∀ n, A (n + 1) \ thickening (ε / 2) L ⊆ A n \ thickening (ε / 2) L :=
      fun n ↦ sdiff_subset_sdiff_left (hanti (Nat.le_succ n))
    have hcl_diff : ∀ n, IsClosed (A n \ thickening (ε / 2) L) :=
      fun n ↦ (hcl n).sdiff isOpen_thickening
    have hcomp0 : IsCompact (A 0 \ thickening (ε / 2) L) :=
      hcomp.of_isClosed_subset (hcl_diff 0) sdiff_subset
    have hnonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ A n \ thickening (ε / 2) L) hstep hne_diff hcomp0 hcl_diff
    rw [hcov] at hnonempty
    exact hnonempty.ne_empty rfl
  obtain ⟨N, hN⟩ := hN
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
  have hsub_n : A n ⊆ thickening (ε / 2) L := (hanti hn).trans (Set.sdiff_eq_empty.mp hN)
  have hle : hausdorffDist (A n) L ≤ ε / 2 := by
    refine hausdorffDist_le_of_infDist (half_pos hε).le (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · obtain ⟨y, hyL, hxy⟩ := mem_thickening_iff.mp (hsub_n hx)
      exact (infDist_le_dist_of_mem hyL).trans hxy.le
    · rw [infDist_zero_of_mem (mem_iInter.mp hy n)]
      exact (half_pos hε).le
  exact hle.trans_lt (half_lt_self hε)

namespace ClosedBoundeds

/-- `ClosedBoundeds` specialization of
`Metric.hausdorffDist_iInter_tendsto_zero_of_diam_tendsto_zero`. -/
theorem hausdorffDist_iInter_tendsto_zero_of_diam_tendsto_zero {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] {A : ℕ → ClosedBoundeds X} (hanti : Antitone A)
    (hdiam : Tendsto (fun n ↦ diam (A n : Set X)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ hausdorffDist (A n : Set X) (⋂ m, (A m : Set X))) atTop (𝓝 0) :=
  Metric.hausdorffDist_iInter_tendsto_zero_of_diam_tendsto_zero
    hanti (fun n ↦ (A n).nonempty) (fun n ↦ (A n).isClosed) (A 0).isBounded hdiam

/-- `ClosedBoundeds` specialization of `Metric.hausdorffDist_iInter_tendsto_zero_of_compact`. -/
theorem hausdorffDist_iInter_tendsto_zero_of_compact {X : Type*} [PseudoMetricSpace X]
    {A : ℕ → ClosedBoundeds X} (hanti : Antitone A) (hcomp : IsCompact (A 0 : Set X)) :
    Tendsto (fun n ↦ hausdorffDist (A n : Set X) (⋂ m, (A m : Set X))) atTop (𝓝 0) :=
  Metric.hausdorffDist_iInter_tendsto_zero_of_compact
    hanti (fun n ↦ (A n).nonempty) (fun n ↦ (A n).isClosed) hcomp

end ClosedBoundeds

end DecreasingIntersections

section MetricSharpnessWitnesses

open Set Filter
open scoped Topology

/-- Sharpness witness for `Metric.asymmHausdorffDist_iUnion_le`: without `BddAbove` on the
pairwise distances, the indexed-union inequality fails even when `asymmHausdorffEDist (A i) (B i)`
is finite for every `i`. -/
theorem exists_not_asymmHausdorffDist_iUnion_le_without_bddAbove :
    ∃ (A B : ℕ → Set ℝ),
      (∀ n, (A n).Nonempty) ∧ (∀ n, (B n).Nonempty) ∧
      (∀ n, Bornology.IsBounded (A n)) ∧ (∀ n, Bornology.IsBounded (B n)) ∧
      (∀ n, asymmHausdorffEDist (A n) (B n) ≠ ⊤) ∧
      ⨆ n, asymmHausdorffDist (A n) (B n) < asymmHausdorffDist (⋃ n, A n) (⋃ n, B n) := by
  let A : ℕ → Set ℝ := fun n ↦ if n % 2 = 0 then {((n / 2 : ℕ) : ℝ)} else {(1 : ℝ)}
  let B : ℕ → Set ℝ := fun n ↦ {((n / 2 + 1 : ℕ) : ℝ)}
  have hAne : ∀ n, (A n).Nonempty := fun n ↦ by dsimp [A]; split_ifs <;> exact singleton_nonempty _
  have hBne : ∀ n, (B n).Nonempty := fun _ ↦ singleton_nonempty _
  have hAbdd : ∀ n, Bornology.IsBounded (A n) := fun n ↦ by
    dsimp [A]; split_ifs <;> exact Bornology.isBounded_singleton
  have hBbdd : ∀ n, Bornology.IsBounded (B n) := fun _ ↦ Bornology.isBounded_singleton
  have hfin : ∀ n, asymmHausdorffEDist (A n) (B n) ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top (hausdorffEDist_ne_top_of_nonempty_of_bounded
      (hAne n) (hBne n) (hAbdd n) (hBbdd n)) (asymmHausdorffEDist_le_hausdorffEDist (A n) (B n))
  have hnot_bdd : ¬ BddAbove (Set.range fun n ↦ asymmHausdorffDist (A n) (B n)) := by
    rintro ⟨M, hM⟩
    obtain ⟨k, hk⟩ := exists_nat_gt M
    have h2k1 : asymmHausdorffDist (A (2 * k + 1)) (B (2 * k + 1)) = (k : ℝ) := by
      have hed : asymmHausdorffEDist (A (2 * k + 1)) (B (2 * k + 1)) =
          edist (1 : ℝ) ((k + 1 : ℕ) : ℝ) := by
        dsimp [A, B]
        rw [ite_eq_right (by omega : (2 * k + 1) % 2 ≠ 0), show (2 * k + 1) / 2 = k by omega]
        simp [asymmHausdorffEDist_def]
      rw [asymmHausdorffDist_def, hed, ← dist_edist, Real.dist_eq]
      push_cast
      rw [show (1 : ℝ) - ((k : ℝ) + 1) = -(k : ℝ) by ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg k)]
    linarith [h2k1 ▸ hM (mem_range_self (2 * k + 1))]
  have hsup0 : (⨆ n, asymmHausdorffDist (A n) (B n)) = 0 := Real.sSup_of_not_bddAbove hnot_bdd
  have h1le : (1 : ℝ) ≤ asymmHausdorffDist (⋃ n, A n) (⋃ n, B n) := by
    have h0mem : (0 : ℝ) ∈ ⋃ n, A n := mem_iUnion.mpr ⟨0, by dsimp [A]; simp⟩
    have hinf1 : 1 ≤ infDist (0 : ℝ) (⋃ n, B n) :=
      (le_infDist (nonempty_iUnion.mpr ⟨0, hBne 0⟩)).mpr fun y hy ↦ by
        rcases mem_iUnion.mp hy with ⟨n, rfl⟩
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) (n / 2)]
    have hedU : asymmHausdorffEDist (⋃ n, A n) (⋃ n, B n) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top (asymmHausdorffEDist_le_of_mem_edist ?_)
      rintro x hx
      rcases mem_iUnion.mp hx with ⟨n, hxn⟩
      dsimp [A] at hxn
      split_ifs at hxn with hn
      · rcases Nat.eq_zero_or_pos (n / 2) with hz | hpos
        · refine ⟨(1 : ℝ), mem_iUnion.mpr ⟨0, by dsimp [B]; simp⟩, ?_⟩
          rw [mem_singleton_iff.mp hxn, hz, Nat.cast_zero, edist_dist, Real.dist_eq]; norm_num
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          refine ⟨x, mem_iUnion.mpr ⟨2 * m, ?_⟩, by simp⟩
          dsimp [B]; rw [mem_singleton_iff.mp hxn, hm, show 2 * m / 2 = m by omega]; simp
      · refine ⟨(1 : ℝ), mem_iUnion.mpr ⟨0, by dsimp [B]; simp⟩, ?_⟩
        rw [mem_singleton_iff.mp hxn]; simp
    exact hinf1.trans (infDist_le_asymmHausdorffDist_of_mem h0mem hedU)
  refine ⟨A, B, hAne, hBne, hAbdd, hBbdd, hfin, by linarith⟩

/-- Sharpness witness for decreasing closed-bounded intersections: in the complete bounded metric
space `(ℕ → ℕ)` with `PiNat.metricSpace`, an antitone sequence of nonempty closed bounded sets
need not converge in Hausdorff distance to its intersection when neither compactness nor `diam → 0`
holds. -/
theorem exists_antitone_isClosed_isBounded_not_tendsto_hausdorffDist_iInter :
    ∃ (m : MetricSpace (ℕ → ℕ)),
      @CompleteSpace (ℕ → ℕ) m.toUniformSpace ∧
      @BoundedSpace (ℕ → ℕ) m.toPseudoMetricSpace.toBornology ∧
      ∃ A : ℕ → Set (ℕ → ℕ),
        Antitone A ∧ (∀ n, (A n).Nonempty) ∧
        (∀ n, @IsClosed (ℕ → ℕ) m.toUniformSpace.toTopologicalSpace (A n)) ∧
        @Bornology.IsBounded (ℕ → ℕ) m.toPseudoMetricSpace.toBornology (A 0) ∧
        ¬ Tendsto (fun n ↦ @hausdorffDist (ℕ → ℕ) m.toPseudoMetricSpace (A n) (⋂ k, A k))
            atTop (𝓝 0) := by
  let _ : TopologicalSpace ℕ := ⊥
  let _ : DiscreteTopology ℕ := discreteTopology_bot ℕ
  let m : MetricSpace (ℕ → ℕ) := PiNat.metricSpace
  have hcomp : @CompleteSpace (ℕ → ℕ) m.toUniformSpace := PiNat.completeSpace
  have hbound : @BoundedSpace (ℕ → ℕ) m.toPseudoMetricSpace.toBornology := PiNat.boundedSpace
  let _ : MetricSpace (ℕ → ℕ) := m
  let c : ℕ → (ℕ → ℕ) := fun k _ ↦ k
  let A : ℕ → Set (ℕ → ℕ) := fun n ↦ {c 0} ∪ Set.range (fun k : ℕ ↦ c (k + n + 1))
  have hc_ne : ∀ {j k : ℕ}, j ≠ k → c j ≠ c k := fun hjk h ↦ hjk (congrFun h 0)
  have hc_dist : ∀ {j k : ℕ}, j ≠ k → dist (c j) (c k) = 1 := fun {j k} hjk ↦ by
    have hfd : PiNat.firstDiff (c j) (c k) = 0 := by
      rcases Nat.eq_zero_or_pos (PiNat.firstDiff (c j) (c k)) with h0 | hpos
      · exact h0
      · exact False.elim (hjk (PiNat.apply_eq_of_lt_firstDiff hpos))
    rw [PiNat.dist_eq_of_ne (hc_ne hjk), hfd, pow_zero]
  have hanti : Antitone A := fun a b hab x hx ↦ by
    rcases hx with rfl | ⟨k, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨k + (b - a), ?_⟩
      change c (k + (b - a) + a + 1) = c (k + b + 1)
      congr 1; omega
  have hne : ∀ n, (A n).Nonempty := fun _ ↦ ⟨c 0, Or.inl rfl⟩
  have hcl : ∀ n, IsClosed (A n) := fun n ↦ by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    by_cases h0 : ∃ y ∈ A n, y 0 = x 0
    · obtain ⟨y, hyA, hy0⟩ := h0
      have hxy : x ≠ y := fun h ↦ hx (h ▸ hyA)
      refine ⟨dist x y, dist_pos.mpr hxy, fun z hz hzA ↦ ?_⟩
      have hzx1 : dist x z < (1 / 2 : ℝ) ^ 0 := by
        simpa using (mem_ball'.mp hz).trans_le (PiNat.dist_le_one x y)
      have hz0 : z 0 = y 0 := (PiNat.apply_eq_of_dist_lt hzx1 le_rfl).symm.trans hy0.symm
      have hzy : z = y := by
        rcases hzA with rfl | ⟨kz, rfl⟩ <;> rcases hyA with rfl | ⟨ky, rfl⟩
        · rfl
        · exfalso; change 0 = ky + n + 1 at hz0; omega
        · exfalso; change kz + n + 1 = 0 at hz0; omega
        · have hk : kz = ky := by change kz + n + 1 = ky + n + 1 at hz0; omega
          subst hk; rfl
      exact (mem_ball'.mp hz).ne (hzy ▸ rfl)
    · push Not at h0
      refine ⟨1, zero_lt_one, fun z hz hzA ↦ ?_⟩
      have hzx1 : dist x z < (1 / 2 : ℝ) ^ 0 := by simpa using mem_ball'.mp hz
      exact h0 z hzA (PiNat.apply_eq_of_dist_lt hzx1 le_rfl).symm
  have hinter_eq : (⋂ k, A k) = {c 0} := by
    ext x; simp only [mem_iInter, mem_singleton_iff]
    refine ⟨fun hx ↦ by_contra fun hx0 ↦ ?_, fun hx _ ↦ hx ▸ Or.inl rfl⟩
    rcases hx (x 0 + 1) with h0 | ⟨k, hk⟩
    · exact hx0 h0
    · have h0 : x 0 = k + (x 0 + 1) + 1 := congrFun hk.symm 0; omega
  have hbdd_all : ∀ s : Set (ℕ → ℕ),
      @Bornology.IsBounded (ℕ → ℕ) m.toPseudoMetricSpace.toBornology s := fun s ↦
    (@Metric.isBounded_iff (ℕ → ℕ) m.toPseudoMetricSpace s).mpr
      ⟨1, fun x _ y _ ↦ PiNat.dist_le_one x y⟩
  refine ⟨m, hcomp, hbound, A, hanti, hne, hcl, hbdd_all _, fun htend ↦ ?_⟩
  have hval : ∀ n : ℕ, hausdorffDist (A n) (⋂ k, A k) = 1 := fun n ↦ by
    rw [hinter_eq]
    refine le_antisymm (hausdorffDist_le_of_mem_dist zero_le_one ?_ ?_) ?_
    · rintro x (rfl | ⟨k, rfl⟩)
      · exact ⟨c 0, rfl, by simp⟩
      · exact ⟨c 0, rfl, (hc_dist (by omega)).le⟩
    · rintro y rfl; exact ⟨c 0, Or.inl rfl, by simp⟩
    · have hfin : hausdorffEDist (A n) ({c 0} : Set (ℕ → ℕ)) ≠ ⊤ :=
        hausdorffEDist_ne_top_of_nonempty_of_bounded (hne n) (singleton_nonempty _)
          (hbdd_all _) (hbdd_all _)
      have hinf := infDist_le_hausdorffDist_of_mem (Or.inr ⟨0, rfl⟩ : c (0 + n + 1) ∈ A n) hfin
      rwa [infDist_singleton, hc_dist (by omega)] at hinf
  have h01 : (1 : ℝ) = 0 :=
    tendsto_nhds_unique ((tendsto_const_nhds (x := (1 : ℝ))).congr fun n ↦ (hval n).symm) htend
  norm_num at h01

/-- Sharpness witness for completeness in `Metric.nonempty_iInter_of_antitone_isClosed_isBounded`:
in the incomplete metric space `Set.Ioc (0 : ℝ) 1`, an antitone sequence of nonempty closed bounded
sets with diameters tending to `0` can have empty intersection. -/
theorem exists_antitone_isClosed_diam_tendsto_zero_iInter_empty_incomplete :
    ∃ A : ℕ → Set (Set.Ioc (0 : ℝ) 1),
      Antitone A ∧ (∀ n, (A n).Nonempty) ∧ (∀ n, IsClosed (A n)) ∧
      Bornology.IsBounded (A 0) ∧ Tendsto (fun n ↦ diam (A n)) atTop (𝓝 0) ∧
      (⋂ m, A m) = ∅ := by
  let A : ℕ → Set (Set.Ioc (0 : ℝ) 1) :=
    fun n ↦ {x : Set.Ioc (0 : ℝ) 1 | (x : ℝ) ≤ 1 / ((n : ℝ) + 1)}
  refine ⟨A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n hmn x hx
    dsimp [A] at hx ⊢
    exact hx.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  · intro n
    refine ⟨⟨1 / ((n : ℝ) + 1), by positivity,
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩, ?_⟩
    change 1 / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1); exact le_rfl
  · exact fun _ ↦ isClosed_Iic.preimage continuous_subtypeVal
  · refine Metric.isBounded_iff.mpr ⟨1, fun x _ y _ ↦ ?_⟩
    change |(x : ℝ) - (y : ℝ)| ≤ 1
    rw [abs_le]; exact ⟨by linarith [x.property.1, y.property.2], by linarith [x.property.2,
        y.property.1]⟩
  · have hle : ∀ n : ℕ, diam (A n) ≤ 1 / ((n : ℝ) + 1) := fun n ↦
      diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ by
        dsimp [A] at hx hy; change |(x : ℝ) - (y : ℝ)| ≤ 1 / ((n : ℝ) + 1)
        rw [abs_le]; exact ⟨by linarith [x.property.1, hy], by linarith [y.property.1, hx]⟩
    exact squeeze_zero (fun _ ↦ diam_nonneg) hle tendsto_one_div_add_atTop_nhds_zero_nat
  · ext x
    simp only [A, mem_iInter, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt x.property.1
    exact ⟨n, by simpa using hn⟩

end MetricSharpnessWitnesses

end Metric

namespace Dynamics

section IteratedOperatorAndOrbit

open Set Filter Metric
open scoped NNReal

private lemma closure_iUnion_image_closure_eq {Θ X : Type*} [TopologicalSpace X]
    {f : Θ → X → X} (hf : ∀ θ : Θ, Continuous (f θ)) (S : Set X) :
    closure (⋃ θ : Θ, f θ '' closure S) = closure (⋃ θ : Θ, f θ '' S) := by
  refine Subset.antisymm ?_ (closure_mono (iUnion_mono fun _ ↦ image_mono subset_closure))
  refine closure_minimal (iUnion_subset fun θ ↦ ?_) isClosed_closure
  exact (image_closure_subset_closure_image (hf θ)).trans
    (closure_mono (subset_iUnion (fun η ↦ f η '' S) θ))

private lemma iUnion_image_iUnion_wordsOfLength {Θ X : Type*} (f : Θ → X → X) (B : Set X)
    (n : ℕ) :
    (⋃ θ : Θ, f θ '' (⋃ w ∈ wordsOfLength Θ n, wordMap f w '' B)) =
      ⋃ w ∈ wordsOfLength Θ (n + 1), wordMap f w '' B := by
  ext x
  simp only [mem_iUnion, mem_image, mem_wordsOfLength_iff]
  constructor
  · rintro ⟨θ, _, ⟨w, hw, y, hyB, rfl⟩, rfl⟩
    exact ⟨θ :: w, by simp [hw], y, hyB, rfl⟩
  · rintro ⟨w, hw, y, hyB, rfl⟩
    cases w with
    | nil => simp at hw
    | cons θ u => exact ⟨θ, wordMap f u y, ⟨u, Nat.succ.inj hw, y, hyB, rfl⟩, rfl⟩

/-- Inductive closure identity for length-$n$ word unions under a family of continuous self-maps.
-/
theorem closure_iUnion_wordsOfLength_succ {Θ X : Type*} [TopologicalSpace X] {f : Θ → X → X}
    (hf : ∀ θ : Θ, Continuous (f θ)) (B : Set X) (n : ℕ) :
    closure (⋃ θ : Θ, f θ '' closure (⋃ w ∈ wordsOfLength Θ n, wordMap f w '' B)) =
      closure (⋃ w ∈ wordsOfLength Θ (n + 1), wordMap f w '' B) := by
  rw [closure_iUnion_image_closure_eq hf, iUnion_image_iUnion_wordsOfLength]

/-- Explicit length-$n$ word-union description of the $n$-th iterate of
`Dynamics.closedBoundedHutchinsonOp`. -/
theorem closedBoundedHutchinsonOp_iterate_eq_closure_iUnion_wordsOfLength
    {Θ X : Type*} [MetricSpace X] [Nonempty Θ] {ψ : Θ → X → X} (hψ : IsBoundedIFS ψ)
    (B : ClosedBoundeds X) (n : ℕ) :
    ((closedBoundedHutchinsonOp ψ hψ)^[n] B : Set X) =
      closure (⋃ w ∈ wordsOfLength Θ n, wordMap ψ w '' (B : Set X)) := by
  induction n with
  | zero => simp [wordsOfLength_zero, B.isClosed.closure_eq]
  | succ n ih =>
    rw [Function.iterate_succ_apply', coe_closedBoundedHutchinsonOp, ih,
      closure_iUnion_wordsOfLength_succ hψ.continuous]

/-- Every length-$n$ word image `wordMap ψ w '' B` is contained in the $n$-th iterate
`(closedBoundedHutchinsonOp ψ hψ)^[n] B`. -/
theorem image_wordMap_subset_iterate_closedBoundedHutchinsonOp
    {Θ X : Type*} [MetricSpace X] [Nonempty Θ] {ψ : Θ → X → X} (hψ : IsBoundedIFS ψ)
    (B : ClosedBoundeds X) {w : Word Θ} {n : ℕ} (hw : w.length = n) :
    wordMap ψ w '' (B : Set X) ⊆ ((closedBoundedHutchinsonOp ψ hψ)^[n] B : Set X) := by
  rw [closedBoundedHutchinsonOp_iterate_eq_closure_iUnion_wordsOfLength hψ B n]
  exact (subset_biUnion_of_mem (u := fun u ↦ wordMap ψ u '' (B : Set X))
    (mem_wordsOfLength_iff.mpr hw)).trans subset_closure

/-- Pointwise membership `wordMap ψ w x ∈ (closedBoundedHutchinsonOp ψ hψ)^[n] B` for
`x ∈ B` and `w.length = n`. -/
theorem wordMap_mem_iterate_closedBoundedHutchinsonOp
    {Θ X : Type*} [MetricSpace X] [Nonempty Θ] {ψ : Θ → X → X} (hψ : IsBoundedIFS ψ)
    {B : ClosedBoundeds X} {w : Word Θ} {n : ℕ} (hw : w.length = n) {x : X} (hx : x ∈ B) :
    wordMap ψ w x ∈ (closedBoundedHutchinsonOp ψ hψ)^[n] B :=
  image_wordMap_subset_iterate_closedBoundedHutchinsonOp hψ B hw ⟨x, hx, rfl⟩

/-- Length-$n$ word-union self-similarity of `Dynamics.iifsAttractor`. -/
theorem iifsAttractor_eq_closure_iUnion_wordsOfLength
    {Θ X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Nonempty Θ]
    {r : ℝ≥0} {ψ : Θ → X → X} (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) (n : ℕ) :
    (iifsAttractor hψ hr : Set X) =
      closure (⋃ w ∈ wordsOfLength Θ n, wordMap ψ w '' (iifsAttractor hψ hr : Set X)) := by
  have hfix : (closedBoundedHutchinsonOp ψ hψ)^[n] (iifsAttractor hψ hr) =
      iifsAttractor hψ hr :=
    Function.IsFixedPt.iterate (closedBoundedHutchinsonOp_iifsAttractor hψ hr) n
  conv_lhs => rw [← hfix]
  exact closedBoundedHutchinsonOp_iterate_eq_closure_iUnion_wordsOfLength hψ
    (iifsAttractor hψ hr) n

/-- The IFS orbit of a subset $B \subseteq X$ under a map family $f : \Theta \to X \to X$,
defined as $\bigcup_{n \in \mathbb{N}} \overline{\bigcup_{|w| = n} f_w(B)}$. -/
def ifsOrbit {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X) (B : Set X) : Set X :=
  ⋃ n : ℕ, closure (⋃ w ∈ wordsOfLength Θ n, wordMap f w '' B)

/-- Definitional unfolding for `Dynamics.ifsOrbit`. -/
lemma ifsOrbit_def {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X) (B : Set X) :
    ifsOrbit f B = ⋃ n : ℕ, closure (⋃ w ∈ wordsOfLength Θ n, wordMap f w '' B) := rfl

/-- Membership characterization for `Dynamics.ifsOrbit`. -/
@[simp, grind =]
lemma mem_ifsOrbit_iff {Θ X : Type*} [TopologicalSpace X] {f : Θ → X → X} {B : Set X} {x : X} :
    x ∈ ifsOrbit f B ↔
      ∃ n : ℕ, x ∈ closure (⋃ w ∈ wordsOfLength Θ n, wordMap f w '' B) := by
  simp [ifsOrbit_def]

/-- `closure B` is contained in `Dynamics.ifsOrbit f B` (the $n = 0$ level). -/
lemma closure_subset_ifsOrbit {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X) (B : Set X) :
    closure B ⊆ ifsOrbit f B := by
  refine subset_iUnion_of_subset 0 ?_; simp [wordsOfLength_zero]

/-- `B` is contained in `Dynamics.ifsOrbit f B`. -/
lemma subset_ifsOrbit {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X) (B : Set X) :
    B ⊆ ifsOrbit f B :=
  subset_closure.trans (closure_subset_ifsOrbit f B)

/-- Every word image `wordMap f w '' B` is contained in `Dynamics.ifsOrbit f B`. -/
lemma image_wordMap_subset_ifsOrbit {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X)
    (B : Set X) (w : Word Θ) : wordMap f w '' B ⊆ ifsOrbit f B :=
  (subset_biUnion_of_mem (u := fun u ↦ wordMap f u '' B) (mem_wordsOfLength_iff.mpr rfl)).trans
    (subset_closure.trans (subset_iUnion (fun n ↦ closure (⋃ u ∈ wordsOfLength Θ n,
      wordMap f u '' B)) w.length))

/-- Pointwise word-image membership in `Dynamics.ifsOrbit`. -/
lemma wordMap_mem_ifsOrbit {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X) {B : Set X}
    {x : X} (hx : x ∈ B) (w : Word Θ) : wordMap f w x ∈ ifsOrbit f B :=
  image_wordMap_subset_ifsOrbit f B w ⟨x, hx, rfl⟩

/-- Monotonicity of `Dynamics.ifsOrbit f` in the seed set. -/
theorem ifsOrbit_mono {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X) :
    Monotone (ifsOrbit f) := fun _ _ hAB ↦
  iUnion_mono fun _ ↦ closure_mono (iUnion₂_mono fun _ _ ↦ image_mono hAB)

/-- Taking the closure of the seed set does not change `Dynamics.ifsOrbit` for continuous families.
-/
lemma ifsOrbit_closure {Θ X : Type*} [TopologicalSpace X] {f : Θ → X → X}
    (hf : ∀ θ : Θ, Continuous (f θ)) (B : Set X) : ifsOrbit f (closure B) = ifsOrbit f B := by
  refine Subset.antisymm (iUnion_mono fun n ↦ ?_) (ifsOrbit_mono f subset_closure)
  refine closure_minimal (iUnion₂_subset fun w hw ↦ ?_) isClosed_closure
  exact (image_closure_subset_closure_image (continuous_wordMap hf w)).trans
    (closure_mono (subset_biUnion_of_mem (u := fun u ↦ wordMap f u '' B) hw))

/-- The IFS point orbit of a seed point $x \in X$, defined as `Dynamics.ifsOrbit f {x}`. -/
def ifsPointOrbit {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X) (x : X) : Set X :=
  ifsOrbit f {x}

/-- Definitional unfolding for `Dynamics.ifsPointOrbit`. -/
lemma ifsPointOrbit_def {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X) (x : X) :
    ifsPointOrbit f x = ifsOrbit f {x} := rfl

/-- Rewriting `Dynamics.ifsPointOrbit` to `Dynamics.ifsOrbit`. -/
@[simp, grind =]
lemma ifsPointOrbit_eq {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X) (x : X) :
    ifsPointOrbit f x = ifsOrbit f {x} := rfl

/-- Membership characterization for `Dynamics.ifsPointOrbit`. -/
@[grind =]
lemma mem_ifsPointOrbit_iff {Θ X : Type*} [TopologicalSpace X] {f : Θ → X → X} {x y : X} :
    y ∈ ifsPointOrbit f x ↔
      ∃ n : ℕ, y ∈ closure (⋃ w ∈ wordsOfLength Θ n, wordMap f w '' {x}) :=
  mem_ifsOrbit_iff

/-- Every word orbit point `wordMap f w x` belongs to `Dynamics.ifsPointOrbit f x`. -/
lemma wordMap_mem_ifsPointOrbit {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X) (x : X)
    (w : Word Θ) : wordMap f w x ∈ ifsPointOrbit f x :=
  wordMap_mem_ifsOrbit f (mem_singleton x) w

/-- Agreement between `Dynamics.ifsOrbit` and the countable union of iterates of
`Dynamics.closedBoundedHutchinsonOp`. -/
theorem ifsOrbit_eq_iUnion_iterate_closedBoundedHutchinsonOp
    {Θ X : Type*} [MetricSpace X] [Nonempty Θ] {ψ : Θ → X → X} (hψ : IsBoundedIFS ψ)
    (B : ClosedBoundeds X) :
    ifsOrbit ψ (B : Set X) = ⋃ n : ℕ, ((closedBoundedHutchinsonOp ψ hψ)^[n] B : Set X) :=
  iUnion_congr fun n ↦
    (closedBoundedHutchinsonOp_iterate_eq_closure_iUnion_wordsOfLength hψ B n).symm

/-- Agreement between `Dynamics.ifsPointOrbit` and the countable union of iterates of
`Dynamics.closedBoundedHutchinsonOp` starting from the singleton `{x}`. -/
theorem ifsPointOrbit_eq_iUnion_iterate_closedBoundedHutchinsonOp
    {Θ X : Type*} [MetricSpace X] [Nonempty Θ] {ψ : Θ → X → X} (hψ : IsBoundedIFS ψ)
    (x : X) :
    ifsPointOrbit ψ x =
      ⋃ n : ℕ, ((closedBoundedHutchinsonOp ψ hψ)^[n] ({x} : ClosedBoundeds X) : Set X) := by
  rw [ifsPointOrbit_eq, ← ClosedBoundeds.coe_singleton x, ClosedBoundeds.singleton_eq]
  exact ifsOrbit_eq_iUnion_iterate_closedBoundedHutchinsonOp hψ ({x} : ClosedBoundeds X)

/-- Forward invariance of `Dynamics.ifsOrbit f B` under any continuous branch `f θ`. -/
theorem image_ifsOrbit_subset {Θ X : Type*} [TopologicalSpace X] {f : Θ → X → X} {θ : Θ}
    (hfθ : Continuous (f θ)) (B : Set X) : f θ '' ifsOrbit f B ⊆ ifsOrbit f B := by
  rintro _ ⟨y, hy, rfl⟩
  rcases mem_ifsOrbit_iff.mp hy with ⟨n, hyn⟩
  refine mem_ifsOrbit_iff.mpr ⟨n + 1, ?_⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hfθ ⟨y, hyn, rfl⟩)
  rw [← iUnion_image_iUnion_wordsOfLength]
  exact subset_iUnion (fun η ↦ f η '' (⋃ w ∈ wordsOfLength Θ n, wordMap f w '' B)) θ

/-- Forward invariance of `closure (Dynamics.ifsOrbit f B)` under any continuous branch `f θ`. -/
theorem image_closure_ifsOrbit_subset {Θ X : Type*} [TopologicalSpace X] {f : Θ → X → X} {θ : Θ}
    (hfθ : Continuous (f θ)) (B : Set X) :
    f θ '' closure (ifsOrbit f B) ⊆ closure (ifsOrbit f B) :=
  (image_closure_subset_closure_image hfθ).trans (closure_mono (image_ifsOrbit_subset hfθ B))

/-- Forward invariance of `closure (Dynamics.ifsPointOrbit f x)` under any continuous branch
`f θ`. -/
theorem image_closure_ifsPointOrbit_subset {Θ X : Type*} [TopologicalSpace X] {f : Θ → X → X}
    {θ : Θ} (hfθ : Continuous (f θ)) (x : X) :
    f θ '' closure (ifsPointOrbit f x) ⊆ closure (ifsPointOrbit f x) :=
  image_closure_ifsOrbit_subset hfθ {x}

/-- For every bounded hyperbolic IIFS and every seed `B : ClosedBoundeds X`, the closed-bounded
attractor `Dynamics.iifsAttractor hψ hr` is contained in `closure (Dynamics.ifsOrbit ψ B)`. -/
theorem iifsAttractor_subset_closure_ifsOrbit
    {Θ X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Nonempty Θ]
    {r : ℝ≥0} {ψ : Θ → X → X} (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ)
    (B : ClosedBoundeds X) :
    (iifsAttractor hψ hr : Set X) ⊆ closure (ifsOrbit ψ (B : Set X)) := by
  intro y hy
  obtain ⟨u, hu_mem, hu_tend⟩ :=
    (ClosedBoundeds.mem_iff_exists_tendsto_of_tendsto
      (tendsto_iterate_closedBoundedHutchinsonOp hψ hr B)).mp hy
  refine mem_closure_of_tendsto hu_tend (Eventually.of_forall fun n ↦ ?_)
  rw [ifsOrbit_eq_iUnion_iterate_closedBoundedHutchinsonOp hψ B]
  exact mem_iUnion.mpr ⟨n, hu_mem n⟩

/-- When the seed set `B : ClosedBoundeds X` is contained in `iifsAttractor hψ hr`, the closure
of its IFS orbit coincides with `iifsAttractor hψ hr`. -/
theorem closure_ifsOrbit_eq_iifsAttractor
    {Θ X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Nonempty Θ]
    {r : ℝ≥0} {ψ : Θ → X → X} (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ)
    {B : ClosedBoundeds X} (hB : (B : Set X) ⊆ (iifsAttractor hψ hr : Set X)) :
    closure (ifsOrbit ψ (B : Set X)) = (iifsAttractor hψ hr : Set X) := by
  refine Subset.antisymm ?_ (iifsAttractor_subset_closure_ifsOrbit hψ hr B)
  refine closure_minimal ?_ (iifsAttractor hψ hr).isClosed
  rw [ifsOrbit_eq_iUnion_iterate_closedBoundedHutchinsonOp hψ B]
  refine iUnion_subset fun n ↦ ?_
  have hmono : (closedBoundedHutchinsonOp ψ hψ)^[n] B ≤
      (closedBoundedHutchinsonOp ψ hψ)^[n] (iifsAttractor hψ hr) :=
    (mono_closedBoundedHutchinsonOp ψ hψ).iterate n hB
  have hfix : (closedBoundedHutchinsonOp ψ hψ)^[n] (iifsAttractor hψ hr) = iifsAttractor hψ hr :=
    Function.IsFixedPt.iterate (closedBoundedHutchinsonOp_iifsAttractor hψ hr) n
  exact hfix ▸ hmono

/-- When the seed point `x` belongs to `iifsAttractor hψ hr`, the closure of `ifsPointOrbit ψ x`
coincides with `iifsAttractor hψ hr`. -/
theorem closure_ifsPointOrbit_eq_iifsAttractor
    {Θ X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Nonempty Θ]
    {r : ℝ≥0} {ψ : Θ → X → X} (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ)
    {x : X} (hx : x ∈ iifsAttractor hψ hr) :
    closure (ifsPointOrbit ψ x) = (iifsAttractor hψ hr : Set X) := by
  rw [ifsPointOrbit_eq, ← ClosedBoundeds.coe_singleton x]
  exact closure_ifsOrbit_eq_iifsAttractor hψ hr (by simpa using hx)

/-- Boundedness of the IFS orbit `Dynamics.ifsOrbit ψ (B : Set X)` for any bounded hyperbolic
IIFS and any `B : ClosedBoundeds X`. -/
theorem isBounded_ifsOrbit
    {Θ X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Nonempty Θ]
    {r : ℝ≥0} {ψ : Θ → X → X} (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ)
    (B : ClosedBoundeds X) : Bornology.IsBounded (ifsOrbit ψ (B : Set X)) := by
  let A := iifsAttractor hψ hr
  obtain ⟨a₀, ha₀⟩ := A.nonempty
  obtain ⟨R, hR⟩ := A.isBounded.subset_closedBall a₀
  let C : ℝ := 1 / (1 - (r : ℝ)) * dist B (closedBoundedHutchinsonOp ψ hψ B)
  refine (isBounded_closedBall (x := a₀) (r := C + 1 + R)).subset fun y hy ↦ ?_
  rw [ifsOrbit_eq_iUnion_iterate_closedBoundedHutchinsonOp hψ B] at hy
  rcases mem_iUnion.mp hy with ⟨n, hyn⟩
  have hdist_le : dist ((closedBoundedHutchinsonOp ψ hψ)^[n] B) A ≤ C :=
    (dist_iterate_closedBoundedHutchinsonOp_le hψ hr B n).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_one₀ r.coe_nonneg hr.lt_one.le)
        (sub_nonneg.mpr hr.lt_one.le)) dist_nonneg)
  have hlt : dist ((closedBoundedHutchinsonOp ψ hψ)^[n] B) A < C + 1 := by linarith
  rw [ClosedBoundeds.dist_eq] at hlt
  obtain ⟨a, haA, hya⟩ := exists_dist_lt_of_hausdorffDist_lt hyn hlt
    (((closedBoundedHutchinsonOp ψ hψ)^[n] B).hausdorffEDist_ne_top A)
  rw [mem_closedBall]
  exact (dist_triangle y a a₀).trans (by linarith [mem_closedBall.mp (hR haA)])

end IteratedOperatorAndOrbit

section CanonicalProjection

open Set Filter Metric
open scoped NNReal Topology

variable {Θ X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Nonempty Θ]
variable {r : ℝ≥0} {ψ : Θ → X → X}

private lemma closure_wordMap_seqRestrict_antitone (hψ : IsBoundedIFS ψ)
    (hr : IsHyperbolicIFSWith r ψ) (α : ℕ → Θ) :
    Antitone (fun n : ℕ ↦
      closure (wordMap ψ (seqRestrict α n) '' (iifsAttractor hψ hr : Set X))) := by
  refine antitone_nat_of_succ_le fun n ↦ closure_mono ?_
  exact ifsCell_seqRestrict_antitone (fun θ ↦ by
    have h := image_subset_closedBoundedHutchinsonOp ψ hψ (iifsAttractor hψ hr) θ
    rwa [closedBoundedHutchinsonOp_iifsAttractor hψ hr] at h) α (Nat.le_succ n)

/-- Existence and uniqueness of the point in the nested intersection
`⋂ n, closure (wordMap ψ (seqRestrict α n) '' iifsAttractor hψ hr)`. -/
theorem existsUnique_mem_iInter_closure_wordMap_iifsAttractor (hψ : IsBoundedIFS ψ)
    (hr : IsHyperbolicIFSWith r ψ) (α : ℕ → Θ) :
    ∃! p : X, ∀ n : ℕ,
      p ∈ closure (wordMap ψ (seqRestrict α n) '' (iifsAttractor hψ hr : Set X)) := by
  let K : ℕ → Set X :=
    fun n ↦ closure (wordMap ψ (seqRestrict α n) '' (iifsAttractor hψ hr : Set X))
  have hanti : Antitone K := closure_wordMap_seqRestrict_antitone hψ hr α
  have hne : ∀ n, (K n).Nonempty := fun n ↦
    ((iifsAttractor hψ hr).nonempty.image _).closure
  have hcl : ∀ n, IsClosed (K n) := fun _ ↦ isClosed_closure
  have hbdd0 : Bornology.IsBounded (K 0) := by
    simpa [K] using (iifsAttractor hψ hr).isBounded
  have hdiam_le : ∀ n : ℕ, diam (K n) ≤ (r : ℝ) ^ n * diam (iifsAttractor hψ hr : Set X) :=
    fun n ↦ by
      dsimp [K]
      rw [Metric.diam_closure]
      simpa [ifsCell_def, length_seqRestrict] using
        diam_ifsCell_le hr (iifsAttractor hψ hr).isBounded (seqRestrict α n)
  have hdiam : Tendsto (fun n ↦ diam (K n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ diam_nonneg) hdiam_le ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
      (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const (diam (iifsAttractor hψ hr : Set X))
  obtain ⟨p, hp⟩ := nonempty_iInter_of_antitone_isClosed_isBounded hanti hne hcl hbdd0 hdiam
  have hp_mem : ∀ n, p ∈ K n := mem_iInter.mp hp
  refine ⟨p, hp_mem, fun q hq ↦ ?_⟩
  refine dist_le_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hdiam
    (Eventually.of_forall fun n ↦ ?_))
  exact dist_le_diam_of_mem (hbdd0.subset (hanti (Nat.zero_le n))) (hq n) (hp_mem n)

/-- Canonical symbolic projection $\pi : (\mathbb{N} \to \Theta) \to X$ of a bounded hyperbolic
infinite iterated function system `ψ` onto its closed-bounded attractor `iifsAttractor hψ hr`. -/
noncomputable def iifsProject (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ)
    (α : ℕ → Θ) : X :=
  (existsUnique_mem_iInter_closure_wordMap_iifsAttractor hψ hr α).choose

/-- Definitional unfolding for `Dynamics.iifsProject`. -/
lemma iifsProject_def (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) (α : ℕ → Θ) :
    iifsProject hψ hr α =
      (existsUnique_mem_iInter_closure_wordMap_iifsAttractor hψ hr α).choose :=
  rfl

/-- `Dynamics.iifsProject hψ hr α` lies in each closed cylinder image
`closure (wordMap ψ (seqRestrict α n) '' (iifsAttractor hψ hr : Set X))`. -/
theorem iifsProject_mem_closure_wordMap_iifsAttractor (hψ : IsBoundedIFS ψ)
    (hr : IsHyperbolicIFSWith r ψ) (α : ℕ → Θ) (n : ℕ) :
    iifsProject hψ hr α ∈
      closure (wordMap ψ (seqRestrict α n) '' (iifsAttractor hψ hr : Set X)) :=
  (existsUnique_mem_iInter_closure_wordMap_iifsAttractor hψ hr α).choose_spec.1 n

/-- Nested closed-image singleton characterization: the intersection of the closures of the
cylinder images of `iifsAttractor hψ hr` along `α` equals `{iifsProject hψ hr α}`. -/
theorem iInter_closure_wordMap_iifsAttractor (hψ : IsBoundedIFS ψ)
    (hr : IsHyperbolicIFSWith r ψ) (α : ℕ → Θ) :
    (⋂ n : ℕ, closure (wordMap ψ (seqRestrict α n) '' (iifsAttractor hψ hr : Set X))) =
      {iifsProject hψ hr α} := by
  ext y
  simp only [mem_iInter, mem_singleton_iff]
  exact ⟨fun hy ↦ (existsUnique_mem_iInter_closure_wordMap_iifsAttractor hψ hr α).choose_spec.2
    y hy, fun hy n ↦ hy ▸ iifsProject_mem_closure_wordMap_iifsAttractor hψ hr α n⟩

/-- Uniqueness characterization of `Dynamics.iifsProject` via the nested closed-image
intersection. -/
theorem eq_iifsProject_of_forall_mem_closure_wordMap (hψ : IsBoundedIFS ψ)
    (hr : IsHyperbolicIFSWith r ψ) {α : ℕ → Θ} {p : X}
    (hp : ∀ n : ℕ, p ∈ closure (wordMap ψ (seqRestrict α n) '' (iifsAttractor hψ hr : Set X))) :
    p = iifsProject hψ hr α :=
  (existsUnique_mem_iInter_closure_wordMap_iifsAttractor hψ hr α).choose_spec.2 p hp

/-- Every projected point `Dynamics.iifsProject hψ hr α` belongs to `iifsAttractor hψ hr`. -/
theorem iifsProject_mem_iifsAttractor (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ)
    (α : ℕ → Θ) : iifsProject hψ hr α ∈ (iifsAttractor hψ hr : Set X) := by
  have h0 := iifsProject_mem_closure_wordMap_iifsAttractor hψ hr α 0
  simpa [(iifsAttractor hψ hr).isClosed.closure_eq] using h0

/-- Shift-prepend equivariance: `iifsProject hψ hr (seqPrepend θ α) = ψ θ (iifsProject hψ hr α)`.
-/
@[simp, grind =]
theorem iifsProject_seqPrepend (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ)
    (θ : Θ) (α : ℕ → Θ) :
    iifsProject hψ hr (seqPrepend θ α) = ψ θ (iifsProject hψ hr α) := by
  symm
  refine eq_iifsProject_of_forall_mem_closure_wordMap hψ hr fun n ↦ ?_
  cases n with
  | zero =>
    rw [seqRestrict_zero, wordMap_nil, image_id, (iifsAttractor hψ hr).isClosed.closure_eq]
    have hsub := image_subset_closedBoundedHutchinsonOp ψ hψ (iifsAttractor hψ hr) θ
    rw [closedBoundedHutchinsonOp_iifsAttractor hψ hr] at hsub
    exact hsub ⟨iifsProject hψ hr α, iifsProject_mem_iifsAttractor hψ hr α, rfl⟩
  | succ n =>
    rw [seqRestrict_seqPrepend_succ, wordMap_cons, image_comp]
    exact image_closure_subset_closure_image (hr.continuous θ)
      ⟨iifsProject hψ hr α, iifsProject_mem_closure_wordMap_iifsAttractor hψ hr α n, rfl⟩

/-- Finite-word equivariance:
`iifsProject hψ hr (seqAppendWord w α) = wordMap ψ w (iifsProject hψ hr α)`. -/
@[simp, grind =]
theorem iifsProject_seqAppendWord (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ)
    (w : Word Θ) (α : ℕ → Θ) :
    iifsProject hψ hr (seqAppendWord w α) = wordMap ψ w (iifsProject hψ hr α) := by
  induction w with
  | nil => rfl
  | cons θ w ih => simp [ih]

/-- Prefix-shift factorization:
`iifsProject hψ hr α = wordMap ψ (seqRestrict α n) (iifsProject hψ hr (seqShift^[n] α))`. -/
theorem iifsProject_eq_wordMap_seqShift (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ)
    (α : ℕ → Θ) (n : ℕ) :
    iifsProject hψ hr α = wordMap ψ (seqRestrict α n) (iifsProject hψ hr (seqShift^[n] α)) := by
  conv_lhs => rw [← seqAppendWord_seqRestrict_seqShift α n, iifsProject_seqAppendWord]

/-- Pointwise geometric distance bound to `Dynamics.iifsProject`:
`dist (wordMap ψ (seqRestrict α n) x) (iifsProject hψ hr α) ≤
  (r : ℝ) ^ n * dist x (iifsProject hψ hr (seqShift^[n] α))`. -/
theorem dist_wordMap_seqRestrict_iifsProject_le (hψ : IsBoundedIFS ψ)
    (hr : IsHyperbolicIFSWith r ψ) (x : X) (α : ℕ → Θ) (n : ℕ) :
    dist (wordMap ψ (seqRestrict α n) x) (iifsProject hψ hr α) ≤
      (r : ℝ) ^ n * dist x (iifsProject hψ hr (seqShift^[n] α)) := by
  rw [iifsProject_eq_wordMap_seqShift hψ hr α n]
  simpa [length_seqRestrict, NNReal.coe_pow] using
    (lipschitzWith_wordMap hr.lipschitzWith (seqRestrict α n)).dist_le_mul x
      (iifsProject hψ hr (seqShift^[n] α))

/-- Uniform bounded-set geometric error bound: for any bounded set $B \subseteq X$ and $x \in B$,
`dist (wordMap ψ (seqRestrict α n) x) (iifsProject hψ hr α) ≤
  (r : ℝ) ^ n * diam (B ∪ iifsAttractor hψ hr)`. -/
theorem dist_wordMap_seqRestrict_iifsProject_le_of_mem (hψ : IsBoundedIFS ψ)
    (hr : IsHyperbolicIFSWith r ψ) {B : Set X} (hB : Bornology.IsBounded B)
    {x : X} (hx : x ∈ B) (α : ℕ → Θ) (n : ℕ) :
    dist (wordMap ψ (seqRestrict α n) x) (iifsProject hψ hr α) ≤
      (r : ℝ) ^ n * diam (B ∪ (iifsAttractor hψ hr : Set X)) := by
  refine (dist_wordMap_seqRestrict_iifsProject_le hψ hr x α n).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg r.coe_nonneg n)
  exact dist_le_diam_of_mem (hB.union (iifsAttractor hψ hr).isBounded)
    (subset_union_left hx) (subset_union_right (iifsProject_mem_iifsAttractor hψ hr _))

/-- Uniform convergence of `wordMap ψ (seqRestrict α n) x` to `iifsProject hψ hr α` jointly over
all `α : ℕ → Θ` and all `x` in any bounded subset `B ⊆ X`. -/
theorem tendstoUniformlyOn_wordMap_seqRestrict_iifsProject (hψ : IsBoundedIFS ψ)
    (hr : IsHyperbolicIFSWith r ψ) {B : Set X} (hB : Bornology.IsBounded B) :
    TendstoUniformlyOn
      (fun (n : ℕ) (p : (ℕ → Θ) × X) ↦ wordMap ψ (seqRestrict p.1 n) p.2)
      (fun p ↦ iifsProject hψ hr p.1) atTop (Set.univ ×ˢ B) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Tendsto
      (fun n : ℕ ↦ (r : ℝ) ^ n * diam (B ∪ (iifsAttractor hψ hr : Set X))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
      (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const (diam (B ∪ (iifsAttractor hψ hr : Set X)))
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨N, fun n hn p hp ↦ ?_⟩
  rw [dist_comm]
  exact (dist_wordMap_seqRestrict_iifsProject_le_of_mem hψ hr hB hp.2 p.1 n).trans_lt (hN n hn)

/-- Uniform convergence of `wordMap ψ (seqRestrict α n) x` to the constant `iifsProject hψ hr α`
on every bounded subset `B ⊆ X`. -/
theorem tendstoUniformlyOn_wordMap_seqRestrict_const (hψ : IsBoundedIFS ψ)
    (hr : IsHyperbolicIFSWith r ψ) {B : Set X} (hB : Bornology.IsBounded B) (α : ℕ → Θ) :
    TendstoUniformlyOn (fun (n : ℕ) (x : X) ↦ wordMap ψ (seqRestrict α n) x)
      (fun _ ↦ iifsProject hψ hr α) atTop B := by
  have h := (tendstoUniformlyOn_wordMap_seqRestrict_iifsProject hψ hr hB).comp
    (fun x : X ↦ (α, x))
  refine h.mono fun x hx ↦ ⟨mem_univ α, hx⟩

/-- Pointwise convergence `wordMap ψ (seqRestrict α n) x → iifsProject hψ hr α` for every
`x : X` and `α : ℕ → Θ`, independently of the starting point `x`. -/
theorem tendsto_wordMap_seqRestrict_iifsProject (hψ : IsBoundedIFS ψ)
    (hr : IsHyperbolicIFSWith r ψ) (x : X) (α : ℕ → Θ) :
    Tendsto (fun n : ℕ ↦ wordMap ψ (seqRestrict α n) x) atTop (𝓝 (iifsProject hψ hr α)) :=
  (tendstoUniformlyOn_wordMap_seqRestrict_const hψ hr Bornology.isBounded_singleton α).tendsto_at
    (mem_singleton x)

/-- Uniqueness of the limit of `wordMap ψ (seqRestrict α n) x`. -/
theorem eq_iifsProject_of_tendsto_wordMap (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ)
    {x p : X} {α : ℕ → Θ}
    (hp : Tendsto (fun n : ℕ ↦ wordMap ψ (seqRestrict α n) x) atTop (𝓝 p)) :
    p = iifsProject hψ hr α :=
  tendsto_nhds_unique hp (tendsto_wordMap_seqRestrict_iifsProject hψ hr x α)

/-- Independence of `Dynamics.iifsProject` from the chosen contraction factor `r < 1`. -/
theorem iifsProject_eq {r₁ r₂ : ℝ≥0} (hψ : IsBoundedIFS ψ)
    (hr₁ : IsHyperbolicIFSWith r₁ ψ) (hr₂ : IsHyperbolicIFSWith r₂ ψ) :
    iifsProject hψ hr₁ = iifsProject hψ hr₂ := by
  funext α
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact eq_iifsProject_of_tendsto_wordMap hψ hr₂
    (tendsto_wordMap_seqRestrict_iifsProject hψ hr₁ x₀ α)

/-- Density of the symbolic projection range in the closed-bounded attractor:
`closure (Set.range (iifsProject hψ hr)) = (iifsAttractor hψ hr : Set X)`. -/
theorem closure_range_iifsProject (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) :
    closure (Set.range (iifsProject hψ hr)) = (iifsAttractor hψ hr : Set X) := by
  have hsubA : closure (Set.range (iifsProject hψ hr)) ⊆ (iifsAttractor hψ hr : Set X) :=
    closure_minimal (range_subset_iff.mpr (iifsProject_mem_iifsAttractor hψ hr))
      (iifsAttractor hψ hr).isClosed
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  let C : ClosedBoundeds X := ⟨closure (Set.range (iifsProject hψ hr)),
    isClosedBounded_iff.mpr ⟨⟨iifsProject hψ hr (fun _ ↦ θ₀), subset_closure (mem_range_self _)⟩,
      isClosed_closure, (iifsAttractor hψ hr).isBounded.subset hsubA⟩⟩
  have hfix : closedBoundedHutchinsonOp ψ hψ C = C := by
    refine ClosedBoundeds.coe_injective ?_
    rw [coe_closedBoundedHutchinsonOp, ClosedBoundeds.coe_mk]
    refine Subset.antisymm ?_ ?_
    · refine closure_minimal (iUnion_subset fun θ ↦ ?_) isClosed_closure
      refine (image_closure_subset_closure_image (hψ.continuous θ)).trans (closure_mono ?_)
      rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
      exact ⟨seqPrepend θ α, iifsProject_seqPrepend hψ hr θ α⟩
    · refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨α, rfl⟩
      refine subset_closure (mem_iUnion.mpr ⟨α 0, iifsProject hψ hr (seqShift α), ?_, ?_⟩)
      · exact subset_closure (mem_range_self _)
      · rw [← iifsProject_seqPrepend hψ hr (α 0) (seqShift α), seqPrepend_zero_seqShift]
  exact congrArg SetLike.coe (eq_iifsAttractor_of_fixed hψ hr hfix)

end CanonicalProjection

section ProjectionContinuityAndCompatibility

open Set Filter Metric
open scoped NNReal Topology

variable {Θ X : Type*}

/-- Prefix equality `seqRestrict α n = seqRestrict β n` holds if and only if
`β ∈ PiNat.cylinder α n`. -/
lemma seqRestrict_eq_iff_mem_cylinder (α β : ℕ → Θ) (n : ℕ) :
    seqRestrict α n = seqRestrict β n ↔ β ∈ PiNat.cylinder α n := by
  rw [PiNat.mem_cylinder_iff]
  induction n generalizing α β with
  | zero => simp [seqRestrict_zero]
  | succ n ih =>
    rw [seqRestrict_succ, seqRestrict_succ, List.cons.injEq, ih (seqShift α) (seqShift β)]
    constructor
    · rintro ⟨h0, htail⟩ i hi
      cases i with
      | zero => exact h0.symm
      | succ i => exact htail i (Nat.succ_lt_succ_iff.mp hi)
    · intro h
      refine ⟨(h 0 (Nat.zero_lt_succ n)).symm, fun i hi ↦ ?_⟩
      exact h (i + 1) (Nat.succ_lt_succ hi)

variable [MetricSpace X] [CompleteSpace X] [Nonempty X] [Nonempty Θ]
variable {r : ℝ≥0} {ψ : Θ → X → X}

/-- Quantitative prefix contraction bound for `Dynamics.iifsProject`:
agreement on the length-$n$ prefix `seqRestrict α n = seqRestrict β n` forces
`dist (iifsProject hψ hr α) (iifsProject hψ hr β) ≤ (r : ℝ) ^ n * diam (iifsAttractor hψ hr)`. -/
theorem dist_iifsProject_le_of_seqRestrict_eq (hψ : IsBoundedIFS ψ)
    (hr : IsHyperbolicIFSWith r ψ) {α β : ℕ → Θ} {n : ℕ}
    (hαβ : seqRestrict α n = seqRestrict β n) :
    dist (iifsProject hψ hr α) (iifsProject hψ hr β) ≤
      (r : ℝ) ^ n * diam (iifsAttractor hψ hr : Set X) := by
  rw [iifsProject_eq_wordMap_seqShift hψ hr α n, iifsProject_eq_wordMap_seqShift hψ hr β n, hαβ]
  refine ((lipschitzWith_wordMap hr.lipschitzWith (seqRestrict β n)).dist_le_mul _ _).trans ?_
  rw [length_seqRestrict, NNReal.coe_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg r.coe_nonneg n)
  exact dist_le_diam_of_mem (iifsAttractor hψ hr).isBounded
    (iifsProject_mem_iifsAttractor hψ hr _) (iifsProject_mem_iifsAttractor hψ hr _)

/-- Cylinder-neighborhood distance bound for `Dynamics.iifsProject`. -/
theorem dist_iifsProject_le_of_mem_cylinder (hψ : IsBoundedIFS ψ)
    (hr : IsHyperbolicIFSWith r ψ) {α β : ℕ → Θ} {n : ℕ} (hαβ : β ∈ PiNat.cylinder α n) :
    dist (iifsProject hψ hr α) (iifsProject hψ hr β) ≤
      (r : ℝ) ^ n * diam (iifsAttractor hψ hr : Set X) :=
  dist_iifsProject_le_of_seqRestrict_eq hψ hr
    ((seqRestrict_eq_iff_mem_cylinder α β n).mpr hαβ)

/-- Exact first-difference exponential distance bound for `Dynamics.iifsProject`. -/
theorem dist_iifsProject_le_pow_firstDiff (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ)
    (α β : ℕ → Θ) :
    dist (iifsProject hψ hr α) (iifsProject hψ hr β) ≤
      (r : ℝ) ^ PiNat.firstDiff α β * diam (iifsAttractor hψ hr : Set X) :=
  dist_iifsProject_le_of_mem_cylinder hψ hr
    ((PiNat.mem_cylinder_comm β α _).mp (PiNat.mem_cylinder_firstDiff α β))

/-- Continuity of `Dynamics.iifsProject hψ hr` on `ℕ → Θ` equipped with `PiNat.metricSpace`
(whose topology is the product topology for discrete `Θ`). -/
theorem continuous_iifsProject [TopologicalSpace Θ] [DiscreteTopology Θ] (hψ : IsBoundedIFS ψ)
    (hr : IsHyperbolicIFSWith r ψ) : Continuous (iifsProject hψ hr) := by
  let _ : MetricSpace (ℕ → Θ) := PiNat.metricSpace
  rw [Metric.continuous_iff]
  intro α ε hε
  have htend : Tendsto (fun n : ℕ ↦ (r : ℝ) ^ n * diam (iifsAttractor hψ hr : Set X))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
      (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const (diam (iifsAttractor hψ hr : Set X))
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨(1 / 2 : ℝ) ^ N, by positivity, fun β hβα ↦ ?_⟩
  have hmem : β ∈ PiNat.cylinder α N := PiNat.mem_cylinder_iff.mpr fun i hi ↦
    (PiNat.apply_eq_of_dist_lt (by simpa [PiNat.dist_comm] using hβα) hi.le).symm
  rw [dist_comm]
  exact (dist_iifsProject_le_of_mem_cylinder hψ hr hmem).trans_lt hN

/-- Continuity of `Dynamics.iifsProject hψ hr` with respect to `PiNat.metricSpace` (using the
discrete topology `⊥` on `Θ`, without requiring a `TopologicalSpace Θ` instance). -/
theorem continuous_iifsProject_piNat (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) :
    @Continuous (ℕ → Θ) X
      (@PiNat.metricSpace (fun _ ↦ Θ) (fun _ ↦ ⊥)
        (fun _ ↦ discreteTopology_bot _)).toUniformSpace.toTopologicalSpace
      _ (iifsProject hψ hr) := by
  let _ : TopologicalSpace Θ := ⊥
  let _ : DiscreteTopology Θ := discreteTopology_bot Θ
  exact continuous_iifsProject hψ hr

/-- Finite-alphabet compatibility: when `[Finite Θ]`, `Dynamics.iifsProject hψ hr` is an
`IsCodingMap` onto the classical Hutchinson–Barnsley attractor `hr.attractor`. -/
theorem isCodingMap_iifsProject_of_finite [Finite Θ] (hψ : IsBoundedIFS ψ)
    (hr : IsHyperbolicIFSWith r ψ) :
    IsCodingMap ψ (hr.attractor : Set X) (iifsProject hψ hr) := by
  let _ : TopologicalSpace Θ := ⊥
  let _ : DiscreteTopology Θ := discreteTopology_bot Θ
  have hcont : Continuous (iifsProject hψ hr) := continuous_iifsProject hψ hr
  have hcomp_range : IsCompact (Set.range (iifsProject hψ hr)) := isCompact_range hcont
  have hA_eq : (iifsAttractor hψ hr : Set X) = (hr.attractor : Set X) := by
    rw [iifsAttractor_eq_toClosedBoundeds_attractor hψ hr,
      TopologicalSpace.NonemptyCompacts.coe_toClosedBoundeds]
  refine ⟨?_, iifsProject_seqPrepend hψ hr, fun α ↦ ?_⟩
  · rw [← hA_eq, ← closure_range_iifsProject hψ hr, hcomp_range.isClosed.closure_eq]
  · rw [← iInter_closure_wordMap_iifsAttractor hψ hr α]
    refine iInter_congr fun n ↦ ?_
    rw [ifsCell_def, ← hA_eq]
    have hcomp_cell :
        IsCompact (wordMap ψ (seqRestrict α n) '' (iifsAttractor hψ hr : Set X)) := by
      rw [hA_eq]
      exact hr.attractor.isCompact.image (continuous_wordMap hψ.continuous _)
    exact hcomp_cell.isClosed.closure_eq.symm

end ProjectionContinuityAndCompatibility

section ConcreteWitnesses

open Set Filter Metric
open scoped Topology

/-- Exact evaluation of `Dynamics.iifsProject` on constant sequences for the countable
`Dynamics.harmonicHalfIIFS`: $\pi(n, n, \dots) = 2 / (n + 1)$. -/
theorem iifsProject_harmonicHalfIIFS_const (n : ℕ) :
    iifsProject isBoundedIFS_harmonicHalfIIFS isHyperbolicIFSWith_harmonicHalfIIFS
      (fun _ : ℕ ↦ n) = 2 / ((n : ℝ) + 1) := by
  have hconst : seqPrepend n (fun _ : ℕ ↦ n) = fun _ : ℕ ↦ n := by
    funext k; cases k <;> rfl
  have hfix := iifsProject_seqPrepend isBoundedIFS_harmonicHalfIIFS
    isHyperbolicIFSWith_harmonicHalfIIFS n (fun _ : ℕ ↦ n)
  rw [hconst, harmonicHalfIIFS_apply] at hfix
  have h2 : iifsProject isBoundedIFS_harmonicHalfIIFS isHyperbolicIFSWith_harmonicHalfIIFS
      (fun _ : ℕ ↦ n) = 2 * (1 / ((n : ℝ) + 1)) := by linarith
  exact h2.trans (mul_one_div 2 ((n : ℝ) + 1))

/-- `0` lies in the closed-bounded attractor of `Dynamics.harmonicHalfIIFS` via
`Dynamics.closure_range_iifsProject`. -/
theorem zero_mem_iifsAttractor_harmonicHalfIIFS :
    (0 : ℝ) ∈ (iifsAttractor isBoundedIFS_harmonicHalfIIFS
      isHyperbolicIFSWith_harmonicHalfIIFS : Set ℝ) := by
  rw [← closure_range_iifsProject isBoundedIFS_harmonicHalfIIFS
    isHyperbolicIFSWith_harmonicHalfIIFS]
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [two_mul, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  exact mem_closure_of_tendsto htend
    (Eventually.of_forall fun n ↦ ⟨fun _ ↦ n, iifsProject_harmonicHalfIIFS_const n⟩)

/-- Separation witness: `0` does not lie in `Set.range (iifsProject ...)` for
`Dynamics.harmonicHalfIIFS`, showing that `closure` in `Dynamics.closure_range_iifsProject` is
essential for infinite alphabets. -/
theorem zero_notMem_range_iifsProject_harmonicHalfIIFS :
    (0 : ℝ) ∉ Set.range (iifsProject isBoundedIFS_harmonicHalfIIFS
      isHyperbolicIFSWith_harmonicHalfIIFS) := by
  rintro ⟨α, hα⟩
  have hnonneg : ∀ w : Word ℕ, 0 ≤ wordMap harmonicHalfIIFS w 0 := fun w ↦ by
    induction w with
    | nil => simp
    | cons m w ih => rw [wordMap_cons, Function.comp_apply, harmonicHalfIIFS_apply]; positivity
  have hlb : ∀ n : ℕ, 1 / ((α 0 : ℝ) + 1) ≤
      wordMap harmonicHalfIIFS (seqRestrict α (n + 1)) 0 := fun n ↦ by
    rw [seqRestrict_succ, wordMap_cons, Function.comp_apply, harmonicHalfIIFS_apply]
    linarith [hnonneg (seqRestrict (seqShift α) n)]
  have hlim : 1 / ((α 0 : ℝ) + 1) ≤ iifsProject isBoundedIFS_harmonicHalfIIFS
      isHyperbolicIFSWith_harmonicHalfIIFS α :=
    ge_of_tendsto ((tendsto_wordMap_seqRestrict_iifsProject isBoundedIFS_harmonicHalfIIFS
      isHyperbolicIFSWith_harmonicHalfIIFS 0 α).comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall hlb)
  rw [hα] at hlim
  linarith [show (0 : ℝ) < 1 / ((α 0 : ℝ) + 1) by positivity]

/-- Explicit non-surjectivity witness: for the countable bounded hyperbolic system
`Dynamics.harmonicHalfIIFS`, `Set.range (iifsProject ...)` is a proper subset of
`iifsAttractor`. -/
theorem range_iifsProject_harmonicHalfIIFS_ne_attractor :
    Set.range (iifsProject isBoundedIFS_harmonicHalfIIFS
      isHyperbolicIFSWith_harmonicHalfIIFS) ≠
      (iifsAttractor isBoundedIFS_harmonicHalfIIFS
        isHyperbolicIFSWith_harmonicHalfIIFS : Set ℝ) := by
  intro h
  have h0 := zero_mem_iifsAttractor_harmonicHalfIIFS
  rw [← h] at h0
  exact zero_notMem_range_iifsProject_harmonicHalfIIFS h0

/-- Sharpness witness for boundedness in `tendsto_wordMap_seqRestrict_iifsProject`: for the
unbounded hyperbolic family `Dynamics.unboundedShiftIFS`, the symbolic trajectory
`n ↦ wordMap unboundedShiftIFS (seqRestrict (fun k ↦ 2 ^ k) n) 0 = n` diverges. -/
theorem not_tendsto_wordMap_seqRestrict_unboundedShiftIFS :
    ¬ ∃ p : ℝ, Tendsto
      (fun n : ℕ ↦ wordMap unboundedShiftIFS (seqRestrict (fun k : ℕ ↦ 2 ^ k) n) 0)
      atTop (𝓝 p) := by
  have hval : ∀ (m : ℕ) (x : ℝ),
      wordMap unboundedShiftIFS (seqRestrict (fun k : ℕ ↦ 2 ^ k) m) x =
        x / (2 : ℝ) ^ m + (m : ℝ) := fun m ↦ by
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [seqRestrict_succ_append, wordMap_append, Function.comp_apply, ih,
        wordMap_singleton, unboundedShiftIFS_apply]
      push_cast; rw [pow_succ]
      have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp; ring
  rintro ⟨p, hp⟩
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop (𝓝 p) :=
    hp.congr fun n ↦ by rw [hval n 0, zero_div, zero_add]
  obtain ⟨N, hN⟩ := exists_nat_gt (p + 1)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hnat 1 one_pos
  have hk := hK (max K N) (le_max_left K N)
  rw [Real.dist_eq, abs_lt] at hk
  have hle : (N : ℝ) ≤ ((max K N : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right K N)
  linarith

end ConcreteWitnesses

end Dynamics
