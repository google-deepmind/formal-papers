module

public import PaperLib.Dynamics.FixedPoints.ANRIndex
public import PaperLib.AlgebraicTopology.ConfigurationSpace.Unordered
public import Mathlib.Topology.Covering.Quotient

import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Schirmer Fixed-Point Index for Continuous Multivalued Maps

Given a topological space `X` and a finite index type `I`, a continuous $n$-valued map is a
continuous map `f : C(X, UnorderedConfigurationSpace X I)` into the coordinate-free unordered
configuration space of `I`-indexed pairwise distinct points in `X`. A point `x : X` is a fixed
point of `f` (`x ∈ UnorderedConfigurationSpace.fixedPoints f`) when `x ∈ (f x).support`.

This module develops the topological fixed-point theory and Schirmer fixed-point index of
continuous multivalued maps in standard Lean axioms:

1. **Fixed-point sets, local ordered branch splittings, submaps, and irreducibility**:
   `UnorderedConfigurationSpace.fixedPoints`, local ordered configuration lifts
   `UnorderedConfigurationSpace.exists_isOpen_ordered_lift_at` via
   `UnorderedConfigurationSpace.isLocalHomeomorph_mk`, closedness and compactness of
   `fixedPoints f`, and the submap and irreducibility predicates (`IsSubmap`, `IsIrreducibleMap`).
2. **Uniform sheet separation and canonical $\delta/2$-selections**:
   uniform positive sheet-gap `UnorderedConfigurationSpace.exists_pos_le_dist_of_ne_mem_support`
   for families `F : C(P, UnorderedConfigurationSpace X I)` over compact parameter spaces `P`,
   together with the open $\delta/2$-selection neighborhood `Dynamics.multivaluedSelectionDomain`
   and continuous canonical branch `Dynamics.multivaluedSelection` (unified across single maps on
   `X` and homotopies on `unitInterval × X`).
3. **Schirmer fixed-point index (`Dynamics.multivaluedFixedPointIndex`) and cover metrizability**:
   defined on compact metric spaces `X` via `Dynamics.anrFixedPointIndex`, proved independent of
   the sheet-gap $\delta$, separating neighborhood, and local branch choice
   (`Dynamics.multivaluedFixedPointIndex_eq_anrFixedPointIndex`), shown to satisfy empty-set
   vanishing, fixed-point existence, binary and finite-partition additivity, submap invariance,
   single-valued agreement on `Unique I`, and slicewise/global homotopy invariance, together with
   deck-group countability and total-space metrizability/ANR inheritance for connected Hausdorff
   regular coverings of compact metric spaces.

## Main declarations

- `Topology.UnorderedConfigurationSpace.fixedPoints`,
  `Topology.UnorderedConfigurationSpace.exists_isOpen_ordered_lift_at`,
  `Topology.UnorderedConfigurationSpace.isClosed_fixedPoints`,
  `Topology.UnorderedConfigurationSpace.isCompact_fixedPoints`,
  `Topology.UnorderedConfigurationSpace.exists_pos_le_dist_of_ne_mem_support`,
  `Topology.UnorderedConfigurationSpace.exists_sheetGap`,
  `Topology.UnorderedConfigurationSpace.IsSubmap`,
  `Topology.UnorderedConfigurationSpace.IsIrreducibleMap`
- `Dynamics.multivaluedSelectionDomain`, `Dynamics.multivaluedSelection`,
  `Dynamics.sheetSelectionDomain`, `Dynamics.sheetSelection`,
  `Dynamics.IsIsolatedFixedPointSubset`
- `Dynamics.multivaluedFixedPointIndex`,
  `Dynamics.multivaluedFixedPointIndex_eq_anrFixedPointIndex`,
  `Dynamics.multivaluedFixedPointIndex_empty`,
  `Dynamics.multivaluedFixedPointIndex_eq_zero_of_eq_empty`,
  `Dynamics.nonempty_of_multivaluedFixedPointIndex_ne_zero`,
  `Dynamics.multivaluedFixedPointIndex_add`,
  `Dynamics.multivaluedFixedPointIndex_biUnion`,
  `Dynamics.multivaluedFixedPointIndex_fixedPoints_eq_sum`,
  `Dynamics.multivaluedFixedPointIndex_eq_of_isSubmap`,
  `Dynamics.multivaluedFixedPointIndex_unique`,
  `Dynamics.isClosed_homotopyFixedPoints`,
  `Dynamics.multivaluedFixedPointIndex_homotopy_slice`,
  `Dynamics.multivaluedFixedPointIndex_fixedPoints_homotopy`,
  `Dynamics.locallyCompactSpace_of_isLocalHomeomorph`,
  `Dynamics.countable_of_isQuotientCoveringMap`,
  `Dynamics.metrizableSpace_of_isQuotientCoveringMap`,
  `Dynamics.isAbsoluteNeighborhoodRetractForMetrizable_of_isQuotientCoveringMap`

## References

* Charlotte Deconinck, Karel Dekimpe, *Nielsen numbers of affine n-valued maps on nilmanifolds*,
  arXiv:2304.04438 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Topology

namespace UnorderedConfigurationSpace

open ContinuousMap Set PaperLib.Topology PaperLib.Topology.UnorderedConfigurationSpace

universe u v w

/-! ### 1. Fixed Points, Local Ordered Branch Splittings, Submaps, and Irreducibility -/

section FixedPointsAndSubmaps

variable {X : Type u} {I : Type v} {J : Type w}

/-- Fixed-point set `{x : X | x ∈ (f x).support}` of `f : X → UnorderedConfigurationSpace X I`. -/
def fixedPoints (f : X → UnorderedConfigurationSpace X I) : Set X :=
  {x : X | x ∈ (f x).support}

theorem fixedPoints_def (f : X → UnorderedConfigurationSpace X I) :
    fixedPoints f = {x : X | x ∈ (f x).support} := rfl

@[simp, grind =]
theorem mem_fixedPoints_iff {f : X → UnorderedConfigurationSpace X I} {x : X} :
    x ∈ fixedPoints f ↔ x ∈ (f x).support := Iff.rfl

@[simp, grind =]
theorem fixedPoints_of_isEmpty [IsEmpty I] (f : X → UnorderedConfigurationSpace X I) :
    fixedPoints f = ∅ := by
  ext x; obtain ⟨q, hq⟩ := mk_surjective (f x); simp [← hq]

/-- Local ordered branch splitting: for Hausdorff `X` and finite `I`, every continuous family
`F : C(P, UnorderedConfigurationSpace X I)` admits around each `p₀ : P` an open neighborhood
`W ⊆ P` and a continuous ordered configuration lift `G : C(W, OrderedConfigurationSpace X I)`
satisfying `mk (G w) = F w.1` for all `w : W`. -/
theorem exists_isOpen_ordered_lift_at {P : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [T2Space X] [Finite I] (F : C(P, UnorderedConfigurationSpace X I)) (p₀ : P) :
    ∃ (W : Set P) (G : C(W, OrderedConfigurationSpace X I)),
      IsOpen W ∧ p₀ ∈ W ∧ ∀ w : W, mk (G w) = F w.val := by
  obtain ⟨q₀, hq₀⟩ := mk_surjective (F p₀)
  obtain ⟨e, hq₀_src, he_eq⟩ := isLocalHomeomorph_mk q₀
  have hFp₀_tgt : F p₀ ∈ e.target := by rw [← hq₀, he_eq]; exact e.map_source hq₀_src
  refine ⟨F ⁻¹' e.target,
    ⟨fun w ↦ e.symm (F w.val),
      e.continuousOn_symm.comp_continuous
          (F.continuous.comp continuous_subtypeVal) fun w ↦ w.property⟩,
    e.open_target.preimage F.continuous, hFp₀_tgt, fun w ↦ ?_⟩
  rw [he_eq]; exact e.right_inv w.property

/-- Over a Hausdorff space `X` and finite index type `I`, `fixedPoints f` is closed in `X`. -/
theorem isClosed_fixedPoints [TopologicalSpace X] [T2Space X] [Finite I]
    (f : C(X, UnorderedConfigurationSpace X I)) : IsClosed (fixedPoints f) := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr fun x₀ hx₀ ↦ ?_
  obtain ⟨W, G, hW_open, hx₀W, hG⟩ := exists_isOpen_ordered_lift_at f x₀
  have hne : ∀ i : I, G ⟨x₀, hx₀W⟩ i ≠ x₀ := fun i hEq ↦ hx₀ <| by
    rw [mem_fixedPoints_iff, ← hG ⟨x₀, hx₀W⟩, mem_support_mk]; exact ⟨i, hEq⟩
  let V_sub : Set W := ⋂ i : I, {w : W | G w i ≠ w.val}
  have hV_sub_open : IsOpen V_sub := isOpen_iInter_of_finite fun i ↦
    isOpen_ne_fun ((OrderedConfigurationSpace.continuous_eval i).comp G.continuous)
      continuous_subtypeVal
  refine ⟨Subtype.val '' V_sub, ?_, hW_open.isOpenMap_subtypeVal _ hV_sub_open,
    ⟨⟨x₀, hx₀W⟩, mem_iInter.mpr hne, rfl⟩⟩
  rintro x ⟨w, hwV, rfl⟩ hfix
  rw [mem_fixedPoints_iff, ← hG w, mem_support_mk] at hfix
  obtain ⟨i, hi⟩ := hfix
  exact mem_iInter.mp hwV i hi

/-- Over a compact Hausdorff space `X` and finite index type `I`, `fixedPoints f` is compact. -/
theorem isCompact_fixedPoints [TopologicalSpace X] [T2Space X] [CompactSpace X] [Finite I]
    (f : C(X, UnorderedConfigurationSpace X I)) : IsCompact (fixedPoints f) :=
  (isClosed_fixedPoints f).isCompact

/-- A continuous multivalued map `g` is a *submap* of `f` if `(g x).support ⊆ (f x).support`
pointwise on `X`. -/
def IsSubmap [TopologicalSpace X] (g : C(X, UnorderedConfigurationSpace X J))
    (f : C(X, UnorderedConfigurationSpace X I)) : Prop :=
  ∀ x : X, (g x).support ⊆ (f x).support

theorem isSubmap_def [TopologicalSpace X] (g : C(X, UnorderedConfigurationSpace X J))
    (f : C(X, UnorderedConfigurationSpace X I)) :
    IsSubmap g f = ∀ x : X, (g x).support ⊆ (f x).support := rfl

@[simp, grind =]
theorem isSubmap_iff [TopologicalSpace X] {g : C(X, UnorderedConfigurationSpace X J)}
    {f : C(X, UnorderedConfigurationSpace X I)} :
    IsSubmap g f ↔ ∀ x : X, (g x).support ⊆ (f x).support := Iff.rfl

theorem IsSubmap.fixedPoints_subset [TopologicalSpace X]
    {g : C(X, UnorderedConfigurationSpace X J)} {f : C(X, UnorderedConfigurationSpace X I)}
    (h : IsSubmap g f) : fixedPoints g ⊆ fixedPoints f := fun x hx ↦ h x hx

/-- A continuous multivalued map `f : C(X, UnorderedConfigurationSpace X I)` is *irreducible*
if `I` is nonempty and `f` admits no nonempty finite proper submap. -/
def IsIrreducibleMap [TopologicalSpace X] (f : C(X, UnorderedConfigurationSpace X I)) : Prop :=
  Nonempty I ∧ ∀ (K : Type v) [Finite K] [Nonempty K],
    Nat.card K < Nat.card I → ∀ g : C(X, UnorderedConfigurationSpace X K), ¬ IsSubmap g f

theorem isIrreducibleMap_def [TopologicalSpace X] (f : C(X, UnorderedConfigurationSpace X I)) :
    IsIrreducibleMap f = (Nonempty I ∧ ∀ (K : Type v) [Finite K] [Nonempty K],
      Nat.card K < Nat.card I → ∀ g : C(X, UnorderedConfigurationSpace X K), ¬ IsSubmap g f) := rfl

theorem isIrreducibleMap_iff [TopologicalSpace X] {f : C(X, UnorderedConfigurationSpace X I)} :
    IsIrreducibleMap f ↔ Nonempty I ∧ ∀ (K : Type v) [Finite K] [Nonempty K],
      Nat.card K < Nat.card I → ∀ g : C(X, UnorderedConfigurationSpace X K), ¬ IsSubmap g f :=
  Iff.rfl

/-- Universe-polymorphic elimination of `IsIrreducibleMap` against submaps indexed in `Type w`. -/
theorem IsIrreducibleMap.not_isSubmap [TopologicalSpace X]
    {f : C(X, UnorderedConfigurationSpace X I)} (hf : IsIrreducibleMap f)
    [Finite J] [Nonempty J] (hcard : Nat.card J < Nat.card I)
    (g : C(X, UnorderedConfigurationSpace X J)) : ¬ IsSubmap g f := by
  let e : ULift.{v} (Fin (Nat.card J)) ≃ J := Equiv.ulift.trans (Finite.equivFin J).symm
  have _ : Nonempty (ULift.{v} (Fin (Nat.card J))) := ⟨e.symm (Classical.arbitrary J)⟩
  have hcard' : Nat.card (ULift.{v} (Fin (Nat.card J))) < Nat.card I :=
    (Nat.card_congr e).trans_lt hcard
  let re : C(UnorderedConfigurationSpace X J,
      UnorderedConfigurationSpace X (ULift.{v} (Fin (Nat.card J)))) :=
    ⟨reindexHomeomorph e, (reindexHomeomorph e).continuous⟩
  intro hsub
  exact hf.2 (ULift.{v} (Fin (Nat.card J))) hcard' (re.comp g) fun x ↦ by
    simpa [re] using hsub x

end FixedPointsAndSubmaps

/-! ### 2. Uniform Sheet-Gap Lemma over Compact Parameter Spaces -/

section SheetGap

private lemma continuous_finset_inf'_of_continuous {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {φ : ι → α → ℝ} (hφ : ∀ i ∈ s, Continuous (φ i)) :
    Continuous (fun a : α ↦ s.inf' hs (fun i ↦ φ i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hφ i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    have hi : Continuous (φ i) := hφ i (Finset.mem_cons_self i t)
    have ht : Continuous (fun a : α ↦ t.inf' hne (fun j ↦ φ j a)) :=
      ih fun j hj ↦ hφ j (Finset.mem_cons_of_mem hj)
    have hEq : (fun a : α ↦ (Finset.cons i t hit).inf' (Finset.cons_nonempty hit)
        (fun j ↦ φ j a)) = fun a ↦ min (φ i a) (t.inf' hne (fun j ↦ φ j a)) :=
      funext fun _ ↦ Finset.inf'_cons _ _
    rw [hEq]; exact hi.min ht

private noncomputable def minPairwiseDistOrd {X : Type*} [MetricSpace X] {I : Type*}
    [Fintype I] [DecidableEq I] (h : ∃ ij : I × I, ij.1 ≠ ij.2)
    (q : OrderedConfigurationSpace X I) : ℝ :=
  let s : Finset (I × I) := Finset.univ.filter fun ij : I × I ↦ ij.1 ≠ ij.2
  have hs : s.Nonempty := let ⟨ij, hij⟩ := h; ⟨ij, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  s.inf' hs fun ij ↦ dist (q ij.1) (q ij.2)

private lemma minPairwiseDistOrd_le_perm_smul {X : Type*} [MetricSpace X] {I : Type*}
    [Fintype I] [DecidableEq I] (h : ∃ ij : I × I, ij.1 ≠ ij.2) (σ : Equiv.Perm I)
    (q : OrderedConfigurationSpace X I) :
    minPairwiseDistOrd h q ≤ minPairwiseDistOrd h (σ • q) := by
  unfold minPairwiseDistOrd
  set s : Finset (I × I) := Finset.univ.filter fun ij : I × I ↦ ij.1 ≠ ij.2
  have hs : s.Nonempty := let ⟨ij, hij⟩ := h; ⟨ij, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  refine Finset.le_inf' hs _ fun ij hij ↦ ?_
  have hij' : (σ⁻¹ ij.1, σ⁻¹ ij.2) ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ⁻¹.injective.ne (Finset.mem_filter.mp hij).2⟩
  have hle := Finset.inf'_le (f := fun ab : I × I ↦ dist (q ab.1) (q ab.2)) hij'
  rw [OrderedConfigurationSpace.perm_smul_apply, OrderedConfigurationSpace.perm_smul_apply]
  exact hle

private lemma minPairwiseDistOrd_perm_smul {X : Type*} [MetricSpace X] {I : Type*}
    [Fintype I] [DecidableEq I] (h : ∃ ij : I × I, ij.1 ≠ ij.2) (σ : Equiv.Perm I)
    (q : OrderedConfigurationSpace X I) :
    minPairwiseDistOrd h (σ • q) = minPairwiseDistOrd h q :=
  le_antisymm (by simpa using minPairwiseDistOrd_le_perm_smul h σ⁻¹ (σ • q))
    (minPairwiseDistOrd_le_perm_smul h σ q)

/-- **Uniform sheet-gap lemma**: for any compact space `P`, metric space `X`, finite index type
`I`, and continuous family `F : C(P, UnorderedConfigurationSpace X I)`, there exists `δ > 0` such
that `δ ≤ dist u v` for all `p : P` and all distinct points `u, v ∈ (F p).support`. -/
theorem exists_pos_le_dist_of_ne_mem_support {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {X : Type*} [MetricSpace X] {I : Type*} [Finite I]
    (F : C(P, UnorderedConfigurationSpace X I)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : P, ∀ u ∈ (F p).support, ∀ v ∈ (F p).support, u ≠ v → δ ≤ dist u v := by
  classical
  cases nonempty_fintype I
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨1, zero_lt_one, fun p ↦ isEmptyElim p⟩
  rcases subsingleton_or_nontrivial I with hI | hI
  · refine ⟨1, zero_lt_one, fun p u hu v hv huv ↦ ?_⟩
    obtain ⟨q, hq⟩ := mk_surjective (F p)
    rw [← hq, mem_support_mk] at hu hv
    obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
    exact False.elim (huv (congrArg q (Subsingleton.elim i j)))
  · have hpair : ∃ ij : I × I, ij.1 ≠ ij.2 := let ⟨i, j, hij⟩ := exists_pair_ne I; ⟨(i, j), hij⟩
    let s : Finset (I × I) := Finset.univ.filter fun ij : I × I ↦ ij.1 ≠ ij.2
    have hs : s.Nonempty :=
      let ⟨ij, hij⟩ := hpair; ⟨ij, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
    let gap : UnorderedConfigurationSpace X I → ℝ :=
      UnorderedConfigurationSpace.lift (minPairwiseDistOrd hpair)
        (minPairwiseDistOrd_perm_smul hpair)
    have hgap_mk : gap ∘ mk = minPairwiseDistOrd hpair :=
      funext fun q ↦ UnorderedConfigurationSpace.lift_mk _ _ q
    have hgap_cont : Continuous gap := continuous_iff_comp_mk.mpr <| by
      rw [hgap_mk]
      exact continuous_finset_inf'_of_continuous hs fun ij _ ↦
        Continuous.dist (OrderedConfigurationSpace.continuous_eval ij.1)
          (OrderedConfigurationSpace.continuous_eval ij.2)
    have hgap_pos : ∀ c : UnorderedConfigurationSpace X I, 0 < gap c := fun c ↦ by
      obtain ⟨q, rfl⟩ := mk_surjective c
      dsimp only [gap]; rw [UnorderedConfigurationSpace.lift_mk]
      exact (Finset.lt_inf'_iff hs).mpr fun ij hij ↦
        dist_pos.mpr (q.injective.ne (Finset.mem_filter.mp hij).2)
    have hgap_le : ∀ (c : UnorderedConfigurationSpace X I),
        ∀ u ∈ c.support, ∀ v ∈ c.support, u ≠ v → gap c ≤ dist u v := fun c u hu v hv huv ↦ by
      obtain ⟨q, rfl⟩ := mk_surjective c
      dsimp only [gap]; rw [UnorderedConfigurationSpace.lift_mk]
      obtain ⟨i, rfl⟩ := mem_support_mk.mp hu
      obtain ⟨j, rfl⟩ := mem_support_mk.mp hv
      have hij : (i, j) ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ huv (congrArg q h)⟩
      exact Finset.inf'_le (f := fun ab : I × I ↦ dist (q ab.1) (q ab.2)) hij
    obtain ⟨p₀, _, hp₀_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (hgap_cont.comp F.continuous).continuousOn
    exact ⟨gap (F p₀), hgap_pos (F p₀),
      fun p u hu v hv huv ↦ (hp₀_min (mem_univ p)).trans (hgap_le (F p) u hu v hv huv)⟩

/-- Uniform sheet-gap lemma for `f : C(X, UnorderedConfigurationSpace X I)` on compact `X`. -/
theorem exists_sheetGap {X : Type*} [MetricSpace X] [CompactSpace X] {I : Type*} [Finite I]
    (f : C(X, UnorderedConfigurationSpace X I)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∀ u ∈ (f x).support, ∀ v ∈ (f x).support, u ≠ v → δ ≤ dist u v :=
  exists_pos_le_dist_of_ne_mem_support f

end SheetGap

end UnorderedConfigurationSpace

end Topology

namespace Dynamics

open ContinuousMap Function Set Filter Topology PaperLib.Topology Metric TopologicalSpace

universe u v w

/-! ### 3. Canonical $\delta / 2$-Selections on Parameter Spaces and Self-Maps -/

section CanonicalSelectionMetric

variable {P : Type*} {X : Type u} [MetricSpace X] {I : Type v}

/-- Open $\delta / 2$-selection domain `{p : P | ∃ u ∈ (F p).support, dist u (base p) < δ / 2}`. -/
def multivaluedSelectionDomain (F : P → UnorderedConfigurationSpace X I) (base : P → X)
    (δ : ℝ) : Set P :=
  {p : P | ∃ u ∈ (F p).support, dist u (base p) < δ / 2}

theorem multivaluedSelectionDomain_def (F : P → UnorderedConfigurationSpace X I) (base : P → X)
    (δ : ℝ) : multivaluedSelectionDomain F base δ =
      {p : P | ∃ u ∈ (F p).support, dist u (base p) < δ / 2} := rfl

@[simp, grind =]
theorem mem_multivaluedSelectionDomain_iff {F : P → UnorderedConfigurationSpace X I} {base : P → X}
    {δ : ℝ} {p : P} :
    p ∈ multivaluedSelectionDomain F base δ ↔ ∃ u ∈ (F p).support, dist u (base p) < δ / 2 :=
  Iff.rfl

/-- Uniqueness of the `< δ / 2` support value when `δ` is a sheet-gap at `p`. -/
theorem eq_of_mem_support_of_dist_lt_half {F : P → UnorderedConfigurationSpace X I} {base : P → X}
    {δ : ℝ} {p : P}
    (hgap : ∀ u ∈ (F p).support, ∀ v ∈ (F p).support, u ≠ v → δ ≤ dist u v)
    {u₁ u₂ : X} (hu₁ : u₁ ∈ (F p).support) (hd₁ : dist u₁ (base p) < δ / 2)
    (hu₂ : u₂ ∈ (F p).support) (hd₂ : dist u₂ (base p) < δ / 2) : u₁ = u₂ := by
  by_contra hne; linarith [hgap u₁ hu₁ u₂ hu₂ hne, dist_triangle_right u₁ u₂ (base p)]

/-- Canonical $\delta / 2$-selection `P → X` choosing the unique `u ∈ (F p).support` within
`< δ / 2` of `base p` on `multivaluedSelectionDomain F base δ`, and `base p` outside. -/
noncomputable def multivaluedSelection (F : P → UnorderedConfigurationSpace X I) (base : P → X)
    (δ : ℝ) (p : P) : X := by
  classical exact if hp : p ∈ multivaluedSelectionDomain F base δ then hp.choose else base p

theorem multivaluedSelection_def (F : P → UnorderedConfigurationSpace X I) (base : P → X)
    (δ : ℝ) (p : P) : multivaluedSelection F base δ p = by
      classical exact if hp : p ∈ multivaluedSelectionDomain F base δ then hp.choose else base p :=
  rfl

theorem multivaluedSelection_spec {F : P → UnorderedConfigurationSpace X I} {base : P → X}
    {δ : ℝ} {p : P} (hp : p ∈ multivaluedSelectionDomain F base δ) :
    multivaluedSelection F base δ p ∈ (F p).support ∧
      dist (multivaluedSelection F base δ p) (base p) < δ / 2 := by
  classical simpa [multivaluedSelection, hp] using hp.choose_spec

theorem multivaluedSelection_mem_support {F : P → UnorderedConfigurationSpace X I} {base : P → X}
    {δ : ℝ} {p : P} (hp : p ∈ multivaluedSelectionDomain F base δ) :
    multivaluedSelection F base δ p ∈ (F p).support := (multivaluedSelection_spec hp).1

theorem dist_multivaluedSelection_lt {F : P → UnorderedConfigurationSpace X I} {base : P → X}
    {δ : ℝ} {p : P} (hp : p ∈ multivaluedSelectionDomain F base δ) :
    dist (multivaluedSelection F base δ p) (base p) < δ / 2 := (multivaluedSelection_spec hp).2

theorem multivaluedSelection_eq_of_dist_lt {F : P → UnorderedConfigurationSpace X I} {base : P → X}
    {δ : ℝ} {p : P} (hgap : ∀ u ∈ (F p).support, ∀ v ∈ (F p).support, u ≠ v → δ ≤ dist u v)
    {u : X} (hu : u ∈ (F p).support) (hd : dist u (base p) < δ / 2) :
    multivaluedSelection F base δ p = u :=
  let hp : p ∈ multivaluedSelectionDomain F base δ := ⟨u, hu, hd⟩
  eq_of_mem_support_of_dist_lt_half hgap
    (multivaluedSelection_mem_support hp) (dist_multivaluedSelection_lt hp) hu hd

theorem subset_multivaluedSelectionDomain {F : P → UnorderedConfigurationSpace X I} {base : P → X}
    {δ : ℝ} (hδ : 0 < δ) :
    {p : P | base p ∈ (F p).support} ⊆ multivaluedSelectionDomain F base δ :=
  fun p hp ↦ ⟨base p, hp, by simp [half_pos hδ]⟩

/-- For `δ > 0`, `{p ∈ multivaluedSelectionDomain F base δ | multivaluedSelection ... p = base p}`
equals `{p : P | base p ∈ (F p).support}`. -/
theorem fixedLocus_multivaluedSelection {F : P → UnorderedConfigurationSpace X I} {base : P → X}
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ p : P, ∀ u ∈ (F p).support, ∀ v ∈ (F p).support, u ≠ v → δ ≤ dist u v) :
    {p ∈ multivaluedSelectionDomain F base δ | multivaluedSelection F base δ p = base p} =
      {p : P | base p ∈ (F p).support} := by
  ext p; constructor
  · rintro ⟨hp, hEq⟩
    change base p ∈ (F p).support
    rw [← hEq]
    exact multivaluedSelection_mem_support hp
  · intro hp
    exact ⟨subset_multivaluedSelectionDomain hδ hp,
      multivaluedSelection_eq_of_dist_lt (hgap p) hp (by simp [half_pos hδ])⟩

/-- Open $\delta / 2$-selection domain `{x : X | ∃ u ∈ (f x).support, dist u x < δ / 2}`. -/
def sheetSelectionDomain (f : X → UnorderedConfigurationSpace X I) (δ : ℝ) : Set X :=
  multivaluedSelectionDomain f id δ

theorem sheetSelectionDomain_def (f : X → UnorderedConfigurationSpace X I) (δ : ℝ) :
    sheetSelectionDomain f δ = {x : X | ∃ u ∈ (f x).support, dist u x < δ / 2} := rfl

@[simp, grind =]
theorem mem_sheetSelectionDomain_iff {f : X → UnorderedConfigurationSpace X I} {δ : ℝ} {x : X} :
    x ∈ sheetSelectionDomain f δ ↔ ∃ u ∈ (f x).support, dist u x < δ / 2 := Iff.rfl

/-- Canonical $\delta / 2$-selection `X → X` for a multivalued self-map `f`. -/
noncomputable def sheetSelection (f : X → UnorderedConfigurationSpace X I) (δ : ℝ) : X → X :=
  multivaluedSelection f id δ

theorem sheetSelection_def (f : X → UnorderedConfigurationSpace X I) (δ : ℝ) :
    sheetSelection f δ = multivaluedSelection f id δ := rfl

theorem fixedPoints_subset_sheetSelectionDomain {f : X → UnorderedConfigurationSpace X I}
    {δ : ℝ} (hδ : 0 < δ) :
    UnorderedConfigurationSpace.fixedPoints f ⊆ sheetSelectionDomain f δ :=
  subset_multivaluedSelectionDomain hδ

theorem sheetSelection_mem_support {f : X → UnorderedConfigurationSpace X I} {δ : ℝ} {x : X}
    (hx : x ∈ sheetSelectionDomain f δ) : sheetSelection f δ x ∈ (f x).support :=
  multivaluedSelection_mem_support hx

theorem dist_sheetSelection_lt {f : X → UnorderedConfigurationSpace X I} {δ : ℝ} {x : X}
    (hx : x ∈ sheetSelectionDomain f δ) : dist (sheetSelection f δ x) x < δ / 2 :=
  dist_multivaluedSelection_lt hx

theorem sheetSelection_eq_of_dist_lt {f : X → UnorderedConfigurationSpace X I} {δ : ℝ} {x u : X}
    (hgap : ∀ u' ∈ (f x).support, ∀ v' ∈ (f x).support, u' ≠ v' → δ ≤ dist u' v')
    (hu : u ∈ (f x).support) (hd : dist u x < δ / 2) : sheetSelection f δ x = u :=
  multivaluedSelection_eq_of_dist_lt hgap hu hd

theorem fixedPoints_sheetSelection {f : X → UnorderedConfigurationSpace X I} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ x : X, ∀ u ∈ (f x).support, ∀ v ∈ (f x).support, u ≠ v → δ ≤ dist u v) :
    {x ∈ sheetSelectionDomain f δ | sheetSelection f δ x = x} =
      UnorderedConfigurationSpace.fixedPoints f :=
  fixedLocus_multivaluedSelection hδ hgap

end CanonicalSelectionMetric

section CanonicalSelectionTopological

variable {P : Type*} [TopologicalSpace P] {X : Type u} [MetricSpace X] {I : Type v} [Finite I]

/-- Openness of `multivaluedSelectionDomain F base δ` for finite `I` and continuous `F`, `base`. -/
theorem isOpen_multivaluedSelectionDomain
    (F : C(P, UnorderedConfigurationSpace X I)) (base : C(P, X)) (δ : ℝ) :
    IsOpen (multivaluedSelectionDomain F base δ) := by
  refine isOpen_iff_forall_mem_open.mpr fun p₀ ⟨u₀, hu₀, hd₀⟩ ↦ ?_
  obtain ⟨W, G, hW_open, hp₀W, hG⟩ :=
    UnorderedConfigurationSpace.exists_isOpen_ordered_lift_at F p₀
  rw [← hG ⟨p₀, hp₀W⟩, UnorderedConfigurationSpace.mem_support_mk] at hu₀
  obtain ⟨i₀, rfl⟩ := hu₀
  let V_sub : Set W := {w : W | dist (G w i₀) (base w.val) < δ / 2}
  have hV_open : IsOpen V_sub :=
    isOpen_lt (Continuous.dist ((OrderedConfigurationSpace.continuous_eval i₀).comp G.continuous)
      (base.continuous.comp continuous_subtypeVal)) continuous_const
  refine ⟨Subtype.val '' V_sub, ?_, hW_open.isOpenMap_subtypeVal _ hV_open, ⟨⟨p₀, hp₀W⟩, hd₀, rfl⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨G w i₀, ?_, hw⟩
  rw [← hG w, UnorderedConfigurationSpace.mem_support_mk]; exact ⟨i₀, rfl⟩

/-- Continuity of `multivaluedSelection F base δ` on `multivaluedSelectionDomain F base δ`
whenever `δ` is a uniform sheet-gap for `F`. -/
theorem continuousOn_multivaluedSelection
    (F : C(P, UnorderedConfigurationSpace X I)) (base : C(P, X)) {δ : ℝ}
    (hgap : ∀ p : P, ∀ u ∈ (F p).support, ∀ v ∈ (F p).support, u ≠ v → δ ≤ dist u v) :
    ContinuousOn (multivaluedSelection F base δ) (multivaluedSelectionDomain F base δ) := by
  rw [(isOpen_multivaluedSelectionDomain F base δ).continuousOn_iff]
  intro p₀ ⟨u₀, hu₀, hd₀⟩
  obtain ⟨W, G, hW_open, hp₀W, hG⟩ :=
    UnorderedConfigurationSpace.exists_isOpen_ordered_lift_at F p₀
  rw [← hG ⟨p₀, hp₀W⟩, UnorderedConfigurationSpace.mem_support_mk] at hu₀
  obtain ⟨i₀, rfl⟩ := hu₀
  let V_sub : Set W := {w : W | dist (G w i₀) (base w.val) < δ / 2}
  have hV_open : IsOpen V_sub :=
    isOpen_lt (Continuous.dist ((OrderedConfigurationSpace.continuous_eval i₀).comp G.continuous)
      (base.continuous.comp continuous_subtypeVal)) continuous_const
  have hV_nhds : Subtype.val '' V_sub ∈ 𝓝 p₀ :=
    (hW_open.isOpenMap_subtypeVal _ hV_open).mem_nhds ⟨⟨p₀, hp₀W⟩, hd₀, rfl⟩
  let loc : P → X := fun p ↦ by classical exact if hpW : p ∈ W then G ⟨p, hpW⟩ i₀ else base p
  have hloc_contOn : ContinuousOn loc W := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((OrderedConfigurationSpace.continuous_eval i₀).comp G.continuous).congr fun w ↦ by
      classical simp [loc, w.property]
  refine (hloc_contOn.continuousAt (hW_open.mem_nhds hp₀W)).congr
    (Filter.eventually_of_mem hV_nhds ?_)
  rintro _ ⟨w, hw, rfl⟩
  have hmem : G w i₀ ∈ (F w.val).support := by
    rw [← hG w, UnorderedConfigurationSpace.mem_support_mk]; exact ⟨i₀, rfl⟩
  have hsel := multivaluedSelection_eq_of_dist_lt (base := base) (hgap w.val) hmem hw
  classical simpa [loc, w.property] using hsel.symm

theorem isOpen_sheetSelectionDomain (f : C(X, UnorderedConfigurationSpace X I)) (δ : ℝ) :
    IsOpen (sheetSelectionDomain f δ) :=
  isOpen_multivaluedSelectionDomain f (ContinuousMap.id X) δ

theorem continuousOn_sheetSelection (f : C(X, UnorderedConfigurationSpace X I)) {δ : ℝ}
    (hgap : ∀ x : X, ∀ u ∈ (f x).support, ∀ v ∈ (f x).support, u ≠ v → δ ≤ dist u v) :
    ContinuousOn (sheetSelection f δ) (sheetSelectionDomain f δ) :=
  continuousOn_multivaluedSelection f (ContinuousMap.id X) hgap

end CanonicalSelectionTopological

/-! ### 4. Schirmer Fixed-Point Index and Branch-Independent Evaluation -/

section SchirmerIndexDefs

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- An *isolated fixed-point subset* of `f : C(X, UnorderedConfigurationSpace X I)` is a subset
`K ⊆ fixedPoints f` such that both `K` and `fixedPoints f \ K` are compact in `X`. -/
def IsIsolatedFixedPointSubset (f : C(X, UnorderedConfigurationSpace X I)) (K : Set X) : Prop :=
  K ⊆ UnorderedConfigurationSpace.fixedPoints f ∧ IsCompact K ∧
    IsCompact (UnorderedConfigurationSpace.fixedPoints f \ K)

theorem isIsolatedFixedPointSubset_def (f : C(X, UnorderedConfigurationSpace X I)) (K : Set X) :
    IsIsolatedFixedPointSubset f K =
      (K ⊆ UnorderedConfigurationSpace.fixedPoints f ∧ IsCompact K ∧
        IsCompact (UnorderedConfigurationSpace.fixedPoints f \ K)) := rfl

@[grind =]
theorem isIsolatedFixedPointSubset_iff {f : C(X, UnorderedConfigurationSpace X I)} {K : Set X} :
    IsIsolatedFixedPointSubset f K ↔
      K ⊆ UnorderedConfigurationSpace.fixedPoints f ∧ IsCompact K ∧
        IsCompact (UnorderedConfigurationSpace.fixedPoints f \ K) := Iff.rfl

end SchirmerIndexDefs

section SchirmerIndex

variable {X : Type u} [MetricSpace X] [CompactSpace X] {I : Type v} [Finite I]

@[simp]
theorem isIsolatedFixedPointSubset_empty (f : C(X, UnorderedConfigurationSpace X I)) :
    IsIsolatedFixedPointSubset f ∅ :=
  ⟨empty_subset _, isCompact_empty,
    by simpa using UnorderedConfigurationSpace.isCompact_fixedPoints f⟩

theorem isIsolatedFixedPointSubset_fixedPoints (f : C(X, UnorderedConfigurationSpace X I)) :
    IsIsolatedFixedPointSubset f (UnorderedConfigurationSpace.fixedPoints f) :=
  ⟨Subset.rfl, UnorderedConfigurationSpace.isCompact_fixedPoints f, by simp⟩

omit [CompactSpace X] [Finite I] in
theorem IsIsolatedFixedPointSubset.union {f : C(X, UnorderedConfigurationSpace X I)}
    {K₁ K₂ : Set X} (h₁ : IsIsolatedFixedPointSubset f K₁)
    (h₂ : IsIsolatedFixedPointSubset f K₂) : IsIsolatedFixedPointSubset f (K₁ ∪ K₂) := by
  refine ⟨union_subset h₁.1 h₂.1, h₁.2.1.union h₂.2.1, ?_⟩
  have hdiff : UnorderedConfigurationSpace.fixedPoints f \ (K₁ ∪ K₂) =
      (UnorderedConfigurationSpace.fixedPoints f \ K₁) ∩
        (UnorderedConfigurationSpace.fixedPoints f \ K₂) :=
    Set.ext fun _ ↦ ⟨fun ⟨hF, hnot⟩ ↦ ⟨⟨hF, fun h ↦ hnot (Or.inl h)⟩, hF, fun h ↦ hnot (Or.inr h)⟩,
      fun ⟨⟨hF, h1⟩, _, h2⟩ ↦ ⟨hF, fun h ↦ h.elim h1 h2⟩⟩
  exact hdiff ▸ h₁.2.2.inter_right h₂.2.2.isClosed

/-- **Schirmer fixed-point index** `Dynamics.multivaluedFixedPointIndex f K : ℤ` of an isolated
compact subset `K` of `fixedPoints f` on a compact metrizable ANR `X`. -/
@[no_expose] noncomputable def multivaluedFixedPointIndex
    (f : C(X, UnorderedConfigurationSpace X I)) (K : Set X) : ℤ := by
  classical
  exact if _ : IsAbsoluteNeighborhoodRetractForMetrizable X ∧ IsIsolatedFixedPointSubset f K then
    let δ := (UnorderedConfigurationSpace.exists_sheetGap f).choose
    anrFixedPointIndex (sheetSelection f δ)
      (sheetSelectionDomain f δ ∩ (UnorderedConfigurationSpace.fixedPoints f \ K)ᶜ)
  else 0

theorem multivaluedFixedPointIndex_of_not_anr (hX : ¬ IsAbsoluteNeighborhoodRetractForMetrizable X)
    (f : C(X, UnorderedConfigurationSpace X I)) (K : Set X) :
    multivaluedFixedPointIndex f K = 0 := by
  classical rw [multivaluedFixedPointIndex, dite_eq_right fun h ↦ hX h.1]

theorem multivaluedFixedPointIndex_of_not_isolated {f : C(X, UnorderedConfigurationSpace X I)}
    {K : Set X} (hK : ¬ IsIsolatedFixedPointSubset f K) :
    multivaluedFixedPointIndex f K = 0 := by
  classical rw [multivaluedFixedPointIndex, dite_eq_right fun h ↦ hK h.2]

private lemma fixedPoints_sheetSelection_inter_compl {Y : Type*} [MetricSpace Y] {J : Type*}
    {f : Y → UnorderedConfigurationSpace Y J}
    {K : Set Y} (hK_sub : K ⊆ UnorderedConfigurationSpace.fixedPoints f) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ x : Y, ∀ u ∈ (f x).support, ∀ v ∈ (f x).support, u ≠ v → δ ≤ dist u v) :
    {x ∈ sheetSelectionDomain f δ ∩ (UnorderedConfigurationSpace.fixedPoints f \ K)ᶜ |
      sheetSelection f δ x = x} = K := by
  ext x; constructor
  · rintro ⟨⟨hxU, hxC⟩, hfix⟩
    have hxF : x ∈ UnorderedConfigurationSpace.fixedPoints f := by
      rw [← fixedPoints_sheetSelection hδ hgap]; exact ⟨hxU, hfix⟩
    by_contra hxK; exact hxC ⟨hxF, hxK⟩
  · intro hxK
    have hxS : x ∈ {y ∈ sheetSelectionDomain f δ | sheetSelection f δ y = y} := by
      rw [fixedPoints_sheetSelection hδ hgap]; exact hK_sub hxK
    exact ⟨⟨hxS.1, fun h ↦ h.2 hxK⟩, hxS.2⟩

private lemma isCompactAdmissibleMapOn_sheetSelection_inter
    {f : C(X, UnorderedConfigurationSpace X I)}
    {K : Set X} (hK : IsIsolatedFixedPointSubset f K) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ x : X, ∀ u ∈ (f x).support, ∀ v ∈ (f x).support, u ≠ v → δ ≤ dist u v) :
    IsCompactAdmissibleMapOn (sheetSelection f δ)
      (sheetSelectionDomain f δ ∩ (UnorderedConfigurationSpace.fixedPoints f \ K)ᶜ) :=
  ⟨(isOpen_sheetSelectionDomain f δ).inter hK.2.2.isClosed.isOpen_compl,
    (continuousOn_sheetSelection f hgap).mono inter_subset_left,
    isClosed_closure.isCompact,
    (fixedPoints_sheetSelection_inter_compl hK.1 hδ hgap).symm ▸ hK.2.1⟩

/-- Any local continuous selection `g` of `f` on an open set `U` with compact fixed-point locus `K`
automatically isolates `K` inside `fixedPoints f`. -/
theorem isIsolatedFixedPointSubset_of_local_selection {f : C(X, UnorderedConfigurationSpace X I)}
    {K U : Set X} {g : X → X} (hU : IsOpen U) (hg_cont : ContinuousOn g U)
    (hg_mem : ∀ x ∈ U, g x ∈ (f x).support) (hg_fix : {x ∈ U | g x = x} = K)
    (hK : IsCompact K) : IsIsolatedFixedPointSubset f K := by
  have hK_sub : K ⊆ UnorderedConfigurationSpace.fixedPoints f := by
    rw [← hg_fix]
    rintro x ⟨hxU, hgx⟩
    have hmem := hg_mem x hxU
    rwa [hgx] at hmem
  obtain ⟨δ, hδ_pos, hδ_gap⟩ := UnorderedConfigurationSpace.exists_sheetGap f
  let W : Set X := U ∩ (fun x : X ↦ dist (g x) x) ⁻¹' Iio (δ / 2)
  have hW_open : IsOpen W :=
    (continuous_dist.comp_continuousOn (hg_cont.prodMk continuousOn_id)).isOpen_inter_preimage
      hU isOpen_Iio
  have hWF : W ∩ UnorderedConfigurationSpace.fixedPoints f = K := by
    rw [← hg_fix]; ext x; constructor
    · rintro ⟨⟨hxU, hd⟩, hxF⟩
      refine ⟨hxU, ?_⟩
      by_contra hne
      linarith [hδ_gap x (g x) (hg_mem x hxU) x hxF hne, mem_Iio.mp hd]
    · rintro ⟨hxU, hgx⟩
      have hmem := hg_mem x hxU
      rw [hgx] at hmem
      exact ⟨⟨hxU, by simpa [hgx] using half_pos hδ_pos⟩, hmem⟩
  have hdiff : UnorderedConfigurationSpace.fixedPoints f \ K =
      UnorderedConfigurationSpace.fixedPoints f ∩ Wᶜ :=
    Set.ext fun x ↦ ⟨fun ⟨hxF, hxK⟩ ↦ ⟨hxF, fun hxW ↦ hxK (hWF ▸ ⟨hxW, hxF⟩)⟩,
      fun ⟨hxF, hxW⟩ ↦ ⟨hxF, fun hxK ↦ hxW (hWF ▸ hxK).1⟩⟩
  exact ⟨hK_sub, hK,
    hdiff ▸ ((UnorderedConfigurationSpace.isClosed_fixedPoints f).inter
      hW_open.isClosed_compl).isCompact⟩

/-- **Branch- and neighborhood-independent evaluation of `multivaluedFixedPointIndex`**:
for *any* open set `U ⊆ X` and *any* map `g : X → X` continuous on `U` satisfying
`∀ x ∈ U, g x ∈ (f x).support` and `{x ∈ U | g x = x} = K` with `IsCompact K`, we have
`multivaluedFixedPointIndex f K = anrFixedPointIndex g U`. -/
theorem multivaluedFixedPointIndex_eq_anrFixedPointIndex {f : C(X, UnorderedConfigurationSpace X I)}
    {K U : Set X} {g : X → X} (hU : IsOpen U) (hg_cont : ContinuousOn g U)
    (hg_mem : ∀ x ∈ U, g x ∈ (f x).support) (hg_fix : {x ∈ U | g x = x} = K)
    (hK : IsCompact K) :
    multivaluedFixedPointIndex f K = anrFixedPointIndex g U := by
  by_cases hX : IsAbsoluteNeighborhoodRetractForMetrizable X
  · have hK_iso : IsIsolatedFixedPointSubset f K :=
      isIsolatedFixedPointSubset_of_local_selection hU hg_cont hg_mem hg_fix hK
    classical
    rw [multivaluedFixedPointIndex, dite_eq_left ⟨hX, hK_iso⟩]
    set δ := (UnorderedConfigurationSpace.exists_sheetGap f).choose
    obtain ⟨hδ_pos, hδ_gap⟩ := (UnorderedConfigurationSpace.exists_sheetGap f).choose_spec
    let U₀ : Set X := sheetSelectionDomain f δ ∩ (UnorderedConfigurationSpace.fixedPoints f \ K)ᶜ
    let W : Set X := U ∩ (fun x : X ↦ dist (g x) x) ⁻¹' Iio (δ / 2)
    have hW_open : IsOpen W :=
      (continuous_dist.comp_continuousOn (hg_cont.prodMk continuousOn_id)).isOpen_inter_preimage
        hU isOpen_Iio
    let U' : Set X := U₀ ∩ W
    have hadm₀ : IsCompactAdmissibleMapOn (sheetSelection f δ) U₀ :=
      isCompactAdmissibleMapOn_sheetSelection_inter hK_iso hδ_pos hδ_gap
    have hadm_g : IsCompactAdmissibleMapOn g U :=
      ⟨hU, hg_cont, isClosed_closure.isCompact, hg_fix ▸ hK⟩
    have hU'_open : IsOpen U' := hadm₀.1.inter hW_open
    have hK_U₀ : K ⊆ U₀ := fun x hxK ↦
      ((Set.ext_iff.mp (fixedPoints_sheetSelection_inter_compl hK_iso.1 hδ_pos hδ_gap) x).mpr hxK).1
    have hK_W : K ⊆ W := by
      rw [← hg_fix]; rintro x ⟨hxU, hgx⟩; exact ⟨hxU, by simpa [hgx] using half_pos hδ_pos⟩
    have hfix₀_sub : {x ∈ U₀ | sheetSelection f δ x = x} ⊆ U' := by
      rw [fixedPoints_sheetSelection_inter_compl hK_iso.1 hδ_pos hδ_gap]
      exact subset_inter hK_U₀ hK_W
    have hfix_g_sub : {x ∈ U | g x = x} ⊆ U' := hg_fix.symm ▸ subset_inter hK_U₀ hK_W
    have hEqOn : EqOn (sheetSelection f δ) g U' := fun x ⟨_, hxU, hd⟩ ↦
      sheetSelection_eq_of_dist_lt (hδ_gap x) (hg_mem x hxU) hd
    calc
      anrFixedPointIndex (sheetSelection f δ) U₀
          = anrFixedPointIndex (sheetSelection f δ) U' :=
        anrFixedPointIndex_excision hX hadm₀ hU'_open inter_subset_left hfix₀_sub
      _ = anrFixedPointIndex g U' := anrFixedPointIndex_congr_eqOn hEqOn
      _ = anrFixedPointIndex g U :=
        (anrFixedPointIndex_excision hX hadm_g hU'_open
          (inter_subset_right.trans inter_subset_left) hfix_g_sub).symm
  · rw [multivaluedFixedPointIndex_of_not_anr hX, anrFixedPointIndex_of_not_anr hX]

@[simp, grind =]
theorem multivaluedFixedPointIndex_empty (f : C(X, UnorderedConfigurationSpace X I)) :
    multivaluedFixedPointIndex f ∅ = 0 := by
  rw [multivaluedFixedPointIndex_eq_anrFixedPointIndex isOpen_empty continuousOn_id
    (fun _ hx ↦ False.elim hx) (by simp) isCompact_empty, anrFixedPointIndex_empty]

theorem multivaluedFixedPointIndex_eq_zero_of_eq_empty {f : C(X, UnorderedConfigurationSpace X I)}
    {K : Set X} (hK : K = ∅) : multivaluedFixedPointIndex f K = 0 :=
  hK ▸ multivaluedFixedPointIndex_empty f

theorem nonempty_of_multivaluedFixedPointIndex_ne_zero {f : C(X, UnorderedConfigurationSpace X I)}
    {K : Set X} (hne : multivaluedFixedPointIndex f K ≠ 0) : K.Nonempty := by
  by_contra hempty
  exact hne (multivaluedFixedPointIndex_eq_zero_of_eq_empty
    (Set.not_nonempty_iff_eq_empty.mp hempty))

theorem exists_mem_fixedPoints_of_multivaluedFixedPointIndex_ne_zero
    {f : C(X, UnorderedConfigurationSpace X I)} {K : Set X}
    (hne : multivaluedFixedPointIndex f K ≠ 0) :
    ∃ x ∈ K, x ∈ UnorderedConfigurationSpace.fixedPoints f := by
  have hK : IsIsolatedFixedPointSubset f K := by
    by_contra hnot; exact hne (multivaluedFixedPointIndex_of_not_isolated hnot)
  obtain ⟨x, hxK⟩ := nonempty_of_multivaluedFixedPointIndex_ne_zero hne
  exact ⟨x, hxK, hK.1 hxK⟩

/-- **Binary additivity** of `multivaluedFixedPointIndex` on disjoint isolated subsets. -/
theorem multivaluedFixedPointIndex_add {f : C(X, UnorderedConfigurationSpace X I)}
    {K₁ K₂ : Set X} (h₁ : IsIsolatedFixedPointSubset f K₁)
    (h₂ : IsIsolatedFixedPointSubset f K₂) (hdisj : Disjoint K₁ K₂) :
    multivaluedFixedPointIndex f (K₁ ∪ K₂) =
      multivaluedFixedPointIndex f K₁ + multivaluedFixedPointIndex f K₂ := by
  by_cases hX : IsAbsoluteNeighborhoodRetractForMetrizable X
  · obtain ⟨δ, hδ_pos, hδ_gap⟩ := UnorderedConfigurationSpace.exists_sheetGap f
    have h₁₂ : IsIsolatedFixedPointSubset f (K₁ ∪ K₂) := h₁.union h₂
    let U : Set X :=
      sheetSelectionDomain f δ ∩ (UnorderedConfigurationSpace.fixedPoints f \ (K₁ ∪ K₂))ᶜ
    have hadm : IsCompactAdmissibleMapOn (sheetSelection f δ) U :=
      isCompactAdmissibleMapOn_sheetSelection_inter h₁₂ hδ_pos hδ_gap
    have hfix_U : {x ∈ U | sheetSelection f δ x = x} = K₁ ∪ K₂ :=
      fixedPoints_sheetSelection_inter_compl h₁₂.1 hδ_pos hδ_gap
    have hfix_iff : ∀ x, (x ∈ U ∧ sheetSelection f δ x = x) ↔ x ∈ K₁ ∪ K₂ :=
      fun x ↦ Set.ext_iff.mp hfix_U x
    obtain ⟨V₁, V₂, hV₁_o, hV₂_o, hK₁V₁, hK₂V₂, hV_disj⟩ :=
      normal_separation h₁.2.1.isClosed h₂.2.1.isClosed hdisj
    let U₁ : Set X := U ∩ V₁
    let U₂ : Set X := U ∩ V₂
    have hU₁_o : IsOpen U₁ := hadm.1.inter hV₁_o
    have hU₂_o : IsOpen U₂ := hadm.1.inter hV₂_o
    have hU_disj : Disjoint U₁ U₂ :=
      disjoint_left.mpr fun _ ⟨_, hx₁⟩ ⟨_, hx₂⟩ ↦ disjoint_left.mp hV_disj hx₁ hx₂
    have hcov : {x ∈ U | sheetSelection f δ x = x} ⊆ U₁ ∪ U₂ := by
      rw [hfix_U]; rintro x (hx₁ | hx₂)
      · exact Or.inl ⟨((hfix_iff x).mpr (Or.inl hx₁)).1, hK₁V₁ hx₁⟩
      · exact Or.inr ⟨((hfix_iff x).mpr (Or.inr hx₂)).1, hK₂V₂ hx₂⟩
    have hfix₁ : {x ∈ U₁ | sheetSelection f δ x = x} = K₁ := Set.ext fun x ↦
      ⟨fun ⟨⟨hxU, hxV₁⟩, hfx⟩ ↦ ((hfix_iff x).mp ⟨hxU, hfx⟩).resolve_right
        fun hx₂ ↦ disjoint_left.mp hV_disj hxV₁ (hK₂V₂ hx₂),
        fun hx₁ ↦ ⟨⟨((hfix_iff x).mpr (Or.inl hx₁)).1, hK₁V₁ hx₁⟩,
          ((hfix_iff x).mpr (Or.inl hx₁)).2⟩⟩
    have hfix₂ : {x ∈ U₂ | sheetSelection f δ x = x} = K₂ := Set.ext fun x ↦
      ⟨fun ⟨⟨hxU, hxV₂⟩, hfx⟩ ↦ ((hfix_iff x).mp ⟨hxU, hfx⟩).resolve_left
        fun hx₁ ↦ disjoint_left.mp hV_disj (hK₁V₁ hx₁) hxV₂,
        fun hx₂ ↦ ⟨⟨((hfix_iff x).mpr (Or.inr hx₂)).1, hK₂V₂ hx₂⟩,
          ((hfix_iff x).mpr (Or.inr hx₂)).2⟩⟩
    rw [multivaluedFixedPointIndex_eq_anrFixedPointIndex hadm.1 hadm.2.1
        (fun _ hx ↦ sheetSelection_mem_support hx.1) hfix_U h₁₂.2.1,
      multivaluedFixedPointIndex_eq_anrFixedPointIndex hU₁_o (hadm.2.1.mono inter_subset_left)
        (fun _ hx ↦ sheetSelection_mem_support hx.1.1) hfix₁ h₁.2.1,
      multivaluedFixedPointIndex_eq_anrFixedPointIndex hU₂_o (hadm.2.1.mono inter_subset_left)
        (fun _ hx ↦ sheetSelection_mem_support hx.1.1) hfix₂ h₂.2.1]
    exact anrFixedPointIndex_additivity hX hadm hU₁_o hU₂_o inter_subset_left inter_subset_left
      hU_disj hcov
  · simp [multivaluedFixedPointIndex_of_not_anr hX]

/-- **Finite additivity** of `multivaluedFixedPointIndex` over pairwise disjoint isolated subsets.
-/
theorem multivaluedFixedPointIndex_biUnion {ι : Type*} (s : Finset ι)
    {f : C(X, UnorderedConfigurationSpace X I)} {K : ι → Set X}
    (hK : ∀ i ∈ s, IsIsolatedFixedPointSubset f (K i))
    (hdisj : (s : Set ι).Pairwise (Disjoint on K)) :
    IsIsolatedFixedPointSubset f (⋃ i ∈ s, K i) ∧
      multivaluedFixedPointIndex f (⋃ i ∈ s, K i) =
        ∑ i ∈ s, multivaluedFixedPointIndex f (K i) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp
  | cons a t hat ih =>
    have ha : IsIsolatedFixedPointSubset f (K a) := hK a (Finset.mem_cons_self a t)
    obtain ⟨hiso_t, hsum_t⟩ := ih (fun i hi ↦ hK i (Finset.mem_cons_of_mem hi))
      (hdisj.mono (Finset.coe_subset.mpr (Finset.subset_cons hat)))
    have hdisj_at : Disjoint (K a) (⋃ i ∈ t, K i) :=
      disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_cons_self a t) (Finset.mem_cons_of_mem hi)
          (ne_of_mem_of_not_mem hi hat).symm
    have huni : (⋃ i ∈ Finset.cons a t hat, K i) = K a ∪ ⋃ i ∈ t, K i := by
      ext x; simp
    rw [huni, Finset.sum_cons]
    exact ⟨ha.union hiso_t,
      (multivaluedFixedPointIndex_add ha hiso_t hdisj_at).trans (congrArg (_ + ·) hsum_t)⟩

/-- **Global partition additivity**: if `fixedPoints f` is partitioned into finitely many pairwise
disjoint compact pieces `{K i | i ∈ s}`, each piece is isolated and their indices sum to
`multivaluedFixedPointIndex f (fixedPoints f)`. -/
theorem multivaluedFixedPointIndex_fixedPoints_eq_sum {ι : Type*} (s : Finset ι)
    {f : C(X, UnorderedConfigurationSpace X I)} {K : ι → Set X}
    (hpart : UnorderedConfigurationSpace.fixedPoints f = ⋃ i ∈ s, K i)
    (hcomp : ∀ i ∈ s, IsCompact (K i))
    (hdisj : (s : Set ι).Pairwise (Disjoint on K)) :
    multivaluedFixedPointIndex f (UnorderedConfigurationSpace.fixedPoints f) =
      ∑ i ∈ s, multivaluedFixedPointIndex f (K i) := by
  classical
  have hiso : ∀ i ∈ s, IsIsolatedFixedPointSubset f (K i) := fun i hi ↦ by
    have hsub : K i ⊆ UnorderedConfigurationSpace.fixedPoints f :=
      hpart.symm ▸ subset_biUnion_of_mem hi
    have hdiff : UnorderedConfigurationSpace.fixedPoints f \ K i = ⋃ j ∈ s.erase i, K j := by
      rw [hpart]; ext x; simp only [Set.mem_sdiff, mem_iUnion, Finset.mem_erase]
      exact ⟨fun ⟨⟨j, hjs, hxj⟩, hxi⟩ ↦ ⟨j, ⟨fun hji ↦ hxi (hji ▸ hxj), hjs⟩, hxj⟩,
        fun ⟨j, ⟨hji, hjs⟩, hxj⟩ ↦
          ⟨⟨j, hjs, hxj⟩, fun hxi ↦ disjoint_left.mp (hdisj hjs hi hji) hxj hxi⟩⟩
    refine ⟨hsub, hcomp i hi, ?_⟩
    rw [hdiff]
    exact (s.erase i).isCompact_biUnion fun j hj ↦ hcomp j (Finset.mem_of_mem_erase hj)
  rw [hpart, (multivaluedFixedPointIndex_biUnion s hiso hdisj).2]

/-- **Submap index invariance**: if `g` is a submap of `f` and `K` is an isolated fixed-point
subset of `g`, then `K` is isolated for `f` and `multivaluedFixedPointIndex g K =
multivaluedFixedPointIndex f K`. -/
theorem multivaluedFixedPointIndex_eq_of_isSubmap {J : Type w} [Finite J]
    {g : C(X, UnorderedConfigurationSpace X J)} {f : C(X, UnorderedConfigurationSpace X I)}
    (hgf : UnorderedConfigurationSpace.IsSubmap g f) {K : Set X}
    (hK : IsIsolatedFixedPointSubset g K) :
    IsIsolatedFixedPointSubset f K ∧
      multivaluedFixedPointIndex g K = multivaluedFixedPointIndex f K := by
  obtain ⟨δ, hδ_pos, hδ_gap⟩ := UnorderedConfigurationSpace.exists_sheetGap g
  let U : Set X := sheetSelectionDomain g δ ∩ (UnorderedConfigurationSpace.fixedPoints g \ K)ᶜ
  have hadm : IsCompactAdmissibleMapOn (sheetSelection g δ) U :=
    isCompactAdmissibleMapOn_sheetSelection_inter hK hδ_pos hδ_gap
  have hfix : {x ∈ U | sheetSelection g δ x = x} = K :=
    fixedPoints_sheetSelection_inter_compl hK.1 hδ_pos hδ_gap
  have hmem_g : ∀ x ∈ U, sheetSelection g δ x ∈ (g x).support :=
    fun _ hx ↦ sheetSelection_mem_support hx.1
  have hmem_f : ∀ x ∈ U, sheetSelection g δ x ∈ (f x).support :=
    fun x hx ↦ hgf x (hmem_g x hx)
  exact ⟨isIsolatedFixedPointSubset_of_local_selection hadm.1 hadm.2.1 hmem_f hfix hK.2.1,
    (multivaluedFixedPointIndex_eq_anrFixedPointIndex hadm.1 hadm.2.1 hmem_g hfix hK.2.1).trans
      (multivaluedFixedPointIndex_eq_anrFixedPointIndex hadm.1 hadm.2.1 hmem_f hfix hK.2.1).symm⟩

/-- **Single-valued normalization (`Unique I`)**: for `[Unique I]` and `g : C(X, X)`, the induced
$1$-valued map agrees with `anrFixedPointIndex g U` on every open `U` with compact fixed points. -/
theorem multivaluedFixedPointIndex_unique [Unique I] (g : C(X, X)) {U : Set X} (hU : IsOpen U)
    (hfix_comp : IsCompact {x ∈ U | g x = x}) :
    let uH : X ≃ₜ UnorderedConfigurationSpace X I :=
      (UnorderedConfigurationSpace.uniqueHomeomorph (X := X) (I := I)).symm
    multivaluedFixedPointIndex
      ((⟨⇑uH, uH.continuous⟩ : C(X, UnorderedConfigurationSpace X I)).comp g)
      {x ∈ U | g x = x} = anrFixedPointIndex g U := by
  refine multivaluedFixedPointIndex_eq_anrFixedPointIndex hU g.continuous.continuousOn
    (fun x _ ↦ ?_) rfl hfix_comp
  change g x ∈ ((UnorderedConfigurationSpace.uniqueHomeomorph (X := X) (I := I)).symm (g x)).support
  rw [UnorderedConfigurationSpace.uniqueHomeomorph_symm_apply,
    UnorderedConfigurationSpace.mem_support_mk]
  exact ⟨default, OrderedConfigurationSpace.uniqueHomeomorph_symm_apply (g x) default⟩

end SchirmerIndex

/-! ### 5. Local-Slice and Global Homotopy Invariance -/

section HomotopySliceDef

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- Time-$t$ slice `x ↦ H (t, x)` of `H : C(unitInterval × X, UnorderedConfigurationSpace X I)`. -/
def multivaluedHomotopySlice (H : C(unitInterval × X, UnorderedConfigurationSpace X I))
    (t : unitInterval) : C(X, UnorderedConfigurationSpace X I) :=
  ⟨fun x ↦ H (t, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

@[simp, grind =]
theorem multivaluedHomotopySlice_apply (H : C(unitInterval × X, UnorderedConfigurationSpace X I))
    (t : unitInterval) (x : X) :
    multivaluedHomotopySlice H t x = H (t, x) := rfl

end HomotopySliceDef

section HomotopyInvariance

variable {X : Type u} [MetricSpace X] [CompactSpace X] {I : Type v} [Finite I]

/-- **Local-slice homotopy invariance of `multivaluedFixedPointIndex`**: given a continuous
homotopy `H : C(unitInterval × X, UnorderedConfigurationSpace X I)` and slicewise subsets
`K : unitInterval → Set X` with `K t ⊆ fixedPoints (multivaluedHomotopySlice H t)` such that both
`{p | p.2 ∈ K p.1}` and `{p | p.2 ∈ fixedPoints (multivaluedHomotopySlice H p.1) \ K p.1}` are
compact in `unitInterval × X`, `multivaluedFixedPointIndex (multivaluedHomotopySlice H t) (K t)`
is independent of `t : unitInterval`. -/
theorem multivaluedFixedPointIndex_homotopy_slice
    (H : C(unitInterval × X, UnorderedConfigurationSpace X I)) (K : unitInterval → Set X)
    (hK_sub : ∀ t : unitInterval, K t ⊆
      UnorderedConfigurationSpace.fixedPoints (multivaluedHomotopySlice H t))
    (hK_comp : IsCompact {p : unitInterval × X | p.2 ∈ K p.1})
    (hK_diff_comp : IsCompact {p : unitInterval × X |
      p.2 ∈ UnorderedConfigurationSpace.fixedPoints (multivaluedHomotopySlice H p.1) \ K p.1})
    (t₀ t₁ : unitInterval) :
    multivaluedFixedPointIndex (multivaluedHomotopySlice H t₀) (K t₀) =
      multivaluedFixedPointIndex (multivaluedHomotopySlice H t₁) (K t₁) := by
  by_cases hX : IsAbsoluteNeighborhoodRetractForMetrizable X
  · obtain ⟨δ, hδ_pos, hδ_gap⟩ := UnorderedConfigurationSpace.exists_pos_le_dist_of_ne_mem_support H
    let base : C(unitInterval × X, X) := ⟨Prod.snd, continuous_snd⟩
    let 𝒦 : Set (unitInterval × X) := {p : unitInterval × X | p.2 ∈ K p.1}
    let 𝒟 : Set (unitInterval × X) :=
      {p : unitInterval × X |
        p.2 ∈ UnorderedConfigurationSpace.fixedPoints (multivaluedHomotopySlice H p.1) \ K p.1}
    let Ω : Set (unitInterval × X) := multivaluedSelectionDomain H base δ ∩ 𝒟ᶜ
    let B_H : unitInterval × X → X := multivaluedSelection H base δ
    have hΩ_open : IsOpen Ω :=
      (isOpen_multivaluedSelectionDomain H base δ).inter hK_diff_comp.isClosed.isOpen_compl
    have hBH_cont : ContinuousOn B_H Ω :=
      (continuousOn_multivaluedSelection H base hδ_gap).mono inter_subset_left
    have hΩ_iff : ∀ (t : unitInterval) (x : X), ((t, x) ∈ Ω ∧ B_H (t, x) = x) ↔ x ∈ K t := by
      intro t x; constructor
      · rintro ⟨⟨hpS, hpD⟩, hEq⟩
        have hxF : x ∈ (H (t, x)).support :=
          (Set.ext_iff.mp (fixedLocus_multivaluedSelection (F := H) (base := base) hδ_pos hδ_gap)
            (t, x)).mp ⟨hpS, hEq⟩
        by_contra hxK; exact hpD ⟨hxF, hxK⟩
      · intro hxK
        have hp_fix := (Set.ext_iff.mp
          (fixedLocus_multivaluedSelection (F := H) (base := base) hδ_pos hδ_gap) (t, x)).mpr
            (hK_sub t hxK)
        exact ⟨⟨hp_fix.1, fun hd ↦ hd.2 hxK⟩, hp_fix.2⟩
    have hKt_comp : ∀ t : unitInterval, IsCompact (K t) := fun t ↦
      (hK_comp.isClosed.preimage (continuous_const.prodMk continuous_id)).isCompact
    have hfix_t_eq : ∀ t : unitInterval,
        {x ∈ {x : X | (t, x) ∈ Ω} | B_H (t, x) = x} = K t := fun t ↦
      Set.ext fun x ↦ ⟨fun hx ↦ (hΩ_iff t x).mp hx, fun hx ↦ (hΩ_iff t x).mpr hx⟩
    have hslice_eq : ∀ t : unitInterval,
        multivaluedFixedPointIndex (multivaluedHomotopySlice H t) (K t) =
          anrFixedPointIndex (fun x ↦ B_H (t, x)) {x : X | (t, x) ∈ Ω} := fun t ↦
      multivaluedFixedPointIndex_eq_anrFixedPointIndex
        (hΩ_open.preimage (continuous_const.prodMk continuous_id))
        (hBH_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ hx)
        (fun _ hx ↦ multivaluedSelection_mem_support hx.1)
        (hfix_t_eq t) (hKt_comp t)
    rw [hslice_eq t₀, hslice_eq t₁]
    let idx : unitInterval → ℤ := fun t ↦
      anrFixedPointIndex (fun x ↦ B_H (t, x)) {x : X | (t, x) ∈ Ω}
    suffices hloc : IsLocallyConstant idx from hloc.apply_eq_of_preconnectedSpace t₀ t₁
    rw [IsLocallyConstant.iff_eventually_eq]; intro s₀
    have hUs₀_open : IsOpen {x : X | (s₀, x) ∈ Ω} :=
      hΩ_open.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨L, hL_comp, hKL, hLU⟩ := exists_compact_between (hKt_comp s₀) hUs₀_open
      fun x hxK ↦ ((hΩ_iff s₀ x).mpr hxK).1
    let V : Set X := interior L
    obtain ⟨J₁, W_X, hJ₁_open, _, hs₀_J₁_sub, hLW, hJW_Ω⟩ :=
      generalized_tube_lemma (isCompact_singleton (x := s₀)) hL_comp hΩ_open
        (fun p ⟨hp1, hp2⟩ ↦ by subst hp1; exact hLU hp2)
    have hs₀_J₁ : s₀ ∈ J₁ := hs₀_J₁_sub (mem_singleton s₀)
    have hJV_Ω : J₁ ×ˢ V ⊆ Ω := (prod_mono Subset.rfl (interior_subset.trans hLW)).trans hJW_Ω
    let J₂ : Set unitInterval := (Prod.fst '' (𝒦 \ (univ ×ˢ V)))ᶜ
    have hJ₂_open : IsOpen J₂ :=
      ((hK_comp.diff (isOpen_univ.prod isOpen_interior)).image
        continuous_fst).isClosed.isOpen_compl
    have hs₀_J₂ : s₀ ∈ J₂ := fun ⟨⟨_, x⟩, ⟨hxK, hxnot⟩, hEq⟩ ↦ by
      subst hEq; exact hxnot ⟨trivial, hKL hxK⟩
    obtain ⟨r, hr_pos, hball_sub⟩ :=
      Metric.isOpen_iff.mp (hJ₁_open.inter hJ₂_open) s₀ ⟨hs₀_J₁, hs₀_J₂⟩
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ hr_pos) fun s hs_ball ↦ ?_
    let seg : ℝ → unitInterval := fun τ ↦
      let θ : ℝ := (projIcc 0 1 zero_le_one τ : ℝ)
      ⟨(1 - θ) * s₀.val + θ * s.val, by
        have hθ := (projIcc 0 1 zero_le_one τ).property
        constructor <;> nlinarith [s₀.property.1, s₀.property.2, s.property.1, s.property.2, hθ.1,
            hθ.2]⟩
    have hseg_cont : Continuous seg :=
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_projIcc)).mul continuous_const
        |>.add ((continuous_subtypeVal.comp continuous_projIcc).mul continuous_const)).subtype_mk _
    have hseg_mem : ∀ τ : ℝ, seg τ ∈ J₁ ∩ J₂ := fun τ ↦ hball_sub <| by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      set θ : ℝ := (projIcc 0 1 zero_le_one τ : ℝ)
      have hθ := (projIcc 0 1 zero_le_one τ).property
      have hds : |s.val - s₀.val| < r := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hs_ball
      have hrewrite : (seg τ).val - s₀.val = θ * (s.val - s₀.val) := by simp [seg, θ]; ring
      rw [hrewrite, abs_mul, abs_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans_lt hds
    have hK_in_V : ∀ t ∈ J₂, K t ⊆ V := fun t ht x hxK ↦ by
      by_contra hxnot; exact ht ⟨(t, x), ⟨hxK, fun h ↦ hxnot h.2⟩, rfl⟩
    let H_seg : ℝ → X → X := fun τ x ↦ B_H (seg τ, x)
    have hH_adm : IsCompactAdmissibleMapHomotopyOn H_seg V := by
      refine ⟨isOpen_interior, ?_, isClosed_closure.isCompact, ?_⟩
      · exact hBH_cont.comp ((hseg_cont.comp continuous_fst).prodMk continuous_snd).continuousOn
          fun p ⟨_, hxV⟩ ↦ hJV_Ω ⟨(hseg_mem p.1).1, hxV⟩
      · have hfix_seg : {x ∈ V | ∃ τ ∈ Icc (0 : ℝ) 1, H_seg τ x = x} =
            Prod.snd '' (((seg '' Icc (0 : ℝ) 1) ×ˢ univ) ∩ 𝒦) := by
          ext x; constructor
          · rintro ⟨hxV, τ, hτ, hfx⟩
            exact ⟨(seg τ, x), ⟨⟨⟨τ, hτ, rfl⟩, trivial⟩,
              (hΩ_iff (seg τ) x).mp ⟨hJV_Ω ⟨(hseg_mem τ).1, hxV⟩, hfx⟩⟩, rfl⟩
          · rintro ⟨⟨_, y⟩, ⟨⟨⟨τ, hτ, rfl⟩, _⟩, hyK⟩, rfl⟩
            exact ⟨hK_in_V (seg τ) (hseg_mem τ).2 hyK, τ, hτ, ((hΩ_iff (seg τ) y).mpr hyK).2⟩
        rw [hfix_seg]
        exact (hK_comp.inter_left
          ((isCompact_Icc.image hseg_cont).isClosed.prod isClosed_univ)).image continuous_snd
    have hadm_t : ∀ t : unitInterval,
        IsCompactAdmissibleMapOn (fun x ↦ B_H (t, x)) {x : X | (t, x) ∈ Ω} := fun t ↦
      ⟨hΩ_open.preimage (continuous_const.prodMk continuous_id),
        hBH_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ hx,
        isClosed_closure.isCompact, (hfix_t_eq t).symm ▸ hKt_comp t⟩
    have hseg0 : seg 0 = s₀ := by ext; simp [seg]
    have hseg1 : seg 1 = s := by ext; simp [seg]
    have hexc_s₀ : idx s₀ = anrFixedPointIndex (H_seg 0) V := by
      have hEq0 : H_seg 0 = fun x ↦ B_H (s₀, x) := funext fun x ↦ by simp [H_seg, hseg0]
      rw [hEq0]
      exact anrFixedPointIndex_excision hX (hadm_t s₀) isOpen_interior
        (fun x hxV ↦ hJV_Ω ⟨hs₀_J₁, hxV⟩) fun x hx ↦ hK_in_V s₀ hs₀_J₂ ((hΩ_iff s₀ x).mp hx)
    have hexc_s : idx s = anrFixedPointIndex (H_seg 1) V := by
      have hEq1 : H_seg 1 = fun x ↦ B_H (s, x) := funext fun x ↦ by simp [H_seg, hseg1]
      rw [hEq1]
      exact anrFixedPointIndex_excision hX (hadm_t s) isOpen_interior
        (fun x hxV ↦ hJV_Ω ⟨(hball_sub hs_ball).1, hxV⟩)
        fun x hx ↦ hK_in_V s (hball_sub hs_ball).2 ((hΩ_iff s x).mp hx)
    exact hexc_s.trans ((anrFixedPointIndex_homotopy hX hH_adm).symm.trans hexc_s₀.symm)
  · simp [multivaluedFixedPointIndex_of_not_anr hX]

/-- Closedness of the total fixed-point locus `{p : unitInterval × X | p.2 ∈ fixedPoints (H_t p.1)}`
for any continuous multivalued homotopy `H`. -/
theorem isClosed_homotopyFixedPoints {Y : Type*} [TopologicalSpace Y] [T2Space Y] {J : Type*}
    [Finite J] (H : C(unitInterval × Y, UnorderedConfigurationSpace Y J)) :
    IsClosed {p : unitInterval × Y |
      p.2 ∈ UnorderedConfigurationSpace.fixedPoints (multivaluedHomotopySlice H p.1)} := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr fun p₀ hp₀ ↦ ?_
  obtain ⟨W, G, hW_open, hp₀W, hG⟩ :=
    UnorderedConfigurationSpace.exists_isOpen_ordered_lift_at H p₀
  have hne : ∀ j : J, G ⟨p₀, hp₀W⟩ j ≠ p₀.2 := fun j hEq ↦ hp₀ <| by
    change p₀.2 ∈ (H p₀).support
    rw [← hG ⟨p₀, hp₀W⟩, UnorderedConfigurationSpace.mem_support_mk]; exact ⟨j, hEq⟩
  let V_sub : Set W := ⋂ j : J, {w : W | G w j ≠ w.val.2}
  have hV_open : IsOpen V_sub := isOpen_iInter_of_finite fun j ↦
    isOpen_ne_fun ((OrderedConfigurationSpace.continuous_eval j).comp G.continuous)
      (continuous_snd.comp continuous_subtypeVal)
  refine ⟨Subtype.val '' V_sub, ?_, hW_open.isOpenMap_subtypeVal _ hV_open,
    ⟨⟨p₀, hp₀W⟩, mem_iInter.mpr hne, rfl⟩⟩
  rintro _ ⟨w, hwV, rfl⟩ hfix
  change w.val.2 ∈ (H w.val).support at hfix
  rw [← hG w, UnorderedConfigurationSpace.mem_support_mk] at hfix
  obtain ⟨j, hj⟩ := hfix; exact mem_iInter.mp hwV j hj

/-- **Global Schirmer fixed-point index homotopy invariance**: homotopic multivalued maps have
equal global fixed-point index. -/
theorem multivaluedFixedPointIndex_fixedPoints_homotopy
    {f₀ f₁ : C(X, UnorderedConfigurationSpace X I)} (h : f₀.Homotopic f₁) :
    multivaluedFixedPointIndex f₀ (UnorderedConfigurationSpace.fixedPoints f₀) =
      multivaluedFixedPointIndex f₁ (UnorderedConfigurationSpace.fixedPoints f₁) := by
  obtain ⟨H⟩ := h
  have hslice0 : multivaluedHomotopySlice H.toContinuousMap 0 = f₀ :=
    ContinuousMap.ext fun x ↦ H.apply_zero x
  have hslice1 : multivaluedHomotopySlice H.toContinuousMap 1 = f₁ :=
    ContinuousMap.ext fun x ↦ H.apply_one x
  have hhom := multivaluedFixedPointIndex_homotopy_slice H.toContinuousMap
    (fun t ↦ UnorderedConfigurationSpace.fixedPoints
      (multivaluedHomotopySlice H.toContinuousMap t))
    (fun _ ↦ Subset.rfl) (isClosed_homotopyFixedPoints H.toContinuousMap).isCompact (by simp) 0 1
  simpa only [hslice0, hslice1] using hhom

end HomotopyInvariance

/-! ### 6. Total-Space Metrizability and ANR Inheritance for Regular Coverings -/

section CoveringMetrizability

open scoped Pointwise

/-- Local homeomorphisms pull back `LocallyCompactSpace`. -/
theorem locallyCompactSpace_of_isLocalHomeomorph {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [LocallyCompactSpace X] {p : E → X} (hp : IsLocalHomeomorph p) :
    LocallyCompactSpace E where
  local_compact_nhds e U hU := by
    obtain ⟨φ, he_src, _⟩ := hp e
    have _ : LocallyCompactSpace ↥φ.target := φ.open_target.locallyCompactSpace
    have _ : LocallyCompactSpace ↥φ.source :=
      φ.toHomeomorphSourceTarget.isClosedEmbedding.locallyCompactSpace
    obtain ⟨K, hK_nhds, hK_sub, hK_comp⟩ :=
      local_compact_nhds (continuous_subtypeVal.continuousAt.preimage_mem_nhds
        (x := (⟨e, he_src⟩ : ↥φ.source)) hU)
    exact ⟨Subtype.val '' K, φ.open_source.isOpenMap_subtypeVal.image_mem_nhds hK_nhds,
      image_subset_iff.mpr hK_sub, hK_comp.image continuous_subtypeVal⟩

private lemma isInducing_restrict_of_isOpen_injOn {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp_cont : Continuous p) (hp_open : IsOpenMap p)
    {V : Set E} (hV_o : IsOpen V) (hV_inj : Set.InjOn p V) :
    IsInducing (fun z : ↥V ↦ p z.val) := by
  refine isInducing_iff_nhds.mpr fun z ↦ le_antisymm
    ((hp_cont.comp continuous_subtypeVal).continuousAt.tendsto.le_comap) ?_
  refine Filter.le_def.mpr fun S hS ↦ ?_
  obtain ⟨O, hOS, hO_open, hzO⟩ := mem_nhds_iff.mp hS
  refine ⟨p '' (Subtype.val '' O),
    (hp_open _ (hV_o.isOpenMap_subtypeVal _ hO_open)).mem_nhds ⟨z.val, ⟨z, hzO, rfl⟩, rfl⟩, ?_⟩
  rintro w ⟨_, ⟨u, huO, rfl⟩, hpuw⟩
  exact hOS (Subtype.ext (hV_inj u.property w.property hpuw) ▸ huO)

/-- Over a compact metric space `X`, the deck group `π` of any quotient covering map
`hp : IsQuotientCoveringMap p π` with nonempty preconnected total space `E` is countable. -/
theorem countable_of_isQuotientCoveringMap {E : Type u} [TopologicalSpace E] [PreconnectedSpace E]
    [Nonempty E] {X : Type v} [MetricSpace X] [CompactSpace X] {p : E → X}
    {π : Type*} [Group π] [MulAction π E] (hp : IsQuotientCoveringMap p π) :
    Countable π := by
  classical
  have _ := hp.toContinuousConstSMul
  have hlocal : ∀ e : E, ∃ V : Set E, IsOpen V ∧ e ∈ V ∧ SecondCountableTopology ↥V ∧
      ∀ g h : π, ((g • V) ∩ (h • V)).Nonempty → g = h := fun e ↦ by
    obtain ⟨φ, he_src, hp_eq⟩ := hp.isCoveringMap.isLocalHomeomorph e
    obtain ⟨W, hW_nhds, hW_disj⟩ := hp.disjoint e
    let V : Set E := interior W ∩ φ.source
    have hV_o : IsOpen V := isOpen_interior.inter φ.open_source
    have hV_inj : Set.InjOn p V := fun _ ha _ hb hab ↦ φ.injOn ha.2 hb.2 (by rwa [← hp_eq])
    refine ⟨V, hV_o, ⟨mem_interior_iff_mem_nhds.mpr hW_nhds, he_src⟩,
      (isInducing_restrict_of_isOpen_injOn hp.continuous hp.isOpenQuotientMap.isOpenMap
        hV_o hV_inj).secondCountableTopology, fun g h ⟨z, ⟨u, huV, hgu⟩, ⟨v, hvV, hhv⟩⟩ ↦ ?_⟩
    change g • u = z at hgu; change h • v = z at hhv
    have hgh : (h⁻¹ * g) • u = v := by rw [mul_smul, hgu, ← hhv, inv_smul_smul]
    exact (inv_mul_eq_one.mp
      (hW_disj (h⁻¹ * g) ⟨v, ⟨u, interior_subset huV.1, hgh⟩, interior_subset hvV.1⟩)).symm
  choose V hV_o heV hV_sc hV_disj using hlocal
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover (fun e ↦ p '' V e)
    (fun e ↦ hp.isOpenQuotientMap.isOpenMap _ (hV_o e)) fun x _ ↦ by
      obtain ⟨e, rfl⟩ := hp.surjective x; exact mem_iUnion.mpr ⟨e, e, heV e, rfl⟩
  have hE_cov : ∀ y : E, ∃ g : π, ∃ e ∈ s, y ∈ g • V e := fun y ↦ by
    obtain ⟨e, hes, z, hzV, hpzy⟩ := mem_iUnion₂.mp (hs_cov (mem_univ (p y)))
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp hpzy.symm
    exact ⟨g, e, hes, z, hzV, rfl⟩
  obtain ⟨_, e₀, he₀s, _⟩ := hE_cov (Classical.arbitrary E)
  have hstep_count : ∀ (g : π) (e e' : E),
      {h : π | ((g • V e) ∩ (h • V e')).Nonempty}.Countable := fun g e e' ↦ by
    have _ : SecondCountableTopology ↥(V e) := hV_sc e
    have _ : SecondCountableTopology ↥(g • V e) :=
      ((Homeomorph.smul g).image (V e)).symm.isInducing.secondCountableTopology
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense ↥(g • V e)
    let T := {h : π | ((g • V e) ∩ (h • V e')).Nonempty}
    have hex_d : ∀ h : T, ∃ d : D, (d.val : E) ∈ h.val • V e' := fun ⟨h, z, hzg, hzh⟩ ↦ by
      have hO_o : IsOpen (Subtype.val ⁻¹' (h • V e') : Set ↥(g • V e)) :=
        ((Homeomorph.smul h).isOpenMap _ (hV_o e')).preimage continuous_subtypeVal
      obtain ⟨w, hwO, hwD⟩ :=
        hD_dense.inter_open_nonempty (Subtype.val ⁻¹' (h • V e')) hO_o ⟨⟨z, hzg⟩, hzh⟩
      exact ⟨⟨w, hwD⟩, hwO⟩
    choose d_of hd_mem using hex_d
    have hinj : Function.Injective d_of := fun h₁ h₂ hd ↦ Subtype.ext <|
      hV_disj e' h₁.val h₂.val ⟨(d_of h₁).val.val, hd_mem h₁, hd ▸ hd_mem h₂⟩
    have _ : Countable D := hD_count.to_subtype
    have _ : Countable T := Function.Injective.countable hinj
    exact Set.countable_coe_iff.mp inferInstance
  let A : ℕ → Set π := Nat.rec {1} fun _ An ↦
    An ∪ ⋃ g ∈ An, ⋃ e ∈ s, ⋃ e' ∈ s, {h : π | ((g • V e) ∩ (h • V e')).Nonempty}
  have hA_count : ∀ n, (A n).Countable := fun n ↦ by
    induction n with
    | zero => exact countable_singleton 1
    | succ n ih => exact ih.union (ih.biUnion fun g _ ↦ s.countable_toSet.biUnion fun e _ ↦
        s.countable_toSet.biUnion fun e' _ ↦ hstep_count g e e')
  let A_inf : Set π := ⋃ n, A n
  let Ω : Set E := ⋃ g ∈ A_inf, ⋃ e ∈ s, g • V e
  let Ω' : Set E := ⋃ g ∈ A_infᶜ, ⋃ e ∈ s, g • V e
  have hΩ_o : IsOpen Ω := isOpen_biUnion fun g _ ↦ isOpen_biUnion fun e _ ↦
    (Homeomorph.smul g).isOpenMap _ (hV_o e)
  have hΩ'_o : IsOpen Ω' := isOpen_biUnion fun g _ ↦ isOpen_biUnion fun e _ ↦
    (Homeomorph.smul g).isOpenMap _ (hV_o e)
  have hcov : univ ⊆ Ω ∪ Ω' := fun y _ ↦ by
    obtain ⟨g, e, hes, hyg⟩ := hE_cov y
    exact (em (g ∈ A_inf)).imp
      (fun hg ↦ mem_iUnion₂.mpr ⟨g, hg, mem_iUnion₂.mpr ⟨e, hes, hyg⟩⟩)
      (fun hg ↦ mem_iUnion₂.mpr ⟨g, hg, mem_iUnion₂.mpr ⟨e, hes, hyg⟩⟩)
  have hdisj : Disjoint Ω Ω' := disjoint_left.mpr fun z hzΩ hzΩ' ↦ by
    obtain ⟨g, hgA, e, hes, hzg⟩ := by simpa only [Ω, mem_iUnion] using hzΩ
    obtain ⟨h, hhnot, e', he's, hzh⟩ := by simpa only [Ω', mem_iUnion] using hzΩ'
    obtain ⟨n, hgn⟩ := mem_iUnion.mp hgA
    exact hhnot (mem_iUnion.mpr ⟨n + 1, Or.inr (mem_iUnion₂.mpr ⟨g, hgn,
      mem_iUnion₂.mpr ⟨e, hes, mem_iUnion₂.mpr ⟨e', he's, z, hzg, hzh⟩⟩⟩)⟩)
  have hΩ_ne : (univ ∩ Ω).Nonempty := ⟨e₀, trivial, mem_iUnion₂.mpr ⟨1,
    mem_iUnion.mpr ⟨0, mem_singleton 1⟩, mem_iUnion₂.mpr ⟨e₀, he₀s, by simpa using heV e₀⟩⟩⟩
  have hΩ'_empty : univ ∩ Ω' = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne' ↦
    absurd (isPreconnected_univ Ω Ω' hΩ_o hΩ'_o hcov hΩ_ne hne')
      (by simp [disjoint_iff_inter_eq_empty.mp hdisj])
  have hA_univ : A_inf = univ := eq_univ_of_forall fun h ↦ by
    have hmem : h • e₀ ∈ Ω := (hcov (mem_univ (h • e₀))).resolve_right fun h2 ↦
      eq_empty_iff_forall_notMem.mp hΩ'_empty (h • e₀) ⟨trivial, h2⟩
    obtain ⟨g, hgA, e, hes, hze⟩ := by simpa only [Ω, mem_iUnion] using hmem
    obtain ⟨n, hgn⟩ := mem_iUnion.mp hgA
    exact mem_iUnion.mpr ⟨n + 1, Or.inr (mem_iUnion₂.mpr ⟨g, hgn, mem_iUnion₂.mpr ⟨e, hes,
      mem_iUnion₂.mpr ⟨e₀, he₀s, h • e₀, hze, e₀, heV e₀, rfl⟩⟩⟩)⟩
  exact countable_univ_iff.mp (hA_univ ▸ countable_iUnion hA_count)

/-- Over a compact metric space `X`, any nonempty preconnected Hausdorff regular covering space `E`
is automatically metrizable (`MetrizableSpace E`). -/
theorem metrizableSpace_of_isQuotientCoveringMap {E : Type u} [TopologicalSpace E] [T2Space E]
    [PreconnectedSpace E] [Nonempty E] {X : Type v} [MetricSpace X] [CompactSpace X] {p : E → X}
    {π : Type*} [Group π] [MulAction π E] (hp : IsQuotientCoveringMap p π) :
    MetrizableSpace E := by
  classical
  have _ : Countable π := countable_of_isQuotientCoveringMap hp
  have _ := hp.toContinuousConstSMul
  have _ : LocallyCompactSpace E :=
    locallyCompactSpace_of_isLocalHomeomorph hp.isCoveringMap.isLocalHomeomorph
  have hlocal : ∀ e : E, ∃ V : Set E, IsOpen V ∧ e ∈ V ∧ SecondCountableTopology ↥V := fun e ↦ by
    obtain ⟨φ, he_src, hp_eq⟩ := hp.isCoveringMap.isLocalHomeomorph e
    have hinj : Set.InjOn p φ.source := fun _ ha _ hb hab ↦ φ.injOn ha hb (by rwa [← hp_eq])
    exact ⟨φ.source, φ.open_source, he_src,
      (isInducing_restrict_of_isOpen_injOn hp.continuous hp.isOpenQuotientMap.isOpenMap
        φ.open_source hinj).secondCountableTopology⟩
  choose V hV_o heV hV_sc using hlocal
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover (fun e ↦ p '' V e)
    (fun e ↦ hp.isOpenQuotientMap.isOpenMap _ (hV_o e)) fun x _ ↦ by
      obtain ⟨e, rfl⟩ := hp.surjective x; exact mem_iUnion.mpr ⟨e, e, heV e, rfl⟩
  let idx := π × ↥s
  let U : idx → Set E := fun ge ↦ ge.1 • V ge.2.val
  have hU_o : ∀ i : idx, IsOpen (U i) := fun ge ↦ (Homeomorph.smul ge.1).isOpenMap _ (hV_o ge.2.val)
  have hU_sc : ∀ i : idx, SecondCountableTopology ↥(U i) := fun ge ↦ by
    have _ := hV_sc ge.2.val
    exact ((Homeomorph.smul ge.1).image (V ge.2.val)).symm.isInducing.secondCountableTopology
  let 𝓑 : Set (Set E) := ⋃ i : idx,
    (fun b : Set ↥(U i) ↦ Subtype.val '' b) '' @countableBasis ↥(U i) _ (hU_sc i)
  have h𝓑_count : 𝓑.Countable := countable_iUnion fun i ↦
    (@countable_countableBasis ↥(U i) _ (hU_sc i)).image _
  have h𝓑_basis : IsTopologicalBasis 𝓑 := isTopologicalBasis_of_isOpen_of_nhds
    (fun B hB ↦ by
      obtain ⟨i, b, hb, rfl⟩ := mem_iUnion.mp hB
      let _ := hU_sc i
      exact (hU_o i).isOpenMap_subtypeVal _ (isOpen_of_mem_countableBasis hb))
    fun y O hyO hO_o ↦ by
      obtain ⟨e, hes, z, hzV, hpzy⟩ := mem_iUnion₂.mp (hs_cov (mem_univ (p y)))
      obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp hpzy.symm
      let i : idx := (g, ⟨e, hes⟩)
      have hyUi : g • z ∈ U i := ⟨z, hzV, rfl⟩
      have hyO' : (⟨g • z, hyUi⟩ : ↥(U i)) ∈ Subtype.val ⁻¹' O := hyO
      let _ := hU_sc i
      obtain ⟨b, hb_mem, hyb, hb_sub⟩ :=
        (isBasis_countableBasis ↥(U i)).exists_subset_of_mem_open hyO'
          (hO_o.preimage continuous_subtypeVal)
      exact ⟨Subtype.val '' b, mem_iUnion.mpr ⟨i, b, hb_mem, rfl⟩, ⟨⟨g • z, hyUi⟩, hyb, rfl⟩,
        image_subset_iff.mpr hb_sub⟩
  have _ : SecondCountableTopology E := ⟨⟨𝓑, h𝓑_count, h𝓑_basis.eq_generateFrom⟩⟩
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable E

/-- Over a compact metrizable ANR `X`, any nonempty preconnected Hausdorff regular covering space
`E` is in `IsAbsoluteNeighborhoodRetractForMetrizable`. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_of_isQuotientCoveringMap
    {E : Type u} [TopologicalSpace E] [T2Space E] [PreconnectedSpace E] [Nonempty E]
    {X : Type v} [MetricSpace X] [CompactSpace X] {p : E → X}
    {π : Type*} [Group π] [MulAction π E] (hp : IsQuotientCoveringMap p π)
    (hX : IsAbsoluteNeighborhoodRetractForMetrizable X) :
    IsAbsoluteNeighborhoodRetractForMetrizable E := by
  have _ : MetrizableSpace E := metrizableSpace_of_isQuotientCoveringMap hp
  exact hp.isCoveringMap.isAbsoluteNeighborhoodRetractForMetrizable hX

end CoveringMetrizability

end Dynamics
