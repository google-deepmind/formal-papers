module

public import PaperLib.Topology.Connected.TopologicalGraph
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Taut Open Covers, Three-Cycle-Free Covers, and Free Arc Families on Topological Graphs

This module develops taut open covers (`TopologicalSpace.IsTautCover`), cover cores
(`TopologicalSpace.coverCore`), three-cycle-free covers (`TopologicalSpace.IsNoThreeCycleCover`),
Čech nerves (`TopologicalSpace.coverNerve`, `TopologicalSpace.coverNerveComplex`), small-mesh
taut no-three-cycle open covers with edge-bridges on metric topological graphs
(`TopologicalSpace.IsTopologicalGraph.exists_taut_open_cover`), and pairwise-disjoint free arc
neighborhoods inside prescribed open sets
(`TopologicalSpace.IsTopologicalGraph.exists_pairwiseDisjoint_freeArcs`).

## Main declarations

- `coverCore`, `coverCore_def`, `mem_coverCore_iff`, `coverCore_subset`, `isOpen_coverCore`,
  `eq_of_mem_coverCore_of_mem`, `coverCore_preimage_subset`.
- `IsTautCover`, `isTautCover_def`, `isTautCover_iff`,
  `IsTautCover.of_forall_coverCore_nonempty`, `IsTautCover.preimage`.
- `IsNoThreeCycleCover`, `isNoThreeCycleCover_def`, `isNoThreeCycleCover_iff`,
  `IsNoThreeCycleCover.inter_eq_empty`, `IsNoThreeCycleCover.preimage`.
- `coverNerve`, `coverNerve_def`, `mem_coverNerve_iff`, `coverNerveComplex`,
  `coverNerveComplex_def`, `mem_coverNerveComplex_iff`,
  `IsNoThreeCycleCover.card_le_two_of_mem_coverNerve`.
- `IsTopologicalGraph.exists_taut_open_cover`,
  `IsTopologicalGraph.exists_pairwiseDisjoint_freeArcs`.
- `exists_nontrivial_isTautCover`, `exists_nontrivial_not_isTautCover`,
  `exists_nontrivial_isNoThreeCycleCover`, `exists_nontrivial_not_isNoThreeCycleCover`.

## References

* Jonathan Meddaugh, Elyssa Stephens, *Shadowing and inverse shadowing in spaces retractable
  onto graphs*, arXiv:2608.28845 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace TopologicalSpace

section CoverCoreAndTautCovers

open Set Function

variable {X G ι : Type*}

/-- The core of the `i`-th member of an indexed family `U : ι → Set X`, consisting of points in
`U i` outside the closures of all other members `U j` (`j ≠ i`). -/
@[expose] def coverCore [TopologicalSpace X] (U : ι → Set X) (i : ι) : Set X :=
  U i \ ⋃ (j : ι) (_ : j ≠ i), closure (U j)

lemma coverCore_def [TopologicalSpace X] (U : ι → Set X) (i : ι) :
    coverCore U i = U i \ ⋃ (j : ι) (_ : j ≠ i), closure (U j) := rfl

@[simp, grind =]
lemma mem_coverCore_iff [TopologicalSpace X] {U : ι → Set X} {i : ι} {x : X} :
    x ∈ coverCore U i ↔ x ∈ U i ∧ ∀ j : ι, j ≠ i → x ∉ closure (U j) := by
  simp [coverCore]

/-- The core of each member `U i` is contained in `U i`. -/
lemma coverCore_subset [TopologicalSpace X] (U : ι → Set X) (i : ι) : coverCore U i ⊆ U i :=
  sdiff_subset

/-- For any finite family of open sets `U : ι → Set X`, each core `coverCore U i` is open. -/
lemma isOpen_coverCore [TopologicalSpace X] [Finite ι] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (i : ι) : IsOpen (coverCore U i) := by
  rw [coverCore_def]
  exact (hU i).sdiff <|
    isClosed_iUnion_of_finite fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closure

/-- If `x` lies in `coverCore U i` and in `U j`, then `j = i`. -/
lemma eq_of_mem_coverCore_of_mem [TopologicalSpace X] {U : ι → Set X} {i j : ι} {x : X}
    (hxi : x ∈ coverCore U i) (hxj : x ∈ U j) : j = i := by
  by_contra hji
  exact (mem_coverCore_iff.mp hxi).2 j hji (subset_closure hxj)

/-- Pulling back a cover along a continuous retraction `r : X → G` with section `s : G → X`
preserves membership in `coverCore` via `s`. -/
lemma coverCore_preimage_subset [TopologicalSpace X] [TopologicalSpace G]
    {r : X → G} (hr : Continuous r) {s : G → X} (hrs : ∀ y, r (s y) = y)
    (V : ι → Set G) (i : ι) :
    ∀ y ∈ coverCore V i, s y ∈ coverCore (fun k ↦ r ⁻¹' V k) i := by
  intro y hy
  obtain ⟨hyV, hy_not⟩ := mem_coverCore_iff.mp hy
  refine mem_coverCore_iff.mpr ⟨?_, fun j hji hcl ↦ ?_⟩
  · simpa [hrs y] using hyV
  · have hr_mem : r (s y) ∈ closure (V j) := hr.closure_preimage_subset (V j) hcl
    rw [hrs y] at hr_mem
    exact hy_not j hji hr_mem

/-- A family `U : ι → Set X` is a *taut cover* of `X` if it covers `X`, every nonempty closure
intersection `closure (U i) ∩ closure (U j)` implies `U i ∩ U j` is nonempty, and no proper
subfamily covers `X`. -/
@[expose] def IsTautCover [TopologicalSpace X] (U : ι → Set X) : Prop :=
  (⋃ i, U i) = Set.univ ∧
    (∀ i j : ι, (closure (U i) ∩ closure (U j)).Nonempty → (U i ∩ U j).Nonempty) ∧
    ∀ s : Set ι, (⋃ i ∈ s, U i) = Set.univ → s = Set.univ

lemma isTautCover_def [TopologicalSpace X] (U : ι → Set X) :
    IsTautCover U =
      ((⋃ i, U i) = Set.univ ∧
        (∀ i j : ι, (closure (U i) ∩ closure (U j)).Nonempty → (U i ∩ U j).Nonempty) ∧
        ∀ s : Set ι, (⋃ i ∈ s, U i) = Set.univ → s = Set.univ) := rfl

lemma isTautCover_iff [TopologicalSpace X] {U : ι → Set X} :
    IsTautCover U ↔
      (⋃ i, U i) = Set.univ ∧
        (∀ i j : ι, (closure (U i) ∩ closure (U j)).Nonempty → (U i ∩ U j).Nonempty) ∧
        ∀ s : Set ι, (⋃ i ∈ s, U i) = Set.univ → s = Set.univ := Iff.rfl

/-- A cover `U : ι → Set X` whose closures meet only when the sets meet and whose cores
`coverCore U i` are all nonempty is taut. -/
theorem IsTautCover.of_forall_coverCore_nonempty [TopologicalSpace X] {U : ι → Set X}
    (huniv : (⋃ i, U i) = Set.univ) (hcore : ∀ i, (coverCore U i).Nonempty)
    (hcl : ∀ i j : ι, (closure (U i) ∩ closure (U j)).Nonempty → (U i ∩ U j).Nonempty) :
    IsTautCover U := by
  refine isTautCover_iff.mpr ⟨huniv, hcl, fun s hs ↦ Set.eq_univ_iff_forall.mpr fun i ↦ ?_⟩
  obtain ⟨x, hx_core⟩ := hcore i
  have hx_univ : x ∈ ⋃ j ∈ s, U j := hs ▸ Set.mem_univ x
  obtain ⟨j, hjs, hxj⟩ := Set.mem_iUnion₂.mp hx_univ
  rwa [← eq_of_mem_coverCore_of_mem hx_core hxj]

/-- Pulling back a taut cover with nonempty cores along a continuous retraction `r : X → G` with
section `s : G → X` produces a taut cover of `X`. -/
theorem IsTautCover.preimage [TopologicalSpace X] [TopologicalSpace G]
    {r : X → G} (hr : Continuous r) {s : G → X} (hrs : ∀ y, r (s y) = y)
    {V : ι → Set G} (hV : IsTautCover V) (hcore : ∀ i, (coverCore V i).Nonempty) :
    IsTautCover (fun i ↦ r ⁻¹' V i) := by
  obtain ⟨hV_univ, hV_cl, _⟩ := isTautCover_iff.mp hV
  refine IsTautCover.of_forall_coverCore_nonempty ?_ (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · rw [← Set.preimage_iUnion, hV_univ, Set.preimage_univ]
  · obtain ⟨y, hy⟩ := hcore i
    exact ⟨s y, coverCore_preimage_subset hr hrs V i y hy⟩
  · obtain ⟨x, hxi, hxj⟩ := hij
    have hcl_V : (closure (V i) ∩ closure (V j)).Nonempty :=
      ⟨r x, hr.closure_preimage_subset (V i) hxi, hr.closure_preimage_subset (V j) hxj⟩
    obtain ⟨y, hyi, hyj⟩ := hV_cl i j hcl_V
    exact ⟨s y, by simpa [hrs y] using hyi, by simpa [hrs y] using hyj⟩

/-- A family `U : ι → Set X` has *no three-cycles* if no three distinct indices `i, j, l`
satisfy `(U i ∩ U j).Nonempty`, `(U j ∩ U l).Nonempty`, and `(U i ∩ U l).Nonempty`. -/
@[expose] def IsNoThreeCycleCover (U : ι → Set X) : Prop :=
  ∀ i j l : ι, i ≠ j → j ≠ l → i ≠ l →
    (U i ∩ U j).Nonempty → (U j ∩ U l).Nonempty → ¬ (U i ∩ U l).Nonempty

lemma isNoThreeCycleCover_def (U : ι → Set X) :
    IsNoThreeCycleCover U =
      (∀ i j l : ι, i ≠ j → j ≠ l → i ≠ l →
        (U i ∩ U j).Nonempty → (U j ∩ U l).Nonempty → ¬ (U i ∩ U l).Nonempty) := rfl

lemma isNoThreeCycleCover_iff {U : ι → Set X} :
    IsNoThreeCycleCover U ↔
      ∀ i j l : ι, i ≠ j → j ≠ l → i ≠ l →
        (U i ∩ U j).Nonempty → (U j ∩ U l).Nonempty → ¬ (U i ∩ U l).Nonempty := Iff.rfl

/-- In a cover with no three-cycles, any three distinct members have empty triple intersection. -/
lemma IsNoThreeCycleCover.inter_eq_empty {U : ι → Set X} (hU : IsNoThreeCycleCover U)
    {i j l : ι} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) : U i ∩ U j ∩ U l = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨⟨hxi, hxj⟩, hxl⟩
  exact (isNoThreeCycleCover_iff.mp hU) i j l hij hjl hil
    ⟨x, hxi, hxj⟩ ⟨x, hxj, hxl⟩ ⟨x, hxi, hxl⟩

/-- Pulling back a three-cycle-free cover along a map `r : X → G` admitting a right inverse
`s : G → X` preserves `IsNoThreeCycleCover`. -/
theorem IsNoThreeCycleCover.preimage {r : X → G} {s : G → X} (_hrs : ∀ y, r (s y) = y)
    {V : ι → Set G} (hV : IsNoThreeCycleCover V) :
    IsNoThreeCycleCover (fun i ↦ r ⁻¹' V i) := by
  intro i j l hij hjl hil ⟨x₁, hx₁i, hx₁j⟩ ⟨x₂, hx₂j, hx₂l⟩ ⟨x₃, hx₃i, hx₃l⟩
  exact (isNoThreeCycleCover_iff.mp hV) i j l hij hjl hil
    ⟨r x₁, hx₁i, hx₁j⟩ ⟨r x₂, hx₂j, hx₂l⟩ ⟨r x₃, hx₃i, hx₃l⟩

/-- The Čech nerve of `U : ι → Set X` as a pre-abstract simplicial complex whose faces are the
nonempty finite subsets `s : Finset ι` with nonempty intersection `⋂ i ∈ s, U i`. -/
@[expose] def coverNerve (U : ι → Set X) : PreAbstractSimplicialComplex ι where
  faces := {s : Finset ι | s.Nonempty ∧ (⋂ i ∈ s, U i).Nonempty}
  isRelLowerSet_faces := fun _ ⟨hs, hinter⟩ ↦
    ⟨hs, fun _ hts ht ↦ ⟨ht, hinter.mono (Set.biInter_subset_biInter_left hts)⟩⟩

lemma coverNerve_def (U : ι → Set X) :
    (coverNerve U).faces = {s : Finset ι | s.Nonempty ∧ (⋂ i ∈ s, U i).Nonempty} := rfl

@[simp, grind =]
lemma mem_coverNerve_iff {U : ι → Set X} {s : Finset ι} :
    s ∈ coverNerve U ↔ s.Nonempty ∧ (⋂ i ∈ s, U i).Nonempty := Iff.rfl

/-- When every member of `U : ι → Set X` is nonempty, `coverNerve U` forms an
`AbstractSimplicialComplex ι`. -/
@[expose] def coverNerveComplex {U : ι → Set X} (hU : ∀ i, (U i).Nonempty) :
    AbstractSimplicialComplex ι where
  toPreAbstractSimplicialComplex := coverNerve U
  singleton_mem i := ⟨Finset.singleton_nonempty i, by simpa using hU i⟩

lemma coverNerveComplex_def {U : ι → Set X} (hU : ∀ i, (U i).Nonempty) :
    (coverNerveComplex hU).toPreAbstractSimplicialComplex = coverNerve U := rfl

@[simp, grind =]
lemma mem_coverNerveComplex_iff {U : ι → Set X} (hU : ∀ i, (U i).Nonempty) {s : Finset ι} :
    s ∈ coverNerveComplex hU ↔ s.Nonempty ∧ (⋂ i ∈ s, U i).Nonempty := Iff.rfl

/-- Every face in the Čech nerve of a three-cycle-free cover has cardinality at most `2`. -/
theorem IsNoThreeCycleCover.card_le_two_of_mem_coverNerve {U : ι → Set X}
    (hU : IsNoThreeCycleCover U) {s : Finset ι} (hs : s ∈ coverNerve U) : s.card ≤ 2 := by
  by_contra hcard
  obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_ge hcard)
  obtain ⟨x, hx⟩ := (mem_coverNerve_iff.mp hs).2
  simp only [Set.mem_iInter] at hx
  have hmem : x ∈ U i ∩ U j ∩ U l := ⟨⟨hx i hi, hx j hj⟩, hx l hl⟩
  rw [hU.inter_eq_empty hij hjl hil] at hmem
  exact hmem

end CoverCoreAndTautCovers

end TopologicalSpace

end

namespace TopologicalSpace

section UnitIntervalHelpers

open Set

private lemma isOpen_unitInterval_lt (r : ℝ) : IsOpen {t : unitInterval | (t : ℝ) < r} :=
  isOpen_Iio.preimage continuous_subtypeVal

private lemma isOpen_unitInterval_gt (r : ℝ) : IsOpen {t : unitInterval | r < (t : ℝ)} :=
  isOpen_Ioi.preimage continuous_subtypeVal

private lemma isOpen_unitInterval_Ioo (a b : ℝ) :
    IsOpen {t : unitInterval | a < (t : ℝ) ∧ (t : ℝ) < b} :=
  isOpen_Ioo.preimage continuous_subtypeVal

private lemma isConnected_unitInterval_lt {r : ℝ} (hr0 : 0 < r) :
    IsConnected {t : unitInterval | (t : ℝ) < r} :=
  ⟨⟨(0 : unitInterval), by simpa using hr0⟩,
    OrdConnected.isPreconnected
      ⟨fun _ _ _ hy _ hz ↦ lt_of_le_of_lt (Subtype.coe_le_coe.mpr hz.2) hy⟩⟩

private lemma isConnected_unitInterval_gt {r : ℝ} (hr1 : r < 1) :
    IsConnected {t : unitInterval | r < (t : ℝ)} :=
  ⟨⟨(1 : unitInterval), by simpa using hr1⟩,
    OrdConnected.isPreconnected
      ⟨fun _ hx _ _ _ hz ↦ lt_of_lt_of_le hx (Subtype.coe_le_coe.mpr hz.1)⟩⟩

private lemma isConnected_unitInterval_Ioo {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    IsConnected {t : unitInterval | a < (t : ℝ) ∧ (t : ℝ) < b} :=
  ⟨⟨⟨(a + b) / 2, by linarith, by linarith⟩, by linarith, by linarith⟩,
    OrdConnected.isPreconnected ⟨fun _ hx _ hy _ hz ↦
      ⟨lt_of_lt_of_le hx.1 (Subtype.coe_le_coe.mpr hz.1),
        lt_of_le_of_lt (Subtype.coe_le_coe.mpr hz.2) hy.2⟩⟩⟩

private lemma isCompact_isConnected_unitInterval_Icc {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb1 : b ≤ 1) :
    IsCompact {t : unitInterval | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b} ∧
      IsConnected {t : unitInterval | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b} :=
  ⟨(isClosed_Icc.preimage continuous_subtypeVal).isCompact,
    ⟨⟨⟨a, ha0, hab.trans hb1⟩, le_rfl, hab⟩,
      OrdConnected.isPreconnected ⟨fun _ hx _ hy _ hz ↦
        ⟨hx.1.trans (Subtype.coe_le_coe.mpr hz.1), (Subtype.coe_le_coe.mpr hz.2).trans hy.2⟩⟩⟩⟩

private lemma isCompact_isConnected_unitInterval_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IsCompact {t : unitInterval | (t : ℝ) ≤ b} ∧ IsConnected {t : unitInterval | (t : ℝ) ≤ b} := by
  have heq : {t : unitInterval | (t : ℝ) ≤ b} = {t : unitInterval | 0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ b} := by
    ext t; simp [unitInterval.nonneg t]
  rw [heq]; exact isCompact_isConnected_unitInterval_Icc le_rfl hb0 hb1

private lemma isCompact_isConnected_unitInterval_ge {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsCompact {t : unitInterval | a ≤ (t : ℝ)} ∧ IsConnected {t : unitInterval | a ≤ (t : ℝ)} := by
  have heq : {t : unitInterval | a ≤ (t : ℝ)} = {t : unitInterval | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1} := by
    ext t; simp [unitInterval.le_one t]
  rw [heq]; exact isCompact_isConnected_unitInterval_Icc ha0 ha1 le_rfl

private lemma closure_unitInterval_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    closure {t : unitInterval | (t : ℝ) < r} = {t : unitInterval | (t : ℝ) ≤ r} := by
  refine Subset.antisymm
    (closure_minimal (fun _ (h : _ < r) ↦ le_of_lt h)
      (isClosed_Iic.preimage continuous_subtypeVal))
    fun t (ht : (t : ℝ) ≤ r) ↦ ?_
  rcases lt_or_eq_of_le ht with hlt | heq
  · exact subset_closure hlt
  · rw [Metric.mem_closure_iff]; intro ε hε
    let sv : ℝ := max 0 (r - ε / 2)
    refine ⟨⟨sv, le_max_left _ _, max_le zero_le_one (by linarith)⟩, max_lt hr0 (by linarith), ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, heq,
      abs_of_nonneg (by have : sv ≤ r := max_le hr0.le (by linarith); linarith)]
    linarith [le_max_right 0 (r - ε / 2)]

private lemma closure_unitInterval_gt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    closure {t : unitInterval | r < (t : ℝ)} = {t : unitInterval | r ≤ (t : ℝ)} := by
  refine Subset.antisymm
    (closure_minimal (fun _ (h : r < _) ↦ le_of_lt h)
      (isClosed_Ici.preimage continuous_subtypeVal))
    fun t (ht : r ≤ (t : ℝ)) ↦ ?_
  rcases lt_or_eq_of_le ht with hlt | heq
  · exact subset_closure hlt
  · rw [Metric.mem_closure_iff]; intro ε hε
    let sv : ℝ := min 1 (r + ε / 2)
    refine ⟨⟨sv, le_min zero_le_one (by linarith), min_le_left _ _⟩, lt_min hr1 (by linarith), ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, ← heq,
      abs_of_nonpos (by have : r ≤ sv := le_min hr1.le (by linarith); linarith)]
    linarith [min_le_right 1 (r + ε / 2)]

private lemma closure_unitInterval_Ioo {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    closure {t : unitInterval | a < (t : ℝ) ∧ (t : ℝ) < b} =
      {t : unitInterval | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b} := by
  refine Subset.antisymm
    (closure_minimal (fun _ (h : a < _ ∧ _ < b) ↦ ⟨h.1.le, h.2.le⟩)
      (isClosed_Icc.preimage continuous_subtypeVal))
    fun t ht ↦ ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  let d : ℝ := min ((b - a) / 3) (ε / 2)
  have hd : 0 < d := lt_min (by linarith) (half_pos hε)
  have hd1 : d ≤ (b - a) / 3 := min_le_left _ _
  have hd2 : d ≤ ε / 2 := min_le_right _ _
  rcases lt_or_eq_of_le ht.2 with htb | htb
  · let sv : ℝ := min ((t : ℝ) + d) (((t : ℝ) + b) / 2)
    have hsv_gt : a < sv := lt_min (by linarith [ht.1]) (by linarith [ht.1])
    have hsv_lt : sv < b := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨⟨sv, ha0.trans hsv_gt.le, hsv_lt.le.trans hb1⟩, ⟨hsv_gt, hsv_lt⟩, ?_⟩
    change |(t : ℝ) - sv| < ε
    have hsv_ge : (t : ℝ) ≤ sv := le_min (by linarith) (by linarith)
    have hsv_le : sv ≤ (t : ℝ) + d := min_le_left _ _
    rw [abs_of_nonpos (by linarith)]
    linarith
  · let sv : ℝ := max (b - d) ((a + b) / 2)
    have hsv_gt : a < sv := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hsv_lt : sv < b := max_lt (by linarith) (by linarith)
    refine ⟨⟨sv, ha0.trans hsv_gt.le, hsv_lt.le.trans hb1⟩, ⟨hsv_gt, hsv_lt⟩, ?_⟩
    change |(t : ℝ) - sv| < ε
    have hsv_ge : b - d ≤ sv := le_max_left _ _
    rw [htb, abs_of_nonneg (by linarith [hsv_lt])]
    linarith

private lemma closure_image_of_embedding {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Topology.IsEmbedding f) (S : Set X) :
    closure (f '' S) = f '' closure S :=
  Subset.antisymm
    (closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image hf.continuous).isClosed)
    (image_closure_subset_closure_image hf.continuous)

end UnitIntervalHelpers

section TautGraphCoverHelpers

open Set Function

private noncomputable def gridR (N : ℕ) : ℝ := 1 / (N : ℝ) + 1 / (4 * (N : ℝ))

private noncomputable def gridU (N q : ℕ) : ℝ := ((q : ℝ) + 1) / (N : ℝ) - 1 / (4 * (N : ℝ))

private noncomputable def gridW (N q : ℕ) : ℝ := ((q : ℝ) + 2) / (N : ℝ) + 1 / (4 * (N : ℝ))

private noncomputable def gridM (N q : ℕ) : ℝ := ((q : ℝ) + 3 / 2) / (N : ℝ)

private lemma gridR_eq {N : ℕ} (hN : 0 < N) : gridR N = 5 / (4 * (N : ℝ)) := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; dsimp [gridR]; field_simp; ring

private lemma one_sub_gridR_eq {N : ℕ} (hN : 0 < N) :
    1 - gridR N = (4 * (N : ℝ) - 5) / (4 * (N : ℝ)) := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; dsimp [gridR]; field_simp; ring

private lemma gridU_eq (N q : ℕ) (hN : 0 < N) :
    gridU N q = (4 * (q : ℝ) + 3) / (4 * (N : ℝ)) := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; dsimp [gridU]; field_simp; ring

private lemma gridW_eq (N q : ℕ) (hN : 0 < N) :
    gridW N q = (4 * (q : ℝ) + 9) / (4 * (N : ℝ)) := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; dsimp [gridW]; field_simp; ring

private lemma gridM_eq (N q : ℕ) (hN : 0 < N) :
    gridM N q = (4 * (q : ℝ) + 6) / (4 * (N : ℝ)) := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; dsimp [gridM]; field_simp; ring

private lemma gridW_lt_gridU {N q₁ q₂ : ℕ} (hN : 0 < N) (hq : q₁ + 2 ≤ q₂) :
    gridW N q₁ < gridU N q₂ := by
  rw [gridW_eq N q₁ hN, gridU_eq N q₂ hN, div_lt_div_iff_of_pos_right (by positivity)]
  have : (q₁ : ℝ) + 2 ≤ (q₂ : ℝ) := by exact_mod_cast hq
  linarith

private lemma not_one_sub_gridR_le_gridR {N : ℕ} (hN : 5 ≤ N) : ¬ (1 - gridR N ≤ gridR N) := by
  have hN0 : 0 < N := by omega
  rw [one_sub_gridR_eq hN0, gridR_eq hN0, div_le_div_iff_of_pos_right (by positivity)]
  have : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma not_gridM_le_gridR {N q : ℕ} (hN : 0 < N) : ¬ (gridM N q ≤ gridR N) := by
  rw [gridM_eq N q hN, gridR_eq hN, div_le_div_iff_of_pos_right (by positivity)]
  have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  linarith

private lemma not_one_sub_gridR_le_gridM {N q : ℕ} (hN : 0 < N) (hq : q + 3 ≤ N) :
    ¬ (1 - gridR N ≤ gridM N q) := by
  rw [one_sub_gridR_eq hN, gridM_eq N q hN, div_le_div_iff_of_pos_right (by positivity)]
  have : (q : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hq
  linarith

private lemma mem_arcOpenInterior_of_coe_Ioo {G : Type*} [TopologicalSpace G]
    {e : Set G} {f : unitInterval → G} (hf : Topology.IsEmbedding f) (hrng : Set.range f = e)
    (hend : subEndPoints e = {f 0, f 1}) {s : unitInterval} (hs0 : 0 < (s : ℝ))
    (hs1 : (s : ℝ) < 1) : f s ∈ arcOpenInterior e := by
  refine mem_arcOpenInterior_iff.mpr ⟨hrng ▸ Set.mem_range_self s, fun hsub ↦ ?_⟩
  rw [hend, Set.mem_insert_iff, Set.mem_singleton_iff] at hsub
  rcases hsub with h0 | h1
  · exact hs0.ne' (congrArg Subtype.val (hf.injective h0))
  · exact hs1.ne (congrArg Subtype.val (hf.injective h1))

private lemma eq_edge_of_mem_arcOpenInterior {G : Type*} [TopologicalSpace G]
    {m : ℕ} {e : Fin m → Set G} (he : IsGraphDecomposition e) {a b : Fin m} {x : G}
    (hxa : x ∈ arcOpenInterior (e a)) (hxb : x ∈ e b) : b = a := by
  by_contra hba
  exact (mem_arcOpenInterior_iff.mp hxa).2
    (he.2.2 a b (Ne.symm hba) ⟨(mem_arcOpenInterior_iff.mp hxa).1, hxb⟩).1

private lemma exists_graph_mesh_params {G : Type*} [MetricSpace G] (hG : IsTopologicalGraph G)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (e : Fin m → Set G) (f : Fin m → unitInterval → G) (N : ℕ),
      IsGraphDecomposition e ∧
      (∀ a, Topology.IsEmbedding (f a) ∧ Set.range (f a) = e a) ∧
      5 ≤ N ∧
      ∀ a (s t : unitInterval), |(s : ℝ) - (t : ℝ)| ≤ 2 / (N : ℝ) →
        dist (f a s) (f a t) < γ / 4 := by
  have : CompactSpace G := hG.compactSpace
  have : ConnectedSpace G := hG.connectedSpace
  have : Nonempty G := inferInstance
  obtain ⟨m, e, he⟩ := hG.2.2.2
  have hm : 0 < m := he.pos
  have hex : ∀ a : Fin m, ∃ f : unitInterval → G,
      Topology.IsEmbedding f ∧ Set.range f = e a := fun a ↦ by
    obtain ⟨_, _, _, harc, _⟩ := (he.2.1 a).exists_isArcBetween
    obtain ⟨f, hf, hrng, _, _⟩ := isArcBetween_iff.mp harc
    exact ⟨f, hf, hrng⟩
  choose f hf hrng using hex
  have hunif : ∀ a : Fin m, ∃ η : ℝ, 0 < η ∧
      ∀ s t : unitInterval, dist s t < η → dist (f a s) (f a t) < γ / 4 := fun a ↦
    Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (hf a).continuous) (γ / 4) (by positivity)
  choose η hη hη_dist using hunif
  let a₀ : Fin m := ⟨0, hm⟩
  let η₀ : ℝ := Finset.univ.inf' ⟨a₀, Finset.mem_univ a₀⟩ η
  have hη₀ : 0 < η₀ := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hη a
  let N : ℕ := max 5 (Nat.ceil (3 / η₀))
  have hN5 : 5 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨m, hm, e, f, N, he, fun a ↦ ⟨hf a, hrng a⟩, hN5, fun a s t hst ↦ hη_dist a s t ?_⟩
  have h3N : 3 / η₀ ≤ (N : ℝ) :=
    (Nat.le_ceil (3 / η₀)).trans (by exact_mod_cast le_max_right 5 (Nat.ceil (3 / η₀)))
  have hη₀_ge : 3 / (N : ℝ) ≤ η₀ :=
    (div_le_iff₀ hN_pos).mpr (mul_comm η₀ (N : ℝ) ▸ (div_le_iff₀ hη₀).mp h3N)
  have hηa_ge : η₀ ≤ η a := Finset.inf'_le η (Finset.mem_univ a)
  have h23 : 2 / (N : ℝ) < 3 / (N : ℝ) := div_lt_div_of_pos_right (by norm_num) hN_pos
  rw [Subtype.dist_eq, Real.dist_eq]
  linarith

end TautGraphCoverHelpers

end TopologicalSpace

public section

namespace TopologicalSpace

section TautGraphCover

open Set Function

/-- On any metric topological graph `G` and any `γ > 0`, there exist `k > 0` and a finite open
cover `V : Fin k → Set G` by connected sets of diameter `< γ` with nonempty cores `coverCore V i`
such that `V` is a taut cover (`IsTautCover V`), has no three-cycles (`IsNoThreeCycleCover V`),
and satisfies the edge-bridge property between every pair of intersecting distinct members. -/
theorem IsTopologicalGraph.exists_taut_open_cover
    {G : Type*} [MetricSpace G] (hG : IsTopologicalGraph G) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (k : ℕ) (_ : 0 < k) (V : Fin k → Set G),
      (∀ i, IsOpen (V i)) ∧
      (⋃ i, V i) = Set.univ ∧
      (∀ i, IsConnected (V i)) ∧
      (∀ i, Bornology.IsBounded (V i) ∧ Metric.diam (V i) < γ) ∧
      (∀ i, (coverCore V i).Nonempty) ∧
      IsTautCover V ∧
      IsNoThreeCycleCover V ∧
      ∀ j t : Fin k, j ≠ t → (V j ∩ V t).Nonempty →
        ∃ p ∈ coverCore V j, ∃ J : Set G,
          IsCompact J ∧ IsConnected J ∧ p ∈ J ∧ (J ∩ V t).Nonempty ∧
            ∀ l : Fin k, l ≠ j → l ≠ t → Disjoint J (closure (V l)) := by
  have : CompactSpace G := hG.compactSpace
  have : T2Space G := hG.t2Space
  obtain ⟨m, hm, e, f, N, he, hf_spec, hN5, hmesh⟩ := exists_graph_mesh_params hG hγ
  have hf : ∀ a, Topology.IsEmbedding (f a) := fun a ↦ (hf_spec a).1
  have hrng : ∀ a, Set.range (f a) = e a := fun a ↦ (hf_spec a).2
  have hend : ∀ a, subEndPoints (e a) = {f a 0, f a 1} := fun a ↦
    IsArcBetween.subEndPoints_eq ⟨f a, hf a, hrng a, rfl, rfl⟩
  have hN0 : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have h4N : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  let r : ℝ := gridR N
  let u : ℕ → ℝ := gridU N
  let w : ℕ → ℝ := gridW N
  let mid : ℕ → ℝ := gridM N
  have hr_pos : 0 < r := by rw [show r = gridR N from rfl, gridR_eq hN0]; positivity
  have hr_lt1 : r < 1 := by
    have hN_ge : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
    rw [show r = gridR N from rfl, gridR_eq hN0, div_lt_one h4N]; linarith
  have hr_le_2N : r ≤ 2 / (N : ℝ) := by
    rw [show r = gridR N from rfl, gridR_eq hN0,
      show 2 / (N : ℝ) = 8 / (4 * (N : ℝ)) by field_simp; ring,
      div_le_div_iff_of_pos_right h4N]
    norm_num
  have hu_pos : ∀ q : ℕ, 0 < u q := fun q ↦ by
    have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    rw [show u q = gridU N q from rfl, gridU_eq N q hN0]; positivity
  have hw_lt1 : ∀ q : Fin (N - 2), w q.val < 1 := fun q ↦ by
    have hq : (q.val : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast (by omega : q.val + 3 ≤ N)
    rw [show w q.val = gridW N q.val from rfl, gridW_eq N q.val hN0, div_lt_one h4N]; linarith
  have huw_lt : ∀ q : ℕ, u q < w q := fun q ↦ by
    rw [show u q = gridU N q from rfl, show w q = gridW N q from rfl,
      gridU_eq N q hN0, gridW_eq N q hN0, div_lt_div_iff_of_pos_right h4N]
    linarith
  have hw_sub_u : ∀ q : ℕ, w q - u q ≤ 2 / (N : ℝ) := fun q ↦ by
    rw [show u q = gridU N q from rfl, show w q = gridW N q from rfl,
      gridU_eq N q hN0, gridW_eq N q hN0,
      show 2 / (N : ℝ) = 8 / (4 * (N : ℝ)) by field_simp; ring]
    rw [← sub_div, div_le_div_iff_of_pos_right h4N]
    linarith
  have hmid_mem : ∀ q : Fin (N - 2), u q.val < mid q.val ∧ mid q.val < w q.val := fun q ↦ by
    rw [show u q.val = gridU N q.val from rfl, show w q.val = gridW N q.val from rfl,
      show mid q.val = gridM N q.val from rfl,
      gridU_eq N q.val hN0, gridW_eq N q.val hN0, gridM_eq N q.val hN0,
      div_lt_div_iff_of_pos_right h4N, div_lt_div_iff_of_pos_right h4N]
    exact ⟨by linarith, by linarith⟩
  let Vert := {v : G // v ∈ graphVertexSet e}
  have : Fintype Vert := he.graphVertexSet_finite.fintype
  have hVert_ne : Nonempty Vert := by
    let a₀ : Fin m := ⟨0, hm⟩
    exact ⟨⟨f a₀ 0, mem_graphVertexSet_iff.mpr ⟨a₀, hend a₀ ▸ Or.inl rfl⟩⟩⟩
  let Idx := Vert ⊕ Fin m × Fin (N - 2)
  let S_vert : Vert → Fin m → Set unitInterval := fun v a ↦
    {t : unitInterval |
      ((v : G) = f a 0 ∧ (t : ℝ) < r) ∨ ((v : G) = f a 1 ∧ 1 - r < (t : ℝ))}
  let S_edge : Fin (N - 2) → Set unitInterval := fun q ↦
    {t : unitInterval | u q.val < (t : ℝ) ∧ (t : ℝ) < w q.val}
  let W : Idx → Set G := fun idx ↦ match idx with
    | Sum.inl v => ⋃ a : Fin m, f a '' S_vert v a
    | Sum.inr (a, q) => f a '' S_edge q
  have hS_vert_cases : ∀ (v : Vert) (a : Fin m),
      ((v : G) = f a 0 ∧ S_vert v a = {t : unitInterval | (t : ℝ) < r}) ∨
      ((v : G) = f a 1 ∧ S_vert v a = {t : unitInterval | 1 - r < (t : ℝ)}) ∨
      ((v : G) ≠ f a 0 ∧ (v : G) ≠ f a 1 ∧ S_vert v a = ∅) := fun v a ↦ by
    have hne01 : f a 0 ≠ f a 1 := (hf a).injective.ne zero_ne_one
    by_cases h0 : (v : G) = f a 0
    · refine Or.inl ⟨h0, Set.ext fun t ↦ ⟨fun ht ↦ ?_, fun ht ↦ Or.inl ⟨h0, ht⟩⟩⟩
      exact ht.elim (fun h ↦ h.2) fun ⟨h1, _⟩ ↦ absurd (h0.symm.trans h1) hne01
    · by_cases h1 : (v : G) = f a 1
      · refine Or.inr (Or.inl ⟨h1, Set.ext fun t ↦ ⟨fun ht ↦ ?_, fun ht ↦ Or.inr ⟨h1, ht⟩⟩⟩)
        exact ht.elim (fun ⟨h0', _⟩ ↦ absurd h0' h0) (fun h ↦ h.2)
      · refine Or.inr (Or.inr ⟨h0, h1, Set.ext fun t ↦ ⟨fun ht ↦ ?_, False.elim⟩⟩)
        exact ht.elim (fun ⟨h0', _⟩ ↦ h0 h0') (fun ⟨h1', _⟩ ↦ h1 h1')
  have hS_vert_open : ∀ (v : Vert) (a : Fin m), IsOpen (S_vert v a) := fun v a ↦ by
    rcases hS_vert_cases v a with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h]
    · exact isOpen_unitInterval_lt r
    · exact isOpen_unitInterval_gt (1 - r)
    · exact isOpen_empty
  have hS_vert_cl : ∀ (v : Vert) (a : Fin m), closure (S_vert v a) =
      {t : unitInterval |
        ((v : G) = f a 0 ∧ (t : ℝ) ≤ r) ∨ ((v : G) = f a 1 ∧ 1 - r ≤ (t : ℝ))} := fun v a ↦ by
    have hne01 : f a 0 ≠ f a 1 := (hf a).injective.ne zero_ne_one
    rcases hS_vert_cases v a with ⟨h0, hs⟩ | ⟨h1, hs⟩ | ⟨h0, h1, hs⟩
    · have heq2 : {t : unitInterval |
          ((v : G) = f a 0 ∧ (t : ℝ) ≤ r) ∨ ((v : G) = f a 1 ∧ 1 - r ≤ (t : ℝ))} =
          {t : unitInterval | (t : ℝ) ≤ r} := Set.ext fun t ↦
        ⟨fun ht ↦ ht.elim (fun h ↦ h.2) fun ⟨h1, _⟩ ↦ absurd (h0.symm.trans h1) hne01,
          fun ht ↦ Or.inl ⟨h0, ht⟩⟩
      rw [hs, heq2]; exact closure_unitInterval_lt hr_pos hr_lt1.le
    · have heq2 : {t : unitInterval |
          ((v : G) = f a 0 ∧ (t : ℝ) ≤ r) ∨ ((v : G) = f a 1 ∧ 1 - r ≤ (t : ℝ))} =
          {t : unitInterval | 1 - r ≤ (t : ℝ)} := Set.ext fun t ↦
        ⟨fun ht ↦ ht.elim (fun ⟨h0, _⟩ ↦ absurd (h0.symm.trans h1) hne01) (fun h ↦ h.2),
          fun ht ↦ Or.inr ⟨h1, ht⟩⟩
      rw [hs, heq2]; exact closure_unitInterval_gt (by linarith) (by linarith)
    · have heq2 : {t : unitInterval |
          ((v : G) = f a 0 ∧ (t : ℝ) ≤ r) ∨ ((v : G) = f a 1 ∧ 1 - r ≤ (t : ℝ))} = ∅ :=
        Set.ext fun t ↦ ⟨fun ht ↦ ht.elim (fun ⟨h0', _⟩ ↦ h0 h0') (fun ⟨h1', _⟩ ↦ h1 h1'),
          False.elim⟩
      rw [hs, heq2, closure_empty]
  have hS_edge_open : ∀ q, IsOpen (S_edge q) := fun q ↦ isOpen_unitInterval_Ioo (u q.val) (w q.val)
  have hS_edge_cl : ∀ q, closure (S_edge q) =
      {t : unitInterval | u q.val ≤ (t : ℝ) ∧ (t : ℝ) ≤ w q.val} := fun q ↦
    closure_unitInterval_Ioo (hu_pos q.val).le (huw_lt q.val) (hw_lt1 q).le
  have hW_cl_edge : ∀ a q, closure (W (Sum.inr (a, q))) =
      f a '' {t : unitInterval | u q.val ≤ (t : ℝ) ∧ (t : ℝ) ≤ w q.val} := fun a q ↦ by
    dsimp [W]; rw [closure_image_of_embedding (hf a), hS_edge_cl q]
  have hW_cl_vert : ∀ v, closure (W (Sum.inl v)) =
      ⋃ a : Fin m, f a '' closure (S_vert v a) := fun v ↦ by
    dsimp [W]
    refine Subset.antisymm
      (closure_minimal (iUnion_mono fun a ↦ (closure_image_of_embedding (hf a) _).symm ▸
        subset_closure) (isClosed_iUnion_of_finite fun a ↦
        (isClosed_closure.isCompact.image (hf a).continuous).isClosed))
      (iUnion_subset fun a ↦ (closure_image_of_embedding (hf a) _).symm ▸
        closure_mono (subset_iUnion (fun b : Fin m ↦ f b '' S_vert v b) a))
  have hcl_edge_int : ∀ a q, closure (W (Sum.inr (a, q))) ⊆ arcOpenInterior (e a) := by
    intro a q z hz
    rw [hW_cl_edge] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    refine mem_arcOpenInterior_iff.mpr ⟨hrng a ▸ mem_range_self t, fun hsub ↦ ?_⟩
    rw [hend a, mem_insert_iff, mem_singleton_iff] at hsub
    rcases hsub with h0 | h1
    · obtain rfl : t = 0 := (hf a).injective h0
      exact absurd ht.1 (not_le_of_gt (hu_pos q.val))
    · obtain rfl : t = 1 := (hf a).injective h1
      exact absurd ht.2 (not_le_of_gt (hw_lt1 q))
  have hvert_eq_of_end : ∀ (v : Vert) (a : Fin m) (s : unitInterval),
      s ∈ closure (S_vert v a) → f a s ∈ subEndPoints (e a) → (v : G) = f a s := by
    intro v a s hs hmem
    rw [hS_vert_cl] at hs
    rw [hend a, mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with hs0 | hs1
    · obtain rfl : s = 0 := (hf a).injective hs0
      rcases hs with ⟨hv0, _⟩ | ⟨_, hbad⟩
      · exact hv0.trans hs0.symm
      · simp at hbad; linarith
    · obtain rfl : s = 1 := (hf a).injective hs1
      rcases hs with ⟨_, hbad⟩ | ⟨hv1, _⟩
      · simp at hbad; linarith
      · exact hv1.trans hs1.symm
  have hW_open : ∀ idx, IsOpen (W idx) := by
    rintro (v | ⟨a, q⟩)
    · have hcompl : (W (Sum.inl v))ᶜ = ⋃ k : Fin m, (e k \ W (Sum.inl v)) := by
        ext z; simp only [mem_compl_iff, mem_iUnion, mem_sdiff]
        refine ⟨fun hz ↦ ?_, fun ⟨_, _, hz⟩ ↦ hz⟩
        obtain ⟨k, hzk⟩ := mem_iUnion.mp (he.1.symm ▸ mem_univ z)
        exact ⟨k, hzk, hz⟩
      rw [← isClosed_compl_iff, hcompl]
      refine isClosed_iUnion_of_finite fun k ↦ ?_
      have hdiff : e k \ W (Sum.inl v) = f k '' (S_vert v k)ᶜ := by
        ext z; refine ⟨fun ⟨hzk, hzW⟩ ↦ ?_, ?_⟩
        · obtain ⟨s, rfl⟩ := hrng k ▸ hzk
          exact ⟨s, fun hs ↦ hzW (mem_iUnion.mpr ⟨k, s, hs, rfl⟩), rfl⟩
        · rintro ⟨s, hs_not, rfl⟩
          refine ⟨hrng k ▸ mem_range_self s, fun hzW ↦ ?_⟩
          obtain ⟨a, w', hw', hfw⟩ := mem_iUnion.mp hzW
          by_cases hak : a = k
          · subst hak; exact hs_not ((hf a).injective hfw ▸ hw')
          · have hz_inter : f k s ∈ e k ∩ e a :=
              ⟨hrng k ▸ mem_range_self s, hfw ▸ hrng a ▸ mem_range_self w'⟩
            have hv_eq : (v : G) = f k s :=
              (hvert_eq_of_end v a w' (subset_closure hw')
                (hfw ▸ (he.2.2 k a (Ne.symm hak) hz_inter).2)).trans hfw
            have hz_ek := (he.2.2 k a (Ne.symm hak) hz_inter).1
            rw [hend k, mem_insert_iff, mem_singleton_iff] at hz_ek
            rcases hz_ek with hk0 | hk1
            · obtain rfl : s = 0 := (hf k).injective hk0
              exact hs_not (Or.inl ⟨hv_eq.trans hk0, by simpa using hr_pos⟩)
            · obtain rfl : s = 1 := (hf k).injective hk1
              exact hs_not (Or.inr ⟨hv_eq.trans hk1, by simpa using sub_lt_self 1 hr_pos⟩)
      rw [hdiff]
      exact ((hS_vert_open v k).isClosed_compl.isCompact.image (hf k).continuous).isClosed
    · have heq : W (Sum.inr (a, q)) = arcOpenInterior (e a) \ (f a '' (S_edge q)ᶜ) := by
        ext z; refine ⟨fun ⟨s, hs, hfs⟩ ↦ ?_, fun ⟨hz_int, hz_not⟩ ↦ ?_⟩
        · refine ⟨hcl_edge_int a q (subset_closure ⟨s, hs, hfs⟩), ?_⟩
          rintro ⟨t, ht_not, hft⟩
          exact ht_not ((hf a).injective (hfs.trans hft.symm) ▸ hs)
        · obtain ⟨s, rfl⟩ := hrng a ▸ (mem_arcOpenInterior_iff.mp hz_int).1
          exact ⟨s, by_contra fun hs ↦ hz_not ⟨s, hs, rfl⟩, rfl⟩
      rw [heq]
      exact (he.isOpen_arcOpenInterior a).sdiff
        ((hS_edge_open q).isClosed_compl.isCompact.image (hf a).continuous).isClosed
  have hW_univ : (⋃ idx, W idx) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    obtain ⟨a, hza⟩ := mem_iUnion.mp (he.1.symm ▸ mem_univ z)
    obtain ⟨s, rfl⟩ := hrng a ▸ hza
    by_cases hs1 : (s : ℝ) < r
    · let v : Vert := ⟨f a 0, mem_graphVertexSet_iff.mpr ⟨a, hend a ▸ Or.inl rfl⟩⟩
      exact mem_iUnion.mpr ⟨Sum.inl v, mem_iUnion.mpr ⟨a, s, Or.inl ⟨rfl, hs1⟩, rfl⟩⟩
    · by_cases hs2 : 1 - r < (s : ℝ)
      · let v : Vert := ⟨f a 1, mem_graphVertexSet_iff.mpr ⟨a, hend a ▸ Or.inr rfl⟩⟩
        exact mem_iUnion.mpr ⟨Sum.inl v, mem_iUnion.mpr ⟨a, s, Or.inr ⟨rfl, hs2⟩, rfl⟩⟩
      · push Not at hs1 hs2
        have hsN_gt : 1 < (s : ℝ) * (N : ℝ) := by
          have h1 : 5 ≤ (s : ℝ) * (4 * (N : ℝ)) := by
            rw [show r = gridR N from rfl, gridR_eq hN0, div_le_iff₀ h4N] at hs1; exact hs1
          linarith
        have hsN_lt : (s : ℝ) * (N : ℝ) < (N : ℝ) - 1 := by
          have h1 : (s : ℝ) * (4 * (N : ℝ)) ≤ 4 * (N : ℝ) - 5 := by
            rw [show r = gridR N from rfl, one_sub_gridR_eq hN0, le_div_iff₀ h4N] at hs2; exact hs2
          linarith
        let k_fl : ℕ := Nat.floor ((s : ℝ) * (N : ℝ))
        have hk1 : 1 ≤ k_fl := Nat.le_floor (by exact_mod_cast hsN_gt.le)
        have hk_lt : k_fl < N - 1 := by
          have hk_le_real : (k_fl : ℝ) ≤ (s : ℝ) * (N : ℝ) := Nat.floor_le (by positivity)
          have hk_real_lt : (k_fl : ℝ) < ((N - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
          exact Nat.cast_lt.mp hk_real_lt
        let q : Fin (N - 2) := ⟨k_fl - 1, by omega⟩
        have hq_cast : (q.val : ℝ) + 1 = (k_fl : ℝ) := by
          have : ((k_fl - 1 : ℕ) : ℝ) = (k_fl : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
          dsimp [q]; linarith
        have hfl_le : (k_fl : ℝ) ≤ (s : ℝ) * (N : ℝ) := Nat.floor_le (by positivity)
        have hfl_lt : (s : ℝ) * (N : ℝ) < (k_fl : ℝ) + 1 := Nat.lt_floor_add_one _
        have hδ_pos : (0 : ℝ) < 1 / (4 * (N : ℝ)) := by positivity
        have hsu : u q.val < (s : ℝ) := by
          have h1 : (q.val : ℝ) + 1 ≤ (s : ℝ) * (N : ℝ) := by linarith
          have h2 : ((q.val : ℝ) + 1) / (N : ℝ) ≤ (s : ℝ) := (div_le_iff₀ hN_pos).mpr h1
          dsimp [u, gridU]; linarith
        have hsw : (s : ℝ) < w q.val := by
          have h1 : (s : ℝ) * (N : ℝ) < (q.val : ℝ) + 2 := by linarith
          have h2 : (s : ℝ) < ((q.val : ℝ) + 2) / (N : ℝ) := (lt_div_iff₀ hN_pos).mpr h1
          dsimp [w, gridW]; linarith
        exact mem_iUnion.mpr ⟨Sum.inr (a, q), s, ⟨hsu, hsw⟩, rfl⟩
  have hvert_mem : ∀ v : Vert, (v : G) ∈ W (Sum.inl v) := by
    intro v
    obtain ⟨a₀, ha₀⟩ := mem_graphVertexSet_iff.mp v.property
    rw [hend a₀, mem_insert_iff, mem_singleton_iff] at ha₀
    rcases ha₀ with hv0 | hv1
    · exact mem_iUnion.mpr ⟨a₀, 0, Or.inl ⟨hv0, hr_pos⟩, hv0.symm⟩
    · exact mem_iUnion.mpr ⟨a₀, 1, Or.inr ⟨hv1, by simpa using sub_lt_self 1 hr_pos⟩, hv1.symm⟩
  have hW_conn : ∀ idx, IsConnected (W idx) := by
    rintro (v | ⟨a, q⟩)
    · have hpre : ∀ a : Fin m, IsPreconnected (f a '' S_vert v a) := fun a ↦ by
        rcases hS_vert_cases v a with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h]
        · exact (isConnected_unitInterval_lt hr_pos).isPreconnected.image
            (f a) (hf a).continuous.continuousOn
        · exact (isConnected_unitInterval_gt (by linarith)).isPreconnected.image
            (f a) (hf a).continuous.continuousOn
        · rw [image_empty]; exact isPreconnected_empty
      have hunion : W (Sum.inl v) =
          ⋃₀ {S : Set G | ∃ a : Fin m, (f a '' S_vert v a).Nonempty ∧ S = f a '' S_vert v a} := by
        ext z; simp only [W, mem_iUnion, mem_sUnion, mem_ofPred_eq]
        refine ⟨fun ⟨a, hz⟩ ↦ ⟨_, ⟨a, ⟨z, hz⟩, rfl⟩, hz⟩, fun ⟨_, ⟨a, _, rfl⟩, hz⟩ ↦ ⟨a, hz⟩⟩
      refine ⟨⟨v.val, hvert_mem v⟩, hunion ▸ isPreconnected_sUnion v.val _ ?_ ?_⟩
      · rintro _ ⟨a, ⟨_, s, hs, _⟩, rfl⟩
        rcases hs with ⟨hv0, _⟩ | ⟨hv1, _⟩
        · exact ⟨0, Or.inl ⟨hv0, hr_pos⟩, hv0.symm⟩
        · exact ⟨1, Or.inr ⟨hv1, by simpa using sub_lt_self 1 hr_pos⟩, hv1.symm⟩
      · rintro _ ⟨a, _, rfl⟩
        exact hpre a
    · exact (isConnected_unitInterval_Ioo (hu_pos q.val).le (huw_lt q.val) (hw_lt1 q).le).image
        (f a) (hf a).continuous.continuousOn
  have hW_diam : ∀ idx, Bornology.IsBounded (W idx) ∧ Metric.diam (W idx) < γ := by
    intro idx
    refine ⟨isClosed_closure.isCompact.isBounded.subset subset_closure, ?_⟩
    rcases idx with v | ⟨a, q⟩
    · have hball : ∀ z ∈ W (Sum.inl v), dist z (v : G) < γ / 4 := by
        intro z hz; obtain ⟨a, s, hs, rfl⟩ := mem_iUnion.mp hz
        rcases hs with ⟨hv0, hs_lt⟩ | ⟨hv1, hs_gt⟩
        · rw [hv0]; refine hmesh a s 0 ?_
          rw [Set.Icc.coe_zero, sub_zero, abs_of_nonneg (unitInterval.nonneg s)]
          exact hs_lt.le.trans hr_le_2N
        · rw [hv1]; refine hmesh a s 1 ?_
          rw [Set.Icc.coe_one, abs_of_nonpos (sub_nonpos.mpr (unitInterval.le_one s))]
          linarith
      have hdiam_le : Metric.diam (W (Sum.inl v)) ≤ γ / 2 :=
        Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ by
          have h1 := (hball x hx).le; have h2 := (hball y hy).le
          linarith [dist_triangle x (v : G) y, dist_comm (v : G) y]
      linarith
    · have hdiam_le : Metric.diam (W (Sum.inr (a, q))) ≤ γ / 4 :=
        Metric.diam_le_of_forall_dist_le (by positivity) (by
          rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
          refine (hmesh a s t (abs_le.mpr ?_)).le
          have hsub := hw_sub_u q.val
          exact ⟨by linarith [hs.1, hs.2, ht.1, ht.2], by linarith [hs.1, hs.2, ht.1, ht.2]⟩)
      linarith
  have hvert_core : ∀ v : Vert, (v : G) ∈ coverCore W (Sum.inl v) := by
    intro v
    refine mem_coverCore_iff.mpr ⟨hvert_mem v, ?_⟩
    rintro (w | ⟨a, q⟩) hne hcl
    · rw [hW_cl_vert] at hcl
      obtain ⟨a, t, ht, hft⟩ := mem_iUnion.mp hcl
      have hv_edge : (v : G) ∈ e a := hft ▸ hrng a ▸ mem_range_self t
      obtain ⟨b, hvb⟩ := mem_graphVertexSet_iff.mp v.property
      have hv_end : (v : G) ∈ subEndPoints (e a) := by
        by_cases hba : b = a
        · exact hba ▸ hvb
        · exact (he.2.2 b a hba ⟨subEndPoints_subset hvb, hv_edge⟩).2
      have hw_eq : (w : G) = f a t := hvert_eq_of_end w a t ht (hft ▸ hv_end)
      exact hne (congrArg Sum.inl (Subtype.ext (hw_eq.trans hft)))
    · have hv_int := hcl_edge_int a q hcl
      exact (mem_arcOpenInterior_iff.mp hv_int).2 (by
        obtain ⟨b, hvb⟩ := mem_graphVertexSet_iff.mp v.property
        by_cases hba : b = a
        · exact hba ▸ hvb
        · exact (he.2.2 b a hba
            ⟨subEndPoints_subset hvb, (mem_arcOpenInterior_iff.mp hv_int).1⟩).2)
  have hedge_mid_unit : ∀ q : Fin (N - 2), mid q.val ∈ unitInterval := fun q ↦
    ⟨(hu_pos q.val).le.trans (hmid_mem q).1.le, (hmid_mem q).2.le.trans (hw_lt1 q).le⟩
  have hedge_core : ∀ a (q : Fin (N - 2)),
      f a ⟨mid q.val, hedge_mid_unit q⟩ ∈ coverCore W (Sum.inr (a, q)) := by
    intro a q
    let t_mid : unitInterval := ⟨mid q.val, hedge_mid_unit q⟩
    have ht_mem : f a t_mid ∈ W (Sum.inr (a, q)) :=
      ⟨t_mid, ⟨(hmid_mem q).1, (hmid_mem q).2⟩, rfl⟩
    refine mem_coverCore_iff.mpr ⟨ht_mem, ?_⟩
    rintro (v | ⟨b, q'⟩) hne hcl
    · have hint : f a t_mid ∈ arcOpenInterior (e a) := hcl_edge_int a q (subset_closure ht_mem)
      rw [hW_cl_vert] at hcl
      obtain ⟨b, s, hs, hfs⟩ := mem_iUnion.mp hcl
      have hba : b = a := eq_edge_of_mem_arcOpenInterior he hint (hfs ▸ hrng b ▸ mem_range_self s)
      subst hba
      have hst : s = t_mid := (hf b).injective hfs
      rw [hst, hS_vert_cl] at hs
      rcases hs with ⟨_, hs_le⟩ | ⟨_, hs_ge⟩
      · exact not_gridM_le_gridR hN0 hs_le
      · exact not_one_sub_gridR_le_gridM hN0 (by omega) hs_ge
    · by_cases hba : b = a
      · subst hba
        have hqq : q ≠ q' := fun h ↦ hne (congrArg (fun x ↦ Sum.inr (b, x)) h.symm)
        rw [hW_cl_edge] at hcl
        obtain ⟨s, ⟨hs1, hs2⟩, hfs⟩ := hcl
        have hst : s = t_mid := (hf b).injective hfs
        subst hst
        have hq_ne : q.val ≠ q'.val := fun h ↦ hqq (Fin.ext h)
        rcases lt_or_gt_of_ne hq_ne with hlt | hgt
        · rw [show u q'.val = gridU N q'.val from rfl, gridU_eq N q'.val hN0,
            show (t_mid : ℝ) = gridM N q.val from rfl,
            gridM_eq N q.val hN0, div_le_div_iff_of_pos_right h4N] at hs1
          have hle : (q.val : ℝ) + 1 ≤ (q'.val : ℝ) := by exact_mod_cast hlt
          linarith
        · rw [show w q'.val = gridW N q'.val from rfl, gridW_eq N q'.val hN0,
            show (t_mid : ℝ) = gridM N q.val from rfl,
            gridM_eq N q.val hN0, div_le_div_iff_of_pos_right h4N] at hs2
          have hle : (q'.val : ℝ) + 1 ≤ (q.val : ℝ) := by exact_mod_cast hgt
          linarith
      · have h1 := hcl_edge_int a q (subset_closure ht_mem)
        have h2 := hcl_edge_int b q' hcl
        exact (he.pairwise_disjoint_arcOpenInterior (Ne.symm hba)).le_bot ⟨h1, h2⟩
  have hW_core : ∀ idx, (coverCore W idx).Nonempty := by
    rintro (v | ⟨a, q⟩)
    · exact ⟨v.val, hvert_core v⟩
    · exact ⟨f a ⟨mid q.val, hedge_mid_unit q⟩, hedge_core a q⟩
  let Adj : Idx → Idx → Prop := fun i j ↦ match i, j with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl v, Sum.inr (a, q) =>
        ((v : G) = f a 0 ∧ q.val = 0) ∨ ((v : G) = f a 1 ∧ q.val = N - 3)
    | Sum.inr (a, q), Sum.inl v =>
        ((v : G) = f a 0 ∧ q.val = 0) ∨ ((v : G) = f a 1 ∧ q.val = N - 3)
    | Sum.inr (a₁, q₁), Sum.inr (a₂, q₂) =>
        a₁ = a₂ ∧ (q₁.val + 1 = q₂.val ∨ q₂.val + 1 = q₁.val)
  have hcl_vert_edge : ∀ (v : Vert) a (q : Fin (N - 2)),
      (closure (W (Sum.inl v)) ∩ closure (W (Sum.inr (a, q)))).Nonempty →
      ((v : G) = f a 0 ∧ q.val = 0) ∨ ((v : G) = f a 1 ∧ q.val = N - 3) := by
    rintro v a q ⟨z, hzv, hze⟩
    have hz_int := hcl_edge_int a q hze
    rw [hW_cl_edge] at hze
    obtain ⟨t, ht_e, rfl⟩ := hze
    rw [hW_cl_vert] at hzv
    obtain ⟨b, s, hs_v, hfs⟩ := mem_iUnion.mp hzv
    have hba : b = a := eq_edge_of_mem_arcOpenInterior he hz_int (hfs ▸ hrng b ▸ mem_range_self s)
    subst hba
    have hst : s = t := (hf b).injective hfs
    rw [hst, hS_vert_cl] at hs_v
    rcases hs_v with ⟨hv0, ht_le⟩ | ⟨hv1, ht_ge⟩
    · refine Or.inl ⟨hv0, by_contra fun hq0 ↦ ?_⟩
      have h1 : u q.val ≤ r := ht_e.1.trans ht_le
      rw [show u q.val = gridU N q.val from rfl, show r = gridR N from rfl,
        gridU_eq N q.val hN0, gridR_eq hN0, div_le_div_iff_of_pos_right h4N] at h1
      have hq1 : (1 : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq0
      linarith
    · refine Or.inr ⟨hv1, by_contra fun hqN ↦ ?_⟩
      have h2 : 1 - r ≤ w q.val := ht_ge.trans ht_e.2
      rw [show r = gridR N from rfl, show w q.val = gridW N q.val from rfl,
        one_sub_gridR_eq hN0, gridW_eq N q.val hN0, div_le_div_iff_of_pos_right h4N] at h2
      have hq_le : (q.val : ℝ) + 4 ≤ (N : ℝ) := by exact_mod_cast (by omega : q.val + 4 ≤ N)
      linarith
  have hcl_adj : ∀ i j : Idx, i ≠ j →
      (closure (W i) ∩ closure (W j)).Nonempty → Adj i j := by
    rintro (v | ⟨a₁, q₁⟩) (w | ⟨a₂, q₂⟩) hij ⟨z, hzi, hzj⟩
    · rw [hW_cl_vert] at hzi hzj
      obtain ⟨a, s, hs, hfs⟩ := mem_iUnion.mp hzi
      obtain ⟨b, t, ht, hgt⟩ := mem_iUnion.mp hzj
      by_cases hab : a = b
      · subst hab
        have hst : s = t := (hf a).injective (hfs.trans hgt.symm)
        subst hst
        rw [hS_vert_cl] at hs ht
        rcases hs with ⟨hv0, hs_le⟩ | ⟨hv1, hs_ge⟩ <;> rcases ht with ⟨hw0, ht_le⟩ | ⟨hw1, ht_ge⟩
        · exact hij (congrArg Sum.inl (Subtype.ext (hv0.trans hw0.symm)))
        · exact absurd (ht_ge.trans hs_le) (not_one_sub_gridR_le_gridR hN5)
        · exact absurd (hs_ge.trans ht_le) (not_one_sub_gridR_le_gridR hN5)
        · exact hij (congrArg Sum.inl (Subtype.ext (hv1.trans hw1.symm)))
      · have hinter : f a s ∈ e a ∩ e b :=
          ⟨hrng a ▸ mem_range_self s, hfs ▸ hgt ▸ hrng b ▸ mem_range_self t⟩
        have hv_eq : (v : G) = f a s := hvert_eq_of_end v a s hs (he.2.2 a b hab hinter).1
        have hw_eq : (w : G) = f b t :=
          hvert_eq_of_end w b t ht (hgt ▸ hfs ▸ (he.2.2 a b hab hinter).2)
        exact hij (congrArg Sum.inl (Subtype.ext
          (hv_eq.trans (hfs.trans (hgt.symm.trans hw_eq.symm)))))
    · exact hcl_vert_edge v a₂ q₂ ⟨z, hzi, hzj⟩
    · exact hcl_vert_edge w a₁ q₁ ⟨z, hzj, hzi⟩
    · have ha_eq : a₁ = a₂ := by
        by_contra hne
        exact (he.pairwise_disjoint_arcOpenInterior hne).le_bot
          ⟨hcl_edge_int a₁ q₁ hzi, hcl_edge_int a₂ q₂ hzj⟩
      subst ha_eq
      refine ⟨rfl, ?_⟩
      have hqq : q₁ ≠ q₂ := fun h ↦ hij (congrArg (fun q ↦ Sum.inr (a₁, q)) h)
      rw [hW_cl_edge] at hzi hzj
      obtain ⟨s, hs, hfs⟩ := hzi
      obtain ⟨t, ht, hgt⟩ := hzj
      have hst : s = t := (hf a₁).injective (hfs.trans hgt.symm)
      subst hst
      have hq_ne : q₁.val ≠ q₂.val := fun h ↦ hqq (Fin.ext h)
      rcases lt_or_gt_of_ne hq_ne with hlt | hgt'
      · by_cases hadj : q₁.val + 1 = q₂.val
        · exact Or.inl hadj
        · exact absurd (ht.1.trans hs.2) (not_le_of_gt (gridW_lt_gridU hN0 (by omega)))
      · by_cases hadj : q₂.val + 1 = q₁.val
        · exact Or.inr hadj
        · exact absurd (hs.1.trans ht.2) (not_le_of_gt (gridW_lt_gridU hN0 (by omega)))
  have hadj_no3 : ∀ i j l : Idx, Adj i j → Adj j l → ¬ Adj i l := by
    rintro (v₁ | ⟨a₁, q₁⟩) (v₂ | ⟨a₂, q₂⟩) (v₃ | ⟨a₃, q₃⟩) hij hjl hil
    · exact hij
    · exact hij
    · exact hil
    · set n₁ := q₂.val; set n₂ := q₃.val
      rcases hij with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hil with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        rcases hjl with ⟨_, h3 | h3⟩ <;> omega
    · exact hjl
    · set n₁ := q₁.val; set n₂ := q₃.val
      rcases hij with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hjl with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        rcases hil with ⟨_, h3 | h3⟩ <;> omega
    · set n₁ := q₁.val; set n₂ := q₂.val
      rcases hjl with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hil with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        rcases hij with ⟨_, h3 | h3⟩ <;> omega
    · set n₁ := q₁.val; set n₂ := q₂.val; set n₃ := q₃.val
      rcases hij with ⟨_, h1 | h1⟩ <;> rcases hjl with ⟨_, h2 | h2⟩ <;>
        rcases hil with ⟨_, h3 | h3⟩ <;> omega
  have hadj_inter : ∀ i j : Idx, Adj i j → (W i ∩ W j).Nonempty := by
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hvert_edge_inter : ∀ (v : Vert) a (q : Fin (N - 2)),
        ((v : G) = f a 0 ∧ q.val = 0) ∨ ((v : G) = f a 1 ∧ q.val = N - 3) →
        (W (Sum.inl v) ∩ W (Sum.inr (a, q))).Nonempty := by
      rintro v a q (⟨hv0, hq0⟩ | ⟨hv1, hqN⟩)
      · have h1N_mem : 1 / (N : ℝ) ∈ unitInterval :=
          ⟨by positivity, (div_le_one hN_pos).mpr hN_ge1⟩
        let s : unitInterval := ⟨1 / (N : ℝ), h1N_mem⟩
        have hs_v : s ∈ S_vert v a :=
          Or.inl ⟨hv0, lt_add_of_pos_right (1 / (N : ℝ)) (by positivity)⟩
        have hs_e : s ∈ S_edge q := by
          have hq_cast : (q.val : ℝ) = 0 := by exact_mod_cast hq0
          refine ⟨?_, ?_⟩
          · dsimp [s, u, gridU]; rw [hq_cast, zero_add]
            exact sub_lt_self _ (by positivity)
          · dsimp [s, w, gridW]; rw [hq_cast]
            rw [show ((0 : ℝ) + 2) / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) by ring]
            linarith [div_pos one_pos hN_pos, div_pos one_pos h4N]
        exact ⟨f a s, mem_iUnion.mpr ⟨a, s, hs_v, rfl⟩, s, hs_e, rfl⟩
      · have h_mem : 1 - 1 / (N : ℝ) ∈ unitInterval :=
          ⟨sub_nonneg.mpr ((div_le_one hN_pos).mpr hN_ge1), sub_le_self _ (by positivity)⟩
        let s : unitInterval := ⟨1 - 1 / (N : ℝ), h_mem⟩
        have hs_v : s ∈ S_vert v a :=
          Or.inr ⟨hv1, sub_lt_sub_left (lt_add_of_pos_right _ (by positivity)) 1⟩
        have hq_cast : (q.val : ℝ) = (N : ℝ) - 3 := by
          rw [hqN, Nat.cast_sub (by omega)]; norm_num
        have hs_e : s ∈ S_edge q := by
          have hs_eq : (s : ℝ) = (4 * (N : ℝ) - 4) / (4 * (N : ℝ)) := by
            dsimp [s]; field_simp
          refine ⟨?_, ?_⟩
          · rw [hs_eq, show u q.val = gridU N q.val from rfl, gridU_eq N q.val hN0, hq_cast,
              div_lt_div_iff_of_pos_right h4N]
            linarith
          · rw [hs_eq, show w q.val = gridW N q.val from rfl, gridW_eq N q.val hN0, hq_cast,
              div_lt_div_iff_of_pos_right h4N]
            linarith
        exact ⟨f a s, mem_iUnion.mpr ⟨a, s, hs_v, rfl⟩, s, hs_e, rfl⟩
    rintro (v | ⟨a₁, q₁⟩) (w | ⟨a₂, q₂⟩) h
    · exact False.elim h
    · exact hvert_edge_inter v a₂ q₂ h
    · obtain ⟨z, h1, h2⟩ := hvert_edge_inter w a₁ q₁ h
      exact ⟨z, h2, h1⟩
    · obtain ⟨rfl, hqq⟩ := h
      have hstep : ∀ q_lo q_hi : Fin (N - 2), q_lo.val + 1 = q_hi.val →
          (W (Sum.inr (a₁, q_lo)) ∩ W (Sum.inr (a₁, q_hi))).Nonempty := by
        intro q_lo q_hi hlo
        have hq_le : (q_lo.val : ℝ) + 4 ≤ (N : ℝ) := by exact_mod_cast (by omega : q_lo.val + 4 ≤ N)
        let jv : ℝ := ((q_lo.val : ℝ) + 2) / (N : ℝ)
        have hjv_mem : jv ∈ unitInterval :=
          ⟨by positivity, (div_le_one hN_pos).mpr (by linarith)⟩
        let s : unitInterval := ⟨jv, hjv_mem⟩
        have hlo_r : (q_hi.val : ℝ) = (q_lo.val : ℝ) + 1 := by exact_mod_cast hlo.symm
        have hs_eq : (s : ℝ) = (4 * (q_lo.val : ℝ) + 8) / (4 * (N : ℝ)) := by
          dsimp [s, jv]; field_simp; ring
        have hs1 : s ∈ S_edge q_lo := by
          refine ⟨?_, ?_⟩
          · rw [hs_eq, show u q_lo.val = gridU N q_lo.val from rfl, gridU_eq N q_lo.val hN0,
              div_lt_div_iff_of_pos_right h4N]; linarith
          · rw [hs_eq, show w q_lo.val = gridW N q_lo.val from rfl, gridW_eq N q_lo.val hN0,
              div_lt_div_iff_of_pos_right h4N]; linarith
        have hs2 : s ∈ S_edge q_hi := by
          refine ⟨?_, ?_⟩
          · rw [hs_eq, show u q_hi.val = gridU N q_hi.val from rfl, gridU_eq N q_hi.val hN0, hlo_r,
              div_lt_div_iff_of_pos_right h4N]; linarith
          · rw [hs_eq, show w q_hi.val = gridW N q_hi.val from rfl, gridW_eq N q_hi.val hN0, hlo_r,
              div_lt_div_iff_of_pos_right h4N]; linarith
        exact ⟨f a₁ s, ⟨s, hs1, rfl⟩, ⟨s, hs2, rfl⟩⟩
      rcases hqq with h12 | h21
      · exact hstep q₁ q₂ h12
      · obtain ⟨z, h1, h2⟩ := hstep q₂ q₁ h21
        exact ⟨z, h2, h1⟩
  have hbridge : ∀ i j : Idx, Adj i j →
      ∃ p ∈ coverCore W i, ∃ J : Set G,
        IsCompact J ∧ IsConnected J ∧ p ∈ J ∧ (J ∩ W j).Nonempty ∧
          ∀ l : Idx, l ≠ i → l ≠ j → Disjoint J (closure (W l)) := by
    have hbridge_disj_int : ∀ a (s : unitInterval) (l : Idx),
        0 < (s : ℝ) → (s : ℝ) < 1 →
        (∀ w : Vert, l = Sum.inl w → s ∉ closure (S_vert w a)) →
        (∀ q' : Fin (N - 2), l = Sum.inr (a, q') → s ∉ closure (S_edge q')) →
        f a s ∉ closure (W l) := by
      intro a s l hs0 hs1 hw hq hcl
      have hfa_int := mem_arcOpenInterior_of_coe_Ioo (hf a) (hrng a) (hend a) hs0 hs1
      rcases l with w | ⟨b, q'⟩
      · rw [hW_cl_vert] at hcl
        obtain ⟨b, t, ht, hft⟩ := mem_iUnion.mp hcl
        have hba : b = a := eq_edge_of_mem_arcOpenInterior he hfa_int
          (hft ▸ hrng b ▸ mem_range_self t)
        subst hba
        exact hw w rfl ((hf b).injective hft ▸ ht)
      · by_cases hba : b = a
        · subst hba
          rw [hW_cl_edge] at hcl
          obtain ⟨t, ht, hft⟩ := hcl
          exact hq q' rfl ((hf b).injective hft ▸ (hS_edge_cl q' ▸ ht))
        · exact (he.pairwise_disjoint_arcOpenInterior (Ne.symm hba)).le_bot
            ⟨hfa_int, hcl_edge_int b q' hcl⟩
    have hbridge_ve0 : ∀ (v : Vert) a (q : Fin (N - 2)), (v : G) = f a 0 → q.val = 0 →
        ∃ J : Set G, IsCompact J ∧ IsConnected J ∧
          (v : G) ∈ J ∧ f a ⟨mid q.val, hedge_mid_unit q⟩ ∈ J ∧
          ∀ l : Idx, l ≠ Sum.inl v → l ≠ Sum.inr (a, q) → Disjoint J (closure (W l)) := by
      intro v a q hv0 hq0
      let t_mid : unitInterval := ⟨mid q.val, hedge_mid_unit q⟩
      let I_u : Set unitInterval := {s : unitInterval | (s : ℝ) ≤ mid q.val}
      have hI_prop := isCompact_isConnected_unitInterval_le
        (hedge_mid_unit q).1 (hedge_mid_unit q).2
      refine ⟨f a '' I_u, hI_prop.1.image (hf a).continuous,
        hI_prop.2.image (f a) (hf a).continuous.continuousOn,
        ⟨0, by simpa [I_u] using (hedge_mid_unit q).1, hv0.symm⟩,
        ⟨t_mid, show (t_mid : ℝ) ≤ mid q.val from le_rfl, rfl⟩,
        fun l hlv hlq ↦ disjoint_left.mpr ?_⟩
      rintro _ ⟨s, hs_le, rfl⟩
      rcases eq_or_lt_of_le (unitInterval.nonneg s) with hs0 | hs_pos
      · obtain rfl : s = 0 := Subtype.ext hs0.symm
        exact hv0 ▸ (mem_coverCore_iff.mp (hvert_core v)).2 l hlv
      · have hs_lt1 : (s : ℝ) < 1 := by
          have hq_le : (q.val : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast (by omega : q.val + 3 ≤ N)
          have hm_lt1 : mid q.val < 1 := by
            rw [show mid q.val = gridM N q.val from rfl, gridM_eq N q.val hN0, div_lt_one h4N]
            linarith
          exact lt_of_le_of_lt hs_le hm_lt1
        refine hbridge_disj_int a s l hs_pos hs_lt1 (fun w hlw hw_cl ↦ ?_) (fun q' hlq' hq_cl ↦ ?_)
        · rw [hS_vert_cl] at hw_cl
          rcases hw_cl with ⟨hw0, _⟩ | ⟨_, hs_ge⟩
          · exact hlv (hlw.trans (congrArg Sum.inl (Subtype.ext (hw0.trans hv0.symm))))
          · exact not_one_sub_gridR_le_gridM hN0 (by omega) (hs_ge.trans hs_le)
        · have hqq : q' ≠ q := fun h ↦ hlq (hlq'.trans (congrArg (fun x ↦ Sum.inr (a, x)) h))
          have hq'_ge : (1 : ℝ) ≤ (q'.val : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hqq (Fin.ext (h.trans hq0.symm))
          rw [hS_edge_cl] at hq_cl
          have hle := hq_cl.1.trans hs_le
          rw [show u q'.val = gridU N q'.val from rfl, show mid q.val = gridM N q.val from rfl,
            gridU_eq N q'.val hN0, gridM_eq N q.val hN0, div_le_div_iff_of_pos_right h4N] at hle
          have hq_cast : (q.val : ℝ) = 0 := by exact_mod_cast hq0
          linarith
    have hbridge_veN : ∀ (v : Vert) a (q : Fin (N - 2)), (v : G) = f a 1 → q.val = N - 3 →
        ∃ J : Set G, IsCompact J ∧ IsConnected J ∧
          (v : G) ∈ J ∧ f a ⟨mid q.val, hedge_mid_unit q⟩ ∈ J ∧
          ∀ l : Idx, l ≠ Sum.inl v → l ≠ Sum.inr (a, q) → Disjoint J (closure (W l)) := by
      intro v a q hv1 hqN
      let t_mid : unitInterval := ⟨mid q.val, hedge_mid_unit q⟩
      let I_u : Set unitInterval := {s : unitInterval | mid q.val ≤ (s : ℝ)}
      have hI_prop := isCompact_isConnected_unitInterval_ge
        (hedge_mid_unit q).1 (hedge_mid_unit q).2
      refine ⟨f a '' I_u, hI_prop.1.image (hf a).continuous,
        hI_prop.2.image (f a) (hf a).continuous.continuousOn,
        ⟨1, by simpa [I_u] using (hedge_mid_unit q).2, hv1.symm⟩,
        ⟨t_mid, show mid q.val ≤ (t_mid : ℝ) from le_rfl, rfl⟩,
        fun l hlv hlq ↦ disjoint_left.mpr ?_⟩
      rintro _ ⟨s, hs_ge, rfl⟩
      rcases eq_or_lt_of_le (unitInterval.le_one s) with hs1 | hs_lt1
      · obtain rfl : s = 1 := Subtype.ext hs1
        exact hv1 ▸ (mem_coverCore_iff.mp (hvert_core v)).2 l hlv
      · have hs_pos : 0 < (s : ℝ) := lt_of_lt_of_le ((hu_pos q.val).trans (hmid_mem q).1) hs_ge
        refine hbridge_disj_int a s l hs_pos hs_lt1 (fun w hlw hw_cl ↦ ?_) (fun q' hlq' hq_cl ↦ ?_)
        · rw [hS_vert_cl] at hw_cl
          rcases hw_cl with ⟨_, hs_le⟩ | ⟨hw1, _⟩
          · exact not_gridM_le_gridR hN0 (hs_ge.trans hs_le)
          · exact hlv (hlw.trans (congrArg Sum.inl (Subtype.ext (hw1.trans hv1.symm))))
        · have hqq : q' ≠ q := fun h ↦ hlq (hlq'.trans (congrArg (fun x ↦ Sum.inr (a, x)) h))
          have hq'_le : (q'.val : ℝ) + 4 ≤ (N : ℝ) := by
            exact_mod_cast (by omega : q'.val + 4 ≤ N)
          rw [hS_edge_cl] at hq_cl
          have hle := hs_ge.trans hq_cl.2
          rw [show mid q.val = gridM N q.val from rfl, show w q'.val = gridW N q'.val from rfl,
            gridM_eq N q.val hN0, gridW_eq N q'.val hN0, div_le_div_iff_of_pos_right h4N] at hle
          have hq_cast : (q.val : ℝ) = (N : ℝ) - 3 := by
            rw [hqN, Nat.cast_sub (by omega)]; norm_num
          linarith
    have hbridge_ee : ∀ a (q_lo q_hi : Fin (N - 2)), q_lo.val + 1 = q_hi.val →
        ∃ J : Set G, IsCompact J ∧ IsConnected J ∧
          f a ⟨mid q_lo.val, hedge_mid_unit q_lo⟩ ∈ J ∧
          f a ⟨mid q_hi.val, hedge_mid_unit q_hi⟩ ∈ J ∧
          ∀ l : Idx, l ≠ Sum.inr (a, q_lo) → l ≠ Sum.inr (a, q_hi) →
            Disjoint J (closure (W l)) := by
      intro a q_lo q_hi hlo
      have hlo_r : (q_hi.val : ℝ) = (q_lo.val : ℝ) + 1 := by exact_mod_cast hlo.symm
      have hm_le : mid q_lo.val ≤ mid q_hi.val := by
        dsimp [mid, gridM]; rw [hlo_r]; gcongr; linarith
      let I_u : Set unitInterval :=
        {s : unitInterval | mid q_lo.val ≤ (s : ℝ) ∧ (s : ℝ) ≤ mid q_hi.val}
      have hI_prop := isCompact_isConnected_unitInterval_Icc
        (hedge_mid_unit q_lo).1 hm_le (hedge_mid_unit q_hi).2
      refine ⟨f a '' I_u, hI_prop.1.image (hf a).continuous,
        hI_prop.2.image (f a) (hf a).continuous.continuousOn,
        ⟨⟨mid q_lo.val, hedge_mid_unit q_lo⟩, ⟨le_rfl, hm_le⟩, rfl⟩,
        ⟨⟨mid q_hi.val, hedge_mid_unit q_hi⟩, ⟨hm_le, le_rfl⟩, rfl⟩,
        fun l hl1 hl2 ↦ disjoint_left.mpr ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hs_pos : 0 < (s : ℝ) := lt_of_lt_of_le ((hu_pos q_lo.val).trans (hmid_mem q_lo).1) hs.1
      have hs_lt1 : (s : ℝ) < 1 := by
        have hq_le : (q_hi.val : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast (by omega : q_hi.val + 3 ≤ N)
        have hm_lt1 : mid q_hi.val < 1 := by
          rw [show mid q_hi.val = gridM N q_hi.val from rfl, gridM_eq N q_hi.val hN0,
            div_lt_one h4N]; linarith
        exact lt_of_le_of_lt hs.2 hm_lt1
      refine hbridge_disj_int a s l hs_pos hs_lt1 (fun w _ hw_cl ↦ ?_) (fun q' hlq' hq_cl ↦ ?_)
      · rw [hS_vert_cl] at hw_cl
        rcases hw_cl with ⟨_, hs_le⟩ | ⟨_, hs_ge⟩
        · exact not_gridM_le_gridR hN0 (hs.1.trans hs_le)
        · exact not_one_sub_gridR_le_gridM hN0 (by omega) (hs_ge.trans hs.2)
      · have hne1 : q'.val ≠ q_lo.val := fun h ↦
          hl1 (hlq'.trans (congrArg (fun x ↦ Sum.inr (a, x)) (Fin.ext h)))
        have hne2 : q'.val ≠ q_hi.val := fun h ↦
          hl2 (hlq'.trans (congrArg (fun x ↦ Sum.inr (a, x)) (Fin.ext h)))
        rw [hS_edge_cl] at hq_cl
        rcases (by omega : q'.val + 1 ≤ q_lo.val ∨ q_lo.val + 2 ≤ q'.val) with hle | hge
        · have h1 := hs.1.trans hq_cl.2
          rw [show mid q_lo.val = gridM N q_lo.val from rfl,
            show w q'.val = gridW N q'.val from rfl,
            gridM_eq N q_lo.val hN0, gridW_eq N q'.val hN0, div_le_div_iff_of_pos_right h4N] at h1
          have hle_r : (q'.val : ℝ) + 1 ≤ (q_lo.val : ℝ) := by exact_mod_cast hle
          linarith
        · have h1 := hq_cl.1.trans hs.2
          rw [show u q'.val = gridU N q'.val from rfl,
            show mid q_hi.val = gridM N q_hi.val from rfl,
            gridU_eq N q'.val hN0, gridM_eq N q_hi.val hN0, hlo_r,
            div_le_div_iff_of_pos_right h4N] at h1
          have hge_r : (q_lo.val : ℝ) + 2 ≤ (q'.val : ℝ) := by exact_mod_cast hge
          linarith
    have hm_mem : ∀ a (q : Fin (N - 2)),
        f a ⟨mid q.val, hedge_mid_unit q⟩ ∈ W (Sum.inr (a, q)) := fun a q ↦
      ⟨⟨mid q.val, hedge_mid_unit q⟩, hmid_mem q, rfl⟩
    rintro (v | ⟨a₁, q₁⟩) (w | ⟨a₂, q₂⟩) h
    · exact False.elim h
    · rcases h with ⟨hv0, hq0⟩ | ⟨hv1, hqN⟩
      · obtain ⟨J, hc, hconn, hvJ, hmJ, hdisj⟩ := hbridge_ve0 v a₂ q₂ hv0 hq0
        exact ⟨v.val, hvert_core v, J, hc, hconn, hvJ, ⟨_, hmJ, hm_mem a₂ q₂⟩, hdisj⟩
      · obtain ⟨J, hc, hconn, hvJ, hmJ, hdisj⟩ := hbridge_veN v a₂ q₂ hv1 hqN
        exact ⟨v.val, hvert_core v, J, hc, hconn, hvJ, ⟨_, hmJ, hm_mem a₂ q₂⟩, hdisj⟩
    · rcases h with ⟨hw0, hq0⟩ | ⟨hw1, hqN⟩
      · obtain ⟨J, hc, hconn, hwJ, hmJ, hdisj⟩ := hbridge_ve0 w a₁ q₁ hw0 hq0
        exact ⟨_, hedge_core a₁ q₁, J, hc, hconn, hmJ, ⟨w.val, hwJ, hvert_mem w⟩,
          fun l hl1 hl2 ↦ hdisj l hl2 hl1⟩
      · obtain ⟨J, hc, hconn, hwJ, hmJ, hdisj⟩ := hbridge_veN w a₁ q₁ hw1 hqN
        exact ⟨_, hedge_core a₁ q₁, J, hc, hconn, hmJ, ⟨w.val, hwJ, hvert_mem w⟩,
          fun l hl1 hl2 ↦ hdisj l hl2 hl1⟩
    · obtain ⟨rfl, hqq⟩ := h
      rcases hqq with h12 | h21
      · obtain ⟨J, hc, hconn, hm1J, hm2J, hdisj⟩ := hbridge_ee a₁ q₁ q₂ h12
        exact ⟨_, hedge_core a₁ q₁, J, hc, hconn, hm1J, ⟨_, hm2J, hm_mem a₁ q₂⟩, hdisj⟩
      · obtain ⟨J, hc, hconn, hm2J, hm1J, hdisj⟩ := hbridge_ee a₁ q₂ q₁ h21
        exact ⟨_, hedge_core a₁ q₁, J, hc, hconn, hm1J, ⟨_, hm2J, hm_mem a₁ q₂⟩,
          fun l hl1 hl2 ↦ hdisj l hl2 hl1⟩
  let k : ℕ := Fintype.card Idx
  have hk_pos : 0 < k := @Fintype.card_pos Idx _ ⟨Sum.inl hVert_ne.some⟩
  let eqv : Idx ≃ Fin k := Fintype.equivFin Idx
  let V : Fin k → Set G := fun i ↦ W (eqv.symm i)
  have hV_core_eq : ∀ i : Fin k, coverCore V i = coverCore W (eqv.symm i) := by
    intro i; ext z; simp only [mem_coverCore_iff, V]
    refine and_congr Iff.rfl ⟨fun h idx hne ↦ ?_, fun h j hne ↦ ?_⟩
    · simpa using h (eqv idx) (fun heq ↦ hne (by simpa using congrArg eqv.symm heq))
    · exact h (eqv.symm j) (fun heq ↦ hne (eqv.symm.injective heq))
  have hV_univ : (⋃ i, V i) = Set.univ := by
    change (⋃ i, W (eqv.symm i)) = Set.univ
    rw [eqv.symm.surjective.iUnion_comp]; exact hW_univ
  have hV_cl : ∀ i j : Fin k, (closure (V i) ∩ closure (V j)).Nonempty → (V i ∩ V j).Nonempty := by
    intro i j hij
    by_cases heq : i = j
    · subst heq; simpa [V] using (hW_conn (eqv.symm i)).nonempty
    · exact hadj_inter (eqv.symm i) (eqv.symm j)
        (hcl_adj (eqv.symm i) (eqv.symm j) (fun h ↦ heq (eqv.symm.injective h)) hij)
  have hV_core : ∀ i : Fin k, (coverCore V i).Nonempty := fun i ↦ by
    rw [hV_core_eq i]; exact hW_core (eqv.symm i)
  have hadj_of_ne : ∀ i j : Fin k, i ≠ j → (V i ∩ V j).Nonempty →
      Adj (eqv.symm i) (eqv.symm j) := fun i j hij hne ↦
    hcl_adj (eqv.symm i) (eqv.symm j) (fun h ↦ hij (eqv.symm.injective h))
      ⟨hne.some, subset_closure hne.some_mem.1, subset_closure hne.some_mem.2⟩
  refine ⟨k, hk_pos, V, fun i ↦ hW_open (eqv.symm i), hV_univ,
    fun i ↦ hW_conn (eqv.symm i), fun i ↦ hW_diam (eqv.symm i), hV_core,
    IsTautCover.of_forall_coverCore_nonempty hV_univ hV_core hV_cl,
    fun i j l hij hjl hil h1 h2 h3 ↦
      hadj_no3 (eqv.symm i) (eqv.symm j) (eqv.symm l)
        (hadj_of_ne i j hij h1) (hadj_of_ne j l hjl h2) (hadj_of_ne i l hil h3),
    fun j t hjt hne ↦ ?_⟩
  obtain ⟨p, hp, J, hc, hconn, hpJ, hJt, hdisj⟩ :=
    hbridge (eqv.symm j) (eqv.symm t) (hadj_of_ne j t hjt hne)
  exact ⟨p, (hV_core_eq j).symm ▸ hp, J, hc, hconn, hpJ, hJt, fun l hlj hlt ↦
    hdisj (eqv.symm l) (fun h ↦ hlj (eqv.symm.injective h)) (fun h ↦ hlt (eqv.symm.injective h))⟩

end TautGraphCover

section FreeArcFamilies

open Set Function

private lemma infinite_of_isOpen_nonempty {G : Type*} [TopologicalSpace G] [T1Space G]
    [ConnectedSpace G] [Nontrivial G] {U : Set G} (hUo : IsOpen U) (hne : U.Nonempty) :
    U.Infinite := by
  intro hfin
  obtain ⟨x₀, hx₀⟩ := hne
  have hsingle_open : IsOpen ({x₀} : Set G) := by
    have heq : ({x₀} : Set G) = U \ (U \ {x₀}) := by
      ext z; by_cases h : z = x₀ <;> simp [h, hx₀]
    rw [heq]; exact hUo.sdiff (hfin.subset sdiff_subset).isClosed
  rcases isClopen_iff.mp ⟨isClosed_singleton, hsingle_open⟩ with hemp | huniv
  · exact (singleton_nonempty x₀).ne_empty hemp
  · obtain ⟨a, b, hab⟩ := exists_pair_ne G
    have ha : a ∈ ({x₀} : Set G) := huniv ▸ mem_univ a
    have hb : b ∈ ({x₀} : Set G) := huniv ▸ mem_univ b
    exact hab ((mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm)

private lemma exists_pairwise_ne_mem_sdiff {G : Type*} [TopologicalSpace G] [T1Space G]
    [ConnectedSpace G] [Nontrivial G] {F : Set G} (hF : F.Finite) :
    ∀ (n : ℕ) (U : Fin n → Set G), (∀ r, IsOpen (U r) ∧ (U r).Nonempty) →
      ∃ x : Fin n → G, Function.Injective x ∧ ∀ r, x r ∈ U r \ F
  | 0, _, _ => ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
  | n + 1, U, hU => by
    obtain ⟨x', hx'_inj, hx'_mem⟩ :=
      exists_pairwise_ne_mem_sdiff hF n (fun r ↦ U r.castSucc) (fun r ↦ hU r.castSucc)
    have hF' : (F ∪ Set.range x').Finite := hF.union (finite_range x')
    have hinf : (U (Fin.last n)).Infinite :=
      infinite_of_isOpen_nonempty (hU (Fin.last n)).1 (hU (Fin.last n)).2
    obtain ⟨y, hyU, hy_not⟩ := (hinf.sdiff hF').nonempty
    refine ⟨Fin.snoc x' y, fun a b hab ↦ ?_, fun r ↦ ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hx'_inj hab)
      · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
        exact False.elim (hy_not (Or.inr ⟨a', hab⟩))
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact False.elim (hy_not (Or.inr ⟨b', hab.symm⟩))
      · rfl
    · refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · simpa using ⟨hyU, fun h ↦ hy_not (Or.inl h)⟩
      · simpa using hx'_mem r'

private lemma exists_pairwise_disjoint_open_nhds {G : Type*} [TopologicalSpace G] [T2Space G]
    {n : ℕ} {x : Fin n → G} (hx : Function.Injective x) :
    ∃ B : Fin n → Set G, (∀ r, IsOpen (B r) ∧ x r ∈ B r) ∧ Pairwise (Disjoint on B) := by
  classical
  have hsep : ∀ r s : Fin n,
      ∃ U V : Set G, IsOpen U ∧ IsOpen V ∧ x r ∈ U ∧ x s ∈ V ∧ (r ≠ s → Disjoint U V) := by
    intro r s
    by_cases h : r = s
    · subst h; exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, mem_univ _, mem_univ _,
        fun hne ↦ absurd rfl hne⟩
    · obtain ⟨U, V, hUo, hVo, hrU, hsV, hUV⟩ := t2_separation (hx.ne h)
      exact ⟨U, V, hUo, hVo, hrU, hsV, fun _ ↦ hUV⟩
  let U : Fin n → Fin n → Set G := fun r s ↦ (hsep r s).choose
  let V : Fin n → Fin n → Set G := fun r s ↦ (hsep r s).choose_spec.choose
  refine ⟨fun r ↦ (⋂ s : Fin n, U r s) ∩ (⋂ s : Fin n, V s r), fun r ↦ ⟨?_, ?_⟩, fun r s hrs ↦ ?_⟩
  · exact (isOpen_iInter_of_finite fun s ↦ (hsep r s).choose_spec.choose_spec.1).inter
      (isOpen_iInter_of_finite fun s ↦ (hsep s r).choose_spec.choose_spec.2.1)
  · exact ⟨mem_iInter.mpr fun s ↦ (hsep r s).choose_spec.choose_spec.2.2.1,
      mem_iInter.mpr fun s ↦ (hsep s r).choose_spec.choose_spec.2.2.2.1⟩
  · exact disjoint_of_subset (inter_subset_left.trans (iInter_subset _ s))
      (inter_subset_right.trans (iInter_subset _ r))
      ((hsep r s).choose_spec.choose_spec.2.2.2.2 hrs)

/-- Given any finite family of nonempty open subsets `Ω : ι → Set G` of a metric topological graph
`G`, there exist pairwise disjoint open free-arc neighborhoods `W i ⊆ Ω i` parameterized by open
embeddings `γ i : Ioo (0 : ℝ) 1 → G` together with compact subarcs `A i = range (σ i) ⊆ W i`. -/
theorem IsTopologicalGraph.exists_pairwiseDisjoint_freeArcs
    {G : Type*} [MetricSpace G] (hG : IsTopologicalGraph G) {ι : Type*} [Finite ι]
    (Ω : ι → Set G) (hΩ : ∀ i, IsOpen (Ω i) ∧ (Ω i).Nonempty) :
    ∃ (γ : ι → Ioo (0 : ℝ) 1 → G) (c' c d d' : ι → Ioo (0 : ℝ) 1)
      (σ : ι → unitInterval → G) (W A : ι → Set G),
      (∀ i : ι,
        Topology.IsEmbedding (γ i) ∧
        IsOpen (Set.range (γ i)) ∧
        c' i < c i ∧ c i < d i ∧ d i < d' i ∧
        W i = γ i '' Ioo (c' i) (d' i) ∧
        A i = γ i '' Icc (c i) (d i) ∧
        IsOpen (W i) ∧
        A i ⊆ W i ∧
        W i ⊆ Ω i ∧
        Topology.IsEmbedding (σ i) ∧
        Set.range (σ i) = A i ∧
        (σ i 0 : G) = γ i (c i) ∧
        (σ i 1 : G) = γ i (d i)) ∧
      Pairwise (Disjoint on W) := by
  have : ConnectedSpace G := hG.connectedSpace
  have : T2Space G := hG.t2Space
  have : Nontrivial G := hG.nontrivial
  let _ := Fintype.ofFinite ι
  obtain ⟨m, e, he⟩ := hG.2.2.2
  let n : ℕ := Fintype.card ι
  let eqv : ι ≃ Fin n := Fintype.equivFin ι
  obtain ⟨x, hx_inj, hx_mem⟩ := exists_pairwise_ne_mem_sdiff he.graphVertexSet_finite n
    (fun r ↦ Ω (eqv.symm r)) (fun r ↦ hΩ (eqv.symm r))
  obtain ⟨B, hB_prop, hB_disj⟩ := exists_pairwise_disjoint_open_nhds hx_inj
  have hex_edge : ∀ r : Fin n, ∃ a : Fin m, x r ∈ arcOpenInterior (e a) := fun r ↦
    mem_iUnion.mp (he.compl_graphVertexSet_eq_iUnion ▸ (hx_mem r).2)
  choose edge_of hx_int using hex_edge
  let h_ioo : ∀ r : Fin n, arcOpenInterior (e (edge_of r)) ≃ₜ Ioo (0 : ℝ) 1 := fun r ↦
    (he.nonempty_homeomorph_Ioo_arcOpenInterior (edge_of r)).some
  let γ : ι → Ioo (0 : ℝ) 1 → G := fun i ↦ Subtype.val ∘ (h_ioo (eqv i)).symm
  have hγ_emb : ∀ i : ι, Topology.IsEmbedding (γ i) := fun i ↦
    Topology.IsEmbedding.subtypeVal.comp (h_ioo (eqv i)).symm.isEmbedding
  have hγ_rng : ∀ i : ι, Set.range (γ i) = arcOpenInterior (e (edge_of (eqv i))) := fun i ↦ by
    dsimp [γ]
    rw [range_comp, (h_ioo (eqv i)).symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have hγ_open_emb : ∀ i : ι, Topology.IsOpenEmbedding (γ i) := fun i ↦
    (he.isOpen_arcOpenInterior (edge_of (eqv i))).isOpenEmbedding_subtypeVal.comp
      (h_ioo (eqv i)).symm.isOpenEmbedding
  have hex_ball : ∀ i : ι, ∃ (t : Ioo (0 : ℝ) 1) (ε : ℝ),
      0 < ε ∧ Metric.ball t ε ⊆ γ i ⁻¹' (Ω i ∩ B (eqv i)) := fun i ↦ by
    let r := eqv i
    let t : Ioo (0 : ℝ) 1 := h_ioo r ⟨x r, hx_int r⟩
    have ht_mem : γ i t ∈ Ω i ∩ B r := by
      have hgt : γ i t = x r := congrArg Subtype.val ((h_ioo r).symm_apply_apply ⟨x r, hx_int r⟩)
      rw [hgt]
      exact ⟨eqv.symm_apply_apply i ▸ (hx_mem r).1, (hB_prop r).2⟩
    have hnhds : γ i ⁻¹' (Ω i ∩ B r) ∈ nhds t :=
      (hγ_emb i).continuous.continuousAt (((hΩ i).1.inter (hB_prop r).1).mem_nhds ht_mem)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    exact ⟨t, ε, hε, hball⟩
  choose t₀ ε₀ hε₀ hball₀ using hex_ball
  let δ : ι → ℝ := fun i ↦ min (ε₀ i / 2) (min ((t₀ i : ℝ) / 2) ((1 - (t₀ i : ℝ)) / 2))
  have ht₁ : ∀ i, (0 : ℝ) < t₀ i := fun i ↦ (t₀ i).property.1
  have ht₂ : ∀ i, (t₀ i : ℝ) < 1 := fun i ↦ (t₀ i).property.2
  have hδ_pos : ∀ i, 0 < δ i := fun i ↦
    lt_min (half_pos (hε₀ i)) (lt_min (half_pos (ht₁ i)) (by linarith [ht₂ i]))
  have hδ_t : ∀ i, δ i ≤ (t₀ i : ℝ) / 2 := fun i ↦ (min_le_right _ _).trans (min_le_left _ _)
  have hδ_1 : ∀ i, δ i ≤ (1 - (t₀ i : ℝ)) / 2 := fun i ↦ (min_le_right _ _).trans (min_le_right _ _)
  have hδ_ε : ∀ i, δ i ≤ ε₀ i / 2 := fun i ↦ min_le_left _ _
  let c' : ι → Ioo (0 : ℝ) 1 := fun i ↦
    ⟨(t₀ i : ℝ) - δ i, by linarith [ht₁ i, hδ_t i], by linarith [ht₂ i, hδ_pos i]⟩
  let c : ι → Ioo (0 : ℝ) 1 := fun i ↦
    ⟨(t₀ i : ℝ) - δ i / 2, by linarith [ht₁ i, hδ_t i], by linarith [ht₂ i, hδ_pos i]⟩
  let d : ι → Ioo (0 : ℝ) 1 := fun i ↦
    ⟨(t₀ i : ℝ) + δ i / 2, by linarith [ht₁ i, hδ_pos i], by linarith [ht₂ i, hδ_1 i]⟩
  let d' : ι → Ioo (0 : ℝ) 1 := fun i ↦
    ⟨(t₀ i : ℝ) + δ i, by linarith [ht₁ i, hδ_pos i], by linarith [ht₂ i, hδ_1 i]⟩
  have hord : ∀ i, c' i < c i ∧ c i < d i ∧ d i < d' i := fun i ↦ by
    have hd := hδ_pos i
    exact ⟨Subtype.coe_lt_coe.mp (by dsimp [c', c]; linarith),
      Subtype.coe_lt_coe.mp (by dsimp [c, d]; linarith),
      Subtype.coe_lt_coe.mp (by dsimp [d, d']; linarith)⟩
  let W : ι → Set G := fun i ↦ γ i '' Ioo (c' i) (d' i)
  let A : ι → Set G := fun i ↦ γ i '' Icc (c i) (d i)
  have hW_sub : ∀ i, W i ⊆ Ω i ∩ B (eqv i) := by
    rintro i _ ⟨u, hu, rfl⟩
    refine hball₀ i ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hu1 : (t₀ i : ℝ) - δ i < (u : ℝ) := Subtype.coe_lt_coe.mp hu.1
    have hu2 : (u : ℝ) < (t₀ i : ℝ) + δ i := Subtype.coe_lt_coe.mp hu.2
    have hε_le := hδ_ε i
    exact ⟨by linarith, by linarith⟩
  have hcd_real : ∀ i, (c i : ℝ) < (d i : ℝ) := fun i ↦ Subtype.coe_lt_coe.mp (hord i).2.1
  let φ : ι → unitInterval → Ioo (0 : ℝ) 1 := fun i u ↦
    ⟨((iccHomeomorphUnitInterval (hcd_real i)).symm u : ℝ),
      lt_of_lt_of_le (c i).property.1 ((iccHomeomorphUnitInterval (hcd_real i)).symm u).property.1,
      lt_of_le_of_lt ((iccHomeomorphUnitInterval (hcd_real i)).symm u).property.2 (d i).property.2⟩
  let σ : ι → unitInterval → G := fun i ↦ γ i ∘ φ i
  refine ⟨γ, c', c, d, d', σ, W, A, fun i ↦ ?_, fun i j hij ↦ disjoint_of_subset
    (fun z hz ↦ (hW_sub i hz).2) (fun z hz ↦ (hW_sub j hz).2) (hB_disj (eqv.injective.ne hij))⟩
  have hφ_cont : Continuous (φ i) := Continuous.subtype_mk
    (continuous_subtypeVal.comp (iccHomeomorphUnitInterval (hcd_real i)).symm.continuous) _
  have hφ_inj : Function.Injective (φ i) := fun u v huv ↦
    (iccHomeomorphUnitInterval (hcd_real i)).symm.injective
      (Subtype.ext (congrArg (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) huv))
  have hφ_rng : Set.range (φ i) = Icc (c i) (d i) := by
    ext y; simp only [φ, mem_range, mem_Icc]
    refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨((iccHomeomorphUnitInterval (hcd_real i)).symm u).property.1,
        ((iccHomeomorphUnitInterval (hcd_real i)).symm u).property.2⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨iccHomeomorphUnitInterval (hcd_real i) ⟨y.val, hy1, hy2⟩, by ext; simp⟩⟩
  refine ⟨hγ_emb i, hγ_rng i ▸ he.isOpen_arcOpenInterior _,
    (hord i).1, (hord i).2.1, (hord i).2.2, rfl, rfl,
    (hγ_open_emb i).isOpenMap _ isOpen_Ioo,
    image_mono (Icc_subset_Ioo (hord i).1 (hord i).2.2),
    fun z hz ↦ (hW_sub i hz).1,
    (hγ_emb i).comp (hφ_cont.isClosedEmbedding hφ_inj).isEmbedding,
    by dsimp [σ]; rw [range_comp, hφ_rng],
    by simp only [σ, Function.comp_apply]; congr 1; ext; simp [φ],
    by simp only [σ, Function.comp_apply]; congr 1; ext; simp [φ]⟩

end FreeArcFamilies

section Examples

open Set Function

private def tautUnitCover : Fin 2 → Set unitInterval := fun i ↦
  if i = 0 then {t : unitInterval | (t : ℝ) < 2 / 3} else {t : unitInterval | 1 / 3 < (t : ℝ)}

private lemma tautUnitCover_spec :
    (∀ i, IsOpen (tautUnitCover i)) ∧ IsTautCover tautUnitCover ∧
      IsNoThreeCycleCover tautUnitCover := by
  have hU0 : tautUnitCover 0 = {t : unitInterval | (t : ℝ) < 2 / 3} := rfl
  have hU1 : tautUnitCover 1 = {t : unitInterval | 1 / 3 < (t : ℝ)} := rfl
  have hopen : ∀ i, IsOpen (tautUnitCover i) := fun i ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [hU0]; exact isOpen_unitInterval_lt (2 / 3)
    · rw [hU1]; exact isOpen_unitInterval_gt (1 / 3)
  have huniv : (⋃ i, tautUnitCover i) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun t ↦ (lt_or_ge (t : ℝ) (2 / 3)).elim
      (fun h ↦ mem_iUnion.mpr ⟨0, hU0 ▸ h⟩)
      (fun h ↦ mem_iUnion.mpr ⟨1, by rw [hU1]; change (1 : ℝ) / 3 < (t : ℝ); linarith⟩)
  have hcl0 : closure (tautUnitCover 0) = {t : unitInterval | (t : ℝ) ≤ 2 / 3} :=
    hU0 ▸ closure_unitInterval_lt (by norm_num) (by norm_num)
  have hcl1 : closure (tautUnitCover 1) = {t : unitInterval | 1 / 3 ≤ (t : ℝ)} :=
    hU1 ▸ closure_unitInterval_gt (by norm_num) (by norm_num)
  have hcore : ∀ i, (coverCore tautUnitCover i).Nonempty := fun i ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨0, mem_coverCore_iff.mpr ⟨by rw [hU0]; norm_num, fun j hj ↦ by
        have hj1 : j = 1 := by omega
        rw [hj1, hcl1]; simp⟩⟩
    · exact ⟨1, mem_coverCore_iff.mpr ⟨by rw [hU1]; norm_num, fun j hj ↦ by
        have hj0 : j = 0 := by omega
        rw [hj0, hcl0]; simp; norm_num⟩⟩
  have hhalf : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ∈
      tautUnitCover 0 ∩ tautUnitCover 1 := ⟨by rw [hU0]; norm_num, by rw [hU1]; norm_num⟩
  refine ⟨hopen, IsTautCover.of_forall_coverCore_nonempty huniv hcore fun i j _ ↦ ?_,
    fun i j l hij hjl hil ↦ by omega⟩
  (obtain rfl | rfl : i = 0 ∨ i = 1 := by omega) <;>
    (obtain rfl | rfl : j = 0 ∨ j = 1 := by omega)
  · exact ⟨0, by rw [hU0]; norm_num, by rw [hU0]; norm_num⟩
  · exact ⟨_, hhalf⟩
  · exact ⟨_, hhalf.symm⟩
  · exact ⟨1, by rw [hU1]; norm_num, by rw [hU1]; norm_num⟩

/-- Positive non-vacuity witness for `IsTautCover` and `IsNoThreeCycleCover` on `unitInterval`. -/
theorem exists_nontrivial_isTautCover :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (U : Fin 2 → Set X),
      (∀ i, IsOpen (U i)) ∧ IsTautCover U ∧ IsNoThreeCycleCover U :=
  ⟨unitInterval, inferInstance, inferInstance, tautUnitCover, tautUnitCover_spec⟩

/-- Negative witness for `IsTautCover` on `unitInterval`: `{[0, 1/2), (1/2, 1]}` does not cover
`1/2` and its closures meet at `1/2` while the sets are disjoint. -/
theorem exists_nontrivial_not_isTautCover :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (U : Fin 2 → Set X),
      (∀ i, IsOpen (U i)) ∧ ¬ IsTautCover U := by
  let U : Fin 2 → Set unitInterval := fun i ↦
    if i = 0 then {t : unitInterval | (t : ℝ) < 1 / 2} else {t : unitInterval | 1 / 2 < (t : ℝ)}
  refine ⟨unitInterval, inferInstance, inferInstance, U, fun i ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact isOpen_unitInterval_lt (1 / 2)
    · exact isOpen_unitInterval_gt (1 / 2)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp ((isTautCover_iff.mp h).1 ▸ Set.mem_univ
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))
    (obtain rfl | rfl : i = 0 ∨ i = 1 := by omega) <;> simp [U] at hi

/-- Positive witness for `IsNoThreeCycleCover` on `unitInterval`. -/
theorem exists_nontrivial_isNoThreeCycleCover :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (U : Fin 2 → Set X),
      IsNoThreeCycleCover U :=
  ⟨unitInterval, inferInstance, inferInstance, tautUnitCover, tautUnitCover_spec.2.2⟩

/-- Negative witness for `IsNoThreeCycleCover` on `unitInterval`: three open intervals all
containing `1/2` form a three-cycle. -/
theorem exists_nontrivial_not_isNoThreeCycleCover :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (U : Fin 3 → Set X),
      (∀ i, IsOpen (U i)) ∧ ¬ IsNoThreeCycleCover U := by
  let U : Fin 3 → Set unitInterval := fun i ↦
    if i = 0 then {t : unitInterval | (t : ℝ) < 2 / 3}
    else if i = 1 then {t : unitInterval | 1 / 4 < (t : ℝ) ∧ (t : ℝ) < 3 / 4}
    else {t : unitInterval | 1 / 3 < (t : ℝ)}
  refine ⟨unitInterval, inferInstance, inferInstance, U, fun i ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact isOpen_unitInterval_lt (2 / 3)
    · exact isOpen_unitInterval_Ioo (1 / 4) (3 / 4)
    · exact isOpen_unitInterval_gt (1 / 3)
  · exact (isNoThreeCycleCover_iff.mp h) 0 1 2 (by decide) (by decide) (by decide)
      ⟨⟨1 / 2, by norm_num, by norm_num⟩, by simp [U]; norm_num, by simp [U]; norm_num⟩
      ⟨⟨1 / 2, by norm_num, by norm_num⟩, by simp [U]; norm_num, by simp [U]; norm_num⟩
      ⟨⟨1 / 2, by norm_num, by norm_num⟩, by simp [U]; norm_num, by simp [U]; norm_num⟩

end Examples

end TopologicalSpace

end
