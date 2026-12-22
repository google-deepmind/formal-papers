module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.PlanePartition
public import PaperLib.Combinatorics.Young.FrobeniusSymbol

import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Log.Eval
import TauCeti.RingTheory.PowerSeries.Log.PiTopology

/-!
# Main-Diagonal Trace, Horizontal Level Slicing, and Frobenius Coordinates of Plane Partitions

This module develops the main-diagonal trace statistic on plane partitions, the order isomorphism
with finitely supported antitone chains of $2$-dimensional Young diagrams via horizontal level
slicing, the inclusion characterization and bundled `Fin`-indexed coordinate equivalence for
Frobenius coordinates on `YoungDiagram`, and exact small-volume and fixed-trace enumerations:

1. **Main-diagonal trace (`PlanePartition.trace`)**: sums the diagonal entries $\pi(i, i)$ over the
   finite support of a plane partition $\pi$, vanishing if and only if $\pi = \bot$
   (`PlanePartition.trace_eq_zero_iff`), bounded by `π.volume` (`PlanePartition.trace_le_volume`),
   coinciding with the size of the central Okounkov--Reshetikhin--Vafa diagonal slice
   `(π.diagSlice 0).card` (`PlanePartition.trace_eq_card_diagSlice_zero`), and cutting out finite
   joint `(volume, trace)` fibers (`PlanePartition.finite_volume_and_trace_eq`).
2. **Horizontal level slicing (`PlanePartition.heightSlice`, `PlanePartition.heightSliceEquiv`)**:
   slices a plane partition horizontally at height $k$ into the Young diagram
   $\{(i, j) \in \mathbb{N}^2 \mid k < \pi(i, j)\}$, establishing an explicit order isomorphism
   `PlanePartition.heightSliceEquiv` onto finitely supported antitone chains of Young diagrams
   (`PlanePartition.IsAntitoneDiagramChain`) and decomposing `π.volume` into slice cardinalities
   (`PlanePartition.volume_eq_finsum_card_heightSlice`) and `π.trace` into slice Durfee square side
   lengths (`PlanePartition.trace_eq_finsum_durfee_heightSlice`).
3. **Frobenius inclusion order and bundled coordinates (`YoungDiagram.FrobeniusCoord`,
   `YoungDiagram.frobeniusEquiv`)**: characterizes containment $\mu \le \nu$ of Young diagrams via
   Durfee square side lengths and pointwise bounds on `YoungDiagram.frobeniusArm` and
   `YoungDiagram.frobeniusLeg` (`YoungDiagram.le_iff_durfee_and_frobenius`), and packages the
   strictly decreasing arm and leg tuples on `Fin d` into `YoungDiagram.FrobeniusCoord` via the
   computable equivalence `YoungDiagram.frobeniusEquiv`.
4. **Small-volume and fixed-trace benchmarks**: establishes $|\mathrm{PP}_4| = 13$
   (`PlanePartition.natCard_volume_four`), $|\mathrm{PP}_5| = 24$
   (`PlanePartition.natCard_volume_five`), and $|\{\pi \mid |\pi| = 4 \wedge \mathrm{tr}(\pi) = 2\}|
   = 6$ (`PlanePartition.natCard_volume_four_trace_two`).

## Main declarations

- `PlanePartition.trace`, `PlanePartition.trace_mono`, `PlanePartition.trace_le_volume`,
  `PlanePartition.trace_eq_zero_iff`, `PlanePartition.trace_pos_iff`,
  `PlanePartition.trace_eq_sum_range_of_forall_eq_zero`,
  `PlanePartition.trace_eq_sum_range_of_fitsInBox`, `PlanePartition.trace_eq_finsum`,
  `PlanePartition.trace_eq_card_diagSlice_zero`, `PlanePartition.finite_volume_and_trace_eq`,
  `PlanePartition.instFiniteVolumeTraceSubtype`.
- `PlanePartition.heightSlice`, `PlanePartition.mem_heightSlice`,
  `PlanePartition.antitone_heightSlice`, `PlanePartition.heightSlice_eq_bot_of_volume_le`,
  `PlanePartition.finite_heightSlice_support`, `PlanePartition.IsAntitoneDiagramChain`,
  `PlanePartition.heightSliceEquiv`, `PlanePartition.volume_eq_sum_range_card_heightSlice`,
  `PlanePartition.volume_eq_finsum_card_heightSlice`,
  `PlanePartition.trace_eq_sum_range_durfee_heightSlice`,
  `PlanePartition.trace_eq_finsum_durfee_heightSlice`.
- `YoungDiagram.le_iff_durfee_and_frobenius`, `YoungDiagram.FrobeniusCoord`,
  `YoungDiagram.frobeniusEquiv`, `YoungDiagram.durfee_frobeniusEquiv_symm`,
  `YoungDiagram.frobeniusArm_frobeniusEquiv_symm`,
  `YoungDiagram.frobeniusLeg_frobeniusEquiv_symm`, `YoungDiagram.card_frobeniusEquiv_symm`.
- `PlanePartition.natCard_volume_four`, `PlanePartition.natCard_volume_five`,
  `PlanePartition.natCard_volume_four_trace_two`.

## References

* Peter Lindqvist, *Two formulas for plane paritions*, arXiv:2105.08385 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Finset

/-! ### Main-diagonal trace of a plane partition -/

namespace PlanePartition

/-- The **main-diagonal trace** $\mathrm{tr}(\pi) = \sum_{i \ge 0} \pi(i, i)$ of a plane partition
$\pi$, summed over the main diagonal of its finite support. -/
noncomputable def trace (π : PlanePartition) : ℕ :=
  ∑ p ∈ π.support.filter (fun p ↦ p.1 = p.2), π p.1 p.2

/-- Explicit support-sum formula for `PlanePartition.trace`. -/
theorem trace_def (π : PlanePartition) :
    π.trace = ∑ p ∈ π.support.filter (fun p ↦ p.1 = p.2), π p.1 p.2 := by rfl

/-- The empty plane partition `⊥` has main-diagonal trace `0`. -/
@[simp] theorem trace_bot : (⊥ : PlanePartition).trace = 0 := by simp [trace_def]

private lemma eq_bot_of_apply_zero_zero_eq_zero {π : PlanePartition} (h0 : π 0 0 = 0) : π = ⊥ :=
  ext_iff_apply.mpr fun i j ↦ Nat.eq_zero_of_le_zero ((π.antitone i.zero_le j.zero_le).trans_eq h0)

private lemma unitPart_zero_zero_and_support :
    unitPart 0 0 = 1 ∧ unitPart.support = {(0, 0)} := by
  have hv := volume_unitPart; rw [volume_def] at hv
  have h00_ne : unitPart 0 0 ≠ 0 := fun h0 ↦ by
    rw [eq_bot_of_apply_zero_zero_eq_zero h0, support_bot, Finset.sum_empty] at hv; omega
  have hpos : 0 < unitPart 0 0 := Nat.pos_of_ne_zero h00_ne
  have hmem : (0, 0) ∈ unitPart.support := (mem_support (p := (0, 0))).mpr h00_ne
  rw [← Finset.add_sum_erase _ _ hmem] at hv; dsimp only at hv
  have h00_eq : unitPart 0 0 = 1 := by omega
  have hsum0 : ∑ p ∈ unitPart.support.erase (0, 0), unitPart p.1 p.2 = 0 := by omega
  have herase : unitPart.support.erase (0, 0) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      mem_support.mp (Finset.mem_of_mem_erase hp) (Finset.sum_eq_zero_iff.mp hsum0 p hp)
  refine ⟨h00_eq, Finset.ext fun p ↦ ?_⟩
  rw [Finset.mem_singleton]
  exact ⟨fun hp ↦ by
      by_contra hne
      exact Finset.notMem_empty p (herase ▸ Finset.mem_erase.mpr ⟨hne, hp⟩),
    fun hp ↦ hp ▸ hmem⟩

/-- The single-cell plane partition `unitPart` has main-diagonal trace `1`. -/
@[simp] theorem trace_unitPart : unitPart.trace = 1 := by
  obtain ⟨h00, hsupp⟩ := unitPart_zero_zero_and_support
  rw [trace_def, hsupp, Finset.filter_singleton, ite_eq_left rfl, Finset.sum_singleton, h00]

/-- Pointwise order monotonicity of `PlanePartition.trace`: $\pi_1 \le \pi_2 \implies
\mathrm{tr}(\pi_1) \le \mathrm{tr}(\pi_2)$. -/
@[gcongr] theorem trace_mono {π₁ π₂ : PlanePartition} (h : π₁ ≤ π₂) : π₁.trace ≤ π₂.trace := by
  rw [trace_def, trace_def]
  have hsub : π₁.support.filter (fun p ↦ p.1 = p.2) ⊆ π₂.support.filter (fun p ↦ p.1 = p.2) := by
    intro p hp; simp only [Finset.mem_filter, mem_support] at hp ⊢
    exact ⟨Nat.pos_iff_ne_zero.mp ((Nat.pos_of_ne_zero hp.1).trans_le (le_def.mp h p.1 p.2)), hp.2⟩
  exact (Finset.sum_le_sum fun p _ ↦ le_def.mp h p.1 p.2).trans (Finset.sum_le_sum_of_subset hsub)

/-- The main-diagonal trace of any plane partition is at most its volume. -/
theorem trace_le_volume (π : PlanePartition) : π.trace ≤ π.volume := by
  rw [trace_def, volume_def]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private lemma apply_zero_zero_le_trace (π : PlanePartition) : π 0 0 ≤ π.trace := by
  by_cases h0 : π 0 0 = 0
  · omega
  · rw [trace_def]
    have hmem : (0, 0) ∈ π.support.filter (fun p ↦ p.1 = p.2) :=
      Finset.mem_filter.mpr ⟨(mem_support (p := (0, 0))).mpr h0, rfl⟩
    exact Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ π p.1 p.2) (fun _ _ ↦ Nat.zero_le _) hmem

/-- A plane partition has main-diagonal trace `0` if and only if it equals `⊥`. -/
@[simp, grind =] theorem trace_eq_zero_iff {π : PlanePartition} : π.trace = 0 ↔ π = ⊥ :=
  ⟨fun h ↦ eq_bot_of_apply_zero_zero_eq_zero
      (Nat.eq_zero_of_le_zero ((apply_zero_zero_le_trace π).trans_eq h)),
   fun h ↦ h ▸ trace_bot⟩

/-- A plane partition has positive main-diagonal trace if and only if it is nonempty (`π ≠ ⊥`). -/
theorem trace_pos_iff {π : PlanePartition} : 0 < π.trace ↔ π ≠ ⊥ := by
  rw [Nat.pos_iff_ne_zero, ne_eq, trace_eq_zero_iff]

/-- If every diagonal entry $\pi(i, i)$ vanishes for $i \ge N$, then
$\mathrm{tr}(\pi) = \sum_{i < N} \pi(i, i)$. -/
theorem trace_eq_sum_range_of_forall_eq_zero {N : ℕ} {π : PlanePartition}
    (hN : ∀ i, N ≤ i → π i i = 0) :
    π.trace = ∑ i ∈ Finset.range N, π i i := by
  let diagEmb : ℕ ↪ ℕ × ℕ := ⟨fun i ↦ (i, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  rw [trace_def, show ∑ i ∈ Finset.range N, π i i =
    ∑ p ∈ (Finset.range N).map diagEmb, π p.1 p.2 by rw [Finset.sum_map]; rfl]
  refine Finset.sum_subset (fun ⟨i, j⟩ hp ↦ ?_) fun p hp hnot ↦ ?_
  · simp only [Finset.mem_filter, mem_support] at hp; rcases hp with ⟨hne, rfl⟩
    refine Finset.mem_map.mpr ⟨i, Finset.mem_range.mpr ?_, rfl⟩
    by_contra! hge; exact hne (hN i hge)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨mem_support.mpr hne, rfl⟩)

/-- When $\pi \in \mathrm{PP}(a, b, c)$, its main-diagonal trace equals
$\sum_{i < \min(a, b)} \pi(i, i)$. -/
theorem trace_eq_sum_range_of_fitsInBox {a b c : ℕ} {π : PlanePartition}
    (hπ : π.FitsInBox a b c) :
    π.trace = ∑ i ∈ Finset.range (min a b), π i i :=
  trace_eq_sum_range_of_forall_eq_zero fun i hi ↦ (fitsInBox_iff.mp hπ).2 i i (by omega)

/-- Expression of `PlanePartition.trace` as a `finsum` over $\mathbb{N}$:
$\mathrm{tr}(\pi) = \sum_{i : \mathbb{N}} \pi(i, i)$. -/
theorem trace_eq_finsum (π : PlanePartition) : π.trace = ∑ᶠ i : ℕ, π i i := by
  have hbox := fitsInBox_of_volume_le (le_rfl : π.volume ≤ π.volume)
  have hzero : ∀ i, π.volume ≤ i → π i i = 0 := fun i hi ↦
    (fitsInBox_iff.mp hbox).2 i i (Or.inl hi)
  rw [trace_eq_sum_range_of_forall_eq_zero hzero,
    finsum_eq_sum_of_support_subset _ (s := Finset.range π.volume)]
  intro i hi; rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hge; exact Function.mem_support.mp hi (hzero i hge)

/-- The main-diagonal trace $\mathrm{tr}(\pi)$ equals the cell count $|\lambda^{(0)}(\pi)|$ of the
central Okounkov--Reshetikhin--Vafa diagonal slice. -/
theorem trace_eq_card_diagSlice_zero (π : PlanePartition) :
    π.trace = (π.diagSlice 0).card := by
  have hrow (r : ℕ) : (π.diagSlice 0).rowLen r = π r r := by
    have h := congrArg (fun q : PlanePartition ↦ q r r) (diagSliceEquiv.symm_apply_apply π)
    simpa only [diagSliceEquiv_symm_apply, diagSliceEquiv_apply, sub_self, min_self] using h
  have hbox := fitsInBox_of_volume_le (le_rfl : π.volume ≤ π.volume)
  have hcol : (π.diagSlice 0).colLen 0 ≤ π.volume := by
    by_contra! hlt
    have hm := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
    rw [hrow, (fitsInBox_iff.mp hbox).2 π.volume π.volume (Or.inl le_rfl)] at hm
    exact Nat.not_lt_zero 0 hm
  rw [trace_eq_sum_range_of_fitsInBox hbox, min_self,
    YoungDiagram.card_eq_sum_range_rowLen _ hcol]
  exact Finset.sum_congr rfl fun r _ ↦ (hrow r).symm

/-- For every $n, t \in \mathbb{N}$, the set of plane partitions of volume $n$ and trace $t$ is
finite. -/
theorem finite_volume_and_trace_eq (n t : ℕ) :
    {π : PlanePartition | π.volume = n ∧ π.trace = t}.Finite :=
  (finite_volume_eq n).subset fun _ h ↦ h.1

/-- Finite-type instance on `{π : PlanePartition // π.volume = n ∧ π.trace = t}`. -/
instance instFiniteVolumeTraceSubtype (n t : ℕ) :
    Finite {π : PlanePartition // π.volume = n ∧ π.trace = t} :=
  finite_volume_and_trace_eq n t

/-! ### Horizontal level slicing and antitone chains of Young diagrams -/

/-- The $k$-th **horizontal level slice** $\mu^{(k)}(\pi) = \{(i, j) \in \mathbb{N}^2 \mid
k < \pi(i, j)\}$ of a plane partition $\pi$ as a $2$-dimensional Young diagram. -/
noncomputable def heightSlice (π : PlanePartition) (k : ℕ) : YoungDiagram where
  cells := π.support.filter (fun p ↦ k < π p.1 p.2)
  isLowerSet p₁ p₂ hp hp₁ := by
    simp only [Finset.mem_coe, Finset.mem_filter, mem_support] at hp₁ ⊢
    have hlt : k < π p₂.1 p₂.2 := hp₁.2.trans_le (π.antitone hp.1 hp.2)
    exact ⟨(Nat.zero_lt_of_lt hlt).ne', hlt⟩

/-- Explicit cell finset formula for `PlanePartition.heightSlice`. -/
theorem heightSlice_def (π : PlanePartition) (k : ℕ) :
    (π.heightSlice k).cells = π.support.filter (fun p ↦ k < π p.1 p.2) := by rfl

/-- A lattice cell `x = (i, j)` belongs to `π.heightSlice k` if and only if `k < π i j`. -/
@[simp, grind =] theorem mem_heightSlice {π : PlanePartition} {k : ℕ} {x : ℕ × ℕ} :
    x ∈ π.heightSlice k ↔ k < π x.1 x.2 := by
  rw [← YoungDiagram.mem_cells, heightSlice_def, Finset.mem_filter, mem_support]
  exact ⟨And.right, fun hk ↦ ⟨(Nat.zero_lt_of_lt hk).ne', hk⟩⟩

/-- Every horizontal slice of the empty plane partition `⊥` is `⊥`. -/
@[simp] theorem heightSlice_bot (k : ℕ) : (⊥ : PlanePartition).heightSlice k = ⊥ := by ext; simp

/-- Horizontal level slices decrease weakly with the height index $k$:
$k_1 \le k_2 \implies \mu^{(k_2)}(\pi) \le \mu^{(k_1)}(\pi)$. -/
theorem antitone_heightSlice (π : PlanePartition) : Antitone π.heightSlice :=
  fun _ _ hk _ hx ↦ mem_heightSlice.mpr (lt_of_le_of_lt hk (mem_heightSlice.mp hx))

private lemma heightSlice_eq_bot_of_apply_zero_zero_le {k : ℕ} {π : PlanePartition}
    (hk : π 0 0 ≤ k) : π.heightSlice k = ⊥ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_heightSlice, YoungDiagram.notMem_bot, iff_false, not_lt]
  exact (π.antitone i.zero_le j.zero_le).trans hk

/-- Every horizontal slice `π.heightSlice k` at height $k \ge |\pi|$ is empty. -/
theorem heightSlice_eq_bot_of_volume_le {k : ℕ} {π : PlanePartition} (hk : π.volume ≤ k) :
    π.heightSlice k = ⊥ :=
  heightSlice_eq_bot_of_apply_zero_zero_le
    (((fitsInBox_iff.mp (fitsInBox_of_volume_le le_rfl)).1 0 0).trans hk)

/-- Only finitely many horizontal slices of a plane partition are nonempty. -/
theorem finite_heightSlice_support (π : PlanePartition) :
    {k : ℕ | π.heightSlice k ≠ ⊥}.Finite :=
  (Finset.range π.volume).finite_toSet.subset fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hge; exact hk (π.heightSlice_eq_bot_of_volume_le hge)

/-- Predicate characterizing finitely supported antitone $\mathbb{N}$-indexed chains of Young
diagrams $\mu^{(0)} \ge \mu^{(1)} \ge \cdots$. -/
@[expose] def IsAntitoneDiagramChain (μ : ℕ → YoungDiagram) : Prop :=
  Antitone μ ∧ {k : ℕ | μ k ≠ ⊥}.Finite

/-- Definitional unfolding of `PlanePartition.IsAntitoneDiagramChain`. -/
theorem isAntitoneDiagramChain_def (μ : ℕ → YoungDiagram) :
    IsAntitoneDiagramChain μ = (Antitone μ ∧ {k : ℕ | μ k ≠ ⊥}.Finite) := by rfl

/-- Characterization of `PlanePartition.IsAntitoneDiagramChain` by antitonicity and finite
support. -/
@[simp, grind =] theorem isAntitoneDiagramChain_iff {μ : ℕ → YoungDiagram} :
    IsAntitoneDiagramChain μ ↔ Antitone μ ∧ {k : ℕ | μ k ≠ ⊥}.Finite := Iff.rfl

/-- The horizontal slice sequence of any plane partition is a finitely supported antitone diagram
chain. -/
theorem isAntitoneDiagramChain_heightSlice (π : PlanePartition) :
    IsAntitoneDiagramChain π.heightSlice :=
  ⟨π.antitone_heightSlice, π.finite_heightSlice_support⟩

/-- There exists a finitely supported antitone diagram chain with nonempty `0`-th slice. -/
theorem exists_nontrivial_isAntitoneDiagramChain :
    ∃ μ : ℕ → YoungDiagram, μ 0 ≠ ⊥ ∧ IsAntitoneDiagramChain μ :=
  ⟨unitPart.heightSlice, fun hbot ↦ by
      have h00 : (0, 0) ∈ unitPart.heightSlice 0 :=
        mem_heightSlice.mpr (by rw [unitPart_zero_zero_and_support.1]; exact Nat.zero_lt_one)
      rw [hbot] at h00; exact YoungDiagram.notMem_bot _ h00,
    unitPart.isAntitoneDiagramChain_heightSlice⟩

/-- There exists a sequence of Young diagrams with nonempty `0`-th slice that fails to be a
finitely supported antitone diagram chain (for instance, a constant nonempty sequence). -/
theorem exists_nontrivial_not_isAntitoneDiagramChain :
    ∃ μ : ℕ → YoungDiagram, μ 0 ≠ ⊥ ∧ ¬ IsAntitoneDiagramChain μ := by
  have hne : unitPart.heightSlice 0 ≠ ⊥ := fun hbot ↦ by
    have h00 : (0, 0) ∈ unitPart.heightSlice 0 :=
      mem_heightSlice.mpr (by rw [unitPart_zero_zero_and_support.1]; exact Nat.zero_lt_one)
    rw [hbot] at h00; exact YoungDiagram.notMem_bot _ h00
  refine ⟨fun _ ↦ unitPart.heightSlice 0, hne, fun hchain ↦ ?_⟩
  have huniv : {k : ℕ | unitPart.heightSlice 0 ≠ ⊥} = Set.univ := by ext k; simp [hne]
  exact Set.infinite_univ (huniv ▸ hchain.2)

private noncomputable def heightChainEntry (μ : ℕ → YoungDiagram)
    (hfin : {k : ℕ | μ k ≠ ⊥}.Finite) (i j : ℕ) : ℕ :=
  #{k ∈ hfin.toFinset | (i, j) ∈ μ k}

private lemma lt_heightChainEntry_iff {μ : ℕ → YoungDiagram} (hμ : IsAntitoneDiagramChain μ)
    {i j k : ℕ} :
    k < heightChainEntry μ hμ.2 i j ↔ (i, j) ∈ μ k := by
  refine ⟨fun hlt ↦ ?_, fun hmem ↦ ?_⟩
  · by_contra hnot
    have hsub : {m ∈ hμ.2.toFinset | (i, j) ∈ μ m} ⊆ Finset.range k := fun m hm ↦ by
      rw [Finset.mem_range]; by_contra! hkm
      exact hnot (hμ.1 hkm (Finset.mem_filter.mp hm).2)
    exact not_le_of_gt hlt ((Finset.card_le_card hsub).trans_eq (Finset.card_range k))
  · have hsub : Finset.range (k + 1) ⊆ {m ∈ hμ.2.toFinset | (i, j) ∈ μ m} := fun m hm ↦ by
      have hmk : (i, j) ∈ μ m := hμ.1 (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) hmem
      refine Finset.mem_filter.mpr ⟨hμ.2.mem_toFinset.mpr fun hbot ↦ ?_, hmk⟩
      rw [hbot] at hmk; exact YoungDiagram.notMem_bot _ hmk
    exact Nat.lt_of_succ_le ((Finset.card_range (k + 1)).symm.trans_le (Finset.card_le_card hsub))

private noncomputable def ofHeightChain (μ : ℕ → YoungDiagram)
    (hμ : IsAntitoneDiagramChain μ) : PlanePartition where
  entry := heightChainEntry μ hμ.2
  antitone i₁ i₂ j₁ j₂ hi hj := Finset.card_le_card fun m hm ↦ by
    rcases Finset.mem_filter.mp hm with ⟨hmS, hmem⟩
    exact Finset.mem_filter.mpr ⟨hmS, (μ m).up_left_mem hi hj hmem⟩
  finite_support := (μ 0).cells.finite_toSet.subset fun ⟨i, j⟩ hij ↦ by
    rw [Finset.mem_coe, YoungDiagram.mem_cells]
    exact (lt_heightChainEntry_iff hμ).mp (Nat.pos_of_ne_zero hij)

/-- **Horizontal level slicing order isomorphism**: plane partitions ordered pointwise correspond
order-isomorphically to finitely supported antitone $\mathbb{N}$-chains of $2$-dimensional Young
diagrams. -/
noncomputable def heightSliceEquiv :
    PlanePartition ≃o {μ : ℕ → YoungDiagram // IsAntitoneDiagramChain μ} where
  toFun π := ⟨π.heightSlice, π.isAntitoneDiagramChain_heightSlice⟩
  invFun μ := ofHeightChain μ.val μ.property
  left_inv π := ext_iff_apply.mpr fun i j ↦ by
    have hiff (k : ℕ) :
        k < ofHeightChain π.heightSlice π.isAntitoneDiagramChain_heightSlice i j ↔ k < π i j :=
      (lt_heightChainEntry_iff π.isAntitoneDiagramChain_heightSlice).trans mem_heightSlice
    exact le_antisymm (Nat.le_of_not_lt fun hlt ↦ lt_irrefl _ ((hiff _).mp hlt))
      (Nat.le_of_not_lt fun hlt ↦ lt_irrefl _ ((hiff _).mpr hlt))
  right_inv μ := Subtype.ext (funext fun k ↦ by
    ext ⟨i, j⟩; exact mem_heightSlice.trans (lt_heightChainEntry_iff μ.property))
  map_rel_iff' {π₁ π₂} :=
    ⟨fun h ↦ le_def.mpr fun i j ↦ by
      by_contra! hlt
      have hm : (i, j) ∈ π₂.heightSlice (π₂ i j) := h (π₂ i j) (mem_heightSlice.mpr hlt)
      exact lt_irrefl _ (mem_heightSlice.mp hm),
     fun h k _ hx ↦ mem_heightSlice.mpr ((mem_heightSlice.mp hx).trans_le (le_def.mp h _ _))⟩

/-- Forward evaluation of `PlanePartition.heightSliceEquiv` at height `k`. -/
@[simp, grind =] theorem heightSliceEquiv_apply (π : PlanePartition) (k : ℕ) :
    (heightSliceEquiv π).val k = π.heightSlice k := by rfl

/-- Inverse evaluation of `PlanePartition.heightSliceEquiv` at `(i, j)`. -/
@[simp, grind =] theorem heightSliceEquiv_symm_apply
    (μ : {μ : ℕ → YoungDiagram // IsAntitoneDiagramChain μ}) (i j : ℕ) :
    heightSliceEquiv.symm μ i j =
      #{k ∈ (isAntitoneDiagramChain_iff.mp μ.property).2.toFinset | (i, j) ∈ μ.val k} := by rfl

/-- Taking the `k`-th horizontal slice of `heightSliceEquiv.symm μ` recovers `μ.1 k`. -/
@[simp] theorem heightSlice_heightSliceEquiv_symm
    (μ : {μ : ℕ → YoungDiagram // IsAntitoneDiagramChain μ}) (k : ℕ) :
    (heightSliceEquiv.symm μ).heightSlice k = μ.val k := by
  simpa only [heightSliceEquiv_apply] using
    congrFun (congrArg Subtype.val (heightSliceEquiv.apply_symm_apply μ)) k

private lemma volume_eq_sum_range_card_heightSlice_of_apply_zero_zero_le {N : ℕ}
    {π : PlanePartition} (hN : π 0 0 ≤ N) :
    π.volume = ∑ k ∈ Finset.range N, (π.heightSlice k).card := by
  have hcard (k : ℕ) :
      (π.heightSlice k).card = ∑ p ∈ π.support, if k < π p.1 p.2 then 1 else 0 := by
    change #(π.support.filter fun p ↦ k < π p.1 p.2) = _; rw [Finset.card_filter]
  simp_rw [hcard]; rw [Finset.sum_comm, volume_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.card_filter]
  have hle : π p.1 p.2 ≤ N := (π.antitone p.1.zero_le p.2.zero_le).trans hN
  have hflt : (Finset.range N).filter (fun k ↦ k < π p.1 p.2) = Finset.range (π p.1 p.2) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hflt, Finset.card_range]

/-- **Horizontal slice volume decomposition (bounded form)**: for every $N \ge |\pi|$,
$|\pi| = \sum_{k < N} |\mu^{(k)}(\pi)|$. -/
theorem volume_eq_sum_range_card_heightSlice {N : ℕ} {π : PlanePartition} (hN : π.volume ≤ N) :
    π.volume = ∑ k ∈ Finset.range N, (π.heightSlice k).card :=
  volume_eq_sum_range_card_heightSlice_of_apply_zero_zero_le
    (((fitsInBox_iff.mp (fitsInBox_of_volume_le le_rfl)).1 0 0).trans hN)

/-- **Horizontal slice volume decomposition (`finsum` form)**:
$|\pi| = \sum_{k : \mathbb{N}} |\mu^{(k)}(\pi)|$. -/
theorem volume_eq_finsum_card_heightSlice (π : PlanePartition) :
    π.volume = ∑ᶠ k : ℕ, (π.heightSlice k).card := by
  rw [volume_eq_sum_range_card_heightSlice le_rfl,
    finsum_eq_sum_of_support_subset _ (s := Finset.range π.volume)]
  intro k hk; rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hge
  exact Function.mem_support.mp hk (by rw [π.heightSlice_eq_bot_of_volume_le hge]; rfl)

private lemma trace_eq_sum_range_durfee_heightSlice_of_apply_zero_zero_le {N : ℕ}
    {π : PlanePartition} (hN : π 0 0 ≤ N) :
    π.trace = ∑ k ∈ Finset.range N, (π.heightSlice k).durfee := by
  have hbox := fitsInBox_of_volume_le (le_rfl : π.volume ≤ π.volume)
  have hzero (r : ℕ) (hr : π.volume ≤ r) : π r r = 0 :=
    (fitsInBox_iff.mp hbox).2 r r (Or.inl hr)
  have hdurf (k : ℕ) :
      (π.heightSlice k).durfee = ∑ r ∈ Finset.range π.volume, if k < π r r then 1 else 0 := by
    rw [← Finset.card_filter, ← Finset.card_range (π.heightSlice k).durfee]; congr 1
    ext r; simp only [Finset.mem_range, YoungDiagram.lt_durfee_iff, mem_heightSlice,
      Finset.mem_filter]
    exact ⟨fun hk ↦ ⟨by by_contra! hge; rw [hzero r hge] at hk; exact Nat.not_lt_zero k hk, hk⟩,
      And.right⟩
  simp_rw [hdurf]; rw [Finset.sum_comm, trace_eq_sum_range_of_forall_eq_zero hzero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.card_filter]
  have hle : π r r ≤ N := (π.antitone r.zero_le r.zero_le).trans hN
  have hflt : (Finset.range N).filter (fun k ↦ k < π r r) = Finset.range (π r r) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hflt, Finset.card_range]

/-- **Stanley's Durfee-trace identity (bounded form)**: for every $N \ge |\pi|$, the main-diagonal
trace $\mathrm{tr}(\pi)$ equals $\sum_{k < N} \mathrm{durfee}(\mu^{(k)}(\pi))$. -/
theorem trace_eq_sum_range_durfee_heightSlice {N : ℕ} {π : PlanePartition} (hN : π.volume ≤ N) :
    π.trace = ∑ k ∈ Finset.range N, (π.heightSlice k).durfee :=
  trace_eq_sum_range_durfee_heightSlice_of_apply_zero_zero_le
    (((fitsInBox_iff.mp (fitsInBox_of_volume_le le_rfl)).1 0 0).trans hN)

/-- **Stanley's Durfee-trace identity (`finsum` form)**: the main-diagonal trace of a plane
partition equals the sum of the Durfee square side lengths of its horizontal slices,
$\mathrm{tr}(\pi) = \sum_{k : \mathbb{N}} \mathrm{durfee}(\mu^{(k)}(\pi))$. -/
theorem trace_eq_finsum_durfee_heightSlice (π : PlanePartition) :
    π.trace = ∑ᶠ k : ℕ, (π.heightSlice k).durfee := by
  rw [trace_eq_sum_range_durfee_heightSlice le_rfl,
    finsum_eq_sum_of_support_subset _ (s := Finset.range π.volume)]
  intro k hk; rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hge
  exact Function.mem_support.mp hk
    (by rw [π.heightSlice_eq_bot_of_volume_le hge, YoungDiagram.durfee_bot])

end PlanePartition

/-! ### Frobenius containment characterization and bundled `Fin`-indexed coordinates -/

namespace YoungDiagram

private lemma rowLen_eq_frobeniusArm_add_of_lt_durfee {μ : YoungDiagram} {r : ℕ}
    (hr : r < μ.durfee) : μ.rowLen r = μ.frobeniusArm r + r + 1 := by
  have hlt : r < μ.rowLen r := mem_iff_lt_rowLen.mp (lt_durfee_iff.mp hr)
  rw [frobeniusArm_eq_rowLen_sub]; omega

private lemma colLen_eq_frobeniusLeg_add_of_lt_durfee {μ : YoungDiagram} {r : ℕ}
    (hr : r < μ.durfee) : μ.colLen r = μ.frobeniusLeg r + r + 1 := by
  have hlt : r < μ.colLen r := mem_iff_lt_colLen.mp (lt_durfee_iff.mp hr)
  rw [frobeniusLeg_eq_colLen_sub]; omega

/-- **Frobenius coordinate characterization of Young diagram inclusion**: $\mu \le \nu$ holds if and
only if $\mathrm{durfee}(\mu) \le \mathrm{durfee}(\nu)$ and for every $r < \mathrm{durfee}(\mu)$
both $a_r(\mu) \le a_r(\nu)$ and $b_r(\mu) \le b_r(\nu)$ hold. -/
theorem le_iff_durfee_and_frobenius {μ ν : YoungDiagram} :
    μ ≤ ν ↔ μ.durfee ≤ ν.durfee ∧
      ∀ r < μ.durfee, μ.frobeniusArm r ≤ ν.frobeniusArm r ∧
        μ.frobeniusLeg r ≤ ν.frobeniusLeg r := by
  refine ⟨fun h ↦ ⟨durfee_mono h, fun r _ ↦ ?_⟩, fun ⟨hd, hfrob⟩ ⟨i, j⟩ hc ↦ ?_⟩
  · have hrow : μ.rowLen r ≤ ν.rowLen r := by
      by_contra! hlt; exact lt_irrefl _ (mem_iff_lt_rowLen.mp (h (mem_iff_lt_rowLen.mpr hlt)))
    have hcol : μ.colLen r ≤ ν.colLen r := by
      by_contra! hlt; exact lt_irrefl _ (mem_iff_lt_colLen.mp (h (mem_iff_lt_colLen.mpr hlt)))
    rw [frobeniusArm_eq_rowLen_sub, frobeniusArm_eq_rowLen_sub,
      frobeniusLeg_eq_colLen_sub, frobeniusLeg_eq_colLen_sub]; omega
  · rcases le_or_gt i j with hij | hij
    · have hi : i < μ.durfee := lt_durfee_iff.mpr (μ.up_left_mem le_rfl hij hc)
      have hj : j < μ.rowLen i := mem_iff_lt_rowLen.mp hc
      rw [rowLen_eq_frobeniusArm_add_of_lt_durfee hi] at hj
      have ha := (hfrob i hi).1
      exact mem_iff_lt_rowLen.mpr
        (by rw [rowLen_eq_frobeniusArm_add_of_lt_durfee (hi.trans_le hd)]; omega)
    · have hj : j < μ.durfee := lt_durfee_iff.mpr (μ.up_left_mem hij.le le_rfl hc)
      have hi : i < μ.colLen j := mem_iff_lt_colLen.mp hc
      rw [colLen_eq_frobeniusLeg_add_of_lt_durfee hj] at hi
      have hb := (hfrob j hj).2
      exact mem_iff_lt_colLen.mpr
        (by rw [colLen_eq_frobeniusLeg_add_of_lt_durfee (hj.trans_le hd)]; omega)

/-- Bundled **Frobenius coordinates** $(d; a_0, \dots, a_{d - 1} \mid b_0, \dots, b_{d - 1})$ of a
Young diagram, consisting of the Durfee square side length `d` and strictly decreasing sequences
`arm, leg : Fin d → ℕ`. -/
@[ext]
structure FrobeniusCoord where
  /-- Side length $d$ of the Durfee square. -/
  d : ℕ
  /-- Strictly decreasing tuple of Frobenius arm lengths $a_0 > \cdots > a_{d - 1} \ge 0$. -/
  arm : Fin d → ℕ
  /-- Strictly decreasing tuple of Frobenius leg lengths $b_0 > \cdots > b_{d - 1} \ge 0$. -/
  leg : Fin d → ℕ
  /-- Strict decrease of the Frobenius arm sequence `arm`. -/
  strictAnti_arm : StrictAnti arm
  /-- Strict decrease of the Frobenius leg sequence `leg`. -/
  strictAnti_leg : StrictAnti leg

private lemma strictAnti_eq_of_image_univ_eq {d : ℕ} {f g : Fin d → ℕ}
    (hf : StrictAnti f) (hg : StrictAnti g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  let S := Finset.univ.image g
  have hS : S.card = d := by
    rw [Finset.card_image_of_injective _ hg.injective, Finset.card_fin]
  have hf_rev : (fun k : Fin d ↦ f (Fin.rev k)) = ⇑(S.orderEmbOfFin hS) :=
    Finset.orderEmbOfFin_unique hS
      (fun k ↦ by
        change f k.rev ∈ Finset.univ.image g
        rw [← him]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun _ _ hlt ↦ hf (Fin.rev_lt_rev.mpr hlt))
  have hg_rev : (fun k : Fin d ↦ g (Fin.rev k)) = ⇑(S.orderEmbOfFin hS) :=
    Finset.orderEmbOfFin_unique hS
      (fun k ↦ Finset.mem_image_of_mem g (Finset.mem_univ _))
      (fun _ _ hlt ↦ hg (Fin.rev_lt_rev.mpr hlt))
  funext r
  simpa only [Fin.rev_rev] using congrFun (hf_rev.trans hg_rev.symm) (Fin.rev r)

private lemma frobeniusCoord_eq {c₁ c₂ : FrobeniusCoord} (hd : c₁.d = c₂.d)
    (harm : ∀ r : Fin c₁.d, c₁.arm r = c₂.arm (r.cast hd))
    (hleg : ∀ r : Fin c₁.d, c₁.leg r = c₂.leg (r.cast hd)) : c₁ = c₂ := by
  rcases c₁ with ⟨d₁, arm₁, leg₁, ha₁, hl₁⟩
  rcases c₂ with ⟨d₂, arm₂, leg₂, ha₂, hl₂⟩
  dsimp only at hd harm hleg; subst hd
  congr
  · exact funext harm
  · exact funext hleg

private lemma card_image_arm_eq_card_image_leg (c : FrobeniusCoord) :
    (Finset.univ.image c.arm).card = (Finset.univ.image c.leg).card := by
  rw [Finset.card_image_of_injective _ c.strictAnti_arm.injective,
    Finset.card_image_of_injective _ c.strictAnti_leg.injective]

private lemma durfee_ofFrobeniusSets_coord (c : FrobeniusCoord) :
    (ofFrobeniusSets (Finset.univ.image c.arm) (Finset.univ.image c.leg)
      (card_image_arm_eq_card_image_leg c)).durfee = c.d := by
  rw [durfee_ofFrobeniusSets, Finset.card_image_of_injective _ c.strictAnti_arm.injective,
    Finset.card_fin]

private lemma frobeniusArm_ofFrobeniusSets_coord (c : FrobeniusCoord) (r : Fin c.d) :
    (ofFrobeniusSets (Finset.univ.image c.arm) (Finset.univ.image c.leg)
      (card_image_arm_eq_card_image_leg c)).frobeniusArm r = c.arm r := by
  set ν := ofFrobeniusSets (Finset.univ.image c.arm) (Finset.univ.image c.leg)
    (card_image_arm_eq_card_image_leg c)
  have hd : ν.durfee = c.d := durfee_ofFrobeniusSets_coord c
  let f : Fin c.d → ℕ := fun k ↦ ν.frobeniusArm k.val
  have hf : StrictAnti f := fun k₁ k₂ hk ↦
    ν.strictAntiOn_frobeniusArm (hd.symm ▸ k₁.isLt) (hd.symm ▸ k₂.isLt) hk
  have him : Finset.univ.image f = Finset.univ.image c.arm := by
    calc Finset.univ.image f = ν.frobeniusTop := by ext a; simp [f, ← hd, Fin.exists_iff]
      _ = Finset.univ.image c.arm := frobeniusTop_ofFrobeniusSets _ _ _
  exact congrFun (strictAnti_eq_of_image_univ_eq hf c.strictAnti_arm him) r

private lemma frobeniusLeg_ofFrobeniusSets_coord (c : FrobeniusCoord) (r : Fin c.d) :
    (ofFrobeniusSets (Finset.univ.image c.arm) (Finset.univ.image c.leg)
      (card_image_arm_eq_card_image_leg c)).frobeniusLeg r = c.leg r := by
  set ν := ofFrobeniusSets (Finset.univ.image c.arm) (Finset.univ.image c.leg)
    (card_image_arm_eq_card_image_leg c)
  have hd : ν.durfee = c.d := durfee_ofFrobeniusSets_coord c
  let g : Fin c.d → ℕ := fun k ↦ ν.frobeniusLeg k.val
  have hg : StrictAnti g := fun k₁ k₂ hk ↦
    ν.strictAntiOn_frobeniusLeg (hd.symm ▸ k₁.isLt) (hd.symm ▸ k₂.isLt) hk
  have him : Finset.univ.image g = Finset.univ.image c.leg := by
    calc Finset.univ.image g = ν.frobeniusBot := by ext b; simp [g, ← hd, Fin.exists_iff]
      _ = Finset.univ.image c.leg := frobeniusBot_ofFrobeniusSets _ _ _
  exact congrFun (strictAnti_eq_of_image_univ_eq hg c.strictAnti_leg him) r

/-- **Bijective Frobenius coordinate equivalence** between `YoungDiagram` and
`YoungDiagram.FrobeniusCoord`. -/
@[expose] def frobeniusEquiv : YoungDiagram ≃ FrobeniusCoord where
  toFun μ :=
    { d := μ.durfee
      arm := fun r ↦ μ.frobeniusArm r.val
      leg := fun r ↦ μ.frobeniusLeg r.val
      strictAnti_arm := fun r₁ r₂ h ↦ μ.strictAntiOn_frobeniusArm r₁.isLt r₂.isLt h
      strictAnti_leg := fun r₁ r₂ h ↦ μ.strictAntiOn_frobeniusLeg r₁.isLt r₂.isLt h }
  invFun c :=
    ofFrobeniusSets (Finset.univ.image c.arm) (Finset.univ.image c.leg)
      (by rw [Finset.card_image_of_injective _ c.strictAnti_arm.injective,
            Finset.card_image_of_injective _ c.strictAnti_leg.injective])
  left_inv μ := by
    have him_top : (Finset.univ.image fun r : Fin μ.durfee ↦ μ.frobeniusArm r.val) =
        μ.frobeniusTop := by ext a; simp [Fin.exists_iff]
    have him_bot : (Finset.univ.image fun r : Fin μ.durfee ↦ μ.frobeniusLeg r.val) =
        μ.frobeniusBot := by ext b; simp [Fin.exists_iff]
    dsimp only; simp_rw [him_top, him_bot]; exact ofFrobeniusSets_frobenius μ
  right_inv c := by
    exact frobeniusCoord_eq (durfee_ofFrobeniusSets_coord c)
      (fun r ↦ frobeniusArm_ofFrobeniusSets_coord c (r.cast (durfee_ofFrobeniusSets_coord c)))
      (fun r ↦ frobeniusLeg_ofFrobeniusSets_coord c (r.cast (durfee_ofFrobeniusSets_coord c)))

/-- The Durfee field of `frobeniusEquiv μ` equals `μ.durfee`. -/
@[simp] theorem frobeniusEquiv_d (μ : YoungDiagram) : (frobeniusEquiv μ).d = μ.durfee := by rfl

/-- Evaluating `(frobeniusEquiv μ).arm` at `r` returns `μ.frobeniusArm r`. -/
@[simp] theorem frobeniusEquiv_arm (μ : YoungDiagram) (r : Fin μ.durfee) :
    (frobeniusEquiv μ).arm r = μ.frobeniusArm r := by rfl

/-- Evaluating `(frobeniusEquiv μ).leg` at `r` returns `μ.frobeniusLeg r`. -/
@[simp] theorem frobeniusEquiv_leg (μ : YoungDiagram) (r : Fin μ.durfee) :
    (frobeniusEquiv μ).leg r = μ.frobeniusLeg r := by rfl

/-- The Durfee square side length of `frobeniusEquiv.symm c` equals `c.d`. -/
@[simp] theorem durfee_frobeniusEquiv_symm (c : FrobeniusCoord) :
    (frobeniusEquiv.symm c).durfee = c.d :=
  durfee_ofFrobeniusSets_coord c

/-- For `r : Fin c.d`, the `r`-th Frobenius arm of `frobeniusEquiv.symm c` equals `c.arm r`. -/
@[simp] theorem frobeniusArm_frobeniusEquiv_symm (c : FrobeniusCoord) (r : Fin c.d) :
    (frobeniusEquiv.symm c).frobeniusArm r = c.arm r :=
  frobeniusArm_ofFrobeniusSets_coord c r

/-- For `r : Fin c.d`, the `r`-th Frobenius leg of `frobeniusEquiv.symm c` equals `c.leg r`. -/
@[simp] theorem frobeniusLeg_frobeniusEquiv_symm (c : FrobeniusCoord) (r : Fin c.d) :
    (frobeniusEquiv.symm c).frobeniusLeg r = c.leg r :=
  frobeniusLeg_ofFrobeniusSets_coord c r

/-- Cell count formula for a Young diagram reconstructed from `c : FrobeniusCoord`:
$|\mu(c)| = d + \sum_{r : \mathrm{Fin}\, d} (a_r + b_r)$. -/
theorem card_frobeniusEquiv_symm (c : FrobeniusCoord) :
    (frobeniusEquiv.symm c).card = c.d + ∑ r : Fin c.d, (c.arm r + c.leg r) := by
  rw [card_eq_durfee_add_sum_frobenius, durfee_frobeniusEquiv_symm, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [frobeniusArm_frobeniusEquiv_symm, frobeniusLeg_frobeniusEquiv_symm]

end YoungDiagram

/-! ### Small-volume and fixed-trace plane partition benchmarks -/

namespace PlanePartition

private lemma mul_succ_natCard_volume (n : ℕ) :
    (n + 1) * Nat.card {π : PlanePartition // π.volume = n + 1} =
      ∑ k ∈ Finset.range (n + 1),
        (∑ d ∈ (k + 1).divisors, d ^ 2) * Nat.card {π : PlanePartition // π.volume = n - k} := by
  let M : PowerSeries ℚ := PowerSeries.macMahonSeries ℚ
  have hM0 : PowerSeries.constantCoeff M = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      show M = generatingSeries ℚ from (generatingSeries_eq_macMahonSeries ℚ).symm,
      coeff_generatingSeries, natCard_volume_zero, Nat.cast_one]
  have hlog := congrArg (PowerSeries.coeff n) (PowerSeries.logDeriv_mul M hM0)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hlog
  have hcoeff (m : ℕ) :
      PowerSeries.coeff m M = (Nat.card {π : PlanePartition // π.volume = m} : ℚ) := by
    rw [show M = generatingSeries ℚ from (generatingSeries_eq_macMahonSeries ℚ).symm,
      coeff_generatingSeries]
  have hld (k : ℕ) :
      PowerSeries.coeff k (PowerSeries.logDeriv M) = ((∑ d ∈ (k + 1).divisors, d ^ 2 : ℕ) : ℚ) := by
    have hk0 : (k : ℚ) + 1 ≠ 0 := by positivity
    rw [PowerSeries.coeff_logDeriv, PowerSeries.coeff_logOf_macMahonSeries (Nat.succ_ne_zero k),
      map_div₀, map_natCast, map_natCast, Nat.cast_succ]
    exact div_mul_cancel₀ _ hk0
  simp_rw [hld, hcoeff] at hlog
  refine Nat.cast_injective (R := ℚ) ?_
  rw [Nat.cast_mul, Nat.cast_succ, Nat.cast_sum]; simp only [Nat.cast_mul]
  change ((n : ℚ) + 1) * (Nat.card {π : PlanePartition // π.volume = n + 1} : ℚ) =
    ∑ k ∈ Finset.range n.succ,
      ((∑ d ∈ (k + 1).divisors, d ^ 2 : ℕ) : ℚ) *
        (Nat.card {π : PlanePartition // π.volume = n - k} : ℚ)
  linarith

/-- There are $13$ plane partitions of volume $4$. -/
@[simp] theorem natCard_volume_four : Nat.card {π : PlanePartition // π.volume = 4} = 13 := by
  have h := mul_succ_natCard_volume 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.reduceSub,
    Nat.reduceAdd, natCard_volume_zero, natCard_volume_one, natCard_volume_two,
    natCard_volume_three] at h
  have hd1 : (∑ d ∈ (1 : ℕ).divisors, d ^ 2) = 1 := by decide
  have hd2 : (∑ d ∈ (2 : ℕ).divisors, d ^ 2) = 5 := by decide
  have hd3 : (∑ d ∈ (3 : ℕ).divisors, d ^ 2) = 10 := by decide
  have hd4 : (∑ d ∈ (4 : ℕ).divisors, d ^ 2) = 21 := by decide
  rw [hd1, hd2, hd3, hd4] at h; omega

/-- There are $24$ plane partitions of volume $5$. -/
@[simp] theorem natCard_volume_five : Nat.card {π : PlanePartition // π.volume = 5} = 24 := by
  have h := mul_succ_natCard_volume 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.reduceSub,
    Nat.reduceAdd, natCard_volume_zero, natCard_volume_one, natCard_volume_two,
    natCard_volume_three, natCard_volume_four] at h
  have hd1 : (∑ d ∈ (1 : ℕ).divisors, d ^ 2) = 1 := by decide
  have hd2 : (∑ d ∈ (2 : ℕ).divisors, d ^ 2) = 5 := by decide
  have hd3 : (∑ d ∈ (3 : ℕ).divisors, d ^ 2) = 10 := by decide
  have hd4 : (∑ d ∈ (4 : ℕ).divisors, d ^ 2) = 21 := by decide
  have hd5 : (∑ d ∈ (5 : ℕ).divisors, d ^ 2) = 26 := by decide
  rw [hd1, hd2, hd3, hd4, hd5] at h; omega

private def twoSliceChain (μ₀ μ₁ : YoungDiagram) : ℕ → YoungDiagram
  | 0 => μ₀
  | 1 => μ₁
  | _ + 2 => ⊥

private lemma isAntitoneDiagramChain_twoSliceChain {μ₀ μ₁ : YoungDiagram} (hle : μ₁ ≤ μ₀) :
    IsAntitoneDiagramChain (twoSliceChain μ₀ μ₁) := by
  refine ⟨fun i j hij ↦ ?_, ({0, 1} : Finset ℕ).finite_toSet.subset fun k hk ↦ ?_⟩
  · match i, j with
    | 0, 0 | 1, 1 | _ + 2, _ + 2 => exact le_rfl
    | 0, 1 => exact hle
    | 0, _ + 2 | 1, _ + 2 => exact bot_le
    | 1, 0 | _ + 2, 0 | _ + 2, 1 => omega
  · rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    match k with | 0 => exact Or.inl rfl | 1 => exact Or.inr rfl | _ + 2 => exact absurd rfl hk

private noncomputable def volumeFourTraceTwoSliceEquiv :
    {π : PlanePartition // π.volume = 4 ∧ π.trace = 2} ≃
      {p : YoungDiagram × YoungDiagram //
        p.2 ≤ p.1 ∧ p.1.card + p.2.card = 4 ∧ p.1.durfee + p.2.durfee = 2} where
  toFun π :=
    have h00 : π.val 0 0 ≤ 2 := (apply_zero_zero_le_trace π.val).trans_eq π.property.2
    have hvol : π.val.volume = (π.val.heightSlice 0).card + (π.val.heightSlice 1).card := by
      simpa [Finset.sum_range_succ] using
        volume_eq_sum_range_card_heightSlice_of_apply_zero_zero_le h00
    have htr : π.val.trace = (π.val.heightSlice 0).durfee + (π.val.heightSlice 1).durfee := by
      simpa [Finset.sum_range_succ] using
        trace_eq_sum_range_durfee_heightSlice_of_apply_zero_zero_le h00
    ⟨(π.val.heightSlice 0, π.val.heightSlice 1), π.val.antitone_heightSlice (Nat.zero_le 1),
      by dsimp only; omega, by dsimp only; omega⟩
  invFun p :=
    let μ : {μ : ℕ → YoungDiagram // IsAntitoneDiagramChain μ} :=
      ⟨twoSliceChain p.val.1 p.val.2, isAntitoneDiagramChain_twoSliceChain p.property.1⟩
    have h00 : heightSliceEquiv.symm μ 0 0 ≤ 2 := by
      by_contra! hlt
      have hm : (0, 0) ∈ (heightSliceEquiv.symm μ).heightSlice 2 := mem_heightSlice.mpr hlt
      rw [heightSlice_heightSliceEquiv_symm] at hm; exact YoungDiagram.notMem_bot _ hm
    have hvol : (heightSliceEquiv.symm μ).volume = p.val.1.card + p.val.2.card := by
      have hv := volume_eq_sum_range_card_heightSlice_of_apply_zero_zero_le h00
      rwa [Finset.sum_range_succ, Finset.sum_range_one,
        heightSlice_heightSliceEquiv_symm, heightSlice_heightSliceEquiv_symm] at hv
    have htr : (heightSliceEquiv.symm μ).trace = p.val.1.durfee + p.val.2.durfee := by
      have ht := trace_eq_sum_range_durfee_heightSlice_of_apply_zero_zero_le h00
      rwa [Finset.sum_range_succ, Finset.sum_range_one,
        heightSlice_heightSliceEquiv_symm, heightSlice_heightSliceEquiv_symm] at ht
    ⟨heightSliceEquiv.symm μ, hvol.trans p.property.2.1, htr.trans p.property.2.2⟩
  left_inv π := by
    refine Subtype.ext (heightSliceEquiv.injective (Subtype.ext (funext fun k ↦ ?_)))
    rw [heightSliceEquiv.apply_symm_apply, heightSliceEquiv_apply]
    match k with
    | 0 | 1 => rfl
    | _ + 2 =>
      exact (heightSlice_eq_bot_of_apply_zero_zero_le
        (((apply_zero_zero_le_trace π.val).trans_eq π.property.2).trans (by omega))).symm
  right_inv p := Subtype.ext (Prod.ext
    (heightSlice_heightSliceEquiv_symm _ 0) (heightSlice_heightSliceEquiv_symm _ 1))

private lemma durfee_boxTop_self (n : ℕ) : (YoungDiagram.BoxDiagram.boxTop n n).val.durfee = n := by
  refine le_antisymm ?_ (YoungDiagram.le_durfee_iff_subset.mpr fun i hi j hj ↦
    YoungDiagram.BoxDiagram.mem_boxTop_iff.mpr ⟨hi, hj⟩)
  by_contra! hlt
  have := YoungDiagram.BoxDiagram.mem_boxTop_iff.mp (YoungDiagram.lt_durfee_iff.mp hlt); omega

private lemma durfee_eq_one_of_card_eq {μ : YoungDiagram} (h0 : μ.card ≠ 0) (h3 : μ.card ≤ 3) :
    μ.durfee = 1 := by
  have hpos : 0 < μ.durfee := Nat.pos_of_ne_zero fun hz ↦ h0 (by
    rw [YoungDiagram.durfee_eq_zero_iff.mp hz]; rfl)
  have hsq : μ.durfee ^ 2 ≤ 3 := μ.durfee_sq_le_card.trans h3
  by_contra hne; have hge : 2 ≤ μ.durfee := by omega
  have : 4 ≤ μ.durfee ^ 2 := by nlinarith
  omega

private def durfeeOneAntidiagEquiv (m : ℕ) :
    ↥(Finset.antidiagonal m) ≃ {μ : YoungDiagram // μ.card = m + 1 ∧ μ.durfee = 1} where
  toFun ab :=
    let c : YoungDiagram.FrobeniusCoord :=
      ⟨1, fun _ ↦ ab.val.1, fun _ ↦ ab.val.2, Subsingleton.strictAnti _, Subsingleton.strictAnti _⟩
    ⟨YoungDiagram.frobeniusEquiv.symm c, by
      have hc := YoungDiagram.card_frobeniusEquiv_symm c; rw [Fin.sum_univ_one] at hc
      change (YoungDiagram.frobeniusEquiv.symm c).card = 1 + (ab.val.1 + ab.val.2) at hc
      have := Finset.mem_antidiagonal.mp ab.property; omega,
          YoungDiagram.durfee_frobeniusEquiv_symm c⟩
  invFun μ := ⟨(μ.val.frobeniusArm 0, μ.val.frobeniusLeg 0), Finset.mem_antidiagonal.mpr (by
    have hc := μ.val.card_eq_durfee_add_sum_frobenius; rw [μ.property.2, Finset.sum_range_one] at hc
    have := μ.property.1; omega)⟩
  left_inv _ := Subtype.ext (Prod.ext (YoungDiagram.frobeniusArm_frobeniusEquiv_symm _ 0)
    (YoungDiagram.frobeniusLeg_frobeniusEquiv_symm _ 0))
  right_inv μ := Subtype.ext (YoungDiagram.frobeniusEquiv.injective (by
    rw [YoungDiagram.frobeniusEquiv.apply_symm_apply]
    exact YoungDiagram.frobeniusCoord_eq μ.property.2.symm
      (fun r ↦ by rw [Fin.eq_zero r]; rfl) (fun r ↦ by rw [Fin.eq_zero r]; rfl)))

private def slicePairSumEquiv :
    Unit ⊕ ↥(Finset.antidiagonal 2) ⊕ ↥(Finset.antidiagonal 1) ≃
      {p : YoungDiagram × YoungDiagram //
        p.2 ≤ p.1 ∧ p.1.card + p.2.card = 4 ∧ p.1.durfee + p.2.durfee = 2} where
  toFun
    | .inl () => ⟨((YoungDiagram.BoxDiagram.boxTop 2 2).val, ⊥), bot_le,
        by simp [YoungDiagram.BoxDiagram.card_boxTop], by simp [durfee_boxTop_self]⟩
    | .inr (.inl ab₂) =>
      let μ₀ := durfeeOneAntidiagEquiv 2 ab₂
      have h00 : (0, 0) ∈ μ₀.val :=
        YoungDiagram.lt_durfee_iff.mp (by rw [μ₀.property.2]; exact Nat.zero_lt_one)
      ⟨(μ₀.val, (YoungDiagram.BoxDiagram.boxTop 1 1).val),
        fun ⟨i, j⟩ hx ↦ by
          obtain ⟨hi, hj⟩ := YoungDiagram.BoxDiagram.mem_boxTop_iff.mp hx
          obtain rfl : i = 0 := by omega
          obtain rfl : j = 0 := by omega
          exact h00,
        by dsimp only; rw [μ₀.property.1, YoungDiagram.BoxDiagram.card_boxTop],
        by dsimp only; rw [μ₀.property.2, durfee_boxTop_self]⟩
    | .inr (.inr ab₁) =>
      let μ₀ := durfeeOneAntidiagEquiv 1 ab₁
      ⟨(μ₀.val, μ₀.val), le_rfl, by dsimp only; rw [μ₀.property.1], by dsimp only; rw
          [μ₀.property.2]⟩
  invFun x :=
    if h0 : x.val.2.card = 0 then .inl ()
    else if h1 : x.val.2.card = 1 then
      have hc₀ : x.val.1.card = 3 := by have := x.property.2.1; omega
      .inr (.inl ((durfeeOneAntidiagEquiv 2).symm
        ⟨x.val.1, hc₀, durfee_eq_one_of_card_eq (by omega) (by omega)⟩))
    else
      have hle_card : x.val.2.card ≤ x.val.1.card := Finset.card_le_card x.property.1
      have hc₀ : x.val.1.card = 2 := by have := x.property.2.1; omega
      .inr (.inr ((durfeeOneAntidiagEquiv 1).symm
        ⟨x.val.1, hc₀, durfee_eq_one_of_card_eq (by omega) (by omega)⟩))
  left_inv
    | .inl () => by have hcbot : (⊥ : YoungDiagram).card = 0 := rfl; simp [hcbot]
    | .inr (.inl _) => by simp [YoungDiagram.BoxDiagram.card_boxTop]
    | .inr (.inr ab₁) => by
      have hc : (durfeeOneAntidiagEquiv 1 ab₁).val.card = 2 :=
          (durfeeOneAntidiagEquiv 1 ab₁).property.1
      dsimp only; split_ifs with h0 h1 <;> first | omega |
        (congr 2; exact (durfeeOneAntidiagEquiv 1).symm_apply_apply ab₁)
  right_inv := fun ⟨⟨μ₀, μ₁⟩, hle, hcard, hdurf⟩ ↦ by
    have hle_card : μ₁.card ≤ μ₀.card := Finset.card_le_card hle
    dsimp only at hle hcard hdurf ⊢
    split_ifs with h0 h1
    · obtain rfl : μ₁ = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp h0)
      rw [YoungDiagram.durfee_bot, add_zero] at hdurf
      have hc₀ : μ₀.card = 4 := by
        have hcbot : (⊥ : YoungDiagram).card = 0 := rfl; rwa [hcbot, add_zero] at hcard
      have hsub : (YoungDiagram.BoxDiagram.boxTop 2 2).val.cells ⊆ μ₀.cells := fun ⟨i, j⟩ hx ↦ by
        obtain ⟨hi, hj⟩ := YoungDiagram.BoxDiagram.mem_boxTop_iff.mp hx
        exact YoungDiagram.le_durfee_iff_subset.mp hdurf.ge i hi j hj
      refine Subtype.ext (Prod.ext (YoungDiagram.ext (Finset.eq_of_subset_of_card_le hsub ?_)) rfl)
      change μ₀.card ≤ (YoungDiagram.BoxDiagram.boxTop 2 2).val.card
      rw [hc₀, YoungDiagram.BoxDiagram.card_boxTop]
    · have hd₁ : 0 < μ₁.durfee := Nat.pos_of_ne_zero fun hz ↦ h0 (by
        rw [YoungDiagram.durfee_eq_zero_iff.mp hz]; rfl)
      have hsub : (YoungDiagram.BoxDiagram.boxTop 1 1).val.cells ⊆ μ₁.cells := fun ⟨i, j⟩ hx ↦ by
        obtain ⟨hi, hj⟩ := YoungDiagram.BoxDiagram.mem_boxTop_iff.mp hx
        obtain rfl : i = 0 := by omega
        obtain rfl : j = 0 := by omega
        exact YoungDiagram.lt_durfee_iff.mp hd₁
      refine Subtype.ext (Prod.ext
        (congrArg Subtype.val ((durfeeOneAntidiagEquiv 2).apply_symm_apply _))
        (YoungDiagram.ext (Finset.eq_of_subset_of_card_le hsub ?_)))
      change μ₁.card ≤ (YoungDiagram.BoxDiagram.boxTop 1 1).val.card
      rw [h1, YoungDiagram.BoxDiagram.card_boxTop]
    · have hc₁ : μ₁.card = 2 := by omega
      have hc₀ : μ₀.card = 2 := by omega
      have hμ₁ : μ₁ = μ₀ := YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle
        (by change μ₀.card ≤ μ₁.card; omega))
      have hd₀ := durfee_eq_one_of_card_eq (μ := μ₀) (by omega) (by omega)
      have heq₀ : (durfeeOneAntidiagEquiv 1
          ((durfeeOneAntidiagEquiv 1).symm ⟨μ₀, hc₀, hd₀⟩)).val = μ₀ :=
        congrArg Subtype.val ((durfeeOneAntidiagEquiv 1).apply_symm_apply _)
      exact Subtype.ext (Prod.ext heq₀ (heq₀.trans hμ₁.symm))

/-- There are $6$ plane partitions of volume $4$ and main-diagonal trace $2$. -/
@[simp] theorem natCard_volume_four_trace_two :
    Nat.card {π : PlanePartition // π.volume = 4 ∧ π.trace = 2} = 6 := by
  rw [Nat.card_congr (volumeFourTraceTwoSliceEquiv.trans slicePairSumEquiv.symm),
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_coe, Fintype.card_coe]
  decide

end PlanePartition

end
