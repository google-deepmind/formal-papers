module

public import PaperLib.Combinatorics.ExtremalGraphTheory.KomlosFractional
public import PaperLib.Combinatorics.OrderedGraph.Basic
public import PaperLib.Combinatorics.OrderedGraph.TuranDensity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits
import Mathlib.Data.Finset.Sort

/-!
# Interval Colorings, Ordered Multipartite Blow-ups, and Ordered Erdős–Stone–Simonovits

This module extends the canonical `SimpleGraph.IntervalColorable` and
`SimpleGraph.intervalChromaticNumber` from `PaperLib.Combinatorics.OrderedGraph.TuranDensity`
with monotone-function interval colorings, ordered complete multipartite graphs, blow-ups, the
Bárány–Valtr / Balogh–Li–Treglown order-separation lemma, and the Pach–Tardos ordered
Erdős–Stone–Simonovits theorem on canonical `SimpleGraph` carriers:

1. **Monotone interval colorings and interval chromatic number**: `IsMonotoneIntervalColoring`
   (extending `SimpleGraph.IntervalColorable` and `SimpleGraph.intervalChromaticNumber`), together
   with monotone pullback along `OrderedCopy`, order-reversal duality, equivalence with ordered
   independent interval partitions, characterization of values `1` and `≥ 2`, and nonemptiness of
   every color class in a minimum interval coloring.
2. **Ordered complete multipartite graphs and blow-ups**: `intervalPrefixSum`, `intervalPart`,
   `intervalBlock`, `intervalSigmaEquiv`, `orderedCompleteMultipartite`, and the uniform blow-up
   `orderedBlowup` (related to `PaperLib.SimpleGraph.uniformBlowup`), including graph isomorphism
   with `completeMultipartiteGraph`, exact interval chromatic number, vertex degrees and minimum
   degree, embedding of interval-colorable graphs, order-isomorphism characterization of ordered
   complete multipartite partitions, and blow-up composition and compatibility with
   `orderedCompleteMultipartite`.
3. **Bárány–Valtr / Balogh–Li–Treglown order trick**: `exists_ordered_subsets_of_finset_family`,
   extracting pairwise strictly ordered subsets `S i ⊆ A i` of size at least `|A i| / k` from any
   family of `k ≥ 1` finsets in a linear order.
4. **Pach–Tardos ordered Erdős–Stone–Simonovits theorem**: minimum-degree form
   `exists_orderedCopy_of_minDegree_ge` and edge-count form
   `exists_orderedCopy_of_card_edgeFinset_ge`, deduced from the unordered Erdős–Stone theorem and
   the order-separation lemma, together with concrete witnesses.

## Main declarations

- **Interval colorings**: `SimpleGraph.IsMonotoneIntervalColoring`,
  `IsMonotoneIntervalColoring.toColoring`,
  `IsMonotoneIntervalColoring.isIntervalColoring_toColoring`,
  `IsMonotoneIntervalColoring.isIndepSet_fiber`, `IsMonotoneIntervalColoring.lt_of_lt_color`,
  `IsMonotoneIntervalColoring.comp_orderedCopy`, `IsMonotoneIntervalColoring.reverse`,
  `IsMonotoneIntervalColoring.of_le`, `intervalColorable_iff_exists_isMonotoneIntervalColoring`,
  `intervalColorable_iff_exists_ordered_partition`, `IntervalColorable.mono`,
  `IntervalColorable.colorable`, `IntervalColorable.of_isOrderedContained`,
  `intervalColorable_reverseOrderedGraph_iff`, `le_intervalChromaticNumber_iff`,
  `intervalChromaticNumber_le_card`, `intervalChromaticNumber_mono_of_isOrderedContained`,
  `intervalChromaticNumber_congr_orderIso`, `intervalChromaticNumber_reverseOrderedGraph`,
  `one_le_intervalChromaticNumber`, `intervalChromaticNumber_eq_one_iff`,
  `two_le_intervalChromaticNumber_iff`,
  `nonempty_fiber_of_isMonotoneIntervalColoring_intervalChromaticNumber`.
- **Ordered complete multipartite graphs & blow-ups**: `SimpleGraph.intervalPrefixSum`,
  `SimpleGraph.intervalPart`, `SimpleGraph.intervalBlock`, `SimpleGraph.intervalSigmaEquiv`,
  `SimpleGraph.orderedCompleteMultipartite`,
  `orderedCompleteMultipartiteIso`,
  `intervalChromaticNumber_orderedCompleteMultipartite_of_pos`,
  `intervalChromaticNumber_orderedCompleteMultipartite`, `degree_orderedCompleteMultipartite`,
  `minDegree_orderedCompleteMultipartite`,
  `isOrderedContained_orderedCompleteMultipartite_of_isMonotoneIntervalColoring`,
  `exists_surjective_orderedCopy_orderedCompleteMultipartite`,
  `orderedCompleteMultipartite_orderIso_of_partition`,
  `SimpleGraph.orderedBlowup`, `orderedBlowupIsoUniformBlowup`,
  `orderedBlowup_orderedCompleteMultipartite_orderIso`, `orderedBlowup_mul_orderIso`.
- **Order separation & Pach–Tardos theorem**:
  `SimpleGraph.exists_ordered_subsets_of_finset_family`,
  `SimpleGraph.exists_orderedCopy_of_minDegree_ge`,
  `SimpleGraph.exists_orderedCopy_of_card_edgeFinset_ge`, and concrete witnesses
  `intervalChromaticNumber_pathGraph_three`,
  `intervalChromaticNumber_orderedCompleteMultipartite_121`,
  `exists_ordered_subsets_finset_witness`.

## Source correspondence

Reusable ordered-graph infrastructure extending `PaperLib.Combinatorics.OrderedGraph.Basic` and
`PaperLib.Combinatorics.OrderedGraph.TuranDensity` (Pach–Tardos interval chromatic number,
ordered complete multipartite blow-ups, Bárány–Valtr / Balogh–Li–Treglown order separation, and
ordered Erdős–Stone–Simonovits).

## References

* Andrea Freschi, Andrew Treglown, *Dirac-type results for tilings and coverings in ordered
  graphs*, arXiv:2112.02909 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Monotone interval colorings and interval chromatic number -/

section IntervalColoringPreorder

variable {W W₁ W₂ : Type*} [Preorder W] [Preorder W₁] [Preorder W₂]

/-- A monotone interval `r`-coloring of an ordered simple graph `H` is a monotone map
`c : W → Fin r` assigning distinct colors to adjacent vertices (so every color class is an
independent interval). -/
def IsMonotoneIntervalColoring (H : SimpleGraph W) {r : ℕ} (c : W → Fin r) : Prop :=
  Monotone c ∧ ∀ ⦃u v : W⦄, H.Adj u v → c u ≠ c v

/-- Definitional expansion of `SimpleGraph.IsMonotoneIntervalColoring`. -/
theorem isMonotoneIntervalColoring_def (H : SimpleGraph W) {r : ℕ} (c : W → Fin r) :
    H.IsMonotoneIntervalColoring c = (Monotone c ∧ ∀ ⦃u v : W⦄, H.Adj u v → c u ≠ c v) := rfl

/-- Characterization of `SimpleGraph.IsMonotoneIntervalColoring`. -/
theorem isMonotoneIntervalColoring_iff {H : SimpleGraph W} {r : ℕ} {c : W → Fin r} :
    H.IsMonotoneIntervalColoring c ↔ Monotone c ∧ ∀ ⦃u v : W⦄, H.Adj u v → c u ≠ c v := Iff.rfl

/-- Forget monotonicity to view a monotone interval coloring as an ordinary proper
`Fin r`-coloring. -/
def IsMonotoneIntervalColoring.toColoring {H : SimpleGraph W} {r : ℕ} {c : W → Fin r}
    (hc : H.IsMonotoneIntervalColoring c) : H.Coloring (Fin r) :=
  Coloring.mk c fun hadj ↦ hc.2 hadj

@[simp]
theorem IsMonotoneIntervalColoring.toColoring_apply {H : SimpleGraph W} {r : ℕ} {c : W → Fin r}
    (hc : H.IsMonotoneIntervalColoring c) (w : W) : hc.toColoring w = c w := rfl

/-- Every monotone interval coloring is an interval coloring in the sense of
`SimpleGraph.IsIntervalColoring` (its color classes are order-connected). -/
theorem IsMonotoneIntervalColoring.isIntervalColoring_toColoring {H : SimpleGraph W} {r : ℕ}
    {c : W → Fin r} (hc : H.IsMonotoneIntervalColoring c) :
    IsIntervalColoring hc.toColoring := by
  rw [isIntervalColoring_iff]
  intro a
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  exact le_antisymm ((hc.1 hz.2).trans_eq hy) (Eq.symm hx |>.trans_le (hc.1 hz.1))

/-- A graph admitting a monotone interval `r`-coloring is interval `r`-colorable. -/
theorem IsMonotoneIntervalColoring.intervalColorable {H : SimpleGraph W} {r : ℕ} {c : W → Fin r}
    (hc : H.IsMonotoneIntervalColoring c) : H.IntervalColorable r :=
  (intervalColorable_def H r).mpr ⟨hc.toColoring, hc.isIntervalColoring_toColoring⟩

/-- Every color class of a monotone interval coloring is an independent set. -/
theorem IsMonotoneIntervalColoring.isIndepSet_fiber {H : SimpleGraph W} {r : ℕ} {c : W → Fin r}
    (hc : H.IsMonotoneIntervalColoring c) (i : Fin r) : H.IsIndepSet {w : W | c w = i} :=
  hc.toColoring.isIndepSet_colorClass i

/-- A monotone interval coloring of a supergraph restricts to every subgraph. -/
theorem IsMonotoneIntervalColoring.of_le {H₁ H₂ : SimpleGraph W} {r : ℕ} {c : W → Fin r}
    (hc : H₂.IsMonotoneIntervalColoring c) (hle : H₁ ≤ H₂) : H₁.IsMonotoneIntervalColoring c :=
  ⟨hc.1, fun _ _ hadj ↦ hc.2 (hle hadj)⟩

/-- Increasing the number of colors preserves interval colorability. -/
theorem IntervalColorable.mono {H : SimpleGraph W} {r₁ r₂ : ℕ}
    (h : H.IntervalColorable r₁) (hle : r₁ ≤ r₂) : H.IntervalColorable r₂ := by
  rw [intervalColorable_def] at h ⊢
  obtain ⟨c, hc⟩ := h
  let c' : H.Coloring (Fin r₂) := Coloring.mk (fun v ↦ Fin.castLE hle (c v))
    fun huv hEq ↦ c.valid huv ((Fin.strictMono_castLE hle).injective hEq)
  refine ⟨c', isIntervalColoring_iff.mpr fun b ↦ ⟨fun x hx y hy z hz ↦ ?_⟩⟩
  have hxy : c x = c y := (Fin.strictMono_castLE hle).injective
    ((Set.mem_preimage.mp hx).trans (Set.mem_preimage.mp hy).symm)
  have hcz : c z = c x := (isIntervalColoring_iff.mp hc (c x)).out rfl hxy.symm hz
  change Fin.castLE hle (c z) = b; rw [hcz]; exact hx

/-- Every interval `r`-colorable graph is `r`-colorable in the unordered sense. -/
theorem IntervalColorable.colorable {H : SimpleGraph W} {r : ℕ}
    (h : H.IntervalColorable r) : H.Colorable r := by
  rw [intervalColorable_def] at h
  exact let ⟨c, _⟩ := h; ⟨c⟩

end IntervalColoringPreorder

section IntervalColoringPartial

variable {W₁ W₂ : Type*} [PartialOrder W₁] [Preorder W₂]

/-- Pulling back a monotone interval coloring along an ordered copy yields a monotone interval
coloring. -/
theorem IsMonotoneIntervalColoring.comp_orderedCopy {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {r : ℕ} {c : W₂ → Fin r} (hc : H₂.IsMonotoneIntervalColoring c) (f : H₁.OrderedCopy H₂) :
    H₁.IsMonotoneIntervalColoring (c ∘ f) :=
  ⟨hc.1.comp f.monotone, fun _ _ hadj ↦ hc.2 (f.map_adj hadj)⟩

/-- Interval colorability is downward closed under ordered containment. -/
theorem IntervalColorable.of_isOrderedContained {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {r : ℕ} (h12 : H₁ ⊑ₒ H₂) (h₂ : H₂.IntervalColorable r) : H₁.IntervalColorable r := by
  rw [intervalColorable_def] at h₂ ⊢
  obtain ⟨f⟩ := h12
  obtain ⟨c, hc⟩ := h₂
  refine ⟨c.comap f.toHom, isIntervalColoring_iff.mpr fun a ↦ ⟨fun x hx y hy z hz ↦ ?_⟩⟩
  exact (isIntervalColoring_iff.mp hc a).out hx hy ⟨f.monotone hz.1, f.monotone hz.2⟩

end IntervalColoringPartial

section IntervalColoringLinear

variable {W : Type*} [LinearOrder W]

/-- On a linear order, if `c u < c v` under a monotone interval coloring `c`, then `u < v`. -/
theorem IsMonotoneIntervalColoring.lt_of_lt_color {H : SimpleGraph W} {r : ℕ} {c : W → Fin r}
    (hc : H.IsMonotoneIntervalColoring c) {u v : W} (h : c u < c v) : u < v :=
  lt_of_not_ge fun hvu ↦ not_lt_of_ge (hc.1 hvu) h

/-- Reversing both vertices and colors turns a monotone interval coloring of `H` on `Fin h` into a
monotone interval coloring of `reverseOrderedGraph H`. -/
theorem IsMonotoneIntervalColoring.reverse {h r : ℕ} {H : SimpleGraph (Fin h)} {c : Fin h → Fin r}
    (hc : H.IsMonotoneIntervalColoring c) :
    (reverseOrderedGraph H).IsMonotoneIntervalColoring (fun u ↦ (c u.rev).rev) :=
  ⟨fun _ _ huv ↦ Fin.rev_le_rev.mpr (hc.1 (Fin.rev_le_rev.mpr huv)),
   fun _ _ hadj ↦ Fin.rev_inj.ne.mpr (hc.2 hadj)⟩

/-- On a finite linearly ordered set, `H.IntervalColorable r` holds iff `H` admits a monotone
interval `r`-coloring `c : W → Fin r`. -/
theorem intervalColorable_iff_exists_isMonotoneIntervalColoring [Finite W]
    {H : SimpleGraph W} {r : ℕ} :
    H.IntervalColorable r ↔ ∃ c : W → Fin r, H.IsMonotoneIntervalColoring c := by
  rw [intervalColorable_iff_exists_monotone_coloring]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc, fun _ _ h ↦ c.valid h⟩, fun ⟨c, hc⟩ ↦ ⟨hc.toColoring, hc.1⟩⟩

/-- Order reversal on `Fin h` preserves interval `r`-colorability. -/
theorem intervalColorable_reverseOrderedGraph_iff {h r : ℕ} {H : SimpleGraph (Fin h)} :
    (reverseOrderedGraph H).IntervalColorable r ↔ H.IntervalColorable r := by
  simp only [intervalColorable_iff_exists_isMonotoneIntervalColoring]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨fun u ↦ (c u.rev).rev, by
      simpa only [reverseOrderedGraph_reverseOrderedGraph] using hc.reverse⟩,
   fun ⟨c, hc⟩ ↦ ⟨fun u ↦ (c u.rev).rev, hc.reverse⟩⟩

end IntervalColoringLinear

section IntervalColoringFintype

variable {W : Type*} [Fintype W] [LinearOrder W]

/-- Interval `r`-colorability is equivalent to partitioning `W` into `r` ordered independent
intervals `V 0, ..., V (r - 1)`. -/
theorem intervalColorable_iff_exists_ordered_partition {H : SimpleGraph W} {r : ℕ} :
    H.IntervalColorable r ↔
      ∃ V : Fin r → Finset W,
        Finset.univ.biUnion V = Finset.univ ∧
        (∀ i j : Fin r, i < j → ∀ x ∈ V i, ∀ y ∈ V j, x < y) ∧
        (∀ i : Fin r, H.IsIndepSet (V i : Set W)) := by
  classical
  rw [intervalColorable_iff_exists_isMonotoneIntervalColoring]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i ↦ Finset.univ.filter (fun w ↦ c w = i), ?_, ?_, ?_⟩
    · ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨c w, rfl⟩
    · intro i j hij x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact hc.lt_of_lt_color (by rwa [hx.2, hy.2])
    · intro i u hu v hv _ hadj
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      exact hc.2 hadj (hu.2.trans hv.2.symm)
  · rintro ⟨V, hcov, hord, hind⟩
    have hex : ∀ w : W, ∃ i : Fin r, w ∈ V i := fun w ↦ by
      have hw : w ∈ Finset.univ.biUnion V := by rw [hcov]; exact Finset.mem_univ w
      simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using hw
    choose c hc using hex
    refine ⟨c, fun u v huv ↦ ?_, fun u v hadj hEq ↦ hind (c u) (hc u) (hEq ▸ hc v) hadj.ne hadj⟩
    by_contra hlt
    exact not_lt_of_ge huv (hord (c v) (c u) (lt_of_not_ge hlt) v (hc v) u (hc u))

/-- Upper bound `H.intervalChromaticNumber ≤ Fintype.card W`. -/
theorem intervalChromaticNumber_le_card (H : SimpleGraph W) :
    H.intervalChromaticNumber ≤ Fintype.card W :=
  intervalChromaticNumber_le_iff.mpr (intervalColorable_card H)

end IntervalColoringFintype

section IntervalColoringFinite

variable {W W₁ W₂ : Type*} [Finite W] [LinearOrder W]
  [Finite W₁] [LinearOrder W₁] [Finite W₂] [LinearOrder W₂]

/-- Every finite linearly ordered graph admits a monotone interval coloring with
`H.intervalChromaticNumber` colors. -/
theorem exists_isMonotoneIntervalColoring_intervalChromaticNumber (H : SimpleGraph W) :
    ∃ c : W → Fin H.intervalChromaticNumber, H.IsMonotoneIntervalColoring c :=
  intervalColorable_iff_exists_isMonotoneIntervalColoring.mp
    (intervalColorable_intervalChromaticNumber H)

/-- Threshold characterization of `SimpleGraph.intervalChromaticNumber` via monotone interval
colorings. -/
theorem intervalChromaticNumber_le_iff_exists_isMonotoneIntervalColoring {H : SimpleGraph W}
    {r : ℕ} :
    H.intervalChromaticNumber ≤ r ↔ ∃ c : W → Fin r, H.IsMonotoneIntervalColoring c := by
  rw [intervalChromaticNumber_le_iff, intervalColorable_iff_exists_isMonotoneIntervalColoring]

/-- Lower-bound characterization of `SimpleGraph.intervalChromaticNumber`. -/
theorem le_intervalChromaticNumber_iff {H : SimpleGraph W} {r : ℕ} :
    r ≤ H.intervalChromaticNumber ↔ ∀ k : ℕ, H.IntervalColorable k → r ≤ k :=
  ⟨fun h _ hk ↦ h.trans (intervalChromaticNumber_le_iff.mpr hk),
   fun h ↦ h _ (intervalColorable_intervalChromaticNumber H)⟩

/-- Monotonicity of `SimpleGraph.intervalChromaticNumber` under ordered containment. -/
theorem intervalChromaticNumber_mono_of_isOrderedContained {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (h12 : H₁ ⊑ₒ H₂) :
    H₁.intervalChromaticNumber ≤ H₂.intervalChromaticNumber :=
  intervalChromaticNumber_mono h12

/-- Pushing an ordered graph forward along an order isomorphism preserves its interval chromatic
number. -/
theorem intervalChromaticNumber_congr_orderIso (H : SimpleGraph W₁) (e : W₁ ≃o W₂) :
    (H.map e.toEquiv).intervalChromaticNumber = H.intervalChromaticNumber :=
  le_antisymm
    (intervalChromaticNumber_mono ⟨OrderedCopy.mapOrderIsoSymm H e⟩)
    (intervalChromaticNumber_mono ⟨OrderedCopy.mapOrderIso H e⟩)

/-- Order reversal on `Fin h` preserves the interval chromatic number. -/
theorem intervalChromaticNumber_reverseOrderedGraph {h : ℕ} (H : SimpleGraph (Fin h)) :
    (reverseOrderedGraph H).intervalChromaticNumber = H.intervalChromaticNumber := by
  simp only [intervalChromaticNumber_def, intervalColorable_reverseOrderedGraph_iff]

/-- Every nonempty finite linearly ordered graph has interval chromatic number at least `1`. -/
theorem one_le_intervalChromaticNumber [Nonempty W] (H : SimpleGraph W) :
    1 ≤ H.intervalChromaticNumber := by
  by_contra hlt
  have h0 : H.intervalChromaticNumber = 0 := by omega
  obtain ⟨c, _⟩ :=
    intervalChromaticNumber_le_iff_exists_isMonotoneIntervalColoring.mp
      (show H.intervalChromaticNumber ≤ 0 by omega)
  exact Fin.elim0 (c (Classical.arbitrary W))

/-- A nonempty finite linearly ordered graph has interval chromatic number `1` iff it is
edgeless. -/
theorem intervalChromaticNumber_eq_one_iff [Nonempty W] {H : SimpleGraph W} :
    H.intervalChromaticNumber = 1 ↔ H = ⊥ := by
  constructor
  · intro h1
    obtain ⟨c, hc⟩ := intervalChromaticNumber_le_iff_exists_isMonotoneIntervalColoring.mp h1.le
    exact eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦ hc.2 hadj (Subsingleton.elim _ _)
  · rintro rfl
    apply le_antisymm _ (one_le_intervalChromaticNumber _)
    exact intervalChromaticNumber_le_iff_exists_isMonotoneIntervalColoring.mpr
      ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, fun _ _ h ↦ h.elim⟩

/-- A finite linearly ordered graph has interval chromatic number at least `2` iff it has at least
one edge. -/
theorem two_le_intervalChromaticNumber_iff {H : SimpleGraph W} :
    2 ≤ H.intervalChromaticNumber ↔ ∃ u v : W, H.Adj u v := by
  constructor
  · intro h2
    by_contra hno
    push Not at hno
    have hle : H.intervalChromaticNumber ≤ 1 := by
      rw [eq_bot_iff_forall_not_adj.mpr hno,
        intervalChromaticNumber_le_iff_exists_isMonotoneIntervalColoring]
      exact ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, fun _ _ h ↦ h.elim⟩
    omega
  · rintro ⟨u, v, hadj⟩
    have : Nonempty W := ⟨u⟩
    have h1 := one_le_intervalChromaticNumber H
    have hne1 : H.intervalChromaticNumber ≠ 1 := fun heq ↦ by
      have hbot := intervalChromaticNumber_eq_one_iff.mp heq
      rw [hbot] at hadj; exact hadj
    omega

end IntervalColoringFinite

/-- In any minimum monotone interval coloring of a finite linearly ordered graph, every color class
is nonempty. -/
theorem nonempty_fiber_of_isMonotoneIntervalColoring_intervalChromaticNumber {W : Type*} [Fintype W]
    [LinearOrder W] {H : SimpleGraph W} {c : W → Fin H.intervalChromaticNumber}
    (hc : H.IsMonotoneIntervalColoring c) (i : Fin H.intervalChromaticNumber) :
    (Finset.univ.filter (fun w : W ↦ c w = i)).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hne : ∀ w : W, c w ≠ i := fun w hwi ↦ by
    have hmem : w ∈ Finset.univ.filter (fun w : W ↦ c w = i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwi⟩
    rw [hemp] at hmem; exact Finset.notMem_empty w hmem
  have hrpos : 1 ≤ H.intervalChromaticNumber := Nat.pos_of_ne_zero (Fin.pos i).ne'
  let c' : W → Fin (H.intervalChromaticNumber - 1) := fun w ↦
    if hlt : (c w : ℕ) < (i : ℕ) then ⟨(c w : ℕ), by omega⟩
    else ⟨(c w : ℕ) - 1, by
      have hneq : (c w : ℕ) ≠ (i : ℕ) := fun h ↦ hne w (Fin.ext h)
      have hcw := (c w).isLt; omega⟩
  have hle : H.intervalChromaticNumber ≤ H.intervalChromaticNumber - 1 :=
    intervalChromaticNumber_le_iff_exists_isMonotoneIntervalColoring.mpr ⟨c', fun u v huv ↦ by
      have hle' : (c u : ℕ) ≤ (c v : ℕ) := hc.1 huv
      have hneu : (c u : ℕ) ≠ (i : ℕ) := fun h ↦ hne u (Fin.ext h)
      have hnev : (c v : ℕ) ≠ (i : ℕ) := fun h ↦ hne v (Fin.ext h)
      change (c' u : ℕ) ≤ (c' v : ℕ)
      dsimp [c']; split_ifs <;> simp <;> omega, fun u v hadj hEq ↦ by
      have hneq : (c u : ℕ) ≠ (c v : ℕ) := fun h ↦ hc.2 hadj (Fin.ext h)
      have hneu : (c u : ℕ) ≠ (i : ℕ) := fun h ↦ hne u (Fin.ext h)
      have hnev : (c v : ℕ) ≠ (i : ℕ) := fun h ↦ hne v (Fin.ext h)
      have hval := congrArg Fin.val hEq
      dsimp [c'] at hval; split_ifs at hval <;> simp at hval <;> omega⟩
  omega

/-! ### 2. Ordered complete multipartite graphs and blow-ups -/

section OrderedCompleteMultipartite

/-- The prefix sum `∑_{j < i} sizes j` giving the starting index of block `i` in
`Fin (∑ i, sizes i)`. -/
def intervalPrefixSum {r : ℕ} (sizes : Fin r → ℕ) (i : Fin r) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), sizes j

/-- Definitional expansion of `SimpleGraph.intervalPrefixSum`. -/
theorem intervalPrefixSum_def {r : ℕ} (sizes : Fin r → ℕ) (i : Fin r) :
    intervalPrefixSum sizes i = ∑ j ∈ Finset.univ.filter (· < i), sizes j := rfl

/-- The interval `[intervalPrefixSum sizes i, intervalPrefixSum sizes i + sizes i)` fits inside
`∑ j, sizes j`. -/
theorem intervalPrefixSum_add_le_sum {r : ℕ} (sizes : Fin r → ℕ) (i : Fin r) :
    intervalPrefixSum sizes i + sizes i ≤ ∑ j : Fin r, sizes j := by
  have hni : i ∉ Finset.univ.filter (· < i) := by simp
  calc intervalPrefixSum sizes i + sizes i
      = ∑ k ∈ insert i (Finset.univ.filter (· < i)), sizes k := by
        rw [Finset.sum_insert hni, add_comm, intervalPrefixSum_def]
    _ ≤ ∑ k : Fin r, sizes k := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma intervalPrefixSum_add_le_prefixSum {r : ℕ} (sizes : Fin r → ℕ)
    {i j : Fin r} (hij : i < j) :
    intervalPrefixSum sizes i + sizes i ≤ intervalPrefixSum sizes j := by
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
    intro k hk
    rw [Finset.mem_insert, Finset.mem_filter] at hk
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ k, hk.elim (fun h ↦ h ▸ hij) (fun h ↦ h.2.trans hij)⟩
  have hni : i ∉ Finset.univ.filter (· < i) := by simp
  calc intervalPrefixSum sizes i + sizes i
      = ∑ k ∈ insert i (Finset.univ.filter (· < i)), sizes k := by
        rw [Finset.sum_insert hni, add_comm, intervalPrefixSum_def]
    _ ≤ ∑ k ∈ Finset.univ.filter (· < j), sizes k := Finset.sum_le_sum_of_subset hsub
    _ = intervalPrefixSum sizes j := rfl

private lemma exists_intervalBlock_index {r : ℕ} (sizes : Fin r → ℕ)
    (v : Fin (∑ i : Fin r, sizes i)) :
    ∃ i : Fin r, intervalPrefixSum sizes i ≤ v.val ∧
        v.val < intervalPrefixSum sizes i + sizes i := by
  have hne : (Finset.univ.filter (fun i : Fin r ↦ intervalPrefixSum sizes i ≤ v.val)).Nonempty := by
    have hr : 0 < r := by
      by_contra h0; have hr0 : r = 0 := by omega
      subst hr0; have hv := v.isLt; simp at hv
    refine ⟨⟨0, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hemp : Finset.univ.filter (· < (⟨0, hr⟩ : Fin r)) = ∅ := by ext j; simp [Fin.lt_def]
    simp [intervalPrefixSum_def, hemp]
  let S := Finset.univ.filter (fun i : Fin r ↦ intervalPrefixSum sizes i ≤ v.val)
  let i₀ := S.max' hne
  refine ⟨i₀, (Finset.mem_filter.mp (Finset.max'_mem S hne)).2, ?_⟩
  by_contra hge
  have hge' : intervalPrefixSum sizes i₀ + sizes i₀ ≤ v.val := Nat.le_of_not_lt hge
  have hni : i₀ ∉ Finset.univ.filter (· < i₀) := by simp
  by_cases hlast : (i₀ : ℕ) + 1 < r
  · let i₁ : Fin r := ⟨(i₀ : ℕ) + 1, hlast⟩
    have hEqSet : Finset.univ.filter (· < i₁) = insert i₀ (Finset.univ.filter (· < i₀)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.ext_iff, i₁]
      omega
    have hpref : intervalPrefixSum sizes i₁ = intervalPrefixSum sizes i₀ + sizes i₀ := by
      rw [intervalPrefixSum_def, hEqSet, Finset.sum_insert hni, add_comm, intervalPrefixSum_def]
    have hi₁_mem : i₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpref ▸ hge'⟩
    exact not_lt_of_ge (Finset.le_max' S i₁ hi₁_mem) (Fin.lt_def.mpr (Nat.lt_succ_self _))
  · have hEqUniv : insert i₀ (Finset.univ.filter (· < i₀)) = Finset.univ := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Fin.ext_iff, Fin.lt_def]
      have hj := j.isLt; omega
    have hsum : intervalPrefixSum sizes i₀ + sizes i₀ = ∑ j : Fin r, sizes j := by
      rw [intervalPrefixSum_def, add_comm, ← Finset.sum_insert hni, hEqUniv]
    have hv := v.isLt; omega

private lemma unique_intervalBlock_index {r : ℕ} (sizes : Fin r → ℕ)
    {v : Fin (∑ i : Fin r, sizes i)} {i j : Fin r}
    (hi : intervalPrefixSum sizes i ≤ v.val ∧ v.val < intervalPrefixSum sizes i + sizes i)
    (hj : intervalPrefixSum sizes j ≤ v.val ∧ v.val < intervalPrefixSum sizes j + sizes j) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have := intervalPrefixSum_add_le_prefixSum sizes hij; omega
  · have := intervalPrefixSum_add_le_prefixSum sizes hji; omega

/-- The canonical monotone map assigning each vertex of `Fin (∑ i, sizes i)` to the index
`i : Fin r` of its consecutive interval block of length `sizes i`. -/
def intervalPart {r : ℕ} (sizes : Fin r → ℕ) (v : Fin (∑ i : Fin r, sizes i)) : Fin r :=
  (Finset.univ.filter (fun i : Fin r ↦ intervalPrefixSum sizes i ≤ v.val)).max' <| by
    obtain ⟨i, hi, _⟩ := exists_intervalBlock_index sizes v
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Definitional expansion of `SimpleGraph.intervalPart`. -/
theorem intervalPart_def {r : ℕ} (sizes : Fin r → ℕ) (v : Fin (∑ i : Fin r, sizes i)) :
    intervalPart sizes v =
      (Finset.univ.filter (fun i : Fin r ↦ intervalPrefixSum sizes i ≤ v.val)).max'
        (by
          obtain ⟨i, hi, _⟩ := exists_intervalBlock_index sizes v
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) := rfl

/-- Characterization of `intervalPart sizes v = i` by the half-open interval
`[intervalPrefixSum sizes i, intervalPrefixSum sizes i + sizes i)`. -/
theorem intervalPart_eq_iff {r : ℕ} (sizes : Fin r → ℕ) (v : Fin (∑ i : Fin r, sizes i))
    (i : Fin r) :
    intervalPart sizes v = i ↔
      intervalPrefixSum sizes i ≤ v.val ∧ v.val < intervalPrefixSum sizes i + sizes i := by
  have hself : intervalPrefixSum sizes (intervalPart sizes v) ≤ v.val ∧
      v.val < intervalPrefixSum sizes (intervalPart sizes v) + sizes (intervalPart sizes v) := by
    obtain ⟨j, hj₁, hj₂⟩ := exists_intervalBlock_index sizes v
    let S := Finset.univ.filter (fun k : Fin r ↦ intervalPrefixSum sizes k ≤ v.val)
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj₁⟩
    have hjle : j ≤ intervalPart sizes v := Finset.le_max' S j hj_mem
    have hpart_le : intervalPrefixSum sizes (intervalPart sizes v) ≤ v.val :=
      (Finset.mem_filter.mp (Finset.max'_mem S ⟨j, hj_mem⟩)).2
    rcases eq_or_lt_of_le hjle with rfl | hlt
    · exact ⟨hj₁, hj₂⟩
    · have := intervalPrefixSum_add_le_prefixSum sizes hlt; omega
  exact ⟨fun h ↦ h ▸ hself, fun hi ↦ unique_intervalBlock_index sizes hself hi⟩

/-- `intervalPart sizes` is monotone. -/
theorem monotone_intervalPart {r : ℕ} (sizes : Fin r → ℕ) : Monotone (intervalPart sizes) := by
  intro u v huv
  have hu := (intervalPart_eq_iff sizes u (intervalPart sizes u)).mp rfl
  have hv := (intervalPart_eq_iff sizes v (intervalPart sizes v)).mp rfl
  by_contra hlt
  have hgap := intervalPrefixSum_add_le_prefixSum sizes (lt_of_not_ge hlt)
  have huv' : (u : ℕ) ≤ (v : ℕ) := huv
  omega

/-- The `i`-th consecutive interval block in `Fin (∑ i, sizes i)`. -/
def intervalBlock {r : ℕ} (sizes : Fin r → ℕ) (i : Fin r) : Finset (Fin (∑ j : Fin r, sizes j)) :=
  Finset.univ.filter (fun v ↦ intervalPart sizes v = i)

/-- Definitional expansion of `SimpleGraph.intervalBlock`. -/
theorem intervalBlock_def {r : ℕ} (sizes : Fin r → ℕ) (i : Fin r) :
    intervalBlock sizes i = Finset.univ.filter (fun v ↦ intervalPart sizes v = i) := rfl

@[simp, grind =]
theorem mem_intervalBlock {r : ℕ} (sizes : Fin r → ℕ) (i : Fin r)
    (v : Fin (∑ j : Fin r, sizes j)) :
    v ∈ intervalBlock sizes i ↔ intervalPart sizes v = i := by
  simp [intervalBlock_def]

/-- Vertices in earlier interval blocks strictly precede vertices in later interval blocks. -/
theorem lt_of_mem_intervalBlock {r : ℕ} (sizes : Fin r → ℕ) {i j : Fin r} (hij : i < j)
    {x y : Fin (∑ k : Fin r, sizes k)} (hx : x ∈ intervalBlock sizes i)
    (hy : y ∈ intervalBlock sizes j) : x < y := by
  have hx' := (intervalPart_eq_iff sizes x i).mp ((mem_intervalBlock sizes i x).mp hx)
  have hy' := (intervalPart_eq_iff sizes y j).mp ((mem_intervalBlock sizes j y).mp hy)
  have hgap := intervalPrefixSum_add_le_prefixSum sizes hij
  exact Fin.lt_def.mpr (by omega)

/-- The canonical bijection `(Σ i, Fin (sizes i)) ≃ Fin (∑ i, sizes i)` mapping `(i, j)` to the
`j`-th element of `intervalBlock sizes i`. -/
def intervalSigmaEquiv {r : ℕ} (sizes : Fin r → ℕ) :
    (Σ i : Fin r, Fin (sizes i)) ≃ Fin (∑ i : Fin r, sizes i) where
  toFun p := ⟨intervalPrefixSum sizes p.1 + p.2.val,
    lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _) (intervalPrefixSum_add_le_sum sizes p.1)⟩
  invFun v := ⟨intervalPart sizes v,
    ⟨v.val - intervalPrefixSum sizes (intervalPart sizes v), by
      have hv := (intervalPart_eq_iff sizes v (intervalPart sizes v)).mp rfl; omega⟩⟩
  left_inv p := by
    rcases p with ⟨i, j⟩
    let v : Fin (∑ k : Fin r, sizes k) := ⟨intervalPrefixSum sizes i + j.val,
      lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (intervalPrefixSum_add_le_sum sizes i)⟩
    have hpart : intervalPart sizes v = i :=
      (intervalPart_eq_iff sizes v i).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
    refine Sigma.ext hpart ((Fin.heq_ext_iff (congrArg sizes hpart)).mpr ?_)
    change v.val - intervalPrefixSum sizes (intervalPart sizes v) = j.val
    rw [hpart]; dsimp [v]; omega
  right_inv v := by
    have hv := (intervalPart_eq_iff sizes v (intervalPart sizes v)).mp rfl
    exact Fin.ext (by dsimp; omega)

@[simp]
theorem intervalSigmaEquiv_apply_val {r : ℕ} (sizes : Fin r → ℕ)
    (p : Σ i : Fin r, Fin (sizes i)) :
    (intervalSigmaEquiv sizes p : ℕ) = intervalPrefixSum sizes p.1 + p.2.val := rfl

@[simp]
theorem intervalPart_intervalSigmaEquiv {r : ℕ} (sizes : Fin r → ℕ)
    (p : Σ i : Fin r, Fin (sizes i)) :
    intervalPart sizes (intervalSigmaEquiv sizes p) = p.1 :=
  (intervalPart_eq_iff sizes _ p.1).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left p.2.isLt _⟩

@[simp]
theorem intervalSigmaEquiv_symm_fst {r : ℕ} (sizes : Fin r → ℕ)
    (v : Fin (∑ i : Fin r, sizes i)) :
    ((intervalSigmaEquiv sizes).symm v).1 = intervalPart sizes v := rfl

/-- The `i`-th interval block has cardinality `sizes i`. -/
@[simp]
theorem card_intervalBlock {r : ℕ} (sizes : Fin r → ℕ) (i : Fin r) :
    #(intervalBlock sizes i) = sizes i := by
  have hEq : intervalBlock sizes i =
      Finset.univ.map ⟨fun j : Fin (sizes i) ↦ intervalSigmaEquiv sizes ⟨i, j⟩,
        fun j₁ j₂ h ↦ by
          have hv : intervalPrefixSum sizes i + j₁.val = intervalPrefixSum sizes i + j₂.val :=
            congrArg Fin.val h
          exact Fin.ext (by omega)⟩ := by
    ext v
    simp only [mem_intervalBlock, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨fun hv ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ intervalPart_intervalSigmaEquiv sizes ⟨i, j⟩⟩
    have hbounds := (intervalPart_eq_iff sizes v i).mp hv
    exact ⟨⟨v.val - intervalPrefixSum sizes i, by omega⟩,
      Fin.ext (by
        change intervalPrefixSum sizes i + (v.val - intervalPrefixSum sizes i) = v.val
        omega)⟩
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The ordered complete multipartite graph on `Fin (∑ i, sizes i)` with consecutive independent
interval parts of sizes `sizes 0, ..., sizes (r - 1)`. -/
def orderedCompleteMultipartite {r : ℕ} (sizes : Fin r → ℕ) :
    SimpleGraph (Fin (∑ i : Fin r, sizes i)) where
  Adj u v := intervalPart sizes u ≠ intervalPart sizes v
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h rfl

/-- Adjacency in `orderedCompleteMultipartite sizes` is decidable. -/
instance instDecidableRelOrderedCompleteMultipartiteAdj {r : ℕ} (sizes : Fin r → ℕ) :
    DecidableRel (orderedCompleteMultipartite sizes).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (intervalPart sizes u ≠ intervalPart sizes v))

/-- Definitional expansion of `SimpleGraph.orderedCompleteMultipartite`. -/
theorem orderedCompleteMultipartite_def {r : ℕ} (sizes : Fin r → ℕ) :
    orderedCompleteMultipartite sizes =
      SimpleGraph.mk (fun u v ↦ intervalPart sizes u ≠ intervalPart sizes v)
        ⟨fun _ _ h ↦ h.symm⟩ ⟨fun _ h ↦ h rfl⟩ := rfl

@[simp, grind =]
theorem orderedCompleteMultipartite_adj {r : ℕ} (sizes : Fin r → ℕ)
    {u v : Fin (∑ i : Fin r, sizes i)} :
    (orderedCompleteMultipartite sizes).Adj u v ↔ intervalPart sizes u ≠ intervalPart sizes v :=
  Iff.rfl

/-- `orderedCompleteMultipartite sizes` is isomorphic as an unordered simple graph to Mathlib's
`completeMultipartiteGraph (fun i ↦ Fin (sizes i))`. -/
def orderedCompleteMultipartiteIso {r : ℕ} (sizes : Fin r → ℕ) :
    orderedCompleteMultipartite sizes ≃g completeMultipartiteGraph (fun i : Fin r ↦ Fin (sizes i))
    where
  toEquiv := (intervalSigmaEquiv sizes).symm
  map_rel_iff' := Iff.rfl

/-- The canonical monotone interval coloring of `orderedCompleteMultipartite sizes` by
`intervalPart`. -/
theorem isMonotoneIntervalColoring_intervalPart {r : ℕ} (sizes : Fin r → ℕ) :
    (orderedCompleteMultipartite sizes).IsMonotoneIntervalColoring (intervalPart sizes) :=
  ⟨monotone_intervalPart sizes, fun _ _ h ↦ h⟩

/-- The interval chromatic number of `orderedCompleteMultipartite sizes` equals the number of
nonempty parts `#{i | 0 < sizes i}`. -/
theorem intervalChromaticNumber_orderedCompleteMultipartite {r : ℕ} (sizes : Fin r → ℕ) :
    (orderedCompleteMultipartite sizes).intervalChromaticNumber =
      #(Finset.univ.filter (fun i : Fin r ↦ 0 < sizes i)) := by
  let P := Finset.univ.filter (fun i : Fin r ↦ 0 < sizes i)
  apply le_antisymm
  · rw [intervalChromaticNumber_le_iff_exists_isMonotoneIntervalColoring]
    let eP : P ≃o Fin #P := (P.orderIsoOfFin rfl).symm
    have hmem : ∀ v : Fin (∑ i : Fin r, sizes i), intervalPart sizes v ∈ P := fun v ↦ by
      have hv := (intervalPart_eq_iff sizes v (intervalPart sizes v)).mp rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    exact ⟨fun v ↦ eP ⟨intervalPart sizes v, hmem v⟩,
      fun _ _ huv ↦ eP.monotone (monotone_intervalPart sizes huv),
      fun _ _ hadj ↦ eP.injective.ne (Subtype.ext_iff.ne.mpr hadj)⟩
  · rw [le_intervalChromaticNumber_iff]
    intro k hk
    let f : P → Fin (∑ i : Fin r, sizes i) := fun i ↦
      intervalSigmaEquiv sizes ⟨i.val, ⟨0, (Finset.mem_filter.mp i.property).2⟩⟩
    have hpair : Pairwise (fun i j : P ↦ (orderedCompleteMultipartite sizes).Adj (f i) (f j)) :=
      fun _ _ hij ↦ by
        dsimp only
        rw [orderedCompleteMultipartite_adj, intervalPart_intervalSigmaEquiv,
          intervalPart_intervalSigmaEquiv]
        exact Subtype.ext_iff.ne.mp hij
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
      hk.colorable.card_le_of_pairwise_adj f hpair

/-- When every part is nonempty, `orderedCompleteMultipartite sizes` has interval chromatic number
exactly `r`. -/
theorem intervalChromaticNumber_orderedCompleteMultipartite_of_pos {r : ℕ}
    {sizes : Fin r → ℕ} (hpos : ∀ i : Fin r, 0 < sizes i) :
    (orderedCompleteMultipartite sizes).intervalChromaticNumber = r := by
  rw [intervalChromaticNumber_orderedCompleteMultipartite]
  have hEq : Finset.univ.filter (fun i : Fin r ↦ 0 < sizes i) = Finset.univ := by
    ext i; simp [hpos i]
  rw [hEq, Finset.card_univ, Fintype.card_fin]

/-- The degree of a vertex `v` in `orderedCompleteMultipartite sizes` is
`(∑ i, sizes i) - sizes (intervalPart sizes v)`. -/
theorem degree_orderedCompleteMultipartite {r : ℕ} (sizes : Fin r → ℕ)
    (v : Fin (∑ i : Fin r, sizes i)) :
    (orderedCompleteMultipartite sizes).degree v =
      (∑ i : Fin r, sizes i) - sizes (intervalPart sizes v) := by
  rw [← card_neighborFinset_eq_degree]
  have hcompl : (orderedCompleteMultipartite sizes).neighborFinset v =
      (intervalBlock sizes (intervalPart sizes v))ᶜ := by
    ext u; simp [orderedCompleteMultipartite_adj, ne_comm]
  rw [hcompl, Finset.card_compl, Fintype.card_fin, card_intervalBlock]

/-- When `0 < r` and every part is nonempty, the minimum degree of `orderedCompleteMultipartite`
equals `(∑ i, sizes i) - Finset.univ.sup sizes`. -/
theorem minDegree_orderedCompleteMultipartite {r : ℕ} (hr : 0 < r)
    {sizes : Fin r → ℕ} (hpos : ∀ i : Fin r, 0 < sizes i) :
    (orderedCompleteMultipartite sizes).minDegree =
      (∑ i : Fin r, sizes i) - Finset.univ.sup sizes := by
  have hrne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hvne : Nonempty (Fin (∑ i : Fin r, sizes i)) :=
    ⟨intervalSigmaEquiv sizes ⟨⟨0, hr⟩, ⟨0, hpos ⟨0, hr⟩⟩⟩⟩
  apply le_antisymm
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hrne sizes
    let v₀ := intervalSigmaEquiv sizes ⟨i₀, ⟨0, hpos i₀⟩⟩
    calc (orderedCompleteMultipartite sizes).minDegree
        ≤ (orderedCompleteMultipartite sizes).degree v₀ := minDegree_le_degree _ v₀
      _ = (∑ i : Fin r, sizes i) - sizes i₀ := by
          rw [degree_orderedCompleteMultipartite, intervalPart_intervalSigmaEquiv]
      _ = (∑ i : Fin r, sizes i) - Finset.univ.sup sizes := by rw [← hi₀]
  · obtain ⟨v, hv⟩ := exists_minimal_degree_vertex (orderedCompleteMultipartite sizes)
    rw [hv, degree_orderedCompleteMultipartite]
    exact Nat.sub_le_sub_left (Finset.le_sup (f := sizes) (Finset.mem_univ _)) _

private lemma fiber_rank_lt {h r : ℕ} (c : Fin h → Fin r) {u v : Fin h}
    (huv : u < v) (hEq : c u = c v) :
    (((Finset.univ.filter (fun w : Fin h ↦ c w = c u)).orderIsoOfFin rfl).symm
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩ : ℕ) <
    (((Finset.univ.filter (fun w : Fin h ↦ c w = c v)).orderIsoOfFin rfl).symm
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩ : ℕ) := by
  have hcast : ∀ {a b : Fin r} (hab : a = b) (x : Fin h) (hx : c x = a),
      (((Finset.univ.filter (fun w : Fin h ↦ c w = a)).orderIsoOfFin rfl).symm
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩ : ℕ) =
      (((Finset.univ.filter (fun w : Fin h ↦ c w = b)).orderIsoOfFin rfl).symm
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.trans hab⟩⟩ : ℕ) := by
    rintro a _ rfl _ _; rfl
  rw [hcast hEq u rfl]
  exact ((Finset.univ.filter (fun w : Fin h ↦ c w = c v)).orderIsoOfFin rfl).symm.strictMono
    (show (⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hEq⟩⟩ :
      Finset.univ.filter (fun w : Fin h ↦ c w = c v)) <
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩ from huv)

/-- Any graph `H` on `Fin h` admitting a monotone interval `r`-coloring whose color-class sizes are
bounded above by `sizes` is ordered-contained in `orderedCompleteMultipartite sizes`. -/
theorem isOrderedContained_orderedCompleteMultipartite_of_isMonotoneIntervalColoring {h r : ℕ}
    {H : SimpleGraph (Fin h)} {c : Fin h → Fin r} (hc : H.IsMonotoneIntervalColoring c)
    {sizes : Fin r → ℕ}
    (hsizes : ∀ i : Fin r, #(Finset.univ.filter (fun w : Fin h ↦ c w = i)) ≤ sizes i) :
    H ⊑ₒ orderedCompleteMultipartite sizes := by
  let fiber : Fin r → Finset (Fin h) := fun i ↦ Finset.univ.filter (fun w : Fin h ↦ c w = i)
  let rank : ∀ w : Fin h, Fin (sizes (c w)) := fun w ↦
    Fin.castLE (hsizes (c w)) (((fiber (c w)).orderIsoOfFin rfl).symm
      ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩)
  let f : Fin h → Fin (∑ i : Fin r, sizes i) := fun w ↦ intervalSigmaEquiv sizes ⟨c w, rank w⟩
  have hf_mono : StrictMono f := fun u v huv ↦ by
    rcases eq_or_lt_of_le (hc.1 (le_of_lt huv)) with hEq | hlt
    · have hlt_rank : (rank u : ℕ) < (rank v : ℕ) := fiber_rank_lt c huv hEq
      rw [Fin.lt_def]; simp only [f, intervalSigmaEquiv_apply_val, hEq]; omega
    · exact lt_of_mem_intervalBlock sizes hlt
        ((mem_intervalBlock sizes (c u) (f u)).mpr (intervalPart_intervalSigmaEquiv sizes _))
        ((mem_intervalBlock sizes (c v) (f v)).mpr (intervalPart_intervalSigmaEquiv sizes _))
  refine ⟨OrderedCopy.ofStrictMono f hf_mono fun {u v} hadj ↦ ?_⟩
  rw [orderedCompleteMultipartite_adj]; simp only [f, intervalPart_intervalSigmaEquiv]
  exact hc.2 hadj

/-- When the color-class sizes of a monotone interval coloring `c` equal `sizes i` for all `i`,
there is a surjective (hence bijective) ordered copy of `H` into
`orderedCompleteMultipartite sizes`. -/
theorem exists_surjective_orderedCopy_orderedCompleteMultipartite {h r : ℕ}
    {H : SimpleGraph (Fin h)} {c : Fin h → Fin r} (hc : H.IsMonotoneIntervalColoring c)
    {sizes : Fin r → ℕ}
    (hsizes : ∀ i : Fin r, #(Finset.univ.filter (fun w : Fin h ↦ c w = i)) = sizes i) :
    ∃ f : H.OrderedCopy (orderedCompleteMultipartite sizes), Function.Surjective f := by
  obtain ⟨f⟩ := isOrderedContained_orderedCompleteMultipartite_of_isMonotoneIntervalColoring hc
    (fun i ↦ (hsizes i).le)
  have hsum : h = ∑ i : Fin r, sizes i := by
    calc h = #(Finset.univ : Finset (Fin h)) := by simp
      _ = ∑ i : Fin r, #(Finset.univ.filter (fun w : Fin h ↦ c w = i)) := by
          rw [← Finset.card_biUnion]
          · congr 1; ext w
            simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
            exact ⟨c w, rfl⟩
          · intro i _ j _ hij
            exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hij (h₁.symm.trans h₂)
      _ = ∑ i : Fin r, sizes i := Finset.sum_congr rfl fun i _ ↦ hsizes i
  have hcard : Fintype.card (Fin h) = Fintype.card (Fin (∑ i : Fin r, sizes i)) := by simp [hsum]
  exact ⟨f, (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp f.injective⟩

/-- Any graph `G` on `Fin n` with an ordered partition `V : Fin r → Finset (Fin n)` such that two
vertices are adjacent iff they lie in distinct parts is simultaneously order-isomorphic and
graph-isomorphic to `orderedCompleteMultipartite (fun i ↦ #(V i))`. -/
theorem orderedCompleteMultipartite_orderIso_of_partition {n r : ℕ}
    (G : SimpleGraph (Fin n)) (V : Fin r → Finset (Fin n))
    (hcov : Finset.univ.biUnion V = Finset.univ)
    (hord : ∀ i j : Fin r, i < j → ∀ x ∈ V i, ∀ y ∈ V j, x < y)
    (hadj : ∀ u v : Fin n, G.Adj u v ↔ ∀ i : Fin r, ¬ (u ∈ V i ∧ v ∈ V i)) :
    ∃ e : Fin n ≃o Fin (∑ i : Fin r, #(V i)),
      ∀ u v : Fin n, G.Adj u v ↔ (orderedCompleteMultipartite (fun i ↦ #(V i))).Adj (e u) (e v)
    := by
  have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint V := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact lt_irrefl x (hord i j hlt x hxi x hxj)
    · exact lt_irrefl x (hord j i hgt x hxj x hxi)
  have hsum : n = ∑ i : Fin r, #(V i) := by
    calc n = #(Finset.univ : Finset (Fin n)) := by simp
      _ = #(Finset.univ.biUnion V) := by rw [hcov]
      _ = ∑ i : Fin r, #(V i) := Finset.card_biUnion hdisj
  let e : Fin n ≃o Fin (∑ i : Fin r, #(V i)) := Fin.castOrderIso hsum
  have hpart_mem : ∀ (u : Fin n) (i : Fin r), u ∈ V i →
      intervalPart (fun j ↦ #(V j)) (e u) = i := fun u i hui ↦ by
    rw [intervalPart_eq_iff]
    have hlt_set : Finset.univ.filter (fun w : Fin n ↦ w < u) =
        (Finset.univ.filter (· < i)).biUnion V ∪ (V i).filter (· < u) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion]
      constructor
      · intro hwu
        obtain ⟨j, -, hwj⟩ := Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ w)
        rcases lt_trichotomy j i with hji | rfl | hij
        · exact Or.inl ⟨j, hji, hwj⟩
        · exact Or.inr ⟨hwj, hwu⟩
        · exact absurd (hord i j hij u hui w hwj) (not_lt_of_gt hwu)
      · rintro (⟨j, hji, hwj⟩ | ⟨_, hwu⟩)
        · exact hord j i hji w hwj u hui
        · exact hwu
    have hdisj_lt : Disjoint ((Finset.univ.filter (· < i)).biUnion V) ((V i).filter (· < u)) := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨j, hji, hwj⟩ := Finset.mem_biUnion.mp hw₁
      rw [Finset.mem_filter] at hji hw₂
      exact lt_irrefl w (hord j i hji.2 w hwj w hw₂.1)
    have hcard_lt : #(Finset.univ.filter (fun w : Fin n ↦ w < u)) = u.val := by
      have hEq : Finset.univ.filter (fun w : Fin n ↦ w < u) =
          Finset.univ.map ⟨fun k : Fin u.val ↦ ⟨k.val, k.isLt.trans u.isLt⟩,
            fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hw ↦ ⟨⟨w.val, hw⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
      rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcard_sub : #((V i).filter (· < u)) < #(V i) := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun hEq ↦ ?_⟩
      have hu_mem : u ∈ (V i).filter (· < u) := by rw [hEq]; exact hui
      exact lt_irrefl u (Finset.mem_filter.mp hu_mem).2
    have hval : (e u : ℕ) =
        intervalPrefixSum (fun j ↦ #(V j)) i + #((V i).filter (· < u)) := by
      change u.val = _
      rw [← hcard_lt, hlt_set, Finset.card_union_of_disjoint hdisj_lt,
        Finset.card_biUnion (fun a _ b _ hab ↦ hdisj (Finset.mem_univ a) (Finset.mem_univ b) hab)]
      rfl
    omega
  refine ⟨e, fun u v ↦ ?_⟩
  rw [hadj u v, orderedCompleteMultipartite_adj]
  obtain ⟨i, -, hui⟩ := Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ u)
  obtain ⟨j, -, hvj⟩ := Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ v)
  rw [hpart_mem u i hui, hpart_mem v j hvj]
  refine ⟨fun h hEq ↦ h i ⟨hui, hEq ▸ hvj⟩, fun hne k ⟨huk, hvk⟩ ↦ ?_⟩
  have hki : k = i := by
    by_contra h
    exact Finset.disjoint_left.mp (hdisj (Finset.mem_univ k) (Finset.mem_univ i) h) huk hui
  have hkj : k = j := by
    by_contra h
    exact Finset.disjoint_left.mp (hdisj (Finset.mem_univ k) (Finset.mem_univ j) h) hvk hvj
  exact hne (hki.symm.trans hkj)

/-! #### Ordered blow-ups -/

/-- The ordered uniform `t`-blow-up of an ordered graph `G` on `Fin k`, replacing each vertex
`i : Fin k` by a consecutive independent interval of `t` vertices in `Fin (k * t)`. -/
def orderedBlowup {k : ℕ} (G : SimpleGraph (Fin k)) (t : ℕ) : SimpleGraph (Fin (k * t)) where
  Adj u v :=
    if _ : 0 < t then
      G.Adj ⟨u.val / t, Nat.div_lt_of_lt_mul (mul_comm k t ▸ u.isLt)⟩
            ⟨v.val / t, Nat.div_lt_of_lt_mul (mul_comm k t ▸ v.isLt)⟩
    else False
  symm.symm u v h := by
    by_cases ht : 0 < t
    · rw [dite_eq_left ht] at h ⊢; exact h.symm
    · rw [dite_eq_right ht] at h ⊢; exact h
  loopless.irrefl u h := by
    by_cases ht : 0 < t
    · rw [dite_eq_left ht] at h; exact G.loopless.irrefl _ h
    · rw [dite_eq_right ht] at h; exact h

/-- Adjacency in `orderedBlowup G t` is decidable when adjacency in `G` is decidable. -/
instance instDecidableRelOrderedBlowupAdj {k : ℕ} (G : SimpleGraph (Fin k))
    [DecidableRel G.Adj] (t : ℕ) : DecidableRel (orderedBlowup G t).Adj :=
  fun u v ↦ by
    by_cases ht : 0 < t
    · change Decidable (if _ : 0 < t then _ else False); rw [dite_eq_left ht]; exact inferInstance
    · change Decidable (if _ : 0 < t then _ else False); rw [dite_eq_right ht]; exact isFalse id

/-- Definitional expansion of `SimpleGraph.orderedBlowup`. -/
theorem orderedBlowup_def {k : ℕ} (G : SimpleGraph (Fin k)) (t : ℕ) :
    orderedBlowup G t =
      SimpleGraph.mk
        (fun u v : Fin (k * t) ↦
          if _ : 0 < t then
            G.Adj ⟨u.val / t, Nat.div_lt_of_lt_mul (mul_comm k t ▸ u.isLt)⟩
                  ⟨v.val / t, Nat.div_lt_of_lt_mul (mul_comm k t ▸ v.isLt)⟩
          else False)
        ⟨fun u v h ↦ by
          by_cases ht : 0 < t
          · rw [dite_eq_left ht] at h ⊢; exact h.symm
          · rw [dite_eq_right ht] at h ⊢; exact h⟩
        ⟨fun u h ↦ by
          by_cases ht : 0 < t
          · rw [dite_eq_left ht] at h; exact G.loopless.irrefl _ h
          · rw [dite_eq_right ht] at h; exact h⟩ := rfl

/-- Adjacency characterization of `SimpleGraph.orderedBlowup` for positive `t`. -/
theorem orderedBlowup_adj_of_pos {k : ℕ} (G : SimpleGraph (Fin k)) {t : ℕ} (ht : 0 < t)
    {u v : Fin (k * t)} :
    (orderedBlowup G t).Adj u v ↔
      G.Adj ⟨u.val / t, Nat.div_lt_of_lt_mul (mul_comm k t ▸ u.isLt)⟩
            ⟨v.val / t, Nat.div_lt_of_lt_mul (mul_comm k t ▸ v.isLt)⟩ := by
  change (if _ : 0 < t then _ else False) ↔ _; rw [dite_eq_left ht]

@[simp]
theorem orderedBlowup_zero {k : ℕ} (G : SimpleGraph (Fin k)) :
    orderedBlowup G 0 = ⊥ := by
  ext u v
  have hu : u.val < 0 := by simpa only [mul_zero] using u.isLt
  exact (Nat.not_lt_zero u.val hu).elim

/-- The ordered uniform blow-up `orderedBlowup G t` is graph-isomorphic to
`PaperLib.SimpleGraph.uniformBlowup G t`. -/
def orderedBlowupIsoUniformBlowup {k : ℕ} (G : SimpleGraph (Fin k)) (t : ℕ) :
    orderedBlowup G t ≃g PaperLib.SimpleGraph.uniformBlowup G t where
  toEquiv := finProdFinEquiv.symm
  map_rel_iff' {u v} := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hu : u.val < 0 := by simpa only [mul_zero] using u.isLt
      exact (Nat.not_lt_zero u.val hu).elim
    · rw [orderedBlowup_adj_of_pos G ht, PaperLib.SimpleGraph.uniformBlowup_adj]
      have hdiv : ∀ w : Fin (k * t), (finProdFinEquiv.symm w).1 =
          ⟨w.val / t, Nat.div_lt_of_lt_mul (mul_comm k t ▸ w.isLt)⟩ := fun w ↦
        Fin.ext (by simp [finProdFinEquiv_symm_apply])
      rw [hdiv u, hdiv v]

/-- Blowing up `orderedCompleteMultipartite sizes` by `t` is order- and graph-isomorphic to
`orderedCompleteMultipartite (fun i ↦ t * sizes i)`. -/
theorem orderedBlowup_orderedCompleteMultipartite_orderIso {r : ℕ} (sizes : Fin r → ℕ) (t : ℕ) :
    ∃ e : Fin ((∑ i : Fin r, sizes i) * t) ≃o Fin (∑ i : Fin r, t * sizes i),
      ∀ u v, (orderedBlowup (orderedCompleteMultipartite sizes) t).Adj u v ↔
        (orderedCompleteMultipartite (fun i ↦ t * sizes i)).Adj (e u) (e v) := by
  have hsum : (∑ i : Fin r, sizes i) * t = ∑ i : Fin r, t * sizes i := by
    rw [mul_comm, Finset.mul_sum]
  let e : Fin ((∑ i : Fin r, sizes i) * t) ≃o Fin (∑ i : Fin r, t * sizes i) :=
    Fin.castOrderIso hsum
  refine ⟨e, fun u v ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hu : u.val < 0 := by simpa only [mul_zero] using u.isLt
    exact (Nat.not_lt_zero u.val hu).elim
  · rw [orderedBlowup_adj_of_pos _ ht, orderedCompleteMultipartite_adj,
      orderedCompleteMultipartite_adj]
    have hpart : ∀ w : Fin ((∑ i : Fin r, sizes i) * t),
        intervalPart (fun i ↦ t * sizes i) (e w) =
          intervalPart sizes ⟨w.val / t, Nat.div_lt_of_lt_mul (mul_comm _ t ▸ w.isLt)⟩ := by
      intro w
      let w' : Fin (∑ i : Fin r, sizes i) :=
        ⟨w.val / t, Nat.div_lt_of_lt_mul (mul_comm _ t ▸ w.isLt)⟩
      let i := intervalPart sizes w'
      have hw' := (intervalPart_eq_iff sizes w' i).mp rfl
      rw [intervalPart_eq_iff]
      have hpref : intervalPrefixSum (fun j ↦ t * sizes j) i = t * intervalPrefixSum sizes i := by
        simp only [intervalPrefixSum_def, Finset.mul_sum]
      rw [hpref]
      have h1 : t * (w.val / t) ≤ w.val := Nat.mul_div_le w.val t
      have h2 : w.val < t * (w.val / t + 1) := by
        have hmod := Nat.div_add_mod w.val t; have hlt := Nat.mod_lt w.val ht
        rw [Nat.mul_add_one]; omega
      have hlo : t * intervalPrefixSum sizes i ≤ t * (w.val / t) := Nat.mul_le_mul_left t hw'.1
      have hhi : t * (w.val / t + 1) ≤ t * intervalPrefixSum sizes i + t * sizes i := by
        calc t * (w.val / t + 1)
            ≤ t * (intervalPrefixSum sizes i + sizes i) :=
              Nat.mul_le_mul_left t (Nat.succ_le_of_lt hw'.2)
          _ = t * intervalPrefixSum sizes i + t * sizes i := Nat.mul_add _ _ _
      change t * intervalPrefixSum sizes i ≤ w.val ∧
        w.val < t * intervalPrefixSum sizes i + t * sizes i
      exact ⟨hlo.trans h1, lt_of_lt_of_le h2 hhi⟩
    rw [hpart u, hpart v]

/-- Iterated ordered blow-up satisfies `(G[t₁])[t₂] ≃ₒ G[t₁ * t₂]`. -/
theorem orderedBlowup_mul_orderIso {k : ℕ} (G : SimpleGraph (Fin k)) (t₁ t₂ : ℕ) :
    ∃ e : Fin ((k * t₁) * t₂) ≃o Fin (k * (t₁ * t₂)),
      ∀ u v, (orderedBlowup (orderedBlowup G t₁) t₂).Adj u v ↔
        (orderedBlowup G (t₁ * t₂)).Adj (e u) (e v) := by
  let e : Fin ((k * t₁) * t₂) ≃o Fin (k * (t₁ * t₂)) := Fin.castOrderIso (Nat.mul_assoc k t₁ t₂)
  refine ⟨e, fun u v ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t₁ with rfl | ht₁
  · have hu : u.val < 0 := by simpa only [mul_zero, zero_mul] using u.isLt
    exact (Nat.not_lt_zero u.val hu).elim
  rcases Nat.eq_zero_or_pos t₂ with rfl | ht₂
  · have hu : u.val < 0 := by simpa only [mul_zero] using u.isLt
    exact (Nat.not_lt_zero u.val hu).elim
  have ht₁₂ : 0 < t₁ * t₂ := Nat.mul_pos ht₁ ht₂
  rw [orderedBlowup_adj_of_pos _ ht₂, orderedBlowup_adj_of_pos _ ht₁,
    orderedBlowup_adj_of_pos _ ht₁₂]
  have hfin : ∀ w : Fin ((k * t₁) * t₂),
      (⟨w.val / t₂ / t₁, Nat.div_lt_of_lt_mul
        (mul_comm k t₁ ▸ Nat.div_lt_of_lt_mul (mul_comm (k * t₁) t₂ ▸ w.isLt))⟩ : Fin k) =
      ⟨(e w).val / (t₁ * t₂), Nat.div_lt_of_lt_mul (mul_comm k (t₁ * t₂) ▸ (e w).isLt)⟩ :=
          fun w ↦ by
    apply Fin.ext
    change w.val / t₂ / t₁ = w.val / (t₁ * t₂)
    rw [Nat.div_div_eq_div_mul, mul_comm t₂ t₁]
  rw [hfin u, hfin v]

end OrderedCompleteMultipartite

/-! ### 3. Bárány–Valtr / Balogh–Li–Treglown order-separation lemma -/

section OrderTrick

private lemma card_filter_le_orderEmb {α : Type*} [LinearOrder α] (s : Finset α)
    {m : ℕ} (hm : m < #s) :
    #(s.filter (· ≤ s.orderEmbOfFin rfl ⟨m, hm⟩)) = m + 1 := by
  let x := s.orderEmbOfFin rfl ⟨m, hm⟩
  have hEq : s.filter (· ≤ x) =
      Finset.univ.map ⟨fun j : Fin (m + 1) ↦ s.orderEmbOfFin rfl ⟨j.val, by omega⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj ((s.orderEmbOfFin rfl).injective h))⟩ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hys, hyx⟩
      let idx := (s.orderIsoOfFin rfl).symm ⟨y, hys⟩
      have hidx_eq : s.orderEmbOfFin rfl idx = y := by
        rw [← Finset.coe_orderIsoOfFin_apply]; simp [idx]
      have hidx_le : idx ≤ ⟨m, hm⟩ := by rw [← (s.orderEmbOfFin rfl).le_iff_le, hidx_eq]; exact hyx
      exact ⟨⟨idx.val, Nat.lt_succ_of_le hidx_le⟩, hidx_eq⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s rfl _,
        (s.orderEmbOfFin rfl).monotone (show (⟨j.val, by omega⟩ : Fin #s) ≤ ⟨m, hm⟩ by
          change j.val ≤ m; omega)⟩
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_lt_le_of_le_orderEmb {α : Type*} [LinearOrder α] (s : Finset α)
    {m : ℕ} (hm : m < #s) {z : α} (hz : z ≤ s.orderEmbOfFin rfl ⟨m, hm⟩) :
    #(s.filter (· ≤ z)) ≤ m + 1 := by
  have hsub : s.filter (· ≤ z) ⊆ s.filter (· ≤ s.orderEmbOfFin rfl ⟨m, hm⟩) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans hz⟩
  exact (Finset.card_le_card hsub).trans_eq (card_filter_le_orderEmb s hm)

private lemma card_filter_gt_ge {α : Type*} [LinearOrder α] (s : Finset α) (z : α) :
    #s - #(s.filter (· ≤ z)) ≤ #(s.filter (z < ·)) := by
  have hpart : #(s.filter (· ≤ z)) + #(s.filter (z < ·)) = #s := by
    have hdisj : Disjoint (s.filter (· ≤ z)) (s.filter (z < ·)) :=
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ not_lt_of_ge h₁ h₂
    have hunion : s.filter (· ≤ z) ∪ s.filter (z < ·) = s := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hx ↦ (le_or_gt x z).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

private lemma nat_div_le_sub_div {a k : ℕ} (hk : 2 ≤ k) :
    a / k ≤ (a - a / k) / (k - 1) := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < k - 1)]
  have hmul : (a / k) * k ≤ a := by rw [mul_comm]; exact Nat.mul_div_le a k
  have h1 : (a / k) * (k - 1) + a / k = (a / k) * k := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  omega

private def liftPermZero {m : ℕ} (σ₁ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (σ₁ j).succ)
  invFun := Fin.cases 0 (fun j ↦ (σ₁.symm j).succ)
  left_inv t := by refine Fin.cases ?_ (fun j ↦ ?_) t <;> simp
  right_inv t := by refine Fin.cases ?_ (fun j ↦ ?_) t <;> simp

private lemma liftPermZero_zero {m : ℕ} (σ₁ : Equiv.Perm (Fin m)) :
    liftPermZero σ₁ 0 = 0 := rfl

private lemma liftPermZero_succ {m : ℕ} (σ₁ : Equiv.Perm (Fin m)) (j : Fin m) :
    liftPermZero σ₁ j.succ = (σ₁ j).succ := rfl

/-- **Bárány–Valtr / Balogh–Li–Treglown order-separation lemma.** Given any `k ≥ 1` finite sets
`A 0, ..., A (k - 1)` in a linear order `α`, there exist subsets `S i ⊆ A i` of sizes
`#S i ≥ #A i / k` and a permutation `σ : Equiv.Perm (Fin k)` ordering the subsets strictly:
whenever `σ i < σ j`, every element of `S i` is strictly less than every element of `S j`. -/
theorem exists_ordered_subsets_of_finset_family {α : Type*} [LinearOrder α] {k : ℕ}
    (hk : 1 ≤ k) (A : Fin k → Finset α) :
    ∃ (S : Fin k → Finset α) (σ : Equiv.Perm (Fin k)),
      (∀ i : Fin k, S i ⊆ A i) ∧
      (∀ i : Fin k, #(A i) / k ≤ #(S i)) ∧
      (∀ i j : Fin k, σ i < σ j → ∀ x ∈ S i, ∀ y ∈ S j, x < y) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · refine ⟨A, Equiv.refl _, fun _ ↦ Subset.rfl, fun _ ↦ by simp, fun i j hij ↦ ?_⟩
      exact absurd (Fin.ext (by omega : i.val = j.val) ▸ hij) (lt_irrefl _)
    · have hstep : ∀ (i₀ : Fin (m' + 2)) (S₀ : Finset α) (A' : Fin (m' + 1) → Finset α),
          let swap0 : Equiv.Perm (Fin (m' + 2)) := Equiv.swap i₀ 0
          let restEmb : Fin (m' + 1) ↪ Fin (m' + 2) :=
            ⟨fun j ↦ swap0.symm j.succ, fun _ _ h ↦ Fin.succ_injective _ (swap0.symm.injective h)⟩
          S₀ ⊆ A i₀ → #(A i₀) / (m' + 2) ≤ #S₀ →
          (∀ j : Fin (m' + 1), A' j ⊆ A (restEmb j)) →
          (∀ j : Fin (m' + 1), #(A (restEmb j)) / (m' + 2) ≤ #(A' j) / (m' + 1)) →
          (∀ j : Fin (m' + 1), ∀ x ∈ S₀, ∀ y ∈ A' j, x < y) →
          ∃ (S : Fin (m' + 2) → Finset α) (σ : Equiv.Perm (Fin (m' + 2))),
            (∀ i, S i ⊆ A i) ∧ (∀ i, #(A i) / (m' + 2) ≤ #(S i)) ∧
            (∀ i j, σ i < σ j → ∀ x ∈ S i, ∀ y ∈ S j, x < y) := by
        intro i₀ S₀ A' swap0 restEmb hS₀_sub hS₀_card hA'_sub hA'_card hS₀_lt
        obtain ⟨S₁, σ₁, hsub₁, hcard₁, hord₁⟩ := ih (Nat.succ_pos m') A'
        let S : Fin (m' + 2) → Finset α := fun i ↦ Fin.cases S₀ S₁ (swap0 i)
        let σ : Equiv.Perm (Fin (m' + 2)) := swap0.trans (liftPermZero σ₁)
        have hzero : ∀ i, swap0 i = 0 → i = i₀ := fun i h0 ↦
          swap0.injective (by rw [Equiv.swap_apply_left]; exact h0)
        have hsucc : ∀ (i : Fin (m' + 2)) (j : Fin (m' + 1)), swap0 i = j.succ → restEmb j = i :=
          fun i j hij ↦ by
            change swap0.symm j.succ = i
            rw [← hij, Equiv.symm_apply_apply]
        refine ⟨S, σ, fun i ↦ ?_, fun i ↦ ?_, fun i j hij x hx y hy ↦ ?_⟩
        · cases hi : swap0 i using Fin.cases with
          | zero =>
            have hSi : S i = S₀ := by dsimp only [S]; rw [hi]; rfl
            rw [hSi, hzero i hi]; exact hS₀_sub
          | succ a =>
            have hSi : S i = S₁ a := by dsimp only [S]; rw [hi]; rfl
            rw [hSi, ← hsucc i a hi]; exact (hsub₁ a).trans (hA'_sub a)
        · cases hi : swap0 i using Fin.cases with
          | zero =>
            have hSi : S i = S₀ := by dsimp only [S]; rw [hi]; rfl
            rw [hSi, hzero i hi]; exact hS₀_card
          | succ a =>
            have hSi : S i = S₁ a := by dsimp only [S]; rw [hi]; rfl
            rw [hSi, ← hsucc i a hi]; exact (hA'_card a).trans (hcard₁ a)
        · cases hi : swap0 i using Fin.cases with
          | zero =>
            cases hj : swap0 j using Fin.cases with
            | zero => rw [hzero i hi, hzero j hj] at hij; exact (lt_irrefl _ hij).elim
            | succ b =>
              simp only [S, hi, hj, Fin.cases_zero, Fin.cases_succ] at hx hy
              exact hS₀_lt b x hx y (hsub₁ b hy)
          | succ a =>
            cases hj : swap0 j using Fin.cases with
            | zero =>
              exfalso
              have hlt' : (σ₁ a).succ < (0 : Fin (m' + 2)) := by
                simpa only [σ, Equiv.trans_apply, hi, hj, liftPermZero_succ, liftPermZero_zero]
                  using hij
              exact Fin.not_lt_zero _ hlt'
            | succ b =>
              simp only [S, hi, hj, Fin.cases_succ] at hx hy
              have hlt' : σ₁ a < σ₁ b := by
                have h1 : (σ₁ a).succ < (σ₁ b).succ := by
                  simpa only [σ, Equiv.trans_apply, hi, hj, liftPermZero_succ] using hij
                exact Fin.succ_lt_succ_iff.mp h1
              exact hord₁ a b hlt' x hx y hy
      by_cases hsmall : ∃ i₀ : Fin (m' + 2), #(A i₀) / (m' + 2) = 0
      · obtain ⟨i₀, hi₀⟩ := hsmall
        let swap0 : Equiv.Perm (Fin (m' + 2)) := Equiv.swap i₀ 0
        let restEmb : Fin (m' + 1) ↪ Fin (m' + 2) :=
          ⟨fun j ↦ swap0.symm j.succ, fun _ _ h ↦ Fin.succ_injective _ (swap0.symm.injective h)⟩
        exact hstep i₀ ∅ (fun j ↦ A (restEmb j)) (Finset.empty_subset _) (by rw [hi₀]; simp)
          (fun _ ↦ Subset.rfl)
          (fun _ ↦ Nat.div_le_div_left (by omega : m' + 1 ≤ m' + 2) (Nat.succ_pos m'))
          (fun _ _ hx ↦ (Finset.notMem_empty _ hx).elim)
      · push Not at hsmall
        have hpos : ∀ i : Fin (m' + 2), 1 ≤ #(A i) / (m' + 2) :=
          fun i ↦ Nat.pos_of_ne_zero (hsmall i)
        have hlt_card : ∀ i : Fin (m' + 2), #(A i) / (m' + 2) - 1 < #(A i) := fun i ↦ by
          have := hpos i; have := Nat.div_le_self #(A i) (m' + 2); omega
        let piv : Fin (m' + 2) → α := fun i ↦
          (A i).orderEmbOfFin rfl ⟨#(A i) / (m' + 2) - 1, hlt_card i⟩
        obtain ⟨i₀, -, hi₀_min⟩ :=
          Finset.exists_min_image Finset.univ piv ⟨0, Finset.mem_univ _⟩
        let z := piv i₀
        let swap0 : Equiv.Perm (Fin (m' + 2)) := Equiv.swap i₀ 0
        let restEmb : Fin (m' + 1) ↪ Fin (m' + 2) :=
          ⟨fun j ↦ swap0.symm j.succ, fun _ _ h ↦ Fin.succ_injective _ (swap0.symm.injective h)⟩
        refine hstep i₀ ((A i₀).filter (· ≤ z)) (fun j ↦ (A (restEmb j)).filter (z < ·))
          (Finset.filter_subset _ _) ?_ (fun _ ↦ Finset.filter_subset _ _) (fun j ↦ ?_)
          (fun _ x hx y hy ↦ lt_of_le_of_lt (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
        · rw [card_filter_le_orderEmb (A i₀) (hlt_card i₀)]; have := hpos i₀; omega
        · have hle_cnt : #((A (restEmb j)).filter (· ≤ z)) ≤ #(A (restEmb j)) / (m' + 2) := by
            have h1 := card_filter_lt_le_of_le_orderEmb (A (restEmb j)) (hlt_card (restEmb j))
              (show z ≤ piv (restEmb j) from hi₀_min (restEmb j) (Finset.mem_univ _))
            have := hpos (restEmb j); omega
          have hgt_cnt : #(A (restEmb j)) - #(A (restEmb j)) / (m' + 2) ≤
              #((A (restEmb j)).filter (z < ·)) :=
            (Nat.sub_le_sub_left hle_cnt _).trans (card_filter_gt_ge (A (restEmb j)) z)
          exact (nat_div_le_sub_div (by omega : 2 ≤ m' + 2)).trans (Nat.div_le_div_right hgt_cnt)

end OrderTrick

/-! ### 4. Pach–Tardos ordered Erdős–Stone–Simonovits theorem -/

section PachTardos

private lemma isOrderedContained_of_completeEquipartiteGraph_isContained {h n r : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} (hr : 1 ≤ r)
    (hcol : H.IntervalColorable r) (hsub : completeEquipartiteGraph r (r * h) ⊑ G) :
    H ⊑ₒ G := by
  classical
  obtain ⟨f⟩ := hsub
  let A : Fin r → Finset (Fin n) := fun i ↦ Finset.univ.image (fun j : Fin (r * h) ↦ f (i, j))
  have hcardA : ∀ i : Fin r, #(A i) = r * h := fun i ↦ by
    have hinj : Function.Injective (fun j : Fin (r * h) ↦ f (i, j)) :=
      fun _ _ hEq ↦ (Prod.mk.inj (f.injective hEq)).2
    calc #(A i) = #(Finset.univ : Finset (Fin (r * h))) := Finset.card_image_of_injective _ hinj
      _ = r * h := by rw [Finset.card_univ, Fintype.card_fin]
  have hadjA : ∀ i j : Fin r, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, G.Adj x y := fun i j hij x hx y hy ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
    exact f.toHom.map_adj (show (completeEquipartiteGraph r (r * h)).Adj (i, a) (j, b) from hij)
  obtain ⟨S, σ, hsubS, hcardS, hordS⟩ := exists_ordered_subsets_of_finset_family hr A
  have hS_ge : ∀ i : Fin r, h ≤ #(S i) := fun i ↦ by
    have h1 := hcardS i
    rwa [hcardA i, Nat.mul_div_cancel_left h (by omega : 0 < r)] at h1
  obtain ⟨c, hc⟩ := intervalColorable_iff_exists_isMonotoneIntervalColoring.mp hcol
  let fiber : Fin r → Finset (Fin h) := fun t ↦ Finset.univ.filter (fun w : Fin h ↦ c w = t)
  have hfiber_le : ∀ t : Fin r, #(fiber t) ≤ #(S (σ.symm t)) := fun t ↦
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin h)).trans (hS_ge (σ.symm t))
  let g : Fin h → Fin n := fun w ↦
    (S (σ.symm (c w))).orderEmbOfFin rfl
      (Fin.castLE (hfiber_le (c w)) (((fiber (c w)).orderIsoOfFin rfl).symm
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩))
  have hg_mem : ∀ w : Fin h, g w ∈ S (σ.symm (c w)) := fun w ↦
    Finset.orderEmbOfFin_mem _ rfl _
  have hg_mono : StrictMono g := fun u v huv ↦ by
    rcases eq_or_lt_of_le (hc.1 (le_of_lt huv)) with hEq | hlt
    · have hlt_idx :
          (((fiber (c u)).orderIsoOfFin rfl).symm
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩ : ℕ) <
          (((fiber (c v)).orderIsoOfFin rfl).symm
            ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩ : ℕ) :=
        fiber_rank_lt c huv hEq
      have hsame : ∀ {a b : Fin r} (hab : a = b) (x : Fin #(S (σ.symm a))),
          (S (σ.symm a)).orderEmbOfFin rfl x =
            (S (σ.symm b)).orderEmbOfFin rfl ⟨x.val, hab ▸ x.isLt⟩ := by
        rintro a _ rfl _; rfl
      dsimp only [g]
      rw [hsame hEq _]
      exact ((S (σ.symm (c v))).orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr hlt_idx)
    · have hσ : σ (σ.symm (c u)) < σ (σ.symm (c v)) := by
        simpa only [Equiv.apply_symm_apply] using hlt
      exact hordS (σ.symm (c u)) (σ.symm (c v)) hσ (g u) (hg_mem u) (g v) (hg_mem v)
  refine ⟨OrderedCopy.ofStrictMono g hg_mono fun {u v} hadj ↦ ?_⟩
  exact hadjA _ _ (σ.symm.injective.ne (hc.2 hadj)) (g u) (hsubS _ (hg_mem u))
    (g v) (hsubS _ (hg_mem v))

/-- **Pach–Tardos ordered Erdős–Stone–Simonovits theorem (minimum-degree form).** For any ordered
graph `H` on `Fin h` with `2 ≤ H.intervalChromaticNumber` and any `η > 0`, every sufficiently large
ordered graph `G` on `Fin n` with minimum degree at least
`(1 - 1 / (χ_<(H) - 1) + η) * n` contains an ordered copy of `H`. -/
theorem exists_orderedCopy_of_minDegree_ge {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n₀ ≤ n →
      (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1) + η) * (n : ℝ) ≤ (G.minDegree : ℝ) →
      H ⊑ₒ G := by
  set r := H.intervalChromaticNumber
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    (eventually_completeEquipartiteGraph_isContained_of_minDegree hη (r - 1) (r * h))
  refine ⟨n₀, fun n G _ hn hδ ↦ ?_⟩
  have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hsub : completeEquipartiteGraph (r - 1 + 1) (r * h) ⊑ G :=
    hn₀ n hn (by rw [hr_cast]; exact hδ)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hsub
  exact isOrderedContained_of_completeEquipartiteGraph_isContained (by omega : 1 ≤ r)
    (intervalColorable_intervalChromaticNumber H) hsub

/-- **Pach–Tardos ordered Erdős–Stone–Simonovits theorem (edge-count form).** For any ordered graph
`H` on `Fin h` with `2 ≤ H.intervalChromaticNumber` and any `η > 0`, every sufficiently large
ordered graph `G` on `Fin n` with at least `e(T(n, χ_<(H) - 1)) + η * n ^ 2` edges contains an
ordered copy of `H`. -/
theorem exists_orderedCopy_of_card_edgeFinset_ge {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n₀ ≤ n →
      ((turanGraph n (H.intervalChromaticNumber - 1)).edgeFinset.card : ℝ) +
          η * (n : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
      H ⊑ₒ G := by
  set r := H.intervalChromaticNumber
  obtain ⟨n₀, hn₀⟩ := erdos_stone hχ (r * h) hη
  refine ⟨n₀, fun n G _ hn hE ↦ ?_⟩
  have hcard_fin : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hsub : completeEquipartiteGraph r (r * h) ⊑ G :=
    hn₀ G (by rw [hcard_fin]; exact hn) (by rw [hcard_fin]; exact hE)
  exact isOrderedContained_of_completeEquipartiteGraph_isContained (by omega : 1 ≤ r)
    (intervalColorable_intervalChromaticNumber H) hsub

end PachTardos

/-! ### 5. Concrete witnesses -/

section Witnesses

/-- Concrete witness: the monotone path `pathGraph 3` has interval chromatic number `3` (strictly
exceeding its ordinary chromatic number `2`), since `0 ~ 1 ~ 2` forces `c 0 < c 1 < c 2`. -/
theorem intervalChromaticNumber_pathGraph_three :
    (pathGraph 3).intervalChromaticNumber = 3 := by
  apply le_antisymm
  · exact (intervalChromaticNumber_le_card (pathGraph 3)).trans_eq (Fintype.card_fin 3)
  · rw [le_intervalChromaticNumber_iff]
    intro k hk
    obtain ⟨c, hc⟩ := intervalColorable_iff_exists_isMonotoneIntervalColoring.mp hk
    have hlt01 : c 0 < c 1 :=
      lt_of_le_of_ne (hc.1 (by decide : (0 : Fin 3) ≤ 1)) (hc.2 (by simp [pathGraph_adj]))
    have hlt12 : c 1 < c 2 :=
      lt_of_le_of_ne (hc.1 (by decide : (1 : Fin 3) ≤ 2)) (hc.2 (by simp [pathGraph_adj]))
    have h2lt : (c 2 : ℕ) < k := (c 2).isLt
    have h01' : (c 0 : ℕ) < (c 1 : ℕ) := hlt01
    have h12' : (c 1 : ℕ) < (c 2 : ℕ) := hlt12
    omega

/-- Concrete witness: `orderedCompleteMultipartite ![1, 2, 1]` has interval chromatic number `3`. -/
theorem intervalChromaticNumber_orderedCompleteMultipartite_121 :
    (orderedCompleteMultipartite (![1, 2, 1] : Fin 3 → ℕ)).intervalChromaticNumber = 3 :=
  intervalChromaticNumber_orderedCompleteMultipartite_of_pos fun i ↦ by fin_cases i <;> decide

/-- Concrete witness for the Bárány–Valtr order-separation lemma on two overlapping `4`-element
sets in `ℕ`: extracting strictly ordered subsets of size at least `4 / 2 = 2`. -/
theorem exists_ordered_subsets_finset_witness :
    let A : Fin 2 → Finset ℕ := ![{0, 2, 4, 6}, {1, 3, 5, 7}]
    ∃ (S : Fin 2 → Finset ℕ) (σ : Equiv.Perm (Fin 2)),
      (∀ i : Fin 2, S i ⊆ A i) ∧
      (∀ i : Fin 2, 2 ≤ #(S i)) ∧
      (∀ i j : Fin 2, σ i < σ j → ∀ x ∈ S i, ∀ y ∈ S j, x < y) := by
  intro A
  obtain ⟨S, σ, hsub, hcard, hord⟩ := exists_ordered_subsets_of_finset_family (by decide : 1 ≤ 2) A
  refine ⟨S, σ, hsub, fun i ↦ ?_, hord⟩
  have hi := hcard i
  fin_cases i <;> exact le_trans (by decide) hi

end Witnesses

end SimpleGraph
