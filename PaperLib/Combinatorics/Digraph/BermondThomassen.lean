module

public import PaperLib.Combinatorics.Digraph.CyclePacking

/-!
# The Bermond–Thomassen Conjecture and Out-Degree Cycle Thresholds

This module defines the canonical Bermond–Thomassen conjecture predicates in Lean with standard
axioms (`Digraph.BermondThomassenConjectureAt` and `Digraph.BermondThomassenConjecture`), the
cycle-packing minimum-outdegree threshold set `Digraph.cyclePackingThresholdSet` and threshold
function `Digraph.cyclePackingThreshold` (`f(k)`), extremal lower bounds via the loopless complete
digraph `K_{2k-1}^*`, unconditional base cases at `k = 0` and `k = 1`, conditional equivalences, and
witnesses at `k = 2`:

1. **Canonical Bermond–Thomassen conjecture predicates (`BermondThomassenConjectureAt`,
   `BermondThomassenConjecture`)**:
   universe-polymorphic `[Fintype V]` statements asserting that every finite loopless digraph `D`
   with `2 * k - 1 ≤ D.minOutDegree` admits `k` pairwise vertex-disjoint directed cycles
   (`D.HasCyclePacking k`), with `_def`/`_iff` unfolding, equivalence to the `Fin n` formulation,
   cycle-packing-number characterization, universe invariance `*_iff_zero`, and unconditional base
   cases `bermondThomassenConjectureAt_zero` and `bermondThomassenConjectureAt_one` (via
   `one_le_cyclePackingNum_of_minOutDegree_pos`).
2. **Cycle-packing outdegree threshold (`f(k)`) and extremal lower bound**:
   `cyclePackingThresholdSet k` (the set of `d : ℕ` forcing `D.HasCyclePacking k` in every finite
   loopless digraph with `d ≤ D.minOutDegree`) and `cyclePackingThreshold k := sInf ...`, exact
   evaluations `minOutDegree_loopless_top_fin` and `cyclePackingNum_loopless_top_fin`, the extremal
   sub-threshold construction `(⊤ : Digraph (Fin (2 * k - 1))).loopless` (`K_{2k-1}^*`) proving
   `2 * k - 1 ≤ cyclePackingThreshold k` whenever `(cyclePackingThresholdSet k).Nonempty`, exact
   values `cyclePackingThreshold_zero = 0` and `cyclePackingThreshold_one = 1`, conditional
   equivalences to `BermondThomassenConjecture`, and `k = 2` sharpness / active non-vacuity
   witnesses on `Fin 3` and `Fin 4`.

## Main declarations

- `Digraph.BermondThomassenConjectureAt`, `Digraph.bermondThomassenConjectureAt_iff_fin`,
  `Digraph.bermondThomassenConjectureAt_iff_cyclePackingNum`,
  `Digraph.bermondThomassenConjectureAt_iff_zero`, `Digraph.bermondThomassenConjectureAt_zero`,
  `Digraph.bermondThomassenConjectureAt_one`
- `Digraph.BermondThomassenConjecture`, `Digraph.bermondThomassenConjecture_iff_fin`,
  `Digraph.bermondThomassenConjecture_iff_zero`
- `Digraph.cyclePackingThresholdSet`, `Digraph.mem_cyclePackingThresholdSet_iff_fintype`,
  `Digraph.cyclePackingThresholdSet_mono_right`, `Digraph.cyclePackingThresholdSet_anti_left`,
  `Digraph.hasCyclePacking_of_mem_cyclePackingThresholdSet`
- `Digraph.minOutDegree_loopless_top`, `Digraph.minOutDegree_loopless_top_fin`,
  `Digraph.cyclePackingNum_loopless_top_fin`, `Digraph.exists_extremal_loopless_sub_threshold`,
  `Digraph.not_mem_cyclePackingThresholdSet_two_mul_sub_two`,
  `Digraph.two_mul_sub_one_le_of_mem_cyclePackingThresholdSet`,
  `Digraph.zero_mem_cyclePackingThresholdSet_zero`, `Digraph.one_mem_cyclePackingThresholdSet_one`
- `Digraph.cyclePackingThreshold`, `Digraph.cyclePackingThreshold_le_of_mem`,
  `Digraph.two_mul_sub_one_le_cyclePackingThreshold`,
  `Digraph.cyclePackingThreshold_mem_of_nonempty`,
  `Digraph.isLeast_cyclePackingThreshold_of_nonempty`,
  `Digraph.hasCyclePacking_of_cyclePackingThreshold_le`, `Digraph.cyclePackingThreshold_mono`,
  `Digraph.cyclePackingThreshold_zero`, `Digraph.cyclePackingThreshold_one`
- `Digraph.cyclePackingThreshold_eq_of_bermondThomassenConjecture`,
  `Digraph.cyclePackingNum_ge_of_bermondThomassenConjecture`,
  `Digraph.bermondThomassenConjectureAt_iff_cyclePackingThreshold_eq`,
  `Digraph.bermondThomassenConjecture_iff_cyclePackingThreshold_eq`
- `Digraph.not_hasCyclePacking_two_loopless_top_fin3`,
  `Digraph.hasCyclePacking_two_loopless_top_fin4`

## References

* Jørgen Bang-Jensen, Guanghui Wang, Yun Wang, *An asymptotic bound for the Bermond--Thomassen
  Conjecture*, arXiv:2610.11517 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Digraph

/-! ### Section 1: Canonical Bermond–Thomassen Conjecture Predicates -/

section Conjecture

private lemma forall_fintype_hasCyclePacking_iff_fin.{u} (d k : ℕ) :
    (∀ {V : Type u} [Fintype V] (D : Digraph V),
      D.IsLoopless → d ≤ D.minOutDegree → D.HasCyclePacking k) ↔
    ∀ (n : ℕ) (D : Digraph (Fin n)),
      D.IsLoopless → d ≤ D.minOutDegree → D.HasCyclePacking k := by
  refine ⟨fun h n D hloop hdeg ↦ ?_, fun h V _ D hloop hdeg ↦ ?_⟩
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let φ : D.Iso (D.mapEquiv e) := D.isoMapEquiv e
    exact φ.hasCyclePacking_iff.mpr
      (h (D.mapEquiv e) (φ.isLoopless_iff.mp hloop) (φ.minOutDegree_eq ▸ hdeg))
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    let φ : D.Iso (D.mapEquiv e) := D.isoMapEquiv e
    exact φ.hasCyclePacking_iff.mpr
      (h n (D.mapEquiv e) (φ.isLoopless_iff.mp hloop) (φ.minOutDegree_eq ▸ hdeg))

/-- The **Bermond–Thomassen Conjecture** at parameter `k : ℕ`: every finite loopless digraph `D`
with minimum outdegree at least `2 * k - 1` contains `k` pairwise vertex-disjoint directed cycles.
Proposed by J.-C. Bermond and C. Thomassen (1981), *Cycles in digraphs—A survey*, J. Graph
Theory 5, 1–43. -/
def BermondThomassenConjectureAt.{u} (k : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (D : Digraph V),
    D.IsLoopless → 2 * k - 1 ≤ D.minOutDegree → D.HasCyclePacking k

/-- Definitional unfolding of `Digraph.BermondThomassenConjectureAt`. -/
lemma bermondThomassenConjectureAt_def.{u} (k : ℕ) :
    BermondThomassenConjectureAt.{u} k =
      ∀ {V : Type u} [Fintype V] (D : Digraph V),
        D.IsLoopless → 2 * k - 1 ≤ D.minOutDegree → D.HasCyclePacking k := rfl

/-- Characterization of `Digraph.BermondThomassenConjectureAt`. -/
@[grind =] theorem bermondThomassenConjectureAt_iff.{u} {k : ℕ} :
    BermondThomassenConjectureAt.{u} k ↔
      ∀ {V : Type u} [Fintype V] (D : Digraph V),
        D.IsLoopless → 2 * k - 1 ≤ D.minOutDegree → D.HasCyclePacking k := .rfl

/-- `BermondThomassenConjectureAt.{u} k` is equivalent to its restriction to `Digraph (Fin n)`
for all `n : ℕ`. -/
theorem bermondThomassenConjectureAt_iff_fin.{u} {k : ℕ} :
    BermondThomassenConjectureAt.{u} k ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)),
        D.IsLoopless → 2 * k - 1 ≤ D.minOutDegree → D.HasCyclePacking k :=
  forall_fintype_hasCyclePacking_iff_fin.{u} (2 * k - 1) k

/-- Cycle-packing-number characterization of `Digraph.BermondThomassenConjectureAt`. -/
theorem bermondThomassenConjectureAt_iff_cyclePackingNum.{u} {k : ℕ} :
    BermondThomassenConjectureAt.{u} k ↔
      ∀ {V : Type u} [Fintype V] (D : Digraph V),
        D.IsLoopless → 2 * k - 1 ≤ D.minOutDegree → k ≤ D.cyclePackingNum := by
  rw [bermondThomassenConjectureAt_iff.{u}]
  refine forall_congr' fun V ↦ forall_congr' fun _ ↦ forall_congr' fun D ↦ ?_
  exact imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ hasCyclePacking_iff_le_cyclePackingNum

/-- `BermondThomassenConjectureAt` is independent of the vertex universe level `u`. -/
theorem bermondThomassenConjectureAt_iff_zero.{u} {k : ℕ} :
    BermondThomassenConjectureAt.{u} k ↔ BermondThomassenConjectureAt.{0} k :=
  bermondThomassenConjectureAt_iff_fin.{u}.trans bermondThomassenConjectureAt_iff_fin.{0}.symm

/-- Unconditional `k = 0` case of the Bermond–Thomassen conjecture: every digraph admits an empty
cycle packing. -/
@[simp] theorem bermondThomassenConjectureAt_zero.{u} : BermondThomassenConjectureAt.{u} 0 :=
  fun D _ _ ↦ D.hasCyclePacking_zero

/-- Unconditional `k = 1` case of the Bermond–Thomassen conjecture: every finite digraph with
minimum outdegree at least `1` contains a directed cycle. -/
@[simp] theorem bermondThomassenConjectureAt_one.{u} : BermondThomassenConjectureAt.{u} 1 :=
  fun D _ hdeg ↦ hasCyclePacking_iff_le_cyclePackingNum.mpr
    (one_le_cyclePackingNum_of_minOutDegree_pos (D := D) hdeg)

/-- The **Bermond–Thomassen Conjecture** (1981): for every `k ≥ 1`, every finite loopless digraph
with minimum outdegree at least `2 * k - 1` contains `k` pairwise vertex-disjoint directed cycles.
Proposed by J.-C. Bermond and C. Thomassen (1981), *Cycles in digraphs—A survey*, J. Graph
Theory 5, 1–43. -/
def BermondThomassenConjecture.{u} : Prop :=
  ∀ k : ℕ, 1 ≤ k → BermondThomassenConjectureAt.{u} k

/-- Definitional unfolding of `Digraph.BermondThomassenConjecture`. -/
lemma bermondThomassenConjecture_def.{u} :
    BermondThomassenConjecture.{u} =
      ∀ k : ℕ, 1 ≤ k → BermondThomassenConjectureAt.{u} k := rfl

/-- Characterization of `Digraph.BermondThomassenConjecture`. -/
@[grind =] theorem bermondThomassenConjecture_iff.{u} :
    BermondThomassenConjecture.{u} ↔
      ∀ k : ℕ, 1 ≤ k → BermondThomassenConjectureAt.{u} k := .rfl

/-- `BermondThomassenConjecture.{u}` is equivalent to its restriction to `Digraph (Fin n)` for
all `n : ℕ`. -/
theorem bermondThomassenConjecture_iff_fin.{u} :
    BermondThomassenConjecture.{u} ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ (n : ℕ) (D : Digraph (Fin n)),
        D.IsLoopless → 2 * k - 1 ≤ D.minOutDegree → D.HasCyclePacking k := by
  rw [bermondThomassenConjecture_iff.{u}]
  exact forall₂_congr fun _ _ ↦ bermondThomassenConjectureAt_iff_fin.{u}

/-- `BermondThomassenConjecture` is independent of the vertex universe level `u`. -/
theorem bermondThomassenConjecture_iff_zero.{u} :
    BermondThomassenConjecture.{u} ↔ BermondThomassenConjecture.{0} := by
  rw [bermondThomassenConjecture_iff.{u}, bermondThomassenConjecture_iff.{0}]
  exact forall₂_congr fun _ _ ↦ bermondThomassenConjectureAt_iff_zero.{u}

end Conjecture

/-! ### Section 2: Cycle-Packing Out-Degree Threshold and Extremal Lower Bound -/

section Threshold

/-- The set of outdegree bounds `d : ℕ` forcing `k` pairwise vertex-disjoint directed cycles in
every finite loopless digraph `D` on `Fin n` with `d ≤ D.minOutDegree`. -/
def cyclePackingThresholdSet (k : ℕ) : Set ℕ :=
  {d : ℕ | ∀ (n : ℕ) (D : Digraph (Fin n)),
    D.IsLoopless → d ≤ D.minOutDegree → D.HasCyclePacking k}

/-- Definitional unfolding of `Digraph.cyclePackingThresholdSet`. -/
lemma cyclePackingThresholdSet_def (k : ℕ) :
    cyclePackingThresholdSet k =
      {d : ℕ | ∀ (n : ℕ) (D : Digraph (Fin n)),
        D.IsLoopless → d ≤ D.minOutDegree → D.HasCyclePacking k} := rfl

/-- Membership characterization for `Digraph.cyclePackingThresholdSet`. -/
@[grind =] theorem mem_cyclePackingThresholdSet_iff {k d : ℕ} :
    d ∈ cyclePackingThresholdSet k ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)),
        D.IsLoopless → d ≤ D.minOutDegree → D.HasCyclePacking k := .rfl

/-- Membership in `cyclePackingThresholdSet k` is equivalent to the corresponding packing property
over arbitrary `[Fintype V]` vertex types in any universe. -/
theorem mem_cyclePackingThresholdSet_iff_fintype.{u} {k d : ℕ} :
    d ∈ cyclePackingThresholdSet k ↔
      ∀ {V : Type u} [Fintype V] (D : Digraph V),
        D.IsLoopless → d ≤ D.minOutDegree → D.HasCyclePacking k :=
  (forall_fintype_hasCyclePacking_iff_fin.{u} d k).symm

/-- `cyclePackingThresholdSet k` is upward closed in the degree threshold `d`. -/
theorem cyclePackingThresholdSet_mono_right {k d d' : ℕ} (hd : d ∈ cyclePackingThresholdSet k)
    (hdd' : d ≤ d') : d' ∈ cyclePackingThresholdSet k :=
  fun n D hloop hdeg ↦ hd n D hloop (hdd'.trans hdeg)

/-- `cyclePackingThresholdSet k` is antitone in the packing size `k`. -/
theorem cyclePackingThresholdSet_anti_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    cyclePackingThresholdSet k₂ ⊆ cyclePackingThresholdSet k₁ :=
  fun _ hd n D hloop hdeg ↦ (hd n D hloop hdeg).of_le hk

/-- Apply a threshold certificate `d ∈ cyclePackingThresholdSet k` to an arbitrary finite loopless
digraph `D : Digraph V`. -/
theorem hasCyclePacking_of_mem_cyclePackingThresholdSet {V : Type*} [Fintype V] {k d : ℕ}
    (hd : d ∈ cyclePackingThresholdSet k) {D : Digraph V} (hloop : D.IsLoopless)
    (hdeg : d ≤ D.minOutDegree) : D.HasCyclePacking k :=
  (mem_cyclePackingThresholdSet_iff_fintype.mp hd) D hloop hdeg

/-- Every finite loopless complete digraph `(⊤ : Digraph V).loopless` has minimum outdegree
`Fintype.card V - 1`. -/
theorem minOutDegree_loopless_top {V : Type*} [Fintype V] :
    ((⊤ : Digraph V).loopless).minOutDegree = Fintype.card V - 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [minOutDegree_def, Set.range_eq_empty_iff.mpr hV, Nat.sInf_empty, Fintype.card_eq_zero]
  · refine le_antisymm ?_ ?_
    · exact (minOutDegree_le _ (Classical.arbitrary V)).trans_eq (outDegree_loopless_top _)
    · exact le_minOutDegree_iff.mpr fun v ↦ (outDegree_loopless_top v).ge

/-- On `Fin n`, the loopless complete digraph `(⊤ : Digraph (Fin n)).loopless` has minimum
outdegree `n - 1` (equal to `0` at `n = 0`). -/
@[simp] theorem minOutDegree_loopless_top_fin (n : ℕ) :
    ((⊤ : Digraph (Fin n)).loopless).minOutDegree = n - 1 := by
  rw [minOutDegree_loopless_top, Fintype.card_fin]

/-- On `Fin n`, the loopless complete digraph `(⊤ : Digraph (Fin n)).loopless` has cycle packing
number `n / 2`, attained by `n / 2` vertex-disjoint directed `2`-cycles. -/
@[simp] theorem cyclePackingNum_loopless_top_fin (n : ℕ) :
    ((⊤ : Digraph (Fin n)).loopless).cyclePackingNum = n / 2 := by
  let D : Digraph (Fin n) := (⊤ : Digraph (Fin n)).loopless
  have hub : 2 * D.cyclePackingNum ≤ n := by
    simpa only [Fintype.card_fin] using
      two_mul_cyclePackingNum_le_card (D := D) (isLoopless_loopless ⊤)
  let pair : Fin (n / 2) → List (Fin n) := fun i ↦
    [⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩]
  have hcyc : ∀ i : Fin (n / 2), D.IsDirectedCycle (pair i) := fun i ↦ by
    have hne_idx : (⟨2 * i.val, by omega⟩ : Fin n) ≠ ⟨2 * i.val + 1, by omega⟩ := by
      intro hEq
      have hval := congrArg Fin.val hEq
      dsimp only at hval
      omega
    refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · simp [pair, hne_idx]
    · simp only [pair, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact (loopless_adj ⊤ _ _).mpr ⟨trivial, hne_idx⟩
    · simp only [pair, List.getLast_cons_cons, List.getLast_singleton, List.head_cons]
      exact (loopless_adj ⊤ _ _).mpr ⟨trivial, hne_idx.symm⟩
  let f : Fin (n / 2) → D.Cycle := fun i ↦ Cycle.mk (pair i) (hcyc i)
  have hpw : Pairwise (fun i j : Fin (n / 2) ↦ Disjoint (f i).verts (f j).verts) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro v hvi hvj
    simp only [f, pair, Cycle.mem_verts_mk, List.mem_cons, List.not_mem_nil, or_false] at hvi hvj
    have hval := Fin.val_ne_of_ne hij
    rcases hvi with rfl | rfl <;> rcases hvj with hEq | hEq <;>
      have hEq_val := congrArg Fin.val hEq <;> dsimp only at hEq_val <;> omega
  have hlb : n / 2 ≤ D.cyclePackingNum :=
    le_cyclePackingNum_of_hasCyclePacking (hasCyclePacking_iff_fin.mpr ⟨f, hpw⟩)
  change D.cyclePackingNum = n / 2
  omega

/-- **Extremal lower-bound construction** (`K_{2k-1}^*`): for `1 ≤ k`, the loopless complete
digraph on `2 * k - 1` vertices is loopless, has minimum outdegree `2 * k - 2`, has cycle packing
number `k - 1`, and therefore admits no `k`-cycle packing. -/
theorem exists_extremal_loopless_sub_threshold {k : ℕ} (hk : 1 ≤ k) :
    let D := (⊤ : Digraph (Fin (2 * k - 1))).loopless
    D.IsLoopless ∧ D.minOutDegree = 2 * k - 2 ∧ D.cyclePackingNum = k - 1 ∧
      ¬ D.HasCyclePacking k := by
  intro D
  refine ⟨isLoopless_loopless ⊤, ?_, ?_, ?_⟩
  · rw [minOutDegree_loopless_top_fin]; omega
  · rw [cyclePackingNum_loopless_top_fin]; omega
  · rw [← cyclePackingNum_lt_iff_not_hasCyclePacking, cyclePackingNum_loopless_top_fin]; omega

/-- For `1 ≤ k`, minimum outdegree `2 * k - 2` does not guarantee `k` disjoint directed cycles. -/
theorem not_mem_cyclePackingThresholdSet_two_mul_sub_two {k : ℕ} (hk : 1 ≤ k) :
    (2 * k - 2) ∉ cyclePackingThresholdSet k := by
  intro hd
  obtain ⟨hloop, hdeg, _, hno⟩ := exists_extremal_loopless_sub_threshold hk
  exact hno (hd (2 * k - 1) ((⊤ : Digraph (Fin (2 * k - 1))).loopless) hloop hdeg.ge)

/-- Every threshold `d ∈ cyclePackingThresholdSet k` for `1 ≤ k` satisfies `2 * k - 1 ≤ d`. -/
theorem two_mul_sub_one_le_of_mem_cyclePackingThresholdSet {k d : ℕ} (hk : 1 ≤ k)
    (hd : d ∈ cyclePackingThresholdSet k) : 2 * k - 1 ≤ d := by
  by_contra hlt
  have hle : d ≤ 2 * k - 2 := by omega
  exact not_mem_cyclePackingThresholdSet_two_mul_sub_two hk
    (cyclePackingThresholdSet_mono_right hd hle)

/-- `0` belongs to `cyclePackingThresholdSet 0`. -/
@[simp] theorem zero_mem_cyclePackingThresholdSet_zero : 0 ∈ cyclePackingThresholdSet 0 :=
  fun _ D _ _ ↦ D.hasCyclePacking_zero

/-- `1` belongs to `cyclePackingThresholdSet 1`. -/
@[simp] theorem one_mem_cyclePackingThresholdSet_one : 1 ∈ cyclePackingThresholdSet 1 :=
  fun _ D _ hdeg ↦ hasCyclePacking_iff_le_cyclePackingNum.mpr
    (one_le_cyclePackingNum_of_minOutDegree_pos (D := D) hdeg)

/-- The **cycle-packing outdegree threshold** `f(k)`: the least `d : ℕ` such that every finite
loopless digraph with `d ≤ D.minOutDegree` contains `k` pairwise vertex-disjoint directed cycles
(returning `0` by natural-number `sInf` convention when `cyclePackingThresholdSet k` is empty). -/
noncomputable def cyclePackingThreshold (k : ℕ) : ℕ :=
  sInf (cyclePackingThresholdSet k)

/-- Definitional unfolding of `Digraph.cyclePackingThreshold`. -/
lemma cyclePackingThreshold_def (k : ℕ) :
    cyclePackingThreshold k = sInf (cyclePackingThresholdSet k) := rfl

/-- Any certificate `d ∈ cyclePackingThresholdSet k` bounds `cyclePackingThreshold k` above. -/
theorem cyclePackingThreshold_le_of_mem {k d : ℕ} (hd : d ∈ cyclePackingThresholdSet k) :
    cyclePackingThreshold k ≤ d :=
  Nat.sInf_le hd

/-- For `1 ≤ k`, assuming `cyclePackingThresholdSet k` is nonempty (guarding against `sInf ∅ = 0`),
`2 * k - 1 ≤ cyclePackingThreshold k`. -/
theorem two_mul_sub_one_le_cyclePackingThreshold {k : ℕ} (hk : 1 ≤ k)
    (hnon : (cyclePackingThresholdSet k).Nonempty) :
    2 * k - 1 ≤ cyclePackingThreshold k :=
  two_mul_sub_one_le_of_mem_cyclePackingThresholdSet hk (Nat.sInf_mem hnon)

/-- Whenever `cyclePackingThresholdSet k` is nonempty, `cyclePackingThreshold k` belongs to
`cyclePackingThresholdSet k`. -/
theorem cyclePackingThreshold_mem_of_nonempty {k : ℕ}
    (hnon : (cyclePackingThresholdSet k).Nonempty) :
    cyclePackingThreshold k ∈ cyclePackingThresholdSet k :=
  Nat.sInf_mem hnon

/-- Whenever `cyclePackingThresholdSet k` is nonempty, `cyclePackingThreshold k` is the least
element of `cyclePackingThresholdSet k`. -/
theorem isLeast_cyclePackingThreshold_of_nonempty {k : ℕ}
    (hnon : (cyclePackingThresholdSet k).Nonempty) :
    IsLeast (cyclePackingThresholdSet k) (cyclePackingThreshold k) :=
  ⟨cyclePackingThreshold_mem_of_nonempty hnon, fun _ hd ↦ cyclePackingThreshold_le_of_mem hd⟩

/-- Whenever `cyclePackingThresholdSet k` is nonempty, every finite loopless digraph with
`cyclePackingThreshold k ≤ D.minOutDegree` admits a `k`-cycle packing. -/
theorem hasCyclePacking_of_cyclePackingThreshold_le {V : Type*} [Fintype V] {k : ℕ}
    (hnon : (cyclePackingThresholdSet k).Nonempty) {D : Digraph V} (hloop : D.IsLoopless)
    (hdeg : cyclePackingThreshold k ≤ D.minOutDegree) : D.HasCyclePacking k :=
  hasCyclePacking_of_mem_cyclePackingThresholdSet (cyclePackingThreshold_mem_of_nonempty hnon)
    hloop hdeg

/-- Monotonicity of `cyclePackingThreshold` in `k`, guarded by nonemptiness of the upper threshold
set. -/
theorem cyclePackingThreshold_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hnon : (cyclePackingThresholdSet k₂).Nonempty) :
    cyclePackingThreshold k₁ ≤ cyclePackingThreshold k₂ :=
  cyclePackingThreshold_le_of_mem
    (cyclePackingThresholdSet_anti_left hk (cyclePackingThreshold_mem_of_nonempty hnon))

/-- Exact threshold at `k = 0`: `cyclePackingThreshold 0 = 0`. -/
@[simp] theorem cyclePackingThreshold_zero : cyclePackingThreshold 0 = 0 :=
  Nat.eq_zero_of_le_zero (cyclePackingThreshold_le_of_mem zero_mem_cyclePackingThresholdSet_zero)

/-- Exact threshold at `k = 1`: `cyclePackingThreshold 1 = 1`. -/
@[simp] theorem cyclePackingThreshold_one : cyclePackingThreshold 1 = 1 :=
  le_antisymm (cyclePackingThreshold_le_of_mem one_mem_cyclePackingThresholdSet_one)
    (two_mul_sub_one_le_cyclePackingThreshold le_rfl ⟨1, one_mem_cyclePackingThresholdSet_one⟩)

/-- Conditional evaluation of `cyclePackingThreshold k` under `BermondThomassenConjecture.{0}`:
`cyclePackingThreshold k = 2 * k - 1` for all `k ≥ 1`. -/
theorem cyclePackingThreshold_eq_of_bermondThomassenConjecture
    (h : BermondThomassenConjecture.{0}) {k : ℕ} (hk : 1 ≤ k) :
    cyclePackingThreshold k = 2 * k - 1 := by
  have hmem : 2 * k - 1 ∈ cyclePackingThresholdSet k :=
    bermondThomassenConjectureAt_iff_fin.{0}.mp (h k hk)
  exact le_antisymm (cyclePackingThreshold_le_of_mem hmem)
    (two_mul_sub_one_le_cyclePackingThreshold hk ⟨2 * k - 1, hmem⟩)

/-- Conditional cycle-packing lower bound under `BermondThomassenConjecture.{0}` on any finite
loopless digraph `D : Digraph V` with `2 * k - 1 ≤ D.minOutDegree`. -/
theorem cyclePackingNum_ge_of_bermondThomassenConjecture
    (h : BermondThomassenConjecture.{0}) {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (hk : 1 ≤ k) (hdeg : 2 * k - 1 ≤ D.minOutDegree) :
    k ≤ D.cyclePackingNum :=
  le_cyclePackingNum_of_hasCyclePacking
    (bermondThomassenConjectureAt_iff_zero.mpr (h k hk) D hloop hdeg)

/-- Equivalence between `BermondThomassenConjectureAt.{u} k` and
`cyclePackingThreshold k = 2 * k - 1`. (At `k ≥ 2`, `2 * k - 1 > 0` excludes the vacuous
`sInf ∅ = 0` branch automatically.) -/
theorem bermondThomassenConjectureAt_iff_cyclePackingThreshold_eq.{u} {k : ℕ} :
    BermondThomassenConjectureAt.{u} k ↔ cyclePackingThreshold k = 2 * k - 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hmem : 2 * k - 1 ∈ cyclePackingThresholdSet k :=
        bermondThomassenConjectureAt_iff_fin.{u}.mp h
      exact le_antisymm (cyclePackingThreshold_le_of_mem hmem)
        (two_mul_sub_one_le_cyclePackingThreshold hk ⟨2 * k - 1, hmem⟩)
  · rcases lt_trichotomy k 1 with hk0 | rfl | hk2
    · obtain rfl : k = 0 := by omega
      exact bermondThomassenConjectureAt_zero.{u}
    · exact bermondThomassenConjectureAt_one.{u}
    · have hne0 : cyclePackingThreshold k ≠ 0 := by omega
      have hnon : (cyclePackingThresholdSet k).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [cyclePackingThreshold_def, hemp, Nat.sInf_empty] at hne0
        exact hne0 rfl
      have hmem : 2 * k - 1 ∈ cyclePackingThresholdSet k :=
        h ▸ cyclePackingThreshold_mem_of_nonempty hnon
      rw [bermondThomassenConjectureAt_iff_fin.{u}]
      exact mem_cyclePackingThresholdSet_iff.mp hmem

/-- Equivalence between `BermondThomassenConjecture.{u}` and the exact threshold formula
`∀ k ≥ 1, cyclePackingThreshold k = 2 * k - 1`. -/
theorem bermondThomassenConjecture_iff_cyclePackingThreshold_eq.{u} :
    BermondThomassenConjecture.{u} ↔ ∀ k : ℕ, 1 ≤ k → cyclePackingThreshold k = 2 * k - 1 := by
  rw [bermondThomassenConjecture_iff.{u}]
  exact forall₂_congr fun _ _ ↦ bermondThomassenConjectureAt_iff_cyclePackingThreshold_eq.{u}

end Threshold

/-! ### Section 3: Sharpness and Non-Vacuity Witnesses at `k = 2` -/

section Witnesses

/-- Sharpness witness for `k = 2`: on `Fin 3`, `(⊤ : Digraph (Fin 3)).loopless` is loopless and
has minimum outdegree `2 = 2 * 2 - 2`, yet admits no `2`-cycle packing. -/
theorem not_hasCyclePacking_two_loopless_top_fin3 :
    ((⊤ : Digraph (Fin 3)).loopless).IsLoopless ∧
      ((⊤ : Digraph (Fin 3)).loopless).minOutDegree = 2 ∧
      ¬ ((⊤ : Digraph (Fin 3)).loopless).HasCyclePacking 2 := by
  obtain ⟨hloop, hdeg, _, hno⟩ := exists_extremal_loopless_sub_threshold (k := 2) (by omega)
  exact ⟨hloop, hdeg, hno⟩

/-- Active non-vacuity witness for `k = 2`: on `Fin 4`, `(⊤ : Digraph (Fin 4)).loopless` is
loopless and has minimum outdegree `3 = 2 * 2 - 1` together with a `2`-cycle packing. -/
theorem hasCyclePacking_two_loopless_top_fin4 :
    ((⊤ : Digraph (Fin 4)).loopless).IsLoopless ∧
      ((⊤ : Digraph (Fin 4)).loopless).minOutDegree = 3 ∧
      ((⊤ : Digraph (Fin 4)).loopless).HasCyclePacking 2 := by
  refine ⟨isLoopless_loopless ⊤, minOutDegree_loopless_top_fin 4, ?_⟩
  rw [hasCyclePacking_iff_le_cyclePackingNum, cyclePackingNum_loopless_top_fin]

end Witnesses

end Digraph
