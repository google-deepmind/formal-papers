module

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Graph Burning Bounds, Tree Reduction, and Structural Bridges

This module develops upper and lower bounds, exact cycle evaluations, tree reduction, and
structural-class bridges for the burning number `SimpleGraph.burningNumber` on finite simple
graphs (`SimpleGraph V`):

1. **Well-burnability and the Burning Number Conjecture**:
   `SimpleGraph.IsWellBurnable` ($\beta(G) \le \lceil\sqrt{|V|}\rceil_+$), isomorphism and
   supergraph transfer, exact characterizations on $\bot$ (`card V ≤ 2`), $\top$, and `pathGraph`,
   and the canonical open conjecture `SimpleGraph.BurningNumberConjectureFor` /
   `SimpleGraph.BurningNumberConjecture` with its universe-polymorphic `Fintype` equivalence.
2. **Cycle graphs**: ball cardinality bound $|\Gamma_k(x)| \le 2k + 1$ in `cycleGraph n`,
   burned-set quadratic bound, and exact evaluation
   `(cycleGraph n).burningNumber = ⌈Real.sqrt (n : ℝ)⌉₊` via `SimpleGraph.pathGraph_le_cycleGraph`.
3. **Radius and diameter bounds**: on every connected finite simple graph `G`,
   $\lceil\sqrt{\mathrm{diam}(G) + 1}\rceil_+ \le \beta(G) \le \mathrm{rad}(G) + 1$
   (and $\beta(G) \le \mathrm{diam}(G) + 1$).
4. **Tree reduction theorem**: every connected finite simple graph `G` admits a spanning tree
   `T : G.SpanningTree` with `T.toSimpleGraph.burningNumber = G.burningNumber`, identifying
   `G.burningNumber` as the least burning number over `G.SpanningTree` and reducing
   `SimpleGraph.BurningNumberConjecture` to trees (`T.IsTree`).
5. **Hamiltonian, weighted-threshold-to-split, universal-vertex, and $\{P_4, C_4\}$-free bridges**:
   well-burnability of graphs admitting a Hamiltonian walk or cycle, the explicit midpoint split
   partition `weightedThresholdGraph.isSplitPartition` and `IsThresholdGraph` $C_5$-freeness
   (building on `ThresholdDecomposition` for `IsThresholdGraph.isSplit` and
   `{2K₂, C₄, P₄}`-freeness), `IsUniversal.burningNumber_eq_two` (`[Nontrivial V]`), existence of a
   universal vertex in finite connected `{P₄, C₄}`-free (and threshold) graphs, and `[Nontrivial]`
   witnesses.

## Main declarations

- `SimpleGraph.IsWellBurnable`, `SimpleGraph.BurningNumberConjectureFor`,
  `SimpleGraph.BurningNumberConjecture`, `SimpleGraph.burningNumberConjecture_iff_forall_fintype`
- `SimpleGraph.card_closedBallFinset_cycleGraph_le`,
  `SimpleGraph.card_burnedFinset_cycleGraph_le_sq`, `SimpleGraph.burningNumber_cycleGraph`,
  `SimpleGraph.isWellBurnable_cycleGraph`
- `SimpleGraph.Connected.burningNumber_le_radius_add_one`,
  `SimpleGraph.Connected.ceil_sqrt_diam_add_one_le_burningNumber`,
  `SimpleGraph.Connected.ceil_sqrt_diam_add_one_le_and_burningNumber_le_radius_add_one`
- `SimpleGraph.Connected.exists_spanningTree_burningNumber_eq`,
  `SimpleGraph.Connected.isLeast_spanningTree_burningNumber`,
  `SimpleGraph.Connected.burningNumber_eq_iInf_spanningTree`,
  `SimpleGraph.burningNumberConjecture_iff_forall_isTree`,
  `SimpleGraph.BurningNumberConjecture.burningNumber_le_burningNumber_pathGraph`
- `SimpleGraph.Walk.IsHamiltonian.isWellBurnable`, `SimpleGraph.IsHamiltonian.isWellBurnable`,
  `SimpleGraph.weightedThresholdGraph.isSplitPartition`,
  `SimpleGraph.weightedThresholdGraph.isSplit`,
  `SimpleGraph.IsThresholdGraph.isEmpty_cycleGraph_five_embedding`,
  `SimpleGraph.IsUniversal.burningNumber_eq_two`,
  `SimpleGraph.exists_isUniversal_of_connected_isEmpty_p4_c4`,
  `SimpleGraph.IsThresholdGraph.burningNumber_le_two`, `SimpleGraph.IsThresholdGraph.isWellBurnable`

## References

* Jean Guillaume, Tyriana Williams, *A Structural Approach to Burning Number*, arXiv:2606.04178
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section PrivateHelpers

private lemma ceil_sqrt_natCast_le_iff {n k : ℕ} : ⌈Real.sqrt (n : ℝ)⌉₊ ≤ k ↔ n ≤ k ^ 2 := by
  rw [Nat.ceil_le, Real.sqrt_le_iff]
  simp only [Nat.cast_nonneg, true_and]
  exact_mod_cast Iff.rfl

private lemma lt_ceil_sqrt_natCast_iff {n k : ℕ} : k < ⌈Real.sqrt (n : ℝ)⌉₊ ↔ k ^ 2 < n := by
  rw [← not_le, ceil_sqrt_natCast_le_iff, not_le]

private lemma le_ceil_sqrt_of_le_two {n : ℕ} (hn : n ≤ 2) : n ≤ ⌈Real.sqrt (n : ℝ)⌉₊ := by
  rcases le_or_gt n 1 with h1 | h2
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · obtain rfl : n = 1 := by omega
      simp
  · obtain rfl : n = 2 := by omega
    have hlt : 1 < ⌈Real.sqrt ((2 : ℕ) : ℝ)⌉₊ := lt_ceil_sqrt_natCast_iff.mpr (by decide)
    simpa using Nat.succ_le_of_lt hlt

private lemma ceil_sqrt_lt_of_three_le {n : ℕ} (hn : 3 ≤ n) : ⌈Real.sqrt (n : ℝ)⌉₊ < n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsq : m + 3 ≤ (m + 2) ^ 2 := by nlinarith
  have hle : ⌈Real.sqrt ((m + 3 : ℕ) : ℝ)⌉₊ ≤ m + 2 := ceil_sqrt_natCast_le_iff.mpr hsq
  omega

private lemma sum_range_two_mul_add_one (m : ℕ) : (∑ i ∈ Finset.range m, (2 * i + 1)) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_fin_two_mul_rev_add_one (m : ℕ) :
    (∑ k : Fin m, (2 * (m - 1 - k.val) + 1)) = m ^ 2 := by
  rw [← sum_range_two_mul_add_one m, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]; omega

end PrivateHelpers

/-! ### Well-Burnability and the Burning Number Conjecture -/

section WellBurnable

variable {V W : Type*}

/-- A finite simple graph `G : SimpleGraph V` is *well-burnable* if its burning number satisfies
$\beta(G) \le \lceil \sqrt{|V|} \rceil_+$. -/
@[expose] def IsWellBurnable [Fintype V] (G : SimpleGraph V) : Prop :=
  G.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊

/-- Definitional expansion of `SimpleGraph.IsWellBurnable`. -/
lemma isWellBurnable_def [Fintype V] (G : SimpleGraph V) :
    G.IsWellBurnable = (G.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊) := rfl

/-- Logical characterization of `SimpleGraph.IsWellBurnable`. -/
@[simp, grind =]
theorem isWellBurnable_iff [Fintype V] {G : SimpleGraph V} :
    G.IsWellBurnable ↔ G.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ := Iff.rfl

/-- Graph isomorphisms preserve well-burnability. -/
theorem Iso.isWellBurnable_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsWellBurnable ↔ H.IsWellBurnable := by
  simp only [SimpleGraph.isWellBurnable_iff, e.burningNumber_eq, e.card_eq]

/-- Adding edges to a well-burnable finite simple graph preserves well-burnability. -/
theorem IsWellBurnable.mono_graph [Fintype V] {G G' : SimpleGraph V} (h : G ≤ G')
    (hG : G.IsWellBurnable) : G'.IsWellBurnable :=
  (burningNumber_anti h).trans hG

/-- Every finite simple graph on at most `2` vertices is well-burnable. -/
theorem isWellBurnable_of_card_le_two [Fintype V] (G : SimpleGraph V) (hcard : Fintype.card V ≤ 2) :
    G.IsWellBurnable :=
  G.burningNumber_le_card.trans (le_ceil_sqrt_of_le_two hcard)

/-- The edgeless graph `⊥ : SimpleGraph V` is well-burnable if and only if `Fintype.card V ≤ 2`.
(Because `⌈Real.sqrt 2⌉₊ = 2` while `⌈Real.sqrt n⌉₊ < n` for all `n ≥ 3`.) -/
theorem isWellBurnable_bot_iff [Fintype V] :
    (⊥ : SimpleGraph V).IsWellBurnable ↔ Fintype.card V ≤ 2 := by
  rw [isWellBurnable_iff, burningNumber_bot]
  refine ⟨fun h ↦ ?_, le_ceil_sqrt_of_le_two⟩
  by_contra! hgt
  exact absurd h (ceil_sqrt_lt_of_three_le hgt).not_ge

/-- Every complete graph `⊤ : SimpleGraph V` on a finite vertex type is well-burnable. -/
theorem isWellBurnable_top [Fintype V] : (⊤ : SimpleGraph V).IsWellBurnable := by
  rcases le_or_gt (Fintype.card V) 2 with hle | hgt
  · exact isWellBurnable_of_card_le_two ⊤ hle
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    rw [isWellBurnable_iff, burningNumber_top_of_nontrivial]
    have hlt : 1 < ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ := lt_ceil_sqrt_natCast_iff.mpr (by omega)
    omega

/-- Every finite path graph `pathGraph n` is well-burnable. -/
theorem isWellBurnable_pathGraph (n : ℕ) : (pathGraph n).IsWellBurnable := by
  rw [isWellBurnable_iff, burningNumber_pathGraph, Fintype.card_fin]

/-- Fixed-order **Burning Number Conjecture** predicate: every connected simple graph on `Fin n`
is well-burnable. -/
@[expose] def BurningNumberConjectureFor (n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.Connected → G.IsWellBurnable

/-- Definitional expansion of `SimpleGraph.BurningNumberConjectureFor`. -/
lemma burningNumberConjectureFor_def (n : ℕ) :
    BurningNumberConjectureFor n =
      (∀ G : SimpleGraph (Fin n), G.Connected → G.IsWellBurnable) := rfl

/-- Logical characterization of `SimpleGraph.BurningNumberConjectureFor`. -/
@[grind =]
theorem burningNumberConjectureFor_iff {n : ℕ} :
    BurningNumberConjectureFor n ↔ ∀ G : SimpleGraph (Fin n), G.Connected → G.IsWellBurnable :=
  Iff.rfl

/-- Unconditional verification of `SimpleGraph.BurningNumberConjectureFor n` for `n ≤ 2`. -/
theorem burningNumberConjectureFor_of_le_two {n : ℕ} (hn : n ≤ 2) :
    BurningNumberConjectureFor n := fun G _ ↦
  isWellBurnable_of_card_le_two G (by simpa using hn)

/-- **Bonato–Janssen–Roshanbin Burning Number Conjecture (2016)**: every finite connected simple
graph `G` satisfies $\beta(G) \le \lceil\sqrt{|V(G)|}\rceil_+$. -/
@[expose] def BurningNumberConjecture : Prop :=
  ∀ n : ℕ, BurningNumberConjectureFor n

/-- Definitional expansion of `SimpleGraph.BurningNumberConjecture`. -/
lemma burningNumberConjecture_def :
    BurningNumberConjecture = (∀ n : ℕ, BurningNumberConjectureFor n) := rfl

/-- Logical characterization of `SimpleGraph.BurningNumberConjecture`. -/
@[grind =]
theorem burningNumberConjecture_iff :
    BurningNumberConjecture ↔ ∀ n : ℕ, BurningNumberConjectureFor n := Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.BurningNumberConjecture` across all
`[Fintype V]` vertex types in universe `u`. -/
theorem burningNumberConjecture_iff_forall_fintype.{u} :
    BurningNumberConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G.Connected → G.IsWellBurnable := by
  refine ⟨fun h V _ G hG ↦ ?_, fun h n G hG ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    exact iso.isWellBurnable_iff.mp
      (h (Fintype.card V) (G.comap e.symm) (iso.connected_iff.mpr hG))
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    exact iso.isWellBurnable_iff.mp
      (h (G.comap Equiv.ulift.{u}) (iso.connected_iff.mpr hG))

end WellBurnable

/-! ### Cycle Graphs -/

section CycleGraphs

private def finOfInt (n : ℕ) [NeZero n] (i : ℤ) : Fin n :=
  ⟨(i % (n : ℤ)).toNat, by
    have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
    have hnn := Int.emod_nonneg i hn.ne'
    have hlt := Int.emod_lt_of_pos i hn
    omega⟩

private lemma finOfInt_zero (n : ℕ) [NeZero n] : finOfInt n 0 = 0 := by
  ext; simp [finOfInt]

private lemma finOfInt_one (n : ℕ) [NeZero n] : finOfInt n 1 = 1 := by
  ext
  have hn : 0 < n := NeZero.pos n
  simp only [finOfInt, Fin.val_one']
  rcases Nat.eq_or_lt_of_le hn with h1 | hgt
  · subst h1; simp
  · have hmod : (1 : ℤ) % (n : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    simp [Nat.mod_eq_of_lt hgt]

private lemma finOfInt_add (n : ℕ) [NeZero n] (a b : ℤ) :
    finOfInt n (a + b) = finOfInt n a + finOfInt n b := by
  ext
  have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
  have ha0 : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a hn.ne'
  have hb0 : 0 ≤ b % (n : ℤ) := Int.emod_nonneg b hn.ne'
  have hab0 : 0 ≤ (a + b) % (n : ℤ) := Int.emod_nonneg (a + b) hn.ne'
  simp only [finOfInt, Fin.val_add]
  apply Int.natCast_inj.mp
  push_cast
  rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0, Int.toNat_of_nonneg hab0]
  exact Int.add_emod a b n

private lemma finOfInt_neg_one_add_one (n : ℕ) [NeZero n] : finOfInt n (-1) + 1 = 0 := by
  rw [← finOfInt_one n, ← finOfInt_add, neg_add_cancel, finOfInt_zero]

private lemma cycleGraph_walk_exists_int_offset {n : ℕ} [NeZero n] :
    ∀ {x y : Fin n} (w : (cycleGraph n).Walk x y),
      ∃ i : ℤ, |i| ≤ w.length ∧ y = x + finOfInt n i
  | x, _, .nil => ⟨0, by simp [finOfInt_zero]⟩
  | x, y, .cons hadj w' => by
    obtain ⟨i, hi_le, hy⟩ := cycleGraph_walk_exists_int_offset w'
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hstep | hstep
    · refine ⟨1 + i, ?_, ?_⟩
      · have hle : |1 + i| ≤ 1 + |i| := abs_add_le 1 i
        rw [Walk.length_cons]
        omega
      · rw [hy, hstep, finOfInt_add, finOfInt_one, add_assoc]
    · refine ⟨-1 + i, ?_, ?_⟩
      · have hle : |-1 + i| ≤ 1 + |i| := (abs_add_le (-1) i).trans (by simp)
        rw [Walk.length_cons]
        omega
      · rw [hy, hstep, finOfInt_add, ← add_assoc]
        have hzero : finOfInt n (-1) + 1 = 0 := finOfInt_neg_one_add_one n
        rw [add_assoc _ 1 (finOfInt n (-1)), add_comm 1 (finOfInt n (-1)), hzero, add_zero]

/-- Every closed metric ball of radius `k` in `SimpleGraph.cycleGraph n` has cardinality at most
`2 * k + 1`. -/
theorem card_closedBallFinset_cycleGraph_le (n : ℕ) (x : Fin n) (k : ℕ) :
    ((cycleGraph n).closedBallFinset x k).card ≤ 2 * k + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact x.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    let img : Finset (Fin n) := (Finset.Icc (-(k : ℤ)) (k : ℤ)).image fun i : ℤ ↦ x + finOfInt n i
    have hsub : (cycleGraph n).closedBallFinset x k ⊆ img := by
      intro y hy
      have hed : (cycleGraph n).edist x y ≤ k := mem_closedBallFinset.mp hy
      have hne : (cycleGraph n).edist x y ≠ ⊤ :=
        (lt_of_le_of_lt hed (ENat.natCast_lt_top k)).ne
      obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top hne
      have hw_le : w.length ≤ k := by
        rw [← ENat.natCast_le_natCast, hw]; exact hed
      obtain ⟨i, hi_abs, rfl⟩ := cycleGraph_walk_exists_int_offset w
      have hi_mem : i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
        rw [Finset.mem_Icc]
        have hi_le : |i| ≤ (k : ℤ) := hi_abs.trans (Int.ofNat_le.mpr hw_le)
        exact abs_le.mp hi_le
      exact Finset.mem_image_of_mem _ hi_mem
    have hcard_icc : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
      rw [Int.card_Icc]
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard_icc.le)

/-- Any sequence of `m` fire centers on `cycleGraph n` burns at most `m ^ 2` vertices. -/
theorem card_burnedFinset_cycleGraph_le_sq (n m : ℕ) (x : Fin m → Fin n) :
    ((cycleGraph n).burnedFinset m x).card ≤ m ^ 2 := by
  calc
    ((cycleGraph n).burnedFinset m x).card
      ≤ ∑ k : Fin m, ((cycleGraph n).closedBallFinset (x k) (m - 1 - k.val)).card :=
        card_burnedFinset_le_sum _ m x
    _ ≤ ∑ k : Fin m, (2 * (m - 1 - k.val) + 1) :=
        Finset.sum_le_sum fun k _ ↦ card_closedBallFinset_cycleGraph_le n (x k) _
    _ = m ^ 2 := sum_fin_two_mul_rev_add_one m

/-- Exact burning number of every cycle graph: `(cycleGraph n).burningNumber = ⌈Real.sqrt n⌉₊`. -/
@[simp]
theorem burningNumber_cycleGraph (n : ℕ) :
    (cycleGraph n).burningNumber = ⌈Real.sqrt (n : ℝ)⌉₊ := by
  refine le_antisymm ?_ ?_
  · exact (burningNumber_anti pathGraph_le_cycleGraph).trans_eq (burningNumber_pathGraph n)
  · rw [ceil_sqrt_natCast_le_iff]
    obtain ⟨x, hx⟩ := (cycleGraph n).exists_isBurningSeq_burningNumber
    have hcard : n = ((cycleGraph n).burnedFinset _ x).card := by
      rw [hx, Finset.card_univ, Fintype.card_fin]
    exact hcard.trans_le (card_burnedFinset_cycleGraph_le_sq n _ x)

/-- Integer-ceiling form of `SimpleGraph.burningNumber_cycleGraph`. -/
theorem coe_burningNumber_cycleGraph (n : ℕ) :
    ((cycleGraph n).burningNumber : ℤ) = ⌈Real.sqrt (n : ℝ)⌉ := by
  rw [burningNumber_cycleGraph, Int.natCast_ceil_eq_ceil (Real.sqrt_nonneg _)]

/-- Every cycle graph `cycleGraph n` is well-burnable. -/
theorem isWellBurnable_cycleGraph (n : ℕ) : (cycleGraph n).IsWellBurnable := by
  rw [isWellBurnable_iff, burningNumber_cycleGraph, Fintype.card_fin]

end CycleGraphs

/-! ### Radius and Diameter Burning Bounds -/

section RadiusAndDiameter

variable {V : Type*} {G : SimpleGraph V}

private lemma dist_getVert_le_sub (hG : G.Connected) {u v : V} (p : G.Walk u v) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ p.length → G.dist (p.getVert a) (p.getVert b) ≤ b - a := by
  intro a b hab hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ k ih =>
    have h1 : G.dist (p.getVert a) (p.getVert (a + k)) ≤ a + k - a := ih (by omega) (by omega)
    have h2 : G.Adj (p.getVert (a + k)) (p.getVert (a + k + 1)) := p.adj_getVert_succ (by omega)
    have h2d : G.dist (p.getVert (a + k)) (p.getVert (a + k + 1)) = 1 :=
      dist_eq_one_iff_adj.mpr h2
    have htri : G.dist (p.getVert a) (p.getVert (a + (k + 1))) ≤
        G.dist (p.getVert a) (p.getVert (a + k)) +
          G.dist (p.getVert (a + k)) (p.getVert (a + k + 1)) := hG.dist_triangle
    omega

private lemma dist_getVert_eq_sub_of_length_eq_dist (hG : G.Connected) {u v : V} (p : G.Walk u v)
    (hlen : p.length = G.dist u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) = b - a := by
  have h1 : G.dist u (p.getVert a) ≤ a := by
    simpa using dist_getVert_le_sub hG p (Nat.zero_le a) (hab.trans hb)
  have h2 : G.dist (p.getVert a) (p.getVert b) ≤ b - a := dist_getVert_le_sub hG p hab hb
  have h3 : G.dist (p.getVert b) v ≤ p.length - b := by
    simpa [Walk.getVert_length] using dist_getVert_le_sub hG p hb le_rfl
  have htri₁ : G.dist u v ≤ G.dist u (p.getVert b) + G.dist (p.getVert b) v := hG.dist_triangle
  have htri₂ : G.dist u (p.getVert b) ≤ G.dist u (p.getVert a) +
      G.dist (p.getVert a) (p.getVert b) := hG.dist_triangle
  omega

/-- Radius upper bound: on any connected finite simple graph `G`,
`G.burningNumber ≤ G.radius.toNat + 1`. -/
theorem Connected.burningNumber_le_radius_add_one [Fintype V] (hG : G.Connected) :
    G.burningNumber ≤ G.radius.toNat + 1 := by
  have hne : Nonempty V := hG.nonempty
  obtain ⟨u, hu⟩ := G.center_nonempty
  have hrad_ne : G.radius ≠ ⊤ := radius_ne_top_iff.mpr hG
  refine burningNumber_le_succ_of_forall_edist_le (x := u) (b := G.radius.toNat) fun y ↦ ?_
  calc
    G.edist u y ≤ G.eccent u := edist_le_eccent
    _ = G.radius := hu
    _ = (G.radius.toNat : ℕ∞) := (ENat.natCast_toNat hrad_ne).symm

/-- Diameter upper bound: on any connected finite simple graph `G`,
`G.burningNumber ≤ G.diam + 1`. -/
theorem Connected.burningNumber_le_diam_add_one [Fintype V] (hG : G.Connected) :
    G.burningNumber ≤ G.diam + 1 := by
  have hne : Nonempty V := hG.nonempty
  have hdiam_ne : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  have hrad_le : G.radius.toNat ≤ G.diam := ENat.toNat_le_of_le_natCast <|
    radius_le_ediam.trans_eq (ENat.natCast_toNat hdiam_ne).symm
  exact hG.burningNumber_le_radius_add_one.trans (Nat.add_le_add_right hrad_le 1)

/-- Diameter lower bound: on any connected finite simple graph `G`,
`⌈Real.sqrt ((G.diam + 1 : ℕ) : ℝ)⌉₊ ≤ G.burningNumber`. -/
theorem Connected.ceil_sqrt_diam_add_one_le_burningNumber [Fintype V] (hG : G.Connected) :
    ⌈Real.sqrt ((G.diam + 1 : ℕ) : ℝ)⌉₊ ≤ G.burningNumber := by
  classical
  have hne : Nonempty V := hG.nonempty
  rw [ceil_sqrt_natCast_le_iff]
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp_len⟩ := hG.exists_walk_length_eq_dist u v
  have hp_diam : p.length = G.diam := hp_len.trans huv
  obtain ⟨x, hx⟩ := G.exists_isBurningSeq_burningNumber
  let m := G.burningNumber
  let ballIdx (z : V) (r : ℕ) : Finset (Fin (p.length + 1)) :=
    Finset.univ.filter fun i ↦ p.getVert i.val ∈ G.closedBallFinset z r
  have hball_le : ∀ z r, (ballIdx z r).card ≤ 2 * r + 1 := fun z r ↦ by
    by_cases hS : (ballIdx z r).Nonempty
    · let i₀ := (ballIdx z r).min' hS
      have hi₀_mem : i₀ ∈ ballIdx z r := Finset.min'_mem _ hS
      have hi₀_dist : G.dist z (p.getVert i₀.val) ≤ r :=
        hG.mem_closedBallFinset_iff.mp (Finset.mem_filter.mp hi₀_mem).2
      let emb : Fin (p.length + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
      have hsub : (ballIdx z r).map emb ⊆ Finset.Icc i₀.val (i₀.val + 2 * r) := by
        intro a ha
        rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
        have hi_le : i₀ ≤ i := Finset.min'_le _ i hi
        have hi_dist : G.dist z (p.getVert i.val) ≤ r :=
          hG.mem_closedBallFinset_iff.mp (Finset.mem_filter.mp hi).2
        have hdiff : i.val - i₀.val = G.dist (p.getVert i₀.val) (p.getVert i.val) :=
          (dist_getVert_eq_sub_of_length_eq_dist hG p hp_len hi_le (by omega)).symm
        have htri : G.dist (p.getVert i₀.val) (p.getVert i.val) ≤
            G.dist (p.getVert i₀.val) z + G.dist z (p.getVert i.val) := hG.dist_triangle
        have hcomm : G.dist (p.getVert i₀.val) z = G.dist z (p.getVert i₀.val) := dist_comm
        change i.val ∈ Finset.Icc i₀.val (i₀.val + 2 * r)
        rw [Finset.mem_Icc]
        exact ⟨hi_le, by omega⟩
      calc
        (ballIdx z r).card = ((ballIdx z r).map emb).card := (Finset.card_map _).symm
        _ ≤ (Finset.Icc i₀.val (i₀.val + 2 * r)).card := Finset.card_le_card hsub
        _ = 2 * r + 1 := by rw [Nat.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
      exact Nat.zero_le _
  have hcov : (Finset.univ : Finset (Fin (p.length + 1))) ⊆
      Finset.univ.biUnion fun k : Fin m ↦ ballIdx (x k) (m - 1 - k.val) := by
    intro i _
    have hmem : p.getVert i.val ∈ G.burnedFinset m x := by
      rw [hx]; exact Finset.mem_univ _
    obtain ⟨k, hk⟩ := mem_burnedFinset_iff_exists_mem_closedBallFinset.mp hmem
    exact Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hk⟩⟩
  calc
    G.diam + 1 = (Finset.univ : Finset (Fin (p.length + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin, hp_diam]
    _ ≤ (Finset.univ.biUnion fun k : Fin m ↦ ballIdx (x k) (m - 1 - k.val)).card :=
      Finset.card_le_card hcov
    _ ≤ ∑ k : Fin m, (ballIdx (x k) (m - 1 - k.val)).card := Finset.card_biUnion_le
    _ ≤ ∑ k : Fin m, (2 * (m - 1 - k.val) + 1) :=
      Finset.sum_le_sum fun k _ ↦ hball_le (x k) _
    _ = G.burningNumber ^ 2 := sum_fin_two_mul_rev_add_one m

/-- Combined diameter lower bound and radius upper bound for connected finite simple graphs:
$\lceil\sqrt{\mathrm{diam}(G) + 1}\rceil_+ \le \beta(G) \le \mathrm{rad}(G) + 1$. -/
theorem Connected.ceil_sqrt_diam_add_one_le_and_burningNumber_le_radius_add_one
    [Fintype V] (hG : G.Connected) :
    ⌈Real.sqrt ((G.diam + 1 : ℕ) : ℝ)⌉₊ ≤ G.burningNumber ∧
      G.burningNumber ≤ G.radius.toNat + 1 :=
  ⟨hG.ceil_sqrt_diam_add_one_le_burningNumber, hG.burningNumber_le_radius_add_one⟩

end RadiusAndDiameter

/-! ### Tree Reduction Theorem -/

section TreeReduction

/-- **Tree Reduction Theorem** (Bonato–Janssen–Roshanbin): every connected finite simple graph `G`
contains a spanning tree `T : G.SpanningTree` having the exact same burning number as `G`. -/
theorem Connected.exists_spanningTree_burningNumber_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ T : G.SpanningTree, T.toSimpleGraph.burningNumber = G.burningNumber := by
  classical
  have hne : Nonempty V := hG.nonempty
  obtain ⟨x, hx⟩ := G.exists_isBurningSeq_burningNumber
  let m := G.burningNumber
  have hm_pos : 0 < m := G.burningNumber_pos
  let burnTime (v : V) : ℕ := sInf {t : ℕ | ∃ k : Fin m, k.val + G.dist (x k) v = t}
  have hbt_mem : ∀ v : V, ∃ k : Fin m, k.val + G.dist (x k) v = burnTime v := fun v ↦
    Nat.sInf_mem (s := {t : ℕ | ∃ k : Fin m, k.val + G.dist (x k) v = t})
      ⟨0 + G.dist (x ⟨0, hm_pos⟩) v, ⟨⟨0, hm_pos⟩, rfl⟩⟩
  have hbt_le : ∀ v : V, ∀ k : Fin m, burnTime v ≤ k.val + G.dist (x k) v := fun v k ↦
    Nat.sInf_le ⟨k, rfl⟩
  have hbt_lt_m : ∀ v : V, burnTime v ≤ m - 1 := fun v ↦ by
    obtain ⟨k, hk⟩ := hG.isBurningSeq_iff.mp hx v
    have hle := hbt_le v k
    omega
  have hbt_step : ∀ v : V, ¬ (∃ k : Fin m, v = x k ∧ burnTime v = k.val) →
      ∃ u : V, G.Adj u v ∧ burnTime u + 1 ≤ burnTime v := fun v hnot ↦ by
    obtain ⟨k, hk_eq⟩ := hbt_mem v
    have hne_kv : x k ≠ v := by
      intro heq
      apply hnot
      refine ⟨k, heq.symm, ?_⟩
      rw [← hk_eq, heq, dist_self, add_zero]
    obtain ⟨p, hp_len⟩ := hG.exists_walk_length_eq_dist (x k) v
    have hnp : ¬ p.Nil := Walk.not_nil_of_ne hne_kv
    have hp_pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hnp
    refine ⟨p.penultimate, p.adj_penultimate hnp, ?_⟩
    have hdrop_len : p.dropLast.length + 1 = p.length := by
      rw [← Walk.length_concat p.dropLast (p.adj_penultimate hnp), Walk.concat_dropLast]
    have hdist_u : G.dist (x k) p.penultimate ≤ p.dropLast.length := dist_le p.dropLast
    have hle_u := hbt_le p.penultimate k
    omega
  let parent : V → Option V := fun v ↦
    if h : ∃ k : Fin m, v = x k ∧ burnTime v = k.val then none else some (hbt_step v h).choose
  have hparent_spec : ∀ {v u : V}, parent v = some u →
      G.Adj u v ∧ burnTime u + 1 ≤ burnTime v := by
    intro v u hp
    dsimp only [parent] at hp
    split_ifs at hp with h
    obtain rfl : (hbt_step v h).choose = u := Option.some.inj hp
    exact (hbt_step v h).choose_spec
  let F : SimpleGraph V :=
    { Adj := fun u v ↦ parent u = some v ∨ parent v = some u
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun v h ↦ by
        rcases h with h | h <;> have hlt := (hparent_spec h).2 <;> omega⟩ }
  have hFG : F ≤ G := fun u v huv ↦ by
    rcases huv with h | h
    · exact (hparent_spec h).1.symm
    · exact (hparent_spec h).1
  have hF_acyc : F.IsAcyclic := by
    rw [isAcyclic_iff_forall_not_isCycle]
    intro v₀ c hc
    have hsupp_ne : c.support.toFinset.Nonempty := ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image c.support.toFinset burnTime hsupp_ne
    have hw_supp : w ∈ c.support := List.mem_toFinset.mp hw_mem
    let c' := c.rotate w hw_supp
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hw_supp).mpr hc
    have hpar_of_adj : ∀ z : V, F.Adj w z → z ∈ c.support → parent w = some z := fun z hadj hz ↦ by
      rcases hadj with h | h
      · exact h
      · exfalso
        have hlt := (hparent_spec h).2
        have hle := hw_max z (List.mem_toFinset.mpr hz)
        omega
    have hsnd_supp : c'.snd ∈ c.support := (Walk.mem_support_rotate_iff c w hw_supp).mp
      (c'.getVert_mem_support 1)
    have hpen_supp : c'.penultimate ∈ c.support := (Walk.mem_support_rotate_iff c w hw_supp).mp
      (c'.getVert_mem_support (c'.length - 1))
    have hsnd_par := hpar_of_adj c'.snd (c'.adj_snd hc'.not_nil) hsnd_supp
    have hpen_par := hpar_of_adj c'.penultimate (c'.adj_penultimate hc'.not_nil).symm hpen_supp
    have hsame : some c'.snd = some c'.penultimate := hsnd_par.symm.trans hpen_par
    exact hc'.snd_ne_penultimate (Option.some.inj hsame)
  have hwalk : ∀ t : ℕ, ∀ v : V, burnTime v = t →
      ∃ k : Fin m, ∃ p : F.Walk (x k) v, k.val + p.length ≤ burnTime v := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro v hvt
      by_cases hroot : ∃ k : Fin m, v = x k ∧ burnTime v = k.val
      · obtain ⟨k, rfl, hk⟩ := hroot
        exact ⟨k, Walk.nil, by simp [hk]⟩
      · set u := (hbt_step v hroot).choose
        have hp_eq : parent v = some u := by simp [parent, hroot, u]
        have hu_le : burnTime u + 1 ≤ burnTime v := (hbt_step v hroot).choose_spec.2
        have hadjF : F.Adj u v := Or.inr hp_eq
        obtain ⟨k, q, hq⟩ := ih (burnTime u) (by omega) u rfl
        refine ⟨k, q.concat hadjF, ?_⟩
        rw [Walk.length_concat]
        omega
  have hF_burn : F.IsBurningSeq m x := by
    rw [SimpleGraph.isBurningSeq_iff]
    intro v
    obtain ⟨k, p, hp⟩ := hwalk (burnTime v) v rfl
    have hbt := hbt_lt_m v
    exact ⟨k, p.edist_le.trans (Nat.cast_le.mpr (by omega))⟩
  obtain ⟨T', hFT', hT'G, hT'tree⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hFG hF_acyc
  refine ⟨⟨T', hT'G, hT'tree⟩, le_antisymm ?_ (burningNumber_anti hT'G)⟩
  exact burningNumber_le_of_isBurningSeq (hF_burn.mono_graph hFT')

/-- On any connected finite simple graph `G`, `G.burningNumber` is the minimum of
`T.toSimpleGraph.burningNumber` over all spanning trees `T : G.SpanningTree`. -/
theorem Connected.isLeast_spanningTree_burningNumber {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    IsLeast {k : ℕ | ∃ T : G.SpanningTree, T.toSimpleGraph.burningNumber = k} G.burningNumber := by
  obtain ⟨T₀, hT₀⟩ := hG.exists_spanningTree_burningNumber_eq
  refine ⟨⟨T₀, hT₀⟩, ?_⟩
  rintro k ⟨T, rfl⟩
  exact burningNumber_anti T.le

/-- Infimum characterization: on any connected finite simple graph `G`,
`G.burningNumber = ⨅ T : G.SpanningTree, T.toSimpleGraph.burningNumber`. -/
theorem Connected.burningNumber_eq_iInf_spanningTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.burningNumber = ⨅ T : G.SpanningTree, T.toSimpleGraph.burningNumber := by
  have hl := hG.isLeast_spanningTree_burningNumber
  have hrange : Set.range (fun T : G.SpanningTree ↦ T.toSimpleGraph.burningNumber) =
      {k : ℕ | ∃ T : G.SpanningTree, T.toSimpleGraph.burningNumber = k} := rfl
  rw [iInf, hrange]
  exact hl.csInf_eq.symm

/-- **Tree Reduction of the Burning Number Conjecture**: `SimpleGraph.BurningNumberConjecture` holds
for all finite connected graphs if and only if every tree on `Fin n` is well-burnable. -/
theorem burningNumberConjecture_iff_forall_isTree :
    BurningNumberConjecture ↔
      ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → T.IsWellBurnable := by
  refine ⟨fun h n T hT ↦ h n T hT.connected, fun h n G hG ↦ ?_⟩
  obtain ⟨T, hTeq⟩ := hG.exists_spanningTree_burningNumber_eq
  have hTwb := h n T.toSimpleGraph T.isTree
  rw [isWellBurnable_iff, hTeq] at hTwb
  exact hTwb

/-- Conditional elimination of `SimpleGraph.BurningNumberConjecture`: assuming the conjecture,
every finite connected graph `G : SimpleGraph V` is well-burnable. -/
theorem BurningNumberConjecture.isWellBurnable.{u} (h : BurningNumberConjecture)
    {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) : G.IsWellBurnable :=
  burningNumberConjecture_iff_forall_fintype.{u}.mp h G hG

/-- Conditional path comparison: assuming `SimpleGraph.BurningNumberConjecture`, every finite
connected graph `G : SimpleGraph V` satisfies
`G.burningNumber ≤ (pathGraph (Fintype.card V)).burningNumber`. -/
theorem BurningNumberConjecture.burningNumber_le_burningNumber_pathGraph.{u}
    (h : BurningNumberConjecture) {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.burningNumber ≤ (pathGraph (Fintype.card V)).burningNumber := by
  rw [burningNumber_pathGraph]
  exact h.isWellBurnable hG

end TreeReduction

/-! ### Hamiltonian Graphs, Threshold-to-Split Graphs, and Universal Vertices -/

section HamiltonianAndThreshold

variable {V : Type*}

/-- Every finite graph admitting a Hamiltonian walk is well-burnable. -/
theorem Walk.IsHamiltonian.isWellBurnable [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) : G.IsWellBurnable := by
  have hlen : p.support.length = Fintype.card V := hp.length_support
  let e : Fin (Fintype.card V) ≃ V := (finCongr hlen.symm).trans hp.getVertEquiv
  have hle : pathGraph (Fintype.card V) ≤ G.comap e := by
    intro i j hij
    rw [comap_adj]
    have hcard : p.length + 1 = Fintype.card V := by rw [← p.length_support, hlen]
    rcases pathGraph_adj.mp hij with hstep | hstep
    · have hi_lt : i.val < p.length := by omega
      simpa [e, hstep] using p.adj_getVert_succ hi_lt
    · have hj_lt : j.val < p.length := by omega
      simpa [e, hstep] using (p.adj_getVert_succ hj_lt).symm
  have hbn : G.burningNumber ≤ (pathGraph (Fintype.card V)).burningNumber := by
    calc
      G.burningNumber = (G.comap e).burningNumber := (burningNumber_comap_equiv e G).symm
      _ ≤ (pathGraph (Fintype.card V)).burningNumber := burningNumber_anti hle
  rw [isWellBurnable_iff]
  exact hbn.trans_eq (burningNumber_pathGraph (Fintype.card V))

/-- Every finite Hamiltonian simple graph is well-burnable. -/
theorem IsHamiltonian.isWellBurnable [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsHamiltonian) : G.IsWellBurnable := by
  by_cases hcard : Fintype.card V = 1
  · exact isWellBurnable_of_card_le_two G (by omega)
  · obtain ⟨_, p, hp⟩ := hG hcard
    exact hp.isHamiltonian_dropLast.isWellBurnable

/-- Every weighted threshold graph `weightedThresholdGraph w t` over a linearly ordered field-like
midpoint `t / 2` (specifically over `ℝ`) admits the canonical split partition
`({v | t / 2 < w v}, {v | w v ≤ t / 2})`. -/
theorem weightedThresholdGraph.isSplitPartition (w : V → ℝ) (t : ℝ) :
    (weightedThresholdGraph w t).IsSplitPartition {v | t / 2 < w v} {v | w v ≤ t / 2} := by
  rw [isSplitPartition_iff]
  refine ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦
      not_lt_of_ge (Set.mem_ofPred_eq.mp h2) (Set.mem_ofPred_eq.mp h1), ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact lt_or_ge (t / 2) (w v)
  · intro u hu v hv hne
    rw [weightedThresholdGraph_adj]
    exact ⟨hne, by linarith [Set.mem_ofPred_eq.mp hu, Set.mem_ofPred_eq.mp hv]⟩
  · intro u hu v hv _ hadj
    rw [weightedThresholdGraph_adj] at hadj
    linarith [Set.mem_ofPred_eq.mp hu, Set.mem_ofPred_eq.mp hv, hadj.2]

/-- Every real-weighted threshold graph is a split graph. -/
theorem weightedThresholdGraph.isSplit (w : V → ℝ) (t : ℝ) :
    (weightedThresholdGraph w t).IsSplit :=
  ⟨{v | t / 2 < w v}, {v | w v ≤ t / 2}, weightedThresholdGraph.isSplitPartition w t⟩

/-- No threshold graph contains `cycleGraph 5` as an induced subgraph. -/
theorem IsThresholdGraph.isEmpty_cycleGraph_five_embedding {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) : IsEmpty (cycleGraph 5 ↪g G) :=
  hG.isSplit.isEmpty_cycleGraph_five_embedding

end HamiltonianAndThreshold

/-! ### Universal Vertices and `{P₄, C₄}`-Free Connected Graphs -/

section UniversalAndForbidden

variable {V : Type*}

/-- Any finite simple graph possessing a universal vertex has burning number at most `2`. -/
theorem IsUniversal.burningNumber_le_two [Fintype V] {G : SimpleGraph V} {v : V}
    (hv : G.IsUniversal v) : G.burningNumber ≤ 2 := by
  refine burningNumber_le_succ_of_forall_edist_le (x := v) (b := 1) fun y ↦ ?_
  by_cases hvy : v = y
  · subst hvy; simp
  · simp [edist_eq_one_iff_adj.mpr (hv hvy)]

/-- Any nontrivial finite simple graph possessing a universal vertex has burning number `2`. -/
theorem IsUniversal.burningNumber_eq_two [Fintype V] [Nontrivial V] {G : SimpleGraph V} {v : V}
    (hv : G.IsUniversal v) : G.burningNumber = 2 :=
  le_antisymm hv.burningNumber_le_two (two_le_burningNumber G)

/-- Any finite simple graph possessing a universal vertex is well-burnable. -/
theorem IsUniversal.isWellBurnable [Fintype V] {G : SimpleGraph V} {v : V}
    (hv : G.IsUniversal v) : G.IsWellBurnable := by
  rcases le_or_gt (Fintype.card V) 2 with hle | hgt
  · exact isWellBurnable_of_card_le_two G hle
  · have hlt : 1 < ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ := lt_ceil_sqrt_natCast_iff.mpr (by omega)
    rw [isWellBurnable_iff]
    exact hv.burningNumber_le_two.trans (by omega)

private def mkEmbeddingFour {H : SimpleGraph (Fin 4)} [DecidableRel H.Adj] {G : SimpleGraph V}
    (fn : Fin 4 → V) (hinj : ∀ i j : Fin 4, fn i = fn j → i = j)
    (hrel : ∀ i j : Fin 4, (H.Adj i j → G.Adj (fn i) (fn j)) ∧
      (¬ H.Adj i j → ¬ G.Adj (fn i) (fn j))) : H ↪g G where
  toFun := fn
  inj' := hinj
  map_rel_iff' {i j} := by
    by_cases h : H.Adj i j
    · exact iff_of_true ((hrel i j).1 h) h
    · exact iff_of_false ((hrel i j).2 h) h

private def pathFourEmbeddingOfEdges {G : SimpleGraph V} {v₀ v₁ v₂ v₃ : V}
    (hne02 : v₀ ≠ v₂) (hne03 : v₀ ≠ v₃) (hne13 : v₁ ≠ v₃)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃) (h13 : ¬ G.Adj v₁ v₃) :
    pathGraph 4 ↪g G :=
  let fn : Fin 4 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  mkEmbeddingFour fn
    (fun i j heq ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [fn] at heq <;>
        first | rfl | exact absurd heq (by first
          | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
          | exact h23.ne | exact h23.ne.symm | exact hne02 | exact hne02.symm
          | exact hne03 | exact hne03.symm | exact hne13 | exact hne13.symm))
    (fun i j ↦ by
      have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm
      have h20 : ¬ G.Adj v₂ v₀ := fun h ↦ h02 h.symm
      have h30 : ¬ G.Adj v₃ v₀ := fun h ↦ h03 h.symm
      have h31 : ¬ G.Adj v₃ v₁ := fun h ↦ h13 h.symm
      have h00 := G.loopless.irrefl v₀; have h11 := G.loopless.irrefl v₁
      have h22 := G.loopless.irrefl v₂; have h33 := G.loopless.irrefl v₃
      fin_cases i <;> fin_cases j <;> dsimp [fn] <;>
        first
          | exact ⟨fun _ ↦ by assumption, fun h ↦ absurd (by decide) h⟩
          | exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by assumption⟩)

private def cycleFourEmbeddingOfEdges {G : SimpleGraph V} {v₀ v₁ v₂ v₃ : V}
    (hne02 : v₀ ≠ v₂) (hne13 : v₁ ≠ v₃)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀)
    (h02 : ¬ G.Adj v₀ v₂) (h13 : ¬ G.Adj v₁ v₃) :
    cycleGraph 4 ↪g G :=
  let fn : Fin 4 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  mkEmbeddingFour fn
    (fun i j heq ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [fn] at heq <;>
        first | rfl | exact absurd heq (by first
          | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
          | exact h23.ne | exact h23.ne.symm | exact h30.ne | exact h30.ne.symm
          | exact hne02 | exact hne02.symm | exact hne13 | exact hne13.symm))
    (fun i j ↦ by
      have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm; have h03 := h30.symm
      have h20 : ¬ G.Adj v₂ v₀ := fun h ↦ h02 h.symm
      have h31 : ¬ G.Adj v₃ v₁ := fun h ↦ h13 h.symm
      have h00 := G.loopless.irrefl v₀; have h11 := G.loopless.irrefl v₁
      have h22 := G.loopless.irrefl v₂; have h33 := G.loopless.irrefl v₃
      fin_cases i <;> fin_cases j <;> dsimp [fn] <;>
        first
          | exact ⟨fun _ ↦ by assumption, fun h ↦ absurd (by decide) h⟩
          | exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by assumption⟩)

/-- Every finite connected `{P₄, C₄}`-free simple graph admits a universal vertex (which in
particular maximizes vertex degree). -/
theorem exists_isUniversal_of_connected_isEmpty_p4_c4 [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hP4 : IsEmpty (pathGraph 4 ↪g G))
    (hC4 : IsEmpty (cycleGraph 4 ↪g G)) : ∃ v : V, G.IsUniversal v := by
  cases nonempty_fintype V
  classical
  have hne : Nonempty V := hconn.nonempty
  obtain ⟨v, -, hv_max⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun z ↦ G.degree z)
    Finset.univ_nonempty
  refine ⟨v, ?_⟩
  by_contra hnot
  simp only [IsUniversal, not_forall] at hnot
  obtain ⟨w₀, hne_vw₀, hnadj_vw₀⟩ := hnot
  have hlt_dist : 1 < G.dist v w₀ := hconn.one_lt_dist_of_ne_of_not_adj hne_vw₀ hnadj_vw₀
  obtain ⟨p, hp_len⟩ := hconn.exists_walk_length_eq_dist v w₀
  let u := p.getVert 1
  let w := p.getVert 2
  have hvu : G.Adj v u := by
    simpa [u] using p.adj_getVert_succ (i := 0) (by omega)
  have huw : G.Adj u w := p.adj_getVert_succ (i := 1) (by omega)
  have hne_vw : v ≠ w := by
    intro heq
    have hdrop : G.dist v w₀ ≤ (p.drop 2).length := by
      simpa [w, heq] using dist_le (p.drop 2)
    rw [Walk.drop_length] at hdrop
    omega
  have hnvw : ¬ G.Adj v w := by
    intro hadj
    have hcons : G.dist v w₀ ≤ (Walk.cons hadj (p.drop 2)).length := dist_le _
    rw [Walk.length_cons, Walk.drop_length] at hcons
    omega
  let A := (G.neighborFinset v).erase u
  let B := (G.neighborFinset u).erase v
  have hnot_sub : ¬ (A ⊆ B.erase w) := by
    intro hsub
    have hu_in : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hvu
    have hv_in : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr hvu.symm
    have hw_inB : w ∈ B := Finset.mem_erase.mpr ⟨hne_vw.symm, (mem_neighborFinset G u w).mpr huw⟩
    have hw_notA : w ∉ A := fun h ↦ hnvw ((mem_neighborFinset G v w).mp (Finset.mem_of_mem_erase h))
    have hsub_ins : insert w A ⊆ B := Finset.insert_subset_iff.mpr ⟨hw_inB,
      hsub.trans (Finset.erase_subset w B)⟩
    have hcard_ins : (insert w A).card = G.degree v := by
      rw [Finset.card_insert_of_notMem hw_notA, Finset.card_erase_of_mem hu_in,
        card_neighborFinset_eq_degree]
      have hpos : 0 < G.degree v := Finset.card_pos.mpr ⟨u, hu_in⟩
      omega
    have hcard_B : B.card = G.degree u - 1 := by
      rw [Finset.card_erase_of_mem hv_in, card_neighborFinset_eq_degree]
    have hdeg_pos : 0 < G.degree u := Finset.card_pos.mpr ⟨v, hv_in⟩
    have hle_AB : (insert w A).card ≤ B.card := Finset.card_le_card hsub_ins
    have hdeg_uv := hv_max u (Finset.mem_univ u)
    omega
  obtain ⟨x, hxA, hx_not⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨hx_ne_u, hxv_mem⟩ := Finset.mem_erase.mp hxA
  have hvx : G.Adj v x := (mem_neighborFinset G v x).mp hxv_mem
  have hne_xw : x ≠ w := fun heq ↦ hnvw (heq ▸ hvx)
  have hnxu : ¬ G.Adj x u := fun hadj ↦ hx_not <|
    Finset.mem_erase.mpr ⟨hne_xw, Finset.mem_erase.mpr ⟨hvx.ne',
      (mem_neighborFinset G u x).mpr hadj.symm⟩⟩
  by_cases hxw : G.Adj x w
  · exact hC4.false (cycleFourEmbeddingOfEdges hx_ne_u hne_vw hvx.symm hvu huw hxw.symm hnxu hnvw)
  · exact hP4.false (pathFourEmbeddingOfEdges hx_ne_u hne_xw hne_vw
      hvx.symm hvu huw hnxu hxw hnvw)

/-- Every connected finite `{P₄, C₄}`-free graph has burning number at most `2`. -/
theorem Connected.burningNumber_le_two_of_isEmpty_p4_c4 [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hP4 : IsEmpty (pathGraph 4 ↪g G))
    (hC4 : IsEmpty (cycleGraph 4 ↪g G)) : G.burningNumber ≤ 2 :=
  let ⟨_, hv⟩ := exists_isUniversal_of_connected_isEmpty_p4_c4 hconn hP4 hC4
  hv.burningNumber_le_two

/-- Every connected finite `{P₄, C₄}`-free graph is well-burnable. -/
theorem Connected.isWellBurnable_of_isEmpty_p4_c4 [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hP4 : IsEmpty (pathGraph 4 ↪g G))
    (hC4 : IsEmpty (cycleGraph 4 ↪g G)) : G.IsWellBurnable :=
  let ⟨_, hv⟩ := exists_isUniversal_of_connected_isEmpty_p4_c4 hconn hP4 hC4
  hv.isWellBurnable

/-- Every connected finite threshold graph possesses a universal vertex. -/
theorem IsThresholdGraph.exists_isUniversal [Finite V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) (hconn : G.Connected) : ∃ v : V, G.IsUniversal v :=
  exists_isUniversal_of_connected_isEmpty_p4_c4 hconn
    hG.isEmpty_pathGraph_four_embedding hG.isEmpty_cycleGraph_four_embedding

/-- Every connected finite threshold graph has burning number at most `2`. -/
theorem IsThresholdGraph.burningNumber_le_two [Fintype V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) (hconn : G.Connected) : G.burningNumber ≤ 2 :=
  (hG.exists_isUniversal hconn).choose_spec.burningNumber_le_two

/-- Every connected finite threshold graph is well-burnable. -/
theorem IsThresholdGraph.isWellBurnable [Fintype V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) (hconn : G.Connected) : G.IsWellBurnable :=
  (hG.exists_isUniversal hconn).choose_spec.isWellBurnable

end UniversalAndForbidden

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Exact burning number of the `5`-cycle: `(cycleGraph 5).burningNumber = 3`. -/
theorem burningNumber_cycleGraph_five : (cycleGraph 5).burningNumber = 3 := by
  rw [burningNumber_cycleGraph]
  exact le_antisymm (ceil_sqrt_natCast_le_iff.mpr (by decide))
    (lt_ceil_sqrt_natCast_iff.mpr (by decide))

/-- The complete graph `⊤` on `Fin 4` is well-burnable (`2 ≤ 2`). -/
theorem isWellBurnable_top_fin_four : (⊤ : SimpleGraph (Fin 4)).IsWellBurnable :=
  isWellBurnable_top

/-- Boundary witness for `SimpleGraph.isWellBurnable_bot_iff`: `emptyGraph (Fin 2)` is
well-burnable (`2 = ⌈√2⌉₊`). -/
theorem isWellBurnable_emptyGraph_two : (emptyGraph (Fin 2)).IsWellBurnable :=
  isWellBurnable_bot_iff.mpr (by decide)

/-- Negative witness showing connectedness cannot be omitted from the Burning Number Conjecture
(and sharpness of `≤ 2` in `SimpleGraph.isWellBurnable_bot_iff`): `emptyGraph (Fin 3)` is not
well-burnable (`3 > 2 = ⌈√3⌉₊`). -/
theorem not_isWellBurnable_emptyGraph_three : ¬ (emptyGraph (Fin 3)).IsWellBurnable := by
  rw [emptyGraph_eq_bot, isWellBurnable_bot_iff, Fintype.card_fin]
  decide

/-- Positive `[Nontrivial]` witness: `diamondGraph` on `Fin 4` admits universal vertex `1`. -/
theorem exists_isUniversal_diamondGraph : ∃ v : Fin 4, diamondGraph.IsUniversal v := by
  refine ⟨1, fun w hne ↦ ?_⟩
  rw [diamondGraph_adj]
  fin_cases w <;> simp_all

/-- Exact burning number of `diamondGraph` on `Fin 4`: `diamondGraph.burningNumber = 2`. -/
theorem burningNumber_diamondGraph : diamondGraph.burningNumber = 2 :=
  exists_isUniversal_diamondGraph.choose_spec.burningNumber_eq_two

/-- `diamondGraph` on `Fin 4` is well-burnable. -/
theorem isWellBurnable_diamondGraph : diamondGraph.IsWellBurnable :=
  exists_isUniversal_diamondGraph.choose_spec.isWellBurnable

/-- `pathGraph 4` is `C₄`-free (witnessing necessity of `IsEmpty (pathGraph 4 ↪g G)` in
`SimpleGraph.exists_isUniversal_of_connected_isEmpty_p4_c4`). -/
theorem isEmpty_cycleGraph_four_embedding_pathGraph_four : IsEmpty (cycleGraph 4 ↪g pathGraph 4) :=
  (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp (isAcyclic_pathGraph 4).isChordal) 4 le_rfl

/-- Negative `[Nontrivial]` witness: `pathGraph 4` is connected and `C₄`-free yet admits no
universal vertex. -/
theorem not_exists_isUniversal_pathGraph_four : ¬ ∃ v : Fin 4, (pathGraph 4).IsUniversal v := by
  rintro ⟨v, hv⟩
  fin_cases v
  · exact absurd (hv (by decide : (0 : Fin 4) ≠ 2)) (by decide)
  · exact absurd (hv (by decide : (1 : Fin 4) ≠ 3)) (by decide)
  · exact absurd (hv (by decide : (2 : Fin 4) ≠ 0)) (by decide)
  · exact absurd (hv (by decide : (3 : Fin 4) ≠ 1)) (by decide)

/-- `cycleGraph 4` is `P₄`-free (witnessing necessity of `IsEmpty (cycleGraph 4 ↪g G)` in
`SimpleGraph.exists_isUniversal_of_connected_isEmpty_p4_c4`). -/
theorem isEmpty_pathGraph_four_embedding_cycleGraph_four :
    IsEmpty (pathGraph 4 ↪g cycleGraph 4) := by
  refine ⟨fun f ↦ ?_⟩
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp f.injective
  have hdeg : ∀ i : Fin 4, (cycleGraph 4).degree (f i) = 2 := fun _ ↦
    cycleGraph_degree_three_le
  have hdeg0 : (pathGraph 4).degree 0 = 2 := by
    have hmap : ((pathGraph 4).neighborFinset 0).map f.toEmbedding =
        (cycleGraph 4).neighborFinset (f 0) := by
      ext w
      rw [Finset.mem_map]
      refine ⟨?_, fun hw ↦ ?_⟩
      · rintro ⟨j, hj, rfl⟩
        exact (mem_neighborFinset _ _ _).mpr
          (f.map_adj_iff.mpr ((mem_neighborFinset _ _ _).mp hj))
      · obtain ⟨j, rfl⟩ := hbij.2 w
        exact ⟨j, (mem_neighborFinset _ _ _).mpr
          (f.map_adj_iff.mp ((mem_neighborFinset _ _ _).mp hw)), rfl⟩
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
    exact hcard.trans (hdeg 0)
  have hdeg0_val : (pathGraph 4).degree 0 = 1 := by decide
  omega

/-- Negative `[Nontrivial]` witness: `cycleGraph 4` is connected and `P₄`-free yet admits no
universal vertex. -/
theorem not_exists_isUniversal_cycleGraph_four : ¬ ∃ v : Fin 4, (cycleGraph 4).IsUniversal v := by
  rintro ⟨v, hv⟩
  fin_cases v
  · exact absurd (hv (by decide : (0 : Fin 4) ≠ 2)) (by decide)
  · exact absurd (hv (by decide : (1 : Fin 4) ≠ 3)) (by decide)
  · exact absurd (hv (by decide : (2 : Fin 4) ≠ 0)) (by decide)
  · exact absurd (hv (by decide : (3 : Fin 4) ≠ 1)) (by decide)

end Witnesses

end SimpleGraph
