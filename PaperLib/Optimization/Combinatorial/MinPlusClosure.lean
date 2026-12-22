/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Combinatorial.ShortestPath

/-!
# Min-Plus Bellman Fixed Points, Floyd–Warshall Relaxation, and Bipartite Transfer Closure

Reusable algebraic min-plus closure infrastructure over ordered additive structures (covering both
`ℝ` and `WithTop ℝ`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Min-plus Bellman fixed points**: `PaperLib.Optimization.IsMinPlusBellmanFixedPoint`, direct
   dominance, min-plus triangle inequality, attainment dichotomy, reflexivity under the triangle
   inequality, and equivalence with the finite `Finset.inf'` Bellman equation.
2. **Single-pivot Floyd–Warshall relaxation**: `PaperLib.Optimization.floydWarshallStep`,
   monotonicity, pointwise stationarity characterization, stability of fixed points, and
   idempotence under `0 ≤ d k k`.
3. **Shortest-path bridge**: all-pairs triangle inequality
   `PaperLib.Optimization.shortestPathDist_triangle`, Floyd–Warshall pivot stationarity, and
   fixed-point characterization for `Quiver.shortestPathDist` under conservative arc weights.
4. **Bipartite min-plus transfer closure**: `Finset.inf'`-based
   `PaperLib.Optimization.bipartiteMinPlusClosure` (avoiding `sInf` junk values),
   greatest-lower-bound characterization, monotonicity, and idempotence under the triangle
   inequality.

## Main definitions

- `PaperLib.Optimization.IsMinPlusBellmanFixedPoint`: min-plus Bellman fixed-point predicate on
  `G → G → α`.
- `PaperLib.Optimization.floydWarshallStep`: single-pivot Floyd–Warshall relaxation step.
- `PaperLib.Optimization.bipartiteMinPlusClosure`: finite bipartite min-plus transfer closure.

## Main results

- `PaperLib.Optimization.isMinPlusBellmanFixedPoint_self_of_triangle`,
  `PaperLib.Optimization.isMinPlusBellmanFixedPoint_iff_eq_min_inf'`: reflexivity under the
  triangle inequality and equivalence with the finite Bellman equation.
- `PaperLib.Optimization.floydWarshallStep_eq_self_of_triangle`,
  `PaperLib.Optimization.IsMinPlusBellmanFixedPoint.floydWarshallStep_eq`,
  `PaperLib.Optimization.floydWarshallStep_idem`: Floyd–Warshall stationarity and idempotence.
- `PaperLib.Optimization.shortestPathDist_triangle`,
  `PaperLib.Optimization.floydWarshallStep_shortestPathDist`,
  `PaperLib.Optimization.isMinPlusBellmanFixedPoint_shortestPathDist`: shortest-path triangle
  inequality and Floyd–Warshall stability in `WithTop K`.
- `PaperLib.Optimization.bipartiteMinPlusClosure_mono`,
  `PaperLib.Optimization.bipartiteMinPlusClosure_idem`,
  `PaperLib.Optimization.IsMinPlusBellmanFixedPoint.bipartiteMinPlusClosure_idem`: monotonicity and
  idempotence of bipartite min-plus transfer closure.

## References

- R. Bellman, *On a routing problem*, Quarterly of Applied Mathematics **16** (1958), no. 1,
  87–90, `doi:10.1090/qam/102435`.
- R. W. Floyd, *Algorithm 97: Shortest path*, Communications of the ACM **5** (1962), no. 6, 345,
  `doi:10.1145/367766.368168`.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Algorithms and
  Combinatorics **24**, Springer-Verlag, Berlin, 2003.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Algorithms and
  Combinatorics **21**, Springer, Berlin, 2012, `doi:10.1007/3-540-29297-7`.
* Tengkuo Zhu, Stephen D. Boyles, Avinash Unnikrishnan, *Electric Vehicle Traveling Salesman
  Problem with Drone with Fixed-time-full-charge Policy*, arXiv:2201.07992 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

/-! ### Min-plus Bellman fixed points, Floyd–Warshall relaxation, and bipartite closure -/

section MinPlusBellman

section FixedPointBasic
variable {G α : Type*} [Add α] [LE α]

/-- A matrix `μStar : G → G → α` is a *min-plus Bellman fixed point* of `μ : G → G → α` if
`μStar i j ≤ μ i j`, `μStar i j ≤ μStar i k + μStar k j` for all `k`, and every entry is attained
either directly (`μStar i j = μ i j`) or via a pivot `k` (`μStar i j = μStar i k + μStar k j`). -/
@[expose] def IsMinPlusBellmanFixedPoint (μ μStar : G → G → α) : Prop :=
  ∀ i j, μStar i j ≤ μ i j ∧ (∀ k, μStar i j ≤ μStar i k + μStar k j) ∧
    (μStar i j = μ i j ∨ ∃ k, μStar i j = μStar i k + μStar k j)

variable {μ μStar : G → G → α}

/-- Characterization of a min-plus Bellman fixed point. -/
@[grind =] lemma isMinPlusBellmanFixedPoint_iff :
    IsMinPlusBellmanFixedPoint μ μStar ↔
      ∀ i j, μStar i j ≤ μ i j ∧ (∀ k, μStar i j ≤ μStar i k + μStar k j) ∧
        (μStar i j = μ i j ∨ ∃ k, μStar i j = μStar i k + μStar k j) := .rfl

/-- Direct-edge dominance `μStar i j ≤ μ i j`. -/
theorem IsMinPlusBellmanFixedPoint.le_direct (h : IsMinPlusBellmanFixedPoint μ μStar) (i j : G) :
    μStar i j ≤ μ i j := (h i j).1

/-- Min-plus triangle inequality `μStar i j ≤ μStar i k + μStar k j`. -/
theorem IsMinPlusBellmanFixedPoint.triangle (h : IsMinPlusBellmanFixedPoint μ μStar) (i k j : G) :
    μStar i j ≤ μStar i k + μStar k j := (h i j).2.1 k

/-- Attainment dichotomy: `μStar i j = μ i j` or `∃ k, μStar i j = μStar i k + μStar k j`. -/
theorem IsMinPlusBellmanFixedPoint.eq_direct_or_exists (h : IsMinPlusBellmanFixedPoint μ μStar)
    (i j : G) : μStar i j = μ i j ∨ ∃ k, μStar i j = μStar i k + μStar k j := (h i j).2.2

end FixedPointBasic

section FixedPointOrder
variable {G α : Type*} [Add α]

/-- Any matrix satisfying the all-pairs triangle inequality over a preorder is a fixed point of
itself. -/
theorem isMinPlusBellmanFixedPoint_self_of_triangle [Preorder α] {μ : G → G → α}
    (htri : ∀ i k j, μ i j ≤ μ i k + μ k j) : IsMinPlusBellmanFixedPoint μ μ :=
  fun i j ↦ ⟨le_rfl, fun k ↦ htri i k j, Or.inl rfl⟩

/-- On a finite nonempty index type `G` with linearly ordered weights `α`,
`IsMinPlusBellmanFixedPoint` is equivalent to the Bellman equation
`μStar i j = min (μ i j) (inf' k, μStar i k + μStar k j)`. -/
theorem isMinPlusBellmanFixedPoint_iff_eq_min_inf' [Fintype G] [Nonempty G] [LinearOrder α]
    {μ μStar : G → G → α} :
    IsMinPlusBellmanFixedPoint μ μStar ↔
      ∀ i j, μStar i j =
        min (μ i j) (Finset.univ.inf' Finset.univ_nonempty fun k ↦ μStar i k + μStar k j) := by
  refine ⟨fun h i j ↦ le_antisymm (le_min (h.le_direct i j)
      (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ h.triangle i k j)) ?_, fun h i j ↦ ?_⟩
  · rcases h.eq_direct_or_exists i j with hdir | ⟨k, hk⟩
    · exact hdir ▸ min_le_left _ _
    · exact hk ▸ (min_le_right _ _).trans
        (Finset.inf'_le (fun k' ↦ μStar i k' + μStar k' j) (Finset.mem_univ k))
  · refine ⟨(h i j).le.trans (min_le_left _ _), fun k ↦ (h i j).le.trans <|
      (min_le_right _ _).trans
        (Finset.inf'_le (fun k' ↦ μStar i k' + μStar k' j) (Finset.mem_univ k)), ?_⟩
    rcases min_choice (μ i j)
      (Finset.univ.inf' Finset.univ_nonempty fun k ↦ μStar i k + μStar k j) with hmin | hmin
    · exact Or.inl ((h i j).trans hmin)
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun k' ↦ μStar i k' + μStar k' j)
      exact Or.inr ⟨k, (h i j).trans (hmin.trans hk)⟩

end FixedPointOrder

section FloydWarshall

/-- Single-pivot Floyd–Warshall relaxation step through intermediate vertex `k`. -/
@[expose] def floydWarshallStep {G α : Type*} [Add α] [Min α]
    (d : G → G → α) (k i j : G) : α :=
  min (d i j) (d i k + d k j)

/-- Pointwise evaluation of `floydWarshallStep`. -/
@[simp, grind =] lemma floydWarshallStep_apply {G α : Type*} [Add α] [Min α]
    (d : G → G → α) (k i j : G) :
    floydWarshallStep d k i j = min (d i j) (d i k + d k j) := rfl

section FloydWarshallOrder
variable {G α : Type*} [Add α] [LinearOrder α]

/-- One-step Floyd–Warshall relaxation never increases any entry. -/
theorem floydWarshallStep_le_self (d : G → G → α) (k i j : G) :
    floydWarshallStep d k i j ≤ d i j := min_le_left _ _

/-- One-step Floyd–Warshall relaxation satisfies `≤ d i k + d k j`. -/
theorem floydWarshallStep_le_add (d : G → G → α) (k i j : G) :
    floydWarshallStep d k i j ≤ d i k + d k j := min_le_right _ _

/-- Pointwise stationarity characterization for Floyd–Warshall relaxation at `(i, j)`. -/
theorem floydWarshallStep_apply_eq_self_iff (d : G → G → α) (k i j : G) :
    floydWarshallStep d k i j = d i j ↔ d i j ≤ d i k + d k j := min_eq_left_iff

/-- If `d` satisfies the triangle inequality through pivot `k`, `floydWarshallStep d k = d`. -/
theorem floydWarshallStep_eq_self_of_triangle {d : G → G → α} {k : G}
    (htri : ∀ i j, d i j ≤ d i k + d k j) : floydWarshallStep d k = d := by
  funext i j; exact (floydWarshallStep_apply_eq_self_iff d k i j).mpr (htri i j)

/-- Every min-plus Bellman fixed point is stationary under every Floyd–Warshall step. -/
theorem IsMinPlusBellmanFixedPoint.floydWarshallStep_eq {μ μStar : G → G → α}
    (h : IsMinPlusBellmanFixedPoint μ μStar) (k : G) : floydWarshallStep μStar k = μStar :=
  floydWarshallStep_eq_self_of_triangle fun i j ↦ h.triangle i k j

end FloydWarshallOrder

/-- **Idempotence of Floyd–Warshall relaxation**: over any linearly ordered additive monoid with
monotone addition (covering both `ℝ` and `WithTop ℝ`), if `0 ≤ d k k`, relaxing through pivot `k`
twice equals relaxing once. -/
theorem floydWarshallStep_idem {G α : Type*} [AddMonoid α] [LinearOrder α] [AddLeftMono α]
    [AddRightMono α] {d : G → G → α} {k : G} (hkk : 0 ≤ d k k) :
    floydWarshallStep (floydWarshallStep d k) k = floydWarshallStep d k := by
  have hik : ∀ i, floydWarshallStep d k i k = d i k := fun i ↦
    min_eq_left (by simpa [add_zero] using add_le_add_right hkk (d i k))
  have hkj : ∀ j, floydWarshallStep d k k j = d k j := fun j ↦
    min_eq_left (by simpa [zero_add] using add_le_add_left hkk (d k j))
  funext i j
  rw [floydWarshallStep_apply, hik i, hkj j, floydWarshallStep_apply, min_assoc, min_self]

end FloydWarshall

section ShortestPathBridge
variable {V : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
variable {K : Type*} [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- **All-pairs shortest-path triangle inequality**: on a finite quiver with conservative arc
weights `c` in `K`, `Quiver.shortestPathDist c` satisfies the min-plus triangle inequality in
`WithTop K`. -/
theorem shortestPathDist_triangle {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : Quiver.IsConservativeWeight c) (i k j : V) :
    Quiver.shortestPathDist c i j ≤
      Quiver.shortestPathDist c i k + Quiver.shortestPathDist c k j := by
  by_cases hik : Quiver.shortestPathDist c i k = ⊤
  · rw [hik, WithTop.top_add]; exact le_top
  by_cases hkj : Quiver.shortestPathDist c k j = ⊤
  · rw [hkj, WithTop.add_top]; exact le_top
  classical
  obtain ⟨_⟩ := nonempty_fintype V
  obtain ⟨p₁, -, -, hp₁⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist
    (hc.shortestPathDist_ne_top_iff.mp hik)
  obtain ⟨p₂, -, -, hp₂⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist
    (hc.shortestPathDist_ne_top_iff.mp hkj)
  rw [← hp₁, ← hp₂, ← WithTop.coe_add, ← Quiver.Path.addWeight_comp]
  exact hc.shortestPathDist_le_addWeight (p₁.comp p₂)

/-- Under conservative `c`, `Quiver.shortestPathDist c` is stationary under every Floyd–Warshall
pivot step in `WithTop K`. -/
theorem floydWarshallStep_shortestPathDist {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : Quiver.IsConservativeWeight c) (k : V) :
    floydWarshallStep (Quiver.shortestPathDist c) k = Quiver.shortestPathDist c :=
  floydWarshallStep_eq_self_of_triangle fun i j ↦ shortestPathDist_triangle hc i k j

/-- Under conservative `c`, `Quiver.shortestPathDist c` is a min-plus Bellman fixed point of
itself in `WithTop K`. -/
theorem isMinPlusBellmanFixedPoint_shortestPathDist {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : Quiver.IsConservativeWeight c) :
    IsMinPlusBellmanFixedPoint (Quiver.shortestPathDist c) (Quiver.shortestPathDist c) :=
  isMinPlusBellmanFixedPoint_self_of_triangle fun i k j ↦ shortestPathDist_triangle hc i k j

end ShortestPathBridge

section BipartiteClosure
section BipartiteBasic
variable {G L α : Type*} [Fintype G] [Nonempty G] [Add α] [LinearOrder α]

/-- Bipartite min-plus transfer closure of `lam : G → L → α` under `μStar : G → G → α`:
`min (lam g l) (inf' g', μStar g g' + lam g' l)`. Using `Finset.inf'` on `Finset.univ_nonempty`
avoids `sInf` junk values and works uniformly over both `ℝ` and `WithTop ℝ`. -/
@[expose] def bipartiteMinPlusClosure (μStar : G → G → α) (lam : G → L → α)
    (g : G) (l : L) : α :=
  min (lam g l) (Finset.univ.inf' Finset.univ_nonempty fun g' ↦ μStar g g' + lam g' l)

/-- Bipartite min-plus closure never exceeds `lam g l`. -/
theorem bipartiteMinPlusClosure_le_self (μStar : G → G → α) (lam : G → L → α) (g : G) (l : L) :
    bipartiteMinPlusClosure μStar lam g l ≤ lam g l := min_le_left _ _

/-- Bipartite min-plus closure satisfies `≤ μStar g g' + lam g' l`. -/
theorem bipartiteMinPlusClosure_le_add (μStar : G → G → α) (lam : G → L → α) (g g' : G) (l : L) :
    bipartiteMinPlusClosure μStar lam g l ≤ μStar g g' + lam g' l :=
  (min_le_right _ _).trans
    (Finset.inf'_le (fun g'' ↦ μStar g g'' + lam g'' l) (Finset.mem_univ g'))

/-- Attainment dichotomy: `bipartiteMinPlusClosure μStar lam g l` equals `lam g l` or
`μStar g g' + lam g' l` for some `g' : G`. -/
theorem bipartiteMinPlusClosure_eq_self_or_exists (μStar : G → G → α) (lam : G → L → α)
    (g : G) (l : L) :
    bipartiteMinPlusClosure μStar lam g l = lam g l ∨
      ∃ g' : G, bipartiteMinPlusClosure μStar lam g l = μStar g g' + lam g' l := by
  rcases min_choice (lam g l)
    (Finset.univ.inf' Finset.univ_nonempty fun g' ↦ μStar g g' + lam g' l) with hmin | hmin
  · exact Or.inl hmin
  · obtain ⟨g', -, hg'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun g'' ↦ μStar g g'' + lam g'' l)
    exact Or.inr ⟨g', hmin.trans hg'⟩

/-- Greatest-lower-bound characterization of `bipartiteMinPlusClosure`. -/
@[grind =] theorem le_bipartiteMinPlusClosure_iff (μStar : G → G → α) (lam : G → L → α)
    (g : G) (l : L) (a : α) :
    a ≤ bipartiteMinPlusClosure μStar lam g l ↔
      a ≤ lam g l ∧ ∀ g' : G, a ≤ μStar g g' + lam g' l := by
  dsimp only [bipartiteMinPlusClosure]
  rw [le_min_iff, Finset.le_inf'_iff]
  exact and_congr_right fun _ ↦ ⟨fun h g' ↦ h g' (Finset.mem_univ g'), fun h g' _ ↦ h g'⟩

end BipartiteBasic

/-- Pointwise monotonicity of `bipartiteMinPlusClosure` in both `μStar` and `lam` (works over both
`ℝ` and `WithTop ℝ`). -/
theorem bipartiteMinPlusClosure_mono {G L α : Type*} [Fintype G] [Nonempty G] [Add α]
    [LinearOrder α] [AddLeftMono α] [AddRightMono α] {μ₁ μ₂ : G → G → α} {lam₁ lam₂ : G → L → α}
    (hμ : ∀ i j, μ₁ i j ≤ μ₂ i j) (hlam : ∀ g l, lam₁ g l ≤ lam₂ g l) (g : G) (l : L) :
    bipartiteMinPlusClosure μ₁ lam₁ g l ≤ bipartiteMinPlusClosure μ₂ lam₂ g l :=
  (le_bipartiteMinPlusClosure_iff μ₂ lam₂ g l _).mpr
    ⟨(bipartiteMinPlusClosure_le_self μ₁ lam₁ g l).trans (hlam g l),
     fun g' ↦ (bipartiteMinPlusClosure_le_add μ₁ lam₁ g g' l).trans
       (add_le_add (hμ g g') (hlam g' l))⟩

/-- **Idempotence of bipartite min-plus transfer closure**: whenever `μStar` satisfies the min-plus
triangle inequality over a linearly ordered additive semigroup with monotone right addition
(covering both `ℝ` and `WithTop ℝ`), applying `bipartiteMinPlusClosure μStar` twice equals applying
it once. -/
theorem bipartiteMinPlusClosure_idem {G L α : Type*} [Fintype G] [Nonempty G] [AddSemigroup α]
    [LinearOrder α] [AddRightMono α] {μStar : G → G → α}
    (htri : ∀ i k j, μStar i j ≤ μStar i k + μStar k j) (lam : G → L → α) :
    bipartiteMinPlusClosure μStar (bipartiteMinPlusClosure μStar lam) =
      bipartiteMinPlusClosure μStar lam := by
  funext g l
  refine le_antisymm (bipartiteMinPlusClosure_le_self _ _ g l) ?_
  refine (le_bipartiteMinPlusClosure_iff _ _ g l _).mpr ⟨le_rfl, fun g' ↦ ?_⟩
  rcases bipartiteMinPlusClosure_eq_self_or_exists μStar lam g' l with hdir | ⟨g'', hg''⟩
  · rw [hdir]; exact bipartiteMinPlusClosure_le_add μStar lam g g' l
  · rw [hg'', ← add_assoc]
    exact (bipartiteMinPlusClosure_le_add μStar lam g g'' l).trans
      (add_le_add_left (htri g g' g'') (lam g'' l))

/-- Idempotence of bipartite min-plus transfer closure for any min-plus Bellman fixed point. -/
theorem IsMinPlusBellmanFixedPoint.bipartiteMinPlusClosure_idem {G L α : Type*} [Fintype G]
    [Nonempty G] [AddSemigroup α] [LinearOrder α] [AddRightMono α] {μ μStar : G → G → α}
    (h : IsMinPlusBellmanFixedPoint μ μStar) (lam : G → L → α) :
    bipartiteMinPlusClosure μStar (bipartiteMinPlusClosure μStar lam) =
      bipartiteMinPlusClosure μStar lam :=
  _root_.PaperLib.Optimization.bipartiteMinPlusClosure_idem h.triangle lam

end BipartiteClosure
end MinPlusBellman

end PaperLib.Optimization
