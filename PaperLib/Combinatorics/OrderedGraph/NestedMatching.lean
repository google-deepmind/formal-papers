module

public import PaperLib.Combinatorics.OrderedGraph.MonotonePath

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Data.Finset.Sort

/-!
# Nested Matchings, Matrix Routes, Anti-Diagonal Extremal Theory, and Queue Graphs

Theory of nested matchings (`nestedMatchingGraph n`, also denoted `NM_n^<`), matrix routes and
monotone grid covers, Dujmović–Wood's exact ordered Turán number of nested matchings, and queue
graphs (`IsQueueGraph k`) with chromatic bounds and exact `1`-queue 3-colorability.

## Main declarations

- **Nested matching graphs**: `SimpleGraph.nestedMatchingGraph`, `nestedMatchingGraph_def`,
  `nestedMatchingGraph_adj`, `nestedMatchingGraph_adj_iff_add`,
  `reverseOrderedGraph_nestedMatchingGraph`, `degree_nestedMatchingGraph`,
  `card_edgeFinset_nestedMatchingGraph`, `nestedMatchingGraph_zero`,
  `nestedMatchingGraph_one_eq_top`, `nestedMatchingGraph_isOrderedContained_of_le`,
  `isOrderedContained_nestedMatchingGraph_iff`.
- **Matrix routes**: `SimpleGraph.IsMonotoneGridSet`, `isMonotoneGridSet_def`,
  `isMonotoneGridSet_iff`, `SimpleGraph.IsMatrixRoute`, `isMatrixRoute_def`, `isMatrixRoute_iff`,
  `IsMatrixRoute.isMonotoneGridSet`, `exists_isMatrixRoute`,
  `orderedFree_nestedMatchingGraph_of_monotoneGridSet_cover`,
  `orderedFree_nestedMatchingGraph_of_route_cover`.
- **Ordered Turán formula**: `SimpleGraph.boundedSpanGraph`, `boundedSpanGraph_def`,
  `boundedSpanGraph_adj`, `card_edgeFinset_boundedSpanGraph`,
  `orderedFree_nestedMatchingGraph_boundedSpanGraph`, `orderedTuranNumber_nestedMatchingGraph`,
  `orderedTuranNumber_nestedMatchingGraph_of_lt`.
- **Queue graphs**: `SimpleGraph.IsQueueGraph`, `isQueueGraph_def`, `isQueueGraph_iff`,
  `IsQueueGraph.mono`, `IsQueueGraph.of_le`, `IsQueueGraph.induce`,
  `isQueueGraph_map_orderIso_iff`, `isQueueGraph_zero_iff`, `IsQueueGraph.colorable_four_mul`,
  `IsQueueGraph.colorable_three`, `SimpleGraph.maxQueueChromaticNumber`,
  `maxQueueChromaticNumber_def`, `bddAbove_queueChromaticSet`,
  `chromaticNumber_le_maxQueueChromaticNumber`, `maxQueueChromaticNumber_le_iff`,
  `le_maxQueueChromaticNumber_iff`, `maxQueueChromaticNumber_zero`, `maxQueueChromaticNumber_one`,
  `maxQueueChromaticNumber_bounds`.

## References

* Martin Balko, Marian Poljak, *On off-diagonal ordered Ramsey numbers of nested matchings*,
  arXiv:2201.07637 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Function

namespace SimpleGraph

/-! ### 1. Nested matching graphs -/

section NestedMatching

/-- The nested matching graph `NM_n^<` on `Fin (2 * n)`, in which `u` and `v` are adjacent iff
`u.rev = v` (equivalently `u + v + 1 = 2 * n`). -/
def nestedMatchingGraph (n : ℕ) : SimpleGraph (Fin (2 * n)) where
  Adj u v := u.rev = v
  symm.symm _ _ h := h ▸ Fin.rev_rev _
  loopless.irrefl u h := by have := Fin.val_rev u; rw [h] at this; omega

/-- Adjacency in `nestedMatchingGraph n` is decidable. -/
instance instDecidableRelNestedMatchingGraphAdj (n : ℕ) :
    DecidableRel (nestedMatchingGraph n).Adj := fun u v ↦ inferInstanceAs (Decidable (u.rev = v))

/-- Definitional expansion of `SimpleGraph.nestedMatchingGraph`. -/
theorem nestedMatchingGraph_def (n : ℕ) :
    nestedMatchingGraph n = SimpleGraph.mk (fun u v : Fin (2 * n) ↦ u.rev = v)
      ⟨fun _ _ h ↦ h ▸ Fin.rev_rev _⟩
      ⟨fun u h ↦ by have := Fin.val_rev u; rw [h] at this; omega⟩ := rfl

/-- Characterization of adjacency in `nestedMatchingGraph n`. -/
@[simp, grind =]
theorem nestedMatchingGraph_adj {n : ℕ} {u v : Fin (2 * n)} :
    (nestedMatchingGraph n).Adj u v ↔ u.rev = v := Iff.rfl

/-- Arithmetic characterization of adjacency in `nestedMatchingGraph n`. -/
theorem nestedMatchingGraph_adj_iff_add {n : ℕ} {u v : Fin (2 * n)} :
    (nestedMatchingGraph n).Adj u v ↔ u.val + v.val + 1 = 2 * n := by
  rw [nestedMatchingGraph_adj, Fin.ext_iff, Fin.val_rev]; omega

/-- The nested matching graph is self-dual under vertex-order reversal. -/
@[simp]
theorem reverseOrderedGraph_nestedMatchingGraph (n : ℕ) :
    reverseOrderedGraph (nestedMatchingGraph n) = nestedMatchingGraph n := by
  ext u v; simp only [reverseOrderedGraph_adj, nestedMatchingGraph_adj, Fin.rev_rev, Fin.rev_eq_iff]

/-- Every vertex of `nestedMatchingGraph n` has degree `1`. -/
@[simp]
theorem degree_nestedMatchingGraph {n : ℕ} (u : Fin (2 * n)) :
    (nestedMatchingGraph n).degree u = 1 := by
  have hnb : (nestedMatchingGraph n).neighborFinset u = {u.rev} := by ext v; simp [eq_comm]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- The nested matching graph `nestedMatchingGraph n` has exactly `n` edges. -/
@[simp]
theorem card_edgeFinset_nestedMatchingGraph (n : ℕ) :
    #(nestedMatchingGraph n).edgeFinset = n := by
  have hsum := (nestedMatchingGraph n).sum_degrees_eq_twice_card_edges
  simp only [degree_nestedMatchingGraph, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum; omega

/-- For `n = 0`, `nestedMatchingGraph 0` is the empty graph `⊥` on `Fin 0`. -/
theorem nestedMatchingGraph_zero : nestedMatchingGraph 0 = ⊥ := by ext u; exact Fin.elim0 u

/-- For `n = 1`, `nestedMatchingGraph 1` coincides with the complete graph `⊤` on `Fin 2`. -/
theorem nestedMatchingGraph_one_eq_top : nestedMatchingGraph 1 = ⊤ := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

private lemma nestedMatchingGraph_ne_bot {n : ℕ} (hn : 1 ≤ n) : nestedMatchingGraph n ≠ ⊥ :=
  fun h ↦ by
    have hadj : (nestedMatchingGraph n).Adj ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩ :=
      nestedMatchingGraph_adj_iff_add.mpr (by dsimp; omega)
    rw [h] at hadj; exact hadj

/-- Monotonicity of nested matchings under ordered containment: if `m ≤ n`, then
`nestedMatchingGraph m ⊑ₒ nestedMatchingGraph n`. -/
theorem nestedMatchingGraph_isOrderedContained_of_le {m n : ℕ} (h : m ≤ n) :
    nestedMatchingGraph m ⊑ₒ nestedMatchingGraph n := by
  refine ⟨OrderedCopy.ofStrictMono (fun u : Fin (2 * m) ↦ (⟨u.val +
      (n - m), by omega⟩ : Fin (2 * n)))
    (fun u v huv ↦ Fin.lt_def.mpr (by dsimp; exact Nat.add_lt_add_right (Fin.lt_def.mp huv) _))
    fun {u v} huv ↦ ?_⟩
  rw [nestedMatchingGraph_adj_iff_add] at huv ⊢; dsimp; omega

/-- Rainbow characterization of ordered containment of `nestedMatchingGraph n` in `G`:
`nestedMatchingGraph n ⊑ₒ G` iff there exist a strictly increasing sequence `a` and a strictly
decreasing sequence `b` of `n` vertices with `a i < b i` and `G.Adj (a i) (b i)` for all `i`. -/
theorem isOrderedContained_nestedMatchingGraph_iff {V : Type*} [Preorder V] {n : ℕ}
    {G : SimpleGraph V} :
    nestedMatchingGraph n ⊑ₒ G ↔
      ∃ a b : Fin n → V, StrictMono a ∧ StrictAnti b ∧
        ∀ i : Fin n, a i < b i ∧ G.Adj (a i) (b i) := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨a, b, ha, hb, hab⟩ ↦ ?_⟩
  · exact ⟨fun i ↦ φ ⟨i.val, by omega⟩, fun i ↦ φ ⟨2 * n - 1 - i.val, by omega⟩,
      fun i j hij ↦ φ.strictMono (Fin.lt_def.mpr (Fin.lt_def.mp hij)),
      fun i j hij ↦ φ.strictMono (Fin.lt_def.mpr (by dsimp; have := hij; omega)), fun i ↦
        ⟨φ.strictMono (Fin.lt_def.mpr (by dsimp; omega)),
          φ.map_adj (nestedMatchingGraph_adj_iff_add.mpr (by dsimp; omega))⟩⟩
  · have hcross : ∀ i j : Fin n, a i < b j := fun i j ↦ by
      rcases le_or_gt i j with hij | hji
      · exact (ha.monotone hij).trans_lt (hab j).1
      · exact (hab i).1.trans (hb hji)
    let f : Fin (2 * n) → V := fun u ↦
      if hu : u.val < n then a ⟨u.val, hu⟩ else b ⟨2 * n - 1 - u.val, by omega⟩
    have hf_mono : StrictMono f := fun u v huv ↦ by
      dsimp only [f]
      by_cases hu : u.val < n <;> by_cases hv : v.val < n
      · simp only [hu, hv, ↓reduceDIte]; exact ha (Fin.lt_def.mpr (Fin.lt_def.mp huv))
      · simp only [hu, hv, ↓reduceDIte]; exact hcross _ _
      · exact absurd ((Fin.lt_def.mp huv).trans hv) hu
      · simp only [hu, hv, ↓reduceDIte]
        exact hb (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp huv; omega))
    refine ⟨OrderedCopy.ofStrictMono f hf_mono fun {u v} huv ↦ ?_⟩
    rw [nestedMatchingGraph_adj_iff_add] at huv; dsimp only [f]
    by_cases hu : u.val < n
    · have hv : ¬ v.val < n := by omega
      simp only [hu, hv, ↓reduceDIte]
      rw [show (⟨2 * n - 1 - v.val, by omega⟩ : Fin n) = ⟨u.val, hu⟩ from Fin.ext (by dsimp; omega)]
      exact (hab ⟨u.val, hu⟩).2
    · have hv : v.val < n := by omega
      simp only [hu, hv, ↓reduceDIte]
      rw [show (⟨2 * n - 1 - u.val, by omega⟩ : Fin n) = ⟨v.val, hv⟩ from Fin.ext (by dsimp; omega)]
      exact (hab ⟨v.val, hv⟩).2.symm

end NestedMatching

/-! ### 2. Matrix routes and monotone grid sets -/

section MatrixRoutes

/-- A set `R` of matrix positions in `Fin N × Fin N` is a monotone grid set if every two elements
`p, q ∈ R` are componentwise comparable (`p ≤ q` or `q ≤ p`). -/
def IsMonotoneGridSet {N : ℕ} (R : Set (Fin N × Fin N)) : Prop :=
  ∀ ⦃p q : Fin N × Fin N⦄, p ∈ R → q ∈ R →
    (p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2)

/-- Definitional expansion of `SimpleGraph.IsMonotoneGridSet`. -/
theorem isMonotoneGridSet_def {N : ℕ} (R : Set (Fin N × Fin N)) :
    IsMonotoneGridSet R = (∀ ⦃p q : Fin N × Fin N⦄, p ∈ R → q ∈ R →
      (p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2)) := rfl

/-- Characterization of `SimpleGraph.IsMonotoneGridSet`. -/
@[simp, grind =]
theorem isMonotoneGridSet_iff {N : ℕ} {R : Set (Fin N × Fin N)} :
    IsMonotoneGridSet R ↔ ∀ ⦃p q : Fin N × Fin N⦄, p ∈ R → q ∈ R →
      (p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) := Iff.rfl

/-- The `k`-th matrix route predicate on `Fin N × Fin N` (`0`-indexed `k` with `2 * k < N`):
`R` is the image of a right-or-down lattice path of `2 * N - 4 * k - 1` positions from `(k, k)` to
`(N - 1 - k, N - 1 - k)`. -/
def IsMatrixRoute (N k : ℕ) (R : Set (Fin N × Fin N)) : Prop :=
  ∃ hk : 2 * k < N, ∃ path : Fin (2 * N - 4 * k - 1) → Fin N × Fin N,
    path ⟨0, by omega⟩ = (⟨k, by omega⟩, ⟨k, by omega⟩) ∧
    path ⟨2 * N - 4 * k - 2, by omega⟩ = (⟨N - 1 - k, by omega⟩, ⟨N - 1 - k, by omega⟩) ∧
    (∀ (t : ℕ) (ht : t + 1 < 2 * N - 4 * k - 1), ((path ⟨t + 1, ht⟩).1.val =
      (path ⟨t, by omega⟩).1.val + 1 ∧ (path ⟨t + 1, ht⟩).2 = (path ⟨t, by omega⟩).2) ∨
      ((path ⟨t + 1, ht⟩).1 = (path ⟨t, by omega⟩).1 ∧
        (path ⟨t + 1, ht⟩).2.val = (path ⟨t, by omega⟩).2.val + 1)) ∧ R = Set.range path

/-- Definitional expansion of `SimpleGraph.IsMatrixRoute`. -/
theorem isMatrixRoute_def (N k : ℕ) (R : Set (Fin N × Fin N)) :
    IsMatrixRoute N k R = (∃ hk : 2 * k < N, ∃ path : Fin (2 * N - 4 * k - 1) → Fin N × Fin N,
      path ⟨0, by omega⟩ = (⟨k, by omega⟩, ⟨k, by omega⟩) ∧
      path ⟨2 * N - 4 * k - 2, by omega⟩ = (⟨N - 1 - k, by omega⟩, ⟨N - 1 - k, by omega⟩) ∧
      (∀ (t : ℕ) (ht : t + 1 < 2 * N - 4 * k - 1), ((path ⟨t + 1, ht⟩).1.val =
        (path ⟨t, by omega⟩).1.val + 1 ∧ (path ⟨t + 1, ht⟩).2 = (path ⟨t, by omega⟩).2) ∨
        ((path ⟨t + 1, ht⟩).1 = (path ⟨t, by omega⟩).1 ∧
          (path ⟨t + 1, ht⟩).2.val = (path ⟨t, by omega⟩).2.val + 1)) ∧ R = Set.range path) := rfl

/-- Characterization of `SimpleGraph.IsMatrixRoute`. -/
theorem isMatrixRoute_iff {N k : ℕ} {R : Set (Fin N × Fin N)} :
    IsMatrixRoute N k R ↔ ∃ hk : 2 * k < N, ∃ path : Fin (2 * N - 4 * k - 1) → Fin N × Fin N,
      path ⟨0, by omega⟩ = (⟨k, by omega⟩, ⟨k, by omega⟩) ∧
      path ⟨2 * N - 4 * k - 2, by omega⟩ = (⟨N - 1 - k, by omega⟩, ⟨N - 1 - k, by omega⟩) ∧
      (∀ (t : ℕ) (ht : t + 1 < 2 * N - 4 * k - 1), ((path ⟨t + 1, ht⟩).1.val =
        (path ⟨t, by omega⟩).1.val + 1 ∧ (path ⟨t + 1, ht⟩).2 = (path ⟨t, by omega⟩).2) ∨
        ((path ⟨t + 1, ht⟩).1 = (path ⟨t, by omega⟩).1 ∧
          (path ⟨t + 1, ht⟩).2.val = (path ⟨t, by omega⟩).2.val + 1)) ∧ R = Set.range path :=
              Iff.rfl

/-- Every matrix route is a monotone grid set. -/
theorem IsMatrixRoute.isMonotoneGridSet {N k : ℕ} {R : Set (Fin N × Fin N)}
    (hR : IsMatrixRoute N k R) : IsMonotoneGridSet R := by
  rcases isMatrixRoute_iff.mp hR with ⟨hk, path, _, _, hstep, rfl⟩
  have hmono : ∀ {s t : Fin (2 * N - 4 * k - 1)}, s ≤ t →
      (path s).1 ≤ (path t).1 ∧ (path s).2 ≤ (path t).2 := fun {s t} hst ↦ by
    suffices h : ∀ d : ℕ, ∀ y : Fin (2 * N - 4 * k - 1), y.val = s.val + d →
        (path s).1 ≤ (path y).1 ∧ (path s).2 ≤ (path y).2 from h (t.val - s.val) t (by omega)
    intro d; induction d with
    | zero => intro y hy; obtain rfl := Fin.ext hy; exact ⟨le_rfl, le_rfl⟩
    | succ d ih =>
      intro y hy; have hyLt : y.val < 2 * N - 4 * k - 1 := y.isLt
      obtain ⟨h1, h2⟩ := ih ⟨s.val + d, by omega⟩ rfl
      have hyEq : y = ⟨s.val + d + 1, by omega⟩ := Fin.ext hy; rw [hyEq]
      rcases hstep (s.val + d) (by omega) with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · exact ⟨h1.trans (Fin.le_def.mpr (by rw [hr]; exact Nat.le_succ _)), h2.trans_eq hc.symm⟩
      · exact ⟨h1.trans_eq hr.symm, h2.trans (Fin.le_def.mpr (by rw [hc]; exact Nat.le_succ _))⟩
  rintro p q ⟨s, rfl⟩ ⟨t, rfl⟩
  rcases le_total s t with hst | hts <;> [exact Or.inl (hmono hst); exact Or.inr (hmono hts)]

/-- Non-vacuity witness: whenever `2 * k < N`, a `k`-th matrix route exists (moving right along
row `k` then down along column `N - 1 - k`). -/
theorem exists_isMatrixRoute {N k : ℕ} (hk : 2 * k < N) :
    ∃ R : Set (Fin N × Fin N), IsMatrixRoute N k R := by
  let path : Fin (2 * N - 4 * k - 1) → Fin N × Fin N := fun t ↦
    if ht : t.val ≤ N - 1 - 2 * k then (⟨k, by omega⟩, ⟨k + t.val, by omega⟩)
    else (⟨k + (t.val - (N - 1 - 2 * k)), by omega⟩, ⟨N - 1 - k, by omega⟩)
  refine ⟨Set.range path, isMatrixRoute_iff.mpr ⟨hk, path, by simp [path], ?_, ?_, rfl⟩⟩
  · dsimp only [path]; split_ifs with h
    · exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  · intro t ht; dsimp only [path]
    by_cases h1 : t + 1 ≤ N - 1 - 2 * k
    · have h0 : t ≤ N - 1 - 2 * k := by omega
      simp only [h0, h1, ↓reduceDIte]; exact Or.inr ⟨trivial, by omega⟩
    · by_cases h0 : t ≤ N - 1 - 2 * k <;> simp only [h0, h1, ↓reduceDIte]
      · exact Or.inl ⟨by omega, Fin.ext (by dsimp; omega)⟩
      · exact Or.inl ⟨by omega, trivial⟩

private lemma not_mem_monotoneGridSet_of_ne {N n : ℕ} {a b : Fin n → Fin N}
    {R : Set (Fin N × Fin N)} (ha : StrictMono a) (hb : StrictAnti b) (hR : IsMonotoneGridSet R)
    {i j : Fin n} (hij : i ≠ j) (hi : (a i, b i) ∈ R) (hj : (a j, b j) ∈ R) : False := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rcases hR hi hj with ⟨_, hbi⟩ | ⟨hai, _⟩
    · exact not_lt_of_ge hbi (hb hlt)
    · exact not_lt_of_ge hai (ha hlt)
  · rcases hR hi hj with ⟨haj, _⟩ | ⟨_, hbj⟩
    · exact not_lt_of_ge haj (ha hgt)
    · exact not_lt_of_ge hbj (hb hgt)

/-- If `1 ≤ n` and the upper-triangular edges of `G : SimpleGraph (Fin N)` are covered by `n - 1`
monotone grid sets, then `G` is ordered `nestedMatchingGraph n`-free. -/
theorem orderedFree_nestedMatchingGraph_of_monotoneGridSet_cover {N n : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin N)} {R : Fin (n - 1) → Set (Fin N × Fin N)}
    (hR : ∀ r, IsMonotoneGridSet (R r))
    (hcov : ∀ ⦃i j : Fin N⦄, i < j → G.Adj i j → ∃ r, (i, j) ∈ R r) :
    (nestedMatchingGraph n).OrderedFree G := by
  rw [orderedFree_iff, isOrderedContained_nestedMatchingGraph_iff]
  rintro ⟨a, b, ha, hb, hab⟩; classical
  let f : Fin n → Fin (n - 1) := fun i ↦ Classical.choose (hcov (hab i).1 (hab i).2)
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp only [Fintype.card_fin]; omega)
  exact not_mem_monotoneGridSet_of_ne ha hb (hR (f i)) hij
    (Classical.choose_spec (hcov (hab i).1 (hab i).2))
    (hfeq ▸ Classical.choose_spec (hcov (hab j).1 (hab j).2))

/-- **Matrix-route cover criterion:** For `1 ≤ n`, every graph on `Fin N` whose upper-triangular
edges are covered by `n - 1` pairwise disjoint matrix routes is ordered
`nestedMatchingGraph n`-free. -/
theorem orderedFree_nestedMatchingGraph_of_route_cover {N n : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin N)} {R : Fin (n - 1) → Set (Fin N × Fin N)}
    (hR : ∀ r, IsMatrixRoute N r.val (R r)) (hdisj : Pairwise (Disjoint on R))
    (hcov : ∀ ⦃i j : Fin N⦄, i < j → G.Adj i j → ∃ r, (i, j) ∈ R r) :
    (nestedMatchingGraph n).OrderedFree G := by
  rw [orderedFree_iff, isOrderedContained_nestedMatchingGraph_iff]
  rintro ⟨a, b, ha, hb, hab⟩; classical
  let S : Fin (n - 1) → Finset (Fin n) := fun r ↦ Finset.univ.filter (fun i ↦ (a i, b i) ∈ R r)
  have hpwd : ((Finset.univ : Finset (Fin (n - 1))) : Set (Fin (n - 1))).PairwiseDisjoint S :=
    fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      Set.disjoint_left.mp (hdisj hne) (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
  have hunion : Finset.univ.biUnion S = Finset.univ := by
    ext i; simp only [S, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    exact hcov (hab i).1 (hab i).2
  have hle_one : ∀ r : Fin (n - 1), #(S r) ≤ 1 := fun r ↦ Finset.card_le_one.mpr fun i hi j hj ↦ by
    by_contra hne
    exact not_mem_monotoneGridSet_of_ne ha hb (hR r).isMonotoneGridSet hne
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hsum : n ≤ n - 1 := calc
    n = #(Finset.univ : Finset (Fin n)) := (Finset.card_fin n).symm
    _ = #(Finset.univ.biUnion S) := by rw [hunion]
    _ = ∑ r : Fin (n - 1), #(S r) := Finset.card_biUnion hpwd
    _ ≤ ∑ _ : Fin (n - 1), 1 := Finset.sum_le_sum fun r _ ↦ hle_one r
    _ = n - 1 := by simp
  omega

end MatrixRoutes

/-! ### 3. Exact ordered Turán number of `nestedMatchingGraph` -/

section OrderedTuranNestedMatching

/-- The bounded-span graph on `Fin N` with maximum edge length `L`: `u` and `v` are adjacent iff
`u ≠ v` and `|u - v| ≤ L` (written without truncated subtraction as `u ≤ v + L ∧ v ≤ u + L`). -/
def boundedSpanGraph (N L : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ u.val ≤ v.val + L ∧ v.val ≤ u.val + L
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1 rfl

/-- Adjacency in `boundedSpanGraph N L` is decidable. -/
instance instDecidableRelBoundedSpanGraphAdj (N L : ℕ) :
    DecidableRel (boundedSpanGraph N L).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.val ≤ v.val + L ∧ v.val ≤ u.val + L))

/-- Definitional expansion of `SimpleGraph.boundedSpanGraph`. -/
theorem boundedSpanGraph_def (N L : ℕ) :
    boundedSpanGraph N L =
      SimpleGraph.mk (fun u v : Fin N ↦ u ≠ v ∧ u.val ≤ v.val + L ∧ v.val ≤ u.val + L)
        ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩ ⟨fun _ h ↦ h.1 rfl⟩ := rfl

/-- Characterization of adjacency in `boundedSpanGraph N L`. -/
@[simp, grind =]
theorem boundedSpanGraph_adj (N L : ℕ) {u v : Fin N} :
    (boundedSpanGraph N L).Adj u v ↔ u ≠ v ∧ u.val ≤ v.val + L ∧ v.val ≤ u.val + L := Iff.rfl

private lemma leftDegree_boundedSpanGraph (N L : ℕ) (v : Fin N) :
    (boundedSpanGraph N L).leftDegree v = min v.val L := by
  rw [leftDegree_def]
  have hEq : ((boundedSpanGraph N L).leftNeighborFinset v).map Fin.valEmbedding =
      Finset.Ico (v.val - L) v.val := by
    ext x
    simp only [Finset.mem_map, mem_leftNeighborFinset, boundedSpanGraph_adj, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    exact ⟨fun ⟨u, ⟨⟨_, _, _⟩, hlt⟩, hux⟩ ↦ ⟨by omega, hux ▸ hlt⟩, fun ⟨_, hx2⟩ ↦
      ⟨⟨x, by omega⟩, ⟨⟨Fin.ne_of_lt hx2, by dsimp; omega, by dsimp; omega⟩, hx2⟩, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, hEq, Nat.card_Ico]; omega

/-- Edge count of `boundedSpanGraph N (2 * n - 2)` for `1 ≤ n` and `2 * n ≤ N`. -/
theorem card_edgeFinset_boundedSpanGraph {N n : ℕ} (hn : 1 ≤ n) (hN : 2 * n ≤ N) :
    #(boundedSpanGraph N (2 * n - 2)).edgeFinset = (n - 1) * (2 * N - 2 * n + 1) := by
  rw [← sum_leftDegree_eq_card_edgeFinset]; simp_rw [leftDegree_boundedSpanGraph]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ min i (2 * n - 2)) N]
  induction N, hN using Nat.le_induction with
  | base =>
    nth_rw 1 [show 2 * n = (2 * n - 1) + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl (fun i hi ↦
      min_eq_left (by rw [Finset.mem_range] at hi; omega)), Finset.sum_range_id,
      show min (2 * n - 1) (2 * n - 2) = 2 * n - 2 by omega]
    have h2 : (2 * n - 1) * (2 * n - 1 - 1) / 2 = (n - 1) * (2 * n - 1) := by
      rw [show 2 * n - 1 - 1 = 2 * n - 2 from rfl, show 2 * n - 2 = 2 * (n - 1) by omega,
        show (2 * n - 1) * (2 * (n - 1)) = ((2 * n - 1) * (n - 1)) * 2 by ring,
        Nat.mul_div_cancel _ zero_lt_two, mul_comm]
    rw [h2]; zify [hn, show 2 ≤ 2 * n by omega, show 1 ≤ 2 * n by omega,
      show 2 * n ≤ 2 * (2 * n) by omega]; ring
  | succ N hN ih =>
    rw [Finset.sum_range_succ, ih, show min N (2 * n - 2) = 2 * n - 2 by omega]
    zify [hn, show 2 ≤ 2 * n by omega, show 2 * n ≤ 2 * N by omega,
      show 2 * n ≤ 2 * (N + 1) by omega]; ring

/-- The bounded-span graph `boundedSpanGraph N (2 * n - 2)` is ordered `nestedMatchingGraph n`-free
for every `1 ≤ n`. -/
theorem orderedFree_nestedMatchingGraph_boundedSpanGraph {N n : ℕ} (hn : 1 ≤ n) :
    (nestedMatchingGraph n).OrderedFree (boundedSpanGraph N (2 * n - 2)) := by
  rintro ⟨f⟩
  let u₀ : Fin (2 * n) := ⟨0, by omega⟩; let v₀ : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  have hadj : (nestedMatchingGraph n).Adj u₀ v₀ :=
    nestedMatchingGraph_adj_iff_add.mpr (by dsimp [u₀, v₀]; omega)
  have hspan := ((boundedSpanGraph_adj N (2 * n - 2)).mp (f.map_adj hadj)).2.2
  have hgap := strictMono_fin_add_sub_le f.strictMono (x := u₀) (y := v₀)
    (by change (0 : ℕ) ≤ 2 * n - 1; omega)
  dsimp [u₀, v₀] at hspan hgap; omega

private lemma card_upperEdges_eq_card_edgeFinset {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    #(Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ G.Adj p.1 p.2)) = #G.edgeFinset := by
  rw [← sum_leftDegree_eq_card_edgeFinset]
  have hL : ∀ v : Fin N, G.leftDegree v =
      #(Finset.univ.filter (fun u : Fin N ↦ u < v ∧ G.Adj u v)) := fun v ↦ by
    rw [leftDegree_def]; congr 1; ext u; simp [and_comm]
  simp_rw [hL, Finset.card_filter]; rw [← Finset.univ_product_univ, Finset.sum_product_right]

private lemma card_antiDiag_le {N n s : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (hfree : (nestedMatchingGraph n).OrderedFree G) :
    #(Finset.univ.filter (fun p : Fin N × Fin N ↦
        p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ p.1.val + p.2.val = s)) ≤
      min (n - 1) (min ((s + 1) / 2) ((2 * N - 1 - s) / 2)) := by
  let S := Finset.univ.filter (fun p : Fin N × Fin N ↦
    p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ p.1.val + p.2.val = s)
  have h1 : #S ≤ (s + 1) / 2 := by
    rw [← Finset.card_range ((s + 1) / 2)]
    refine Finset.card_le_card_of_injOn (fun p : Fin N × Fin N ↦ p.1.val) (fun p hp ↦ ?_)
      (fun p hp q hq hEq ↦ ?_)
    · have hp' := (Finset.mem_filter.mp hp).2
      have hlt : p.1.val < p.2.val := hp'.1; have hsum : p.1.val + p.2.val = s := hp'.2.2
      rw [Finset.mem_coe, Finset.mem_range]; dsimp; omega
    · dsimp at hEq; have hp' := (Finset.mem_filter.mp hp).2.2.2
      have hq' := (Finset.mem_filter.mp hq).2.2.2; exact Prod.ext (Fin.ext hEq) (Fin.ext (by omega))
  have h2 : #S ≤ (2 * N - 1 - s) / 2 := by
    rw [← Finset.card_range ((2 * N - 1 - s) / 2)]
    refine Finset.card_le_card_of_injOn (fun p : Fin N × Fin N ↦ N - 1 - p.2.val) (fun p hp ↦ ?_)
      (fun p hp q hq hEq ↦ ?_)
    · have hp' := (Finset.mem_filter.mp hp).2
      have hlt : p.1.val < p.2.val := hp'.1; have hsum : p.1.val + p.2.val = s := hp'.2.2
      have hpN := p.2.isLt; rw [Finset.mem_coe, Finset.mem_range]; dsimp; omega
    · dsimp at hEq; have hp' := (Finset.mem_filter.mp hp).2.2.2
      have hq' := (Finset.mem_filter.mp hq).2.2.2; have hpN := p.2.isLt; have hqN := q.2.isLt
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have h3 : #S ≤ n - 1 := by
    by_contra! hgt
    let T : Finset (Fin N) := S.image Prod.fst
    have hTcard : #T = #S := Finset.card_image_of_injOn fun p hp q hq hEq ↦ by
      have hp' := (Finset.mem_filter.mp hp).2.2.2; have hq' := (Finset.mem_filter.mp hq).2.2.2
      exact Prod.ext hEq (Fin.ext (by have := congrArg Fin.val hEq; omega))
    let e := T.orderEmbOfFin rfl
    let a : Fin n → Fin N := fun i ↦ e ⟨i.val, by omega⟩
    have ha_mono : StrictMono a := fun i j hij ↦ e.strictMono (Fin.lt_def.mpr (Fin.lt_def.mp hij))
    have hpair : ∀ i : Fin n, ∃ j : Fin N, i.val < n ∧ (a i, j) ∈ S := fun i ↦ by
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T rfl _)
      exact ⟨y, i.isLt, hxy⟩
    let b : Fin n → Fin N := fun i ↦ Classical.choose (hpair i)
    have hb_mem : ∀ i : Fin n, (a i, b i) ∈ S := fun i ↦ (Classical.choose_spec (hpair i)).2
    have hb_anti : StrictAnti b := fun i j hij ↦ by
      have h1 := (Finset.mem_filter.mp (hb_mem i)).2.2.2
      have h2 := (Finset.mem_filter.mp (hb_mem j)).2.2.2
      dsimp at h1 h2; have ha_lt := ha_mono hij; exact Fin.lt_def.mpr (by omega)
    exact hfree (isOrderedContained_nestedMatchingGraph_iff.mpr ⟨a, b, ha_mono, hb_anti, fun i ↦
      let hm := (Finset.mem_filter.mp (hb_mem i)).2; ⟨hm.1, hm.2.1⟩⟩)
  exact le_min h3 (le_min h1 h2)

private lemma sum_antiDiag_bound_eq {N n : ℕ} (hn : 1 ≤ n) (hN : 2 * n ≤ N) :
    ∑ s ∈ Finset.range (2 * N - 1),
        min (n - 1) (min ((s + 1) / 2) ((2 * N - 1 - s) / 2)) =
      (n - 1) * (2 * N - 2 * n + 1) := by
  have hsym : ∀ M : ℕ, 1 ≤ M →
      ∑ s ∈ Finset.range (2 * M - 1),
          min (n - 1) (min ((s + 1) / 2) ((2 * M - 1 - s) / 2)) =
        2 * ∑ s ∈ Finset.range (M - 1), min (n - 1) ((s + 1) / 2) + min (n - 1) (M / 2) := by
    intro M hM
    have hsplit : Finset.range (2 * M - 1) =
        Finset.range (M - 1) ∪ insert (M - 1) (Finset.Ico M (2 * M - 1)) := by
      ext s
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.range (M - 1)) (insert (M - 1) (Finset.Ico M (2 * M - 1))) :=
      Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
        simp only [Finset.mem_range] at hs₁; simp only [Finset.mem_insert, Finset.mem_Ico] at hs₂
        omega
    rw [hsplit, Finset.sum_union hdisj1,
      Finset.sum_insert (fun h ↦ by rw [Finset.mem_Ico] at h; omega)]
    have hleft : ∑ s ∈ Finset.range (M - 1),
          min (n - 1) (min ((s + 1) / 2) ((2 * M - 1 - s) / 2)) =
        ∑ s ∈ Finset.range (M - 1), min (n - 1) ((s + 1) / 2) := Finset.sum_congr rfl fun s hs ↦ by
      rw [Finset.mem_range] at hs; rw [min_eq_left (Nat.div_le_div_right (by omega))]
    have hmid : min (n - 1) (min ((M - 1 + 1) / 2) ((2 * M - 1 - (M - 1)) / 2)) =
        min (n - 1) (M / 2) := by
      congr 1; rw [show M - 1 + 1 = M by omega, show 2 * M - 1 - (M - 1) = M by omega, min_self]
    have hright : ∑ s ∈ Finset.Ico M (2 * M - 1),
          min (n - 1) (min ((s + 1) / 2) ((2 * M - 1 - s) / 2)) =
        ∑ s ∈ Finset.range (M - 1), min (n - 1) ((s + 1) / 2) := by
      refine Finset.sum_bij (fun s _ ↦ 2 * M - 2 - s)
        (fun s hs ↦ by rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega)
        (fun s₁ hs₁ s₂ hs₂ _ ↦ by rw [Finset.mem_Ico] at hs₁ hs₂; omega)
        (fun t ht ↦ by rw [Finset.mem_range] at ht
                       exact ⟨2 * M - 2 - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun s hs ↦ by rw [Finset.mem_Ico] at hs
                       rw [show 2 * M - 1 - s = (2 * M - 2 - s) + 1 by omega,
                         min_eq_right (Nat.div_le_div_right (by omega))])
    rw [hleft, hmid, hright]; ring
  rw [hsym N (by omega)]
  induction N, hN using Nat.le_induction with
  | base =>
    rw [show 2 * n / 2 = n by omega, show 2 * (2 * n) - 2 * n + 1 = 2 * n + 1 by omega]
    have hsum_k : ∀ k : ℕ, ∑ s ∈ Finset.range (2 * k + 1), (s + 1) / 2 = k * (k + 1) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
          show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega]; ring
    have hsum := hsum_k (n - 1)
    rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, show n - 1 + 1 = n by omega] at hsum
    rw [Finset.sum_congr rfl (fun s hs ↦ min_eq_right (by rw [Finset.mem_range] at hs; omega)),
      min_eq_left (Nat.sub_le n 1), hsum]; zify [hn]; ring
  | succ N hN ih =>
    rw [show N + 1 - 1 = (N - 1) + 1 by omega, Finset.sum_range_succ]
    have hmid1 : min (n - 1) (N / 2) = n - 1 := min_eq_left (by omega)
    have hterm : min (n - 1) (((N - 1) + 1) / 2) = n - 1 := by
      rw [show N - 1 + 1 = N by omega]; exact hmid1
    rw [hterm, show min (n - 1) ((N + 1) / 2) = n - 1 from min_eq_left (by omega)]
    rw [hmid1] at ih
    zify [hn, show 2 * n ≤ 2 * N by omega, show 2 * n ≤ 2 * (N + 1) by omega] at ih ⊢; linarith

/-- **Dujmović–Wood ordered Turán formula for nested matchings:** For `1 ≤ n` and `2 * n ≤ N`,
`orderedTuranNumber N (nestedMatchingGraph n) = (n - 1) * (2 * N - 2 * n + 1)`. -/
@[simp]
theorem orderedTuranNumber_nestedMatchingGraph {N n : ℕ} (hn : 1 ≤ n) (hN : 2 * n ≤ N) :
    orderedTuranNumber N (nestedMatchingGraph n) = (n - 1) * (2 * N - 2 * n + 1) := by
  refine le_antisymm ?_ ?_
  · rw [orderedTuranNumber_le_iff]; intro G _ hfree; classical
    let E := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ G.Adj p.1 p.2)
    have hEcard : #E = #G.edgeFinset := by convert card_upperEdges_eq_card_edgeFinset G
    have hmap : ∀ p ∈ E, p.1.val + p.2.val ∈ Finset.range (2 * N - 1) := fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      have hlt : p.1.val < p.2.val := hp'.1; have hpN := p.2.isLt; rw [Finset.mem_range]; omega
    have hpart := Finset.card_eq_sum_card_fiberwise hmap; rw [hEcard] at hpart; rw [hpart]
    refine (Finset.sum_le_sum fun s _ ↦ ?_).trans_eq (sum_antiDiag_bound_eq hn hN)
    refine le_trans (le_of_eq ?_) (card_antiDiag_le hn hfree)
    congr 1; ext p; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  · rw [← card_edgeFinset_boundedSpanGraph hn hN]
    exact card_edgeFinset_le_orderedTuranNumber
      (orderedFree_nestedMatchingGraph_boundedSpanGraph hn)

/-- Small-host evaluation: if `N < 2 * n`, then
`orderedTuranNumber N (nestedMatchingGraph n) = N.choose 2`. -/
theorem orderedTuranNumber_nestedMatchingGraph_of_lt {N n : ℕ} (hN : N < 2 * n) :
    orderedTuranNumber N (nestedMatchingGraph n) = N.choose 2 :=
  orderedTuranNumber_eq_choose_two_of_lt (nestedMatchingGraph n) (by simpa using hN)

end OrderedTuranNestedMatching

/-! ### 4. Queue graphs and chromatic numbers -/

section QueueGraphs

/-- A `k`-queue graph is an ordered graph avoiding the nested matching `nestedMatchingGraph (k + 1)`
of size `k + 1`. -/
def IsQueueGraph {V : Type*} [Preorder V] (k : ℕ) (G : SimpleGraph V) : Prop :=
  (nestedMatchingGraph (k + 1)).OrderedFree G

/-- Definitional expansion of `SimpleGraph.IsQueueGraph`. -/
theorem isQueueGraph_def {V : Type*} [Preorder V] (k : ℕ) (G : SimpleGraph V) :
    IsQueueGraph k G = (nestedMatchingGraph (k + 1)).OrderedFree G := rfl

/-- Characterization of `SimpleGraph.IsQueueGraph`. -/
theorem isQueueGraph_iff {V : Type*} [Preorder V] {k : ℕ} {G : SimpleGraph V} :
    IsQueueGraph k G ↔ (nestedMatchingGraph (k + 1)).OrderedFree G := Iff.rfl

/-- Passing to a subgraph preserves the `k`-queue property. -/
theorem IsQueueGraph.mono {V : Type*} [Preorder V] {k : ℕ} {G₁ G₂ : SimpleGraph V}
    (h : IsQueueGraph k G₂) (hle : G₁ ≤ G₂) : IsQueueGraph k G₁ := OrderedFree.mono h hle

/-- Increasing the queue parameter preserves the `k`-queue property. -/
theorem IsQueueGraph.of_le {V : Type*} [Preorder V] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {G : SimpleGraph V} (h : IsQueueGraph k₁ G) : IsQueueGraph k₂ G :=
  (nestedMatchingGraph_isOrderedContained_of_le (Nat.add_le_add_right hk 1)).orderedFree h

/-- Every induced subgraph of a `k`-queue graph is a `k`-queue graph. -/
theorem IsQueueGraph.induce {V : Type*} [Preorder V] {k : ℕ} {G : SimpleGraph V}
    (hG : IsQueueGraph k G) (s : Set V) : IsQueueGraph k (G.induce s) :=
  fun h ↦ hG (h.trans (.induce G s))

/-- Order isomorphisms preserve the `k`-queue property. -/
theorem isQueueGraph_map_orderIso_iff {V V' : Type*} [Preorder V] [Preorder V'] {k : ℕ}
    {G : SimpleGraph V} (e : V ≃o V') : IsQueueGraph k (G.map e.toEquiv) ↔ IsQueueGraph k G :=
  orderedFree_map_orderIso_iff e

/-- On a linearly ordered vertex set, `0`-queue graphs are precisely edgeless graphs `⊥`. -/
@[simp]
theorem isQueueGraph_zero_iff {V : Type*} [LinearOrder V] {G : SimpleGraph V} :
    IsQueueGraph 0 G ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ orderedFree_bot (nestedMatchingGraph_ne_bot le_rfl)⟩
  ext u v; simp only [bot_adj, iff_false]; intro huv
  wlog hlt : u < v generalizing u v
  · exact this v u huv.symm ((lt_or_gt_of_ne huv.ne).resolve_left hlt)
  exact h (isOrderedContained_nestedMatchingGraph_iff.mpr ⟨fun _ ↦ u, fun _ ↦ v,
    fun _ _ h' ↦ absurd h' (by omega), fun _ _ h' ↦ absurd h' (by omega), fun _ ↦ ⟨hlt, huv⟩⟩)

/-- Every finite `k`-queue graph (`1 ≤ k`) is `(4 * k)`-colorable (Dujmović–Wood degeneracy
bound). -/
theorem IsQueueGraph.colorable_four_mul {V : Type*} [Finite V] [LinearOrder V] {k : ℕ}
    (hk : 1 ≤ k) {G : SimpleGraph V} (hG : IsQueueGraph k G) : G.Colorable (4 * k) := by
  classical
  refine colorable_of_forall_nonempty_exists_ncard_lt (by omega) fun S hS ↦ ?_
  have : Fintype S := Fintype.ofFinite S
  set N := Fintype.card S
  by_cases hN : 2 * (k + 1) ≤ N
  · let e : S ≃o Fin N := (Fintype.orderIsoFinOfCardEq S rfl).symm
    let H : SimpleGraph (Fin N) := (G.induce S).map e.toEquiv
    have hedge : #H.edgeFinset ≤ k * (2 * N - 2 * (k + 1) + 1) := by
      have hle := card_edgeFinset_le_orderedTuranNumber
        ((isQueueGraph_map_orderIso_iff e).mpr (hG.induce S))
      rwa [orderedTuranNumber_nestedMatchingGraph (by omega) hN, Nat.add_sub_cancel] at hle
    by_contra! hdeg
    have hdegH : ∀ x : Fin N, 4 * k ≤ H.degree x := fun x ↦ by
      let v := e.symm x
      have himg : (fun w : S ↦ (w : V)) '' ((G.induce S).neighborSet v) = {w ∈ S | G.Adj v.val w} :=
        by ext w; exact ⟨fun ⟨⟨u, hu⟩, hvu, huw⟩ ↦ huw ▸ ⟨hu, hvu⟩,
          fun ⟨hwS, hvw⟩ ↦ ⟨⟨w, hwS⟩, hvw, rfl⟩⟩
      have hcard_nb : {w ∈ S | G.Adj v.val w}.ncard = (G.induce S).degree v := by
        rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
          ← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
        congr 1; exact (coe_neighborFinset _ _).symm
      have hiso : H.degree x = (G.induce S).degree v := by
        have h1 : (Iso.map e.toEquiv (G.induce S)) v = x := e.apply_symm_apply x
        rw [← h1]; exact (Iso.map e.toEquiv (G.induce S)).degree_eq v
      rw [hiso, ← hcard_nb]; exact hdeg v.val v.property
    have hsum : 4 * k * N ≤ 2 * #H.edgeFinset := calc
      4 * k * N = ∑ _ : Fin N, 4 * k := by simp [mul_comm]
      _ ≤ ∑ x : Fin N, H.degree x := Finset.sum_le_sum fun x _ ↦ hdegH x
      _ = 2 * #H.edgeFinset := H.sum_degrees_eq_twice_card_edges
    have hneg : 2 * (k * (2 * N - 2 * (k + 1) + 1)) < 4 * k * N := by
      zify [hk, show 2 * (k + 1) ≤ 2 * N by omega]; nlinarith
    omega
  · obtain ⟨v, hv⟩ := hS; refine ⟨v, hv, ?_⟩
    have hsub : {w ∈ S | G.Adj v w} ⊆
        (((Finset.univ.erase (⟨v, hv⟩ : S)).image Subtype.val : Finset V) : Set V) :=
      fun w ⟨hwS, hvw⟩ ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨w, hwS⟩, Finset.mem_erase.mpr
        ⟨fun hEq ↦ hvw.ne (congrArg Subtype.val hEq).symm, Finset.mem_univ _⟩, rfl⟩)
    have hnc : {w ∈ S | G.Adj v w}.ncard ≤ N - 1 :=
      (Set.ncard_le_ncard hsub).trans ((Set.ncard_coe_finset _).le.trans (Finset.card_image_le.trans
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ])))
    omega

private def preferPrevForb {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (c : ℕ → Fin 3) (v : ℕ) (hv : v < N) : Finset (Fin 3) :=
  ((Finset.Iio ⟨v, hv⟩).filter (fun u ↦ G.Adj u ⟨v, hv⟩)).image (fun u ↦ c u.val)

private def preferPrevColor {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (v : ℕ) : Fin 3 :=
  match v with
  | 0 => 0
  | v + 1 =>
    if hv : v + 1 < N then
      let forb := ((Finset.Iio ⟨v + 1, hv⟩).filter (fun u ↦ G.Adj u ⟨v + 1, hv⟩)).attach.image
        (fun u ↦ preferPrevColor G u.val.val)
      let prev := preferPrevColor G v
      if prev ∉ forb then prev
      else if hne : (Finset.univ \ forb).Nonempty then (Finset.univ \ forb).min' hne else 0
    else 0
termination_by v
decreasing_by
  · exact Fin.lt_def.mp (Finset.mem_Iio.mp (Finset.mem_filter.mp u.property).1)
  · exact Nat.lt_succ_self v

private lemma preferPrevColor_succ_eq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (v : ℕ) (hv : v + 1 < N) :
    preferPrevColor G (v + 1) =
      let forb := preferPrevForb G (preferPrevColor G) (v + 1) hv
      if preferPrevColor G v ∉ forb then preferPrevColor G v
      else if hne : (Finset.univ \ forb).Nonempty then (Finset.univ \ forb).min' hne else 0 := by
  have hforb : ((Finset.Iio ⟨v + 1, hv⟩).filter (fun u ↦ G.Adj u ⟨v + 1, hv⟩)).attach.image
      (fun u ↦ preferPrevColor G u.val.val) = preferPrevForb G (preferPrevColor G) (v + 1) hv := by
    ext x; simp [preferPrevForb]
  rw [preferPrevColor]; simp only [hv, ↓reduceDIte, hforb]

private lemma preferPrevColor_const_of_no_change {c : ℕ → Fin 3} {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ x, a ≤ x → x < b → c x = c (x + 1)) : c a = c b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    exact (ih fun x hx1 hx2 ↦ hno x hx1 (Nat.lt_succ_of_lt hx2)).trans
      (hno b hab (Nat.lt_succ_self b))

private lemma preferPrevColor_card_image_Ico_le_two {c : ℕ → Fin 3} {u₀ v : ℕ}
    (huniq : ∀ x₁ x₂, u₀ ≤ x₁ → x₁ < x₂ → x₂ + 1 < v →
      c x₁ ≠ c (x₁ + 1) → c x₂ ≠ c (x₂ + 1) → False) :
    #((Finset.Ico u₀ v).image c) ≤ 2 := by
  by_cases hex : ∃ x₁, u₀ ≤ x₁ ∧ x₁ + 1 < v ∧ c x₁ ≠ c (x₁ + 1)
  · obtain ⟨x₁, hx₁_lo, hx₁_hi, hx₁_chg⟩ := hex
    have hsub : (Finset.Ico u₀ v).image c ⊆ {c x₁, c (x₁ + 1)} := by
      rintro col hcol; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hcol
      rw [Finset.mem_Ico] at hy; rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hyx : y ≤ x₁
      · exact Or.inl (preferPrevColor_const_of_no_change hyx fun x hx1 hx2 ↦ by
          by_contra hchg; exact huniq x x₁ (hy.1.trans hx1) hx2 hx₁_hi hchg hx₁_chg)
      · exact Or.inr (preferPrevColor_const_of_no_change (show x₁ + 1 ≤ y by omega) fun x hx1
          hx2 ↦ by by_contra hchg; exact huniq x₁ x hx₁_lo (by omega) (by omega) hx₁_chg hchg).symm
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · push Not at hex
    have hsub : (Finset.Ico u₀ v).image c ⊆ {c u₀} := fun col hcol ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hcol; rw [Finset.mem_Ico] at hy
      exact Finset.mem_singleton.mpr
        (preferPrevColor_const_of_no_change hy.1 fun x hx1 hx2 ↦ hex x hx1 (by omega)).symm
    exact (Finset.card_le_card hsub).trans (by simp)

private lemma colorable_three_fin {N : ℕ} {G : SimpleGraph (Fin N)}
    (hG : IsQueueGraph 1 G) : G.Colorable 3 := by
  classical
  let c := preferPrevColor G
  have huniq : ∀ v (hv : v < N) u₀ (hu₀ : u₀ < v),
      (∃ w : Fin N, v ≤ w.val ∧ G.Adj ⟨u₀, lt_trans hu₀ hv⟩ w) →
      ∀ x₁ x₂, u₀ ≤ x₁ → x₁ < x₂ → x₂ + 1 < v → c x₁ ≠ c (x₁ + 1) → c x₂ ≠ c (x₂ + 1) → False := by
    intro v; induction v with
    | zero => intro _ u₀ hu₀; omega
    | succ v ih =>
      intro hv1 u₀ hu₀ ⟨w, hw, hadjw⟩ x₁ x₂ hx₁ h12 hx₂ hchg1 hchg2
      have hv : v < N := by omega
      have ih' := ih hv u₀ (by omega) ⟨w, by omega, hadjw⟩
      rcases lt_or_eq_of_le (show x₂ + 1 ≤ v by omega) with hlt | heq
      · exact ih' x₁ x₂ hx₁ h12 hlt hchg1 hchg2
      · have hx₂_eq : x₂ = v - 1 := by omega
        have hx₁_lt : x₁ + 1 < v := by omega
        have hcu₀ : c u₀ = c x₁ := preferPrevColor_const_of_no_change hx₁ fun x hx_lo hx_hi ↦ by
          by_contra hchg; exact ih' x x₁ hx_lo hx_hi hx₁_lt hchg hchg1
        have hcv1 : c (x₁ + 1) = c (v - 1) :=
          preferPrevColor_const_of_no_change (by omega) fun x hx_lo hx_hi ↦ by
            by_contra hchg; exact ih' x₁ x hx₁ (by omega) (by omega) hchg1 hchg
        have hcv_ne : c (v - 1) ≠ c v := by
          have h1 := hchg2; rw [hx₂_eq, show v - 1 + 1 = v by omega] at h1; exact h1
        have hforb : c (v - 1) ∈ preferPrevForb G c v hv := by
          by_contra hnot; have hv' : (v - 1) + 1 = v := by omega
          have hnot' : preferPrevColor G (v - 1) ∉
              preferPrevForb G (preferPrevColor G) ((v - 1) + 1) (by omega) := by
            simpa only [hv'] using hnot
          have hcv : c v = c (v - 1) := by
            change preferPrevColor G v = preferPrevColor G (v - 1)
            conv_lhs => rw [← hv']
            rw [preferPrevColor_succ_eq G (v - 1) (by omega)]; dsimp only; split_ifs; rfl
          exact hcv_ne hcv.symm
        obtain ⟨u₂, hu₂, hcu₂⟩ := Finset.mem_image.mp hforb
        rw [Finset.mem_filter, Finset.mem_Iio] at hu₂
        have hu₂_lt : u₂.val < v := Fin.lt_def.mp hu₂.1
        rcases lt_trichotomy u₂.val u₀ with hu₂_lt' | hu₂_eq | hu₂_gt
        · have hcu₂' : c u₂.val = c x₁ :=
            preferPrevColor_const_of_no_change (by omega) fun x hx_lo hx_hi ↦ by
              by_contra hchg
              exact ih hv u₂.val hu₂_lt ⟨⟨v, hv⟩, le_rfl, hu₂.2⟩ x x₁ hx_lo hx_hi hx₁_lt hchg hchg1
          exact hchg1 (hcu₂'.symm.trans (hcu₂.trans hcv1.symm))
        · exact hchg1 (hcu₀.symm.trans (hu₂_eq ▸ hcu₂) |>.trans hcv1.symm)
        · refine hG (isOrderedContained_nestedMatchingGraph_iff.mpr
            ⟨![⟨u₀, by omega⟩, u₂], ![w, ⟨v, hv⟩],
              fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def],
              fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def], fun i ↦ ?_⟩)
          fin_cases i
          · exact ⟨Fin.lt_def.mpr (by dsimp; omega), hadjw⟩
          · exact ⟨Fin.lt_def.mpr hu₂_lt, hu₂.2⟩
  have hnot : ∀ (v : ℕ) (hv : v < N), c v ∉ preferPrevForb G c v hv := by
    intro v hv; cases v with
    | zero =>
      intro hmem; obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hmem
      have hlt : u.val < 0 := Fin.lt_def.mp (Finset.mem_Iio.mp (Finset.mem_filter.mp hu).1); omega
    | succ v =>
      let forb := preferPrevForb G c (v + 1) hv
      have hcard : #forb ≤ 2 := by
        by_cases hne : ((Finset.Iio ⟨v + 1, hv⟩).filter (fun u ↦ G.Adj u ⟨v + 1, hv⟩)).Nonempty
        · let S := (Finset.Iio ⟨v + 1, hv⟩).filter (fun u ↦ G.Adj u ⟨v + 1, hv⟩)
          let u₀ := S.min' hne
          have hu₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
          have hu₀_lt : u₀.val < v + 1 := Fin.lt_def.mp (Finset.mem_Iio.mp hu₀_mem.1)
          have hsub : forb ⊆ (Finset.Ico u₀.val (v + 1)).image c := fun col hcol ↦ by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hcol
            exact Finset.mem_image.mpr ⟨u.val, Finset.mem_Ico.mpr ⟨Finset.min'_le S u hu,
              Fin.lt_def.mp (Finset.mem_Iio.mp (Finset.mem_filter.mp hu).1)⟩, rfl⟩
          exact (Finset.card_le_card hsub).trans (preferPrevColor_card_image_Ico_le_two
            (huniq (v + 1) hv u₀.val hu₀_lt ⟨⟨v + 1, hv⟩, le_rfl, hu₀_mem.2⟩))
        · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [forb, preferPrevForb, hne]
      have hdiff : (Finset.univ \ forb).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 3)) forb
        have : #(Finset.univ : Finset (Fin 3)) = 3 := Finset.card_fin 3
        have : #(Finset.univ ∩ forb) ≤ #forb := Finset.card_le_card Finset.inter_subset_right; omega
      change preferPrevColor G (v + 1) ∉ forb; rw [preferPrevColor_succ_eq G v hv]; dsimp only
      by_cases hcv : preferPrevColor G v ∉ forb
      · dsimp only [forb, c] at hcv; simp only [hcv]; exact hcv
      · dsimp only [forb, c] at hcv hdiff; simp only [hcv, ↓reduceIte, hdiff, ↓reduceDIte]
        exact (Finset.mem_sdiff.mp (Finset.min'_mem (Finset.univ \ forb) hdiff)).2
  refine ⟨Coloring.mk (fun v ↦ c v.val) fun {u v} huv hEq ↦ ?_⟩
  rcases lt_or_gt_of_ne huv.ne with hlt | hgt
  · exact hnot v.val v.isLt (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
      ⟨Finset.mem_Iio.mpr hlt, huv⟩, hEq⟩)
  · exact hnot u.val u.isLt (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
      ⟨Finset.mem_Iio.mpr hgt, huv.symm⟩, hEq.symm⟩)

/-- **Dujmović–Wood `1`-queue 3-colorability theorem:** Every finite `1`-queue graph
(ordered `nestedMatchingGraph 2`-free graph) is `3`-colorable. -/
theorem IsQueueGraph.colorable_three {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (hG : IsQueueGraph 1 G) : G.Colorable 3 := by
  classical
  have := Fintype.ofFinite V
  let e : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq V rfl).symm
  exact (colorable_three_fin ((isQueueGraph_map_orderIso_iff e).mpr hG)).of_hom
    (Iso.map e.toEquiv G).toHom

/-- The maximum chromatic number `χ_k` over all finite `k`-queue graphs. -/
noncomputable def maxQueueChromaticNumber (k : ℕ) : ℕ :=
  sSup { c : ℕ | ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
    IsQueueGraph k G ∧ G.chromaticNumber = (c : ℕ∞) }

/-- Definitional expansion of `SimpleGraph.maxQueueChromaticNumber`. -/
theorem maxQueueChromaticNumber_def (k : ℕ) :
    maxQueueChromaticNumber k = sSup { c : ℕ | ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      IsQueueGraph k G ∧ G.chromaticNumber = (c : ℕ∞) } := rfl

private lemma queueChromaticSet_nonempty (k : ℕ) :
    { c : ℕ | ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      IsQueueGraph k G ∧ G.chromaticNumber = (c : ℕ∞) }.Nonempty :=
  ⟨1, 1, ⊥, orderedFree_bot (nestedMatchingGraph_ne_bot (by omega)), chromaticNumber_bot⟩

private lemma chromaticNumber_bot_le_one (N : ℕ) :
    (⊥ : SimpleGraph (Fin N)).chromaticNumber ≤ 1 := by
  rcases isEmpty_or_nonempty (Fin N) with hE | hNE
  · rw [chromaticNumber_eq_zero_of_isEmpty]; exact zero_le_one
  · rw [chromaticNumber_bot]

/-- The set of chromatic numbers of finite `k`-queue graphs is bounded above. -/
theorem bddAbove_queueChromaticSet (k : ℕ) :
    BddAbove { c : ℕ | ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      IsQueueGraph k G ∧ G.chromaticNumber = (c : ℕ∞) } := by
  refine ⟨max 1 (4 * k), fun c ⟨N, G, hG, hχ⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [isQueueGraph_zero_iff] at hG; subst hG
    have hle := chromaticNumber_bot_le_one N
    rw [hχ, ← Nat.cast_one, Nat.cast_le] at hle; exact hle.trans (le_max_left 1 0)
  · have hle : G.chromaticNumber ≤ (4 * k : ℕ) := (hG.colorable_four_mul hk).chromaticNumber_le
    rw [hχ, Nat.cast_le] at hle; exact hle.trans (le_max_right 1 (4 * k))

private lemma maxQueueChromaticNumber_mem (k : ℕ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      IsQueueGraph k G ∧ G.chromaticNumber = (maxQueueChromaticNumber k : ℕ∞) :=
  Nat.sSup_mem (queueChromaticSet_nonempty k) (bddAbove_queueChromaticSet k)

/-- Every finite `k`-queue graph has chromatic number at most `maxQueueChromaticNumber k`. -/
theorem chromaticNumber_le_maxQueueChromaticNumber {V : Type*} [Finite V] [LinearOrder V]
    {k : ℕ} {G : SimpleGraph V} (hG : IsQueueGraph k G) :
    G.chromaticNumber ≤ (maxQueueChromaticNumber k : ℕ∞) := by
  classical
  have := Fintype.ofFinite V
  let e : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq V rfl).symm
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEquiv
  have hne : G'.chromaticNumber ≠ ⊤ := chromaticNumber_ne_top_iff_exists.mpr
    ⟨Fintype.card (Fin (Fintype.card V)), G'.colorable_of_fintype⟩
  have hχ : G.chromaticNumber = G'.chromaticNumber :=
    le_antisymm (chromaticNumber_mono_of_hom (Iso.map e.toEquiv G).toHom)
      (chromaticNumber_mono_of_hom (Iso.map e.toEquiv G).symm.toHom)
  rw [hχ, ← ENat.natCast_toNat hne, Nat.cast_le]
  exact le_csSup (bddAbove_queueChromaticSet k) ⟨Fintype.card V, G',
    (isQueueGraph_map_orderIso_iff e).mpr hG, (ENat.natCast_toNat hne).symm⟩

/-- Threshold characterization of `maxQueueChromaticNumber k ≤ m`. -/
theorem maxQueueChromaticNumber_le_iff {k m : ℕ} :
    maxQueueChromaticNumber k ≤ m ↔
      ∀ (N : ℕ) (G : SimpleGraph (Fin N)), IsQueueGraph k G → G.chromaticNumber ≤ (m : ℕ∞) :=
  ⟨fun hm _ _ hG ↦ (chromaticNumber_le_maxQueueChromaticNumber hG).trans (Nat.cast_le.mpr hm),
    fun h ↦ by
      obtain ⟨N, G, hG, hχ⟩ := maxQueueChromaticNumber_mem k
      have hle := h N G hG; rwa [hχ, Nat.cast_le] at hle⟩

/-- Lower-bound characterization of `m ≤ maxQueueChromaticNumber k`. -/
theorem le_maxQueueChromaticNumber_iff {k m : ℕ} :
    m ≤ maxQueueChromaticNumber k ↔
      ∃ (N : ℕ) (G : SimpleGraph (Fin N)), IsQueueGraph k G ∧ (m : ℕ∞) ≤ G.chromaticNumber :=
  ⟨fun hm ↦ let ⟨N, G, hG, hχ⟩ := maxQueueChromaticNumber_mem k
      ⟨N, G, hG, hχ ▸ Nat.cast_le.mpr hm⟩,
    fun ⟨_, _, hG, hm⟩ ↦ Nat.cast_le.mp (hm.trans (chromaticNumber_le_maxQueueChromaticNumber hG))⟩

private lemma isQueueGraph_top_of_lt (k : ℕ) {N : ℕ} (hN : N < 2 * (k + 1)) :
    IsQueueGraph k (⊤ : SimpleGraph (Fin N)) := by
  intro ⟨f⟩; have hc := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hc; omega

/-- Exact evaluation: `maxQueueChromaticNumber 0 = 1`. -/
@[simp]
theorem maxQueueChromaticNumber_zero : maxQueueChromaticNumber 0 = 1 :=
  le_antisymm (maxQueueChromaticNumber_le_iff.mpr fun N G hG ↦ by
      rw [isQueueGraph_zero_iff] at hG; subst hG; exact chromaticNumber_bot_le_one N)
    (le_maxQueueChromaticNumber_iff.mpr
      ⟨1, ⊥, isQueueGraph_zero_iff.mpr rfl, by simp [chromaticNumber_bot]⟩)

/-- Exact evaluation: `maxQueueChromaticNumber 1 = 3` (Dujmović–Wood). -/
@[simp]
theorem maxQueueChromaticNumber_one : maxQueueChromaticNumber 1 = 3 :=
  le_antisymm
    (maxQueueChromaticNumber_le_iff.mpr fun _ _ hG ↦ hG.colorable_three.chromaticNumber_le)
    (le_maxQueueChromaticNumber_iff.mpr ⟨3, ⊤, isQueueGraph_top_of_lt 1 (by omega),
      by rw [chromaticNumber_top, Fintype.card_fin]⟩)

/-- General bounds on the maximum chromatic number of `k`-queue graphs (`1 ≤ k`):
`2 * k + 1 ≤ maxQueueChromaticNumber k ≤ 4 * k`. -/
theorem maxQueueChromaticNumber_bounds {k : ℕ} (hk : 1 ≤ k) :
    2 * k + 1 ≤ maxQueueChromaticNumber k ∧ maxQueueChromaticNumber k ≤ 4 * k :=
  ⟨le_maxQueueChromaticNumber_iff.mpr ⟨2 * k + 1, ⊤, isQueueGraph_top_of_lt k (by omega),
      by rw [chromaticNumber_top, Fintype.card_fin]⟩,
    maxQueueChromaticNumber_le_iff.mpr fun _ _ hG ↦ (hG.colorable_four_mul hk).chromaticNumber_le⟩

end QueueGraphs

end SimpleGraph
