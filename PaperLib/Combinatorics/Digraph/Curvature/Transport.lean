module

public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.MeasureTheory.OptimalTransport.ArensEells
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Topology.MetricSpace.WeakMetric
public import PaperLib.Topology.MetricSpace.QuasiMetric.Basic
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Combinatorics.Quiver.Path.Weight

open scoped NNReal

/-!
# Directed Shortest-Path Metrics, Lipschitz Potentials, and 1-Wasserstein Duality

This module develops asymmetric directed shortest-path metrics, directed $c$-Lipschitz potentials,
and finite $1$-Wasserstein optimal transport duality on directed graphs (`Digraph V`):

1. **Directed metrics (`Digraph.IsDirectedMetric`) and shortest-path distance
   (`Digraph.weightedDist`)**:
   axiomatizes directed metrics (zero diagonal, strict positivity off-diagonal, and the directed
   triangle inequality), defines `Digraph.weightedPathLength` and `Digraph.weightedDist` for
   positive arc lengths on `TauCeti.ArrowWalk D.AdjHom`, proves path attainment and the directed
   metric axioms under `Digraph.IsStronglyConnected`, and bridges unit arc lengths to
   `Digraph.dist`.
2. **Directed $c$-Lipschitz functions and compactness (`Digraph.DirectedLipschitz`,
   `Digraph.directedDiam`)**:
   formalizes $f(y) - f(x) \le c \, d(x, y)$, establishes the uniform bound
   $|f(x) - f(x_0)| \le \mathrm{diam}(V, d)$ for $1$-Lipschitz functions, and proves compactness
   of the basepoint-normalized class $\{f \in \mathrm{Lip}_1(V, d) \mid f(x_0) = 0\}$.
3. **Directed $1$-Wasserstein distance and Kantorovich–Rubinstein duality
   (`Digraph.directedWasserstein`)**:
   defines `Digraph.directedWasserstein` via `TauCeti.TransportMatrix`, establishes primal and dual
   attainment alongside strong Kantorovich–Rubinstein duality over `Digraph.DirectedLipschitz d 1`,
   and deduces nonnegativity, Dirac evaluation, the directed triangle inequality, and joint
   convexity under `Digraph.pmfConvexComb`.
4. **Non-vacuity and asymmetry witnesses**:
   verifies strict asymmetry, unit-length agreement with `Digraph.dist`, and exact $1$-Wasserstein
   transport on the directed $3$-cycle.

## Main declarations

- `Digraph.IsDirectedMetric`, `Digraph.isDirectedMetric_def`, `Digraph.isDirectedMetric_iff`,
  `Digraph.IsDirectedMetric.nonneg`, `Digraph.IsDirectedMetric.eq_zero_iff`,
  `Digraph.IsDirectedMetric.pos_iff`
- `Digraph.weightedPathLength`, `Digraph.weightedDist`, `Digraph.weightedDist_def`,
  `Digraph.weightedDist_nonneg`, `Digraph.weightedDist_self`,
  `Digraph.IsStronglyConnected.exists_isPath_weightedPathLength_eq_weightedDist`,
  `Digraph.weightedDist_le_weightedPathLength`, `Digraph.weightedDist_le_of_adj`,
  `Digraph.IsStronglyConnected.weightedDist_triangle`,
  `Digraph.IsStronglyConnected.weightedDist_pos_of_ne`,
  `Digraph.IsStronglyConnected.isDirectedMetric_weightedDist`,
  `Digraph.IsStronglyConnected.weightedDist_unit_eq_dist`
- `Digraph.DirectedLipschitz`, `Digraph.directedLipschitz_def`, `Digraph.directedLipschitz_iff`,
  `Digraph.directedLipschitz_const_add`, `Digraph.directedLipschitz_add_const`,
  `Digraph.directedLipschitz_of_isDirectedMetric_apply`, `Digraph.directedDiam`,
  `Digraph.directedDiam_def`, `Digraph.directedDiam_nonneg`, `Digraph.le_directedDiam`,
  `Digraph.abs_sub_le_directedDiam_of_directedLipschitz`,
  `Digraph.abs_le_directedDiam_of_directedLipschitz_zero`, `Digraph.isClosed_directedLipschitz`,
  `Digraph.isCompact_directedLipschitz_zero`
- `Digraph.pmfConvexComb`, `Digraph.pmfConvexComb_apply`, `Digraph.directedWasserstein`,
  `Digraph.directedWasserstein_def`, `Digraph.directedWasserstein_le_cost`,
  `Digraph.exists_transportMatrix_cost_eq_directedWasserstein`,
  `Digraph.sum_mul_sub_le_directedWasserstein`,
  `Digraph.exists_directedLipschitz_sum_mul_sub_eq_directedWasserstein`,
  `Digraph.directedWasserstein_eq_sSup_directedLipschitz`, `Digraph.directedWasserstein_nonneg`,
  `Digraph.directedWasserstein_self`, `Digraph.directedWasserstein_pure`,
  `Digraph.directedWasserstein_triangle`, `Digraph.directedWasserstein_convex`
- `Digraph.exists_fin3_weightedDist_and_wasserstein_asymm`

## References

* Shuliang Bai, Rui Li, Shuang Liu, Xin Lai, *Ricci Flow on Weighted Digraphs with Balancing
  Factor*, arXiv:2509.19989 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Function Relation Set TauCeti
open scoped BigOperators ENNReal

namespace Digraph

/-! ### 1. Directed Metrics and Shortest-Path Distances -/

section DirectedMetric

variable {V : Type*}

/-- A binary function `d : V → V → ℝ` is a **directed metric** if it vanishes on the diagonal,
is strictly positive off the diagonal, and satisfies the directed triangle inequality. -/
class IsDirectedMetric {V : Type*} (d : V → V → ℝ) : Prop where
  /-- Zero distance from any vertex to itself. -/
  self_eq_zero : ∀ x : V, d x x = 0
  /-- Strict positivity of distance between distinct vertices. -/
  pos_of_ne : ∀ ⦃x y : V⦄, x ≠ y → 0 < d x y
  /-- Directed triangle inequality `d x z ≤ d x y + d y z`. -/
  triangle : ∀ x y z : V, d x z ≤ d x y + d y z

/-- Characterization of `Digraph.IsDirectedMetric`. -/
@[grind =]
theorem isDirectedMetric_iff (d : V → V → ℝ) :
    IsDirectedMetric d ↔
      (∀ x : V, d x x = 0) ∧ (∀ ⦃x y : V⦄, x ≠ y → 0 < d x y) ∧
        (∀ x y z : V, d x z ≤ d x y + d y z) :=
  ⟨fun h ↦ ⟨h.self_eq_zero, h.pos_of_ne, h.triangle⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Definitional unfolding of `Digraph.IsDirectedMetric`. -/
theorem isDirectedMetric_def (d : V → V → ℝ) :
    IsDirectedMetric d =
      ((∀ x : V, d x x = 0) ∧ (∀ ⦃x y : V⦄, x ≠ y → 0 < d x y) ∧
        (∀ x y z : V, d x z ≤ d x y + d y z)) :=
  propext (isDirectedMetric_iff d)

/-- Every directed metric is everywhere nonnegative. -/
theorem IsDirectedMetric.nonneg (d : V → V → ℝ) [IsDirectedMetric d] (x y : V) :
    0 ≤ d x y := by
  by_cases h : x = y
  · subst h
    simp [IsDirectedMetric.self_eq_zero]
  · exact (IsDirectedMetric.pos_of_ne h).le

/-- In a directed metric, distance vanishes if and only if the endpoints coincide. -/
theorem IsDirectedMetric.eq_zero_iff (d : V → V → ℝ) [IsDirectedMetric d] {x y : V} :
    d x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    exact (IsDirectedMetric.pos_of_ne hne).ne' h
  · subst h
    exact IsDirectedMetric.self_eq_zero x

/-- In a directed metric, distance is strictly positive if and only if the endpoints differ. -/
theorem IsDirectedMetric.pos_iff (d : V → V → ℝ) [IsDirectedMetric d] {x y : V} :
    0 < d x y ↔ x ≠ y :=
  ⟨fun h hxy ↦ by subst hxy; simp [IsDirectedMetric.self_eq_zero] at h,
    fun hne ↦ IsDirectedMetric.pos_of_ne hne⟩

/-- Every `Digraph.IsDirectedMetric` is a `Metric.IsWeakMetric`. -/
theorem IsDirectedMetric.isWeakMetric (d : V → V → ℝ) [hd : IsDirectedMetric d] :
    Metric.IsWeakMetric d :=
  ⟨⟨⟨IsDirectedMetric.nonneg d, hd.self_eq_zero⟩, hd.triangle⟩,
    fun _ _ h ↦ (IsDirectedMetric.eq_zero_iff d).1 h⟩

end DirectedMetric

end Digraph

namespace Metric

/-- Every `Metric.IsWeakMetric` gives a `Digraph.IsDirectedMetric`. -/
theorem IsWeakMetric.isDirectedMetric {V : Type*} {d : V → V → ℝ} (hd : IsWeakMetric d) :
    Digraph.IsDirectedMetric d where
  self_eq_zero := hd.self
  pos_of_ne _ _ hxy := hd.pos_of_ne hxy
  triangle := hd.triangle

end Metric

namespace Digraph

section DirectedMetricBridges

variable {V : Type*}

/-- `Digraph.IsDirectedMetric` and `Metric.IsWeakMetric` are equivalent conditions on
`d : V → V → ℝ`. -/
theorem isDirectedMetric_iff_isWeakMetric (d : V → V → ℝ) :
    IsDirectedMetric d ↔ Metric.IsWeakMetric d :=
  ⟨fun hd ↦ @IsDirectedMetric.isWeakMetric V d hd, fun hd ↦ hd.isDirectedMetric⟩

/-- Every `Digraph.IsDirectedMetric` induces a `PaperLib.Metric.IsT0QuasiMetric`. -/
theorem IsDirectedMetric.toIsT0QuasiMetric (d : V → V → ℝ) [hd : IsDirectedMetric d] :
    PaperLib.Metric.IsT0QuasiMetric d :=
  PaperLib.Metric.IsWeakMetric.isT0QuasiMetric hd.isWeakMetric

/-- Symmetrized `MetricSpace` structure on `V` induced by a `Digraph.IsDirectedMetric`
(explicitly, without registering a global typeclass instance). -/
@[instance_reducible]
def IsDirectedMetric.symmetrizeMetricSpace (d : V → V → ℝ) [hd : IsDirectedMetric d] :
    MetricSpace V :=
  Metric.symmetrizeMetricSpace hd.isWeakMetric

/-- The distance function `Dist.dist` on any `MetricSpace` is a `Digraph.IsDirectedMetric`. -/
instance instIsDirectedMetricDist [MetricSpace V] : IsDirectedMetric (Dist.dist : V → V → ℝ) :=
  (Metric.isWeakMetric_dist V).isDirectedMetric

end DirectedMetricBridges

section WeightedShortestPath

variable {V : Type*} (D : Digraph V)

/-- Total arc length of a directed walk `p` in `D` with respect to arc lengths `len`, expressed via
`Quiver.Path.addWeight`. -/
def weightedPathLength (len : ∀ u v, D.Adj u v → ℝ) {u v : V}
    (p : ArrowWalk D.AdjHom u v) : ℝ :=
  @Quiver.Path.addWeight V ⟨D.AdjHom⟩ ℝ _ (fun {x y} (e : D.AdjHom x y) ↦ len x y e.down) u v p

/-- Definitional evaluation of `weightedPathLength` on the empty walk. -/
@[simp, grind =]
theorem weightedPathLength_nil (len : ∀ u v, D.Adj u v → ℝ) (u : V) :
    D.weightedPathLength len (ArrowWalk.nil u) = 0 :=
  @Quiver.Path.addWeight_nil V ⟨D.AdjHom⟩ ℝ _
    (fun {x y} (e : D.AdjHom x y) ↦ len x y e.down) u

/-- Definitional evaluation of `weightedPathLength` on an appended arc. -/
@[simp, grind =]
theorem weightedPathLength_cons (len : ∀ u v, D.Adj u v → ℝ) {u v w : V}
    (p : ArrowWalk D.AdjHom u v) (e : D.AdjHom v w) :
    D.weightedPathLength len (p.cons e) = D.weightedPathLength len p + len v w e.down :=
  @Quiver.Path.addWeight_cons V ⟨D.AdjHom⟩ ℝ _
    (fun {x y} (e' : D.AdjHom x y) ↦ len x y e'.down) u v w p e

/-- Additivity of `weightedPathLength` under walk concatenation. -/
theorem weightedPathLength_comp (len : ∀ u v, D.Adj u v → ℝ) {u v w : V}
    (p : ArrowWalk D.AdjHom u v) (q : ArrowWalk D.AdjHom v w) :
    D.weightedPathLength len (p.comp q) =
      D.weightedPathLength len p + D.weightedPathLength len q :=
  @Quiver.Path.addWeight_comp V ⟨D.AdjHom⟩ ℝ _
    (fun {x y} (e : D.AdjHom x y) ↦ len x y e.down) u v w p q

/-- Expression of `weightedPathLength` as the list sum of lengths along `p.arrows`. -/
theorem weightedPathLength_eq_sum_arrows (len : ∀ u v, D.Adj u v → ℝ) {u v : V}
    (p : ArrowWalk D.AdjHom u v) :
    D.weightedPathLength len p = (p.arrows.map fun a ↦ len a.1 a.2.1 a.2.2.down).sum := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

/-- For unit arc lengths `1`, `weightedPathLength` equals the combinatorial walk length
`p.length`. -/
@[simp, grind =]
theorem weightedPathLength_unit {u v : V} (p : ArrowWalk D.AdjHom u v) :
    D.weightedPathLength (fun _ _ _ ↦ (1 : ℝ)) p = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

/-- For nonnegative arc lengths, `weightedPathLength` is nonnegative. -/
theorem weightedPathLength_nonneg (len : ∀ u v, D.Adj u v → ℝ)
    (hlen : ∀ u v h, 0 ≤ len u v h) {u v : V}
    (p : ArrowWalk D.AdjHom u v) : 0 ≤ D.weightedPathLength len p := by
  rw [weightedPathLength_eq_sum_arrows]
  refine List.sum_nonneg ?_
  intro r hr
  rw [List.mem_map] at hr
  obtain ⟨a, _, rfl⟩ := hr
  exact hlen a.1 a.2.1 a.2.2.down

/-- For strictly positive arc lengths, any walk between distinct vertices has strictly positive
length. -/
theorem weightedPathLength_pos_of_ne (len : ∀ u v, D.Adj u v → ℝ)
    (hlen : ∀ u v h, 0 < len u v h) {u v : V}
    (p : ArrowWalk D.AdjHom u v) (huv : u ≠ v) : 0 < D.weightedPathLength len p := by
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (p.arrows_ne_nil huv)
  rw [weightedPathLength_eq_sum_arrows, hal, List.map_cons, List.sum_cons]
  refine add_pos_of_pos_of_nonneg (hlen a.1 a.2.1 a.2.2.down) (List.sum_nonneg ?_)
  intro r hr
  rw [List.mem_map] at hr
  obtain ⟨b, _, rfl⟩ := hr
  exact (hlen b.1 b.2.1 b.2.2.down).le

private lemma list_map_sum_le_of_nodup_subset {α : Type*} (f : α → ℝ) :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₁ ⊆ l₂ → (∀ x ∈ l₂, 0 ≤ f x) →
      (l₁.map f).sum ≤ (l₂.map f).sum
  | [], l₂, _, _, hf => by
    simp only [List.map_nil, List.sum_nil]
    exact List.sum_nonneg (by simpa using hf)
  | a :: l₁, l₂, hnd, hsub, hf => by
    classical
    have ha : a ∈ l₂ := hsub List.mem_cons_self
    have hperm : l₂.Perm (a :: l₂.erase a) := List.perm_cons_erase ha
    have hnd' : l₁.Nodup := hnd.of_cons
    have hne : a ∉ l₁ := (List.nodup_cons.1 hnd).1
    have hsub' : l₁ ⊆ l₂.erase a := fun b hb ↦
      (List.mem_erase_of_ne (fun hab ↦ (hab ▸ hne) hb)).2
        (hsub (List.mem_cons_of_mem a hb))
    have hf' : ∀ x ∈ l₂.erase a, 0 ≤ f x := fun x hx ↦ hf x (List.erase_subset hx)
    have ih := list_map_sum_le_of_nodup_subset f hnd' hsub' hf'
    rw [(hperm.map f).sum_eq]
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- For nonnegative arc lengths, every walk contains a simple path between the same endpoints of
at most the same weighted length. -/
theorem exists_isPath_weightedPathLength_le (len : ∀ u v, D.Adj u v → ℝ)
    (hlen : ∀ u v h, 0 ≤ len u v h) {u v : V}
    (p : ArrowWalk D.AdjHom u v) :
    ∃ q : ArrowWalk D.AdjHom u v,
      q.IsPath ∧ D.weightedPathLength len q ≤ D.weightedPathLength len p := by
  obtain ⟨q, hq, hsub⟩ := p.exists_isPath_arrows_subset
  refine ⟨q, hq, ?_⟩
  rw [D.weightedPathLength_eq_sum_arrows len q, D.weightedPathLength_eq_sum_arrows len p]
  exact list_map_sum_le_of_nodup_subset _ hq.nodup_arrows hsub fun a _ ↦ hlen a.1 a.2.1 a.2.2.down

/-- Shortest-path directed distance from `u` to `v` in `D` with respect to arc lengths `len`
(taking the totalized value `0` when no directed path exists). -/
noncomputable def weightedDist (len : ∀ u v, D.Adj u v → ℝ) (u v : V) : ℝ :=
  sInf { r : ℝ | ∃ p : ArrowWalk D.AdjHom u v, p.IsPath ∧ r = D.weightedPathLength len p }

/-- Definitional unfolding of `Digraph.weightedDist`. -/
theorem weightedDist_def (len : ∀ u v, D.Adj u v → ℝ) (u v : V) :
    D.weightedDist len u v =
      sInf { r : ℝ | ∃ p : ArrowWalk D.AdjHom u v, p.IsPath ∧ r = D.weightedPathLength len p } :=
  rfl

/-- For nonnegative arc lengths, `weightedDist` is everywhere nonnegative. -/
theorem weightedDist_nonneg (len : ∀ u v, D.Adj u v → ℝ)
    (hlen : ∀ u v h, 0 ≤ len u v h) (u v : V) :
    0 ≤ D.weightedDist len u v := by
  rw [weightedDist_def]
  exact Real.sInf_nonneg fun r ⟨p, _, hr⟩ ↦ hr ▸ D.weightedPathLength_nonneg len hlen p

/-- For nonnegative arc lengths, the shortest-path directed distance from `u` to `u` is `0`. -/
@[simp, grind =]
theorem weightedDist_self (len : ∀ u v, D.Adj u v → ℝ)
    (hlen : ∀ u v h, 0 ≤ len u v h) (u : V) :
    D.weightedDist len u u = 0 := by
  refine le_antisymm ?_ (D.weightedDist_nonneg len hlen u u)
  rw [weightedDist_def]
  refine csInf_le ⟨0, fun r ⟨p, _, hr⟩ ↦ hr ▸ D.weightedPathLength_nonneg len hlen p⟩ ?_
  exact ⟨ArrowWalk.nil u, ArrowWalk.isPath_nil u, (D.weightedPathLength_nil len u).symm⟩

private theorem finite_subtype_isPath [Finite V] (u v : V) :
    Finite { p : ArrowWalk D.AdjHom u v // p.IsPath } := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine Finite.of_injective
    (fun (p : { p : ArrowWalk D.AdjHom u v // p.IsPath }) (i : Fin (Fintype.card V)) ↦
      p.val.vertices[i.val]?)
    fun p q hpq ↦ ?_
  have hp_nd : p.val.vertices.Nodup := (ArrowWalk.isPath_def p.val).1 p.property
  have hq_nd : q.val.vertices.Nodup := (ArrowWalk.isPath_def q.val).1 q.property
  have hp_len : p.val.vertices.length ≤ Fintype.card V := hp_nd.length_le_card
  have hq_len : q.val.vertices.length ≤ Fintype.card V := hq_nd.length_le_card
  have hlist : p.val.vertices = q.val.vertices := by
    refine List.ext_getElem? fun k ↦ ?_
    by_cases hk : k < Fintype.card V
    · exact congrFun hpq ⟨k, hk⟩
    · have h1 : p.val.vertices[k]? = none :=
        List.getElem?_eq_none (hp_len.trans (Nat.le_of_not_lt hk))
      have h2 : q.val.vertices[k]? = none :=
        List.getElem?_eq_none (hq_len.trans (Nat.le_of_not_lt hk))
      rw [h1, h2]
  exact Subtype.ext (ArrowWalk.vertices_injective hlist)

/-- On any digraph with nonnegative arc lengths, `weightedDist` is at most the length of any
directed walk. -/
theorem weightedDist_le_weightedPathLength
    (len : ∀ u v, D.Adj u v → ℝ) (hlen : ∀ u v h, 0 ≤ len u v h) {u v : V}
    (p : ArrowWalk D.AdjHom u v) : D.weightedDist len u v ≤ D.weightedPathLength len p := by
  obtain ⟨q, hq, hqp⟩ := D.exists_isPath_weightedPathLength_le len hlen p
  refine le_trans ?_ hqp
  rw [weightedDist_def]
  exact csInf_le ⟨0, fun r ⟨p', _, hr⟩ ↦ hr ▸ D.weightedPathLength_nonneg len hlen p'⟩
    ⟨q, hq, rfl⟩

/-- On any digraph with nonnegative arc lengths, every arc satisfies
`D.weightedDist len u v ≤ len u v h`. -/
theorem weightedDist_le_of_adj
    (len : ∀ u v, D.Adj u v → ℝ) (hlen : ∀ u v h, 0 ≤ len u v h) {u v : V} (h : D.Adj u v) :
    D.weightedDist len u v ≤ len u v h := by
  simpa using D.weightedDist_le_weightedPathLength len hlen ((ArrowWalk.nil u).cons ⟨h⟩)

end WeightedShortestPath

section StronglyConnectedWeightedDist

variable {V : Type*} {D : Digraph V}

/-- On a finite strongly connected digraph with nonnegative arc lengths, `weightedDist` is
attained by a simple directed path. -/
theorem IsStronglyConnected.exists_isPath_weightedPathLength_eq_weightedDist [Finite V]
    (hD : D.IsStronglyConnected) (len : ∀ u v, D.Adj u v → ℝ)
    (hlen : ∀ u v h, 0 ≤ len u v h) (u v : V) :
    ∃ p : ArrowWalk D.AdjHom u v,
      p.IsPath ∧ D.weightedPathLength len p = D.weightedDist len u v := by
  classical
  have : Finite { p : ArrowWalk D.AdjHom u v // p.IsPath } := D.finite_subtype_isPath u v
  have : Fintype { p : ArrowWalk D.AdjHom u v // p.IsPath } := Fintype.ofFinite _
  obtain ⟨w⟩ := (nonempty_arrowWalk_iff_reflTransGen (D := D)).2 (hD u v)
  obtain ⟨q, hq, _⟩ := D.exists_isPath_weightedPathLength_le len hlen w
  let T : Finset ℝ :=
    Finset.univ.image fun p : { p : ArrowWalk D.AdjHom u v // p.IsPath } ↦
      D.weightedPathLength len p.val
  have hne : T.Nonempty := ⟨D.weightedPathLength len q,
    Finset.mem_image.2 ⟨⟨q, hq⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨p, _, hp⟩ := Finset.mem_image.1 (Finset.min'_mem T hne)
  refine ⟨p.val, p.property, ?_⟩
  rw [hp, D.weightedDist_def len u v]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨D.weightedPathLength len q, q, hq, rfl⟩ ?_
    rintro r ⟨p', hp', rfl⟩
    exact Finset.min'_le T _ (Finset.mem_image.2 ⟨⟨p', hp'⟩, Finset.mem_univ _, rfl⟩)
  · refine csInf_le ⟨0, fun r ⟨p', _, hr⟩ ↦ hr ▸ D.weightedPathLength_nonneg len hlen p'⟩ ?_
    exact ⟨p.val, p.property, hp.symm⟩

/-- **Directed triangle inequality** for `weightedDist` on a finite strongly connected digraph. -/
theorem IsStronglyConnected.weightedDist_triangle [Finite V]
    (hD : D.IsStronglyConnected) (len : ∀ u v, D.Adj u v → ℝ)
    (hlen : ∀ u v h, 0 ≤ len u v h) (u v w : V) :
    D.weightedDist len u w ≤ D.weightedDist len u v + D.weightedDist len v w := by
  obtain ⟨p₁, _, hp₁⟩ := hD.exists_isPath_weightedPathLength_eq_weightedDist len hlen u v
  obtain ⟨p₂, _, hp₂⟩ := hD.exists_isPath_weightedPathLength_eq_weightedDist len hlen v w
  rw [← hp₁, ← hp₂, ← D.weightedPathLength_comp len p₁ p₂]
  exact D.weightedDist_le_weightedPathLength len hlen (p₁.comp p₂)

/-- On a finite strongly connected digraph with strictly positive arc lengths, `weightedDist` is
strictly positive between distinct vertices. -/
theorem IsStronglyConnected.weightedDist_pos_of_ne [Finite V]
    (hD : D.IsStronglyConnected) (len : ∀ u v, D.Adj u v → ℝ)
    (hlen : ∀ u v h, 0 < len u v h) {u v : V} (huv : u ≠ v) :
    0 < D.weightedDist len u v := by
  obtain ⟨p, _, hp⟩ :=
    hD.exists_isPath_weightedPathLength_eq_weightedDist len (fun x y h ↦ (hlen x y h).le) u v
  rw [← hp]
  exact D.weightedPathLength_pos_of_ne len hlen p huv

/-- On a finite strongly connected digraph with strictly positive arc lengths, `D.weightedDist len`
is a `Digraph.IsDirectedMetric`. -/
theorem IsStronglyConnected.isDirectedMetric_weightedDist [Finite V]
    (hD : D.IsStronglyConnected) (len : ∀ u v, D.Adj u v → ℝ)
    (hlen : ∀ u v h, 0 < len u v h) :
    IsDirectedMetric (D.weightedDist len) where
  self_eq_zero := D.weightedDist_self len (fun x y h ↦ (hlen x y h).le)
  pos_of_ne _ _ huv := hD.weightedDist_pos_of_ne len hlen huv
  triangle := hD.weightedDist_triangle len (fun x y h ↦ (hlen x y h).le)

/-- When every arc has length `1`, `D.weightedDist` coincides with the combinatorial directed
distance `D.dist`. -/
theorem IsStronglyConnected.weightedDist_unit_eq_dist [Finite V]
    (hD : D.IsStronglyConnected) (u v : V) :
    D.weightedDist (fun _ _ _ ↦ (1 : ℝ)) u v = (D.dist u v : ℝ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, _, hp⟩ := hD.exists_isPath_length_eq_dist u v
    calc
      D.weightedDist (fun _ _ _ ↦ (1 : ℝ)) u v
          ≤ D.weightedPathLength (fun _ _ _ ↦ (1 : ℝ)) p :=
            D.weightedDist_le_weightedPathLength _ (fun _ _ _ ↦ zero_le_one) p
      _ = (p.length : ℝ) := D.weightedPathLength_unit p
      _ = (D.dist u v : ℝ) := by rw [hp]
  · obtain ⟨p, _, hp⟩ := hD.exists_isPath_weightedPathLength_eq_weightedDist
      (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) u v
    rw [← hp, D.weightedPathLength_unit p]
    exact_mod_cast hD.dist_le_length p

end StronglyConnectedWeightedDist

/-! ### 2. Directed Lipschitz Functions, Diameter, and Compactness -/

section DirectedLipschitz

variable {V : Type*}

/-- A real-valued function `f : V → ℝ` is `c`-*Lipschitz* with respect to a directed metric `d` if
`f y - f x ≤ c * d x y` for all `x, y : V`. -/
def DirectedLipschitz (d : V → V → ℝ) (c : ℝ) (f : V → ℝ) : Prop :=
  ∀ x y : V, f y - f x ≤ c * d x y

/-- Definitional unfolding of `Digraph.DirectedLipschitz`. -/
theorem directedLipschitz_def (d : V → V → ℝ) (c : ℝ) (f : V → ℝ) :
    DirectedLipschitz d c f = (∀ x y : V, f y - f x ≤ c * d x y) :=
  rfl

/-- Characterization of `Digraph.DirectedLipschitz`. -/
@[simp, grind =]
theorem directedLipschitz_iff (d : V → V → ℝ) (c : ℝ) (f : V → ℝ) :
    DirectedLipschitz d c f ↔ ∀ x y : V, f y - f x ≤ c * d x y :=
  Iff.rfl

/-- Adding a constant preserves `DirectedLipschitz`. -/
theorem directedLipschitz_const_add {d : V → V → ℝ} {c : ℝ} {f : V → ℝ}
    (hf : DirectedLipschitz d c f) (a : ℝ) : DirectedLipschitz d c (fun x ↦ a + f x) := by
  intro x y
  simpa only [add_sub_add_left_eq_sub] using hf x y

/-- Adding a constant on the right preserves `DirectedLipschitz`. -/
theorem directedLipschitz_add_const {d : V → V → ℝ} {c : ℝ} {f : V → ℝ}
    (hf : DirectedLipschitz d c f) (a : ℝ) : DirectedLipschitz d c (fun x ↦ f x + a) := by
  intro x y
  simpa only [add_sub_add_right_eq_sub] using hf x y

/-- For any directed metric `d` and basepoint `x₀`, the distance function `y ↦ d x₀ y` is
`1`-Lipschitz. -/
theorem directedLipschitz_of_isDirectedMetric_apply (d : V → V → ℝ) [IsDirectedMetric d] (x₀ : V) :
    DirectedLipschitz d 1 (fun y ↦ d x₀ y) := by
  intro x y
  rw [one_mul, sub_le_iff_le_add']
  exact IsDirectedMetric.triangle x₀ x y

/-- Any `1`-Lipschitz function satisfies `|f x - f x₀| ≤ max (d x₀ x) (d x x₀)`. -/
theorem abs_sub_le_max_of_directedLipschitz {d : V → V → ℝ} {f : V → ℝ}
    (hf : DirectedLipschitz d 1 f) (x x₀ : V) :
    |f x - f x₀| ≤ max (d x₀ x) (d x x₀) := by
  rw [abs_le]
  have h1 := hf x₀ x
  have h2 := hf x x₀
  rw [one_mul] at h1 h2
  exact ⟨by linarith [le_max_right (d x₀ x) (d x x₀)],
    by linarith [le_max_left (d x₀ x) (d x x₀)]⟩

/-- On a metric space, `Digraph.DirectedLipschitz Dist.dist c f` is equivalent to
`LipschitzWith c f`. -/
theorem directedLipschitz_dist_iff_lipschitzWith [MetricSpace V] {c : ℝ≥0} {f : V → ℝ} :
    DirectedLipschitz (Dist.dist : V → V → ℝ) c f ↔ LipschitzWith c f := by
  rw [directedLipschitz_iff, lipschitzWith_iff_dist_le_mul]
  refine ⟨fun h x y ↦ ?_, fun hf x y ↦ ?_⟩
  · rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [h x y], by simpa [dist_comm] using h y x⟩
  · calc
      f y - f x ≤ |f y - f x| := le_abs_self (f y - f x)
      _ = Dist.dist (f y) (f x) := (Real.dist_eq (f y) (f x)).symm
      _ ≤ (c : ℝ) * Dist.dist y x := hf y x
      _ = (c : ℝ) * Dist.dist x y := by rw [dist_comm]

/-- A `1`-Lipschitz function with respect to a directed metric `d` descends to a `1`-Lipschitz
function on the symmetrized metric space `Metric.Symmetrized d`. -/
theorem DirectedLipschitz.lipschitzWith_symmetrized {d : V → V → ℝ} [hd : IsDirectedMetric d]
    {f : V → ℝ} (hf : DirectedLipschitz d 1 f) :
    @LipschitzWith (PaperLib.Metric.Symmetrized d) ℝ
      (@PseudoMetricSpace.toPseudoEMetricSpace _
        (@MetricSpace.toPseudoMetricSpace _
          (@PaperLib.Metric.instMetricSpaceSymmetrized V d hd.toIsT0QuasiMetric)))
      _ 1 (f ∘ PaperLib.Metric.ofSymm d) := by
  let _ : MetricSpace (PaperLib.Metric.Symmetrized d) :=
    @PaperLib.Metric.instMetricSpaceSymmetrized V d hd.toIsT0QuasiMetric
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  refine (abs_sub_le_max_of_directedLipschitz hf
    (PaperLib.Metric.ofSymm d x) (PaperLib.Metric.ofSymm d y)).trans ?_
  rw [max_comm]
  exact le_rfl

/-- The set of `c`-Lipschitz functions on `(V, d)` is closed in `V → ℝ`. -/
theorem isClosed_directedLipschitz (d : V → V → ℝ) (c : ℝ) :
    IsClosed { f : V → ℝ | DirectedLipschitz d c f } := by
  have heq : { f : V → ℝ | DirectedLipschitz d c f } =
      ⋂ p : V × V, { f : V → ℝ | f p.2 - f p.1 ≤ c * d p.1 p.2 } := by
    ext f
    simp [DirectedLipschitz, Prod.forall]
  rw [heq]
  exact isClosed_iInter fun p ↦
    isClosed_le ((continuous_apply p.2).sub (continuous_apply p.1)) continuous_const

/-- The **directed diameter** of `(V, d)`, defined as `sSup (Set.range fun p : V × V ↦ d p.1 p.2)`.
-/
noncomputable def directedDiam (d : V → V → ℝ) : ℝ :=
  sSup (Set.range fun p : V × V ↦ d p.1 p.2)

/-- Definitional unfolding of `Digraph.directedDiam`. -/
theorem directedDiam_def (d : V → V → ℝ) :
    directedDiam d = sSup (Set.range fun p : V × V ↦ d p.1 p.2) :=
  rfl

section FiniteDiam

variable [Finite V]

/-- Every pairwise distance `d x y` is bounded above by `directedDiam d`. -/
theorem le_directedDiam (d : V → V → ℝ) (x y : V) : d x y ≤ directedDiam d := by
  rw [directedDiam_def]
  exact le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨(x, y), rfl⟩

/-- The directed diameter of a directed metric on a finite type is nonnegative. -/
theorem directedDiam_nonneg (d : V → V → ℝ) [IsDirectedMetric d] : 0 ≤ directedDiam d := by
  by_cases hV : Nonempty V
  · obtain ⟨x⟩ := hV
    exact (IsDirectedMetric.nonneg d x x).trans (le_directedDiam d x x)
  · rw [not_nonempty_iff] at hV
    have hrange : (Set.range fun p : V × V ↦ d p.1 p.2) = ∅ := by
      ext r
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro p
      exact hV.elim p.1
    rw [directedDiam_def, hrange, Real.sSup_empty]

/-- On a finite metric space, `Digraph.directedDiam Dist.dist` agrees with
`Metric.diam Set.univ`. -/
theorem directedDiam_dist_eq_diam [MetricSpace V] :
    directedDiam (Dist.dist : V → V → ℝ) = Metric.diam (Set.univ : Set V) := by
  by_cases hV : Nonempty V
  · refine le_antisymm ?_ ?_
    · obtain ⟨x₀⟩ := hV
      rw [directedDiam_def]
      refine csSup_le ⟨Dist.dist x₀ x₀, ⟨(x₀, x₀), rfl⟩⟩ ?_
      rintro r ⟨p, rfl⟩
      exact Metric.dist_le_diam_of_mem Set.finite_univ.isBounded
        (Set.mem_univ p.1) (Set.mem_univ p.2)
    · exact Metric.diam_le_of_forall_dist_le (directedDiam_nonneg (Dist.dist : V → V → ℝ))
        fun x _ y _ ↦ le_directedDiam (Dist.dist : V → V → ℝ) x y
  · rw [not_nonempty_iff] at hV
    have huniv : (Set.univ : Set V) = ∅ := Set.univ_eq_empty_iff.mpr hV
    have hrange : (Set.range fun p : V × V ↦ (Dist.dist : V → V → ℝ) p.1 p.2) = ∅ := by
      ext r
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro p
      exact hV.elim p.1
    rw [directedDiam_def, hrange, Real.sSup_empty, huniv, Metric.diam_empty]

/-- Any `1`-Lipschitz function satisfies `|f x - f x₀| ≤ directedDiam d`. -/
theorem abs_sub_le_directedDiam_of_directedLipschitz {d : V → V → ℝ} {f : V → ℝ}
    (hf : DirectedLipschitz d 1 f) (x x₀ : V) :
    |f x - f x₀| ≤ directedDiam d :=
  (abs_sub_le_max_of_directedLipschitz hf x x₀).trans
    (max_le (le_directedDiam d x₀ x) (le_directedDiam d x x₀))

/-- Any basepoint-normalized `1`-Lipschitz function (`f x₀ = 0`) is uniformly bounded by
`directedDiam d`. -/
theorem abs_le_directedDiam_of_directedLipschitz_zero {d : V → V → ℝ} {f : V → ℝ}
    (hf : DirectedLipschitz d 1 f) {x₀ : V} (hx₀ : f x₀ = 0) (x : V) :
    |f x| ≤ directedDiam d := by
  simpa [hx₀] using abs_sub_le_directedDiam_of_directedLipschitz hf x x₀

/-- The basepoint-normalized `1`-Lipschitz class `{ f | DirectedLipschitz d 1 f ∧ f x₀ = 0 }`
is compact in `V → ℝ`. -/
theorem isCompact_directedLipschitz_zero (d : V → V → ℝ) [IsDirectedMetric d] (x₀ : V) :
    IsCompact { f : V → ℝ | DirectedLipschitz d 1 f ∧ f x₀ = 0 } := by
  have : Fintype V := Fintype.ofFinite V
  let S : Set (V → ℝ) := { f : V → ℝ | DirectedLipschitz d 1 f ∧ f x₀ = 0 }
  have hclosed : IsClosed S :=
    (isClosed_directedLipschitz d 1).inter (isClosed_eq (continuous_apply x₀) continuous_const)
  have hsub : S ⊆ Metric.closedBall (0 : V → ℝ) (directedDiam d) := by
    intro f hf
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (directedDiam_nonneg d)]
    intro x
    simpa [Real.norm_eq_abs] using abs_le_directedDiam_of_directedLipschitz_zero hf.1 hf.2 x
  exact (isCompact_closedBall (0 : V → ℝ) (directedDiam d)).of_isClosed_subset hclosed hsub

end FiniteDiam

end DirectedLipschitz

end Digraph

namespace OptimalTransport

/-- Canonical equivalence between probability mass functions `PMF V` and finitely supported
probability measures `OptimalTransport.FiniteProbMeasure V` on a finite type `V`. -/
noncomputable def pmfEquivFiniteProbMeasure (V : Type*) [Fintype V] :
    PMF V ≃ FiniteProbMeasure V where
  toFun μ :=
    { toFun := Finsupp.equivFunOnFinite.symm fun x ↦ (μ x).toReal
      nonneg := fun x ↦ ENNReal.toReal_nonneg
      sum_eq_one := by
        rw [Finsupp.sum_fintype _ (fun _ (w : ℝ) ↦ w) (fun _ ↦ rfl)]
        simp [PMF.sum_toReal_eq_one] }
  invFun m :=
    PMF.ofFintype (fun x ↦ ENNReal.ofReal (m.toFun x)) <| by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ m.nonneg x]
      have hsum : ∑ x : V, m.toFun x = 1 := by
        have h := m.sum_eq_one
        rw [Finsupp.sum_fintype _ (fun _ (w : ℝ) ↦ w) (fun _ ↦ rfl)] at h
        exact h
      rw [hsum, ENNReal.ofReal_one]
  left_inv μ := by
    ext x
    simp [ENNReal.ofReal_toReal (PMF.apply_ne_top μ x)]
  right_inv m := by
    ext x
    simp [ENNReal.toReal_ofReal (m.nonneg x)]

/-- Pointwise evaluation of `(OptimalTransport.pmfEquivFiniteProbMeasure V μ).toFun`. -/
@[simp, grind =]
theorem pmfEquivFiniteProbMeasure_apply_toFun {V : Type*} [Fintype V] (μ : PMF V) (x : V) :
    (pmfEquivFiniteProbMeasure V μ).toFun x = (μ x).toReal :=
  rfl

/-- Pointwise evaluation of the inverse equivalence
`(OptimalTransport.pmfEquivFiniteProbMeasure V).symm m`. -/
@[simp, grind =]
theorem pmfEquivFiniteProbMeasure_symm_apply {V : Type*} [Fintype V]
    (m : FiniteProbMeasure V) (x : V) :
    ((pmfEquivFiniteProbMeasure V).symm m) x = ENNReal.ofReal (m.toFun x) :=
  rfl

end OptimalTransport

namespace Digraph

/-! ### 3. Directed 1-Wasserstein Distance and Kantorovich–Rubinstein Duality -/

section DirectedWasserstein

variable {V : Type*}

/-- Convex combination `(1 - t) μ + t ν` of two probability mass functions on `V`
for `t ∈ [0, 1]`, expressed via `PMF.mix`. -/
noncomputable def pmfConvexComb (μ ν : PMF V) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : PMF V :=
  μ.mix (a := ⟨1 - t, sub_nonneg.2 ht.2⟩) (b := ⟨t, ht.1⟩) (Nonneg.ext (sub_add_cancel 1 t)) ν

/-- Real-valued point mass evaluation of `Digraph.pmfConvexComb`. -/
@[simp, grind =]
theorem pmfConvexComb_apply (μ ν : PMF V) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : V) :
    (pmfConvexComb μ ν ht x).toReal = (1 - t) * (μ x).toReal + t * (ν x).toReal := by
  let a : ℝ≥0 := ⟨1 - t, sub_nonneg.2 ht.2⟩
  let b : ℝ≥0 := ⟨t, ht.1⟩
  have hmix : pmfConvexComb μ ν ht x = (a : ℝ≥0∞) * μ x + (b : ℝ≥0∞) * ν x :=
    PMF.mix_apply (p := μ) (q := ν) (a := a) (b := b) (Nonneg.ext (sub_add_cancel 1 t)) x
  rw [hmix]
  simp only [ENNReal.toReal_add, ENNReal.mul_ne_top, ENNReal.coe_ne_top, PMF.apply_ne_top,
    ne_eq, not_false_eq_true, ENNReal.toReal_mul, ENNReal.coe_toReal]
  rfl

/-- Pointwise probability distribution representation of `Digraph.pmfConvexComb` via
`PMF.toProbDist`. -/
@[simp, grind =]
theorem toProbDist_pmfConvexComb (μ ν : PMF V) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (pmfConvexComb μ ν ht).toProbDist = (1 - t) • μ.toProbDist + t • ν.toProbDist := by
  ext x
  simp [PMF.toProbDist_apply]

/-- Characterization of `Digraph.pmfConvexComb` via `ProbabilityTheory.probDistEquivPMF`. -/
theorem pmfConvexComb_eq_probDistEquivPMF [Fintype V] (μ ν : PMF V) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pmfConvexComb μ ν ht =
      ProbabilityTheory.probDistEquivPMF V
        ⟨(1 - t) • μ.toProbDist + t • ν.toProbDist,
          toProbDist_pmfConvexComb μ ν ht ▸ (pmfConvexComb μ ν ht).isProbDist_toProbDist⟩ := by
  have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have h2 : 0 ≤ t := ht.1
  apply (ProbabilityTheory.probDistEquivPMF V).symm.injective
  ext x
  simp [ProbabilityTheory.probDistEquivPMF_symm_apply, PMF.toProbDist_apply,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 - t) * (μ x).toReal + t * (ν x).toReal)]

end DirectedWasserstein

end Digraph

namespace OptimalTransport

/-- `OptimalTransport.pmfEquivFiniteProbMeasure` intertwines `Digraph.pmfConvexComb` with
`OptimalTransport.FiniteProbMeasure.convexComb`. -/
@[simp, grind =]
theorem pmfEquivFiniteProbMeasure_pmfConvexComb {V : Type*} [Fintype V] (μ ν : PMF V)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pmfEquivFiniteProbMeasure V (Digraph.pmfConvexComb μ ν ht) =
      (pmfEquivFiniteProbMeasure V μ).convexComb (pmfEquivFiniteProbMeasure V ν) ht.1 ht.2 := by
  ext x
  simp

end OptimalTransport

namespace Digraph

section DirectedWassersteinMetric

variable {V : Type*} [Fintype V]

/-- The **directed $1$-Wasserstein distance** `W₁(μ, ν)` between probability distributions `μ, ν` on
a finite set `V` equipped with a directed distance `d : V → V → ℝ`. -/
noncomputable def directedWasserstein (d : V → V → ℝ) (μ ν : PMF V) : ℝ :=
  sInf (Set.range fun A : TransportMatrix μ ν ↦ A.cost fun q : V × V ↦ d q.1 q.2)

/-- Definitional unfolding of `Digraph.directedWasserstein`. -/
theorem directedWasserstein_def (d : V → V → ℝ) (μ ν : PMF V) :
    directedWasserstein d μ ν =
      sInf (Set.range fun A : TransportMatrix μ ν ↦ A.cost fun q : V × V ↦ d q.1 q.2) :=
  rfl

private theorem bddBelow_transportCost (d : V → V → ℝ) [IsDirectedMetric d] (μ ν : PMF V) :
    BddBelow (Set.range fun A : TransportMatrix μ ν ↦ A.cost fun q : V × V ↦ d q.1 q.2) := by
  refine ⟨0, ?_⟩
  rintro r ⟨A, rfl⟩
  change 0 ≤ A.cost fun q : V × V ↦ d q.1 q.2
  rw [TransportMatrix.cost_def]
  exact Finset.sum_nonneg fun q _ ↦
    mul_nonneg (IsDirectedMetric.nonneg d q.1 q.2) (A.toRealFun_nonneg q)

/-- Every transportation matrix `A` gives an upper bound `directedWasserstein d μ ν ≤ A.cost d`. -/
theorem directedWasserstein_le_cost (d : V → V → ℝ) [IsDirectedMetric d] {μ ν : PMF V}
    (A : TransportMatrix μ ν) :
    directedWasserstein d μ ν ≤ A.cost fun q : V × V ↦ d q.1 q.2 :=
  csInf_le (bddBelow_transportCost d μ ν) ⟨A, rfl⟩

/-- **Primal attainment** for `directedWasserstein`: there exists an optimal transportation matrix
achieving `directedWasserstein d μ ν`. -/
theorem exists_transportMatrix_cost_eq_directedWasserstein (d : V → V → ℝ) [IsDirectedMetric d]
    (μ ν : PMF V) :
    ∃ A : TransportMatrix μ ν,
      (A.cost fun q : V × V ↦ d q.1 q.2) = directedWasserstein d μ ν := by
  obtain ⟨A, hA⟩ := TransportMatrix.exists_forall_cost_le (fun q : V × V ↦ d q.1 q.2) μ ν
  refine ⟨A, le_antisymm ?_ (directedWasserstein_le_cost d A)⟩
  exact le_csInf ⟨_, ⟨A, rfl⟩⟩ fun r ⟨B, hr⟩ ↦ hr ▸ hA B

/-- **Weak Kantorovich–Rubinstein duality** for directed $1$-Wasserstein distance. -/
theorem sum_mul_sub_le_directedWasserstein (d : V → V → ℝ)
    (μ ν : PMF V) {f : V → ℝ} (hf : DirectedLipschitz d 1 f) :
    ∑ x : V, f x * ((ν x).toReal - (μ x).toReal) ≤ directedWasserstein d μ ν := by
  have hfeas : ∀ x y : V, (-f x) + f y ≤ d x y := fun x y ↦ by
    have := hf x y
    linarith
  have hdual_eq :
      ∑ x : V, f x * ((ν x).toReal - (μ x).toReal) =
        finiteDualValue μ ν (fun x ↦ -f x) f := by
    rw [finiteDualValue_def]
    simp_rw [mul_sub, mul_neg, mul_comm (f _)]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  rw [hdual_eq]
  exact le_csInf ⟨_, ⟨TransportMatrix.independent μ ν, rfl⟩⟩
    fun r ⟨A, hr⟩ ↦ hr ▸ A.finiteDualValue_le_cost hfeas

/-- **Dual attainment** for directed $1$-Wasserstein distance via the directed infimal transform. -/
theorem exists_directedLipschitz_sum_mul_sub_eq_directedWasserstein
    (d : V → V → ℝ) [IsDirectedMetric d] (μ ν : PMF V) :
    ∃ f : V → ℝ, DirectedLipschitz d 1 f ∧
      ∑ x : V, f x * ((ν x).toReal - (μ x).toReal) = directedWasserstein d μ ν := by
  obtain ⟨v₀, _⟩ := μ.support_nonempty
  have : Nonempty V := ⟨v₀⟩
  obtain ⟨A, φ, ψ, _, hfeas, hcost⟩ :=
    exists_cost_eq_finiteDualValue (fun q : V × V ↦ d q.1 q.2) μ ν
  let f : V → ℝ := fun y ↦ Finset.univ.inf' Finset.univ_nonempty fun x ↦ d x y - φ x
  have hf_lip : DirectedLipschitz d 1 f := fun y z ↦ by
    obtain ⟨x₀, _, hx₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun x ↦ d x y - φ x)
    have hle : f z ≤ d x₀ z - φ x₀ :=
      Finset.inf'_le (fun x ↦ d x z - φ x) (Finset.mem_univ x₀)
    have htri := IsDirectedMetric.triangle (d := d) x₀ y z
    have hfy : f y = d x₀ y - φ x₀ := hx₀
    linarith
  have hf_neg : ∀ x : V, φ x ≤ -f x := fun x ↦ by
    have hle : f x ≤ d x x - φ x :=
      Finset.inf'_le (fun u ↦ d u x - φ u) (Finset.mem_univ x)
    rw [IsDirectedMetric.self_eq_zero (d := d) x, zero_sub] at hle
    linarith
  have hψ_le : ∀ y : V, ψ y ≤ f y := fun y ↦
    Finset.le_inf' Finset.univ_nonempty (fun x ↦ d x y - φ x) fun x _ ↦ by
      have := hfeas x y
      linarith
  have hmono : finiteDualValue μ ν φ ψ ≤ finiteDualValue μ ν (fun x ↦ -f x) f :=
    finiteDualValue_mono hf_neg hψ_le
  have hdual_eq :
      ∑ x : V, f x * ((ν x).toReal - (μ x).toReal) =
        finiteDualValue μ ν (fun x ↦ -f x) f := by
    rw [finiteDualValue_def]
    simp_rw [mul_sub, mul_neg, mul_comm (f _)]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  refine ⟨f, hf_lip, le_antisymm (sum_mul_sub_le_directedWasserstein d μ ν hf_lip) ?_⟩
  rw [hdual_eq]
  exact (directedWasserstein_le_cost d A).trans (hcost.trans_le hmono)

/-- **Strong Kantorovich–Rubinstein duality** for directed $1$-Wasserstein distance on finite
directed metric spaces. -/
theorem directedWasserstein_eq_sSup_directedLipschitz (d : V → V → ℝ) [IsDirectedMetric d]
    (μ ν : PMF V) :
    directedWasserstein d μ ν =
      sSup { r : ℝ | ∃ f : V → ℝ, DirectedLipschitz d 1 f ∧
        r = ∑ x : V, f x * ((ν x).toReal - (μ x).toReal) } := by
  obtain ⟨f, hf, hfeq⟩ := exists_directedLipschitz_sum_mul_sub_eq_directedWasserstein d μ ν
  refine le_antisymm ?_ ?_
  · rw [← hfeq]
    exact le_csSup ⟨directedWasserstein d μ ν,
      fun r ⟨g, hg, hr⟩ ↦ hr ▸ sum_mul_sub_le_directedWasserstein d μ ν hg⟩ ⟨f, hf, rfl⟩
  · exact csSup_le ⟨_, ⟨f, hf, rfl⟩⟩
      fun r ⟨g, hg, hr⟩ ↦ hr ▸ sum_mul_sub_le_directedWasserstein d μ ν hg

/-- Directed $1$-Wasserstein distance is nonnegative. -/
theorem directedWasserstein_nonneg (d : V → V → ℝ) [IsDirectedMetric d] (μ ν : PMF V) :
    0 ≤ directedWasserstein d μ ν := by
  rw [directedWasserstein_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨A, rfl⟩
  change 0 ≤ A.cost fun q : V × V ↦ d q.1 q.2
  rw [TransportMatrix.cost_def]
  exact Finset.sum_nonneg fun q _ ↦
    mul_nonneg (IsDirectedMetric.nonneg d q.1 q.2) (A.toRealFun_nonneg q)

/-- Directed $1$-Wasserstein distance from a distribution to itself vanishes. -/
@[simp, grind =]
theorem directedWasserstein_self (d : V → V → ℝ) [IsDirectedMetric d] (μ : PMF V) :
    directedWasserstein d μ μ = 0 := by
  refine le_antisymm ?_ (directedWasserstein_nonneg d μ μ)
  obtain ⟨f, _, hfeq⟩ := exists_directedLipschitz_sum_mul_sub_eq_directedWasserstein d μ μ
  simp [← hfeq]

/-- Directed $1$-Wasserstein distance between Dirac distributions equals the underlying directed
distance `d x y`. -/
@[simp, grind =]
theorem directedWasserstein_pure (d : V → V → ℝ) [IsDirectedMetric d] (x y : V) :
    directedWasserstein d (PMF.pure x) (PMF.pure y) = d x y := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf, hfeq⟩ :=
      exists_directedLipschitz_sum_mul_sub_eq_directedWasserstein d (PMF.pure x) (PMF.pure y)
    have hterm : ∀ z : V,
        f z * ((PMF.pure y z).toReal - (PMF.pure x z).toReal) =
          (if z = y then f y else 0) - (if z = x then f x else 0) := fun z ↦ by
      by_cases hzy : z = y <;> by_cases hzx : z = x <;> simp_all [PMF.pure_apply]
    have hsum :
        ∑ z : V, f z * ((PMF.pure y z).toReal - (PMF.pure x z).toReal) = f y - f x := by
      rw [Finset.sum_congr rfl fun z _ ↦ hterm z, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    have h1 := hf x y
    rw [one_mul] at h1
    linarith
  · have hle := sum_mul_sub_le_directedWasserstein d (PMF.pure x) (PMF.pure y)
      (directedLipschitz_of_isDirectedMetric_apply d x)
    have hterm : ∀ z : V,
        d x z * ((PMF.pure y z).toReal - (PMF.pure x z).toReal) =
          (if z = y then d x y else 0) - (if z = x then d x x else 0) := fun z ↦ by
      by_cases hzy : z = y <;> by_cases hzx : z = x <;> simp_all [PMF.pure_apply]
    have hsum :
        ∑ z : V, d x z * ((PMF.pure y z).toReal - (PMF.pure x z).toReal) = d x y := by
      rw [Finset.sum_congr rfl fun z _ ↦ hterm z, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [IsDirectedMetric.self_eq_zero (d := d)]
    linarith

/-- **Directed triangle inequality** for `directedWasserstein`. -/
theorem directedWasserstein_triangle (d : V → V → ℝ) [IsDirectedMetric d]
    (μ₁ μ₂ μ₃ : PMF V) :
    directedWasserstein d μ₁ μ₃ ≤
      directedWasserstein d μ₁ μ₂ + directedWasserstein d μ₂ μ₃ := by
  obtain ⟨f, hf, hfeq⟩ := exists_directedLipschitz_sum_mul_sub_eq_directedWasserstein d μ₁ μ₃
  rw [← hfeq]
  have hsplit :
      ∑ x : V, f x * ((μ₃ x).toReal - (μ₁ x).toReal) =
        ∑ x : V, f x * ((μ₂ x).toReal - (μ₁ x).toReal) +
          ∑ x : V, f x * ((μ₃ x).toReal - (μ₂ x).toReal) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hsplit]
  exact add_le_add (sum_mul_sub_le_directedWasserstein d μ₁ μ₂ hf)
    (sum_mul_sub_le_directedWasserstein d μ₂ μ₃ hf)

/-- **Joint convexity** of `directedWasserstein` in both marginals. -/
theorem directedWasserstein_convex (d : V → V → ℝ) [IsDirectedMetric d]
    (μ₁ μ₂ ν₁ ν₂ : PMF V) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    directedWasserstein d (pmfConvexComb μ₁ ν₁ ht) (pmfConvexComb μ₂ ν₂ ht) ≤
      (1 - t) * directedWasserstein d μ₁ μ₂ + t * directedWasserstein d ν₁ ν₂ := by
  obtain ⟨f, hf, hfeq⟩ := exists_directedLipschitz_sum_mul_sub_eq_directedWasserstein d
    (pmfConvexComb μ₁ ν₁ ht) (pmfConvexComb μ₂ ν₂ ht)
  rw [← hfeq]
  have hsplit :
      ∑ x : V, f x * ((pmfConvexComb μ₂ ν₂ ht x).toReal - (pmfConvexComb μ₁ ν₁ ht x).toReal) =
        (1 - t) * ∑ x : V, f x * ((μ₂ x).toReal - (μ₁ x).toReal) +
          t * ∑ x : V, f x * ((ν₂ x).toReal - (ν₁ x).toReal) := by
    simp only [pmfConvexComb_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hsplit]
  have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have h2 : 0 ≤ t := ht.1
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sum_mul_sub_le_directedWasserstein d μ₁ μ₂ hf) h1)
    (mul_le_mul_of_nonneg_left (sum_mul_sub_le_directedWasserstein d ν₁ ν₂ hf) h2)

/-- On a finite metric space, `Digraph.directedWasserstein Dist.dist` coincides with
`OptimalTransport.FiniteProbMeasure.wassersteinDist` via
`OptimalTransport.pmfEquivFiniteProbMeasure`. -/
theorem directedWasserstein_dist_eq_finiteProbMeasure_wassersteinDist [MetricSpace V]
    (μ ν : PMF V) :
    directedWasserstein (Dist.dist : V → V → ℝ) μ ν =
      (OptimalTransport.pmfEquivFiniteProbMeasure V μ).wassersteinDist
        (OptimalTransport.pmfEquivFiniteProbMeasure V ν) := by
  classical
  let m₁ := OptimalTransport.pmfEquivFiniteProbMeasure V μ
  let m₂ := OptimalTransport.pmfEquivFiniteProbMeasure V ν
  rw [directedWasserstein_def, OptimalTransport.FiniteProbMeasure.wassersteinDist_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨m₁.prodCoupling m₂, m₁.isCoupling_prodCoupling m₂, rfl⟩⟩ ?_
    rintro r ⟨π, hπ, rfl⟩
    rw [OptimalTransport.FiniteProbMeasure.isCoupling_iff] at hπ
    rcases hπ with ⟨hnonneg, hfst, hsnd⟩
    let A : TransportMatrix μ ν :=
      { matrix := fun i j ↦ ENNReal.ofReal (π (i, j))
        row_sum := fun i ↦ by
          have hrow : ∑ j : V, π (i, j) = (μ i).toReal := by
            have := congrArg (fun f : V →₀ ℝ ↦ f i) hfst
            simpa [m₁, Finsupp.mapDomain, Finsupp.sum_fintype, Fintype.sum_prod_type,
              Finsupp.single_apply] using this
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnonneg (i, j), hrow,
            ENNReal.ofReal_toReal (PMF.apply_ne_top μ i)]
        col_sum := fun j ↦ by
          have hcol : ∑ i : V, π (i, j) = (ν j).toReal := by
            have := congrArg (fun f : V →₀ ℝ ↦ f j) hsnd
            simpa [m₂, Finsupp.mapDomain, Finsupp.sum_fintype, Fintype.sum_prod_type,
              Finsupp.single_apply] using this
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnonneg (i, j), hcol,
            ENNReal.ofReal_toReal (PMF.apply_ne_top ν j)] }
    refine csInf_le (bddBelow_transportCost (Dist.dist : V → V → ℝ) μ ν) ⟨A, ?_⟩
    change A.cost (fun q : V × V ↦ Dist.dist q.1 q.2) =
      π.sum fun p w ↦ w * Dist.dist p.1 p.2
    rw [TransportMatrix.cost_def, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have htoReal : A.toRealFun p = π p := by
      rw [TransportMatrix.toRealFun_apply]
      exact ENNReal.toReal_ofReal (hnonneg p)
    rw [htoReal, mul_comm]
  · refine le_csInf ⟨_, ⟨TransportMatrix.independent μ ν, rfl⟩⟩ ?_
    rintro r ⟨A, rfl⟩
    let π : V × V →₀ ℝ := Finsupp.equivFunOnFinite.symm A.toRealFun
    have hπ : m₁.IsCoupling m₂ π := by
      rw [OptimalTransport.FiniteProbMeasure.isCoupling_iff]
      refine ⟨fun p ↦ A.toRealFun_nonneg p, ?_, ?_⟩
      · ext i
        have hfin : ∀ j : V, A.matrix i j ≠ ⊤ := fun j ↦
          ne_top_of_le_ne_top (PMF.apply_ne_top μ i)
            ((Finset.single_le_sum (f := fun b ↦ A.matrix i b)
              (fun _ _ ↦ zero_le) (Finset.mem_univ j)).trans_eq (A.row_sum i))
        have hsum : ∑ j : V, (A.matrix i j).toReal = (μ i).toReal := by
          rw [← ENNReal.toReal_sum fun j _ ↦ hfin j, A.row_sum i]
        simpa [π, m₁, Finsupp.mapDomain, Finsupp.sum_fintype, Fintype.sum_prod_type,
          Finsupp.single_apply] using hsum
      · ext j
        have hfin : ∀ i : V, A.matrix i j ≠ ⊤ := fun i ↦
          ne_top_of_le_ne_top (PMF.apply_ne_top ν j)
            ((Finset.single_le_sum (f := fun a ↦ A.matrix a j)
              (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans_eq (A.col_sum j))
        have hsum : ∑ i : V, (A.matrix i j).toReal = (ν j).toReal := by
          rw [← ENNReal.toReal_sum fun i _ ↦ hfin i, A.col_sum j]
        simpa [π, m₂, Finsupp.mapDomain, Finsupp.sum_fintype, Fintype.sum_prod_type,
          Finsupp.single_apply] using hsum
    have hbdd : BddBelow { r : ℝ | ∃ π' : V × V →₀ ℝ,
        m₁.IsCoupling m₂ π' ∧ π'.sum (fun p w ↦ w * Dist.dist p.1 p.2) = r } := by
      refine ⟨0, ?_⟩
      rintro _ ⟨π', hπ', rfl⟩
      rw [OptimalTransport.FiniteProbMeasure.isCoupling_iff] at hπ'
      exact Finsupp.sum_nonneg fun p _ ↦ mul_nonneg (hπ'.1 p) dist_nonneg
    refine csInf_le hbdd ⟨π, hπ, ?_⟩
    change π.sum (fun p w ↦ w * Dist.dist p.1 p.2) =
      A.cost (fun q : V × V ↦ Dist.dist q.1 q.2)
    rw [TransportMatrix.cost_def, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact mul_comm _ _

end DirectedWassersteinMetric

/-! ### 4. Non-Vacuity and Asymmetry Benchmark Witnesses -/

section Witnesses

private def cycleThreeWitness : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

private lemma cycleThreeWitness_adj_iff (i j : Fin 3) :
    cycleThreeWitness.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) :=
  Iff.rfl

private lemma cycleThreeWitness_isLoopless : cycleThreeWitness.IsLoopless := by
  intro i hi
  fin_cases i <;> simp [cycleThreeWitness_adj_iff] at hi

private lemma cycleThreeWitness_isStronglyConnected :
    cycleThreeWitness.IsStronglyConnected := by
  have h01 : cycleThreeWitness.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : cycleThreeWitness.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h20 : cycleThreeWitness.Adj 2 0 := Or.inr (Or.inr ⟨rfl, rfl⟩)
  intro u v
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact (Relation.ReflTransGen.single h01).tail h12
  · exact (Relation.ReflTransGen.single h12).tail h20
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h12
  · exact Relation.ReflTransGen.single h20
  · exact (Relation.ReflTransGen.single h20).tail h01
  · exact Relation.ReflTransGen.refl

private lemma cycleThreeWitness_weightedDist_asymm :
    let d := cycleThreeWitness.weightedDist (fun _ _ _ ↦ (1 : ℝ))
    d 0 1 = 1 ∧ d 1 0 = 2 ∧ d 0 1 ≠ d 1 0 := by
  intro d
  have hconn := cycleThreeWitness_isStronglyConnected
  have : IsDirectedMetric d :=
    hconn.isDirectedMetric_weightedDist (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one)
  have h01_le : d 0 1 ≤ 1 :=
    cycleThreeWitness.weightedDist_le_of_adj _ (fun _ _ _ ↦ zero_le_one) (Or.inl ⟨rfl, rfl⟩)
  have h01_ge : 1 ≤ d 0 1 := by
    obtain ⟨p, _, hp⟩ := hconn.exists_isPath_weightedPathLength_eq_weightedDist
      (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) 0 1
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (p.arrows_ne_nil (by decide : (0 : Fin 3) ≠ 1))
    have hlen : 1 ≤ cycleThreeWitness.weightedPathLength (fun _ _ _ ↦ (1 : ℝ)) p := by
      rw [weightedPathLength_eq_sum_arrows, hal, List.map_cons, List.sum_cons]
      linarith [List.sum_nonneg (by simp : ∀ r ∈ l.map (fun _ ↦ (1 : ℝ)), (0 : ℝ) ≤ r)]
    linarith
  have h01 : d 0 1 = 1 := le_antisymm h01_le h01_ge
  have h12 : d 1 2 ≤ 1 :=
    cycleThreeWitness.weightedDist_le_of_adj _ (fun _ _ _ ↦ zero_le_one) (Or.inr (Or.inl ⟨rfl,
      rfl⟩))
  have h20 : d 2 0 ≤ 1 :=
    cycleThreeWitness.weightedDist_le_of_adj _ (fun _ _ _ ↦ zero_le_one) (Or.inr (Or.inr ⟨rfl,
      rfl⟩))
  have h10_le : d 1 0 ≤ 2 := by
    have := IsDirectedMetric.triangle (d := d) 1 2 0
    linarith
  have h10_ge : 2 ≤ d 1 0 := by
    obtain ⟨p, _, hp⟩ := hconn.exists_isPath_weightedPathLength_eq_weightedDist
      (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) 1 0
    have hlen2 : 2 ≤ p.length := by
      cases p with
      | cons q e =>
        cases q with
        | nil =>
          have hadj : cycleThreeWitness.Adj 1 0 := e.down
          rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
        | cons q' e' =>
          simp [Quiver.Path.length_cons]
    have hplen :
        cycleThreeWitness.weightedPathLength (fun _ _ _ ↦ (1 : ℝ)) p = (p.length : ℝ) := by
      rw [weightedPathLength_eq_sum_arrows]
      simp
    have h2r : (2 : ℝ) ≤ p.length := by exact_mod_cast hlen2
    linarith
  have h10 : d 1 0 = 2 := le_antisymm h10_le h10_ge
  refine ⟨h01, h10, ?_⟩
  linarith

/-- Existence of a finite strongly connected loopless digraph on `Fin 3` whose unit-length
shortest-path directed metric agrees with `Digraph.dist` and exhibits strict directional asymmetry
for both shortest-path distance (`d 0 1 = 1 ≠ 2 = d 1 0`) and Dirac $1$-Wasserstein transport
(`W₁(δ₁, δ₀) = 2 ≠ 1 = W₁(δ₀, δ₁)`). -/
theorem exists_fin3_weightedDist_and_wasserstein_asymm :
    ∃ D : Digraph (Fin 3),
      D.IsStronglyConnected ∧ D.IsLoopless ∧
        let d := D.weightedDist (fun _ _ _ ↦ (1 : ℝ))
        d 0 1 = 1 ∧ d 1 0 = 2 ∧ d 0 1 ≠ d 1 0 ∧
          (∀ u v : Fin 3, d u v = (D.dist u v : ℝ)) ∧
          directedWasserstein d (PMF.pure 1) (PMF.pure 0) = 2 ∧
          directedWasserstein d (PMF.pure 0) (PMF.pure 1) = 1 := by
  refine ⟨cycleThreeWitness, cycleThreeWitness_isStronglyConnected,
    cycleThreeWitness_isLoopless, ?_⟩
  dsimp only
  have : IsDirectedMetric (cycleThreeWitness.weightedDist (fun _ _ _ ↦ (1 : ℝ))) :=
    cycleThreeWitness_isStronglyConnected.isDirectedMetric_weightedDist
      (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one)
  rcases cycleThreeWitness_weightedDist_asymm with ⟨h01, h10, hne⟩
  refine ⟨h01, h10, hne, cycleThreeWitness_isStronglyConnected.weightedDist_unit_eq_dist, ?_, ?_⟩
  · rw [directedWasserstein_pure]; exact h10
  · rw [directedWasserstein_pure]; exact h01

end Witnesses

end Digraph

