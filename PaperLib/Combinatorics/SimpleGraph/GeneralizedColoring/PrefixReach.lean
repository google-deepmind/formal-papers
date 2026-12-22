module

public import PaperLib.Combinatorics.SimpleGraph.Admissibility
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedColoring.PrefixOrder
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort

/-!
# Prefix-Order Generalized Coloring Numbers and Estimated Backconnectivity

This module develops left-to-right qualifying paths, strong and weak $r$-reachability sets,
$r$-backconnectivity, shortest qualifying paths, and estimated $r$-backconnectivity on simple
graphs equipped with prefix orders (`PaperLib.SimpleGraph.IsPrefixOrder`), and connects them via
order duality to the canonical total-order invariants `SimpleGraph.admissibility`,
`SimpleGraph.strongColoringNumber`, and `SimpleGraph.weakColoringNumber` under standard Lean
axioms.

## Main definitions

- `PaperLib.SimpleGraph.IsQualifyingPath`, `PaperLib.SimpleGraph.IsWeakQualifyingPath`:
  left-to-right strong and weak $r$-qualifying paths under a relation `lt : V → V → Prop`.
- `PaperLib.SimpleGraph.prefixReachSet`, `PaperLib.SimpleGraph.prefixWeakReachSet`: strong and
  weak $r$-reachability sets of a vertex `u` under `lt`.
- `PaperLib.SimpleGraph.prefixBackconnectivity`: $r$-backconnectivity of `u` under `lt`, defined
  via `SimpleGraph.pathPackingNumber`.
- `PaperLib.SimpleGraph.prefixCol`, `PaperLib.SimpleGraph.prefixWcol`,
  `PaperLib.SimpleGraph.prefixAdm`: maximum strong reach, weak reach, and backconnectivity over
  `V` under `lt`.
- `PaperLib.SimpleGraph.reachDist`: minimum radius `i` for which `v ∈ prefixReachSet G lt i u`.
- `PaperLib.SimpleGraph.IsShortestQualifyingPath`, `PaperLib.SimpleGraph.IsEstPacking`,
  `PaperLib.SimpleGraph.estBackconnectivity`: shortest $r$-qualifying paths, vertex-disjoint
  packings thereof, and estimated $r$-backconnectivity.

## Main results

- `PaperLib.SimpleGraph.IsQualifyingPath.isWeakQualifyingPath`,
  `PaperLib.SimpleGraph.prefixAdm_le_prefixCol`, `PaperLib.SimpleGraph.prefixCol_le_prefixWcol`:
  qualifying-path inclusion and the ordered hierarchy under `IsPrefixOrder`.
- `PaperLib.SimpleGraph.strongColoringNumber_eq_sInf_prefixCol`,
  `PaperLib.SimpleGraph.weakColoringNumber_eq_sInf_prefixWcol`,
  `PaperLib.SimpleGraph.admissibility_eq_sInf_prefixAdm`: exact order-duality agreement between
  left-to-right and right-to-left generalized coloring numbers and $r$-admissibility, together
  with graph-isomorphism invariance (`strongColoringNumber_congr`, `weakColoringNumber_congr`,
  `admissibility_congr`).
- `PaperLib.SimpleGraph.exists_unordered_prefixBackconnectivity_le_admissibility`: every prefix
  order on a nonempty finite graph admits an unordered vertex `u` with
  `prefixBackconnectivity G lt r u ≤ G.admissibility r`.
- `PaperLib.SimpleGraph.estBackconnectivity_false_eq_degree`,
  `PaperLib.SimpleGraph.estBackconnectivity_append_eq_of_notMem_prefixReachSet`: initialization at
  vertex degree and selective-update invariance for incremental prefix extension.

## References

- H. A. Kierstead and D. Yang, *Orderings on graphs and game coloring number*, Order 20 (2003),
  255–264, `doi:10.1023/B:ORDE.0000026489.93166.cb`.
- X. Zhu, *Colouring graphs with bounded generalized colouring number*, Discrete Mathematics 309
  (2009), 5562–5568, `doi:10.1016/j.disc.2008.03.024`.
- Z. Dvořák, *Constant-factor approximation of the domination number in sparse graphs*, European
  Journal of Combinatorics 34 (2013), 833–840, `doi:10.1016/j.ejc.2012.12.004`.
* Michael Breen-McKay, Brian Lavallee, Blair D. Sullivan, *Hardness of the Generalized Coloring
  Numbers*, arXiv:2112.10562 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped Finset

private lemma length_takeUntil_le {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u z w : V}
    (p : G.Walk u w) (hz : z ∈ p.support) : (p.takeUntil z hz).length ≤ p.length := by
  have hsum : (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length := by
    rw [← Walk.length_append, Walk.take_spec p hz]
  omega

private lemma walk_toPath_qualifying {V : Type*} {G : SimpleGraph V} {lt : V → V → Prop}
    {r : ℕ} {u v : V} (w : G.Walk u v) (hlen : w.length ≤ r)
    (hint : ∀ x ∈ w.support, x ≠ u → x ≠ v → lt x u) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ r ∧
      ∀ x ∈ p.support, x ≠ u → x ≠ v → lt x u := by
  classical
  exact ⟨w.bypass, w.bypass_isPath, w.length_bypass_le_length.trans hlen,
    fun x hx ↦ hint x (w.support_bypass_subset_support hx)⟩

/-! ### Qualifying paths, reachability sets, and backconnectivity under prefix orders -/

section QualifyingAndReach

variable {V : Type*}

/-- A walk `p : G.Walk u v` is an $r$-qualifying path under `lt` if it is a simple path between
distinct vertices `u ≠ v` of length at most `r` with `¬ lt v u` whose internal vertices all
satisfy `lt x u`. -/
@[expose] def IsQualifyingPath (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) {u v : V}
    (p : G.Walk u v) : Prop :=
  u ≠ v ∧ p.IsPath ∧ p.length ≤ r ∧ ¬ lt v u ∧
    ∀ x ∈ p.support, x ≠ u → x ≠ v → lt x u

/-- Every $r$-qualifying path has length at least `1`. -/
theorem IsQualifyingPath.one_le_length {G : SimpleGraph V} {lt : V → V → Prop} {r : ℕ} {u v : V}
    {p : G.Walk u v} (hp : IsQualifyingPath G lt r p) : 1 ≤ p.length := by
  by_contra h0
  exact hp.1 (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h0))

/-- Radius monotonicity of `IsQualifyingPath`. -/
theorem IsQualifyingPath.mono_radius {G : SimpleGraph V} {lt : V → V → Prop} {r₁ r₂ : ℕ}
    {u v : V} {p : G.Walk u v} (hp : IsQualifyingPath G lt r₁ p) (hr : r₁ ≤ r₂) :
    IsQualifyingPath G lt r₂ p :=
  ⟨hp.1, hp.2.1, hp.2.2.1.trans hr, hp.2.2.2.1, hp.2.2.2.2⟩

/-- A walk `p : G.Walk u v` is a weak $r$-qualifying path under `lt` if it is a simple path
between distinct vertices `u ≠ v` of length at most `r` with `¬ lt v u` whose internal vertices
all satisfy `lt x v`. -/
@[expose] def IsWeakQualifyingPath (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) {u v : V}
    (p : G.Walk u v) : Prop :=
  u ≠ v ∧ p.IsPath ∧ p.length ≤ r ∧ ¬ lt v u ∧
    ∀ x ∈ p.support, x ≠ u → x ≠ v → lt x v

/-- Every weak $r$-qualifying path has length at least `1`. -/
theorem IsWeakQualifyingPath.one_le_length {G : SimpleGraph V} {lt : V → V → Prop} {r : ℕ}
    {u v : V} {p : G.Walk u v} (hp : IsWeakQualifyingPath G lt r p) : 1 ≤ p.length := by
  by_contra h0
  exact hp.1 (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h0))

/-- Radius monotonicity of `IsWeakQualifyingPath`. -/
theorem IsWeakQualifyingPath.mono_radius {G : SimpleGraph V} {lt : V → V → Prop} {r₁ r₂ : ℕ}
    {u v : V} {p : G.Walk u v} (hp : IsWeakQualifyingPath G lt r₁ p) (hr : r₁ ≤ r₂) :
    IsWeakQualifyingPath G lt r₂ p :=
  ⟨hp.1, hp.2.1, hp.2.2.1.trans hr, hp.2.2.2.1, hp.2.2.2.2⟩

/-- In a prefix order, every $r$-qualifying path is also a weak $r$-qualifying path. -/
theorem IsQualifyingPath.isWeakQualifyingPath {G : SimpleGraph V} {lt : V → V → Prop}
    [IsPrefixOrder lt] {r : ℕ} {u v : V} {p : G.Walk u v} (hp : IsQualifyingPath G lt r p) :
    IsWeakQualifyingPath G lt r p :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun x hx hxu hxv ↦
    IsPrefixOrder.lt_of_lt_of_not_lt_of_ne (hp.2.2.2.2 x hx hxu hxv) hp.2.2.2.1 hp.1⟩

/-- `IsQualifyingPath` at start vertex `u` depends only on the strict predecessor predicate
`fun x ↦ lt x u`. -/
theorem isQualifyingPath_congr_lt {G : SimpleGraph V} {lt₁ lt₂ : V → V → Prop} {r : ℕ} {u v : V}
    (hlt : ∀ x, lt₁ x u ↔ lt₂ x u) {p : G.Walk u v} :
    IsQualifyingPath G lt₁ r p ↔ IsQualifyingPath G lt₂ r p := by
  simp only [IsQualifyingPath, hlt]

/-- The set `R_r(u, G_σ)` of vertices $r$-reachable from `u` in `G` under `lt`. -/
@[expose] def prefixReachSet (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) (u : V) : Set V :=
  {v : V | ∃ p : G.Walk u v, IsQualifyingPath G lt r p}

/-- Membership in `prefixReachSet G lt r u`. -/
theorem mem_prefixReachSet_iff {G : SimpleGraph V} {lt : V → V → Prop} {r : ℕ} {u v : V} :
    v ∈ prefixReachSet G lt r u ↔ ∃ p : G.Walk u v, IsQualifyingPath G lt r p :=
  Iff.rfl

/-- The set `W_r(u, G_σ)` of vertices weakly $r$-reachable from `u` in `G` under `lt`. -/
@[expose] def prefixWeakReachSet (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) (u : V) : Set V :=
  {v : V | ∃ p : G.Walk u v, IsWeakQualifyingPath G lt r p}

/-- Membership in `prefixWeakReachSet G lt r u`. -/
theorem mem_prefixWeakReachSet_iff {G : SimpleGraph V} {lt : V → V → Prop} {r : ℕ} {u v : V} :
    v ∈ prefixWeakReachSet G lt r u ↔ ∃ p : G.Walk u v, IsWeakQualifyingPath G lt r p :=
  Iff.rfl

/-- No vertex is $r$-reachable from itself. -/
@[simp]
theorem notMem_prefixReachSet_self (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) (u : V) :
    u ∉ prefixReachSet G lt r u :=
  fun ⟨_, h⟩ ↦ h.1 rfl

/-- No vertex is weakly $r$-reachable from itself. -/
@[simp]
theorem notMem_prefixWeakReachSet_self (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) (u : V) :
    u ∉ prefixWeakReachSet G lt r u :=
  fun ⟨_, h⟩ ↦ h.1 rfl

/-- At radius `0`, `prefixReachSet` is empty. -/
@[simp]
theorem prefixReachSet_zero (G : SimpleGraph V) (lt : V → V → Prop) (u : V) :
    prefixReachSet G lt 0 u = ∅ := by
  ext v
  simp only [mem_prefixReachSet_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  exact fun p hp ↦ hp.1 (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp.2.2.1))

/-- At radius `0`, `prefixWeakReachSet` is empty. -/
@[simp]
theorem prefixWeakReachSet_zero (G : SimpleGraph V) (lt : V → V → Prop) (u : V) :
    prefixWeakReachSet G lt 0 u = ∅ := by
  ext v
  simp only [mem_prefixWeakReachSet_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  exact fun p hp ↦ hp.1 (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp.2.2.1))

/-- Every $r$-reachable vertex is weakly $r$-reachable under any prefix order. -/
theorem prefixReachSet_subset_prefixWeakReachSet (G : SimpleGraph V) (lt : V → V → Prop)
    [IsPrefixOrder lt] (r : ℕ) (u : V) :
    prefixReachSet G lt r u ⊆ prefixWeakReachSet G lt r u :=
  fun _ ⟨p, hp⟩ ↦ ⟨p, hp.isWeakQualifyingPath⟩

/-- Radius monotonicity of `prefixReachSet`. -/
@[gcongr]
theorem prefixReachSet_mono_radius (G : SimpleGraph V) (lt : V → V → Prop) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (u : V) :
    prefixReachSet G lt r₁ u ⊆ prefixReachSet G lt r₂ u :=
  fun _ ⟨p, hp⟩ ↦ ⟨p, hp.mono_radius hr⟩

/-- Radius monotonicity of `prefixWeakReachSet`. -/
@[gcongr]
theorem prefixWeakReachSet_mono_radius (G : SimpleGraph V) (lt : V → V → Prop) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (u : V) :
    prefixWeakReachSet G lt r₁ u ⊆ prefixWeakReachSet G lt r₂ u :=
  fun _ ⟨p, hp⟩ ↦ ⟨p, hp.mono_radius hr⟩

/-- `prefixReachSet` depends only on the strict predecessor set of `u`. -/
theorem prefixReachSet_congr_lt (G : SimpleGraph V) {lt₁ lt₂ : V → V → Prop} (r : ℕ) (u : V)
    (hlt : ∀ x, lt₁ x u ↔ lt₂ x u) :
    prefixReachSet G lt₁ r u = prefixReachSet G lt₂ r u := by
  ext v
  simp only [mem_prefixReachSet_iff, isQualifyingPath_congr_lt hlt]

private lemma adj_of_path_length_le_one {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (p : G.Walk u v) (hlen : p.length ≤ 1) : G.Adj u v := by
  have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦ huv (Walk.eq_of_length_eq_zero h0)
  have h1 : 0 + 1 = p.length := by omega
  have hadj := p.adj_getVert_succ hpos
  rwa [Walk.getVert_zero, h1, Walk.getVert_length] at hadj

/-- Single-edge qualifying path helper for `1 ≤ r`. -/
theorem mem_prefixReachSet_of_adj {G : SimpleGraph V} {lt : V → V → Prop} {r : ℕ} (hr : 1 ≤ r)
    {u v : V} (hadj : G.Adj u v) (hvu : ¬ lt v u) : v ∈ prefixReachSet G lt r u :=
  ⟨Walk.cons hadj Walk.nil, hadj.ne,
    Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]), by simpa using hr, hvu,
    fun x hx hxu hxv ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      exact hx.elim (fun h ↦ (hxu h).elim) fun h ↦ (hxv h).elim⟩

/-- Single-edge weak qualifying path helper for `1 ≤ r`. -/
theorem mem_prefixWeakReachSet_of_adj {G : SimpleGraph V} {lt : V → V → Prop} {r : ℕ} (hr : 1 ≤ r)
    {u v : V} (hadj : G.Adj u v) (hvu : ¬ lt v u) : v ∈ prefixWeakReachSet G lt r u :=
  ⟨Walk.cons hadj Walk.nil, hadj.ne,
    Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]), by simpa using hr, hvu,
    fun x hx hxu hxv ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      exact hx.elim (fun h ↦ (hxu h).elim) fun h ↦ (hxv h).elim⟩

/-- At radius `1`, `prefixReachSet G lt 1 u` consists of the forward neighbors
`{v | G.Adj u v ∧ ¬ lt v u}`. -/
theorem prefixReachSet_one_eq (G : SimpleGraph V) (lt : V → V → Prop) (u : V) :
    prefixReachSet G lt 1 u = {v : V | G.Adj u v ∧ ¬ lt v u} := by
  ext v
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨adj_of_path_length_le_one hp.1 p hp.2.2.1, hp.2.2.2.1⟩,
    fun ⟨hadj, hvu⟩ ↦ mem_prefixReachSet_of_adj le_rfl hadj hvu⟩

/-- At radius `1`, `prefixWeakReachSet G lt 1 u` equals `prefixReachSet G lt 1 u`. -/
theorem prefixWeakReachSet_one_eq (G : SimpleGraph V) (lt : V → V → Prop) (u : V) :
    prefixWeakReachSet G lt 1 u = prefixReachSet G lt 1 u := by
  rw [prefixReachSet_one_eq]
  ext v
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨adj_of_path_length_le_one hp.1 p hp.2.2.1, hp.2.2.2.1⟩,
    fun ⟨hadj, hvu⟩ ↦ mem_prefixWeakReachSet_of_adj le_rfl hadj hvu⟩

/-- Any walk from `u` to `v` (`u ≠ v`, `¬ lt v u`) of length at most `r` whose internal vertices
satisfy `lt x u` witnesses `v ∈ prefixReachSet G lt r u` (by walk bypass). -/
theorem mem_prefixReachSet_of_walk {G : SimpleGraph V} {lt : V → V → Prop} {r : ℕ} {u v : V}
    (huv : u ≠ v) (hvu : ¬ lt v u) (w : G.Walk u v) (hlen : w.length ≤ r)
    (hint : ∀ x ∈ w.support, x ≠ u → x ≠ v → lt x u) :
    v ∈ prefixReachSet G lt r u := by
  obtain ⟨p, hp, hpl, hpi⟩ := walk_toPath_qualifying w hlen hint
  exact ⟨p, huv, hp, hpl, hvu, hpi⟩

/-- Any walk from `u` to `v` (`u ≠ v`, `¬ lt v u`) of length at most `r` whose internal vertices
satisfy `lt x v` witnesses `v ∈ prefixWeakReachSet G lt r u`. -/
theorem mem_prefixWeakReachSet_of_walk {G : SimpleGraph V} {lt : V → V → Prop} {r : ℕ} {u v : V}
    (huv : u ≠ v) (hvu : ¬ lt v u) (w : G.Walk u v) (hlen : w.length ≤ r)
    (hint : ∀ x ∈ w.support, x ≠ u → x ≠ v → lt x v) :
    v ∈ prefixWeakReachSet G lt r u := by
  classical
  exact ⟨w.bypass, huv, w.bypass_isPath, w.length_bypass_le_length.trans hlen, hvu,
    fun x hx ↦ hint x (w.support_bypass_subset_support hx)⟩

/-- The $r$-backconnectivity `B_r(u, G_σ)` of `u` in `G` with respect to `lt`: the maximum number
of pairwise internally vertex-disjoint (sharing only `u`) $r$-qualifying paths starting at `u`. -/
noncomputable def prefixBackconnectivity (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ)
    (u : V) : ℕ :=
  G.pathPackingNumber r {v : V | ¬ lt v u} u

/-- A finite set `P : Finset (G.RootedWalk u)` is an `(r, {v | ¬ lt v u})`-path packing at `u` if
and only if every walk in `P` satisfies `IsQualifyingPath G lt r` and distinct walks in `P` meet
only at `u`. -/
theorem isPathPacking_compl_lt_iff {G : SimpleGraph V} {lt : V → V → Prop} {r : ℕ} {u : V}
    {P : Finset (G.RootedWalk u)} :
    G.IsPathPacking r {v : V | ¬ lt v u} u P ↔
      (∀ q ∈ P, IsQualifyingPath G lt r q.walk) ∧
        (P : Set (G.RootedWalk u)).Pairwise fun p q ↦
          ∀ x ∈ p.walk.support, x ∈ q.walk.support → x = u := by
  rw [isPathPacking_iff]
  refine and_congr (forall₂_congr fun q _ ↦ ?_) Iff.rfl
  simp only [IsQualifyingPath, Set.mem_ofPred_eq, walk_avoids_iff, Classical.not_not]
  refine ⟨fun ⟨hp, h1, hr, ht, hav⟩ ↦ ⟨fun heq ↦ ?_, hp, hr, ht, hav⟩,
    fun h ↦ ⟨h.2.1, IsQualifyingPath.one_le_length h, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  rcases q with ⟨t, w⟩
  dsimp only at heq
  subst heq
  cases w.isPath_iff_nil.mp hp
  simp at h1

/-- Exact characterization of `prefixBackconnectivity` as the supremum of cardinalities of
disjoint $r$-qualifying path families starting at `u`. -/
theorem prefixBackconnectivity_eq_sSup (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) (u : V) :
    prefixBackconnectivity G lt r u =
      sSup {m : ℕ | ∃ P : Finset (G.RootedWalk u),
        ((∀ q ∈ P, IsQualifyingPath G lt r q.walk) ∧
          (P : Set (G.RootedWalk u)).Pairwise fun p q ↦
            ∀ x ∈ p.walk.support, x ∈ q.walk.support → x = u) ∧ #P = m} := by
  simp only [prefixBackconnectivity, pathPackingNumber_def, isPathPacking_compl_lt_iff]

/-- `prefixBackconnectivity` depends only on the strict predecessor set of `u`. -/
theorem prefixBackconnectivity_congr_lt (G : SimpleGraph V) {lt₁ lt₂ : V → V → Prop} (r : ℕ)
    (u : V) (hlt : ∀ x, lt₁ x u ↔ lt₂ x u) :
    prefixBackconnectivity G lt₁ r u = prefixBackconnectivity G lt₂ r u := by
  have hset : {v : V | ¬ lt₁ v u} = {v : V | ¬ lt₂ v u} := Set.ext fun x ↦ not_congr (hlt x)
  simp only [prefixBackconnectivity, hset]

/-- For every finite vertex type,
`prefixBackconnectivity G lt r u ≤ (prefixReachSet G lt r u).ncard`. -/
theorem prefixBackconnectivity_le_ncard_prefixReachSet [Finite V] (G : SimpleGraph V)
    (lt : V → V → Prop) (r : ℕ) (u : V) :
    prefixBackconnectivity G lt r u ≤ (prefixReachSet G lt r u).ncard := by
  obtain ⟨P, hP, hcard⟩ := G.exists_isPathPacking_card_eq r {v : V | ¬ lt v u} u
  rw [prefixBackconnectivity, ← hcard]
  have himg : RootedWalk.target '' (P : Set (G.RootedWalk u)) ⊆ prefixReachSet G lt r u := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.walk, (isPathPacking_compl_lt_iff.mp hP).1 q hq⟩
  calc #P = (P : Set (G.RootedWalk u)).ncard := (Set.ncard_coe_finset P).symm
    _ = (RootedWalk.target '' (P : Set (G.RootedWalk u))).ncard :=
      hP.target_injOn.ncard_image.symm
    _ ≤ (prefixReachSet G lt r u).ncard := Set.ncard_le_ncard himg (Set.toFinite _)

/-- Maximum strong $r$-reach `col_r(G_σ)` over all vertices under `lt`. -/
noncomputable def prefixCol [Fintype V] (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) : ℕ :=
  Finset.univ.sup fun u : V ↦ (prefixReachSet G lt r u).ncard

/-- Maximum weak $r$-reach `wcol_r(G_σ)` over all vertices under `lt`. -/
noncomputable def prefixWcol [Fintype V] (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) : ℕ :=
  Finset.univ.sup fun u : V ↦ (prefixWeakReachSet G lt r u).ncard

/-- Maximum $r$-backconnectivity `adm_r(G_σ)` over all vertices under `lt`. -/
noncomputable def prefixAdm [Fintype V] (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) : ℕ :=
  Finset.univ.sup fun u : V ↦ prefixBackconnectivity G lt r u

/-- Upper-bound characterization of `prefixCol`. -/
theorem prefixCol_le_iff [Fintype V] {G : SimpleGraph V} {lt : V → V → Prop} {r k : ℕ} :
    prefixCol G lt r ≤ k ↔ ∀ u : V, (prefixReachSet G lt r u).ncard ≤ k := by
  simp [prefixCol]

/-- Upper-bound characterization of `prefixWcol`. -/
theorem prefixWcol_le_iff [Fintype V] {G : SimpleGraph V} {lt : V → V → Prop} {r k : ℕ} :
    prefixWcol G lt r ≤ k ↔ ∀ u : V, (prefixWeakReachSet G lt r u).ncard ≤ k := by
  simp [prefixWcol]

/-- Upper-bound characterization of `prefixAdm`. -/
theorem prefixAdm_le_iff [Fintype V] {G : SimpleGraph V} {lt : V → V → Prop} {r k : ℕ} :
    prefixAdm G lt r ≤ k ↔ ∀ u : V, prefixBackconnectivity G lt r u ≤ k := by
  simp [prefixAdm]

/-- For every relation `lt`, `prefixAdm G lt r ≤ prefixCol G lt r`. -/
theorem prefixAdm_le_prefixCol [Fintype V] (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) :
    prefixAdm G lt r ≤ prefixCol G lt r :=
  Finset.sup_mono_fun fun u _ ↦ prefixBackconnectivity_le_ncard_prefixReachSet G lt r u

/-- For every prefix order `lt`, `prefixCol G lt r ≤ prefixWcol G lt r`. -/
theorem prefixCol_le_prefixWcol [Fintype V] (G : SimpleGraph V) (lt : V → V → Prop)
    [IsPrefixOrder lt] (r : ℕ) :
    prefixCol G lt r ≤ prefixWcol G lt r :=
  Finset.sup_mono_fun fun u _ ↦
    Set.ncard_le_ncard (prefixReachSet_subset_prefixWeakReachSet G lt r u) (Set.toFinite _)

end QualifyingAndReach

/-! ### Order-duality bridge to canonical total-order coloring numbers & isomorphism invariance -/

section DualBridge

universe u v
variable {V : Type u} {W : Type v}

/-- Under any linear order `l` on `V`, left-to-right `prefixReachSet` coincides with right-to-left
`SimpleGraph.strongReachableSet` under the dual linear order `Vᵒᵈ`. -/
theorem prefixReachSet_eq_dual_strongReachableSet (l : LinearOrder V) (G : SimpleGraph V)
    (r : ℕ) (u : V) :
    prefixReachSet G l.lt r u =
      @strongReachableSet V (@OrderDual.instPreorder V l.toPreorder) G r u := by
  let _ : LinearOrder V := l
  ext v
  simp only [mem_prefixReachSet_iff, IsQualifyingPath, @mem_strongReachableSet_iff V
    (@OrderDual.instPreorder V l.toPreorder)]
  constructor
  · rintro ⟨p, hne, hp, hr, hnv, hint⟩
    exact ⟨lt_of_le_of_ne (not_lt.mp hnv) hne, p, hp, hr, hint⟩
  · rintro ⟨huv, p, hp, hr, hint⟩
    exact ⟨p, huv.ne, hp, hr, not_lt_of_gt huv, hint⟩

/-- Under any linear order `l` on `V`, left-to-right `prefixWeakReachSet` coincides with
right-to-left `SimpleGraph.weakReachableSet` under the dual linear order `Vᵒᵈ`. -/
theorem prefixWeakReachSet_eq_dual_weakReachableSet (l : LinearOrder V) (G : SimpleGraph V)
    (r : ℕ) (u : V) :
    prefixWeakReachSet G l.lt r u =
      @weakReachableSet V (@OrderDual.instPreorder V l.toPreorder) G r u := by
  let _ : LinearOrder V := l
  ext v
  simp only [mem_prefixWeakReachSet_iff, IsWeakQualifyingPath, @mem_weakReachableSet_iff V
    (@OrderDual.instPreorder V l.toPreorder)]
  constructor
  · rintro ⟨p, hne, hp, hr, hnv, hint⟩
    have huv : u < v := lt_of_le_of_ne (not_lt.mp hnv) hne
    refine ⟨huv, p, hp, hr, fun x hx ↦ ?_⟩
    by_cases hxv : x = v
    · exact le_of_eq hxv
    · by_cases hxu : x = u
      · exact hxu ▸ le_of_lt huv
      · exact le_of_lt (hint x hx hxu hxv)
  · rintro ⟨huv, p, hp, hr, hle⟩
    exact ⟨p, huv.ne, hp, hr, not_lt_of_gt huv,
      fun x hx _ hxv ↦ lt_of_le_of_ne (hle x hx) hxv⟩

/-- Under any linear order `l`, `prefixBackconnectivity` equals `pathPackingNumber` into the strict
upper set `{v | l.lt u v}` (that is, `@prefixSet Vᵒᵈ`). -/
theorem prefixBackconnectivity_eq_dual_pathPackingNumber (l : LinearOrder V) (G : SimpleGraph V)
    (r : ℕ) (u : V) :
    prefixBackconnectivity G l.lt r u =
      G.pathPackingNumber r (@prefixSet V (@OrderDual.instPreorder V l.toPreorder) u) u := by
  let _ : LinearOrder V := l
  rw [prefixBackconnectivity, ← G.pathPackingNumber_sdiff_singleton_self r {v | ¬ v < u} u]
  congr 1
  ext v
  change (¬ v < u ∧ v ≠ u) ↔ u < v
  exact ⟨fun ⟨hn, hne⟩ ↦ lt_of_le_of_ne (not_lt.mp hn) hne.symm,
    fun h ↦ ⟨not_lt_of_gt h, h.ne'⟩⟩

/-- Order-duality identity for `prefixCol` and `SimpleGraph.orderedStrongColoringNumber`. -/
theorem prefixCol_eq_dual_orderedStrongColoringNumber [Fintype V] (l : LinearOrder V)
    (G : SimpleGraph V) (r : ℕ) :
    prefixCol G l.lt r =
      @orderedStrongColoringNumber Vᵒᵈ _ (@OrderDual.instLinearOrder V l)
        (G.comap OrderDual.ofDual) r := by
  simp only [prefixCol, orderedStrongColoringNumber_def]
  refine le_antisymm (Finset.sup_le fun u _ ↦ ?_) (Finset.sup_le fun u _ ↦ ?_)
  · rw [prefixReachSet_eq_dual_strongReachableSet l]
    exact Finset.le_sup_of_le (b := OrderDual.toDual u) (Finset.mem_univ _) le_rfl
  · change (@strongReachableSet V (@OrderDual.instPreorder V l.toPreorder) G r
        (OrderDual.ofDual u)).ncard ≤ _
    rw [← prefixReachSet_eq_dual_strongReachableSet l]
    exact Finset.le_sup_of_le (b := OrderDual.ofDual u) (Finset.mem_univ _) le_rfl

/-- Order-duality identity for `prefixWcol` and `SimpleGraph.orderedWeakColoringNumber`. -/
theorem prefixWcol_eq_dual_orderedWeakColoringNumber [Fintype V] (l : LinearOrder V)
    (G : SimpleGraph V) (r : ℕ) :
    prefixWcol G l.lt r =
      @orderedWeakColoringNumber Vᵒᵈ _ (@OrderDual.instLinearOrder V l)
        (G.comap OrderDual.ofDual) r := by
  simp only [prefixWcol, orderedWeakColoringNumber_def]
  refine le_antisymm (Finset.sup_le fun u _ ↦ ?_) (Finset.sup_le fun u _ ↦ ?_)
  · rw [prefixWeakReachSet_eq_dual_weakReachableSet l]
    exact Finset.le_sup_of_le (b := OrderDual.toDual u) (Finset.mem_univ _) le_rfl
  · change (@weakReachableSet V (@OrderDual.instPreorder V l.toPreorder) G r
        (OrderDual.ofDual u)).ncard ≤ _
    rw [← prefixWeakReachSet_eq_dual_weakReachableSet l]
    exact Finset.le_sup_of_le (b := OrderDual.ofDual u) (Finset.mem_univ _) le_rfl

/-- Order-duality identity for `prefixAdm` and `SimpleGraph.orderedAdmissibility`. -/
theorem prefixAdm_eq_dual_orderedAdmissibility [Fintype V] (l : LinearOrder V)
    (G : SimpleGraph V) (r : ℕ) :
    prefixAdm G l.lt r =
      @orderedAdmissibility Vᵒᵈ _ (@OrderDual.instLinearOrder V l)
        (G.comap OrderDual.ofDual) r := by
  simp only [prefixAdm, orderedAdmissibility_def]
  refine le_antisymm (Finset.sup_le fun u _ ↦ ?_) (Finset.sup_le fun u _ ↦ ?_)
  · rw [prefixBackconnectivity_eq_dual_pathPackingNumber l]
    exact Finset.le_sup_of_le (b := OrderDual.toDual u) (Finset.mem_univ _) le_rfl
  · change G.pathPackingNumber r (@prefixSet V (@OrderDual.instPreorder V l.toPreorder)
        (OrderDual.ofDual u)) (OrderDual.ofDual u) ≤ _
    rw [← prefixBackconnectivity_eq_dual_pathPackingNumber l]
    exact Finset.le_sup_of_le (b := OrderDual.ofDual u) (Finset.mem_univ _) le_rfl

/-- `G.strongColoringNumber r` equals the minimum of left-to-right `prefixCol G l.lt r` over all
linear orders `l : LinearOrder V`. -/
theorem strongColoringNumber_eq_sInf_prefixCol [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    G.strongColoringNumber r = sInf {k : ℕ | ∃ l : LinearOrder V, prefixCol G l.lt r ≤ k} := by
  rw [strongColoringNumber_def]
  congr 1
  ext k
  constructor
  · rintro ⟨l, hl⟩
    let l' : LinearOrder V :=
      @LinearOrder.lift' V Vᵒᵈ (@OrderDual.instLinearOrder V l) OrderDual.toDual
        OrderDual.toDual.injective
    refine ⟨l', prefixCol_le_iff.mpr fun u ↦ ?_⟩
    have hset : prefixReachSet G l'.lt r u = @strongReachableSet V l.toPreorder G r u := by
      rw [prefixReachSet_eq_dual_strongReachableSet l']
      rfl
    rw [hset]
    rw [@orderedStrongColoringNumber_def V _ l, Finset.sup_le_iff] at hl
    exact hl u (Finset.mem_univ u)
  · rintro ⟨l, hl⟩
    let l' : LinearOrder V :=
      @LinearOrder.lift' V Vᵒᵈ (@OrderDual.instLinearOrder V l) OrderDual.toDual
        OrderDual.toDual.injective
    refine ⟨l', ?_⟩
    rw [orderedStrongColoringNumber_def, Finset.sup_le_iff]
    intro u _
    have hset : @strongReachableSet V l'.toPreorder G r u = prefixReachSet G l.lt r u := by
      rw [prefixReachSet_eq_dual_strongReachableSet l]
      rfl
    rw [hset]
    exact prefixCol_le_iff.mp hl u

/-- `G.weakColoringNumber r` equals the minimum of left-to-right `prefixWcol G l.lt r` over all
linear orders `l : LinearOrder V`. -/
theorem weakColoringNumber_eq_sInf_prefixWcol [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    G.weakColoringNumber r = sInf {k : ℕ | ∃ l : LinearOrder V, prefixWcol G l.lt r ≤ k} := by
  rw [weakColoringNumber_def]
  congr 1
  ext k
  constructor
  · rintro ⟨l, hl⟩
    let l' : LinearOrder V :=
      @LinearOrder.lift' V Vᵒᵈ (@OrderDual.instLinearOrder V l) OrderDual.toDual
        OrderDual.toDual.injective
    refine ⟨l', prefixWcol_le_iff.mpr fun u ↦ ?_⟩
    have hset : prefixWeakReachSet G l'.lt r u = @weakReachableSet V l.toPreorder G r u := by
      rw [prefixWeakReachSet_eq_dual_weakReachableSet l']
      rfl
    rw [hset]
    rw [@orderedWeakColoringNumber_def V _ l, Finset.sup_le_iff] at hl
    exact hl u (Finset.mem_univ u)
  · rintro ⟨l, hl⟩
    let l' : LinearOrder V :=
      @LinearOrder.lift' V Vᵒᵈ (@OrderDual.instLinearOrder V l) OrderDual.toDual
        OrderDual.toDual.injective
    refine ⟨l', ?_⟩
    rw [orderedWeakColoringNumber_def, Finset.sup_le_iff]
    intro u _
    have hset : @weakReachableSet V l'.toPreorder G r u = prefixWeakReachSet G l.lt r u := by
      rw [prefixWeakReachSet_eq_dual_weakReachableSet l]
      rfl
    rw [hset]
    exact prefixWcol_le_iff.mp hl u

/-- Upper-bound characterization of `G.strongColoringNumber r` via left-to-right linear orders. -/
theorem strongColoringNumber_le_iff_exists_linearOrder [Fintype V] {G : SimpleGraph V}
    {r k : ℕ} :
    G.strongColoringNumber r ≤ k ↔ ∃ l : LinearOrder V, prefixCol G l.lt r ≤ k := by
  rw [strongColoringNumber_eq_sInf_prefixCol]
  let l₀ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  obtain ⟨l, hl⟩ := Nat.sInf_mem (s := {m : ℕ | ∃ l : LinearOrder V, prefixCol G l.lt r ≤ m})
    ⟨prefixCol G l₀.lt r, l₀, le_rfl⟩
  exact ⟨l, hl.trans h⟩

/-- Upper-bound characterization of `G.weakColoringNumber r` via left-to-right linear orders. -/
theorem weakColoringNumber_le_iff_exists_linearOrder [Fintype V] {G : SimpleGraph V} {r k : ℕ} :
    G.weakColoringNumber r ≤ k ↔ ∃ l : LinearOrder V, prefixWcol G l.lt r ≤ k := by
  rw [weakColoringNumber_eq_sInf_prefixWcol]
  let l₀ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  obtain ⟨l, hl⟩ := Nat.sInf_mem (s := {m : ℕ | ∃ l : LinearOrder V, prefixWcol G l.lt r ≤ m})
    ⟨prefixWcol G l₀.lt r, l₀, le_rfl⟩
  exact ⟨l, hl.trans h⟩

/-- Upper-bound characterization of `G.admissibility r` via left-to-right linear orders. -/
theorem admissibility_le_iff_exists_linearOrder [Fintype V] {G : SimpleGraph V} {r k : ℕ} :
    G.admissibility r ≤ k ↔ ∃ l : LinearOrder V, prefixAdm G l.lt r ≤ k := by
  rw [admissibility_le_iff, isAdmissible_iff_exists_equiv_fin]
  constructor
  · rintro ⟨ord, hord⟩
    let l₀ : LinearOrder V := LinearOrder.lift' ord.symm ord.symm.injective
    let l : LinearOrder V :=
      @LinearOrder.lift' V Vᵒᵈ (@OrderDual.instLinearOrder V l₀) OrderDual.toDual
        OrderDual.toDual.injective
    refine ⟨l, prefixAdm_le_iff.mpr fun u ↦ ?_⟩
    rw [prefixBackconnectivity_eq_dual_pathPackingNumber l]
    have hset : @prefixSet V (@OrderDual.instPreorder V l.toPreorder) u =
        {v : V | ord.symm v < ord.symm u} := rfl
    rw [hset]
    simpa using hord (ord.symm u)
  · rintro ⟨l, hl⟩
    let ld : LinearOrder V :=
      @LinearOrder.lift' V Vᵒᵈ (@OrderDual.instLinearOrder V l) OrderDual.toDual
        OrderDual.toDual.injective
    let sub := @Finset.orderIsoOfFin V ld Finset.univ (Fintype.card V) Finset.card_univ
    let iso : @OrderIso (Fin (Fintype.card V)) V _ ld.toLE :=
      { toFun := fun i ↦ (sub i).val
        invFun := fun v ↦ sub.symm ⟨v, Finset.mem_univ v⟩
        left_inv := fun i ↦ by simp
        right_inv := fun v ↦ by simp
        map_rel_iff' := @fun i j ↦ sub.map_rel_iff' }
    refine ⟨iso.toEquiv, fun i ↦ ?_⟩
    have hset : {v : V | iso.symm v < i} = @prefixSet V (@OrderDual.instPreorder V l.toPreorder)
        (iso i) := by
      ext v
      change iso.symm v < i ↔ l.lt (iso i) v
      have heq := iso.lt_iff_lt (x := iso.symm v) (y := i)
      rw [iso.apply_symm_apply] at heq
      exact heq.symm
    change G.pathPackingNumber r {v : V | iso.symm v < i} (iso i) ≤ k
    rw [hset, ← prefixBackconnectivity_eq_dual_pathPackingNumber l]
    exact prefixAdm_le_iff.mp hl (iso i)

/-- `G.admissibility r` equals the minimum of left-to-right `prefixAdm G l.lt r` over all linear
orders on `V`. -/
theorem admissibility_eq_sInf_prefixAdm [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    G.admissibility r = sInf {k : ℕ | ∃ l : LinearOrder V, prefixAdm G l.lt r ≤ k} := by
  apply le_antisymm
  · let l₀ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
    exact le_csInf ⟨prefixAdm G l₀.lt r, l₀, le_rfl⟩
      fun _ hk ↦ admissibility_le_iff_exists_linearOrder.mpr hk
  · exact Nat.sInf_le (admissibility_le_iff_exists_linearOrder.mp le_rfl)

/-- Every finite graph admits a linear order achieving `prefixAdm G l.lt r = G.admissibility r`. -/
theorem exists_linearOrder_prefixAdm_eq [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    ∃ l : LinearOrder V, prefixAdm G l.lt r = G.admissibility r := by
  obtain ⟨l, hl⟩ := admissibility_le_iff_exists_linearOrder.mp (le_refl (G.admissibility r))
  exact ⟨l, le_antisymm hl (admissibility_le_iff_exists_linearOrder.mpr ⟨l, le_rfl⟩)⟩

/-- For a complete graph on a nonempty finite type `V` and any `1 ≤ r`, the strong $r$-coloring
number is `Fintype.card V - 1`. -/
theorem strongColoringNumber_top [Fintype V] {r : ℕ} (hr : 1 ≤ r) :
    (⊤ : SimpleGraph V).strongColoringNumber r = Fintype.card V - 1 := by
  classical
  apply le_antisymm
  · let l₀ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
    refine strongColoringNumber_le_iff_exists_linearOrder.mpr ⟨l₀, prefixCol_le_iff.mpr fun u ↦ ?_⟩
    have hsub : prefixReachSet (⊤ : SimpleGraph V) l₀.lt r u ⊆ ({u}ᶜ : Set V) :=
      fun v hv hvu ↦ notMem_prefixReachSet_self _ _ _ u (Set.mem_singleton_iff.mp hvu ▸ hv)
    calc (prefixReachSet (⊤ : SimpleGraph V) l₀.lt r u).ncard
        ≤ ({u}ᶜ : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = Fintype.card V - 1 := by
        rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
  · rcases isEmpty_or_nonempty V with hE | hN
    · simp
    · obtain ⟨l, hl⟩ := strongColoringNumber_le_iff_exists_linearOrder.mp
        (le_refl ((⊤ : SimpleGraph V).strongColoringNumber r))
      let u : V := @Finset.min' V l Finset.univ Finset.univ_nonempty
      have hset : prefixReachSet (⊤ : SimpleGraph V) l.lt r u = ({u}ᶜ : Set V) := by
        ext v
        refine ⟨fun hv hvu ↦ notMem_prefixReachSet_self _ _ _ u
            (Set.mem_singleton_iff.mp hvu ▸ hv), fun hvu ↦ ?_⟩
        have hne : u ≠ v := Ne.symm (Set.mem_compl_singleton_iff.mp hvu)
        have hnv : ¬ l.lt v u :=
          @not_lt_of_ge V l.toPreorder _ _ (@Finset.min'_le V l _ v (Finset.mem_univ v))
        exact mem_prefixReachSet_of_adj hr ((top_adj u v).mpr hne) hnv
      calc Fintype.card V - 1 = ({u}ᶜ : Set V).ncard := by
            rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
        _ = (prefixReachSet (⊤ : SimpleGraph V) l.lt r u).ncard := by rw [hset]
        _ ≤ (⊤ : SimpleGraph V).strongColoringNumber r := prefixCol_le_iff.mp hl u

/-- For a complete graph on a finite type `V` and any `1 ≤ r`, the weak $r$-coloring number is
`Fintype.card V - 1`. -/
theorem weakColoringNumber_top [Fintype V] {r : ℕ} (hr : 1 ≤ r) :
    (⊤ : SimpleGraph V).weakColoringNumber r = Fintype.card V - 1 := by
  classical
  apply le_antisymm
  · let l₀ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
    refine weakColoringNumber_le_iff_exists_linearOrder.mpr ⟨l₀, prefixWcol_le_iff.mpr fun u ↦ ?_⟩
    have hsub : prefixWeakReachSet (⊤ : SimpleGraph V) l₀.lt r u ⊆ ({u}ᶜ : Set V) :=
      fun v hv hvu ↦ notMem_prefixWeakReachSet_self _ _ _ u (Set.mem_singleton_iff.mp hvu ▸ hv)
    calc (prefixWeakReachSet (⊤ : SimpleGraph V) l₀.lt r u).ncard
        ≤ ({u}ᶜ : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = Fintype.card V - 1 := by
        rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
  · calc Fintype.card V - 1 = (⊤ : SimpleGraph V).strongColoringNumber r :=
          (strongColoringNumber_top hr).symm
      _ ≤ (⊤ : SimpleGraph V).weakColoringNumber r :=
          (⊤ : SimpleGraph V).strongColoringNumber_le_weakColoringNumber r

/-- For a complete graph on a finite type `V` and any `1 ≤ r`, the $r$-admissibility is
`Fintype.card V - 1`. -/
theorem admissibility_top [Fintype V] {r : ℕ} (hr : 1 ≤ r) :
    (⊤ : SimpleGraph V).admissibility r = Fintype.card V - 1 := by
  classical
  apply le_antisymm
  · exact ((⊤ : SimpleGraph V).admissibility_le_strongColoringNumber r).trans
      (strongColoringNumber_top hr).le
  · rcases isEmpty_or_nonempty V with hE | hN
    · simp
    · obtain ⟨l, hl⟩ := exists_linearOrder_prefixAdm_eq (⊤ : SimpleGraph V) r
      rw [← hl]
      let u : V := @Finset.min' V l Finset.univ Finset.univ_nonempty
      let mkE (v : {x // x ∈ Finset.univ.erase u}) : (⊤ : SimpleGraph V).RootedWalk u :=
        ⟨v.val, Walk.cons ((top_adj u v.val).mpr (Finset.mem_erase.mp v.property).1.symm) Walk.nil⟩
      have hinj : Function.Injective mkE := fun _ _ h ↦ Subtype.ext (congrArg RootedWalk.target h)
      have hpack : (⊤ : SimpleGraph V).IsPathPacking r {v | ¬ l.lt v u} u
          ((Finset.univ.erase u).attach.image mkE) := by
        rw [isPathPacking_compl_lt_iff]
        refine ⟨fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ hne x hx₁ hx₂ ↦ ?_⟩
        · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hq
          have hne : u ≠ v.val := (Finset.mem_erase.mp v.property).1.symm
          exact ⟨hne, Walk.IsPath.cons Walk.IsPath.nil (by simp [mkE, hne]),
            by simpa [mkE] using hr,
            @not_lt_of_ge V l.toPreorder _ _ (@Finset.min'_le V l _ v.val (Finset.mem_univ _)),
            fun a ha hau hav ↦ by
              simp only [mkE, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at ha
              exact ha.elim (fun h ↦ (hau h).elim) fun h ↦ (hav h).elim⟩
        · obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₁)
          obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₂)
          simp only [mkE, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hx₁ hx₂
          exact hx₁.elim id fun h1 ↦ hx₂.elim id fun h2 ↦
            (hne (congrArg mkE (Subtype.ext (h1.symm.trans h2)))).elim
      calc Fintype.card V - 1 = #((Finset.univ.erase u).attach.image mkE) := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
              Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        _ ≤ prefixBackconnectivity (⊤ : SimpleGraph V) l.lt r u :=
            le_pathPackingNumber (Set.toFinite _) hpack
        _ ≤ prefixAdm (⊤ : SimpleGraph V) l.lt r := prefixAdm_le_iff.mp le_rfl u

/-- Graph isomorphism maps `prefixReachSet` bijectively. -/
theorem image_prefixReachSet_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (lt : W → W → Prop) (r : ℕ) (u : V) :
    e '' prefixReachSet G (fun a b ↦ lt (e a) (e b)) r u = prefixReachSet H lt r (e u) := by
  ext w
  constructor
  · rintro ⟨v, ⟨p, hne, hp, hlen, hnv, hint⟩, rfl⟩
    refine ⟨p.map e.toHom, e.injective.ne hne,
      (Walk.isPath_map_iff_of_injective e.injective).mpr hp,
      by simpa using hlen, hnv, fun y hy hyu hyv ↦ ?_⟩
    rw [Walk.support_map] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hint x hx (fun h ↦ hyu (congrArg e h)) (fun h ↦ hyv (congrArg e h))
  · rintro ⟨q, hne, hq, hlen, hnw, hint⟩
    refine ⟨e.symm w, ⟨(q.map e.symm.toHom).copy (e.symm_apply_apply u) rfl,
      fun h ↦ hne (by simpa using congrArg e h), ?_, by simpa using hlen, by simpa using hnw,
      fun x hx hxu hxv ↦ ?_⟩, e.apply_symm_apply w⟩
    · rw [Walk.isPath_copy]
      exact (Walk.isPath_map_iff_of_injective e.symm.injective).mpr hq
    · rw [Walk.support_copy, Walk.support_map] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      simpa using hint y hy (fun h ↦ hxu (by simpa using congrArg e.symm h))
        (fun h ↦ hxv (congrArg e.symm h))

/-- Graph isomorphism maps `prefixWeakReachSet` bijectively. -/
theorem image_prefixWeakReachSet_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (lt : W → W → Prop) (r : ℕ) (u : V) :
    e '' prefixWeakReachSet G (fun a b ↦ lt (e a) (e b)) r u =
      prefixWeakReachSet H lt r (e u) := by
  ext w
  constructor
  · rintro ⟨v, ⟨p, hne, hp, hlen, hnv, hint⟩, rfl⟩
    refine ⟨p.map e.toHom, e.injective.ne hne,
      (Walk.isPath_map_iff_of_injective e.injective).mpr hp,
      by simpa using hlen, hnv, fun y hy hyu hyv ↦ ?_⟩
    rw [Walk.support_map] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hint x hx (fun h ↦ hyu (congrArg e h)) (fun h ↦ hyv (congrArg e h))
  · rintro ⟨q, hne, hq, hlen, hnw, hint⟩
    refine ⟨e.symm w, ⟨(q.map e.symm.toHom).copy (e.symm_apply_apply u) rfl,
      fun h ↦ hne (by simpa using congrArg e h), ?_, by simpa using hlen, by simpa using hnw,
      fun x hx hxu hxv ↦ ?_⟩, e.apply_symm_apply w⟩
    · rw [Walk.isPath_copy]
      exact (Walk.isPath_map_iff_of_injective e.symm.injective).mpr hq
    · rw [Walk.support_copy, Walk.support_map] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      simpa using hint y hy (fun h ↦ hxu (by simpa using congrArg e.symm h))
        (fun h ↦ hxv (congrArg e.symm h))

private lemma strongColoringNumber_le_of_iso [Fintype V] [Fintype W] {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (f : G₁ ≃g G₂) (r : ℕ) :
    G₁.strongColoringNumber r ≤ G₂.strongColoringNumber r := by
  obtain ⟨l₂, hl₂⟩ := strongColoringNumber_le_iff_exists_linearOrder.mp
    (le_refl (G₂.strongColoringNumber r))
  let l₁ : LinearOrder V := @LinearOrder.lift' V W l₂ f f.injective
  refine strongColoringNumber_le_iff_exists_linearOrder.mpr ⟨l₁, prefixCol_le_iff.mpr fun u ↦ ?_⟩
  have hnc : (prefixReachSet G₁ l₁.lt r u).ncard = (prefixReachSet G₂ l₂.lt r (f u)).ncard := by
    change (prefixReachSet G₁ (fun a b ↦ l₂.lt (f a) (f b)) r u).ncard = _
    rw [← image_prefixReachSet_iso f l₂.lt r u, Set.ncard_image_of_injective _ f.injective]
  exact hnc.trans_le (prefixCol_le_iff.mp hl₂ (f u))

/-- Isomorphic finite graphs have equal strong $r$-coloring number. -/
theorem strongColoringNumber_congr [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) :
    G.strongColoringNumber r = H.strongColoringNumber r :=
  le_antisymm (strongColoringNumber_le_of_iso e r) (strongColoringNumber_le_of_iso e.symm r)

private lemma weakColoringNumber_le_of_iso [Fintype V] [Fintype W] {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (f : G₁ ≃g G₂) (r : ℕ) :
    G₁.weakColoringNumber r ≤ G₂.weakColoringNumber r := by
  obtain ⟨l₂, hl₂⟩ := weakColoringNumber_le_iff_exists_linearOrder.mp
    (le_refl (G₂.weakColoringNumber r))
  let l₁ : LinearOrder V := @LinearOrder.lift' V W l₂ f f.injective
  refine weakColoringNumber_le_iff_exists_linearOrder.mpr ⟨l₁, prefixWcol_le_iff.mpr fun u ↦ ?_⟩
  have hnc : (prefixWeakReachSet G₁ l₁.lt r u).ncard =
      (prefixWeakReachSet G₂ l₂.lt r (f u)).ncard := by
    change (prefixWeakReachSet G₁ (fun a b ↦ l₂.lt (f a) (f b)) r u).ncard = _
    rw [← image_prefixWeakReachSet_iso f l₂.lt r u, Set.ncard_image_of_injective _ f.injective]
  exact hnc.trans_le (prefixWcol_le_iff.mp hl₂ (f u))

/-- Isomorphic finite graphs have equal weak $r$-coloring number. -/
theorem weakColoringNumber_congr [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) :
    G.weakColoringNumber r = H.weakColoringNumber r :=
  le_antisymm (weakColoringNumber_le_of_iso e r) (weakColoringNumber_le_of_iso e.symm r)

private lemma prefixBackconnectivity_le_of_iso [Finite W] {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (f : G₁ ≃g G₂) (lt₂ : W → W → Prop) (r : ℕ) (u : V) :
    prefixBackconnectivity G₁ (fun a b ↦ lt₂ (f a) (f b)) r u ≤
      prefixBackconnectivity G₂ lt₂ r (f u) := by
  classical
  refine G₁.pathPackingNumber_le_of_forall r _ _ _ fun P hP ↦ ?_
  let mapRW : G₁.RootedWalk u → G₂.RootedWalk (f u) := fun q ↦ ⟨f q.target, q.walk.map f.toHom⟩
  have hinj : Function.Injective mapRW := by
    have hwalk_inj : ∀ {a b : V} (w₁ w₂ : G₁.Walk a b),
        w₁.map f.toHom = w₂.map f.toHom → w₁ = w₂ := by
      intro a b w₁
      induction w₁ with
      | nil =>
        intro w₂ h
        cases w₂ with
        | nil => rfl
        | cons _ _ => simp at h
      | @cons a c b h1 q1 ih =>
        intro w₂ h
        cases w₂ with
        | nil => simp at h
        | @cons _ c' _ h2 q2 =>
          simp only [Walk.map_cons, Walk.cons.injEq] at h
          obtain ⟨hfc, hq⟩ := h
          obtain rfl := f.injective hfc
          exact congrArg (Walk.cons h1) (ih q2 (eq_of_heq hq))
    rintro ⟨t₁, w₁⟩ ⟨t₂, w₂⟩ h
    obtain rfl : t₁ = t₂ := f.injective (congrArg RootedWalk.target h)
    have hweq : w₁.map f.toHom = w₂.map f.toHom := by simpa [mapRW] using h
    exact congrArg (RootedWalk.mk t₁) (hwalk_inj w₁ w₂ hweq)
  have hpack : G₂.IsPathPacking r {w | ¬ lt₂ w (f u)} (f u) (P.image mapRW) := by
    have hP' := (isPathPacking_compl_lt_iff (lt := fun a b ↦ lt₂ (f a) (f b))).mp hP
    rw [isPathPacking_compl_lt_iff]
    refine ⟨fun q' hq' ↦ ?_, fun q₁ hq₁ q₂ hq₂ hne y hy₁ hy₂ ↦ ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
      obtain ⟨hneq, hp, hlen, hnt, hint⟩ := hP'.1 q hq
      refine ⟨f.injective.ne hneq, (Walk.isPath_map_iff_of_injective f.injective).mpr hp,
        by simpa [mapRW] using hlen, hnt, fun y hy hyu hyt ↦ ?_⟩
      simp only [mapRW, Walk.support_map, List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hint x hx (fun h ↦ hyu (congrArg f h)) (fun h ↦ hyt (congrArg f h))
    · obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₁)
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₂)
      simp only [mapRW, Walk.support_map, List.mem_map] at hy₁ hy₂
      obtain ⟨x₁, hx₁, rfl⟩ := hy₁
      obtain ⟨x₂, hx₂, hfx⟩ := hy₂
      obtain rfl := f.injective hfx
      exact congrArg f (hP'.2 hp₁ hp₂ (fun h ↦ hne (congrArg mapRW h)) x₂ hx₁ hx₂)
  rw [← Finset.card_image_of_injective P hinj]
  exact le_pathPackingNumber (Set.toFinite _) hpack

private lemma admissibility_le_of_iso [Finite V] [Finite W] {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (f : G₁ ≃g G₂) (r : ℕ) :
    G₁.admissibility r ≤ G₂.admissibility r := by
  cases nonempty_fintype V
  cases nonempty_fintype W
  obtain ⟨l₂, hl₂⟩ := admissibility_le_iff_exists_linearOrder.mp (le_refl (G₂.admissibility r))
  let l₁ : LinearOrder V := @LinearOrder.lift' V W l₂ f f.injective
  exact admissibility_le_iff_exists_linearOrder.mpr ⟨l₁, prefixAdm_le_iff.mpr fun u ↦
    (prefixBackconnectivity_le_of_iso f l₂.lt r u).trans (prefixAdm_le_iff.mp hl₂ (f u))⟩

/-- Isomorphic finite graphs have equal $r$-admissibility. -/
theorem admissibility_congr [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) :
    G.admissibility r = H.admissibility r :=
  le_antisymm (admissibility_le_of_iso e r) (admissibility_le_of_iso e.symm r)

end DualBridge

/-! ### Unordered vertex with backconnectivity at most admissibility -/

/-- For every prefix order `lt` on a nonempty finite graph `G`, there exists an unordered vertex
`u` with `prefixBackconnectivity G lt r u ≤ G.admissibility r`. -/
theorem exists_unordered_prefixBackconnectivity_le_admissibility {V : Type*} [Finite V]
    [Nonempty V] (G : SimpleGraph V) (lt : V → V → Prop) [IsPrefixOrder lt] (r : ℕ) :
    ∃ u : V, IsUnorderedRel lt u ∧ prefixBackconnectivity G lt r u ≤ G.admissibility r := by
  classical
  cases nonempty_fintype V
  obtain ⟨ξ, hξ⟩ := exists_linearOrder_prefixAdm_eq G r
  have hne : (Finset.univ.filter (IsUnorderedRel lt)).Nonempty := by
    obtain ⟨w, hw⟩ := IsPrefixOrder.exists_isUnorderedRel_of_finite (lt := lt)
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  let u : V := @Finset.min' V ξ (Finset.univ.filter (IsUnorderedRel lt)) hne
  have hu_mem : u ∈ Finset.univ.filter (IsUnorderedRel lt) :=
    @Finset.min'_mem V ξ _ hne
  have hu_unord : IsUnorderedRel lt u := (Finset.mem_filter.mp hu_mem).2
  have hsub : {v : V | ¬ lt v u} ⊆ {v : V | ¬ ξ.lt v u} := by
    intro v hnv hξvu
    have hv_ord : IsOrderedRel lt v := by
      by_contra hv_unord
      have hv_in : v ∈ Finset.univ.filter (IsUnorderedRel lt) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          isUnorderedRel_iff_not_isOrderedRel.mpr hv_unord⟩
      exact @not_lt_of_ge V ξ.toPreorder _ _ (@Finset.min'_le V ξ _ v hv_in) hξvu
    exact hnv (IsPrefixOrder.ordered_lt_unordered hv_ord hu_unord)
  refine ⟨u, hu_unord, ?_⟩
  calc prefixBackconnectivity G lt r u
      ≤ prefixBackconnectivity G ξ.lt r u :=
        G.pathPackingNumber_mono_set r (Set.toFinite _) hsub u
    _ ≤ prefixAdm G ξ.lt r := prefixAdm_le_iff.mp le_rfl u
    _ = G.admissibility r := hξ

/-! ### Shortest qualifying paths, reach distance, and estimated backconnectivity -/

section EstimatedBackconnectivity

variable {V : Type*}

/-- Reach distance `d_v(u, G_σ)`: the minimum radius `i : ℕ` such that `v` is $i$-reachable from
`u` under `lt` (defaulting to `0` if unreachable). -/
@[expose] noncomputable def reachDist (G : SimpleGraph V) (lt : V → V → Prop) (u v : V) : ℕ :=
  sInf {i : ℕ | v ∈ prefixReachSet G lt i u}

/-- If `v ∈ prefixReachSet G lt r u`, then `v` is reachable at distance `reachDist G lt u v`, with
`1 ≤ reachDist G lt u v ≤ r`. -/
theorem reachDist_spec {G : SimpleGraph V} {lt : V → V → Prop} {r : ℕ} {u v : V}
    (hv : v ∈ prefixReachSet G lt r u) :
    v ∈ prefixReachSet G lt (reachDist G lt u v) u ∧
      1 ≤ reachDist G lt u v ∧ reachDist G lt u v ≤ r := by
  have hmem : v ∈ prefixReachSet G lt (reachDist G lt u v) u :=
    Nat.sInf_mem (s := {i : ℕ | v ∈ prefixReachSet G lt i u}) ⟨r, hv⟩
  have hpos : 1 ≤ reachDist G lt u v := by
    by_contra h0
    have hz : reachDist G lt u v = 0 := by omega
    rw [hz, prefixReachSet_zero] at hmem
    exact hmem
  exact ⟨hmem, hpos, Nat.sInf_le hv⟩

/-- For any radius `i < reachDist G lt u v`, `v` is not $i$-reachable from `u`. -/
theorem notMem_prefixReachSet_of_lt_reachDist {G : SimpleGraph V} {lt : V → V → Prop} {u v : V}
    {i : ℕ} (hi : i < reachDist G lt u v) : v ∉ prefixReachSet G lt i u :=
  fun h ↦ hi.not_ge (Nat.sInf_le h)

/-- An $r$-qualifying path `p : G.Walk u v` is shortest if no `(p.length - 1)`-qualifying `u`-`v`
path exists in `G` under `lt`. -/
@[expose] def IsShortestQualifyingPath (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) {u v : V}
    (p : G.Walk u v) : Prop :=
  IsQualifyingPath G lt r p ∧ ∀ q : G.Walk u v, ¬ IsQualifyingPath G lt (p.length - 1) q

/-- An $r$-qualifying path `p : G.Walk u v` is shortest if and only if its length equals
`reachDist G lt u v`. -/
theorem isShortestQualifyingPath_iff_length_eq_reachDist {G : SimpleGraph V} {lt : V → V → Prop}
    {r : ℕ} {u v : V} {p : G.Walk u v} :
    IsShortestQualifyingPath G lt r p ↔
      IsQualifyingPath G lt r p ∧ p.length = reachDist G lt u v := by
  refine ⟨fun ⟨hp, hmin⟩ ↦ ⟨hp, le_antisymm ?_ (Nat.sInf_le ⟨p, hp.1, hp.2.1, le_rfl, hp.2.2.2⟩)⟩,
    fun ⟨hp, hlen⟩ ↦ ⟨hp, fun q hq ↦ ?_⟩⟩
  · by_contra hgt
    have hlt : reachDist G lt u v ≤ p.length - 1 := by omega
    obtain ⟨q, hq⟩ := (reachDist_spec ⟨p, hp⟩).1
    exact hmin q (hq.mono_radius hlt)
  · have hpos := hp.one_le_length
    exact notMem_prefixReachSet_of_lt_reachDist (i := p.length - 1) (by omega) ⟨q, hq⟩

/-- `IsShortestQualifyingPath` depends only on the strict predecessor set of `u`. -/
theorem isShortestQualifyingPath_congr_lt {G : SimpleGraph V} {lt₁ lt₂ : V → V → Prop} {r : ℕ}
    {u v : V} (hlt : ∀ x, lt₁ x u ↔ lt₂ x u) {p : G.Walk u v} :
    IsShortestQualifyingPath G lt₁ r p ↔ IsShortestQualifyingPath G lt₂ r p := by
  simp only [IsShortestQualifyingPath, isQualifyingPath_congr_lt hlt]

/-- A finite set `P` of rooted walks at `u` is a shortest-qualifying packing if every member is a
shortest $r$-qualifying path and distinct members meet only at `u`. -/
@[expose] def IsEstPacking (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) (u : V)
    (P : Finset (G.RootedWalk u)) : Prop :=
  (∀ q ∈ P, IsShortestQualifyingPath G lt r q.walk) ∧
    (P : Set (G.RootedWalk u)).Pairwise fun p q ↦
      ∀ x ∈ p.walk.support, x ∈ q.walk.support → x = u

/-- Every `IsEstPacking` is an `(r, {v | ¬ lt v u})`-path packing. -/
theorem IsEstPacking.isPathPacking {G : SimpleGraph V} {lt : V → V → Prop} {r : ℕ} {u : V}
    {P : Finset (G.RootedWalk u)} (hP : IsEstPacking G lt r u P) :
    G.IsPathPacking r {v : V | ¬ lt v u} u P :=
  isPathPacking_compl_lt_iff.mpr ⟨fun q hq ↦ (hP.1 q hq).1, hP.2⟩

/-- The estimated $r$-backconnectivity `est_r(u, G_σ)`: the maximum number of pairwise internally
vertex-disjoint (aside from `u`) shortest $r$-qualifying paths starting at `u`. -/
noncomputable def estBackconnectivity (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) (u : V) :
    ℕ :=
  sSup {m : ℕ | ∃ P : Finset (G.RootedWalk u), IsEstPacking G lt r u P ∧ #P = m}

/-- For every finite vertex type, any `IsEstPacking` has size at most `estBackconnectivity`. -/
theorem IsEstPacking.card_le_estBackconnectivity [Finite V] {G : SimpleGraph V}
    {lt : V → V → Prop} {r : ℕ} {u : V} {P : Finset (G.RootedWalk u)}
    (hP : IsEstPacking G lt r u P) : #P ≤ estBackconnectivity G lt r u :=
  le_csSup ⟨({v : V | ¬ lt v u} : Set V).ncard,
    fun _ ⟨_, hQ, hc⟩ ↦ hc ▸ hQ.isPathPacking.card_le_ncard (Set.toFinite _)⟩ ⟨P, hP, rfl⟩

/-- Estimated $r$-backconnectivity never exceeds $r$-backconnectivity. -/
theorem estBackconnectivity_le_prefixBackconnectivity [Finite V] (G : SimpleGraph V)
    (lt : V → V → Prop) (r : ℕ) (u : V) :
    estBackconnectivity G lt r u ≤ prefixBackconnectivity G lt r u :=
  csSup_le ⟨0, ∅, ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩, rfl⟩
    fun _ ⟨_, hP, hc⟩ ↦ hc ▸ le_pathPackingNumber (Set.toFinite _) hP.isPathPacking

/-- `estBackconnectivity` depends only on the strict predecessor set of `u`. -/
theorem estBackconnectivity_congr_lt (G : SimpleGraph V) {lt₁ lt₂ : V → V → Prop} (r : ℕ) (u : V)
    (hlt : ∀ x, lt₁ x u ↔ lt₂ x u) :
    estBackconnectivity G lt₁ r u = estBackconnectivity G lt₂ r u := by
  simp only [estBackconnectivity, IsEstPacking, isShortestQualifyingPath_congr_lt hlt]

/-- Under the empty prefix order `fun _ _ ↦ False` and any `1 ≤ r`, the estimated
$r$-backconnectivity of `u` equals its degree `G.degree u`. -/
theorem estBackconnectivity_false_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 1 ≤ r) (u : V) :
    estBackconnectivity G (fun _ _ ↦ False) r u = G.degree u := by
  classical
  apply le_antisymm
  · refine (estBackconnectivity_le_prefixBackconnectivity G _ r u).trans
      ((prefixBackconnectivity_le_ncard_prefixReachSet G _ r u).trans ?_)
    have hsub : prefixReachSet G (fun _ _ ↦ False) r u ⊆ (G.neighborFinset u : Set V) := by
      rintro v ⟨p, hne, hp, _, _, hint⟩
      rw [Finset.mem_coe, mem_neighborFinset]
      have hlen1 : p.length ≤ 1 := by
        by_contra hgt
        let z := p.getVert 1
        have hzu : z ≠ u := fun h ↦ by
          have := hp.getVert_injOn (by omega : 1 ≤ p.length) (by omega : 0 ≤ p.length)
            (by simpa [z] using h)
          omega
        have hzv : z ≠ v := fun h ↦ by
          have := hp.getVert_injOn (by omega : 1 ≤ p.length) (le_refl p.length)
            (h.trans p.getVert_length.symm)
          omega
        exact hint z (p.getVert_mem_support 1) hzu hzv
      exact adj_of_path_length_le_one hne p hlen1
    simpa [Set.ncard_coe_finset, card_neighborFinset_eq_degree] using
      Set.ncard_le_ncard hsub (G.neighborFinset u).finite_toSet
  · let mkEdge : {v // v ∈ G.neighborFinset u} → G.RootedWalk u := fun v ↦
      ⟨v.val, Walk.cons ((mem_neighborFinset G u v.val).mp v.property) Walk.nil⟩
    have hinj : Function.Injective mkEdge := fun _ _ h ↦
      Subtype.ext (congrArg RootedWalk.target h)
    let P : Finset (G.RootedWalk u) := (G.neighborFinset u).attach.image mkEdge
    have hP : IsEstPacking G (fun _ _ ↦ False) r u P := by
      refine ⟨fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ hne x hx₁ hx₂ ↦ ?_⟩
      · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hq
        have hadj := (mem_neighborFinset G u v.val).mp v.property
        refine ⟨⟨hadj.ne, Walk.IsPath.cons Walk.IsPath.nil (by simp [mkEdge, hadj.ne]),
          by simpa [mkEdge] using hr, id, fun x hx hxu hxv ↦ by
            simp only [mkEdge, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hx
            exact hx.elim (fun h ↦ (hxu h).elim) fun h ↦ (hxv h).elim⟩,
          fun q' hq' ↦ hq'.1 (Walk.eq_of_length_eq_zero (by simpa [mkEdge] using hq'.2.2.1))⟩
      · obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₁)
        obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₂)
        simp only [mkEdge, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx₁ hx₂
        exact hx₁.elim id fun h1 ↦ hx₂.elim id fun h2 ↦
          (hne (congrArg mkEdge (Subtype.ext (h1.symm.trans h2)))).elim
    calc G.degree u = #P := by
          rw [← card_neighborFinset_eq_degree, Finset.card_image_of_injective _ hinj,
            Finset.card_attach]
      _ ≤ estBackconnectivity G (fun _ _ ↦ False) r u := hP.card_le_estBackconnectivity

/-- **Selective-update invariance**: when an unordered vertex `u` is appended to a prefix order
`lt`, the estimated $r$-backconnectivity of any remaining unordered vertex `v ≠ u` outside
`prefixReachSet G (appendUnorderedRel lt u) r u` is unchanged. -/
theorem estBackconnectivity_append_eq_of_notMem_prefixReachSet {G : SimpleGraph V}
    {lt : V → V → Prop} [IsPrefixOrder lt] {r : ℕ} {u v : V}
    (hu : IsUnorderedRel lt u) (hv : IsUnorderedRel lt v) (hvu : v ≠ u)
    (hnot : v ∉ prefixReachSet G (appendUnorderedRel lt u) r u) :
    estBackconnectivity G (appendUnorderedRel lt u) r v = estBackconnectivity G lt r v := by
  have hsame_ord : ∀ x, lt x v ↔ lt x u := fun x ↦
    (IsPrefixOrder.lt_iff_isOrderedRel_of_isUnorderedRel hv).trans
      (IsPrefixOrder.lt_iff_isOrderedRel_of_isUnorderedRel hu).symm
  have hno_path : ∀ (s : ℕ), s ≤ r → ∀ (q : G.Walk v u), q.IsPath → q.length ≤ s →
      (∀ x ∈ q.support, x ≠ v → x ≠ u → lt x v) → False := by
    intro s hs q hqp hql hqi
    apply hnot
    refine ⟨q.reverse, hvu.symm, hqp.reverse, by simpa using hql.trans hs,
      fun hvu' ↦ ?_, fun x hx hxu hxv ↦ ?_⟩
    · rw [appendUnorderedRel_lt_self_iff] at hvu'
      exact (isUnorderedRel_iff.mp hv) u hvu'
    · rw [appendUnorderedRel_lt_self_iff, ← hsame_ord]
      exact hqi x (by simpa [Walk.support_reverse] using hx) hxv hxu
  have hqual_eq : ∀ {s : ℕ}, s ≤ r → ∀ {w : V} (p : G.Walk v w),
      IsQualifyingPath G (appendUnorderedRel lt u) s p ↔ IsQualifyingPath G lt s p := by
    intro s hs w p
    constructor
    · rintro ⟨hvw, hp, hlen, hnw, hint⟩
      have hwu : w ≠ u := fun h ↦ by
        subst h
        exact hnw (appendUnorderedRel_iff.mpr (Or.inr ⟨rfl, hv, hvu⟩))
      have hu_not_supp : u ∉ p.support := by
        intro hus
        classical
        let q := p.takeUntil u hus
        refine hno_path s hs q (hp.takeUntil hus) ((length_takeUntil_le p hus).trans hlen)
          fun x hx hxv hxu ↦ ?_
        have hlt' := hint x (p.support_takeUntil_subset_support hus hx) hxv fun hxw ↦ by
          have hnodup := hp.support_nodup
          rw [← p.take_spec hus, Walk.support_append, List.nodup_append] at hnodup
          have htail : w ∈ (p.dropUntil u hus).support.tail := by
            cases p.dropUntil u hus with
            | nil => exact (hwu rfl).elim
            | cons _ r => exact r.end_mem_support
          exact hnodup.2.2 x hx w htail hxw
        exact ((appendUnorderedRel_lt_of_isUnorderedRel_iff hv hvu x).mp hlt').resolve_right hxu
      refine ⟨hvw, hp, hlen, fun hwlt ↦ hnw (appendUnorderedRel_iff.mpr (Or.inl hwlt)),
        fun x hx hxv hxw ↦ ?_⟩
      have hxu : x ≠ u := fun h ↦ hu_not_supp (h ▸ hx)
      exact ((appendUnorderedRel_lt_of_isUnorderedRel_iff hv hvu x).mp
        (hint x hx hxv hxw)).resolve_right hxu
    · rintro ⟨hvw, hp, hlen, hnw, hint⟩
      have hwu : w ≠ u := fun h ↦ by
        subst h
        exact hno_path s hs p hp hlen hint
      refine ⟨hvw, hp, hlen, fun hnw' ↦ ?_,
        fun x hx hxv hxw ↦ appendUnorderedRel_iff.mpr (Or.inl (hint x hx hxv hxw))⟩
      exact ((appendUnorderedRel_lt_of_isUnorderedRel_iff hv hvu w).mp hnw').elim hnw hwu
  have hshort_eq : ∀ {w : V} (p : G.Walk v w),
      IsShortestQualifyingPath G (appendUnorderedRel lt u) r p ↔
        IsShortestQualifyingPath G lt r p := by
    intro w p
    refine ⟨fun ⟨hp, hm⟩ ↦ ?_, fun ⟨hp, hm⟩ ↦ ?_⟩
    · have hp' := (hqual_eq le_rfl p).mp hp
      exact ⟨hp', fun q hq ↦ hm q ((hqual_eq (by have := hp.2.2.1; omega) q).mpr hq)⟩
    · have hp' := (hqual_eq le_rfl p).mpr hp
      exact ⟨hp', fun q hq ↦ hm q ((hqual_eq (by have := hp.2.2.1; omega) q).mp hq)⟩
  simp only [estBackconnectivity, IsEstPacking, hshort_eq]

private example : (⊤ : SimpleGraph (Fin 4)).strongColoringNumber 2 = 3 ∧
    (⊤ : SimpleGraph (Fin 4)).weakColoringNumber 2 = 3 ∧
    (⊤ : SimpleGraph (Fin 4)).admissibility 2 = 3 := by
  simp [strongColoringNumber_top, weakColoringNumber_top, admissibility_top]

end EstimatedBackconnectivity

end PaperLib.SimpleGraph
