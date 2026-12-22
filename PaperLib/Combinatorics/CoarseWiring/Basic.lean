module

public import PaperLib.Combinatorics.CoarseWiring.TopRealization
public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coarse Wirings, Wiring Profiles, Regular Maps, and Graph Thickenings

This module develops the combinatorial foundation of coarse wirings between simple graphs:
bounded-degree graphs, coarse $k$-wirings with their image subgraphs, volumes, diameters, and
loop-erased paths (`SimpleGraph.Wiring.toPath`), wiring profiles (`SimpleGraph.wiringProfile`)
and their composition inequality, $\kappa$-regular maps between metric spaces and graphs
(`Metric.IsRegularMap`, `SimpleGraph.IsRegularGraphMap`), bridges from quasi-isometric embeddings,
linear wiring-profile bounds under regular maps, and injective wirings into $T$-thickened graphs
(`SimpleGraph.thickeningGraph`).

## Main declarations

- `SimpleGraph.HasMaxDegreeLE`, `SimpleGraph.hasMaxDegreeLE_iff_degree_le`,
  `SimpleGraph.HasMaxDegreeLE.mono`, `SimpleGraph.HasMaxDegreeLE.subgraph`,
  `SimpleGraph.HasMaxDegreeLE.two_mul_card_edgeFinset_le`,
  `SimpleGraph.HasMaxDegreeLE.ball_encard_le`.
- `SimpleGraph.Wiring`, `SimpleGraph.Wiring.imageVerts`, `SimpleGraph.Wiring.imageEdges`,
  `SimpleGraph.Wiring.imageSubgraph`, `SimpleGraph.Wiring.evolume`, `SimpleGraph.Wiring.volume`,
  `SimpleGraph.Wiring.diam`, `SimpleGraph.Wiring.IsCoarse`, `SimpleGraph.Wiring.toPath`,
  `SimpleGraph.minWiringVolume`, `SimpleGraph.wiringProfile`.
- `SimpleGraph.Wiring.comp`, `SimpleGraph.wiringProfile_comp_le`.
- `Metric.IsRegularMap`, `SimpleGraph.IsRegularGraphMap`, `Metric.IsRegularMap.isRegularGraphMap`,
  `Metric.IsQuasiIsometricEmbedding.isRegularMap_withGraphDist`,
  `Metric.IsQuasiIsometricEmbedding.isRegularGraphMap`,
  `SimpleGraph.exists_wiringProfile_le_of_isRegularGraphMap`,
  `SimpleGraph.exists_wiring_of_isRegularGraphMap`, `SimpleGraph.exists_wiringProfile_regular_comp`.
- `SimpleGraph.thickeningGraph`, `SimpleGraph.Wiring.IsInjective`,
  `SimpleGraph.exists_injective_wiring_thickeningGraph`.
- `SimpleGraph.Wiring.id`, `SimpleGraph.wiringProfile_one_completeGraph_fin3`,
  `SimpleGraph.not_isCoarse_zero_of_nonempty`.

## References

* Peter Bradshaw, *Cooperative colorings of forests*, arXiv:2204.10968 (2022) (source licensed
  under CC0 1.0).
-/

@[expose] public section

open Set
open scoped NNReal ENNReal

namespace SimpleGraph

private lemma encard_biUnion_finset_le {α β : Type*} (t : Finset α) (f : α → Set β) :
    (⋃ x ∈ (t : Set α), f x).encard ≤ ∑ x ∈ t, (f x).encard := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hxt]
    exact (Set.encard_union_le _ _).trans (add_le_add_right ih _)

private lemma encard_biUnion_le_mul {α β : Type*} {s : Set α} {f : α → Set β} {a b : ℕ}
    (hs : s.encard ≤ a) (hf : ∀ x ∈ s, (f x).encard ≤ b) :
    (⋃ x ∈ s, f x).encard ≤ (a * b : ℕ) := by
  have hfin : s.Finite := Set.finite_of_encard_le_coe hs
  calc (⋃ x ∈ s, f x).encard = (⋃ x ∈ (hfin.toFinset : Set α), f x).encard := by simp
    _ ≤ ∑ x ∈ hfin.toFinset, (f x).encard := encard_biUnion_finset_le hfin.toFinset f
    _ ≤ ∑ _x ∈ hfin.toFinset, (b : ℕ∞) :=
        Finset.sum_le_sum fun x hx ↦ hf x (hfin.mem_toFinset.mp hx)
    _ = s.encard * b := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]
    _ ≤ (a : ℕ∞) * b := mul_le_mul_left hs b
    _ = ((a * b : ℕ) : ℕ∞) := by norm_cast

/-! ### Bounded-Degree Graphs and Canonical Edge Endpoints -/

section BoundedDegree
variable {V : Type*}

/-- A simple graph $\Gamma$ has maximum degree at most $d$ if every vertex has at most $d$
neighbors (measured via `Set.encard`). -/
def HasMaxDegreeLE (Γ : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v : V, (Γ.neighborSet v).encard ≤ d

/-- Logical characterization of `SimpleGraph.HasMaxDegreeLE`. -/
@[simp, grind =] lemma hasMaxDegreeLE_iff (Γ : SimpleGraph V) (d : ℕ) :
    Γ.HasMaxDegreeLE d ↔ ∀ v : V, (Γ.neighborSet v).encard ≤ d := Iff.rfl

/-- On a finite graph with decidable adjacency, `HasMaxDegreeLE d` is equivalent to `degree v ≤ d`
at every vertex. -/
theorem hasMaxDegreeLE_iff_degree_le (Γ : SimpleGraph V) [Fintype V] [DecidableRel Γ.Adj] (d : ℕ) :
    Γ.HasMaxDegreeLE d ↔ ∀ v : V, Γ.degree v ≤ d := by
  simp [HasMaxDegreeLE, ← Γ.card_neighborSet_eq_degree]

/-- Monotonicity of `SimpleGraph.HasMaxDegreeLE` in the degree bound. -/
theorem HasMaxDegreeLE.mono {Γ : SimpleGraph V} {d d' : ℕ} (h : Γ.HasMaxDegreeLE d)
    (hdd' : d ≤ d') : Γ.HasMaxDegreeLE d' := fun v ↦ (h v).trans (Nat.cast_le.mpr hdd')

/-- Every subgraph of a graph with maximum degree at most $d$ inherits maximum degree at most
$d$. -/
theorem HasMaxDegreeLE.subgraph {Γ : SimpleGraph V} {d : ℕ} (h : Γ.HasMaxDegreeLE d)
    (H : Γ.Subgraph) : H.coe.HasMaxDegreeLE d := fun v ↦ by
  have hsub : Subtype.val '' H.coe.neighborSet v ⊆ Γ.neighborSet v.val := by
    rintro w ⟨u, hu, rfl⟩; exact H.adj_sub hu
  exact (Subtype.val_injective.encard_image _).symm.trans_le
    ((Set.encard_le_encard hsub).trans (h v.val))

/-- In a graph with maximum degree at most $d$, every neighbor set is finite. -/
theorem HasMaxDegreeLE.finite_neighborSet {Γ : SimpleGraph V} {d : ℕ} (h : Γ.HasMaxDegreeLE d)
    (v : V) : (Γ.neighborSet v).Finite := Set.finite_of_encard_le_coe (h v)

/-- Handshaking degree-sum bound: in a finite graph with maximum degree at most $d$, twice the
number of edges is at most $d |V|$. -/
theorem HasMaxDegreeLE.two_mul_card_edgeFinset_le {Γ : SimpleGraph V} [Fintype V]
    [DecidableRel Γ.Adj] {d : ℕ} (h : Γ.HasMaxDegreeLE d) :
    2 * Γ.edgeFinset.card ≤ d * Fintype.card V := by
  have hdeg := (hasMaxDegreeLE_iff_degree_le Γ d).mp h
  calc 2 * Γ.edgeFinset.card = ∑ v : V, Γ.degree v := Γ.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _v : V, d := Finset.sum_le_sum fun v _ ↦ hdeg v
    _ = d * Fintype.card V := by simp [mul_comm]

private lemma edist_ball_succ_subset (Γ : SimpleGraph V) (v : V) (m : ℕ) :
    {w : V | Γ.edist v w ≤ m + 1} ⊆
      {w : V | Γ.edist v w ≤ m} ∪ ⋃ u ∈ {w : V | Γ.edist v w ≤ m}, Γ.neighborSet u := by
  intro w hw; obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hw)
  cases p with
  | nil => exact Or.inl (by simp)
  | @cons _ u _ hvu q =>
    let p' := Walk.cons hvu q
    have hlen : p'.dropLast.length ≤ m := by
      have hp' : p'.length ≤ m + 1 := Nat.cast_le.mp <|
        hp.symm ▸ (by simpa [Nat.cast_add] using hw : Γ.edist v w ≤ ((m + 1 : ℕ) : ℕ∞))
      have hdl := Walk.length_dropLast p'; omega
    exact Or.inr (Set.mem_biUnion (p'.dropLast.edist_le.trans (Nat.cast_le.mpr hlen))
      (p'.adj_penultimate (by simp [p'])))

/-- In a graph with maximum degree at most $\Delta$, the closed ball of graph radius $m$ around
any vertex $v$ has extended cardinality at most $(\Delta + 1)^m$. -/
theorem HasMaxDegreeLE.ball_encard_le {Γ : SimpleGraph V} {Δ : ℕ} (h : Γ.HasMaxDegreeLE Δ)
    (v : V) (m : ℕ) : {w : V | Γ.edist v w ≤ m}.encard ≤ ((Δ + 1) ^ m : ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hbi := encard_biUnion_le_mul ih fun u _ ↦ h u
    calc {w : V | Γ.edist v w ≤ ((m + 1 : ℕ) : ℕ∞)}.encard
        ≤ ({w : V | Γ.edist v w ≤ m} ∪ ⋃ u ∈ {w : V | Γ.edist v w ≤ m}, Γ.neighborSet u).encard :=
          Set.encard_le_encard (by simpa [Nat.cast_add] using edist_ball_succ_subset Γ v m)
      _ ≤ {w : V | Γ.edist v w ≤ m}.encard +
            (⋃ u ∈ {w : V | Γ.edist v w ≤ m}, Γ.neighborSet u).encard := Set.encard_union_le _ _
      _ ≤ ((Δ + 1) ^ m : ℕ) + (((Δ + 1) ^ m * Δ : ℕ) : ℕ∞) := add_le_add ih hbi
      _ = (((Δ + 1) ^ (m + 1) : ℕ) : ℕ∞) := by
          exact_mod_cast
            (by rw [pow_succ]; ring : (Δ + 1) ^ m + (Δ + 1) ^ m * Δ = (Δ + 1) ^ (m + 1))

end BoundedDegree


/-! ### Wirings, Coarse $k$-Wirings, Volume, Diameter, and Wiring Profiles -/

section Wirings

variable {V W : Type*} {Γ : SimpleGraph V} {Y : SimpleGraph W}

/-- A wiring from a simple graph $\Gamma$ to a simple graph $Y$ consists of a vertex map
$V(\Gamma) \to V(Y)$ together with a walk in $Y$ connecting the images of the canonical endpoints
of every edge of $\Gamma$. -/
@[ext] structure Wiring (Γ : SimpleGraph V) (Y : SimpleGraph W) where
  /-- Map on vertices $V(\Gamma) \to V(Y)$. -/ vertexMap : V → W
  /-- Walk in $Y$ realizing each edge of $\Gamma$. -/
  edgeWalk : ∀ e : Γ.edgeSet, Y.Walk (vertexMap (edgeFst _ e)) (vertexMap (edgeSnd _ e))

namespace Wiring

/-- The set of vertices in $Y$ visited by a wiring $f : \Gamma \to Y$. -/
def imageVerts (f : Wiring Γ Y) : Set W :=
  Set.range f.vertexMap ∪ ⋃ e : Γ.edgeSet, {w | w ∈ (f.edgeWalk e).support}

/-- Membership characterization for `Wiring.imageVerts`. -/
@[simp, grind =] lemma mem_imageVerts_iff {f : Wiring Γ Y} {w : W} :
    w ∈ f.imageVerts ↔
      (∃ v : V, f.vertexMap v = w) ∨ ∃ e : Γ.edgeSet, w ∈ (f.edgeWalk e).support := by
  simp [imageVerts]

/-- Every vertex image `f.vertexMap v` lies in `f.imageVerts`. -/
lemma vertexMap_mem_imageVerts (f : Wiring Γ Y) (v : V) : f.vertexMap v ∈ f.imageVerts :=
  Or.inl ⟨v, rfl⟩

/-- The set of edges of $Y$ traversed by at least one edge walk of a wiring $f$. -/
def imageEdges (f : Wiring Γ Y) : Set (Sym2 W) :=
  ⋃ e : Γ.edgeSet, {e' | e' ∈ (f.edgeWalk e).edges}

/-- Membership characterization for `Wiring.imageEdges`. -/
@[simp, grind =] lemma mem_imageEdges_iff {f : Wiring Γ Y} {e' : Sym2 W} :
    e' ∈ f.imageEdges ↔ ∃ e : Γ.edgeSet, e' ∈ (f.edgeWalk e).edges := by simp [imageEdges]

/-- The image subgraph of a wiring $f : \Gamma \to Y$. -/
def imageSubgraph (f : Wiring Γ Y) : Y.Subgraph where
  verts := f.imageVerts
  Adj u v := s(u, v) ∈ f.imageEdges
  adj_sub {u v} h := by
    obtain ⟨e, he⟩ := mem_imageEdges_iff.mp h; exact (f.edgeWalk e).adj_of_mem_edges he
  edge_vert {u v} h := by
    obtain ⟨e, he⟩ := mem_imageEdges_iff.mp h
    exact Or.inr (Set.mem_iUnion.mpr ⟨e, (f.edgeWalk e).fst_mem_support_of_mem_edges he⟩)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩

/-- Vertices of `f.imageSubgraph` coincide with `f.imageVerts`. -/
@[simp] lemma imageSubgraph_verts (f : Wiring Γ Y) : f.imageSubgraph.verts = f.imageVerts := rfl

/-- Adjacency in `f.imageSubgraph` is membership of `s(u, v)` in `f.imageEdges`. -/
@[simp] lemma imageSubgraph_adj (f : Wiring Γ Y) (u v : W) :
    f.imageSubgraph.Adj u v ↔ s(u, v) ∈ f.imageEdges := Iff.rfl

/-- Extended volume of a wiring $f$: `f.imageVerts.encard`. -/
noncomputable def evolume (f : Wiring Γ Y) : ENat := f.imageVerts.encard

/-- Natural-number volume of a wiring $f$: `f.imageVerts.ncard`. -/
noncomputable def volume (f : Wiring Γ Y) : ℕ := f.imageVerts.ncard

/-- Definitional unfolding of `Wiring.volume`. -/
lemma volume_def (f : Wiring Γ Y) : f.volume = f.imageVerts.ncard := rfl

/-- When $V(\Gamma)$ is finite, `f.imageVerts` is finite. -/
theorem imageVerts_finite [Finite V] (f : Wiring Γ Y) : f.imageVerts.Finite :=
  (Set.finite_range f.vertexMap).union
    (Set.finite_iUnion fun e ↦ (f.edgeWalk e).support.finite_toSet)

/-- When $V(\Gamma)$ is finite, `f.evolume` equals `(f.volume : ℕ∞)`. -/
theorem evolume_eq_volume [Finite V] (f : Wiring Γ Y) : f.evolume = f.volume :=
  f.imageVerts_finite.cast_ncard_eq.symm

/-- Diameter of a wiring $f : \Gamma \to Y$ measured in the shortest-path metric of $Y$. -/
noncomputable def diam (f : Wiring Γ Y) : ℝ :=
  ENNReal.toReal (⨆ x ∈ f.imageVerts, ⨆ y ∈ f.imageVerts, (Y.edist x y : ℝ≥0∞))

/-- The diameter of any wiring is nonnegative. -/
theorem diam_nonneg (f : Wiring Γ Y) : 0 ≤ f.diam := ENNReal.toReal_nonneg

/-- Upper bound on `f.diam` from a uniform bound on `(Y.dist x y : ℝ)` over `x, y ∈ f.imageVerts`
when $Y$ is connected. -/
theorem diam_le_of_forall_dist_le (hY : Y.Connected) {f : Wiring Γ Y} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x ∈ f.imageVerts, ∀ y ∈ f.imageVerts, (Y.dist x y : ℝ) ≤ D) : f.diam ≤ D := by
  have hsup :
      (⨆ x ∈ f.imageVerts, ⨆ y ∈ f.imageVerts, (Y.edist x y : ℝ≥0∞)) ≤ ENNReal.ofReal D := by
    refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
    have hcoe : (Y.edist x y : ℝ≥0∞) = ((Y.dist x y : ℕ) : ℝ≥0∞) := by
      rw [← (hY x y).coe_dist_eq_edist, ENat.toENNReal_coe]
    rw [hcoe, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (h x hx y hy)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup).trans (ENNReal.toReal_ofReal hD).le

private lemma edist_iSup_ne_top_of_finite_connected [Finite V] (hY : Y.Connected)
    (f : Wiring Γ Y) : (⨆ x ∈ f.imageVerts, ⨆ y ∈ f.imageVerts, (Y.edist x y : ℝ≥0∞)) ≠ ⊤ := by
  classical
  have hfin := f.imageVerts_finite
  let S := hfin.toFinset; let M := S.sup fun x ↦ S.sup fun y ↦ Y.dist x y
  refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_)
  have hxy := le_trans (Finset.le_sup (f := fun z ↦ Y.dist x z) (hfin.mem_toFinset.mpr hy))
    (Finset.le_sup (f := fun z ↦ S.sup fun w ↦ Y.dist z w) (hfin.mem_toFinset.mpr hx))
  have hcoe : (Y.edist x y : ℝ≥0∞) = (Y.dist x y : ℝ≥0∞) :=
    by rw [← (hY x y).coe_dist_eq_edist, ENat.toENNReal_coe]
  exact hcoe ▸ Nat.cast_le.mpr hxy

private lemma real_dist_le_diam [Finite V] (hY : Y.Connected) (f : Wiring Γ Y) {x y : W}
    (hx : x ∈ f.imageVerts) (hy : y ∈ f.imageVerts) : (Y.dist x y : ℝ) ≤ f.diam := by
  have hsup : (Y.edist x y : ℝ≥0∞) ≤
      ⨆ a ∈ f.imageVerts, ⨆ b ∈ f.imageVerts, (Y.edist a b : ℝ≥0∞) :=
    le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
  have hcoe : (Y.edist x y : ℝ≥0∞) = (Y.dist x y : ℝ≥0∞) :=
    by rw [← (hY x y).coe_dist_eq_edist, ENat.toENNReal_coe]
  have htr := ENNReal.toReal_mono (edist_iSup_ne_top_of_finite_connected hY f) hsup
  rwa [hcoe, ENNReal.toReal_natCast] at htr

/-- A wiring $f : \Gamma \to Y$ is a **coarse $k$-wiring** if every vertex of $Y$ has at most $k$
preimages under `f.vertexMap` and every edge of $Y$ is traversed by at most $k$ edge walks
`f.edgeWalk e`. -/
def IsCoarse (k : ℕ) (f : Wiring Γ Y) : Prop :=
  (∀ w : W, (f.vertexMap ⁻¹' {w}).encard ≤ k) ∧
    (∀ e' : Sym2 W, {e : Γ.edgeSet | e' ∈ (f.edgeWalk e).edges}.encard ≤ k)

/-- Logical characterization of `Wiring.IsCoarse`. -/
@[simp, grind =] lemma isCoarse_iff (k : ℕ) (f : Wiring Γ Y) :
    f.IsCoarse k ↔ (∀ w : W, (f.vertexMap ⁻¹' {w}).encard ≤ k) ∧
      (∀ e' : Sym2 W, {e : Γ.edgeSet | e' ∈ (f.edgeWalk e).edges}.encard ≤ k) := Iff.rfl

/-- Monotonicity of `Wiring.IsCoarse` in the multiplicity parameter $k$. -/
theorem IsCoarse.mono {k l : ℕ} {f : Wiring Γ Y} (hf : f.IsCoarse k) (hkl : k ≤ l) :
    f.IsCoarse l :=
  ⟨fun w ↦ (hf.1 w).trans (Nat.cast_le.mpr hkl), fun e' ↦ (hf.2 e').trans (Nat.cast_le.mpr hkl)⟩

/-- Loop-erased version of a wiring $f$, replacing each edge walk with `(f.edgeWalk e).toPath.1`. -/
noncomputable def toPath (f : Wiring Γ Y) : Wiring Γ Y :=
  let _ : DecidableEq W := Classical.decEq W
  { vertexMap := f.vertexMap, edgeWalk := fun e ↦ (f.edgeWalk e).bypass }

/-- `f.toPath` agrees with `f` on vertices. -/
@[simp] lemma toPath_vertexMap (f : Wiring Γ Y) : f.toPath.vertexMap = f.vertexMap := rfl

/-- Every edge walk of `f.toPath` is a simple path. -/
theorem toPath_isPath (f : Wiring Γ Y) (e : Γ.edgeSet) : (f.toPath.edgeWalk e).IsPath :=
  let _ : DecidableEq W := Classical.decEq W; (f.edgeWalk e).bypass_isPath

/-- Loop erasure preserves the coarse $k$-wiring property. -/
theorem toPath_isCoarse {k : ℕ} {f : Wiring Γ Y} (hf : f.IsCoarse k) : f.toPath.IsCoarse k :=
  let _ : DecidableEq W := Classical.decEq W
  ⟨hf.1, fun e' ↦ (Set.encard_le_encard fun e he ↦
    (f.edgeWalk e).edges_bypass_subset_edges he).trans (hf.2 e')⟩

/-- Loop erasure does not enlarge the image vertex set. -/
theorem toPath_imageVerts_subset (f : Wiring Γ Y) : f.toPath.imageVerts ⊆ f.imageVerts := by
  let _ : DecidableEq W := Classical.decEq W
  intro w hw; rcases mem_imageVerts_iff.mp hw with ⟨v, hv⟩ | ⟨e, he⟩
  · exact mem_imageVerts_iff.mpr (Or.inl ⟨v, hv⟩)
  · exact mem_imageVerts_iff.mpr (Or.inr ⟨e, (f.edgeWalk e).support_bypass_subset_support he⟩)

/-- Loop erasure does not increase extended volume. -/
theorem toPath_evolume_le (f : Wiring Γ Y) : f.toPath.evolume ≤ f.evolume :=
  Set.encard_le_encard f.toPath_imageVerts_subset

/-- For finite domain graphs, loop erasure does not increase volume. -/
theorem toPath_volume_le [Finite V] (f : Wiring Γ Y) : f.toPath.volume ≤ f.volume :=
  Set.ncard_le_ncard f.toPath_imageVerts_subset f.imageVerts_finite

/-- For finite domain graphs and connected target graphs, loop erasure does not increase
diameter. -/
theorem toPath_diam_le [Finite V] (hY : Y.Connected) (f : Wiring Γ Y) : f.toPath.diam ≤ f.diam :=
  ENNReal.toReal_mono (edist_iSup_ne_top_of_finite_connected hY f)
    (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦
      le_iSup₂_of_le x (f.toPath_imageVerts_subset hx)
        (le_iSup₂_of_le y (f.toPath_imageVerts_subset hy) le_rfl))

end Wiring

/-- The minimal extended volume of a coarse $k$-wiring from $\Gamma$ into $Y$, equal to $\top$ if
no coarse $k$-wiring exists. -/
noncomputable def minWiringVolume (k : ℕ) (Γ : SimpleGraph V) (Y : SimpleGraph W) : ℕ∞ :=
  ⨅ (f : Wiring Γ Y) (_ : f.IsCoarse k), f.evolume

/-- The $k$-wiring profile $\mathrm{wir}^k_{X \to Y}(n)$: supremum of `minWiringVolume k H.coe Y`
over finite subgraphs $H \le X$ with $|V(H)| \le n$. -/
noncomputable def wiringProfile (k : ℕ) (X : SimpleGraph V) (Y : SimpleGraph W) (n : ℕ) : ℕ∞ :=
  ⨆ (H : X.Subgraph) (_ : H.verts.Finite) (_ : H.verts.ncard ≤ n), minWiringVolume k H.coe Y

private lemma minWiringVolume_le_of_isCoarse {k : ℕ} {Γ : SimpleGraph V} {Y : SimpleGraph W}
    {f : Wiring Γ Y} (hf : f.IsCoarse k) : minWiringVolume k Γ Y ≤ f.evolume := iInf₂_le f hf

private lemma exists_wiring_of_minWiringVolume_ne_top {k : ℕ} {Γ : SimpleGraph V}
    {Y : SimpleGraph W} (h : minWiringVolume k Γ Y ≠ ⊤) :
    ∃ f : Wiring Γ Y, f.IsCoarse k ∧ f.evolume = minWiringVolume k Γ Y := by
  let S : Set ℕ∞ := {m | ∃ f : Wiring Γ Y, f.IsCoarse k ∧ f.evolume = m}
  have hS : minWiringVolume k Γ Y = sInf S :=
    le_antisymm (le_sInf fun _ ⟨_, hf, heq⟩ ↦ heq ▸ minWiringVolume_le_of_isCoarse hf)
      (le_iInf₂ fun f hf ↦ sInf_le ⟨f, hf, rfl⟩)
  have hne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, sInf_empty] at hS; exact h hS
  obtain ⟨f, hf, hfeq⟩ := csInf_mem hne; exact ⟨f, hf, hfeq.trans hS.symm⟩

/-- `minWiringVolume` is antitone in the multiplicity parameter $k$. -/
theorem minWiringVolume_mono_k {k l : ℕ} (hkl : k ≤ l) (Γ : SimpleGraph V) (Y : SimpleGraph W) :
    minWiringVolume l Γ Y ≤ minWiringVolume k Γ Y :=
  le_iInf₂ fun _ hf ↦ iInf₂_le_of_le _ (hf.mono hkl) le_rfl

/-- `wiringProfile` is antitone in the multiplicity parameter $k$. -/
theorem wiringProfile_mono_k {k l : ℕ} (hkl : k ≤ l) (X : SimpleGraph V) (Y : SimpleGraph W)
    (n : ℕ) : wiringProfile l X Y n ≤ wiringProfile k X Y n :=
  iSup_mono fun H ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦ minWiringVolume_mono_k hkl H.coe Y

/-- `wiringProfile` is monotone in the vertex-size bound $n$. -/
theorem wiringProfile_mono_n (k : ℕ) (X : SimpleGraph V) (Y : SimpleGraph W) {m n : ℕ}
    (hmn : m ≤ n) : wiringProfile k X Y m ≤ wiringProfile k X Y n :=
  iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_le fun hm ↦ le_iSup_of_le (hm.trans hmn) le_rfl

/-- Reorienting an edge walk of a wiring along an unordered adjacency $a \sim_H b$. -/
protected noncomputable def walkOfAdj {H : SimpleGraph V} {Z : SimpleGraph W} (g : Wiring H Z)
    {a b : V} (hab : H.Adj a b) : Z.Walk (g.vertexMap a) (g.vertexMap b) := by
  classical
  let eH : H.edgeSet := ⟨s(a, b), H.mem_edgeSet.mpr hab⟩
  exact if h : edgeFst _ eH = a ∧ edgeSnd _ eH = b then
    (g.edgeWalk eH).copy (congrArg g.vertexMap h.1) (congrArg g.vertexMap h.2)
  else
    have h' : edgeFst _ eH = b ∧ edgeSnd _ eH = a := by
      have hrel := Sym2.eq.mp (mk_edgeFst_edgeSnd _ eH)
      rw [Sym2.rel_iff] at hrel; exact hrel.resolve_left h
    (g.edgeWalk eH).reverse.copy (congrArg g.vertexMap h'.2) (congrArg g.vertexMap h'.1)

private lemma mem_support_walkOfAdj {H : SimpleGraph V} {Z : SimpleGraph W} (g : Wiring H Z)
    {a b : V} (hab : H.Adj a b) {z : W} (hz : z ∈ (SimpleGraph.walkOfAdj g hab).support) :
    z ∈ (g.edgeWalk ⟨s(a, b), H.mem_edgeSet.mpr hab⟩).support := by
  classical
  dsimp only [SimpleGraph.walkOfAdj] at hz; split_ifs at hz with h <;> simpa using hz

private lemma mem_edges_walkOfAdj {H : SimpleGraph V} {Z : SimpleGraph W} (g : Wiring H Z)
    {a b : V} (hab : H.Adj a b) {eZ : Sym2 W} (heZ : eZ ∈ (SimpleGraph.walkOfAdj g hab).edges) :
    eZ ∈ (g.edgeWalk ⟨s(a, b), H.mem_edgeSet.mpr hab⟩).edges := by
  classical
  dsimp only [SimpleGraph.walkOfAdj] at heZ; split_ifs at heZ with h <;> simpa using heZ

private noncomputable def mapIsoWiring {V₁ V₂ W₁ W₂ : Type*}
    {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂} {Y₁ : SimpleGraph W₁} {Y₂ : SimpleGraph W₂}
    (eΓ : Γ₂ ≃g Γ₁) (eY : Y₁ ≃g Y₂) (f : Wiring Γ₁ Y₁) : Wiring Γ₂ Y₂ where
  vertexMap v := eY (f.vertexMap (eΓ v))
  edgeWalk e :=
    (SimpleGraph.walkOfAdj f (eΓ.map_rel_iff.mpr (edgeFst_adj_edgeSnd _ e))).map eY.toHom

private lemma mapIsoWiring_isCoarse {V₁ V₂ W₁ W₂ : Type*}
    {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂} {Y₁ : SimpleGraph W₁} {Y₂ : SimpleGraph W₂}
    (eΓ : Γ₂ ≃g Γ₁) (eY : Y₁ ≃g Y₂) {k : ℕ} {f : Wiring Γ₁ Y₁} (hf : f.IsCoarse k) :
    (mapIsoWiring eΓ eY f).IsCoarse k := by
  refine ⟨fun w₂ ↦ ?_, fun e₂' ↦ ?_⟩
  · have hsub : eΓ '' ((mapIsoWiring eΓ eY f).vertexMap ⁻¹' {w₂}) ⊆
        f.vertexMap ⁻¹' {eY.symm w₂} := by
      rintro v₁ ⟨v₂, hv₂, rfl⟩; simpa [mapIsoWiring, eY.eq_symm_apply] using hv₂
    exact (eΓ.injective.encard_image _).symm.trans_le
      ((Set.encard_le_encard hsub).trans (hf.1 (eY.symm w₂)))
  · let mapE : Γ₂.edgeSet → Γ₁.edgeSet := fun e ↦
      ⟨s(eΓ (edgeFst _ e), eΓ (edgeSnd _ e)),
        Γ₁.mem_edgeSet.mpr (eΓ.map_rel_iff.mpr (edgeFst_adj_edgeSnd _ e))⟩
    have hinjE : Function.Injective mapE := fun a b hab ↦ Subtype.ext <| by
      have h1 : Sym2.map eΓ a.val = Sym2.map eΓ b.val := by
        rw [← mk_edgeFst_edgeSnd _ a, ← mk_edgeFst_edgeSnd _ b, Sym2.map_mk, Sym2.map_mk]
        exact congrArg Subtype.val hab
      exact (Sym2.map.injective eΓ.injective) h1
    have hsub : mapE '' {e : Γ₂.edgeSet | e₂' ∈ ((mapIsoWiring eΓ eY f).edgeWalk e).edges} ⊆
        {e₁ : Γ₁.edgeSet | Sym2.map eY.symm e₂' ∈ (f.edgeWalk e₁).edges} := by
      rintro e₁ ⟨e₂, he₂, rfl⟩
      simp only [Set.mem_ofPred_eq, mapIsoWiring, Walk.edges_map, List.mem_map] at he₂
      obtain ⟨e₁', he₁', heq⟩ := he₂
      have heq' : Sym2.map eY.symm e₂' = e₁' := by rw [← heq, Sym2.map_map]; simp
      exact heq' ▸ mem_edges_walkOfAdj f _ he₁'
    exact (hinjE.encard_image _).symm.trans_le
      ((Set.encard_le_encard hsub).trans (hf.2 (Sym2.map eY.symm e₂')))

private lemma mapIsoWiring_evolume_le {V₁ V₂ W₁ W₂ : Type*}
    {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂} {Y₁ : SimpleGraph W₁} {Y₂ : SimpleGraph W₂}
    (eΓ : Γ₂ ≃g Γ₁) (eY : Y₁ ≃g Y₂) (f : Wiring Γ₁ Y₁) :
    (mapIsoWiring eΓ eY f).evolume ≤ f.evolume := by
  have hsub : (mapIsoWiring eΓ eY f).imageVerts ⊆ eY '' f.imageVerts := fun w₂ hw₂ ↦ by
    rcases Wiring.mem_imageVerts_iff.mp hw₂ with ⟨v₂, hv₂⟩ | ⟨e₂, he₂⟩
    · exact ⟨f.vertexMap (eΓ v₂), f.vertexMap_mem_imageVerts _, hv₂⟩
    · simp only [mapIsoWiring, Walk.support_map, List.mem_map] at he₂
      obtain ⟨w₁, hw₁, rfl⟩ := he₂
      exact ⟨w₁, Wiring.mem_imageVerts_iff.mpr (Or.inr ⟨_, mem_support_walkOfAdj f _ hw₁⟩), rfl⟩
  exact (Set.encard_le_encard hsub).trans_eq (eY.injective.encard_image _)

/-- Graph isomorphisms on both domain and codomain preserve `minWiringVolume`. -/
theorem minWiringVolume_iso {V₁ V₂ W₁ W₂ : Type*}
    {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂} {Y₁ : SimpleGraph W₁} {Y₂ : SimpleGraph W₂}
    (k : ℕ) (eΓ : Γ₁ ≃g Γ₂) (eY : Y₁ ≃g Y₂) :
    minWiringVolume k Γ₁ Y₁ = minWiringVolume k Γ₂ Y₂ :=
  le_antisymm
    (le_iInf₂ fun f₂ hf₂ ↦ (minWiringVolume_le_of_isCoarse
      (mapIsoWiring_isCoarse eΓ eY.symm hf₂)).trans (mapIsoWiring_evolume_le eΓ eY.symm f₂))
    (le_iInf₂ fun f₁ hf₁ ↦ (minWiringVolume_le_of_isCoarse
      (mapIsoWiring_isCoarse eΓ.symm eY hf₁)).trans (mapIsoWiring_evolume_le eΓ.symm eY f₁))

end Wirings

/-! ### Composition of Wirings and Wiring-Profile Submultiplicativity -/

section Composition

variable {U V W : Type*} {Γ : SimpleGraph U} {Y : SimpleGraph V} {Z : SimpleGraph W}

/-- Lifting a walk in $Y$ whose edges lie in `f.imageEdges` to `f.imageSubgraph`. -/
protected lemma liftWalkToSubgraph (f : Wiring Γ Y) :
    ∀ {u v : V} (p : Y.Walk u v) (hu : u ∈ f.imageVerts) (hv : v ∈ f.imageVerts),
      (∀ e' ∈ p.edges, e' ∈ f.imageEdges) →
        ∃ q : f.imageSubgraph.coe.Walk ⟨u, hu⟩ ⟨v, hv⟩,
          ∀ eSub ∈ q.edges, Sym2.map Subtype.val eSub ∈ p.edges
  | _, _, .nil, _, _, _ => ⟨.nil, fun _ h ↦ by cases h⟩
  | u, v, .cons (v := w) _ q, hu, hv, hq =>
    have hadj : f.imageSubgraph.Adj u w := hq s(u, w) (by simp)
    have hw : w ∈ f.imageVerts := f.imageSubgraph.edge_vert hadj.symm
    let ⟨q', hq'⟩ := SimpleGraph.liftWalkToSubgraph f q hw hv fun e' he'q ↦ hq e' (by simp [he'q])
    ⟨.cons hadj.coe q', fun eSub heSub ↦ by
      simp only [Walk.edges_cons, List.mem_cons] at heSub
      rcases heSub with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (hq' eSub h)⟩

/-- Concatenating edge walks of a wiring $g : H \to Z$ along a walk in $H$. -/
protected noncomputable def mapWalk {H : SimpleGraph V} (g : Wiring H Z) :
    ∀ {a b : V} (_ : H.Walk a b), Z.Walk (g.vertexMap a) (g.vertexMap b)
  | _, _, .nil => .nil
  | _, _, .cons hadj q => (SimpleGraph.walkOfAdj g hadj).append (SimpleGraph.mapWalk g q)

private lemma mem_support_mapWalk {H : SimpleGraph V} (g : Wiring H Z) :
    ∀ {a b : V} (q : H.Walk a b) {z : W}, z ∈ (SimpleGraph.mapWalk g q).support → z ∈ g.imageVerts
  | a, _, .nil, z, hz => by
    simp only [SimpleGraph.mapWalk, Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ g.vertexMap_mem_imageVerts a
  | _, _, .cons hadj q, z, hz => by
    rw [SimpleGraph.mapWalk, Walk.support_append] at hz
    rcases List.mem_append.mp hz with hz1 | hz2
    · exact Wiring.mem_imageVerts_iff.mpr (Or.inr ⟨_, mem_support_walkOfAdj g hadj hz1⟩)
    · exact mem_support_mapWalk g q (List.mem_of_mem_tail hz2)

private lemma mem_edges_mapWalk {H : SimpleGraph V} (g : Wiring H Z) :
    ∀ {a b : V} (q : H.Walk a b) {eZ : Sym2 W}, eZ ∈ (SimpleGraph.mapWalk g q).edges →
      ∃ eH : H.edgeSet, eH.val ∈ q.edges ∧ eZ ∈ (g.edgeWalk eH).edges
  | _, _, .nil, _, heZ => by simp [SimpleGraph.mapWalk] at heZ
  | a, _, .cons (v := c) hadj q, eZ, heZ => by
    rw [SimpleGraph.mapWalk, Walk.edges_append, List.mem_append] at heZ
    rcases heZ with he1 | he2
    · exact ⟨⟨s(a, c), H.mem_edgeSet.mpr hadj⟩, by simp, mem_edges_walkOfAdj g hadj he1⟩
    · obtain ⟨eH, heHq, heZg⟩ := mem_edges_mapWalk g q he2; exact ⟨eH, by simp [heHq], heZg⟩

/-- Composition of a wiring $f : \Gamma \to Y$ with a wiring $g : \mathrm{im}(f) \to Z$. -/
noncomputable def Wiring.comp (f : Wiring Γ Y) (g : Wiring f.imageSubgraph.coe Z) :
    Wiring Γ Z where
  vertexMap u := g.vertexMap ⟨f.vertexMap u, f.vertexMap_mem_imageVerts u⟩
  edgeWalk e := SimpleGraph.mapWalk g
    (SimpleGraph.liftWalkToSubgraph f (f.edgeWalk e) (f.vertexMap_mem_imageVerts (edgeFst _ e))
      (f.vertexMap_mem_imageVerts (edgeSnd _ e))
      fun _ he' ↦ Wiring.mem_imageEdges_iff.mpr ⟨e, he'⟩).choose

/-- The image vertex set of a composed wiring `f.comp g` is contained in `g.imageVerts`. -/
theorem Wiring.comp_imageVerts_subset (f : Wiring Γ Y) (g : Wiring f.imageSubgraph.coe Z) :
    (f.comp g).imageVerts ⊆ g.imageVerts := fun z hz ↦ by
  rcases Wiring.mem_imageVerts_iff.mp hz with ⟨_, rfl⟩ | ⟨_, he⟩
  · exact g.vertexMap_mem_imageVerts _
  · exact mem_support_mapWalk g _ he

/-- Composing a coarse $k$-wiring with a coarse $l$-wiring yields a coarse $(kl)$-wiring. -/
theorem Wiring.comp_isCoarse {k l : ℕ} {f : Wiring Γ Y} {g : Wiring f.imageSubgraph.coe Z}
    (hf : f.IsCoarse k) (hg : g.IsCoarse l) : (f.comp g).IsCoarse (k * l) := by
  refine ⟨fun z ↦ ?_, fun eZ ↦ ?_⟩
  · have hsub : (f.comp g).vertexMap ⁻¹' {z} ⊆
        ⋃ v ∈ g.vertexMap ⁻¹' {z}, f.vertexMap ⁻¹' {v.val} :=
      fun _ hu ↦ Set.mem_biUnion hu rfl
    rw [mul_comm k l]
    exact (Set.encard_le_encard hsub).trans (encard_biUnion_le_mul (hg.1 z) fun v _ ↦ hf.1 v.val)
  · have hsub : {e : Γ.edgeSet | eZ ∈ ((f.comp g).edgeWalk e).edges} ⊆
        ⋃ eH ∈ {eH | eZ ∈ (g.edgeWalk eH).edges},
          {e : Γ.edgeSet | Sym2.map Subtype.val eH.val ∈ (f.edgeWalk e).edges} := fun e he ↦ by
      change eZ ∈ (SimpleGraph.mapWalk g _).edges at he
      obtain ⟨eH, heHq, heZg⟩ := mem_edges_mapWalk g _ he
      exact Set.mem_biUnion heZg
        ((SimpleGraph.liftWalkToSubgraph f (f.edgeWalk e) (f.vertexMap_mem_imageVerts (edgeFst _ e))
          (f.vertexMap_mem_imageVerts (edgeSnd _ e))
          fun _ he' ↦ Wiring.mem_imageEdges_iff.mpr ⟨e, he'⟩).choose_spec eH.val heHq)
    rw [mul_comm k l]
    exact (Set.encard_le_encard hsub).trans (encard_biUnion_le_mul (hg.2 eZ) fun _ _ ↦ hf.2 _)

/-- Submultiplicativity of wiring profiles under composition: if $\mathrm{wir}^k_{X \to Y}(n) <
\infty$, then $\mathrm{wir}^{kl}_{X \to Z}(n) \le \mathrm{wir}^l_{Y \to Z}(\mathrm{wir}^k_{X \to
Y}(n))$. -/
theorem wiringProfile_comp_le {k l : ℕ} (X : SimpleGraph U) (Y : SimpleGraph V)
    (Z : SimpleGraph W) (n : ℕ) (hfin : wiringProfile k X Y n ≠ ⊤) :
    wiringProfile (k * l) X Z n ≤ wiringProfile l Y Z (wiringProfile k X Y n).toNat := by
  refine iSup_le fun H ↦ iSup_le fun hHfin ↦ iSup_le fun hHcard ↦ ?_
  obtain ⟨f, hf, hfeq⟩ := exists_wiring_of_minWiringVolume_ne_top <|
    ne_top_of_le_ne_top hfin (le_iSup₂_of_le H hHfin (le_iSup_of_le hHcard le_rfl))
  have : Finite H.verts := hHfin.to_subtype; have hImFin := f.imageVerts_finite
  have hImCard : f.imageSubgraph.verts.ncard ≤ (wiringProfile k X Y n).toNat :=
    Nat.cast_le.mp <| by
      have hle : (f.volume : ℕ∞) ≤ wiringProfile k X Y n := by
        rw [← f.evolume_eq_volume, hfeq]; exact le_iSup₂_of_le H hHfin (le_iSup_of_le hHcard le_rfl)
      exact hle.trans_eq (ENat.natCast_toNat hfin).symm
  by_cases hZtop : minWiringVolume l f.imageSubgraph.coe Z = ⊤
  · have htop : minWiringVolume l f.imageSubgraph.coe Z ≤
        wiringProfile l Y Z (wiringProfile k X Y n).toNat :=
      le_iSup_of_le f.imageSubgraph (le_iSup_of_le hImFin (le_iSup_of_le hImCard le_rfl))
    rw [hZtop] at htop; rw [top_le_iff.mp htop]; exact le_top
  · obtain ⟨g, hg, hgeq⟩ := exists_wiring_of_minWiringVolume_ne_top hZtop
    calc minWiringVolume (k * l) H.coe Z ≤ (f.comp g).evolume :=
          minWiringVolume_le_of_isCoarse (Wiring.comp_isCoarse hf hg)
      _ ≤ g.evolume := Set.encard_le_encard (f.comp_imageVerts_subset g)
      _ = minWiringVolume l f.imageSubgraph.coe Z := hgeq
      _ ≤ wiringProfile l Y Z (wiringProfile k X Y n).toNat :=
          le_iSup_of_le f.imageSubgraph (le_iSup_of_le hImFin (le_iSup_of_le hImCard le_rfl))

end Composition

end SimpleGraph

/-! ### $\kappa$-Regular Maps and Wiring-Profile Transfer -/

section RegularMaps

namespace Metric

variable {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]

/-- A map $r : A \to B$ between pseudometric spaces is **$\kappa$-regular** ($\kappa > 0$) if
$\mathrm{dist}(r(x), r(x')) \le \kappa (1 + \mathrm{dist}(x, x'))$ for all $x, x' \in A$ and the
preimage of every closed unit ball in $B$ is covered by at most $\kappa$ closed unit balls in
$A$. -/
def IsRegularMap (κ : ℝ) (r : A → B) : Prop :=
  0 < κ ∧ (∀ x x', dist (r x) (r x') ≤ κ * (1 + dist x x')) ∧
    (∀ y, ∃ S : Finset A, (S.card : ℝ) ≤ κ ∧
      r ⁻¹' Metric.closedBall y 1 ⊆ ⋃ x ∈ S, Metric.closedBall x 1)

/-- Logical characterization of `Metric.IsRegularMap`. -/
@[simp, grind =] lemma isRegularMap_iff (κ : ℝ) (r : A → B) :
    IsRegularMap κ r ↔ 0 < κ ∧ (∀ x x', dist (r x) (r x') ≤ κ * (1 + dist x x')) ∧
      (∀ y, ∃ S : Finset A, (S.card : ℝ) ≤ κ ∧
        r ⁻¹' Metric.closedBall y 1 ⊆ ⋃ x ∈ S, Metric.closedBall x 1) := Iff.rfl

/-- Monotonicity of `Metric.IsRegularMap` in $\kappa$. -/
theorem IsRegularMap.mono {κ κ' : ℝ} {r : A → B} (hr : IsRegularMap κ r) (h : κ ≤ κ') :
    IsRegularMap κ' r := by
  refine ⟨hr.1.trans_le h, fun x x' ↦ (hr.2.1 x x').trans
    (mul_le_mul_of_nonneg_right h (by positivity)), fun y ↦ ?_⟩
  obtain ⟨S, hS, hcov⟩ := hr.2.2 y; exact ⟨S, hS.trans h, hcov⟩

end Metric

end RegularMaps

namespace SimpleGraph

section GraphRegularMaps

variable {V W : Type*}

/-- A vertex map $r : V(X) \to V(Y)$ between simple graphs is **$\kappa$-regular** ($\kappa > 0$)
if adjacent vertices in $X$ map to vertices at distance at most $\lfloor 2\kappa \rfloor$ in $Y$,
and the preimage of every unit ball in $Y$ is covered by at most $\kappa$ unit balls in $X$. -/
def IsRegularGraphMap (κ : ℝ) (X : SimpleGraph V) (Y : SimpleGraph W) (r : V → W) : Prop :=
  0 < κ ∧ (∀ x x', X.Adj x x' → Y.edist (r x) (r x') ≤ (⌊2 * κ⌋₊ : ℕ∞)) ∧
    (∀ y : W, ∃ S : Finset V, (S.card : ℝ) ≤ κ ∧
      ∀ x : V, Y.edist (r x) y ≤ 1 → ∃ u ∈ S, X.edist x u ≤ 1)

/-- Logical characterization of `SimpleGraph.IsRegularGraphMap`. -/
@[simp, grind =] lemma isRegularGraphMap_iff (κ : ℝ) (X : SimpleGraph V) (Y : SimpleGraph W)
    (r : V → W) : IsRegularGraphMap κ X Y r ↔
      0 < κ ∧ (∀ x x', X.Adj x x' → Y.edist (r x) (r x') ≤ (⌊2 * κ⌋₊ : ℕ∞)) ∧
        (∀ y : W, ∃ S : Finset V, (S.card : ℝ) ≤ κ ∧
          ∀ x : V, Y.edist (r x) y ≤ 1 → ∃ u ∈ S, X.edist x u ≤ 1) := Iff.rfl

/-- Every metric $\kappa$-regular map between connected graph metric spaces `X.WithGraphDist` and
`Y.WithGraphDist` induces a $\kappa$-regular graph map `X → Y`. -/
theorem _root_.Metric.IsRegularMap.isRegularGraphMap {κ : ℝ} {X : SimpleGraph V}
    {Y : SimpleGraph W} [hX : Fact X.Connected] [hY : Fact Y.Connected] {r : V → W}
    (hr : Metric.IsRegularMap κ
      (fun x : X.WithGraphDist ↦ WithGraphDist.ofVert (Γ := Y) (r x.toVert))) :
    IsRegularGraphMap κ X Y r := by
  classical
  refine ⟨hr.1, fun x x' hadj ↦ ?_, fun y ↦ ?_⟩
  · have hd := hr.2.1 (.ofVert x) (.ofVert x')
    rw [dist_withGraphDist, dist_withGraphDist, realDist_eq_one_iff_adj.mpr hadj,
      realDist_def] at hd
    rw [← (hY.out (r x) (r x')).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (Nat.le_floor (by linarith))
  · obtain ⟨S, hS, hcov⟩ := hr.2.2 (.ofVert y)
    refine ⟨S.image WithGraphDist.toVert, le_trans (Nat.cast_le.mpr Finset.card_image_le) hS,
      fun x hx ↦ ?_⟩
    have hmem : WithGraphDist.ofVert (Γ := X) x ∈
        (fun x : X.WithGraphDist ↦ WithGraphDist.ofVert (Γ := Y) (r x.toVert)) ⁻¹'
          Metric.closedBall (.ofVert y) 1 := by
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_withGraphDist, realDist_def]
      rw [← (hY.out (r x) y).coe_dist_eq_edist, ← Nat.cast_one, Nat.cast_le] at hx
      exact_mod_cast hx
    obtain ⟨u, huS, hxu⟩ := Set.mem_iUnion₂.mp (hcov hmem)
    refine ⟨u.toVert, Finset.mem_image_of_mem _ huS, ?_⟩
    simp only [Metric.mem_closedBall, dist_withGraphDist, realDist_def] at hxu
    rw [← (hX.out x u.toVert).coe_dist_eq_edist, ← Nat.cast_one, Nat.cast_le]
    exact_mod_cast hxu

/-- Any $(L, C)$-quasi-isometric embedding between connected graphs (with domain bounded degree
$\Delta$) is a $\kappa$-regular map between their graph metric spaces for an explicit
$\kappa(L, C, \Delta)$. -/
theorem _root_.Metric.IsQuasiIsometricEmbedding.isRegularMap_withGraphDist {L C : ℝ} {Δ : ℕ}
    {X : SimpleGraph V} {Y : SimpleGraph W} [hX : Fact X.Connected] [Fact Y.Connected]
    (hΔ : X.HasMaxDegreeLE Δ) {r : V → W}
    (hr : Metric.IsQuasiIsometricEmbedding L C
      (fun x : X.WithGraphDist ↦ WithGraphDist.ofVert (Γ := Y) (r x.toVert))) :
    Metric.IsRegularMap (max (max L C) ((Δ + 1 : ℝ) ^ ⌊L * (2 + C)⌋₊))
      (fun x : X.WithGraphDist ↦ WithGraphDist.ofVert (Γ := Y) (r x.toVert)) := by
  classical
  let R := ⌊L * (2 + C)⌋₊
  let κ := max (max L C) ((Δ + 1 : ℝ) ^ R)
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one (hr.one_le.trans (le_trans (le_max_left _ _)
    (le_max_left _ _)))
  refine ⟨hκ, fun x x' ↦ ?_, fun y ↦ ?_⟩
  · have hLC := (le_max_left L C).trans (le_max_left _ _ : max L C ≤ κ)
    have hCC := (le_max_right L C).trans (le_max_left _ _ : max L C ≤ κ)
    calc Dist.dist (WithGraphDist.ofVert (Γ := Y) (r x.toVert)) (.ofVert (r x'.toVert))
        ≤ L * Dist.dist x x' + C := hr.dist_le x x'
      _ ≤ κ * Dist.dist x x' + κ :=
          add_le_add (mul_le_mul_of_nonneg_right hLC _root_.dist_nonneg) hCC
      _ = κ * (1 + Dist.dist x x') := by ring
  · set pre := (fun x : X.WithGraphDist ↦ WithGraphDist.ofVert (Γ := Y) (r x.toVert)) ⁻¹'
      Metric.closedBall y 1
    by_cases hemp : pre = ∅
    · exact ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; exact hκ.le,
        fun x hx ↦ by simp [pre, hemp] at hx⟩
    · obtain ⟨x₀, hx₀⟩ := Set.ne_empty_iff_nonempty.mp hemp
      let B : Set V := {u : V | X.edist x₀.toVert u ≤ R}
      have hB_enc := hΔ.ball_encard_le x₀.toVert R
      have hB_fin := Set.finite_of_encard_le_coe hB_enc
      refine ⟨hB_fin.toFinset.image (WithGraphDist.ofVert (Γ := X)), ?_, fun x hx ↦ ?_⟩
      · have hS : ((hB_fin.toFinset.image (WithGraphDist.ofVert (Γ := X))).card : ℕ∞) ≤
            ((Δ + 1) ^ R : ℕ) :=
          (Nat.cast_le.mpr Finset.card_image_le).trans
            (by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hB_fin.cast_ncard_eq]
                exact hB_enc)
        exact (by exact_mod_cast Nat.cast_le.mp hS :
          ((hB_fin.toFinset.image (WithGraphDist.ofVert (Γ := X))).card : ℝ) ≤
            (Δ + 1 : ℝ) ^ R).trans (le_max_right _ _)
      · have htri : Dist.dist (WithGraphDist.ofVert (Γ := Y) (r x₀.toVert))
            (.ofVert (r x.toVert)) ≤ 2 := by
          have := _root_.dist_triangle (WithGraphDist.ofVert (Γ := Y) (r x₀.toVert)) y
            (.ofVert (r x.toVert))
          have h1 := Metric.mem_closedBall.mp hx₀
          have h2 : Dist.dist y (WithGraphDist.ofVert (Γ := Y) (r x.toVert)) ≤ 1 := by
            rw [_root_.dist_comm]; exact Metric.mem_closedBall.mp hx
          linarith
        have hstep : L⁻¹ * Dist.dist x₀ x ≤ 2 + C := by linarith [hr.le_dist x₀ x]
        have hmul : Dist.dist x₀ x ≤ L * (2 + C) := by
          have := mul_le_mul_of_nonneg_left hstep hr.pos.le
          rwa [mul_inv_cancel_left₀ hr.pos.ne'] at this
        rw [dist_withGraphDist, realDist_def] at hmul
        have hxB : x.toVert ∈ B := by
          change X.edist x₀.toVert x.toVert ≤ R
          rw [← (hX.out x₀.toVert x.toVert).coe_dist_eq_edist]
          exact Nat.cast_le.mpr (Nat.le_floor hmul)
        exact Set.mem_iUnion₂.mpr
          ⟨x, Finset.mem_image.mpr ⟨x.toVert, hB_fin.mem_toFinset.mpr hxB, rfl⟩,
            Metric.mem_closedBall_self zero_le_one⟩

/-- Any $(L, C)$-quasi-isometric embedding between connected graphs (with domain bounded degree
$\Delta$) is a $\kappa$-regular graph map for the same explicit $\kappa(L, C, \Delta)$. -/
theorem _root_.Metric.IsQuasiIsometricEmbedding.isRegularGraphMap {L C : ℝ} {Δ : ℕ}
    {X : SimpleGraph V} {Y : SimpleGraph W} [Fact X.Connected] [Fact Y.Connected]
    (hΔ : X.HasMaxDegreeLE Δ) {r : V → W}
    (hr : Metric.IsQuasiIsometricEmbedding L C
      (fun x : X.WithGraphDist ↦ WithGraphDist.ofVert (Γ := Y) (r x.toVert))) :
    IsRegularGraphMap (max (max L C) ((Δ + 1 : ℝ) ^ ⌊L * (2 + C)⌋₊)) X Y r :=
  (hr.isRegularMap_withGraphDist hΔ).isRegularGraphMap

private lemma encard_fiber_le_of_isRegularGraphMap {κ : ℝ} {Δ : ℕ}
    {X : SimpleGraph V} {Y : SimpleGraph W} (hX : X.HasMaxDegreeLE Δ)
    {r : V → W} (hr : IsRegularGraphMap κ X Y r) (y : W) :
    {v : V | Y.edist (r v) y ≤ 1}.encard ≤ (⌊κ⌋₊ * (Δ + 1) : ℕ) := by
  obtain ⟨S, hS, hcov⟩ := hr.2.2 y
  have hsub : {v : V | Y.edist (r v) y ≤ 1} ⊆ ⋃ u ∈ (S : Set V), {v : V | X.edist u v ≤ 1} :=
    fun v hv ↦ by
      obtain ⟨u, huS, hvu⟩ := hcov v hv
      exact Set.mem_biUnion huS (by change X.edist u v ≤ 1; rwa [edist_comm])
  refine (Set.encard_le_encard hsub).trans (encard_biUnion_le_mul ?_ fun u _ ↦ ?_)
  · simpa [Set.encard_coe_eq_coe_finsetCard] using Nat.le_floor hS
  · simpa using hX.ball_encard_le u 1

private noncomputable def buildRegularWiring {U : Type*} {Γ : SimpleGraph U}
    {X : SimpleGraph V} {Y : SimpleGraph W} {κ : ℝ} {r : V → W} (hr : IsRegularGraphMap κ X Y r)
    (ι : U → V) (hι : ∀ a b : U, Γ.Adj a b → X.Adj (ι a) (ι b)) : Wiring Γ Y where
  vertexMap u := r (ι u)
  edgeWalk e := Classical.choose (exists_walk_of_edist_ne_top (ne_top_of_le_ne_top
    (ENat.natCast_ne_top _) (hr.2.1 _ _ (hι _ _ (edgeFst_adj_edgeSnd _ e)))))

private lemma buildRegularWiring_walk_length_le {U : Type*} {Γ : SimpleGraph U}
    {X : SimpleGraph V} {Y : SimpleGraph W} {κ : ℝ} {r : V → W} (hr : IsRegularGraphMap κ X Y r)
    (ι : U → V) (hι : ∀ a b : U, Γ.Adj a b → X.Adj (ι a) (ι b)) (e : Γ.edgeSet) :
    ((buildRegularWiring hr ι hι).edgeWalk e).length ≤ ⌊2 * κ⌋₊ := by
  have hed := hr.2.1 _ _ (hι _ _ (edgeFst_adj_edgeSnd _ e))
  have hspec := Classical.choose_spec
    (exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed))
  exact Nat.cast_le.mp (hspec.symm ▸ hed)

private lemma buildRegularWiring_isCoarse {U : Type*} {Γ : SimpleGraph U}
    {X : SimpleGraph V} {Y : SimpleGraph W} {Δ : ℕ} {κ : ℝ}
    (hX : X.HasMaxDegreeLE Δ) (hY : Y.HasMaxDegreeLE Δ) (hΔ : 0 < Δ)
    {r : V → W} (hr : IsRegularGraphMap κ X Y r)
    (ι : U → V) (hι_inj : Function.Injective ι) (hι : ∀ a b : U, Γ.Adj a b → X.Adj (ι a) (ι b)) :
    (buildRegularWiring hr ι hι).IsCoarse (max 1 ((Δ + 1) ^ ⌊2 * κ⌋₊ * (⌊κ⌋₊ * (Δ + 1)) * Δ)) := by
  let L := ⌊2 * κ⌋₊; let k_v := ⌊κ⌋₊ * (Δ + 1)
  have hfib : ∀ y : W, (ι ⁻¹' (r ⁻¹' {y})).encard ≤ k_v := fun y ↦ by
    have hsub : ι '' (ι ⁻¹' (r ⁻¹' {y})) ⊆ {v : V | Y.edist (r v) y ≤ 1} := by
      rintro v ⟨u, hu, rfl⟩; have hy : r (ι u) = y := hu; simp [hy]
    exact (hι_inj.encard_image _).symm.trans_le
      ((Set.encard_le_encard hsub).trans (encard_fiber_le_of_isRegularGraphMap hX hr y))
  refine ⟨fun y ↦ (hfib y).trans (Nat.cast_le.mpr (((Nat.le_mul_of_pos_left k_v
      (Nat.one_le_pow _ _ (by omega))).trans (Nat.le_mul_of_pos_right _ hΔ)).trans
      (le_max_right _ _))), fun e' ↦ ?_⟩
  induction e' using Sym2.ind with
  | _ a b =>
    let E_at : U → Set Γ.edgeSet := fun u ↦ {e : Γ.edgeSet | edgeFst _ e = u}
    have hEat : ∀ u : U, (E_at u).encard ≤ Δ := fun u ↦ by
      have hinj : ∀ e₁ ∈ E_at u, ∀ e₂ ∈ E_at u, edgeSnd _ e₁ = edgeSnd _ e₂ → e₁ = e₂ :=
        fun e₁ he₁ e₂ he₂ hs ↦ Subtype.ext (by
          rw [← mk_edgeFst_edgeSnd _ e₁, ← mk_edgeFst_edgeSnd _ e₂, he₁, he₂, hs])
      have hsub : edgeSnd _ '' E_at u ⊆ Γ.neighborSet u := by
        rintro v ⟨e, he, rfl⟩; exact he ▸ edgeFst_adj_edgeSnd _ e
      have hΓu : (Γ.neighborSet u).encard ≤ Δ :=
        (hι_inj.encard_image _).symm.trans_le ((Set.encard_le_encard (by
          rintro _ ⟨w, hw, rfl⟩; exact hι u w hw)).trans (hX _))
      exact (Set.InjOn.encard_image hinj).symm.trans_le ((Set.encard_le_encard hsub).trans hΓu)
    have hsub : {e : Γ.edgeSet | s(a, b) ∈ ((buildRegularWiring hr ι hι).edgeWalk e).edges} ⊆
        ⋃ y ∈ {y : W | Y.edist a y ≤ L}, ⋃ u ∈ (ι ⁻¹' (r ⁻¹' {y})), E_at u := fun e he ↦ by
      obtain ⟨q₁, _, hq⟩ := Walk.mem_support_iff_exists_append.mp
        (((buildRegularWiring hr ι hι).edgeWalk e).fst_mem_support_of_mem_edges he)
      have hlen : q₁.length ≤ L := by
        have hl := congrArg Walk.length hq; rw [Walk.length_append] at hl
        have hle := buildRegularWiring_walk_length_le hr ι hι e; omega
      refine Set.mem_biUnion ?_ (Set.mem_biUnion rfl rfl)
      change Y.edist a (r (ι (edgeFst _ e))) ≤ L
      rw [edist_comm]; exact q₁.edist_le.trans (Nat.cast_le.mpr hlen)
    have hbd := (Set.encard_le_encard hsub).trans (encard_biUnion_le_mul (hY.ball_encard_le a L)
      fun y _ ↦ encard_biUnion_le_mul (hfib y) fun u _ ↦ hEat u)
    rw [← Nat.mul_assoc] at hbd
    exact hbd.trans (Nat.cast_le.mpr (le_max_right _ _))

private lemma walk_interior_ncard_le {W : Type*} {Y : SimpleGraph W} {κ : ℝ} (hκ : 1 ≤ κ)
    {u v : W} (p : Y.Walk u v) (hp : p.length ≤ ⌊2 * κ⌋₊) :
    ({w : W | w ∈ p.support ∧ w ≠ u ∧ w ≠ v}.ncard : ℝ) ≤ 2 * κ - 1 := by
  classical
  cases p with
  | nil => simp; linarith
  | cons hadj q =>
    have hdrop : {w : W | w ∈ (Walk.cons hadj q).support ∧ w ≠ u ∧ w ≠ v} ⊆
        (q.support.dropLast.toFinset : Set W) := by
      rintro w ⟨hs, hne1, hne2⟩; rw [Walk.support_cons, List.mem_cons] at hs
      have hdeq := (List.dropLast_append_getLast (Walk.support_ne_nil q)).symm
      rw [Walk.getLast_support q] at hdeq
      rw [hdeq, List.mem_append, List.mem_singleton] at hs
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr ((hs.resolve_left hne1).resolve_right hne2))
    have hnc : {w : W | w ∈ (Walk.cons hadj q).support ∧ w ≠ u ∧ w ≠ v}.ncard ≤
        q.support.dropLast.length :=
      (Set.ncard_le_ncard hdrop (Finset.finite_toSet _)).trans
        (by rw [Set.ncard_coe_finset]; exact List.toFinset_card_le _)
    have hqlen : q.support.dropLast.length = q.length := by
      rw [List.length_dropLast, q.length_support, Nat.add_sub_cancel]
    have h1 : {w : W | w ∈ (Walk.cons hadj q).support ∧ w ≠ u ∧ w ≠ v}.ncard + 1 ≤ ⌊2 * κ⌋₊ := by
      rw [Walk.length_cons] at hp; omega
    have h2 : ({w : W | w ∈ (Walk.cons hadj q).support ∧ w ≠ u ∧ w ≠ v}.ncard : ℝ) + 1 ≤
        ⌊2 * κ⌋₊ := by exact_mod_cast h1
    linarith [Nat.floor_le (by linarith : 0 ≤ 2 * κ)]

private lemma buildRegularWiring_volume_le {U : Type*} {Γ : SimpleGraph U} [Finite U]
    {X : SimpleGraph V} {Y : SimpleGraph W} {Δ : ℕ} {κ : ℝ}
    (hΓ : Γ.HasMaxDegreeLE Δ) (hΔ : 0 < Δ) {r : V → W} (hr : IsRegularGraphMap κ X Y r)
    (ι : U → V) (hι : ∀ a b : U, Γ.Adj a b → X.Adj (ι a) (ι b)) :
    ((buildRegularWiring hr ι hι).volume : ℝ) ≤ (κ + 1 / 2) * Δ * Nat.card U := by
  classical
  let f := buildRegularWiring hr ι hι; have hκpos := hr.1
  by_cases hU : IsEmpty U
  · have hv : f.imageVerts = ∅ := by
      ext w; simp only [Wiring.mem_imageVerts_iff, Set.mem_empty_iff_false, iff_false, not_or]
      exact ⟨fun ⟨u, _⟩ ↦ isEmptyElim u, fun ⟨e, _⟩ ↦ isEmptyElim (edgeFst _ e)⟩
    dsimp only [Wiring.volume]; rw [hv, Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · obtain ⟨u₀⟩ := not_isEmpty_iff.mp hU
    have hκ1 : 1 ≤ κ := by
      obtain ⟨S, hS, hcov⟩ := hr.2.2 (r (ι u₀)); obtain ⟨v, hvS, _⟩ := hcov (ι u₀) (by simp)
      exact (by exact_mod_cast Finset.card_pos.mpr ⟨v, hvS⟩ : (1 : ℝ) ≤ S.card).trans hS
    let interior : Γ.edgeSet → Set W := fun e ↦
      {w | w ∈ (f.edgeWalk e).support ∧
        w ≠ f.vertexMap (edgeFst _ e) ∧ w ≠ f.vertexMap (edgeSnd _ e)}
    have hint : ∀ e : Γ.edgeSet, ((interior e).ncard : ℝ) ≤ 2 * κ - 1 := fun e ↦
      walk_interior_ncard_le hκ1 (f.edgeWalk e) (buildRegularWiring_walk_length_le hr ι hι e)
    have hsub : f.imageVerts ⊆ Set.range f.vertexMap ∪ ⋃ e : Γ.edgeSet, interior e := fun w hw ↦ by
      rcases Wiring.mem_imageVerts_iff.mp hw with ⟨u, rfl⟩ | ⟨e, he⟩
      · exact Or.inl ⟨u, rfl⟩
      · by_cases h1 : w = f.vertexMap (edgeFst _ e); · exact Or.inl ⟨edgeFst _ e, h1.symm⟩
        · by_cases h2 : w = f.vertexMap (edgeSnd _ e); · exact Or.inl ⟨edgeSnd _ e, h2.symm⟩
          · exact Or.inr (Set.mem_iUnion.mpr ⟨e, he, h1, h2⟩)
    have : Fintype U := Fintype.ofFinite U; have : DecidableRel Γ.Adj := Classical.decRel _
    have hfi : ∀ e : Γ.edgeSet, (interior e).Finite := fun e ↦
      (f.edgeWalk e).support.finite_toSet.subset fun _ h ↦ h.1
    have hfinU : (⋃ e : Γ.edgeSet, interior e).Finite := Set.finite_iUnion hfi
    have hvol : f.volume ≤ Nat.card U + ∑ e : Γ.edgeSet, (interior e).ncard := by
      have h1 : f.volume ≤ (Set.range f.vertexMap).ncard + (⋃ e : Γ.edgeSet, interior e).ncard :=
        (Set.ncard_le_ncard hsub ((Set.finite_range _).union hfinU)).trans (Set.ncard_union_le _ _)
      have h3 : (⋃ e : Γ.edgeSet, interior e).ncard ≤ ∑ e : Γ.edgeSet, (interior e).ncard := by
        have hbi : (⋃ e : Γ.edgeSet, interior e) =
            ⋃ e ∈ ((Finset.univ : Finset Γ.edgeSet) : Set Γ.edgeSet), interior e := by simp
        rw [← ENat.natCast_le_natCast, hfinU.cast_ncard_eq, Nat.cast_sum]
        simp_rw [(hfi _).cast_ncard_eq]; rw [hbi]
        exact encard_biUnion_finset_le Finset.univ interior
      have hrg : (Set.range f.vertexMap).ncard ≤ Nat.card U := by
        rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans_eq (by simp)
      omega
    have hE : (Fintype.card Γ.edgeSet : ℝ) ≤ (Δ : ℝ) * Nat.card U / 2 := by
      have hc : Fintype.card Γ.edgeSet = Γ.edgeFinset.card := (Fintype.card_congr
        ⟨fun e : Γ.edgeSet ↦ (⟨e.val, Γ.mem_edgeFinset.mpr e.property⟩ : Γ.edgeFinset),
          fun e ↦ ⟨e.val, Γ.mem_edgeFinset.mp e.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
        (Fintype.card_coe Γ.edgeFinset)
      have h2m : (2 : ℝ) * Fintype.card Γ.edgeSet ≤ (Δ : ℝ) * Nat.card U := by
        rw [hc]; exact_mod_cast (by simpa [Nat.card_eq_fintype_card] using
          hΓ.two_mul_card_edgeFinset_le : 2 * Γ.edgeFinset.card ≤ Δ * Nat.card U)
      linarith
    have hcast : (f.volume : ℝ) ≤ (Nat.card U : ℝ) + ∑ e : Γ.edgeSet, ((interior e).ncard : ℝ) :=
      by exact_mod_cast hvol
    have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    calc (f.volume : ℝ) ≤ (Nat.card U : ℝ) + ∑ _e : Γ.edgeSet, (2 * κ - 1) :=
          hcast.trans (add_le_add_right (Finset.sum_le_sum fun e _ ↦ hint e) _)
      _ = (Nat.card U : ℝ) + (Fintype.card Γ.edgeSet : ℝ) * (2 * κ - 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Nat.card U : ℝ) + ((Δ : ℝ) * Nat.card U / 2) * (2 * κ - 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hE (by linarith))
      _ = (1 + κ * Δ - Δ / 2) * Nat.card U := by ring
      _ ≤ (κ + 1 / 2) * Δ * Nat.card U :=
          (mul_le_mul_of_nonneg_right (by linarith : 1 + κ * Δ - Δ / 2 ≤ (κ + 1 / 2) * Δ)
            (Nat.cast_nonneg _)).trans_eq (by ring)

/-- **Proposition (`prop:regular`)**: If $X$ and $Y$ have maximum degree at most $\Delta > 0$ and
$r : V(X) \to V(Y)$ is $\kappa$-regular, then there exists $k > 0$ (depending only on $\kappa$ and
$\Delta$) such that $\mathrm{wir}^k_{X \to Y}(n) \le (\kappa + \frac{1}{2})\Delta n$ for all
$n \in \mathbb{N}$. -/
theorem exists_wiringProfile_le_of_isRegularGraphMap {Δ : ℕ} {κ : ℝ}
    {X : SimpleGraph V} {Y : SimpleGraph W} (hX : X.HasMaxDegreeLE Δ) (hY : Y.HasMaxDegreeLE Δ)
    (hΔ : 0 < Δ) {r : V → W} (hr : IsRegularGraphMap κ X Y r) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ,
      wiringProfile k X Y n ≠ ⊤ ∧
        ((wiringProfile k X Y n).toNat : ℝ) ≤ (κ + 1 / 2) * Δ * n := by
  let k : ℕ := max 1 ((Δ + 1) ^ ⌊2 * κ⌋₊ * (⌊κ⌋₊ * (Δ + 1)) * Δ)
  refine ⟨k, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  have hκpos := hr.1
  have hprof_le : wiringProfile k X Y n ≤ ⌊(κ + 1 / 2) * Δ * n⌋₊ := by
    refine iSup_le fun H ↦ iSup_le fun hHfin ↦ iSup_le fun hHcard ↦ ?_
    have : Finite H.verts := hHfin.to_subtype
    let hι : ∀ a b : H.verts, H.coe.Adj a b → X.Adj a.val b.val := fun _ _ h ↦ H.adj_sub h
    let f := buildRegularWiring hr (Subtype.val : H.verts → V) hι
    have hf_c := buildRegularWiring_isCoarse hX hY hΔ hr Subtype.val Subtype.val_injective hι
    have hcard : (Nat.card H.verts : ℝ) ≤ n := by
      have hnc : Nat.card H.verts = H.verts.ncard := rfl; exact_mod_cast hnc ▸ hHcard
    have hf_vol : (f.volume : ℝ) ≤ (κ + 1 / 2) * Δ * n :=
      (buildRegularWiring_volume_le (hX.subgraph H) hΔ hr Subtype.val hι).trans
        (mul_le_mul_of_nonneg_left hcard (by positivity))
    calc minWiringVolume k H.coe Y ≤ f.evolume := minWiringVolume_le_of_isCoarse hf_c
      _ = f.volume := f.evolume_eq_volume
      _ ≤ ⌊(κ + 1 / 2) * Δ * n⌋₊ := Nat.cast_le.mpr (Nat.le_floor hf_vol)
  have hne : wiringProfile k X Y n ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hprof_le
  have htoNat : (wiringProfile k X Y n).toNat ≤ ⌊(κ + 1 / 2) * Δ * n⌋₊ := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hprof_le
  exact ⟨hne, (Nat.cast_le.mpr htoNat).trans (Nat.floor_le (by positivity))⟩

private lemma dist_map_le_of_isRegularGraphMap {κ : ℝ} {X : SimpleGraph V} {Y : SimpleGraph W}
    (hXconn : X.Connected) (hYconn : Y.Connected) {r : V → W} (hr : IsRegularGraphMap κ X Y r)
    (x₁ x₂ : V) : Y.dist (r x₁) (r x₂) ≤ ⌊2 * κ⌋₊ * X.dist x₁ x₂ := by
  obtain ⟨p, hp⟩ := hXconn.exists_walk_length_eq_dist x₁ x₂
  have aux : ∀ {a b : V} (q : X.Walk a b), Y.dist (r a) (r b) ≤ ⌊2 * κ⌋₊ * q.length := by
    intro a b q; induction q with
    | nil => simp
    | @cons a c b hac q' ih =>
      have h1 : Y.dist (r a) (r c) ≤ ⌊2 * κ⌋₊ := by
        have hed := hr.2.1 a c hac
        rw [← (hYconn (r a) (r c)).coe_dist_eq_edist] at hed; exact Nat.cast_le.mp hed
      calc Y.dist (r a) (r b) ≤ Y.dist (r a) (r c) + Y.dist (r c) (r b) := hYconn.dist_triangle
        _ ≤ ⌊2 * κ⌋₊ + ⌊2 * κ⌋₊ * q'.length := Nat.add_le_add h1 ih
        _ = ⌊2 * κ⌋₊ * (Walk.cons hac q').length := by rw [Walk.length_cons]; ring
  simpa [hp] using aux p

/-- Companion transfer theorem for `prop:regular`: under a $\kappa$-regular map $r : V(X) \to V(Y)$
between connected bounded-degree graphs, any coarse $k_0$-wiring $f : \Gamma \to X$ from a finite
graph $\Gamma$ yields a coarse $l$-wiring $g : \Gamma \to Y$ with controlled volume and
diameter. -/
theorem exists_wiring_of_isRegularGraphMap {U : Type*} {Δ k₀ : ℕ} {κ : ℝ}
    {X : SimpleGraph V} {Y : SimpleGraph W} (hX : X.HasMaxDegreeLE Δ) (hY : Y.HasMaxDegreeLE Δ)
    (hΔ : 0 < Δ) (hXconn : X.Connected) (hYconn : Y.Connected) {r : V → W}
    (hr : IsRegularGraphMap κ X Y r) :
    ∃ l : ℕ, 0 < l ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : SimpleGraph U) [Finite U] (f : Wiring Γ X), f.IsCoarse k₀ →
        ∃ g : Wiring Γ Y, g.IsCoarse l ∧ (g.volume : ℝ) ≤ (κ + 1 / 2) * Δ * f.volume ∧
          g.diam ≤ C * f.diam + C := by
  let k_reg := max 1 ((Δ + 1) ^ ⌊2 * κ⌋₊ * (⌊κ⌋₊ * (Δ + 1)) * Δ)
  let C : ℝ := max (2 * (⌊2 * κ⌋₊ : ℝ)) 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨max 1 k₀ * k_reg, Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)), C, hCpos, fun Γ _ f hf ↦ ?_⟩
  let H := f.imageSubgraph
  let hι : ∀ a b : H.verts, H.coe.Adj a b → X.Adj a.val b.val := fun _ _ e ↦ H.adj_sub e
  let h := buildRegularWiring hr (Subtype.val : H.verts → V) hι
  have hh_c := buildRegularWiring_isCoarse hX hY hΔ hr Subtype.val Subtype.val_injective hι
  have : Finite H.verts := f.imageVerts_finite.to_subtype
  have hh_vol : (h.volume : ℝ) ≤ (κ + 1 / 2) * Δ * f.volume := by
    have hc : Nat.card H.verts = f.volume := by rw [Wiring.volume_def, Set.ncard_def]; rfl
    exact hc ▸ buildRegularWiring_volume_le (hX.subgraph H) hΔ hr Subtype.val hι
  let g := f.comp h
  have hg_vol : (g.volume : ℝ) ≤ (κ + 1 / 2) * Δ * f.volume :=
    (Nat.cast_le.mpr (Set.ncard_le_ncard (f.comp_imageVerts_subset h) h.imageVerts_finite)).trans
      hh_vol
  have hnear : ∀ y ∈ g.imageVerts, ∃ x ∈ f.imageVerts, Y.dist y (r x) ≤ ⌊2 * κ⌋₊ := fun y hy ↦ by
    rcases Wiring.mem_imageVerts_iff.mp (f.comp_imageVerts_subset h hy) with ⟨u, rfl⟩ | ⟨e, he⟩
    · exact ⟨u.val, u.property, by dsimp only [h, buildRegularWiring]; simp⟩
    · obtain ⟨q₁, _, hq⟩ := Walk.mem_support_iff_exists_append.mp he
      have hq₁ : q₁.length ≤ ⌊2 * κ⌋₊ := by
        have hl := congrArg Walk.length hq; rw [Walk.length_append] at hl
        have hle : (h.edgeWalk e).length ≤ ⌊2 * κ⌋₊ :=
          buildRegularWiring_walk_length_le hr (Subtype.val : H.verts → V) hι e
        omega
      exact ⟨(edgeFst _ e).val, (edgeFst _ e).property, by
        rw [dist_comm]; exact (dist_le q₁).trans hq₁⟩
  refine ⟨g, Wiring.comp_isCoarse (hf.mono (le_max_right 1 k₀)) hh_c, hg_vol,
    Wiring.diam_le_of_forall_dist_le hYconn
      (add_nonneg (mul_nonneg hCpos.le f.diam_nonneg) hCpos.le) fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  obtain ⟨x₁, hx₁, hx₁d⟩ := hnear y₁ hy₁; obtain ⟨x₂, hx₂, hx₂d⟩ := hnear y₂ hy₂
  have hf_dist := f.real_dist_le_diam hXconn hx₁ hx₂
  have htri := le_trans (hYconn.dist_triangle (u := y₁) (v := r x₁) (w := y₂))
    (Nat.add_le_add_left (hYconn.dist_triangle (u := r x₁) (v := r x₂) (w := y₂)) _)
  have hnat : Y.dist y₁ y₂ ≤ ⌊2 * κ⌋₊ + (⌊2 * κ⌋₊ * X.dist x₁ x₂ + ⌊2 * κ⌋₊) :=
    htri.trans (Nat.add_le_add hx₁d (Nat.add_le_add
      (dist_map_le_of_isRegularGraphMap hXconn hYconn hr x₁ x₂) (by rwa [dist_comm])))
  have hreal : (Y.dist y₁ y₂ : ℝ) ≤ (⌊2 * κ⌋₊ : ℝ) * X.dist x₁ x₂ + 2 * ⌊2 * κ⌋₊ := by
    have : (Y.dist y₁ y₂ : ℝ) ≤ (⌊2 * κ⌋₊ : ℝ) + ((⌊2 * κ⌋₊ : ℝ) * X.dist x₁ x₂ + ⌊2 * κ⌋₊) :=
      by exact_mod_cast hnat
    linarith
  have hC1 : (⌊2 * κ⌋₊ : ℝ) ≤ C := (by linarith : (⌊2 * κ⌋₊ : ℝ) ≤ 2 * ⌊2 * κ⌋₊).trans
    (le_max_left _ _)
  have hC2 : 2 * (⌊2 * κ⌋₊ : ℝ) ≤ C := le_max_left _ _
  have hmul := mul_le_mul hC1 hf_dist (Nat.cast_nonneg _) hCpos.le
  linarith

/-- **Corollary (`cor:wirreg`)**: If $X, X', Y, Y'$ have maximum degree at most $\Delta > 0$,
$r_X : V(X') \to V(X)$ and $r_Y : V(Y) \to V(Y')$ are $\kappa$-regular maps, and
$\mathrm{wir}^k_{X \to Y}(m) < \infty$ for all $m \in \mathbb{N}$, then there exists $l > 0$ such
that for every $n \in \mathbb{N}$ both wiring profiles $\mathrm{wir}^l_{X \to Y'}(n)$ and
$\mathrm{wir}^l_{X' \to Y'}(n)$ are finite and satisfy the linear bounds in terms of
$\mathrm{wir}^k_{X \to Y}$. -/
theorem exists_wiringProfile_regular_comp {V₁ V₂ W₁ W₂ : Type*} {Δ k : ℕ} {κ : ℝ}
    {X : SimpleGraph V₁} {X' : SimpleGraph V₂} {Y : SimpleGraph W₁} {Y' : SimpleGraph W₂}
    (hX : X.HasMaxDegreeLE Δ) (hX' : X'.HasMaxDegreeLE Δ)
    (hY : Y.HasMaxDegreeLE Δ) (hY' : Y'.HasMaxDegreeLE Δ)
    (hΔ : 0 < Δ) {rX : V₂ → V₁} {rY : W₁ → W₂}
    (hrX : IsRegularGraphMap κ X' X rX) (hrY : IsRegularGraphMap κ Y Y' rY)
    (hfin : ∀ m : ℕ, wiringProfile k X Y m ≠ ⊤) :
    ∃ l : ℕ, 0 < l ∧ ∀ n : ℕ,
      wiringProfile l X Y' n ≠ ⊤ ∧
      ((wiringProfile l X Y' n).toNat : ℝ) ≤
        (κ + 1 / 2) * Δ * (wiringProfile k X Y n).toNat ∧
      wiringProfile l X' Y' n ≠ ⊤ ∧
      ((wiringProfile l X' Y' n).toNat : ℝ) ≤
        (κ + 1 / 2) * Δ * (wiringProfile k X Y ⌊(κ + 1 / 2) * Δ * n⌋₊).toNat := by
  obtain ⟨k₁, hk₁_pos, hk₁⟩ := exists_wiringProfile_le_of_isRegularGraphMap hX' hX hΔ hrX
  obtain ⟨k₂, hk₂_pos, hk₂⟩ := exists_wiringProfile_le_of_isRegularGraphMap hY hY' hΔ hrY
  let k₀ := max 1 k; let l₁ := k₀ * k₂; let l := k₁ * l₁
  have toNat_le : ∀ {a b : ℕ∞}, a ≤ b → b ≠ ⊤ → a.toNat ≤ b.toNat := fun h hb ↦
    ENat.natCast_le_natCast.mp
      (by rw [ENat.natCast_toNat (ne_top_of_le_ne_top hb h), ENat.natCast_toNat hb]; exact h)
  have h1_aux : ∀ m : ℕ, wiringProfile l₁ X Y' m ≠ ⊤ ∧
      ((wiringProfile l₁ X Y' m).toNat : ℝ) ≤
        (κ + 1 / 2) * Δ * (wiringProfile k X Y m).toNat := fun m ↦ by
    have hk₀ := ne_top_of_le_ne_top (hfin m) (wiringProfile_mono_k (le_max_right 1 k) X Y m)
    have hcomp := (wiringProfile_comp_le X Y Y' m hk₀).trans (wiringProfile_mono_n k₂ Y Y' <|
      toNat_le (wiringProfile_mono_k (le_max_right 1 k) X Y m) (hfin m))
    exact ⟨ne_top_of_le_ne_top (hk₂ _).1 hcomp,
      (Nat.cast_le.mpr (toNat_le hcomp (hk₂ _).1)).trans (hk₂ _).2⟩
  refine ⟨l, Nat.mul_pos hk₁_pos (Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    hk₂_pos), fun n ↦ ?_⟩
  have h1_mon := wiringProfile_mono_k (Nat.le_mul_of_pos_left l₁ hk₁_pos) X Y' n
  have h2_le := (wiringProfile_comp_le X' X Y' n (hk₁ n).1).trans
    (wiringProfile_mono_n l₁ X Y' (Nat.le_floor (hk₁ n).2))
  exact ⟨ne_top_of_le_ne_top (h1_aux n).1 h1_mon,
    (Nat.cast_le.mpr (toNat_le h1_mon (h1_aux n).1)).trans (h1_aux n).2,
    ne_top_of_le_ne_top (h1_aux _).1 h2_le,
    (Nat.cast_le.mpr (toNat_le h2_le (h1_aux _).1)).trans (h1_aux _).2⟩

end GraphRegularMaps

/-! ### Injective Wirings and $T$-Thickened Graphs -/

section Thickening

variable {U V W : Type*}

/-- The $T$-thickening $K_T(Y)$ of a simple graph $Y$, with vertex set $V(Y) \times \mathrm{Fin}\,T$
and edges between $(v, i)$ and $(w, j)$ whenever $v = w$ and $i \neq j$ or $v \sim_Y w$. -/
def thickeningGraph (T : ℕ) (Y : SimpleGraph W) : SimpleGraph (W × Fin T) where
  Adj p q := (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ Y.Adj p.1 q.1
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩) (fun h ↦ Or.inr h.symm)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, h2⟩ ↦ h2 rfl) (fun h ↦ Y.loopless.irrefl _ h)⟩

/-- Adjacency characterization in `SimpleGraph.thickeningGraph`. -/
@[simp, grind =] lemma thickeningGraph_adj (T : ℕ) (Y : SimpleGraph W) (p q : W × Fin T) :
    (thickeningGraph T Y).Adj p q ↔ (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ Y.Adj p.1 q.1 := Iff.rfl

/-- Connectedness of `thickeningGraph T Y` when `Y` is connected and `0 < T`. -/
theorem thickeningGraph_connected {T : ℕ} {Y : SimpleGraph W} (hY : Y.Connected) (hT : 0 < T) :
    (thickeningGraph T Y).Connected := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩; have : Nonempty W := hY.nonempty
  refine ⟨fun ⟨v, i⟩ ⟨w, j⟩ ↦ ?_⟩
  by_cases hvw : v = w
  · subst hvw; by_cases hij : i = j
    · subst hij; exact Reachable.refl _
    · exact Adj.reachable (Or.inl ⟨rfl, hij⟩)
  · obtain ⟨p⟩ := hY v w
    have aux : ∀ {a b : W} (_ : Y.Walk a b) (i j : Fin T),
        a ≠ b → (thickeningGraph T Y).Reachable (a, i) (b, j) := by
      intro a b q; induction q with
      | nil => exact fun _ _ h ↦ False.elim (h rfl)
      | @cons a c b hac _ ih =>
        intro i j _; by_cases hcb : c = b
        · subst hcb; exact Adj.reachable (Or.inr hac)
        · exact (Adj.reachable (Or.inr hac)).trans (ih ⟨0, hT⟩ j hcb)
    exact aux p i j hvw

/-- A wiring $f : \Gamma \to Y$ is **injective** if `f.vertexMap` is injective, every edge walk is
a simple path, no vertex image lies on a non-incident edge walk, distinct edge walks intersect only
at images of shared endpoints, and distinct edge walks share no edges. -/
structure Wiring.IsInjective {Γ : SimpleGraph V} {Y : SimpleGraph W} (f : Wiring Γ Y) : Prop where
  /-- Injectivity of the vertex map. -/ injective : Function.Injective f.vertexMap
  /-- Every edge walk is a simple path. -/ isPath : ∀ e : Γ.edgeSet, (f.edgeWalk e).IsPath
  /-- Non-incident vertices avoid edge walks. -/
  notMem_support : ∀ (e : Γ.edgeSet) (v : V), v ∉ e.val → f.vertexMap v ∉ (f.edgeWalk e).support
  /-- Distinct edge walks meet only at images of shared endpoints. -/
  support_inter : ∀ (e₁ e₂ : Γ.edgeSet), e₁ ≠ e₂ → ∀ w : W,
    w ∈ (f.edgeWalk e₁).support → w ∈ (f.edgeWalk e₂).support →
    ∃ v : V, v ∈ e₁.val ∧ v ∈ e₂.val ∧ f.vertexMap v = w
  /-- Distinct edge walks have disjoint edge sets. -/
  disjoint_edges : ∀ (e₁ e₂ : Γ.edgeSet), e₁ ≠ e₂ →
    List.Disjoint (f.edgeWalk e₁).edges (f.edgeWalk e₂).edges

/-- For decidable vertex equality on $Y$, `Wiring.IsInjective` implies `Finset.Disjoint` on edge
finsets of distinct edge walks. -/
theorem Wiring.IsInjective.disjoint_edges_toFinset [DecidableEq W] {Γ : SimpleGraph V}
    {Y : SimpleGraph W} {f : Wiring Γ Y} (hf : f.IsInjective) {e₁ e₂ : Γ.edgeSet}
    (hne : e₁ ≠ e₂) :
    Disjoint (f.edgeWalk e₁).edges.toFinset (f.edgeWalk e₂).edges.toFinset :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hf.disjoint_edges e₁ e₂ hne (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂)

private def buildWalkFromList {α : Type*} {G : SimpleGraph α} :
    ∀ (l : List α) (h : l ≠ []), (∀ j (hj : j + 1 < l.length), G.Adj l[j] l[j + 1]) →
      Σ' (p : G.Walk (l[0]'(List.length_pos_of_ne_nil h))
        (l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) Nat.zero_lt_one))),
        p.support = l
  | [], h, _ => False.elim (h rfl)
  | [_], _, _ => ⟨.nil, rfl⟩
  | _ :: y :: rest, _, hadj =>
    let ⟨p, hp⟩ := buildWalkFromList (y :: rest) (List.cons_ne_nil _ _) fun j hj ↦
      hadj (j + 1) (by simpa using Nat.succ_lt_succ hj)
    ⟨(Walk.cons (hadj 0 (by simp)) p).copy rfl (by simp), by simp [hp]⟩

private lemma thickeningGraph_lift_dist_le {T : ℕ} {Y : SimpleGraph W} (hY : Y.Connected)
    (hT : 0 < T) (x y : W) (i j : Fin T) :
    ((thickeningGraph T Y).dist (x, i) (y, j) : ℝ) ≤ (Y.dist x y : ℝ) + 1 := by
  by_cases hxy : x = y
  · subst hxy; by_cases hij : i = j
    · subst hij; simp
    · rw [dist_eq_one_iff_adj.mpr (Or.inl ⟨rfl, hij⟩)]; simp
  · obtain ⟨p, hp⟩ := hY.exists_walk_length_eq_dist x y
    have aux : ∀ {a b : W} (q : Y.Walk a b) (i' j' : Fin T), a ≠ b →
        (thickeningGraph T Y).dist (a, i') (b, j') ≤ q.length := by
      intro a b q; induction q with
      | nil => exact fun _ _ hab ↦ False.elim (hab rfl)
      | @cons a c b hac q' ih =>
        intro i' j' _; by_cases hcb : c = b
        · subst hcb; have hd : (thickeningGraph T Y).dist (a, i') (c, j') = 1 :=
            dist_eq_one_iff_adj.mpr (Or.inr hac); simp [hd]
        · have htri := (thickeningGraph_connected hY hT).dist_triangle
            (u := (a, i')) (v := (c, ⟨0, hT⟩)) (w := (b, j'))
          have hd1 : (thickeningGraph T Y).dist (a, i') (c, ⟨0, hT⟩) = 1 :=
            dist_eq_one_iff_adj.mpr (Or.inr hac)
          have ih' := ih ⟨0, hT⟩ j' hcb; rw [Walk.length_cons]; omega
    exact (Nat.cast_le.mpr (hp ▸ aux p i j hxy)).trans (by linarith)

private lemma interior_edge_set_encard_le {V W : Type*} {Γ : SimpleGraph V} {Y : SimpleGraph W}
    {k Δ : ℕ} (hY : Y.HasMaxDegreeLE Δ) {φ : Wiring Γ Y} (hφ : φ.IsCoarse k) (y : W) :
    {e : Γ.edgeSet | ∃ j : ℕ, 0 < j ∧ j < (φ.edgeWalk e).length ∧
      (φ.edgeWalk e).getVert j = y}.encard ≤ (k * Δ : ℕ) := by
  have hsub : {e : Γ.edgeSet | ∃ j : ℕ, 0 < j ∧ j < (φ.edgeWalk e).length ∧
      (φ.edgeWalk e).getVert j = y} ⊆
      ⋃ z ∈ Y.neighborSet y, {e : Γ.edgeSet | s(y, z) ∈ (φ.edgeWalk e).edges} := by
    rintro e ⟨j, _, hj, hyj⟩
    exact Set.mem_biUnion (hyj ▸ (φ.edgeWalk e).adj_getVert_succ hj)
      (hyj ▸ (φ.edgeWalk e).mk_mem_edges_iff_exists.mpr ⟨j, hj, rfl⟩)
  rw [mul_comm k Δ]
  exact (Set.encard_le_encard hsub).trans (encard_biUnion_le_mul (hY y) fun _ _ ↦ hφ.2 _)

private lemma injWiring_disjoint_edges {U W : Type*} {Γ : SimpleGraph U} {Y : SimpleGraph W}
    {ψ' : Wiring Γ Y}
    (hinter : ∀ (e₁ e₂ : Γ.edgeSet), e₁ ≠ e₂ → ∀ w : W,
      w ∈ (ψ'.edgeWalk e₁).support → w ∈ (ψ'.edgeWalk e₂).support →
      ∃ v : U, v ∈ e₁.val ∧ v ∈ e₂.val ∧ ψ'.vertexMap v = w)
    (e₁ e₂ : Γ.edgeSet) (hne : e₁ ≠ e₂) :
    List.Disjoint (ψ'.edgeWalk e₁).edges (ψ'.edgeWalk e₂).edges := by
  intro e' he₁ he₂; induction e' using Sym2.ind with
  | _ a b =>
    have hne_ab : a ≠ b := ((ψ'.edgeWalk e₁).adj_of_mem_edges he₁).ne
    obtain ⟨v₁, h1a, h2a, ha⟩ := hinter e₁ e₂ hne a
      ((ψ'.edgeWalk e₁).fst_mem_support_of_mem_edges he₁)
      ((ψ'.edgeWalk e₂).fst_mem_support_of_mem_edges he₂)
    obtain ⟨v₂, h1b, h2b, hb⟩ := hinter e₁ e₂ hne b
      ((ψ'.edgeWalk e₁).snd_mem_support_of_mem_edges he₁)
      ((ψ'.edgeWalk e₂).snd_mem_support_of_mem_edges he₂)
    have hnev : v₁ ≠ v₂ := fun hv ↦ hne_ab (ha.symm.trans (hv ▸ hb))
    exact hne (Subtype.ext (((Sym2.mem_and_mem_iff hnev).mp ⟨h1a, h1b⟩).trans
      ((Sym2.mem_and_mem_iff hnev).mp ⟨h2a, h2b⟩).symm))

private lemma exists_injWiring_zero {Γ : SimpleGraph U} {Y : SimpleGraph W}
    (ψ : Wiring Γ Y) (hψ : ψ.IsCoarse 0) :
    ∃ ψ' : Wiring Γ (thickeningGraph 0 Y), ψ'.IsInjective ∧ ψ'.volume ≤ 0 * ψ.volume ∧
      (Y.Connected → 0 < 0 → ψ'.diam ≤ ψ.diam + 2) := by
  have hU : IsEmpty U := ⟨fun u ↦ by
    have h0 := hψ.1 (ψ.vertexMap u); rw [Nat.cast_zero] at h0
    exact absurd ((Order.one_le_iff_ne_zero.mpr (Set.encard_ne_zero.mpr ⟨u, rfl⟩)).trans h0)
      (by decide)⟩
  let ψ' : Wiring Γ (thickeningGraph 0 Y) := ⟨isEmptyElim, fun e ↦ isEmptyElim (edgeFst _ e)⟩
  have hemp : ψ'.imageVerts = ∅ := by
    ext x; simp only [Wiring.mem_imageVerts_iff, Set.mem_empty_iff_false, iff_false, not_or]
    exact ⟨fun ⟨u, _⟩ ↦ isEmptyElim u, fun ⟨e, _⟩ ↦ isEmptyElim (edgeFst _ e)⟩
  exact ⟨ψ', ⟨isEmptyElim, fun e ↦ isEmptyElim (edgeFst _ e), fun e ↦ isEmptyElim (edgeFst _ e),
    fun e ↦ isEmptyElim (edgeFst _ e), fun e ↦ isEmptyElim (edgeFst _ e)⟩,
    by dsimp only [Wiring.volume]; rw [hemp, Set.ncard_empty]; simp,
    fun _ h0 ↦ absurd h0 (by omega)⟩

private noncomputable def injWiringWalk {U W : Type*} {Γ : SimpleGraph U} {Y : SimpleGraph W}
    (T : ℕ) (φ : Wiring Γ Y) (vMap : U → W × Fin T) (hv_inj : Function.Injective vMap)
    (hvFst : ∀ u, (vMap u).1 = φ.vertexMap u)
    (eVert : Γ.edgeSet → ℕ → W × Fin T) (he0 : ∀ e, eVert e 0 = vMap (edgeFst _ e))
    (heL : ∀ e, 0 < (φ.edgeWalk e).length → eVert e (φ.edgeWalk e).length = vMap (edgeSnd _ e))
    (heFst : ∀ e j, (eVert e j).1 = (φ.edgeWalk e).getVert j) (e : Γ.edgeSet) :
    Σ' (w : (thickeningGraph T Y).Walk (vMap (edgeFst _ e)) (vMap (edgeSnd _ e))),
      (φ.vertexMap (edgeFst _ e) = φ.vertexMap (edgeSnd _ e) →
        w.support = [vMap (edgeFst _ e), vMap (edgeSnd _ e)]) ∧
      (φ.vertexMap (edgeFst _ e) ≠ φ.vertexMap (edgeSnd _ e) →
        w.support = (List.range ((φ.edgeWalk e).length + 1)).map (eVert e)) := by
  by_cases heq : φ.vertexMap (edgeFst _ e) = φ.vertexMap (edgeSnd _ e)
  · have h1 : (vMap (edgeFst _ e)).1 = (vMap (edgeSnd _ e)).1 :=
      ((hvFst _).trans heq).trans (hvFst _).symm
    have hne : (vMap (edgeFst _ e)).2 ≠ (vMap (edgeSnd _ e)).2 := fun hl ↦
      edgeFst_ne_edgeSnd _ e (hv_inj (Prod.ext h1 hl))
    exact ⟨Walk.cons (Or.inl ⟨h1, hne⟩) Walk.nil, fun _ ↦ rfl, fun h ↦ False.elim (h heq)⟩
  · have hnil : ∀ {a b : W} (q : Y.Walk a b), q.length = 0 → a = b :=
      fun q ↦ match q with | .nil => fun _ ↦ rfl | .cons _ _ => fun h ↦ by simp at h
    have hlen_pos : 0 < (φ.edgeWalk e).length := by
      by_contra h0; exact heq (hnil (φ.edgeWalk e) (by omega))
    let l := (List.range ((φ.edgeWalk e).length + 1)).map (eVert e)
    have hl_ne : l ≠ [] := by simp [l]
    have hl_adj : ∀ j (hj : j + 1 < l.length), (thickeningGraph T Y).Adj l[j] l[j + 1] := by
      intro j hj; have hj' : j + 1 < (φ.edgeWalk e).length + 1 := by simpa [l] using hj
      simp only [l, List.getElem_map, List.getElem_range]
      exact Or.inr (by rw [heFst, heFst]; exact (φ.edgeWalk e).adj_getVert_succ (by omega))
    obtain ⟨w, hw⟩ := buildWalkFromList l hl_ne hl_adj
    have hw0 : l[0]'(List.length_pos_of_ne_nil hl_ne) = vMap (edgeFst _ e) := by simp [l, he0]
    have hwL : l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) Nat.zero_lt_one) =
        vMap (edgeSnd _ e) := by
      have hidx : l.length - 1 = (φ.edgeWalk e).length := by simp [l]
      simp only [l, List.getElem_map, List.getElem_range, hidx]; exact heL e hlen_pos
    exact ⟨w.copy hw0 hwL, fun h ↦ False.elim (heq h), fun _ ↦ by simpa using hw⟩

/-- **Lemma (`lem:injwiring`)**: For any finite graph $\Gamma$, any graph $Y$ of maximum degree
at most $\Delta$, and any coarse $k$-wiring $\psi : \Gamma \to Y$, setting $T = k(\Delta + 1)$
yields an injective wiring $\psi' : \Gamma \to K_T(Y)$ with $\mathrm{vol}(\psi') \le
T\,\mathrm{vol}(\psi)$ and (when $Y$ is connected and $T > 0$) $\mathrm{diam}(\psi') \le
\mathrm{diam}(\psi) + 2$. -/
theorem exists_injective_wiring_thickeningGraph {Γ : SimpleGraph U} [Finite U]
    {Y : SimpleGraph W} {k Δ : ℕ} (hY : Y.HasMaxDegreeLE Δ)
    (ψ : Wiring Γ Y) (hψ : ψ.IsCoarse k) :
    ∃ ψ' : Wiring Γ (thickeningGraph (k * (Δ + 1)) Y),
      ψ'.IsInjective ∧ ψ'.volume ≤ (k * (Δ + 1)) * ψ.volume ∧
        (Y.Connected → 0 < k * (Δ + 1) → ψ'.diam ≤ ψ.diam + 2) := by
  classical
  by_cases hk0 : k = 0
  · subst hk0; rw [Nat.zero_mul]; exact exists_injWiring_zero ψ hψ
  · let T := k * (Δ + 1)
    have : Fintype U := Fintype.ofFinite U; have : DecidableRel Γ.Adj := Classical.decRel _
    let φ := ψ.toPath; have hφ_c := ψ.toPath_isCoarse hψ
    let fibV : W → Finset U := fun y ↦ Finset.univ.filter fun u ↦ φ.vertexMap u = y
    have hfibV : ∀ y : W, (fibV y).card ≤ k := fun y ↦ ENat.natCast_le_natCast.mp <| by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      have hset : ((fibV y : Finset U) : Set U) = φ.vertexMap ⁻¹' {y} := by ext u; simp [fibV]
      exact hset ▸ hφ_c.1 y
    let eqvV : ∀ y : W, fibV y ≃ Fin (fibV y).card := fun y ↦ (fibV y).equivFin
    let vMap : U → W × Fin T := fun u ↦
      (φ.vertexMap u, ⟨(eqvV
          (φ.vertexMap u) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩).val,
        lt_of_lt_of_le (eqvV (φ.vertexMap u) _).isLt
          ((hfibV _).trans (Nat.le_mul_of_pos_right k (by omega)))⟩)
    have hvMap_inj : Function.Injective vMap := fun u₁ u₂ heq ↦ by
      have hy : φ.vertexMap u₁ = φ.vertexMap u₂ := congrArg Prod.fst heq
      have hval : (vMap u₁).2.val = (vMap u₂).2.val := congrArg (Fin.val ∘ Prod.snd) heq
      have haux : ∀ (y₁ y₂ : W) (_ : y₁ = y₂) (a : fibV y₁) (b : fibV y₂),
          (eqvV y₁ a).val = (eqvV y₂ b).val → a.val = b.val := by
        rintro y _ rfl a b h; exact congrArg Subtype.val ((eqvV y).injective (Fin.ext h))
      exact haux _ _ hy ⟨u₁, by simp [fibV]⟩ ⟨u₂, by simp [fibV]⟩ hval
    let fibE : W → Finset Γ.edgeSet := fun y ↦ Finset.univ.filter fun e ↦
      ∃ j : ℕ, 0 < j ∧ j < (φ.edgeWalk e).length ∧ (φ.edgeWalk e).getVert j = y
    have hfibE : ∀ y : W, (fibE y).card ≤ k * Δ := fun y ↦ ENat.natCast_le_natCast.mp <| by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      have hset : ((fibE y : Finset Γ.edgeSet) : Set Γ.edgeSet) =
          {e | ∃ j, 0 < j ∧ j < (φ.edgeWalk e).length ∧ (φ.edgeWalk e).getVert j = y} := by
        ext e; simp [fibE]
      exact hset ▸ interior_edge_set_encard_le hY hφ_c y
    let eqvE : ∀ y : W, fibE y ≃ Fin (fibE y).card := fun y ↦ (fibE y).equivFin
    let eVert : Γ.edgeSet → ℕ → W × Fin T := fun e j ↦
      if j = 0 then vMap (edgeFst _ e)
      else if j = (φ.edgeWalk e).length then vMap (edgeSnd _ e)
      else
        let y := (φ.edgeWalk e).getVert j
        if hy : e ∈ fibE y then ⟨y, ⟨k + (eqvE y ⟨e, hy⟩).val, by
          have := (eqvE y ⟨e, hy⟩).isLt; have := hfibE y
          change k + (eqvE y ⟨e, hy⟩).val < k * (Δ + 1); rw [Nat.mul_add, Nat.mul_one]; omega⟩⟩
        else (y, ⟨0, Nat.mul_pos (Nat.pos_of_ne_zero hk0) (by omega)⟩)
    have heFst : ∀ e j, (eVert e j).1 = (φ.edgeWalk e).getVert j := fun e j ↦ by
      dsimp only [eVert]
      split_ifs with h0 hL <;> first | (subst h0; simp [vMap]) | (subst hL; simp [vMap]) | rfl
    let mkWalk := injWiringWalk T φ vMap hvMap_inj (fun _ ↦ rfl) eVert (fun e ↦ by simp [eVert])
      (fun e hpos ↦ by
        dsimp only [eVert]; split_ifs with h0 hL
        · exact absurd h0 hpos.ne'
        · rfl
        all_goals exact absurd rfl hL)
      heFst
    let ψ' : Wiring Γ (thickeningGraph T Y) :=
      { vertexMap := vMap, edgeWalk := fun e ↦ (mkWalk e).1 }
    have hsupp : ∀ (e : Γ.edgeSet) (x : W × Fin T), x ∈ (ψ'.edgeWalk e).support →
        x = vMap (edgeFst _ e) ∨ x = vMap (edgeSnd _ e) ∨
        (k ≤ x.2.val ∧ ∃ hy : e ∈ fibE x.1, x.2.val = k + (eqvE x.1 ⟨e, hy⟩).val) := fun e x hx ↦ by
      by_cases heq : φ.vertexMap (edgeFst _ e) = φ.vertexMap (edgeSnd _ e)
      · rw [(mkWalk e).2.1 heq] at hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rw [List.mem_singleton.mp hx']; exact Or.inr (Or.inl rfl)
      · rw [(mkWalk e).2.2 heq] at hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx; rw [List.mem_range] at hj
        by_cases hj0 : j = 0; · subst hj0; left; simp [eVert]
        · by_cases hjL : j = (φ.edgeWalk e).length; · subst hjL; right; left; simp [eVert, hj0]
          · right; right
            have hm : e ∈ fibE ((φ.edgeWalk e).getVert j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ e, j, Nat.pos_of_ne_zero hj0, by omega, rfl⟩
            have hm' : e ∈ fibE (eVert e j).1 := by rw [heFst]; exact hm
            have haux : ∀ (y₁ y₂ : W) (_ : y₁ = y₂) (h1 : e ∈ fibE y₁) (h2 : e ∈ fibE y₂),
                (eqvE y₁ ⟨e, h1⟩).val = (eqvE y₂ ⟨e, h2⟩).val := by rintro y _ rfl _ _; rfl
            have hev2 : (eVert e j).2.val = k + (eqvE (eVert e j).1 ⟨e, hm'⟩).val := by
              have hval : (eVert e j).2.val =
                  k + (eqvE ((φ.edgeWalk e).getVert j) ⟨e, hm⟩).val := by
                simp only [eVert, hj0, ↓reduceIte, hjL, hm, ↓reduceDIte]
              exact hval.trans (congrArg (k + ·) (haux _ _ (heFst e j).symm hm hm'))
            exact ⟨(Nat.le_add_right _ _).trans_eq hev2.symm, hm', hev2⟩
    have hv_lt : ∀ u : U, (vMap u).2.val < k := fun u ↦
      (eqvV (φ.vertexMap u) ⟨u, by simp [fibV]⟩).isLt.trans_le (hfibV _)
    have hinter : ∀ (e₁ e₂ : Γ.edgeSet), e₁ ≠ e₂ → ∀ x : W × Fin T,
        x ∈ (ψ'.edgeWalk e₁).support → x ∈ (ψ'.edgeWalk e₂).support →
        ∃ v : U, v ∈ e₁.val ∧ v ∈ e₂.val ∧ ψ'.vertexMap v = x := by
      intro e₁ e₂ hne x hx₁ hx₂
      have hend : ∀ (u₁ u₂ : U), u₁ ∈ e₁.val → u₂ ∈ e₂.val → x = vMap u₁ → x = vMap u₂ →
          ∃ v : U, v ∈ e₁.val ∧ v ∈ e₂.val ∧ ψ'.vertexMap v = x :=
        fun u₁ u₂ hu₁ hu₂ h1 h2 ↦ ⟨u₁, hu₁, hvMap_inj (h1.symm.trans h2) ▸ hu₂, h1.symm⟩
      have hfst : ∀ e : Γ.edgeSet, edgeFst _ e ∈ e.val :=
        fun e ↦ (mk_edgeFst_edgeSnd _ e) ▸ Sym2.mem_mk_left _ _
      have hsnd : ∀ e : Γ.edgeSet, edgeSnd _ e ∈ e.val :=
        fun e ↦ (mk_edgeFst_edgeSnd _ e) ▸ Sym2.mem_mk_right _ _
      rcases hsupp e₁ x hx₁ with h1 | h1 | ⟨hk₁, _, hx1eq⟩ <;>
        rcases hsupp e₂ x hx₂ with h2 | h2 | ⟨hk₂, _, hx2eq⟩
      · exact hend _ _ (hfst e₁) (hfst e₂) h1 h2
      · exact hend _ _ (hfst e₁) (hsnd e₂) h1 h2
      · exact absurd (hk₂.trans_lt (h1 ▸ hv_lt (edgeFst _ e₁))) (lt_irrefl _)
      · exact hend _ _ (hsnd e₁) (hfst e₂) h1 h2
      · exact hend _ _ (hsnd e₁) (hsnd e₂) h1 h2
      · exact absurd (hk₂.trans_lt (h1 ▸ hv_lt (edgeSnd _ e₁))) (lt_irrefl _)
      · exact absurd (hk₁.trans_lt (h2 ▸ hv_lt (edgeFst _ e₂))) (lt_irrefl _)
      · exact absurd (hk₁.trans_lt (h2 ▸ hv_lt (edgeSnd _ e₂))) (lt_irrefl _)
      · exact absurd (congrArg Subtype.val ((eqvE x.1).injective
          (Fin.ext (Nat.add_left_cancel (hx1eq.symm.trans hx2eq))))) hne
    have hinj : ψ'.IsInjective := by
      refine ⟨hvMap_inj, fun e ↦ ?_, fun e v hve hvsupp ↦ ?_, hinter,
        injWiring_disjoint_edges hinter⟩
      · rw [Walk.isPath_def]
        by_cases heq : φ.vertexMap (edgeFst _ e) = φ.vertexMap (edgeSnd _ e)
        · rw [show (ψ'.edgeWalk e).support = [vMap (edgeFst _ e), vMap (edgeSnd _ e)] from
            (mkWalk e).2.1 heq, List.nodup_cons, List.mem_singleton]
          exact ⟨fun h ↦ edgeFst_ne_edgeSnd _ e (hvMap_inj h), List.nodup_singleton _⟩
        · rw [show (ψ'.edgeWalk e).support =
              (List.range ((φ.edgeWalk e).length + 1)).map (eVert e) from (mkWalk e).2.2 heq]
          have hmap : ((List.range ((φ.edgeWalk e).length + 1)).map (eVert e)).map Prod.fst =
              (φ.edgeWalk e).support := by
            rw [List.map_map]
            refine List.ext_getElem (by simp [Walk.length_support]) fun j hj _ ↦ ?_
            simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
            rw [heFst, (φ.edgeWalk e).getVert_eq_support_getElem (by simpa using hj)]
          exact List.Nodup.of_map Prod.fst (hmap ▸ (ψ.toPath_isPath e).support_nodup)
      · rcases hsupp e (vMap v) hvsupp with h1 | h2 | ⟨hkx, _⟩
        · exact hve (by rw [hvMap_inj h1, ← mk_edgeFst_edgeSnd _ e]; exact Sym2.mem_mk_left _ _)
        · exact hve (by rw [hvMap_inj h2, ← mk_edgeFst_edgeSnd _ e]; exact Sym2.mem_mk_right _ _)
        · exact absurd (hkx.trans_lt (hv_lt v)) (lt_irrefl _)
    have hsub : ψ'.imageVerts ⊆ φ.imageVerts ×ˢ (Set.univ : Set (Fin T)) := by
      rintro ⟨y, i⟩ hy; refine ⟨?_, Set.mem_univ i⟩
      rcases Wiring.mem_imageVerts_iff.mp hy with ⟨u, hu⟩ | ⟨e, he⟩
      · exact (congrArg Prod.fst hu).symm ▸ φ.vertexMap_mem_imageVerts u
      · rcases hsupp e (y, i) he with h1 | h2 | ⟨_, hyE, _⟩
        · exact (congrArg Prod.fst h1) ▸ φ.vertexMap_mem_imageVerts _
        · exact (congrArg Prod.fst h2) ▸ φ.vertexMap_mem_imageVerts _
        · obtain ⟨j, _, _, hyj⟩ := (Finset.mem_filter.mp hyE).2
          exact Wiring.mem_imageVerts_iff.mpr
            (Or.inr ⟨e, hyj ▸ (φ.edgeWalk e).getVert_mem_support j⟩)
    have hvol : ψ'.volume ≤ T * ψ.volume := by
      have hfp := φ.imageVerts_finite.prod (Set.finite_univ : (Set.univ : Set (Fin T)).Finite)
      calc ψ'.volume ≤ (φ.imageVerts ×ˢ (Set.univ : Set (Fin T))).ncard :=
            Set.ncard_le_ncard hsub hfp
        _ = T * φ.volume := by simp [Wiring.volume, Set.ncard_prod, mul_comm]
        _ ≤ T * ψ.volume := Nat.mul_le_mul_left T ψ.toPath_volume_le
    refine ⟨ψ', hinj, hvol, fun hYconn hTpos ↦ ?_⟩
    calc ψ'.diam ≤ φ.diam + 2 :=
          Wiring.diam_le_of_forall_dist_le (thickeningGraph_connected hYconn hTpos)
            (by linarith [φ.diam_nonneg]) fun p₁ hp₁ p₂ hp₂ ↦ by
              have hφ_dist := φ.real_dist_le_diam hYconn (hsub hp₁).1 (hsub hp₂).1
              linarith [thickeningGraph_lift_dist_le hYconn hTpos p₁.1 p₂.1 p₁.2 p₂.2]
      _ ≤ ψ.diam + 2 := add_le_add (ψ.toPath_diam_le hYconn) le_rfl

end Thickening

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses
variable {V W : Type*}

/-- The identity wiring of any simple graph $\Gamma$ into itself. -/
noncomputable def Wiring.id (Γ : SimpleGraph V) : Wiring Γ Γ where
  vertexMap v := v; edgeWalk e := Walk.cons (edgeFst_adj_edgeSnd _ e) .nil

/-- The image vertex set of `Wiring.id Γ` is all of `V`. -/
@[simp] theorem Wiring.id_imageVerts (Γ : SimpleGraph V) : (Wiring.id Γ).imageVerts = Set.univ := by
  ext v; simp [Wiring.id, Wiring.mem_imageVerts_iff]

/-- On a finite vertex type, the volume of `Wiring.id Γ` equals `Fintype.card V`. -/
theorem Wiring.id_volume (Γ : SimpleGraph V) [Fintype V] :
    (Wiring.id Γ).volume = Fintype.card V := by simp [Wiring.volume]

/-- The identity wiring `Wiring.id Γ` is a coarse $1$-wiring. -/
theorem Wiring.id_isCoarse_one (Γ : SimpleGraph V) : (Wiring.id Γ).IsCoarse 1 := by
  refine ⟨fun v ↦ by simp [Wiring.id], fun e' ↦ ?_⟩
  have hsub : {e : Γ.edgeSet | e' ∈ ((Wiring.id Γ).edgeWalk e).edges} ⊆ {e | e.val = e'} := by
    intro e he; simp only [Set.mem_ofPred_eq, Wiring.id, Walk.edges_cons, Walk.edges_nil,
      List.mem_singleton] at he; exact (mk_edgeFst_edgeSnd _ e).symm.trans he.symm
  exact (Set.encard_le_encard hsub).trans
    (Set.encard_le_one_iff.mpr fun e₁ e₂ h₁ h₂ ↦ Subtype.ext (h₁.trans h₂.symm))

/-- The identity wiring `Wiring.id Γ` is an injective wiring. -/
theorem Wiring.id_isInjective (Γ : SimpleGraph V) : (Wiring.id Γ).IsInjective := by
  refine ⟨Function.injective_id, fun e ↦ ?_, fun e v hve hv ↦ ?_, fun e₁ e₂ _ v hv₁ hv₂ ↦ ?_,
    fun e₁ e₂ hne e' he₁ he₂ ↦ ?_⟩
  · simp [Wiring.id, Walk.isPath_def, edgeFst_ne_edgeSnd _ e]
  · simp only [Wiring.id, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact hve (by rw [← mk_edgeFst_edgeSnd _ e]; first
      | exact Sym2.mem_mk_left _ _ | exact Sym2.mem_mk_right _ _)
  · simp only [Wiring.id, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv₁ hv₂
    refine ⟨v, ?_, ?_, rfl⟩ <;> [rcases hv₁ with rfl | rfl; rcases hv₂ with rfl | rfl] <;> first
      | (rw [← mk_edgeFst_edgeSnd _ e₁];
          first | exact Sym2.mem_mk_left _ _ | exact Sym2.mem_mk_right _ _)
      | (rw [← mk_edgeFst_edgeSnd _ e₂];
          first | exact Sym2.mem_mk_left _ _ | exact Sym2.mem_mk_right _ _)
  · simp only [Wiring.id, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he₁ he₂
    exact hne (Subtype.ext
      ((mk_edgeFst_edgeSnd _ e₁).symm.trans (he₁.symm.trans (he₂.trans (mk_edgeFst_edgeSnd _ e₂)))))

/-- Positive `[Nontrivial]` witness: $\mathrm{wir}^1_{K_3 \to K_3}(3) = 3$. -/
theorem wiringProfile_one_completeGraph_fin3 :
    wiringProfile 1 (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) 3 = 3 := by
  apply le_antisymm
  · refine iSup_le fun H ↦ iSup_le fun hHfin ↦ iSup_le fun hHcard ↦ ?_
    let f : Wiring H.coe (⊤ : SimpleGraph (Fin 3)) :=
      { vertexMap := Subtype.val
        edgeWalk e := Walk.cons (H.adj_sub (edgeFst_adj_edgeSnd _ e)) .nil }
    have hf_c : f.IsCoarse 1 := by
      refine ⟨fun _ ↦ Set.encard_le_one_iff.mpr fun _ _ ha hb ↦ Subtype.ext (ha.trans hb.symm),
        fun _ ↦ Set.encard_le_one_iff.mpr fun e₁ e₂ h₁ h₂ ↦ Subtype.ext ?_⟩
      simp only [Set.mem_ofPred_eq, f, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at h₁ h₂
      have h12 := h₁.symm.trans h₂
      rw [← Sym2.map_mk, ← Sym2.map_mk, mk_edgeFst_edgeSnd _, mk_edgeFst_edgeSnd _] at h12
      exact (Sym2.map.injective Subtype.val_injective) h12
    have hf_sub : f.imageVerts ⊆ H.verts := fun w hw ↦ by
      rcases Wiring.mem_imageVerts_iff.mp hw with ⟨u, rfl⟩ | ⟨e, he⟩
      · exact u.property
      · have hwe : w = (edgeFst _ e).val ∨ w = (edgeSnd _ e).val := by simpa [f] using he
        rcases hwe with rfl | rfl <;> exact Subtype.prop _
    exact (minWiringVolume_le_of_isCoarse hf_c).trans <| (Set.encard_le_encard hf_sub).trans <|
      hHfin.cast_ncard_eq.symm ▸ Nat.cast_le.mpr hHcard
  · have hcard3 : (⊤ : (⊤ : SimpleGraph (Fin 3)).Subgraph).verts.ncard = 3 := by
      simp [Subgraph.verts_top]
    refine le_iSup_of_le (⊤ : (⊤ : SimpleGraph (Fin 3)).Subgraph)
      (le_iSup_of_le Set.finite_univ (le_iSup_of_le hcard3.le (le_iInf₂ fun f hf ↦ ?_)))
    have hinj : Function.Injective f.vertexMap := fun u₁ u₂ heq ↦
      Set.encard_le_one_iff.mp (hf.1 (f.vertexMap u₁)) u₁ u₂ rfl heq.symm
    have hcard : (Set.range f.vertexMap).encard = 3 := by
      rw [← Set.image_univ, hinj.encard_image, ← Subtype.val_injective.encard_image]
      simp [Subgraph.verts_top]
    exact hcard.symm.trans_le (Set.encard_le_encard fun _ ⟨u, hu⟩ ↦
      Wiring.mem_imageVerts_iff.mpr (Or.inl ⟨u, hu⟩))

/-- Negative witness: no nonempty graph admits a coarse $0$-wiring (in particular for
`(⊥ : SimpleGraph (Fin 1))`). -/
theorem not_isCoarse_zero_of_nonempty {Γ : SimpleGraph V} [hV : Nonempty V]
    {Y : SimpleGraph W} (f : Wiring Γ Y) : ¬ f.IsCoarse 0 := fun hf ↦ by
  obtain ⟨v⟩ := hV; have h0 := hf.1 (f.vertexMap v); rw [Nat.cast_zero] at h0
  exact absurd ((Order.one_le_iff_ne_zero.mpr (Set.encard_ne_zero.mpr ⟨v, rfl⟩)).trans h0)
    (by decide)

end Witnesses
end SimpleGraph
end
