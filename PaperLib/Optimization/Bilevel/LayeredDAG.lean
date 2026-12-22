module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Combinatorics.Network.Acyclic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Layered Directed Acyclic Multigraphs, Unit Flows, and Longest-Path Potentials

Definitions and results for layered directed acyclic multigraphs (`LayeredDAG`), unit
source-to-sink flows, path convex-combination decompositions via `TauCeti.Combinatorics.Network`,
and forward/backward longest-path potentials ($\sigma^\downarrow_u$, $\sigma^\uparrow_u$, $\mu_a$).

## Main declarations

- `Optimization.Bilevel.Arc`, `Optimization.Bilevel.toAssignment`,
  `Optimization.Bilevel.ofAssignment`, `Optimization.Bilevel.walkIndicator`,
  `Optimization.Bilevel.walkLength`, `Optimization.Bilevel.dotProduct_walkIndicator_eq_walkLength`.
- `Optimization.Bilevel.LayeredDAG`, `Optimization.Bilevel.LayeredDAG.IsUnitFlow`,
  `Optimization.Bilevel.LayeredDAG.exists_convex_decomp_of_isUnitFlow`,
  `Optimization.Bilevel.LayeredDAG.isUnitFlow_iff_mem_convexHull_walkIndicator`,
  `Optimization.Bilevel.LayeredDAG.setOf_isUnitFlow_eq_convexHull_walkIndicator`.
- `Optimization.Bilevel.LayeredDAG.downPotential`, `Optimization.Bilevel.LayeredDAG.upPotential`,
  `Optimization.Bilevel.LayeredDAG.arcMaxPathLength`,
  `Optimization.Bilevel.LayeredDAG.arcMaxPathLength_eq_downPotential_add_upPotential_add`,
  `Optimization.Bilevel.LayeredDAG.dotProduct_le_downPotential_sink_of_isUnitFlow`,
  `Optimization.Bilevel.LayeredDAG.sSup_dotProduct_isUnitFlow_eq_downPotential_sink`,
  `Optimization.Bilevel.exists_diamond_layeredDAG_witness`.
-/

@[expose] public section

namespace Optimization.Bilevel

open scoped Matrix

/-! ### Arcs and Assignment Conversions -/

section Assignments
variable {V : Type*} {Hom : V → V → Type*} {K : Type*}

/-- An arc of a directed multigraph with arrow family `Hom`, bundled with its endpoints. -/
abbrev Arc {V : Type*} (Hom : V → V → Type*) := Σ u v : V, Hom u v

/-- Convert a function on bundled arcs `Arc Hom → K` into a `TauCeti.Assignment Hom K`. -/
def toAssignment (w : Arc Hom → K) : TauCeti.Assignment Hom K := fun _ _ e ↦ w ⟨_, _, e⟩

theorem toAssignment_def (w : Arc Hom → K) :
    toAssignment w = fun ⦃u v⦄ e ↦ w ⟨u, v, e⟩ := rfl

@[simp, grind =] theorem toAssignment_apply (w : Arc Hom → K) {u v : V} (e : Hom u v) :
    toAssignment w e = w ⟨u, v, e⟩ := rfl

/-- Convert a `TauCeti.Assignment Hom K` into a function on bundled arcs `Arc Hom → K`. -/
def ofAssignment (w : TauCeti.Assignment Hom K) : Arc Hom → K := fun a ↦ w a.2.2

theorem ofAssignment_def (w : TauCeti.Assignment Hom K) : ofAssignment w = fun a ↦ w a.2.2 := rfl

@[simp, grind =] theorem ofAssignment_apply (w : TauCeti.Assignment Hom K) (a : Arc Hom) :
    ofAssignment w a = w a.2.2 := rfl

@[simp, grind =] theorem ofAssignment_toAssignment (w : Arc Hom → K) :
    ofAssignment (toAssignment w) = w := rfl

@[simp, grind =] theorem toAssignment_ofAssignment (w : TauCeti.Assignment Hom K) :
    toAssignment (ofAssignment w) = w := rfl

@[simp] theorem toAssignment_zero [Zero K] : toAssignment (0 : Arc Hom → K) = 0 := rfl

@[simp] theorem toAssignment_add [Add K] (w₁ w₂ : Arc Hom → K) :
    toAssignment (w₁ + w₂) = toAssignment w₁ + toAssignment w₂ := rfl

@[simp] theorem toAssignment_smul {R : Type*} [SMul R K] (c : R) (w : Arc Hom → K) :
    toAssignment (c • w) = c • toAssignment w := rfl
end Assignments

/-! ### Walk Indicators and Lengths -/

section WalkObservables
variable {V : Type*} {Hom : V → V → Type*}

/-- The `0`–`1` indicator vector on `Arc Hom` of the arrows traversed by a directed walk `p`. -/
def walkIndicator [DecidableEq V] [∀ u v, DecidableEq (Hom u v)] {u v : V}
    (p : TauCeti.ArrowWalk Hom u v) : Arc Hom → ℝ := fun a ↦ if a ∈ p.arrows then 1 else 0

theorem walkIndicator_def [DecidableEq V] [∀ u v, DecidableEq (Hom u v)] {u v : V}
    (p : TauCeti.ArrowWalk Hom u v) :
    walkIndicator p = fun a ↦ if a ∈ p.arrows then 1 else 0 := rfl

@[simp, grind =] theorem walkIndicator_apply [DecidableEq V] [∀ u v, DecidableEq (Hom u v)]
    {u v : V} (p : TauCeti.ArrowWalk Hom u v) (a : Arc Hom) :
    walkIndicator p a = if a ∈ p.arrows then 1 else 0 := rfl

/-- Every entry of a walk indicator vector is nonnegative. -/
theorem walkIndicator_nonneg [DecidableEq V] [∀ u v, DecidableEq (Hom u v)] {u v : V}
    (p : TauCeti.ArrowWalk Hom u v) (a : Arc Hom) : 0 ≤ walkIndicator p a := by
  rw [walkIndicator_apply]; split_ifs <;> norm_num

/-- For a simple path `p`, `toAssignment (walkIndicator p)` equals `TauCeti.walkAssignment p 1`. -/
theorem toAssignment_walkIndicator_eq_walkAssignment [DecidableEq V]
    [∀ u v, DecidableEq (Hom u v)] {u v : V} {p : TauCeti.ArrowWalk Hom u v} (hp : p.IsPath) :
    toAssignment (walkIndicator p) = TauCeti.walkAssignment p (1 : ℝ) := by
  funext x y e
  by_cases he : (⟨x, y, e⟩ : Arc Hom) ∈ p.arrows
  · rw [TauCeti.walkAssignment_eq_of_mem hp.nodup_arrows 1 he]; simp [he]
  · rw [TauCeti.walkAssignment_eq_zero_of_notMem p 1 he]; simp [he]

/-- The additive length of a directed walk `p` with respect to arc lengths `ℓ : Arc Hom → ℝ`. -/
def walkLength (ℓ : Arc Hom → ℝ) {u v : V} (p : TauCeti.ArrowWalk Hom u v) : ℝ :=
  (p.arrows.map ℓ).sum

theorem walkLength_def (ℓ : Arc Hom → ℝ) {u v : V} (p : TauCeti.ArrowWalk Hom u v) :
    walkLength ℓ p = (p.arrows.map ℓ).sum := rfl

@[simp, grind =] theorem walkLength_nil (ℓ : Arc Hom → ℝ) (u : V) :
    walkLength ℓ (TauCeti.ArrowWalk.nil u : TauCeti.ArrowWalk Hom u u) = 0 := by
  simp [walkLength_def]

@[simp, grind =] theorem walkLength_cons (ℓ : Arc Hom → ℝ) {u v w : V}
    (p : TauCeti.ArrowWalk Hom u v) (e : Hom v w) :
    walkLength ℓ (p.cons e) = walkLength ℓ p + ℓ ⟨v, w, e⟩ := by simp [walkLength_def]

@[simp, grind =] theorem walkLength_append (ℓ : Arc Hom → ℝ) {u v w : V}
    (p : TauCeti.ArrowWalk Hom u v) (q : TauCeti.ArrowWalk Hom v w) :
    walkLength ℓ (p.comp q) = walkLength ℓ p + walkLength ℓ q := by simp [walkLength_def]

@[simp] theorem walkLength_zero {u v : V} (p : TauCeti.ArrowWalk Hom u v) :
    walkLength (0 : Arc Hom → ℝ) p = 0 := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- The dot product of `ℓ` with the indicator of an arrow-simple walk equals its `walkLength`. -/
theorem dotProduct_walkIndicator_eq_walkLength [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Hom u v)] [∀ u v, DecidableEq (Hom u v)]
    (ℓ : Arc Hom → ℝ) {u v : V} {p : TauCeti.ArrowWalk Hom u v} (hp : p.arrows.Nodup) :
    ℓ ⬝ᵥ walkIndicator p = walkLength ℓ p := by
  rw [dotProduct, walkLength_def, ← List.sum_toFinset ℓ hp]
  calc ∑ a : Arc Hom, ℓ a * walkIndicator p a
      = ∑ a : Arc Hom, if a ∈ p.arrows.toFinset then ℓ a else 0 :=
        Finset.sum_congr rfl fun a _ ↦ by
          by_cases ha : a ∈ p.arrows <;> simp [walkIndicator_apply, ha]
    _ = ∑ a ∈ p.arrows.toFinset, ℓ a := by rw [Finset.sum_ite_mem, Finset.univ_inter]
end WalkObservables

/-! ### Layered Directed Acyclic Multigraphs -/

/-- A layered directed acyclic multigraph on vertex type `V` and arrow family `Hom : V → V → Type*`
with distinguished `root` and `sink` vertices and strictly increasing `layer : V → ℕ`. -/
@[ext]
structure LayeredDAG {V : Type*} (Hom : V → V → Type*) where
  /-- The source (root) vertex. -/
  root : V
  /-- The sink vertex. -/
  sink : V
  /-- The topological layer index assigned to each vertex. -/
  layer : V → ℕ
  /-- Every arc strictly increases the layer index. -/
  layer_lt : ∀ {u v : V}, Hom u v → layer u < layer v
  /-- The root lies in a strictly earlier layer than the sink. -/
  root_lt_sink : layer root < layer sink

namespace LayeredDAG

section Basic
variable {V : Type*} {Hom : V → V → Type*}

/-- The root and sink of a layered DAG are distinct. -/
theorem root_ne_sink (G : LayeredDAG Hom) : G.root ≠ G.sink :=
  fun h ↦ G.root_lt_sink.ne (congrArg G.layer h)

/-- Every directed walk in a layered DAG weakly increases the layer index. -/
theorem layer_le_of_arrowWalk (G : LayeredDAG Hom) {u v : V} (p : TauCeti.ArrowWalk Hom u v) :
    G.layer u ≤ G.layer v := by
  induction p with
  | nil => exact le_rfl
  | cons _ e ih => exact ih.trans (G.layer_lt e).le

/-- Every directed walk of positive length in a layered DAG strictly increases the layer index. -/
theorem layer_lt_of_arrowWalk_pos (G : LayeredDAG Hom) {u v : V}
    (p : TauCeti.ArrowWalk Hom u v) (hp : 0 < p.length) : G.layer u < G.layer v := by
  cases p with
  | nil => simp at hp
  | cons p e => exact (G.layer_le_of_arrowWalk p).trans_lt (G.layer_lt e)

/-- Every directed walk between distinct vertices in a layered DAG strictly increases the layer. -/
theorem layer_lt_of_arrowWalk_ne (G : LayeredDAG Hom) {u v : V}
    (p : TauCeti.ArrowWalk Hom u v) (huv : u ≠ v) : G.layer u < G.layer v := by
  cases p with
  | nil => exact absurd rfl huv
  | cons p e => exact (G.layer_le_of_arrowWalk p).trans_lt (G.layer_lt e)

/-- Every closed walk in a layered DAG is trivial. -/
theorem arrowWalk_self_eq_nil (G : LayeredDAG Hom) {u : V} (p : TauCeti.ArrowWalk Hom u u) :
    p = TauCeti.ArrowWalk.nil u := by
  cases p with
  | nil => rfl
  | cons p e => exact absurd ((G.layer_le_of_arrowWalk p).trans_lt (G.layer_lt e)) (lt_irrefl _)

private theorem layer_le_of_mem_vertices (G : LayeredDAG Hom) {u v x : V}
    (p : TauCeti.ArrowWalk Hom u v) (hx : x ∈ p.vertices) : G.layer x ≤ G.layer v := by
  obtain ⟨_, p₂, rfl⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices _ ⟨Hom⟩ _ _ p _ hx
  exact G.layer_le_of_arrowWalk p₂

/-- Every arrow assignment on a layered DAG is acyclic. -/
theorem isAcyclic_assignment {K : Type*} [Zero K] [LT K] (G : LayeredDAG Hom)
    (w : TauCeti.Assignment Hom K) : w.IsAcyclic :=
  (TauCeti.Assignment.isAcyclic_def w).2 fun _ c hc _ ↦
    (G.layer_lt_of_arrowWalk_pos c ((TauCeti.ArrowWalk.isCycle_def c).1 hc).1).ne rfl

/-- Every directed walk in a layered DAG is a simple path (repeats no vertex). -/
theorem isPath_of_arrowWalk (G : LayeredDAG Hom) {u v : V} (p : TauCeti.ArrowWalk Hom u v) :
    p.IsPath := by
  induction p with
  | nil => exact TauCeti.ArrowWalk.isPath_nil _
  | cons p e ih =>
    rw [TauCeti.ArrowWalk.isPath_def] at ih ⊢; rw [TauCeti.ArrowWalk.vertices_cons]
    exact ih.concat fun hz ↦ not_lt_of_ge (G.layer_le_of_mem_vertices p hz) (G.layer_lt e)

/-- Every directed walk in a layered DAG traverses no arrow twice. -/
theorem nodup_arrows_of_arrowWalk (G : LayeredDAG Hom) {u v : V}
    (p : TauCeti.ArrowWalk Hom u v) : p.arrows.Nodup := (G.isPath_of_arrowWalk p).nodup_arrows
end Basic

/-! ### Unit Flows and Convex-Combination Decomposition -/

section UnitFlows
private theorem excessAt_smul {V : Type*} {Hom : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Hom u v)] (c : ℝ) (f : TauCeti.Assignment Hom ℝ) (u : V) :
    TauCeti.excessAt (c • f) u = c * TauCeti.excessAt f u := by
  simp only [TauCeti.excessAt_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_sub]

private def castArrowWalk {V : Type*} {Hom : V → V → Type*} {u v s t : V}
    (hu : u = s) (hv : v = t) (p : TauCeti.ArrowWalk Hom u v) : TauCeti.ArrowWalk Hom s t :=
  hu ▸ hv ▸ p

private theorem arrows_castArrowWalk {V : Type*} {Hom : V → V → Type*} {u v s t : V}
    (hu : u = s) (hv : v = t) (p : TauCeti.ArrowWalk Hom u v) :
    (castArrowWalk hu hv p).arrows = p.arrows := by subst hu hv; rfl

variable {V : Type*} {Hom : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, Fintype (Hom u v)]

/-- A nonnegative arc flow `w : Arc Hom → ℝ` is a *unit flow* on `G` if its net excess is `1` at
`G.sink`, `-1` at `G.root`, and `0` elsewhere. -/
def IsUnitFlow (G : LayeredDAG Hom) (w : Arc Hom → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ ∀ u : V, TauCeti.excessAt (toAssignment w) u =
    (if u = G.sink then 1 else 0) - (if u = G.root then 1 else 0)

theorem isUnitFlow_def (G : LayeredDAG Hom) (w : Arc Hom → ℝ) :
    G.IsUnitFlow w ↔ (∀ a, 0 ≤ w a) ∧ ∀ u : V, TauCeti.excessAt (toAssignment w) u =
      (if u = G.sink then 1 else 0) - (if u = G.root then 1 else 0) := Iff.rfl

@[simp, grind =] theorem isUnitFlow_iff (G : LayeredDAG Hom) (w : Arc Hom → ℝ) :
    G.IsUnitFlow w ↔ (∀ a, 0 ≤ w a) ∧ ∀ u : V, TauCeti.excessAt (toAssignment w) u =
      (if u = G.sink then 1 else 0) - (if u = G.root then 1 else 0) := Iff.rfl

/-- The set of unit flows on a layered DAG is convex. -/
theorem convex_setOf_isUnitFlow (G : LayeredDAG Hom) :
    Convex ℝ {w : Arc Hom → ℝ | G.IsUnitFlow w} := by
  rintro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isUnitFlow_iff] at hw₁ hw₂ ⊢
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hw₁.1 e)) (mul_nonneg hb (hw₂.1 e)), fun u ↦ ?_⟩
  rw [toAssignment_add, toAssignment_smul, toAssignment_smul, TauCeti.excessAt_add_apply,
    excessAt_smul, excessAt_smul, hw₁.2 u, hw₂.2 u, ← add_mul, hab, one_mul]

/-- The indicator vector of any `root`–`sink` walk is a unit flow. -/
theorem isUnitFlow_walkIndicator [∀ u v, DecidableEq (Hom u v)] (G : LayeredDAG Hom)
    (p : TauCeti.ArrowWalk Hom G.root G.sink) : G.IsUnitFlow (walkIndicator p) := by
  rw [isUnitFlow_iff]
  refine ⟨walkIndicator_nonneg p, fun u ↦ ?_⟩
  rw [toAssignment_walkIndicator_eq_walkAssignment (G.isPath_of_arrowWalk p),
    TauCeti.excessAt_walkAssignment]

/-- **Convex path decomposition of unit flows**: every unit flow on a layered DAG decomposes as a
strictly positive convex combination of `root`–`sink` walk indicators. -/
theorem exists_convex_decomp_of_isUnitFlow [∀ u v, DecidableEq (Hom u v)]
    (G : LayeredDAG Hom) {w : Arc Hom → ℝ} (hw : G.IsUnitFlow w) :
    ∃ L : List (ℝ × TauCeti.ArrowWalk Hom G.root G.sink),
      (∀ pw ∈ L, 0 < pw.1) ∧ (L.map Prod.fst).sum = 1 ∧
      ∀ a : Arc Hom, w a = (L.map fun pw ↦ pw.1 * walkIndicator pw.2 a).sum := by
  obtain ⟨D⟩ := TauCeti.nonempty_pathCycleDecomposition (f := toAssignment w)
    (fun u v e ↦ hw.1 ⟨u, v, e⟩)
  have hpath_eq : D.pathAssignment = toAssignment w :=
    D.pathAssignment_eq_of_isAcyclic (G.isAcyclic_assignment (toAssignment w))
  have hsrc : ∀ p ∈ D.paths, p.source = G.root := fun p hp ↦ by
    by_contra hne; have hneg := D.excessAt_source_neg p hp; rw [hw.2 p.source] at hneg
    simp only [hne, ↓reduceIte, sub_zero] at hneg; split_ifs at hneg <;> linarith
  have htgt : ∀ p ∈ D.paths, p.target = G.sink := fun p hp ↦ by
    by_contra hne; have hpos := D.excessAt_target_pos p hp; rw [hw.2 p.target] at hpos
    simp only [hne, ↓reduceIte, zero_sub] at hpos; split_ifs at hpos <;> linarith
  let L : List (ℝ × TauCeti.ArrowWalk Hom G.root G.sink) :=
    D.paths.attach.map fun ⟨p, hp⟩ ↦ (p.weight, castArrowWalk (hsrc p hp) (htgt p hp) p.walk)
  refine ⟨L, ?_, ?_, fun ⟨u, v, e⟩ ↦ ?_⟩
  · rintro pw hpw
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.1 hpw
    exact D.weight_pos_of_mem_paths p hp
  · have hexc := D.excessAt_eq_sum_sub_sum G.sink; rw [hw.2 G.sink] at hexc
    simp only [↓reduceIte, G.root_ne_sink.symm, sub_zero] at hexc
    have hf_tgt : (D.paths.filter fun p ↦ p.target = G.sink) = D.paths :=
      List.filter_eq_self.2 fun p hp ↦ decide_eq_true (htgt p hp)
    have hf_src : (D.paths.filter fun p ↦ p.source = G.sink) = [] :=
      List.filter_eq_nil_iff.2 fun p hp ↦ by simp [hsrc p hp, G.root_ne_sink]
    rw [hf_tgt, hf_src, List.map_nil, List.sum_nil, sub_zero] at hexc
    simpa [L, Function.comp_def] using hexc.symm
  · have hval : toAssignment w e = D.pathAssignment e := hpath_eq.symm ▸ rfl
    rw [← toAssignment_apply w e, hval, TauCeti.PathCycleDecomposition.pathAssignment_def]
    simp only [Pi.list_sum_apply, List.map_map, Function.comp_def]
    rw [← D.paths.attach_map_val (f := fun p ↦ p.assignment e)]
    simp only [L, List.map_map, Function.comp_def, walkIndicator_apply, arrows_castArrowWalk]
    refine congrArg List.sum (List.map_congr_left fun ⟨p, hp⟩ _ ↦ ?_)
    rw [TauCeti.WeightedWalk.assignment_def]
    by_cases he : (⟨u, v, e⟩ : Arc Hom) ∈ p.walk.arrows
    · rw [TauCeti.walkAssignment_eq_of_mem (D.isPath_walk p hp).nodup_arrows p.weight he]
      simp [he]
    · rw [TauCeti.walkAssignment_eq_zero_of_notMem p.walk p.weight he]; simp [he]

/-- `w` is a unit flow on `G` iff `w` lies in the convex hull of `root`–`sink` path indicators. -/
theorem isUnitFlow_iff_mem_convexHull_walkIndicator [∀ u v, DecidableEq (Hom u v)]
    (G : LayeredDAG Hom) (w : Arc Hom → ℝ) :
    G.IsUnitFlow w ↔ w ∈ convexHull ℝ
      {v : Arc Hom → ℝ | ∃ p : TauCeti.ArrowWalk Hom G.root G.sink, v = walkIndicator p} := by
  constructor
  · intro hw
    obtain ⟨L, hpos, hsum, hdecomp⟩ := G.exists_convex_decomp_of_isUnitFlow hw
    refine mem_convexHull_of_exists_fintype (ι := Fin L.length)
      (fun i ↦ (L[i.val]).1) (fun i ↦ walkIndicator (L[i.val]).2)
      (fun i ↦ (hpos _ (List.getElem_mem _)).le) ?_ (fun i ↦ ⟨(L[i.val]).2, rfl⟩) ?_
    · rw [Fin.sum_univ_fun_getElem L Prod.fst, hsum]
    · ext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hdecomp a, Fin.sum_univ_fun_getElem L (fun pw ↦ pw.1 * walkIndicator pw.2 a)]
  · exact fun hw ↦ convexHull_min (by rintro v ⟨p, rfl⟩; exact G.isUnitFlow_walkIndicator p)
      G.convex_setOf_isUnitFlow hw

/-- The unit flow polytope equals the convex hull of `root`–`sink` walk indicators. -/
theorem setOf_isUnitFlow_eq_convexHull_walkIndicator [∀ u v, DecidableEq (Hom u v)]
    (G : LayeredDAG Hom) :
    {w : Arc Hom → ℝ | G.IsUnitFlow w} = convexHull ℝ
      {v : Arc Hom → ℝ | ∃ p : TauCeti.ArrowWalk Hom G.root G.sink, v = walkIndicator p} :=
  Set.ext G.isUnitFlow_iff_mem_convexHull_walkIndicator
end UnitFlows

/-! ### Longest-Path Potentials and Arc Maximum Path Lengths -/

section Potentials
variable {V : Type*} {Hom : V → V → Type*}

/-- Longest path length from `G.root` to `u` under `ℓ` ($\sigma^\downarrow_u$, `0` if empty). -/
noncomputable def downPotential (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) (u : V) : ℝ :=
  sSup {r | ∃ p : TauCeti.ArrowWalk Hom G.root u, walkLength ℓ p = r}

theorem downPotential_def (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) (u : V) :
    G.downPotential ℓ u = sSup {r | ∃ p : TauCeti.ArrowWalk Hom G.root u, walkLength ℓ p = r} := rfl

/-- Longest path length from `u` to `G.sink` under `ℓ` ($\sigma^\uparrow_u$, `0` if empty). -/
noncomputable def upPotential (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) (u : V) : ℝ :=
  sSup {r | ∃ p : TauCeti.ArrowWalk Hom u G.sink, walkLength ℓ p = r}

theorem upPotential_def (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) (u : V) :
    G.upPotential ℓ u = sSup {r | ∃ p : TauCeti.ArrowWalk Hom u G.sink, walkLength ℓ p = r} := rfl

/-- Maximum length of a `G.root`–`G.sink` path traversing arc `a` under `ℓ` ($\mu_a$). -/
noncomputable def arcMaxPathLength (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) (a : Arc Hom) : ℝ :=
  sSup {r | ∃ p : TauCeti.ArrowWalk Hom G.root G.sink, a ∈ p.arrows ∧ walkLength ℓ p = r}

theorem arcMaxPathLength_def (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) (a : Arc Hom) :
    G.arcMaxPathLength ℓ a =
      sSup {r | ∃ p : TauCeti.ArrowWalk Hom G.root G.sink, a ∈ p.arrows ∧ walkLength ℓ p = r} := rfl

@[simp, grind =] theorem downPotential_root (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) :
    G.downPotential ℓ G.root = 0 := by
  have hset : {r | ∃ p : TauCeti.ArrowWalk Hom G.root G.root, walkLength ℓ p = r} = {0} :=
    Set.ext fun r ↦ ⟨fun ⟨p, hr⟩ ↦ by rw [← hr, G.arrowWalk_self_eq_nil p, walkLength_nil]; rfl,
      fun hr ↦ ⟨TauCeti.ArrowWalk.nil G.root, hr.symm ▸ walkLength_nil ℓ G.root⟩⟩
  rw [downPotential_def, hset, csSup_singleton]

@[simp, grind =] theorem upPotential_sink (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) :
    G.upPotential ℓ G.sink = 0 := by
  have hset : {r | ∃ p : TauCeti.ArrowWalk Hom G.sink G.sink, walkLength ℓ p = r} = {0} :=
    Set.ext fun r ↦ ⟨fun ⟨p, hr⟩ ↦ by rw [← hr, G.arrowWalk_self_eq_nil p, walkLength_nil]; rfl,
      fun hr ↦ ⟨TauCeti.ArrowWalk.nil G.sink, hr.symm ▸ walkLength_nil ℓ G.sink⟩⟩
  rw [upPotential_def, hset, csSup_singleton]

/-- The downward potential at the sink equals the upward potential at the root. -/
theorem downPotential_sink_eq_upPotential_root (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) :
    G.downPotential ℓ G.sink = G.upPotential ℓ G.root := rfl

@[simp, grind =] theorem arcMaxPathLength_zero (G : LayeredDAG Hom) (a : Arc Hom) :
    G.arcMaxPathLength 0 a = 0 := by
  rw [arcMaxPathLength_def]
  set S := {r | ∃ p : TauCeti.ArrowWalk Hom G.root G.sink, a ∈ p.arrows ∧ walkLength 0 p = r}
  rcases S.eq_empty_or_nonempty with hS | ⟨r, p, hp, _⟩
  · rw [hS, Real.sSup_empty]
  · have hS0 : S = {0} := Set.ext fun x ↦
      ⟨fun ⟨q, _, hq⟩ ↦ by rw [← hq, walkLength_zero]; rfl,
        fun hx ↦ ⟨p, hp, hx.symm ▸ walkLength_zero p⟩⟩
    rw [hS0, csSup_singleton]

private theorem sSup_mem_of_finite_nonempty {S : Set ℝ} (hfin : S.Finite) (hne : S.Nonempty) :
    sSup S ∈ S := by
  have ht : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.2 hne
  have hm : IsGreatest S (hfin.toFinset.max' ht) :=
    ⟨hfin.mem_toFinset.1 (Finset.max'_mem _ ht),
      fun x hx ↦ Finset.le_max' _ x (hfin.mem_toFinset.2 hx)⟩
  exact hm.csSup_eq.symm ▸ hm.1

section FinitePotentials
variable [Finite V] [∀ u v, Finite (Hom u v)]

/-- Walk lengths between two vertices in a finite layered DAG form a finite set. -/
theorem finite_walkLength_set (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) (u v : V) :
    {r : ℝ | ∃ p : TauCeti.ArrowWalk Hom u v, walkLength ℓ p = r}.Finite := by
  classical
  let ftV : Fintype V := Fintype.ofFinite V
  let ftHom : ∀ x y, Fintype (Hom x y) := fun x y ↦ Fintype.ofFinite (Hom x y)
  refine (Set.finite_range (fun ind : Arc Hom → Bool ↦ ∑ a : Arc Hom, if ind a then ℓ a else 0)
    ).subset ?_
  rintro r ⟨p, rfl⟩
  refine ⟨fun a ↦ decide (a ∈ p.arrows), ?_⟩; dsimp only
  calc ∑ a : Arc Hom, (if decide (a ∈ p.arrows) = true then ℓ a else 0)
      = ∑ a : Arc Hom, (if a ∈ p.arrows.toFinset then ℓ a else 0) :=
        Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ p.arrows <;> simp [ha]
    _ = ∑ a ∈ p.arrows.toFinset, ℓ a := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = walkLength ℓ p := List.sum_toFinset ℓ (G.nodup_arrows_of_arrowWalk p)

/-- Every `G.root`–`u` walk has length at most `G.downPotential ℓ u`. -/
theorem walkLength_le_downPotential (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) {u : V}
    (p : TauCeti.ArrowWalk Hom G.root u) : walkLength ℓ p ≤ G.downPotential ℓ u :=
  le_csSup (G.finite_walkLength_set ℓ G.root u).bddAbove ⟨p, rfl⟩

/-- Whenever `u` is reachable from `G.root`, some `G.root`–`u` walk attains `downPotential`. -/
theorem exists_walk_eq_downPotential (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) {u : V}
    (hu : Nonempty (TauCeti.ArrowWalk Hom G.root u)) :
    ∃ p : TauCeti.ArrowWalk Hom G.root u, walkLength ℓ p = G.downPotential ℓ u :=
  let ⟨p₀⟩ := hu
  sSup_mem_of_finite_nonempty (G.finite_walkLength_set ℓ G.root u) ⟨_, p₀, rfl⟩

/-- Every `u`–`G.sink` walk has length at most `G.upPotential ℓ u`. -/
theorem walkLength_le_upPotential (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) {u : V}
    (p : TauCeti.ArrowWalk Hom u G.sink) : walkLength ℓ p ≤ G.upPotential ℓ u :=
  le_csSup (G.finite_walkLength_set ℓ u G.sink).bddAbove ⟨p, rfl⟩

/-- Whenever `G.sink` is reachable from `u`, some `u`–`G.sink` walk attains `upPotential`. -/
theorem exists_walk_eq_upPotential (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) {u : V}
    (hu : Nonempty (TauCeti.ArrowWalk Hom u G.sink)) :
    ∃ p : TauCeti.ArrowWalk Hom u G.sink, walkLength ℓ p = G.upPotential ℓ u :=
  let ⟨p₀⟩ := hu
  sSup_mem_of_finite_nonempty (G.finite_walkLength_set ℓ u G.sink) ⟨_, p₀, rfl⟩

/-- Dynamic-programming inequality for `downPotential` along `e : Hom u v`. -/
theorem downPotential_add_le (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) {u v : V} (e : Hom u v)
    (hu : Nonempty (TauCeti.ArrowWalk Hom G.root u)) :
    G.downPotential ℓ u + ℓ ⟨u, v, e⟩ ≤ G.downPotential ℓ v := by
  obtain ⟨p, hp⟩ := G.exists_walk_eq_downPotential ℓ hu
  rw [← hp, ← walkLength_cons]; exact G.walkLength_le_downPotential ℓ (p.cons e)

/-- Dynamic-programming inequality for `upPotential` along `e : Hom u v`. -/
theorem upPotential_add_le (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ) {u v : V} (e : Hom u v)
    (hv : Nonempty (TauCeti.ArrowWalk Hom v G.sink)) :
    G.upPotential ℓ v + ℓ ⟨u, v, e⟩ ≤ G.upPotential ℓ u := by
  obtain ⟨q, hq⟩ := G.exists_walk_eq_upPotential ℓ hv
  simpa [hq, add_comm] using
    G.walkLength_le_upPotential ℓ (((TauCeti.ArrowWalk.nil u).cons e).comp q)

/-- **Arc maximum path length identity**: $\mu_a = \sigma^\downarrow_u + \sigma^\uparrow_v + \ell_a$
whenever `a = ⟨u, v, e⟩` lies on at least one `G.root`–`G.sink` walk. -/
theorem arcMaxPathLength_eq_downPotential_add_upPotential_add (G : LayeredDAG Hom)
    (ℓ : Arc Hom → ℝ) (a : Arc Hom)
    (h1 : Nonempty (TauCeti.ArrowWalk Hom G.root a.1))
    (h2 : Nonempty (TauCeti.ArrowWalk Hom a.2.1 G.sink)) :
    G.arcMaxPathLength ℓ a = G.downPotential ℓ a.1 + G.upPotential ℓ a.2.1 + ℓ a := by
  rcases a with ⟨u, v, e⟩
  set S := {r | ∃ p : TauCeti.ArrowWalk Hom G.root G.sink,
    (⟨u, v, e⟩ : Arc Hom) ∈ p.arrows ∧ walkLength ℓ p = r}
  have hS_bdd : BddAbove S := ((G.finite_walkLength_set ℓ G.root G.sink).subset
    (by rintro r ⟨p, _, hr⟩; exact ⟨p, hr⟩)).bddAbove
  obtain ⟨p₁, hp₁⟩ := G.exists_walk_eq_downPotential ℓ h1
  obtain ⟨p₂, hp₂⟩ := G.exists_walk_eq_upPotential ℓ h2
  let pStar : TauCeti.ArrowWalk Hom G.root G.sink :=
    p₁.comp (((TauCeti.ArrowWalk.nil u).cons e).comp p₂)
  have hpStar_mem : (⟨u, v, e⟩ : Arc Hom) ∈ pStar.arrows := by simp [pStar]
  have hpStar_len : walkLength ℓ pStar = G.downPotential ℓ u + G.upPotential ℓ v + ℓ ⟨u, v, e⟩ := by
    simp only [pStar, walkLength_append, walkLength_cons, walkLength_nil, hp₁, hp₂]; ring
  rw [arcMaxPathLength_def]
  refine le_antisymm (csSup_le ⟨_, pStar, hpStar_mem, rfl⟩ ?_)
    (le_csSup hS_bdd ⟨pStar, hpStar_mem, hpStar_len⟩)
  rintro r ⟨p, ha, rfl⟩
  obtain ⟨q₁, q₂, rfl⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
  have hq₁ := G.walkLength_le_downPotential ℓ q₁; have hq₂ := G.walkLength_le_upPotential ℓ q₂
  simp only [walkLength_append, walkLength_cons, walkLength_nil]; linarith
end FinitePotentials

section FlowOptimality
variable [Fintype V] [DecidableEq V] [∀ u v, Fintype (Hom u v)]

private theorem dotProduct_list_sum [∀ u v, DecidableEq (Hom u v)]
    (ℓ : Arc Hom → ℝ) {s t : V} (L : List (ℝ × TauCeti.ArrowWalk Hom s t)) :
    (∑ a : Arc Hom, ℓ a * (L.map fun pw ↦ pw.1 * walkIndicator pw.2 a).sum) =
      (L.map fun pw ↦ pw.1 * (ℓ ⬝ᵥ walkIndicator pw.2)).sum := by
  induction L with
  | nil => simp
  | cons pw L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]; congr 1
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- The linear objective `ℓ ⬝ᵥ w` of any unit flow `w` is at most `G.downPotential ℓ G.sink`. -/
theorem dotProduct_le_downPotential_sink_of_isUnitFlow (G : LayeredDAG Hom)
    (ℓ : Arc Hom → ℝ) {w : Arc Hom → ℝ} (hw : G.IsUnitFlow w) :
    ℓ ⬝ᵥ w ≤ G.downPotential ℓ G.sink := by
  classical
  obtain ⟨L, hpos, hsum, hdecomp⟩ := G.exists_convex_decomp_of_isUnitFlow hw
  calc ℓ ⬝ᵥ w
      = ∑ a : Arc Hom, ℓ a * (L.map fun pw ↦ pw.1 * walkIndicator pw.2 a).sum :=
        Finset.sum_congr rfl fun a _ ↦ by rw [hdecomp a]
    _ = (L.map fun pw ↦ pw.1 * (ℓ ⬝ᵥ walkIndicator pw.2)).sum := dotProduct_list_sum ℓ L
    _ ≤ (L.map fun pw ↦ pw.1 * G.downPotential ℓ G.sink).sum :=
        List.sum_le_sum fun pw hpw ↦ by
          rw [dotProduct_walkIndicator_eq_walkLength ℓ (G.nodup_arrows_of_arrowWalk pw.2)]
          exact mul_le_mul_of_nonneg_left (G.walkLength_le_downPotential ℓ pw.2) (hpos pw hpw).le
    _ = (L.map Prod.fst).sum * G.downPotential ℓ G.sink := by rw [← List.sum_map_mul_right]
    _ = G.downPotential ℓ G.sink := by rw [hsum, one_mul]

/-- The supremum of `ℓ ⬝ᵥ w` over all unit flows `w` equals `G.downPotential ℓ G.sink` whenever
`G.sink` is reachable from `G.root`. -/
theorem sSup_dotProduct_isUnitFlow_eq_downPotential_sink (G : LayeredDAG Hom)
    (ℓ : Arc Hom → ℝ) (hne : Nonempty (TauCeti.ArrowWalk Hom G.root G.sink)) :
    sSup {r : ℝ | ∃ w : Arc Hom → ℝ, G.IsUnitFlow w ∧ ℓ ⬝ᵥ w = r} = G.downPotential ℓ G.sink := by
  classical
  obtain ⟨p, hp⟩ := G.exists_walk_eq_downPotential ℓ hne
  have hmem : G.downPotential ℓ G.sink ∈ {r | ∃ w, G.IsUnitFlow w ∧ ℓ ⬝ᵥ w = r} :=
    ⟨walkIndicator p, G.isUnitFlow_walkIndicator p, by
      rw [dotProduct_walkIndicator_eq_walkLength ℓ (G.nodup_arrows_of_arrowWalk p), hp]⟩
  exact le_antisymm
    (csSup_le ⟨_, hmem⟩ fun r ⟨w, hw, hr⟩ ↦
      hr ▸ G.dotProduct_le_downPotential_sink_of_isUnitFlow ℓ hw)
    (le_csSup ⟨G.downPotential ℓ G.sink, fun r ⟨w, hw, hr⟩ ↦
      hr ▸ G.dotProduct_le_downPotential_sink_of_isUnitFlow ℓ hw⟩ hmem)
end FlowOptimality
end Potentials
end LayeredDAG
export LayeredDAG (root_ne_sink layer_le_of_arrowWalk layer_lt_of_arrowWalk_pos
  layer_lt_of_arrowWalk_ne arrowWalk_self_eq_nil isAcyclic_assignment isPath_of_arrowWalk
  nodup_arrows_of_arrowWalk IsUnitFlow isUnitFlow_def isUnitFlow_iff convex_setOf_isUnitFlow
  isUnitFlow_walkIndicator exists_convex_decomp_of_isUnitFlow
  isUnitFlow_iff_mem_convexHull_walkIndicator setOf_isUnitFlow_eq_convexHull_walkIndicator
  downPotential downPotential_def upPotential upPotential_def arcMaxPathLength arcMaxPathLength_def
  downPotential_root upPotential_sink downPotential_sink_eq_upPotential_root arcMaxPathLength_zero
  finite_walkLength_set walkLength_le_downPotential exists_walk_eq_downPotential
  walkLength_le_upPotential exists_walk_eq_upPotential downPotential_add_le upPotential_add_le
  arcMaxPathLength_eq_downPotential_add_upPotential_add
  dotProduct_le_downPotential_sink_of_isUnitFlow sSup_dotProduct_isUnitFlow_eq_downPotential_sink)

/-! ### Nontrivial `Fin 4` Diamond Witness -/

section Witness
private abbrev DiamondHom (u v : Fin 4) : Type :=
  Fin (if (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3) then 1 else 0)

private abbrev diamondDAG : LayeredDAG DiamondHom where
  root := 0; sink := 3; layer | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  layer_lt {u v} e := by fin_cases u <;> fin_cases v <;> first | exact Fin.elim0 e | decide
  root_lt_sink := by decide

private def diamondLen (a : Arc DiamondHom) : ℝ :=
  if a.1 = 0 ∧ a.2.1 = 1 then 2 else if a.1 = 1 ∧ a.2.1 = 3 then 3 else 1

private theorem sSup_eq_of_forall_le {S : Set ℝ} {m : ℝ} (hm : m ∈ S) (hle : ∀ r ∈ S, r ≤ m) :
    sSup S = m := le_antisymm (csSup_le ⟨m, hm⟩ hle) (le_csSup ⟨m, hle⟩ hm)

private theorem diamond_walkLength_from_zero {v : Fin 4} (hv : v = 1 ∨ v = 2)
    (p : TauCeti.ArrowWalk DiamondHom 0 v) : walkLength diamondLen p = if v = 1 then 2 else 1 := by
  rcases hv with rfl | rfl <;> (cases p with | @cons w _ q e =>
    change DiamondHom w _ at e; fin_cases w <;> first | exact Fin.elim0 e |
      (rw [diamondDAG.arrowWalk_self_eq_nil q, walkLength_cons, walkLength_nil, zero_add];
       simp [diamondLen]))

private theorem diamond_walkLength_to_three {u : Fin 4} (hu : u = 1 ∨ u = 2)
    (p : TauCeti.ArrowWalk DiamondHom u 3) : walkLength diamondLen p = if u = 1 then 3 else 1 := by
  rcases hu with rfl | rfl <;> (cases p with | @cons w _ q e =>
    change DiamondHom w 3 at e; fin_cases w <;> first
      | exact Fin.elim0 e
      | (rw [diamondDAG.arrowWalk_self_eq_nil q, walkLength_cons, walkLength_nil, zero_add];
         simp [diamondLen])
      | exact absurd (diamondDAG.layer_lt_of_arrowWalk_ne q (by decide)) (by decide))

private theorem diamond_walkLength_03_le (p : TauCeti.ArrowWalk DiamondHom 0 3) :
    walkLength diamondLen p ≤ 5 := by
  cases p with | @cons w _ q e =>
    change DiamondHom w 3 at e; fin_cases w
    · exact Fin.elim0 e
    · rw [walkLength_cons, diamond_walkLength_from_zero (.inl rfl) q]; simp [diamondLen]; norm_num
    · rw [walkLength_cons, diamond_walkLength_from_zero (.inr rfl) q]; simp [diamondLen]; norm_num
    · exact Fin.elim0 e

/-- Nontrivial 4-node diamond witness on `Fin 4` with two distinct `root`–`sink` paths of lengths
`5` and `2`, certifying exact `downPotential`, `upPotential`, and `arcMaxPathLength` values, a
fractional convex-combination unit flow, strict suboptimality of the shorter path, and failure of
`IsUnitFlow` for the zero flow. -/
theorem exists_diamond_layeredDAG_witness :
    ∃ (Hom : Fin 4 → Fin 4 → Type) (_ : ∀ u v, Fintype (Hom u v))
      (_ : ∀ u v, DecidableEq (Hom u v)) (G : LayeredDAG Hom) (ℓ : Arc Hom → ℝ)
      (p₁ p₂ : TauCeti.ArrowWalk Hom G.root G.sink) (w : Arc Hom → ℝ) (a₁ a₂ : Arc Hom),
      G.root = 0 ∧ G.sink = 3 ∧ a₁ ∈ p₁.arrows ∧ a₂ ∈ p₂.arrows ∧ a₁ ≠ a₂ ∧
      walkLength ℓ p₁ = 5 ∧ walkLength ℓ p₂ = 2 ∧ walkLength ℓ p₂ < G.downPotential ℓ G.sink ∧
      G.downPotential ℓ 0 = 0 ∧ G.downPotential ℓ 1 = 2 ∧ G.downPotential ℓ 2 = 1 ∧
      G.downPotential ℓ 3 = 5 ∧ G.upPotential ℓ 0 = 5 ∧ G.upPotential ℓ 1 = 3 ∧
      G.upPotential ℓ 2 = 1 ∧ G.upPotential ℓ 3 = 0 ∧ G.arcMaxPathLength ℓ a₁ = 5 ∧
      G.arcMaxPathLength ℓ a₂ = 2 ∧ G.IsUnitFlow w ∧ w a₁ = 1 / 2 ∧ w a₂ = 1 / 2 ∧
      ℓ ⬝ᵥ w = 7 / 2 ∧ ¬ G.IsUnitFlow (0 : Arc Hom → ℝ) := by
  let e₀₁ : DiamondHom 0 1 := ⟨0, by decide⟩; let e₀₂ : DiamondHom 0 2 := ⟨0, by decide⟩
  let e₁₃ : DiamondHom 1 3 := ⟨0, by decide⟩; let e₂₃ : DiamondHom 2 3 := ⟨0, by decide⟩
  let q₀₁ := (TauCeti.ArrowWalk.nil 0).cons e₀₁; let q₀₂ := (TauCeti.ArrowWalk.nil 0).cons e₀₂
  let q₁₃ := (TauCeti.ArrowWalk.nil 1).cons e₁₃; let q₂₃ := (TauCeti.ArrowWalk.nil 2).cons e₂₃
  let p₁ := q₀₁.cons e₁₃; let p₂ := q₀₂.cons e₂₃
  let a₁ : Arc DiamondHom := ⟨0, 1, e₀₁⟩; let a₂ : Arc DiamondHom := ⟨0, 2, e₀₂⟩
  let w : Arc DiamondHom → ℝ := (1 / 2 : ℝ) • walkIndicator p₁ + (1 / 2 : ℝ) • walkIndicator p₂
  have hp₁ : walkLength diamondLen p₁ = 5 := by simp [p₁, q₀₁, diamondLen]; norm_num
  have hp₂ : walkLength diamondLen p₂ = 2 := by simp [p₂, q₀₂, diamondLen]; norm_num
  have hd1 : diamondDAG.downPotential diamondLen 1 = 2 := sSup_eq_of_forall_le
    ⟨q₀₁, by simp [q₀₁, diamondLen]⟩ fun r ⟨p, hr⟩ ↦
      hr ▸ (diamond_walkLength_from_zero (.inl rfl) p).le
  have hd2 : diamondDAG.downPotential diamondLen 2 = 1 := sSup_eq_of_forall_le
    ⟨q₀₂, by simp [q₀₂, diamondLen]⟩ fun r ⟨p, hr⟩ ↦
      hr ▸ (diamond_walkLength_from_zero (.inr rfl) p).le
  have hd3 : diamondDAG.downPotential diamondLen 3 = 5 := sSup_eq_of_forall_le ⟨p₁, hp₁⟩
    fun r ⟨p, hr⟩ ↦ hr ▸ diamond_walkLength_03_le p
  have hu1 : diamondDAG.upPotential diamondLen 1 = 3 := sSup_eq_of_forall_le
    ⟨q₁₃, by simp [q₁₃, diamondLen]⟩ fun r ⟨p, hr⟩ ↦
      hr ▸ (diamond_walkLength_to_three (.inl rfl) p).le
  have hu2 : diamondDAG.upPotential diamondLen 2 = 1 := sSup_eq_of_forall_le
    ⟨q₂₃, by simp [q₂₃, diamondLen]⟩ fun r ⟨p, hr⟩ ↦
      hr ▸ (diamond_walkLength_to_three (.inr rfl) p).le
  have hm₁ : diamondDAG.arcMaxPathLength diamondLen a₁ = 5 := by
    rw [diamondDAG.arcMaxPathLength_eq_downPotential_add_upPotential_add diamondLen a₁
      ⟨TauCeti.ArrowWalk.nil 0⟩ ⟨q₁₃⟩, diamondDAG.downPotential_root, hu1]
    simp [a₁, diamondLen]; norm_num
  have hm₂ : diamondDAG.arcMaxPathLength diamondLen a₂ = 2 := by
    rw [diamondDAG.arcMaxPathLength_eq_downPotential_add_upPotential_add diamondLen a₂
      ⟨TauCeti.ArrowWalk.nil 0⟩ ⟨q₂₃⟩, diamondDAG.downPotential_root, hu2]
    simp [a₂, diamondLen]; norm_num
  have hw_flow : diamondDAG.IsUnitFlow w :=
    diamondDAG.convex_setOf_isUnitFlow (diamondDAG.isUnitFlow_walkIndicator p₁)
      (diamondDAG.isUnitFlow_walkIndicator p₂) (by norm_num) (by norm_num) (by norm_num)
  have hdot : diamondLen ⬝ᵥ w = 7 / 2 := by
    simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_walkIndicator_eq_walkLength _ (diamondDAG.nodup_arrows_of_arrowWalk _), hp₁, hp₂]
    norm_num
  have hzero : ¬ diamondDAG.IsUnitFlow (0 : Arc DiamondHom → ℝ) := fun h0 ↦ by
    have hsink := h0.2 3; simp at hsink
  exact ⟨DiamondHom, inferInstance, inferInstance, diamondDAG, diamondLen, p₁, p₂, w, a₁, a₂,
    rfl, rfl, by simp [p₁, q₀₁, a₁], by simp [p₂, q₀₂, a₂], by simp [a₁, a₂], hp₁, hp₂,
    by linarith, diamondDAG.downPotential_root diamondLen, hd1, hd2, hd3,
    (diamondDAG.downPotential_sink_eq_upPotential_root diamondLen).symm.trans hd3, hu1, hu2,
    diamondDAG.upPotential_sink diamondLen, hm₁, hm₂, hw_flow,
    by simp [w, p₁, p₂, q₀₁, q₀₂, a₁], by simp [w, p₁, p₂, q₀₁, q₀₂, a₂], hdot, hzero⟩
end Witness

end Optimization.Bilevel
