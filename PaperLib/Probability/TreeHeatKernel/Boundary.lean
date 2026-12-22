module

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
public import PaperLib.Probability.ContactProcessPhaseTransition.TreeGeometry
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

/-!
# Geometry, Geodesic Rays, Boundary, Busemann Function, and Harmonic Measure on Regular Trees

This module develops metric, boundary, horocycle, and harmonic-measure foundations for homogeneous
$(q + 1)$-regular trees `T : SimpleGraph V` (`q ≥ 1`): canonical isomorphism and sphere cardinality,
geodesic rays and Gromov/Martin boundary $\Omega$, ray confluence and Busemann horocycle height
$h_\omega(x)$, and cylinder sets with the harmonic Borel probability measure $\nu_o$.

## Main declarations
* `SimpleGraph.exists_iso_regularTreeBranchGraph`, `SimpleGraph.card_treeSphere`.
* `SimpleGraph.GeodesicRay`, `SimpleGraph.GeodesicRayEquiv`, `SimpleGraph.geodesicRaySetoid`,
  `SimpleGraph.TreeBoundary`, `SimpleGraph.rayFrom`.
* `SimpleGraph.rayConfluence`, `SimpleGraph.treeBusemann`, `SimpleGraph.abs_treeBusemann_le`,
  `SimpleGraph.treeBusemann_eq_dist_sub`, `SimpleGraph.treeBusemann_cocycle`,
  `SimpleGraph.card_filter_neighborFinset_treeBusemann_eq_add_one`.
* `SimpleGraph.treeCylinder`, `SimpleGraph.harmonicMeasure`,
  `SimpleGraph.harmonicMeasure_treeCylinder_root`, `SimpleGraph.harmonicMeasure_treeCylinder`,
  `SimpleGraph.integral_treeBusemann_level_sum`.

## References

* Edagardo Álvarez, Marina Murillo-Arcila, Rodrigo Ponce, Juan C. Pozo, *Logarithmic Bramson
  correction for Fisher--KPP equations on homogeneous trees*, arXiv:2609.33805 (2026) (source
  licensed under CC BY 4.0).
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

@[expose] public section

namespace SimpleGraph

/-! ### 1. Canonical Tree Isomorphism and Sphere Cardinality -/

section CanonicalTreeIso

private lemma card_childrenFinset_of_isRegularOfDegree_ne {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) {o u : V} (hu : u ≠ o) :
    (hTree.childrenFinset o u).card = q := by
  classical
  have hdeg := (T.card_neighborFinset_eq_degree u).trans (hReg u)
  have hpar_not : hTree.treeParent o u ∉ hTree.childrenFinset o u := fun hc ↦
    (hTree.isChild_treeParent hu).ne <| hTree.isAncestor_antisymm
      (hTree.isChild_treeParent hu).isAncestor (hTree.mem_childrenFinset_iff.mp hc).isAncestor
  have hunion : T.neighborFinset u = insert (hTree.treeParent o u) (hTree.childrenFinset o u) := by
    ext w; simp only [mem_neighborFinset, Finset.mem_insert, hTree.mem_childrenFinset_iff]
    exact ⟨fun hadj ↦ ((hTree.adj_iff_isChild_or_isChild (o := o)).mp hadj).elim Or.inr
      fun hp ↦ Or.inl (hTree.isAncestor_treeParent_of_isChild hp).symm,
      fun h ↦ h.elim (fun h' ↦ h' ▸ (hTree.adj_treeParent hu).symm) IsTree.IsChild.adj⟩
  rw [hunion, Finset.card_insert_of_notMem hpar_not] at hdeg; omega

private lemma card_childrenFinset_root_of_isRegularOfDegree {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] {d : ℕ} (hTree : T.IsTree) (hReg : T.IsRegularOfDegree d)
    (o : V) : (hTree.childrenFinset o o).card = d := by
  have hch_eq : hTree.childrenFinset o o = T.neighborFinset o := by
    ext w; simp [hTree.mem_childrenFinset_iff, hTree.isChild_def]
  rw [hch_eq, T.card_neighborFinset_eq_degree, hReg o]

private noncomputable def treeChildEquiv {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (p : {u : V // u ≠ o}) :
    Fin q ≃ hTree.children o p.val :=
  (Finset.equivFinOfCardEq
      (card_childrenFinset_of_isRegularOfDegree_ne hTree hReg p.property)).symm.trans
    (Equiv.subtypeEquivRight fun _ ↦ hTree.mem_childrenFinset_iff)

private noncomputable def treeRootNeighborEquiv {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) : Fin (q + 1) ≃ hTree.children o o :=
  (Finset.equivFinOfCardEq (card_childrenFinset_root_of_isRegularOfDegree hTree hReg o)).symm.trans
    (Equiv.subtypeEquivRight fun _ ↦ hTree.mem_childrenFinset_iff)

private noncomputable def branchToTreeAux {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (j : Fin (q + 1)) :
    List (Fin q) → {u : V // u ≠ o}
  | [] => let w := treeRootNeighborEquiv hTree hReg o j; ⟨w.val, w.property.ne_root⟩
  | c :: l => let w := treeChildEquiv hTree hReg o (branchToTreeAux hTree hReg o j l) c
              ⟨w.val, w.property.ne_root⟩

private noncomputable def branchToTreeFun {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) : RegularTreeBranch q → V
  | .base => o
  | .branch j l => (branchToTreeAux hTree hReg o j l).val

private lemma branchToTreeAux_dist {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (j : Fin (q + 1)) (l : List (Fin q)) :
    T.dist o (branchToTreeAux hTree hReg o j l).val = l.length + 1 := by
  induction l with
  | nil => simpa [branchToTreeAux] using
      (hTree.isChild_iff_adj_and_dist_eq.mp (treeRootNeighborEquiv hTree hReg o j).property).2
  | cons c l ih =>
    let prev := branchToTreeAux hTree hReg o j l
    simpa [branchToTreeAux, prev, ih] using
      (hTree.isChild_iff_adj_and_dist_eq.mp (treeChildEquiv hTree hReg o prev c).property).2

private lemma branchToTreeFun_parent_iff {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (a u : RegularTreeBranch q)
    (h : a.parent = some u) :
    hTree.IsChild o (branchToTreeFun hTree hReg o u) (branchToTreeFun hTree hReg o a) := by
  cases a with
  | base => cases h
  | branch j l =>
    cases l with
    | nil =>
      obtain rfl : .base = u := Option.some.inj h
      exact (treeRootNeighborEquiv hTree hReg o j).property
    | cons c l =>
      obtain rfl : .branch j l = u := Option.some.inj h
      exact (treeChildEquiv hTree hReg o (branchToTreeAux hTree hReg o j l) c).property

private lemma branchToTreeFun_bijective {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) :
    Function.Bijective (branchToTreeFun hTree hReg o) := by
  constructor
  · intro u₁ u₂ heq
    have hdepth : ∀ w : RegularTreeBranch q, T.dist o (branchToTreeFun hTree hReg o w) = w.depth :=
      fun w ↦ by cases w with | base => simp [branchToTreeFun] | branch _ _ =>
        exact branchToTreeAux_dist ..
    suffices ∀ n : ℕ, ∀ a₁ a₂ : RegularTreeBranch q, a₁.depth = n → a₂.depth = n →
        branchToTreeFun hTree hReg o a₁ = branchToTreeFun hTree hReg o a₂ → a₁ = a₂ from
      this u₁.depth u₁ u₂ rfl (by rw [← hdepth u₁, ← hdepth u₂, heq]) heq
    intro n; induction n with
    | zero => rintro (_ | _) (_ | _) h1 h2 _ <;> first | rfl | simp at h1 h2
    | succ n ih =>
      rintro (_ | ⟨j₁, l₁⟩) (_ | ⟨j₂, l₂⟩) h1 h2 heq'
      · simp at h1
      · simp at h1
      · simp at h2
      · cases l₁ <;> cases l₂
        · rw [(treeRootNeighborEquiv hTree hReg o).injective (Subtype.ext heq')]
        · simp at h1 h2; omega
        · simp at h1 h2; omega
        · rename_i c₁ t₁ c₂ t₂
          have hc₁ := branchToTreeFun_parent_iff hTree hReg o
            (.branch j₁ (c₁ :: t₁)) (.branch j₁ t₁) rfl
          have hc₂ := branchToTreeFun_parent_iff hTree hReg o
            (.branch j₂ (c₂ :: t₂)) (.branch j₂ t₂) rfl
          rw [heq'] at hc₁
          obtain ⟨rfl, rfl⟩ := RegularTreeBranch.branch.inj <|
            ih _ _ (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega) (hc₁.unique_parent hc₂)
          let prev := branchToTreeAux hTree hReg o j₁ t₁
          rw [(treeChildEquiv hTree hReg o prev).injective (Subtype.ext heq')]
  · intro x
    suffices ∀ n : ℕ, ∀ y : V, T.dist o y = n → ∃ u, branchToTreeFun hTree hReg o u = y from
      this (T.dist o x) x rfl
    intro n; induction n with
    | zero => exact fun y hy ↦ ⟨.base, hTree.connected.dist_eq_zero_iff.mp hy⟩
    | succ n ih =>
      intro y hy
      have hyo : y ≠ o := fun h ↦ by rw [h, dist_self] at hy; omega
      have hp_child : hTree.IsChild o (hTree.treeParent o y) y := hTree.isChild_treeParent hyo
      obtain ⟨u, hu⟩ := ih (hTree.treeParent o y)
        (by have := (hTree.isChild_iff_adj_and_dist_eq.mp hp_child).2; omega)
      cases u with
      | base =>
        have hc0 : hTree.IsChild o o y := by dsimp [branchToTreeFun] at hu; rwa [← hu] at hp_child
        let j := (treeRootNeighborEquiv hTree hReg o).symm ⟨y, hc0⟩
        exact ⟨.branch j [], by change (treeRootNeighborEquiv hTree hReg o j).val = y; simp [j]⟩
      | branch j l =>
        have hc' : hTree.IsChild o (branchToTreeAux hTree hReg o j l).val y := by
          dsimp [branchToTreeFun] at hu; rwa [hu]
        let c := (treeChildEquiv hTree hReg o (branchToTreeAux hTree hReg o j l)).symm ⟨y, hc'⟩
        exact ⟨.branch j (c :: l), by change (treeChildEquiv hTree hReg o _ c).val = y; simp [c]⟩

private lemma isChild_branchToTreeFun_iff {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (u v : RegularTreeBranch q) :
    hTree.IsChild o (branchToTreeFun hTree hReg o u) (branchToTreeFun hTree hReg o v) ↔
      v.parent = some u := by
  refine ⟨fun hc ↦ ?_, branchToTreeFun_parent_iff hTree hReg o v u⟩
  cases v with
  | base => exact (hc.ne_root rfl).elim
  | branch j l =>
    cases l with
    | nil =>
      have hc' := branchToTreeFun_parent_iff hTree hReg o (.branch j []) .base rfl
      simpa [eq_comm] using (branchToTreeFun_bijective hTree hReg o).1 (hc.unique_parent hc')
    | cons c l =>
      have hc' := branchToTreeFun_parent_iff hTree hReg o (.branch j (c :: l)) (.branch j l) rfl
      simpa [eq_comm] using (branchToTreeFun_bijective hTree hReg o).1 (hc.unique_parent hc')

/-- Every locally finite $(q + 1)$-regular tree `(T, o)` is graph-isomorphic to
`SimpleGraph.regularTreeBranchGraph q` via an isomorphism sending `.base` to `o`. -/
theorem exists_iso_regularTreeBranchGraph {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) :
    ∃ φ : SimpleGraph.regularTreeBranchGraph q ≃g T, φ .base = o := by
  refine ⟨{ toEquiv := Equiv.ofBijective _ (branchToTreeFun_bijective hTree hReg o)
            map_rel_iff' := fun {u v} ↦ ?_ }, rfl⟩
  change T.Adj (branchToTreeFun hTree hReg o u) (branchToTreeFun hTree hReg o v) ↔ _
  rw [hTree.adj_iff_isChild_or_isChild (o := o), regularTreeBranchGraph_adj,
    isChild_branchToTreeFun_iff, isChild_branchToTreeFun_iff]

/-- Exact cardinality of the sphere `hTree.levelFinset o n` in a $(q + 1)$-regular tree `T`. -/
theorem card_treeSphere {V : Type*} (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)]
    {q : ℕ} (hTree : T.IsTree) (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (n : ℕ) :
    (hTree.levelFinset o n).card = if n = 0 then 1 else (q + 1) * q ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      rw [hTree.card_levelFinset_succ, hTree.levelFinset_zero, Finset.sum_singleton,
        card_childrenFinset_root_of_isRegularOfDegree hTree hReg o]; simp
    | succ m =>
      rw [hTree.card_levelFinset_succ, Finset.sum_congr rfl fun w hw ↦
        card_childrenFinset_of_isRegularOfDegree_ne hTree hReg fun h ↦ by
          have hd := hTree.mem_levelFinset_iff.mp hw; rw [h, dist_self] at hd; omega]
      simp [ih, pow_succ, mul_assoc]

/-- Finite-carrier sphere cardinality formula when `[Fintype V]` holds (`q = 0` gives `K₂`). -/
theorem card_filter_univ_dist_eq {V : Type*} [Fintype V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (n : ℕ)
    [DecidablePred fun x : V ↦ T.dist o x = n] :
    (Finset.univ.filter fun x : V ↦ T.dist o x = n).card =
      if n = 0 then 1 else (q + 1) * q ^ (n - 1) := by
  classical
  have heq : (Finset.univ.filter fun x : V ↦ T.dist o x = n) = hTree.levelFinset o n := by
    ext x; simp
  rw [heq, card_treeSphere T hTree hReg o n]

end CanonicalTreeIso

/-! ### 2. Geodesic Rays, Equivalence, and the Boundary $\Omega$ -/

section GeodesicRaysAndBoundary

/-- An infinite geodesic ray in a simple graph `T`, parameterized at unit speed by `ℕ`. -/
@[ext]
structure GeodesicRay {V : Type*} (T : SimpleGraph V) where
  /-- Underlying sequence of vertices along the geodesic ray. -/
  toFun : ℕ → V
  /-- Exact unit-speed distance law `T.dist (toFun m) (toFun n) = n - m` for all `m ≤ n`. -/
  dist_eq' : ∀ m n : ℕ, m ≤ n → T.dist (toFun m) (toFun n) = n - m

/-- Function coercion evaluating a geodesic ray at step `n : ℕ`. -/
instance instCoeFunGeodesicRay {V : Type*} (T : SimpleGraph V) :
    CoeFun (GeodesicRay T) (fun _ ↦ ℕ → V) := ⟨GeodesicRay.toFun⟩

/-- Distance between `r m` and `r n` for `m ≤ n` along a geodesic ray equals `n - m`. -/
theorem GeodesicRay.dist_eq_of_le {V : Type*} {T : SimpleGraph V} (r : GeodesicRay T)
    {m n : ℕ} (hmn : m ≤ n) : T.dist (r m) (r n) = n - m := r.dist_eq' m n hmn

/-- Distance between `r m` and `r n` along a geodesic ray equals `((m : ℤ) - n).natAbs`. -/
@[simp, grind =]
theorem GeodesicRay.dist_eq {V : Type*} {T : SimpleGraph V} (r : GeodesicRay T) (m n : ℕ) :
    T.dist (r m) (r n) = ((m : ℤ) - (n : ℤ)).natAbs := by
  rcases le_total m n with hmn | hnm
  · rw [r.dist_eq_of_le hmn]; omega
  · rw [T.dist_comm, r.dist_eq_of_le hnm]; omega

/-- Consecutive vertices along a geodesic ray are adjacent. -/
@[simp]
theorem GeodesicRay.adj {V : Type*} {T : SimpleGraph V} (r : GeodesicRay T) (n : ℕ) :
    T.Adj (r n) (r (n + 1)) := by
  rw [← T.dist_eq_one_iff_adj, r.dist_eq_of_le (Nat.le_succ n)]; omega

/-- Every geodesic ray is injective. -/
theorem GeodesicRay.injective {V : Type*} {T : SimpleGraph V} (r : GeodesicRay T) :
    Function.Injective r := fun m n hmn ↦ by
  have hd : T.dist (r m) (r n) = 0 := by rw [hmn, T.dist_self]
  rw [r.dist_eq] at hd; omega

/-- Shifting a geodesic ray forward by `k` steps produces a geodesic ray. -/
def GeodesicRay.shift {V : Type*} {T : SimpleGraph V} (r : GeodesicRay T) (k : ℕ) :
    GeodesicRay T where
  toFun n := r (k + n)
  dist_eq' m n hmn := by rw [r.dist_eq_of_le (Nat.add_le_add_left hmn k)]; omega

/-- Definitional unfolding of `GeodesicRay.shift`. -/
theorem GeodesicRay.shift_def {V : Type*} {T : SimpleGraph V} (r : GeodesicRay T) (k : ℕ) :
    (r.shift k : ℕ → V) = fun n ↦ r (k + n) := rfl

@[simp, grind =]
theorem GeodesicRay.shift_apply {V : Type*} {T : SimpleGraph V} (r : GeodesicRay T) (k n : ℕ) :
    r.shift k n = r (k + n) := rfl

/-- Transporting a geodesic ray along a graph isomorphism `φ : T ≃g T'`. -/
def GeodesicRay.map {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (φ : T ≃g T') (r : GeodesicRay T) : GeodesicRay T' where
  toFun n := φ (r n)
  dist_eq' m n hmn := by rw [φ.dist_eq, r.dist_eq_of_le hmn]

/-- Definitional unfolding of `GeodesicRay.map`. -/
theorem GeodesicRay.map_def {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (φ : T ≃g T') (r : GeodesicRay T) : (r.map φ : ℕ → W) = fun n ↦ φ (r n) := rfl

@[simp, grind =]
theorem GeodesicRay.map_apply {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (φ : T ≃g T') (r : GeodesicRay T) (n : ℕ) : r.map φ n = φ (r n) := rfl

/-- Equivalence of geodesic rays in `T` by bounded Hausdorff/pointwise graph distance. -/
def GeodesicRayEquiv {V : Type*} {T : SimpleGraph V} (r₁ r₂ : GeodesicRay T) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, T.dist (r₁ n) (r₂ n) ≤ C

/-- Definitional unfolding of `SimpleGraph.GeodesicRayEquiv`. -/
theorem geodesicRayEquiv_def {V : Type*} {T : SimpleGraph V} (r₁ r₂ : GeodesicRay T) :
    GeodesicRayEquiv r₁ r₂ ↔ ∃ C : ℕ, ∀ n : ℕ, T.dist (r₁ n) (r₂ n) ≤ C := Iff.rfl

/-- Reflexivity of `GeodesicRayEquiv`. -/
theorem GeodesicRayEquiv.refl {V : Type*} {T : SimpleGraph V} (r : GeodesicRay T) :
    GeodesicRayEquiv r r := ⟨0, fun _ ↦ by simp⟩

/-- Symmetry of `GeodesicRayEquiv`. -/
theorem GeodesicRayEquiv.symm {V : Type*} {T : SimpleGraph V} {r₁ r₂ : GeodesicRay T}
    (h : GeodesicRayEquiv r₁ r₂) : GeodesicRayEquiv r₂ r₁ :=
  let ⟨C, hC⟩ := h; ⟨C, fun n ↦ by rw [T.dist_comm]; exact hC n⟩

/-- Transitivity of `GeodesicRayEquiv` on connected graphs. -/
theorem GeodesicRayEquiv.trans {V : Type*} {T : SimpleGraph V} (hconn : T.Connected)
    {r₁ r₂ r₃ : GeodesicRay T} (h₁₂ : GeodesicRayEquiv r₁ r₂) (h₂₃ : GeodesicRayEquiv r₂ r₃) :
    GeodesicRayEquiv r₁ r₃ := let ⟨C₁, hC₁⟩ := h₁₂; let ⟨C₂, hC₂⟩ := h₂₃
  ⟨C₁ + C₂, fun n ↦ hconn.dist_triangle.trans (Nat.add_le_add (hC₁ n) (hC₂ n))⟩

/-- Equivalence relation `GeodesicRayEquiv` on `GeodesicRay T` when `T` is connected
(and equality when disconnected). -/
instance geodesicRaySetoid {V : Type*} (T : SimpleGraph V) : Setoid (GeodesicRay T) where
  r r₁ r₂ := (T.Connected ∧ GeodesicRayEquiv r₁ r₂) ∨ r₁ = r₂
  iseqv := {
    refl := fun _ ↦ Or.inr rfl
    symm := by rintro _ _ (⟨hc, h⟩ | rfl); exacts [Or.inl ⟨hc, h.symm⟩, Or.inr rfl]
    trans := by
      rintro _ _ _ (⟨hc, h₁₂⟩ | rfl) (⟨_, h₂₃⟩ | rfl)
      exacts [Or.inl ⟨hc, h₁₂.trans hc h₂₃⟩, Or.inl ⟨hc, h₁₂⟩, Or.inl ⟨‹_›, ‹_›⟩, Or.inr rfl] }

/-- Definitional unfolding of `SimpleGraph.geodesicRaySetoid`. -/
theorem geodesicRaySetoid_def {V : Type*} (T : SimpleGraph V) (r₁ r₂ : GeodesicRay T) :
    (geodesicRaySetoid T).r r₁ r₂ ↔ (T.Connected ∧ GeodesicRayEquiv r₁ r₂) ∨ r₁ = r₂ := Iff.rfl

/-- On any connected graph `T`, `(geodesicRaySetoid T).r` coincides with `GeodesicRayEquiv`. -/
@[simp]
theorem geodesicRaySetoid_rel_iff_of_connected {V : Type*} {T : SimpleGraph V} (hconn : T.Connected)
    {r₁ r₂ : GeodesicRay T} : (geodesicRaySetoid T).r r₁ r₂ ↔ GeodesicRayEquiv r₁ r₂ :=
  ⟨fun h ↦ h.elim And.right (fun heq ↦ heq ▸ GeodesicRayEquiv.refl r₁), fun h ↦ Or.inl ⟨hconn, h⟩⟩

/-- The Gromov/visual boundary $\Omega$ of `T` as the quotient
`GeodesicRay T / geodesicRaySetoid T`. -/
def TreeBoundary {V : Type*} (T : SimpleGraph V) : Type _ := Quotient (geodesicRaySetoid T)

/-- Definitional unfolding of `SimpleGraph.TreeBoundary`. -/
theorem treeBoundary_def {V : Type*} (T : SimpleGraph V) :
    TreeBoundary T = Quotient (geodesicRaySetoid T) := rfl

/-- Converting a rooted downray `hTree.IsDownrayFrom o v r` into a `GeodesicRay T`. -/
def IsTree.IsDownrayFrom.toGeodesicRay {V : Type*} {T : SimpleGraph V} {hTree : T.IsTree}
    {o v : V} {r : ℕ → V} (hr : hTree.IsDownrayFrom o v r) : GeodesicRay T where
  toFun := r
  dist_eq' m n _ := by rw [hr.dist_eq m n]; omega

/-- Definitional unfolding of `IsTree.IsDownrayFrom.toGeodesicRay`. -/
theorem IsTree.IsDownrayFrom.toGeodesicRay_def {V : Type*} {T : SimpleGraph V} {hTree : T.IsTree}
    {o v : V} {r : ℕ → V} (hr : hTree.IsDownrayFrom o v r) :
    (hr.toGeodesicRay : ℕ → V) = r := rfl

@[simp, grind =]
theorem IsTree.IsDownrayFrom.toGeodesicRay_apply {V : Type*} {T : SimpleGraph V} {hTree : T.IsTree}
    {o v : V} {r : ℕ → V} (hr : hTree.IsDownrayFrom o v r) (n : ℕ) :
    hr.toGeodesicRay n = r n := rfl

/-- Every geodesic ray starting at `o` in a tree `T` is a rooted downray from `o`. -/
theorem GeodesicRay.isDownray_of_zero_eq {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {o : V} {r : GeodesicRay T} (h0 : r 0 = o) : hTree.IsDownray o r := by
  refine ⟨h0, fun n ↦ hTree.isChild_iff_adj_and_dist_eq.mpr ⟨r.adj n, ?_⟩⟩
  rw [← h0, r.dist_eq_of_le (Nat.zero_le (n + 1)), r.dist_eq_of_le (Nat.zero_le n)]; omega

/-- Every geodesic ray in a tree eventually moves strictly away from any root `o`. -/
theorem GeodesicRay.exists_shift_isDownrayFrom {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    (o : V) (r : GeodesicRay T) : ∃ N : ℕ, hTree.IsDownrayFrom o (r N) (r.shift N) := by
  classical
  let s : Finset ℕ := (Finset.range (T.dist o (r 0) + 1)).filter fun k ↦
    T.dist o (r k) + k = T.dist o (r 0)
  obtain ⟨N, hNs, hmax⟩ := Finset.exists_max_image s id ⟨0, by simp [s]⟩
  have hN_eq : T.dist o (r N) + N = T.dist o (r 0) := (Finset.mem_filter.mp hNs).2
  have hstep : ∀ m : ℕ, T.dist o (r (N + m)) = T.dist o (r N) + m ∧
      (0 < m → hTree.IsChild o (r (N + (m - 1))) (r (N + m))) := fun m ↦ by
    induction m with
    | zero => exact ⟨by simp, fun h ↦ (Nat.lt_irrefl 0 h).elim⟩
    | succ m ih =>
      have hadj : T.Adj (r (N + m)) (r (N + (m + 1))) := by
        simpa [Nat.add_assoc] using r.adj (N + m)
      rcases (hTree.adj_iff_isChild_or_isChild (o := o)).mp hadj with hc | hp
      · exact ⟨by rw [(hTree.isChild_iff_adj_and_dist_eq.mp hc).2, ih.1, Nat.add_assoc],
          fun _ ↦ by simpa using hc⟩
      · exfalso
        have hpar := (hTree.isChild_iff_adj_and_dist_eq.mp hp).2
        cases m with
        | zero =>
          simp only [Nat.add_zero, Nat.zero_add] at hpar
          have hle := hmax (N + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by omega⟩)
          simp only [id_eq] at hle; omega
        | succ k =>
          have hinj := r.injective (hp.unique_parent (by simpa using ih.2 (Nat.succ_pos k)))
          omega
  exact ⟨N, rfl, fun m ↦ by simpa [Nat.add_assoc] using (hstep (m + 1)).2 (Nat.succ_pos m)⟩

private theorem exists_geodesicRay_zero_eq_and_shift {V : Type*} {T : SimpleGraph V}
    (hTree : T.IsTree) (o : V) (r : GeodesicRay T) :
    ∃ (r₀ : GeodesicRay T) (N d : ℕ), r₀ 0 = o ∧ GeodesicRayEquiv r r₀ ∧
      ∀ n : ℕ, d < n → r₀ n = r (N + (n - d)) := by
  obtain ⟨N, hdown⟩ := r.exists_shift_isDownrayFrom hTree o
  let d := T.dist o (r N)
  let r₀ : GeodesicRay T := hdown.prepend_uniquePath.toGeodesicRay
  have htail : ∀ n : ℕ, d < n → r₀ n = r (N + (n - d)) := fun n hn ↦ by
    simp [r₀, d, IsTree.IsDownrayFrom.toGeodesicRay, not_le.mpr hn]
  refine ⟨r₀, N, d, by simp [r₀], ⟨N + 2 * d + T.dist o (r 0), fun n ↦ ?_⟩, htail⟩
  by_cases hn : n ≤ d
  · have hd0 : T.dist o (r₀ n) = n := by simpa [r₀] using hdown.prepend_uniquePath.dist_root n
    have htri₁ := hTree.connected.dist_triangle (u := r n) (v := o) (w := r₀ n)
    have htri₂ := hTree.connected.dist_triangle (u := r n) (v := r 0) (w := o)
    rw [T.dist_comm (u := r n) (v := r 0), r.dist_eq_of_le (Nat.zero_le n), Nat.sub_zero,
      T.dist_comm (u := r 0) (v := o)] at htri₂; omega
  · rw [htail n (not_le.mp hn), r.dist_eq]; omega

/-- In a tree `T`, two equivalent geodesic rays starting at the same vertex `o` are identical. -/
theorem GeodesicRay.eq_of_zero_eq_of_geodesicRayEquiv {V : Type*} {T : SimpleGraph V}
    (hTree : T.IsTree) {o : V} {r₁ r₂ : GeodesicRay T} (h₁ : r₁ 0 = o) (h₂ : r₂ 0 = o)
    (heq : GeodesicRayEquiv r₁ r₂) : r₁ = r₂ := by
  rcases heq with ⟨C, hC⟩
  have hd₁ := r₁.isDownray_of_zero_eq hTree h₁
  have hd₂ := r₂.isDownray_of_zero_eq hTree h₂
  ext n; let M := n + C + 1; let c := hTree.confluent o (r₁ M) (r₂ M)
  have hmetric := hTree.dist_add_two_mul_dist_confluent o (r₁ M) (r₂ M)
  have hr₁M : T.dist o (r₁ M) = M := by simpa using hd₁.dist_root M
  have hr₂M : T.dist o (r₂ M) = M := by simpa using hd₂.dist_root M
  have hCM := hC M
  have hc_dist : n ≤ T.dist o c := by change n ≤ T.dist o (hTree.confluent o (r₁ M) (r₂ M)); omega
  have hn_c₁ : hTree.IsAncestor o (r₁ n) c :=
    hTree.isAncestor_of_isAncestor_of_dist_le (hd₁.isAncestor_of_le (by omega : n ≤ M))
      (hTree.confluent_isAncestor_left o (r₁ M) (r₂ M)) (by simpa [hd₁.dist_root n] using hc_dist)
  exact hd₂.unique_at_dist (by omega : n ≤ M)
    (hTree.isAncestor_trans hn_c₁ (hTree.confluent_isAncestor_right o (r₁ M) (r₂ M)))
    (by simp [hd₁.dist_root n])

/-- Every boundary class `ω : TreeBoundary T` of a tree `T` contains a unique ray from `o`. -/
theorem existsUnique_geodesicRay_from {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    (o : V) (ω : TreeBoundary T) :
    ∃! r : GeodesicRay T, r 0 = o ∧ Quotient.mk (geodesicRaySetoid T) r = ω := by
  refine Quotient.inductionOn ω fun r ↦ ?_
  obtain ⟨r₀, _, _, h0, heqv, -⟩ := exists_geodesicRay_zero_eq_and_shift hTree o r
  have hmk : Quotient.mk (geodesicRaySetoid T) r₀ = Quotient.mk (geodesicRaySetoid T) r :=
    Quotient.sound ((geodesicRaySetoid_rel_iff_of_connected hTree.connected).mpr heqv.symm)
  exact ⟨r₀, ⟨h0, hmk⟩, fun r' ⟨h0', hmk'⟩ ↦ GeodesicRay.eq_of_zero_eq_of_geodesicRayEquiv hTree
    h0' h0 <| (geodesicRaySetoid_rel_iff_of_connected hTree.connected).mp
      (Quotient.exact (hmk'.trans hmk.symm))⟩

/-- In a tree `T`, two geodesic rays are `GeodesicRayEquiv` iff they eventually coincide
up to a shift. -/
theorem geodesicRayEquiv_iff_exists_shift_eq {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {r₁ r₂ : GeodesicRay T} :
    GeodesicRayEquiv r₁ r₂ ↔ ∃ m n : ℕ, ∀ j : ℕ, r₁ (m + j) = r₂ (n + j) := by
  constructor
  · intro heqv
    obtain ⟨g₁, N₁, d₁, hg₁0, h1eqv, htail₁⟩ := exists_geodesicRay_zero_eq_and_shift hTree (r₁ 0) r₁
    obtain ⟨g₂, N₂, d₂, hg₂0, h2eqv, htail₂⟩ := exists_geodesicRay_zero_eq_and_shift hTree (r₁ 0) r₂
    have hg12 := GeodesicRay.eq_of_zero_eq_of_geodesicRayEquiv hTree hg₁0 hg₂0
      (h1eqv.symm.trans hTree.connected (heqv.trans hTree.connected h2eqv))
    let K := max d₁ d₂ + 1
    refine ⟨N₁ + (K - d₁), N₂ + (K - d₂), fun j ↦ ?_⟩
    have heval := congrArg (fun g : GeodesicRay T ↦ g (K + j)) hg12
    rw [htail₁ (K + j) (by omega), htail₂ (K + j) (by omega)] at heval
    rwa [show N₁ + (K + j - d₁) = N₁ + (K - d₁) + j by omega,
      show N₂ + (K + j - d₂) = N₂ + (K - d₂) + j by omega] at heval
  · rintro ⟨m, n, hshift⟩
    refine ⟨m + n + T.dist (r₁ m) (r₂ n), fun k ↦ ?_⟩
    by_cases hk : m ≤ k
    · have heq := hshift (k - m); rw [Nat.add_sub_of_le hk] at heq; rw [heq, r₂.dist_eq]; omega
    · have ht₁ := hTree.connected.dist_triangle (u := r₁ k) (v := r₁ m) (w := r₂ k)
      have ht₂ := hTree.connected.dist_triangle (u := r₁ m) (v := r₂ n) (w := r₂ k)
      rw [r₁.dist_eq_of_le (by omega)] at ht₁; rw [r₂.dist_eq] at ht₂; omega

/-- Representative geodesic ray starting at `o` in the boundary class `ω : TreeBoundary T`
(falling back to `ω.out` when no geodesic ray starting at `o` lies in `ω`). -/
noncomputable def rayFrom {V : Type*} (T : SimpleGraph V) (o : V) (ω : TreeBoundary T) :
    GeodesicRay T :=
  @dite _ (∃ r : GeodesicRay T, r 0 = o ∧ Quotient.mk (geodesicRaySetoid T) r = ω)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ ω.out)

/-- Definitional unfolding of `SimpleGraph.rayFrom`. -/
theorem rayFrom_def {V : Type*} (T : SimpleGraph V) (o : V) (ω : TreeBoundary T) :
    rayFrom T o ω =
      @dite _ (∃ r : GeodesicRay T, r 0 = o ∧ Quotient.mk (geodesicRaySetoid T) r = ω)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ ω.out) := rfl

/-- In a tree `T`, `rayFrom T o ω` starts at `o`. -/
@[simp, grind =]
theorem rayFrom_zero {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) (o : V)
    (ω : TreeBoundary T) : rayFrom T o ω 0 = o := by
  obtain ⟨r, hr, -⟩ := existsUnique_geodesicRay_from hTree o ω
  have hex : ∃ r : GeodesicRay T, r 0 = o ∧ Quotient.mk (geodesicRaySetoid T) r = ω := ⟨r, hr⟩
  rw [rayFrom_def]; simp only [hex, ↓reduceDIte]; exact (Classical.choose_spec hex).1

/-- `rayFrom T o ω` represents the boundary class `ω`. -/
@[simp, grind =]
theorem quotient_mk_rayFrom {V : Type*} (T : SimpleGraph V) (o : V) (ω : TreeBoundary T) :
    Quotient.mk (geodesicRaySetoid T) (rayFrom T o ω) = ω := by
  rw [rayFrom_def]; split_ifs with hex
  exacts [(Classical.choose_spec hex).2, Quotient.out_eq ω]

/-- Any geodesic ray `r` in a tree `T` with `r 0 = o` and `⟦r⟧ = ω` equals `rayFrom T o ω`. -/
theorem rayFrom_unique {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) {o : V}
    {ω : TreeBoundary T} {r : GeodesicRay T} (h0 : r 0 = o)
    (hmk : Quotient.mk (geodesicRaySetoid T) r = ω) : r = rayFrom T o ω :=
  GeodesicRay.eq_of_zero_eq_of_geodesicRayEquiv hTree h0 (rayFrom_zero hTree o ω)
    ((geodesicRaySetoid_rel_iff_of_connected hTree.connected).mp
      (Quotient.exact (hmk.trans (quotient_mk_rayFrom T o ω).symm)))

@[simp]
theorem rayFrom_quotient_mk_of_zero_eq {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {o : V} {r : GeodesicRay T} (h0 : r 0 = o) :
    rayFrom T o (Quotient.mk (geodesicRaySetoid T) r) = r := (rayFrom_unique hTree h0 rfl).symm

/-- Distance from `o` to `rayFrom T o ω n` in a tree `T` equals `n`. -/
@[simp, grind =]
theorem dist_rayFrom {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) (o : V)
    (ω : TreeBoundary T) (n : ℕ) : T.dist o (rayFrom T o ω n) = n := by
  have h := (rayFrom T o ω).dist_eq_of_le (Nat.zero_le n)
  rwa [rayFrom_zero hTree o ω, Nat.sub_zero] at h

/-- `rayFrom T o ω` is a rooted downray from `o` in `(T, o)`. -/
theorem isDownray_rayFrom {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) (o : V)
    (ω : TreeBoundary T) : hTree.IsDownray o (rayFrom T o ω) :=
  (rayFrom T o ω).isDownray_of_zero_eq hTree (rayFrom_zero hTree o ω)

/-- Graph isomorphism `φ : T ≃g T'` preserves graph connectedness. -/
theorem Connected.map_iso {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (φ : T ≃g T') (hc : T.Connected) : T'.Connected :=
  { preconnected := fun u v ↦ let ⟨p⟩ := hc (φ.symm u) (φ.symm v)
      ⟨(p.map φ.toHom).copy (φ.apply_symm_apply u) (φ.apply_symm_apply v)⟩
    nonempty := hc.nonempty.map φ }

/-- Graph isomorphism `φ : T ≃g T'` induces a bijection `TreeBoundary T ≃ TreeBoundary T'`. -/
def TreeBoundary.map {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (φ : T ≃g T') : TreeBoundary T ≃ TreeBoundary T' where
  toFun := Quotient.map (GeodesicRay.map φ) fun _ _ h ↦ by
    rcases h with ⟨hc, C, hC⟩ | rfl
    exacts [Or.inl ⟨hc.map_iso φ, C, fun n ↦ by simpa [φ.dist_eq] using hC n⟩, Or.inr rfl]
  invFun := Quotient.map (GeodesicRay.map φ.symm) fun _ _ h ↦ by
    rcases h with ⟨hc, C, hC⟩ | rfl
    exacts [Or.inl ⟨hc.map_iso φ.symm, C, fun n ↦ by simpa [φ.symm.dist_eq] using hC n⟩, Or.inr rfl]
  left_inv := Quotient.ind fun _ ↦ Quotient.sound <| Or.inr <| by ext n; simp
  right_inv := Quotient.ind fun _ ↦ Quotient.sound <| Or.inr <| by ext n; simp

/-- Definitional characterization of `TreeBoundary.map` on quotient representatives. -/
theorem TreeBoundary.map_def {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (φ : T ≃g T') (ω : TreeBoundary T) :
    TreeBoundary.map φ ω = Quotient.liftOn ω
      (fun r ↦ Quotient.mk (geodesicRaySetoid T') (r.map φ))
      (fun _ _ h ↦ Quotient.sound <| Or.elim h
        (fun ⟨hc, C, hC⟩ ↦ Or.inl ⟨hc.map_iso φ, C, fun n ↦ by simpa [φ.dist_eq] using hC n⟩)
        fun hr ↦ Or.inr (congrArg _ hr)) := rfl

@[simp, grind =]
theorem TreeBoundary.map_mk {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (φ : T ≃g T') (r : GeodesicRay T) :
    TreeBoundary.map φ (Quotient.mk (geodesicRaySetoid T) r) =
      Quotient.mk (geodesicRaySetoid T') (r.map φ) := rfl

@[simp, grind =]
theorem TreeBoundary.map_symm_apply {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (φ : T ≃g T') (ω : TreeBoundary T') :
    (TreeBoundary.map φ).symm ω = TreeBoundary.map φ.symm ω := rfl

/-- `rayFrom` commutes with graph isomorphisms. -/
theorem rayFrom_map {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (hTree' : T'.IsTree) (φ : T ≃g T') (o : V) (ω : TreeBoundary T) :
    rayFrom T' (φ o) (TreeBoundary.map φ ω) = (rayFrom T o ω).map φ := by
  have hTree : T.IsTree := ⟨hTree'.connected.map_iso φ.symm,
    fun _ c hc ↦ hTree'.isAcyclic (c.map φ.toHom) (hc.map φ.injective)⟩
  exact (rayFrom_unique hTree' (by simp [rayFrom_zero hTree])
    (by rw [← TreeBoundary.map_mk, quotient_mk_rayFrom])).symm

end GeodesicRaysAndBoundary

/-! ### 3. Confluence and Busemann Horocycle Height $h_\omega(x)$ -/

section ConfluenceAndBusemann

/-- Geodesic confluence depth between `rayFrom T o ω` and `x : V`. -/
noncomputable def rayConfluence {V : Type*} (T : SimpleGraph V) (o : V) (ω : TreeBoundary T)
    (x : V) : ℕ :=
  sSup {k : ℕ | k ≤ T.dist o x ∧ T.dist o x = k + T.dist (rayFrom T o ω k) x}

/-- Definitional unfolding of `SimpleGraph.rayConfluence`. -/
theorem rayConfluence_def {V : Type*} (T : SimpleGraph V) (o : V) (ω : TreeBoundary T) (x : V) :
    rayConfluence T o ω x =
      sSup {k : ℕ | k ≤ T.dist o x ∧ T.dist o x = k + T.dist (rayFrom T o ω k) x} := rfl

/-- Busemann horocycle height $h_\omega(x) = 2 \, \mathrm{conf}_o(\omega, x) - d(o, x)$ on `T`. -/
noncomputable def treeBusemann {V : Type*} (T : SimpleGraph V) (o : V) (ω : TreeBoundary T)
    (x : V) : ℤ :=
  2 * (rayConfluence T o ω x : ℤ) - (T.dist o x : ℤ)

/-- Definitional unfolding of `SimpleGraph.treeBusemann`. -/
theorem treeBusemann_def {V : Type*} (T : SimpleGraph V) (o : V) (ω : TreeBoundary T) (x : V) :
    treeBusemann T o ω x = 2 * (rayConfluence T o ω x : ℤ) - (T.dist o x : ℤ) := rfl

private lemma bddAbove_rayConfluenceSet {V : Type*} (T : SimpleGraph V) (o : V)
    (ω : TreeBoundary T) (x : V) :
    BddAbove {k : ℕ | k ≤ T.dist o x ∧ T.dist o x = k + T.dist (rayFrom T o ω k) x} :=
  ⟨T.dist o x, fun _ hk ↦ hk.1⟩

/-- `rayConfluence T o ω x` never exceeds `T.dist o x`. -/
theorem rayConfluence_le_dist {V : Type*} (T : SimpleGraph V) (o : V) (ω : TreeBoundary T)
    (x : V) : rayConfluence T o ω x ≤ T.dist o x := by
  rw [rayConfluence_def]
  by_cases hne : {k : ℕ | k ≤ T.dist o x ∧ T.dist o x = k + T.dist (rayFrom T o ω k) x}.Nonempty
  · exact csSup_le hne fun _ hk ↦ hk.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]; exact Nat.zero_le _

/-- In a tree `T`, `rayConfluence T o ω x` attains the geodesic-splitting identity. -/
theorem mem_rayConfluence {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) (o : V)
    (ω : TreeBoundary T) (x : V) :
    T.dist o x = rayConfluence T o ω x + T.dist (rayFrom T o ω (rayConfluence T o ω x)) x :=
  (Nat.sSup_mem ⟨0, by simp [rayFrom_zero hTree o ω]⟩ (bddAbove_rayConfluenceSet T o ω x)).2

/-- `k ≤ rayConfluence T o ω x` iff `rayFrom T o ω k` is an ancestor of `x` in `(T, o)`. -/
theorem le_rayConfluence_iff_isAncestor {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    (o : V) (ω : TreeBoundary T) (x : V) (k : ℕ) :
    k ≤ rayConfluence T o ω x ↔ hTree.IsAncestor o (rayFrom T o ω k) x := by
  refine ⟨fun hk ↦ hTree.isAncestor_trans ((isDownray_rayFrom hTree o ω).isAncestor_of_le hk) ?_,
    fun hanc ↦ ?_⟩
  · rw [hTree.isAncestor_iff_dist_add_dist_eq, dist_rayFrom hTree]
    exact (mem_rayConfluence hTree o ω x).symm
  · have hdist := hTree.isAncestor_iff_dist_add_dist_eq.mp hanc
    rw [dist_rayFrom hTree] at hdist
    exact le_csSup (bddAbove_rayConfluenceSet T o ω x) ⟨by omega, hdist.symm⟩

/-- For `m ≥ rayConfluence T o ω x`, `rayFrom T o ω (rayConfluence T o ω x)` equals
`hTree.confluent o (rayFrom T o ω m) x`. -/
theorem rayFrom_rayConfluence_eq_confluent {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    (o : V) (ω : TreeBoundary T) (x : V) {m : ℕ} (hm : rayConfluence T o ω x ≤ m) :
    rayFrom T o ω (rayConfluence T o ω x) = hTree.confluent o (rayFrom T o ω m) x := by
  symm; refine hTree.confluent_eq_of_forall fun u ↦ ⟨fun hu ↦
    ⟨hTree.isAncestor_trans hu ((isDownray_rayFrom hTree o ω).isAncestor_of_le hm),
     hTree.isAncestor_trans hu ((le_rayConfluence_iff_isAncestor hTree o ω x _).mp le_rfl)⟩, ?_⟩
  rintro ⟨hum, hux⟩
  have hdu : T.dist o u ≤ m := by
    simpa [T.vertexLength_def, dist_rayFrom hTree] using hTree.vertexLength_le_of_isAncestor hum
  have hu_eq : u = rayFrom T o ω (T.dist o u) :=
    (isDownray_rayFrom hTree o ω).unique_at_dist hdu hum (by simp)
  rw [hu_eq] at hux ⊢
  exact (isDownray_rayFrom hTree o ω).isAncestor_of_le
    ((le_rayConfluence_iff_isAncestor hTree o ω x _).mpr hux)

@[simp, grind =]
theorem rayConfluence_self {V : Type*} (T : SimpleGraph V) (o : V) (ω : TreeBoundary T) :
    rayConfluence T o ω o = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using rayConfluence_le_dist T o ω o)

@[simp, grind =]
theorem rayConfluence_rayFrom {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) (o : V)
    (ω : TreeBoundary T) (n : ℕ) : rayConfluence T o ω (rayFrom T o ω n) = n :=
  le_antisymm (by simpa [dist_rayFrom hTree] using rayConfluence_le_dist T o ω (rayFrom T o ω n))
    ((le_rayConfluence_iff_isAncestor hTree o ω _ n).mpr (hTree.isAncestor_refl o _))

@[simp, grind =]
theorem treeBusemann_self {V : Type*} (T : SimpleGraph V) (o : V) (ω : TreeBoundary T) :
    treeBusemann T o ω o = 0 := by simp [treeBusemann]

@[simp, grind =]
theorem treeBusemann_rayFrom {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) (o : V)
    (ω : TreeBoundary T) (n : ℕ) : treeBusemann T o ω (rayFrom T o ω n) = (n : ℤ) := by
  rw [treeBusemann_def, rayConfluence_rayFrom hTree, dist_rayFrom hTree]; omega

/-- Sharp Busemann bound: `|h_\omega(x)| ≤ d(o, x)`. -/
theorem abs_treeBusemann_le {V : Type*} (T : SimpleGraph V) (o : V) (ω : TreeBoundary T) (x : V) :
    |treeBusemann T o ω x| ≤ (T.dist o x : ℤ) := by
  have hle := rayConfluence_le_dist T o ω x; rw [treeBusemann_def, abs_le]; omega

/-- Stabilization of the Busemann limit for `k ≥ rayConfluence T o ω x`. -/
theorem treeBusemann_eq_dist_sub {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) (o : V)
    (ω : TreeBoundary T) (x : V) {k : ℕ} (hk : rayConfluence T o ω x ≤ k) :
    treeBusemann T o ω x = (k : ℤ) - (T.dist x (rayFrom T o ω k) : ℤ) := by
  have hmetric := hTree.dist_add_two_mul_dist_confluent o (rayFrom T o ω k) x
  rw [← rayFrom_rayConfluence_eq_confluent hTree o ω x hk, dist_rayFrom hTree, dist_rayFrom hTree,
    T.dist_comm (u := rayFrom T o ω k) (v := x)] at hmetric
  rw [treeBusemann_def]; omega

/-- `k - T.dist x (rayFrom T o ω k)` eventually equals `treeBusemann T o ω x` as `k → ∞`. -/
theorem eventually_eq_treeBusemann {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) (o : V)
    (ω : TreeBoundary T) (x : V) :
    ∀ᶠ k : ℕ in atTop, ((k : ℤ) - (T.dist x (rayFrom T o ω k) : ℤ)) = treeBusemann T o ω x :=
  eventually_atTop.mpr ⟨rayConfluence T o ω x, fun _ hk ↦
    (treeBusemann_eq_dist_sub hTree o ω x hk).symm⟩

/-- Basepoint-change cocycle identity: `treeBusemann T o ω x - treeBusemann T o ω y =
treeBusemann T y ω x`. -/
theorem treeBusemann_cocycle {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) (o x y : V)
    (ω : TreeBoundary T) :
    treeBusemann T o ω x - treeBusemann T o ω y = treeBusemann T y ω x := by
  obtain ⟨m, n, hshift⟩ := (geodesicRayEquiv_iff_exists_shift_eq hTree).mp <|
    (geodesicRaySetoid_rel_iff_of_connected hTree.connected).mp <| Quotient.exact <|
      (quotient_mk_rayFrom T o ω).trans (quotient_mk_rayFrom T y ω).symm
  let J := rayConfluence T o ω x + rayConfluence T o ω y + rayConfluence T y ω x
  have hox := treeBusemann_eq_dist_sub hTree o ω x (k := m + J) (by omega)
  have hoy := treeBusemann_eq_dist_sub hTree o ω y (k := m + J) (by omega)
  have hyx := treeBusemann_eq_dist_sub hTree y ω x (k := n + J) (by omega)
  have hy_ray := dist_rayFrom hTree y ω (n + J)
  rw [hshift J] at hox hoy; omega

/-- Additive cocycle form of `treeBusemann`. -/
theorem treeBusemann_add_cocycle {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) (o y x : V)
    (ω : TreeBoundary T) :
    treeBusemann T o ω y + treeBusemann T y ω x = treeBusemann T o ω x := by
  have h := treeBusemann_cocycle hTree o x y ω; omega

/-- Isomorphism invariance of `rayConfluence`. -/
theorem rayConfluence_map {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (hTree' : T'.IsTree) (φ : T ≃g T') (o : V) (ω : TreeBoundary T) (x : V) :
    rayConfluence T' (φ o) (TreeBoundary.map φ ω) (φ x) = rayConfluence T o ω x := by
  simp only [rayConfluence_def, rayFrom_map hTree' φ o ω, GeodesicRay.map_apply, φ.dist_eq]

/-- Isomorphism invariance of `treeBusemann`. -/
theorem treeBusemann_map {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (hTree' : T'.IsTree) (φ : T ≃g T') (o : V) (ω : TreeBoundary T) (x : V) :
    treeBusemann T' (φ o) (TreeBoundary.map φ ω) (φ x) = treeBusemann T o ω x := by
  rw [treeBusemann_def, treeBusemann_def, rayConfluence_map hTree' φ o ω x, φ.dist_eq]

/-- Adjacent vertices in a tree `T` differ in Busemann height by `±1`. -/
theorem treeBusemann_adj_eq {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) (o : V)
    (ω : TreeBoundary T) {x y : V} (hadj : T.Adj x y) :
    (y = rayFrom T x ω 1 ∧ treeBusemann T o ω y = treeBusemann T o ω x + 1) ∨
      (y ≠ rayFrom T x ω 1 ∧ treeBusemann T o ω y = treeBusemann T o ω x - 1) := by
  have hcoc := treeBusemann_cocycle hTree o y x ω
  by_cases hy : y = rayFrom T x ω 1
  · have h1 : treeBusemann T x ω y = 1 := by simpa [hy] using treeBusemann_rayFrom hTree x ω 1
    exact Or.inl ⟨hy, by omega⟩
  · have hconf0 : rayConfluence T x ω y = 0 := by
      have hle : rayConfluence T x ω y ≤ 1 := by
        simpa [T.dist_eq_one_iff_adj.mpr hadj] using rayConfluence_le_dist T x ω y
      by_contra hne0
      have hdist := hTree.isAncestor_iff_dist_add_dist_eq.mp
        ((le_rayConfluence_iff_isAncestor hTree x ω y 1).mp (by omega))
      rw [dist_rayFrom hTree, T.dist_eq_one_iff_adj.mpr hadj] at hdist
      have hd0 : T.dist (rayFrom T x ω 1) y = 0 := by omega
      exact hy (hTree.connected.dist_eq_zero_iff.mp hd0).symm
    have hxy : treeBusemann T x ω y = -1 := by
      rw [treeBusemann_def, hconf0, T.dist_eq_one_iff_adj.mpr hadj]; omega
    exact Or.inr ⟨hy, by omega⟩

/-- Exact neighbor splitting of the Busemann horocycle height on any $(q + 1)$-regular tree `T`. -/
theorem card_filter_neighborFinset_treeBusemann_eq_add_one {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) (ω : TreeBoundary T)
    [DecidablePred fun y : V ↦ treeBusemann T o ω y = treeBusemann T o ω x + 1]
    [DecidablePred fun y : V ↦ treeBusemann T o ω y = treeBusemann T o ω x - 1] :
    ((T.neighborFinset x).filter fun y ↦ treeBusemann T o ω y = treeBusemann T o ω x + 1).card = 1 ∧
      ((T.neighborFinset x).filter fun y ↦ treeBusemann T o ω y = treeBusemann T o ω x - 1).card =
        q := by
  classical
  have hadj_ray : T.Adj x (rayFrom T x ω 1) := by
    simpa [rayFrom_zero hTree x ω] using (rayFrom T x ω).adj 0
  have hplus_eq : ((T.neighborFinset x).filter fun y ↦
      treeBusemann T o ω y = treeBusemann T o ω x + 1) = {rayFrom T x ω 1} := by
    ext y; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun ⟨hadj, hbus⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rcases treeBusemann_adj_eq hTree o ω hadj with ⟨hy, _⟩ | ⟨_, hm⟩; exacts [hy, by omega]
    · subst hy; refine ⟨hadj_ray, ?_⟩
      rcases treeBusemann_adj_eq hTree o ω hadj_ray with ⟨_, hp⟩ | ⟨hne, _⟩
      exacts [hp, (hne rfl).elim]
  have hminus_eq : ((T.neighborFinset x).filter fun y ↦
      treeBusemann T o ω y = treeBusemann T o ω x - 1) =
        (T.neighborFinset x).erase (rayFrom T x ω 1) := by
    ext y; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_erase]
    refine ⟨fun ⟨hadj, hm⟩ ↦ ?_, fun ⟨hne, hadj⟩ ↦ ⟨hadj, ?_⟩⟩
    · rcases treeBusemann_adj_eq hTree o ω hadj with ⟨_, hp⟩ | ⟨hne, _⟩
      exacts [by omega, ⟨hne, hadj⟩]
    · rcases treeBusemann_adj_eq hTree o ω hadj with ⟨hy, _⟩ | ⟨_, hm⟩
      exacts [(hne hy).elim, hm]
  have hcard := (T.card_neighborFinset_eq_degree x).trans (hReg x)
  refine ⟨by rw [hplus_eq, Finset.card_singleton], ?_⟩
  rw [hminus_eq, Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr hadj_ray), hcard]; omega

end ConfluenceAndBusemann

/-! ### 4. Cylinder Sets and Harmonic Borel Probability Measure $\nu_o$ -/

section CylinderSetsAndHarmonicMeasure

/-- Boundary cylinder $\Omega(o, x)$ of boundary points whose ray from `o` passes through `x`. -/
def treeCylinder {V : Type*} (T : SimpleGraph V) (o x : V) : Set (TreeBoundary T) :=
  {ω | rayFrom T o ω (T.dist o x) = x}

/-- Definitional unfolding of `SimpleGraph.treeCylinder`. -/
theorem treeCylinder_def {V : Type*} (T : SimpleGraph V) (o x : V) :
    treeCylinder T o x = {ω | rayFrom T o ω (T.dist o x) = x} := rfl

@[simp, grind =]
theorem mem_treeCylinder_iff {V : Type*} (T : SimpleGraph V) (o x : V) (ω : TreeBoundary T) :
    ω ∈ treeCylinder T o x ↔ rayFrom T o ω (T.dist o x) = x := Iff.rfl

@[simp, grind =]
theorem treeCylinder_self {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) (o : V) :
    treeCylinder T o o = Set.univ := by ext ω; simp [rayFrom_zero hTree]

/-- Along a tree `T`, `ω ∈ treeCylinder T o x` iff `T.dist o x ≤ rayConfluence T o ω x`. -/
theorem mem_treeCylinder_iff_le_rayConfluence {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    (o x : V) (ω : TreeBoundary T) :
    ω ∈ treeCylinder T o x ↔ T.dist o x ≤ rayConfluence T o ω x := by
  rw [mem_treeCylinder_iff, le_rayConfluence_iff_isAncestor hTree]
  exact ⟨fun hx ↦ by rw [hx]; exact hTree.isAncestor_refl o x,
    fun hanc ↦ hTree.eq_of_isAncestor_of_dist_eq hanc (hTree.isAncestor_refl o x)
      (dist_rayFrom hTree o ω (T.dist o x))⟩

/-- Cylinder inclusion reflects the rooted tree ancestor order. -/
theorem treeCylinder_subset_of_isAncestor {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {o u v : V} (huv : hTree.IsAncestor o u v) :
    treeCylinder T o v ⊆ treeCylinder T o u := fun ω hω ↦ by
  rw [mem_treeCylinder_iff] at hω ⊢
  have hduv : T.dist o u ≤ T.dist o v := by
    simpa [T.vertexLength_def] using hTree.vertexLength_le_of_isAncestor huv
  exact hTree.eq_of_isAncestor_of_dist_eq
    (by simpa [hω] using (isDownray_rayFrom hTree o ω).isAncestor_of_le hduv) huv
    (dist_rayFrom hTree o ω (T.dist o u))

/-- Distinct vertices at the same distance from `o` have disjoint boundary cylinders. -/
theorem disjoint_treeCylinder_of_dist_eq_of_ne {V : Type*} {T : SimpleGraph V} {o x y : V}
    (hd : T.dist o x = T.dist o y) (hne : x ≠ y) :
    Disjoint (treeCylinder T o x) (treeCylinder T o y) :=
  Set.disjoint_left.mpr fun ω hx hy ↦ hne (by
    rw [mem_treeCylinder_iff] at hx hy; rw [← hx, hd, hy])

/-- Every sphere `hTree.levelFinset o n` partitions `TreeBoundary T` into cylinders. -/
theorem biUnion_treeCylinder_levelFinset {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] (hTree : T.IsTree) (o : V) (n : ℕ) :
    (⋃ x ∈ hTree.levelFinset o n, treeCylinder T o x) = Set.univ := by
  ext ω; simp only [Set.mem_iUnion, hTree.mem_levelFinset_iff, mem_treeCylinder_iff, Set.mem_univ,
    iff_true]
  exact ⟨rayFrom T o ω n, dist_rayFrom hTree o ω n, by rw [dist_rayFrom hTree]⟩

/-- Horocycle stabilization on cylinder sets for `T.dist o y ≤ T.dist o x`. -/
theorem treeBusemann_eq_of_mem_treeCylinder {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {o x y : V} (hle : T.dist o y ≤ T.dist o x) {ω : TreeBoundary T}
    (hω : ω ∈ treeCylinder T o x) :
    treeBusemann T o ω y = (T.dist o x : ℤ) - (T.dist y x : ℤ) := by
  rw [treeBusemann_eq_dist_sub hTree o ω y ((rayConfluence_le_dist T o ω y).trans hle),
    (mem_treeCylinder_iff T o x ω).mp hω]

@[simp]
theorem preimage_map_treeCylinder {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (hTree' : T'.IsTree) (φ : T ≃g T') (o x : V) :
    TreeBoundary.map φ ⁻¹' treeCylinder T' (φ o) (φ x) = treeCylinder T o x := by
  ext ω; simp [mem_treeCylinder_iff, rayFrom_map hTree' φ o ω, φ.dist_eq, φ.injective.eq_iff]

/-- Basepoint-independent Borel σ-algebra on `TreeBoundary T` generated by cylinder sets. -/
instance instMeasurableSpaceTreeBoundary {V : Type*} (T : SimpleGraph V) :
    MeasurableSpace (TreeBoundary T) :=
  MeasurableSpace.generateFrom {s : Set (TreeBoundary T) | ∃ o x : V, s = treeCylinder T o x}

/-- Every cylinder set `treeCylinder T o x` is measurable in `TreeBoundary T`. -/
@[measurability]
theorem measurableSet_treeCylinder {V : Type*} (T : SimpleGraph V) (o x : V) :
    MeasurableSet (treeCylinder T o x) :=
  MeasurableSpace.measurableSet_generateFrom ⟨o, x, rfl⟩

/-- Graph isomorphism `φ : T ≃g T'` induces a measurable equivalence on `TreeBoundary`. -/
def TreeBoundary.measurableEquiv {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (hTree' : T'.IsTree) (φ : T ≃g T') : TreeBoundary T ≃ᵐ TreeBoundary T' where
  toEquiv := TreeBoundary.map φ
  measurable_toFun := measurable_generateFrom <| by
    rintro _ ⟨o', x', rfl⟩
    have hpre := preimage_map_treeCylinder hTree' φ (φ.symm o') (φ.symm x')
    simp only [φ.apply_symm_apply] at hpre; exact hpre ▸ measurableSet_treeCylinder T _ _
  measurable_invFun := by
    have hTree : T.IsTree := ⟨hTree'.connected.map_iso φ.symm,
      fun _ c hc ↦ hTree'.isAcyclic (c.map φ.toHom) (hc.map φ.injective)⟩
    refine measurable_generateFrom fun _ ⟨o, x, h⟩ ↦ ?_
    subst h; have hpre := preimage_map_treeCylinder hTree φ.symm (φ o) (φ x)
    simp only [φ.symm_apply_apply] at hpre; exact hpre ▸ measurableSet_treeCylinder T' _ _

/-- Definitional unfolding of `TreeBoundary.measurableEquiv`. -/
theorem TreeBoundary.measurableEquiv_def {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (hTree' : T'.IsTree) (φ : T ≃g T') :
    (TreeBoundary.measurableEquiv hTree' φ).toEquiv = TreeBoundary.map φ := rfl

@[simp, grind =]
theorem TreeBoundary.measurableEquiv_apply {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (hTree' : T'.IsTree) (φ : T ≃g T') (ω : TreeBoundary T) :
    TreeBoundary.measurableEquiv hTree' φ ω = TreeBoundary.map φ ω := rfl

end CylinderSetsAndHarmonicMeasure

end SimpleGraph

end

namespace SimpleGraph

private def walkTakePrefix {V : Type*} {T : SimpleGraph V} {u v : V} :
    ∀ (p : T.Walk u v) (k : ℕ), T.Walk u (p.getVert k)
  | .nil, _ => .nil | .cons _ _, 0 => .nil | .cons h q, k + 1 => .cons h (walkTakePrefix q k)

private lemma dist_start_getVert_le_idx {V : Type*} {T : SimpleGraph V} {u v : V}
    (p : T.Walk u v) (k : ℕ) : T.dist u (p.getVert k) ≤ k := by
  refine (T.dist_le (walkTakePrefix p k)).trans ?_
  induction p generalizing k with
  | nil => simp [walkTakePrefix]
  | cons _ _ ih => cases k with | zero => rfl | succ k => exact Nat.succ_le_succ (ih k)

private lemma dist_uniquePath_getVert_eq {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    (o v : V) {k : ℕ} (hk : k ≤ T.dist o v) :
    T.dist o ((hTree.uniquePath o v).getVert k) = k := by
  let p := hTree.uniquePath o v
  have hlen : p.length = T.dist o v := hTree.uniquePath_length_eq_dist o v
  have hle₁ := dist_start_getVert_le_idx p k
  have hle₂ : T.dist (p.getVert k) v ≤ p.length - k := by
    have hrev := dist_start_getVert_le_idx p.reverse (p.length - k)
    rwa [Walk.getVert_reverse, Nat.sub_sub_self (hlen.symm ▸ hk), T.dist_comm] at hrev
  have hadd := hTree.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support k)
  change T.dist o (p.getVert k) = k; omega

private lemma isTree_branch (q : ℕ) : (regularTreeBranchGraph q).IsTree :=
  isTree_regularTreeGraph (q + 1)

private abbrev BranchRayCode (q : ℕ) : Type := Fin (q + 1) × (ℕ → Fin q)

private def branchCodePrefix {q : ℕ} (seq : ℕ → Fin q) : ℕ → List (Fin q)
  | 0 => [] | n + 1 => seq n :: branchCodePrefix seq n

private lemma length_branchCodePrefix {q : ℕ} (seq : ℕ → Fin q) (n : ℕ) :
    (branchCodePrefix seq n).length = n := by
  induction n with | zero => rfl | succ n ih => simp [branchCodePrefix, ih]

private def branchCodeVertex {q : ℕ} (p : BranchRayCode q) : ℕ → RegularTreeBranch q
  | 0 => .base | n + 1 => .branch p.1 (branchCodePrefix p.2 n)

private lemma isDownray_branchCodeVertex {q : ℕ} (p : BranchRayCode q) :
    (isTree_branch q).IsDownray .base (branchCodeVertex p) := by
  refine ⟨rfl, fun n ↦ (isTree_branch q).isChild_iff_adj_and_dist_eq.mpr ?_⟩
  cases n <;> simp [branchCodeVertex, regularTreeBranchGraph_adj,
    dist_base_regularTreeBranchGraph_eq_depth, branchCodePrefix, length_branchCodePrefix]

private def branchCodeToBoundary {q : ℕ} (p : BranchRayCode q) :
    TreeBoundary (regularTreeBranchGraph q) :=
  Quotient.mk (geodesicRaySetoid _) (isDownray_branchCodeVertex p).toGeodesicRay

private lemma rayFrom_branchCodeToBoundary {q : ℕ} (p : BranchRayCode q) :
    rayFrom (regularTreeBranchGraph q) .base (branchCodeToBoundary p) =
      (isDownray_branchCodeVertex p).toGeodesicRay :=
  rayFrom_quotient_mk_of_zero_eq (isTree_branch q) (o := .base) rfl

private lemma exists_cons_of_isChild_branch {q : ℕ} {j : Fin (q + 1)} {l : List (Fin q)}
    {w : RegularTreeBranch q} (hc : (isTree_branch q).IsChild .base (.branch j l) w) :
    ∃ c : Fin q, w = .branch j (c :: l) := by
  obtain ⟨hadj, hdist⟩ := (isTree_branch q).isChild_iff_adj_and_dist_eq.mp hc
  rw [dist_base_regularTreeBranchGraph_eq_depth, dist_base_regularTreeBranchGraph_eq_depth,
    RegularTreeBranch.depth_branch] at hdist
  cases w with
  | base => simp at hdist
  | branch j' l' =>
    rcases regularTreeBranchGraph_adj.mp hadj with hp | hp
    · cases l' with
      | nil => simp at hp
      | cons c t =>
        simp only [RegularTreeBranch.parent_branch_cons, Option.some.injEq,
          RegularTreeBranch.branch.injEq] at hp; exact ⟨c, by rw [hp.1, hp.2]⟩
    · exfalso; cases l with
      | nil => simp at hp
      | cons _ _ =>
        simp only [RegularTreeBranch.parent_branch_cons, Option.some.injEq,
          RegularTreeBranch.branch.injEq] at hp
        obtain ⟨_, rfl⟩ := hp; simp only [RegularTreeBranch.depth_branch, List.length_cons] at hdist
        omega

private lemma branchCodeToBoundary_bijective (q : ℕ) :
    Function.Bijective (@branchCodeToBoundary q) := by
  constructor
  · intro p₁ p₂ heq
    have hray := fun k ↦ congrArg (fun g : GeodesicRay _ ↦ g k) <|
      (rayFrom_branchCodeToBoundary p₁).symm.trans
        (congrArg (rayFrom (regularTreeBranchGraph q) .base) heq |>.trans
          (rayFrom_branchCodeToBoundary p₂))
    exact Prod.ext ((RegularTreeBranch.branch.inj (hray 1)).1)
      (funext fun n ↦ (List.cons.inj ((RegularTreeBranch.branch.inj (hray (n + 2))).2)).1)
  · intro ω
    have hd1 := dist_rayFrom (isTree_branch q) .base ω 1
    rw [dist_base_regularTreeBranchGraph_eq_depth] at hd1
    cases h1 : rayFrom (regularTreeBranchGraph q) .base ω 1 with
    | base => rw [h1] at hd1; simp at hd1
    | branch j l₀ =>
      rw [h1, RegularTreeBranch.depth_branch] at hd1
      obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hd1)
      have hstep : ∀ (n : ℕ) (hq : 1 ≤ q), ∃ c : Fin q, ∀ l : List (Fin q),
          rayFrom (regularTreeBranchGraph q) .base ω (n + 1) = .branch j l →
            rayFrom (regularTreeBranchGraph q) .base ω (n + 2) = .branch j (c :: l) :=
        fun n hq ↦ by
          by_cases hex : ∃ l, rayFrom (regularTreeBranchGraph q) .base ω (n + 1) = .branch j l
          · obtain ⟨l, hl⟩ := hex
            have hc := (isDownray_rayFrom (isTree_branch q) .base ω).2 (n + 1); rw [hl] at hc
            obtain ⟨c, hnext⟩ := exists_cons_of_isChild_branch hc
            exact ⟨c, fun l' hl' ↦ by
              obtain ⟨_, rfl⟩ := RegularTreeBranch.branch.inj (hl.symm.trans hl'); exact hnext⟩
          · exact ⟨⟨0, hq⟩, fun l hl ↦ (hex ⟨l, hl⟩).elim⟩
      have hq : 1 ≤ q := by
        rcases exists_cons_of_isChild_branch (w := rayFrom _ .base ω 2)
          (by simpa [h1] using (isDownray_rayFrom (isTree_branch q) .base ω).2 1) with ⟨c, -⟩
        exact Nat.one_le_of_lt c.isLt
      let seq : ℕ → Fin q := fun n ↦ Classical.choose (hstep n hq)
      have hray_n : ∀ n : ℕ, rayFrom (regularTreeBranchGraph q) .base ω (n + 1) =
          .branch j (branchCodePrefix seq n) := fun n ↦ by
        induction n with
        | zero => exact h1
        | succ m ih => exact Classical.choose_spec (hstep m hq) (branchCodePrefix seq m) ih
      refine ⟨(j, seq), ?_⟩
      have hray_eq : rayFrom (regularTreeBranchGraph q) .base (branchCodeToBoundary (j, seq)) =
          rayFrom (regularTreeBranchGraph q) .base ω := by
        rw [rayFrom_branchCodeToBoundary]; ext (_ | n)
        exacts [(rayFrom_zero (isTree_branch q) .base ω).symm, (hray_n n).symm]
      rw [← quotient_mk_rayFrom (regularTreeBranchGraph q) .base (branchCodeToBoundary (j, seq)),
        hray_eq, quotient_mk_rayFrom]

private noncomputable def branchCodeEquiv (q : ℕ) :
    BranchRayCode q ≃ TreeBoundary (regularTreeBranchGraph q) :=
  Equiv.ofBijective _ (branchCodeToBoundary_bijective q)

private lemma preimage_branchCodeEquiv_treeCylinder_base {q : ℕ} (j : Fin (q + 1))
    (l : List (Fin q)) :
    branchCodeEquiv q ⁻¹' treeCylinder (regularTreeBranchGraph q) .base (.branch j l) =
      ({j} : Set (Fin (q + 1))) ×ˢ
        Set.pi (Finset.range l.length : Set ℕ)
          (fun k ↦ if hk : k < l.length then {l[l.length - 1 - k]} else Set.univ) := by
  ext p
  simp only [Set.mem_preimage, branchCodeEquiv, Equiv.ofBijective_apply, mem_treeCylinder_iff,
    rayFrom_branchCodeToBoundary, dist_base_regularTreeBranchGraph_eq_depth,
    RegularTreeBranch.depth_branch, Set.mem_prod, Set.mem_singleton_iff, Set.mem_pi,
    Finset.mem_coe, Finset.mem_range]
  change RegularTreeBranch.branch p.1 (branchCodePrefix p.2 l.length) = .branch j l ↔ _
  rw [RegularTreeBranch.branch.injEq]; refine and_congr_right fun _ ↦ ?_
  have hget : ∀ (m i : ℕ) (hi : i < (branchCodePrefix p.2 m).length),
      (branchCodePrefix p.2 m)[i] = p.2 (m - 1 - i) := fun m ↦ by
    induction m with
    | zero => intro i hi; simp [branchCodePrefix] at hi
    | succ m ih =>
      rintro (_ | i') hi
      · simp [branchCodePrefix]
      · simp only [branchCodePrefix, List.getElem_cons_succ,
          show m + 1 - 1 - (i' + 1) = m - 1 - i' by omega]
        exact ih i' (by simp [branchCodePrefix] at hi; omega)
  refine ⟨fun hl k hk ↦ ?_, fun hall ↦
    List.ext_getElem (length_branchCodePrefix p.2 l.length) fun i hi₁ _ ↦ ?_⟩
  · simp only [hk, ↓reduceDIte, Set.mem_singleton_iff]
    have h := hget l.length (l.length - 1 - k) (by rw [length_branchCodePrefix]; omega)
    rw [show l.length - 1 - (l.length - 1 - k) = k by omega] at h; rw [← h]; congr 1
  · have hk : l.length - 1 - i < l.length := by omega
    have hk_eq := hall (l.length - 1 - i) hk
    simp only [hk, ↓reduceDIte, Set.mem_singleton_iff,
      show l.length - 1 - (l.length - 1 - i) = i by omega] at hk_eq
    rw [hget l.length i hi₁, hk_eq]

private lemma measurable_branchCodeEquiv (q : ℕ) : Measurable (branchCodeEquiv q) := by
  refine measurable_generateFrom ?_; rintro _ ⟨o', x', rfl⟩
  let R := (regularTreeBranchGraph q).dist .base o' + (regularTreeBranchGraph q).dist o' x' + 1
  have hTree := isTree_branch q
  have hdecomp : treeCylinder (regularTreeBranchGraph q) o' x' =
      ⋃ z ∈ (hTree.levelFinset .base R).filter
        (fun z ↦ (hTree.uniquePath o' z).getVert ((regularTreeBranchGraph q).dist o' x') = x'),
        treeCylinder (regularTreeBranchGraph q) .base z := by
    ext ω; simp only [Set.mem_iUnion, Finset.mem_filter, hTree.mem_levelFinset_iff]
    have hkey : ∀ z, (regularTreeBranchGraph q).dist .base z = R →
        ω ∈ treeCylinder (regularTreeBranchGraph q) .base z →
        rayFrom (regularTreeBranchGraph q) o' ω ((regularTreeBranchGraph q).dist o' x') =
          (hTree.uniquePath o' z).getVert ((regularTreeBranchGraph q).dist o' x') := by
      intro z hz hωz; rw [mem_treeCylinder_iff, hz] at hωz
      have hdown_base := isDownray_rayFrom hTree .base ω
      have hdown_o' : hTree.IsDownrayFrom o' z
          ((rayFrom (regularTreeBranchGraph q) .base ω).shift R) := by
        refine ⟨by simp [hωz], fun m ↦ hTree.isChild_iff_adj_and_dist_eq.mpr
          ⟨by simpa [Nat.add_assoc] using (rayFrom _ .base ω).adj (R + m), ?_⟩⟩
        have hsplit : ∀ k : ℕ, (regularTreeBranchGraph q).dist o'
            (rayFrom (regularTreeBranchGraph q) .base ω (R + k)) =
            (regularTreeBranchGraph q).dist o' z + k := fun k ↦ by
          let w := rayFrom (regularTreeBranchGraph q) .base ω (R + k)
          have hzw := hωz ▸ hdown_base.isAncestor_of_le (Nat.le_add_right R k)
          let c := hTree.confluent .base o' w
          have hco' := hTree.confluent_isAncestor_left .base o' w
          have hle_o' : (regularTreeBranchGraph q).dist .base c ≤
              (regularTreeBranchGraph q).dist .base o' := by
            simpa [SimpleGraph.vertexLength_def] using hTree.vertexLength_le_of_isAncestor hco'
          have hcz := hTree.isAncestor_of_isAncestor_of_dist_le
            (hTree.confluent_isAncestor_right .base o' w) hzw
            (hle_o'.trans (by rw [hz]; exact Nat.le_of_lt (by dsimp [R]; omega)))
          have hm_w := hTree.dist_add_two_mul_dist_confluent .base o' w
          have hm_z := hTree.dist_add_two_mul_dist_confluent .base o' z
          have hc_eq : hTree.confluent .base o' z = c :=
            hTree.confluent_eq_of_forall fun u ↦
              ⟨fun hu ↦ ⟨hTree.isAncestor_trans hu hco', hTree.isAncestor_trans hu hcz⟩,
               fun ⟨huo', huz⟩ ↦ hTree.isAncestor_confluent_iff.mpr
                 ⟨huo', hTree.isAncestor_trans huz hzw⟩⟩
          have hdw := dist_rayFrom hTree .base ω (R + k)
          rw [hc_eq, hz] at hm_z
          change _ + 2 * (regularTreeBranchGraph q).dist .base c = _ + _ at hm_w
          rw [hdw] at hm_w; change (regularTreeBranchGraph q).dist o' w = _; omega
        simp only [GeodesicRay.shift_apply, hsplit m, hsplit (m + 1)]; omega
      let g : GeodesicRay (regularTreeBranchGraph q) := hdown_o'.prepend_uniquePath.toGeodesicRay
      have hgm : Quotient.mk (geodesicRaySetoid _) g = ω := by
        rw [← quotient_mk_rayFrom (regularTreeBranchGraph q) .base ω]
        refine Quotient.sound ((geodesicRaySetoid_rel_iff_of_connected hTree.connected).mpr <|
          (geodesicRayEquiv_iff_exists_shift_eq hTree).mpr
            ⟨(regularTreeBranchGraph q).dist o' z + 1, R + 1, fun j ↦ ?_⟩)
        have hgt : ¬ (regularTreeBranchGraph q).dist o' z + 1 + j ≤
            (regularTreeBranchGraph q).dist o' z := by omega
        change (if (regularTreeBranchGraph q).dist o' z + 1 + j ≤
            (regularTreeBranchGraph q).dist o' z then _ else _) = _
        simp only [hgt, ↓reduceIte, GeodesicRay.shift_apply]; congr 1; omega
      have hd_le : (regularTreeBranchGraph q).dist o' x' ≤
          (regularTreeBranchGraph q).dist o' z := by
        have htri := hTree.connected.dist_triangle (u := .base) (v := o') (w := z)
        rw [hz] at htri; dsimp [R] at htri; omega
      rw [(rayFrom_unique hTree (by simp [g]) hgm).symm]
      change (if (regularTreeBranchGraph q).dist o' x' ≤
          (regularTreeBranchGraph q).dist o' z then _ else _) = _
      simp only [hd_le, ↓reduceIte]
    refine ⟨fun hω ↦ ?_, fun ⟨z, ⟨hz_dist, hget⟩, hωz⟩ ↦ (hkey z hz_dist hωz).trans hget⟩
    let z := rayFrom (regularTreeBranchGraph q) .base ω R
    have hz_dist := dist_rayFrom hTree .base ω R
    have hωz : ω ∈ treeCylinder (regularTreeBranchGraph q) .base z := by
      simp [z, mem_treeCylinder_iff, hz_dist]
    exact ⟨z, ⟨hz_dist, (hkey z hz_dist hωz).symm.trans hω⟩, hωz⟩
  rw [hdecomp, Set.preimage_iUnion₂]
  refine Finset.measurableSet_biUnion _ fun z _ ↦ ?_
  cases z with
  | base => rw [treeCylinder_self hTree, Set.preimage_univ]; exact MeasurableSet.univ
  | branch j l =>
    rw [preimage_branchCodeEquiv_treeCylinder_base j l]
    refine MeasurableSet.prod (MeasurableSet.singleton j)
      (MeasurableSet.pi (Finset.countable_toSet _) fun k _ ↦ ?_)
    by_cases hk : k < l.length <;> simp [hk]

private noncomputable def uniformFinMeasure (n : ℕ) : Measure (Fin n) :=
  ((n : ℝ≥0∞)⁻¹) • Measure.count

private lemma uniformFinMeasure_singleton (n : ℕ) (i : Fin n) :
    uniformFinMeasure n {i} = (n : ℝ≥0∞)⁻¹ := by simp [uniformFinMeasure]

private lemma isProbabilityMeasure_uniformFinMeasure {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (uniformFinMeasure n) :=
  ⟨by simp only [uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
        ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
      exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top n)⟩

private noncomputable def branchCodeMeasure (q : ℕ) : Measure (BranchRayCode q) :=
  (uniformFinMeasure (q + 1)).prod (Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure q)

private lemma isProbabilityMeasure_branchCodeMeasure {q : ℕ} (hq : 1 ≤ q) :
    IsProbabilityMeasure (branchCodeMeasure q) := by
  let hprob₁ := isProbabilityMeasure_uniformFinMeasure (n := q + 1) (by omega)
  let hprob₂ := fun _ : ℕ ↦ isProbabilityMeasure_uniformFinMeasure hq
  unfold branchCodeMeasure; infer_instance

private noncomputable def regularBranchHarmonicMeasure (q : ℕ) :
    Measure (TreeBoundary (regularTreeBranchGraph q)) :=
  (branchCodeMeasure q).map (branchCodeEquiv q)

private lemma isProbabilityMeasure_regularBranchHarmonicMeasure {q : ℕ} (hq : 1 ≤ q) :
    IsProbabilityMeasure (regularBranchHarmonicMeasure q) := by
  let hprob := isProbabilityMeasure_branchCodeMeasure hq
  exact ⟨by rw [regularBranchHarmonicMeasure,
    Measure.map_apply (measurable_branchCodeEquiv q) .univ, Set.preimage_univ, measure_univ]⟩

end SimpleGraph

public section

namespace SimpleGraph

section HarmonicMeasure

/-- Predicate that `T` is a locally finite $(q + 1)$-regular tree with `1 ≤ q`. -/
@[expose] def IsHomogeneousRegularTree {V : Type*} (T : SimpleGraph V) : Prop :=
  ∃ (q : ℕ) (lf : ∀ v : V, Fintype (T.neighborSet v)),
    1 ≤ q ∧ T.IsTree ∧ @IsRegularOfDegree V T lf (q + 1)

/-- Definitional unfolding of `SimpleGraph.IsHomogeneousRegularTree`. -/
theorem isHomogeneousRegularTree_def {V : Type*} (T : SimpleGraph V) :
    IsHomogeneousRegularTree T ↔
      ∃ (q : ℕ) (lf : ∀ v : V, Fintype (T.neighborSet v)),
        1 ≤ q ∧ T.IsTree ∧ @IsRegularOfDegree V T lf (q + 1) := Iff.rfl

/-- Canonical harmonic Borel probability measure $\nu_o$ on `TreeBoundary T` centered at `o : V`. -/
noncomputable def harmonicMeasure {V : Type*} (T : SimpleGraph V) (o : V) :
    Measure (TreeBoundary T) :=
  @dite _ (IsHomogeneousRegularTree T) (Classical.propDecidable _)
    (fun h ↦
      let q := Classical.choose h
      let lf := Classical.choose (Classical.choose_spec h)
      let hspec : 1 ≤ q ∧ T.IsTree ∧ @IsRegularOfDegree V T lf (q + 1) :=
        Classical.choose_spec (Classical.choose_spec h)
      let φ := Classical.choose
        (@exists_iso_regularTreeBranchGraph V T lf q hspec.2.1 hspec.2.2 o)
      (regularBranchHarmonicMeasure q).map (TreeBoundary.measurableEquiv hspec.2.1 φ))
    (fun _ ↦
      @dite _ (Nonempty (TreeBoundary T)) (Classical.propDecidable _)
        (fun hne ↦ Measure.dirac (Classical.choice hne)) (fun _ ↦ 0))

/-- Fallback characterization of `harmonicMeasure` when `¬ IsHomogeneousRegularTree T`. -/
theorem harmonicMeasure_def {V : Type*} (T : SimpleGraph V) (o : V)
    (hnot : ¬ IsHomogeneousRegularTree T) :
    harmonicMeasure T o =
      @dite _ (Nonempty (TreeBoundary T)) (Classical.propDecidable _)
        (fun hne ↦ Measure.dirac (Classical.choice hne)) (fun _ ↦ 0) := by
  rw [harmonicMeasure]; simp only [hnot, ↓reduceDIte]

/-- Every locally finite $(q + 1)$-regular tree with `1 ≤ q` has a nonempty boundary. -/
theorem nonempty_treeBoundary {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) : Nonempty (TreeBoundary T) := by
  obtain ⟨φ, -⟩ := exists_iso_regularTreeBranchGraph T hTree hReg o
  exact ⟨TreeBoundary.map φ (branchCodeEquiv q (⟨0, Nat.succ_pos q⟩, fun _ ↦ ⟨0, hq⟩))⟩

/-- `harmonicMeasure T o` is a probability measure whenever `TreeBoundary T` is nonempty. -/
instance instIsProbabilityMeasureHarmonicMeasure {V : Type*} (T : SimpleGraph V) (o : V)
    [Nonempty (TreeBoundary T)] : IsProbabilityMeasure (harmonicMeasure T o) := by
  rw [harmonicMeasure]; split_ifs with hreg
  · let q := Classical.choose hreg
    let lf := Classical.choose (Classical.choose_spec hreg)
    let hspec : 1 ≤ q ∧ T.IsTree ∧ @IsRegularOfDegree V T lf (q + 1) :=
      Classical.choose_spec (Classical.choose_spec hreg)
    let φ := Classical.choose (@exists_iso_regularTreeBranchGraph V T lf q hspec.2.1 hspec.2.2 o)
    let hprob := isProbabilityMeasure_regularBranchHarmonicMeasure hspec.1
    exact ⟨by rw [Measure.map_apply (TreeBoundary.measurableEquiv hspec.2.1 φ).measurable .univ,
      Set.preimage_univ, measure_univ]⟩
  · infer_instance

/-- Explicit probability-measure theorem for `harmonicMeasure T o` on a $(q + 1)$-regular tree. -/
theorem isProbabilityMeasure_harmonicMeasure {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) :
    IsProbabilityMeasure (harmonicMeasure T o) := by
  let hne := nonempty_treeBoundary T hq hTree hReg o; infer_instance

/-- Root cylinder evaluation `harmonicMeasure T o (treeCylinder T o o) = 1`. -/
theorem harmonicMeasure_treeCylinder_root {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) :
    harmonicMeasure T o (treeCylinder T o o) = 1 := by
  let hprob := isProbabilityMeasure_harmonicMeasure T hq hTree hReg o
  rw [treeCylinder_self hTree, measure_univ]

private lemma regularBranchHarmonicMeasure_treeCylinder {q : ℕ} (hq : 1 ≤ q)
    {u : RegularTreeBranch q} (hu : u ≠ .base) :
    regularBranchHarmonicMeasure q (treeCylinder (regularTreeBranchGraph q) .base u) =
      (((q + 1) * q ^ ((regularTreeBranchGraph q).dist .base u - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  cases u with
  | base => exact (hu rfl).elim
  | branch j l =>
    let hprob₁ := isProbabilityMeasure_uniformFinMeasure (n := q + 1) (by omega)
    let hprob₂ := fun _ : ℕ ↦ isProbabilityMeasure_uniformFinMeasure hq
    rw [regularBranchHarmonicMeasure,
      Measure.map_apply (measurable_branchCodeEquiv q) (measurableSet_treeCylinder _ .base _),
      preimage_branchCodeEquiv_treeCylinder_base j l, branchCodeMeasure, Measure.prod_prod,
      uniformFinMeasure_singleton]
    rw [@Measure.infinitePi_pi ℕ (fun _ ↦ Fin q) _ (fun _ ↦ uniformFinMeasure q) hprob₂
      (Finset.range l.length)
      (fun k ↦ if hk : k < l.length then {l[l.length - 1 - k]} else Set.univ)
      (fun k hk ↦ by simp [Finset.mem_range.mp hk])]
    have hterm : ∀ i ∈ Finset.range l.length,
        uniformFinMeasure q (if hk : i < l.length then {l[l.length - 1 - i]} else Set.univ) =
          (q : ℝ≥0∞)⁻¹ := fun i hi ↦ by
      simp [Finset.mem_range.mp hi, uniformFinMeasure_singleton]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range,
      dist_base_regularTreeBranchGraph_eq_depth, RegularTreeBranch.depth_branch,
      Nat.add_sub_cancel, ← ENNReal.inv_pow,
      ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    push_cast; rfl

/-- Exact cylinder measure on a $(q + 1)$-regular tree (`1 ≤ q`) for `x ≠ o`. -/
theorem harmonicMeasure_treeCylinder {V : Type*} (T : SimpleGraph V)
    [lf_inst : ∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {x : V} (hx : x ≠ o) :
    harmonicMeasure T o (treeCylinder T o x) =
      (((q + 1) * q ^ (T.dist o x - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hreg_ex : IsHomogeneousRegularTree T := ⟨q, lf_inst, hq, hTree, hReg⟩
  rw [harmonicMeasure]; simp only [hreg_ex, ↓reduceDIte]
  let q' := Classical.choose hreg_ex
  let lf' := Classical.choose (Classical.choose_spec hreg_ex)
  let hspec : 1 ≤ q' ∧ T.IsTree ∧ @IsRegularOfDegree V T lf' (q' + 1) :=
    Classical.choose_spec (Classical.choose_spec hreg_ex)
  let φ := Classical.choose (@exists_iso_regularTreeBranchGraph V T lf' q' hspec.2.1 hspec.2.2 o)
  have hφ_base : φ .base = o :=
    Classical.choose_spec (@exists_iso_regularTreeBranchGraph V T lf' q' hspec.2.1 hspec.2.2 o)
  have hq_eq : q' = q := by
    have hd1 := hspec.2.2 o; have hd2 := hReg o
    have hd_eq : (@degree V T o (lf' o)) = (@degree V T o (lf_inst o)) := by
      rw [← @ncard_neighborSet V T o (lf' o), ← @ncard_neighborSet V T o (lf_inst o)]
    omega
  rw [Measure.map_apply (TreeBoundary.measurableEquiv hspec.2.1 φ).measurable
    (measurableSet_treeCylinder T o x)]
  have hpre_φ : TreeBoundary.measurableEquiv hspec.2.1 φ ⁻¹' treeCylinder T o x =
      treeCylinder (regularTreeBranchGraph q') .base (φ.symm x) := by
    change TreeBoundary.map φ ⁻¹' treeCylinder T o x = _
    conv_lhs => rw [← hφ_base, ← φ.apply_symm_apply x]
    exact preimage_map_treeCylinder hspec.2.1 φ .base (φ.symm x)
  rw [hpre_φ, regularBranchHarmonicMeasure_treeCylinder hspec.1
    (fun h ↦ hx (by rw [← φ.apply_symm_apply x, h, hφ_base]))]
  have hd := φ.dist_eq .base (φ.symm x)
  rw [hφ_base, φ.apply_symm_apply] at hd; rw [hd.symm, hq_eq]

private lemma setOf_le_rayConfluence_eq_treeCylinder {V : Type*} {T : SimpleGraph V}
    (hTree : T.IsTree) (o x : V) {m : ℕ} (hm : m ≤ T.dist o x) :
    {ω : TreeBoundary T | m ≤ rayConfluence T o ω x} =
      treeCylinder T o ((hTree.uniquePath o x).getVert m) := by
  let p := hTree.uniquePath o x
  have hm_dist : T.dist o (p.getVert m) = m := dist_uniquePath_getVert_eq hTree o x hm
  have hm_anc : hTree.IsAncestor o (p.getVert m) x :=
    (hTree.isAncestor_def o (p.getVert m) x).mpr (p.getVert_mem_support m)
  ext ω; change m ≤ rayConfluence T o ω x ↔ ω ∈ treeCylinder T o (p.getVert m)
  rw [le_rayConfluence_iff_isAncestor hTree, mem_treeCylinder_iff, hm_dist]
  exact ⟨fun hanc ↦ hTree.eq_of_isAncestor_of_dist_eq hanc hm_anc
    (by rw [dist_rayFrom hTree, hm_dist]), fun heq ↦ heq ▸ hm_anc⟩

private lemma setOf_rayConfluence_eq_top {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    (o x : V) : {ω : TreeBoundary T | rayConfluence T o ω x = T.dist o x} = treeCylinder T o x := by
  ext ω; change rayConfluence T o ω x = T.dist o x ↔ ω ∈ treeCylinder T o x
  rw [mem_treeCylinder_iff_le_rayConfluence hTree]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (rayConfluence_le_dist T o ω x) h⟩

private lemma setOf_rayConfluence_eq_sdiff {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    (o x : V) {k : ℕ} (hlt : k < T.dist o x) :
    {ω : TreeBoundary T | rayConfluence T o ω x = k} =
      treeCylinder T o ((hTree.uniquePath o x).getVert k) \
        treeCylinder T o ((hTree.uniquePath o x).getVert (k + 1)) := by
  rw [← setOf_le_rayConfluence_eq_treeCylinder hTree o x hlt.le,
    ← setOf_le_rayConfluence_eq_treeCylinder hTree o x hlt]
  ext ω; change rayConfluence T o ω x = k ↔
    k ≤ rayConfluence T o ω x ∧ ¬ k + 1 ≤ rayConfluence T o ω x; omega

/-- Exact level-set measure of `{ω | rayConfluence T o ω x = k}` under `harmonicMeasure T o`. -/
theorem harmonicMeasure_rayConfluence_eq {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) {k : ℕ} (hk : k ≤ T.dist o x) :
    harmonicMeasure T o {ω | rayConfluence T o ω x = k} =
      ENNReal.ofReal
        (if T.dist o x = 0 then (1 : ℝ)
         else if k = 0 then (q : ℝ) / ((q : ℝ) + 1)
         else if k = T.dist o x then (((q : ℝ) + 1) * (q : ℝ) ^ (T.dist o x - 1))⁻¹
         else ((q : ℝ) - 1) / (((q : ℝ) + 1) * (q : ℝ) ^ k)) := by
  let hprob := isProbabilityMeasure_harmonicMeasure T hq hTree hReg o
  let n := T.dist o x; let p := hTree.uniquePath o x
  have hcast_inv : ∀ m : ℕ, (((q + 1) * q ^ m : ℕ) : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal ((((q : ℝ) + 1) * (q : ℝ) ^ m)⁻¹) := fun m ↦ by
    have hpos : (0 : ℝ) < ((q : ℝ) + 1) * (q : ℝ) ^ m := by positivity
    rw [ENNReal.ofReal_inv_of_pos hpos]; congr 1
    rw [ENNReal.ofReal_eq_coe_nnreal hpos.le]; push_cast; norm_cast
  by_cases hn0 : n = 0
  · rw [(hTree.connected.dist_eq_zero_iff.mp hn0).symm, show k = 0 by omega]
    have hset : {ω : TreeBoundary T | rayConfluence T o ω o = 0} = Set.univ := by ext ω; simp
    rw [hset, T.dist_self, measure_univ]; simp
  · by_cases hkn : k = n
    · have hxo : x ≠ o := fun h ↦ hn0 (by dsimp [n]; rw [h, T.dist_self])
      rw [hkn, setOf_rayConfluence_eq_top hTree, harmonicMeasure_treeCylinder T hq hTree hReg o hxo,
        hcast_inv (n - 1)]
      change _ = ENNReal.ofReal (if n = 0 then _ else if n = 0 then _ else if n = n then _ else _)
      simp only [hn0, ↓reduceIte]; rfl
    · have hlt : k < n := by omega
      have hsub : treeCylinder T o (p.getVert (k + 1)) ⊆ treeCylinder T o (p.getVert k) := by
        rw [← setOf_le_rayConfluence_eq_treeCylinder hTree o x hlt,
          ← setOf_le_rayConfluence_eq_treeCylinder hTree o x hk]
        exact fun _ hω ↦ Nat.le_of_succ_le hω
      rw [setOf_rayConfluence_eq_sdiff hTree o x hlt,
        measure_sdiff hsub (measurableSet_treeCylinder T o _).nullMeasurableSet
          (measure_ne_top _ _)]
      have hvk1_dist : T.dist o (p.getVert (k + 1)) = k + 1 :=
        dist_uniquePath_getVert_eq hTree o x hlt
      have hvk1_ne : p.getVert (k + 1) ≠ o := fun h ↦ by rw [h, T.dist_self] at hvk1_dist; omega
      rw [harmonicMeasure_treeCylinder T hq hTree hReg o hvk1_ne, hvk1_dist, Nat.add_sub_cancel]
      by_cases hk0 : k = 0
      · subst hk0
        rw [Walk.getVert_zero, harmonicMeasure_treeCylinder_root T hq hTree hReg o,
          show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, hcast_inv 0,
          ← ENNReal.ofReal_sub _ (by positivity)]
        change ENNReal.ofReal _ = ENNReal.ofReal (if n = 0 then _ else _)
        simp only [hn0, ↓reduceIte, pow_zero, mul_one]; congr 1
        have hqp1 : (q : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hqp1]; ring
      · have hvk_dist : T.dist o (p.getVert k) = k := dist_uniquePath_getVert_eq hTree o x hk
        have hvk_ne : p.getVert k ≠ o := fun h ↦ by rw [h, T.dist_self] at hvk_dist; omega
        rw [harmonicMeasure_treeCylinder T hq hTree hReg o hvk_ne, hvk_dist,
          hcast_inv (k - 1), hcast_inv k, ← ENNReal.ofReal_sub _ (by positivity)]
        change ENNReal.ofReal _ = ENNReal.ofReal
          (if n = 0 then _ else if k = 0 then _ else if k = n then _ else _)
        simp only [hn0, hk0, hkn, ↓reduceIte]; congr 1
        have hpow_eq : (q : ℝ) ^ k = (q : ℝ) ^ (k - 1) * (q : ℝ) := by
          conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0), pow_succ]
        rw [hpow_eq]
        have hqp1 : (q : ℝ) + 1 ≠ 0 := by positivity
        have hq_ne : (q : ℝ) ≠ 0 := by positivity
        field_simp [hqp1, hq_ne, pow_ne_zero (k - 1) hq_ne]

/-- Measurability of `rayConfluence T o · x` on a tree `T`. -/
@[fun_prop]
theorem measurable_rayConfluence {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) (o x : V) :
    Measurable fun ω : TreeBoundary T ↦ rayConfluence T o ω x := by
  refine measurable_to_countable' fun k ↦ ?_
  change MeasurableSet {ω : TreeBoundary T | rayConfluence T o ω x = k}
  by_cases hk : k ≤ T.dist o x
  · rcases hk.eq_or_lt with rfl | hlt
    · exact (setOf_rayConfluence_eq_top hTree o x) ▸ measurableSet_treeCylinder T o x
    · exact (setOf_rayConfluence_eq_sdiff hTree o x hlt) ▸
        (measurableSet_treeCylinder T o _).diff (measurableSet_treeCylinder T o _)
  · have hempty : {ω : TreeBoundary T | rayConfluence T o ω x = k} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun heq ↦ hk (heq ▸ rayConfluence_le_dist T o ω x)
    exact hempty ▸ MeasurableSet.empty

/-- Measurability of `treeBusemann T o · x` on a tree `T`. -/
@[fun_prop]
theorem measurable_treeBusemann {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) (o x : V) :
    Measurable fun ω : TreeBoundary T ↦ treeBusemann T o ω x :=
  (measurable_of_countable (fun k : ℕ ↦ (2 * (k : ℤ) - (T.dist o x : ℤ)))).comp
    (measurable_rayConfluence hTree o x)

private lemma comp_treeBusemann_eq_sum_indicator {V α : Type*} [AddCommMonoid α]
    (T : SimpleGraph V) (o x : V) (F : ℤ → α) :
    (fun ω : TreeBoundary T ↦ F (treeBusemann T o ω x)) =
      fun ω ↦ ∑ k ∈ Finset.range (T.dist o x + 1),
        ({ω' : TreeBoundary T | rayConfluence T o ω' x = k}).indicator
          (fun _ ↦ F (2 * (k : ℤ) - (T.dist o x : ℤ))) ω := by
  funext ω; rw [Finset.sum_eq_single (rayConfluence T o ω x)]
  · simp [treeBusemann_def]
  · intro k _ hk; simp [Set.indicator_of_notMem, hk.symm]
  · exact fun hnot ↦
      (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (rayConfluence_le_dist T o ω x)))).elim

/-- Every function of `treeBusemann T o · x` is Bochner-integrable under `harmonicMeasure T o`. -/
theorem integrable_comp_treeBusemann {V E : Type*} [NormedAddCommGroup E] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) (F : ℤ → E) :
    Integrable (fun ω : TreeBoundary T ↦ F (treeBusemann T o ω x)) (harmonicMeasure T o) := by
  let hprob := isProbabilityMeasure_harmonicMeasure T hq hTree hReg o
  rw [comp_treeBusemann_eq_sum_indicator T o x F]
  exact integrable_finsetSum _ fun k _ ↦ (integrable_const _).indicator
    (measurable_rayConfluence hTree o x (MeasurableSet.singleton k))

/-- Exact finite-sum disintegration of boundary Busemann integrals on a $(q + 1)$-regular tree
(`1 ≤ q`) into the `d(o, x) + 1` confluence levels `k ∈ {0, ..., d(o, x)}`. -/
theorem integral_treeBusemann_level_sum {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 1 ≤ q)
    (hTree : T.IsTree) (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) (F : ℤ → E) :
    ∫ ω, F (treeBusemann T o ω x) ∂(harmonicMeasure T o) =
      ∑ k ∈ Finset.range (T.dist o x + 1),
        (if T.dist o x = 0 then (1 : ℝ)
         else if k = 0 then (q : ℝ) / ((q : ℝ) + 1)
         else if k = T.dist o x then (((q : ℝ) + 1) * (q : ℝ) ^ (T.dist o x - 1))⁻¹
         else ((q : ℝ) - 1) / (((q : ℝ) + 1) * (q : ℝ) ^ k)) •
          F (2 * (k : ℤ) - (T.dist o x : ℤ)) := by
  let hprob := isProbabilityMeasure_harmonicMeasure T hq hTree hReg o
  rw [comp_treeBusemann_eq_sum_indicator T o x F, integral_finsetSum]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ T.dist o x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmeas_k : MeasurableSet {ω' : TreeBoundary T | rayConfluence T o ω' x = k} :=
      measurable_rayConfluence hTree o x (MeasurableSet.singleton k)
    rw [integral_indicator hmeas_k, setIntegral_const, Measure.real,
      harmonicMeasure_rayConfluence_eq T hq hTree hReg o x hk_le]
    have hw_nonneg : 0 ≤
        (if T.dist o x = 0 then (1 : ℝ)
         else if k = 0 then (q : ℝ) / ((q : ℝ) + 1)
         else if k = T.dist o x then (((q : ℝ) + 1) * (q : ℝ) ^ (T.dist o x - 1))⁻¹
         else ((q : ℝ) - 1) / (((q : ℝ) + 1) * (q : ℝ) ^ k)) := by
      split_ifs <;> first | positivity |
        exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hq)) (by positivity)
    rw [ENNReal.toReal_ofReal hw_nonneg]
  · exact fun k _ ↦ (integrable_const _).indicator
      (measurable_rayConfluence hTree o x (MeasurableSet.singleton k))

/-- Non-vacuity witness: `TreeBoundary T` is `Nontrivial` on a $(q + 1)$-regular tree (`1 ≤ q`). -/
theorem nontrivial_treeBoundary {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) : Nontrivial (TreeBoundary T) := by
  obtain ⟨φ, -⟩ := exists_iso_regularTreeBranchGraph T hTree hReg o
  let p₀ : BranchRayCode q := (⟨0, by omega⟩, fun _ ↦ ⟨0, hq⟩)
  let p₁ : BranchRayCode q := (⟨1, by omega⟩, fun _ ↦ ⟨0, hq⟩)
  have hp_ne : p₀ ≠ p₁ := fun h ↦ by have hfst := congrArg Prod.fst h; simp [p₀, p₁] at hfst
  exact ⟨⟨TreeBoundary.map φ (branchCodeEquiv q p₀), TreeBoundary.map φ (branchCodeEquiv q p₁),
    fun heq ↦ hp_ne ((branchCodeEquiv q).injective ((TreeBoundary.map φ).injective heq))⟩⟩

end HarmonicMeasure

end SimpleGraph

end
