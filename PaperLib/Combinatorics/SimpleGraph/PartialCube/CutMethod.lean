/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Grid.GridConvex
public import PaperLib.Combinatorics.SimpleGraph.PartialCube.Wiener
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Partial Cubes, Djoković–Winkler Relation, and the Klavžar–Gutman–Mohar Cut Method

This module develops partial cubes, the Djoković–Winkler edge relation $\Theta$, flipped-coordinate
half-space decompositions, the Klavžar–Gutman–Mohar cut method for the Wiener index, and its
specialization to orthogonally (`hv`-)convex planar lattice polyominoes:

1. **Partial cubes & Djoković–Winkler relation**: `PaperLib.SimpleGraph.IsPartialCube`,
   connectivity, bipartiteness, finiteness, convex heredity, the $K_3$ non-partial-cube witness,
   $\Theta$ (`PaperLib.SimpleGraph.djokovicWinkler`), its transitive closure $\Theta^*$
   (`PaperLib.SimpleGraph.djokovicWinklerStar`), `PaperLib.SimpleGraph.ThetaClass`, and
   `PaperLib.SimpleGraph.thetaClassEdgeSet`.
2. **Flipped-coordinate characterization & convex two-component split**: unique flipped coordinate
   `PaperLib.SimpleGraph.IsIsometricEmbedding.hypercubeEdgeCoord`, coordinate characterization of
   $\Theta$, $\Theta^* = \Theta$ on partial cubes, geodesic convexity of coordinate fibers, and the
   exact two-component convex split of `G.deleteEdges (thetaClassEdgeSet G F)` (`Nat.card = 2`).
3. **Klavžar–Gutman–Mohar cut method**: unordered `∑ᶠ` / `∏ᶠ` form
   (`PaperLib.SimpleGraph.IsPartialCube.wienerIndex_eq_finsum_thetaClass`), component-pair existence
   (`PaperLib.SimpleGraph.IsPartialCube.exists_thetaClass_components`), and indexed `Fin k` form
   (`PaperLib.SimpleGraph.IsPartialCube.wienerIndex_eq_sum_thetaClass_components`).
4. **Orthogonally convex grid polyominoes (`PaperLib.Combinatorics.Grid`)**: partial-cube structure
   of `Combinatorics.Grid.polyominoGraph P`, elementary cuts
   `PaperLib.Combinatorics.Grid.horizStepCut` and `PaperLib.Combinatorics.Grid.vertStepCut`,
   bijection of `ThetaClass (polyominoGraph P)` with the $W + H$ cuts (`Nat.card = W + H`), and the
   five-cell non-tree `hv`-convex pentomino benchmark (`wienerIndex = 16`).

## Main declarations

- `PaperLib.SimpleGraph.IsPartialCube`, `PaperLib.SimpleGraph.isPartialCube_hypercubeGraph`,
  `PaperLib.SimpleGraph.isPartialCube_bot_of_subsingleton`,
  `PaperLib.SimpleGraph.IsPartialCube.preconnected`,
  `PaperLib.SimpleGraph.IsPartialCube.connected`,
  `PaperLib.SimpleGraph.IsPartialCube.isBipartite`,
  `PaperLib.SimpleGraph.IsPartialCube.finite`, `PaperLib.SimpleGraph.Iso.isPartialCube_iff`,
  `PaperLib.SimpleGraph.IsGeodesicallyConvexSet.isPartialCube_induce`,
  `PaperLib.SimpleGraph.not_isPartialCube_completeGraph_fin_three`.
- `PaperLib.SimpleGraph.djokovicWinkler`, `PaperLib.SimpleGraph.djokovicWinklerStar`,
  `PaperLib.SimpleGraph.thetaSetoid`, `PaperLib.SimpleGraph.ThetaClass`,
  `PaperLib.SimpleGraph.thetaClassEdgeSet`,
  `PaperLib.SimpleGraph.IsIsometricEmbedding.hypercubeEdgeCoord`,
  `PaperLib.SimpleGraph.IsIsometricEmbedding.djokovicWinkler_iff_hypercubeEdgeCoord_eq`,
  `PaperLib.SimpleGraph.IsPartialCube.djokovicWinkler_trans`,
  `PaperLib.SimpleGraph.IsPartialCube.equivalence_djokovicWinkler`,
  `PaperLib.SimpleGraph.IsPartialCube.djokovicWinklerStar_eq`,
  `PaperLib.SimpleGraph.IsPartialCube.thetaClass_eq_iff`.
- `PaperLib.SimpleGraph.IsIsometricEmbedding.thetaClassCoord`,
  `PaperLib.SimpleGraph.IsIsometricEmbedding.isGeodesicallyConvexSet_fiber`,
  `PaperLib.SimpleGraph.IsIsometricEmbedding.deleteEdgesThetaClassComponentEquivBool`,
  `PaperLib.SimpleGraph.IsPartialCube.card_connectedComponent_deleteEdges_thetaClassEdgeSet`,
  `PaperLib.SimpleGraph.IsPartialCube.isGeodesicallyConvexSet_supp_deleteEdges_thetaClassEdgeSet`.
- `PaperLib.SimpleGraph.IsIsometricEmbedding.wienerIndex_eq_sum_fiber_ncard`,
  `PaperLib.SimpleGraph.IsPartialCube.wienerIndex_eq_finsum_thetaClass`,
  `PaperLib.SimpleGraph.IsPartialCube.exists_thetaClass_components`,
  `PaperLib.SimpleGraph.IsPartialCube.wienerIndex_eq_sum_thetaClass_components`.
- `PaperLib.Combinatorics.Grid.IsHVConvex.isPartialCube_polyominoGraph`,
  `PaperLib.Combinatorics.Grid.IsHVConvex.wienerIndex_polyominoGraph_eq_cut_sum`,
  `PaperLib.Combinatorics.Grid.horizStepCut`, `PaperLib.Combinatorics.Grid.vertStepCut`,
  `PaperLib.Combinatorics.Grid.IsHVConvex.polyominoThetaClassEquiv`,
  `PaperLib.Combinatorics.Grid.IsHVConvex.card_thetaClass_polyominoGraph`,
  `PaperLib.Combinatorics.Grid.IsHVConvex.card_thetaClass_polyominoGraph_eq_proj`,
  `PaperLib.Combinatorics.Grid.pendantSquareFive`,
  `PaperLib.Combinatorics.Grid.wienerIndex_polyominoGraph_pendantSquareFive`.

## References
- D. Ž. Djoković, *Distance-preserving subgraphs of hypercubes*, J. Combin. Theory Ser. B
  **14** (1973), 263--267, doi:10.1016/0095-8956(73)90010-5.
- P. M. Winkler, *Isometric embedding in products of complete graphs*, Discrete Appl. Math.
  **7** (1984), 221--225, doi:10.1016/0166-218x(84)90069-6.
- S. Klavžar, I. Gutman, and B. Mohar, *Labeling of benzenoid systems which reflects the
  vertex-distance relations*, J. Chem. Inf. Comput. Sci. **35** (1995), 590--593,
  doi:10.1021/ci00025a030.
- R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press,
  2011, doi:10.1201/b10959.
* S. Prabhu, Sandi Klavžar, M. Anitha, M. Arulperumjothi, Paul Manuel, *Wiener and Average
  Distance of Irregular Square-Cell Configuration*, arXiv:2604.08992 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Partial Cubes and the Djoković–Winkler Relation -/
section PartialCubeAndTheta
/-- A simple graph `G` is a *partial cube* if it embeds isometrically into `hypercubeGraph n`. -/
@[expose] def IsPartialCube {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (f : V → (Fin n → Bool)), IsIsometricEmbedding G (hypercubeGraph n) f

theorem isPartialCube_def {V : Type*} (G : SimpleGraph V) :
    IsPartialCube G =
      ∃ (n : ℕ) (f : V → (Fin n → Bool)), IsIsometricEmbedding G (hypercubeGraph n) f := rfl

@[grind =] theorem isPartialCube_iff {V : Type*} {G : SimpleGraph V} :
    IsPartialCube G ↔
      ∃ (n : ℕ) (f : V → (Fin n → Bool)), IsIsometricEmbedding G (hypercubeGraph n) f := Iff.rfl

/-- Every hypercube graph `hypercubeGraph n` is a partial cube. -/
theorem isPartialCube_hypercubeGraph (n : ℕ) : IsPartialCube (hypercubeGraph n) :=
  ⟨n, id, isIsometricEmbedding_id (hypercubeGraph n)⟩

/-- The edgeless graph `⊥` on a subsingleton vertex type is a partial cube. -/
theorem isPartialCube_bot_of_subsingleton {V : Type*} [Subsingleton V] :
    IsPartialCube (⊥ : SimpleGraph V) :=
  ⟨0, fun _ ↦ Fin.elim0, fun u v ↦ by obtain rfl := Subsingleton.elim u v; simp⟩

/-- Every partial cube is preconnected. -/
theorem IsPartialCube.preconnected {V : Type*} {G : SimpleGraph V} (hG : IsPartialCube G) :
    G.Preconnected := let ⟨n, _, hf⟩ := hG; hf.preconnected (preconnected_hypercubeGraph n)

/-- Every partial cube on a nonempty vertex type is connected. -/
theorem IsPartialCube.connected {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (hG : IsPartialCube G) : G.Connected := ⟨hG.preconnected⟩

/-- Every partial cube is bipartite. -/
theorem IsPartialCube.isBipartite {V : Type*} {G : SimpleGraph V} (hG : IsPartialCube G) :
    G.IsBipartite := let ⟨n, _, hf⟩ := hG; hf.isBipartite (isBipartite_hypercubeGraph n)

/-- Every partial cube has a finite vertex type. -/
theorem IsPartialCube.finite {V : Type*} {G : SimpleGraph V} (hG : IsPartialCube G) : Finite V :=
  let ⟨_, _, hf⟩ := hG; Finite.of_injective _ hf.injective

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsPartialCube`. -/
theorem Iso.isPartialCube_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsPartialCube G ↔ IsPartialCube H :=
  ⟨fun ⟨n, f, hf⟩ ↦ ⟨n, f ∘ e.symm, hf.comp (Iso.isIsometricEmbedding e.symm)⟩,
    fun ⟨n, f, hf⟩ ↦ ⟨n, f ∘ e, hf.comp (Iso.isIsometricEmbedding e)⟩⟩

/-- Every isometric induced subgraph of a partial cube is a partial cube. -/
theorem IsIsometricSet.isPartialCube_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsIsometricSet G S) (hG : IsPartialCube G) : IsPartialCube (G.induce S) :=
  let ⟨n, f, hf⟩ := hG; ⟨n, f ∘ Subtype.val, hf.comp hS.isIsometricEmbedding⟩

/-- Every geodesically convex induced subgraph of a partial cube is a partial cube. -/
theorem IsGeodesicallyConvexSet.isPartialCube_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsGeodesicallyConvexSet G S) (hG : IsPartialCube G) : IsPartialCube (G.induce S) :=
  hS.isIsometricSet.isPartialCube_induce hG

/-- The complete graph $K_3$ on `Fin 3` is **not** a partial cube because it is not bipartite. -/
theorem not_isPartialCube_completeGraph_fin_three : ¬ IsPartialCube (⊤ : SimpleGraph (Fin 3)) := by
  intro hG; obtain ⟨c⟩ := hG.isBipartite
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide); omega

/-- The *Djoković–Winkler relation* `Θ` on `G.edgeSet`: `e₁ = s(w, x)` and `e₂ = s(y, z)` satisfy
`djokovicWinkler G e₁ e₂` if `G.dist w y + G.dist x z ≠ G.dist w z + G.dist x y`. -/
@[expose] def djokovicWinkler {V : Type*} (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) : Prop :=
  ∃ w x y z : V, e₁.val = s(w, x) ∧ e₂.val = s(y, z) ∧
    G.dist w y + G.dist x z ≠ G.dist w z + G.dist x y

theorem djokovicWinkler_def {V : Type*} (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    djokovicWinkler G e₁ e₂ = (∃ w x y z : V, e₁.val = s(w, x) ∧ e₂.val = s(y, z) ∧
      G.dist w y + G.dist x z ≠ G.dist w z + G.dist x y) := rfl

private lemma dist_cross_ne_congr {V : Type*} (G : SimpleGraph V) {w x y z w' x' y' z' : V}
    (h₁ : (s(w, x) : Sym2 V) = s(w', x')) (h₂ : (s(y, z) : Sym2 V) = s(y', z'))
    (hne : G.dist w y + G.dist x z ≠ G.dist w z + G.dist x y) :
    G.dist w' y' + G.dist x' z' ≠ G.dist w' z' + G.dist x' y' := by
  rcases Sym2.eq_iff.mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.mp h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Universal endpoint-ordering characterization of `PaperLib.SimpleGraph.djokovicWinkler`. -/
theorem djokovicWinkler_forall {V : Type*} {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    djokovicWinkler G e₁ e₂ ↔ ∀ w x y z : V, e₁.val = s(w, x) → e₂.val = s(y, z) →
      G.dist w y + G.dist x z ≠ G.dist w z + G.dist x y := by
  refine ⟨fun ⟨w₀, x₀, y₀, z₀, he₁, he₂, hne⟩ w x y z hw hy ↦
    dist_cross_ne_congr G (he₁.symm.trans hw) (he₂.symm.trans hy) hne, fun h ↦ ?_⟩
  rcases e₁ with ⟨a, _⟩; rcases e₂ with ⟨b, _⟩
  induction a using Sym2.ind with | _ w x =>
  induction b using Sym2.ind with | _ y z => exact ⟨w, x, y, z, rfl, rfl, h w x y z rfl rfl⟩

@[simp, grind =] theorem djokovicWinkler_mk {V : Type*} {G : SimpleGraph V} {w x y z : V}
    (h₁ : s(w, x) ∈ G.edgeSet) (h₂ : s(y, z) ∈ G.edgeSet) :
    djokovicWinkler G ⟨s(w, x), h₁⟩ ⟨s(y, z), h₂⟩ ↔
      G.dist w y + G.dist x z ≠ G.dist w z + G.dist x y :=
  ⟨fun h ↦ djokovicWinkler_forall.mp h w x y z rfl rfl, fun h ↦ ⟨w, x, y, z, rfl, rfl, h⟩⟩

/-- The Djoković–Winkler relation `Θ` is reflexive on `G.edgeSet` for every simple graph `G`. -/
theorem djokovicWinkler_refl {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    djokovicWinkler G e e := by
  rcases e with ⟨a, ha⟩; induction a using Sym2.ind with | _ w x =>
  have hadj : G.Adj w x := G.mem_edgeSet.mp ha
  rw [djokovicWinkler_mk, G.dist_self, G.dist_self, G.dist_eq_one_iff_adj.mpr hadj,
    G.dist_eq_one_iff_adj.mpr hadj.symm]; decide

/-- The Djoković–Winkler relation `Θ` is symmetric on `G.edgeSet` for every simple graph `G`. -/
theorem djokovicWinkler_symm {V : Type*} {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (h : djokovicWinkler G e₁ e₂) : djokovicWinkler G e₂ e₁ := by
  obtain ⟨w, x, y, z, he₁, he₂, hne⟩ := h
  have : G.dist y w = G.dist w y := G.dist_comm; have : G.dist z x = G.dist x z := G.dist_comm
  have : G.dist y x = G.dist x y := G.dist_comm; have : G.dist z w = G.dist w z := G.dist_comm
  exact ⟨y, z, w, x, he₂, he₁, by omega⟩

/-- The transitive closure `Θ*` of the Djoković–Winkler relation `Θ` on `G.edgeSet`. -/
@[expose] def djokovicWinklerStar {V : Type*} (G : SimpleGraph V) : G.edgeSet → G.edgeSet → Prop :=
  Relation.TransGen (djokovicWinkler G)

theorem djokovicWinklerStar_def {V : Type*} (G : SimpleGraph V) :
    djokovicWinklerStar G = Relation.TransGen (djokovicWinkler G) := rfl

/-- Reflexivity of `PaperLib.SimpleGraph.djokovicWinklerStar`. -/
theorem djokovicWinklerStar_refl {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    djokovicWinklerStar G e e := Relation.TransGen.single (djokovicWinkler_refl G e)

/-- Symmetry of `PaperLib.SimpleGraph.djokovicWinklerStar`. -/
theorem djokovicWinklerStar_symm {V : Type*} {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (h : djokovicWinklerStar G e₁ e₂) : djokovicWinklerStar G e₂ e₁ := by
  induction h with
  | single h₁ => exact Relation.TransGen.single (djokovicWinkler_symm h₁)
  | tail _ h₂ ih => exact Relation.TransGen.head (djokovicWinkler_symm h₂) ih

/-- Transitivity of `PaperLib.SimpleGraph.djokovicWinklerStar`. -/
theorem djokovicWinklerStar_trans {V : Type*} {G : SimpleGraph V} {e₁ e₂ e₃ : G.edgeSet}
    (h₁₂ : djokovicWinklerStar G e₁ e₂) (h₂₃ : djokovicWinklerStar G e₂ e₃) :
    djokovicWinklerStar G e₁ e₃ := h₁₂.trans h₂₃

/-- `PaperLib.SimpleGraph.djokovicWinklerStar` is an equivalence relation on `G.edgeSet`. -/
theorem equivalence_djokovicWinklerStar {V : Type*} (G : SimpleGraph V) :
    Equivalence (djokovicWinklerStar G) :=
  ⟨djokovicWinklerStar_refl G, djokovicWinklerStar_symm, djokovicWinklerStar_trans⟩

/-- The `Setoid` on `G.edgeSet` induced by `PaperLib.SimpleGraph.djokovicWinklerStar` (`Θ*`). -/
@[expose] def thetaSetoid {V : Type*} (G : SimpleGraph V) : Setoid G.edgeSet :=
  ⟨djokovicWinklerStar G, equivalence_djokovicWinklerStar G⟩

theorem thetaSetoid_def {V : Type*} (G : SimpleGraph V) :
    thetaSetoid G = ⟨djokovicWinklerStar G, equivalence_djokovicWinklerStar G⟩ := rfl

@[simp, grind =] theorem thetaSetoid_rel {V : Type*} {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    thetaSetoid G e₁ e₂ ↔ djokovicWinklerStar G e₁ e₂ := Iff.rfl

/-- The quotient type `E(G) / Θ*` of `Θ*`-equivalence classes of edges of `G`. -/
@[expose] def ThetaClass {V : Type*} (G : SimpleGraph V) : Type _ := Quotient (thetaSetoid G)

/-- Over a finite vertex type, `ThetaClass G` is finite. -/
instance instFiniteThetaClass {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite (ThetaClass G) :=
  Quot.finite _

/-- The set of edges `e ∈ G.edgeSet` belonging to a given `Θ*`-class `F : ThetaClass G`. -/
@[expose] def thetaClassEdgeSet {V : Type*} (G : SimpleGraph V) (F : ThetaClass G) :
    Set (Sym2 V) :=
  {e : Sym2 V | ∃ he : e ∈ G.edgeSet, (⟦⟨e, he⟩⟧ : ThetaClass G) = F}

theorem thetaClassEdgeSet_def {V : Type*} (G : SimpleGraph V) (F : ThetaClass G) :
    thetaClassEdgeSet G F =
      {e : Sym2 V | ∃ he : e ∈ G.edgeSet, (⟦⟨e, he⟩⟧ : ThetaClass G) = F} := rfl

@[grind =] theorem mem_thetaClassEdgeSet_iff {V : Type*} {G : SimpleGraph V}
    {F : ThetaClass G} {e : Sym2 V} :
    e ∈ thetaClassEdgeSet G F ↔ ∃ he : e ∈ G.edgeSet, (⟦⟨e, he⟩⟧ : ThetaClass G) = F := Iff.rfl

/-- Every `Θ*`-class edge set is a subset of `G.edgeSet`. -/
theorem thetaClassEdgeSet_subset_edgeSet {V : Type*} (G : SimpleGraph V) (F : ThetaClass G) :
    thetaClassEdgeSet G F ⊆ G.edgeSet := fun _ ⟨he, _⟩ ↦ he

/-- Every `Θ*`-class `F : ThetaClass G` has a nonempty underlying edge set. -/
theorem nonempty_thetaClassEdgeSet {V : Type*} (G : SimpleGraph V) (F : ThetaClass G) :
    (thetaClassEdgeSet G F).Nonempty := Quotient.inductionOn F fun e ↦ ⟨e.val, e.property, rfl⟩
end PartialCubeAndTheta

/-! ### 2. Flipped-Coordinate Characterization, `Θ* = Θ`, and Convex Two-Component Split -/
section HypercubeEmbedding
variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {f : V → (Fin n → Bool)}
/-- Along an isometric embedding `hf` into `hypercubeGraph n`, every edge `e : G.edgeSet` flips a
unique coordinate in `Fin n`, independent of endpoint ordering. -/
theorem IsIsometricEmbedding.existsUnique_hypercubeEdgeCoord
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (e : G.edgeSet) :
    ∃! i : Fin n, ∀ u v : V, e.val = s(u, v) → f u i ≠ f v i := by
  rcases e with ⟨a, ha⟩; induction a using Sym2.ind with | _ u₀ v₀ =>
  obtain ⟨i, hne, huniq⟩ :=
    hypercubeGraph_adj_iff_existsUnique.mp (hf.adj_iff.mp (G.mem_edgeSet.mp ha))
  have hiff : ∀ j : Fin n, (∀ u v : V, (s(u₀, v₀) : Sym2 V) = s(u, v) → f u j ≠ f v j) ↔
      f u₀ j ≠ f v₀ j := fun j ↦
    ⟨fun h ↦ h u₀ v₀ rfl, fun hj u v huv ↦ by
      rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hj, hj.symm]⟩
  exact ⟨i, (hiff i).mpr hne, fun j hj ↦ huniq j ((hiff j).mp hj)⟩

/-- The unique coordinate in `Fin n` flipped across `e : G.edgeSet` under `hf`. -/
@[expose] noncomputable def IsIsometricEmbedding.hypercubeEdgeCoord
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (e : G.edgeSet) : Fin n :=
  (hf.existsUnique_hypercubeEdgeCoord e).choose

/-- The coordinate `hf.hypercubeEdgeCoord e` differs across the endpoints of `e`. -/
theorem IsIsometricEmbedding.hypercubeEdgeCoord_spec
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (e : G.edgeSet) {u v : V}
    (huv : e.val = s(u, v)) : f u (hf.hypercubeEdgeCoord e) ≠ f v (hf.hypercubeEdgeCoord e) :=
  (hf.existsUnique_hypercubeEdgeCoord e).choose_spec.1 u v huv

/-- Uniqueness characterization of `IsIsometricEmbedding.hypercubeEdgeCoord`. -/
theorem IsIsometricEmbedding.hypercubeEdgeCoord_eq_iff
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) {u v : V} (h : s(u, v) ∈ G.edgeSet)
    (i : Fin n) : hf.hypercubeEdgeCoord ⟨s(u, v), h⟩ = i ↔ f u i ≠ f v i := by
  refine ⟨fun hi ↦ hi ▸ hf.hypercubeEdgeCoord_spec ⟨s(u, v), h⟩ rfl, fun hne ↦ ?_⟩
  symm; refine (hf.existsUnique_hypercubeEdgeCoord ⟨s(u, v), h⟩).choose_spec.2 i fun _ _ huv ↦ ?_
  rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hne, hne.symm]

/-- Every coordinate `j ≠ hf.hypercubeEdgeCoord e` agrees across the endpoints of `e`. -/
theorem IsIsometricEmbedding.apply_eq_of_ne_hypercubeEdgeCoord
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) {e : G.edgeSet} {u v : V}
    (huv : e.val = s(u, v)) {j : Fin n} (hj : j ≠ hf.hypercubeEdgeCoord e) : f u j = f v j := by
  by_contra hne; rcases e with ⟨a, ha⟩; dsimp only at huv; subst huv
  exact hj ((hf.hypercubeEdgeCoord_eq_iff ha j).mpr hne).symm

/-- **Flipped-Coordinate Characterization of `Θ`**: along any isometric embedding `hf` of `G` into
`hypercubeGraph n`, two edges satisfy `djokovicWinkler G e₁ e₂` iff they flip the same coordinate.
-/
theorem IsIsometricEmbedding.djokovicWinkler_iff_hypercubeEdgeCoord_eq
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) {e₁ e₂ : G.edgeSet} :
    djokovicWinkler G e₁ e₂ ↔ hf.hypercubeEdgeCoord e₁ = hf.hypercubeEdgeCoord e₂ := by
  rcases e₁ with ⟨a, h₁⟩; rcases e₂ with ⟨b, h₂⟩
  induction a using Sym2.ind with | _ w x =>
  induction b using Sym2.ind with | _ y z =>
  rw [djokovicWinkler_mk]
  set i₁ := hf.hypercubeEdgeCoord ⟨s(w, x), h₁⟩; set i₂ := hf.hypercubeEdgeCoord ⟨s(y, z), h₂⟩
  let bit : Bool → Bool → ℤ := fun p q ↦ if p ≠ q then 1 else 0
  have hdist : ∀ p q : V, (G.dist p q : ℤ) = ∑ k : Fin n, bit (f p k) (f q k) := fun p q ↦ by
    rw [hf.dist_eq, dist_hypercubeGraph, hammingDist, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases h : f p k ≠ f q k <;> simp [bit, h]
  let term : Fin n → ℤ := fun k ↦
    bit (f w k) (f y k) + bit (f x k) (f z k) - bit (f w k) (f z k) - bit (f x k) (f y k)
  have hne_iff : G.dist w y + G.dist x z ≠ G.dist w z + G.dist x y ↔ ∑ k : Fin n, term k ≠ 0 := by
    have hsum : ∑ k : Fin n, term k =
        ((G.dist w y : ℤ) + G.dist x z) - ((G.dist w z : ℤ) + G.dist x y) := by
      simp only [hdist, term, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
    refine ⟨fun h h0 ↦ h (by exact_mod_cast (by omega :
      (G.dist w y : ℤ) + G.dist x z = G.dist w z + G.dist x y)), fun h heq ↦ h ?_⟩
    have : (G.dist w y : ℤ) + G.dist x z = G.dist w z + G.dist x y := by exact_mod_cast heq
    rw [hsum]; omega
  rw [hne_iff]
  have hz₁ : ∀ k : Fin n, k ≠ i₁ → term k = 0 := fun k hk ↦ by
    simp only [term, hf.apply_eq_of_ne_hypercubeEdgeCoord rfl hk]; ring
  have hz₂ : ∀ k : Fin n, k ≠ i₂ → term k = 0 := fun k hk ↦ by
    simp only [term, hf.apply_eq_of_ne_hypercubeEdgeCoord rfl hk]; ring
  by_cases hi : i₁ = i₂
  · refine ⟨fun _ ↦ hi, fun _ ↦ ?_⟩
    rw [Finset.sum_eq_single i₁ (fun k _ hk ↦ hz₁ k hk) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hwx : f w i₁ ≠ f x i₁ := hf.hypercubeEdgeCoord_spec ⟨s(w, x), h₁⟩ rfl
    have hyz : f y i₁ ≠ f z i₁ := hi ▸ hf.hypercubeEdgeCoord_spec ⟨s(y, z), h₂⟩ rfl
    dsimp only [term, bit]
    cases hw : f w i₁ <;> cases hx : f x i₁ <;> cases hy : f y i₁ <;> cases hz : f z i₁ <;>
      simp_all
  · refine ⟨fun hsum ↦ (hsum (Finset.sum_eq_zero fun k _ ↦ ?_)).elim, fun h ↦ (hi h).elim⟩
    by_cases hk : k = i₁; exacts [hz₂ k (hk ▸ hi), hz₁ k hk]
end HypercubeEmbedding

section PartialCubeThetaEquivalence
variable {V : Type*} {G : SimpleGraph V}
/-- On any partial cube `G`, the Djoković–Winkler relation `Θ` is transitive. -/
theorem IsPartialCube.djokovicWinkler_trans (hG : IsPartialCube G) {e₁ e₂ e₃ : G.edgeSet}
    (h₁₂ : djokovicWinkler G e₁ e₂) (h₂₃ : djokovicWinkler G e₂ e₃) :
    djokovicWinkler G e₁ e₃ := by
  obtain ⟨n, f, hf⟩ := hG
  rw [hf.djokovicWinkler_iff_hypercubeEdgeCoord_eq] at h₁₂ h₂₃ ⊢; exact h₁₂.trans h₂₃

/-- On any partial cube `G`, `djokovicWinkler G` is an equivalence relation on `G.edgeSet`. -/
theorem IsPartialCube.equivalence_djokovicWinkler (hG : IsPartialCube G) :
    Equivalence (djokovicWinkler G) :=
  ⟨djokovicWinkler_refl G, djokovicWinkler_symm, hG.djokovicWinkler_trans⟩

/-- On any partial cube `G`, `djokovicWinklerStar G = djokovicWinkler G` (`Θ* = Θ`). -/
theorem IsPartialCube.djokovicWinklerStar_eq (hG : IsPartialCube G) :
    djokovicWinklerStar G = djokovicWinkler G := by
  ext e₁ e₂; refine ⟨fun h ↦ ?_, Relation.TransGen.single⟩
  induction h with
  | single h₁ => exact h₁
  | tail _ h₂ ih => exact hG.djokovicWinkler_trans ih h₂

/-- On any partial cube `G`, `(⟦e₁⟧ : ThetaClass G) = ⟦e₂⟧ ↔ djokovicWinkler G e₁ e₂`. -/
theorem IsPartialCube.thetaClass_eq_iff (hG : IsPartialCube G) {e₁ e₂ : G.edgeSet} :
    (⟦e₁⟧ : ThetaClass G) = ⟦e₂⟧ ↔ djokovicWinkler G e₁ e₂ := by
  rw [Quotient.eq (r := thetaSetoid G), thetaSetoid_rel, hG.djokovicWinklerStar_eq]
end PartialCubeThetaEquivalence

section HypercubeSplit
variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {f : V → (Fin n → Bool)}
/-- Injective coordinate map on `ThetaClass G` induced by `hf.hypercubeEdgeCoord`. -/
@[expose] noncomputable def IsIsometricEmbedding.thetaClassCoord
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) : ThetaClass G → Fin n :=
  Quotient.lift hf.hypercubeEdgeCoord fun _ _ h ↦
    hf.djokovicWinkler_iff_hypercubeEdgeCoord_eq.mp
      ((IsPartialCube.djokovicWinklerStar_eq ⟨n, f, hf⟩) ▸ h)

@[simp, grind =] theorem IsIsometricEmbedding.thetaClassCoord_mk
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (e : G.edgeSet) :
    hf.thetaClassCoord ⟦e⟧ = hf.hypercubeEdgeCoord e := rfl

/-- Different `Θ`-classes flip distinct coordinates in `Fin n`. -/
theorem IsIsometricEmbedding.thetaClassCoord_injective
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) : Function.Injective hf.thetaClassCoord := by
  intro F₁ F₂; induction F₁ using Quotient.inductionOn with | _ e₁ =>
  induction F₂ using Quotient.inductionOn with | _ e₂ =>
  exact fun h ↦ (IsPartialCube.thetaClass_eq_iff ⟨n, f, hf⟩).mpr
    (hf.djokovicWinkler_iff_hypercubeEdgeCoord_eq.mpr h)

/-- A coordinate `i : Fin n` lies in `Set.range hf.thetaClassCoord` iff `i` is active on `V`. -/
theorem IsIsometricEmbedding.mem_range_thetaClassCoord_iff
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) {i : Fin n} :
    i ∈ Set.range hf.thetaClassCoord ↔ ∃ u v : V, f u i ≠ f v i := by
  constructor
  · rintro ⟨F, rfl⟩; induction F using Quotient.inductionOn with | _ e =>
    rcases e with ⟨a, ha⟩; induction a using Sym2.ind with | _ u v =>
    exact ⟨u, v, hf.hypercubeEdgeCoord_spec ⟨s(u, v), ha⟩ rfl⟩
  · rintro ⟨u, v, hne⟩; obtain ⟨p⟩ := hf.preconnected (preconnected_hypercubeGraph n) u v
    induction p with
    | nil => exact (hne rfl).elim
    | @cons a b _ hadj _ ih =>
      by_cases hab : f a i ≠ f b i
      · exact ⟨⟦⟨s(a, b), G.mem_edgeSet.mpr hadj⟩⟧,
          (hf.hypercubeEdgeCoord_eq_iff (G.mem_edgeSet.mpr hadj) i).mpr hab⟩
      · push Not at hab; exact ih (hab ▸ hne)

/-- Every coordinate half-space `{w : V | f w i = b}` is geodesically convex in `G`. -/
theorem IsIsometricEmbedding.isGeodesicallyConvexSet_fiber
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (i : Fin n) (b : Bool) :
    IsGeodesicallyConvexSet G {w : V | f w i = b} := by
  rw [Preconnected.isGeodesicallyConvexSet_iff_dist
    (hf.preconnected (preconnected_hypercubeGraph n))]
  intro u v x hu hv hd
  simp only [hf.dist_eq, dist_hypercubeGraph, hammingDist, Finset.card_filter,
    ← Finset.sum_add_distrib] at hd
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin n)), (if f u k ≠ f v k then 1 else 0) ≤
      (if f u k ≠ f x k then 1 else 0) + (if f x k ≠ f v k then 1 else 0) := fun k _ ↦ by
    cases f u k <;> cases f x k <;> cases f v k <;> decide
  have hi := (Finset.sum_eq_sum_iff_of_le hle).mp hd i (Finset.mem_univ i)
  have hu' : f u i = b := hu; have hv' : f v i = b := hv
  rw [hu', hv'] at hi; change f x i = b; cases hxi : f x i <;> cases b <;> simp_all

/-- For every `F : ThetaClass G` and `b : Bool`, `{w | f w (hf.thetaClassCoord F) = b}` is
nonempty. -/
theorem IsIsometricEmbedding.nonempty_fiber_thetaClassCoord
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (F : ThetaClass G) (b : Bool) :
    {w : V | f w (hf.thetaClassCoord F) = b}.Nonempty := by
  obtain ⟨u, v, hne⟩ := hf.mem_range_thetaClassCoord_iff.mp ⟨F, rfl⟩
  by_cases hub : f u (hf.thetaClassCoord F) = b
  · exact ⟨u, hub⟩
  · refine ⟨v, ?_⟩
    cases hfu : f u (hf.thetaClassCoord F) <;> cases hfv : f v (hf.thetaClassCoord F) <;>
      cases b <;> simp_all

/-- For every `F : ThetaClass G`, the `false` and `true` coordinate fibers at
`hf.thetaClassCoord F` are disjoint. -/
theorem IsIsometricEmbedding.disjoint_fiber_thetaClassCoord
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (F : ThetaClass G) :
    Disjoint {w : V | f w (hf.thetaClassCoord F) = false}
      {w : V | f w (hf.thetaClassCoord F) = true} :=
  Set.disjoint_left.mpr fun _ h₀ h₁ ↦ Bool.false_ne_true (h₀.symm.trans h₁)

/-- For every `F : ThetaClass G`, the `false` and `true` coordinate fibers at
`hf.thetaClassCoord F` partition `Set.univ`. -/
theorem IsIsometricEmbedding.fiber_thetaClassCoord_false_union_true
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (F : ThetaClass G) :
    {w : V | f w (hf.thetaClassCoord F) = false} ∪
      {w : V | f w (hf.thetaClassCoord F) = true} = Set.univ := by
  ext w; cases f w (hf.thetaClassCoord F) <;> simp

/-- The induced subgraph on `{w : V | f w (hf.thetaClassCoord F) = b}` is connected. -/
theorem IsIsometricEmbedding.connected_induce_fiber_thetaClassCoord
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (F : ThetaClass G) (b : Bool) :
    (G.induce {w : V | f w (hf.thetaClassCoord F) = b}).Connected :=
  (hf.isGeodesicallyConvexSet_fiber (hf.thetaClassCoord F) b).connected_induce
    (hf.nonempty_fiber_thetaClassCoord F b) (hf.preconnected (preconnected_hypercubeGraph n))

/-- `s(u, v) ∈ thetaClassEdgeSet G F` iff `G.Adj u v` and `u, v` differ at `hf.thetaClassCoord F`.
-/
theorem IsIsometricEmbedding.mem_thetaClassEdgeSet_iff
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (F : ThetaClass G) {u v : V} :
    s(u, v) ∈ thetaClassEdgeSet G F ↔
      G.Adj u v ∧ f u (hf.thetaClassCoord F) ≠ f v (hf.thetaClassCoord F) := by
  rw [PaperLib.SimpleGraph.mem_thetaClassEdgeSet_iff]
  refine ⟨fun ⟨he, hF⟩ ↦ ⟨G.mem_edgeSet.mp he, ?_⟩, fun ⟨hadj, hne⟩ ↦ ?_⟩
  · rw [← hF, hf.thetaClassCoord_mk]; exact hf.hypercubeEdgeCoord_spec ⟨s(u, v), he⟩ rfl
  · refine ⟨G.mem_edgeSet.mpr hadj, hf.thetaClassCoord_injective ?_⟩
    rw [hf.thetaClassCoord_mk]
    exact (hf.hypercubeEdgeCoord_eq_iff (G.mem_edgeSet.mpr hadj) _).mpr hne

/-- `thetaClassEdgeSet G F` is the exact edge cut between the `false` and `true` coordinate fibers.
-/
theorem IsIsometricEmbedding.mem_thetaClassEdgeSet_iff_cut
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (F : ThetaClass G) {u v : V} :
    s(u, v) ∈ thetaClassEdgeSet G F ↔ G.Adj u v ∧
      ((u ∈ {w : V | f w (hf.thetaClassCoord F) = false} ∧
          v ∈ {w : V | f w (hf.thetaClassCoord F) = true}) ∨
        (u ∈ {w : V | f w (hf.thetaClassCoord F) = true} ∧
          v ∈ {w : V | f w (hf.thetaClassCoord F) = false})) := by
  rw [hf.mem_thetaClassEdgeSet_iff]; refine and_congr_right fun _ ↦ ?_
  simp only [Set.mem_ofPred_eq]
  cases f u (hf.thetaClassCoord F) <;> cases f v (hf.thetaClassCoord F) <;> decide

/-- Adjacency in `G.deleteEdges (thetaClassEdgeSet G F)` holds iff `G.Adj u v` and `u, v` agree at
coordinate `hf.thetaClassCoord F`. -/
theorem IsIsometricEmbedding.deleteEdges_thetaClassEdgeSet_adj_iff
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (F : ThetaClass G) {u v : V} :
    (G.deleteEdges (thetaClassEdgeSet G F)).Adj u v ↔
      G.Adj u v ∧ f u (hf.thetaClassCoord F) = f v (hf.thetaClassCoord F) := by
  rw [deleteEdges_adj, hf.mem_thetaClassEdgeSet_iff]; tauto

/-- Reachability in `G.deleteEdges (thetaClassEdgeSet G F)` iff equality at `hf.thetaClassCoord F`.
-/
theorem IsIsometricEmbedding.reachable_deleteEdges_thetaClassEdgeSet_iff
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (F : ThetaClass G) {u v : V} :
    (G.deleteEdges (thetaClassEdgeSet G F)).Reachable u v ↔
      f u (hf.thetaClassCoord F) = f v (hf.thetaClassCoord F) := by
  constructor
  · rintro ⟨p⟩; induction p with
    | nil => rfl
    | cons hadj _ ih => exact ((hf.deleteEdges_thetaClassEdgeSet_adj_iff F).mp hadj).2.trans ih
  · intro heq; set b := f u (hf.thetaClassCoord F)
    obtain ⟨p⟩ := ((hf.isGeodesicallyConvexSet_fiber (hf.thetaClassCoord F) b).preconnected_induce
      (hf.preconnected (preconnected_hypercubeGraph n))) ⟨u, rfl⟩ ⟨v, heq.symm⟩
    exact (p.map
      { toFun := Subtype.val
        map_rel' := fun {x y} hxy ↦
          (hf.deleteEdges_thetaClassEdgeSet_adj_iff F).mpr
            ⟨hxy, x.property.trans y.property.symm⟩ }).reachable

/-- Canonical equivalence `(G.deleteEdges (thetaClassEdgeSet G F)).ConnectedComponent ≃ Bool`. -/
@[expose] noncomputable def IsIsometricEmbedding.deleteEdgesThetaClassComponentEquivBool
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (F : ThetaClass G) :
    (G.deleteEdges (thetaClassEdgeSet G F)).ConnectedComponent ≃ Bool where
  toFun := ConnectedComponent.lift (fun w ↦ f w (hf.thetaClassCoord F)) fun _ _ p _ ↦
    (hf.reachable_deleteEdges_thetaClassEdgeSet_iff F).mp p.reachable
  invFun b := (G.deleteEdges (thetaClassEdgeSet G F)).connectedComponentMk
    (hf.nonempty_fiber_thetaClassCoord F b).some
  left_inv C := by
    induction C using ConnectedComponent.ind with | _ w =>
    simp only [ConnectedComponent.lift_mk, ConnectedComponent.eq,
      hf.reachable_deleteEdges_thetaClassEdgeSet_iff]
    exact (hf.nonempty_fiber_thetaClassCoord F (f w (hf.thetaClassCoord F))).some_mem
  right_inv b := (hf.nonempty_fiber_thetaClassCoord F b).some_mem

@[simp, grind =] theorem IsIsometricEmbedding.deleteEdgesThetaClassComponentEquivBool_mk
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (F : ThetaClass G) (w : V) :
    hf.deleteEdgesThetaClassComponentEquivBool F
      ((G.deleteEdges (thetaClassEdgeSet G F)).connectedComponentMk w) =
      f w (hf.thetaClassCoord F) := rfl

@[simp, grind =] theorem IsIsometricEmbedding.supp_deleteEdgesThetaClassComponentEquivBool_symm
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (F : ThetaClass G) (b : Bool) :
    ((hf.deleteEdgesThetaClassComponentEquivBool F).symm b).supp =
      {w : V | f w (hf.thetaClassCoord F) = b} := by
  ext w; rw [ConnectedComponent.mem_supp_iff,
    (hf.deleteEdgesThetaClassComponentEquivBool F).eq_symm_apply,
    hf.deleteEdgesThetaClassComponentEquivBool_mk, Set.mem_ofPred_eq]
end HypercubeSplit

section PartialCubeSplit
variable {V : Type*} {G : SimpleGraph V}
/-- **Two-Component Split Theorem**: for any partial cube `G` and `F : ThetaClass G`, deleting
`thetaClassEdgeSet G F` splits `G` into **exact cardinality 2** connected components. -/
theorem IsPartialCube.card_connectedComponent_deleteEdges_thetaClassEdgeSet
    (hG : IsPartialCube G) (F : ThetaClass G) :
    Nat.card (G.deleteEdges (thetaClassEdgeSet G F)).ConnectedComponent = 2 := by
  obtain ⟨n, f, hf⟩ := hG; rw [Nat.card_congr (hf.deleteEdgesThetaClassComponentEquivBool F)]; simp

/-- Every connected component `C` of `G.deleteEdges (thetaClassEdgeSet G F)` in a partial cube `G`
has geodesically convex vertex support `C.supp` in `G`. -/
theorem IsPartialCube.isGeodesicallyConvexSet_supp_deleteEdges_thetaClassEdgeSet
    (hG : IsPartialCube G) (F : ThetaClass G)
    (C : (G.deleteEdges (thetaClassEdgeSet G F)).ConnectedComponent) :
    IsGeodesicallyConvexSet G C.supp := by
  obtain ⟨n, f, hf⟩ := hG; let e := hf.deleteEdgesThetaClassComponentEquivBool F
  rw [← e.symm_apply_apply C, hf.supp_deleteEdgesThetaClassComponentEquivBool_symm]
  exact hf.isGeodesicallyConvexSet_fiber (hf.thetaClassCoord F) (e C)

/-- For every connected component `C` of `G.deleteEdges (thetaClassEdgeSet G F)` in a partial cube
`G`, the induced subgraph `G.induce C.supp` is connected. -/
theorem IsPartialCube.connected_induce_supp_deleteEdges_thetaClassEdgeSet
    (hG : IsPartialCube G) (F : ThetaClass G)
    (C : (G.deleteEdges (thetaClassEdgeSet G F)).ConnectedComponent) :
    (G.induce C.supp).Connected :=
  (hG.isGeodesicallyConvexSet_supp_deleteEdges_thetaClassEdgeSet F C).connected_induce
    C.nonempty_supp hG.preconnected

/-- Given any two distinct connected components `C₁ ≠ C₂` of
`G.deleteEdges (thetaClassEdgeSet G F)` in a partial cube `G`, every connected component equals
`C₁` or `C₂`. -/
theorem IsPartialCube.connectedComponent_deleteEdges_eq_or_eq (hG : IsPartialCube G)
    {F : ThetaClass G} {C₁ C₂ : (G.deleteEdges (thetaClassEdgeSet G F)).ConnectedComponent}
    (hne : C₁ ≠ C₂) (C : (G.deleteEdges (thetaClassEdgeSet G F)).ConnectedComponent) :
    C = C₁ ∨ C = C₂ := by
  obtain ⟨n, f, hf⟩ := hG; let e := hf.deleteEdgesThetaClassComponentEquivBool F
  have hne' : e C₁ ≠ e C₂ := fun h ↦ hne (e.injective h)
  have hbool : e C = e C₁ ∨ e C = e C₂ := by
    cases h : e C <;> cases h₁ : e C₁ <;> cases h₂ : e C₂ <;> simp_all
  exact hbool.imp (fun h ↦ e.injective h) (fun h ↦ e.injective h)
end PartialCubeSplit

/-! ### 3. Klavžar–Gutman–Mohar Cut Method Theorem -/
section KlavzarCutMethod
private lemma ncard_fiber_eq_card_filter {V : Type*} [Fintype V] (p : V → Bool) (b : Bool) :
    {w : V | p w = b}.ncard = (Finset.univ.filter fun w ↦ p w = b).card := by
  classical rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp

/-- Along an isometric embedding `hf` of a finite graph `G` into `hypercubeGraph n`, the Wiener
index equals the sum over `i : Fin n` of the `false`-fiber and `true`-fiber size products. -/
theorem IsIsometricEmbedding.wienerIndex_eq_sum_fiber_ncard {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} {f : V → (Fin n → Bool)}
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) :
    G.wienerIndex =
      ∑ i : Fin n, {w : V | f w i = false}.ncard * {w : V | f w i = true}.ncard := by
  have hcoord : ∀ i : Fin n, (∑ u : V, ∑ v : V, if f u i ≠ f v i then 1 else 0) =
      2 * ({w : V | f w i = false}.ncard * {w : V | f w i = true}.ncard) := fun i ↦ by
    have hsplit : ∀ u v : V, (if f u i ≠ f v i then 1 else 0) =
        (if f u i = false then 1 else 0) * (if f v i = true then 1 else 0) +
          (if f u i = true then 1 else 0) * (if f v i = false then 1 else 0) := fun u v ↦ by
      cases f u i <;> cases f v i <;> decide
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.card_filter, ← ncard_fiber_eq_card_filter]; ring
  have h2 : 2 * G.wienerIndex =
      2 * ∑ i : Fin n, {w : V | f w i = false}.ncard * {w : V | f w i = true}.ncard := by
    calc 2 * G.wienerIndex = ∑ u : V, ∑ v : V, G.dist u v := two_mul_wienerIndex_eq_sum_dist G
      _ = ∑ u : V, ∑ v : V, ∑ i : Fin n, if f u i ≠ f v i then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [hf.dist_eq, dist_hypercubeGraph, hammingDist, Finset.card_filter]
      _ = ∑ u : V, ∑ i : Fin n, ∑ v : V, if f u i ≠ f v i then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin n, ∑ u : V, ∑ v : V, if f u i ≠ f v i then 1 else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, 2 * ({w : V | f w i = false}.ncard * {w : V | f w i = true}.ncard) :=
        Finset.sum_congr rfl fun i _ ↦ hcoord i
      _ = 2 * ∑ i : Fin n, {w : V | f w i = false}.ncard * {w : V | f w i = true}.ncard :=
        (Finset.mul_sum _ _ _).symm
  omega

/-- Along `hf`, the product of component sizes of `G.deleteEdges (thetaClassEdgeSet G F)` equals the
product of `false`-fiber and `true`-fiber sizes at `hf.thetaClassCoord F`. -/
theorem IsIsometricEmbedding.finprod_supp_ncard_deleteEdges_thetaClassEdgeSet {V : Type*}
    {G : SimpleGraph V} {n : ℕ} {f : V → (Fin n → Bool)}
    (hf : IsIsometricEmbedding G (hypercubeGraph n) f) (F : ThetaClass G) :
    (∏ᶠ C : (G.deleteEdges (thetaClassEdgeSet G F)).ConnectedComponent, C.supp.ncard) =
      {w : V | f w (hf.thetaClassCoord F) = false}.ncard *
        {w : V | f w (hf.thetaClassCoord F) = true}.ncard := by
  rw [← finprod_comp_equiv (hf.deleteEdgesThetaClassComponentEquivBool F).symm,
    finprod_eq_prod_of_fintype, Fintype.prod_bool,
    hf.supp_deleteEdgesThetaClassComponentEquivBool_symm F true,
    hf.supp_deleteEdgesThetaClassComponentEquivBool_symm F false, mul_comm]

/-- **Klavžar–Gutman–Mohar Cut Method (Unordered `ThetaClass` Form)**: for every finite partial
cube `G`, the Wiener index equals the sum over `Θ`-classes `F : ThetaClass G` of the product of the
vertex counts of the connected components of `G.deleteEdges (thetaClassEdgeSet G F)`. -/
theorem IsPartialCube.wienerIndex_eq_finsum_thetaClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsPartialCube G) :
    G.wienerIndex = ∑ᶠ F : ThetaClass G,
      ∏ᶠ C : (G.deleteEdges (thetaClassEdgeSet G F)).ConnectedComponent, C.supp.ncard := by
  classical
  obtain ⟨n, f, hf⟩ := hG
  let _ : Fintype (ThetaClass G) := Fintype.ofFinite (ThetaClass G)
  rw [hf.wienerIndex_eq_sum_fiber_ncard, finsum_eq_sum_of_fintype]
  simp_rw [hf.finprod_supp_ncard_deleteEdges_thetaClassEdgeSet]
  let emb : ThetaClass G ↪ Fin n := ⟨hf.thetaClassCoord, hf.thetaClassCoord_injective⟩
  have hmap : ∑ i ∈ Finset.univ.map emb,
      {w : V | f w i = false}.ncard * {w : V | f w i = true}.ncard =
      ∑ F : ThetaClass G, {w : V | f w (hf.thetaClassCoord F) = false}.ncard *
        {w : V | f w (hf.thetaClassCoord F) = true}.ncard :=
    Finset.sum_map Finset.univ emb _
  rw [← hmap]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hnot : ¬ ∃ u v : V, f u i ≠ f v i := by
    rw [← hf.mem_range_thetaClassCoord_iff]
    rintro ⟨F, rfl⟩; exact hi (Finset.mem_map.mpr ⟨F, Finset.mem_univ F, rfl⟩)
  push Not at hnot
  rcases isEmpty_or_nonempty V with hV | ⟨⟨u₀⟩⟩
  · have hemp : {w : V | f w i = false} = ∅ := Set.eq_empty_of_isEmpty _; simp [hemp]
  · cases h₀ : f u₀ i
    · have hemp : {w : V | f w i = true} = ∅ := by ext w; simp [hnot w u₀, h₀]
      simp [hemp]
    · have hemp : {w : V | f w i = false} = ∅ := by ext w; simp [hnot w u₀, h₀]
      simp [hemp]

/-- Every partial cube `G` admits an enumeration `F : Fin k ≃ ThetaClass G` of its `Θ`-classes and
two distinct connected components `G₁ i ≠ G₂ i` exhausting
`G.deleteEdges (thetaClassEdgeSet G (F i))` at each `i : Fin k`. -/
theorem IsPartialCube.exists_thetaClass_components {V : Type*} {G : SimpleGraph V}
    (hG : IsPartialCube G) :
    ∃ (k : ℕ) (F : Fin k ≃ ThetaClass G)
      (G₁ G₂ : ∀ i : Fin k, (G.deleteEdges (thetaClassEdgeSet G (F i))).ConnectedComponent),
      (∀ i, G₁ i ≠ G₂ i) ∧ ∀ i C, C = G₁ i ∨ C = G₂ i := by
  classical
  have _ : Finite V := hG.finite
  let _ : Fintype (ThetaClass G) := Fintype.ofFinite (ThetaClass G)
  let F := (Fintype.equivFin (ThetaClass G)).symm; obtain ⟨n, f, hf⟩ := hG
  let eqv := fun i ↦ hf.deleteEdgesThetaClassComponentEquivBool (F i)
  refine ⟨Fintype.card (ThetaClass G), F, fun i ↦ (eqv i).symm false, fun i ↦ (eqv i).symm true,
    fun i h ↦ Bool.false_ne_true ((eqv i).symm.injective h), fun i C ↦ ?_⟩
  rcases Bool.eq_false_or_eq_true (eqv i C) with h | h
  · exact Or.inr ((eqv i).eq_symm_apply.mpr h)
  · exact Or.inl ((eqv i).eq_symm_apply.mpr h)

/-- **Klavžar–Gutman–Mohar Cut Method (Indexed `Fin k` Form)**: if `F : Fin k ≃ ThetaClass G`
enumerates the `Θ`-classes of a finite partial cube `G` and `G₁ i ≠ G₂ i` are the two connected
components of `G.deleteEdges (thetaClassEdgeSet G (F i))` for each `i : Fin k`, then
`G.wienerIndex = ∑ i : Fin k, (G₁ i).supp.ncard * (G₂ i).supp.ncard`. -/
theorem IsPartialCube.wienerIndex_eq_sum_thetaClass_components {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsPartialCube G) {k : ℕ} (F : Fin k ≃ ThetaClass G)
    (G₁ G₂ : ∀ i : Fin k, (G.deleteEdges (thetaClassEdgeSet G (F i))).ConnectedComponent)
    (hne : ∀ i, G₁ i ≠ G₂ i) :
    G.wienerIndex = ∑ i : Fin k, (G₁ i).supp.ncard * (G₂ i).supp.ncard := by
  classical
  rw [hG.wienerIndex_eq_finsum_thetaClass, ← finsum_comp_equiv F, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let _ : Fintype (G.deleteEdges (thetaClassEdgeSet G (F i))).ConnectedComponent :=
    Fintype.ofFinite _
  have huniv :
      (Finset.univ : Finset (G.deleteEdges (thetaClassEdgeSet G (F i))).ConnectedComponent) =
        {G₁ i, G₂ i} := by
    ext C; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hG.connectedComponent_deleteEdges_eq_or_eq (hne i) C
  rw [finprod_eq_prod_of_fintype, huniv, Finset.prod_pair (hne i)]
end KlavzarCutMethod

end PaperLib.SimpleGraph

/-! ### 4. Orthogonally Convex Grid Polyominoes and Elementary Grid Cuts -/
namespace PaperLib.Combinatorics.Grid

open _root_.Combinatorics.Grid
open PaperLib.SimpleGraph

section PolyominoCuts
/-- For any orthogonally convex polyomino `P` enclosed in `[x₀, x₀ + W] × [y₀, y₀ + H]`,
`gridThermometerEmb x₀ y₀ W H` embeds `polyominoGraph P` isometrically into `hypercubeGraph`. -/
theorem IsHVConvex.isIsometricEmbedding_gridThermometerEmb {P : Finset (ℤ × ℤ)}
    (hHV : IsHVConvex P) (hP : IsPolyomino P) {x₀ y₀ : ℤ} {W H : ℕ}
    (hBound : ∀ v ∈ P, x₀ ≤ v.1 ∧ v.1 ≤ x₀ + W ∧ y₀ ≤ v.2 ∧ v.2 ≤ y₀ + H) :
    IsIsometricEmbedding (polyominoGraph P) (SimpleGraph.hypercubeGraph (W + H))
      (fun u : P ↦ gridThermometerEmb x₀ y₀ W H u.val) := fun u v ↦ by
  rw [hHV.polyominoGraph_edist_eq hP u v,
    edist_hypercubeGraph_gridThermometerEmb (hBound u.val u.property) (hBound v.val v.property)]

/-- **Orthogonally Convex Polyominoes are Partial Cubes**: every `hv`-convex polyomino `P` has a
partial-cube contact graph `polyominoGraph P`. -/
theorem IsHVConvex.isPartialCube_polyominoGraph {P : Finset (ℤ × ℤ)} (hHV : IsHVConvex P)
    (hP : IsPolyomino P) : IsPartialCube (polyominoGraph P) := by
  obtain ⟨x₀, y₀, W, H, hB⟩ := exists_bounding_box P
  exact ⟨W + H, _, hHV.isIsometricEmbedding_gridThermometerEmb hP hB⟩

/-- **Horizontal–Vertical Cut Formula for the Wiener Index**: for any `hv`-convex polyomino
`P ⊆ [xMin, xMax] × [yMin, yMax]`, `W(G(P))` equals the sum of half-plane cut products. -/
theorem IsHVConvex.wienerIndex_polyominoGraph_eq_cut_sum {P : Finset (ℤ × ℤ)}
    (hHV : IsHVConvex P) (hP : IsPolyomino P) (xMin xMax yMin yMax : ℤ)
    (hBound : ∀ v ∈ P, xMin ≤ v.1 ∧ v.1 ≤ xMax ∧ yMin ≤ v.2 ∧ v.2 ≤ yMax) :
    (polyominoGraph P).wienerIndex =
      (∑ x ∈ Finset.Ico xMin xMax, (vertLeftSet P x).card * (vertRightSet P x).card) +
        (∑ y ∈ Finset.Ico yMin yMax, (horizLowerSet P y).card * (horizUpperSet P y).card) := by
  have h2 := (two_mul_wienerIndex_eq_sum_dist (polyominoGraph P)).trans
    (hHV.sum_polyominoGraph_dist_eq_two_mul_cut_sum hP xMin xMax yMin yMax hBound); omega

/-- The *horizontal-step elementary cut* $E_P^{\mathrm{hor}}(a)$ on `polyominoGraph P` across
$x = a + 1/2$, consisting of all edges joining `(a, y) ∈ P` to `(a + 1, y) ∈ P`. -/
@[expose] def horizStepCut (P : Finset (ℤ × ℤ)) (a : ℤ) : Set (Sym2 P) :=
  {e : Sym2 P | ∃ (y : ℤ) (ha : (a, y) ∈ P) (ha' : (a + 1, y) ∈ P),
    e = s(⟨(a, y), ha⟩, ⟨(a + 1, y), ha'⟩)}

theorem horizStepCut_def (P : Finset (ℤ × ℤ)) (a : ℤ) : horizStepCut P a =
  {e : Sym2 P | ∃ (y : ℤ) (ha : (a, y) ∈ P) (ha' : (a + 1, y) ∈ P),
    e = s(⟨(a, y), ha⟩, ⟨(a + 1, y), ha'⟩)} := rfl

/-- The *vertical-step elementary cut* $E_P^{\mathrm{ver}}(b)$ on `polyominoGraph P` across
$y = b + 1/2$, consisting of all edges joining `(x, b) ∈ P` to `(x, b + 1) ∈ P`. -/
@[expose] def vertStepCut (P : Finset (ℤ × ℤ)) (b : ℤ) : Set (Sym2 P) :=
  {e : Sym2 P | ∃ (x : ℤ) (hb : (x, b) ∈ P) (hb' : (x, b + 1) ∈ P),
    e = s(⟨(x, b), hb⟩, ⟨(x, b + 1), hb'⟩)}

theorem vertStepCut_def (P : Finset (ℤ × ℤ)) (b : ℤ) : vertStepCut P b =
  {e : Sym2 P | ∃ (x : ℤ) (hb : (x, b) ∈ P) (hb' : (x, b + 1) ∈ P),
    e = s(⟨(x, b), hb⟩, ⟨(x, b + 1), hb'⟩)} := rfl

/-- Endpoint characterization of `PaperLib.Combinatorics.Grid.horizStepCut`. -/
theorem mem_horizStepCut_iff {P : Finset (ℤ × ℤ)} {a : ℤ} {u v : P} :
    s(u, v) ∈ horizStepCut P a ↔
      (polyominoGraph P).Adj u v ∧ decide (a < u.val.1) ≠ decide (a < v.val.1) := by
  rw [horizStepCut_def, Set.mem_ofPred_eq]; constructor
  · rintro ⟨y, ha, ha', he⟩; rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp only; omega),
        by simp only [ne_eq, decide_eq_decide]; omega⟩
  · rintro ⟨hadj, hdec⟩; rw [polyominoGraph_adj, gridGraphZ2_adj] at hadj
    simp only [ne_eq, decide_eq_decide] at hdec
    rcases (by omega : (u.val.1 = a ∧ v.val.1 = a + 1 ∧ u.val.2 = v.val.2) ∨
        (v.val.1 = a ∧ u.val.1 = a + 1 ∧ u.val.2 = v.val.2)) with ⟨hu₁, hv₁, hy⟩ | ⟨hv₁, hu₁, hy⟩
    · have hu : u.val = (a, u.val.2) := Prod.ext hu₁ rfl
      have hv : v.val = (a + 1, u.val.2) := Prod.ext hv₁ hy.symm
      exact ⟨u.val.2, hu ▸ u.property, hv ▸ v.property,
        by congr 1 <;> exact Subtype.ext (by assumption)⟩
    · have hv : v.val = (a, u.val.2) := Prod.ext hv₁ hy.symm
      have hu : u.val = (a + 1, u.val.2) := Prod.ext hu₁ rfl
      refine ⟨u.val.2, hv ▸ v.property, hu ▸ u.property, ?_⟩
      rw [Sym2.eq_swap]; congr 1 <;> exact Subtype.ext (by assumption)

/-- Endpoint characterization of `PaperLib.Combinatorics.Grid.vertStepCut`. -/
theorem mem_vertStepCut_iff {P : Finset (ℤ × ℤ)} {b : ℤ} {u v : P} :
    s(u, v) ∈ vertStepCut P b ↔
      (polyominoGraph P).Adj u v ∧ decide (b < u.val.2) ≠ decide (b < v.val.2) := by
  rw [vertStepCut_def, Set.mem_ofPred_eq]; constructor
  · rintro ⟨x, hb, hb', he⟩; rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp only; omega),
        by simp only [ne_eq, decide_eq_decide]; omega⟩
  · rintro ⟨hadj, hdec⟩; rw [polyominoGraph_adj, gridGraphZ2_adj] at hadj
    simp only [ne_eq, decide_eq_decide] at hdec
    rcases (by omega : (u.val.2 = b ∧ v.val.2 = b + 1 ∧ u.val.1 = v.val.1) ∨
        (v.val.2 = b ∧ u.val.2 = b + 1 ∧ u.val.1 = v.val.1)) with ⟨hu₂, hv₂, hx⟩ | ⟨hv₂, hu₂, hx⟩
    · have hu : u.val = (u.val.1, b) := Prod.ext rfl hu₂
      have hv : v.val = (u.val.1, b + 1) := Prod.ext hx.symm hv₂
      exact ⟨u.val.1, hu ▸ u.property, hv ▸ v.property,
        by congr 1 <;> exact Subtype.ext (by assumption)⟩
    · have hv : v.val = (u.val.1, b) := Prod.ext hx.symm hv₂
      have hu : u.val = (u.val.1, b + 1) := Prod.ext rfl hu₂
      refine ⟨u.val.1, hv ▸ v.property, hu ▸ u.property, ?_⟩
      rw [Sym2.eq_swap]; congr 1 <;> exact Subtype.ext (by assumption)

/-- Every edge in `horizStepCut P a` is an edge of `polyominoGraph P`. -/
theorem horizStepCut_subset_edgeSet (P : Finset (ℤ × ℤ)) (a : ℤ) :
    horizStepCut P a ⊆ (polyominoGraph P).edgeSet := fun e he ↦ by
  induction e using Sym2.ind with | _ u v =>
  exact (polyominoGraph P).mem_edgeSet.mpr (mem_horizStepCut_iff.mp he).1

/-- Every edge in `vertStepCut P b` is an edge of `polyominoGraph P`. -/
theorem vertStepCut_subset_edgeSet (P : Finset (ℤ × ℤ)) (b : ℤ) :
    vertStepCut P b ⊆ (polyominoGraph P).edgeSet := fun e he ↦ by
  induction e using Sym2.ind with | _ u v =>
  exact (polyominoGraph P).mem_edgeSet.mpr (mem_vertStepCut_iff.mp he).1

/-- Canonical equivalence `ThetaClass (polyominoGraph P) ≃ Fin (W + H)` for an `hv`-convex
polyomino `P` with tight coordinate projections `[xMin, xMin + W]` and `[yMin, yMin + H]`. -/
@[expose] noncomputable def IsHVConvex.polyominoThetaClassEquiv {P : Finset (ℤ × ℤ)}
    (hHV : IsHVConvex P) (hP : IsPolyomino P) {xMin yMin : ℤ} {W H : ℕ}
    (hBound : ∀ v ∈ P, xMin ≤ v.1 ∧ v.1 ≤ xMin + W ∧ yMin ≤ v.2 ∧ v.2 ≤ yMin + H)
    (hxMin : xMin ∈ projX P) (hxMax : xMin + W ∈ projX P)
    (hyMin : yMin ∈ projY P) (hyMax : yMin + H ∈ projY P) :
    ThetaClass (polyominoGraph P) ≃ Fin (W + H) := by
  let hf := hHV.isIsometricEmbedding_gridThermometerEmb hP hBound
  refine Equiv.ofBijective hf.thetaClassCoord ⟨hf.thetaClassCoord_injective, fun i ↦ ?_⟩
  rw [← Set.mem_range, hf.mem_range_thetaClassCoord_iff]
  induction i using Fin.addCases with
  | left j =>
    obtain ⟨y₁, hy₁⟩ := mem_projX.mp hxMin; obtain ⟨y₂, hy₂⟩ := mem_projX.mp hxMax
    refine ⟨⟨(xMin, y₁), hy₁⟩, ⟨(xMin + W, y₂), hy₂⟩, ?_⟩
    simp only [gridThermometerEmb_castAdd, ne_eq, decide_eq_decide]; have := j.isLt; omega
  | right k =>
    obtain ⟨x₁, hx₁⟩ := mem_projY.mp hyMin; obtain ⟨x₂, hx₂⟩ := mem_projY.mp hyMax
    refine ⟨⟨(x₁, yMin), hx₁⟩, ⟨(x₂, yMin + H), hx₂⟩, ?_⟩
    simp only [gridThermometerEmb_natAdd, ne_eq, decide_eq_decide]; have := k.isLt; omega

/-- Under `IsHVConvex.polyominoThetaClassEquiv`, `Fin.castAdd H j` corresponds to
`horizStepCut P (xMin + j)`. -/
theorem IsHVConvex.thetaClassEdgeSet_polyominoThetaClassEquiv_symm_castAdd {P : Finset (ℤ × ℤ)}
    (hHV : IsHVConvex P) (hP : IsPolyomino P) {xMin yMin : ℤ} {W H : ℕ}
    (hBound : ∀ v ∈ P, xMin ≤ v.1 ∧ v.1 ≤ xMin + W ∧ yMin ≤ v.2 ∧ v.2 ≤ yMin + H)
    (hxMin : xMin ∈ projX P) (hxMax : xMin + W ∈ projX P)
    (hyMin : yMin ∈ projY P) (hyMax : yMin + H ∈ projY P) (j : Fin W) :
    thetaClassEdgeSet (polyominoGraph P)
      ((hHV.polyominoThetaClassEquiv hP hBound hxMin hxMax hyMin hyMax).symm (Fin.castAdd H j)) =
      horizStepCut P (xMin + (j : ℕ)) := by
  let hf := hHV.isIsometricEmbedding_gridThermometerEmb hP hBound
  let eqv := hHV.polyominoThetaClassEquiv hP hBound hxMin hxMax hyMin hyMax
  have hcoord : hf.thetaClassCoord (eqv.symm (Fin.castAdd H j)) = Fin.castAdd H j :=
    eqv.apply_symm_apply (Fin.castAdd H j)
  ext e; induction e using Sym2.ind with | _ u v =>
  rw [hf.mem_thetaClassEdgeSet_iff, hcoord, gridThermometerEmb_castAdd, gridThermometerEmb_castAdd,
    mem_horizStepCut_iff]

/-- Under `IsHVConvex.polyominoThetaClassEquiv`, `Fin.natAdd W k` corresponds to
`vertStepCut P (yMin + k)`. -/
theorem IsHVConvex.thetaClassEdgeSet_polyominoThetaClassEquiv_symm_natAdd {P : Finset (ℤ × ℤ)}
    (hHV : IsHVConvex P) (hP : IsPolyomino P) {xMin yMin : ℤ} {W H : ℕ}
    (hBound : ∀ v ∈ P, xMin ≤ v.1 ∧ v.1 ≤ xMin + W ∧ yMin ≤ v.2 ∧ v.2 ≤ yMin + H)
    (hxMin : xMin ∈ projX P) (hxMax : xMin + W ∈ projX P)
    (hyMin : yMin ∈ projY P) (hyMax : yMin + H ∈ projY P) (k : Fin H) :
    thetaClassEdgeSet (polyominoGraph P)
      ((hHV.polyominoThetaClassEquiv hP hBound hxMin hxMax hyMin hyMax).symm (Fin.natAdd W k)) =
      vertStepCut P (yMin + (k : ℕ)) := by
  let hf := hHV.isIsometricEmbedding_gridThermometerEmb hP hBound
  let eqv := hHV.polyominoThetaClassEquiv hP hBound hxMin hxMax hyMin hyMax
  have hcoord : hf.thetaClassCoord (eqv.symm (Fin.natAdd W k)) = Fin.natAdd W k :=
    eqv.apply_symm_apply (Fin.natAdd W k)
  ext e; induction e using Sym2.ind with | _ u v =>
  rw [hf.mem_thetaClassEdgeSet_iff, hcoord, gridThermometerEmb_natAdd, gridThermometerEmb_natAdd,
    mem_vertStepCut_iff]

/-- Every horizontal-step cut `horizStepCut P (xMin + j)` (`j : Fin W`) across a tight bounding box
of an `hv`-convex polyomino is nonempty. -/
theorem IsHVConvex.nonempty_horizStepCut {P : Finset (ℤ × ℤ)} (hHV : IsHVConvex P)
    (hP : IsPolyomino P) {xMin yMin : ℤ} {W H : ℕ}
    (hBound : ∀ v ∈ P, xMin ≤ v.1 ∧ v.1 ≤ xMin + W ∧ yMin ≤ v.2 ∧ v.2 ≤ yMin + H)
    (hxMin : xMin ∈ projX P) (hxMax : xMin + W ∈ projX P)
    (hyMin : yMin ∈ projY P) (hyMax : yMin + H ∈ projY P) (j : Fin W) :
    (horizStepCut P (xMin + (j : ℕ))).Nonempty := by
  rw [← hHV.thetaClassEdgeSet_polyominoThetaClassEquiv_symm_castAdd hP hBound hxMin hxMax
    hyMin hyMax j]
  exact nonempty_thetaClassEdgeSet (polyominoGraph P) _

/-- Every vertical-step cut `vertStepCut P (yMin + k)` (`k : Fin H`) across a tight bounding box of
an `hv`-convex polyomino is nonempty. -/
theorem IsHVConvex.nonempty_vertStepCut {P : Finset (ℤ × ℤ)} (hHV : IsHVConvex P)
    (hP : IsPolyomino P) {xMin yMin : ℤ} {W H : ℕ}
    (hBound : ∀ v ∈ P, xMin ≤ v.1 ∧ v.1 ≤ xMin + W ∧ yMin ≤ v.2 ∧ v.2 ≤ yMin + H)
    (hxMin : xMin ∈ projX P) (hxMax : xMin + W ∈ projX P)
    (hyMin : yMin ∈ projY P) (hyMax : yMin + H ∈ projY P) (k : Fin H) :
    (vertStepCut P (yMin + (k : ℕ))).Nonempty := by
  rw [← hHV.thetaClassEdgeSet_polyominoThetaClassEquiv_symm_natAdd hP hBound hxMin hxMax
    hyMin hyMax k]
  exact nonempty_thetaClassEdgeSet (polyominoGraph P) _

/-- **Number of `Θ`-Classes of an `hv`-Convex Polyomino**: when `P` has tight projections
`[xMin, xMin + W]` and `[yMin, yMin + H]`, `Nat.card (ThetaClass (polyominoGraph P)) = W + H`. -/
theorem IsHVConvex.card_thetaClass_polyominoGraph {P : Finset (ℤ × ℤ)} (hHV : IsHVConvex P)
    (hP : IsPolyomino P) {xMin yMin : ℤ} {W H : ℕ}
    (hBound : ∀ v ∈ P, xMin ≤ v.1 ∧ v.1 ≤ xMin + W ∧ yMin ≤ v.2 ∧ v.2 ≤ yMin + H)
    (hxMin : xMin ∈ projX P) (hxMax : xMin + W ∈ projX P)
    (hyMin : yMin ∈ projY P) (hyMax : yMin + H ∈ projY P) :
    Nat.card (ThetaClass (polyominoGraph P)) = W + H := by
  rw [Nat.card_congr (hHV.polyominoThetaClassEquiv hP hBound hxMin hxMax hyMin hyMax),
    Nat.card_fin]

private lemma mem_projX_of_walk {P : Finset (ℤ × ℤ)} {x : ℤ} {a b : P}
    (q : (polyominoGraph P).Walk a b) (hax : a.val.1 ≤ x) (hxb : x ≤ b.val.1) : x ∈ projX P := by
  induction q with
  | nil => exact le_antisymm hxb hax ▸ mem_projX.mpr ⟨_, Subtype.prop _⟩
  | @cons u c _ hadj _ ih =>
    have : (u.val.1 - c.val.1).natAbs + (u.val.2 - c.val.2).natAbs = 1 := by
      rwa [polyominoGraph_adj, gridGraphZ2_adj] at hadj
    by_cases hcx : c.val.1 ≤ x
    · exact ih hcx hxb
    · exact (by omega : x = u.val.1) ▸ mem_projX.mpr ⟨u.val.2, u.property⟩

private lemma projX_eq_Icc_of_isPolyomino {P : Finset (ℤ × ℤ)} (hP : IsPolyomino P) :
    ∃ (xMin : ℤ) (W : ℕ), projX P = Finset.Icc xMin (xMin + W) := by
  have hX : (projX P).Nonempty := projX_def P ▸ hP.nonempty.image Prod.fst
  let xMin := (projX P).min' hX; let xMax := (projX P).max' hX
  have hle : xMin ≤ xMax := Finset.min'_le (projX P) xMax (Finset.max'_mem (projX P) hX)
  refine ⟨xMin, (xMax - xMin).toNat, ?_⟩
  ext x; simp only [Finset.mem_Icc]
  refine ⟨fun hx ↦ ⟨Finset.min'_le _ x hx, ?_⟩, fun ⟨h₁, _h₂⟩ ↦ ?_⟩
  · have := Finset.le_max' (projX P) x hx; omega
  · obtain ⟨y₁, hy₁⟩ := mem_projX.mp (Finset.min'_mem (projX P) hX)
    obtain ⟨y₂, hy₂⟩ := mem_projX.mp (Finset.max'_mem (projX P) hX)
    obtain ⟨p⟩ := hP.connected ⟨(xMin, y₁), hy₁⟩ ⟨(xMax, y₂), hy₂⟩
    exact mem_projX_of_walk p h₁ (by dsimp only; omega)

/-- Intrinsic projection formula for the number of `Θ`-classes of any `hv`-convex polyomino:
`Nat.card (ThetaClass (polyominoGraph P)) = ((projX P).card - 1) + ((projY P).card - 1)`. -/
theorem IsHVConvex.card_thetaClass_polyominoGraph_eq_proj {P : Finset (ℤ × ℤ)}
    (hHV : IsHVConvex P) (hP : IsPolyomino P) :
    Nat.card (ThetaClass (polyominoGraph P)) = ((projX P).card - 1) + ((projY P).card - 1) := by
  obtain ⟨xMin, W, hX⟩ := projX_eq_Icc_of_isPolyomino hP
  obtain ⟨yMin, H, hYswap⟩ :=
    projX_eq_Icc_of_isPolyomino ((isPolyomino_map_iff gridSwapIso P).mpr hP)
  have hY : projY P = Finset.Icc yMin (yMin + H) := by
    rw [← hYswap]; ext y
    simp only [mem_projY, mem_projX, Finset.mem_map, Equiv.toEmbedding_apply]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, (x, y), hx, rfl⟩, fun ⟨_, ⟨a, b⟩, hab, h⟩ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h : (b, a) = (y, _)); exact ⟨a, hab⟩
  have hBound : ∀ v ∈ P, xMin ≤ v.1 ∧ v.1 ≤ xMin + W ∧ yMin ≤ v.2 ∧ v.2 ≤ yMin + H := fun v hv ↦ by
    have hvX := Finset.mem_Icc.mp (hX ▸ mem_projX.mpr ⟨v.2, hv⟩)
    have hvY := Finset.mem_Icc.mp (hY ▸ mem_projY.mpr ⟨v.1, hv⟩)
    exact ⟨hvX.1, hvX.2, hvY.1, hvY.2⟩
  have hcX : (projX P).card - 1 = W := by rw [hX, Int.card_Icc]; omega
  have hcY : (projY P).card - 1 = H := by rw [hY, Int.card_Icc]; omega
  rw [hcX, hcY]
  exact hHV.card_thetaClass_polyominoGraph hP hBound
    (hX ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (hX ▸ Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    (hY ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (hY ▸ Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
end PolyominoCuts

/-! ### 5. Non-Tree `hv`-Convex Pentomino Benchmark ($W = 16$) -/
section Benchmark
/-- The five-cell orthogonally convex polyomino $\{(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)\}$. -/
@[expose] def pendantSquareFive : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)}

theorem pendantSquareFive_def :
    pendantSquareFive = {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)} := rfl

@[simp, grind =] theorem card_pendantSquareFive : pendantSquareFive.card = 5 := by decide

/-- `PaperLib.Combinatorics.Grid.pendantSquareFive` is a polyomino. -/
theorem isPolyomino_pendantSquareFive : IsPolyomino pendantSquareFive := by
  have hins : pendantSquareFive = insert (2, 0) unitSquare2x2 := by
    ext v; simp only [pendantSquareFive_def, unitSquare2x2_def, Finset.mem_insert,
      Finset.mem_singleton]; tauto
  rw [hins]; exact isPolyomino_unitSquare2x2.insert_of_adj
    (by simp [unitSquare2x2_def] : ((1 : ℤ), (0 : ℤ)) ∈ unitSquare2x2) (by decide)

/-- `PaperLib.Combinatorics.Grid.pendantSquareFive` is orthogonally (`hv`-)convex. -/
theorem isHVConvex_pendantSquareFive : IsHVConvex pendantSquareFive := by
  rw [isHVConvex_iff, isRowConvex_iff, isColConvex_iff]
  refine ⟨fun _ _ _ _ _ _ h₁ h₂ ↦ ?_, fun _ _ _ _ _ _ h₁ h₂ ↦ ?_⟩ <;>
    (simp only [pendantSquareFive_def, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at h₁ h₂ ⊢; omega)

/-- `polyominoGraph pendantSquareFive` is **not** a tree ($5$ edges on $5$ vertices). -/
theorem not_isTree_polyominoGraph_pendantSquareFive :
    ¬ (polyominoGraph pendantSquareFive).IsTree := by
  intro hT; have htree := hT.card_edgeFinset
  have hhand := two_mul_internalEdges_add_polyominoPerimeter pendantSquareFive
  have hperim : polyominoPerimeter pendantSquareFive = 10 := by
    rw [isHVConvex_pendantSquareFive.polyominoPerimeter_eq]
    have : (projX pendantSquareFive).card = 3 := by rw [projX_def, pendantSquareFive_def]; decide
    have : (projY pendantSquareFive).card = 2 := by rw [projY_def, pendantSquareFive_def]; decide
    omega
  rw [← internalEdges_def, Fintype.card_coe, card_pendantSquareFive] at htree
  rw [card_pendantSquareFive, hperim] at hhand; omega

/-- `polyominoGraph pendantSquareFive` is a partial cube. -/
theorem isPartialCube_polyominoGraph_pendantSquareFive :
    IsPartialCube (polyominoGraph pendantSquareFive) :=
  isHVConvex_pendantSquareFive.isPartialCube_polyominoGraph isPolyomino_pendantSquareFive

private lemma bound_pendantSquareFive :
    ∀ v ∈ pendantSquareFive, 0 ≤ v.1 ∧ v.1 ≤ (0 : ℤ) + (2 : ℕ) ∧
      0 ≤ v.2 ∧ v.2 ≤ (0 : ℤ) + (1 : ℕ) := by
  intro v hv; simp only [pendantSquareFive_def, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega

/-- `polyominoGraph pendantSquareFive` has $W + H = 2 + 1 = 3$ elementary $\Theta$-cuts. -/
theorem card_thetaClass_polyominoGraph_pendantSquareFive :
    Nat.card (ThetaClass (polyominoGraph pendantSquareFive)) = 3 :=
  isHVConvex_pendantSquareFive.card_thetaClass_polyominoGraph isPolyomino_pendantSquareFive
    bound_pendantSquareFive (mem_projX.mpr ⟨0, by simp [pendantSquareFive_def]⟩)
    (mem_projX.mpr ⟨0, by simp [pendantSquareFive_def]⟩)
    (mem_projY.mpr ⟨0, by simp [pendantSquareFive_def]⟩)
    (mem_projY.mpr ⟨1, by simp [pendantSquareFive_def]⟩)

/-- Evaluated via its three elementary cuts ($2 \cdot 3 + 4 \cdot 1 + 3 \cdot 2$), the five-cell
non-tree `hv`-convex polyomino `pendantSquareFive` has Wiener index $16$. -/
theorem wienerIndex_polyominoGraph_pendantSquareFive :
    (polyominoGraph pendantSquareFive).wienerIndex = 16 := by
  rw [isHVConvex_pendantSquareFive.wienerIndex_polyominoGraph_eq_cut_sum
    isPolyomino_pendantSquareFive 0 2 0 1 (by simpa using bound_pendantSquareFive)]
  simp only [vertLeftSet_def, vertRightSet_def, horizLowerSet_def, horizUpperSet_def,
    pendantSquareFive_def]; decide
end Benchmark

end PaperLib.Combinatorics.Grid
