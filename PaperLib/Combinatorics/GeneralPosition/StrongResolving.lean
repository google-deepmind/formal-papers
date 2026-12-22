module

public import PaperLib.Combinatorics.GeneralPosition.Basic

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Strong Resolving Graphs, Outer General Position, and Cartesian Products

This module develops maximally distant vertex pairs, mutually maximally distant (MMD) pairs, and
the strong resolving graph $G_{\mathrm{SR}}$ on canonical Mathlib `SimpleGraph` carriers under
standard Lean axioms, establishes the exact tensor-product clique-number formula
$\omega(G \times H) = \min(\omega(G), \omega(H))$, proves that the strong resolving graph of a
Cartesian box product of connected nontrivial graphs factors as the tensor product
$(G \mathbin{\Box} H)_{\mathrm{SR}} \simeq_g G_{\mathrm{SR}} \times H_{\mathrm{SR}}$, characterizes
outer general position sets as cliques in $G_{\mathrm{SR}}$ (yielding
$\mathrm{gp}_{\mathrm{o}}(G) = \omega(G_{\mathrm{SR}})$, the universal bound
$2 \le \mathrm{gp}_{\mathrm{o}}(G)$ for finite connected nontrivial graphs, and the Cartesian
product formula
$\mathrm{gp}_{\mathrm{o}}(G \mathbin{\Box} H) =
\min(\mathrm{gp}_{\mathrm{o}}(G), \mathrm{gp}_{\mathrm{o}}(H))$), and provides concrete finite
witnesses.

## Main declarations

- **Maximally distant pairs and strong resolving graphs**: `SimpleGraph.IsMaximallyDistant`,
  `SimpleGraph.isMaximallyDistant_def`, `SimpleGraph.isMaximallyDistant_iff`,
  `SimpleGraph.isMaximallyDistant_iff_dist`,
  `SimpleGraph.not_isMaximallyDistant_self_of_nonempty_neighborSet`,
  `SimpleGraph.isMaximallyDistant_of_edist_eq_ediam`,
  `SimpleGraph.isMaximallyDistant_of_dist_eq_diam`, `SimpleGraph.IsMutuallyMaximallyDistant`,
  `SimpleGraph.isMutuallyMaximallyDistant_def`, `SimpleGraph.isMutuallyMaximallyDistant_iff`,
  `SimpleGraph.IsMutuallyMaximallyDistant.symm`,
  `SimpleGraph.isMutuallyMaximallyDistant_of_edist_eq_ediam`,
  `SimpleGraph.isMutuallyMaximallyDistant_of_dist_eq_diam`,
  `SimpleGraph.strongResolvingGraph`, `SimpleGraph.strongResolvingGraph_def`,
  `SimpleGraph.strongResolvingGraph_adj`, `SimpleGraph.Connected.strongResolvingGraph_adj_iff`,
  `SimpleGraph.Iso.strongResolvingGraphIso`, `SimpleGraph.Iso.strongResolvingGraphIso_apply`,
  `SimpleGraph.Iso.strongResolvingGraphIso_symm_apply`.
- **Tensor product clique number and Cartesian product factorization**:
  `SimpleGraph.cliqueNum_tensorProd`, `SimpleGraph.Connected.isMaximallyDistant_boxProd_iff`,
  `SimpleGraph.Connected.isMutuallyMaximallyDistant_boxProd_iff`,
  `SimpleGraph.Connected.strongResolvingGraphBoxProdIso`,
  `SimpleGraph.Connected.cliqueNum_strongResolvingGraph_boxProd`.
- **Outer general position characterizations and Cartesian product formula**:
  `SimpleGraph.Connected.isOuterGeneralPositionSet_iff_isClique_strongResolvingGraph`,
  `SimpleGraph.Connected.isOuterGeneralPositionSet_iff_pairwise_isMutuallyMaximallyDistant`,
  `SimpleGraph.Connected.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph`,
  `SimpleGraph.Connected.two_le_outerGeneralPositionNumber`,
  `SimpleGraph.Connected.outerGeneralPositionNumber_boxProd`.
- **Concrete witnesses**: `SimpleGraph.strongResolvingGraph_pathGraph_four_adj`,
  `SimpleGraph.cliqueNum_tensorProd_completeGraph_fin_two_three`,
  `SimpleGraph.cliqueNum_strongResolvingGraph_boxProd_completeGraph_fin_two_three`,
  `SimpleGraph.outerGeneralPositionNumber_pathGraph_four`.

## References

* Jing Tian, Sandi Klavžar, *Variety of general position problems in graphs*, arXiv:2402.17338
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Maximally Distant Vertices and Strong Resolving Graphs -/

section StrongResolvingGraph

variable {V W : Type*}

/-- A vertex `v` is **maximally distant** from `u` in `G` if `G.edist v w ≤ G.edist u v` for
every neighbor `w` of `u`. -/
def IsMaximallyDistant (G : SimpleGraph V) (u v : V) : Prop :=
  ∀ w ∈ G.neighborSet u, G.edist v w ≤ G.edist u v

/-- Definitional unfolding of `SimpleGraph.IsMaximallyDistant`. -/
lemma isMaximallyDistant_def (G : SimpleGraph V) (u v : V) :
    G.IsMaximallyDistant u v = ∀ w ∈ G.neighborSet u, G.edist v w ≤ G.edist u v := rfl

/-- Logical characterization of `SimpleGraph.IsMaximallyDistant`. -/
@[simp, grind =]
lemma isMaximallyDistant_iff (G : SimpleGraph V) (u v : V) :
    G.IsMaximallyDistant u v ↔ ∀ w ∈ G.neighborSet u, G.edist v w ≤ G.edist u v := Iff.rfl

/-- For reachable vertices `u` and `v`, `v` is maximally distant from `u` in `G` if and only if
`G.dist v w ≤ G.dist u v` for every neighbor `w` of `u`. -/
theorem isMaximallyDistant_iff_dist {G : SimpleGraph V} {u v : V} (h : G.Reachable u v) :
    G.IsMaximallyDistant u v ↔ ∀ w ∈ G.neighborSet u, G.dist v w ≤ G.dist u v := by
  refine forall₂_congr fun w hw ↦ ?_
  simp only [mem_neighborSet] at hw
  have hvw : G.Reachable v w := h.symm.trans hw.reachable
  rw [← h.coe_dist_eq_edist, ← hvw.coe_dist_eq_edist, Nat.cast_le]

/-- No vertex with a nonempty neighbor set is maximally distant from itself. -/
theorem not_isMaximallyDistant_self_of_nonempty_neighborSet {G : SimpleGraph V} {u : V}
    (hne : (G.neighborSet u).Nonempty) : ¬ G.IsMaximallyDistant u u := by
  obtain ⟨w, hw⟩ := hne
  intro h
  have hle : G.edist u w ≤ G.edist u u := h w hw
  simp only [mem_neighborSet] at hw
  rw [edist_eq_one_iff_adj.mpr hw, edist_self] at hle
  exact absurd hle (by decide)

/-- Any pair of vertices attaining the extended diameter of `G` is maximally distant. -/
theorem isMaximallyDistant_of_edist_eq_ediam {G : SimpleGraph V} {u v : V}
    (h : G.edist u v = G.ediam) : G.IsMaximallyDistant u v :=
  fun _ _ ↦ h ▸ edist_le_ediam

/-- In a finite connected graph, any pair of vertices attaining the diameter of `G` is maximally
distant. -/
theorem isMaximallyDistant_of_dist_eq_diam {G : SimpleGraph V} (hG : G.Connected) [Finite V]
    {u v : V} (h : G.dist u v = G.diam) : G.IsMaximallyDistant u v := by
  have : Nonempty V := hG.nonempty
  have hed : G.edist u v = G.ediam := by
    rw [← (hG u v).coe_dist_eq_edist, h,
      natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hG)]
  exact isMaximallyDistant_of_edist_eq_ediam hed

/-- Two vertices `u` and `v` are **mutually maximally distant** in `G` if `v` is maximally
distant from `u` and `u` is maximally distant from `v`. -/
def IsMutuallyMaximallyDistant (G : SimpleGraph V) (u v : V) : Prop :=
  G.IsMaximallyDistant u v ∧ G.IsMaximallyDistant v u

/-- Definitional unfolding of `SimpleGraph.IsMutuallyMaximallyDistant`. -/
lemma isMutuallyMaximallyDistant_def (G : SimpleGraph V) (u v : V) :
    G.IsMutuallyMaximallyDistant u v =
      (G.IsMaximallyDistant u v ∧ G.IsMaximallyDistant v u) := rfl

/-- Logical characterization of `SimpleGraph.IsMutuallyMaximallyDistant`. -/
@[simp, grind =]
lemma isMutuallyMaximallyDistant_iff (G : SimpleGraph V) (u v : V) :
    G.IsMutuallyMaximallyDistant u v ↔
      G.IsMaximallyDistant u v ∧ G.IsMaximallyDistant v u := Iff.rfl

/-- Symmetry of `SimpleGraph.IsMutuallyMaximallyDistant`. -/
@[symm]
lemma IsMutuallyMaximallyDistant.symm {G : SimpleGraph V} {u v : V}
    (h : G.IsMutuallyMaximallyDistant u v) : G.IsMutuallyMaximallyDistant v u :=
  ⟨h.2, h.1⟩

/-- Any pair of vertices attaining the extended diameter of `G` is mutually maximally distant. -/
theorem isMutuallyMaximallyDistant_of_edist_eq_ediam {G : SimpleGraph V} {u v : V}
    (h : G.edist u v = G.ediam) : G.IsMutuallyMaximallyDistant u v :=
  ⟨isMaximallyDistant_of_edist_eq_ediam h,
    isMaximallyDistant_of_edist_eq_ediam (edist_comm.trans h)⟩

/-- In a finite connected graph, any pair of vertices attaining the diameter of `G` is mutually
maximally distant. -/
theorem isMutuallyMaximallyDistant_of_dist_eq_diam {G : SimpleGraph V} (hG : G.Connected)
    [Finite V] {u v : V} (h : G.dist u v = G.diam) : G.IsMutuallyMaximallyDistant u v :=
  ⟨isMaximallyDistant_of_dist_eq_diam hG h,
    isMaximallyDistant_of_dist_eq_diam hG (dist_comm.trans h)⟩

/-- The **strong resolving graph** $G_{\mathrm{SR}}$ of a simple graph `G`: two distinct vertices
are adjacent if and only if they are mutually maximally distant in `G`. -/
def strongResolvingGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.IsMutuallyMaximallyDistant u v
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of adjacency in `SimpleGraph.strongResolvingGraph`. -/
lemma strongResolvingGraph_def (G : SimpleGraph V) (u v : V) :
    G.strongResolvingGraph.Adj u v = (u ≠ v ∧ G.IsMutuallyMaximallyDistant u v) := rfl

/-- Logical characterization of adjacency in `SimpleGraph.strongResolvingGraph`. -/
@[simp, grind =]
lemma strongResolvingGraph_adj (G : SimpleGraph V) (u v : V) :
    G.strongResolvingGraph.Adj u v ↔ u ≠ v ∧ G.IsMutuallyMaximallyDistant u v := Iff.rfl

private lemma Connected.nonempty_neighborSet {G : SimpleGraph V} [Nontrivial V] (hG : G.Connected)
    (u : V) : (G.neighborSet u).Nonempty :=
  let ⟨w, hw⟩ := exists_ne u
  (hG u w).nonempty_neighborSet_left hw.symm

/-- In a connected graph on a nontrivial vertex type, two vertices are adjacent in
`G.strongResolvingGraph` if and only if they are mutually maximally distant in `G`. -/
theorem Connected.strongResolvingGraph_adj_iff {G : SimpleGraph V} [Nontrivial V]
    (hG : G.Connected) (u v : V) :
    G.strongResolvingGraph.Adj u v ↔ G.IsMutuallyMaximallyDistant u v :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦
    not_isMaximallyDistant_self_of_nonempty_neighborSet (hG.nonempty_neighborSet u) (heq ▸ h.1),
    h⟩⟩

/-- Graph isomorphisms preserve maximally distant vertex pairs. -/
lemma Iso.isMaximallyDistant_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u v : V) : H.IsMaximallyDistant (e u) (e v) ↔ G.IsMaximallyDistant u v := by
  simp only [SimpleGraph.isMaximallyDistant_iff, mem_neighborSet]
  refine ⟨fun h w hw ↦ ?_, fun h w' hw' ↦ ?_⟩
  · have hw' : H.Adj (e u) (e w) := e.map_rel_iff.mpr hw
    simpa [e.edist_eq] using h (e w) hw'
  · have hw : G.Adj u (e.symm w') := e.map_rel_iff.mp (by simpa using hw')
    have hle := h (e.symm w') hw
    rwa [← e.edist_eq v (e.symm w'), e.apply_symm_apply w', ← e.edist_eq u v] at hle

/-- Graph isomorphisms preserve mutually maximally distant vertex pairs. -/
lemma Iso.isMutuallyMaximallyDistant_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) :
    H.IsMutuallyMaximallyDistant (e u) (e v) ↔ G.IsMutuallyMaximallyDistant u v := by
  rw [SimpleGraph.isMutuallyMaximallyDistant_iff, SimpleGraph.isMutuallyMaximallyDistant_iff,
    Iso.isMaximallyDistant_iff e u v, Iso.isMaximallyDistant_iff e v u]

/-- A graph isomorphism `e : G ≃g H` induces a graph isomorphism between their strong resolving
graphs `G.strongResolvingGraph ≃g H.strongResolvingGraph`. -/
def Iso.strongResolvingGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.strongResolvingGraph ≃g H.strongResolvingGraph where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    change H.strongResolvingGraph.Adj (e u) (e v) ↔ G.strongResolvingGraph.Adj u v
    rw [strongResolvingGraph_adj, strongResolvingGraph_adj, e.injective.ne_iff,
      Iso.isMutuallyMaximallyDistant_iff e u v]

/-- Forward application of `SimpleGraph.Iso.strongResolvingGraphIso`. -/
@[simp]
lemma Iso.strongResolvingGraphIso_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u : V) : e.strongResolvingGraphIso u = e u := rfl

/-- Inverse application of `SimpleGraph.Iso.strongResolvingGraphIso`. -/
@[simp]
lemma Iso.strongResolvingGraphIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (w : W) : e.strongResolvingGraphIso.symm w = e.symm w := rfl

end StrongResolvingGraph

/-! ### 2. Clique Number of the Tensor Product -/

section TensorProdClique

variable {V W : Type*}

private lemma exists_isNClique_of_le {G : SimpleGraph V} {m : ℕ} (hm : m ≤ G.cliqueNum) :
    ∃ s : Finset V, G.IsNClique m s := by
  obtain ⟨s₀, hs₀⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (hm.trans hs₀.card_eq.ge)
  exact ⟨s, hs₀.isClique.subset hsub, hcard⟩

/-- The clique number of the tensor product `G.tensorProd H` of finite graphs equals the minimum
of the clique numbers of the factors: `(G.tensorProd H).cliqueNum = min G.cliqueNum H.cliqueNum`.
-/
theorem cliqueNum_tensorProd [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.tensorProd H).cliqueNum = min G.cliqueNum H.cliqueNum := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (G.tensorProd H).exists_isNClique_cliqueNum
    have hinj1 : Set.InjOn Prod.fst (S : Set (V × W)) := by
      intro x hx y hy hxy
      by_contra hne
      exact (G.ne_of_adj (hS.isClique hx hy hne).1) hxy
    have hinj2 : Set.InjOn Prod.snd (S : Set (V × W)) := by
      intro x hx y hy hxy
      by_contra hne
      exact (H.ne_of_adj (hS.isClique hx hy hne).2) hxy
    have hcl1 : G.IsClique ((S.image Prod.fst : Finset V) : Set V) := by
      rintro a ha b hb hab
      rw [Finset.coe_image, Set.mem_image] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact (hS.isClique hx hy (fun h ↦ hab (congrArg Prod.fst h))).1
    have hcl2 : H.IsClique ((S.image Prod.snd : Finset W) : Set W) := by
      rintro a ha b hb hab
      rw [Finset.coe_image, Set.mem_image] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact (hS.isClique hx hy (fun h ↦ hab (congrArg Prod.snd h))).2
    have hle1 : (G.tensorProd H).cliqueNum ≤ G.cliqueNum := by
      rw [← hS.card_eq, ← Finset.card_image_of_injOn hinj1]
      exact hcl1.card_le_cliqueNum
    have hle2 : (G.tensorProd H).cliqueNum ≤ H.cliqueNum := by
      rw [← hS.card_eq, ← Finset.card_image_of_injOn hinj2]
      exact hcl2.card_le_cliqueNum
    exact le_min hle1 hle2
  · set m := min G.cliqueNum H.cliqueNum
    obtain ⟨A, hA⟩ := exists_isNClique_of_le (min_le_left G.cliqueNum H.cliqueNum)
    obtain ⟨B, hB⟩ := exists_isNClique_of_le (min_le_right G.cliqueNum H.cliqueNum)
    let eA : Fin m ≃ A := (A.equivFinOfCardEq hA.card_eq).symm
    let eB : Fin m ≃ B := (B.equivFinOfCardEq hB.card_eq).symm
    let φ : Fin m ↪ V × W :=
      { toFun := fun i ↦ ((eA i).val, (eB i).val)
        inj' := fun i j hij ↦ eA.injective (Subtype.ext (congrArg Prod.fst hij)) }
    let T : Finset (V × W) := Finset.univ.map φ
    have hT_clique : (G.tensorProd H).IsClique (T : Set (V × W)) := by
      rintro p hp q hq hpq
      rw [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp hq
      obtain ⟨i, rfl⟩ := hp
      obtain ⟨j, rfl⟩ := hq
      have hij : i ≠ j := fun h ↦ hpq (by subst h; rfl)
      have h1 : G.Adj (eA i).val (eA j).val :=
        hA.isClique (eA i).property (eA j).property (fun h ↦ hij (eA.injective (Subtype.ext h)))
      have h2 : H.Adj (eB i).val (eB j).val :=
        hB.isClique (eB i).property (eB j).property (fun h ↦ hij (eB.injective (Subtype.ext h)))
      exact ⟨h1, h2⟩
    have hT_card : T.card = m := by
      simp [T]
    simpa [hT_card] using hT_clique.card_le_cliqueNum

end TensorProdClique

/-! ### 3. Strong Resolving Graph of the Cartesian Box Product -/

section BoxProdStrongResolving

variable {V W : Type*}

/-- In the Cartesian box product `G □ H` of connected graphs, a pair `v = (v.1, v.2)` is
maximally distant from `u = (u.1, u.2)` if and only if `v.1` is maximally distant from `u.1` in `G`
and `v.2` is maximally distant from `u.2` in `H`. -/
theorem Connected.isMaximallyDistant_boxProd_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (u v : V × W) :
    (G □ H).IsMaximallyDistant u v ↔
      G.IsMaximallyDistant u.1 v.1 ∧ H.IsMaximallyDistant u.2 v.2 := by
  have hG_fin : G.edist u.1 v.1 ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hG u.1 v.1)
  have hH_fin : H.edist u.2 v.2 ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hH u.2 v.2)
  simp only [isMaximallyDistant_iff, neighborSet_boxProd, Set.mem_union, Set.mem_prod,
    Set.mem_singleton_iff, edist_boxProd]
  constructor
  · intro h
    refine ⟨fun w₁ hw₁ ↦ ?_, fun w₂ hw₂ ↦ ?_⟩
    · have hle := h (w₁, u.2) (Or.inl ⟨hw₁, rfl⟩)
      dsimp only at hle
      rw [edist_comm (u := v.2) (v := u.2)] at hle
      exact (WithTop.add_le_add_iff_right hH_fin).mp hle
    · have hle := h (u.1, w₂) (Or.inr ⟨rfl, hw₂⟩)
      dsimp only at hle
      rw [edist_comm (u := v.1) (v := u.1)] at hle
      exact (WithTop.add_le_add_iff_left hG_fin).mp hle
  · rintro ⟨h1, h2⟩ ⟨w₁, w₂⟩ (⟨hw₁, rfl⟩ | ⟨rfl, hw₂⟩)
    · dsimp only
      rw [edist_comm (u := v.2) (v := u.2)]
      exact (WithTop.add_le_add_iff_right hH_fin).mpr (h1 w₁ hw₁)
    · dsimp only
      rw [edist_comm (u := v.1) (v := u.1)]
      exact (WithTop.add_le_add_iff_left hG_fin).mpr (h2 w₂ hw₂)

/-- In the Cartesian box product `G □ H` of connected graphs, two pairs `u` and `v` are mutually
maximally distant if and only if they are coordinatewise mutually maximally distant. -/
theorem Connected.isMutuallyMaximallyDistant_boxProd_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (u v : V × W) :
    (G □ H).IsMutuallyMaximallyDistant u v ↔
      G.IsMutuallyMaximallyDistant u.1 v.1 ∧ H.IsMutuallyMaximallyDistant u.2 v.2 := by
  simp only [isMutuallyMaximallyDistant_iff, hG.isMaximallyDistant_boxProd_iff hH]
  tauto

/-- For connected graphs `G` and `H` on nontrivial vertex types, the strong resolving graph of
the Cartesian box product `G □ H` is isomorphic to the tensor product of their strong resolving
graphs: `(G □ H).strongResolvingGraph ≃g G.strongResolvingGraph.tensorProd H.strongResolvingGraph`.
-/
def Connected.strongResolvingGraphBoxProdIso {G : SimpleGraph V} {H : SimpleGraph W}
    [Nontrivial V] [Nontrivial W] (hG : G.Connected) (hH : H.Connected) :
    (G □ H).strongResolvingGraph ≃g G.strongResolvingGraph.tensorProd H.strongResolvingGraph where
  toEquiv := Equiv.refl (V × W)
  map_rel_iff' {u v} := by
    have hGH : (G □ H).Connected := hG.boxProd hH
    rw [Equiv.refl_apply, Equiv.refl_apply, hGH.strongResolvingGraph_adj_iff,
      hG.isMutuallyMaximallyDistant_boxProd_iff hH, tensorProd_adj,
      hG.strongResolvingGraph_adj_iff, hH.strongResolvingGraph_adj_iff]

/-- Forward application of `SimpleGraph.Connected.strongResolvingGraphBoxProdIso`. -/
@[simp]
lemma Connected.strongResolvingGraphBoxProdIso_apply {G : SimpleGraph V} {H : SimpleGraph W}
    [Nontrivial V] [Nontrivial W] (hG : G.Connected) (hH : H.Connected) (u : V × W) :
    hG.strongResolvingGraphBoxProdIso hH u = u := rfl

/-- Inverse application of `SimpleGraph.Connected.strongResolvingGraphBoxProdIso`. -/
@[simp]
lemma Connected.strongResolvingGraphBoxProdIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W}
    [Nontrivial V] [Nontrivial W] (hG : G.Connected) (hH : H.Connected) (u : V × W) :
    (hG.strongResolvingGraphBoxProdIso hH).symm u = u := rfl

/-- For connected graphs `G` and `H` on finite nontrivial vertex types, the clique number of the
strong resolving graph of `G □ H` equals
`min G.strongResolvingGraph.cliqueNum H.strongResolvingGraph.cliqueNum`. -/
theorem Connected.cliqueNum_strongResolvingGraph_boxProd {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] [Nontrivial V] [Nontrivial W] (hG : G.Connected) (hH : H.Connected) :
    (G □ H).strongResolvingGraph.cliqueNum =
      min G.strongResolvingGraph.cliqueNum H.strongResolvingGraph.cliqueNum := by
  rw [cliqueNum_congr (hG.strongResolvingGraphBoxProdIso hH), cliqueNum_tensorProd]

end BoxProdStrongResolving

/-! ### 4. Outer General Position Characterizations and Product Formula -/

section OuterGeneralPosition

private lemma not_isMaximallyDistant_of_mem_support_of_ne {V : Type*} {G : SimpleGraph V}
    {u v w : V} {p : G.Walk u v} (hlen : (p.length : ℕ∞) = G.edist u v)
    (hwp : w ∈ p.support) (hwv : w ≠ v) : ¬ G.IsMaximallyDistant w u := by
  classical
  let q := p.takeUntil w hwp
  let r := p.dropUntil w hwp
  have hrnil : ¬ r.Nil := Walk.not_nil_of_ne hwv
  let z := r.snd
  have hadj : G.Adj w z := r.adj_snd hrnil
  have hq_sub : q.IsSubwalk p := by
    refine ⟨Walk.nil, r, ?_⟩
    rw [Walk.nil_append]
    exact (Walk.take_spec p hwp).symm
  have hqz_sub : (q.concat hadj).IsSubwalk p := by
    refine ⟨Walk.nil, r.tail, ?_⟩
    rw [Walk.nil_append, Walk.concat_append, r.cons_tail_eq hrnil]
    exact (Walk.take_spec p hwp).symm
  have hplen : p.length = G.dist u v := by rw [dist, ← hlen, ENat.toNat_natCast]
  have hq_len : q.length = G.dist u w := length_eq_dist_of_subwalk hplen hq_sub
  have hqz_len : (q.concat hadj).length = G.dist u z :=
    length_eq_dist_of_subwalk hplen hqz_sub
  intro hmax
  have hle : G.edist u z ≤ G.edist w u := hmax z hadj
  rw [edist_comm (u := w) (v := u), ← Reachable.coe_dist_eq_edist ⟨q⟩,
    ← Reachable.coe_dist_eq_edist ⟨q.concat hadj⟩, Nat.cast_le, ← hq_len, ← hqz_len,
    Walk.length_concat] at hle
  omega

/-- In a connected graph `G`, a vertex subset `X` is an outer general position set if and only if
`X` is a clique in the strong resolving graph `G.strongResolvingGraph`. -/
theorem Connected.isOuterGeneralPositionSet_iff_isClique_strongResolvingGraph
    {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (X : Set V) :
    G.IsOuterGeneralPositionSet X ↔ G.strongResolvingGraph.IsClique X := by
  rw [isOuterGeneralPositionSet_iff, isClique_iff]
  constructor
  · rintro ⟨hXX, hXc⟩ u hu w hw huw
    refine ⟨huw, ?_⟩
    have hmax : ∀ ⦃a b : V⦄, a ∈ X → b ∈ X → a ≠ b → G.IsMaximallyDistant b a := by
      intro a b ha hb hab
      by_contra hnot
      rw [isMaximallyDistant_iff_dist (hG b a)] at hnot
      push Not at hnot
      obtain ⟨v, hv, hlt⟩ := hnot
      rw [dist_comm (u := b) (v := a)] at hlt
      have hbv : G.Adj b v := (mem_neighborSet G b v).mp hv
      have htri : G.dist a v ≤ G.dist a b + 1 := by
        simpa [dist_eq_one_iff_adj.mpr hbv] using hG.dist_triangle (u := a) (v := b) (w := v)
      have hdist : G.dist a v = G.dist a b + 1 := by omega
      obtain ⟨q, hq⟩ := (hG a b).exists_walk_length_eq_edist
      have hqlen : q.length = G.dist a b := by rw [dist, ← hq, ENat.toNat_natCast]
      let p : G.Walk a v := q.concat hbv
      have hplen : (p.length : ℕ∞) = G.edist a v := by
        rw [← (hG a v).coe_dist_eq_edist, Walk.length_concat, hqlen, hdist]
      have hpos : G.IsPositionable X a v := by
        by_cases hvX : v ∈ X
        · exact hXX ha hvX
        · exact hXc ha hvX
      have hbp : b ∈ p.support := by simp [p, Walk.support_concat]
      rcases (isPositionable_iff_walk.mp hpos) p hplen b hbp hb with rfl | rfl
      · exact hab rfl
      · exact hbv.ne rfl
    exact ⟨hmax hw hu huw.symm, hmax hu hw huw⟩
  · intro hclique
    have hpos : ∀ ⦃u : V⦄, u ∈ X → ∀ v : V, G.IsPositionable X u v := by
      intro u hu v
      rw [isPositionable_iff_walk]
      intro p hlen w hwp hwX
      rw [or_iff_not_imp_left]
      intro hwu
      by_contra hwv
      have hmmd : G.IsMutuallyMaximallyDistant u w := (hclique hu hwX (Ne.symm hwu)).2
      exact not_isMaximallyDistant_of_mem_support_of_ne hlen hwp hwv hmmd.2
    exact ⟨fun u v hu _ ↦ hpos hu v, fun u v hu _ ↦ hpos hu v⟩

/-- In a connected graph `G`, a vertex subset `X` with `2 ≤ X.ncard` is an outer general position
set if and only if every two distinct vertices in `X` are mutually maximally distant in `G`. -/
theorem Connected.isOuterGeneralPositionSet_iff_pairwise_isMutuallyMaximallyDistant
    {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {X : Set V} (hX : 2 ≤ X.ncard) :
    G.IsOuterGeneralPositionSet X ↔ X.Pairwise G.IsMutuallyMaximallyDistant := by
  have _ : X.Finite := Set.finite_of_ncard_pos (by omega)
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : X.ncard ≠ 0)
  have hsub : (X \ {a}).ncard ≠ 0 := by
    rw [Set.ncard_sdiff_singleton_of_mem ha]
    omega
  obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero hsub
  have _ : Nontrivial V := ⟨⟨b, a, hb.2⟩⟩
  rw [hG.isOuterGeneralPositionSet_iff_isClique_strongResolvingGraph, isClique_iff]
  simp only [Set.Pairwise, hG.strongResolvingGraph_adj_iff]

/-- In a connected graph `G`, the outer general position number equals the clique number of
the strong resolving graph: `G.outerGeneralPositionNumber = G.strongResolvingGraph.cliqueNum`. -/
theorem Connected.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph
    {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    G.outerGeneralPositionNumber = G.strongResolvingGraph.cliqueNum := by
  rw [outerGeneralPositionNumber_def, cliqueNum]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, isNClique_iff,
    hG.isOuterGeneralPositionSet_iff_isClique_strongResolvingGraph]
  exact exists_congr fun _ ↦ and_comm

/-- Every finite connected graph on a nontrivial vertex type has outer general position number at
least `2`. -/
theorem Connected.two_le_outerGeneralPositionNumber
    {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    2 ≤ G.outerGeneralPositionNumber := by
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  have hdiam : G.diam ≠ 0 := connected_iff_diam_ne_zero.mp hG
  have huv_ne : u ≠ v := fun h ↦ hdiam (by simpa [h] using huv.symm)
  have hadj : G.strongResolvingGraph.Adj u v :=
    (hG.strongResolvingGraph_adj_iff u v).mpr (isMutuallyMaximallyDistant_of_dist_eq_diam hG huv)
  have hclique : G.strongResolvingGraph.IsClique ({u, v} : Set V) :=
    Set.pairwise_pair.mpr fun _ ↦ ⟨hadj, hadj.symm⟩
  have hogp : G.IsOuterGeneralPositionSet ({u, v} : Set V) :=
    (hG.isOuterGeneralPositionSet_iff_isClique_strongResolvingGraph {u, v}).mpr hclique
  simpa [Set.ncard_pair huv_ne] using hogp.ncard_le_outerGeneralPositionNumber

/-- For connected graphs `G` and `H` on finite nontrivial vertex types, the outer general position
number of `G □ H` equals `min G.outerGeneralPositionNumber H.outerGeneralPositionNumber`. -/
theorem Connected.outerGeneralPositionNumber_boxProd
    {V W : Type*} [Finite V] [Finite W] [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    (G □ H).outerGeneralPositionNumber =
      min G.outerGeneralPositionNumber H.outerGeneralPositionNumber := by
  have hGH : (G □ H).Connected := hG.boxProd hH
  rw [hGH.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph,
    hG.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph,
    hH.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph,
    hG.cliqueNum_strongResolvingGraph_boxProd hH]

end OuterGeneralPosition

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- In `pathGraph 4`, the endpoints `0` and `3` are adjacent in
`(pathGraph 4).strongResolvingGraph`, while the internal vertices `1` and `2` are not. -/
theorem strongResolvingGraph_pathGraph_four_adj :
    (pathGraph 4).strongResolvingGraph.Adj 0 3 ∧
      ¬ (pathGraph 4).strongResolvingGraph.Adj 1 2 := by
  refine ⟨⟨by decide, fun w _ ↦ ?_, fun w _ ↦ ?_⟩, fun h ↦ ?_⟩
  · simp only [edist_pathGraph, Nat.cast_le]
    omega
  · simp only [edist_pathGraph, Nat.cast_le]
    omega
  · have hle := h.2.1 0 (pathGraph_adj.mpr (.inr rfl))
    simp only [edist_pathGraph, Nat.cast_le] at hle
    omega

/-- The tensor product `(completeGraph (Fin 2)).tensorProd (completeGraph (Fin 3))` has clique
number `2`. -/
theorem cliqueNum_tensorProd_completeGraph_fin_two_three :
    ((completeGraph (Fin 2)).tensorProd (completeGraph (Fin 3))).cliqueNum = 2 := by
  rw [cliqueNum_tensorProd, cliqueNum_top, cliqueNum_top]
  simp

/-- The strong resolving graph of `completeGraph (Fin 2) □ completeGraph (Fin 3)` has clique
number `2`. -/
theorem cliqueNum_strongResolvingGraph_boxProd_completeGraph_fin_two_three :
    ((completeGraph (Fin 2) □ completeGraph (Fin 3)).strongResolvingGraph).cliqueNum = 2 := by
  have h2 : (completeGraph (Fin 2)).Connected := connected_top
  have h3 : (completeGraph (Fin 3)).Connected := connected_top
  rw [h2.cliqueNum_strongResolvingGraph_boxProd h3]
  have hsr : ∀ n : ℕ, (completeGraph (Fin n)).strongResolvingGraph = ⊤ := by
    intro n
    ext u v
    simp only [strongResolvingGraph_adj, isMutuallyMaximallyDistant_iff, isMaximallyDistant_iff,
      mem_neighborSet, top_adj, and_iff_left_iff_imp]
    intro huv
    refine ⟨fun w _ ↦ ?_, fun w _ ↦ ?_⟩
    · rw [edist_top_of_ne huv]
      by_cases hvw : v = w
      · simp [hvw]
      · simp [edist_top_of_ne hvw]
    · rw [edist_top_of_ne huv.symm]
      by_cases huw : u = w
      · simp [huw]
      · simp [edist_top_of_ne huw]
  rw [hsr 2, hsr 3, cliqueNum_top, cliqueNum_top]
  simp

/-- The `4`-vertex path graph `pathGraph 4` has outer general position number `2`. -/
theorem outerGeneralPositionNumber_pathGraph_four :
    (pathGraph 4).outerGeneralPositionNumber = 2 := by
  have hconn : (pathGraph 4).Connected := (isTree_pathGraph_add_one 3).connected
  have hge : 2 ≤ (pathGraph 4).outerGeneralPositionNumber :=
    hconn.two_le_outerGeneralPositionNumber
  have hle : (pathGraph 4).outerGeneralPositionNumber ≤ 2 :=
    (pathGraph 4).outerGeneralPositionNumber_le_generalPositionNumber.trans_eq
      generalPositionNumber_pathGraph_four
  omega

end Witnesses

end SimpleGraph
