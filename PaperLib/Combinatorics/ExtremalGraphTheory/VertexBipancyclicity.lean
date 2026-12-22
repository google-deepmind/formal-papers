module

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.ExtremalGraphTheory.Pancyclicity
public import PaperLib.Combinatorics.SimpleGraph.EvenCircuit
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph

/-!
# Bipancyclicity, Vertex-Bipancyclicity, and Box-Product Cycle Constructions

This module develops bipancyclicity (`SimpleGraph.IsBipancyclic`), vertex-bipancyclicity
(`SimpleGraph.IsVertexBipancyclic`), Cartesian box-product theorems for vertex-transitivity,
Hamiltonian walks, and cycle stitching along fibers (`G □ H`), $Q_2$ edge-prescribed Hamiltonian
cycles, and fast computable list-based checkers for simple cycles and Hamiltonian paths.

## Main declarations

* `SimpleGraph.IsBipancyclic`, `SimpleGraph.isBipancyclic_def`, `SimpleGraph.isBipancyclic_iff`,
  `SimpleGraph.IsBipancyclic.isBipartite`, `SimpleGraph.IsBipancyclic.mono`,
  `SimpleGraph.Iso.isBipancyclic_iff`, `SimpleGraph.IsBipancyclic.isHamiltonian`: bipancyclic
  graphs and basic API.
* `SimpleGraph.IsVertexBipancyclic`, `SimpleGraph.isVertexBipancyclic_def`,
  `SimpleGraph.isVertexBipancyclic_iff`, `SimpleGraph.IsVertexBipancyclic.isBipartite`,
  `SimpleGraph.IsVertexBipancyclic.mono`, `SimpleGraph.Iso.isVertexBipancyclic_iff`,
  `SimpleGraph.IsVertexBipancyclic.isBipancyclic`,
  `SimpleGraph.IsVertexBipancyclic.isHamiltonian`,
  `SimpleGraph.IsVertexTransitive.isVertexBipancyclic_iff_at`,
  `SimpleGraph.isVertexBipancyclic_hypercubeGraph_two`,
  `SimpleGraph.not_isVertexBipancyclic_top_fin4`: vertex-bipancyclic graphs and witnesses.
* `SimpleGraph.IsVertexTransitive.boxProd`, `SimpleGraph.boxProd_exists_isHamiltonian_walk`,
  `SimpleGraph.boxProd_cycle_of_paths`, `SimpleGraph.boxProd_hamiltonianCycle_of_paths`,
  `SimpleGraph.isVertexTransitive_hypercubeGraph`,
  `SimpleGraph.isVertexTransitive_hypercubeGraph_two`,
  `SimpleGraph.exists_isHamiltonianCycle_hypercubeGraph_two_of_adj`: Cartesian box-product theorems
  and hypercube cycle constructions.
* `SimpleGraph.isWalkList`, `SimpleGraph.isWalkList_def`, `SimpleGraph.isWalkList_eq_true_iff`,
  `SimpleGraph.isCycleList`, `SimpleGraph.isCycleList_eq_true_iff`, `SimpleGraph.isHamPathList`,
  `SimpleGraph.isHamPathList_def`, `SimpleGraph.isHamPathList_eq_true_iff`,
  `SimpleGraph.exists_isCycle_of_isCycleList`, `SimpleGraph.exists_isCycle_of_isCycleList_at`,
  `SimpleGraph.cycleGraph_isContained_of_isCycleList`,
  `SimpleGraph.exists_isHamiltonian_of_isHamPathList`: fast recursive `Bool` list checkers and
  soundness bridges.

## References

* Yasong Liu, Huazhong Lü, *The vertex-pancyclicity of the simplified shuffle-cube and the
  vertex-bipancyclicity of the balanced shuffle-cube*, arXiv:2409.14015 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Bipancyclicity and Vertex-Bipancyclicity -/

section BipancyclicAPI

/-- A simple graph `G` on a finite vertex type `V` is *bipancyclic* if it is bipartite and contains
a copy of `cycleGraph ℓ` for every even integer `ℓ` with `4 ≤ ℓ ≤ Fintype.card V`. -/
def IsBipancyclic {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.IsBipartite ∧ ∀ ℓ : ℕ, 4 ≤ ℓ → ℓ ≤ Fintype.card V → Even ℓ → cycleGraph ℓ ⊑ G

/-- Definitional expansion of `SimpleGraph.IsBipancyclic`. -/
theorem isBipancyclic_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsBipancyclic =
      (G.IsBipartite ∧ ∀ ℓ : ℕ, 4 ≤ ℓ → ℓ ≤ Fintype.card V → Even ℓ → cycleGraph ℓ ⊑ G) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsBipancyclic`. -/
@[simp, grind =]
theorem isBipancyclic_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.IsBipancyclic ↔
      G.IsBipartite ∧ ∀ ℓ : ℕ, 4 ≤ ℓ → ℓ ≤ Fintype.card V → Even ℓ → cycleGraph ℓ ⊑ G :=
  Iff.rfl

/-- Every bipancyclic graph is bipartite. -/
theorem IsBipancyclic.isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipancyclic) : G.IsBipartite :=
  hG.1

/-- Bipancyclicity is upward closed under spanning inclusion into a bipartite supergraph. -/
theorem IsBipancyclic.mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    (hH : H.IsBipartite) (hG : G.IsBipancyclic) : H.IsBipancyclic :=
  ⟨hH, fun ℓ h4 hℓ heven ↦ (hG.2 ℓ h4 hℓ heven).mono_right hle⟩

private theorem iso_isBipartite_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsBipartite ↔ H.IsBipartite :=
  ⟨fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩⟩

/-- Graph isomorphisms preserve bipancyclicity. -/
theorem Iso.isBipancyclic_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.IsBipancyclic ↔ H.IsBipancyclic := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  constructor <;> rintro ⟨hbip, hcyc⟩
  · exact ⟨(iso_isBipartite_iff e).mp hbip, fun ℓ h4 hℓ heven ↦
      (isContained_congr_right e).mp (hcyc ℓ h4 (hcard ▸ hℓ) heven)⟩
  · exact ⟨(iso_isBipartite_iff e).mpr hbip, fun ℓ h4 hℓ heven ↦
      (isContained_congr_right e).mpr (hcyc ℓ h4 (hcard.symm ▸ hℓ) heven)⟩

/-- Every bipancyclic graph of even order at least `4` is Hamiltonian. -/
theorem IsBipancyclic.isHamiltonian {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsBipancyclic) (hn : 4 ≤ Fintype.card V) (heven : Even (Fintype.card V)) :
    G.IsHamiltonian :=
  (isHamiltonian_iff_cycleGraph_isContained (by omega)).mpr (hG.2 (Fintype.card V) hn le_rfl heven)

/-- A simple graph `G` on a finite vertex type `V` is *vertex-bipancyclic* if it is bipartite and
every vertex `u : V` lies on a simple cycle of length `ℓ` for every even integer `ℓ` with
`4 ≤ ℓ ≤ Fintype.card V`. -/
def IsVertexBipancyclic {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.IsBipartite ∧
    ∀ (u : V) (ℓ : ℕ), 4 ≤ ℓ → ℓ ≤ Fintype.card V → Even ℓ →
      ∃ c : G.Walk u u, c.IsCycle ∧ c.length = ℓ

/-- Definitional expansion of `SimpleGraph.IsVertexBipancyclic`. -/
theorem isVertexBipancyclic_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsVertexBipancyclic =
      (G.IsBipartite ∧
        ∀ (u : V) (ℓ : ℕ), 4 ≤ ℓ → ℓ ≤ Fintype.card V → Even ℓ →
          ∃ c : G.Walk u u, c.IsCycle ∧ c.length = ℓ) := rfl

/-- Logical characterization of `SimpleGraph.IsVertexBipancyclic`. -/
@[simp, grind =]
theorem isVertexBipancyclic_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.IsVertexBipancyclic ↔
      G.IsBipartite ∧
        ∀ (u : V) (ℓ : ℕ), 4 ≤ ℓ → ℓ ≤ Fintype.card V → Even ℓ →
          ∃ c : G.Walk u u, c.IsCycle ∧ c.length = ℓ := Iff.rfl

/-- Every vertex-bipancyclic graph is bipartite. -/
theorem IsVertexBipancyclic.isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsVertexBipancyclic) : G.IsBipartite :=
  hG.1

/-- Vertex-bipancyclicity is upward closed under spanning inclusion into a bipartite supergraph. -/
theorem IsVertexBipancyclic.mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    (hH : H.IsBipartite) (hG : G.IsVertexBipancyclic) : H.IsVertexBipancyclic := by
  refine ⟨hH, fun u ℓ h4 hℓ heven ↦ ?_⟩
  obtain ⟨c, hc, hlen⟩ := hG.2 u ℓ h4 hℓ heven
  exact ⟨c.mapLe hle, hc.mapLe hle, by simpa using hlen⟩

private theorem isVertexBipancyclic_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : G.IsVertexBipancyclic) :
    H.IsVertexBipancyclic := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  refine ⟨(iso_isBipartite_iff e).mp hG.1, fun w ℓ h4 hℓ heven ↦ ?_⟩
  obtain ⟨c, hc, hlen⟩ := hG.2 (e.symm w) ℓ h4 (hcard ▸ hℓ) heven
  refine ⟨(c.map e.toHom).copy (e.apply_symm_apply w) (e.apply_symm_apply w), ?_, ?_⟩
  · simpa using hc.map e.injective
  · simpa using hlen

/-- Graph isomorphisms preserve vertex-bipancyclicity. -/
theorem Iso.isVertexBipancyclic_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.IsVertexBipancyclic ↔ H.IsVertexBipancyclic :=
  ⟨isVertexBipancyclic_of_iso e, isVertexBipancyclic_of_iso e.symm⟩

/-- Every vertex-bipancyclic graph is bipancyclic. -/
theorem IsVertexBipancyclic.isBipancyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsVertexBipancyclic) : G.IsBipancyclic := by
  refine ⟨hG.1, fun ℓ h4 hℓ heven ↦ ?_⟩
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨c, hc, hlen⟩ := hG.2 u ℓ h4 hℓ heven
  exact (cycleGraph_isContained_iff (by omega)).mpr ⟨u, c, hc, hlen⟩

/-- Every vertex-bipancyclic graph of even order at least `4` is Hamiltonian. -/
theorem IsVertexBipancyclic.isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsVertexBipancyclic) (hn : 4 ≤ Fintype.card V)
    (heven : Even (Fintype.card V)) : G.IsHamiltonian :=
  hG.isBipancyclic.isHamiltonian hn heven

/-- For a vertex-transitive graph, vertex-bipancyclicity reduces to bipartiteness and even-cycle
existence at a single base vertex `u₀`. -/
theorem IsVertexTransitive.isVertexBipancyclic_iff_at {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) (u₀ : V) :
    G.IsVertexBipancyclic ↔
      G.IsBipartite ∧
        ∀ ℓ : ℕ, 4 ≤ ℓ → ℓ ≤ Fintype.card V → Even ℓ →
          ∃ c : G.Walk u₀ u₀, c.IsCycle ∧ c.length = ℓ := by
  refine ⟨fun h ↦ ⟨h.1, h.2 u₀⟩, fun ⟨hbip, hcyc⟩ ↦ ⟨hbip, fun u ℓ h4 hℓ heven ↦ ?_⟩⟩
  obtain ⟨φ, rfl⟩ := (isVertexTransitive_iff.mp hvt) u₀ u
  obtain ⟨c, hc, hlen⟩ := hcyc ℓ h4 hℓ heven
  exact ⟨c.map φ.toHom, hc.map φ.injective, by simpa using hlen⟩

/-- Negative witness: the complete graph `⊤` on `Fin 4` is not vertex-bipancyclic because it is
not bipartite. -/
theorem not_isVertexBipancyclic_top_fin4 : ¬ (⊤ : SimpleGraph (Fin 4)).IsVertexBipancyclic := by
  rintro ⟨⟨c⟩, -⟩
  have h01 : (c 0).val ≠ (c 1).val :=
    Fin.val_ne_of_ne (c.valid (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1))
  have h02 : (c 0).val ≠ (c 2).val :=
    Fin.val_ne_of_ne (c.valid (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2))
  have h12 : (c 1).val ≠ (c 2).val :=
    Fin.val_ne_of_ne (c.valid (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2))
  have hlt0 := (c 0).isLt
  have hlt1 := (c 1).isLt
  have hlt2 := (c 2).isLt
  omega

end BipancyclicAPI

/-! ### 2. Cartesian Box Products, Cycle Stitching, and Hypercube Cycles -/

section BoxProductTheorems

/-- The Cartesian box product of two vertex-transitive graphs is vertex-transitive. -/
theorem IsVertexTransitive.boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsVertexTransitive) (hH : H.IsVertexTransitive) : (G □ H).IsVertexTransitive := by
  rw [isVertexTransitive_iff] at hG hH ⊢
  rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  obtain ⟨φ, hφ⟩ := hG u₁ u₂
  obtain ⟨ψ, hψ⟩ := hH w₁ w₂
  refine ⟨⟨Equiv.prodCongr φ.toEquiv ψ.toEquiv, ?_⟩, ?_⟩
  · intro x y
    simp only [boxProd_adj, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
    exact or_congr (and_congr φ.map_rel_iff ψ.injective.eq_iff)
      (and_congr ψ.map_rel_iff φ.injective.eq_iff)
  · simp [hφ, hψ]

private lemma isHamiltonian_of_forall_isHamiltonian_walk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian)
    (hn : 3 ≤ Fintype.card V) : G.IsHamiltonian := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨p, hp⟩ := hG hab
  have hadj : G.Adj a p.snd := p.adj_snd (Walk.not_nil_of_ne hab)
  obtain ⟨q, hq⟩ := hG hadj.ne
  have hnot : s(p.snd, a) ∉ q.edges := by
    intro hmem
    rw [Sym2.eq_swap] at hmem
    have h1 := hq.isPath.length_eq_one_of_mem_edges hmem
    have h2 := hq.length_eq
    omega
  have hcyc : (Walk.cons hadj.symm q).IsCycle :=
    (Walk.cons_isCycle_iff q hadj.symm).mpr ⟨hq.isPath, hnot⟩
  have hhamcyc : (Walk.cons hadj.symm q).IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨hcyc, by rw [Walk.length_cons, hq.length_eq]; omega⟩
  exact hhamcyc.isHamiltonian

private lemma exists_ne_pair {W : Type*} [Fintype W]
    (hW : 3 ≤ Fintype.card W) (a b : W) : ∃ w : W, w ≠ a ∧ w ≠ b := by
  classical
  have hpos : 0 < (univ \ ({a, b} : Finset W)).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have hle : ({a, b} : Finset W).card ≤ 2 := card_le_two
    omega
  obtain ⟨w, hw⟩ := card_pos.mp hpos
  simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hw
  exact ⟨w, hw.1, hw.2⟩

private lemma support_boxProdRight {V W : Type*} (G : SimpleGraph V) {H : SimpleGraph W}
    (a : V) {b₁ b₂ : W} (p : H.Walk b₁ b₂) :
    (p.boxProdRight G a).support = p.support.map (a, ·) := by
  induction p with
  | nil => rfl
  | @cons u v _ _ q ih =>
    change (a, u) :: (q.boxProdRight G a).support = (a, u) :: q.support.map (a, ·)
    rw [ih]

private lemma edges_boxProdRight {V W : Type*} (G : SimpleGraph V) {H : SimpleGraph W}
    (a : V) {b₁ b₂ : W} (p : H.Walk b₁ b₂) :
    (p.boxProdRight G a).edges = p.edges.map (Sym2.map (a, ·)) := by
  induction p with
  | nil => rfl
  | @cons u v _ _ q ih =>
    change s((a, u), (a, v)) :: (q.boxProdRight G a).edges =
      Sym2.map (a, ·) s(u, v) :: q.edges.map (Sym2.map (a, ·))
    rw [ih]; rfl

private lemma length_boxProdRight {V W : Type*} (G : SimpleGraph V) {H : SimpleGraph W}
    (a : V) {b₁ b₂ : W} (p : H.Walk b₁ b₂) :
    (p.boxProdRight G a).length = p.length := by
  induction p with
  | nil => rfl
  | @cons _ _ _ _ q ih =>
    change (q.boxProdRight G a).length + 1 = q.length + 1
    rw [ih]

private lemma exists_walk_boxProd_of_isPath {V W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : ∀ ⦃u v : W⦄, u ≠ v → ∃ p : H.Walk u v, p.IsHamiltonian)
    (hW : 3 ≤ Fintype.card W) {a₁ a₂ : V} (P : G.Walk a₁ a₂) (hP : P.IsPath) (hne : a₁ ≠ a₂)
    (b₁ b₂ : W) :
    ∃ R : (G □ H).Walk (a₁, b₁) (a₂, b₂),
      R.IsPath ∧ ∀ z : V × W, z ∈ R.support ↔ z.1 ∈ P.support := by
  induction P generalizing b₁ with
  | nil => exact absurd rfl hne
  | @cons a₁ a' a₂ hadj P' ih =>
    by_cases hnil : P'.Nil
    · obtain rfl := hnil.eq
      obtain ⟨t, ht1, ht2⟩ := exists_ne_pair hW b₁ b₂
      obtain ⟨Q₁, hQ₁⟩ := hH ht1.symm
      obtain ⟨Q₂, hQ₂⟩ := hH ht2
      let R : (G □ H).Walk (a₁, b₁) (a', b₂) :=
        (Q₁.boxProdRight G a₁).append (.cons (boxProd_adj_left.mpr hadj) (Q₂.boxProdRight G a'))
      have hQ₁_nd : (Q₁.boxProdRight G a₁).IsPath :=
        hQ₁.isPath.map (G.boxProdRight H a₁).injective
      have hQ₂_nd : (Q₂.boxProdRight G a').IsPath :=
        hQ₂.isPath.map (G.boxProdRight H a').injective
      have hcons_path : (Walk.cons (boxProd_adj_left.mpr hadj) (Q₂.boxProdRight G a')).IsPath := by
        refine (Walk.cons_isPath_iff _ _).mpr ⟨hQ₂_nd, fun hmem ↦ ?_⟩
        rw [support_boxProdRight, List.mem_map] at hmem
        obtain ⟨w, _, hw⟩ := hmem
        exact hadj.ne (congrArg Prod.fst hw).symm
      have hdisj :
          (Q₁.boxProdRight G a₁).support.Disjoint
            (Walk.cons (boxProd_adj_left.mpr hadj) (Q₂.boxProdRight G a')).support.tail := by
        rw [List.disjoint_left]
        intro z hz₁ hz₂
        rw [support_boxProdRight, List.mem_map] at hz₁
        rw [Walk.support_cons, List.tail_cons, support_boxProdRight, List.mem_map] at hz₂
        obtain ⟨w₁, _, rfl⟩ := hz₁
        obtain ⟨w₂, _, hw₂⟩ := hz₂
        exact hadj.ne (congrArg Prod.fst hw₂).symm
      have hR_path : R.IsPath :=
        (Walk.isPath_append _ _).mpr ⟨hQ₁_nd, hcons_path.tail, hdisj⟩
      refine ⟨R, hR_path, fun ⟨x, w⟩ ↦ ?_⟩
      simp only [R, Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
        Walk.nil_iff_support_eq.mp hnil]
      rw [support_boxProdRight, support_boxProdRight, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨y, _, hy⟩ | hxw | ⟨y, _, hy⟩)
        · left; exact (congrArg Prod.fst hy).symm
        · left; exact congrArg Prod.fst hxw
        · right; left; exact (congrArg Prod.fst hy).symm
      · rintro (rfl | rfl | hmem)
        · left; exact ⟨w, hQ₁.mem_support w, rfl⟩
        · right; right; exact ⟨w, hQ₂.mem_support w, rfl⟩
        · cases hmem
    · have ha'ne : a' ≠ a₂ := fun heq ↦ by
        subst heq; exact hnil (Walk.isPath_iff_nil.mp hP.of_cons)
      obtain ⟨t, ht1, _⟩ := exists_ne_pair hW b₁ b₁
      obtain ⟨Q₁, hQ₁⟩ := hH ht1.symm
      obtain ⟨R', hR'_path, hR'_supp⟩ := ih hP.of_cons ha'ne t
      let R : (G □ H).Walk (a₁, b₁) (a₂, b₂) :=
        (Q₁.boxProdRight G a₁).append (.cons (boxProd_adj_left.mpr hadj) R')
      have ha₁_not : a₁ ∉ P'.support := (Walk.cons_isPath_iff hadj P').mp hP |>.2
      have hcons_path : (Walk.cons (boxProd_adj_left.mpr hadj) R').IsPath := by
        refine (Walk.cons_isPath_iff _ _).mpr ⟨hR'_path, fun hmem ↦ ?_⟩
        rw [hR'_supp] at hmem
        exact ha₁_not hmem
      have hQ₁_path : (Q₁.boxProdRight G a₁).IsPath :=
        hQ₁.isPath.map (G.boxProdRight H a₁).injective
      have hdisj :
          (Q₁.boxProdRight G a₁).support.Disjoint
            (Walk.cons (boxProd_adj_left.mpr hadj) R').support.tail := by
        rw [List.disjoint_left]
        intro z hz₁ hz₂
        rw [support_boxProdRight, List.mem_map] at hz₁
        rw [Walk.support_cons, List.tail_cons, hR'_supp] at hz₂
        obtain ⟨w, _, hw⟩ := hz₁
        have hfst : z.1 = a₁ := (congrArg Prod.fst hw).symm
        exact ha₁_not (hfst ▸ hz₂)
      have hR_path : R.IsPath :=
        (Walk.isPath_append _ _).mpr ⟨hQ₁_path, hcons_path.tail, hdisj⟩
      refine ⟨R, hR_path, fun ⟨x, w⟩ ↦ ?_⟩
      simp only [R, Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
      rw [support_boxProdRight, List.mem_map, hR'_supp]
      constructor
      · rintro (⟨y, _, hy⟩ | hxw | hx)
        · left; exact (congrArg Prod.fst hy).symm
        · left; exact congrArg Prod.fst hxw
        · right; exact hx
      · rintro (rfl | hx)
        · left; exact ⟨w, hQ₁.mem_support w, rfl⟩
        · right; right; exact hx

/-- If `G` and `H` are finite simple graphs of order at least `3` such that every pair of distinct
vertices in `G` (respectively, in `H`) is joined by a Hamiltonian walk, then every pair of
distinct vertices in `G □ H` is joined by a Hamiltonian walk. -/
theorem boxProd_exists_isHamiltonian_walk {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian)
    (hH : ∀ ⦃u v : W⦄, u ≠ v → ∃ p : H.Walk u v, p.IsHamiltonian)
    (hV : 3 ≤ Fintype.card V) (hW : 3 ≤ Fintype.card W) :
    ∀ ⦃x y : V × W⦄, x ≠ y → ∃ p : (G □ H).Walk x y, p.IsHamiltonian := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne
  by_cases ha : a₁ ≠ a₂
  · obtain ⟨P, hP⟩ := hG ha
    obtain ⟨R, hR_path, hR_supp⟩ := exists_walk_boxProd_of_isPath hH hW P hP.isPath ha b₁ b₂
    exact ⟨R, hR_path.isHamiltonian_of_mem fun z ↦ (hR_supp z).mpr (hP.mem_support z.1)⟩
  · push Not at ha
    subst ha
    have hb : b₁ ≠ b₂ := fun heq ↦ hne (congrArg (a₁, ·) heq)
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨C, hC⟩ :=
      (isHamiltonian_of_forall_isHamiltonian_walk hG hV).exists_isHamiltonianCycle a₁
    have hC_len : C.length = Fintype.card V := hC.length_eq
    have hC_tail_nn : ¬ C.tail.Nil := by
      rw [Walk.not_nil_iff_lt_length, Walk.length_tail, hC_len]
      omega
    let P_rem : G.Walk C.snd C.tail.penultimate := C.tail.dropLast
    have hP_rem_path : P_rem.IsPath := hC.isCycle.isPath_tail.dropLast
    have hpen_eq : C.tail.penultimate = C.penultimate :=
      Walk.penultimate_tail_eq_penultimate (by omega)
    have hsnd_ne_pen : C.snd ≠ C.tail.penultimate := by
      rw [hpen_eq]
      exact hC.isCycle.snd_ne_penultimate
    have hadj_start : G.Adj a₁ C.snd := C.adj_snd hC.not_nil
    have hadj_end : G.Adj C.tail.penultimate a₁ := by
      rw [hpen_eq]
      exact C.adj_penultimate hC.not_nil
    have ha_not_rem : a₁ ∉ P_rem.support := by
      intro hmem
      have hnd := hC.isCycle.isPath_tail.support_nodup
      rw [← C.tail.support_dropLast_concat hC_tail_nn, List.nodup_append'] at hnd
      exact hnd.2.2 hmem (List.mem_singleton_self a₁)
    have hmem_rem : ∀ x : V, x ≠ a₁ → x ∈ P_rem.support := by
      intro x hx
      have hmx : x ∈ C.support := hC.mem_support x
      rw [← C.cons_support_tail hC.not_nil, List.mem_cons] at hmx
      rcases hmx with rfl | htail
      · exact absurd rfl hx
      · rw [← C.tail.support_dropLast_concat hC_tail_nn, List.mem_append,
          List.mem_singleton] at htail
        exact htail.resolve_right hx
    obtain ⟨Q, hQ⟩ := hH hb
    have hQ_nn : ¬ Q.Nil := Walk.not_nil_of_ne hb
    obtain ⟨R_rem, hR_path, hR_supp⟩ :=
      exists_walk_boxProd_of_isPath hH hW P_rem hP_rem_path hsnd_ne_pen b₁ Q.snd
    let tailQ : (G □ H).Walk (a₁, Q.snd) (a₁, b₂) := Q.tail.boxProdRight G a₁
    have htailQ_path : tailQ.IsPath := hQ.isPath.tail.map (G.boxProdRight H a₁).injective
    have hb₁_not_tailQ : (a₁, b₁) ∉ tailQ.support := by
      intro hmem
      rw [support_boxProdRight, List.mem_map] at hmem
      obtain ⟨w, hw, hweq⟩ := hmem
      have hwb : w = b₁ := congrArg Prod.snd hweq
      subst hwb
      have hnd := hQ.isPath.support_nodup
      rw [← Q.cons_support_tail hQ_nn, List.nodup_cons] at hnd
      exact hnd.1 hw
    have hdisj_R_tailQ : R_rem.support.Disjoint tailQ.support := by
      rw [List.disjoint_left]
      intro z hzR hzQ
      rw [hR_supp] at hzR
      rw [support_boxProdRight, List.mem_map] at hzQ
      obtain ⟨w, _, rfl⟩ := hzQ
      exact ha_not_rem hzR
    let mid : (G □ H).Walk (C.snd, b₁) (a₁, b₂) :=
      R_rem.append (.cons (boxProd_adj_left.mpr hadj_end) tailQ)
    have hmid_path : mid.IsPath := by
      have hcons : (Walk.cons (boxProd_adj_left.mpr hadj_end) tailQ).IsPath := by
        refine (Walk.cons_isPath_iff _ _).mpr ⟨htailQ_path, fun hmem ↦ ?_⟩
        rw [support_boxProdRight, List.mem_map] at hmem
        obtain ⟨w, _, hw⟩ := hmem
        exact hadj_end.ne (congrArg Prod.fst hw).symm
      refine (Walk.isPath_append _ _).mpr ⟨hR_path, hcons.tail, ?_⟩
      simpa [Walk.support_cons] using hdisj_R_tailQ
    let full : (G □ H).Walk (a₁, b₁) (a₁, b₂) :=
      Walk.cons (boxProd_adj_left.mpr hadj_start) mid
    have hfull_path : full.IsPath := by
      refine (Walk.cons_isPath_iff _ _).mpr ⟨hmid_path, fun hmem ↦ ?_⟩
      simp only [mid, Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with hR | hhead | hQ'
      · rw [hR_supp] at hR; exact ha_not_rem hR
      · exact hadj_end.ne (congrArg Prod.fst hhead).symm
      · exact hb₁_not_tailQ hQ'
    refine ⟨full, hfull_path.isHamiltonian_of_mem fun ⟨x, w⟩ ↦ ?_⟩
    simp only [full, mid, Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff]
    by_cases hxa : x = a₁
    · subst hxa
      by_cases hwb : w = b₁
      · subst hwb; left; rfl
      · right; right; right
        rw [support_boxProdRight, List.mem_map]
        refine ⟨w, ?_, rfl⟩
        have hmw := hQ.mem_support w
        rw [← Q.cons_support_tail hQ_nn, List.mem_cons] at hmw
        exact hmw.resolve_left hwb
    · right; left
      exact (hR_supp (x, w)).mpr (hmem_rem x hxa)

private lemma support_dropLast_append {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).support.dropLast = p.support.dropLast ++ q.support.dropLast := by
  have h : (p.append q).support.dropLast ++ [w] =
      (p.support.dropLast ++ q.support.dropLast) ++ [w] := by
    rw [Walk.dropLast_support_concat, Walk.support_append_eq_support_dropLast_append,
      List.append_assoc, Walk.dropLast_support_concat]
  exact (List.append_left_inj [w]).mp h

private def boxProdSeg {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {m : ℕ} [NeZero m] (g : Fin m ≃ V)
    (hg : ∀ i : Fin m, G.Adj (g i) (g (finCyclicSucc i)))
    (a b : Fin m → W) (hab : ∀ i : Fin m, b i = a (finCyclicSucc i))
    (P : ∀ i : Fin m, H.Walk (a i) (b i)) (k : ℕ) :
    (G □ H).Walk (g ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩,
        a ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩)
      (g ⟨(k + 1) % m, Nat.mod_lt (k + 1) (NeZero.pos m)⟩,
        a ⟨(k + 1) % m, Nat.mod_lt (k + 1) (NeZero.pos m)⟩) :=
  let i : Fin m := ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩
  let w₀ : (G □ H).Walk (g i, a i) (g (finCyclicSucc i), b i) :=
    ((P i).boxProdRight G (g i)).concat (boxProd_adj_left.mpr (hg i))
  have hsucc : finCyclicSucc i = ⟨(k + 1) % m, Nat.mod_lt (k + 1) (NeZero.pos m)⟩ :=
    Fin.ext (by simp [i, val_finCyclicSucc, Nat.mod_add_mod])
  w₀.copy rfl (by rw [hab i, hsucc])

private def boxProdPrefixWalk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {m : ℕ} [NeZero m] (g : Fin m ≃ V)
    (hg : ∀ i : Fin m, G.Adj (g i) (g (finCyclicSucc i)))
    (a b : Fin m → W) (hab : ∀ i : Fin m, b i = a (finCyclicSucc i))
    (P : ∀ i : Fin m, H.Walk (a i) (b i)) :
    ∀ k : ℕ,
      (G □ H).Walk (g ⟨0 % m, Nat.mod_lt 0 (NeZero.pos m)⟩,
          a ⟨0 % m, Nat.mod_lt 0 (NeZero.pos m)⟩)
        (g ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩,
          a ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩)
  | 0 => .nil
  | k + 1 => (boxProdPrefixWalk g hg a b hab P k).append (boxProdSeg g hg a b hab P k)

private lemma boxProd_cycle_of_paths_aux {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {m : ℕ} [NeZero m] (g : Fin m ≃ V) (hm : 3 ≤ m)
    (hg : ∀ i : Fin m, G.Adj (g i) (g (finCyclicSucc i)))
    (a b : Fin m → W) (hab : ∀ i : Fin m, b i = a (finCyclicSucc i))
    (P : ∀ i : Fin m, H.Walk (a i) (b i)) (hP : ∀ i : Fin m, (P i).IsPath) :
    ∃ c : (G □ H).Walk (g 0, a 0) (g 0, a 0),
      c.IsCycle ∧
      c.length = (∑ i : Fin m, (P i).length) + m ∧
      (∀ (i : Fin m) {w : W}, w ∈ (P i).support → (g i, w) ∈ c.support) ∧
      (∀ (i : Fin m) {w₁ w₂ : W}, s(w₁, w₂) ∈ (P i).edges →
        s((g i, w₁), (g i, w₂)) ∈ c.edges) ∧
      (∀ i : Fin m, s((g i, b i), (g (finCyclicSucc i), b i)) ∈ c.edges) := by
  let idx (k : ℕ) : Fin m := ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩
  have hidx_zero : idx 0 = 0 := Fin.ext (by simp [idx])
  have hidx_m : idx m = 0 := Fin.ext (by simp [idx])
  have hidx_lt : ∀ {k : ℕ} (hk : k < m), idx k = ⟨k, hk⟩ := fun {k} hk ↦
    Fin.ext (by simp [idx, Nat.mod_eq_of_lt hk])
  have hseg_len : ∀ k : ℕ, (boxProdSeg g hg a b hab P k).length = (P (idx k)).length + 1 :=
    fun k ↦ by
      dsimp [boxProdSeg]
      rw [Walk.length_copy, Walk.length_concat, length_boxProdRight]
  have hseg_dropLast : ∀ k : ℕ,
      (boxProdSeg g hg a b hab P k).support.dropLast =
        (P (idx k)).support.map (g (idx k), ·) := fun k ↦ by
    dsimp [boxProdSeg]
    rw [Walk.support_copy, Walk.support_concat, List.dropLast_concat, support_boxProdRight]
  have hseg_supp : ∀ (k : ℕ) {w : W}, w ∈ (P (idx k)).support →
      (g (idx k), w) ∈ (boxProdSeg g hg a b hab P k).support := fun k {w} hw ↦ by
    dsimp [boxProdSeg]
    rw [Walk.support_copy, Walk.support_concat, List.mem_append]
    refine Or.inl ?_
    rw [support_boxProdRight, List.mem_map]
    exact ⟨w, hw, rfl⟩
  have hseg_edge : ∀ (k : ℕ) {w₁ w₂ : W}, s(w₁, w₂) ∈ (P (idx k)).edges →
      s((g (idx k), w₁), (g (idx k), w₂)) ∈ (boxProdSeg g hg a b hab P k).edges :=
    fun k {w₁ w₂} hw ↦ by
      dsimp [boxProdSeg]
      rw [Walk.edges_copy, Walk.edges_concat, List.concat_eq_append, List.mem_append]
      refine Or.inl ?_
      rw [edges_boxProdRight, List.mem_map]
      exact ⟨s(w₁, w₂), hw, rfl⟩
  have hseg_bridge : ∀ k : ℕ,
      s((g (idx k), b (idx k)), (g (finCyclicSucc (idx k)), b (idx k))) ∈
        (boxProdSeg g hg a b hab P k).edges := fun k ↦ by
    dsimp [boxProdSeg]
    rw [Walk.edges_copy, Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton]
    exact Or.inr rfl
  have hpref_len : ∀ k : ℕ,
      (boxProdPrefixWalk g hg a b hab P k).length = ∑ j ∈ range k, ((P (idx j)).length + 1) := by
    intro k
    induction k with
    | zero => simp [boxProdPrefixWalk]
    | succ k ih =>
      rw [boxProdPrefixWalk, Walk.length_append, hseg_len, ih, sum_range_succ]
  have hpref_nd : ∀ k ≤ m,
      (boxProdPrefixWalk g hg a b hab P k).support.dropLast.Nodup ∧
        ∀ z ∈ (boxProdPrefixWalk g hg a b hab P k).support.dropLast,
          ∃ j < k, z.1 = g (idx j) := by
    intro k hk
    induction k with
    | zero => simp [boxProdPrefixWalk]
    | succ k ih =>
      obtain ⟨hnd_k, hmem_k⟩ := ih (by omega)
      rw [boxProdPrefixWalk, support_dropLast_append, hseg_dropLast]
      have hseg_nd : ((P (idx k)).support.map (g (idx k), ·)).Nodup :=
        (hP (idx k)).support_nodup.map fun _ _ h ↦ congrArg Prod.snd h
      have hdisj : ∀ z₁ ∈ (boxProdPrefixWalk g hg a b hab P k).support.dropLast,
          ∀ z₂ ∈ (P (idx k)).support.map (g (idx k), ·), z₁ ≠ z₂ := by
        intro z₁ hz₁ z₂ hz₂ hzeq
        obtain ⟨j, hj, hzj⟩ := hmem_k z₁ hz₁
        rw [List.mem_map] at hz₂
        obtain ⟨w, _, rfl⟩ := hz₂
        have heq := g.injective (hzj.symm.trans (congrArg Prod.fst hzeq))
        have hval := congrArg Fin.val heq
        simp only [idx, Nat.mod_eq_of_lt (by omega : j < m),
          Nat.mod_eq_of_lt (by omega : k < m)] at hval
        omega
      refine ⟨List.nodup_append.mpr ⟨hnd_k, hseg_nd, hdisj⟩, fun z hz ↦ ?_⟩
      rcases List.mem_append.mp hz with hz₁ | hz₂
      · obtain ⟨j, hj, hzj⟩ := hmem_k z hz₁
        exact ⟨j, by omega, hzj⟩
      · rw [List.mem_map] at hz₂
        obtain ⟨w, _, rfl⟩ := hz₂
        exact ⟨k, Nat.lt_succ_self k, rfl⟩
  have hpref_supp : ∀ (k j : ℕ), j < k → ∀ {w : W}, w ∈ (P (idx j)).support →
      (g (idx j), w) ∈ (boxProdPrefixWalk g hg a b hab P k).support := by
    intro k
    induction k with
    | zero => intro _ hj; omega
    | succ k ih =>
      intro j hj w hw
      rw [boxProdPrefixWalk, Walk.mem_support_append_iff]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact Or.inl (ih j hlt hw)
      · exact Or.inr (hseg_supp j hw)
  have hpref_edge : ∀ (k j : ℕ), j < k → ∀ {w₁ w₂ : W}, s(w₁, w₂) ∈ (P (idx j)).edges →
      s((g (idx j), w₁), (g (idx j), w₂)) ∈ (boxProdPrefixWalk g hg a b hab P k).edges := by
    intro k
    induction k with
    | zero => intro _ hj; omega
    | succ k ih =>
      intro j hj w₁ w₂ hw
      rw [boxProdPrefixWalk, Walk.edges_append, List.mem_append]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact Or.inl (ih j hlt hw)
      · exact Or.inr (hseg_edge j hw)
  have hpref_bridge : ∀ (k j : ℕ), j < k →
      s((g (idx j), b (idx j)), (g (finCyclicSucc (idx j)), b (idx j))) ∈
        (boxProdPrefixWalk g hg a b hab P k).edges := by
    intro k
    induction k with
    | zero => intro _ hj; omega
    | succ k ih =>
      intro j hj
      rw [boxProdPrefixWalk, Walk.edges_append, List.mem_append]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact Or.inl (ih j hlt)
      · exact Or.inr (hseg_bridge j)
  have hstart_eq : (g ⟨0 % m, Nat.mod_lt 0 (NeZero.pos m)⟩,
      a ⟨0 % m, Nat.mod_lt 0 (NeZero.pos m)⟩) = (g 0, a 0) := by
    rw [show (⟨0 % m, Nat.mod_lt 0 (NeZero.pos m)⟩ : Fin m) = 0 from hidx_zero]
  have hend_eq : (g ⟨m % m, Nat.mod_lt m (NeZero.pos m)⟩,
      a ⟨m % m, Nat.mod_lt m (NeZero.pos m)⟩) = (g 0, a 0) := by
    rw [show (⟨m % m, Nat.mod_lt m (NeZero.pos m)⟩ : Fin m) = 0 from hidx_m]
  let c : (G □ H).Walk (g 0, a 0) (g 0, a 0) :=
    (boxProdPrefixWalk g hg a b hab P m).copy hstart_eq hend_eq
  have hc_len : c.length = (∑ i : Fin m, (P i).length) + m := by
    rw [Walk.length_copy, hpref_len, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (P (idx j)).length) m]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hidx_lt i.isLt]
  have hc_nn : ¬ c.Nil := by
    rw [Walk.not_nil_iff_lt_length, hc_len]
    omega
  have hc_drop : c.dropLast.IsPath := by
    rw [Walk.isPath_def, Walk.support_dropLast hc_nn, Walk.support_copy]
    exact (hpref_nd m le_rfl).1
  have hc_cyc : c.IsCycle :=
    Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨hc_drop, by rw [hc_len]; omega⟩
  refine ⟨c, hc_cyc, hc_len, fun i w hw ↦ ?_, fun i w₁ w₂ hw ↦ ?_, fun i ↦ ?_⟩
  · have hi := hidx_lt i.isLt
    have h := hpref_supp m i.val i.isLt (w := w) (by rw [hi]; exact hw)
    rw [Walk.support_copy]
    rw [hi] at h
    exact h
  · have hi := hidx_lt i.isLt
    have h := hpref_edge m i.val i.isLt (w₁ := w₁) (w₂ := w₂) (by rw [hi]; exact hw)
    rw [Walk.edges_copy]
    rw [hi] at h
    exact h
  · have hi := hidx_lt i.isLt
    have h := hpref_bridge m i.val i.isLt
    rw [Walk.edges_copy]
    rw [hi] at h
    exact h

/-- **Cycle stitching in Cartesian box products**: given a cyclic ordering `g : Fin m ≃ V` (`3 ≤ m`)
of `G` and vertex-disjoint paths `P i : H.Walk (a i) (b i)` in `H` of length at least `1` aligned
by `b i = a (finCyclicSucc i)`, stitching the lifted fiber paths together with the bridge edges
`s((g i, b i), (g (finCyclicSucc i), b i))` yields a simple cycle in `G □ H` of length
`(∑ i, (P i).length) + m`. -/
theorem boxProd_cycle_of_paths {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {m : ℕ} [NeZero m] (g : Fin m ≃ V) (hm : 3 ≤ m)
    (hg : ∀ i : Fin m, G.Adj (g i) (g (finCyclicSucc i)))
    (a b : Fin m → W) (hab : ∀ i : Fin m, b i = a (finCyclicSucc i))
    (P : ∀ i : Fin m, H.Walk (a i) (b i))
    (hP : ∀ i : Fin m, (P i).IsPath)
    (hlen : ∀ i : Fin m, 1 ≤ (P i).length) :
    ∃ c : (G □ H).Walk (g 0, a 0) (g 0, a 0),
      c.IsCycle ∧
      c.length = (∑ i : Fin m, (P i).length) + m ∧
      (∀ (i : Fin m) {w : W}, w ∈ (P i).support → (g i, w) ∈ c.support) ∧
      (∀ (i : Fin m) {w₁ w₂ : W}, s(w₁, w₂) ∈ (P i).edges →
        s((g i, w₁), (g i, w₂)) ∈ c.edges) ∧
      (∀ i : Fin m, s((g i, b i), (g (finCyclicSucc i), b i)) ∈ c.edges) := by
  obtain ⟨c, hcyc, hclen, hsupp, hedge, hbr⟩ :=
    boxProd_cycle_of_paths_aux g hm hg a b hab P hP
  have hsum_ge : m ≤ ∑ i : Fin m, (P i).length := by
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, (P i).length := sum_le_sum fun i _ ↦ hlen i
  have hc_ge : 2 * m ≤ c.length := by omega
  exact ⟨c, Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
    ⟨hcyc.isPath_dropLast, by omega⟩, hclen, hsupp, hedge, hbr⟩

/-- **Hamiltonian cycle stitching in Cartesian box products**: when every fiber path `P i` in
`boxProd_cycle_of_paths` is a Hamiltonian path of `H`, the stitched cycle in `G □ H` is a
Hamiltonian cycle. -/
theorem boxProd_hamiltonianCycle_of_paths {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ} [NeZero m] (g : Fin m ≃ V) (hm : 3 ≤ m)
    (hg : ∀ i : Fin m, G.Adj (g i) (g (finCyclicSucc i)))
    (a b : Fin m → W) (hab : ∀ i : Fin m, b i = a (finCyclicSucc i))
    (P : ∀ i : Fin m, H.Walk (a i) (b i))
    (hP : ∀ i : Fin m, (P i).IsHamiltonian) :
    ∃ c : (G □ H).Walk (g 0, a 0) (g 0, a 0), c.IsHamiltonianCycle := by
  obtain ⟨c, hcyc, _, hsupp, _, _⟩ :=
    boxProd_cycle_of_paths_aux g hm hg a b hab P fun i ↦ (hP i).isPath
  refine ⟨c, Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hcyc, fun ⟨v, w⟩ ↦ ?_⟩⟩
  have h := hsupp (g.symm v) ((hP (g.symm v)).mem_support w)
  rwa [g.apply_symm_apply] at h

/-- Every hypercube graph `hypercubeGraph n` is vertex-transitive via coordinatewise `xor`
translations. -/
theorem isVertexTransitive_hypercubeGraph (n : ℕ) : (hypercubeGraph n).IsVertexTransitive := by
  rw [isVertexTransitive_iff]
  intro u v
  let d : Fin n → Bool := fun i ↦ Bool.xor (u i) (v i)
  let φEquiv : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x i ↦ Bool.xor (x i) (d i)
      invFun := fun x i ↦ Bool.xor (x i) (d i)
      left_inv := fun x ↦ funext fun i ↦ by
        dsimp only; cases x i <;> cases d i <;> simp
      right_inv := fun x ↦ funext fun i ↦ by
        dsimp only; cases x i <;> cases d i <;> simp }
  refine ⟨⟨φEquiv, ?_⟩, funext fun i ↦ ?_⟩
  · intro x y
    simp only [hypercubeGraph_adj, ne_eq, φEquiv, Equiv.coe_fn_mk]
    refine exists_congr fun i ↦ and_congr ?_ (forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_)
    · cases x i <;> cases y i <;> cases d i <;> decide
    · cases x j <;> cases y j <;> cases d j <;> decide
  · dsimp [φEquiv, d]
    cases u i <;> cases v i <;> rfl

/-- The `2`-dimensional hypercube graph `hypercubeGraph 2` is vertex-transitive. -/
theorem isVertexTransitive_hypercubeGraph_two : (hypercubeGraph 2).IsVertexTransitive :=
  isVertexTransitive_hypercubeGraph 2

/-- For every edge `{u, v}` of the `2`-cube `hypercubeGraph 2`, there exists a Hamiltonian cycle
based at `u` whose first step traverses `u` to `v`. -/
theorem exists_isHamiltonianCycle_hypercubeGraph_two_of_adj {u v : Fin 2 → Bool}
    (hadj : (hypercubeGraph 2).Adj u v) :
    ∃ c : (hypercubeGraph 2).Walk u u, c.IsHamiltonianCycle ∧ c.snd = v := by
  obtain ⟨i, hv⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
  subst hv
  let j : Fin 2 := 1 - i
  have hij : i ≠ j := by fin_cases i <;> decide
  let w₁ : Fin 2 → Bool := Function.update u i (!u i)
  let w₂ : Fin 2 → Bool := Function.update w₁ j (!w₁ j)
  let w₃ : Fin 2 → Bool := Function.update u j (!u j)
  have h01 : (hypercubeGraph 2).Adj u w₁ := adj_hypercubeGraph_update u i (Bool.not_ne_self _)
  have h12 : (hypercubeGraph 2).Adj w₁ w₂ := adj_hypercubeGraph_update w₁ j (Bool.not_ne_self _)
  have hw₂_eq : w₂ = Function.update w₃ i (!w₃ i) := by
    funext k
    by_cases hki : k = i
    · subst hki
      simp [w₂, w₁, w₃, Function.update_of_ne hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [w₂, w₁, w₃, Function.update_of_ne hij.symm]
      · simp [w₂, w₁, w₃, hki, hkj]
  have h23 : (hypercubeGraph 2).Adj w₂ w₃ :=
    (hw₂_eq ▸ adj_hypercubeGraph_update w₃ i (Bool.not_ne_self _)).symm
  have h30 : (hypercubeGraph 2).Adj w₃ u :=
    (adj_hypercubeGraph_update u j (Bool.not_ne_self _)).symm
  let c : (hypercubeGraph 2).Walk u u := .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  have hw_u1 : u ≠ w₁ := h01.ne
  have hw_u2 : u ≠ w₂ := fun h ↦ by
    have hj := congrFun h j
    simp only [w₂, w₁, Function.update_self, Function.update_of_ne hij.symm] at hj
    exact Bool.not_ne_self (u j) hj.symm
  have hw_u3 : u ≠ w₃ := h30.ne.symm
  have hw_12 : w₁ ≠ w₂ := h12.ne
  have hw_13 : w₁ ≠ w₃ := fun h ↦ by
    have hi := congrFun h i
    simp [w₁, w₃, Function.update_of_ne hij] at hi
  have hw_23 : w₂ ≠ w₃ := h23.ne
  have hnd : c.dropLast.support.Nodup := by
    simp [c, hw_u1, hw_u2, hw_u3, hw_12, hw_13, hw_23]
  have hcyc : c.IsCycle :=
    Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨Walk.IsPath.mk' hnd, by simp [c]⟩
  have hham : c.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcyc, by simp [c]⟩
  exact ⟨c, hham, rfl⟩

/-- Positive witness: the `2`-cube `hypercubeGraph 2` is vertex-bipancyclic. -/
theorem isVertexBipancyclic_hypercubeGraph_two : (hypercubeGraph 2).IsVertexBipancyclic := by
  refine ⟨isBipartite_hypercubeGraph 2, fun u ℓ h4 hℓ heven ↦ ?_⟩
  have hcard : Fintype.card (Fin 2 → Bool) = 4 := by simp
  have hℓ_eq : ℓ = 4 := by omega
  subst hℓ_eq
  let v : Fin 2 → Bool := Function.update u 0 (!u 0)
  have hadj : (hypercubeGraph 2).Adj u v := adj_hypercubeGraph_update u 0 (Bool.not_ne_self _)
  obtain ⟨c, hc, _⟩ := exists_isHamiltonianCycle_hypercubeGraph_two_of_adj hadj
  exact ⟨c, hc.isCycle, by simpa [hcard] using hc.length_eq⟩

end BoxProductTheorems

/-! ### 3. Fast Computable List-Based Cycle and Hamiltonian-Path Checkers -/

section ListWalkCheckers

/-- Fast recursive `Bool` checker verifying that consecutive vertices in `L` are adjacent in `G`. -/
def isWalkList {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : List V → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (G.Adj x y) && G.isWalkList (y :: rest)

/-- Definitional characterization of `SimpleGraph.isWalkList` on lists of length at least `2`. -/
theorem isWalkList_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (rest : List V) :
    G.isWalkList (x :: y :: rest) = (decide (G.Adj x y) && G.isWalkList (y :: rest)) := rfl

/-- Soundness and completeness of `SimpleGraph.isWalkList` with respect to `List.IsChain G.Adj`. -/
@[simp, grind =]
theorem isWalkList_eq_true_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : List V) : G.isWalkList L = true ↔ L.IsChain G.Adj := by
  match L with
  | [] => simp [isWalkList]
  | [_] => simp [isWalkList]
  | x :: y :: rest =>
    rw [isWalkList_def, Bool.and_eq_true, decide_eq_true_eq, isWalkList_eq_true_iff (y :: rest)]
    exact List.isChain_cons_cons.symm

/-- Fast recursive `Bool` checker verifying that `L : List V` has length at least `3`, no duplicate
vertices, adjacent consecutive vertices, and an edge from its last vertex back to its first. -/
def isCycleList {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → Bool
  | a :: b :: c :: rest =>
    G.isWalkList (a :: b :: c :: rest) &&
      decide (G.Adj ((a :: b :: c :: rest).getLast (by simp)) a) &&
      decide (a :: b :: c :: rest).Nodup
  | _ => false

/-- Soundness and completeness of `SimpleGraph.isCycleList`. -/
@[simp, grind =]
theorem isCycleList_eq_true_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (L : List V) :
    G.isCycleList L = true ↔
      3 ≤ L.length ∧ L.Nodup ∧ L.IsChain G.Adj ∧
        ∃ h : L ≠ [], G.Adj (L.getLast h) (L.head h) := by
  match L with
  | [] => simp [isCycleList]
  | [_] => simp [isCycleList]
  | [_, _] => simp [isCycleList]
  | a :: b :: c :: rest =>
    simp only [isCycleList, Bool.and_eq_true, isWalkList_eq_true_iff, decide_eq_true_eq,
      List.length_cons, List.head_cons, ne_eq, reduceCtorEq, not_false_eq_true, exists_true_left]
    constructor
    · rintro ⟨⟨hc, hl⟩, hnd⟩
      exact ⟨by omega, hnd, hc, hl⟩
    · rintro ⟨_, hnd, hc, hl⟩
      exact ⟨⟨hc, hl⟩, hnd⟩

/-- Fast recursive `Bool` checker verifying that `L : List V` is a Hamiltonian path of `G` from `u`
to `v`: it starts at `u`, ends at `v`, has length `Fintype.card V`, has no duplicate vertices, and
steps along edges of `G`. -/
def isHamPathList {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) (L : List V) : Bool :=
  (L.head? == some u) && (L.getLast? == some v) && (L.length == Fintype.card V) &&
    G.isWalkList L && decide L.Nodup

/-- Definitional expansion of `SimpleGraph.isHamPathList`. -/
theorem isHamPathList_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) (L : List V) :
    G.isHamPathList u v L =
      ((L.head? == some u) && (L.getLast? == some v) && (L.length == Fintype.card V) &&
        G.isWalkList L && decide L.Nodup) := rfl

/-- Soundness and completeness of `SimpleGraph.isHamPathList`. -/
@[simp, grind =]
theorem isHamPathList_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {L : List V} :
    G.isHamPathList u v L = true ↔
      L.head? = some u ∧ L.getLast? = some v ∧ L.length = Fintype.card V ∧
        L.IsChain G.Adj ∧ L.Nodup := by
  simp only [isHamPathList, Bool.and_eq_true, beq_iff_eq, isWalkList_eq_true_iff,
    decide_eq_true_eq, and_assoc]

/-- Any vertex `u ∈ L` of a list passing `SimpleGraph.isCycleList` is the basepoint of a simple
cycle of length `L.length` in `G`. -/
theorem exists_isCycle_of_isCycleList_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : List V} (h : G.isCycleList L = true) {u : V} (hu : u ∈ L) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length = L.length := by
  obtain ⟨h3, hnd, hchain, hne, hlast⟩ := (isCycleList_eq_true_iff L).mp h
  let a := L.head hne
  let L' := L ++ [a]
  have hne' : L' ≠ [] := by simp [L']
  have hhead' : L'.head hne' = a := by
    cases L with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  have hlast' : L'.getLast hne' = a := by simp [L']
  have hchain' : L'.IsChain G.Adj := by
    refine List.isChain_append.mpr ⟨hchain, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
    rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at hx
    rw [List.head?_cons, Option.mem_some_iff] at hy
    rw [← hx, ← hy]
    exact hlast
  let w : G.Walk a a := (Walk.ofSupport L' hne' hchain').copy hhead' hlast'
  have hw_supp : w.support = L ++ [a] := by
    simp [w, L']
  have hw_len : w.length = L.length := by
    have hs := w.length_support
    rw [hw_supp, List.length_append, List.length_singleton] at hs
    omega
  have hw_nn : ¬ w.Nil := by
    rw [Walk.not_nil_iff_lt_length, hw_len]
    omega
  have hw_drop : w.dropLast.IsPath := by
    rw [Walk.isPath_def, Walk.support_dropLast hw_nn, hw_supp,
      List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
    exact hnd
  have hw_cyc : w.IsCycle :=
    Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨hw_drop, by omega⟩
  have hu_w : u ∈ w.support := by
    rw [hw_supp, List.mem_append]
    exact Or.inl hu
  exact ⟨w.rotate u hu_w, (Walk.isCycle_rotate hu_w).mpr hw_cyc,
    by rw [Walk.length_rotate, hw_len]⟩

/-- Any list `L` passing `SimpleGraph.isCycleList` yields a simple cycle of length `L.length` in
`G`. -/
theorem exists_isCycle_of_isCycleList {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : List V} (h : G.isCycleList L = true) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = L.length := by
  have hne : L ≠ [] := ((isCycleList_eq_true_iff L).mp h).2.2.2.choose
  exact ⟨L.head hne, exists_isCycle_of_isCycleList_at h (List.head_mem hne)⟩

/-- Any list `L` passing `SimpleGraph.isCycleList` witnesses `cycleGraph L.length ⊑ G`. -/
theorem cycleGraph_isContained_of_isCycleList {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : List V} (h : G.isCycleList L = true) :
    cycleGraph L.length ⊑ G := by
  have h3 : 3 ≤ L.length := ((isCycleList_eq_true_iff L).mp h).1
  obtain ⟨u, c, hc, hlen⟩ := exists_isCycle_of_isCycleList h
  exact (cycleGraph_isContained_iff (by omega)).mpr ⟨u, c, hc, hlen⟩

/-- Any list `L` passing `SimpleGraph.isHamPathList u v L` yields a Hamiltonian walk
`p : G.Walk u v`. -/
theorem exists_isHamiltonian_of_isHamPathList {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {L : List V}
    (h : G.isHamPathList u v L = true) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨hhead, hlast, hlen, hchain, hnd⟩ := isHamPathList_eq_true_iff.mp h
  have hne : L ≠ [] := by
    intro hnil
    rw [hnil, List.head?_nil] at hhead
    cases hhead
  have hhead' : L.head hne = u := by
    rw [← Option.some_inj, ← List.head?_eq_some_head hne]
    exact hhead
  have hlast' : L.getLast hne = v := by
    rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hne]
    exact hlast
  let p : G.Walk u v := (Walk.ofSupport L hne hchain).copy hhead' hlast'
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_copy, Walk.support_ofSupport]
    exact hnd
  have hp_len : p.length = Fintype.card V - 1 := by
    rw [Walk.length_copy, Walk.length_ofSupport, hlen]
  exact ⟨p, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp_path, hp_len⟩⟩

end ListWalkCheckers

end SimpleGraph
