module

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Traceability, Path Number, and Bag Intervals in Path Decompositions

This module develops traceable simple graphs, the path number (maximum vertex count of a simple
path) of a finite simple graph, its behavior under subgraphs, disjoint sums, connected components,
vertex deletions, and acyclic induced-path-free graphs, together with closed-interval and
bag-hitting properties of path decompositions under standard Lean axioms.

## Main declarations

* `SimpleGraph.IsTraceable`, `SimpleGraph.pathNumber`: traceability and maximum simple-path
  vertex count, attainment, `pathGraph` containment, monotonicity, and concrete formulas.
* `SimpleGraph.pathNumber_sum`, `SimpleGraph.pathNumber_eq_iSup_connectedComponent`,
  `SimpleGraph.pathwidth_eq_iSup_connectedComponent`,
  `SimpleGraph.pathNumber_induce_not_isIsolated`, `SimpleGraph.pathwidth_induce_not_isIsolated`,
  `SimpleGraph.pathNumber_le_of_induce_compl`,
  `SimpleGraph.IsAcyclic.pathNumber_lt_of_isInducedSubgraphFree_pathGraph`: component, isolated,
  vertex-deletion, and induced-path-free forest laws.
* `SimpleGraph.isPathDecomposition_iff_exists_icc`,
  `SimpleGraph.IsPathDecomposition.exists_icc_bag_inter_nonempty_of_connected`,
  `SimpleGraph.exists_isPathDecompositionOfWidthLe_bag_nonempty`,
  `SimpleGraph.pathwidth_induce_compl_le_sub_one_of_forall_bag_inter_nonempty`: bag intervals,
  cliques, nonempty-bag normalization, and universal bag-hitting width reduction.

## References

* Maria Chudnovsky, Julien Codsi, Matjaž Krnc, Martin Milanič, *Excluding paths and bicliques*,
  arXiv:2607.13995 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section TraceabilityAndPathNumber

variable {V W : Type*}

/-- A simple graph `G` is *traceable* if it admits a Hamiltonian walk visiting every vertex of
`G` exactly once. -/
def IsTraceable (G : SimpleGraph V) : Prop :=
  let _ : DecidableEq V := Classical.typeDecidableEq V
  ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

/-- Definitional unfolding of `SimpleGraph.IsTraceable`. -/
lemma isTraceable_def [DecidableEq V] (G : SimpleGraph V) :
    G.IsTraceable = ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  dsimp only [IsTraceable]; congr!

/-- Equivalence unfolding `SimpleGraph.IsTraceable`. -/
@[simp, grind =] lemma isTraceable_iff [DecidableEq V] {G : SimpleGraph V} :
    G.IsTraceable ↔ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := iff_of_eq (isTraceable_def G)

private lemma isTraceable_iff_exists_isPath_forall_mem {G : SimpleGraph V} :
    G.IsTraceable ↔ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ w : V, w ∈ p.support := by
  classical
  rw [isTraceable_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    Walk.isHamiltonian_iff_isPath_and_forall_mem_support

/-- Every traceable graph has a nonempty vertex type. -/
theorem IsTraceable.nonempty {G : SimpleGraph V} (h : G.IsTraceable) : Nonempty V :=
  let ⟨u, _, _, _⟩ := h; ⟨u⟩

/-- Every traceable graph is connected. -/
theorem IsTraceable.connected {G : SimpleGraph V} (h : G.IsTraceable) : G.Connected := by
  classical
  obtain ⟨_, _, _, hp⟩ := isTraceable_iff.mp h; exact hp.connected

/-- Spanning-subgraph monotonicity of `SimpleGraph.IsTraceable`. -/
theorem IsTraceable.mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (h : G₁.IsTraceable) :
    G₂.IsTraceable := by
  classical
  obtain ⟨u, v, p, hp⟩ := isTraceable_iff.mp h
  exact isTraceable_iff.mpr ⟨u, v, p.mapLe hle, hp.mapLe hle⟩

private lemma Iso.isTraceable_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : G.IsTraceable) : H.IsTraceable := by
  classical
  obtain ⟨u, v, p, hp⟩ := isTraceable_iff.mp h
  exact isTraceable_iff.mpr ⟨e u, e v, p.map e.toHom, hp.map e.bijective⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsTraceable`. -/
theorem Iso.isTraceable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsTraceable ↔ H.IsTraceable := ⟨e.isTraceable_imp, e.symm.isTraceable_imp⟩

/-- No simple graph on an empty vertex type is traceable. -/
theorem not_isTraceable_of_isEmpty [IsEmpty V] {G : SimpleGraph V} : ¬ G.IsTraceable :=
  fun h ↦ not_isEmpty_iff.mpr h.nonempty ‹IsEmpty V›

/-- The *path number* `G.pathNumber` of a finite simple graph `G` is the supremum of vertex counts
`p.support.length` over all simple paths `p` in `G` (equal to `0` when `V` is empty). -/
@[nolint unusedArguments] noncomputable def pathNumber [Finite V] (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = m}

/-- Definitional unfolding of `SimpleGraph.pathNumber`. -/
@[nolint unusedArguments] lemma pathNumber_def [Finite V] (G : SimpleGraph V) :
    G.pathNumber = sSup {m : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = m} :=
  Eq.symm rfl

private lemma pathSupportLengths_bddAbove [Finite V] (G : SimpleGraph V) :
    BddAbove {m : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = m} := by
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨_, _, _, hp, heq⟩ ↦ heq ▸ hp.support_nodup.length_le_card⟩

/-- Every simple path `p` in a finite graph `G` has `p.support.length ≤ G.pathNumber`. -/
theorem Walk.IsPath.length_support_le_pathNumber [Finite V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : p.support.length ≤ G.pathNumber := by
  rw [pathNumber_def]; exact le_csSup (pathSupportLengths_bddAbove G) ⟨u, v, p, hp, rfl⟩

/-- Every finite simple graph on a nonempty vertex type contains a simple path whose vertex count
equals `G.pathNumber`. -/
theorem exists_isPath_length_support_eq_pathNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = G.pathNumber := by
  let ⟨v₀⟩ := ‹Nonempty V›; rw [pathNumber_def]
  have hne : {m : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = m}.Nonempty :=
    ⟨1, v₀, v₀, Walk.nil, Walk.IsPath.nil, rfl⟩
  exact Nat.sSup_mem hne (pathSupportLengths_bddAbove G)

/-- The path number of any graph on an empty vertex type is `0`. -/
@[simp] theorem pathNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.pathNumber = 0 := by
  rw [pathNumber_def]
  have hemp : {m : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = m} = ∅ := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, -⟩; exact isEmptyElim u
  rw [hemp]; simp

/-- For `1 ≤ m`, `m ≤ G.pathNumber` if and only if `G` contains a simple path on at least `m`
vertices. -/
theorem le_pathNumber_iff [Finite V] {G : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m) :
    m ≤ G.pathNumber ↔ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ m ≤ p.support.length := by
  refine ⟨fun hle ↦ ?_, fun ⟨_, _, _, hp, hmp⟩ ↦ hmp.trans hp.length_support_le_pathNumber⟩
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [G.pathNumber_of_isEmpty] at hle; omega
  · obtain ⟨u, v, p, hp, hlen⟩ := G.exists_isPath_length_support_eq_pathNumber
    exact ⟨u, v, p, hp, hlen ▸ hle⟩

private def pathGraphIntervalWalk : ∀ {n : ℕ} (a b : Fin n), a ≤ b →
    { p : (pathGraph n).Walk a b // p.IsPath ∧ p.length = b.val - a.val ∧
      ∀ x : Fin n, x ∈ p.support ↔ a ≤ x ∧ x ≤ b }
  | n, a, b, hab =>
    if hlt : a < b then by
      have hablt : a.val < b.val := Fin.lt_def.mp hlt
      let a' : Fin n := ⟨a.val + 1, by omega⟩
      have hadj : (pathGraph n).Adj a a' := pathGraph_adj.mpr (.inl rfl)
      obtain ⟨q, hqpath, hqlen, hqmem⟩ :=
        pathGraphIntervalWalk a' b (Fin.le_def.mpr (by dsimp [a']; omega))
      have hnotmem : a ∉ q.support := by rw [hqmem]; simp only [Fin.le_def, a']; omega
      refine ⟨Walk.cons hadj q, (Walk.cons_isPath_iff hadj q).mpr ⟨hqpath, hnotmem⟩,
        by simp only [Walk.length_cons, hqlen, a']; omega, fun x ↦ ?_⟩
      simp only [Walk.support_cons, List.mem_cons, hqmem, Fin.le_def, a']
      refine ⟨fun h ↦ by rcases h with rfl | ⟨_, _⟩ <;> omega, fun ⟨h1, h2⟩ ↦ ?_⟩
      rcases eq_or_lt_of_le h1 with heq | hgt
      · exact .inl (Fin.ext heq.symm)
      · exact .inr ⟨by omega, h2⟩
    else by
      obtain rfl : a = b := le_antisymm hab (not_lt.mp hlt)
      refine ⟨Walk.nil, Walk.IsPath.nil, by simp, fun x ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton]
      exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1⟩
termination_by _ a b _ => b.val - a.val
decreasing_by have := Fin.lt_def.mp hlt; omega

private def pathGraphCastLECopy {m n : ℕ} (hmn : m ≤ n) : Copy (pathGraph m) (pathGraph n) where
  toHom := { toFun := Fin.castLE hmn, map_rel' := fun h ↦ by rw [pathGraph_adj] at h ⊢; simpa }
  injective' := Fin.castLE_injective hmn

/-- For `1 ≤ m`, `m ≤ G.pathNumber` if and only if `pathGraph m ⊑ G`. -/
theorem le_pathNumber_iff_pathGraph_isContained [Finite V] {G : SimpleGraph V} {m : ℕ}
    (hm : 1 ≤ m) : m ≤ G.pathNumber ↔ pathGraph m ⊑ G := by
  classical
  rw [le_pathNumber_iff hm]
  refine ⟨fun ⟨_, _, p, hp, hmp⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
  · rw [Walk.length_support] at hmp
    exact (pathGraphCastLECopy hmp).isContained.trans hp.isContained_pathGraph
  · let a : Fin m := ⟨0, hm⟩; let b : Fin m := ⟨m - 1, by omega⟩
    obtain ⟨w, hwpath, hwlen, -⟩ :=
      pathGraphIntervalWalk a b (Fin.le_def.mpr (by dsimp [a, b]; omega))
    have hqpath : (w.map f.toHom).IsPath :=
      Walk.IsPath.mk' (by rw [Walk.support_map]; exact hwpath.support_nodup.map f.injective)
    refine ⟨f a, f b, w.map f.toHom, hqpath, ?_⟩
    rw [Walk.support_map, List.length_map, Walk.length_support, hwlen]; dsimp [a, b]; omega

/-- Upper-bound characterization: `G.pathNumber ≤ m` iff every simple path in `G` has at most `m`
vertices. -/
theorem pathNumber_le_iff [Finite V] {G : SimpleGraph V} {m : ℕ} :
    G.pathNumber ≤ m ↔ ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsPath → p.support.length ≤ m := by
  refine ⟨fun h _ _ p hp ↦ hp.length_support_le_pathNumber.trans h, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [G.pathNumber_of_isEmpty]; exact Nat.zero_le m
  · obtain ⟨_, _, p, hp, hlen⟩ := G.exists_isPath_length_support_eq_pathNumber
    exact hlen ▸ h p hp

/-- Every finite simple graph on a nonempty vertex type has path number at least `1`. -/
theorem one_le_pathNumber [Finite V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.pathNumber :=
  let ⟨v⟩ := ‹Nonempty V›; (Walk.IsPath.nil (G := G) (u := v)).length_support_le_pathNumber

/-- On a finite vertex type `V`, `G.pathNumber = 0` if and only if `V` is empty. -/
theorem pathNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) : G.pathNumber = 0 ↔ IsEmpty V := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ G.pathNumber_of_isEmpty⟩
  by_contra hne; have : Nonempty V := not_isEmpty_iff.mp hne; have := G.one_le_pathNumber; omega

/-- Every finite simple graph with at least one edge (`G ≠ ⊥`) has path number at least `2`. -/
theorem two_le_pathNumber_of_ne_bot [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    2 ≤ G.pathNumber := by
  have hex : ∃ u v : V, G.Adj u v := by by_contra! h; apply hG; ext u v; simp [h u v]
  obtain ⟨u, v, hadj⟩ := hex
  simpa using (Walk.IsPath.of_adj hadj).length_support_le_pathNumber

/-- On a finite vertex type `V`, `G.pathNumber ≤ 1` if and only if `G = ⊥`. -/
theorem pathNumber_le_one_iff_eq_bot [Finite V] {G : SimpleGraph V} :
    G.pathNumber ≤ 1 ↔ G = ⊥ := by
  refine ⟨fun hle ↦ by by_contra hne; have := two_le_pathNumber_of_ne_bot hne; omega, ?_⟩
  rintro rfl; rw [pathNumber_le_iff]; intro _ _ p _
  cases p with | nil => simp | cons hadj _ => exact hadj.elim

/-- On a nonempty finite vertex type, the edgeless graph `⊥` has path number `1`. -/
@[simp]
theorem pathNumber_bot_of_nonempty [Finite V] [Nonempty V] :
    (⊥ : SimpleGraph V).pathNumber = 1 :=
  le_antisymm (pathNumber_le_one_iff_eq_bot.mpr rfl) (one_le_pathNumber ⊥)

/-- On a finite vertex type `V`, `G.pathNumber ≤ Nat.card V`. -/
theorem pathNumber_le_natCard [Finite V] (G : SimpleGraph V) : G.pathNumber ≤ Nat.card V := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, pathNumber_le_iff]
  exact fun _ _ _ hp ↦ hp.support_nodup.length_le_card

/-- On a nonempty finite vertex type `V`, `G` is traceable iff `G.pathNumber = Nat.card V`. -/
theorem isTraceable_iff_pathNumber_eq_natCard [Finite V] [Nonempty V] {G : SimpleGraph V} :
    G.IsTraceable ↔ G.pathNumber = Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [isTraceable_def, Nat.card_eq_fintype_card]
  refine ⟨fun ⟨_, _, p, hp⟩ ↦ le_antisymm
    (Nat.card_eq_fintype_card (α := V) ▸ G.pathNumber_le_natCard)
    (hp.length_support ▸ hp.isPath.length_support_le_pathNumber), fun heq ↦ ?_⟩
  obtain ⟨u, v, p, hp, hlen⟩ := G.exists_isPath_length_support_eq_pathNumber
  refine ⟨u, v, p, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp, ?_⟩⟩
  rw [Walk.length_support] at hlen; omega

end TraceabilityAndPathNumber

section MonotonicityAndConcreteGraphs

variable {V W : Type*}

/-- Spanning-subgraph monotonicity: if `G₁ ≤ G₂`, then `G₁.pathNumber ≤ G₂.pathNumber`. -/
theorem pathNumber_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    G₁.pathNumber ≤ G₂.pathNumber := by
  rw [pathNumber_le_iff]; intro _ _ p hp
  have hq : (p.map (.ofLE hle)).IsPath :=
    Walk.IsPath.mk' (by rw [Walk.support_map]; exact hp.support_nodup.map Function.injective_id)
  have hlen := hq.length_support_le_pathNumber; rwa [Walk.support_map, List.length_map] at hlen

/-- Subgraph-copy monotonicity: `f : H.Copy G` implies `H.pathNumber ≤ G.pathNumber`. -/
theorem Copy.pathNumber_le [Finite V] [Finite W] {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H.Copy G) : H.pathNumber ≤ G.pathNumber := by
  rw [pathNumber_le_iff]; intro _ _ p hp
  have hq : (p.map f.toHom).IsPath :=
    Walk.IsPath.mk' (by rw [Walk.support_map]; exact hp.support_nodup.map f.injective)
  have hlen := hq.length_support_le_pathNumber; rwa [Walk.support_map, List.length_map] at hlen

/-- Subgraph-containment monotonicity: `H ⊑ G` implies `H.pathNumber ≤ G.pathNumber`. -/
theorem IsContained.pathNumber_le [Finite V] [Finite W] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : H ⊑ G) : H.pathNumber ≤ G.pathNumber := let ⟨f⟩ := h; f.pathNumber_le

/-- Induced-embedding monotonicity: `f : H ↪g G` implies `H.pathNumber ≤ G.pathNumber`. -/
theorem Embedding.pathNumber_le [Finite V] [Finite W] {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) : H.pathNumber ≤ G.pathNumber := f.toCopy.pathNumber_le

/-- Graph isomorphism invariance of `SimpleGraph.pathNumber`. -/
theorem Iso.pathNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.pathNumber = H.pathNumber :=
  le_antisymm e.toCopy.pathNumber_le e.symm.toCopy.pathNumber_le

/-- Induced-subgraph monotonicity of `SimpleGraph.pathNumber`. -/
theorem pathNumber_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).pathNumber ≤ G.pathNumber := (Embedding.induce S).pathNumber_le

/-- For every `n ≥ 1`, the `n`-vertex path graph `pathGraph n` is traceable. -/
theorem isTraceable_pathGraph {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).IsTraceable := by
  rw [isTraceable_iff_exists_isPath_forall_mem]
  let a : Fin n := ⟨0, hn⟩; let b : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨w, hwpath, -, hwmem⟩ :=
    pathGraphIntervalWalk a b (Fin.le_def.mpr (by dsimp [a, b]; omega))
  exact ⟨a, b, w, hwpath, fun x ↦
    (hwmem x).mpr ⟨Fin.le_def.mpr (Nat.zero_le _), Fin.le_def.mpr (by dsimp [b]; omega)⟩⟩

/-- The path number of `pathGraph n` equals `n` for every `n : ℕ`. -/
@[simp] theorem pathNumber_pathGraph (n : ℕ) : (pathGraph n).pathNumber = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact pathNumber_of_isEmpty (pathGraph 0)
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [isTraceable_iff_pathNumber_eq_natCard.mp (isTraceable_pathGraph hn), Nat.card_fin]

/-- The path number of `(⊤ : SimpleGraph V)` on a finite vertex type `V` equals `Nat.card V`. -/
@[simp] theorem pathNumber_top [Finite V] : (⊤ : SimpleGraph V).pathNumber = Nat.card V := by
  apply le_antisymm (pathNumber_le_natCard _)
  rw [← (Iso.completeGraph (Finite.equivFin V).symm).pathNumber_eq]
  exact (pathNumber_pathGraph (Nat.card V)).symm.trans_le (pathNumber_mono le_top)

private def bipartiteAlternatingEquiv (t : ℕ) : Fin (2 * t) ≃ Fin t ⊕ Fin t where
  toFun k := if k.val % 2 = 0 then .inl ⟨k.val / 2, by omega⟩ else .inr ⟨k.val / 2, by omega⟩
  invFun | .inl i => ⟨2 * i.val, by omega⟩ | .inr i => ⟨2 * i.val + 1, by omega⟩
  left_inv k := by dsimp; split_ifs <;> exact Fin.ext (by dsimp; omega)
  right_inv
    | .inl i => by
      dsimp; have h0 : (2 * i.val) % 2 = 0 := by omega
      simp only [h0, ↓reduceIte, Sum.inl.injEq]; exact Fin.ext (by dsimp; omega)
    | .inr i => by
      dsimp; have h1 : ¬ (2 * i.val + 1) % 2 = 0 := by omega
      simp only [h1, ↓reduceIte, Sum.inr.injEq]; exact Fin.ext (by dsimp; omega)

/-- For every `t ≥ 1`, `completeBipartiteGraph (Fin t) (Fin t)` is traceable. -/
theorem isTraceable_completeBipartiteGraph_self {t : ℕ} (ht : 1 ≤ t) :
    (completeBipartiteGraph (Fin t) (Fin t)).IsTraceable := by
  let f : pathGraph (2 * t) →g completeBipartiteGraph (Fin t) (Fin t) :=
    { toFun := bipartiteAlternatingEquiv t
      map_rel' := fun {u v} hadj ↦ by
        have huv := pathGraph_adj.mp hadj; dsimp [bipartiteAlternatingEquiv]
        by_cases hu : u.val % 2 = 0
        · have hv : ¬ v.val % 2 = 0 := by omega
          simp [hu, hv, completeBipartiteGraph]
        · have hv : v.val % 2 = 0 := by omega
          simp [hu, hv, completeBipartiteGraph] }
  rw [isTraceable_iff_exists_isPath_forall_mem]
  obtain ⟨u, v, p, hp, hmem⟩ :=
    isTraceable_iff_exists_isPath_forall_mem.mp (isTraceable_pathGraph (n := 2 * t) (by omega))
  refine ⟨f u, f v, p.map f, Walk.IsPath.mk' ?_, fun y ↦ ?_⟩
  · rw [Walk.support_map]; exact hp.support_nodup.map (bipartiteAlternatingEquiv t).injective
  · rw [Walk.support_map, List.mem_map]
    exact ⟨_, hmem _, (bipartiteAlternatingEquiv t).apply_symm_apply y⟩

/-- The path number of `completeBipartiteGraph (Fin t) (Fin t)` equals `2 * t` for all `t : ℕ`. -/
@[simp] theorem pathNumber_completeBipartiteGraph_self (t : ℕ) :
    (completeBipartiteGraph (Fin t) (Fin t)).pathNumber = 2 * t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact pathNumber_of_isEmpty _
  · have : Nonempty (Fin t ⊕ Fin t) := ⟨.inl ⟨0, ht⟩⟩
    rw [isTraceable_iff_pathNumber_eq_natCard.mp (isTraceable_completeBipartiteGraph_self ht),
      Nat.card_sum, Nat.card_fin]; omega

end MonotonicityAndConcreteGraphs

section DisjointSumComponentsDeletionAndForests

variable {V W : Type*}

private def liftWalkSumInl {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {u : V} {y : V ⊕ W} (p : (G ⊕g H).Walk (.inl u) y),
      (v : V) × { q : G.Walk u v // q.support.map Sum.inl = p.support }
  | u, _, .nil => ⟨u, .nil, rfl⟩
  | _, _, .cons (v := .inl _) hadj rest =>
    let ⟨v', q, hq⟩ := liftWalkSumInl rest; ⟨v', .cons (sum_adj_inl.mp hadj) q, by simp [hq]⟩
  | _, _, .cons (v := .inr w) hadj _ => (not_adj_sum_inl_inr _ w hadj).elim

private def liftWalkSumInr {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {u : W} {y : V ⊕ W} (p : (G ⊕g H).Walk (.inr u) y),
      (v : W) × { q : H.Walk u v // q.support.map Sum.inr = p.support }
  | u, _, .nil => ⟨u, .nil, rfl⟩
  | _, _, .cons (v := .inr _) hadj rest =>
    let ⟨v', q, hq⟩ := liftWalkSumInr rest; ⟨v', .cons (sum_adj_inr.mp hadj) q, by simp [hq]⟩
  | _, _, .cons (v := .inl w) hadj _ => (not_adj_sum_inl_inr w _ hadj.symm).elim

/-- The path number of a disjoint sum `G ⊕g H` equals `max G.pathNumber H.pathNumber`. -/
@[simp]
theorem pathNumber_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).pathNumber = max G.pathNumber H.pathNumber := by
  refine le_antisymm (pathNumber_le_iff.mpr ?_)
    (max_le Embedding.sumInl.pathNumber_le Embedding.sumInr.pathNumber_le)
  rintro (u | u) y p hp
  · obtain ⟨_, q, hq⟩ := liftWalkSumInl p
    have hqp : q.IsPath := Walk.IsPath.mk' ((hq ▸ hp.support_nodup).of_map Sum.inl)
    have hlen : p.support.length = q.support.length := by rw [← hq, List.length_map]
    exact (hlen ▸ hqp.length_support_le_pathNumber).trans (le_max_left _ _)
  · obtain ⟨_, q, hq⟩ := liftWalkSumInr p
    have hqp : q.IsPath := Walk.IsPath.mk' ((hq ▸ hp.support_nodup).of_map Sum.inr)
    have hlen : p.support.length = q.support.length := by rw [← hq, List.length_map]
    exact (hlen ▸ hqp.length_support_le_pathNumber).trans (le_max_right _ _)

private def induceSplitIsoSum (G : SimpleGraph V) {U A B : Set V} [DecidablePred (· ∈ A)]
    (hU : U = A ∪ B) (hdisj : Disjoint A B) (hadj : ∀ ⦃x y : V⦄, x ∈ A → y ∈ B → ¬ G.Adj x y) :
    G.induce U ≃g G.induce A ⊕g G.induce B where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦
        if hxA : x ∈ A then .inl ⟨x, hxA⟩ else .inr ⟨x, (hU ▸ hx).resolve_left hxA⟩
      invFun := Sum.elim (fun ⟨x, hxA⟩ ↦ ⟨x, hU.symm ▸ .inl hxA⟩)
        (fun ⟨x, hxB⟩ ↦ ⟨x, hU.symm ▸ .inr hxB⟩)
      left_inv := fun _ ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun z ↦ by
        rcases z with ⟨x, hxA⟩ | ⟨x, hxB⟩
        · simp [hxA]
        · simp [Set.disjoint_right.mp hdisj hxB] }
  map_rel_iff' := fun {u v} ↦ by
    rcases u with ⟨x, hx⟩; rcases v with ⟨y, hy⟩; dsimp; split_ifs with hxA hyA hyA
    · simp
    · exact ⟨fun h ↦ (not_adj_sum_inl_inr _ _ h).elim,
        fun h ↦ (hadj hxA ((hU ▸ hy).resolve_left hyA) h).elim⟩
    · exact ⟨fun h ↦ (not_adj_sum_inl_inr _ _ h.symm).elim,
        fun h ↦ (hadj hyA ((hU ▸ hx).resolve_left hxA) h.symm).elim⟩
    · simp

private lemma induce_connectedComponent_finset_le [Finite V] (G : SimpleGraph V)
    (s : Finset G.ConnectedComponent) :
    (∀ m : ℕ, (∀ C ∈ s, C.toSimpleGraph.pathNumber ≤ m) →
      (G.induce {v : V | G.connectedComponentMk v ∈ s}).pathNumber ≤ m) ∧
    (∀ k : ℕ, (∀ C ∈ s, C.toSimpleGraph.pathwidth ≤ k) →
      (G.induce {v : V | G.connectedComponentMk v ∈ s}).pathwidth ≤ k) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨fun m _ ↦ ?_, fun k _ ↦ ?_⟩
    · have : IsEmpty ↑({v : V | G.connectedComponentMk v ∈ (∅ : Finset _)} : Set V) :=
        ⟨fun ⟨_, hv⟩ ↦ Finset.notMem_empty _ hv⟩
      rw [pathNumber_of_isEmpty]; exact Nat.zero_le m
    · have hbot : G.induce {v : V | G.connectedComponentMk v ∈ (∅ : Finset _)} = ⊥ := by
        ext ⟨_, hv⟩; exact (Finset.notMem_empty _ hv).elim
      rw [hbot, pathwidth_bot]; exact Nat.zero_le k
  | cons C s hCs ih =>
    let B : Set V := {v : V | G.connectedComponentMk v ∈ s}
    have hAB : {v : V | G.connectedComponentMk v ∈ s.cons C hCs} = C.supp ∪ B := by
      ext v; simp [B, ConnectedComponent.mem_supp_iff]
    have hdisj : Disjoint C.supp B := Set.disjoint_left.mpr fun v hvA hvB ↦
      hCs ((ConnectedComponent.mem_supp_iff _ _).mp hvA ▸ hvB)
    let iso := induceSplitIsoSum G hAB hdisj fun _ _ hxA hyB hxy ↦
      Set.disjoint_left.mp hdisj (C.mem_supp_of_adj_mem_supp hxA hxy) hyB
    refine ⟨fun m hm ↦ ?_, fun k hk ↦ ?_⟩
    · rw [iso.pathNumber_eq, pathNumber_sum]
      exact max_le (hm C (Finset.mem_cons_self C s))
        (ih.1 m fun D hD ↦ hm D (Finset.mem_cons_of_mem hD))
    · rw [iso.pathwidth_eq, pathwidth_sum]
      exact max_le (hk C (Finset.mem_cons_self C s))
        (ih.2 k fun D hD ↦ hk D (Finset.mem_cons_of_mem hD))

/-- The path number of a finite graph equals the supremum of the path numbers of its connected
components. -/
theorem pathNumber_eq_iSup_connectedComponent [Finite V] (G : SimpleGraph V) :
    G.pathNumber = ⨆ C : G.ConnectedComponent, C.toSimpleGraph.pathNumber := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  rcases isEmpty_or_nonempty V with hE | hNE
  · have : IsEmpty G.ConnectedComponent := ⟨fun C ↦ C.ind isEmptyElim⟩; simp
  · let ⟨v₀⟩ := hNE; have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk v₀⟩
    have hbdd : BddAbove (Set.range fun C : G.ConnectedComponent ↦ C.toSimpleGraph.pathNumber) :=
      (Set.toFinite _).bddAbove
    refine le_antisymm ?_ (ciSup_le fun C ↦ G.pathNumber_induce_le C.supp)
    have huniv : {v : V | G.connectedComponentMk v ∈ (Finset.univ : Finset _)} = Set.univ := by
      ext v; simp
    have hle := (induce_connectedComponent_finset_le G Finset.univ).1
      (⨆ C : G.ConnectedComponent, C.toSimpleGraph.pathNumber) (fun C _ ↦ le_ciSup hbdd C)
    rwa [huniv, G.induceUnivIso.pathNumber_eq] at hle

/-- The pathwidth of a finite graph equals the supremum of the pathwidths of its connected
components. -/
theorem pathwidth_eq_iSup_connectedComponent [Finite V] (G : SimpleGraph V) :
    G.pathwidth = ⨆ C : G.ConnectedComponent, C.toSimpleGraph.pathwidth := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  rcases isEmpty_or_nonempty V with hE | hNE
  · have : IsEmpty G.ConnectedComponent := ⟨fun C ↦ C.ind isEmptyElim⟩
    rw [Subsingleton.elim G ⊥, pathwidth_bot]; simp
  · let ⟨v₀⟩ := hNE; have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk v₀⟩
    have hbdd : BddAbove (Set.range fun C : G.ConnectedComponent ↦ C.toSimpleGraph.pathwidth) :=
      (Set.toFinite _).bddAbove
    refine le_antisymm ?_ (ciSup_le fun C ↦ G.pathwidth_induce_le C.supp)
    have huniv : {v : V | G.connectedComponentMk v ∈ (Finset.univ : Finset _)} = Set.univ := by
      ext v; simp
    have hle := (induce_connectedComponent_finset_le G Finset.univ).2
      (⨆ C : G.ConnectedComponent, C.toSimpleGraph.pathwidth) (fun C _ ↦ le_ciSup hbdd C)
    rwa [huniv, G.induceUnivIso.pathwidth_eq] at hle

private def nonIsolatedSplitIso (G : SimpleGraph V) [DecidablePred fun v ↦ ¬ G.IsIsolated v] :
    G ≃g G.induce {v : V | ¬ G.IsIsolated v} ⊕g G.induce {v : V | ¬ G.IsIsolated v}ᶜ :=
  G.induceUnivIso.symm.trans (induceSplitIsoSum G (Set.union_compl_self _).symm
    disjoint_compl_right fun x y _ hy hxy ↦ (by simpa using hy : G.IsIsolated y) x hxy.symm)

private lemma induce_compl_not_isIsolated_eq_bot (G : SimpleGraph V) :
    G.induce {v : V | ¬ G.IsIsolated v}ᶜ = ⊥ := by
  ext ⟨x, hx⟩ ⟨y, _⟩; simp [(by simpa using hx : G.IsIsolated x) y]

/-- Deleting all isolated vertices from a finite graph with `G ≠ ⊥` preserves `G.pathNumber`. -/
theorem pathNumber_induce_not_isIsolated [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    (G.induce {v : V | ¬ G.IsIsolated v}).pathNumber = G.pathNumber := by
  classical
  have h2 := two_le_pathNumber_of_ne_bot hG
  have hsum : G.pathNumber = max (G.induce {v : V | ¬ G.IsIsolated v}).pathNumber
      (G.induce {v : V | ¬ G.IsIsolated v}ᶜ).pathNumber := by
    rw [(nonIsolatedSplitIso G).pathNumber_eq, pathNumber_sum]
  have hle1 := pathNumber_le_one_iff_eq_bot.mpr (induce_compl_not_isIsolated_eq_bot G)
  omega

/-- Deleting all isolated vertices from a finite graph with `G ≠ ⊥` preserves `G.pathwidth`. -/
theorem pathwidth_induce_not_isIsolated [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    (G.induce {v : V | ¬ G.IsIsolated v}).pathwidth = G.pathwidth := by
  classical
  have h1 : 1 ≤ G.pathwidth := Nat.pos_of_ne_zero (mt pathwidth_eq_zero_iff.mp hG)
  have hsum : G.pathwidth = max (G.induce {v : V | ¬ G.IsIsolated v}).pathwidth
      (G.induce {v : V | ¬ G.IsIsolated v}ᶜ).pathwidth := by
    rw [(nonIsolatedSplitIso G).pathwidth_eq, pathwidth_sum]
  have h0 : (G.induce {v : V | ¬ G.IsIsolated v}ᶜ).pathwidth < G.pathwidth := by
    rw [induce_compl_not_isIsolated_eq_bot G, pathwidth_bot]; exact h1
  omega

private inductive WalkComplSplit {G : SimpleGraph V} (S : Set V) :
    ∀ {u v : V}, G.Walk u v → Type _
  | allCompl {u v : V} {p : G.Walk u v} (hu : u ∈ Sᶜ) (hv : v ∈ Sᶜ)
      (q : (G.induce Sᶜ).Walk ⟨u, hu⟩ ⟨v, hv⟩) (hsupp : q.support.map Subtype.val = p.support) :
      WalkComplSplit S p
  | endHit {u v : V} {p : G.Walk u v} (hu : u ∈ Sᶜ) (hw : V) (hwc : hw ∈ Sᶜ) (hv : v ∈ S)
      (q : (G.induce Sᶜ).Walk ⟨u, hu⟩ ⟨hw, hwc⟩)
      (hsupp : p.support = q.support.map Subtype.val ++ [v]) : WalkComplSplit S p
  | midHit {u v : V} {p : G.Walk u v} (hu : u ∈ Sᶜ) (hw : V) (hwc : hw ∈ Sᶜ) (x : V) (hx : x ∈ S)
      (y : V) (q₁ : (G.induce Sᶜ).Walk ⟨u, hu⟩ ⟨hw, hwc⟩) (q₂ : G.Walk y v)
      (hsupp : p.support = q₁.support.map Subtype.val ++ (x :: q₂.support))
      (hlen : q₂.length < p.length) : WalkComplSplit S p

private def splitWalkAtFirstMem {G : SimpleGraph V} (S : Set V) [DecidablePred (· ∈ S)] :
    ∀ {u v : V} (p : G.Walk u v), u ∈ Sᶜ → WalkComplSplit S p
  | u, _, .nil, hu => .allCompl hu hu .nil rfl
  | u, _, .cons (v := x) hadj rest, hu =>
    if hx : x ∈ S then
      match rest with
      | .nil => .endHit hu u hu hx .nil rfl
      | .cons (v := y) _ q₂ => .midHit hu u hu x hx y .nil q₂ rfl (by simp)
    else
      have hadj' : (G.induce Sᶜ).Adj ⟨u, hu⟩ ⟨x, hx⟩ := hadj
      match splitWalkAtFirstMem S rest hx with
      | .allCompl _ hv q hsupp => .allCompl hu hv (.cons hadj' q) (by simp [hsupp])
      | .endHit _ hw hwc hv q hsupp => .endHit hu hw hwc hv (.cons hadj' q) (by simp [hsupp])
      | .midHit _ hw hwc s hs y q₁ q₂ hsupp hlen =>
        .midHit hu hw hwc s hs y (.cons hadj' q₁) q₂ (by simp [hsupp])
          (by simp only [Walk.length_cons]; omega)

private lemma path_support_length_le_mul_induce_compl [Finite V] (G : SimpleGraph V) (S : Set V)
    [DecidablePred (· ∈ S)] :
    ∀ (n : ℕ) {u v : V} (p : G.Walk u v), p.length ≤ n → p.IsPath →
      p.support.length ≤ ((p.support.filter (· ∈ S)).length + 1) * (G.induce Sᶜ).pathNumber +
        (p.support.filter (· ∈ S)).length := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v p hplen hp
    let pn := (G.induce Sᶜ).pathNumber
    change p.support.length ≤
      ((p.support.filter (· ∈ S)).length + 1) * pn + (p.support.filter (· ∈ S)).length
    by_cases hu : u ∈ S
    · cases p with
      | nil => simp [hu]
      | cons hadj q =>
        have hqp : q.IsPath := ((Walk.cons_isPath_iff hadj q).mp hp).1
        have hih := ih q.length (by simp only [Walk.length_cons] at hplen; omega) q le_rfl hqp
        change q.support.length ≤
          ((q.support.filter (· ∈ S)).length + 1) * pn + (q.support.filter (· ∈ S)).length at hih
        have hcnt : ((Walk.cons hadj q).support.filter (· ∈ S)).length =
            (q.support.filter (· ∈ S)).length + 1 := by simp [hu]
        have hslen : (Walk.cons hadj q).support.length = q.support.length + 1 := by simp
        have hmul : ((q.support.filter (· ∈ S)).length + 1) * pn ≤
            (((Walk.cons hadj q).support.filter (· ∈ S)).length + 1) * pn :=
          Nat.mul_le_mul_right pn (by omega)
        omega
    · have hfc : ∀ {a b : ↑(Sᶜ)} (q : (G.induce Sᶜ).Walk a b),
          (q.support.map Subtype.val).filter (· ∈ S) = [] := fun q ↦
        List.filter_eq_nil_iff.mpr fun _ hm hd ↦ by
          rcases List.mem_map.mp hm with ⟨⟨_, hw⟩, -, rfl⟩; exact hw (of_decide_eq_true hd)
      rcases splitWalkAtFirstMem S p hu with
        ⟨_, _, q, hsupp⟩ | ⟨_, _, _, hv, q, hsupp⟩ | ⟨_, _, _, x, hx, _, q₁, q₂, hsupp, hlen⟩
      · have hqp : q.IsPath := Walk.IsPath.mk' ((hsupp ▸ hp.support_nodup).of_map Subtype.val)
        have h1 : p.support.length ≤ pn := by
          have := hqp.length_support_le_pathNumber
          rwa [← List.length_map Subtype.val, hsupp] at this
        have hmul : 1 * pn ≤ ((p.support.filter (· ∈ S)).length + 1) * pn :=
          Nat.mul_le_mul_right pn (by omega)
        omega
      · have hqp : q.IsPath := Walk.IsPath.mk'
          ((List.nodup_append.mp (hsupp ▸ hp.support_nodup)).1.of_map Subtype.val)
        have h1 : q.support.length ≤ pn := hqp.length_support_le_pathNumber
        have hpslen : p.support.length = q.support.length + 1 := by simp [hsupp]
        have hcnt : (p.support.filter (· ∈ S)).length = 1 := by
          rw [hsupp, List.filter_append, hfc q]; simp [hv]
        rw [hcnt]; omega
      · have hnodup_all := List.nodup_append.mp (hsupp ▸ hp.support_nodup)
        have hq₁p : q₁.IsPath := Walk.IsPath.mk' (hnodup_all.1.of_map Subtype.val)
        have h1 : q₁.support.length ≤ pn := hq₁p.length_support_le_pathNumber
        have hih := ih q₂.length (lt_of_lt_of_le hlen hplen) q₂ le_rfl
          (Walk.IsPath.mk' (List.nodup_cons.mp hnodup_all.2.1).2)
        let c₂ := (q₂.support.filter (· ∈ S)).length
        change q₂.support.length ≤ (c₂ + 1) * pn + c₂ at hih
        have hpslen : p.support.length = q₁.support.length + 1 + q₂.support.length := by
          rw [hsupp, List.length_append, List.length_map, List.length_cons]; omega
        have hcnt : (p.support.filter (· ∈ S)).length = 1 + c₂ := by
          rw [hsupp, List.filter_append, hfc q₁, List.nil_append]
          have hfx : ((x :: q₂.support).filter (· ∈ S)).length = c₂ + 1 := by simp [c₂, hx]
          omega
        have halg : pn + 1 + ((c₂ + 1) * pn + c₂) =
            ((p.support.filter (· ∈ S)).length + 1) * pn + (p.support.filter (· ∈ S)).length := by
          rw [hcnt]; ring
        omega

/-- Deleting a set `S` of at most `k` vertices from a finite graph `G` yields
`G.pathNumber ≤ (k + 1) * (G.induce Sᶜ).pathNumber + k`. -/
theorem pathNumber_le_of_induce_compl [Finite V] (G : SimpleGraph V) {S : Set V} {k : ℕ}
    (hS : S.ncard ≤ k) : G.pathNumber ≤ (k + 1) * (G.induce Sᶜ).pathNumber + k := by
  classical
  rw [pathNumber_le_iff]; intro u v p hp
  let L := p.support.filter (· ∈ S)
  have hcnt_le : L.length ≤ k := by
    have hsub : (L.toFinset : Set V) ⊆ S := fun x hx ↦
      of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    have hcard : L.length = (L.toFinset : Set V).ncard := by
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup (hp.support_nodup.filter _)]
    exact (hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite S)).trans hS
  exact (path_support_length_le_mul_induce_compl G S p.length p le_rfl hp).trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right hcnt_le 1)) hcnt_le)

/-- Every finite acyclic graph (forest) that is induced-`pathGraph s`-free (`1 ≤ s`) has
`G.pathNumber < s`. -/
theorem IsAcyclic.pathNumber_lt_of_isInducedSubgraphFree_pathGraph [Finite V] {G : SimpleGraph V}
    (hac : G.IsAcyclic) {s : ℕ} (hs : 1 ≤ s) (hfree : G.IsInducedSubgraphFree (pathGraph s)) :
    G.pathNumber < s := by
  by_contra! hge
  obtain ⟨f⟩ := (le_pathNumber_iff_pathGraph_isContained hs).mp hge
  have forward : ∀ {i j : Fin s}, i ≤ j → G.Adj (f i) (f j) → (pathGraph s).Adj i j := by
    intro i j hij hadj
    obtain ⟨w, hwpath, hwlen, -⟩ := pathGraphIntervalWalk i j hij
    have hp : (w.map f.toHom).IsPath :=
      Walk.IsPath.mk' (by rw [Walk.support_map]; exact hwpath.support_nodup.map f.injective)
    have huniq : (⟨w.map f.toHom, hp⟩ : G.Path (f i) (f j)) =
        ⟨Walk.cons hadj Walk.nil, .of_adj hadj⟩ := (hac.subsingleton_path (f i) (f j)).elim _ _
    have hlen1 : (w.map f.toHom).length = 1 := by
      simpa using congrArg (fun q : G.Path (f i) (f j) ↦ q.val.length) huniq
    rw [Walk.length_map, hwlen] at hlen1
    have hilt : i.val < j.val :=
      Fin.lt_def.mp (lt_of_le_of_ne hij fun heq ↦ hadj.ne (congrArg f heq))
    exact pathGraph_adj.mpr (.inl (by omega))
  let emb : pathGraph s ↪g G :=
    { toEmbedding := f.toEmbedding
      map_rel_iff' := fun {i j} ↦ ⟨fun hadj ↦ (le_total i j).elim (fun h ↦ forward h hadj)
        (fun h ↦ (forward h hadj.symm).symm), fun hadj ↦ f.toHom.map_rel' hadj⟩ }
  exact (isInducedSubgraphFree_iff G (pathGraph s)).mp hfree |>.false emb

end DisjointSumComponentsDeletionAndForests

section PathDecompositionIntervalsAndHitting

variable {V : Type*}

private lemma nonempty_orderConvex_fin_iff_exists_icc {m : ℕ} {F : Set (Fin m)} :
    (F.Nonempty ∧ ∀ ⦃i j l : Fin m⦄, i ≤ j → j ≤ l → i ∈ F → l ∈ F → j ∈ F) ↔
      ∃ k l : Fin m, k ≤ l ∧ ∀ j : Fin m, j ∈ F ↔ k ≤ j ∧ j ≤ l := by
  classical
  refine ⟨fun ⟨⟨x, hx⟩, hconv⟩ ↦ ?_, fun ⟨k, l, hkl, hj⟩ ↦ ?_⟩
  · let S : Finset (Fin m) := Finset.univ.filter (· ∈ F)
    have hSne : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    refine ⟨S.min' hSne, S.max' hSne, S.min'_le _ (S.max'_mem hSne), fun j ↦ ⟨fun hjF ↦ ?_,
      fun ⟨hkj, hjl⟩ ↦ hconv hkj hjl (Finset.mem_filter.mp (S.min'_mem hSne)).2
        (Finset.mem_filter.mp (S.max'_mem hSne)).2⟩⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjF⟩
    exact ⟨S.min'_le j hjS, S.le_max' j hjS⟩
  · refine ⟨⟨k, (hj k).mpr ⟨le_rfl, hkl⟩⟩, fun i j r hij hjr hiF hrF ↦ ?_⟩
    exact (hj j).mpr ⟨((hj i).mp hiF).1.trans hij, hjr.trans ((hj r).mp hrF).2⟩

/-- Closed-interval characterization of path decompositions: `X : Fin m → Set V` is a path
decomposition of `G` iff `1 ≤ m`, every edge is covered by some bag, and for every vertex `v`,
the bags containing `v` form a nonempty closed interval `[k, l]` in `Fin m`. -/
theorem isPathDecomposition_iff_exists_icc {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V} :
    G.IsPathDecomposition X ↔
      1 ≤ m ∧ (∀ ⦃u v : V⦄, G.Adj u v → ∃ i : Fin m, u ∈ X i ∧ v ∈ X i) ∧
        ∀ v : V, ∃ k l : Fin m, k ≤ l ∧ ∀ j : Fin m, v ∈ X j ↔ k ≤ j ∧ j ≤ l := by
  rw [isPathDecomposition_iff]
  refine ⟨fun ⟨hm, hcov, hadj, hint⟩ ↦ ⟨hm, hadj, fun v ↦
    (nonempty_orderConvex_fin_iff_exists_icc (F := {j : Fin m | v ∈ X j})).mp
      ⟨Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v),
        fun _ _ _ hij hjl hvi hvl ↦ hint hij hjl ⟨hvi, hvl⟩⟩⟩,
    fun ⟨hm, hadj, hicc⟩ ↦ ⟨hm, ?_, hadj, fun i j l hij hjl v ⟨hvi, hvl⟩ ↦ ?_⟩⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, l, hkl, hj⟩ := hicc v; exact ⟨k, (hj k).mpr ⟨le_rfl, hkl⟩⟩
  · obtain ⟨k, r, _, hj⟩ := hicc v
    exact (hj j).mpr ⟨((hj i).mp hvi).1.trans hij, hjl.trans ((hj l).mp hvl).2⟩

/-- For any connected induced subgraph `G.induce S` and path decomposition `X : Fin m → Set V`,
the bag indices `j` meeting `S` form a nonempty closed interval `[l, k]` in `Fin m`. -/
theorem IsPathDecomposition.exists_icc_bag_inter_nonempty_of_connected {G : SimpleGraph V}
    {m : ℕ} {X : Fin m → Set V} (hX : G.IsPathDecomposition X) {S : Set V}
    (hconn : (G.induce S).Connected) :
    ∃ l k : Fin m, l ≤ k ∧ ∀ j : Fin m, (X j ∩ S).Nonempty ↔ l ≤ j ∧ j ≤ k := by
  have hTD := isPathDecomposition_iff_isTreeDecomposition_pathGraph.mp hX
  simpa [mem_bagFiber_iff] using
    (nonempty_orderConvex_fin_iff_exists_icc (F := bagFiber X S)).mp
      ⟨hTD.bagFiber_nonempty (Set.nonempty_coe_sort.mp hconn.nonempty),
        preconnected_induce_pathGraph_iff.mp (hTD.preconnected_bagFiber hconn.preconnected)⟩

/-- For any connected subgraph `H : G.Subgraph` and path decomposition `X : Fin m → Set V`, the
bag indices `j` meeting `H.verts` form a nonempty closed interval `[l, k]` in `Fin m`. -/
theorem IsPathDecomposition.exists_icc_bag_inter_verts_of_connected {G : SimpleGraph V} {m : ℕ}
    {X : Fin m → Set V} (hX : G.IsPathDecomposition X) {H : G.Subgraph} (hconn : H.Connected) :
    ∃ l k : Fin m, l ≤ k ∧ ∀ j : Fin m, (X j ∩ H.verts).Nonempty ↔ l ≤ j ∧ j ≤ k :=
  hX.exists_icc_bag_inter_nonempty_of_connected (hconn.coe.mono fun _ _ hadj ↦ H.adj_sub hadj)

/-- Every finite clique `K` of `G` is contained in at least one bag of any path decomposition of
`G`. -/
theorem IsPathDecomposition.exists_bag_superset_of_isClique {G : SimpleGraph V} {m : ℕ}
    {X : Fin m → Set V} (hX : G.IsPathDecomposition X) {K : Set V} (hfin : K.Finite)
    (hcl : G.IsClique K) : ∃ i : Fin m, K ⊆ X i :=
  (isPathDecomposition_iff_isTreeDecomposition_pathGraph.mp hX).exists_subset_bag_of_isClique
    hfin hcl

/-- Every finite simple graph on a nonempty vertex type admits a width-optimal path decomposition
whose bags are all nonempty. -/
theorem exists_isPathDecompositionOfWidthLe_bag_nonempty [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ (m : ℕ) (X : Fin m → Set V),
      G.IsPathDecompositionOfWidthLe X G.pathwidth ∧ ∀ i : Fin m, (X i).Nonempty := by
  classical
  obtain ⟨m₀, X₀, hPD₀, hbags₀⟩ := G.hasPathwidthLe_pathwidth
  let P : Finset (Fin m₀) := Finset.univ.filter fun i ↦ (X₀ i).Nonempty
  let ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨i₀, hi₀⟩ := hPD₀.exists_mem_of_vertex v₀
  have hPpos : 1 ≤ P.card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ⟨v₀, hi₀⟩⟩⟩
  let e : Fin P.card ≃o ↑P := P.orderIsoOfFin rfl
  let X : Fin P.card → Set V := fun j ↦ X₀ (e j).val
  refine ⟨P.card, X, ⟨⟨hPpos, ?_, ?_, fun _ _ _ h1 h2 ↦ hPD₀.inter_subset_of_le
    (Subtype.coe_le_coe.mpr (e.monotone h1)) (Subtype.coe_le_coe.mpr (e.monotone h2))⟩,
    fun j ↦ hbags₀ (e j).val⟩, fun j ↦ (Finset.mem_filter.mp (e j).property).2⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X]
    obtain ⟨i, hi⟩ := hPD₀.exists_mem_of_vertex v
    exact ⟨e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨v, hi⟩⟩⟩, by simp [hi]⟩
  · intro u v hadj; obtain ⟨i, hu, hv⟩ := hPD₀.exists_bag_of_adj hadj
    exact ⟨e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨u, hu⟩⟩⟩,
      by simp [X, hu], by simp [X, hv]⟩

/-- If `S ⊆ V` meets every bag of a width-optimal path decomposition `X` of a finite graph `G`,
then `(G.induce Sᶜ).pathwidth ≤ G.pathwidth - 1`. -/
theorem pathwidth_induce_compl_le_sub_one_of_forall_bag_inter_nonempty [Finite V]
    {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V}
    (hX : G.IsPathDecompositionOfWidthLe X G.pathwidth) {S : Set V}
    (hhit : ∀ i : Fin m, (X i ∩ S).Nonempty) :
    (G.induce Sᶜ).pathwidth ≤ G.pathwidth - 1 := by
  rcases Nat.eq_zero_or_pos G.pathwidth with hpw0 | hpw_pos
  · have := G.pathwidth_induce_le Sᶜ; omega
  · obtain ⟨hPD, hbags⟩ := hX
    let Y : Fin m → Set ↑(Sᶜ) := fun i ↦ Subtype.val ⁻¹' X i
    rw [pathwidth_le_iff]
    refine ⟨m, Y, ⟨hPD.one_le, ?_, fun _ _ h ↦ hPD.exists_bag_of_adj h,
      fun _ _ _ h1 h2 _ h ↦ hPD.inter_subset_of_le h1 h2 h⟩, fun i ↦ ⟨Set.toFinite _, ?_⟩⟩
    · ext ⟨v, _⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Y, Set.mem_preimage]
      exact hPD.exists_mem_of_vertex v
    · obtain ⟨s, hsX, hsS⟩ := hhit i
      have hs_notMem : s ∉ Subtype.val '' Y i := by rintro ⟨⟨_, hu⟩, -, rfl⟩; exact hu hsS
      have hsub : insert s (Subtype.val '' Y i) ⊆ X i := by
        rintro x (rfl | ⟨_, ha, rfl⟩)
        · exact hsX
        · exact ha
      have hcard : (Y i).ncard + 1 ≤ (X i).ncard := by
        rw [← Set.ncard_image_of_injective (Y i) Subtype.coe_injective,
          ← Set.ncard_insert_of_notMem hs_notMem (Set.toFinite _)]
        exact Set.ncard_le_ncard hsub (hbags i).1
      have := (hbags i).2; omega

end PathDecompositionIntervalsAndHitting

end SimpleGraph
