module

public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.Abel

/-!
# Graph Modules, Prime Graphs, Complete Joins, and Gallai Modular Quotients

This module develops graph modules (homogeneous sets), prime (indecomposable) simple graphs,
complete graph joins, De Morgan sum/join complementation duality, modular partitions, modular
quotient graphs, and Gallai's substitution reconstruction isomorphism on canonical `SimpleGraph`
carriers over arbitrary vertex types, together with connected-component / co-component modular
partitions and explicit primality / non-primality witnesses on `pathGraph 4` and `cycleGraph n`.

## Main declarations

* `SimpleGraph.IsModule`, `SimpleGraph.IsTrivialModule`, `SimpleGraph.IsPrimeGraph`
* `SimpleGraph.join`, `SimpleGraph.Embedding.joinInl`, `SimpleGraph.Embedding.joinInr`,
  `SimpleGraph.Iso.joinComm`, `SimpleGraph.Iso.joinAssoc`, `SimpleGraph.Iso.joinCongr`
* `SimpleGraph.compl_sum_eq_join_compl`, `SimpleGraph.compl_join_eq_sum_compl`
* `SimpleGraph.IsModularPartition`, `SimpleGraph.modularQuotient`, `SimpleGraph.subst`
* `SimpleGraph.IsModularPartition.quotientEmbedding`,
  `SimpleGraph.IsModularPartition.quotientIsoInduce`, `SimpleGraph.IsModularPartition.substIso`
* `SimpleGraph.pathGraphFourComplIso`, `SimpleGraph.isPrimeGraph_pathGraph_four`,
  `SimpleGraph.isPrimeGraph_cycleGraph_of_five_le`, `SimpleGraph.not_isPrimeGraph_cycleGraph_four`

## Source correspondence

* `def:sd_module_prime_join`: `SimpleGraph.IsModule`,
  `SimpleGraph.isModule_iff_forall_or_forall_not`, `SimpleGraph.IsTrivialModule`,
  `SimpleGraph.IsPrimeGraph`, `SimpleGraph.not_isPrimeGraph_iff`,
  `SimpleGraph.join`, `SimpleGraph.instDecidableRelJoinAdj`, `SimpleGraph.Embedding.joinInl`,
  `SimpleGraph.Embedding.joinInr`, `SimpleGraph.Embedding.join`, `SimpleGraph.Iso.joinComm`,
  `SimpleGraph.Iso.joinAssoc`, `SimpleGraph.Iso.joinCongr`
* `prop:sd_module_algebra_and_join`: `SimpleGraph.isModule_of_subsingleton`,
  `SimpleGraph.IsTrivialModule.isModule`, `SimpleGraph.isModule_bot`, `SimpleGraph.isModule_top`,
  `SimpleGraph.isPrimeGraph_of_subsingleton`, `SimpleGraph.isPrimeGraph_of_ncard_le_two`,
  `SimpleGraph.Iso.isModule_image_iff`, `SimpleGraph.Iso.isModule_preimage_iff`,
  `SimpleGraph.Iso.isPrimeGraph_iff`, `SimpleGraph.isModule_compl`,
  `SimpleGraph.isPrimeGraph_compl`, `SimpleGraph.Embedding.isModule_preimage`,
  `SimpleGraph.IsModule.induce`, `SimpleGraph.IsModule.isModule_image_iff_induce`,
  `SimpleGraph.IsModule.isModule_subset_iff`, `SimpleGraph.IsModule.inter`,
  `SimpleGraph.IsModule.union_of_nonempty_inter`, `SimpleGraph.IsModule.sdiff_of_not_subset`,
  `SimpleGraph.IsModule.symmDiff`, `SimpleGraph.compl_sum_eq_join_compl`,
  `SimpleGraph.compl_join_eq_sum_compl`, `SimpleGraph.IsModule.sum_inl`,
  `SimpleGraph.IsModule.sum_inr`, `SimpleGraph.isModule_sum_range_inl`,
  `SimpleGraph.isModule_sum_range_inr`, `SimpleGraph.IsModule.join_inl`,
  `SimpleGraph.IsModule.join_inr`, `SimpleGraph.isModule_join_range_inl`,
  `SimpleGraph.isModule_join_range_inr`, `SimpleGraph.not_isPrimeGraph_sum_left`,
  `SimpleGraph.not_isPrimeGraph_sum_right`, `SimpleGraph.not_isPrimeGraph_join_left`,
  `SimpleGraph.not_isPrimeGraph_join_right`
* `def:sd_modular_partition_quotient`: `SimpleGraph.IsModularPartition`,
  `SimpleGraph.isModularPartition_compl`, `SimpleGraph.modularQuotient`, `SimpleGraph.subst`,
  `SimpleGraph.Embedding.substFiber`, `SimpleGraph.instDecidableRelSubstAdj`
* `thm:sd_modular_quotient_substitution`:
  `SimpleGraph.IsModularPartition.modularQuotient_adj_iff_forall`,
  `SimpleGraph.IsModularPartition.compl_modularQuotient`,
  `SimpleGraph.IsModularPartition.quotientEmbedding`,
  `SimpleGraph.IsModularPartition.quotientIsoInduce`,
  `SimpleGraph.IsModularPartition.nonempty_quotient_embedding`,
  `SimpleGraph.isModule_subst_fiber`, `SimpleGraph.IsModularPartition.substIso`,
  `SimpleGraph.ConnectedComponent.isModule_supp`,
  `SimpleGraph.isModularPartition_connectedComponent`,
  `SimpleGraph.modularQuotient_connectedComponent_eq_bot`,
  `SimpleGraph.isModularPartition_compl_connectedComponent`,
  `SimpleGraph.modularQuotient_compl_connectedComponent_eq_top`,
  `SimpleGraph.pathGraphFourComplIso`, `SimpleGraph.isPrimeGraph_pathGraph_four`,
  `SimpleGraph.isPrimeGraph_cycleGraph_of_five_le`,
  `SimpleGraph.isModule_cycleGraph_four_pair`, `SimpleGraph.not_isPrimeGraph_cycleGraph_four`,
  `SimpleGraph.not_isModule_pathGraph_four_pair`

## References

* Marc Tedder, Derek Corneil, Michel Habib, Christophe Paul, *Simple, Linear-time Modular
  Decomposition (Extended Abstract)*, arXiv:0710.3901 (2007) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function

namespace SimpleGraph

/-! ### Graph modules, trivial modules, and prime graphs -/

section ModuleDefs

variable {V : Type*}

/-- A subset `M : Set V` is a *module* (or *homogeneous set*) of `G : SimpleGraph V` if every
vertex `x ∉ M` outside `M` has uniform adjacency across `M`: for all `u, v ∈ M`, `G.Adj x u` holds
if and only if `G.Adj x v` holds. -/
def IsModule (G : SimpleGraph V) (M : Set V) : Prop :=
  ∀ ⦃x : V⦄, x ∉ M → ∀ ⦃u v : V⦄, u ∈ M → v ∈ M → (G.Adj x u ↔ G.Adj x v)

/-- Definitional unfolding of `SimpleGraph.IsModule`. -/
theorem isModule_def (G : SimpleGraph V) (M : Set V) :
    G.IsModule M = (∀ ⦃x : V⦄, x ∉ M → ∀ ⦃u v : V⦄, u ∈ M → v ∈ M → (G.Adj x u ↔ G.Adj x v)) := rfl

/-- Equivalence unfolding `SimpleGraph.IsModule`. -/
@[grind =] theorem isModule_iff {G : SimpleGraph V} {M : Set V} :
    G.IsModule M ↔ ∀ ⦃x : V⦄, x ∉ M → ∀ ⦃u v : V⦄, u ∈ M → v ∈ M → (G.Adj x u ↔ G.Adj x v) :=
  Iff.rfl

/-- Any vertex `x ∉ M` outside a module `M` is adjacent to `u ∈ M` iff it is adjacent to `v ∈ M`. -/
theorem IsModule.adj_iff {G : SimpleGraph V} {M : Set V} (hM : G.IsModule M) {x u v : V}
    (hx : x ∉ M) (hu : u ∈ M) (hv : v ∈ M) : G.Adj x u ↔ G.Adj x v := hM hx hu hv

/-- Symmetric form of `SimpleGraph.IsModule.adj_iff`: `u ∈ M` is adjacent to `x ∉ M` iff `v ∈ M`
is adjacent to `x`. -/
theorem IsModule.adj_iff_left {G : SimpleGraph V} {M : Set V} (hM : G.IsModule M) {x u v : V}
    (hx : x ∉ M) (hu : u ∈ M) (hv : v ∈ M) : G.Adj u x ↔ G.Adj v x := by
  rw [adj_comm, hM.adj_iff hx hu hv, adj_comm]

/-- A subset `M` is a module of `G` if and only if every external vertex `x ∉ M` is either adjacent
to all of `M` or adjacent to none of `M`. -/
theorem isModule_iff_forall_or_forall_not {G : SimpleGraph V} {M : Set V} :
    G.IsModule M ↔ ∀ ⦃x : V⦄, x ∉ M → (∀ u ∈ M, G.Adj x u) ∨ (∀ u ∈ M, ¬ G.Adj x u) := by
  refine ⟨fun hM x hx ↦ ?_, fun h x hx u v hu hv ↦ ?_⟩
  · by_cases hex : ∃ u ∈ M, G.Adj x u
    · obtain ⟨u₀, hu₀, hadj⟩ := hex; exact Or.inl fun u hu ↦ (hM hx hu₀ hu).mp hadj
    · push Not at hex; exact Or.inr hex
  · exact (h hx).elim (fun hall ↦ ⟨fun _ ↦ hall v hv, fun _ ↦ hall u hu⟩)
      (fun hnone ↦ ⟨fun hxu ↦ (hnone u hu hxu).elim, fun hxv ↦ (hnone v hv hxv).elim⟩)

/-- Decidability of `SimpleGraph.IsModule` on finite vertex types with decidable membership and
adjacency. -/
instance instDecidableIsModule [Fintype V] (G : SimpleGraph V) (M : Set V)
    [DecidablePred (fun v ↦ v ∈ M)] [DecidableRel G.Adj] : Decidable (G.IsModule M) :=
  decidable_of_iff' _ isModule_iff

/-- A subset `M : Set V` is a *trivial module* if `M = Set.univ` or `M` is a subsingleton. -/
def IsTrivialModule (M : Set V) : Prop := M = Set.univ ∨ M.Subsingleton

/-- Definitional unfolding of `SimpleGraph.IsTrivialModule`. -/
theorem isTrivialModule_def (M : Set V) : IsTrivialModule M = (M = Set.univ ∨ M.Subsingleton) := rfl

/-- Equivalence unfolding `SimpleGraph.IsTrivialModule`. -/
@[grind =] theorem isTrivialModule_iff {M : Set V} :
    IsTrivialModule M ↔ M = Set.univ ∨ M.Subsingleton := Iff.rfl

@[simp] theorem isTrivialModule_empty : IsTrivialModule (∅ : Set V) :=
  Or.inr Set.subsingleton_empty

@[simp] theorem isTrivialModule_univ : IsTrivialModule (Set.univ : Set V) := Or.inl rfl

@[simp] theorem isTrivialModule_singleton (v : V) : IsTrivialModule ({v} : Set V) :=
  Or.inr Set.subsingleton_singleton

/-- A subset `M` fails to be a trivial module iff it is proper (`M ≠ Set.univ`) and nontrivial. -/
theorem not_isTrivialModule_iff {M : Set V} :
    ¬ IsTrivialModule M ↔ M ≠ Set.univ ∧ M.Nontrivial := by
  rw [isTrivialModule_iff, not_or, Set.not_subsingleton_iff]

/-- A simple graph `G : SimpleGraph V` is *prime* (or *indecomposable* with respect to modular
decomposition) if every module of `G` is trivial (`Set.univ` or a subsingleton). -/
def IsPrimeGraph (G : SimpleGraph V) : Prop :=
  ∀ ⦃M : Set V⦄, G.IsModule M → IsTrivialModule M

/-- Definitional unfolding of `SimpleGraph.IsPrimeGraph`. -/
theorem isPrimeGraph_def (G : SimpleGraph V) :
    G.IsPrimeGraph = (∀ ⦃M : Set V⦄, G.IsModule M → IsTrivialModule M) := rfl

/-- Equivalence unfolding `SimpleGraph.IsPrimeGraph`. -/
@[grind =] theorem isPrimeGraph_iff {G : SimpleGraph V} :
    G.IsPrimeGraph ↔ ∀ ⦃M : Set V⦄, G.IsModule M → IsTrivialModule M := Iff.rfl

/-- A simple graph fails to be prime if and only if it admits a proper nontrivial module. -/
theorem not_isPrimeGraph_iff {G : SimpleGraph V} :
    ¬ G.IsPrimeGraph ↔ ∃ M : Set V, G.IsModule M ∧ M ≠ Set.univ ∧ M.Nontrivial := by
  simp only [isPrimeGraph_iff, not_forall, not_isTrivialModule_iff, exists_prop]

end ModuleDefs

/-! ### Complete graph joins -/

section Join

variable {U V V' W W' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W}
  {H' : SimpleGraph W'} {K : SimpleGraph U}

/-- The *complete join* `G.join H` of `G : SimpleGraph V` and `H : SimpleGraph W` on `V ⊕ W`,
preserving internal adjacencies and joining every left vertex to every right vertex. -/
def join (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr u, .inr v => H.Adj u v
    | .inl _, .inr _ | .inr _, .inl _ => True
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inr _, .inr _ => H.adj_symm
    | .inl _, .inr _ | .inr _, .inl _ => id
  loopless.irrefl | .inl u => G.loopless.irrefl u | .inr w => H.loopless.irrefl w

/-- Definitional unfolding of adjacency in `SimpleGraph.join`. -/
theorem join_def (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inr u, .inr v => H.Adj u v
      | .inl _, .inr _ | .inr _, .inl _ => True := rfl

@[simp, grind =] theorem join_adj_inl {u v : V} :
    (G.join H).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =] theorem join_adj_inr {u v : W} :
    (G.join H).Adj (Sum.inr u) (Sum.inr v) ↔ H.Adj u v := Iff.rfl

@[simp, grind .] theorem join_adj_inl_inr (u : V) (w : W) :
    (G.join H).Adj (Sum.inl u) (Sum.inr w) := trivial

@[simp, grind .] theorem join_adj_inr_inl (w : W) (u : V) :
    (G.join H).Adj (Sum.inr w) (Sum.inl u) := trivial

/-- Full case-split characterization of adjacency in `G.join H`. -/
@[grind =]
theorem join_adj {x y : V ⊕ W} :
    (G.join H).Adj x y ↔
      (∃ u v : V, x = Sum.inl u ∧ y = Sum.inl v ∧ G.Adj u v) ∨
      (∃ u v : W, x = Sum.inr u ∧ y = Sum.inr v ∧ H.Adj u v) ∨
      (∃ u : V, ∃ w : W, x = Sum.inl u ∧ y = Sum.inr w) ∨
      (∃ w : W, ∃ u : V, x = Sum.inr w ∧ y = Sum.inl u) := by
  cases x <;> cases y <;> simp

/-- Decidability of adjacency in `G.join H` from decidability of adjacency in `G` and `H`. -/
instance instDecidableRelJoinAdj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G.join H).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inr u, .inr v => ‹DecidableRel H.Adj› u v
  | .inl _, .inr _ | .inr _, .inl _ => isTrue trivial

/-- Canonical induced graph embedding of the left summand `G` into `G.join H`. -/
def Embedding.joinInl : G ↪g G.join H := ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩

@[simp] theorem Embedding.joinInl_apply (u : V) :
    (Embedding.joinInl : G ↪g G.join H) u = Sum.inl u := rfl

/-- Canonical induced graph embedding of the right summand `H` into `G.join H`. -/
def Embedding.joinInr : H ↪g G.join H := ⟨⟨Sum.inr, Sum.inr_injective⟩, Iff.rfl⟩

@[simp] theorem Embedding.joinInr_apply (w : W) :
    (Embedding.joinInr : H ↪g G.join H) w = Sum.inr w := rfl

/-- Induced graph embedding between complete joins from embeddings of the two factors. -/
def Embedding.join (f : G ↪g G') (g : H ↪g H') : G.join H ↪g G'.join H' :=
  ⟨⟨Sum.map f g, f.injective.sumMap g.injective⟩, fun {x y} ↦ by cases x <;> cases y <;> simp⟩

@[simp] theorem Embedding.join_apply_inl (f : G ↪g G') (g : H ↪g H') (u : V) :
    Embedding.join f g (Sum.inl u) = Sum.inl (f u) := rfl

@[simp] theorem Embedding.join_apply_inr (f : G ↪g G') (g : H ↪g H') (w : W) :
    Embedding.join f g (Sum.inr w) = Sum.inr (g w) := rfl

/-- Commutativity isomorphism `G.join H ≃g H.join G` of complete graph joins. -/
def Iso.joinComm : G.join H ≃g H.join G :=
  ⟨Equiv.sumComm V W, fun {x y} ↦ by cases x <;> cases y <;> simp⟩

@[simp] theorem Iso.joinComm_apply_inl (u : V) :
    (Iso.joinComm : G.join H ≃g H.join G) (Sum.inl u) = Sum.inr u := rfl

@[simp] theorem Iso.joinComm_apply_inr (w : W) :
    (Iso.joinComm : G.join H ≃g H.join G) (Sum.inr w) = Sum.inl w := rfl

@[simp] theorem Iso.joinComm_symm :
    (Iso.joinComm : G.join H ≃g H.join G).symm = Iso.joinComm := by ext (u | w) <;> rfl

/-- Associativity isomorphism `(G.join H).join K ≃g G.join (H.join K)` of complete graph joins. -/
def Iso.joinAssoc : (G.join H).join K ≃g G.join (H.join K) :=
  ⟨Equiv.sumAssoc V W U, fun {x y} ↦ by
    rcases x with ((u | w) | z) <;> rcases y with ((u' | w') | z') <;> simp⟩

@[simp] theorem Iso.joinAssoc_apply_inl_inl (u : V) :
    (Iso.joinAssoc : (G.join H).join K ≃g G.join (H.join K)) (.inl (.inl u)) = .inl u := rfl

@[simp] theorem Iso.joinAssoc_apply_inl_inr (w : W) :
    (Iso.joinAssoc : (G.join H).join K ≃g G.join (H.join K)) (.inl (.inr w)) = .inr (.inl w) := rfl

@[simp] theorem Iso.joinAssoc_apply_inr (z : U) :
    (Iso.joinAssoc : (G.join H).join K ≃g G.join (H.join K)) (.inr z) = .inr (.inr z) := rfl

@[simp] theorem Iso.joinAssoc_symm_apply_inl (u : V) :
    (Iso.joinAssoc : (G.join H).join K ≃g G.join (H.join K)).symm (.inl u) = .inl (.inl u) := rfl

@[simp] theorem Iso.joinAssoc_symm_apply_inr_inl (w : W) :
    (Iso.joinAssoc : (G.join H).join K ≃g G.join (H.join K)).symm (.inr (.inl w)) =
      .inl (.inr w) := rfl

@[simp] theorem Iso.joinAssoc_symm_apply_inr_inr (z : U) :
    (Iso.joinAssoc : (G.join H).join K ≃g G.join (H.join K)).symm (.inr (.inr z)) = .inr z := rfl

/-- Congruence isomorphism `G.join H ≃g G'.join H'` induced by isomorphisms on the two factors. -/
def Iso.joinCongr (f : G ≃g G') (g : H ≃g H') : G.join H ≃g G'.join H' :=
  ⟨f.toEquiv.sumCongr g.toEquiv, fun {x y} ↦ by
    cases x <;> cases y <;> simp [f.map_adj_iff, g.map_adj_iff]⟩

@[simp] theorem Iso.joinCongr_apply_inl (f : G ≃g G') (g : H ≃g H') (u : V) :
    Iso.joinCongr f g (Sum.inl u) = Sum.inl (f u) := rfl

@[simp] theorem Iso.joinCongr_apply_inr (f : G ≃g G') (g : H ≃g H') (w : W) :
    Iso.joinCongr f g (Sum.inr w) = Sum.inr (g w) := rfl

@[simp] theorem Iso.joinCongr_symm (f : G ≃g G') (g : H ≃g H') :
    (Iso.joinCongr f g).symm = Iso.joinCongr f.symm g.symm := by ext (u | w) <;> rfl

end Join

/-! ### Closure algebra of modules and De Morgan sum/join duality -/

section ModuleAlgebra

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every subsingleton subset of vertices is a module of any simple graph. -/
theorem isModule_of_subsingleton {M : Set V} (hM : M.Subsingleton) : G.IsModule M :=
  fun _ _ _ _ hu hv ↦ by rw [hM hu hv]

/-- Every trivial subset (`Set.univ` or subsingleton) is a module of any simple graph. -/
theorem IsTrivialModule.isModule {M : Set V} (hM : IsTrivialModule M) : G.IsModule M :=
  hM.elim (fun h ↦ h ▸ fun x hx ↦ (hx (Set.mem_univ x)).elim) isModule_of_subsingleton

@[simp] theorem isModule_empty (G : SimpleGraph V) : G.IsModule ∅ := isTrivialModule_empty.isModule

@[simp] theorem isModule_univ (G : SimpleGraph V) : G.IsModule Set.univ :=
  isTrivialModule_univ.isModule

@[simp] theorem isModule_singleton (G : SimpleGraph V) (v : V) : G.IsModule {v} :=
  (isTrivialModule_singleton v).isModule

/-- Every vertex subset is a module of the edgeless graph `⊥`. -/
@[simp] theorem isModule_bot (M : Set V) : (⊥ : SimpleGraph V).IsModule M := by
  intro _ _ _ _ _ _; simp

/-- Every vertex subset is a module of the complete graph `⊤`. -/
@[simp] theorem isModule_top (M : Set V) : (⊤ : SimpleGraph V).IsModule M := by
  intro x hx u v hu hv
  simp [ne_of_mem_of_not_mem hu hx |>.symm, ne_of_mem_of_not_mem hv hx |>.symm]

/-- Every simple graph on a subsingleton vertex type is prime. -/
theorem isPrimeGraph_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : G.IsPrimeGraph :=
  fun _ _ ↦ Or.inr Set.subsingleton_of_subsingleton

/-- Every simple graph on a finite vertex type of cardinality at most `2` is prime. -/
theorem isPrimeGraph_of_ncard_le_two [Finite V] {G : SimpleGraph V}
    (hV : (Set.univ : Set V).ncard ≤ 2) : G.IsPrimeGraph := fun M _ ↦ by
  by_contra hntriv
  obtain ⟨hM_univ, u, hu, v, hv, huv⟩ := not_isTrivialModule_iff.mp hntriv
  have htwo : 2 ≤ M.ncard :=
    Set.ncard_pair huv ▸ Set.ncard_le_ncard (Set.pair_subset hu hv) M.toFinite
  exact hM_univ (Set.eq_of_subset_of_ncard_le (Set.subset_univ M) (hV.trans htwo) Set.univ.toFinite)

/-- Graph isomorphisms preserve and reflect modules under direct image. -/
theorem Iso.isModule_image_iff (e : G ≃g H) {M : Set V} :
    H.IsModule (e '' M) ↔ G.IsModule M := by
  refine ⟨fun hM x hx u v hu hv ↦ ?_, fun hM y hy u' v' hu' hv' ↦ ?_⟩
  · have hx' : e x ∉ e '' M := fun ⟨z, hz, hzx⟩ ↦ hx (e.injective hzx ▸ hz)
    simpa only [e.map_adj_iff] using hM hx' ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := hu'; obtain ⟨v, hv, rfl⟩ := hv'; obtain ⟨x, rfl⟩ := e.surjective y
    simpa only [e.map_adj_iff] using hM (fun hx ↦ hy ⟨x, hx, rfl⟩) hu hv

/-- Graph isomorphisms preserve and reflect modules under preimage. -/
theorem Iso.isModule_preimage_iff (e : G ≃g H) {N : Set W} :
    G.IsModule (e ⁻¹' N) ↔ H.IsModule N := by
  rw [← e.isModule_image_iff, e.surjective.image_preimage]

/-- Graph primality is invariant under graph isomorphism. -/
theorem Iso.isPrimeGraph_iff (e : G ≃g H) : G.IsPrimeGraph ↔ H.IsPrimeGraph := by
  refine ⟨fun hG N hN ↦ ?_, fun hH M hM ↦ ?_⟩
  · rcases hG (e.isModule_preimage_iff.mpr hN) with huniv | hsub
    · exact Or.inl (by rw [← e.surjective.image_preimage N, huniv, Set.image_univ,
        e.surjective.range_eq])
    · exact Or.inr (by rw [← e.surjective.image_preimage N]; exact hsub.image e)
  · rcases hH (e.isModule_image_iff.mpr hM) with huniv | hsub
    · refine Or.inl (Set.eq_univ_of_forall fun v ↦ ?_)
      rcases (huniv ▸ Set.mem_univ (e v) : e v ∈ e '' M) with ⟨u, hu, heq⟩
      exact e.injective heq ▸ hu
    · exact Or.inr (fun u hu v hv ↦ e.injective (hsub ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩))

/-- A vertex subset `M` is a module of the complement `Gᶜ` if and only if it is a module of `G`. -/
@[simp] theorem isModule_compl {M : Set V} : Gᶜ.IsModule M ↔ G.IsModule M := by
  suffices ∀ {G' : SimpleGraph V}, G'.IsModule M → G'ᶜ.IsModule M from
    ⟨fun h ↦ compl_compl G ▸ this h, this⟩
  intro G' hM x hx u v hu hv
  have hxu : x ≠ u := fun h : x = u ↦ hx (h ▸ hu)
  have hxv : x ≠ v := fun h : x = v ↦ hx (h ▸ hv)
  rw [compl_adj, compl_adj, and_iff_right hxu, and_iff_right hxv, not_iff_not]
  exact hM hx hu hv

/-- A graph's complement `Gᶜ` is prime if and only if `G` is prime. -/
@[simp] theorem isPrimeGraph_compl : Gᶜ.IsPrimeGraph ↔ G.IsPrimeGraph := by
  simp only [isPrimeGraph_iff, isModule_compl]

/-- Induced graph embeddings pull back modules of the target graph to modules of the source
graph. -/
theorem Embedding.isModule_preimage (f : G ↪g H) {M : Set W} (hM : H.IsModule M) :
    G.IsModule (f ⁻¹' M) :=
  fun _ hx _ _ hu hv ↦ by simpa only [f.map_adj_iff] using hM hx hu hv

/-- Restricting a module `M` of `G` to any vertex subset `S` yields a module of the induced
subgraph `G.induce S`. -/
theorem IsModule.induce {M : Set V} (hM : G.IsModule M) (S : Set V) :
    (G.induce S).IsModule (Subtype.val ⁻¹' M) :=
  (Embedding.induce S).isModule_preimage hM

/-- Nested module transitivity: for a module `M` of `G` and `N : Set M`, the image
`Subtype.val '' N` is a module of `G` if and only if `N` is a module of `G.induce M`. -/
theorem IsModule.isModule_image_iff_induce {M : Set V} (hM : G.IsModule M) (N : Set M) :
    G.IsModule (Subtype.val '' N) ↔ (G.induce M).IsModule N := by
  refine ⟨fun h ↦ by simpa only [Subtype.val_injective.preimage_image] using h.induce M,
    fun hN x hx u v hu hv ↦ ?_⟩
  obtain ⟨u', hu', rfl⟩ := hu; obtain ⟨v', hv', rfl⟩ := hv
  by_cases hxM : x ∈ M
  · exact hN (fun hmem : (⟨x, hxM⟩ : M) ∈ N ↦ hx ⟨⟨x, hxM⟩, hmem, rfl⟩) hu' hv'
  · exact hM hxM u'.property v'.property

/-- Subset formulation of nested module transitivity: if `M` is a module of `G` and `N ⊆ M`, then
`N` is a module of `G` if and only if `Subtype.val ⁻¹' N` is a module of `G.induce M`. -/
theorem IsModule.isModule_subset_iff {M N : Set V} (hM : G.IsModule M) (hNM : N ⊆ M) :
    G.IsModule N ↔ (G.induce M).IsModule (Subtype.val ⁻¹' N) := by
  rw [← hM.isModule_image_iff_induce, Subtype.image_preimage_coe,
    Set.inter_eq_self_of_subset_right hNM]

/-- The intersection `A ∩ B` of any two modules `A` and `B` of `G` is a module of `G`. -/
theorem IsModule.inter {A B : Set V} (hA : G.IsModule A) (hB : G.IsModule B) :
    G.IsModule (A ∩ B) :=
  fun _ hx _ _ hu hv ↦ (not_and_or.mp hx).elim (fun hxA ↦ hA hxA hu.1 hv.1)
    (fun hxB ↦ hB hxB hu.2 hv.2)

/-- The union `A ∪ B` of two intersecting modules `A` and `B` of `G` is a module of `G`. -/
theorem IsModule.union_of_nonempty_inter {A B : Set V} (hA : G.IsModule A) (hB : G.IsModule B)
    (hAB : (A ∩ B).Nonempty) : G.IsModule (A ∪ B) := by
  obtain ⟨w, hwA, hwB⟩ := hAB
  intro x hx u v hu hv
  rw [Set.mem_union, not_or] at hx
  have haux (z) (hz : z ∈ A ∪ B) : G.Adj x z ↔ G.Adj x w :=
    hz.elim (fun hzA ↦ hA hx.1 hzA hwA) (fun hzB ↦ hB hx.2 hzB hwB)
  exact (haux u hu).trans (haux v hv).symm

/-- If `A` and `B` are modules of `G` with `¬ B ⊆ A`, then `A \ B` is a module of `G`. -/
theorem IsModule.sdiff_of_not_subset {A B : Set V} (hA : G.IsModule A) (hB : G.IsModule B)
    (hBA : ¬ B ⊆ A) : G.IsModule (A \ B) := by
  obtain ⟨b₀, hb₀B, hb₀A⟩ := Set.not_subset.mp hBA
  intro x hx u v hu hv
  by_cases hxA : x ∈ A
  · have hxB : x ∈ B := by by_contra hxB; exact hx ⟨hxA, hxB⟩
    exact (hB.adj_iff_left hu.2 hxB hb₀B).trans <|
      (hA hb₀A hu.1 hxA).trans <| (hA hb₀A hxA hv.1).trans (hB.adj_iff_left hv.2 hb₀B hxB)
  · exact hA hxA hu.1 hv.1

/-- If `A` and `B` are strictly overlapping modules of `G` (`(A ∩ B).Nonempty`, `¬ A ⊆ B`, and
`¬ B ⊆ A`), then their symmetric difference `symmDiff A B` is a module of `G`. -/
theorem IsModule.symmDiff {A B : Set V} (hA : G.IsModule A) (hB : G.IsModule B)
    (hAB : (A ∩ B).Nonempty) (hAB' : ¬ A ⊆ B) (hBA' : ¬ B ⊆ A) :
    G.IsModule (_root_.symmDiff A B) := by
  obtain ⟨a₀, ha₀A, ha₀B⟩ := Set.not_subset.mp hAB'
  obtain ⟨b₀, hb₀B, hb₀A⟩ := Set.not_subset.mp hBA'
  intro x hx u v hu hv
  by_cases hxU : x ∈ A ∪ B
  · have hxI : x ∈ A ∩ B := by
      rcases hxU with hxA | hxB
      · exact ⟨hxA, by by_contra hxB; exact hx (Or.inl ⟨hxA, hxB⟩)⟩
      · exact ⟨by by_contra hxA; exact hx (Or.inr ⟨hxB, hxA⟩), hxB⟩
    have haux : ∀ z ∈ _root_.symmDiff A B, (G.Adj x z ↔ G.Adj a₀ b₀) := by
      rintro z (⟨hzA, hzB⟩ | ⟨hzB, hzA⟩)
      · exact (hB.adj_iff_left hzB hxI.2 hb₀B).trans
          ((hA.adj_iff hb₀A hzA ha₀A).trans (G.adj_comm b₀ a₀))
      · exact (hA.adj_iff_left hzA hxI.1 ha₀A).trans (hB.adj_iff ha₀B hzB hb₀B)
    exact (haux u hu).trans (haux v hv).symm
  · exact (hA.union_of_nonempty_inter hB hAB) hxU
      (Set.symmDiff_subset_union hu) (Set.symmDiff_subset_union hv)

/-- De Morgan duality for simple graphs: `(G ⊕g H)ᶜ = Gᶜ.join Hᶜ`. -/
@[simp] theorem compl_sum_eq_join_compl (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H)ᶜ = Gᶜ.join Hᶜ := by ext (u | w) (u' | w') <;> simp [compl_adj]

/-- De Morgan duality for simple graphs: `(G.join H)ᶜ = Gᶜ ⊕g Hᶜ`. -/
@[simp] theorem compl_join_eq_sum_compl (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H)ᶜ = Gᶜ ⊕g Hᶜ := by
  rw [← compl_inj_iff, compl_compl, compl_sum_eq_join_compl, compl_compl, compl_compl]

/-- Lifting a module of `G` into the left summand of `G ⊕g H`. -/
theorem IsModule.sum_inl {M : Set V} (hM : G.IsModule M) : (G ⊕g H).IsModule (Sum.inl '' M)
  | .inl x, hx, _, _, ⟨_, hu, rfl⟩, ⟨_, hv, rfl⟩ =>
    by simpa only [sum_adj_inl] using hM (fun h ↦ hx ⟨x, h, rfl⟩) hu hv
  | .inr _, _, _, _, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩ => by simp

/-- Lifting a module of `H` into the right summand of `G ⊕g H`. -/
theorem IsModule.sum_inr {M : Set W} (hM : H.IsModule M) : (G ⊕g H).IsModule (Sum.inr '' M)
  | .inl _, _, _, _, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩ => by simp
  | .inr x, hx, _, _, ⟨_, hw₁, rfl⟩, ⟨_, hw₂, rfl⟩ =>
    by simpa only [sum_adj_inr] using hM (fun h ↦ hx ⟨x, h, rfl⟩) hw₁ hw₂

@[simp] theorem isModule_sum_inl_iff {M : Set V} :
    (G ⊕g H).IsModule (Sum.inl '' M) ↔ G.IsModule M :=
  ⟨fun h x hx u v hu hv ↦ by
    have hx' : (Sum.inl x : V ⊕ W) ∉ Sum.inl '' M :=
      fun ⟨z, hz, hzx⟩ ↦ hx (Sum.inl_injective hzx ▸ hz)
    simpa only [sum_adj_inl] using h hx' ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩, IsModule.sum_inl⟩

@[simp] theorem isModule_sum_inr_iff {M : Set W} :
    (G ⊕g H).IsModule (Sum.inr '' M) ↔ H.IsModule M :=
  ⟨fun h x hx u v hu hv ↦ by
    have hx' : (Sum.inr x : V ⊕ W) ∉ Sum.inr '' M :=
      fun ⟨z, hz, hzx⟩ ↦ hx (Sum.inr_injective hzx ▸ hz)
    simpa only [sum_adj_inr] using h hx' ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩, IsModule.sum_inr⟩

/-- The left summand `Set.range Sum.inl` is always a module of `G ⊕g H`. -/
@[simp] theorem isModule_sum_range_inl (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).IsModule (Set.range Sum.inl) := Set.image_univ ▸ (isModule_univ G).sum_inl

/-- The right summand `Set.range Sum.inr` is always a module of `G ⊕g H`. -/
@[simp] theorem isModule_sum_range_inr (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).IsModule (Set.range Sum.inr) := Set.image_univ ▸ (isModule_univ H).sum_inr

/-- Lifting a module of `G` into the left summand of `G.join H`. -/
theorem IsModule.join_inl {M : Set V} (hM : G.IsModule M) : (G.join H).IsModule (Sum.inl '' M) :=
  isModule_compl.mp (compl_join_eq_sum_compl G H ▸ (isModule_compl.mpr hM).sum_inl)

/-- Lifting a module of `H` into the right summand of `G.join H`. -/
theorem IsModule.join_inr {M : Set W} (hM : H.IsModule M) : (G.join H).IsModule (Sum.inr '' M) :=
  isModule_compl.mp (compl_join_eq_sum_compl G H ▸ (isModule_compl.mpr hM).sum_inr)

@[simp] theorem isModule_join_inl_iff {M : Set V} :
    (G.join H).IsModule (Sum.inl '' M) ↔ G.IsModule M := by
  rw [← isModule_compl, compl_join_eq_sum_compl, isModule_sum_inl_iff, isModule_compl]

@[simp] theorem isModule_join_inr_iff {M : Set W} :
    (G.join H).IsModule (Sum.inr '' M) ↔ H.IsModule M := by
  rw [← isModule_compl, compl_join_eq_sum_compl, isModule_sum_inr_iff, isModule_compl]

/-- The left summand `Set.range Sum.inl` is always a module of `G.join H`. -/
@[simp] theorem isModule_join_range_inl (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).IsModule (Set.range Sum.inl) := Set.image_univ ▸ (isModule_univ G).join_inl

/-- The right summand `Set.range Sum.inr` is always a module of `G.join H`. -/
@[simp] theorem isModule_join_range_inr (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).IsModule (Set.range Sum.inr) := Set.image_univ ▸ (isModule_univ H).join_inr

/-- A disjoint sum `G ⊕g H` with `[Nontrivial V]` and `[Nonempty W]` is never prime. -/
theorem not_isPrimeGraph_sum_left [Nontrivial V] [Nonempty W] (G : SimpleGraph V)
    (H : SimpleGraph W) : ¬ (G ⊕g H).IsPrimeGraph := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V; obtain ⟨w⟩ := ‹Nonempty W›
  refine not_isPrimeGraph_iff.mpr ⟨Set.range Sum.inl, isModule_sum_range_inl G H, fun huniv ↦ ?_,
    ⟨.inl u, ⟨u, rfl⟩, .inl v, ⟨v, rfl⟩, Sum.inl_injective.ne huv⟩⟩
  simpa using (huniv ▸ Set.mem_univ (Sum.inr w) : (Sum.inr w : V ⊕ W) ∈ Set.range Sum.inl)

/-- A disjoint sum `G ⊕g H` with `[Nonempty V]` and `[Nontrivial W]` is never prime. -/
theorem not_isPrimeGraph_sum_right [Nonempty V] [Nontrivial W] (G : SimpleGraph V)
    (H : SimpleGraph W) : ¬ (G ⊕g H).IsPrimeGraph :=
  Iso.sumComm.isPrimeGraph_iff.not.mpr (not_isPrimeGraph_sum_left H G)

/-- A complete join `G.join H` with `[Nontrivial V]` and `[Nonempty W]` is never prime. -/
theorem not_isPrimeGraph_join_left [Nontrivial V] [Nonempty W] (G : SimpleGraph V)
    (H : SimpleGraph W) : ¬ (G.join H).IsPrimeGraph :=
  isPrimeGraph_compl.not.mp (compl_join_eq_sum_compl G H ▸ not_isPrimeGraph_sum_left Gᶜ Hᶜ)

/-- A complete join `G.join H` with `[Nonempty V]` and `[Nontrivial W]` is never prime. -/
theorem not_isPrimeGraph_join_right [Nonempty V] [Nontrivial W] (G : SimpleGraph V)
    (H : SimpleGraph W) : ¬ (G.join H).IsPrimeGraph :=
  isPrimeGraph_compl.not.mp (compl_join_eq_sum_compl G H ▸ not_isPrimeGraph_sum_right Gᶜ Hᶜ)

end ModuleAlgebra

/-! ### Modular partitions, modular quotients, and Gallai substitutions -/

section ModularPartitionDefs

variable {I V : Type*} {W : I → Type*}

/-- An indexed family `P : I → Set V` is a *modular partition* of `G : SimpleGraph V` if every part
`P i` is nonempty, distinct indices have disjoint parts, `⋃ i, P i = Set.univ`, and every part
`P i` is a module of `G`. -/
def IsModularPartition (G : SimpleGraph V) (P : I → Set V) : Prop :=
  (∀ i, (P i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
    (⋃ i, P i) = Set.univ ∧ ∀ i, G.IsModule (P i)

/-- Definitional unfolding of `SimpleGraph.IsModularPartition`. -/
theorem isModularPartition_def (G : SimpleGraph V) (P : I → Set V) :
    G.IsModularPartition P = ((∀ i, (P i).Nonempty) ∧
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ (⋃ i, P i) = Set.univ ∧
      ∀ i, G.IsModule (P i)) := rfl

/-- Equivalence unfolding `SimpleGraph.IsModularPartition`. -/
@[grind =] theorem isModularPartition_iff {G : SimpleGraph V} {P : I → Set V} :
    G.IsModularPartition P ↔ (∀ i, (P i).Nonempty) ∧
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ (⋃ i, P i) = Set.univ ∧
      ∀ i, G.IsModule (P i) := Iff.rfl

/-- Every part `P i` of a modular partition is nonempty. -/
theorem IsModularPartition.nonempty {G : SimpleGraph V} {P : I → Set V}
    (hP : G.IsModularPartition P) (i : I) : (P i).Nonempty := hP.1 i

/-- The parts of a modular partition are pairwise disjoint. -/
theorem IsModularPartition.pairwise_disjoint {G : SimpleGraph V} {P : I → Set V}
    (hP : G.IsModularPartition P) : Pairwise (fun i j ↦ Disjoint (P i) (P j)) := hP.2.1

/-- Distinct parts `P i` and `P j` (`i ≠ j`) of a modular partition are disjoint. -/
theorem IsModularPartition.disjoint {G : SimpleGraph V} {P : I → Set V}
    (hP : G.IsModularPartition P) {i j : I} (hij : i ≠ j) : Disjoint (P i) (P j) := hP.2.1 hij

/-- The parts of a modular partition cover the entire vertex set `V`. -/
theorem IsModularPartition.iUnion_eq_univ {G : SimpleGraph V} {P : I → Set V}
    (hP : G.IsModularPartition P) : (⋃ i, P i) = Set.univ := hP.2.2.1

/-- Every part `P i` of a modular partition of `G` is a module of `G`. -/
theorem IsModularPartition.isModule {G : SimpleGraph V} {P : I → Set V}
    (hP : G.IsModularPartition P) (i : I) : G.IsModule (P i) := hP.2.2.2 i

/-- If a vertex `v` belongs to both `P i` and `P j` in a modular partition, then `i = j`. -/
theorem IsModularPartition.eq_of_mem {G : SimpleGraph V} {P : I → Set V}
    (hP : G.IsModularPartition P) {i j : I} {v : V} (hi : v ∈ P i) (hj : v ∈ P j) : i = j := by
  by_contra hij; exact Set.disjoint_left.mp (hP.disjoint hij) hi hj

/-- Every vertex `v : V` belongs to a unique part `P i` of a modular partition. -/
theorem IsModularPartition.exists_unique_mem {G : SimpleGraph V} {P : I → Set V}
    (hP : G.IsModularPartition P) (v : V) : ∃! i : I, v ∈ P i := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ v)
  exact ⟨i, hi, fun j hj ↦ hP.eq_of_mem hj hi⟩

/-- Vertices `u ∈ P i` and `v ∈ P j` in distinct parts (`i ≠ j`) of a modular partition are
distinct. -/
theorem IsModularPartition.ne_of_mem_of_ne {G : SimpleGraph V} {P : I → Set V}
    (hP : G.IsModularPartition P) {i j : I} {u v : V} (hij : i ≠ j) (hu : u ∈ P i)
    (hv : v ∈ P j) : u ≠ v := fun huv ↦ hij (hP.eq_of_mem hu (huv ▸ hv))

/-- A vertex partition `P` is a modular partition of `Gᶜ` iff it is a modular partition of `G`. -/
@[simp] theorem isModularPartition_compl {G : SimpleGraph V} {P : I → Set V} :
    Gᶜ.IsModularPartition P ↔ G.IsModularPartition P := by
  simp only [isModularPartition_iff, isModule_compl]

/-- The *modular quotient graph* `G.modularQuotient P` on `I` joins distinct indices `i ≠ j` when
at least one edge of `G` crosses between `P i` and `P j`. -/
def modularQuotient (G : SimpleGraph V) (P : I → Set V) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ u ∈ P i, ∃ v ∈ P j, G.Adj u v
  symm.symm _ _ := fun ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of adjacency in `SimpleGraph.modularQuotient`. -/
theorem modularQuotient_def (G : SimpleGraph V) (P : I → Set V) :
    (G.modularQuotient P).Adj = fun i j ↦ i ≠ j ∧ ∃ u ∈ P i, ∃ v ∈ P j, G.Adj u v := rfl

@[simp, grind =] theorem modularQuotient_adj {G : SimpleGraph V} {P : I → Set V} {i j : I} :
    (G.modularQuotient P).Adj i j ↔ i ≠ j ∧ ∃ u ∈ P i, ∃ v ∈ P j, G.Adj u v := Iff.rfl

/-- *Graph substitution* (or *lexicographic composition*) `Q.subst H` of `(H i)` into `Q` on
`Σ i : I, W i`. -/
def subst (Q : SimpleGraph I) (H : ∀ i : I, SimpleGraph (W i)) : SimpleGraph (Σ i : I, W i) where
  Adj x y := (∃ h : x.1 = y.1, (H x.1).Adj x.2 (h ▸ y.2)) ∨ (x.1 ≠ y.1 ∧ Q.Adj x.1 y.1)
  symm.symm
    | ⟨i, _⟩, ⟨_, _⟩, Or.inl ⟨hij, huv⟩ => by cases hij; exact Or.inl ⟨rfl, (H i).adj_symm huv⟩
    | ⟨_, _⟩, ⟨_, _⟩, Or.inr ⟨hne, hQ⟩ => Or.inr ⟨hne.symm, Q.adj_symm hQ⟩
  loopless.irrefl | ⟨i, u⟩, Or.inl ⟨rfl, huu⟩ => (H i).loopless.irrefl u huu
                  | ⟨_, _⟩, Or.inr ⟨hne, _⟩ => hne rfl

/-- Definitional unfolding of adjacency in `SimpleGraph.subst`. -/
theorem subst_def (Q : SimpleGraph I) (H : ∀ i : I, SimpleGraph (W i)) :
    (Q.subst H).Adj = fun x y ↦
      (∃ h : x.1 = y.1, (H x.1).Adj x.2 (h ▸ y.2)) ∨ (x.1 ≠ y.1 ∧ Q.Adj x.1 y.1) := rfl

/-- Adjacency characterization in the graph substitution `Q.subst H`. -/
theorem subst_adj {Q : SimpleGraph I} {H : ∀ i : I, SimpleGraph (W i)} {x y : Σ i : I, W i} :
    (Q.subst H).Adj x y ↔
      (∃ h : x.1 = y.1, (H x.1).Adj x.2 (h ▸ y.2)) ∨ (x.1 ≠ y.1 ∧ Q.Adj x.1 y.1) := Iff.rfl

@[simp] theorem subst_adj_mk_same {Q : SimpleGraph I} {H : ∀ i : I, SimpleGraph (W i)} {i : I}
    {u v : W i} : (Q.subst H).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (H i).Adj u v := by simp [subst_adj]

@[simp] theorem subst_adj_mk_of_ne {Q : SimpleGraph I} {H : ∀ i : I, SimpleGraph (W i)} {i j : I}
    (hij : i ≠ j) {u : W i} {v : W j} : (Q.subst H).Adj ⟨i, u⟩ ⟨j, v⟩ ↔ Q.Adj i j := by
  simp [subst_adj, hij]

/-- Canonical induced embedding of the `i`-th fiber graph `H i` into `Q.subst H`. -/
def Embedding.substFiber (Q : SimpleGraph I) (H : ∀ i : I, SimpleGraph (W i)) (i : I) :
    H i ↪g Q.subst H :=
  ⟨⟨Sigma.mk i, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩, subst_adj_mk_same⟩

@[simp] theorem Embedding.substFiber_apply (Q : SimpleGraph I) (H : ∀ i : I, SimpleGraph (W i))
    (i : I) (u : W i) : Embedding.substFiber Q H i u = ⟨i, u⟩ := rfl

/-- Decidability of adjacency in `Q.subst H` from decidable index equality and fiber/base
decidability. -/
instance instDecidableRelSubstAdj [DecidableEq I] (Q : SimpleGraph I)
    (H : ∀ i : I, SimpleGraph (W i)) [DecidableRel Q.Adj] [∀ i, DecidableRel (H i).Adj] :
    DecidableRel (Q.subst H).Adj
  | ⟨i, u⟩, ⟨j, v⟩ => by
    by_cases hij : i = j
    · cases hij; exact decidable_of_iff' ((H i).Adj u v) subst_adj_mk_same
    · exact decidable_of_iff' (Q.Adj i j) (subst_adj_mk_of_ne hij)

end ModularPartitionDefs

/-! ### Uniformity of modular quotients, transversal embeddings, and Gallai reconstruction -/

section SubstitutionTheorem

variable {I V : Type*} {W : I → Type*} {G : SimpleGraph V} {P : I → Set V}

/-- Complete-or-empty inter-part adjacency: for distinct parts `i ≠ j` of a modular partition `P`,
`i` and `j` are adjacent in `G.modularQuotient P` if and only if *every* `u ∈ P i` is adjacent to
*every* `v ∈ P j` in `G`. -/
theorem IsModularPartition.modularQuotient_adj_iff_forall (hP : G.IsModularPartition P)
    {i j : I} (hij : i ≠ j) :
    (G.modularQuotient P).Adj i j ↔ ∀ u ∈ P i, ∀ v ∈ P j, G.Adj u v := by
  refine ⟨fun ⟨_, u₀, hu₀, v₀, hv₀, hadj⟩ u hu v hv ↦ ?_, fun hall ↦ ?_⟩
  · have hv₀i : v₀ ∉ P i := Set.disjoint_right.mp (hP.disjoint hij) hv₀
    have huj : u ∉ P j := Set.disjoint_left.mp (hP.disjoint hij) hu
    exact ((hP.isModule j).adj_iff huj hv₀ hv).mp
      (((hP.isModule i).adj_iff_left hv₀i hu₀ hu).mp hadj)
  · obtain ⟨u, hu⟩ := hP.nonempty i
    obtain ⟨v, hv⟩ := hP.nonempty j
    exact ⟨hij, u, hu, v, hv, hall u hu v hv⟩

/-- Complementation commutes with modular quotients: `(G.modularQuotient P)ᶜ = Gᶜ.modularQuotient P`
for every modular partition `P` of `G`. -/
theorem IsModularPartition.compl_modularQuotient (hP : G.IsModularPartition P) :
    (G.modularQuotient P)ᶜ = Gᶜ.modularQuotient P := by
  ext i j; rcases eq_or_ne i j with rfl | hij; · simp
  rw [compl_adj, hP.modularQuotient_adj_iff_forall hij, modularQuotient_adj]
  simp only [hij, ne_eq, not_false_eq_true, true_and]; push Not
  exact ⟨fun ⟨u, hu, v, hv, hnadj⟩ ↦ ⟨u, hu, v, hv, hP.ne_of_mem_of_ne hij hu hv, hnadj⟩,
    fun ⟨u, hu, v, hv, _, hnadj⟩ ↦ ⟨u, hu, v, hv, hnadj⟩⟩

/-- Any choice of transversal representatives `r : I → V` with `r i ∈ P i` defines an induced
graph embedding `G.modularQuotient P ↪g G`. -/
def IsModularPartition.quotientEmbedding (hP : G.IsModularPartition P) (r : I → V)
    (hr : ∀ i, r i ∈ P i) : G.modularQuotient P ↪g G where
  toFun := r
  inj' i j hij := hP.eq_of_mem (hr i) (hij ▸ hr j)
  map_rel_iff' {i j} := by
    rcases eq_or_ne i j with rfl | hij; · simp
    exact ⟨fun hadj ↦ ⟨hij, r i, hr i, r j, hr j, hadj⟩,
      fun hq ↦ (hP.modularQuotient_adj_iff_forall hij).mp hq (r i) (hr i) (r j) (hr j)⟩

@[simp] theorem IsModularPartition.quotientEmbedding_apply (hP : G.IsModularPartition P)
    (r : I → V) (hr : ∀ i, r i ∈ P i) (i : I) : hP.quotientEmbedding r hr i = r i := rfl

/-- Any transversal `r : I → V` (`∀ i, r i ∈ P i`) identifies `G.modularQuotient P` isomorphically
with the induced subgraph `G.induce (Set.range r)`. -/
noncomputable def IsModularPartition.quotientIsoInduce (hP : G.IsModularPartition P) (r : I → V)
    (hr : ∀ i, r i ∈ P i) : G.modularQuotient P ≃g G.induce (Set.range r) :=
  let hinj : Injective r := fun i j hij ↦ hP.eq_of_mem (hr i) (hij ▸ hr j)
  { toEquiv := Equiv.ofInjective r hinj
    map_rel_iff' := fun {i j} ↦ by
      simp only [comap_adj, Embedding.coe_subtype, Equiv.ofInjective_apply]
      exact (hP.quotientEmbedding r hr).map_rel_iff }

@[simp] theorem IsModularPartition.coe_quotientIsoInduce_apply (hP : G.IsModularPartition P)
    (r : I → V) (hr : ∀ i, r i ∈ P i) (i : I) : (hP.quotientIsoInduce r hr i : V) = r i :=
  congrArg Subtype.val
    (Equiv.ofInjective_apply r (fun a b hab ↦ hP.eq_of_mem (hr a) (hab ▸ hr b)) i)

/-- Every modular quotient `G.modularQuotient P` embeds as an induced subgraph into `G`. -/
theorem IsModularPartition.nonempty_quotient_embedding (hP : G.IsModularPartition P) :
    Nonempty (G.modularQuotient P ↪g G) :=
  ⟨hP.quotientEmbedding (fun i ↦ (hP.nonempty i).some) (fun i ↦ (hP.nonempty i).some_mem)⟩

/-- Every fiber `Set.range (Sigma.mk i)` is a module of the graph substitution `Q.subst H`. -/
theorem isModule_subst_fiber (Q : SimpleGraph I) (H : ∀ i : I, SimpleGraph (W i)) (i : I) :
    (Q.subst H).IsModule (Set.range (Sigma.mk i)) := by
  rintro ⟨j, w⟩ hx _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
  have hji : j ≠ i := fun h ↦ hx ⟨h ▸ w, by subst h; rfl⟩
  rw [subst_adj_mk_of_ne hji, subst_adj_mk_of_ne hji]

/-- Gallai's substitution reconstruction isomorphism: for any modular partition `P` of `G`,
substituting `G.induce (P i)` into `G.modularQuotient P` reconstructs `G` via `⟨i, u⟩ ↦ u.1`. -/
noncomputable def IsModularPartition.substIso (hP : G.IsModularPartition P) :
    (G.modularQuotient P).subst (fun i ↦ G.induce (P i)) ≃g G where
  toFun x := x.2.val
  invFun v := ⟨(hP.exists_unique_mem v).exists.choose,
    ⟨v, (hP.exists_unique_mem v).exists.choose_spec⟩⟩
  left_inv := fun ⟨_, ⟨u, hu⟩⟩ ↦
    Sigma.subtype_ext (hP.eq_of_mem (hP.exists_unique_mem u).exists.choose_spec hu) rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i, ⟨u, hu⟩⟩; rcases y with ⟨j, ⟨v, hv⟩⟩
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [subst_adj_mk_of_ne hij]
      exact ⟨fun hadj ↦ ⟨hij, u, hu, v, hv, hadj⟩,
        fun hq ↦ (hP.modularQuotient_adj_iff_forall hij).mp hq u hu v hv⟩

@[simp] theorem IsModularPartition.substIso_apply (hP : G.IsModularPartition P)
    (x : Σ i : I, P i) : hP.substIso x = x.2.val := rfl

@[simp] theorem IsModularPartition.substIso_symm_snd_coe (hP : G.IsModularPartition P) (v : V) :
    ((hP.substIso.symm v).2 : V) = v := rfl

/-- The inverse of `IsModularPartition.substIso` sends `v` into the part indexed by its first
coordinate. -/
theorem IsModularPartition.substIso_symm_mem (hP : G.IsModularPartition P) (v : V) :
    v ∈ P (hP.substIso.symm v).1 := (hP.substIso.symm v).2.property

end SubstitutionTheorem

/-! ### Connected components, co-components, `pathGraph 4`, and prime cycle witnesses -/

section ComponentsAndWitnesses

variable {V : Type*}

/-- Every connected component `c.supp` of `G` is a module of `G`. -/
theorem ConnectedComponent.isModule_supp {G : SimpleGraph V} (c : G.ConnectedComponent) :
    G.IsModule c.supp := by
  intro x hx u v hu hv
  have hxu : ¬ G.Adj x u := fun hadj ↦ hx (c.mem_supp_of_adj_mem_supp hu hadj.symm)
  have hxv : ¬ G.Adj x v := fun hadj ↦ hx (c.mem_supp_of_adj_mem_supp hv hadj.symm)
  simp [hxu, hxv]

/-- The connected components of `G` form a modular partition of `G`. -/
theorem isModularPartition_connectedComponent (G : SimpleGraph V) :
    G.IsModularPartition (fun c : G.ConnectedComponent ↦ c.supp) := by
  refine ⟨ConnectedComponent.nonempty_supp, fun c d hcd ↦ Set.disjoint_left.mpr fun v hvc hvd ↦
    hcd (ConnectedComponent.eq_of_common_vertex hvc hvd), ?_, ConnectedComponent.isModule_supp⟩
  ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨G.connectedComponentMk v, rfl⟩

/-- The modular quotient of `G` by its connected components is the edgeless graph `⊥`. -/
@[simp] theorem modularQuotient_connectedComponent_eq_bot (G : SimpleGraph V) :
    G.modularQuotient (fun c : G.ConnectedComponent ↦ c.supp) = ⊥ := by
  ext c d; simp only [modularQuotient_adj, bot_adj, iff_false, not_and]
  exact fun hcd ⟨_, hu, _, hv, hadj⟩ ↦
    hcd (ConnectedComponent.eq_of_common_vertex (c.mem_supp_of_adj_mem_supp hu hadj) hv)

/-- The connected components of the complement `Gᶜ` (co-components) form a modular partition of
`G`. -/
theorem isModularPartition_compl_connectedComponent (G : SimpleGraph V) :
    G.IsModularPartition (fun c : Gᶜ.ConnectedComponent ↦ c.supp) :=
  isModularPartition_compl.mp (isModularPartition_connectedComponent Gᶜ)

/-- The modular quotient of `G` by the connected components of `Gᶜ` is the complete graph `⊤`. -/
@[simp] theorem modularQuotient_compl_connectedComponent_eq_top (G : SimpleGraph V) :
    G.modularQuotient (fun c : Gᶜ.ConnectedComponent ↦ c.supp) = ⊤ := by
  have hP := isModularPartition_compl_connectedComponent G
  rw [← compl_inj_iff, hP.compl_modularQuotient, modularQuotient_connectedComponent_eq_bot,
    compl_top]

/-- Explicit self-complementarity isomorphism `pathGraph 4 ≃g (pathGraph 4)ᶜ` acting on `Fin 4`
via `0 ↦ 1`, `1 ↦ 3`, `2 ↦ 0`, `3 ↦ 2`. -/
def pathGraphFourComplIso : pathGraph 4 ≃g (pathGraph 4)ᶜ where
  toFun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2
  invFun | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- Explicit evaluation formula for `SimpleGraph.pathGraphFourComplIso`. -/
theorem pathGraphFourComplIso_apply (i : Fin 4) :
    pathGraphFourComplIso i = match i with | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2 := rfl

/-- Explicit evaluation formula for `SimpleGraph.pathGraphFourComplIso.symm`. -/
theorem pathGraphFourComplIso_symm_apply (i : Fin 4) :
    pathGraphFourComplIso.symm i = match i with | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1 := rfl

@[simp] theorem pathGraphFourComplIso_apply_zero : pathGraphFourComplIso 0 = 1 := rfl

@[simp] theorem pathGraphFourComplIso_apply_one : pathGraphFourComplIso 1 = 3 := rfl

@[simp] theorem pathGraphFourComplIso_apply_two : pathGraphFourComplIso 2 = 0 := rfl

@[simp] theorem pathGraphFourComplIso_apply_three : pathGraphFourComplIso 3 = 2 := rfl

@[simp] theorem pathGraphFourComplIso_symm_apply_zero : pathGraphFourComplIso.symm 0 = 2 := rfl

@[simp] theorem pathGraphFourComplIso_symm_apply_one : pathGraphFourComplIso.symm 1 = 0 := rfl

@[simp] theorem pathGraphFourComplIso_symm_apply_two : pathGraphFourComplIso.symm 2 = 3 := rfl

@[simp] theorem pathGraphFourComplIso_symm_apply_three : pathGraphFourComplIso.symm 3 = 1 := rfl

/-- The `4`-vertex path graph `pathGraph 4` is prime. -/
theorem isPrimeGraph_pathGraph_four : (pathGraph 4).IsPrimeGraph := by
  intro M hM
  classical
  have hfin : ∀ S : Finset (Fin 4),
      (∀ x : Fin 4, x ∉ S → ∀ u ∈ S, ∀ v ∈ S, ((pathGraph 4).Adj x u ↔ (pathGraph 4).Adj x v)) →
      S = Finset.univ ∨ ∀ u ∈ S, ∀ v ∈ S, u = v := by decide
  have hS : ∀ x : Fin 4, x ∉ M.toFinset → ∀ u ∈ M.toFinset, ∀ v ∈ M.toFinset,
      ((pathGraph 4).Adj x u ↔ (pathGraph 4).Adj x v) :=
    fun x hx u hu v hv ↦ hM (Set.mem_toFinset.not.mp hx)
      (Set.mem_toFinset.mp hu) (Set.mem_toFinset.mp hv)
  rcases hfin M.toFinset hS with huniv | hsub
  · exact Or.inl (Set.eq_univ_of_forall fun i ↦ Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ i))
  · exact Or.inr fun u hu v hv ↦ hsub u (Set.mem_toFinset.mpr hu) v (Set.mem_toFinset.mpr hv)

private lemma fin_add_five_small_ne_zero (k : ℕ) :
    (1 : Fin (k + 5)) ≠ 0 ∧ (1 + 1 : Fin (k + 5)) ≠ 0 ∧
      (1 + 1 + 1 : Fin (k + 5)) ≠ 0 ∧ (1 + 1 + 1 + 1 : Fin (k + 5)) ≠ 0 := by
  have h1 : (1 : Fin (k + 5)).val = 1 := rfl
  have h2 : (1 + 1 : Fin (k + 5)).val = 2 := by
    rw [Fin.val_add_eq_ite, h1, ite_eq_right_iff.mpr (by omega)]
  have h3 : (1 + 1 + 1 : Fin (k + 5)).val = 3 := by
    rw [Fin.val_add_eq_ite, h2, h1, ite_eq_right_iff.mpr (by omega)]
  have h4 : (1 + 1 + 1 + 1 : Fin (k + 5)).val = 4 := by
    rw [Fin.val_add_eq_ite, h3, h1, ite_eq_right_iff.mpr (by omega)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    { have h0 := congrArg Fin.val h; simp only [Fin.val_zero] at h0; omega }

/-- Every cycle graph `cycleGraph n` of length `5 ≤ n` is prime. -/
theorem isPrimeGraph_cycleGraph_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    (cycleGraph n).IsPrimeGraph := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  obtain ⟨hne1, hne2, hne3, hne4⟩ := fin_add_five_small_ne_zero k
  intro M hM
  by_contra hntriv
  obtain ⟨hM_univ, u₀, hu₀, v₀, hv₀, huv₀⟩ := not_isTrivialModule_iff.mp hntriv
  have hex_out : ∃ x₀ : Fin (k + 5), x₀ ∉ M := by
    by_contra hall; push Not at hall; exact hM_univ (Set.eq_univ_of_forall hall)
  obtain ⟨x₀, hx₀⟩ := hex_out
  obtain ⟨p⟩ := preconnected_cycleGraph u₀ x₀
  obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart M hu₀ hx₀
  set x : Fin (k + 5) := d.snd
  have hx : x ∉ M := hdsnd
  have hsub : M ⊆ {x - 1, x + 1} := by
    intro w hw
    have hmem : w ∈ (cycleGraph ((k + 3) + 2)).neighborSet x := (hM hx hdfst hw).mp d.adj.symm
    rwa [cycleGraph_neighborSet] at hmem
  have hpair : x - 1 ∈ M ∧ x + 1 ∈ M := by
    rcases hsub hu₀ with rfl | rfl <;> rcases hsub hv₀ with h1 | h2
    · exact (huv₀ h1.symm).elim
    · exact ⟨hu₀, h2 ▸ hv₀⟩
    · exact ⟨h1 ▸ hv₀, hu₀⟩
    · exact (huv₀ h2.symm).elim
  let y : Fin (k + 5) := x + 1 + 1
  have hyM : y ∉ M := by
    intro hy
    rcases hsub hy with hy1 | hy2
    · exact hne3 ((show x + 1 + 1 - (x - 1) = (1 + 1 + 1 : Fin (k + 5)) by abel) ▸
        sub_eq_zero.mpr hy1)
    · exact hne1 ((show x + 1 + 1 - (x + 1) = (1 : Fin (k + 5)) by abel) ▸ sub_eq_zero.mpr hy2)
  have hadj_plus : (cycleGraph (k + 5)).Adj y (x + 1) :=
    (cycleGraph_adj (n := k + 3)).mpr (Or.inl (by dsimp [y]; abel))
  rcases (cycleGraph_adj (n := k + 3)).mp ((hM hyM hpair.2 hpair.1).mp hadj_plus) with
    hdiff1 | hdiff2
  · exact hne2 ((show y - (x - 1) - 1 = (1 + 1 : Fin (k + 5)) by dsimp [y]; abel) ▸
      sub_eq_zero.mpr hdiff1)
  · have h0 : y - (x - 1) + 1 = 0 := by
      rw [show y - (x - 1) + 1 = -((x - 1) - y - 1) by abel, sub_eq_zero.mpr hdiff2, neg_zero]
    exact hne4 ((show y - (x - 1) + 1 = (1 + 1 + 1 + 1 : Fin (k + 5)) by dsimp [y]; abel) ▸ h0)

/-- The opposite-vertex pair `{0, 2}` is a module of `cycleGraph 4`. -/
theorem isModule_cycleGraph_four_pair : (cycleGraph 4).IsModule ({0, 2} : Set (Fin 4)) := by
  intro x hx u v hu hv
  revert hx hu hv
  fin_cases x <;> fin_cases u <;> fin_cases v <;> decide

/-- Sharpness witness for `isPrimeGraph_cycleGraph_of_five_le`: `cycleGraph 4` is not prime,
witnessed by the proper nontrivial module `{0, 2}`. -/
theorem not_isPrimeGraph_cycleGraph_four : ¬ (cycleGraph 4).IsPrimeGraph :=
  not_isPrimeGraph_iff.mpr ⟨{0, 2}, isModule_cycleGraph_four_pair,
    fun h ↦ by have h1 : (1 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) := h ▸ Set.mem_univ 1; simp at h1,
    ⟨0, by simp, 2, by simp, by decide⟩⟩

/-- Non-tautology witness for `SimpleGraph.IsModule`: `{0, 2}` is not a module of `pathGraph 4`. -/
theorem not_isModule_pathGraph_four_pair : ¬ (pathGraph 4).IsModule ({0, 2} : Set (Fin 4)) :=
  fun hM ↦ absurd ((hM (x := 3) (by simp) (u := 2) (by simp) (v := 0) (by simp)).mp (by decide))
    (by decide)

end ComponentsAndWitnesses

end SimpleGraph
