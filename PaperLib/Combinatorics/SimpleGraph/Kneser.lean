module

public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SetFamily.ErdosKoRado
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Kneser Graphs, Johnson Graphs, Independence Calculus, and Unlabeled Copy Counts

Reusable Layer-3 graph theory on canonical Mathlib `SimpleGraph` carriers:
1. **Independence and clique calculus**: isomorphism invariance, monotonicity, edge/empty/complete
   boundary values, binary disjoint sums (`G ⊕g H`), indexed disjoint unions (`disjointUnion`),
   complete joins (`completeJoin`), and complete bipartite graphs (`completeBipartiteGraph`).
2. **Kneser and Johnson graphs**: `kneserGraph V r` (`[DecidableEq V]`-free) and `johnsonGraph V r`
   on `{s : Finset V // s.card = r}`, `_def`/`@[simp, grind =]` APIs, boundary identifications,
   `compl_kneserGraph_two`, and functorial embeddings/isomorphisms.
3. **Exact Kneser and Johnson invariants**: `indepNum_kneserGraph` via Katona's Erdős–Ko–Rado
   theorem (`PaperLib.Combinatorics.SetFamily.ErdosKoRado`), `cliqueNum_kneserGraph`,
   `indepNum_johnsonGraph_two`, `cliqueNum_johnsonGraph_two`, and concrete witnesses on `Fin 3`,
   `Fin 4`, `Fin 5` (including the Petersen graph `KG(5, 2)` and the `r = 0` division guard).
4. **Unlabeled copy counts**: orbit-stabilizer identities for Mathlib's `SimpleGraph.copyCount`
   and `SimpleGraph.inducedSubgraphCopyCount`, self-copy identity, complete-pattern equality, and
   separation witnesses on `K_3` and `pathGraph 3`.

## Main declarations

- **Calculus**: `SimpleGraph.cliqueNum_eq_of_iso`, `SimpleGraph.indepNum_eq_of_iso`,
  `SimpleGraph.cliqueNum_mono`, `SimpleGraph.indepNum_anti`, `SimpleGraph.indepNum_mono_embedding`,
  `SimpleGraph.indepNum_of_isEmpty`, `SimpleGraph.indepNum_bot`,
  `SimpleGraph.indepNum_top_of_nonempty`, `SimpleGraph.indepNum_top_of_isEmpty`,
  `SimpleGraph.cliqueNum_sum_eq_max`, `SimpleGraph.indepNum_sum_eq_add`,
  `SimpleGraph.disjointUnion`, `SimpleGraph.indepNum_disjointUnion`, `SimpleGraph.completeJoin`,
  `SimpleGraph.indepNum_completeJoin`, `SimpleGraph.cliqueNum_completeJoin`,
  `SimpleGraph.indepNum_completeBipartiteGraph`.
- **Kneser & Johnson**: `SimpleGraph.kneserGraph`, `SimpleGraph.kneserGraphOneIsoTop`,
  `SimpleGraph.kneserGraphMap`, `SimpleGraph.kneserGraphIso`, `SimpleGraph.johnsonGraph`,
  `SimpleGraph.johnsonGraphOneIsoTop`, `SimpleGraph.compl_kneserGraph_two`,
  `SimpleGraph.compl_johnsonGraph_two`, `SimpleGraph.johnsonGraphMap`,
  `SimpleGraph.johnsonGraphIso`.
- **Exact invariants**: `SimpleGraph.card_finset_card_eq`, `SimpleGraph.indepNum_kneserGraph_zero`,
  `SimpleGraph.cliqueNum_kneserGraph_zero`, `SimpleGraph.indepNum_kneserGraph_of_lt_two_mul`,
  `SimpleGraph.indepNum_kneserGraph`, `SimpleGraph.cliqueNum_kneserGraph`,
  `SimpleGraph.indepNum_johnsonGraph_two`, `SimpleGraph.cliqueNum_johnsonGraph_two`.
- **Copy counts**: `SimpleGraph.copyCount_mul_card_aut`,
  `SimpleGraph.copyCount_mul_card_aut_eq_card_copy`,
  `SimpleGraph.copyCount_mul_card_aut_eq_card_emb`,
  `SimpleGraph.inducedSubgraphCopyCount`, `SimpleGraph.inducedSubgraphCopyCount_mul_card_aut`,
  `SimpleGraph.inducedSubgraphCopyCount_self`, `SimpleGraph.inducedSubgraphCopyCount_top`.

## References

* Johan Kok, *The Derivative Degree Sequences of Finite Simple Connected Graphs are Parking
  Functions*, arXiv:1409.4163 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. General `indepNum` and `cliqueNum` Calculus for Graph Operations -/

section GraphOperationCalculus

variable {V W : Type*}

private def isoCompl {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    change Hᶜ.Adj (e x) (e y) ↔ Gᶜ.Adj x y
    rw [compl_adj, compl_adj, e.injective.ne_iff, e.map_adj_iff]

private lemma map_isNClique {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {n : ℕ}
    {s : Finset V} (hs : G.IsNClique n s) : H.IsNClique n (s.map f.toEquiv.toEmbedding) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, by simp [hs.card_eq]⟩
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
  exact f.map_adj_iff.mpr (hs.isClique hu hv fun huv ↦ hxy (congrArg f huv))

/-- Graph isomorphisms preserve the clique number. -/
theorem cliqueNum_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cliqueNum = H.cliqueNum := by
  have heq : {n | ∃ s, G.IsNClique n s} = {n | ∃ t, H.IsNClique n t} := Set.ext fun n ↦
    ⟨fun ⟨s, hs⟩ ↦ ⟨_, map_isNClique e hs⟩, fun ⟨t, ht⟩ ↦ ⟨_, map_isNClique e.symm ht⟩⟩
  simp only [cliqueNum, heq]

/-- Graph isomorphisms preserve the independence number. -/
theorem indepNum_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepNum = H.indepNum := by
  rw [← cliqueNum_compl, ← cliqueNum_compl]; exact cliqueNum_eq_of_iso (isoCompl e)

private lemma cliqueNum_mono_embedding [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) : H.cliqueNum ≤ G.cliqueNum := by
  have he : H ≃g G.induce (Set.range f) :=
    { toEquiv := Equiv.ofInjective f f.injective, map_rel_iff' := fun {a b} ↦ f.map_rel_iff' }
  rw [cliqueNum_eq_of_iso he]; exact G.cliqueNum_induce_le (Set.range f)

/-- Adding edges cannot decrease the clique number of a finite simple graph. -/
theorem cliqueNum_mono [Finite V] {G H : SimpleGraph V} (h : G ≤ H) :
    G.cliqueNum ≤ H.cliqueNum := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  exact hs.card_eq ▸ (show H.IsClique (s : Set V) from fun _ hu _ hv huv ↦
    h (hs.isClique hu hv huv)).card_le_cliqueNum

/-- Adding edges cannot increase the independence number of a finite simple graph. -/
theorem indepNum_anti [Finite V] {G H : SimpleGraph V} (h : G ≤ H) :
    H.indepNum ≤ G.indepNum := by
  rw [← cliqueNum_compl, ← cliqueNum_compl]; exact cliqueNum_mono (compl_le_compl h)

/-- An induced embedding `H ↪g G` satisfies `H.indepNum ≤ G.indepNum` when `V` is finite. -/
theorem indepNum_mono_embedding [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) : H.indepNum ≤ G.indepNum := by
  rw [← cliqueNum_compl, ← cliqueNum_compl]
  exact cliqueNum_mono_embedding
    ({ toEmbedding := f.toEmbedding
       map_rel_iff' := fun {a b} ↦ by
         simp only [compl_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq, f.map_rel_iff'] } : Hᶜ ↪g Gᶜ)

/-- Every graph on an empty vertex type has independence number `0`. -/
@[simp] theorem indepNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.indepNum = 0 := by
  rw [← cliqueNum_compl]; exact cliqueNum_of_isEmpty Gᶜ

/-- The independence number of an edgeless graph equals `Nat.card V`. -/
@[simp] theorem indepNum_bot (V : Type*) : (⊥ : SimpleGraph V).indepNum = Nat.card V := by
  rw [← cliqueNum_compl, compl_bot, cliqueNum_top]

/-- The independence number of a complete graph on a nonempty finite vertex type is `1`. -/
@[simp] theorem indepNum_top_of_nonempty [Nonempty V] [Finite V] :
    (⊤ : SimpleGraph V).indepNum = 1 := by
  rw [← cliqueNum_compl, compl_top, cliqueNum_bot]

/-- The independence number of a complete graph on an empty vertex type is `0`. -/
theorem indepNum_top_of_isEmpty [IsEmpty V] : (⊤ : SimpleGraph V).indepNum = 0 :=
  indepNum_of_isEmpty ⊤

/-- The clique number of a binary disjoint sum `G ⊕g H` equals `max G.cliqueNum H.cliqueNum`. -/
theorem cliqueNum_sum_eq_max [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).cliqueNum = max G.cliqueNum H.cliqueNum := by
  classical
  have : Fintype V := Fintype.ofFinite V; have : Fintype W := Fintype.ofFinite W
  refine le_antisymm ?_ (max_le
    (cliqueNum_mono_embedding (Embedding.sumInl (G := G) (H := H)))
    (cliqueNum_mono_embedding (Embedding.sumInr (G := G) (H := H))))
  obtain ⟨s, hs⟩ := (G ⊕g H).exists_isNClique_cliqueNum
  have hL : G.IsClique (s.toLeft : Set V) := fun _ hu _ hv huv ↦
    sum_adj_inl.mp (hs.isClique (Finset.mem_toLeft.mp hu) (Finset.mem_toLeft.mp hv) (by simpa))
  have hR : H.IsClique (s.toRight : Set W) := fun _ hu _ hv huv ↦
    sum_adj_inr.mp (hs.isClique (Finset.mem_toRight.mp hu) (Finset.mem_toRight.mp hv) (by simpa))
  rw [← hs.card_eq, ← Finset.card_toLeft_add_card_toRight]
  by_cases hLe : s.toLeft = ∅
  · rw [hLe, Finset.card_empty, zero_add]; exact hR.card_le_cliqueNum.trans (le_max_right _ _)
  · obtain ⟨u, hu⟩ := Finset.ne_empty_iff_nonempty.mp hLe
    have hRe : s.toRight = ∅ := Finset.eq_empty_of_forall_notMem fun w hw ↦
      not_adj_sum_inl_inr u w
        (hs.isClique (Finset.mem_toLeft.mp hu) (Finset.mem_toRight.mp hw) (by simp))
    rw [hRe, Finset.card_empty, add_zero]; exact hL.card_le_cliqueNum.trans (le_max_left _ _)

/-- The independence number of a binary disjoint sum `G ⊕g H` equals `G.indepNum + H.indepNum`. -/
theorem indepNum_sum_eq_add [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).indepNum = G.indepNum + H.indepNum := by
  classical
  have : Fintype V := Fintype.ofFinite V; have : Fintype W := Fintype.ofFinite W
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (G ⊕g H).exists_isNIndepSet_indepNum
    have hL : G.IsIndepSet (s.toLeft : Set V) := fun _ hu _ hv huv hadj ↦
      hs.isIndepSet (Finset.mem_toLeft.mp hu) (Finset.mem_toLeft.mp hv) (by simpa)
        (sum_adj_inl.mpr hadj)
    have hR : H.IsIndepSet (s.toRight : Set W) := fun _ hu _ hv huv hadj ↦
      hs.isIndepSet (Finset.mem_toRight.mp hu) (Finset.mem_toRight.mp hv) (by simpa)
        (sum_adj_inr.mpr hadj)
    rw [← hs.card_eq, ← Finset.card_toLeft_add_card_toRight]
    exact Nat.add_le_add hL.card_le_indepNum hR.card_le_indepNum
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum; obtain ⟨t, ht⟩ := H.exists_isNIndepSet_indepNum
    have hind : (G ⊕g H).IsIndepSet ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rintro (u | u) hx (v | v) hy hxy hadj
      · exact hs.isIndepSet (Finset.inl_mem_disjSum.mp hx) (Finset.inl_mem_disjSum.mp hy)
          (fun h ↦ hxy (congrArg Sum.inl h)) (sum_adj_inl.mp hadj)
      · exact not_adj_sum_inl_inr u v hadj
      · exact not_adj_sum_inl_inr v u hadj.symm
      · exact ht.isIndepSet (Finset.inr_mem_disjSum.mp hx) (Finset.inr_mem_disjSum.mp hy)
          (fun h ↦ hxy (congrArg Sum.inr h)) (sum_adj_inr.mp hadj)
    simpa [Finset.card_disjSum, hs.card_eq, ht.card_eq] using hind.card_le_indepNum

/-- Indexed disjoint union of a family `G : ∀ i, SimpleGraph (W i)` on `Σ i, W i`. -/
def disjointUnion {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i)) :
    SimpleGraph (Σ i, W i) where
  Adj x y := ∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2)
  symm.symm := by
    rintro ⟨i, u⟩ ⟨j, v⟩ ⟨h, hadj⟩; dsimp only at h hadj; subst h; exact ⟨rfl, (G i).adj_symm hadj⟩
  loopless := ⟨fun x ⟨_, hadj⟩ ↦ (G x.1).loopless.irrefl x.2 hadj⟩

/-- Definitional unfolding of `SimpleGraph.disjointUnion` adjacency. -/
theorem disjointUnion_def {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i)) :
    (disjointUnion G).Adj = fun x y ↦ ∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2) := rfl

@[simp, grind =] theorem disjointUnion_adj {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (x y : Σ i, W i) :
    (disjointUnion G).Adj x y ↔ ∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2) := Iff.rfl

@[grind =] theorem disjointUnion_adj_mk_mk {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (i : ι) (u v : W i) :
    (disjointUnion G).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).Adj u v := ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- Vertices in distinct fibers of `disjointUnion G` are never adjacent. -/
theorem not_disjointUnion_adj_of_ne {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    {x y : Σ i, W i} (h : x.1 ≠ y.1) : ¬ (disjointUnion G).Adj x y := fun ⟨heq, _⟩ ↦ h heq

/-- The independence number of a finite indexed disjoint union equals the sum of component
independence numbers. -/
theorem indepNum_disjointUnion {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, Finite (W i)]
    (G : ∀ i, SimpleGraph (W i)) : (disjointUnion G).indepNum = ∑ i : ι, (G i).indepNum := by
  classical
  have : ∀ i, Fintype (W i) := fun i ↦ Fintype.ofFinite (W i)
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (disjointUnion G).exists_isNIndepSet_indepNum
    let fiber (i : ι) : Finset (W i) :=
      S.preimage (Sigma.mk i) (fun _ _ _ _ h ↦ by cases h; rfl)
    have hmap : S = Finset.univ.biUnion fun i ↦ (fiber i).map ⟨Sigma.mk i, sigma_mk_injective⟩ := by
      ext ⟨i, u⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, Embedding.coeFn_mk]
      exact ⟨fun hu ↦ ⟨i, u, Finset.mem_preimage.mpr hu, rfl⟩,
        by rintro ⟨j, v, hv, h⟩; cases h; exact Finset.mem_preimage.mp hv⟩
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set ι)
        (fun i ↦ (fiber i).map ⟨Sigma.mk i, sigma_mk_injective⟩) := by
      intro i _ j _ hij; refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hxi; obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hxj
      exact hij (congrArg Sigma.fst hv).symm
    have hcard : S.card = ∑ i : ι, (fiber i).card := by
      rw [hmap, Finset.card_biUnion hdisj]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
    rw [← hS.card_eq, hcard]
    exact Finset.sum_le_sum fun i _ ↦ (show (G i).IsIndepSet (fiber i : Set (W i)) from
      fun u hu v hv huv hadj ↦ hS.isIndepSet (Finset.mem_preimage.mp hu)
        (Finset.mem_preimage.mp hv) (fun h ↦ huv (by cases h; rfl))
        ((disjointUnion_adj_mk_mk G i u v).mpr hadj)).card_le_indepNum
  · choose f hf using fun i : ι ↦ (G i).exists_isNIndepSet_indepNum
    have hind : (disjointUnion G).IsIndepSet ((Finset.univ.sigma f : Finset (Σ i, W i)) :
        Set (Σ i, W i)) := by
      rintro ⟨i, u⟩ hu ⟨j, v⟩ hv huv ⟨h, hadj'⟩; dsimp only at h hadj'; subst h
      exact (hf i).isIndepSet (Finset.mem_sigma.mp hu).2 (Finset.mem_sigma.mp hv).2
        (fun h ↦ huv (congrArg (Sigma.mk i) h)) hadj'
    have hcardT : (Finset.univ.sigma f).card = ∑ i : ι, (G i).indepNum := by
      rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun i _ ↦ (hf i).card_eq
    simpa [hcardT] using hind.card_le_indepNum

/-- Complete join of `G : SimpleGraph V` and `H : SimpleGraph W` on `V ⊕ W`. -/
def completeJoin (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr u, .inr v => H.Adj u v
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
  symm.symm
    | Sum.inl _, Sum.inl _ => fun h ↦ G.adj_symm h
    | Sum.inr _, Sum.inr _ => fun h ↦ H.adj_symm h
    | Sum.inl _, Sum.inr _ => fun _ ↦ trivial
    | Sum.inr _, Sum.inl _ => fun _ ↦ trivial
  loopless := ⟨fun | .inl u => G.loopless.irrefl u | .inr v => H.loopless.irrefl v⟩

/-- Decidable adjacency for `SimpleGraph.completeJoin`. -/
instance instDecidableRelCompleteJoinAdj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G.completeJoin H).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inr u, .inr v => ‹DecidableRel H.Adj› u v
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isTrue trivial

/-- Definitional unfolding of `SimpleGraph.completeJoin` adjacency. -/
theorem completeJoin_def (G : SimpleGraph V) (H : SimpleGraph W) (x y : V ⊕ W) :
    (G.completeJoin H).Adj x y ↔ match x, y with
      | .inl u, .inl v => G.Adj u v | .inr u, .inr v => H.Adj u v
      | .inl _, .inr _ => True | .inr _, .inl _ => True := Iff.rfl

@[simp, grind =] theorem completeJoin_adj_inl (G : SimpleGraph V) (H : SimpleGraph W) (u v : V) :
    (G.completeJoin H).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =] theorem completeJoin_adj_inr (G : SimpleGraph V) (H : SimpleGraph W) (u v : W) :
    (G.completeJoin H).Adj (.inr u) (.inr v) ↔ H.Adj u v := Iff.rfl

@[simp] theorem completeJoin_adj_inl_inr (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (v : W) :
    (G.completeJoin H).Adj (.inl u) (.inr v) := trivial

@[simp] theorem completeJoin_adj_inr_inl (G : SimpleGraph V) (H : SimpleGraph W) (u : W) (v : V) :
    (G.completeJoin H).Adj (.inr u) (.inl v) := trivial

/-- De Morgan duality: `(G.completeJoin H)ᶜ = Gᶜ ⊕g Hᶜ`. -/
@[simp, grind =] theorem compl_completeJoin (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.completeJoin H)ᶜ = Gᶜ ⊕g Hᶜ := by ext (u | u) (v | v) <;> simp [compl_adj]

/-- De Morgan duality: `(G ⊕g H)ᶜ = Gᶜ.completeJoin Hᶜ`. -/
theorem compl_sum_eq_completeJoin_compl (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H)ᶜ = Gᶜ.completeJoin Hᶜ := by ext (u | u) (v | v) <;> simp [compl_adj]

/-- `(⊥ : SimpleGraph V).completeJoin (⊥ : SimpleGraph W) = completeBipartiteGraph V W`. -/
@[simp, grind =] theorem completeJoin_bot_bot (V W : Type*) :
    (⊥ : SimpleGraph V).completeJoin (⊥ : SimpleGraph W) = completeBipartiteGraph V W := by
  ext (u | u) (v | v) <;> simp

/-- The independence number of `G.completeJoin H` equals `max G.indepNum H.indepNum`. -/
@[simp] theorem indepNum_completeJoin [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) : (G.completeJoin H).indepNum = max G.indepNum H.indepNum := by
  rw [← cliqueNum_compl, compl_completeJoin, cliqueNum_sum_eq_max, cliqueNum_compl, cliqueNum_compl]

/-- The clique number of `G.completeJoin H` equals `G.cliqueNum + H.cliqueNum`. -/
@[simp] theorem cliqueNum_completeJoin [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) : (G.completeJoin H).cliqueNum = G.cliqueNum + H.cliqueNum := by
  rw [← indepNum_compl, compl_completeJoin, indepNum_sum_eq_add, indepNum_compl, indepNum_compl]

/-- The independence number of `completeBipartiteGraph V W` is `max (Nat.card V) (Nat.card W)`. -/
@[simp] theorem indepNum_completeBipartiteGraph [Finite V] [Finite W] :
    (completeBipartiteGraph V W).indepNum = max (Nat.card V) (Nat.card W) := by
  rw [← completeJoin_bot_bot, indepNum_completeJoin, indepNum_bot, indepNum_bot]

end GraphOperationCalculus

/-! ### 2. Kneser Graphs and Johnson Graphs -/

section KneserAndJohnson

variable {V W U : Type*}

/-- The **Kneser graph** `KG(V, r)` on `{s : Finset V // s.card = r}`: distinct `r`-subsets are
adjacent iff they are disjoint (`s ≠ t` ensures looplessness at `r = 0`). Requires no
`[DecidableEq V]`. -/
def kneserGraph (V : Type*) (r : ℕ) : SimpleGraph {s : Finset V // s.card = r} where
  Adj s t := s ≠ t ∧ Disjoint s.val t.val
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.kneserGraph` adjacency. -/
theorem kneserGraph_def (V : Type*) (r : ℕ) :
    (kneserGraph V r).Adj = fun s t ↦ s ≠ t ∧ Disjoint s.val t.val := rfl

@[simp, grind =] theorem kneserGraph_adj (r : ℕ) (s t : {s : Finset V // s.card = r}) :
    (kneserGraph V r).Adj s t ↔ s ≠ t ∧ Disjoint s.val t.val := Iff.rfl

/-- For `1 ≤ r`, adjacency in `kneserGraph V r` is simply disjointness of underlying subsets. -/
theorem kneserGraph_adj_iff_disjoint {r : ℕ} (hr : 1 ≤ r) (s t : {s : Finset V // s.card = r}) :
    (kneserGraph V r).Adj s t ↔ Disjoint s.val t.val := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  subst heq
  have hcard := s.property; rw [Disjoint.eq_bot_of_self h] at hcard; simp at hcard; omega

/-- Decidable adjacency for `SimpleGraph.kneserGraph` when `[DecidableEq V]`. -/
instance instDecidableRelKneserGraphAdj [DecidableEq V] (r : ℕ) :
    DecidableRel (kneserGraph V r).Adj :=
  fun s t ↦ inferInstanceAs (Decidable (s ≠ t ∧ Disjoint s.val t.val))

/-- The Kneser graph `KG(V, 0)` is edgeless (`{∅}` is a subsingleton). -/
@[simp, grind =] theorem kneserGraph_zero (V : Type*) : kneserGraph V 0 = ⊥ := by
  ext s t; simp only [kneserGraph_adj, bot_adj, iff_false, not_and]
  exact fun hne ↦ absurd (Subtype.ext ((Finset.card_eq_zero.mp s.property).trans
    (Finset.card_eq_zero.mp t.property).symm)) hne

/-- Whenever `Fintype.card V < 2 * r`, `kneserGraph V r = ⊥`. -/
theorem kneserGraph_eq_bot_of_card_lt_two_mul [Fintype V] {r : ℕ} (h : Fintype.card V < 2 * r) :
    kneserGraph V r = ⊥ := by
  classical
  ext s t; simp only [kneserGraph_adj, bot_adj, iff_false, not_and]
  intro _ hdisj
  have hu : (s.val ∪ t.val).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj, s.property, t.property, two_mul]
  have hle : (s.val ∪ t.val).card ≤ Fintype.card V := (s.val ∪ t.val).card_le_univ
  omega

/-- Canonical graph isomorphism `kneserGraph V 1 ≃g (⊤ : SimpleGraph V)`. -/
noncomputable def kneserGraphOneIsoTop (V : Type*) : kneserGraph V 1 ≃g (⊤ : SimpleGraph V) where
  toFun s := (Finset.card_eq_one.mp s.property).choose
  invFun v := ⟨{v}, Finset.card_singleton v⟩
  left_inv s := Subtype.ext (Finset.card_eq_one.mp s.property).choose_spec.symm
  right_inv v := Finset.singleton_injective
    (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec.symm
  map_rel_iff' {s t} := by
    have hs := (Finset.card_eq_one.mp s.property).choose_spec
    have ht := (Finset.card_eq_one.mp t.property).choose_spec
    change (Finset.card_eq_one.mp s.property).choose ≠ (Finset.card_eq_one.mp t.property).choose ↔
      s ≠ t ∧ Disjoint s.val t.val
    refine ⟨fun hne ↦ ⟨fun heq ↦ hne (by subst heq; rfl),
      by rw [hs, ht]; exact Finset.disjoint_singleton.mpr hne⟩, fun ⟨_, hdisj⟩ heq ↦ ?_⟩
    rw [hs, ht, heq] at hdisj; exact Finset.disjoint_singleton.mp hdisj rfl

@[simp] theorem kneserGraphOneIsoTop_symm_apply (v : V) :
    (kneserGraphOneIsoTop V).symm v = ⟨{v}, Finset.card_singleton v⟩ := rfl

@[simp] theorem kneserGraphOneIsoTop_apply_singleton (v : V) :
    kneserGraphOneIsoTop V ⟨{v}, Finset.card_singleton v⟩ = v :=
  (kneserGraphOneIsoTop V).apply_symm_apply v

/-- Functorial induced embedding `kneserGraph V r ↪g kneserGraph W r` from `f : V ↪ W`. -/
def kneserGraphMap (f : V ↪ W) (r : ℕ) : kneserGraph V r ↪g kneserGraph W r where
  toFun s := ⟨s.val.map f, by simp [s.property]⟩
  inj' _ _ h := Subtype.ext (Finset.map_injective f (congrArg Subtype.val h))
  map_rel_iff' {s t} := by
    change (⟨s.val.map f, _⟩ : {u : Finset W // u.card = r}) ≠ ⟨t.val.map f, _⟩ ∧
        Disjoint (s.val.map f) (t.val.map f) ↔ s ≠ t ∧ Disjoint s.val t.val
    simp [Subtype.ext_iff, Finset.map_inj]

@[simp, grind =] theorem kneserGraphMap_apply_val (f : V ↪ W) (r : ℕ)
    (s : {s : Finset V // s.card = r}) : (kneserGraphMap f r s).val = s.val.map f := rfl

theorem kneserGraphMap_id (V : Type*) (r : ℕ) :
    kneserGraphMap (Function.Embedding.refl V) r = Embedding.refl := by ext s; simp

theorem kneserGraphMap_comp (g : W ↪ U) (f : V ↪ W) (r : ℕ) :
    kneserGraphMap (f.trans g) r = (kneserGraphMap g r).comp (kneserGraphMap f r) := by
  ext s; simp [Finset.map_map]

/-- Functorial graph isomorphism `kneserGraph V r ≃g kneserGraph W r` from `e : V ≃ W`. -/
def kneserGraphIso (e : V ≃ W) (r : ℕ) : kneserGraph V r ≃g kneserGraph W r where
  toFun s := ⟨s.val.map e.toEmbedding, by simp [s.property]⟩
  invFun t := ⟨t.val.map e.symm.toEmbedding, by simp [t.property]⟩
  left_inv _ := by ext x; simp
  right_inv _ := by ext y; simp
  map_rel_iff' := (kneserGraphMap e.toEmbedding r).map_rel_iff'

@[simp, grind =] theorem kneserGraphIso_apply_val (e : V ≃ W) (r : ℕ)
    (s : {s : Finset V // s.card = r}) : (kneserGraphIso e r s).val = s.val.map e.toEmbedding := rfl

@[simp, grind =] theorem kneserGraphIso_symm_apply_val (e : V ≃ W) (r : ℕ)
    (t : {t : Finset W // t.card = r}) :
    ((kneserGraphIso e r).symm t).val = t.val.map e.symm.toEmbedding := rfl

theorem kneserGraphIso_refl (V : Type*) (r : ℕ) :
    kneserGraphIso (Equiv.refl V) r = Iso.refl := by ext s; simp

theorem kneserGraphIso_trans (e₁ : V ≃ W) (e₂ : W ≃ U) (r : ℕ) :
    kneserGraphIso (e₁.trans e₂) r = (kneserGraphIso e₁ r).trans (kneserGraphIso e₂ r) := by
  ext s x
  simp only [kneserGraphIso_apply_val, RelIso.trans_apply, Finset.mem_map, Equiv.coe_toEmbedding,
    Equiv.trans_apply]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨e₁ a, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩

/-- The **Johnson graph** `J(V, r)` on `{s : Finset V // s.card = r}`: two `r`-subsets are
adjacent iff `(s.1 ∩ t.1).card + 1 = r` (automatically loopless even at `r = 0`). -/
def johnsonGraph (V : Type*) [DecidableEq V] (r : ℕ) :
    SimpleGraph {s : Finset V // s.card = r} where
  Adj s t := (s.val ∩ t.val).card + 1 = r
  symm.symm _ _ h := by rwa [Finset.inter_comm]
  loopless := ⟨fun s h ↦ by rw [Finset.inter_self, s.property] at h; omega⟩

/-- Definitional unfolding of `SimpleGraph.johnsonGraph` adjacency. -/
theorem johnsonGraph_def (V : Type*) [DecidableEq V] (r : ℕ) :
    (johnsonGraph V r).Adj = fun s t ↦ (s.val ∩ t.val).card + 1 = r := rfl

@[simp, grind =] theorem johnsonGraph_adj [DecidableEq V] (r : ℕ)
    (s t : {s : Finset V // s.card = r}) :
    (johnsonGraph V r).Adj s t ↔ (s.val ∩ t.val).card + 1 = r := Iff.rfl

/-- Decidable adjacency for `SimpleGraph.johnsonGraph`. -/
instance instDecidableRelJohnsonGraphAdj [DecidableEq V] (r : ℕ) :
    DecidableRel (johnsonGraph V r).Adj :=
  fun s t ↦ inferInstanceAs (Decidable ((s.val ∩ t.val).card + 1 = r))

/-- Two `r`-subsets are adjacent in `johnsonGraph V r` iff `(s.1 ∪ t.1).card = r + 1`. -/
theorem johnsonGraph_adj_iff_card_union [DecidableEq V] (r : ℕ)
    (s t : {s : Finset V // s.card = r}) :
    (johnsonGraph V r).Adj s t ↔ (s.val ∪ t.val).card = r + 1 := by
  have h := Finset.card_union_add_card_inter s.val t.val
  rw [s.property, t.property] at h; rw [johnsonGraph_adj]; omega

/-- The Johnson graph `J(V, 0)` is edgeless. -/
@[simp, grind =] theorem johnsonGraph_zero (V : Type*) [DecidableEq V] :
    johnsonGraph V 0 = ⊥ := by ext s t; simp

/-- At `r = 1`, `johnsonGraph V 1 = kneserGraph V 1`. -/
@[simp, grind =] theorem johnsonGraph_one_eq_kneserGraph_one (V : Type*) [DecidableEq V] :
    johnsonGraph V 1 = kneserGraph V 1 := by
  ext s t
  rw [johnsonGraph_adj, kneserGraph_adj_iff_disjoint le_rfl, Finset.disjoint_iff_inter_eq_empty,
    ← Finset.card_eq_zero]
  omega

/-- Canonical graph isomorphism `johnsonGraph V 1 ≃g (⊤ : SimpleGraph V)`. -/
noncomputable def johnsonGraphOneIsoTop (V : Type*) [DecidableEq V] :
    johnsonGraph V 1 ≃g (⊤ : SimpleGraph V) :=
  (johnsonGraph_one_eq_kneserGraph_one V).symm ▸ kneserGraphOneIsoTop V

/-- Complement of `KG(V, 2)`: `(kneserGraph V 2)ᶜ = johnsonGraph V 2`. -/
@[simp, grind =] theorem compl_kneserGraph_two (V : Type*) [DecidableEq V] :
    (kneserGraph V 2)ᶜ = johnsonGraph V 2 := by
  ext s t
  rw [compl_adj, kneserGraph_adj_iff_disjoint (by omega), johnsonGraph_adj]
  constructor
  · rintro ⟨hne, hndisj⟩
    have hpos : 0 < (s.val ∩ t.val).card := by
      rw [Finset.card_pos, ← Finset.not_disjoint_iff_nonempty_inter]; exact hndisj
    have hlt : (s.val ∩ t.val).card < 2 := by
      have hss : s.val ∩ t.val ⊂ s.val := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun heq ↦ hne <| Subtype.ext <|
          Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right)
              (by rw [s.property, t.property])⟩
      simpa [s.property] using Finset.card_lt_card hss
    omega
  · intro h
    refine ⟨fun heq ↦ by subst heq; rw [Finset.inter_self, s.property] at h; omega, ?_⟩
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]; omega

/-- Complement of `J(V, 2)`: `(johnsonGraph V 2)ᶜ = kneserGraph V 2`. -/
@[simp, grind =] theorem compl_johnsonGraph_two (V : Type*) [DecidableEq V] :
    (johnsonGraph V 2)ᶜ = kneserGraph V 2 := by rw [← compl_kneserGraph_two, compl_compl]

/-- Functorial induced embedding `johnsonGraph V r ↪g johnsonGraph W r` from `f : V ↪ W`. -/
def johnsonGraphMap [DecidableEq V] [DecidableEq W] (f : V ↪ W) (r : ℕ) :
    johnsonGraph V r ↪g johnsonGraph W r where
  toFun s := ⟨s.val.map f, by simp [s.property]⟩
  inj' _ _ h := Subtype.ext (Finset.map_injective f (congrArg Subtype.val h))
  map_rel_iff' {s t} := by
    change (s.val.map f ∩ t.val.map f).card + 1 = r ↔ (s.val ∩ t.val).card + 1 = r
    rw [← Finset.map_inter, Finset.card_map]

@[simp, grind =] theorem johnsonGraphMap_apply_val [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (r : ℕ) (s : {s : Finset V // s.card = r}) : (johnsonGraphMap f r s).val = s.val.map f := rfl

theorem johnsonGraphMap_id [DecidableEq V] (r : ℕ) :
    johnsonGraphMap (Function.Embedding.refl V) r = Embedding.refl := by ext s; simp

theorem johnsonGraphMap_comp [DecidableEq V] [DecidableEq W] [DecidableEq U]
    (g : W ↪ U) (f : V ↪ W) (r : ℕ) :
    johnsonGraphMap (f.trans g) r = (johnsonGraphMap g r).comp (johnsonGraphMap f r) := by
  ext s; simp [Finset.map_map]

/-- Functorial graph isomorphism `johnsonGraph V r ≃g johnsonGraph W r` from `e : V ≃ W`. -/
def johnsonGraphIso [DecidableEq V] [DecidableEq W] (e : V ≃ W) (r : ℕ) :
    johnsonGraph V r ≃g johnsonGraph W r where
  toFun s := ⟨s.val.map e.toEmbedding, by simp [s.property]⟩
  invFun t := ⟨t.val.map e.symm.toEmbedding, by simp [t.property]⟩
  left_inv _ := by ext x; simp
  right_inv _ := by ext y; simp
  map_rel_iff' := (johnsonGraphMap e.toEmbedding r).map_rel_iff'

@[simp, grind =] theorem johnsonGraphIso_apply_val [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (r : ℕ) (s : {s : Finset V // s.card = r}) :
    (johnsonGraphIso e r s).val = s.val.map e.toEmbedding := rfl

@[simp, grind =] theorem johnsonGraphIso_symm_apply_val [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (r : ℕ) (t : {t : Finset W // t.card = r}) :
    ((johnsonGraphIso e r).symm t).val = t.val.map e.symm.toEmbedding := rfl

theorem johnsonGraphIso_refl [DecidableEq V] (r : ℕ) :
    johnsonGraphIso (Equiv.refl V) r = Iso.refl := by ext s; simp

theorem johnsonGraphIso_trans [DecidableEq V] [DecidableEq W] [DecidableEq U]
    (e₁ : V ≃ W) (e₂ : W ≃ U) (r : ℕ) :
    johnsonGraphIso (e₁.trans e₂) r = (johnsonGraphIso e₁ r).trans (johnsonGraphIso e₂ r) := by
  ext s x
  simp only [johnsonGraphIso_apply_val, RelIso.trans_apply, Finset.mem_map, Equiv.coe_toEmbedding,
    Equiv.trans_apply]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨e₁ a, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩

end KneserAndJohnson

/-! ### 3. Exact Independence and Clique Numbers of Kneser and Johnson Graphs -/

section KneserJohnsonInvariants

variable {V : Type*}

/-- The number of `r`-element subsets of a finite type `V` is `(Fintype.card V).choose r`. -/
theorem card_finset_card_eq [Fintype V] (r : ℕ) :
    Fintype.card {s : Finset V // s.card = r} = (Fintype.card V).choose r := by
  classical
  have he : {s : Finset V // s.card = r} ≃ (Finset.univ : Finset V).powersetCard r :=
    { toFun := fun s ↦ ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.property⟩⟩
      invFun := fun s ↦ ⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr he, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

@[instance_reducible]
private def uniqueFinsetCardZero (V : Type*) : Unique {s : Finset V // s.card = 0} where
  default := ⟨∅, Finset.card_empty⟩
  uniq s := Subtype.ext (Finset.card_eq_zero.mp s.property)

/-- For any type `V` (including empty or infinite types), `(kneserGraph V 0).indepNum = 1`. -/
theorem indepNum_kneserGraph_zero (V : Type*) : (kneserGraph V 0).indepNum = 1 := by
  have : Unique {s : Finset V // s.card = 0} := uniqueFinsetCardZero V
  rw [kneserGraph_zero, indepNum_bot, Nat.card_unique]

/-- For any type `V`, `(kneserGraph V 0).cliqueNum = 1` (illustrating sharpness of `1 ≤ r` in
`cliqueNum_kneserGraph` against totalized `Fintype.card V / 0 = 0`). -/
theorem cliqueNum_kneserGraph_zero (V : Type*) : (kneserGraph V 0).cliqueNum = 1 := by
  have : Unique {s : Finset V // s.card = 0} := uniqueFinsetCardZero V
  rw [kneserGraph_zero, cliqueNum_bot]

/-- When `Fintype.card V < 2 * r`, `(kneserGraph V r).indepNum = (Fintype.card V).choose r`. -/
theorem indepNum_kneserGraph_of_lt_two_mul [Fintype V] {r : ℕ} (h : Fintype.card V < 2 * r) :
    (kneserGraph V r).indepNum = (Fintype.card V).choose r := by
  rw [kneserGraph_eq_bot_of_card_lt_two_mul h, indepNum_bot, Nat.card_eq_fintype_card,
    card_finset_card_eq]

/-- **Erdős–Ko–Rado theorem for Kneser graphs**: for `1 ≤ r` and `2 * r ≤ Fintype.card V`,
`(kneserGraph V r).indepNum = (Fintype.card V - 1).choose (r - 1)`. -/
theorem indepNum_kneserGraph [Fintype V] {r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card V) :
    (kneserGraph V r).indepNum = (Fintype.card V - 1).choose (r - 1) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := (kneserGraph V r).exists_isNIndepSet_indepNum
    let 𝒜 : Finset (Finset V) := I.map ⟨Subtype.val, Subtype.val_injective⟩
    have hcard : #𝒜 = (kneserGraph V r).indepNum := by rw [Finset.card_map, hI.card_eq]
    have hsz : (𝒜 : Set (Finset V)).Sized r := fun _ ha ↦ by
      obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp ha; exact s.property
    have hint : (𝒜 : Set (Finset V)).Intersecting := fun _ ha _ hb hdisj ↦ by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hb
      by_cases hst : s = t
      · subst hst
        have hdj : Disjoint s.val s.val := hdisj
        have hsr := s.property; rw [Disjoint.eq_bot_of_self hdj] at hsr; simp at hsr; omega
      · exact hI.isIndepSet hs ht hst ⟨hst, hdisj⟩
    rw [← hcard]
    exact PaperLib.Finset.card_le_choose_pred_of_sized_intersecting hr h2r hsz hint
  · obtain ⟨𝒜, hsz, hint, hcard⟩ :=
      PaperLib.Finset.exists_sized_intersecting_card_eq_choose_pred (X := V) hr h2r
    let emb : {a // a ∈ 𝒜} ↪ {s : Finset V // s.card = r} :=
      ⟨fun a ↦ ⟨a.val, hsz a.property⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let I : Finset {s : Finset V // s.card = r} := 𝒜.attach.map emb
    have hcardI : #I = (Fintype.card V - 1).choose (r - 1) := by
      rw [Finset.card_map, Finset.card_attach, hcard]
    have hind : (kneserGraph V r).IsIndepSet (I : Set {s : Finset V // s.card = r}) := by
      intro s hs t ht _ hadj
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hs; obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ht
      exact hint a.property b.property hadj.2
    simpa [hcardI] using hind.card_le_indepNum

/-- Exact clique number of the Kneser graph: for any finite type `V` and `1 ≤ r`,
`(kneserGraph V r).cliqueNum = Fintype.card V / r`. -/
theorem cliqueNum_kneserGraph [Fintype V] {r : ℕ} (hr : 1 ≤ r) :
    (kneserGraph V r).cliqueNum = Fintype.card V / r := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC⟩ := (kneserGraph V r).exists_isNClique_cliqueNum
    have hpw : Set.PairwiseDisjoint (C : Set {s : Finset V // s.card = r}) Subtype.val :=
      fun _ hs _ ht hst ↦ (hC.isClique hs ht hst).2
    have hcard : #(C.biUnion Subtype.val) = #C * r := by
      rw [Finset.card_biUnion hpw]
      calc ∑ s ∈ C, #s.val = ∑ _s ∈ C, r := Finset.sum_congr rfl fun s _ ↦ s.property
        _ = #C * r := by simp
    have hle : #C * r ≤ Fintype.card V := hcard ▸ (C.biUnion Subtype.val).card_le_univ
    rw [← hC.card_eq]; exact (Nat.le_div_iff_mul_le (by omega)).mpr hle
  · set n := Fintype.card V; set q := n / r
    let e : Fin n ≃ V := (Fintype.equivFin V).symm
    have hstep (k : ℕ) (j : Fin r) : k * r + j.val < (k + 1) * r := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left j.isLt _
    have hbound (i : Fin q) (j : Fin r) : i.val * r + j.val < n :=
      (hstep i.val j).trans_le
        ((Nat.mul_le_mul_right r (Nat.succ_le_of_lt i.isLt)).trans (Nat.div_mul_le_self n r))
    let emb (i : Fin q) : Fin r ↪ V :=
      ⟨fun j ↦ e ⟨i.val * r + j.val, hbound i j⟩, fun _ _ h ↦ by
        have hval := congrArg Fin.val (e.injective h); ext; dsimp only at hval; omega⟩
    let block (i : Fin q) : {s : Finset V // s.card = r} := ⟨Finset.univ.map (emb i), by simp⟩
    have hdisj {i₁ i₂ : Fin q} (hne : i₁ ≠ i₂) : Disjoint (block i₁).val (block i₂).val := by
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hv₁; obtain ⟨j₂, _, hv⟩ := Finset.mem_map.mp hv₂
      have hval := congrArg Fin.val (e.injective hv); dsimp only [emb, Embedding.coeFn_mk] at hval
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have := (hstep i₁.val j₁).trans_le (Nat.mul_le_mul_right r (Nat.succ_le_of_lt hlt)); omega
      · have := (hstep i₂.val j₂).trans_le (Nat.mul_le_mul_right r (Nat.succ_le_of_lt hlt)); omega
    have hinj : Injective block := fun i₁ i₂ h ↦ by
      by_contra hne
      have hd := hdisj hne; rw [h] at hd
      have hc := (block i₂).property; rw [Disjoint.eq_bot_of_self hd] at hc; simp at hc; omega
    let C : Finset {s : Finset V // s.card = r} := Finset.univ.map ⟨block, hinj⟩
    have hcl : (kneserGraph V r).IsClique (C : Set {s : Finset V // s.card = r}) := by
      intro s hs t ht hst
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hs; obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp ht
      exact ⟨hst, hdisj (fun h ↦ hst (congrArg block h))⟩
    simpa [C] using hcl.card_le_cliqueNum

/-- Exact independence number of `J(V, 2)`: `(johnsonGraph V 2).indepNum = Fintype.card V / 2`. -/
theorem indepNum_johnsonGraph_two [Fintype V] [DecidableEq V] :
    (johnsonGraph V 2).indepNum = Fintype.card V / 2 := by
  rw [← compl_kneserGraph_two, indepNum_compl, cliqueNum_kneserGraph (by omega)]

/-- Exact clique number of `J(V, 2)` when `4 ≤ Fintype.card V`. -/
theorem cliqueNum_johnsonGraph_two [Fintype V] [DecidableEq V] (h4 : 4 ≤ Fintype.card V) :
    (johnsonGraph V 2).cliqueNum = Fintype.card V - 1 := by
  rw [← compl_kneserGraph_two, cliqueNum_compl, indepNum_kneserGraph (by omega) (by omega)]; simp

/-- The Petersen graph `KG(5, 2)` has independence number `4`. -/
theorem indepNum_kneserGraph_fin_five_two : (kneserGraph (Fin 5) 2).indepNum = 4 := by
  rw [indepNum_kneserGraph (by omega) (by decide)]; decide

/-- The Petersen graph `KG(5, 2)` has clique number `2`. -/
theorem cliqueNum_kneserGraph_fin_five_two : (kneserGraph (Fin 5) 2).cliqueNum = 2 := by
  rw [cliqueNum_kneserGraph (by omega)]; decide

/-- `KG(4, 2)` has independence number `3`. -/
theorem indepNum_kneserGraph_fin_four_two : (kneserGraph (Fin 4) 2).indepNum = 3 := by
  rw [indepNum_kneserGraph (by omega) (by decide)]; decide

/-- `KG(4, 2)` has clique number `2`. -/
theorem cliqueNum_kneserGraph_fin_four_two : (kneserGraph (Fin 4) 2).cliqueNum = 2 := by
  rw [cliqueNum_kneserGraph (by omega)]; decide

/-- Threshold witness below `2 * r`: `KG(3, 2)` has independence number `3 > 2`. -/
theorem indepNum_kneserGraph_fin_three_two : (kneserGraph (Fin 3) 2).indepNum = 3 := by
  rw [indepNum_kneserGraph_of_lt_two_mul (by decide)]; decide

/-- The Johnson graph `J(5, 2)` has independence number `2`. -/
theorem indepNum_johnsonGraph_fin_five_two : (johnsonGraph (Fin 5) 2).indepNum = 2 := by
  rw [indepNum_johnsonGraph_two]; decide

/-- Guard sharpness for `1 ≤ r` in `cliqueNum_kneserGraph`: `(kneserGraph (Fin 4) 0).cliqueNum = 1`
whereas totalized division gives `4 / 0 = 0`. -/
theorem cliqueNum_kneserGraph_fin_four_zero :
    (kneserGraph (Fin 4) 0).cliqueNum = 1 ∧ Fintype.card (Fin 4) / 0 = 0 :=
  ⟨cliqueNum_kneserGraph_zero (Fin 4), Nat.div_zero _⟩

end KneserJohnsonInvariants

/-! ### 4. Unlabeled Subgraph and Induced-Subgraph Copy Counts -/

section CopyCounts

variable {V V₁ V₂ W W₁ W₂ : Type*}

private noncomputable def equivOfSameRange {f₀ f : W → V} (hf₀ : Injective f₀)
    (hf : Injective f) (hr : Set.range f = Set.range f₀) : W ≃ W :=
  let g (w : W) : W := (Set.mem_range.mp (hr ▸ Set.mem_range_self w)).choose
  have hfg (w : W) : f₀ (g w) = f w := (Set.mem_range.mp (hr ▸ Set.mem_range_self w)).choose_spec
  Equiv.ofBijective g
    ⟨fun a b h ↦ hf (by rw [← hfg a, ← hfg b, h]), fun u ↦ by
      obtain ⟨w, hw⟩ := Set.mem_range.mp (hr.symm ▸ Set.mem_range_self u)
      exact ⟨w, hf₀ ((hfg w).trans hw)⟩⟩

private lemma equivOfSameRange_spec {f₀ f : W → V} (hf₀ : Injective f₀)
    (hf : Injective f) (hr : Set.range f = Set.range f₀) (w : W) :
    f₀ (equivOfSameRange hf₀ hf hr w) = f w :=
  (Set.mem_range.mp (hr ▸ Set.mem_range_self w)).choose_spec

private lemma copy_toSubgraph_comp_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (c : Copy H G) (e : H ≃g H) : (c.comp e.toCopy).toSubgraph = c.toSubgraph := by
  ext v w
  · simp only [Copy.toSubgraph, Subgraph.map_verts, Subgraph.verts_top, Set.image_univ,
      Set.mem_range, Copy.coe_toHom, Copy.comp_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨e.symm a, by simp [ha]⟩⟩
  · simp only [Copy.toSubgraph, Subgraph.map_adj, Subgraph.top_adj, Relation.map_apply,
      Copy.coe_toHom, Copy.comp_apply]
    exact ⟨fun ⟨a, b, hab, h1, h2⟩ ↦ ⟨e a, e b, e.map_adj_iff.mpr hab, h1, h2⟩,
      fun ⟨a, b, hab, h1, h2⟩ ↦ ⟨e.symm a, e.symm b, e.symm.map_adj_iff.mpr hab,
        by simpa using h1, by simpa using h2⟩⟩

private lemma range_eq_of_toSubgraph_eq {G : SimpleGraph V} {H : SimpleGraph W}
    {c c₀ : Copy H G} (h : c.toSubgraph = c₀.toSubgraph) :
    Set.range (c : W → V) = Set.range (c₀ : W → V) := by
  have hv := congrArg Subgraph.verts h
  simp only [Copy.toSubgraph, Subgraph.map_verts, Subgraph.verts_top, Set.image_univ,
    Copy.coe_toHom] at hv
  exact hv

private noncomputable def copyFiberEquivAut {G : SimpleGraph V} {H : SimpleGraph W}
    (c₀ : Copy H G) : {c : Copy H G // c.toSubgraph = c₀.toSubgraph} ≃ (H ≃g H) where
  toFun c :=
    let hverts := range_eq_of_toSubgraph_eq c.property
    let e := equivOfSameRange c₀.injective c.val.injective hverts
    have hce (w : W) : c₀ (e w) = c.val w :=
        equivOfSameRange_spec c₀.injective c.val.injective hverts w
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        have hadj_eq : ∀ u v, c.val.toSubgraph.Adj u v ↔ c₀.toSubgraph.Adj u v := fun u v ↦ by
          rw [c.property]
        constructor
        · intro hab
          have h1 : c₀.toSubgraph.Adj (c₀ (e a)) (c₀ (e b)) := ⟨e a, e b, hab, rfl, rfl⟩
          rw [hce a, hce b] at h1
          obtain ⟨x, y, hxy, hx, hy⟩ := (hadj_eq _ _).mpr h1
          exact c.val.injective hx ▸ c.val.injective hy ▸ hxy
        · intro hab
          have h1 : c₀.toSubgraph.Adj (c.val a) (c.val b) := (hadj_eq _ _).mp ⟨a, b, hab, rfl, rfl⟩
          rw [← hce a, ← hce b] at h1
          obtain ⟨x, y, hxy, hx, hy⟩ := h1
          exact c₀.injective hx ▸ c₀.injective hy ▸ hxy }
  invFun e := ⟨c₀.comp e.toCopy, copy_toSubgraph_comp_iso c₀ e⟩
  left_inv c := Subtype.ext <| Copy.ext fun w ↦
    equivOfSameRange_spec c₀.injective c.val.injective (range_eq_of_toSubgraph_eq c.property) w
  right_inv e := RelIso.ext fun w ↦ c₀.injective <| equivOfSameRange_spec c₀.injective
    (c₀.comp e.toCopy).injective (range_eq_of_toSubgraph_eq (copy_toSubgraph_comp_iso c₀ e)) w

private lemma card_mul_of_fiber_equiv {α β γ : Type*} [Finite β] [Finite α]
    (π : α → β) (hfib : ∀ b : β, Nat.card {a : α // π a = b} = Nat.card γ) :
    Nat.card β * Nat.card γ = Nat.card α := by
  classical
  have : Fintype β := Fintype.ofFinite β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-- **Orbit-stabilizer identity for unlabeled subgraph copies** (`Copy` form):
`G.copyCount H * Nat.card (H ≃g H) = Nat.card (Copy H G)`. -/
theorem copyCount_mul_card_aut_eq_card_copy [Fintype V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H * Nat.card (H ≃g H) = Nat.card (Copy H G) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let π : Copy H G → {S : G.Subgraph // Nonempty (H ≃g S.coe)} :=
    fun c ↦ ⟨c.toSubgraph, ⟨c.isoToSubgraph⟩⟩
  have hcc : Nat.card {S : G.Subgraph // Nonempty (H ≃g S.coe)} = G.copyCount H := by
    rw [copyCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← hcc]
  refine card_mul_of_fiber_equiv π fun S ↦ ?_
  obtain ⟨c₀, hc₀⟩ : S.val ∈ Set.range (Copy.toSubgraph (G := G) (H := H)) := by
    rw [Copy.range_toSubgraph]; exact S.property
  exact Nat.card_congr <| (Equiv.subtypeEquivRight fun _ ↦ by
    rw [Subtype.ext_iff]; exact ⟨fun h ↦ h.trans hc₀.symm, fun h ↦ h.trans hc₀⟩).trans
    (copyFiberEquivAut c₀)

/-- **Orbit-stabilizer identity for unlabeled subgraph copies** (`labelledCopyCount` form). -/
theorem copyCount_mul_card_aut [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H * Nat.card (H ≃g H) = G.labelledCopyCount H := by
  classical
  rw [copyCount_mul_card_aut_eq_card_copy, labelledCopyCount, Nat.card_eq_fintype_card]

/-- **Orbit-stabilizer identity for unlabeled subgraph copies** (embedding-subtype form). -/
theorem copyCount_mul_card_aut_eq_card_emb [Fintype V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H * Nat.card (H ≃g H) =
      Nat.card {f : W ↪ V // ∀ u v, H.Adj u v → G.Adj (f u) (f v)} := by
  rw [copyCount_mul_card_aut_eq_card_copy]
  exact Nat.card_congr
    { toFun := fun c ↦ ⟨c.toEmbedding, fun _ _ h ↦ c.toHom.map_rel h⟩
      invFun := fun f ↦ ⟨⟨f.val, fun {_ _} h ↦ f.property _ _ h⟩, f.val.injective⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- The **unlabeled induced-subgraph copy count** of `H` in `G`: the number of vertex subsets
`S : Set V` whose induced subgraph `G.induce S` is isomorphic to `H`. -/
noncomputable def inducedSubgraphCopyCount (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  Nat.card {S : Set V // Nonempty (H ≃g G.induce S)}

/-- Definitional unfolding of `SimpleGraph.inducedSubgraphCopyCount`. -/
theorem inducedSubgraphCopyCount_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.inducedSubgraphCopyCount H = Nat.card {S : Set V // Nonempty (H ≃g G.induce S)} := rfl

/-- On `[Fintype V]`, `G.inducedSubgraphCopyCount H` counts `Finset V` subsets inducing `H`. -/
theorem inducedSubgraphCopyCount_eq_card_finset [Fintype V] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidablePred fun S : Finset V ↦ Nonempty (H ≃g G.induce (S : Set V))] :
    G.inducedSubgraphCopyCount H =
      #(Finset.univ.filter fun S : Finset V ↦ Nonempty (H ≃g G.induce (S : Set V))) := by
  classical
  rw [inducedSubgraphCopyCount_def]
  let e : {S : Set V // Nonempty (H ≃g G.induce S)} ≃
      {S : Finset V // Nonempty (H ≃g G.induce (S : Set V))} :=
    { toFun := fun ⟨S, hS⟩ ↦ ⟨S.toFinset, by rw [Set.coe_toFinset]; exact hS⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨(S : Set V), hS⟩
      left_inv := fun ⟨S, _⟩ ↦ Subtype.ext (Set.coe_toFinset S)
      right_inv := fun ⟨S, _⟩ ↦ Subtype.ext (by ext x; simp) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Unlabeled induced copy count is invariant under simultaneous graph complementation. -/
@[simp, grind =] theorem inducedSubgraphCopyCount_compl (G : SimpleGraph V) (H : SimpleGraph W) :
    Gᶜ.inducedSubgraphCopyCount Hᶜ = G.inducedSubgraphCopyCount H := by
  rw [inducedSubgraphCopyCount_def, inducedSubgraphCopyCount_def]
  have hcompl (S : Set V) : (G.induce S)ᶜ = Gᶜ.induce S := by
    ext ⟨u, hu⟩ ⟨v, hv⟩; simp [compl_adj]
  refine Nat.card_congr
    { toFun := fun ⟨S, hS⟩ ↦ ⟨S, hS.map fun e ↦ by
        have e' := isoCompl e; rwa [compl_compl, ← hcompl S, compl_compl] at e'⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨S, hS.map fun e ↦ by
        have e' := isoCompl e; rwa [hcompl S] at e'⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Congruence of `inducedSubgraphCopyCount` in the host graph `G`. -/
theorem inducedSubgraphCopyCount_congr_left {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (H : SimpleGraph W) :
    G₁.inducedSubgraphCopyCount H = G₂.inducedSubgraphCopyCount H := by
  rw [inducedSubgraphCopyCount_def, inducedSubgraphCopyCount_def]
  let imgIso (S : Set V₁) : G₁.induce S ≃g G₂.induce (e '' S) :=
    { toEquiv := Equiv.Set.image e S e.injective, map_rel_iff' := fun {a b} ↦ e.map_rel_iff' }
  let imgIsoSymm (T : Set V₂) : G₂.induce T ≃g G₁.induce (e.symm '' T) :=
    { toEquiv := Equiv.Set.image e.symm T e.symm.injective
      map_rel_iff' := fun {a b} ↦ e.symm.map_rel_iff' }
  exact Nat.card_congr
    { toFun := fun ⟨S, hS⟩ ↦ ⟨e '' S, hS.map fun f ↦ f.trans (imgIso S)⟩
      invFun := fun ⟨T, hT⟩ ↦ ⟨e.symm '' T, hT.map fun f ↦ f.trans (imgIsoSymm T)⟩
      left_inv := fun ⟨S, _⟩ ↦ Subtype.ext (by ext x; simp)
      right_inv := fun ⟨T, _⟩ ↦ Subtype.ext (by ext y; simp) }

/-- Congruence of `inducedSubgraphCopyCount` in the pattern graph `H`. -/
theorem inducedSubgraphCopyCount_congr_right (G : SimpleGraph V) {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    G.inducedSubgraphCopyCount H₁ = G.inducedSubgraphCopyCount H₂ := by
  rw [inducedSubgraphCopyCount_def, inducedSubgraphCopyCount_def]
  exact Nat.card_congr
    { toFun := fun ⟨S, hS⟩ ↦ ⟨S, hS.map fun f ↦ e.symm.trans f⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨S, hS.map fun f ↦ e.trans f⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- On a finite host graph, `G.inducedSubgraphCopyCount H = 0 ↔ ¬ (H ⊴ G)`. -/
theorem inducedSubgraphCopyCount_eq_zero_iff [Finite V] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.inducedSubgraphCopyCount H = 0 ↔ ¬ (H ⊴ G) := by
  have : Finite {S : Set V // Nonempty (H ≃g G.induce S)} := Subtype.finite
  rw [inducedSubgraphCopyCount_def, Nat.card_eq_zero,
    or_iff_left (not_infinite_iff_finite.mpr inferInstance), isEmpty_subtype,
    isIndContained_iff_exists_iso_induce]
  push Not; exact Iff.rfl

/-- On a finite host graph, `0 < G.inducedSubgraphCopyCount H ↔ H ⊴ G`. -/
theorem inducedSubgraphCopyCount_pos_iff [Finite V] (G : SimpleGraph V) (H : SimpleGraph W) :
    0 < G.inducedSubgraphCopyCount H ↔ H ⊴ G := by
  rw [Nat.pos_iff_ne_zero, ne_eq, inducedSubgraphCopyCount_eq_zero_iff, not_not]

/-- The empty pattern has exactly one induced copy in every graph `G`. -/
@[simp] theorem inducedSubgraphCopyCount_of_isEmpty [IsEmpty W] (G : SimpleGraph V)
    (H : SimpleGraph W) : G.inducedSubgraphCopyCount H = 1 := by
  rw [inducedSubgraphCopyCount_def]
  have : Unique {S : Set V // Nonempty (H ≃g G.induce S)} :=
    { default := ⟨∅, ⟨{ toEquiv := Equiv.equivOfIsEmpty W (∅ : Set V)
                        map_rel_iff' := fun {a} ↦ isEmptyElim a }⟩⟩
      uniq := fun ⟨S, ⟨e⟩⟩ ↦ Subtype.ext <| Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦
        isEmptyElim (e.symm ⟨v, hv⟩) }
  exact Nat.card_unique

private lemma range_comp_iso_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (f₀ : H ↪g G) (e : H ≃g H) :
    Set.range ((f₀.comp e.toEmbedding : H ↪g G) : W → V) = Set.range (f₀ : W → V) := by
  ext v; simp only [Set.mem_range, RelEmbedding.coe_trans, comp_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨e.symm a, by simp [ha]⟩⟩

private noncomputable def embFiberEquivAut {G : SimpleGraph V} {H : SimpleGraph W}
    (f₀ : H ↪g G) :
    {f : H ↪g G // Set.range (f : W → V) = Set.range (f₀ : W → V)} ≃ (H ≃g H) where
  toFun f :=
    let e := equivOfSameRange f₀.injective f.val.injective f.property
    have hfe (w : W) : f₀ (e w) = f.val w :=
        equivOfSameRange_spec f₀.injective f.val.injective f.property w
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by rw [← f₀.map_adj_iff, hfe a, hfe b, f.val.map_adj_iff] }
  invFun e := ⟨f₀.comp e.toEmbedding, range_comp_iso_eq f₀ e⟩
  left_inv f := Subtype.ext <| RelEmbedding.ext fun w ↦
    equivOfSameRange_spec f₀.injective f.val.injective f.property w
  right_inv e := RelIso.ext fun w ↦ f₀.injective <| equivOfSameRange_spec f₀.injective
    (f₀.comp e.toEmbedding).injective (range_comp_iso_eq f₀ e) w

/-- **Orbit-stabilizer identity for unlabeled induced-subgraph copies**:
`G.inducedSubgraphCopyCount H * Nat.card (H ≃g H) = Nat.card (H ↪g G)`. -/
theorem inducedSubgraphCopyCount_mul_card_aut [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.inducedSubgraphCopyCount H * Nat.card (H ≃g H) = Nat.card (H ↪g G) := by
  classical
  have : Finite (H ↪g G) :=
    Finite.of_injective (fun f : H ↪g G ↦ (f : W → V)) DFunLike.coe_injective
  let π : (H ↪g G) → {S : Set V // Nonempty (H ≃g G.induce S)} :=
    fun f ↦ ⟨Set.range f, ⟨f.isoInduceRange⟩⟩
  rw [inducedSubgraphCopyCount_def]
  refine card_mul_of_fiber_equiv π fun S ↦ ?_
  obtain ⟨e₀⟩ := S.property
  let f₀ : H ↪g G := (Embedding.induce S.val).comp e₀.toEmbedding
  have hf₀ : Set.range (f₀ : W → V) = S.val := by
    ext v; exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ (e₀ w).property, fun hv ↦ ⟨e₀.symm ⟨v, hv⟩, by simp [f₀]⟩⟩
  exact Nat.card_congr <| (Equiv.subtypeEquivRight fun _ ↦ by
    rw [Subtype.ext_iff]; exact ⟨fun h ↦ h.trans hf₀.symm, fun h ↦ h.trans hf₀⟩).trans
    (embFiberEquivAut f₀)

/-- Unlabeled induced copies are bounded above by labeled induced embeddings. -/
theorem inducedSubgraphCopyCount_le_card_embedding [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.inducedSubgraphCopyCount H ≤ Nat.card (H ↪g G) := by
  have : Finite (H ≃g H) :=
    Finite.of_injective (fun e : H ≃g H ↦ (e : W → W)) DFunLike.coe_injective
  have hpos : 0 < Nat.card (H ≃g H) := Nat.card_pos_iff.mpr ⟨⟨Iso.refl⟩, inferInstance⟩
  rw [← inducedSubgraphCopyCount_mul_card_aut]; exact Nat.le_mul_of_pos_right _ hpos

/-- Every finite graph `G` has exactly one induced copy of itself: `Set.univ`. -/
@[simp] theorem inducedSubgraphCopyCount_self [Finite V] (G : SimpleGraph V) :
    G.inducedSubgraphCopyCount G = 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [inducedSubgraphCopyCount_def]
  have : Unique {S : Set V // Nonempty (G ≃g G.induce S)} :=
    { default := ⟨Set.univ, ⟨{ toEquiv := (Equiv.Set.univ V).symm
                               map_rel_iff' := fun {a b} ↦ Iff.rfl }⟩⟩
      uniq := fun ⟨S, ⟨e⟩⟩ ↦ by
        apply Subtype.ext; dsimp only
        have hcard : S.toFinset.card = Fintype.card V := by
          rw [Set.toFinset_card]; exact (Fintype.card_congr e.toEquiv).symm
        have huniv : S.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
        rw [← Set.coe_toFinset S, huniv, Finset.coe_univ] }
  exact Nat.card_unique

/-- For a complete pattern `⊤ : SimpleGraph W`, `G.inducedSubgraphCopyCount ⊤ = G.copyCount ⊤`. -/
theorem inducedSubgraphCopyCount_top [Fintype V] [Finite W] (G : SimpleGraph V) :
    G.inducedSubgraphCopyCount (⊤ : SimpleGraph W) = G.copyCount (⊤ : SimpleGraph W) := by
  have : Finite ((⊤ : SimpleGraph W) ≃g (⊤ : SimpleGraph W)) :=
    Finite.of_injective (fun e ↦ (e : W → W)) DFunLike.coe_injective
  have hpos : 0 < Nat.card ((⊤ : SimpleGraph W) ≃g (⊤ : SimpleGraph W)) :=
    Nat.card_pos_iff.mpr ⟨⟨Iso.refl⟩, inferInstance⟩
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [inducedSubgraphCopyCount_mul_card_aut, copyCount_mul_card_aut_eq_card_copy]
  exact Nat.card_congr
    { toFun := fun f ↦ f.toCopy, invFun := fun c ↦ c.topEmbedding
      left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl }

private lemma card_aut_top_fin_two :
    Nat.card ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) = 2 := by
  have he : ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) ≃ Equiv.Perm (Fin 2) :=
    { toFun := fun e ↦ e.toEquiv, invFun := fun σ ↦ ⟨σ, fun {a b} ↦ σ.injective.ne_iff⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide

/-- There are `3` unlabeled copies of `K_2` in `K_3`. -/
theorem copyCount_top_fin_two_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).copyCount (⊤ : SimpleGraph (Fin 2)) = 3 := by
  have hmul := copyCount_mul_card_aut (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))
  have hlab : (⊤ : SimpleGraph (Fin 3)).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) = 6 := by
    rw [← card_injective_hom_eq_labelledCopyCount, card_injective_hom_top]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  rw [card_aut_top_fin_two, hlab] at hmul; omega

/-- There are `3` unlabeled induced copies of `K_2` in `K_3`. -/
theorem inducedSubgraphCopyCount_top_fin_two_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).inducedSubgraphCopyCount (⊤ : SimpleGraph (Fin 2)) = 3 := by
  rw [inducedSubgraphCopyCount_top, copyCount_top_fin_two_top_fin_three]

/-- `K_3` contains `0` induced copies of `pathGraph 3`. -/
theorem inducedSubgraphCopyCount_pathGraph_three_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).inducedSubgraphCopyCount (pathGraph 3) = 0 := by
  rw [inducedSubgraphCopyCount_eq_zero_iff]; rintro ⟨f⟩
  exact (show ¬ (pathGraph 3).Adj 0 2 by decide)
    (f.map_rel_iff'.mp (f.injective.ne (show (0 : Fin 3) ≠ 2 by decide)))

/-- `pathGraph 3` contains `1` induced copy of itself. -/
theorem inducedSubgraphCopyCount_pathGraph_three_self :
    (pathGraph 3).inducedSubgraphCopyCount (pathGraph 3) = 1 :=
  inducedSubgraphCopyCount_self (pathGraph 3)

private lemma card_aut_pathGraph_three : Nat.card (pathGraph 3 ≃g pathGraph 3) = 2 := by
  have he : (pathGraph 3 ≃g pathGraph 3) ≃
      {σ : Equiv.Perm (Fin 3) //
        ∀ a b : Fin 3, (pathGraph 3).Adj (σ a) (σ b) ↔ (pathGraph 3).Adj a b} :=
    { toFun := fun e ↦ ⟨e.toEquiv, fun a b ↦ e.map_rel_iff'⟩
      invFun := fun σ ↦ ⟨σ.val, fun {a b} ↦ σ.property a b⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr he, Nat.card_eq_fintype_card]; decide

/-- Separation witness: `K_3` contains `3` non-induced copies of `pathGraph 3` (whereas
`inducedSubgraphCopyCount` is `0`). -/
theorem copyCount_pathGraph_three_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).copyCount (pathGraph 3) = 3 := by
  have hmul := copyCount_mul_card_aut (⊤ : SimpleGraph (Fin 3)) (pathGraph 3)
  have hlab : (⊤ : SimpleGraph (Fin 3)).labelledCopyCount (pathGraph 3) = 6 := by
    rw [← card_injective_hom_eq_labelledCopyCount, card_injective_hom_top]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  rw [card_aut_pathGraph_three, hlab] at hmul; omega

end CopyCounts

end SimpleGraph
