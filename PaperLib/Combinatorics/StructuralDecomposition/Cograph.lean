module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import TauCeti.Combinatorics.SimpleGraph.Maps

import Mathlib.Basic.Finite.Sum

/-!
# Cographs (`P₄`-Free Graphs), Seinsche's Theorem, and Cotree Perfection

This module develops the structural theory of complement-reducible simple graphs (*cographs*, or
`P₄`-free graphs), their universe-polymorphic inductive generation from subsingleton graphs by
disjoint sums and complete joins (*cotrees*), Seinsche's disconnectedness dichotomy, non-primality
of cographs on at least three vertices, exact clique-number and chromatic-number formulas for
disjoint sums and complete joins, and Berge perfection of cographs on canonical `SimpleGraph`
carriers across arbitrary and finite vertex types:

1. **Cographs and cotree generation (`def:sd_cograph`)**:
   - `SimpleGraph.IsCograph`: exclusion of induced `pathGraph 4` embeddings `pathGraph 4 ↪g G` on
     arbitrary vertex types `V : Type*`, with `isCograph_iff_forall_four` and decidability on
     finite vertex types.
   - `SimpleGraph.IsCotree`: universe-polymorphic inductive predicate generating
     complement-reducible simple graphs from subsingleton vertex types under disjoint sums
     `G ⊕g H`, complete joins `G.join H`, and graph isomorphisms `G ≃g H`, together with
     complementation closure (`SimpleGraph.IsCotree.compl`, `SimpleGraph.isCotree_compl`),
     and clopen / complete-bipartite induced decomposition isomorphisms
     (`SimpleGraph.induceComplSumIso`, `SimpleGraph.induceComplJoinIso`).
2. **Hereditary, self-complementary, modular-quotient, sum, and join closure
   (`prop:sd_cograph_closure`)**:
   - Base instances (`isCograph_bot`, `isCograph_top`, `isCograph_of_subsingleton`,
     `isCograph_of_ncard_le_three`), hereditary pullback (`Embedding.isCograph`,
     `IsCograph.induce`, `Iso.isCograph_iff`), modular quotient preservation
     (`IsModularPartition.isCograph_modularQuotient`), self-complementarity (`IsCograph.compl`,
     `isCograph_compl`), and exact characterizations of disjoint sums (`isCograph_sum_iff`) and
     complete joins (`isCograph_join_iff`).
3. **Seinsche's theorem, cotree equivalence, and Berge perfection
   (`thm:sd_seinsche_cotree_perfection`)**:
   - Complement connectivity dichotomy (`preconnected_or_preconnected_compl`,
     `connected_compl_of_not_connected`), Seinsche's disconnectedness theorem
     (`IsCograph.not_connected_or_not_connected_compl`), and non-primality of cographs on `≥ 3`
     vertices (`IsCograph.not_isPrimeGraph_of_three_le`).
   - Exact equivalence of `IsCograph`, hereditary disconnectedness of `G.induce S` or
     `(G.induce S)ᶜ` on nontrivial vertex subsets, and `IsCotree` on finite vertex types
     (`IsCotree.isCograph`, `IsCograph.isCotree`, `isCograph_iff_isCotree`,
     `isCograph_iff_forall_induce_not_connected_or_compl`, `tfae_isCograph`).
   - Exact sum and join formulas for clique numbers and chromatic numbers (`cliqueNum_sum`,
     `cliqueNum_join`, `chromaticNumber_join`), finite equality
     `IsCograph.chromaticNumber_eq_cliqueNum`, unconditional Berge perfection
     `IsCograph.isPerfect` on arbitrary vertex types `V : Type*`, and concrete `[Nontrivial]`
     separation witnesses (`isCograph_cycleGraph_four`, `not_isCograph_pathGraph_four`,
     `not_isCograph_cycleGraph_five`).

## Main declarations

* `SimpleGraph.IsCograph`, `SimpleGraph.IsCotree`, `SimpleGraph.isCotree_compl`
* `SimpleGraph.induceComplSumIso`, `SimpleGraph.induceComplJoinIso`
* `SimpleGraph.isCograph_bot`, `SimpleGraph.isCograph_top`,
  `SimpleGraph.isCograph_of_ncard_le_three`, `SimpleGraph.Embedding.isCograph`,
  `SimpleGraph.IsModularPartition.isCograph_modularQuotient`, `SimpleGraph.isCograph_compl`,
  `SimpleGraph.isCograph_sum_iff`, `SimpleGraph.isCograph_join_iff`
* `SimpleGraph.preconnected_or_preconnected_compl`,
  `SimpleGraph.IsCograph.not_connected_or_not_connected_compl`,
  `SimpleGraph.IsCograph.not_isPrimeGraph_of_three_le`
* `SimpleGraph.IsCotree.isCograph`, `SimpleGraph.IsCograph.isCotree`,
  `SimpleGraph.isCograph_iff_isCotree`,
  `SimpleGraph.isCograph_iff_forall_induce_not_connected_or_compl`,
  `SimpleGraph.tfae_isCograph`
* `SimpleGraph.cliqueNum_sum`, `SimpleGraph.cliqueNum_join`, `SimpleGraph.chromaticNumber_join`,
  `SimpleGraph.IsCograph.chromaticNumber_eq_cliqueNum`, `SimpleGraph.IsCograph.isPerfect`
* `SimpleGraph.isCograph_cycleGraph_four`, `SimpleGraph.not_isCograph_pathGraph_four`,
  `SimpleGraph.not_isCograph_cycleGraph_five`

## Source correspondence

* `def:sd_cograph`: `SimpleGraph.IsCograph`, `SimpleGraph.isCograph_def`,
  `SimpleGraph.isCograph_iff`, `SimpleGraph.not_isCograph_iff`,
  `SimpleGraph.isCograph_iff_forall_four`, `SimpleGraph.instDecidableIsCograph`,
  `SimpleGraph.IsCotree`, `SimpleGraph.IsCotree.compl`,
  `SimpleGraph.isCotree_compl`, `SimpleGraph.Iso.isCotree_iff`,
  `SimpleGraph.isCotree_bot_of_subsingleton`, `SimpleGraph.isCotree_top_of_subsingleton`.
* `prop:sd_cograph_closure`: `SimpleGraph.isCograph_bot`, `SimpleGraph.isCograph_top`,
  `SimpleGraph.isCograph_of_subsingleton`, `SimpleGraph.isCograph_of_ncard_le_three`,
  `SimpleGraph.Embedding.isCograph`, `SimpleGraph.IsCograph.induce`,
  `SimpleGraph.Iso.isCograph_iff`, `SimpleGraph.IsModularPartition.isCograph_modularQuotient`,
  `SimpleGraph.IsCograph.compl`, `SimpleGraph.isCograph_compl`,
  `SimpleGraph.IsCograph.sum`, `SimpleGraph.isCograph_sum_iff`,
  `SimpleGraph.IsCograph.join`, `SimpleGraph.isCograph_join_iff`.
* `thm:sd_seinsche_cotree_perfection`: `SimpleGraph.preconnected_or_preconnected_compl`,
  `SimpleGraph.connected_compl_of_not_connected`, `SimpleGraph.induceComplSumIso`,
  `SimpleGraph.induceComplJoinIso`,
  `SimpleGraph.IsCograph.not_preconnected_or_not_preconnected_compl`,
  `SimpleGraph.IsCograph.not_connected_or_not_connected_compl`,
  `SimpleGraph.IsCograph.not_isPrimeGraph_of_three_le`, `SimpleGraph.IsCotree.isCograph`,
  `SimpleGraph.IsCograph.isCotree`, `SimpleGraph.isCograph_iff_isCotree`,
  `SimpleGraph.isCograph_iff_forall_induce_not_connected_or_compl`,
  `SimpleGraph.tfae_isCograph`, `SimpleGraph.cliqueNum_sum`, `SimpleGraph.cliqueNum_join`,
  `SimpleGraph.Colorable.join`, `SimpleGraph.chromaticNumber_join`,
  `SimpleGraph.IsCograph.chromaticNumber_eq_cliqueNum`, `SimpleGraph.IsCograph.isPerfect`,
  `SimpleGraph.isCograph_cycleGraph_four`, `SimpleGraph.not_isCograph_pathGraph_four`,
  `SimpleGraph.not_isCograph_cycleGraph_five`.

## References

* Neeldhara Misra, I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings*,
  arXiv:1708.03853 (2017) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function

universe u

namespace SimpleGraph

/-! ### Cographs (`P₄`-free graphs) and complement-reducible cotree generation -/

section Definitions

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G : SimpleGraph V` is a *cograph* (or `P₄`-free graph) if `pathGraph 4` does
not embed into `G` as an induced subgraph (`IsEmpty (pathGraph 4 ↪g G)`). -/
def IsCograph (G : SimpleGraph V) : Prop :=
  IsEmpty (pathGraph 4 ↪g G)

/-- Definitional expansion of `SimpleGraph.IsCograph`. -/
lemma isCograph_def (G : SimpleGraph V) : G.IsCograph = IsEmpty (pathGraph 4 ↪g G) := rfl

-- `@[simp]` omitted on `isCograph_iff` so `@[simp]` lemmas on `⊥`, `⊤`, `ᶜ`, and sums/joins
-- remain in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsCograph`. -/
@[grind =]
theorem isCograph_iff : G.IsCograph ↔ IsEmpty (pathGraph 4 ↪g G) := Iff.rfl

/-- A simple graph fails to be a cograph if and only if `pathGraph 4` embeds into it as an induced
subgraph. -/
theorem not_isCograph_iff : ¬ G.IsCograph ↔ Nonempty (pathGraph 4 ↪g G) :=
  isCograph_iff.not.trans not_isEmpty_iff

private def pathGraphFourEmbeddingOfVertices {v₀ v₁ v₂ v₃ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃) (h13 : ¬ G.Adj v₁ v₃)
    (hne02 : v₀ ≠ v₂) (hne03 : v₀ ≠ v₃) (hne13 : v₁ ≠ v₃) : pathGraph 4 ↪g G :=
  let f : Fin 4 → V := fun | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  have hf_inj : Injective f := fun i j hij ↦ by
    by_contra hne
    have hne01 := h01.ne; have hne12 := h12.ne; have hne23 := h23.ne
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    all_goals first | exact hne rfl | exact hne01 hij | exact hne01 hij.symm |
      exact hne12 hij | exact hne12 hij.symm | exact hne23 hij | exact hne23 hij.symm |
      exact hne02 hij | exact hne02 hij.symm | exact hne03 hij | exact hne03 hij.symm |
      exact hne13 hij | exact hne13 hij.symm
  have hrel (i j : Fin 4) : G.Adj (f i) (f j) ↔ (pathGraph 4).Adj i j := by
    have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm
    have hn20 : ¬ G.Adj v₂ v₀ := fun h ↦ h02 h.symm
    have hn30 : ¬ G.Adj v₃ v₀ := fun h ↦ h03 h.symm
    have hn31 : ¬ G.Adj v₃ v₁ := fun h ↦ h13 h.symm
    fin_cases i <;> fin_cases j <;> dsimp [f]
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h01⟩
    · exact ⟨fun h ↦ (h02 h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (h03 h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h10⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h12⟩
    · exact ⟨fun h ↦ (h13 h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (hn20 h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h21⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h23⟩
    · exact ⟨fun h ↦ (hn30 h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (hn31 h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h32⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
  { toFun := f, inj' := hf_inj, map_rel_iff' := fun {i j} ↦ hrel i j }

/-- Explicit `4`-vertex universal characterization of `SimpleGraph.IsCograph`: `G` is a cograph if
and only if no four vertices `a, b, c, d : V` satisfy `G.Adj a b`, `G.Adj b c`, `G.Adj c d`,
`¬ G.Adj a c`, `¬ G.Adj a d`, and `¬ G.Adj b d`. -/
theorem isCograph_iff_forall_four :
    G.IsCograph ↔ ∀ a b c d : V,
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) := by
  refine ⟨fun hG a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩ ↦ ?_,
    fun h ↦ ⟨fun e ↦ ?_⟩⟩
  · have hne_ac : a ≠ c := by rintro rfl; exact hnad hcd
    have hne_ad : a ≠ d := by rintro rfl; exact hnac hcd.symm
    have hne_bd : b ≠ d := by rintro rfl; exact hnad hab
    exact hG.false (pathGraphFourEmbeddingOfVertices hab hbc hcd hnac hnad hnbd
      hne_ac hne_ad hne_bd)
  · exact h (e 0) (e 1) (e 2) (e 3)
      ⟨e.map_adj_iff.mpr (by decide), e.map_adj_iff.mpr (by decide),
       e.map_adj_iff.mpr (by decide), mt e.map_adj_iff.mp (by decide),
       mt e.map_adj_iff.mp (by decide), mt e.map_adj_iff.mp (by decide)⟩

/-- Decidability of `SimpleGraph.IsCograph` on finite vertex types with decidable adjacency. -/
instance instDecidableIsCograph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Decidable G.IsCograph :=
  decidable_of_iff' _ isCograph_iff_forall_four

end Definitions

section CotreeDefs

/-- Universe-polymorphic inductive predicate generating *cotree-generated* (complement-reducible)
simple graphs in `Type u`: the smallest isomorphism-closed class of simple graphs in `Type u`
containing all graphs on subsingleton vertex types and closed under disjoint sums `G ⊕g H` and
complete joins `G.join H`. -/
inductive IsCotree : ∀ {V : Type u}, SimpleGraph V → Prop
  | of_subsingleton {V : Type u} [Subsingleton V] (G : SimpleGraph V) : IsCotree G
  | sum {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} :
      IsCotree G → IsCotree H → IsCotree (G ⊕g H)
  | join {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} :
      IsCotree G → IsCotree H → IsCotree (G.join H)
  | of_iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
      IsCotree G → IsCotree H

/-- Every edgeless graph on a subsingleton vertex type is cotree-generated. -/
@[simp]
theorem isCotree_bot_of_subsingleton {V : Type u} [Subsingleton V] :
    (⊥ : SimpleGraph V).IsCotree := .of_subsingleton ⊥

/-- Every complete graph on a subsingleton vertex type is cotree-generated. -/
@[simp]
theorem isCotree_top_of_subsingleton {V : Type u} [Subsingleton V] :
    (⊤ : SimpleGraph V).IsCotree := .of_subsingleton ⊤

/-- Graph isomorphisms within the same universe preserve and reflect cotree generation. -/
theorem Iso.isCotree_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsCotree ↔ H.IsCotree := ⟨.of_iso e, .of_iso e.symm⟩

/-- Cotree generation is closed under graph complementation, swapping disjoint sums and complete
joins by De Morgan duality. -/
theorem IsCotree.compl {V : Type u} {G : SimpleGraph V} (h : G.IsCotree) : Gᶜ.IsCotree := by
  induction h with
  | of_subsingleton G => exact .of_subsingleton Gᶜ
  | sum _ _ ihG ihH => rw [compl_sum_eq_join_compl]; exact .join ihG ihH
  | join _ _ ihG ihH => rw [compl_join_eq_sum_compl]; exact .sum ihG ihH
  | of_iso e _ ih => exact .of_iso e.compl ih

/-- A graph's complement `Gᶜ` is cotree-generated if and only if `G` is cotree-generated. -/
@[simp]
theorem isCotree_compl {V : Type u} {G : SimpleGraph V} : Gᶜ.IsCotree ↔ G.IsCotree :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsCotree.compl⟩

end CotreeDefs

/-! ### Hereditary, self-complementary, modular-quotient, sum, and join closure -/

section Closure

variable {I V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every edgeless graph `⊥` is a cograph. -/
@[simp]
theorem isCograph_bot : (⊥ : SimpleGraph V).IsCograph :=
  ⟨fun f ↦ f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 0 1)⟩

/-- Every complete graph `⊤` is a cograph. -/
@[simp]
theorem isCograph_top : (⊤ : SimpleGraph V).IsCograph :=
  ⟨fun f ↦ absurd
    (f.map_adj_iff.mp ((top_adj _ _).mpr (f.injective.ne (by decide : (0 : Fin 4) ≠ 2))))
    (by decide)⟩

/-- Every simple graph on a subsingleton vertex type is a cograph. -/
theorem isCograph_of_subsingleton [Subsingleton V] : G.IsCograph :=
  ⟨fun f ↦ absurd (f.injective (Subsingleton.elim (f 0) (f 1))) (by decide)⟩

/-- Every simple graph on a finite vertex type of cardinality at most `3` is a cograph. -/
theorem isCograph_of_ncard_le_three [Finite V] (h : Nat.card V ≤ 3) : G.IsCograph := by
  refine ⟨fun f ↦ ?_⟩
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : 4 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]; simpa using Fintype.card_le_of_injective f f.injective
  omega

/-- Pulling back along an induced graph embedding `f : G ↪g H` preserves the cograph property. -/
theorem Embedding.isCograph (f : G ↪g H) (hH : H.IsCograph) : G.IsCograph :=
  ⟨fun e ↦ hH.false (f.comp e)⟩

/-- Hereditary closure of cographs: every induced subgraph `G.induce S` of a cograph `G` is a
cograph. -/
theorem IsCograph.induce (hG : G.IsCograph) (S : Set V) : (G.induce S).IsCograph :=
  (Embedding.induce S).isCograph hG

/-- Graph isomorphisms preserve and reflect the cograph property. -/
theorem Iso.isCograph_iff (e : G ≃g H) : G.IsCograph ↔ H.IsCograph :=
  ⟨e.symm.toEmbedding.isCograph, e.toEmbedding.isCograph⟩

/-- Every modular quotient `G.modularQuotient P` of a cograph `G` by a modular partition `P` is a
cograph. -/
theorem IsModularPartition.isCograph_modularQuotient {P : I → Set V} (hP : G.IsModularPartition P)
    (hG : G.IsCograph) : (G.modularQuotient P).IsCograph := by
  obtain ⟨emb⟩ := hP.nonempty_quotient_embedding; exact emb.isCograph hG

/-- Complementation preserves cographs, using self-complementarity `pathGraphFourComplIso` of
`pathGraph 4`. -/
theorem IsCograph.compl (hG : G.IsCograph) : Gᶜ.IsCograph := by
  refine ⟨fun e ↦ ?_⟩
  have e' : (pathGraph 4)ᶜ ↪g G := compl_compl G ▸ Embedding.complEquiv e
  exact hG.false (e'.comp pathGraphFourComplIso.toEmbedding)

/-- A simple graph's complement `Gᶜ` is a cograph if and only if `G` is a cograph. -/
@[simp]
theorem isCograph_compl : Gᶜ.IsCograph ↔ G.IsCograph :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsCograph.compl⟩

private lemma exists_inl_of_reachable_sum {u : V} {z : V ⊕ W}
    (hr : (G ⊕g H).Reachable (.inl u) z) : ∃ v : V, z = .inl v :=
  match z, hr with
  | .inl v, _ => ⟨v, rfl⟩
  | .inr w, hr => (not_reachable_sum_inl_inr u w hr).elim

private lemma exists_inr_of_reachable_sum {w : W} {z : V ⊕ W}
    (hr : (G ⊕g H).Reachable (.inr w) z) : ∃ w' : W, z = .inr w' :=
  match z, hr with
  | .inl v, hr => (not_reachable_sum_inl_inr v w hr.symm).elim
  | .inr w', _ => ⟨w', rfl⟩

/-- The disjoint sum `G ⊕g H` of two cographs is a cograph. -/
theorem IsCograph.sum (hG : G.IsCograph) (hH : H.IsCograph) : (G ⊕g H).IsCograph := by
  refine ⟨fun e ↦ ?_⟩
  rcases h0 : e 0 with u₀ | w₀
  · have hleft : ∀ i : Fin 4, ∃ v : V, e i = .inl v := fun i ↦
      exists_inl_of_reachable_sum (h0 ▸ (preconnected_pathGraph 4 0 i).map e.toHom)
    choose g hg using hleft
    refine hG.false ⟨⟨g, fun i j hij ↦ e.injective ?_⟩, fun {i j} ↦ ?_⟩
    · rw [hg i, hg j, hij]
    · change G.Adj (g i) (g j) ↔ (pathGraph 4).Adj i j
      rw [← sum_adj_inl (G := G) (H := H), ← hg i, ← hg j, e.map_adj_iff]
  · have hright : ∀ i : Fin 4, ∃ w : W, e i = .inr w := fun i ↦
      exists_inr_of_reachable_sum (h0 ▸ (preconnected_pathGraph 4 0 i).map e.toHom)
    choose g hg using hright
    refine hH.false ⟨⟨g, fun i j hij ↦ e.injective ?_⟩, fun {i j} ↦ ?_⟩
    · rw [hg i, hg j, hij]
    · change H.Adj (g i) (g j) ↔ (pathGraph 4).Adj i j
      rw [← sum_adj_inr (G := G) (H := H), ← hg i, ← hg j, e.map_adj_iff]

/-- A disjoint sum `G ⊕g H` is a cograph if and only if both `G` and `H` are cographs. -/
@[simp]
theorem isCograph_sum_iff : (G ⊕g H).IsCograph ↔ G.IsCograph ∧ H.IsCograph :=
  ⟨fun h ↦ ⟨Embedding.sumInl.isCograph h, Embedding.sumInr.isCograph h⟩,
    fun ⟨hG, hH⟩ ↦ hG.sum hH⟩

/-- The complete join `G.join H` of two cographs is a cograph. -/
theorem IsCograph.join (hG : G.IsCograph) (hH : H.IsCograph) : (G.join H).IsCograph := by
  rw [← isCograph_compl, compl_join_eq_sum_compl]; exact hG.compl.sum hH.compl

/-- A complete join `G.join H` is a cograph if and only if both `G` and `H` are cographs. -/
@[simp]
theorem isCograph_join_iff : (G.join H).IsCograph ↔ G.IsCograph ∧ H.IsCograph := by
  rw [← isCograph_compl, compl_join_eq_sum_compl, isCograph_sum_iff, isCograph_compl,
    isCograph_compl]

end Closure

/-! ### Complement connectivity dichotomy, Seinsche's theorem, and cotree equivalence -/

section SeinscheAndCotree

/-- Complement connectivity dichotomy: for every simple graph `G` on an arbitrary vertex type `V`,
at least one of `G` and `Gᶜ` is preconnected. -/
theorem preconnected_or_preconnected_compl {V : Type*} (G : SimpleGraph V) :
    G.Preconnected ∨ Gᶜ.Preconnected :=
  G.connected_or_preconnected_compl.imp_left Connected.preconnected

/-- On any nonempty vertex type `V`, if `G` is not connected then its complement `Gᶜ` is
connected. -/
theorem connected_compl_of_not_connected {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (h : ¬ G.Connected) : Gᶜ.Connected :=
  G.connected_or_connected_compl.resolve_left h

/-- When no edge of `G` crosses between `A : Set V` and `Aᶜ`, `Equiv.Set.sumCompl A` upgrades to a
graph isomorphism `(G.induce A) ⊕g (G.induce Aᶜ) ≃g G`. -/
noncomputable def induceComplSumIso {V : Type u} (G : SimpleGraph V) (A : Set V)
    (hno : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → ¬ G.Adj u v) :
    (G.induce A) ⊕g (G.induce Aᶜ) ≃g G where
  toEquiv := by classical exact Equiv.Set.sumCompl A
  map_rel_iff' {x y} := by
    classical
    rcases x with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases y with ⟨v, hv⟩ | ⟨v, hv⟩
    · simp
    · simp [hno hu hv]
    · have hvu : ¬ G.Adj u v := fun h ↦ hno hv hu h.symm
      simp [hvu]
    · simp

@[simp] theorem induceComplSumIso_apply_inl {V : Type u} (G : SimpleGraph V) (A : Set V)
    (hno : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → ¬ G.Adj u v) (u : A) :
    induceComplSumIso G A hno (.inl u) = u.val := by
  classical change Equiv.Set.sumCompl A (.inl u) = u.val; simp

@[simp] theorem induceComplSumIso_apply_inr {V : Type u} (G : SimpleGraph V) (A : Set V)
    (hno : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → ¬ G.Adj u v) (u : ↥Aᶜ) :
    induceComplSumIso G A hno (.inr u) = u.val := by
  classical change Equiv.Set.sumCompl A (.inr u) = u.val; simp

@[simp] theorem induceComplSumIso_symm_apply_of_mem {V : Type u} (G : SimpleGraph V) (A : Set V)
    (hno : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → ¬ G.Adj u v) {u : V} (hu : u ∈ A) :
    (induceComplSumIso G A hno).symm u = .inl ⟨u, hu⟩ := by
  classical exact Equiv.Set.sumCompl_symm_apply_of_mem hu

@[simp] theorem induceComplSumIso_symm_apply_of_notMem {V : Type u} (G : SimpleGraph V) (A : Set V)
    (hno : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → ¬ G.Adj u v) {u : V} (hu : u ∉ A) :
    (induceComplSumIso G A hno).symm u = .inr ⟨u, hu⟩ := by
  classical exact Equiv.Set.sumCompl_symm_apply_of_notMem hu

/-- When every vertex in `A : Set V` is adjacent in `G` to every vertex in `Aᶜ`,
`Equiv.Set.sumCompl A` upgrades to a graph isomorphism
`(G.induce A).join (G.induce Aᶜ) ≃g G`. -/
noncomputable def induceComplJoinIso {V : Type u} (G : SimpleGraph V) (A : Set V)
    (hall : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → G.Adj u v) :
    (G.induce A).join (G.induce Aᶜ) ≃g G where
  toEquiv := by classical exact Equiv.Set.sumCompl A
  map_rel_iff' {x y} := by
    classical
    rcases x with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases y with ⟨v, hv⟩ | ⟨v, hv⟩
    · simp
    · simp [hall hu hv]
    · simp [(hall hv hu).symm]
    · simp

@[simp] theorem induceComplJoinIso_apply_inl {V : Type u} (G : SimpleGraph V) (A : Set V)
    (hall : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → G.Adj u v) (u : A) :
    induceComplJoinIso G A hall (.inl u) = u.val := by
  classical change Equiv.Set.sumCompl A (.inl u) = u.val; simp

@[simp] theorem induceComplJoinIso_apply_inr {V : Type u} (G : SimpleGraph V) (A : Set V)
    (hall : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → G.Adj u v) (u : ↥Aᶜ) :
    induceComplJoinIso G A hall (.inr u) = u.val := by
  classical change Equiv.Set.sumCompl A (.inr u) = u.val; simp

@[simp] theorem induceComplJoinIso_symm_apply_of_mem {V : Type u} (G : SimpleGraph V) (A : Set V)
    (hall : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → G.Adj u v) {u : V} (hu : u ∈ A) :
    (induceComplJoinIso G A hall).symm u = .inl ⟨u, hu⟩ := by
  classical exact Equiv.Set.sumCompl_symm_apply_of_mem hu

@[simp] theorem induceComplJoinIso_symm_apply_of_notMem {V : Type u} (G : SimpleGraph V) (A : Set V)
    (hall : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → G.Adj u v) {u : V} (hu : u ∉ A) :
    (induceComplJoinIso G A hall).symm u = .inr ⟨u, hu⟩ := by
  classical exact Equiv.Set.sumCompl_symm_apply_of_notMem hu

private lemma exists_clopen_of_not_preconnected {W : Type*} {G : SimpleGraph W}
    (h : ¬ G.Preconnected) :
    ∃ A : Set W, A.Nonempty ∧ Aᶜ.Nonempty ∧
      ∀ ⦃u v : W⦄, u ∈ A → v ∉ A → ¬ G.Adj u v := by
  simp only [Preconnected, not_forall] at h
  obtain ⟨u₀, v₀, hnr⟩ := h
  exact ⟨{w | G.Reachable u₀ w}, ⟨u₀, Reachable.rfl⟩, ⟨v₀, hnr⟩,
    fun _ _ hu hv hadj ↦ hv (hu.trans hadj.reachable)⟩

private lemma exists_adj_of_clopen_in_compl_singleton {W : Type*} {G : SimpleGraph W} {v₀ : W}
    (T : Set ({v₀}ᶜ : Set W)) (hTne : T.Nonempty)
    (hnoT : ∀ ⦃x y : ({v₀}ᶜ : Set W)⦄, x ∈ T → y ∉ T → ¬ G.Adj x.val y.val)
    (hconn : G.Preconnected) :
    ∃ a : ({v₀}ᶜ : Set W), a ∈ T ∧ G.Adj a.val v₀ := by
  obtain ⟨a₀, ha₀⟩ := hTne
  obtain ⟨p⟩ := hconn a₀.val v₀
  have hv₀_not : v₀ ∉ Subtype.val '' T := by rintro ⟨⟨x, hx⟩, -, hxv⟩; exact hx hxv
  obtain ⟨d, -, ⟨a, haT, ha_eq⟩, hd_snd⟩ :=
    p.exists_boundary_dart (Subtype.val '' T) ⟨a₀, ha₀, rfl⟩ hv₀_not
  by_cases hdv : d.snd = v₀
  · exact ⟨a, haT, ha_eq ▸ hdv ▸ d.adj⟩
  · have hb_not : (⟨d.snd, hdv⟩ : ({v₀}ᶜ : Set W)) ∉ T :=
      fun hm ↦ hd_snd ⟨⟨d.snd, hdv⟩, hm, rfl⟩
    exact (hnoT haT hb_not (ha_eq ▸ d.adj)).elim

/-- Core step in Seinsche's proof: if `G` and `Gᶜ` are both preconnected on `[Nontrivial W]` while
deleting a vertex `v₀` disconnects `G.induce {v₀}ᶜ`, then `pathGraph 4` embeds into `G`. -/
private lemma false_of_induce_compl_singleton_not_preconnected {W : Type*} [Nontrivial W]
    {G : SimpleGraph W} (hG : G.IsCograph) (v₀ : W)
    (hUdisc : ¬ (G.induce ({v₀}ᶜ : Set W)).Preconnected)
    (hconn : G.Preconnected) (hconnC : Gᶜ.Preconnected) : False := by
  let U : Set W := {v₀}ᶜ
  obtain ⟨u₁, hu₁⟩ := exists_ne v₀
  obtain ⟨z, hzv⟩ := (hconnC v₀ u₁).nonempty_neighborSet_left hu₁.symm
  let w : U := ⟨z, hzv.1.symm⟩
  let A : Set U := {x : U | (G.induce U).Reachable w x}
  have hex_out : ∃ b₀ : U, b₀ ∉ A := by
    by_contra! hall; exact hUdisc fun x y ↦ (hall x).symm.trans (hall y)
  obtain ⟨b₀, hb₀_out⟩ := hex_out
  have hno_cross : ∀ ⦃x y : U⦄, x ∈ A → y ∉ A → ¬ G.Adj x.val y.val :=
    fun x y hx hy hadj ↦ hy (hx.trans (Adj.reachable hadj))
  obtain ⟨a₀, ha₀_in, ha₀v⟩ :=
    exists_adj_of_clopen_in_compl_singleton A ⟨w, Reachable.rfl⟩ hno_cross hconn
  obtain ⟨b, hb_out, hbv⟩ := exists_adj_of_clopen_in_compl_singleton Aᶜ ⟨b₀, hb₀_out⟩
    (fun x y hx hy hadj ↦ hno_cross (not_not.mp hy) hx hadj.symm) hconn
  obtain ⟨q⟩ := ha₀_in
  let Nv : Set U := {x : U | ¬ G.Adj v₀ x.val}
  obtain ⟨d, hd_mem, hd_fst, hd_snd⟩ :=
    q.exists_boundary_dart Nv hzv.2 (fun h ↦ h ha₀v.symm)
  have ha₂A : d.fst ∈ A := q.reachable_of_mem_support q.start_mem_support
    (q.dart_fst_mem_support_of_mem_darts hd_mem)
  have ha₁A : d.snd ∈ A := ha₂A.trans (Adj.reachable d.adj)
  have hadj_a₁v : G.Adj d.snd.val v₀ := by by_contra hnot; exact hd_snd (fun h ↦ hnot h.symm)
  exact (isCograph_iff_forall_four.mp hG) d.fst.val d.snd.val v₀ b.val
    ⟨d.adj, hadj_a₁v, hbv.symm, fun h ↦ hd_fst h.symm, hno_cross ha₂A hb_out,
     hno_cross ha₁A hb_out⟩

private lemma seinsche_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W], Fintype.card W = n → [Nontrivial W] →
      ∀ {G : SimpleGraph W}, G.IsCograph → ¬ G.Preconnected ∨ ¬ Gᶜ.Preconnected := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ hcard _ G hG
    classical
    obtain ⟨v₀⟩ : Nonempty W := inferInstance
    let U : Set W := {v₀}ᶜ
    by_cases hUnontriv : Nontrivial U
    · have hUcard : Fintype.card U < n := by
        subst hcard
        refine Fintype.card_lt_of_injective_of_notMem (Subtype.val : U → W)
          Subtype.coe_injective (b := v₀) ?_
        rintro ⟨⟨_, hx⟩, hxv⟩; exact hx hxv
      have hind := @ih (Fintype.card U) hUcard U _ rfl hUnontriv (G.induce U) (hG.induce U)
      by_contra! hboth
      rcases hind with h1 | h2
      · exact false_of_induce_compl_singleton_not_preconnected hG v₀ h1 hboth.1 hboth.2
      · rw [← induce_compl] at h2
        have hconnCC : Gᶜᶜ.Preconnected := by rw [compl_compl]; exact hboth.1
        exact false_of_induce_compl_singleton_not_preconnected hG.compl v₀ h2 hboth.2 hconnCC
    · obtain ⟨w₀, hw₀⟩ := exists_ne v₀
      have honly : ∀ z : W, z ≠ v₀ → z = w₀ := fun z hz ↦
        congrArg Subtype.val
          ((not_nontrivial_iff_subsingleton.mp hUnontriv).elim ⟨z, hz⟩ ⟨w₀, hw₀⟩)
      by_cases hadj : G.Adj v₀ w₀
      · right; intro hc
        obtain ⟨z, hzv⟩ := (hc v₀ w₀).nonempty_neighborSet_left hw₀.symm
        rw [honly z hzv.1.symm] at hzv; exact hzv.2 hadj
      · left; intro hc
        obtain ⟨z, hzv⟩ := (hc v₀ w₀).nonempty_neighborSet_left hw₀.symm
        have hzv' : G.Adj v₀ z := hzv
        rw [honly z hzv'.ne.symm] at hzv'; exact hadj hzv'

/-- Preconnectedness form of **Seinsche's Theorem**: on a finite nontrivial vertex type `V`, no
cograph has both `G` and `Gᶜ` preconnected. -/
theorem IsCograph.not_preconnected_or_not_preconnected_compl {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.IsCograph) : ¬ G.Preconnected ∨ ¬ Gᶜ.Preconnected := by
  let _ : Fintype V := Fintype.ofFinite V
  exact seinsche_aux (Fintype.card V) rfl hG

/-- **Seinsche's Theorem**: if `G` is a cograph on a finite nontrivial vertex type `V`
(`|V| ≥ 2`), then either `G` is not connected or its complement `Gᶜ` is not connected. -/
theorem IsCograph.not_connected_or_not_connected_compl {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.IsCograph) : ¬ G.Connected ∨ ¬ Gᶜ.Connected :=
  hG.not_preconnected_or_not_preconnected_compl.imp
    (fun h hc ↦ h hc.preconnected) (fun h hc ↦ h hc.preconnected)

private lemma not_isPrimeGraph_of_not_connected_of_three_le {V : Type*} [Finite V]
    {G : SimpleGraph V} (hdisc : ¬ G.Connected) (hcard : 3 ≤ Nat.card V) :
    ¬ G.IsPrimeGraph := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hcard
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnprec : ¬ G.Preconnected := fun hp ↦ hdisc ⟨hp⟩
  by_cases hbot : G = ⊥
  · subst hbot
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hex_w : ∃ w : V, w ≠ u ∧ w ≠ v := by
      classical
      have hlt : ({u, v} : Finset V).card < Fintype.card V := by
        have hle : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hw; exact ⟨w, hw.1, hw.2⟩
    obtain ⟨w, hwu, hwv⟩ := hex_w
    refine not_isPrimeGraph_iff.mpr ⟨{u, v}, isModule_bot {u, v}, fun huniv ↦ ?_,
      ⟨u, by simp, v, by simp, huv⟩⟩
    rcases (huniv ▸ Set.mem_univ w : w ∈ ({u, v} : Set V)) with rfl | rfl
    · exact hwu rfl
    · exact hwv rfl
  · obtain ⟨u, v, hadj⟩ : ∃ u v : V, G.Adj u v := by
      by_contra! hall; refine hbot (SimpleGraph.ext ?_)
      exact funext₂ fun x y ↦ propext ⟨fun h ↦ (hall x y h).elim, False.elim⟩
    let c := G.connectedComponentMk u
    refine not_isPrimeGraph_iff.mpr ⟨c.supp, c.isModule_supp, fun huniv ↦ ?_,
      ⟨u, rfl, v, ConnectedComponent.sound hadj.symm.reachable, hadj.ne⟩⟩
    refine hnprec fun x y ↦ ?_
    have hx_mem : x ∈ c.supp := huniv.symm ▸ Set.mem_univ x
    have hy_mem : y ∈ c.supp := huniv.symm ▸ Set.mem_univ y
    exact ConnectedComponent.exact (hx_mem.trans hy_mem.symm)

/-- No finite cograph on at least `3` vertices is prime with respect to modular decomposition. -/
theorem IsCograph.not_isPrimeGraph_of_three_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCograph) (hcard : 3 ≤ Nat.card V) : ¬ G.IsPrimeGraph := by
  let _ : Fintype V := Fintype.ofFinite V
  have : Nontrivial V := by
    rw [Nat.card_eq_fintype_card] at hcard; exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases hG.not_connected_or_not_connected_compl with hdisc | hdiscC
  · exact not_isPrimeGraph_of_not_connected_of_three_le hdisc hcard
  · exact isPrimeGraph_compl.not.mp (not_isPrimeGraph_of_not_connected_of_three_le hdiscC hcard)

/-- Every cotree-generated simple graph is a cograph. -/
theorem IsCotree.isCograph {V : Type u} {G : SimpleGraph V} (h : G.IsCotree) : G.IsCograph := by
  induction h with
  | of_subsingleton _ => exact isCograph_of_subsingleton
  | sum _ _ ihG ihH => exact ihG.sum ihH
  | join _ _ ihG ihH => exact ihG.join ihH
  | of_iso e _ ih => exact e.isCograph_iff.mp ih

private lemma isCotree_of_isCograph_aux :
    ∀ n : ℕ, ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → H.IsCograph → H.IsCotree := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ H hcard hH
    classical
    by_cases hsub : Subsingleton W
    · exact .of_subsingleton H
    · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
      have card_lt_of_split {A : Set W} (hAne : A.Nonempty) (hAcne : Aᶜ.Nonempty) :
          Fintype.card A < n ∧ Fintype.card ↥Aᶜ < n := by
        subst hcard
        obtain ⟨b, hb⟩ := hAcne; obtain ⟨a, ha⟩ := hAne
        refine ⟨Fintype.card_lt_of_injective_of_notMem (Subtype.val : A → W)
          Subtype.coe_injective (b := b) fun ⟨⟨_, hx⟩, rfl⟩ ↦ hb hx,
          Fintype.card_lt_of_injective_of_notMem (Subtype.val : ↥Aᶜ → W)
            Subtype.coe_injective (b := a) fun ⟨⟨_, hx⟩, rfl⟩ ↦ hx ha⟩
      rcases hH.not_preconnected_or_not_preconnected_compl with hdisc | hdiscC
      · obtain ⟨A, hAne, hAcne, hno⟩ := exists_clopen_of_not_preconnected hdisc
        obtain ⟨hltA, hltAc⟩ := card_lt_of_split hAne hAcne
        exact .of_iso (induceComplSumIso H A hno)
          (.sum (ih _ hltA (H.induce A) rfl (hH.induce A))
            (ih _ hltAc (H.induce Aᶜ) rfl (hH.induce Aᶜ)))
      · obtain ⟨A, hAne, hAcne, hnoC⟩ := exists_clopen_of_not_preconnected hdiscC
        obtain ⟨hltA, hltAc⟩ := card_lt_of_split hAne hAcne
        have hall : ∀ ⦃u v : W⦄, u ∈ A → v ∉ A → H.Adj u v := fun u v hu hv ↦ by
          by_contra hnadj; exact hnoC hu hv ⟨fun h ↦ hv (h ▸ hu), hnadj⟩
        exact .of_iso (induceComplJoinIso H A hall)
          (.join (ih _ hltA (H.induce A) rfl (hH.induce A))
            (ih _ hltAc (H.induce Aᶜ) rfl (hH.induce Aᶜ)))

/-- Every finite cograph is cotree-generated from subsingleton graphs by graph isomorphisms,
disjoint sums, and complete joins. -/
theorem IsCograph.isCotree {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsCograph) :
    G.IsCotree := by
  let _ : Fintype V := Fintype.ofFinite V
  exact isCotree_of_isCograph_aux (Fintype.card V) G rfl hG

/-- On a finite vertex type `V : Type u`, a simple graph is a cograph (`P₄`-free) if and only if
it is cotree-generated (`IsCotree`). -/
theorem isCograph_iff_isCotree {V : Type u} [Finite V] {G : SimpleGraph V} :
    G.IsCograph ↔ G.IsCotree := ⟨IsCograph.isCotree, IsCotree.isCograph⟩

/-- Hereditary Seinsche characterization of cographs: on a finite vertex type `V`, `G` is a
cograph if and only if for every nontrivial subset `S ⊆ V` (`|S| ≥ 2`), `G.induce S` and
`(G.induce S)ᶜ` are not simultaneously connected. -/
theorem isCograph_iff_forall_induce_not_connected_or_compl {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsCograph ↔ ∀ S : Set V, S.Nontrivial →
      ¬ (G.induce S).Connected ∨ ¬ (G.induce S)ᶜ.Connected := by
  refine ⟨fun hG S hS ↦ ?_, fun h ↦ ⟨fun e ↦ ?_⟩⟩
  · have : Nontrivial S := Set.nontrivial_coe_sort.mpr hS
    exact (hG.induce S).not_connected_or_not_connected_compl
  · let S : Set V := Set.range e
    have hS : S.Nontrivial := ⟨e 0, ⟨0, rfl⟩, e 1, ⟨1, rfl⟩, e.injective.ne (by decide)⟩
    let iso : pathGraph 4 ≃g G.induce S := e.isoInduceRange
    have hconn1 : (G.induce S).Connected := iso.connected_iff.mp (connected_pathGraph_add_one 3)
    have hconn2 : (G.induce S)ᶜ.Connected :=
      iso.compl.connected_iff.mp
        (pathGraphFourComplIso.connected_iff.mp (connected_pathGraph_add_one 3))
    exact (h S hS).elim (fun h1 ↦ h1 hconn1) (fun h2 ↦ h2 hconn2)

/-- Three-way `List.TFAE` equivalence on a finite vertex type `V : Type u` between `P₄`-freeness
(`IsCograph`), hereditary disconnectedness of `G.induce S` or `(G.induce S)ᶜ` on nontrivial
subsets `S`, and inductive cotree generation (`IsCotree`). -/
theorem tfae_isCograph {V : Type u} [Finite V] (G : SimpleGraph V) :
    List.TFAE [
      G.IsCograph,
      ∀ S : Set V, S.Nontrivial → ¬ (G.induce S).Connected ∨ ¬ (G.induce S)ᶜ.Connected,
      G.IsCotree] := by
  tfae_have 1 ↔ 2 := isCograph_iff_forall_induce_not_connected_or_compl
  tfae_have 1 ↔ 3 := isCograph_iff_isCotree
  tfae_finish

end SeinscheAndCotree

/-! ### Clique-number, chromatic-number, and Berge perfection of cographs -/

section Perfection

/-- The clique number of a disjoint sum of two finite simple graphs is the maximum of their clique
numbers: `(G ⊕g H).cliqueNum = max G.cliqueNum H.cliqueNum`. -/
@[simp]
theorem cliqueNum_sum {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).cliqueNum = max G.cliqueNum H.cliqueNum := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (G ⊕g H).exists_isNClique_cliqueNum
    rw [← hs.card_eq, ← Finset.card_toLeft_add_card_toRight (u := s)]
    have hL : G.IsClique (s.toLeft : Set V) := fun u hu v hv hne ↦
      sum_adj_inl.mp (hs.isClique (Finset.mem_toLeft.mp hu) (Finset.mem_toLeft.mp hv)
        (Sum.inl_injective.ne hne))
    have hR : H.IsClique (s.toRight : Set W) := fun u hu v hv hne ↦
      sum_adj_inr.mp (hs.isClique (Finset.mem_toRight.mp hu) (Finset.mem_toRight.mp hv)
        (Sum.inr_injective.ne hne))
    by_cases hL0 : s.toLeft = ∅
    · rw [hL0, Finset.card_empty, zero_add]; exact hR.card_le_cliqueNum.trans (le_max_right _ _)
    · have hR0 : s.toRight = ∅ := by
        obtain ⟨u, hu⟩ := Finset.ne_empty_iff_nonempty.mp hL0
        refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
          not_adj_sum_inl_inr (G := G) (H := H) u w ?_
        exact hs.isClique (Finset.mem_toLeft.mp hu) (Finset.mem_toRight.mp hw) Sum.inl_ne_inr
      rw [hR0, Finset.card_empty, add_zero]; exact hL.card_le_cliqueNum.trans (le_max_left _ _)
  · refine max_le ?_ ?_
    · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
      have hcl : (G ⊕g H).IsClique ((s.map .inl : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
        rw [Finset.coe_map]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
        exact sum_adj_inl.mpr (hs.isClique ha hb (Sum.inl_injective.ne_iff.mp hne))
      simpa [hs.card_eq] using hcl.card_le_cliqueNum
    · obtain ⟨t, ht⟩ := H.exists_isNClique_cliqueNum
      have hcl : (G ⊕g H).IsClique ((t.map .inr : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
        rw [Finset.coe_map]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
        exact sum_adj_inr.mpr (ht.isClique ha hb (Sum.inr_injective.ne_iff.mp hne))
      simpa [ht.card_eq] using hcl.card_le_cliqueNum

/-- The clique number of the complete join of two finite simple graphs is the sum of their clique
numbers: `(G.join H).cliqueNum = G.cliqueNum + H.cliqueNum`. -/
@[simp]
theorem cliqueNum_join {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).cliqueNum = G.cliqueNum + H.cliqueNum := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (G.join H).exists_isNClique_cliqueNum
    rw [← hs.card_eq, ← Finset.card_toLeft_add_card_toRight (u := s)]
    have hL : G.IsClique (s.toLeft : Set V) := fun u hu v hv hne ↦
      join_adj_inl.mp (hs.isClique (Finset.mem_toLeft.mp hu) (Finset.mem_toLeft.mp hv)
        (Sum.inl_injective.ne hne))
    have hR : H.IsClique (s.toRight : Set W) := fun u hu v hv hne ↦
      join_adj_inr.mp (hs.isClique (Finset.mem_toRight.mp hu) (Finset.mem_toRight.mp hv)
        (Sum.inr_injective.ne hne))
    exact add_le_add hL.card_le_cliqueNum hR.card_le_cliqueNum
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨t, ht⟩ := H.exists_isNClique_cliqueNum
    have hcl : (G.join H).IsClique ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rintro (u₁ | w₁) h₁ (u₂ | w₂) h₂ hne
      · exact join_adj_inl.mpr (hs.isClique (Finset.inl_mem_disjSum.mp h₁)
          (Finset.inl_mem_disjSum.mp h₂) (Sum.inl_injective.ne_iff.mp hne))
      · exact join_adj_inl_inr u₁ w₂
      · exact join_adj_inr_inl w₁ u₂
      · exact join_adj_inr.mpr (ht.isClique (Finset.inr_mem_disjSum.mp h₁)
          (Finset.inr_mem_disjSum.mp h₂) (Sum.inr_injective.ne_iff.mp hne))
    have hle := hcl.card_le_cliqueNum
    rwa [Finset.card_disjSum, hs.card_eq, ht.card_eq] at hle

/-- If `G` is `m`-colorable and `H` is `n`-colorable, then their complete join `G.join H` is
`(m + n)`-colorable using disjoint color palettes. -/
theorem Colorable.join {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {m n : ℕ}
    (hG : G.Colorable m) (hH : H.Colorable n) : (G.join H).Colorable (m + n) := by
  obtain ⟨cG⟩ := hG; obtain ⟨cH⟩ := hH
  refine ⟨Coloring.mk (fun x ↦ match x with
    | .inl v => finSumFinEquiv (.inl (cG v))
    | .inr w => finSumFinEquiv (.inr (cH w))) ?_⟩
  rintro (u | u) (v | v) hadj
  · exact finSumFinEquiv.injective.ne (Sum.inl_injective.ne (cG.valid hadj))
  · exact finSumFinEquiv.injective.ne Sum.inl_ne_inr
  · exact finSumFinEquiv.injective.ne Sum.inr_ne_inl
  · exact finSumFinEquiv.injective.ne (Sum.inr_injective.ne (cH.valid hadj))

private lemma exists_add_colorable_of_join {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (h : (G.join H).Colorable k) :
    ∃ m n : ℕ, m + n ≤ k ∧ G.Colorable m ∧ H.Colorable n := by
  classical
  obtain ⟨c⟩ := h
  let S : Finset (Fin k) := Finset.univ.filter (fun a ↦ ∃ v : V, c (.inl v) = a)
  let T : Finset (Fin k) := Finset.univ.filter (fun a ↦ ∃ w : W, c (.inr w) = a)
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun a haS haT ↦ by
    obtain ⟨v, rfl⟩ := (Finset.mem_filter.mp haS).2
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp haT).2
    exact c.valid (join_adj_inl_inr v w) hw.symm
  have hcard : S.card + T.card ≤ k :=
    Finset.card_union_of_disjoint hdisj ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  let eS : S ≃ Fin S.card := S.equivFin
  let eT : T ≃ Fin T.card := T.equivFin
  have hcG : G.Colorable S.card :=
    ⟨Coloring.mk
      (fun v ↦ eS ⟨c (.inl v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl⟩⟩)
      fun {u v} hadj ↦ eS.injective.ne <| Subtype.coe_ne_coe.mp <|
        c.valid (join_adj_inl.mpr hadj)⟩
  have hcH : H.Colorable T.card :=
    ⟨Coloring.mk
      (fun w ↦ eT ⟨c (.inr w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, rfl⟩⟩)
      fun {u v} hadj ↦ eT.injective.ne <| Subtype.coe_ne_coe.mp <|
        c.valid (join_adj_inr.mpr hadj)⟩
  exact ⟨S.card, T.card, hcard, hcG, hcH⟩

/-- The chromatic number of the complete join of any two simple graphs equals the sum of their
chromatic numbers in `ℕ∞`:
`(G.join H).chromaticNumber = G.chromaticNumber + H.chromaticNumber`. -/
@[simp]
theorem chromaticNumber_join {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).chromaticNumber = G.chromaticNumber + H.chromaticNumber := by
  apply le_antisymm
  · by_cases hG : G.chromaticNumber = ⊤
    · simp [hG]
    · by_cases hH : H.chromaticNumber = ⊤
      · simp [hH]
      · have hcG : G.Colorable G.chromaticNumber.toNat := colorable_of_chromaticNumber_ne_top hG
        have hcH : H.Colorable H.chromaticNumber.toNat := colorable_of_chromaticNumber_ne_top hH
        have hle := (hcG.join hcH).chromaticNumber_le
        rwa [Nat.cast_add, ENat.natCast_toNat hG, ENat.natCast_toNat hH] at hle
  · by_cases htop : (G.join H).chromaticNumber = ⊤
    · simp [htop]
    · obtain ⟨m, n, hmn, hm, hn⟩ :=
        exists_add_colorable_of_join (colorable_of_chromaticNumber_ne_top htop)
      calc G.chromaticNumber + H.chromaticNumber
          ≤ (m : ℕ∞) + (n : ℕ∞) := add_le_add hm.chromaticNumber_le hn.chromaticNumber_le
        _ = ((m + n : ℕ) : ℕ∞) := (Nat.cast_add m n).symm
        _ ≤ ((G.join H).chromaticNumber.toNat : ℕ∞) := Nat.cast_le.mpr hmn
        _ = (G.join H).chromaticNumber := ENat.natCast_toNat htop

/-- On any finite vertex type `V`, every cograph `G` has chromatic number equal to its clique
number: `G.chromaticNumber = G.cliqueNum`. -/
theorem IsCograph.chromaticNumber_eq_cliqueNum {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCograph) : G.chromaticNumber = G.cliqueNum := by
  suffices ∀ {W : Type u} {H : SimpleGraph W}, H.IsCotree → [Finite W] →
      H.chromaticNumber = H.cliqueNum from this hG.isCotree
  intro W H hcot
  induction hcot with
  | @of_subsingleton U _ K =>
    intro _
    by_cases hempty : IsEmpty U
    · rw [chromaticNumber_eq_zero_of_isEmpty, K.cliqueNum_of_isEmpty, Nat.cast_zero]
    · have : Nonempty U := not_isEmpty_iff.mp hempty
      have hbot : K = ⊥ := by ext x y; simp [Subsingleton.elim x y]
      subst hbot; rw [chromaticNumber_bot, cliqueNum_bot, Nat.cast_one]
  | @sum U₁ U₂ K₁ K₂ _ _ ih₁ ih₂ =>
    intro hfin
    have hfin₁ : Finite U₁ :=
      @Finite.of_injective U₁ (U₁ ⊕ U₂) hfin Sum.inl Sum.inl_injective
    have hfin₂ : Finite U₂ :=
      @Finite.of_injective U₂ (U₁ ⊕ U₂) hfin Sum.inr Sum.inr_injective
    have hmax : max (K₁.cliqueNum : ℕ∞) (K₂.cliqueNum : ℕ∞) =
        ((max K₁.cliqueNum K₂.cliqueNum : ℕ) : ℕ∞) := by
      rcases le_total K₁.cliqueNum K₂.cliqueNum with hle | hle
      · rw [max_eq_right (Nat.cast_le.mpr hle), max_eq_right hle]
      · rw [max_eq_left (Nat.cast_le.mpr hle), max_eq_left hle]
    rw [chromaticNumber_sum, cliqueNum_sum, ih₁, ih₂, hmax]
  | @join U₁ U₂ K₁ K₂ _ _ ih₁ ih₂ =>
    intro hfin
    have hfin₁ : Finite U₁ :=
      @Finite.of_injective U₁ (U₁ ⊕ U₂) hfin Sum.inl Sum.inl_injective
    have hfin₂ : Finite U₂ :=
      @Finite.of_injective U₂ (U₁ ⊕ U₂) hfin Sum.inr Sum.inr_injective
    rw [chromaticNumber_join, cliqueNum_join, ih₁, ih₂, Nat.cast_add]
  | @of_iso U₁ U₂ K₁ K₂ e _ ih =>
    intro hfin
    have hfin₁ : Finite U₁ := @Finite.of_injective U₁ U₂ hfin e e.injective
    rw [← chromaticNumber_congr e, ← cliqueNum_congr e, ih]

/-- **Berge Perfection of Cographs**: every cograph `G` on an arbitrary (possibly infinite) vertex
type `V` is Berge-perfect (`G.IsPerfect`). -/
theorem IsCograph.isPerfect {V : Type*} {G : SimpleGraph V} (hG : G.IsCograph) : G.IsPerfect :=
  isPerfect_iff.mpr fun S hS ↦ by
    have : Finite S := hS.to_subtype
    exact (hG.induce S).chromaticNumber_eq_cliqueNum

end Perfection

/-! ### Concrete `[Nontrivial]` separation witnesses -/

section Witnesses

/-- The `4`-cycle `cycleGraph 4` is a cograph (separating `IsCograph` from `IsChordal` and
`IsSplit`). -/
theorem isCograph_cycleGraph_four : (cycleGraph 4).IsCograph := by decide

/-- The `4`-vertex path `pathGraph 4` is not a cograph (separating `IsChordal` and `IsSplit` from
`IsCograph`). -/
theorem not_isCograph_pathGraph_four : ¬ (pathGraph 4).IsCograph :=
  fun h ↦ h.false Embedding.refl

private def pathGraphFourEmbeddingCycleGraphFive : pathGraph 4 ↪g cycleGraph 5 where
  toFun i := ⟨i.val, by omega⟩
  inj' _ _ hij := Fin.ext (Fin.mk.inj hij)
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- The `5`-cycle `cycleGraph 5` is not a cograph. -/
theorem not_isCograph_cycleGraph_five : ¬ (cycleGraph 5).IsCograph :=
  fun h ↦ h.false pathGraphFourEmbeddingCycleGraphFive

end Witnesses

end SimpleGraph
