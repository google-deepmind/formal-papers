module

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.ExtremalGraphTheory.RainbowSubgraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Balanced Edge Colorings, Lexicographic Blowups, and Rainbow Cliques

This module develops regular and balanced edge colorings
(`SimpleGraph.EdgeLabeling.IsRegularColoring`, `SimpleGraph.EdgeLabeling.IsBalanced`),
complete-graph divisibility obstructions, bridges to rainbow subgraphs and rainbow cliques
(`SimpleGraph.HasRainbowCopy`, `SimpleGraph.RainbowCliqueFree`), the lexicographic blowup
`SimpleGraph.TopEdgeLabeling.lexProd` and iterated power construction preserving balancedness and
rainbow clique-freeness, and the canonical Erdős–Tuza rainbow subgraph predicate
(`SimpleGraph.HasErdosTuzaRainbowProperty`, `SimpleGraph.ErdosTuzaQuestion`).

## Main declarations

- `SimpleGraph.EdgeLabeling.IsRegularColoring`, `SimpleGraph.EdgeLabeling.isRegularColoring_def`,
  `SimpleGraph.EdgeLabeling.isRegularColoring_iff`,
  `SimpleGraph.EdgeLabeling.IsRegularColoring.isKFactor`,
  `SimpleGraph.EdgeLabeling.isRegularColoring_iff_encard`,
  `SimpleGraph.EdgeLabeling.isRegularColoring_iff_isKFactorization`,
  `SimpleGraph.EdgeLabeling.IsRegularColoring.degree_eq`,
  `SimpleGraph.EdgeLabeling.isRegularColoring_iff_isRegularOfDegree`,
  `SimpleGraph.EdgeLabeling.IsBalanced`, `SimpleGraph.EdgeLabeling.isBalanced_def`,
  `SimpleGraph.EdgeLabeling.isBalanced_iff`,
  `SimpleGraph.EdgeLabeling.IsRegularColoring.isBalanced`,
  `SimpleGraph.EdgeLabeling.isRegularColoring_compRight_iff`,
  `SimpleGraph.EdgeLabeling.isBalanced_compRight_iff`,
  `SimpleGraph.Iso.isRegularColoring_pullback_iff`, `SimpleGraph.Iso.isBalanced_pullback_iff`,
  `SimpleGraph.EdgeLabeling.isRegularColoring_bot_zero`, `SimpleGraph.EdgeLabeling.isBalanced_bot`.
- `SimpleGraph.TopEdgeLabeling.IsRegularColoring.card_sub_one_eq_mul`,
  `SimpleGraph.TopEdgeLabeling.IsBalanced.card_dvd_card_sub_one`,
  `SimpleGraph.TopEdgeLabeling.isRegularColoring_pullback_equiv_iff`,
  `SimpleGraph.TopEdgeLabeling.isBalanced_pullback_equiv_iff`,
  `SimpleGraph.TopEdgeLabeling.isRegularColoring_fin_one`,
  `SimpleGraph.TopEdgeLabeling.isBalanced_fin_one`.
- `SimpleGraph.EdgeLabeling.hasRainbowCopy_labelGraph_iff`,
  `SimpleGraph.TopEdgeLabeling.mem_edgeSet_top_map`,
  `SimpleGraph.TopEdgeLabeling.hasRainbowCopy_labelGraph_iff`,
  `SimpleGraph.TopEdgeLabeling.rainbowCliqueFree_labelGraph_iff`,
  `SimpleGraph.TopEdgeLabeling.rainbowCliqueFree_four_iff_nodup`,
  `SimpleGraph.TopEdgeLabeling.hasRainbowCopy_pullback_equiv_iff`,
  `SimpleGraph.TopEdgeLabeling.rainbowCliqueFree_pullback_equiv_iff`,
  `SimpleGraph.TopEdgeLabeling.hasRainbowCopy_compRight_iff_of_injective`,
  `SimpleGraph.TopEdgeLabeling.rainbowCliqueFree_compRight_iff_of_injective`.
- `SimpleGraph.TopEdgeLabeling.lexProd`, `SimpleGraph.TopEdgeLabeling.lexProd_def`,
  `SimpleGraph.TopEdgeLabeling.lexProd_get_of_fst_eq`,
  `SimpleGraph.TopEdgeLabeling.lexProd_get_of_fst_ne`,
  `SimpleGraph.TopEdgeLabeling.lexProd_labelGraph_adj`,
  `SimpleGraph.TopEdgeLabeling.lexProdNeighborSetEquiv`,
  `SimpleGraph.EdgeLabeling.IsRegularColoring.lexProd`,
  `SimpleGraph.EdgeLabeling.IsBalanced.lexProd`, `SimpleGraph.RainbowCliqueFree.lexProd`,
  `SimpleGraph.TopEdgeLabeling.exists_isRegularColoring_rainbowCliqueFree_pow`,
  `SimpleGraph.TopEdgeLabeling.exists_isBalanced_rainbowCliqueFree_pow`.
- `SimpleGraph.HasErdosTuzaRainbowProperty`, `SimpleGraph.hasErdosTuzaRainbowProperty_def`,
  `SimpleGraph.hasErdosTuzaRainbowProperty_iff`, `SimpleGraph.Iso.hasErdosTuzaRainbowProperty_iff`,
  `SimpleGraph.ErdosTuzaQuestion`, `SimpleGraph.erdosTuzaQuestion_def`,
  `SimpleGraph.erdosTuzaQuestion_iff`, `SimpleGraph.ErdosTuzaQuestion.hasErdosTuzaRainbowProperty`,
  `SimpleGraph.hasErdosTuzaRainbowProperty_top_fin_two`,
  `SimpleGraph.not_isBalanced_top_fin_four_fin_two`,
  `SimpleGraph.exists_nontrivial_isBalanced_fin_four`,
  `SimpleGraph.exists_nontrivial_not_isBalanced_fin_four`.

## References

* Felix Christian Clemen, Adam Zsolt Wagner, *A note on balanced edge-colorings avoiding rainbow
  cliques of size four*, arXiv:2303.15476 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Regular and Balanced Edge Colorings -/

namespace EdgeLabeling

section RegularAndBalanced

variable {V V' K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- An edge labeling `C : G.EdgeLabeling K` is **`t`-regular** if every color class
`C.labelGraph c` is a `t`-factor of `G`. -/
def IsRegularColoring (C : G.EdgeLabeling K) (t : ℕ) : Prop :=
  ∀ c : K, G.IsKFactor (C.labelGraph c) t

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.IsRegularColoring`. -/
theorem isRegularColoring_def (C : G.EdgeLabeling K) (t : ℕ) :
    C.IsRegularColoring t = (∀ c : K, G.IsKFactor (C.labelGraph c) t) := by
  rfl

/-- Logical characterization of `SimpleGraph.EdgeLabeling.IsRegularColoring`. -/
@[simp, grind =]
theorem isRegularColoring_iff {C : G.EdgeLabeling K} {t : ℕ} :
    C.IsRegularColoring t ↔ ∀ c : K, G.IsKFactor (C.labelGraph c) t :=
  Iff.rfl

/-- Each color class of a `t`-regular edge labeling is a `t`-factor of `G`. -/
theorem IsRegularColoring.isKFactor {C : G.EdgeLabeling K} {t : ℕ}
    (h : C.IsRegularColoring t) (c : K) : G.IsKFactor (C.labelGraph c) t :=
  h c

/-- An edge labeling `C` is `t`-regular iff every vertex has `t` incident edges (measured by
`Set.encard`) in each color class `C.labelGraph c`. -/
theorem isRegularColoring_iff_encard {C : G.EdgeLabeling K} {t : ℕ} :
    C.IsRegularColoring t ↔ ∀ c : K, ∀ v : V, ((C.labelGraph c).neighborSet v).encard = t :=
  ⟨fun h c v ↦ (h c).encard_neighborSet v, fun h c ↦ ⟨C.labelGraph_le, h c⟩⟩

/-- An edge labeling `C` is `t`-regular iff its label graphs form a `t`-factorization of `G`. -/
theorem isRegularColoring_iff_isKFactorization {C : G.EdgeLabeling K} {t : ℕ} :
    G.IsKFactorization t C.labelGraph ↔ C.IsRegularColoring t :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, C.pairwise_disjoint_labelGraph, C.iSup_labelGraph⟩⟩

/-- In a `t`-regular edge labeling, every vertex with finite neighborhood in color `c` has
monochromatic degree `t`. -/
theorem IsRegularColoring.degree_eq {C : G.EdgeLabeling K} {t : ℕ}
    (h : C.IsRegularColoring t) (c : K) (v : V) [Fintype ((C.labelGraph c).neighborSet v)] :
    (C.labelGraph c).degree v = t :=
  (h c).degree_eq v

/-- For locally finite color classes, `t`-regularity of `C` is equivalent to every color class
`C.labelGraph c` being `t`-regular as a simple graph. -/
theorem isRegularColoring_iff_isRegularOfDegree {C : G.EdgeLabeling K} {t : ℕ}
    [∀ c : K, (C.labelGraph c).LocallyFinite] :
    C.IsRegularColoring t ↔ ∀ c : K, (C.labelGraph c).IsRegularOfDegree t := by
  refine forall_congr' fun c ↦ ?_
  rw [isKFactor_iff_isRegularOfDegree, and_iff_right C.labelGraph_le]

/-- An edge labeling `C : G.EdgeLabeling K` is **balanced** if it is `t`-regular for some degree
`t : ℕ`. -/
def IsBalanced (C : G.EdgeLabeling K) : Prop :=
  ∃ t : ℕ, C.IsRegularColoring t

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.IsBalanced`. -/
theorem isBalanced_def (C : G.EdgeLabeling K) :
    C.IsBalanced = ∃ t : ℕ, C.IsRegularColoring t := by
  rfl

/-- Logical characterization of `SimpleGraph.EdgeLabeling.IsBalanced`. -/
@[simp, grind =]
theorem isBalanced_iff {C : G.EdgeLabeling K} :
    C.IsBalanced ↔ ∃ t : ℕ, C.IsRegularColoring t :=
  Iff.rfl

/-- Every `t`-regular edge labeling is balanced. -/
theorem IsRegularColoring.isBalanced {C : G.EdgeLabeling K} {t : ℕ}
    (h : C.IsRegularColoring t) : C.IsBalanced :=
  ⟨t, h⟩

private lemma labelGraph_compRight_equiv (C : G.EdgeLabeling K) (e : K ≃ K') (c' : K') :
    (C.compRight e).labelGraph c' = C.labelGraph (e.symm c') := by
  ext x y
  simp only [labelGraph_adj, compRight_apply]
  exact exists_congr fun _ ↦ e.eq_symm_apply.symm

/-- Relabeling the color palette by a bijection `e : K ≃ K'` preserves and reflects
`t`-regularity. -/
theorem isRegularColoring_compRight_iff {C : G.EdgeLabeling K} {t : ℕ} (e : K ≃ K') :
    (C.compRight e).IsRegularColoring t ↔ C.IsRegularColoring t := by
  simp only [isRegularColoring_iff, labelGraph_compRight_equiv]
  exact ⟨fun h c ↦ by simpa using h (e c), fun h c' ↦ h (e.symm c')⟩

/-- Relabeling the color palette by a bijection `e : K ≃ K'` preserves and reflects balancedness. -/
theorem isBalanced_compRight_iff {C : G.EdgeLabeling K} (e : K ≃ K') :
    (C.compRight e).IsBalanced ↔ C.IsBalanced :=
  exists_congr fun _ ↦ isRegularColoring_compRight_iff e

/-- Every edge labeling of the edgeless graph `⊥` is `0`-regular. -/
theorem isRegularColoring_bot_zero (C : (⊥ : SimpleGraph V).EdgeLabeling K) :
    C.IsRegularColoring 0 := fun c ↦ by
  have hbot : C.labelGraph c = ⊥ := le_bot_iff.mp C.labelGraph_le
  rw [hbot]
  exact isKFactor_bot_zero ⊥

/-- Every edge labeling of the edgeless graph `⊥` is balanced. -/
theorem isBalanced_bot (C : (⊥ : SimpleGraph V).EdgeLabeling K) : C.IsBalanced :=
  (isRegularColoring_bot_zero C).isBalanced

end RegularAndBalanced

end EdgeLabeling

section PullbackIso

variable {V V' K : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

private lemma labelGraph_pullback_iso (e : G ≃g G') (C : G'.EdgeLabeling K) (c : K) :
    (C.pullback e.toHom).labelGraph c =
      (C.labelGraph c).map e.symm.toEquiv.toEmbedding := by
  ext x y
  rw [EdgeLabeling.labelGraph_adj, map_adj]
  constructor
  · rintro ⟨hxy, hcol⟩
    refine ⟨e x, e y, (EdgeLabeling.labelGraph_adj (e x) (e y)).mpr ⟨e.map_adj_iff.mpr hxy, ?_⟩,
      e.symm_apply_apply x, e.symm_apply_apply y⟩
    exact hcol
  · rintro ⟨u, v, huv, rfl, rfl⟩
    obtain ⟨huv', hcol⟩ := (EdgeLabeling.labelGraph_adj u v).mp huv
    refine ⟨e.symm.map_adj_iff.mpr huv', ?_⟩
    rw [EdgeLabeling.pullback_apply]
    convert hcol using 2
    apply Subtype.ext
    change Sym2.map e s(e.symm u, e.symm v) = s(u, v)
    simp

/-- Pulling back an edge labeling along a graph isomorphism `e : G ≃g G'` preserves and reflects
`t`-regularity. -/
theorem Iso.isRegularColoring_pullback_iff (e : G ≃g G') {C : G'.EdgeLabeling K} {t : ℕ} :
    (C.pullback e.toHom).IsRegularColoring t ↔ C.IsRegularColoring t := by
  constructor
  · intro h c
    have hc := (h c).congr e
    have hpb : (C.pullback e.toHom).pullback e.symm.toHom = C := by
      funext ⟨x, hx⟩
      rw [EdgeLabeling.pullback_apply, EdgeLabeling.pullback_apply]
      congr 1; apply Subtype.ext
      change Sym2.map e (Sym2.map e.symm x) = x
      rw [Sym2.map_map]; simp
    have hmap : ((C.pullback e.toHom).labelGraph c).map e.toEquiv.toEmbedding = C.labelGraph c := by
      have h1 := labelGraph_pullback_iso e.symm (C.pullback e.toHom) c
      rw [hpb] at h1
      simpa using h1.symm
    rwa [hmap] at hc
  · intro h c
    rw [labelGraph_pullback_iso]
    exact (h c).congr e.symm

/-- Pulling back an edge labeling along a graph isomorphism `e : G ≃g G'` preserves and reflects
balancedness. -/
theorem Iso.isBalanced_pullback_iff (e : G ≃g G') {C : G'.EdgeLabeling K} :
    (C.pullback e.toHom).IsBalanced ↔ C.IsBalanced :=
  exists_congr fun _ ↦ e.isRegularColoring_pullback_iff

end PullbackIso

/-! ### 2. Complete-Graph Balanced Colorings -/

namespace TopEdgeLabeling

section CompleteGraph

variable {V V' K : Type*}

/-- On a nonempty finite complete graph with a finite palette `K`, any `t`-regular edge labeling
satisfies `Fintype.card V - 1 = Fintype.card K * t`. -/
theorem IsRegularColoring.card_sub_one_eq_mul [Fintype V] [Fintype K] [Nonempty V]
    {C : TopEdgeLabeling V K} {t : ℕ} (h : C.IsRegularColoring t) :
    Fintype.card V - 1 = Fintype.card K * t := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have hdeg := (EdgeLabeling.isRegularColoring_iff_isKFactorization.mpr h).degree_eq v
  have htop_deg : (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hns : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [ne_comm]
    rw [hns, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rwa [htop_deg] at hdeg

/-- On a nonempty finite complete graph with a finite palette `K`, the palette size
`Fintype.card K` divides `Fintype.card V - 1` whenever a balanced edge labeling exists. -/
theorem IsBalanced.card_dvd_card_sub_one [Fintype V] [Fintype K] [Nonempty V]
    {C : TopEdgeLabeling V K} (h : C.IsBalanced) :
    Fintype.card K ∣ Fintype.card V - 1 := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, IsRegularColoring.card_sub_one_eq_mul ht⟩

/-- Pulling back a complete-graph edge labeling along a vertex bijection `e : V' ≃ V` preserves
and reflects `t`-regularity. -/
theorem isRegularColoring_pullback_equiv_iff {C : TopEdgeLabeling V K} {t : ℕ} (e : V' ≃ V) :
    (pullback C e.toEmbedding).IsRegularColoring t ↔ C.IsRegularColoring t := by
  have hiso : (Iso.completeGraph e).toHom = ⟨e.toEmbedding, by simp⟩ := rfl
  change (EdgeLabeling.pullback C ⟨e.toEmbedding, by simp⟩).IsRegularColoring t ↔ _
  rw [← hiso]
  exact (Iso.completeGraph e).isRegularColoring_pullback_iff

/-- Pulling back a complete-graph edge labeling along a vertex bijection `e : V' ≃ V` preserves
and reflects balancedness. -/
theorem isBalanced_pullback_equiv_iff {C : TopEdgeLabeling V K} (e : V' ≃ V) :
    (pullback C e.toEmbedding).IsBalanced ↔ C.IsBalanced :=
  exists_congr fun _ ↦ isRegularColoring_pullback_equiv_iff e

/-- Every edge labeling of `K₁` (`TopEdgeLabeling (Fin 1) K`) is `0`-regular. -/
theorem isRegularColoring_fin_one (C : TopEdgeLabeling (Fin 1) K) : C.IsRegularColoring 0 := by
  have htop : (⊤ : SimpleGraph (Fin 1)) = ⊥ := Subsingleton.elim _ _
  intro c
  have hbot : C.labelGraph c = ⊥ := le_bot_iff.mp (htop ▸ C.labelGraph_le)
  exact hbot ▸ isKFactor_bot_zero (⊤ : SimpleGraph (Fin 1))

/-- Every edge labeling of `K₁` (`TopEdgeLabeling (Fin 1) K`) is balanced. -/
theorem isBalanced_fin_one (C : TopEdgeLabeling (Fin 1) K) : C.IsBalanced :=
  (isRegularColoring_fin_one C).isBalanced

end CompleteGraph

end TopEdgeLabeling

/-! ### 3. Rainbow Copy and Rainbow Clique-Free Bridges -/

namespace EdgeLabeling

/-- An edge labeling `C : G.EdgeLabeling K` contains a rainbow copy of `H` iff there is a graph
copy `f : H.Copy G` whose induced edge map receives pairwise distinct colors under `C`. -/
theorem hasRainbowCopy_labelGraph_iff {W V K : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {C : G.EdgeLabeling K} :
    HasRainbowCopy H C.labelGraph ↔
      ∃ f : H.Copy G, Function.Injective fun e : H.edgeSet ↦ C (f.toHom.mapEdgeSet e) := by
  rw [hasRainbowCopy_iff]
  constructor
  · rintro ⟨f, c, hc, he⟩
    have hhom : ∀ u v : W, H.Adj u v → G.Adj (f u) (f v) := fun u v huv ↦
      ((labelGraph_adj (f u) (f v)).mp (he ⟨s(u, v), huv⟩)).1
    refine ⟨⟨⟨f, @hhom⟩, f.injective⟩, fun e₁ e₂ heq ↦ hc ?_⟩
    have hcol : ∀ e : H.edgeSet,
        C ((⟨⟨f, @hhom⟩, f.injective⟩ : H.Copy G).toHom.mapEdgeSet e) = c e := by
      rintro ⟨e, heH⟩
      induction e using Sym2.ind with
      | _ u v => exact ((labelGraph_adj (f u) (f v)).mp (he ⟨s(u, v), heH⟩)).2
    exact (hcol e₁).symm.trans (heq.trans (hcol e₂))
  · rintro ⟨f, hf⟩
    refine ⟨f.toEmbedding, fun e ↦ C (f.toHom.mapEdgeSet e), hf, ?_⟩
    rintro ⟨e, heH⟩
    induction e using Sym2.ind with
    | _ u v => exact (labelGraph_adj (f u) (f v)).mpr ⟨f.toHom.map_rel heH, rfl⟩

end EdgeLabeling

namespace TopEdgeLabeling

section RainbowBridges

variable {V V' K K' : Type*}

/-- Mapping an edge of `H : SimpleGraph W` along an injective vertex map `f : W ↪ V` yields an
edge of the complete graph `⊤ : SimpleGraph V`. -/
theorem mem_edgeSet_top_map {W : Type*} {H : SimpleGraph W} (f : W ↪ V) (e : H.edgeSet) :
    Sym2.map f e.val ∈ (⊤ : SimpleGraph V).edgeSet := by
  rw [edgeSet_top, Set.mem_compl_iff, Sym2.mem_diagSet, Sym2.isDiag_map f.injective]
  exact H.not_isDiag_of_mem_edgeSet e.property

/-- A complete-graph edge labeling `C : TopEdgeLabeling V K` contains a rainbow copy of `H` iff
there is an injective vertex map `f : W ↪ V` assigning pairwise distinct colors to the edges of
`H`. -/
theorem hasRainbowCopy_labelGraph_iff {W : Type*} {H : SimpleGraph W} {C : TopEdgeLabeling V K} :
    HasRainbowCopy H C.labelGraph ↔
      ∃ f : W ↪ V, Function.Injective fun e : H.edgeSet ↦
        C ⟨Sym2.map f e.val, mem_edgeSet_top_map f e⟩ := by
  rw [EdgeLabeling.hasRainbowCopy_labelGraph_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f.toEmbedding, hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨⟨⟨f, fun h ↦ f.injective.ne (H.ne_of_adj h)⟩, f.injective⟩, hf⟩⟩

/-- A complete-graph edge labeling `C : TopEdgeLabeling V K` is rainbow-`q`-clique-free iff no
injective map `f : Fin q ↪ V` assigns pairwise distinct colors to the edges of `K_q`. -/
theorem rainbowCliqueFree_labelGraph_iff {q : ℕ} {C : TopEdgeLabeling V K} :
    RainbowCliqueFree q C.labelGraph ↔
      ∀ f : Fin q ↪ V, ¬ Function.Injective fun e : (⊤ : SimpleGraph (Fin q)).edgeSet ↦
        C ⟨Sym2.map f e.val, mem_edgeSet_top_map f e⟩ := by
  rw [rainbowCliqueFree_iff, hasRainbowCopy_labelGraph_iff, not_exists]

private def finSixToEdgeFinFour : Fin 6 → (⊤ : SimpleGraph (Fin 4)).edgeSet
  | 0 => ⟨s(0, 1), by decide⟩ | 1 => ⟨s(0, 2), by decide⟩ | 2 => ⟨s(0, 3), by decide⟩
  | 3 => ⟨s(1, 2), by decide⟩ | 4 => ⟨s(1, 3), by decide⟩ | 5 => ⟨s(2, 3), by decide⟩

private def edgeSym2ToFin6 (e : Sym2 (Fin 4)) : Fin 6 :=
  if e = s(0, 1) then 0 else if e = s(0, 2) then 1 else if e = s(0, 3) then 2
  else if e = s(1, 2) then 3 else if e = s(1, 3) then 4 else 5

private lemma finSixToEdgeFinFour_edgeSym2ToFin6 (e : Sym2 (Fin 4))
    (he : e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet) :
    (finSixToEdgeFinFour (edgeSym2ToFin6 e)).val = e := by
  induction e using Sym2.ind with
  | _ i j => fin_cases i <;> fin_cases j <;> simp at he <;> decide

private def finSixEquivEdgeFinFour : Fin 6 ≃ (⊤ : SimpleGraph (Fin 4)).edgeSet where
  toFun := finSixToEdgeFinFour
  invFun e := edgeSym2ToFin6 e.val
  left_inv i := by fin_cases i <;> decide
  right_inv e := Subtype.ext (finSixToEdgeFinFour_edgeSym2ToFin6 e.val e.property)

private lemma injective_comp_finFour_iff_nodup {C : TopEdgeLabeling V K} (f : Fin 4 ↪ V) :
    Function.Injective (fun e : (⊤ : SimpleGraph (Fin 4)).edgeSet ↦
      C ⟨Sym2.map f e.val, mem_edgeSet_top_map f e⟩) ↔
      ([C.get (f 0) (f 1) (f.injective.ne (by decide)),
        C.get (f 0) (f 2) (f.injective.ne (by decide)),
        C.get (f 0) (f 3) (f.injective.ne (by decide)),
        C.get (f 1) (f 2) (f.injective.ne (by decide)),
        C.get (f 1) (f 3) (f.injective.ne (by decide)),
        C.get (f 2) (f 3) (f.injective.ne (by decide))] : List K).Nodup := by
  let φ : Fin 6 → K := fun i ↦
    C ⟨Sym2.map f (finSixEquivEdgeFinFour i).val, mem_edgeSet_top_map f (finSixEquivEdgeFinFour i)⟩
  have hinj :
      Function.Injective (fun e : (⊤ : SimpleGraph (Fin 4)).edgeSet ↦
        C ⟨Sym2.map f e.val, mem_edgeSet_top_map f e⟩) ↔ Function.Injective φ := by
    refine ⟨fun h ↦ h.comp finSixEquivEdgeFinFour.injective, fun h e₁ e₂ heq ↦ ?_⟩
    obtain ⟨i₁, rfl⟩ := finSixEquivEdgeFinFour.surjective e₁
    obtain ⟨i₂, rfl⟩ := finSixEquivEdgeFinFour.surjective e₂
    exact congrArg finSixEquivEdgeFinFour (h heq)
  have hnodup : (List.ofFn φ).Nodup ↔ Function.Injective φ := by
    rw [List.Nodup, List.pairwise_ofFn]
    refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ h.ne hij.ne⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (h hlt)
    · rfl
    · exact absurd hij.symm (h hgt)
  have hlist :
      List.ofFn φ =
        [C.get (f 0) (f 1) (f.injective.ne (by decide)),
         C.get (f 0) (f 2) (f.injective.ne (by decide)),
         C.get (f 0) (f 3) (f.injective.ne (by decide)),
         C.get (f 1) (f 2) (f.injective.ne (by decide)),
         C.get (f 1) (f 3) (f.injective.ne (by decide)),
         C.get (f 2) (f 3) (f.injective.ne (by decide))] := by
    simp only [φ, List.ofFn_succ, List.ofFn_zero, Fin.isValue]; rfl
  rw [hinj, ← hnodup, hlist]

/-- On a linearly ordered vertex type, a complete-graph edge labeling `C` is rainbow-`K₄`-free
iff for every ordered quadruple `a < b < c < d`, the list of six pair colors
`[C(a, b), C(a, c), C(a, d), C(b, c), C(b, d), C(c, d)]` has a duplicate. -/
theorem rainbowCliqueFree_four_iff_nodup [LinearOrder V] {C : TopEdgeLabeling V K} :
    RainbowCliqueFree 4 C.labelGraph ↔
      ∀ a b c d : V, (hab : a < b) → (hbc : b < c) → (hcd : c < d) →
        ¬ ([C.get a b hab.ne, C.get a c (hab.trans hbc).ne,
            C.get a d (hab.trans (hbc.trans hcd)).ne,
            C.get b c hbc.ne, C.get b d (hbc.trans hcd).ne,
            C.get c d hcd.ne] : List K).Nodup := by
  classical
  rw [rainbowCliqueFree_labelGraph_iff]
  constructor
  · intro h a b c d hab hbc hcd
    have hac : a < c := hab.trans hbc
    have had : a < d := hac.trans hcd
    have hbd : b < d := hbc.trans hcd
    let f : Fin 4 ↪ V :=
      ⟨![a, b, c, d], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> dsimp at hij
        all_goals first | rfl |
          exact absurd hij hab.ne | exact absurd hij hac.ne | exact absurd hij had.ne |
          exact absurd hij hab.ne' | exact absurd hij hbc.ne | exact absurd hij hbd.ne |
          exact absurd hij hac.ne' | exact absurd hij hbc.ne' | exact absurd hij hcd.ne |
          exact absurd hij had.ne' | exact absurd hij hbd.ne' | exact absurd hij hcd.ne'⟩
    have hf := h f
    rw [injective_comp_finFour_iff_nodup] at hf
    change ¬ ([C.get a b hab.ne, C.get a c hac.ne, C.get a d had.ne,
      C.get b c hbc.ne, C.get b d hbd.ne, C.get c d hcd.ne] : List K).Nodup at hf
    exact hf
  · intro h f hf
    let s : Finset V := Finset.univ.image f
    have hs : s.card = 4 := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
    let g := s.orderEmbOfFin hs
    have hmem : ∀ i : Fin 4, ∃ j : Fin 4, f j = g i := fun i ↦
      let ⟨j, _, hj⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hs i)
      ⟨j, hj⟩
    let σFun : Fin 4 → Fin 4 := fun i ↦ (hmem i).choose
    have hσFun : ∀ i, f (σFun i) = g i := fun i ↦ (hmem i).choose_spec
    have hσ_inj : Function.Injective σFun := fun i j hij ↦
      g.injective ((hσFun i).symm.trans ((congrArg f hij).trans (hσFun j)))
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective σFun
      ((Fintype.bijective_iff_injective_and_card σFun).mpr ⟨hσ_inj, rfl⟩)
    let eEdge : (⊤ : SimpleGraph (Fin 4)).edgeSet → (⊤ : SimpleGraph (Fin 4)).edgeSet :=
      (Iso.completeGraph σ).toHom.mapEdgeSet
    have hcomp :
        (fun e : (⊤ : SimpleGraph (Fin 4)).edgeSet ↦
          C ⟨Sym2.map g.toEmbedding e.val, mem_edgeSet_top_map g.toEmbedding e⟩) =
          (fun e ↦ C ⟨Sym2.map f e.val, mem_edgeSet_top_map f e⟩) ∘ eEdge := by
      ext e; congr 1; apply Subtype.ext
      rcases e with ⟨e, _⟩
      induction e using Sym2.ind with
      | _ i j =>
        change Sym2.map g.toEmbedding s(i, j) = Sym2.map f (Sym2.map σ s(i, j))
        have hσ : ∀ k, f (σ k) = g k := fun k ↦ hσFun k
        simp [hσ i, hσ j]
    have hg_inj :
        Function.Injective fun e : (⊤ : SimpleGraph (Fin 4)).edgeSet ↦
          C ⟨Sym2.map g.toEmbedding e.val, mem_edgeSet_top_map g.toEmbedding e⟩ := by
      rw [hcomp]
      exact hf.comp (Hom.mapEdgeSet.injective (Iso.completeGraph σ).toHom σ.injective)
    rw [injective_comp_finFour_iff_nodup] at hg_inj
    exact h (g 0) (g 1) (g 2) (g 3)
      (g.strictMono (by decide)) (g.strictMono (by decide)) (g.strictMono (by decide)) hg_inj

private lemma labelGraph_pullback_equiv (C : TopEdgeLabeling V K) (e : V' ≃ V) (c : K) :
    (pullback C e.toEmbedding).labelGraph c = (C.labelGraph c).comap e := by
  ext x y
  simp only [TopEdgeLabeling.labelGraph_adj, comap_adj]
  exact ⟨fun ⟨hxy, hcol⟩ ↦ ⟨e.injective.ne hxy, hcol⟩,
    fun ⟨hxy, hcol⟩ ↦ ⟨e.injective.ne_iff.mp hxy, hcol⟩⟩

/-- Pulling back a complete-graph edge labeling along a vertex equivalence `e : V' ≃ V` preserves
and reflects rainbow copies of any pattern graph `H`. -/
theorem hasRainbowCopy_pullback_equiv_iff {W : Type*} {H : SimpleGraph W}
    {C : TopEdgeLabeling V K} (e : V' ≃ V) :
    HasRainbowCopy H (pullback C e.toEmbedding).labelGraph ↔ HasRainbowCopy H C.labelGraph := by
  have hfun : (pullback C e.toEmbedding).labelGraph = fun c ↦ (C.labelGraph c).comap e :=
    funext fun c ↦ labelGraph_pullback_equiv C e c
  rw [hfun]
  exact hasRainbowCopy_comap_iff e

/-- Pulling back a complete-graph edge labeling along a vertex equivalence `e : V' ≃ V` preserves
and reflects rainbow-`q`-clique-freeness. -/
theorem rainbowCliqueFree_pullback_equiv_iff {q : ℕ} {C : TopEdgeLabeling V K} (e : V' ≃ V) :
    RainbowCliqueFree q (pullback C e.toEmbedding).labelGraph ↔
      RainbowCliqueFree q C.labelGraph := by
  rw [rainbowCliqueFree_iff, rainbowCliqueFree_iff, hasRainbowCopy_pullback_equiv_iff]

/-- Post-composing a complete-graph edge labeling with an injective color map `g : K → K'`
preserves and reflects rainbow copies of any pattern graph `H`. -/
theorem hasRainbowCopy_compRight_iff_of_injective {W : Type*} {H : SimpleGraph W}
    {C : TopEdgeLabeling V K} {g : K → K'} (hg : Function.Injective g) :
    HasRainbowCopy H (C.compRight g).labelGraph ↔ HasRainbowCopy H C.labelGraph := by
  simp only [hasRainbowCopy_labelGraph_iff]
  refine exists_congr fun f ↦ ?_
  change Function.Injective
      (g ∘ fun e : H.edgeSet ↦ C ⟨Sym2.map f e.val, mem_edgeSet_top_map f e⟩) ↔
    _
  exact ⟨fun h ↦ h.of_comp, fun h ↦ hg.comp h⟩

/-- Post-composing a complete-graph edge labeling with an injective color map `g : K → K'`
preserves and reflects rainbow-`q`-clique-freeness. -/
theorem rainbowCliqueFree_compRight_iff_of_injective {q : ℕ} {C : TopEdgeLabeling V K}
    {g : K → K'} (hg : Function.Injective g) :
    RainbowCliqueFree q (C.compRight g).labelGraph ↔ RainbowCliqueFree q C.labelGraph := by
  rw [rainbowCliqueFree_iff, rainbowCliqueFree_iff, hasRainbowCopy_compRight_iff_of_injective hg]

end RainbowBridges

end TopEdgeLabeling

/-! ### 4. Lexicographic Blowups and Iterated Powers -/

namespace TopEdgeLabeling

section LexProd

variable {V₁ V₂ K : Type*}

private lemma lexProd_symm_aux (C₁ : TopEdgeLabeling V₁ K) (C₂ : TopEdgeLabeling V₂ K)
    [DecidableEq V₁] (x y : V₁ × V₂) (hxy : (⊤ : SimpleGraph (V₁ × V₂)).Adj x y) :
    (if h1 : y.1 = x.1 then C₂.get y.2 x.2 fun h2 ↦ hxy.symm.ne (Prod.ext h1 h2)
      else C₁.get y.1 x.1 h1) =
    if h1 : x.1 = y.1 then C₂.get x.2 y.2 fun h2 ↦ hxy.ne (Prod.ext h1 h2)
      else C₁.get x.1 y.1 h1 := by
  by_cases h1 : x.1 = y.1
  · have h1' : y.1 = x.1 := h1.symm
    rw [dite_eq_left h1', dite_eq_left h1]
    exact EdgeLabeling.get_comm x.2 y.2 _
  · have h1' : y.1 ≠ x.1 := Ne.symm h1
    rw [dite_eq_right h1', dite_eq_right h1]
    exact EdgeLabeling.get_comm x.1 y.1 _

/-- The **lexicographic blowup** (lexicographic product) `C₁.lexProd C₂` of two complete-graph
edge labelings `C₁ : TopEdgeLabeling V₁ K` and `C₂ : TopEdgeLabeling V₂ K` colors edges between
distinct fibers by `C₁` and edges within a fiber `{u₁} × V₂` by `C₂`. -/
noncomputable def lexProd (C₁ : TopEdgeLabeling V₁ K) (C₂ : TopEdgeLabeling V₂ K) :
    TopEdgeLabeling (V₁ × V₂) K := by
  classical
  exact EdgeLabeling.mk
    (fun x y (hxy : (⊤ : SimpleGraph (V₁ × V₂)).Adj x y) ↦
      if h1 : x.1 = y.1 then C₂.get x.2 y.2 fun h2 ↦ hxy.ne (Prod.ext h1 h2)
      else C₁.get x.1 y.1 h1)
    (lexProd_symm_aux C₁ C₂)

/-- Definitional expansion of `SimpleGraph.TopEdgeLabeling.lexProd` at a vertex pair. -/
theorem lexProd_def (C₁ : TopEdgeLabeling V₁ K) (C₂ : TopEdgeLabeling V₂ K)
    [DecidableEq V₁] (x y : V₁ × V₂) (hxy : x ≠ y) :
    (C₁.lexProd C₂).get x y hxy =
      if h1 : x.1 = y.1 then C₂.get x.2 y.2 fun h2 ↦ hxy (Prod.ext h1 h2)
      else C₁.get x.1 y.1 h1 := by
  classical
  rw [lexProd, EdgeLabeling.get_mk]
  split_ifs with h1 <;> rfl

/-- Within a single fiber (`x.1 = y.1`), `C₁.lexProd C₂` evaluates via `C₂`. -/
@[simp, grind =]
theorem lexProd_get_of_fst_eq (C₁ : TopEdgeLabeling V₁ K) (C₂ : TopEdgeLabeling V₂ K)
    {x y : V₁ × V₂} (hxy : x ≠ y) (h1 : x.1 = y.1) :
    (C₁.lexProd C₂).get x y hxy = C₂.get x.2 y.2 fun h2 ↦ hxy (Prod.ext h1 h2) := by
  classical
  rw [lexProd_def, dite_eq_left h1]

/-- Between distinct fibers (`x.1 ≠ y.1`), `C₁.lexProd C₂` evaluates via `C₁`. -/
@[simp, grind =]
theorem lexProd_get_of_fst_ne (C₁ : TopEdgeLabeling V₁ K) (C₂ : TopEdgeLabeling V₂ K)
    {x y : V₁ × V₂} (hxy : x ≠ y) (h1 : x.1 ≠ y.1) :
    (C₁.lexProd C₂).get x y hxy = C₁.get x.1 y.1 h1 := by
  classical
  rw [lexProd_def, dite_eq_right h1]

/-- Adjacency characterization for a color class of `C₁.lexProd C₂`. -/
theorem lexProd_labelGraph_adj (C₁ : TopEdgeLabeling V₁ K) (C₂ : TopEdgeLabeling V₂ K)
    {c : K} {x y : V₁ × V₂} :
    ((C₁.lexProd C₂).labelGraph c).Adj x y ↔
      (x.1 = y.1 ∧ (C₂.labelGraph c).Adj x.2 y.2) ∨ (C₁.labelGraph c).Adj x.1 y.1 := by
  classical
  rw [TopEdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨hxy, hcol⟩
    by_cases h1 : x.1 = y.1
    · refine Or.inl ⟨h1, (TopEdgeLabeling.labelGraph_adj x.2 y.2).mpr
        ⟨fun h2 ↦ hxy (Prod.ext h1 h2), ?_⟩⟩
      rwa [lexProd_get_of_fst_eq C₁ C₂ hxy h1] at hcol
    · refine Or.inr ((TopEdgeLabeling.labelGraph_adj x.1 y.1).mpr ⟨h1, ?_⟩)
      rwa [lexProd_get_of_fst_ne C₁ C₂ hxy h1] at hcol
  · rintro (⟨h1, h2⟩ | h1)
    · obtain ⟨hx2, hcol⟩ := (TopEdgeLabeling.labelGraph_adj x.2 y.2).mp h2
      have hxy : x ≠ y := fun h ↦ hx2 (congrArg Prod.snd h)
      refine ⟨hxy, ?_⟩
      rwa [lexProd_get_of_fst_eq C₁ C₂ hxy h1]
    · obtain ⟨hx1, hcol⟩ := (TopEdgeLabeling.labelGraph_adj x.1 y.1).mp h1
      have hxy : x ≠ y := fun h ↦ hx1 (congrArg Prod.fst h)
      refine ⟨hxy, ?_⟩
      rwa [lexProd_get_of_fst_ne C₁ C₂ hxy hx1]

/-- Equivalence decomposing the neighborhood of `(u₁, u₂)` in color `c` of `C₁.lexProd C₂` into
between-fiber neighbors and within-fiber neighbors. -/
noncomputable def lexProdNeighborSetEquiv (C₁ : TopEdgeLabeling V₁ K) (C₂ : TopEdgeLabeling V₂ K)
    (c : K) (u₁ : V₁) (u₂ : V₂) :
    ((C₁.lexProd C₂).labelGraph c).neighborSet (u₁, u₂) ≃
      ((C₁.labelGraph c).neighborSet u₁ × V₂) ⊕ (C₂.labelGraph c).neighborSet u₂ := by
  classical
  refine
    { toFun := fun v ↦
        if h1 : u₁ = v.val.1 then
          Sum.inr ⟨v.val.2, by
            rcases (lexProd_labelGraph_adj C₁ C₂).mp v.property with ⟨_, h2⟩ | hbad
            · exact h2
            · exact absurd h1 ((C₁.labelGraph c).ne_of_adj hbad)⟩
        else
          Sum.inl (⟨v.val.1, by
            rcases (lexProd_labelGraph_adj C₁ C₂).mp v.property with ⟨h1', _⟩ | hgood
            · exact absurd h1' h1
            · exact hgood⟩, v.val.2)
      invFun := fun
        | Sum.inl (v₁, v₂) => ⟨(v₁.val, v₂), (lexProd_labelGraph_adj C₁ C₂).mpr
            (Or.inr v₁.property)⟩
        | Sum.inr v₂ => ⟨(u₁, v₂.val), (lexProd_labelGraph_adj C₁ C₂).mpr
            (Or.inl ⟨rfl, v₂.property⟩)⟩
      left_inv := fun ⟨⟨v₁, v₂⟩, hv⟩ ↦ by
        dsimp only
        by_cases h1 : u₁ = v₁
        · rw [dite_eq_left h1]; exact Subtype.ext (Prod.ext h1 rfl)
        · rw [dite_eq_right h1]
      right_inv := fun
        | Sum.inl (⟨v₁, hv₁⟩, v₂) => by
          dsimp only; rw [dite_eq_right ((C₁.labelGraph c).ne_of_adj hv₁)]
        | Sum.inr ⟨v₂, hv₂⟩ => by
          dsimp only; rw [dite_eq_left rfl] }

/-- Evaluation of `(lexProdNeighborSetEquiv C₁ C₂ c u₁ u₂).symm` on between-fiber neighbors. -/
@[simp, grind =]
theorem lexProdNeighborSetEquiv_symm_inl (C₁ : TopEdgeLabeling V₁ K) (C₂ : TopEdgeLabeling V₂ K)
    (c : K) (u₁ : V₁) (u₂ : V₂) (v₁ : (C₁.labelGraph c).neighborSet u₁) (v₂ : V₂) :
    ((lexProdNeighborSetEquiv C₁ C₂ c u₁ u₂).symm (Sum.inl (v₁, v₂)) : V₁ × V₂) =
      (v₁.val, v₂) := by
  dsimp [lexProdNeighborSetEquiv]

/-- Evaluation of `(lexProdNeighborSetEquiv C₁ C₂ c u₁ u₂).symm` on within-fiber neighbors. -/
@[simp, grind =]
theorem lexProdNeighborSetEquiv_symm_inr (C₁ : TopEdgeLabeling V₁ K) (C₂ : TopEdgeLabeling V₂ K)
    (c : K) (u₁ : V₁) (u₂ : V₂) (v₂ : (C₂.labelGraph c).neighborSet u₂) :
    ((lexProdNeighborSetEquiv C₁ C₂ c u₁ u₂).symm (Sum.inr v₂) : V₁ × V₂) =
      (u₁, v₂.val) := by
  dsimp [lexProdNeighborSetEquiv]

end LexProd

end TopEdgeLabeling

namespace EdgeLabeling

/-- The lexicographic product of a `t₁`-regular coloring `C₁` and a `t₂`-regular coloring `C₂`
(with `Finite V₂`) is `(t₁ * Nat.card V₂ + t₂)`-regular. -/
theorem IsRegularColoring.lexProd {V₁ V₂ K : Type*} [Finite V₂]
    {C₁ : TopEdgeLabeling V₁ K} {C₂ : TopEdgeLabeling V₂ K} {t₁ t₂ : ℕ}
    (h₁ : C₁.IsRegularColoring t₁) (h₂ : C₂.IsRegularColoring t₂) :
    (C₁.lexProd C₂).IsRegularColoring (t₁ * Nat.card V₂ + t₂) := by
  rw [isRegularColoring_iff_encard]
  intro c ⟨u₁, u₂⟩
  have h1 : ENat.card ((C₁.labelGraph c).neighborSet u₁) = t₁ := by
    rw [ENat.card_coe_set_eq]; exact (isRegularColoring_iff_encard.mp h₁) c u₁
  have h2 : ENat.card ((C₂.labelGraph c).neighborSet u₂) = t₂ := by
    rw [ENat.card_coe_set_eq]; exact (isRegularColoring_iff_encard.mp h₂) c u₂
  rw [← ENat.card_coe_set_eq,
    ENat.card_congr (TopEdgeLabeling.lexProdNeighborSetEquiv C₁ C₂ c u₁ u₂),
    ENat.card_sum, ENat.card_prod, h1, h2, ENat.card_eq_coe_natCard]
  push_cast
  rfl

/-- The lexicographic product of two balanced complete-graph edge colorings (with finite second
factor) is balanced. -/
theorem IsBalanced.lexProd {V₁ V₂ K : Type*} [Finite V₂]
    {C₁ : TopEdgeLabeling V₁ K} {C₂ : TopEdgeLabeling V₂ K}
    (h₁ : C₁.IsBalanced) (h₂ : C₂.IsBalanced) :
    (C₁.lexProd C₂).IsBalanced := by
  obtain ⟨t₁, ht₁⟩ := h₁
  obtain ⟨t₂, ht₂⟩ := h₂
  exact (ht₁.lexProd ht₂).isBalanced

end EdgeLabeling

/-- Lexicographic blowup preserves rainbow-`q`-clique-freeness: if neither `C₁` nor `C₂` contains
a rainbow `K_q`, then `C₁.lexProd C₂` contains no rainbow `K_q`. -/
theorem RainbowCliqueFree.lexProd {V₁ V₂ K : Type*} {q : ℕ}
    {C₁ : TopEdgeLabeling V₁ K} {C₂ : TopEdgeLabeling V₂ K}
    (h₁ : RainbowCliqueFree q C₁.labelGraph) (h₂ : RainbowCliqueFree q C₂.labelGraph) :
    RainbowCliqueFree q (C₁.lexProd C₂).labelGraph := by
  classical
  rw [TopEdgeLabeling.rainbowCliqueFree_labelGraph_iff] at h₁ h₂ ⊢
  intro f hf
  by_cases hinj1 : Function.Injective (Prod.fst ∘ f)
  · let f₁ : Fin q ↪ V₁ := ⟨Prod.fst ∘ f, hinj1⟩
    have hcol : ∀ e : (⊤ : SimpleGraph (Fin q)).edgeSet,
        (C₁.lexProd C₂) ⟨Sym2.map f e.val, TopEdgeLabeling.mem_edgeSet_top_map f e⟩ =
          C₁ ⟨Sym2.map f₁ e.val, TopEdgeLabeling.mem_edgeSet_top_map f₁ e⟩ := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ i j =>
        have hne : (f i).1 ≠ (f j).1 := hinj1.ne (by simpa using he)
        change (C₁.lexProd C₂).get (f i) (f j) (f.injective.ne (by simpa using he)) =
          C₁.get (f i).1 (f j).1 hne
        exact TopEdgeLabeling.lexProd_get_of_fst_ne C₁ C₂ _ hne
    exact h₁ f₁ fun e₁ e₂ heq ↦ hf ((hcol e₁).trans (heq.trans (hcol e₂).symm))
  · simp only [Function.Injective, Function.comp_apply, not_forall] at hinj1
    obtain ⟨i, j, hfi_eq, hij⟩ := hinj1
    by_cases hconst : ∀ k : Fin q, (f k).1 = (f i).1
    · have hinj2 : Function.Injective (Prod.snd ∘ f) := fun a b hab ↦
        f.injective (Prod.ext ((hconst a).trans (hconst b).symm) hab)
      let f₂ : Fin q ↪ V₂ := ⟨Prod.snd ∘ f, hinj2⟩
      have hcol : ∀ e : (⊤ : SimpleGraph (Fin q)).edgeSet,
          (C₁.lexProd C₂) ⟨Sym2.map f e.val, TopEdgeLabeling.mem_edgeSet_top_map f e⟩ =
            C₂ ⟨Sym2.map f₂ e.val, TopEdgeLabeling.mem_edgeSet_top_map f₂ e⟩ := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          have heq1 : (f a).1 = (f b).1 := (hconst a).trans (hconst b).symm
          change (C₁.lexProd C₂).get (f a) (f b) (f.injective.ne (by simpa using he)) =
            C₂.get (f a).2 (f b).2 _
          exact TopEdgeLabeling.lexProd_get_of_fst_eq C₁ C₂ _ heq1
      exact h₂ f₂ fun e₁ e₂ heq ↦ hf ((hcol e₁).trans (heq.trans (hcol e₂).symm))
    · push Not at hconst
      obtain ⟨k, hk⟩ := hconst
      have hki : k ≠ i := fun h ↦ hk (congrArg (fun x ↦ (f x).1) h)
      have hkj : k ≠ j := fun h ↦ hk ((congrArg (fun x ↦ (f x).1) h).trans hfi_eq.symm)
      let e₁ : (⊤ : SimpleGraph (Fin q)).edgeSet := ⟨s(i, k), hki.symm⟩
      let e₂ : (⊤ : SimpleGraph (Fin q)).edgeSet := ⟨s(j, k), hkj.symm⟩
      have he12 : e₁ ≠ e₂ := fun h ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hij', _⟩ | ⟨hik', _⟩
        · exact hij hij'
        · exact hki.symm hik'
      have hcol :
          (C₁.lexProd C₂) ⟨Sym2.map f e₁.val, TopEdgeLabeling.mem_edgeSet_top_map f e₁⟩ =
            (C₁.lexProd C₂) ⟨Sym2.map f e₂.val, TopEdgeLabeling.mem_edgeSet_top_map f e₂⟩ := by
        have h1ne : (f i).1 ≠ (f k).1 := Ne.symm hk
        have h2ne : (f j).1 ≠ (f k).1 := fun h ↦ hk (hfi_eq.trans h).symm
        change (C₁.lexProd C₂).get (f i) (f k) (f.injective.ne hki.symm) =
          (C₁.lexProd C₂).get (f j) (f k) (f.injective.ne hkj.symm)
        rw [TopEdgeLabeling.lexProd_get_of_fst_ne C₁ C₂ _ h1ne,
          TopEdgeLabeling.lexProd_get_of_fst_ne C₁ C₂ _ h2ne]
        simp only [EdgeLabeling.get_eq, hfi_eq]
      exact he12 (hf hcol)

namespace TopEdgeLabeling

/-- **Iterated regular blowup.** Starting from a `t`-regular `ℓ`-coloring of `K_n` avoiding rainbow
`K_q`, the `k`-fold lexicographic blowup (`1 ≤ k`) produces a `(t * ∑ i ∈ Finset.range k, n ^ i)`-
regular `ℓ`-coloring of `K_{n^k}` avoiding rainbow `K_q`. -/
theorem exists_isRegularColoring_rainbowCliqueFree_pow {n ℓ q k t : ℕ} (hk : 1 ≤ k)
    (h : ∃ C : TopEdgeLabeling (Fin n) (Fin ℓ),
      C.IsRegularColoring t ∧ RainbowCliqueFree q C.labelGraph) :
    ∃ C' : TopEdgeLabeling (Fin (n ^ k)) (Fin ℓ),
      C'.IsRegularColoring (t * ∑ i ∈ Finset.range k, n ^ i) ∧
        RainbowCliqueFree q C'.labelGraph := by
  obtain ⟨C, hreg, hfree⟩ := h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    have hpow : 0 + 1 = 1 := zero_add 1
    let e : Fin (n ^ (0 + 1)) ≃ Fin n := finCongr (by rw [hpow, pow_one])
    refine ⟨pullback C e.toEmbedding, ?_, ?_⟩
    · have hsum : t * ∑ i ∈ Finset.range (0 + 1), n ^ i = t := by simp
      rw [hsum, isRegularColoring_pullback_equiv_iff]; exact hreg
    · rw [rainbowCliqueFree_pullback_equiv_iff]; exact hfree
  | succ m ih =>
    obtain ⟨Cm, hreg_m, hfree_m⟩ := ih (by omega)
    let e : Fin (n ^ (m + 1 + 1)) ≃ Fin (n ^ (m + 1)) × Fin n :=
      (finCongr (pow_succ n (m + 1))).trans finProdFinEquiv.symm
    refine ⟨pullback (Cm.lexProd C) e.toEmbedding, ?_, ?_⟩
    · have hdeg :
          (t * ∑ i ∈ Finset.range (m + 1), n ^ i) * Nat.card (Fin n) + t =
            t * ∑ i ∈ Finset.range (m + 1 + 1), n ^ i := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin]
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [pow_zero]
        have hpow : ∑ i ∈ Finset.range (m + 1), n ^ (i + 1) =
            (∑ i ∈ Finset.range (m + 1), n ^ i) * n := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ pow_succ n i
        rw [hpow]; ring
      rw [isRegularColoring_pullback_equiv_iff, ← hdeg]
      exact hreg_m.lexProd hreg
    · rw [rainbowCliqueFree_pullback_equiv_iff]
      exact hfree_m.lexProd hfree

/-- **Iterated balanced blowup (Axenovich–Clemen).** Starting from a balanced `ℓ`-coloring of
`K_n` avoiding rainbow `K_q`, for every `k ≥ 1` there exists a balanced `ℓ`-coloring of `K_{n^k}`
avoiding rainbow `K_q`. -/
theorem exists_isBalanced_rainbowCliqueFree_pow {n ℓ q k : ℕ} (hk : 1 ≤ k)
    (h : ∃ C : TopEdgeLabeling (Fin n) (Fin ℓ),
      C.IsBalanced ∧ RainbowCliqueFree q C.labelGraph) :
    ∃ C' : TopEdgeLabeling (Fin (n ^ k)) (Fin ℓ),
      C'.IsBalanced ∧ RainbowCliqueFree q C'.labelGraph := by
  obtain ⟨C, ⟨t, ht⟩, hfree⟩ := h
  obtain ⟨C', ht', hfree'⟩ := exists_isRegularColoring_rainbowCliqueFree_pow hk ⟨C, ht, hfree⟩
  exact ⟨C', ht'.isBalanced, hfree'⟩

end TopEdgeLabeling

/-! ### 5. Erdős–Tuza Rainbow Property and Concrete Witnesses -/

section ErdosTuza

/-- A simple graph `H : SimpleGraph W` has the **Erdős–Tuza rainbow property** if `W` is finite
and every sufficiently large balanced `|E(H)|`-edge-colored complete graph `K_n` contains a
rainbow copy of `H`. -/
def HasErdosTuzaRainbowProperty {W : Type*} (H : SimpleGraph W) : Prop :=
  Finite W ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard),
      C.IsBalanced → HasRainbowCopy H C.labelGraph

/-- Definitional expansion of `SimpleGraph.HasErdosTuzaRainbowProperty`. -/
theorem hasErdosTuzaRainbowProperty_def {W : Type*} (H : SimpleGraph W) :
    HasErdosTuzaRainbowProperty H =
      (Finite W ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard),
          C.IsBalanced → HasRainbowCopy H C.labelGraph) := by
  rfl

/-- Logical characterization of `SimpleGraph.HasErdosTuzaRainbowProperty`. -/
theorem hasErdosTuzaRainbowProperty_iff {W : Type*} {H : SimpleGraph W} :
    HasErdosTuzaRainbowProperty H ↔
      Finite W ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard),
          C.IsBalanced → HasRainbowCopy H C.labelGraph :=
  Iff.rfl

private lemma hasErdosTuzaRainbowProperty_of_iso {W W' : Type*}
    {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e : H ≃g H') (hH : HasErdosTuzaRainbowProperty H) :
    HasErdosTuzaRainbowProperty H' := by
  obtain ⟨hfin, N, hN⟩ := hH
  refine ⟨Finite.of_equiv W e.toEquiv, N, fun n hn C' hC' ↦ ?_⟩
  let g : Fin H'.edgeSet.ncard ≃ Fin H.edgeSet.ncard := finCongr e.ncard_edgeSet_eq.symm
  let C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard) := C'.compRight g
  have hcopy := hN n hn C ((EdgeLabeling.isBalanced_compRight_iff g).mpr hC')
  rw [hasRainbowCopy_congr_left e] at hcopy
  exact (TopEdgeLabeling.hasRainbowCopy_compRight_iff_of_injective g.injective).mp hcopy

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasErdosTuzaRainbowProperty`. -/
theorem Iso.hasErdosTuzaRainbowProperty_iff {W W' : Type*}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') :
    HasErdosTuzaRainbowProperty H ↔ HasErdosTuzaRainbowProperty H' :=
  ⟨hasErdosTuzaRainbowProperty_of_iso e, hasErdosTuzaRainbowProperty_of_iso e.symm⟩

/-- The **Erdős–Tuza rainbow subgraph question**: does every finite simple graph `H` satisfy
`HasErdosTuzaRainbowProperty H` (i.e., must every sufficiently large balanced `|E(H)|`-colored
complete graph contain a rainbow copy of `H`)? -/
def ErdosTuzaQuestion : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), HasErdosTuzaRainbowProperty H

/-- Definitional expansion of `SimpleGraph.ErdosTuzaQuestion`. -/
theorem erdosTuzaQuestion_def :
    ErdosTuzaQuestion =
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W), HasErdosTuzaRainbowProperty H := by
  rfl

/-- Logical characterization of `SimpleGraph.ErdosTuzaQuestion`. -/
theorem erdosTuzaQuestion_iff :
    ErdosTuzaQuestion ↔
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W), HasErdosTuzaRainbowProperty H :=
  Iff.rfl

/-- Universe-polymorphic transfer for `SimpleGraph.ErdosTuzaQuestion`. -/
theorem ErdosTuzaQuestion.hasErdosTuzaRainbowProperty.{u}
    (hq : ErdosTuzaQuestion) {W : Type u} [Finite W] (H : SimpleGraph W) :
    HasErdosTuzaRainbowProperty H := by
  let e₀ : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let e : H ≃g (H.map e₀.toEmbedding) :=
    { toEquiv := e₀
      map_rel_iff' := by intro _ _; exact map_adj_apply (f := e₀.toEmbedding) }
  exact (e.hasErdosTuzaRainbowProperty_iff).mpr (hq (Fin (Nat.card W)) (H.map e₀.toEmbedding))

end ErdosTuza

section Witnesses

/-- Base-case witness: the single edge `K₂` (`⊤ : SimpleGraph (Fin 2)`) satisfies the Erdős–Tuza
rainbow property with threshold `N = 2`. -/
theorem hasErdosTuzaRainbowProperty_top_fin_two :
    HasErdosTuzaRainbowProperty (⊤ : SimpleGraph (Fin 2)) := by
  refine ⟨inferInstance, 2, fun n hn C _ ↦ ?_⟩
  rw [TopEdgeLabeling.hasRainbowCopy_labelGraph_iff]
  let f : Fin 2 ↪ Fin n :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hn⟩, fun i j hij ↦ Fin.ext (Fin.mk.inj hij)⟩
  have hsub : Subsingleton ((⊤ : SimpleGraph (Fin 2)).edgeSet) := by
    refine ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext ?_⟩
    dsimp only
    induction e₁ using Sym2.ind with
    | _ i₁ j₁ =>
      induction e₂ using Sym2.ind with
      | _ i₂ j₂ =>
        fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
          simp at he₁ he₂ <;> decide
  exact ⟨f, Function.injective_of_subsingleton _⟩

/-- Every `2`-coloring of `K₄` fails to be balanced, since `2 ∤ 4 - 1`. -/
theorem not_isBalanced_top_fin_four_fin_two (C : TopEdgeLabeling (Fin 4) (Fin 2)) :
    ¬ C.IsBalanced := fun hbal ↦
  (by decide : ¬ (Fintype.card (Fin 2) ∣ Fintype.card (Fin 4) - 1))
    (TopEdgeLabeling.IsBalanced.card_dvd_card_sub_one hbal)

/-- Positive `[Nontrivial]` witness: `K₄` admits a concrete balanced `1`-regular `3`-coloring
(matching opposite pairs of edges), which is also rainbow-`K₄`-free. -/
theorem exists_nontrivial_isBalanced_fin_four :
    ∃ C : TopEdgeLabeling (Fin 4) (Fin 3),
      C.IsRegularColoring 1 ∧ C.IsBalanced ∧ RainbowCliqueFree 4 C.labelGraph := by
  let col : Fin 4 → Fin 4 → Fin 3 := fun x y ↦
    if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then 0
    else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) then 1
    else 2
  let C : TopEdgeLabeling (Fin 4) (Fin 3) :=
    EdgeLabeling.mk (fun x y _ ↦ col x y) (fun x y _ ↦ by fin_cases x <;> fin_cases y <;> decide)
  have hreg : C.IsRegularColoring 1 := by
    rw [EdgeLabeling.isRegularColoring_iff_encard]
    intro c v
    rw [Nat.cast_one, Set.encard_eq_one]
    fin_cases c <;> fin_cases v
    · exact ⟨1, by ext u; fin_cases u <;> decide⟩
    · exact ⟨0, by ext u; fin_cases u <;> decide⟩
    · exact ⟨3, by ext u; fin_cases u <;> decide⟩
    · exact ⟨2, by ext u; fin_cases u <;> decide⟩
    · exact ⟨2, by ext u; fin_cases u <;> decide⟩
    · exact ⟨3, by ext u; fin_cases u <;> decide⟩
    · exact ⟨0, by ext u; fin_cases u <;> decide⟩
    · exact ⟨1, by ext u; fin_cases u <;> decide⟩
    · exact ⟨3, by ext u; fin_cases u <;> decide⟩
    · exact ⟨2, by ext u; fin_cases u <;> decide⟩
    · exact ⟨1, by ext u; fin_cases u <;> decide⟩
    · exact ⟨0, by ext u; fin_cases u <;> decide⟩
  exact ⟨C, hreg, hreg.isBalanced, rainbowCliqueFree_of_card_lt_choose (by decide)⟩

/-- Negative `[Nontrivial]` witness: a concrete surjective `2`-coloring of `K₄` is not balanced. -/
theorem exists_nontrivial_not_isBalanced_fin_four :
    ∃ C : TopEdgeLabeling (Fin 4) (Fin 2), ¬ C.IsBalanced :=
  ⟨EdgeLabeling.mk (fun x y _ ↦ if x = 0 ∨ y = 0 then 0 else 1)
    (fun x y _ ↦ by fin_cases x <;> fin_cases y <;> decide),
    not_isBalanced_top_fin_four_fin_two _⟩

end Witnesses

end SimpleGraph

end
