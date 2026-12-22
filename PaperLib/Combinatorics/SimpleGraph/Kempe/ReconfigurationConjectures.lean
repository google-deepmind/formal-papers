module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.Defs
public import PaperLib.Combinatorics.SimpleGraph.Recoloring
public import PaperLib.Combinatorics.SimpleGraph.DPColoring
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.FunLike.Fintype

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# List and Correspondence Reconfiguration Graphs, Glauber Dynamics, and Open Conjectures

This module formalizes list-colouring and correspondence-colouring reconfiguration graphs
(`SimpleGraph.listColoringGraph`, `SimpleGraph.unfrozenListColoringGraph`,
`SimpleGraph.DPCover.recoloringGraph`, `SimpleGraph.DPCover.unfrozenRecoloringGraph`), the
single-site Glauber dynamics transition matrix for proper list colourings
(`SimpleGraph.listGlauberMatrix`), and canonical open conjectures on linear reconfiguration diameter
and rapid mixing posed by Cambie, Cames van Batenburg, Cranston, van den Heuvel, and Kang (2025):

- `SimpleGraph.ListColoringRapidMixingConjecture`: rapid mixing of Glauber dynamics for proper
  `L`-list colourings whenever `|L(v)| ≥ deg(v) + 2` for every vertex `v`.
- `SimpleGraph.KeyLemmaLinearDiamConjecture`: `O(n)` diameter of `listColoringGraph G L` for
  connected graphs with `δ(G) ≥ 3`, `+1`-lists everywhere, and a `+2`-list at some vertex.
- `SimpleGraph.UnfrozenLinearDiamConjecture`: `O(n)` diameter of `unfrozenListColoringGraph G L`
  for connected graphs with `δ(G) ≥ 3` and `+1`-lists everywhere.
- `SimpleGraph.BoundedDegTwoLinearDiamConjecture`: `O((t + 1) n)` diameter of
  `unfrozenListColoringGraph G L` for connected graphs with `Δ(G) ≥ 3`, `+1`-lists everywhere, and
  no path of degree-`2` vertices of length exceeding `t`.
- `SimpleGraph.DPKeyLemmaLinearDiamConjecture`: `O(n)` diameter of `DPCover.recoloringGraph C` for
  connected graphs with `δ(G) ≥ 3`, `(deg(v) + 1)`-fold correspondence covers, and a
  `(deg(w) + 2)`-fold fiber.

## Main declarations

- **List reconfiguration graphs**: `SimpleGraph.listColoringGraph`,
  `SimpleGraph.listColoringGraphIso`, `SimpleGraph.unfrozenListColoringGraph`,
  `SimpleGraph.unfrozenListColoringGraphIso`.
- **List-colouring Glauber dynamics**: `SimpleGraph.listGlauberStep`,
  `SimpleGraph.listGlauberMatrix`, `SimpleGraph.listGlauberMatrix_symm`,
  `SimpleGraph.listGlauberMatrix_isStochasticMatrix`,
  `SimpleGraph.listGlauberMatrix_isReversibleMeasure`.
- **Correspondence reconfiguration graphs**: `SimpleGraph.DPCover.Coloring`,
  `SimpleGraph.DPCover.Coloring.recolorVertex`, `SimpleGraph.DPCover.recoloringGraph`,
  `SimpleGraph.DPCover.unfrozenRecoloringGraph`,
  `SimpleGraph.DPCover.isIsolated_recoloringGraph_iff`.
- **Canonical open conjectures & implications**: `SimpleGraph.ListColoringRapidMixingConjecture`,
  `SimpleGraph.KeyLemmaLinearDiamConjecture`, `SimpleGraph.UnfrozenLinearDiamConjecture`,
  `SimpleGraph.BoundedDegTwoLinearDiamConjecture`, `SimpleGraph.DPKeyLemmaLinearDiamConjecture`,
  `SimpleGraph.boundedDegTwoLinearDiamConjecture_implies_unfrozenLinearDiamConjecture`,
  `SimpleGraph.unfrozenLinearDiamConjecture_implies_keyLemmaLinearDiamConjecture`.

## References

* Stijn Cambie, Wouter Cames van Batenburg, Daniel W. Cranston, Jan van den Heuvel, Ross J.
  Kang, *Reconfiguration of List Colourings*, arXiv:2505.08020 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open scoped BigOperators Finset Matrix
open Finset ProbabilityTheory

namespace SimpleGraph

/-! ### 1. List-Colouring Reconfiguration Graphs -/

section ListReconfigGraphs

variable {V W α : Type*}

/-- The *list-colouring reconfiguration graph* of `G` with list assignment `L`, induced on all
proper `L`-colourings of `G`. -/
def listColoringGraph (G : SimpleGraph V) (L : V → Finset α) :
    SimpleGraph {c : G.Coloring α // c.RespectsList L} :=
  (G.recoloringGraph α).induce {c : G.Coloring α | c.RespectsList L}

/-- Definitional expansion of `SimpleGraph.listColoringGraph`. -/
lemma listColoringGraph_def (G : SimpleGraph V) (L : V → Finset α) :
    G.listColoringGraph L =
      (G.recoloringGraph α).induce {c : G.Coloring α | c.RespectsList L} := rfl

/-- Adjacency characterization of `SimpleGraph.listColoringGraph`. -/
@[simp, grind =]
theorem listColoringGraph_adj {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : {c : G.Coloring α // c.RespectsList L}} :
    (G.listColoringGraph L).Adj c₁ c₂ ↔
      c₁.val ≠ c₂.val ∧ ∃ v : V, ∀ w : V, w ≠ v → c₁.val w = c₂.val w := Iff.rfl

/-- Graph isomorphism between list-colouring reconfiguration graphs induced by `e : G ≃g G'`. -/
def listColoringGraphIso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (L' : W → Finset α) : G.listColoringGraph (L' ∘ e) ≃g G'.listColoringGraph L' where
  toFun c := ⟨c.val.comap e.symm.toHom, fun w ↦ by simpa using c.property (e.symm w)⟩
  invFun c' := ⟨c'.val.comap e.toHom, fun v ↦ c'.property (e v)⟩
  left_inv c := Subtype.ext (by ext v; simp)
  right_inv c' := Subtype.ext (by ext w; simp)
  map_rel_iff' {c₁ c₂} := by
    simp only [listColoringGraph_adj, ne_eq]
    constructor
    · rintro ⟨hne, w, hw⟩
      refine ⟨fun heq ↦ hne ?_, e.symm w, fun v hv ↦ ?_⟩
      · ext u; exact DFunLike.congr_fun heq (e.symm u)
      · have h1 := hw (e v) fun h' ↦ hv (by simp [← h'])
        simpa using h1
    · rintro ⟨hne, v, hv⟩
      refine ⟨fun heq ↦ hne ?_, e v, fun w hw ↦ ?_⟩
      · ext u; simpa using DFunLike.congr_fun heq (e u)
      · exact hv (e.symm w) fun h' ↦ hw (by simp [← h'])

/-- The *unfrozen list-colouring reconfiguration graph* of `G` with list assignment `L`, induced
by all non-isolated vertices of `G.listColoringGraph L`. -/
def unfrozenListColoringGraph (G : SimpleGraph V) (L : V → Finset α) :
    SimpleGraph {c : {c : G.Coloring α // c.RespectsList L} //
      ¬ (G.listColoringGraph L).IsIsolated c} :=
  (G.listColoringGraph L).induce {c | ¬ (G.listColoringGraph L).IsIsolated c}

/-- Definitional expansion of `SimpleGraph.unfrozenListColoringGraph`. -/
lemma unfrozenListColoringGraph_def (G : SimpleGraph V) (L : V → Finset α) :
    G.unfrozenListColoringGraph L =
      (G.listColoringGraph L).induce {c | ¬ (G.listColoringGraph L).IsIsolated c} := rfl

/-- Adjacency characterization of `SimpleGraph.unfrozenListColoringGraph`. -/
@[simp, grind =]
theorem unfrozenListColoringGraph_adj {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : {c : {c : G.Coloring α // c.RespectsList L} //
      ¬ (G.listColoringGraph L).IsIsolated c}} :
    (G.unfrozenListColoringGraph L).Adj c₁ c₂ ↔
      c₁.val.val ≠ c₂.val.val ∧ ∃ v : V, ∀ w : V, w ≠ v → c₁.val.val w = c₂.val.val w := Iff.rfl

/-- Graph isomorphism between unfrozen list-colouring reconfiguration graphs induced by `e`. -/
def unfrozenListColoringGraphIso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (L' : W → Finset α) :
    G.unfrozenListColoringGraph (L' ∘ e) ≃g G'.unfrozenListColoringGraph L' where
  toFun c := ⟨listColoringGraphIso e L' c.val, fun hiso ↦
    c.property fun d hd ↦ hiso (listColoringGraphIso e L' d)
      ((listColoringGraphIso e L').map_rel_iff.mpr hd)⟩
  invFun c' := ⟨(listColoringGraphIso e L').symm c'.val, fun hiso ↦
    c'.property fun d' hd' ↦ hiso ((listColoringGraphIso e L').symm d')
      ((listColoringGraphIso e L').symm.map_rel_iff.mpr hd')⟩
  left_inv c := Subtype.ext ((listColoringGraphIso e L').left_inv c.val)
  right_inv c' := Subtype.ext ((listColoringGraphIso e L').right_inv c'.val)
  map_rel_iff' := (listColoringGraphIso e L').map_rel_iff'

end ListReconfigGraphs

/-! ### 2. Single-Site Glauber Dynamics for List Colourings -/

/-- Local `Fintype` instance on proper `L`-colourings of a finite graph. -/
noncomputable local instance instFintypeListColoringReconfig {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (L : V → Finset α) : Fintype {c : G.Coloring α // c.RespectsList L} := by
  classical
  exact Fintype.ofInjective (fun c (v : V) ↦ (⟨c.val v, c.property v⟩ : ↥(L v)))
    fun _ _ h ↦ Subtype.ext (by ext v; exact congrArg Subtype.val (congrFun h v))

section ListGlauber

variable {V α : Type*}

/-- Single-site Glauber dynamics transition step on proper `L`-colourings: given `c` and a
vertex-colour choice `p = ⟨v, a⟩` with `a ∈ L v`, recolours `v` to `a` if no neighbour of `v`
currently uses `a`, and otherwise keeps `c` unchanged. -/
noncomputable def listGlauberStep {G : SimpleGraph V} {L : V → Finset α}
    (c : {c : G.Coloring α // c.RespectsList L}) (p : Σ v : V, ↥(L v)) :
    {c : G.Coloring α // c.RespectsList L} := by
  classical
  exact if h : ∀ u : V, G.Adj p.1 u → c.val u ≠ p.2.val then
    ⟨c.val.recolorVertex p.1 p.2.val h, fun w ↦ by
      by_cases hw : w = p.1
      · subst hw; simp [p.2.property]
      · rw [c.val.recolorVertex_of_ne p.1 p.2.val h hw]; exact c.property w⟩
  else c

/-- At the chosen vertex `p.1`, a valid Glauber step assigns `p.2.1`. -/
theorem listGlauberStep_apply_self {G : SimpleGraph V} {L : V → Finset α}
    (c : {c : G.Coloring α // c.RespectsList L}) (p : Σ v : V, ↥(L v))
    (h : ∀ u : V, G.Adj p.1 u → c.val u ≠ p.2.val) :
    (listGlauberStep c p).val p.1 = p.2.val := by
  rw [listGlauberStep]
  split_ifs
  simp

/-- Away from the chosen vertex `p.1`, a valid Glauber step leaves colours unchanged. -/
theorem listGlauberStep_apply_of_ne {G : SimpleGraph V} {L : V → Finset α}
    (c : {c : G.Coloring α // c.RespectsList L}) (p : Σ v : V, ↥(L v))
    (h : ∀ u : V, G.Adj p.1 u → c.val u ≠ p.2.val) {w : V} (hw : w ≠ p.1) :
    (listGlauberStep c p).val w = c.val w := by
  rw [listGlauberStep]
  split_ifs
  exact c.val.recolorVertex_of_ne p.1 p.2.val h hw

/-- When `p.2.1` conflicts with a neighbour of `p.1`, the Glauber step leaves `c` unchanged. -/
theorem listGlauberStep_eq_self_of_not {G : SimpleGraph V} {L : V → Finset α}
    (c : {c : G.Coloring α // c.RespectsList L}) (p : Σ v : V, ↥(L v))
    (h : ¬ ∀ u : V, G.Adj p.1 u → c.val u ≠ p.2.val) :
    listGlauberStep c p = c := by
  rw [listGlauberStep]
  split_ifs
  rfl

/-- Transition matrix of the single-site Glauber dynamics on proper `L`-colourings of `G`: at each
step a vertex `v ∈ V` is chosen uniformly at random and then a colour `a ∈ L v` is chosen uniformly
at random, updating `v` to `a` if no neighbour of `v` currently uses `a` and remaining unchanged
otherwise. -/
noncomputable def listGlauberMatrix [Fintype V] (G : SimpleGraph V) (L : V → Finset α) :
    Matrix {c : G.Coloring α // c.RespectsList L} {c : G.Coloring α // c.RespectsList L} ℝ := by
  classical
  exact fun c c' ↦
    if Fintype.card V = 0 then (if c = c' then 1 else 0)
    else (1 / (Fintype.card V : ℝ)) *
      ∑ v : V,
        ((Finset.univ.filter fun a : ↥(L v) ↦ listGlauberStep c ⟨v, a⟩ = c').card : ℝ) /
          ((L v).card : ℝ)

private lemma listGlauberStep_eq_iff_of_ne {G : SimpleGraph V} {L : V → Finset α}
    {c c' : {c : G.Coloring α // c.RespectsList L}} (hne : c ≠ c') (p : Σ v : V, ↥(L v)) :
    listGlauberStep c p = c' ↔ p.2.val = c'.val p.1 ∧ ∀ w : V, w ≠ p.1 → c.val w = c'.val w := by
  by_cases h : ∀ u : V, G.Adj p.1 u → c.val u ≠ p.2.val
  · constructor
    · intro heq
      have h1 : (listGlauberStep c p).val p.1 = c'.val p.1 :=
        congrArg (fun d : {c : G.Coloring α // c.RespectsList L} ↦ d.val p.1) heq
      rw [listGlauberStep_apply_self c p h] at h1
      refine ⟨h1, fun w hw ↦ ?_⟩
      have h2 : (listGlauberStep c p).val w = c'.val w :=
        congrArg (fun d : {c : G.Coloring α // c.RespectsList L} ↦ d.val w) heq
      rw [listGlauberStep_apply_of_ne c p h hw] at h2
      exact h2
    · rintro ⟨hp, hall⟩
      apply Subtype.ext; ext w
      by_cases hw : w = p.1
      · subst hw; rw [listGlauberStep_apply_self c p h, hp]
      · rw [listGlauberStep_apply_of_ne c p h hw, hall w hw]
  · refine ⟨fun heq ↦ (hne ((listGlauberStep_eq_self_of_not c p h).symm.trans heq)).elim,
      fun ⟨hp, hall⟩ ↦ (h fun u hadj hcu ↦ ?_).elim⟩
    have hu_ne : u ≠ p.1 := hadj.ne'
    exact c'.val.valid hadj (hp.symm.trans (hcu.symm.trans (hall u hu_ne)))

/-- Symmetry of the single-site list-colouring Glauber transition matrix. -/
theorem listGlauberMatrix_symm [Fintype V] (G : SimpleGraph V) (L : V → Finset α)
    (c c' : {c : G.Coloring α // c.RespectsList L}) :
    G.listGlauberMatrix L c c' = G.listGlauberMatrix L c' c := by
  classical
  by_cases hcc : c = c'
  · subst hcc; rfl
  · simp only [listGlauberMatrix, hcc, Ne.symm hcc, ↓reduceIte]
    split_ifs with h0
    · rfl
    · congr 1
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      congr 2
      by_cases hall : ∀ w : V, w ≠ v → c.val w = c'.val w
      · have hcard1 :
            (Finset.univ.filter fun a : ↥(L v) ↦ listGlauberStep c ⟨v, a⟩ = c').card = 1 := by
          rw [Finset.card_eq_one]
          refine ⟨⟨c'.val v, c'.property v⟩, Finset.ext fun a ↦ ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            listGlauberStep_eq_iff_of_ne hcc]
          exact ⟨fun ⟨ha, _⟩ ↦ Subtype.ext ha, fun ha ↦ ⟨congrArg Subtype.val ha, hall⟩⟩
        have hcard2 :
            (Finset.univ.filter fun a : ↥(L v) ↦ listGlauberStep c' ⟨v, a⟩ = c).card = 1 := by
          rw [Finset.card_eq_one]
          refine ⟨⟨c.val v, c.property v⟩, Finset.ext fun a ↦ ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            listGlauberStep_eq_iff_of_ne (Ne.symm hcc)]
          exact ⟨fun ⟨ha, _⟩ ↦ Subtype.ext ha,
            fun ha ↦ ⟨congrArg Subtype.val ha, fun w hw ↦ (hall w hw).symm⟩⟩
        rw [hcard1, hcard2]
      · have hemp1 :
            (Finset.univ.filter fun a : ↥(L v) ↦ listGlauberStep c ⟨v, a⟩ = c') = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro a ha
          rw [Finset.mem_filter] at ha
          exact hall ((listGlauberStep_eq_iff_of_ne hcc ⟨v, a⟩).mp ha.2).2
        have hemp2 :
            (Finset.univ.filter fun a : ↥(L v) ↦ listGlauberStep c' ⟨v, a⟩ = c) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro a ha
          rw [Finset.mem_filter] at ha
          have hsym := ((listGlauberStep_eq_iff_of_ne (Ne.symm hcc) ⟨v, a⟩).mp ha.2).2
          exact hall fun w hw ↦ (hsym w hw).symm
        rw [hemp1, hemp2]

/-- The single-site list-colouring Glauber transition matrix is row-stochastic. -/
theorem listGlauberMatrix_isStochasticMatrix [Fintype V] (G : SimpleGraph V) (L : V → Finset α) :
    IsStochasticMatrix (G.listGlauberMatrix L) := by
  classical
  refine ⟨fun c c' ↦ ?_, fun c ↦ ?_⟩
  · simp only [listGlauberMatrix]
    split_ifs
    · positivity
    · positivity
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  · simp only [listGlauberMatrix]
    split_ifs with h0
    · simp
    · rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ v : V,
          ∑ c' : {c : G.Coloring α // c.RespectsList L},
            ((Finset.univ.filter fun a : ↥(L v) ↦ listGlauberStep c ⟨v, a⟩ = c').card : ℝ) /
              ((L v).card : ℝ) = 1 := by
        intro v
        rw [← Finset.sum_div]
        have hsum : ∑ c' : {c : G.Coloring α // c.RespectsList L},
            ((Finset.univ.filter fun a : ↥(L v) ↦ listGlauberStep c ⟨v, a⟩ = c').card : ℝ) =
            ((L v).card : ℝ) := by
          have hnat : ∑ c' : {c : G.Coloring α // c.RespectsList L},
              (Finset.univ.filter fun a : ↥(L v) ↦ listGlauberStep c ⟨v, a⟩ = c').card =
              (L v).card := by
            calc ∑ c' : {c : G.Coloring α // c.RespectsList L},
                  (Finset.univ.filter fun a : ↥(L v) ↦ listGlauberStep c ⟨v, a⟩ = c').card
                = (Finset.univ : Finset ↥(L v)).card :=
                  (Finset.card_eq_sum_card_fiberwise
                    (f := fun a : ↥(L v) ↦ listGlauberStep c ⟨v, a⟩)
                    (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
              _ = Fintype.card ↥(L v) := Finset.card_univ
              _ = (L v).card := Fintype.card_coe (L v)
          exact_mod_cast hnat
        have hpos : (L v).card ≠ 0 := Finset.card_ne_zero.mpr ⟨c.val v, c.property v⟩
        rw [hsum, div_self (Nat.cast_ne_zero.mpr hpos)]
      simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h0)

/-- The uniform distribution on proper `L`-colourings is reversible for `listGlauberMatrix`. -/
theorem listGlauberMatrix_isReversibleMeasure [Fintype V] (G : SimpleGraph V) (L : V → Finset α) :
    IsReversibleMeasure (G.listGlauberMatrix L)
      (fun _ : {c : G.Coloring α // c.RespectsList L} ↦
        (1 : ℝ) / (Fintype.card {c : G.Coloring α // c.RespectsList L} : ℝ)) := by
  intro c c'
  rw [listGlauberMatrix_symm]

end ListGlauber

/-! ### 3. Correspondence-Colouring Reconfiguration Graphs -/

section DPReconfigGraphs

variable {W : Type*} {H : SimpleGraph W} {g : W → ℕ}

/-- A proper `(L, H)`-colouring (transversal) of a correspondence cover `C : H.DPCover g`. -/
@[ext]
structure DPCover.Coloring (C : H.DPCover g) where
  /-- Colour index chosen in each vertex fiber. -/
  toFun : ∀ v : W, Fin (g v)
  /-- Chosen colours avoid all cover edges across edges of `H`. -/
  valid : ∀ ⦃u v : W⦄, H.Adj u v → ¬ C.graph.Adj ⟨u, toFun u⟩ ⟨v, toFun v⟩

instance instCoeFunDPCoverColoring (C : H.DPCover g) :
    CoeFun C.Coloring (fun _ ↦ ∀ v : W, Fin (g v)) :=
  ⟨DPCover.Coloring.toFun⟩

instance instDecidableEqDPCoverColoring [Fintype W] (C : H.DPCover g) : DecidableEq C.Coloring :=
  fun c₁ c₂ ↦ decidable_of_iff (c₁.toFun = c₂.toFun) ⟨fun h ↦ DPCover.Coloring.ext h, congrArg _⟩

noncomputable instance instFintypeDPCoverColoring [Fintype W] [DecidableEq W] (C : H.DPCover g) :
    Fintype C.Coloring :=
  Fintype.ofInjective DPCover.Coloring.toFun fun _ _ h ↦ DPCover.Coloring.ext h

/-- Single-vertex recolouring of a correspondence colouring `c : C.Coloring` at `v` to `a`,
provided no neighbour `u` of `v` in `H` has a cover edge between `⟨v, a⟩` and `⟨u, c u⟩`. -/
def DPCover.Coloring.recolorVertex {C : H.DPCover g} [DecidableEq W] (c : C.Coloring)
    (v : W) (a : Fin (g v)) (ha : ∀ u : W, H.Adj v u → ¬ C.graph.Adj ⟨v, a⟩ ⟨u, c u⟩) :
    C.Coloring where
  toFun := Function.update c v a
  valid {x y} hxy := by
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact (H.irrefl (hx ▸ hy ▸ hxy)).elim
    · subst hx; simpa [hy] using ha y hxy
    · subst hy; simpa [hx] using fun h ↦ ha x hxy.symm h.symm
    · simpa [hx, hy] using c.valid hxy

/-- The *correspondence-colouring reconfiguration graph* `C(H, (L, H'))` on proper colourings of
`C : H.DPCover g`, where two colourings are adjacent iff they differ at a single vertex. -/
def DPCover.recoloringGraph (C : H.DPCover g) : SimpleGraph C.Coloring where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ v : W, ∀ w : W, w ≠ v → c₁ w = c₂ w
  symm := ⟨fun _ _ ⟨hne, v, heq⟩ ↦ ⟨hne.symm, v, fun w hw ↦ (heq w hw).symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.DPCover.recoloringGraph`. -/
lemma DPCover.recoloringGraph_def (C : H.DPCover g) :
    C.recoloringGraph =
      { Adj := fun c₁ c₂ ↦ c₁ ≠ c₂ ∧ ∃ v : W, ∀ w : W, w ≠ v → c₁ w = c₂ w
        symm := ⟨fun _ _ ⟨hne, v, heq⟩ ↦ ⟨hne.symm, v, fun w hw ↦ (heq w hw).symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.DPCover.recoloringGraph`. -/
@[simp, grind =]
theorem DPCover.recoloringGraph_adj {C : H.DPCover g} {c₁ c₂ : C.Coloring} :
    C.recoloringGraph.Adj c₁ c₂ ↔ c₁ ≠ c₂ ∧ ∃ v : W, ∀ w : W, w ≠ v → c₁ w = c₂ w := Iff.rfl

/-- The *unfrozen correspondence-colouring reconfiguration graph* `\hat{C}(H, (L, H'))`. -/
def DPCover.unfrozenRecoloringGraph (C : H.DPCover g) :
    SimpleGraph {c : C.Coloring // ¬ C.recoloringGraph.IsIsolated c} :=
  C.recoloringGraph.induce {c | ¬ C.recoloringGraph.IsIsolated c}

/-- Definitional expansion of `SimpleGraph.DPCover.unfrozenRecoloringGraph`. -/
lemma DPCover.unfrozenRecoloringGraph_def (C : H.DPCover g) :
    C.unfrozenRecoloringGraph =
      C.recoloringGraph.induce {c | ¬ C.recoloringGraph.IsIsolated c} := rfl

/-- Adjacency characterization of `SimpleGraph.DPCover.unfrozenRecoloringGraph`. -/
@[simp, grind =]
theorem DPCover.unfrozenRecoloringGraph_adj {C : H.DPCover g}
    {c₁ c₂ : {c : C.Coloring // ¬ C.recoloringGraph.IsIsolated c}} :
    C.unfrozenRecoloringGraph.Adj c₁ c₂ ↔
      c₁.val ≠ c₂.val ∧ ∃ v : W, ∀ w : W, w ≠ v → c₁.val w = c₂.val w := Iff.rfl

/-- A correspondence colouring `c : C.Coloring` is frozen (isolated in `C.recoloringGraph`) iff
no vertex `v` admits an alternative fiber colour `a ≠ c v` compatible with all neighbours of `v`.
-/
theorem DPCover.isIsolated_recoloringGraph_iff (C : H.DPCover g) (c : C.Coloring) :
    C.recoloringGraph.IsIsolated c ↔
      ∀ v : W, ∀ a : Fin (g v), a ≠ c v → ∃ u : W, H.Adj v u ∧ C.graph.Adj ⟨v, a⟩ ⟨u, c u⟩ := by
  classical
  refine ⟨fun hiso v a hne ↦ by_contra fun hnot ↦ ?_, fun hfr c' ⟨hcne, v, heq⟩ ↦ ?_⟩
  · push Not at hnot
    let c' := c.recolorVertex v a hnot
    have hcne : c ≠ c' := fun h ↦ hne (by
      have hv := congrArg (fun d : C.Coloring ↦ d v) h
      simpa [c', DPCover.Coloring.recolorVertex] using hv.symm)
    exact hiso c' ⟨hcne, v, fun w hw ↦ by simp [c', DPCover.Coloring.recolorVertex, hw]⟩
  · have hvne : c' v ≠ c v := fun hv ↦ hcne (DPCover.Coloring.ext (funext fun w ↦ by
      by_cases hw : w = v
      · subst hw; exact hv.symm
      · exact heq w hw))
    obtain ⟨u, huv, hadj⟩ := hfr v (c' v) hvne
    have hu_eq : c' u = c u := (heq u huv.ne').symm
    exact c'.valid huv (hu_eq ▸ hadj)

end DPReconfigGraphs

/-! ### 4. Canonical Open Conjectures on List & Correspondence Reconfiguration -/

section OpenConjectures

/-- **Local List-Colouring Rapid Mixing Conjecture** (Cambie, Cames van Batenburg, Cranston,
van den Heuvel, and Kang, 2025, Conjecture 1): for every connected finite graph `G` and list
assignment `L` with `|L(v)| ≥ deg(v) + 2` for every vertex `v`, the single-site Glauber dynamics
for proper `L`-colourings mixes in time polynomial in `|V(G)|` and `log(1 / ε)`. -/
def ListColoringRapidMixingConjecture : Prop :=
  ∃ C k : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
    (L : U → Finset ℕ), G.Connected → (∀ v : U, G.degree v + 2 ≤ (L v).card) →
    ∀ ε : ℝ, 0 < ε →
      (G.listGlauberMatrix L).mixingTime
        (fun _ ↦ (1 : ℝ) / (Fintype.card {c : G.Coloring ℕ // c.RespectsList L} : ℝ)) ε ≤
        C * (Fintype.card U ^ k + 1) * (Nat.ceil (Real.log (1 / ε)) + 1)

/-- Definitional expansion of `SimpleGraph.ListColoringRapidMixingConjecture`. -/
lemma listColoringRapidMixingConjecture_def :
    ListColoringRapidMixingConjecture =
      ∃ C k : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (L : U → Finset ℕ), G.Connected → (∀ v : U, G.degree v + 2 ≤ (L v).card) →
        ∀ ε : ℝ, 0 < ε →
          (G.listGlauberMatrix L).mixingTime
            (fun _ ↦ (1 : ℝ) / (Fintype.card {c : G.Coloring ℕ // c.RespectsList L} : ℝ)) ε ≤
            C * (Fintype.card U ^ k + 1) * (Nat.ceil (Real.log (1 / ε)) + 1) := rfl

/-- Logical characterization of `SimpleGraph.ListColoringRapidMixingConjecture`. -/
@[simp, grind =]
theorem listColoringRapidMixingConjecture_iff :
    ListColoringRapidMixingConjecture ↔
      ∃ C k : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (L : U → Finset ℕ), G.Connected → (∀ v : U, G.degree v + 2 ≤ (L v).card) →
        ∀ ε : ℝ, 0 < ε →
          (G.listGlauberMatrix L).mixingTime
            (fun _ ↦ (1 : ℝ) / (Fintype.card {c : G.Coloring ℕ // c.RespectsList L} : ℝ)) ε ≤
            C * (Fintype.card U ^ k + 1) * (Nat.ceil (Real.log (1 / ε)) + 1) := Iff.rfl

/-- **Key Lemma Linear Diameter Conjecture** (Cambie, Cames van Batenburg, Cranston, van den
Heuvel, and Kang, 2025, Conjecture 7(a)): under the hypotheses of the Key Lemma together with
minimum degree `δ(G) ≥ 3`, `listColoringGraph G L` is connected and has diameter `O(|V(G)|)`. -/
def KeyLemmaLinearDiamConjecture : Prop :=
  ∃ C : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
    (L : U → Finset ℕ), G.Connected → (∀ v : U, 3 ≤ G.degree v) →
    (∀ v : U, G.degree v + 1 ≤ (L v).card) → (∃ w : U, G.degree w + 2 ≤ (L w).card) →
    (G.listColoringGraph L).Connected ∧ (G.listColoringGraph L).diam ≤ C * Fintype.card U

/-- Definitional expansion of `SimpleGraph.KeyLemmaLinearDiamConjecture`. -/
lemma keyLemmaLinearDiamConjecture_def :
    KeyLemmaLinearDiamConjecture =
      ∃ C : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (L : U → Finset ℕ), G.Connected → (∀ v : U, 3 ≤ G.degree v) →
        (∀ v : U, G.degree v + 1 ≤ (L v).card) → (∃ w : U, G.degree w + 2 ≤ (L w).card) →
        (G.listColoringGraph L).Connected ∧ (G.listColoringGraph L).diam ≤ C * Fintype.card U :=
  rfl

/-- Logical characterization of `SimpleGraph.KeyLemmaLinearDiamConjecture`. -/
@[simp, grind =]
theorem keyLemmaLinearDiamConjecture_iff :
    KeyLemmaLinearDiamConjecture ↔
      ∃ C : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (L : U → Finset ℕ), G.Connected → (∀ v : U, 3 ≤ G.degree v) →
        (∀ v : U, G.degree v + 1 ≤ (L v).card) → (∃ w : U, G.degree w + 2 ≤ (L w).card) →
        (G.listColoringGraph L).Connected ∧ (G.listColoringGraph L).diam ≤ C * Fintype.card U :=
  Iff.rfl

/-- **Unfrozen Linear Diameter Conjecture** (Cambie, Cames van Batenburg, Cranston, van den
Heuvel, and Kang, 2025, Conjecture 7(b)): for every connected finite graph `G` with `δ(G) ≥ 3`
and every `+1`-list assignment `L`, `unfrozenListColoringGraph G L` is preconnected (hence
connected whenever nonempty) and has diameter `O(|V(G)|)`. -/
def UnfrozenLinearDiamConjecture : Prop :=
  ∃ C : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
    (L : U → Finset ℕ), G.Connected → (∀ v : U, 3 ≤ G.degree v) →
    (∀ v : U, G.degree v + 1 ≤ (L v).card) →
    (G.unfrozenListColoringGraph L).Preconnected ∧
      (G.unfrozenListColoringGraph L).diam ≤ C * Fintype.card U

/-- Definitional expansion of `SimpleGraph.UnfrozenLinearDiamConjecture`. -/
lemma unfrozenLinearDiamConjecture_def :
    UnfrozenLinearDiamConjecture =
      ∃ C : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (L : U → Finset ℕ), G.Connected → (∀ v : U, 3 ≤ G.degree v) →
        (∀ v : U, G.degree v + 1 ≤ (L v).card) →
        (G.unfrozenListColoringGraph L).Preconnected ∧
          (G.unfrozenListColoringGraph L).diam ≤ C * Fintype.card U := rfl

/-- Logical characterization of `SimpleGraph.UnfrozenLinearDiamConjecture`. -/
@[simp, grind =]
theorem unfrozenLinearDiamConjecture_iff :
    UnfrozenLinearDiamConjecture ↔
      ∃ C : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (L : U → Finset ℕ), G.Connected → (∀ v : U, 3 ≤ G.degree v) →
        (∀ v : U, G.degree v + 1 ≤ (L v).card) →
        (G.unfrozenListColoringGraph L).Preconnected ∧
          (G.unfrozenListColoringGraph L).diam ≤ C * Fintype.card U := Iff.rfl

/-- **Bounded Degree-Two Path Linear Diameter Conjecture** (Cambie, Cames van Batenburg, Cranston,
van den Heuvel, and Kang, 2025, Conjecture 7(c)): for every connected finite graph `G` with
`Δ(G) ≥ 3`, every `+1`-list assignment `L`, and every `t ≥ 0` such that no path in `G` consisting
solely of degree-`2` vertices has length exceeding `t`, `unfrozenListColoringGraph G L` is
preconnected and has diameter `O((t + 1) |V(G)|)`. -/
def BoundedDegTwoLinearDiamConjecture : Prop :=
  ∃ C : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
    (L : U → Finset ℕ) (t : ℕ), G.Connected → (∃ v : U, 3 ≤ G.degree v) →
    (∀ v : U, G.degree v + 1 ≤ (L v).card) →
    (∀ u w : U, ∀ p : G.Walk u w, p.IsPath → (∀ z ∈ p.support, G.degree z = 2) → p.length ≤ t) →
    (G.unfrozenListColoringGraph L).Preconnected ∧
      (G.unfrozenListColoringGraph L).diam ≤ C * (t + 1) * Fintype.card U

/-- Definitional expansion of `SimpleGraph.BoundedDegTwoLinearDiamConjecture`. -/
lemma boundedDegTwoLinearDiamConjecture_def :
    BoundedDegTwoLinearDiamConjecture =
      ∃ C : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (L : U → Finset ℕ) (t : ℕ), G.Connected → (∃ v : U, 3 ≤ G.degree v) →
        (∀ v : U, G.degree v + 1 ≤ (L v).card) →
        (∀ u w : U, ∀ p : G.Walk u w, p.IsPath →
          (∀ z ∈ p.support, G.degree z = 2) → p.length ≤ t) →
        (G.unfrozenListColoringGraph L).Preconnected ∧
          (G.unfrozenListColoringGraph L).diam ≤ C * (t + 1) * Fintype.card U := rfl

/-- Logical characterization of `SimpleGraph.BoundedDegTwoLinearDiamConjecture`. -/
@[simp, grind =]
theorem boundedDegTwoLinearDiamConjecture_iff :
    BoundedDegTwoLinearDiamConjecture ↔
      ∃ C : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (L : U → Finset ℕ) (t : ℕ), G.Connected → (∃ v : U, 3 ≤ G.degree v) →
        (∀ v : U, G.degree v + 1 ≤ (L v).card) →
        (∀ u w : U, ∀ p : G.Walk u w, p.IsPath →
          (∀ z ∈ p.support, G.degree z = 2) → p.length ≤ t) →
        (G.unfrozenListColoringGraph L).Preconnected ∧
          (G.unfrozenListColoringGraph L).diam ≤ C * (t + 1) * Fintype.card U := Iff.rfl

/-- **Correspondence Key Lemma Linear Diameter Conjecture** (Cambie, Cames van Batenburg,
Cranston, van den Heuvel, and Kang, 2025, Question 10(b)): for every connected finite graph `G`
with minimum degree `δ(G) ≥ 3` and correspondence cover `C : G.DPCover g` with
`deg(v) + 1 ≤ g v` for all `v` and `deg(w) + 2 ≤ g w` for some `w`, `C.recoloringGraph` is
connected with diameter `O(|V(G)|)`. -/
def DPKeyLemmaLinearDiamConjecture : Prop :=
  ∃ K : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
    (g : U → ℕ) (C : G.DPCover g), G.Connected → (∀ v : U, 3 ≤ G.degree v) →
    (∀ v : U, G.degree v + 1 ≤ g v) → (∃ w : U, G.degree w + 2 ≤ g w) →
    C.recoloringGraph.Connected ∧ C.recoloringGraph.diam ≤ K * Fintype.card U

/-- Definitional expansion of `SimpleGraph.DPKeyLemmaLinearDiamConjecture`. -/
lemma dpKeyLemmaLinearDiamConjecture_def :
    DPKeyLemmaLinearDiamConjecture =
      ∃ K : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (g : U → ℕ) (C : G.DPCover g), G.Connected → (∀ v : U, 3 ≤ G.degree v) →
        (∀ v : U, G.degree v + 1 ≤ g v) → (∃ w : U, G.degree w + 2 ≤ g w) →
        C.recoloringGraph.Connected ∧ C.recoloringGraph.diam ≤ K * Fintype.card U := rfl

/-- Logical characterization of `SimpleGraph.DPKeyLemmaLinearDiamConjecture`. -/
@[simp, grind =]
theorem dpKeyLemmaLinearDiamConjecture_iff :
    DPKeyLemmaLinearDiamConjecture ↔
      ∃ K : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (g : U → ℕ) (C : G.DPCover g), G.Connected → (∀ v : U, 3 ≤ G.degree v) →
        (∀ v : U, G.degree v + 1 ≤ g v) → (∃ w : U, G.degree w + 2 ≤ g w) →
        C.recoloringGraph.Connected ∧ C.recoloringGraph.diam ≤ K * Fintype.card U := Iff.rfl

/-- Specializing `BoundedDegTwoLinearDiamConjecture` at `t = 0` implies
`UnfrozenLinearDiamConjecture` under standard Lean axioms. -/
theorem boundedDegTwoLinearDiamConjecture_implies_unfrozenLinearDiamConjecture
    (h : BoundedDegTwoLinearDiamConjecture) : UnfrozenLinearDiamConjecture := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun U _ G _ L hconn hmin hplus ↦ ?_⟩
  have hnonempty : Nonempty U := hconn.nonempty
  obtain ⟨v₀⟩ := hnonempty
  have hmax : ∃ v : U, 3 ≤ G.degree v := ⟨v₀, hmin v₀⟩
  have hdeg2 : ∀ u w : U, ∀ p : G.Walk u w, p.IsPath →
      (∀ z ∈ p.support, G.degree z = 2) → p.length ≤ 0 := by
    intro u w p _ hall
    have hu : G.degree u = 2 := hall u p.start_mem_support
    have hu3 : 3 ≤ G.degree u := hmin u
    omega
  obtain ⟨hpre, hdiam⟩ := hC U G L 0 hconn hmax hplus hdeg2
  exact ⟨hpre, by simpa using hdiam⟩

/-- `UnfrozenLinearDiamConjecture` implies `KeyLemmaLinearDiamConjecture` under standard Lean
axioms, because a `+2`-list at `w` guarantees that every proper `L`-colouring is unfrozen. -/
theorem unfrozenLinearDiamConjecture_implies_keyLemmaLinearDiamConjecture
    (h : UnfrozenLinearDiamConjecture) : KeyLemmaLinearDiamConjecture := by
  classical
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun U _ G _ L hconn hmin hplus ⟨w, hw⟩ ↦ ?_⟩
  obtain ⟨hpre, hdiam⟩ := hC U G L hconn hmin hplus
  have hnot_iso : ∀ c : {c : G.Coloring ℕ // c.RespectsList L},
      ¬ (G.listColoringGraph L).IsIsolated c := by
    intro c hiso
    let used : Finset ℕ := insert (c.val w) ((G.neighborFinset w).image c.val)
    have hused : used.card ≤ G.degree w + 1 := by
      calc used.card ≤ ((G.neighborFinset w).image c.val).card + 1 := Finset.card_insert_le _ _
        _ ≤ (G.neighborFinset w).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = G.degree w + 1 := by rw [G.card_neighborFinset_eq_degree]
    have hlt : (L w ∩ used).card < (L w).card := by
      have h1 : (L w ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨a, haL, hau⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (Finset.card_lt_card (Finset.inter_subset_left.ssubset_of_ne fun heq ↦ by
        rw [heq] at hlt; exact lt_irrefl _ hlt))
    have ha_used : a ∉ used := fun hm ↦ hau (Finset.mem_inter.mpr ⟨haL, hm⟩)
    have hnbr : ∀ u : U, G.Adj w u → c.val u ≠ a := fun u hwu hcu ↦
      ha_used (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨u, (G.mem_neighborFinset w u).mpr hwu, hcu⟩))
    have hane : a ≠ c.val w := fun heq ↦ ha_used (heq ▸ Finset.mem_insert_self _ _)
    let c' : {c : G.Coloring ℕ // c.RespectsList L} :=
      ⟨c.val.recolorVertex w a hnbr, fun x ↦ by
        by_cases hx : x = w
        · subst hx; simp [haL]
        · rw [c.val.recolorVertex_of_ne w a hnbr hx]; exact c.property x⟩
    exact hiso c' ⟨fun heq ↦ hane (by simpa [c'] using congrArg (fun d ↦ d w) heq.symm),
      w, fun x hx ↦ (c.val.recolorVertex_of_ne w a hnbr hx).symm⟩
  let e : G.unfrozenListColoringGraph L ≃g G.listColoringGraph L :=
    { toFun := Subtype.val
      invFun := fun c ↦ ⟨c, hnot_iso c⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hcol : G.HasListColoring L :=
    hasListColoring_of_connected_of_exists_degree_lt hconn
      (fun v ↦ by have := hplus v; omega) ⟨w, by omega⟩
  obtain ⟨c₀, hc₀⟩ := hcol
  have hconn_list : (G.listColoringGraph L).Connected :=
    { preconnected := e.preconnected_iff.mp hpre
      nonempty := ⟨⟨c₀, hc₀⟩⟩ }
  have heq_ediam : (G.listColoringGraph L).ediam = (G.unfrozenListColoringGraph L).ediam := by
    refine le_antisymm (ediam_le_of_edist_le fun x y ↦ ?_) (ediam_le_of_edist_le fun x y ↦ ?_)
    · simpa using (e.toHom.edist_le (e.symm x) (e.symm y)).trans edist_le_ediam
    · simpa using (e.symm.toHom.edist_le (e x) (e y)).trans edist_le_ediam
  have heq_diam : (G.listColoringGraph L).diam = (G.unfrozenListColoringGraph L).diam := by
    simp only [SimpleGraph.diam, heq_ediam]
  exact ⟨hconn_list, heq_diam ▸ hdiam⟩

end OpenConjectures

end SimpleGraph
