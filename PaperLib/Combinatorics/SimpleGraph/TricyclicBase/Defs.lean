module

public import PaperLib.Combinatorics.SimpleGraph.ChainDecomposition
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation

/-!
# Tadpole Attachment, Chain-Graph Reindexing, and Tricyclic Base Families

This module provides the foundational constructions for the Geng–Li classification of pendant-free
tricyclic graphs:

1. **Chain-graph reindexing** (`SimpleGraph.chainGraphReindexIso`): graph isomorphism of
   `SimpleGraph.chainGraph` under branch-vertex reindexing, chain-index reindexing, and per-chain
   orientation reversal.
2. **Tadpole attachment** (`SimpleGraph.attachTadpole`): attaching a cycle of length `c ≥ 3` to a
   base vertex `v₀` either directly (`L = 0`) or via a bridge path of `L ≥ 1` edges, together with
   degree, edge-count, connectedness, bridge-path, and cycle APIs.
3. **Tadpole peeling on `chainGraph`** (`SimpleGraph.chainGraphLoopIsoAttachTadpole`,
   `SimpleGraph.chainGraphLeafLoopIsoAttachTadpole`).
4. **The eight canonical tricyclic base families** (`SimpleGraph.tricyclicBase1` ..
   `SimpleGraph.tricyclicBase8` and `SimpleGraph.IsTricyclicBase1` ..
   `SimpleGraph.IsTricyclicBase8`) together with their isomorphism invariance.

## Main declarations

* `SimpleGraph.chainGraphReindexIso`
* `SimpleGraph.attachTadpole`, `SimpleGraph.attachTadpole_def`,
  `SimpleGraph.attachTadpole_adj_inl_inl`, `SimpleGraph.attachTadpole_adj_inl_inr`,
  `SimpleGraph.attachTadpole_adj_inr_inl`, `SimpleGraph.attachTadpole_adj_inr_inr`,
  `SimpleGraph.instDecidableRelAttachTadpole`, `SimpleGraph.attachTadpoleCongr`
* `SimpleGraph.degree_attachTadpole_inl_ne`, `SimpleGraph.degree_attachTadpole_inl_self`,
  `SimpleGraph.degree_attachTadpole_inr`, `SimpleGraph.card_edgeFinset_attachTadpole`,
  `SimpleGraph.connected_attachTadpole_iff`, `SimpleGraph.two_le_degree_attachTadpole`
* `SimpleGraph.attachTadpoleSegWalk`, `SimpleGraph.attachTadpoleBridgeWalk`,
  `SimpleGraph.attachTadpoleBridgeWalk_length`,
  `SimpleGraph.attachTadpoleBridgeWalk_getVert_of_pos_of_lt`,
  `SimpleGraph.attachTadpoleBridgeWalk_isPath`, `SimpleGraph.attachTadpoleRoot`,
  `SimpleGraph.attachTadpoleCycleWalk`, `SimpleGraph.attachTadpoleCycleWalk_length`,
  `SimpleGraph.attachTadpoleCycleWalk_getVert_of_pos_of_lt`,
  `SimpleGraph.attachTadpoleCycleWalk_isCycle`
* `SimpleGraph.chainGraphLoopIsoAttachTadpole`, `SimpleGraph.chainGraphLeafLoopIsoAttachTadpole`
* `SimpleGraph.tricyclicBase1` .. `SimpleGraph.tricyclicBase8`,
  `SimpleGraph.IsTricyclicBase1` .. `SimpleGraph.IsTricyclicBase8`,
  `SimpleGraph.Iso.isTricyclicBase1_iff` .. `SimpleGraph.Iso.isTricyclicBase8_iff`

## References

* Xiaoxia Fan, Yanfeng Luo, *Tricyclic graphs with exactly two main eigenvalues*,
  arXiv:1012.0963 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Chain-Graph Reindexing and Orientation Reversal -/

section ChainGraphReindex

variable {B₁ B₂ E₁ E₂ : Type*}

/-- Reindexing branch vertices along `eB : B₁ ≃ B₂`, chain indices along `eE : E₁ ≃ E₂`, and
reversing the orientation of every chain `e` with `flip e = true` yields a canonical graph
isomorphism between the corresponding subdivided multigraphs. -/
def chainGraphReindexIso
    {src₁ dst₁ : E₁ → B₁} {len₁ : E₁ → ℕ} {src₂ dst₂ : E₂ → B₂} {len₂ : E₂ → ℕ}
    (eB : B₁ ≃ B₂) (eE : E₁ ≃ E₂) (flip : E₁ → Bool)
    (hlen : ∀ e : E₁, len₂ (eE e) = len₁ e)
    (hsrc : ∀ e : E₁, src₂ (eE e) = eB (if flip e then dst₁ e else src₁ e))
    (hdst : ∀ e : E₁, dst₂ (eE e) = eB (if flip e then src₁ e else dst₁ e)) :
    chainGraph src₁ dst₁ len₁ ≃g chainGraph src₂ dst₂ len₂ := by
  have hsym : ∀ e : E₁, s(src₂ (eE e), dst₂ (eE e)) = s(eB (src₁ e), eB (dst₁ e)) := by
    intro e; rw [hsrc e, hdst e]; cases flip e
    · rfl
    · exact Sym2.eq_swap
  let mapIdx : ∀ (e : E₁), Fin (len₁ e - 1) → Fin (len₂ (eE e) - 1) := fun e i ↦
    if flip e then ⟨len₁ e - 2 - i.val, by have := hlen e; have := i.isLt; omega⟩
    else ⟨i.val, by have := hlen e; have := i.isLt; omega⟩
  let invIdx : ∀ (e : E₂), Fin (len₂ e - 1) → Fin (len₁ (eE.symm e) - 1) := fun e j ↦
    if flip (eE.symm e) then
      ⟨len₁ (eE.symm e) - 2 - j.val, by
        have h := hlen (eE.symm e); rw [eE.apply_symm_apply] at h; have := j.isLt; omega⟩
    else
      ⟨j.val, by have h := hlen (eE.symm e); rw [eE.apply_symm_apply] at h; have := j.isLt; omega⟩
  let toFun : (B₁ ⊕ Σ e : E₁, Fin (len₁ e - 1)) → (B₂ ⊕ Σ e : E₂, Fin (len₂ e - 1))
    | Sum.inl u => Sum.inl (eB u)
    | Sum.inr ⟨e, i⟩ => Sum.inr ⟨eE e, mapIdx e i⟩
  let invFun : (B₂ ⊕ Σ e : E₂, Fin (len₂ e - 1)) → (B₁ ⊕ Σ e : E₁, Fin (len₁ e - 1))
    | Sum.inl u => Sum.inl (eB.symm u)
    | Sum.inr ⟨e, j⟩ => Sum.inr ⟨eE.symm e, invIdx e j⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro (u | ⟨e, i⟩)
    · simp [toFun, invFun]
    · simp only [toFun, invFun, Sum.inr.injEq]
      refine Sigma.ext (eE.symm_apply_apply e) ?_
      have hcast : ∀ {a b : E₁} (hab : a = b) (x : Fin (len₁ a - 1)) (y : Fin (len₁ b - 1)),
          x.val = y.val → HEq x y := by rintro a _ rfl x y hxy; exact heq_of_eq (Fin.ext hxy)
      refine hcast (eE.symm_apply_apply e) _ _ ?_
      have hl := congrArg len₁ (eE.symm_apply_apply e)
      have hf := congrArg flip (eE.symm_apply_apply e)
      have hval : (invIdx (eE e) (mapIdx e i)).val =
          if flip e then len₁ e - 2 - (mapIdx e i).val else (mapIdx e i).val := by
        dsimp only [invIdx]; cases hfl : flip e
        · rw [ite_eq_right (by rw [hf, hfl]; decide)]; rfl
        · rw [ite_eq_left (by rw [hf, hfl])]; dsimp only; rw [hl]; rfl
      rw [hval]; dsimp only [mapIdx]; cases hfl : flip e
      · simp
      · simp only [↓reduceIte]; have := i.isLt; omega
  have hright : Function.RightInverse invFun toFun := by
    rintro (u | ⟨e, j⟩)
    · simp [toFun, invFun]
    · simp only [toFun, invFun, Sum.inr.injEq]
      refine Sigma.ext (eE.apply_symm_apply e) ?_
      have hcast : ∀ {a b : E₂} (hab : a = b) (x : Fin (len₂ a - 1)) (y : Fin (len₂ b - 1)),
          x.val = y.val → HEq x y := by rintro a _ rfl x y hxy; exact heq_of_eq (Fin.ext hxy)
      refine hcast (eE.apply_symm_apply e) _ _ ?_
      have hl : len₂ e = len₁ (eE.symm e) := by simpa [eE.apply_symm_apply] using hlen (eE.symm e)
      dsimp only [invIdx, mapIdx]; cases flip (eE.symm e)
      · simp
      · simp only [↓reduceIte]; have := j.isLt; omega
  have hmap_inr : ∀ (u : B₁) (e : E₁) (i : Fin (len₁ e - 1)),
      (chainGraph src₂ dst₂ len₂).Adj (Sum.inl (eB u)) (Sum.inr ⟨eE e, mapIdx e i⟩) ↔
        (chainGraph src₁ dst₁ len₁).Adj (Sum.inl u) (Sum.inr ⟨e, i⟩) := by
    intro u e i
    simp only [chainGraph_adj_inl_inr]
    have hval : (mapIdx e i).val = if flip e then len₁ e - 2 - i.val else i.val := by
      dsimp only [mapIdx]; cases flip e <;> rfl
    rw [hsrc e, hdst e, hval, hlen e]
    cases flip e
    · simp only [Bool.false_eq_true, ↓reduceIte, eB.injective.eq_iff]
    · simp only [↓reduceIte, eB.injective.eq_iff]; have hi := i.isLt
      constructor
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact Or.inr ⟨rfl, by omega⟩
        · exact Or.inl ⟨rfl, by omega⟩
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact Or.inr ⟨rfl, by omega⟩
        · exact Or.inl ⟨rfl, by omega⟩
  refine { toEquiv := ⟨toFun, invFun, hleft, hright⟩, map_rel_iff' := ?_ }
  rintro (u | ⟨e₁, i₁⟩) (v | ⟨e₂, i₂⟩)
  · simp only [Equiv.coe_fn_mk, toFun, chainGraph_adj_inl_inl, ne_eq, eB.injective.eq_iff]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨e₂', hl2, heq⟩
      refine ⟨eE.symm e₂', ?_, ?_⟩
      · have h := hlen (eE.symm e₂'); rw [eE.apply_symm_apply] at h; omega
      · have hs := hsym (eE.symm e₂'); rw [eE.apply_symm_apply, heq, Sym2.eq_iff] at hs
        rw [Sym2.eq_iff]
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨eB.injective h1.symm, eB.injective h2.symm⟩
        · exact Or.inr ⟨eB.injective h2.symm, eB.injective h1.symm⟩
    · rintro ⟨e₁', hl1, heq⟩
      refine ⟨eE e₁', by rw [hlen e₁', hl1], ?_⟩
      rw [hsym e₁', Sym2.eq_iff]; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  · exact hmap_inr u e₂ i₂
  · rw [adj_comm, adj_comm (G := chainGraph src₁ dst₁ len₁)]; exact hmap_inr v e₁ i₁
  · simp only [Equiv.coe_fn_mk, toFun, chainGraph_adj_inr_inr, eE.injective.eq_iff]
    refine and_congr_right fun h ↦ ?_; subst h
    have h1 := i₁.isLt; have h2 := i₂.isLt
    dsimp only [mapIdx]; cases flip e₁
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]; omega

@[simp]
theorem chainGraphReindexIso_inl {B₁ B₂ E₁ E₂ : Type*}
    {src₁ dst₁ : E₁ → B₁} {len₁ : E₁ → ℕ} {src₂ dst₂ : E₂ → B₂} {len₂ : E₂ → ℕ}
    (eB : B₁ ≃ B₂) (eE : E₁ ≃ E₂) (flip : E₁ → Bool)
    (hlen : ∀ e : E₁, len₂ (eE e) = len₁ e)
    (hsrc : ∀ e : E₁, src₂ (eE e) = eB (if flip e then dst₁ e else src₁ e))
    (hdst : ∀ e : E₁, dst₂ (eE e) = eB (if flip e then src₁ e else dst₁ e)) (u : B₁) :
    chainGraphReindexIso eB eE flip hlen hsrc hdst (Sum.inl u) = Sum.inl (eB u) := rfl

end ChainGraphReindex

/-! ### 2. Tadpole Attachment (`attachTadpole`) -/

section AttachTadpole

variable {V W : Type*}

/-- The simple graph obtained from `G : SimpleGraph V` by attaching a tadpole of bridge length
`L` (`L ≥ 0`) and cycle length `c` (`c ≥ 3`) at base vertex `v₀ : V`. When `L = 0`, a `c`-cycle is
attached directly at `v₀` (increasing `degree v₀` by `2`); when `L ≥ 1`, a bridge path of `L` edges
joins `v₀` to the degree-`3` junction `L - 1` on a `c`-cycle (increasing `degree v₀` by `1`). -/
def attachTadpole (G : SimpleGraph V) (v₀ : V) (L c : ℕ) :
    SimpleGraph (V ⊕ Fin (L + c - 1)) where
  Adj
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr i => u = v₀ ∧ (i.val = 0 ∨ (L = 0 ∧ i.val + 1 = c - 1))
    | Sum.inr i, Sum.inl u => u = v₀ ∧ (i.val = 0 ∨ (L = 0 ∧ i.val + 1 = c - 1))
    | Sum.inr i, Sum.inr j =>
        (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨
        (0 < L ∧ 2 ≤ c ∧ ((i.val = L - 1 ∧ j.val + 1 = L + c - 1) ∨
                          (j.val = L - 1 ∧ i.val + 1 = L + c - 1)))
  symm := ⟨by
    rintro (u | i) (v | j) h
    · exact h.symm
    · exact h
    · exact h
    · rcases h with (h | h) | ⟨hL, hc2, h | h⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨hL, hc2, Or.inr h⟩
      · exact Or.inr ⟨hL, hc2, Or.inl h⟩⟩
  loopless := ⟨by
    rintro (u | i) h
    · exact G.loopless.irrefl u h
    · rcases h with (h | h) | ⟨hL, hc2, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega⟩

theorem attachTadpole_def (G : SimpleGraph V) (v₀ : V) (L c : ℕ) :
    (G.attachTadpole v₀ L c).Adj = fun x y ↦ match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inl u, Sum.inr i => u = v₀ ∧ (i.val = 0 ∨ (L = 0 ∧ i.val + 1 = c - 1))
      | Sum.inr i, Sum.inl u => u = v₀ ∧ (i.val = 0 ∨ (L = 0 ∧ i.val + 1 = c - 1))
      | Sum.inr i, Sum.inr j =>
          (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨
          (0 < L ∧ 2 ≤ c ∧ ((i.val = L - 1 ∧ j.val + 1 = L + c - 1) ∨
                            (j.val = L - 1 ∧ i.val + 1 = L + c - 1))) := rfl

@[simp, grind =]
theorem attachTadpole_adj_inl_inl (G : SimpleGraph V) (v₀ : V) (L c : ℕ) (u v : V) :
    (G.attachTadpole v₀ L c).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
theorem attachTadpole_adj_inl_inr (G : SimpleGraph V) (v₀ : V) (L c : ℕ)
    (u : V) (i : Fin (L + c - 1)) :
    (G.attachTadpole v₀ L c).Adj (Sum.inl u) (Sum.inr i) ↔
      u = v₀ ∧ (i.val = 0 ∨ (L = 0 ∧ i.val + 1 = c - 1)) := Iff.rfl

@[simp, grind =]
theorem attachTadpole_adj_inr_inl (G : SimpleGraph V) (v₀ : V) (L c : ℕ)
    (i : Fin (L + c - 1)) (u : V) :
    (G.attachTadpole v₀ L c).Adj (Sum.inr i) (Sum.inl u) ↔
      u = v₀ ∧ (i.val = 0 ∨ (L = 0 ∧ i.val + 1 = c - 1)) := Iff.rfl

@[simp, grind =]
theorem attachTadpole_adj_inr_inr (G : SimpleGraph V) (v₀ : V) (L c : ℕ)
    (i j : Fin (L + c - 1)) :
    (G.attachTadpole v₀ L c).Adj (Sum.inr i) (Sum.inr j) ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨
      (0 < L ∧ 2 ≤ c ∧ ((i.val = L - 1 ∧ j.val + 1 = L + c - 1) ∨
                        (j.val = L - 1 ∧ i.val + 1 = L + c - 1))) := Iff.rfl

/-- Decidable adjacency on `G.attachTadpole v₀ L c`. -/
instance instDecidableRelAttachTadpole [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) (L c : ℕ) : DecidableRel (G.attachTadpole v₀ L c).Adj
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (G.Adj u v))
  | Sum.inl u, Sum.inr i =>
      inferInstanceAs (Decidable (u = v₀ ∧ (i.val = 0 ∨ (L = 0 ∧ i.val + 1 = c - 1))))
  | Sum.inr i, Sum.inl u =>
      inferInstanceAs (Decidable (u = v₀ ∧ (i.val = 0 ∨ (L = 0 ∧ i.val + 1 = c - 1))))
  | Sum.inr i, Sum.inr j =>
      inferInstanceAs (Decidable ((i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨
        (0 < L ∧ 2 ≤ c ∧ ((i.val = L - 1 ∧ j.val + 1 = L + c - 1) ∨
                          (j.val = L - 1 ∧ i.val + 1 = L + c - 1)))))

/-- Graph isomorphisms commute with `attachTadpole`. -/
def attachTadpoleCongr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v₀ : V) (L c : ℕ) : G.attachTadpole v₀ L c ≃g H.attachTadpole (e v₀) L c where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl _)
  map_rel_iff' := by
    rintro (u | i) (v | j)
    · exact e.map_rel_iff
    · simp
    · simp
    · simp

@[simp]
theorem attachTadpoleCongr_inl {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v₀ : V) (L c : ℕ) (u : V) : attachTadpoleCongr e v₀ L c (Sum.inl u) = Sum.inl (e u) := rfl

@[simp]
theorem attachTadpoleCongr_inr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v₀ : V) (L c : ℕ) (i : Fin (L + c - 1)) :
    attachTadpoleCongr e v₀ L c (Sum.inr i) = Sum.inr i := rfl

/-- Attaching a tadpole at `v₀` leaves the degree of every other base vertex `u ≠ v₀` unchanged. -/
theorem degree_attachTadpole_inl_ne [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) (L c : ℕ) {u : V} (hu : u ≠ v₀) :
    (G.attachTadpole v₀ L c).degree (Sum.inl u) = G.degree u := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hset : (G.attachTadpole v₀ L c).neighborFinset (Sum.inl u) =
      (G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (w | i) <;> simp [mem_neighborFinset, hu]
  rw [hset, Finset.card_map]

/-- Attaching a tadpole of bridge length `L` and cycle length `c ≥ 3` at `v₀` increases the degree
of `v₀` by `2` when `L = 0` and by `1` when `0 < L`. -/
theorem degree_attachTadpole_inl_self [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) (L c : ℕ) (hc : 3 ≤ c) :
    (G.attachTadpole v₀ L c).degree (Sum.inl v₀) = G.degree v₀ + if L = 0 then 2 else 1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let partL : Finset (V ⊕ Fin (L + c - 1)) :=
    (G.neighborFinset v₀).map ⟨Sum.inl, Sum.inl_injective⟩
  have hdisj : ∀ S : Finset (Fin (L + c - 1)),
      Disjoint partL (S.map ⟨Sum.inr, Sum.inr_injective⟩) :=
    fun S ↦ Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [partL, Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; cases h
  by_cases hL : L = 0
  · subst hL; simp only [↓reduceIte]
    let i0 : Fin (0 + c - 1) := ⟨0, by omega⟩
    let i1 : Fin (0 + c - 1) := ⟨c - 2, by omega⟩
    have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
    have hset : (G.attachTadpole v₀ 0 c).neighborFinset (Sum.inl v₀) =
        partL ∪ ({i0, i1} : Finset (Fin (0 + c - 1))).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (w | i)
      · simp [partL, mem_neighborFinset]
      · simp only [partL, mem_neighborFinset, attachTadpole_adj_inl_inr, true_and, Finset.mem_union,
          Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
          false_or, Sum.inr.injEq, exists_eq_right, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h0 | h1)
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext (by dsimp only [i1]; omega))
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (by dsimp only [i1]; omega)
    rw [hset, Finset.card_union_of_disjoint (hdisj _), Finset.card_map, Finset.card_map,
      Finset.card_pair hne]
  · simp only [hL, ↓reduceIte]
    let i0 : Fin (L + c - 1) := ⟨0, by omega⟩
    have hset : (G.attachTadpole v₀ L c).neighborFinset (Sum.inl v₀) =
        partL ∪ ({i0} : Finset (Fin (L + c - 1))).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (w | i)
      · simp [partL, mem_neighborFinset]
      · simp only [partL, mem_neighborFinset, attachTadpole_adj_inl_inr, true_and, hL, false_and,
          or_false, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq,
          and_false, exists_false, false_or, Sum.inr.injEq, exists_eq_right, Finset.mem_singleton]
        exact ⟨fun h0 ↦ Fin.ext h0, fun h ↦ congrArg Fin.val h⟩
    rw [hset, Finset.card_union_of_disjoint (hdisj _), Finset.card_map, Finset.card_map,
      Finset.card_singleton]

/-- Every new vertex `Sum.inr i` of `G.attachTadpole v₀ L c` (`3 ≤ c`) has degree `3` when
`0 < L ∧ i.1 = L - 1` (the bridge-to-cycle junction) and degree `2` otherwise. -/
theorem degree_attachTadpole_inr [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) (L c : ℕ) (hc : 3 ≤ c) (i : Fin (L + c - 1)) :
    (G.attachTadpole v₀ L c).degree (Sum.inr i) =
      if 0 < L ∧ i.val = L - 1 then 3 else 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]; have hi := i.isLt
  by_cases hjunc : 0 < L ∧ i.val = L - 1
  · rw [ite_eq_left hjunc]; obtain ⟨hL, hiL⟩ := hjunc
    let prevV : V ⊕ Fin (L + c - 1) :=
      if h0 : i.val = 0 then Sum.inl v₀ else Sum.inr ⟨i.val - 1, by omega⟩
    let nextV : V ⊕ Fin (L + c - 1) := Sum.inr ⟨i.val + 1, by omega⟩
    let endV : V ⊕ Fin (L + c - 1) := Sum.inr ⟨L + c - 2, by omega⟩
    have h12 : prevV ≠ nextV := by
      dsimp only [prevV, nextV]; split_ifs
      · exact Sum.inl_ne_inr
      · intro h; have := congrArg Fin.val (Sum.inr.inj h); dsimp only at this; omega
    have h13 : prevV ≠ endV := by
      dsimp only [prevV, endV]; split_ifs
      · exact Sum.inl_ne_inr
      · intro h; have := congrArg Fin.val (Sum.inr.inj h); dsimp only at this; omega
    have h23 : nextV ≠ endV := fun h ↦ by
      have := congrArg Fin.val (Sum.inr.inj h); dsimp only [nextV, endV] at this; omega
    have hset : (G.attachTadpole v₀ L c).neighborFinset (Sum.inr i) = {prevV, nextV, endV} := by
      ext (u | j)
      · rw [mem_neighborFinset, attachTadpole_adj_inr_inl]
        simp only [Finset.mem_insert, Finset.mem_singleton, nextV, endV, reduceCtorEq, or_false]
        dsimp only [prevV]; split_ifs with h0
        · simp [h0]
        · simp only [iff_false, not_and]; intro _; push Not; exact ⟨h0, fun hL0 ↦ by omega⟩
      · rw [mem_neighborFinset, attachTadpole_adj_inr_inr]
        simp only [Finset.mem_insert, Finset.mem_singleton]; have hj := j.isLt
        dsimp only [prevV, nextV, endV]; split_ifs with h0
        · simp only [false_or, Sum.inr.injEq, Fin.ext_iff]; omega
        · simp only [Sum.inr.injEq, Fin.ext_iff]; omega
    rw [hset, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  · rw [ite_eq_right hjunc]
    let leftV : V ⊕ Fin (L + c - 1) :=
      if h0 : i.val = 0 then Sum.inl v₀ else Sum.inr ⟨i.val - 1, by omega⟩
    let rightV : V ⊕ Fin (L + c - 1) :=
      if h1 : i.val + 1 = L + c - 1 then
        if hL : L = 0 then Sum.inl v₀ else Sum.inr ⟨L - 1, by omega⟩
      else Sum.inr ⟨i.val + 1, by omega⟩
    have hne : leftV ≠ rightV := by
      dsimp only [leftV, rightV]
      by_cases h0 : i.val = 0 <;> by_cases h1 : i.val + 1 = L + c - 1
      · omega
      · rw [dite_eq_left h0, dite_eq_right h1]; exact Sum.inl_ne_inr
      · rw [dite_eq_right h0, dite_eq_left h1]; by_cases hL : L = 0
        · rw [dite_eq_left hL]; exact Sum.inr_ne_inl
        · rw [dite_eq_right hL]; intro h
          have := congrArg Fin.val (Sum.inr.inj h); dsimp only at this; omega
      · rw [dite_eq_right h0, dite_eq_right h1]; intro h
        have := congrArg Fin.val (Sum.inr.inj h); dsimp only at this; omega
    have hset : (G.attachTadpole v₀ L c).neighborFinset (Sum.inr i) = {leftV, rightV} := by
      ext (u | j)
      · rw [mem_neighborFinset, attachTadpole_adj_inr_inl]
        simp only [Finset.mem_insert, Finset.mem_singleton]; dsimp only [leftV, rightV]
        by_cases h0 : i.val = 0 <;> by_cases h1 : i.val + 1 = L + c - 1
        · omega
        · rw [dite_eq_left h0, dite_eq_right h1]; simp [h0]
        · rw [dite_eq_right h0, dite_eq_left h1]; by_cases hL : L = 0
          · rw [dite_eq_left hL]; simp [hL, h0, show i.val + 1 = c - 1 by omega]
          · rw [dite_eq_right hL]; simp [h0, hL]
        · rw [dite_eq_right h0, dite_eq_right h1]
          simp only [reduceCtorEq, or_self, iff_false, not_and]
          intro _; push Not; exact ⟨h0, fun hL ↦ by omega⟩
      · rw [mem_neighborFinset, attachTadpole_adj_inr_inr]
        simp only [Finset.mem_insert, Finset.mem_singleton]; have hj := j.isLt
        dsimp only [leftV, rightV]
        by_cases h0 : i.val = 0 <;> by_cases h1 : i.val + 1 = L + c - 1
        · omega
        · rw [dite_eq_left h0, dite_eq_right h1]
          simp only [reduceCtorEq, false_or, Sum.inr.injEq, Fin.ext_iff]; omega
        · rw [dite_eq_right h0, dite_eq_left h1]; by_cases hL : L = 0
          · rw [dite_eq_left hL]; simp only [reduceCtorEq, or_false, Sum.inr.injEq, Fin.ext_iff]
            omega
          · rw [dite_eq_right hL]; simp only [Sum.inr.injEq, Fin.ext_iff]; omega
        · rw [dite_eq_right h0, dite_eq_right h1]; simp only [Sum.inr.injEq, Fin.ext_iff]; omega
    rw [hset, Finset.card_pair hne]

/-- Attaching a tadpole of bridge length `L` and cycle length `c ≥ 3` adds `L + c` edges (and
`L + c - 1` vertices, thus increasing the cyclomatic number `|E| - |V|` by `1`). -/
theorem card_edgeFinset_attachTadpole [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) (L c : ℕ) (hc : 3 ≤ c) :
    (G.attachTadpole v₀ L c).edgeFinset.card = G.edgeFinset.card + (L + c) := by
  classical
  have hhand := (G.attachTadpole v₀ L c).sum_degrees_eq_twice_card_edges
  have hhandG := G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hhand
  have hleft : ∑ u : V, (G.attachTadpole v₀ L c).degree (Sum.inl u) =
      (∑ u : V, G.degree u) + if L = 0 then 2 else 1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun u ↦ (G.attachTadpole v₀ L c).degree (Sum.inl u))
        (Finset.mem_univ v₀),
      ← Finset.add_sum_erase Finset.univ (fun u ↦ G.degree u) (Finset.mem_univ v₀),
      degree_attachTadpole_inl_self G v₀ L c hc,
      Finset.sum_congr rfl fun u hu ↦ degree_attachTadpole_inl_ne G v₀ L c
        (Finset.ne_of_mem_erase hu)]
    omega
  have hright : ∑ i : Fin (L + c - 1), (G.attachTadpole v₀ L c).degree (Sum.inr i) =
      2 * (L + c - 1) + if L = 0 then 0 else 1 := by
    simp_rw [degree_attachTadpole_inr G v₀ L c hc]
    by_cases hL : L = 0
    · simp [hL, mul_comm]
    · simp only [hL, ↓reduceIte]
      let j₀ : Fin (L + c - 1) := ⟨L - 1, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hj₀ : (if 0 < L ∧ j₀.val = L - 1 then 3 else 2) = 3 := ite_eq_left ⟨by omega, rfl⟩
      have her : ∑ i ∈ Finset.univ.erase j₀, (if 0 < L ∧ i.val = L - 1 then 3 else 2) =
          ∑ i ∈ Finset.univ.erase j₀, 2 :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_right fun ⟨_, h⟩ ↦
          Finset.ne_of_mem_erase hi (Fin.ext h)
      rw [hj₀, her, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_univ, Fintype.card_fin]
      simp only [smul_eq_mul]; omega
  rw [hleft, hright] at hhand; split_ifs at hhand <;> omega

/-- Auxiliary segment walk along consecutive tadpole indices `k, k + 1, …, k + r` inside
`G.attachTadpole v₀ L c`. -/
def attachTadpoleSegWalk (G : SimpleGraph V) (v₀ : V) (L c : ℕ) :
    ∀ (r k : ℕ) (hk : k + r < L + c - 1),
      (G.attachTadpole v₀ L c).Walk (Sum.inr ⟨k, by omega⟩) (Sum.inr ⟨k + r, hk⟩)
  | 0, k, _ => Walk.nil
  | r + 1, k, hk =>
    Walk.cons ((attachTadpole_adj_inr_inr G v₀ L c ⟨k, by omega⟩ ⟨k + 1, by omega⟩).mpr
        (Or.inl (Or.inl rfl)))
      ((attachTadpoleSegWalk G v₀ L c r (k + 1) (by omega)).copy rfl
        (congrArg Sum.inr (Fin.ext (by dsimp only; omega))))

private theorem attachTadpoleSegWalk_length (G : SimpleGraph V) (v₀ : V) (L c : ℕ) :
    ∀ (r k : ℕ) (hk : k + r < L + c - 1), (attachTadpoleSegWalk G v₀ L c r k hk).length = r
  | 0, _, _ => rfl
  | r + 1, k, hk => by
    simp [attachTadpoleSegWalk, attachTadpoleSegWalk_length G v₀ L c r (k + 1) (by omega)]

private theorem attachTadpoleSegWalk_getVert (G : SimpleGraph V) (v₀ : V) (L c : ℕ) :
    ∀ (r k : ℕ) (hk : k + r < L + c - 1) (j : ℕ) (hj : j ≤ r),
      (attachTadpoleSegWalk G v₀ L c r k hk).getVert j = Sum.inr ⟨k + j, by omega⟩
  | 0, k, _, j, hj => by
    obtain rfl : j = 0 := by omega
    simp [attachTadpoleSegWalk]
  | r + 1, k, hk, 0, _ => by simp [attachTadpoleSegWalk]
  | r + 1, k, hk, j + 1, hj => by
    simp only [attachTadpoleSegWalk, Walk.getVert_cons_succ, Walk.getVert_copy]
    rw [attachTadpoleSegWalk_getVert G v₀ L c r (k + 1) (by omega) j (by omega)]
    exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))

private theorem attachTadpoleSegWalk_isPath (G : SimpleGraph V) (v₀ : V) (L c : ℕ) :
    ∀ (r k : ℕ) (hk : k + r < L + c - 1), (attachTadpoleSegWalk G v₀ L c r k hk).IsPath
  | 0, _, _ => Walk.IsPath.nil
  | r + 1, k, hk => by
    refine Walk.IsPath.cons
      ((Walk.isPath_copy ..).mpr (attachTadpoleSegWalk_isPath G v₀ L c r (k + 1) (by omega))) ?_
    intro hmem; rw [Walk.mem_support_iff_exists_getVert] at hmem
    obtain ⟨j, hget, hj⟩ := hmem
    rw [Walk.length_copy, attachTadpoleSegWalk_length] at hj
    rw [Walk.getVert_copy, attachTadpoleSegWalk_getVert G v₀ L c r (k + 1) (by omega) j hj] at hget
    have := congrArg Fin.val (Sum.inr.inj hget); dsimp only at this; omega

/-- The bridge path of length `L` from `Sum.inl v₀` to the cycle junction
`Sum.inr ⟨L - 1, _⟩` in `G.attachTadpole v₀ L c` (for `0 < L` and `3 ≤ c`). -/
def attachTadpoleBridgeWalk (G : SimpleGraph V) (v₀ : V) (L c : ℕ) (hL : 0 < L) (hc : 3 ≤ c) :
    (G.attachTadpole v₀ L c).Walk (Sum.inl v₀) (Sum.inr ⟨L - 1, by omega⟩) :=
  Walk.cons ((attachTadpole_adj_inl_inr G v₀ L c v₀ ⟨0, by omega⟩).mpr ⟨rfl, Or.inl rfl⟩)
    ((attachTadpoleSegWalk G v₀ L c (L - 1) 0 (by omega)).copy rfl
      (congrArg Sum.inr (Fin.ext (by dsimp only; omega))))

/-- `attachTadpoleBridgeWalk` has length `L`. -/
theorem attachTadpoleBridgeWalk_length (G : SimpleGraph V) (v₀ : V) (L c : ℕ)
    (hL : 0 < L) (hc : 3 ≤ c) : (attachTadpoleBridgeWalk G v₀ L c hL hc).length = L := by
  simp only [attachTadpoleBridgeWalk, Walk.length_cons, Walk.length_copy,
    attachTadpoleSegWalk_length]; omega

/-- Every strictly internal vertex `0 < k < L` of `attachTadpoleBridgeWalk` is
`Sum.inr ⟨k - 1, _⟩`. -/
theorem attachTadpoleBridgeWalk_getVert_of_pos_of_lt (G : SimpleGraph V) (v₀ : V) (L c : ℕ)
    (hL : 0 < L) (hc : 3 ≤ c) {k : ℕ} (hk0 : 0 < k) (hkL : k < L) :
    (attachTadpoleBridgeWalk G v₀ L c hL hc).getVert k = Sum.inr ⟨k - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
  simp only [attachTadpoleBridgeWalk, Walk.getVert_cons_succ, Walk.getVert_copy]
  rw [attachTadpoleSegWalk_getVert G v₀ L c (L - 1) 0 (by omega) m (by omega)]
  exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))

/-- `attachTadpoleBridgeWalk` is a simple path. -/
theorem attachTadpoleBridgeWalk_isPath (G : SimpleGraph V) (v₀ : V) (L c : ℕ)
    (hL : 0 < L) (hc : 3 ≤ c) : (attachTadpoleBridgeWalk G v₀ L c hL hc).IsPath := by
  refine Walk.IsPath.cons
    ((Walk.isPath_copy ..).mpr (attachTadpoleSegWalk_isPath G v₀ L c (L - 1) 0 (by omega))) ?_
  intro hmem; rw [Walk.mem_support_iff_exists_getVert] at hmem
  obtain ⟨j, hget, hj⟩ := hmem
  rw [Walk.length_copy, attachTadpoleSegWalk_length] at hj
  rw [Walk.getVert_copy, attachTadpoleSegWalk_getVert G v₀ L c (L - 1) 0 (by omega) j hj] at hget
  cases hget

/-- The junction vertex of the attached cycle in `G.attachTadpole v₀ L c` (`3 ≤ c`): `Sum.inl v₀`
when `L = 0`, and `Sum.inr ⟨L - 1, _⟩` when `0 < L`. -/
def attachTadpoleRoot (v₀ : V) (L c : ℕ) (hc : 3 ≤ c) : V ⊕ Fin (L + c - 1) :=
  if L = 0 then Sum.inl v₀ else Sum.inr ⟨L - 1, by omega⟩

theorem attachTadpoleRoot_def (v₀ : V) (L c : ℕ) (hc : 3 ≤ c) :
    attachTadpoleRoot v₀ L c hc =
      if L = 0 then Sum.inl v₀ else Sum.inr ⟨L - 1, by omega⟩ := rfl

@[simp, grind =]
theorem attachTadpoleRoot_zero (v₀ : V) (c : ℕ) (hc : 3 ≤ c) :
    attachTadpoleRoot v₀ 0 c hc = Sum.inl v₀ := ite_eq_left rfl

@[simp, grind =]
theorem attachTadpoleRoot_of_pos (v₀ : V) {L : ℕ} (hL : 0 < L) (c : ℕ) (hc : 3 ≤ c) :
    attachTadpoleRoot v₀ L c hc = Sum.inr ⟨L - 1, by omega⟩ :=
  ite_eq_right (Nat.ne_of_gt hL)

/-- The canonical cycle walk of length `c` rooted at `attachTadpoleRoot v₀ L c hc` in
`G.attachTadpole v₀ L c` (`3 ≤ c`). -/
def attachTadpoleCycleWalk (G : SimpleGraph V) (v₀ : V) (L c : ℕ) (hc : 3 ≤ c) :
    (G.attachTadpole v₀ L c).Walk (attachTadpoleRoot v₀ L c hc) (attachTadpoleRoot v₀ L c hc) :=
  if hL : L = 0 then
    have hroot : attachTadpoleRoot v₀ L c hc = Sum.inl v₀ := by simp [attachTadpoleRoot, hL]
    (Walk.cons ((attachTadpole_adj_inl_inr G v₀ L c v₀ ⟨0, by omega⟩).mpr ⟨rfl, Or.inl rfl⟩)
      ((attachTadpoleSegWalk G v₀ L c (c - 2) 0 (by omega)).append
        (Walk.cons ((attachTadpole_adj_inr_inl G v₀ L c ⟨0 + (c - 2), by omega⟩ v₀).mpr
          ⟨rfl, Or.inr ⟨hL, by dsimp only; omega⟩⟩) Walk.nil))).copy hroot.symm hroot.symm
  else
    have hroot : attachTadpoleRoot v₀ L c hc = Sum.inr ⟨L - 1, by omega⟩ := by
      simp [attachTadpoleRoot, hL]
    (Walk.cons ((attachTadpole_adj_inr_inr G v₀ L c ⟨L - 1, by omega⟩ ⟨L, by omega⟩).mpr
        (Or.inl (Or.inl (by dsimp only; omega))))
      ((attachTadpoleSegWalk G v₀ L c (c - 2) L (by omega)).append
        (Walk.cons ((attachTadpole_adj_inr_inr G v₀ L c ⟨L + (c - 2), by omega⟩
          ⟨L - 1, by omega⟩).mpr (Or.inr ⟨by omega, by omega,
            Or.inr ⟨rfl, by dsimp only; omega⟩⟩)) Walk.nil))).copy hroot.symm hroot.symm

/-- `attachTadpoleCycleWalk` has length `c`. -/
theorem attachTadpoleCycleWalk_length (G : SimpleGraph V) (v₀ : V) (L c : ℕ) (hc : 3 ≤ c) :
    (attachTadpoleCycleWalk G v₀ L c hc).length = c := by
  dsimp only [attachTadpoleCycleWalk]
  split_ifs with hL <;>
    rw [Walk.length_copy, Walk.length_cons, Walk.length_append, Walk.length_cons, Walk.length_nil,
      attachTadpoleSegWalk_length] <;> omega

/-- Every strictly interior vertex `0 < k < c` of `attachTadpoleCycleWalk G v₀ L c hc` is
`Sum.inr ⟨L + k - 1, _⟩`. -/
theorem attachTadpoleCycleWalk_getVert_of_pos_of_lt (G : SimpleGraph V) (v₀ : V)
    (L c : ℕ) (hc : 3 ≤ c) {k : ℕ} (hk0 : 0 < k) (hkc : k < c) :
    (attachTadpoleCycleWalk G v₀ L c hc).getVert k = Sum.inr ⟨L + k - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
  dsimp only [attachTadpoleCycleWalk]
  split_ifs with hL
  · rw [Walk.getVert_copy, Walk.getVert_cons_succ, Walk.getVert_append',
      ite_eq_left (show m ≤ (attachTadpoleSegWalk G v₀ L c (c - 2) 0 (by omega)).length by
        rw [attachTadpoleSegWalk_length]; omega),
      attachTadpoleSegWalk_getVert G v₀ L c (c - 2) 0 (by omega) m (by omega)]
    exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  · rw [Walk.getVert_copy, Walk.getVert_cons_succ, Walk.getVert_append',
      ite_eq_left (show m ≤ (attachTadpoleSegWalk G v₀ L c (c - 2) L (by omega)).length by
        rw [attachTadpoleSegWalk_length]; omega),
      attachTadpoleSegWalk_getVert G v₀ L c (c - 2) L (by omega) m (by omega)]
    exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))

private theorem segWalk_cycle_aux (G : SimpleGraph V) (v₀ : V) (L c r k : ℕ)
    (hk : k + r < L + c - 1) (hr : 1 ≤ r) (w : V ⊕ Fin (L + c - 1))
    (h1 : (G.attachTadpole v₀ L c).Adj w (Sum.inr ⟨k, by omega⟩))
    (h2 : (G.attachTadpole v₀ L c).Adj (Sum.inr ⟨k + r, by omega⟩) w)
    (hnot : ∀ j (hj : j ≤ r), Sum.inr ⟨k + j, by omega⟩ ≠ w) :
    (Walk.cons h1
      ((attachTadpoleSegWalk G v₀ L c r k hk).append (Walk.cons h2 Walk.nil))).IsCycle := by
  have hp : ((attachTadpoleSegWalk G v₀ L c r k hk).append (Walk.cons h2 Walk.nil)).IsPath := by
    rw [Walk.isPath_def]
    have hsupp : ((attachTadpoleSegWalk G v₀ L c r k hk).append (Walk.cons h2 Walk.nil)).support =
        (attachTadpoleSegWalk G v₀ L c r k hk).support ++ [w] := by
      rw [Walk.support_append, Walk.support_cons, Walk.support_nil]; rfl
    rw [hsupp, List.nodup_append]
    refine ⟨(attachTadpoleSegWalk_isPath G v₀ L c r k hk).support_nodup, List.nodup_singleton w,
      fun a ha b hb heq ↦ ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    rw [Walk.mem_support_iff_exists_getVert] at ha; obtain ⟨j, hget, hj⟩ := ha
    rw [attachTadpoleSegWalk_length] at hj
    rw [attachTadpoleSegWalk_getVert G v₀ L c r k hk j hj] at hget
    exact hnot j hj (hget.trans heq)
  have he : s(w, Sum.inr ⟨k, by omega⟩) ∉
      ((attachTadpoleSegWalk G v₀ L c r k hk).append (Walk.cons h2 Walk.nil)).edges := by
    rw [Walk.edges_append, List.mem_append, not_or]; constructor
    · intro hmem
      have hsub := Walk.fst_mem_support_of_mem_edges _ hmem
      rw [Walk.mem_support_iff_exists_getVert] at hsub; obtain ⟨j, hget, hj⟩ := hsub
      rw [attachTadpoleSegWalk_length] at hj
      rw [attachTadpoleSegWalk_getVert G v₀ L c r k hk j hj] at hget
      exact hnot j hj hget
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton, Sym2.eq_iff]
      rintro (⟨ha, _⟩ | ⟨_, hb⟩)
      · exact hnot r le_rfl ha.symm
      · have := congrArg Fin.val (Sum.inr.inj hb); dsimp only at this; omega
  rw [Walk.isCycle_def]
  exact ⟨Walk.IsTrail.cons hp.isTrail h1 he, by simp,
    by rw [Walk.support_cons, List.tail_cons]; exact hp.support_nodup⟩

/-- `attachTadpoleCycleWalk` is a simple cycle of length `c`. -/
theorem attachTadpoleCycleWalk_isCycle (G : SimpleGraph V) (v₀ : V) (L c : ℕ) (hc : 3 ≤ c) :
    (attachTadpoleCycleWalk G v₀ L c hc).IsCycle := by
  dsimp only [attachTadpoleCycleWalk]
  split_ifs with hL <;> rw [Walk.isCycle_copy]
  · exact segWalk_cycle_aux G v₀ L c (c - 2) 0 (by omega) (by omega) (Sum.inl v₀) _ _
      (fun _ _ h ↦ Sum.inr_ne_inl h)
  · exact segWalk_cycle_aux G v₀ L c (c - 2) L (by omega) (by omega) (Sum.inr ⟨L - 1, by omega⟩)
      _ _ (fun _ _ h ↦ by have := congrArg Fin.val (Sum.inr.inj h); dsimp only at this; omega)

private theorem reachable_of_path_attachTadpole {G : SimpleGraph V} {v₀ : V} {L c : ℕ}
    {a b : V ⊕ Fin (L + c - 1)} (q : (G.attachTadpole v₀ L c).Walk a b) (hq : q.IsPath) :
    ∀ {x y : V}, a = Sum.inl x → b = Sum.inl y → G.Reachable x y := by
  induction q with
  | nil => intro x y hx hy; exact (Sum.inl.inj (hx.symm.trans hy)) ▸ Reachable.refl x
  | @cons a mid d hadj r ih =>
    intro x y hx hy; subst hx
    cases mid with
    | inl w => exact Reachable.trans (Adj.reachable hadj) (ih hq.of_cons rfl hy)
    | inr i =>
      have hxv₀ : x = v₀ := hadj.1; subst hxv₀
      have hlast : ∀ {a' b' : V ⊕ Fin (L + c - 1)} (p : (G.attachTadpole x L c).Walk a' b'),
          (∃ i', a' = Sum.inr i') → (∃ y', b' = Sum.inl y') → Sum.inl x ∈ p.support := by
        intro a' b' p; induction p with
        | nil => rintro ⟨_, h1⟩ ⟨_, h2⟩; cases h1.symm.trans h2
        | @cons u v w huv p' ihp =>
          rintro ⟨i', rfl⟩ ⟨y', hy'⟩; cases v with
          | inl z =>
            have hzv : z = x := huv.1; subst hzv
            exact List.mem_cons_of_mem _ p'.start_mem_support
          | inr j => exact List.mem_cons_of_mem _ (ihp ⟨j, rfl⟩ ⟨y', hy'⟩)
      exact absurd (hlast r ⟨i, rfl⟩ ⟨y, hy⟩) ((Walk.cons_isPath_iff hadj _).mp hq).2

/-- `G.attachTadpole v₀ L c` (`3 ≤ c`) is connected if and only if `G` is connected. -/
theorem connected_attachTadpole_iff (G : SimpleGraph V) (v₀ : V) (L c : ℕ) (hc : 3 ≤ c) :
    (G.attachTadpole v₀ L c).Connected ↔ G.Connected := by
  constructor
  · intro hConn; have : Nonempty V := ⟨v₀⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p, hp⟩ := (hConn (Sum.inl u) (Sum.inl v)).exists_isPath
    exact reachable_of_path_attachTadpole p hp rfl rfl
  · intro hConn; have : Nonempty (V ⊕ Fin (L + c - 1)) := ⟨Sum.inl v₀⟩
    have hlift : ∀ {u v : V}, G.Reachable u v →
        (G.attachTadpole v₀ L c).Reachable (Sum.inl u) (Sum.inl v) :=
      fun h ↦ h.map ⟨Sum.inl, fun hadj ↦ hadj⟩
    have hreach : ∀ i : Fin (L + c - 1),
        (G.attachTadpole v₀ L c).Reachable (Sum.inl v₀) (Sum.inr i) := fun i ↦
      (Adj.reachable ((attachTadpole_adj_inl_inr G v₀ L c v₀ ⟨0, by omega⟩).mpr
        ⟨rfl, Or.inl rfl⟩)).trans
        ⟨(attachTadpoleSegWalk G v₀ L c i.val 0 (by have := i.isLt; omega)).copy rfl
          (congrArg Sum.inr (Fin.ext (by simp)))⟩
    refine ⟨fun x y ↦ ?_⟩
    rcases x with u | i <;> rcases y with v | j
    · exact hlift (hConn u v)
    · exact (hlift (hConn u v₀)).trans (hreach j)
    · exact (hreach i).symm.trans (hlift (hConn v₀ v))
    · exact (hreach i).symm.trans (hreach j)

/-- Minimum-degree-`2` propagation for `attachTadpole`: if every vertex of `G` other than `v₀` has
degree at least `2`, and `G.degree v₀ + (if L = 0 then 2 else 1) ≥ 2`, then every vertex of
`G.attachTadpole v₀ L c` (`3 ≤ c`) has degree at least `2`. -/
theorem two_le_degree_attachTadpole [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) (L c : ℕ) (hc : 3 ≤ c)
    (hOther : ∀ u : V, u ≠ v₀ → 2 ≤ G.degree u)
    (hv₀ : 2 ≤ G.degree v₀ + if L = 0 then 2 else 1) :
    ∀ x : V ⊕ Fin (L + c - 1), 2 ≤ (G.attachTadpole v₀ L c).degree x := by
  rintro (u | i)
  · by_cases hu : u = v₀
    · subst hu; rw [degree_attachTadpole_inl_self G u L c hc]; exact hv₀
    · rw [degree_attachTadpole_inl_ne G v₀ L c hu]; exact hOther u hu
  · rw [degree_attachTadpole_inr G v₀ L c hc i]; split_ifs <;> omega

end AttachTadpole

/-! ### 3. Tadpole Peeling on `chainGraph` -/

section ChainGraphPeeling

variable {B E : Type*}

/-- Removing a self-loop chain `e₀` (`src e₀ = b₀ = dst e₀`, length `len e₀ ≥ 3`) from a
`chainGraph` exhibits `chainGraph src dst len` as `attachTadpole` with bridge length `0` and cycle
length `len e₀` at `Sum.inl b₀`. -/
def chainGraphLoopIsoAttachTadpole [DecidableEq E] {src dst : E → B} {len : E → ℕ}
    (e₀ : E) (b₀ : B) (hs : src e₀ = b₀) (hd : dst e₀ = b₀) (hc : 3 ≤ len e₀) :
    chainGraph src dst len ≃g
      (chainGraph (fun e : {e : E // e ≠ e₀} ↦ src e.val)
                  (fun e : {e : E // e ≠ e₀} ↦ dst e.val)
                  (fun e : {e : E // e ≠ e₀} ↦ len e.val)).attachTadpole
        (Sum.inl b₀) 0 (len e₀) := by
  let toFun : (B ⊕ Σ e : E, Fin (len e - 1)) →
      ((B ⊕ Σ e : {e : E // e ≠ e₀}, Fin (len e.val - 1)) ⊕ Fin (0 + len e₀ - 1))
    | Sum.inl u => Sum.inl (Sum.inl u)
    | Sum.inr ⟨e, i⟩ =>
      if h : e = e₀ then Sum.inr ⟨i.val, by subst h; have := i.isLt; omega⟩
      else Sum.inl (Sum.inr ⟨⟨e, h⟩, i⟩)
  let invFun : ((B ⊕ Σ e : {e : E // e ≠ e₀}, Fin (len e.val - 1)) ⊕ Fin (0 + len e₀ - 1)) →
      (B ⊕ Σ e : E, Fin (len e - 1))
    | Sum.inl (Sum.inl u) => Sum.inl u
    | Sum.inl (Sum.inr ⟨e, i⟩) => Sum.inr ⟨e.val, i⟩
    | Sum.inr i => Sum.inr ⟨e₀, ⟨i.val, by have := i.isLt; omega⟩⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro (u | ⟨e, i⟩)
    · rfl
    · dsimp only [toFun]; by_cases h : e = e₀
      · subst h; simp [invFun]
      · simp [h, invFun]
  have hright : Function.RightInverse invFun toFun := by
    rintro ((u | ⟨⟨e, he⟩, i⟩) | i)
    · rfl
    · simp [invFun, toFun, he]
    · simp [invFun, toFun]
  have h_inl_inr : ∀ (u : B) (e : E) (i : Fin (len e - 1)),
      ((chainGraph (fun e : {e : E // e ≠ e₀} ↦ src e.val)
          (fun e : {e : E // e ≠ e₀} ↦ dst e.val)
          (fun e : {e : E // e ≠ e₀} ↦ len e.val)).attachTadpole
        (Sum.inl b₀) 0 (len e₀)).Adj (toFun (Sum.inl u)) (toFun (Sum.inr ⟨e, i⟩)) ↔
      (chainGraph src dst len).Adj (Sum.inl u) (Sum.inr ⟨e, i⟩) := by
    intro u e i; dsimp only [toFun]; by_cases h : e = e₀
    · subst h; simp only [↓reduceDIte, attachTadpole_adj_inl_inr, Sum.inl.injEq, true_and,
        chainGraph_adj_inl_inr, hs, hd]
      constructor
      · rintro ⟨rfl, h0 | h1⟩
        · exact Or.inl ⟨rfl, h0⟩
        · exact Or.inr ⟨rfl, h1⟩
      · rintro (⟨rfl, h0⟩ | ⟨rfl, h1⟩)
        · exact ⟨rfl, Or.inl h0⟩
        · exact ⟨rfl, Or.inr h1⟩
    · simp only [h, ↓reduceDIte, attachTadpole_adj_inl_inl, chainGraph_adj_inl_inr]
  refine { toEquiv := ⟨toFun, invFun, hleft, hright⟩, map_rel_iff' := ?_ }
  rintro (u | ⟨e₁, i₁⟩) (v | ⟨e₂, i₂⟩)
  · simp only [Equiv.coe_fn_mk, toFun, attachTadpole_adj_inl_inl, chainGraph_adj_inl_inl]
    refine and_congr_right fun _ ↦ ⟨fun ⟨⟨e, _⟩, hl, hs'⟩ ↦ ⟨e, hl, hs'⟩, ?_⟩
    rintro ⟨e, hl, hs'⟩; exact ⟨⟨e, fun heq ↦ by subst heq; omega⟩, hl, hs'⟩
  · exact h_inl_inr u e₂ i₂
  · rw [adj_comm, adj_comm (G := chainGraph src dst len)]; exact h_inl_inr v e₁ i₁
  · dsimp only [Equiv.coe_fn_mk, toFun]
    by_cases h1 : e₁ = e₀ <;> by_cases h2 : e₂ = e₀
    · subst h1; subst h2; simp
    · subst h1; simp [h2, Ne.symm h2]
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Removing a degree-`3` leaf-loop branch vertex `bL` (carrying self-loop `eLoop` of length
`c ≥ 3` and a single bridge chain `eBr` of length `L ≥ 1` from `b₀` to `bL`, with no other chain
incident to `bL`) exhibits `chainGraph src dst len` as `attachTadpole` with bridge length `L` and
cycle length `c` at `Sum.inl ⟨b₀, _⟩`. -/
def chainGraphLeafLoopIsoAttachTadpole [DecidableEq B] [DecidableEq E]
    {src dst : E → B} {len : E → ℕ}
    (b₀ bL : B) (hbne : b₀ ≠ bL) (eBr eLoop : E) (hene : eBr ≠ eLoop)
    (hsBr : src eBr = b₀) (hdBr : dst eBr = bL) (hL : 1 ≤ len eBr)
    (hsLoop : src eLoop = bL) (hdLoop : dst eLoop = bL) (hc : 3 ≤ len eLoop)
    (hother : ∀ e : E, e ≠ eBr → e ≠ eLoop → src e ≠ bL ∧ dst e ≠ bL) :
    chainGraph src dst len ≃g
      (chainGraph (B := {b : B // b ≠ bL}) (E := {e : E // e ≠ eBr ∧ e ≠ eLoop})
        (fun e ↦ ⟨src e.val, (hother e.val e.property.1 e.property.2).1⟩)
        (fun e ↦ ⟨dst e.val, (hother e.val e.property.1 e.property.2).2⟩)
        (fun e ↦ len e.val)).attachTadpole (Sum.inl ⟨b₀, hbne⟩) (len eBr) (len eLoop) := by
  let B' := {b : B // b ≠ bL}
  let E' := {e : E // e ≠ eBr ∧ e ≠ eLoop}
  let L := len eBr; let c := len eLoop
  let toFun : (B ⊕ Σ e : E, Fin (len e - 1)) →
      ((B' ⊕ Σ e : E', Fin (len e.val - 1)) ⊕ Fin (L + c - 1))
    | Sum.inl u => if h : u = bL then Sum.inr ⟨L - 1, by omega⟩ else Sum.inl (Sum.inl ⟨u, h⟩)
    | Sum.inr ⟨e, i⟩ =>
      if h1 : e = eBr then Sum.inr ⟨i.val, by subst h1; have := i.isLt; omega⟩
      else if h2 : e = eLoop then Sum.inr ⟨L + i.val, by subst h2; have := i.isLt; omega⟩
      else Sum.inl (Sum.inr ⟨⟨e, h1, h2⟩, i⟩)
  let invFun : ((B' ⊕ Σ e : E', Fin (len e.val - 1)) ⊕ Fin (L + c - 1)) →
      (B ⊕ Σ e : E, Fin (len e - 1))
    | Sum.inl (Sum.inl u) => Sum.inl u.val
    | Sum.inl (Sum.inr ⟨e, i⟩) => Sum.inr ⟨e.val, i⟩
    | Sum.inr k =>
      if h1 : k.val < L - 1 then Sum.inr ⟨eBr, ⟨k.val, h1⟩⟩
      else if h2 : k.val = L - 1 then Sum.inl bL
      else Sum.inr ⟨eLoop, ⟨k.val - L, by have := k.isLt; omega⟩⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro (u | ⟨e, i⟩)
    · dsimp only [toFun]; by_cases h : u = bL
      · subst h; simp [invFun]
      · simp [h, invFun]
    · dsimp only [toFun]; by_cases h1 : e = eBr
      · subst h1; have hi : i.val < L - 1 := i.isLt; simp [invFun, hi]
      · by_cases h2 : e = eLoop
        · subst h2; simp only [h1, ↓reduceDIte, invFun]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
        · simp [h1, h2, invFun]
  have hright : Function.RightInverse invFun toFun := by
    rintro ((⟨u, hu⟩ | ⟨⟨e, he1, he2⟩, i⟩) | k)
    · simp [invFun, toFun, hu]
    · simp [invFun, toFun, he1, he2]
    · dsimp only [invFun]; by_cases h1 : k.val < L - 1
      · simp [h1, toFun]
      · by_cases h2 : k.val = L - 1
        · rw [dite_eq_right h1, dite_eq_left h2]; simp only [toFun, ↓reduceDIte]
          exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
        · simp only [h1, h2, ↓reduceDIte, toFun, hene.symm, Sum.inr.injEq, Fin.ext_iff]
          have := k.isLt; omega
  have hL0 : len eBr ≠ 0 := by omega
  let G' := (chainGraph (B := B') (E := E')
    (fun e ↦ ⟨src e.val, (hother e.val e.property.1 e.property.2).1⟩)
    (fun e ↦ ⟨dst e.val, (hother e.val e.property.1 e.property.2).2⟩)
        (fun e ↦ len e.val)).attachTadpole
    (Sum.inl ⟨b₀, hbne⟩) (len eBr) (len eLoop)
  have h_bL_ne : ∀ (v : B) (hv : v ≠ bL),
      G'.Adj (toFun (Sum.inl bL)) (toFun (Sum.inl v)) ↔
        (chainGraph src dst len).Adj (Sum.inl bL) (Sum.inl v) := by
    intro v hv; dsimp only [toFun, G']
    simp only [↓reduceDIte, hv, attachTadpole_adj_inr_inl, Sum.inl.injEq, chainGraph_adj_inl_inl]
    constructor
    · rintro ⟨hv0, hL1⟩; have hvb : v = b₀ := congrArg Subtype.val hv0; subst hvb
      have hlen1 : len eBr = 1 := by
        rcases hL1 with h1 | ⟨h0, _⟩
        · dsimp only [L] at h1; omega
        · exact absurd h0 hL0
      exact ⟨Ne.symm hv, eBr, hlen1, by rw [hsBr, hdBr, Sym2.eq_swap]⟩
    · rintro ⟨_, e, hl1, hsym⟩; by_cases he : e = eBr
      · subst he; rw [hsBr, hdBr, Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hbne
        · exact ⟨Subtype.ext h1.symm, Or.inl (by dsimp only [L]; omega)⟩
      · by_cases he2 : e = eLoop
        · subst he2; omega
        · obtain ⟨hs', hd'⟩ := hother e he he2; rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 hs'
          · exact absurd h2 hd'
  have h_inl_inr : ∀ (u : B) (e : E) (i : Fin (len e - 1)),
      G'.Adj (toFun (Sum.inl u)) (toFun (Sum.inr ⟨e, i⟩)) ↔
        (chainGraph src dst len).Adj (Sum.inl u) (Sum.inr ⟨e, i⟩) := by
    intro u e i; dsimp only [toFun, G']; have hi := i.isLt
    by_cases hu : u = bL <;> by_cases h1 : e = eBr
    · subst hu; subst h1; simp only [↓reduceDIte, attachTadpole_adj_inr_inr,
        chainGraph_adj_inl_inr, hsBr, hdBr, hbne.symm, false_and, false_or, true_and]
      dsimp only [L, c]; omega
    · subst hu; by_cases h2 : e = eLoop
      · subst h2; simp only [↓reduceDIte, h1, attachTadpole_adj_inr_inr, chainGraph_adj_inl_inr,
          hsLoop, hdLoop, true_and]; dsimp only [L, c]; omega
      · simp only [↓reduceDIte, h1, h2, attachTadpole_adj_inr_inl, reduceCtorEq, false_and,
          chainGraph_adj_inl_inr]
        obtain ⟨hs', hd'⟩ := hother e h1 h2; simp [Ne.symm hs', Ne.symm hd']
    · subst h1; simp only [↓reduceDIte, attachTadpole_adj_inl_inr, Sum.inl.injEq,
        chainGraph_adj_inl_inr, hsBr, hdBr, hu, false_and, or_false]
      constructor
      · rintro ⟨hu0, h0 | ⟨h0', _⟩⟩
        · exact ⟨congrArg Subtype.val hu0, h0⟩
        · exact absurd h0' hL0
      · rintro ⟨rfl, h0⟩; exact ⟨rfl, Or.inl h0⟩
    · by_cases h2 : e = eLoop
      · subst h2; simp only [h1, ↓reduceDIte, attachTadpole_adj_inl_inr, Sum.inl.injEq,
          chainGraph_adj_inl_inr, hsLoop, hdLoop, hu, false_and, or_self, iff_false]
        rintro ⟨_, h0 | ⟨h0', _⟩⟩
        · dsimp only [L] at h0; omega
        · exact absurd h0' hL0
      · simp only [hu, h1, h2, ↓reduceDIte, attachTadpole_adj_inl_inl, chainGraph_adj_inl_inr]
        exact or_congr (and_congr_left fun _ ↦ Subtype.ext_iff)
          (and_congr_left fun _ ↦ Subtype.ext_iff)
  refine { toEquiv := ⟨toFun, invFun, hleft, hright⟩, map_rel_iff' := ?_ }
  rintro (u | ⟨e₁, i₁⟩) (v | ⟨e₂, i₂⟩)
  · by_cases hu : u = bL <;> by_cases hv : v = bL
    · subst hu; subst hv; simp [toFun]
    · subst hu; exact h_bL_ne v hv
    · subst hv; rw [adj_comm, adj_comm (G := chainGraph src dst len)]; exact h_bL_ne u hu
    · simp only [Equiv.coe_fn_mk, toFun, hu, hv, ↓reduceDIte, attachTadpole_adj_inl_inl,
        chainGraph_adj_inl_inl, ne_eq, Subtype.mk.injEq]
      refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨e, hl1, hsym⟩; refine ⟨e.val, hl1, ?_⟩; rw [Sym2.eq_iff] at hsym ⊢
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · rintro ⟨e, hl1, hsym⟩
        have he1 : e ≠ eBr := fun heq ↦ by
          subst heq; rw [hsBr, hdBr, Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hv h2.symm
          · exact hu h2.symm
        have he2 : e ≠ eLoop := fun heq ↦ by subst heq; omega
        refine ⟨⟨e, he1, he2⟩, hl1, ?_⟩; rw [Sym2.eq_iff] at hsym ⊢
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  · exact h_inl_inr u e₂ i₂
  · rw [adj_comm, adj_comm (G := chainGraph src dst len)]; exact h_inl_inr v e₁ i₁
  · dsimp only [Equiv.coe_fn_mk, toFun]
    by_cases h1a : e₁ = eBr <;> by_cases h2a : e₂ = eBr
    · subst h1a; subst h2a; have := i₁.isLt; have := i₂.isLt; simp only [↓reduceDIte,
        attachTadpole_adj_inr_inr, chainGraph_adj_inr_inr, true_and]; omega
    · subst h1a; by_cases h2b : e₂ = eLoop
      · subst h2b; have := i₁.isLt; have := i₂.isLt; simp only [↓reduceDIte, h2a,
          attachTadpole_adj_inr_inr, chainGraph_adj_inr_inr, hene, false_and, iff_false]
        dsimp only [L, c]; omega
      · simp [h2a, h2b, Ne.symm h2a]
    · subst h2a; by_cases h1b : e₁ = eLoop
      · subst h1b; have := i₁.isLt; have := i₂.isLt; simp only [↓reduceDIte, h1a,
          attachTadpole_adj_inr_inr, chainGraph_adj_inr_inr, false_and, iff_false]
        dsimp only [L, c]; omega
      · simp [h1a, h1b]
    · by_cases h1b : e₁ = eLoop <;> by_cases h2b : e₂ = eLoop
      · subst h1b; subst h2b; have := i₁.isLt; have := i₂.isLt; simp only [h1a, ↓reduceDIte,
          attachTadpole_adj_inr_inr, chainGraph_adj_inr_inr, true_and]; dsimp only [L, c]; omega
      · subst h1b; simp [h1a, h2a, h2b, Ne.symm h2b]
      · subst h2b; simp [h1a, h2a, h1b]
      · simp [h1a, h2a, h1b, h2b]

end ChainGraphPeeling

/-! ### 4. The Eight Canonical Tricyclic Base Families (`tricyclicBase1` .. `tricyclicBase8`) -/

section TricyclicBaseDefs

variable {V W : Type*}

/-- Canonical tricyclic base graph of type `T₁`: three cycles of lengths `c₁, c₂, c₃ ≥ 3`
attached at a single root vertex via bridges of lengths `n - 1, m - 1, k - 1` (`n, m, k ≥ 1`). -/
abbrev tricyclicBase1 (c₁ c₂ c₃ n m k : ℕ) :=
  ((((⊥ : SimpleGraph Unit).attachTadpole () (n - 1) c₁).attachTadpole
    (Sum.inl ()) (m - 1) c₂).attachTadpole (Sum.inl (Sum.inl ())) (k - 1) c₃)

/-- Canonical tricyclic base graph of type `T₂`: a subdivided digon on `Fin 2` with chain lengths
`n - 1, m - 1` and tadpoles `(k - 1, c₁)` at `0` and `(l - 1, c₂)` at `1`. -/
abbrev tricyclicBase2 (c₁ c₂ k l n m : ℕ) :=
  ((chainGraph (B := Fin 2) (E := Fin 2) (fun _ ↦ 0) (fun _ ↦ 1) ![n - 1, m - 1]).attachTadpole
    (Sum.inl 0) (k - 1) c₁).attachTadpole (Sum.inl (Sum.inl 1)) (l - 1) c₂

/-- Canonical tricyclic base graph of type `T₃`: a theta graph on `Fin 2` with chain lengths
`n - 1, m - 1, k - 1` and a tadpole `(l - 1, c)` attached at `1`. -/
abbrev tricyclicBase3 (c l n m k : ℕ) :=
  (chainGraph (B := Fin 2) (E := Fin 3) (fun _ ↦ 0) (fun _ ↦ 1)
    ![n - 1, m - 1, k - 1]).attachTadpole (Sum.inl 1) (l - 1) c

/-- Canonical tricyclic base graph of type `T₄`: a subdivided multigraph on `Fin 3` with two chains
`0—1` (`n - 1, m - 1`), `0—2` (`p - 1`), `1—2` (`q - 1`), and tadpole `(k - 1, c)` at `2`. -/
abbrev tricyclicBase4 (c k p q n m : ℕ) :=
  (chainGraph (B := Fin 3) (E := Fin 4) ![0, 0, 0, 1] ![1, 1, 2, 2]
    ![n - 1, m - 1, p - 1, q - 1]).attachTadpole (Sum.inl 2) (k - 1) c

/-- Canonical tricyclic base graph of type `T₅`: a subdivided multigraph on `Fin 3` with chain
`0—1` (`n - 1`), two chains `0—2` (`m - 1, p - 1`), and two chains `1—2` (`k - 1, q - 1`). -/
abbrev tricyclicBase5 (n m p k q : ℕ) :=
  chainGraph (B := Fin 3) (E := Fin 5) ![0, 0, 0, 1, 1] ![1, 2, 2, 2, 2]
    ![n - 1, m - 1, p - 1, k - 1, q - 1]

/-- Canonical tricyclic base graph of type `T₆`: a four-chain multigraph between `0` and `1` of
lengths `n - 1, m - 1, p - 1, k - 1`. -/
abbrev tricyclicBase6 (n m p k : ℕ) :=
  chainGraph (B := Fin 2) (E := Fin 4) (fun _ ↦ 0) (fun _ ↦ 1) ![n - 1, m - 1, p - 1, k - 1]

/-- Canonical tricyclic base graph of type `T₇`: a subdivided multigraph on `Fin 4` with two chains
`0—1` (`n - 1, k - 1`), two chains `2—3` (`m - 1, l - 1`), `0—2` (`p - 1`), and `1—3` (`q - 1`). -/
abbrev tricyclicBase7 (n k m l p q : ℕ) :=
  chainGraph (B := Fin 4) (E := Fin 6) ![0, 0, 2, 2, 0, 1] ![1, 1, 3, 3, 2, 3]
    ![n - 1, k - 1, m - 1, l - 1, p - 1, q - 1]

/-- Canonical tricyclic base graph of type `T₈`: a subdivided `K₄` on `Fin 4` with six chains
`0—1` (`n - 1`), `0—2` (`m - 1`), `0—3` (`k - 1`), `3—2` (`l - 1`), `3—1` (`p - 1`), and `1—2`
(`q - 1`). -/
abbrev tricyclicBase8 (n m k l p q : ℕ) :=
  chainGraph (B := Fin 4) (E := Fin 6) ![0, 0, 0, 3, 3, 1] ![1, 2, 3, 2, 1, 2]
    ![n - 1, m - 1, k - 1, l - 1, p - 1, q - 1]

/-- Membership predicate for tricyclic base family `\mathcal{T}_1`. -/
def IsTricyclicBase1 (H : SimpleGraph V) : Prop :=
  ∃ c₁ c₂ c₃ n m k : ℕ, 3 ≤ c₁ ∧ 3 ≤ c₂ ∧ 3 ≤ c₃ ∧ 1 ≤ n ∧ 1 ≤ m ∧ 1 ≤ k ∧
    Nonempty (H ≃g tricyclicBase1 c₁ c₂ c₃ n m k)

/-- Membership predicate for tricyclic base family `\mathcal{T}_2`. -/
def IsTricyclicBase2 (H : SimpleGraph V) : Prop :=
  ∃ c₁ c₂ k l n m : ℕ, 3 ≤ c₁ ∧ 3 ≤ c₂ ∧ 1 ≤ k ∧ 1 ≤ l ∧ 2 ≤ m ∧ m ≤ n ∧ 3 ≤ n ∧
    Nonempty (H ≃g tricyclicBase2 c₁ c₂ k l n m)

/-- Membership predicate for tricyclic base family `\mathcal{T}_3`. -/
def IsTricyclicBase3 (H : SimpleGraph V) : Prop :=
  ∃ c l n m k : ℕ, 3 ≤ c ∧ 1 ≤ l ∧ 2 ≤ k ∧ k ≤ m ∧ m ≤ n ∧ 3 ≤ m ∧
    Nonempty (H ≃g tricyclicBase3 c l n m k)

/-- Membership predicate for tricyclic base family `\mathcal{T}_4`. -/
def IsTricyclicBase4 (H : SimpleGraph V) : Prop :=
  ∃ c k p q n m : ℕ, 3 ≤ c ∧ 1 ≤ k ∧ 2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ m ∧ m ≤ n ∧ 3 ≤ n ∧
    Nonempty (H ≃g tricyclicBase4 c k p q n m)

/-- Membership predicate for tricyclic base family `\mathcal{T}_5`. -/
def IsTricyclicBase5 (H : SimpleGraph V) : Prop :=
  ∃ n m p k q : ℕ, 2 ≤ n ∧ 2 ≤ p ∧ p ≤ m ∧ 3 ≤ m ∧ 2 ≤ q ∧ q ≤ k ∧ 3 ≤ k ∧
    Nonempty (H ≃g tricyclicBase5 n m p k q)

/-- Membership predicate for tricyclic base family `\mathcal{T}_6`. -/
def IsTricyclicBase6 (H : SimpleGraph V) : Prop :=
  ∃ n m p k : ℕ, 2 ≤ k ∧ k ≤ p ∧ p ≤ m ∧ m ≤ n ∧ 3 ≤ p ∧
    Nonempty (H ≃g tricyclicBase6 n m p k)

/-- Membership predicate for tricyclic base family `\mathcal{T}_7`. -/
def IsTricyclicBase7 (H : SimpleGraph V) : Prop :=
  ∃ n k m l p q : ℕ, 2 ≤ k ∧ k ≤ n ∧ 3 ≤ n ∧ 2 ≤ l ∧ l ≤ m ∧ 3 ≤ m ∧ 2 ≤ p ∧ 2 ≤ q ∧
    Nonempty (H ≃g tricyclicBase7 n k m l p q)

/-- Membership predicate for tricyclic base family `\mathcal{T}_8`. -/
def IsTricyclicBase8 (H : SimpleGraph V) : Prop :=
  ∃ n m k l p q : ℕ, 2 ≤ n ∧ 2 ≤ m ∧ 2 ≤ k ∧ 2 ≤ l ∧ 2 ≤ p ∧ 2 ≤ q ∧
    Nonempty (H ≃g tricyclicBase8 n m k l p q)

@[simp, grind =] theorem isTricyclicBase1_iff {H : SimpleGraph V} :
    H.IsTricyclicBase1 ↔ ∃ c₁ c₂ c₃ n m k : ℕ, 3 ≤ c₁ ∧ 3 ≤ c₂ ∧ 3 ≤ c₃ ∧ 1 ≤ n ∧ 1 ≤ m ∧ 1 ≤ k ∧
      Nonempty (H ≃g tricyclicBase1 c₁ c₂ c₃ n m k) := Iff.rfl

@[simp, grind =] theorem isTricyclicBase2_iff {H : SimpleGraph V} :
    H.IsTricyclicBase2 ↔ ∃ c₁ c₂ k l n m : ℕ, 3 ≤ c₁ ∧ 3 ≤ c₂ ∧ 1 ≤ k ∧ 1 ≤ l ∧ 2 ≤ m ∧ m ≤ n ∧
      3 ≤ n ∧ Nonempty (H ≃g tricyclicBase2 c₁ c₂ k l n m) := Iff.rfl

@[simp, grind =] theorem isTricyclicBase3_iff {H : SimpleGraph V} :
    H.IsTricyclicBase3 ↔ ∃ c l n m k : ℕ, 3 ≤ c ∧ 1 ≤ l ∧ 2 ≤ k ∧ k ≤ m ∧ m ≤ n ∧ 3 ≤ m ∧
      Nonempty (H ≃g tricyclicBase3 c l n m k) := Iff.rfl

@[simp, grind =] theorem isTricyclicBase4_iff {H : SimpleGraph V} :
    H.IsTricyclicBase4 ↔ ∃ c k p q n m : ℕ, 3 ≤ c ∧ 1 ≤ k ∧ 2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ m ∧ m ≤ n ∧
      3 ≤ n ∧ Nonempty (H ≃g tricyclicBase4 c k p q n m) := Iff.rfl

@[simp, grind =] theorem isTricyclicBase5_iff {H : SimpleGraph V} :
    H.IsTricyclicBase5 ↔ ∃ n m p k q : ℕ, 2 ≤ n ∧ 2 ≤ p ∧ p ≤ m ∧ 3 ≤ m ∧ 2 ≤ q ∧ q ≤ k ∧
      3 ≤ k ∧ Nonempty (H ≃g tricyclicBase5 n m p k q) := Iff.rfl

@[simp, grind =] theorem isTricyclicBase6_iff {H : SimpleGraph V} :
    H.IsTricyclicBase6 ↔ ∃ n m p k : ℕ, 2 ≤ k ∧ k ≤ p ∧ p ≤ m ∧ m ≤ n ∧ 3 ≤ p ∧
      Nonempty (H ≃g tricyclicBase6 n m p k) := Iff.rfl

@[simp, grind =] theorem isTricyclicBase7_iff {H : SimpleGraph V} :
    H.IsTricyclicBase7 ↔ ∃ n k m l p q : ℕ, 2 ≤ k ∧ k ≤ n ∧ 3 ≤ n ∧ 2 ≤ l ∧ l ≤ m ∧ 3 ≤ m ∧
      2 ≤ p ∧ 2 ≤ q ∧ Nonempty (H ≃g tricyclicBase7 n k m l p q) := Iff.rfl

@[simp, grind =] theorem isTricyclicBase8_iff {H : SimpleGraph V} :
    H.IsTricyclicBase8 ↔ ∃ n m k l p q : ℕ, 2 ≤ n ∧ 2 ≤ m ∧ 2 ≤ k ∧ 2 ≤ l ∧ 2 ≤ p ∧ 2 ≤ q ∧
      Nonempty (H ≃g tricyclicBase8 n m k l p q) := Iff.rfl

/-- Graph isomorphisms preserve `IsTricyclicBase1`. -/
theorem Iso.isTricyclicBase1_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsTricyclicBase1 ↔ H.IsTricyclicBase1 :=
  ⟨fun ⟨c₁, c₂, c₃, n, m, k, h1, h2, h3, h4, h5, h6, ⟨φ⟩⟩ ↦
      ⟨c₁, c₂, c₃, n, m, k, h1, h2, h3, h4, h5, h6, ⟨e.symm.trans φ⟩⟩,
   fun ⟨c₁, c₂, c₃, n, m, k, h1, h2, h3, h4, h5, h6, ⟨φ⟩⟩ ↦
      ⟨c₁, c₂, c₃, n, m, k, h1, h2, h3, h4, h5, h6, ⟨e.trans φ⟩⟩⟩

/-- Graph isomorphisms preserve `IsTricyclicBase2`. -/
theorem Iso.isTricyclicBase2_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsTricyclicBase2 ↔ H.IsTricyclicBase2 :=
  ⟨fun ⟨c₁, c₂, k, l, n, m, h1, h2, h3, h4, h5, h6, h7, ⟨φ⟩⟩ ↦
      ⟨c₁, c₂, k, l, n, m, h1, h2, h3, h4, h5, h6, h7, ⟨e.symm.trans φ⟩⟩,
   fun ⟨c₁, c₂, k, l, n, m, h1, h2, h3, h4, h5, h6, h7, ⟨φ⟩⟩ ↦
      ⟨c₁, c₂, k, l, n, m, h1, h2, h3, h4, h5, h6, h7, ⟨e.trans φ⟩⟩⟩

/-- Graph isomorphisms preserve `IsTricyclicBase3`. -/
theorem Iso.isTricyclicBase3_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsTricyclicBase3 ↔ H.IsTricyclicBase3 :=
  ⟨fun ⟨c, l, n, m, k, h1, h2, h3, h4, h5, h6, ⟨φ⟩⟩ ↦
      ⟨c, l, n, m, k, h1, h2, h3, h4, h5, h6, ⟨e.symm.trans φ⟩⟩,
   fun ⟨c, l, n, m, k, h1, h2, h3, h4, h5, h6, ⟨φ⟩⟩ ↦
      ⟨c, l, n, m, k, h1, h2, h3, h4, h5, h6, ⟨e.trans φ⟩⟩⟩

/-- Graph isomorphisms preserve `IsTricyclicBase4`. -/
theorem Iso.isTricyclicBase4_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsTricyclicBase4 ↔ H.IsTricyclicBase4 :=
  ⟨fun ⟨c, k, p, q, n, m, h1, h2, h3, h4, h5, h6, h7, ⟨φ⟩⟩ ↦
      ⟨c, k, p, q, n, m, h1, h2, h3, h4, h5, h6, h7, ⟨e.symm.trans φ⟩⟩,
   fun ⟨c, k, p, q, n, m, h1, h2, h3, h4, h5, h6, h7, ⟨φ⟩⟩ ↦
      ⟨c, k, p, q, n, m, h1, h2, h3, h4, h5, h6, h7, ⟨e.trans φ⟩⟩⟩

/-- Graph isomorphisms preserve `IsTricyclicBase5`. -/
theorem Iso.isTricyclicBase5_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsTricyclicBase5 ↔ H.IsTricyclicBase5 :=
  ⟨fun ⟨n, m, p, k, q, h1, h2, h3, h4, h5, h6, h7, ⟨φ⟩⟩ ↦
      ⟨n, m, p, k, q, h1, h2, h3, h4, h5, h6, h7, ⟨e.symm.trans φ⟩⟩,
   fun ⟨n, m, p, k, q, h1, h2, h3, h4, h5, h6, h7, ⟨φ⟩⟩ ↦
      ⟨n, m, p, k, q, h1, h2, h3, h4, h5, h6, h7, ⟨e.trans φ⟩⟩⟩

/-- Graph isomorphisms preserve `IsTricyclicBase6`. -/
theorem Iso.isTricyclicBase6_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsTricyclicBase6 ↔ H.IsTricyclicBase6 :=
  ⟨fun ⟨n, m, p, k, h1, h2, h3, h4, h5, ⟨φ⟩⟩ ↦
      ⟨n, m, p, k, h1, h2, h3, h4, h5, ⟨e.symm.trans φ⟩⟩,
   fun ⟨n, m, p, k, h1, h2, h3, h4, h5, ⟨φ⟩⟩ ↦
      ⟨n, m, p, k, h1, h2, h3, h4, h5, ⟨e.trans φ⟩⟩⟩

/-- Graph isomorphisms preserve `IsTricyclicBase7`. -/
theorem Iso.isTricyclicBase7_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsTricyclicBase7 ↔ H.IsTricyclicBase7 :=
  ⟨fun ⟨n, k, m, l, p, q, h1, h2, h3, h4, h5, h6, h7, h8, ⟨φ⟩⟩ ↦
      ⟨n, k, m, l, p, q, h1, h2, h3, h4, h5, h6, h7, h8, ⟨e.symm.trans φ⟩⟩,
   fun ⟨n, k, m, l, p, q, h1, h2, h3, h4, h5, h6, h7, h8, ⟨φ⟩⟩ ↦
      ⟨n, k, m, l, p, q, h1, h2, h3, h4, h5, h6, h7, h8, ⟨e.trans φ⟩⟩⟩

/-- Graph isomorphisms preserve `IsTricyclicBase8`. -/
theorem Iso.isTricyclicBase8_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsTricyclicBase8 ↔ H.IsTricyclicBase8 :=
  ⟨fun ⟨n, m, k, l, p, q, h1, h2, h3, h4, h5, h6, ⟨φ⟩⟩ ↦
      ⟨n, m, k, l, p, q, h1, h2, h3, h4, h5, h6, ⟨e.symm.trans φ⟩⟩,
   fun ⟨n, m, k, l, p, q, h1, h2, h3, h4, h5, h6, ⟨φ⟩⟩ ↦
      ⟨n, m, k, l, p, q, h1, h2, h3, h4, h5, h6, ⟨e.trans φ⟩⟩⟩

end TricyclicBaseDefs

end SimpleGraph
