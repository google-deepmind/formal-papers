module

public import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation

/-!
# Subdivided Multigraphs and Homeomorphic Chain Decomposition

This module develops the subdivided-multigraph carrier `SimpleGraph.chainGraph` on branch vertices
`B` and chains `E` with endpoint maps `src dst : E → B` and subdivision lengths `len : E → ℕ`,
together with the Homeomorphic Chain Decomposition Theorem: every finite connected simple graph of
minimum degree at least `2` with at least one branch vertex of degree at least `3` is isomorphic to
a subdivided multigraph whose branch vertices are precisely its vertices of degree at least `3`.

## Main declarations

* `SimpleGraph.IsSimpleSubdivision`: the exact simple-graph subdivision predicate on
  `(src, dst, len)` ensuring positive lengths, loop length at least `3`, and no parallel length-`1`
  chains.
* `SimpleGraph.chainGraph`, `SimpleGraph.chainGraph_def`,
  `SimpleGraph.chainGraph_adj_inl_inl`, `SimpleGraph.chainGraph_adj_inl_inr`,
  `SimpleGraph.chainGraph_adj_inr_inl`, `SimpleGraph.chainGraph_adj_inr_inr`,
  `SimpleGraph.instDecidableRelChainGraph`
* `SimpleGraph.degree_chainGraph_inr`, `SimpleGraph.degree_chainGraph_inl`,
  `SimpleGraph.card_edgeFinset_chainGraph`, `SimpleGraph.card_edgeFinset_chainGraph_add_card_branch`
* `SimpleGraph.chainWalk`, `SimpleGraph.chainWalk_length`,
  `SimpleGraph.chainWalk_isPath`, `SimpleGraph.chainWalk_isInternalPath`,
  `SimpleGraph.chainWalk_isCycle`
* `SimpleGraph.connected_chainGraph_iff`
* `SimpleGraph.exists_iso_chainGraph`
* `SimpleGraph.thetaChainGraph_witness`, `SimpleGraph.not_isSimpleSubdivision_loop_len_two`

## References

* Xiaoxia Fan, Yanfeng Luo, *Tricyclic graphs with exactly two main eigenvalues*,
  arXiv:1012.0963 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Subdivided Multigraphs (`chainGraph`) and Internal Paths -/

section ChainGraph

variable {B E : Type*}

/-- Predicate certifying that `(src, dst, len)` defines a valid simple subdivided multigraph:
every chain has length at least `1`, every loop chain has length at least `3`, and distinct
length-`1` chains connect distinct unordered endpoint pairs. -/
def IsSimpleSubdivision (src dst : E → B) (len : E → ℕ) : Prop :=
  (∀ e : E, 1 ≤ len e) ∧
  (∀ e : E, src e = dst e → 3 ≤ len e) ∧
  (∀ e₁ e₂ : E, e₁ ≠ e₂ → len e₁ = 1 → len e₂ = 1 → s(src e₁, dst e₁) ≠ s(src e₂, dst e₂))

theorem isSimpleSubdivision_def (src dst : E → B) (len : E → ℕ) :
    IsSimpleSubdivision src dst len ↔
      (∀ e : E, 1 ≤ len e) ∧
      (∀ e : E, src e = dst e → 3 ≤ len e) ∧
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → len e₁ = 1 → len e₂ = 1 →
        s(src e₁, dst e₁) ≠ s(src e₂, dst e₂)) := Iff.rfl

@[simp, grind =]
theorem isSimpleSubdivision_iff {src dst : E → B} {len : E → ℕ} :
    IsSimpleSubdivision src dst len ↔
      (∀ e : E, 1 ≤ len e) ∧
      (∀ e : E, src e = dst e → 3 ≤ len e) ∧
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → len e₁ = 1 → len e₂ = 1 →
        s(src e₁, dst e₁) ≠ s(src e₂, dst e₂)) := Iff.rfl

/-- The subdivided multigraph on branch vertices `B` and chain indices `E` with endpoints
`src e, dst e : B` and subdivision length `len e`: each chain `e` is realized as a path of length
`len e` with `len e - 1` internal vertices `Fin (len e - 1)`. -/
def chainGraph (src dst : E → B) (len : E → ℕ) :
    SimpleGraph (B ⊕ Σ e : E, Fin (len e - 1)) where
  Adj
    | Sum.inl u, Sum.inl v => u ≠ v ∧ ∃ e : E, len e = 1 ∧ s(src e, dst e) = s(u, v)
    | Sum.inl u, Sum.inr ⟨e, i⟩ => (u = src e ∧ i.val = 0) ∨ (u = dst e ∧ i.val + 1 = len e - 1)
    | Sum.inr ⟨e, i⟩, Sum.inl u => (u = src e ∧ i.val = 0) ∨ (u = dst e ∧ i.val + 1 = len e - 1)
    | Sum.inr ⟨e₁, i⟩, Sum.inr ⟨e₂, j⟩ => e₁ = e₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  symm := ⟨by
    rintro (u | ⟨e₁, i₁⟩) (v | ⟨e₂, i₂⟩) h
    · exact ⟨h.1.symm, h.2.imp fun e he ↦ ⟨he.1, he.2.trans Sym2.eq_swap⟩⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (u | ⟨e, i⟩) h
    · exact h.1 rfl
    · omega⟩

theorem chainGraph_def (src dst : E → B) (len : E → ℕ) :
    (chainGraph src dst len).Adj = fun x y ↦ match x, y with
      | Sum.inl u, Sum.inl v => u ≠ v ∧ ∃ e : E, len e = 1 ∧ s(src e, dst e) = s(u, v)
      | Sum.inl u, Sum.inr ⟨e, i⟩ => (u = src e ∧ i.val = 0) ∨ (u = dst e ∧ i.val + 1 = len e - 1)
      | Sum.inr ⟨e, i⟩, Sum.inl u => (u = src e ∧ i.val = 0) ∨ (u = dst e ∧ i.val + 1 = len e - 1)
      | Sum.inr ⟨e₁, i⟩, Sum.inr ⟨e₂, j⟩ => e₁ = e₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := rfl

@[simp, grind =]
theorem chainGraph_adj_inl_inl (src dst : E → B) (len : E → ℕ) (u v : B) :
    (chainGraph src dst len).Adj (Sum.inl u) (Sum.inl v) ↔
      u ≠ v ∧ ∃ e : E, len e = 1 ∧ s(src e, dst e) = s(u, v) := Iff.rfl

@[simp, grind =]
theorem chainGraph_adj_inl_inr (src dst : E → B) (len : E → ℕ)
    (u : B) (p : Σ e : E, Fin (len e - 1)) :
    (chainGraph src dst len).Adj (Sum.inl u) (Sum.inr p) ↔
      (u = src p.1 ∧ p.2.val = 0) ∨ (u = dst p.1 ∧ p.2.val + 1 = len p.1 - 1) := Iff.rfl

@[simp, grind =]
theorem chainGraph_adj_inr_inl (src dst : E → B) (len : E → ℕ)
    (p : Σ e : E, Fin (len e - 1)) (u : B) :
    (chainGraph src dst len).Adj (Sum.inr p) (Sum.inl u) ↔
      (u = src p.1 ∧ p.2.val = 0) ∨ (u = dst p.1 ∧ p.2.val + 1 = len p.1 - 1) := Iff.rfl

@[simp, grind =]
theorem chainGraph_adj_inr_inr (src dst : E → B) (len : E → ℕ)
    (p q : Σ e : E, Fin (len e - 1)) :
    (chainGraph src dst len).Adj (Sum.inr p) (Sum.inr q) ↔
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := Iff.rfl

/-- Decidable adjacency on `chainGraph src dst len` for finite `E` and decidable equality on `B`
and `E`. -/
instance instDecidableRelChainGraph [DecidableEq B] [DecidableEq E] [Fintype E]
    (src dst : E → B) (len : E → ℕ) :
    DecidableRel (chainGraph src dst len).Adj
  | Sum.inl u, Sum.inl v =>
      inferInstanceAs (Decidable (u ≠ v ∧ ∃ e : E, len e = 1 ∧ s(src e, dst e) = s(u, v)))
  | Sum.inl u, Sum.inr ⟨e, i⟩ =>
      inferInstanceAs (Decidable ((u = src e ∧ i.val = 0) ∨ (u = dst e ∧ i.val + 1 = len e - 1)))
  | Sum.inr ⟨e, i⟩, Sum.inl u =>
      inferInstanceAs (Decidable ((u = src e ∧ i.val = 0) ∨ (u = dst e ∧ i.val + 1 = len e - 1)))
  | Sum.inr ⟨e₁, i⟩, Sum.inr ⟨e₂, j⟩ =>
      inferInstanceAs (Decidable (e₁ = e₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)))

/-- Every internal vertex of `chainGraph src dst len` has degree `2` under
`IsSimpleSubdivision src dst len`. -/
theorem degree_chainGraph_inr [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len)
    (e : E) (i : Fin (len e - 1)) :
    (chainGraph src dst len).degree (Sum.inr ⟨e, i⟩) = 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let leftV : B ⊕ Σ e' : E, Fin (len e' - 1) :=
    if h0 : i.val = 0 then Sum.inl (src e) else Sum.inr ⟨e, ⟨i.val - 1, by omega⟩⟩
  let rightV : B ⊕ Σ e' : E, Fin (len e' - 1) :=
    if h1 : i.val + 1 = len e - 1 then Sum.inl (dst e) else Sum.inr ⟨e, ⟨i.val + 1, by omega⟩⟩
  have hne : leftV ≠ rightV := by
    dsimp only [leftV, rightV]
    by_cases h0 : i.val = 0 <;> by_cases h1 : i.val + 1 = len e - 1
    · rw [dite_eq_left h0, dite_eq_left h1]
      intro heq; have h3 := hValid.2.1 e (Sum.inl.inj heq); omega
    · rw [dite_eq_left h0, dite_eq_right h1]; intro h; cases h
    · rw [dite_eq_right h0, dite_eq_left h1]; intro h; cases h
    · rw [dite_eq_right h0, dite_eq_right h1]
      intro h
      have hval := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
      dsimp only at hval; omega
  have hset : (chainGraph src dst len).neighborFinset (Sum.inr ⟨e, i⟩) = {leftV, rightV} := by
    ext x
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases x with u | ⟨e', j⟩
    · rw [chainGraph_adj_inr_inl]
      dsimp only [leftV, rightV]
      by_cases h0 : i.val = 0 <;> by_cases h1 : i.val + 1 = len e - 1
      · rw [dite_eq_left h0, dite_eq_left h1]
        have hlen1 : 0 + 1 = len e - 1 := by omega
        simp [h0, hlen1]
      · rw [dite_eq_left h0, dite_eq_right h1]
        have hlen1 : 0 + 1 ≠ len e - 1 := by omega
        simp [h0, hlen1]
      · rw [dite_eq_right h0, dite_eq_left h1]
        simp [h0, h1]
      · rw [dite_eq_right h0, dite_eq_right h1]
        simp [h0, h1]
    · rw [chainGraph_adj_inr_inr]
      dsimp only [leftV, rightV]
      by_cases h0 : i.val = 0 <;> by_cases h1 : i.val + 1 = len e - 1
      · rw [dite_eq_left h0, dite_eq_left h1]
        simp only [reduceCtorEq, or_self, iff_false, not_and]
        intro heq; subst heq; have := j.isLt; omega
      · rw [dite_eq_left h0, dite_eq_right h1]
        simp only [reduceCtorEq, false_or, Sum.inr.injEq]
        constructor
        · rintro ⟨rfl, h | h⟩
          · exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
          · omega
        · intro heq
          obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp heq
          have hval : j.val = i.val + 1 := congrArg Fin.val (eq_of_heq h2)
          exact ⟨rfl, Or.inl hval.symm⟩
      · rw [dite_eq_right h0, dite_eq_left h1]
        simp only [Sum.inr.injEq, reduceCtorEq, or_false]
        constructor
        · rintro ⟨rfl, h | h⟩
          · have := j.isLt; omega
          · exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
        · intro heq
          obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp heq
          have hval : j.val = i.val - 1 := congrArg Fin.val (eq_of_heq h2)
          exact ⟨rfl, Or.inr (by omega)⟩
      · rw [dite_eq_right h0, dite_eq_right h1]
        simp only [Sum.inr.injEq]
        constructor
        · rintro ⟨rfl, h | h⟩
          · right; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
          · left; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
        · rintro (heq | heq)
          · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp heq
            have hval : j.val = i.val - 1 := congrArg Fin.val (eq_of_heq h2)
            exact ⟨rfl, Or.inr (by omega)⟩
          · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp heq
            have hval : j.val = i.val + 1 := congrArg Fin.val (eq_of_heq h2)
            exact ⟨rfl, Or.inl hval.symm⟩
  rw [hset, Finset.card_pair hne]

/-- The degree of a branch vertex `Sum.inl b` in `chainGraph src dst len` equals the total
incidence count `#{e : E | src e = b} + #{e : E | dst e = b}` under `IsSimpleSubdivision`. -/
theorem degree_chainGraph_inl [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len) (b : B) :
    (chainGraph src dst len).degree (Sum.inl b) =
      (Finset.univ.filter fun e : E ↦ src e = b).card +
        (Finset.univ.filter fun e : E ↦ dst e = b).card := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let incFin : Finset (E × Bool) :=
    Finset.univ.filter fun p : E × Bool ↦ if p.2 then dst p.1 = b else src p.1 = b
  have hcard_inc : incFin.card =
      (Finset.univ.filter fun e : E ↦ src e = b).card +
        (Finset.univ.filter fun e : E ↦ dst e = b).card := by
    have hsplit : incFin =
        (Finset.univ.filter fun e : E ↦ src e = b).map
            ⟨fun e ↦ (e, false), fun _ _ h ↦ (Prod.mk.inj h).1⟩ ∪
        (Finset.univ.filter fun e : E ↦ dst e = b).map
            ⟨fun e ↦ (e, true), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨e, s⟩
      cases s
      · simp only [incFin, Finset.mem_filter, Finset.mem_univ, Bool.false_eq_true, ↓reduceIte,
          true_and, Finset.mem_union, Finset.mem_map]
        constructor
        · exact fun h ↦ Or.inl ⟨e, h, rfl⟩
        · rintro (⟨a, ha, h⟩ | ⟨a, _, h⟩)
          · cases h; exact ha
          · cases h
      · simp only [incFin, Finset.mem_filter, Finset.mem_univ, ↓reduceIte, true_and,
          Finset.mem_union, Finset.mem_map]
        constructor
        · exact fun h ↦ Or.inr ⟨e, h, rfl⟩
        · rintro (⟨a, _, h⟩ | ⟨a, ha, h⟩)
          · cases h
          · cases h; exact ha
    have hdisj : Disjoint
        ((Finset.univ.filter fun e : E ↦ src e = b).map
          ⟨fun e ↦ (e, false), fun _ _ h ↦ (Prod.mk.inj h).1⟩)
        ((Finset.univ.filter fun e : E ↦ dst e = b).map
          ⟨fun e ↦ (e, true), fun _ _ h ↦ (Prod.mk.inj h).1⟩) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_map] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; cases h
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  rw [← hcard_inc]
  let f : E × Bool → B ⊕ Σ e : E, Fin (len e - 1) := fun ⟨e, side⟩ ↦
    if hlen : len e = 1 then
      Sum.inl (if side then src e else dst e)
    else
      have hpos : 0 < len e - 1 := by have := hValid.1 e; omega
      Sum.inr ⟨e, if side then ⟨len e - 2, by omega⟩ else ⟨0, hpos⟩⟩
  refine (Finset.card_bij (fun p _ ↦ f p) ?_ ?_ ?_).symm
  · rintro ⟨e, side⟩ hp
    rw [mem_neighborFinset]
    simp only [incFin, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    dsimp only [f]
    by_cases hlen : len e = 1
    · rw [dite_eq_left hlen]
      cases side with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
        rw [chainGraph_adj_inl_inl]
        have hne : b ≠ dst e := fun h ↦ by have := hValid.2.1 e (hp.trans h); omega
        exact ⟨hne, e, hlen, by rw [hp]⟩
      | true =>
        simp only [↓reduceIte] at hp ⊢
        rw [chainGraph_adj_inl_inl]
        have hne : b ≠ src e := fun h ↦ by have := hValid.2.1 e (h.symm.trans hp.symm); omega
        exact ⟨hne, e, hlen, by rw [hp, Sym2.eq_swap]⟩
    · rw [dite_eq_right hlen]
      cases side with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
        exact Or.inl ⟨hp.symm, rfl⟩
      | true =>
        simp only [↓reduceIte] at hp ⊢
        have := hValid.1 e
        exact Or.inr ⟨hp.symm, by dsimp only; omega⟩
  · rintro ⟨e₁, s₁⟩ hp₁ ⟨e₂, s₂⟩ hp₂ hfeq
    simp only [incFin, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    dsimp only [f] at hfeq
    by_cases h1 : len e₁ = 1 <;> by_cases h2 : len e₂ = 1
    · rw [dite_eq_left h1, dite_eq_left h2] at hfeq
      have hv := Sum.inl.inj hfeq
      have hsym : s(src e₁, dst e₁) = s(src e₂, dst e₂) := by
        cases s₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp₁ hp₂ hv
        · rw [hp₁, hp₂, hv]
        · rw [hp₁, hp₂, hv, Sym2.eq_swap]
        · rw [hp₁, hp₂, hv, Sym2.eq_swap]
        · rw [hp₁, hp₂, hv]
      have he : e₁ = e₂ := by
        by_contra hne; exact hValid.2.2 e₁ e₂ hne h1 h2 hsym
      subst he
      cases s₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp₁ hp₂
      · rfl
      · exfalso; have := hValid.2.1 e₁ (hp₁.trans hp₂.symm); omega
      · exfalso; have := hValid.2.1 e₁ (hp₂.trans hp₁.symm); omega
      · rfl
    · rw [dite_eq_left h1, dite_eq_right h2] at hfeq; cases hfeq
    · rw [dite_eq_right h1, dite_eq_left h2] at hfeq; cases hfeq
    · rw [dite_eq_right h1, dite_eq_right h2] at hfeq
      obtain ⟨rfl, hfin⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj hfeq)
      have hval := congrArg Fin.val (eq_of_heq hfin)
      cases s₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp₁ hp₂ hval
      · rfl
      · exfalso; have := hValid.2.1 e₁ (hp₁.trans hp₂.symm); omega
      · exfalso; have := hValid.2.1 e₁ (hp₂.trans hp₁.symm); omega
      · rfl
  · rintro (v | ⟨e, i⟩) hv
    · rw [mem_neighborFinset, chainGraph_adj_inl_inl] at hv
      obtain ⟨_, e, hlen, hsym⟩ := hv
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact ⟨(e, false), by simp [incFin, hs], by simp [f, hlen, hd]⟩
      · exact ⟨(e, true), by simp [incFin, hd], by simp [f, hlen, hs]⟩
    · rw [mem_neighborFinset, chainGraph_adj_inl_inr] at hv
      have hi2 : i.val < len e - 1 := i.isLt
      have hlen : len e ≠ 1 := by omega
      rcases hv with ⟨hs, hi0⟩ | ⟨hd, hi1⟩
      · refine ⟨(e, false), by simp [incFin, hs.symm], ?_⟩
        simp only [f, dite_eq_right hlen, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hi0.symm))
      · refine ⟨(e, true), by simp [incFin, hd.symm], ?_⟩
        simp only [f, dite_eq_right hlen, ↓reduceIte, Sum.inr.injEq]
        have hi1' : i.val + 1 = len e - 1 := hi1
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))

/-- Edge count of `chainGraph src dst len`: `#E(chainGraph) = ∑ e, len e`. -/
theorem card_edgeFinset_chainGraph [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len) :
    (chainGraph src dst len).edgeFinset.card = ∑ e : E, len e := by
  classical
  have hhand := (chainGraph src dst len).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hhand
  have hleft : ∑ b : B, (chainGraph src dst len).degree (Sum.inl b) = 2 * Fintype.card E := by
    simp_rw [degree_chainGraph_inl hValid]
    rw [Finset.sum_add_distrib]
    have hsrc : ∑ b : B, (Finset.univ.filter fun e : E ↦ src e = b).card = Fintype.card E := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := src) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    have hdst : ∑ b : B, (Finset.univ.filter fun e : E ↦ dst e = b).card = Fintype.card E := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := dst) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    rw [hsrc, hdst]; omega
  have hright : ∑ p : Σ e : E, Fin (len e - 1), (chainGraph src dst len).degree (Sum.inr p) =
      ∑ e : E, 2 * (len e - 1) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    calc ∑ i : Fin (len e - 1), (chainGraph src dst len).degree (Sum.inr ⟨e, i⟩)
        = ∑ _i : Fin (len e - 1), 2 :=
          Finset.sum_congr rfl fun i _ ↦ degree_chainGraph_inr hValid e i
      _ = 2 * (len e - 1) := by simp [mul_comm]
  have hsum : 2 * Fintype.card E + ∑ e : E, 2 * (len e - 1) = 2 * ∑ e : E, len e := by
    have hconst : ∑ _e : E, (2 : ℕ) = 2 * Fintype.card E := by simp [mul_comm]
    rw [Finset.mul_sum, ← hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h1 := hValid.1 e; omega
  rw [hleft, hright, hsum] at hhand
  omega

/-- Cyclomatic identity for subdivided multigraphs:
`|E(chainGraph)| + |B| = |V(chainGraph)| + |E|`. -/
theorem card_edgeFinset_chainGraph_add_card_branch [Fintype B] [Fintype E] [DecidableEq B]
    [DecidableEq E] {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len) :
    (chainGraph src dst len).edgeFinset.card + Fintype.card B =
      Fintype.card (B ⊕ Σ e : E, Fin (len e - 1)) + Fintype.card E := by
  rw [card_edgeFinset_chainGraph hValid, Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∑ e : E, len e = (∑ e : E, (len e - 1)) + Fintype.card E := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have := hValid.1 e; omega
  omega

/-- Auxiliary walk along the internal vertices of chain `e`, starting at index `k` and ending at
`Sum.inl (dst e)`. -/
def chainTailWalk {src dst : E → B} {len : E → ℕ} (e : E) :
    ∀ (r k : ℕ) (_hk : k + r = len e - 1) (hlt : k < len e - 1),
      (chainGraph src dst len).Walk (Sum.inr ⟨e, ⟨k, hlt⟩⟩) (Sum.inl (dst e))
  | 0, k, hk, hlt => by omega
  | 1, k, hk, hlt =>
    Walk.cons (show (chainGraph src dst len).Adj (Sum.inr ⟨e, ⟨k, hlt⟩⟩) (Sum.inl (dst e)) from
      Or.inr ⟨rfl, by dsimp only; omega⟩) Walk.nil
  | r + 2, k, hk, hlt =>
    have hlt' : k + 1 < len e - 1 := by omega
    Walk.cons (show (chainGraph src dst len).Adj (Sum.inr ⟨e, ⟨k, hlt⟩⟩)
        (Sum.inr ⟨e, ⟨k + 1, hlt'⟩⟩) from ⟨rfl, Or.inl rfl⟩)
      (chainTailWalk e (r + 1) (k + 1) (by omega) hlt')

private theorem chainTailWalk_length {src dst : E → B} {len : E → ℕ} (e : E) :
    ∀ (r k : ℕ) (hk : k + r = len e - 1) (hlt : k < len e - 1),
      (chainTailWalk (src := src) (dst := dst) (len := len) e r k hk hlt).length = r
  | 0, _, hk, hlt => by omega
  | 1, _, _, _ => rfl
  | r + 2, k, hk, hlt => by
    simp only [chainTailWalk, Walk.length_cons]
    rw [chainTailWalk_length e (r + 1) (k + 1) (by omega) (by omega)]

private theorem chainTailWalk_getVert {src dst : E → B} {len : E → ℕ} (e : E) :
    ∀ (r k : ℕ) (hk : k + r = len e - 1) (hlt : k < len e - 1) (j : ℕ) (hj : j < r),
      (chainTailWalk (src := src) (dst := dst) (len := len) e r k hk hlt).getVert j =
        Sum.inr ⟨e, ⟨k + j, by omega⟩⟩
  | 0, _, hk, hlt, _, _ => by omega
  | 1, k, _, _, j, hj => by
    obtain rfl : j = 0 := by omega
    simp [chainTailWalk]
  | r + 2, k, hk, hlt, 0, _ => by simp [chainTailWalk]
  | r + 2, k, hk, hlt, j + 1, hj => by
    simp only [chainTailWalk, Walk.getVert_cons_succ]
    rw [chainTailWalk_getVert e (r + 1) (k + 1) (by omega) (by omega) j (by omega)]
    congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))

private theorem chainTailWalk_isPath {src dst : E → B} {len : E → ℕ} (e : E) :
    ∀ (r k : ℕ) (hk : k + r = len e - 1) (hlt : k < len e - 1),
      (chainTailWalk (src := src) (dst := dst) (len := len) e r k hk hlt).IsPath
  | 0, _, hk, hlt => by omega
  | 1, _, _, _ => Walk.IsPath.cons Walk.IsPath.nil (by simp)
  | r + 2, k, hk, hlt => by
    refine Walk.IsPath.cons (chainTailWalk_isPath e (r + 1) (k + 1) (by omega) (by omega)) ?_
    intro hmem
    rw [Walk.mem_support_iff_exists_getVert] at hmem
    obtain ⟨j, hget, hj⟩ := hmem
    rw [chainTailWalk_length] at hj
    by_cases hjl : j < r + 1
    · rw [chainTailWalk_getVert e (r + 1) (k + 1) (by omega) (by omega) j hjl] at hget
      have hval := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hget)).2)
      dsimp only at hval; omega
    · have hj_eq : j = r + 1 := by omega
      subst hj_eq
      let w := chainTailWalk (src := src) (dst := dst) (len := len) e
        (r + 1) (k + 1) (by omega) (by omega)
      have hlen_w : w.length = r + 1 := chainTailWalk_length e (r + 1) (k + 1) (by omega) (by omega)
      have hend : w.getVert (r + 1) = Sum.inl (dst e) :=
        (congrArg w.getVert hlen_w.symm).trans w.getVert_length
      change w.getVert (r + 1) = _ at hget
      rw [hend] at hget
      cases hget

/-- The canonical walk of length `len e` traversing chain `e` from `Sum.inl (src e)` to
`Sum.inl (dst e)`. -/
def chainWalk {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len) (e : E) :
    (chainGraph src dst len).Walk (Sum.inl (src e)) (Sum.inl (dst e)) :=
  if h1 : len e = 1 then
    have hne : src e ≠ dst e := fun h ↦ by have := hValid.2.1 e h; omega
    Walk.cons (show (chainGraph src dst len).Adj (Sum.inl (src e)) (Sum.inl (dst e)) from
      ⟨hne, e, h1, rfl⟩) Walk.nil
  else
    have hpos : 0 < len e - 1 := by have := hValid.1 e; omega
    Walk.cons (show (chainGraph src dst len).Adj (Sum.inl (src e))
        (Sum.inr ⟨e, ⟨0, hpos⟩⟩) from Or.inl ⟨rfl, rfl⟩)
      (chainTailWalk e (len e - 1) 0 (zero_add _) hpos)

/-- The canonical chain walk `chainWalk hValid e` has length `len e`. -/
theorem chainWalk_length {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len)
    (e : E) : (chainWalk hValid e).length = len e := by
  dsimp only [chainWalk]
  split_ifs with h1
  · simp [h1]
  · simp only [Walk.length_cons, chainTailWalk_length]
    have := hValid.1 e; omega

/-- Every strictly internal vertex of `chainWalk hValid e` is `Sum.inr ⟨e, ⟨k - 1, _⟩⟩`. -/
theorem chainWalk_getVert_of_pos_of_lt {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) (e : E) {k : ℕ} (hk0 : 0 < k) (hkl : k < len e) :
    (chainWalk hValid e).getVert k = Sum.inr ⟨e, ⟨k - 1, by omega⟩⟩ := by
  dsimp only [chainWalk]
  split_ifs with h1
  · omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
    simp only [Walk.getVert_cons_succ]
    rw [chainTailWalk_getVert e (len e - 1) 0 (zero_add _) (by omega) m (by omega)]
    congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))

/-- If `src e ≠ dst e`, then `chainWalk hValid e` is a path. -/
theorem chainWalk_isPath {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len)
    (e : E) (hne : src e ≠ dst e) : (chainWalk hValid e).IsPath := by
  dsimp only [chainWalk]
  split_ifs with h1
  · exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hne])
  · have hpos : 0 < len e - 1 := by have := hValid.1 e; omega
    refine Walk.IsPath.cons (chainTailWalk_isPath e (len e - 1) 0 (zero_add _) hpos) ?_
    intro hmem
    rw [Walk.mem_support_iff_exists_getVert] at hmem
    obtain ⟨j, hget, hj⟩ := hmem
    rw [chainTailWalk_length] at hj
    by_cases hjl : j < len e - 1
    · rw [chainTailWalk_getVert e (len e - 1) 0 (zero_add _) hpos j hjl] at hget
      cases hget
    · have hj_eq : j = len e - 1 := by omega
      subst hj_eq
      let w := chainTailWalk (src := src) (dst := dst) (len := len) e
        (len e - 1) 0 (zero_add _) hpos
      have hlen_w : w.length = len e - 1 := chainTailWalk_length e (len e - 1) 0 (zero_add _) hpos
      have hend : w.getVert (len e - 1) = Sum.inl (dst e) :=
        (congrArg w.getVert hlen_w.symm).trans w.getVert_length
      change w.getVert (len e - 1) = _ at hget
      rw [hend] at hget
      exact hne (Sum.inl.inj hget.symm)

/-- If `src e ≠ dst e` and both endpoints have degree at least `3` in `chainGraph`, then
`chainWalk hValid e` is an internal path. -/
theorem chainWalk_isInternalPath [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len) (e : E)
    (hne : src e ≠ dst e)
    (hsrc : 3 ≤ (chainGraph src dst len).degree (Sum.inl (src e)))
    (hdst : 3 ≤ (chainGraph src dst len).degree (Sum.inl (dst e))) :
    (chainWalk hValid e).IsInternalPath := by
  refine (Walk.isInternalPath_def _ _).mpr
    ⟨chainWalk_isPath hValid e hne, by rw [chainWalk_length]; exact hValid.1 e,
      by omega, by omega, fun k hk0 hkl ↦ ?_⟩
  rw [chainWalk_length] at hkl
  rw [chainWalk_getVert_of_pos_of_lt hValid e hk0 hkl]
  exact degree_chainGraph_inr hValid e ⟨k - 1, by omega⟩

private theorem chainTailWalk_not_mem_edges_start {src dst : E → B} {len : E → ℕ} (e : E)
    (h3 : 3 ≤ len e) :
    ∀ (r k : ℕ) (hk : k + r = len e - 1) (hlt : k < len e - 1) (_h0 : 0 < k ∨ 2 ≤ r),
      s(Sum.inl (src e), Sum.inr ⟨e, ⟨0, by omega⟩⟩) ∉
        (chainTailWalk (src := src) (dst := dst) (len := len) e r k hk hlt).edges
  | 0, _, hk, hlt, _ => by omega
  | 1, k, hk, hlt, h0 => by
    simp only [chainTailWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton, Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨_, hB⟩)
    · cases h
    · have hval := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hB)).2)
      dsimp only at hval; omega
  | r + 2, k, hk, hlt, _ => by
    simp only [chainTailWalk, Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨?_, chainTailWalk_not_mem_edges_start e h3 (r + 1) (k + 1) (by omega) (by omega)
      (Or.inl (by omega))⟩
    rw [Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h

/-- If `src e = dst e`, then `chainWalk hValid e` (cast to a closed walk at `Sum.inl (src e)`) is
a simple cycle. -/
theorem chainWalk_isCycle {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len)
    (e : E) (heq : src e = dst e) :
    ((chainWalk hValid e).copy rfl (congrArg Sum.inl heq.symm)).IsCycle := by
  have h3 : 3 ≤ len e := hValid.2.1 e heq
  have h1 : len e ≠ 1 := by omega
  have hpos : 0 < len e - 1 := by omega
  let wTail := chainTailWalk (src := src) (dst := dst) (len := len) e (len e - 1) 0
    (zero_add _) hpos
  have htail_path : wTail.IsPath := chainTailWalk_isPath e (len e - 1) 0 (zero_add _) hpos
  have hadj0 : (chainGraph src dst len).Adj (Sum.inl (src e)) (Sum.inr ⟨e, ⟨0, hpos⟩⟩) :=
    Or.inl ⟨rfl, rfl⟩
  let c : (chainGraph src dst len).Walk (Sum.inl (src e)) (Sum.inl (src e)) :=
    Walk.cons hadj0 (wTail.copy rfl (congrArg Sum.inl heq.symm))
  have hc_eq : (chainWalk hValid e).copy rfl (congrArg Sum.inl heq.symm) = c := by
    have hcopy : ∀ {u v w : B ⊕ Σ e : E, Fin (len e - 1)} (h : (chainGraph src dst len).Adj u v)
        (q : (chainGraph src dst len).Walk v w) {w' : B ⊕ Σ e : E, Fin (len e - 1)}
        (hw : w = w'), (Walk.cons h q).copy rfl hw = Walk.cons h (q.copy rfl hw) := by
      intro _ _ _ _ _ _ hw; subst hw; rfl
    dsimp only [chainWalk, c, wTail]
    rw [dite_eq_right h1]
    exact hcopy _ _ _
  rw [hc_eq]
  have hcopy_path : (wTail.copy rfl (congrArg Sum.inl heq.symm)).IsPath :=
    (Walk.isPath_copy ..).mpr htail_path
  have hnotmem : s(Sum.inl (src e), Sum.inr ⟨e, ⟨0, hpos⟩⟩) ∉
      (wTail.copy rfl (congrArg Sum.inl heq.symm)).edges := by
    rw [Walk.edges_copy]
    exact chainTailWalk_not_mem_edges_start e h3 (len e - 1) 0 (zero_add _) hpos
      (Or.inr (by omega))
  rw [Walk.isCycle_def]
  exact ⟨Walk.IsTrail.cons hcopy_path.isTrail hadj0 hnotmem, by simp [c],
    by simpa [c] using hcopy_path.support_nodup⟩

/-- Connectedness criterion for subdivided multigraphs: when `B` is nonempty and
`IsSimpleSubdivision src dst len` holds, `chainGraph src dst len` is connected if and only if the
underlying multigraph on `B` is connected. -/
theorem connected_chainGraph_iff [Nonempty B] {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) :
    (chainGraph src dst len).Connected ↔
      ∀ u v : B, Relation.ReflTransGen
        (fun x y : B ↦ ∃ e : E, (src e = x ∧ dst e = y) ∨ (dst e = x ∧ src e = y)) u v := by
  let R : B → B → Prop :=
    fun x y ↦ ∃ e : E, (src e = x ∧ dst e = y) ∨ (dst e = x ∧ src e = y)
  have hinr_reach_dst : ∀ (e : E) (i : Fin (len e - 1)),
      (chainGraph src dst len).Reachable (Sum.inr ⟨e, i⟩) (Sum.inl (dst e)) := fun e i ↦
    ⟨chainTailWalk e (len e - 1 - i.val) i.val (by omega) i.isLt⟩
  constructor
  · intro hConn u v
    obtain ⟨p⟩ := hConn (Sum.inl u) (Sum.inl v)
    let proj : (B ⊕ Σ e : E, Fin (len e - 1)) → B := fun
      | Sum.inl b => b
      | Sum.inr ⟨e, _⟩ => src e
    have hstep : ∀ {x y}, (chainGraph src dst len).Adj x y →
        Relation.ReflTransGen R (proj x) (proj y) := by
      rintro (a | ⟨e₁, i₁⟩) (b | ⟨e₂, i₂⟩) hadj
      · obtain ⟨_, e, _, hsym⟩ := hadj
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · exact Relation.ReflTransGen.single ⟨e, Or.inl ⟨hs, hd⟩⟩
        · exact Relation.ReflTransGen.single ⟨e, Or.inr ⟨hd, hs⟩⟩
      · rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨e₂, Or.inr ⟨rfl, rfl⟩⟩
      · rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨e₁, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨rfl, _⟩ := hadj
        exact Relation.ReflTransGen.refl
    suffices ∀ {x y}, (chainGraph src dst len).Walk x y →
        Relation.ReflTransGen R (proj x) (proj y) from this p
    intro x y q
    induction q with
    | nil => exact Relation.ReflTransGen.refl
    | cons hadj _ ih => exact (hstep hadj).trans ih
  · intro hR
    have : Nonempty (B ⊕ Σ e : E, Fin (len e - 1)) := ⟨Sum.inl ‹Nonempty B›.some⟩
    have hbranch : ∀ u v : B, (chainGraph src dst len).Reachable (Sum.inl u) (Sum.inl v) := by
      intro u v
      induction hR u v with
      | refl => exact Reachable.refl _
      | @tail y z _ hyz ih =>
        obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hyz
        · exact ih.trans ⟨chainWalk hValid e⟩
        · exact ih.trans ⟨(chainWalk hValid e).reverse⟩
    refine ⟨fun x y ↦ ?_⟩
    rcases x with u | ⟨e₁, i₁⟩ <;> rcases y with v | ⟨e₂, i₂⟩
    · exact hbranch u v
    · exact (hbranch u (dst e₂)).trans (hinr_reach_dst e₂ i₂).symm
    · exact (hinr_reach_dst e₁ i₁).trans (hbranch (dst e₁) v)
    · exact ((hinr_reach_dst e₁ i₁).trans (hbranch (dst e₁) (dst e₂))).trans
        (hinr_reach_dst e₂ i₂).symm

end ChainGraph

/-! ### 2. Homeomorphic Chain Decomposition Theorem -/

section ChainDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def otherNbr {H : SimpleGraph V} [DecidableRel H.Adj]
    {u v : V} (huv : H.Adj u v) (hv2 : H.degree v = 2) : V :=
  have h1 : ((H.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset H v u).mpr huv.symm),
      card_neighborFinset_eq_degree, hv2]
  (Finset.card_eq_one.mp h1).choose

private theorem otherNbr_spec {H : SimpleGraph V} [DecidableRel H.Adj]
    {u v : V} (huv : H.Adj u v) (hv2 : H.degree v = 2) :
    H.Adj v (otherNbr huv hv2) ∧ otherNbr huv hv2 ≠ u ∧
      ∀ w : V, H.Adj v w → w ≠ u → w = otherNbr huv hv2 := by
  have h1 : ((H.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset H v u).mpr huv.symm),
      card_neighborFinset_eq_degree, hv2]
  have hsing : (H.neighborFinset v).erase u = {otherNbr huv hv2} :=
    (Finset.card_eq_one.mp h1).choose_spec
  have hmem : otherNbr huv hv2 ∈ (H.neighborFinset v).erase u := by simp [hsing]
  rw [Finset.mem_erase, mem_neighborFinset] at hmem
  refine ⟨hmem.2, hmem.1, fun w hvw hwu ↦ ?_⟩
  have hw : w ∈ (H.neighborFinset v).erase u :=
    Finset.mem_erase.mpr ⟨hwu, (mem_neighborFinset H v w).mpr hvw⟩
  simpa [hsing] using hw

private noncomputable def stepDart {H : SimpleGraph V} [DecidableRel H.Adj]
    (hMin : ∀ v : V, 2 ≤ H.degree v) (d : H.Dart) : H.Dart :=
  if h3 : 3 ≤ H.degree d.snd then d
  else
    have hv2 : H.degree d.snd = 2 := by have := hMin d.snd; omega
    ⟨(d.snd, otherNbr d.adj hv2), (otherNbr_spec d.adj hv2).1⟩

private theorem stepDart_of_deg2 {H : SimpleGraph V} [DecidableRel H.Adj]
    (hMin : ∀ v : V, 2 ≤ H.degree v) {d : H.Dart} (h2 : ¬3 ≤ H.degree d.snd) :
    (stepDart hMin d).fst = d.snd ∧ (stepDart hMin d).snd ≠ d.fst ∧
      ∀ w : V, H.Adj d.snd w → w ≠ d.fst → w = (stepDart hMin d).snd := by
  have hv2 : H.degree d.snd = 2 := by have := hMin d.snd; omega
  dsimp only [stepDart]; rw [dite_eq_right h2]
  exact ⟨rfl, (otherNbr_spec d.adj hv2).2.1, (otherNbr_spec d.adj hv2).2.2⟩

private theorem stepDart_symm_stepDart {H : SimpleGraph V} [DecidableRel H.Adj]
    (hMin : ∀ v : V, 2 ≤ H.degree v) {d : H.Dart} (h2 : ¬3 ≤ H.degree d.snd) :
    stepDart hMin (stepDart hMin d).symm = d.symm := by
  obtain ⟨hfst, hne, _⟩ := stepDart_of_deg2 hMin h2
  have h2' : ¬3 ≤ H.degree (stepDart hMin d).symm.snd := by
    change ¬3 ≤ H.degree (stepDart hMin d).fst
    rw [hfst]; exact h2
  obtain ⟨hfst', _, huniq'⟩ := stepDart_of_deg2 hMin h2'
  apply Dart.ext; apply Prod.ext
  · simpa [Dart.symm] using hfst'.trans hfst
  · have hadj : H.Adj (stepDart hMin d).symm.snd d.fst := by
      change H.Adj (stepDart hMin d).fst d.fst
      rw [hfst]; exact d.adj.symm
    have hne' : d.fst ≠ (stepDart hMin d).symm.fst := by
      simpa [Dart.symm] using hne.symm
    exact (huniq' d.fst hadj hne').symm

private noncomputable def iterDart {H : SimpleGraph V} [DecidableRel H.Adj]
    (hMin : ∀ v : V, 2 ≤ H.degree v) (n : ℕ) (d : H.Dart) : H.Dart :=
  (stepDart hMin)^[n] d

private theorem iterDart_succ {H : SimpleGraph V} [DecidableRel H.Adj]
    (hMin : ∀ v : V, 2 ≤ H.degree v) (n : ℕ) (d : H.Dart) :
    iterDart hMin (n + 1) d = stepDart hMin (iterDart hMin n d) :=
  Function.iterate_succ_apply' (stepDart hMin) n d

private theorem iterDart_rev {H : SimpleGraph V} [DecidableRel H.Adj]
    (hMin : ∀ v : V, 2 ≤ H.degree v) (d : H.Dart) :
    ∀ k : ℕ, (∀ j < k, ¬3 ≤ H.degree (iterDart hMin j d).snd) →
      iterDart hMin k (iterDart hMin k d).symm = d.symm
  | 0, _ => rfl
  | k + 1, hdeg => by
    have h1 : iterDart hMin (k + 1) d = stepDart hMin (iterDart hMin k d) :=
      iterDart_succ hMin k d
    have h2 : iterDart hMin (k + 1) (iterDart hMin (k + 1) d).symm =
        iterDart hMin k (stepDart hMin (iterDart hMin (k + 1) d).symm) :=
      Function.iterate_succ_apply (stepDart hMin) k _
    rw [h2, h1, stepDart_symm_stepDart hMin (hdeg k (by omega))]
    exact iterDart_rev hMin d k (fun j hj ↦ hdeg j (by omega))

private theorem exists_hit_branch {H : SimpleGraph V} [DecidableRel H.Adj]
    (hMin : ∀ v : V, 2 ≤ H.degree v) (d : H.Dart) (hd : 3 ≤ H.degree d.fst) :
    ∃ k : ℕ, 3 ≤ H.degree (iterDart hMin k d).snd := by
  by_contra hno; push Not at hno
  have hneg : ∀ k : ℕ, ¬3 ≤ H.degree (iterDart hMin k d).snd := fun k ↦ Nat.not_le.mpr (hno k)
  have hnotinj : ¬Function.Injective (fun i : Fin (Fintype.card H.Dart + 1) ↦
      iterDart hMin i.val d) := by
    intro hinj; have := Fintype.card_le_of_injective _ hinj; simp at this
  rw [Function.Injective] at hnotinj; push Not at hnotinj
  obtain ⟨i, j, heq, hne⟩ := hnotinj
  wlog hij : i.val < j.val generalizing i j
  · exact this j i heq.symm hne.symm (by omega)
  have hback : iterDart hMin (j.val - i.val) d = d := by
    have hshift : iterDart hMin j.val d =
        iterDart hMin i.val (iterDart hMin (j.val - i.val) d) := by
      dsimp only [iterDart]; rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hij)]
    have hsym_eq : (iterDart hMin i.val d).symm =
        (iterDart hMin i.val (iterDart hMin (j.val - i.val) d)).symm := by rw [← hshift, heq]
    have hrev1 := iterDart_rev hMin d i.val (fun m _ ↦ hneg m)
    have hrev2 : iterDart hMin i.val (iterDart hMin i.val (iterDart hMin (j.val - i.val) d)).symm =
        (iterDart hMin (j.val - i.val) d).symm :=
      iterDart_rev hMin (iterDart hMin (j.val - i.val) d) i.val fun m _ ↦ by
        have hadd : iterDart hMin m (iterDart hMin (j.val - i.val) d) =
            iterDart hMin (m + (j.val - i.val)) d := by
          dsimp only [iterDart]; rw [← Function.iterate_add_apply]
        rw [hadd]; exact hneg _
    have hsym_d : d.symm = (iterDart hMin (j.val - i.val) d).symm := by rw [← hrev1, hsym_eq, hrev2]
    exact (Dart.symm_symm _).symm.trans ((congrArg Dart.symm hsym_d.symm).trans (Dart.symm_symm _))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show j.val - i.val ≠ 0 by omega)
  have h1 : stepDart hMin (iterDart hMin m d) = d := by
    rw [← iterDart_succ, ← Nat.succ_eq_add_one, ← hm, hback]
  have hfst_eq : d.fst = (iterDart hMin m d).snd :=
    (congrArg (fun x : H.Dart ↦ x.fst) h1.symm).trans (stepDart_of_deg2 hMin (hneg m)).1
  exact hneg m (hfst_eq ▸ hd)

private noncomputable def chainSteps {H : SimpleGraph V} [DecidableRel H.Adj]
    (hMin : ∀ v : V, 2 ≤ H.degree v) (d : H.Dart) (hd : 3 ≤ H.degree d.fst) : ℕ :=
  Nat.find (exists_hit_branch hMin d hd)

private theorem chainSteps_spec {H : SimpleGraph V} [DecidableRel H.Adj]
    (hMin : ∀ v : V, 2 ≤ H.degree v) (d : H.Dart) (hd : 3 ≤ H.degree d.fst) :
    3 ≤ H.degree (iterDart hMin (chainSteps hMin d hd) d).snd ∧
      ∀ j < chainSteps hMin d hd, ¬3 ≤ H.degree (iterDart hMin j d).snd :=
  ⟨Nat.find_spec (exists_hit_branch hMin d hd),
   fun _ hj ↦ Nat.find_min (exists_hit_branch hMin d hd) hj⟩

private noncomputable def mateDart {H : SimpleGraph V} [DecidableRel H.Adj]
    (hMin : ∀ v : V, 2 ≤ H.degree v) (d : {d : H.Dart // 3 ≤ H.degree d.fst}) :
    {d : H.Dart // 3 ≤ H.degree d.fst} :=
  ⟨(iterDart hMin (chainSteps hMin d.val d.property) d.val).symm,
      (chainSteps_spec hMin d.val d.property).1⟩

private theorem mateDart_involutive {H : SimpleGraph V} [DecidableRel H.Adj]
    (hMin : ∀ v : V, 2 ≤ H.degree v) (d : {d : H.Dart // 3 ≤ H.degree d.fst}) :
    mateDart hMin (mateDart hMin d) = d ∧
      chainSteps hMin (mateDart hMin d).val (mateDart hMin d).property =
          chainSteps hMin d.val d.property := by
  set k := chainSteps hMin d.val d.property
  have hk_spec := chainSteps_spec hMin d.val d.property
  set d' := (iterDart hMin k d.val).symm
  have hrev_j : ∀ j ≤ k, iterDart hMin j d' = (iterDart hMin (k - j) d.val).symm := by
    intro j hj
    induction j with
    | zero => simp [d', iterDart]
    | succ j ih =>
      have hstep : iterDart hMin (k - j) d.val =
          stepDart hMin (iterDart hMin (k - (j + 1)) d.val) := by
        rw [show k - j = (k - (j + 1)) + 1 by omega, iterDart_succ]
      rw [iterDart_succ, ih (by omega), hstep,
        stepDart_symm_stepDart hMin (hk_spec.2 (k - (j + 1)) (by omega))]
  have hlt_deg : ∀ j < k, ¬3 ≤ H.degree (iterDart hMin j d').snd := by
    intro j hj
    rw [hrev_j j (by omega)]
    have hstep : iterDart hMin (k - j) d.val = stepDart hMin (iterDart hMin (k - j - 1) d.val) := by
      have heq : k - j = (k - j - 1) + 1 := by omega
      conv_lhs => rw [heq]
      exact iterDart_succ hMin (k - j - 1) d.val
    change ¬3 ≤ H.degree (iterDart hMin (k - j) d.val).fst
    rw [hstep, (stepDart_of_deg2 hMin (hk_spec.2 (k - j - 1) (by omega))).1]
    exact hk_spec.2 (k - j - 1) (by omega)
  have hhit_k : 3 ≤ H.degree (iterDart hMin k d').snd := by
    rw [hrev_j k le_rfl, Nat.sub_self]
    exact d.property
  have hk'_eq : chainSteps hMin d' (mateDart hMin d).property = k := by
    apply le_antisymm
    · exact Nat.find_min' _ hhit_k
    · by_contra hlt; push Not at hlt
      exact hlt_deg _ hlt (Nat.find_spec (exists_hit_branch hMin d' (mateDart hMin d).property))
  refine ⟨Subtype.ext ?_, hk'_eq⟩
  change (iterDart hMin (chainSteps hMin d' (mateDart hMin d).property) d').symm = d.val
  rw [hk'_eq, hrev_j k le_rfl, Nat.sub_self]; simp [iterDart]

private theorem mateDart_ne_self {H : SimpleGraph V} [DecidableRel H.Adj]
    (hMin : ∀ v : V, 2 ≤ H.degree v) (d : {d : H.Dart // 3 ≤ H.degree d.fst}) :
    mateDart hMin d ≠ d := by
  intro heq
  set k := chainSteps hMin d.val d.property
  have hk_spec := chainSteps_spec hMin d.val d.property
  have hrev_j : ∀ j ≤ k, iterDart hMin j d.val = (iterDart hMin (k - j) d.val).symm := by
    have hbase : (iterDart hMin k d.val).symm = d.val := congrArg Subtype.val heq
    intro j hj
    induction j with
    | zero => simpa [iterDart] using hbase.symm
    | succ j ih =>
      have hstep : iterDart hMin (k - j) d.val =
          stepDart hMin (iterDart hMin (k - (j + 1)) d.val) := by
        rw [show k - j = (k - (j + 1)) + 1 by omega, iterDart_succ]
      rw [iterDart_succ, ih (by omega), hstep,
        stepDart_symm_stepDart hMin (hk_spec.2 (k - (j + 1)) (by omega))]
  by_cases hpar : k % 2 = 0
  · have hm := hrev_j (k / 2) (by omega)
    rw [show k - k / 2 = k / 2 by omega] at hm
    exact Dart.symm_ne _ hm.symm
  · have hm := hrev_j (k / 2 + 1) (by omega)
    rw [show k - (k / 2 + 1) = k / 2 by omega, iterDart_succ] at hm
    exact (stepDart_of_deg2 hMin (hk_spec.2 (k / 2) (by omega))).2.1
      (congrArg (fun x : H.Dart ↦ x.snd) hm)

/-- **Homeomorphic Chain Decomposition Theorem**: every finite connected simple graph `H` of
minimum degree at least `2` containing at least one branch vertex of degree at least `3` is
isomorphic to a connected simple subdivided multigraph `chainGraph src dst len` on its branch
vertices `B := {v : V // 3 ≤ H.degree v}` with exact incidence degrees matching `H.degree`. -/
theorem exists_iso_chainGraph {H : SimpleGraph V} [DecidableRel H.Adj]
    (hConn : H.Connected) (hMin : ∀ v : V, 2 ≤ H.degree v)
    (hBranch : ∃ v : V, 3 ≤ H.degree v) :
    ∃ (m : ℕ) (src dst : Fin m → {v : V // 3 ≤ H.degree v}) (len : Fin m → ℕ),
      IsSimpleSubdivision src dst len ∧
      (∀ b : {v : V // 3 ≤ H.degree v},
        (Finset.univ.filter fun e : Fin m ↦ src e = b).card +
          (Finset.univ.filter fun e : Fin m ↦ dst e = b).card = H.degree b.val) ∧
      (chainGraph src dst len).Connected ∧
      Nonempty (H ≃g chainGraph src dst len) := by
  classical
  let B := {v : V // 3 ≤ H.degree v}
  let DB := {d : H.Dart // 3 ≤ H.degree d.fst}
  let idx : DB ≃ Fin (Fintype.card DB) := Fintype.equivFin DB
  let ESub := {d : DB // (idx d).val < (idx (mateDart hMin d)).val}
  let eFin : ESub ≃ Fin (Fintype.card ESub) := Fintype.equivFin ESub
  let m : ℕ := Fintype.card ESub
  let rep : Fin m → DB := fun e ↦ (eFin.symm e).val
  let kLen : Fin m → ℕ := fun e ↦ chainSteps hMin (rep e).val (rep e).property
  let src : Fin m → B := fun e ↦ ⟨(rep e).val.fst, (rep e).property⟩
  let dst : Fin m → B := fun e ↦ ⟨(mateDart hMin (rep e)).val.fst, (mateDart hMin (rep e)).property⟩
  let len : Fin m → ℕ := fun e ↦ kLen e + 1
  let chainVert : ∀ (e : Fin m), Fin (kLen e) → V := fun e i ↦
    (iterDart hMin i.val (rep e).val).snd
  have hrep_inj : Function.Injective rep := fun e₁ e₂ h ↦ eFin.symm.injective (Subtype.ext h)
  have hrep_ne_mate : ∀ e₁ e₂ : Fin m, rep e₁ ≠ mateDart hMin (rep e₂) := by
    intro e₁ e₂ heq
    have h1 : (idx (rep e₁)).val < (idx (mateDart hMin (rep e₁))).val := (eFin.symm e₁).property
    have h2 : (idx (rep e₂)).val < (idx (mateDart hMin (rep e₂))).val := (eFin.symm e₂).property
    rw [heq, (mateDart_involutive hMin (rep e₂)).1] at h1; omega
  have horbit : ∀ d : DB, (∃ e : Fin m, rep e = d) ∨ (∃ e : Fin m, mateDart hMin (rep e) = d) := by
    intro d
    have hne : idx d ≠ idx (mateDart hMin d) := fun h ↦
      mateDart_ne_self hMin d (idx.injective h).symm
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · left; exact ⟨eFin ⟨d, hlt⟩, by simp [rep]⟩
    · right
      have hlt' : (idx (mateDart hMin d)).val < (idx (mateDart hMin (mateDart hMin d))).val := by
        rw [(mateDart_involutive hMin d).1]; exact hgt
      exact ⟨eFin ⟨mateDart hMin d, hlt'⟩, by simp [rep, (mateDart_involutive hMin d).1]⟩
  have hValid : IsSimpleSubdivision src dst len := by
    refine ⟨fun e ↦ by dsimp only [len]; omega, fun e heq ↦ ?_, fun e₁ e₂ hne hl1 hl2 hsym ↦ ?_⟩
    · have hk0 : kLen e ≠ 0 := by
        intro h0
        have hdst_eq : (dst e).val = (rep e).val.snd := by
          change (iterDart hMin (kLen e) (rep e).val).snd = _; rw [h0]; rfl
        exact (rep e).val.fst_ne_snd ((congrArg Subtype.val heq).trans hdst_eq)
      have hk1 : kLen e ≠ 1 := by
        intro h1
        have h2 := (chainSteps_spec hMin (rep e).val (rep e).property).2 0
          (by dsimp only [kLen] at h1; omega)
        have hdst_ne : (dst e).val ≠ (src e).val := by
          change (iterDart hMin (kLen e) (rep e).val).snd ≠ (rep e).val.fst
          rw [h1]; exact (stepDart_of_deg2 hMin h2).2.1
        exact hdst_ne (congrArg Subtype.val heq.symm)
      dsimp only [len]; omega
    · have hk1 : kLen e₁ = 0 := by dsimp only [len] at hl1; omega
      have hk2 : kLen e₂ = 0 := by dsimp only [len] at hl2; omega
      have hd1 : (dst e₁).val = (rep e₁).val.snd := by
        change (iterDart hMin (kLen e₁) (rep e₁).val).snd = _; rw [hk1]; rfl
      have hd2 : (dst e₂).val = (rep e₂).val.snd := by
        change (iterDart hMin (kLen e₂) (rep e₂).val).snd = _; rw [hk2]; rfl
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · have hdeq : (rep e₁).val = (rep e₂).val := Dart.ext _ _ (Prod.ext
          (congrArg Subtype.val hs) (hd1.symm.trans ((congrArg Subtype.val hd).trans hd2)))
        exact hne (hrep_inj (Subtype.ext hdeq))
      · have hdeq : (rep e₁).val = (mateDart hMin (rep e₂)).val := by
          apply Dart.ext; apply Prod.ext
          · exact congrArg Subtype.val hs
          · exact hd1.symm.trans ((congrArg Subtype.val hd).trans (by
              change (rep e₂).val.fst = (iterDart hMin (kLen e₂) (rep e₂).val).fst
              rw [hk2]; rfl))
        exact hrep_ne_mate e₁ e₂ (Subtype.ext hdeq)
  have hdeg_eq : ∀ b : B,
      (Finset.univ.filter fun e : Fin m ↦ src e = b).card +
        (Finset.univ.filter fun e : Fin m ↦ dst e = b).card = H.degree b.val := by
    intro b
    rw [← card_neighborFinset_eq_degree]
    let incB : Finset (Fin m × Bool) :=
      Finset.univ.filter fun p : Fin m × Bool ↦ if p.2 then dst p.1 = b else src p.1 = b
    have hcard_incB : incB.card =
        (Finset.univ.filter fun e : Fin m ↦ src e = b).card +
          (Finset.univ.filter fun e : Fin m ↦ dst e = b).card := by
      have hsplit : incB =
          (Finset.univ.filter fun e : Fin m ↦ src e = b).map
              ⟨fun e ↦ (e, false), fun _ _ h ↦ (Prod.mk.inj h).1⟩ ∪
          (Finset.univ.filter fun e : Fin m ↦ dst e = b).map
              ⟨fun e ↦ (e, true), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
        ext ⟨e, s⟩
        cases s
        · simp only [incB, Finset.mem_filter, Finset.mem_univ, Bool.false_eq_true, ↓reduceIte,
            true_and, Finset.mem_union, Finset.mem_map]
          constructor
          · exact fun h ↦ Or.inl ⟨e, h, rfl⟩
          · rintro (⟨a, ha, h⟩ | ⟨a, _, h⟩)
            · cases h; exact ha
            · cases h
        · simp only [incB, Finset.mem_filter, Finset.mem_univ, ↓reduceIte, true_and,
            Finset.mem_union, Finset.mem_map]
          constructor
          · exact fun h ↦ Or.inr ⟨e, h, rfl⟩
          · rintro (⟨a, _, h⟩ | ⟨a, ha, h⟩)
            · cases h
            · cases h; exact ha
      have hdisj : Disjoint
          ((Finset.univ.filter fun e : Fin m ↦ src e = b).map
            ⟨fun e ↦ (e, false), fun _ _ h ↦ (Prod.mk.inj h).1⟩)
          ((Finset.univ.filter fun e : Fin m ↦ dst e = b).map
            ⟨fun e ↦ (e, true), fun _ _ h ↦ (Prod.mk.inj h).1⟩) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_map] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; cases h
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    rw [← hcard_incB]
    let g : Fin m × Bool → V := fun ⟨e, s⟩ ↦
      if s then (mateDart hMin (rep e)).val.snd else (rep e).val.snd
    refine Finset.card_bij (fun p _ ↦ g p) ?_ ?_ ?_
    · rintro ⟨e, s⟩ hp
      simp only [incB, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [mem_neighborFinset]
      cases s with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, g] at hp ⊢
        rw [← congrArg Subtype.val hp]; exact (rep e).val.adj
      | true =>
        simp only [↓reduceIte, g] at hp ⊢
        rw [← congrArg Subtype.val hp]; exact (mateDart hMin (rep e)).val.adj
    · rintro ⟨e₁, s₁⟩ hp₁ ⟨e₂, s₂⟩ hp₂ hgeq
      simp only [incB, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      cases s₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, g] at hp₁ hp₂ hgeq
      · have hd : rep e₁ = rep e₂ := Subtype.ext (Dart.ext _ _ (Prod.ext
          ((congrArg Subtype.val hp₁).trans (congrArg Subtype.val hp₂).symm) hgeq))
        exact Prod.ext (hrep_inj hd) rfl
      · exfalso
        exact hrep_ne_mate e₁ e₂ (Subtype.ext (Dart.ext _ _ (Prod.ext
          ((congrArg Subtype.val hp₁).trans (congrArg Subtype.val hp₂).symm) hgeq)))
      · exfalso
        exact hrep_ne_mate e₂ e₁ (Subtype.ext (Dart.ext _ _ (Prod.ext
          ((congrArg Subtype.val hp₂).trans (congrArg Subtype.val hp₁).symm) hgeq.symm)))
      · have hm : mateDart hMin (rep e₁) = mateDart hMin (rep e₂) := Subtype.ext (Dart.ext _ _
          (Prod.ext ((congrArg Subtype.val hp₁).trans (congrArg Subtype.val hp₂).symm) hgeq))
        have hd : rep e₁ = rep e₂ := by
          rw [← (mateDart_involutive hMin (rep e₁)).1, ← (mateDart_involutive hMin (rep e₂)).1, hm]
        exact Prod.ext (hrep_inj hd) rfl
    · intro w hw
      rw [mem_neighborFinset] at hw
      let d : DB := ⟨⟨(b.val, w), hw⟩, b.property⟩
      rcases horbit d with ⟨e, he⟩ | ⟨e, he⟩
      · refine ⟨(e, false), ?_, by simp only [g, Bool.false_eq_true, ↓reduceIte]; rw [he]⟩
        simp only [incB, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true,
          ↓reduceIte]
        exact Subtype.ext (by change (rep e).val.fst = b.val; rw [he])
      · refine ⟨(e, true), ?_, by simp only [g, ↓reduceIte]; rw [he]⟩
        simp only [incB, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte]
        exact Subtype.ext (by change (mateDart hMin (rep e)).val.fst = b.val; rw [he])
  let φ : (B ⊕ Σ e : Fin m, Fin (len e - 1)) → V := fun
    | Sum.inl b => b.val
    | Sum.inr ⟨e, i⟩ => chainVert e (Fin.cast (by dsimp only [len]; omega) i)
  have hcv_deg2 : ∀ (e : Fin m) (i : Fin (kLen e)), ¬3 ≤ H.degree (chainVert e i) :=
    fun e i ↦ (chainSteps_spec hMin (rep e).val (rep e).property).2 i.val i.isLt
  have hcv_back : ∀ (e : Fin m) (i : Fin (kLen e)),
      iterDart hMin i.val (iterDart hMin i.val (rep e).val).symm = (rep e).val.symm :=
    fun e i ↦ iterDart_rev hMin (rep e).val i.val fun j hj ↦
      (chainSteps_spec hMin (rep e).val (rep e).property).2 j (lt_trans hj i.isLt)
  have hcv_prev : ∀ (e : Fin m) (i : Fin (kLen e)),
      (iterDart hMin i.val (rep e).val).fst =
        if h0 : i.val = 0 then (src e).val else chainVert e ⟨i.val - 1, by omega⟩ := by
    intro e i
    by_cases h0 : i.val = 0
    · rw [dite_eq_left h0, h0]; rfl
    · rw [dite_eq_right h0]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hst : iterDart hMin i.val (rep e).val = stepDart hMin (iterDart hMin j (rep e).val) := by
        rw [hj, iterDart_succ]
      rw [hst]
      have hj_lt : j < chainSteps hMin (rep e).val (rep e).property := by
        have := i.isLt; dsimp only [kLen] at this; omega
      rw [(stepDart_of_deg2 hMin ((chainSteps_spec hMin (rep e).val (rep e).property).2 j hj_lt)).1]
      dsimp only [chainVert]
      have hj_eq : j = i.val - 1 := by omega
      rw [hj_eq]
  have hcv_next : ∀ (e : Fin m) (i : Fin (kLen e)),
      (iterDart hMin (i.val + 1) (rep e).val).snd =
        if h1 : i.val + 1 = kLen e then (dst e).val else chainVert e ⟨i.val + 1, by omega⟩ := by
    intro e i
    by_cases h1 : i.val + 1 = kLen e
    · rw [dite_eq_left h1, h1]; rfl
    · rw [dite_eq_right h1]
  have hφ_inj : Function.Injective φ := by
    rintro (b₁ | ⟨e₁, i₁⟩) (b₂ | ⟨e₂, i₂⟩) heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · exfalso
      have h := hcv_deg2 e₂ (Fin.cast (by dsimp only [len]; omega) i₂)
      have heq' : b₁.val = chainVert e₂ (Fin.cast (by dsimp only [len]; omega) i₂) := heq
      rw [← heq'] at h; exact h b₁.property
    · exfalso
      have h := hcv_deg2 e₁ (Fin.cast (by dsimp only [len]; omega) i₁)
      have heq' : chainVert e₁ (Fin.cast (by dsimp only [len]; omega) i₁) = b₂.val := heq
      rw [heq'] at h; exact h b₂.property
    · set j₁ : Fin (kLen e₁) := Fin.cast (by dsimp only [len]; omega) i₁
      set j₂ : Fin (kLen e₂) := Fin.cast (by dsimp only [len]; omega) i₂
      have hv : chainVert e₁ j₁ = chainVert e₂ j₂ := heq
      let d₁a : H.Dart := (iterDart hMin j₁.val (rep e₁).val).symm
      let d₁b : H.Dart := iterDart hMin (j₁.val + 1) (rep e₁).val
      let d₂a : H.Dart := (iterDart hMin j₂.val (rep e₂).val).symm
      have hd₁b_eq : d₁b = stepDart hMin (iterDart hMin j₁.val (rep e₁).val) :=
        iterDart_succ hMin j₁.val (rep e₁).val
      have hstep_d₁ : d₁b.fst = chainVert e₁ j₁ ∧ d₁b.snd ≠ d₁a.snd ∧
          ∀ w, H.Adj (chainVert e₁ j₁) w → w ≠ d₁a.snd → w = d₁b.snd := by
        rw [hd₁b_eq]; exact stepDart_of_deg2 hMin (hcv_deg2 e₁ j₁)
      have hd₂a_fst : d₂a.fst = chainVert e₁ j₁ := hv.symm
      have hd₂a_adj : H.Adj (chainVert e₁ j₁) d₂a.snd := hd₂a_fst ▸ d₂a.adj
      have hhit_back : ∀ (e : Fin m) (j : Fin (kLen e)),
          (∀ t < j.val, ¬3 ≤
              H.degree (iterDart hMin t (iterDart hMin j.val (rep e).val).symm).snd) ∧
          3 ≤ H.degree (iterDart hMin j.val (iterDart hMin j.val (rep e).val).symm).snd := by
        intro e j
        refine ⟨fun t ht ↦ ?_, by rw [hcv_back e j]; exact (rep e).property⟩
        have hstep_rev : ∀ s ≤ j.val,
            iterDart hMin s (iterDart hMin j.val (rep e).val).symm =
              (iterDart hMin (j.val - s) (rep e).val).symm := by
          intro s hs
          induction s with
          | zero => simp [iterDart]
          | succ s ih =>
            have hst : iterDart hMin (j.val - s) (rep e).val =
                stepDart hMin (iterDart hMin (j.val - (s + 1)) (rep e).val) := by
              rw [show j.val - s = (j.val - (s + 1)) + 1 by omega, iterDart_succ]
            rw [iterDart_succ, ih (by omega), hst,
              stepDart_symm_stepDart hMin
                ((chainSteps_spec hMin (rep e).val (rep e).property).2 _
                  (by have := j.isLt; dsimp only [kLen] at this; omega))]
        rw [hstep_rev t (le_of_lt ht)]
        have hst : iterDart hMin (j.val - t) (rep e).val =
            stepDart hMin (iterDart hMin (j.val - t - 1) (rep e).val) := by
          have heq' : j.val - t = (j.val - t - 1) + 1 := by omega
          conv_lhs => rw [heq']
          exact iterDart_succ hMin (j.val - t - 1) (rep e).val
        change ¬3 ≤ H.degree (iterDart hMin (j.val - t) (rep e).val).fst
        have hlt_k : j.val - t - 1 < chainSteps hMin (rep e).val (rep e).property := by
          have := j.isLt; dsimp only [kLen] at this; omega
        have h2 := (chainSteps_spec hMin (rep e).val (rep e).property).2 (j.val - t - 1) hlt_k
        rw [hst, (stepDart_of_deg2 hMin h2).1]
        exact h2
      by_cases hsame : d₂a.snd = d₁a.snd
      · have hd_eq : d₂a = d₁a := Dart.ext _ _ (Prod.ext hd₂a_fst hsame)
        have hj_eq : j₁.val = j₂.val := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have h3 : 3 ≤ H.degree (iterDart hMin j₁.val d₁a).snd := (hhit_back e₁ j₁).2
            rw [← hd_eq] at h3
            exact (hhit_back e₂ j₂).1 j₁.val hlt h3
          · have h3 : 3 ≤ H.degree (iterDart hMin j₂.val d₂a).snd := (hhit_back e₂ j₂).2
            rw [hd_eq] at h3
            exact (hhit_back e₁ j₁).1 j₂.val hgt h3
        have hrep_eq : (rep e₁).val = (rep e₂).val := by
          have hs : (rep e₁).val.symm = (rep e₂).val.symm := by
            rw [← hcv_back e₁ j₁, ← hcv_back e₂ j₂]
            change iterDart hMin j₁.val d₁a = iterDart hMin j₂.val d₂a
            rw [hj_eq, hd_eq]
          exact (Dart.symm_symm _).symm.trans ((congrArg Dart.symm hs).trans (Dart.symm_symm _))
        have he : e₁ = e₂ := hrep_inj (Subtype.ext hrep_eq)
        subst he
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hj_eq)))
      · exfalso
        have hsnd : d₂a.snd = d₁b.snd := hstep_d₁.2.2 d₂a.snd hd₂a_adj hsame
        have hd_eq : d₂a = d₁b := Dart.ext _ _ (Prod.ext (hd₂a_fst.trans hstep_d₁.1.symm) hsnd)
        have hfwd : ∀ t, iterDart hMin t d₁b = iterDart hMin (t + (j₁.val + 1)) (rep e₁).val := by
          intro t; dsimp only [d₁b, iterDart]; rw [← Function.iterate_add_apply]
        have hrem_lt : ∀ t < kLen e₁ - 1 - j₁.val, ¬3 ≤ H.degree (iterDart hMin t d₁b).snd := by
          intro t ht; rw [hfwd t]
          exact (chainSteps_spec hMin (rep e₁).val (rep e₁).property).2 _
            (by have := j₁.isLt; dsimp only [kLen] at ht this; omega)
        have hrem_hit : 3 ≤ H.degree (iterDart hMin (kLen e₁ - 1 - j₁.val) d₁b).snd := by
          rw [hfwd, show kLen e₁ - 1 - j₁.val + (j₁.val + 1) = kLen e₁ by omega]
          exact (chainSteps_spec hMin (rep e₁).val (rep e₁).property).1
        have hj₂_eq : j₂.val = kLen e₁ - 1 - j₁.val := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have h3 : 3 ≤ H.degree (iterDart hMin j₂.val d₂a).snd := (hhit_back e₂ j₂).2
            rw [hd_eq] at h3
            exact hrem_lt j₂.val hlt h3
          · rw [← hd_eq] at hrem_hit
            exact (hhit_back e₂ j₂).1 (kLen e₁ - 1 - j₁.val) hgt hrem_hit
        have hmate : rep e₂ = mateDart hMin (rep e₁) := by
          apply Subtype.ext
          have hs : (rep e₂).val.symm = (mateDart hMin (rep e₁)).val.symm := by
            rw [← hcv_back e₂ j₂]
            change iterDart hMin j₂.val d₂a = (iterDart hMin (kLen e₁) (rep e₁).val).symm.symm
            rw [Dart.symm_symm, hj₂_eq, hd_eq, hfwd,
              show kLen e₁ - 1 - j₁.val + (j₁.val + 1) = kLen e₁ by omega]
          exact (Dart.symm_symm _).symm.trans ((congrArg Dart.symm hs).trans (Dart.symm_symm _))
        exact hrep_ne_mate e₂ e₁ hmate
  have hφ_surj : Function.Surjective φ := by
    intro v
    by_cases hv3 : 3 ≤ H.degree v
    · exact ⟨Sum.inl ⟨v, hv3⟩, rfl⟩
    · obtain ⟨b₀, hb₀⟩ := hBranch
      obtain ⟨p, hp⟩ := (hConn b₀ v).exists_isPath
      have hS_ne : (Finset.filter (fun k : Fin (p.length + 1) ↦ 3 ≤ H.degree (p.getVert k.val))
          Finset.univ).Nonempty :=
        ⟨⟨0, Nat.zero_lt_succ _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Walk.getVert_zero]; exact hb₀⟩⟩
      let kMax : Fin (p.length + 1) :=
        (Finset.filter (fun k : Fin (p.length + 1) ↦ 3 ≤ H.degree (p.getVert k.val))
          Finset.univ).max' hS_ne
      have hkMax_deg : 3 ≤ H.degree (p.getVert kMax.val) :=
        (Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)).2
      have hkMax_lt : kMax.val < p.length := by
        by_contra hge
        have heq : kMax.val = p.length := by omega
        rw [heq, Walk.getVert_length] at hkMax_deg; exact hv3 hkMax_deg
      have hafter_deg2 : ∀ t, kMax.val < t → t ≤ p.length → ¬3 ≤ H.degree (p.getVert t) := by
        intro t ht hle h3
        have hmem : (⟨t, by omega⟩ : Fin (p.length + 1)) ∈
            Finset.filter (fun k : Fin (p.length + 1) ↦ 3 ≤ H.degree (p.getVert k.val))
              Finset.univ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
        have : t ≤ kMax.val := Finset.le_max' _ _ hmem
        omega
      let d₀ : DB := ⟨⟨(p.getVert kMax.val, p.getVert (kMax.val + 1)),
        p.adj_getVert_succ hkMax_lt⟩, hkMax_deg⟩
      have hwalk_eq : ∀ r, r < p.length - kMax.val →
          (iterDart hMin r d₀.val).fst = p.getVert (kMax.val + r) ∧
          (iterDart hMin r d₀.val).snd = p.getVert (kMax.val + r + 1) := by
        intro r
        induction r with
        | zero => intro _; exact ⟨rfl, rfl⟩
        | succ r ih =>
          intro hr; obtain ⟨ih1, ih2⟩ := ih (by omega)
          have hst : iterDart hMin (r + 1) d₀.val = stepDart hMin (iterDart hMin r d₀.val) :=
            iterDart_succ hMin r d₀.val
          have hdeg2 : ¬3 ≤ H.degree (iterDart hMin r d₀.val).snd := by
            rw [ih2]; exact hafter_deg2 (kMax.val + r + 1) (by omega) (by omega)
          obtain ⟨hfst, _, huniq⟩ := stepDart_of_deg2 hMin hdeg2
          refine ⟨by rw [hst, hfst, ih2, Nat.add_assoc], ?_⟩
          have hadj : H.Adj (iterDart hMin r d₀.val).snd (p.getVert (kMax.val + (r + 1) + 1)) := by
            rw [ih2, show kMax.val + (r + 1) + 1 = (kMax.val + r + 1) + 1 by omega]
            exact p.adj_getVert_succ (by omega)
          have hne : p.getVert (kMax.val + (r + 1) + 1) ≠ (iterDart hMin r d₀.val).fst := by
            rw [ih1]; intro heq
            have := hp.getVert_injOn (by omega : kMax.val + (r + 1) + 1 ≤ p.length)
              (by omega : kMax.val + r ≤ p.length) heq
            omega
          rw [hst]; exact (huniq _ hadj hne).symm
      let r₀ : ℕ := p.length - kMax.val - 1
      have hr₀_lt_k : r₀ < chainSteps hMin d₀.val d₀.property := by
        by_contra hge; push Not at hge
        have hspec := (chainSteps_spec hMin d₀.val d₀.property).1
        rw [(hwalk_eq (chainSteps hMin d₀.val d₀.property) (by omega)).2] at hspec
        exact hafter_deg2 _ (by omega) (by omega) hspec
      have hv_eq : (iterDart hMin r₀ d₀.val).snd = v := by
        rw [(hwalk_eq r₀ (by omega)).2, show kMax.val + r₀ + 1 = p.length by omega,
          Walk.getVert_length]
      rcases horbit d₀ with ⟨e, he⟩ | ⟨e, he⟩
      · refine ⟨Sum.inr ⟨e, ⟨r₀, by
          have : kLen e = chainSteps hMin d₀.val d₀.property := by dsimp only [kLen]; rw [he]
          dsimp only [len]; omega⟩⟩, ?_⟩
        change (iterDart hMin r₀ (rep e).val).snd = v
        rw [he]; exact hv_eq
      · have hk_eq : kLen e = chainSteps hMin d₀.val d₀.property := by
          rw [← he]; exact (mateDart_involutive hMin (rep e)).2.symm
        have hrev_r₀ : iterDart hMin r₀ d₀.val =
            (iterDart hMin (kLen e - r₀) (rep e).val).symm := by
          rw [← he]
          have hrev_j : ∀ j ≤ kLen e,
              iterDart hMin j (mateDart hMin (rep e)).val =
                (iterDart hMin (kLen e - j) (rep e).val).symm := by
            intro j hj
            induction j with
            | zero => simp [mateDart, kLen, iterDart]
            | succ j ih =>
              have hst : iterDart hMin (kLen e - j) (rep e).val =
                  stepDart hMin (iterDart hMin (kLen e - (j + 1)) (rep e).val) := by
                rw [show kLen e - j = (kLen e - (j + 1)) + 1 by omega, iterDart_succ]
              rw [iterDart_succ, ih (by omega), hst,
                stepDart_symm_stepDart hMin
                  ((chainSteps_spec hMin (rep e).val (rep e).property).2 _
                    (by dsimp only [kLen] at hj ⊢; omega))]
          exact hrev_j r₀ (by omega)
        refine ⟨Sum.inr ⟨e, ⟨kLen e - 1 - r₀, by dsimp only [len]; omega⟩⟩, ?_⟩
        change (iterDart hMin (kLen e - 1 - r₀) (rep e).val).snd = v
        have hst : iterDart hMin (kLen e - r₀) (rep e).val =
            stepDart hMin (iterDart hMin (kLen e - 1 - r₀) (rep e).val) := by
          rw [show kLen e - r₀ = (kLen e - 1 - r₀) + 1 by omega, iterDart_succ]
        have hlt_e : kLen e - 1 - r₀ < chainSteps hMin (rep e).val (rep e).property := by
          change kLen e - 1 - r₀ < kLen e; omega
        have hfst := (stepDart_of_deg2 hMin
          ((chainSteps_spec hMin (rep e).val (rep e).property).2 (kLen e - 1 - r₀) hlt_e)).1
        rw [← hv_eq, hrev_r₀, hst]; exact hfst.symm
  have hφ_map : ∀ {x y}, (chainGraph src dst len).Adj x y → H.Adj (φ x) (φ y) := by
    rintro (u | ⟨e₁, i₁⟩) (v | ⟨e₂, i₂⟩) hadj
    · obtain ⟨_, e, hl1, hsym⟩ := hadj
      have hk0 : kLen e = 0 := by dsimp only [len] at hl1; omega
      have hsd : (dst e).val = (rep e).val.snd := by
        change (iterDart hMin (kLen e) (rep e).val).snd = _; rw [hk0]; rfl
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · have hu : u.val = (rep e).val.fst := (congrArg Subtype.val hs).symm
        have hv : v.val = (rep e).val.snd := (congrArg Subtype.val hd).symm.trans hsd
        change H.Adj u.val v.val; rw [hu, hv]; exact (rep e).val.adj
      · have hv : v.val = (rep e).val.fst := (congrArg Subtype.val hs).symm
        have hu : u.val = (rep e).val.snd := (congrArg Subtype.val hd).symm.trans hsd
        change H.Adj u.val v.val; rw [hu, hv]; exact (rep e).val.adj.symm
    · set j₂ : Fin (kLen e₂) := Fin.cast (by dsimp only [len]; omega) i₂
      rcases hadj with ⟨rfl, hi0⟩ | ⟨rfl, hi1⟩
      · have hj0 : j₂.val = 0 := hi0
        have hadj' := (iterDart hMin j₂.val (rep e₂).val).adj
        rw [hcv_prev e₂ j₂, dite_eq_left hj0] at hadj'
        exact hadj'
      · have hj1 : j₂.val + 1 = kLen e₂ := by
          have hi1' : i₂.val + 1 = len e₂ - 1 := hi1
          have hjval : j₂.val = i₂.val := rfl
          dsimp only [len] at hi1'; omega
        have hadj' := (iterDart hMin (j₂.val + 1) (rep e₂).val).adj
        have hst : iterDart hMin (j₂.val + 1) (rep e₂).val =
            stepDart hMin (iterDart hMin j₂.val (rep e₂).val) :=
          iterDart_succ hMin j₂.val (rep e₂).val
        have hfst : (iterDart hMin (j₂.val + 1) (rep e₂).val).fst = chainVert e₂ j₂ := by
          rw [hst]; exact (stepDart_of_deg2 hMin (hcv_deg2 e₂ j₂)).1
        rw [hfst, hcv_next e₂ j₂, dite_eq_left hj1] at hadj'
        exact hadj'.symm
    · set j₁ : Fin (kLen e₁) := Fin.cast (by dsimp only [len]; omega) i₁
      rcases hadj with ⟨rfl, hi0⟩ | ⟨rfl, hi1⟩
      · have hj0 : j₁.val = 0 := hi0
        have hadj' := (iterDart hMin j₁.val (rep e₁).val).adj
        rw [hcv_prev e₁ j₁, dite_eq_left hj0] at hadj'
        exact hadj'.symm
      · have hj1 : j₁.val + 1 = kLen e₁ := by
          have hi1' : i₁.val + 1 = len e₁ - 1 := hi1
          have hjval : j₁.val = i₁.val := rfl
          dsimp only [len] at hi1'; omega
        have hadj' := (iterDart hMin (j₁.val + 1) (rep e₁).val).adj
        have hst : iterDart hMin (j₁.val + 1) (rep e₁).val =
            stepDart hMin (iterDart hMin j₁.val (rep e₁).val) :=
          iterDart_succ hMin j₁.val (rep e₁).val
        have hfst : (iterDart hMin (j₁.val + 1) (rep e₁).val).fst = chainVert e₁ j₁ := by
          rw [hst]; exact (stepDart_of_deg2 hMin (hcv_deg2 e₁ j₁)).1
        rw [hfst, hcv_next e₁ j₁, dite_eq_left hj1] at hadj'
        exact hadj'
    · obtain ⟨rfl, hij | hij⟩ := hadj
      · set j₁ : Fin (kLen e₁) := Fin.cast (by dsimp only [len]; omega) i₁
        set j₂ : Fin (kLen e₁) := Fin.cast (by dsimp only [len]; omega) i₂
        have hj1 : j₁.val + 1 = j₂.val := hij
        have hadj' := (iterDart hMin j₂.val (rep e₁).val).adj
        rw [hcv_prev e₁ j₂, dite_eq_right (by omega)] at hadj'
        have hidx : (⟨j₂.val - 1, by omega⟩ : Fin (kLen e₁)) = j₁ := Fin.ext (by dsimp only; omega)
        rw [hidx] at hadj'; exact hadj'
      · set j₁ : Fin (kLen e₁) := Fin.cast (by dsimp only [len]; omega) i₁
        set j₂ : Fin (kLen e₁) := Fin.cast (by dsimp only [len]; omega) i₂
        have hj2 : j₂.val + 1 = j₁.val := hij
        have hadj' := (iterDart hMin j₁.val (rep e₁).val).adj
        rw [hcv_prev e₁ j₁, dite_eq_right (by omega)] at hadj'
        have hidx : (⟨j₁.val - 1, by omega⟩ : Fin (kLen e₁)) = j₂ := Fin.ext (by dsimp only; omega)
        rw [hidx] at hadj'; exact hadj'.symm
  let eqv : (B ⊕ Σ e : Fin m, Fin (len e - 1)) ≃ V := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hdeg_φ : ∀ x, (chainGraph src dst len).degree x = H.degree (φ x) := by
    rintro (b | ⟨e, i⟩)
    · rw [degree_chainGraph_inl hValid b, hdeg_eq b]
    · rw [degree_chainGraph_inr hValid e i]
      have hge := hMin (chainVert e (Fin.cast (by dsimp only [len]; omega) i))
      have hlt := hcv_deg2 e (Fin.cast (by dsimp only [len]; omega) i)
      change 2 = H.degree (chainVert e (Fin.cast (by dsimp only [len]; omega) i))
      omega
  have hφ_iff : ∀ x y, (chainGraph src dst len).Adj x y ↔ H.Adj (φ x) (φ y) := by
    intro x y
    refine ⟨fun h ↦ hφ_map h, fun h ↦ ?_⟩
    let img := ((chainGraph src dst len).neighborFinset x).map ⟨φ, hφ_inj⟩
    have hsub : img ⊆ H.neighborFinset (φ x) := by
      intro w hw
      simp only [img, Finset.mem_map, mem_neighborFinset, Function.Embedding.coeFn_mk] at hw
      obtain ⟨z, hxz, rfl⟩ := hw
      exact (mem_neighborFinset H (φ x) (φ z)).mpr (hφ_map hxz)
    have heq_set : img = H.neighborFinset (φ x) := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hdeg_φ x])
    have hmem : φ y ∈ img := by rw [heq_set, mem_neighborFinset]; exact h
    simp only [img, Finset.mem_map, mem_neighborFinset, Function.Embedding.coeFn_mk] at hmem
    obtain ⟨z, hxz, hzy⟩ := hmem
    exact (hφ_inj hzy) ▸ hxz
  let iso : chainGraph src dst len ≃g H :=
    { eqv with map_rel_iff' := fun {x y} ↦ (hφ_iff x y).symm }
  exact ⟨m, src, dst, len, hValid, hdeg_eq, iso.connected_iff.mpr hConn, ⟨iso.symm⟩⟩

end ChainDecomposition

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Chain lengths `1`, `2`, `3` for the concrete theta-graph witness on `Fin 3`. -/
def thetaChainLen : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3

/-- The theta-graph subdivision on `2` branch vertices joined by `3` chains of lengths `1`, `2`,
and `3` satisfies `IsSimpleSubdivision`. -/
theorem thetaChainGraph_isSimpleSubdivision :
    IsSimpleSubdivision (fun _ : Fin 3 ↦ (0 : Fin 2)) (fun _ ↦ 1) thetaChainLen := by
  rw [isSimpleSubdivision_iff]
  refine ⟨fun e ↦ by fin_cases e <;> decide,
    fun e h ↦ by fin_cases e <;> exact absurd h (by decide),
    fun e₁ e₂ hne h1 h2 _ ↦ ?_⟩
  fin_cases e₁ <;> fin_cases e₂ <;> simp_all [thetaChainLen]

/-- A theta graph on `2` branch vertices joined by `3` internally disjoint chains of lengths
`1`, `2`, and `3` forms a valid connected simple subdivided multigraph with `5` vertices and
`6` edges, where each branch vertex has degree `3`. -/
theorem thetaChainGraph_witness :
    let src : Fin 3 → Fin 2 := fun _ ↦ 0
    let dst : Fin 3 → Fin 2 := fun _ ↦ 1
    IsSimpleSubdivision src dst thetaChainLen ∧
      (chainGraph src dst thetaChainLen).Connected ∧
      (chainGraph src dst thetaChainLen).edgeFinset.card = 6 ∧
      (∀ b : Fin 2, (chainGraph src dst thetaChainLen).degree (Sum.inl b) = 3) ∧
      (chainWalk thetaChainGraph_isSimpleSubdivision (2 : Fin 3)).IsInternalPath := by
  intro src dst
  have hValid : IsSimpleSubdivision src dst thetaChainLen := thetaChainGraph_isSimpleSubdivision
  have hConn : (chainGraph src dst thetaChainLen).Connected := by
    rw [connected_chainGraph_iff hValid]
    intro u v
    fin_cases u <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.refl
  have hEdges : (chainGraph src dst thetaChainLen).edgeFinset.card = 6 := by
    rw [card_edgeFinset_chainGraph hValid]; decide
  have hDeg : ∀ b : Fin 2, (chainGraph src dst thetaChainLen).degree (Sum.inl b) = 3 := by
    intro b; rw [degree_chainGraph_inl hValid b]; fin_cases b <;> decide
  exact ⟨hValid, hConn, hEdges, hDeg,
    chainWalk_isInternalPath hValid 2 (by decide) (by rw [hDeg]) (by rw [hDeg])⟩

/-- Negative witness: a loop chain of length `2` fails `IsSimpleSubdivision`. -/
theorem not_isSimpleSubdivision_loop_len_two :
    ¬IsSimpleSubdivision (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ ↦ 0) (fun _ ↦ 2) := by
  rw [isSimpleSubdivision_iff]
  intro h
  have := h.2.1 0 rfl
  omega

end Witnesses

end SimpleGraph
