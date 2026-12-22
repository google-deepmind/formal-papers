/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedMatching.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Spider Reductions for Weighted Perfect Matchings

This module develops local spider replacements for weighted perfect matching generating functions:

* `WeightedGraph.EdgeWeight.oppFin4`, `WeightedGraph.EdgeWeight.tetraSpiderReplace`,
  `WeightedGraph.EdgeWeight.tetraWeight`,
  `WeightedGraph.EdgeWeight.tetrahedralSpider_matchingGenFun`,
  `WeightedGraph.EdgeWeight.tetrahedralSpider_matchingGenFun_inv`,
  `WeightedGraph.EdgeWeight.tetrahedralSpider_matchingGenFun_six`, and
  `WeightedGraph.EdgeWeight.tetrahedralSpider_matchingGenFun_six_inv`: the tetrahedral spider
  lemma, replacing a weighted `K_4` attached by unit-weight matching edges to four outer
  vertices with a reweighted `K_4` on the outer vertices.
* `WeightedGraph.EdgeWeight.triangleSpiderReplace`,
  `WeightedGraph.EdgeWeight.triangleSpider_matchingGenFun`, and
  `WeightedGraph.EdgeWeight.triangleSpider_matchingGenFun_inv`: the triangle-with-midpoint
  spider reduction, replacing a unit-weight triangle with central midpoint attached to three
  outer vertices by a triangle of weight `1 / 3` on the outer vertices.

## References

* M. Ciucu, *Enumeration of perfect matchings in graphs with reflective symmetry*,
  J. Combin. Theory Ser. A 77 (1997), 67–97.
* J. Propp, *Enumeration of matchings: problems and progress*, New Perspectives in Algebraic
  Combinatorics, MSRI Publ. 38 (1999), 255–291.
* J. Propp, *Generalized domino-shuffling*, Theoret. Comput. Sci. 303 (2003), 267–301.
* Aidan Dunkelberg, *One and Seven-Eighths Divisibility Problems of Propp*, arXiv:2609.38493
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace WeightedGraph

namespace EdgeWeight

/-! ### 1. Tetrahedral Spider Lemma -/

section TetrahedralSpider

/-- Opposite unordered pair in `Fin 4` for the tetrahedral spider replacement: maps
`(0, 1) ↔ (2, 3)`, `(0, 2) ↔ (1, 3)`, `(0, 3) ↔ (1, 2)`, and diagonal pairs to `(0, 0)`. -/
def oppFin4 : Fin 4 → Fin 4 → Fin 4 × Fin 4
  | 0, 1 | 1, 0 => (2, 3) | 2, 3 | 3, 2 => (0, 1)
  | 0, 2 | 2, 0 => (1, 3) | 1, 3 | 3, 1 => (0, 2)
  | 0, 3 | 3, 0 => (1, 2) | 1, 2 | 2, 1 => (0, 3)
  | _, _ => (0, 0)

theorem oppFin4_symm (i j : Fin 4) : oppFin4 i j = oppFin4 j i := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem oppFin4_self (i : Fin 4) : oppFin4 i i = (0, 0) := by
  fin_cases i <;> rfl

@[simp] theorem oppFin4_fst_eq_snd_iff (i j : Fin 4) :
    (oppFin4 i j).1 = (oppFin4 i j).2 ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Tetrahedral spider replacement on `Fin 4 ⊕ W` (`N ⊕ W`): keeps `N ↔ W` and `W ↔ W`
weights from `w : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R` identical and adds
`wK.weight (oppFin4 i j).1 (oppFin4 i j).2 / Δ` to the existing weight `w.weight (.inr (.inl i))
(.inr (.inl j))` between `i, j : Fin 4` in `N`. -/
def tetraSpiderReplace {W R : Type*} [Field R] (wK : EdgeWeight (Fin 4) R) (Δ : R)
    (w : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R) : EdgeWeight (Fin 4 ⊕ W) R where
  weight
    | .inl i, .inl j =>
        w.weight (.inr (.inl i)) (.inr (.inl j)) +
          wK.weight (oppFin4 i j).1 (oppFin4 i j).2 / Δ
    | .inl i, .inr x => w.weight (.inr (.inl i)) (.inr (.inr x))
    | .inr x, .inl i => w.weight (.inr (.inr x)) (.inr (.inl i))
    | .inr x, .inr y => w.weight (.inr (.inr x)) (.inr (.inr y))
  symm u v := by
    rcases u with i | x <;> rcases v with j | y
    · dsimp only; rw [w.weight_symm, oppFin4_symm]
    · exact w.weight_symm (.inr (.inl i)) (.inr (.inr y))
    · exact w.weight_symm (.inr (.inr x)) (.inr (.inl j))
    · exact w.weight_symm (.inr (.inr x)) (.inr (.inr y))
  diag u := by
    rcases u with i | x
    · dsimp only; rw [w.diag, oppFin4_self, wK.weight_diag, zero_div, add_zero]
    · exact w.diag (.inr (.inr x))

@[simp] theorem tetraSpiderReplace_weight_inl_inl {W R : Type*} [Field R]
    (wK : EdgeWeight (Fin 4) R) (Δ : R) (w : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R) (i j : Fin 4) :
    (tetraSpiderReplace wK Δ w).weight (.inl i) (.inl j) =
      w.weight (.inr (.inl i)) (.inr (.inl j)) +
        wK.weight (oppFin4 i j).1 (oppFin4 i j).2 / Δ := rfl

@[simp] theorem tetraSpiderReplace_weight_inl_inr {W R : Type*} [Field R]
    (wK : EdgeWeight (Fin 4) R) (Δ : R) (w : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R)
    (i : Fin 4) (x : W) :
    (tetraSpiderReplace wK Δ w).weight (.inl i) (.inr x) =
      w.weight (.inr (.inl i)) (.inr (.inr x)) := rfl

@[simp] theorem tetraSpiderReplace_weight_inr_inl {W R : Type*} [Field R]
    (wK : EdgeWeight (Fin 4) R) (Δ : R) (w : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R)
    (x : W) (i : Fin 4) :
    (tetraSpiderReplace wK Δ w).weight (.inr x) (.inl i) =
      w.weight (.inr (.inr x)) (.inr (.inl i)) := rfl

@[simp] theorem tetraSpiderReplace_weight_inr_inr {W R : Type*} [Field R]
    (wK : EdgeWeight (Fin 4) R) (Δ : R) (w : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R) (x y : W) :
    (tetraSpiderReplace wK Δ w).weight (.inr x) (.inr y) =
      w.weight (.inr (.inr x)) (.inr (.inr y)) := rfl

/-- Explicit `EdgeWeight (Fin 4) R` built from the six edge weights `(a, b, c, d, e, f)` on
`{0, 1, 2, 3}`, assigning `a` to `(0, 1)`, `c` to `(2, 3)`, `b` to `(0, 2)`, `d` to `(1, 3)`,
`e` to `(0, 3)`, and `f` to `(1, 2)`. -/
def tetraWeight {R : Type*} [CommSemiring R] (a b c d e f : R) : EdgeWeight (Fin 4) R where
  weight
    | 0, 1 | 1, 0 => a | 2, 3 | 3, 2 => c | 0, 2 | 2, 0 => b
    | 1, 3 | 3, 1 => d | 0, 3 | 3, 0 => e | 1, 2 | 2, 1 => f | _, _ => 0
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  diag i := by fin_cases i <;> rfl

@[simp] theorem tetraWeight_01 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    (tetraWeight a b c d e f).weight 0 1 = a := rfl

@[simp] theorem tetraWeight_23 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    (tetraWeight a b c d e f).weight 2 3 = c := rfl

@[simp] theorem tetraWeight_02 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    (tetraWeight a b c d e f).weight 0 2 = b := rfl

@[simp] theorem tetraWeight_13 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    (tetraWeight a b c d e f).weight 1 3 = d := rfl

@[simp] theorem tetraWeight_03 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    (tetraWeight a b c d e f).weight 0 3 = e := rfl

@[simp] theorem tetraWeight_12 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    (tetraWeight a b c d e f).weight 1 2 = f := rfl

@[simp] theorem tetraWeight_const {R : Type*} [CommSemiring R] (a : R) (i j : Fin 4) :
    (tetraWeight a a a a a a).weight i j = if i = j then 0 else a := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma dite_eq_left_of {P : Prop} [Decidable P] {α : Sort*}
    {t : P → α} {e : ¬P → α} (h : P) : dite P t e = t h := by split_ifs; rfl

private lemma dite_eq_right_of {P : Prop} [Decidable P] {α : Sort*}
    {t : P → α} {e : ¬P → α} (h : ¬P) : dite P t e = e h := by split_ifs; rfl

private lemma ite_eq_ite_of_iff {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (a b : α) : (if P then a else b) = if Q then a else b := by
  split_ifs with hP hQ hQ
  · rfl
  · exact False.elim (hQ (h.mp hP))
  · exact False.elim (hP (h.mpr hQ))
  · rfl

private lemma edgeFinset_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (μ : TauCeti.PerfectMatching V) :
    (TauCeti.PerfectMatching.congr e μ).edgeFinset = μ.edgeFinset.map e.toEmbedding.sym2Map := by
  ext x; induction x using Sym2.ind with | _ u v =>
  simp only [TauCeti.PerfectMatching.mem_edgeFinset_iff, Finset.mem_map,
    Function.Embedding.sym2Map_apply, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨s(e.symm y, μ.val (e.symm y)), ⟨e.symm y, rfl⟩,
      by simpa [TauCeti.PerfectMatching.congr_val_apply] using hy⟩
  · rintro ⟨z, ⟨x, rfl⟩, hz⟩
    exact ⟨e x, by simpa [TauCeti.PerfectMatching.congr_val_apply_apply] using hz⟩

private lemma matchingWeight_congr {V W R : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [CommSemiring R]
    (e : V ≃ W) (w : EdgeWeight W R) (μ : TauCeti.PerfectMatching V) :
    w.matchingWeight (TauCeti.PerfectMatching.congr e μ) = (w.comap e).matchingWeight μ := by
  rw [matchingWeight_def, matchingWeight_def, edgeFinset_congr, Finset.prod_map]
  refine Finset.prod_congr rfl fun x _ ↦ ?_; induction x using Sym2.ind with | _ a b => simp

private lemma matchingWeight_sum_general {A B R : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [CommSemiring R]
    (w : EdgeWeight (A ⊕ B) R) (μ₁ : TauCeti.PerfectMatching A) (μ₂ : TauCeti.PerfectMatching B) :
    w.matchingWeight (TauCeti.PerfectMatching.sum μ₁ μ₂) =
      w.restrictInl.matchingWeight μ₁ * w.restrictInr.matchingWeight μ₂ := by
  have hdisj : Disjoint (μ₁.edgeFinset.map Function.Embedding.inl.sym2Map)
      (μ₂.edgeFinset.map Function.Embedding.inr.sym2Map) := by
    refine Finset.disjoint_left.mpr fun e h₁ h₂ ↦ ?_
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp h₁; obtain ⟨e₂, _, heq⟩ := Finset.mem_map.mp h₂
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ => simp at heq
  rw [matchingWeight_def, TauCeti.PerfectMatching.edgeFinset_sum,
    Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  simp_rw [Function.Embedding.sym2Map_apply, ← restrictInl_evalSym2, ← restrictInr_evalSym2,
    matchingWeight_def]

private def cutRestrictInr {A B : Type*} (μ : TauCeti.PerfectMatching (A ⊕ B))
    (h : ∀ b, (μ.val (.inr b)).isRight) : TauCeti.PerfectMatching B :=
  (μ.congr (Equiv.sumComm A B)).restrictInl fun a ↦ by
    simpa [Equiv.sumComm] using μ.isLeft_apply_inl h a

private theorem cutInr_restrictInr_val {A B : Type*} (μ : TauCeti.PerfectMatching (A ⊕ B))
    (h : ∀ b, (μ.val (.inr b)).isRight) (b : B) :
    Sum.inr ((cutRestrictInr μ h).val b) = μ.val (.inr b) := by
  have h1 : Sum.inl ((cutRestrictInr μ h).val b) = (μ.congr (Equiv.sumComm A B)).val (.inl b) :=
    (μ.congr (Equiv.sumComm A B)).inl_restrictInl_val
      (fun a ↦ by simpa [Equiv.sumComm] using μ.isLeft_apply_inl h a) b
  rw [TauCeti.PerfectMatching.congr_val_apply] at h1
  simpa [Equiv.sumComm] using congrArg (Equiv.sumComm B A) h1

private lemma isRight_inr_of_isLeft_inl {A B : Type*} (μ : TauCeti.PerfectMatching (A ⊕ B))
    (hA : ∀ a, (μ.val (.inl a)).isLeft) (b : B) : (μ.val (.inr b)).isRight := by
  rcases hx : μ.val (.inr b) with a | b'
  · have ha := hA a; rw [μ.apply_eq_of_apply_eq hx] at ha; simp at ha
  · rfl

private lemma congr_congr_symm {V W : Type*} (e : V ≃ W) (μ : TauCeti.PerfectMatching W) :
    (μ.congr e.symm).congr e = μ := Subtype.ext (Equiv.ext fun x ↦ by simp)

private lemma sum_restrictInl_cutRestrictInr {A B : Type*} (μ : TauCeti.PerfectMatching (A ⊕ B))
    (hB : ∀ b, (μ.val (.inr b)).isRight) :
    TauCeti.PerfectMatching.sum (μ.restrictInl hB) (cutRestrictInr μ hB) = μ := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  rcases x with a | b
  · rw [TauCeti.PerfectMatching.sum_val_inl]; exact μ.inl_restrictInl_val hB a
  · rw [TauCeti.PerfectMatching.sum_val_inr]; exact cutInr_restrictInr_val μ hB b

private lemma matchingGenFun_of_isEmpty {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] (w : EdgeWeight α R) (hEmpty : IsEmpty α) : w.matchingGenFun = 1 := by
  let μ₀ : TauCeti.PerfectMatching α := TauCeti.PerfectMatching.ofInvolutive
    (f := fun a ↦ hEmpty.elim a) (fun a ↦ hEmpty.elim a) (fun a ↦ hEmpty.elim a)
  have hedge : μ₀.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
    obtain ⟨a, _⟩ := (μ₀.mem_edgeFinset_iff e).mp he; exact hEmpty.elim a
  rw [matchingGenFun_def, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_univ μ₀, fun μ _ ↦ Subtype.ext (Equiv.ext fun a ↦ hEmpty.elim a)⟩,
    Finset.sum_singleton, matchingWeight_def, hedge, Finset.prod_empty]

private lemma matchingGenFun_of_card_two {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] (w : EdgeWeight α R) (a b : α) (hab : a ≠ b)
    (huniv : (Finset.univ : Finset α) = {a, b}) : w.matchingGenFun = w.weight a b := by
  let μ₀ : TauCeti.PerfectMatching α :=
    TauCeti.PerfectMatching.ofInvolutive (Equiv.swap_apply_self a b) fun x ↦ by
      rcases (by simpa [huniv] using Finset.mem_univ x : x = a ∨ x = b) with rfl | rfl
      · rw [Equiv.swap_apply_left]; exact hab.symm
      · rw [Equiv.swap_apply_right]; exact hab
  have hμ₀ : ∀ x, μ₀.val x = Equiv.swap a b x :=
    fun x ↦ TauCeti.PerfectMatching.ofInvolutive_apply _ _ x
  have huniq : ∀ μ : TauCeti.PerfectMatching α, μ = μ₀ := fun μ ↦ by
    have ha : μ.val a = b := (by simpa [huniv] using Finset.mem_univ (μ.val a) :
      μ.val a = a ∨ μ.val a = b).resolve_left (μ.apply_ne a)
    refine Subtype.ext (Equiv.ext fun x ↦ ?_)
    rcases (by simpa [huniv] using Finset.mem_univ x : x = a ∨ x = b) with rfl | rfl
    · simp [hμ₀, ha]
    · simp [hμ₀, μ.apply_eq_of_apply_eq ha]
  have hedge : μ₀.edgeFinset = {s(a, b)} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨(μ₀.mk_mem_edgeFinset_iff a b).mpr (by simp [hμ₀]), fun e he ↦ by
      obtain ⟨u, rfl⟩ := (μ₀.mem_edgeFinset_iff e).mp he
      rcases (by simpa [huniv] using Finset.mem_univ u : u = a ∨ u = b) with rfl | rfl <;>
        simp [hμ₀, Sym2.eq_swap]⟩
  rw [matchingGenFun_def, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ μ₀,
    fun μ _ ↦ huniq μ⟩, Finset.sum_singleton, matchingWeight_def, hedge, Finset.prod_singleton,
    evalSym2_mk]

private def fin4MatchFun : Fin 3 → Fin 4 → Fin 4
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 3 | 0, 3 => 2
  | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 0 | 1, 3 => 1
  | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => 0

private def fin4Match (k : Fin 3) : TauCeti.PerfectMatching (Fin 4) :=
  TauCeti.PerfectMatching.ofInvolutive (f := fin4MatchFun k)
    (fun x ↦ by fin_cases k <;> fin_cases x <;> rfl)
    (fun x ↦ by fin_cases k <;> fin_cases x <;> decide)

@[simp] private lemma fin4Match_val (k : Fin 3) (x : Fin 4) :
    (fin4Match k).val x = fin4MatchFun k x := TauCeti.PerfectMatching.ofInvolutive_apply _ _ x

private lemma fin4_val_ne {μ : TauCeti.PerfectMatching (Fin 4)} {a b c : Fin 4} {k : ℕ}
    (hab : a ≠ b) (hbc : μ.val b = c) (hk : c.val = k) : (μ.val a).val ≠ k := fun h ↦
  hab (μ.val.injective (Fin.ext (h.trans ((congrArg Fin.val hbc).trans hk).symm)))

private lemma perm_fin4_cases (μ : TauCeti.PerfectMatching (Fin 4)) :
    ∃ k : Fin 3, μ = fin4Match k := by
  have h0c : μ.val 0 = 1 ∨ μ.val 0 = 2 ∨ μ.val 0 = 3 := by
    have := (μ.val 0).isLt; have : (μ.val 0).val ≠ 0 := fun h ↦ μ.apply_ne 0 (Fin.ext h)
    rcases (by omega : (μ.val 0).val = 1 ∨ (μ.val 0).val = 2 ∨ (μ.val 0).val = 3) with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases h0c with h0 | h0 | h0
  · have h1 := μ.apply_eq_of_apply_eq h0
    have h2 : μ.val 2 = 3 := Fin.ext (by
      have := (μ.val 2).isLt; have : (μ.val 2).val ≠ 2 := fun h ↦ μ.apply_ne 2 (Fin.ext h)
      have := fin4_val_ne (by decide : (2 : Fin 4) ≠ 0) h0 rfl
      have := fin4_val_ne (by decide : (2 : Fin 4) ≠ 1) h1 rfl
      omega)
    have h3 := μ.apply_eq_of_apply_eq h2
    exact ⟨0, Subtype.ext (Equiv.ext fun x ↦ by
      fin_cases x <;> simp [fin4Match_val, fin4MatchFun, h0, h1, h2, h3])⟩
  · have h2 := μ.apply_eq_of_apply_eq h0
    have h1 : μ.val 1 = 3 := Fin.ext (by
      have := (μ.val 1).isLt; have : (μ.val 1).val ≠ 1 := fun h ↦ μ.apply_ne 1 (Fin.ext h)
      have := fin4_val_ne (by decide : (1 : Fin 4) ≠ 0) h0 rfl
      have := fin4_val_ne (by decide : (1 : Fin 4) ≠ 2) h2 rfl
      omega)
    have h3 := μ.apply_eq_of_apply_eq h1
    exact ⟨1, Subtype.ext (Equiv.ext fun x ↦ by
      fin_cases x <;> simp [fin4Match_val, fin4MatchFun, h0, h2, h1, h3])⟩
  · have h3 := μ.apply_eq_of_apply_eq h0
    have h1 : μ.val 1 = 2 := Fin.ext (by
      have := (μ.val 1).isLt; have : (μ.val 1).val ≠ 1 := fun h ↦ μ.apply_ne 1 (Fin.ext h)
      have := fin4_val_ne (by decide : (1 : Fin 4) ≠ 0) h0 rfl
      have := fin4_val_ne (by decide : (1 : Fin 4) ≠ 3) h3 rfl
      omega)
    have h2 := μ.apply_eq_of_apply_eq h1
    exact ⟨2, Subtype.ext (Equiv.ext fun x ↦ by
      fin_cases x <;> simp [fin4Match_val, fin4MatchFun, h0, h3, h1, h2])⟩

private lemma fin4Match_injective : Function.Injective fin4Match := by
  intro i j hij
  have h0 : (fin4Match i).val 0 = (fin4Match j).val 0 :=
    DFunLike.congr_fun (congrArg Subtype.val hij) 0
  fin_cases i <;> fin_cases j <;> simp only [fin4Match_val, fin4MatchFun] at h0 <;>
    first | rfl | cases h0

private lemma matchingGenFun_fin_four {R : Type*} [CommSemiring R] (w : EdgeWeight (Fin 4) R) :
    w.matchingGenFun =
      w.weight 0 1 * w.weight 2 3 + w.weight 0 2 * w.weight 1 3 + w.weight 0 3 * w.weight 1 2 := by
  rw [matchingGenFun_def, ← Fintype.sum_bijective fin4Match
    ⟨fin4Match_injective, fun μ ↦ (perm_fin4_cases μ).imp fun _ h ↦ h.symm⟩ _ _ (fun _ ↦ rfl),
    Fin.sum_univ_three]
  have hedge : ∀ k : Fin 3, (fin4Match k).edgeFinset =
      {s(0, fin4MatchFun k 0),
       s(if k = 0 then 2 else 1, fin4MatchFun k (if k = 0 then 2 else 1))} := by
    intro k; ext e; induction e using Sym2.ind with | _ u v =>
    rw [(fin4Match k).mk_mem_edgeFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    simp only [fin4Match_val]; fin_cases k <;> fin_cases u <;> fin_cases v <;> decide
  simp only [matchingWeight_def, hedge]
  rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  simp only [ite_true]
  rw [show (if (1 : Fin 3) = 0 then (2 : Fin 4) else 1) = 1 by decide,
    show (if (2 : Fin 3) = 0 then (2 : Fin 4) else 1) = 1 by decide]
  simp only [fin4MatchFun, evalSym2_mk, add_assoc]

private def restrictFin4Compl {R : Type*} [CommSemiring R]
    (w : EdgeWeight (Fin 4) R) (S : Finset (Fin 4)) : EdgeWeight {i : Fin 4 // i ∉ S} R where
  weight u v := w.weight u.val v.val
  symm u v := w.symm u.val v.val
  diag v := w.diag v.val

private def restrictFin4Mem {R : Type*} [CommSemiring R]
    (w : EdgeWeight (Fin 4) R) (S : Finset (Fin 4)) : EdgeWeight S R where
  weight u v := w.weight u.val v.val
  symm u v := w.symm u.val v.val
  diag v := w.diag v.val

private def spiderInnerWeight {R : Type*} [Field R] (wK : EdgeWeight (Fin 4) R) (Δ : R) :
    EdgeWeight (Fin 4) R where
  weight i j := wK.weight (oppFin4 i j).1 (oppFin4 i j).2 / Δ
  symm i j := by rw [oppFin4_symm]
  diag i := by rw [oppFin4_self, wK.weight_diag, zero_div]

private lemma spider_inner_balance_pair {R : Type*} [Field R] (wK : EdgeWeight (Fin 4) R)
    (Δ : R) (hΔ : Δ ≠ 0) (S : Finset (Fin 4)) (a b c d : Fin 4) (hS : S = {a, b})
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hopp : oppFin4 a b = (c, d)) :
    (restrictFin4Compl wK S).matchingGenFun =
      Δ * (restrictFin4Mem (spiderInnerWeight wK Δ) S).matchingGenFun := by
  subst hS
  have ha : a ∈ ({a, b} : Finset (Fin 4)) := by simp
  have hb : b ∈ ({a, b} : Finset (Fin 4)) := by simp
  have hc : c ∉ ({a, b} : Finset (Fin 4)) := by simp [hac.symm, hbc.symm]
  have hd : d ∉ ({a, b} : Finset (Fin 4)) := by simp [had.symm, hbd.symm]
  have hS : (Finset.univ : Finset ({a, b} : Finset (Fin 4))) = {⟨a, ha⟩, ⟨b, hb⟩} := by
    ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq, true_iff] at hx ⊢; exact hx
  have hSc : (Finset.univ : Finset {i : Fin 4 // i ∉ ({a, b} : Finset (Fin 4))}) =
      {⟨c, hc⟩, ⟨d, hd⟩} := by
    ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or,
      Subtype.mk.injEq, true_iff, Fin.ext_iff] at hx ⊢
    have := x.isLt; have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
    have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hcd
    have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne had
    have := Fin.val_ne_of_ne hbc; have := Fin.val_ne_of_ne hbd; omega
  rw [matchingGenFun_of_card_two (restrictFin4Compl wK {a, b}) ⟨c, hc⟩ ⟨d, hd⟩
      (fun h ↦ hcd (congrArg Subtype.val h)) hSc,
    matchingGenFun_of_card_two (restrictFin4Mem (spiderInnerWeight wK Δ) {a, b})
      ⟨a, ha⟩ ⟨b, hb⟩ (fun h ↦ hab (congrArg Subtype.val h)) hS]
  simp only [restrictFin4Compl, restrictFin4Mem, spiderInnerWeight, hopp]
  exact (mul_div_cancel₀ _ hΔ).symm

private lemma spider_inner_odd {R : Type*} [Field R] (wK : EdgeWeight (Fin 4) R)
    (Δ : R) {S T : Finset (Fin 4)} (hST : S = T) (hOdd : Odd #T) :
    (restrictFin4Compl wK S).matchingGenFun =
      Δ * (restrictFin4Mem (spiderInnerWeight wK Δ) S).matchingGenFun := by
  subst hST
  have hcard : Fintype.card S = #S := Fintype.card_coe S
  obtain ⟨k, hk⟩ := hOdd
  have hle : #S ≤ 4 := S.card_le_univ
  have h1 : Odd (Fintype.card {i : Fin 4 // i ∉ S}) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]; exact ⟨1 - k, by omega⟩
  rw [matchingGenFun_eq_zero_of_odd _ h1, matchingGenFun_eq_zero_of_odd _ ⟨k, by omega⟩, mul_zero]

private lemma spider_inner_balance {R : Type*} [Field R] (wK : EdgeWeight (Fin 4) R)
    (Δ : R) (hΔ_eq : Δ = wK.weight 0 1 * wK.weight 2 3 + wK.weight 0 2 * wK.weight 1 3 +
      wK.weight 0 3 * wK.weight 1 2) (hΔ : Δ ≠ 0) (S : Finset (Fin 4)) :
    (restrictFin4Compl wK S).matchingGenFun =
      Δ * (restrictFin4Mem (spiderInnerWeight wK Δ) S).matchingGenFun := by
  rcases h0 : decide ((0 : Fin 4) ∈ S) with _ | _ <;>
  rcases h1 : decide ((1 : Fin 4) ∈ S) with _ | _ <;>
  rcases h2 : decide ((2 : Fin 4) ∈ S) with _ | _ <;>
  rcases h3 : decide ((3 : Fin 4) ∈ S) with _ | _
  · have : S = ∅ := by ext x; fin_cases x <;> simp_all
    subst this
    rw [matchingGenFun_of_isEmpty (restrictFin4Mem (spiderInnerWeight wK Δ) ∅)
      ⟨fun x ↦ Finset.notMem_empty x.val x.property⟩, mul_one]
    let e0 : Fin 4 ≃ {i : Fin 4 // i ∉ (∅ : Finset (Fin 4))} :=
      ⟨fun i ↦ ⟨i, Finset.notMem_empty i⟩, fun x ↦ x.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hw : (restrictFin4Compl wK ∅).comap e0 = wK := by ext i j; rfl
    rw [← matchingGenFun_congr e0.symm, Equiv.symm_symm, hw, matchingGenFun_fin_four, hΔ_eq]
  · exact spider_inner_odd wK Δ (by ext x; fin_cases x <;> simp_all : S = {3}) (by decide)
  · exact spider_inner_odd wK Δ (by ext x; fin_cases x <;> simp_all : S = {2}) (by decide)
  · exact spider_inner_balance_pair wK Δ hΔ S 2 3 0 1 (by ext x; fin_cases x <;> simp_all)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  · exact spider_inner_odd wK Δ (by ext x; fin_cases x <;> simp_all : S = {1}) (by decide)
  · exact spider_inner_balance_pair wK Δ hΔ S 1 3 0 2 (by ext x; fin_cases x <;> simp_all)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  · exact spider_inner_balance_pair wK Δ hΔ S 1 2 0 3 (by ext x; fin_cases x <;> simp_all)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  · exact spider_inner_odd wK Δ (by ext x; fin_cases x <;> simp_all : S = {1, 2, 3}) (by decide)
  · exact spider_inner_odd wK Δ (by ext x; fin_cases x <;> simp_all : S = {0}) (by decide)
  · exact spider_inner_balance_pair wK Δ hΔ S 0 3 1 2 (by ext x; fin_cases x <;> simp_all)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  · exact spider_inner_balance_pair wK Δ hΔ S 0 2 1 3 (by ext x; fin_cases x <;> simp_all)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  · exact spider_inner_odd wK Δ (by ext x; fin_cases x <;> simp_all : S = {0, 2, 3}) (by decide)
  · exact spider_inner_balance_pair wK Δ hΔ S 0 1 2 3 (by ext x; fin_cases x <;> simp_all)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  · exact spider_inner_odd wK Δ (by ext x; fin_cases x <;> simp_all : S = {0, 1, 3}) (by decide)
  · exact spider_inner_odd wK Δ (by ext x; fin_cases x <;> simp_all : S = {0, 1, 2}) (by decide)
  · have : S = Finset.univ := by ext x; fin_cases x <;> simp_all
    subst this
    rw [matchingGenFun_of_isEmpty _ ⟨fun x ↦ x.property (Finset.mem_univ x.val)⟩]
    let e1 : Fin 4 ≃ (Finset.univ : Finset (Fin 4)) :=
      ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, fun x ↦ x.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hw : (restrictFin4Mem (spiderInnerWeight wK Δ) Finset.univ).comap e1 =
        spiderInnerWeight wK Δ := by ext i j; rfl
    rw [← matchingGenFun_congr e1.symm, Equiv.symm_symm, hw, matchingGenFun_fin_four]
    simp only [spiderInnerWeight, oppFin4]; field_simp; linear_combination hΔ_eq

private def outsideWeight {W R : Type*} [CommSemiring R]
    (w : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R) (S : Finset (Fin 4)) :
    EdgeWeight ({i : Fin 4 // i ∉ S} ⊕ W) R where
  weight
    | .inl i, .inl j => w.weight (.inr (.inl i.val)) (.inr (.inl j.val))
    | .inl i, .inr x => w.weight (.inr (.inl i.val)) (.inr (.inr x))
    | .inr x, .inl j => w.weight (.inr (.inr x)) (.inr (.inl j.val))
    | .inr x, .inr y => w.weight (.inr (.inr x)) (.inr (.inr y))
  symm u v := by rcases u with i | x <;> rcases v with j | y <;> exact w.weight_symm _ _
  diag u := by rcases u with i | x <;> exact w.diag _

private def rightSplitTo (S : Finset (Fin 4)) (W : Type*) :
    S ⊕ ({i : Fin 4 // i ∉ S} ⊕ W) → Fin 4 ⊕ W
  | .inl i => .inl i.val | .inr (.inl i) => .inl i.val | .inr (.inr y) => .inr y

private def rightSplitInv (S : Finset (Fin 4)) (W : Type*) :
    Fin 4 ⊕ W → S ⊕ ({i : Fin 4 // i ∉ S} ⊕ W)
  | .inl i => if hi : i ∈ S then .inl ⟨i, hi⟩ else .inr (.inl ⟨i, hi⟩)
  | .inr y => .inr (.inr y)

private def rightSplitEquiv (S : Finset (Fin 4)) (W : Type*) :
    S ⊕ ({i : Fin 4 // i ∉ S} ⊕ W) ≃ Fin 4 ⊕ W where
  toFun := rightSplitTo S W
  invFun := rightSplitInv S W
  left_inv x := by
    rcases x with ⟨i, hi⟩ | (⟨i, hi⟩ | y)
    · simp [rightSplitInv, rightSplitTo, hi]
    · simp [rightSplitInv, rightSplitTo, hi]
    · rfl
  right_inv x := by
    rcases x with i | y
    · by_cases hi : i ∈ S <;> simp [rightSplitInv, rightSplitTo, hi]
    · rfl

private lemma congr_symm_congr {V W : Type*} (e : V ≃ W) (μ : TauCeti.PerfectMatching V) :
    (μ.congr e).congr e.symm = μ := Subtype.ext (Equiv.ext fun x ↦ by simp)

private lemma sym2Map_trans {α β γ : Type*} (f : α ↪ β) (g : β ↪ γ) :
    f.sym2Map.trans g.sym2Map = (f.trans g).sym2Map := by
  ext e; induction e using Sym2.ind with | _ a b => rfl

private def IsInlEdge {W : Type*} (e : Sym2 (Fin 4 ⊕ W)) : Prop :=
  ∃ i j : Fin 4, e = s(.inl i, .inl j)

private def rightEmbS (S : Finset (Fin 4)) (W : Type*) : S ↪ Fin 4 ⊕ W :=
  Function.Embedding.inl.trans (rightSplitEquiv S W).toEmbedding

private def rightEmbOut (S : Finset (Fin 4)) (W : Type*) :
    ({i : Fin 4 // i ∉ S} ⊕ W) ↪ Fin 4 ⊕ W :=
  Function.Embedding.inr.trans (rightSplitEquiv S W).toEmbedding

@[simp] private lemma rightEmbS_apply (S : Finset (Fin 4)) (W : Type*) (i : S) :
    rightEmbS S W i = .inl i.val := rfl

private lemma rightEmbOut_apply (S : Finset (Fin 4)) (W : Type*)
    (x : {i : Fin 4 // i ∉ S} ⊕ W) :
    rightEmbOut S W x = rightSplitTo S W (.inr x) := rfl

private lemma sigmaPowerset_ext {α β : Type*} {f : α → Finset β}
    {a₁ a₂ : α} {s₁ : (f a₁).powerset} {s₂ : (f a₂).powerset}
    (ha : a₁ = a₂) (hs : s₁.val = s₂.val) :
    (⟨a₁, s₁⟩ : Σ a, (f a).powerset) = ⟨a₂, s₂⟩ := by
  subst ha; exact congrArg (Sigma.mk a₁) (Subtype.ext hs)

private def rightPairJoin {W : Type*} [Fintype W] [DecidableEq W]
    (p : Σ S : Finset (Fin 4),
      TauCeti.PerfectMatching S × TauCeti.PerfectMatching ({i : Fin 4 // i ∉ S} ⊕ W)) :
    {q : Σ μ' : TauCeti.PerfectMatching (Fin 4 ⊕ W), μ'.edgeFinset.powerset //
      ∀ e ∈ q.2.val, IsInlEdge e} :=
  let μ' := TauCeti.PerfectMatching.congr (rightSplitEquiv p.1 W)
    (TauCeti.PerfectMatching.sum p.2.1 p.2.2)
  let A := p.2.1.edgeFinset.map (rightEmbS p.1 W).sym2Map
  have hsub : A ⊆ μ'.edgeFinset := by
    intro e he
    dsimp only [μ']
    rw [edgeFinset_congr, TauCeti.PerfectMatching.edgeFinset_sum, Finset.map_union,
      Finset.map_map, sym2Map_trans]
    exact Finset.mem_union_left _ he
  ⟨⟨μ', ⟨A, Finset.mem_powerset.mpr hsub⟩⟩, fun e he ↦ by
    obtain ⟨e₀, _, rfl⟩ := Finset.mem_map.mp he
    induction e₀ using Sym2.ind with | _ a b =>
    exact ⟨a.val, b.val, rfl⟩⟩

private lemma rightPairJoin_bijective (W : Type*) [Fintype W] [DecidableEq W] :
    Function.Bijective (rightPairJoin (W := W)) := by
  classical
  constructor
  · rintro ⟨S₁, μ_S1, μ_out1⟩ ⟨S₂, μ_S2, μ_out2⟩ heq
    have hq := congrArg Subtype.val heq
    have hA : μ_S1.edgeFinset.map (rightEmbS S₁ W).sym2Map =
        μ_S2.edgeFinset.map (rightEmbS S₂ W).sym2Map :=
      congrArg (fun q : Σ μ' : TauCeti.PerfectMatching (Fin 4 ⊕ W),
        μ'.edgeFinset.powerset ↦ q.2.val) hq
    have hS : S₁ = S₂ := by
      ext i
      have hmem (S : Finset (Fin 4)) (μ_S : TauCeti.PerfectMatching S) :
          i ∈ S ↔ ∃ e ∈ μ_S.edgeFinset.map (rightEmbS S W).sym2Map, Sum.inl i ∈ e := by
        constructor
        · intro hi
          refine ⟨(rightEmbS S W).sym2Map s(⟨i, hi⟩, μ_S.val ⟨i, hi⟩), Finset.mem_map.mpr ?_,
            ?_⟩
          · exact ⟨s(⟨i, hi⟩, μ_S.val ⟨i, hi⟩), μ_S.self_mem_edgeFinset _, rfl⟩
          · simp
        · rintro ⟨e, he, hie⟩
          obtain ⟨e₀, _, rfl⟩ := Finset.mem_map.mp he
          induction e₀ using Sym2.ind with | _ a b =>
          simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, rightEmbS_apply,
            Sym2.mem_iff, Sum.inl.injEq] at hie
          rcases hie with rfl | rfl <;> exact Subtype.coe_prop _
      rw [hmem S₁ μ_S1, hA, ← hmem S₂ μ_S2]
    subst hS
    have hμ' : TauCeti.PerfectMatching.congr (rightSplitEquiv S₁ W) (μ_S1.sum μ_out1) =
        TauCeti.PerfectMatching.congr (rightSplitEquiv S₁ W) (μ_S2.sum μ_out2) := by
      simpa [rightPairJoin] using congrArg Sigma.fst hq
    have hsum : μ_S1.sum μ_out1 = μ_S2.sum μ_out2 := by
      have h := congrArg (fun ν ↦ ν.congr (rightSplitEquiv S₁ W).symm) hμ'
      simpa only [congr_symm_congr] using h
    refine congrArg (fun x : TauCeti.PerfectMatching S₁ ×
        TauCeti.PerfectMatching ({i : Fin 4 // i ∉ S₁} ⊕ W) ↦
      (⟨S₁, x⟩ : Σ T : Finset (Fin 4), TauCeti.PerfectMatching T ×
        TauCeti.PerfectMatching ({i : Fin 4 // i ∉ T} ⊕ W))) (Prod.ext ?_ ?_)
    · refine Subtype.ext (Equiv.ext fun a ↦
        Sum.inl.inj (β := {i : Fin 4 // i ∉ S₁} ⊕ W) ?_)
      simpa using DFunLike.congr_fun (congrArg Subtype.val hsum) (.inl a)
    · refine Subtype.ext (Equiv.ext fun b ↦ Sum.inr.inj (α := S₁) ?_)
      simpa using DFunLike.congr_fun (congrArg Subtype.val hsum) (.inr b)
  · rintro ⟨⟨μ', ⟨A, hA_mem⟩⟩, hA_inl⟩
    have hA_sub : A ⊆ μ'.edgeFinset := Finset.mem_powerset.mp hA_mem
    let S : Finset (Fin 4) := Finset.univ.filter fun i ↦ s(.inl i, μ'.val (.inl i)) ∈ A
    have hS_iff : ∀ i, i ∈ S ↔ s(.inl i, μ'.val (.inl i)) ∈ A := fun i ↦ by simp [S]
    let μ_split := μ'.congr (rightSplitEquiv S W).symm
    have hA : ∀ x : S, (μ_split.val (.inl x)).isLeft := fun ⟨i, hi⟩ ↦ by
      rw [TauCeti.PerfectMatching.congr_val_apply]
      change (rightSplitInv S W (μ'.val (.inl i))).isLeft
      obtain ⟨a, b, hab⟩ := hA_inl _ ((hS_iff i).mp hi)
      have hij : ∃ j : Fin 4, μ'.val (.inl i) = .inl j := by
        rcases Sym2.eq_iff.mp hab with ⟨_, h⟩ | ⟨_, h⟩
        · exact ⟨b, h⟩
        · exact ⟨a, h⟩
      obtain ⟨j, hj⟩ := hij
      have hjS : j ∈ S := (hS_iff j).mpr (by
        rw [μ'.apply_eq_of_apply_eq hj, Sym2.eq_swap, ← hj]
        exact (hS_iff i).mp hi)
      simp [rightSplitInv, hj, hjS]
    have hB : ∀ b : {i : Fin 4 // i ∉ S} ⊕ W, (μ_split.val (.inr b)).isRight :=
      isRight_inr_of_isLeft_inl μ_split hA
    let μ_S := μ_split.restrictInl hB
    let μ_out := cutRestrictInr μ_split hB
    have hμ'_eq : TauCeti.PerfectMatching.congr (rightSplitEquiv S W) (μ_S.sum μ_out) = μ' := by
      dsimp only [μ_S, μ_out]
      rw [sum_restrictInl_cutRestrictInr μ_split hB]
      exact congr_congr_symm (rightSplitEquiv S W) μ'
    have hval_S (i : Fin 4) (hi : i ∈ S) :
        Sum.inl (μ_S.val ⟨i, hi⟩).val = μ'.val (.inl i) := by
      have h1 : Sum.inl (μ_S.val ⟨i, hi⟩) = μ_split.val (.inl ⟨i, hi⟩) :=
        μ_split.inl_restrictInl_val hB ⟨i, hi⟩
      have h2 := congrArg (rightSplitEquiv S W) h1
      have h3 : rightSplitEquiv S W (μ_split.val (.inl ⟨i, hi⟩)) = μ'.val (.inl i) := by
        dsimp only [μ_split]; rw [TauCeti.PerfectMatching.congr_val_apply]
        exact (rightSplitEquiv S W).apply_symm_apply _
      exact h2.trans h3
    have hA_eq : μ_S.edgeFinset.map (rightEmbS S W).sym2Map = A := by
      ext e
      rw [Finset.mem_map]
      constructor
      · rintro ⟨e₀, he₀, rfl⟩
        obtain ⟨⟨i, hi⟩, rfl⟩ := (μ_S.mem_edgeFinset_iff e₀).mp he₀
        simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, rightEmbS_apply,
          hval_S i hi]
        exact (hS_iff i).mp hi
      · intro heA
        obtain ⟨x, hx⟩ := (μ'.mem_edgeFinset_iff e).mp (hA_sub heA)
        obtain ⟨a, b, hab⟩ := hA_inl e heA
        have hx_inl : ∃ i : Fin 4, x = .inl i := by
          have h1 := hx.trans hab
          rcases Sym2.eq_iff.mp h1 with ⟨h, _⟩ | ⟨h, _⟩
          · exact ⟨a, h⟩
          · exact ⟨b, h⟩
        obtain ⟨i, rfl⟩ := hx_inl
        have hi : i ∈ S := (hS_iff i).mpr (hx.symm ▸ heA)
        refine ⟨s(⟨i, hi⟩, μ_S.val ⟨i, hi⟩), μ_S.self_mem_edgeFinset _, ?_⟩
        simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, rightEmbS_apply,
          hval_S i hi, hx]
    refine ⟨⟨S, (μ_S, μ_out)⟩, Subtype.ext (sigmaPowerset_ext hμ'_eq hA_eq)⟩

private def spiderAddWeight {W R : Type*} [Field R] (wK : EdgeWeight (Fin 4) R) (Δ : R) :
    EdgeWeight (Fin 4 ⊕ W) R :=
  (spiderInnerWeight wK Δ).sum
    ⟨fun _ _ ↦ 0, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

private lemma tetraSpiderReplace_evalSym2_eq_add {W R : Type*} [Field R]
    (wK : EdgeWeight (Fin 4) R) (Δ : R) (w : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R)
    (e : Sym2 (Fin 4 ⊕ W)) :
    (tetraSpiderReplace wK Δ w).evalSym2 e =
      (spiderAddWeight wK Δ).evalSym2 e + w.restrictInr.evalSym2 e := by
  induction e using Sym2.ind with | _ u v =>
  rcases u with i | x <;> rcases v with j | y <;>
    simp [spiderAddWeight, spiderInnerWeight, add_comm]

private lemma spiderAddWeight_evalSym2_eq_zero_of_not_isInlEdge {W R : Type*} [Field R]
    (wK : EdgeWeight (Fin 4) R) (Δ : R) {e : Sym2 (Fin 4 ⊕ W)} (hnot : ¬ IsInlEdge e) :
    (spiderAddWeight wK Δ).evalSym2 e = 0 := by
  induction e using Sym2.ind with | _ u v =>
  rcases u with i | x <;> rcases v with j | y
  · exact False.elim (hnot ⟨i, j, rfl⟩)
  · simp [spiderAddWeight]
  · simp [spiderAddWeight]
  · simp [spiderAddWeight]

private lemma prod_rightPairJoin {W R : Type*} [Field R] [Fintype W] [DecidableEq W]
    (wK : EdgeWeight (Fin 4) R) (Δ : R) (w : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R)
    (S : Finset (Fin 4)) (μ_S : TauCeti.PerfectMatching S)
    (μ_out : TauCeti.PerfectMatching ({i : Fin 4 // i ∉ S} ⊕ W)) :
    let q := (rightPairJoin ⟨S, (μ_S, μ_out)⟩).val
    (∏ e ∈ q.2.val, (spiderAddWeight wK Δ).evalSym2 e) *
        (∏ e ∈ q.1.edgeFinset \ q.2.val, w.restrictInr.evalSym2 e) =
      (restrictFin4Mem (spiderInnerWeight wK Δ) S).matchingWeight μ_S *
        (outsideWeight w S).matchingWeight μ_out := by
  classical
  dsimp only [rightPairJoin]
  have hdisj0 : Disjoint (μ_S.edgeFinset.map Function.Embedding.inl.sym2Map)
      (μ_out.edgeFinset.map Function.Embedding.inr.sym2Map) := by
    refine Finset.disjoint_left.mpr fun e h₁ h₂ ↦ ?_
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp h₁; obtain ⟨e₂, _, heq⟩ := Finset.mem_map.mp h₂
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ => simp at heq
  have hdisj : Disjoint (μ_S.edgeFinset.map (rightEmbS S W).sym2Map)
      (μ_out.edgeFinset.map (rightEmbOut S W).sym2Map) := by
    have h1 := (Finset.disjoint_map (rightSplitEquiv S W).toEmbedding.sym2Map).mpr hdisj0
    simp only [Finset.map_map, sym2Map_trans] at h1
    exact h1
  have hedge : (TauCeti.PerfectMatching.congr (rightSplitEquiv S W)
      (μ_S.sum μ_out)).edgeFinset =
      μ_S.edgeFinset.map (rightEmbS S W).sym2Map ∪
        μ_out.edgeFinset.map (rightEmbOut S W).sym2Map := by
    rw [edgeFinset_congr, TauCeti.PerfectMatching.edgeFinset_sum, Finset.map_union,
      Finset.map_map, Finset.map_map, sym2Map_trans, sym2Map_trans]; rfl
  rw [hedge, Finset.union_sdiff_cancel_left hdisj, Finset.prod_map, Finset.prod_map,
    matchingWeight_def, matchingWeight_def]
  congr 1
  · refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ i j =>
    simp [rightEmbS_apply, spiderAddWeight, restrictFin4Mem]
  · refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, rightEmbOut_apply]
    rcases u with ⟨i, hi⟩ | x <;> rcases v with ⟨j, hj⟩ | y <;> rfl

private def IsLocalKMatch {W : Type*} (μ : TauCeti.PerfectMatching (Fin 4 ⊕ Fin 4 ⊕ W)) : Prop :=
  ∀ i : Fin 4, (μ.val (.inl i)).isLeft ∨ μ.val (.inl i) = .inr (.inl i)

private lemma matchingWeight_eq_zero_of_not_isLocalKMatch {W R : Type*} [Fintype W] [DecidableEq W]
    [CommSemiring R] (w : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R)
    (hKN : ∀ i j : Fin 4, w.weight (.inl i) (.inr (.inl j)) = if i = j then 1 else 0)
    (hKW : ∀ (i : Fin 4) (x : W), w.weight (.inl i) (.inr (.inr x)) = 0)
    (μ : TauCeti.PerfectMatching (Fin 4 ⊕ Fin 4 ⊕ W)) (hnot : ¬ IsLocalKMatch μ) :
    w.matchingWeight μ = 0 := by
  classical
  rw [IsLocalKMatch] at hnot
  push Not at hnot; obtain ⟨i, hi_left, hi_ne⟩ := hnot
  rcases hx : μ.val (.inl i) with k | (j | x)
  · simp [hx] at hi_left
  · have hij : i ≠ j := fun h ↦ hi_ne (by rw [hx, h])
    exact Finset.prod_eq_zero (μ.self_mem_edgeFinset (.inl i)) (by simp [hx, hKN i j, hij])
  · exact Finset.prod_eq_zero (μ.self_mem_edgeFinset (.inl i)) (by simp [hx, hKW i x])

private def diagMatch (α : Type*) : TauCeti.PerfectMatching (α ⊕ α) :=
  TauCeti.PerfectMatching.ofInvolutive (f := Sum.swap)
    (fun x ↦ by cases x <;> rfl) (fun x ↦ by cases x <;> simp)

@[simp] private lemma diagMatch_val (α : Type*) (x : α ⊕ α) :
    (diagMatch α).val x = Sum.swap x := TauCeti.PerfectMatching.ofInvolutive_apply _ _ x

private def fullSplitTo (S : Finset (Fin 4)) (W : Type*) :
    ((S ⊕ S) ⊕ {i : Fin 4 // i ∉ S}) ⊕ ({i : Fin 4 // i ∉ S} ⊕ W) → Fin 4 ⊕ Fin 4 ⊕ W
  | .inl (.inl (.inl i)) => .inl i.val | .inl (.inl (.inr i)) => .inr (.inl i.val)
  | .inl (.inr i) => .inl i.val | .inr (.inl i) => .inr (.inl i.val) | .inr (.inr y) => .inr
      (.inr y)

private def fullSplitInv (S : Finset (Fin 4)) (W : Type*) :
    Fin 4 ⊕ Fin 4 ⊕ W → ((S ⊕ S) ⊕ {i : Fin 4 // i ∉ S}) ⊕ ({i : Fin 4 // i ∉ S} ⊕ W)
  | .inl i => if hi : i ∈ S then .inl (.inl (.inl ⟨i, hi⟩)) else .inl (.inr ⟨i, hi⟩)
  | .inr (.inl i) => if hi : i ∈ S then .inl (.inl (.inr ⟨i, hi⟩)) else .inr (.inl ⟨i, hi⟩)
  | .inr (.inr y) => .inr (.inr y)

private def fullSplitEquiv (S : Finset (Fin 4)) (W : Type*) :
    ((S ⊕ S) ⊕ {i : Fin 4 // i ∉ S}) ⊕ ({i : Fin 4 // i ∉ S} ⊕ W) ≃ Fin 4 ⊕ Fin 4 ⊕ W where
  toFun := fullSplitTo S W
  invFun := fullSplitInv S W
  left_inv x := by
    rcases x with ((⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩) | (⟨i, hi⟩ | y)
    · simp [fullSplitInv, fullSplitTo, hi]
    · simp [fullSplitInv, fullSplitTo, hi]
    · simp [fullSplitInv, fullSplitTo, hi]
    · simp [fullSplitInv, fullSplitTo, hi]
    · rfl
  right_inv x := by
    rcases x with i | (i | y)
    · by_cases hi : i ∈ S <;> simp [fullSplitInv, fullSplitTo, hi]
    · by_cases hi : i ∈ S <;> simp [fullSplitInv, fullSplitTo, hi]
    · rfl

private def fullJoin {W : Type*}
    (p : Σ S : Finset (Fin 4),
      TauCeti.PerfectMatching {i : Fin 4 // i ∉ S} ×
        TauCeti.PerfectMatching ({i : Fin 4 // i ∉ S} ⊕ W)) :
    {μ : TauCeti.PerfectMatching (Fin 4 ⊕ Fin 4 ⊕ W) // IsLocalKMatch μ} :=
  ⟨TauCeti.PerfectMatching.congr (fullSplitEquiv p.1 W) (((diagMatch p.1).sum p.2.1).sum p.2.2),
   fun i ↦ by
      rw [TauCeti.PerfectMatching.congr_val_apply]
      change ((fullSplitTo p.1 W ((((diagMatch p.1).sum p.2.1).sum p.2.2).val
        (fullSplitInv p.1 W (.inl i)))).isLeft = true) ∨
        fullSplitTo p.1 W ((((diagMatch p.1).sum p.2.1).sum p.2.2).val
          (fullSplitInv p.1 W (.inl i))) = .inr (.inl i)
      dsimp only [fullSplitInv]
      by_cases hi : i ∈ p.1
      · rw [dite_eq_left_of hi, TauCeti.PerfectMatching.sum_val_inl,
          TauCeti.PerfectMatching.sum_val_inl, diagMatch_val, Sum.swap_inl]; exact Or.inr rfl
      · rw [dite_eq_right_of hi, TauCeti.PerfectMatching.sum_val_inl,
          TauCeti.PerfectMatching.sum_val_inr]; exact Or.inl rfl⟩

private lemma fullJoin_val_inl {W : Type*} (S : Finset (Fin 4))
    (μ_K : TauCeti.PerfectMatching {i : Fin 4 // i ∉ S})
    (μ_out : TauCeti.PerfectMatching ({i : Fin 4 // i ∉ S} ⊕ W)) (i : Fin 4) :
    (fullJoin ⟨S, (μ_K, μ_out)⟩).val.val (.inl i) =
      if hi : i ∈ S then .inr (.inl i) else .inl (μ_K.val ⟨i, hi⟩).val := by
  rw [fullJoin, TauCeti.PerfectMatching.congr_val_apply]
  change fullSplitTo S W
    ((((diagMatch S).sum μ_K).sum μ_out).val (fullSplitInv S W (.inl i))) = _
  dsimp only [fullSplitInv]
  by_cases hi : i ∈ S
  · rw [dite_eq_left_of hi, dite_eq_left_of hi, TauCeti.PerfectMatching.sum_val_inl,
      TauCeti.PerfectMatching.sum_val_inl, diagMatch_val, Sum.swap_inl]; rfl
  · rw [dite_eq_right_of hi, dite_eq_right_of hi, TauCeti.PerfectMatching.sum_val_inl,
      TauCeti.PerfectMatching.sum_val_inr]; rfl

private lemma fullJoin_val_inr_inl {W : Type*} (S : Finset (Fin 4))
    (μ_K : TauCeti.PerfectMatching {i : Fin 4 // i ∉ S})
    (μ_out : TauCeti.PerfectMatching ({i : Fin 4 // i ∉ S} ⊕ W)) (i : Fin 4) :
    (fullJoin ⟨S, (μ_K, μ_out)⟩).val.val (.inr (.inl i)) = if hi : i ∈ S then .inl i
      else Sum.inr ((μ_out.val (.inl ⟨i, hi⟩)).map Subtype.val id) := by
  rw [fullJoin, TauCeti.PerfectMatching.congr_val_apply]
  change fullSplitTo S W ((((diagMatch S).sum μ_K).sum μ_out).val
    (fullSplitInv S W (.inr (.inl i)))) = _
  dsimp only [fullSplitInv]
  by_cases hi : i ∈ S
  · rw [dite_eq_left_of hi, dite_eq_left_of hi, TauCeti.PerfectMatching.sum_val_inl,
      TauCeti.PerfectMatching.sum_val_inl, diagMatch_val, Sum.swap_inr]; rfl
  · rw [dite_eq_right_of hi, dite_eq_right_of hi, TauCeti.PerfectMatching.sum_val_inr]
    rcases μ_out.val (.inl ⟨i, hi⟩) with j | y <;> rfl

private lemma fullJoin_val_inr_inr {W : Type*} (S : Finset (Fin 4))
    (μ_K : TauCeti.PerfectMatching {i : Fin 4 // i ∉ S})
    (μ_out : TauCeti.PerfectMatching ({i : Fin 4 // i ∉ S} ⊕ W)) (y : W) :
    (fullJoin ⟨S, (μ_K, μ_out)⟩).val.val (.inr (.inr y)) =
      Sum.inr ((μ_out.val (.inr y)).map Subtype.val id) := by
  rw [fullJoin, TauCeti.PerfectMatching.congr_val_apply]
  change fullSplitTo S W ((((diagMatch S).sum μ_K).sum μ_out).val
    (fullSplitInv S W (.inr (.inr y)))) = _
  rw [fullSplitInv, TauCeti.PerfectMatching.sum_val_inr]
  rcases μ_out.val (.inr y) with j | y' <;> rfl

private lemma fullJoin_bijective (W : Type*) :
    Function.Bijective (fullJoin (W := W)) := by
  constructor
  · rintro ⟨S₁, μ_K1, μ_out1⟩ ⟨S₂, μ_K2, μ_out2⟩ heq
    have hS : S₁ = S₂ := by
      ext i
      have hval := DFunLike.congr_fun (congrArg Subtype.val (congrArg Subtype.val heq)) (.inl i)
      rw [fullJoin_val_inl, fullJoin_val_inl] at hval
      by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp [h1, h2] at hval ⊢
    subst hS
    refine congrArg (fun x : TauCeti.PerfectMatching {i : Fin 4 // i ∉ S₁} ×
        TauCeti.PerfectMatching ({i : Fin 4 // i ∉ S₁} ⊕ W) ↦
      (⟨S₁, x⟩ : Σ T : Finset (Fin 4),
        TauCeti.PerfectMatching {i : Fin 4 // i ∉ T} ×
          TauCeti.PerfectMatching ({i : Fin 4 // i ∉ T} ⊕ W))) (Prod.ext ?_ ?_)
    · refine Subtype.ext (Equiv.ext fun ⟨i, hi⟩ ↦ Subtype.ext (Sum.inl.inj (β := Fin 4 ⊕ W) ?_))
      simpa [fullJoin_val_inl, hi] using
        DFunLike.congr_fun (congrArg Subtype.val (congrArg Subtype.val heq)) (.inl i)
    · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      apply (Sum.inr_injective (α := Fin 4)).comp
        (Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩)
      rcases x with ⟨i, hi⟩ | y
      · simpa [fullJoin_val_inr_inl, hi] using
          DFunLike.congr_fun (congrArg Subtype.val (congrArg Subtype.val heq)) (.inr (.inl i))
      · simpa [fullJoin_val_inr_inr] using
          DFunLike.congr_fun (congrArg Subtype.val (congrArg Subtype.val heq)) (.inr (.inr y))
  · classical
    rintro ⟨μ, hμ⟩
    let S : Finset (Fin 4) := Finset.univ.filter fun i ↦ μ.val (.inl i) = .inr (.inl i)
    have hS_iff : ∀ i, i ∈ S ↔ μ.val (.inl i) = .inr (.inl i) := fun i ↦ by simp [S]
    have hnotS : ∀ {i k : Fin 4}, i ∉ S → μ.val (.inl i) = .inl k → k ∉ S :=
      fun {i k} hi hx hmem ↦
        Sum.inl_ne_inr ((μ.apply_eq_of_apply_eq hx).symm.trans ((hS_iff k).mp hmem))
    let μ_split := μ.congr (fullSplitEquiv S W).symm
    have hA : ∀ x : (S ⊕ S) ⊕ {i : Fin 4 // i ∉ S}, (μ_split.val (.inl x)).isLeft := by
      rintro ((⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩) <;> rw [TauCeti.PerfectMatching.congr_val_apply]
      · change (fullSplitInv S W (μ.val (.inl i))).isLeft
        rw [(hS_iff i).mp hi, fullSplitInv, dite_eq_left_of hi]; rfl
      · change (fullSplitInv S W (μ.val (.inr (.inl i)))).isLeft
        rw [μ.apply_eq_of_apply_eq ((hS_iff i).mp hi), fullSplitInv, dite_eq_left_of hi]; rfl
      · change (fullSplitInv S W (μ.val (.inl i))).isLeft
        have hkl : (μ.val (.inl i)).isLeft := (hμ i).resolve_right (mt (hS_iff i).mpr hi)
        rcases hx : μ.val (.inl i) with k | z
        · rw [fullSplitInv, dite_eq_right_of (hnotS hi hx)]; rfl
        · simp [hx] at hkl
    have hB : ∀ b : {i : Fin 4 // i ∉ S} ⊕ W, (μ_split.val (.inr b)).isRight :=
      isRight_inr_of_isLeft_inl μ_split hA
    let μ_X := μ_split.restrictInl hB
    have hX_right : ∀ y : {i : Fin 4 // i ∉ S}, (μ_X.val (.inr y)).isRight := fun ⟨i, hi⟩ ↦ by
      have h1 := μ_split.inl_restrictInl_val hB (.inr ⟨i, hi⟩)
      have h2 : μ_split.val (.inl (.inr ⟨i, hi⟩)) = fullSplitInv S W (μ.val (.inl i)) := by
        rw [TauCeti.PerfectMatching.congr_val_apply]; rfl
      have hkl : (μ.val (.inl i)).isLeft := (hμ i).resolve_right (mt (hS_iff i).mpr hi)
      rcases hx : μ.val (.inl i) with k | z
      · rw [h2, hx, fullSplitInv, dite_eq_right_of (hnotS hi hx)] at h1; rw [Sum.inl.inj h1]; rfl
      · simp [hx] at hkl
    have hdiag_eq : μ_X.restrictInl hX_right = diagMatch S := by
      refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      have h1 := μ_X.inl_restrictInl_val hX_right x
      have h2 := μ_split.inl_restrictInl_val hB (.inl x)
      rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
      · have h3 : μ_split.val (.inl (.inl (.inl ⟨i, hi⟩))) = fullSplitInv S W (μ.val (.inl i)) :=
          by rw [TauCeti.PerfectMatching.congr_val_apply]; rfl
        rw [h3, (hS_iff i).mp hi, fullSplitInv, dite_eq_left_of hi] at h2
        rw [Sum.inl.inj h2] at h1; simpa [diagMatch_val] using Sum.inl.inj h1
      · have h3 : μ_split.val (.inl (.inl (.inr ⟨i, hi⟩))) =
            fullSplitInv S W (μ.val (.inr (.inl i))) := by
          rw [TauCeti.PerfectMatching.congr_val_apply]; rfl
        rw [h3, μ.apply_eq_of_apply_eq ((hS_iff i).mp hi), fullSplitInv, dite_eq_left_of hi] at h2
        rw [Sum.inl.inj h2] at h1; simpa [diagMatch_val] using Sum.inl.inj h1
    let μ_K := cutRestrictInr μ_X hX_right
    let μ_out := cutRestrictInr μ_split hB
    refine ⟨⟨S, (μ_K, μ_out)⟩, Subtype.ext ?_⟩
    dsimp only [fullJoin]
    rw [← hdiag_eq, sum_restrictInl_cutRestrictInr μ_X hX_right,
      sum_restrictInl_cutRestrictInr μ_split hB]
    exact congr_congr_symm (fullSplitEquiv S W) μ

private lemma matchingWeight_fullJoin {W R : Type*} [CommSemiring R] [Fintype W] [DecidableEq W]
    (wK : EdgeWeight (Fin 4) R) (w : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R)
    (hKK : ∀ i j : Fin 4, w.weight (.inl i) (.inl j) = wK.weight i j)
    (hKN : ∀ i j : Fin 4, w.weight (.inl i) (.inr (.inl j)) = if i = j then 1 else 0)
    (S : Finset (Fin 4)) (μ_K : TauCeti.PerfectMatching {i : Fin 4 // i ∉ S})
    (μ_out : TauCeti.PerfectMatching ({i : Fin 4 // i ∉ S} ⊕ W)) :
    w.matchingWeight (fullJoin ⟨S, (μ_K, μ_out)⟩).val =
      (restrictFin4Compl wK S).matchingWeight μ_K *
        (outsideWeight w S).matchingWeight μ_out := by
  classical
  rw [fullJoin, matchingWeight_congr, matchingWeight_sum_general, matchingWeight_sum_general]
  have hdiag : ((w.comap (fullSplitEquiv S W)).restrictInl.restrictInl).matchingWeight
      (diagMatch S) = 1 := by
    rw [matchingWeight_def]; refine Finset.prod_eq_one fun e he ↦ ?_
    obtain ⟨u, rfl⟩ := ((diagMatch S).mem_edgeFinset_iff e).mp he
    rcases u with i | i
    · simp [diagMatch_val, fullSplitEquiv, fullSplitTo, hKN i.val i.val]
    · simp [diagMatch_val, fullSplitEquiv, fullSplitTo, w.weight_symm, hKN i.val i.val]
  have hK : ((w.comap (fullSplitEquiv S W)).restrictInl.restrictInr).matchingWeight μ_K =
      (restrictFin4Compl wK S).matchingWeight μ_K := by
    rw [matchingWeight_def, matchingWeight_def]; refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ i j =>
    simp [fullSplitEquiv, fullSplitTo, restrictFin4Compl, hKK]
  have hout : ((w.comap (fullSplitEquiv S W)).restrictInr).matchingWeight μ_out =
      (outsideWeight w S).matchingWeight μ_out := by
    rw [matchingWeight_def, matchingWeight_def]; refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v => rcases u with i | x <;> rcases v with j | y <;> rfl
  rw [hdiag, one_mul, hK, hout]

/-- **Tetrahedral Spider Lemma**: replacing a weighted `K_4` attached by unit-weight matching
edges to four outer vertices `N` (with no `K ↔ W` edges, while pre-existing `N ↔ N` edges are
preserved additively) by adding opposite-pair weights divided by
`Δ = wK 0 1 * wK 2 3 + wK 0 2 * wK 1 3 + wK 0 3 * wK 1 2` on `N` scales `matchingGenFun` by
`1 / Δ`, equivalently `w.matchingGenFun = Δ * (tetraSpiderReplace wK Δ w).matchingGenFun`. -/
theorem tetrahedralSpider_matchingGenFun {W R : Type*} [Field R] [Fintype W] [DecidableEq W]
    (wK : EdgeWeight (Fin 4) R)
    (hΔ : wK.weight 0 1 * wK.weight 2 3 + wK.weight 0 2 * wK.weight 1 3 +
      wK.weight 0 3 * wK.weight 1 2 ≠ 0)
    (w : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R)
    (hKK : ∀ i j : Fin 4, w.weight (.inl i) (.inl j) = wK.weight i j)
    (hKN : ∀ i j : Fin 4, w.weight (.inl i) (.inr (.inl j)) = if i = j then 1 else 0)
    (hKW : ∀ (i : Fin 4) (x : W), w.weight (.inl i) (.inr (.inr x)) = 0) :
    let Δ := wK.weight 0 1 * wK.weight 2 3 + wK.weight 0 2 * wK.weight 1 3 +
      wK.weight 0 3 * wK.weight 1 2
    w.matchingGenFun = Δ * (tetraSpiderReplace wK Δ w).matchingGenFun := by
  classical
  intro Δ
  let restSum : Finset (Fin 4) → R := fun S ↦
    ∑ μ_out : TauCeti.PerfectMatching ({i : Fin 4 // i ∉ S} ⊕ W),
      (outsideWeight w S).matchingWeight μ_out
  have hw : w.matchingGenFun =
      ∑ S : Finset (Fin 4), (restrictFin4Compl wK S).matchingGenFun * restSum S := by
    rw [matchingGenFun_def, ← Fintype.sum_subtype_add_sum_subtype
      (fun μ : TauCeti.PerfectMatching (Fin 4 ⊕ Fin 4 ⊕ W) ↦ IsLocalKMatch μ)]
    have hzero : ∑ μ : {μ : TauCeti.PerfectMatching (Fin 4 ⊕ Fin 4 ⊕ W) // ¬ IsLocalKMatch μ},
        w.matchingWeight μ.val = 0 :=
      Fintype.sum_eq_zero _ fun μ ↦
        matchingWeight_eq_zero_of_not_isLocalKMatch w hKN hKW μ.val μ.property
    rw [hzero, add_zero, ← Fintype.sum_bijective fullJoin (fullJoin_bijective W) _ _ (fun _ ↦ rfl),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Fintype.sum_prod_type]
    simp_rw [matchingWeight_fullJoin wK w hKK hKN S, ← Finset.mul_sum, ← Finset.sum_mul,
      matchingGenFun_def, restSum]
  have hw' : (tetraSpiderReplace wK Δ w).matchingGenFun =
      ∑ S : Finset (Fin 4),
        (restrictFin4Mem (spiderInnerWeight wK Δ) S).matchingGenFun * restSum S := by
    rw [matchingGenFun_def]
    have hexp : ∀ μ' : TauCeti.PerfectMatching (Fin 4 ⊕ W),
        (tetraSpiderReplace wK Δ w).matchingWeight μ' =
          ∑ A ∈ μ'.edgeFinset.powerset,
            (∏ e ∈ A, (spiderAddWeight wK Δ).evalSym2 e) *
              (∏ e ∈ μ'.edgeFinset \ A, w.restrictInr.evalSym2 e) := fun μ' ↦ by
      rw [matchingWeight_def]
      simp_rw [tetraSpiderReplace_evalSym2_eq_add]
      exact Finset.prod_add _ _ _
    simp_rw [hexp]
    have hsig : (∑ μ' : TauCeti.PerfectMatching (Fin 4 ⊕ W),
        ∑ A ∈ μ'.edgeFinset.powerset,
          (∏ e ∈ A, (spiderAddWeight wK Δ).evalSym2 e) *
            (∏ e ∈ μ'.edgeFinset \ A, w.restrictInr.evalSym2 e)) =
        ∑ q : Σ μ' : TauCeti.PerfectMatching (Fin 4 ⊕ W), μ'.edgeFinset.powerset,
          (∏ e ∈ q.2.val, (spiderAddWeight wK Δ).evalSym2 e) *
            (∏ e ∈ q.1.edgeFinset \ q.2.val, w.restrictInr.evalSym2 e) := by
      rw [Fintype.sum_sigma]
      exact Fintype.sum_congr _ _ fun μ' ↦ (Finset.sum_coe_sort μ'.edgeFinset.powerset _).symm
    rw [hsig]
    rw [← Fintype.sum_subtype_add_sum_subtype
      (fun q : Σ μ' : TauCeti.PerfectMatching (Fin 4 ⊕ W), μ'.edgeFinset.powerset ↦
        ∀ e ∈ q.2.val, IsInlEdge e)]
    have hzero : ∑ q : {q : Σ μ' : TauCeti.PerfectMatching (Fin 4 ⊕ W), μ'.edgeFinset.powerset //
          ¬ ∀ e ∈ q.2.val, IsInlEdge e},
        (∏ e ∈ q.val.2.val, (spiderAddWeight wK Δ).evalSym2 e) *
          (∏ e ∈ q.val.1.edgeFinset \ q.val.2.val, w.restrictInr.evalSym2 e) = 0 := by
      refine Fintype.sum_eq_zero _ fun ⟨q, hnot⟩ ↦ ?_
      push Not at hnot
      obtain ⟨e, he, hnot_inl⟩ := hnot
      rw [Finset.prod_eq_zero he (spiderAddWeight_evalSym2_eq_zero_of_not_isInlEdge wK Δ hnot_inl),
        zero_mul]
    rw [hzero, add_zero,
      ← Fintype.sum_bijective rightPairJoin (rightPairJoin_bijective W) _ _ (fun _ ↦ rfl),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Fintype.sum_prod_type]
    simp_rw [prod_rightPairJoin wK Δ w S, ← Finset.mul_sum, ← Finset.sum_mul,
      matchingGenFun_def, restSum]
  rw [hw, hw', Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← mul_assoc, spider_inner_balance wK Δ rfl hΔ S]

/-- Inverse-factor form of the tetrahedral spider lemma:
`(tetraSpiderReplace wK Δ w).matchingGenFun = (1 / Δ) * w.matchingGenFun`. -/
theorem tetrahedralSpider_matchingGenFun_inv {W R : Type*} [Field R] [Fintype W] [DecidableEq W]
    (wK : EdgeWeight (Fin 4) R)
    (hΔ : wK.weight 0 1 * wK.weight 2 3 + wK.weight 0 2 * wK.weight 1 3 +
      wK.weight 0 3 * wK.weight 1 2 ≠ 0)
    (w : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R)
    (hKK : ∀ i j : Fin 4, w.weight (.inl i) (.inl j) = wK.weight i j)
    (hKN : ∀ i j : Fin 4, w.weight (.inl i) (.inr (.inl j)) = if i = j then 1 else 0)
    (hKW : ∀ (i : Fin 4) (x : W), w.weight (.inl i) (.inr (.inr x)) = 0) :
    let Δ := wK.weight 0 1 * wK.weight 2 3 + wK.weight 0 2 * wK.weight 1 3 +
      wK.weight 0 3 * wK.weight 1 2
    (tetraSpiderReplace wK Δ w).matchingGenFun = (1 / Δ) * w.matchingGenFun := by
  intro Δ
  have h := tetrahedralSpider_matchingGenFun wK hΔ w hKK hKN hKW
  dsimp only at h; rw [h, ← mul_assoc, one_div_mul_cancel hΔ, one_mul]

/-- Explicit six-weight `(a, b, c, d, e, f)` form of the tetrahedral spider lemma with
`Δ = a * c + b * d + e * f`. -/
theorem tetrahedralSpider_matchingGenFun_six {W R : Type*} [Field R] [Fintype W] [DecidableEq W]
    (a b c d e f : R) (hΔ : a * c + b * d + e * f ≠ 0) (w : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R)
    (hKK : ∀ i j : Fin 4, w.weight (.inl i) (.inl j) = (tetraWeight a b c d e f).weight i j)
    (hKN : ∀ i j : Fin 4, w.weight (.inl i) (.inr (.inl j)) = if i = j then 1 else 0)
    (hKW : ∀ (i : Fin 4) (x : W), w.weight (.inl i) (.inr (.inr x)) = 0) :
    let Δ := a * c + b * d + e * f
    w.matchingGenFun = Δ * (tetraSpiderReplace (tetraWeight a b c d e f) Δ w).matchingGenFun :=
  tetrahedralSpider_matchingGenFun (tetraWeight a b c d e f) hΔ w hKK hKN hKW

/-- Inverse-factor six-weight `(a, b, c, d, e, f)` form of the tetrahedral spider lemma. -/
theorem tetrahedralSpider_matchingGenFun_six_inv {W R : Type*} [Field R] [Fintype W]
    [DecidableEq W] (a b c d e f : R) (hΔ : a * c + b * d + e * f ≠ 0)
    (w : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R)
    (hKK : ∀ i j : Fin 4, w.weight (.inl i) (.inl j) = (tetraWeight a b c d e f).weight i j)
    (hKN : ∀ i j : Fin 4, w.weight (.inl i) (.inr (.inl j)) = if i = j then 1 else 0)
    (hKW : ∀ (i : Fin 4) (x : W), w.weight (.inl i) (.inr (.inr x)) = 0) :
    let Δ := a * c + b * d + e * f
    (tetraSpiderReplace (tetraWeight a b c d e f) Δ w).matchingGenFun =
      (1 / Δ) * w.matchingGenFun :=
  tetrahedralSpider_matchingGenFun_inv (tetraWeight a b c d e f) hΔ w hKK hKN hKW

end TetrahedralSpider

/-! ### 2. Triangle-with-Midpoint Spider Reduction -/

section TriangleSpider

/-- Triangle-with-midpoint spider replacement on `Fin 3 ⊕ W`: replaces a unit-weight triangle
on `{0, 1, 2}` with central midpoint attached by unit-weight edges to `{0, 1, 2}` by adding edge
weight `1 / 3` between distinct vertices in `{0, 1, 2}` to pre-existing weights `w.weight
(.inr (.inl i)) (.inr (.inl j))`, leaving all other edge weights unchanged. -/
def triangleSpiderReplace {W R : Type*} [Field R]
    (w : EdgeWeight (Fin 4 ⊕ Fin 3 ⊕ W) R) : EdgeWeight (Fin 3 ⊕ W) R where
  weight
    | .inl i, .inl j =>
        w.weight (.inr (.inl i)) (.inr (.inl j)) + if i = j then 0 else (1 : R) / 3
    | .inl i, .inr x => w.weight (.inr (.inl i)) (.inr (.inr x))
    | .inr x, .inl i => w.weight (.inr (.inr x)) (.inr (.inl i))
    | .inr x, .inr y => w.weight (.inr (.inr x)) (.inr (.inr y))
  symm u v := by
    rcases u with i | x <;> rcases v with j | y
    · dsimp only; rw [w.weight_symm]; simp_rw [eq_comm]
    · exact w.weight_symm (.inr (.inl i)) (.inr (.inr y))
    · exact w.weight_symm (.inr (.inr x)) (.inr (.inl j))
    · exact w.weight_symm (.inr (.inr x)) (.inr (.inr y))
  diag u := by
    rcases u with i | x
    · simp
    · exact w.diag (.inr (.inr x))

@[simp] theorem triangleSpiderReplace_weight_inl_inl {W R : Type*} [Field R]
    (w : EdgeWeight (Fin 4 ⊕ Fin 3 ⊕ W) R) (i j : Fin 3) :
    (triangleSpiderReplace w).weight (.inl i) (.inl j) =
      w.weight (.inr (.inl i)) (.inr (.inl j)) + if i = j then 0 else (1 : R) / 3 := rfl

@[simp] theorem triangleSpiderReplace_weight_inl_inr {W R : Type*} [Field R]
    (w : EdgeWeight (Fin 4 ⊕ Fin 3 ⊕ W) R) (i : Fin 3) (x : W) :
    (triangleSpiderReplace w).weight (.inl i) (.inr x) =
      w.weight (.inr (.inl i)) (.inr (.inr x)) := rfl

@[simp] theorem triangleSpiderReplace_weight_inr_inl {W R : Type*} [Field R]
    (w : EdgeWeight (Fin 4 ⊕ Fin 3 ⊕ W) R) (x : W) (i : Fin 3) :
    (triangleSpiderReplace w).weight (.inr x) (.inl i) =
      w.weight (.inr (.inr x)) (.inr (.inl i)) := rfl

@[simp] theorem triangleSpiderReplace_weight_inr_inr {W R : Type*} [Field R]
    (w : EdgeWeight (Fin 4 ⊕ Fin 3 ⊕ W) R) (x y : W) :
    (triangleSpiderReplace w).weight (.inr x) (.inr y) =
      w.weight (.inr (.inr x)) (.inr (.inr y)) := rfl

private def pendantTo (V : Type*) : (Unit ⊕ Unit) ⊕ V → (V ⊕ Unit) ⊕ Unit
  | .inl (.inl ()) => .inl (.inr ()) | .inl (.inr ()) => .inr () | .inr v => .inl (.inl v)

private def pendantInv (V : Type*) : (V ⊕ Unit) ⊕ Unit → (Unit ⊕ Unit) ⊕ V
  | .inl (.inl v) => .inr v | .inl (.inr ()) => .inl (.inl ()) | .inr () => .inl (.inr ())

private def pendantEquiv (V : Type*) : (Unit ⊕ Unit) ⊕ V ≃ (V ⊕ Unit) ⊕ Unit where
  toFun := pendantTo V
  invFun := pendantInv V
  left_inv x := by rcases x with ((⟨⟩ | ⟨⟩) | v) <;> rfl
  right_inv x := by rcases x with ((v | ⟨⟩) | ⟨⟩) <;> rfl

private lemma matchingGenFun_pendant {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (w : EdgeWeight ((V ⊕ Unit) ⊕ Unit) R)
    (h1 : w.weight (.inl (.inr ())) (.inr ()) = 1)
    (h0 : ∀ v : V, w.weight (.inl (.inl v)) (.inr ()) = 0) :
    w.matchingGenFun = w.restrictInl.restrictInl.matchingGenFun := by
  classical
  let w' := w.comap (pendantEquiv V)
  have hw : w.matchingGenFun = w'.matchingGenFun :=
    (matchingGenFun_congr (pendantEquiv V).symm w).symm
  let P : TauCeti.PerfectMatching ((Unit ⊕ Unit) ⊕ V) → Prop :=
    fun μ ↦ μ.val (.inl (.inr ())) = .inl (.inl ())
  let join : TauCeti.PerfectMatching V →
      {μ : TauCeti.PerfectMatching ((Unit ⊕ Unit) ⊕ V) // P μ} :=
    fun μ_V ↦ ⟨TauCeti.PerfectMatching.sum (diagMatch Unit) μ_V,
      (TauCeti.PerfectMatching.sum_val_inl (diagMatch Unit) μ_V (.inr ())).trans
        (congrArg Sum.inl (diagMatch_val Unit (.inr ())))⟩
  have hbij : Function.Bijective join := by
    constructor
    · intro μ₁ μ₂ heq
      refine Subtype.ext (Equiv.ext fun v ↦ @Sum.inr.inj (Unit ⊕ Unit) V (μ₁.val v) (μ₂.val v)
        (by simpa [join] using
          DFunLike.congr_fun (congrArg Subtype.val (congrArg Subtype.val heq)) (.inr v)))
    · rintro ⟨μ, hμ⟩
      have hll : μ.val (.inl (.inl ())) = .inl (.inr ()) := μ.apply_eq_of_apply_eq hμ
      have hA : ∀ x : Unit ⊕ Unit, (μ.val (.inl x)).isLeft := by
        rintro (⟨⟩ | ⟨⟩)
        · rw [hll]; rfl
        · rw [hμ]; rfl
      have hB : ∀ v : V, (μ.val (.inr v)).isRight := isRight_inr_of_isLeft_inl μ hA
      have hdiag : μ.restrictInl hB = diagMatch Unit := by
        refine Subtype.ext (Equiv.ext fun x ↦ ?_)
        have hi := μ.inl_restrictInl_val hB x
        rcases x with ⟨⟩ | ⟨⟩
        · rw [hll] at hi; exact (Sum.inl.inj hi).trans (diagMatch_val Unit (.inl ())).symm
        · rw [hμ] at hi; exact (Sum.inl.inj hi).trans (diagMatch_val Unit (.inr ())).symm
      refine ⟨cutRestrictInr μ hB, Subtype.ext ?_⟩
      dsimp only [join]; rw [← hdiag, sum_restrictInl_cutRestrictInr μ hB]
  rw [hw, matchingGenFun_def, ← Fintype.sum_subtype_add_sum_subtype P]
  have hzero : ∑ μ : {μ : TauCeti.PerfectMatching ((Unit ⊕ Unit) ⊕ V) // ¬ P μ},
      w'.matchingWeight μ.val = 0 := by
    refine Fintype.sum_eq_zero _ fun ⟨μ, hnot⟩ ↦ ?_
    rcases hx : μ.val (.inl (.inr ())) with (⟨⟩ | ⟨⟩) | v
    · exact False.elim (hnot hx)
    · exact False.elim (μ.apply_ne (.inl (.inr ())) hx)
    · refine Finset.prod_eq_zero (μ.self_mem_edgeFinset (.inl (.inr ()))) ?_
      rw [hx, evalSym2_mk]
      simp [w', pendantEquiv, pendantTo, w.weight_symm, h0 v]
  rw [hzero, add_zero, ← Fintype.sum_bijective join hbij _ _ (fun _ ↦ rfl), matchingGenFun_def]
  refine Fintype.sum_congr _ _ fun μ_V ↦ ?_
  dsimp only [join]; rw [matchingWeight_sum_general]
  have hdiag_w : w'.restrictInl.matchingWeight (diagMatch Unit) = 1 := by
    have hedge : (diagMatch Unit).edgeFinset = {s(.inl (), .inr ())} := by
      ext e; induction e using Sym2.ind with | _ a b =>
      rw [(diagMatch Unit).mk_mem_edgeFinset_iff, Finset.mem_singleton]
      rcases a with ⟨⟩ | ⟨⟩ <;> rcases b with ⟨⟩ | ⟨⟩ <;> simp [Sym2.eq_swap]
    rw [matchingWeight_def, hedge, Finset.prod_singleton, evalSym2_mk]
    simpa [w', pendantEquiv, pendantTo] using h1
  have hrem_w : w'.restrictInr = w.restrictInl.restrictInl := rfl
  rw [hdiag_w, one_mul, hrem_w]

private def fin4ToTri (i : Fin 4) : Option (Fin 3) :=
  if h : i.val < 3 then some ⟨i.val, h⟩ else none

@[simp] private lemma fin4ToTri_castSucc (j : Fin 3) : fin4ToTri j.castSucc = some j := by
  simp [fin4ToTri, j.isLt]

@[simp] private lemma fin4ToTri_three : fin4ToTri 3 = none := by simp [fin4ToTri]

private def triAugWeight {W R : Type*} [CommSemiring R]
    (w : EdgeWeight (Fin 4 ⊕ Fin 3 ⊕ W) R) : EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ (W ⊕ Unit)) R where
  weight
    | .inl i, .inl j => if i = j then 0 else 1
    | .inl i, .inr (.inl j) => if i = j then 1 else 0
    | .inr (.inl j), .inl i => if i = j then 1 else 0
    | .inr (.inl i), .inr (.inl j) =>
        match fin4ToTri i, fin4ToTri j with
        | some a, some b => w.weight (.inr (.inl a)) (.inr (.inl b))
        | _, _ => 0
    | .inr (.inl i), .inr (.inr (.inl x)) =>
        match fin4ToTri i with | some j => w.weight (.inr (.inl j)) (.inr (.inr x)) | none => 0
    | .inr (.inr (.inl x)), .inr (.inl i) =>
        match fin4ToTri i with | some j => w.weight (.inr (.inr x)) (.inr (.inl j)) | none => 0
    | .inr (.inl i), .inr (.inr (.inr ())) => if i.val = 3 then 1 else 0
    | .inr (.inr (.inr ())), .inr (.inl i) => if i.val = 3 then 1 else 0
    | .inr (.inr (.inl x)), .inr (.inr (.inl y)) => w.weight (.inr (.inr x)) (.inr (.inr y))
    | _, _ => 0
  symm u v := by
    rcases u with i | (i | (x | ⟨⟩)) <;> rcases v with j | (j | (y | ⟨⟩))
    · dsimp only; simp_rw [eq_comm]
    · rfl
    · rfl
    · rfl
    · rfl
    · dsimp only
      cases fin4ToTri i with
      | none => cases fin4ToTri j <;> rfl
      | some a => cases fin4ToTri j with
        | none => rfl
        | some b => exact w.weight_symm _ _
    · dsimp only; cases fin4ToTri i with | none => rfl | some k => exact w.weight_symm _ _
    · rfl
    · rfl
    · dsimp only; cases fin4ToTri j with | none => rfl | some k => exact w.weight_symm _ _
    · exact w.weight_symm _ _
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  diag u := by
    rcases u with i | (i | (x | ⟨⟩))
    · simp
    · dsimp only
      cases fin4ToTri i with
      | none => rfl
      | some a => exact w.diag (.inr (.inl a))
    · exact w.diag (.inr (.inr x))
    · rfl

private def triLeftEquiv (W : Type*) :
    ((Fin 4 ⊕ Fin 3 ⊕ W) ⊕ Unit) ⊕ Unit ≃ Fin 4 ⊕ Fin 4 ⊕ (W ⊕ Unit) where
  toFun := fun
    | .inl (.inl (.inl i)) => .inl i
    | .inl (.inl (.inr (.inl j))) => .inr (.inl j.castSucc)
    | .inl (.inl (.inr (.inr x))) => .inr (.inr (.inl x))
    | .inl (.inr ()) => .inr (.inl 3) | .inr () => .inr (.inr (.inr ()))
  invFun := fun
    | .inl i => .inl (.inl (.inl i))
    | .inr (.inl i) =>
        match fin4ToTri i with | some j => .inl (.inl (.inr (.inl j))) | none => .inl (.inr ())
    | .inr (.inr (.inl x)) => .inl (.inl (.inr (.inr x))) | .inr (.inr (.inr ())) => .inr ()
  left_inv x := by rcases x with ((i | (j | x)) | ⟨⟩) | ⟨⟩ <;> simp
  right_inv x := by
    rcases x with i | (i | (x | ⟨⟩))
    · rfl
    · dsimp only; unfold fin4ToTri; split_ifs with h
      · rfl
      · have h3 : i = 3 := Fin.ext (by omega)
        subst h3; rfl
    · rfl
    · rfl

private def triRightEquiv (W : Type*) :
    ((Fin 3 ⊕ W) ⊕ Unit) ⊕ Unit ≃ Fin 4 ⊕ (W ⊕ Unit) where
  toFun := fun
    | .inl (.inl (.inl j)) => .inl j.castSucc | .inl (.inl (.inr x)) => .inr (.inl x)
    | .inl (.inr ()) => .inl 3 | .inr () => .inr (.inr ())
  invFun := fun
    | .inl i => match fin4ToTri i with | some j => .inl (.inl (.inl j)) | none => .inl (.inr ())
    | .inr (.inl x) => .inl (.inl (.inr x)) | .inr (.inr ()) => .inr ()
  left_inv x := by rcases x with ((j | x) | ⟨⟩) | ⟨⟩ <;> simp
  right_inv x := by
    rcases x with i | (x | ⟨⟩)
    · dsimp only; unfold fin4ToTri; split_ifs with h
      · rfl
      · have h3 : i = 3 := Fin.ext (by omega)
        subst h3; rfl
    · rfl
    · rfl

/-- **Triangle-with-Midpoint Spider Reduction**: replacing a unit-weight triangle `{0, 1, 2}`
with central midpoint `3` attached by unit-weight matching edges to `{0, 1, 2}` (with no
inner-to-rest edges, while pre-existing outer edges are preserved additively) by adding edges of
weight `1 / 3` on `{0, 1, 2}` scales `matchingGenFun` by `1 / 3`, equivalently
`w.matchingGenFun = 3 * (triangleSpiderReplace w).matchingGenFun` when `(3 : R) ≠ 0`. -/
theorem triangleSpider_matchingGenFun {W R : Type*} [Field R] [Fintype W] [DecidableEq W]
    (h3 : (3 : R) ≠ 0) (w : EdgeWeight (Fin 4 ⊕ Fin 3 ⊕ W) R)
    (hKK : ∀ i j : Fin 4, w.weight (.inl i) (.inl j) = if i = j then 0 else 1)
    (hKN : ∀ (i : Fin 4) (j : Fin 3),
      w.weight (.inl i) (.inr (.inl j)) = if i = j.castSucc then 1 else 0)
    (hKW : ∀ (i : Fin 4) (x : W), w.weight (.inl i) (.inr (.inr x)) = 0) :
    w.matchingGenFun = 3 * (triangleSpiderReplace w).matchingGenFun := by
  let wAug := triAugWeight w
  have hL : w.matchingGenFun = wAug.matchingGenFun := by
    have hp := matchingGenFun_pendant (wAug.comap (triLeftEquiv W)) rfl (fun v ↦ by
      rcases v with i | (j | x)
      · rfl
      · exact ite_eq_right (Nat.ne_of_lt j.isLt)
      · rfl)
    have hw_eq : (wAug.comap (triLeftEquiv W)).restrictInl.restrictInl = w := by
      ext u v
      rcases u with i | (i | x) <;> rcases v with j | (j | y)
      · simp [wAug, triAugWeight, triLeftEquiv, hKK i j]
      · simp [wAug, triAugWeight, triLeftEquiv, hKN i j]
      · simp [wAug, triAugWeight, triLeftEquiv, hKW i y]
      · simp [wAug, triAugWeight, triLeftEquiv, w.weight_symm, hKN j i]
      · simp [wAug, triAugWeight, triLeftEquiv]
      · simp [wAug, triAugWeight, triLeftEquiv]
      · simp [wAug, triAugWeight, triLeftEquiv, w.weight_symm, hKW j x]
      · simp [wAug, triAugWeight, triLeftEquiv]
      · rfl
    rw [hw_eq] at hp
    have hc := matchingGenFun_congr (triLeftEquiv W).symm wAug
    simp only [Equiv.symm_symm] at hc
    exact hp.symm.trans hc
  have hΔ : (1 : R) * 1 + 1 * 1 + 1 * 1 ≠ 0 := by
    have hsum : (1 : R) * 1 + 1 * 1 + 1 * 1 = 3 := by ring
    rwa [hsum]
  have hSpider := tetrahedralSpider_matchingGenFun_six (1 : R) 1 1 1 1 1 hΔ wAug
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl) (fun _ _ ↦ rfl)
    (fun i x ↦ by rcases x with x | ⟨⟩ <;> rfl)
  dsimp only at hSpider
  have hsum3 : (1 : R) * 1 + 1 * 1 + 1 * 1 = 3 := by ring
  rw [hsum3] at hSpider
  let wRep := tetraSpiderReplace (tetraWeight (1 : R) 1 1 1 1 1) 3 wAug
  have hR : wRep.matchingGenFun = (triangleSpiderReplace w).matchingGenFun := by
    have hp := matchingGenFun_pendant (wRep.comap (triRightEquiv W)) rfl (fun v ↦ by
      rcases v with j | x
      · exact ite_eq_right (Nat.ne_of_lt j.isLt)
      · rfl)
    have hw_eq : (wRep.comap (triRightEquiv W)).restrictInl.restrictInl =
        triangleSpiderReplace w := by
      ext u v
      rcases u with i | x <;> rcases v with j | y
      · change (tetraSpiderReplace (tetraWeight (1 : R) 1 1 1 1 1) 3
            (triAugWeight w)).weight (.inl i.castSucc) (.inl j.castSucc) =
          (triangleSpiderReplace w).weight (.inl i) (.inl j)
        rw [tetraSpiderReplace_weight_inl_inl, triangleSpiderReplace_weight_inl_inl]
        have haug : (triAugWeight w).weight (.inr (.inl i.castSucc)) (.inr (.inl j.castSucc)) =
            w.weight (.inr (.inl i)) (.inr (.inl j)) := by
          dsimp only [triAugWeight]
          rw [fin4ToTri_castSucc, fin4ToTri_castSucc]
        rw [haug, tetraWeight_const]
        have hopp := oppFin4_fst_eq_snd_iff i.castSucc j.castSucc
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left (hopp.mpr rfl), zero_div, ite_eq_left rfl]
        · rw [ite_eq_right (mt (Fin.castSucc_inj.mp ∘ hopp.mp) hij), ite_eq_right hij]
      · simp [wRep, triRightEquiv, wAug, triAugWeight]
      · simp [wRep, triRightEquiv, wAug, triAugWeight]
      · rfl
    rw [hw_eq] at hp
    have hc := matchingGenFun_congr (triRightEquiv W).symm wRep
    simp only [Equiv.symm_symm] at hc
    exact hc.symm.trans hp
  rw [hL, hSpider, hR]

/-- Inverse-factor form of the triangle-with-midpoint spider reduction:
`(triangleSpiderReplace w).matchingGenFun = (1 / 3) * w.matchingGenFun`. -/
theorem triangleSpider_matchingGenFun_inv {W R : Type*} [Field R] [Fintype W] [DecidableEq W]
    (h3 : (3 : R) ≠ 0) (w : EdgeWeight (Fin 4 ⊕ Fin 3 ⊕ W) R)
    (hKK : ∀ i j : Fin 4, w.weight (.inl i) (.inl j) = if i = j then 0 else 1)
    (hKN : ∀ (i : Fin 4) (j : Fin 3),
      w.weight (.inl i) (.inr (.inl j)) = if i = j.castSucc then 1 else 0)
    (hKW : ∀ (i : Fin 4) (x : W), w.weight (.inl i) (.inr (.inr x)) = 0) :
    (triangleSpiderReplace w).matchingGenFun = (1 / 3 : R) * w.matchingGenFun := by
  rw [triangleSpider_matchingGenFun h3 w hKK hKN hKW, ← mul_assoc,
    one_div_mul_cancel h3, one_mul]

end TriangleSpider

end EdgeWeight

end WeightedGraph
