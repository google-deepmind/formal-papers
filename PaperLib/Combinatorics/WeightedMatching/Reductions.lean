/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedMatching.Basic

/-!
# Weighted Perfect Matching Reductions: Cut-Bridge and Vertex Splitting

This module proves the cut-bridge and two-way vertex splitting reduction theorems for weighted
perfect matching generating functions:

* **Cut-Bridge Lemma** (`WeightedGraph.EdgeWeight.matchingGenFun_cutBridge_of_even`,
  `WeightedGraph.EdgeWeight.matchingGenFun_cutBridge_of_odd`): factorization of `matchingGenFun`
  across a cut `A ⊕ B` bridged by a single active edge `(a₀, b₀)`.
* **2-Way Vertex Splitting Lemma** (`WeightedGraph.EdgeWeight.matchingGenFun_splitVertex`):
  invariance of `matchingGenFun` when splitting a vertex `v₀` along a Boolean partition
  `part : V → Bool` into a length-2 path `v_true - s - v_false`.
* **Concrete evaluation witness** (`WeightedGraph.matchingGenFun_toEdgeWeight_top_fin_four`).

## References

* L. Lovász and M. D. Plummer, *Matching Theory*, North-Holland, 1986.
* M. E. Fisher, *On the dimer solution of planar Ising models*, J. Math. Phys. 7 (1966),
  1776–1781.
* Aidan Dunkelberg, *One and Seven-Eighths Divisibility Problems of Propp*, arXiv:2609.38493
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace WeightedGraph

section Helpers

private lemma dite_eq_left_of {P : Prop} [Decidable P] {α : Sort*}
    {t : P → α} {e : ¬P → α} (h : P) :
    dite P t e = t h := by
  split_ifs
  rfl

private lemma dite_eq_right_of {P : Prop} [Decidable P] {α : Sort*}
    {t : P → α} {e : ¬P → α} (h : ¬P) :
    dite P t e = e h := by
  split_ifs
  rfl

private lemma ite_eq_left_of {P : Prop} [Decidable P] {α : Sort*}
    {t e : α} (h : P) :
    ite P t e = t := by
  split_ifs
  rfl

private lemma ite_eq_right_of {P : Prop} [Decidable P] {α : Sort*}
    {t e : α} (h : ¬P) :
    ite P t e = e := by
  split_ifs
  rfl

private lemma disjoint_map_inl_inr {A' B' A B : Type*}
    (embA : A' ↪ A ⊕ B) (embB : B' ↪ A ⊕ B)
    (hA : ∀ x, ∃ a, embA x = .inl a) (hB : ∀ y, ∃ b, embB y = .inr b)
    (s : Finset (Sym2 A')) (t : Finset (Sym2 B')) :
    Disjoint (s.map embA.sym2Map) (t.map embB.sym2Map) := by
  classical
  refine Finset.disjoint_left.mpr fun e h₁ h₂ ↦ ?_
  obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp h₁
  obtain ⟨e₂, _, heq⟩ := Finset.mem_map.mp h₂
  induction e₁ using Sym2.ind with | _ x₁ y₁ =>
  induction e₂ using Sym2.ind with | _ x₂ y₂ =>
  obtain ⟨a₁, ha₁⟩ := hA x₁
  obtain ⟨b₂, hb₂⟩ := hB x₂
  simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨h, _⟩ | ⟨_, h2⟩
  · have h' : embA x₁ = embB x₂ := h.symm
    rw [ha₁, hb₂] at h'
    exact Sum.inl_ne_inr h'
  · obtain ⟨b₁, hb₁⟩ := hB y₂
    have h' : embA x₁ = embB y₂ := h2.symm
    rw [ha₁, hb₁] at h'
    exact Sum.inl_ne_inr h'

private def cutRestrictInl {A B : Type*} (μ : TauCeti.PerfectMatching (A ⊕ B))
    (h : ∀ a, (μ.val (.inl a)).isLeft) : TauCeti.PerfectMatching A :=
  TauCeti.PerfectMatching.ofInvolutive
    (f := fun a ↦ (μ.val (.inl a)).getLeft (h a))
    (fun a ↦ by
      rcases hx : μ.val (.inl a) with a' | b'
      · have hinl : μ.val (.inl ((μ.val (.inl a)).getLeft (h a))) = .inl a := by
          rw [(Sum.getLeft_eq_iff _).mpr hx]
          exact μ.apply_eq_of_apply_eq hx
        exact (Sum.getLeft_eq_iff _).mpr hinl
      · have ha := h a
        simp [hx] at ha)
    (fun a heq ↦ μ.apply_ne (.inl a) ((Sum.getLeft_eq_iff _).mp heq))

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

private def cutSumEquiv {A B : Type*} :
    TauCeti.PerfectMatching A × TauCeti.PerfectMatching B ≃
      {μ : TauCeti.PerfectMatching (A ⊕ B) // ∀ b, (μ.val (.inr b)).isRight} where
  toFun p := ⟨TauCeti.PerfectMatching.sum p.1 p.2, fun b ↦ by simp⟩
  invFun μ := ⟨μ.val.restrictInl μ.property, cutRestrictInr μ.val μ.property⟩
  left_inv p := by
    refine Prod.ext (Subtype.ext (Equiv.ext fun a ↦ ?_)) (Subtype.ext (Equiv.ext fun b ↦ ?_))
    · dsimp only
      exact Sum.inl.inj
        (((TauCeti.PerfectMatching.sum p.1 p.2).inl_restrictInl_val (fun b ↦ by simp) a).trans
          (TauCeti.PerfectMatching.sum_val_inl p.1 p.2 a))
    · dsimp only
      exact Sum.inr.inj ((cutInr_restrictInr_val
        (TauCeti.PerfectMatching.sum p.1 p.2) (fun b ↦ by simp) b).trans
        (TauCeti.PerfectMatching.sum_val_inr p.1 p.2 b))
  right_inv μ := by
    refine Subtype.ext (Subtype.ext (Equiv.ext fun x ↦ ?_))
    dsimp only
    rcases x with a | b
    · rw [TauCeti.PerfectMatching.sum_val_inl]
      exact μ.val.inl_restrictInl_val μ.property a
    · rw [TauCeti.PerfectMatching.sum_val_inr]
      exact cutInr_restrictInr_val μ.val μ.property b

end Helpers

namespace EdgeWeight

section CutBridgeAndSplit

variable {A B V R : Type*} [CommSemiring R]

private def restrictComplInl (a₀ : A) (b₀ : B) (μ : TauCeti.PerfectMatching (A ⊕ B))
    (ha₀ : μ.val (.inl a₀) = .inr b₀) (hleft : ∀ a ≠ a₀, (μ.val (.inl a)).isLeft) :
    TauCeti.PerfectMatching {a : A // a ≠ a₀} :=
  TauCeti.PerfectMatching.ofInvolutive
    (f := fun x : {a : A // a ≠ a₀} ↦
      ⟨(μ.val (.inl x.val)).getLeft (hleft x.val x.property), fun heq ↦ by
        have hinl : μ.val (.inl x.val) = Sum.inl a₀ := (Sum.getLeft_eq_iff _).mp heq
        have hback := μ.apply_eq_of_apply_eq hinl
        rw [ha₀] at hback
        exact Sum.inl_ne_inr hback.symm⟩)
    (fun ⟨a, ha⟩ ↦ Subtype.ext (by
      rcases hx : μ.val (.inl a) with a' | b'
      · have h1 : (μ.val (.inl a)).getLeft (hleft a ha) = a' := (Sum.getLeft_eq_iff _).mpr hx
        have hinl : μ.val (.inl ((μ.val (.inl a)).getLeft (hleft a ha))) = .inl a := by
          rw [h1]
          exact μ.apply_eq_of_apply_eq hx
        exact (Sum.getLeft_eq_iff _).mpr hinl
      · have hl := hleft a ha
        simp [hx] at hl))
    (fun ⟨a, ha⟩ heq ↦
      μ.apply_ne (.inl a)
        ((Sum.getLeft_eq_iff _).mp (congrArg (fun x : {a : A // a ≠ a₀} ↦ x.val) heq)))

private lemma matchingWeight_cutBridge_even_aux [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (w : EdgeWeight (A ⊕ B) R) (a₀ : A) (b₀ : B)
    (hcross : ∀ a b, (a ≠ a₀ ∨ b ≠ b₀) → w.weight (.inl a) (.inr b) = 0)
    (hA : Even (Fintype.card A)) (μ : TauCeti.PerfectMatching (A ⊕ B))
    (hnot : ¬ ∀ b, (μ.val (.inr b)).isRight) :
    w.matchingWeight μ = 0 := by
  push Not at hnot
  obtain ⟨b₁, hb₁⟩ := hnot
  rcases hx : μ.val (.inr b₁) with a₁ | b'
  · by_cases hab : a₁ ≠ a₀ ∨ b₁ ≠ b₀
    · exact Finset.prod_eq_zero (μ.self_mem_edgeFinset (.inr b₁))
        (by simp only [evalSym2_mk, hx]; rw [w.weight_symm]; exact hcross a₁ b₁ hab)
    · push Not at hab
      rcases hab with ⟨rfl, rfl⟩
      have ha₀ : μ.val (.inl a₁) = .inr b₁ := μ.apply_eq_of_apply_eq hx
      by_cases hleft : ∀ a ≠ a₁, (μ.val (.inl a)).isLeft
      · have hodd : Odd (Fintype.card {a : A // a ≠ a₁}) := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          have hpos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a₁⟩
          obtain ⟨k, hk⟩ := hA
          exact ⟨k - 1, by omega⟩
        exact False.elim ((TauCeti.isEmpty_perfectMatching_of_not_even
          (Nat.not_even_iff_odd.mpr hodd)).false (restrictComplInl a₁ b₁ μ ha₀ hleft))
      · push Not at hleft
        obtain ⟨a₂, ha₂, hnotl⟩ := hleft
        rcases hy : μ.val (.inl a₂) with a' | b₂
        · simp [hy] at hnotl
        · exact Finset.prod_eq_zero (μ.self_mem_edgeFinset (.inl a₂))
            (by simp [hy, hcross a₂ b₂ (Or.inl ha₂)])
  · simp [hx] at hb₁

/-- **Cut-Bridge Lemma (even case)**: if `w : EdgeWeight (A ⊕ B) R` has at most one nonzero
crossing pair `(a₀, b₀)` and `Fintype.card A` is even, then `w.matchingGenFun` factors as
`w.restrictInl.matchingGenFun * w.restrictInr.matchingGenFun`. -/
theorem matchingGenFun_cutBridge_of_even [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (w : EdgeWeight (A ⊕ B) R) (a₀ : A) (b₀ : B)
    (hcross : ∀ a b, (a ≠ a₀ ∨ b ≠ b₀) → w.weight (.inl a) (.inr b) = 0)
    (hA : Even (Fintype.card A)) :
    w.matchingGenFun = w.restrictInl.matchingGenFun * w.restrictInr.matchingGenFun := by
  classical
  rw [matchingGenFun_def, ← Fintype.sum_subtype_add_sum_subtype
    (fun μ : TauCeti.PerfectMatching (A ⊕ B) ↦ ∀ b, (μ.val (.inr b)).isRight)]
  have hzero : ∑ μ : {μ : TauCeti.PerfectMatching (A ⊕ B) //
      ¬ ∀ b, (μ.val (.inr b)).isRight},
      w.matchingWeight μ.val = 0 :=
    Fintype.sum_eq_zero _ fun μ ↦ matchingWeight_cutBridge_even_aux w a₀ b₀ hcross hA μ.val
        μ.property
  rw [hzero, add_zero]
  have hsum : (∑ μ : {μ : TauCeti.PerfectMatching (A ⊕ B) // ∀ b, (μ.val (.inr b)).isRight},
      w.matchingWeight μ.val) =
      ∑ p : TauCeti.PerfectMatching A × TauCeti.PerfectMatching B,
        w.restrictInl.matchingWeight p.1 * w.restrictInr.matchingWeight p.2 := by
    refine Fintype.sum_equiv cutSumEquiv.symm _ _ fun μ ↦ ?_
    have h1 : w.matchingWeight (TauCeti.PerfectMatching.sum (μ.val.restrictInl μ.property)
        (cutRestrictInr μ.val μ.property)) =
        w.restrictInl.matchingWeight (μ.val.restrictInl μ.property) *
          w.restrictInr.matchingWeight (cutRestrictInr μ.val μ.property) := by
      have hdisj := disjoint_map_inl_inr Function.Embedding.inl Function.Embedding.inr
        (fun a ↦ ⟨a, rfl⟩) (fun b ↦ ⟨b, rfl⟩)
        (μ.val.restrictInl μ.property).edgeFinset (cutRestrictInr μ.val μ.property).edgeFinset
      have hinl : ∀ z : Sym2 A,
          w.evalSym2 (Sym2.map (fun x ↦ Sum.inl x) z) = w.restrictInl.evalSym2 z :=
        fun z ↦ (w.restrictInl_evalSym2 z).symm
      have hinr : ∀ z : Sym2 B,
          w.evalSym2 (Sym2.map (fun x ↦ Sum.inr x) z) = w.restrictInr.evalSym2 z :=
        fun z ↦ (w.restrictInr_evalSym2 z).symm
      rw [matchingWeight_def, TauCeti.PerfectMatching.edgeFinset_sum,
        Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
      simp_rw [Function.Embedding.sym2Map_apply, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply, hinl, hinr, matchingWeight_def]
    have h2 : TauCeti.PerfectMatching.sum (μ.val.restrictInl μ.property)
        (cutRestrictInr μ.val μ.property) = μ.val :=
      congrArg Subtype.val (cutSumEquiv.right_inv μ)
    rwa [h2] at h1
  rw [hsum, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, matchingGenFun_def]

private def IsSingleBridge (a₀ : A) (b₀ : B) (μ : TauCeti.PerfectMatching (A ⊕ B)) : Prop :=
  μ.val (.inl a₀) = .inr b₀ ∧
    (∀ a ≠ a₀, (μ.val (.inl a)).isLeft) ∧
    (∀ b ≠ b₀, (μ.val (.inr b)).isRight)

private lemma matchingWeight_cutBridge_odd_aux [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (w : EdgeWeight (A ⊕ B) R) (a₀ : A) (b₀ : B)
    (hcross : ∀ a b, (a ≠ a₀ ∨ b ≠ b₀) → w.weight (.inl a) (.inr b) = 0)
    (hA : Odd (Fintype.card A)) (μ : TauCeti.PerfectMatching (A ⊕ B))
    (hnot : ¬ IsSingleBridge a₀ b₀ μ) :
    w.matchingWeight μ = 0 := by
  by_cases hall : ∀ a, (μ.val (.inl a)).isLeft
  · exact False.elim ((TauCeti.isEmpty_perfectMatching_of_not_even
      (Nat.not_even_iff_odd.mpr hA)).false (cutRestrictInl μ hall))
  · push Not at hall
    obtain ⟨a₁, ha₁⟩ := hall
    rcases hx : μ.val (.inl a₁) with a' | b₁
    · simp [hx] at ha₁
    · by_cases hab : a₁ ≠ a₀ ∨ b₁ ≠ b₀
      · exact Finset.prod_eq_zero (μ.self_mem_edgeFinset (.inl a₁))
          (by simp [hx, hcross a₁ b₁ hab])
      · push Not at hab
        rcases hab with ⟨rfl, rfl⟩
        rw [IsSingleBridge, not_and_or, not_and_or] at hnot
        rcases hnot with h1 | h2 | h3
        · exact False.elim (h1 hx)
        · push Not at h2
          obtain ⟨a₂, ha₂, hnotl⟩ := h2
          rcases hy : μ.val (.inl a₂) with a'' | b₂
          · simp [hy] at hnotl
          · exact Finset.prod_eq_zero (μ.self_mem_edgeFinset (.inl a₂))
              (by simp [hy, hcross a₂ b₂ (Or.inl ha₂)])
        · push Not at h3
          obtain ⟨b₂, hb₂, hnotr⟩ := h3
          rcases hy : μ.val (.inr b₂) with a₂ | b''
          · exact Finset.prod_eq_zero (μ.self_mem_edgeFinset (.inr b₂))
              (by simp only [evalSym2_mk, hy]; rw [w.weight_symm]; exact hcross a₂ b₂ (Or.inr hb₂))
          · simp [hy] at hnotr

private def singleBridgeFun [DecidableEq A] [DecidableEq B] (a₀ : A) (b₀ : B)
    (μA : TauCeti.PerfectMatching {a : A // a ≠ a₀})
    (μB : TauCeti.PerfectMatching {b : B // b ≠ b₀}) : A ⊕ B → A ⊕ B
  | .inl a => if h : a = a₀ then .inr b₀ else .inl (μA.val ⟨a, h⟩).val
  | .inr b => if h : b = b₀ then .inl a₀ else .inr (μB.val ⟨b, h⟩).val

private lemma singleBridgeFun_involutive [DecidableEq A] [DecidableEq B] (a₀ : A) (b₀ : B)
    (μA : TauCeti.PerfectMatching {a : A // a ≠ a₀})
    (μB : TauCeti.PerfectMatching {b : B // b ≠ b₀}) :
    Function.Involutive (singleBridgeFun a₀ b₀ μA μB) := by
  intro x
  rcases x with a | b
  · by_cases ha : a = a₀
    · subst ha; simp [singleBridgeFun]
    · have hne : (μA.val ⟨a, ha⟩).val ≠ a₀ := (μA.val ⟨a, ha⟩).property
      simp [singleBridgeFun, ha, hne]
  · by_cases hb : b = b₀
    · subst hb; simp [singleBridgeFun]
    · have hne : (μB.val ⟨b, hb⟩).val ≠ b₀ := (μB.val ⟨b, hb⟩).property
      simp [singleBridgeFun, hb, hne]

private lemma singleBridgeFun_ne [DecidableEq A] [DecidableEq B] (a₀ : A) (b₀ : B)
    (μA : TauCeti.PerfectMatching {a : A // a ≠ a₀})
    (μB : TauCeti.PerfectMatching {b : B // b ≠ b₀}) (x : A ⊕ B) :
    singleBridgeFun a₀ b₀ μA μB x ≠ x := by
  rcases x with a | b
  · by_cases ha : a = a₀
    · subst ha; simp [singleBridgeFun]
    · simp only [singleBridgeFun, dite_eq_right_of ha]
      intro heq
      exact μA.apply_ne ⟨a, ha⟩ (Subtype.ext (Sum.inl.inj heq))
  · by_cases hb : b = b₀
    · subst hb; simp [singleBridgeFun]
    · simp only [singleBridgeFun, dite_eq_right_of hb]
      intro heq
      exact μB.apply_ne ⟨b, hb⟩ (Subtype.ext (Sum.inr.inj heq))

private def restrictComplInr (a₀ : A) (b₀ : B) (μ : TauCeti.PerfectMatching (A ⊕ B))
    (hb₀ : μ.val (.inr b₀) = .inl a₀) (hright : ∀ b ≠ b₀, (μ.val (.inr b)).isRight) :
    TauCeti.PerfectMatching {b : B // b ≠ b₀} :=
  TauCeti.PerfectMatching.ofInvolutive
    (f := fun y : {b : B // b ≠ b₀} ↦
      ⟨(μ.val (.inr y.val)).getRight (hright y.val y.property), fun heq ↦ by
        have hinr : μ.val (.inr y.val) = Sum.inr b₀ := (Sum.getRight_eq_iff _).mp heq
        have hback := μ.apply_eq_of_apply_eq hinr
        rw [hb₀] at hback
        exact Sum.inr_ne_inl hback.symm⟩)
    (fun ⟨b, hb⟩ ↦ Subtype.ext (by
      rcases hx : μ.val (.inr b) with a' | b'
      · have hr := hright b hb
        simp [hx] at hr
      · have h1 : (μ.val (.inr b)).getRight (hright b hb) = b' := (Sum.getRight_eq_iff _).mpr hx
        have hinr : μ.val (.inr ((μ.val (.inr b)).getRight (hright b hb))) = .inr b := by
          rw [h1]
          exact μ.apply_eq_of_apply_eq hx
        exact (Sum.getRight_eq_iff _).mpr hinr))
    (fun ⟨b, hb⟩ heq ↦
      μ.apply_ne (.inr b)
        ((Sum.getRight_eq_iff _).mp (congrArg (fun y : {b : B // b ≠ b₀} ↦ y.val) heq)))

private lemma restrictComplInl_val (a₀ : A) (b₀ : B) (μ : TauCeti.PerfectMatching (A ⊕ B))
    (ha₀ : μ.val (.inl a₀) = .inr b₀) (hleft : ∀ a ≠ a₀, (μ.val (.inl a)).isLeft)
    (x : {a : A // a ≠ a₀}) :
    (restrictComplInl a₀ b₀ μ ha₀ hleft).val x =
      ⟨(μ.val (.inl x.val)).getLeft (hleft x.val x.property), fun heq ↦ by
        have hinl : μ.val (.inl x.val) = Sum.inl a₀ := (Sum.getLeft_eq_iff _).mp heq
        have hback := μ.apply_eq_of_apply_eq hinl
        rw [ha₀] at hback
        exact Sum.inl_ne_inr hback.symm⟩ :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ x

private lemma restrictComplInr_val (a₀ : A) (b₀ : B) (μ : TauCeti.PerfectMatching (A ⊕ B))
    (hb₀ : μ.val (.inr b₀) = .inl a₀) (hright : ∀ b ≠ b₀, (μ.val (.inr b)).isRight)
    (y : {b : B // b ≠ b₀}) :
    (restrictComplInr a₀ b₀ μ hb₀ hright).val y =
      ⟨(μ.val (.inr y.val)).getRight (hright y.val y.property), fun heq ↦ by
        have hinr : μ.val (.inr y.val) = Sum.inr b₀ := (Sum.getRight_eq_iff _).mp heq
        have hback := μ.apply_eq_of_apply_eq hinr
        rw [hb₀] at hback
        exact Sum.inr_ne_inl hback.symm⟩ :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ y

private def singleBridgeForward [DecidableEq A] [DecidableEq B] (a₀ : A) (b₀ : B)
    (p : TauCeti.PerfectMatching {a : A // a ≠ a₀} × TauCeti.PerfectMatching {b : B // b ≠ b₀}) :
    {μ : TauCeti.PerfectMatching (A ⊕ B) // IsSingleBridge a₀ b₀ μ} :=
  ⟨TauCeti.PerfectMatching.ofInvolutive (singleBridgeFun_involutive a₀ b₀ p.1 p.2)
    (singleBridgeFun_ne a₀ b₀ p.1 p.2),
    ⟨(TauCeti.PerfectMatching.ofInvolutive_apply _ _ (.inl a₀ : A ⊕ B)).trans
       (by simp [singleBridgeFun]),
     fun a ha ↦ by
       rw [TauCeti.PerfectMatching.ofInvolutive_apply, singleBridgeFun, dite_eq_right_of ha]
       rfl,
     fun b hb ↦ by
       rw [TauCeti.PerfectMatching.ofInvolutive_apply, singleBridgeFun, dite_eq_right_of hb]
       rfl⟩⟩

private lemma singleBridgeForward_val [DecidableEq A] [DecidableEq B] (a₀ : A) (b₀ : B)
    (p : TauCeti.PerfectMatching {a : A // a ≠ a₀} × TauCeti.PerfectMatching {b : B // b ≠ b₀})
    (x : A ⊕ B) :
    (singleBridgeForward a₀ b₀ p).val.val x = singleBridgeFun a₀ b₀ p.1 p.2 x :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ x

private def singleBridgeEquiv [DecidableEq A] [DecidableEq B] (a₀ : A) (b₀ : B) :
    TauCeti.PerfectMatching {a : A // a ≠ a₀} × TauCeti.PerfectMatching {b : B // b ≠ b₀} ≃
      {μ : TauCeti.PerfectMatching (A ⊕ B) // IsSingleBridge a₀ b₀ μ} where
  toFun := singleBridgeForward a₀ b₀
  invFun μ :=
    ⟨restrictComplInl a₀ b₀ μ.val μ.property.1 μ.property.2.1,
     restrictComplInr a₀ b₀ μ.val (μ.val.apply_eq_of_apply_eq μ.property.1) μ.property.2.2⟩
  left_inv := fun ⟨μA, μB⟩ ↦ by
    refine Prod.ext (Subtype.ext (Equiv.ext fun ⟨a, ha⟩ ↦ Subtype.ext ?_))
      (Subtype.ext (Equiv.ext fun ⟨b, hb⟩ ↦ Subtype.ext ?_))
    · rw [restrictComplInl_val]
      have hval : (singleBridgeForward a₀ b₀ (μA, μB)).val.val (.inl a) =
          .inl (μA.val ⟨a, ha⟩).val := by
        rw [singleBridgeForward_val, singleBridgeFun, dite_eq_right_of ha]
      exact (Sum.getLeft_eq_iff _).mpr hval
    · rw [restrictComplInr_val]
      have hval : (singleBridgeForward a₀ b₀ (μA, μB)).val.val (.inr b) =
          .inr (μB.val ⟨b, hb⟩).val := by
        rw [singleBridgeForward_val, singleBridgeFun, dite_eq_right_of hb]
      exact (Sum.getRight_eq_iff _).mpr hval
  right_inv := fun ⟨μ, hμ⟩ ↦ by
    refine Subtype.ext (Subtype.ext (Equiv.ext fun x ↦ ?_))
    rw [singleBridgeForward_val]
    rcases x with a | b
    · by_cases ha : a = a₀
      · subst ha
        dsimp [singleBridgeFun]
        rw [dite_eq_left_of rfl]
        exact hμ.1.symm
      · dsimp [singleBridgeFun]
        rw [dite_eq_right_of ha, restrictComplInl_val]
        exact Sum.inl_getLeft (μ.val (.inl a)) (hμ.2.1 a ha)
    · by_cases hb : b = b₀
      · subst hb
        dsimp [singleBridgeFun]
        rw [dite_eq_left_of rfl]
        exact (μ.apply_eq_of_apply_eq hμ.1).symm
      · dsimp [singleBridgeFun]
        rw [dite_eq_right_of hb, restrictComplInr_val]
        exact Sum.inr_getRight (μ.val (.inr b)) (hμ.2.2 b hb)

@[simp]
private theorem singleBridgeEquiv_val [DecidableEq A] [DecidableEq B] (a₀ : A) (b₀ : B)
    (μA : TauCeti.PerfectMatching {a : A // a ≠ a₀})
    (μB : TauCeti.PerfectMatching {b : B // b ≠ b₀}) (x : A ⊕ B) :
    (singleBridgeEquiv a₀ b₀ (μA, μB)).val.val x = singleBridgeFun a₀ b₀ μA μB x :=
  singleBridgeForward_val a₀ b₀ (μA, μB) x

private lemma singleBridgeFun_inl_ne [DecidableEq A] [DecidableEq B] (a₀ : A) (b₀ : B)
    (μA : TauCeti.PerfectMatching {a : A // a ≠ a₀})
    (μB : TauCeti.PerfectMatching {b : B // b ≠ b₀}) {a : A} (ha : a ≠ a₀) :
    singleBridgeFun a₀ b₀ μA μB (.inl a) = .inl (μA.val ⟨a, ha⟩).val :=
  dite_eq_right_of ha

private lemma singleBridgeFun_inr_ne [DecidableEq A] [DecidableEq B] (a₀ : A) (b₀ : B)
    (μA : TauCeti.PerfectMatching {a : A // a ≠ a₀})
    (μB : TauCeti.PerfectMatching {b : B // b ≠ b₀}) {b : B} (hb : b ≠ b₀) :
    singleBridgeFun a₀ b₀ μA μB (.inr b) = .inr (μB.val ⟨b, hb⟩).val :=
  dite_eq_right_of hb

private lemma erase_edgeFinset_singleBridgeEquiv [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (a₀ : A) (b₀ : B)
    (μA : TauCeti.PerfectMatching {a : A // a ≠ a₀})
    (μB : TauCeti.PerfectMatching {b : B // b ≠ b₀})
    (embA : {a : A // a ≠ a₀} ↪ A ⊕ B) (embB : {b : B // b ≠ b₀} ↪ A ⊕ B)
    (hA : ∀ x, embA x = .inl x.val) (hB : ∀ y, embB y = .inr y.val) :
    (singleBridgeEquiv a₀ b₀ (μA, μB)).val.edgeFinset.erase s(.inl a₀, .inr b₀) =
      μA.edgeFinset.map embA.sym2Map ∪ μB.edgeFinset.map embB.sym2Map := by
  let μ := (singleBridgeEquiv a₀ b₀ (μA, μB)).val
  ext e
  rw [Finset.mem_erase, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨hne, he⟩
    obtain ⟨x, rfl⟩ := (μ.mem_edgeFinset_iff e).mp he
    rcases x with a | b
    · by_cases ha : a = a₀
      · subst ha
        have hμx : μ.val (.inl a) = .inr b₀ := by simp [μ, singleBridgeFun]
        exact False.elim (hne (congrArg (s(.inl a, ·)) hμx))
      · refine Or.inl ⟨s(⟨a, ha⟩, μA.val ⟨a, ha⟩), μA.self_mem_edgeFinset _, ?_⟩
        rw [Function.Embedding.sym2Map_apply, Sym2.map_mk, hA, hA]
        have hμx : μ.val (.inl a) = .inl (μA.val ⟨a, ha⟩).val := by
          rw [singleBridgeEquiv_val, singleBridgeFun_inl_ne a₀ b₀ μA μB ha]
        rw [hμx]
    · by_cases hb : b = b₀
      · subst hb
        have hμx : μ.val (.inr b) = .inl a₀ := by simp [μ, singleBridgeFun]
        exact False.elim (hne (by rw [hμx, Sym2.eq_swap]))
      · refine Or.inr ⟨s(⟨b, hb⟩, μB.val ⟨b, hb⟩), μB.self_mem_edgeFinset _, ?_⟩
        rw [Function.Embedding.sym2Map_apply, Sym2.map_mk, hB, hB]
        have hμx : μ.val (.inr b) = .inr (μB.val ⟨b, hb⟩).val := by
          rw [singleBridgeEquiv_val, singleBridgeFun_inr_ne a₀ b₀ μA μB hb]
        rw [hμx]
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · obtain ⟨⟨a, ha⟩, rfl⟩ := (μA.mem_edgeFinset_iff z).mp hz
      refine ⟨?_, ?_⟩
      · intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [hA] at h2
          exact Sum.inl_ne_inr h2
        · rw [hA] at h1
          exact Sum.inl_ne_inr h1
      · rw [Function.Embedding.sym2Map_apply, Sym2.map_mk, μ.mk_mem_edgeFinset_iff, hA, hA]
        rw [singleBridgeEquiv_val, singleBridgeFun_inl_ne a₀ b₀ μA μB ha]
    · obtain ⟨⟨b, hb⟩, rfl⟩ := (μB.mem_edgeFinset_iff z).mp hz
      refine ⟨?_, ?_⟩
      · intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [hB] at h1
          exact Sum.inr_ne_inl h1
        · rw [hB] at h2
          exact Sum.inr_ne_inl h2
      · rw [Function.Embedding.sym2Map_apply, Sym2.map_mk, μ.mk_mem_edgeFinset_iff, hB, hB]
        rw [singleBridgeEquiv_val, singleBridgeFun_inr_ne a₀ b₀ μA μB hb]

/-- **Cut-Bridge Lemma (odd case)**: if `w : EdgeWeight (A ⊕ B) R` has at most one nonzero
crossing pair `(a₀, b₀)` and `Fintype.card A` is odd, then `w.matchingGenFun` equals
`w.weight (.inl a₀) (.inr b₀) * (w.restrictInlSubtype {a // a ≠ a₀}).matchingGenFun *
(w.restrictInrSubtype {b // b ≠ b₀}).matchingGenFun`. -/
theorem matchingGenFun_cutBridge_of_odd [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (w : EdgeWeight (A ⊕ B) R) (a₀ : A) (b₀ : B)
    (hcross : ∀ a b, (a ≠ a₀ ∨ b ≠ b₀) → w.weight (.inl a) (.inr b) = 0)
    (hA : Odd (Fintype.card A)) :
    w.matchingGenFun =
      w.weight (.inl a₀) (.inr b₀) *
        (w.restrictInlSubtype {a // a ≠ a₀}).matchingGenFun *
        (w.restrictInrSubtype {b // b ≠ b₀}).matchingGenFun := by
  classical
  rw [matchingGenFun_def, ← Fintype.sum_subtype_add_sum_subtype
    (fun μ : TauCeti.PerfectMatching (A ⊕ B) ↦ IsSingleBridge a₀ b₀ μ)]
  have hzero : ∑ μ : {μ : TauCeti.PerfectMatching (A ⊕ B) // ¬ IsSingleBridge a₀ b₀ μ},
      w.matchingWeight μ.val = 0 :=
    Fintype.sum_eq_zero _ fun μ ↦ matchingWeight_cutBridge_odd_aux w a₀ b₀ hcross hA μ.val
        μ.property
  rw [hzero, add_zero]
  let embA : {a : A // a ≠ a₀} ↪ A ⊕ B :=
    ⟨fun x ↦ .inl x.val, fun _ _ h ↦ Subtype.ext (Sum.inl.inj h)⟩
  let embB : {b : B // b ≠ b₀} ↪ A ⊕ B :=
    ⟨fun y ↦ .inr y.val, fun _ _ h ↦ Subtype.ext (Sum.inr.inj h)⟩
  have hsum : (∑ μ : {μ : TauCeti.PerfectMatching (A ⊕ B) // IsSingleBridge a₀ b₀ μ},
      w.matchingWeight μ.val) =
      ∑ p : TauCeti.PerfectMatching {a : A // a ≠ a₀} ×
          TauCeti.PerfectMatching {b : B // b ≠ b₀},
        w.weight (.inl a₀) (.inr b₀) *
          (w.restrictInlSubtype {a // a ≠ a₀}).matchingWeight p.1 *
          (w.restrictInrSubtype {b // b ≠ b₀}).matchingWeight p.2 := by
    refine (Fintype.sum_equiv (singleBridgeEquiv a₀ b₀) _ _ fun ⟨μA, μB⟩ ↦ ?_).symm
    let μ := (singleBridgeEquiv a₀ b₀ (μA, μB)).val
    have he₀ : s(.inl a₀, .inr b₀) ∈ μ.edgeFinset :=
      (μ.mk_mem_edgeFinset_iff _ _).mpr (by simp [μ, singleBridgeFun])
    have hdisj := disjoint_map_inl_inr embA embB
      (fun x ↦ ⟨x.val, rfl⟩) (fun y ↦ ⟨y.val, rfl⟩) μA.edgeFinset μB.edgeFinset
    have hA_prod : (∏ e ∈ μA.edgeFinset.map embA.sym2Map, w.evalSym2 e) =
        (w.restrictInlSubtype {a // a ≠ a₀}).matchingWeight μA := by
      rw [Finset.prod_map, matchingWeight_def]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y => simp [embA]; rfl
    have hB_prod : (∏ e ∈ μB.edgeFinset.map embB.sym2Map, w.evalSym2 e) =
        (w.restrictInrSubtype {b // b ≠ b₀}).matchingWeight μB := by
      rw [Finset.prod_map, matchingWeight_def]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y => simp [embB]; rfl
    refine Eq.symm ?_
    rw [matchingWeight_def, ← Finset.mul_prod_erase μ.edgeFinset _ he₀,
      erase_edgeFinset_singleBridgeEquiv a₀ b₀ μA μB embA embB (fun _ ↦ rfl) (fun _ ↦ rfl),
      Finset.prod_union hdisj, hA_prod, hB_prod, evalSym2_mk, ← mul_assoc]
  rw [hsum, Fintype.sum_prod_type]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul, matchingGenFun_def]
  rw [mul_assoc]

private def IsSplitMatch (v₀ : V) (part : V → Bool)
    (μ' : TauCeti.PerfectMatching ({u : V // u ≠ v₀} ⊕ Bool ⊕ Unit)) : Prop :=
  ∃ b : Bool, ∃ u₀ : {u : V // u ≠ v₀},
    μ'.val (.inr (.inr ())) = .inr (.inl b) ∧
    μ'.val (.inr (.inl (!b))) = .inl u₀ ∧
    part u₀.val = !b

private lemma matchingWeight_splitVertex_of_not [Fintype V] [DecidableEq V]
    (w : EdgeWeight V R) (v₀ : V) (part : V → Bool)
    (μ' : TauCeti.PerfectMatching ({u : V // u ≠ v₀} ⊕ Bool ⊕ Unit))
    (hnot : ¬ IsSplitMatch v₀ part μ') :
    (w.splitVertex v₀ part).matchingWeight μ' = 0 := by
  rcases hs : μ'.val (.inr (.inr ())) with u | (b | ⟨⟩)
  · exact Finset.prod_eq_zero (μ'.self_mem_edgeFinset (.inr (.inr ()))) (by simp [hs])
  · rcases hnb : μ'.val (.inr (.inl (!b))) with u₀ | (b' | ⟨⟩)
    · by_cases hp : part u₀.val = !b
      · exact False.elim (hnot ⟨b, u₀, hs, hnb, hp⟩)
      · exact Finset.prod_eq_zero (μ'.self_mem_edgeFinset (.inr (.inl (!b))))
          (by simp [hnb, hp])
    · exact Finset.prod_eq_zero (μ'.self_mem_edgeFinset (.inr (.inl (!b)))) (by simp [hnb])
    · have h2 : μ'.val (.inr (.inr ())) = .inr (.inl (!b)) := μ'.apply_eq_of_apply_eq hnb
      have hb : b = !b := Sum.inl.inj (Sum.inr.inj (hs.symm.trans h2))
      exact False.elim (Bool.not_ne_self b hb.symm)
  · exact False.elim (μ'.apply_ne (.inr (.inr ())) hs)

private def splitVertexFun [DecidableEq V] (v₀ : V) (part : V → Bool)
    (μ : TauCeti.PerfectMatching V)
    (x : {u : V // u ≠ v₀} ⊕ Bool ⊕ Unit) :
    {u : V // u ≠ v₀} ⊕ Bool ⊕ Unit :=
  match x with
  | .inl u =>
      if h : u.val = μ.val v₀ then .inr (.inl (part (μ.val v₀)))
      else .inl ⟨μ.val u.val, fun hmv ↦ h (μ.apply_eq_of_apply_eq hmv).symm⟩
  | .inr (.inl b) =>
      if b = part (μ.val v₀) then .inl ⟨μ.val v₀, μ.apply_ne v₀⟩
      else .inr (.inr ())
  | .inr (.inr ()) => .inr (.inl (!(part (μ.val v₀))))

@[simp]
private lemma splitVertexFun_inl [DecidableEq V] (v₀ : V) (part : V → Bool)
    (μ : TauCeti.PerfectMatching V) (u : {u : V // u ≠ v₀}) :
    splitVertexFun v₀ part μ (.inl u) =
      if h : u.val = μ.val v₀ then .inr (.inl (part (μ.val v₀)))
      else .inl ⟨μ.val u.val, fun hmv ↦ h (μ.apply_eq_of_apply_eq hmv).symm⟩ := rfl

@[simp]
private lemma splitVertexFun_sub [DecidableEq V] (v₀ : V) (part : V → Bool)
    (μ : TauCeti.PerfectMatching V) (b : Bool) :
    splitVertexFun v₀ part μ (.inr (.inl b)) =
      if b = part (μ.val v₀) then .inl ⟨μ.val v₀, μ.apply_ne v₀⟩
      else .inr (.inr ()) := rfl

@[simp]
private lemma splitVertexFun_center [DecidableEq V] (v₀ : V) (part : V → Bool)
    (μ : TauCeti.PerfectMatching V) :
    splitVertexFun v₀ part μ (.inr (.inr ())) = .inr (.inl (!(part (μ.val v₀)))) := rfl

private lemma splitVertexFun_involutive [DecidableEq V] (v₀ : V) (part : V → Bool)
    (μ : TauCeti.PerfectMatching V) :
    Function.Involutive (splitVertexFun v₀ part μ) := by
  intro x
  rcases x with u | (b | val)
  · by_cases hu : u.val = μ.val v₀
    · rw [splitVertexFun_inl, dite_eq_left_of hu, splitVertexFun_sub, ite_eq_left_of rfl]
      exact congrArg Sum.inl (Subtype.ext hu.symm)
    · have hmu : μ.val u.val ≠ μ.val v₀ := fun h ↦ u.property (μ.val.injective h)
      simp [hu, hmu]
  · by_cases hb : b = part (μ.val v₀)
    · subst hb; simp
    · have hnb : b = !(part (μ.val v₀)) := Bool.eq_not_of_ne hb
      subst hnb
      simp
  · cases val
    simp

private lemma splitVertexFun_ne [DecidableEq V] (v₀ : V) (part : V → Bool)
    (μ : TauCeti.PerfectMatching V) (x : {u : V // u ≠ v₀} ⊕ Bool ⊕ Unit) :
    splitVertexFun v₀ part μ x ≠ x := by
  rcases x with u | (b | val)
  · by_cases hu : u.val = μ.val v₀
    · simp [hu]
    · rw [splitVertexFun_inl, dite_eq_right_of hu]
      intro heq
      exact μ.apply_ne u.val (congrArg Subtype.val (Sum.inl.inj heq))
  · by_cases hb : b = part (μ.val v₀)
    · simp [hb]
    · simp [hb]
  · cases val
    simp

private lemma splitVertex_left_of_ne (v₀ : V)
    (μ' : TauCeti.PerfectMatching ({u : V // u ≠ v₀} ⊕ Bool ⊕ Unit))
    {b : Bool} {u₀ : {u : V // u ≠ v₀}}
    (hs : μ'.val (.inr (.inr ())) = .inr (.inl b))
    (hnb : μ'.val (.inr (.inl (!b))) = .inl u₀)
    (u : {u : V // u ≠ v₀}) (hu : u ≠ u₀) :
    (μ'.val (.inl u)).isLeft := by
  by_contra hnot
  rcases hx : μ'.val (.inl u) with u' | (b' | val)
  · simp [hx] at hnot
  · by_cases hb' : b' = b
    · rw [hb'] at hx
      have h1 : μ'.val (.inr (.inl b)) = .inl u := μ'.apply_eq_of_apply_eq hx
      have h2 : μ'.val (.inr (.inl b)) = .inr (.inr ()) := μ'.apply_eq_of_apply_eq hs
      exact Sum.inl_ne_inr (h1.symm.trans h2)
    · have hnb' : b' = !b := Bool.eq_not_of_ne hb'
      rw [hnb'] at hx
      have h1 : μ'.val (.inr (.inl (!b))) = .inl u := μ'.apply_eq_of_apply_eq hx
      exact hu (Sum.inl.inj (h1.symm.trans hnb))
  · cases val
    have h1 : μ'.val (.inr (.inr ())) = .inl u := μ'.apply_eq_of_apply_eq hx
    exact Sum.inl_ne_inr (h1.symm.trans hs)

private noncomputable def splitVertexInvFun [DecidableEq V] (v₀ : V)
    (μ' : TauCeti.PerfectMatching ({u : V // u ≠ v₀} ⊕ Bool ⊕ Unit))
    {b : Bool} {u₀ : {u : V // u ≠ v₀}}
    (hs : μ'.val (.inr (.inr ())) = .inr (.inl b))
    (hnb : μ'.val (.inr (.inl (!b))) = .inl u₀) (v : V) : V :=
  if hv : v = v₀ then u₀.val
  else if hu : (⟨v, hv⟩ : {u : V // u ≠ v₀}) = u₀ then v₀
  else ((μ'.val (.inl ⟨v, hv⟩)).getLeft (splitVertex_left_of_ne v₀ μ' hs hnb ⟨v, hv⟩ hu)).val

private lemma splitVertexInvFun_involutive [DecidableEq V] (v₀ : V)
    (μ' : TauCeti.PerfectMatching ({u : V // u ≠ v₀} ⊕ Bool ⊕ Unit))
    {b : Bool} {u₀ : {u : V // u ≠ v₀}}
    (hs : μ'.val (.inr (.inr ())) = .inr (.inl b))
    (hnb : μ'.val (.inr (.inl (!b))) = .inl u₀) :
    Function.Involutive (splitVertexInvFun v₀ μ' hs hnb) := by
  intro v
  by_cases hv : v = v₀
  · dsimp [splitVertexInvFun]
    rw [dite_eq_left_of hv, dite_eq_right_of u₀.property, dite_eq_left_of rfl]
    exact hv.symm
  · by_cases hu : (⟨v, hv⟩ : {u : V // u ≠ v₀}) = u₀
    · dsimp [splitVertexInvFun]
      rw [dite_eq_right_of hv, dite_eq_left_of hu, dite_eq_left_of rfl]
      exact (congrArg Subtype.val hu).symm
    · set w1 := (μ'.val (.inl ⟨v, hv⟩)).getLeft (splitVertex_left_of_ne v₀ μ' hs hnb ⟨v, hv⟩ hu)
      have hinl : μ'.val (.inl ⟨v, hv⟩) = .inl w1 := by
        rcases hx : μ'.val (.inl ⟨v, hv⟩) with a | b'
        · exact congrArg Sum.inl ((Sum.getLeft_eq_iff _).mpr hx).symm
        · exact False.elim (by
            have hl := splitVertex_left_of_ne v₀ μ' hs hnb ⟨v, hv⟩ hu
            simp [hx] at hl)
      have hw1_ne_u₀ : w1 ≠ u₀ := fun heq ↦ Sum.inl_ne_inr
        ((μ'.apply_eq_of_apply_eq (hinl.trans (congrArg Sum.inl heq))).symm.trans
          (μ'.apply_eq_of_apply_eq (x := .inr (.inl (!b))) hnb))
      have hback : μ'.val (.inl w1) = .inl ⟨v, hv⟩ := μ'.apply_eq_of_apply_eq hinl
      have hinner : splitVertexInvFun v₀ μ' hs hnb v = w1.val := by
        dsimp [splitVertexInvFun]
        rw [dite_eq_right_of hv, dite_eq_right_of hu]
      rw [hinner]
      dsimp [splitVertexInvFun]
      rw [dite_eq_right_of w1.property, dite_eq_right_of hw1_ne_u₀]
      exact congrArg (fun x : {u : V // u ≠ v₀} ↦ x.val) ((Sum.getLeft_eq_iff _).mpr hback)

private lemma splitVertexInvFun_ne [DecidableEq V] (v₀ : V)
    (μ' : TauCeti.PerfectMatching ({u : V // u ≠ v₀} ⊕ Bool ⊕ Unit))
    {b : Bool} {u₀ : {u : V // u ≠ v₀}}
    (hs : μ'.val (.inr (.inr ())) = .inr (.inl b))
    (hnb : μ'.val (.inr (.inl (!b))) = .inl u₀) (v : V) :
    splitVertexInvFun v₀ μ' hs hnb v ≠ v := by
  dsimp [splitVertexInvFun]
  by_cases hv : v = v₀
  · rw [dite_eq_left_of hv]
    exact fun heq ↦ u₀.property (heq.trans hv)
  · by_cases hu : (⟨v, hv⟩ : {u : V // u ≠ v₀}) = u₀
    · rw [dite_eq_right_of hv, dite_eq_left_of hu]
      exact Ne.symm hv
    · rw [dite_eq_right_of hv, dite_eq_right_of hu]
      intro heq
      rcases hval : μ'.val (.inl ⟨v, hv⟩) with a | b'
      · have hget : (μ'.val (.inl ⟨v, hv⟩)).getLeft
            (splitVertex_left_of_ne v₀ μ' hs hnb ⟨v, hv⟩ hu) = a :=
          (Sum.getLeft_eq_iff _).mpr hval
        have ha : a = ⟨v, hv⟩ :=
          Subtype.ext ((congrArg (fun x : {u : V // u ≠ v₀} ↦ x.val) hget).symm.trans heq)
        exact μ'.apply_ne (.inl ⟨v, hv⟩) (hval.trans (congrArg Sum.inl ha))
      · exact False.elim (by
          have hl := splitVertex_left_of_ne v₀ μ' hs hnb ⟨v, hv⟩ hu
          simp [hval] at hl)

private noncomputable def splitVertexForward [DecidableEq V] (v₀ : V) (part : V → Bool)
    (μ : TauCeti.PerfectMatching V) :
    {μ' : TauCeti.PerfectMatching ({u : V // u ≠ v₀} ⊕ Bool ⊕ Unit) //
      IsSplitMatch v₀ part μ'} :=
  ⟨TauCeti.PerfectMatching.ofInvolutive (splitVertexFun_involutive v₀ part μ)
    (splitVertexFun_ne v₀ part μ),
    ⟨!(part (μ.val v₀)), ⟨μ.val v₀, μ.apply_ne v₀⟩,
     TauCeti.PerfectMatching.ofInvolutive_apply _ _
       (Sum.inr (Sum.inr ()) : {u : V // u ≠ v₀} ⊕ Bool ⊕ Unit),
     (TauCeti.PerfectMatching.ofInvolutive_apply _ _
       (Sum.inr (Sum.inl (!(!(part (μ.val v₀))))) : {u : V // u ≠ v₀} ⊕ Bool ⊕ Unit)).trans
       (by rw [splitVertexFun_sub, ite_eq_left_of (Bool.not_not _)]),
     (Bool.not_not _).symm⟩⟩

private lemma splitVertexForward_val [DecidableEq V] (v₀ : V) (part : V → Bool)
    (μ : TauCeti.PerfectMatching V) (x : {u : V // u ≠ v₀} ⊕ Bool ⊕ Unit) :
    (splitVertexForward v₀ part μ).val.val x = splitVertexFun v₀ part μ x :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ x

private noncomputable def splitVertexBackward [DecidableEq V] (v₀ : V) (part : V → Bool)
    (μ' : {μ' : TauCeti.PerfectMatching ({u : V // u ≠ v₀} ⊕ Bool ⊕ Unit) //
      IsSplitMatch v₀ part μ'}) :
    TauCeti.PerfectMatching V :=
  TauCeti.PerfectMatching.ofInvolutive
    (splitVertexInvFun_involutive v₀ μ'.val μ'.property.choose_spec.choose_spec.1
      μ'.property.choose_spec.choose_spec.2.1)
    (splitVertexInvFun_ne v₀ μ'.val μ'.property.choose_spec.choose_spec.1
      μ'.property.choose_spec.choose_spec.2.1)

private lemma splitVertexBackward_val [DecidableEq V] (v₀ : V) (part : V → Bool)
    (μ' : {μ' : TauCeti.PerfectMatching ({u : V // u ≠ v₀} ⊕ Bool ⊕ Unit) //
      IsSplitMatch v₀ part μ'}) (v : V) :
    (splitVertexBackward v₀ part μ').val v =
      splitVertexInvFun v₀ μ'.val μ'.property.choose_spec.choose_spec.1
        μ'.property.choose_spec.choose_spec.2.1 v :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ v

private noncomputable def splitVertexEquiv [DecidableEq V] (v₀ : V) (part : V → Bool) :
    TauCeti.PerfectMatching V ≃
      {μ' : TauCeti.PerfectMatching ({u : V // u ≠ v₀} ⊕ Bool ⊕ Unit) //
        IsSplitMatch v₀ part μ'} where
  toFun := splitVertexForward v₀ part
  invFun := splitVertexBackward v₀ part
  left_inv μ := by
    refine Subtype.ext (Equiv.ext fun v ↦ ?_)
    set res := splitVertexForward v₀ part μ
    have hb_eq : res.property.choose = !(part (μ.val v₀)) := by
      have h1 := res.property.choose_spec.choose_spec.1
      have h2 : res.val.val (.inr (.inr ())) = .inr (.inl (!(part (μ.val v₀)))) :=
        (splitVertexForward_val v₀ part μ (.inr (.inr ()))).trans rfl
      exact Sum.inl.inj (Sum.inr.inj (h1.symm.trans h2))
    have hu₀_eq : res.property.choose_spec.choose = ⟨μ.val v₀, μ.apply_ne v₀⟩ := by
      have h1 : res.val.val (.inr (.inl (!res.property.choose))) =
          .inl res.property.choose_spec.choose :=
        res.property.choose_spec.choose_spec.2.1
      have h2 : res.val.val (.inr (.inl (!res.property.choose))) =
          .inl ⟨μ.val v₀, μ.apply_ne v₀⟩ := by
        rw [hb_eq, Bool.not_not, splitVertexForward_val, splitVertexFun_sub, ite_eq_left_of rfl]
      exact Sum.inl.inj (h1.symm.trans h2)
    rw [splitVertexBackward_val]
    by_cases hv : v = v₀
    · subst hv
      dsimp [splitVertexInvFun]
      rw [dite_eq_left_of rfl]
      exact congrArg (fun x : {u : V // u ≠ v} ↦ x.val) hu₀_eq
    · by_cases hu : (⟨v, hv⟩ : {u : V // u ≠ v₀}) = ⟨μ.val v₀, μ.apply_ne v₀⟩
      · have hvu : v = μ.val v₀ := congrArg Subtype.val hu
        subst hvu
        have hu' : (⟨μ.val v₀, hv⟩ : {u : V // u ≠ v₀}) = res.property.choose_spec.choose := by
          rw [hu₀_eq]
        dsimp [splitVertexInvFun]
        rw [dite_eq_right_of hv, dite_eq_left_of hu']
        exact (μ.apply_apply v₀).symm
      · have hne1 : (⟨v, hv⟩ : {u : V // u ≠ v₀}) ≠ res.property.choose_spec.choose := hu₀_eq ▸ hu
        have hne2 : v ≠ μ.val v₀ := fun h ↦ hu (Subtype.ext h)
        have hμ'v : res.val.val (.inl ⟨v, hv⟩) =
            .inl ⟨μ.val v, fun hmv ↦ hne2 (μ.apply_eq_of_apply_eq hmv).symm⟩ := by
          rw [splitVertexForward_val, splitVertexFun_inl, dite_eq_right_of hne2]
        dsimp [splitVertexInvFun]
        rw [dite_eq_right_of hv, dite_eq_right_of hne1]
        exact congrArg (fun x : {u : V // u ≠ v₀} ↦ x.val) ((Sum.getLeft_eq_iff _).mpr hμ'v)
  right_inv := fun ⟨μ', hμ'⟩ ↦ by
    refine Subtype.ext (Subtype.ext (Equiv.ext fun x ↦ ?_))
    set b := hμ'.choose
    set u₀ := hμ'.choose_spec.choose
    have hs : μ'.val (.inr (.inr ())) = .inr (.inl b) := hμ'.choose_spec.choose_spec.1
    have hnb : μ'.val (.inr (.inl (!b))) = .inl u₀ := hμ'.choose_spec.choose_spec.2.1
    have hp : part u₀.val = !b := hμ'.choose_spec.choose_spec.2.2
    set μ := splitVertexBackward v₀ part ⟨μ', hμ'⟩
    have hmv₀ : μ.val v₀ = u₀.val := by
      rw [splitVertexBackward_val]
      dsimp [splitVertexInvFun]
      rw [dite_eq_left_of rfl]
    have hpart_mv₀ : part (μ.val v₀) = !b := by rw [hmv₀, hp]
    rw [splitVertexForward_val]
    rcases x with u | (b' | val)
    · by_cases hu : u = u₀
      · subst hu
        have hμu : μ.val u₀.val = v₀ := by
          rw [splitVertexBackward_val]
          dsimp [splitVertexInvFun]
          rw [dite_eq_right_of u₀.property, dite_eq_left_of rfl]
        rw [splitVertexFun_inl, dite_eq_left_of hmv₀.symm, hpart_mv₀]
        exact (μ'.apply_eq_of_apply_eq hnb).symm
      · have hne : u.val ≠ μ.val v₀ := fun h ↦ hu (Subtype.ext (h.trans hmv₀))
        rw [splitVertexFun_inl, dite_eq_right_of hne]
        have hleft := splitVertex_left_of_ne v₀ μ' hs hnb u hu
        rcases hx : μ'.val (.inl u) with u' | (b'' | ⟨⟩)
        · have hu_ne : (⟨u.val, u.property⟩ : {x : V // x ≠ v₀}) ≠ hμ'.choose_spec.choose :=
            fun h ↦ hu (Subtype.ext (congrArg Subtype.val h))
          have hu' : μ.val u.val = u'.val := by
            rw [splitVertexBackward_val]
            dsimp [splitVertexInvFun]
            rw [dite_eq_right_of u.property, dite_eq_right_of hu_ne]
            exact congrArg (fun x : {y : V // y ≠ v₀} ↦ x.val) ((Sum.getLeft_eq_iff _).mpr hx)
          exact congrArg Sum.inl (Subtype.ext hu')
        · exact False.elim (by simp [hx] at hleft)
        · exact False.elim (by simp [hx] at hleft)
    · rcases Bool.eq_or_eq_not b' b with rfl | hb'
      · have hbne : b ≠ part (μ.val v₀) :=
          fun h ↦ Bool.not_ne_self b (h.trans hpart_mv₀).symm
        rw [splitVertexFun_sub, ite_eq_right_of hbne]
        exact (μ'.apply_eq_of_apply_eq hs).symm
      · have hbeq : b' = part (μ.val v₀) := hb'.trans hpart_mv₀.symm
        rw [splitVertexFun_sub, ite_eq_left_of hbeq, hb']
        exact (congrArg Sum.inl (Subtype.ext hmv₀)).trans hnb.symm
    · cases val
      simp [hpart_mv₀, hs]

@[simp]
private theorem splitVertexEquiv_val [DecidableEq V] (v₀ : V) (part : V → Bool)
    (μ : TauCeti.PerfectMatching V) (x : {u : V // u ≠ v₀} ⊕ Bool ⊕ Unit) :
    (splitVertexEquiv v₀ part μ).val.val x = splitVertexFun v₀ part μ x :=
  splitVertexForward_val v₀ part μ x

private lemma matchingWeight_splitVertex_eq [Fintype V] [DecidableEq V]
    (w : EdgeWeight V R) (v₀ : V) (part : V → Bool) (μ : TauCeti.PerfectMatching V) :
    (w.splitVertex v₀ part).matchingWeight (splitVertexEquiv v₀ part μ).val =
      w.matchingWeight μ := by
  let u₀ : V := μ.val v₀
  have hu₀ : u₀ ≠ v₀ := μ.apply_ne v₀
  let μ' := (splitVertexEquiv v₀ part μ).val
  let e_s : Sym2 ({u : V // u ≠ v₀} ⊕ Bool ⊕ Unit) :=
    s(.inr (.inr ()), .inr (.inl (!(part u₀))))
  have he_s : e_s ∈ μ'.edgeFinset :=
    (μ'.mk_mem_edgeFinset_iff _ _).mpr (by simp [μ', u₀])
  let mapVert : V → {u : V // u ≠ v₀} ⊕ Bool ⊕ Unit := fun v ↦
    if hv : v = v₀ then .inr (.inl (part u₀)) else .inl ⟨v, hv⟩
  have mapVert_inj : Function.Injective mapVert := by
    intro x y hxy
    by_cases hx : x = v₀ <;> by_cases hy : y = v₀
    · rw [hx, hy]
    · simp [mapVert, hx, hy] at hxy
    · simp [mapVert, hx, hy] at hxy
    · simp only [mapVert, dite_eq_right (fun h ↦ False.elim (hx h)),
        dite_eq_right (fun h ↦ False.elim (hy h)), Sum.inl.injEq, Subtype.mk.injEq] at hxy
      exact hxy
  have hmap_val : ∀ v : V, μ'.val (mapVert v) = mapVert (μ.val v) := by
    intro v
    by_cases hv : v = v₀
    · subst hv
      simp [mapVert, μ', hu₀, u₀]
    · by_cases hvu₀ : v = u₀
      · subst hvu₀
        have hmv : μ.val u₀ = v₀ := μ.apply_apply v₀
        simp [mapVert, hv, hmv, μ', u₀]
      · have hmv : μ.val v ≠ v₀ := fun h ↦ hvu₀ (μ.apply_eq_of_apply_eq h).symm
        simp [mapVert, hv, hmv, μ', hvu₀, u₀]
  change (w.splitVertex v₀ part).matchingWeight μ' = w.matchingWeight μ
  rw [matchingWeight_def, ← Finset.mul_prod_erase μ'.edgeFinset _ he_s]
  have hw_es : (w.splitVertex v₀ part).evalSym2 e_s = 1 := rfl
  rw [hw_es, one_mul, matchingWeight_def]
  refine (Finset.prod_bij (fun e _ ↦ e.map mapVert) ?_ ?_ ?_ ?_).symm
  · intro e he
    obtain ⟨v, rfl⟩ := (μ.mem_edgeFinset_iff e).mp he
    rw [Finset.mem_erase, Sym2.map_mk, ← hmap_val v, μ'.mk_mem_edgeFinset_iff]
    refine ⟨fun heq ↦ ?_, rfl⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · by_cases hv : v = v₀ <;> simp [mapVert, hv] at h1
    · have h2' : mapVert (μ.val v) = .inr (.inr ()) := (hmap_val v).symm.trans h2
      dsimp [mapVert] at h2'
      by_cases hmv : μ.val v = v₀
      · rw [dite_eq_left_of hmv] at h2'
        exact Sum.inl_ne_inr (Sum.inr.inj h2')
      · rw [dite_eq_right_of hmv] at h2'
        exact Sum.inl_ne_inr h2'
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective mapVert_inj h
  · intro e' he'
    rw [Finset.mem_erase] at he'
    obtain ⟨hne, he'M⟩ := he'
    obtain ⟨x, rfl⟩ := (μ'.mem_edgeFinset_iff e').mp he'M
    rcases x with u | (b | ⟨⟩)
    · refine ⟨s(u.val, μ.val u.val), μ.self_mem_edgeFinset u.val, ?_⟩
      rw [Sym2.map_mk, ← hmap_val u.val]
      simp [mapVert, u.property]
    · by_cases hb : b = part u₀
      · subst hb
        refine ⟨s(v₀, μ.val v₀), μ.self_mem_edgeFinset v₀, ?_⟩
        rw [Sym2.map_mk, ← hmap_val v₀]
        simp [mapVert]
      · have hnb : b = !(part u₀) := Bool.eq_not_of_ne hb
        subst hnb
        have hμx : μ'.val (.inr (.inl (!(part u₀)))) = .inr (.inr ()) := by
          simp [μ', u₀]
        exact False.elim (hne (by rw [hμx, Sym2.eq_swap]))
    · have hμx : μ'.val (.inr (.inr ())) = .inr (.inl (!(part u₀))) := by
        simp [μ', u₀]
      exact False.elim (hne (congrArg (s(.inr (.inr ()), ·)) hμx))
  · intro e he
    obtain ⟨v, rfl⟩ := (μ.mem_edgeFinset_iff e).mp he
    rw [Sym2.map_mk, evalSym2_mk, evalSym2_mk]
    by_cases hv : v = v₀
    · subst hv
      simp [mapVert, u₀]
    · by_cases hmv : μ.val v = v₀
      · have hvu₀ : v = u₀ := (μ.apply_eq_of_apply_eq hmv).symm
        subst hvu₀
        simp [mapVert, hv, hmv, u₀]
      · simp [mapVert, hv, hmv]

/-- **2-Way Vertex Splitting Lemma**: replacing a vertex `v₀` by a length-2 path
`v_true - s - v_false` along `part : V → Bool` preserves `matchingGenFun`. -/
theorem matchingGenFun_splitVertex [Fintype V] [DecidableEq V]
    (w : EdgeWeight V R) (v₀ : V) (part : V → Bool) :
    (w.splitVertex v₀ part).matchingGenFun = w.matchingGenFun := by
  classical
  rw [matchingGenFun_def, ← Fintype.sum_subtype_add_sum_subtype
    (fun μ' : TauCeti.PerfectMatching ({u : V // u ≠ v₀} ⊕ Bool ⊕ Unit) ↦
      IsSplitMatch v₀ part μ')]
  have hzero : ∑ μ' : {μ' : TauCeti.PerfectMatching ({u : V // u ≠ v₀} ⊕ Bool ⊕ Unit) //
      ¬ IsSplitMatch v₀ part μ'},
      (w.splitVertex v₀ part).matchingWeight μ'.val = 0 :=
    Fintype.sum_eq_zero _ fun μ' ↦ matchingWeight_splitVertex_of_not w v₀ part μ'.val μ'.property
  rw [hzero, add_zero, matchingGenFun_def]
  refine Fintype.sum_equiv (splitVertexEquiv v₀ part).symm _ _ fun μ' ↦ ?_
  have h := matchingWeight_splitVertex_eq w v₀ part ((splitVertexEquiv v₀ part).symm μ')
  have h2 : ((splitVertexEquiv v₀ part) ((splitVertexEquiv v₀ part).symm μ')).val = μ'.val :=
    congrArg Subtype.val ((splitVertexEquiv v₀ part).right_inv μ')
  rwa [h2] at h

end CutBridgeAndSplit

end EdgeWeight

export EdgeWeight (matchingGenFun_cutBridge_of_even matchingGenFun_cutBridge_of_odd
  matchingGenFun_splitVertex)

section Witnesses

/-- Concrete evaluation witness: `(⊤ : SimpleGraph (Fin 4)).toEdgeWeight ℕ` has
`matchingGenFun = 3`. -/
theorem matchingGenFun_toEdgeWeight_top_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).toEdgeWeight ℕ).matchingGenFun = 3 := by
  rw [SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount,
    SimpleGraph.perfectMatchingCount_of_even _ ⟨2, rfl⟩]
  simpa using SimpleGraph.edgeMatchingCount_two_top_fin_four

end Witnesses

end WeightedGraph
