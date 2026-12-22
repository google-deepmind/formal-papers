/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Equiv.Fin.Rotate
public import PaperLib.Probability.SpikedSampleCovariance.WalkCounting

/-!
# Canonical closed-walk counting (cyclic `Fin L → Fin v` view)

This module provides the cyclic `Fin L → Fin v` interface (`wEdge`, `edgeMult`, `firstVisit`,
`IsCanonicalWalk`) for canonical closed walks with no self-loops and every undirected edge
traversed at least twice, and bridges it onto the canonical walk-counting carrier
`ProbabilityTheory.ClosedCanonWalk` in `PaperLib.Probability.SpikedSampleCovariance.WalkCounting`.

Via `IsCanonicalWalk.toClosedCanonWalk`, the spanning-tree edge lower bound
(`sub_one_le_card_image_wEdge`), length lower bound (`two_mul_sub_one_le_length`), and
Füredi–Komlós upper bound (`card_canonicalWalks_le`:
`#{w : Fin L → Fin v | IsCanonicalWalk w} ≤ 4 ^ L * v ^ (6 * (L - 2 * (v - 1)))`) follow directly
from `ClosedCanonWalk.edge_card_ge`, `ClosedCanonWalk.two_mul_sub_one_le`, and
`card_closedCanonWalk_le`.

## References

* Z. Füredi and J. Komlós, *The eigenvalues of random symmetric matrices*, Combinatorica **1**
  (1981), 233–241.
* Y. Q. Yin, Z. D. Bai, and P. R. Krishnaiah, *On the limit of the largest eigenvalue of the large
  dimensional sample covariance matrix*, Probab. Theory Related Fields **78** (1988), 509–521.
-/

public section

open scoped Sym2

namespace ProbabilityTheory

section CanonicalWalkCounting

/-! ### Cyclic steps, undirected edges, and first-visit times -/

lemma finRotate_of_val_add_one_lt {L : ℕ} (s : Fin L) (hs : s.val + 1 < L) :
    finRotate L s = ⟨s.val + 1, hs⟩ := by
  cases L with
  | zero => omega
  | succ m =>
    have hm : s.val < m := by omega
    simpa using finRotate_of_lt hm

lemma finRotate_of_val_add_one_eq {L : ℕ} (s : Fin L) (hs : s.val + 1 = L) :
    finRotate L s = ⟨0, by omega⟩ := by
  cases L with
  | zero => omega
  | succ m =>
    have hsm : s = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    subst hsm
    exact finRotate_last'

/-- The undirected edge traversed at step `s` of a cyclic walk `w : Fin L → Fin v`. -/
@[expose] def wEdge {L v : ℕ} (w : Fin L → Fin v) (s : Fin L) : Sym2 (Fin v) :=
  s(w s, w (finRotate L s))

lemma wEdge_def {L v : ℕ} (w : Fin L → Fin v) (s : Fin L) :
    wEdge w s = s(w s, w (finRotate L s)) := rfl

/-- The multiplicity of an undirected edge `e` in a cyclic walk `w : Fin L → Fin v`. -/
@[expose] def edgeMult {L v : ℕ} (w : Fin L → Fin v) (e : Sym2 (Fin v)) : ℕ :=
  (Finset.univ.filter fun t : Fin L ↦ wEdge w t = e).card

lemma edgeMult_def {L v : ℕ} (w : Fin L → Fin v) (e : Sym2 (Fin v)) :
    edgeMult w e = (Finset.univ.filter fun t : Fin L ↦ wEdge w t = e).card := rfl

/-- The index of the first step at which a cyclic walk `w : Fin L → Fin v` visits vertex `x`
(or `L` if `x` is never visited). -/
@[expose] def firstVisit {L v : ℕ} (w : Fin L → Fin v) (x : Fin v) : ℕ :=
  if h : (Finset.univ.filter fun s : Fin L ↦ w s = x).Nonempty then
    ((Finset.univ.filter fun s : Fin L ↦ w s = x).min' h).val
  else L

lemma firstVisit_def {L v : ℕ} (w : Fin L → Fin v) (x : Fin v) :
    firstVisit w x =
      if h : (Finset.univ.filter fun s : Fin L ↦ w s = x).Nonempty then
        ((Finset.univ.filter fun s : Fin L ↦ w s = x).min' h).val
      else L := rfl

/-- A cyclic walk `w : Fin L → Fin v` is canonical if it visits every vertex, discovers vertices
in strictly increasing order, has no self-loops, and traverses every undirected edge at least
twice. -/
structure IsCanonicalWalk {L v : ℕ} (w : Fin L → Fin v) : Prop where
  surj : Function.Surjective w
  strictMono_firstVisit : StrictMono (firstVisit w)
  no_loop : ∀ s : Fin L, w s ≠ w (finRotate L s)
  mult_ge_two : ∀ s : Fin L, 2 ≤ edgeMult w (wEdge w s)

lemma firstVisit_lt {L v : ℕ} {w : Fin L → Fin v} (hw : IsCanonicalWalk w) (x : Fin v) :
    firstVisit w x < L := by
  obtain ⟨s, hs⟩ := hw.surj x
  have hne : (Finset.univ.filter fun t : Fin L ↦ w t = x).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  simp only [firstVisit, dite_eq_left hne]
  exact ((Finset.univ.filter fun t : Fin L ↦ w t = x).min' hne).isLt

lemma apply_firstVisit {L v : ℕ} {w : Fin L → Fin v} (hw : IsCanonicalWalk w)
    (x : Fin v) :
    w ⟨firstVisit w x, firstVisit_lt hw x⟩ = x := by
  obtain ⟨s, hs⟩ := hw.surj x
  have hne : (Finset.univ.filter fun t : Fin L ↦ w t = x).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  have hmem := Finset.min'_mem (Finset.univ.filter fun t : Fin L ↦ w t = x) hne
  have heq : (⟨firstVisit w x, firstVisit_lt hw x⟩ : Fin L) =
      (Finset.univ.filter fun t : Fin L ↦ w t = x).min' hne := by
    ext; simp [firstVisit, dite_eq_left hne]
  rw [heq]
  exact (Finset.mem_filter.mp hmem).2

lemma firstVisit_le_of_eq {L v : ℕ} {w : Fin L → Fin v} (_hw : IsCanonicalWalk w)
    {s : Fin L} {x : Fin v} (hs : w s = x) :
    firstVisit w x ≤ s.val := by
  have hne : (Finset.univ.filter fun t : Fin L ↦ w t = x).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  simp only [firstVisit, dite_eq_left hne]
  exact Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

lemma firstVisit_zero {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) :
    firstVisit w ⟨0, hv⟩ = 0 := by
  set x0 : Fin v := w ⟨0, hL⟩
  have hle0 : firstVisit w x0 ≤ 0 := firstVisit_le_of_eq hw (s := ⟨0, hL⟩) rfl
  by_contra hne
  have hpos : (⟨0, hv⟩ : Fin v) < x0 := by
    by_contra hle
    have hx : x0 = ⟨0, hv⟩ := Fin.ext (by simp [Fin.lt_def] at hle; omega)
    rw [hx] at hle0; omega
  have hlt := hw.strictMono_firstVisit (a := ⟨0, hv⟩) (b := x0) hpos
  omega

private lemma apply_zero_eq_zero {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) :
    w ⟨0, hL⟩ = ⟨0, hv⟩ := by
  have h1 := apply_firstVisit hw ⟨0, hv⟩
  have h2 := firstVisit_zero hL hv hw
  simpa [h2] using h1

private lemma sym2_min_max {α : Type*} [LinearOrder α] (a b : α) :
    s(min a b, max a b) = s(a, b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]

private lemma pair_min_max_eq_iff_sym2 {α : Type*} [LinearOrder α] {a b c d : α} :
    (min a b, max a b) = (min c d, max c d) ↔ s(a, b) = s(c, d) := by
  constructor
  · intro h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    rw [← sym2_min_max a b, ← sym2_min_max c d, h1, h2]
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp [min_comm, max_comm]

/-! ### Reduction to `ClosedCanonWalk` and Füredi–Komlós counting bound -/

/-- Convert a cyclic canonical closed walk `w : Fin L → Fin v` (`0 < L`, `0 < v`) to the
canonical `ClosedCanonWalk L v` carrier by appending `w 0` at index `L`. -/
@[expose] def IsCanonicalWalk.toClosedCanonWalk {L v : ℕ} (hL : 0 < L) (hv : 0 < v)
    {w : Fin L → Fin v} (hw : IsCanonicalWalk w) : ClosedCanonWalk L v :=
  let w' : Fin (L + 1) → Fin v := fun t ↦ if h : t.val < L then w ⟨t.val, h⟩ else w ⟨0, hL⟩
  have hw_succ : ∀ s : Fin L, w' ⟨s.val + 1, by omega⟩ = w (finRotate L s) := fun s ↦ by
    dsimp only [w']
    split_ifs with hs
    · rw [finRotate_of_val_add_one_lt s hs]
    · rw [finRotate_of_val_add_one_eq s (by omega)]
  { w := w'
    w_zero := by
      simpa [w', hL] using apply_zero_eq_zero hL hv hw
    w_last := by simp [w', hL]
    ne_succ := fun s ↦ by
      simpa [w', s.isLt, hw_succ s] using hw.no_loop s
    surj := fun x ↦ by
      obtain ⟨s, hs⟩ := hw.surj x
      exact ⟨s, by simpa [w', s.isLt] using hs⟩
    first_order := fun s hnew ↦ by
      have hslt : s.val + 1 < L := by
        by_contra hge
        have hlast : w' ⟨s.val + 1, by omega⟩ = w' ⟨0, by omega⟩ := by
          simp [w', hge, hL]
        exact hnew ⟨0, hL⟩ (Nat.zero_le _) hlast.symm
      set x : Fin v := w ⟨s.val + 1, hslt⟩ with hx_def
      have hws1 : w' ⟨s.val + 1, by omega⟩ = x := by simp [w', hslt, hx_def]
      have hfv_eq : firstVisit w x = s.val + 1 := by
        have hfv_le : firstVisit w x ≤ s.val + 1 :=
          firstVisit_le_of_eq hw (s := ⟨s.val + 1, hslt⟩) hx_def.symm
        apply le_antisymm hfv_le
        by_contra hlt
        have hle : firstVisit w x ≤ s.val := by omega
        have hcontr := hnew ⟨firstVisit w x, firstVisit_lt hw x⟩ hle
        rw [hws1] at hcontr
        exact hcontr (by simp [w', firstVisit_lt hw x, apply_firstVisit hw x])
      have himg : Finset.image (fun t : Fin (s.val + 1) ↦ w' ⟨t.val, by omega⟩) Finset.univ =
          Finset.univ.filter (fun y : Fin v ↦ y.val < x.val) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨t, rfl⟩
          have htL : t.val < L := by omega
          have hy_eq : w' ⟨t.val, by omega⟩ = w ⟨t.val, htL⟩ := by simp [w', htL]
          rw [hy_eq]
          have hfv_le_t : firstVisit w (w ⟨t.val, htL⟩) ≤ t.val :=
            firstVisit_le_of_eq hw (s := ⟨t.val, htL⟩) rfl
          have hfv_lt : firstVisit w (w ⟨t.val, htL⟩) < firstVisit w x := by
            have ht_lt : t.val < s.val + 1 := t.isLt
            omega
          exact hw.strictMono_firstVisit.lt_iff_lt.mp hfv_lt
        · intro hy
          have hfv_lt : firstVisit w y < s.val + 1 := by
            rw [← hfv_eq]
            exact hw.strictMono_firstVisit (Fin.mk_lt_mk.mpr hy)
          refine ⟨⟨firstVisit w y, hfv_lt⟩, ?_⟩
          simp [w', firstVisit_lt hw y, apply_firstVisit hw y]
      rw [hws1, himg]
      have hcard : (Finset.univ.filter (fun y : Fin v ↦ y.val < x.val)).card =
          (Finset.univ : Finset (Fin x.val)).card := by
        refine Finset.card_bij (fun y hy ↦ ⟨y.val, (Finset.mem_filter.mp hy).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun a _ ↦ ⟨⟨a.val, lt_trans a.isLt x.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, Fin.ext rfl⟩)
      simpa [Fintype.card_fin] using hcard.symm
    edge_mult_ge_two := fun s ↦ by
      refine (hw.mult_ge_two s).trans_eq (congrArg Finset.card ?_)
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [pair_min_max_eq_iff_sym2]
      simp [w', t.isLt, s.isLt, hw_succ t, hw_succ s, wEdge] }

/-- On indices `s : Fin L`, `(hw.toClosedCanonWalk hL hv).w` agrees with `w`. -/
lemma IsCanonicalWalk.toClosedCanonWalk_w {L v : ℕ} (hL : 0 < L) (hv : 0 < v)
    {w : Fin L → Fin v} (hw : IsCanonicalWalk w) (s : Fin L) :
    (hw.toClosedCanonWalk hL hv).w ⟨s.val, by omega⟩ = w s := by
  simp [IsCanonicalWalk.toClosedCanonWalk, s.isLt]

lemma sub_one_le_card_image_wEdge {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) :
    v - 1 ≤ (Finset.univ.image (wEdge w)).card := by
  let cw := hw.toClosedCanonWalk hL hv
  have hstep : ∀ s : Fin L, s((cw.stepEdge s).1, (cw.stepEdge s).2) = wEdge w s := fun s ↦ by
    dsimp only [cw, ClosedCanonWalk.stepEdge, IsCanonicalWalk.toClosedCanonWalk, wEdge]
    rw [sym2_min_max]
    simp only [s.isLt, ↓reduceDIte]
    split_ifs with hs
    · rw [finRotate_of_val_add_one_lt s hs]
    · rw [finRotate_of_val_add_one_eq s (by omega)]
  have hcard : (Finset.image cw.stepEdge Finset.univ).card =
      (Finset.univ.image (wEdge w)).card := by
    refine Finset.card_bij (fun e _ ↦ s(e.1, e.2)) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
      exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, (hstep s).symm⟩
    · intro e₁ he₁ e₂ he₂ heq
      rcases Finset.mem_image.mp he₁ with ⟨s₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨s₂, _, rfl⟩
      rw [hstep s₁, hstep s₂] at heq
      dsimp only [ClosedCanonWalk.stepEdge]
      rw [pair_min_max_eq_iff_sym2]
      have h1 := hstep s₁
      have h2 := hstep s₂
      dsimp only [ClosedCanonWalk.stepEdge] at h1 h2
      rw [sym2_min_max] at h1 h2
      rw [h1, h2]
      exact heq
    · intro e he
      rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
      exact ⟨cw.stepEdge s, Finset.mem_image_of_mem _ (Finset.mem_univ s), hstep s⟩
  rw [← hcard]
  exact cw.edge_card_ge

lemma two_mul_sub_one_le_length {L v : ℕ} (hL : 0 < L) (hv : 0 < v) {w : Fin L → Fin v}
    (hw : IsCanonicalWalk w) :
    2 * (v - 1) ≤ L :=
  (hw.toClosedCanonWalk hL hv).two_mul_sub_one_le

/-- **Füredi–Komlós canonical walk count**: for `0 < L` and `0 < v`, any finite set `CW` of
canonical closed walks `w : Fin L → Fin v` (surjective, vertices ordered by first visit, no
self-loops, every undirected edge traversed at least twice) has cardinality at most
`4 ^ L * v ^ (6 * (L - 2 * (v - 1)))`. -/
theorem card_canonicalWalks_le {L v : ℕ} (hL : 0 < L) (hv : 0 < v)
    (CW : Finset (Fin L → Fin v)) (hCW : ∀ w ∈ CW, IsCanonicalWalk w) :
    CW.card ≤ 4 ^ L * v ^ (6 * (L - 2 * (v - 1))) := by
  let toCW : CW → ClosedCanonWalk L v := fun w ↦ (hCW w.val w.property).toClosedCanonWalk hL hv
  have hinj : Function.Injective toCW := fun w₁ w₂ heq ↦ by
    apply Subtype.ext; funext s
    have h1 := congrFun (congrArg ClosedCanonWalk.w heq) ⟨s.val, by omega⟩
    simpa [toCW, IsCanonicalWalk.toClosedCanonWalk_w] using h1
  have hcard : CW.card ≤ Nat.card (ClosedCanonWalk L v) := by
    simpa [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective toCW hinj
  exact hcard.trans ((card_closedCanonWalk_le L v).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv (by omega))))

end CanonicalWalkCounting

end ProbabilityTheory
