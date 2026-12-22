/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Order.RelClasses

/-!
# Buchholz–Nipkow List Domination Ordering

This module defines the elementwise list domination relation `List.DomLT` (also characterized
via finite-index domination maps `Fin u.length → Fin v.length`) on `List α` for an arbitrary
binary relation `r : α → α → Prop`, and formalizes Wilfried Buchholz's inductive proof (as
presented by Tobias Nipkow, 1998) that `List.DomLT r` is well-founded whenever `r` is
well-founded, under standard Lean axioms.

Specifically, for lists `u, v : List α`, `List.DomLT r u v` holds when `v` is nonempty and every
element `x ∈ u` is `r`-dominated by some element `y ∈ v` (equivalently, `0 < v.length` and there
exists `f : Fin u.length → Fin v.length` with `r u[i] v[f i]` for all `i`).

## Main definitions

- `List.DomLT`: the elementwise list domination relation on `List α`.

## Main results

- `List.domLT_def`, `List.domLT_iff_exists_fun`: elementwise and finite-index-map
  characterizations of `List.DomLT`.
- `List.domLT_nil_right`, `List.domLT_nil_left_iff`, `List.domLT_cons_left_iff`,
  `List.domLT_singleton_right_iff`, `List.DomLT.perm_left`, `List.DomLT.perm_right`,
  `List.domLT_perm_congr`, `List.DomLT.mono`, `List.DomLT.map`, `List.DomLT.split_cons`,
  `List.DomLT.append_left`: structural, permutation, functoriality, and splitting API.
- `List.acc_domLT_nil`, `List.Acc.domLT_perm`, `List.acc_domLT_cons_of_forall`,
  `List.acc_domLT_cons`, `List.wellFounded_domLT`, `List.instWellFoundedDomLT`: Buchholz's
  inductive proof of accessibility and well-foundedness of `List.DomLT r`.

## References

- Tobias Nipkow, *An Inductive Proof of the Wellfoundedness of the Multiset Order*, 1998
  (presenting Wilfried Buchholz's accessibility proof).
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed.,
  Cambridge University Press, 2002 (DOI: `10.1017/cbo9780511809088`, ISBN: `0-521-78451-4`,
  MR1902334).
* Daniel Gratzer, Michael Shulman, Jonathan Sterling, *The directed plump ordering*,
  arXiv:2202.07329 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace List

variable {α β : Type*}

section DefinitionAndBasic

/-- The Buchholz–Nipkow list domination relation `List.DomLT r u v`: `v` is nonempty and every
element occurring in `u` is `r`-dominated by some element occurring in `v`. -/
def DomLT (r : α → α → Prop) (u v : List α) : Prop :=
  v ≠ [] ∧ ∀ x ∈ u, ∃ y ∈ v, r x y

/-- Definitional unfolding of `List.DomLT`. -/
theorem domLT_def (r : α → α → Prop) (u v : List α) :
    DomLT r u v ↔ v ≠ [] ∧ ∀ x ∈ u, ∃ y ∈ v, r x y :=
  Iff.rfl

/-- Index-map characterization of `List.DomLT`: `u` is dominated by `v` under `r` if and only if
`0 < v.length` and there exists `f : Fin u.length → Fin v.length` such that `r u[i] v[f i]` for
every index `i : Fin u.length`. -/
theorem domLT_iff_exists_fun (r : α → α → Prop) (u v : List α) :
    DomLT r u v ↔ 0 < v.length ∧ ∃ f : Fin u.length → Fin v.length, ∀ i, r u[i] v[f i] := by
  constructor
  · rintro ⟨hv, h⟩
    have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv
    have hfin : ∀ i : Fin u.length, ∃ j : Fin v.length, r u[i] v[j] := by
      intro i
      obtain ⟨y, hy, hry⟩ := h u[i] (List.getElem_mem i.isLt)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
      exact ⟨⟨j, hj⟩, hry⟩
    exact ⟨hv_pos, fun i ↦ (hfin i).choose, fun i ↦ (hfin i).choose_spec⟩
  · rintro ⟨hv_pos, f, hf⟩
    refine ⟨List.length_pos_iff.mp hv_pos, fun x hx ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    let i' : Fin u.length := ⟨i, hi⟩
    exact ⟨v[f i'], List.getElem_mem (f i').isLt, hf i'⟩

/-- No list is `List.DomLT`-smaller than the empty list `[]`. -/
@[simp]
theorem domLT_nil_right (r : α → α → Prop) (u : List α) : ¬ DomLT r u [] := by
  rintro ⟨h, -⟩
  exact h rfl

/-- The empty list `[]` is `List.DomLT`-smaller than `v` if and only if `v ≠ []`. -/
@[simp, grind =]
theorem domLT_nil_left_iff (r : α → α → Prop) (v : List α) : DomLT r [] v ↔ v ≠ [] := by
  simp [domLT_def]

/-- Head-tail recurrence for `List.DomLT` on the left argument `x :: u`. -/
theorem domLT_cons_left_iff (r : α → α → Prop) (x : α) (u v : List α) :
    DomLT r (x :: u) v ↔ (∃ y ∈ v, r x y) ∧ DomLT r u v := by
  simp only [domLT_def, List.mem_cons, forall_eq_or_imp]
  exact ⟨fun ⟨hv, hx, hu⟩ ↦ ⟨hx, hv, hu⟩, fun ⟨hx, hv, hu⟩ ↦ ⟨hv, hx, hu⟩⟩

/-- Characterization of domination by a singleton list `[y]`. -/
theorem domLT_singleton_right_iff (r : α → α → Prop) (u : List α) (y : α) :
    DomLT r u [y] ↔ ∀ x ∈ u, r x y := by
  simp [domLT_def]

/-- Permutation invariance on the left of `List.DomLT`. -/
theorem DomLT.perm_left {r : α → α → Prop} {u u' v : List α} (hperm : u ~ u')
    (h : DomLT r u v) : DomLT r u' v :=
  ⟨h.1, fun x hx ↦ h.2 x (hperm.mem_iff.mpr hx)⟩

/-- Permutation invariance on the right of `List.DomLT`. -/
theorem DomLT.perm_right {r : α → α → Prop} {u v v' : List α} (hperm : v ~ v')
    (h : DomLT r u v) : DomLT r u v' := by
  refine ⟨fun hnil ↦ h.1 ?_, fun x hx ↦ ?_⟩
  · subst hnil
    exact hperm.eq_nil
  · obtain ⟨y, hy, hry⟩ := h.2 x hx
    exact ⟨y, hperm.mem_iff.mp hy, hry⟩

/-- Permutation congruence for `List.DomLT` in both arguments. -/
theorem domLT_perm_congr {r : α → α → Prop} {u u' v v' : List α}
    (hu : u ~ u') (hv : v ~ v') : DomLT r u v ↔ DomLT r u' v' :=
  ⟨fun h ↦ (h.perm_left hu).perm_right hv, fun h ↦ (h.perm_left hu.symm).perm_right hv.symm⟩

/-- Relation monotonicity for `List.DomLT`. -/
theorem DomLT.mono {r s : α → α → Prop} (hrs : ∀ a b, r a b → s a b) {u v : List α}
    (h : DomLT r u v) : DomLT s u v :=
  ⟨h.1, fun x hx ↦ let ⟨y, hy, hry⟩ := h.2 x hx; ⟨y, hy, hrs x y hry⟩⟩

/-- Functoriality of `List.DomLT` under `List.map` along a relation homomorphism. -/
theorem DomLT.map {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (hf : ∀ a b, r a b → s (f a) (f b)) {u v : List α} (h : DomLT r u v) :
    DomLT s (u.map f) (v.map f) := by
  refine ⟨by simp [h.1], fun y hy ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  obtain ⟨b, hb, hrb⟩ := h.2 a ha
  exact ⟨f b, List.mem_map_of_mem hb, hf a b hrb⟩

/-- Splitting a list `n` dominated by `y :: l` into a permutation of `n_y ++ n_l` where all
elements of `n_y` are `r`-dominated by `y` and `DomLT r n_l l` (when `l ≠ []`, or `n_l = []` when
`l = []`). -/
theorem DomLT.split_cons {r : α → α → Prop} {n l : List α} {y : α}
    (h : DomLT r n (y :: l)) :
    ∃ n_y n_l : List α,
      n ~ n_y ++ n_l ∧
      (∀ x ∈ n_y, r x y) ∧
      (∀ x ∈ n_l, ∃ z ∈ l, r x z) := by
  induction n with
  | nil =>
    refine ⟨[], [], Perm.refl _, ?_, ?_⟩
    · intro x hx; cases hx
    · intro x hx; cases hx
  | cons a n ih =>
    obtain ⟨⟨z, hz, haz⟩, htail⟩ := (domLT_cons_left_iff r a n (y :: l)).mp h
    obtain ⟨n_y, n_l, hperm, hny, hnl⟩ := ih htail
    rcases List.mem_cons.mp hz with rfl | hzl
    · refine ⟨a :: n_y, n_l, hperm.cons a, ?_, hnl⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact haz
      · exact hny x hx'
    · refine ⟨n_y, a :: n_l, ?_, hny, ?_⟩
      · exact (hperm.cons a).trans perm_middle.symm
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨z, hzl, haz⟩
        · exact hnl x hx'

/-- Concatenation on the left of `List.DomLT` when both components are dominated. -/
theorem DomLT.append_left {r : α → α → Prop} {u₁ u₂ v : List α}
    (h₁ : DomLT r u₁ v) (h₂ : DomLT r u₂ v) : DomLT r (u₁ ++ u₂) v := by
  refine ⟨h₁.1, fun x hx ↦ ?_⟩
  rcases List.mem_append.mp hx with hx₁ | hx₂
  · exact h₁.2 x hx₁
  · exact h₂.2 x hx₂

end DefinitionAndBasic

section BuchholzWellFoundedness

/-- The empty list `[]` is `List.DomLT r`-accessible for any relation `r`. -/
theorem acc_domLT_nil (r : α → α → Prop) : Acc (DomLT r) [] :=
  Acc.intro [] fun _ h ↦ (domLT_nil_right r _ h).elim

/-- Accessibility under `List.DomLT r` is preserved under list permutations. -/
theorem Acc.domLT_perm {r : α → α → Prop} {l l' : List α} (hperm : l ~ l')
    (hacc : Acc (DomLT r) l) : Acc (DomLT r) l' :=
  Acc.intro l' fun _ hm ↦ hacc.inv (hm.perm_right hperm.symm)

/-- Buchholz–Nipkow inductive step helper: for a fixed `y : α`, if `x :: l` is
`List.DomLT r`-accessible for every `List.DomLT r`-accessible list `l` and every `x` with `r x y`,
then `y :: l` is `List.DomLT r`-accessible for every `List.DomLT r`-accessible list `l`. -/
theorem acc_domLT_cons_of_forall {r : α → α → Prop} {y : α}
    (hy : ∀ (l : List α), Acc (DomLT r) l → ∀ x : α, r x y → Acc (DomLT r) (x :: l))
    {l : List α} (hl : Acc (DomLT r) l) : Acc (DomLT r) (y :: l) := by
  induction hl with
  | intro l hacc_l _ =>
    refine Acc.intro (y :: l) fun n hn ↦ ?_
    obtain ⟨n_y, n_l, hperm, hny, hnl⟩ := hn.split_cons
    have hacc_nl : Acc (DomLT r) n_l := by
      cases l with
      | nil =>
        have hnil : n_l = [] := by
          cases n_l with
          | nil => rfl
          | cons a _ =>
            obtain ⟨z, hz, -⟩ := hnl a List.mem_cons_self
            cases hz
        rw [hnil]
        exact acc_domLT_nil r
      | cons z zs =>
        exact hacc_l n_l ⟨List.cons_ne_nil z zs, hnl⟩
    have hacc_append : Acc (DomLT r) (n_y ++ n_l) := by
      clear hperm hnl hn
      induction n_y with
      | nil => exact hacc_nl
      | cons x xs ih_xs =>
        rw [List.cons_append]
        have hx_y : r x y := hny x List.mem_cons_self
        have hxs_acc : Acc (DomLT r) (xs ++ n_l) :=
          ih_xs (fun a ha ↦ hny a (List.mem_cons_of_mem x ha))
        exact hy (xs ++ n_l) hxs_acc x hx_y
    exact List.Acc.domLT_perm hperm.symm hacc_append

/-- If `l` is `List.DomLT r`-accessible and `r` is well-founded, then `x :: l` is
`List.DomLT r`-accessible for every `x : α`. -/
theorem acc_domLT_cons {r : α → α → Prop} (hr : WellFounded r) (x : α)
    {l : List α} (hl : Acc (DomLT r) l) : Acc (DomLT r) (x :: l) := by
  induction hr.apply x generalizing l with
  | intro y _ ih_y =>
    exact acc_domLT_cons_of_forall (fun l' hl' x' hx' ↦ ih_y x' hx' hl') hl

/-- Buchholz–Nipkow theorem: if `r : α → α → Prop` is well-founded, then `List.DomLT r` on `List α`
is well-founded. -/
theorem wellFounded_domLT {r : α → α → Prop} (hr : WellFounded r) : WellFounded (DomLT r) := by
  refine ⟨fun l ↦ ?_⟩
  induction l with
  | nil => exact acc_domLT_nil r
  | cons x l ih => exact acc_domLT_cons hr x ih

/-- Typeclass instance registering well-foundedness of `List.DomLT r` from `[WellFounded r]`. -/
instance instWellFoundedDomLT (r : α → α → Prop) [hr : WellFounded r] :
    WellFounded (DomLT r) :=
  wellFounded_domLT hr

end BuchholzWellFoundedness

end List
