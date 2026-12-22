/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.KostkaFoulkes

/-!
# Typed-Alphabet Column Fillings, Column-Swap Invariance, and Cancellation

Develops the combinatorial machinery of fillings of column-height profiles `h : Fin k → ℕ` in a
typed finite alphabet `α : Fin N → Bool` (`false` = weak / weakly increasing, `true` = strict /
strictly increasing) weighted by `t^{\mathrm{coinv}(f)} \prod w(f(c))` over any commutative
`ℤ[X]`-algebra `S`.

## Main declarations

- `TauCeti.superRel`, `TauCeti.SuperCol`, `TauCeti.SuperFilling`, `TauCeti.superPairCoinv`,
  `TauCeti.superCoinv`, `TauCeti.superPoly`: typed-alphabet column fillings and coinversion
  generating polynomials.
- `TauCeti.superPoly_swap_succ`: swapping adjacent columns of heights `c` and `c + 1` preserves
  `superPoly` via a weight- and coinversion-preserving involution.
- `TauCeti.superPoly_sort_step_mono`: decreasing a subset `T` of columns of a monotone profile by
  `1` depends only on the block cardinalities of `T`.
- `TauCeti.superPoly_cancel_top_pair`: appending a weak letter of weight `x` and a strict letter of
  weight `-x` at the top of the alphabet cancels identically on any monotone height profile.
- `TauCeti.superPoly_pad_zero`: dropping leading zero-height columns preserves `superPoly`.
-/

public section

open Finset Equiv
open scoped Polynomial

namespace TauCeti

/-! ### Super-alphabet fillings, column-swap invariance, and top-pair cancellation -/

section SuperFillings

/-- Order relation on a typed alphabet `α : Fin N → Bool` (`false` = weak, `true` = strict):
weak letters allow equality (`a ≤ b`), strict letters forbid equality (`a < b`). -/
def superRel {N : ℕ} (α : Fin N → Bool) (a b : Fin N) : Prop :=
  2 * (a : ℕ) + (if α a then 1 else 0) ≤ 2 * (b : ℕ)

/-- Explicit unfolding of `TauCeti.superRel`. -/
theorem superRel_def {N : ℕ} (α : Fin N → Bool) (a b : Fin N) :
    superRel α a b ↔ 2 * (a : ℕ) + (if α a then 1 else 0) ≤ 2 * (b : ℕ) :=
  (Iff.rfl)

instance {N : ℕ} (α : Fin N → Bool) : DecidableRel (superRel α) :=
  fun a b ↦ decidable_of_iff (2 * (a : ℕ) + (if α a then 1 else 0) ≤ 2 * (b : ℕ))
    (superRel_def α a b).symm

/-- Equivalence characterizing `superRel α a b` as `a < b` or (`a = b` and `a` is weak). -/
theorem superRel_iff {N : ℕ} {α : Fin N → Bool} {a b : Fin N} :
    superRel α a b ↔ a < b ∨ (a = b ∧ α a = false) := by
  simp only [superRel, Fin.lt_def, Fin.ext_iff]
  cases h : α a <;> simp; omega

/-- Reflexivity of `superRel α` holds precisely at weak letters (`α a = false`). -/
@[simp] theorem superRel_refl_iff {N : ℕ} (α : Fin N → Bool) (a : Fin N) :
    superRel α a a ↔ α a = false := by
  simp [superRel_iff]

/-- A column of height `h` filled with letters from the typed alphabet `α` increasing under
`superRel α`. -/
abbrev SuperCol {N : ℕ} (α : Fin N → Bool) (h : ℕ) :=
  {c : Fin h → Fin N // ∀ ⦃i j : Fin h⦄, i < j → superRel α (c i) (c j)}

/-- A filling of a column-height profile `h : Fin k → ℕ` by `SuperCol α` columns. -/
abbrev SuperFilling {N k : ℕ} (α : Fin N → Bool) (h : Fin k → ℕ) :=
  (j : Fin k) → SuperCol α (h j)

/-- Pairwise coinversion count between two columns `a` and `b` in the typed alphabet `α`. -/
def superPairCoinv {N h₁ h₂ : ℕ} (α : Fin N → Bool)
    (a : Fin h₁ → Fin N) (b : Fin h₂ → Fin N) : ℕ :=
  ((range (min h₁ h₂)).filter fun r ↦ ∃ (h1 : r < h₁) (h2 : r < h₂),
    superRel α (a ⟨r, h1⟩) (b ⟨r, h2⟩) ∧
      ∀ h1' : r + 1 < h₁, superRel α (b ⟨r, h2⟩) (a ⟨r + 1, h1'⟩)).card

/-- Explicit unfolding of `TauCeti.superPairCoinv`. -/
theorem superPairCoinv_def {N h₁ h₂ : ℕ} (α : Fin N → Bool)
    (a : Fin h₁ → Fin N) (b : Fin h₂ → Fin N) :
    superPairCoinv α a b =
      ((range (min h₁ h₂)).filter fun r ↦ ∃ (h1 : r < h₁) (h2 : r < h₂),
        superRel α (a ⟨r, h1⟩) (b ⟨r, h2⟩) ∧
          ∀ h1' : r + 1 < h₁, superRel α (b ⟨r, h2⟩) (a ⟨r + 1, h1'⟩)).card :=
  (rfl)

/-- Pairwise coinversion count vanishes when the left column is empty. -/
@[simp] theorem superPairCoinv_zero_left {N h₂ : ℕ} (α : Fin N → Bool)
    (a : Fin 0 → Fin N) (b : Fin h₂ → Fin N) : superPairCoinv α a b = 0 := by
  simp [superPairCoinv]

/-- Pairwise coinversion count vanishes when the right column is empty. -/
@[simp] theorem superPairCoinv_zero_right {N h₁ : ℕ} (α : Fin N → Bool)
    (a : Fin h₁ → Fin N) (b : Fin 0 → Fin N) : superPairCoinv α a b = 0 := by
  simp [superPairCoinv]

/-- Total coinversion statistic of a typed-alphabet filling `f : SuperFilling α h`. -/
def superCoinv {N k : ℕ} {α : Fin N → Bool} {h : Fin k → ℕ}
    (f : SuperFilling α h) : ℕ :=
  ∑ j₁ : Fin k, ∑ j₂ : Fin k, if j₁ < j₂ then superPairCoinv α (f j₁).val (f j₂).val else 0

/-- Explicit unfolding of `TauCeti.superCoinv`. -/
theorem superCoinv_def {N k : ℕ} {α : Fin N → Bool} {h : Fin k → ℕ}
    (f : SuperFilling α h) :
    superCoinv f =
      ∑ j₁ : Fin k, ∑ j₂ : Fin k, if j₁ < j₂ then superPairCoinv α (f j₁).val (f j₂).val else 0 :=
  (rfl)

/-- Total coinversion count vanishes on an empty column profile. -/
@[simp] theorem superCoinv_zero {N : ℕ} {α : Fin N → Bool} {h : Fin 0 → ℕ}
    (f : SuperFilling α h) : superCoinv f = 0 := by
  simp [superCoinv]

/-- Generating polynomial of typed-alphabet fillings of height profile `h` with weights `w` in a
commutative `ℤ[X]`-algebra `S`. -/
noncomputable def superPoly {S : Type*} [CommRing S] [Algebra ℤ[X] S] {N k : ℕ}
    (α : Fin N → Bool) (w : Fin N → S) (h : Fin k → ℕ) : S :=
  ∑ f : SuperFilling α h,
    algebraMap ℤ[X] S ((Polynomial.X : ℤ[X]) ^ superCoinv f) *
      ∏ j : Fin k, ∏ r : Fin (h j), w ((f j).val r)

/-- Explicit unfolding of `TauCeti.superPoly`. -/
theorem superPoly_def {S : Type*} [CommRing S] [Algebra ℤ[X] S] {N k : ℕ}
    (α : Fin N → Bool) (w : Fin N → S) (h : Fin k → ℕ) :
    superPoly α w h = ∑ f : SuperFilling α h,
      algebraMap ℤ[X] S ((Polynomial.X : ℤ[X]) ^ superCoinv f) *
        ∏ j : Fin k, ∏ r : Fin (h j), w ((f j).val r) :=
  (rfl)

/-- The generating polynomial of an empty column profile is `1`. -/
@[simp] theorem superPoly_zero_cols {S : Type*} [CommRing S] [Algebra ℤ[X] S] {N : ℕ}
    (α : Fin N → Bool) (w : Fin N → S) (h : Fin 0 → ℕ) : superPoly α w h = 1 := by
  simp [superPoly]

/-- Every `SuperCol α` is weakly increasing in `Fin N`. -/
theorem superCol_mono {N h : ℕ} {α : Fin N → Bool} {c : Fin h → Fin N}
    (hc : ∀ ⦃i j : Fin h⦄, i < j → superRel α (c i) (c j)) {i j : Fin h} (hij : i ≤ j) :
    c i ≤ c j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have := hc hlt; simp only [superRel] at this
    exact Fin.le_def.mpr (by split_ifs at this <;> omega)

private def swapCut {N c : ℕ} (α : Fin N → Bool)
    (a : Fin c → Fin N) (b : Fin (c + 1) → Fin N) : ℕ :=
  Nat.find (p := fun k : ℕ ↦ ∀ r (hr : r < c), k ≤ r →
      ¬ superRel α (a ⟨r, hr⟩) (b ⟨r + 1, by omega⟩))
    ⟨c, fun _ hr hkr ↦ absurd hr (not_lt.mpr hkr)⟩

private theorem swapCut_le {N c : ℕ} (α : Fin N → Bool)
    (a : Fin c → Fin N) (b : Fin (c + 1) → Fin N) : swapCut α a b ≤ c :=
  Nat.find_min' _ fun _ hr hkr ↦ absurd hr (not_lt.mpr hkr)

private theorem swapCut_spec {N c : ℕ} (α : Fin N → Bool)
    (a : Fin c → Fin N) (b : Fin (c + 1) → Fin N) {r : ℕ} (hr : r < c) (hkr : swapCut α a b ≤ r) :
    ¬ superRel α (a ⟨r, hr⟩) (b ⟨r + 1, by omega⟩) :=
  Nat.find_spec (p := fun k : ℕ ↦ ∀ r (hr : r < c), k ≤ r →
      ¬ superRel α (a ⟨r, hr⟩) (b ⟨r + 1, by omega⟩))
    ⟨c, fun _ hr hkr ↦ absurd hr (not_lt.mpr hkr)⟩ r hr hkr

private theorem swapCut_prev {N c : ℕ} (α : Fin N → Bool)
    (a : Fin c → Fin N) (b : Fin (c + 1) → Fin N) (hpos : 0 < swapCut α a b) :
    superRel α (a ⟨swapCut α a b - 1, by have := swapCut_le α a b; omega⟩)
      (b ⟨swapCut α a b, by have := swapCut_le α a b; omega⟩) := by
  have hlt := Nat.find_min (p := fun k : ℕ ↦ ∀ r (hr : r < c), k ≤ r →
      ¬ superRel α (a ⟨r, hr⟩) (b ⟨r + 1, by omega⟩))
    ⟨c, fun _ hr hkr ↦ absurd hr (not_lt.mpr hkr)⟩ (Nat.sub_lt hpos zero_lt_one)
  push Not at hlt; rcases hlt with ⟨r, hr, hkr, hrel⟩
  have hreq : r = swapCut α a b - 1 := by
    change swapCut α a b - 1 ≤ r at hkr
    by_contra hne; exact swapCut_spec α a b hr (by omega) hrel
  subst hreq; convert hrel using 2; ext; simp [Nat.sub_add_cancel hpos]

private def swapColA {N c : ℕ} (α : Fin N → Bool)
    (a : Fin c → Fin N) (b : Fin (c + 1) → Fin N) (r : Fin (c + 1)) : Fin N :=
  if hr : (r : ℕ) < swapCut α a b then a ⟨r, by have := swapCut_le α a b; omega⟩ else b r

private def swapColB {N c : ℕ} (α : Fin N → Bool)
    (a : Fin c → Fin N) (b : Fin (c + 1) → Fin N) (r : Fin c) : Fin N :=
  if (r : ℕ) < swapCut α a b then b ⟨r, by omega⟩ else a r

private theorem superCol_swapColA {N c : ℕ} {α : Fin N → Bool}
    {a : Fin c → Fin N} {b : Fin (c + 1) → Fin N}
    (ha : ∀ ⦃i j : Fin c⦄, i < j → superRel α (a i) (a j))
    (hb : ∀ ⦃i j : Fin (c + 1)⦄, i < j → superRel α (b i) (b j))
    {i j : Fin (c + 1)} (hij : i < j) :
    superRel α (swapColA α a b i) (swapColA α a b j) := by
  dsimp only [swapColA]; split_ifs with hi hj hj
  · exact ha hij
  · have hprev := swapCut_prev α a b (by omega)
    have h1 : (a ⟨i, by have := swapCut_le α a b; omega⟩ : ℕ) ≤
        (a ⟨swapCut α a b - 1, by have := swapCut_le α a b; omega⟩ : ℕ) :=
      superCol_mono ha (Fin.mk_le_mk.mpr (by omega))
    have h2 : (b ⟨swapCut α a b, by have := swapCut_le α a b; omega⟩ : ℕ) ≤ (b j : ℕ) :=
      superCol_mono hb (Fin.mk_le_mk.mpr (by omega))
    by_cases heq : (i : ℕ) = swapCut α a b - 1
    · have hia : a ⟨i, by have := swapCut_le α a b; omega⟩ =
          a ⟨swapCut α a b - 1, by have := swapCut_le α a b; omega⟩ := congrArg a (Fin.ext heq)
      simp only [superRel, hia] at hprev ⊢; omega
    · have hlt := ha (show (⟨i, by have := swapCut_le α a b; omega⟩ : Fin c) <
          ⟨swapCut α a b - 1, by have := swapCut_le α a b; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      simp only [superRel] at hlt hprev ⊢; split_ifs at hlt hprev ⊢ <;> omega
  · exact absurd (Nat.lt_trans hij hj) hi
  · exact hb hij

private theorem superCol_swapColB {N c : ℕ} {α : Fin N → Bool}
    {a : Fin c → Fin N} {b : Fin (c + 1) → Fin N}
    (ha : ∀ ⦃i j : Fin c⦄, i < j → superRel α (a i) (a j))
    (hb : ∀ ⦃i j : Fin (c + 1)⦄, i < j → superRel α (b i) (b j))
    {i j : Fin c} (hij : i < j) :
    superRel α (swapColB α a b i) (swapColB α a b j) := by
  dsimp only [swapColB]; split_ifs with hi hj hj
  · exact hb hij
  · have h1 := hb (show (⟨i.val, by omega⟩ : Fin (c + 1)) < ⟨j.val + 1, by omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    have h2 := swapCut_spec α a b j.isLt (not_lt.mp hj)
    simp only [Fin.eta] at h2
    simp only [superRel] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega
  · exact absurd (Nat.lt_trans hij hj) hi
  · exact ha hij

private theorem swapCut_swapCol {N c : ℕ} {α : Fin N → Bool}
    {a : Fin c → Fin N} {b : Fin (c + 1) → Fin N}
    (hb : ∀ ⦃i j : Fin (c + 1)⦄, i < j → superRel α (b i) (b j)) :
    swapCut α (swapColB α a b) (swapColA α a b) = swapCut α a b := by
  refine le_antisymm (Nat.find_min' _ fun r hr hkr ↦ ?_) ?_
  · dsimp only [swapColA, swapColB]
    rw [dite_eq_right (by omega), ite_eq_right (by omega)]
    exact swapCut_spec α a b hr hkr
  · by_contra hlt; push Not at hlt
    have hspec := swapCut_spec α (swapColB α a b) (swapColA α a b)
      (by have := swapCut_le α a b; omega) (Nat.le_sub_one_of_lt hlt)
    dsimp only [swapColA, swapColB] at hspec
    rw [dite_eq_right (by omega), ite_eq_left (by omega)] at hspec
    exact hspec (hb (Fin.mk_lt_mk.mpr (by omega)))

private theorem superPairCoinv_swap_left {N c hx : ℕ} {α : Fin N → Bool}
    {a : Fin c → Fin N} {b : Fin (c + 1) → Fin N} (x : Fin hx → Fin N) :
    superPairCoinv α x (swapColA α a b) + superPairCoinv α x (swapColB α a b) =
      superPairCoinv α x a + superPairCoinv α x b := by
  have hcard {h : ℕ} (hh : h ≤ c + 1) (g : Fin h → Fin N) : superPairCoinv α x g =
      ∑ r ∈ range (min hx (c + 1)), if ∃ (h1 : r < hx) (h2 : r < h),
        superRel α (x ⟨r, h1⟩) (g ⟨r, h2⟩) ∧
          ∀ h1' : r + 1 < hx, superRel α (g ⟨r, h2⟩) (x ⟨r + 1, h1'⟩) then 1 else 0 := by
    rw [superPairCoinv, Finset.card_filter]
    exact sum_subset (range_mono (min_le_min_left hx hh)) fun r _ hr ↦
      ite_eq_right fun ⟨h1, h2, _⟩ ↦ hr (mem_range.mpr (lt_min h1 h2))
  rw [hcard le_rfl (swapColA α a b), hcard (Nat.le_succ c) (swapColB α a b),
    hcard (Nat.le_succ c) a, hcard le_rfl b, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrx : r < hx := (mem_range.mp hr).trans_le (min_le_left _ _)
  have hrc : r < c + 1 := (mem_range.mp hr).trans_le (min_le_right _ _)
  by_cases hrc' : r < c
  · simp only [hrx, hrc, hrc', exists_true_left, swapColA, swapColB]
    by_cases hlt : r < swapCut α a b
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]; exact add_comm _ _
  · have hreq : r = c := by omega
    subst hreq; have hnc : ¬ r < swapCut α a b := not_lt.mpr (swapCut_le α a b)
    simp [hrx, hrc, swapColA, hnc]

private theorem superPairCoinv_swap_right {N c hy : ℕ} {α : Fin N → Bool}
    {a : Fin c → Fin N} {b : Fin (c + 1) → Fin N}
    (ha : ∀ ⦃i j : Fin c⦄, i < j → superRel α (a i) (a j))
    (hb : ∀ ⦃i j : Fin (c + 1)⦄, i < j → superRel α (b i) (b j))
    (y : Fin hy → Fin N) :
    superPairCoinv α (swapColA α a b) y + superPairCoinv α (swapColB α a b) y =
      superPairCoinv α a y + superPairCoinv α b y := by
  have hcard {h : ℕ} (hh : h ≤ c + 1) (g : Fin h → Fin N) : superPairCoinv α g y =
      ∑ r ∈ range (min (c + 1) hy), if ∃ (h1 : r < h) (h2 : r < hy),
        superRel α (g ⟨r, h1⟩) (y ⟨r, h2⟩) ∧
          ∀ h1' : r + 1 < h, superRel α (y ⟨r, h2⟩) (g ⟨r + 1, h1'⟩) then 1 else 0 := by
    rw [superPairCoinv, Finset.card_filter]
    exact sum_subset (range_mono (min_le_min_right hy hh)) fun r _ hr ↦
      ite_eq_right fun ⟨h1, h2, _⟩ ↦ hr (mem_range.mpr (lt_min h1 h2))
  rw [hcard le_rfl (swapColA α a b), hcard (Nat.le_succ c) (swapColB α a b),
    hcard (Nat.le_succ c) a, hcard le_rfl b, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrc : r < c + 1 := (mem_range.mp hr).trans_le (min_le_left _ _)
  have hry : r < hy := (mem_range.mp hr).trans_le (min_le_right _ _)
  by_cases hlt : r + 1 < swapCut α a b
  · have hrk : r < swapCut α a b := by omega
    have hrc' : r < c := by have := swapCut_le α a b; omega
    have hr1c : r + 1 < c := by have := swapCut_le α a b; omega
    have hr1c1 : r + 1 < c + 1 := by omega
    simp only [hrc, hrc', hry, exists_true_left, hr1c, hr1c1, forall_true_left,
      swapColA, swapColB, hrk, hlt, ↓reduceDIte, ↓reduceIte]
  · by_cases hge : swapCut α a b ≤ r
    · by_cases hrc' : r < c
      · have h1 : ¬ r < swapCut α a b := by omega
        have h2 : ¬ r + 1 < swapCut α a b := by omega
        simp only [hrc, hrc', hry, exists_true_left, swapColA, swapColB, h1, h2, ↓reduceDIte,
          ↓reduceIte]; exact add_comm _ _
      · have hreq : r = c := by omega
        subst hreq; have hnc : ¬ r < swapCut α a b := not_lt.mpr (swapCut_le α a b)
        simp [hrc, hry, swapColA, hnc]
    · have hpos : 0 < swapCut α a b := by omega
      have hrc' : r < c := by have := swapCut_le α a b; omega
      have hrk : r < swapCut α a b := by omega
      have h1 : ¬ r + 1 < swapCut α a b := by omega
      have hab1 : superRel α (a ⟨r, hrc'⟩) (b ⟨r + 1, by omega⟩) := by
        have hp := swapCut_prev α a b hpos
        convert hp using 2 <;> (ext; dsimp; omega)
      simp only [hrc, hrc', hry, exists_true_left, swapColA, swapColB, hrk, h1, ↓reduceDIte,
        ↓reduceIte]
      by_cases hkc : r + 1 < c
      · have hba1 : superRel α (b ⟨r, by omega⟩) (a ⟨r + 1, hkc⟩) := by
          have h1' := hb (show (⟨r, hrc⟩ : Fin (c + 1)) < ⟨r + 1 + 1, by omega⟩ from
            Fin.mk_lt_mk.mpr (by omega))
          have h2' := swapCut_spec α a b hkc (by omega)
          simp only [superRel] at h1' h2' ⊢; split_ifs at h1' h2' ⊢ <;> omega
        have ha1 := ha (show (⟨r, hrc'⟩ : Fin c) < ⟨r + 1, hkc⟩ from Fin.mk_lt_mk.mpr (by omega))
        have hb1 := hb (show (⟨r, hrc⟩ : Fin (c + 1)) < ⟨r + 1, by omega⟩ from
          Fin.mk_lt_mk.mpr (by omega))
        simp only [hkc, show r + 1 < c + 1 by omega, forall_true_left]
        simp only [superRel] at hab1 hba1 ha1 hb1 ⊢
        split_ifs at hab1 hba1 ha1 hb1 ⊢ <;> omega
      · have hb1 := hb (show (⟨r, hrc⟩ : Fin (c + 1)) < ⟨r + 1, by omega⟩ from
          Fin.mk_lt_mk.mpr (by omega))
        simp only [hkc, show r + 1 < c + 1 by omega, forall_true_left, IsEmpty.forall_iff, and_true]
        simp only [superRel] at hab1 hb1 ⊢
        split_ifs at hab1 hb1 ⊢ <;> omega

private theorem superPairCoinv_swap_self {N c : ℕ} {α : Fin N → Bool}
    {a : Fin c → Fin N} {b : Fin (c + 1) → Fin N}
    (hb : ∀ ⦃i j : Fin (c + 1)⦄, i < j → superRel α (b i) (b j)) :
    superPairCoinv α (swapColA α a b) (swapColB α a b) = superPairCoinv α a b := by
  dsimp only [superPairCoinv]
  rw [min_eq_right (Nat.le_succ c), min_eq_left (Nat.le_succ c)]
  refine congrArg Finset.card (ext fun r ↦ ?_)
  simp only [mem_filter, mem_range]; refine and_congr_right fun hrc ↦ ?_
  have hrc1 : r < c + 1 := by omega
  simp only [hrc, hrc1, exists_true_left]
  by_cases hlt : r + 1 < swapCut α a b
  · have hrk : r < swapCut α a b := by omega
    simp only [swapColA, swapColB, hrk, hlt, ↓reduceDIte, ↓reduceIte,
      show r + 1 < c + 1 by omega, show r + 1 < c by have := swapCut_le α a b; omega,
      forall_true_left]
  · by_cases hge : swapCut α a b ≤ r
    · have h1 : ¬ r < swapCut α a b := by omega
      have h2 : ¬ r + 1 < swapCut α a b := by omega
      have hsp := swapCut_spec α a b hrc hge
      have hblt := hb (show (⟨r, hrc1⟩ : Fin (c + 1)) < ⟨r + 1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by omega))
      simp only [swapColA, swapColB, h1, h2, ↓reduceDIte, ↓reduceIte, show r + 1 < c + 1 by omega,
        forall_true_left]
      simp only [superRel] at hsp hblt ⊢
      split_ifs at hsp hblt ⊢ <;> omega
    · have hrk : r < swapCut α a b := by omega
      have h1 : ¬ r + 1 < swapCut α a b := by omega
      have hblt := hb (show (⟨r, hrc1⟩ : Fin (c + 1)) < ⟨r + 1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by omega))
      simp only [swapColA, swapColB, hrk, h1, ↓reduceDIte, ↓reduceIte, show r + 1 < c + 1 by omega,
        forall_true_left, hblt, and_true]
      refine (and_iff_left_of_imp fun _ hkc ↦ ?_).symm
      have hblt2 := hb (show (⟨r, hrc1⟩ : Fin (c + 1)) < ⟨r + 1 + 1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by omega))
      have hsp := swapCut_spec α a b hkc (by omega)
      simp only [superRel] at hblt2 hsp ⊢; split_ifs at hblt2 hsp ⊢ <;> omega

private theorem swapColB_swap_invol {N c : ℕ} {α : Fin N → Bool}
    {a : Fin c → Fin N} {b : Fin (c + 1) → Fin N}
    (hb : ∀ ⦃i j : Fin (c + 1)⦄, i < j → superRel α (b i) (b j)) (r : Fin c) :
    swapColB α (swapColB α a b) (swapColA α a b) r = a r := by
  simp only [swapColB, swapCut_swapCol hb, swapColA]
  by_cases hr : (r : ℕ) < swapCut α a b <;> simp [hr]

private theorem swapColA_swap_invol {N c : ℕ} {α : Fin N → Bool}
    {a : Fin c → Fin N} {b : Fin (c + 1) → Fin N}
    (hb : ∀ ⦃i j : Fin (c + 1)⦄, i < j → superRel α (b i) (b j)) (r : Fin (c + 1)) :
    swapColA α (swapColB α a b) (swapColA α a b) r = b r := by
  simp only [swapColA, swapCut_swapCol hb, swapColB]
  by_cases hr : (r : ℕ) < swapCut α a b <;> simp [hr]

/-- Swapping adjacent columns of heights `c` and `c + 1` preserves `superPoly`. -/
theorem superPoly_swap_succ {S : Type*} [CommRing S] [Algebra ℤ[X] S] {N k : ℕ}
    (α : Fin N → Bool) (w : Fin N → S) {h h' : Fin k → ℕ} {j : ℕ} (hj : j + 1 < k)
    (hc : h ⟨j, by omega⟩ + 1 = h ⟨j + 1, hj⟩)
    (hh' : h' = h ∘ Equiv.swap (⟨j, by omega⟩ : Fin k) ⟨j + 1, hj⟩) :
    superPoly α w h = superPoly α w h' := by
  let j0 : Fin k := ⟨j, by omega⟩; let j1 : Fin k := ⟨j + 1, hj⟩
  have hjne : j0 ≠ j1 := fun e ↦ by have := congrArg Fin.val e; dsimp [j0, j1] at this; omega
  let c := h j0
  have h1 : h j1 = c + 1 := hc.symm
  have hh'0 : h' j0 = c + 1 := by rw [hh']; simp [j0, j1, h1]
  have hh'1 : h' j1 = c := by rw [hh']; simp [j0, j1, c]
  have hh'o {l : Fin k} (h0 : l ≠ j0) (h1' : l ≠ j1) : h' l = h l := by
    rw [hh']; exact congrArg h (Equiv.swap_apply_of_ne_of_ne h0 h1')
  let mapF (f : SuperFilling α h) : SuperFilling α h' := fun l ↦
    if hl0 : l = j0 then
      ⟨fun r ↦ swapColA α (f j0).val (fun r' ↦ (f j1).val (r'.cast h1.symm))
          (r.cast (by rw [hl0, hh'0])),
        fun _ _ hij ↦ superCol_swapColA (f j0).property (fun _ _ h' ↦ (f j1).property h') hij⟩
    else if hl1 : l = j1 then
      ⟨fun r ↦ swapColB α (f j0).val (fun r' ↦ (f j1).val (r'.cast h1.symm))
          (r.cast (by rw [hl1, hh'1])),
        fun _ _ hij ↦ superCol_swapColB (f j0).property (fun _ _ h' ↦ (f j1).property h') hij⟩
    else ⟨fun r ↦ (f l).val (r.cast (hh'o hl0 hl1)), fun _ _ hij ↦ (f l).property hij⟩
  let invF (g : SuperFilling α h') : SuperFilling α h := fun l ↦
    if hl0 : l = j0 then
      ⟨fun r ↦ swapColB α (fun r' ↦ (g j1).val (r'.cast hh'1.symm))
          (fun r' ↦ (g j0).val (r'.cast hh'0.symm)) (r.cast (by rw [hl0])),
        fun _ _ hij ↦ superCol_swapColB (a := fun r' : Fin c ↦ (g j1).val (r'.cast hh'1.symm))
          (b := fun r' : Fin (c + 1) ↦ (g j0).val (r'.cast hh'0.symm))
          (fun _ _ h' ↦ (g j1).property h') (fun _ _ h' ↦ (g j0).property h') hij⟩
    else if hl1 : l = j1 then
      ⟨fun r ↦ swapColA α (fun r' ↦ (g j1).val (r'.cast hh'1.symm))
          (fun r' ↦ (g j0).val (r'.cast hh'0.symm)) (r.cast (by rw [hl1, h1])),
        fun _ _ hij ↦ superCol_swapColA (a := fun r' : Fin c ↦ (g j1).val (r'.cast hh'1.symm))
          (b := fun r' : Fin (c + 1) ↦ (g j0).val (r'.cast hh'0.symm))
          (fun _ _ h' ↦ (g j1).property h') (fun _ _ h' ↦ (g j0).property h') hij⟩
    else ⟨fun r ↦ (g l).val (r.cast (hh'o hl0 hl1).symm), fun _ _ hij ↦ (g l).property hij⟩
  have hli (f : SuperFilling α h) : invF (mapF f) = f := by
    funext l; apply Subtype.ext; funext r
    by_cases hl0 : l = j0
    · subst hl0; simp only [invF, mapF, ↓reduceDIte, hjne.symm]
      exact swapColB_swap_invol (fun _ _ h' ↦ (f j1).property h') r
    · by_cases hl1 : l = j1
      · subst hl1; simp only [invF, mapF, hl0, ↓reduceDIte]
        simpa using swapColA_swap_invol (a := (f j0).val)
          (b := fun r' : Fin (c + 1) ↦ (f j1).val (r'.cast h1.symm))
          (fun _ _ h' ↦ (f j1).property h') (r.cast h1)
      · simp [invF, mapF, hl0, hl1]
  have hri (g : SuperFilling α h') : mapF (invF g) = g := by
    funext l; apply Subtype.ext; funext r
    by_cases hl0 : l = j0
    · subst hl0; simp only [invF, mapF, ↓reduceDIte, hjne.symm]
      simpa using swapColA_swap_invol
        (a := fun r' : Fin c ↦ (g j1).val (r'.cast hh'1.symm))
        (b := fun r' : Fin (c + 1) ↦ (g j0).val (r'.cast hh'0.symm))
        (fun _ _ h' ↦ (g j0).property h') (r.cast hh'0)
    · by_cases hl1 : l = j1
      · subst hl1; simp only [invF, mapF, hl0, ↓reduceDIte]
        simpa using swapColB_swap_invol
          (a := fun r' : Fin c ↦ (g j1).val (r'.cast hh'1.symm))
          (b := fun r' : Fin (c + 1) ↦ (g j0).val (r'.cast hh'0.symm))
          (fun _ _ h' ↦ (g j0).property h') (r.cast hh'1)
      · simp [invF, mapF, hl0, hl1]
  refine sum_bij (fun f _ ↦ mapF f) (fun _ _ ↦ mem_univ _)
    (fun f₁ _ f₂ _ e ↦ by rw [← hli f₁, ← hli f₂, e]) (fun g _ ↦ ⟨invF g, mem_univ _, hri g⟩)
    fun f _ ↦ ?_
  have hcast_cp {n₁ n₂ n₁' n₂' : ℕ} (e₁ : n₁ = n₁') (e₂ : n₂ = n₂') (u : Fin n₁' → Fin N)
      (v : Fin n₂' → Fin N) :
      superPairCoinv α (fun r : Fin n₁ ↦ u (r.cast e₁)) (fun r : Fin n₂ ↦ v (r.cast e₂)) =
        superPairCoinv α u v := by subst e₁; subst e₂; rfl
  have hcast_cp_r {n₁ n₂ n₂' : ℕ} (e₂ : n₂ = n₂') (u : Fin n₁ → Fin N) (v : Fin n₂' → Fin N) :
      superPairCoinv α u (fun r : Fin n₂ ↦ v (r.cast e₂)) = superPairCoinv α u v := by
    subst e₂; rfl
  have hcast_cp_l {n₁ n₁' n₂ : ℕ} (e₁ : n₁ = n₁') (u : Fin n₁' → Fin N) (v : Fin n₂ → Fin N) :
      superPairCoinv α (fun r : Fin n₁ ↦ u (r.cast e₁)) v = superPairCoinv α u v := by
    subst e₁; rfl
  have hprod_cast {n₁ n₂ : ℕ} (e : n₁ = n₂) (u : Fin n₂ → Fin N) :
      (∏ r : Fin n₁, w (u (r.cast e))) = ∏ r : Fin n₂, w (u r) := by subst e; rfl
  let a := (f j0).val; let b : Fin (c + 1) → Fin N := fun r' ↦ (f j1).val (r'.cast h1.symm)
  have hcoinv : superCoinv f = superCoinv (mapF f) := by
    have hsplit (F : Fin k → Fin k → ℕ) :
        (∑ l₁ : Fin k, ∑ l₂ : Fin k, if l₁ < l₂ then F l₁ l₂ else 0) =
        F j0 j1 + (∑ l ∈ (univ.erase j0).erase j1, if l < j0 then F l j0 + F l j1 else 0) +
        (∑ l ∈ (univ.erase j0).erase j1, if j1 < l then F j0 l + F j1 l else 0) +
        ∑ l₁ ∈ (univ.erase j0).erase j1, ∑ l₂ ∈ (univ.erase j0).erase j1,
          if l₁ < l₂ then F l₁ l₂ else 0 := by
      have hno (l : Fin k) (h0 : l ≠ j0) (h1' : l ≠ j1) :
          (l < j0 ↔ l < j1) ∧ (j0 < l ↔ j1 < l) := by
        have : l.val ≠ j := fun e ↦ h0 (Fin.ext e)
        have : l.val ≠ j + 1 := fun e ↦ h1' (Fin.ext e)
        exact ⟨by simp only [Fin.lt_def]; dsimp [j0, j1]; omega,
          by simp only [Fin.lt_def]; dsimp [j0, j1]; omega⟩
      rw [← add_sum_erase _ _ (mem_univ j0),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hjne.symm, mem_univ j1⟩)]
      simp_rw [← add_sum_erase _ _ (mem_univ j0),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hjne.symm, mem_univ j1⟩)]
      simp only [lt_irrefl, ↓reduceIte, show j0 < j1 from Nat.lt_succ_self j,
        show ¬ j1 < j0 from Nat.not_lt.mpr (Nat.le_succ j), zero_add, sum_add_distrib]
      have h1' : (∑ x ∈ (univ.erase j0).erase j1, if x < j0 then F x j0 else 0) +
          (∑ x ∈ (univ.erase j0).erase j1, if x < j1 then F x j1 else 0) =
          ∑ x ∈ (univ.erase j0).erase j1, if x < j0 then F x j0 + F x j1 else 0 := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun l hl ↦ ?_
        have hlt := (hno l (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1).1
        simp only [← hlt]; by_cases hlj : l < j0 <;> simp [hlj]
      have h2' : (∑ x ∈ (univ.erase j0).erase j1, if j0 < x then F j0 x else 0) +
          (∑ x ∈ (univ.erase j0).erase j1, if j1 < x then F j1 x else 0) =
          ∑ x ∈ (univ.erase j0).erase j1, if j1 < x then F j0 x + F j1 x else 0 := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun l hl ↦ ?_
        have hlt := (hno l (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1).2
        simp only [hlt]; by_cases hlj : j1 < l <;> simp [hlj]
      omega
    dsimp only [superCoinv]; rw [hsplit, hsplit]
    have heq_self : superPairCoinv α (f j0).val (f j1).val =
        superPairCoinv α (mapF f j0).val (mapF f j1).val := by
      simp only [mapF, ↓reduceDIte, hjne.symm]
      rw [hcast_cp hh'0 hh'1, superPairCoinv_swap_self (fun _ _ h' ↦ (f j1).property h'),
        hcast_cp_r h1.symm (f j0).val (f j1).val]
    have heq_L : ∑ l ∈ (univ.erase j0).erase j1, (if l < j0 then
          superPairCoinv α (f l).val (f j0).val + superPairCoinv α (f l).val (f j1).val else 0) =
        ∑ l ∈ (univ.erase j0).erase j1, (if l < j0 then
          superPairCoinv α (mapF f l).val (mapF f j0).val +
            superPairCoinv α (mapF f l).val (mapF f j1).val else 0) :=
      sum_congr rfl fun l hl ↦ by
        have h0 := (mem_erase.mp (mem_erase.mp hl).2).1; have h1' := (mem_erase.mp hl).1
        simp only [mapF, h0, h1', ↓reduceDIte, hjne.symm]
        rw [hcast_cp (hh'o h0 h1') hh'0, hcast_cp (hh'o h0 h1') hh'1,
          superPairCoinv_swap_left (f l).val, hcast_cp_r h1.symm (f l).val (f j1).val]
    have heq_R : ∑ l ∈ (univ.erase j0).erase j1, (if j1 < l then
          superPairCoinv α (f j0).val (f l).val + superPairCoinv α (f j1).val (f l).val else 0) =
        ∑ l ∈ (univ.erase j0).erase j1, (if j1 < l then
          superPairCoinv α (mapF f j0).val (mapF f l).val +
            superPairCoinv α (mapF f j1).val (mapF f l).val else 0) :=
      sum_congr rfl fun l hl ↦ by
        have h0 := (mem_erase.mp (mem_erase.mp hl).2).1; have h1' := (mem_erase.mp hl).1
        simp only [mapF, h0, h1', ↓reduceDIte, hjne.symm]
        rw [hcast_cp hh'0 (hh'o h0 h1'), hcast_cp hh'1 (hh'o h0 h1'),
          superPairCoinv_swap_right (f j0).property (fun _ _ h' ↦ (f j1).property h') (f l).val,
          hcast_cp_l h1.symm (f j1).val (f l).val]
    have heq_O : ∑ l₁ ∈ (univ.erase j0).erase j1, ∑ l₂ ∈ (univ.erase j0).erase j1,
          (if l₁ < l₂ then superPairCoinv α (f l₁).val (f l₂).val else 0) =
        ∑ l₁ ∈ (univ.erase j0).erase j1, ∑ l₂ ∈ (univ.erase j0).erase j1,
          (if l₁ < l₂ then superPairCoinv α (mapF f l₁).val (mapF f l₂).val else 0) :=
      sum_congr rfl fun l₁ hl₁ ↦ sum_congr rfl fun l₂ hl₂ ↦ by
        have h10 := (mem_erase.mp (mem_erase.mp hl₁).2).1; have h11 := (mem_erase.mp hl₁).1
        have h20 := (mem_erase.mp (mem_erase.mp hl₂).2).1; have h21 := (mem_erase.mp hl₂).1
        simp only [mapF, h10, h11, h20, h21, ↓reduceDIte]
        rw [hcast_cp (hh'o h10 h11) (hh'o h20 h21)]
    rw [heq_self, heq_L, heq_R, heq_O]
  have hmon : (∏ l : Fin k, ∏ r : Fin (h l), w ((f l).val r)) =
      ∏ l : Fin k, ∏ r : Fin (h' l), w ((mapF f l).val r) := by
    rw [← mul_prod_erase _ _ (mem_univ j0),
      ← mul_prod_erase _ _ (mem_erase.mpr ⟨hjne.symm, mem_univ j1⟩),
      ← mul_prod_erase _ _ (mem_univ j0),
      ← mul_prod_erase _ _ (mem_erase.mpr ⟨hjne.symm, mem_univ j1⟩), ← mul_assoc, ← mul_assoc]
    congr 1
    · simp only [mapF, ↓reduceDIte, hjne.symm]
      rw [hprod_cast hh'0, hprod_cast hh'1, ← hprod_cast h1.symm (f j1).val,
        Fin.prod_univ_castSucc (fun r : Fin (c + 1) ↦ w (b r)),
        Fin.prod_univ_castSucc (fun r : Fin (c + 1) ↦ w (swapColA α a b r))]
      have hlast : swapColA α a b (Fin.last c) = b (Fin.last c) := by
        dsimp only [swapColA]
        exact dite_eq_right (by simpa [Fin.val_last] using not_lt.mpr (swapCut_le α a b))
      rw [hlast, show (∏ r : Fin c, w (a r)) *
          ((∏ r : Fin c, w (b r.castSucc)) * w (b (Fin.last c))) =
          (∏ r : Fin c, (w (a r) * w (b r.castSucc))) * w (b (Fin.last c)) by
          rw [prod_mul_distrib]; ring,
        show ((∏ r : Fin c, w (swapColA α a b r.castSucc)) *
          w (b (Fin.last c))) * (∏ r : Fin c, w (swapColB α a b r)) =
          (∏ r : Fin c, (w (swapColA α a b r.castSucc) * w (swapColB α a b r))) *
            w (b (Fin.last c)) by rw [prod_mul_distrib]; ring]
      congr 1; refine prod_congr rfl fun r _ ↦ ?_
      dsimp only [swapColA, swapColB, Fin.val_castSucc]
      by_cases hr : (r : ℕ) < swapCut α a b
      · rw [dite_eq_left hr, ite_eq_left hr]; rfl
      · rw [dite_eq_right hr, ite_eq_right hr, mul_comm]
    · refine prod_congr rfl fun l hl ↦ ?_
      have h0 := (mem_erase.mp (mem_erase.mp hl).2).1; have h1' := (mem_erase.mp hl).1
      simp only [mapF, h0, h1', ↓reduceDIte]; exact (hprod_cast (hh'o h0 h1') (f l).val).symm
  rw [hcoinv, hmon]

/-- Decreasing a subset `T` of columns of a monotone profile `h` by `1` produces a `superPoly`
depending only on the number of elements of `T` in each constant-height block of `h`. -/
theorem superPoly_sort_step_mono {S : Type*} [CommRing S] [Algebra ℤ[X] S] {N k : ℕ}
    (α : Fin N → Bool) (w : Fin N → S) (h : Fin k → ℕ) (T : Finset (Fin k))
    (hmono : Monotone h) (hT : ∀ j ∈ T, 0 < h j) :
    superPoly α w (fun j ↦ if j ∈ T then h j - 1 else h j) =
      superPoly α w (fun j ↦
        let L := (univ.filter fun l : Fin k ↦ h l < h j).card
        let a := (T.filter fun l : Fin k ↦ h l = h j).card
        if h j = 0 then 0 else if (j : ℕ) < L + a then h j - 1 else h j) := by
  let g (U : Finset (Fin k)) : Fin k → ℕ := fun j ↦ if j ∈ U then h j - 1 else h j
  let inv (U : Finset (Fin k)) : ℕ :=
    (univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ h p.1 = h p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U).card
  induction hn : inv T using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0; congr 1; funext j
      by_cases hj0 : h j = 0
      · simp [hj0, show j ∉ T from fun hm ↦ by have := hT j hm; omega]
      · simp only [hj0, ↓reduceIte]
        have hno : ∀ l₁ l₂ : Fin k, l₁ < l₂ → h l₁ = h l₂ → l₂ ∈ T → l₁ ∈ T := by
          intro l₁ l₂ hlt heq h2; by_contra h1
          have hpos : 0 < inv T := Finset.card_pos.mpr ⟨(l₁, l₂), mem_filter.mpr
            ⟨mem_univ _, hlt, heq, h1, h2⟩⟩
          omega
        let L := (univ.filter fun l : Fin k ↦ h l < h j).card
        let a := (T.filter fun l : Fin k ↦ h l = h j).card
        have hL_eq : univ.filter (fun l : Fin k ↦ h l < h j) = intSet k 0 L := by
          have hcard_lt (l : Fin k) : h l < h j ↔ (l : ℕ) < L := by
            constructor
            · intro hl
              have hc := card_le_card (s := intSet k 0 ((l : ℕ) + 1))
                (t := univ.filter fun x : Fin k ↦ h x < h j) fun x hx ↦
                mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt
                  (hmono (Fin.le_def.mpr (by have := mem_intSet.mp hx; omega))) hl⟩
              rw [card_intSet (Nat.zero_le _) (by omega), Nat.sub_zero] at hc; omega
            · intro hlt; by_contra hge; push Not at hge
              have hc := card_le_card (s := univ.filter fun x : Fin k ↦ h x < h j)
                (t := intSet k 0 l) fun x hx ↦ mem_intSet.mpr ⟨Nat.zero_le _, by
                  by_contra hxl
                  exact not_lt.mpr (hge.trans (hmono (Fin.le_def.mpr (by omega))))
                    (mem_filter.mp hx).2⟩
              rw [card_intSet (Nat.zero_le _) (by omega), Nat.sub_zero] at hc; omega
          ext l; simp [mem_intSet, hcard_lt]
        have hL_le : L ≤ (j : ℕ) := by
          by_contra hlt
          have := (mem_filter.mp ((Finset.ext_iff.mp hL_eq j).mpr
            (mem_intSet.mpr ⟨Nat.zero_le _, not_le.mp hlt⟩))).2
          omega
        have hT_iff : j ∈ T ↔ (j : ℕ) < L + a := by
          let TB := T.filter fun l : Fin k ↦ h l = h j
          have hTB_ge : ∀ l ∈ TB, L ≤ (l : ℕ) := fun l hl ↦ by
            by_contra hlt
            have := (mem_filter.mp ((Finset.ext_iff.mp hL_eq l).mpr
              (mem_intSet.mpr ⟨Nat.zero_le _, not_le.mp hlt⟩))).2
            have := (mem_filter.mp hl).2; omega
          have hLa_le : L + a ≤ k := by
            have hdisj : Disjoint (univ.filter fun l : Fin k ↦ h l < h j) TB :=
              disjoint_left.mpr fun l h1 h2 ↦ by
                have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            have := card_le_univ ((univ.filter fun l : Fin k ↦ h l < h j) ∪ TB)
            rw [card_union_of_disjoint hdisj] at this; simpa [L, a, TB] using this
          have hTB_eq : TB = intSet k L (L + a) := by
            refine eq_of_subset_of_card_le (fun l hl ↦ mem_intSet.mpr ⟨hTB_ge l hl, ?_⟩) ?_
            · by_contra hge; push Not at hge
              have hc := card_le_card (s := intSet k L ((l : ℕ) + 1)) (t := TB) fun x hx ↦ by
                have hxl := mem_intSet.mp hx
                by_cases he : x = l
                · exact he ▸ hl
                · have hxlt : x < l := Fin.lt_def.mpr (by omega)
                  have hxge : h j ≤ h x := by
                    by_contra hlt'
                    have := mem_intSet.mp ((Finset.ext_iff.mp hL_eq x).mp
                      (mem_filter.mpr ⟨mem_univ _, not_le.mp hlt'⟩))
                    omega
                  have hxeq : h x = h j := le_antisymm
                    ((hmono hxlt.le).trans (mem_filter.mp hl).2.le) hxge
                  exact mem_filter.mpr ⟨hno x l hxlt (hxeq.trans (mem_filter.mp hl).2.symm)
                    (mem_filter.mp hl).1, hxeq⟩
              rw [card_intSet (by omega) (by omega)] at hc
              change (l : ℕ) + 1 - L ≤ a at hc; omega
            · rw [card_intSet (Nat.le_add_right L a) hLa_le]
              change L + a - L ≤ a; omega
          have hj_in : j ∈ T ↔ j ∈ TB :=
            ⟨fun hm ↦ mem_filter.mpr ⟨hm, rfl⟩, fun hm ↦ (mem_filter.mp hm).1⟩
          rw [hj_in, hTB_eq, mem_intSet]; simp [hL_le]
        by_cases hjT : j ∈ T
        · rw [ite_eq_left hjT, ite_eq_left (hT_iff.mp hjT)]
        · rw [ite_eq_right hjT, ite_eq_right (mt hT_iff.mpr hjT)]
    · have hne : (univ.filter fun p : Fin k × Fin k ↦
          p.1 < p.2 ∧ h p.1 = h p.2 ∧ p.1 ∉ T ∧ p.2 ∈ T).Nonempty := by
        rw [← hn] at h0; exact Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hex : ∃ j : ℕ, ∃ hj : j + 1 < k, h ⟨j, by omega⟩ = h ⟨j + 1, hj⟩ ∧
          (⟨j, by omega⟩ : Fin k) ∉ T ∧ (⟨j + 1, hj⟩ : Fin k) ∈ T := by
        obtain ⟨⟨u, v⟩, huv⟩ := hne; rcases (mem_filter.mp huv).2 with ⟨huv', heq, huT, hvT⟩
        have huv_lt : u.val < v.val := huv'; have hv_lt : v.val < k := v.isLt
        obtain ⟨j, hj1, hj2, hju, hjv⟩ : ∃ j, u.val ≤ j ∧ ∃ hj2 : j + 1 ≤ v.val,
            (⟨j, by omega⟩ : Fin k) ∉ T ∧ (⟨j + 1, by omega⟩ : Fin k) ∈ T := by
          suffices ∀ d : ℕ, ∀ a b : Fin k, b.val - a.val = d → a < b → a ∉ T → b ∈ T →
              ∃ j, a.val ≤ j ∧ ∃ hj2 : j + 1 ≤ b.val,
                (⟨j, by have := b.isLt; omega⟩ : Fin k) ∉ T ∧
                  (⟨j + 1, by have := b.isLt; omega⟩ : Fin k) ∈ T from
            this (v.val - u.val) u v rfl huv' huT hvT
          intro d; induction d with
          | zero => intro a b hd hab _ _; exact absurd hab (Fin.not_lt.mpr (by omega))
          | succ d ihd =>
            intro a b hd hab haT hbT
            have ha_lt : a.val < k := a.isLt; have hb_lt : b.val < k :=
                b.isLt; have habv : a.val < b.val := hab
            by_cases hd0 : d = 0
            · have hb_eq : b = ⟨a.val + 1, by omega⟩ := Fin.ext (show b.val = a.val + 1 by omega)
              exact ⟨a.val, le_rfl, by omega, haT, hb_eq ▸ hbT⟩
            · let mid : Fin k := ⟨a.val + 1, by omega⟩
              by_cases hmid : mid ∈ T
              · exact ⟨a.val, le_rfl, by omega, haT, hmid⟩
              · obtain ⟨j, h1, h2, h3, h4⟩ := ihd mid b (by dsimp [mid]; omega)
                  (Fin.lt_def.mpr (by dsimp [mid]; omega)) hmid hbT
                exact ⟨j, by dsimp [mid] at h1; omega, h2, h3, h4⟩
        exact ⟨j, by omega, le_antisymm (hmono (Fin.mk_le_mk.mpr (Nat.le_succ j)))
          ((hmono (Fin.le_def.mpr hj2)).trans (heq.symm.trans_le (hmono (Fin.le_def.mpr hj1)))),
          hju, hjv⟩
      rcases hex with ⟨j, hj, heqh, hj0T, hj1T⟩
      let j0 : Fin k := ⟨j, by omega⟩; let j1 : Fin k := ⟨j + 1, hj⟩
      have heqh' : h j0 = h j1 := heqh
      let τ : Perm (Fin k) := Equiv.swap j0 j1
      have hhτ (x : Fin k) : h (τ x) = h x := by
        by_cases hx0 : x = j0
        · subst hx0; simp [τ, heqh']
        · by_cases hx1 : x = j1
          · subst hx1; simp [τ, heqh']
          · simp [τ, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
      let T' : Finset (Fin k) := T.map τ.toEmbedding
      have hT'_mem (l : Fin k) : l ∈ T' ↔ τ l ∈ T := by simp [T', τ, Equiv.symm_swap]
      have hT'_pos : ∀ l ∈ T', 0 < h l := fun l hl ↦ by
        rw [← hhτ l]; exact hT (τ l) ((hT'_mem l).mp hl)
      have hswap_g : g T = g T' ∘ τ := funext fun l ↦ by
        dsimp [g]; refine if_congr ?_ (by rw [hhτ]) (hhτ l).symm
        rw [hT'_mem]; simp [τ]
      have hhc : g T' j0 + 1 = g T' j1 := by
        dsimp [g]
        have hj0T' : j0 ∈ T' := (hT'_mem j0).mpr (by simpa [τ] using hj1T)
        have hj1T' : j1 ∉ T' := fun hc ↦ hj0T (by simpa [τ] using (hT'_mem j1).mp hc)
        rw [ite_eq_left hj0T', ite_eq_right hj1T', heqh']; have := hT j1 hj1T; omega
      have hinv_lt : inv T' < n := by
        rw [← hn]; dsimp only [inv]
        let A := univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ h p.1 = h p.2 ∧ p.1 ∉ T ∧ p.2 ∈ T
        let B := univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ h p.1 = h p.2 ∧ p.1 ∉ T' ∧ p.2 ∈ T'
        have hmap_in : ∀ p ∈ B, (τ p.1, τ p.2) ∈ A.erase (j0, j1) := fun ⟨p1, p2⟩ hp ↦ by
          rcases (mem_filter.mp hp).2 with ⟨h12, heq12, h1T', h2T'⟩
          rw [hT'_mem] at h1T' h2T'
          have h12v : p1.val < p2.val := h12
          have hne_pair : ¬(p1 = j0 ∧ p2 = j1) := fun ⟨e1, e2⟩ ↦ by
            subst e1; subst e2; dsimp only [τ] at h1T'
            rw [Equiv.swap_apply_left] at h1T'; exact h1T' hj1T
          have hlt' : τ p1 < τ p2 := by
            by_cases hp10 : p1 = j0
            · subst hp10; have h2n1 : p2 ≠ j1 := fun e ↦ hne_pair ⟨rfl, e⟩
              rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
                (fun e ↦ by subst e; exact lt_irrefl _ h12v) h2n1]
              have : p2.val ≠ j + 1 := fun e ↦ h2n1 (Fin.ext e)
              exact Fin.lt_def.mpr (by dsimp [j0, j1] at *; omega)
            · by_cases hp11 : p1 = j1
              · subst hp11; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
                  (fun e ↦ by subst e; dsimp [j0, j1] at h12v; omega)
                  (fun e ↦ by subst e; exact lt_irrefl _ h12v)]
                exact Fin.lt_def.mpr (by dsimp [j0, j1] at *; omega)
              · rw [Equiv.swap_apply_of_ne_of_ne hp10 hp11]
                by_cases hp20 : p2 = j0
                · subst hp20; rw [Equiv.swap_apply_left]
                  exact Fin.lt_def.mpr (by dsimp [j0, j1] at *; omega)
                · by_cases hp21 : p2 = j1
                  · subst hp21; rw [Equiv.swap_apply_right]
                    have : p1.val ≠ j := fun e ↦ hp10 (Fin.ext e)
                    exact Fin.lt_def.mpr (by dsimp [j0, j1] at *; omega)
                  · rw [Equiv.swap_apply_of_ne_of_ne hp20 hp21]; exact h12
          exact mem_erase.mpr ⟨fun e ↦ by
            have e1 : p1 = j1 := by simpa [τ] using congrArg (τ ∘ Prod.fst) e
            have e2 : p2 = j0 := by simpa [τ] using congrArg (τ ∘ Prod.snd) e
            subst e1; subst e2; dsimp [j0, j1] at h12v; omega,
            mem_filter.mpr ⟨mem_univ _, hlt', by rw [hhτ, hhτ, heq12], h1T', h2T'⟩⟩
        have hle1 : B.card ≤ (A.erase (j0, j1)).card := by
          rw [← card_image_of_injective B (f := fun p : Fin k × Fin k ↦ (τ p.1, τ p.2))
            (fun _ _ e ↦ Prod.ext (τ.injective (congrArg Prod.fst e))
              (τ.injective (congrArg Prod.snd e)))]
          exact card_le_card fun _ hx ↦ by
            rcases mem_image.mp hx with ⟨p, hp, rfl⟩; exact hmap_in p hp
        have hmemA : (j0, j1) ∈ A :=
          mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_self j, heqh', hj0T, hj1T⟩
        have := card_erase_add_one hmemA; change B.card < A.card; omega
      have hcard_eq (l : Fin k) : (T'.filter fun x : Fin k ↦ h x = h l).card =
          (T.filter fun x : Fin k ↦ h x = h l).card :=
        card_bij (fun x _ ↦ τ x)
          (fun x hx ↦ mem_filter.mpr ⟨(hT'_mem x).mp (mem_filter.mp hx).1,
            by rw [hhτ, (mem_filter.mp hx).2]⟩)
          (fun _ _ _ _ e ↦ τ.injective e)
          (fun x hx ↦ ⟨τ x, mem_filter.mpr ⟨(hT'_mem _).mpr
            (by simpa [τ] using (mem_filter.mp hx).1),
            by rw [hhτ, (mem_filter.mp hx).2]⟩, by simp [τ]⟩)
      rw [← superPoly_swap_succ α w hj hhc hswap_g, ih _ hinv_lt T' hT'_pos rfl]
      congr 1; funext l; simp only [hcard_eq l]

/-- Appending a weak letter with weight `x` and a strict letter with weight `-x` at the top of a
typed alphabet cancels identically on any monotone column-height profile `h`. -/
theorem superPoly_cancel_top_pair {S : Type*} [CommRing S] [Algebra ℤ[X] S] {N k : ℕ}
    (α : Fin N → Bool) (w : Fin N → S) (x : S) {h : Fin k → ℕ} (hmono : Monotone h) :
    superPoly (Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) α false) true)
      (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) w x) (-x)) h =
      superPoly α w h := by
  let α' : Fin (N + 2) → Bool :=
    Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) α false) true
  let w' : Fin (N + 2) → S :=
    Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) w x) (-x)
  let topW : Fin (N + 2) := (Fin.last N).castSucc
  let topS : Fin (N + 2) := Fin.last (N + 1)
  have hαW : α' topW = false := by simp [α', topW, Fin.snoc_castSucc, Fin.snoc_last]
  have hαS : α' topS = true := by simp [α', topS, Fin.snoc_last]
  have hwW : w' topW = x := by simp [w', topW, Fin.snoc_castSucc, Fin.snoc_last]
  have hwS : w' topS = -x := by simp [w', topS, Fin.snoc_last]
  have htop_cases {v : Fin (N + 2)} (hv : N ≤ (v : ℕ)) : v = topW ∨ v = topS := by
    by_cases h1 : (v : ℕ) = N
    · exact Or.inl (Fin.ext h1)
    · exact Or.inr (Fin.ext (by dsimp [topS]; omega))
  have htop_ne : topS ≠ topW := by simp [topW, topS, Fin.ext_iff]
  have hrel_right (z : Fin (N + 2)) : superRel α' z topW ↔ superRel α' z topS := by
    simp only [superRel, topW, topS, Fin.val_castSucc, Fin.val_last]
    by_cases hz : (z : ℕ) < N
    · split_ifs <;> omega
    · rcases htop_cases (not_lt.mp hz) with rfl | rfl <;>
        simp [topW, topS, hαW, hαS]
  have hrel_left_false {z : Fin (N + 2)} (hz : (z : ℕ) < N) (u : Fin (N + 2)) (hu : N ≤ (u : ℕ)) :
      ¬ superRel α' u z := by
    simp only [superRel]; split_ifs <;> omega
  have hα'_lt {v : Fin (N + 2)} (hv : (v : ℕ) < N) : α' v = α ⟨v, hv⟩ :=
    (congrArg α' (Fin.ext rfl : v = (⟨v, hv⟩ : Fin N).castSucc.castSucc)).trans
      (by dsimp only [α']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc])
  have hw'_lt {v : Fin (N + 2)} (hv : (v : ℕ) < N) : w' v = w ⟨v, hv⟩ :=
    (congrArg w' (Fin.ext rfl : v = (⟨v, hv⟩ : Fin N).castSucc.castSucc)).trans
      (by dsimp only [w']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc])
  let hasTop (f : SuperFilling α' h) : Prop :=
    ∃ j : Fin k, ∃ hj : 0 < h j, N ≤ ((f j).val ⟨h j - 1, by omega⟩ : ℕ)
  have hno_top_all {f : SuperFilling α' h} (hf : ¬ hasTop f) (j : Fin k) (r : Fin (h j)) :
      ((f j).val r : ℕ) < N := by
    by_contra hge; push Not at hge; have hr := r.isLt
    have hle : ((f j).val r : ℕ) ≤ ((f j).val ⟨h j - 1, by omega⟩ : ℕ) :=
      superCol_mono (f j).property (Fin.le_def.mpr (by dsimp; omega))
    exact hf ⟨j, by omega, hge.trans hle⟩
  classical
  rw [superPoly, ← sum_filter_add_sum_filter_not univ hasTop]
  have hcancel : ∑ f ∈ univ.filter hasTop,
      algebraMap ℤ[X] S ((Polynomial.X : ℤ[X]) ^ superCoinv f) *
        ∏ j : Fin k, ∏ r : Fin (h j), w' ((f j).val r) = 0 := by
    let cands (f : SuperFilling α' h) : Finset (Fin k) :=
      univ.filter fun j ↦ ∃ hj : 0 < h j, N ≤ ((f j).val ⟨h j - 1, by omega⟩ : ℕ)
    have hcands_ne {f : SuperFilling α' h} (hf : hasTop f) : (cands f).Nonempty := by
      rcases hf with ⟨j, hj, hN⟩; exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj, hN⟩⟩
    let flipVal (v : Fin (N + 2)) : Fin (N + 2) := if v = topW then topS else topW
    have hflip_invol {v : Fin (N + 2)} (hv : N ≤ (v : ℕ)) : flipVal (flipVal v) = v := by
      rcases htop_cases hv with rfl | rfl <;> simp [flipVal, htop_ne]
    have hflip_ge (v : Fin (N + 2)) : N ≤ (flipVal v : ℕ) := by
      dsimp only [flipVal]; split_ifs <;> simp [topW, topS]
    have hflip_rel {v : Fin (N + 2)} (hv : N ≤ (v : ℕ)) (z : Fin (N + 2)) :
        superRel α' z (flipVal v) ↔ superRel α' z v := by
      rcases htop_cases hv with rfl | rfl <;> simp [flipVal, htop_ne, hrel_right]
    let flipF (f : SuperFilling α' h) (hf : hasTop f) : SuperFilling α' h := fun j ↦
      if hjc : j = (cands f).max' (hcands_ne hf) then
        ⟨fun r ↦ if (r : ℕ) = h j - 1 then flipVal ((f j).val r) else (f j).val r,
         fun r₁ r₂ hr ↦ by
           dsimp only
           rw [ite_eq_right (show (r₁ : ℕ) ≠ h j - 1 by omega)]
           by_cases hr2 : (r₂ : ℕ) = h j - 1
           · rw [ite_eq_left hr2]
             have hm := (mem_filter.mp ((cands f).max'_mem (hcands_ne hf))).2
             have htop2 : N ≤ ((f j).val r₂ : ℕ) := by
               cases hjc; have hpos := hm.1
               have : r₂ = ⟨h ((cands f).max' (hcands_ne hf)) - 1, by omega⟩ := Fin.ext hr2
               rw [this]; exact hm.2
             exact (hflip_rel htop2 _).mpr ((f j).property hr)
           · rw [ite_eq_right hr2]; exact (f j).property hr⟩
      else f j
    have hflipF_at (f : SuperFilling α' h) (hf : hasTop f)
        (r : Fin (h ((cands f).max' (hcands_ne hf)))) :
        (flipF f hf ((cands f).max' (hcands_ne hf))).val r =
          if (r : ℕ) = h ((cands f).max' (hcands_ne hf)) - 1 then
            flipVal ((f ((cands f).max' (hcands_ne hf))).val r)
          else (f ((cands f).max' (hcands_ne hf))).val r := by
      dsimp only [flipF]; rw [dite_eq_left rfl]
    have hflipF_ne (f : SuperFilling α' h) (hf : hasTop f) {j : Fin k}
        (hj : j ≠ (cands f).max' (hcands_ne hf)) : flipF f hf j = f j := by
      dsimp only [flipF]; rw [dite_eq_right hj]
    have hcands_flip (f : SuperFilling α' h) (hf : hasTop f) : cands (flipF f hf) = cands f := by
      ext j; simp only [cands, mem_filter, mem_univ, true_and]
      by_cases hjc : j = (cands f).max' (hcands_ne hf)
      · subst hjc
        have hm := (mem_filter.mp ((cands f).max'_mem (hcands_ne hf))).2
        exact ⟨fun ⟨hpos, _⟩ ↦ ⟨hpos, hm.2⟩,
          fun ⟨hpos, _⟩ ↦ ⟨hpos, by rw [hflipF_at f hf, ite_eq_left rfl]; exact hflip_ge _⟩⟩
      · rw [hflipF_ne f hf hjc]
    have hhas_flip (f : SuperFilling α' h) (hf : hasTop f) : hasTop (flipF f hf) := by
      rcases hcands_ne hf with ⟨j, hj⟩
      rw [← hcands_flip f hf] at hj; exact ⟨j, (mem_filter.mp hj).2⟩
    have hmax_flip (f : SuperFilling α' h) (hf : hasTop f) :
        (cands (flipF f hf)).max' (hcands_ne (hhas_flip f hf)) =
          (cands f).max' (hcands_ne hf) := by simp [hcands_flip]
    have hinvol (f : SuperFilling α' h) (hf : hasTop f) :
        flipF (flipF f hf) (hhas_flip f hf) = f := by
      funext j; apply Subtype.ext; funext r
      by_cases hjc : j = (cands f).max' (hcands_ne hf)
      · subst hjc
        have hm := (mem_filter.mp ((cands f).max'_mem (hcands_ne hf))).2
        have hstep1 : (flipF (flipF f hf) (hhas_flip f hf) ((cands f).max' (hcands_ne hf))).val r =
            if (r : ℕ) = h ((cands f).max' (hcands_ne hf)) - 1 then
              flipVal ((flipF f hf ((cands f).max' (hcands_ne hf))).val r)
            else (flipF f hf ((cands f).max' (hcands_ne hf))).val r := by
          dsimp only [flipF]; rw [dite_eq_left (hmax_flip f hf).symm]
        rw [hstep1, hflipF_at f hf]
        by_cases hr : (r : ℕ) = h ((cands f).max' (hcands_ne hf)) - 1
        · rw [ite_eq_left hr, ite_eq_left hr]
          exact hflip_invol (by rw [show r = ⟨h _ - 1, by omega⟩ from Fin.ext hr]; exact hm.2)
        · rw [ite_eq_right hr, ite_eq_right hr]
      · rw [hflipF_ne (flipF f hf) (hhas_flip f hf) (by rw [hmax_flip f hf]; exact hjc),
          hflipF_ne f hf hjc]
    have hcoinv_flip (f : SuperFilling α' h) (hf : hasTop f) :
        superCoinv (flipF f hf) = superCoinv f := by
      set c := (cands f).max' (hcands_ne hf) with hc_def
      have hpos : 0 < h c := (mem_filter.mp ((cands f).max'_mem (hcands_ne hf))).2.1
      have hNc : N ≤ ((f c).val ⟨h c - 1, by omega⟩ : ℕ) :=
        (mem_filter.mp ((cands f).max'_mem (hcands_ne hf))).2.2
      have hflipF_c (r : Fin (h c)) :
          (flipF f hf c).val r = if (r : ℕ) = h c - 1 then flipVal ((f c).val r) else (f c).val r :=
        hflipF_at f hf r
      have hgt_lt {j : Fin k} (hj : c < j) (r : Fin (h j)) : ((f j).val r : ℕ) < N := by
        by_contra hge; push Not at hge; have hr := r.isLt
        have hle : ((f j).val r : ℕ) ≤ ((f j).val ⟨h j - 1, by omega⟩ : ℕ) :=
          superCol_mono (f j).property (Fin.le_def.mpr (by dsimp; omega))
        exact not_lt.mpr ((cands f).le_max' j
          (mem_filter.mpr ⟨mem_univ _, by omega, hge.trans hle⟩)) hj
      refine sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦ ?_
      split_ifs with hj12
      · by_cases h1c : j₁ = c
        · have h2ne : j₂ ≠ (cands f).max' (hcands_ne hf) := by
            rw [← hc_def]; exact (h1c ▸ hj12).ne'
          rw [h1c, hflipF_ne f hf h2ne]
          dsimp only [superPairCoinv]; refine congrArg Finset.card (ext fun r ↦ ?_)
          simp only [mem_filter, mem_range]; refine and_congr_right fun hr ↦ ?_
          have hr1 := hr.trans_le (min_le_left _ _); have hr2 := hr.trans_le (min_le_right _ _)
          simp only [hr1, hr2, exists_true_left]
          rw [hflipF_c ⟨r, hr1⟩]
          by_cases htop : r = h c - 1
          · have hlt2 := hgt_lt (h1c ▸ hj12) ⟨r, hr2⟩
            have hreq : (⟨r, hr1⟩ : Fin (h c)) = ⟨h c - 1, by omega⟩ := Fin.ext htop
            rw [ite_eq_left htop, hreq]
            exact ⟨fun ⟨h, _⟩ ↦ absurd h (hrel_left_false hlt2 _ (hflip_ge _)),
              fun ⟨h, _⟩ ↦ absurd h (hrel_left_false hlt2 _ hNc)⟩
          · rw [ite_eq_right htop]; refine and_congr_right fun _ ↦ forall_congr' fun hr1' ↦ ?_
            rw [hflipF_c ⟨r + 1, hr1'⟩]
            by_cases htop1 : r + 1 = h c - 1
            · have hreq : (⟨r + 1, hr1'⟩ : Fin (h c)) = ⟨h c - 1, by omega⟩ := Fin.ext htop1
              rw [ite_eq_left htop1, hreq]; exact hflip_rel hNc _
            · rw [ite_eq_right htop1]
        · by_cases h2c : j₂ = c
          · rw [hflipF_ne f hf h1c, h2c]
            dsimp only [superPairCoinv]; refine congrArg Finset.card (ext fun r ↦ ?_)
            simp only [mem_filter, mem_range]; refine and_congr_right fun hr ↦ ?_
            have hr1 := hr.trans_le (min_le_left _ _); have hr2 := hr.trans_le (min_le_right _ _)
            simp only [hr1, hr2, exists_true_left]
            rw [hflipF_c ⟨r, hr2⟩]
            by_cases htop : r = h c - 1
            · have heq_h : h j₁ = h c := le_antisymm (hmono (h2c ▸ hj12).le) (by omega)
              have hreq : (⟨r, hr2⟩ : Fin (h c)) = ⟨h c - 1, by omega⟩ := Fin.ext htop
              rw [ite_eq_left htop, hreq]
              simp only [show ¬ (r + 1 < h j₁) by omega, IsEmpty.forall_iff, and_true]
              exact hflip_rel hNc _
            · rw [ite_eq_right htop]
          · rw [hflipF_ne f hf h1c, hflipF_ne f hf h2c]
      · rfl
    have hmon_flip (f : SuperFilling α' h) (hf : hasTop f) :
        (∏ j : Fin k, ∏ r : Fin (h j), w' ((flipF f hf j).val r)) =
          -(∏ j : Fin k, ∏ r : Fin (h j), w' ((f j).val r)) := by
      set c := (cands f).max' (hcands_ne hf) with hc_def
      have hpos : 0 < h c := (mem_filter.mp ((cands f).max'_mem (hcands_ne hf))).2.1
      have hNc : N ≤ ((f c).val ⟨h c - 1, by omega⟩ : ℕ) :=
        (mem_filter.mp ((cands f).max'_mem (hcands_ne hf))).2.2
      rw [← mul_prod_erase univ _ (mem_univ c), ← mul_prod_erase univ _ (mem_univ c), ← neg_mul]
      congr 1
      · let rlast : Fin (h c) := ⟨h c - 1, by omega⟩
        rw [← mul_prod_erase univ _ (mem_univ rlast), ← mul_prod_erase univ _ (mem_univ rlast),
          ← neg_mul]
        congr 1
        · rw [hflipF_at f hf rlast, ite_eq_left rfl]
          rcases htop_cases hNc with he | he
          · change w' (flipVal ((f c).val rlast)) = -w' ((f c).val rlast)
            rw [he]; simp [flipVal, hwW, hwS]
          · change w' (flipVal ((f c).val rlast)) = -w' ((f c).val rlast)
            rw [he]; simp [flipVal, htop_ne, hwW, hwS]
        · refine prod_congr rfl fun r hr ↦ ?_
          have hne : (r : ℕ) ≠ h c - 1 := fun e ↦ (mem_erase.mp hr).1 (Fin.ext e)
          rw [hflipF_at f hf r, ite_eq_right hne]
      · refine prod_congr rfl fun j hj ↦ by rw [hflipF_ne f hf (mem_erase.mp hj).1]
    let isTopW (f : SuperFilling α' h) : Prop :=
      ∃ hf : hasTop f,
        let c := (cands f).max' (hcands_ne hf)
        (f c).val ⟨h c - 1, by
          have hpos : 0 < h c := (mem_filter.mp ((cands f).max'_mem (hcands_ne hf))).2.1
          omega⟩ = topW
    have htop_val_eq {f : SuperFilling α' h} (hf : hasTop f) (c₁ c₂ : Fin k) (heq : c₁ = c₂)
        (h₁ : h c₁ - 1 < h c₁) (h₂ : h c₂ - 1 < h c₂) :
        (f c₁).val ⟨h c₁ - 1, h₁⟩ = (f c₂).val ⟨h c₂ - 1, h₂⟩ := by subst heq; rfl
    rw [← sum_filter_add_sum_filter_not (univ.filter hasTop) isTopW]
    have hmatch : ∑ f ∈ (univ.filter hasTop).filter (fun f ↦ ¬ isTopW f),
        algebraMap ℤ[X] S ((Polynomial.X : ℤ[X]) ^ superCoinv f) *
          ∏ j : Fin k, ∏ r : Fin (h j), w' ((f j).val r) =
        -(∑ f ∈ (univ.filter hasTop).filter isTopW,
          algebraMap ℤ[X] S ((Polynomial.X : ℤ[X]) ^ superCoinv f) *
            ∏ j : Fin k, ∏ r : Fin (h j), w' ((f j).val r)) := by
      rw [← sum_neg_distrib]
      refine (sum_bij (fun f hf ↦ flipF f (mem_filter.mp (mem_filter.mp hf).1).2)
        (fun f hf ↦ ?_) (fun f₁ h₁ f₂ h₂ e ↦ ?_) (fun g hg ↦ ?_) (fun f hf ↦ ?_)).symm
      · have hft := (mem_filter.mp (mem_filter.mp hf).1).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hhas_flip f hft⟩, fun ⟨_, hW⟩ ↦ ?_⟩
        rcases (mem_filter.mp hf).2 with ⟨_, hW0⟩
        have hW' : (flipF f hft ((cands f).max' (hcands_ne hft))).val
            ⟨h ((cands f).max' (hcands_ne hft)) - 1, by
              have hpos : 0 < h ((cands f).max' (hcands_ne hft)) :=
                (mem_filter.mp ((cands f).max'_mem (hcands_ne hft))).2.1; omega⟩ = topW :=
          (htop_val_eq (hhas_flip f hft) _ _ (hmax_flip f hft).symm _ _).trans hW
        rw [hflipF_at f hft, ite_eq_left rfl, hW0] at hW'
        simp only [flipVal, ↓reduceIte] at hW'; exact htop_ne hW'
      · have h1 := (mem_filter.mp (mem_filter.mp h₁).1).2
        have h2 := (mem_filter.mp (mem_filter.mp h₂).1).2
        have he : (⟨flipF f₁ h1, hhas_flip f₁ h1⟩ : {g // hasTop g}) =
            ⟨flipF f₂ h2, hhas_flip f₂ h2⟩ := Subtype.ext e
        have := congrArg (fun p : {g // hasTop g} ↦ flipF p.val p.property) he
        simpa only [hinvol] using this
      · have hgt := (mem_filter.mp (mem_filter.mp hg).1).2
        refine ⟨flipF g hgt, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hhas_flip g hgt⟩,
          ⟨hhas_flip g hgt, ?_⟩⟩, hinvol g hgt⟩
        have hnotW : (g ((cands g).max' (hcands_ne hgt))).val
            ⟨h ((cands g).max' (hcands_ne hgt)) - 1, by
              have hpos : 0 < h ((cands g).max' (hcands_ne hgt)) :=
                (mem_filter.mp ((cands g).max'_mem (hcands_ne hgt))).2.1; omega⟩ ≠ topW :=
          fun hW ↦ (mem_filter.mp hg).2 ⟨hgt, hW⟩
        have hW' : (flipF g hgt ((cands g).max' (hcands_ne hgt))).val
            ⟨h ((cands g).max' (hcands_ne hgt)) - 1, by
              have hpos : 0 < h ((cands g).max' (hcands_ne hgt)) :=
                (mem_filter.mp ((cands g).max'_mem (hcands_ne hgt))).2.1; omega⟩ = topW := by
          rw [hflipF_at g hgt, ite_eq_left rfl]; simp [flipVal, hnotW]
        exact (htop_val_eq (hhas_flip g hgt) _ _ (hmax_flip g hgt) _ _).trans hW'
      · have hft := (mem_filter.mp (mem_filter.mp hf).1).2
        rw [hcoinv_flip f hft, hmon_flip f hft, mul_neg]
    rw [hmatch, add_neg_cancel]
  rw [hcancel, zero_add]
  refine sum_bij (fun f hf j ↦ ⟨fun r ↦ ⟨((f j).val r : ℕ), hno_top_all (mem_filter.mp hf).2 j r⟩,
      fun r₁ r₂ hr ↦ by
        have hrel := (f j).property hr
        rw [superRel, hα'_lt (hno_top_all (mem_filter.mp hf).2 j r₁)] at hrel
        exact hrel⟩)
    (fun _ _ ↦ mem_univ _)
    (fun f₁ _ f₂ _ e ↦ funext fun j ↦ Subtype.ext <| funext fun r ↦ by
      have he := congrArg Fin.val (congrFun (congrArg Subtype.val (congrFun e j)) r)
      exact Fin.ext he)
    (fun g _ ↦ ⟨fun j ↦ ⟨fun r ↦ ((g j).val r).castSucc.castSucc, fun r₁ r₂ hr ↦ by
        have hrel := (g j).property hr
        simpa [superRel, α', Fin.snoc_castSucc] using hrel⟩,
      mem_filter.mpr ⟨mem_univ _, fun ⟨j, _, hN⟩ ↦ by
        have := ((g j).val ⟨h j - 1, by omega⟩).isLt; simp only [Fin.val_castSucc] at hN; omega⟩,
      funext fun j ↦ Subtype.ext <| funext fun r ↦ Fin.ext rfl⟩)
    (fun f hf ↦ ?_)
  congr 1
  · congr 2; refine sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦ ?_
    split_ifs
    · dsimp only [superPairCoinv]; refine congrArg Finset.card (ext fun r ↦ ?_)
      simp only [mem_filter, mem_range]; refine and_congr_right fun hr ↦ ?_
      have hr1 := hr.trans_le (min_le_left _ _); have hr2 := hr.trans_le (min_le_right _ _)
      simp only [hr1, hr2, exists_true_left]
      have hrel_iff (a b : Fin (N + 2)) (ha : (a : ℕ) < N) (hb : (b : ℕ) < N) :
          superRel α' a b ↔ superRel α ⟨a, ha⟩ ⟨b, hb⟩ := by
        simp only [superRel, hα'_lt ha]
      exact and_congr (hrel_iff _ _ (hno_top_all (mem_filter.mp hf).2 j₁ _)
        (hno_top_all (mem_filter.mp hf).2 j₂ _))
        (forall_congr' fun _ ↦ hrel_iff _ _ (hno_top_all (mem_filter.mp hf).2 j₂ _)
          (hno_top_all (mem_filter.mp hf).2 j₁ _))
    · rfl
  · refine prod_congr rfl fun j _ ↦ prod_congr rfl fun r _ ↦
      hw'_lt (hno_top_all (mem_filter.mp hf).2 j r)

/-- Dropping leading zero-height columns preserves `superPoly`. -/
theorem superPoly_pad_zero {S : Type*} [CommRing S] [Algebra ℤ[X] S] {N r k : ℕ}
    (α : Fin N → Bool) (w : Fin N → S) {h : Fin (r + k) → ℕ}
    (hzero : ∀ j : Fin (r + k), (j : ℕ) < r → h j = 0) :
    superPoly α w h = superPoly α w (fun j : Fin k ↦ h ⟨r + j.val, by omega⟩) := by
  let emb : Fin k → Fin (r + k) := fun j ↦ ⟨r + j.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun _ _ e ↦ Fin.ext (by
    have := congrArg Fin.val e; dsimp [emb] at this; omega)
  have hemb_lt {j₁ j₂ : Fin k} : emb j₁ < emb j₂ ↔ j₁ < j₂ := by
    simp only [Fin.lt_def, emb]; omega
  refine sum_bij (fun f _ j ↦ f (emb j)) (fun _ _ ↦ mem_univ _)
    (fun f₁ _ f₂ _ e ↦ funext fun j ↦ by
      by_cases hj : (j : ℕ) < r
      · exact Subtype.ext <| funext fun i ↦ Fin.elim0 (i.cast (hzero j hj))
      · have hj' : emb ⟨j.val - r, by omega⟩ = j := Fin.ext (by dsimp [emb]; omega)
        rw [← hj']; exact congrFun e ⟨j.val - r, by omega⟩)
    (fun g _ ↦ ⟨fun j ↦ if hj : (j : ℕ) < r then
        ⟨fun i ↦ Fin.elim0 (i.cast (hzero j hj)), fun i ↦ Fin.elim0 (i.cast (hzero j hj))⟩
      else ⟨fun i ↦ (g ⟨j.val - r, by omega⟩).val (i.cast (congrArg h
            (Fin.ext (by dsimp [emb]; omega)))),
          fun _ _ hij ↦ (g ⟨j.val - r, by omega⟩).property hij⟩,
      mem_univ _, funext fun j ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only; rw [dite_eq_right (by dsimp [emb]; omega)]
        have hj : (⟨(emb j).val - r, by dsimp [emb]; omega⟩ : Fin k) = j :=
          Fin.ext (by dsimp [emb]; omega)
        have hval (j' : Fin k) (e : j' = j) (hc : h (emb j) = h (emb j')) :
            (g j').val (i.cast hc) = (g j).val i := by subst e; rfl
        exact hval _ hj _⟩)
    (fun f _ ↦ ?_)
  have hpc0 {h₁ h₂ : ℕ} (a : Fin h₁ → Fin N) (b : Fin h₂ → Fin N) (h0 : h₁ = 0 ∨ h₂ = 0) :
      superPairCoinv α a b = 0 := by
    rcases h0 with rfl | rfl <;> simp [superPairCoinv]
  congr 1
  · congr 2; dsimp only [superCoinv]
    rw [← sum_subset (subset_univ (univ.image emb))]
    · rw [sum_image fun _ _ _ _ e ↦ hemb_inj e]
      refine sum_congr rfl fun j₁ _ ↦ ?_
      rw [← sum_subset (subset_univ (univ.image emb))]
      · rw [sum_image fun _ _ _ _ e ↦ hemb_inj e]
        exact sum_congr rfl fun j₂ _ ↦ by simp only [hemb_lt]
      · intro j₂ _ hj2
        have hlt : j₂.val < r := by
          by_contra hge; exact hj2 (mem_image.mpr ⟨⟨j₂.val - r, by omega⟩, mem_univ _,
            Fin.ext (by dsimp [emb]; omega)⟩)
        split_ifs
        · exact hpc0 _ _ (Or.inr (hzero j₂ hlt))
        · rfl
    · intro j₁ _ hj1
      have hlt : j₁.val < r := by
        by_contra hge; exact hj1 (mem_image.mpr ⟨⟨j₁.val - r, by omega⟩, mem_univ _,
          Fin.ext (by dsimp [emb]; omega)⟩)
      exact sum_eq_zero fun j₂ _ ↦ by
        split_ifs
        · exact hpc0 _ _ (Or.inl (hzero j₁ hlt))
        · rfl
  · rw [← prod_subset (subset_univ (univ.image emb))]
    · rw [prod_image fun _ _ _ _ e ↦ hemb_inj e]
    · intro j _ hj
      have hlt : j.val < r := by
        by_contra hge; exact hj (mem_image.mpr ⟨⟨j.val - r, by omega⟩, mem_univ _,
          Fin.ext (by dsimp [emb]; omega)⟩)
      have hz := hzero j hlt
      exact prod_eq_one fun i _ ↦ Fin.elim0 (i.cast hz)

end SuperFillings

end TauCeti
