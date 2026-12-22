module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Bounded Monotone Sequences, Jump Bijections, and Run Decompositions

This module develops the enumerative and structural combinatorics of finite monotone sequences
`Fin k →o Fin r` and `Fin k →o α` over arbitrary partially ordered sets `α`:

- **Stars-and-bars enumeration (`orderHomFinEquivPowersetCard`)**: canonical bijection between
  bounded monotone sequences `Fin k →o Fin (r + 1)` and `k`-element subsets of `Fin (r + k)` via
  `i ↦ (f i).val + i.val` and its sorted inverse `Finset.orderEmbOfFin`, yielding the exact counts
  `card_orderHom_fin` (`(r - 1 + k).choose (r - 1)` for `1 ≤ r`) and
  `card_orderHom_fin_zero_of_pos` (`0` for `r = 0` and `1 ≤ k`).
- **Strict-jump shift bijection and jump bound (`jumpShiftEquiv`, `card_jumpIndices_le`)**:
  canonical bijection between monotone sequences in `Fin k →o Fin (r + 1)` with a strict jump at
  `i < k - 1` and unrestricted sequences `Fin k →o Fin r` by shifting entries above `i` down by
  `1`, yielding exact jump-constrained counts (`card_orderHom_jump_eq`, `card_orderHom_jump_one`)
  and the universal jump-count bound `card_jumpIndices_le` (`≤ r - 1`).
- **Contiguous block-run decomposition (`monotoneEquivJumpStrictChain`)**: for any partial order
  `α` and `1 ≤ k`, canonical decomposition of `Fin k →o α` into the jump-index count `j : Fin k`,
  the jump-index set `D ⊆ Fin (k - 1)` of size `j`, and the strict value chain
  `Fin (j.val + 1) ↪o α`, together with boundary/jump-count laws and the strict-chain sum formula
  `card_orderHom_eq_sum_strictChain`.
- **Concrete witnesses**: small-index cardinality checks, jump-shift evaluation, run-decomposition
  boundary witnesses, and empty-codomain sharpness.

## Main declarations

- `Combinatorics.instFintypeOrderHomOfFinite`: low-priority scoped `Fintype (α →o β)` instance for
  finite preorders.
- `Combinatorics.orderHomFinEquivPowersetCard`, `Combinatorics.orderHomFinEquivPowersetCard_def`,
  `Combinatorics.val_orderHomFinEquivPowersetCard_apply`,
  `Combinatorics.val_orderHomFinEquivPowersetCard_symm_apply`,
  `Combinatorics.mem_orderHomFinEquivPowersetCard`,
  `Combinatorics.card_orderHom_fin`, `Combinatorics.card_orderHom_fin_zero_of_pos`,
  `Combinatorics.card_orderHom_fin_zero_left`.
- `Combinatorics.jumpShiftEquiv`, `Combinatorics.jumpShiftEquiv_def`,
  `Combinatorics.jumpShiftEquiv_apply_val`, `Combinatorics.jumpShiftEquiv_symm_apply_val`,
  `Combinatorics.jumpShiftEquiv_apply_of_le`, `Combinatorics.jumpShiftEquiv_apply_of_lt`,
  `Combinatorics.jumpShiftEquiv_symm_apply_of_le`,
  `Combinatorics.jumpShiftEquiv_symm_apply_of_lt`,
  `Combinatorics.card_orderHom_jump_eq`, `Combinatorics.card_orderHom_jump_one`,
  `Combinatorics.card_jumpIndices_le`.
- `Combinatorics.monotoneEquivJumpStrictChain`, `Combinatorics.monotoneEquivJumpStrictChain_def`,
  `Combinatorics.monotoneEquivJumpStrictChain_symm_apply`,
  `Combinatorics.monotoneEquivJumpStrictChain_symm_zero`,
  `Combinatorics.monotoneEquivJumpStrictChain_symm_last`,
  `Combinatorics.monotoneEquivJumpStrictChain_fst_eq`,
  `Combinatorics.card_orderHom_eq_sum_strictChain`.
- `Combinatorics.card_orderHom_fin_four_three`,
  `Combinatorics.card_orderHom_fin_three_zero`, `Combinatorics.card_orderHom_fin_zero_zero`,
  `Combinatorics.jumpShiftEquiv_fin_three_one_witness`,
  `Combinatorics.monotoneEquivJumpStrictChain_boundary_witness`.

## References

* Yee Ern Tan, *Counting rotational subsets of the circle $\mathbb{R}/\mathbb{Z}$ under the
  angle multiplying map $t\mapsto dt$*, arXiv:2207.03594 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Combinatorics

/-- Monotone maps between finite preorders form a `Fintype` without requiring decidable order
relations (scoped to `Combinatorics` to avoid polluting the global Mathlib environment). -/
noncomputable scoped instance (priority := low) instFintypeOrderHomOfFinite {α β : Type*}
    [Preorder α] [Preorder β] [Fintype α] [Fintype β] : Fintype (α →o β) := by
  classical
  exact Fintype.ofInjective DFunLike.coe DFunLike.coe_injective

open scoped Combinatorics

/-! ### 1. Stars-and-bars enumeration of `Fin k →o Fin r` -/

private lemma strictMono_fin_gap {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f) :
    ∀ {i j : Fin k}, i ≤ j → f i + (j.val - i.val) ≤ f j := by
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction d generalizing j with
  | zero =>
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq
    omega
  | succ d ih =>
    have hj_pred_lt : j.val - 1 < k := by omega
    let j' : Fin k := ⟨j.val - 1, hj_pred_lt⟩
    have hj'_val : j'.val = j.val - 1 := rfl
    have hij' : i ≤ j' := Fin.le_def.mpr (by omega)
    have hstep : j' < j := Fin.lt_def.mpr (by omega)
    have hprev := ih hij' (by omega)
    have hlt : f j' < f j := hf hstep
    omega

private lemma le_val_orderEmbOfFin {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k)
    (i : Fin k) : i.val ≤ (s.orderEmbOfFin hs i).val := by
  have hgap := strictMono_fin_gap (Fin.val_strictMono.comp (s.orderEmbOfFin hs).strictMono)
    (Fin.le_def.mpr (Nat.zero_le i.val) : (⟨0, i.pos⟩ : Fin k) ≤ i)
  simp only [Function.comp_apply, Nat.sub_zero] at hgap
  omega

private lemma orderEmbOfFin_sub_lt {k r : ℕ} (s : Finset (Fin (r + k))) (hs : s.card = k)
    (i : Fin k) : (s.orderEmbOfFin hs i).val - i.val < r + 1 := by
  let last : Fin k := ⟨k - 1, Nat.sub_lt i.pos Nat.zero_lt_one⟩
  have hlast_le : i ≤ last := Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)
  have hgap := strictMono_fin_gap (Fin.val_strictMono.comp (s.orderEmbOfFin hs).strictMono) hlast_le
  have hlt := (s.orderEmbOfFin hs last).isLt
  have hle := le_val_orderEmbOfFin s hs i
  simp only [Function.comp_apply] at hgap
  dsimp only [last] at hgap
  omega

private lemma orderEmbOfFin_sub_mono {k r : ℕ} (s : Finset (Fin (r + k))) (hs : s.card = k) :
    Monotone (fun i : Fin k ↦
      (⟨(s.orderEmbOfFin hs i).val - i.val, orderEmbOfFin_sub_lt s hs i⟩ : Fin (r + 1))) := by
  intro i j hij
  rw [Fin.le_def]
  dsimp only
  have hgap := strictMono_fin_gap (Fin.val_strictMono.comp (s.orderEmbOfFin hs).strictMono) hij
  have hi := le_val_orderEmbOfFin s hs i
  have hj := le_val_orderEmbOfFin s hs j
  have hij_val : i.val ≤ j.val := hij
  simp only [Function.comp_apply] at hgap
  omega

private lemma starsAndBarsForward_strictMono {k r : ℕ} (f : Fin k →o Fin (r + 1)) :
    StrictMono (fun i : Fin k ↦
      (⟨(f i).val + i.val,
        Nat.add_lt_add_of_le_of_lt (Nat.le_of_lt_succ (f i).isLt) i.isLt⟩ : Fin (r + k))) := by
  intro i j hij
  rw [Fin.lt_def]
  dsimp only
  have hmono : (f i).val ≤ (f j).val := f.monotone hij.le
  have hij_val : i.val < j.val := hij
  omega

/-- Stars-and-bars bijection identifying bounded monotone sequences `Fin k →o Fin (r + 1)` with
`k`-element subsets of `Fin (r + k)`, via `i ↦ (f i).val + i.val` and sorted enumeration
`Finset.orderEmbOfFin`. -/
def orderHomFinEquivPowersetCard (k r : ℕ) :
    (Fin k →o Fin (r + 1)) ≃ { s : Finset (Fin (r + k)) // s.card = k } where
  toFun f :=
    ⟨Finset.univ.image (fun i : Fin k ↦
        (⟨(f i).val + i.val,
          Nat.add_lt_add_of_le_of_lt (Nat.le_of_lt_succ (f i).isLt) i.isLt⟩ : Fin (r + k))),
      by
        rw [Finset.card_image_of_injective _ (starsAndBarsForward_strictMono f).injective,
          Finset.card_univ, Fintype.card_fin]⟩
  invFun s :=
    { toFun := fun i ↦
        ⟨(s.val.orderEmbOfFin s.property i).val -
          i.val, by exact orderEmbOfFin_sub_lt s.val s.property i⟩
      monotone' := by exact orderEmbOfFin_sub_mono s.val s.property }
  left_inv f := by
    refine DFunLike.ext _ _ fun i ↦ Fin.ext ?_
    let φ : Fin k → Fin (r + k) := fun j ↦
      ⟨(f j).val + j.val, Nat.add_lt_add_of_le_of_lt (Nat.le_of_lt_succ (f j).isLt) j.isLt⟩
    let s : Finset (Fin (r + k)) := Finset.univ.image φ
    have hs : s.card = k := by
      rw [Finset.card_image_of_injective _ (starsAndBarsForward_strictMono f).injective,
        Finset.card_univ, Fintype.card_fin]
    have huniq : φ = s.orderEmbOfFin hs :=
      Finset.orderEmbOfFin_unique hs (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        (starsAndBarsForward_strictMono f)
    change (s.orderEmbOfFin hs i).val - i.val = (f i).val
    rw [← huniq]
    simp [φ]
  right_inv s := by
    refine Subtype.ext ?_
    let g : Fin k →o Fin (r + 1) :=
      { toFun := fun i ↦
          ⟨(s.val.orderEmbOfFin s.property i).val - i.val, orderEmbOfFin_sub_lt s.val s.property i⟩
        monotone' := orderEmbOfFin_sub_mono s.val s.property }
    have hfg : (fun i : Fin k ↦
        (⟨(g i).val + i.val,
          Nat.add_lt_add_of_le_of_lt (Nat.le_of_lt_succ (g i).isLt) i.isLt⟩ : Fin (r + k))) =
        s.val.orderEmbOfFin s.property := by
      funext i
      apply Fin.ext
      change ((s.val.orderEmbOfFin s.property i).val - i.val) + i.val =
        (s.val.orderEmbOfFin s.property i).val
      exact Nat.sub_add_cancel (le_val_orderEmbOfFin s.val s.property i)
    change Finset.univ.image _ = s.val
    rw [hfg]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem s.val s.property i
    · have hxrange : x ∈ Set.range (s.val.orderEmbOfFin s.property) := by
        simpa only [Finset.range_orderEmbOfFin, Finset.mem_coe] using hx
      exact hxrange

/-- Definitional expansion of `Combinatorics.orderHomFinEquivPowersetCard`. -/
theorem orderHomFinEquivPowersetCard_def (k r : ℕ) (f : Fin k →o Fin (r + 1)) :
    (orderHomFinEquivPowersetCard k r f).val =
      Finset.univ.image (fun i : Fin k ↦
        (⟨(f i).val + i.val,
          Nat.add_lt_add_of_le_of_lt (Nat.le_of_lt_succ (f i).isLt) i.isLt⟩ : Fin (r + k))) :=
  rfl

/-- Forward evaluation of `Combinatorics.orderHomFinEquivPowersetCard` as a `Finset`. -/
@[simp, grind =]
theorem val_orderHomFinEquivPowersetCard_apply (k r : ℕ) (f : Fin k →o Fin (r + 1)) :
    (orderHomFinEquivPowersetCard k r f).val =
      Finset.univ.image (fun i : Fin k ↦
        (⟨(f i).val + i.val,
          Nat.add_lt_add_of_le_of_lt (Nat.le_of_lt_succ (f i).isLt) i.isLt⟩ : Fin (r + k))) :=
  rfl

/-- Inverse evaluation of `Combinatorics.orderHomFinEquivPowersetCard` at index `i`. -/
@[simp, grind =]
theorem val_orderHomFinEquivPowersetCard_symm_apply (k r : ℕ)
    (s : { s : Finset (Fin (r + k)) // s.card = k }) (i : Fin k) :
    ((orderHomFinEquivPowersetCard k r).symm s i).val =
      (s.val.orderEmbOfFin s.property i).val - i.val :=
  rfl

/-- Membership characterization for the subset produced by
`Combinatorics.orderHomFinEquivPowersetCard`. -/
theorem mem_orderHomFinEquivPowersetCard {k r : ℕ} {f : Fin k →o Fin (r + 1)} {x : Fin (r + k)} :
    x ∈ (orderHomFinEquivPowersetCard k r f).val ↔ ∃ i : Fin k, (f i).val + i.val = x.val := by
  rw [val_orderHomFinEquivPowersetCard_apply, Finset.mem_image]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, congrArg Fin.val hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, Fin.ext hi⟩

private def subtypeCardEquivPowersetCard (α : Type*) [Fintype α] (k : ℕ) :
    { s : Finset α // s.card = k } ≃ (Finset.univ : Finset α).powersetCard k where
  toFun s := ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s.val, s.property⟩⟩
  invFun s := ⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_subtype_finset_card_eq (α : Type*) [Fintype α] (k : ℕ) :
    Fintype.card { s : Finset α // s.card = k } = (Fintype.card α).choose k := by
  rw [Fintype.card_congr (subtypeCardEquivPowersetCard α k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ]

/-- **Stars-and-bars enumeration**: for `1 ≤ r`, the number of monotone sequences
`Fin k →o Fin r` equals `(r - 1 + k).choose (r - 1)`. -/
theorem card_orderHom_fin (k r : ℕ) (hr : 1 ≤ r) [Fintype (Fin k →o Fin r)] :
    Fintype.card (Fin k →o Fin r) = (r - 1 + k).choose (r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Fintype.card_congr (orderHomFinEquivPowersetCard k m),
    card_subtype_finset_card_eq, Fintype.card_fin, Nat.add_sub_cancel]
  rw [← Nat.choose_symm (Nat.le_add_left k m), Nat.add_sub_cancel_right]

/-- For `1 ≤ k`, there are no monotone maps `Fin k →o Fin 0`. -/
theorem card_orderHom_fin_zero_of_pos {k : ℕ} (hk : 1 ≤ k) [Fintype (Fin k →o Fin 0)] :
    Fintype.card (Fin k →o Fin 0) = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun f ↦ Fin.elim0 (f ⟨0, hk⟩)⟩

/-- For any preorder `α` with `[Fintype (Fin 0 →o α)]`, there is a unique monotone map
`Fin 0 →o α`. -/
theorem card_orderHom_fin_zero_left {α : Type*} [Preorder α] [Fintype (Fin 0 →o α)] :
    Fintype.card (Fin 0 →o α) = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, fun f ↦ DFunLike.ext _ _ fun i ↦ i.elim0⟩

/-! ### 2. Strict-jump shift bijection and strict-jump count bound -/

private lemma jumpShift_lt_of_le {k r : ℕ} {i : Fin k} (hi : i.val + 1 < k)
    {f : Fin k →o Fin (r + 1)} (hf : f i < f ⟨i.val + 1, hi⟩)
    {j : Fin k} (hj : j ≤ i) : (f j).val < r := by
  have h1 : (f j).val ≤ (f i).val := f.monotone hj
  have h2 : (f i).val < (f ⟨i.val + 1, hi⟩).val := hf
  have h3 : (f ⟨i.val + 1, hi⟩).val < r + 1 := (f ⟨i.val + 1, hi⟩).isLt
  omega

private lemma jumpShift_pos_of_lt {k r : ℕ} {i : Fin k} (hi : i.val + 1 < k)
    {f : Fin k →o Fin (r + 1)} (hf : f i < f ⟨i.val + 1, hi⟩)
    {j : Fin k} (hj : i < j) : 1 ≤ (f j).val := by
  have h1 : (⟨i.val + 1, hi⟩ : Fin k) ≤ j := Fin.le_def.mpr hj
  have h2 : (f i).val < (f ⟨i.val + 1, hi⟩).val := hf
  have h3 : (f ⟨i.val + 1, hi⟩).val ≤ (f j).val := f.monotone h1
  omega

private lemma jumpShift_sub_lt_of_lt {k r : ℕ} {i : Fin k} (hi : i.val + 1 < k)
    {f : Fin k →o Fin (r + 1)} (hf : f i < f ⟨i.val + 1, hi⟩)
    {j : Fin k} (hj : i < j) : (f j).val - 1 < r := by
  have hpos := jumpShift_pos_of_lt hi hf hj
  have hlt : (f j).val < r + 1 := (f j).isLt
  omega

/-- Strict-jump shift bijection identifying monotone sequences `f : Fin k →o Fin (r + 1)`
satisfying `f i < f ⟨i.val + 1, hi⟩` with unrestricted monotone sequences `Fin k →o Fin r` by
subtracting `1` from entries strictly past index `i` (and adding `1` in reverse). -/
def jumpShiftEquiv (k r : ℕ) (i : Fin k) (hi : i.val + 1 < k) :
    { f : Fin k →o Fin (r + 1) // f i < f ⟨i.val + 1, hi⟩ } ≃ (Fin k →o Fin r) where
  toFun f :=
    { toFun := fun j ↦
        if hj : j ≤ i then ⟨(f.val j).val, by exact jumpShift_lt_of_le hi f.property hj⟩
        else ⟨(f.val j).val - 1, by exact jumpShift_sub_lt_of_lt hi f.property (lt_of_not_ge hj)⟩
      monotone' := by
        intro j₁ j₂ hj₁₂
        rw [Fin.le_def]
        by_cases h₁ : j₁ ≤ i <;> by_cases h₂ : j₂ ≤ i
        · simp only [dite_eq_left h₁, dite_eq_left h₂]
          exact f.val.monotone hj₁₂
        · simp only [dite_eq_left h₁, dite_eq_right h₂]
          have hpos := jumpShift_pos_of_lt hi f.property (lt_of_not_ge h₂)
          have hlt1 : (f.val j₁).val ≤ (f.val i).val := f.val.monotone h₁
          have hlt2 : (f.val i).val < (f.val ⟨i.val + 1, hi⟩).val := f.property
          have hlt3 : (f.val ⟨i.val + 1, hi⟩).val ≤ (f.val j₂).val :=
            f.val.monotone (Fin.le_def.mpr (lt_of_not_ge h₂))
          omega
        · exact absurd (hj₁₂.trans h₂) h₁
        · simp only [dite_eq_right h₁, dite_eq_right h₂]
          exact Nat.sub_le_sub_right (f.val.monotone hj₁₂) 1 }
  invFun g :=
    let h : Fin k →o Fin (r + 1) :=
      { toFun := fun j ↦
          if j ≤ i then ⟨(g j).val, Nat.lt_succ_of_lt (g j).isLt⟩
          else ⟨(g j).val + 1, Nat.succ_lt_succ (g j).isLt⟩
        monotone' := by
          intro j₁ j₂ hj₁₂
          rw [Fin.le_def]
          by_cases h₁ : j₁ ≤ i <;> by_cases h₂ : j₂ ≤ i
          · simp only [ite_eq_left h₁, ite_eq_left h₂]
            exact g.monotone hj₁₂
          · simp only [ite_eq_left h₁, ite_eq_right h₂]
            exact Nat.le_succ_of_le (g.monotone hj₁₂)
          · exact absurd (hj₁₂.trans h₂) h₁
          · simp only [ite_eq_right h₁, ite_eq_right h₂]
            exact Nat.succ_le_succ (g.monotone hj₁₂) }
    ⟨h, by
      have hi_le : i ≤ i := le_rfl
      have hi_lt : ¬(⟨i.val + 1, hi⟩ : Fin k) ≤ i :=
        not_le.mpr (Fin.lt_def.mpr (Nat.lt_succ_self _))
      have hmono : (g i).val ≤ (g ⟨i.val + 1, hi⟩).val :=
        g.monotone (Fin.le_def.mpr (Nat.le_succ i.val))
      have hh : ∀ j : Fin k, h j =
          if j ≤ i then ⟨(g j).val, Nat.lt_succ_of_lt (g j).isLt⟩
          else ⟨(g j).val + 1, Nat.succ_lt_succ (g j).isLt⟩ := fun _ ↦ rfl
      rw [Fin.lt_def, hh i, hh ⟨i.val + 1, hi⟩, ite_eq_left hi_le, ite_eq_right hi_lt]
      dsimp only
      omega⟩
  left_inv f := by
    refine Subtype.ext (DFunLike.ext _ _ fun j ↦ Fin.ext ?_)
    dsimp only [OrderHom.coe_mk]
    by_cases hj : j ≤ i
    · change (if j ≤ i then (⟨_, _⟩ : Fin (r + 1)) else _).val = (f.val j).val
      rw [ite_eq_left hj]
      change (if hj' : j ≤ i then (⟨(f.val j).val, _⟩ : Fin r) else _).val = (f.val j).val
      rw [dite_eq_left hj]
    · change (if j ≤ i then _ else (⟨_, _⟩ : Fin (r + 1))).val = (f.val j).val
      rw [ite_eq_right hj]
      dsimp only
      change (if hj' : j ≤ i then _ else (⟨(f.val j).val - 1, _⟩ : Fin r)).val + 1 = (f.val j).val
      rw [dite_eq_right hj]
      exact Nat.sub_add_cancel (jumpShift_pos_of_lt hi f.property (lt_of_not_ge hj))
  right_inv g := by
    refine DFunLike.ext _ _ fun j ↦ Fin.ext ?_
    by_cases hj : j ≤ i
    · change (if hj' : j ≤ i then (⟨_, _⟩ : Fin r) else _).val = (g j).val
      rw [dite_eq_left hj]
      dsimp only
      change (if j ≤ i then (⟨(g j).val, _⟩ : Fin (r + 1)) else _).val = (g j).val
      rw [ite_eq_left hj]
    · change (if hj' : j ≤ i then _ else (⟨_, _⟩ : Fin r)).val = (g j).val
      rw [dite_eq_right hj]
      dsimp only
      change (if j ≤ i then _ else (⟨(g j).val + 1, _⟩ : Fin (r + 1))).val - 1 = (g j).val
      rw [ite_eq_right hj]
      exact Nat.add_sub_cancel _ 1

/-- Definitional expansion of `Combinatorics.jumpShiftEquiv` on entries at index `j`. -/
theorem jumpShiftEquiv_def (k r : ℕ) (i : Fin k) (hi : i.val + 1 < k)
    (f : { f : Fin k →o Fin (r + 1) // f i < f ⟨i.val + 1, hi⟩ }) (j : Fin k) :
    (jumpShiftEquiv k r i hi f j).val =
      if j ≤ i then (f.val j).val else (f.val j).val - 1 := by
  by_cases hj : j ≤ i
  · rw [ite_eq_left hj]
    change (if hj' : j ≤ i then (⟨(f.val j).val, _⟩ : Fin r) else _).val = (f.val j).val
    rw [dite_eq_left hj]
  · rw [ite_eq_right hj]
    change (if hj' : j ≤ i then _ else (⟨(f.val j).val - 1, _⟩ : Fin r)).val = (f.val j).val - 1
    rw [dite_eq_right hj]

/-- Value of `Combinatorics.jumpShiftEquiv` at index `j`. -/
@[simp, grind =]
theorem jumpShiftEquiv_apply_val (k r : ℕ) (i : Fin k) (hi : i.val + 1 < k)
    (f : { f : Fin k →o Fin (r + 1) // f i < f ⟨i.val + 1, hi⟩ }) (j : Fin k) :
    (jumpShiftEquiv k r i hi f j).val =
      if j ≤ i then (f.val j).val else (f.val j).val - 1 :=
  jumpShiftEquiv_def k r i hi f j

/-- Value of `(Combinatorics.jumpShiftEquiv).symm` at index `j`. -/
@[simp, grind =]
theorem jumpShiftEquiv_symm_apply_val (k r : ℕ) (i : Fin k) (hi : i.val + 1 < k)
    (g : Fin k →o Fin r) (j : Fin k) :
    (((jumpShiftEquiv k r i hi).symm g).val j).val =
      if j ≤ i then (g j).val else (g j).val + 1 := by
  by_cases hj : j ≤ i
  · rw [ite_eq_left hj]
    change (if j ≤ i then (⟨(g j).val, _⟩ : Fin (r + 1)) else _).val = (g j).val
    rw [ite_eq_left hj]
  · rw [ite_eq_right hj]
    change (if j ≤ i then _ else (⟨(g j).val + 1, _⟩ : Fin (r + 1))).val = (g j).val + 1
    rw [ite_eq_right hj]

/-- Forward evaluation of `Combinatorics.jumpShiftEquiv` for `j ≤ i`. -/
theorem jumpShiftEquiv_apply_of_le {k r : ℕ} {i : Fin k} (hi : i.val + 1 < k)
    (f : { f : Fin k →o Fin (r + 1) // f i < f ⟨i.val + 1, hi⟩ }) {j : Fin k} (hj : j ≤ i) :
    (jumpShiftEquiv k r i hi f j).val = (f.val j).val := by
  simp [hj]

/-- Forward evaluation of `Combinatorics.jumpShiftEquiv` for `i < j`. -/
theorem jumpShiftEquiv_apply_of_lt {k r : ℕ} {i : Fin k} (hi : i.val + 1 < k)
    (f : { f : Fin k →o Fin (r + 1) // f i < f ⟨i.val + 1, hi⟩ }) {j : Fin k} (hj : i < j) :
    (jumpShiftEquiv k r i hi f j).val = (f.val j).val - 1 := by
  simp [not_le.mpr hj]

/-- Inverse evaluation of `Combinatorics.jumpShiftEquiv` for `j ≤ i`. -/
theorem jumpShiftEquiv_symm_apply_of_le {k r : ℕ} {i : Fin k} (hi : i.val + 1 < k)
    (g : Fin k →o Fin r) {j : Fin k} (hj : j ≤ i) :
    (((jumpShiftEquiv k r i hi).symm g).val j).val = (g j).val := by
  simp [hj]

/-- Inverse evaluation of `Combinatorics.jumpShiftEquiv` for `i < j`. -/
theorem jumpShiftEquiv_symm_apply_of_lt {k r : ℕ} {i : Fin k} (hi : i.val + 1 < k)
    (g : Fin k →o Fin r) {j : Fin k} (hj : i < j) :
    (((jumpShiftEquiv k r i hi).symm g).val j).val = (g j).val + 1 := by
  simp [not_le.mpr hj]

/-- For `2 ≤ r`, the number of monotone sequences `f : Fin k →o Fin r` with a strict jump
`f i < f ⟨i.val + 1, hi⟩` equals `(r - 2 + k).choose (r - 2)`. -/
theorem card_orderHom_jump_eq {k r : ℕ} (hr : 2 ≤ r) (i : Fin k) (hi : i.val + 1 < k)
    [Fintype { f : Fin k →o Fin r // f i < f ⟨i.val + 1, hi⟩ }] :
    Fintype.card { f : Fin k →o Fin r // f i < f ⟨i.val + 1, hi⟩ } =
      (r - 2 + k).choose (r - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Fintype.card_congr (jumpShiftEquiv k (m + 1) i hi), card_orderHom_fin k (m + 1) (by omega)]
  have h1 : m + 2 - 2 = m + 1 - 1 := by omega
  rw [h1]

/-- No monotone sequence `f : Fin k →o Fin 1` can have a strict jump `f i < f ⟨i.val + 1, hi⟩`. -/
theorem card_orderHom_jump_one {k : ℕ} (i : Fin k) (hi : i.val + 1 < k)
    [Fintype { f : Fin k →o Fin 1 // f i < f ⟨i.val + 1, hi⟩ }] :
    Fintype.card { f : Fin k →o Fin 1 // f i < f ⟨i.val + 1, hi⟩ } = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun f ↦
    ne_of_lt f.property (Subsingleton.elim (f.val i) (f.val ⟨i.val + 1, hi⟩))⟩

/-- **Strict-jump count bound**: for `1 ≤ r`, any monotone sequence `f : Fin k →o Fin r` has at
most `r - 1` strict jumps between adjacent indices. -/
theorem card_jumpIndices_le {k r : ℕ} (hr : 1 ≤ r) (f : Fin k →o Fin r) :
    (Finset.univ.filter fun i : Fin (k - 1) ↦
      f ⟨i.val, by omega⟩ < f ⟨i.val + 1, by omega⟩).card ≤ r - 1 := by
  let J := Finset.univ.filter fun i : Fin (k - 1) ↦
    f ⟨i.val, by omega⟩ < f ⟨i.val + 1, by omega⟩
  have hmap : ∀ i ∈ J, (f ⟨i.val, by omega⟩).val ∈ Finset.range (r - 1) := by
    intro i hi
    have hlt : (f ⟨i.val, by omega⟩).val < (f ⟨i.val + 1, by omega⟩).val :=
      (Finset.mem_filter.mp hi).2
    have hbound : (f ⟨i.val + 1, by omega⟩).val < r := (f ⟨i.val + 1, by omega⟩).isLt
    rw [Finset.mem_range]
    omega
  have hinj : Set.InjOn (fun i : Fin (k - 1) ↦ (f ⟨i.val, by omega⟩).val) J := by
    intro i₁ hi₁ i₂ hi₂ heq
    dsimp only at heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hj₁ : (f ⟨i₁.val, by omega⟩).val < (f ⟨i₁.val + 1, by omega⟩).val :=
        (Finset.mem_filter.mp hi₁).2
      have hmono : (f ⟨i₁.val + 1, by omega⟩).val ≤ (f ⟨i₂.val, by omega⟩).val :=
        f.monotone (Fin.le_def.mpr hlt)
      omega
    · rfl
    · have hj₂ : (f ⟨i₂.val, by omega⟩).val < (f ⟨i₂.val + 1, by omega⟩).val :=
        (Finset.mem_filter.mp hi₂).2
      have hmono : (f ⟨i₂.val + 1, by omega⟩).val ≤ (f ⟨i₁.val, by omega⟩).val :=
        f.monotone (Fin.le_def.mpr hgt)
      omega
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn _ hmap hinj

/-! ### 3. Contiguous block-run decomposition for partial orders -/

private lemma prefixJumpCount_zero {k : ℕ} (hk : 1 ≤ k) (D : Finset (Fin (k - 1))) :
    (D.filter (fun i : Fin (k - 1) ↦ i.val < (⟨0, hk⟩ : Fin k).val)).card = 0 := by
  simp

private lemma prefixJumpCount_last {k : ℕ} (D : Finset (Fin (k - 1))) :
    (D.filter (fun i : Fin (k - 1) ↦ i.val < k - 1)).card = D.card := by
  congr 1
  ext i
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro _
  exact i.isLt

private lemma prefixJumpCount_mono {k : ℕ} (D : Finset (Fin (k - 1))) :
    Monotone (fun m : Fin k ↦ (D.filter (fun i : Fin (k - 1) ↦ i.val < m.val)).card) := by
  intro m₁ m₂ hm
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  have hm_val : m₁.val ≤ m₂.val := hm
  exact ⟨hi.1, lt_of_lt_of_le hi.2 hm_val⟩

private lemma prefixJumpCount_step {k : ℕ} (D : Finset (Fin (k - 1))) (i : Fin (k - 1)) :
    (D.filter (fun t : Fin (k - 1) ↦ t.val < i.val + 1)).card =
      (D.filter (fun t : Fin (k - 1) ↦ t.val < i.val)).card + if i ∈ D then 1 else 0 := by
  by_cases hi : i ∈ D
  · simp only [hi, ↓reduceIte]
    have hins : D.filter (fun t : Fin (k - 1) ↦ t.val < i.val + 1) =
        insert i (D.filter (fun t : Fin (k - 1) ↦ t.val < i.val)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨htD, htlt⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp htlt) with hlt | heq
        · exact Or.inr ⟨htD, hlt⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨htD, htlt⟩)
        · exact ⟨hi, Nat.lt_succ_self _⟩
        · exact ⟨htD, Nat.lt_succ_of_lt htlt⟩
    rw [hins, Finset.card_insert_of_notMem]
    simp
  · simp only [hi, ↓reduceIte, Nat.add_zero]
    have heq : D.filter (fun t : Fin (k - 1) ↦ t.val < i.val + 1) =
        D.filter (fun t : Fin (k - 1) ↦ t.val < i.val) := by
      ext t
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨htD, htlt⟩
        refine ⟨htD, lt_of_le_of_ne (Nat.lt_succ_iff.mp htlt) ?_⟩
        intro hteq
        exact hi (Fin.ext hteq ▸ htD)
      · rintro ⟨htD, htlt⟩
        exact ⟨htD, Nat.lt_succ_of_lt htlt⟩
    rw [heq]

private lemma prefixJumpCount_fiber_nonempty {k : ℕ} (hk : 1 ≤ k)
    (D : Finset (Fin (k - 1))) {c : ℕ} (hc : c ≤ D.card) :
    (Finset.univ.filter fun m : Fin k ↦
      (D.filter (fun i : Fin (k - 1) ↦ i.val < m.val)).card = c).Nonempty := by
  by_cases hc0 : c = 0
  · subst hc0
    exact ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, prefixJumpCount_zero hk D⟩⟩
  · have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
    let S := Finset.univ.filter fun m : Fin k ↦
      (D.filter (fun i : Fin (k - 1) ↦ i.val < m.val)).card < c
    have hS_ne : S.Nonempty := by
      refine ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [prefixJumpCount_zero]
      exact hc_pos
    let m₀ := S.max' hS_ne
    have hm₀_lt_c : (D.filter (fun i : Fin (k - 1) ↦ i.val < m₀.val)).card < c :=
      (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    have hm₀_lt : m₀.val < k - 1 := by
      by_contra hge
      have hm₀_last : m₀ = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hm₀_last] at hm₀_lt_c
      have hm₀_last_val : (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k).val = k - 1 := rfl
      rw [hm₀_last_val, prefixJumpCount_last D] at hm₀_lt_c
      omega
    let m₁ : Fin k := ⟨m₀.val + 1, by omega⟩
    have hm₁_notMem : m₁ ∉ S := fun hm₁ ↦ by
      have hle := Finset.le_max' S m₁ hm₁
      have hlt : m₀ < m₁ := Fin.lt_def.mpr (Nat.lt_succ_self m₀.val)
      exact (not_le_of_gt hlt) hle
    have hm₁_ge_c : c ≤ (D.filter (fun i : Fin (k - 1) ↦ i.val < m₁.val)).card := by
      by_contra hlt
      exact hm₁_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩)
    let idx : Fin (k - 1) := ⟨m₀.val, hm₀_lt⟩
    have hstep := prefixJumpCount_step D idx
    have hidx_val : idx.val = m₀.val := rfl
    have hm₁_val : m₁.val = m₀.val + 1 := rfl
    rw [hidx_val] at hstep
    rw [← hm₁_val] at hstep
    refine ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    by_cases hidx : idx ∈ D
    · simp only [hidx, ↓reduceIte] at hstep
      omega
    · simp only [hidx, ↓reduceIte, Nat.add_zero] at hstep
      omega

private noncomputable def runStart {k : ℕ} (hk : 1 ≤ k) (D : Finset (Fin (k - 1)))
    (c : ℕ) (hc : c ≤ D.card) : Fin k :=
  (Finset.univ.filter fun m : Fin k ↦
    (D.filter (fun i : Fin (k - 1) ↦ i.val < m.val)).card = c).min'
    (prefixJumpCount_fiber_nonempty hk D hc)

private lemma prefixJumpCount_runStart {k : ℕ} (hk : 1 ≤ k) (D : Finset (Fin (k - 1)))
    (c : ℕ) (hc : c ≤ D.card) :
    (D.filter (fun i : Fin (k - 1) ↦ i.val < (runStart hk D c hc).val)).card = c :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (prefixJumpCount_fiber_nonempty hk D hc))).2

private lemma runStart_strictMono {k : ℕ} (hk : 1 ≤ k) (D : Finset (Fin (k - 1)))
    {c₁ c₂ : ℕ} (hc₁ : c₁ ≤ D.card) (hc₂ : c₂ ≤ D.card) (hlt : c₁ < c₂) :
    runStart hk D c₁ hc₁ < runStart hk D c₂ hc₂ := by
  by_contra hge
  have hle : runStart hk D c₂ hc₂ ≤ runStart hk D c₁ hc₁ := le_of_not_gt hge
  have hmono := prefixJumpCount_mono D hle
  dsimp only at hmono
  rw [prefixJumpCount_runStart, prefixJumpCount_runStart] at hmono
  omega

private lemma runStart_le_of_eq {k : ℕ} (hk : 1 ≤ k) (D : Finset (Fin (k - 1)))
    (m : Fin k) :
    runStart hk D (D.filter (fun i : Fin (k - 1) ↦ i.val < m.val)).card
      (Finset.card_filter_le D _) ≤ m :=
  Finset.min'_le
    (Finset.univ.filter fun m' : Fin k ↦
      (D.filter (fun i : Fin (k - 1) ↦ i.val < m'.val)).card =
        (D.filter (fun i : Fin (k - 1) ↦ i.val < m.val)).card)
    m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, rfl⟩)

private lemma eq_of_forall_step_eq {α : Type*} [PartialOrder α] {k : ℕ}
    (s : Fin k →o α) {m₁ : Fin k}
    (d : ℕ) : ∀ {m₂ : Fin k}, m₁ ≤ m₂ → m₂.val = m₁.val + d →
      (∀ i : Fin (k - 1), m₁.val ≤ i.val → i.val < m₂.val →
        s ⟨i.val, by omega⟩ = s ⟨i.val + 1, by omega⟩) →
      s m₁ = s m₂ := by
  induction d with
  | zero =>
    intro m₂ _ hd _
    have heq : m₁ = m₂ := Fin.ext (by omega)
    rw [heq]
  | succ d ih =>
    intro m₂ hm hd hstep
    have hm₂_pred_lt : m₂.val - 1 < k := by omega
    let m₂' : Fin k := ⟨m₂.val - 1, hm₂_pred_lt⟩
    have hm₂'_val : m₂'.val = m₂.val - 1 := rfl
    have hm₁₂' : m₁ ≤ m₂' := Fin.le_def.mpr (by omega)
    have hprev := ih hm₁₂' (by omega) (fun i hi₁ hi₂ ↦ hstep i hi₁ (by omega))
    let idx : Fin (k - 1) := ⟨m₂.val - 1, by omega⟩
    have hidx_val : idx.val = m₂.val - 1 := rfl
    have hj := hstep idx (by omega) (by omega)
    have hj₁ : (⟨idx.val, by omega⟩ : Fin k) = m₂' := Fin.ext rfl
    have hj₂ : (⟨idx.val + 1, by omega⟩ : Fin k) = m₂ :=
      Fin.ext (by dsimp only; rw [hidx_val]; omega)
    rw [hj₁, hj₂] at hj
    exact hprev.trans hj

private lemma eq_of_prefixJumpCount_eq {α : Type*} [PartialOrder α] {k : ℕ}
    (s : Fin k →o α) (D : Finset (Fin (k - 1)))
    (hD : ∀ i : Fin (k - 1), i ∈ D ↔ s ⟨i.val, by omega⟩ ≠ s ⟨i.val + 1, by omega⟩)
    {m₁ m₂ : Fin k} (hm : m₁ ≤ m₂)
    (hcount : (D.filter (fun i : Fin (k - 1) ↦ i.val < m₁.val)).card =
      (D.filter (fun i : Fin (k - 1) ↦ i.val < m₂.val)).card) :
    s m₁ = s m₂ := by
  have hsub : D.filter (fun i : Fin (k - 1) ↦ i.val < m₁.val) ⊆
      D.filter (fun i : Fin (k - 1) ↦ i.val < m₂.val) := by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    have hm_val : m₁.val ≤ m₂.val := hm
    exact ⟨hi.1, lt_of_lt_of_le hi.2 hm_val⟩
  have hfeq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcount.symm)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hm)
  refine eq_of_forall_step_eq s d hm hd fun i hi₁ hi₂ ↦ ?_
  by_contra hne
  have hiD : i ∈ D := (hD i).mpr hne
  have hi_mem₂ : i ∈ D.filter (fun t : Fin (k - 1) ↦ t.val < m₂.val) :=
    Finset.mem_filter.mpr ⟨hiD, hi₂⟩
  rw [← hfeq, Finset.mem_filter] at hi_mem₂
  exact (not_lt_of_ge hi₁) hi_mem₂.2

private lemma sigma_pair_ext {α : Type*} [PartialOrder α] {k : ℕ}
    {j₁ j₂ : Fin k} (hj : j₁ = j₂)
    {D₁ : { D : Finset (Fin (k - 1)) // D.card = j₁.val }}
    {D₂ : { D : Finset (Fin (k - 1)) // D.card = j₂.val }}
    (hD : D₁.val = D₂.val)
    {r₁ : Fin (j₁.val + 1) ↪o α} {r₂ : Fin (j₂.val + 1) ↪o α}
    (hr : ∀ c : ℕ, ∀ h₁ : c < j₁.val + 1, ∀ h₂ : c < j₂.val + 1, r₁ ⟨c, h₁⟩ = r₂ ⟨c, h₂⟩) :
    (⟨j₁, (D₁, r₁)⟩ : Σ j : Fin k, { D : Finset (Fin (k - 1)) // D.card = j.val } ×
      (Fin (j.val + 1) ↪o α)) = ⟨j₂, (D₂, r₂)⟩ := by
  subst hj
  congr 1
  exact Prod.ext (Subtype.ext hD) (RelEmbedding.ext fun c ↦ hr c.val c.isLt c.isLt)

private lemma monotoneEquivJumpStrictChain_strictMono {α : Type*} [PartialOrder α]
    {k : ℕ} (hk : 1 ≤ k) (s : Fin k →o α)
    (D : Finset (Fin (k - 1)))
    (hD : ∀ i : Fin (k - 1), i ∈ D ↔ s ⟨i.val, by omega⟩ ≠ s ⟨i.val + 1, by omega⟩)
    (j : Fin k) (hj : D.card = j.val) :
    StrictMono (fun c : Fin (j.val + 1) ↦
      s (runStart hk D c.val (by have := c.isLt; omega))) := by
  intro c₁ c₂ hc
  have hc₁ : c₁.val ≤ D.card := by have := c₁.isLt; omega
  have hc₂ : c₂.val ≤ D.card := by have := c₂.isLt; omega
  have hm_lt : runStart hk D c₁.val hc₁ < runStart hk D c₂.val hc₂ :=
    runStart_strictMono hk D hc₁ hc₂ hc
  have hle : s (runStart hk D c₁.val hc₁) ≤ s (runStart hk D c₂.val hc₂) := s.monotone hm_lt.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hsub : D.filter (fun i : Fin (k - 1) ↦ i.val < (runStart hk D c₂.val hc₂).val) =
      D.filter (fun i : Fin (k - 1) ↦ i.val < (runStart hk D c₁.val hc₁).val) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hiD, hi₂⟩
      refine ⟨hiD, ?_⟩
      by_contra hge
      have hi₁ : (runStart hk D c₁.val hc₁).val ≤ i.val := Nat.le_of_not_lt hge
      have hm₁ : runStart hk D c₁.val hc₁ ≤ ⟨i.val, by omega⟩ := Fin.le_def.mpr hi₁
      have hm₂ : (⟨i.val + 1, by omega⟩ : Fin k) ≤ runStart hk D c₂.val hc₂ :=
        Fin.le_def.mpr hi₂
      have h1 : s (runStart hk D c₁.val hc₁) ≤ s ⟨i.val, by omega⟩ := s.monotone hm₁
      have h2 : s ⟨i.val, by omega⟩ ≤ s ⟨i.val + 1, by omega⟩ :=
        s.monotone (Fin.le_def.mpr (Nat.le_succ i.val))
      have h3 : s ⟨i.val + 1, by omega⟩ ≤ s (runStart hk D c₂.val hc₂) := s.monotone hm₂
      have h3' : s ⟨i.val + 1, by omega⟩ ≤ s (runStart hk D c₁.val hc₁) := h3.trans_eq heq.symm
      have h_eq : s ⟨i.val, by omega⟩ = s ⟨i.val + 1, by omega⟩ :=
        le_antisymm h2 (h3'.trans h1)
      exact ((hD i).mp hiD) h_eq
    · rintro ⟨hiD, hi₁⟩
      have hm_val : (runStart hk D c₁.val hc₁).val ≤ (runStart hk D c₂.val hc₂).val := hm_lt.le
      exact ⟨hiD, lt_of_lt_of_le hi₁ hm_val⟩
  have hcount : c₂.val = c₁.val := by
    have h1 := prefixJumpCount_runStart hk D c₁.val hc₁
    have h2 := prefixJumpCount_runStart hk D c₂.val hc₂
    rw [hsub] at h2
    omega
  have hc_lt : c₁.val < c₂.val := hc
  omega

/-- **Contiguous block-run decomposition**: for any partial order `α` and `1 ≤ k`, a monotone
sequence `s : Fin k →o α` is uniquely encoded by its jump-index count `j : Fin k`, its jump-index
set `D : Finset (Fin (k - 1))` of cardinality `j.val`, and the strictly increasing sequence
`Fin (j.val + 1) ↪o α` of distinct block values. -/
noncomputable def monotoneEquivJumpStrictChain {α : Type*} [PartialOrder α]
    (k : ℕ) (hk : 1 ≤ k) :
    (Fin k →o α) ≃
      Σ j : Fin k, { D : Finset (Fin (k - 1)) // D.card = j.val } × (Fin (j.val + 1) ↪o α) where
  toFun s :=
    let D : Finset (Fin (k - 1)) :=
      @Finset.filter (Fin (k - 1))
        (fun i : Fin (k - 1) ↦ s ⟨i.val, by omega⟩ ≠ s ⟨i.val + 1, by omega⟩)
        (Classical.decPred _) Finset.univ
    let j : Fin k := ⟨D.card, by
      have hle := Finset.card_le_univ D
      rw [Fintype.card_fin] at hle
      omega⟩
    let r : Fin (j.val + 1) ↪o α :=
      OrderEmbedding.ofStrictMono
        (fun c : Fin (j.val + 1) ↦
          s ((Finset.univ.filter fun m : Fin k ↦
              (D.filter (fun i : Fin (k - 1) ↦ i.val < m.val)).card = c.val).min'
            (by exact prefixJumpCount_fiber_nonempty hk D (Nat.le_of_lt_succ c.isLt))))
        (by
          refine monotoneEquivJumpStrictChain_strictMono hk s D (fun i ↦ ?_) j rfl
          simp [D])
    ⟨j, (⟨D, rfl⟩, r)⟩
  invFun x :=
    { toFun := fun m ↦
        x.2.2 ⟨(x.2.1.val.filter (fun i : Fin (k - 1) ↦ i.val < m.val)).card,
          by exact Nat.lt_succ_of_le ((Finset.card_filter_le x.2.1.val _).trans_eq x.2.1.property)⟩
      monotone' := by
        intro m₁ m₂ hm
        exact x.2.2.monotone (Fin.le_def.mpr (prefixJumpCount_mono x.2.1.val hm)) }
  left_inv s := by
    refine DFunLike.ext _ _ fun m ↦ ?_
    dsimp only [OrderHom.coe_mk, OrderEmbedding.coe_ofStrictMono]
    let D : Finset (Fin (k - 1)) :=
      @Finset.filter (Fin (k - 1))
        (fun i : Fin (k - 1) ↦ s ⟨i.val, by omega⟩ ≠ s ⟨i.val + 1, by omega⟩)
        (Classical.decPred _) Finset.univ
    have hD_iff : ∀ i : Fin (k - 1), i ∈ D ↔
        s ⟨i.val, by omega⟩ ≠ s ⟨i.val + 1, by omega⟩ := fun i ↦ by
      simp [D]
    change s (runStart hk D (D.filter (fun i : Fin (k - 1) ↦ i.val < m.val)).card
      (Finset.card_filter_le D _)) = s m
    exact eq_of_prefixJumpCount_eq s D hD_iff (runStart_le_of_eq hk D m)
      (prefixJumpCount_runStart hk D _ _)
  right_inv x := by
    classical
    rcases x with ⟨j, D, r⟩
    let s : Fin k →o α :=
      { toFun := fun m ↦
          r ⟨(D.val.filter (fun i : Fin (k - 1) ↦ i.val < m.val)).card,
            Nat.lt_succ_of_le ((Finset.card_filter_le D.val _).trans_eq D.property)⟩
        monotone' := fun m₁ m₂ hm ↦
          r.monotone (Fin.le_def.mpr (prefixJumpCount_mono D.val hm)) }
    have hs_apply : ∀ m : Fin k,
        s m = r ⟨(D.val.filter (fun t : Fin (k - 1) ↦ t.val < m.val)).card,
          Nat.lt_succ_of_le ((Finset.card_filter_le D.val _).trans_eq D.property)⟩ :=
      fun _ ↦ rfl
    let Ds : Finset (Fin (k - 1)) :=
      @Finset.filter (Fin (k - 1))
        (fun i : Fin (k - 1) ↦ s ⟨i.val, by omega⟩ ≠ s ⟨i.val + 1, by omega⟩)
        (Classical.decPred _) Finset.univ
    have hDs_eq : Ds = D.val := by
      ext i
      dsimp only [Ds]
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      simp only [Finset.mem_univ, true_and]
      rw [hs_apply, hs_apply, r.injective.ne_iff]
      simp only [ne_eq, Fin.ext_iff, prefixJumpCount_step]
      by_cases hi : i ∈ D.val
      · simp [hi]
      · simp [hi]
    have hj_eq : (⟨Ds.card, by
        have hle := Finset.card_le_univ Ds
        rw [Fintype.card_fin] at hle
        omega⟩ : Fin k) = j := Fin.ext (by dsimp only; rw [hDs_eq, D.property])
    refine sigma_pair_ext hj_eq hDs_eq fun c h₁ h₂ ↦ ?_
    dsimp only [OrderEmbedding.coe_ofStrictMono, s, OrderHom.coe_mk]
    have hc_le : c ≤ Ds.card := Nat.le_of_lt_succ h₁
    have hfilt_eq : D.val.filter (fun i : Fin (k - 1) ↦ i.val < (runStart hk Ds c hc_le).val) =
        Ds.filter (fun i : Fin (k - 1) ↦ i.val < (runStart hk Ds c hc_le).val) :=
      congrArg (fun S : Finset (Fin (k - 1)) ↦
        S.filter (fun i : Fin (k - 1) ↦ i.val < (runStart hk Ds c hc_le).val)) hDs_eq.symm
    have hc_eq : (D.val.filter (fun i : Fin (k - 1) ↦
        i.val < (runStart hk Ds c hc_le).val)).card = c := by
      rw [hfilt_eq]
      exact prefixJumpCount_runStart hk Ds c hc_le
    exact congrArg r (Fin.ext hc_eq)

/-- Definitional expansion of `Combinatorics.monotoneEquivJumpStrictChain` at `s`. -/
theorem monotoneEquivJumpStrictChain_def {α : Type*} [PartialOrder α] [DecidableEq α]
    (k : ℕ) (hk : 1 ≤ k) (s : Fin k →o α) :
    (monotoneEquivJumpStrictChain k hk s).2.1.val =
      Finset.univ.filter fun i : Fin (k - 1) ↦ s ⟨i.val, by omega⟩ ≠ s ⟨i.val + 1, by omega⟩ := by
  ext i
  change i ∈ @Finset.filter _ _ (Classical.decPred _) Finset.univ ↔ i ∈ Finset.univ.filter _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Evaluation of `(Combinatorics.monotoneEquivJumpStrictChain k hk).symm` at index `m`. -/
@[simp, grind =]
theorem monotoneEquivJumpStrictChain_symm_apply {α : Type*} [PartialOrder α]
    (k : ℕ) (hk : 1 ≤ k) {j : Fin k} {D : { D : Finset (Fin (k - 1)) // D.card = j.val }}
    {r : Fin (j.val + 1) ↪o α} (m : Fin k) :
    (monotoneEquivJumpStrictChain k hk).symm ⟨j, D, r⟩ m =
      r ⟨(D.val.filter (fun i : Fin (k - 1) ↦ i.val < m.val)).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le D.val _).trans_eq D.property)⟩ :=
  rfl

/-- Evaluating `(Combinatorics.monotoneEquivJumpStrictChain k hk).symm ⟨j, D, r⟩` at index `0`
recovers the initial chain value `r 0`. -/
theorem monotoneEquivJumpStrictChain_symm_zero {α : Type*} [PartialOrder α]
    (k : ℕ) (hk : 1 ≤ k) {j : Fin k} {D : { D : Finset (Fin (k - 1)) // D.card = j.val }}
    {r : Fin (j.val + 1) ↪o α} :
    (monotoneEquivJumpStrictChain k hk).symm ⟨j, D, r⟩ ⟨0, hk⟩ = r 0 := by
  rw [monotoneEquivJumpStrictChain_symm_apply]
  exact congrArg r (Fin.ext (by simp))

/-- Evaluating `(Combinatorics.monotoneEquivJumpStrictChain k hk).symm ⟨j, D, r⟩` at the last index
`k - 1` recovers the terminal chain value `r (Fin.last j.val)`. -/
theorem monotoneEquivJumpStrictChain_symm_last {α : Type*} [PartialOrder α]
    (k : ℕ) (hk : 1 ≤ k) {j : Fin k} {D : { D : Finset (Fin (k - 1)) // D.card = j.val }}
    {r : Fin (j.val + 1) ↪o α} :
    (monotoneEquivJumpStrictChain k hk).symm ⟨j, D, r⟩ ⟨k - 1, by omega⟩ =
      r (Fin.last j.val) := by
  rw [monotoneEquivJumpStrictChain_symm_apply]
  exact congrArg r (Fin.ext (by dsimp only; rw [prefixJumpCount_last D.val, D.property]; rfl))

/-- The jump-count component `(monotoneEquivJumpStrictChain k hk s).1.val` equals the cardinality of
the strict-jump index set of `s`. -/
theorem monotoneEquivJumpStrictChain_fst_eq {α : Type*} [PartialOrder α] [DecidableEq α]
    (k : ℕ) (hk : 1 ≤ k) (s : Fin k →o α) :
    (monotoneEquivJumpStrictChain k hk s).1.val =
      (Finset.univ.filter fun i : Fin (k - 1) ↦
        s ⟨i.val, by omega⟩ ≠ s ⟨i.val + 1, by omega⟩).card := by
  rw [← (monotoneEquivJumpStrictChain k hk s).2.1.property, monotoneEquivJumpStrictChain_def]

/-- **Strict-chain enumeration of finite monotone sequences**: for any finite partial order `α`
and `1 ≤ k`, the number of monotone maps `Fin k →o α` equals
`∑ j : Fin k, (k - 1).choose j.val * Fintype.card (Fin (j.val + 1) ↪o α)`. -/
theorem card_orderHom_eq_sum_strictChain {α : Type*} [PartialOrder α] [Fintype α]
    (k : ℕ) [Fintype (Fin k →o α)] (hk : 1 ≤ k) :
    Fintype.card (Fin k →o α) =
      ∑ j : Fin k, (k - 1).choose j.val * Fintype.card (Fin (j.val + 1) ↪o α) := by
  rw [Fintype.card_congr (monotoneEquivJumpStrictChain (α := α) k hk), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_prod, card_subtype_finset_card_eq, Fintype.card_fin]

/-! ### 4. Concrete witnesses and edge-case sanity checks -/

/-- Positive stars-and-bars witness: `Fintype.card (Fin 4 →o Fin 3) = 15`. -/
theorem card_orderHom_fin_four_three : Fintype.card (Fin 4 →o Fin 3) = 15 := by
  rw [card_orderHom_fin 4 3 (by decide)]
  decide

/-- Positive-length empty-codomain witness: `Fintype.card (Fin 3 →o Fin 0) = 0`. -/
theorem card_orderHom_fin_three_zero : Fintype.card (Fin 3 →o Fin 0) = 0 :=
  card_orderHom_fin_zero_of_pos (by decide)

/-- Length-zero edge witness showing sharpness of `1 ≤ k` in `card_orderHom_fin_zero_of_pos`:
`Fintype.card (Fin 0 →o Fin 0) = 1`. -/
theorem card_orderHom_fin_zero_zero : Fintype.card (Fin 0 →o Fin 0) = 1 := by
  convert card_orderHom_fin_zero_left (α := Fin 0)

/-- Concrete strict-jump shift witness on `k = 3, r = 1, i = 1`, together with strict-jump counts
at `r = 2`, vanishing at `r = 1`, and the jump-count bound `card_jumpIndices_le`. -/
theorem jumpShiftEquiv_fin_three_one_witness :
    let f : Fin 3 →o Fin 2 :=
      { toFun := fun j ↦ if j.val < 2 then 0 else 1
        monotone' := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all }
    let hf : f 1 < f ⟨(1 : Fin 3).val + 1, by decide⟩ := by decide
    let g : Fin 3 →o Fin 1 :=
      { toFun := fun _ ↦ 0
        monotone' := fun _ _ _ ↦ le_rfl }
    jumpShiftEquiv 3 1 1 (by decide) ⟨f, hf⟩ = g ∧
      ((jumpShiftEquiv 3 1 1 (by decide)).symm g).val = f ∧
      Fintype.card { h : Fin 3 →o Fin 2 // h 1 < h ⟨(1 : Fin 3).val + 1, by decide⟩ } = 1 ∧
      Fintype.card { h : Fin 3 →o Fin 1 // h 1 < h ⟨(1 : Fin 3).val + 1, by decide⟩ } = 0 ∧
      (Finset.univ.filter fun i : Fin 2 ↦
        f ⟨i.val, by omega⟩ < f ⟨i.val + 1, by omega⟩).card ≤ 1 := by
  intro f hf g
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine DFunLike.ext _ _ fun j ↦ Fin.ext ?_
    fin_cases j <;> rw [jumpShiftEquiv_apply_val] <;> decide
  · refine DFunLike.ext _ _ fun j ↦ Fin.ext ?_
    fin_cases j <;> rw [jumpShiftEquiv_symm_apply_val] <;> decide
  · rw [card_orderHom_jump_eq (k := 3) (r := 2) (by decide) (1 : Fin 3) (by decide)]
    decide
  · exact card_orderHom_jump_one (1 : Fin 3) (by decide)
  · exact card_jumpIndices_le (by decide) f

/-- Concrete boundary and jump-count witness for `monotoneEquivJumpStrictChain` on the sequence
`(2, 2, 7, 9) : Fin 4 →o ℤ` (two jumps, at indices `1` and `2`), plus the strict-chain sum
verification on `Fin 3 →o Fin 2`. -/
theorem monotoneEquivJumpStrictChain_boundary_witness :
    let s : Fin 4 →o ℤ :=
      { toFun := fun m ↦ if m.val < 2 then (2 : ℤ) else if m.val = 2 then 7 else 9
        monotone' := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all }
    let D : { D : Finset (Fin 3) // D.card = (2 : Fin 4).val } := ⟨{1, 2}, by decide⟩
    let r : Fin 3 ↪o ℤ :=
      OrderEmbedding.ofStrictMono
        (fun c : Fin 3 ↦ if c.val = 0 then (2 : ℤ) else if c.val = 1 then 7 else 9)
        fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all
    (monotoneEquivJumpStrictChain 4 (by omega) s).1 = 2 ∧
      (monotoneEquivJumpStrictChain 4 (by omega)).symm ⟨2, D, r⟩ ⟨0, by omega⟩ = 2 ∧
      (monotoneEquivJumpStrictChain 4 (by omega)).symm ⟨2, D, r⟩ ⟨3, by omega⟩ = 9 ∧
      (monotoneEquivJumpStrictChain 4 (by omega)).symm ⟨2, D, r⟩ = s ∧
      Fintype.card (Fin 3 →o Fin 2) =
        ∑ j : Fin 3, (2 : ℕ).choose j.val * Fintype.card (Fin (j.val + 1) ↪o Fin 2) := by
  intro s D r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Fin.ext
    rw [monotoneEquivJumpStrictChain_fst_eq 4 (by omega) s]
    decide
  · rw [monotoneEquivJumpStrictChain_symm_zero 4 (by omega)]
    rfl
  · rw [monotoneEquivJumpStrictChain_symm_last 4 (by omega)]
    rfl
  · refine DFunLike.ext _ _ fun m ↦ ?_
    fin_cases m <;> rw [monotoneEquivJumpStrictChain_symm_apply] <;> decide
  · exact card_orderHom_eq_sum_strictChain 3 (by omega)

end Combinatorics
