/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SumOfTranslates.Perturbation
public import PaperLib.Analysis.SumOfTranslates.TorusContinuity

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.EReal.BigOperators
import TauCeti.Topology.Instances.EReal

/-!
# Torus Minimax and Maximin Equioscillation Theorems for Sum of Translates

This module establishes the general torus minimax and maximin existence and equioscillation
theorems for singular $1$-periodic kernel functions and arbitrary $1$-periodic external
$n$-field functions:

1. **Strictly concave kernels**:
   `SumOfTranslates.exists_torusMinimax_equioscillating_of_strictConcave` and
   `SumOfTranslates.exists_torusMaximin_equioscillating_of_strictConcave`, proved via the torus
   continuity theory (`TorusContinuity`) and the lifted perturbation theorem
   (`exists_perturbation_lifted`).
2. **General singular concave kernels**: `SumOfTranslates.exists_torusMinimax_equioscillating` and
   `SumOfTranslates.exists_torusMaximin_equioscillating`, proved by monotone strictification
   $K(t) + \eta \lvert \sin(\pi t) \rvert$ and $K(t) + \eta (\lvert \sin(\pi t) \rvert - 1)$
   with compact subsequence extraction on `liftedCyclicSimplex n`.
3. **Finiteness of minimax and maximin values**: `SumOfTranslates.torusMinimax_ne_bot`,
   `SumOfTranslates.torusMinimax_ne_top`, `SumOfTranslates.torusMaximin_ne_bot`,
   `SumOfTranslates.torusMaximin_ne_top`.

## Main declarations

* `SumOfTranslates.torusMinimax_ne_bot`, `SumOfTranslates.torusMinimax_ne_top`,
  `SumOfTranslates.torusMaximin_ne_bot`, `SumOfTranslates.torusMaximin_ne_top`.
* `SumOfTranslates.exists_torusMinimax_equioscillating_of_strictConcave`,
  `SumOfTranslates.exists_torusMaximin_equioscillating_of_strictConcave`.
* `SumOfTranslates.exists_torusMinimax_equioscillating`,
  `SumOfTranslates.exists_torusMaximin_equioscillating`.

## References

* Béla Nagy, Szilárd Gy. Révész, *On the weighted trigonometric Bojanov-Chebyshev extremal
  problem*, arXiv:2309.06083 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace SumOfTranslates

/-! ### Weighted kernel and EReal helpers -/

private theorem ereal_toReal_coe_mul_eq {c : ℝ} {x : EReal} (hc : 0 ≤ c) :
    ((c : EReal) * x).toReal = c * x.toReal := by
  rcases eq_or_ne x ⊥ with rfl | hnb
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp
    · simp [EReal.coe_mul_bot_of_pos hc_pos]
  · rcases eq_or_ne x ⊤ with rfl | hnt
    · rcases eq_or_lt_of_le hc with rfl | hc_pos
      · simp
      · simp [EReal.coe_mul_top_of_pos hc_pos]
    · have hx : x = (x.toReal : EReal) := (EReal.coe_toReal hnt hnb).symm
      conv_lhs => rw [hx, ← EReal.coe_mul, EReal.toReal_coe]

private theorem ereal_mul_le_mul_left {a b c : EReal} (ha : 0 ≤ a) (hbc : b ≤ c) :
    a * b ≤ a * c := by
  rcases eq_or_ne a ⊥ with rfl | hna
  · exfalso; exact not_lt_of_ge ha (EReal.bot_lt_coe 0)
  · rcases eq_or_ne a ⊤ with rfl | hnt
    · rcases eq_or_lt_of_le ha with h | h
      · exact absurd h.symm EReal.top_ne_zero
      · by_cases hb : b = ⊥
        · subst hb; simp
        · by_cases hb0 : b = 0
          · subst hb0
            rcases eq_or_lt_of_le hbc with hc0 | hcpos
            · rw [← hc0]
            · simp [EReal.top_mul_of_pos hcpos]
          · rcases lt_or_gt_of_ne hb0 with hbneg | hbpos
            · rw [EReal.top_mul_of_neg hbneg]; exact bot_le
            · rw [EReal.top_mul_of_pos hbpos, EReal.top_mul_of_pos (hbpos.trans_le hbc)]
    · have ha_coe : a = (a.toReal : EReal) := (EReal.coe_toReal hnt hna).symm
      have ha_r : 0 ≤ a.toReal := EReal.toReal_nonneg ha
      rw [ha_coe]
      rcases eq_or_lt_of_le ha_r with har0 | har_pos
      · rw [← har0, EReal.coe_zero, zero_mul, zero_mul]
      · rcases eq_or_ne b ⊥ with rfl | hnb
        · rw [EReal.coe_mul_bot_of_pos har_pos]; exact bot_le
        · rcases eq_or_ne c ⊤ with rfl | hct
          · rw [EReal.coe_mul_top_of_pos har_pos]; exact le_top
          · have hbt : b ≠ ⊤ := ne_top_of_le_ne_top hct hbc
            have hcb : c ≠ ⊥ := fun hc ↦ hnb (le_bot_iff.mp (hbc.trans_eq hc))
            rw [← EReal.coe_toReal hbt hnb, ← EReal.coe_toReal hct hcb,
              ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
            exact mul_le_mul_of_nonneg_left (EReal.toReal_le_toReal hbc hnb hct) har_pos.le

private theorem ereal_mul_add_coe_le {c : ℝ} (hc : 0 ≤ c) (x : EReal) (r : ℝ) :
    (c : EReal) * (x + (r : EReal)) ≤ (c : EReal) * x + ((c * r : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases eq_or_ne x ⊥ with rfl | hnb
    · rw [EReal.bot_add, EReal.coe_mul_bot_of_pos hc_pos, EReal.bot_add]
    · rcases eq_or_ne x ⊤ with rfl | hnt
      · rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hc_pos, EReal.top_add_coe]
      · rw [← EReal.coe_toReal hnt hnb, ← EReal.coe_add, ← EReal.coe_mul,
          ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith

private theorem ereal_le_add_coe_mul_le {c : ℝ} (hc : 0 ≤ c) (x : EReal) (r : ℝ) :
    (c : EReal) * x + ((c * r : ℝ) : EReal) ≤ (c : EReal) * (x + (r : EReal)) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases eq_or_ne x ⊥ with rfl | hnb
    · rw [EReal.coe_mul_bot_of_pos hc_pos, EReal.bot_add]; exact bot_le
    · rcases eq_or_ne x ⊤ with rfl | hnt
      · rw [EReal.coe_mul_top_of_pos hc_pos, EReal.top_add_coe, EReal.top_add_coe,
          EReal.coe_mul_top_of_pos hc_pos]
      · rw [← EReal.coe_toReal hnt hnb, ← EReal.coe_add, ← EReal.coe_mul,
          ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith

private theorem ereal_le_add_of_nonneg {a : EReal} {b : ℝ} (hb : 0 ≤ b) :
    a ≤ a + (b : EReal) := by
  rcases eq_or_ne a ⊥ with rfl | hnb
  · exact bot_le
  · rcases eq_or_ne a ⊤ with rfl | hnt
    · rw [EReal.top_add_coe]
    · rw [← EReal.coe_toReal hnt hnb, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

private theorem ereal_add_le_of_nonpos {a : EReal} {b : ℝ} (hb : b ≤ 0) :
    a + (b : EReal) ≤ a := by
  rcases eq_or_ne a ⊥ with rfl | hnb
  · rw [EReal.bot_add]
  · rcases eq_or_ne a ⊤ with rfl | hnt
    · rw [EReal.top_add_coe]
    · rw [← EReal.coe_toReal hnt hnb, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

private theorem ereal_add_le_add_cancel {a b : EReal} {c : ℝ}
    (h : a ≤ b + (c : EReal)) : a + ((-c : ℝ) : EReal) ≤ b := by
  rcases eq_or_ne a ⊥ with rfl | hAnb
  · rw [EReal.bot_add]; exact bot_le
  · rcases eq_or_ne a ⊤ with rfl | hAnt
    · rw [EReal.top_add_coe]; have ht := top_le_iff.mp h
      rcases eq_or_ne b ⊤ with rfl | hBnt
      · exact le_top
      · rcases eq_or_ne b ⊥ with rfl | hBnb
        · rw [EReal.bot_add] at ht; exact absurd ht (bot_lt_top : (⊥ : EReal) < ⊤).ne
        · rw [← EReal.coe_toReal hBnt hBnb, ← EReal.coe_add] at ht
          exact absurd ht (EReal.coe_ne_top _)
    · rcases eq_or_ne b ⊤ with rfl | hBnt
      · exact le_top
      · rcases eq_or_ne b ⊥ with rfl | hBnb
        · rw [EReal.bot_add, ← EReal.coe_toReal hAnt hAnb] at h
          exact absurd (le_bot_iff.mp h) (EReal.coe_ne_bot _)
        · rw [← EReal.coe_toReal hAnt hAnb, ← EReal.coe_toReal hBnt hBnb,
            ← EReal.coe_add, EReal.coe_le_coe_iff] at h ⊢
          linarith

private theorem ereal_le_add_of_add_neg_le {a b : EReal} {c : ℝ}
    (h : a + ((-c : ℝ) : EReal) ≤ b) : a ≤ b + (c : EReal) := by
  have heq : a = (a + ((-c : ℝ) : EReal)) + (c : EReal) := by
    rcases eq_or_ne a ⊥ with rfl | hnb
    · simp [EReal.bot_add]
    · rcases eq_or_ne a ⊤ with rfl | hnt
      · rw [EReal.top_add_coe, EReal.top_add_coe]
      · rw [← EReal.coe_toReal hnt hnb, ← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  calc a = (a + ((-c : ℝ) : EReal)) + (c : EReal) := heq
    _ ≤ b + (c : EReal) := add_le_add h le_rfl

private theorem ereal_iInf₂_add_coe {ι : Type*} (s : Set ι) (f : ι → EReal)
    (r : ℝ) : (⨅ i ∈ s, f i) + (r : EReal) = ⨅ i ∈ s, (f i + (r : EReal)) := by
  refine le_antisymm (le_iInf₂ fun i hi ↦ add_le_add (iInf₂_le i hi) le_rfl) ?_
  have h1 : (⨅ i ∈ s, (f i + (r : EReal))) + ((-r : ℝ) : EReal) ≤ ⨅ i ∈ s, f i := by
    refine le_iInf₂ fun i hi ↦ ?_
    exact ereal_add_le_add_cancel (iInf₂_le i hi)
  exact ereal_le_add_of_add_neg_le h1

private theorem ereal_iSup₂_add_coe {ι : Type*} (s : Set ι) (f : ι → EReal)
    (r : ℝ) : (⨆ i ∈ s, f i) + (r : EReal) = ⨆ i ∈ s, (f i + (r : EReal)) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi ↦ add_le_add (le_iSup₂ (f := fun j _ ↦ f j) i hi) le_rfl)
  have h1 : (⨆ i ∈ s, f i) ≤ (⨆ i ∈ s, (f i + (r : EReal))) + ((-r : ℝ) : EReal) := by
    refine iSup₂_le fun i hi ↦ ?_
    have hle := le_iSup₂ (f := fun j _ ↦ f j + (r : EReal)) i hi
    have h2 : f i = (f i + (r : EReal)) + ((-r : ℝ) : EReal) := by
      rcases eq_or_ne (f i) ⊥ with hbot | hnb
      · rw [hbot, EReal.bot_add, EReal.bot_add]
      · rcases eq_or_ne (f i) ⊤ with htop | hnt
        · rw [htop, EReal.top_add_coe, EReal.top_add_coe]
        · rw [← EReal.coe_toReal hnt hnb, ← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
    nth_rw 1 [h2]; exact add_le_add hle le_rfl
  simpa [neg_neg] using ereal_add_le_add_cancel (c := -r) h1

private theorem liftedArcEnd_lt' {n : ℕ} [NeZero n] (x : Fin n → ℝ) {k : Fin n}
    (hk : k.val + 1 < n) : liftedArcEnd x k = x ⟨k.val + 1, hk⟩ := by
  change (if h : k.val + 1 < n then x ⟨k.val + 1, h⟩ else x 0 + 1) = _; simp [hk]

private theorem liftedArcEnd_last' {n : ℕ} [NeZero n] (x : Fin n → ℝ) {k : Fin n}
    (hk : ¬ k.val + 1 < n) : liftedArcEnd x k = x 0 + 1 := by
  change (if h : k.val + 1 < n then x ⟨k.val + 1, h⟩ else x 0 + 1) = _; simp [hk]

private theorem isPeriodicKernel_const_mul {c : ℝ} (hc : 0 < c) {K : ℝ → EReal}
    (hK : IsPeriodicKernel K) : IsPeriodicKernel (fun s ↦ (c : EReal) * K s) where
  left :=
    { ne_top := fun t ht ↦ (EReal.mul_ne_top _ _).mpr
        ⟨Or.inl (EReal.coe_ne_bot _), Or.inl (EReal.coe_nonneg.mpr hc.le),
         Or.inl (EReal.coe_ne_top _), Or.inr (hK.1.ne_top t ht)⟩
      ne_bot_neg := fun t ht ↦ by
        have hcoe : K t = ((K t).toReal : EReal) :=
          (EReal.coe_toReal (hK.1.ne_top t ⟨ht.1.le, ht.2.le.trans zero_le_one⟩)
            (hK.1.ne_bot_neg t ht)).symm
        rw [hcoe, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
      ne_bot_pos := fun t ht ↦ by
        have hcoe : K t = ((K t).toReal : EReal) :=
          (EReal.coe_toReal (hK.1.ne_top t ⟨by linarith [ht.1], ht.2.le⟩)
            (hK.1.ne_bot_pos t ht)).symm
        rw [hcoe, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
      concave_neg := (hK.1.concave_neg.smul hc.le).congr fun t _ ↦
        (ereal_toReal_coe_mul_eq hc.le).symm
      concave_pos := (hK.1.concave_pos.smul hc.le).congr fun t _ ↦
        (ereal_toReal_coe_mul_eq hc.le).symm
      continuousAt_zero := EReal.Tendsto.const_mul hK.1.continuousAt_zero
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
      continuousWithinAt_neg_one := EReal.Tendsto.const_mul hK.1.continuousWithinAt_neg_one
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
      continuousWithinAt_one := EReal.Tendsto.const_mul hK.1.continuousWithinAt_one
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)) }
  right := fun s ↦ by dsimp only; rw [hK.2 s]

private theorem isSingularKernel_const_mul {c : ℝ} (hc : 0 < c) {K : ℝ → EReal}
    (hKs : IsSingularKernel K) : IsSingularKernel (fun s ↦ (c : EReal) * K s) := by
  rw [isSingularKernel_iff] at hKs ⊢
  rw [hKs, EReal.coe_mul_bot_of_pos hc]

private theorem openLifted_of_forall_lt_liftedArcEnd {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hlt : ∀ k : Fin n, x k < liftedArcEnd x k) : x ∈ openLiftedCyclicSimplex n := by
  rw [mem_openLiftedCyclicSimplex_iff]
  refine ⟨fun i j hij ↦ ?_, fun hn ↦ ?_⟩
  · have hstep : ∀ d : ℕ, ∀ a b : Fin n, b.val - a.val = d → a < b → x a < x b := by
      intro d; induction d with
      | zero => intro a b hd hab; exfalso; have := Fin.lt_def.mp hab; omega
      | succ d ih =>
        intro a b hd hab
        have ha1_lt : a.val + 1 < n := by have := b.isLt; have := Fin.lt_def.mp hab; omega
        have ha1 : x a < x ⟨a.val + 1, ha1_lt⟩ := by
          simpa [liftedArcEnd_lt' x ha1_lt] using hlt a
        rcases eq_or_lt_of_le (by have := Fin.lt_def.mp hab; omega : a.val + 1 ≤ b.val) with
            heq | hgt
        · have hb_eq : b = ⟨a.val + 1, ha1_lt⟩ := Fin.ext heq.symm; rwa [hb_eq]
        · exact ha1.trans (ih ⟨a.val + 1, ha1_lt⟩ b (by dsimp; omega) (Fin.lt_def.mpr hgt))
    exact hstep (j.val - i.val) i j rfl hij
  · let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hnot : ¬ (last.val + 1 < n) := by dsimp [last]; omega
    simpa [liftedArcEnd_last' x hnot] using hlt last

private theorem isOpenLifted_of_forall_liftedArcMax_ne_bot {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hKs : ∀ j, IsSingularKernel (K j)) {x : Fin n → ℝ} (hx : x ∈ liftedCyclicSimplex n)
    (hne : ∀ k : Fin n, liftedArcMax K J x k ≠ ⊥) :
    x ∈ openLiftedCyclicSimplex n := by
  refine openLifted_of_forall_lt_liftedArcEnd fun k ↦ ?_
  refine lt_of_le_of_ne (le_liftedArcEnd_of_mem hx k) fun heq ↦ hne k ?_
  rw [liftedArcMax_def, liftedArc_def, ← heq, Icc_self, iSup_singleton,
    sumTranslates_apply, pureSumTranslates_apply]
  have hk_bot : K k (x k - x k) = ⊥ := by rw [sub_self]; exact hKs k
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ K j (x k - x j)) (Finset.mem_univ k),
    hk_bot, EReal.bot_add, EReal.add_bot]

private theorem not_mem_torusDiag_of_mem_openTorusSimplex {n : ℕ} (hn : 2 ≤ n)
    {y : Fin n → UnitAddCircle} (hy : y ∈ openTorusSimplex n) :
    y ∉ torusDiag n := by
  obtain ⟨x, hx, hxy⟩ := mem_openTorusSimplex_iff.mp hy
  rw [mem_openLiftedCyclicSimplex_iff] at hx
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : x i0 < x i1 := hx.1 (Fin.lt_def.mpr (by simp [i0, i1]))
  have h1last : x i1 ≤ x ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ :=
    hx.1.monotone (Fin.le_def.mpr (by dsimp [i1]; omega))
  have hlast : x ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ < x i0 + 1 := hx.2 (by omega)
  have hdiff : x i1 - x i0 ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  intro hdiag
  have h0 : ((x i1 - x i0 : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.mk_sub, hxy i1, hxy i0, hdiag i1 i0, sub_self]
  rw [AddCircle.coe_eq_zero_iff_of_mem_Ico hdiff] at h0
  linarith

private theorem exists_lifted_of_closedTorusSimplex {n : ℕ} [NeZero n]
    {y : Fin n → UnitAddCircle} (hy : y ∈ closedTorusSimplex n) :
    ∃ x ∈ {x ∈ liftedCyclicSimplex n | x 0 ∈ Icc (0 : ℝ) 1},
      ∀ i : Fin n, (x i : UnitAddCircle) = y i := by
  obtain ⟨z, hz, hzy⟩ := mem_closedTorusSimplex_iff.mp hy
  let m : ℤ := ⌊z 0⌋
  refine ⟨fun i ↦ z i - (m : ℝ), ⟨⟨fun i j hij ↦ sub_le_sub_right (hz.1 hij) _,
    fun hn ↦ by linarith [hz.2 hn]⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩,
    fun i ↦ ?_⟩
  have hm0 : (((m : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
  rw [QuotientAddGroup.mk_sub, hm0, sub_zero, hzy i]

/-! ### Finiteness of torus minimax and maximin -/

/-- The torus minimax value is never `⊥` for $1$-periodic kernels and a $1$-periodic $n$-field. -/
theorem torusMinimax_ne_bot {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hJ : IsPeriodicFieldFun n J) :
    torusMinimax K J ≠ ⊥ := by
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := (isCompact_closedTorusSimplex n).exists_isMinOn
    (nonempty_closedTorusSimplex n) (continuous_torusMaxSup hK hJ).continuousOn
  have heq : torusMinimax K J = torusMaxSup K J y₀ := by
    rw [torusMinimax_def]
    exact le_antisymm (iInf₂_le y₀ hy₀_mem) (le_iInf₂ fun y hy ↦ hy₀_min hy)
  rw [heq]
  exact torusMaxSup_ne_bot hK hJ y₀

/-- The torus minimax value is never `⊤` for $1$-periodic kernels and a $1$-periodic $n$-field. -/
theorem torusMinimax_ne_top {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hJ : IsPeriodicFieldFun n J) :
    torusMinimax K J ≠ ⊤ := by
  obtain ⟨y₀, hy₀⟩ := nonempty_closedTorusSimplex n
  rw [torusMinimax_def]
  exact ne_top_of_le_ne_top (torusMaxSup_ne_top hK ⟨hJ.2.1.choose, hJ.2.1.choose_spec⟩ y₀)
    (iInf₂_le y₀ hy₀)

/-- The torus maximin value is never `⊤` for $1$-periodic kernels and a globally upper-bounded
external field. -/
theorem torusMaximin_ne_top {n : ℕ} [NeZero n] {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hJ : ∃ B : ℝ, ∀ t : ℝ, J t ≤ (B : EReal)) :
    torusMaximin K J ≠ ⊤ := by
  obtain ⟨BJ, hBJ⟩ := hJ
  choose BK hBK using fun j ↦ (hK j).bddAbove
  rw [torusMaximin_def]
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (BJ + ∑ j : Fin n, BK j))
    (iSup₂_le fun y hy ↦ ?_)
  have hle : torusMaxInf K J y ≤ torusMaxSup K J y := by
    rw [torusMaxInf_def, torusMaxSup_eq_iSup_torusArcMax K J hy]
    exact (iInf_le (fun k ↦ torusArcMax K J y k) 0).trans (le_iSup (fun k ↦ torusArcMax K J y k) 0)
  refine hle.trans ?_
  rw [torusMaxSup_def]
  refine iSup_le fun t ↦ ?_
  rw [torusSumTranslates_apply, torusPureSumTranslates_apply, torusFun_def]
  have hK_le : ∑ j : Fin n, torusFun (K j) (t - y j) ≤ ((∑ j : Fin n, BK j : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    exact Finset.sum_le_sum fun j _ ↦ by rw [torusFun_def]; exact hBK j _
  exact (add_le_add (hBJ _) hK_le).trans (EReal.coe_add _ _).symm.le

/-- The torus maximin value is never `⊥` for positive weights, a $1$-periodic kernel,
and a $1$-periodic $n$-field. -/
theorem torusMaximin_ne_bot {n : ℕ} [NeZero n] {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j)
    {K : ℝ → EReal} (hK : IsPeriodicKernel K) {J : ℝ → EReal} (hJ : IsPeriodicFieldFun n J) :
    torusMaximin (fun j s ↦ (ν j : EReal) * K s) J ≠ ⊥ := by
  let Kν : Fin n → ℝ → EReal := fun j s ↦ (ν j : EReal) * K s
  have hKν : ∀ j, IsPeriodicKernel (Kν j) := fun j ↦ isPeriodicKernel_const_mul (hν j) hK
  have hJ_per : Function.Periodic J 1 := (isPeriodicFieldFun_def n J).mp hJ |>.1
  let s : Finset ℝ := hJ.2.2.choose
  have hs := hJ.2.2.choose_spec
  let emb : Fin (n + 1) ↪o ℝ := s.orderEmbOfCardLe hs.2
  let t : Fin (n + 1) → ℝ := emb
  have ht_strict : StrictMono t := emb.strictMono
  have ht_mem : ∀ k : Fin (n + 1), t k ∈ Ico (0 : ℝ) 1 ∧ J (t k) ≠ ⊥ :=
    fun k ↦ hs.1 (t k) (Finset.orderEmbOfCardLe_mem s hs.2 k)
  let x : Fin n → ℝ := fun j ↦ (t j.castSucc + t j.succ) / 2
  have hx_open : x ∈ openLiftedCyclicSimplex n := by
    rw [mem_openLiftedCyclicSimplex_iff]
    refine ⟨fun i j hij ↦ ?_, fun _ ↦ ?_⟩
    · have h1 := ht_strict.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      have h2 := ht_strict (Fin.castSucc_lt_succ (i := i))
      have h3 := ht_strict (Fin.castSucc_lt_succ (i := j))
      dsimp [x]; linarith
    · let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      have h0 := ht_strict (Fin.castSucc_lt_succ (i := (0 : Fin n)))
      have hlast := ht_strict (Fin.castSucc_lt_succ (i := last))
      have hle_last : t last.succ ≤ t (Fin.last n) := ht_strict.monotone (Fin.le_last _)
      have h0_le : t (0 : Fin n).castSucc ≤ t last.castSucc :=
        ht_strict.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.zero_le _))
      have hlast_lt : t (Fin.last n) < 1 := (ht_mem (Fin.last n)).1.2
      have h0_nn : 0 ≤ t (0 : Fin n).castSucc := (ht_mem _).1.1
      change (t last.castSucc + t last.succ) / 2 <
        (t (0 : Fin n).castSucc + t (0 : Fin n).succ) / 2 + 1
      linarith
  have hx_mem : x ∈ liftedCyclicSimplex n := ⟨hx_open.1.monotone, fun hn ↦ (hx_open.2 hn).le⟩
  let y : Fin n → UnitAddCircle := fun j ↦ (x j : UnitAddCircle)
  have hy_mem : y ∈ closedTorusSimplex n := mem_closedTorusSimplex_iff.mpr ⟨x, hx_mem, fun _ ↦ rfl⟩
  have hy_open : y ∈ openTorusSimplex n := mem_openTorusSimplex_iff.mpr ⟨x, hx_open, fun _ ↦ rfl⟩
  have hdiag : n = 1 ∨ y ∉ torusDiag n := by
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · exact Or.inr
        (not_mem_torusDiag_of_mem_openTorusSimplex (by have := NeZero.pos n; omega) hy_open)
  have harc_nbot : ∀ k : Fin n, torusArcMax Kν J y k ≠ ⊥ := fun k ↦ by
    rw [← liftedArcMax_eq_torusArcMax (fun j ↦ (hKν j).2) hJ_per hx_mem hdiag k,
      liftedArcMax_def]
    let r : ℝ := if hk : k.val + 1 < n then t ⟨k.val + 1, by omega⟩ else t 0 + 1
    have hr_arc : r ∈ liftedArc x k := by
      rw [liftedArc_def, mem_Icc]; dsimp only [r]; split_ifs with hk
      · rw [liftedArcEnd_lt' x hk]
        let kp : Fin n := ⟨k.val + 1, hk⟩
        have hk_eq : k.succ = kp.castSucc := Fin.ext rfl
        have hlt1 : t k.castSucc < t kp.castSucc :=
          hk_eq ▸ ht_strict (Fin.castSucc_lt_succ (i := k))
        have hlt2 : t kp.castSucc < t kp.succ := ht_strict (Fin.castSucc_lt_succ (i := kp))
        change (t k.castSucc + t k.succ) / 2 ≤ t kp.castSucc ∧
          t kp.castSucc ≤ (t kp.castSucc + t kp.succ) / 2
        rw [hk_eq]
        exact ⟨by linarith, by linarith⟩
      · have hnot : ¬ (k.val + 1 < n) := hk
        rw [liftedArcEnd_last' x hnot]
        have h0_lt := ht_strict (Fin.castSucc_lt_succ (i := (0 : Fin n)))
        have htk : t k.succ ≤ 1 := ((ht_strict.monotone (Fin.le_last _)).trans
          (ht_mem (Fin.last n)).1.2.le)
        have hle_k : t k.castSucc ≤ 1 := (ht_strict (Fin.castSucc_lt_succ (i := k))).le.trans htk
        have h0_nn : 0 ≤ t (0 : Fin n).castSucc := (ht_mem _).1.1
        change (t k.castSucc + t k.succ) / 2 ≤ t (0 : Fin n).castSucc + 1 ∧
          t (0 : Fin n).castSucc + 1 ≤ (t (0 : Fin n).castSucc + t (0 : Fin n).succ) / 2 + 1
        exact ⟨by linarith, by linarith⟩
    have hr_ne : ∀ j : Fin n, ((r - x j : ℝ) : UnitAddCircle) ≠ 0 := fun j heq ↦ by
      have hx_Ioo : x j ∈ Ioo (0 : ℝ) (0 + 1) := by
        have hlt := ht_strict (Fin.castSucc_lt_succ (i := j))
        dsimp [x]; rw [zero_add]; exact ⟨by linarith [(ht_mem j.castSucc).1.1],
          by linarith [(ht_mem j.succ).1.2]⟩
      by_cases hk : k.val + 1 < n
      · have hr_Ico : r ∈ Ico (0 : ℝ) (0 + 1) := by
          dsimp [r]; simp only [hk, ↓reduceDIte, zero_add]; exact (ht_mem _).1
        have hcoe : (r : UnitAddCircle) = (x j : UnitAddCircle) :=
          sub_eq_zero.mp (by simpa [QuotientAddGroup.mk_sub] using heq)
        have hreq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hr_Ico
          (Ioo_subset_Ico_self hx_Ioo)).mp hcoe
        dsimp [r] at hreq; simp only [hk, ↓reduceDIte] at hreq
        have hlt_j := ht_strict (Fin.castSucc_lt_succ (i := j))
        rcases le_or_gt j.val k.val with hjk | hkj
        · have hle := ht_strict.monotone (Fin.le_def.mpr (by dsimp; omega) :
            j.succ ≤ ⟨k.val + 1, by omega⟩)
          dsimp [x] at hreq; linarith
        · have hle := ht_strict.monotone (Fin.le_def.mpr (by dsimp; omega) :
            ⟨k.val + 1, by omega⟩ ≤ j.castSucc)
          dsimp [x] at hreq; linarith
      · have hr_Ico : r - 1 ∈ Ico (0 : ℝ) (0 + 1) := by
          dsimp [r]; simp only [hk, ↓reduceDIte, add_sub_cancel_right, zero_add]; exact (ht_mem 0).1
        have hcoe : ((r - 1 : ℝ) : UnitAddCircle) = (x j : UnitAddCircle) := by
          rw [QuotientAddGroup.mk_sub, AddCircle.coe_period (1 : ℝ), sub_zero]
          exact sub_eq_zero.mp (by simpa [QuotientAddGroup.mk_sub] using heq)
        have hreq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hr_Ico
          (Ioo_subset_Ico_self hx_Ioo)).mp hcoe
        dsimp [r] at hreq; simp only [hk, ↓reduceDIte, add_sub_cancel_right] at hreq
        have h0j := ht_strict.monotone (Fin.zero_le j.castSucc)
        have hlt_j := ht_strict (Fin.castSucc_lt_succ (i := j))
        dsimp [x] at hreq; linarith
    have hF_nbot : sumTranslates Kν J x r ≠ ⊥ := by
      rw [sumTranslates_apply, EReal.add_ne_bot_iff, pureSumTranslates_apply]
      refine ⟨?_, ?_⟩
      · dsimp [r]; split_ifs
        · exact (ht_mem _).2
        · rw [hJ_per (t 0)]; exact (ht_mem 0).2
      · classical
        have hsum : ∀ u : Finset (Fin n), (∑ j ∈ u, Kν j (r - x j)) ≠ ⊥ := fun u ↦ by
          induction u using Finset.induction with
          | empty => simp
          | @insert a v ha ih =>
            rw [Finset.sum_insert ha, EReal.add_ne_bot_iff]
            exact ⟨(hKν a).ne_bot_of_coe_ne_zero (hr_ne a), ih⟩
        exact hsum Finset.univ
    exact fun hbot ↦ hF_nbot (le_bot_iff.mp ((le_iSup₂ (f := fun s _ ↦ sumTranslates Kν J x s)
      r hr_arc).trans_eq hbot))
  have hinf_nbot : torusMaxInf Kν J y ≠ ⊥ := by
    rw [torusMaxInf_def, ← Finset.inf'_univ_eq_ciInf]
    intro hbot
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k ↦ torusArcMax Kν J y k)
    exact harc_nbot k (hk.symm.trans hbot)
  have hle : torusMaxInf Kν J y ≤ torusMaximin Kν J := by
    rw [torusMaximin_def]; exact le_iSup₂ (f := fun z _ ↦ torusMaxInf Kν J z) y hy_mem
  exact fun hbot ↦ hinf_nbot (le_bot_iff.mp (hle.trans_eq hbot))

/-! ### Minimax and maximin equioscillation for strictly concave singular kernels -/

private lemma weightedKernel_and_field_props {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j)
    {K : ℝ → EReal} (hK : IsPeriodicKernel K) (hKs : IsSingularKernel K)
    {J : ℝ → EReal} (hJ : IsPeriodicFieldFun n J) :
    (∀ j, IsPeriodicKernel (fun s ↦ (ν j : EReal) * K s)) ∧
      (∀ j, IsSingularKernel (fun s ↦ (ν j : EReal) * K s)) ∧
      Function.Periodic J 1 ∧ ∃ B : ℝ, ∀ t : ℝ, J t ≤ (B : EReal) :=
  ⟨fun j ↦ isPeriodicKernel_const_mul (hν j) hK,
    fun j ↦ isSingularKernel_const_mul (hν j) hKs,
    ((isPeriodicFieldFun_def n J).mp hJ).1,
    ⟨hJ.2.1.choose, hJ.2.1.choose_spec⟩⟩

/-- **Toroidal minimax theorem (strictly concave case)**: for positive weights
`ν j > 0`, a singular, strictly concave $1$-periodic kernel `K`, and a $1$-periodic $n$-field `J`,
there exists an open-simplex minimax point `y ∈ openTorusSimplex n` which is equioscillating. -/
theorem exists_torusMinimax_equioscillating_of_strictConcave {n : ℕ} [NeZero n]
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    (hKs : IsSingularKernel K) (hKsc : IsStrictConcaveKernel K)
    {J : ℝ → EReal} (hJ : IsPeriodicFieldFun n J) :
    ∃ y ∈ openTorusSimplex n,
      torusMaxSup (fun j s ↦ (ν j : EReal) * K s) J y =
        torusMinimax (fun j s ↦ (ν j : EReal) * K s) J ∧
      IsTorusEquioscillating (fun j s ↦ (ν j : EReal) * K s) J y := by
  let Kν : Fin n → ℝ → EReal := fun j s ↦ (ν j : EReal) * K s
  obtain ⟨hKν, hKνs, hJ_per, hJ_bdd⟩ := weightedKernel_and_field_props hν hK hKs hJ
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := (isCompact_closedTorusSimplex n).exists_isMinOn
    (nonempty_closedTorusSimplex n) (continuous_torusMaxSup hKν hJ).continuousOn
  have hy₀_eq : torusMaxSup Kν J y₀ = torusMinimax Kν J := by
    rw [torusMinimax_def]
    exact le_antisymm (le_iInf₂ fun y hy ↦ hy₀_min hy) (iInf₂_le y₀ hy₀_mem)
  obtain ⟨w, hw_mem, hw_proj⟩ := mem_closedTorusSimplex_iff.mp hy₀_mem
  have hw_fun : (fun j ↦ (w j : UnitAddCircle)) = y₀ := funext hw_proj
  have hw_sup : liftedMaxSup Kν J w = torusMaxSup Kν J y₀ := by
    rw [liftedMaxSup_eq_torusMaxSup (fun j ↦ (hKν j).2) hJ_per hw_mem, hw_fun]
  have hw_equi : ∀ j k : Fin n, liftedArcMax Kν J w j = liftedArcMax Kν J w k := by
    by_contra hne
    have hnot_all : ∃ j : Fin n, liftedArcMax Kν J w j < liftedMaxSup Kν J w := by
      by_contra hall; push Not at hall; apply hne; intro j k
      have hj : liftedArcMax Kν J w j = liftedMaxSup Kν J w :=
        le_antisymm (by rw [liftedMaxSup_def]; exact le_iSup _ j) (hall j)
      have hk : liftedArcMax Kν J w k = liftedMaxSup Kν J w :=
        le_antisymm (by rw [liftedMaxSup_def]; exact le_iSup _ k) (hall k)
      exact hj.trans hk.symm
    let I : Finset (Fin n) :=
      Finset.univ.filter (fun i ↦ liftedArcMax Kν J w i = liftedMaxSup Kν J w)
    let Jset : Finset (Fin n) := Finset.univ \ I
    have hI : I.Nonempty := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i ↦ liftedArcMax Kν J w i)
      refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [liftedMaxSup_def, ← Finset.sup'_univ_eq_ciSup]; exact hi₀.symm
    have hJset : Jset.Nonempty := by
      obtain ⟨j, hj⟩ := hnot_all
      exact ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [I, hj.ne]⟩⟩
    have hd : Disjoint I Jset := disjoint_sdiff_self_right
    have hu : I ∪ Jset = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hnondeg : ∀ i ∈ I, w i < liftedArcEnd w i := fun i hi ↦ by
      refine lt_of_le_of_ne (le_liftedArcEnd_of_mem hw_mem i) fun heq ↦ ?_
      have hi_eq : liftedArcMax Kν J w i = liftedMaxSup Kν J w := (Finset.mem_filter.mp hi).2
      have hbot : liftedArcMax Kν J w i = ⊥ := by
        rw [liftedArcMax_def, liftedArc_def, ← heq, Icc_self, iSup_singleton,
          sumTranslates_apply, pureSumTranslates_apply]
        have hi_bot : Kν i (w i - w i) = ⊥ := by rw [sub_self]; exact hKνs i
        rw [← Finset.add_sum_erase Finset.univ (fun l ↦ Kν l (w i - w l)) (Finset.mem_univ i),
          hi_bot, EReal.bot_add, EReal.add_bot]
      rw [hbot, hw_sup] at hi_eq
      exact torusMaxSup_ne_bot hKν hJ y₀ hi_eq.symm
    have hnear_j : ∀ j : Fin n, ∃ δ > 0, j ∈ Jset → ∀ w' ∈ liftedCyclicSimplex n,
        (∀ l, |w' l - w l| < δ) → liftedArcMax Kν J w' j < liftedMaxSup Kν J w := fun j ↦ by
      by_cases hj : j ∈ Jset
      · have hj_lt : liftedArcMax Kν J w j < liftedMaxSup Kν J w := by
          have hj_ne : liftedArcMax Kν J w j ≠ liftedMaxSup Kν J w := by simpa [Jset, I] using hj
          exact lt_of_le_of_ne (by rw [liftedMaxSup_def]; exact le_iSup _ j) hj_ne
        obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
          (continuousOn_liftedArcMax_of_singular hKν hKνs hJ_bdd j w hw_mem (Iio_mem_nhds hj_lt))
        refine ⟨δ, hδpos, fun _ w' hw' hdist ↦ hδ ⟨?_, hw'⟩⟩
        rw [Metric.mem_ball, dist_pi_lt_iff hδpos]; exact hdist
      · exact ⟨1, one_pos, fun hmem ↦ absurd hmem hj⟩
    choose δ hδpos hδ using hnear_j
    let ε : ℝ := Jset.inf' hJset δ
    have hε : 0 < ε := (Finset.lt_inf'_iff hJset).mpr fun j _ ↦ hδpos j
    obtain ⟨w', hw'_mem, hw'_dist, _, _, _, _, _, _, _, _, _, _, _, hstrict⟩ :=
      exists_perturbation_lifted hν hK hJ hw_mem hI hJset hd hu hnondeg hε
    obtain ⟨_, _, _, _, hmI, _⟩ := hstrict hKsc
    have hw'_lt : liftedMaxSup Kν J w' < liftedMaxSup Kν J w := by
      rw [liftedMaxSup_def, ← Finset.sup'_univ_eq_ciSup, Finset.sup'_lt_iff]
      intro k _
      by_cases hkI : k ∈ I
      · have hk_eq : liftedArcMax Kν J w k = liftedMaxSup Kν J w := (Finset.mem_filter.mp hkI).2
        have hnbot : liftedArcMax Kν J w k ≠ ⊥ := by
          rw [hk_eq, hw_sup]; exact torusMaxSup_ne_bot hKν hJ y₀
        exact (hmI k hkI hnbot).trans_eq hk_eq
      · have hkJ : k ∈ Jset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkI⟩
        exact hδ k hkJ w' hw'_mem fun l ↦ (hw'_dist l).trans_le (Finset.inf'_le δ hkJ)
    let y' : Fin n → UnitAddCircle := fun l ↦ (w' l : UnitAddCircle)
    have hy'_mem : y' ∈ closedTorusSimplex n :=
      mem_closedTorusSimplex_iff.mpr ⟨w', hw'_mem, fun _ ↦ rfl⟩
    have hy'_lt : torusMaxSup Kν J y' < torusMaxSup Kν J y₀ := by
      rw [← hw_sup, ← liftedMaxSup_eq_torusMaxSup (fun j ↦ (hKν j).2) hJ_per hw'_mem]
      exact hw'_lt
    exact not_lt_of_ge (hy₀_min hy'_mem) hy'_lt
  have hw_val : ∀ k : Fin n, liftedArcMax Kν J w k = torusMaxSup Kν J y₀ := fun k ↦ by
    have h1 : liftedMaxSup Kν J w = liftedArcMax Kν J w k := by
      rw [liftedMaxSup_def]; exact ciSup_eq_of_forall_le_of_forall_lt_exists_gt
        (fun j ↦ (hw_equi j k).le) fun w₁ hw₁ ↦ ⟨k, hw₁⟩
    exact h1.symm.trans hw_sup
  have hw_open : w ∈ openLiftedCyclicSimplex n :=
    isOpenLifted_of_forall_liftedArcMax_ne_bot hKνs hw_mem fun k ↦ by
      rw [hw_val k]; exact torusMaxSup_ne_bot hKν hJ y₀
  have hy₀_open : y₀ ∈ openTorusSimplex n := mem_openTorusSimplex_iff.mpr ⟨w, hw_open, hw_proj⟩
  have hy₀_equi : IsTorusEquioscillating Kν J y₀ := by
    intro j k
    have hdiag : n = 1 ∨ (fun l ↦ (w l : UnitAddCircle)) ∉ torusDiag n := by
      by_cases hn1 : n = 1
      · exact Or.inl hn1
      · exact Or.inr (hw_fun ▸ not_mem_torusDiag_of_mem_openTorusSimplex (by
          have := NeZero.pos n; omega) hy₀_open)
    have hj := liftedArcMax_eq_torusArcMax (fun l ↦ (hKν l).2) hJ_per hw_mem hdiag j
    have hk := liftedArcMax_eq_torusArcMax (fun l ↦ (hKν l).2) hJ_per hw_mem hdiag k
    rw [hw_fun] at hj hk
    rw [← hj, ← hk, hw_equi j k]
  exact ⟨y₀, hy₀_open, hy₀_eq, hy₀_equi⟩

/-- **Toroidal maximin theorem (strictly concave case)**: for positive weights
`ν j > 0`, a singular, strictly concave $1$-periodic kernel `K`, and a $1$-periodic $n$-field `J`,
there exists an open-simplex maximin point `y ∈ openTorusSimplex n` which is equioscillating. -/
theorem exists_torusMaximin_equioscillating_of_strictConcave {n : ℕ} [NeZero n]
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    (hKs : IsSingularKernel K) (hKsc : IsStrictConcaveKernel K)
    {J : ℝ → EReal} (hJ : IsPeriodicFieldFun n J) :
    ∃ y ∈ openTorusSimplex n,
      torusMaxInf (fun j s ↦ (ν j : EReal) * K s) J y =
        torusMaximin (fun j s ↦ (ν j : EReal) * K s) J ∧
      IsTorusEquioscillating (fun j s ↦ (ν j : EReal) * K s) J y := by
  let Kν : Fin n → ℝ → EReal := fun j s ↦ (ν j : EReal) * K s
  obtain ⟨hKν, hKνs, hJ_per, hJ_bdd⟩ := weightedKernel_and_field_props hν hK hKs hJ
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := (isCompact_closedTorusSimplex n).exists_isMaxOn
    (nonempty_closedTorusSimplex n) (continuousOn_torusMaxInf_of_singular hKν hKνs hJ_per hJ_bdd)
  have hz₀_eq : torusMaxInf Kν J z₀ = torusMaximin Kν J := by
    rw [torusMaximin_def]
    exact le_antisymm (le_iSup₂ (f := fun z _ ↦ torusMaxInf Kν J z) z₀ hz₀_mem)
      (iSup₂_le fun z hz ↦ hz₀_max hz)
  have hz₀_nbot : torusMaxInf Kν J z₀ ≠ ⊥ := by
    rw [hz₀_eq]; exact torusMaximin_ne_bot hν hK hJ
  have hz₀_open : z₀ ∈ openTorusSimplex n :=
    mem_openTorusSimplex_of_forall_torusArcMax_ne_bot hKνs hz₀_mem fun k hbot ↦ hz₀_nbot <| by
      rw [torusMaxInf_def]; exact le_bot_iff.mp ((iInf_le _ k).trans_eq hbot)
  obtain ⟨w, hw_open, hw_proj⟩ := mem_openTorusSimplex_iff.mp hz₀_open
  have hw_mem : w ∈ liftedCyclicSimplex n := ⟨hw_open.1.monotone, fun hn ↦ (hw_open.2 hn).le⟩
  have hw_fun : (fun j ↦ (w j : UnitAddCircle)) = z₀ := funext hw_proj
  have hdiag_w : n = 1 ∨ (fun l ↦ (w l : UnitAddCircle)) ∉ torusDiag n := by
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · exact Or.inr (hw_fun ▸ not_mem_torusDiag_of_mem_openTorusSimplex (by
        have := NeZero.pos n; omega) hz₀_open)
  have hw_arc_eq : ∀ k : Fin n, liftedArcMax Kν J w k = torusArcMax Kν J z₀ k := fun k ↦ by
    have h := liftedArcMax_eq_torusArcMax (fun j ↦ (hKν j).2) hJ_per hw_mem hdiag_w k
    rwa [hw_fun] at h
  have hw_inf : liftedMaxInf Kν J w = torusMaxInf Kν J z₀ := by
    rw [liftedMaxInf_def, torusMaxInf_def]; simp_rw [hw_arc_eq]
  have hw_equi : ∀ j k : Fin n, liftedArcMax Kν J w j = liftedArcMax Kν J w k := by
    by_contra hne
    have hnot_all : ∃ i : Fin n, liftedMaxInf Kν J w < liftedArcMax Kν J w i := by
      by_contra hall; push Not at hall; apply hne; intro j k
      have hj : liftedArcMax Kν J w j = liftedMaxInf Kν J w :=
        le_antisymm (hall j) (by rw [liftedMaxInf_def]; exact iInf_le _ j)
      have hk : liftedArcMax Kν J w k = liftedMaxInf Kν J w :=
        le_antisymm (hall k) (by rw [liftedMaxInf_def]; exact iInf_le _ k)
      exact hj.trans hk.symm
    let Jset : Finset (Fin n) :=
      Finset.univ.filter (fun j ↦ liftedArcMax Kν J w j = liftedMaxInf Kν J w)
    let I : Finset (Fin n) := Finset.univ \ Jset
    have hJset : Jset.Nonempty := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j ↦ liftedArcMax Kν J w j)
      refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [liftedMaxInf_def, ← Finset.inf'_univ_eq_ciInf]; exact hj₀.symm
    have hI : I.Nonempty := by
      obtain ⟨i, hi⟩ := hnot_all
      exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [Jset, hi.ne']⟩⟩
    have hd : Disjoint I Jset := disjoint_sdiff_self_left
    have hu : I ∪ Jset = Finset.univ := Finset.sdiff_union_self_eq_union.trans (by simp)
    have hnondeg : ∀ i ∈ I, w i < liftedArcEnd w i := fun i _ ↦
      lt_liftedArcEnd_of_mem_open hw_open i
    have hnear_i : ∀ i : Fin n, ∃ δ > 0, i ∈ I → ∀ w' ∈ liftedCyclicSimplex n,
        (∀ l, |w' l - w l| < δ) → liftedMaxInf Kν J w < liftedArcMax Kν J w' i := fun i ↦ by
      by_cases hi : i ∈ I
      · have hi_gt : liftedMaxInf Kν J w < liftedArcMax Kν J w i := by
          have hi_ne : liftedArcMax Kν J w i ≠ liftedMaxInf Kν J w := by simpa [I, Jset] using hi
          exact lt_of_le_of_ne (by rw [liftedMaxInf_def]; exact iInf_le _ i) hi_ne.symm
        obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
          (continuousOn_liftedArcMax_of_singular hKν hKνs hJ_bdd i w hw_mem (Ioi_mem_nhds hi_gt))
        refine ⟨δ, hδpos, fun _ w' hw' hdist ↦ hδ ⟨?_, hw'⟩⟩
        rw [Metric.mem_ball, dist_pi_lt_iff hδpos]; exact hdist
      · exact ⟨1, one_pos, fun hmem ↦ absurd hmem hi⟩
    choose δ hδpos hδ using hnear_i
    let ε : ℝ := I.inf' hI δ
    have hε : 0 < ε := (Finset.lt_inf'_iff hI).mpr fun i _ ↦ hδpos i
    obtain ⟨w', hw'_mem, hw'_dist, _, _, hdeg, _, _, _, _, _, _, _, _, hstrict⟩ :=
      exists_perturbation_lifted hν hK hJ hw_mem hI hJset hd hu hnondeg hε
    obtain ⟨_, _, _, _, _, hmJ⟩ := hstrict hKsc
    have hw'_open : w' ∈ openLiftedCyclicSimplex n :=
      openLifted_of_forall_lt_liftedArcEnd fun l ↦
        hdeg l fun ⟨_, _, _, hweq⟩ ↦ (lt_liftedArcEnd_of_mem_open hw_open l).ne hweq
    have hw'_gt : liftedMaxInf Kν J w < liftedMaxInf Kν J w' := by
      rw [liftedMaxInf_def, liftedMaxInf_def, ← Finset.inf'_univ_eq_ciInf,
        ← Finset.inf'_univ_eq_ciInf, Finset.lt_inf'_iff]
      intro k _
      by_cases hkJ : k ∈ Jset
      · have hk_eq : liftedArcMax Kν J w k =
            Finset.univ.inf' Finset.univ_nonempty (fun j ↦ liftedArcMax Kν J w j) := by
          rw [Finset.inf'_univ_eq_ciInf, ← liftedMaxInf_def]; exact (Finset.mem_filter.mp hkJ).2
        have hnbot : liftedArcMax Kν J w k ≠ ⊥ := by
          rw [hk_eq, Finset.inf'_univ_eq_ciInf, ← liftedMaxInf_def, hw_inf]; exact hz₀_nbot
        exact hk_eq ▸ hmJ k hkJ hnbot
      · have hkI : k ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkJ⟩
        rw [Finset.inf'_univ_eq_ciInf, ← liftedMaxInf_def]
        exact hδ k hkI w' hw'_mem fun l ↦ (hw'_dist l).trans_le (Finset.inf'_le δ hkI)
    let z' : Fin n → UnitAddCircle := fun l ↦ (w' l : UnitAddCircle)
    have hz'_mem : z' ∈ closedTorusSimplex n :=
      mem_closedTorusSimplex_iff.mpr ⟨w', hw'_mem, fun _ ↦ rfl⟩
    have hz'_open : z' ∈ openTorusSimplex n :=
      mem_openTorusSimplex_iff.mpr ⟨w', hw'_open, fun _ ↦ rfl⟩
    have hdiag_w' : n = 1 ∨ (fun l ↦ (w' l : UnitAddCircle)) ∉ torusDiag n := by
      by_cases hn1 : n = 1
      · exact Or.inl hn1
      · exact Or.inr (not_mem_torusDiag_of_mem_openTorusSimplex (by
          have := NeZero.pos n; omega) hz'_open)
    have hz'_inf : torusMaxInf Kν J z' = liftedMaxInf Kν J w' := by
      rw [torusMaxInf_def, liftedMaxInf_def]
      refine iInf_congr fun k ↦ ?_
      exact (liftedArcMax_eq_torusArcMax (fun l ↦ (hKν l).2) hJ_per hw'_mem hdiag_w' k).symm
    have hz'_gt : torusMaxInf Kν J z₀ < torusMaxInf Kν J z' := by
      rw [← hw_inf, hz'_inf]; exact hw'_gt
    exact not_lt_of_ge (hz₀_max hz'_mem) hz'_gt
  have hz₀_equi : IsTorusEquioscillating Kν J z₀ := fun j k ↦ by
    rw [← hw_arc_eq j, ← hw_arc_eq k, hw_equi j k]
  exact ⟨z₀, hz₀_open, hz₀_eq, hz₀_equi⟩

/-! ### Monotone strictification for general singular concave kernels -/

private theorem strictConcaveOn_abs_sin_Ioo :
    StrictConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ |Real.sin (Real.pi * t)|) := by
  have hconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ -Real.sin (Real.pi * t)) := by
    refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 1) ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · intro t ht
      rw [interior_Ioo] at ht
      have hpos : 0 < Real.sin (Real.pi * t) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])
      have hd1 : deriv (fun u ↦ -Real.sin (Real.pi * u)) =
          fun s ↦ -Real.pi * Real.cos (Real.pi * s) := funext fun s ↦ by
        have hm : HasDerivAt (fun u ↦ Real.pi * u) Real.pi s := by
          simpa using (hasDerivAt_id s).const_mul Real.pi
        have hs : HasDerivAt (fun u ↦ -Real.sin (Real.pi * u))
            (-(Real.cos (Real.pi * s) * Real.pi)) s :=
          ((Real.hasDerivAt_sin (Real.pi * s)).comp s hm).neg
        rw [hs.deriv]; ring
      have hd2 : HasDerivAt (fun u ↦ -Real.pi * Real.cos (Real.pi * u))
          (-Real.pi * (-Real.sin (Real.pi * t) * Real.pi)) t := by
        have hm : HasDerivAt (fun u ↦ Real.pi * u) Real.pi t := by
          simpa using (hasDerivAt_id t).const_mul Real.pi
        exact ((Real.hasDerivAt_cos (Real.pi * t)).comp t hm).const_mul (-Real.pi)
      have heq : deriv^[2] (fun u ↦ -Real.sin (Real.pi * u)) t =
          deriv (fun u ↦ -Real.pi * Real.cos (Real.pi * u)) t := by
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hd1]
      rw [heq, hd2.deriv, show -Real.pi * (-Real.sin (Real.pi * t) * Real.pi) =
        Real.pi ^ 2 * Real.sin (Real.pi * t) by ring]
      positivity
  refine ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx' : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  have hy' : 0 < Real.sin (Real.pi * y) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy.1) (by nlinarith [Real.pi_pos, hy.2])
  have hcomb : a • x + b • y ∈ Ioo (0 : ℝ) 1 := (convex_Ioo 0 1) hx hy ha.le hb.le hab
  have hc' : 0 < Real.sin (Real.pi * (a • x + b • y)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hcomb.1)
      (by nlinarith [Real.pi_pos, hcomb.2])
  have h := hconv.2 hx hy hxy ha hb hab
  dsimp only at h ⊢
  rw [abs_of_pos hx', abs_of_pos hy', abs_of_pos hc']
  simp only [smul_eq_mul, mul_neg] at h ⊢
  linarith

private theorem strictConcaveOn_abs_sin_Ioo_neg :
    StrictConcaveOn ℝ (Ioo (-1 : ℝ) 0) (fun t ↦ |Real.sin (Real.pi * t)|) := by
  refine ⟨convex_Ioo (-1) 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx' : -x ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hx.2, by linarith [hx.1]⟩
  have hy' : -y ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hy.2, by linarith [hy.1]⟩
  have h := strictConcaveOn_abs_sin_Ioo.2 hx' hy' (neg_inj.not.mpr hxy) ha hb hab
  have hneg_sin : ∀ u : ℝ, |Real.sin (Real.pi * (-u))| = |Real.sin (Real.pi * u)| := fun u ↦ by
    rw [mul_neg, Real.sin_neg, abs_neg]
  dsimp only at h ⊢
  rw [← hneg_sin x, ← hneg_sin y, ← hneg_sin (a • x + b • y)]
  simp only [smul_eq_mul] at h ⊢
  rwa [show Real.pi * -(a * x + b * y) = Real.pi * (a * -x + b * -y) by ring]

private noncomputable def kernelPerturb (K : ℝ → EReal) (η c t : ℝ) : EReal :=
  K t + ((η * (|Real.sin (Real.pi * t)| - c) : ℝ) : EReal)

private theorem isPeriodicKernel_kernelPerturb {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    {η : ℝ} (hη : 0 < η) (c : ℝ) : IsPeriodicKernel (kernelPerturb K η c) where
  left :=
    { ne_top := fun t ht ↦ EReal.add_ne_top (hK.1.ne_top t ht) (EReal.coe_ne_top _)
      ne_bot_neg := fun t ht ↦
        EReal.add_ne_bot_iff.mpr ⟨hK.1.ne_bot_neg t ht, EReal.coe_ne_bot _⟩
      ne_bot_pos := fun t ht ↦
        EReal.add_ne_bot_iff.mpr ⟨hK.1.ne_bot_pos t ht, EReal.coe_ne_bot _⟩
      concave_neg := by
        have hcongr : EqOn (fun t ↦ (kernelPerturb K η c t).toReal)
            (fun t ↦ (K t).toReal + η * (|Real.sin (Real.pi * t)| - c)) (Ioo (-1 : ℝ) 0) :=
          fun t ht ↦ by
            have hcoe : K t = ((K t).toReal : EReal) :=
              (EReal.coe_toReal (hK.1.ne_top t ⟨ht.1.le, ht.2.le.trans zero_le_one⟩)
                (hK.1.ne_bot_neg t ht)).symm
            dsimp only [kernelPerturb]; nth_rw 1 [hcoe]; rw [← EReal.coe_add, EReal.toReal_coe]
        have hsc : ConcaveOn ℝ (Ioo (-1 : ℝ) 0)
            (fun t ↦ η * (|Real.sin (Real.pi * t)| - c)) := by
          have hsub : ConcaveOn ℝ (Ioo (-1 : ℝ) 0) (fun t ↦ |Real.sin (Real.pi * t)| - c) :=
            ⟨convex_Ioo (-1) 0, fun x hx y hy a b ha hb hab ↦ by
              have h := strictConcaveOn_abs_sin_Ioo_neg.concaveOn.2 hx hy ha hb hab
              simp only [smul_eq_mul] at h ⊢
              have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
              linarith⟩
          exact hsub.smul hη.le
        exact (hK.1.concave_neg.add hsc).congr fun t ht ↦ (hcongr ht).symm
      concave_pos := by
        have hcongr : EqOn (fun t ↦ (kernelPerturb K η c t).toReal)
            (fun t ↦ (K t).toReal + η * (|Real.sin (Real.pi * t)| - c)) (Ioo (0 : ℝ) 1) :=
          fun t ht ↦ by
            have hcoe : K t = ((K t).toReal : EReal) :=
              (EReal.coe_toReal (hK.1.ne_top t ⟨by linarith [ht.1], ht.2.le⟩)
                (hK.1.ne_bot_pos t ht)).symm
            dsimp only [kernelPerturb]; nth_rw 1 [hcoe]; rw [← EReal.coe_add, EReal.toReal_coe]
        have hsc : ConcaveOn ℝ (Ioo (0 : ℝ) 1)
            (fun t ↦ η * (|Real.sin (Real.pi * t)| - c)) := by
          have hsub : ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ |Real.sin (Real.pi * t)| - c) :=
            ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab ↦ by
              have h := strictConcaveOn_abs_sin_Ioo.concaveOn.2 hx hy ha hb hab
              simp only [smul_eq_mul] at h ⊢
              have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
              linarith⟩
          exact hsub.smul hη.le
        exact (hK.1.concave_pos.add hsc).congr fun t ht ↦ (hcongr ht).symm
      continuousAt_zero := by
        have hcont_g :
            Continuous (fun t : ℝ ↦ ((η * (|Real.sin (Real.pi * t)| - c) : ℝ) : EReal)) :=
          EReal.continuous_coe_iff.mpr (by fun_prop)
        exact (EReal.continuousAt_add (Or.inl (hK.1.ne_top 0 (by norm_num)))
          (Or.inr (EReal.coe_ne_top _))).comp
          (hK.1.continuousAt_zero.prodMk hcont_g.continuousAt)
      continuousWithinAt_neg_one := by
        have hcont_g :
            Continuous (fun t : ℝ ↦ ((η * (|Real.sin (Real.pi * t)| - c) : ℝ) : EReal)) :=
          EReal.continuous_coe_iff.mpr (by fun_prop)
        exact (EReal.continuousAt_add (Or.inl (hK.1.ne_top (-1) (by norm_num)))
          (Or.inr (EReal.coe_ne_top _))).comp_continuousWithinAt
          (hK.1.continuousWithinAt_neg_one.prodMk hcont_g.continuousWithinAt)
      continuousWithinAt_one := by
        have hcont_g :
            Continuous (fun t : ℝ ↦ ((η * (|Real.sin (Real.pi * t)| - c) : ℝ) : EReal)) :=
          EReal.continuous_coe_iff.mpr (by fun_prop)
        exact (EReal.continuousAt_add (Or.inl (hK.1.ne_top 1 (by norm_num)))
          (Or.inr (EReal.coe_ne_top _))).comp_continuousWithinAt
          (hK.1.continuousWithinAt_one.prodMk hcont_g.continuousWithinAt) }
  right := fun t ↦ by
    dsimp only [kernelPerturb]
    rw [hK.2 t, show Real.pi * (t + 1) = Real.pi * t + Real.pi by ring,
      Real.sin_add_pi, abs_neg]

private theorem isSingularKernel_kernelPerturb {K : ℝ → EReal}
    (hKs : IsSingularKernel K) (η c : ℝ) : IsSingularKernel (kernelPerturb K η c) := by
  rw [isSingularKernel_iff] at hKs ⊢
  simp [kernelPerturb, hKs]

private theorem isStrictConcaveKernel_kernelPerturb {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    {η : ℝ} (hη : 0 < η) (c : ℝ) : IsStrictConcaveKernel (kernelPerturb K η c) := by
  rw [isStrictConcaveKernel_iff]
  refine ⟨⟨convex_Ioo (-1) 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩,
    ⟨convex_Ioo (0 : ℝ) 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩⟩
  · have hcomb : a • x + b • y ∈ Ioo (-1 : ℝ) 0 := (convex_Ioo (-1) 0) hx hy ha.le hb.le hab
    have htoReal : ∀ t ∈ Ioo (-1 : ℝ) 0, (kernelPerturb K η c t).toReal =
        (K t).toReal + η * (|Real.sin (Real.pi * t)| - c) := fun t ht ↦ by
      have hcoe : K t = ((K t).toReal : EReal) :=
        (EReal.coe_toReal (hK.1.ne_top t ⟨ht.1.le, ht.2.le.trans zero_le_one⟩)
          (hK.1.ne_bot_neg t ht)).symm
      dsimp only [kernelPerturb]; nth_rw 1 [hcoe]; rw [← EReal.coe_add, EReal.toReal_coe]
    dsimp only
    rw [htoReal x hx, htoReal y hy, htoReal _ hcomb]
    have hc1 := hK.1.concave_neg.2 hx hy ha.le hb.le hab
    have hc2 := strictConcaveOn_abs_sin_Ioo_neg.2 hx hy hxy ha hb hab
    dsimp only at hc1 hc2
    simp only [smul_eq_mul] at hc1 hc2 ⊢
    have hm2 : η * (a * |Real.sin (Real.pi * x)| + b * |Real.sin (Real.pi * y)|) <
        η * |Real.sin (Real.pi * (a * x + b * y))| := mul_lt_mul_of_pos_left hc2 hη
    have hcab : (a + b) * c = c := by rw [hab, one_mul]
    nlinarith [mul_add η (a * |Real.sin (Real.pi * x)|) (b * |Real.sin (Real.pi * y)|), hcab]
  · have hcomb : a • x + b • y ∈ Ioo (0 : ℝ) 1 := (convex_Ioo 0 1) hx hy ha.le hb.le hab
    have htoReal : ∀ t ∈ Ioo (0 : ℝ) 1, (kernelPerturb K η c t).toReal =
        (K t).toReal + η * (|Real.sin (Real.pi * t)| - c) := fun t ht ↦ by
      have hcoe : K t = ((K t).toReal : EReal) :=
        (EReal.coe_toReal (hK.1.ne_top t ⟨by linarith [ht.1], ht.2.le⟩)
          (hK.1.ne_bot_pos t ht)).symm
      dsimp only [kernelPerturb]; nth_rw 1 [hcoe]; rw [← EReal.coe_add, EReal.toReal_coe]
    dsimp only
    rw [htoReal x hx, htoReal y hy, htoReal _ hcomb]
    have hc1 := hK.1.concave_pos.2 hx hy ha.le hb.le hab
    have hc2 := strictConcaveOn_abs_sin_Ioo.2 hx hy hxy ha hb hab
    dsimp only at hc1 hc2
    simp only [smul_eq_mul] at hc1 hc2 ⊢
    have hm2 : η * (a * |Real.sin (Real.pi * x)| + b * |Real.sin (Real.pi * y)|) <
        η * |Real.sin (Real.pi * (a * x + b * y))| := mul_lt_mul_of_pos_left hc2 hη
    have hcab : (a + b) * c = c := by rw [hab, one_mul]
    nlinarith [mul_add η (a * |Real.sin (Real.pi * x)|) (b * |Real.sin (Real.pi * y)|), hcab]

private theorem ereal_finset_sum_le_add {ι : Type*} (s : Finset ι) (f g : ι → EReal)
    (δ : ι → ℝ) (h : ∀ i ∈ s, f i ≤ g i + (δ i : EReal)) :
    ∑ i ∈ s, f i ≤ (∑ i ∈ s, g i) + ((∑ i ∈ s, δ i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add]
    calc f a + ∑ i ∈ u, f i
        ≤ (g a + (δ a : EReal)) + ((∑ i ∈ u, g i) + ((∑ i ∈ u, δ i : ℝ) : EReal)) :=
          add_le_add (h a (Finset.mem_insert_self a u))
            (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
      _ = (g a + ∑ i ∈ u, g i) + ((δ a : EReal) + ((∑ i ∈ u, δ i : ℝ) : EReal)) := by
          simp only [add_assoc, add_left_comm]

private theorem kernelPerturb_zero_le_add {K : ℝ → EReal} {η : ℝ} (hη : 0 ≤ η) (t : ℝ) :
    K t ≤ kernelPerturb K η 0 t ∧ kernelPerturb K η 0 t ≤ K t + (η : EReal) := by
  have h0 : 0 ≤ η * |Real.sin (Real.pi * t)| := mul_nonneg hη (abs_nonneg _)
  have h1 : η * |Real.sin (Real.pi * t)| ≤ η :=
    mul_le_of_le_one_right hη (Real.abs_sin_le_one _)
  dsimp only [kernelPerturb]; simp only [sub_zero]
  exact ⟨ereal_le_add_of_nonneg h0, add_le_add le_rfl (EReal.coe_le_coe_iff.mpr h1)⟩

private theorem kernelPerturb_one_le_add {K : ℝ → EReal} {η : ℝ} (hη : 0 ≤ η) (t : ℝ) :
    K t + ((-η : ℝ) : EReal) ≤ kernelPerturb K η 1 t ∧ kernelPerturb K η 1 t ≤ K t := by
  have h1 : -1 ≤ |Real.sin (Real.pi * t)| - 1 := by linarith [abs_nonneg (Real.sin (Real.pi * t))]
  have h2 : |Real.sin (Real.pi * t)| - 1 ≤ 0 := by linarith [Real.abs_sin_le_one (Real.pi * t)]
  dsimp only [kernelPerturb]
  exact ⟨add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by nlinarith)),
    ereal_add_le_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hη h2)⟩

private theorem liftedArcMax_pert_le {n : ℕ} [NeZero n] {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j)
    {K₁ K₂ : ℝ → EReal} (J : ℝ → EReal) (hle : ∀ t, K₁ t ≤ K₂ t) :
    ∀ x k, liftedArcMax (fun j s ↦ (ν j : EReal) * K₁ s) J x k ≤
      liftedArcMax (fun j s ↦ (ν j : EReal) * K₂ s) J x k := by
  intro x k; rw [liftedArcMax_def, liftedArcMax_def]
  refine iSup₂_le fun t ht ↦ (le_iSup₂ (f := fun r _ ↦ _) t ht).trans' ?_
  rw [sumTranslates_apply, sumTranslates_apply, pureSumTranslates_apply, pureSumTranslates_apply]
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦
    ereal_mul_le_mul_left (EReal.coe_nonneg.mpr (hν j).le) (hle _))

private theorem liftedArcMax_pert_monotone_zero {n : ℕ} [NeZero n] {ν : Fin n → ℝ}
    (hν : ∀ j, 0 < ν j) {K : ℝ → EReal} (J : ℝ → EReal) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    ∀ x k, liftedArcMax (fun j s ↦ (ν j : EReal) * kernelPerturb K η₁ 0 s) J x k ≤
      liftedArcMax (fun j s ↦ (ν j : EReal) * kernelPerturb K η₂ 0 s) J x k :=
  liftedArcMax_pert_le hν J fun t ↦ add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by
    simp only [sub_zero]; exact mul_le_mul_of_nonneg_right hη (abs_nonneg _)))

private theorem liftedArcMax_pert_monotone_one {n : ℕ} [NeZero n] {ν : Fin n → ℝ}
    (hν : ∀ j, 0 < ν j) {K : ℝ → EReal} (J : ℝ → EReal) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    ∀ x k, liftedArcMax (fun j s ↦ (ν j : EReal) * kernelPerturb K η₂ 1 s) J x k ≤
      liftedArcMax (fun j s ↦ (ν j : EReal) * kernelPerturb K η₁ 1 s) J x k :=
  liftedArcMax_pert_le hν J fun t ↦ add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by
    have hnonpos : |Real.sin (Real.pi * t)| - 1 ≤ 0 := by
      linarith [Real.abs_sin_le_one (Real.pi * t)]
    exact mul_le_mul_of_nonpos_right hη hnonpos))

private theorem torusMaxSup_pert_bounds {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j)
    {K₁ K₂ : ℝ → EReal} (J : ℝ → EReal) {η : ℝ}
    (hle : ∀ t, K₁ t ≤ K₂ t) (hadd : ∀ t, K₂ t ≤ K₁ t + (η : EReal)) :
    (∀ y, torusMaxSup (fun j s ↦ (ν j : EReal) * K₁ s) J y ≤
      torusMaxSup (fun j s ↦ (ν j : EReal) * K₂ s) J y) ∧
    (∀ y, torusMaxSup (fun j s ↦ (ν j : EReal) * K₂ s) J y ≤
      torusMaxSup (fun j s ↦ (ν j : EReal) * K₁ s) J y +
        ((η * ∑ j : Fin n, ν j : ℝ) : EReal)) := by
  have hmul_le : ∀ j s, (ν j : EReal) * K₁ s ≤ (ν j : EReal) * K₂ s := fun j s ↦
    ereal_mul_le_mul_left (EReal.coe_nonneg.mpr (hν j).le) (hle s)
  have hmul_add : ∀ j s, (ν j : EReal) * K₂ s ≤
      (ν j : EReal) * K₁ s + ((ν j * η : ℝ) : EReal) := fun j s ↦
    (ereal_mul_le_mul_left (EReal.coe_nonneg.mpr (hν j).le) (hadd s)).trans
      (ereal_mul_add_coe_le (hν j).le (K₁ s) η)
  constructor
  · intro y; rw [torusMaxSup_def, torusMaxSup_def]
    refine iSup_le fun t ↦ (le_iSup (fun r ↦ _) t).trans' ?_
    rw [torusSumTranslates_apply, torusSumTranslates_apply, torusPureSumTranslates_apply,
      torusPureSumTranslates_apply]
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hmul_le j _)
  · intro y; rw [torusMaxSup_def, torusMaxSup_def]
    refine iSup_le fun t ↦ ?_
    have hsum := ereal_finset_sum_le_add Finset.univ
      (fun j ↦ (ν j : EReal) * torusFun K₂ (t - y j))
      (fun j ↦ (ν j : EReal) * torusFun K₁ (t - y j))
      (fun j ↦ ν j * η) (fun j _ ↦ hmul_add j _)
    have hS : ∑ j : Fin n, ν j * η = η * ∑ j : Fin n, ν j := by
      rw [← Finset.sum_mul, mul_comm]
    have hle_y : torusSumTranslates (fun j s ↦ (ν j : EReal) * K₁ s) J y t ≤
        ⨆ r : UnitAddCircle, torusSumTranslates (fun j s ↦ (ν j : EReal) * K₁ s) J y r :=
      le_iSup (fun r ↦ torusSumTranslates (fun j s ↦ (ν j : EReal) * K₁ s) J y r) t
    have hK_eq1 : torusPureSumTranslates (fun j s ↦ (ν j : EReal) * K₂ s) y t =
        ∑ j : Fin n, (ν j : EReal) * torusFun K₂ (t - y j) := rfl
    have hK_eq2 : torusPureSumTranslates (fun j s ↦ (ν j : EReal) * K₁ s) y t =
        ∑ j : Fin n, (ν j : EReal) * torusFun K₁ (t - y j) := rfl
    rw [torusSumTranslates_apply, hK_eq1]
    calc torusFun J t + ∑ j : Fin n, (ν j : EReal) * torusFun K₂ (t - y j)
        ≤ torusFun J t + ((∑ j : Fin n, (ν j : EReal) * torusFun K₁ (t - y j)) +
            ((∑ j : Fin n, ν j * η : ℝ) : EReal)) := add_le_add le_rfl hsum
      _ = (torusFun J t + torusPureSumTranslates (fun j s ↦ (ν j : EReal) * K₁ s) y t) +
            ((η * ∑ j : Fin n, ν j : ℝ) : EReal) := by
          rw [hK_eq2, hS, add_assoc]
      _ ≤ (⨆ r : UnitAddCircle, torusSumTranslates (fun j s ↦ (ν j : EReal) * K₁ s) J y r) +
            ((η * ∑ j : Fin n, ν j : ℝ) : EReal) := by
          rw [← torusSumTranslates_apply]; exact add_le_add hle_y le_rfl

private theorem torusMaxInf_pert_bounds {n : ℕ} [NeZero n] {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j)
    {K₁ K₂ : ℝ → EReal} (J : ℝ → EReal) {η : ℝ}
    (hle : ∀ t, K₁ t ≤ K₂ t) (hadd : ∀ t, K₂ t + ((-η : ℝ) : EReal) ≤ K₁ t) :
    (∀ y, torusMaxInf (fun j s ↦ (ν j : EReal) * K₁ s) J y ≤
      torusMaxInf (fun j s ↦ (ν j : EReal) * K₂ s) J y) ∧
    (∀ y, torusMaxInf (fun j s ↦ (ν j : EReal) * K₂ s) J y +
        ((-(η * ∑ j : Fin n, ν j) : ℝ) : EReal) ≤
      torusMaxInf (fun j s ↦ (ν j : EReal) * K₁ s) J y) := by
  have hmul_le : ∀ j s, (ν j : EReal) * K₁ s ≤ (ν j : EReal) * K₂ s := fun j s ↦
    ereal_mul_le_mul_left (EReal.coe_nonneg.mpr (hν j).le) (hle s)
  have hmul_add : ∀ j s, (ν j : EReal) * K₂ s ≤
      (ν j : EReal) * K₁ s + ((ν j * η : ℝ) : EReal) := fun j s ↦ by
    have h1 := ereal_mul_le_mul_left (EReal.coe_nonneg.mpr (hν j).le) (hadd s)
    have h2 : (ν j : EReal) * K₂ s + ((-(ν j * η) : ℝ) : EReal) ≤
        (ν j : EReal) * (K₂ s + ((-η : ℝ) : EReal)) := by
      simpa [mul_neg] using ereal_le_add_coe_mul_le (hν j).le (K₂ s) (-η)
    have h3 : (ν j : EReal) * K₂ s + ((-(ν j * η) : ℝ) : EReal) ≤ (ν j : EReal) * K₁ s :=
      h2.trans h1
    exact ereal_le_add_of_add_neg_le h3
  constructor
  · intro y; rw [torusMaxInf_def, torusMaxInf_def]
    refine iInf_mono fun k ↦ ?_; rw [torusArcMax_def, torusArcMax_def]
    refine iSup₂_le fun t ht ↦ (le_iSup₂ (f := fun r _ ↦ _) t ht).trans' ?_
    rw [torusSumTranslates_apply, torusSumTranslates_apply, torusPureSumTranslates_apply,
      torusPureSumTranslates_apply]
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hmul_le j _)
  · intro y
    have harc : ∀ k : Fin n, torusArcMax (fun j s ↦ (ν j : EReal) * K₂ s) J y k +
        ((-(η * ∑ j : Fin n, ν j) : ℝ) : EReal) ≤
        torusArcMax (fun j s ↦ (ν j : EReal) * K₁ s) J y k := fun k ↦ by
      have hsup : torusArcMax (fun j s ↦ (ν j : EReal) * K₂ s) J y k ≤
          torusArcMax (fun j s ↦ (ν j : EReal) * K₁ s) J y k +
            ((η * ∑ j : Fin n, ν j : ℝ) : EReal) := by
        rw [torusArcMax_def, torusArcMax_def]
        refine iSup₂_le fun t ht ↦ ?_
        have hsum := ereal_finset_sum_le_add Finset.univ
          (fun j ↦ (ν j : EReal) * torusFun K₂ (t - y j))
          (fun j ↦ (ν j : EReal) * torusFun K₁ (t - y j))
          (fun j ↦ ν j * η) (fun j _ ↦ hmul_add j _)
        have hS : ∑ j : Fin n, ν j * η = η * ∑ j : Fin n, ν j := by
          rw [← Finset.sum_mul, mul_comm]
        have hle_t : torusSumTranslates (fun j s ↦ (ν j : EReal) * K₁ s) J y t ≤
            ⨆ r ∈ torusArc y k, torusSumTranslates (fun j s ↦ (ν j : EReal) * K₁ s) J y r :=
          le_iSup₂ (f := fun r _ ↦ torusSumTranslates (fun j s ↦ (ν j : EReal) * K₁ s) J y r)
            t ht
        have hK_eq1 : torusPureSumTranslates (fun j s ↦ (ν j : EReal) * K₁ s) y t =
            ∑ j : Fin n, (ν j : EReal) * torusFun K₁ (t - y j) := rfl
        rw [torusSumTranslates_apply, torusPureSumTranslates_apply]
        calc torusFun J t + ∑ j : Fin n, (ν j : EReal) * torusFun K₂ (t - y j)
            ≤ torusFun J t + ((∑ j : Fin n, (ν j : EReal) * torusFun K₁ (t - y j)) +
                ((∑ j : Fin n, ν j * η : ℝ) : EReal)) := add_le_add le_rfl hsum
          _ = torusSumTranslates (fun j s ↦ (ν j : EReal) * K₁ s) J y t +
                ((η * ∑ j : Fin n, ν j : ℝ) : EReal) := by
              rw [torusSumTranslates_apply, hK_eq1, hS, add_assoc]
          _ ≤ (⨆ r ∈ torusArc y k, torusSumTranslates (fun j s ↦ (ν j : EReal) * K₁ s) J y r) +
                ((η * ∑ j : Fin n, ν j : ℝ) : EReal) := add_le_add hle_t le_rfl
      exact ereal_add_le_add_cancel hsup
    rw [torusMaxInf_def, torusMaxInf_def]
    exact le_iInf fun k ↦ (add_le_add (iInf_le _ k) le_rfl).trans (harc k)

/-- **Toroidal minimax theorem (general singular concave case)**: for
positive weights `ν j > 0`, a singular $1$-periodic kernel `K` (not necessarily strictly concave),
and a $1$-periodic $n$-field `J`, there exists an open-simplex minimax point
`y ∈ openTorusSimplex n` which is equioscillating. -/
theorem exists_torusMinimax_equioscillating {n : ℕ} [NeZero n]
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    (hKs : IsSingularKernel K) {J : ℝ → EReal} (hJ : IsPeriodicFieldFun n J) :
    ∃ y ∈ openTorusSimplex n,
      torusMaxSup (fun j s ↦ (ν j : EReal) * K s) J y =
        torusMinimax (fun j s ↦ (ν j : EReal) * K s) J ∧
      IsTorusEquioscillating (fun j s ↦ (ν j : EReal) * K s) J y := by
  let Kν : Fin n → ℝ → EReal := fun j s ↦ (ν j : EReal) * K s
  obtain ⟨hKν, hKνs, hJ_per, hJ_bdd⟩ := weightedKernel_and_field_props hν hK hKs hJ
  let η : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by dsimp [η]; positivity
  let Kp : ℕ → ℝ → EReal := fun k ↦ kernelPerturb K (η k) 0
  let Kpν : ℕ → Fin n → ℝ → EReal := fun k j s ↦ (ν j : EReal) * Kp k s
  have hKp : ∀ k, IsPeriodicKernel (Kp k) := fun k ↦ isPeriodicKernel_kernelPerturb hK (hη_pos k) 0
  have hKps : ∀ k, IsSingularKernel (Kp k) := fun k ↦ isSingularKernel_kernelPerturb hKs (η k) 0
  have hKpν : ∀ k j, IsPeriodicKernel (Kpν k j) := fun k j ↦
    isPeriodicKernel_const_mul (hν j) (hKp k)
  have hKpνs : ∀ k j, IsSingularKernel (Kpν k j) := fun k j ↦
    isSingularKernel_const_mul (hν j) (hKps k)
  have hsol : ∀ k, ∃ y ∈ openTorusSimplex n,
      torusMaxSup (Kpν k) J y = torusMinimax (Kpν k) J ∧ IsTorusEquioscillating (Kpν k) J y :=
    fun k ↦ exists_torusMinimax_equioscillating_of_strictConcave hν (hKp k) (hKps k)
      (isStrictConcaveKernel_kernelPerturb hK (hη_pos k) 0) hJ
  choose y_seq hy_open hy_min hy_equi using hsol
  have hy_mem : ∀ k, y_seq k ∈ closedTorusSimplex n := fun k ↦ by
    obtain ⟨x, hx, hxy⟩ := mem_openTorusSimplex_iff.mp (hy_open k)
    exact mem_closedTorusSimplex_iff.mpr ⟨x, ⟨hx.1.monotone, fun hn ↦ (hx.2 hn).le⟩, hxy⟩
  choose w_seq hw_slice hw_proj using fun k ↦ exists_lifted_of_closedTorusSimplex (hy_mem k)
  obtain ⟨w_lim, hw_lim_slice, φ, hφ_strict, hwφ⟩ :=
    (isCompact_liftedCyclicSimplex_slice n).isSeqCompact hw_slice
  let y_lim : Fin n → UnitAddCircle := fun j ↦ (w_lim j : UnitAddCircle)
  have hy_lim_mem : y_lim ∈ closedTorusSimplex n :=
    mem_closedTorusSimplex_iff.mpr ⟨w_lim, hw_lim_slice.1, fun _ ↦ rfl⟩
  have hyφ : Tendsto (fun k ↦ y_seq (φ k)) atTop (𝓝 y_lim) := by
    have hcont : Continuous (fun x : Fin n → ℝ ↦ fun j ↦ (x j : UnitAddCircle)) :=
      continuous_pi fun j ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply j)
    have heq : (fun k ↦ y_seq (φ k)) = fun k j ↦ (w_seq (φ k) j : UnitAddCircle) :=
      funext fun k ↦ funext fun j ↦ (hw_proj (φ k) j).symm
    rw [heq]; exact hcont.continuousAt.tendsto.comp hwφ
  let Sν : ℝ := ∑ j : Fin n, ν j
  have hM_eq : torusMaxSup Kν J y_lim = torusMinimax Kν J := by
    refine le_antisymm ?_ (by rw [torusMinimax_def]; exact iInf₂_le y_lim hy_lim_mem)
    have hM_ntop : torusMinimax Kν J ≠ ⊤ := torusMinimax_ne_top hKν hJ
    have hM_nbot : torusMinimax Kν J ≠ ⊥ := torusMinimax_ne_bot hKν hJ
    set M₀ : ℝ := (torusMinimax Kν J).toReal
    have hM₀ : (M₀ : EReal) = torusMinimax Kν J := EReal.coe_toReal hM_ntop hM_nbot
    by_contra! hlt
    obtain ⟨a, ha1, ha2⟩ := EReal.exists_between_coe_real hlt
    have ha_gt : M₀ < a := by rwa [← hM₀, EReal.coe_lt_coe_iff] at ha1
    have hε : 0 < a - M₀ := sub_pos.mpr ha_gt
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (Sν / (a - M₀))
    have hlim_y :
        Tendsto (fun k ↦ torusMaxSup Kν J (y_seq (φ k))) atTop (𝓝 (torusMaxSup Kν J y_lim)) :=
      (continuous_torusMaxSup hKν hJ).continuousAt.tendsto.comp hyφ
    have hle_a : torusMaxSup Kν J y_lim ≤ (a : EReal) := by
      refine le_of_tendsto hlim_y ?_
      filter_upwards [Ici_mem_atTop K₀] with k hk
      have hφk : K₀ ≤ φ k := hk.trans (hφ_strict.id_le k)
      have hηS : η (φ k) * Sν ≤ a - M₀ := by
        have hpos1 : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
        have hle_cast : (K₀ : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hφk
        have hlt1 : Sν / (a - M₀) < (φ k : ℝ) + 1 := hK₀.trans_le (by linarith)
        rw [div_lt_iff₀ hε] at hlt1
        dsimp [η]; rw [one_div_mul_eq_div, div_le_iff₀ hpos1]; linarith
      have hbd := torusMaxSup_pert_bounds hν J
        (fun t ↦ (kernelPerturb_zero_le_add (K := K) (hη_pos (φ k)).le t).1)
        (fun t ↦ (kernelPerturb_zero_le_add (K := K) (hη_pos (φ k)).le t).2)
      have hM_pert :
          torusMinimax (Kpν (φ k)) J ≤ torusMinimax Kν J + ((η (φ k) * Sν : ℝ) : EReal) := by
        rw [torusMinimax_def, torusMinimax_def, ereal_iInf₂_add_coe]
        exact iInf₂_mono fun y _ ↦ hbd.2 y
      calc torusMaxSup Kν J (y_seq (φ k))
          ≤ torusMaxSup (Kpν (φ k)) J (y_seq (φ k)) := hbd.1 (y_seq (φ k))
        _ = torusMinimax (Kpν (φ k)) J := hy_min (φ k)
        _ ≤ torusMinimax Kν J + ((η (φ k) * Sν : ℝ) : EReal) := hM_pert
        _ = ((M₀ + η (φ k) * Sν : ℝ) : EReal) := by rw [← hM₀, ← EReal.coe_add]
        _ ≤ (a : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
    exact absurd (ha2.trans_le hle_a) (lt_irrefl _)
  have hM_val_ntop : torusMaxSup Kν J y_lim ≠ ⊤ := hM_eq ▸ torusMinimax_ne_top hKν hJ
  have hM_val_nbot : torusMaxSup Kν J y_lim ≠ ⊥ := torusMaxSup_ne_bot hKν hJ y_lim
  have hw_equi : ∀ j : Fin n, liftedArcMax Kν J w_lim j = torusMaxSup Kν J y_lim := fun j ↦ by
    have hj_le : liftedArcMax Kν J w_lim j ≤ torusMaxSup Kν J y_lim := by
      rw [← liftedMaxSup_eq_torusMaxSup (fun l ↦ (hKν l).2) hJ_per hw_lim_slice.1, liftedMaxSup_def]
      exact le_iSup _ j
    refine le_antisymm hj_le ?_
    by_contra! hj_lt
    have hlim_pt : ∃ k₀ : ℕ, liftedArcMax (Kpν (φ k₀)) J w_lim j < torusMaxSup Kν J y_lim := by
      have hbd_arc : ∀ k, liftedArcMax (Kpν k) J w_lim j ≤
          liftedArcMax Kν J w_lim j + ((η k * Sν : ℝ) : EReal) := fun k ↦ by
        rw [liftedArcMax_def, liftedArcMax_def]
        refine iSup₂_le fun t ht ↦ ?_
        have hsum_add : pureSumTranslates (Kpν k) w_lim t ≤
            pureSumTranslates Kν w_lim t + ((η k * Sν : ℝ) : EReal) := by
          rw [pureSumTranslates_apply, pureSumTranslates_apply]
          have h1 := ereal_finset_sum_le_add Finset.univ
            (fun l ↦ (ν l : EReal) * Kp k (t - w_lim l))
            (fun l ↦ (ν l : EReal) * K (t - w_lim l))
            (fun l ↦ ν l * η k) (fun l _ ↦
              (ereal_mul_le_mul_left (EReal.coe_nonneg.mpr (hν l).le)
                (kernelPerturb_zero_le_add (K := K) (hη_pos k).le _).2).trans
                (ereal_mul_add_coe_le (hν l).le (K _) _))
          rwa [show (∑ l : Fin n, ν l * η k) = η k * Sν by rw [← Finset.sum_mul, mul_comm]] at h1
        have hle_w : sumTranslates Kν J w_lim t ≤ liftedArcMax Kν J w_lim j := by
          rw [liftedArcMax_def]; exact le_iSup₂ (f := fun s _ ↦ sumTranslates Kν J w_lim s) t ht
        calc sumTranslates (Kpν k) J w_lim t
            = J t + pureSumTranslates (Kpν k) w_lim t := sumTranslates_apply _ _ _ _
          _ ≤ J t + (pureSumTranslates Kν w_lim t + ((η k * Sν : ℝ) : EReal)) :=
              add_le_add le_rfl hsum_add
          _ = sumTranslates Kν J w_lim t + ((η k * Sν : ℝ) : EReal) := by
              rw [sumTranslates_apply, add_assoc]
          _ ≤ liftedArcMax Kν J w_lim j + ((η k * Sν : ℝ) : EReal) := add_le_add hle_w le_rfl
      obtain ⟨c, hcj, hcM⟩ := EReal.exists_between_coe_real hj_lt
      have hM_r : (c : EReal) < torusMaxSup Kν J y_lim := hcM
      rcases eq_or_ne (liftedArcMax Kν J w_lim j) ⊥ with hbot | hnbot
      · refine ⟨0, (hbd_arc (φ 0)).trans_lt ?_⟩
        rw [hbot, EReal.bot_add]; exact bot_lt_iff_ne_bot.mpr hM_val_nbot
      · have hj_nt : liftedArcMax Kν J w_lim j ≠ ⊤ :=
          ne_top_of_le_ne_top hM_val_ntop hj_le
        set L₀ := (liftedArcMax Kν J w_lim j).toReal
        have hL₀ : (L₀ : EReal) = liftedArcMax Kν J w_lim j := EReal.coe_toReal hj_nt hnbot
        have hcL : L₀ < c := EReal.coe_lt_coe_iff.mp (hL₀.symm ▸ hcj)
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt (Sν / (c - L₀))
        have hφk : k₀ ≤ φ k₀ := hφ_strict.id_le k₀
        have hpos1 : (0 : ℝ) < (φ k₀ : ℝ) + 1 := by positivity
        have hle_cast : (k₀ : ℝ) ≤ (φ k₀ : ℝ) := Nat.cast_le.mpr hφk
        have hlt1 : Sν / (c - L₀) < (φ k₀ : ℝ) + 1 := hk₀.trans_le (by linarith)
        rw [div_lt_iff₀ (sub_pos.mpr hcL)] at hlt1
        have hηS : η (φ k₀) * Sν < c - L₀ := by
          dsimp [η]; rw [one_div_mul_eq_div, div_lt_iff₀ hpos1]; linarith
        refine ⟨k₀, (hbd_arc (φ k₀)).trans_lt ?_⟩
        calc liftedArcMax Kν J w_lim j + ((η (φ k₀) * Sν : ℝ) : EReal)
            = ((L₀ + η (φ k₀) * Sν : ℝ) : EReal) := by rw [← hL₀, ← EReal.coe_add]
          _ < (c : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
          _ < torusMaxSup Kν J y_lim := hM_r
    obtain ⟨k₀, hk₀_lt⟩ := hlim_pt
    have hcont := continuousOn_liftedArcMax_of_singular (hKpν (φ k₀)) (hKpνs (φ k₀)) hJ_bdd j
      w_lim hw_lim_slice.1 (Iio_mem_nhds hk₀_lt)
    have hwithin : Tendsto (fun k ↦ w_seq (φ k)) atTop (𝓝[liftedCyclicSimplex n] w_lim) :=
      tendsto_nhdsWithin_iff.mpr ⟨hwφ, Eventually.of_forall fun k ↦ (hw_slice (φ k)).1⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hwithin hcont)
    let k := max k₀ N
    have hk_le : k₀ ≤ k := le_max_left k₀ N
    have hN_le : N ≤ k := le_max_right k₀ N
    have hmono_k : η (φ k) ≤ η (φ k₀) := by
      dsimp [η]; refine one_div_le_one_div_of_le (by positivity) ?_
      have := hφ_strict.monotone hk_le; exact_mod_cast Nat.add_le_add_right this 1
    have hdiag_k : n = 1 ∨ y_seq (φ k) ∉ torusDiag n := by
      by_cases hn1 : n = 1
      · exact Or.inl hn1
      · exact Or.inr (not_mem_torusDiag_of_mem_openTorusSimplex (by
          have := NeZero.pos n; omega) (hy_open (φ k)))
    have harc_eq_w : liftedArcMax (Kpν (φ k)) J (w_seq (φ k)) j =
        torusArcMax (Kpν (φ k)) J (y_seq (φ k)) j := by
      have h := liftedArcMax_eq_torusArcMax (fun l ↦ (hKpν (φ k) l).2) hJ_per
        (hw_slice (φ k)).1 (by
          rcases hdiag_k with rfl | hnd
          · exact Or.inl rfl
          · exact Or.inr (by rwa [show (fun l ↦ (w_seq (φ k) l : UnitAddCircle)) = y_seq (φ k)
              from funext (hw_proj (φ k))])) j
      rwa [show (fun l ↦ (w_seq (φ k) l : UnitAddCircle)) = y_seq (φ k) from
        funext (hw_proj (φ k))] at h
    have hsup_eq_arc : torusArcMax (Kpν (φ k)) J (y_seq (φ k)) j =
        torusMaxSup (Kpν (φ k)) J (y_seq (φ k)) := by
      rw [torusMaxSup_eq_iSup_torusArcMax _ J (hy_mem (φ k)), ← Finset.sup'_univ_eq_ciSup]
      exact le_antisymm
        (Finset.le_sup' (fun i ↦ torusArcMax (Kpν (φ k)) J (y_seq (φ k)) i) (Finset.mem_univ j))
        (Finset.sup'_le _ _ fun i _ ↦ (hy_equi (φ k) i j).le)
    have hlt_chain : torusMaxSup (Kpν (φ k)) J (y_seq (φ k)) < torusMaxSup Kν J y_lim := by
      rw [← hsup_eq_arc, ← harc_eq_w]
      exact (liftedArcMax_pert_monotone_zero hν J hmono_k (w_seq (φ k)) j).trans_lt (hN k hN_le)
    have hge_chain : torusMaxSup Kν J y_lim ≤ torusMaxSup (Kpν (φ k)) J (y_seq (φ k)) := by
      have h1 : torusMaxSup Kν J y_lim = torusMinimax Kν J := hM_eq
      have h2 : torusMinimax Kν J ≤ torusMaxSup Kν J (y_seq (φ k)) := by
        rw [torusMinimax_def]; exact iInf₂_le (y_seq (φ k)) (hy_mem (φ k))
      have h3 := (torusMaxSup_pert_bounds hν J
        (fun t ↦ (kernelPerturb_zero_le_add (K := K) (hη_pos (φ k)).le t).1)
        (fun t ↦ (kernelPerturb_zero_le_add (K := K) (hη_pos (φ k)).le t).2)).1 (y_seq (φ k))
      exact h1.symm ▸ h2.trans h3
    exact not_lt_of_ge hge_chain hlt_chain
  have hw_open : w_lim ∈ openLiftedCyclicSimplex n :=
    isOpenLifted_of_forall_liftedArcMax_ne_bot hKνs hw_lim_slice.1 fun k ↦ by
      rw [hw_equi k]; exact hM_val_nbot
  have hy_lim_open : y_lim ∈ openTorusSimplex n :=
    mem_openTorusSimplex_iff.mpr ⟨w_lim, hw_open, fun _ ↦ rfl⟩
  have hy_lim_equi : IsTorusEquioscillating Kν J y_lim := fun j k ↦ by
    have hdiag : n = 1 ∨ y_lim ∉ torusDiag n := by
      by_cases hn1 : n = 1
      · exact Or.inl hn1
      · exact Or.inr (not_mem_torusDiag_of_mem_openTorusSimplex (by
          have := NeZero.pos n; omega) hy_lim_open)
    have hj := liftedArcMax_eq_torusArcMax (fun l ↦ (hKν l).2) hJ_per hw_lim_slice.1 hdiag j
    have hk := liftedArcMax_eq_torusArcMax (fun l ↦ (hKν l).2) hJ_per hw_lim_slice.1 hdiag k
    rw [← hj, ← hk, hw_equi j, hw_equi k]
  exact ⟨y_lim, hy_lim_open, hM_eq, hy_lim_equi⟩

/-- **Toroidal maximin theorem (general singular concave case)**: for
positive weights `ν j > 0`, a singular $1$-periodic kernel `K` (not necessarily strictly concave),
and a $1$-periodic $n$-field `J`, there exists an open-simplex maximin point
`y ∈ openTorusSimplex n` which is equioscillating. -/
theorem exists_torusMaximin_equioscillating {n : ℕ} [NeZero n]
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    (hKs : IsSingularKernel K) {J : ℝ → EReal} (hJ : IsPeriodicFieldFun n J) :
    ∃ y ∈ openTorusSimplex n,
      torusMaxInf (fun j s ↦ (ν j : EReal) * K s) J y =
        torusMaximin (fun j s ↦ (ν j : EReal) * K s) J ∧
      IsTorusEquioscillating (fun j s ↦ (ν j : EReal) * K s) J y := by
  let Kν : Fin n → ℝ → EReal := fun j s ↦ (ν j : EReal) * K s
  obtain ⟨hKν, hKνs, hJ_per, hJ_bdd⟩ := weightedKernel_and_field_props hν hK hKs hJ
  let η : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by dsimp [η]; positivity
  let Km : ℕ → ℝ → EReal := fun k ↦ kernelPerturb K (η k) 1
  let Kmν : ℕ → Fin n → ℝ → EReal := fun k j s ↦ (ν j : EReal) * Km k s
  have hKm : ∀ k, IsPeriodicKernel (Km k) := fun k ↦ isPeriodicKernel_kernelPerturb hK (hη_pos k) 1
  have hKms : ∀ k, IsSingularKernel (Km k) := fun k ↦ isSingularKernel_kernelPerturb hKs (η k) 1
  have hKmν : ∀ k j, IsPeriodicKernel (Kmν k j) := fun k j ↦
    isPeriodicKernel_const_mul (hν j) (hKm k)
  have hKmνs : ∀ k j, IsSingularKernel (Kmν k j) := fun k j ↦
    isSingularKernel_const_mul (hν j) (hKms k)
  have hsol : ∀ k, ∃ y ∈ openTorusSimplex n,
      torusMaxInf (Kmν k) J y = torusMaximin (Kmν k) J ∧ IsTorusEquioscillating (Kmν k) J y :=
    fun k ↦ exists_torusMaximin_equioscillating_of_strictConcave hν (hKm k) (hKms k)
      (isStrictConcaveKernel_kernelPerturb hK (hη_pos k) 1) hJ
  choose z_seq hz_open hz_max hz_equi using hsol
  have hz_mem : ∀ k, z_seq k ∈ closedTorusSimplex n := fun k ↦ by
    obtain ⟨x, hx, hxy⟩ := mem_openTorusSimplex_iff.mp (hz_open k)
    exact mem_closedTorusSimplex_iff.mpr ⟨x, ⟨hx.1.monotone, fun hn ↦ (hx.2 hn).le⟩, hxy⟩
  choose w_seq hw_slice hw_proj using fun k ↦ exists_lifted_of_closedTorusSimplex (hz_mem k)
  obtain ⟨w_lim, hw_lim_slice, φ, hφ_strict, hwφ⟩ :=
    (isCompact_liftedCyclicSimplex_slice n).isSeqCompact hw_slice
  let z_lim : Fin n → UnitAddCircle := fun j ↦ (w_lim j : UnitAddCircle)
  have hz_lim_mem : z_lim ∈ closedTorusSimplex n :=
    mem_closedTorusSimplex_iff.mpr ⟨w_lim, hw_lim_slice.1, fun _ ↦ rfl⟩
  have hzφ : Tendsto (fun k ↦ z_seq (φ k)) atTop (𝓝 z_lim) := by
    have hcont : Continuous (fun x : Fin n → ℝ ↦ fun j ↦ (x j : UnitAddCircle)) :=
      continuous_pi fun j ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply j)
    have heq : (fun k ↦ z_seq (φ k)) = fun k j ↦ (w_seq (φ k) j : UnitAddCircle) :=
      funext fun k ↦ funext fun j ↦ (hw_proj (φ k) j).symm
    rw [heq]; exact hcont.continuousAt.tendsto.comp hwφ
  let Sν : ℝ := ∑ j : Fin n, ν j
  have hm_eq : torusMaxInf Kν J z_lim = torusMaximin Kν J := by
    refine le_antisymm
      (by rw [torusMaximin_def]
          exact le_iSup₂ (f := fun z _ ↦ torusMaxInf Kν J z) z_lim hz_lim_mem) ?_
    have hm_ntop : torusMaximin Kν J ≠ ⊤ := torusMaximin_ne_top hKν hJ_bdd
    have hm_nbot : torusMaximin Kν J ≠ ⊥ := torusMaximin_ne_bot hν hK hJ
    set m₀ : ℝ := (torusMaximin Kν J).toReal
    have hm₀ : (m₀ : EReal) = torusMaximin Kν J := EReal.coe_toReal hm_ntop hm_nbot
    by_contra! hlt
    obtain ⟨b, hb1, hb2⟩ := EReal.exists_between_coe_real hlt
    have hb_lt : b < m₀ := by rwa [← hm₀, EReal.coe_lt_coe_iff] at hb2
    have hε : 0 < m₀ - b := sub_pos.mpr hb_lt
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (Sν / (m₀ - b))
    have hlim_z :
        Tendsto (fun k ↦ torusMaxInf Kν J (z_seq (φ k))) atTop (𝓝 (torusMaxInf Kν J z_lim)) :=
      (continuousOn_torusMaxInf_of_singular hKν hKνs hJ_per hJ_bdd).continuousWithinAt
        hz_lim_mem |>.tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hzφ, Eventually.of_forall fun k ↦ hz_mem (φ k)⟩)
    have hle_z : (b : EReal) ≤ torusMaxInf Kν J z_lim := by
      refine ge_of_tendsto hlim_z ?_
      filter_upwards [Ici_mem_atTop K₀] with k hk
      have hφk : K₀ ≤ φ k := hk.trans (hφ_strict.id_le k)
      have hηS : η (φ k) * Sν ≤ m₀ - b := by
        have hpos1 : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
        have hle_cast : (K₀ : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hφk
        have hlt1 : Sν / (m₀ - b) < (φ k : ℝ) + 1 := hK₀.trans_le (by linarith)
        rw [div_lt_iff₀ hε] at hlt1
        dsimp [η]; rw [one_div_mul_eq_div, div_le_iff₀ hpos1]; linarith
      have hbd := torusMaxInf_pert_bounds hν J
        (fun t ↦ (kernelPerturb_one_le_add (K := K) (hη_pos (φ k)).le t).2)
        (fun t ↦ (kernelPerturb_one_le_add (K := K) (hη_pos (φ k)).le t).1)
      have hm_pert :
          torusMaximin Kν J + ((-(η (φ k) * Sν) : ℝ) : EReal) ≤ torusMaximin (Kmν (φ k)) J := by
        rw [torusMaximin_def, torusMaximin_def, ereal_iSup₂_add_coe]
        exact iSup₂_mono fun z _ ↦ hbd.2 z
      calc (b : EReal)
          ≤ ((m₀ + -(η (φ k) * Sν) : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
        _ = torusMaximin Kν J + ((-(η (φ k) * Sν) : ℝ) : EReal) := by rw [← hm₀, ← EReal.coe_add]
        _ ≤ torusMaximin (Kmν (φ k)) J := hm_pert
        _ = torusMaxInf (Kmν (φ k)) J (z_seq (φ k)) := (hz_max (φ k)).symm
        _ ≤ torusMaxInf Kν J (z_seq (φ k)) := hbd.1 (z_seq (φ k))
    exact absurd (hle_z.trans_lt hb1) (lt_irrefl _)
  have hm_val_ntop : torusMaxInf Kν J z_lim ≠ ⊤ := hm_eq ▸ torusMaximin_ne_top hKν hJ_bdd
  have hm_val_nbot : torusMaxInf Kν J z_lim ≠ ⊥ := hm_eq ▸ torusMaximin_ne_bot hν hK hJ
  have hz_lim_open : z_lim ∈ openTorusSimplex n :=
    mem_openTorusSimplex_of_forall_torusArcMax_ne_bot hKνs hz_lim_mem fun k hbot ↦ hm_val_nbot <| by
      rw [torusMaxInf_def]; exact le_bot_iff.mp ((iInf_le _ k).trans_eq hbot)
  have hdiag_inf : n = 1 ∨ z_lim ∉ torusDiag n := by
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · exact Or.inr
        (not_mem_torusDiag_of_mem_openTorusSimplex (by have := NeZero.pos n; omega) hz_lim_open)
  have harc_inf_eq : ∀ k : Fin n, liftedArcMax Kν J w_lim k = torusArcMax Kν J z_lim k := fun k ↦ by
    have h := liftedArcMax_eq_torusArcMax (fun l ↦ (hKν l).2) hJ_per hw_lim_slice.1 hdiag_inf k
    exact h
  have hw_equi : ∀ j : Fin n, liftedArcMax Kν J w_lim j = torusMaxInf Kν J z_lim := fun j ↦ by
    have hj_ge : torusMaxInf Kν J z_lim ≤ liftedArcMax Kν J w_lim j := by
      rw [harc_inf_eq j, torusMaxInf_def]; exact iInf_le _ j
    refine le_antisymm ?_ hj_ge
    by_contra! hj_gt
    have hlim_pt : ∃ k₀ : ℕ, torusMaxInf Kν J z_lim < liftedArcMax (Kmν (φ k₀)) J w_lim j := by
      have hbd_arc : ∀ k, liftedArcMax Kν J w_lim j + ((-(η k * Sν) : ℝ) : EReal) ≤
          liftedArcMax (Kmν k) J w_lim j := fun k ↦ by
        have hsup : liftedArcMax Kν J w_lim j ≤
            liftedArcMax (Kmν k) J w_lim j + ((η k * Sν : ℝ) : EReal) := by
          rw [liftedArcMax_def, liftedArcMax_def]
          refine iSup₂_le fun t ht ↦ ?_
          have hadd_p : pureSumTranslates Kν w_lim t ≤
              pureSumTranslates (Kmν k) w_lim t + ((η k * Sν : ℝ) : EReal) := by
            rw [pureSumTranslates_apply, pureSumTranslates_apply]
            have h1 := ereal_finset_sum_le_add Finset.univ
              (fun l ↦ (ν l : EReal) * K (t - w_lim l))
              (fun l ↦ (ν l : EReal) * Km k (t - w_lim l))
              (fun l ↦ ν l * η k) (fun l _ ↦ by
                have hpt := ereal_mul_le_mul_left (EReal.coe_nonneg.mpr (hν l).le)
                  (kernelPerturb_one_le_add (K := K) (hη_pos k).le (t - w_lim l)).1
                have h2 : (ν l : EReal) * K (t - w_lim l) + ((-(ν l * η k) : ℝ) : EReal) ≤
                    (ν l : EReal) * (K (t - w_lim l) + ((-(η k) : ℝ) : EReal)) := by
                  simpa [mul_neg] using ereal_le_add_coe_mul_le (hν l).le (K _) (-η k)
                exact ereal_le_add_of_add_neg_le (h2.trans hpt))
            rwa [show (∑ l : Fin n, ν l * η k) = η k * Sν by rw [← Finset.sum_mul, mul_comm]] at h1
          have hle_w : sumTranslates (Kmν k) J w_lim t ≤ liftedArcMax (Kmν k) J w_lim j := by
            rw [liftedArcMax_def]
            exact le_iSup₂ (f := fun s _ ↦ sumTranslates (Kmν k) J w_lim s) t ht
          calc sumTranslates Kν J w_lim t
              = J t + pureSumTranslates Kν w_lim t := sumTranslates_apply _ _ _ _
            _ ≤ J t + (pureSumTranslates (Kmν k) w_lim t + ((η k * Sν : ℝ) : EReal)) :=
                add_le_add le_rfl hadd_p
            _ = sumTranslates (Kmν k) J w_lim t + ((η k * Sν : ℝ) : EReal) := by
                rw [sumTranslates_apply, add_assoc]
            _ ≤ liftedArcMax (Kmν k) J w_lim j + ((η k * Sν : ℝ) : EReal) :=
                add_le_add hle_w le_rfl
        exact ereal_add_le_add_cancel hsup
      obtain ⟨c, hmc, hcj⟩ := EReal.exists_between_coe_real hj_gt
      have hnt_m : torusMaxInf Kν J z_lim ≠ ⊤ := hm_val_ntop
      have hnb_m : torusMaxInf Kν J z_lim ≠ ⊥ := hm_val_nbot
      have hj_nbot : liftedArcMax Kν J w_lim j ≠ ⊥ :=
        ne_bot_of_gt ((bot_lt_iff_ne_bot.mpr hnb_m).trans hj_gt)
      rcases eq_or_ne (liftedArcMax Kν J w_lim j) ⊤ with htop | hntop
      · refine ⟨0, lt_of_lt_of_le (hmc.trans (EReal.coe_lt_top _)) ?_⟩
        calc ⊤ = ⊤ + ((-(η (φ 0) * Sν) : ℝ) : EReal) := (EReal.top_add_coe _).symm
          _ ≤ liftedArcMax (Kmν (φ 0)) J w_lim j := by rw [← htop]; exact hbd_arc (φ 0)
      · set L₀ := (liftedArcMax Kν J w_lim j).toReal
        have hL₀ : (L₀ : EReal) = liftedArcMax Kν J w_lim j := EReal.coe_toReal hntop hj_nbot
        have hcL : c < L₀ := EReal.coe_lt_coe_iff.mp (hL₀ ▸ hcj)
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt (Sν / (L₀ - c))
        have hφk : k₀ ≤ φ k₀ := hφ_strict.id_le k₀
        have hpos1 : (0 : ℝ) < (φ k₀ : ℝ) + 1 := by positivity
        have hle_cast : (k₀ : ℝ) ≤ (φ k₀ : ℝ) := Nat.cast_le.mpr hφk
        have hlt1 : Sν / (L₀ - c) < (φ k₀ : ℝ) + 1 := hk₀.trans_le (by linarith)
        rw [div_lt_iff₀ (sub_pos.mpr hcL)] at hlt1
        have hηS : η (φ k₀) * Sν < L₀ - c := by
          dsimp [η]; rw [one_div_mul_eq_div, div_lt_iff₀ hpos1]; linarith
        refine ⟨k₀, hmc.trans_le ?_⟩
        calc (c : EReal)
            ≤ ((L₀ + -(η (φ k₀) * Sν) : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
          _ = liftedArcMax Kν J w_lim j + ((-(η (φ k₀) * Sν) : ℝ) : EReal) := by
              rw [← hL₀, ← EReal.coe_add]
          _ ≤ liftedArcMax (Kmν (φ k₀)) J w_lim j := hbd_arc (φ k₀)
    obtain ⟨k₀, hk₀_gt⟩ := hlim_pt
    have hcont := continuousOn_liftedArcMax_of_singular (hKmν (φ k₀)) (hKmνs (φ k₀)) hJ_bdd j
      w_lim hw_lim_slice.1 (Ioi_mem_nhds hk₀_gt)
    have hwithin : Tendsto (fun k ↦ w_seq (φ k)) atTop (𝓝[liftedCyclicSimplex n] w_lim) :=
      tendsto_nhdsWithin_iff.mpr ⟨hwφ, Eventually.of_forall fun k ↦ (hw_slice (φ k)).1⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hwithin hcont)
    let k := max k₀ N
    have hk_le : k₀ ≤ k := le_max_left k₀ N
    have hN_le : N ≤ k := le_max_right k₀ N
    have hmono_k : η (φ k) ≤ η (φ k₀) := by
      dsimp [η]; refine one_div_le_one_div_of_le (by positivity) ?_
      have := hφ_strict.monotone hk_le; exact_mod_cast Nat.add_le_add_right this 1
    have hdiag_k : n = 1 ∨ z_seq (φ k) ∉ torusDiag n := by
      by_cases hn1 : n = 1
      · exact Or.inl hn1
      · exact Or.inr (not_mem_torusDiag_of_mem_openTorusSimplex (by
          have := NeZero.pos n; omega) (hz_open (φ k)))
    have harc_eq_w : liftedArcMax (Kmν (φ k)) J (w_seq (φ k)) j =
        torusArcMax (Kmν (φ k)) J (z_seq (φ k)) j := by
      have h := liftedArcMax_eq_torusArcMax (fun l ↦ (hKmν (φ k) l).2) hJ_per
        (hw_slice (φ k)).1 (by
          rcases hdiag_k with rfl | hnd
          · exact Or.inl rfl
          · exact Or.inr (by rwa [show (fun l ↦ (w_seq (φ k) l : UnitAddCircle)) = z_seq (φ k)
              from funext (hw_proj (φ k))])) j
      rwa [show (fun l ↦ (w_seq (φ k) l : UnitAddCircle)) = z_seq (φ k) from
        funext (hw_proj (φ k))] at h
    have hinf_eq_arc : torusArcMax (Kmν (φ k)) J (z_seq (φ k)) j =
        torusMaxInf (Kmν (φ k)) J (z_seq (φ k)) := by
      rw [torusMaxInf_def, ← Finset.inf'_univ_eq_ciInf]
      exact le_antisymm
        (Finset.le_inf' _ _ fun i _ ↦ (hz_equi (φ k) j i).le)
        (Finset.inf'_le (fun i ↦ torusArcMax (Kmν (φ k)) J (z_seq (φ k)) i)
          (Finset.mem_univ j))
    have hgt_chain : torusMaxInf Kν J z_lim < torusMaxInf (Kmν (φ k)) J (z_seq (φ k)) := by
      rw [← hinf_eq_arc, ← harc_eq_w]
      exact (hN k hN_le).trans_le (liftedArcMax_pert_monotone_one hν J hmono_k (w_seq (φ k)) j)
    have hle_chain : torusMaxInf (Kmν (φ k)) J (z_seq (φ k)) ≤ torusMaxInf Kν J z_lim := by
      have h1 : torusMaxInf (Kmν (φ k)) J (z_seq (φ k)) ≤ torusMaxInf Kν J (z_seq (φ k)) :=
        (torusMaxInf_pert_bounds hν J
          (fun t ↦ (kernelPerturb_one_le_add (K := K) (hη_pos (φ k)).le t).2)
          (fun t ↦ (kernelPerturb_one_le_add (K := K) (hη_pos (φ k)).le t).1)).1 (z_seq (φ k))
      have h2 : torusMaxInf Kν J (z_seq (φ k)) ≤ torusMaximin Kν J := by
        rw [torusMaximin_def]; exact le_iSup₂ (f := fun z _ ↦ torusMaxInf Kν J z) _ (hz_mem (φ k))
      exact h1.trans (h2.trans hm_eq.symm.le)
    exact not_lt_of_ge hle_chain hgt_chain
  have hz_lim_equi : IsTorusEquioscillating Kν J z_lim := fun j k ↦ by
    rw [← harc_inf_eq j, ← harc_inf_eq k, hw_equi j, hw_equi k]
  exact ⟨z_lim, hz_lim_open, hm_eq, hz_lim_equi⟩

end SumOfTranslates
