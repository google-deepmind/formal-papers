/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S7Part1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4b
import Mathlib.Data.Set.Card

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S7`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S7Part1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Function Graph PaperLib.GraphMinor
universe u v
variable {α : Type u} {β : Type v}
namespace Society
variable (S : Society α β)

/-- Doublecross construction from crossed end pairs `(u₀, u₁)` and `(v₀, v₁)` around the middle
increasing subsequence `x ⟨s - 2, _⟩, …, x ⟨s + t - 7, _⟩`. -/
theorem exists_doublecross_of_ends
    {P_set : Set (Graph α β)} (hdisj : S.IsDisjointOmegaPathSet P_set)
    {k s t n : ℕ} (hs : 3 ≤ s) (ht : 4 ≤ t) (hn : 2 * s + t - 7 ≤ n)
    {L : List α} (hL_len : L.length = 2 * k) (hL_cw : S.Ω.IsClockwiseSeq L)
    {R : Fin k → Graph α β} (hR_inj : Function.Injective R) (hR_sub : range R ⊆ P_set)
    {φ : Fin k → Fin k}
    (hR_ends : ∀ i : Fin k, S.IsOmegaPathWithEnds (R i)
      (L[k - 1 - i.val]'(by omega)) (L[k + (φ i).val]'(by omega)))
    (x : Fin n → Fin k) (hx_mono : StrictMono x) (hφx_mono : StrictMono (φ ∘ x))
    (u₀ u₁ : Fin k) (hu_lt : u₀ < u₁) (hu₁_lt : u₁ < x ⟨s - 2, by omega⟩)
    (hφu_lt : φ u₁ < φ u₀) (hφu₀_lt : φ u₀ < φ (x ⟨s - 2, by omega⟩))
    (v₀ v₁ : Fin k) (hv₀_gt : x ⟨n - s + 1, by omega⟩ < v₀) (hv_lt : v₀ < v₁)
    (hφv₁_gt : φ (x ⟨n - s + 1, by omega⟩) < φ v₁) (hφv_lt : φ v₁ < φ v₀) :
    ∃ P_set' ⊆ P_set, P_set'.ncard = t ∧ S.IsDoublecrossTransaction P_set' := by
  let idx (i : Fin t) : Fin k :=
    if i.val = 0 then u₀
    else if i.val = 1 then u₁
    else if hlt : i.val < t - 2 then x ⟨s - 2 + (i.val - 2), by omega⟩
    else if i.val = t - 2 then v₀
    else v₁
  have hidx_0 : ∀ i : Fin t, i.val = 0 → idx i = u₀ := fun i h => by
    dsimp [idx]; split_ifs; rfl
  have hidx_1 : ∀ i : Fin t, i.val = 1 → idx i = u₁ := fun i h => by
    dsimp [idx]; split_ifs <;> first | rfl | omega
  have hidx_mid : ∀ (i : Fin t) (h2 : 2 ≤ i.val) (hlt : i.val < t - 2),
      idx i = x ⟨s - 2 + (i.val - 2), by omega⟩ := fun i h2 hlt => by
    dsimp [idx]; split_ifs <;> first | rfl | omega
  have hidx_t2 : ∀ i : Fin t, i.val = t - 2 → idx i = v₀ := fun i h => by
    dsimp [idx]; split_ifs <;> first | rfl | omega
  have hidx_t1 : ∀ i : Fin t, i.val = t - 1 → idx i = v₁ := fun i h => by
    dsimp [idx]; split_ifs <;> first | rfl | omega
  have hx_bot_lt_v₀ : x ⟨s - 2, by omega⟩ < v₀ := by
    have hle : (⟨s - 2, by omega⟩ : Fin n) ≤ ⟨n - s + 1, by omega⟩ := by
      change s - 2 ≤ n - s + 1; omega
    exact lt_of_le_of_lt (hx_mono.monotone hle) hv₀_gt
  have hu₁_lt_v₀ : u₁ < v₀ := lt_trans hu₁_lt hx_bot_lt_v₀
  have hu₁_lt_v₁ : u₁ < v₁ := lt_trans hu₁_lt_v₀ hv_lt
  have hu₀_lt_v₀ : u₀ < v₀ := lt_trans hu_lt hu₁_lt_v₀
  have hu₀_lt_v₁ : u₀ < v₁ := lt_trans hu_lt hu₁_lt_v₁
  have hx_mid_lt_v₀ : ∀ m : ℕ, (hm : 2 ≤ m) → (hmt : m < t - 2) →
      x ⟨s - 2 + (m - 2), by omega⟩ < v₀ := by
    intro m hm hmt
    have hle : (⟨s - 2 + (m - 2), by omega⟩ : Fin n) ≤ ⟨n - s + 1, by omega⟩ := by
      change s - 2 + (m - 2) ≤ n - s + 1; omega
    exact lt_of_le_of_lt (hx_mono.monotone hle) hv₀_gt
  have hu₁_lt_x_mid : ∀ m : ℕ, (hm : 2 ≤ m) → (hmt : m < t - 2) →
      u₁ < x ⟨s - 2 + (m - 2), by omega⟩ := by
    intro m hm hmt
    have hle : (⟨s - 2, by omega⟩ : Fin n) ≤ ⟨s - 2 + (m - 2), by omega⟩ := by
      change s - 2 ≤ s - 2 + (m - 2); omega
    exact lt_of_lt_of_le hu₁_lt (hx_mono.monotone hle)
  have hφx_mid_lt_v₁ : ∀ m : ℕ, (hm : m < t - 4) → φ (x ⟨s - 2 + m, by omega⟩) < φ v₁ := by
    intro m hm
    have hle : (⟨s - 2 + m, by omega⟩ : Fin n) ≤ ⟨n - s + 1, by omega⟩ := by
      change s - 2 + m ≤ n - s + 1; omega
    exact lt_of_le_of_lt (hφx_mono.monotone hle) hφv₁_gt
  have hidx_mono : StrictMono idx := by
    intro i j hij
    have hij_val : i.val < j.val := hij
    have hi_t : i.val < t := i.isLt
    have hj_t : j.val < t := j.isLt
    by_cases hi0 : i.val = 0
    · rw [hidx_0 i hi0]
      by_cases hj1 : j.val = 1
      · rw [hidx_1 j hj1]; exact hu_lt
      · by_cases hjlt : j.val < t - 2
        · rw [hidx_mid j (by omega) hjlt]
          exact lt_trans hu_lt (hu₁_lt_x_mid j.val (by omega) hjlt)
        · by_cases hj2 : j.val = t - 2
          · rw [hidx_t2 j hj2]; exact hu₀_lt_v₀
          · rw [hidx_t1 j (by omega)]; exact hu₀_lt_v₁
    · by_cases hi1 : i.val = 1
      · rw [hidx_1 i hi1]
        by_cases hjlt : j.val < t - 2
        · rw [hidx_mid j (by omega) hjlt]
          exact hu₁_lt_x_mid j.val (by omega) hjlt
        · by_cases hj2 : j.val = t - 2
          · rw [hidx_t2 j hj2]; exact hu₁_lt_v₀
          · rw [hidx_t1 j (by omega)]; exact hu₁_lt_v₁
      · by_cases hilt : i.val < t - 2
        · rw [hidx_mid i (by omega) hilt]
          by_cases hjlt : j.val < t - 2
          · rw [hidx_mid j (by omega) hjlt]
            exact hx_mono (by change s - 2 + (i.val - 2) < s - 2 + (j.val - 2); omega)
          · by_cases hj2 : j.val = t - 2
            · rw [hidx_t2 j hj2]
              exact hx_mid_lt_v₀ i.val (by omega) hilt
            · rw [hidx_t1 j (by omega)]
              exact lt_trans (hx_mid_lt_v₀ i.val (by omega) hilt) hv_lt
        · rw [hidx_t2 i (by omega), hidx_t1 j (by omega)]
          exact hv_lt
  let P' (i : Fin t) : Graph α β := R (idx i)
  let fa (i : Fin t) : ℕ := k - 1 - (idx i).val
  have hfa_lt : ∀ i : Fin t, fa i < L.length := fun i => by dsimp [fa]; omega
  let a' (i : Fin t) : α := L[fa i]'(hfa_lt i)
  let b' (i : Fin t) : α := L[k + (φ (idx i)).val]'(by omega)
  have hfa_anti : StrictAnti fa := by
    intro i j hij
    have hlt : (idx i).val < (idx j).val := hidx_mono hij
    have := (idx j).isLt
    dsimp [fa]; omega
  have hsub_a : CyclicPerm.IsBoundedSubseq L ((List.ofFn a').reverse) 0 k :=
    CyclicPerm.IsBoundedSubseq.ofFn_reverse_strictAnti L (by omega) fa hfa_lt
      (fun i => Nat.zero_le _) (fun i => by dsimp [fa]; omega) hfa_anti
  let m1 : ℕ := k + (φ (x ⟨s - 2, by omega⟩)).val
  let m2 : ℕ := k + (φ v₁).val
  have h_b10_eq : [b' ⟨1, by omega⟩, b' ⟨0, by omega⟩] =
      [L[k + (φ u₁).val]'(by omega), L[k + (φ u₀).val]'(by omega)] := by
    have h1 : idx ⟨1, by omega⟩ = u₁ := hidx_1 ⟨1, by omega⟩ rfl
    have h0 : idx ⟨0, by omega⟩ = u₀ := hidx_0 ⟨0, by omega⟩ rfl
    simp [b', h1, h0]
  have hsub_b10 : CyclicPerm.IsBoundedSubseq L [b' ⟨1, by omega⟩, b' ⟨0, by omega⟩] k m1 := by
    rw [h_b10_eq]
    refine CyclicPerm.IsBoundedSubseq.pair L (by omega) (by omega)
      (by omega) (by have : (φ u₁).val < (φ u₀).val := hφu_lt; omega)
      (by have : (φ u₀).val < (φ (x ⟨s - 2, by omega⟩)).val := hφu₀_lt; dsimp [m1]; omega)
  let fb_mid (j : Fin (t - 4)) : ℕ := k + (φ (x ⟨s - 2 + j.val, by omega⟩)).val
  have hfb_mid_lt : ∀ j : Fin (t - 4), fb_mid j < L.length := fun j => by dsimp [fb_mid]; omega
  have h_mid_eq : List.ofFn (fun j : Fin (t - 4) => b' ⟨j.val + 2, by omega⟩) =
      List.ofFn (fun j : Fin (t - 4) => L[fb_mid j]'(hfb_mid_lt j)) := by
    congr 1; funext j
    have hj_lt : j.val + 2 < t - 2 := by have := j.isLt; omega
    have hj_idx : idx ⟨j.val + 2, by omega⟩ = x ⟨s - 2 + j.val, by omega⟩ :=
      hidx_mid ⟨j.val + 2, by omega⟩ (by dsimp; omega) hj_lt
    simp [b', hj_idx, fb_mid]
  have hsub_b_mid : CyclicPerm.IsBoundedSubseq L
      (List.ofFn (fun j : Fin (t - 4) => b' ⟨j.val + 2, by omega⟩)) m1 m2 := by
    rw [h_mid_eq]
    refine CyclicPerm.IsBoundedSubseq.ofFn_strictMono L
      (by have hle : (⟨s - 2, by omega⟩ : Fin n) ≤ ⟨n - s + 1, by omega⟩ := by
            change s - 2 ≤ n - s + 1; omega
          have : (φ (x ⟨s - 2, by omega⟩)).val ≤ (φ (x ⟨n - s + 1, by omega⟩)).val :=
            hφx_mono.monotone hle
          have : (φ (x ⟨n - s + 1, by omega⟩)).val < (φ v₁).val := hφv₁_gt
          dsimp [m1, m2]; omega)
      fb_mid hfb_mid_lt (fun j => ?_) (fun j => ?_) (fun i j hij => ?_)
    · have hle : (⟨s - 2, by omega⟩ : Fin n) ≤ ⟨s - 2 + j.val, by omega⟩ := by
        change s - 2 ≤ s - 2 + j.val; omega
      have : (φ (x ⟨s - 2, by omega⟩)).val ≤ (φ (x ⟨s - 2 + j.val, by omega⟩)).val :=
        hφx_mono.monotone hle
      dsimp [m1, fb_mid]; omega
    · have : (φ (x ⟨s - 2 + j.val, by omega⟩)).val < (φ v₁).val := hφx_mid_lt_v₁ j.val j.isLt
      dsimp [m2, fb_mid]; omega
    · have hlt : (⟨s - 2 + i.val, by omega⟩ : Fin n) < ⟨s - 2 + j.val, by omega⟩ := by
        change s - 2 + i.val < s - 2 + j.val; exact Nat.add_lt_add_left hij _
      have : (φ (x ⟨s - 2 + i.val, by omega⟩)).val < (φ (x ⟨s - 2 + j.val, by omega⟩)).val :=
        hφx_mono hlt
      dsimp [fb_mid]; omega
  have h_bt_eq : [b' ⟨t - 1, by omega⟩, b' ⟨t - 2, by omega⟩] =
      [L[k + (φ v₁).val]'(by omega), L[k + (φ v₀).val]'(by omega)] := by
    have ht1 : idx ⟨t - 1, by omega⟩ = v₁ := hidx_t1 ⟨t - 1, by omega⟩ rfl
    have ht2 : idx ⟨t - 2, by omega⟩ = v₀ := hidx_t2 ⟨t - 2, by omega⟩ rfl
    simp [b', ht1, ht2]
  have hsub_bt : CyclicPerm.IsBoundedSubseq L [b' ⟨t - 1, by omega⟩, b' ⟨t - 2, by omega⟩] m2
      (2 * k) := by
    rw [h_bt_eq]
    refine CyclicPerm.IsBoundedSubseq.pair L (by omega) (by omega)
      (by dsimp [m2]; omega) (by have : (φ v₁).val < (φ v₀).val := hφv_lt; omega)
      (by have := (φ v₀).isLt; omega)
  have hcw : S.Ω.IsClockwiseSeq
      ((List.ofFn a').reverse ++
        [b' ⟨1, by omega⟩, b' ⟨0, by omega⟩] ++
        List.ofFn (fun j : Fin (t - 4) => b' ⟨j.val + 2, by omega⟩) ++
        [b' ⟨t - 1, by omega⟩, b' ⟨t - 2, by omega⟩]) :=
    hL_cw.of_isBoundedSubseq (((hsub_a.append hsub_b10).append hsub_b_mid).append hsub_bt)
  have hP'_inj : Function.Injective P' := hR_inj.comp hidx_mono.injective
  have hP'_sub : range P' ⊆ P_set := by
    rintro _ ⟨i, rfl⟩; exact hR_sub ⟨idx i, rfl⟩
  obtain ⟨hsub, hcard, hdc⟩ :=
    S.exists_doublecross_of_isClockwiseSeq hdisj ht P' a' b' hP'_inj hP'_sub
      (fun i => hR_ends (idx i)) hcw
  exact ⟨range P', hsub, hcard, hdc⟩

/-! ## Proof of Theorem (7.1) -/

/-- **Graph Minors IX, (7.1)** (page 59):
"Let $r \ge 2$, $s \ge 3$, $t \ge 4$ be integers. Let $\mathcal{P}$ be a crooked transaction
in $(G, \Omega)$ such that $|\mathcal{P}| \ge (r - 1)(2s + t - 7)$. Then there exists
$\mathcal{P}' \subseteq \mathcal{P}$ such that either* (i) *|\mathcal{P}'| = r and
\mathcal{P}' is a crosscap, or* (ii) *|\mathcal{P}'| = s and \mathcal{P}' is a leap, or*
(iii) *|\mathcal{P}'| = t and \mathcal{P}' is a doublecross." -/
theorem theorem_7_1_proof
    {P_set : Set (Graph α β)}
    {r s t : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ s) (ht : 4 ≤ t)
    (hcrooked : S.IsCrookedTransaction P_set)
    (hcard : (r - 1) * (2 * s + t - 7) ≤ P_set.ncard) :
    ∃ P_set' ⊆ P_set,
      (P_set'.ncard = r ∧ S.IsCrosscapTransaction P_set') ∨
      (P_set'.ncard = s ∧ S.IsLeapTransaction P_set') ∨
      (P_set'.ncard = t ∧ S.IsDoublecrossTransaction P_set') := by
  obtain ⟨A_orig, B_orig, hfence_orig⟩ := hcrooked.1
  have hdisj : S.IsDisjointOmegaPathSet P_set := hfence_orig.1
  let k := P_set.ncard
  have hk_ge : (r - 1) * (2 * s + t - 7) ≤ k := hcard
  have hk_ge2 : 2 ≤ k := by
    have : 1 * 3 ≤ (r - 1) * (2 * s + t - 7) := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨L, hL_len, R, φ, hL_cw, hR_inj, hR_sub, hφ_inj, hφ_surj, hR_ends, hφ_0, hφ_last⟩ :=
    S.exists_clockwise_enumeration_of_crooked hcrooked rfl (by omega)
  rcases exists_decreasing_or_max_increasing hr (by omega : 1 ≤ 2 * s + t - 7) (by omega : 1 ≤ k)
      φ hφ_inj hk_ge with
    ⟨idx, hidx_mono, hφ_anti⟩ |
    ⟨n, hn, x, hx_mono, hφx_mono, hno_before_lt, hno_before_φ, hno_after_gt, hno_after_φ⟩
  · obtain ⟨P_set', hsub, hncard, hcross⟩ :=
      S.exists_crosscap_of_decreasing hdisj hr hL_len hL_cw hR_inj hR_sub hR_ends
        idx hidx_mono hφ_anti
    exact ⟨P_set', hsub, Or.inl ⟨hncard, hcross⟩⟩
  · -- First analyze the bottom end (`x 0` and `x (s - 2)`)
    have hbottom :
        (∃ P_set' ⊆ P_set, P_set'.ncard = s ∧ S.IsLeapTransaction P_set') ∨
        ∃ u₀ u₁ : Fin k, u₀ < u₁ ∧ u₁ < x ⟨s - 2, by omega⟩ ∧
          φ u₁ < φ u₀ ∧ φ u₀ < φ (x ⟨s - 2, by omega⟩) := by
      let q_bot (j : Fin (s - 1)) : Fin k := x ⟨j.val, by omega⟩
      have hq_bot_mono : StrictMono q_bot := fun a b hab =>
        hx_mono (by change a.val < b.val; exact hab)
      have hφq_bot_mono : StrictMono (φ ∘ q_bot) := fun a b hab =>
        hφx_mono (by change a.val < b.val; exact hab)
      rcases eq_or_lt_of_le (Nat.zero_le (x ⟨0, by omega⟩).val) with hx0_eq | hx0_pos
      · -- Case B1: `x 0 = 0`
        have hx0 : x ⟨0, by omega⟩ = ⟨0, by omega⟩ := by ext; dsimp; omega
        have hφx0_pos : 0 < (φ (x ⟨0, by omega⟩)).val := by
          rw [hx0]
          exact Nat.pos_of_ne_zero fun h => hφ_0 (by ext; exact h)
        obtain ⟨p, hp_φ⟩ := hφ_surj ⟨0, by omega⟩
        have hφp_lt : φ p < φ (x ⟨0, by omega⟩) := by
          change (φ p).val < (φ (x ⟨0, by omega⟩)).val
          rw [hp_φ]; exact hφx0_pos
        have hp_gt_x0 : x ⟨0, by omega⟩ < p := hno_before_φ p hφp_lt
        rcases lt_or_ge p (x ⟨s - 2, by omega⟩) with hp_lt_xs | hp_ge_xs
        · refine Or.inr ⟨x ⟨0, by omega⟩, p, hp_gt_x0, hp_lt_xs, hφp_lt, ?_⟩
          exact hφx_mono (by change 0 < s - 2; omega)
        · have hp_gt_xs : x ⟨s - 2, by omega⟩ < p := by
            rcases eq_or_lt_of_le hp_ge_xs with heq | hgt
            · exfalso
              have hle : φ (x ⟨0, by omega⟩) ≤ φ (x ⟨s - 2, by omega⟩) :=
                hφx_mono.monotone (by change 0 ≤ s - 2; omega)
              exact not_lt_of_ge (heq ▸ hle) hφp_lt
            · exact hgt
          exact Or.inl (S.exists_leap_typeB hdisj hs hL_len hL_cw hR_inj hR_sub hR_ends
            q_bot hq_bot_mono hφq_bot_mono p hp_gt_xs hφp_lt)
      · -- Case B2: `0 < x 0`
        let p : Fin k := ⟨0, by omega⟩
        have hp_lt_x0 : p < x ⟨0, by omega⟩ := hx0_pos
        have hφp_gt_x0 : φ (x ⟨0, by omega⟩) < φ p := hno_before_lt p hp_lt_x0
        rcases lt_or_ge (φ p) (φ (x ⟨s - 2, by omega⟩)) with hφp_lt_xs | hφp_ge_xs
        · refine Or.inr ⟨p, x ⟨0, by omega⟩, hp_lt_x0, ?_, hφp_gt_x0, hφp_lt_xs⟩
          exact hx_mono (by change 0 < s - 2; omega)
        · have hφp_gt_xs : φ (x ⟨s - 2, by omega⟩) < φ p := by
            rcases eq_or_lt_of_le hφp_ge_xs with heq | hgt
            · exfalso
              have hle : x ⟨0, by omega⟩ ≤ x ⟨s - 2, by omega⟩ :=
                hx_mono.monotone (by change 0 ≤ s - 2; omega)
              have heq_idx : x ⟨s - 2, by omega⟩ = p := hφ_inj heq
              exact not_lt_of_ge (heq_idx ▸ hle) hp_lt_x0
            · exact hgt
          exact Or.inl (S.exists_leap_typeA hdisj hs hL_len hL_cw hR_inj hR_sub hR_ends
            q_bot hq_bot_mono hφq_bot_mono p hp_lt_x0 hφp_gt_xs)
    rcases hbottom with ⟨P_set', hsub, hncard, hleap⟩ | ⟨u₀, u₁, hu_lt, hu₁_lt, hφu_lt, hφu₀_lt⟩
    · exact ⟨P_set', hsub, Or.inr (Or.inl ⟨hncard, hleap⟩)⟩
    · -- Next analyze the top end (`x (n - s + 1)` and `x (n - 1)`)
      have htop :
          (∃ P_set' ⊆ P_set, P_set'.ncard = s ∧ S.IsLeapTransaction P_set') ∨
          ∃ v₀ v₁ : Fin k, x ⟨n - s + 1, by omega⟩ < v₀ ∧ v₀ < v₁ ∧
            φ (x ⟨n - s + 1, by omega⟩) < φ v₁ ∧ φ v₁ < φ v₀ := by
        let q_top (j : Fin (s - 1)) : Fin k := x ⟨n - s + 1 + j.val, by omega⟩
        have hq_top_mono : StrictMono q_top := fun a b hab =>
          hx_mono (by
            change n - s + 1 + a.val < n - s + 1 + b.val
            exact Nat.add_lt_add_left hab _)
        have hφq_top_mono : StrictMono (φ ∘ q_top) := fun a b hab =>
          hφx_mono (by
            change n - s + 1 + a.val < n - s + 1 + b.val
            exact Nat.add_lt_add_left hab _)
        have hq_top_last : q_top ⟨s - 2, by omega⟩ = x ⟨n - 1, by omega⟩ := by
          dsimp [q_top]; congr 1; ext; dsimp; omega
        have hxn_le : (x ⟨n - 1, by omega⟩).val ≤ k - 1 := by
          have := (x ⟨n - 1, by omega⟩).isLt; omega
        rcases eq_or_lt_of_le hxn_le with hxn_eq | hxn_lt
        · -- Case T1: `x (n - 1) = k - 1`
          have hxn : x ⟨n - 1, by omega⟩ = ⟨k - 1, by omega⟩ := by ext; dsimp; omega
          have hφxn_lt : (φ (x ⟨n - 1, by omega⟩)).val < k - 1 := by
            have hlt_k := (φ (x ⟨n - 1, by omega⟩)).isLt
            have hne : φ (x ⟨n - 1, by omega⟩) ≠ ⟨k - 1, by omega⟩ := by
              rw [hxn]; exact hφ_last
            have hne_val : (φ (x ⟨n - 1, by omega⟩)).val ≠ k - 1 :=
              fun h => hne (by ext; exact h)
            omega
          obtain ⟨p, hp_φ⟩ := hφ_surj ⟨k - 1, by omega⟩
          have hφp_gt : φ (x ⟨n - 1, by omega⟩) < φ p := by
            change (φ (x ⟨n - 1, by omega⟩)).val < (φ p).val
            rw [hp_φ]; exact hφxn_lt
          have hp_lt_xn : p < x ⟨n - 1, by omega⟩ := hno_after_φ p hφp_gt
          rcases lt_or_ge (x ⟨n - s + 1, by omega⟩) p with hp_gt_xns | hp_le_xns
          · refine Or.inr ⟨p, x ⟨n - 1, by omega⟩, hp_gt_xns, hp_lt_xn, ?_, hφp_gt⟩
            exact hφx_mono (by change n - s + 1 < n - 1; omega)
          · have hp_lt_xns : p < x ⟨n - s + 1, by omega⟩ := by
              rcases eq_or_lt_of_le hp_le_xns with heq | hlt
              · exfalso
                have hle : φ (x ⟨n - s + 1, by omega⟩) ≤ φ (x ⟨n - 1, by omega⟩) :=
                  hφx_mono.monotone (by change n - s + 1 ≤ n - 1; omega)
                exact not_lt_of_ge (heq ▸ hle) hφp_gt
              · exact hlt
            have hp_lt_q0 : p < q_top ⟨0, by omega⟩ := by
              simpa [q_top] using hp_lt_xns
            have hφp_gt_qlast : φ (q_top ⟨s - 2, by omega⟩) < φ p := by
              rw [hq_top_last]; exact hφp_gt
            exact Or.inl (S.exists_leap_typeA hdisj hs hL_len hL_cw hR_inj hR_sub hR_ends
              q_top hq_top_mono hφq_top_mono p hp_lt_q0 hφp_gt_qlast)
        · -- Case T2: `x (n - 1) < k - 1`
          let p : Fin k := ⟨k - 1, by omega⟩
          have hp_gt_xn : x ⟨n - 1, by omega⟩ < p := hxn_lt
          have hφp_lt_xn : φ p < φ (x ⟨n - 1, by omega⟩) := hno_after_gt p hp_gt_xn
          rcases lt_or_ge (φ (x ⟨n - s + 1, by omega⟩)) (φ p) with hφp_gt_xns | hφp_le_xns
          · refine Or.inr ⟨x ⟨n - 1, by omega⟩, p, ?_, hp_gt_xn, hφp_gt_xns, hφp_lt_xn⟩
            exact hx_mono (by change n - s + 1 < n - 1; omega)
          · have hφp_lt_xns : φ p < φ (x ⟨n - s + 1, by omega⟩) := by
              rcases eq_or_lt_of_le hφp_le_xns with heq | hlt
              · exfalso
                have hle : x ⟨n - s + 1, by omega⟩ ≤ x ⟨n - 1, by omega⟩ :=
                  hx_mono.monotone (by change n - s + 1 ≤ n - 1; omega)
                have heq_idx : p = x ⟨n - s + 1, by omega⟩ := hφ_inj heq
                exact not_lt_of_ge (heq_idx.symm ▸ hle) hp_gt_xn
              · exact hlt
            have hp_gt_qlast : q_top ⟨s - 2, by omega⟩ < p := by
              rw [hq_top_last]; exact hp_gt_xn
            have hφp_lt_q0 : φ p < φ (q_top ⟨0, by omega⟩) := by
              simpa [q_top] using hφp_lt_xns
            exact Or.inl (S.exists_leap_typeB hdisj hs hL_len hL_cw hR_inj hR_sub hR_ends
              q_top hq_top_mono hφq_top_mono p hp_gt_qlast hφp_lt_q0)
      rcases htop with ⟨P_set', hsub, hncard, hleap⟩ | ⟨v₀, v₁, hv₀_gt, hv_lt, hφv₁_gt, hφv_lt⟩
      · exact ⟨P_set', hsub, Or.inr (Or.inl ⟨hncard, hleap⟩)⟩
      · obtain ⟨P_set', hsub, hncard, hdc⟩ :=
          S.exists_doublecross_of_ends hdisj hs ht hn hL_len hL_cw hR_inj hR_sub hR_ends
            x hx_mono hφx_mono u₀ u₁ hu_lt hu₁_lt hφu_lt hφu₀_lt v₀ v₁ hv₀_gt hv_lt hφv₁_gt hφv_lt
        exact ⟨P_set', hsub, Or.inr (Or.inr ⟨hncard, hdc⟩)⟩

end Society

export Society (theorem_7_1_proof)

end PaperLib.GraphMinor.GM09
