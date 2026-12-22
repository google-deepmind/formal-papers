module

public import PaperLib.NumericalAnalysis.Approximation.Leja.CircleSet

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# $\mathfrak{R}$-Leja Sequences, First-Occurrence Projection, and Chebyshev–Lobatto Prefixes

Reusable infrastructure for real-projected $\mathfrak{R}$-Leja sequences on $[-1, 1]$, their
intrinsic first-occurrence characterization, and exact Chebyshev–Lobatto complete dyadic prefixes:

* `Leja.rLejaIndex`, `Leja.rLejaSeq`, `Leja.IsFirstOccurrenceRealParts`, `Leja.IsRLejaSeq`: real
  projection of disk Leja sequences in order of first occurrence, strict minimality
  `Leja.IsFirstOccurrenceRealParts.forall_lt_ne` and `Leja.rLejaSeq_forall_lt_rLejaIndex_ne`,
  intrinsic equivalence `Leja.isRLejaSeq_iff_firstOccurrence`, positive witness
  `Leja.exists_isRLejaSeq`, and negative witness `Leja.not_isRLejaSeq_const`.
* Exact indexing and Chebyshev–Lobatto prefix structure (`Leja.rLejaIndex_strictMono`,
  `Leja.rLejaSeq_zero`, `Leja.rLejaSeq_one`, `Leja.rLejaSeq_two`, `Leja.rLejaSeq_block_eq`,
  `Leja.IsRLejaSeq.injective`, `Leja.IsRLejaSeq.mem_Icc`, `Leja.rLejaSeq_image_range_eq`,
  `Leja.isRLejaSeq_image_range_eq_chebyshevLobatto`).
-/

public section

namespace Leja

/-! ### 1. $\mathfrak{R}$-Leja sequence indexing and projection -/

/-- Exact disk-sequence index $N(m)$ of the $(m+1)$-th distinct real part of a disk Leja sequence:
$N(0) = 0$, $N(1) = 1$, $N(2) = 2$, and $N(2^r + 1 + k) = 2^{r+1} + k$ for $r \ge 1$,
$0 \le k < 2^r$. -/
def rLejaIndex (m : ℕ) : ℕ :=
  if m ≤ 2 then m
  else
    let r := Nat.log 2 (m - 1)
    2 ^ (r + 1) + (m - (2 ^ r + 1))

/-- Definitional unfolding of `Leja.rLejaIndex`. -/
theorem rLejaIndex_def (m : ℕ) :
    rLejaIndex m =
      if m ≤ 2 then m
      else 2 ^ (Nat.log 2 (m - 1) + 1) + (m - (2 ^ Nat.log 2 (m - 1) + 1)) := by rfl

@[simp, grind =]
theorem rLejaIndex_zero : rLejaIndex 0 = 0 := by rfl

@[simp, grind =]
theorem rLejaIndex_one : rLejaIndex 1 = 1 := by rfl

@[simp, grind =]
theorem rLejaIndex_two : rLejaIndex 2 = 2 := by rfl

/-- On each dyadic block $m = 2^r + 1 + k$ ($r \ge 1$, $k < 2^r$), `rLejaIndex` maps to
$2^{r+1} + k$. -/
@[simp, grind =]
theorem rLejaIndex_block {r k : ℕ} (hr : 1 ≤ r) (hk : k < 2 ^ r) :
    rLejaIndex (2 ^ r + 1 + k) = 2 ^ (r + 1) + k := by
  have hgt : ¬ (2 ^ r + 1 + k ≤ 2) := by
    have : 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr; omega
  have hlog : Nat.log 2 (2 ^ r + 1 + k - 1) = r := by
    rw [show 2 ^ r + 1 + k - 1 = 2 ^ r + k by omega]
    exact (Nat.log_eq_iff (Or.inr ⟨by decide, by have := Nat.two_pow_pos r; omega⟩)).mpr
      ⟨Nat.le_add_right _ _, by rw [pow_succ']; omega⟩
  rw [rLejaIndex_def, ite_eq_right hgt, hlog]
  omega

private lemma exists_block_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    ∃ r k : ℕ, 1 ≤ r ∧ k < 2 ^ r ∧ m = 2 ^ r + 1 + k := by
  set r := Nat.log 2 (m - 1)
  have hm1_ge : 2 ≤ m - 1 := by omega
  have hr1 : 1 ≤ r := Nat.le_log_of_pow_le (by decide) (by simpa using hm1_ge)
  have hlo : 2 ^ r ≤ m - 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : m - 1 < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨r, m - 1 - 2 ^ r, hr1, ?_, by omega⟩
  rw [pow_succ'] at hhi; omega

/-- Real projection of a complex sequence retaining distinct real parts at `rLejaIndex`. -/
def rLejaSeq (z : ℕ → ℂ) (m : ℕ) : ℝ :=
  (z (rLejaIndex m)).re

/-- Definitional unfolding of `Leja.rLejaSeq`. -/
theorem rLejaSeq_def (z : ℕ → ℂ) (m : ℕ) :
    rLejaSeq z m = (z (rLejaIndex m)).re := by rfl

/-- A sequence `p : ℕ → ℝ` is an **$\mathfrak{R}$-Leja sequence** on $[-1, 1]$ if it is the real
projection `rLejaSeq z` of a disk Leja sequence `z : ℕ → ℂ`. -/
def IsRLejaSeq (p : ℕ → ℝ) : Prop :=
  ∃ z : ℕ → ℂ, IsDiskLejaSeq z ∧ p = rLejaSeq z

/-- Definitional characterization of `Leja.IsRLejaSeq`. -/
theorem isRLejaSeq_def (p : ℕ → ℝ) :
    IsRLejaSeq p ↔ ∃ z : ℕ → ℂ, IsDiskLejaSeq z ∧ p = rLejaSeq z := by rfl

/-- Positive witness: at least one $\mathfrak{R}$-Leja sequence exists. -/
theorem exists_isRLejaSeq : ∃ p : ℕ → ℝ, IsRLejaSeq p := by
  obtain ⟨z, hz⟩ := exists_isDiskLejaSeq
  exact ⟨rLejaSeq z, z, hz, rfl⟩

@[simp, grind =]
theorem rLejaSeq_zero {z : ℕ → ℂ} (hz : IsDiskLejaSeq z) : rLejaSeq z 0 = 1 := by
  rw [rLejaSeq_def, rLejaIndex_zero, isDiskLejaSeq_zero hz, Complex.one_re]

@[simp, grind =]
theorem rLejaSeq_one {z : ℕ → ℂ} (hz : IsDiskLejaSeq z) : rLejaSeq z 1 = -1 := by
  rw [rLejaSeq_def, rLejaIndex_one, isDiskLejaSeq_one hz, Complex.neg_re, Complex.one_re]

private lemma re_eq_zero_of_fourth_root_ne_pm_one {w : ℂ} (hw4 : w ^ 4 = 1) (hw1 : w ≠ 1)
    (hwm1 : w ≠ -1) : w.re = 0 := by
  have hsq : w ^ 2 = -1 := by
    have hfac : (w ^ 2 + 1) * (w - 1) * (w + 1) = 0 := by linear_combination hw4
    have h1 : (w ^ 2 + 1) * (w - 1) = 0 :=
      (mul_eq_zero.mp hfac).resolve_right (fun h ↦ hwm1 (eq_neg_of_add_eq_zero_left h))
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hw1))
  have him : 2 * w.re * w.im = 0 := by
    have := congrArg Complex.im hsq
    rw [sq, Complex.mul_im, Complex.neg_im, Complex.one_im] at this; linarith
  rcases mul_eq_zero.mp him with hre | him0
  · linarith
  · exfalso
    have := congrArg Complex.re hsq
    rw [sq, Complex.mul_re, him0, mul_zero, sub_zero, Complex.neg_re, Complex.one_re] at this
    nlinarith [sq_nonneg w.re]

@[simp, grind =]
theorem rLejaSeq_two {z : ℕ → ℂ} (hz : IsDiskLejaSeq z) : rLejaSeq z 2 = 0 := by
  rw [rLejaSeq_def, rLejaIndex_two]
  refine re_eq_zero_of_fourth_root_ne_pm_one
    ((isDiskLejaSeq_mem_image_two_pow_iff hz 2 (z 2)).mp
      (Finset.mem_image_of_mem z (Finset.mem_range.mpr (by decide))))
    (fun h ↦ by have := isDiskLejaSeq_injective hz (h.trans (isDiskLejaSeq_zero hz).symm); omega)
    (fun h ↦ by have := isDiskLejaSeq_injective hz (h.trans (isDiskLejaSeq_one hz).symm); omega)

/-- Exact block formula $p_{2^r + 1 + k} = \mathrm{Re}(z_{2^{r+1} + k})$ for $r \ge 1$ and
$k < 2^r$. -/
theorem rLejaSeq_block_eq (z : ℕ → ℂ) {r k : ℕ} (hr : 1 ≤ r) (hk : k < 2 ^ r) :
    rLejaSeq z (2 ^ r + 1 + k) = (z (2 ^ (r + 1) + k)).re := by
  rw [rLejaSeq_def, rLejaIndex_block hr hk]

/-- Negative witness: no constant sequence is an $\mathfrak{R}$-Leja sequence. -/
theorem not_isRLejaSeq_const (c : ℝ) : ¬ IsRLejaSeq (fun _ ↦ c) := by
  rintro ⟨z, hz, heq⟩
  have h0 := congr_fun heq 0; rw [rLejaSeq_zero hz] at h0
  have h1 := congr_fun heq 1; rw [rLejaSeq_one hz] at h1
  linarith

/-- Every node of an $\mathfrak{R}$-Leja sequence lies in $[-1, 1]$. -/
theorem IsRLejaSeq.mem_Icc {p : ℕ → ℝ} (hp : IsRLejaSeq p) (m : ℕ) :
    p m ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [rLejaSeq_def]
  have hnorm := isDiskLejaSeq_norm_eq_one hz (rLejaIndex m)
  exact abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hnorm)

/-- First-occurrence property: the image of `Finset.range (2^r + 1 + l)` under `rLejaSeq z` equals
the image of `Finset.range (2^(r+1) + l)` under `k ↦ (z k).re` for all $r \ge 1$ and $l \le 2^r$. -/
theorem rLejaSeq_image_range_eq {z : ℕ → ℂ} (hz : IsDiskLejaSeq z) :
    ∀ {r l : ℕ}, 1 ≤ r → l ≤ 2 ^ r →
      (Finset.range (2 ^ r + 1 + l)).image (rLejaSeq z) =
        (Finset.range (2 ^ (r + 1) + l)).image (fun k ↦ (z k).re) := by
  have hbase : (Finset.range 4).image (fun k ↦ (z k).re) =
      (Finset.range 3).image (rLejaSeq z) := by
    have hsub : (Finset.range 3).image (rLejaSeq z) ⊆
        (Finset.range 4).image (fun k ↦ (z k).re) := fun y hy ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range] at hm
      refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
      rw [rLejaSeq_def, rLejaIndex_def, ite_eq_left (by omega)]
    refine le_antisymm ?_ hsub
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by decide), by simp [rLejaSeq_def]⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by decide), by simp [rLejaSeq_def]⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_range.mpr (by decide), by simp [rLejaSeq_def]⟩
    · have hre0 := re_eq_zero_of_fourth_root_ne_pm_one
        ((isDiskLejaSeq_mem_image_two_pow_iff hz 2 (z 3)).mp
          (Finset.mem_image_of_mem z (Finset.mem_range.mpr (by decide))))
        (fun h ↦ by
          have := isDiskLejaSeq_injective hz (h.trans (isDiskLejaSeq_zero hz).symm); omega)
        (fun h ↦ by
          have := isDiskLejaSeq_injective hz (h.trans (isDiskLejaSeq_one hz).symm); omega)
      exact Finset.mem_image.mpr
        ⟨2, Finset.mem_range.mpr (by decide), by rw [rLejaSeq_two hz, hre0]⟩
  have hind_r : ∀ r : ℕ, 1 ≤ r →
      (Finset.range (2 ^ r + 1)).image (rLejaSeq z) =
        (Finset.range (2 ^ (r + 1))).image (fun k ↦ (z k).re) := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le hr with hr0 | hr_gt
      · have hr0' : r = 0 := by omega
        subst hr0'; exact hbase.symm
      · have hr1 : 1 ≤ r := by omega
        have hprev := ih hr1
        have hsplitL : Finset.range (2 ^ (r + 1) + 1) =
            Finset.range (2 ^ r + 1) ∪
              (Finset.range (2 ^ r)).image (fun k ↦ 2 ^ r + 1 + k) := by
          ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hm
            by_cases hlt : m < 2 ^ r + 1
            · exact Or.inl hlt
            · exact Or.inr ⟨m - (2 ^ r + 1), by rw [pow_succ'] at hm; omega, by omega⟩
          · rintro (hm | ⟨k, hk, rfl⟩) <;> rw [pow_succ'] <;> omega
        have hsplitR : Finset.range (2 ^ (r + 2)) =
            Finset.range (2 ^ (r + 1)) ∪
              ((Finset.range (2 ^ r)).image (fun k ↦ 2 ^ (r + 1) + k) ∪
                (Finset.range (2 ^ r)).image (fun k ↦ 2 ^ (r + 1) + 2 ^ r + k)) := by
          ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
          have hpow : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ r + 2 ^ r := by
            rw [pow_succ, pow_succ]; ring
          constructor
          · intro hm
            by_cases h1 : m < 2 ^ (r + 1)
            · exact Or.inl h1
            · by_cases h2 : m < 2 ^ (r + 1) + 2 ^ r
              · exact Or.inr (Or.inl ⟨m - 2 ^ (r + 1), by omega, by omega⟩)
              · exact Or.inr (Or.inr ⟨m - (2 ^ (r + 1) + 2 ^ r), by omega, by omega⟩)
          · rintro (h1 | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
        rw [hsplitL, Finset.image_union, hprev, Finset.image_image,
          hsplitR, Finset.image_union, Finset.image_union, Finset.image_image, Finset.image_image]
        have heq_mid : (Finset.range (2 ^ r)).image ((rLejaSeq z) ∘ fun k ↦ 2 ^ r + 1 + k) =
            (Finset.range (2 ^ r)).image ((fun k ↦ (z k).re) ∘ fun k ↦ 2 ^ (r + 1) + k) := by
          refine Finset.image_congr fun k hk ↦ ?_
          dsimp only [Function.comp_apply]
          exact rLejaSeq_block_eq z hr1 (Finset.mem_range.mp hk)
        have hsub2 : (Finset.range (2 ^ r)).image
            ((fun k ↦ (z k).re) ∘ fun k ↦ 2 ^ (r + 1) + 2 ^ r + k) ⊆
            (Finset.range (2 ^ r)).image ((fun k ↦ (z k).re) ∘ fun k ↦ 2 ^ (r + 1) + k) := by
          intro y hy
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
          exact isDiskLejaSeq_block_second_half_re_mem hz hr1 (Finset.mem_range.mp hk)
        rw [heq_mid, Finset.union_eq_left.mpr hsub2]
  intro r l hr hl
  have hsplitL : Finset.range (2 ^ r + 1 + l) =
      Finset.range (2 ^ r + 1) ∪ (Finset.range l).image (fun k ↦ 2 ^ r + 1 + k) := by
    ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    exact ⟨fun hm ↦ if h : m < 2 ^ r + 1 then Or.inl h
      else Or.inr ⟨m - (2 ^ r + 1), by omega, by omega⟩,
      by rintro (hm | ⟨k, hk, rfl⟩) <;> omega⟩
  have hsplitR : Finset.range (2 ^ (r + 1) + l) =
      Finset.range (2 ^ (r + 1)) ∪ (Finset.range l).image (fun k ↦ 2 ^ (r + 1) + k) := by
    ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    exact ⟨fun hm ↦ if h : m < 2 ^ (r + 1) then Or.inl h
      else Or.inr ⟨m - 2 ^ (r + 1), by omega, by omega⟩,
      by rintro (hm | ⟨k, hk, rfl⟩) <;> omega⟩
  rw [hsplitL, Finset.image_union, hind_r r hr, Finset.image_image,
    hsplitR, Finset.image_union, Finset.image_image]
  congr 1
  refine Finset.image_congr fun k hk ↦ ?_
  dsimp only [Function.comp_apply]
  exact rLejaSeq_block_eq z hr ((Finset.mem_range.mp hk).trans_le hl)

/-- Every complete dyadic prefix $\{p_0, \dots, p_{2^r}\}$ ($r \ge 0$) of an $\mathfrak{R}$-Leja
sequence coincides with the $(2^r + 1)$-point Chebyshev–Lobatto set
$\{\cos(\pi j / 2^r) : 0 \le j \le 2^r\}$. -/
theorem isRLejaSeq_image_range_eq_chebyshevLobatto {p : ℕ → ℝ} (hp : IsRLejaSeq p) (r : ℕ) :
    (Finset.range (2 ^ r + 1)).image p =
      (Finset.range (2 ^ r + 1)).image
        (fun j : ℕ ↦ Real.cos (Real.pi * (j : ℝ) / (2 : ℝ) ^ r)) := by
  obtain ⟨z, hz, rfl⟩ := hp
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [show (2 ^ 0 + 1 : ℕ) = 2 by decide, show Finset.range 2 = {0, 1} by decide]
    simp [rLejaSeq_zero hz, rLejaSeq_one hz]
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have himg := rLejaSeq_image_range_eq hz hr1 (Nat.zero_le (2 ^ r))
    simp only [add_zero] at himg
    rw [himg]
    have hre_root : ∀ h : Fin (2 ^ (r + 1)),
        (rootOfUnity (2 ^ (r + 1)) h).re =
          Real.cos (Real.pi * (h.val : ℝ) / (2 : ℝ) ^ r) := fun h ↦ by
      rw [rootOfUnity_def]
      set m : ℕ := h.val
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / ((2 ^ (r + 1) : ℕ) : ℂ) =
          ((Real.pi * (m : ℝ) / (2 : ℝ) ^ r : ℝ) : ℂ) * Complex.I := by
        push_cast; rw [pow_succ']
        have hne : ((2 : ℂ) ^ r) ≠ 0 := pow_ne_zero r (by norm_num)
        field_simp [hne]
      change (Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / ((2 ^ (r + 1) : ℕ) : ℂ))).re = _
      rw [hexp, Complex.exp_ofReal_mul_I_re]
    ext y
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hpow : (z k) ^ 2 ^ (r + 1) = 1 :=
        (isDiskLejaSeq_mem_image_two_pow_iff hz (r + 1) (z k)).mp
          (Finset.mem_image_of_mem z (Finset.mem_range.mpr hk))
      obtain ⟨h, hh⟩ := exists_rootOfUnity_of_pow_eq_one Nat.one_le_two_pow hpow
      rw [hh, hre_root h]
      by_cases hle : h.val ≤ 2 ^ r
      · exact ⟨h.val, by omega, rfl⟩
      · refine ⟨2 ^ (r + 1) - h.val, by omega, ?_⟩
        have hlt : h.val ≤ 2 ^ (r + 1) := h.isLt.le
        have hangle : Real.pi * ((2 ^ (r + 1) - h.val : ℕ) : ℝ) / (2 : ℝ) ^ r =
            2 * Real.pi - Real.pi * (h.val : ℝ) / (2 : ℝ) ^ r := by
          rw [Nat.cast_sub hlt, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
          have hne : ((2 : ℝ) ^ r) ≠ 0 := pow_ne_zero r (by norm_num)
          field_simp [hne]
        rw [hangle, Real.cos_two_pi_sub]
    · rintro ⟨j, hj, rfl⟩
      have hj_lt : j < 2 ^ (r + 1) := by
        have h2 : 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr1
        rw [pow_succ']; omega
      set ζ := rootOfUnity (2 ^ (r + 1)) ⟨j, hj_lt⟩
      have hζ_mem : ζ ∈ (Finset.range (2 ^ (r + 1))).image z :=
        (isDiskLejaSeq_mem_image_two_pow_iff hz (r + 1) ζ).mpr (rootOfUnity_pow _ _)
      obtain ⟨k, hk, hzk⟩ := Finset.mem_image.mp hζ_mem
      exact ⟨k, Finset.mem_range.mp hk, by rw [hzk, hre_root ⟨j, hj_lt⟩]⟩

/-- Every $\mathfrak{R}$-Leja sequence is injective (all real nodes are pairwise distinct). -/
theorem IsRLejaSeq.injective {p : ℕ → ℝ} (hp : IsRLejaSeq p) : Function.Injective p := by
  obtain ⟨z, hz, rfl⟩ := hp
  intro a b hab
  have hmax : ∃ R : ℕ, 1 ≤ R ∧ a < 2 ^ R + 1 ∧ b < 2 ^ R + 1 := by
    refine ⟨max 1 (max a b + 1), le_max_left _ _, ?_, ?_⟩
    · have h1 : a + 1 ≤ max 1 (max a b + 1) := le_trans (by omega) (le_max_right _ _)
      have h2 := h1.trans (Nat.lt_two_pow_self (n := max 1 (max a b + 1))).le; omega
    · have h1 : b + 1 ≤ max 1 (max a b + 1) := le_trans (by omega) (le_max_right _ _)
      have h2 := h1.trans (Nat.lt_two_pow_self (n := max 1 (max a b + 1))).le; omega
  obtain ⟨R, hR, haR, hbR⟩ := hmax
  obtain ⟨hZ, hre⟩ := isLejaCircleSet_of_isDiskLejaSeq hz hR (Nat.two_pow_pos R)
  have himg := rLejaSeq_image_range_eq hz hR (Nat.zero_le (2 ^ R))
  simp only [add_zero] at hZ hre himg
  have hcard : ((Finset.range (2 ^ R + 1)).image (rLejaSeq z)).card =
      (Finset.range (2 ^ R + 1)).card := by
    rw [himg, ← hre, isLejaCircleSet_re_card hZ, add_zero, Finset.card_range]
  have hinj := Finset.injOn_of_card_image_eq hcard
  exact hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr haR))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr hbR)) hab

private lemma rLejaIndex_lt_succ (m : ℕ) : rLejaIndex m < rLejaIndex (m + 1) := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | rfl | hm3
  · decide
  · decide
  · rw [rLejaIndex_two, show (2 + 1 : ℕ) = 2 ^ 1 + 1 + 0 by decide,
      rLejaIndex_block (by decide) (by decide)]
    decide
  · obtain ⟨r, k, hr1, hk_lt, rfl⟩ := exists_block_of_three_le hm3
    rw [rLejaIndex_block hr1 hk_lt]
    by_cases hk_last : k + 1 < 2 ^ r
    · rw [show 2 ^ r + 1 + k + 1 = 2 ^ r + 1 + (k + 1) by omega, rLejaIndex_block hr1 hk_last]
      omega
    · have hk_eq : k + 1 = 2 ^ r := by omega
      have hnext : 2 ^ r + 1 + k + 1 = 2 ^ (r + 1) + 1 + 0 := by
        rw [pow_succ']; omega
      rw [hnext, rLejaIndex_block (by omega : 1 ≤ r + 1) (Nat.two_pow_pos _), add_zero]
      have hpow : 2 ^ (r + 1 + 1) = 2 * 2 ^ (r + 1) := pow_succ' 2 (r + 1)
      have hpow1 : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
      omega

/-- `rLejaIndex` is strictly increasing. -/
theorem rLejaIndex_strictMono : StrictMono rLejaIndex :=
  strictMono_nat_of_lt_succ rLejaIndex_lt_succ

/-- `IsFirstOccurrenceRealParts p z` states that `p : ℕ → ℝ` enumerates the distinct real parts of
`z : ℕ → ℂ` in exact order of first occurrence. -/
def IsFirstOccurrenceRealParts (p : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  Function.Injective p ∧
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ (∀ m, p m = (z (idx m)).re) ∧
      (∀ n, ∃ m, idx m ≤ n ∧ (z n).re = p m)

/-- Definitional characterization of `Leja.IsFirstOccurrenceRealParts`. -/
theorem isFirstOccurrenceRealParts_def (p : ℕ → ℝ) (z : ℕ → ℂ) :
    IsFirstOccurrenceRealParts p z ↔
      Function.Injective p ∧
        ∃ idx : ℕ → ℕ, StrictMono idx ∧ (∀ m, p m = (z (idx m)).re) ∧
          (∀ n, ∃ m, idx m ≤ n ∧ (z n).re = p m) := by rfl

/-- Strict first-occurrence minimality: for any witness `idx` of `IsFirstOccurrenceRealParts p z`,
no earlier term `z n` (`n < idx m`) has real part equal to `p m`. -/
theorem IsFirstOccurrenceRealParts.forall_lt_ne {p : ℕ → ℝ} {z : ℕ → ℂ}
    (hp : IsFirstOccurrenceRealParts p z) {idx : ℕ → ℕ} (hmono : StrictMono idx)
    (hcov : ∀ n, ∃ m, idx m ≤ n ∧ (z n).re = p m) :
    ∀ m n, n < idx m → (z n).re ≠ p m := by
  intro m n hn heq
  obtain ⟨k, hk_le, hk_re⟩ := hcov n
  have hlt : idx k < idx m := hk_le.trans_lt hn
  have hkm : k < m := by
    by_contra hge; push Not at hge
    exact hlt.not_ge (hmono.monotone hge)
  exact hkm.ne (hp.1 (hk_re.symm.trans heq))

/-- Uniqueness of the first-occurrence real-part enumeration of any complex sequence `z`. -/
theorem isFirstOccurrenceRealParts_unique {p q : ℕ → ℝ} {z : ℕ → ℂ}
    (hp : IsFirstOccurrenceRealParts p z) (hq : IsFirstOccurrenceRealParts q z) : p = q := by
  obtain ⟨hp_inj, idx_p, hp_mono, hp_eq, hp_cov⟩ := hp
  obtain ⟨hq_inj, idx_q, hq_mono, hq_eq, hq_cov⟩ := hq
  have key : ∀ m, p m = q m ∧ idx_p m = idx_q m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      obtain ⟨k, hk_le, hk_re⟩ := hq_cov (idx_p m)
      obtain ⟨j, hj_le, hj_re⟩ := hp_cov (idx_q m)
      have hkm : m ≤ k := by
        by_contra hlt; push Not at hlt
        obtain ⟨hpq_k, hidx_k⟩ := ih k hlt
        have heq_p : p m = p k := by rw [hp_eq m, hk_re, hpq_k]
        exact hlt.ne (hp_inj heq_p).symm
      have hjm : m ≤ j := by
        by_contra hlt; push Not at hlt
        obtain ⟨hpq_j, hidx_j⟩ := ih j hlt
        have heq_q : q m = q j := by rw [hq_eq m, hj_re, ← hpq_j]
        exact hlt.ne (hq_inj heq_q).symm
      have hle1 : idx_q m ≤ idx_p m := (hq_mono.monotone hkm).trans hk_le
      have hle2 : idx_p m ≤ idx_q m := (hp_mono.monotone hjm).trans hj_le
      have hidx : idx_p m = idx_q m := le_antisymm hle2 hle1
      exact ⟨by rw [hp_eq m, hq_eq m, hidx], hidx⟩
  exact funext fun m ↦ (key m).1

private lemma isFirstOccurrenceRealParts_rLejaSeq {z : ℕ → ℂ} (hz : IsDiskLejaSeq z) :
    Function.Injective (rLejaSeq z) ∧
      (∀ n, ∃ m, rLejaIndex m ≤ n ∧ (z n).re = rLejaSeq z m) := by
  refine ⟨IsRLejaSeq.injective ⟨z, hz, rfl⟩, fun n ↦ ?_⟩
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | rfl | hn4
  · exact ⟨0, le_rfl, rfl⟩
  · exact ⟨1, le_rfl, rfl⟩
  · exact ⟨2, le_rfl, rfl⟩
  · refine ⟨2, by decide, ?_⟩
    have hre0 := re_eq_zero_of_fourth_root_ne_pm_one
      ((isDiskLejaSeq_mem_image_two_pow_iff hz 2 (z 3)).mp
        (Finset.mem_image_of_mem z (Finset.mem_range.mpr (by decide))))
      (fun h ↦ by
        have := isDiskLejaSeq_injective hz (h.trans (isDiskLejaSeq_zero hz).symm); omega)
      (fun h ↦ by
        have := isDiskLejaSeq_injective hz (h.trans (isDiskLejaSeq_one hz).symm); omega)
    rw [hre0, rLejaSeq_two hz]
  · set s := Nat.log 2 n
    have hs2 : 2 ≤ s := Nat.le_log_of_pow_le (by decide) (by simpa using hn4)
    set r := s - 1
    have hr1 : 1 ≤ r := by omega
    have hrs : r + 1 = s := by omega
    have hlo : 2 ^ (r + 1) ≤ n := hrs ▸ Nat.pow_log_le_self 2 (by omega)
    have hhi : n < 2 ^ (r + 2) := by
      simpa [show r + 2 = s + 1 by omega] using Nat.lt_pow_succ_log_self (by decide) n
    by_cases hhalf : n < 2 ^ (r + 1) + 2 ^ r
    · set k := n - 2 ^ (r + 1)
      have hk_lt : k < 2 ^ r := by omega
      refine ⟨2 ^ r + 1 + k, ?_, ?_⟩
      · rw [rLejaIndex_block hr1 hk_lt]; omega
      · rw [rLejaSeq_block_eq z hr1 hk_lt, show 2 ^ (r + 1) + k = n by omega]
    · set k := n - (2 ^ (r + 1) + 2 ^ r)
      have hk_lt : k < 2 ^ r := by
        have : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ r + 2 ^ r := by rw [pow_succ, pow_succ]; ring
        omega
      have hmem := isDiskLejaSeq_block_second_half_re_mem hz hr1 hk_lt
      obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hmem
      have hj_lt : j < 2 ^ r := Finset.mem_range.mp hj
      refine ⟨2 ^ r + 1 + j, ?_, ?_⟩
      · rw [rLejaIndex_block hr1 hj_lt]; omega
      · rw [rLejaSeq_block_eq z hr1 hj_lt, ← show 2 ^ (r + 1) + 2 ^ r + k = n by omega]
        exact hj_eq.symm

/-- Exact first-occurrence minimality and coverage of `rLejaIndex` for any disk Leja sequence `z`:
`rLejaIndex m` is the first index `n` with `(z n).re = rLejaSeq z m`, and every real part `(z k).re`
has already appeared by index `k`. -/
theorem rLejaSeq_forall_lt_rLejaIndex_ne {z : ℕ → ℂ} (hz : IsDiskLejaSeq z) :
    (∀ m n, n < rLejaIndex m → (z n).re ≠ rLejaSeq z m) ∧
      (∀ k, ∃ m, rLejaIndex m ≤ k ∧ (z k).re = rLejaSeq z m) := by
  obtain ⟨hinj, hcov⟩ := isFirstOccurrenceRealParts_rLejaSeq hz
  have hfirst : IsFirstOccurrenceRealParts (rLejaSeq z) z :=
    ⟨hinj, rLejaIndex, rLejaIndex_strictMono, fun m ↦ rLejaSeq_def z m, hcov⟩
  exact ⟨hfirst.forall_lt_ne rLejaIndex_strictMono hcov, hcov⟩

/-- Equivalence of `IsRLejaSeq` with the intrinsic first-occurrence definition: a sequence
`p : ℕ → ℝ` is an $\mathfrak{R}$-Leja sequence (`∃ z, IsDiskLejaSeq z ∧ p = rLejaSeq z`) if and
only if it enumerates the distinct real parts of some disk Leja sequence starting at $1$ in exact
order of first occurrence. -/
theorem isRLejaSeq_iff_firstOccurrence (p : ℕ → ℝ) :
    IsRLejaSeq p ↔ ∃ z : ℕ → ℂ, IsDiskLejaSeq z ∧ IsFirstOccurrenceRealParts p z := by
  have hrLeja_first : ∀ {z : ℕ → ℂ}, IsDiskLejaSeq z →
      IsFirstOccurrenceRealParts (rLejaSeq z) z := fun {z} hz ↦ by
    obtain ⟨hinj, hcov⟩ := isFirstOccurrenceRealParts_rLejaSeq hz
    exact ⟨hinj, rLejaIndex, rLejaIndex_strictMono, fun m ↦ rLejaSeq_def z m, hcov⟩
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, hrLeja_first hz⟩
  · rintro ⟨z, hz, hp_first⟩
    exact ⟨z, hz, isFirstOccurrenceRealParts_unique hp_first (hrLeja_first hz)⟩

end Leja

end
