module

public import Mathlib.Analysis.PSeries

import TauCeti.Analysis.PSeries

/-!
# Gröchenig's Localized Kernel Decay Bounds

Summability, uniform supremum bounds over `ℝ`, separated-subset decay bounds over `ℝ`, `ℕ`, and
`ℕ+`, and sharpness witnesses for the polynomial localization kernel `(1 + |x - y|)⁻ˢ` (`1 < s`).

## Main declarations

* `Real.grochenigKernelConst`: the localization constant
  `2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s)`, with `Real.grochenigKernelConst_def`,
  `Real.two_le_grochenigKernelConst`, and `Real.grochenigKernelConst_pos`.
* Uniform translation-invariant bounds over `ℝ` (`1 < s`):
  `Real.summable_one_add_abs_sub_int_rpow`, `Real.summable_one_add_abs_sub_nat_rpow`,
  `Real.summable_one_add_abs_sub_pnat_rpow`, `Real.tsum_one_add_abs_sub_int_rpow_le`,
  `Real.tsum_one_add_abs_sub_nat_rpow_le`, `Real.tsum_one_add_abs_sub_pnat_rpow_le`,
  `Real.bddAbove_tsum_one_add_abs_sub_nat_rpow`,
  `Real.bddAbove_tsum_one_add_abs_sub_pnat_rpow`, `Real.iSup_tsum_one_add_abs_sub_pnat_le`, and
  `Real.iSup_tsum_one_add_abs_sub_pnat_ennreal_lt_top`.
* Separated-subset decay bounds for `δ`-separated sets (`0 < δ`, `1 < s`):
  `Real.summable_one_add_abs_sub_rpow_of_separated`,
  `Real.tsum_one_add_abs_sub_rpow_le_of_separated`, and specializations to `Q : Set ℕ`
  (`Real.summable_one_add_abs_sub_nat_rpow_of_separated`,
  `Real.tsum_one_add_abs_sub_nat_rpow_le_of_separated`,
  `Real.bddAbove_tsum_one_add_abs_sub_nat_of_separated`,
  `Real.iSup_tsum_one_add_abs_sub_nat_le_of_separated`), `Q : Set ℕ+`
  (`Real.summable_one_add_abs_sub_pnat_rpow_of_separated`,
  `Real.tsum_one_add_abs_sub_pnat_rpow_le_of_separated`,
  `Real.bddAbove_tsum_one_add_abs_sub_pnat_of_separated`,
  `Real.iSup_tsum_one_add_abs_sub_pnat_le_of_separated`), `Set.univ : Set ℕ+`
  (`Real.tsum_one_add_abs_sub_pnat_rpow_ne_le_of_separated`,
  `Real.iSup_tsum_one_add_abs_sub_pnat_ne_le_of_separated`,
  `Real.iSup_tsum_one_add_abs_sub_pnat_ne_le`), and `sInf`-guarded hypothesis equivalences
  (`Real.le_sInf_abs_sub_iff_of_nontrivial`, `Real.le_sInf_abs_sub_iff_of_pos`,
  `Real.le_sInf_abs_sub_pnat_univ_iff`, `Real.iSup_tsum_one_add_abs_sub_nat_le_of_le_sInf`,
  `Real.iSup_tsum_one_add_abs_sub_pnat_le_of_le_sInf`,
  `Real.iSup_tsum_one_add_abs_sub_pnat_ne_le_of_le_sInf`).
* Concrete witnesses & sharpness: `Real.grochenigKernelConst_le_four`,
  `Real.grochenigKernelConst_two_le_four`, `Real.not_summable_one_add_abs_sub_pnat_rpow_of_le_one`,
  `Real.not_summable_one_add_abs_sub_pnat_one`, `Real.summable_one_add_abs_sub_pnat_rpow_iff`,
  and `Real.not_le_sInf_abs_sub_singleton`.

## References

* K. Mahesh Krishna, *Localized Bounded Below Approximate Schauder Frames are Finite Unions of
  Approximate Riesz Sequences*, arXiv:2301.03365 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal

namespace Real

/-! ### Localization constant -/

section KernelConst

/-- Gröchenig's localized kernel decay constant `2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s)`. -/
noncomputable def grochenigKernelConst (s : ℝ) : ℝ :=
  2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s)

/-- Definitional formula for `Real.grochenigKernelConst`. -/
theorem grochenigKernelConst_def (s : ℝ) :
    grochenigKernelConst s = 2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s) := by
  rfl

private lemma summable_nat_add_one_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-s) :=
  (summable_nat_rpow.mpr (by linarith)).comp_injective Nat.succ_injective

private lemma tsum_nat_add_one_rpow_neg_eq {s : ℝ} (hs : 1 < s) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s)) = ∑' n : ℕ, (n : ℝ) ^ (-s) := by
  have hsum : Summable fun n : ℕ ↦ (n : ℝ) ^ (-s) := summable_nat_rpow.mpr (by linarith)
  have hsplit := hsum.tsum_eq_zero_add
  have hzero : (0 : ℝ) ^ (-s) = 0 := zero_rpow (by linarith)
  rw [Nat.cast_zero, hzero, zero_add] at hsplit
  exact hsplit.symm

/-- For every `s > 1`, `2 ≤ grochenigKernelConst s`. -/
theorem two_le_grochenigKernelConst {s : ℝ} (hs : 1 < s) : 2 ≤ grochenigKernelConst s := by
  have hle : (1 : ℝ) ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s) := by
    have h0 := (summable_nat_add_one_rpow_neg hs).le_tsum 0 fun k _ ↦
      rpow_nonneg (Nat.cast_nonneg _) _
    simpa using h0
  rw [grochenigKernelConst_def]
  linarith

/-- For every `s > 1`, `0 < grochenigKernelConst s`. -/
theorem grochenigKernelConst_pos {s : ℝ} (hs : 1 < s) : 0 < grochenigKernelConst s :=
  lt_of_lt_of_le two_pos (two_le_grochenigKernelConst hs)

end KernelConst

/-! ### Uniform summability and supremum bounds over `ℝ` -/

section UniformSupBound

private lemma tsum_abs_int_rpow_eq_grochenigKernelConst {s : ℝ} (hs : 1 < s) :
    (∑' m : ℤ, |(m : ℝ)| ^ (-s)) = grochenigKernelConst s := by
  have hnat : HasSum (fun n : ℕ ↦ |((n : ℤ) : ℝ)| ^ (-s))
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s)) := by
    rw [tsum_nat_add_one_rpow_neg_eq hs]
    refine (summable_nat_rpow.mpr (by linarith : -s < -1)).hasSum.congr_fun fun n ↦ ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hneg : HasSum (fun n : ℕ ↦ |((-n : ℤ) : ℝ)| ^ (-s))
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s)) := by
    refine hnat.congr_fun fun n ↦ ?_
    simp [Int.cast_neg, abs_neg]
  have hint := HasSum.of_nat_of_neg (f := fun m : ℤ ↦ |(m : ℝ)| ^ (-s)) hnat hneg
  have hzero : |((0 : ℤ) : ℝ)| ^ (-s) = 0 := by
    simp [zero_rpow (by linarith : -s ≠ 0)]
  rw [hint.tsum_eq, hzero, sub_zero, ← two_mul]
  exact (grochenigKernelConst_def s).symm

private lemma shifted_int_rpow_le {s : ℝ} (hs : 1 < s) (x : ℝ) (m : ℤ) :
    (1 + |((⌊x⌋ + m : ℤ) : ℝ) - x|) ^ (-s) ≤
      |(m : ℝ)| ^ (-s) + if m = 0 then (1 : ℝ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    have h1 : (1 : ℝ) ≤ 1 + |((⌊x⌋ + 0 : ℤ) : ℝ) - x| := le_add_of_nonneg_right (abs_nonneg _)
    have hpow : (1 + |((⌊x⌋ + 0 : ℤ) : ℝ) - x|) ^ (-s) ≤ (1 : ℝ) ^ (-s) :=
      rpow_le_rpow_of_nonpos zero_lt_one h1 (by linarith)
    have hzero : (0 : ℝ) ^ (-s) = 0 := zero_rpow (by linarith : -s ≠ 0)
    rw [one_rpow] at hpow
    simpa [hzero] using hpow
  · have hk1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    have hk2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    have hxr : |x - (⌊x⌋ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hm_pos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
    have hm_le : |(m : ℝ)| ≤ 1 + |((⌊x⌋ + m : ℤ) : ℝ) - x| := by
      calc |(m : ℝ)| = |(((⌊x⌋ + m : ℤ) : ℝ) - x) + (x - (⌊x⌋ : ℝ))| := by
            push_cast; ring_nf
        _ ≤ |((⌊x⌋ + m : ℤ) : ℝ) - x| + |x - (⌊x⌋ : ℝ)| := abs_add_le _ _
        _ ≤ |((⌊x⌋ + m : ℤ) : ℝ) - x| + 1 := add_le_add_right hxr _
        _ = 1 + |((⌊x⌋ + m : ℤ) : ℝ) - x| := add_comm _ _
    have hpow := rpow_le_rpow_of_nonpos hm_pos hm_le (by linarith : -s ≤ 0)
    simpa [hm] using hpow

private lemma summable_shifted_int_rpow {s : ℝ} (hs : 1 < s) (x : ℝ) :
    Summable fun m : ℤ ↦ (1 + |((⌊x⌋ + m : ℤ) : ℝ) - x|) ^ (-s) := by
  have hdom : Summable fun m : ℤ ↦ |(m : ℝ)| ^ (-s) + if m = 0 then (1 : ℝ) else 0 :=
    (summable_abs_int_rpow hs).add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine hdom.of_nonneg_of_le (fun m ↦ rpow_nonneg (by positivity) _) (shifted_int_rpow_le hs x)

/-- For `1 < s` and any `x : ℝ`, `n ↦ (1 + |(n : ℝ) - x|) ^ (-s)` is summable over `ℤ`. -/
theorem summable_one_add_abs_sub_int_rpow {s : ℝ} (hs : 1 < s) (x : ℝ) :
    Summable fun n : ℤ ↦ (1 + |(n : ℝ) - x|) ^ (-s) := by
  rw [← (Equiv.addLeft ⌊x⌋).summable_iff]
  simpa [Function.comp_def] using summable_shifted_int_rpow hs x

private lemma one_div_rpow_eq_rpow_neg (a s : ℝ) (ha : 0 ≤ a) :
    1 / (1 + a) ^ s = (1 + a) ^ (-s) := by
  rw [one_div, rpow_neg (by linarith)]

/-- For `1 < s` and any `x : ℝ`, `n ↦ 1 / (1 + |(n : ℝ) - x|) ^ s` is summable over `ℕ`. -/
theorem summable_one_add_abs_sub_nat_rpow {s : ℝ} (hs : 1 < s) (x : ℝ) :
    Summable fun n : ℕ ↦ 1 / (1 + |(n : ℝ) - x|) ^ s := by
  have hcomp := (summable_one_add_abs_sub_int_rpow hs x).comp_injective Int.ofNat_injective
  refine hcomp.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  exact (one_div_rpow_eq_rpow_neg |(n : ℝ) - x| s (abs_nonneg _)).symm

/-- For `1 < s` and any `x : ℝ`, `n ↦ 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s` is summable over
`ℕ+`. -/
theorem summable_one_add_abs_sub_pnat_rpow {s : ℝ} (hs : 1 < s) (x : ℝ) :
    Summable fun n : ℕ+ ↦ 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s :=
  (summable_one_add_abs_sub_nat_rpow hs x).comp_injective PNat.coe_injective

/-- Uniform bound over `ℤ`: for `1 < s` and all `x : ℝ`,
`∑' n : ℤ, (1 + |(n : ℝ) - x|) ^ (-s) ≤ 1 + grochenigKernelConst s`. -/
theorem tsum_one_add_abs_sub_int_rpow_le {s : ℝ} (hs : 1 < s) (x : ℝ) :
    (∑' n : ℤ, (1 + |(n : ℝ) - x|) ^ (-s)) ≤ 1 + grochenigKernelConst s := by
  have hshift : (∑' n : ℤ, (1 + |(n : ℝ) - x|) ^ (-s)) =
      ∑' m : ℤ, (1 + |((⌊x⌋ + m : ℤ) : ℝ) - x|) ^ (-s) :=
    ((Equiv.addLeft ⌊x⌋).tsum_eq fun n ↦ (1 + |(n : ℝ) - x|) ^ (-s)).symm
  have hite : HasSum (fun m : ℤ ↦ if m = 0 then (1 : ℝ) else 0) 1 :=
    hasSum_ite_eq (0 : ℤ) (1 : ℝ)
  have hdom : Summable fun m : ℤ ↦ |(m : ℝ)| ^ (-s) + if m = 0 then (1 : ℝ) else 0 :=
    (summable_abs_int_rpow hs).add hite.summable
  have hle : (∑' m : ℤ, (1 + |((⌊x⌋ + m : ℤ) : ℝ) - x|) ^ (-s)) ≤
      ∑' m : ℤ, (|(m : ℝ)| ^ (-s) + if m = 0 then (1 : ℝ) else 0) :=
    (summable_shifted_int_rpow hs x).tsum_le_tsum (shifted_int_rpow_le hs x) hdom
  rw [hshift]
  refine hle.trans_eq ?_
  rw [(summable_abs_int_rpow hs).tsum_add hite.summable, hite.tsum_eq,
    tsum_abs_int_rpow_eq_grochenigKernelConst hs, add_comm]

/-- Uniform bound over `ℕ`: for `1 < s` and all `x : ℝ`,
`∑' n : ℕ, 1 / (1 + |(n : ℝ) - x|) ^ s ≤ 1 + grochenigKernelConst s`. -/
theorem tsum_one_add_abs_sub_nat_rpow_le {s : ℝ} (hs : 1 < s) (x : ℝ) :
    (∑' n : ℕ, 1 / (1 + |(n : ℝ) - x|) ^ s) ≤ 1 + grochenigKernelConst s := by
  have heq : (fun n : ℕ ↦ 1 / (1 + |(n : ℝ) - x|) ^ s) =
      fun n : ℕ ↦ (1 + |((Int.ofNat n : ℤ) : ℝ) - x|) ^ (-s) := by
    funext n
    simpa [Int.cast_natCast] using one_div_rpow_eq_rpow_neg |(n : ℝ) - x| s (abs_nonneg _)
  rw [heq]
  have hle := _root_.tsum_comp_le_tsum_of_inj (summable_one_add_abs_sub_int_rpow hs x)
    (fun _ ↦ rpow_nonneg (by positivity) _) Int.ofNat_injective
  exact hle.trans (tsum_one_add_abs_sub_int_rpow_le hs x)

/-- Uniform bound over `ℕ+`: for `1 < s` and all `x : ℝ`,
`∑' n : ℕ+, 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s ≤ 1 + grochenigKernelConst s`. -/
theorem tsum_one_add_abs_sub_pnat_rpow_le {s : ℝ} (hs : 1 < s) (x : ℝ) :
    (∑' n : ℕ+, 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s) ≤ 1 + grochenigKernelConst s :=
  (_root_.tsum_comp_le_tsum_of_inj (summable_one_add_abs_sub_nat_rpow hs x)
    (fun _ ↦ by positivity) PNat.coe_injective).trans (tsum_one_add_abs_sub_nat_rpow_le hs x)

/-- For `1 < s`, the family `x ↦ ∑' n : ℕ, 1 / (1 + |(n : ℝ) - x|) ^ s` is bounded above. -/
theorem bddAbove_tsum_one_add_abs_sub_nat_rpow {s : ℝ} (hs : 1 < s) :
    BddAbove (Set.range fun x : ℝ ↦ ∑' n : ℕ, 1 / (1 + |(n : ℝ) - x|) ^ s) :=
  ⟨1 + grochenigKernelConst s, Set.forall_mem_range.mpr (tsum_one_add_abs_sub_nat_rpow_le hs)⟩

/-- For `1 < s`, the family `x ↦ ∑' n : ℕ+, 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s` is bounded above. -/
theorem bddAbove_tsum_one_add_abs_sub_pnat_rpow {s : ℝ} (hs : 1 < s) :
    BddAbove (Set.range fun x : ℝ ↦ ∑' n : ℕ+, 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s) :=
  ⟨1 + grochenigKernelConst s, Set.forall_mem_range.mpr (tsum_one_add_abs_sub_pnat_rpow_le hs)⟩

/-- For `1 < s`, the uniform supremum over `ℝ` of the `ℕ+` kernel sum is at most
`1 + grochenigKernelConst s`. -/
theorem iSup_tsum_one_add_abs_sub_pnat_le {s : ℝ} (hs : 1 < s) :
    (⨆ x : ℝ, ∑' n : ℕ+, 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s) ≤ 1 + grochenigKernelConst s :=
  ciSup_le (tsum_one_add_abs_sub_pnat_rpow_le hs)

/-- Extended-real formulation of Gröchenig's uniform kernel decay bound over `ℕ+`: for `1 < s`,
`⨆ x : ℝ, ∑' n : ℕ+, ENNReal.ofReal (1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s) < ⊤`. -/
theorem iSup_tsum_one_add_abs_sub_pnat_ennreal_lt_top {s : ℝ} (hs : 1 < s) :
    (⨆ x : ℝ, ∑' n : ℕ+, ENNReal.ofReal (1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s)) < ⊤ := by
  have hle : (⨆ x : ℝ, ∑' n : ℕ+, ENNReal.ofReal (1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s)) ≤
      ENNReal.ofReal (1 + grochenigKernelConst s) := by
    refine iSup_le fun x ↦ ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_one_add_abs_sub_pnat_rpow hs x)]
    exact ENNReal.ofReal_le_ofReal (tsum_one_add_abs_sub_pnat_rpow_le hs x)
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

end UniformSupBound

/-! ### Separated-subset decay bounds -/

section Separated

private lemma sep_bin_injective {δ : ℝ} (hδ : 0 < δ) {Q : Set ℝ}
    (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |x - y|) (m : ℝ)
    {n₁ n₂ : {n : ℝ // n ∈ Q ∧ n ≠ m}}
    (hfloor : ⌊|n₁.val - m| / δ⌋₊ = ⌊|n₂.val - m| / δ⌋₊)
    (hside : decide (m < n₁.val) = decide (m < n₂.val)) : n₁ = n₂ := by
  set k : ℕ := ⌊|n₁.val - m| / δ⌋₊
  have hk₁ : (k : ℝ) ≤ |n₁.val - m| / δ ∧ |n₁.val - m| / δ < (k : ℝ) + 1 :=
    ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have hk₂ : (k : ℝ) ≤ |n₂.val - m| / δ ∧ |n₂.val - m| / δ < (k : ℝ) + 1 := by
    rw [hfloor]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have hlow₁ : (k : ℝ) * δ ≤ |n₁.val - m| := (le_div_iff₀ hδ).mp hk₁.1
  have hup₁ : |n₁.val - m| < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hk₁.2
  have hlow₂ : (k : ℝ) * δ ≤ |n₂.val - m| := (le_div_iff₀ hδ).mp hk₂.1
  have hup₂ : |n₂.val - m| < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hk₂.2
  have hdiff_abs : abs (|n₁.val - m| - |n₂.val - m|) < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdist : |n₁.val - n₂.val| < δ := by
    by_cases hm₁ : m < n₁.val
    · have hm₂ : m < n₂.val := by simpa [hm₁] using hside
      rw [abs_of_pos (sub_pos.mpr hm₁), abs_of_pos (sub_pos.mpr hm₂)] at hdiff_abs
      have heq : (n₁.val - m) - (n₂.val - m) = n₁.val - n₂.val := by ring
      simpa [heq] using hdiff_abs
    · have hm₁' : n₁.val < m := lt_of_le_of_ne (not_lt.mp hm₁) n₁.property.2
      have hm₂ : ¬ m < n₂.val := by simpa [hm₁] using hside
      have hm₂' : n₂.val < m := lt_of_le_of_ne (not_lt.mp hm₂) n₂.property.2
      rw [abs_of_neg (sub_neg.mpr hm₁'), abs_of_neg (sub_neg.mpr hm₂')] at hdiff_abs
      have heq : -(n₁.val - m) - -(n₂.val - m) = n₂.val - n₁.val := by ring
      simpa [heq, abs_sub_comm] using hdiff_abs
  by_contra hne
  have hval_ne : n₁.val ≠ n₂.val := fun h ↦ hne (Subtype.ext h)
  have hge := hsep n₁.val n₁.property.1 n₂.val n₂.property.1 hval_ne
  linarith

private lemma summable_nat_bool {f : ℕ → ℝ} (hf : Summable f) :
    Summable fun p : ℕ × Bool ↦ f p.1 := by
  let e : ℕ × Bool ≃ ℕ ⊕ ℕ := (Equiv.prodComm ℕ Bool).trans (Equiv.boolProdEquivSum ℕ)
  have heq : (fun p : ℕ × Bool ↦ f p.1) = Sum.elim f f ∘ e := by
    funext ⟨k, b⟩
    cases b <;> rfl
  rw [heq, e.summable_iff]
  exact Summable.sum (Sum.elim f f) hf hf

private lemma tsum_nat_bool {f : ℕ → ℝ} (hf : Summable f) :
    (∑' p : ℕ × Bool, f p.1) = 2 * ∑' k : ℕ, f k := by
  let e : ℕ × Bool ≃ ℕ ⊕ ℕ := (Equiv.prodComm ℕ Bool).trans (Equiv.boolProdEquivSum ℕ)
  have heq : (fun p : ℕ × Bool ↦ f p.1) = fun p ↦ Sum.elim f f (e p) := by
    funext ⟨k, b⟩
    cases b <;> rfl
  rw [heq, e.tsum_eq (Sum.elim f f), Summable.tsum_sum (f := Sum.elim f f) hf hf, two_mul]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- For `1 < s`, any `δ > 0`, any `δ`-separated set `Q : Set ℝ`, and any `m : ℝ`,
`n ↦ 1 / (1 + |n.1 - m|) ^ s` is summable over `{n : ℝ // n ∈ Q ∧ n ≠ m}`. -/
theorem summable_one_add_abs_sub_rpow_of_separated {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ)
    {Q : Set ℝ} (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |x - y|) (m : ℝ) :
    Summable fun n : {n : ℝ // n ∈ Q ∧ n ≠ m} ↦ 1 / (1 + |n.val - m|) ^ s := by
  let φ : {n : ℝ // n ∈ Q ∧ n ≠ m} → ℕ × Bool :=
    fun n ↦ (⌊|n.val - m| / δ⌋₊, decide (m < n.val))
  have hφ_inj : Function.Injective φ := fun n₁ n₂ h ↦
    sep_bin_injective hδ hsep m (congrArg Prod.fst h) (congrArg Prod.snd h)
  let g : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-s) / δ ^ s + if k = 0 then (1 : ℝ) else 0
  have hg_sum : Summable g :=
    ((summable_nat_rpow.mpr (by linarith)).div_const (δ ^ s)).add
      (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable
  have hcomp_sum : Summable fun n : {n : ℝ // n ∈ Q ∧ n ≠ m} ↦ g (φ n).1 :=
    (summable_nat_bool hg_sum).comp_injective hφ_inj
  refine hcomp_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  dsimp [φ, g]
  cases hk : ⌊|n.val - m| / δ⌋₊ with
  | zero =>
    have hzero : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by simp [zero_rpow (by linarith : -s ≠ 0)]
    rw [hzero, zero_div, zero_add]
    simp only [↓reduceIte]
    have h1 : (1 : ℝ) ≤ 1 + |n.val - m| := le_add_of_nonneg_right (abs_nonneg _)
    exact div_le_one_of_le₀ (one_le_rpow h1 (by linarith)) (by positivity)
  | succ k =>
    have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [hne, ↓reduceIte, add_zero]
    have hfloor : ((k + 1 : ℕ) : ℝ) ≤ |n.val - m| / δ := by
      simpa [hk] using Nat.floor_le (by positivity : 0 ≤ |n.val - m| / δ)
    have hlow : ((k + 1 : ℕ) : ℝ) * δ ≤ 1 + |n.val - m| :=
      ((le_div_iff₀ hδ).mp hfloor).trans (le_add_of_nonneg_left zero_le_one)
    have hpos : 0 < ((k + 1 : ℕ) : ℝ) * δ := by positivity
    have hrpow : (((k + 1 : ℕ) : ℝ) * δ) ^ s ≤ (1 + |n.val - m|) ^ s :=
      rpow_le_rpow hpos.le hlow (by linarith)
    rw [mul_rpow (Nat.cast_nonneg _) hδ.le] at hrpow
    have hdiv : 1 / (1 + |n.val - m|) ^ s ≤ 1 / (((k + 1 : ℕ) : ℝ) ^ s * δ ^ s) :=
      one_div_le_one_div_of_le (by positivity) hrpow
    refine hdiv.trans_eq ?_
    rw [one_div, mul_inv, ← rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]

/-- Gröchenig's separated-subset decay bound on `ℝ`: for `1 < s`, `δ > 0`, any `δ`-separated
subset `Q : Set ℝ`, and any `m ∈ Q`,
`∑' n : {n : ℝ // n ∈ Q ∧ n ≠ m}, 1 / (1 + |n.1 - m|) ^ s ≤ grochenigKernelConst s / δ ^ s`. -/
theorem tsum_one_add_abs_sub_rpow_le_of_separated {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ)
    {Q : Set ℝ} (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |x - y|) {m : ℝ} (hm : m ∈ Q) :
    (∑' n : {n : ℝ // n ∈ Q ∧ n ≠ m}, 1 / (1 + |n.val - m|) ^ s) ≤
      grochenigKernelConst s / δ ^ s := by
  let ψ : {n : ℝ // n ∈ Q ∧ n ≠ m} → ℕ × Bool :=
    fun n ↦ (⌊|n.val - m| / δ⌋₊ - 1, decide (m < n.val))
  have hfloor_ge : ∀ n : {n : ℝ // n ∈ Q ∧ n ≠ m}, 1 ≤ ⌊|n.val - m| / δ⌋₊ := fun n ↦ by
    have hge : δ ≤ |n.val - m| := hsep n.val n.property.1 m hm n.property.2
    exact (Nat.one_le_floor_iff _).mpr ((one_le_div hδ).mpr hge)
  have hψ_inj : Function.Injective ψ := fun n₁ n₂ h ↦ by
    have hfst : ⌊|n₁.val - m| / δ⌋₊ - 1 = ⌊|n₂.val - m| / δ⌋₊ - 1 := congrArg Prod.fst h
    have hfl : ⌊|n₁.val - m| / δ⌋₊ = ⌊|n₂.val - m| / δ⌋₊ := by
      have h1 := hfloor_ge n₁
      have h2 := hfloor_ge n₂
      omega
    exact sep_bin_injective hδ hsep m hfl (congrArg Prod.snd h)
  let g : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (-s) / δ ^ s
  have hg_sum : Summable g := (summable_nat_add_one_rpow_neg hs).div_const (δ ^ s)
  have hterm : ∀ n : {n : ℝ // n ∈ Q ∧ n ≠ m},
      1 / (1 + |n.val - m|) ^ s ≤ g (ψ n).1 := fun n ↦ by
    have h1 : ⌊|n.val - m| / δ⌋₊ - 1 + 1 = ⌊|n.val - m| / δ⌋₊ := Nat.sub_add_cancel (hfloor_ge n)
    have hfl : (((ψ n).1 + 1 : ℕ) : ℝ) ≤ |n.val - m| / δ := by
      dsimp [ψ]
      rw [h1]
      exact Nat.floor_le (by positivity)
    have hlow : (((ψ n).1 + 1 : ℕ) : ℝ) * δ ≤ 1 + |n.val - m| :=
      ((le_div_iff₀ hδ).mp hfl).trans (le_add_of_nonneg_left zero_le_one)
    have hrpow : ((((ψ n).1 + 1 : ℕ) : ℝ) * δ) ^ s ≤ (1 + |n.val - m|) ^ s :=
      rpow_le_rpow (by positivity) hlow (by linarith)
    rw [mul_rpow (Nat.cast_nonneg _) hδ.le] at hrpow
    have hdiv : 1 / (1 + |n.val - m|) ^ s ≤ 1 / ((((ψ n).1 + 1 : ℕ) : ℝ) ^ s * δ ^ s) :=
      one_div_le_one_div_of_le (by positivity) hrpow
    refine hdiv.trans_eq ?_
    dsimp [g]
    rw [one_div, mul_inv, ← rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
  have hle := Summable.tsum_le_tsum_of_inj ψ hψ_inj (fun _ _ ↦ by positivity) hterm
    (summable_one_add_abs_sub_rpow_of_separated hs hδ hsep m) (summable_nat_bool hg_sum)
  refine hle.trans_eq ?_
  rw [tsum_nat_bool hg_sum]
  dsimp only [g]
  rw [tsum_div_const, ← mul_div_assoc]
  exact congrArg (· / δ ^ s) (grochenigKernelConst_def s).symm

private lemma summable_of_separated_pullback {α : Type*} (f : α → ℝ) (hf : Function.Injective f)
    {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ) {Q : Set α}
    (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |f x - f y|) (m : α) :
    Summable fun n : {n : α // n ∈ Q ∧ n ≠ m} ↦ 1 / (1 + |f n.val - f m|) ^ s := by
  have hsep' : ∀ x ∈ f '' Q, ∀ y ∈ f '' Q, x ≠ y → δ ≤ |x - y| := by
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ hne
    exact hsep a ha b hb (fun h ↦ hne (congrArg f h))
  let e : {n : α // n ∈ Q ∧ n ≠ m} → {r : ℝ // r ∈ f '' Q ∧ r ≠ f m} :=
    fun n ↦ ⟨f n.val, ⟨n.val, n.property.1, rfl⟩, fun h ↦ n.property.2 (hf h)⟩
  have he_inj : Function.Injective e := fun n₁ n₂ h ↦
    Subtype.ext (hf (congrArg Subtype.val h))
  have hcomp := (summable_one_add_abs_sub_rpow_of_separated hs hδ hsep' (f m)).comp_injective he_inj
  simpa only [Function.comp_def, e] using hcomp

private lemma tsum_le_of_separated_pullback {α : Type*} (f : α → ℝ) (hf : Function.Injective f)
    {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ) {Q : Set α}
    (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |f x - f y|) {m : α} (hm : m ∈ Q) :
    (∑' n : {n : α // n ∈ Q ∧ n ≠ m}, 1 / (1 + |f n.val - f m|) ^ s) ≤
      grochenigKernelConst s / δ ^ s := by
  classical
  have hsep' : ∀ x ∈ f '' Q, ∀ y ∈ f '' Q, x ≠ y → δ ≤ |x - y| := by
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ hne
    exact hsep a ha b hb (fun h ↦ hne (congrArg f h))
  let e : {n : α // n ∈ Q ∧ n ≠ m} ≃ {r : ℝ // r ∈ f '' Q ∧ r ≠ f m} :=
    { toFun := fun n ↦ ⟨f n.val, ⟨n.val, n.property.1, rfl⟩, fun h ↦ n.property.2 (hf h)⟩
      invFun := fun r ↦ ⟨Classical.choose r.property.1, (Classical.choose_spec r.property.1).1,
        fun h ↦ r.property.2 (by rw [← (Classical.choose_spec r.property.1).2, h])⟩
      left_inv := fun n ↦ by
        apply Subtype.ext
        exact hf (Classical.choose_spec (⟨n.val, n.property.1, rfl⟩ : f n.val ∈ f '' Q)).2
      right_inv := fun r ↦ Subtype.ext (Classical.choose_spec r.property.1).2 }
  have heq : (∑' n : {n : α // n ∈ Q ∧ n ≠ m}, 1 / (1 + |f n.val - f m|) ^ s) =
      ∑' r : {r : ℝ // r ∈ f '' Q ∧ r ≠ f m}, 1 / (1 + |r.val - f m|) ^ s := by
    simpa [e] using e.tsum_eq fun r ↦ 1 / (1 + |r.val - f m|) ^ s
  rw [heq]
  exact tsum_one_add_abs_sub_rpow_le_of_separated hs hδ hsep' ⟨m, hm, rfl⟩

/-- For `1 < s`, `δ > 0`, any `δ`-separated subset `Q : Set ℕ`, and any `m : ℕ`,
`n ↦ 1 / (1 + |(n.1 : ℝ) - m|) ^ s` is summable over `{n : ℕ // n ∈ Q ∧ n ≠ m}`. -/
theorem summable_one_add_abs_sub_nat_rpow_of_separated {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ)
    {Q : Set ℕ} (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |(x : ℝ) - y|) (m : ℕ) :
    Summable fun n : {n : ℕ // n ∈ Q ∧ n ≠ m} ↦ 1 / (1 + |(n.val : ℝ) - m|) ^ s :=
  summable_of_separated_pullback Nat.cast Nat.cast_injective hs hδ hsep m

/-- Gröchenig's separated-subset decay bound on `ℕ`: for `1 < s`, `δ > 0`, any `δ`-separated
subset `Q : Set ℕ`, and any `m ∈ Q`,
`∑' n : {n : ℕ // n ∈ Q ∧ n ≠ m}, 1 / (1 + |(n.1 : ℝ) - m|) ^ s` is at most
`grochenigKernelConst s / δ ^ s`. -/
theorem tsum_one_add_abs_sub_nat_rpow_le_of_separated {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ)
    {Q : Set ℕ} (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |(x : ℝ) - y|) {m : ℕ} (hm : m ∈ Q) :
    (∑' n : {n : ℕ // n ∈ Q ∧ n ≠ m}, 1 / (1 + |(n.val : ℝ) - m|) ^ s) ≤
      grochenigKernelConst s / δ ^ s :=
  tsum_le_of_separated_pullback Nat.cast Nat.cast_injective hs hδ hsep hm

/-- For `1 < s`, `δ > 0`, and any `δ`-separated subset `Q : Set ℕ`, the row sums
`m ↦ ∑' n : {n : ℕ // n ∈ Q ∧ n ≠ m.1}, 1 / (1 + |(n.1 : ℝ) - m.1|) ^ s` are bounded above. -/
theorem bddAbove_tsum_one_add_abs_sub_nat_of_separated {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ)
    {Q : Set ℕ} (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |(x : ℝ) - y|) :
    BddAbove (Set.range fun m : Q ↦
      ∑' n : {n : ℕ // n ∈ Q ∧ n ≠ m.val}, 1 / (1 + |(n.val : ℝ) - m.val|) ^ s) :=
  ⟨grochenigKernelConst s / δ ^ s, Set.forall_mem_range.mpr fun m ↦
    tsum_one_add_abs_sub_nat_rpow_le_of_separated hs hδ hsep m.property⟩

/-- Uniform separated-subset supremum bound on `ℕ`: for `1 < s`, `δ > 0`, and any `δ`-separated
subset `Q : Set ℕ`,
`⨆ m : Q, ∑' n : {n : ℕ // n ∈ Q ∧ n ≠ m.1}, 1 / (1 + |(n.1 : ℝ) - m.1|) ^ s` is at most
`grochenigKernelConst s / δ ^ s`. -/
theorem iSup_tsum_one_add_abs_sub_nat_le_of_separated {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ)
    {Q : Set ℕ} (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |(x : ℝ) - y|) :
    (⨆ m : Q, ∑' n : {n : ℕ // n ∈ Q ∧ n ≠ m.val}, 1 / (1 + |(n.val : ℝ) - m.val|) ^ s) ≤
      grochenigKernelConst s / δ ^ s :=
  Real.iSup_le (fun m ↦ tsum_one_add_abs_sub_nat_rpow_le_of_separated hs hδ hsep m.property)
    (div_nonneg (grochenigKernelConst_pos hs).le (rpow_nonneg hδ.le _))

/-- For `1 < s`, `δ > 0`, any `δ`-separated subset `Q : Set ℕ+`, and any `m : ℕ+`,
`n ↦ 1 / (1 + |((n.1 : ℕ) : ℝ) - (m : ℕ)|) ^ s` is summable over
`{n : ℕ+ // n ∈ Q ∧ n ≠ m}`. -/
theorem summable_one_add_abs_sub_pnat_rpow_of_separated {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ)
    {Q : Set ℕ+} (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |((x : ℕ) : ℝ) - (y : ℕ)|) (m : ℕ+) :
    Summable fun n : {n : ℕ+ // n ∈ Q ∧ n ≠ m} ↦
      1 / (1 + |((n.val : ℕ) : ℝ) - (m : ℕ)|) ^ s :=
  summable_of_separated_pullback (fun n : ℕ+ ↦ ((n : ℕ) : ℝ))
    (fun _ _ h ↦ PNat.coe_injective (Nat.cast_injective h)) hs hδ hsep m

/-- Gröchenig's separated-subset decay bound on `ℕ+`: for `1 < s`, `δ > 0`, any `δ`-separated
subset `Q : Set ℕ+`, and any `m ∈ Q`,
`∑' n : {n : ℕ+ // n ∈ Q ∧ n ≠ m}, 1 / (1 + |((n.1 : ℕ) : ℝ) - (m : ℕ)|) ^ s` is at most
`grochenigKernelConst s / δ ^ s`. -/
theorem tsum_one_add_abs_sub_pnat_rpow_le_of_separated {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ)
    {Q : Set ℕ+} (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |((x : ℕ) : ℝ) - (y : ℕ)|)
    {m : ℕ+} (hm : m ∈ Q) :
    (∑' n : {n : ℕ+ // n ∈ Q ∧ n ≠ m}, 1 / (1 + |((n.val : ℕ) : ℝ) - (m : ℕ)|) ^ s) ≤
      grochenigKernelConst s / δ ^ s :=
  tsum_le_of_separated_pullback (fun n : ℕ+ ↦ ((n : ℕ) : ℝ))
    (fun _ _ h ↦ PNat.coe_injective (Nat.cast_injective h)) hs hδ hsep hm

/-- For `1 < s`, `δ > 0`, and any `δ`-separated subset `Q : Set ℕ+`, the row sums
`m ↦ ∑' n : {n : ℕ+ // n ∈ Q ∧ n ≠ m.1}, 1 / (1 + |((n.1 : ℕ) : ℝ) - (m.1 : ℕ)|) ^ s`
are bounded above. -/
theorem bddAbove_tsum_one_add_abs_sub_pnat_of_separated {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ)
    {Q : Set ℕ+} (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |((x : ℕ) : ℝ) - (y : ℕ)|) :
    BddAbove (Set.range fun m : Q ↦
      ∑' n : {n : ℕ+ // n ∈ Q ∧ n ≠ m.val}, 1 / (1 + |((n.val : ℕ) : ℝ) - (m.val : ℕ)|) ^ s) :=
  ⟨grochenigKernelConst s / δ ^ s, Set.forall_mem_range.mpr fun m ↦
    tsum_one_add_abs_sub_pnat_rpow_le_of_separated hs hδ hsep m.property⟩

/-- Uniform separated-subset supremum bound on `ℕ+`: for `1 < s`, `δ > 0`, and any `δ`-separated
subset `Q : Set ℕ+`,
`⨆ m : Q, ∑' n : {n : ℕ+ // n ∈ Q ∧ n ≠ m.1}, 1 / (1 + |((n.1 : ℕ) : ℝ) - (m.1 : ℕ)|) ^ s` is
at most `grochenigKernelConst s / δ ^ s`. -/
theorem iSup_tsum_one_add_abs_sub_pnat_le_of_separated {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ)
    {Q : Set ℕ+} (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |((x : ℕ) : ℝ) - (y : ℕ)|) :
    (⨆ m : Q, ∑' n : {n : ℕ+ // n ∈ Q ∧ n ≠ m.val},
        1 / (1 + |((n.val : ℕ) : ℝ) - (m.val : ℕ)|) ^ s) ≤
      grochenigKernelConst s / δ ^ s :=
  Real.iSup_le (fun m ↦ tsum_one_add_abs_sub_pnat_rpow_le_of_separated hs hδ hsep m.property)
    (div_nonneg (grochenigKernelConst_pos hs).le (rpow_nonneg hδ.le _))

/-- Specialization of `tsum_one_add_abs_sub_pnat_rpow_le_of_separated` to `Q = Set.univ : Set ℕ+`:
if `∀ x y : ℕ+, x ≠ y → δ ≤ |((x : ℕ) : ℝ) - (y : ℕ)|` with `δ > 0`, then for every `m : ℕ+`,
`∑' n : {n : ℕ+ // n ≠ m}, 1 / (1 + |((n.1 : ℕ) : ℝ) - (m : ℕ)|) ^ s` is at most
`grochenigKernelConst s / δ ^ s`. -/
theorem tsum_one_add_abs_sub_pnat_rpow_ne_le_of_separated {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ)
    (hsep : ∀ x y : ℕ+, x ≠ y → δ ≤ |((x : ℕ) : ℝ) - (y : ℕ)|) (m : ℕ+) :
    (∑' n : {n : ℕ+ // n ≠ m}, 1 / (1 + |((n.val : ℕ) : ℝ) - (m : ℕ)|) ^ s) ≤
      grochenigKernelConst s / δ ^ s := by
  let e : {n : ℕ+ // n ≠ m} ≃ {n : ℕ+ // n ∈ (Set.univ : Set ℕ+) ∧ n ≠ m} :=
    { toFun := fun n ↦ ⟨n.val, Set.mem_univ _, n.property⟩
      invFun := fun n ↦ ⟨n.val, n.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heq : (∑' n : {n : ℕ+ // n ≠ m}, 1 / (1 + |((n.val : ℕ) : ℝ) - (m : ℕ)|) ^ s) =
      ∑' n : {n : ℕ+ // n ∈ (Set.univ : Set ℕ+) ∧ n ≠ m},
        1 / (1 + |((n.val : ℕ) : ℝ) - (m : ℕ)|) ^ s :=
    e.tsum_eq fun n ↦ 1 / (1 + |((n.val : ℕ) : ℝ) - (m : ℕ)|) ^ s
  rw [heq]
  exact tsum_one_add_abs_sub_pnat_rpow_le_of_separated hs hδ
    (fun x _ y _ hxy ↦ hsep x y hxy) (Set.mem_univ m)

/-- Specialization of `iSup_tsum_one_add_abs_sub_pnat_le_of_separated` to
`Q = Set.univ : Set ℕ+`: for `1 < s`, `δ > 0`, and
`∀ x y : ℕ+, x ≠ y → δ ≤ |((x : ℕ) : ℝ) - (y : ℕ)|`,
`⨆ m : ℕ+, ∑' n : {n : ℕ+ // n ≠ m}, 1 / (1 + |((n.1 : ℕ) : ℝ) - (m : ℕ)|) ^ s` is at most
`grochenigKernelConst s / δ ^ s`. -/
theorem iSup_tsum_one_add_abs_sub_pnat_ne_le_of_separated {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ)
    (hsep : ∀ x y : ℕ+, x ≠ y → δ ≤ |((x : ℕ) : ℝ) - (y : ℕ)|) :
    (⨆ m : ℕ+, ∑' n : {n : ℕ+ // n ≠ m}, 1 / (1 + |((n.val : ℕ) : ℝ) - (m : ℕ)|) ^ s) ≤
      grochenigKernelConst s / δ ^ s :=
  Real.iSup_le (tsum_one_add_abs_sub_pnat_rpow_ne_le_of_separated hs hδ hsep)
    (div_nonneg (grochenigKernelConst_pos hs).le (rpow_nonneg hδ.le _))

/-- Unconditional `δ = 1` decay bound on `ℕ+`: distinct positive integers are at distance `≥ 1`,
so `⨆ m : ℕ+, ∑' n : {n : ℕ+ // n ≠ m}, 1 / (1 + |((n.1 : ℕ) : ℝ) - (m : ℕ)|) ^ s` is at most
`grochenigKernelConst s`. -/
theorem iSup_tsum_one_add_abs_sub_pnat_ne_le {s : ℝ} (hs : 1 < s) :
    (⨆ m : ℕ+, ∑' n : {n : ℕ+ // n ≠ m}, 1 / (1 + |((n.val : ℕ) : ℝ) - (m : ℕ)|) ^ s) ≤
      grochenigKernelConst s := by
  have hsep : ∀ x y : ℕ+, x ≠ y → (1 : ℝ) ≤ |((x : ℕ) : ℝ) - (y : ℕ)| := fun x y hxy ↦ by
    have hne : ((x : ℕ) : ℤ) ≠ ((y : ℕ) : ℤ) :=
      fun h ↦ hxy (PNat.coe_injective (Int.ofNat.inj h))
    have hge : (1 : ℤ) ≤ |((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hne)
    exact_mod_cast hge
  simpa using iSup_tsum_one_add_abs_sub_pnat_ne_le_of_separated hs zero_lt_one hsep

/-- Guarded `sInf` equivalence for separation hypotheses: when `Q` is `Nontrivial` (at least two
distinct points, preventing `sInf ∅ = 0`), `δ ≤ sInf {|f x - f y| : x, y ∈ Q, x ≠ y}` is equivalent
to `∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |f x - f y|`. -/
theorem le_sInf_abs_sub_iff_of_nontrivial {α : Type*} (f : α → ℝ) {Q : Set α}
    (hQ : Q.Nontrivial) {δ : ℝ} :
    δ ≤ sInf ((fun p : α × α ↦ |f p.1 - f p.2|) ''
      {p : α × α | p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 ≠ p.2}) ↔
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |f x - f y| := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hQ
  have hne : ((fun p : α × α ↦ |f p.1 - f p.2|) ''
      {p : α × α | p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 ≠ p.2}).Nonempty :=
    ⟨|f x₀ - f y₀|, ⟨(x₀, y₀), ⟨hx₀, hy₀, hxy₀⟩, rfl⟩⟩
  have hbdd : BddBelow ((fun p : α × α ↦ |f p.1 - f p.2|) ''
      {p : α × α | p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 ≠ p.2}) :=
    ⟨0, by rintro _ ⟨p, _, rfl⟩; exact abs_nonneg _⟩
  rw [le_csInf_iff hbdd hne]
  constructor
  · intro h x hx y hy hxy
    exact h _ ⟨(x, y), ⟨hx, hy, hxy⟩, rfl⟩
  · rintro h _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
    exact h x hx y hy hxy

/-- Positive-threshold `sInf` equivalence without assuming `Q.Nontrivial` in advance: for `0 < δ`,
`δ ≤ sInf {|f x - f y| : x, y ∈ Q, x ≠ y}` holds iff `Q.Nontrivial` and
`∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |f x - f y|`. -/
theorem le_sInf_abs_sub_iff_of_pos {α : Type*} (f : α → ℝ) {Q : Set α} {δ : ℝ} (hδ : 0 < δ) :
    δ ≤ sInf ((fun p : α × α ↦ |f p.1 - f p.2|) ''
      {p : α × α | p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 ≠ p.2}) ↔
      Q.Nontrivial ∧ ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |f x - f y| := by
  by_cases hQ : Q.Nontrivial
  · simp [le_sInf_abs_sub_iff_of_nontrivial f hQ, hQ]
  · have hempty : ((fun p : α × α ↦ |f p.1 - f p.2|) ''
        {p : α × α | p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 ≠ p.2}) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, _⟩
      exact hQ ⟨x, hx, y, hy, hxy⟩
    rw [hempty, Real.sInf_empty]
    simp [hδ.not_ge, hQ]

/-- On `Set.univ : Set ℕ+` (which is automatically nontrivial via `1 ≠ 2`),
`δ ≤ sInf {|x - y| : x ≠ y}` is unconditionally equivalent to
`∀ x y : ℕ+, x ≠ y → δ ≤ |((x : ℕ) : ℝ) - (y : ℕ)|`. -/
theorem le_sInf_abs_sub_pnat_univ_iff {δ : ℝ} :
    δ ≤ sInf ((fun p : ℕ+ × ℕ+ ↦ |((p.1 : ℕ) : ℝ) - (p.2 : ℕ)|) ''
      {p : ℕ+ × ℕ+ | p.1 ≠ p.2}) ↔
      ∀ x y : ℕ+, x ≠ y → δ ≤ |((x : ℕ) : ℝ) - (y : ℕ)| := by
  have hnt : (Set.univ : Set ℕ+).Nontrivial :=
    ⟨1, Set.mem_univ _, 2, Set.mem_univ _, by decide⟩
  have heq : {p : ℕ+ × ℕ+ | p.1 ∈ (Set.univ : Set ℕ+) ∧ p.2 ∈ (Set.univ : Set ℕ+) ∧ p.1 ≠ p.2} =
      {p : ℕ+ × ℕ+ | p.1 ≠ p.2} := by
    ext p; simp
  have hiff := le_sInf_abs_sub_iff_of_nontrivial (fun n : ℕ+ ↦ ((n : ℕ) : ℝ)) hnt (δ := δ)
  rw [heq] at hiff
  simpa using hiff

/-- `sInf`-hypothesis version of `iSup_tsum_one_add_abs_sub_nat_le_of_separated` for any
`Q : Set ℕ` and `0 < δ`. -/
theorem iSup_tsum_one_add_abs_sub_nat_le_of_le_sInf {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ)
    {Q : Set ℕ}
    (hinf : δ ≤ sInf ((fun p : ℕ × ℕ ↦ |(p.1 : ℝ) - p.2|) ''
      {p : ℕ × ℕ | p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 ≠ p.2})) :
    (⨆ m : Q, ∑' n : {n : ℕ // n ∈ Q ∧ n ≠ m.val}, 1 / (1 + |(n.val : ℝ) - m.val|) ^ s) ≤
      grochenigKernelConst s / δ ^ s :=
  iSup_tsum_one_add_abs_sub_nat_le_of_separated hs hδ
    ((le_sInf_abs_sub_iff_of_pos (fun n : ℕ ↦ (n : ℝ)) hδ).mp hinf).2

/-- `sInf`-hypothesis version of `iSup_tsum_one_add_abs_sub_pnat_le_of_separated` for any
`Q : Set ℕ+` and `0 < δ`. -/
theorem iSup_tsum_one_add_abs_sub_pnat_le_of_le_sInf {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ)
    {Q : Set ℕ+}
    (hinf : δ ≤ sInf ((fun p : ℕ+ × ℕ+ ↦ |((p.1 : ℕ) : ℝ) - (p.2 : ℕ)|) ''
      {p : ℕ+ × ℕ+ | p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 ≠ p.2})) :
    (⨆ m : Q, ∑' n : {n : ℕ+ // n ∈ Q ∧ n ≠ m.val},
        1 / (1 + |((n.val : ℕ) : ℝ) - (m.val : ℕ)|) ^ s) ≤
      grochenigKernelConst s / δ ^ s :=
  iSup_tsum_one_add_abs_sub_pnat_le_of_separated hs hδ
    ((le_sInf_abs_sub_iff_of_pos (fun n : ℕ+ ↦ ((n : ℕ) : ℝ)) hδ).mp hinf).2

/-- `sInf`-hypothesis version of `iSup_tsum_one_add_abs_sub_pnat_ne_le_of_separated` on
`Set.univ : Set ℕ+`. -/
theorem iSup_tsum_one_add_abs_sub_pnat_ne_le_of_le_sInf {s δ : ℝ} (hs : 1 < s) (hδ : 0 < δ)
    (hinf : δ ≤ sInf ((fun p : ℕ+ × ℕ+ ↦ |((p.1 : ℕ) : ℝ) - (p.2 : ℕ)|) ''
      {p : ℕ+ × ℕ+ | p.1 ≠ p.2})) :
    (⨆ m : ℕ+, ∑' n : {n : ℕ+ // n ≠ m}, 1 / (1 + |((n.val : ℕ) : ℝ) - (m : ℕ)|) ^ s) ≤
      grochenigKernelConst s / δ ^ s :=
  iSup_tsum_one_add_abs_sub_pnat_ne_le_of_separated hs hδ (le_sInf_abs_sub_pnat_univ_iff.mp hinf)

end Separated

/-! ### Concrete witnesses and sharpness -/

section Witnesses

/-- For every `s ≥ 2`, `grochenigKernelConst s ≤ 4`. -/
theorem grochenigKernelConst_le_four {s : ℝ} (hs : 2 ≤ s) : grochenigKernelConst s ≤ 4 := by
  have hs1 : 1 < s := by linarith
  rw [grochenigKernelConst_def, tsum_nat_add_one_rpow_neg_eq hs1]
  have hle : ∑' n : ℕ, (n : ℝ) ^ (-s) ≤ 2 := TauCeti.tsum_nat_rpow_neg_le_two hs
  linarith

/-- Explicit constant bound at `s = 2`: `grochenigKernelConst 2 ≤ 4`. -/
theorem grochenigKernelConst_two_le_four : grochenigKernelConst 2 ≤ 4 :=
  grochenigKernelConst_le_four le_rfl

/-- Sharpness (`s ≤ 1`): for every `x : ℝ`, the localized kernel series over `ℕ+` diverges
whenever `s ≤ 1`. -/
theorem not_summable_one_add_abs_sub_pnat_rpow_of_le_one {s : ℝ} (hs : s ≤ 1) (x : ℝ) :
    ¬ Summable fun n : ℕ+ ↦ 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s := by
  intro hsum
  have hle : ∀ n : ℕ+, (1 / (2 + |x|)) * (1 / ((n : ℕ) : ℝ)) ≤
      1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    have hbase : 1 + |((n : ℕ) : ℝ) - x| ≤ (2 + |x|) * ((n : ℕ) : ℝ) := by
      have htri : |((n : ℕ) : ℝ) - x| ≤ ((n : ℕ) : ℝ) + |x| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le ((n : ℕ) : ℝ) (-x)
      nlinarith [abs_nonneg x]
    have hpow1 : (1 + |((n : ℕ) : ℝ) - x|) ^ s ≤ (1 + |((n : ℕ) : ℝ) - x|) ^ (1 : ℝ) :=
      rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg _)) hs
    rw [rpow_one] at hpow1
    have hpow : (1 + |((n : ℕ) : ℝ) - x|) ^ s ≤ (2 + |x|) * ((n : ℕ) : ℝ) := hpow1.trans hbase
    have hpos_den : 0 < (1 + |((n : ℕ) : ℝ) - x|) ^ s := rpow_pos_of_pos (by positivity) _
    calc (1 / (2 + |x|)) * (1 / ((n : ℕ) : ℝ))
        = 1 / ((2 + |x|) * ((n : ℕ) : ℝ)) := by rw [one_div_mul_one_div]
      _ ≤ 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s := one_div_le_one_div_of_le hpos_den hpow
  have hpnat_sum : Summable fun n : ℕ+ ↦ (1 / (2 + |x|)) * (1 / ((n : ℕ) : ℝ)) :=
    hsum.of_nonneg_of_le (fun _ ↦ by positivity) hle
  have hharm_pnat : Summable fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ) := by
    have hc : (2 + |x|) ≠ 0 := by positivity
    simpa [hc] using hpnat_sum.mul_left (2 + |x|)
  have hharm_nat : Summable fun n : ℕ ↦ 1 / (n : ℝ) := by
    rw [← summable_nat_add_iff 1]
    let f : ℕ → ℕ+ := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
    have hf_inj : Function.Injective f := fun a b h ↦ by
      have hv : (f a).val = (f b).val := congrArg PNat.val h
      simpa [f] using hv
    have hcomp : Summable ((fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ)) ∘ f) :=
      hharm_pnat.comp_injective hf_inj
    refine hcomp.congr fun k ↦ ?_
    dsimp [f]
    rfl
  exact not_summable_one_div_natCast hharm_nat

/-- Sharpness witness (`s = 1`): for every `x : ℝ`, the localized kernel series over `ℕ+`
diverges at exponent `s = 1`. -/
theorem not_summable_one_add_abs_sub_pnat_one (x : ℝ) :
    ¬ Summable fun n : ℕ+ ↦ 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ (1 : ℝ) :=
  not_summable_one_add_abs_sub_pnat_rpow_of_le_one le_rfl x

/-- Complete threshold characterization over `ℕ+`: for any `x : ℝ`,
`n ↦ 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s` is summable iff `1 < s`. -/
theorem summable_one_add_abs_sub_pnat_rpow_iff (s x : ℝ) :
    (Summable fun n : ℕ+ ↦ 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s) ↔ 1 < s :=
  ⟨fun h ↦ lt_of_not_ge fun hs ↦ not_summable_one_add_abs_sub_pnat_rpow_of_le_one hs x h,
    fun hs ↦ summable_one_add_abs_sub_pnat_rpow hs x⟩

/-- Guard sharpness witness: on a singleton subset `{1} : Set ℕ+`, pairwise separation at distance
`1` holds vacuously, while the unguarded real infimum `sInf ∅ = 0` fails `1 ≤ sInf ...`. -/
theorem not_le_sInf_abs_sub_singleton :
    (∀ x ∈ ({1} : Set ℕ+), ∀ y ∈ ({1} : Set ℕ+), x ≠ y →
      (1 : ℝ) ≤ |((x : ℕ) : ℝ) - (y : ℕ)|) ∧
    ¬ ((1 : ℝ) ≤ sInf ((fun p : ℕ+ × ℕ+ ↦ |((p.1 : ℕ) : ℝ) - (p.2 : ℕ)|) ''
      {p : ℕ+ × ℕ+ | p.1 ∈ ({1} : Set ℕ+) ∧ p.2 ∈ ({1} : Set ℕ+) ∧ p.1 ≠ p.2})) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, fun h ↦ ?_⟩
  · simp only [Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  · have hnt := ((le_sInf_abs_sub_iff_of_pos (fun n : ℕ+ ↦ ((n : ℕ) : ℝ)) zero_lt_one).mp h).1
    obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    simp only [Set.mem_singleton_iff] at hx hy
    exact hxy (hx.trans hy.symm)

end Witnesses

end Real
