module

public import PaperLib.Combinatorics.Words.BlockSubstitution.Basic
public import PaperLib.Combinatorics.Words.NonErasingMorphism
public import PaperLib.Combinatorics.Words.Normal

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Window, Prefix, and Logarithmic Factor Frequencies and Preimage Decompositions

Asymptotic factor frequencies for infinite words `ℕ → A` and block-occurrence / preimage
decompositions under free monoid morphisms, bridged to `PaperLib.InfiniteWord.HasWordFrequency`
(`PaperLib.Combinatorics.Words.BlockSubstitution.Basic`):

1. **Ordinary and logarithmic factor frequencies (`InfiniteWord`)**: `windowOccCount`,
   `windowFrequency`, `HasFactorFrequency`, `infSlice_zero_eq_infPrefix`, `asymptoticFreq`,
   `logarithmicFrequency`, and `HasLogarithmicFrequency`.
2. **Equivalence of window and prefix frequencies (`InfiniteWord`)**:
   `wordOccurrenceCount_le_windowOccCount`, `windowOccCount_le_wordOccurrenceCount_add`,
   `tendsto_windowFrequency_sub_wordFrequency`, `hasFactorFrequency_iff_hasWordFrequency`,
   `hasWordFrequency_asymptoticFreq`, `limsup_windowFrequency_eq_limsup_wordFrequency`,
   `liminf_windowFrequency_eq_liminf_wordFrequency`, and `windowOccCount_singleton`.
3. **Block-preimage decompositions (`InfiniteWord`)**: `internalOccCount`,
   `crossBoundaryOccCount`, `wordOccurrenceCount_map_eq_add`, `crossBoundaryOccCount_le`,
   `internalOccCount_eq_sum_count`, `preimageIndex`, `preimageLength`, `preimageLength_le`,
   `lt_preimageLength_add`, `infSlice_preimageLength`, `wordOccurrenceCount_preimageLength_le`,
   `wordOccurrenceCount_lt_preimageLength_add`, and `tendsto_preimageIndex`.

## References

* Shuo Li, *Letter frequency vs factor frequency in pure morphic words*, arXiv:2405.18696 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter

namespace InfiniteWord

open PaperLib.InfiniteWord

/-! ### 1. Window, Prefix, and Logarithmic Factor Frequencies -/

section FactorFrequencies

variable {A B : Type*}

/-- Number of starting indices `i < n` at which `v` occurs in `w : ℕ → A`, i.e.,
`infSlice w i v.length = v`. -/
noncomputable def windowOccCount (v : List A) (w : ℕ → A) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun i ↦ infSlice w i v.length = v).card

/-- Definitional expansion of `InfiniteWord.windowOccCount`. -/
theorem windowOccCount_def (v : List A) (w : ℕ → A) (n : ℕ) :
    windowOccCount v w n = (by
      classical
      exact ((Finset.range n).filter fun i ↦ infSlice w i v.length = v).card) := (rfl)

/-- Characterization of `windowOccCount` using a supplied `[DecidableEq A]` instance. -/
theorem windowOccCount_eq_card [DecidableEq A] (v : List A) (w : ℕ → A) (n : ℕ) :
    windowOccCount v w n = ((Finset.range n).filter fun i ↦ infSlice w i v.length = v).card := by
  rw [windowOccCount_def]
  convert rfl

@[simp, grind =] theorem windowOccCount_zero (v : List A) (w : ℕ → A) :
    windowOccCount v w 0 = 0 := by
  classical
  simp [windowOccCount_def]

@[simp, grind =] theorem windowOccCount_nil (w : ℕ → A) (n : ℕ) :
    windowOccCount [] w n = n := by
  classical
  simp [windowOccCount_def]

/-- `windowOccCount v w n` never exceeds `n`. -/
theorem windowOccCount_le (v : List A) (w : ℕ → A) (n : ℕ) : windowOccCount v w n ≤ n := by
  classical
  rw [windowOccCount_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Empirical window frequency `windowOccCount v w n / n` (`0` at `n = 0`). -/
noncomputable def windowFrequency (v : List A) (w : ℕ → A) (n : ℕ) : ℝ :=
  (windowOccCount v w n : ℝ) / (n : ℝ)

/-- Definitional expansion of `InfiniteWord.windowFrequency`. -/
theorem windowFrequency_def (v : List A) (w : ℕ → A) (n : ℕ) :
    windowFrequency v w n = (windowOccCount v w n : ℝ) / (n : ℝ) := (rfl)

@[simp, grind =] theorem windowFrequency_zero (v : List A) (w : ℕ → A) :
    windowFrequency v w 0 = 0 := by
  simp [windowFrequency_def]

/-- Window frequency is nonnegative. -/
theorem windowFrequency_nonneg (v : List A) (w : ℕ → A) (n : ℕ) :
    0 ≤ windowFrequency v w n := by
  rw [windowFrequency_def]; positivity

/-- Window frequency never exceeds `1`. -/
theorem windowFrequency_le_one (v : List A) (w : ℕ → A) (n : ℕ) :
    windowFrequency v w n ≤ 1 := by
  rw [windowFrequency_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr
      (Nat.cast_le.mpr (windowOccCount_le v w n))

/-- `r : ℝ` is the ordinary factor frequency of `v` in `w` if `windowFrequency v w n → r`. -/
def HasFactorFrequency (w : ℕ → A) (v : List A) (r : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ windowFrequency v w n) atTop (nhds r)

/-- Definitional expansion of `InfiniteWord.HasFactorFrequency`. -/
theorem hasFactorFrequency_def (w : ℕ → A) (v : List A) (r : ℝ) :
    HasFactorFrequency w v r = Tendsto (fun n : ℕ ↦ windowFrequency v w n) atTop (nhds r) := (rfl)

@[simp, grind =] theorem hasFactorFrequency_iff {w : ℕ → A} {v : List A} {r : ℝ} :
    HasFactorFrequency w v r ↔
      Tendsto (fun n : ℕ ↦ windowFrequency v w n) atTop (nhds r) := Iff.rfl

/-- The zero-based prefix slice `infSlice w 0 n` coincides with canonical `List.infPrefix w n`. -/
theorem infSlice_zero_eq_infPrefix (w : ℕ → A) (n : ℕ) :
    infSlice w 0 n = List.infPrefix w n := by
  rw [← list_infSlice_eq_infSlice, List.infSlice_zero_left]

/-- Asymptotic window factor frequency
`Filter.limUnder Filter.atTop (fun n ↦ windowFrequency v w n)` of a factor `v` in `w`. -/
noncomputable def asymptoticFreq (w : ℕ → A) (v : List A) : ℝ :=
  Filter.limUnder Filter.atTop (fun n ↦ windowFrequency v w n)

/-- Definitional expansion of `InfiniteWord.asymptoticFreq`. -/
theorem asymptoticFreq_def (w : ℕ → A) (v : List A) :
    asymptoticFreq w v = Filter.limUnder Filter.atTop (fun n ↦ windowFrequency v w n) := (rfl)

/-- If `w` has ordinary factor frequency `r` for `v`, then `asymptoticFreq w v = r`. -/
theorem asymptoticFreq_eq_of_hasFactorFrequency {w : ℕ → A} {v : List A} {r : ℝ}
    (h : HasFactorFrequency w v r) : asymptoticFreq w v = r :=
  (hasFactorFrequency_iff.mp h).limUnder_eq

/-- If `v` has a factor frequency in `w`, then `0 ≤ asymptoticFreq w v`. -/
theorem asymptoticFreq_nonneg_of_hasFactorFrequency {w : ℕ → A} {v : List A} {r : ℝ}
    (h : HasFactorFrequency w v r) : 0 ≤ asymptoticFreq w v :=
  (asymptoticFreq_eq_of_hasFactorFrequency h).symm ▸
    ge_of_tendsto (hasFactorFrequency_iff.mp h)
      (Filter.Eventually.of_forall fun n ↦ windowFrequency_nonneg v w n)

/-- If `v` has a factor frequency in `w`, then `asymptoticFreq w v ≤ 1`. -/
theorem asymptoticFreq_le_one_of_hasFactorFrequency {w : ℕ → A} {v : List A} {r : ℝ}
    (h : HasFactorFrequency w v r) : asymptoticFreq w v ≤ 1 :=
  (asymptoticFreq_eq_of_hasFactorFrequency h).symm ▸
    le_of_tendsto (hasFactorFrequency_iff.mp h)
      (Filter.Eventually.of_forall fun n ↦ windowFrequency_le_one v w n)

/-- If `v` has some factor frequency in `w`, then `asymptoticFreq w v` is that frequency. -/
theorem hasFactorFrequency_asymptoticFreq {w : ℕ → A} {v : List A}
    (h : ∃ r : ℝ, HasFactorFrequency w v r) : HasFactorFrequency w v (asymptoticFreq w v) :=
  let ⟨_, hr⟩ := h; (asymptoticFreq_eq_of_hasFactorFrequency hr).symm ▸ hr

@[simp, grind =] theorem asymptoticFreq_nil (w : ℕ → A) : asymptoticFreq w [] = 1 := by
  refine asymptoticFreq_eq_of_hasFactorFrequency (hasFactorFrequency_iff.mpr ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [windowFrequency_def, windowOccCount_nil, div_self (Nat.cast_ne_zero.mpr (by omega))]

/-- Empirical logarithmic frequency
`(∑ i < n, if infSlice w i v.length = v then 1 / (i + 1) else 0) / log n`
(`0` for `n ≤ 1`). -/
noncomputable def logarithmicFrequency (v : List A) (w : ℕ → A) (n : ℕ) : ℝ := by
  classical
  exact (∑ i ∈ Finset.range n,
    if infSlice w i v.length = v then ((i + 1 : ℕ) : ℝ)⁻¹ else 0) / Real.log (n : ℝ)

/-- Definitional expansion of `InfiniteWord.logarithmicFrequency`. -/
theorem logarithmicFrequency_def (v : List A) (w : ℕ → A) (n : ℕ) :
    logarithmicFrequency v w n = (by
      classical
      exact (∑ i ∈ Finset.range n,
        if infSlice w i v.length = v then ((i + 1 : ℕ) : ℝ)⁻¹ else 0) / Real.log (n : ℝ)) := (rfl)

@[simp, grind =] theorem logarithmicFrequency_zero (v : List A) (w : ℕ → A) :
    logarithmicFrequency v w 0 = 0 := by
  classical
  simp [logarithmicFrequency_def]

@[simp, grind =] theorem logarithmicFrequency_one (v : List A) (w : ℕ → A) :
    logarithmicFrequency v w 1 = 0 := by
  classical
  simp [logarithmicFrequency_def]

/-- Empirical logarithmic frequency is nonnegative for every `n : ℕ`. -/
theorem logarithmicFrequency_nonneg (v : List A) (w : ℕ → A) (n : ℕ) :
    0 ≤ logarithmicFrequency v w n := by
  classical
  rw [logarithmicFrequency_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) ?_
  · split_ifs <;> positivity
  · rcases n with _ | _
    · simp
    · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.succ_pos _))

/-- `r : ℝ` is the logarithmic frequency of `v` in `w` if `logarithmicFrequency v w n → r`. -/
def HasLogarithmicFrequency (w : ℕ → A) (v : List A) (r : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ logarithmicFrequency v w n) atTop (nhds r)

/-- Definitional expansion of `InfiniteWord.HasLogarithmicFrequency`. -/
theorem hasLogarithmicFrequency_def (w : ℕ → A) (v : List A) (r : ℝ) :
    HasLogarithmicFrequency w v r =
      Tendsto (fun n : ℕ ↦ logarithmicFrequency v w n) atTop (nhds r) := (rfl)

@[simp, grind =] theorem hasLogarithmicFrequency_iff {w : ℕ → A} {v : List A} {r : ℝ} :
    HasLogarithmicFrequency w v r ↔
      Tendsto (fun n : ℕ ↦ logarithmicFrequency v w n) atTop (nhds r) := Iff.rfl

end FactorFrequencies

/-! ### 2. Equivalence of Window and Prefix Factor Frequencies -/

section WindowPrefixEquiv

variable {A : Type*}

private lemma take_drop_infSlice_zero_eq {w : ℕ → A} {i m n : ℕ} (him : i + m ≤ n) :
    ((infSlice w 0 n).drop i).take m = infSlice w i m := by
  rw [infSlice_drop, Nat.zero_add, infSlice_take, Nat.min_eq_left (by omega)]

/-- Prefix occurrence count is bounded above by window occurrence count. -/
theorem wordOccurrenceCount_le_windowOccCount [DecidableEq A]
    (v : List A) (w : ℕ → A) (n : ℕ) :
    wordOccurrenceCount v (infSlice w 0 n) ≤ windowOccCount v w n := by
  rw [wordOccurrenceCount_def, windowOccCount_eq_card, length_infSlice]
  refine Finset.card_le_card fun i hi ↦ ?_
  obtain ⟨hir, him, heq⟩ := Finset.mem_filter.mp hi
  rw [take_drop_infSlice_zero_eq him] at heq
  exact Finset.mem_filter.mpr ⟨hir, heq⟩

/-- Window occurrence count exceeds prefix occurrence count by at most `v.length`. -/
theorem windowOccCount_le_wordOccurrenceCount_add [DecidableEq A]
    (v : List A) (w : ℕ → A) (n : ℕ) :
    windowOccCount v w n ≤ wordOccurrenceCount v (infSlice w 0 n) + v.length := by
  let S_win := (Finset.range n).filter fun i ↦ infSlice w i v.length = v
  let S_occ := (Finset.range n).filter
    fun i ↦ i + v.length ≤ n ∧ ((infSlice w 0 n).drop i).take v.length = v
  have hsub : S_occ ⊆ S_win := fun i hi ↦ by
    obtain ⟨hir, him, heq⟩ := Finset.mem_filter.mp hi
    rw [take_drop_infSlice_zero_eq him] at heq
    exact Finset.mem_filter.mpr ⟨hir, heq⟩
  have hsdiff : S_win \ S_occ ⊆ Finset.Ico (n - v.length) n := fun i hi ↦ by
    obtain ⟨hwin, hnot⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hir, heq⟩ := Finset.mem_filter.mp hwin
    have hin : i < n := Finset.mem_range.mp hir
    refine Finset.mem_Ico.mpr ⟨?_, hin⟩
    by_contra hlt
    apply hnot
    have him : i + v.length ≤ n := by omega
    refine Finset.mem_filter.mpr ⟨hir, him, ?_⟩
    rwa [take_drop_infSlice_zero_eq him]
  have hcard : S_win.card = (S_win \ S_occ).card + S_occ.card := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hrem : (S_win \ S_occ).card ≤ v.length :=
    (Finset.card_le_card hsdiff).trans (by rw [Nat.card_Ico]; omega)
  rw [windowOccCount_eq_card, wordOccurrenceCount_def, length_infSlice]
  exact show S_win.card ≤ S_occ.card + v.length by omega

/-- The difference between window frequency and prefix-occurrence frequency converges to `0`. -/
theorem tendsto_windowFrequency_sub_wordFrequency [DecidableEq A]
    (v : List A) (w : ℕ → A) :
    Tendsto (fun n : ℕ ↦ windowFrequency v w n - wordFrequency v (infSlice w 0 n))
      atTop (nhds 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hupper : Tendsto (fun n : ℕ ↦ (v.length : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (v.length : ℝ) * (1 / (n : ℝ))) atTop
        (nhds ((v.length : ℝ) * 0)) :=
      tendsto_one_div_atTop_nhds_zero_nat.const_mul (v.length : ℝ)
    rw [mul_zero] at h0
    exact h0.congr fun n ↦ by rw [mul_one_div]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hupper
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (wordOccurrenceCount v (infSlice w 0 n) : ℝ) ≤ (windowOccCount v w n : ℝ) :=
    Nat.cast_le.mpr (wordOccurrenceCount_le_windowOccCount v w n)
  have h2 : (windowOccCount v w n : ℝ) ≤
      (wordOccurrenceCount v (infSlice w 0 n) : ℝ) + (v.length : ℝ) := by
    exact_mod_cast windowOccCount_le_wordOccurrenceCount_add v w n
  dsimp only [Function.comp_apply]
  rw [windowFrequency_def, wordFrequency_def, length_infSlice, ← sub_div, abs_div,
    abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hn_pos.le

/-- Ordinary window factor frequency exists with value `r` iff canonical prefix word frequency
`HasWordFrequency w v r` holds. -/
theorem hasFactorFrequency_iff_hasWordFrequency [DecidableEq A]
    (w : ℕ → A) (v : List A) (r : ℝ) :
    HasFactorFrequency w v r ↔ HasWordFrequency w v r := by
  rw [hasFactorFrequency_iff, hasWordFrequency_iff]
  have hdiff : Tendsto (fun n : ℕ ↦ windowFrequency v w n - wordFrequency v (List.infPrefix w n))
      atTop (nhds 0) :=
    (tendsto_windowFrequency_sub_wordFrequency v w).congr fun n ↦ by
      rw [infSlice_zero_eq_infPrefix]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [sub_zero, sub_sub_cancel] using h.sub hdiff
  · simpa only [zero_add, sub_add_cancel] using hdiff.add h

/-- If `v` has some canonical prefix word frequency in `w`, then `asymptoticFreq w v` is that
frequency. -/
theorem hasWordFrequency_asymptoticFreq [DecidableEq A] {w : ℕ → A} {v : List A}
    (h : ∃ r : ℝ, HasWordFrequency w v r) : HasWordFrequency w v (asymptoticFreq w v) :=
  let ⟨r, hr⟩ := h
  (hasFactorFrequency_iff_hasWordFrequency w v _).mp
    (hasFactorFrequency_asymptoticFreq ⟨r, (hasFactorFrequency_iff_hasWordFrequency w v r).mpr hr⟩)

private lemma limsup_eq_of_tendsto_sub_zero {f g : ℕ → ℝ}
    (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ n, g n ∈ Set.Icc (0 : ℝ) 1)
    (hd : Tendsto (fun n ↦ f n - g n) atTop (nhds 0)) :
    limsup f atTop = limsup g atTop := by
  have hd_mem : ∀ᶠ n in atTop, f n - g n ∈ Set.Icc (-1 : ℝ) 1 :=
    Eventually.of_forall fun n ↦
      ⟨by linarith [(hf n).1, (hg n).2], by linarith [(hf n).2, (hg n).1]⟩
  have hd'_mem : ∀ᶠ n in atTop, g n - f n ∈ Set.Icc (-1 : ℝ) 1 :=
    Eventually.of_forall fun n ↦
      ⟨by linarith [(hf n).2, (hg n).1], by linarith [(hf n).1, (hg n).2]⟩
  have hd_lim : limsup (fun n ↦ f n - g n) atTop = 0 := hd.limsup_eq
  have hneg : Tendsto (fun n ↦ g n - f n) atTop (nhds 0) := by
    simpa only [neg_zero, neg_sub] using hd.neg
  have hd'_lim : limsup (fun n ↦ g n - f n) atTop = 0 := hneg.limsup_eq
  refine le_antisymm ?_ ?_
  · calc limsup f atTop
        = limsup (fun n ↦ g n + (f n - g n)) atTop :=
          limsup_congr (Eventually.of_forall fun n ↦ by ring)
      _ ≤ limsup g atTop + limsup (fun n ↦ f n - g n) atTop :=
          limsup_add_le_of_eventually_mem_Icc (Eventually.of_forall hg) hd_mem
      _ = limsup g atTop := by rw [hd_lim, add_zero]
  · calc limsup g atTop
        = limsup (fun n ↦ f n + (g n - f n)) atTop :=
          limsup_congr (Eventually.of_forall fun n ↦ by ring)
      _ ≤ limsup f atTop + limsup (fun n ↦ g n - f n) atTop :=
          limsup_add_le_of_eventually_mem_Icc (Eventually.of_forall hf) hd'_mem
      _ = limsup f atTop := by rw [hd'_lim, add_zero]

private lemma liminf_eq_of_tendsto_sub_zero {f g : ℕ → ℝ}
    (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ n, g n ∈ Set.Icc (0 : ℝ) 1)
    (hd : Tendsto (fun n ↦ f n - g n) atTop (nhds 0)) :
    liminf f atTop = liminf g atTop := by
  have hd_mem : ∀ᶠ n in atTop, f n - g n ∈ Set.Icc (-1 : ℝ) 1 :=
    Eventually.of_forall fun n ↦
      ⟨by linarith [(hf n).1, (hg n).2], by linarith [(hf n).2, (hg n).1]⟩
  have hd'_mem : ∀ᶠ n in atTop, g n - f n ∈ Set.Icc (-1 : ℝ) 1 :=
    Eventually.of_forall fun n ↦
      ⟨by linarith [(hf n).2, (hg n).1], by linarith [(hf n).1, (hg n).2]⟩
  have hd_lim : limsup (fun n ↦ f n - g n) atTop = 0 := hd.limsup_eq
  have hneg : Tendsto (fun n ↦ g n - f n) atTop (nhds 0) := by
    simpa only [neg_zero, neg_sub] using hd.neg
  have hd'_lim : limsup (fun n ↦ g n - f n) atTop = 0 := hneg.limsup_eq
  refine le_antisymm ?_ ?_
  · calc liminf f atTop
        = liminf (fun n ↦ g n + (f n - g n)) atTop :=
          liminf_congr (Eventually.of_forall fun n ↦ by ring)
      _ ≤ liminf g atTop + limsup (fun n ↦ f n - g n) atTop :=
          liminf_add_le_liminf_add_limsup_of_eventually_mem_Icc (Eventually.of_forall hg) hd_mem
      _ = liminf g atTop := by rw [hd_lim, add_zero]
  · calc liminf g atTop
        = liminf (fun n ↦ f n + (g n - f n)) atTop :=
          liminf_congr (Eventually.of_forall fun n ↦ by ring)
      _ ≤ liminf f atTop + limsup (fun n ↦ g n - f n) atTop :=
          liminf_add_le_liminf_add_limsup_of_eventually_mem_Icc (Eventually.of_forall hf) hd'_mem
      _ = liminf f atTop := by rw [hd'_lim, add_zero]

/-- `Filter.limsup` of empirical window frequency equals `Filter.limsup` of prefix-occurrence
frequency. -/
theorem limsup_windowFrequency_eq_limsup_wordFrequency [DecidableEq A]
    (v : List A) (w : ℕ → A) :
    limsup (fun n : ℕ ↦ windowFrequency v w n) atTop =
      limsup (fun n : ℕ ↦ wordFrequency v (infSlice w 0 n)) atTop :=
  limsup_eq_of_tendsto_sub_zero
    (fun n ↦ ⟨windowFrequency_nonneg v w n, windowFrequency_le_one v w n⟩)
    (fun _ ↦ ⟨wordFrequency_nonneg _ _, wordFrequency_le_one _ _⟩)
    (tendsto_windowFrequency_sub_wordFrequency v w)

/-- `Filter.liminf` of empirical window frequency equals `Filter.liminf` of prefix-occurrence
frequency. -/
theorem liminf_windowFrequency_eq_liminf_wordFrequency [DecidableEq A]
    (v : List A) (w : ℕ → A) :
    liminf (fun n : ℕ ↦ windowFrequency v w n) atTop =
      liminf (fun n : ℕ ↦ wordFrequency v (infSlice w 0 n)) atTop :=
  liminf_eq_of_tendsto_sub_zero
    (fun n ↦ ⟨windowFrequency_nonneg v w n, windowFrequency_le_one v w n⟩)
    (fun _ ↦ ⟨wordFrequency_nonneg _ _, wordFrequency_le_one _ _⟩)
    (tendsto_windowFrequency_sub_wordFrequency v w)

/-- For a single letter `[a]`, `windowOccCount [a] w n = wordOccurrenceCount [a] (infSlice w 0 n)`
identically for every `n : ℕ`. -/
theorem windowOccCount_singleton [DecidableEq A] (a : A) (w : ℕ → A) (n : ℕ) :
    windowOccCount [a] w n = wordOccurrenceCount [a] (infSlice w 0 n) := by
  refine le_antisymm ?_ (wordOccurrenceCount_le_windowOccCount [a] w n)
  rw [windowOccCount_eq_card, wordOccurrenceCount_def, length_infSlice]
  refine Finset.card_le_card fun i hi ↦ ?_
  obtain ⟨hir, heq⟩ := Finset.mem_filter.mp hi
  have hin : i + [a].length ≤ n := by simpa using Finset.mem_range.mp hir
  refine Finset.mem_filter.mpr ⟨hir, hin, ?_⟩
  rwa [take_drop_infSlice_zero_eq hin]

end WindowPrefixEquiv

/-! ### 3. Block Occurrence Decompositions and Preimage Factorization -/

section BlockPreimage

variable {A B : Type*}

private lemma list_flatMap_eq_flatten_map {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- Internal block occurrence count `∑_{i < |u|} |φ(u_i)|_v`. -/
def internalOccCount [DecidableEq B] (φ : FreeMonoid A →* FreeMonoid B)
    (v : List B) (u : List A) : ℕ :=
  (u.map fun a ↦ wordOccurrenceCount v (φ (FreeMonoid.of a)).toList).sum

/-- Definitional formula for `InfiniteWord.internalOccCount`. -/
theorem internalOccCount_def [DecidableEq B] (φ : FreeMonoid A →* FreeMonoid B)
    (v : List B) (u : List A) :
    internalOccCount φ v u =
      (u.map fun a ↦ wordOccurrenceCount v (φ (FreeMonoid.of a)).toList).sum := (rfl)

/-- Cross-boundary occurrence count of `v` in `φ(u)`. -/
def crossBoundaryOccCount [DecidableEq B] (φ : FreeMonoid A →* FreeMonoid B)
    (v : List B) (u : List A) : ℕ :=
  wordOccurrenceCount v (φ (FreeMonoid.ofList u)).toList - internalOccCount φ v u

/-- Definitional formula for `InfiniteWord.crossBoundaryOccCount`. -/
theorem crossBoundaryOccCount_def [DecidableEq B] (φ : FreeMonoid A →* FreeMonoid B)
    (v : List B) (u : List A) :
    crossBoundaryOccCount φ v u =
      wordOccurrenceCount v (φ (FreeMonoid.ofList u)).toList - internalOccCount φ v u := (rfl)

/-- Internal block occurrences never exceed total occurrences in `φ(u)`. -/
theorem internalOccCount_le_wordOccurrenceCount [DecidableEq B]
    (φ : FreeMonoid A →* FreeMonoid B) (v : List B) (u : List A) :
    internalOccCount φ v u ≤ wordOccurrenceCount v (φ (FreeMonoid.ofList u)).toList := by
  rw [internalOccCount_def, FreeMonoid.toList_map_ofList, list_flatMap_eq_flatten_map]
  simpa only [List.map_map, Function.comp_def] using
    wordOccurrenceCount_flatten_ge v (u.map fun a ↦ (φ (FreeMonoid.of a)).toList)

/-- Exact decomposition `|φ(u)|_v = internalOccCount φ v u + crossBoundaryOccCount φ v u`. -/
theorem wordOccurrenceCount_map_eq_add [DecidableEq B]
    (φ : FreeMonoid A →* FreeMonoid B) (v : List B) (u : List A) :
    wordOccurrenceCount v (φ (FreeMonoid.ofList u)).toList =
      internalOccCount φ v u + crossBoundaryOccCount φ v u := by
  rw [crossBoundaryOccCount_def]
  have hle := internalOccCount_le_wordOccurrenceCount φ v u
  omega

/-- Cross-boundary occurrences are bounded above by `(u.length - 1) * (v.length - 1)`. -/
theorem crossBoundaryOccCount_le [DecidableEq B]
    (φ : FreeMonoid A →* FreeMonoid B) (v : List B) (u : List A) :
    crossBoundaryOccCount φ v u ≤ (u.length - 1) * (v.length - 1) := by
  rw [crossBoundaryOccCount_def, internalOccCount_def, FreeMonoid.toList_map_ofList,
    list_flatMap_eq_flatten_map]
  have hle := wordOccurrenceCount_flatten_le v (u.map fun a ↦ (φ (FreeMonoid.of a)).toList)
  simp only [List.map_map, List.length_map, Function.comp_def] at hle
  omega

/-- Over a finite alphabet `A`, `internalOccCount φ v u` groups by letter multiplicities
`∑ a : A, |φ(a)|_v * u.count a`. -/
theorem internalOccCount_eq_sum_count [Fintype A] [DecidableEq A] [DecidableEq B]
    (φ : FreeMonoid A →* FreeMonoid B) (v : List B) (u : List A) :
    internalOccCount φ v u =
      ∑ a : A, wordOccurrenceCount v (φ (FreeMonoid.of a)).toList * u.count a := by
  induction u with
  | nil => simp [internalOccCount_def]
  | cons b u ih =>
    rw [internalOccCount_def, List.map_cons, List.sum_cons, ← internalOccCount_def, ih]
    simp only [List.count_cons, mul_add]
    rw [Finset.sum_add_distrib]
    have hsingle :
        (∑ a : A, wordOccurrenceCount v (φ (FreeMonoid.of a)).toList *
            (if b == a then 1 else 0)) =
          wordOccurrenceCount v (φ (FreeMonoid.of b)).toList := by
      have hrewrite :
          (∑ a : A, wordOccurrenceCount v (φ (FreeMonoid.of a)).toList *
              (if b == a then 1 else 0)) =
            ∑ a : A, if a = b then wordOccurrenceCount v (φ (FreeMonoid.of a)).toList else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hab : a = b
        · simp [hab]
        · have hba : b ≠ a := Ne.symm hab
          simp [hab, hba]
      rw [hrewrite]
      simp [Finset.sum_ite_eq']
    rw [hsingle]
    omega

/-- Preimage prefix index `m''` for a prefix `infSlice w 0 m` under a non-erasing morphism
`φ : FreeMonoid A →* FreeMonoid A`: largest `k` with `|(φ (ofList (infSlice w 0 k))).toList| ≤ m`.
-/
noncomputable def preimageIndex (φ : FreeMonoid A →* FreeMonoid A) (hφ : FreeMonoid.IsNonErasing φ)
    (w : ℕ → A) (m : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨m, (Nat.lt_succ_self m).trans_le
    ((length_infSlice w 0 (m + 1)).symm.le.trans (hφ.length_le (infSlice w 0 (m + 1))))⟩ :
    ∃ k, m < (φ (FreeMonoid.ofList (infSlice w 0 (k + 1)))).toList.length)

/-- Definitional expansion of `InfiniteWord.preimageIndex`. -/
theorem preimageIndex_def (φ : FreeMonoid A →* FreeMonoid A) (hφ : FreeMonoid.IsNonErasing φ)
    (w : ℕ → A) (m : ℕ) :
    preimageIndex φ hφ w m = (by
      classical
      exact Nat.find (⟨m, (Nat.lt_succ_self m).trans_le
        ((length_infSlice w 0 (m + 1)).symm.le.trans (hφ.length_le (infSlice w 0 (m + 1))))⟩ :
        ∃ k, m < (φ (FreeMonoid.ofList (infSlice w 0 (k + 1)))).toList.length)) := (rfl)

/-- Image prefix length `m' = |(φ (ofList (infSlice w 0 m''))).toList|`. -/
noncomputable def preimageLength (φ : FreeMonoid A →* FreeMonoid A)
    (hφ : FreeMonoid.IsNonErasing φ) (w : ℕ → A) (m : ℕ) : ℕ :=
  (φ (FreeMonoid.ofList (infSlice w 0 (preimageIndex φ hφ w m)))).toList.length

/-- Definitional expansion of `InfiniteWord.preimageLength`. -/
theorem preimageLength_def (φ : FreeMonoid A →* FreeMonoid A) (hφ : FreeMonoid.IsNonErasing φ)
    (w : ℕ → A) (m : ℕ) :
    preimageLength φ hφ w m =
      (φ (FreeMonoid.ofList (infSlice w 0 (preimageIndex φ hφ w m)))).toList.length := (rfl)

private lemma preimageIndex_spec (φ : FreeMonoid A →* FreeMonoid A) (hφ : FreeMonoid.IsNonErasing φ)
    (w : ℕ → A) (m : ℕ) :
    m < (φ (FreeMonoid.ofList (infSlice w 0 (preimageIndex φ hφ w m + 1)))).toList.length := by
  classical
  exact Nat.find_spec (⟨m, (Nat.lt_succ_self m).trans_le
    ((length_infSlice w 0 (m + 1)).symm.le.trans (hφ.length_le (infSlice w 0 (m + 1))))⟩ :
    ∃ k, m < (φ (FreeMonoid.ofList (infSlice w 0 (k + 1)))).toList.length)

private lemma preimageIndex_min (φ : FreeMonoid A →* FreeMonoid A) (hφ : FreeMonoid.IsNonErasing φ)
    (w : ℕ → A) (m j : ℕ) (hj : j < preimageIndex φ hφ w m) :
    (φ (FreeMonoid.ofList (infSlice w 0 (j + 1)))).toList.length ≤ m := by
  classical
  have hnot := Nat.find_min (⟨m, (Nat.lt_succ_self m).trans_le
    ((length_infSlice w 0 (m + 1)).symm.le.trans (hφ.length_le (infSlice w 0 (m + 1))))⟩ :
    ∃ k, m < (φ (FreeMonoid.ofList (infSlice w 0 (k + 1)))).toList.length) hj
  omega

/-- `preimageLength φ hφ w m ≤ m`. -/
theorem preimageLength_le (φ : FreeMonoid A →* FreeMonoid A) (hφ : FreeMonoid.IsNonErasing φ)
    (w : ℕ → A) (m : ℕ) :
    preimageLength φ hφ w m ≤ m := by
  rw [preimageLength_def]
  cases hk : preimageIndex φ hφ w m with
  | zero => simp
  | succ j => exact preimageIndex_min φ hφ w m j (hk ▸ Nat.lt_succ_self j)

/-- `m < preimageLength φ hφ w m + k₂` whenever `|(φ (of a)).toList| < k₂` for all `a : A`. -/
theorem lt_preimageLength_add (φ : FreeMonoid A →* FreeMonoid A) (hφ : FreeMonoid.IsNonErasing φ)
    (w : ℕ → A) {k₂ : ℕ} (hk₂ : ∀ a : A, (φ (FreeMonoid.of a)).toList.length < k₂) (m : ℕ) :
    m < preimageLength φ hφ w m + k₂ := by
  have hspec := preimageIndex_spec φ hφ w m
  have hstep :
      (φ (FreeMonoid.ofList (infSlice w 0 (preimageIndex φ hφ w m + 1)))).toList.length =
        preimageLength φ hφ w m +
          (φ (FreeMonoid.of (w (preimageIndex φ hφ w m)))).toList.length := by
    rw [preimageLength_def, infSlice_add, infSlice_one, FreeMonoid.ofList_append,
      FreeMonoid.ofList_singleton, map_mul, FreeMonoid.toList_mul, List.length_append]
    simp only [Nat.zero_add]
  have hlt := hk₂ (w (preimageIndex φ hφ w m))
  omega

/-- For any fixed point `subst φ hφ w = w`,
`infSlice w 0 m' = (φ (ofList (infSlice w 0 m''))).toList`. -/
theorem infSlice_preimageLength (φ : FreeMonoid A →* FreeMonoid A) (hφ : FreeMonoid.IsNonErasing φ)
    {w : ℕ → A} (hw : subst φ hφ w = w) (m : ℕ) :
    infSlice w 0 (preimageLength φ hφ w m) =
      (φ (FreeMonoid.ofList (infSlice w 0 (preimageIndex φ hφ w m)))).toList := by
  rw [preimageLength_def]
  conv_lhs => arg 1; rw [← hw]
  exact infSlice_zero_subst_length φ hφ w (preimageIndex φ hφ w m)

/-- Occurrence count monotonicity from `preimageLength φ hφ w m` to `m`. -/
theorem wordOccurrenceCount_preimageLength_le [DecidableEq A]
    (φ : FreeMonoid A →* FreeMonoid A) (hφ : FreeMonoid.IsNonErasing φ) (v : List A)
    (w : ℕ → A) (m : ℕ) :
    wordOccurrenceCount v (infSlice w 0 (preimageLength φ hφ w m)) ≤
      wordOccurrenceCount v (infSlice w 0 m) := by
  have hle := preimageLength_le φ hφ w m
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  conv_rhs => rw [hr, infSlice_add, Nat.zero_add]
  exact le_trans (Nat.le_add_right _ _)
    (wordOccurrenceCount_append_ge v _ (infSlice w (preimageLength φ hφ w m) r))

/-- Occurrences of `v` in `infSlice w 0 m` are strictly bounded by those in `infSlice w 0 m'` plus
`k₂`. -/
theorem wordOccurrenceCount_lt_preimageLength_add [DecidableEq A]
    (φ : FreeMonoid A →* FreeMonoid A) (hφ : FreeMonoid.IsNonErasing φ) (v : List A)
    (w : ℕ → A) {k₂ : ℕ} (hk₂ : ∀ a : A, (φ (FreeMonoid.of a)).toList.length < k₂)
    (m : ℕ) :
    wordOccurrenceCount v (infSlice w 0 m) <
      wordOccurrenceCount v (infSlice w 0 (preimageLength φ hφ w m)) + k₂ := by
  have hm_le := preimageLength_le φ hφ w m
  have hm_lt := lt_preimageLength_add φ hφ w hk₂ m
  by_cases hv : v = []
  · subst hv
    simp only [wordOccurrenceCount_nil, length_infSlice]
    exact hm_lt
  · have hv_pos : 1 ≤ v.length := List.length_pos_iff.mpr hv
    let m' := preimageLength φ hφ w m
    let Sm := (Finset.range m).filter
      fun i ↦ i + v.length ≤ m ∧ ((infSlice w 0 m).drop i).take v.length = v
    let Sm' := (Finset.range m').filter
      fun i ↦ i + v.length ≤ m' ∧ ((infSlice w 0 m').drop i).take v.length = v
    have hsub : Sm' ⊆ Sm := fun i hi ↦ by
      obtain ⟨hir, him, heq⟩ := Finset.mem_filter.mp hi
      have hir' : i ∈ Finset.range m :=
        Finset.mem_range.mpr ((Finset.mem_range.mp hir).trans_le hm_le)
      refine Finset.mem_filter.mpr ⟨hir', him.trans hm_le, ?_⟩
      rw [take_drop_infSlice_zero_eq (him.trans hm_le), ← take_drop_infSlice_zero_eq him]
      exact heq
    have hinj : Set.InjOn (fun i : ℕ ↦ i + v.length) (Sm \ Sm' : Finset ℕ) :=
      fun _ _ _ _ h ↦ Nat.add_right_cancel h
    have himg : Finset.image (fun i : ℕ ↦ i + v.length) (Sm \ Sm') ⊆ Finset.Ioc m' m := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨him_mem, him'_not⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hir, him_end, heq⟩ := Finset.mem_filter.mp him_mem
      refine Finset.mem_Ioc.mpr ⟨?_, him_end⟩
      by_contra hle
      push Not at hle
      apply him'_not
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle, ?_⟩
      rw [take_drop_infSlice_zero_eq hle, ← take_drop_infSlice_zero_eq him_end]
      exact heq
    have hcard_sdiff : (Sm \ Sm').card ≤ m - m' := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card himg).trans (by rw [Nat.card_Ioc])
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [wordOccurrenceCount_def, wordOccurrenceCount_def, length_infSlice, length_infSlice]
    exact show Sm.card < Sm'.card + k₂ by omega

/-- As `m → ∞`, `preimageIndex φ hφ w m → ∞` whenever `φ` is bounded above in letter image
length. -/
theorem tendsto_preimageIndex (φ : FreeMonoid A →* FreeMonoid A) (hφ : FreeMonoid.IsNonErasing φ)
    (w : ℕ → A) {k₂ : ℕ} (hk₂ : ∀ a : A, (φ (FreeMonoid.of a)).toList.length < k₂) :
    Tendsto (fun m : ℕ ↦ preimageIndex φ hφ w m) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  refine ⟨K * k₂, fun m hm ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hlen : preimageLength φ hφ w m ≤ (preimageIndex φ hφ w m) * k₂ := by
    rw [preimageLength_def, FreeMonoid.length_toList_map_ofList]
    have hbound : ∀ x ∈ (infSlice w 0 (preimageIndex φ hφ w m)).map
        (fun a ↦ (φ (FreeMonoid.of a)).toList.length), x ≤ k₂ := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact (hk₂ a).le
    have hsum := List.sum_le_length_nsmul _ k₂ hbound
    simp only [List.length_map, length_infSlice, smul_eq_mul] at hsum
    exact hsum
  have hm_lt := lt_preimageLength_add φ hφ w hk₂ m
  have hk_mul : (preimageIndex φ hφ w m + 1) * k₂ ≤ K * k₂ :=
    Nat.mul_le_mul_right k₂ (Nat.succ_le_of_lt hlt)
  rw [Nat.add_one_mul] at hk_mul
  omega

end BlockPreimage

end InfiniteWord
