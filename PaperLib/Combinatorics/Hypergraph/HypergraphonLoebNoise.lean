module

public import PaperLib.Combinatorics.Hypergraph.HypergraphonSymmetricInternal
public import Mathlib.Probability.Independence.Basic

import PaperLib.Combinatorics.Hypergraph.HypergraphonBitNoise
import PaperLib.Combinatorics.Hypergraph.HypergraphonRelIndep
import PaperLib.Combinatorics.HypergraphRegularity.ProductRemoval
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Symmetric Independent Uniform Noise on Loeb Ultraproduct Spaces

This module constructs permutation-symmetric families of independent `[0, 1]`-uniform random
variables on Loeb ultraproduct spaces `LoebSpace n N` (`n m → ∞`), adapted to `loebSub n N B` and
independent of `loebLower n N B`, and derives their i.i.d. product law across all bounded subsets:

1. **Symmetric independent uniform bit families (`exists_symmBitFamily_uniform`)**:
   constructing `β : SymmBitFamily n s` from `exists_indep_uniform_loeb` and dyadic interval
   approximations so that `(β.toRV hB)` has law `unitIntervalMeasure` and is independent of
   `loebLower n N B` for every `N : ℕ` and `B : Finset (Fin N)` with `#B = s`.
2. **Joint product law (`LowerIdx`, `subIdx`, `subEqIdx`, `lowerIdxEquivBounded`,
   `symmUniformRV`, `symmUniformRV_joint_pi`)**:
   assembling `βOf s` across `1 ≤ s ≤ k - 1` so that `(fun B ↦ symmUniformRV βOf B x)` has law
   `Measure.pi (fun _ : BoundedSubIdx (Fin N) (k - 1) ↦ unitIntervalMeasure)`.

## Main declarations

* `UniformHypergraphon.exists_symmBitFamily_uniform`
* `UniformHypergraphon.LowerIdx`
* `UniformHypergraphon.subIdx`
* `UniformHypergraphon.subEqIdx`
* `UniformHypergraphon.lowerIdxEquivBounded`
* `UniformHypergraphon.symmUniformRV`
* `UniformHypergraphon.symmUniformRV_joint_pi`

## References

* Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem*, arXiv:2302.08123
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.UniformHypergraph
open scoped Topology ENNReal NNReal

namespace UniformHypergraphon

open PaperLib.UniformHypergraphon

/-! ### Dyadic intervals and symmetric independent uniform noise -/

section UniformNoise

private lemma tsum_binary_fract_eq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) *
      ({t : ℝ | (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * t)}.indicator (1 : ℝ → ℝ) y)) = y := by
  classical
  have hpart : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, (2⁻¹ : ℝ) ^ (j + 1) *
        ({t : ℝ | (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * t)}.indicator (1 : ℝ → ℝ) y)) =
      (⌊(2 : ℝ) ^ N * y⌋ : ℝ) / (2 : ℝ) ^ N := by
    intro N; induction N with
    | zero => simp [Int.floor_eq_zero_iff.mpr ⟨hy0, hy1⟩]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hfloor_split : ⌊(2 : ℝ) ^ (N + 1) * y⌋ =
          2 * ⌊(2 : ℝ) ^ N * y⌋ +
            if (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ N * y) then 1 else 0 := by
        rw [show (2 : ℝ) ^ (N + 1) * y = 2 * ((2 : ℝ) ^ N * y) by ring]
        set z := (2 : ℝ) ^ N * y
        have hz_eq : z = (⌊z⌋ : ℝ) + Int.fract z := (Int.floor_add_fract z).symm
        rw [show 2 * z = ((2 * ⌊z⌋ : ℤ) : ℝ) + 2 * Int.fract z by push_cast; linarith,
          Int.floor_intCast_add]
        have hf0 := Int.fract_nonneg z; have hf1 := Int.fract_lt_one z
        have hf_fl : ⌊2 * Int.fract z⌋ = if (1 / 2 : ℝ) ≤ Int.fract z then 1 else 0 := by
          split_ifs with hhalf
          · exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          · push Not at hhalf
            exact Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
        rw [hf_fl]
      have hind_y :
          ({t : ℝ | (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ N * t)}.indicator (1 : ℝ → ℝ) y) =
            if (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ N * y) then 1 else 0 := by
        by_cases h : (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ N * y)
        · rw [Set.indicator_of_mem h, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]; rfl
        · rw [Set.indicator_of_notMem h, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
      rw [hfloor_split, hind_y]; split_ifs
      · simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, mul_one, inv_pow,
          pow_succ]; field_simp [h2N.ne']
      · simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_zero, mul_zero, inv_pow,
          pow_succ]; field_simp [h2N.ne']; ring
  have hsumm : Summable (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ (j + 1) *
      ({t : ℝ | (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * t)}.indicator (1 : ℝ → ℝ) y)) := by
    convert summable_bit_series (fun j ↦ (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * y)) using 1
    ext j; simp only [one_div]; by_cases h : (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * y) <;> simp [h]
  have htend1 := hsumm.hasSum.tendsto_sum_nat; simp_rw [hpart] at htend1
  have htend2 : Tendsto (fun N : ℕ ↦ (⌊(2 : ℝ) ^ N * y⌋ : ℝ) / (2 : ℝ) ^ N) atTop (𝓝 y) := by
    have hdiff : ∀ N : ℕ,
        |((⌊(2 : ℝ) ^ N * y⌋ : ℝ) / (2 : ℝ) ^ N) - y| ≤ (2⁻¹ : ℝ) ^ N := fun N ↦ by
      have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hfl1 := Int.floor_le ((2 : ℝ) ^ N * y)
      have hfl2 : (2 : ℝ) ^ N * y - 1 < (⌊(2 : ℝ) ^ N * y⌋ : ℝ) := by
        linarith [Int.lt_floor_add_one ((2 : ℝ) ^ N * y)]
      rw [abs_le, inv_pow, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ h2N, div_le_iff₀ h2N]
      exact ⟨by nlinarith [mul_inv_cancel₀ h2N.ne'], by nlinarith [mul_inv_cancel₀ h2N.ne']⟩
    have hsq := squeeze_zero_norm' (Eventually.of_forall fun N ↦ by
      rw [Real.norm_eq_abs]; exact hdiff N)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    simpa [sub_eq_add_neg] using hsq.add_const y
  exact tendsto_nhds_unique htend1 htend2

private noncomputable def dyadicLeft (K : ℕ) (b : Fin K → Bool) : ℝ :=
  ∑ j : Fin K, if b j then (2⁻¹ : ℝ) ^ (j.val + 1) else 0

private noncomputable def dyadicIco (K : ℕ) (b : Fin K → Bool) : Set ℝ :=
  Set.Ico (dyadicLeft K b) (dyadicLeft K b + (2⁻¹ : ℝ) ^ K)

private lemma dyadicLeft_sep {K : ℕ} {a c : Fin K → Bool} (hdiff : ∃ j : Fin K, a j ≠ c j) :
    dyadicLeft K a + (2⁻¹ : ℝ) ^ K ≤ dyadicLeft K c ∨
      dyadicLeft K c + (2⁻¹ : ℝ) ^ K ≤ dyadicLeft K a := by
  let S : Finset (Fin K) := Finset.univ.filter fun j ↦ a j ≠ c j
  have hSne : S.Nonempty := let ⟨j, hj⟩ := hdiff; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let j₀ : Fin K := S.min' hSne
  have hj₀_ne : a j₀ ≠ c j₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hagree : ∀ j : Fin K, j < j₀ → a j = c j := fun j hj ↦ by
    by_contra hne
    exact not_lt.mpr (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) hj
  have htail : ∀ g : Fin K → Bool,
      (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j₀ < j),
        if g j then (2⁻¹ : ℝ) ^ (j.val + 1) else 0) ≤
        (2⁻¹ : ℝ) ^ (j₀.val + 1) - (2⁻¹ : ℝ) ^ K := fun g ↦ by
    calc (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j₀ < j),
            if g j then (2⁻¹ : ℝ) ^ (j.val + 1) else 0)
        ≤ ∑ m ∈ Finset.Ico (j₀.val + 1) K, (2⁻¹ : ℝ) ^ (m + 1) := by
          refine (Finset.sum_le_sum (g := fun j : Fin K ↦ (2⁻¹ : ℝ) ^ (j.val + 1))
            fun j _ ↦ by cases g j <;> simp).trans_eq ?_
          refine Finset.sum_bij (fun (j : Fin K) _ ↦ j.val)
            (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt (Finset.mem_filter.mp hj).2, j.isLt⟩)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
            (fun _ _ ↦ rfl)
      _ = (2⁻¹ : ℝ) ^ (j₀.val + 1) - (2⁻¹ : ℝ) ^ K := by
          have hsum : ∀ d : ℕ,
              ∑ m ∈ Finset.Ico (j₀.val + 1) (j₀.val + 1 + d), (2⁻¹ : ℝ) ^ (m + 1) =
                (2⁻¹ : ℝ) ^ (j₀.val + 1) - (2⁻¹ : ℝ) ^ (j₀.val + 1 + d) := fun d ↦ by
            induction d with
            | zero => simp
            | succ d ih =>
                rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih, pow_succ]; ring
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (j₀.isLt : j₀.val + 1 ≤ K)
          simpa [hd] using hsum d
  have hdecomp : ∀ g : Fin K → Bool,
      dyadicLeft K g =
        (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j < j₀),
          if g j then (2⁻¹ : ℝ) ^ (j.val + 1) else 0) +
        (if g j₀ then (2⁻¹ : ℝ) ^ (j₀.val + 1) else 0) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j₀ < j),
          if g j then (2⁻¹ : ℝ) ^ (j.val + 1) else 0) := fun g ↦ by
    dsimp only [dyadicLeft]
    have hpart1 : (Finset.univ : Finset (Fin K)) =
        Finset.univ.filter (fun j : Fin K ↦ j ≤ j₀) ∪
          Finset.univ.filter (fun j : Fin K ↦ j₀ < j) := by ext j; simp [le_or_gt]
    have hdisj1 : Disjoint (Finset.univ.filter (fun j : Fin K ↦ j ≤ j₀))
        (Finset.univ.filter (fun j : Fin K ↦ j₀ < j)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h1 h2
    have hpart2 : Finset.univ.filter (fun j : Fin K ↦ j ≤ j₀) =
        insert j₀ (Finset.univ.filter (fun j : Fin K ↦ j < j₀)) := by
      ext j; simp [le_iff_lt_or_eq, or_comm]
    conv_lhs => rw [hpart1, Finset.sum_union hdisj1, hpart2,
      Finset.sum_insert (by simp : j₀ ∉ Finset.univ.filter (fun j : Fin K ↦ j < j₀))]
    ring
  have hpre :
      (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j < j₀),
        if a j then (2⁻¹ : ℝ) ^ (j.val + 1) else 0) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j < j₀),
        if c j then (2⁻¹ : ℝ) ^ (j.val + 1) else 0) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hagree j (Finset.mem_filter.mp hj).2]
  cases ha : a j₀ <;> cases hc : c j₀
  · exact absurd (ha.trans hc.symm) hj₀_ne
  · left; rw [hdecomp a, hdecomp c, hpre, ha, hc]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have := htail a
    have : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j₀ < j),
        if c j then (2⁻¹ : ℝ) ^ (j.val + 1) else 0 :=
      Finset.sum_nonneg fun j _ ↦ by cases c j <;> positivity
    linarith
  · right; rw [hdecomp a, hdecomp c, hpre, ha, hc]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have := htail c
    have : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j₀ < j),
        if a j then (2⁻¹ : ℝ) ^ (j.val + 1) else 0 :=
      Finset.sum_nonneg fun j _ ↦ by cases a j <;> positivity
    linarith
  · exact absurd (ha.trans hc.symm) hj₀_ne

private lemma mem_dyadicIco_iff_bits {f : ℕ → Bool} {K : ℕ} (b : Fin K → Bool)
    (hnot1 : ∃ j : ℕ, K ≤ j ∧ f j = false) :
    (∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) * if f j then (1 : ℝ) else 0) ∈ dyadicIco K b ↔
      ∀ j : Fin K, f j.val = b j := by
  have hsumm := summable_bit_series (fun j ↦ f j = true)
  have hsplit : (∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) * if f j then (1 : ℝ) else 0) =
      dyadicLeft K (fun j : Fin K ↦ f j.val) +
        ∑' r : ℕ, (2⁻¹ : ℝ) ^ (r + K + 1) * if f (r + K) then (1 : ℝ) else 0 := by
    rw [← hsumm.sum_add_tsum_nat_add K,
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (2⁻¹ : ℝ) ^ (i + 1) * if f i then (1 : ℝ) else 0) K]
    dsimp only [dyadicLeft]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases h : f j.val <;> simp [h]
  have htail_nn : 0 ≤ ∑' r : ℕ, (2⁻¹ : ℝ) ^ (r + K + 1) * if f (r + K) then (1 : ℝ) else 0 :=
    tsum_nonneg fun r ↦ by cases f (r + K) <;> positivity
  have htail_lt : (∑' r : ℕ, (2⁻¹ : ℝ) ^ (r + K + 1) * if f (r + K) then (1 : ℝ) else 0) <
      (2⁻¹ : ℝ) ^ K := by
    rcases hnot1 with ⟨j₀, hj₀K, hj₀f⟩
    obtain ⟨r₀, hr₀⟩ := Nat.exists_eq_add_of_le hj₀K
    have hj₀_eq : r₀ + K = j₀ := by omega
    have hlt_r₀ : (2⁻¹ : ℝ) ^ (r₀ + K + 1) * (if f (r₀ + K) then (1 : ℝ) else 0) <
        (2⁻¹ : ℝ) ^ (r₀ + K + 1) := by
      rw [hj₀_eq, hj₀f]; simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; positivity
    calc (∑' r : ℕ, (2⁻¹ : ℝ) ^ (r + K + 1) * if f (r + K) then (1 : ℝ) else 0)
        < ∑' r : ℕ, (2⁻¹ : ℝ) ^ (r + K + 1) :=
          ((summable_nat_add_iff K).mpr hsumm).tsum_lt_tsum
            (fun r ↦ by cases f (r + K) <;> simp) hlt_r₀
            ((summable_nat_add_iff K).mpr summable_two_pow_inv)
      _ = (2⁻¹ : ℝ) ^ K * ((2⁻¹ : ℝ) * ∑' r : ℕ, (2⁻¹ : ℝ) ^ r) := by
          simp_rw [show ∀ r : ℕ, (2⁻¹ : ℝ) ^ (r + K + 1) =
            (2⁻¹ : ℝ) ^ K * ((2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ r) from fun r ↦ by
              rw [Nat.add_comm r K, pow_add, pow_succ']; ring, tsum_mul_left]
      _ = (2⁻¹ : ℝ) ^ K := by rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
  refine ⟨fun hmem ↦ ?_, fun hall ↦ ?_⟩
  · rw [dyadicIco, Set.mem_Ico] at hmem; by_contra hnot; push Not at hnot
    rcases dyadicLeft_sep hnot with hle1 | hle2 <;>
      linarith [hsplit, htail_nn, htail_lt, hmem.1, hmem.2]
  · rw [dyadicIco, Set.mem_Ico, hsplit, (funext hall : (fun j : Fin K ↦ f j.val) = b)]
    exact ⟨by linarith, by linarith⟩

private lemma dyadicLeft_nonneg (K : ℕ) (b : Fin K → Bool) : 0 ≤ dyadicLeft K b :=
  Finset.sum_nonneg fun j _ ↦ by cases b j <;> positivity

private lemma dyadicLeft_add_pow_le_one (K : ℕ) (b : Fin K → Bool) :
    dyadicLeft K b + (2⁻¹ : ℝ) ^ K ≤ 1 := by
  induction K with
  | zero => simp [dyadicLeft]
  | succ K ih =>
    dsimp only [dyadicLeft]; rw [Fin.sum_univ_castSucc]
    have hih := ih (fun j : Fin K ↦ b j.castSucc); dsimp only [dyadicLeft] at hih
    have hpow : (2⁻¹ : ℝ) ^ K = (2⁻¹ : ℝ) ^ (K + 1) + (2⁻¹ : ℝ) ^ (K + 1) := by rw [pow_succ']; ring
    have hnn : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (K + 1) := by positivity
    cases b (Fin.last K) <;> simp only [Fin.val_castSucc, Fin.val_last, Bool.false_eq_true,
      ↓reduceIte, add_zero] <;> linarith

private lemma dyadicIco_disjoint {K : ℕ} {b₁ b₂ : Fin K → Bool} (hne : b₁ ≠ b₂) :
    Disjoint (dyadicIco K b₁) (dyadicIco K b₂) := by
  rw [Set.disjoint_left]; intro y hy1 hy2
  have hdiff : ∃ j : Fin K, b₁ j ≠ b₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rw [dyadicIco, Set.mem_Ico] at hy1 hy2
  rcases dyadicLeft_sep hdiff with hle | hle <;> linarith

private lemma mem_dyadicIco_iff_fract_bits {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1)
    {K : ℕ} (b : Fin K → Bool) :
    y ∈ dyadicIco K b ↔
      ∀ i : Fin K, decide ((2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ i.val * y)) = b i := by
  let p : ℕ → Bool := fun j ↦ decide ((2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * y))
  have hp : ∀ j : ℕ, p j = true ↔ (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * y) :=
    fun _ ↦ decide_eq_true_iff
  have hnot1 : ∃ j : ℕ, K ≤ j ∧ p j = false := by
    by_contra hall; push Not at hall
    have hsumm : Summable (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ (j + 1) *
        ({t : ℝ | (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * t)}.indicator (1 : ℝ → ℝ) y)) := by
      convert summable_bit_series (fun j ↦ (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * y)) using 1
      ext j; simp only [one_div]; by_cases h : (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * y) <;> simp [h]
    let b₀ : Fin K → Bool := fun j ↦ p j.val
    have hsum1 :
        (∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) *
          ({t : ℝ | (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * t)}.indicator (1 : ℝ → ℝ) y)) =
        dyadicLeft K b₀ + (2⁻¹ : ℝ) ^ K := by
      rw [← hsumm.sum_add_tsum_nat_add K,
        ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (2⁻¹ : ℝ) ^ (i + 1) *
          ({t : ℝ | (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ i * t)}.indicator (1 : ℝ → ℝ) y)) K]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ j.val * y)
        · rw [Set.indicator_of_mem h]
          simp [b₀, hp, show (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j.val * y) by linarith]
        · rw [Set.indicator_of_notMem h]
          simp [b₀, hp, show ¬ ((2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j.val * y)) by linarith]
      · simp_rw [show ∀ r : ℕ, (2⁻¹ : ℝ) ^ (r + K + 1) *
          ({t : ℝ | (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ (r + K) * t)}.indicator (1 : ℝ → ℝ) y) =
          (2⁻¹ : ℝ) ^ K * ((2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ r) from fun r ↦ by
            have hpt := Bool.eq_true_of_not_eq_false (hall (r + K) (Nat.le_add_left K r))
            have hmem : y ∈ {t : ℝ | (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ (r + K) * t)} := by
              rw [Set.mem_ofPred_eq]; linarith [(hp (r + K)).mp hpt]
            rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, Nat.add_comm r K, pow_add,
              pow_succ']; ring, tsum_mul_left]
        rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; ring
    have hts := tsum_binary_fract_eq hy.1 hy.2
    simp only [one_div] at hsum1 hts; rw [hsum1] at hts
    have hint_val : (2 : ℝ) ^ K * y =
        ((∑ j : Fin K, if b₀ j then 2 ^ (K - (j.val + 1)) else 0) + 1 : ℕ) := by
      rw [← hts, mul_add, dyadicLeft, Finset.mul_sum]; push_cast; congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_; cases b₀ j
        · simp
        · simp only [↓reduceIte, inv_pow]
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (j.isLt : j.val + 1 ≤ K)
          rw [show K - (j.val + 1) = d by omega, congrArg ((2 : ℝ) ^ ·) hd, pow_add]
          field_simp [show (2 : ℝ) ^ (j.val + 1) ≠ 0 by positivity]
      · rw [inv_pow]; field_simp [show (2 : ℝ) ^ K ≠ 0 by positivity]
    have hgeK := (hp K).mp (Bool.eq_true_of_not_eq_false (hall K le_rfl))
    rw [hint_val, Int.fract_natCast] at hgeK; norm_num at hgeK
  have heq_tsum : (∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) * if p j then (1 : ℝ) else 0) = y := by
    rw [← tsum_binary_fract_eq hy.1 hy.2]; refine tsum_congr fun j ↦ ?_; congr 1
    by_cases h : (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * y)
    · rw [Set.indicator_of_mem h]
      simp [hp, show (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * y) by linarith]
    · rw [Set.indicator_of_notMem h]
      simp [hp, show ¬ ((2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * y)) by linarith]
  simpa only [heq_tsum] using mem_dyadicIco_iff_bits b hnot1

private lemma iUnion_dyadicIco_eq (K : ℕ) :
    (⋃ b : Fin K → Bool, dyadicIco K b) = Set.Ico (0 : ℝ) 1 := by
  ext y; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨b, hyb⟩ ↦ ?_, fun hy ↦ ⟨fun j ↦ decide ((2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j.val * y)),
    (mem_dyadicIco_iff_fract_bits hy _).mpr fun _ ↦ rfl⟩⟩
  rw [dyadicIco, Set.mem_Ico] at hyb
  exact ⟨(dyadicLeft_nonneg K b).trans hyb.1, hyb.2.trans_le (dyadicLeft_add_pow_le_one K b)⟩

private lemma dyadic_measure_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hdyad : ∀ (K : ℕ) (b : Fin K → Bool),
      μ.real (f ⁻¹' dyadicIco K b) = (2⁻¹ : ℝ) ^ K * μ.real Set.univ) :
    μ.map f = μ Set.univ • unitIntervalMeasure := by
  have hmap_dyad : ∀ (K : ℕ) (b : Fin K → Bool),
      (μ.map f) (dyadicIco K b) = (μ Set.univ • unitIntervalMeasure) (dyadicIco K b) := by
    intro K b; rw [dyadicIco, Measure.map_apply hf measurableSet_Ico, smul_apply, smul_eq_mul,
      unitIntervalMeasure_Ico (dyadicLeft_nonneg K b) (dyadicLeft_add_pow_le_one K b),
      show dyadicLeft K b + (2⁻¹ : ℝ) ^ K - dyadicLeft K b = (2⁻¹ : ℝ) ^ K by ring]
    have htr : ((μ (f ⁻¹' Set.Ico (dyadicLeft K b) (dyadicLeft K b + (2⁻¹ : ℝ) ^ K))).toReal) =
        ((μ Set.univ * ENNReal.ofReal ((2⁻¹ : ℝ) ^ K)).toReal) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Measure.real_def,
        ← Measure.real_def, ← dyadicIco, hdyad K b, mul_comm]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)).mp htr
  have hIco01 : (μ.map f) (Set.Ico (0 : ℝ) 1) = μ Set.univ := by
    have h0 : Set.Ico (0 : ℝ) 1 = dyadicIco 0 (fun i ↦ Fin.elim0 i) := by
      ext y; simp [dyadicIco, dyadicLeft]
    rw [h0, hmap_dyad 0 _, smul_apply, smul_eq_mul, ← h0]; simp [unitIntervalMeasure_Ico]
  have huniv : (μ.map f) Set.univ = (μ Set.univ • unitIntervalMeasure) Set.univ := by
    rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, smul_apply, smul_eq_mul,
      measure_univ (μ := unitIntervalMeasure), mul_one]
  have hIio0 : (μ.map f) (Set.Iio (0 : ℝ)) = 0 := by
    rw [Measure.map_apply hf measurableSet_Iio,
      show f ⁻¹' Set.Iio (0 : ℝ) = ∅ from by
        ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (hf01 x).1, measure_empty]
  have hmeas_map : IsFiniteMeasure (μ.map f) :=
    ⟨by rw [huniv, smul_apply, smul_eq_mul, measure_univ (μ := unitIntervalMeasure), mul_one]
        exact measure_lt_top _ _⟩
  refine @ext_of_generate_finite ℝ _ (μ.map f) (μ Set.univ • unitIntervalMeasure)
    (Set.range Set.Iio) (borel_eq_generateFrom_Iio ℝ) isPiSystem_Iio hmeas_map ?_ huniv
  rintro _ ⟨t, rfl⟩
  by_cases ht0 : t ≤ 0
  · rw [measure_mono_null (Set.Iio_subset_Iio ht0) hIio0, smul_apply, smul_eq_mul,
      unitIntervalMeasure_Iio (ht0.trans zero_le_one), ENNReal.ofReal_of_nonpos ht0, mul_zero]
  push Not at ht0
  by_cases ht1 : 1 ≤ t
  · have hsub : Set.Ico (0 : ℝ) 1 ⊆ Set.Iio t := fun y hy ↦ hy.2.trans_le ht1
    have h1 : (μ.map f) (Set.Iio t) = μ Set.univ := by
      have hle := measure_mono (μ := μ.map f) (Set.subset_univ (Set.Iio t))
      rw [huniv, smul_apply, smul_eq_mul, measure_univ (μ := unitIntervalMeasure), mul_one] at hle
      exact le_antisymm hle (hIco01 ▸ measure_mono hsub)
    have h2 : (μ Set.univ • unitIntervalMeasure) (Set.Iio t) = μ Set.univ := by
      rw [smul_apply, smul_eq_mul,
        le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
          ((show (1 : ℝ≥0∞) = unitIntervalMeasure (Set.Ico 0 1) by simp).trans_le
            (measure_mono hsub)), mul_one]
    rw [h1, h2]
  push Not at ht1
  let B (K : ℕ) : Finset (Fin K → Bool) :=
    Finset.univ.filter fun b : Fin K → Bool ↦ dyadicLeft K b + (2⁻¹ : ℝ) ^ K ≤ t
  let U (K : ℕ) : Set ℝ := ⋃ b ∈ B K, dyadicIco K b
  have hU_mono : Monotone U := fun K₁ K₂ hle ↦ by
    induction hle with
    | refl => exact Subset.rfl
    | @step K _ ih =>
      refine ih.trans fun y hy ↦ ?_; rcases Set.mem_iUnion₂.mp hy with ⟨b, hbB, hyb⟩
      have hb_le : dyadicLeft K b + (2⁻¹ : ℝ) ^ K ≤ t := (Finset.mem_filter.mp hbB).2
      have hleft0 : dyadicLeft (K + 1) (Fin.snoc b false) = dyadicLeft K b := by
        dsimp only [dyadicLeft]; rw [Fin.sum_univ_castSucc]; simp
      have hleft1 : dyadicLeft (K + 1) (Fin.snoc b true) =
          dyadicLeft K b + (2⁻¹ : ℝ) ^ (K + 1) := by
        dsimp only [dyadicLeft]; rw [Fin.sum_univ_castSucc]; simp
      have hpow : (2⁻¹ : ℝ) ^ K = (2⁻¹ : ℝ) ^ (K + 1) + (2⁻¹ : ℝ) ^ (K + 1) := by
        rw [pow_succ']; ring
      rw [dyadicIco, Set.mem_Ico] at hyb
      by_cases hmid : y < dyadicLeft K b + (2⁻¹ : ℝ) ^ (K + 1)
      · refine Set.mem_iUnion₂.mpr
          ⟨Fin.snoc b false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [Nat.succ_eq_add_one]; rw [hleft0]; linarith
        · rw [dyadicIco, Set.mem_Ico, hleft0]; exact ⟨hyb.1, hmid⟩
      · push Not at hmid
        refine Set.mem_iUnion₂.mpr
          ⟨Fin.snoc b true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [Nat.succ_eq_add_one]; rw [hleft1]; linarith
        · rw [dyadicIco, Set.mem_Ico, hleft1]
          exact ⟨hmid, by simp only [Nat.succ_eq_add_one]; linarith [hyb.2]⟩
  have hU_union : (⋃ K : ℕ, U K) = Set.Ico (0 : ℝ) t := by
    ext y
    simp only [Set.mem_iUnion, U, B, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ico]
    refine ⟨fun ⟨K, b, hb, hyb⟩ ↦ ?_, fun ⟨hy0, hyt⟩ ↦ ?_⟩
    · rw [dyadicIco, Set.mem_Ico] at hyb
      exact ⟨(dyadicLeft_nonneg K b).trans hyb.1, hyb.2.trans_le hb⟩
    · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hyt) (by norm_num : (2⁻¹ : ℝ) < 1)
      have hy_mem : y ∈ ⋃ b : Fin K → Bool, dyadicIco K b := by
        rw [iUnion_dyadicIco_eq K]; exact ⟨hy0, hyt.trans ht1⟩
      rcases Set.mem_iUnion.mp hy_mem with ⟨b, hyb⟩; rw [dyadicIco, Set.mem_Ico] at hyb
      exact ⟨K, b, by linarith [hyb.1], hyb⟩
  have hU_eq : ∀ K : ℕ, (μ.map f) (U K) = (μ Set.univ • unitIntervalMeasure) (U K) := fun K ↦ by
    have hdisj : (B K : Set (Fin K → Bool)).PairwiseDisjoint (dyadicIco K) :=
      fun _ _ _ _ hne ↦ dyadicIco_disjoint hne
    rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico),
      measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico)]
    exact Finset.sum_congr rfl fun b _ ↦ hmap_dyad K b
  have hIco_t :
      (μ.map f) (Set.Ico (0 : ℝ) t) = (μ Set.univ • unitIntervalMeasure) (Set.Ico (0 : ℝ) t) := by
    rw [← hU_union]
    exact tendsto_nhds_unique ((tendsto_measure_iUnion_atTop (μ := μ.map f) hU_mono).congr hU_eq)
      (tendsto_measure_iUnion_atTop (μ := μ Set.univ • unitIntervalMeasure) hU_mono)
  have hsplit_t : Set.Iio t = Set.Iio (0 : ℝ) ∪ Set.Ico (0 : ℝ) t := by
    ext y; exact ⟨fun hy ↦ if h0 : y < 0 then Or.inl h0 else Or.inr ⟨not_lt.mp h0, hy⟩,
      fun h ↦ h.elim (fun hy ↦ hy.trans ht0) (fun hy ↦ hy.2)⟩
  have hdisj_t : Disjoint (Set.Iio (0 : ℝ)) (Set.Ico (0 : ℝ) t) :=
    Set.disjoint_left.mpr fun _ hy1 hy2 ↦ not_lt.mpr hy2.1 hy1
  have hunit0 : (μ Set.univ • unitIntervalMeasure) (Set.Iio (0 : ℝ)) = 0 := by
    rw [smul_apply, smul_eq_mul, unitIntervalMeasure_Iio zero_le_one, ENNReal.ofReal_zero, mul_zero]
  rw [hsplit_t, measure_union hdisj_t measurableSet_Ico, measure_union hdisj_t measurableSet_Ico,
    hIio0, hunit0, zero_add, zero_add, hIco_t]

private lemma tendsto_finset_sum_real {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measureReal_abs_sub_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (A B : Set α) :
    |μ.real A - μ.real B| ≤ μ.real (A \ B) + μ.real (B \ A) := by
  have ha : μ.real A ≤ μ.real B + μ.real (A \ B) :=
    (measureReal_mono (fun x hx ↦ by by_cases h : x ∈ B <;> simp [hx, h])
      (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  have hb : μ.real B ≤ μ.real A + μ.real (B \ A) :=
    (measureReal_mono (fun x hx ↦ by by_cases h : x ∈ A <;> simp [hx, h])
      (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  have := (measureReal_nonneg : 0 ≤ μ.real (A \ B))
  have := (measureReal_nonneg : 0 ≤ μ.real (B \ A))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_measureReal_inter_cyl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {K : ℕ} (b : Fin K → Bool) (F : Set α)
    {X : ℕ → Fin K → Set α} {Y : Fin K → Set α}
    (h1 : ∀ i, Tendsto (fun m ↦ μ.real ((X m i \ Y i) ∩ F)) atTop (𝓝 0))
    (h2 : ∀ i, Tendsto (fun m ↦ μ.real ((Y i \ X m i) ∩ F)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ μ.real ((⋂ i : Fin K, if b i then X m i else (X m i)ᶜ) ∩ F))
      atTop (𝓝 (μ.real ((⋂ i : Fin K, if b i then Y i else (Y i)ᶜ) ∩ F))) := by
  let Z (m : ℕ) := (⋂ i : Fin K, if b i then X m i else (X m i)ᶜ) ∩ F
  let W := (⋂ i : Fin K, if b i then Y i else (Y i)ᶜ) ∩ F
  have hdiff_sub : ∀ (A B : Fin K → Set α),
      ((⋂ i : Fin K, if b i then A i else (A i)ᶜ) ∩ F) \
        ((⋂ i : Fin K, if b i then B i else (B i)ᶜ) ∩ F) ⊆
        ⋃ i : Fin K, ((A i \ B i) ∩ F) ∪ ((B i \ A i) ∩ F) := by
    intro A B x ⟨⟨hxA, hxF⟩, hxnot⟩
    simp only [Set.mem_iUnion]; by_contra hall; push Not at hall
    refine hxnot ⟨Set.mem_iInter.mpr fun i ↦ ?_, hxF⟩
    have hxi := Set.mem_iInter.mp hxA i; have hni := hall i
    cases hbi : b i <;> simp only [hbi, ↓reduceIte, Bool.false_eq_true] at hxi hni ⊢
    · exact fun hxB ↦ hni (Or.inr ⟨⟨hxB, hxi⟩, hxF⟩)
    · by_contra hxB; exact hni (Or.inl ⟨⟨hxi, hxB⟩, hxF⟩)
  have hsum_le : ∀ (A B : Fin K → Set α),
      μ.real (((⋂ i : Fin K, if b i then A i else (A i)ᶜ) ∩ F) \
        ((⋂ i : Fin K, if b i then B i else (B i)ᶜ) ∩ F)) ≤
        ∑ i : Fin K, (μ.real ((A i \ B i) ∩ F) + μ.real ((B i \ A i) ∩ F)) := fun A B ↦ by
    have hbi : (⋃ i : Fin K, ((A i \ B i) ∩ F) ∪ ((B i \ A i) ∩ F)) =
        ⋃ i ∈ (Finset.univ : Finset (Fin K)), ((A i \ B i) ∩ F) ∪ ((B i \ A i) ∩ F) := by
      ext x; simp
    refine ((measureReal_mono (hdiff_sub A B) (measure_ne_top μ _)).trans ?_).trans
      (Finset.sum_le_sum fun i _ ↦ measureReal_union_le _ _)
    rw [hbi]; exact measureReal_biUnion_finset_le _ _
  have hbound : ∀ m, |μ.real (Z m) - μ.real W| ≤
      2 * ∑ i : Fin K, (μ.real ((X m i \ Y i) ∩ F) + μ.real ((Y i \ X m i) ∩ F)) := fun m ↦ by
    have hcomm : ∑ i : Fin K, (μ.real ((Y i \ X m i) ∩ F) + μ.real ((X m i \ Y i) ∩ F)) =
        ∑ i : Fin K, (μ.real ((X m i \ Y i) ∩ F) + μ.real ((Y i \ X m i) ∩ F)) :=
      Finset.sum_congr rfl fun i _ ↦ add_comm _ _
    linarith [measureReal_abs_sub_le μ (Z m) W, hsum_le (X m) Y, hsum_le Y (X m)]
  have hlim0 : Tendsto (fun m ↦
      2 * ∑ i : Fin K, (μ.real ((X m i \ Y i) ∩ F) + μ.real ((Y i \ X m i) ∩ F)))
      atTop (𝓝 0) := by
    simpa using (tendsto_finset_sum_real Finset.univ fun i _ ↦ (h1 i).add (h2 i)).const_mul 2
  have hsq := squeeze_zero_norm'
    (Eventually.of_forall fun m ↦ by rw [Real.norm_eq_abs]; exact hbound m) hlim0
  simpa [sub_eq_add_neg] using hsq.add_const (μ.real W)

private lemma symmBitFamily_lim_bits {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {s : ℕ}
    (β : SymmBitFamily n s) {N' : ℕ} {B' : Finset (Fin N')} (hB' : #B' = s)
    {K : ℕ} (b : Fin K → Bool) {F' : Set (LoebSpace n N')} (hF' : MeasurableSet F') :
    let cylFin := fun (L M m : ℕ) ↦ Finset.univ.filter fun u : FullTuple (n m) s ↦
      ∀ i : Fin K, if b i then u ∈ (Finset.Ico L (L + M)).biUnion (fun l ↦ β.approx i.val l m)
        else u ∉ (Finset.Ico L (L + M)).biUnion (fun l ↦ β.approx i.val l m)
    (∀ L : ℕ, ∃ y, Tendsto (fun M : ℕ ↦
      (loebMeasure n hn N').real
        (internalSet B' (fun m ↦ pullFinset hB' (cylFin L M m)) ∩ F')) atTop (𝓝 y)) ∧
    Tendsto (fun L : ℕ ↦ limUnder atTop fun M : ℕ ↦
      (loebMeasure n hn N').real
        (internalSet B' (fun m ↦ pullFinset hB' (cylFin L M m)) ∩ F'))
      atTop (𝓝 ((loebMeasure n hn N').real
        ((⋂ i : Fin K, if b i then β.bitEvent hB' i.val else (β.bitEvent hB' i.val)ᶜ) ∩ F'))) := by
  intro cylFin; let μ' := loebMeasure n hn N'
  let A_l (j l : ℕ) := internalSet B' (fun m ↦ pullFinset hB' (β.approx j l m))
  let U_LM (j L M : ℕ) := ⋃ l ∈ Finset.Ico L (L + M), A_l j l
  let U_L (j L : ℕ) := ⋃ l : ℕ, ⋃ (_ : L ≤ l), A_l j l
  have hAl_meas : ∀ j l, MeasurableSet (A_l j l) := fun _ _ ↦
    loebSub_le n N' B' _ (measurableSet_loebSub_internalSet B' _)
  have hULM_meas : ∀ j L M, MeasurableSet (U_LM j L M) := fun j L M ↦
    MeasurableSet.biUnion (Finset.countable_toSet (Finset.Ico L (L + M))) fun l _ ↦ hAl_meas j l
  have hUL_meas : ∀ j L, MeasurableSet (U_L j L) := fun j L ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hAl_meas j _
  have hcyl_expand : ∀ L M,
      internalSet B' (fun m ↦ pullFinset hB' (cylFin L M m)) =
        ⋂ i : Fin K, if b i then U_LM i.val L M else (U_LM i.val L M)ᶜ := fun L M ↦ by
    have heq_bi : ∀ j, U_LM j L M =
        internalSet B'
          (fun m ↦ pullFinset hB' ((Finset.Ico L (L + M)).biUnion (β.approx j · m))) :=
      fun j ↦ by
        dsimp only [U_LM, A_l]; rw [internalSet_biUnion]; congr 1; funext m; ext v
        simp [mem_pullFinset_iff]
    simp_rw [heq_bi]
    rw [show ∀ f : Fin K → Set (LoebSpace n N'),
      (⋂ i : Fin K, f i) = ⋂ i ∈ (Finset.univ : Finset (Fin K)), f i from fun _ ↦ by ext x; simp]
    simp_rw [show ∀ i : Fin K,
      (if b i then internalSet B' (fun m ↦ pullFinset hB'
          ((Finset.Ico L (L + M)).biUnion (β.approx i.val · m)))
        else (internalSet B' (fun m ↦ pullFinset hB'
          ((Finset.Ico L (L + M)).biUnion (β.approx i.val · m))))ᶜ) =
      internalSet B' (fun m ↦ if b i then pullFinset hB'
          ((Finset.Ico L (L + M)).biUnion (β.approx i.val · m))
        else (pullFinset hB' ((Finset.Ico L (L + M)).biUnion (β.approx i.val · m)))ᶜ) from
      fun i ↦ by cases b i <;> simp [internalSet_compl], internalSet_biInter]
    congr 1; funext m; ext v; simp only [mem_pullFinset_iff, cylFin, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine forall_congr' fun i ↦ ?_; cases b i <;> simp
  have hM_tend : ∀ L : ℕ,
      Tendsto (fun M : ℕ ↦ μ'.real (internalSet B' (fun m ↦ pullFinset hB' (cylFin L M m)) ∩ F'))
        atTop (𝓝 (μ'.real ((⋂ i : Fin K, if b i then U_L i.val L else (U_L i.val L)ᶜ) ∩ F'))) := by
    intro L; simp_rw [hcyl_expand L]
    exact tendsto_measureReal_inter_cyl μ' b F'
      (fun i ↦ by
        have hemp : ∀ M, (U_LM i.val L M \ U_L i.val L) ∩ F' = ∅ := fun M ↦ by
          ext x; simp only [U_LM, U_L, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion,
            exists_prop, Finset.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and]
          rintro ⟨⟨l, hl, hxl⟩, hnot⟩ _; exact hnot ⟨l, hl.1, hxl⟩
        simp [hemp])
      (fun i ↦ by
        let D (M : ℕ) := (U_L i.val L \ U_LM i.val L M) ∩ F'
        have hD_anti : Antitone D := fun M₁ M₂ hM ↦ Set.inter_subset_inter_left F'
          (Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left fun l hl ↦
            Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hl).1,
              (Finset.mem_Ico.mp hl).2.trans_le (Nat.add_le_add_left hM L)⟩))
        have hD_emp : (⋂ M : ℕ, D M) = ∅ := by
          ext x; simp only [D, U_L, U_LM, Set.mem_iInter, Set.mem_inter_iff, Set.mem_sdiff,
            Set.mem_iUnion, exists_prop, Finset.mem_Ico, Set.mem_empty_iff_false, iff_false]
          intro h; rcases h 0 with ⟨⟨⟨l, hLl, hxl⟩, _⟩, _⟩
          exact (h (l - L + 1)).1.2 ⟨l, ⟨hLl, by omega⟩, hxl⟩
        have ht0 := tendsto_measure_iInter_atTop
          (fun M ↦ (((hUL_meas i.val L).diff (hULM_meas i.val L M)).inter hF').nullMeasurableSet)
          hD_anti ⟨0, measure_ne_top μ' _⟩
        rw [hD_emp, measure_empty] at ht0
        convert (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht0 <;>
          simp [Measure.real_def])
  refine ⟨fun L ↦ ⟨_, hM_tend L⟩, ?_⟩
  rw [show (fun L ↦ limUnder atTop fun M ↦
      μ'.real (internalSet B' (fun m ↦ pullFinset hB' (cylFin L M m)) ∩ F')) =
    fun L ↦ μ'.real ((⋂ i : Fin K, if b i then U_L i.val L else (U_L i.val L)ᶜ) ∩ F') from
    funext fun L ↦ (hM_tend L).limUnder_eq]
  exact tendsto_measureReal_inter_cyl μ' b F'
    (fun i ↦ by
      let D (L : ℕ) := (U_L i.val L \ β.bitEvent hB' i.val) ∩ F'
      have hD_anti : Antitone D := fun L₁ L₂ hL ↦ Set.inter_subset_inter_left F'
        (Set.sdiff_subset_sdiff_left
          (Set.iUnion₂_subset fun l hl _ hx ↦ Set.mem_iUnion₂.mpr ⟨l, hL.trans hl, hx⟩))
      have hD_emp : (⋂ L : ℕ, D L) = ∅ := by
        ext x; simp only [D, SymmBitFamily.bitEvent_def, Set.mem_iInter, Set.mem_inter_iff,
          Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
        intro h; exact (h 0).1.2 fun L ↦ (h L).1.1
      have ht0 := tendsto_measure_iInter_atTop (fun L ↦ (((hUL_meas i.val L).diff
        (loebSub_le n N' B' _ (β.measurableSet_bitEvent hB' i.val))).inter hF').nullMeasurableSet)
        hD_anti ⟨0, measure_ne_top μ' _⟩
      rw [hD_emp, measure_empty] at ht0
      convert (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht0 <;>
        simp [Measure.real_def])
    (fun i ↦ by
      have hemp : ∀ L, (β.bitEvent hB' i.val \ U_L i.val L) ∩ F' = ∅ := fun L ↦ by
        ext x; simp only [SymmBitFamily.bitEvent_def, U_L, Set.mem_inter_iff, Set.mem_sdiff,
          Set.mem_iInter, Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨hx, hnot⟩ _; exact hnot (hx L)
      simp [hemp])

private lemma symmBitFamily_bit_ae_Ms {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {s : ℕ}
    {U : LoebSpace n s → ℝ} (hU_meas : Measurable[loebSub n s (FullIdx s)] U)
    {Craw : ℕ → ℕ → ∀ m, Finset (FullTuple (n m) s)}
    (hCraw : ∀ j l,
      (loebMeasure n hn s).real (U ⁻¹' {t : ℝ | (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * t)} \
        internalSet (FullIdx s) (Craw j l)) +
      (loebMeasure n hn s).real (internalSet (FullIdx s) (Craw j l) \
        U ⁻¹' {t : ℝ | (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * t)}) < (2⁻¹ : ℝ) ^ (j + l + 2))
    (j : ℕ) :
    let β : SymmBitFamily n s := ⟨fun j l ↦ symmFin (Craw j l), fun _ _ ↦ isSymmTupleSet_symmFin _⟩
    let BitU : Set (LoebSpace n s) := U ⁻¹' {t : ℝ | (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * t)}
    let Ms : Set (LoebSpace n s) := internalSet (FullIdx s) (fun m ↦ monoFin (n m) s)
    (loebMeasure n hn s).real ((BitU \ β.bitEvent (card_fullIdx s) j) ∩ Ms) = 0 ∧
      (loebMeasure n hn s).real ((β.bitEvent (card_fullIdx s) j \ BitU) ∩ Ms) = 0 := by
  intro β BitU Ms; let μs := loebMeasure n hn s
  have hMs_amb : MeasurableSet Ms :=
    loebSub_le n s (FullIdx s) Ms (measurableSet_loebSub_internalSet _ _)
  have hBitU_amb : MeasurableSet BitU := loebSub_le n s (FullIdx s) BitU
    (hU_meas ((measurable_fract.comp (measurable_const.mul measurable_id)) measurableSet_Ici))
  have hbit_amb : MeasurableSet (β.bitEvent (card_fullIdx s) j) :=
    loebSub_le n s (FullIdx s) _ (β.measurableSet_bitEvent _ j)
  let eFin : Fin s ≃ FullIdx s :=
    { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩, invFun := fun i ↦ i.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hinter_eq : ∀ l,
      internalSet (FullIdx s) (fun m ↦ pullFinset (card_fullIdx s) (β.approx j l m)) ∩ Ms =
      internalSet (FullIdx s) (Craw j l) ∩ Ms := fun l ↦ by
    have hp : (fun m ↦ pullFinset (card_fullIdx s) (β.approx j l m)) = β.approx j l := by
      funext m; rw [pullFinset_symm_eq_of_equiv (card_fullIdx s) (β.symm j l) eFin m]
      ext u; simp [eFin]
    rw [hp, internalSet_inter, internalSet_inter]; congr 1; funext m
    exact symmFin_inter_monoFin (Craw j l) m
  have hbound : ∀ L : ℕ, μs.real ((BitU \ β.bitEvent (card_fullIdx s) j) ∩ Ms) +
      μs.real ((β.bitEvent (card_fullIdx s) j \ BitU) ∩ Ms) ≤ (2⁻¹ : ℝ) ^ (j + L + 1) := fun L ↦ by
    let Bad := ⋃ r : ℕ, (BitU \ internalSet (FullIdx s) (Craw j (L + r))) ∪
      (internalSet (FullIdx s) (Craw j (L + r)) \ BitU)
    have hsub1 : (BitU \ β.bitEvent (card_fullIdx s) j) ∩ Ms ⊆ Bad := fun x ⟨⟨hx1, hx2⟩, hxM⟩ ↦ by
      simp only [SymmBitFamily.bitEvent_def, Set.mem_iInter, Set.mem_iUnion, exists_prop] at hx2
      push Not at hx2; rcases hx2 with ⟨L₀, hL₀⟩
      refine Set.mem_iUnion.mpr
        ⟨L₀, Or.inl ⟨hx1, fun hxC ↦ hL₀ (L + L₀) (Nat.le_add_left L₀ L) ?_⟩⟩
      have hmem : x ∈ internalSet (FullIdx s) (Craw j (L + L₀)) ∩ Ms := ⟨hxC, hxM⟩
      rw [← hinter_eq (L + L₀)] at hmem; exact hmem.1
    have hsub2 : (β.bitEvent (card_fullIdx s) j \ BitU) ∩ Ms ⊆ Bad := fun x ⟨⟨hx1, hx2⟩, hxM⟩ ↦ by
      simp only [SymmBitFamily.bitEvent_def, Set.mem_iInter, Set.mem_iUnion, exists_prop] at hx1
      rcases hx1 L with ⟨l, hLl, hxl⟩; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hLl
      have hmem : x ∈ internalSet (FullIdx s) (Craw j (L + r)) ∩ Ms := by
        rw [← hinter_eq (L + r)]; exact ⟨hxl, hxM⟩
      exact Set.mem_iUnion.mpr ⟨r, Or.inr ⟨hmem.1, hx2⟩⟩
    have hunion_eq : μs.real (((BitU \ β.bitEvent (card_fullIdx s) j) ∩ Ms) ∪
          ((β.bitEvent (card_fullIdx s) j \ BitU) ∩ Ms)) =
        μs.real ((BitU \ β.bitEvent (card_fullIdx s) j) ∩ Ms) +
          μs.real ((β.bitEvent (card_fullIdx s) j \ BitU) ∩ Ms) := by
      have hdisj : Disjoint ((BitU \ β.bitEvent (card_fullIdx s) j) ∩ Ms)
          ((β.bitEvent (card_fullIdx s) j \ BitU) ∩ Ms) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.1.2 hx2.1.1
      rw [Measure.real_def, measure_union hdisj ((hbit_amb.diff hBitU_amb).inter hMs_amb),
        ENNReal.toReal_add (measure_ne_top μs _) (measure_ne_top μs _),
        ← Measure.real_def, ← Measure.real_def]
    have henn : μs Bad ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (j + L + 1)) := by
      calc μs Bad ≤ ∑' r : ℕ, μs ((BitU \ internalSet (FullIdx s) (Craw j (L + r))) ∪
              (internalSet (FullIdx s) (Craw j (L + r)) \ BitU)) := measure_iUnion_le _
        _ ≤ ∑' r : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (j + (L + r) + 2)) :=
            tsum_le_tsum fun r ↦ (ENNReal.ofReal_toReal (measure_ne_top μs _)).symm.trans_le
              (ENNReal.ofReal_le_ofReal ((measureReal_union_le _ _).trans (hCraw j (L + r)).le))
        _ = ENNReal.ofReal (∑' r : ℕ, (2⁻¹ : ℝ) ^ (j + (L + r) + 2)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg (by positivity) _)
              (summable_two_pow_inv.comp_injective fun a b h ↦ by omega)).symm
        _ = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (j + L + 1)) := by
            congr 1; simp_rw [show ∀ r : ℕ, (2⁻¹ : ℝ) ^ (j + (L + r) + 2) =
              (2⁻¹ : ℝ) ^ (j + L + 1) * ((2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ r) from fun r ↦ by
                rw [show j + (L + r) + 2 = (j + L + 1) + (r + 1) by omega, pow_add, pow_succ']
                ring,
              tsum_mul_left]
            rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
            ring
    rw [← hunion_eq]
    exact (measureReal_mono (Set.union_subset hsub1 hsub2) (measure_ne_top μs _)).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans_eq
        (ENNReal.toReal_ofReal (pow_nonneg (by positivity) _)))
  have hzero : μs.real ((BitU \ β.bitEvent (card_fullIdx s) j) ∩ Ms) +
      μs.real ((β.bitEvent (card_fullIdx s) j \ BitU) ∩ Ms) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (add_nonneg measureReal_nonneg measureReal_nonneg)
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
    have hpow_le : (2⁻¹ : ℝ) ^ (j + L + 1) ≤ (2⁻¹ : ℝ) ^ L :=
      pow_le_pow_of_le_one (by positivity) (by norm_num : (2⁻¹ : ℝ) ≤ 1) (by omega)
    linarith [hbound L]
  have := (measureReal_nonneg : 0 ≤ μs.real ((BitU \ β.bitEvent (card_fullIdx s) j) ∩ Ms))
  have := (measureReal_nonneg : 0 ≤ μs.real ((β.bitEvent (card_fullIdx s) j \ BitU) ∩ Ms))
  exact ⟨by linarith, by linarith⟩

private lemma symmBitFamily_cyl_gen {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {s : ℕ} (β : SymmBitFamily n s)
    {U : LoebSpace n s → ℝ} (hU_meas : Measurable[loebSub n s (FullIdx s)] U)
    (hU_dist : (loebMeasure n hn s).map U = unitIntervalMeasure)
    (hU_indep : Indep (MeasurableSpace.comap U inferInstance)
      (loebLower n s (FullIdx s) ⊔ MeasurableSpace.generateFrom
        (Set.range (fun _ : ℕ ↦ internalSet (FullIdx s) (fun m ↦ monoFin (n m) s))))
      (loebMeasure n hn s))
    (hbit_ae : ∀ j,
      (loebMeasure n hn s).real
          ((U ⁻¹' {t : ℝ | (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * t)} \
            β.bitEvent (card_fullIdx s) j) ∩
            internalSet (FullIdx s) (fun m ↦ monoFin (n m) s)) = 0 ∧
        (loebMeasure n hn s).real
          ((β.bitEvent (card_fullIdx s) j \
            U ⁻¹' {t : ℝ | (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * t)}) ∩
            internalSet (FullIdx s) (fun m ↦ monoFin (n m) s)) = 0)
    {N : ℕ} {B : Finset (Fin N)} (hB : #B = s)
    (K : ℕ) (b : Fin K → Bool) {E : Set (LoebSpace n N)} (hE : E ∈ lowerGen n N B) :
    (loebMeasure n hn N).real
        ((⋂ i : Fin K, if b i then β.bitEvent hB i.val else (β.bitEvent hB i.val)ᶜ) ∩ E) =
      (2⁻¹ : ℝ) ^ K * (loebMeasure n hn N).real E := by
  classical
  let μs := loebMeasure n hn s; let μN := loebMeasure n hn N
  let Ms : Set (LoebSpace n s) := internalSet (FullIdx s) (fun m ↦ monoFin (n m) s)
  have hMs_amb : MeasurableSet Ms :=
    loebSub_le n s (FullIdx s) Ms (measurableSet_loebSub_internalSet _ _)
  let BitU (j : ℕ) : Set (LoebSpace n s) :=
    U ⁻¹' {t : ℝ | (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * t)}
  let eFin : Fin s ≃ FullIdx s :=
    { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩, invFun := fun i ↦ i.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  obtain ⟨C, rfl, hC_low⟩ := lowerGen_mem_pullFinset hB hE
  let Eσ (σ : Equiv.Perm (Fin s)) := internalSet (FullIdx s)
    (fun m ↦ Finset.univ.filter fun v ↦ permFullTuple σ v ∈ C m)
  have hE_eq_sum : μN.real (internalSet B (fun m ↦ pullFinset hB (C m))) =
      ∑ σ : Equiv.Perm (Fin s), μs.real (Ms ∩ Eσ σ) := by
    rw [loebMeasure_real_pullFinset hn hB C,
      show internalSet (FullIdx s) C =
          internalSet (FullIdx s) (fun _ ↦ Finset.univ) ∩ internalSet (FullIdx s) C by
        rw [internalSet_univ, Set.univ_inter],
      loebMeasure_real_symm_inter_eq hn hgrow _ C (fun _ _ _ ↦ by simp)]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [show (fun m ↦ (Finset.univ : Finset (FullTuple (n m) s)) ∩ monoFin (n m) s) =
        fun m ↦ monoFin (n m) s from funext fun m ↦ Finset.univ_inter _]
  let cylFin (L M m : ℕ) : Finset (FullTuple (n m) s) :=
    Finset.univ.filter fun u : FullTuple (n m) s ↦
      ∀ i : Fin K, if b i then u ∈ (Finset.Ico L (L + M)).biUnion (fun l ↦ β.approx i.val l m)
        else u ∉ (Finset.Ico L (L + M)).biUnion (fun l ↦ β.approx i.val l m)
  have hcylFin_symm : ∀ L M, IsSymmTupleSet (cylFin L M) := fun L M m σ u ↦ by
    simp only [cylFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    refine forall_congr' fun i ↦ ?_; cases b i
    · simp only [Bool.false_eq_true, ↓reduceIte, not_exists, not_and]
      exact forall₂_congr fun a _ ↦ not_congr (β.symm i.val a m σ u)
    · simp only [↓reduceIte]
      exact exists_congr fun a ↦ and_congr_right fun _ ↦ β.symm i.val a m σ u
  have hstep_id : ∀ L M,
      μN.real (internalSet B (fun m ↦ pullFinset hB (cylFin L M m)) ∩
        internalSet B (fun m ↦ pullFinset hB (C m))) =
      ∑ σ : Equiv.Perm (Fin s),
        μs.real (internalSet (FullIdx s) (fun m ↦ pullFinset (card_fullIdx s) (cylFin L M m)) ∩
          (Ms ∩ Eσ σ)) := fun L M ↦ by
    have hpull_inter : internalSet B (fun m ↦ pullFinset hB (cylFin L M m)) ∩
        internalSet B (fun m ↦ pullFinset hB (C m)) =
        internalSet B (fun m ↦ pullFinset hB (cylFin L M m ∩ C m)) := by
      rw [internalSet_inter]; congr 1; funext m; ext v
      simp only [Finset.mem_inter, mem_pullFinset_iff]
    rw [hpull_inter, loebMeasure_real_pullFinset hn hB, ← internalSet_inter,
      loebMeasure_real_symm_inter_eq hn hgrow _ C (hcylFin_symm L M)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hp : internalSet (FullIdx s) (fun m ↦ pullFinset (card_fullIdx s) (cylFin L M m)) =
        internalSet (FullIdx s) (cylFin L M) := by
      congr 1; funext m
      rw [pullFinset_symm_eq_of_equiv (card_fullIdx s) (hcylFin_symm L M) eFin m]
      ext u; simp [eFin]
    rw [hp, ← internalSet_inter, Set.inter_assoc]
  have hlhs := symmBitFamily_lim_bits hn β hB b
    (loebSub_le n N B (internalSet B (fun m ↦ pullFinset hB (C m)))
      (measurableSet_loebSub_internalSet B _))
  have hrhs : ∀ σ : Equiv.Perm (Fin s), _ := fun σ ↦
    symmBitFamily_lim_bits hn β (card_fullIdx s) b
      (hMs_amb.inter (loebLower_le n s (FullIdx s) _ (hC_low σ)))
  have hlim_eq :
      μN.real ((⋂ i : Fin K, if b i then β.bitEvent hB i.val else (β.bitEvent hB i.val)ᶜ) ∩
        internalSet B (fun m ↦ pullFinset hB (C m))) =
      ∑ σ : Equiv.Perm (Fin s),
        μs.real ((⋂ i : Fin K, if b i then β.bitEvent (card_fullIdx s) i.val
          else (β.bitEvent (card_fullIdx s) i.val)ᶜ) ∩ (Ms ∩ Eσ σ)) := by
    have hcongr_L : ∀ L : ℕ,
        (limUnder atTop fun M : ℕ ↦ μN.real (internalSet B (fun m ↦ pullFinset hB (cylFin L M m)) ∩
          internalSet B (fun m ↦ pullFinset hB (C m)))) =
        ∑ σ : Equiv.Perm (Fin s), limUnder atTop fun M : ℕ ↦
          μs.real (internalSet (FullIdx s) (fun m ↦ pullFinset (card_fullIdx s) (cylFin L M m)) ∩
            (Ms ∩ Eσ σ)) := fun L ↦ by
      simp_rw [hstep_id L]
      exact (tendsto_finset_sum_real Finset.univ fun σ _ ↦ by
        have ht := Classical.choose_spec ((hrhs σ).1 L); rwa [Tendsto.limUnder_eq ht]).limUnder_eq
    exact tendsto_nhds_unique (hlhs.2.congr hcongr_L)
      (tendsto_finset_sum_real Finset.univ fun σ _ ↦ (hrhs σ).2)
  have hU_term : ∀ σ : Equiv.Perm (Fin s),
      μs.real ((⋂ i : Fin K, if b i then β.bitEvent (card_fullIdx s) i.val
        else (β.bitEvent (card_fullIdx s) i.val)ᶜ) ∩ (Ms ∩ Eσ σ)) =
      (2⁻¹ : ℝ) ^ K * μs.real (Ms ∩ Eσ σ) := by
    intro σ; let Fσ := Ms ∩ Eσ σ
    have hswap := tendsto_measureReal_inter_cyl μs b Fσ
      (X := fun _ i ↦ β.bitEvent (card_fullIdx s) i.val) (Y := fun i ↦ BitU i.val)
      (fun i ↦ by
        have hsub : (β.bitEvent (card_fullIdx s) i.val \ BitU i.val) ∩ Fσ ⊆
            (β.bitEvent (card_fullIdx s) i.val \ BitU i.val) ∩ Ms :=
          Set.inter_subset_inter_right _ Set.inter_subset_left
        have hle : μs.real ((β.bitEvent (card_fullIdx s) i.val \ BitU i.val) ∩ Fσ) ≤ 0 :=
          (measureReal_mono hsub (measure_ne_top μs _)).trans_eq (hbit_ae i.val).2
        rw [le_antisymm hle measureReal_nonneg]; exact tendsto_const_nhds)
      (fun i ↦ by
        have hsub : (BitU i.val \ β.bitEvent (card_fullIdx s) i.val) ∩ Fσ ⊆
            (BitU i.val \ β.bitEvent (card_fullIdx s) i.val) ∩ Ms :=
          Set.inter_subset_inter_right _ Set.inter_subset_left
        have hle : μs.real ((BitU i.val \ β.bitEvent (card_fullIdx s) i.val) ∩ Fσ) ≤ 0 :=
          (measureReal_mono hsub (measure_ne_top μs _)).trans_eq (hbit_ae i.val).1
        rw [le_antisymm hle measureReal_nonneg]; exact tendsto_const_nhds)
    rw [← tendsto_nhds_unique hswap (tendsto_const_nhds (x := μs.real ((⋂ i : Fin K,
      if b i then β.bitEvent (card_fullIdx s) i.val else (β.bitEvent
          (card_fullIdx s) i.val)ᶜ) ∩ Fσ)))]
    have hU_amb : Measurable U := hU_meas.mono (loebSub_le n s (FullIdx s)) le_rfl
    have hU_cube : μs.real ((U ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ) ∩ Fσ) = 0 := by
      have hnull : μs (U ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ) = 0 := by
        rw [← Measure.map_apply hU_amb measurableSet_Ico.compl, hU_dist,
          unitIntervalMeasure_Ico_compl]
      rw [Measure.real_def, measure_mono_null Set.inter_subset_left hnull, ENNReal.toReal_zero]
    have hBitU_dyad :
        μs.real ((⋂ i : Fin K, if b i then BitU i.val else (BitU i.val)ᶜ) ∩ Fσ) =
          μs.real (U ⁻¹' dyadicIco K b ∩ Fσ) := by
      have hagree : ∀ x, U x ∈ Set.Ico (0 : ℝ) 1 →
          ((x ∈ ⋂ i : Fin K, if b i then BitU i.val else (BitU i.val)ᶜ) ↔
            x ∈ U ⁻¹' dyadicIco K b) := fun x h01 ↦ by
        rw [Set.mem_preimage, mem_dyadicIco_iff_fract_bits h01 b, Set.mem_iInter]
        refine forall_congr' fun i ↦ ?_; cases b i <;> simp [BitU]
      have hsub1 : (⋂ i : Fin K, if b i then BitU i.val else (BitU i.val)ᶜ) ∩ Fσ ⊆
          (U ⁻¹' dyadicIco K b ∩ Fσ) ∪ ((U ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ) ∩ Fσ) := by
        rintro x ⟨hxB, hxF⟩
        by_cases h01 : U x ∈ Set.Ico (0 : ℝ) 1
        · exact Or.inl ⟨(hagree x h01).mp hxB, hxF⟩
        · exact Or.inr ⟨h01, hxF⟩
      have hsub2 : U ⁻¹' dyadicIco K b ∩ Fσ ⊆
          ((⋂ i : Fin K, if b i then BitU i.val else (BitU i.val)ᶜ) ∩ Fσ) ∪
            ((U ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ) ∩ Fσ) := by
        rintro x ⟨hxD, hxF⟩
        by_cases h01 : U x ∈ Set.Ico (0 : ℝ) 1
        · exact Or.inl ⟨(hagree x h01).mpr hxD, hxF⟩
        · exact Or.inr ⟨h01, hxF⟩
      refine le_antisymm ?_ ?_
      · linarith [measureReal_mono hsub1 (measure_ne_top μs _),
          measureReal_union_le (μ := μs) (U ⁻¹' dyadicIco K b ∩ Fσ)
            ((U ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ) ∩ Fσ)]
      · linarith [measureReal_mono hsub2 (measure_ne_top μs _),
          measureReal_union_le (μ := μs)
            ((⋂ i : Fin K, if b i then BitU i.val else (BitU i.val)ᶜ) ∩ Fσ)
            ((U ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ) ∩ Fσ)]
    rw [hBitU_dyad]
    have hFσ_gen : MeasurableSet[loebLower n s (FullIdx s) ⊔
        MeasurableSpace.generateFrom (Set.range (fun _ : ℕ ↦ Ms))] Fσ :=
      ((le_sup_right : MeasurableSpace.generateFrom (Set.range (fun _ : ℕ ↦ Ms)) ≤ _) _
          (MeasurableSpace.measurableSet_generateFrom ⟨0, rfl⟩)).inter
        ((le_sup_left : loebLower n s (FullIdx s) ≤ _) _ (hC_low σ))
    have hind := (Indep_iff _ _ μs).mp hU_indep (U ⁻¹' dyadicIco K b) Fσ
      ⟨dyadicIco K b, measurableSet_Ico, rfl⟩ hFσ_gen
    have hU_dyad : μs.real (U ⁻¹' dyadicIco K b) = (2⁻¹ : ℝ) ^ K := by
      dsimp only [dyadicIco]
      rw [Measure.real_def, ← Measure.map_apply hU_amb measurableSet_Ico, hU_dist,
        unitIntervalMeasure_Ico (dyadicLeft_nonneg K b) (dyadicLeft_add_pow_le_one K b),
        ENNReal.toReal_ofReal (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) K])]
      ring
    rw [Measure.real_def, hind, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
      hU_dyad]
  rw [hlim_eq, hE_eq_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ hU_term σ

private lemma symmBitFamily_allOnes_zero {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {s : ℕ}
    (β : SymmBitFamily n s) {N : ℕ} {B : Finset (Fin N)} (hB : #B = s)
    (hcyl_gen : ∀ (K : ℕ) (b : Fin K → Bool) {E : Set (LoebSpace n N)}, E ∈ lowerGen n N B →
      (loebMeasure n hn N).real
          ((⋂ i : Fin K, if b i then β.bitEvent hB i.val else (β.bitEvent hB i.val)ᶜ) ∩ E) =
        (2⁻¹ : ℝ) ^ K * (loebMeasure n hn N).real E)
    (K : ℕ) : loebMeasure n hn N (⋂ M : ℕ, ⋂ r : Fin M, β.bitEvent hB (K + r.val)) = 0 := by
  have huniv_gen : (Set.univ : Set (LoebSpace n N)) ∈ lowerGen n N B :=
    ⟨fun _ _ ↦ Finset.univ, by ext x; simp⟩
  have hM : ∀ M : ℕ,
      (loebMeasure n hn N).real (⋂ M' : ℕ, ⋂ r : Fin M', β.bitEvent hB (K + r.val)) ≤
        (2⁻¹ : ℝ) ^ M := fun M ↦ by
    classical
    let extB (b₀ : Fin K → Bool) : Fin (K + M) → Bool := Fin.addCases b₀ (fun _ ↦ true)
    let cyl (b₀ : Fin K → Bool) : Set (LoebSpace n N) :=
      (⋂ i : Fin (K +
          M), if extB b₀ i then β.bitEvent hB i.val else (β.bitEvent hB i.val)ᶜ) ∩ Set.univ
    have hsub : (⋂ M' : ℕ, ⋂ r : Fin M', β.bitEvent hB (K + r.val)) ⊆
        ⋃ b₀ : Fin K → Bool, cyl b₀ := fun x hx ↦ by
      refine Set.mem_iUnion.mpr
        ⟨fun i : Fin K ↦ decide (x ∈ β.bitEvent hB i.val), Set.mem_iInter.mpr fun i ↦ ?_, trivial⟩
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · simp only [extB, Fin.addCases_left]; by_cases hxi : x ∈ β.bitEvent hB i₁.val <;> simp [hxi]
      · simp only [extB, Fin.addCases_right, ↓reduceIte]
        exact Set.mem_iInter.mp (Set.mem_iInter.mp hx (i₂.val + 1)) ⟨i₂.val, by omega⟩
    have hunion_le : (loebMeasure n hn N).real (⋃ b₀ : Fin K → Bool, cyl b₀) ≤
        ∑ b₀ : Fin K → Bool, (loebMeasure n hn N).real (cyl b₀) := by
      simp only [Measure.real_def]; rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
        (measure_iUnion_fintype_le _ _)
    have huniv1 : (loebMeasure n hn N).real Set.univ = 1 := by simp [Measure.real_def]
    have hsum_eq : ∑ b₀ : Fin K → Bool, (loebMeasure n hn N).real (cyl b₀) = (2⁻¹ : ℝ) ^ M := by
      simp_rw [show ∀ b₀ : Fin K → Bool,
          (loebMeasure n hn N).real (cyl b₀) = (2⁻¹ : ℝ) ^ (K + M) from fun b₀ ↦ by
        have h := hcyl_gen (K + M) (extB b₀) huniv_gen; rwa [huniv1, mul_one] at h,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, ← mul_assoc]
      rw [show (2 : ℝ) ^ K * (2⁻¹ : ℝ) ^ K = 1 from by rw [← mul_pow]; norm_num, one_mul]
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hunion_le.trans_eq hsum_eq)
  have hr0 :
      (loebMeasure n hn N).real (⋂ M' : ℕ, ⋂ r : Fin M', β.bitEvent hB (K + r.val)) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
    obtain ⟨M, hM'⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1); linarith [hM M]
  exact (ENNReal.toReal_eq_zero_iff _).mp hr0 |>.resolve_right (measure_ne_top _ _)

private lemma symmBitFamily_dyadic_gen {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {s : ℕ}
    (β : SymmBitFamily n s) {N : ℕ} {B : Finset (Fin N)} (hB : #B = s)
    (hcyl_gen : ∀ (K : ℕ) (b : Fin K → Bool) {E : Set (LoebSpace n N)}, E ∈ lowerGen n N B →
      (loebMeasure n hn N).real
          ((⋂ i : Fin K, if b i then β.bitEvent hB i.val else (β.bitEvent hB i.val)ᶜ) ∩ E) =
        (2⁻¹ : ℝ) ^ K * (loebMeasure n hn N).real E)
    (K : ℕ) (b : Fin K → Bool) {E : Set (LoebSpace n N)} (hE : E ∈ lowerGen n N B) :
    (loebMeasure n hn N).real (β.toRV hB ⁻¹' dyadicIco K b ∩ E) =
      (2⁻¹ : ℝ) ^ K * (loebMeasure n hn N).real E := by
  classical
  let μN := loebMeasure n hn N; let AllOnes := ⋂ M : ℕ, ⋂ r : Fin M, β.bitEvent hB (K + r.val)
  have hAllOnes_zero : μN AllOnes = 0 := symmBitFamily_allOnes_zero hn β hB hcyl_gen K
  have hiff : ∀ z, z ∉ AllOnes → (z ∈ β.toRV hB ⁻¹' dyadicIco K b ↔
      z ∈ ⋂ i : Fin K, if b i then β.bitEvent hB i.val else (β.bitEvent hB i.val)ᶜ) := fun z hz ↦ by
    simp only [AllOnes, Set.mem_iInter] at hz; push Not at hz; rcases hz with ⟨M, r, hr⟩
    let f : ℕ → Bool := fun j ↦ decide (z ∈ β.bitEvent hB j)
    have hnot1 : ∃ j : ℕ, K ≤ j ∧ f j = false :=
      ⟨K + r.val, Nat.le_add_right K r.val, by simp [f, hr]⟩
    have heq_rv : β.toRV hB z = ∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) * if f j then (1 : ℝ) else 0 := by
      rw [SymmBitFamily.toRV_apply]; refine tsum_congr fun j ↦ ?_; congr 1
      by_cases h : z ∈ β.bitEvent hB j <;> simp [f, h]
    rw [Set.mem_preimage, heq_rv, mem_dyadicIco_iff_bits b hnot1, Set.mem_iInter]
    refine forall_congr' fun i ↦ ?_; cases b i <;> simp [f]
  have hnullE : μN.real (AllOnes ∩ E) = 0 := by
    simp [Measure.real_def, measure_mono_null Set.inter_subset_left hAllOnes_zero]
  have hsub1 : β.toRV hB ⁻¹' dyadicIco K b ∩ E ⊆
      ((⋂ i : Fin K, if b i then β.bitEvent hB i.val else (β.bitEvent hB i.val)ᶜ) ∩ E) ∪
        (AllOnes ∩ E) := by
    rintro z ⟨hz1, hzE⟩
    by_cases h0 : z ∈ AllOnes
    · exact Or.inr ⟨h0, hzE⟩
    · exact Or.inl ⟨(hiff z h0).mp hz1, hzE⟩
  have hsub2 : (⋂ i : Fin K, if b i then β.bitEvent hB i.val else (β.bitEvent hB i.val)ᶜ) ∩ E ⊆
      (β.toRV hB ⁻¹' dyadicIco K b ∩ E) ∪ (AllOnes ∩ E) := by
    rintro z ⟨hz1, hzE⟩
    by_cases h0 : z ∈ AllOnes
    · exact Or.inr ⟨h0, hzE⟩
    · exact Or.inl ⟨(hiff z h0).mpr hz1, hzE⟩
  refine (le_antisymm ?_ ?_).trans (hcyl_gen K b hE)
  · linarith [measureReal_mono hsub1 (measure_ne_top μN _),
      measureReal_union_le (μ := μN)
        ((⋂ i : Fin K, if b i then β.bitEvent hB i.val else (β.bitEvent hB i.val)ᶜ) ∩ E)
            (AllOnes ∩ E)]
  · linarith [measureReal_mono hsub2 (measure_ne_top μN _),
      measureReal_union_le (μ := μN) (β.toRV hB ⁻¹' dyadicIco K b ∩ E) (AllOnes ∩ E)]

/-- Given a `loebSub n s (FullIdx s)`-measurable `unitIntervalMeasure`-distributed random variable
`U` on `LoebSpace n s` that is independent of `loebLower n s (FullIdx s)` together with the
increasing-tuple event `Ms = internalSet (FullIdx s) (monoFin (n m) s)`, there exists a
permutation-symmetric dyadic bit-approximation family `β : SymmBitFamily n s` whose induced
random variables `β.toRV hB` are uniform and independent of `loebLower n N B` on every
`LoebSpace n N` and `s`-subset `B ⊆ Fin N`, and which agrees with `U` almost surely on `Ms`. -/
lemma exists_symmBitFamily_of_indep_uniform {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {s : ℕ}
    {U : LoebSpace n s → ℝ} (hU_meas : Measurable[loebSub n s (FullIdx s)] U)
    (hU_dist : (loebMeasure n hn s).map U = unitIntervalMeasure)
    (hU_indep : Indep (MeasurableSpace.comap U inferInstance)
      (loebLower n s (FullIdx s) ⊔
        MeasurableSpace.generateFrom
          (Set.range (fun _ : ℕ ↦ internalSet (FullIdx s) (fun m ↦ monoFin (n m) s))))
      (loebMeasure n hn s)) :
    ∃ β : SymmBitFamily n s,
      (∀ {N : ℕ} {B : Finset (Fin N)} (hB : #B = s),
        (loebMeasure n hn N).map (β.toRV hB) = unitIntervalMeasure ∧
        Indep (MeasurableSpace.comap (β.toRV hB) inferInstance)
          (loebLower n N B) (loebMeasure n hn N)) ∧
      ∀ᵐ z ∂loebMeasure n hn s,
        z ∈ internalSet (FullIdx s) (fun m ↦ monoFin (n m) s) →
          β.toRV (card_fullIdx s) z = U z := by
  classical
  let Ms : Set (LoebSpace n s) := internalSet (FullIdx s) (fun m ↦ monoFin (n m) s)
  choose Craw hCraw using fun j l : ℕ ↦
    exists_internal_symmDiff_lt hn (FullIdx s)
      (hU_meas ((measurable_fract.comp (measurable_const.mul measurable_id)) measurableSet_Ici))
      (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ (j + l + 2))
  let β : SymmBitFamily n s := ⟨fun j l ↦ symmFin (Craw j l), fun _ _ ↦ isSymmTupleSet_symmFin _⟩
  refine ⟨β, fun {N B} hB ↦ ?_, ?_⟩
  · let μN := loebMeasure n hn N
    have hdyad_gen : ∀ (K : ℕ) (b : Fin K → Bool) {E : Set (LoebSpace n N)}, E ∈ lowerGen n N B →
        μN.real (β.toRV hB ⁻¹' dyadicIco K b ∩ E) = (2⁻¹ : ℝ) ^ K * μN.real E := fun K b {E} hE ↦
      symmBitFamily_dyadic_gen hn β hB
        (fun K' b' {E'} hE' ↦ symmBitFamily_cyl_gen hn hgrow β hU_meas hU_dist hU_indep
          (fun j ↦ symmBitFamily_bit_ae_Ms hn hU_meas hCraw j) hB K' b' hE') K b hE
    have hRV_amb : Measurable (β.toRV hB) := (β.measurable_toRV hB).mono (loebSub_le n N B) le_rfl
    have huniv_gen : (Set.univ : Set (LoebSpace n N)) ∈ lowerGen n N B :=
      ⟨fun _ _ ↦ Finset.univ, by ext x; simp⟩
    have hdist : μN.map (β.toRV hB) = unitIntervalMeasure := by
      have h := dyadic_measure_eq μN hRV_amb (β.toRV_mem_Icc hB) fun K b ↦ by
        have h0 := hdyad_gen K b huniv_gen
        rwa [Set.inter_univ] at h0
      simpa [μN] using h
    refine ⟨hdist, (Indep_iff _ _ μN).mpr ?_⟩
    rintro _ E ⟨A, hA, rfl⟩ hE
    have hA_pre : MeasurableSet (β.toRV hB ⁻¹' A) := hRV_amb hA
    have hlow_amb : ∀ {S : Set (LoebSpace n N)},
        MeasurableSet[loebLower n N B] S → MeasurableSet S :=
      fun hS ↦ loebLower_le n N B _ hS
    have hgen_prod : ∀ E ∈ lowerGen n N B,
        μN (β.toRV hB ⁻¹' A ∩ E) = μN (β.toRV hB ⁻¹' A) * μN E := fun E hE_gen ↦ by
      have hE_amb : MeasurableSet E := hlow_amb
        (by
          rw [← generateFrom_lowerGen_eq_loebLower]
          exact MeasurableSpace.measurableSet_generateFrom hE_gen)
      have hrest := dyadic_measure_eq (μN.restrict E) hRV_amb (β.toRV_mem_Icc hB) fun K b ↦ by
        dsimp only [μN, dyadicIco]
        rw [Measure.real_def, Measure.real_def, Measure.restrict_apply (hRV_amb measurableSet_Ico),
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          ← Measure.real_def, ← Measure.real_def]
        exact hdyad_gen K b hE_gen
      have heval := congrArg (fun m : Measure ℝ ↦ m A) hrest
      rw [Measure.map_apply hRV_amb hA, Measure.restrict_apply hA_pre,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_apply, smul_eq_mul,
        ← hdist, Measure.map_apply hRV_amb hA, mul_comm] at heval
      exact heval
    have htrim : (μN.restrict (β.toRV hB ⁻¹' A)).trim (loebLower_le n N B) =
        (μN (β.toRV hB ⁻¹' A) • μN).trim (loebLower_le n N B) := by
      have hfin : @IsFiniteMeasure (LoebSpace n N) (loebLower n N B)
          ((μN.restrict (β.toRV hB ⁻¹' A)).trim (loebLower_le n N B)) := inferInstance
      refine @ext_of_generate_finite (LoebSpace n N) (loebLower n N B) _ _ (lowerGen n N B)
        (generateFrom_lowerGen_eq_loebLower n N B).symm (isPiSystem_lowerGen n N B) hfin ?_ ?_
      · intro E hE_gen
        have hE_low : MeasurableSet[loebLower n N B] E := by
          rw [← generateFrom_lowerGen_eq_loebLower]
          exact MeasurableSpace.measurableSet_generateFrom hE_gen
        rw [trim_measurableSet_eq (loebLower_le n N B) hE_low,
          trim_measurableSet_eq (loebLower_le n N B) hE_low,
          Measure.restrict_apply (hlow_amb hE_low), Set.inter_comm, hgen_prod E hE_gen,
          smul_apply, smul_eq_mul]
      · rw [trim_measurableSet_eq (loebLower_le n N B) MeasurableSet.univ,
          trim_measurableSet_eq (loebLower_le n N B) MeasurableSet.univ,
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_apply, smul_eq_mul,
          measure_univ (μ := μN), mul_one]
    have heval_E := congrArg (fun m : @Measure (LoebSpace n N) (loebLower n N B) ↦ m E) htrim
    rw [trim_measurableSet_eq (loebLower_le n N B) hE,
      trim_measurableSet_eq (loebLower_le n N B) hE,
      Measure.restrict_apply (hlow_amb hE), Set.inter_comm, smul_apply, smul_eq_mul] at heval_E
    exact heval_E
  · let μs := loebMeasure n hn s
    have hU_amb : Measurable U := hU_meas.mono (loebSub_le n s (FullIdx s)) le_rfl
    have hU_ico : ∀ᵐ z ∂μs, U z ∈ Set.Ico (0 : ℝ) 1 := by
      rw [ae_iff, show {z | ¬ U z ∈ Set.Ico (0 : ℝ) 1} = U ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ from rfl,
        ← Measure.map_apply hU_amb measurableSet_Ico.compl, hU_dist, unitIntervalMeasure_Ico_compl]
    have hbit_agree : ∀ j : ℕ, ∀ᵐ z ∂μs,
        z ∈ Ms → (z ∈ β.bitEvent (card_fullIdx s) j ↔ (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * U z)) :=
      fun j ↦ by
        let BitU : Set (LoebSpace n s) := U ⁻¹' {t | (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * t)}
        obtain ⟨h1_real, h2_real⟩ := symmBitFamily_bit_ae_Ms hn hU_meas hCraw j
        have h1_zero : μs (BitU \ β.bitEvent (card_fullIdx s) j ∩ Ms) = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp h1_real).resolve_right (measure_ne_top _ _)
        have h2_zero : μs (β.bitEvent (card_fullIdx s) j \ BitU ∩ Ms) = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp h2_real).resolve_right (measure_ne_top _ _)
        rw [ae_iff]
        have hsub : {z | ¬ (z ∈ Ms →
            (z ∈ β.bitEvent (card_fullIdx s) j ↔ (2⁻¹ : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * U z)))} ⊆
            (BitU \ β.bitEvent (card_fullIdx s) j ∩ Ms) ∪
              (β.bitEvent (card_fullIdx s) j \ BitU ∩ Ms) :=
          fun z hz ↦ by
            simp only [Set.mem_ofPred_eq, not_imp, Set.mem_union, Set.mem_inter_iff,
              Set.mem_sdiff, BitU, Set.mem_preimage] at hz ⊢
            by_cases h1 : z ∈ β.bitEvent (card_fullIdx s) j
            · exact Or.inr ⟨⟨h1, fun h2 ↦ hz.2 ⟨fun _ ↦ h2, fun _ ↦ h1⟩⟩, hz.1⟩
            · refine Or.inl ⟨⟨?_, h1⟩, hz.1⟩
              by_contra h2
              exact hz.2 ⟨fun hz' ↦ absurd hz' h1, fun hzU ↦ absurd hzU h2⟩
        exact measure_mono_null hsub (measure_union_null h1_zero h2_zero)
    filter_upwards [hU_ico, ae_all_iff.mpr hbit_agree] with z hz01 hall hzMs
    rw [SymmBitFamily.toRV_apply]
    have heq_tsum :
        (∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) *
          (β.bitEvent (card_fullIdx s) j).indicator (1 : LoebSpace n s → ℝ) z) =
        ∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) *
          ({t : ℝ | (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * t)}.indicator (1 : ℝ → ℝ) (U z)) := by
      refine tsum_congr fun j ↦ ?_; congr 1
      have hiff := hall j hzMs
      by_cases h1 : z ∈ β.bitEvent (card_fullIdx s) j
      · have h2 : (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * U z) := by
          linarith [hiff.mp h1]
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, Pi.one_apply]
      · have h2 : ¬ ((1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * U z)) := by
          intro h2'; exact h1 (hiff.mpr (by linarith))
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [heq_tsum]
    exact tsum_binary_fract_eq hz01.1 hz01.2

/-- Existence of a permutation-symmetric dyadic bit-approximation family `β : SymmBitFamily n s`
for every `1 ≤ s` whose induced random variable `(β.toRV hB)` has law `unitIntervalMeasure` and
is independent of `loebLower n N B` on every `LoebSpace n N` and `s`-subset `B ⊆ Fin N`. -/
lemma exists_symmBitFamily_uniform {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {s : ℕ} (hs : 1 ≤ s) :
    ∃ β : SymmBitFamily n s,
      ∀ {N : ℕ} {B : Finset (Fin N)} (hB : #B = s),
        (loebMeasure n hn N).map (β.toRV hB) = unitIntervalMeasure ∧
        Indep (MeasurableSpace.comap (β.toRV hB) inferInstance)
          (loebLower n N B) (loebMeasure n hn N) := by
  let Ms : Set (LoebSpace n s) := internalSet (FullIdx s) (fun m ↦ monoFin (n m) s)
  obtain ⟨U, hU_meas, hU_dist, hU_indep⟩ := exists_indep_uniform_loeb hn hgrow
    (S := FullIdx s) ⟨⟨0, hs⟩, Finset.mem_univ _⟩ (fun _ ↦ Ms)
    (fun _ ↦ mem_internalAlgebra_iff.mpr ⟨_, rfl⟩)
  obtain ⟨β, hβ, _⟩ := exists_symmBitFamily_of_indep_uniform hn hgrow hU_meas hU_dist hU_indep
  exact ⟨β, hβ⟩

end UniformNoise

/-! ### Joint product law of symmetric Loeb uniform coordinates -/

section JointProductLaw

/-- Nonempty subsets of `Fin k` of cardinality strictly less than `r`. -/
abbrev LowerIdx (k r : ℕ) := {e : Finset (Fin k) // e.Nonempty ∧ #e < r}

/-- Strict subsets of `S` in `LowerIdx k r`. -/
def subIdx {k r : ℕ} (S : Finset (Fin k)) : Finset (LowerIdx k r) :=
  Finset.univ.filter fun e : LowerIdx k r ↦ e.val ⊂ S

@[simp]
lemma mem_subIdx_iff {k r : ℕ} (S : Finset (Fin k)) (e : LowerIdx k r) :
    e ∈ subIdx S ↔ e.val ⊂ S := by
  simp [subIdx]

/-- Subsets of `S` in `LowerIdx k r`. -/
def subEqIdx {k r : ℕ} (S : Finset (Fin k)) : Finset (LowerIdx k r) :=
  Finset.univ.filter fun e : LowerIdx k r ↦ e.val ⊆ S

@[simp]
lemma mem_subEqIdx_iff {k r : ℕ} (S : Finset (Fin k)) (e : LowerIdx k r) :
    e ∈ subEqIdx S ↔ e.val ⊆ S := by
  simp [subEqIdx]

/-- Equivalence between `LowerIdx N k` and `BoundedSubIdx (Fin N) (k - 1)` for `2 ≤ k`. -/
def lowerIdxEquivBounded {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    LowerIdx N k ≃ BoundedSubIdx (Fin N) (k - 1) where
  toFun e := ⟨e.val, Finset.card_pos.mpr e.property.1, by have := e.property.2; omega⟩
  invFun S := ⟨S.val, Finset.card_pos.mp S.property.1, by have := S.property.2; omega⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

@[simp]
lemma lowerIdxEquivBounded_apply {k : ℕ} (hk : 2 ≤ k) (N : ℕ) (e : LowerIdx N k) :
    (lowerIdxEquivBounded hk N e).val = e.val := rfl

/-- Evaluation of a symmetric uniform noise family `βOf` at `B : BoundedSubIdx (Fin N) (k - 1)`. -/
noncomputable def symmUniformRV {n : ℕ → ℕ}
    (βOf : ∀ s : ℕ, 1 ≤ s → SymmBitFamily n s)
    {k N : ℕ} (B : BoundedSubIdx (Fin N) (k - 1)) : LoebSpace n N → ℝ :=
  (βOf #B.val B.property.1).toRV rfl

@[simp]
lemma symmUniformRV_apply {n : ℕ → ℕ}
    (βOf : ∀ s : ℕ, 1 ≤ s → SymmBitFamily n s)
    {k N : ℕ} (B : BoundedSubIdx (Fin N) (k - 1)) (x : LoebSpace n N) :
    symmUniformRV βOf B x = (βOf #B.val B.property.1).toRV rfl x := rfl

private lemma joint_map_eq_pi {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k r : ℕ}
    (U : LowerIdx k r → LoebSpace n k → ℝ)
    (hU_meas : ∀ e, Measurable[loebSub n k e.val] (U e))
    (hU_dist : ∀ e, (loebMeasure n hn k).map (U e) = unitIntervalMeasure)
    (hU_indep : ∀ e, Indep (MeasurableSpace.comap (U e) inferInstance)
      (loebLower n k e.val) (loebMeasure n hn k)) :
    (loebMeasure n hn k).map (fun x e ↦ U e x) =
      Measure.pi (fun _ : LowerIdx k r ↦ unitIntervalMeasure) := by
  classical
  let μ := loebMeasure n hn k; let Φ : LoebSpace n k → (LowerIdx k r → ℝ) := fun x e ↦ U e x
  have hU_amb : ∀ e, Measurable (U e) := fun e ↦ (hU_meas e).mono (loebSub_le n k e.val) le_rfl
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (Measurable.of_eval hU_amb) (MeasurableSet.univ_pi hs),
    show Φ ⁻¹' Set.univ.pi s = ⋂ e ∈ (Finset.univ : Finset (LowerIdx k r)), U e ⁻¹' s e from by
      ext x; simp [Φ]]
  suffices hfin : ∀ F : Finset (LowerIdx k r),
      μ (⋂ e ∈ F, U e ⁻¹' s e) = ∏ e ∈ F, unitIntervalMeasure (s e) from hfin Finset.univ
  intro F; induction hnF : #F using Nat.strong_induction_on generalizing F with
  | _ m ih =>
    by_cases hFne : F.Nonempty
    · obtain ⟨e₀, he₀F, he₀max⟩ := Finset.exists_max_image F (fun e ↦ #e.val) hFne
      let F' := F.erase e₀; let A := U e₀ ⁻¹' s e₀; let M := ⋂ e ∈ F', U e ⁻¹' s e
      have hA_sub : MeasurableSet[loebSub n k e₀.val] A := hU_meas e₀ (hs e₀)
      have hA_amb : MeasurableSet A := loebSub_le n k e₀.val A hA_sub
      let 𝒢 : Finset (Finset (Fin k)) := F'.image Subtype.val
      have h𝒢 : ∀ T ∈ 𝒢, ¬ e₀.val ⊆ T := fun T hT hsub ↦ by
        rcases Finset.mem_image.mp hT with ⟨e, heF', rfl⟩
        exact (Finset.mem_erase.mp heF').1 (Subtype.ext (Finset.eq_of_subset_of_card_le hsub
          (he₀max e (Finset.mem_erase.mp heF').2)).symm)
      have hsup_le : (⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k e₀.val ≤
          (inferInstance : MeasurableSpace (LoebSpace n k)) :=
        sup_le (iSup₂_le fun T _ ↦ loebSub_le n k T) (loebLower_le n k e₀.val)
      have hM_sup : MeasurableSet[(⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k e₀.val] M :=
        MeasurableSet.biInter (Finset.countable_toSet F') fun e heF' ↦
          ((le_iSup₂_of_le (f := fun T _ ↦ loebSub n k T) e.val
            (Finset.mem_image_of_mem _ heF') le_rfl).trans le_sup_left) _ (hU_meas e (hs e))
      have hM_amb : MeasurableSet M := hsup_le M hM_sup
      have hIntA : Integrable (A.indicator (1 : LoebSpace n k → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator hA_amb
      have hcond_const :
          μ[A.indicator (1 : LoebSpace n k → ℝ) | loebLower n k e₀.val] =ᵐ[μ] fun _ ↦ μ.real A := by
        refine (ae_eq_condExp_of_forall_setIntegral_eq (loebLower_le n k e₀.val) hIntA
          (fun _ _ _ ↦ (integrable_const _).integrableOn) ?_
          stronglyMeasurable_const.aestronglyMeasurable).symm
        intro B hB _; rw [setIntegral_indicator hA_amb]
        simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
        have hind := (Indep_iff _ _ _).mp (hU_indep e₀) A B ⟨s e₀, hs e₀, rfl⟩ hB
        rw [Set.inter_comm, Measure.real_def, Measure.real_def, Measure.real_def, hind,
          ENNReal.toReal_mul, mul_comm]
      have hsplit : (⋂ e ∈ F, U e ⁻¹' s e) = M ∩ A := by
        ext x; simp only [M, A, Set.mem_inter_iff, Set.mem_iInter, F', Finset.mem_erase]
        refine ⟨fun h ↦ ⟨fun e ⟨_, heF⟩ ↦ h e heF, h e₀ he₀F⟩, fun ⟨h1, h2⟩ e heF ↦ ?_⟩
        by_cases he : e = e₀
        · subst he; exact h2
        · exact h1 e ⟨he, heF⟩
      have hreal_eq : μ.real (M ∩ A) = μ.real M * μ.real A := by
        calc μ.real (M ∩ A) = ∫ x in M, A.indicator (1 : LoebSpace n k → ℝ) x ∂μ := by
              rw [setIntegral_indicator hA_amb]; simp
          _ = ∫ x in M,
                μ[A.indicator (1 : LoebSpace n k → ℝ) |
                  (⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k e₀.val] x ∂μ :=
              (setIntegral_condExp hsup_le hIntA hM_sup).symm
          _ = ∫ x in M, μ[A.indicator (1 : LoebSpace n k → ℝ) | loebLower n k e₀.val] x ∂μ :=
              setIntegral_congr_ae hM_amb
                ((condExp_loeb_eq_lower hn e₀.val 𝒢 h𝒢 hA_sub).mono fun _ hx _ ↦ hx)
          _ = ∫ x in M, μ.real A ∂μ :=
              setIntegral_congr_ae hM_amb (hcond_const.mono fun _ hx _ ↦ hx)
          _ = μ.real M * μ.real A := by simp
      have hmul : μ (M ∩ A) = μ M * μ A := by
        have htr : (μ (M ∩ A)).toReal = (μ M * μ A).toReal := by
          rw [ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, ← Measure.real_def]
          exact hreal_eq
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
          (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))).mp htr
      have hμA : μ A = unitIntervalMeasure (s e₀) := by
        rw [← hU_dist e₀, Measure.map_apply (hU_amb e₀) (hs e₀)]
      rw [hsplit, hmul, hμA, ih #F' (hnF ▸ Finset.card_erase_lt_of_mem he₀F) F' rfl,
        mul_comm, ← Finset.mul_prod_erase F _ he₀F]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFne]; simp [μ]

/-- The joint distribution of `(fun B : BoundedSubIdx (Fin N) (k - 1) ↦ symmUniformRV βOf B x)`
under `loebMeasure n hn N` is the i.i.d. Lebesgue product measure on
`BoundedSubIdx (Fin N) (k - 1) → ℝ`. -/
lemma symmUniformRV_joint_pi {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ} (hk : 2 ≤ k)
    (βOf : ∀ s : ℕ, 1 ≤ s → SymmBitFamily n s)
    (hβ : ∀ {s : ℕ} (hs : 1 ≤ s) {N : ℕ} {B : Finset (Fin N)} (hB : #B = s),
      (loebMeasure n hn N).map ((βOf s hs).toRV hB) = unitIntervalMeasure ∧
      Indep (MeasurableSpace.comap ((βOf s hs).toRV hB) inferInstance)
        (loebLower n N B) (loebMeasure n hn N))
    (N : ℕ) :
    (loebMeasure n hn N).map
        (fun x (B : BoundedSubIdx (Fin N) (k - 1)) ↦ symmUniformRV βOf B x) =
      Measure.pi (fun _ : BoundedSubIdx (Fin N) (k - 1) ↦ unitIntervalMeasure) := by
  let e := lowerIdxEquivBounded hk N
  let f₀ : LoebSpace n N → (LowerIdx N k → ℝ) := fun x d ↦ symmUniformRV βOf (e d) x
  have hf₀_pi : (loebMeasure n hn N).map f₀ =
      Measure.pi (fun _ : LowerIdx N k ↦ unitIntervalMeasure) :=
    joint_map_eq_pi hn (fun d ↦ symmUniformRV βOf (e d))
      (fun d ↦ (βOf #(e d).val (e d).property.1).measurable_toRV rfl)
      (fun d ↦ (hβ (e d).property.1 rfl).1) (fun d ↦ (hβ (e d).property.1 rfl).2)
  let g : (LowerIdx N k → ℝ) → (BoundedSubIdx (Fin N) (k - 1) → ℝ) := fun v B ↦ v (e.symm B)
  have hg_meas : Measurable g := Measurable.of_eval fun B ↦ measurable_pi_apply (e.symm B)
  have hf₀_meas : Measurable f₀ := Measurable.of_eval fun d ↦
    ((βOf #(e d).val (e d).property.1).measurable_toRV rfl).mono (loebSub_le n N (e d).val) le_rfl
  have hcomp : (fun x B ↦ symmUniformRV βOf B x) = g ∘ f₀ := by
    ext x B
    change symmUniformRV βOf B x = symmUniformRV βOf (e (e.symm B)) x
    rw [e.apply_symm_apply B]
  rw [hcomp, ← Measure.map_map hg_meas hf₀_meas, hf₀_pi]
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hg_meas (MeasurableSet.univ_pi hs),
    show g ⁻¹' Set.univ.pi s = Set.univ.pi (fun d ↦ s (e d)) from by
      ext v; simp only [Set.mem_preimage, Set.mem_univ_pi, g]
      exact ⟨fun h d ↦ by simpa using h (e d), fun h B ↦ h (e.symm B)⟩,
    Measure.pi_pi (fun _ ↦ unitIntervalMeasure) (fun d ↦ s (e d))]
  exact Fintype.prod_bijective e e.bijective _ _ fun _ ↦ rfl

end JointProductLaw

end UniformHypergraphon
