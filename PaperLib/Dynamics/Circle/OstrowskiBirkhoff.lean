module

public import PaperLib.Dynamics.Circle.ConvergentError
public import Mathlib.Data.ENat.Basic
public import Mathlib.Dynamics.BirkhoffSum.Basic

import PaperLib.Algebra.ContinuedFractions.Evaluation
import Mathlib.Data.ZMod.Basic

/-!
# Multi-Digit Ostrowski Numeration and Circle Rotation Birkhoff Sums

This module develops unified finite- and infinite-length continued fraction theory for arbitrary
real parameters `α : ℝ` (covering both rational `α ∈ ℚ` with finite continued-fraction length `L`
and reduced denominator `q = q_L` and irrational `α` with `L = ⊤`), the centered fractional-part
circle-rotation Birkhoff sum `S_N(α) = ∑_{n=1}^N ({n α} - 1 / 2)`, multi-digit Ostrowski
numeration on `[0, q_K)`, the sharp continued-fraction approximation inequality
`(a_{ℓ+1} + 2)⁻¹ ≤ q_ℓ * ‖q_ℓ α‖ ≤ a_{ℓ+1}⁻¹`, and Ostrowski's explicit formula for `S_N(α)`.

## Main declarations

- `Dynamics.cfLength`, `Dynamics.cfLength_eq_top_iff`, `Dynamics.lt_cfLength_iff_fract_pos`,
  `Dynamics.lt_cfLength_iff_one_le_cfPartQuotNat`, `Dynamics.cfLength_ratCast_ne_top`,
  `Dynamics.convDen_cfLength_ratCast`, `Dynamics.convNum_cfLength_ratCast`: unified continued
  fraction length `L ∈ ℕ∞`, rational termination, and identification of `(p_L, q_L)` with the
  reduced numerator and denominator of a rational number.
- `Dynamics.convNumPred_mul_convDen_sub_of_le_cfLength`,
  `Dynamics.isCoprime_convNum_convDen_of_le_cfLength`,
  `Dynamics.convDen_mul_sub_convNum_eq_of_le_cfLength`,
  `Dynamics.cfApproxDist_eq_neg_one_pow_mul_of_le_cfLength`,
  `Dynamics.distInt_convDen_eq_cfApproxDist_of_lt_cfLength`,
  `Dynamics.convDen_mul_distInt_bounds`: unified determinant, signed error, and sharp
  continued-fraction inequalities `(a_{ℓ+1} + 2)⁻¹ ≤ q_ℓ * ‖q_ℓ α‖ ≤ a_{ℓ+1}⁻¹` for `0 ≤ ℓ < L`
  excluding the sharp boundary `ℓ = 0, a₁ = 1`.
- `Dynamics.fractCenteredBirkhoffSum`, `Dynamics.fractCenteredBirkhoffSum_eq_birkhoffSum`,
  `Dynamics.fractCenteredBirkhoffSum_add_one`, `Dynamics.fractCenteredBirkhoffSum_neg`,
  `Dynamics.fractCenteredBirkhoffSum_neg_of_irrational`,
  `Dynamics.fractCenteredBirkhoffSum_neg_of_ratCast_lt`,
  `Dynamics.not_fractCenteredBirkhoffSum_neg_zero`: centered circle-rotation Birkhoff sums,
  `1`-periodicity, exact-guard oddness, and sharpness counterexample at `α = 0, N = 1`.
- `Dynamics.ostrowskiDigitAux`, `Dynamics.ostrowskiDigit`, `Dynamics.IsOstrowskiAdmissible`,
  `Dynamics.sum_mul_convDen_lt_of_isOstrowskiAdmissible`,
  `Dynamics.isOstrowskiAdmissible_ostrowskiDigit`, `Dynamics.sum_ostrowskiDigit_mul_convDen_eq`,
  `Dynamics.ostrowskiDigit_unique`, `Dynamics.ostrowskiEquiv`: multi-digit Ostrowski numeration,
  prefix-sum bounds, uniqueness, and canonical bijection with `[0, q_K)`.
- `Dynamics.ostrowski_fractCenteredBirkhoffSum_eq`,
  `Dynamics.ostrowski_fractCenteredBirkhoffSum_eq_of_irrational`,
  `Dynamics.ostrowski_fractCenteredBirkhoffSum_eq_of_ratCast`: Ostrowski's explicit formula for
  `S_N(α)` for arbitrary rational and irrational `α`.
- `Dynamics.not_inv_add_two_le_convDen_mul_distInt_three_fourths`,
  `Dynamics.not_inv_add_two_le_convDen_mul_distInt_threeSubSqrtTwoDivTwo`,
  `Dynamics.ostrowskiBirkhoff_one_fifth_witness`, `Dynamics.ostrowskiBirkhoff_sqrt_two_witness`,
  `Dynamics.exists_isOstrowskiAdmissible_and_not_isOstrowskiAdmissible`: domain-authentic
  non-vacuity and sharpness witnesses.

## References

* Bence Borda, *Limit laws of maximal Birkhoff sums for circle rotations via quantum modular
  forms*, arXiv:2303.07796 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Dynamics

open PaperLib.Dynamics

/-! ### Unified Finite and Infinite Continued Fractions -/

section UnifiedContinuedFractions

private lemma fract_cfIter_eq_zero_of_le {α : ℝ} {k m : ℕ} (hkm : k ≤ m)
    (hk : Int.fract (cfIter α k) = 0) : Int.fract (cfIter α m) = 0 := by
  induction hkm with
  | refl => exact hk
  | @step n _ ih =>
    rw [cfIter_succ, ih, inv_zero, Int.fract_zero]

private lemma cfPartQuotNat_succ_eq_cfDigit (α : ℝ) (k : ℕ) :
    cfPartQuotNat α (k + 1) = GenContFract.cfDigit (Int.fract α) (k + 1) := by
  rw [cfPartQuotNat_succ, GenContFract.cfDigit_succ]

private lemma fract_mem_Ico (α : ℝ) : Int.fract α ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg α, Int.fract_lt_one α⟩

private lemma one_le_cfPartQuotNat_succ_iff_fract_pos (α : ℝ) (k : ℕ) :
    1 ≤ cfPartQuotNat α (k + 1) ↔ 0 < Int.fract (cfIter α k) := by
  rw [cfPartQuotNat_succ_eq_cfDigit, GenContFract.one_le_cfDigit_succ_iff (fract_mem_Ico α) k,
    fract_cfIter]

private lemma cfPartQuot_succ_eq_natCast (α : ℝ) (k : ℕ) :
    cfPartQuot α (k + 1) = (cfPartQuotNat α (k + 1) : ℤ) := by
  rw [cfPartQuotNat_succ_eq_cfDigit, cfPartQuot_succ,
    GenContFract.cfDigit_succ_cast_int (fract_mem_Ico α) k]

private lemma convDen_eq_cfDenSeq_cfDigit (α : ℝ) (k : ℕ) :
    convDen α k = GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract α)) k := by
  rw [convDen_def, GenContFract.cfDenSeq_def]
  exact GenContFract.cfDen_congr fun j _ ↦ cfPartQuotNat_succ_eq_cfDigit α j

private lemma convNum_eq_cfNumSeqInt_cfDigit (α : ℝ) (k : ℕ) :
    convNum α k = GenContFract.cfNumSeqInt ⌊α⌋ (GenContFract.cfDigit (Int.fract α)) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · rw [convNum_one, GenContFract.cfNumSeqInt_one, cfPartQuot_zero,
        cfPartQuot_succ_eq_natCast, cfPartQuotNat_succ_eq_cfDigit, mul_comm]
    · rw [convNum_add_two, GenContFract.cfNumSeqInt_add_two, ih (k + 1) (by omega),
        ih k (by omega), cfPartQuot_succ_eq_natCast, cfPartQuotNat_succ_eq_cfDigit]

/-- The continued-fraction length `L(α) ∈ ℕ∞` of `α : ℝ`: the least `k : ℕ` with
`Int.fract (cfIter α k) = 0` if one exists (rational `α`), and `⊤` otherwise (irrational `α`). -/
noncomputable def cfLength (α : ℝ) : ℕ∞ :=
  by classical exact if h : ∃ k : ℕ, Int.fract (cfIter α k) = 0 then (Nat.find h : ℕ∞) else ⊤

/-- Definitional formula for `cfLength α`. -/
theorem cfLength_def (α : ℝ) :
    cfLength α =
      (by classical exact if h : ∃ k : ℕ, Int.fract (cfIter α k) = 0 then (Nat.find h : ℕ∞)
        else ⊤) :=
  rfl

/-- `k < cfLength α` if and only if `0 < Int.fract (cfIter α k)`. -/
@[simp, grind =]
theorem lt_cfLength_iff_fract_pos {α : ℝ} {k : ℕ} :
    (k : ℕ∞) < cfLength α ↔ 0 < Int.fract (cfIter α k) := by
  classical
  rw [cfLength_def]
  split_ifs with h
  · rw [Nat.cast_lt]
    refine ⟨fun hlt ↦ (Int.fract_nonneg _).lt_of_ne' (Nat.find_min h hlt), fun hpos ↦ ?_⟩
    by_contra hle
    exact hpos.ne' (fract_cfIter_eq_zero_of_le (Nat.le_of_not_lt hle) (Nat.find_spec h))
  · push Not at h
    exact ⟨fun _ ↦ (Int.fract_nonneg _).lt_of_ne' (h k), fun _ ↦ WithTop.coe_lt_top k⟩

/-- `k < cfLength α` if and only if `1 ≤ cfPartQuotNat α (k + 1)`. -/
theorem lt_cfLength_iff_one_le_cfPartQuotNat {α : ℝ} {k : ℕ} :
    (k : ℕ∞) < cfLength α ↔ 1 ≤ cfPartQuotNat α (k + 1) := by
  rw [lt_cfLength_iff_fract_pos, one_le_cfPartQuotNat_succ_iff_fract_pos]

/-- `K ≤ cfLength α` if and only if `1 ≤ cfPartQuotNat α (j + 1)` for all `j < K`. -/
theorem le_cfLength_iff_forall_one_le_cfPartQuotNat {α : ℝ} {K : ℕ} :
    (K : ℕ∞) ≤ cfLength α ↔ ∀ j < K, 1 ≤ cfPartQuotNat α (j + 1) := by
  refine ⟨fun hK j hj ↦ lt_cfLength_iff_one_le_cfPartQuotNat.mp
    ((Nat.cast_lt.mpr hj).trans_le hK), fun h ↦ ?_⟩
  by_contra hlt
  have hgt : cfLength α < (K : ℕ∞) := lt_of_not_ge hlt
  cases hL : cfLength α with
  | top => simp [hL] at hgt
  | coe L =>
    have hLK : L < K := by simpa [hL] using hgt
    have h1 := lt_cfLength_iff_one_le_cfPartQuotNat.mpr (h L hLK)
    rw [hL] at h1
    exact lt_irrefl _ h1

/-- If `cfLength α = L` for `L : ℕ`, then `Int.fract (cfIter α L) = 0`. -/
theorem fract_cfIter_eq_zero_of_cfLength_eq {α : ℝ} {L : ℕ} (hL : cfLength α = L) :
    Int.fract (cfIter α L) = 0 := by
  have hnot : ¬ (0 < Int.fract (cfIter α L)) := by
    rw [← lt_cfLength_iff_fract_pos, hL]
    exact lt_irrefl _
  exact le_antisymm (not_lt.mp hnot) (Int.fract_nonneg _)

/-- `cfLength α = L` for `L : ℕ` if and only if `Int.fract (cfIter α L) = 0` and
`0 < Int.fract (cfIter α j)` for all `j < L`. -/
theorem cfLength_eq_coe_iff {α : ℝ} {L : ℕ} :
    cfLength α = (L : ℕ∞) ↔
      Int.fract (cfIter α L) = 0 ∧ ∀ j < L, 0 < Int.fract (cfIter α j) := by
  constructor
  · intro hL
    refine ⟨fract_cfIter_eq_zero_of_cfLength_eq hL, fun j hj ↦ ?_⟩
    rw [← lt_cfLength_iff_fract_pos, hL]
    exact Nat.cast_lt.mpr hj
  · rintro ⟨h0, hpos⟩
    apply le_antisymm
    · by_contra hgt
      have hlt : (L : ℕ∞) < cfLength α := lt_of_not_ge hgt
      exact (lt_cfLength_iff_fract_pos.mp hlt).ne' h0
    · exact le_cfLength_iff_forall_one_le_cfPartQuotNat.mpr fun j hj ↦
        (one_le_cfPartQuotNat_succ_iff_fract_pos α j).mpr (hpos j hj)

/-- `cfLength α = ⊤` if and only if `α` is irrational. -/
@[simp, grind =]
theorem cfLength_eq_top_iff {α : ℝ} : cfLength α = ⊤ ↔ Irrational α := by
  have hirr : Irrational α ↔ Irrational (Int.fract α) := by
    rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg]
    exact irrational_add_intCast_iff.symm
  rw [hirr, GenContFract.irrational_iff_forall_one_le_cfDigit (fract_mem_Ico α)]
  constructor
  · intro htop n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [← cfPartQuotNat_succ_eq_cfDigit, ← lt_cfLength_iff_one_le_cfPartQuotNat, htop]
    exact WithTop.coe_lt_top k
  · intro hall
    by_contra hne
    obtain ⟨L, hL⟩ := WithTop.ne_top_iff_exists.mp hne
    have h1 := hall (L + 1) (Nat.succ_le_succ (Nat.zero_le L))
    rw [← cfPartQuotNat_succ_eq_cfDigit, ← lt_cfLength_iff_one_le_cfPartQuotNat, ← hL] at h1
    exact lt_irrefl _ h1

/-- Every rational number `r : ℚ` has finite continued-fraction length `cfLength (r : ℝ) ≠ ⊤`. -/
theorem cfLength_ratCast_ne_top (r : ℚ) : cfLength (r : ℝ) ≠ ⊤ :=
  mt cfLength_eq_top_iff.mp fun h ↦ h ⟨r, rfl⟩

/-- `cfLength` is invariant under adding `1`. -/
@[simp, grind =]
theorem cfLength_add_one (α : ℝ) : cfLength (α + 1) = cfLength α := by
  have hfr : ∀ k : ℕ, Int.fract (cfIter (α + 1) k) = Int.fract (cfIter α k) := fun k ↦ by
    rw [fract_cfIter, fract_cfIter, Int.fract_add_one]
  classical
  simp only [cfLength_def, hfr]

/-- For `(k : ℕ∞) < cfLength α`, the `(k + 1)`-st natural partial quotient is at least `1`. -/
theorem one_le_cfPartQuotNat_succ_of_lt_cfLength {α : ℝ} {k : ℕ} (hk : (k : ℕ∞) < cfLength α) :
    1 ≤ cfPartQuotNat α (k + 1) :=
  lt_cfLength_iff_one_le_cfPartQuotNat.mp hk

/-- For `(k : ℕ∞) ≤ cfLength α`, the `k`-th continuant denominator satisfies `1 ≤ convDen α k`. -/
theorem one_le_convDen_of_le_cfLength {α : ℝ} {k : ℕ} (hk : (k : ℕ∞) ≤ cfLength α) :
    1 ≤ convDen α k := by
  rw [convDen_eq_cfDenSeq_cfDigit]
  refine GenContFract.one_le_cfDenSeq fun j hj1 hjk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [← cfPartQuotNat_succ_eq_cfDigit]
  exact le_cfLength_iff_forall_one_le_cfPartQuotNat.mp hk m (by omega)

/-- For `(k : ℕ∞) < cfLength α`, the continuant denominators are nondecreasing at `k`:
`convDen α k ≤ convDen α (k + 1)`. -/
theorem convDen_le_succ_of_lt_cfLength {α : ℝ} {k : ℕ} (hk : (k : ℕ∞) < cfLength α) :
    convDen α k ≤ convDen α (k + 1) := by
  rw [convDen_succ_eq]
  have hmul : convDen α k ≤ cfPartQuotNat α (k + 1) * convDen α k := by
    simpa using Nat.mul_le_mul_right (convDen α k) (one_le_cfPartQuotNat_succ_of_lt_cfLength hk)
  omega

/-- Monotonicity of continuant denominators on `m ≤ k ≤ cfLength α`. -/
theorem convDen_mono_of_le_cfLength {α : ℝ} {m k : ℕ} (hmk : m ≤ k)
    (hk : (k : ℕ∞) ≤ cfLength α) : convDen α m ≤ convDen α k := by
  induction hmk with
  | refl => exact le_rfl
  | @step n hmn ih =>
    have hn : (n : ℕ∞) < cfLength α :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hk
    exact (ih hn.le).trans (convDen_le_succ_of_lt_cfLength hn)

/-- For `(k : ℕ∞) ≤ cfLength α`, `convDenPred α k ≤ convDen α k`. -/
theorem convDenPred_le_convDen_of_le_cfLength {α : ℝ} {k : ℕ} (hk : (k : ℕ∞) ≤ cfLength α) :
    convDenPred α k ≤ convDen α k := by
  cases k with
  | zero => simp
  | succ k =>
    exact convDen_le_succ_of_lt_cfLength
      (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hk)

/-- Linear growth `k ≤ convDen α k` whenever `(k : ℕ∞) ≤ cfLength α`. -/
theorem le_convDen_of_le_cfLength {α : ℝ} {k : ℕ} (hk : (k : ℕ∞) ≤ cfLength α) :
    k ≤ convDen α k := by
  rw [convDen_eq_cfDenSeq_cfDigit]
  refine GenContFract.le_cfDenSeq fun j hj1 hjk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [← cfPartQuotNat_succ_eq_cfDigit]
  exact le_cfLength_iff_forall_one_le_cfPartQuotNat.mp hk m (by omega)

/-- For `(k : ℕ∞) < cfLength α`, we have `2 ≤ convDen α (k + 1)` whenever `k ≠ 0` or
`2 ≤ cfPartQuotNat α 1`. -/
theorem two_le_convDen_succ_of_lt_cfLength {α : ℝ} {k : ℕ} (hk : (k : ℕ∞) < cfLength α)
    (hguard : k ≠ 0 ∨ 2 ≤ cfPartQuotNat α 1) : 2 ≤ convDen α (k + 1) := by
  cases k with
  | zero =>
    rcases hguard with hne | h2
    · exact absurd rfl hne
    · simpa [convDen_one] using h2
  | succ m =>
    rw [convDen_add_two]
    have hm : (m : ℕ∞) ≤ cfLength α :=
      le_trans (Nat.cast_le.mpr (Nat.le_succ m)) hk.le
    have hq0 := one_le_convDen_of_le_cfLength hm
    have hq1 := one_le_convDen_of_le_cfLength hk.le
    have ha := one_le_cfPartQuotNat_succ_of_lt_cfLength hk
    have hmul : 1 ≤ cfPartQuotNat α (m + 2) * convDen α (m + 1) := Nat.mul_pos ha hq1
    omega

/-- Unconditional unimodular determinant identity `p_{k-1} q_k - q_{k-1} p_k = (-1)^k` for all
`α : ℝ` and all `k : ℕ`. -/
theorem convNumPred_mul_convDen_sub_of_le_cfLength (α : ℝ) (k : ℕ) :
    convNumPred α k * (convDen α k : ℤ) - (convDenPred α k : ℤ) * convNum α k = (-1) ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [convNumPred_succ, convDenPred_succ, convNum_eq_cfNumSeqInt_cfDigit,
      convNum_eq_cfNumSeqInt_cfDigit, convDen_eq_cfDenSeq_cfDigit, convDen_eq_cfDenSeq_cfDigit]
    have hcas := GenContFract.cfNumSeqInt_mul_cfDenSeq_sub ⌊α⌋
      (GenContFract.cfDigit (Int.fract α)) k
    linear_combination hcas

/-- Universal coprimality `IsCoprime (convNum α k) (convDen α k : ℤ)` for all `α : ℝ` and `k : ℕ`.
-/
theorem isCoprime_convNum_convDen_of_le_cfLength (α : ℝ) (k : ℕ) :
    IsCoprime (convNum α k) (convDen α k : ℤ) := by
  rw [convNum_eq_cfNumSeqInt_cfDigit, convDen_eq_cfDenSeq_cfDigit]
  exact GenContFract.isCoprime_cfNumSeqInt_cfDenSeq ⌊α⌋ (GenContFract.cfDigit (Int.fract α)) k

/-- Exact signed linear-form error identity for any `α : ℝ` and `(k : ℕ∞) ≤ cfLength α`:
`q_k α - p_k = (-1)^k * {α_k} / (q_k + {α_k} * q_{k-1})`. -/
theorem convDen_mul_sub_convNum_eq_of_le_cfLength {α : ℝ} {k : ℕ} (hk : (k : ℕ∞) ≤ cfLength α) :
    (convDen α k : ℝ) * α - (convNum α k : ℝ) =
      (-1 : ℝ) ^ k * Int.fract (cfIter α k) /
        ((convDen α k : ℝ) + Int.fract (cfIter α k) * (convDenPred α k : ℝ)) := by
  cases k with
  | zero =>
    rw [convDen_zero, convNum_zero, cfPartQuot_zero, convDenPred_zero, cfIter_zero, Int.fract]
    simp
  | succ m =>
    have hd : ∀ j, 1 ≤ j → j ≤ m + 1 → 1 ≤ GenContFract.cfDigit (Int.fract α) j := by
      intro j hj1 hjm
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      rw [← cfPartQuotNat_succ_eq_cfDigit]
      exact le_cfLength_iff_forall_one_le_cfPartQuotNat.mp hk i (by omega)
    have hsub := GenContFract.sub_cfNumSeq_div_cfDenSeq_eq_gaussMap (fract_mem_Ico α)
      (n := m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hd
    rw [Nat.add_sub_cancel, ← fract_cfIter] at hsub
    rw [convDen_eq_cfDenSeq_cfDigit, convDenPred_succ, convDen_eq_cfDenSeq_cfDigit,
      convNum_eq_cfNumSeqInt_cfDigit, GenContFract.cfNumSeqInt_def]
    have hq_pos : (0 : ℝ) < GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract α)) (m + 1) := by
      exact_mod_cast GenContFract.cfDenSeq_pos hd
    have hden_pos : 0 < (GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract α)) (m + 1) : ℝ) +
        Int.fract (cfIter α (m + 1)) *
          (GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract α)) m : ℝ) :=
      add_pos_of_pos_of_nonneg hq_pos (mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _))
    have hnum_zero : ((GenContFract.cfNum (fun i ↦ GenContFract.cfDigit (Int.fract α) (i + 1))
        (m + 1) : ℕ) : ℝ) =
        (GenContFract.cfNumSeq (GenContFract.cfDigit (Int.fract α)) (m + 1) : ℝ) := by
      rw [GenContFract.cfNumSeq_def, GenContFract.cfDigit_zero, zero_mul, zero_add]
    have hα : α = (⌊α⌋ : ℝ) + Int.fract α := by rw [Int.fract]; ring
    push_cast
    rw [hnum_zero]
    have hmul := congrArg ((GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract α))
      (m + 1) : ℝ) * ·) hsub
    rw [mul_sub, mul_div_cancel₀ _ hq_pos.ne'] at hmul
    have hrhs : (GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract α)) (m + 1) : ℝ) *
        ((-1 : ℝ) ^ (m + 1) * Int.fract (cfIter α (m + 1)) /
          ((GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract α)) (m + 1) : ℝ) *
            ((GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract α)) (m + 1) : ℝ) +
              Int.fract (cfIter α (m + 1)) *
                (GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract α)) m : ℝ)))) =
        (-1 : ℝ) ^ (m + 1) * Int.fract (cfIter α (m + 1)) /
          ((GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract α)) (m + 1) : ℝ) +
            Int.fract (cfIter α (m + 1)) *
              (GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract α)) m : ℝ)) := by
      field_simp [hq_pos.ne', hden_pos.ne']
    rw [hrhs] at hmul
    linear_combination hmul +
      (GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract α)) (m + 1) : ℝ) * hα

/-- For a rational number `r : ℚ` with continued-fraction length `L : ℕ`, the `L`-th continuant
denominator equals the reduced denominator `r.den`. -/
theorem convDen_cfLength_ratCast (r : ℚ) {L : ℕ} (hL : cfLength (r : ℝ) = L) :
    convDen (r : ℝ) L = r.den := by
  have herr := convDen_mul_sub_convNum_eq_of_le_cfLength (α := (r : ℝ)) (k := L) hL.symm.le
  rw [fract_cfIter_eq_zero_of_cfLength_eq hL, mul_zero, zero_div, sub_eq_zero] at herr
  have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den r).symm
  have herr' : (convDen (r : ℝ) L : ℝ) * ((r.num : ℝ) / (r.den : ℝ)) = (convNum (r : ℝ) L : ℝ) :=
    hr_eq ▸ herr
  have hrden_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hcross_real : (convDen (r : ℝ) L : ℝ) * (r.num : ℝ) =
      (convNum (r : ℝ) L : ℝ) * (r.den : ℝ) := by
    field_simp [hrden_pos.ne'] at herr'
    linarith
  have hcross : (convDen (r : ℝ) L : ℤ) * r.num = convNum (r : ℝ) L * (r.den : ℤ) := by
    exact_mod_cast hcross_real
  have hcop1 : IsCoprime (convDen (r : ℝ) L : ℤ) (convNum (r : ℝ) L) :=
    (isCoprime_convNum_convDen_of_le_cfLength (r : ℝ) L).symm
  have hcop2 : IsCoprime (r.den : ℤ) r.num := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact r.reduced.symm
  have hdvd1 : (convDen (r : ℝ) L : ℤ) ∣ (r.den : ℤ) :=
    hcop1.dvd_of_dvd_mul_left ⟨r.num, hcross.symm⟩
  have hdvd2 : (r.den : ℤ) ∣ (convDen (r : ℝ) L : ℤ) :=
    hcop2.dvd_of_dvd_mul_left ⟨convNum (r : ℝ) L, by linarith⟩
  exact Nat.dvd_antisymm (Int.ofNat_dvd.mp hdvd1) (Int.ofNat_dvd.mp hdvd2)

/-- For a rational number `r : ℚ` with continued-fraction length `L : ℕ`, the `L`-th continuant
numerator equals the reduced numerator `r.num`. -/
theorem convNum_cfLength_ratCast (r : ℚ) {L : ℕ} (hL : cfLength (r : ℝ) = L) :
    convNum (r : ℝ) L = r.num := by
  have herr := convDen_mul_sub_convNum_eq_of_le_cfLength (α := (r : ℝ)) (k := L) hL.symm.le
  rw [fract_cfIter_eq_zero_of_cfLength_eq hL, mul_zero, zero_div, sub_eq_zero,
    convDen_cfLength_ratCast r hL] at herr
  have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den r).symm
  have herr' : (r.den : ℝ) * ((r.num : ℝ) / (r.den : ℝ)) = (convNum (r : ℝ) L : ℝ) := by
    simpa [← hr_eq] using herr
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr r.pos).ne'] at herr'
  exact_mod_cast herr'.symm

/-- Exact magnitude formula for `cfApproxDist α k` whenever `(k : ℕ∞) ≤ cfLength α`. -/
theorem cfApproxDist_eq_of_le_cfLength {α : ℝ} {k : ℕ} (hk : (k : ℕ∞) ≤ cfLength α) :
    cfApproxDist α k =
      Int.fract (cfIter α k) /
        ((convDen α k : ℝ) + Int.fract (cfIter α k) * (convDenPred α k : ℝ)) := by
  have hq_pos : (0 : ℝ) < convDen α k := by
    exact_mod_cast one_le_convDen_of_le_cfLength hk
  have hden_pos : 0 < (convDen α k : ℝ) + Int.fract (cfIter α k) * (convDenPred α k : ℝ) :=
    add_pos_of_pos_of_nonneg hq_pos (mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _))
  rw [cfApproxDist_def, convDen_mul_sub_convNum_eq_of_le_cfLength hk, abs_div, abs_mul,
    abs_neg_one_pow, one_mul, abs_of_nonneg (Int.fract_nonneg _), abs_of_pos hden_pos]

/-- Exact sign identity `cfApproxDist α k = (-1)^k * (q_k α - p_k)` for all
`(k : ℕ∞) ≤ cfLength α`. -/
theorem cfApproxDist_eq_neg_one_pow_mul_of_le_cfLength {α : ℝ} {k : ℕ}
    (hk : (k : ℕ∞) ≤ cfLength α) :
    cfApproxDist α k = (-1 : ℝ) ^ k * ((convDen α k : ℝ) * α - (convNum α k : ℝ)) := by
  rw [cfApproxDist_eq_of_le_cfLength hk, convDen_mul_sub_convNum_eq_of_le_cfLength hk,
    ← mul_div_assoc, ← mul_assoc, ← mul_pow]
  norm_num

/-- Reciprocal formula `cfApproxDist α k = 1 / (α_{k+1} * q_k + q_{k-1})` for all
`(k : ℕ∞) < cfLength α`. -/
theorem cfApproxDist_eq_one_div_of_lt_cfLength {α : ℝ} {k : ℕ} (hk : (k : ℕ∞) < cfLength α) :
    cfApproxDist α k = 1 / (cfIter α (k + 1) * (convDen α k : ℝ) + (convDenPred α k : ℝ)) := by
  have hfr_pos : 0 < Int.fract (cfIter α k) := lt_cfLength_iff_fract_pos.mp hk
  have hq_pos : (0 : ℝ) < convDen α k := by
    exact_mod_cast one_le_convDen_of_le_cfLength hk.le
  rw [cfApproxDist_eq_of_le_cfLength hk.le, cfIter_succ]
  have hden1 : (convDen α k : ℝ) + Int.fract (cfIter α k) * (convDenPred α k : ℝ) ≠ 0 := by
    positivity
  have hden2 : (Int.fract (cfIter α k))⁻¹ * (convDen α k : ℝ) + (convDenPred α k : ℝ) ≠ 0 := by
    positivity
  field_simp [hfr_pos.ne', hden1, hden2]

/-- Strict positivity `0 < cfApproxDist α k` for all `(k : ℕ∞) < cfLength α`. -/
theorem cfApproxDist_pos_of_lt_cfLength {α : ℝ} {k : ℕ} (hk : (k : ℕ∞) < cfLength α) :
    0 < cfApproxDist α k := by
  rw [cfApproxDist_eq_of_le_cfLength hk.le]
  have hfr_pos : 0 < Int.fract (cfIter α k) := lt_cfLength_iff_fract_pos.mp hk
  have hq_pos : (0 : ℝ) < convDen α k := by
    exact_mod_cast one_le_convDen_of_le_cfLength hk.le
  positivity

/-- Unified upper bound `cfApproxDist α k ≤ 1 / q_{k+1}` for all `(k : ℕ∞) < cfLength α` (holding
with equality at `k = L - 1` for rational `α`). -/
theorem cfApproxDist_le_one_div_convDen_of_lt_cfLength {α : ℝ} {k : ℕ}
    (hk : (k : ℕ∞) < cfLength α) :
    cfApproxDist α k ≤ 1 / (convDen α (k + 1) : ℝ) := by
  rw [cfApproxDist_eq_one_div_of_lt_cfLength hk]
  have hk1 : ((k + 1 : ℕ) : ℕ∞) ≤ cfLength α := by
    cases hL : cfLength α with
    | top => simp
    | coe L =>
      rw [hL] at hk
      exact Nat.cast_le.mpr (Nat.add_one_le_of_lt (Nat.cast_lt.mp hk))
  have hq1_pos : (0 : ℝ) < convDen α (k + 1) := by
    exact_mod_cast one_le_convDen_of_le_cfLength hk1
  have hfl : ((cfPartQuotNat α (k + 1) : ℕ) : ℝ) ≤ cfIter α (k + 1) := by
    rw [← Int.cast_natCast, ← cfPartQuot_succ_eq_natCast, cfPartQuot_def]
    exact Int.floor_le _
  have hden : (convDen α (k + 1) : ℝ) =
      (cfPartQuotNat α (k + 1) : ℝ) * (convDen α k : ℝ) + (convDenPred α k : ℝ) := by
    rw [convDen_succ_eq]; push_cast; rfl
  refine one_div_le_one_div_of_le hq1_pos ?_
  rw [hden]
  nlinarith [Nat.cast_nonneg (α := ℝ) (convDen α k)]

/-- Unified strict lower bound `1 / (q_{k+1} + q_k) < cfApproxDist α k` for all
`(k : ℕ∞) < cfLength α`. -/
theorem one_div_convDen_add_lt_cfApproxDist_of_lt_cfLength {α : ℝ} {k : ℕ}
    (hk : (k : ℕ∞) < cfLength α) :
    1 / ((convDen α (k + 1) : ℝ) + (convDen α k : ℝ)) < cfApproxDist α k := by
  rw [cfApproxDist_eq_one_div_of_lt_cfLength hk]
  have hfr_pos : 0 < Int.fract (cfIter α k) := lt_cfLength_iff_fract_pos.mp hk
  have hq_pos : (0 : ℝ) < convDen α k := by
    exact_mod_cast one_le_convDen_of_le_cfLength hk.le
  have hlt : cfIter α (k + 1) < (cfPartQuotNat α (k + 1) : ℝ) + 1 := by
    rw [← Int.cast_natCast, ← cfPartQuot_succ_eq_natCast, cfPartQuot_def]
    exact Int.lt_floor_add_one _
  have hden_pos : 0 < cfIter α (k + 1) * (convDen α k : ℝ) + (convDenPred α k : ℝ) := by
    rw [cfIter_succ]; positivity
  have hden : (convDen α (k + 1) : ℝ) =
      (cfPartQuotNat α (k + 1) : ℝ) * (convDen α k : ℝ) + (convDenPred α k : ℝ) := by
    rw [convDen_succ_eq]; push_cast; rfl
  refine one_div_lt_one_div_of_lt hden_pos ?_
  rw [hden]
  nlinarith

/-- Sharp identification `Real.distInt (q_k α) = cfApproxDist α k` for arbitrary `α : ℝ` whenever
`(k : ℕ∞) < cfLength α` and `2 ≤ convDen α (k + 1)`. -/
theorem distInt_convDen_eq_cfApproxDist_of_lt_cfLength {α : ℝ} {k : ℕ}
    (hk : (k : ℕ∞) < cfLength α) (hq : 2 ≤ convDen α (k + 1)) :
    Real.distInt ((convDen α k : ℝ) * α) = cfApproxDist α k := by
  have hle : cfApproxDist α k ≤ 1 / 2 :=
    (cfApproxDist_le_one_div_convDen_of_lt_cfLength hk).trans
      (one_div_le_one_div_of_le two_pos (by exact_mod_cast hq))
  exact PaperLib.Real.distInt_eq_abs_sub_int_of_le_half hle

/-- Unconditional upper bound `q_ℓ * ‖q_ℓ α‖ ≤ a_{ℓ+1}⁻¹` for all `(ℓ : ℕ∞) < cfLength α`. -/
theorem convDen_mul_distInt_le_inv {α : ℝ} {ℓ : ℕ} (hℓ : (ℓ : ℕ∞) < cfLength α) :
    (convDen α ℓ : ℝ) * Real.distInt ((convDen α ℓ : ℝ) * α) ≤
      (cfPartQuotNat α (ℓ + 1) : ℝ)⁻¹ := by
  have ha_pos : (0 : ℝ) < cfPartQuotNat α (ℓ + 1) := by
    exact_mod_cast one_le_cfPartQuotNat_succ_of_lt_cfLength hℓ
  have hq_pos : (0 : ℝ) < convDen α ℓ := by
    exact_mod_cast one_le_convDen_of_le_cfLength hℓ.le
  have hq1_ge : (cfPartQuotNat α (ℓ + 1) : ℝ) * (convDen α ℓ : ℝ) ≤ (convDen α (ℓ + 1) : ℝ) := by
    rw [convDen_succ_eq]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (convDenPred α ℓ)]
  calc (convDen α ℓ : ℝ) * Real.distInt ((convDen α ℓ : ℝ) * α)
      ≤ (convDen α ℓ : ℝ) * cfApproxDist α ℓ :=
        mul_le_mul_of_nonneg_left (distInt_convDen_le_cfApproxDist α ℓ) hq_pos.le
    _ ≤ (convDen α ℓ : ℝ) * (1 / (convDen α (ℓ + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left (cfApproxDist_le_one_div_convDen_of_lt_cfLength hℓ) hq_pos.le
    _ ≤ (convDen α ℓ : ℝ) * (1 / ((cfPartQuotNat α (ℓ + 1) : ℝ) * (convDen α ℓ : ℝ))) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (mul_pos ha_pos hq_pos) hq1_ge)
          hq_pos.le
    _ = (cfPartQuotNat α (ℓ + 1) : ℝ)⁻¹ := by field_simp [ha_pos.ne', hq_pos.ne']

/-- Sharp lower bound `(a_{ℓ+1} + 2)⁻¹ < q_ℓ * ‖q_ℓ α‖` for all `(ℓ : ℕ∞) < cfLength α` whenever
`ℓ ≠ 0 ∨ 2 ≤ cfPartQuotNat α 1`. -/
theorem inv_add_two_lt_convDen_mul_distInt {α : ℝ} {ℓ : ℕ} (hℓ : (ℓ : ℕ∞) < cfLength α)
    (hguard : ℓ ≠ 0 ∨ 2 ≤ cfPartQuotNat α 1) :
    ((cfPartQuotNat α (ℓ + 1) : ℝ) + 2)⁻¹ <
      (convDen α ℓ : ℝ) * Real.distInt ((convDen α ℓ : ℝ) * α) := by
  have hq2 := two_le_convDen_succ_of_lt_cfLength hℓ hguard
  rw [distInt_convDen_eq_cfApproxDist_of_lt_cfLength hℓ hq2]
  have hq_pos : (0 : ℝ) < convDen α ℓ := by
    exact_mod_cast one_le_convDen_of_le_cfLength hℓ.le
  have hq1_pos : (0 : ℝ) < convDen α (ℓ + 1) := by exact_mod_cast (by omega : 0 < convDen α (ℓ + 1))
  have hpred : (convDenPred α ℓ : ℝ) ≤ (convDen α ℓ : ℝ) := by
    exact_mod_cast convDenPred_le_convDen_of_le_cfLength hℓ.le
  have hsum_le : (convDen α (ℓ + 1) : ℝ) + (convDen α ℓ : ℝ) ≤
      ((cfPartQuotNat α (ℓ + 1) : ℝ) + 2) * (convDen α ℓ : ℝ) := by
    rw [convDen_succ_eq]; push_cast; linarith
  have ha2_pos : (0 : ℝ) < (cfPartQuotNat α (ℓ + 1) : ℝ) + 2 := by positivity
  calc ((cfPartQuotNat α (ℓ + 1) : ℝ) + 2)⁻¹
      = (convDen α ℓ : ℝ) * (1 / (((cfPartQuotNat α (ℓ + 1) : ℝ) + 2) * (convDen α ℓ : ℝ))) := by
        field_simp [ha2_pos.ne', hq_pos.ne']
    _ ≤ (convDen α ℓ : ℝ) * (1 / ((convDen α (ℓ + 1) : ℝ) + (convDen α ℓ : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (add_pos hq1_pos hq_pos) hsum_le) hq_pos.le
    _ < (convDen α ℓ : ℝ) * cfApproxDist α ℓ :=
        mul_lt_mul_of_pos_left (one_div_convDen_add_lt_cfApproxDist_of_lt_cfLength hℓ) hq_pos

/-- Key continued-fraction two-sided inequality
`(a_{ℓ+1} + 2)⁻¹ ≤ q_ℓ * ‖q_ℓ α‖ ≤ a_{ℓ+1}⁻¹` for all `(ℓ : ℕ∞) < cfLength α` whenever
`ℓ ≠ 0 ∨ 2 ≤ cfPartQuotNat α 1`. -/
theorem convDen_mul_distInt_bounds {α : ℝ} {ℓ : ℕ} (hℓ : (ℓ : ℕ∞) < cfLength α)
    (hguard : ℓ ≠ 0 ∨ 2 ≤ cfPartQuotNat α 1) :
    ((cfPartQuotNat α (ℓ + 1) : ℝ) + 2)⁻¹ ≤
        (convDen α ℓ : ℝ) * Real.distInt ((convDen α ℓ : ℝ) * α) ∧
      (convDen α ℓ : ℝ) * Real.distInt ((convDen α ℓ : ℝ) * α) ≤
        (cfPartQuotNat α (ℓ + 1) : ℝ)⁻¹ :=
  ⟨(inv_add_two_lt_convDen_mul_distInt hℓ hguard).le, convDen_mul_distInt_le_inv hℓ⟩

end UnifiedContinuedFractions

/-! ### Centered Fractional-Part Circle-Rotation Birkhoff Sums -/

section BirkhoffSum

/-- The centered fractional-part circle-rotation Birkhoff sum
`S_N(α) = ∑_{n=1}^N ({n α} - 1 / 2)`. -/
noncomputable def fractCenteredBirkhoffSum (α : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (Int.fract ((n : ℝ) * α) - 1 / 2)

/-- Definitional formula for `fractCenteredBirkhoffSum α N`. -/
theorem fractCenteredBirkhoffSum_def (α : ℝ) (N : ℕ) :
    fractCenteredBirkhoffSum α N = ∑ n ∈ Finset.Icc 1 N, (Int.fract ((n : ℝ) * α) - 1 / 2) :=
  rfl

/-- At `N = 0`, `fractCenteredBirkhoffSum α 0 = 0`. -/
@[simp, grind =]
theorem fractCenteredBirkhoffSum_zero (α : ℝ) : fractCenteredBirkhoffSum α 0 = 0 := by
  simp [fractCenteredBirkhoffSum_def]

/-- One-step recurrence for `fractCenteredBirkhoffSum α (N + 1)`. -/
theorem fractCenteredBirkhoffSum_succ (α : ℝ) (N : ℕ) :
    fractCenteredBirkhoffSum α (N + 1) =
      fractCenteredBirkhoffSum α N + (Int.fract (((N + 1 : ℕ) : ℝ) * α) - 1 / 2) := by
  rw [fractCenteredBirkhoffSum_def, fractCenteredBirkhoffSum_def,
    Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N))]

/-- At `N = 1`, `fractCenteredBirkhoffSum α 1 = Int.fract α - 1 / 2`. -/
@[simp, grind =]
theorem fractCenteredBirkhoffSum_one (α : ℝ) :
    fractCenteredBirkhoffSum α 1 = Int.fract α - 1 / 2 := by
  simp [fractCenteredBirkhoffSum_succ]

/-- Bridge to Mathlib's `birkhoffSum`: `fractCenteredBirkhoffSum α N` is the `N`-step Birkhoff
sum of `x ↦ Int.fract x - 1 / 2` along the rotation `x ↦ x + α` starting at `α`. -/
theorem fractCenteredBirkhoffSum_eq_birkhoffSum (α : ℝ) (N : ℕ) :
    fractCenteredBirkhoffSum α N =
      birkhoffSum (· + α) (fun x ↦ Int.fract x - 1 / 2) N α := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [fractCenteredBirkhoffSum_succ, ih, birkhoffSum_succ]
    congr 2
    have hiter : ∀ k : ℕ, (· + α)^[k] α = ((k + 1 : ℕ) : ℝ) * α := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Function.iterate_succ_apply', ihk]
        push_cast; ring
    rw [hiter N]

/-- Integer translation invariance `S_N(α + m) = S_N(α)` for every `m : ℤ`. -/
theorem fractCenteredBirkhoffSum_add_int (α : ℝ) (m : ℤ) (N : ℕ) :
    fractCenteredBirkhoffSum (α + (m : ℝ)) N = fractCenteredBirkhoffSum α N := by
  simp only [fractCenteredBirkhoffSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_add, show (n : ℝ) * (m : ℝ) = ((n * m : ℤ) : ℝ) by push_cast; rfl, Int.fract_add_intCast]

/-- `1`-periodicity `S_N(α + 1) = S_N(α)`. -/
@[simp, grind =]
theorem fractCenteredBirkhoffSum_add_one (α : ℝ) (N : ℕ) :
    fractCenteredBirkhoffSum (α + 1) N = fractCenteredBirkhoffSum α N := by
  simpa using fractCenteredBirkhoffSum_add_int α 1 N

/-- `S_N(Int.fract α) = S_N(α)`. -/
theorem fractCenteredBirkhoffSum_fract (α : ℝ) (N : ℕ) :
    fractCenteredBirkhoffSum (Int.fract α) N = fractCenteredBirkhoffSum α N := by
  have h := fractCenteredBirkhoffSum_add_int α (-⌊α⌋) N
  rw [Int.cast_neg, ← sub_eq_add_neg, ← Int.fract] at h
  exact h

/-- Oddness `S_N(-α) = -S_N(α)` under the exact non-integer guard
`∀ n ∈ Icc 1 N, Int.fract (n * α) ≠ 0`. -/
theorem fractCenteredBirkhoffSum_neg {α : ℝ} {N : ℕ}
    (h : ∀ n ∈ Finset.Icc 1 N, Int.fract ((n : ℝ) * α) ≠ 0) :
    fractCenteredBirkhoffSum (-α) N = -fractCenteredBirkhoffSum α N := by
  simp only [fractCenteredBirkhoffSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [mul_neg, Int.fract_neg (h n hn)]
  ring

/-- Oddness `S_N(-α) = -S_N(α)` for every irrational `α : ℝ` and every `N : ℕ`. -/
theorem fractCenteredBirkhoffSum_neg_of_irrational {α : ℝ} (hα : Irrational α) (N : ℕ) :
    fractCenteredBirkhoffSum (-α) N = -fractCenteredBirkhoffSum α N :=
  fractCenteredBirkhoffSum_neg fun _ hn h0 ↦
    let ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp h0
    (hα.natCast_mul (by have := (Finset.mem_Icc.mp hn).1; omega)).ne_int m hm.symm

/-- Oddness `S_N(-r) = -S_N(r)` for every rational `r : ℚ` and every `0 ≤ N < r.den`. -/
theorem fractCenteredBirkhoffSum_neg_of_ratCast_lt {r : ℚ} {N : ℕ} (hN : N < r.den) :
    fractCenteredBirkhoffSum (-(r : ℝ)) N = -fractCenteredBirkhoffSum (r : ℝ) N := by
  refine fractCenteredBirkhoffSum_neg fun n hn h0 ↦ ?_
  obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp h0
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn2 : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den r).symm
  have hmul : (n : ℝ) * ((r.num : ℝ) / (r.den : ℝ)) = (m : ℝ) := by
    rw [← hr_eq, hm]
  have hcross_real : (n : ℝ) * (r.num : ℝ) = (m : ℝ) * (r.den : ℝ) := by
    field_simp [(Nat.cast_pos.mpr r.pos).ne'] at hmul
    linarith
  have hcross : (n : ℤ) * r.num = m * (r.den : ℤ) := by exact_mod_cast hcross_real
  have hcop : IsCoprime (r.den : ℤ) r.num := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact r.reduced.symm
  have hdvd : (r.den : ℤ) ∣ (n : ℤ) := hcop.dvd_of_dvd_mul_right ⟨m, by linarith⟩
  have hle : r.den ≤ n := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp hdvd)
  omega

/-- Sharpness counterexample for oddness at `α = 0, N = 1`: `S_1(0) = -1 / 2`. -/
theorem fractCenteredBirkhoffSum_zero_one : fractCenteredBirkhoffSum 0 1 = -(1 / 2) := by
  norm_num [fractCenteredBirkhoffSum_one]

/-- Sharpness counterexample for oddness at `α = 0, N = 1`: `S_1(-0) ≠ -S_1(0)`. -/
theorem not_fractCenteredBirkhoffSum_neg_zero :
    fractCenteredBirkhoffSum (-(0 : ℝ)) 1 ≠ -fractCenteredBirkhoffSum 0 1 := by
  norm_num [fractCenteredBirkhoffSum_one]

end BirkhoffSum

/-! ### Multi-Digit Ostrowski Numeration -/

section OstrowskiMultiDigit

/-- Top-down greedy Ostrowski digit extraction of `N` using continuant denominators
`q_0(α), …, q_{K-1}(α)`. -/
noncomputable def ostrowskiDigitAux (α : ℝ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | K + 1, N, ℓ =>
    if ℓ = K then N / convDen α K
    else ostrowskiDigitAux α K (N % convDen α K) ℓ

/-- Definitional formula for `ostrowskiDigitAux`. -/
theorem ostrowskiDigitAux_def (α : ℝ) (K N ℓ : ℕ) :
    ostrowskiDigitAux α K N ℓ =
      match K with
      | 0 => 0
      | k + 1 =>
        if ℓ = k then N / convDen α k else ostrowskiDigitAux α k (N % convDen α k) ℓ := by
  cases K <;> rfl

/-- Base case `K = 0` of `ostrowskiDigitAux`. -/
@[simp, grind =]
theorem ostrowskiDigitAux_zero (α : ℝ) (N ℓ : ℕ) : ostrowskiDigitAux α 0 N ℓ = 0 := rfl

/-- Recursive step `K + 1` of `ostrowskiDigitAux`. -/
@[simp, grind =]
theorem ostrowskiDigitAux_succ (α : ℝ) (K N ℓ : ℕ) :
    ostrowskiDigitAux α (K + 1) N ℓ =
      if ℓ = K then N / convDen α K else ostrowskiDigitAux α K (N % convDen α K) ℓ := rfl

/-- `ostrowskiDigitAux α K N ℓ = 0` for all `ℓ ≥ K`. -/
theorem ostrowskiDigitAux_eq_zero_of_ge (α : ℝ) (K N ℓ : ℕ) (hℓ : K ≤ ℓ) :
    ostrowskiDigitAux α K N ℓ = 0 := by
  induction K generalizing N with
  | zero => rfl
  | succ K ih =>
    rw [ostrowskiDigitAux_succ]
    split_ifs with h
    · omega
    · exact ih (N % convDen α K) (by omega)

/-- `ostrowskiDigitAux α K 0 ℓ = 0` for all `K, ℓ : ℕ`. -/
@[simp, grind =]
theorem ostrowskiDigitAux_zero_arg (α : ℝ) (K ℓ : ℕ) : ostrowskiDigitAux α K 0 ℓ = 0 := by
  induction K with
  | zero => rfl
  | succ K ih => simp [ostrowskiDigitAux_succ, ih]

private lemma ostrowskiDigitAux_eq_of_le {α : ℝ} {K K' N : ℕ} (hKK' : K ≤ K')
    (hK' : (K' : ℕ∞) ≤ cfLength α) (hN : N < convDen α K) (ℓ : ℕ) :
    ostrowskiDigitAux α K' N ℓ = ostrowskiDigitAux α K N ℓ := by
  induction hKK' with
  | refl => rfl
  | @step M hKM ih =>
    have hKM' : K ≤ M := hKM
    have hM : (M : ℕ∞) ≤ cfLength α :=
      le_trans (Nat.cast_le.mpr (Nat.le_succ M)) hK'
    have hNM : N < convDen α M := lt_of_lt_of_le hN (convDen_mono_of_le_cfLength hKM' hM)
    rw [ostrowskiDigitAux_succ]
    split_ifs with hℓ
    · rw [Nat.div_eq_of_lt hNM, ostrowskiDigitAux_eq_zero_of_ge α K N ℓ (by omega)]
    · rw [Nat.mod_eq_of_lt hNM]; exact ih hM

/-- The canonical `ℓ`-th Ostrowski digit `b_ℓ(N)` of `N : ℕ` with respect to `α : ℝ`. -/
noncomputable def ostrowskiDigit (α : ℝ) (N ℓ : ℕ) : ℕ :=
  by classical
    exact if h : ∃ K : ℕ, (K : ℕ∞) ≤ cfLength α ∧ N < convDen α K then
      ostrowskiDigitAux α (Nat.find h) N ℓ
    else 0

/-- Definitional formula for `ostrowskiDigit`. -/
theorem ostrowskiDigit_def (α : ℝ) (N ℓ : ℕ) :
    ostrowskiDigit α N ℓ =
      (by classical
        exact if h : ∃ K : ℕ, (K : ℕ∞) ≤ cfLength α ∧ N < convDen α K then
          ostrowskiDigitAux α (Nat.find h) N ℓ
        else 0) :=
  rfl

/-- For any `(K : ℕ∞) ≤ cfLength α` and `N < convDen α K`, `ostrowskiDigit α N` coincides with
the top-down greedy extraction `ostrowskiDigitAux α K N`. -/
theorem ostrowskiDigit_eq_aux {α : ℝ} {K N : ℕ} (hK : (K : ℕ∞) ≤ cfLength α)
    (hN : N < convDen α K) (ℓ : ℕ) :
    ostrowskiDigit α N ℓ = ostrowskiDigitAux α K N ℓ := by
  classical
  have hex : ∃ M : ℕ, (M : ℕ∞) ≤ cfLength α ∧ N < convDen α M := ⟨K, hK, hN⟩
  rw [ostrowskiDigit_def, dite_eq_left]
  exact (ostrowskiDigitAux_eq_of_le (Nat.find_min' hex ⟨hK, hN⟩) hK (Nat.find_spec hex).2 ℓ).symm

/-- Every Ostrowski digit of `0` is `0`. -/
@[simp, grind =]
theorem ostrowskiDigit_zero (α : ℝ) (ℓ : ℕ) : ostrowskiDigit α 0 ℓ = 0 := by
  rw [ostrowskiDigit_eq_aux (K := 0) (by simp) (by simp), ostrowskiDigitAux_zero]

/-- If `(K : ℕ∞) ≤ cfLength α` and `N < convDen α K`, then `ostrowskiDigit α N ℓ = 0` for all
`ℓ ≥ K`. -/
theorem ostrowskiDigit_eq_zero_of_ge {α : ℝ} {K N ℓ : ℕ} (hK : (K : ℕ∞) ≤ cfLength α)
    (hN : N < convDen α K) (hℓ : K ≤ ℓ) : ostrowskiDigit α N ℓ = 0 := by
  rw [ostrowskiDigit_eq_aux hK hN, ostrowskiDigitAux_eq_zero_of_ge α K N ℓ hℓ]

/-- Admissibility of a digit sequence `b : ℕ → ℕ` up to length `K` with respect to `α : ℝ`:
`0 ≤ b 0 < a₁` (when `0 < K`), `b ℓ ≤ a_{ℓ+1}` for `ℓ < K`, and `b (ℓ + 1) = a_{ℓ+2} → b ℓ = 0`
for `ℓ + 1 < K`. -/
def IsOstrowskiAdmissible (α : ℝ) (K : ℕ) (b : ℕ → ℕ) : Prop :=
  (0 < K → b 0 < cfPartQuotNat α 1) ∧
    (∀ ℓ < K, b ℓ ≤ cfPartQuotNat α (ℓ + 1)) ∧
    (∀ ℓ, ℓ + 1 < K → b (ℓ + 1) = cfPartQuotNat α (ℓ + 2) → b ℓ = 0)

/-- Definitional equality for `IsOstrowskiAdmissible`. -/
theorem isOstrowskiAdmissible_def (α : ℝ) (K : ℕ) (b : ℕ → ℕ) :
    IsOstrowskiAdmissible α K b =
      ((0 < K → b 0 < cfPartQuotNat α 1) ∧
        (∀ ℓ < K, b ℓ ≤ cfPartQuotNat α (ℓ + 1)) ∧
        (∀ ℓ, ℓ + 1 < K → b (ℓ + 1) = cfPartQuotNat α (ℓ + 2) → b ℓ = 0)) :=
  rfl

/-- Characterization of `IsOstrowskiAdmissible`. -/
@[simp, grind =]
theorem isOstrowskiAdmissible_iff {α : ℝ} {K : ℕ} {b : ℕ → ℕ} :
    IsOstrowskiAdmissible α K b ↔
      (0 < K → b 0 < cfPartQuotNat α 1) ∧
        (∀ ℓ < K, b ℓ ≤ cfPartQuotNat α (ℓ + 1)) ∧
        (∀ ℓ, ℓ + 1 < K → b (ℓ + 1) = cfPartQuotNat α (ℓ + 2) → b ℓ = 0) :=
  Iff.rfl

/-- Restriction of admissibility to a shorter prefix `k ≤ K`. -/
theorem IsOstrowskiAdmissible.mono {α : ℝ} {k K : ℕ} {b : ℕ → ℕ}
    (hb : IsOstrowskiAdmissible α K b) (hk : k ≤ K) : IsOstrowskiAdmissible α k b :=
  ⟨fun h0 ↦ hb.1 (lt_of_lt_of_le h0 hk), fun ℓ hℓ ↦ hb.2.1 ℓ (lt_of_lt_of_le hℓ hk),
    fun ℓ hℓ ↦ hb.2.2 ℓ (lt_of_lt_of_le hℓ hk)⟩

/-- Prefix-sum bound: for any Ostrowski-admissible digit sequence `b` of length `K` and any
`k ≤ K`, `∑ j ∈ range k, b j * q_j < q_k`. -/
theorem sum_mul_convDen_lt_of_isOstrowskiAdmissible {α : ℝ} {K : ℕ} {b : ℕ → ℕ}
    (hb : IsOstrowskiAdmissible α K b) {k : ℕ} (hk : k ≤ K) :
    ∑ j ∈ Finset.range k, b j * convDen α j < convDen α k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simpa [convDen_zero, convDen_one] using hb.1 (by omega)
    · rw [Finset.sum_range_succ, convDen_add_two]
      have hle := hb.2.1 (k + 1) (by omega)
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hprev := ih (k + 1) (by omega) (by omega)
        have hmul : (b (k + 1) + 1) * convDen α (k + 1) ≤
            cfPartQuotNat α (k + 2) * convDen α (k + 1) :=
          Nat.mul_le_mul_right _ (Nat.add_one_le_of_lt hlt)
        have h1 : b (k + 1) * convDen α (k + 1) + convDen α (k + 1) =
            (b (k + 1) + 1) * convDen α (k + 1) := by ring
        omega
      · have hb0 : b k = 0 := hb.2.2 k (by omega) heq
        have hprev := ih k (by omega) (by omega)
        rw [Finset.sum_range_succ, hb0, zero_mul, add_zero]
        rw [show k + 1 + 1 = k + 2 by rfl] at heq
        rw [heq]; omega

private lemma ostrowskiDigitAux_spec {α : ℝ} :
    ∀ {K N : ℕ}, (K : ℕ∞) ≤ cfLength α → N < convDen α K →
      IsOstrowskiAdmissible α K (ostrowskiDigitAux α K N) ∧
        ∑ ℓ ∈ Finset.range K, ostrowskiDigitAux α K N ℓ * convDen α ℓ = N
  | 0, N, _, hN => by
    have h0 : N = 0 := by simpa [convDen_zero] using hN
    subst h0; exact ⟨⟨by omega, by omega, by omega⟩, by simp⟩
  | K + 1, N, hK, hN => by
    have hK_lt : (K : ℕ∞) < cfLength α :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self K)) hK
    have hqK_pos : 0 < convDen α K := one_le_convDen_of_le_cfLength hK_lt.le
    have hr_lt : N % convDen α K < convDen α K := Nat.mod_lt N hqK_pos
    have hdm := Nat.div_add_mod N (convDen α K)
    obtain ⟨hadm_r, hsum_r⟩ := ostrowskiDigitAux_spec hK_lt.le hr_lt
    have hsum : ∑ ℓ ∈ Finset.range (K + 1), ostrowskiDigitAux α (K + 1) N ℓ * convDen α ℓ = N := by
      rw [Finset.sum_range_succ, ostrowskiDigitAux_succ]
      simp only [↓reduceIte]
      have hcongr : ∑ ℓ ∈ Finset.range K, ostrowskiDigitAux α (K + 1) N ℓ * convDen α ℓ =
          ∑ ℓ ∈ Finset.range K, ostrowskiDigitAux α K (N % convDen α K) ℓ * convDen α ℓ :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ by
          rw [ostrowskiDigitAux_succ]
          split_ifs <;> [exact absurd ‹_› (Finset.mem_range.mp hℓ).ne; rfl]
      rw [hcongr, hsum_r, mul_comm (N / convDen α K)]; omega
    have hd_le : N / convDen α K ≤ cfPartQuotNat α (K + 1) := by
      rw [convDen_succ_eq] at hN
      have hpred := convDenPred_le_convDen_of_le_cfLength hK_lt.le
      have hmul : (cfPartQuotNat α (K + 1) + 1) * convDen α K =
          cfPartQuotNat α (K + 1) * convDen α K + convDen α K := by ring
      have hdiv_lt := Nat.div_lt_of_lt_mul (show N < convDen α K * (cfPartQuotNat α (K + 1) + 1) by
        rw [mul_comm]; omega)
      omega
    refine ⟨⟨?_, ?_, ?_⟩, hsum⟩
    · intro _
      cases K with
      | zero =>
        rw [ostrowskiDigitAux_succ]; simp only [↓reduceIte, convDen_zero, Nat.div_one]
        simpa [convDen_one] using hN
      | succ M =>
        simpa [ostrowskiDigitAux_succ] using hadm_r.1 (Nat.succ_pos M)
    · intro ℓ hℓ
      rw [ostrowskiDigitAux_succ]; split_ifs with heq
      · subst heq; exact hd_le
      · exact hadm_r.2.1 ℓ (by omega)
    · intro ℓ hℓ heq
      rw [ostrowskiDigitAux_succ] at heq ⊢
      split_ifs at heq with hℓK <;> split_ifs with h0
      · omega
      · subst hℓK
        have hN' := hN
        rw [convDen_add_two] at hN'
        have hr_lt_pred : N % convDen α (ℓ + 1) < convDen α ℓ := by
          rw [heq] at hdm
          have : cfPartQuotNat α (ℓ + 2) * convDen α (ℓ + 1) =
              convDen α (ℓ + 1) * cfPartQuotNat α (ℓ + 2) := mul_comm _ _
          omega
        rw [ostrowskiDigitAux_succ]; simp only [↓reduceIte]
        exact Nat.div_eq_of_lt hr_lt_pred
      · omega
      · exact hadm_r.2.2 ℓ (by omega) heq

/-- For `(K : ℕ∞) ≤ cfLength α` and `N < convDen α K`, `ostrowskiDigit α N` is
Ostrowski-admissible of length `K`. -/
theorem isOstrowskiAdmissible_ostrowskiDigit {α : ℝ} {K N : ℕ} (hK : (K : ℕ∞) ≤ cfLength α)
    (hN : N < convDen α K) : IsOstrowskiAdmissible α K (ostrowskiDigit α N) := by
  have hspec := (ostrowskiDigitAux_spec hK hN).1
  refine ⟨fun h0 ↦ ?_, fun ℓ hℓ ↦ ?_, fun ℓ hℓ heq ↦ ?_⟩
  · rw [ostrowskiDigit_eq_aux hK hN]; exact hspec.1 h0
  · rw [ostrowskiDigit_eq_aux hK hN]; exact hspec.2.1 ℓ hℓ
  · rw [ostrowskiDigit_eq_aux hK hN] at heq ⊢; exact hspec.2.2 ℓ hℓ heq

/-- Reconstruction: for `(K : ℕ∞) ≤ cfLength α` and `N < convDen α K`,
`∑ ℓ ∈ range K, b_ℓ(N) * q_ℓ = N`. -/
theorem sum_ostrowskiDigit_mul_convDen_eq {α : ℝ} {K N : ℕ} (hK : (K : ℕ∞) ≤ cfLength α)
    (hN : N < convDen α K) :
    ∑ ℓ ∈ Finset.range K, ostrowskiDigit α N ℓ * convDen α ℓ = N := by
  have hcongr : ∑ ℓ ∈ Finset.range K, ostrowskiDigit α N ℓ * convDen α ℓ =
      ∑ ℓ ∈ Finset.range K, ostrowskiDigitAux α K N ℓ * convDen α ℓ :=
    Finset.sum_congr rfl fun ℓ _ ↦ by rw [ostrowskiDigit_eq_aux hK hN]
  rw [hcongr]
  exact (ostrowskiDigitAux_spec hK hN).2

/-- Prefix-sum bound for `ostrowskiDigit α N`: for `(K : ℕ∞) ≤ cfLength α`, `N < convDen α K`,
and `k ≤ K`, `∑ j ∈ range k, b_j(N) * q_j < q_k`. -/
theorem sum_ostrowskiDigit_mul_convDen_lt {α : ℝ} {K N k : ℕ} (hK : (K : ℕ∞) ≤ cfLength α)
    (hN : N < convDen α K) (hk : k ≤ K) :
    ∑ j ∈ Finset.range k, ostrowskiDigit α N j * convDen α j < convDen α k :=
  sum_mul_convDen_lt_of_isOstrowskiAdmissible (isOstrowskiAdmissible_ostrowskiDigit hK hN) hk

/-- Uniqueness of multi-digit Ostrowski expansions: any admissible sequence `b` of length `K`
representing `N = ∑ ℓ < K, b ℓ * q_ℓ` agrees with `ostrowskiDigit α N` on `0, …, K - 1`. -/
theorem ostrowskiDigit_unique {α : ℝ} {K N : ℕ} {b : ℕ → ℕ} (hK : (K : ℕ∞) ≤ cfLength α)
    (hb : IsOstrowskiAdmissible α K b) (hsum : ∑ ℓ ∈ Finset.range K, b ℓ * convDen α ℓ = N) :
    ∀ ℓ < K, b ℓ = ostrowskiDigit α N ℓ := by
  have hN : N < convDen α K := hsum ▸ sum_mul_convDen_lt_of_isOstrowskiAdmissible hb le_rfl
  intro ℓ hℓ
  rw [ostrowskiDigit_eq_aux hK hN]
  induction K generalizing N with
  | zero => omega
  | succ K ih =>
    have hK' : (K : ℕ∞) ≤ cfLength α :=
      le_trans (Nat.cast_le.mpr (Nat.le_succ K)) hK
    have hbK : IsOstrowskiAdmissible α K b := hb.mono (Nat.le_succ K)
    set M := ∑ j ∈ Finset.range K, b j * convDen α j
    have hM_lt : M < convDen α K := sum_mul_convDen_lt_of_isOstrowskiAdmissible hbK le_rfl
    have hqK_pos : 0 < convDen α K := one_le_convDen_of_le_cfLength hK'
    have hN_eq : M + convDen α K * b K = N := by
      rw [Finset.sum_range_succ, mul_comm (b K)] at hsum; exact hsum
    rw [ostrowskiDigitAux_succ]
    split_ifs with heq
    · subst heq
      rw [← hN_eq, Nat.add_mul_div_left _ _ hqK_pos, Nat.div_eq_of_lt hM_lt, zero_add]
    · have hmod : N % convDen α K = M := by
        rw [← hN_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM_lt]
      rw [hmod]; exact ih hK' hbK rfl hM_lt (by omega)

/-- Canonical bijection between `Fin (convDen α K)` and Ostrowski-admissible digit sequences of
length `K` (vanishing at `ℓ ≥ K`), valid for any `α : ℝ` and `(K : ℕ∞) ≤ cfLength α`. -/
noncomputable def ostrowskiEquiv {α : ℝ} {K : ℕ} (hK : (K : ℕ∞) ≤ cfLength α) :
    Fin (convDen α K) ≃ { b : ℕ → ℕ // IsOstrowskiAdmissible α K b ∧ ∀ ℓ, K ≤ ℓ → b ℓ = 0 } where
  toFun n := ⟨ostrowskiDigit α n.val, isOstrowskiAdmissible_ostrowskiDigit hK n.isLt,
    fun _ hℓ ↦ ostrowskiDigit_eq_zero_of_ge hK n.isLt hℓ⟩
  invFun b := ⟨∑ ℓ ∈ Finset.range K, b.val ℓ * convDen α ℓ,
    sum_mul_convDen_lt_of_isOstrowskiAdmissible b.property.1 le_rfl⟩
  left_inv n := Fin.ext (sum_ostrowskiDigit_mul_convDen_eq hK n.isLt)
  right_inv b := by
    apply Subtype.ext; funext ℓ
    by_cases hℓ : ℓ < K
    · exact (ostrowskiDigit_unique hK b.property.1 rfl ℓ hℓ).symm
    · have hge : K ≤ ℓ := Nat.le_of_not_lt hℓ
      change ostrowskiDigit α (∑ j ∈ Finset.range K, b.val j * convDen α j) ℓ = b.val ℓ
      rw [ostrowskiDigit_eq_zero_of_ge hK
        (sum_mul_convDen_lt_of_isOstrowskiAdmissible b.property.1 le_rfl) hge, b.property.2 ℓ hge]

/-- Forward evaluation of `ostrowskiEquiv`. -/
@[simp, grind =]
theorem ostrowskiEquiv_apply {α : ℝ} {K : ℕ} (hK : (K : ℕ∞) ≤ cfLength α)
    (n : Fin (convDen α K)) : (ostrowskiEquiv hK n).val = ostrowskiDigit α n.val := rfl

/-- Inverse evaluation of `ostrowskiEquiv`. -/
@[simp, grind =]
theorem ostrowskiEquiv_symm_apply {α : ℝ} {K : ℕ} (hK : (K : ℕ∞) ≤ cfLength α)
    (b : { b : ℕ → ℕ // IsOstrowskiAdmissible α K b ∧ ∀ ℓ, K ≤ ℓ → b ℓ = 0 }) :
    ((ostrowskiEquiv hK).symm b).val = ∑ ℓ ∈ Finset.range K, b.val ℓ * convDen α ℓ := rfl

end OstrowskiMultiDigit

/-! ### Ostrowski's Explicit Formula for Circle Rotation Birkhoff Sums -/

section OstrowskiBirkhoffFormula

private lemma sum_range_natCast (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

private lemma sum_zmod_val (m : ℕ) :
    ∑ x : ZMod (m + 1), (x.val : ℝ) = ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 := by
  change ∑ x : Fin (m + 1), (x.val : ℝ) = _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℝ)) (m + 1), sum_range_natCast]

private lemma sum_zmod_val_pos (m : ℕ) :
    ∑ x : ZMod (m + 1), (if x.val = 0 then ((m + 1 : ℕ) : ℝ) else (x.val : ℝ)) =
      ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) / 2 := by
  have hpt : ∀ x : ZMod (m + 1),
      (if x.val = 0 then ((m + 1 : ℕ) : ℝ) else (x.val : ℝ)) =
        (x.val : ℝ) + if x = 0 then ((m + 1 : ℕ) : ℝ) else 0 := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp
    · have hv : x.val ≠ 0 := fun h0 ↦ hx ((ZMod.val_eq_zero x).mp h0)
      simp [hx, hv]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [reduceIte, sum_zmod_val]
  ring

private lemma sum_range_eq_sum_zmod (m : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range (m + 1), g i = ∑ x : ZMod (m + 1), g x.val := by
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

private lemma fractCenteredBirkhoffSum_add_sub (α : ℝ) (M L : ℕ) :
    fractCenteredBirkhoffSum α (M + L) - fractCenteredBirkhoffSum α M =
      ∑ i ∈ Finset.range L, (Int.fract (((M + 1 + i : ℕ) : ℝ) * α) - 1 / 2) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show M + (L + 1) = (M + L) + 1 by omega, fractCenteredBirkhoffSum_succ,
      Finset.sum_range_succ, ← ih, show M + L + 1 = M + 1 + L by omega]
    ring

private lemma fractCenteredBirkhoffSum_add_convDen_sub {α : ℝ} {k M : ℕ}
    (hk : (k : ℕ∞) < cfLength α) (hM : M + convDen α k < convDen α (k + 1)) :
    fractCenteredBirkhoffSum α (M + convDen α k) - fractCenteredBirkhoffSum α M =
      (-1 : ℝ) ^ (k + 1) *
        ((1 - (convDen α k : ℝ) * cfApproxDist α k) / 2 -
          cfApproxDist α k * (M : ℝ) - cfApproxDist α k / 2) := by
  have hq_pos : 0 < convDen α k := one_le_convDen_of_le_cfLength hk.le
  obtain ⟨m, hqm⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
  have hq_real_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hD_pos : 0 < cfApproxDist α k := cfApproxDist_pos_of_lt_cfLength hk
  have hD_le : cfApproxDist α k ≤ 1 / (convDen α (k + 1) : ℝ) :=
    cfApproxDist_le_one_div_convDen_of_lt_cfLength hk
  have herr : ((m + 1 : ℕ) : ℝ) * α - (convNum α k : ℝ) = (-1 : ℝ) ^ k * cfApproxDist α k := by
    have hs := cfApproxDist_eq_neg_one_pow_mul_of_le_cfLength hk.le
    rw [hqm] at hs
    have hmul := congrArg ((-1 : ℝ) ^ k * ·) hs
    rw [← mul_assoc, ← mul_pow] at hmul
    norm_num at hmul
    exact_mod_cast hmul.symm
  obtain ⟨u, v, huv⟩ := isCoprime_convNum_convDen_of_le_cfLength α k
  rw [hqm] at huv
  have hpu : ((convNum α k : ℤ) : ZMod (m + 1)) * (u : ZMod (m + 1)) = 1 := by
    have h1 := congrArg (Int.cast : ℤ → ZMod (m + 1)) huv
    push_cast at h1
    simpa [mul_comm, ZMod.natCast_self] using h1
  let up : (ZMod (m + 1))ˣ := ⟨(convNum α k : ZMod (m + 1)), (u : ZMod (m + 1)), hpu,
    by rw [mul_comm]; exact hpu⟩
  let e : ZMod (m + 1) ≃ ZMod (m + 1) :=
    (Equiv.addLeft ((M + 1 : ℕ) : ZMod (m + 1))).trans (Units.mulRight up)
  have hsum_lin : ∑ i ∈ Finset.range (m + 1), (((M + 1 + i : ℕ) : ℝ)) =
      ((m + 1 : ℕ) : ℝ) * (M : ℝ) + ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) / 2 := by
    have hrew : ∀ i : ℕ, (((M + 1 + i : ℕ) : ℝ)) = ((M : ℝ) + 1) + (i : ℝ) := fun i ↦ by
      push_cast; ring
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sum_range_natCast]
    ring
  have hdecomp : ∀ x : ZMod (m + 1),
      ∃ c : ℤ, ((M + 1 + x.val : ℕ) : ℝ) * α =
        (c : ℝ) + ((e x).val : ℝ) / ((m + 1 : ℕ) : ℝ) +
          (-1 : ℝ) ^ k * (((M + 1 + x.val : ℕ) : ℝ) * cfApproxDist α k / ((m + 1 : ℕ) : ℝ)) := by
    intro x
    have hx_eq : (((e x).val : ℕ) : ZMod (m + 1)) =
        (((M + 1 + x.val : ℕ) : ℤ) * convNum α k : ZMod (m + 1)) := by
      rw [ZMod.natCast_zmod_val (e x)]
      have hx : ((x.val : ℕ) : ZMod (m + 1)) = x := ZMod.natCast_zmod_val x
      simp only [e, Equiv.trans_apply, Equiv.coe_addLeft, Units.mulRight_apply, up,
        Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one, hx]
    have hdvd : ((m + 1 : ℕ) : ℤ) ∣
        (((M + 1 + x.val : ℕ) : ℤ) * convNum α k - ((e x).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [← Int.cast_natCast (e x).val] at hx_eq
      exact sub_eq_zero.mpr (by simpa using hx_eq.symm)
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, ?_⟩
    have hc_real : (((M + 1 + x.val : ℕ) : ℝ) * (convNum α k : ℝ)) =
        (c : ℝ) * ((m + 1 : ℕ) : ℝ) + ((e x).val : ℝ) := by
      exact_mod_cast (by linarith : ((M + 1 + x.val : ℕ) : ℤ) * convNum α k =
        c * ((m + 1 : ℕ) : ℤ) + ((e x).val : ℤ))
    have hα_eq : α = (convNum α k : ℝ) / ((m + 1 : ℕ) : ℝ) +
        (-1 : ℝ) ^ k * cfApproxDist α k / ((m + 1 : ℕ) : ℝ) := by
      field_simp [hq_real_pos.ne']; linarith [herr]
    calc ((M + 1 + x.val : ℕ) : ℝ) * α
        = ((M + 1 + x.val : ℕ) : ℝ) * ((convNum α k : ℝ) / ((m + 1 : ℕ) : ℝ) +
            (-1 : ℝ) ^ k * cfApproxDist α k / ((m + 1 : ℕ) : ℝ)) := congrArg (_ * ·) hα_eq
      _ = ((c : ℝ) * ((m + 1 : ℕ) : ℝ) + ((e x).val : ℝ)) / ((m + 1 : ℕ) : ℝ) +
            (-1 : ℝ) ^ k * (((M + 1 + x.val : ℕ) : ℝ) * cfApproxDist α k / ((m + 1 : ℕ) : ℝ)) := by
          rw [← hc_real]; ring
      _ = (c : ℝ) + ((e x).val : ℝ) / ((m + 1 : ℕ) : ℝ) +
            (-1 : ℝ) ^ k * (((M + 1 + x.val : ℕ) : ℝ) * cfApproxDist α k / ((m + 1 : ℕ) : ℝ)) := by
          rw [add_div, mul_div_cancel_right₀ _ hq_real_pos.ne']
  have hsmall : ∀ x : ZMod (m + 1),
      0 < ((M + 1 + x.val : ℕ) : ℝ) * cfApproxDist α k / ((m + 1 : ℕ) : ℝ) ∧
        ((M + 1 + x.val : ℕ) : ℝ) * cfApproxDist α k / ((m + 1 : ℕ) : ℝ) <
          1 / ((m + 1 : ℕ) : ℝ) := fun x ↦ by
    have hn_pos : (0 : ℝ) < ((M + 1 + x.val : ℕ) : ℝ) := by positivity
    have hx_lt : x.val < m + 1 := x.val_lt
    have hn_lt : ((M + 1 + x.val : ℕ) : ℝ) < (convDen α (k + 1) : ℝ) := by
      exact_mod_cast (by omega : M + 1 + x.val < convDen α (k + 1))
    have hq1_pos : (0 : ℝ) < convDen α (k + 1) := by
      exact_mod_cast (by omega : 0 < convDen α (k + 1))
    have hprod_lt : ((M + 1 + x.val : ℕ) : ℝ) * cfApproxDist α k < 1 :=
      (mul_le_mul_of_nonneg_left hD_le hn_pos.le).trans_lt
        ((mul_lt_mul_of_pos_right hn_lt (one_div_pos.mpr hq1_pos)).trans_eq
          (mul_one_div_cancel hq1_pos.ne'))
    exact ⟨div_pos (mul_pos hn_pos hD_pos) hq_real_pos,
      div_lt_div_of_pos_right hprod_lt hq_real_pos⟩
  have hsum_n : ∑ x : ZMod (m + 1), (((M + 1 + x.val : ℕ) : ℝ) * cfApproxDist α k) =
      (((m + 1 : ℕ) : ℝ) * (M : ℝ) + ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) / 2) *
        cfApproxDist α k := by
    rw [← Finset.sum_mul, ← sum_range_eq_sum_zmod m (fun i ↦ ((M + 1 + i : ℕ) : ℝ)), hsum_lin]
  rw [fractCenteredBirkhoffSum_add_sub, hqm, sum_range_eq_sum_zmod]
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hsign : (-1 : ℝ) ^ (t + t) = 1 := by rw [← two_mul, pow_mul]; norm_num
    have hsign1 : (-1 : ℝ) ^ (t + t + 1) = -1 := by rw [pow_succ, hsign]; norm_num
    have hterm : ∀ x : ZMod (m + 1),
        Int.fract (((M + 1 + x.val : ℕ) : ℝ) * α) =
          ((e x).val : ℝ) / ((m + 1 : ℕ) : ℝ) +
            ((M + 1 + x.val : ℕ) : ℝ) * cfApproxDist α (t + t) / ((m + 1 : ℕ) : ℝ) := fun x ↦ by
      obtain ⟨c, hc⟩ := hdecomp x
      obtain ⟨hsp, hsl⟩ := hsmall x
      have hv_le : ((e x).val : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 := by
        have hlt : (e x).val + 1 ≤ m + 1 := (e x).val_lt
        have : ((e x).val : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        linarith
      rw [hc, hsign, one_mul, add_assoc, Int.fract_intCast_add, Int.fract_eq_self]
      have hdiv_le : ((e x).val : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
          (((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hv_le hq_real_pos.le
      have h1 : (((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) = 1 := by
        field_simp [hq_real_pos.ne']; ring
      exact ⟨by positivity, by linarith⟩
    have hsum_e : ∑ x : ZMod (m + 1), ((e x).val : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 := by
      rw [Equiv.sum_comp e (fun y : ZMod (m + 1) ↦ (y.val : ℝ)), sum_zmod_val]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [hsum_e, hsum_n, hsign1]
    field_simp [hq_real_pos.ne']; ring
  · have hsign : (-1 : ℝ) ^ (2 * t + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hsign1 : (-1 : ℝ) ^ (2 * t + 1 + 1) = 1 := by rw [pow_succ, hsign]; norm_num
    have hterm : ∀ x : ZMod (m + 1),
        Int.fract (((M + 1 + x.val : ℕ) : ℝ) * α) =
          (if (e x).val = 0 then ((m + 1 : ℕ) : ℝ) else ((e x).val : ℝ)) / ((m + 1 : ℕ) : ℝ) -
            ((M + 1 + x.val : ℕ) : ℝ) * cfApproxDist α (2 * t + 1) / ((m + 1 : ℕ) : ℝ) :=
      fun x ↦ by
      obtain ⟨c, hc⟩ := hdecomp x
      obtain ⟨hsp, hsl⟩ := hsmall x
      rw [hc, hsign, neg_one_mul]
      by_cases hv0 : (e x).val = 0
      · simp only [hv0, ↓reduceIte, Nat.cast_zero, zero_div, add_zero]
        rw [div_self hq_real_pos.ne']
        have hrew : (c : ℝ) + -(((M + 1 + x.val : ℕ) : ℝ) * cfApproxDist α (2 * t + 1) /
            ((m + 1 : ℕ) : ℝ)) =
            ((c - 1 : ℤ) : ℝ) + (1 - ((M + 1 + x.val : ℕ) : ℝ) * cfApproxDist α (2 * t + 1) /
              ((m + 1 : ℕ) : ℝ)) := by push_cast; ring
        rw [hrew, Int.fract_intCast_add, Int.fract_eq_self]
        have h1_le : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hq_real_pos]; exact_mod_cast Nat.succ_pos m
        exact ⟨by linarith, by linarith⟩
      · simp only [hv0, ↓reduceIte]
        have hv1 : (1 : ℝ) ≤ ((e x).val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hv0
        have hv_lt : ((e x).val : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (e x).val_lt
        have hrew : (c : ℝ) + ((e x).val : ℝ) / ((m + 1 : ℕ) : ℝ) +
            -(((M + 1 + x.val : ℕ) : ℝ) * cfApproxDist α (2 * t + 1) / ((m + 1 : ℕ) : ℝ)) =
            (c : ℝ) + (((e x).val : ℝ) / ((m + 1 : ℕ) : ℝ) -
              ((M + 1 + x.val : ℕ) : ℝ) * cfApproxDist α (2 * t + 1) / ((m + 1 : ℕ) : ℝ)) := by
          ring
        rw [hrew, Int.fract_intCast_add, Int.fract_eq_self]
        have hge : 1 / ((m + 1 : ℕ) : ℝ) ≤ ((e x).val : ℝ) / ((m + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hv1 hq_real_pos.le
        have hlt1 : ((e x).val : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 :=
          (div_lt_one hq_real_pos).mpr hv_lt
        exact ⟨by linarith, by linarith⟩
    have hsum_e : ∑ x : ZMod (m + 1),
        (if (e x).val = 0 then ((m + 1 : ℕ) : ℝ) else ((e x).val : ℝ)) =
        ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) / 2 := by
      rw [Equiv.sum_comp e (fun y : ZMod (m + 1) ↦
        if y.val = 0 then ((m + 1 : ℕ) : ℝ) else (y.val : ℝ)), sum_zmod_val_pos]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [hsum_e, hsum_n, hsign1]
    field_simp [hq_real_pos.ne']; ring

private lemma fractCenteredBirkhoffSum_add_mul_convDen_sub {α : ℝ} {k M b : ℕ}
    (hk : (k : ℕ∞) < cfLength α) (hMb : M + b * convDen α k < convDen α (k + 1)) :
    fractCenteredBirkhoffSum α (M + b * convDen α k) - fractCenteredBirkhoffSum α M =
      (-1 : ℝ) ^ (k + 1) * (b : ℝ) *
        ((1 - (b : ℝ) * (convDen α k : ℝ) * cfApproxDist α k) / 2 -
          cfApproxDist α k * (M : ℝ) - cfApproxDist α k / 2) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hprev : M + b * convDen α k < convDen α (k + 1) := by
      have : b * convDen α k ≤ (b + 1) * convDen α k :=
        Nat.mul_le_mul_right _ (Nat.le_succ b)
      omega
    have hstep := fractCenteredBirkhoffSum_add_convDen_sub hk
      (M := M + b * convDen α k) (by
        have : M + b * convDen α k + convDen α k = M + (b + 1) * convDen α k := by ring
        omega)
    have hidx : M + (b + 1) * convDen α k = M + b * convDen α k + convDen α k := by ring
    rw [hidx]
    have htel : fractCenteredBirkhoffSum α (M + b * convDen α k + convDen α k) -
          fractCenteredBirkhoffSum α M =
        (fractCenteredBirkhoffSum α (M + b * convDen α k + convDen α k) -
          fractCenteredBirkhoffSum α (M + b * convDen α k)) +
        (fractCenteredBirkhoffSum α (M + b * convDen α k) - fractCenteredBirkhoffSum α M) := by
      ring
    rw [htel, hstep, ih hprev]; push_cast; ring

private lemma ostrowski_birkhoff_of_admissible {α : ℝ} {K : ℕ} {b : ℕ → ℕ}
    (hK : (K : ℕ∞) ≤ cfLength α) (hb : IsOstrowskiAdmissible α K b) :
    fractCenteredBirkhoffSum α (∑ ℓ ∈ Finset.range K, b ℓ * convDen α ℓ) =
      ∑ ℓ ∈ Finset.range K,
        (-1 : ℝ) ^ (ℓ + 1) * (b ℓ : ℝ) *
          ((1 - (b ℓ : ℝ) * (convDen α ℓ : ℝ) *
              Real.distInt ((convDen α ℓ : ℝ) * α)) / 2 -
            Real.distInt ((convDen α ℓ : ℝ) * α) *
              (∑ j ∈ Finset.range ℓ, (b j : ℝ) * (convDen α j : ℝ)) -
            Real.distInt ((convDen α ℓ : ℝ) * α) / 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hK_lt : (K : ℕ∞) < cfLength α :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self K)) hK
    have hbK : IsOstrowskiAdmissible α K b := hb.mono (Nat.le_succ K)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih hK_lt.le hbK]
    set M := ∑ j ∈ Finset.range K, b j * convDen α j
    have hM_cast : (M : ℝ) = ∑ j ∈ Finset.range K, (b j : ℝ) * (convDen α j : ℝ) := by simp [M]
    by_cases hb0 : b K = 0
    · simp [hb0]
    · have hguard : K ≠ 0 ∨ 2 ≤ cfPartQuotNat α 1 := by
        cases K with
        | zero => right; have hlt := hb.1 (Nat.succ_pos 0); omega
        | succ m => left; exact Nat.succ_ne_zero m
      have hq2 := two_le_convDen_succ_of_lt_cfLength hK_lt hguard
      have hdist := distInt_convDen_eq_cfApproxDist_of_lt_cfLength hK_lt hq2
      have hlt_next : M + b K * convDen α K < convDen α (K + 1) := by
        have := sum_mul_convDen_lt_of_isOstrowskiAdmissible hb le_rfl
        rwa [Finset.sum_range_succ] at this
      have hdiff := fractCenteredBirkhoffSum_add_mul_convDen_sub hK_lt hlt_next
      rw [hdist, ← hM_cast]; linarith

/-- **Ostrowski's explicit formula for circle rotation Birkhoff sums**: for any `α : ℝ`, any
`(K : ℕ∞) ≤ cfLength α`, and any `0 ≤ N < convDen α K`, `fractCenteredBirkhoffSum α N` equals the
Ostrowski digit expansion sum over `ℓ < K`. -/
theorem ostrowski_fractCenteredBirkhoffSum_eq {α : ℝ} {K N : ℕ}
    (hK : (K : ℕ∞) ≤ cfLength α) (hN : N < convDen α K) :
    fractCenteredBirkhoffSum α N =
      ∑ ℓ ∈ Finset.range K,
        (-1 : ℝ) ^ (ℓ + 1) * (ostrowskiDigit α N ℓ : ℝ) *
          ((1 - (ostrowskiDigit α N ℓ : ℝ) * (convDen α ℓ : ℝ) *
              Real.distInt ((convDen α ℓ : ℝ) * α)) / 2 -
            Real.distInt ((convDen α ℓ : ℝ) * α) *
              (∑ j ∈ Finset.range ℓ, (ostrowskiDigit α N j : ℝ) * (convDen α j : ℝ)) -
            Real.distInt ((convDen α ℓ : ℝ) * α) / 2) := by
  have h := ostrowski_birkhoff_of_admissible hK (isOstrowskiAdmissible_ostrowskiDigit hK hN)
  rwa [sum_ostrowskiDigit_mul_convDen_eq hK hN] at h

/-- Irrational specialization of Ostrowski's explicit formula for `S_N(α)` (`0 ≤ N < q_K`). -/
theorem ostrowski_fractCenteredBirkhoffSum_eq_of_irrational {α : ℝ} (hα : Irrational α)
    {K N : ℕ} (hN : N < convDen α K) :
    fractCenteredBirkhoffSum α N =
      ∑ ℓ ∈ Finset.range K,
        (-1 : ℝ) ^ (ℓ + 1) * (ostrowskiDigit α N ℓ : ℝ) *
          ((1 - (ostrowskiDigit α N ℓ : ℝ) * (convDen α ℓ : ℝ) *
              Real.distInt ((convDen α ℓ : ℝ) * α)) / 2 -
            Real.distInt ((convDen α ℓ : ℝ) * α) *
              (∑ j ∈ Finset.range ℓ, (ostrowskiDigit α N j : ℝ) * (convDen α j : ℝ)) -
            Real.distInt ((convDen α ℓ : ℝ) * α) / 2) :=
  ostrowski_fractCenteredBirkhoffSum_eq (by rw [cfLength_eq_top_iff.mpr hα]; exact le_top) hN

/-- Rational specialization of Ostrowski's explicit formula for `S_N(r)` (`0 ≤ N < r.den`). -/
theorem ostrowski_fractCenteredBirkhoffSum_eq_of_ratCast (r : ℚ) {L N : ℕ}
    (hL : cfLength (r : ℝ) = L) (hN : N < r.den) :
    fractCenteredBirkhoffSum (r : ℝ) N =
      ∑ ℓ ∈ Finset.range L,
        (-1 : ℝ) ^ (ℓ + 1) * (ostrowskiDigit (r : ℝ) N ℓ : ℝ) *
          ((1 - (ostrowskiDigit (r : ℝ) N ℓ : ℝ) * (convDen (r : ℝ) ℓ : ℝ) *
              Real.distInt ((convDen (r : ℝ) ℓ : ℝ) * (r : ℝ))) / 2 -
            Real.distInt ((convDen (r : ℝ) ℓ : ℝ) * (r : ℝ)) *
              (∑ j ∈ Finset.range ℓ,
                (ostrowskiDigit (r : ℝ) N j : ℝ) * (convDen (r : ℝ) j : ℝ)) -
            Real.distInt ((convDen (r : ℝ) ℓ : ℝ) * (r : ℝ)) / 2) :=
  ostrowski_fractCenteredBirkhoffSum_eq hL.symm.le (by rwa [convDen_cfLength_ratCast r hL])

end OstrowskiBirkhoffFormula

/-! ### Domain-Authentic Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Irrational boundary witness `(3 - √2) / 2 ∈ (3 / 4, 1)` with `a₁ = 1` where the lower bound
`(a₁ + 2)⁻¹ ≤ q₀ * ‖q₀ α‖` fails. -/
noncomputable def threeSubSqrtTwoDivTwo : ℝ := (3 - √2) / 2

/-- Definitional formula for `threeSubSqrtTwoDivTwo`. -/
theorem threeSubSqrtTwoDivTwo_def : threeSubSqrtTwoDivTwo = (3 - √2) / 2 := rfl

private lemma sqrt_two_gt_seven_fifths' : (7 / 5 : ℝ) < √2 :=
  Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 7 / 5) ▸ Real.sqrt_lt_sqrt (by positivity) (by norm_num)

private lemma sqrt_two_lt_three_halves' : √2 < (3 / 2 : ℝ) :=
  Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / 2) ▸ Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- Rational boundary sharpness witness at `ℓ = 0, a₁ = 1`: for `α = 3 / 4`, `a₁ = 1` and
`(a₁ + 2)⁻¹ = 1 / 3 > 1 / 4 = q₀ * ‖q₀ α‖`. -/
theorem not_inv_add_two_le_convDen_mul_distInt_three_fourths :
    cfPartQuotNat (3 / 4 : ℝ) 1 = 1 ∧ ((0 : ℕ) : ℕ∞) < cfLength (3 / 4 : ℝ) ∧
      ¬ ((cfPartQuotNat (3 / 4 : ℝ) 1 : ℝ) + 2)⁻¹ ≤
        (convDen (3 / 4 : ℝ) 0 : ℝ) * Real.distInt ((convDen (3 / 4 : ℝ) 0 : ℝ) * (3 / 4 : ℝ)) := by
  have hfr : Int.fract (3 / 4 : ℝ) = 3 / 4 := Int.fract_eq_self.mpr (by norm_num)
  have ha1 : cfPartQuotNat (3 / 4 : ℝ) 1 = 1 := by
    rw [cfPartQuotNat_def, cfPartQuot_def, cfIter_succ, cfIter_zero, hfr]
    have hfl : ⌊((3 / 4 : ℝ))⁻¹⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
    rw [hfl]; rfl
  have hdist : Real.distInt (3 / 4 : ℝ) = 1 / 4 := by
    rw [PaperLib.Real.distInt_eq_abs_sub_int_of_le_half (m := 1)] <;> norm_num
  refine ⟨ha1, by rw [lt_cfLength_iff_fract_pos, cfIter_zero, hfr]; norm_num, ?_⟩
  rw [ha1, convDen_zero, Nat.cast_one, one_mul, one_mul, hdist]; norm_num

/-- Irrational boundary sharpness witness at `ℓ = 0, a₁ = 1`: for `α = (3 - √2) / 2`, `α` is
irrational with `a₁ = 1`, yet `(a₁ + 2)⁻¹ = 1 / 3 > (√2 - 1) / 2 = q₀ * ‖q₀ α‖`. -/
theorem not_inv_add_two_le_convDen_mul_distInt_threeSubSqrtTwoDivTwo :
    Irrational threeSubSqrtTwoDivTwo ∧ cfPartQuotNat threeSubSqrtTwoDivTwo 1 = 1 ∧
      ¬ ((cfPartQuotNat threeSubSqrtTwoDivTwo 1 : ℝ) + 2)⁻¹ ≤
        (convDen threeSubSqrtTwoDivTwo 0 : ℝ) *
          Real.distInt ((convDen threeSubSqrtTwoDivTwo 0 : ℝ) * threeSubSqrtTwoDivTwo) := by
  have hlo : (3 / 4 : ℝ) < threeSubSqrtTwoDivTwo := by
    rw [threeSubSqrtTwoDivTwo_def]; linarith [sqrt_two_lt_three_halves']
  have hhi : threeSubSqrtTwoDivTwo < 1 := by
    rw [threeSubSqrtTwoDivTwo_def]; linarith [sqrt_two_gt_seven_fifths']
  have hirr : Irrational threeSubSqrtTwoDivTwo := by
    rw [threeSubSqrtTwoDivTwo_def, show (3 - √2) / 2 = ((3 / 2 : ℚ) : ℝ) +
      ((-(1 / 2 : ℚ) : ℚ) : ℝ) * √2 by push_cast; ring]
    exact (irrational_sqrt_two.ratCast_mul (by norm_num)).ratCast_add (3 / 2 : ℚ)
  have hfr : Int.fract threeSubSqrtTwoDivTwo = threeSubSqrtTwoDivTwo :=
    Int.fract_eq_self.mpr ⟨by linarith, hhi⟩
  have ha1 : cfPartQuotNat threeSubSqrtTwoDivTwo 1 = 1 := by
    rw [cfPartQuotNat_def, cfPartQuot_def, cfIter_succ, cfIter_zero, hfr]
    have hfl : ⌊threeSubSqrtTwoDivTwo⁻¹⌋ = 1 := by
      rw [Int.floor_eq_iff]
      refine ⟨by push_cast; exact (one_le_inv₀ (by linarith)).mpr hhi.le, ?_⟩
      push_cast; rw [show (1 : ℝ) + 1 = 2 by norm_num, inv_lt_comm₀ (by linarith) two_pos]
      linarith
    rw [hfl]; rfl
  have hdist : Real.distInt threeSubSqrtTwoDivTwo = (√2 - 1) / 2 := by
    have habs : |threeSubSqrtTwoDivTwo - (1 : ℤ)| = (√2 - 1) / 2 := by
      rw [threeSubSqrtTwoDivTwo_def, Int.cast_one,
        show (3 - √2) / 2 - 1 = -((√2 - 1) / 2) by ring, abs_neg,
        abs_of_nonneg (by linarith [sqrt_two_gt_seven_fifths'])]
    rw [PaperLib.Real.distInt_eq_abs_sub_int_of_le_half (m := 1), habs]
    rw [habs]; linarith [sqrt_two_lt_three_halves']
  refine ⟨hirr, ha1, ?_⟩
  rw [ha1, convDen_zero, Nat.cast_one, one_mul, one_mul, hdist]
  linarith [sqrt_two_lt_three_halves']

/-- Concrete rational witness at `α = 1 / 5`: `cfLength (1 / 5) = 1`, `q₁(1 / 5) = 5`,
`b₀(3) = 3`, and `S₃(1 / 5) = -3 / 10`. -/
theorem ostrowskiBirkhoff_one_fifth_witness :
    cfLength (1 / 5 : ℝ) = 1 ∧ convDen (1 / 5 : ℝ) 1 = 5 ∧
      ostrowskiDigit (1 / 5 : ℝ) 3 0 = 3 ∧
      fractCenteredBirkhoffSum (1 / 5 : ℝ) 3 = -(3 / 10) := by
  have hfr0 : Int.fract (1 / 5 : ℝ) = 1 / 5 := Int.fract_eq_self.mpr (by norm_num)
  have hfr1 : Int.fract (cfIter (1 / 5 : ℝ) 1) = 0 := by
    rw [cfIter_succ, cfIter_zero, hfr0]; norm_num
  have hL : cfLength (1 / 5 : ℝ) = ((1 : ℕ) : ℕ∞) := by
    rw [cfLength_eq_coe_iff]
    exact ⟨hfr1, fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0; rw [cfIter_zero, hfr0]; norm_num⟩
  have hq1 : convDen (1 / 5 : ℝ) 1 = 5 := by
    have hq := convDen_cfLength_ratCast (1 / 5 : ℚ) (by norm_num; exact hL)
    norm_num at hq
    exact hq
  have hd3 : ostrowskiDigit (1 / 5 : ℝ) 3 0 = 3 := by
    rw [ostrowskiDigit_eq_aux (K := 1) hL.symm.le (by rw [hq1]; omega), ostrowskiDigitAux_succ]
    simp [convDen_zero]
  have hS3 : fractCenteredBirkhoffSum (1 / 5 : ℝ) 3 = -(3 / 10) := by
    rw [fractCenteredBirkhoffSum_succ, fractCenteredBirkhoffSum_succ, fractCenteredBirkhoffSum_one]
    have h2 : Int.fract (((2 : ℕ) : ℝ) * (1 / 5 : ℝ)) = 2 / 5 := by
      rw [show ((2 : ℕ) : ℝ) * (1 / 5 : ℝ) = 2 / 5 by norm_num, Int.fract_eq_self]; norm_num
    have h3 : Int.fract (((3 : ℕ) : ℝ) * (1 / 5 : ℝ)) = 3 / 5 := by
      rw [show ((3 : ℕ) : ℝ) * (1 / 5 : ℝ) = 3 / 5 by norm_num, Int.fract_eq_self]; norm_num
    rw [hfr0, show (((1 + 1 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, h2,
      show (((2 + 1 : ℕ) : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, h3]; norm_num
  exact ⟨hL, hq1, hd3, hS3⟩

/-- Concrete irrational witness at `α = √2 = [1; 2, 2, …]`: `cfLength (√2) = ⊤`,
`a₁(√2) = a₂(√2) = 2`, `q₁(√2) = 2`, `q₂(√2) = 5`, and the Ostrowski digits of `N = 3` are
`b₀(3) = 1` and `b₁(3) = 1`. -/
theorem ostrowskiBirkhoff_sqrt_two_witness :
    cfLength (√2) = ⊤ ∧ cfPartQuotNat (√2) 1 = 2 ∧ convDen (√2) 1 = 2 ∧ convDen (√2) 2 = 5 ∧
      ostrowskiDigit (√2) 3 0 = 1 ∧ ostrowskiDigit (√2) 3 1 = 1 := by
  have hL : cfLength (√2) = ⊤ := cfLength_eq_top_iff.mpr irrational_sqrt_two
  have hfl0 : ⌊√2⌋ = 1 := by
    rw [Int.floor_eq_iff]
    exact ⟨by push_cast; linarith [sqrt_two_gt_seven_fifths'],
      by push_cast; linarith [sqrt_two_lt_three_halves']⟩
  have hfr0 : Int.fract (√2) = √2 - 1 := by rw [Int.fract, hfl0, Int.cast_one]
  have hinv : (√2 - 1)⁻¹ = √2 + 1 := by
    have hpos : (0 : ℝ) < √2 - 1 := by linarith [sqrt_two_gt_seven_fifths']
    field_simp [hpos.ne']; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hiter1 : cfIter (√2) 1 = √2 + 1 := by rw [cfIter_succ, cfIter_zero, hfr0, hinv]
  have hfl1 : ⌊cfIter (√2) 1⌋ = 2 := by
    rw [hiter1, Int.floor_eq_iff]
    exact ⟨by push_cast; linarith [sqrt_two_gt_seven_fifths'],
      by push_cast; linarith [sqrt_two_lt_three_halves']⟩
  have ha1 : cfPartQuotNat (√2) 1 = 2 := by rw [cfPartQuotNat_def, cfPartQuot_def, hfl1]; rfl
  have hfr1 : Int.fract (cfIter (√2) 1) = √2 - 1 := by rw [Int.fract, hfl1, hiter1]; push_cast; ring
  have ha2 : cfPartQuotNat (√2) 2 = 2 := by
    rw [cfPartQuotNat_def, cfPartQuot_def, cfIter_succ, hfr1, hinv, ← hiter1, hfl1]; rfl
  have hq1 : convDen (√2) 1 = 2 := by rw [convDen_one, ha1]
  have hq2 : convDen (√2) 2 = 5 := by rw [convDen_add_two, ha2, hq1, convDen_zero]
  have hd0 : ostrowskiDigit (√2) 3 0 = 1 := by
    rw [ostrowskiDigit_eq_aux (K := 2) (by rw [hL]; exact le_top) (by rw [hq2]; omega),
      ostrowskiDigitAux_succ]; simp [hq1, ostrowskiDigitAux_succ, convDen_zero]
  have hd1 : ostrowskiDigit (√2) 3 1 = 1 := by
    rw [ostrowskiDigit_eq_aux (K := 2) (by rw [hL]; exact le_top) (by rw [hq2]; omega),
      ostrowskiDigitAux_succ]; simp [hq1]
  exact ⟨hL, ha1, hq1, hq2, hd0, hd1⟩

/-- Non-vacuity and non-tautology witness on `ℝ`: `IsOstrowskiAdmissible (√2) 2` holds for
`ostrowskiDigit (√2) 3` and fails for the inadmissible sequence `fun _ ↦ 2` (which violates
`b 0 < a₁ = 2` and `b 1 = a₂ → b 0 = 0`). -/
theorem exists_isOstrowskiAdmissible_and_not_isOstrowskiAdmissible :
    (∃ b : ℕ → ℕ, IsOstrowskiAdmissible (√2) 2 b) ∧
      ∃ b : ℕ → ℕ, ¬ IsOstrowskiAdmissible (√2) 2 b := by
  obtain ⟨hL, ha1, -, hq2, -, -⟩ := ostrowskiBirkhoff_sqrt_two_witness
  refine ⟨⟨ostrowskiDigit (√2) 3,
    isOstrowskiAdmissible_ostrowskiDigit (by rw [hL]; exact le_top) (by rw [hq2]; omega)⟩,
    ⟨fun _ ↦ 2, fun h ↦ ?_⟩⟩
  have hlt := h.1 (by omega)
  dsimp only at hlt
  rw [ha1] at hlt
  omega

end Witnesses

end Dynamics
