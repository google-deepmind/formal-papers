/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Waterman--Shiba Spaces of Bounded Generalized Variation

This module develops the canonical Banach-space infrastructure for Waterman sequences `Λ` and
Waterman--Shiba spaces `ΛBV^{(p)}([0, 1]; E)` (`1 ≤ p < ∞`) of functions `f : ℝ → E` supported in
`[0, 1]` with finite extended `p`-`Λ`-variation `eWatermanShibaVariation Λ p f < ⊤`.

## Main declarations

* `WatermanShiba.IsWatermanSequence`: predicate characterizing positive nondecreasing sequences
  whose reciprocals are not summable, with normalization `div_first` (`Λ / Λ 0`) and partial-sum
  divergence `tendsto_sum_inv_atTop`.
* `WatermanShiba.NonOverlappingIntervals`, `WatermanShiba.eWatermanShibaVariation`: finite families
  of non-overlapping closed subintervals of `[0, 1]` and the extended `p`-`Λ`-variation in `ℝ≥0∞`,
  with subadditivity (`eWatermanShibaVariation_add_le`), homogeneity
  (`eWatermanShibaVariation_smul`), and oscillation bounds (`norm_le_norm_zero_add_toReal`).
* `WatermanShiba.WatermanShibaSpace`: bundled Waterman--Shiba space with `DFunLike`, `@[ext]`,
  `NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`, and sequence-normalization equivalence
  `WatermanShibaSpace.rescaledEquiv`.

## References

* Batoul S. Mortazavi-Samarin, Mehdi Rostami, *Non-reflexivity of the Banach space $ΛBV^{(p)}$*,
  arXiv:2504.19781 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace WatermanShiba

/-! ### Waterman sequences -/

/-- A sequence `Λ : ℕ → ℝ` is a *Waterman sequence* if it is strictly positive, monotone
nondecreasing, and its series of reciprocals diverges (`¬ Summable (fun i ↦ (Λ i)⁻¹)`). -/
structure IsWatermanSequence (Λ : ℕ → ℝ) : Prop where
  /-- Every term `Λ i` is strictly positive. -/
  pos : ∀ i, 0 < Λ i
  /-- The sequence `Λ` is monotone nondecreasing. -/
  monotone : Monotone Λ
  /-- The series of reciprocals `∑' i, (Λ i)⁻¹` diverges. -/
  not_summable : ¬ Summable (fun i ↦ (Λ i)⁻¹)

namespace IsWatermanSequence

/-- Package strict positivity of a Waterman sequence as a `Fact` for typeclass synthesis. -/
theorem fact_pos {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) : Fact (∀ i, 0 < Λ i) :=
  ⟨hΛ.pos⟩

/-- Normalizing a Waterman sequence `Λ` by dividing by `Λ 0` yields a Waterman sequence. -/
theorem div_first {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) :
    IsWatermanSequence (fun i ↦ Λ i / Λ 0) where
  pos i := div_pos (hΛ.pos i) (hΛ.pos 0)
  monotone i j hij := div_le_div_of_nonneg_right (hΛ.monotone hij) (hΛ.pos 0).le
  not_summable hsum := by
    have hmul : Summable (fun i ↦ (Λ 0)⁻¹ * (Λ i / Λ 0)⁻¹) := hsum.mul_left _
    have heq : (fun i ↦ (Λ 0)⁻¹ * (Λ i / Λ 0)⁻¹) = (fun i ↦ (Λ i)⁻¹) := by
      ext i
      have h0 : Λ 0 ≠ 0 := (hΛ.pos 0).ne'
      field_simp
    exact hΛ.not_summable (heq ▸ hmul)

/-- The normalized Waterman sequence `fun i ↦ Λ i / Λ 0` takes value `1` at `0`. -/
@[simp]
theorem div_first_zero {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) :
    (fun i ↦ Λ i / Λ 0) 0 = 1 :=
  div_self (hΛ.pos 0).ne'

/-- The partial sums of reciprocals `∑ i ∈ Finset.range n, (Λ i)⁻¹` of a Waterman sequence diverge
to `atTop`. -/
theorem tendsto_sum_inv_atTop {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (Λ i)⁻¹) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i ↦ inv_nonneg.mpr (hΛ.pos i).le)).mp hΛ.not_summable

/-- For `1 ≤ n`, the partial sum `∑ i ∈ Finset.range n, (Λ i)⁻¹` of a Waterman sequence is
strictly positive. -/
theorem sum_inv_pos {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) {n : ℕ} (hn : 1 ≤ n) :
    0 < ∑ i ∈ Finset.range n, (Λ i)⁻¹ := by
  have hmem : 0 ∈ Finset.range n := Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  exact Finset.sum_pos' (fun i _ ↦ inv_nonneg.mpr (hΛ.pos i).le)
    ⟨0, hmem, inv_pos.mpr (hΛ.pos 0)⟩

/-- Partial sums of reciprocals of a Waterman sequence are monotone in the upper index. -/
theorem sum_inv_mono {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) :
    Monotone (fun n ↦ ∑ i ∈ Finset.range n, (Λ i)⁻¹) :=
  fun _ _ hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    (fun i _ _ ↦ inv_nonneg.mpr (hΛ.pos i).le)

end IsWatermanSequence

/-- The constant sequence `1` is a Waterman sequence (corresponding to classical `BV`). -/
theorem isWatermanSequence_one : IsWatermanSequence (fun _ : ℕ ↦ (1 : ℝ)) where
  pos _ := zero_lt_one
  monotone _ _ _ := le_rfl
  not_summable h := by
    have h0 := h.tendsto_atTop_zero
    simp only [inv_one] at h0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-! ### Non-overlapping closed subintervals and extended `p`-`Λ`-variation -/

/-- A finite ordered family of `n` non-overlapping closed subintervals `[lo i, hi i]` of
`[0, 1]`. -/
structure NonOverlappingIntervals (n : ℕ) where
  /-- Left endpoints of the intervals. -/
  lo : Fin n → ℝ
  /-- Right endpoints of the intervals. -/
  hi : Fin n → ℝ
  /-- Each left endpoint lies in `[0, ∞)`. -/
  lo_nonneg : ∀ i, 0 ≤ lo i
  /-- Each interval is non-degenerate (`lo i ≤ hi i`). -/
  le_hi : ∀ i, lo i ≤ hi i
  /-- Each right endpoint lies in `(-∞, 1]`. -/
  hi_le_one : ∀ i, hi i ≤ 1
  /-- Distinct intervals have disjoint interiors (`hi i ≤ lo j ∨ hi j ≤ lo i`). -/
  nonoverlapping : ∀ {i j}, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i

namespace NonOverlappingIntervals

/-- Construct a single-interval family `[a, b] ⊆ [0, 1]`. -/
def single {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : NonOverlappingIntervals 1 where
  lo _ := a
  hi _ := b
  lo_nonneg _ := ha
  le_hi _ := hab
  hi_le_one _ := hb
  nonoverlapping hij := (hij (Subsingleton.elim _ _)).elim

@[simp]
theorem single_lo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (i : Fin 1) :
    (single ha hab hb).lo i = a := rfl

@[simp]
theorem single_hi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (i : Fin 1) :
    (single ha hab hb).hi i = b := rfl

end NonOverlappingIntervals

section Variation

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Extended `p`-`Λ`-variation
`⨆ n I, ENNReal.ofReal ((∑ i, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i) ^ (1 / p))` of `f : ℝ → E`
on `[0, 1]`. -/
def eWatermanShibaVariation (Λ : ℕ → ℝ) (p : ℝ) (f : ℝ → E) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (I : NonOverlappingIntervals n),
    ENNReal.ofReal ((∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i) ^ (1 / p))

/-- Defining supremum formula for `eWatermanShibaVariation`. -/
theorem eWatermanShibaVariation_def (Λ : ℕ → ℝ) (p : ℝ) (f : ℝ → E) :
    eWatermanShibaVariation Λ p f =
      ⨆ (n : ℕ) (I : NonOverlappingIntervals n),
        ENNReal.ofReal ((∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i) ^ (1 / p)) := rfl

/-- Characterization of upper bounds on `eWatermanShibaVariation` in `ℝ≥0∞`. -/
theorem eWatermanShibaVariation_le_iff {Λ : ℕ → ℝ} {p : ℝ} {f : ℝ → E} {c : ℝ≥0∞} :
    eWatermanShibaVariation Λ p f ≤ c ↔
      ∀ (n : ℕ) (I : NonOverlappingIntervals n),
        ENNReal.ofReal ((∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i) ^ (1 / p)) ≤ c := by
  simp only [eWatermanShibaVariation_def, iSup_le_iff]

/-- Characterization of finite real upper bounds on `eWatermanShibaVariation`. -/
theorem eWatermanShibaVariation_le_ofReal_iff {Λ : ℕ → ℝ} {p : ℝ} {f : ℝ → E} {C : ℝ}
    (hC : 0 ≤ C) :
    eWatermanShibaVariation Λ p f ≤ ENNReal.ofReal C ↔
      ∀ (n : ℕ) (I : NonOverlappingIntervals n),
        (∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i) ^ (1 / p) ≤ C := by
  rw [eWatermanShibaVariation_le_iff]
  refine ⟨fun h n I ↦ (ENNReal.ofReal_le_ofReal_iff hC).mp (h n I),
    fun h n I ↦ ENNReal.ofReal_le_ofReal (h n I)⟩

/-- Every single family of non-overlapping intervals bounds `eWatermanShibaVariation` from below. -/
theorem interval_sum_le_eWatermanShibaVariation (Λ : ℕ → ℝ) (p : ℝ) (f : ℝ → E)
    {n : ℕ} (I : NonOverlappingIntervals n) :
    ENNReal.ofReal ((∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i) ^ (1 / p)) ≤
      eWatermanShibaVariation Λ p f :=
  le_iSup_of_le n (le_iSup (fun J : NonOverlappingIntervals n ↦
    ENNReal.ofReal ((∑ i : Fin n, ‖f (J.hi i) - f (J.lo i)‖ ^ p / Λ i) ^ (1 / p))) I)

/-- The extended `p`-`Λ`-variation of the zero function is `0`. -/
@[simp]
theorem eWatermanShibaVariation_zero (Λ : ℕ → ℝ) {p : ℝ} (hp : 0 < p) :
    eWatermanShibaVariation Λ p (0 : ℝ → E) = 0 := by
  rw [← nonpos_iff_eq_zero, eWatermanShibaVariation_le_iff]
  intro n I
  have hp' : p⁻¹ ≠ 0 := inv_ne_zero hp.ne'
  simp [Real.zero_rpow hp.ne', Real.zero_rpow hp']

/-- The extended `p`-`Λ`-variation of any constant function is `0`. -/
@[simp]
theorem eWatermanShibaVariation_const (Λ : ℕ → ℝ) {p : ℝ} (hp : 0 < p) (c : E) :
    eWatermanShibaVariation Λ p (fun _ : ℝ ↦ c) = 0 := by
  rw [← nonpos_iff_eq_zero, eWatermanShibaVariation_le_iff]
  intro n I
  have hp' : p⁻¹ ≠ 0 := inv_ne_zero hp.ne'
  simp [Real.zero_rpow hp.ne', Real.zero_rpow hp']

/-- Negation preserves `eWatermanShibaVariation`. -/
@[simp]
theorem eWatermanShibaVariation_neg (Λ : ℕ → ℝ) (p : ℝ) (f : ℝ → E) :
    eWatermanShibaVariation Λ p (-f) = eWatermanShibaVariation Λ p f := by
  simp only [eWatermanShibaVariation_def, Pi.neg_apply, neg_sub_neg, norm_sub_rev]

end Variation

section NormedVariation

variable {E : Type*} [NormedAddCommGroup E]

/-- Scalar multiplication scales `eWatermanShibaVariation` by `ENNReal.ofReal |c|`. -/
theorem eWatermanShibaVariation_smul [NormedSpace ℝ E]
    {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 < Λ i) {p : ℝ} (hp : 0 < p) (c : ℝ) (f : ℝ → E) :
    eWatermanShibaVariation Λ p (c • f) = ENNReal.ofReal |c| * eWatermanShibaVariation Λ p f := by
  by_cases hc : c = 0
  · subst hc
    simp [eWatermanShibaVariation_zero Λ hp]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have h_ne0 : ENNReal.ofReal |c| ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
    have h_term : ∀ (n : ℕ) (I : NonOverlappingIntervals n),
        ((∑ i : Fin n, ‖(c • f) (I.hi i) - (c • f) (I.lo i)‖ ^ p / Λ i) ^ (1 / p)) =
          |c| * ((∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i) ^ (1 / p)) := by
      intro n I
      have h1 : (∑ i : Fin n, ‖(c • f) (I.hi i) - (c • f) (I.lo i)‖ ^ p / Λ i) =
          |c| ^ p * (∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
          Real.mul_rpow (abs_nonneg c) (norm_nonneg _), mul_div_assoc]
      have hsum_nn : 0 ≤ ∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i :=
        Finset.sum_nonneg fun i _ ↦ div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hΛ i).le
      rw [h1, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) hsum_nn (z := 1 / p)]
      congr 1
      rw [← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]
    apply le_antisymm
    · rw [eWatermanShibaVariation_le_iff]
      intro n I
      rw [h_term n I, ENNReal.ofReal_mul (abs_nonneg c)]
      gcongr
      exact interval_sum_le_eWatermanShibaVariation Λ p f I
    · rw [mul_comm,
        ← ENNReal.le_div_iff_mul_le (Or.inl h_ne0) (Or.inl ENNReal.ofReal_ne_top),
        eWatermanShibaVariation_le_iff]
      intro n I
      rw [ENNReal.le_div_iff_mul_le (Or.inl h_ne0) (Or.inl ENNReal.ofReal_ne_top),
        mul_comm, ← ENNReal.ofReal_mul (abs_nonneg c), ← h_term n I]
      exact interval_sum_le_eWatermanShibaVariation Λ p (c • f) I

end NormedVariation

section Variation

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Subadditivity (Minkowski inequality) for `eWatermanShibaVariation` when `1 ≤ p` and
`0 < Λ i`. -/
theorem eWatermanShibaVariation_add_le {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 < Λ i) {p : ℝ} (hp : 1 ≤ p)
    (f g : ℝ → E) :
    eWatermanShibaVariation Λ p (f + g) ≤
      eWatermanShibaVariation Λ p f + eWatermanShibaVariation Λ p g := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [eWatermanShibaVariation_le_iff]
  intro n I
  let u : Fin n → ℝ := fun i ↦ ‖f (I.hi i) - f (I.lo i)‖ / (Λ i) ^ (1 / p)
  let v : Fin n → ℝ := fun i ↦ ‖g (I.hi i) - g (I.lo i)‖ / (Λ i) ^ (1 / p)
  have hu : ∀ i ∈ Finset.univ, 0 ≤ u i := fun i _ ↦
    div_nonneg (norm_nonneg _) (Real.rpow_nonneg (hΛ i).le _)
  have hv : ∀ i ∈ Finset.univ, 0 ≤ v i := fun i _ ↦
    div_nonneg (norm_nonneg _) (Real.rpow_nonneg (hΛ i).le _)
  have h_pt : ∀ i : Fin n,
      ‖(f + g) (I.hi i) - (f + g) (I.lo i)‖ ^ p / Λ i ≤ (u i + v i) ^ p := by
    intro i
    have h_tri : ‖(f + g) (I.hi i) - (f + g) (I.lo i)‖ / (Λ i) ^ (1 / p) ≤ u i + v i := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (hΛ i).le _)
      have heq : (f + g) (I.hi i) - (f + g) (I.lo i) =
          (f (I.hi i) - f (I.lo i)) + (g (I.hi i) - g (I.lo i)) := by
        simp only [Pi.add_apply]
        abel
      rw [heq]
      exact norm_add_le _ _
    have hpow := Real.rpow_le_rpow
      (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (hΛ i).le _)) h_tri hp0.le
    rwa [Real.div_rpow (norm_nonneg _) (Real.rpow_nonneg (hΛ i).le _),
      ← Real.rpow_mul (hΛ i).le, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  have h_sum_le :
      (∑ i : Fin n, ‖(f + g) (I.hi i) - (f + g) (I.lo i)‖ ^ p / Λ i) ^ (1 / p) ≤
        (∑ i : Fin n, u i ^ p) ^ (1 / p) + (∑ i : Fin n, v i ^ p) ^ (1 / p) := by
    calc
      (∑ i : Fin n, ‖(f + g) (I.hi i) - (f + g) (I.lo i)‖ ^ p / Λ i) ^ (1 / p)
          ≤ (∑ i : Fin n, (u i + v i) ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun i _ ↦ div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
                (hΛ i).le)
              (Finset.sum_le_sum fun i _ ↦ h_pt i) (one_div_nonneg.mpr hp0.le)
      _ ≤ (∑ i : Fin n, u i ^ p) ^ (1 / p) + (∑ i : Fin n, v i ^ p) ^ (1 / p) :=
            Real.Lp_add_le_of_nonneg Finset.univ hp hu hv
  have hu_eq : (∑ i : Fin n, u i ^ p) = ∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [u]
    rw [Real.div_rpow (norm_nonneg _) (Real.rpow_nonneg (hΛ i).le _),
      ← Real.rpow_mul (hΛ i).le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hv_eq : (∑ i : Fin n, v i ^ p) = ∑ i : Fin n, ‖g (I.hi i) - g (I.lo i)‖ ^ p / Λ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [v]
    rw [Real.div_rpow (norm_nonneg _) (Real.rpow_nonneg (hΛ i).le _),
      ← Real.rpow_mul (hΛ i).le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have h_nn1 : 0 ≤ (∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i) ^ (1 / p) := by
    have hpos : ∀ i : Fin n, 0 ≤ ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i := fun i ↦ by
      have := (hΛ i).le; positivity
    exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ hpos i) _
  have h_nn2 : 0 ≤ (∑ i : Fin n, ‖g (I.hi i) - g (I.lo i)‖ ^ p / Λ i) ^ (1 / p) := by
    have hpos : ∀ i : Fin n, 0 ≤ ‖g (I.hi i) - g (I.lo i)‖ ^ p / Λ i := fun i ↦ by
      have := (hΛ i).le; positivity
    exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ hpos i) _
  calc
    ENNReal.ofReal ((∑ i : Fin n, ‖(f + g) (I.hi i) - (f + g) (I.lo i)‖ ^ p / Λ i) ^ (1 / p))
        ≤ ENNReal.ofReal ((∑ i : Fin n, u i ^ p) ^ (1 / p) + (∑ i : Fin n, v i ^ p) ^ (1 / p)) :=
          ENNReal.ofReal_le_ofReal h_sum_le
    _ = ENNReal.ofReal ((∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i) ^ (1 / p)) +
          ENNReal.ofReal ((∑ i : Fin n, ‖g (I.hi i) - g (I.lo i)‖ ^ p / Λ i) ^ (1 / p)) := by
          rw [hu_eq, hv_eq, ENNReal.ofReal_add h_nn1 h_nn2]
    _ ≤ eWatermanShibaVariation Λ p f + eWatermanShibaVariation Λ p g :=
          add_le_add (interval_sum_le_eWatermanShibaVariation Λ p f I)
            (interval_sum_le_eWatermanShibaVariation Λ p g I)

/-- Rescaling the sequence `Λ` by a positive constant `c⁻¹` multiplies `eWatermanShibaVariation`
by `ENNReal.ofReal (c ^ (1 / p))`. -/
theorem eWatermanShibaVariation_div_const {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 < Λ i)
    {c : ℝ} (hc : 0 < c) (p : ℝ) (f : ℝ → E) :
    eWatermanShibaVariation (fun i ↦ Λ i / c) p f =
      ENNReal.ofReal (c ^ (1 / p)) * eWatermanShibaVariation Λ p f := by
  have hcp : 0 < c ^ (1 / p) := Real.rpow_pos_of_pos hc _
  have h_ne0 : ENNReal.ofReal (c ^ (1 / p)) ≠ 0 := (ENNReal.ofReal_pos.mpr hcp).ne'
  have h_term : ∀ (n : ℕ) (I : NonOverlappingIntervals n),
      ((∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / (Λ i / c)) ^ (1 / p)) =
        c ^ (1 / p) * ((∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i) ^ (1 / p)) := by
    intro n I
    have hsum : (∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / (Λ i / c)) =
        c * (∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_div_eq_mul_div, mul_comm _ c, mul_div_assoc]
    have hsum_nn : 0 ≤ ∑ i : Fin n, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hΛ i).le
    rw [hsum, Real.mul_rpow hc.le hsum_nn (z := 1 / p)]
  apply le_antisymm
  · rw [eWatermanShibaVariation_le_iff]
    intro n I
    rw [h_term n I, ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
    gcongr
    exact interval_sum_le_eWatermanShibaVariation Λ p f I
  · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl h_ne0) (Or.inl ENNReal.ofReal_ne_top),
      eWatermanShibaVariation_le_iff]
    intro n I
    rw [ENNReal.le_div_iff_mul_le (Or.inl h_ne0) (Or.inl ENNReal.ofReal_ne_top),
      mul_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), ← h_term n I]
    exact interval_sum_le_eWatermanShibaVariation (fun i ↦ Λ i / c) p f I

/-- Single-interval bound: for `0 ≤ a ≤ b ≤ 1`, `‖f b - f a‖ / (Λ 0) ^ (1 / p)` is bounded by
`eWatermanShibaVariation Λ p f`. -/
theorem single_interval_le {Λ : ℕ → ℝ} (hΛ0 : 0 < Λ 0) {p : ℝ} (hp : 0 < p)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (f : ℝ → E) :
    ENNReal.ofReal (‖f b - f a‖ / (Λ 0) ^ (1 / p)) ≤ eWatermanShibaVariation Λ p f := by
  have h := interval_sum_le_eWatermanShibaVariation Λ p f (NonOverlappingIntervals.single ha hab hb)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    NonOverlappingIntervals.single_hi, NonOverlappingIntervals.single_lo, Fin.val_zero] at h
  have heq : (‖f b - f a‖ ^ p / Λ 0) ^ (1 / p) = ‖f b - f a‖ / (Λ 0) ^ (1 / p) := by
    rw [Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) p) hΛ0.le, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hp.ne', Real.rpow_one]
  rwa [heq] at h

/-- Pointwise oscillation bound on `[0, 1]` when `eWatermanShibaVariation Λ p f ≠ ⊤`. -/
theorem norm_sub_le_toReal {Λ : ℕ → ℝ} (hΛ0 : 0 < Λ 0) {p : ℝ} (hp : 0 < p) {f : ℝ → E}
    (hf : eWatermanShibaVariation Λ p f ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ‖f b - f a‖ ≤ (Λ 0) ^ (1 / p) * (eWatermanShibaVariation Λ p f).toReal := by
  have h1 := single_interval_le hΛ0 hp ha hab hb f
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hf).mp h1
  rwa [div_le_iff₀ (Real.rpow_pos_of_pos hΛ0 _), mul_comm] at h2

/-- Pointwise norm bound on `[0, 1]` in terms of `‖f 0‖` and
`(eWatermanShibaVariation Λ p f).toReal`. -/
theorem norm_le_norm_zero_add_toReal {Λ : ℕ → ℝ} (hΛ0 : 0 < Λ 0) {p : ℝ} (hp : 0 < p)
    {f : ℝ → E} (hf : eWatermanShibaVariation Λ p f ≠ ⊤) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖f x‖ ≤ ‖f 0‖ + (Λ 0) ^ (1 / p) * (eWatermanShibaVariation Λ p f).toReal := by
  calc
    ‖f x‖ = ‖f 0 + (f x - f 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_add_le _ _
    _ ≤ ‖f 0‖ + (Λ 0) ^ (1 / p) * (eWatermanShibaVariation Λ p f).toReal := by
      gcongr
      exact norm_sub_le_toReal hΛ0 hp hf le_rfl hx.1 hx.2

end Variation

section NormedVariation

variable {E : Type*} [NormedAddCommGroup E]

/-- If `f 0 = 0` and `eWatermanShibaVariation Λ p f = 0`, then `f x = 0` for all `x ∈ [0, 1]`. -/
theorem eq_zero_of_eWatermanShibaVariation_eq_zero
    {Λ : ℕ → ℝ} (hΛ0 : 0 < Λ 0) {p : ℝ} (hp : 0 < p) {f : ℝ → E}
    (hf : eWatermanShibaVariation Λ p f = 0) (hf0 : f 0 = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : f x = 0 := by
  have hbound := norm_le_norm_zero_add_toReal hΛ0 hp (hf ▸ ENNReal.zero_ne_top) hx
  rw [hf, hf0] at hbound
  simp only [norm_zero, ENNReal.toReal_zero, mul_zero, add_zero] at hbound
  exact norm_le_zero_iff.mp hbound

end NormedVariation

/-! ### The Waterman--Shiba Banach space `WatermanShibaSpace Λ p E` -/

/-- The Waterman--Shiba space `ΛBV^{(p)}([0, 1]; E)` of functions `f : ℝ → E` vanishing outside
`[0, 1]` with finite `p`-`Λ`-variation (`eWatermanShibaVariation Λ p f < ⊤`). -/
structure WatermanShibaSpace (Λ : ℕ → ℝ) (p : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying function `ℝ → E`. -/
  toFun : ℝ → E
  /-- Functions in `WatermanShibaSpace` vanish outside `[0, 1]`. -/
  eq_zero_of_not_mem : ∀ x ∉ Set.Icc (0 : ℝ) 1, toFun x = 0
  /-- Finiteness of the extended `p`-`Λ`-variation. -/
  eVariation_lt_top' : eWatermanShibaVariation Λ p toFun < ⊤

namespace WatermanShibaSpace

section BasicAPI

variable {Λ : ℕ → ℝ} {p : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance instFunLike : DFunLike (WatermanShibaSpace Λ p E) ℝ (fun _ ↦ E) where
  coe := WatermanShibaSpace.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two elements of `WatermanShibaSpace Λ p E` are equal iff they agree pointwise. -/
@[ext]
theorem ext {f g : WatermanShibaSpace Λ p E} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem toFun_apply (f : WatermanShibaSpace Λ p E) (x : ℝ) : f.toFun x = f x := rfl

@[simp]
theorem apply_eq_zero_of_not_mem (f : WatermanShibaSpace Λ p E) {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) : f x = 0 :=
  f.eq_zero_of_not_mem x hx

@[simp]
theorem mk_apply (f : ℝ → E) (h0 : ∀ x ∉ Set.Icc (0 : ℝ) 1, f x = 0)
    (hv : eWatermanShibaVariation Λ p f < ⊤) (x : ℝ) :
    (⟨f, h0, hv⟩ : WatermanShibaSpace Λ p E) x = f x := rfl

/-- Coercion of `WatermanShibaSpace.mk` to a function. -/
theorem coe_mk (f : ℝ → E) (h0 : ∀ x ∉ Set.Icc (0 : ℝ) 1, f x = 0)
    (hv : eWatermanShibaVariation Λ p f < ⊤) :
    ((⟨f, h0, hv⟩ : WatermanShibaSpace Λ p E) : ℝ → E) = f := rfl

/-- Every `f : WatermanShibaSpace Λ p E` has finite extended `p`-`Λ`-variation. -/
theorem eVariation_lt_top (f : WatermanShibaSpace Λ p E) : eWatermanShibaVariation Λ p f < ⊤ :=
  f.eVariation_lt_top'

/-- The extended `p`-`Λ`-variation of `f : WatermanShibaSpace Λ p E` is not `⊤`. -/
theorem eVariation_ne_top (f : WatermanShibaSpace Λ p E) : eWatermanShibaVariation Λ p f ≠ ⊤ :=
  f.eVariation_lt_top'.ne

/-- Real-valued `p`-`Λ`-variation `V_{Λ, p}(f) = (eWatermanShibaVariation Λ p f).toReal`. -/
def variation (f : WatermanShibaSpace Λ p E) : ℝ :=
  (eWatermanShibaVariation Λ p f).toReal

/-- Defining formula for `WatermanShibaSpace.variation`. -/
theorem variation_def (f : WatermanShibaSpace Λ p E) :
    f.variation = (eWatermanShibaVariation Λ p f).toReal := rfl

/-- The real-valued variation `f.variation` is nonnegative. -/
theorem variation_nonneg (f : WatermanShibaSpace Λ p E) : 0 ≤ f.variation :=
  ENNReal.toReal_nonneg

@[simp]
theorem ofReal_variation (f : WatermanShibaSpace Λ p E) :
    ENNReal.ofReal f.variation = eWatermanShibaVariation Λ p f :=
  ENNReal.ofReal_toReal f.eVariation_ne_top

instance instNorm : Norm (WatermanShibaSpace Λ p E) where
  norm f := ‖f 0‖ + f.variation

/-- Defining formula `‖f‖ = ‖f 0‖ + f.variation` for the Waterman--Shiba norm. -/
theorem norm_def (f : WatermanShibaSpace Λ p E) : ‖f‖ = ‖f 0‖ + f.variation := rfl

/-- The variation `f.variation` is bounded by `‖f‖`. -/
theorem variation_le_norm (f : WatermanShibaSpace Λ p E) : f.variation ≤ ‖f‖ :=
  le_add_of_nonneg_left (norm_nonneg _)

/-- The value norm `‖f 0‖` is bounded by `‖f‖`. -/
theorem norm_zero_le_norm (f : WatermanShibaSpace Λ p E) : ‖f 0‖ ≤ ‖f‖ :=
  le_add_of_nonneg_right f.variation_nonneg

end BasicAPI

section NegZero

variable {Λ : ℕ → ℝ} {p : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance instNeg : Neg (WatermanShibaSpace Λ p E) where
  neg f := ⟨-f, fun x hx ↦ by simp [hx],
    by rw [eWatermanShibaVariation_neg]; exact f.eVariation_lt_top⟩

@[simp]
theorem neg_apply (f : WatermanShibaSpace Λ p E) (x : ℝ) : (-f) x = -f x := rfl

@[simp]
theorem coe_neg (f : WatermanShibaSpace Λ p E) : ((-f : WatermanShibaSpace Λ p E) : ℝ → E) = -f :=
  rfl

end NegZero

section ZeroSMul

variable {Λ : ℕ → ℝ} {p : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [hp : Fact (1 ≤ p)]

private theorem hp0 : 0 < p := zero_lt_one.trans_le hp.out

instance instZero : Zero (WatermanShibaSpace Λ p E) where
  zero := ⟨0, fun _ _ ↦ rfl, by rw [eWatermanShibaVariation_zero Λ hp0]; exact ENNReal.zero_lt_top⟩

@[simp]
theorem zero_apply (x : ℝ) : (0 : WatermanShibaSpace Λ p E) x = 0 := rfl

@[simp]
theorem coe_zero : ((0 : WatermanShibaSpace Λ p E) : ℝ → E) = 0 := rfl

end ZeroSMul

section NormedSpace

variable {Λ : ℕ → ℝ} {p : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [hp : Fact (1 ≤ p)] [hΛ : Fact (∀ i, 0 < Λ i)]

instance instSMul : SMul ℝ (WatermanShibaSpace Λ p E) where
  smul c f := ⟨c • (f : ℝ → E),
    fun x hx ↦ by simp [hx],
    by
      rw [eWatermanShibaVariation_smul hΛ.out hp0 c f]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.eVariation_lt_top⟩

@[simp]
theorem smul_apply (c : ℝ) (f : WatermanShibaSpace Λ p E) (x : ℝ) : (c • f) x = c • f x := rfl

@[simp]
theorem coe_smul (c : ℝ) (f : WatermanShibaSpace Λ p E) :
    ((c • f : WatermanShibaSpace Λ p E) : ℝ → E) = c • (f : ℝ → E) := rfl

instance instAdd : Add (WatermanShibaSpace Λ p E) where
  add f g := ⟨f + g,
    fun x hx ↦ by simp [hx],
    lt_of_le_of_lt (eWatermanShibaVariation_add_le hΛ.out hp.out f g)
      (ENNReal.add_lt_top.mpr ⟨f.eVariation_lt_top, g.eVariation_lt_top⟩)⟩

@[simp]
theorem add_apply (f g : WatermanShibaSpace Λ p E) (x : ℝ) : (f + g) x = f x + g x := rfl

@[simp]
theorem coe_add (f g : WatermanShibaSpace Λ p E) :
    ((f + g : WatermanShibaSpace Λ p E) : ℝ → E) = (f : ℝ → E) + g := rfl

instance instSub : Sub (WatermanShibaSpace Λ p E) where
  sub f g := ⟨f - g,
    fun x hx ↦ by simp [hx],
    by
      have hsub : ((f : ℝ → E) - g) = (f : ℝ → E) + (-g) := sub_eq_add_neg _ _
      rw [hsub]
      refine lt_of_le_of_lt (eWatermanShibaVariation_add_le hΛ.out hp.out f (-g)) ?_
      rw [eWatermanShibaVariation_neg]
      exact ENNReal.add_lt_top.mpr ⟨f.eVariation_lt_top, g.eVariation_lt_top⟩⟩

@[simp]
theorem sub_apply (f g : WatermanShibaSpace Λ p E) (x : ℝ) : (f - g) x = f x - g x := rfl

@[simp]
theorem coe_sub (f g : WatermanShibaSpace Λ p E) :
    ((f - g : WatermanShibaSpace Λ p E) : ℝ → E) = (f : ℝ → E) - g := rfl

instance instAddCommGroup : AddCommGroup (WatermanShibaSpace Λ p E) where
  add_assoc a b c := ext fun x ↦ add_assoc (a x) (b x) (c x)
  zero_add a := ext fun x ↦ zero_add (a x)
  add_zero a := ext fun x ↦ add_zero (a x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext fun x ↦ neg_add_cancel (a x)
  add_comm a b := ext fun x ↦ add_comm (a x) (b x)
  sub_eq_add_neg a b := ext fun x ↦ sub_eq_add_neg (a x) (b x)

instance instModule : Module ℝ (WatermanShibaSpace Λ p E) where
  one_smul a := ext fun x ↦ one_smul ℝ (a x)
  mul_smul c d a := ext fun x ↦ mul_smul c d (a x)
  smul_zero _ := ext fun _ ↦ by simp
  smul_add c a b := ext fun x ↦ smul_add c (a x) (b x)
  add_smul c d a := ext fun x ↦ add_smul c d (a x)
  zero_smul a := ext fun x ↦ zero_smul ℝ (a x)

/-- Pointwise bound `‖f x‖ ≤ max 1 ((Λ 0) ^ (1 / p)) * ‖f‖` for every `x : ℝ`. -/
theorem norm_apply_le_norm (f : WatermanShibaSpace Λ p E) (x : ℝ) :
    ‖f x‖ ≤ max 1 ((Λ 0) ^ (1 / p)) * ‖f‖ := by
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · have hb := norm_le_norm_zero_add_toReal (hΛ.out 0) hp0 f.eVariation_ne_top hx
    have h1 : (1 : ℝ) ≤ max 1 ((Λ 0) ^ (1 / p)) := le_max_left _ _
    have h2 : (Λ 0) ^ (1 / p) ≤ max 1 ((Λ 0) ^ (1 / p)) := le_max_right _ _
    calc
      ‖f x‖ ≤ ‖f 0‖ + (Λ 0) ^ (1 / p) * f.variation := hb
      _ ≤ max 1 ((Λ 0) ^ (1 / p)) * ‖f 0‖ + max 1 ((Λ 0) ^ (1 / p)) * f.variation := by
        gcongr
        · exact le_mul_of_one_le_left (norm_nonneg _) h1
        · exact f.variation_nonneg
      _ = max 1 ((Λ 0) ^ (1 / p)) * ‖f‖ := by rw [← mul_add, norm_def]
  · rw [f.apply_eq_zero_of_not_mem hx, norm_zero]
    exact mul_nonneg (le_trans zero_le_one (le_max_left _ _))
      (add_nonneg (norm_nonneg _) f.variation_nonneg)

instance instNormedAddCommGroup : NormedAddCommGroup (WatermanShibaSpace Λ p E) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ ‖f‖
      map_zero' := by simp [norm_def, variation_def, eWatermanShibaVariation_zero Λ hp0]
      add_le' := fun f g ↦ by
        have hv : (f + g).variation ≤ f.variation + g.variation := by
          rw [variation_def, variation_def, variation_def,
            ← ENNReal.toReal_add f.eVariation_ne_top g.eVariation_ne_top]
          exact ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨f.eVariation_ne_top, g.eVariation_ne_top⟩)
            (eWatermanShibaVariation_add_le hΛ.out hp.out f g)
        calc
          ‖f + g‖ = ‖f 0 + g 0‖ + (f + g).variation := norm_def _
          _ ≤ (‖f 0‖ + ‖g 0‖) + (f.variation + g.variation) := add_le_add (norm_add_le _ _) hv
          _ = ‖f‖ + ‖g‖ := by simp only [norm_def]; ring
      neg' := fun f ↦ by
        simp only [norm_def, neg_apply, norm_neg, variation_def, coe_neg,
          eWatermanShibaVariation_neg]
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        rw [norm_def] at hf
        have h0 : ‖f 0‖ = 0 := le_antisymm
          (by linarith [f.variation_nonneg]) (norm_nonneg _)
        have hv : f.variation = 0 := le_antisymm
          (by linarith [norm_nonneg (f 0)]) f.variation_nonneg
        have hev : eWatermanShibaVariation Λ p f = 0 := by
          rw [← f.ofReal_variation, hv, ENNReal.ofReal_zero]
        ext x
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · exact eq_zero_of_eWatermanShibaVariation_eq_zero (hΛ.out 0) hp0 hev
            (norm_eq_zero.mp h0) hx
        · exact f.apply_eq_zero_of_not_mem hx }

instance instNormedSpace : NormedSpace ℝ (WatermanShibaSpace Λ p E) where
  norm_smul_le c f := by
    have hv : (c • f).variation = |c| * f.variation := by
      rw [variation_def, coe_smul, eWatermanShibaVariation_smul hΛ.out hp0 c f,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c), variation_def]
    exact le_of_eq (by simp only [norm_def, smul_apply, norm_smul, Real.norm_eq_abs, hv, mul_add])

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℝ} {l : ι → ℝ}
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 (l i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, g i m) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Completeness of `WatermanShibaSpace Λ p E` when `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (WatermanShibaSpace Λ p E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have h_pt_cauchy : ∀ x : ℝ, CauchySeq (fun k ↦ u k x) := by
    intro x
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    let C : ℝ := max 1 ((Λ 0) ^ (1 / p))
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨N, hN⟩ := hu (ε / C) (div_pos hε hC)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbound := norm_apply_le_norm (u m - u n) x
    have hdist : ‖u m - u n‖ < ε / C := by simpa [dist_eq_norm] using hN m hm n hn
    rw [dist_eq_norm]
    calc
      ‖u m x - u n x‖ = ‖(u m - u n) x‖ := rfl
      _ ≤ C * ‖u m - u n‖ := hbound
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC
      _ = ε := mul_div_cancel₀ _ hC.ne'
  choose f hf using fun x ↦ cauchySeq_tendsto_of_complete (h_pt_cauchy x)
  have hf0 : ∀ x ∉ Set.Icc (0 : ℝ) 1, f x = 0 := by
    intro x hx
    have hconst : (fun k ↦ u k x) = fun _ ↦ (0 : E) :=
      funext fun k ↦ (u k).apply_eq_zero_of_not_mem hx
    exact tendsto_nhds_unique (hf x) (hconst ▸ tendsto_const_nhds)
  have h_var_cauchy : ∀ ε > 0, ∃ N, ∀ k ≥ N,
      eWatermanShibaVariation Λ p ((u k : ℝ → E) - f) ≤ ENNReal.ofReal ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [eWatermanShibaVariation_le_ofReal_iff hε.le]
    intro n I
    let F : ℕ → ℝ := fun m ↦
      (∑ i : Fin n, ‖(u k - u m) (I.hi i) - (u k - u m) (I.lo i)‖ ^ p / Λ i) ^ (1 / p)
    have hF_lim : Tendsto F atTop
        (𝓝 ((∑ i : Fin n,
          ‖((u k : ℝ → E) - f) (I.hi i) - ((u k : ℝ → E) - f) (I.lo i)‖ ^ p / Λ i) ^ (1 / p))) := by
      refine Tendsto.rpow_const
        (tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_) (Or.inr (one_div_nonneg.mpr hp0.le))
      refine Tendsto.div_const (Tendsto.rpow_const (Tendsto.norm ?_) (Or.inr hp0.le)) _
      exact (tendsto_const_nhds.sub (hf (I.hi i))).sub (tendsto_const_nhds.sub (hf (I.lo i)))
    have hF_le : ∀ᶠ m in atTop, F m ≤ ε := by
      rw [eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      have h1 : ENNReal.ofReal (F m) ≤ eWatermanShibaVariation Λ p (u k - u m) :=
        interval_sum_le_eWatermanShibaVariation Λ p (u k - u m) I
      have h2 : F m ≤ (u k - u m).variation :=
        (ENNReal.ofReal_le_iff_le_toReal (u k - u m).eVariation_ne_top).mp h1
      have h3 : ‖u k - u m‖ < ε := by simpa [dist_eq_norm] using hN k hk m hm
      exact h2.trans ((variation_le_norm _).trans h3.le)
    exact le_of_tendsto hF_lim hF_le
  have hf_var : eWatermanShibaVariation Λ p f < ⊤ := by
    obtain ⟨N, hN⟩ := h_var_cauchy 1 zero_lt_one
    have hdecomp : f = (u N : ℝ → E) + (f - (u N : ℝ → E)) := by abel
    rw [hdecomp]
    refine lt_of_le_of_lt (eWatermanShibaVariation_add_le hΛ.out hp.out _ _) ?_
    refine ENNReal.add_lt_top.mpr ⟨(u N).eVariation_lt_top, ?_⟩
    have hneg : (f - (u N : ℝ → E)) = -((u N : ℝ → E) - f) := by abel
    rw [hneg, eWatermanShibaVariation_neg]
    exact lt_of_le_of_lt (hN N le_rfl) ENNReal.ofReal_lt_top
  let fSpace : WatermanShibaSpace Λ p E := ⟨f, hf0, hf_var⟩
  refine ⟨fSpace, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hf 0)) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := h_var_cauchy (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have h0 : (u k - fSpace) 0 = u k 0 - f 0 := rfl
  rw [dist_eq_norm, norm_def, h0]
  have h1 : ‖u k 0 - f 0‖ < ε / 2 := by simpa [dist_eq_norm] using hN₁ k (le_of_max_le_left hk)
  have h2 : (u k - fSpace).variation ≤ ε / 2 := by
    rw [variation_def, coe_sub]
    calc
      (eWatermanShibaVariation Λ p ((u k : ℝ → E) - (fSpace : ℝ → E))).toReal
          ≤ (ENNReal.ofReal (ε / 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN₂ k (le_of_max_le_right hk))
      _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
  linarith

/-- Canonical continuous linear equivalence between `WatermanShibaSpace Λ p E` and the
normalized space `WatermanShibaSpace (fun i ↦ Λ i / Λ 0) p E`. -/
def rescaledEquiv :
    have : Fact (∀ i, 0 < Λ i / Λ 0) := ⟨fun i ↦ div_pos (hΛ.out i) (hΛ.out 0)⟩
    WatermanShibaSpace Λ p E ≃L[ℝ] WatermanShibaSpace (fun i ↦ Λ i / Λ 0) p E := by
  let _instΛ' : Fact (∀ i, 0 < Λ i / Λ 0) := ⟨fun i ↦ div_pos (hΛ.out i) (hΛ.out 0)⟩
  have hΛ0 : 0 < Λ 0 := hΛ.out 0
  have hc_pos : 0 < (Λ 0) ^ (1 / p) := Real.rpow_pos_of_pos hΛ0 _
  have hc_inv_pos : 0 < (Λ 0) ^ (-(1 / p)) := Real.rpow_pos_of_pos hΛ0 _
  let toLin : WatermanShibaSpace Λ p E →ₗ[ℝ] WatermanShibaSpace (fun i ↦ Λ i / Λ 0) p E :=
    { toFun := fun f ↦ ⟨f, fun x hx ↦ f.apply_eq_zero_of_not_mem hx, by
        rw [eWatermanShibaVariation_div_const hΛ.out hΛ0 p]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.eVariation_lt_top⟩
      map_add' := fun f g ↦ by ext x; simp
      map_smul' := fun c f ↦ by ext x; simp }
  let invLin : WatermanShibaSpace (fun i ↦ Λ i / Λ 0) p E →ₗ[ℝ] WatermanShibaSpace Λ p E :=
    { toFun := fun g ↦ ⟨g, fun x hx ↦ g.apply_eq_zero_of_not_mem hx, by
        have h := eWatermanShibaVariation_div_const hΛ.out hΛ0 p g
        have hmul : ENNReal.ofReal ((Λ 0) ^ (-(1 / p))) *
            eWatermanShibaVariation (fun i ↦ Λ i / Λ 0) p g < ⊤ :=
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top g.eVariation_lt_top
        rw [h, ← mul_assoc, ← ENNReal.ofReal_mul hc_inv_pos.le,
          ← Real.rpow_add hΛ0, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hmul
        exact hmul⟩
      map_add' := fun f g ↦ by ext x; simp
      map_smul' := fun c f ↦ by ext x; simp }
  have h_to_bound : ∀ f, ‖toLin f‖ ≤ max 1 ((Λ 0) ^ (1 / p)) * ‖f‖ := by
    intro f
    change ‖f 0‖ + (eWatermanShibaVariation (fun i ↦ Λ i / Λ 0) p f).toReal ≤
      max 1 ((Λ 0) ^ (1 / p)) * (‖f 0‖ + f.variation)
    rw [eWatermanShibaVariation_div_const hΛ.out hΛ0 p, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc_pos.le, ← variation_def]
    have h1 : (1 : ℝ) ≤ max 1 ((Λ 0) ^ (1 / p)) := le_max_left _ _
    have h2 : (Λ 0) ^ (1 / p) ≤ max 1 ((Λ 0) ^ (1 / p)) := le_max_right _ _
    calc
      ‖f 0‖ + (Λ 0) ^ (1 / p) * f.variation
          ≤ max 1 ((Λ 0) ^ (1 / p)) * ‖f 0‖ + max 1 ((Λ 0) ^ (1 / p)) * f.variation := by
            gcongr
            · exact le_mul_of_one_le_left (norm_nonneg _) h1
            · exact f.variation_nonneg
      _ = max 1 ((Λ 0) ^ (1 / p)) * (‖f 0‖ + f.variation) := by ring
  have h_inv_bound : ∀ g, ‖invLin g‖ ≤ max 1 ((Λ 0) ^ (-(1 / p))) * ‖g‖ := by
    intro g
    have h := eWatermanShibaVariation_div_const hΛ.out hΛ0 p g
    have hv : (eWatermanShibaVariation Λ p g).toReal =
        (Λ 0) ^ (-(1 / p)) * g.variation := by
      have h2 : ENNReal.ofReal ((Λ 0) ^ (-(1 / p))) *
          eWatermanShibaVariation (fun i ↦ Λ i / Λ 0) p g =
          eWatermanShibaVariation Λ p g := by
        rw [h, ← mul_assoc, ← ENNReal.ofReal_mul hc_inv_pos.le,
          ← Real.rpow_add hΛ0, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      rw [← h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_inv_pos.le, variation_def]
    change ‖g 0‖ + (eWatermanShibaVariation Λ p g).toReal ≤
      max 1 ((Λ 0) ^ (-(1 / p))) * (‖g 0‖ + g.variation)
    rw [hv]
    have h1 : (1 : ℝ) ≤ max 1 ((Λ 0) ^ (-(1 / p))) := le_max_left _ _
    have h2 : (Λ 0) ^ (-(1 / p)) ≤ max 1 ((Λ 0) ^ (-(1 / p))) := le_max_right _ _
    calc
      ‖g 0‖ + (Λ 0) ^ (-(1 / p)) * g.variation
          ≤ max 1 ((Λ 0) ^ (-(1 / p))) * ‖g 0‖ +
              max 1 ((Λ 0) ^ (-(1 / p))) * g.variation := by
            gcongr
            · exact le_mul_of_one_le_left (norm_nonneg _) h1
            · exact g.variation_nonneg
      _ = max 1 ((Λ 0) ^ (-(1 / p))) * (‖g 0‖ + g.variation) := by ring
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap toLin invLin
        (by ext g x; rfl) (by ext f x; rfl)
      continuous_toFun := (toLin.mkContinuous (max 1 ((Λ 0) ^ (1 / p))) h_to_bound).continuous
      continuous_invFun :=
        (invLin.mkContinuous (max 1 ((Λ 0) ^ (-(1 / p)))) h_inv_bound).continuous }

end NormedSpace

end WatermanShibaSpace

end WatermanShiba
