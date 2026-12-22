module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Centered Fourth-Moment Inequality and Hsu–Robbins Complete Convergence

This module formalizes the centered fourth-moment inequality for finite sums of mutually independent
random variables together with the Hsu–Robbins complete convergence theorem (Hsu and Robbins,
*Proc. Natl. Acad. Sci. USA* 33 (1947), 25–31), its Borel–Cantelli strong law corollary, a
nontrivial Rademacher witness, and a sharp heavy-tailed counterexample showing that finite first
moment without finite second moment fails complete convergence.

## Main declarations

- `ProbabilityTheory.integral_sum_range_sq_eq`, `ProbabilityTheory.integral_sum_pow_four_le`:
  centered second-moment identity and fourth-moment inequality for independent partial sums.
- `ProbabilityTheory.summable_mul_measureReal_abs_gt_of_memLp_two`: weighted linear tail-probability
  summability under `MemLp Z 2 μ`.
- `ProbabilityTheory.summable_measureReal_abs_avg_gt_of_integral_eq_zero`,
  `ProbabilityTheory.summable_measureReal_abs_avg_ge_of_integral_eq_zero`,
  `ProbabilityTheory.summable_measureReal_abs_avg_sub_gt`,
  `ProbabilityTheory.summable_measureReal_abs_avg_sub_ge`,
  `ProbabilityTheory.tsum_measure_abs_avg_sub_gt_lt_top`,
  `ProbabilityTheory.tsum_measure_abs_avg_sub_ge_lt_top`: Hsu–Robbins complete convergence theorems.
- `ProbabilityTheory.tendsto_avg_ae_of_summable_measureReal`,
  `ProbabilityTheory.tendsto_avg_ae_of_memLp_two`: Borel–Cantelli strong law corollaries.
- `ProbabilityTheory.exists_nontrivial_hsu_robbins_witness`,
  `ProbabilityTheory.exists_integrable_not_summable_complete_convergence`: Rademacher witness and
  $L^2$-sharpness counterexample.

## References

* Yousef Oleyaeimotlagh, Taposh Banerjee, Ahmad Taha, Eugene John, *Quickest Change Detection in
  Statistically Periodic Processes with Unknown Post-Change Distribution*, arXiv:2303.02826
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section FourthMomentInequality

private lemma indepFun_sum_range_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : iIndepFun Y μ) {k : ℕ} (hm : ∀ j < k + 1, AEMeasurable (Y j) μ) :
    IndepFun (fun ω ↦ ∑ j ∈ Finset.range k, Y j ω) (Y k) μ := by
  let Z : Fin (k + 1) → Ω → ℝ := fun i ↦ Y i.val
  let s : Finset (Fin (k + 1)) := Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩
  have hind := (hY.precomp Fin.val_injective).indepFun_finsetSum_of_notMem₀
    (f := Z) (fun i ↦ hm i.val i.isLt) (show Fin.last k ∉ s by simp [s])
  have hsum_eq : (∑ j ∈ s, Z j) = fun ω ↦ ∑ j ∈ Finset.range k, Y j ω := by
    ext ω
    simp only [Finset.sum_apply, s, Finset.sum_map, Function.Embedding.coeFn_mk, Z,
      Fin.val_castSucc]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ Y j ω) k
  simpa [hsum_eq, Z] using hind

private lemma integrable_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {q : ℝ≥0∞} (hf : MemLp f q μ) {p : ℕ} (hp0 : p ≠ 0)
    (hpq : (p : ℝ≥0∞) ≤ q) : Integrable (fun ω ↦ (f ω) ^ p) μ :=
  ((hf.mono_exponent hpq).integrable_norm_pow hp0).mono' (hf.aestronglyMeasurable.pow p)
    (Eventually.of_forall fun ω ↦ by rw [norm_pow])

private lemma memLp_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} {p : ℝ≥0∞} {n : ℕ} (hLp : ∀ k < n, MemLp (Y k) p μ) :
    MemLp (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω) p μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hLp j (Nat.lt_succ_of_lt hj)).add (hLp k (Nat.lt_succ_self k))

private lemma integral_sum_range_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ}
    (hLp : ∀ k < n, MemLp (Y k) p μ) (hmean : ∀ k < n, ∫ ω, Y k ω ∂μ = 0) :
    ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ∂μ = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hS : Integrable (fun ω ↦ ∑ j ∈ Finset.range k, Y j ω) μ := memLp_one_iff_integrable.mp
      ((memLp_sum_range fun j hj ↦ hLp j (Nat.lt_succ_of_lt hj)).mono_exponent hp)
    have hYk : Integrable (Y k) μ :=
      memLp_one_iff_integrable.mp ((hLp k (Nat.lt_succ_self k)).mono_exponent hp)
    simp_rw [Finset.sum_range_succ]
    rw [integral_add hS hYk, ih (fun j hj ↦ hLp j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hmean j (Nat.lt_succ_of_lt hj)), hmean k (Nat.lt_succ_self k), add_zero]

/-- Second-moment additivity for prefix sums of mutually independent centered `L²` random variables
on a probability space. -/
theorem integral_sum_range_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {n : ℕ} (hY : iIndepFun Y μ)
    (hLp : ∀ k < n, MemLp (Y k) 2 μ) (hmean : ∀ k < n, ∫ ω, Y k ω ∂μ = 0) :
    ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ 2 ∂μ = ∑ k ∈ Finset.range n, ∫ ω, (Y k ω) ^ 2 ∂μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hLp_k : ∀ j < k, MemLp (Y j) 2 μ := fun j hj ↦ hLp j (Nat.lt_succ_of_lt hj)
    have hmean_k : ∀ j < k, ∫ ω, Y j ω ∂μ = 0 := fun j hj ↦ hmean j (Nat.lt_succ_of_lt hj)
    let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range k, Y j ω
    have hS_L2 : MemLp S 2 μ := memLp_sum_range hLp_k
    have hY_L2 : MemLp (Y k) 2 μ := hLp k (Nat.lt_succ_self k)
    have hind : IndepFun S (Y k) μ := indepFun_sum_range_of_iIndepFun hY fun j hj ↦
      (hLp j hj).aestronglyMeasurable.aemeasurable
    have hSY_int : Integrable (fun ω ↦ S ω * Y k ω) μ := hind.integrable_mul
      (memLp_one_iff_integrable.mp (hS_L2.mono_exponent (by norm_num)))
      (memLp_one_iff_integrable.mp (hY_L2.mono_exponent (by norm_num)))
    have hSY_zero : ∫ ω, S ω * Y k ω ∂μ = 0 := by
      rw [hind.integral_fun_mul_eq_mul_integral hS_L2.aestronglyMeasurable
        hY_L2.aestronglyMeasurable, hmean k (Nat.lt_succ_self k), mul_zero]
    have h12 : Integrable (fun ω ↦ (S ω) ^ 2 + 2 * (S ω * Y k ω)) μ :=
      hS_L2.integrable_sq.add (hSY_int.const_mul 2)
    rw [show (fun ω ↦ (∑ j ∈ Finset.range (k + 1), Y j ω) ^ 2) =
        fun ω ↦ ((S ω) ^ 2 + 2 * (S ω * Y k ω)) + (Y k ω) ^ 2 by
      ext ω; simp only [Finset.sum_range_succ, S]; ring,
      integral_add h12 hY_L2.integrable_sq,
      integral_add hS_L2.integrable_sq (hSY_int.const_mul 2), integral_const_mul, hSY_zero,
      mul_zero, add_zero, ih hLp_k hmean_k, Finset.sum_range_succ]

/-- Centered fourth-moment inequality for prefix sums of mutually independent `L⁴` random variables
on a probability space:
`∫ (∑ k < n, Y k)^4 ∂μ ≤ (∑ k < n, ∫ (Y k)^4 ∂μ) + 3 * (∑ k < n, ∫ (Y k)^2 ∂μ)^2`. -/
theorem integral_sum_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {n : ℕ} (hY : iIndepFun Y μ)
    (hLp : ∀ k < n, MemLp (Y k) 4 μ) (hmean : ∀ k < n, ∫ ω, Y k ω ∂μ = 0) :
    ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ 4 ∂μ ≤
      (∑ k ∈ Finset.range n, ∫ ω, (Y k ω) ^ 4 ∂μ) +
        3 * (∑ k ∈ Finset.range n, ∫ ω, (Y k ω) ^ 2 ∂μ) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hLp_k : ∀ j < k, MemLp (Y j) 4 μ := fun j hj ↦ hLp j (Nat.lt_succ_of_lt hj)
    have hmean_k : ∀ j < k, ∫ ω, Y j ω ∂μ = 0 := fun j hj ↦ hmean j (Nat.lt_succ_of_lt hj)
    let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range k, Y j ω
    have hS_L4 : MemLp S 4 μ := memLp_sum_range hLp_k
    have hY_L4 : MemLp (Y k) 4 μ := hLp k (Nat.lt_succ_self k)
    have hind : IndepFun S (Y k) μ := indepFun_sum_range_of_iIndepFun hY fun j hj ↦
      (hLp j hj).aestronglyMeasurable.aemeasurable
    have hSp (p : ℕ) (hp0 : p ≠ 0) (hp4 : (p : ℝ≥0∞) ≤ 4) := integrable_pow_of_memLp hS_L4 hp0 hp4
    have hYp (p : ℕ) (hp0 : p ≠ 0) (hp4 : (p : ℝ≥0∞) ≤ 4) := integrable_pow_of_memLp hY_L4 hp0 hp4
    have hind31 : IndepFun (fun ω ↦ (S ω) ^ 3) (Y k) μ :=
      hind.comp (continuous_pow 3).measurable measurable_id
    have hind22 : IndepFun (fun ω ↦ (S ω) ^ 2) (fun ω ↦ (Y k ω) ^ 2) μ :=
      hind.comp (continuous_pow 2).measurable (continuous_pow 2).measurable
    have hind13 : IndepFun S (fun ω ↦ (Y k ω) ^ 3) μ :=
      hind.comp measurable_id (continuous_pow 3).measurable
    have hi31 : Integrable (fun ω ↦ (S ω) ^ 3 * Y k ω) μ := hind31.integrable_mul
      (hSp 3 (by decide) (by norm_num)) (by simpa using hYp 1 one_ne_zero (by norm_num))
    have hi22 : Integrable (fun ω ↦ (S ω) ^ 2 * (Y k ω) ^ 2) μ :=
      hind22.integrable_mul (hSp 2 (by decide) (by norm_num)) (hYp 2 (by decide) (by norm_num))
    have hi13 : Integrable (fun ω ↦ S ω * (Y k ω) ^ 3) μ := hind13.integrable_mul
      (by simpa using hSp 1 one_ne_zero (by norm_num)) (hYp 3 (by decide) (by norm_num))
    have hm31 : ∫ ω, (S ω) ^ 3 * Y k ω ∂μ = 0 := by
      rw [hind31.integral_fun_mul_eq_mul_integral (hS_L4.aestronglyMeasurable.pow 3)
        hY_L4.aestronglyMeasurable, hmean k (Nat.lt_succ_self k), mul_zero]
    have hm13 : ∫ ω, S ω * (Y k ω) ^ 3 ∂μ = 0 := by
      rw [hind13.integral_fun_mul_eq_mul_integral hS_L4.aestronglyMeasurable
        (hY_L4.aestronglyMeasurable.pow 3)]
      change (∫ ω, S ω ∂μ) * (∫ ω, (Y k ω) ^ 3 ∂μ) = 0
      rw [integral_sum_range_eq_zero (by norm_num) hLp_k hmean_k, zero_mul]
    have hm22 : ∫ ω, (S ω) ^ 2 * (Y k ω) ^ 2 ∂μ =
        (∑ j ∈ Finset.range k, ∫ ω, (Y j ω) ^ 2 ∂μ) * ∫ ω, (Y k ω) ^ 2 ∂μ := by
      rw [hind22.integral_fun_mul_eq_mul_integral (hS_L4.aestronglyMeasurable.pow 2)
        (hY_L4.aestronglyMeasurable.pow 2)]
      change (∫ ω, (S ω) ^ 2 ∂μ) * (∫ ω, (Y k ω) ^ 2 ∂μ) = _
      rw [integral_sum_range_sq_eq hY
        (fun j hj ↦ (hLp_k j hj).mono_exponent (by norm_num)) hmean_k]
    have hS4 := hSp 4 (by decide) le_rfl
    have hintA : Integrable (fun ω ↦ (S ω) ^ 4 + 4 * ((S ω) ^ 3 * Y k ω)) μ :=
      hS4.add (hi31.const_mul 4)
    have hintB : Integrable (fun ω ↦ 6 * ((S ω) ^ 2 * (Y k ω) ^ 2) + 4 * (S ω * (Y k ω) ^ 3)) μ :=
      (hi22.const_mul 6).add (hi13.const_mul 4)
    have hintAB : Integrable (fun ω ↦ ((S ω) ^ 4 + 4 * ((S ω) ^ 3 * Y k ω)) +
        (6 * ((S ω) ^ 2 * (Y k ω) ^ 2) + 4 * (S ω * (Y k ω) ^ 3))) μ := hintA.add hintB
    rw [show (fun ω ↦ (∑ j ∈ Finset.range (k + 1), Y j ω) ^ 4) =
        fun ω ↦ (((S ω) ^ 4 + 4 * ((S ω) ^ 3 * Y k ω)) +
          (6 * ((S ω) ^ 2 * (Y k ω) ^ 2) + 4 * (S ω * (Y k ω) ^ 3))) + (Y k ω) ^ 4 by
      ext ω; simp only [Finset.sum_range_succ, S]; ring,
      integral_add hintAB (hYp 4 (by decide) le_rfl), integral_add hintA hintB,
      integral_add hS4 (hi31.const_mul 4), integral_add (hi22.const_mul 6) (hi13.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul, hm31, hm13, hm22]
    have hv_nn : 0 ≤ ∫ ω, (Y k ω) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (Y k ω)
    have h_ih := ih hLp_k hmean_k
    simp only [Finset.sum_range_succ]; nlinarith [sq_nonneg (∫ ω, (Y k ω) ^ 2 ∂μ)]

end FourthMomentInequality

section HsuRobbinsCompleteConvergence

private def truncAt (B x : ℝ) : ℝ := Set.indicator (Set.Icc (-B) B) id x

private lemma measurable_truncAt (B : ℝ) : Measurable (truncAt B) :=
  measurable_id.indicator measurableSet_Icc

private lemma truncAt_eq_ite (B x : ℝ) : truncAt B x = if |x| ≤ B then x else 0 := by
  simp [truncAt, Set.indicator, abs_le]

private lemma abs_truncAt_le_self (B x : ℝ) : |truncAt B x| ≤ |x| := by
  rw [truncAt_eq_ite]; split_ifs <;> simp

private lemma abs_truncAt_le_bound {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |truncAt B x| ≤ B := by
  rw [truncAt_eq_ite]
  split_ifs with h
  · exact h
  · simpa using hB

private lemma sum_range_inv_cube_shift_le {K : ℕ} (hK : 1 ≤ K) (m : ℕ) :
    ∑ j ∈ Finset.range m, ((((K + j : ℕ) : ℝ) + 1) ^ 3)⁻¹ ≤ ((K : ℝ) ^ 2)⁻¹ := by
  have hstep (n : ℕ) (hn : 1 ≤ n) :
      (((n : ℝ) + 1) ^ 3)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ - (((n : ℝ) + 1) ^ 2)⁻¹ := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [inv_sub_inv (by positivity) (by positivity), inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n : ℝ)]
  have htele (j : ℕ) : ∑ i ∈ Finset.range j,
      ((((K + i : ℕ) : ℝ) ^ 2)⁻¹ - ((((K + i : ℕ) : ℝ) + 1) ^ 2)⁻¹) =
        ((K : ℝ) ^ 2)⁻¹ - (((K + j : ℕ) : ℝ) ^ 2)⁻¹ := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  calc
    ∑ j ∈ Finset.range m, ((((K + j : ℕ) : ℝ) + 1) ^ 3)⁻¹
      ≤ ∑ j ∈ Finset.range m, ((((K + j : ℕ) : ℝ) ^ 2)⁻¹ - ((((K + j : ℕ) : ℝ) + 1) ^ 2)⁻¹) :=
        Finset.sum_le_sum fun j _ ↦ hstep (K + j) (by omega)
    _ = ((K : ℝ) ^ 2)⁻¹ - (((K + m : ℕ) : ℝ) ^ 2)⁻¹ := htele m
    _ ≤ ((K : ℝ) ^ 2)⁻¹ := sub_le_self _ (by positivity)

private lemma sum_range_trunc_pow_four_le (z : ℝ) (L : ℕ) :
    ∑ n ∈ Finset.range L, ((n + 1 : ℝ) ^ 3)⁻¹ * (truncAt (n + 1 : ℝ) z) ^ 4 ≤ 4 * z ^ 2 := by
  have hz_abs (n : ℕ) : (truncAt (n + 1 : ℝ) z) ^ 4 = if |z| ≤ (n + 1 : ℝ) then z ^ 4 else 0 := by
    rw [truncAt_eq_ite]; split_ifs <;> simp
  simp_rw [hz_abs, mul_ite, mul_zero]
  rcases le_or_gt |z| 1 with hz1 | hz1
  · rcases L with _ | m
    · rw [Finset.range_zero, Finset.sum_empty]; positivity
    · rw [Finset.sum_range_succ']
      have hz2 : z ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz1 2
      have hz4 : z ^ 4 ≤ z ^ 2 := by
        have h := mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz2)
        linarith [show z ^ 2 * (1 - z ^ 2) = z ^ 2 - z ^ 4 by ring]
      have h0 : (if |z| ≤ ((0 : ℕ) + 1 : ℝ) then (((0 : ℕ) + 1 : ℝ) ^ 3)⁻¹ * z ^ 4 else 0) ≤
          z ^ 2 := by split_ifs <;> [simpa using hz4; positivity]
      have htail : ∑ j ∈ Finset.range m,
          (if |z| ≤ ((j + 1 : ℕ) + 1 : ℝ) then (((j + 1 : ℕ) + 1 : ℝ) ^ 3)⁻¹ * z ^ 4 else 0) ≤
          z ^ 2 :=
        calc _ ≤ (∑ j ∈ Finset.range m, ((((1 + j : ℕ) : ℝ) + 1) ^ 3)⁻¹) * z ^ 4 := by
              rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [Nat.add_comm 1 j]; split_ifs <;> [exact le_rfl; positivity]
          _ ≤ (((1 : ℕ) : ℝ) ^ 2)⁻¹ * z ^ 4 :=
              mul_le_mul_of_nonneg_right (sum_range_inv_cube_shift_le le_rfl m) (by positivity)
          _ ≤ z ^ 2 := by simpa using hz4
      linarith [sq_nonneg z]
  · let K : ℕ := ⌈|z|⌉₊ - 1
    have hceil_ge : 2 ≤ ⌈|z|⌉₊ := by
      by_contra hlt
      linarith [Nat.le_ceil |z|,
        (by exact_mod_cast Nat.le_of_lt_succ (not_le.mp hlt) : (⌈|z|⌉₊ : ℝ) ≤ 1)]
    have hK1 : 1 ≤ K := by omega
    have hvanish (n : ℕ) (hn : n < K) : ¬ |z| ≤ (n + 1 : ℝ) := fun hle ↦ by
      have hnK : (n + 1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
      have hK_cast : (K : ℝ) + 1 = (⌈|z|⌉₊ : ℝ) := by exact_mod_cast (show K + 1 = ⌈|z|⌉₊ by omega)
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ |z|)]
    rcases le_or_gt L K with hLK | hKL
    · rw [Finset.sum_eq_zero fun n hn ↦ by
        simp [hvanish n ((Finset.mem_range.mp hn).trans_le hLK)]]
      positivity
    · rw [show L = K + (L - K) from (Nat.add_sub_of_le hKL.le).symm, Finset.sum_range_add,
        Finset.sum_eq_zero fun n hn ↦ by simp [hvanish n (Finset.mem_range.mp hn)], zero_add]
      have hz_le : |z| ≤ 2 * (K : ℝ) :=
        (Nat.le_ceil |z|).trans (by exact_mod_cast (show ⌈|z|⌉₊ ≤ 2 * K by omega))
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
      have hsq : z ^ 2 / 4 ≤ (K : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) (show |z| / 2 ≤ (K : ℝ) by linarith) 2
        linarith [show (|z| / 2) ^ 2 = z ^ 2 / 4 by rw [div_pow, sq_abs]; norm_num]
      calc ∑ j ∈ Finset.range (L - K),
            (if |z| ≤ ((K + j : ℕ) + 1 : ℝ) then (((K + j : ℕ) + 1 : ℝ) ^ 3)⁻¹ * z ^ 4 else 0)
          ≤ (∑ j ∈ Finset.range (L - K), ((((K + j : ℕ) : ℝ) + 1) ^ 3)⁻¹) * z ^ 4 := by
            rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs <;> [exact le_rfl; positivity]
        _ ≤ ((K : ℝ) ^ 2)⁻¹ * z ^ 4 :=
            mul_le_mul_of_nonneg_right (sum_range_inv_cube_shift_le hK1 (L - K)) (by positivity)
        _ ≤ 4 * z ^ 2 := by rw [inv_mul_le_iff₀ (by positivity)]; nlinarith [sq_nonneg z]

private lemma summable_inv_cube_mul_integral_trunc_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 3)⁻¹ * ∫ ω, (truncAt (n + 1 : ℝ) (Z ω)) ^ 4 ∂μ) := by
  have hZ_aem : AEMeasurable Z μ := hZ.aestronglyMeasurable.aemeasurable
  let W : Ω → ℝ := hZ_aem.mk Z
  have hW_meas : Measurable W := hZ_aem.measurable_mk
  have hW_L2 : MemLp W 2 μ := hZ.ae_eq hZ_aem.ae_eq_mk
  have h_eq (n : ℕ) : ∫ ω, (truncAt (n + 1 : ℝ) (Z ω)) ^ 4 ∂μ =
      ∫ ω, (truncAt (n + 1 : ℝ) (W ω)) ^ 4 ∂μ :=
    integral_congr_ae (hZ_aem.ae_eq_mk.mono fun ω hω ↦ by dsimp only; rw [hω])
  simp_rw [h_eq]
  let g : ℕ → Ω → ℝ := fun n ω ↦ ((n + 1 : ℝ) ^ 3)⁻¹ * (truncAt (n + 1 : ℝ) (W ω)) ^ 4
  have hg_nn (n : ℕ) (ω : Ω) : 0 ≤ g n ω := by positivity
  have hg_meas (n : ℕ) : Measurable (g n) :=
    measurable_const.mul (((measurable_truncAt (n + 1 : ℝ)).comp hW_meas).pow_const 4)
  have hg_int (n : ℕ) : Integrable (g n) μ := by
    refine Integrable.const_mul (memLp_one_iff_integrable.mp ?_) _
    refine MemLp.of_bound (((measurable_truncAt (n + 1 : ℝ)).comp hW_meas).pow_const 4
      |>.aestronglyMeasurable) ((n + 1 : ℝ) ^ 4) (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ (truncAt (n + 1 : ℝ) (W ω)) ^ 4 := by positivity
    rw [Real.norm_of_nonneg hnn, ← Even.pow_abs (by decide : Even 4) (truncAt (n + 1 : ℝ) (W ω))]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncAt_le_bound (by positivity) (W ω)) 4
  have htsum_ne_top : (∑' n : ℕ, ENNReal.ofReal
      (((n + 1 : ℝ) ^ 3)⁻¹ * ∫ ω, (truncAt (n + 1 : ℝ) (W ω)) ^ 4 ∂μ)) ≠ ⊤ := by
    have hterm (n : ℕ) : ENNReal.ofReal
        (((n + 1 : ℝ) ^ 3)⁻¹ * ∫ ω, (truncAt (n + 1 : ℝ) (W ω)) ^ 4 ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (g n ω) ∂μ := by
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hg_int n)
        (Eventually.of_forall (hg_nn n))]
    simp_rw [hterm, ← lintegral_tsum fun n ↦ (hg_meas n).ennreal_ofReal.aemeasurable]
    have hpt (ω : Ω) : (∑' n : ℕ, ENNReal.ofReal (g n ω)) ≤ ENNReal.ofReal (4 * (W ω) ^ 2) := by
      rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun L ↦ ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hg_nn n ω]
      exact ENNReal.ofReal_le_ofReal (sum_range_trunc_pow_four_le (W ω) L)
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
    rw [← ofReal_integral_eq_lintegral_ofReal (hW_L2.integrable_sq.const_mul 4)
      (Eventually.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_ne_top
  have h_nn (n : ℕ) : 0 ≤ ((n + 1 : ℝ) ^ 3)⁻¹ * ∫ ω, (truncAt (n + 1 : ℝ) (W ω)) ^ 4 ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  simpa [ENNReal.toReal_ofReal (h_nn _)] using ENNReal.summable_toReal htsum_ne_top

/-- Weighted linear tail-probability summability for an `L²` real random variable on a
measure space: if `MemLp Z 2 μ` and `0 < c`, then `n ↦ (n + 1) * μ.real {ω | c * (n + 1) < |Z ω|}`
is summable. -/
theorem summable_mul_measureReal_abs_gt_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) * μ.real {ω | c * (n + 1 : ℝ) < |Z ω|}) := by
  have hZ_aem : AEMeasurable Z μ := hZ.aestronglyMeasurable.aemeasurable
  let W : Ω → ℝ := hZ_aem.mk Z
  have hW_meas : Measurable W := hZ_aem.measurable_mk
  have hW_L2 : MemLp W 2 μ := hZ.ae_eq hZ_aem.ae_eq_mk
  have hmeas_eq (n : ℕ) :
      μ {ω | c * (n + 1 : ℝ) < |Z ω|} = μ {ω | c * (n + 1 : ℝ) < |W ω|} :=
    measure_congr (Filter.eventuallyEqSet_iff.mpr
      (hZ_aem.ae_eq_mk.mono fun ω hω ↦ by change _ < |Z ω| ↔ _ < |W ω|; rw [hω]))
  have hW_abs_meas : Measurable fun ω ↦ |W ω| := continuous_abs.measurable.comp hW_meas
  have htsum_ne_top :
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * μ {ω | c * (n + 1 : ℝ) < |W ω|}) ≠ ⊤ := by
    let f : ℕ → Ω → ℝ≥0∞ := fun n ↦
      {ω | c * (n + 1 : ℝ) < |W ω|}.indicator fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)
    have hf_meas (n : ℕ) : Measurable (f n) :=
      measurable_const.indicator (measurableSet_lt measurable_const hW_abs_meas)
    have hf_int (n : ℕ) :
        ∫⁻ ω, f n ω ∂μ = ((n + 1 : ℕ) : ℝ≥0∞) * μ {ω | c * (n + 1 : ℝ) < |W ω|} :=
      lintegral_indicator_const (measurableSet_lt measurable_const hW_abs_meas) _
    simp_rw [← hf_int, ← lintegral_tsum fun n ↦ (hf_meas n).aemeasurable]
    have hpt (ω : Ω) : (∑' n : ℕ, f n ω) ≤ ENNReal.ofReal (c⁻¹ ^ 2 * (W ω) ^ 2) := by
      let K : ℕ := ⌊|W ω| / c⌋₊
      have hvanish : ∀ n ∉ Finset.range K, f n ω = 0 := fun n hn ↦ by
        have hKn : K ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
        have hlt : |W ω| / c < (n + 1 : ℝ) :=
          (Nat.lt_floor_add_one (|W ω| / c)).trans_le (by exact_mod_cast Nat.add_le_add_right hKn 1)
        have hle : |W ω| ≤ c * (n + 1 : ℝ) := by linarith [(div_lt_iff₀ hc).mp hlt]
        exact Set.indicator_of_notMem (by change ¬ c * (n + 1 : ℝ) < |W ω|; linarith) _
      rw [tsum_eq_sum hvanish]
      have hs1 : ∑ n ∈ Finset.range K, f n ω ≤ ∑ n ∈ Finset.range K, ((n + 1 : ℕ) : ℝ≥0∞) :=
        Finset.sum_le_sum fun n _ ↦ by simp only [f, Set.indicator]; split_ifs <;> simp
      have hs2 : ∑ n ∈ Finset.range K, ((n + 1 : ℕ) : ℝ≥0∞) ≤ ∑ _n ∈ Finset.range K, (K : ℝ≥0∞) :=
        Finset.sum_le_sum fun n hn ↦ Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hn))
      have hsum_nat : ∑ n ∈ Finset.range K, f n ω ≤ ((K * K : ℕ) : ℝ≥0∞) :=
        hs1.trans (hs2.trans_eq (by simp))
      have hK_sq : ((K * K : ℕ) : ℝ) ≤ c⁻¹ ^ 2 * (W ω) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg K)
          (Nat.floor_le (div_nonneg (abs_nonneg _) hc.le)) 2
        have h2 : (|W ω| / c) ^ 2 = c⁻¹ ^ 2 * (W ω) ^ 2 := by
          rw [div_eq_mul_inv, mul_pow, sq_abs, mul_comm]
        have h3 : ((K * K : ℕ) : ℝ) = (K : ℝ) ^ 2 := by push_cast; ring
        linarith
      exact hsum_nat.trans (by simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hK_sq)
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
    rw [← ofReal_integral_eq_lintegral_ofReal (hW_L2.integrable_sq.const_mul (c⁻¹ ^ 2))
      (Eventually.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_ne_top
  refine (ENNReal.summable_toReal htsum_ne_top).congr fun n ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one, ← hmeas_eq n]; rfl

private lemma measureReal_avg_gt_step_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (hX_ident : ∀ n, IdentDistrib (X n) (X 0) μ μ) (hX_L2 : MemLp (X 0) 2 μ)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN1 : 1 ≤ N)
    (hm_le : |∫ ω, truncAt (N : ℝ) (X 0 ω) ∂μ| ≤ ε / 2) :
    μ.real {ω | ε < |(∑ i ∈ Finset.range N, X i ω) / (N : ℝ)|} ≤
      (N : ℝ) * μ.real {ω | (N : ℝ) < |X 0 ω|} +
        8 * ((ε / 2) ^ 4)⁻¹ * (((N : ℝ) ^ 3)⁻¹ * ∫ ω, (truncAt (N : ℝ) (X 0 ω)) ^ 4 ∂μ) +
        8 * ((N : ℝ) ^ 3)⁻¹ +
        3 * ((ε / 2) ^ 4)⁻¹ * (2 * (∫ ω, (X 0 ω) ^ 2 ∂μ) + 2 * (ε / 2) ^ 2) ^ 2 *
          ((N : ℝ) ^ 2)⁻¹ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let U : ℕ → Ω → ℝ := fun i ω ↦ truncAt (N : ℝ) (X i ω)
  let mN : ℝ := ∫ ω, U 0 ω ∂μ
  let Y : ℕ → Ω → ℝ := fun i ω ↦ U i ω - mN
  let C₂ : ℝ := 2 * (∫ ω, (X 0 ω) ^ 2 ∂μ) + 2 * (ε / 2) ^ 2
  have hsub : {ω | ε < |(∑ i ∈ Finset.range N, X i ω) / (N : ℝ)|} ⊆
      (⋃ i ∈ Finset.range N, {ω | (N : ℝ) < |X i ω|}) ∪
        {ω | (ε / 2) * (N : ℝ) < |∑ i ∈ Finset.range N, Y i ω|} := fun ω hω ↦ by
    have hgt : ε * (N : ℝ) < |∑ i ∈ Finset.range N, X i ω| := by
      change ε < _ at hω; rwa [abs_div, abs_of_pos hN_pos, lt_div_iff₀ hN_pos] at hω
    by_cases hjump : ∃ i ∈ Finset.range N, (N : ℝ) < |X i ω|
    · exact Or.inl (Set.mem_biUnion (Classical.choose_spec hjump).1 (Classical.choose_spec hjump).2)
    · push Not at hjump
      have hU_eq : ∑ i ∈ Finset.range N, U i ω = ∑ i ∈ Finset.range N, X i ω :=
        Finset.sum_congr rfl fun i hi ↦ by
          dsimp only [U]; rw [truncAt_eq_ite]
          split_ifs with h <;> [rfl; exact absurd (hjump i hi) h]
      have hY_eq : ∑ i ∈ Finset.range N, Y i ω = (∑ i ∈ Finset.range N, X i ω) - (N : ℝ) * mN := by
        simp [Y, Finset.sum_sub_distrib, hU_eq]
      have h_nm : |(N : ℝ) * mN| ≤ (ε / 2) * (N : ℝ) := by
        rw [abs_mul, abs_of_pos hN_pos]; nlinarith [hm_le]
      have htri := abs_sub_abs_le_abs_sub (∑ i ∈ Finset.range N, X i ω) ((N : ℝ) * mN)
      exact Or.inr (by change (ε / 2) * (N : ℝ) < _; rw [hY_eq]; linarith)
  have hunion_le : μ.real (⋃ i ∈ Finset.range N, {ω | (N : ℝ) < |X i ω|}) ≤
      (N : ℝ) * μ.real {ω | (N : ℝ) < |X 0 ω|} := by
    have hid (i : ℕ) : μ {ω | (N : ℝ) < |X i ω|} = μ {ω | (N : ℝ) < |X 0 ω|} :=
      (hX_ident i).measure_mem_eq (measurableSet_lt measurable_const continuous_abs.measurable)
    have h1 : μ (⋃ i ∈ Finset.range N, {ω | (N : ℝ) < |X i ω|}) ≤
        (N : ℝ≥0∞) * μ {ω | (N : ℝ) < |X 0 ω|} :=
      (measure_biUnion_finset_le (Finset.range N) (fun i ↦ {ω | (N : ℝ) < |X i ω|})).trans_eq
        (by simp [hid])
    simpa [Measure.real, ENNReal.toReal_mul] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (measure_ne_top μ _)) h1
  have hY_indep : iIndepFun Y μ := Kernel.iIndepFun.comp hX_indep
    (fun _ x ↦ truncAt (N : ℝ) x - mN) (fun _ ↦ (measurable_truncAt (N : ℝ)).sub_const mN)
  have hY_ident (i : ℕ) : IdentDistrib (Y i) (Y 0) μ μ :=
    (hX_ident i).comp ((measurable_truncAt (N : ℝ)).sub_const mN)
  have hU0_L4 : MemLp (U 0) 4 μ := MemLp.of_bound (((measurable_truncAt (N : ℝ)).comp_aemeasurable
    hX_L2.aestronglyMeasurable.aemeasurable).aestronglyMeasurable) (N : ℝ)
      (Eventually.of_forall fun ω ↦ by
        simpa [U, Real.norm_eq_abs] using abs_truncAt_le_bound hN_pos.le (X 0 ω))
  have hY_L4 (i : ℕ) (_ : i < N) : MemLp (Y i) 4 μ :=
    (hY_ident i).symm.memLp_snd (hU0_L4.sub (memLp_const mN))
  have hY_mean (i : ℕ) (_ : i < N) : ∫ ω, Y i ω ∂μ = 0 := by
    rw [(hY_ident i).integral_eq]; change ∫ ω, (U 0 ω - mN) ∂μ = 0
    rw [integral_sub (memLp_one_iff_integrable.mp (hU0_L4.mono_exponent (by norm_num)))
      (integrable_const mN), integral_const, probReal_univ, one_smul, sub_self]
  let SY4 : Ω → ℝ := fun ω ↦ (∑ i ∈ Finset.range N, Y i ω) ^ 4
  have hSY4_int : Integrable SY4 μ :=
    integrable_pow_of_memLp (memLp_sum_range hY_L4) (p := 4) (by decide) le_rfl
  have hmarkov : μ.real {ω | (ε / 2) * (N : ℝ) < |∑ i ∈ Finset.range N, Y i ω|} ≤
      (((ε / 2) * (N : ℝ)) ^ 4)⁻¹ * ∫ ω, SY4 ω ∂μ := by
    let t : ℝ := ((ε / 2) * (N : ℝ)) ^ 4
    have ht_pos : 0 < t := by positivity
    have hm1 := mul_meas_ge_le_lintegral₀ (μ := μ)
      hSY4_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal (ENNReal.ofReal t)
    rw [← ofReal_integral_eq_lintegral_ofReal hSY4_int
      (Eventually.of_forall fun _ ↦ by positivity)] at hm1
    have hm2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht_pos.le,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
      ← le_div_iff₀' ht_pos, div_eq_inv_mul] at hm2
    refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω hω ↦ ?_)).trans hm2
    have hpow := pow_le_pow_left₀ (by positivity) (le_of_lt (show (ε / 2) * (N : ℝ) < _ from hω)) 4
    exact ENNReal.ofReal_le_ofReal (by simpa [t, SY4, Even.pow_abs (by decide : Even 4)] using hpow)
  have hY0_sq : ∫ ω, (Y 0 ω) ^ 2 ∂μ ≤ C₂ := by
    have hU0_2 := integrable_pow_of_memLp hU0_L4 (p := 2) (by decide) (by norm_num)
    have h1 : ∫ ω, (Y 0 ω) ^ 2 ∂μ ≤ ∫ ω, (2 * (U 0 ω) ^ 2 + 2 * mN ^ 2) ∂μ :=
      integral_mono (integrable_pow_of_memLp (hY_L4 0 hN1) (p := 2) (by decide) (by norm_num))
        ((hU0_2.const_mul 2).add (integrable_const _))
        fun ω ↦ by dsimp only [Y]; nlinarith [sq_nonneg (U 0 ω + mN)]
    have h2 : ∫ ω, (U 0 ω) ^ 2 ∂μ ≤ ∫ ω, (X 0 ω) ^ 2 ∂μ :=
      integral_mono hU0_2 hX_L2.integrable_sq fun ω ↦ by
        rw [← sq_abs, ← sq_abs (X 0 ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncAt_le_self _ _) 2
    rw [integral_add (hU0_2.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at h1
    have hm_sq := (sq_abs mN).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hm_le 2)
    dsimp only [C₂]; linarith
  have hY0_four : ∫ ω, (Y 0 ω) ^ 4 ∂μ ≤ 8 * ∫ ω, (U 0 ω) ^ 4 ∂μ + 8 * (ε / 2) ^ 4 := by
    have hU0_4 := integrable_pow_of_memLp hU0_L4 (p := 4) (by decide) le_rfl
    have h1 : ∫ ω, (Y 0 ω) ^ 4 ∂μ ≤ ∫ ω, (8 * (U 0 ω) ^ 4 + 8 * mN ^ 4) ∂μ :=
      integral_mono (integrable_pow_of_memLp (hY_L4 0 hN1) (p := 4) (by decide) le_rfl)
        ((hU0_4.const_mul 8).add (integrable_const _)) fun ω ↦ by
          dsimp only [Y]; nlinarith [sq_nonneg ((U 0 ω + mN) ^ 2), sq_nonneg ((U 0 ω) ^ 2 - mN ^ 2)]
    rw [integral_add (hU0_4.const_mul 8) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at h1
    have hm_four :=
      (Even.pow_abs (by decide : Even 4) mN).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hm_le 4)
    have hU_nn : 0 ≤ ∫ ω, (U 0 ω) ^ 4 ∂μ := integral_nonneg fun ω ↦ by change 0 ≤ _; positivity
    linarith
  have hfourth := integral_sum_pow_four_le hY_indep hY_L4 hY_mean
  have hid2 (i : ℕ) : ∫ ω, (Y i ω) ^ 2 ∂μ = ∫ ω, (Y 0 ω) ^ 2 ∂μ := (hY_ident i).sq.integral_eq
  have hid4 (i : ℕ) : ∫ ω, (Y i ω) ^ 4 ∂μ = ∫ ω, (Y 0 ω) ^ 4 ∂μ :=
    ((hY_ident i).pow (n := 4)).integral_eq
  simp only [hid2, hid4, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hfourth
  have hfourth' : ∫ ω, SY4 ω ∂μ ≤
      (N : ℝ) * (8 * ∫ ω, (U 0 ω) ^ 4 ∂μ + 8 * (ε / 2) ^ 4) + 3 * ((N : ℝ) * C₂) ^ 2 := by
    have hsq_mul := pow_le_pow_left₀ (mul_nonneg hN_pos.le (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_le_mul_of_nonneg_left hY0_sq hN_pos.le) 2
    linarith [mul_le_mul_of_nonneg_left hY0_four hN_pos.le]
  have hmarkov' : μ.real {ω | (ε / 2) * (N : ℝ) < |∑ i ∈ Finset.range N, Y i ω|} ≤
      8 * ((ε / 2) ^ 4)⁻¹ * (((N : ℝ) ^ 3)⁻¹ * ∫ ω, (U 0 ω) ^ 4 ∂μ) +
        8 * ((N : ℝ) ^ 3)⁻¹ + 3 * ((ε / 2) ^ 4)⁻¹ * C₂ ^ 2 * ((N : ℝ) ^ 2)⁻¹ := by
    refine (hmarkov.trans (mul_le_mul_of_nonneg_left hfourth' (by positivity))).trans_eq ?_
    have hε2 : ε / 2 ≠ 0 := (half_pos hε).ne'
    have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
    field_simp
  have htotal : μ.real {ω | ε < |(∑ i ∈ Finset.range N, X i ω) / (N : ℝ)|} ≤
      μ.real (⋃ i ∈ Finset.range N, {ω | (N : ℝ) < |X i ω|}) +
        μ.real {ω | (ε / 2) * (N : ℝ) < |∑ i ∈ Finset.range N, Y i ω|} := by
    simpa [Measure.real, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
        ((measure_mono hsub).trans (measure_union_le _ _))
  dsimp only [U, C₂] at hmarkov'; linarith

/-- Centered Hsu–Robbins complete convergence theorem (`> ε` form): for mutually independent,
identically distributed real random variables `X : ℕ → Ω → ℝ` on a probability space `(Ω, μ)` with
`MemLp (X 0) 2 μ` and `∫ ω, X 0 ω ∂μ = 0`, the tail probabilities
`n ↦ μ.real {ω | ε < |(∑ i < n + 1, X i ω) / (n + 1)|}` are summable for every `ε > 0`. -/
theorem summable_measureReal_abs_avg_gt_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun X μ) (hX_ident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hX_L2 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ ↦
      μ.real {ω | ε < |(∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ)|}) := by
  have hX0_int : Integrable (X 0) μ :=
    memLp_one_iff_integrable.mp (hX_L2.mono_exponent (by norm_num))
  have hm_tendsto : Tendsto (fun N : ℕ ↦ ∫ ω, truncAt (N : ℝ) (X 0 ω) ∂μ) atTop (𝓝 0) := by
    rw [← hmean]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖X 0 ω‖)
      (fun N ↦ ((measurable_truncAt (N : ℝ)).comp_aemeasurable
        hX0_int.aemeasurable).aestronglyMeasurable) hX0_int.norm
      (fun N ↦ Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_truncAt_le_self (N : ℝ) (X 0 ω))
      (Eventually.of_forall fun ω ↦ tendsto_atTop_of_eventually_const (i₀ := ⌈|X 0 ω|⌉₊)
        fun N hN ↦ by simp [truncAt_eq_ite, (Nat.le_ceil |X 0 ω|).trans (Nat.cast_le.mpr hN)])
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hm_tendsto (ε / 2) (half_pos hε)
  rw [← summable_nat_add_iff N₀]
  let C₂ : ℝ := 2 * (∫ ω, (X 0 ω) ^ 2 ∂μ) + 2 * (ε / 2) ^ 2
  let maj : ℕ → ℝ := fun n ↦
    (n + 1 : ℝ) * μ.real {ω | (n + 1 : ℝ) < |X 0 ω|} +
      8 * ((ε / 2) ^ 4)⁻¹ * (((n + 1 : ℝ) ^ 3)⁻¹ * ∫ ω, (truncAt (n + 1 : ℝ) (X 0 ω)) ^ 4 ∂μ) +
      8 * ((n + 1 : ℝ) ^ 3)⁻¹ + 3 * ((ε / 2) ^ 4)⁻¹ * C₂ ^ 2 * ((n + 1 : ℝ) ^ 2)⁻¹
  have hmaj_sum : Summable (fun k : ℕ ↦ maj (k + N₀)) := by
    refine (summable_nat_add_iff N₀).mpr ?_
    have hA : Summable (fun n : ℕ ↦ (n + 1 : ℝ) * μ.real {ω | (n + 1 : ℝ) < |X 0 ω|}) := by
      simpa only [one_mul] using summable_mul_measureReal_abs_gt_of_memLp_two hX_L2 one_pos
    have hB1 :=
      (summable_inv_cube_mul_integral_trunc_pow_four hX_L2).mul_left (8 * ((ε / 2) ^ 4)⁻¹)
    have hp3 : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 3)⁻¹) := by
      have h := (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using h
    have hp2 : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) := by
      have h := (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using h
    exact ((hA.add hB1).add (hp3.mul_left 8)).add (hp2.mul_left (3 * ((ε / 2) ^ 4)⁻¹ * C₂ ^ 2))
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) hmaj_sum
  have hm_le : |∫ ω, truncAt ((k + N₀ + 1 : ℕ) : ℝ) (X 0 ω) ∂μ| ≤ ε / 2 := by
    simpa [Real.dist_eq] using (hN₀ (k + N₀ + 1) (by omega)).le
  simpa only [maj, Nat.cast_add, Nat.cast_one] using
    measureReal_avg_gt_step_le hX_indep hX_ident hX_L2 hε (N := k + N₀ + 1) (by omega) hm_le

/-- Centered Hsu–Robbins complete convergence theorem (`≥ ε` form). -/
theorem summable_measureReal_abs_avg_ge_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun X μ) (hX_ident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hX_L2 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ ↦
      μ.real {ω | ε ≤ |(∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ)|}) :=
  Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono fun _ hω ↦ (half_lt_self hε).trans_le hω))
    (summable_measureReal_abs_avg_gt_of_integral_eq_zero hX_indep hX_ident hX_L2 hmean
      (half_pos hε))

/-- **Hsu–Robbins Complete Convergence Theorem** (`> ε` form): for mutually independent,
identically distributed real random variables `X : ℕ → Ω → ℝ` on a probability space `(Ω, μ)` with
`MemLp (X 0) 2 μ`, the series of tail probabilities
`n ↦ μ.real {ω | ε < |(∑ i < n + 1, X i ω) / (n + 1) - ∫ x, X 0 x ∂μ|}` converges for all `ε > 0`.
-/
theorem summable_measureReal_abs_avg_sub_gt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun X μ) (hX_ident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hX_L2 : MemLp (X 0) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ ↦ μ.real
      {ω | ε < |(∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ) - ∫ x, X 0 x ∂μ|}) := by
  let μ₀ : ℝ := ∫ x, X 0 x ∂μ
  let X' : ℕ → Ω → ℝ := fun n ω ↦ X n ω - μ₀
  have hX'_indep : iIndepFun X' μ :=
    Kernel.iIndepFun.comp hX_indep (fun _ y ↦ y - μ₀) (fun _ ↦ measurable_id.sub_const μ₀)
  have hX'_ident (n : ℕ) : IdentDistrib (X' n) (X' 0) μ μ :=
    (hX_ident n).comp (measurable_id.sub_const μ₀)
  have hX0_int : Integrable (X 0) μ :=
    memLp_one_iff_integrable.mp (hX_L2.mono_exponent (by norm_num))
  have hX'_mean : ∫ ω, X' 0 ω ∂μ = 0 := by
    change ∫ ω, (X 0 ω - μ₀) ∂μ = 0
    rw [integral_sub hX0_int (integrable_const μ₀), integral_const, probReal_univ, one_smul,
      sub_self]
  refine (summable_measureReal_abs_avg_gt_of_integral_eq_zero hX'_indep hX'_ident
    (hX_L2.sub (memLp_const μ₀)) hX'_mean hε).congr fun n ↦ ?_
  congr 1; ext ω
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  change _ < |((∑ i ∈ Finset.range (n + 1), (X i ω - μ₀)) / (n + 1 : ℝ))| ↔ _
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, sub_div, mul_div_cancel_left₀ μ₀ hn]
  exact Iff.rfl

/-- **Hsu–Robbins Complete Convergence Theorem** (`≥ ε` form). -/
theorem summable_measureReal_abs_avg_sub_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun X μ) (hX_ident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hX_L2 : MemLp (X 0) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ ↦ μ.real
      {ω | ε ≤ |(∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ) - ∫ x, X 0 x ∂μ|}) :=
  Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono fun _ hω ↦ (half_lt_self hε).trans_le hω))
    (summable_measureReal_abs_avg_sub_gt hX_indep hX_ident hX_L2 (half_pos hε))

/-- Extended-measure (`ℝ≥0∞`) Hsu–Robbins complete convergence theorem (`> ε` form). -/
theorem tsum_measure_abs_avg_sub_gt_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun X μ) (hX_ident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hX_L2 : MemLp (X 0) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    (∑' n : ℕ, μ {ω | ε <
      |(∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ) - ∫ x, X 0 x ∂μ|}) < ⊤ :=
  lt_top_iff_ne_top.mpr <| (tsum_measure_ne_top_iff_summable_measureReal _).mpr
    (summable_measureReal_abs_avg_sub_gt hX_indep hX_ident hX_L2 hε)

/-- Extended-measure (`ℝ≥0∞`) Hsu–Robbins complete convergence theorem (`≥ ε` form). -/
theorem tsum_measure_abs_avg_sub_ge_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun X μ) (hX_ident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hX_L2 : MemLp (X 0) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    (∑' n : ℕ, μ {ω | ε ≤
      |(∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ) - ∫ x, X 0 x ∂μ|}) < ⊤ :=
  lt_top_iff_ne_top.mpr <| (tsum_measure_ne_top_iff_summable_measureReal _).mpr
    (summable_measureReal_abs_avg_sub_ge hX_indep hX_ident hX_L2 hε)

end HsuRobbinsCompleteConvergence

section BorelCantelliStrongLaw

/-- Borel–Cantelli deduction of almost-everywhere sample-average convergence on a finite measure
space from complete convergence of deviation probabilities across all `ε > 0`. -/
theorem tendsto_avg_ae_of_summable_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {L : ℝ}
    (hsum : ∀ ε : ℝ, 0 < ε → Summable (fun n : ℕ ↦
      μ.real {ω | ε < |(∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ) - L|})) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ))
      atTop (𝓝 L) := by
  have hk_ae (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      |(∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ) - L| ≤ 1 / (k + 1 : ℝ) := by
    let E : ℕ → Set Ω := fun n ↦
      {ω | 1 / (k + 1 : ℝ) < |(∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ) - L|}
    have hlim : μ (limsup E atTop) = 0 :=
      measure_limsup_eq_zero_of_summable_measureReal (hsum (1 / (k + 1 : ℝ)) (by positivity))
    have hae : ∀ᵐ ω ∂μ, ω ∉ limsup E atTop := by
      rw [ae_iff, show {ω | ¬ ω ∉ limsup E atTop} = limsup E atTop by ext; simp]
      exact hlim
    filter_upwards [hae] with ω hω
    rw [mem_limsup_iff_frequently_mem, not_frequently] at hω
    exact hω.mono fun _ hn ↦ not_lt.mp hn
  filter_upwards [ae_all_iff.mpr hk_ae] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
  exact ⟨N, fun n hn ↦ by rw [Real.dist_eq]; exact (hN n hn).trans_lt hk⟩

/-- Strong law of large numbers for i.i.d. `L²` sequences deduced directly from Hsu–Robbins complete
convergence and the first Borel–Cantelli lemma. -/
theorem tendsto_avg_ae_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun X μ) (hX_ident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hX_L2 : MemLp (X 0) 2 μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ))
      atTop (𝓝 (∫ x, X 0 x ∂μ)) :=
  tendsto_avg_ae_of_summable_measureReal fun _ hε ↦
    summable_measureReal_abs_avg_sub_gt hX_indep hX_ident hX_L2 hε

end BorelCantelliStrongLaw

section WitnessesAndSharpness

/-- Nontrivial unit-variance Rademacher witness on `ℕ → ℝ` satisfying all hypotheses and conclusions
of the Hsu–Robbins complete convergence theorem. -/
theorem exists_nontrivial_hsu_robbins_witness :
    ∃ (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ) (X : ℕ → (ℕ → ℝ) → ℝ),
      iIndepFun X μ ∧ (∀ n, IdentDistrib (X n) (X 0) μ μ) ∧ MemLp (X 0) 2 μ ∧
      ∫ ω, X 0 ω ∂μ = 0 ∧ ∫ ω, (X 0 ω) ^ 2 ∂μ = 1 ∧
      ∀ ε : ℝ, 0 < ε → Summable (fun n : ℕ ↦
        μ.real {ω | ε < |(∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ)|}) := by
  let ν : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hmap (n : ℕ) : μ.map (X n) = ν := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) n
  have hind : iIndepFun X μ := iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hid (n : ℕ) : IdentDistrib (X n) (X 0) μ μ :=
    ⟨(measurable_pi_apply n).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmap n).trans (hmap 0).symm⟩
  have hae := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmap 0)
  have hL2 : MemLp (X 0) 2 μ := MemLp.of_bound (measurable_pi_apply 0).aestronglyMeasurable 1
    (by filter_upwards [hae] with ω hω; rcases hω with h | h <;> simp [h])
  have hm0 : ∫ ω, X 0 ω ∂μ = 0 := by
    have h1 := integral_map (f := fun x : ℝ ↦ x) (measurable_pi_apply 0).aemeasurable
      measurable_id.aestronglyMeasurable (μ := μ)
    rw [hmap 0] at h1
    exact h1.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hsq : ∫ ω, (X 0 ω) ^ 2 ∂μ = 1 := by
    have h1 := integral_map (f := fun x : ℝ ↦ x ^ 2) (measurable_pi_apply 0).aemeasurable
      (continuous_pow 2).aestronglyMeasurable (μ := μ)
    rw [hmap 0] at h1
    simpa [ν] using h1.symm.trans (TauCeti.Probability.integral_pow_rademacherMeasure 2)
  exact ⟨μ, inferInstance, X, hind, hid, hL2, hm0, hsq,
    fun _ hε ↦ summable_measureReal_abs_avg_gt_of_integral_eq_zero hind hid hL2 hm0 hε⟩

private def sharpAtomWeight (k : ℕ) : ℝ := 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2))

private lemma sharpAtomWeight_nonneg (k : ℕ) : 0 ≤ sharpAtomWeight k := by
  unfold sharpAtomWeight; positivity

private lemma hasSum_telescoping_ite (K : ℕ) :
    HasSum (fun k : ℕ ↦ if K ≤ k then 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) else 0)
      (1 / ((K : ℝ) + 1)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by split_ifs <;> positivity,
    ← tendsto_add_atTop_iff_nat K]
  have hsum (m : ℕ) : ∑ k ∈ Finset.range (m + K),
      (if K ≤ k then 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) else 0) =
      1 / ((K : ℝ) + 1) - 1 / (((m + K : ℕ) : ℝ) + 1) := by
    induction m with
    | zero =>
      rw [Nat.zero_add, Finset.sum_eq_zero fun k hk ↦ by simp [not_le.mpr (Finset.mem_range.mp hk)]]
      ring
    | succ m ih =>
      have hKm : K ≤ m + K := Nat.le_add_left K m
      rw [Nat.succ_add, Finset.sum_range_succ, ih]
      simp only [hKm, ↓reduceIte]
      push_cast; field_simp; ring
  simp_rw [hsum]
  have hat : Tendsto (fun m : ℕ ↦ (((m + K : ℕ) : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K)).atTop_add tendsto_const_nhds
  have hlim : Tendsto (fun m : ℕ ↦ 1 / ((K : ℝ) + 1) - 1 / (((m + K : ℕ) : ℝ) + 1)) atTop
      (𝓝 (1 / ((K : ℝ) + 1) - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hat)
  rwa [sub_zero] at hlim

private def sharpPairPMF : PMF (ℕ × Bool) :=
  ⟨fun p ↦ ENNReal.ofReal (sharpAtomWeight p.1), by
    rw [CompleteLattice.summable.hasSum_iff, tsum_prod']
    have hrow (k : ℕ) : (∑' b : Bool, ENNReal.ofReal (sharpAtomWeight (k, b).1)) =
        ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
      rw [tsum_fintype, Fintype.sum_bool,
        ← ENNReal.ofReal_add (sharpAtomWeight_nonneg k) (sharpAtomWeight_nonneg k)]
      congr 1; unfold sharpAtomWeight; field_simp; ring
    simp_rw [hrow]
    have h0 := hasSum_telescoping_ite 0
    simp only [zero_le, ↓reduceIte, Nat.cast_zero, zero_add, div_one] at h0
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) h0.summable, h0.tsum_eq,
      ENNReal.ofReal_one]⟩

private lemma sharpPairPMF_apply (p : ℕ × Bool) :
    sharpPairPMF p = ENNReal.ofReal (sharpAtomWeight p.1) := rfl

private lemma sharpPairPMF_map_flip :
    sharpPairPMF.toMeasure.map (fun p : ℕ × Bool ↦ (p.1, !p.2)) = sharpPairPMF.toMeasure := by
  rw [PMF.toMeasure_map sharpPairPMF (f := fun p : ℕ × Bool ↦ (p.1, !p.2))
    (measurable_of_countable _)]
  congr 1; ext ⟨k, b⟩; rw [PMF.map_apply]
  rw [tsum_eq_single (k, !b) fun ⟨k', b'⟩ hne ↦ ?_]
  · simp [sharpPairPMF_apply]
  · simp only [Prod.mk.injEq, ite_eq_right_iff]; rintro ⟨rfl, hb⟩
    exact False.elim (hne (by cases b <;> cases b' <;> simp_all))

private lemma sharpPairPMF_tail (K : ℕ) :
    sharpPairPMF.toMeasure {p : ℕ × Bool | K ≤ p.1} = ENNReal.ofReal (1 / ((K : ℝ) + 1)) := by
  rw [PMF.toMeasure_apply_eq_tsum, tsum_prod']
  have hrow (k : ℕ) : (∑' b : Bool, {p : ℕ × Bool | K ≤ p.1}.indicator sharpPairPMF (k, b)) =
      ENNReal.ofReal (if K ≤ k then 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) else 0) := by
    rw [tsum_fintype, Fintype.sum_bool]
    by_cases hk : K ≤ k
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, sharpPairPMF_apply, sharpPairPMF_apply,
        ← ENNReal.ofReal_add (sharpAtomWeight_nonneg k) (sharpAtomWeight_nonneg k)]
      simp only [hk, ↓reduceIte]
      congr 1; unfold sharpAtomWeight; field_simp; ring
    · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]; simp [hk]
  simp_rw [hrow]
  have hK := hasSum_telescoping_ite K
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs <;> positivity) hK.summable, hK.tsum_eq]

private lemma lintegral_sharpPairPMF (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    ∫⁻ p : ℕ × Bool, ENNReal.ofReal (g p.1) ∂sharpPairPMF.toMeasure =
      ∑' k : ℕ, ENNReal.ofReal (g k / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  rw [lintegral_countable', tsum_prod']
  refine tsum_congr fun k ↦ ?_
  rw [tsum_fintype, Fintype.sum_bool]
  have hs (b : Bool) : sharpPairPMF.toMeasure {(k, b)} = ENNReal.ofReal (sharpAtomWeight k) :=
    PMF.toMeasure_apply_singleton sharpPairPMF (k, b) (measurableSet_singleton _)
  have hprod_nn : 0 ≤ g k * sharpAtomWeight k := mul_nonneg (hg k) (sharpAtomWeight_nonneg k)
  rw [hs true, hs false, ← ENNReal.ofReal_mul (hg k),
    ← ENNReal.ofReal_add hprod_nn hprod_nn]
  congr 1; unfold sharpAtomWeight; field_simp; ring

private lemma half_mul_measureReal_biUnion_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} (hX_meas : ∀ j, Measurable (X j))
    {τ : ℕ → Ω → Ω} (hτ_meas : ∀ j, Measurable (τ j)) (hτ_map : ∀ j, μ.map (τ j) = μ)
    (hτ_same : ∀ j i ω, i ≠ j → X i (τ j ω) = X i ω)
    (hτ_neg : ∀ j ω, X j (τ j ω) = -X j ω) (N : ℕ) (t : ℝ) :
    (1 / 2 : ℝ) * μ.real (⋃ j ∈ Finset.range N, {ω | t < |X j ω|}) ≤
      μ.real {ω | t < |∑ i ∈ Finset.range N, X i ω|} := by
  let S : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range N, X i ω
  let A : ℕ → Set Ω := fun j ↦ {ω | t < |X j ω|}
  let B : ℕ → Set Ω := fun j ↦ (⋂ i < j, (A i)ᶜ) ∩ A j
  let E : Set Ω := {ω | t < |S ω|}
  have hA_meas (j : ℕ) : MeasurableSet (A j) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX_meas j))
  have hB_meas (j : ℕ) : MeasurableSet (B j) :=
    (MeasurableSet.biInter (Set.to_countable _) fun i _ ↦ (hA_meas i).compl).inter (hA_meas j)
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦ hX_meas i))
  have hB_disj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) B := by
    intro j₁ _ j₂ _ hne
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hlt
    · exact Set.disjoint_left.mpr fun ω h1 h2 ↦ (Set.mem_iInter₂.mp h2.1 j₁ hlt) h1.2
    · exact False.elim (hne rfl)
    · exact Set.disjoint_left.mpr fun ω h1 h2 ↦ (Set.mem_iInter₂.mp h1.1 j₂ hlt) h2.2
  have hunion_eq : (⋃ j ∈ Finset.range N, A j) = ⋃ j ∈ Finset.range N, B j := by
    ext ω; simp only [Set.mem_iUnion, exists_prop, Finset.mem_range]
    refine ⟨fun ⟨j, hjN, hj⟩ ↦ ?_, fun ⟨j, hjN, hj⟩ ↦ ⟨j, hjN, hj.2⟩⟩
    classical
    exact ⟨Nat.find ⟨j, hj⟩, (Nat.find_min' ⟨j, hj⟩ hj).trans_lt hjN,
      Set.mem_iInter₂.mpr fun i hi ↦ Nat.find_min ⟨j, hj⟩ hi,
      Nat.find_spec (⟨j, hj⟩ : ∃ m, ω ∈ A m)⟩
  have hB_le (j : ℕ) (hj : j ∈ Finset.range N) : μ (B j) ≤ 2 * μ (E ∩ B j) := by
    have habs (k : ℕ) (ω : Ω) : |X k (τ j ω)| = |X k ω| := by
      by_cases hkj : k = j
      · subst hkj; rw [hτ_neg, abs_neg]
      · rw [hτ_same j k ω hkj]
    have hcov : B j ⊆ (E ∩ B j) ∪ (τ j) ⁻¹' (E ∩ B j) := fun ω hω ↦ by
      have hB_inv : τ j ω ∈ B j := ⟨Set.mem_iInter₂.mpr fun i hi hai ↦
        Set.mem_iInter₂.mp hω.1 i hi (by simpa [A, habs] using hai),
        by simpa [A, habs] using hω.2⟩
      have hdiff : S ω - S (τ j ω) = 2 * X j ω := by
        dsimp only [S]
        rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ hj, hτ_neg,
          Finset.sum_congr rfl fun i hi ↦ hτ_same j i ω (Finset.ne_of_mem_erase hi)]
        ring
      have h2t : 2 * t < |S ω| + |S (τ j ω)| := by
        have hjA : t < |X j ω| := hω.2
        have htri : |2 * X j ω| ≤ |S ω| + |S (τ j ω)| := hdiff ▸ abs_sub (S ω) (S (τ j ω))
        rw [abs_mul, abs_of_pos two_pos] at htri; linarith
      rcases lt_or_ge t |S ω| with h1 | h1
      · exact Or.inl ⟨h1, hω⟩
      · exact Or.inr ⟨by change t < |S (τ j ω)|; linarith, hB_inv⟩
    have hpre : μ ((τ j) ⁻¹' (E ∩ B j)) = μ (E ∩ B j) := by
      rw [← Measure.map_apply (hτ_meas j) (hE_meas.inter (hB_meas j)), hτ_map j]
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans_eq (by rw [hpre, two_mul]))
  have hEB_disj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) (fun j ↦ E ∩ B j) :=
    fun _ h₁ _ h₂ hne ↦ (hB_disj h₁ h₂ hne).mono Set.inter_subset_right Set.inter_subset_right
  have hm : μ (⋃ j ∈ Finset.range N, A j) ≤ 2 * μ E := by
    rw [hunion_eq, measure_biUnion_finset hB_disj fun j _ ↦ hB_meas j]
    refine (Finset.sum_le_sum hB_le).trans ?_
    rw [← Finset.mul_sum, ← measure_biUnion_finset hEB_disj fun j _ ↦ hE_meas.inter (hB_meas j)]
    exact mul_le_mul_of_nonneg_left
      (measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)) zero_le
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ E)) hm
  rw [ENNReal.toReal_mul] at hr
  change μ.real (⋃ j ∈ Finset.range N, A j) ≤ 2 * μ.real E at hr
  linarith

private def sharpVal (p : ℕ × Bool) : ℝ :=
  (if p.2 then (1 : ℝ) else -1) * Real.sqrt ((p.1 : ℝ) + 1)

private lemma abs_sharpVal (p : ℕ × Bool) : |sharpVal p| = Real.sqrt ((p.1 : ℝ) + 1) := by
  simp only [sharpVal, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; cases p.2 <;> simp

private lemma integrable_sharpVal : Integrable sharpVal sharpPairPMF.toMeasure := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm,
    show (fun p : ℕ × Bool ↦ ENNReal.ofReal ‖sharpVal p‖) =
      fun p ↦ ENNReal.ofReal (Real.sqrt ((p.1 : ℝ) + 1)) by
      ext p; rw [Real.norm_eq_abs, abs_sharpVal],
    lintegral_sharpPairPMF (fun k ↦ Real.sqrt ((k : ℝ) + 1)) (fun _ ↦ Real.sqrt_nonneg _)]
  have hle (k : ℕ) :
      ENNReal.ofReal (Real.sqrt ((k : ℝ) + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤
        ENNReal.ofReal ((1 : ℝ) / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hk1, Real.rpow_one,
      ← Real.sqrt_eq_rpow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith [Real.mul_self_sqrt hk1.le]
  have hp : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  exact lt_of_le_of_lt (tsum_le_tsum hle) (lt_top_iff_ne_top.mpr hp.tsum_ofReal_ne_top)

private lemma not_integrable_sharpVal_sq :
    ¬ Integrable (fun p : ℕ × Bool ↦ (sharpVal p) ^ 2) sharpPairPMF.toMeasure := fun hnu_int ↦ by
  have hfin := hnu_int.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm,
    show (fun p : ℕ × Bool ↦ ENNReal.ofReal ‖(sharpVal p) ^ 2‖) =
      fun p ↦ ENNReal.ofReal ((p.1 : ℝ) + 1) by
      ext p; rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, abs_sharpVal,
        Real.sq_sqrt (by positivity)],
    lintegral_sharpPairPMF (fun k ↦ (k : ℝ) + 1) (fun _ ↦ by positivity),
    show (fun k : ℕ ↦ ENNReal.ofReal (((k : ℝ) + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) =
      fun (k : ℕ) ↦ ENNReal.ofReal (((k : ℝ) + 2)⁻¹) by ext k; congr 1; field_simp] at hfin
  have hharm : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) :=
    (ENNReal.summable_toReal hfin.ne).congr fun k ↦ by
      rw [ENNReal.toReal_ofReal (by positivity), one_div]
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 2).mp (by simpa [Nat.cast_add] using hharm))

/-- **$L^2$-Sharpness of Hsu–Robbins Complete Convergence**: there exist a probability measure `μ`
on `ℕ → ℕ × Bool` and a mutually independent, identically distributed real sequence `X` such that
`X 0` is integrable with mean `0` (so Kolmogorov's strong law holds), `¬ MemLp (X 0) 2 μ`, and the
complete-convergence series `n ↦ μ.real {ω | 1 < |(∑ i < n + 1, X i ω) / (n + 1)|}` diverges. -/
theorem exists_integrable_not_summable_complete_convergence :
    ∃ (μ : Measure (ℕ → ℕ × Bool)) (_ : IsProbabilityMeasure μ)
      (X : ℕ → (ℕ → ℕ × Bool) → ℝ),
      iIndepFun X μ ∧ (∀ n, IdentDistrib (X n) (X 0) μ μ) ∧
      Integrable (X 0) μ ∧ ∫ ω, X 0 ω ∂μ = 0 ∧ ¬ MemLp (X 0) 2 μ ∧
      ¬ Summable (fun n : ℕ ↦
        μ.real {ω | 1 < |(∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ)|}) := by
  let ν : Measure (ℕ × Bool) := sharpPairPMF.toMeasure
  let μ : Measure (ℕ → ℕ × Bool) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let X : ℕ → (ℕ → ℕ × Bool) → ℝ := fun n ω ↦ sharpVal (ω n)
  have hval_meas : Measurable sharpVal := measurable_of_countable _
  have hX_meas (n : ℕ) : Measurable (X n) := hval_meas.comp (measurable_pi_apply n)
  have hX_indep : iIndepFun X μ := iIndepFun_infinitePi (X := fun _ ↦ sharpVal) fun _ ↦ hval_meas
  have heval (n : ℕ) : μ.map (fun ω ↦ ω n) = ν :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) n
  have hX_ident (n : ℕ) : IdentDistrib (X n) (X 0) μ μ := by
    refine ⟨(hX_meas n).aemeasurable, (hX_meas 0).aemeasurable, ?_⟩
    have hm (j : ℕ) : μ.map (X j) = ν.map sharpVal := by
      change μ.map (sharpVal ∘ fun ω ↦ ω j) = ν.map sharpVal
      rw [← Measure.map_map hval_meas (measurable_pi_apply j), heval j]
    exact (hm n).trans (hm 0).symm
  have hX0_int : Integrable (X 0) μ := (integrable_map_measure hval_meas.aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable).mp ((heval 0).symm ▸ integrable_sharpVal)
  let flipCoord : ℕ → (ℕ → ℕ × Bool) → (ℕ → ℕ × Bool) := fun j ω i ↦
    if i = j then ((ω i).1, !(ω i).2) else ω i
  have hflip_meas (j : ℕ) : Measurable (flipCoord j) := Measurable.of_eval fun i ↦ by
    by_cases hij : i = j
    · subst hij; simp only [flipCoord, ↓reduceIte]
      exact (measurable_of_countable (fun p : ℕ × Bool ↦ (p.1, !p.2))).comp (measurable_pi_apply i)
    · simp only [flipCoord, hij, ↓reduceIte]; exact measurable_pi_apply i
  have hflip_map (j : ℕ) : μ.map (flipCoord j) = μ := by
    let f : ℕ → (ℕ × Bool) → (ℕ × Bool) := fun i ↦ if i = j then (fun p ↦ (p.1, !p.2)) else id
    have heq : flipCoord j = fun ω i ↦ f i (ω i) := by
      ext1 ω; ext1 i; by_cases hij : i = j <;> simp [flipCoord, f, hij]
    rw [heq, Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ ν) fun _ ↦ measurable_of_countable _]
    congr 1 with i; by_cases hij : i = j <;> simp [f, hij, ν, sharpPairPMF_map_flip]
  have hflip_neg (j : ℕ) (ω : ℕ → ℕ × Bool) : X j (flipCoord j ω) = -X j ω := by
    simp only [X, flipCoord, ↓reduceIte, sharpVal]; cases (ω j).2 <;> simp
  have hX0_mean : ∫ ω, X 0 ω ∂μ = 0 := by
    have hinv : ∫ ω, X 0 ω ∂μ = ∫ ω, X 0 (flipCoord 0 ω) ∂μ := by
      conv_lhs => rw [← hflip_map 0]
      exact integral_map (hflip_meas 0).aemeasurable (hX_meas 0).aestronglyMeasurable
    rw [show (fun ω ↦ X 0 (flipCoord 0 ω)) = fun ω ↦ -X 0 ω from funext (hflip_neg 0),
      integral_neg] at hinv
    linarith
  have hnot_L2 : ¬ MemLp (X 0) 2 μ := fun hL2 ↦ not_integrable_sharpVal_sq <| by
    change Integrable (fun p : ℕ × Bool ↦ (sharpVal p) ^ 2) ν
    rw [← heval 0]
    exact (integrable_map_measure (hval_meas.pow_const 2).aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mpr hL2.integrable_sq
  have hnot_sum : ¬ Summable (fun n : ℕ ↦
      μ.real {ω | 1 < |(∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ)|}) := fun hsum ↦ by
    let c₀ : ℝ := (1 - Real.exp (-1)) / 4
    have hc₀_pos : 0 < c₀ := by
      dsimp only [c₀]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    have hlower (n : ℕ) : c₀ * (1 / (n + 1 : ℝ)) ≤
        μ.real {ω | 1 < |(∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ)|} := by
      let N : ℕ := n + 1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      let A : ℕ → Set (ℕ → ℕ × Bool) := fun j ↦ {ω | (N : ℝ) < |X j ω|}
      have hA_meas (j : ℕ) : MeasurableSet (A j) :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX_meas j))
      have hsymm := half_mul_measureReal_biUnion_le hX_meas hflip_meas hflip_map
        (fun j i ω hij ↦ by simp [X, flipCoord, hij]) hflip_neg N (N : ℝ)
      have hA_indep : iIndepSet A μ := (iIndepSet_iff_meas_biInter hA_meas).mpr fun s ↦
        iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX_indep s
          fun _ _ ↦ measurableSet_lt measurable_const continuous_abs.measurable
      have hunion_lb :=
        hA_indep.one_sub_exp_neg_one_mul_min_le_measureReal_biUnion_range N fun j _ ↦ hA_meas j
      have hA_prob (j : ℕ) : μ.real (A j) = 1 / ((N : ℝ) ^ 2 + 1) := by
        have hA_eq : A j = (fun ω : ℕ → ℕ × Bool ↦ ω j) ⁻¹' {p : ℕ × Bool | N ^ 2 ≤ p.1} := by
          ext ω; change (N : ℝ) < |sharpVal (ω j)| ↔ N ^ 2 ≤ (ω j).1
          rw [abs_sharpVal, Real.lt_sqrt hN_pos.le]; exact_mod_cast Nat.lt_succ_iff
        have hmA : μ (A j) = ENNReal.ofReal (1 / ((N : ℝ) ^ 2 + 1)) := by
          rw [hA_eq, ← Measure.map_apply (measurable_pi_apply j) MeasurableSet.of_discrete,
            heval j, sharpPairPMF_tail (N ^ 2)]; push_cast; rfl
        rw [Measure.real, hmA, ENNReal.toReal_ofReal (by positivity)]
      have hsum_A : 1 / (2 * (N : ℝ)) ≤ min 1 (∑ j ∈ Finset.range N, μ.real (A j)) := by
        simp only [hA_prob, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        refine le_min (by rw [div_le_one (by positivity)]; nlinarith) ?_
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hN_cast : (N : ℝ) = (n + 1 : ℝ) := by push_cast [N]; rfl
      have hE_eq : {ω | (N : ℝ) < |∑ i ∈ Finset.range N, X i ω|} =
          {ω | 1 < |(∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ)|} := by
        ext ω; change (N : ℝ) < |∑ i ∈ Finset.range N, X i ω| ↔
          1 < |(∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℝ)|
        rw [abs_div, ← hN_cast, abs_of_pos hN_pos, lt_div_iff₀ hN_pos, one_mul]
      have hexp_nn : 0 ≤ 1 - Real.exp (-1) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
      have hcomb := (mul_le_mul_of_nonneg_left hsum_A hexp_nn).trans hunion_lb
      rw [← hE_eq, ← hN_cast, show c₀ * (1 / (N : ℝ)) =
        (1 / 2 : ℝ) * ((1 - Real.exp (-1)) * (1 / (2 * (N : ℝ)))) by dsimp only [c₀]; ring]
      linarith
    have h1 : Summable (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) := by
      simpa [inv_mul_cancel_left₀ hc₀_pos.ne'] using
        (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlower hsum).mul_left c₀⁻¹
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using h1))
  exact ⟨μ, inferInstance, X, hX_indep, hX_ident, hX0_int, hX0_mean, hnot_L2, hnot_sum⟩

end WitnessesAndSharpness

end ProbabilityTheory
