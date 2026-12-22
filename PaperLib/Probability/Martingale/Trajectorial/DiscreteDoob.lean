module

public import PaperLib.Probability.Martingale.Trajectorial.Pathwise
public import PaperLib.Probability.Martingale.Transform.Basic

import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Probability.Martingale.Basic

/-!
# Discrete-Time Trajectorial Doob $L^p$, $L^2$, and $L^1$ Inequalities

This module lifts the deterministic pathwise bounds in
`PaperLib.Probability.Martingale.Trajectorial.Pathwise` to discrete-time (`ℕ`) martingales and
submartingales via `MeasureTheory.martingaleTransform`:

1. `StronglyAdapted.partialSups`, `Submartingale.integrable_partialSups`, and expectation sign
   theorems for running-maximum martingale transforms.
2. Strong initial-value **(Doob-$L^p$)** (`Submartingale.doobPsi_eLpNorm_partialSups_le`,
   `Submartingale.eLpNorm_rpow_partialSups_le_strong`,
   `Submartingale.integral_rpow_partialSups_le_strong`), strong $L^2$ bounds
   `‖partialSups S T‖_2 ≤ ‖S T‖_2 + ‖S T - S 0‖_2`, and repaired **(Doob-$L^1$)**
   for arbitrary nonnegative martingales and submartingales with `1 ≤ᵐ[μ] S 0`.
3. Sharpness counterexample `exists_pos_submartingale_not_doob_l1` and nontrivial `Bool` witnesses.

## Main declarations

* `MeasureTheory.martingaleTransform_sub_one_eq_sum`, `MeasureTheory.StronglyAdapted.partialSups`,
  `MeasureTheory.Submartingale.integrable_partialSups`,
  `MeasureTheory.Submartingale.integral_sum_partialSups_mul_sub_nonneg`,
  `MeasureTheory.Martingale.integral_sum_partialSups_mul_sub_eq_zero`,
  `MeasureTheory.Submartingale.doobPsi_eLpNorm_partialSups_le`,
  `MeasureTheory.Submartingale.eLpNorm_rpow_partialSups_le_strong`,
  `MeasureTheory.Submartingale.eLpNorm_partialSups_le_of_nonneg`,
  `MeasureTheory.Submartingale.integral_rpow_partialSups_le_strong`,
  `MeasureTheory.Submartingale.integral_sq_partialSups_le_strong`,
  `MeasureTheory.Submartingale.eLpNorm_partialSups_le_add_two`,
  `MeasureTheory.Martingale.eLpNorm_partialSups_le_add_two`,
  `MeasureTheory.Martingale.integral_partialSups_le_doob_l1`,
  `MeasureTheory.Submartingale.integral_partialSups_le_doob_l1_of_one_le_zero`,
  `MeasureTheory.exists_pos_submartingale_not_doob_l1`,
  `MeasureTheory.exists_nontrivial_martingale_strong_doob_lp_l1`.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped NNReal ENNReal Topology

private lemma mul_log_div_le_div_exp_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * Real.log (y / x) ≤ y / Real.exp 1 := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy (mul_pos (Real.exp_pos 1) hx))
  rw [Real.log_div hy.ne' (mul_pos (Real.exp_pos 1) hx).ne',
    Real.log_mul (Real.exp_pos 1).ne' hx.ne', Real.log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hx.le
  rw [Real.log_div hy.ne' hx.ne']
  have h3 : x * (y / (Real.exp 1 * x) - 1) = y / Real.exp 1 - x := by
    field_simp [(Real.exp_pos 1).ne', hx.ne']
  linarith

namespace MeasureTheory

open ProbabilityTheory

/-! ### Discrete submartingale transforms and sharp discrete Doob inequalities -/

section DiscreteTransforms

/-- Bridge identity rewriting `martingaleTransform (fun k ω ↦ H (k - 1) ω) S T ω` as
`∑ i ∈ range T, H i ω * (S (i + 1) ω - S i ω)`. -/
theorem martingaleTransform_sub_one_eq_sum {Ω : Type*} (H S : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    martingaleTransform (fun k ω ↦ H (k - 1) ω) S T ω =
      ∑ i ∈ Finset.range T, H i ω * (S (i + 1) ω - S i ω) := by
  simp [martingaleTransform_def]

/-- Running maximum `partialSups S` of a strongly adapted process `S` is strongly adapted. -/
theorem StronglyAdapted.partialSups {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hS : StronglyAdapted ℱ S) :
    StronglyAdapted ℱ (partialSups S) := fun k ↦ by
  let : MeasurableSpace Ω := ℱ k
  rw [partialSups_apply]
  exact Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg)
    fun j hj ↦ (hS j).mono (ℱ.mono (Finset.mem_Iic.mp hj))

/-- Any finite-horizon running maximum `partialSups S T` of a discrete-time submartingale is
integrable. -/
theorem Submartingale.integrable_partialSups {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hS : Submartingale S ℱ μ) (T : ℕ) :
    Integrable (partialSups S T) μ := by
  rw [partialSups_apply]
  exact Finset.sup'_induction _ _ (p := fun g : Ω → ℝ ↦ Integrable g μ)
    (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦ hS.integrable j

private lemma submartingale_integral_sum_sign
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    [SigmaFiniteFiltration μ ℱ] {S : ℕ → Ω → ℝ} (hS : Submartingale S ℱ μ)
    {H : ℕ → Ω → ℝ} (T : ℕ) (hH : ∀ i < T, StronglyMeasurable[ℱ i] (H i))
    (hH_nn : ∀ i < T, 0 ≤ᵐ[μ] H i)
    (hint : ∀ i < T, Integrable (fun ω ↦ H i ω * (S (i + 1) ω - S i ω)) μ) :
    0 ≤ ∫ ω, ∑ i ∈ Finset.range T, H i ω * (S (i + 1) ω - S i ω) ∂μ := by
  rw [integral_finsetSum _ fun i hi ↦ hint i (Finset.mem_range.mp hi)]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  rw [Finset.mem_range] at hi; rw [← integral_condExp (ℱ.le i)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (hH i hi) (hint i hi)
    ((hS.integrable (i + 1)).sub (hS.integrable i)), hH_nn i hi,
    hS.condExp_sub_nonneg (Nat.le_succ i)] with ω hp hHω hSω
  change 0 ≤ μ[fun x ↦ H i x * (S (i + 1) x - S i x) | ℱ i] ω
  rw [show μ[fun x ↦ H i x * (S (i + 1) x - S i x) | ℱ i] ω =
    H i ω * μ[S (i + 1) - S i | ℱ i] ω from hp]
  exact mul_nonneg hHω hSω

private lemma martingale_integral_sum_mul_sub_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    [SigmaFiniteFiltration μ ℱ] {S : ℕ → Ω → ℝ} (hS : Martingale S ℱ μ)
    {H : ℕ → Ω → ℝ} (T : ℕ) (hH : ∀ i < T, StronglyMeasurable[ℱ i] (H i))
    (hint : ∀ i < T, Integrable (fun ω ↦ H i ω * (S (i + 1) ω - S i ω)) μ) :
    ∫ ω, ∑ i ∈ Finset.range T, H i ω * (S (i + 1) ω - S i ω) ∂μ = 0 := by
  rw [integral_finsetSum _ fun i hi ↦ hint i (Finset.mem_range.mp hi)]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi; rw [← integral_condExp (ℱ.le i)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (hH i hi) (hint i hi)
    ((hS.integrable (i + 1)).sub (hS.integrable i)),
    condExp_sub (hS.integrable (i + 1)) (hS.integrable i) (ℱ i),
    hS.condExp_ae_eq (Nat.le_succ i),
    (condExp_of_stronglyMeasurable (ℱ.le i) (hS.stronglyMeasurable i)
      (hS.integrable i)).eventuallyEq] with ω hp hsub h1 h2
  change μ[fun x ↦ H i x * (S (i + 1) x - S i x) | ℱ i] ω = 0
  rw [show μ[fun x ↦ H i x * (S (i + 1) x - S i x) | ℱ i] ω =
    H i ω * μ[S (i + 1) - S i | ℱ i] ω from hp]
  simp only [Pi.sub_apply, hsub, h1, h2, sub_self, mul_zero]

/-- Nonnegativity of expected running-maximum martingale transforms for submartingales. -/
theorem Submartingale.integral_sum_partialSups_mul_sub_nonneg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    [SigmaFiniteFiltration μ ℱ] {S : ℕ → Ω → ℝ} (hS : Submartingale S ℱ μ)
    (hS0 : 0 ≤ᵐ[μ] S 0) (T : ℕ)
    (hint : ∀ i < T, Integrable (fun ω ↦ partialSups S i ω * (S (i + 1) ω - S i ω)) μ) :
    0 ≤ ∫ ω, ∑ i ∈ Finset.range T, partialSups S i ω * (S (i + 1) ω - S i ω) ∂μ :=
  submartingale_integral_sum_sign hS T (fun i _ ↦ hS.stronglyAdapted.partialSups i)
    (fun i _ ↦ hS0.mono fun ω hω ↦ hω.trans (le_partialSups_of_le S (Nat.zero_le i) ω)) hint

/-- Vanishing of expected `h (partialSups S i)` martingale transforms for martingales. -/
theorem Martingale.integral_sum_partialSups_mul_sub_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    [SigmaFiniteFiltration μ ℱ] {S : ℕ → Ω → ℝ} (hS : Martingale S ℱ μ)
    (h : ℝ → ℝ) (hh : Measurable h) (T : ℕ)
    (hint : ∀ i < T, Integrable (fun ω ↦ h (partialSups S i ω) * (S (i + 1) ω - S i ω)) μ) :
    ∫ ω, ∑ i ∈ Finset.range T, h (partialSups S i ω) * (S (i + 1) ω - S i ω) ∂μ = 0 :=
  martingale_integral_sum_mul_sub_eq_zero hS T
    (fun i _ ↦ (hh.comp (hS.stronglyAdapted.partialSups i).measurable).stronglyMeasurable) hint

/-- Nonpositivity of expected `h (partialSups S i)` martingale transforms for submartingales when
`h (partialSups S i) ≤ᵐ[μ] 0`. -/
theorem Submartingale.integral_sum_comp_partialSups_mul_sub_nonpos
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    [SigmaFiniteFiltration μ ℱ] {S : ℕ → Ω → ℝ} (hS : Submartingale S ℱ μ)
    (h : ℝ → ℝ) (hh : Measurable h) (T : ℕ)
    (hnonpos : ∀ i < T, (fun ω ↦ h (partialSups S i ω)) ≤ᵐ[μ] 0)
    (hint : ∀ i < T, Integrable (fun ω ↦ h (partialSups S i ω) * (S (i + 1) ω - S i ω)) μ) :
    ∫ ω, ∑ i ∈ Finset.range T, h (partialSups S i ω) * (S (i + 1) ω - S i ω) ∂μ ≤ 0 := by
  have hneg := submartingale_integral_sum_sign hS T (H := fun i ω ↦ -h (partialSups S i ω))
    (fun i _ ↦ (hh.comp (hS.stronglyAdapted.partialSups i).measurable).stronglyMeasurable.neg)
    (fun i hi ↦ (hnonpos i hi).mono fun _ hω ↦ neg_nonneg.mpr hω)
    (fun i hi ↦ (hint i hi).neg.congr (.of_forall fun _ ↦ by simp))
  rw [show (fun ω ↦ ∑ i ∈ Finset.range T, -h (partialSups S i ω) * (S (i + 1) ω - S i ω)) =
    fun ω ↦ -∑ i ∈ Finset.range T, h (partialSups S i ω) * (S (i + 1) ω - S i ω) by
      ext; simp [Finset.sum_neg_distrib], integral_neg] at hneg
  linarith

end DiscreteTransforms

/-! ### Strong initial-value Doob $L^p$ / $L^2$ and sharp discrete Doob $L^1$ inequalities -/

section SharpDiscreteDoob

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

private lemma sm_min_max (m : MeasurableSpace Ω) {f : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (N : ℕ) :
    StronglyMeasurable[m] (fun ω ↦ min (max (f ω) 0) (N : ℝ)) :=
  (hf.sup stronglyMeasurable_const).inf stronglyMeasurable_const

private lemma partialSups_succ_of_lt {S : ℕ → Ω → ℝ} {i : ℕ} {ω : Ω}
    (h0 : 0 ≤ S 0 ω) (hlt : S (i + 1) ω < 0) :
    partialSups S (i + 1) ω = partialSups S i ω := by
  have hm_nn := h0.trans (le_partialSups_of_le (fun k ↦ S k ω) (Nat.zero_le i))
  simp only [Pi.partialSups_apply]
  change partialSups (fun k ↦ S k ω) (Order.succ i) = partialSups (fun k ↦ S k ω) i
  rw [partialSups_succ]; exact sup_eq_left.mpr (hlt.le.trans hm_nn)

private lemma partialSups_ae_eq_posPart {S : ℕ → Ω → ℝ} (hS0 : 0 ≤ᵐ[μ] S 0) (k : ℕ) :
    partialSups S k =ᵐ[μ] partialSups (fun j ω ↦ max (S j ω) 0) k := by
  filter_upwards [hS0] with ω hω
  simp only [Pi.partialSups_apply]
  exact le_antisymm (partialSups_le _ _ _ fun j hj ↦
      (le_max_left (S j ω) 0).trans (le_partialSups_of_le (fun j ↦ max (S j ω) 0) hj))
    (partialSups_le _ _ _ fun j hj ↦ max_le (le_partialSups_of_le (fun j ↦ S j ω) hj)
      ((hω : 0 ≤ S 0 ω).trans (le_partialSups_of_le (fun j ↦ S j ω) (Nat.zero_le k))))

private lemma integrable_mul_of_min_integral_le {H Y : Ω → ℝ}
    (hH : StronglyMeasurable H) (hY : StronglyMeasurable Y) (hH_nn : 0 ≤ᵐ[μ] H)
    (hY_nn : ∀ ω, 0 ≤ Y ω) (C : ℝ)
    (hB_int : ∀ N : ℕ, Integrable (fun ω ↦ min (max (H ω) 0) (N : ℝ) * Y ω) μ)
    (h_le : ∀ N : ℕ, ∫ ω, min (max (H ω) 0) (N : ℝ) * Y ω ∂μ ≤ C) :
    Integrable (fun ω ↦ H ω * Y ω) μ := by
  let B : ℕ → Ω → ℝ := fun N ω ↦ min (max (H ω) 0) (N : ℝ)
  have hmct : ∫⁻ ω, ENNReal.ofReal (max (H ω) 0 * Y ω) ∂μ < ⊤ := by
    have hsup : ∀ ω, ENNReal.ofReal (max (H ω) 0 * Y ω) =
        ⨆ N : ℕ, ENNReal.ofReal (B N ω * Y ω) := fun ω ↦ by
      refine le_antisymm ?_ (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (hY_nn ω)))
      obtain ⟨N, hN⟩ := exists_nat_ge (max (H ω) 0)
      exact le_iSup_of_le N (ENNReal.ofReal_le_ofReal (by rw [show B N ω = max (H ω) 0 from
        min_eq_left hN]))
    simp_rw [hsup]
    rw [lintegral_iSup (f := fun N ω ↦ ENNReal.ofReal (B N ω * Y ω))
      (fun N ↦ ENNReal.measurable_ofReal.comp ((sm_min_max mΩ hH N).mul hY).measurable)
      (fun _ _ hNM ω ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min le_rfl (Nat.cast_le.mpr hNM)) (hY_nn ω)))]
    refine (iSup_le fun N ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
    rw [← ofReal_integral_eq_lintegral_ofReal (hB_int N)
      (.of_forall fun ω ↦ mul_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg N)) (hY_nn ω))]
    exact ENNReal.ofReal_le_ofReal (h_le N)
  have hmax_int : Integrable (fun ω ↦ max (H ω) 0 * Y ω) μ := by
    refine ⟨((hH.sup stronglyMeasurable_const).mul hY).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    rwa [show (fun ω ↦ ‖max (H ω) 0 * Y ω‖ₑ) = fun ω ↦ ENNReal.ofReal (max (H ω) 0 * Y ω) by
      ext ω; exact Real.eNorm_of_nonneg (mul_nonneg (le_max_right _ _) (hY_nn ω))]
  exact hmax_int.congr (hH_nn.mono fun ω hω ↦ congrArg (· * Y ω) (max_eq_left hω))

private lemma integrable_pos_mul_negPart_succ_of_submartingale [IsFiniteMeasure μ]
    {S H : ℕ → Ω → ℝ} (hS : Submartingale S ℱ μ)
    (hH_sm : ∀ i, StronglyMeasurable[ℱ i] (H i)) (hH_nn : ∀ i, 0 ≤ᵐ[μ] H i)
    (hH_neg : ∀ i, ∀ᵐ ω ∂μ, S (i + 1) ω < 0 → H (i + 1) ω = H i ω) {T : ℕ}
    (hint_pos : ∀ i < T, Integrable (fun ω ↦ H i ω * max (S (i + 1) ω) 0) μ)
    (hS0_nn : 0 ≤ᵐ[μ] S 0) :
    ∀ i < T, Integrable (fun ω ↦ H i ω * max (-S (i + 1) ω) 0) μ ∧
      Integrable (fun ω ↦ H i ω * max (-S i ω) 0) μ := by
  have step_succ : ∀ i, Integrable (fun ω ↦ H i ω * max (S (i + 1) ω) 0) μ →
      Integrable (fun ω ↦ H i ω * max (-S i ω) 0) μ →
      Integrable (fun ω ↦ H i ω * max (-S (i + 1) ω) 0) μ := fun i hi_pos hi_neg ↦ by
    let B : ℕ → Ω → ℝ := fun N ω ↦ min (max (H i ω) 0) (N : ℝ)
    have hB_sm : ∀ N, StronglyMeasurable[ℱ i] (B N) := fun N ↦ sm_min_max (ℱ i) (hH_sm i) N
    have hB_bdd : ∀ N, ∀ᵐ ω ∂μ, ‖B N ω‖ ≤ (N : ℝ) := fun N ↦ .of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg N))]
      exact min_le_right _ _
    refine integrable_mul_of_min_integral_le (Y := fun ω ↦ max (-S (i + 1) ω) 0)
      ((hH_sm i).mono (ℱ.le i))
      (((hS.stronglyMeasurable (i + 1)).mono (ℱ.le (i + 1))).neg.sup stronglyMeasurable_const)
      (hH_nn i) (fun _ ↦ le_max_right _ _)
      (∫ ω, H i ω * max (S (i + 1) ω) 0 ∂μ + ∫ ω, H i ω * max (-S i ω) 0 ∂μ)
      (fun N ↦ (hS.integrable (i + 1)).neg.pos_part.bdd_mul
        ((hB_sm N).mono (ℱ.le i)).aestronglyMeasurable (hB_bdd N)) fun N ↦ ?_
    have hBm : AEStronglyMeasurable (B N) μ := ((hB_sm N).mono (ℱ.le i)).aestronglyMeasurable
    have hmul := hS.integral_mul_le (Nat.le_succ i) (hB_sm N)
      (.of_forall fun ω ↦ le_min (le_max_right _ _) (Nat.cast_nonneg N))
      ((hS.integrable i).bdd_mul hBm (hB_bdd N)) ((hS.integrable (i + 1)).bdd_mul hBm (hB_bdd N))
    have hi_p := (hS.integrable (i + 1)).pos_part.bdd_mul hBm (hB_bdd N)
    have hi_n := (hS.integrable (i + 1)).neg.pos_part.bdd_mul hBm (hB_bdd N)
    have h0_p := (hS.integrable i).pos_part.bdd_mul hBm (hB_bdd N)
    have h0_n := (hS.integrable i).neg.pos_part.bdd_mul hBm (hB_bdd N)
    simp only [Pi.neg_apply] at hi_n h0_n
    have hdec : ∀ j, (fun ω ↦ B N ω * S j ω) =
        fun ω ↦ B N ω * max (S j ω) 0 - B N ω * max (-S j ω) 0 := fun j ↦ by
      ext ω; rcases le_total 0 (S j ω) with h | h <;> simp [h, neg_nonneg.mpr, neg_nonpos.mpr]
    rw [hdec (i + 1), hdec i, integral_sub hi_p hi_n, integral_sub h0_p h0_n] at hmul
    have h0_nn : 0 ≤ ∫ ω, B N ω * max (S i ω) 0 ∂μ := integral_nonneg fun ω ↦
      mul_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg N)) (le_max_right _ _)
    have hB_le : ∀ᵐ ω ∂μ, B N ω ≤ H i ω :=
      (hH_nn i).mono fun _ hω ↦ (min_le_left _ _).trans (le_of_eq (max_eq_left hω))
    linarith [integral_mono_ae hi_p hi_pos
        (hB_le.mono fun _ hω ↦ mul_le_mul_of_nonneg_right hω (le_max_right _ _)),
      integral_mono_ae h0_n hi_neg
        (hB_le.mono fun _ hω ↦ mul_le_mul_of_nonneg_right hω (le_max_right _ _))]
  intro i hi; induction i with
  | zero =>
    have h0 : Integrable (fun ω ↦ H 0 ω * max (-S 0 ω) 0) μ := (integrable_zero _ _ _).congr
      (hS0_nn.mono fun _ hω ↦ by simp [max_eq_right (neg_nonpos.mpr (hω : 0 ≤ S 0 _))])
    exact ⟨step_succ 0 (hint_pos 0 hi) h0, h0⟩
  | succ k ih =>
    have hk1 : Integrable (fun ω ↦ H (k + 1) ω * max (-S (k + 1) ω) 0) μ :=
      (ih (Nat.lt_of_succ_lt hi)).1.congr ((hH_neg k).mono fun ω hω ↦ by
        rcases lt_or_ge (S (k + 1) ω) 0 with hlt | hge
        · exact congrArg (· * max (-S (k + 1) ω) 0) (hω hlt).symm
        · simp [max_eq_right (neg_nonpos.mpr hge)])
    exact ⟨step_succ (k + 1) (hint_pos (k + 1) hi) hk1, hk1⟩

private lemma integrable_mul_sub_of_pos_neg (H S : ℕ → Ω → ℝ) (i : ℕ)
    (hp1 : Integrable (fun ω ↦ H i ω * max (S (i + 1) ω) 0) μ)
    (hp0 : Integrable (fun ω ↦ H i ω * max (S i ω) 0) μ)
    (hn1 : Integrable (fun ω ↦ H i ω * max (-S (i + 1) ω) 0) μ)
    (hn0 : Integrable (fun ω ↦ H i ω * max (-S i ω) 0) μ) :
    Integrable (fun ω ↦ H i ω * (S (i + 1) ω - S i ω)) μ := by
  rw [show (fun ω ↦ H i ω * (S (i + 1) ω - S i ω)) =
      fun ω ↦ (H i ω * max (S (i + 1) ω) 0 - H i ω * max (-S (i + 1) ω) 0) -
        (H i ω * max (S i ω) 0 - H i ω * max (-S i ω) 0) by
    ext ω; rcases le_total 0 (S (i + 1) ω) with h1 | h1 <;> rcases le_total 0 (S i ω) with h2 | h2
    all_goals simp [h1, h2, neg_nonneg.mpr, neg_nonpos.mpr]
    all_goals ring]
  exact (hp1.sub hn1).sub (hp0.sub hn0)

private lemma integrable_rpow_ofReal_nn {f : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf_nn : 0 ≤ᵐ[μ] f) (hmem : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ f ω ^ p) μ := by
  have hnorm := (integrable_norm_rpow_iff hmem.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).mpr hmem
  rw [ENNReal.toReal_ofReal hp.le] at hnorm
  exact hnorm.congr (hf_nn.mono fun ω hω ↦ by dsimp only; rw [Real.norm_of_nonneg hω])

private lemma eLpNorm_ofReal_rpow_eq {f : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf_nn : 0 ≤ᵐ[μ] f) (hmem : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p = ∫ ω, f ω ^ p ∂μ := by
  have hint_nn : 0 ≤ ∫ ω, f ω ^ p ∂μ :=
    integral_nonneg_of_ae (hf_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)
  have heq : eLpNorm f (ENNReal.ofReal p) μ = (ENNReal.ofReal (∫ ω, f ω ^ p ∂μ)) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
      ENNReal.ofReal_ne_top hmem.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
      ofReal_integral_eq_lintegral_ofReal (integrable_rpow_ofReal_nn hp hf_nn hmem)
        (hf_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)]
    congr 1; refine lintegral_congr_ae (hf_nn.mono fun ω hω ↦ ?_)
    have hω' : 0 ≤ f ω := hω
    dsimp only; rw [Real.eNorm_of_nonneg hω', ENNReal.ofReal_rpow_of_nonneg hω' hp.le]
  rw [heq, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hint_nn, ← Real.rpow_mul hint_nn,
    one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma eLpNorm_zero_eq_zero_of_partialSups_eq_zero {S : ℕ → Ω → ℝ} {p : ℝ}
    (hp : 0 < p) (hS0 : 0 ≤ᵐ[μ] S 0) {T : ℕ}
    (h0_mem : MemLp (S 0) (ENNReal.ofReal p) μ)
    (hMT_mem : MemLp (partialSups S T) (ENNReal.ofReal p) μ)
    (hu0 : (eLpNorm (partialSups S T) (ENNReal.ofReal p) μ).toReal = 0) :
    (eLpNorm (S 0) (ENNReal.ofReal p) μ).toReal = 0 := by
  have hM_nn := hS0.mono fun ω hω ↦
    (hω : 0 ≤ S 0 ω).trans (le_partialSups_of_le S (Nat.zero_le T) ω)
  have hle := integral_mono_ae (integrable_rpow_ofReal_nn hp hS0 h0_mem)
    (integrable_rpow_ofReal_nn hp hM_nn hMT_mem) (hS0.mono fun ω hω ↦
      Real.rpow_le_rpow hω (le_partialSups_of_le S (Nat.zero_le T) ω) hp.le)
  rw [← eLpNorm_ofReal_rpow_eq hp hS0 h0_mem, ← eLpNorm_ofReal_rpow_eq hp hM_nn hMT_mem,
    hu0, Real.zero_rpow hp.ne'] at hle
  by_contra hne
  linarith [Real.rpow_pos_of_pos (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)) p]

private lemma submartingale_memLp_partialSups_of_memLp
    {S : ℕ → Ω → ℝ} {p : ℝ} (hS : Submartingale S ℱ μ) (hS0 : 0 ≤ᵐ[μ] S 0) (hp : 1 < p)
    {T : ℕ} (hmem : MemLp (S T) (ENNReal.ofReal p) μ) :
    (∀ j ≤ T, MemLp (fun ω ↦ max (S j ω) 0) (ENNReal.ofReal p) μ) ∧
      (∀ i ≤ T, MemLp (partialSups S i) (ENNReal.ofReal p) μ) := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hS_pos : Submartingale (fun t ω ↦ max (S t ω) 0) ℱ μ := hS.pos
  have hSj_pos : ∀ j ≤ T, MemLp (fun ω ↦ max (S j ω) 0) (ENNReal.ofReal p) μ := fun j hj ↦
    hS_pos.memLp_of_le hj (.of_forall fun _ ↦ le_max_right _ _) hp_enn (hmem.sup MemLp.zero)
  exact ⟨hSj_pos, fun i hi ↦ (hS_pos.memLp_partialSups
    (fun _ ↦ .of_forall fun _ ↦ le_max_right _ _) hp_enn (hSj_pos i hi)).ae_eq
      (partialSups_ae_eq_posPart hS0 i).symm⟩

private lemma partialSups_rpow_sub_one_memLp
    {S : ℕ → Ω → ℝ} {p : ℝ} (hS0 : 0 ≤ᵐ[μ] S 0) (hp : 1 < p)
    {i : ℕ} (hMi : MemLp (partialSups S i) (ENNReal.ofReal p) μ) :
    MemLp (fun ω ↦ partialSups S i ω ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) μ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hdiv := hMi.norm_rpow_div (q := ENNReal.ofReal (p - 1))
    (Or.inr (ENNReal.ofReal_ne_zero_iff.mpr hp1)) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp1.le, ← ENNReal.ofReal_div_of_pos hp1] at hdiv
  refine hdiv.ae_eq (hS0.mono fun ω hω ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg ((hω : 0 ≤ S 0 ω).trans (le_partialSups_of_le S (Nat.zero_le i) ω))]

private lemma ennreal_holderConjugate_ofReal {p : ℝ} (hp : 1 < p) :
    ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  exact ⟨by rw [← ENNReal.ofReal_inv_of_pos hpq.symm.pos, ← ENNReal.ofReal_inv_of_pos hpq.pos,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.symm.pos.le) (inv_nonneg.mpr hpq.pos.le),
    hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩

private lemma martingale_memLp_partialSups {S : ℕ → Ω → ℝ}
    (hS : Martingale S ℱ μ) {T : ℕ} (hmem : MemLp (S T) 2 μ) :
    (∀ j ≤ T, MemLp (S j) 2 μ) ∧ (∀ i ≤ T, MemLp (partialSups S i) 2 μ) := by
  have hSj : ∀ j ≤ T, MemLp (S j) 2 μ := fun j hj ↦
    (MemLp.condExp (m := ℱ j) one_le_two hmem).ae_eq (hS.condExp_ae_eq hj)
  refine ⟨hSj, fun i hi ↦ (hS.memLp_partialSups_norm one_le_two (hSj i hi)).mono
    ((hS.stronglyAdapted.partialSups i).mono (ℱ.le i)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)⟩
  simp only [Pi.partialSups_apply]
  have hm_nn := (norm_nonneg (S 0 ω)).trans (le_partialSups_of_le (fun k ↦ ‖S k ω‖) (Nat.zero_le i))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hm_nn, abs_le]
  refine ⟨?_, partialSups_le _ _ _ fun j hj ↦
    (le_abs_self _).trans (le_partialSups_of_le (fun k ↦ ‖S k ω‖) hj)⟩
  have h0 := le_partialSups_of_le (fun k ↦ ‖S k ω‖) (Nat.zero_le i); rw [Real.norm_eq_abs] at h0
  exact (by linarith [neg_abs_le (S 0 ω)] : -partialSups (fun k ↦ ‖S k ω‖) i ≤ S 0 ω).trans
    (le_partialSups_of_le (fun k ↦ S k ω) (Nat.zero_le i))

private lemma integral_sq_partialSups_le_strong_of_sum {S : ℕ → Ω → ℝ} (T : ℕ)
    (hMT : Integrable (fun ω ↦ partialSups S T ω ^ 2) μ)
    (hST : Integrable (fun ω ↦ S T ω ^ 2) μ) (hS0 : Integrable (fun ω ↦ S 0 ω ^ 2) μ)
    (hint_sum : Integrable (fun ω ↦
      ∑ i ∈ Finset.range T, partialSups S i ω * (S (i + 1) ω - S i ω)) μ)
    (hsum_nn : 0 ≤ ∫ ω, ∑ i ∈ Finset.range T, partialSups S i ω * (S (i + 1) ω - S i ω) ∂μ) :
    ∫ ω, partialSups S T ω ^ 2 ∂μ ≤ 4 * ∫ ω, S T ω ^ 2 ∂μ - 2 * ∫ ω, S 0 ω ^ 2 ∂μ := by
  have hdiff : Integrable (fun ω ↦ 4 * S T ω ^ 2 - 2 * S 0 ω ^ 2) μ :=
    (hST.const_mul 4).sub (hS0.const_mul 2)
  have hmono := integral_mono hMT (hdiff.sub (hint_sum.const_mul 4)) fun ω ↦ by
    simpa only [Pi.sub_apply, Pi.partialSups_apply] using
      partialSups_sq_le_four_mul_sq_sub_two_mul_sq_sub_sum (fun k ↦ S k ω) T
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub hdiff (hint_sum.const_mul 4), integral_sub (hST.const_mul 4) (hS0.const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  linarith

private lemma eLpNorm_partialSups_sub_le_two_of_sum {S : ℕ → Ω → ℝ} (T : ℕ)
    (hMT : MemLp (partialSups S T) 2 μ) (hST : MemLp (S T) 2 μ) (hS0 : MemLp (S 0) 2 μ)
    (hint_sum : Integrable (fun ω ↦
      ∑ i ∈ Finset.range T, (partialSups S i ω - S 0 ω) * (S (i + 1) ω - S i ω)) μ)
    (hsum_nn : 0 ≤ ∫ ω,
      ∑ i ∈ Finset.range T, (partialSups S i ω - S 0 ω) * (S (i + 1) ω - S i ω) ∂μ) :
    eLpNorm (partialSups S T - S T) 2 μ ≤ eLpNorm (S T - S 0) 2 μ := by
  have hL := hMT.sub hST
  have hR := hST.sub hS0
  have hR2 : Integrable (fun ω ↦ (S T ω - S 0 ω) ^ 2) μ := by
    simpa only [Pi.sub_apply] using hR.integrable_sq
  have hint_mono := integral_mono hL.integrable_sq (hR2.sub (hint_sum.const_mul 2)) fun ω ↦ by
    have hcomp := trajectorial_l2_sub_completion (fun k ↦ S k ω) T
    have hsum_sq : 0 ≤ ∑ i ∈ Finset.range T,
        (partialSups (fun k ↦ S k ω) (i + 1) - partialSups (fun k ↦ S k ω) i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [Pi.sub_apply, Pi.partialSups_apply] at hcomp ⊢; linarith
  simp only [Pi.sub_apply] at hint_mono
  rw [integral_sub hR2 (hint_sum.const_mul 2), integral_const_mul] at hint_mono
  have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hsq_eq : ∀ {f : Ω → ℝ}, MemLp f 2 μ →
      (eLpNorm f 2 μ).toReal ^ (2 : ℝ) = ∫ ω, f ω ^ 2 ∂μ := fun {f} hf ↦ by
    have h1 := eLpNorm_ofReal_rpow_eq two_pos (.of_forall fun _ ↦ norm_nonneg _) (h2 ▸ hf.norm)
    rw [h2, eLpNorm_norm f] at h1
    · rw [h1]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    · exact hf.aestronglyMeasurable
  rw [← ENNReal.ofReal_toReal hL.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hR.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_iff ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg two_pos).mp (by
      rw [hsq_eq hL, hsq_eq hR]; simp only [Pi.sub_apply]; linarith))

private lemma eLpNorm_partialSups_le_add_of_sub {S : ℕ → Ω → ℝ} {T : ℕ}
    (h : eLpNorm (partialSups S T - S T) 2 μ ≤ eLpNorm (S T - S 0) 2 μ) :
    eLpNorm (partialSups S T) 2 μ ≤ eLpNorm (S T) 2 μ + eLpNorm (S T - S 0) 2 μ :=
  calc eLpNorm (partialSups S T) 2 μ
      = eLpNorm (S T + (partialSups S T - S T)) 2 μ := by
        congr 1; ext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring
    _ ≤ eLpNorm (S T) 2 μ + eLpNorm (partialSups S T - S T) 2 μ := eLpNorm_add_le one_le_two
    _ ≤ eLpNorm (S T) 2 μ + eLpNorm (S T - S 0) 2 μ := add_le_add_right h _

private lemma integral_partialSups_le_doob_l1_of_sum_nonpos
    {S : ℕ → Ω → ℝ} (hS : Submartingale S ℱ μ) {T : ℕ}
    (hint_ST : Integrable (fun ω ↦ S T ω * Real.log (S T ω)) μ)
    (hMT : Integrable (partialSups S T) μ)
    (h0_log : Integrable (fun ω ↦ S 0 ω * Real.log (S 0 ω)) μ)
    (hpath : ∀ᵐ ω ∂μ, partialSups S T ω ≤ (Real.exp 1 / (Real.exp 1 - 1)) *
      (S T ω * Real.log (S T ω) + S 0 ω - S 0 ω * Real.log (S 0 ω) +
        ∑ i ∈ Finset.range T, doobL1Multiplier (partialSups S i ω) * (S (i + 1) ω - S i ω)))
    (hint_mult : ∀ i < T,
      Integrable (fun ω ↦ doobL1Multiplier (partialSups S i ω) * (S (i + 1) ω - S i ω)) μ)
    (hsum_nonpos : ∫ ω,
      ∑ i ∈ Finset.range T, doobL1Multiplier (partialSups S i ω) * (S (i + 1) ω - S i ω) ∂μ ≤ 0) :
    ∫ ω, partialSups S T ω ∂μ ≤ (Real.exp 1 / (Real.exp 1 - 1)) *
      (∫ ω, S T ω * Real.log (S T ω) ∂μ + ∫ ω, S 0 ω ∂μ -
        ∫ ω, S 0 ω * Real.log (S 0 ω) ∂μ) := by
  have hint_sum := integrable_finsetSum (Finset.range T) fun i hi ↦
    hint_mult i (Finset.mem_range.mp hi)
  have h12 : Integrable (fun ω ↦ S T ω * Real.log (S T ω) + S 0 ω) μ :=
    hint_ST.add (hS.integrable 0)
  have hbase : Integrable (fun ω ↦ S T ω * Real.log (S T ω) + S 0 ω - S 0 ω * Real.log (S 0 ω)) μ :=
    h12.sub h0_log
  have hepos : 0 < Real.exp 1 / (Real.exp 1 - 1) :=
    div_pos (Real.exp_pos 1) (by linarith [Real.add_one_lt_exp one_ne_zero])
  have hmono := integral_mono_ae hMT
    ((hbase.add hint_sum).const_mul (Real.exp 1 / (Real.exp 1 - 1)))
    hpath
  rw [integral_const_mul] at hmono
  simp only [Pi.add_apply] at hmono
  rw [integral_add hbase hint_sum, integral_sub h12 h0_log, integral_add hint_ST (hS.integrable 0)]
    at hmono
  nlinarith

variable [IsFiniteMeasure μ]

private lemma integrable_rpow_partialSups_mul_sub
    {S : ℕ → Ω → ℝ} {p : ℝ} (hS : Submartingale S ℱ μ) (hS0 : 0 ≤ᵐ[μ] S 0) (hp : 1 < p)
    {T : ℕ} (hmem : MemLp (S T) (ENNReal.ofReal p) μ) :
    ∀ i < T, Integrable (fun ω ↦ partialSups S i ω ^ (p - 1) * (S (i + 1) ω - S i ω)) μ := by
  obtain ⟨hSj_pos, hMi_lp⟩ := submartingale_memLp_partialSups_of_memLp hS hS0 hp hmem
  have := ennreal_holderConjugate_ofReal hp
  have h_holder : ∀ i ≤ T, ∀ j ≤ T,
      Integrable (fun ω ↦ partialSups S i ω ^ (p - 1) * max (S j ω) 0) μ := fun i hi j hj ↦
    (partialSups_rpow_sub_one_memLp hS0 hp (hMi_lp i hi)).integrable_mul (hSj_pos j hj)
  have hneg := integrable_pos_mul_negPart_succ_of_submartingale
    (H := fun i ω ↦ partialSups S i ω ^ (p - 1)) hS
    (fun i ↦ ((hS.stronglyAdapted.partialSups i).measurable.pow_const (p - 1)).stronglyMeasurable)
    (fun i ↦ hS0.mono fun ω hω ↦
      Real.rpow_nonneg ((hω : 0 ≤ S 0 ω).trans (le_partialSups_of_le S (Nat.zero_le i) ω)) _)
    (fun i ↦ hS0.mono fun ω hω hlt ↦ congrArg (· ^ (p - 1)) (partialSups_succ_of_lt hω hlt))
    (fun i hi ↦ h_holder i hi.le (i + 1) hi) hS0
  exact fun i hi ↦ integrable_mul_sub_of_pos_neg (fun i ω ↦ partialSups S i ω ^ (p - 1)) S i
    (h_holder i hi.le (i + 1) hi) (h_holder i hi.le i hi.le) (hneg i hi).1 (hneg i hi).2

/-- Sharp $\psi$-inversion **(Doob-$L^p$)** norm inequality (`1 < p`) for submartingales with
`0 ≤ᵐ[μ] S 0`: `doobPsi p ‖S 0‖_p ‖partialSups S T‖_p ≤ ‖S T‖_p`. -/
theorem Submartingale.doobPsi_eLpNorm_partialSups_le
    {S : ℕ → Ω → ℝ} {p : ℝ} (hS : Submartingale S ℱ μ) (hS0 : 0 ≤ᵐ[μ] S 0)
    (T : ℕ) (hp : 1 < p) (hmem : MemLp (S T) (ENNReal.ofReal p) μ) :
    doobPsi p (eLpNorm (S 0) (ENNReal.ofReal p) μ).toReal
        (eLpNorm (partialSups S T) (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm (S T) (ENNReal.ofReal p) μ).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨hSj_pos, hMi_lp⟩ := submartingale_memLp_partialSups_of_memLp hS hS0 hp hmem
  have hM_nn := hS0.mono fun ω hω ↦
    (hω : 0 ≤ S 0 ω).trans (le_partialSups_of_le S (Nat.zero_le T) ω)
  have h0_mem := (hSj_pos 0 (Nat.zero_le T)).ae_eq (hS0.mono fun _ hω ↦ max_eq_left hω)
  set u := (eLpNorm (partialSups S T) (ENNReal.ofReal p) μ).toReal
  set c₀ := (eLpNorm (S 0) (ENNReal.ofReal p) μ).toReal
  set v := (eLpNorm (S T) (ENNReal.ofReal p) μ).toReal
  rcases (ENNReal.toReal_nonneg : 0 ≤ u).eq_or_lt with hu0 | hu_pos
  · have hu_eq : u = 0 := hu0.symm
    have hc0 : c₀ = 0 :=
      eLpNorm_zero_eq_zero_of_partialSups_eq_zero hp0 hS0 h0_mem (hMi_lp T le_rfl) hu_eq
    rw [hu_eq, hc0, doobPsi_self hp le_rfl]; exact ENNReal.toReal_nonneg
  · rw [doobPsi_le_iff_rpow_le hp hu_pos]
    have hMq := partialSups_rpow_sub_one_memLp hS0 hp (hMi_lp T le_rfl)
    have := ennreal_holderConjugate_ofReal hp
    have hint_mult : ∀ i < T,
        Integrable (fun ω ↦ doobLpMultiplier p (partialSups S i ω) * (S (i + 1) ω - S i ω)) μ :=
      fun i hi ↦ by
        simpa only [doobLpMultiplier_def, mul_assoc] using
          (integrable_rpow_partialSups_mul_sub hS hS0 hp hmem i hi).const_mul (-(p ^ 2 / (p - 1)))
    have hsum_nonpos := hS.integral_sum_comp_partialSups_mul_sub_nonpos (doobLpMultiplier p)
      ((measurable_id.pow_const (p - 1)).const_mul _) T
      (fun i _ ↦ hS0.mono fun ω hω ↦ doobLpMultiplier_nonpos hp
        ((hω : 0 ≤ S 0 ω).trans (le_partialSups_of_le S (Nat.zero_le i) ω))) hint_mult
    have hf1 := (integrable_finsetSum (Finset.range T) fun i hi ↦
      hint_mult i (Finset.mem_range.mp hi)).const_mul (1 / p)
    have hf2 : Integrable (fun ω ↦ p / (p - 1) * (partialSups S T ω ^ (p - 1) * ‖S T ω‖)) μ :=
      (hMq.integrable_mul hmem.norm).const_mul (p / (p - 1))
    have hf3 := (integrable_rpow_ofReal_nn hp0 hS0 h0_mem).const_mul (1 / (p - 1))
    have h12 : Integrable (fun ω ↦ 1 / p * ∑ i ∈ Finset.range T,
        doobLpMultiplier p (partialSups S i ω) * (S (i + 1) ω - S i ω) +
        p / (p - 1) * (partialSups S T ω ^ (p - 1) * ‖S T ω‖)) μ := hf1.add hf2
    have hmono := integral_mono_ae (integrable_rpow_ofReal_nn hp0 hM_nn (hMi_lp T le_rfl))
      (h12.sub hf3) (hS0.mono fun ω h0ω ↦ by
        have hbd := partialSups_rpow_le_div_mul_sum_doobLpMultiplier hp (s := fun k ↦ S k ω) T h0ω
        have hle := mul_le_mul_of_nonneg_left (le_abs_self (S T ω))
          (Real.rpow_nonneg (h0ω.trans (le_partialSups_of_le S (Nat.zero_le T) ω)) (p - 1))
        simp only [Pi.sub_apply, Pi.partialSups_apply, Real.norm_eq_abs] at hbd hle ⊢
        linarith [mul_le_mul_of_nonneg_left hle (div_nonneg hp0.le hp1.le)])
    simp only [Pi.sub_apply] at hmono
    rw [integral_sub h12 hf3, integral_add hf1 hf2, integral_const_mul, integral_const_mul,
      integral_const_mul, ← eLpNorm_ofReal_rpow_eq hp0 hM_nn (hMi_lp T le_rfl),
      ← eLpNorm_ofReal_rpow_eq hp0 hS0 h0_mem] at hmono
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (Real.HolderConjugate.conjExponent hp).symm
      (hM_nn.mono fun _ h ↦ Real.rpow_nonneg h _) (.of_forall fun _ ↦ norm_nonneg _) hMq hmem.norm
    have hInt_M : ∫ ω, (partialSups S T ω ^ (p - 1)) ^ (p / (p - 1)) ∂μ = u ^ p := by
      have hcongr : (fun ω ↦ (partialSups S T ω ^ (p - 1)) ^ (p / (p - 1))) =ᵐ[μ]
          fun ω ↦ partialSups S T ω ^ p :=
        hM_nn.mono fun ω hm ↦ by dsimp only; rw [← Real.rpow_mul hm, mul_div_cancel₀ _ hp1.ne']
      rw [integral_congr_ae hcongr]
      exact (eLpNorm_ofReal_rpow_eq hp0 hM_nn (hMi_lp T le_rfl)).symm
    have hInt_ST : ∫ ω, ‖S T ω‖ ^ p ∂μ = v ^ p := by
      have hv := eLpNorm_ofReal_rpow_eq hp0 (.of_forall fun _ ↦ norm_nonneg _) hmem.norm
      rw [eLpNorm_norm (S T) hmem.aestronglyMeasurable] at hv
      exact hv.symm
    rw [show p.conjExponent = p / (p - 1) from rfl, hInt_M, hInt_ST, ← Real.rpow_mul hu_pos.le,
      show p * (1 / (p / (p - 1))) = p - 1 by field_simp [hp0.ne'],
      ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one] at hholder
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hp0.le) hsum_nonpos,
      mul_le_mul_of_nonneg_left hholder (div_nonneg hp0.le hp1.le)]

/-- Strong initial-value **(Doob-$L^p$)** in `eLpNorm` form (`1 < p`, `0 ≤ᵐ[μ] S 0`). -/
theorem Submartingale.eLpNorm_rpow_partialSups_le_strong
    {S : ℕ → Ω → ℝ} {p : ℝ} (hS : Submartingale S ℱ μ) (hS0 : 0 ≤ᵐ[μ] S 0)
    (T : ℕ) (hp : 1 < p) (hmem : MemLp (S T) (ENNReal.ofReal p) μ) :
    (eLpNorm (partialSups S T) (ENNReal.ofReal p) μ).toReal ^ p ≤
      (p / (p - 1)) ^ p * (eLpNorm (S T) (ENNReal.ofReal p) μ).toReal ^ p -
        (p / (p - 1)) * (eLpNorm (S 0) (ENNReal.ofReal p) μ).toReal ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpsi := hS.doobPsi_eLpNorm_partialSups_le hS0 T hp hmem
  set u := (eLpNorm (partialSups S T) (ENNReal.ofReal p) μ).toReal
  set c₀ := (eLpNorm (S 0) (ENNReal.ofReal p) μ).toReal
  set v := (eLpNorm (S T) (ENNReal.ofReal p) μ).toReal
  rcases (ENNReal.toReal_nonneg : 0 ≤ u).eq_or_lt with hu0 | hu_pos
  · obtain ⟨hSj_pos, hMi_lp⟩ := submartingale_memLp_partialSups_of_memLp hS hS0 hp hmem
    have h0_mem := (hSj_pos 0 (Nat.zero_le T)).ae_eq (hS0.mono fun _ hω ↦ max_eq_left hω)
    have hu_eq : u = 0 := hu0.symm
    have hc0 : c₀ = 0 :=
      eLpNorm_zero_eq_zero_of_partialSups_eq_zero hp0 hS0 h0_mem (hMi_lp T le_rfl) hu_eq
    rw [hu_eq, hc0, Real.zero_rpow hp0.ne', mul_zero, sub_zero]
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg hp0.le (sub_pos.mpr hp).le) p)
      (Real.rpow_nonneg ENNReal.toReal_nonneg p)
  · have hmul := mul_le_mul_of_nonneg_left ((doobPsi_le_iff_rpow_le hp hu_pos).mp hpsi) hp0.le
    have hy := doobYoungHomogeneous_nonneg hp hu_pos.le (ENNReal.toReal_nonneg : 0 ≤ v)
    linarith [show p * ((p / (p - 1)) * u ^ (p - 1) * v) = (p ^ 2 / (p - 1)) * u ^ (p - 1) * v by
        ring, show p * ((1 / (p - 1)) * c₀ ^ p) = (p / (p - 1)) * c₀ ^ p by ring]

/-- Classical **(Doob-$L^p$)** in `eLpNorm` form (`ℝ` exponent) requiring only `0 ≤ᵐ[μ] S 0`. -/
theorem Submartingale.eLpNorm_ofReal_partialSups_le_of_nonneg
    {S : ℕ → Ω → ℝ} {p : ℝ} (hS : Submartingale S ℱ μ) (hS0 : 0 ≤ᵐ[μ] S 0)
    (T : ℕ) (hp : 1 < p) (hmem : MemLp (S T) (ENNReal.ofReal p) μ) :
    eLpNorm (partialSups S T) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (S T) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨_, hMi_lp⟩ := submartingale_memLp_partialSups_of_memLp hS hS0 hp hmem
  have hpsi := hS.doobPsi_eLpNorm_partialSups_le hS0 T hp hmem; rw [doobPsi_def] at hpsi
  have hc_nn : 0 ≤ (eLpNorm (S 0) (ENNReal.ofReal p) μ).toReal ^ p /
      (p * (eLpNorm (partialSups S T) (ENNReal.ofReal p) μ).toReal ^ (p - 1)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (show ((p - 1) / p) *
      (eLpNorm (partialSups S T) (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm (S T) (ENNReal.ofReal p) μ).toReal by linarith) (div_nonneg hp0.le hp1.le)
  rw [show (p / (p - 1)) * (((p - 1) / p) * (eLpNorm (partialSups S T) (ENNReal.ofReal p) μ).toReal)
    = (eLpNorm (partialSups S T) (ENNReal.ofReal p) μ).toReal by field_simp [hp0.ne', hp1.ne']]
    at hmul
  rw [← ENNReal.ofReal_toReal (hMi_lp T le_rfl).eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top, ← ENNReal.ofReal_mul (div_nonneg hp0.le hp1.le)]
  exact ENNReal.ofReal_le_ofReal hmul

/-- Classical **(Doob-$L^p$)** in `eLpNorm` form (`ℝ≥0∞` exponent) requiring only `0 ≤ᵐ[μ] S 0`. -/
theorem Submartingale.eLpNorm_partialSups_le_of_nonneg
    {S : ℕ → Ω → ℝ} {p : ℝ≥0∞} (hS : Submartingale S ℱ μ) (hS0 : 0 ≤ᵐ[μ] S 0)
    (T : ℕ) (hp : 1 < p) (hp_top : p ≠ ∞) (hmem : MemLp (S T) p μ) :
    eLpNorm (partialSups S T) p μ ≤ (p / (p - 1)) * eLpNorm (S T) p μ := by
  have hp_real : 1 < p.toReal := by
    rwa [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top]
  have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
  have hconst : ENNReal.ofReal (p.toReal / (p.toReal - 1)) = p / (p - 1) := by
    rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr hp_real), ENNReal.ofReal_sub _ zero_le_one,
      hp_eq, ENNReal.ofReal_one]
  have h := hS.eLpNorm_ofReal_partialSups_le_of_nonneg hS0 T hp_real (hp_eq.symm ▸ hmem)
  rwa [hp_eq, hconst] at h

/-- Strong initial-value **(Doob-$L^p$)** maximal inequality (`1 < p`, `0 ≤ᵐ[μ] S 0`, `0 ≤ᵐ[μ] S T`)
on finite measure spaces. -/
theorem Submartingale.integral_rpow_partialSups_le_strong
    {S : ℕ → Ω → ℝ} {p : ℝ} (hS : Submartingale S ℱ μ) (hS0 : 0 ≤ᵐ[μ] S 0)
    (T : ℕ) (hST : 0 ≤ᵐ[μ] S T) (hp : 1 < p) (hmem : MemLp (S T) (ENNReal.ofReal p) μ) :
    ∫ ω, partialSups S T ω ^ p ∂μ ≤
      (p / (p - 1)) ^ p * ∫ ω, S T ω ^ p ∂μ - (p / (p - 1)) * ∫ ω, S 0 ω ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hSj_pos, hMi_lp⟩ := submartingale_memLp_partialSups_of_memLp hS hS0 hp hmem
  have hstr := hS.eLpNorm_rpow_partialSups_le_strong hS0 T hp hmem
  rwa [eLpNorm_ofReal_rpow_eq hp0
      (hS0.mono fun ω hω ↦ (hω : 0 ≤ S 0 ω).trans (le_partialSups_of_le S (Nat.zero_le T) ω))
      (hMi_lp T le_rfl),
    eLpNorm_ofReal_rpow_eq hp0 hST hmem,
    eLpNorm_ofReal_rpow_eq hp0 hS0
      ((hSj_pos 0 (Nat.zero_le T)).ae_eq (hS0.mono fun _ hω ↦ max_eq_left hω))] at hstr

/-- Classical **(Doob-$L^p$)** integral inequality with only `0 ≤ᵐ[μ] S 0` and `0 ≤ᵐ[μ] S T`. -/
theorem Submartingale.integral_rpow_partialSups_le_of_nonneg
    {S : ℕ → Ω → ℝ} {p : ℝ} (hS : Submartingale S ℱ μ) (hS0 : 0 ≤ᵐ[μ] S 0)
    (T : ℕ) (hST : 0 ≤ᵐ[μ] S T) (hp : 1 < p) (hmem : MemLp (S T) (ENNReal.ofReal p) μ) :
    ∫ ω, partialSups S T ω ^ p ∂μ ≤ (p / (p - 1)) ^ p * ∫ ω, S T ω ^ p ∂μ := by
  have h0_nn : 0 ≤ (p / (p - 1)) * ∫ ω, S 0 ω ^ p ∂μ := mul_nonneg
    (div_nonneg (zero_lt_one.trans hp).le (sub_pos.mpr hp).le)
    (integral_nonneg_of_ae (hS0.mono fun _ hω ↦ Real.rpow_nonneg hω p))
  linarith [hS.integral_rpow_partialSups_le_strong hS0 T hST hp hmem]

/-- Cox–Burkholder–Peškir $L^2$ specialization for submartingales (`0 ≤ᵐ[μ] S 0`). -/
theorem Submartingale.integral_sq_partialSups_le_strong
    {S : ℕ → Ω → ℝ} (hS : Submartingale S ℱ μ) (hS0 : 0 ≤ᵐ[μ] S 0)
    (T : ℕ) (hmem : MemLp (S T) 2 μ) :
    ∫ ω, partialSups S T ω ^ 2 ∂μ ≤ 4 * ∫ ω, S T ω ^ 2 ∂μ - 2 * ∫ ω, S 0 ω ^ 2 ∂μ := by
  have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  obtain ⟨hSj_pos, hMi_lp⟩ := submartingale_memLp_partialSups_of_memLp hS hS0 one_lt_two (h2 ▸ hmem)
  rw [h2] at hSj_pos hMi_lp
  have h0_mem := (hSj_pos 0 (Nat.zero_le T)).ae_eq (hS0.mono fun _ hω ↦ max_eq_left hω)
  have hint_step : ∀ i < T, Integrable (fun ω ↦ partialSups S i ω * (S (i + 1) ω - S i ω)) μ :=
    fun i hi ↦ by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
        integrable_rpow_partialSups_mul_sub hS hS0 one_lt_two (h2 ▸ hmem) i hi
  exact integral_sq_partialSups_le_strong_of_sum T (hMi_lp T le_rfl).integrable_sq
    hmem.integrable_sq h0_mem.integrable_sq
    (integrable_finsetSum _ fun i hi ↦ hint_step i (Finset.mem_range.mp hi))
    (hS.integral_sum_partialSups_mul_sub_nonneg hS0 T hint_step)

/-- Signed Cox–Burkholder–Peškir $L^2$ specialization for martingales (no sign assumptions). -/
theorem Martingale.integral_sq_partialSups_le_strong
    {S : ℕ → Ω → ℝ} (hS : Martingale S ℱ μ) (T : ℕ) (hmem : MemLp (S T) 2 μ) :
    ∫ ω, partialSups S T ω ^ 2 ∂μ ≤ 4 * ∫ ω, S T ω ^ 2 ∂μ - 2 * ∫ ω, S 0 ω ^ 2 ∂μ := by
  obtain ⟨hSj, hMi⟩ := martingale_memLp_partialSups hS hmem
  have hint_step : ∀ i < T, Integrable (fun ω ↦ partialSups S i ω * (S (i + 1) ω - S i ω)) μ :=
    fun i hi ↦ (hMi i hi.le).integrable_mul ((hSj (i + 1) hi).sub (hSj i hi.le))
  have hsum_zero := hS.integral_sum_partialSups_mul_sub_eq_zero id measurable_id T hint_step
  simp only [id_eq] at hsum_zero
  exact integral_sq_partialSups_le_strong_of_sum T (hMi T le_rfl).integrable_sq hmem.integrable_sq
    (hSj 0 (Nat.zero_le T)).integrable_sq
    (integrable_finsetSum _ fun i hi ↦ hint_step i (Finset.mem_range.mp hi)) hsum_zero.ge

/-- $L^2$ excess bound `‖partialSups S T - S T‖_2 ≤ ‖S T - S 0‖_2` for submartingales with
`0 ≤ᵐ[μ] S 0`. -/
theorem Submartingale.eLpNorm_partialSups_sub_le_two
    {S : ℕ → Ω → ℝ} (hS : Submartingale S ℱ μ) (hS0 : 0 ≤ᵐ[μ] S 0)
    (T : ℕ) (hmem : MemLp (S T) 2 μ) :
    eLpNorm (partialSups S T - S T) 2 μ ≤ eLpNorm (S T - S 0) 2 μ := by
  have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  obtain ⟨hSj_pos, hMi_lp⟩ := submartingale_memLp_partialSups_of_memLp hS hS0 one_lt_two (h2 ▸ hmem)
  rw [h2] at hSj_pos hMi_lp
  have h0_mem := (hSj_pos 0 (Nat.zero_le T)).ae_eq (hS0.mono fun _ hω ↦ max_eq_left hω)
  let H : ℕ → Ω → ℝ := fun i ω ↦ partialSups S i ω - S 0 ω
  have hH_sm : ∀ i, StronglyMeasurable[ℱ i] (H i) := fun i ↦
    (hS.stronglyAdapted.partialSups i).sub ((hS.stronglyAdapted 0).mono (ℱ.mono (Nat.zero_le i)))
  have hH_nn : ∀ i, 0 ≤ᵐ[μ] H i := fun i ↦
    .of_forall fun ω ↦ sub_nonneg.mpr (le_partialSups_of_le S (Nat.zero_le i) ω)
  have h_pos : ∀ i ≤ T, ∀ j ≤ T, Integrable (fun ω ↦ H i ω * max (S j ω) 0) μ := fun i hi j hj ↦
    ((hMi_lp i hi).sub h0_mem).integrable_mul (hSj_pos j hj)
  have hneg := integrable_pos_mul_negPart_succ_of_submartingale hS hH_sm hH_nn
    (fun i ↦ hS0.mono fun ω hω hlt ↦ congrArg (· - S 0 ω) (partialSups_succ_of_lt hω hlt))
    (fun i hi ↦ h_pos i hi.le (i + 1) hi) hS0
  have hint_step : ∀ i < T, Integrable (fun ω ↦ H i ω * (S (i + 1) ω - S i ω)) μ := fun i hi ↦
    integrable_mul_sub_of_pos_neg H S i (h_pos i hi.le (i + 1) hi) (h_pos i hi.le i hi.le)
      (hneg i hi).1 (hneg i hi).2
  exact eLpNorm_partialSups_sub_le_two_of_sum T (hMi_lp T le_rfl) hmem h0_mem
    (integrable_finsetSum _ fun i hi ↦ hint_step i (Finset.mem_range.mp hi))
    (submartingale_integral_sum_sign hS T (fun i _ ↦ hH_sm i) (fun i _ ↦ hH_nn i) hint_step)

/-- Signed $L^2$ excess bound `‖partialSups S T - S T‖_2 ≤ ‖S T - S 0‖_2` for arbitrary
$L^2$-martingales (no sign assumptions). -/
theorem Martingale.eLpNorm_partialSups_sub_le_two
    {S : ℕ → Ω → ℝ} (hS : Martingale S ℱ μ) (T : ℕ) (hmem : MemLp (S T) 2 μ) :
    eLpNorm (partialSups S T - S T) 2 μ ≤ eLpNorm (S T - S 0) 2 μ := by
  obtain ⟨hSj, hMi⟩ := martingale_memLp_partialSups hS hmem
  have hint_step : ∀ i < T,
      Integrable (fun ω ↦ (partialSups S i ω - S 0 ω) * (S (i + 1) ω - S i ω)) μ := fun i hi ↦
    ((hMi i hi.le).sub (hSj 0 (Nat.zero_le T))).integrable_mul ((hSj (i + 1) hi).sub (hSj i hi.le))
  exact eLpNorm_partialSups_sub_le_two_of_sum T (hMi T le_rfl) hmem (hSj 0 (Nat.zero_le T))
    (integrable_finsetSum _ fun i hi ↦ hint_step i (Finset.mem_range.mp hi))
    (martingale_integral_sum_mul_sub_eq_zero hS T (fun i _ ↦ (hS.stronglyAdapted.partialSups i).sub
      ((hS.stronglyAdapted 0).mono (ℱ.mono (Nat.zero_le i)))) hint_step).ge

/-- Sharp $L^2$ triangle-type Doob bound `‖partialSups S T‖_2 ≤ ‖S T‖_2 + ‖S T - S 0‖_2` for
submartingales with `0 ≤ᵐ[μ] S 0`. -/
theorem Submartingale.eLpNorm_partialSups_le_add_two
    {S : ℕ → Ω → ℝ} (hS : Submartingale S ℱ μ) (hS0 : 0 ≤ᵐ[μ] S 0)
    (T : ℕ) (hmem : MemLp (S T) 2 μ) :
    eLpNorm (partialSups S T) 2 μ ≤ eLpNorm (S T) 2 μ + eLpNorm (S T - S 0) 2 μ :=
  eLpNorm_partialSups_le_add_of_sub (hS.eLpNorm_partialSups_sub_le_two hS0 T hmem)

/-- Signed sharp $L^2$ triangle-type Doob bound `‖partialSups S T‖_2 ≤ ‖S T‖_2 + ‖S T - S 0‖_2`
for arbitrary $L^2$-martingales (no sign assumptions). -/
theorem Martingale.eLpNorm_partialSups_le_add_two
    {S : ℕ → Ω → ℝ} (hS : Martingale S ℱ μ) (T : ℕ) (hmem : MemLp (S T) 2 μ) :
    eLpNorm (partialSups S T) 2 μ ≤ eLpNorm (S T) 2 μ + eLpNorm (S T - S 0) 2 μ :=
  eLpNorm_partialSups_le_add_of_sub (hS.eLpNorm_partialSups_sub_le_two T hmem)

private lemma neg_exp_neg_one_le_mul_log {u : ℝ} (hu : 0 ≤ u) :
    -Real.exp (-1) ≤ u * Real.log u := by
  have h := Real.mul_log_sub_mul_log_ge (Real.exp_pos (-1)) hu
  rw [Real.log_exp] at h; linarith

private lemma submartingale_integrable_posPart_mul_log
    {S : ℕ → Ω → ℝ} (hS : Submartingale S ℱ μ) {T : ℕ} (hST : 0 ≤ᵐ[μ] S T)
    (hint : Integrable (fun ω ↦ S T ω * Real.log (S T ω)) μ) :
    ∀ j ≤ T, Integrable (fun ω ↦ max (S j ω) 0 * Real.log (max (S j ω) 0)) μ := by
  let φ : ℝ → ℝ := (fun t ↦ t * Real.log t) ∘ fun u ↦ max u (Real.exp (-1))
  have himg : (fun u : ℝ ↦ max u (Real.exp (-1))) '' Set.univ = Set.Ici (Real.exp (-1)) := by
    ext t; exact ⟨fun ⟨_, _, hu⟩ ↦ hu ▸ le_max_right _ _, fun ht ↦ ⟨t, trivial, max_eq_left ht⟩⟩
  have hg_mono : MonotoneOn (fun t ↦ t * Real.log t) (Set.Ici (Real.exp (-1))) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) Real.continuous_mul_log.continuousOn
      (Real.differentiableOn_mul_log.mono fun _ ht ↦
        ((Real.exp_pos (-1)).trans (interior_Ici.subset ht)).ne') fun t ht ↦ by
      rw [interior_Ici] at ht; rw [Real.deriv_mul_log ((Real.exp_pos (-1)).trans ht).ne']
      linarith [Real.log_le_log (Real.exp_pos (-1)) ht.le, Real.log_exp (-1 : ℝ)]
  have hφ_cvx : ConvexOn ℝ Set.univ φ :=
    (himg ▸ Real.convexOn_mul_log.subset (fun _ ht ↦ (Real.exp_pos (-1)).le.trans ht)
      (convex_Ici _)).comp ((convexOn_id convex_univ).sup (convexOn_const _ convex_univ))
      (himg ▸ hg_mono)
  have hφ_cont : Continuous φ := Real.continuous_mul_log.comp (continuous_id.max continuous_const)
  have hφ_bd : ∀ u : ℝ, -Real.exp (-1) ≤ φ u ∧ φ u ≤ max (u * Real.log u) 0 := fun u ↦ by
    refine ⟨neg_exp_neg_one_le_mul_log (le_trans (Real.exp_pos (-1)).le (le_max_right _ _)), ?_⟩
    rcases le_total u (Real.exp (-1)) with h | h
    · rw [show φ u = -Real.exp (-1) by simp [φ, max_eq_right h]]
      linarith [le_max_right (u * Real.log u) 0, Real.exp_pos (-1)]
    · simpa only [φ, Function.comp_apply, max_eq_left h] using le_max_left _ _
  have hST_pos_log : Integrable (fun ω ↦ max (S T ω) 0 * Real.log (max (S T ω) 0)) μ :=
    hint.congr (hST.mono fun ω hω ↦ by
      have hω' : 0 ≤ S T ω := hω; dsimp only; rw [max_eq_left hω'])
  have hφ_ST : Integrable (φ ∘ fun ω ↦ max (S T ω) 0) μ := integrable_of_le_of_le
    (hφ_cont.comp_stronglyMeasurable (((hS.stronglyMeasurable T).mono (ℱ.le T)).sup
      stronglyMeasurable_const)).aestronglyMeasurable
    (.of_forall fun _ ↦ (hφ_bd _).1) (.of_forall fun _ ↦ (hφ_bd _).2) (integrable_const _)
    hST_pos_log.pos_part
  intro j hj
  have hjensen := _root_.ConvexOn.map_condExp_le_univ (ℱ.le j) hφ_cvx
    hφ_cont.lowerSemicontinuous (hS.integrable T).pos_part hφ_ST
  have hS_pos : Submartingale (fun t ω ↦ max (S t ω) 0) ℱ μ := hS.pos
  have hφ_Sj : Integrable (φ ∘ fun ω ↦ max (S j ω) 0) μ := integrable_of_le_of_le
    (hφ_cont.comp_stronglyMeasurable (((hS.stronglyMeasurable j).mono (ℱ.le j)).sup
      stronglyMeasurable_const)).aestronglyMeasurable (.of_forall fun _ ↦ (hφ_bd _).1)
    ((hS_pos.ae_le_condExp hj).mp (hjensen.mono fun _ hjω hle ↦
      (hg_mono (le_max_right _ _) (le_max_right _ _) (max_le_max hle le_rfl)).trans hjω))
    (integrable_const _) integrable_condExp
  refine integrable_of_le_of_le (Real.continuous_mul_log.comp_stronglyMeasurable
      (((hS.stronglyMeasurable j).mono (ℱ.le j)).sup stronglyMeasurable_const)).aestronglyMeasurable
    (.of_forall fun _ ↦ neg_exp_neg_one_le_mul_log (le_max_right _ _))
    (.of_forall fun ω ↦ ?_) (integrable_const _) hφ_Sj.pos_part
  rcases le_total (max (S j ω) 0) (Real.exp (-1)) with h | h
  · exact (Real.mul_log_nonpos (le_max_right _ _)
      (h.trans (Real.exp_le_one_iff.mpr (by norm_num)))).trans (le_max_right _ _)
  · simpa only [φ, Function.comp_apply, max_eq_left h] using
      le_max_left (max (S j ω) 0 * Real.log (max (S j ω) 0)) 0

private lemma integrable_log_pos_mul_of_le
    {M Z : Ω → ℝ} (hM_sm : AEStronglyMeasurable M μ) (hZ_sm : AEStronglyMeasurable Z μ)
    (hM_nn : 0 ≤ᵐ[μ] M) (hZ_nn : 0 ≤ᵐ[μ] Z)
    (hM_int : Integrable M μ) (hZ_log : Integrable (fun ω ↦ Z ω * Real.log (Z ω)) μ) :
    Integrable (fun ω ↦ max (Real.log (M ω)) 0 * Z ω) μ := by
  refine integrable_of_le_of_le
    (((Real.measurable_log.comp_aemeasurable hM_sm.aemeasurable).aestronglyMeasurable.sup
      aestronglyMeasurable_const).mul hZ_sm)
    (hZ_nn.mono fun _ hZ ↦ mul_nonneg (le_max_right _ _) hZ)
    ?_ (integrable_const 0) (hZ_log.pos_part.add (hM_int.div_const (Real.exp 1)))
  filter_upwards [hM_nn, hZ_nn] with ω hm hZ
  have hZ' : 0 ≤ Z ω := hZ
  rcases le_or_gt (M ω) 1 with hm1 | hm1
  · rw [max_eq_right (Real.log_nonpos hm hm1), zero_mul]
    exact add_nonneg (le_max_right _ _) (div_nonneg hm (Real.exp_pos 1).le)
  · rw [max_eq_left (Real.log_nonneg hm1.le)]
    rcases hZ'.eq_or_lt with hz | hZ_pos
    · rw [← hz, mul_zero]; exact add_nonneg (le_max_right _ _) (div_nonneg hm (Real.exp_pos 1).le)
    · have hdiv := mul_log_div_le_div_exp_one hZ_pos (zero_lt_one.trans hm1)
      rw [Real.log_div (zero_lt_one.trans hm1).ne' hZ_pos.ne', mul_sub] at hdiv
      dsimp only [Pi.add_apply]; linarith [le_max_left (Z ω * Real.log (Z ω)) 0]

/-- Sharp discrete **(Doob-$L^1$)** maximal inequality for any nonnegative martingale
(`0 ≤ᵐ[μ] S T`) under terminal $L \log L$ integrability. -/
theorem Martingale.integral_partialSups_le_doob_l1
    {S : ℕ → Ω → ℝ} (hS : Martingale S ℱ μ) {T : ℕ} (hST : 0 ≤ᵐ[μ] S T)
    (hint : Integrable (fun ω ↦ S T ω * Real.log (S T ω)) μ) :
    ∫ ω, partialSups S T ω ∂μ ≤ (Real.exp 1 / (Real.exp 1 - 1)) *
      (∫ ω, S T ω * Real.log (S T ω) ∂μ + ∫ ω, S 0 ω ∂μ -
        ∫ ω, S 0 ω * Real.log (S 0 ω) ∂μ) := by
  have hSj_nn : ∀ j ≤ T, 0 ≤ᵐ[μ] S j := fun j hj ↦ by
    filter_upwards [hS.condExp_ae_eq hj, condExp_nonneg (m := ℱ j) hST] with _ he hce
    simpa only [he] using hce
  have hS0_nn := hSj_nn 0 (Nat.zero_le T)
  have hpos_log := submartingale_integrable_posPart_mul_log hS.submartingale hST hint
  have h0_log : Integrable (fun ω ↦ S 0 ω * Real.log (S 0 ω)) μ :=
    (hpos_log 0 (Nat.zero_le T)).congr (hS0_nn.mono fun ω hω ↦ by
      have hω' : 0 ≤ S 0 ω := hω; dsimp only; rw [max_eq_left hω'])
  have hzero_on_le : ∀ᵐ ω ∂μ, ∀ j ≤ T, S 0 ω ≤ 0 → S j ω = 0 := by
    let A₀ : Set Ω := {ω | S 0 ω ≤ 0}
    have hA₀_m : MeasurableSet[ℱ 0] A₀ := (hS.stronglyMeasurable 0).measurable measurableSet_Iic
    have hA₀_0 : S 0 =ᵐ[μ.restrict A₀] 0 := by
      filter_upwards [ae_restrict_of_ae hS0_nn, ae_restrict_mem (ℱ.le 0 _ hA₀_m)] with _ h1 h2
      exact le_antisymm h2 h1
    have hall := (ae_ball_iff (Finset.Iic T).countable_toSet).mpr fun j hj ↦
      (ae_restrict_iff' (ℱ.le 0 _ hA₀_m)).mp ((integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_ae (hSj_nn j (Finset.mem_Iic.mp hj))) (hS.integrable j).integrableOn).mp
        (by rw [← hS.setIntegral_eq (Nat.zero_le j) hA₀_m]; exact integral_eq_zero_of_ae hA₀_0))
    filter_upwards [hall] with ω hω j hj h0
    simpa only [Pi.zero_apply] using hω j (Finset.mem_Iic.mpr hj) h0
  have hint_mult : ∀ i < T,
      Integrable (fun ω ↦ doobL1Multiplier (partialSups S i ω) * (S (i + 1) ω - S i ω)) μ := by
    intro i hi
    have hM_sm := hS.stronglyAdapted.partialSups i
    have h_pos_mul : ∀ j ≤ T, Integrable (fun ω ↦ max (Real.log (partialSups S i ω)) 0 * S j ω) μ :=
      fun j hj ↦ (integrable_log_pos_mul_of_le (hM_sm.mono (ℱ.le i)).aestronglyMeasurable
        (((hS.stronglyMeasurable j).mono (ℱ.le j)).sup
          stronglyMeasurable_const).aestronglyMeasurable
        (hS0_nn.mono fun ω hω ↦ hω.trans (le_partialSups_of_le S (Nat.zero_le i) ω))
        (.of_forall fun _ ↦ le_max_right _ 0) (hS.submartingale.integrable_partialSups i)
        (hpos_log j hj)).congr ((hSj_nn j hj).mono fun ω hω ↦ by
          have hω' : 0 ≤ S j ω := hω; dsimp only [Pi.sup_apply]; rw [max_eq_left hω'])
    let Hneg : Ω → ℝ := fun ω ↦ max (-Real.log (partialSups S i ω)) 0
    have hHneg_sm : StronglyMeasurable[ℱ i] Hneg :=
      ((Real.measurable_log.comp hM_sm.measurable).neg.max measurable_const).stronglyMeasurable
    have h_neg_prev : Integrable (fun ω ↦ Hneg ω * S i ω) μ := by
      refine integrable_of_le_of_le (((hHneg_sm.mono (ℱ.le i)).mul
        ((hS.stronglyMeasurable i).mono (ℱ.le i))).aestronglyMeasurable)
        ((hSj_nn i hi.le).mono fun _ hω ↦ mul_nonneg (le_max_right _ _) hω)
        ?_ (integrable_const 0) (integrable_const (Real.exp (-1)))
      filter_upwards [hS0_nn, hSj_nn i hi.le, hzero_on_le] with ω h0 _ hzw
      rcases (h0 : 0 ≤ S 0 ω).eq_or_lt with hz | h0_pos
      · rw [hzw i hi.le hz.symm.le, mul_zero]; exact (Real.exp_pos (-1)).le
      · have hm := h0_pos.trans_le (le_partialSups_of_le S (Nat.zero_le i) ω)
        rcases le_or_gt (partialSups S i ω) 1 with hm1 | hm1
        · have hnn := neg_nonneg.mpr (Real.log_nonpos hm.le hm1)
          have h1 := mul_le_mul_of_nonneg_left (le_partialSups_of_le S (le_refl i) ω) hnn
          dsimp only [Hneg]; rw [max_eq_left hnn]; linarith [neg_exp_neg_one_le_mul_log hm.le]
        · dsimp only [Hneg]; rw [max_eq_right (neg_nonpos.mpr (Real.log_nonneg hm1.le)), zero_mul]
          exact (Real.exp_pos (-1)).le
    have h_neg_succ : Integrable (fun ω ↦ Hneg ω * S (i + 1) ω) μ := by
      let B : ℕ → Ω → ℝ := fun N ω ↦ min (max (Hneg ω) 0) (N : ℝ)
      have hB_sm : ∀ N, StronglyMeasurable[ℱ i] (B N) := fun N ↦ sm_min_max (ℱ i) hHneg_sm N
      have hB_bdd : ∀ N, ∀ᵐ ω ∂μ, ‖B N ω‖ ≤ (N : ℝ) := fun N ↦ .of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg N))]
        exact min_le_right _ _
      refine (integrable_mul_of_min_integral_le (Y := fun ω ↦ max (S (i + 1) ω) 0)
        (hHneg_sm.mono (ℱ.le i))
        (((hS.stronglyMeasurable (i + 1)).mono (ℱ.le (i + 1))).sup stronglyMeasurable_const)
        (.of_forall fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
        (∫ ω, Hneg ω * S i ω ∂μ) (fun N ↦ (hS.integrable (i + 1)).pos_part.bdd_mul
          ((hB_sm N).mono (ℱ.le i)).aestronglyMeasurable (hB_bdd N)) fun N ↦ ?_).congr
        ((hSj_nn (i + 1) hi).mono fun ω hω ↦ by
          have hω' : 0 ≤ S (i + 1) ω := hω; dsimp only; rw [max_eq_left hω'])
      have hBm : AEStronglyMeasurable (B N) μ := ((hB_sm N).mono (ℱ.le i)).aestronglyMeasurable
      have h_eq1 : ∫ ω, B N ω * max (S (i + 1) ω) 0 ∂μ = ∫ ω, B N ω * S (i + 1) ω ∂μ :=
        integral_congr_ae ((hSj_nn (i + 1) hi).mono fun ω hω ↦ by
          have hω' : 0 ≤ S (i + 1) ω := hω; dsimp only; rw [max_eq_left hω'])
      have h_eq2 : ∫ ω, B N ω * S (i + 1) ω ∂μ = ∫ ω, B N ω * S i ω ∂μ := by
        rw [← integral_condExp (ℱ.le i)]; refine integral_congr_ae ?_
        filter_upwards [condExp_mul_of_stronglyMeasurable_left (hB_sm N)
          ((hS.integrable (i + 1)).bdd_mul hBm (hB_bdd N)) (hS.integrable (i + 1)),
          hS.condExp_ae_eq (Nat.le_succ i)] with ω hp hc
        change μ[fun x ↦ B N x * S (i + 1) x | ℱ i] ω = B N ω * S i ω
        rw [show μ[fun x ↦ B N x * S (i + 1) x | ℱ i] ω =
          B N ω * μ[S (i + 1) | ℱ i] ω from hp, hc]
      linarith [integral_mono_ae ((hS.integrable i).bdd_mul hBm (hB_bdd N)) h_neg_prev
        ((hSj_nn i hi.le).mono fun _ hω ↦ mul_le_mul_of_nonneg_right
          ((min_le_left _ _).trans (max_eq_left (le_max_right _ _)).le) hω)]
    rw [show (fun ω ↦ doobL1Multiplier (partialSups S i ω) * (S (i + 1) ω - S i ω)) =
        fun ω ↦ (Hneg ω * S (i + 1) ω - Hneg ω * S i ω) -
          (max (Real.log (partialSups S i ω)) 0 * S (i + 1) ω -
            max (Real.log (partialSups S i ω)) 0 * S i ω) by
      ext ω; rw [doobL1Multiplier_def]; dsimp only [Hneg]
      rcases le_total (Real.log (partialSups S i ω)) 0 with h | h <;>
        simp [h, neg_nonneg.mpr, neg_nonpos.mpr] <;> ring]
    exact (h_neg_succ.sub h_neg_prev).sub ((h_pos_mul (i + 1) hi).sub (h_pos_mul i hi.le))
  exact integral_partialSups_le_doob_l1_of_sum_nonpos hS.submartingale hint
    (hS.submartingale.integrable_partialSups T) h0_log
    (by filter_upwards [hS0_nn, hST, hzero_on_le] with ω h0ω hTω hzw
        rcases (h0ω : 0 ≤ S 0 ω).eq_or_lt with hz | h0_pos
        · simpa only [Pi.partialSups_apply] using
            partialSups_le_sum_doobL1Multiplier_of_forall_eq_zero fun j hj ↦ hzw j hj hz.symm.le
        · simpa only [Pi.partialSups_apply] using partialSups_le_sum_doobL1Multiplier T h0_pos hTω)
    hint_mult (hS.integral_sum_partialSups_mul_sub_eq_zero doobL1Multiplier
      Real.measurable_log.neg T hint_mult).le

/-- Sharp discrete **(Doob-$L^1$)** maximal inequality for submartingales with `1 ≤ᵐ[μ] S 0`
and `0 ≤ᵐ[μ] S T` under terminal $L \log L$ integrability. -/
theorem Submartingale.integral_partialSups_le_doob_l1_of_one_le_zero
    {S : ℕ → Ω → ℝ} (hS : Submartingale S ℱ μ) (hS0 : 1 ≤ᵐ[μ] S 0) {T : ℕ}
    (hST : 0 ≤ᵐ[μ] S T) (hint : Integrable (fun ω ↦ S T ω * Real.log (S T ω)) μ) :
    ∫ ω, partialSups S T ω ∂μ ≤ (Real.exp 1 / (Real.exp 1 - 1)) *
      (∫ ω, S T ω * Real.log (S T ω) ∂μ + ∫ ω, S 0 ω ∂μ -
        ∫ ω, S 0 ω * Real.log (S 0 ω) ∂μ) := by
  have hS0_pos := hS0.mono fun _ hω ↦ zero_lt_one.trans_le hω
  have hS0_nn := hS0_pos.mono fun _ h ↦ h.le
  have hpos_log := submartingale_integrable_posPart_mul_log hS hST hint
  have h0_log : Integrable (fun ω ↦ S 0 ω * Real.log (S 0 ω)) μ :=
    (hpos_log 0 (Nat.zero_le T)).congr (hS0_nn.mono fun ω hω ↦ by
      have hω' : 0 ≤ S 0 ω := hω; dsimp only; rw [max_eq_left hω'])
  let H : ℕ → Ω → ℝ := fun i ω ↦ Real.log (partialSups S i ω)
  have h_pos : ∀ i ≤ T, ∀ j ≤ T, Integrable (fun ω ↦ H i ω * max (S j ω) 0) μ := fun i hi j hj ↦
    (integrable_log_pos_mul_of_le
      ((hS.stronglyAdapted.partialSups i).mono (ℱ.le i)).aestronglyMeasurable
      (((hS.stronglyMeasurable j).mono (ℱ.le j)).sup stronglyMeasurable_const).aestronglyMeasurable
      (hS0_nn.mono fun ω hω ↦ hω.trans (le_partialSups_of_le S (Nat.zero_le i) ω))
      (.of_forall fun _ ↦ le_max_right _ 0) (hS.integrable_partialSups i) (hpos_log j hj)).congr
      (hS0.mono fun ω hω ↦ by
        dsimp only [H, Pi.sup_apply]
        rw [max_eq_left (Real.log_nonneg
          ((hω : 1 ≤ S 0 ω).trans (le_partialSups_of_le S (Nat.zero_le i) ω)))])
  have hneg := integrable_pos_mul_negPart_succ_of_submartingale (H := H) hS
    (fun i ↦
      (Real.measurable_log.comp (hS.stronglyAdapted.partialSups i).measurable).stronglyMeasurable)
    (fun i ↦ hS0.mono fun ω hω ↦ Real.log_nonneg
      ((hω : 1 ≤ S 0 ω).trans (le_partialSups_of_le S (Nat.zero_le i) ω)))
    (fun i ↦ hS0.mono fun ω hω hlt ↦
      congrArg Real.log (partialSups_succ_of_lt (zero_le_one.trans (hω : (1 : ℝ) ≤ S 0 ω)) hlt))
    (fun i hi ↦ h_pos i hi.le (i + 1) hi) hS0_nn
  have hint_mult : ∀ i < T,
      Integrable (fun ω ↦ doobL1Multiplier (partialSups S i ω) * (S (i + 1) ω - S i ω)) μ :=
    fun i hi ↦ ((integrable_mul_sub_of_pos_neg H S i (h_pos i hi.le (i + 1) hi)
      (h_pos i hi.le i hi.le) (hneg i hi).1 (hneg i hi).2).neg).congr (.of_forall fun _ ↦ by
        simp [doobL1Multiplier_def, H])
  exact integral_partialSups_le_doob_l1_of_sum_nonpos hS hint (hS.integrable_partialSups T) h0_log
    (by filter_upwards [hS0_pos, hST] with ω h0ω hTω
        simpa only [Pi.partialSups_apply] using partialSups_le_sum_doobL1Multiplier T h0ω hTω)
    hint_mult (hS.integral_sum_comp_partialSups_mul_sub_nonpos doobL1Multiplier
      Real.measurable_log.neg T
      (fun i _ ↦ hS0.mono fun ω hω ↦ doobL1Multiplier_nonpos
        ((hω : 1 ≤ S 0 ω).trans (le_partialSups_of_le S (Nat.zero_le i) ω))) hint_mult)

end SharpDiscreteDoob

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Sharpness witness for **(Doob-$L^1$)**: `1 ≤ᵐ[μ] S 0` cannot be relaxed to `0 < S 0` for
submartingales (`S 0 ≡ exp (-2)`, `S 1 ≡ exp (-1)` on fair-coin `Bool`). -/
theorem exists_pos_submartingale_not_doob_l1 :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (S : ℕ → Bool → ℝ),
      Submartingale S ℱ μ ∧ (∀ b, 0 < S 0 b) ∧ (∀ b, 0 ≤ S 1 b) ∧
      Integrable (fun b ↦ S 1 b * Real.log (S 1 b)) μ ∧
      ¬ (∫ b, partialSups S 1 b ∂μ ≤ (Real.exp 1 / (Real.exp 1 - 1)) *
        (∫ b, S 1 b * Real.log (S 1 b) ∂μ + ∫ b, S 0 b ∂μ -
          ∫ b, S 0 b * Real.log (S 0 b) ∂μ)) := by
  let μ := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let S : ℕ → Bool → ℝ := fun n _ ↦ if n = 0 then Real.exp (-2) else Real.exp (-1)
  have hS : Submartingale S fairCoinFiltration μ := by
    refine ⟨fun _ ↦ stronglyMeasurable_const, fun {i j} hij ↦ ?_, fun _ ↦ integrable_const _⟩
    change (fun b ↦ S i b) ≤ᵐ[μ] μ[fun b ↦ S j b | fairCoinFiltration i]
    rw [show (fun b : Bool ↦ S j b) = fun _ ↦ if j = 0 then Real.exp (-2) else Real.exp (-1)
        from rfl, condExp_const (μ := μ) (fairCoinFiltration.le i)]
    filter_upwards with _; rcases i with _ | _ <;> rcases j with _ | _
    · exact le_rfl
    · simp only [S, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Real.exp_le_exp]
      norm_num
    · omega
    · exact le_rfl
  refine ⟨μ, inferInstance, fairCoinFiltration, S, hS,
    fun _ ↦ by simp [S, Real.exp_pos], fun _ ↦ by simp [S, (Real.exp_pos _).le],
    by simp only [S, one_ne_zero, ↓reduceIte]; exact integrable_const _, fun hle ↦ ?_⟩
  have hm1 : partialSups S 1 = fun _ ↦ Real.exp (-1) := by
    ext b; change partialSups (fun k ↦ S k b) (Order.succ 0) = Real.exp (-1)
    rw [partialSups_succ, partialSups_zero]; simp only [S, ↓reduceIte]
    exact sup_eq_right.mpr (Real.exp_le_exp.mpr (by norm_num))
  simp only [hm1, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul, S, ↓reduceIte, Nat.one_ne_zero, Real.log_exp] at hle
  set e := Real.exp 1
  have he2 : 2 < e := Real.exp_one_gt_two
  rw [Real.exp_neg 1, show Real.exp (-2) = e⁻¹ ^ 2 by
    rw [show (-2 : ℝ) =
        ((2 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_natCast_mul, Real.exp_neg]] at hle
  have hmul := mul_le_mul_of_nonneg_left hle
    (mul_pos (by positivity : 0 < e) (by linarith : 0 < e - 1)).le
  linarith [show e * (e - 1) * e⁻¹ = e - 1 by field_simp [he2.ne'],
    show e * (e - 1) * (e / (e - 1) * (e⁻¹ * -1 + e⁻¹ ^ 2 - e⁻¹ ^ 2 * -2)) = 3 - e by
      field_simp [he2.ne', (show e - 1 ≠ 0 by linarith)]; ring]

/-- Non-vacuity witness for **(Doob-$L^p$)** ($p = 2$) and **(Doob-$L^1$)** on a genuine
non-constant martingale over `[Nontrivial] Bool`. -/
theorem exists_nontrivial_martingale_strong_doob_lp_l1 :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (S : ℕ → Bool → ℝ),
      Martingale S ℱ μ ∧ S 1 true ≠ S 1 false ∧ (∀ b, 0 < S 0 b) ∧ (∀ b, 0 ≤ S 1 b) ∧
      0 < ∫ b, partialSups S 1 b ∂μ ∧
      ∫ b, partialSups S 1 b ^ 2 ∂μ ≤ 4 * ∫ b, S 1 b ^ 2 ∂μ - 2 * ∫ b, S 0 b ^ 2 ∂μ ∧
      ∫ b, partialSups S 1 b ∂μ ≤ (Real.exp 1 / (Real.exp 1 - 1)) *
        (∫ b, S 1 b * Real.log (S 1 b) ∂μ + ∫ b, S 0 b ∂μ -
          ∫ b, S 0 b * Real.log (S 0 b) ∂μ) := by
  let μ := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let S : ℕ → Bool → ℝ := fun n b ↦ 1 + (2 : ℝ)⁻¹ * fairCoinWalk n b
  have hS : Martingale S fairCoinFiltration μ := (martingale_const fairCoinFiltration μ (1 : ℝ)).add
    (martingale_of_setIntegral_eq_succ
      (fun n ↦ (martingale_fairCoinWalk.stronglyAdapted n).const_mul _)
      (fun n ↦ (martingale_fairCoinWalk.integrable n).const_mul _) fun i _ hs ↦ by
        rw [integral_const_mul, integral_const_mul,
          martingale_fairCoinWalk.setIntegral_eq (Nat.le_succ i) hs])
  have hS1 : ∀ b, 0 ≤ S 1 b := fun b ↦ by cases b <;> simp [S, fairCoinWalk_succ] <;> norm_num
  have hmem1 : MemLp (S 1) 2 μ := MemLp.of_bound
    ((hS.stronglyMeasurable 1).mono (fairCoinFiltration.le 1)).aestronglyMeasurable (3 / 2)
    (.of_forall fun b ↦ by cases b <;> simp [S, fairCoinWalk_succ] <;> norm_num)
  have hint_log : Integrable (fun b ↦ S 1 b * Real.log (S 1 b)) μ :=
    integrable_of_le_of_le (Real.continuous_mul_log.comp_stronglyMeasurable
      ((hS.stronglyMeasurable 1).mono (fairCoinFiltration.le 1))).aestronglyMeasurable
      (.of_forall fun b ↦ neg_exp_neg_one_le_mul_log (hS1 b))
      (.of_forall fun b ↦ show S 1 b * Real.log (S 1 b) ≤ 2 from by
        cases b <;> simp only [S, fairCoinWalk_succ, ↓reduceIte, Bool.false_eq_true]
        · exact (Real.mul_log_nonpos (by norm_num) (by norm_num)).trans (by norm_num)
        · have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (2 : ℝ)⁻¹ * 1 by norm_num)
          nlinarith)
      (integrable_const _) (integrable_const _)
  have hpos : 0 < ∫ b, partialSups S 1 b ∂μ := by
    have hge := integral_mono (integrable_const (1 : ℝ)) (hS.submartingale.integrable_partialSups 1)
      fun b ↦ by
        simpa [S, fairCoinWalk_zero, Pi.partialSups_apply] using
          le_partialSups_of_le (fun k ↦ S k b) (Nat.zero_le 1)
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      mul_one] at hge
    linarith
  exact ⟨μ, inferInstance, fairCoinFiltration, S, hS,
    by simp [S, fairCoinWalk_succ]; norm_num, fun _ ↦ by simp [S, fairCoinWalk_zero], hS1, hpos,
    hS.integral_sq_partialSups_le_strong 1 hmem1,
    hS.integral_partialSups_le_doob_l1 (.of_forall hS1) hint_log⟩

end Witnesses

end MeasureTheory
