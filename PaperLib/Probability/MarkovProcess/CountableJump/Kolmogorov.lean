module

public import PaperLib.Probability.MarkovProcess.CountableJump.StepProb
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import TauCeti.Probability.MarkovChain.Period

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Kolmogorov Equations, Semigroup Law, and Stationary Balance for Countable Jump Processes

Truncated and non-explosive Kolmogorov integral equations, the Chapman–Kolmogorov semigroup
identity, stationary generator balance and rate-weighted embedded invariance, Lévy positivity, and
embedded-to-continuous-time irreducibility and aperiodicity for conservative countable-state Markov
jump processes:

1. **Kolmogorov integral equations**: `ProbabilityTheory.jumpTruncProb_succ_eq_backward`,
   `ProbabilityTheory.jumpTruncProb_succ_eq_backward_real`,
   `ProbabilityTheory.jumpTruncProb_succ_eq_forward`, and the full non-explosive forward integral
   equation `ProbabilityTheory.jumpTransitionKernel_singleton_eq_forward`.
2. **Semigroup law, truncation remainder, and stationary generator balance**:
   `ProbabilityTheory.isMarkovSemigroup_jumpTransitionKernel`,
   `ProbabilityTheory.jumpTransitionKernel_real_sub_jumpTruncProb`,
   `ProbabilityTheory.jumpTruncProb_le_jumpTransitionKernel_real`,
   `ProbabilityTheory.summable_jumpTruncProb`,
   `ProbabilityTheory.tsum_jumpTruncProb_eq_measureReal`,
   `ProbabilityTheory.tsum_jumpTruncProb_le_one`,
   `ProbabilityTheory.tendsto_tsum_jumpTruncProb_atTop_of_isNonExplosive`,
   `ProbabilityTheory.tsum_offDiag_invariant_eq_mul_jumpHoldingRate`, and
   `ProbabilityTheory.invariant_embeddedJumpKernel_withDensity_jumpHoldingRate`.
3. **Lévy positivity, irreducibility, and aperiodicity**:
   `ProbabilityTheory.jumpTransitionKernel_apply_singleton_self_pos`,
   `ProbabilityTheory.jumpTransitionKernel_apply_singleton_pos_of_reaches`,
   `ProbabilityTheory.isIrreducible_jumpTransitionKernel_of_embedded`, and
   `ProbabilityTheory.isAperiodic_jumpTransitionKernel`.

## Main declarations

* `ProbabilityTheory.jumpTruncProb_succ_eq_backward`,
  `ProbabilityTheory.jumpTruncProb_succ_eq_backward_real`,
  `ProbabilityTheory.jumpTruncProb_succ_eq_forward`,
  `ProbabilityTheory.jumpTransitionKernel_singleton_eq_forward`.
* `ProbabilityTheory.isMarkovSemigroup_jumpTransitionKernel`,
  `ProbabilityTheory.jumpTransitionKernel_real_sub_jumpTruncProb`,
  `ProbabilityTheory.jumpTruncProb_le_jumpTransitionKernel_real`,
  `ProbabilityTheory.summable_jumpTruncProb`,
  `ProbabilityTheory.tsum_jumpTruncProb_eq_measureReal`,
  `ProbabilityTheory.tsum_jumpTruncProb_le_one`,
  `ProbabilityTheory.tendsto_tsum_jumpTruncProb_atTop_of_isNonExplosive`,
  `ProbabilityTheory.tsum_offDiag_invariant_eq_mul_jumpHoldingRate`,
  `ProbabilityTheory.invariant_embeddedJumpKernel_withDensity_jumpHoldingRate`.
* `ProbabilityTheory.jumpTransitionKernel_apply_singleton_self_pos`,
  `ProbabilityTheory.jumpTransitionKernel_apply_singleton_pos_of_reaches`,
  `ProbabilityTheory.isIrreducible_jumpTransitionKernel_of_embedded`,
  `ProbabilityTheory.isAperiodic_jumpTransitionKernel`.

## References

* Peter W. Glynn, Zeyu Zheng, *Approximation of Markov chain expectations and the key role of
  stationary distribution convergence*, arXiv:2505.03168 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section KolmogorovAndSemigroup

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Backward Kolmogorov integral equation** for the `m`-jump truncated transition probabilities:
for every `m : ℕ` and `t ≥ 0`, `P^{(m+1)}(t, x, y)` equals `P^{(1)}(t, x, y)` plus the integral
over `s ∈ (0, t]` of `exp(-q(x) s) ∑_{z ≠ x} Q(x, z) P^{(m)}(t - s, z, y)`. -/
theorem jumpTruncProb_succ_eq_backward (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (m : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    ENNReal.ofReal (jumpTruncProb Q (m + 1) t x y) =
      ENNReal.ofReal (jumpTruncProb Q 1 t x y) +
        ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * s)) *
          (∑' z : {z // z ≠ x}, ENNReal.ofReal (Q x z) *
            ENNReal.ofReal (jumpTruncProb Q m (t - s) z y)) := by
  rw [ofReal_jumpTruncProb_eq_sum Q (m + 1) ht x y, Finset.sum_range_succ', add_comm,
    ofReal_jumpTruncProb_eq_sum Q 1 ht x y, Finset.range_one, Finset.sum_singleton]
  congr 1
  let g : ℕ → ℝ → ℝ≥0∞ := fun k s ↦
    ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * s)) *
      ∑' z : {z // z ≠ x}, ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q k (t - s) z y
  have hg : ∀ k : ℕ, Measurable (g k) := fun k ↦
    (ENNReal.measurable_ofReal.comp ((measurable_const_mul _).exp)).mul
      (Measurable.tsum (f := fun (z : {z // z ≠ x}) (s : ℝ) ↦
        ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q k (t - s) z y) fun z ↦
        measurable_const.mul
          ((measurable_jumpStepProbENNReal Q k z.val y).comp (measurable_const.sub measurable_id)))
  have hstep : ∀ k : ℕ, jumpStepProbENNReal Q (k + 1) t x y = ∫⁻ s in Set.Ioc 0 t, g k s :=
    fun k ↦ jumpStepProbENNReal_succ_eq_backward Q k ht x y
  simp_rw [hstep]
  rw [← lintegral_finsetSum (Finset.range m) fun k _ ↦ hg k]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hts := sub_nonneg.mpr hs.2
  simp only [g]
  simp_rw [ofReal_jumpTruncProb_eq_sum Q m hts _ y, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable), Finset.mul_sum]

/-- **Real Bochner backward Kolmogorov integral equation** for `jumpTruncProb`: for `m : ℕ` and
`t ≥ 0`, `P^{(m+1)}(t, x, y)` equals `P^{(1)}(t, x, y)` plus the Bochner integral over `(0, t]` of
`exp(-q(x) s) ∑_{z ≠ x} Q(x, z) P^{(m)}(t - s, z, y)`. -/
theorem jumpTruncProb_succ_eq_backward_real (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (m : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    jumpTruncProb Q (m + 1) t x y =
      jumpTruncProb Q 1 t x y +
        ∫ s in Set.Ioc 0 t, Real.exp (-jumpHoldingRate Q x * s) *
          ∑' z : {z // z ≠ x}, Q x z * jumpTruncProb Q m (t - s) z y := by
  have hbk := jumpTruncProb_succ_eq_backward Q m ht x y
  set F : ℝ → ℝ := fun s ↦ Real.exp (-jumpHoldingRate Q x * s) *
    ∑' z : {z // z ≠ x}, Q x z * jumpTruncProb Q m (t - s) z y
  set G : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * s)) *
    ∑' z : {z // z ≠ x}, ENNReal.ofReal (Q x z) *
      ENNReal.ofReal (jumpTruncProb Q m (t - s) z y)
  have hsumm : ∀ s ∈ Set.Ioc 0 t,
      Summable fun z : {z // z ≠ x} ↦ Q x z * jumpTruncProb Q m (t - s) z y := fun s _ ↦
    Summable.of_nonneg_of_le
      (fun z ↦ mul_nonneg (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
        (jumpTruncProb_nonneg Q m (t - s) z.val y))
      (fun z ↦ mul_le_of_le_one_right
        (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
        (jumpTruncProb_le_one Q m (t - s) z.val y))
      ((IsConservativeRateMatrix.summable_row x).comp_injective Subtype.val_injective)
  have hofReal_F : ∀ s ∈ Set.Ioc 0 t, ENNReal.ofReal (F s) = G s := fun s hs ↦ by
    have hnn_term : ∀ z : {z // z ≠ x}, 0 ≤ Q x z * jumpTruncProb Q m (t - s) z y := fun z ↦
      mul_nonneg (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
        (jumpTruncProb_nonneg Q m (t - s) z.val y)
    simp only [F, G]
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg hnn_term (hsumm s hs)]
    congr 1
    exact tsum_congr fun z ↦
      ENNReal.ofReal_mul (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
  have hF_nn_pt : ∀ s : ℝ, 0 ≤ F s := fun s ↦
    mul_nonneg (Real.exp_nonneg _)
      (tsum_nonneg fun z ↦ mul_nonneg
          (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
        (jumpTruncProb_nonneg Q m (t - s) z.val y))
  have hG_meas : Measurable G :=
    (ENNReal.measurable_ofReal.comp ((measurable_const_mul _).exp)).mul
      (Measurable.tsum (f := fun (z : {z // z ≠ x}) (s : ℝ) ↦
        ENNReal.ofReal (Q x z) * ENNReal.ofReal (jumpTruncProb Q m (t - s) z y)) fun z ↦
        measurable_const.mul (ENNReal.measurable_ofReal.comp
          ((measurable_jumpTruncProb Q m z.val y).comp (measurable_const.sub measurable_id))))
  have hm_real : AEStronglyMeasurable F (volume.restrict (Set.Ioc 0 t)) := by
    refine (ENNReal.measurable_toReal.comp hG_meas).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change (G s).toReal = F s
    rw [← hofReal_F s hs, ENNReal.toReal_ofReal (hF_nn_pt s)]
  have hint_on : IntegrableOn F (Set.Ioc 0 t) := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      hm_real (jumpHoldingRate Q x) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hexp_le : Real.exp (-jumpHoldingRate Q x * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [jumpHoldingRate_nonneg Q x, hs.1])
    have hsum_nn : 0 ≤ ∑' z : {z // z ≠ x}, Q x z * jumpTruncProb Q m (t - s) z y :=
      tsum_nonneg fun z ↦ mul_nonneg
          (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
        (jumpTruncProb_nonneg Q m (t - s) z.val y)
    have hsum_le : (∑' z : {z // z ≠ x}, Q x z * jumpTruncProb Q m (t - s) z y) ≤
        jumpHoldingRate Q x := by
      rw [← tsum_offDiag_eq_jumpHoldingRate Q x]
      exact Summable.tsum_le_tsum
        (fun z ↦ mul_le_of_le_one_right
          (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
          (jumpTruncProb_le_one Q m (t - s) z.val y))
        (hsumm s hs)
        ((IsConservativeRateMatrix.summable_row x).comp_injective Subtype.val_injective)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn_pt s)]
    exact (mul_le_of_le_one_left hsum_nn hexp_le).trans hsum_le
  have hlint : (∫⁻ s in Set.Ioc 0 t, G s) = ENNReal.ofReal (∫ s in Set.Ioc 0 t, F s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ hF_nn_pt)]
    exact (setLIntegral_congr_fun measurableSet_Ioc hofReal_F).symm
  have hint_nn : 0 ≤ ∫ s in Set.Ioc 0 t, F s := integral_nonneg hF_nn_pt
  change ENNReal.ofReal (jumpTruncProb Q (m + 1) t x y) =
    ENNReal.ofReal (jumpTruncProb Q 1 t x y) + ∫⁻ s in Set.Ioc 0 t, G s at hbk
  rw [hlint, ← ENNReal.ofReal_add (jumpTruncProb_nonneg Q 1 t x y) hint_nn] at hbk
  exact (ENNReal.ofReal_eq_ofReal_iff (jumpTruncProb_nonneg Q (m + 1) t x y)
    (add_nonneg (jumpTruncProb_nonneg Q 1 t x y) hint_nn)).mp hbk

/-- **Forward Kolmogorov integral equation** for the `m`-jump truncated transition probabilities:
for every `m : ℕ` and `t ≥ 0`, `P^{(m+1)}(t, x, y)` equals `P^{(1)}(t, x, y)` plus the integral
over `s ∈ (0, t]` of `(∑_{z ≠ y} P^{(m)}(s, x, z) Q(z, y)) exp(-q(y) (t - s))`. -/
theorem jumpTruncProb_succ_eq_forward (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (m : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    ENNReal.ofReal (jumpTruncProb Q (m + 1) t x y) =
      ENNReal.ofReal (jumpTruncProb Q 1 t x y) +
        ∫⁻ s in Set.Ioc 0 t,
          (∑' z : {z // z ≠ y}, ENNReal.ofReal (jumpTruncProb Q m s x z) *
            ENNReal.ofReal (Q z y)) *
            ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (t - s))) := by
  rw [ofReal_jumpTruncProb_eq_sum Q (m + 1) ht x y, Finset.sum_range_succ', add_comm,
    ofReal_jumpTruncProb_eq_sum Q 1 ht x y, Finset.range_one, Finset.sum_singleton]
  congr 1
  let g : ℕ → ℝ → ℝ≥0∞ := fun k s ↦
    (∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k s x z * ENNReal.ofReal (Q z y)) *
      ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (t - s)))
  have hg : ∀ k : ℕ, Measurable (g k) := fun k ↦
    (Measurable.tsum (f := fun (z : {z // z ≠ y}) (s : ℝ) ↦
      jumpStepProbENNReal Q k s x z * ENNReal.ofReal (Q z y)) fun z ↦
      (measurable_jumpStepProbENNReal Q k x z.val).mul measurable_const).mul
      (ENNReal.measurable_ofReal.comp ((measurable_const_mul _).comp
        (measurable_const.sub measurable_id)).exp)
  have hstep : ∀ k : ℕ, jumpStepProbENNReal Q (k + 1) t x y = ∫⁻ s in Set.Ioc 0 t, g k s :=
    fun k ↦ jumpStepProbENNReal_succ_eq_forward Q k ht x y
  simp_rw [hstep]
  rw [← lintegral_finsetSum (Finset.range m) fun k _ ↦ hg k]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  simp only [g]
  simp_rw [ofReal_jumpTruncProb_eq_sum Q m hs.1.le x _, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable), Finset.sum_mul]

/-- **Full forward Kolmogorov integral equation** for conservative non-explosive rate matrices:
for every `t ≥ 0` and `x, y : S`,
`P_t(x, {y}) = e^{-q(y) t} 𝟙_{y = x} +
  ∫_0^t (∑_{z ≠ y} P_s(x, {z}) Q(z, y)) e^{-q(y) (t - s)} ds`. -/
theorem jumpTransitionKernel_singleton_eq_forward (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (hnonexp : IsNonExplosive Q) {t : ℝ} (ht : 0 ≤ t) (x y : S) [Decidable (y = x)] :
    jumpTransitionKernel Q t x {y} =
      ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * t) * if y = x then 1 else 0) +
        ∫⁻ s in Set.Ioc 0 t,
          (∑' z : {z // z ≠ y}, jumpTransitionKernel Q s x {z.val} * ENNReal.ofReal (Q z.val y)) *
            ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (t - s))) := by
  rw [jumpTransitionKernel_singleton_eq_tsum_jumpStepProb Q hnonexp ht x y,
    tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  · rw [jumpStepProbENNReal_zero Q ht x y]
    by_cases hyx : y = x
    · subst hyx; rfl
    · simp [hyx]
  · let g : ℕ → ℝ → ℝ≥0∞ := fun k s ↦
      (∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k s x z.val * ENNReal.ofReal (Q z.val y)) *
        ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (t - s)))
    have hg : ∀ k : ℕ, Measurable (g k) := fun k ↦
      (Measurable.tsum (f := fun (z : {z // z ≠ y}) (s : ℝ) ↦
        jumpStepProbENNReal Q k s x z.val * ENNReal.ofReal (Q z.val y)) fun z ↦
        (measurable_jumpStepProbENNReal Q k x z.val).mul measurable_const).mul
        (ENNReal.measurable_ofReal.comp ((measurable_const_mul _).comp
          (measurable_const.sub measurable_id)).exp)
    have hstep : ∀ k : ℕ, jumpStepProbENNReal Q (k + 1) t x y = ∫⁻ s in Set.Ioc 0 t, g k s :=
      fun k ↦ jumpStepProbENNReal_succ_eq_forward Q k ht x y
    simp_rw [hstep]
    rw [← lintegral_tsum fun k ↦ (hg k).aemeasurable.restrict]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [g]
    rw [ENNReal.tsum_mul_right, tsum_comm]
    congr 1
    refine tsum_congr fun z ↦ ?_
    rw [ENNReal.tsum_mul_right,
      ← jumpTransitionKernel_singleton_eq_tsum_jumpStepProb Q hnonexp hs.1.le x z.val]

/-- **Chapman–Kolmogorov semigroup identity.** For a conservative non-explosive rate matrix `Q`,
the transition kernels `jumpTransitionKernel Q t` form a continuous-time Markov semigroup on
`[0, ∞)`: `P_{s + t} = P_t ∘ₖ P_s` for all `s, t ≥ 0`. -/
theorem isMarkovSemigroup_jumpTransitionKernel (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (hnonexp : IsNonExplosive Q) :
    IsMarkovSemigroup (fun t ↦ jumpTransitionKernel Q t) := by
  refine ⟨fun t ↦ inferInstance, jumpTransitionKernel_zero Q, fun s hs t ht ↦ ?_⟩
  ext1 x
  refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton y),
    lintegral_countable' fun z ↦ (jumpTransitionKernel Q t z {y})]
  simp_rw [jumpTransitionKernel_singleton_eq_tsum_jumpStepProb Q hnonexp (add_nonneg hs ht) x y,
    jumpTransitionKernel_singleton_eq_tsum_jumpStepProb Q hnonexp hs x _,
    jumpTransitionKernel_singleton_eq_tsum_jumpStepProb Q hnonexp ht _ y,
    jumpStepProbENNReal_add Q _ hs ht x y]
  rw [tsum_comm]
  refine tsum_congr fun z ↦ ?_
  rw [mul_comm]
  have hprod : (∑' i : ℕ, jumpStepProbENNReal Q i s x z) *
      (∑' j : ℕ, jumpStepProbENNReal Q j t z y) =
      ∑' p : ℕ × ℕ, jumpStepProbENNReal Q p.1 s x z * jumpStepProbENNReal Q p.2 t z y := by
    rw [← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    exact tsum_prod.symm
  rw [hprod]
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, i⟩ ↦ (i.val, n - i.val)
      invFun := fun ⟨i, j⟩ ↦ ⟨i + j, ⟨i, Nat.lt_succ_of_le (Nat.le_add_right i j)⟩⟩
      left_inv := fun ⟨n, i⟩ ↦ by
        have h : i.val + (n - i.val) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp i.isLt)
        exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (· + 1) h)).mpr rfl)
      right_inv := fun ⟨i, j⟩ ↦ by ext <;> simp }
  rw [← e.tsum_eq, tsum_sigma']
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [dite_eq_left (Finset.mem_range.mp hi)]
  rfl

/-- Exact truncation remainder formula: for `t > 0`,
`P_t(x, {y}) - P^{(m)}(t, x, y) = ℙ_x(J_m ≤ t, X_t = y)`. -/
theorem jumpTransitionKernel_real_sub_jumpTruncProb (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (m : ℕ) {t : ℝ} (ht : 0 < t) (x y : S) :
    (jumpTransitionKernel Q t x).real {y} - jumpTruncProb Q m t x y =
      (jumpSampleLaw Q x).real {ω | jumpSampleEpoch Q ω m ≤ ENNReal.ofReal t ∧
        jumpProcessState Q x ω t = y} := by
  rw [jumpTransitionKernel_apply_of_pos Q ht x,
    MeasureTheory.map_measureReal_apply (measurable_jumpProcessState_left Q x t)
      (measurableSet_singleton y),
    jumpTruncProb_def, ite_eq_right (not_lt.mpr ht.le)]
  set A := {ω : JumpSampleSpace S | ENNReal.ofReal t < jumpSampleEpoch Q ω m ∧
    jumpProcessState Q x ω t = y}
  set B := {ω : JumpSampleSpace S | jumpSampleEpoch Q ω m ≤ ENNReal.ofReal t ∧
    jumpProcessState Q x ω t = y}
  have hB : MeasurableSet B :=
    (measurableSet_le (measurable_jumpSampleEpoch Q m) measurable_const).inter
      ((measurableSet_singleton y).preimage (measurable_jumpProcessState_left Q x t))
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_iff]
    intro ω ⟨h1, h2⟩
    exact not_le_of_gt h1.1 h2.1
  have hun : A ∪ B = (fun ω ↦ jumpProcessState Q x ω t) ⁻¹' {y} := by
    ext ω
    simp only [A, B, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨_, hy⟩ | ⟨_, hy⟩) <;> exact hy
    · intro hy
      rcases lt_or_ge (ENNReal.ofReal t) (jumpSampleEpoch Q ω m) with hlt | hle
      · exact Or.inl ⟨hlt, hy⟩
      · exact Or.inr ⟨hle, hy⟩
  have hadd := measureReal_union (μ := jumpSampleLaw Q x) hdisj hB
  rw [hun] at hadd
  linarith

/-- Truncated transition probabilities are bounded above by the full transition probability. -/
theorem jumpTruncProb_le_jumpTransitionKernel_real (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (m : ℕ) {t : ℝ} (ht : 0 < t) (x y : S) :
    jumpTruncProb Q m t x y ≤ (jumpTransitionKernel Q t x).real {y} := by
  have hsub := jumpTransitionKernel_real_sub_jumpTruncProb Q m ht x y
  have hnn : 0 ≤ (jumpTransitionKernel Q t x).real {y} - jumpTruncProb Q m t x y := by
    rw [hsub]; exact measureReal_nonneg
  linarith

private lemma tsum_jumpSampleLaw_trunc_eq (Q : S → S → ℝ) (m : ℕ) (t : ℝ) (x : S) :
    (∑' y : S, jumpSampleLaw Q x
        {ω | ENNReal.ofReal t < jumpSampleEpoch Q ω m ∧ jumpProcessState Q x ω t = y}) =
      jumpSampleLaw Q x {ω | ENNReal.ofReal t < jumpSampleEpoch Q ω m} := by
  have hdisj : Pairwise fun y₁ y₂ : S ↦
      Disjoint {ω | ENNReal.ofReal t < jumpSampleEpoch Q ω m ∧ jumpProcessState Q x ω t = y₁}
        {ω | ENNReal.ofReal t < jumpSampleEpoch Q ω m ∧ jumpProcessState Q x ω t = y₂} := by
    intro y₁ y₂ hne
    rw [Set.disjoint_iff]
    intro ω ⟨h1, h2⟩
    exact hne (h1.2.symm.trans h2.2)
  have hmeas : ∀ y : S, MeasurableSet
      {ω : JumpSampleSpace S | ENNReal.ofReal t < jumpSampleEpoch Q ω m ∧
        jumpProcessState Q x ω t = y} := fun y ↦
    (measurableSet_lt measurable_const (measurable_jumpSampleEpoch Q m)).inter
      ((measurableSet_singleton y).preimage (measurable_jumpProcessState_left Q x t))
  have hun : (⋃ y : S, {ω : JumpSampleSpace S | ENNReal.ofReal t < jumpSampleEpoch Q ω m ∧
      jumpProcessState Q x ω t = y}) = {ω | ENNReal.ofReal t < jumpSampleEpoch Q ω m} := by
    ext ω; simp
  rw [← hun, measure_iUnion hdisj hmeas]

/-- Summability of `y ↦ jumpTruncProb Q m t x y` for every `t : ℝ` and `x : S`. -/
theorem summable_jumpTruncProb (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (m : ℕ) (t : ℝ)
    (x : S) : Summable (fun y : S ↦ jumpTruncProb Q m t x y) := by
  by_cases ht : t < 0
  · simp [jumpTruncProb_of_neg Q m ht]
  · have hreal : (fun y : S ↦ jumpTruncProb Q m t x y) =
        fun y : S ↦ (jumpSampleLaw Q x {ω | ENNReal.ofReal t < jumpSampleEpoch Q ω m ∧
          jumpProcessState Q x ω t = y}).toReal := by
      ext y
      rw [jumpTruncProb_def, ite_eq_right ht, measureReal_def]
    rw [hreal]
    refine ENNReal.summable_toReal ?_
    rw [tsum_jumpSampleLaw_trunc_eq]
    exact measure_ne_top _ _

/-- Total mass identity for `m`-jump truncated probabilities on `[0, ∞)`:
`∑' y, P^{(m)}(t, x, y) = ℙ_x(t < J_m)`. -/
theorem tsum_jumpTruncProb_eq_measureReal (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (m : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (x : S) :
    (∑' y : S, jumpTruncProb Q m t x y) =
      (jumpSampleLaw Q x).real {ω | ENNReal.ofReal t < jumpSampleEpoch Q ω m} := by
  have hreal : ∀ y : S, jumpTruncProb Q m t x y =
      (jumpSampleLaw Q x {ω | ENNReal.ofReal t < jumpSampleEpoch Q ω m ∧
        jumpProcessState Q x ω t = y}).toReal := fun y ↦ by
    rw [jumpTruncProb_def, ite_eq_right (not_lt.mpr ht), measureReal_def]
  simp_rw [hreal]
  rw [← ENNReal.tsum_toReal_eq (fun y ↦ measure_ne_top _ _),
    tsum_jumpSampleLaw_trunc_eq, measureReal_def]

/-- Total mass of `m`-jump truncated probabilities is at most `1`. -/
theorem tsum_jumpTruncProb_le_one (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (m : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (x : S) :
    (∑' y : S, jumpTruncProb Q m t x y) ≤ 1 := by
  rw [tsum_jumpTruncProb_eq_measureReal Q m ht x]
  exact measureReal_le_one

/-- For a conservative non-explosive rate matrix `Q` and `t ≥ 0`, the total mass of `m`-jump
truncated probabilities converges to `1` as `m → ∞`. -/
theorem tendsto_tsum_jumpTruncProb_atTop_of_isNonExplosive (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q) {t : ℝ} (ht : 0 ≤ t) (x : S) :
    Tendsto (fun m : ℕ ↦ ∑' y : S, jumpTruncProb Q m t x y) atTop (𝓝 1) := by
  simp_rw [tsum_jumpTruncProb_eq_measureReal Q _ ht x, measureReal_def]
  let A : ℕ → Set (JumpSampleSpace S) := fun m ↦ {ω | ENNReal.ofReal t < jumpSampleEpoch Q ω m}
  have hmono : Monotone A := fun m n hmn ω hω ↦
    lt_of_lt_of_le hω (jumpSampleEpoch_mono Q ω hmn)
  have htend_enn : Tendsto (fun m ↦ jumpSampleLaw Q x (A m)) atTop
      (𝓝 (jumpSampleLaw Q x (⋃ m : ℕ, A m))) :=
    tendsto_measure_iUnion_atTop hmono
  have hae_univ : (⋃ m : ℕ, A m) =ᵐ[jumpSampleLaw Q x] Set.univ := by
    filter_upwards [hnonexp x] with ω hω
    simp only [Set.mem_univ, iff_true]
    have hlt : ENNReal.ofReal t < ⨆ m : ℕ, jumpSampleEpoch Q ω m := by
      rw [← jumpExplosionTime_eq_iSup_jumpSampleEpoch, hω]; exact ENNReal.ofReal_lt_top
    obtain ⟨m, hm⟩ := lt_iSup_iff.mp hlt
    exact Set.mem_iUnion.mpr ⟨m, hm⟩
  rw [measure_congr hae_univ, measure_univ] at htend_enn
  have hlim := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend_enn
  rw [ENNReal.toReal_one] at hlim
  exact hlim

private lemma mul_lintegral_exp_one_sub_eq {q : ℝ} (hq : 0 < q) :
    ENNReal.ofReal q * (∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-q * (1 - s)))) =
      ENNReal.ofReal (1 - Real.exp (-q)) := by
  have hprob : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  let h : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.exp (-q * u))
  have hh_meas : Measurable h :=
    ENNReal.measurable_ofReal.comp ((measurable_const_mul _).exp)
  let g : ℝ → ℝ≥0∞ := (Set.Ioo (0 : ℝ) 1).indicator h
  have hswap : (∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-q * (1 - s)))) =
      ∫⁻ u in Set.Ioc (0 : ℝ) 1, h u := by
    rw [← restrict_Ioo_eq_restrict_Ioc, ← lintegral_indicator measurableSet_Ioo]
    have hlhs : (∫⁻ s : ℝ, (Set.Ioo (0 : ℝ) 1).indicator
          (fun s ↦ ENNReal.ofReal (Real.exp (-q * (1 - s)))) s) =
        ∫⁻ s : ℝ, g (1 - s) := by
      refine lintegral_congr fun s ↦ ?_
      have hmem : s ∈ Set.Ioo (0 : ℝ) 1 ↔ 1 - s ∈ Set.Ioo (0 : ℝ) 1 := by
        simp only [Set.mem_Ioo]
        constructor <;> intro hm <;> constructor <;> linarith [hm.1, hm.2]
      simp only [g]
      by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hs]
        exact (Set.indicator_of_mem (hmem.mp hs) h).symm
      · rw [Set.indicator_of_notMem hs]
        exact (Set.indicator_of_notMem (mt hmem.mpr hs) h).symm
    rw [hlhs, lintegral_sub_left_eq_self g 1, lintegral_indicator measurableSet_Ioo,
      restrict_Ioo_eq_restrict_Ioc]
  rw [hswap, ← lintegral_const_mul _ hh_meas]
  have hpdf : (∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal q * h u) =
      ∫⁻ u in Set.Ioc (0 : ℝ) 1, exponentialPDF q u := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    simp only [h]
    rw [exponentialPDF_of_nonneg hu.1.le, ENNReal.ofReal_mul hq.le, neg_mul_eq_neg_mul]
  rw [hpdf, ← withDensity_apply _ measurableSet_Ioc, ← expMeasure_eq_withDensity]
  have h0 : expMeasure q (Set.Iic (0 : ℝ)) = 0 := by
    have h0' := cdf_expMeasure_eq hq 0
    rw [cdf_eq_real, ite_eq_left le_rfl] at h0'
    rw [← ofReal_measureReal, h0']
    norm_num
  have h1 : expMeasure q (Set.Iic (1 : ℝ)) = ENNReal.ofReal (1 - Real.exp (-q)) := by
    have h1' := cdf_expMeasure_eq hq 1
    rw [cdf_eq_real, ite_eq_left zero_le_one, mul_one] at h1'
    rw [← ofReal_measureReal, h1']
  have hun : Set.Iic (1 : ℝ) = Set.Iic 0 ∪ Set.Ioc 0 1 := by
    ext u; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hu ↦ (le_or_gt u 0).imp id fun h ↦ ⟨h, hu⟩,
      fun h ↦ h.elim (fun h0 ↦ h0.trans zero_le_one) fun h1 ↦ h1.2⟩
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 1) :=
    Set.disjoint_iff.mpr fun u ⟨hu0, hu1⟩ ↦ not_lt_of_ge hu0 hu1.1
  rw [hun, measure_union hdisj measurableSet_Ioc, h0, zero_add] at h1
  exact h1

/-- **Stationary generator balance.** If `Q` is conservative and non-explosive and a finite measure
`π` on `S` is invariant under `jumpTransitionKernel Q t` for all `t ≥ 0`, then for every state
`y : S`, the incoming rate flux `∑' z : {z // z ≠ y}, π {z} Q(z, y)` equals the outgoing rate flux
`π {y} q(y)` (`∑_z π(z) Q(z, y) = 0`). -/
theorem tsum_offDiag_invariant_eq_mul_jumpHoldingRate (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (hnonexp : IsNonExplosive Q) {π : Measure S} [IsFiniteMeasure π]
    (hπ : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel Q t).Invariant π) (y : S) :
    (∑' z : {z // z ≠ y}, π {z.val} * ENNReal.ofReal (Q z.val y)) =
      π {y} * ENNReal.ofReal (jumpHoldingRate Q y) := by
  classical
  set A : ℝ≥0∞ := ∑' z : {z // z ≠ y}, π {z.val} * ENNReal.ofReal (Q z.val y)
  set K : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (1 - s)))
  have hK_meas : Measurable K :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const_mul _).comp (measurable_const.sub measurable_id)).exp
  have hinv_pt : ∀ (s : ℝ), 0 ≤ s → ∀ w : S,
      (∑' x : S, jumpTransitionKernel Q s x {w} * π {x}) = π {w} := fun s hs w ↦ by
    rw [← lintegral_countable' fun x ↦ jumpTransitionKernel Q s x {w},
      ← Measure.bind_apply (measurableSet_singleton w)
        (jumpTransitionKernel Q s).measurable.aemeasurable,
      (hπ s hs).def]
  have h1 := hinv_pt 1 zero_le_one y
  have hterm : ∀ x : S, jumpTransitionKernel Q 1 x {y} * π {x} =
      (if x = y then π {y} * ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y)) else 0) +
        ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          ((∑' z : {z // z ≠ y}, jumpTransitionKernel Q s x {z.val} * ENNReal.ofReal (Q z.val y)) *
            K s) * π {x} := fun x ↦ by
    rw [jumpTransitionKernel_singleton_eq_forward Q hnonexp zero_le_one x y, add_mul]
    congr 1
    · by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_one, mul_comm]
      · rw [ite_eq_right (Ne.symm hxy), ite_eq_right hxy, mul_zero, ENNReal.ofReal_zero, zero_mul]
    · have hm_x : Measurable fun s : ℝ ↦
          (∑' z : {z // z ≠ y}, jumpTransitionKernel Q s x {z.val} * ENNReal.ofReal (Q z.val y)) *
            K s := by
        have hm_p : ∀ z : {z // z ≠ y}, Measurable fun s : ℝ ↦ jumpTransitionKernel Q s x {z.val} :=
          fun z ↦ by
            have heq : (fun s : ℝ ↦ jumpTransitionKernel Q s x {z.val}) =
                fun s : ℝ ↦ if s < 0 then (Measure.dirac x {z.val})
                  else ∑' k : ℕ, jumpStepProbENNReal Q k s x z.val := by
              ext s
              split_ifs with hs
              · rw [jumpTransitionKernel_apply_of_nonpos Q hs.le x]
              · exact jumpTransitionKernel_singleton_eq_tsum_jumpStepProb Q hnonexp
                  (not_lt.mp hs) x z.val
            rw [heq]
            exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
              (Measurable.tsum fun k ↦ measurable_jumpStepProbENNReal Q k x z.val)
        exact (Measurable.tsum (f := fun (z : {z // z ≠ y}) (s : ℝ) ↦
          jumpTransitionKernel Q s x {z.val} * ENNReal.ofReal (Q z.val y)) fun z ↦
          (hm_p z).mul measurable_const).mul hK_meas
      exact (lintegral_mul_const (π {x}) hm_x).symm
  simp_rw [hterm] at h1
  rw [tsum_add, tsum_ite_eq] at h1
  have hint_sum : (∑' x : S, ∫⁻ s in Set.Ioc (0 : ℝ) 1,
        ((∑' z : {z // z ≠ y}, jumpTransitionKernel Q s x {z.val} * ENNReal.ofReal (Q z.val y)) *
          K s) * π {x}) =
      A * ∫⁻ s in Set.Ioc (0 : ℝ) 1, K s := by
    have hm_all : ∀ x : S, Measurable fun s : ℝ ↦
        ((∑' z : {z // z ≠ y}, jumpTransitionKernel Q s x {z.val} * ENNReal.ofReal (Q z.val y)) *
          K s) * π {x} := fun x ↦ by
      have hm_p : ∀ z : {z // z ≠ y}, Measurable fun s : ℝ ↦ jumpTransitionKernel Q s x {z.val} :=
        fun z ↦ by
          have heq : (fun s : ℝ ↦ jumpTransitionKernel Q s x {z.val}) =
              fun s : ℝ ↦ if s < 0 then (Measure.dirac x {z.val})
                else ∑' k : ℕ, jumpStepProbENNReal Q k s x z.val := by
            ext s
            split_ifs with hs
            · rw [jumpTransitionKernel_apply_of_nonpos Q hs.le x]
            · exact jumpTransitionKernel_singleton_eq_tsum_jumpStepProb Q hnonexp
                (not_lt.mp hs) x z.val
          rw [heq]
          exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
            (Measurable.tsum fun k ↦ measurable_jumpStepProbENNReal Q k x z.val)
      exact ((Measurable.tsum (f := fun (z : {z // z ≠ y}) (s : ℝ) ↦
        jumpTransitionKernel Q s x {z.val} * ENNReal.ofReal (Q z.val y)) fun z ↦
        (hm_p z).mul measurable_const).mul hK_meas).mul measurable_const
    rw [← lintegral_tsum fun x ↦ (hm_all x).aemeasurable.restrict,
      ← lintegral_const_mul A hK_meas]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hinner_x : ∀ x : S,
        ((∑' z : {z // z ≠ y}, jumpTransitionKernel Q s x {z.val} * ENNReal.ofReal (Q z.val y)) *
          K s) * π {x} =
          (∑' z : {z // z ≠ y},
            (jumpTransitionKernel Q s x {z.val} * π {x}) * ENNReal.ofReal (Q z.val y)) * K s :=
      fun x ↦ by
        rw [mul_right_comm, ← ENNReal.tsum_mul_right]
        congr 1
        exact tsum_congr fun z ↦ by ring
    simp_rw [hinner_x]
    rw [ENNReal.tsum_mul_right, tsum_comm]
    congr 1
    refine tsum_congr fun z ↦ ?_
    rw [ENNReal.tsum_mul_right, hinv_pt s hs.1.le z.val]
  rw [hint_sum] at h1
  rcases eq_or_lt_of_le (jumpHoldingRate_nonneg Q y) with hq0 | hq_pos
  · rw [← hq0, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one] at h1
    have hK1 : (∫⁻ s in Set.Ioc (0 : ℝ) 1, K s) = 1 := by
      have hK_eq : ∀ s ∈ Set.Ioc (0 : ℝ) 1, K s = 1 := fun s _ ↦ by
        simp [K, ← hq0]
      rw [setLIntegral_congr_fun measurableSet_Ioc hK_eq, setLIntegral_one, Real.volume_Ioc,
        sub_zero, ENNReal.ofReal_one]
    rw [hK1, mul_one] at h1
    have hA0 : A = 0 := by
      have hcancel := (ENNReal.add_right_inj (measure_ne_top π {y})).mp
        (by simpa [add_comm] using h1)
      exact hcancel
    rw [hA0, ← hq0, ENNReal.ofReal_zero, mul_zero]
  · set I : ℝ≥0∞ := ∫⁻ s in Set.Ioc (0 : ℝ) 1, K s
    have hqI : ENNReal.ofReal (jumpHoldingRate Q y) * I =
        ENNReal.ofReal (1 - Real.exp (-jumpHoldingRate Q y)) :=
      mul_lintegral_exp_one_sub_eq hq_pos
    have hexp_lt1 : Real.exp (-jumpHoldingRate Q y) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hq_pos)
    have h1_sub_pos : 0 < ENNReal.ofReal (1 - Real.exp (-jumpHoldingRate Q y)) :=
      ENNReal.ofReal_pos.mpr (sub_pos.mpr hexp_lt1)
    have hI_ne_zero : I ≠ 0 := right_ne_zero_of_mul (hqI.symm ▸ h1_sub_pos.ne')
    have hI_ne_top : I ≠ ⊤ := by
      have hK_le : ∀ s ∈ Set.Ioc (0 : ℝ) 1, K s ≤ 1 := fun s hs ↦ by
        simp only [K]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
          (by nlinarith [hq_pos, hs.2]))
      refine ne_of_lt (lt_of_le_of_lt
        (setLIntegral_mono' measurableSet_Ioc hK_le) ?_)
      rw [setLIntegral_one, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top
    have hsplit_π : π {y} =
        π {y} * ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y)) +
          (π {y} * ENNReal.ofReal (jumpHoldingRate Q y)) * I := by
      rw [mul_assoc, hqI, ← mul_add, ← ENNReal.ofReal_add (Real.exp_nonneg _)
        (sub_nonneg.mpr hexp_lt1.le), add_sub_cancel, ENNReal.ofReal_one, mul_one]
    have hterm_fin : π {y} * ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y)) ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top π {y}) ENNReal.ofReal_ne_top
    have heq_mul : A * I = (π {y} * ENNReal.ofReal (jumpHoldingRate Q y)) * I :=
      (ENNReal.add_right_inj hterm_fin).mp (h1.trans hsplit_π)
    exact (ENNReal.mul_left_inj hI_ne_zero hI_ne_top).mp heq_mul

/-- **Rate-weighted embedded-chain invariance.** If `Q` is conservative and non-explosive and a
finite measure `π` on `S` is invariant under `jumpTransitionKernel Q t` for all `t ≥ 0`, then the
rate-weighted measure `π.withDensity (fun z ↦ ENNReal.ofReal (jumpHoldingRate Q z))` is invariant
under `embeddedJumpKernel Q`. -/
theorem invariant_embeddedJumpKernel_withDensity_jumpHoldingRate (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q) {π : Measure S} [IsFiniteMeasure π]
    (hπ : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel Q t).Invariant π) :
    (embeddedJumpKernel Q).Invariant
      (π.withDensity fun z ↦ ENNReal.ofReal (jumpHoldingRate Q z)) := by
  classical
  rw [Kernel.Invariant]
  refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  have hm_w : Measurable fun z : S ↦ ENNReal.ofReal (jumpHoldingRate Q z) :=
    measurable_of_countable _
  have hm_k : Measurable fun z : S ↦ embeddedJumpKernel Q z {y} :=
    measurable_of_countable _
  rw [Measure.bind_apply (measurableSet_singleton y)
      (embeddedJumpKernel Q).measurable.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hm_w hm_k,
    lintegral_countable'
      ((fun z ↦ ENNReal.ofReal (jumpHoldingRate Q z)) * fun z ↦ embeddedJumpKernel Q z {y}),
    withDensity_apply _ (measurableSet_singleton y),
    ← lintegral_indicator (measurableSet_singleton y),
    lintegral_countable' (({y} : Set S).indicator fun z ↦ ENNReal.ofReal (jumpHoldingRate Q z))]
  simp only [Pi.mul_apply]
  have hrhs : (∑' a : S,
        (({y} : Set S).indicator (fun z ↦ ENNReal.ofReal (jumpHoldingRate Q z)) a) * π {a}) =
      ENNReal.ofReal (jumpHoldingRate Q y) * π {y} := by
    rw [tsum_eq_single y fun a ha ↦ by simp [ha]]
    simp
  rw [hrhs]
  have hterm : ∀ z : S,
      (ENNReal.ofReal (jumpHoldingRate Q z) * embeddedJumpKernel Q z {y}) * π {z} =
        if z = y then 0 else π {z} * ENNReal.ofReal (Q z y) := fun z ↦ by
    rw [embeddedJumpKernel_apply_singleton, ← ENNReal.ofReal_mul (jumpHoldingRate_nonneg Q z),
      mul_embeddedJumpMatrix_eq Q z y]
    by_cases hzy : z = y
    · subst hzy; simp
    · rw [ite_eq_right (Ne.symm hzy), ite_eq_right hzy, mul_comm]
  have hind : (∑' z : S,
        (ENNReal.ofReal (jumpHoldingRate Q z) * embeddedJumpKernel Q z {y}) * π {z}) =
      ∑' z : S, {z : S | z ≠ y}.indicator (fun z ↦ π {z} * ENNReal.ofReal (Q z y)) z := by
    refine tsum_congr fun z ↦ ?_
    rw [hterm z]
    by_cases hzy : z = y
    · subst hzy; simp
    · rw [ite_eq_right hzy, Set.indicator_of_mem hzy]
  rw [hind, ← tsum_subtype {z : S | z ≠ y} (fun z ↦ π {z} * ENNReal.ofReal (Q z y))]
  change (∑' z : {z // z ≠ y}, π {z.val} * ENNReal.ofReal (Q z.val y)) = _
  rw [tsum_offDiag_invariant_eq_mul_jumpHoldingRate Q hnonexp hπ y, mul_comm]

/-- Every state has strictly positive stay probability at every time `t > 0`:
`0 < jumpTransitionKernel Q t x {x}`. -/
theorem jumpTransitionKernel_apply_singleton_self_pos (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] {t : ℝ} (ht : 0 < t) (x : S) :
    0 < jumpTransitionKernel Q t x {x} := by
  classical
  have h0 : 0 < jumpStepProbENNReal Q 0 t x x := by
    rw [jumpStepProbENNReal_zero Q ht.le x x, ite_eq_left rfl, mul_one, ENNReal.ofReal_pos]
    exact Real.exp_pos _
  exact lt_of_lt_of_le h0 (jumpStepProbENNReal_le_jumpTransitionKernel Q 0 ht x x)

private lemma exists_jumpStepProbENNReal_pos_of_pow_pos (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] :
    ∀ (k : ℕ) (x y : S), 0 < ((embeddedJumpKernel Q) ^ k) x {y} →
      ∃ j ≤ k, ∀ t : ℝ, 0 < t → 0 < jumpStepProbENNReal Q j t x y := by
  intro k
  induction k with
  | zero =>
    intro x y hpos
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton y)] at hpos
    classical
    by_cases hyx : y = x
    · subst hyx
      refine ⟨0, le_rfl, fun t ht ↦ ?_⟩
      rw [jumpStepProbENNReal_zero Q ht.le y y, ite_eq_left rfl, mul_one, ENNReal.ofReal_pos]
      exact Real.exp_pos _
    · simp [hyx] at hpos
  | succ k ih =>
    intro x y hpos
    change 0 < (((embeddedJumpKernel Q) ^ k) ∘ₖ embeddedJumpKernel Q) x {y} at hpos
    rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton y),
      lintegral_countable' fun z ↦ ((embeddedJumpKernel Q) ^ k) z {y}] at hpos
    have hex : ∃ z : S, 0 < ((embeddedJumpKernel Q) ^ k) z {y} * embeddedJumpKernel Q x {z} := by
      by_contra hnot
      push Not at hnot
      have h0 : ∀ z : S, ((embeddedJumpKernel Q) ^ k) z {y} * embeddedJumpKernel Q x {z} = 0 :=
        fun z ↦ le_antisymm (hnot z) zero_le
      simp_rw [h0] at hpos
      simp at hpos
    obtain ⟨z, hz_mul⟩ := hex
    have hz2 : 0 < ((embeddedJumpKernel Q) ^ k) z {y} :=
      pos_iff_ne_zero.mpr (left_ne_zero_of_mul hz_mul.ne')
    have hz1 : 0 < embeddedJumpKernel Q x {z} :=
      pos_iff_ne_zero.mpr (right_ne_zero_of_mul hz_mul.ne')
    by_cases hzx : z = x
    · subst hzx
      obtain ⟨j, hj, hstep⟩ := ih z y hz2
      exact ⟨j, hj.trans (Nat.le_succ k), hstep⟩
    · have hqxz : 0 < Q x z := by
        rw [embeddedJumpKernel_apply_singleton, ENNReal.ofReal_pos] at hz1
        classical
        rw [embeddedJumpMatrix_def, rawEmbeddedJumpMatrix_def] at hz1
        by_cases hq : jumpHoldingRate Q x = 0
        · simp [hq, hzx] at hz1
        · rw [ite_eq_right hq, ite_eq_right hzx] at hz1
          exact (div_pos_iff.mp hz1).elim (fun h ↦ h.1)
            (fun h ↦ absurd h.2 (not_lt.mpr (jumpHoldingRate_nonneg Q x)))
      obtain ⟨j, hj, hstep⟩ := ih z y hz2
      refine ⟨j + 1, Nat.succ_le_succ hj, fun t ht ↦ ?_⟩
      let F : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * s)) *
        ∑' w : {w // w ≠ x}, ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q j (t - s) w y
      have hF_meas : Measurable F :=
        (ENNReal.measurable_ofReal.comp ((measurable_const_mul _).exp)).mul
          (Measurable.tsum (f := fun (w : {w // w ≠ x}) (s : ℝ) ↦
            ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q j (t - s) w y) fun w ↦
            measurable_const.mul
              ((measurable_jumpStepProbENNReal Q j w.val y).comp
                (measurable_const.sub measurable_id)))
      rw [jumpStepProbENNReal_succ_eq_backward Q j ht.le x y,
        show (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * s)) *
          ∑' w : {w // w ≠ x}, ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q j (t - s) w y) =
          ∫⁻ s in Set.Ioc 0 t, F s from rfl,
        setLIntegral_pos_iff hF_meas]
      have hsub : Set.Ioo 0 t ⊆
          Function.support (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * s)) *
            (∑' w : {w // w ≠ x},
              ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q j (t - s) w y)) ∩
            Set.Ioc 0 t := fun s hs ↦ by
        refine ⟨?_, hs.1, hs.2.le⟩
        rw [Function.mem_support, ne_eq, mul_eq_zero]
        push Not
        refine ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', ?_⟩
        have hterm : 0 < ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q j (t - s) z y :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hqxz).ne'
            (hstep (t - s) (sub_pos.mpr hs.2)).ne'
        have hle := le_tsum
          (fun w : {w // w ≠ x} ↦
            ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q j (t - s) w y)
          (⟨z, hzx⟩ : {w // w ≠ x})
        exact (lt_of_lt_of_le hterm hle).ne'
      have hvol : 0 < volume (Set.Ioo 0 t) := by
        rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
        exact ht
      exact lt_of_lt_of_le hvol (measure_mono hsub)

/-- **Lévy positivity**: for every `t > 0`, if `y` is reachable from `x` under the embedded jump
kernel `embeddedJumpKernel Q`, then `0 < jumpTransitionKernel Q t x {y}`. -/
theorem jumpTransitionKernel_apply_singleton_pos_of_reaches (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] {t : ℝ} (ht : 0 < t) {x y : S}
    (hreach : (embeddedJumpKernel Q).Reaches x y) :
    0 < jumpTransitionKernel Q t x {y} := by
  obtain ⟨k, hk⟩ := (Kernel.reaches_def x y).mp hreach
  obtain ⟨j, _, hj⟩ := exists_jumpStepProbENNReal_pos_of_pow_pos Q k x y hk
  exact lt_of_lt_of_le (hj t ht) (jumpStepProbENNReal_le_jumpTransitionKernel Q j ht x y)

/-- If the embedded discrete-time jump kernel `embeddedJumpKernel Q` is irreducible, then
`jumpTransitionKernel Q t` is irreducible for every `t > 0`. -/
theorem isIrreducible_jumpTransitionKernel_of_embedded (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q)]
    {t : ℝ} (ht : 0 < t) :
    Kernel.IsIrreducible Measure.count (jumpTransitionKernel Q t) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  have hreach := (Kernel.isIrreducible_count_iff_forall_reaches.mp inferInstance :
    ∀ a b : S, (embeddedJumpKernel Q).Reaches a b) x y
  exact (Kernel.reaches_def x y).mpr
    ⟨1, by simpa using jumpTransitionKernel_apply_singleton_pos_of_reaches Q ht hreach⟩

/-- Every continuous-time jump kernel `jumpTransitionKernel Q t` (`t ≥ 0`) is aperiodic because
every state has positive one-step return probability. -/
theorem isAperiodic_jumpTransitionKernel (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    {t : ℝ} (ht : 0 ≤ t) : (jumpTransitionKernel Q t).IsAperiodic := by
  rw [Kernel.isAperiodic_iff]
  intro x
  refine Kernel.period_eq_one_of_pos_apply ?_
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [jumpTransitionKernel_zero, Kernel.id_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton x)]
    exact zero_lt_one
  · exact jumpTransitionKernel_apply_singleton_self_pos Q ht_pos x

end KolmogorovAndSemigroup

end ProbabilityTheory
