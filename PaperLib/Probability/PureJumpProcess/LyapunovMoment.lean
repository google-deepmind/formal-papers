module

public import PaperLib.Probability.PureJumpProcess.JumpSemigroup
public import PaperLib.Probability.PureJumpProcess.StoppedChain

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Lyapunov Non-Explosion, Moment Bounds, Sublevel Truncation, and Dynkin's Formula

Finite-sublevel Lyapunov drift bounds, almost-sure non-explosion, uniform sublevel truncation
approximation, and Dynkin's formula for countable-state pure-jump Markov processes realized via
`ProbabilityTheory.jumpChainLaw` under standard Lean axioms:

1. **Finite-state exponential Grönwall and Dynkin identities**: if `jumpOp Δ Φ V ≤ c • V` on a
   finite state space, then `𝔼_{x₀}[V(X_t)] ≤ exp(c * t) * V(x₀)`
   (`integral_jumpProcess_le_of_finite_drift`), proved via the matrix exponential semigroup.
2. **Countable-state Lyapunov non-explosion and moment bounds**: under a nonnegative Lyapunov
   function `V : S → ℝ` with finite sublevel sets `{x | V x ≤ B}` and drift
   `jumpOp Δ Φ V ≤ c • V`, exit probabilities decay as `exp(c' * T) * V(x₀) / B`
   (`jumpChainLaw_not_staysBefore_le_of_lyapunov`), jump counts are almost surely finite at every
   horizon (`ae_jumpCountAt_lt_top_of_lyapunov`, `ae_tendsto_jumpTime_nhds_top_of_lyapunov`), and
   both `lintegral` and Bochner moment bounds hold (`lintegral_jumpProcess_le_of_lyapunov`,
   `integrable_lyapunov_jumpProcess`, `integral_jumpProcess_le_of_lyapunov`,
   `integrable_jumpProcess_of_lyapunov`, `abs_integral_jumpProcess_le_of_lyapunov`).
3. **Uniform sublevel truncation and Dynkin's formula**: localized `stoppedJumpRate` approximations
   for observables dominated in square by a second finite-sublevel Lyapunov function `W`
   (`abs_integral_jumpProcess_sub_stoppedJumpRate_le_of_eqOn`,
   `abs_integral_jumpProcess_sub_stoppedJumpRate_le`), and Dynkin's integral identity on countable
   state spaces (`integral_jumpProcess_sub_eq_integral_jumpOp_of_lyapunov`).
4. **Yule pure-birth non-vacuity and sharpness witnesses**: unbounded total jump rates `n + 1` on
   `ℕ` (`not_bddAbove_totalJumpRate_yule`), almost-sure non-explosion
   (`ae_tendsto_jumpTime_nhds_top_yule`, `ae_jumpCountAt_lt_top_yule`), exponential first-moment
   bound (`integral_jumpProcess_yule_le`), and Dynkin's identity via `W(n) = (n + 1)^2`
   (`integral_jumpProcess_yule_dynkin`).

## Main declarations

* `integral_jumpProcess_le_of_finite_drift`, `jumpChainLaw_not_staysBefore_le_of_lyapunov`,
  `ae_jumpCountAt_lt_top_of_lyapunov`, `ae_tendsto_jumpTime_nhds_top_of_lyapunov`.
* `lintegral_jumpProcess_le_of_lyapunov`, `integrable_lyapunov_jumpProcess`,
  `integral_jumpProcess_le_of_lyapunov`, `integrable_jumpProcess_of_lyapunov`,
  `abs_integral_jumpProcess_le_of_lyapunov`.
* `abs_integral_jumpProcess_sub_stoppedJumpRate_le_of_eqOn`,
  `abs_integral_jumpProcess_sub_stoppedJumpRate_le`,
  `integral_jumpProcess_sub_eq_integral_jumpOp_of_lyapunov`.
* `yuleJumpMap`, `yuleJumpRate`, `not_bddAbove_totalJumpRate_yule`,
  `ae_tendsto_jumpTime_nhds_top_yule`, `ae_jumpCountAt_lt_top_yule`,
  `integral_jumpProcess_yule_le`, `integral_jumpProcess_yule_dynkin`.

## References

* Quentin Badolle, Ankit Gupta, Mustafa Khammash, *Unbiased Estimation of Second-Order Parameter
  Sensitivities for Stochastic Reaction Networks*, arXiv:2410.11471 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### 1. Finite-State Grönwall Drift and Dynkin Identity -/

section FiniteDrift
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S] [Fintype ι]

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S] in
private lemma hasDerivAt_exp_smul_jumpOpMatrix_mulVec [Fintype S] [DecidableEq S]
    (Δ : ι → S → S) (Φ : ι → S → ℝ) (f : S → ℝ) (x₀ : S) (s : ℝ) :
    HasDerivAt (fun r ↦ (NormedSpace.exp (r • jumpOpMatrix Δ Φ) *ᵥ f) x₀)
      ((NormedSpace.exp (s • jumpOpMatrix Δ Φ) *ᵥ jumpOp Δ Φ f) x₀) s := by
  let Q := jumpOpMatrix Δ Φ
  rw [show (fun r ↦ (NormedSpace.exp (r • Q) *ᵥ f) x₀) =
      fun r ↦ ∑ y : S, NormedSpace.exp (r • Q) x₀ y * f y from
    funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]]
  refine (HasDerivAt.fun_sum fun y _ ↦
    (Matrix.hasDerivAt_exp_smul_apply Q x₀ y s).mul_const (f y)).congr_deriv ?_
  rw [show (∑ y : S, (NormedSpace.exp (s • Q) * Q) x₀ y * f y) =
      ((NormedSpace.exp (s • Q) * Q) *ᵥ f) x₀ from by simp [Matrix.mulVec, dotProduct],
    ← Matrix.mulVec_mulVec, jumpOpMatrix_mulVec]

/-- Grönwall moment inequality for finite-state pure-jump CTMCs: if `jumpOp Δ Φ V x ≤ c * V x`
everywhere, then `𝔼_{x₀}[V(X_t)] ≤ exp(c * t) * V(x₀)`. -/
theorem integral_jumpProcess_le_of_finite_drift (Δ : ι → S → S) {Φ : ι → S → ℝ}
    (hΦ : ∀ i x, 0 ≤ Φ i x) {V : S → ℝ} {c : ℝ} (hdrift : ∀ x, jumpOp Δ Φ V x ≤ c * V x)
    (t : ℝ≥0) (x₀ : S) :
    ∫ ω, V (jumpProcess ω t) ∂jumpChainLaw Δ Φ x₀ ≤ Real.exp (c * (t : ℝ)) * V x₀ := by
  classical
  cases nonempty_fintype S
  let Q : Matrix S S ℝ := jumpOpMatrix Δ Φ
  have hMetz : Q.IsMetzler := (isMarkovGenerator_jumpOpMatrix Δ hΦ).isMetzler
  let u : ℝ → ℝ := fun s ↦ (NormedSpace.exp (s • Q) *ᵥ V) x₀
  let g : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * u s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g
      (Real.exp (-c * s) * ((NormedSpace.exp (s • Q) *ᵥ jumpOp Δ Φ V) x₀ - c * u s)) s :=
    fun s ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (-c * r)) (-c * Real.exp (-c * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-c)).exp
      exact (hexp.mul (hasDerivAt_exp_smul_jumpOpMatrix_mulVec Δ Φ V x₀ s)).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs; rw [(hg_deriv s).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr ?_)
    have hnonneg := (Matrix.isMetzler_iff_forall_exp_nonneg Q).mp hMetz s hs.le
    calc (NormedSpace.exp (s • Q) *ᵥ jumpOp Δ Φ V) x₀
        = ∑ y : S, NormedSpace.exp (s • Q) x₀ y * jumpOp Δ Φ V y := by
            simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ y : S, NormedSpace.exp (s • Q) x₀ y * (c * V y) :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hdrift y) (hnonneg x₀ y)
      _ = c * u s := by simp [u, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have hle : g (t : ℝ) ≤ g 0 := hg_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) t.coe_nonneg t.coe_nonneg
  have hg0 : g 0 = V x₀ := by simp [g, u]
  rw [integral_jumpProcess_eq_exp_smul_mulVec Δ hΦ V t x₀]
  calc u (t : ℝ)
      = Real.exp (c * (t : ℝ)) * g (t : ℝ) := by
          dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]
          rw [show c * (t : ℝ) + -c * (t : ℝ) = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (c * (t : ℝ)) * V x₀ :=
          mul_le_mul_of_nonneg_left (hg0 ▸ hle) (Real.exp_pos _).le

private lemma integral_jumpProcess_sub_eq_integral_jumpOp_of_finite (Δ : ι → S → S)
    {Φ : ι → S → ℝ} (hΦ : ∀ i x, 0 ≤ Φ i x) (f : S → ℝ) (T : ℝ≥0) (x₀ : S) :
    ∫ ω, f (jumpProcess ω T) ∂jumpChainLaw Δ Φ x₀ - f x₀ =
      ∫ s in (0 : ℝ)..(T : ℝ),
        ∫ ω, jumpOp Δ Φ f (jumpProcess ω s.toNNReal) ∂jumpChainLaw Δ Φ x₀ := by
  classical
  cases nonempty_fintype S
  let Q : Matrix S S ℝ := jumpOpMatrix Δ Φ
  let u : ℝ → ℝ := fun s ↦ (NormedSpace.exp (s • Q) *ᵥ f) x₀
  let u' : ℝ → ℝ := fun s ↦ (NormedSpace.exp (s • Q) *ᵥ jumpOp Δ Φ f) x₀
  have hu'_cont : Continuous u' := by
    rw [show u' = fun s ↦ ∑ y : S, NormedSpace.exp (s • Q) x₀ y * jumpOp Δ Φ f y from
      funext fun _ ↦ by simp [u', Matrix.mulVec, dotProduct]]
    exact continuous_finsetSum _ fun y _ ↦
      (((continuous_apply y).comp ((continuous_apply x₀).comp
        (Matrix.continuous_exp_smul Q))).mul continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_exp_smul_jumpOpMatrix_mulVec Δ Φ f x₀ s)
    (hu'_cont.intervalIntegrable 0 (T : ℝ))
  have hu0 : u 0 = f x₀ := by simp [u]
  rw [integral_jumpProcess_eq_exp_smul_mulVec Δ hΦ f T x₀,
    show (NormedSpace.exp ((T : ℝ) • Q) *ᵥ f) x₀ = u (T : ℝ) from rfl, ← hu0, ← hftc]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le T.coe_nonneg] at hs
  rw [integral_jumpProcess_eq_exp_smul_mulVec Δ hΦ (jumpOp Δ Φ f) s.toNNReal x₀,
    Real.coe_toNNReal s hs.1]

end FiniteDrift

/-! ### 2. Countable-State Lyapunov Non-Explosion and Moment Bounds -/

section LyapunovCountable
variable {S ι : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [Fintype ι]

private def liftDplusPath {Dplus : Set S} (ω : ℕ → ↥Dplus × ℝ≥0∞) : ℕ → S × ℝ≥0∞ :=
  fun n ↦ ((ω n).1.val, (ω n).2)

omit [Countable S] [MeasurableSingletonClass S] [Fintype ι] in
private lemma measurable_liftDplusPath {Dplus : Set S} :
    Measurable (liftDplusPath (Dplus := Dplus)) :=
  measurable_pi_iff.mpr fun n ↦
    (measurable_subtypeVal.comp (measurable_fst.comp (measurable_pi_apply n))).prodMk
      (measurable_snd.comp (measurable_pi_apply n))

private lemma map_liftDplusPath_jumpChainLaw {D Dplus : Set S}
    {Δ : ι → S → S} (hmap : ∀ i, ∀ x ∈ D, Δ i x ∈ Dplus) {Φ : ι → S → ℝ}
    (hΦ : ∀ i x, 0 ≤ Φ i x) {x₀ : S} (hx₀ : x₀ ∈ Dplus) :
    let Δsub : ι → ↥Dplus → ↥Dplus :=
      fun i z ↦ by classical exact if hz : z.val ∈ D then ⟨Δ i z.val, hmap i z.val hz⟩ else z
    let Φsub : ι → ↥Dplus → ℝ := fun i z ↦ stoppedJumpRate D Φ i z.val
    (jumpChainLaw Δsub Φsub ⟨x₀, hx₀⟩).map liftDplusPath =
      jumpChainLaw Δ (stoppedJumpRate D Φ) x₀ := by
  classical
  intro Δsub Φsub
  let f : ↥Dplus × ℝ≥0∞ → S × ℝ≥0∞ := Prod.map Subtype.val id
  have hf : Measurable f := measurable_subtypeVal.prodMap measurable_id
  have hstep : ∀ s : ↥Dplus × ℝ≥0∞,
      (jumpChainKernel Δsub Φsub s).map f =
        jumpChainKernel Δ (stoppedJumpRate D Φ) (f s) := fun s ↦ by
    rw [jumpChainKernel_apply, jumpChainKernel_apply]
    have : IsProbabilityMeasure ((jumpStepKernel Δsub Φsub s.1).map Subtype.val) :=
      isProbabilityMeasure_iff.mpr (by
        rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, Set.preimage_univ,
          measure_univ])
    have hprod : ((jumpStepKernel Δsub Φsub s.1).prod (waitingKernel Φsub s.1)).map f =
        ((jumpStepKernel Δsub Φsub s.1).map Subtype.val).prod (waitingKernel Φsub s.1) := by
      refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
      rw [Measure.map_apply hf (hA.prod hB),
        show f ⁻¹' (A ×ˢ B) = (Subtype.val ⁻¹' A) ×ˢ B from rfl,
        Measure.prod_prod, Measure.map_apply measurable_subtypeVal hA]
    dsimp only [f] at hprod ⊢
    rw [hprod]
    dsimp only [Prod.map_fst, Prod.map_snd, id_eq]
    congr 1
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [Measure.map_apply measurable_subtypeVal (measurableSet_singleton y)]
    have h0_sub : ∀ i, 0 ≤ Φsub i s.1 := fun i ↦ stoppedJumpRate_nonneg hΦ i s.1.val
    have h0 : ∀ i, 0 ≤ stoppedJumpRate D Φ i s.1.val := fun i ↦ stoppedJumpRate_nonneg hΦ i s.1.val
    by_cases hy : y ∈ Dplus
    · rw [show Subtype.val ⁻¹' ({y} : Set S) = ({⟨y, hy⟩} : Set ↥Dplus) from by
          ext z; simp [Subtype.ext_iff],
        jumpStepKernel_apply_singleton h0_sub ⟨y, hy⟩, jumpStepKernel_apply_singleton h0 y,
        show totalJumpRate Φsub s.1 = totalJumpRate (stoppedJumpRate D Φ) s.1.val from rfl]
      by_cases hpos : 0 < totalJumpRate (stoppedJumpRate D Φ) s.1.val
      · have hsD : s.1.val ∈ D := by
          by_contra hnot
          exact (lt_irrefl 0) (totalJumpRate_stoppedJumpRate_of_notMem Φ hnot ▸ hpos)
        rw [ite_eq_left hpos, ite_eq_left hpos]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hΔeq : (Δsub i s.1 = ⟨y, hy⟩) ↔ (Δ i s.1.val = y) := by
          simp [Δsub, hsD, Subtype.ext_iff]
        by_cases hiy : Δ i s.1.val = y
        · rw [ite_eq_left (hΔeq.mpr hiy), ite_eq_left hiy]
        · rw [ite_eq_right (mt hΔeq.mp hiy), ite_eq_right hiy]
      · simp only [ite_eq_right hpos, Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_apply, Set.mem_singleton_iff, Subtype.ext_iff, Pi.one_apply]
    · rw [show Subtype.val ⁻¹' ({y} : Set S) = (∅ : Set ↥Dplus) from by
          ext z; simp [show z.val ≠ y from fun h ↦ hy (h ▸ z.property)],
        measure_empty, jumpStepKernel_apply_singleton h0 y]
      split_ifs with hpos
      · have hsD : s.1.val ∈ D := by
          by_contra hnot
          exact (lt_irrefl 0) (totalJumpRate_stoppedJumpRate_of_notMem Φ hnot ▸ hpos)
        symm; refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hiy ↦ hy ?_
        rw [← hiy]; exact hmap i s.1.val hsD
      · rw [Measure.dirac_apply' _ (measurableSet_singleton y)]
        simp [show y ≠ s.1.val from fun h ↦ hy (h ▸ s.1.property)]
  rw [jumpChainLaw_def, jumpChainLaw_def]
  have hcomp := Measure.markovChainLaw_map_comp
    (Measure.dirac (⟨x₀, hx₀⟩, (0 : ℝ≥0∞))) (jumpChainKernel Δsub Φsub)
    (jumpChainKernel Δ (stoppedJumpRate D Φ)) hf hstep
  rwa [Measure.map_dirac' hf] at hcomp

private lemma ae_waiting_eq_top_of_notMem (D : Set S) (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S) :
    ∀ᵐ ω ∂jumpChainLaw Δ (stoppedJumpRate D Φ) x₀,
      ∀ k : ℕ, (ω k).1 ∉ D → (ω (k + 1)).2 = ⊤ := by
  classical
  refine ae_all_iff.mpr fun k ↦ ?_; rw [ae_iff]
  have hD : MeasurableSet D := D.to_countable.measurableSet
  let Bad : Set ((S × ℝ≥0∞) × (S × ℝ≥0∞)) := {q | q.1.1 ∉ D ∧ q.2.2 ≠ ⊤}
  have hBad : MeasurableSet Bad :=
    (hD.compl.preimage (measurable_fst.comp measurable_fst)).inter
      ((measurableSet_singleton (⊤ : ℝ≥0∞)).compl.preimage (measurable_snd.comp measurable_snd))
  rw [show {ω : ℕ → S × ℝ≥0∞ | ¬ ((ω k).1 ∉ D → (ω (k + 1)).2 = ⊤)} =
        (fun ω : ℕ → S × ℝ≥0∞ ↦ (ω k, ω (k + 1))) ⁻¹' Bad from by ext; simp [Bad],
    ← Measure.map_apply ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))) hBad,
    jumpChainLaw_def, TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.compProd_apply hBad]
  refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hBad)).mpr
    (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hp : p.1 ∈ D
  · rw [show Prod.mk p ⁻¹' Bad = ∅ from by ext q; simp [Bad, hp], measure_empty]
  · have hwait : waitingKernel (stoppedJumpRate D Φ) p.1 = Measure.dirac ⊤ := by
      rw [waitingKernel_def, totalJumpRate_stoppedJumpRate_of_notMem Φ hp,
        ite_eq_right (lt_irrefl 0)]
    rw [show Prod.mk p ⁻¹' Bad = (Set.univ : Set S) ×ˢ ({⊤}ᶜ : Set ℝ≥0∞) from by
        ext q; simp [Bad, hp],
      jumpChainKernel_apply, Measure.prod_prod, hwait,
      Measure.dirac_apply' _ (measurableSet_singleton ⊤).compl]; simp

private lemma stoppedJumpRate_finite_set_props {D : Set S} (hD_fin : D.Finite)
    (Δ : ι → S → S) {Φ : ι → S → ℝ} (hΦ : ∀ i x, 0 ≤ Φ i x) {x₀ : S} (hx₀D : x₀ ∈ D) :
    let P_stop := jumpChainLaw Δ (stoppedJumpRate D Φ) x₀
    (∀ᵐ ω ∂P_stop, ∀ t : ℝ≥0, jumpCountAt ω t < ⊤) ∧
    (∀ (V : S → ℝ) (c : ℝ) (T : ℝ≥0), (∀ x, 0 ≤ V x) → 0 ≤ c →
      (∀ x ∈ D, jumpOp Δ Φ V x ≤ c * V x) →
      Integrable (fun ω ↦ V (jumpProcess ω T)) P_stop ∧
        ∫ ω, V (jumpProcess ω T) ∂P_stop ≤ Real.exp (c * (T : ℝ)) * V x₀) ∧
    (∀ (f : S → ℝ) (T : ℝ≥0),
      IntervalIntegrable
        (fun s ↦ ∫ ω, jumpOp Δ (stoppedJumpRate D Φ) f (jumpProcess ω s.toNNReal) ∂P_stop)
        volume 0 (T : ℝ) ∧
      ∫ ω, f (jumpProcess ω T) ∂P_stop - f x₀ =
        ∫ s in (0 : ℝ)..(T : ℝ),
          ∫ ω, jumpOp Δ (stoppedJumpRate D Φ) f (jumpProcess ω s.toNNReal) ∂P_stop) := by
  classical
  intro P_stop
  let Dplus : Set S := D ∪ ⋃ x ∈ D, ⋃ i : ι, {Δ i x}
  have hDplus_fin : Dplus.Finite :=
    hD_fin.union (hD_fin.biUnion fun x _ ↦ Set.finite_iUnion fun i ↦ Set.finite_singleton _)
  let _ : Fintype ↥Dplus := hDplus_fin.fintype
  have hmap : ∀ i, ∀ x ∈ D, Δ i x ∈ Dplus := fun i x hx ↦
    Set.mem_union_right _ (Set.mem_biUnion hx (Set.mem_iUnion.mpr ⟨i, rfl⟩))
  have hx₀ : x₀ ∈ Dplus := Set.subset_union_left hx₀D
  let Δsub : ι → ↥Dplus → ↥Dplus :=
    fun i z ↦ if hz : z.val ∈ D then ⟨Δ i z.val, hmap i z.val hz⟩ else z
  let Φsub : ι → ↥Dplus → ℝ := fun i z ↦ stoppedJumpRate D Φ i z.val
  let P_sub := jumpChainLaw Δsub Φsub ⟨x₀, hx₀⟩
  have hΦsub : ∀ i z, 0 ≤ Φsub i z := fun i z ↦ stoppedJumpRate_nonneg hΦ i z.val
  have hlaw : P_sub.map liftDplusPath = P_stop := map_liftDplusPath_jumpChainLaw hmap hΦ hx₀
  have hint_eq : ∀ (h : S → ℝ) (t : ℝ≥0),
      ∫ ω, h (jumpProcess ω t) ∂P_stop = ∫ ω, h (jumpProcess ω t).val ∂P_sub := fun h t ↦ by
    rw [← hlaw]
    exact integral_map measurable_liftDplusPath.aemeasurable
      ((measurable_of_countable h).comp (measurable_jumpProcess t)).aestronglyMeasurable
  have hJ_eq : ∀ (h : S → ℝ) (z : ↥Dplus),
      jumpOp Δsub Φsub (fun y : ↥Dplus ↦ h y.val) z = jumpOp Δ (stoppedJumpRate D Φ) h z.val :=
    fun h z ↦ by
      by_cases hz : z.val ∈ D
      · simp only [jumpOp_apply, Φsub, stoppedJumpRate_of_mem Φ _ hz, Δsub, dite_eq_left hz]
      · simp [jumpOp_apply, Φsub, hz]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hlaw]
    let S_fin : Set (ℕ → S × ℝ≥0∞) := {ω | ∀ t : ℝ≥0, jumpCountAt ω t < ⊤}
    have hm_set : MeasurableSet S_fin := by
      rw [show S_fin = ⋂ M : ℕ, ⋃ n : ℕ, {ω | ((M : ℝ≥0) : ℝ≥0∞) < jumpTime ω n} from by
        ext ω; simp only [S_fin, Set.mem_ofPred_eq, jumpCountAt_lt_top_iff, Set.mem_iInter,
          Set.mem_iUnion]
        exact ⟨fun h M ↦ h (M : ℝ≥0), fun h t ↦ by
          obtain ⟨M, hM⟩ := exists_nat_ge t; obtain ⟨n, hn⟩ := h M
          exact ⟨n, (ENNReal.coe_le_coe.mpr hM).trans_lt hn⟩⟩]
      exact MeasurableSet.iInter fun M ↦
        MeasurableSet.iUnion fun n ↦ measurableSet_lt measurable_const (measurable_jumpTime n)
    rw [ae_iff]
    change (P_sub.map liftDplusPath) S_finᶜ = 0
    rw [Measure.map_apply measurable_liftDplusPath hm_set.compl]
    exact ae_iff.mp ((ae_jumpCountAt_lt_top_of_finite Δsub Φsub ⟨x₀, hx₀⟩).mono fun _ hω ↦ hω)
  · intro V c T hV hc hdrift
    let Vsub : ↥Dplus → ℝ := fun z ↦ V z.val
    have hdrift_sub : ∀ z : ↥Dplus, jumpOp Δsub Φsub Vsub z ≤ c * Vsub z := fun z ↦ by
      rw [hJ_eq V z]
      by_cases hz : z.val ∈ D
      · rw [jumpOp_stoppedJumpRate_of_mem (fun _ _ _ ↦ rfl) Φ V hz]; exact hdrift z.val hz
      · rw [jumpOp_stoppedJumpRate_of_notMem Δ Φ V hz]; exact mul_nonneg hc (hV z.val)
    have hint_sub : Integrable (fun ω ↦ Vsub (jumpProcess ω T)) P_sub := by
      let M : ℝ := Finset.univ.sup' ⟨⟨x₀, hx₀⟩, Finset.mem_univ _⟩ fun z ↦ |Vsub z|
      exact Integrable.mono' (integrable_const M)
        ((measurable_of_countable Vsub).comp (measurable_jumpProcess T)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le
          (Finset.le_sup' (fun z : ↥Dplus ↦ |Vsub z|) (Finset.mem_univ _)))
    refine ⟨by
        rw [← hlaw]
        exact (integrable_map_measure
          ((measurable_of_countable V).comp (measurable_jumpProcess T)).aestronglyMeasurable
          measurable_liftDplusPath.aemeasurable).mpr hint_sub,
      (hint_eq V T).trans_le (integral_jumpProcess_le_of_finite_drift Δsub hΦsub hdrift_sub T
        ⟨x₀, hx₀⟩)⟩
  · intro f T
    let fsub : ↥Dplus → ℝ := fun z ↦ f z.val
    have hRHS_eq : ∀ s : ℝ,
        (∫ ω, jumpOp Δ (stoppedJumpRate D Φ) f (jumpProcess ω s.toNNReal) ∂P_stop) =
          ∫ ω, jumpOp Δsub Φsub fsub (jumpProcess ω s.toNNReal) ∂P_sub := fun s ↦
      (hint_eq (jumpOp Δ (stoppedJumpRate D Φ) f) s.toNNReal).trans
        (integral_congr_ae (Filter.Eventually.of_forall
          fun ω ↦ (hJ_eq f (jumpProcess ω s.toNNReal)).symm))
    have hcont : Continuous (fun s : ℝ ↦
        ∫ ω, jumpOp Δsub Φsub fsub (jumpProcess ω s.toNNReal) ∂P_sub) := by
      let Qsub := jumpOpMatrix Δsub Φsub
      have h_nonneg : ∀ s : ℝ, 0 ≤ s →
          (∫ ω, jumpOp Δsub Φsub fsub (jumpProcess ω s.toNNReal) ∂P_sub) =
            (NormedSpace.exp (s • Qsub) *ᵥ jumpOp Δsub Φsub fsub) ⟨x₀, hx₀⟩ := fun s hs ↦ by
        rw [integral_jumpProcess_eq_exp_smul_mulVec Δsub hΦsub _ s.toNNReal ⟨x₀, hx₀⟩,
          Real.coe_toNNReal s hs]
      refine continuousOn_univ.mp ?_; rw [← Set.Iic_union_Ici (a := (0 : ℝ))]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
      · refine (continuousOn_const (c := (NormedSpace.exp ((0 : ℝ) • Qsub) *ᵥ
          jumpOp Δsub Φsub fsub) ⟨x₀, hx₀⟩)).congr fun s hs ↦ ?_
        dsimp only; rw [Real.toNNReal_of_nonpos hs]
        simpa using h_nonneg 0 le_rfl
      · have hc_sum : Continuous (fun s : ℝ ↦ ∑ y : ↥Dplus,
            NormedSpace.exp (s • Qsub) ⟨x₀, hx₀⟩ y * jumpOp Δsub Φsub fsub y) := by
          refine continuous_finsetSum Finset.univ fun y _ ↦ ?_
          exact (((continuous_apply y).comp ((continuous_apply ⟨x₀, hx₀⟩).comp
            (Matrix.continuous_exp_smul Qsub))).mul continuous_const)
        exact hc_sum.continuousOn.congr fun s (hs : 0 ≤ s) ↦
          (h_nonneg s hs).trans (by simp [Matrix.mulVec, dotProduct])
    refine ⟨(hcont.congr fun s ↦ (hRHS_eq s).symm).intervalIntegrable 0 (T : ℝ), ?_⟩
    rw [hint_eq f T, show f x₀ = fsub ⟨x₀, hx₀⟩ from rfl,
      integral_jumpProcess_sub_eq_integral_jumpOp_of_finite Δsub hΦsub fsub T ⟨x₀, hx₀⟩]
    exact intervalIntegral.integral_congr fun s _ ↦ (hRHS_eq s).symm

/-- Sublevel-exit tail bound under a Lyapunov drift condition:
$P_{x_0}(\neg \mathrm{JumpChainStaysBefore}\,\{V \le B\}\,T) \le e^{c T} V(x_0) / B$
for every $B > 0$ and $c \ge 0$. -/
theorem jumpChainLaw_not_staysBefore_le_of_lyapunov (Δ : ι → S → S) {Φ : ι → S → ℝ}
    (hΦ : ∀ i x, 0 ≤ Φ i x) {V : S → ℝ} (hV : ∀ x, 0 ≤ V x)
    (hV_fin : ∀ B : ℝ, {x : S | V x ≤ B}.Finite) {c : ℝ} (hc : 0 ≤ c)
    (hdrift : ∀ x, jumpOp Δ Φ V x ≤ c * V x) {B : ℝ} (hB : 0 < B) (T : ℝ≥0) (x₀ : S) :
    (jumpChainLaw Δ Φ x₀).real {ω | ¬ JumpChainStaysBefore {x | V x ≤ B} T ω} ≤
      Real.exp (c * (T : ℝ)) * V x₀ / B := by
  let D := {x : S | V x ≤ B}
  by_cases hx₀B : V x₀ ≤ B
  · obtain ⟨hfin, hVprop, _⟩ := stoppedJumpRate_finite_set_props (hV_fin B) Δ hΦ hx₀B
    obtain ⟨hint, hmom⟩ := hVprop V c T hV hc fun x _ ↦ hdrift x
    let P_stop := jumpChainLaw Δ (stoppedJumpRate D Φ) x₀
    rw [jumpChainLaw_real_not_jumpChainStaysBefore_eq (Δ₂ := Δ) (Φ₂ := stoppedJumpRate D Φ)
      (fun _ _ _ ↦ rfl) (fun i _ hx ↦ (stoppedJumpRate_of_mem Φ i hx).symm) x₀ T]
    have hae_exit : ∀ᵐ ω ∂(P_stop.restrict {ω | ¬ JumpChainStaysBefore D T ω}),
        B ≤ V (jumpProcess ω T) := by
      rw [ae_restrict_iff' (s := {ω | ¬ JumpChainStaysBefore D T ω})
        (measurableSet_jumpChainStaysBefore D T).compl]
      filter_upwards [hfin, ae_waiting_eq_top_of_notMem D Δ Φ x₀] with ω hcnt hwait hnot
      rw [jumpChainStaysBefore_iff] at hnot; push Not at hnot
      obtain ⟨l, hl_le, hl_notD⟩ := hnot (hcnt T)
      have hl_top : jumpTime ω (l + 1) = ⊤ := by rw [jumpTime_succ, hwait l hl_notD, add_top]
      rw [jumpProcess_eq_of_mem hl_le (hl_top ▸ ENNReal.coe_lt_top)]
      exact le_of_lt (not_le.mp hl_notD)
    have hmarkov : B * P_stop.real {ω | ¬ JumpChainStaysBefore D T ω} ≤
        Real.exp (c * (T : ℝ)) * V x₀ := calc
      B * P_stop.real {ω | ¬ JumpChainStaysBefore D T ω}
          = ∫ _ in {ω | ¬ JumpChainStaysBefore D T ω}, B ∂P_stop := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in {ω | ¬ JumpChainStaysBefore D T ω}, V (jumpProcess ω T) ∂P_stop :=
              integral_mono_ae integrableOn_const hint.integrableOn hae_exit
        _ ≤ ∫ ω, V (jumpProcess ω T) ∂P_stop :=
              setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ hV _)
        _ ≤ Real.exp (c * (T : ℝ)) * V x₀ := hmom
    rwa [le_div_iff₀ hB, mul_comm]
  · have hlt : B < V x₀ := not_le.mp hx₀B
    have hexp_ge : 1 ≤ Real.exp (c * (T : ℝ)) := Real.one_le_exp (mul_nonneg hc T.coe_nonneg)
    refine measureReal_le_one.trans ?_
    rw [le_div_iff₀ hB, one_mul]
    exact (by linarith : B ≤ 1 * V x₀).trans (mul_le_mul_of_nonneg_right hexp_ge (hV x₀))

/-- Almost-sure finiteness of jump counts at all horizons under a Lyapunov function with finite
sublevel sets. -/
theorem ae_jumpCountAt_lt_top_of_lyapunov (Δ : ι → S → S) {Φ : ι → S → ℝ}
    (hΦ : ∀ i x, 0 ≤ Φ i x) {V : S → ℝ} (hV : ∀ x, 0 ≤ V x)
    (hV_fin : ∀ B : ℝ, {x : S | V x ≤ B}.Finite) {c : ℝ}
    (hdrift : ∀ x, jumpOp Δ Φ V x ≤ c * V x) (x₀ : S) :
    ∀ᵐ ω ∂jumpChainLaw Δ Φ x₀, ∀ t : ℝ≥0, jumpCountAt ω t < ⊤ := by
  let P := jumpChainLaw Δ Φ x₀; let c' : ℝ := max c 0
  have hc' : 0 ≤ c' := le_max_right c 0
  have hdrift' : ∀ x, jumpOp Δ Φ V x ≤ c' * V x := fun x ↦
    (hdrift x).trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (hV x))
  have hM : ∀ M : ℕ, ∀ᵐ ω ∂P, jumpCountAt ω (M : ℝ≥0) < ⊤ := fun M ↦ by
    let T : ℝ≥0 := (M : ℝ≥0); let Boom : Set (ℕ → S × ℝ≥0∞) := {ω | ¬ jumpCountAt ω T < ⊤}
    have hle_n : ∀ n : ℕ, P.real Boom ≤ Real.exp (c' * (T : ℝ)) * V x₀ / ((n : ℝ) + 1) :=
      fun n ↦ (measureReal_mono (s₁ := Boom)
          (s₂ := {ω | ¬ JumpChainStaysBefore {x | V x ≤ (n : ℝ) + 1} T ω})
          fun ω (hω : ω ∈ Boom) hstay ↦ hω ((jumpChainStaysBefore_iff.mp hstay).1)).trans
        (jumpChainLaw_not_staysBefore_le_of_lyapunov Δ hΦ hV hV_fin hc' hdrift'
          (by positivity) T x₀)
    have htend : Tendsto (fun n : ℕ ↦ Real.exp (c' * (T : ℝ)) * V x₀ / ((n : ℝ) + 1))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact ae_iff.mpr ((measureReal_eq_zero_iff (h := measure_ne_top P Boom)).mp
      (le_antisymm (ge_of_tendsto' htend hle_n) measureReal_nonneg))
  filter_upwards [ae_all_iff.mpr hM] with ω hω t
  obtain ⟨M, hMt⟩ := exists_nat_ge t; obtain ⟨n, hn⟩ := jumpCountAt_lt_top_iff.mp (hω M)
  exact jumpCountAt_lt_top_iff.mpr ⟨n, (ENNReal.coe_le_coe.mpr hMt).trans_lt hn⟩

/-- Almost-sure divergence of jump times to `∞` under a Lyapunov function with finite sublevel
sets. -/
theorem ae_tendsto_jumpTime_nhds_top_of_lyapunov (Δ : ι → S → S) {Φ : ι → S → ℝ}
    (hΦ : ∀ i x, 0 ≤ Φ i x) {V : S → ℝ} (hV : ∀ x, 0 ≤ V x)
    (hV_fin : ∀ B : ℝ, {x : S | V x ≤ B}.Finite) {c : ℝ}
    (hdrift : ∀ x, jumpOp Δ Φ V x ≤ c * V x) (x₀ : S) :
    ∀ᵐ ω ∂jumpChainLaw Δ Φ x₀, Tendsto (jumpTime ω) atTop (𝓝 ⊤) :=
  (ae_jumpCountAt_lt_top_of_lyapunov Δ hΦ hV hV_fin hdrift x₀).mono
    fun _ h ↦ tendsto_jumpTime_nhds_top_iff.mpr h

/-- `lintegral` Lyapunov moment bound on a countable state space:
$\int^- \mathrm{ofReal}(V(X_T))\,\mathrm{d}P_{x_0} \le \mathrm{ofReal}(e^{c T} V(x_0))$. -/
theorem lintegral_jumpProcess_le_of_lyapunov (Δ : ι → S → S) {Φ : ι → S → ℝ}
    (hΦ : ∀ i x, 0 ≤ Φ i x) {V : S → ℝ} (hV : ∀ x, 0 ≤ V x)
    (hV_fin : ∀ B : ℝ, {x : S | V x ≤ B}.Finite) {c : ℝ} (hc : 0 ≤ c)
    (hdrift : ∀ x, jumpOp Δ Φ V x ≤ c * V x) (T : ℝ≥0) (x₀ : S) :
    ∫⁻ ω, ENNReal.ofReal (V (jumpProcess ω T)) ∂jumpChainLaw Δ Φ x₀ ≤
      ENNReal.ofReal (Real.exp (c * (T : ℝ)) * V x₀) := by
  let P := jumpChainLaw Δ Φ x₀
  let B : ℕ → ℝ := fun n ↦ V x₀ + (n : ℝ)
  let Sn : ℕ → Set (ℕ → S × ℝ≥0∞) := fun n ↦ {ω | JumpChainStaysBefore {x | V x ≤ B n} T ω}
  have hSn_mono : Monotone Sn := fun m n hmn ω hω ↦
    JumpChainStaysBefore.mono (D₁ := {x | V x ≤ B m}) (D₂ := {x | V x ≤ B n})
      (fun x (hx : V x ≤ B m) ↦ show V x ≤ B n from hx.trans (by dsimp [B]; gcongr)) hω
  let fn : ℕ → (ℕ → S × ℝ≥0∞) → ℝ≥0∞ :=
    fun n ↦ (Sn n).indicator fun ω ↦ ENNReal.ofReal (V (jumpProcess ω T))
  have hfn_meas : ∀ n, Measurable (fn n) := fun n ↦
    (((measurable_of_countable V).comp (measurable_jumpProcess T)).ennreal_ofReal).indicator
      (measurableSet_jumpChainStaysBefore _ T)
  have hfn_mono : Monotone fn := fun m n hmn ω ↦
    Set.indicator_le_indicator_of_subset (hSn_mono hmn) (fun _ ↦ zero_le) ω
  have hae_sup : ∀ᵐ ω ∂P, ENNReal.ofReal (V (jumpProcess ω T)) = ⨆ n : ℕ, fn n ω := by
    filter_upwards [ae_jumpCountAt_lt_top_of_lyapunov Δ hΦ hV hV_fin hdrift x₀] with ω hfin
    obtain ⟨N, hN⟩ := exists_jumpCountAt_eq_natCast (hfin T).ne
    let Mreal : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      fun l ↦ V (ω l).1
    obtain ⟨m, hm⟩ := exists_nat_ge Mreal
    have hmem : ω ∈ Sn m := jumpChainStaysBefore_iff_exists_jumpCountAt.mpr
      ⟨N, hN, jumpChainStaysUpTo_iff.mpr fun k hk ↦
        (Finset.le_sup' (fun l ↦ V (ω l).1) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
          (hm.trans (by dsimp [B]; linarith [hV x₀]))⟩
    exact le_antisymm (le_iSup_of_le m (by simp [fn, hmem]))
      (iSup_le fun n ↦ Set.indicator_le_self _ _ ω)
  rw [lintegral_congr_ae hae_sup, lintegral_iSup hfn_meas hfn_mono]
  refine iSup_le fun n ↦ ?_
  have hx₀B : V x₀ ≤ B n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  obtain ⟨_, hVprop, _⟩ := stoppedJumpRate_finite_set_props (hV_fin (B n)) Δ hΦ hx₀B
  obtain ⟨hint, hmom⟩ := hVprop V c T hV hc fun x _ ↦ hdrift x
  let D := {x : S | V x ≤ B n}
  let P_stop := jumpChainLaw Δ (stoppedJumpRate D Φ) x₀
  dsimp only [fn]; rw [lintegral_indicator (measurableSet_jumpChainStaysBefore D T)]
  have hintP : IntegrableOn (fun ω ↦ V (jumpProcess ω T)) (Sn n) P :=
    IntegrableOn.of_bound (measure_lt_top P _)
      (((measurable_of_countable V).comp (measurable_jumpProcess T)).aestronglyMeasurable) (B n)
      ((ae_restrict_iff' (measurableSet_jumpChainStaysBefore D T)).mpr
        (Filter.Eventually.of_forall fun ω hω ↦ by
          change |V (jumpProcess ω T)| ≤ B n
          rw [abs_of_nonneg (hV _)]
          exact JumpChainStaysBefore.jumpProcess_mem le_rfl hω))
  have hloc : ∫⁻ ω in Sn n, ENNReal.ofReal (V (jumpProcess ω T)) ∂P =
      ∫⁻ ω in Sn n, ENNReal.ofReal (V (jumpProcess ω T)) ∂P_stop := by
    rw [← ofReal_integral_eq_lintegral_ofReal hintP (Filter.Eventually.of_forall fun _ ↦ hV _),
      ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
        (Filter.Eventually.of_forall fun _ ↦ hV _)]
    congr 1
    exact setIntegral_jumpChainStaysBefore_jumpProcess_congr (Δ₂ := Δ) (Φ₂ := stoppedJumpRate D Φ)
      (fun _ _ _ ↦ rfl) (fun i _ hx ↦ (stoppedJumpRate_of_mem Φ i hx).symm) x₀ le_rfl
      (fun _ _ ↦ rfl)
  rw [hloc]
  exact (setLIntegral_le_lintegral _ _).trans
    ((ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ hV _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hmom))

/-- Under a Lyapunov drift condition, `V (jumpProcess ω T)` is Bochner integrable. -/
theorem integrable_lyapunov_jumpProcess (Δ : ι → S → S) {Φ : ι → S → ℝ}
    (hΦ : ∀ i x, 0 ≤ Φ i x) {V : S → ℝ} (hV : ∀ x, 0 ≤ V x)
    (hV_fin : ∀ B : ℝ, {x : S | V x ≤ B}.Finite) {c : ℝ}
    (hdrift : ∀ x, jumpOp Δ Φ V x ≤ c * V x) (T : ℝ≥0) (x₀ : S) :
    Integrable (fun ω ↦ V (jumpProcess ω T)) (jumpChainLaw Δ Φ x₀) := by
  let c' : ℝ := max c 0
  have hdrift' : ∀ x, jumpOp Δ Φ V x ≤ c' * V x := fun x ↦
    (hdrift x).trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (hV x))
  have hlt : (∫⁻ ω, ENNReal.ofReal (V (jumpProcess ω T)) ∂jumpChainLaw Δ Φ x₀) < ⊤ :=
    (lintegral_jumpProcess_le_of_lyapunov Δ hΦ hV hV_fin (le_max_right c 0) hdrift' T x₀).trans_lt
      ENNReal.ofReal_lt_top
  refine ⟨((measurable_of_countable V).comp (measurable_jumpProcess T)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simpa only [fun ω ↦ Real.eNorm_eq_ofReal (hV (jumpProcess ω T))] using hlt

/-- Bochner integral Lyapunov moment bound on a countable state space:
$\mathbb{E}_{x_0}[V(X_T)] \le e^{c T} V(x_0)$ for `0 ≤ c`. -/
theorem integral_jumpProcess_le_of_lyapunov (Δ : ι → S → S) {Φ : ι → S → ℝ}
    (hΦ : ∀ i x, 0 ≤ Φ i x) {V : S → ℝ} (hV : ∀ x, 0 ≤ V x)
    (hV_fin : ∀ B : ℝ, {x : S | V x ≤ B}.Finite) {c : ℝ} (hc : 0 ≤ c)
    (hdrift : ∀ x, jumpOp Δ Φ V x ≤ c * V x) (T : ℝ≥0) (x₀ : S) :
    ∫ ω, V (jumpProcess ω T) ∂jumpChainLaw Δ Φ x₀ ≤ Real.exp (c * (T : ℝ)) * V x₀ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ hV _)
    ((measurable_of_countable V).comp (measurable_jumpProcess T)).aestronglyMeasurable]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_jumpProcess_le_of_lyapunov Δ hΦ hV hV_fin hc hdrift T x₀)
  rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hV x₀))] at hle

/-- Every observable `f` dominated linearly by a Lyapunov function (`|f x| ≤ K * V x`) is
integrable under `jumpChainLaw Δ Φ x₀`. -/
theorem integrable_jumpProcess_of_lyapunov (Δ : ι → S → S) {Φ : ι → S → ℝ}
    (hΦ : ∀ i x, 0 ≤ Φ i x) {V : S → ℝ} (hV : ∀ x, 0 ≤ V x)
    (hV_fin : ∀ B : ℝ, {x : S | V x ≤ B}.Finite) {c : ℝ}
    (hdrift : ∀ x, jumpOp Δ Φ V x ≤ c * V x) {f : S → ℝ} {K : ℝ}
    (hf : ∀ x, |f x| ≤ K * V x) (T : ℝ≥0) (x₀ : S) :
    Integrable (fun ω ↦ f (jumpProcess ω T)) (jumpChainLaw Δ Φ x₀) :=
  Integrable.mono'
    ((integrable_lyapunov_jumpProcess Δ hΦ hV hV_fin hdrift T x₀).const_mul (max K 0))
    ((measurable_of_countable f).comp (measurable_jumpProcess T)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le
      ((hf _).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (hV _))))

/-- Moment bound for observables dominated by a Lyapunov function (`|f x| ≤ K * V x`). -/
theorem abs_integral_jumpProcess_le_of_lyapunov (Δ : ι → S → S) {Φ : ι → S → ℝ}
    (hΦ : ∀ i x, 0 ≤ Φ i x) {V : S → ℝ} (hV : ∀ x, 0 ≤ V x)
    (hV_fin : ∀ B : ℝ, {x : S | V x ≤ B}.Finite) {c : ℝ} (hc : 0 ≤ c)
    (hdrift : ∀ x, jumpOp Δ Φ V x ≤ c * V x) {f : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x, |f x| ≤ K * V x) (T : ℝ≥0) (x₀ : S) :
    |∫ ω, f (jumpProcess ω T) ∂jumpChainLaw Δ Φ x₀| ≤
      K * Real.exp (c * (T : ℝ)) * V x₀ := by
  have hintV := integrable_lyapunov_jumpProcess Δ hΦ hV hV_fin hdrift T x₀
  calc |∫ ω, f (jumpProcess ω T) ∂jumpChainLaw Δ Φ x₀|
      ≤ ∫ ω, |f (jumpProcess ω T)| ∂jumpChainLaw Δ Φ x₀ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, K * V (jumpProcess ω T) ∂jumpChainLaw Δ Φ x₀ :=
          integral_mono (integrable_jumpProcess_of_lyapunov Δ hΦ hV hV_fin hdrift hf T x₀).abs
            (hintV.const_mul K) (fun _ ↦ hf _)
    _ = K * ∫ ω, V (jumpProcess ω T) ∂jumpChainLaw Δ Φ x₀ := integral_const_mul _ _
    _ ≤ K * (Real.exp (c * (T : ℝ)) * V x₀) :=
          mul_le_mul_of_nonneg_left
            (integral_jumpProcess_le_of_lyapunov Δ hΦ hV hV_fin hc hdrift T x₀) hK
    _ = K * Real.exp (c * (T : ℝ)) * V x₀ := by ring

end LyapunovCountable

/-! ### 3. Uniform Sublevel Truncation Approximation and Dynkin's Formula -/

section TruncationAndDynkin
variable {S ι : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [Fintype ι]

private lemma integrable_of_sq_le_lyapunov (Δ : ι → S → S) {Φ : ι → S → ℝ}
    (hΦ : ∀ i x, 0 ≤ Φ i x) {W : S → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hW_fin : ∀ B : ℝ, {x : S | W x ≤ B}.Finite) {c : ℝ}
    (hdrift : ∀ x, jumpOp Δ Φ W x ≤ c * W x) {g : S → ℝ} {K : ℝ}
    (hg : ∀ x, g x ^ 2 ≤ K * W x) (t : ℝ≥0) (x₀ : S) :
    Integrable (fun ω ↦ g (jumpProcess ω t)) (jumpChainLaw Δ Φ x₀) := by
  have hdom : Integrable (fun ω ↦ (max K 0 * W (jumpProcess ω t) + 1) / 2)
      (jumpChainLaw Δ Φ x₀) :=
    (((integrable_lyapunov_jumpProcess Δ hΦ hW hW_fin hdrift t x₀).const_mul (max K 0)).add
      (integrable_const 1)).div_const 2
  refine Integrable.mono' hdom
    ((measurable_of_countable g).comp (measurable_jumpProcess t)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have : 0 ≤ (|g (jumpProcess ω t)| - 1) ^ 2 := sq_nonneg _
  have h2 : |g (jumpProcess ω t)| ^ 2 = g (jumpProcess ω t) ^ 2 := sq_abs _
  have hKW : g (jumpProcess ω t) ^ 2 ≤ max K 0 * W (jumpProcess ω t) :=
    (hg _).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (hW _))
  linarith

/-- Uniform sublevel-truncation error bound for observables `g₁, g₂` agreeing on
`D = {x | V x ≤ B}` and satisfying `gᵢ(x)^2 ≤ K * W(x)`. -/
theorem abs_integral_jumpProcess_sub_stoppedJumpRate_le_of_eqOn {Δ Δ' : ι → S → S}
    {Φ : ι → S → ℝ} (hΦ : ∀ i x, 0 ≤ Φ i x)
    {V : S → ℝ} (hV : ∀ x, 0 ≤ V x) (hV_fin : ∀ B : ℝ, {x : S | V x ≤ B}.Finite)
    {cV : ℝ} (hcV : 0 ≤ cV) (hdriftV : ∀ x, jumpOp Δ Φ V x ≤ cV * V x)
    {W : S → ℝ} (hW : ∀ x, 0 ≤ W x) (hW_fin : ∀ B : ℝ, {x : S | W x ≤ B}.Finite)
    {cW : ℝ} (hcW : 0 ≤ cW) (hdriftW : ∀ x, jumpOp Δ Φ W x ≤ cW * W x)
    {B : ℝ} (hB : 0 < B) (hΔ' : ∀ i, ∀ x, V x ≤ B → Δ' i x = Δ i x)
    {g₁ g₂ : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hg_eq : ∀ x, V x ≤ B → g₁ x = g₂ x)
    (hg₁ : ∀ x, g₁ x ^ 2 ≤ K * W x) (hg₂ : ∀ x, g₂ x ^ 2 ≤ K * W x)
    (t : ℝ≥0) (x₀ : S) :
    |∫ ω, g₁ (jumpProcess ω t) ∂jumpChainLaw Δ Φ x₀ -
        ∫ ω, g₂ (jumpProcess ω t) ∂jumpChainLaw Δ' (stoppedJumpRate {x | V x ≤ B} Φ) x₀| ≤
      (K * Real.exp (cW * (t : ℝ)) * W x₀ + Real.exp (cV * (t : ℝ)) * V x₀) / Real.sqrt B := by
  let D : Set S := {x | V x ≤ B}
  let P := jumpChainLaw Δ Φ x₀
  let P_B := jumpChainLaw Δ' (stoppedJumpRate D Φ) x₀
  have hP_B_eq : P_B = jumpChainLaw Δ (stoppedJumpRate D Φ) x₀ :=
    jumpChainLaw_eq_of_stoppedJumpRate D hΔ' Φ x₀
  have hΦ_stop : ∀ i x, 0 ≤ stoppedJumpRate D Φ i x := stoppedJumpRate_nonneg hΦ
  have hdriftW_stop : ∀ x, jumpOp Δ (stoppedJumpRate D Φ) W x ≤ cW * W x := fun x ↦ by
    by_cases hx : x ∈ D
    · rw [jumpOp_stoppedJumpRate_of_mem (fun _ _ _ ↦ rfl) Φ W hx]; exact hdriftW x
    · rw [jumpOp_stoppedJumpRate_of_notMem Δ Φ W hx]; exact mul_nonneg hcW (hW x)
  have hint₁ := integrable_of_sq_le_lyapunov Δ hΦ hW hW_fin hdriftW hg₁ t x₀
  have hint₂ : Integrable (fun ω ↦ g₂ (jumpProcess ω t)) P_B :=
    hP_B_eq ▸ integrable_of_sq_le_lyapunov Δ hΦ_stop hW hW_fin hdriftW_stop hg₂ t x₀
  let E := {ω : ℕ → S × ℝ≥0∞ | JumpChainStaysBefore D t ω}
  have hE : MeasurableSet E := measurableSet_jumpChainStaysBefore D t
  have hsame : ∫ ω in E, g₁ (jumpProcess ω t) ∂P = ∫ ω in E, g₂ (jumpProcess ω t) ∂P_B :=
    hP_B_eq ▸ setIntegral_jumpChainStaysBefore_jumpProcess_congr
      (fun _ _ _ ↦ rfl) (fun i _ hx ↦ (stoppedJumpRate_of_mem Φ i hx).symm) x₀ le_rfl hg_eq
  have hdiff : ∫ ω, g₁ (jumpProcess ω t) ∂P - ∫ ω, g₂ (jumpProcess ω t) ∂P_B =
      ∫ ω in Eᶜ, g₁ (jumpProcess ω t) ∂P - ∫ ω in Eᶜ, g₂ (jumpProcess ω t) ∂P_B := by
    linarith [integral_add_compl hE hint₁, integral_add_compl hE hint₂]
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have htail_bound : ∀ (Q : Measure (ℕ → S × ℝ≥0∞)) [IsProbabilityMeasure Q] (g : S → ℝ),
      Integrable (fun ω ↦ g (jumpProcess ω t)) Q →
      Integrable (fun ω ↦ W (jumpProcess ω t)) Q →
      (∫ ω, W (jumpProcess ω t) ∂Q ≤ Real.exp (cW * (t : ℝ)) * W x₀) →
      (Q.real Eᶜ ≤ Real.exp (cV * (t : ℝ)) * V x₀ / B) →
      (∀ x, g x ^ 2 ≤ K * W x) →
      |∫ ω in Eᶜ, g (jumpProcess ω t) ∂Q| ≤
        (K * Real.exp (cW * (t : ℝ)) * W x₀ + Real.exp (cV * (t : ℝ)) * V x₀) /
          (2 * Real.sqrt B) := by
    intro Q _ g hg_int hW_int hW_mom hQ_exit hg_sq
    have hpt : ∀ ω, |g (jumpProcess ω t)| ≤
        (1 / (2 * Real.sqrt B)) * (K * W (jumpProcess ω t)) + Real.sqrt B / 2 := fun ω ↦ by
      have hsq_s : Real.sqrt (Real.sqrt B) ^ 2 = Real.sqrt B := Real.sq_sqrt hsB.le
      have hpos_ss : 0 < Real.sqrt (Real.sqrt B) := Real.sqrt_pos.mpr hsB
      have hamgm : 0 ≤ (|g (jumpProcess ω t)| / Real.sqrt (Real.sqrt B) -
          Real.sqrt (Real.sqrt B)) ^ 2 := sq_nonneg _
      have hexp_sq : (|g (jumpProcess ω t)| / Real.sqrt (Real.sqrt B) -
          Real.sqrt (Real.sqrt B)) ^ 2 =
          g (jumpProcess ω t) ^ 2 / Real.sqrt B - 2 * |g (jumpProcess ω t)| + Real.sqrt B := by
        rw [sub_sq, div_pow, sq_abs, hsq_s]; field_simp [hpos_ss.ne']
      have h2 : g (jumpProcess ω t) ^ 2 / Real.sqrt B ≤
          (1 / Real.sqrt B) * (K * W (jumpProcess ω t)) := by
        rw [div_eq_inv_mul, one_div]
        exact mul_le_mul_of_nonneg_left (hg_sq _) (inv_nonneg.mpr hsB.le)
      have h3 : (1 / Real.sqrt B) * (K * W (jumpProcess ω t)) / 2 =
          (1 / (2 * Real.sqrt B)) * (K * W (jumpProcess ω t)) := by ring
      linarith
    have hdom_int : Integrable
        (fun ω ↦ (1 / (2 * Real.sqrt B)) * (K * W (jumpProcess ω t)) + Real.sqrt B / 2) Q :=
      ((hW_int.const_mul K).const_mul (1 / (2 * Real.sqrt B))).add (integrable_const _)
    calc |∫ ω in Eᶜ, g (jumpProcess ω t) ∂Q|
        ≤ ∫ ω in Eᶜ, |g (jumpProcess ω t)| ∂Q := abs_integral_le_integral_abs
      _ ≤ ∫ ω in Eᶜ,
            ((1 / (2 * Real.sqrt B)) * (K * W (jumpProcess ω t)) + Real.sqrt B / 2) ∂Q :=
          integral_mono hg_int.abs.integrableOn hdom_int.integrableOn hpt
      _ = (1 / (2 * Real.sqrt B)) * (K * ∫ ω in Eᶜ, W (jumpProcess ω t) ∂Q) +
            (Real.sqrt B / 2) * Q.real Eᶜ := by
          rw [integral_add ((hW_int.const_mul K).const_mul _).integrableOn integrableOn_const,
            integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]; ring
      _ ≤ (1 / (2 * Real.sqrt B)) * (K * (Real.exp (cW * (t : ℝ)) * W x₀)) +
            (Real.sqrt B / 2) * (Real.exp (cV * (t : ℝ)) * V x₀ / B) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hQ_exit (by positivity))
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((setIntegral_le_integral hW_int
              (Filter.Eventually.of_forall fun _ ↦ hW _)).trans hW_mom) hK)
            (by positivity)
      _ = (K * Real.exp (cW * (t : ℝ)) * W x₀ + Real.exp (cV * (t : ℝ)) * V x₀) /
            (2 * Real.sqrt B) := by
          have hBsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB.le
          field_simp [hsB.ne', hB.ne']
          rw [sq, hBsq]; ring
  have hexit_P := jumpChainLaw_not_staysBefore_le_of_lyapunov Δ hΦ hV hV_fin hcV hdriftV hB t x₀
  have hb₁ := htail_bound P g₁ hint₁
    (integrable_lyapunov_jumpProcess Δ hΦ hW hW_fin hdriftW t x₀)
    (integral_jumpProcess_le_of_lyapunov Δ hΦ hW hW_fin hcW hdriftW t x₀) hexit_P hg₁
  have hb₂ : |∫ ω in Eᶜ, g₂ (jumpProcess ω t) ∂P_B| ≤
      (K * Real.exp (cW * (t : ℝ)) * W x₀ + Real.exp (cV * (t : ℝ)) * V x₀) /
        (2 * Real.sqrt B) := by
    rw [hP_B_eq] at hint₂ ⊢
    have hexit_PB : (jumpChainLaw Δ (stoppedJumpRate D Φ) x₀).real Eᶜ ≤
        Real.exp (cV * (t : ℝ)) * V x₀ / B :=
      (jumpChainLaw_real_not_jumpChainStaysBefore_eq (Δ₁ := Δ) (Δ₂ := Δ)
        (fun _ _ _ ↦ rfl) (fun i _ hx ↦ stoppedJumpRate_of_mem Φ i hx) x₀ t) ▸ hexit_P
    exact htail_bound (jumpChainLaw Δ (stoppedJumpRate D Φ) x₀) g₂ hint₂
      (integrable_lyapunov_jumpProcess Δ hΦ_stop hW hW_fin hdriftW_stop t x₀)
      (integral_jumpProcess_le_of_lyapunov Δ hΦ_stop hW hW_fin hcW hdriftW_stop t x₀) hexit_PB hg₂
  rw [hdiff]
  exact (abs_sub _ _).trans ((add_le_add hb₁ hb₂).trans_eq (by field_simp [hsB.ne']; ring))

/-- Uniform sublevel-truncation approximation for a single observable `g` satisfying
`g(x)^2 ≤ K * W(x)` when stopping rates outside `{x | V x ≤ B}`. -/
theorem abs_integral_jumpProcess_sub_stoppedJumpRate_le {Δ Δ' : ι → S → S}
    {Φ : ι → S → ℝ} (hΦ : ∀ i x, 0 ≤ Φ i x)
    {V : S → ℝ} (hV : ∀ x, 0 ≤ V x) (hV_fin : ∀ B : ℝ, {x : S | V x ≤ B}.Finite)
    {cV : ℝ} (hcV : 0 ≤ cV) (hdriftV : ∀ x, jumpOp Δ Φ V x ≤ cV * V x)
    {W : S → ℝ} (hW : ∀ x, 0 ≤ W x) (hW_fin : ∀ B : ℝ, {x : S | W x ≤ B}.Finite)
    {cW : ℝ} (hcW : 0 ≤ cW) (hdriftW : ∀ x, jumpOp Δ Φ W x ≤ cW * W x)
    {B : ℝ} (hB : 0 < B) (hΔ' : ∀ i, ∀ x, V x ≤ B → Δ' i x = Δ i x)
    {g : S → ℝ} {K : ℝ} (hK : 0 ≤ K) (hg : ∀ x, g x ^ 2 ≤ K * W x)
    (t : ℝ≥0) (x₀ : S) :
    |∫ ω, g (jumpProcess ω t) ∂jumpChainLaw Δ Φ x₀ -
        ∫ ω, g (jumpProcess ω t) ∂jumpChainLaw Δ' (stoppedJumpRate {x | V x ≤ B} Φ) x₀| ≤
      (K * Real.exp (cW * (t : ℝ)) * W x₀ + Real.exp (cV * (t : ℝ)) * V x₀) / Real.sqrt B :=
  abs_integral_jumpProcess_sub_stoppedJumpRate_le_of_eqOn hΦ hV hV_fin hcV hdriftV
    hW hW_fin hcW hdriftW hB hΔ' hK (fun _ _ ↦ rfl) hg hg t x₀

/-- **Dynkin's formula** for countable-state pure-jump Markov processes under a Lyapunov function
`W` with finite sublevels: if `f(x)^2 ≤ K * W(x)` and `(jumpOp Δ Φ f x)^2 ≤ K * W(x)`, then
`𝔼_{x₀}[f(X_T)] - f(x₀) = ∫_0^T 𝔼_{x₀}[(L_{Δ,Φ} f)(X_s)] ds`. -/
theorem integral_jumpProcess_sub_eq_integral_jumpOp_of_lyapunov (Δ : ι → S → S)
    {Φ : ι → S → ℝ} (hΦ : ∀ i x, 0 ≤ Φ i x)
    {W : S → ℝ} (hW : ∀ x, 0 ≤ W x) (hW_fin : ∀ B : ℝ, {x : S | W x ≤ B}.Finite)
    {c : ℝ} (hdrift : ∀ x, jumpOp Δ Φ W x ≤ c * W x)
    {f : S → ℝ} {K : ℝ} (hf : ∀ x, f x ^ 2 ≤ K * W x)
    (hLf : ∀ x, jumpOp Δ Φ f x ^ 2 ≤ K * W x) (T : ℝ≥0) (x₀ : S) :
    ∫ ω, f (jumpProcess ω T) ∂jumpChainLaw Δ Φ x₀ - f x₀ =
      ∫ s in (0 : ℝ)..(T : ℝ),
        ∫ ω, jumpOp Δ Φ f (jumpProcess ω s.toNNReal) ∂jumpChainLaw Δ Φ x₀ := by
  let P := jumpChainLaw Δ Φ x₀
  let c' : ℝ := max c 0; have hc' : 0 ≤ c' := le_max_right c 0
  have hdrift' : ∀ x, jumpOp Δ Φ W x ≤ c' * W x := fun x ↦
    (hdrift x).trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (hW x))
  let K' : ℝ := max K 0; have hK' : 0 ≤ K' := le_max_right K 0
  have hf' : ∀ x, f x ^ 2 ≤ K' * W x := fun x ↦
    (hf x).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (hW x))
  have hLf' : ∀ x, jumpOp Δ Φ f x ^ 2 ≤ K' * W x := fun x ↦
    (hLf x).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (hW x))
  let I : ℝ → ℝ := fun s ↦ ∫ ω, jumpOp Δ Φ f (jumpProcess ω s.toNNReal) ∂P
  have hI_int : IntervalIntegrable I volume 0 (T : ℝ) := by
    have hI_sm : StronglyMeasurable I :=
      (((measurable_of_countable (jumpOp Δ Φ f)).comp
        (measurable_uncurry_jumpProcess.comp
          (measurable_real_toNNReal.prodMap
            measurable_id))).stronglyMeasurable).integral_prod_right'
    let M : ℝ := (K' * Real.exp (c' * (T : ℝ)) * W x₀ + 1) / 2
    have hM_nn : 0 ≤ M := by have := hW x₀; dsimp [M]; positivity
    refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := M))
      hI_sm.aestronglyMeasurable ((ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ ?_)
    rw [Set.uIoc_of_le T.coe_nonneg] at hs
    have hs_le : (s.toNNReal : ℝ) ≤ (T : ℝ) := by rw [Real.coe_toNNReal s hs.1.le]; exact hs.2
    have hdom : Integrable (fun ω ↦ (K' * W (jumpProcess ω s.toNNReal) + 1) / 2) P :=
      (((integrable_lyapunov_jumpProcess Δ hΦ hW hW_fin hdrift' s.toNNReal x₀).const_mul K').add
        (integrable_const 1)).div_const 2
    have hLf_int := integrable_of_sq_le_lyapunov Δ hΦ hW hW_fin hdrift' hLf' s.toNNReal x₀
    change ‖I s‖ ≤ ‖M‖; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM_nn]
    calc |I s|
        ≤ ∫ ω, |jumpOp Δ Φ f (jumpProcess ω s.toNNReal)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (K' * W (jumpProcess ω s.toNNReal) + 1) / 2 ∂P :=
          integral_mono hLf_int.abs hdom fun ω ↦ by
            have := sq_nonneg (|jumpOp Δ Φ f (jumpProcess ω s.toNNReal)| - 1)
            have := sq_abs (jumpOp Δ Φ f (jumpProcess ω s.toNNReal))
            have := hLf' (jumpProcess ω s.toNNReal); linarith
      _ = (K' * ∫ ω, W (jumpProcess ω s.toNNReal) ∂P + 1) / 2 := by
          rw [integral_div, integral_add
            ((integrable_lyapunov_jumpProcess Δ hΦ hW hW_fin hdrift' s.toNNReal x₀).const_mul K')
            (integrable_const 1), integral_const_mul, integral_const, probReal_univ, one_smul]
      _ ≤ M := by
          dsimp only [M]
          have hmom := integral_jumpProcess_le_of_lyapunov Δ hΦ hW hW_fin hc' hdrift' s.toNNReal x₀
          have hexp : Real.exp (c' * (s.toNNReal : ℝ)) ≤ Real.exp (c' * (T : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le hc')
          have h1 : K' * ∫ ω, W (jumpProcess ω s.toNNReal) ∂P ≤
              K' * (Real.exp (c' * (T : ℝ)) * W x₀) :=
            mul_le_mul_of_nonneg_left (hmom.trans (mul_le_mul_of_nonneg_right hexp (hW x₀))) hK'
          linarith
  let C_T : ℝ := (K' + 1) * Real.exp (c' * (T : ℝ)) * W x₀
  let B : ℕ → ℝ := fun n ↦ W x₀ + (n : ℝ) + 1
  have herr : ∀ n : ℕ,
      |(∫ ω, f (jumpProcess ω T) ∂P - f x₀) - ∫ s in (0 : ℝ)..(T : ℝ), I s| ≤
        (1 + (T : ℝ)) * C_T / Real.sqrt (B n) := fun n ↦ by
    have hBn : 0 < B n := by dsimp [B]; linarith [hW x₀]
    have hx₀B : W x₀ ≤ B n := by dsimp [B]; linarith
    let D := {x : S | W x ≤ B n}
    let P_B := jumpChainLaw Δ (stoppedJumpRate D Φ) x₀
    let I_B : ℝ → ℝ :=
      fun s ↦ ∫ ω, jumpOp Δ (stoppedJumpRate D Φ) f (jumpProcess ω s.toNNReal) ∂P_B
    obtain ⟨_, _, hdyn_prop⟩ := stoppedJumpRate_finite_set_props (hW_fin (B n)) Δ hΦ hx₀B
    obtain ⟨hIB_int, hdyn_B⟩ := hdyn_prop f T
    have herr_f : |∫ ω, f (jumpProcess ω T) ∂P - ∫ ω, f (jumpProcess ω T) ∂P_B| ≤
        C_T / Real.sqrt (B n) :=
      (abs_integral_jumpProcess_sub_stoppedJumpRate_le hΦ hW hW_fin hc' hdrift'
        hW hW_fin hc' hdrift' hBn (fun _ _ _ ↦ rfl) hK' hf' T x₀).trans_eq (by dsimp [C_T]; ring)
    have herr_I : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), |I s - I_B s| ≤ C_T / Real.sqrt (B n) := by
      intro s hs
      have hLf_stop : ∀ x, jumpOp Δ (stoppedJumpRate D Φ) f x ^ 2 ≤ K' * W x := fun x ↦ by
        by_cases hx : x ∈ D
        · rw [jumpOp_stoppedJumpRate_of_mem (fun _ _ _ ↦ rfl) Φ f hx]; exact hLf' x
        · rw [jumpOp_stoppedJumpRate_of_notMem Δ Φ f hx]; simp [mul_nonneg hK' (hW x)]
      refine (abs_integral_jumpProcess_sub_stoppedJumpRate_le_of_eqOn hΦ hW hW_fin hc' hdrift'
        hW hW_fin hc' hdrift' hBn (fun _ _ _ ↦ rfl) hK'
        (fun x hx ↦ (jumpOp_stoppedJumpRate_of_mem (fun _ _ _ ↦ rfl) Φ f hx).symm)
        hLf' hLf_stop s.toNNReal x₀).trans ?_
      have hs_le : (s.toNNReal : ℝ) ≤ (T : ℝ) := by rw [Real.coe_toNNReal s hs.1]; exact hs.2
      have hexp : Real.exp (c' * (s.toNNReal : ℝ)) ≤ Real.exp (c' * (T : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le hc')
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [show K' * Real.exp (c' * (s.toNNReal : ℝ)) * W x₀ +
            Real.exp (c' * (s.toNNReal : ℝ)) * W x₀ =
          (K' + 1) * Real.exp (c' * (s.toNNReal : ℝ)) * W x₀ by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (hW x₀)
    have herr_int : |(∫ s in (0 : ℝ)..(T : ℝ), I s) - ∫ s in (0 : ℝ)..(T : ℝ), I_B s| ≤
        (T : ℝ) * (C_T / Real.sqrt (B n)) := by
      rw [← intervalIntegral.integral_sub hI_int hIB_int, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_T / Real.sqrt (B n))
        fun s hs ↦ ?_).trans_eq (by rw [sub_zero, abs_of_nonneg T.coe_nonneg]; ring)
      rw [Set.uIoc_of_le T.coe_nonneg] at hs; rw [Real.norm_eq_abs]
      exact herr_I s ⟨hs.1.le, hs.2⟩
    rw [show (∫ ω, f (jumpProcess ω T) ∂P - f x₀) - ∫ s in (0 : ℝ)..(T : ℝ), I s =
        (∫ ω, f (jumpProcess ω T) ∂P - ∫ ω, f (jumpProcess ω T) ∂P_B) -
          ((∫ s in (0 : ℝ)..(T : ℝ), I s) - ∫ s in (0 : ℝ)..(T : ℝ), I_B s) by
      linarith [hdyn_B]]
    exact (abs_sub _ _).trans ((add_le_add herr_f herr_int).trans_eq (by ring))
  have htend : Tendsto (fun n : ℕ ↦ (1 + (T : ℝ)) * C_T / Real.sqrt (B n)) atTop (𝓝 0) := by
    have hB_top : Tendsto B atTop atTop :=
      (tendsto_atTop_add_const_left _ (W x₀) tendsto_natCast_atTop_atTop).atTop_add
        tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hB_top)
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (ge_of_tendsto' htend herr) (abs_nonneg _)))

end TruncationAndDynkin

/-! ### 4. Countable-State Yule Pure-Birth Non-Vacuity & Sharpness Witnesses -/

section YuleWitness

/-- Unit-increment pure-birth jump map `n ↦ n + 1` on `ℕ`. -/
def yuleJumpMap (_ : Unit) (n : ℕ) : ℕ := n + 1

/-- Definitional expansion of `ProbabilityTheory.yuleJumpMap`. -/
lemma yuleJumpMap_def : yuleJumpMap = fun _ n ↦ n + 1 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.yuleJumpMap`. -/
@[simp, grind =]
lemma yuleJumpMap_apply (u : Unit) (n : ℕ) : yuleJumpMap u n = n + 1 := by rfl

/-- Unbounded linear pure-birth rate `n ↦ (n : ℝ) + 1` on `ℕ` (Yule process). -/
def yuleJumpRate (_ : Unit) (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Definitional expansion of `ProbabilityTheory.yuleJumpRate`. -/
lemma yuleJumpRate_def : yuleJumpRate = fun _ (n : ℕ) ↦ (n : ℝ) + 1 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.yuleJumpRate`. -/
@[simp, grind =]
lemma yuleJumpRate_apply (u : Unit) (n : ℕ) : yuleJumpRate u n = (n : ℝ) + 1 := by rfl

/-- The Yule process has unbounded total jump rates on `ℕ`, so bounded-rate non-explosion criteria
do not apply. -/
theorem not_bddAbove_totalJumpRate_yule :
    ¬ ∃ Λ : ℝ, ∀ n : ℕ, totalJumpRate yuleJumpRate n ≤ Λ := by
  rintro ⟨Λ, hΛ⟩
  obtain ⟨n, hn⟩ := exists_nat_gt Λ
  have h := hΛ n
  simp only [totalJumpRate_apply, Fintype.sum_unique, yuleJumpRate_apply] at h
  linarith

private lemma finite_sublevel_nat_add_one (B : ℝ) : {n : ℕ | (n : ℝ) + 1 ≤ B}.Finite := by
  refine ((Finset.range (⌊B⌋₊ + 1)).finite_toSet).subset fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq] at hn
  simp only [Finset.mem_coe, Finset.mem_range]
  exact Nat.lt_succ_of_le (Nat.le_floor (by linarith))

private lemma jumpOp_yule_linear (n : ℕ) :
    jumpOp yuleJumpMap yuleJumpRate (fun k : ℕ ↦ (k : ℝ) + 1) n = (n : ℝ) + 1 := by
  simp [jumpOp_apply]

/-- Despite having unbounded rates on `ℕ`, the linear Yule process is almost surely non-explosive
(contrasting with `ProbabilityTheory.ae_not_tendsto_jumpTime_natExp` for `2 ^ n` rates). -/
theorem ae_tendsto_jumpTime_nhds_top_yule (n₀ : ℕ) :
    ∀ᵐ ω ∂jumpChainLaw yuleJumpMap yuleJumpRate n₀, Tendsto (jumpTime ω) atTop (𝓝 ⊤) :=
  ae_tendsto_jumpTime_nhds_top_of_lyapunov yuleJumpMap
    (fun u n ↦ by rw [yuleJumpRate_apply]; positivity)
    (V := fun n : ℕ ↦ (n : ℝ) + 1) (fun n ↦ by positivity) finite_sublevel_nat_add_one (c := 1)
    (fun n ↦ by rw [jumpOp_yule_linear]; linarith) n₀

/-- Almost-sure finiteness of `jumpCountAt` at all horizons for the Yule pure-birth process. -/
theorem ae_jumpCountAt_lt_top_yule (n₀ : ℕ) :
    ∀ᵐ ω ∂jumpChainLaw yuleJumpMap yuleJumpRate n₀, ∀ t : ℝ≥0, jumpCountAt ω t < ⊤ :=
  (ae_tendsto_jumpTime_nhds_top_yule n₀).mono fun _ h ↦ tendsto_jumpTime_nhds_top_iff.mp h

/-- First-moment exponential bound $\mathbb{E}_{n_0}[X_t + 1] \le e^t (n_0 + 1)$ for the Yule
pure-birth process. -/
theorem integral_jumpProcess_yule_le (n₀ : ℕ) (t : ℝ≥0) :
    ∫ ω, ((jumpProcess ω t : ℕ) + 1 : ℝ) ∂jumpChainLaw yuleJumpMap yuleJumpRate n₀ ≤
      Real.exp (t : ℝ) * ((n₀ : ℝ) + 1) := by
  simpa using integral_jumpProcess_le_of_lyapunov yuleJumpMap
    (fun u n ↦ by rw [yuleJumpRate_apply]; positivity)
    (V := fun n : ℕ ↦ (n : ℝ) + 1) (fun n ↦ by positivity) finite_sublevel_nat_add_one
    zero_le_one (fun n ↦ by rw [jumpOp_yule_linear]; linarith) t n₀

/-- Dynkin integral identity for the first moment of the unbounded-rate Yule process on `ℕ`,
verified via the quadratic Lyapunov function $W(n) = (n + 1)^2$. -/
theorem integral_jumpProcess_yule_dynkin (n₀ : ℕ) (T : ℝ≥0) :
    ∫ ω, ((jumpProcess ω T : ℕ) + 1 : ℝ) ∂jumpChainLaw yuleJumpMap yuleJumpRate n₀ -
        ((n₀ : ℝ) + 1) =
      ∫ s in (0 : ℝ)..(T : ℝ),
        ∫ ω, ((jumpProcess ω s.toNNReal : ℕ) + 1 : ℝ)
          ∂jumpChainLaw yuleJumpMap yuleJumpRate n₀ := by
  have hW_fin : ∀ B : ℝ, {n : ℕ | ((n : ℝ) + 1) ^ 2 ≤ B}.Finite := fun B ↦ by
    refine (finite_sublevel_nat_add_one (max B 1)).subset fun n hn ↦ ?_
    rw [Set.mem_ofPred_eq] at hn ⊢
    nlinarith [le_max_left B 1, le_max_right B 1]
  have hdriftW : ∀ n : ℕ,
      jumpOp yuleJumpMap yuleJumpRate (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) n ≤
        3 * ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    simp only [jumpOp_apply, Fintype.sum_unique, yuleJumpMap_apply, yuleJumpRate_apply]
    push_cast; nlinarith
  have hd := integral_jumpProcess_sub_eq_integral_jumpOp_of_lyapunov yuleJumpMap
    (fun u n ↦ by rw [yuleJumpRate_apply]; positivity)
    (W := fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) (fun n ↦ sq_nonneg _) hW_fin hdriftW
    (f := fun n : ℕ ↦ (n : ℝ) + 1) (K := 1)
    (fun n ↦ by linarith) (fun n ↦ by rw [jumpOp_yule_linear]; linarith) T n₀
  simpa [funext jumpOp_yule_linear] using hd

end YuleWitness

end ProbabilityTheory

end
