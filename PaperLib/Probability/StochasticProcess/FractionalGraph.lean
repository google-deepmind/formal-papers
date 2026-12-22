module

public import PaperLib.Probability.StochasticProcess.EuclideanGraph
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import TauCeti.Topology.MetricSpace.Holder

/-!
# Multidimensional Fractional Brownian Motion and Hausdorff Dimension of Graphs

This module defines `m`-dimensional fractional Brownian motion `IsFractionalBrownianMotionVec` in
`EuclideanSpace ℝ (Fin m)` and proves Kahane's Hausdorff dimension formula (extending Orey 1970 for
`m = 1` and Taylor 1953 for Brownian motion `H = 1 / 2`) for the Euclidean graph of `m`-dimensional
fractional Brownian motion over any nondegenerate compact interval `[a, b] ⊆ [0, ∞)`:

1. **Multidimensional fractional Brownian motion (`IsFractionalBrownianMotionVec`)**: for `H : ℝ`
   and `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)`, `IsFractionalBrownianMotionVec H X P` asserts that
   `P` is a probability measure, each coordinate `fun t ω ↦ X t ω i` is a real-valued fractional
   Brownian motion (`IsFractionalBrownianMotion H · P`), and the coordinate sample-path maps
   `fun ω t ↦ X t ω i` (`i : Fin m`) are mutually independent under `P` (`iIndepFun`). Includes
   canonical product-path-space existence for `0 < H ≤ 1`, joint product-Gaussian increment laws,
   indistinguishability closure, joint measurability via `C(ℝ≥0, EuclideanSpace ℝ (Fin m))`
   modifications, and simultaneous almost-sure local `γ`-Hölder regularity across all `0 < γ < H`.
2. **Isotropic Gaussian Riesz kernel estimates**: recursive coordinate peeling on
   `Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)` establishing both the supercritical bound
   `≤ C_{m,s} b^{-m} A^{m - s}` for `m < s` and the subcritical bound `≤ C'_{m,s} b^{-s}` for
   `0 < s < m` with `s ∉ ℕ`.
3. **Kahane's Hausdorff dimension theorem for fractional Brownian graphs**: for `0 < H ≤ 1`,
   `m : ℕ`, and `0 ≤ a < b`,
   `dimH (euclideanGraphSet (fun t ↦ X t.toNNReal ω) (Set.Icc a b)) =
     ENNReal.ofReal (min (1 / H) (m + 1 - m * H))` `P`-almost surely, together with regime
   specializations (`m * H ≤ 1` vs `1 ≤ m * H`), Orey's `1`-dimensional theorem (`2 - H`), standard
   Brownian specializations (`3 / 2` for `m = 1`, `2` for `2 ≤ m`), and a diagonal-dependence
   sharpness witness proving that coordinate independence is indispensable for `2 ≤ m` and
   `0 < H < 1`.

## Main declarations

* `ProbabilityTheory.IsFractionalBrownianMotionVec`,
  `ProbabilityTheory.isFractionalBrownianMotionVec_iff`,
  `ProbabilityTheory.IsFractionalBrownianMotionVec.congr_indistinguishable`,
  `ProbabilityTheory.IsFractionalBrownianMotionVec.hasLaw_sub_pi`,
  `ProbabilityTheory.IsFractionalBrownianMotionVec.ae_memHolderOn_Icc`,
  `ProbabilityTheory.IsFractionalBrownianMotion.isFractionalBrownianMotionVec_fin_one`,
  `ProbabilityTheory.exists_continuous_isFractionalBrownianMotionVec`.
* `ProbabilityTheory.lintegral_pi_stdGaussian_rpow_le_of_nat_lt`,
  `ProbabilityTheory.lintegral_pi_stdGaussian_rpow_le_of_lt_nat`.
* `ProbabilityTheory.IsFractionalBrownianMotionVec.dimH_euclideanGraphSet_le_ae`,
  `ProbabilityTheory.IsFractionalBrownianMotionVec.ofReal_le_dimH_euclideanGraphSet_ae`,
  `ProbabilityTheory.IsFractionalBrownianMotionVec.dimH_euclideanGraphSet_ae`,
  `ProbabilityTheory.IsFractionalBrownianMotionVec.dimH_euclideanGraphSet_ae_of_mul_le_one`,
  `ProbabilityTheory.IsFractionalBrownianMotionVec.dimH_euclideanGraphSet_ae_of_one_le_mul`,
  `ProbabilityTheory.IsFractionalBrownianMotion.dimH_euclideanGraphSet_ae`,
  `ProbabilityTheory.dimH_euclideanGraphSet_brownian_fin_one_ae`,
  `ProbabilityTheory.dimH_euclideanGraphSet_brownian_ae_of_two_le`.
* `ProbabilityTheory.not_isFractionalBrownianMotionVec_zero`,
  `ProbabilityTheory.dimH_euclideanGraphSet_diag_fbm_ae`,
  `ProbabilityTheory.not_isFractionalBrownianMotionVec_diag`.

## References

* Benjamin B. Bruce, Malabika Pramanik, *Two-point patterns determined by curves*,
  arXiv:2304.02882 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### 1. Multidimensional Fractional Brownian Motion and Sample-Path Regularity -/

section MultidimensionalFbm

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- An `EuclideanSpace ℝ (Fin m)`-valued stochastic process
`X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)` is an **`m`-dimensional fractional Brownian motion** with
Hurst parameter `H : ℝ` under `P` if `P` is a probability measure, each coordinate process
`fun t ω ↦ X t ω i` is a real-valued fractional Brownian motion
(`IsFractionalBrownianMotion H · P`), and the coordinate sample-path maps `fun ω t ↦ X t ω i`
(`i : Fin m`) are mutually independent under `P`. -/
structure IsFractionalBrownianMotionVec (H : ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (P : Measure Ω := by volume_tac) : Prop where
  /-- Underlying probability measure structure (necessary when `m = 0`). -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Each coordinate `i : Fin m` is a `1`-dimensional fractional Brownian motion with Hurst
  parameter `H`. -/
  coord (i : Fin m) : IsFractionalBrownianMotion H (fun t ω ↦ X t ω i) P
  /-- Mutual independence of the coordinate sample-path maps `ω ↦ (t ↦ X t ω i)`. -/
  iIndepFun_coord : iIndepFun (fun (i : Fin m) ω (t : ℝ≥0) ↦ X t ω i) P

/-- Propositional characterization of `ProbabilityTheory.IsFractionalBrownianMotionVec`. -/
@[simp, grind =]
theorem isFractionalBrownianMotionVec_iff {H : ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {P : Measure Ω} :
    IsFractionalBrownianMotionVec H X P ↔
      IsProbabilityMeasure P ∧
        (∀ i : Fin m, IsFractionalBrownianMotion H (fun t ω ↦ X t ω i) P) ∧
        iIndepFun (fun (i : Fin m) ω (t : ℝ≥0) ↦ X t ω i) P :=
  ⟨fun h ↦ ⟨h.isProbabilityMeasure, h.coord, h.iIndepFun_coord⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

namespace IsFractionalBrownianMotionVec

variable {H : ℝ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {P : Measure Ω}

/-- `P`-almost-sure sample-path continuity of an `m`-dimensional fractional Brownian motion. -/
theorem ae_continuous (hX : IsFractionalBrownianMotionVec H X P) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X t ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin m, Continuous (fun t : ℝ≥0 ↦ X t ω i) :=
    ae_all_iff.mpr fun i ↦ (hX.coord i).ae_continuous
  refine hall.mono fun ω hω ↦ ?_
  have heq : (fun t : ℝ≥0 ↦ X t ω) = fun t ↦ WithLp.toLp 2 (fun i : Fin m ↦ X t ω i) := by
    ext t i; rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi hω)

/-- Pointwise `AEMeasurable` property of `X t` under `IsFractionalBrownianMotionVec`. -/
theorem aemeasurable (hX : IsFractionalBrownianMotionVec H X P) (t : ℝ≥0) :
    AEMeasurable (X t) P := by
  have heq : X t = fun ω ↦ WithLp.toLp 2 (fun i : Fin m ↦ X t ω i) := by ext ω i; rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp_aemeasurable
    (AEMeasurable.of_eval fun i ↦ (hX.coord i).aemeasurable t)

/-- `IsFractionalBrownianMotionVec` is invariant under `P`-indistinguishable processes. -/
theorem congr_indistinguishable (hX : IsFractionalBrownianMotionVec H X P)
    (hind : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = Y t ω) :
    IsFractionalBrownianMotionVec H Y P := by
  refine ⟨hX.isProbabilityMeasure, fun i ↦ ?_, ?_⟩
  · have hmod_i : IsModification P (fun t ω ↦ X t ω i) (fun t ω ↦ Y t ω i) :=
      isModification_iff.mpr fun t ↦ hind.mono fun ω hω ↦ congrArg (fun v ↦ v i) (hω t)
    exact (hX.coord i).congr hmod_i ((hX.coord i).ae_continuous.mp
      (hind.mono fun ω hω hcont ↦ by
        simpa [funext fun t ↦ congrArg (fun v ↦ v i) (hω t)] using hcont))
  · refine hX.iIndepFun_coord.congr fun i ↦ ?_
    filter_upwards [hind] with ω hω
    ext t
    exact congrArg (fun v ↦ v i) (hω t)

/-- Mutual independence of the coordinate increments `ω ↦ X t ω i - X s ω i` across `i : Fin m`. -/
theorem iIndepFun_sub (hX : IsFractionalBrownianMotionVec H X P) (s t : ℝ≥0) :
    iIndepFun (fun (i : Fin m) ω ↦ X t ω i - X s ω i) P :=
  hX.iIndepFun_coord.comp (fun _ (f : ℝ≥0 → ℝ) ↦ f t - f s)
    (fun _ ↦ (measurable_pi_apply t).sub (measurable_pi_apply s))

/-- Joint product-Gaussian increment law of an `m`-dimensional fractional Brownian motion for
`H ≠ 0`: `(X t - X s).ofLp` has law
`Measure.pi (fun _ : Fin m ↦ gaussianReal 0 (|t - s| ^ (2 * H)).toNNReal)`. -/
theorem hasLaw_sub_pi (hX : IsFractionalBrownianMotionVec H X P) (hH : H ≠ 0) (s t : ℝ≥0) :
    HasLaw (fun ω (i : Fin m) ↦ X t ω i - X s ω i)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 ((|(t : ℝ) - (s : ℝ)| ^ (2 * H)).toNNReal)) P :=
  have := hX.isProbabilityMeasure
  (hX.iIndepFun_sub s t).hasLaw_pi fun i ↦ (hX.coord i).hasLaw_sub hH s t

/-- Existence of a `P`-indistinguishable modification `X₀` of `X` whose sample paths are everywhere
continuous on `ℝ≥0` and such that `(t, ω) ↦ X₀ t ω` is strictly Borel measurable on `ℝ≥0 × Ω`. -/
theorem exists_measurable_continuous_modification (hX : IsFractionalBrownianMotionVec H X P) :
    ∃ X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m),
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = X₀ t ω) ∧
      (∀ ω, Continuous (X₀ · ω)) ∧
      Measurable (Function.uncurry X₀) := by
  classical
  let Xc : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) :=
    fun t ω ↦ if Continuous (X · ω) then X t ω else 0
  have hXc_cont (ω : Ω) : Continuous (Xc · ω) := by
    by_cases h : Continuous (X · ω)
    · simp [Xc, h]
    · simp only [Xc, h, ↓reduceIte]
      exact continuous_const
  have hXc_ind : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = Xc t ω :=
    hX.ae_continuous.mono fun ω hω t ↦ by simp [Xc, hω]
  have hXc_ae (t : ℝ≥0) : AEMeasurable (Xc t) P :=
    (hX.aemeasurable t).congr (hXc_ind.mono fun ω hω ↦ hω t)
  let Φ : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin m)) := fun ω ↦ ⟨fun t ↦ Xc t ω, hXc_cont ω⟩
  have hΦ : AEMeasurable Φ P :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ hXc_ae t
  let Φ₀ : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin m)) := hΦ.mk Φ
  have hΦ₀_meas : Measurable Φ₀ := hΦ.measurable_mk
  refine ⟨fun t ω ↦ Φ₀ ω t, ?_, fun ω ↦ (Φ₀ ω).continuous, ?_⟩
  · filter_upwards [hXc_ind, hΦ.ae_eq_mk] with ω hω₁ hω₂ t
    rw [hω₁ t]
    exact DFunLike.congr_fun hω₂ t
  · have heq : Function.uncurry (fun t ω ↦ Φ₀ ω t) =
        (fun q : C(ℝ≥0, EuclideanSpace ℝ (Fin m)) × ℝ≥0 ↦ q.1 q.2) ∘
          fun p : ℝ≥0 × Ω ↦ (Φ₀ p.2, p.1) := by ext ⟨t, ω⟩; rfl
    rw [heq]
    exact continuous_eval.measurable.comp ((hΦ₀_meas.comp measurable_snd).prodMk measurable_fst)

end IsFractionalBrownianMotionVec

/-- Almost-sure simultaneous local `γ`-Hölder regularity for any real-valued fractional Brownian
motion `Y` with Hurst parameter `0 < H`. -/
theorem IsFractionalBrownianMotion.ae_memHolderOn_Icc {H : ℝ} {Y : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hY : IsFractionalBrownianMotion H Y P) (hH0 : 0 < H) :
    ∀ᵐ ω ∂P, ∀ (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H → ∀ T : ℝ≥0,
      MemHolderOn γ (Y · ω) (Icc 0 T) := by
  have := hY.isProbabilityMeasure
  let Y₀ : ℝ≥0 → Ω → ℝ := fun t ↦ (hY.aemeasurable t).mk (Y t)
  have hmod₀ : IsModification P Y Y₀ := fun t ↦ (hY.aemeasurable t).ae_eq_mk
  have hkolm {p : ℝ} (hp : 0 < p) :
      IsAEKolmogorovProcess Y P p (p * H) (stdGaussianAbsMoment p).toNNReal := by
    refine ⟨Y₀, IsKolmogorovProcess.mk_of_secondCountableTopology
      (fun t ↦ (hY.aemeasurable t).measurable_mk) (fun s t ↦ ?_) hp (mul_pos hp hH0), hmod₀⟩
    set v : ℝ≥0 := (|(t : ℝ) - (s : ℝ)| ^ (2 * H)).toNNReal
    have hlaw₀ : HasLaw (fun ω ↦ Y₀ t ω - Y₀ s ω) (gaussianReal 0 v) P :=
      (hY.hasLaw_sub hH0.ne' s t).congr
        (((hmod₀ t).and (hmod₀ s)).mono fun ω ⟨ht, hs⟩ ↦ by simp [ht, hs])
    have hv_coe : (v : ℝ) = dist s t ^ (2 * H) := by
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _), NNReal.dist_eq, abs_sub_comm]
    have hint_real : ∫ ω, |Y₀ t ω - Y₀ s ω| ^ p ∂P =
        stdGaussianAbsMoment p * dist s t ^ (p * H) := by
      have hcomp : ∫ ω, |Y₀ t ω - Y₀ s ω| ^ p ∂P = ∫ z, |z| ^ p ∂gaussianReal 0 v :=
        hlaw₀.integral_comp (f := fun z : ℝ ↦ |z| ^ p) (by fun_prop)
      rw [hcomp]
      by_cases hv : v = 0
      · have hr0 : dist s t ^ (2 * H) = 0 := by rw [← hv_coe, hv, NNReal.coe_zero]
        have hd0 : dist s t = 0 := (Real.rpow_eq_zero dist_nonneg (by positivity)).mp hr0
        rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hp.ne',
          hd0, Real.zero_rpow (by positivity), mul_zero]
      · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
          rw [gaussianReal_map_const_mul]; congr 1
          · ring
          · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
        rw [hmap, integral_map (by fun_prop) (by fun_prop)]
        have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ p) =
            fun x : ℝ ↦ dist s t ^ (p * H) * |x| ^ p := funext fun x ↦ by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
            (abs_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg v), hv_coe,
            ← Real.rpow_mul dist_nonneg, show 2 * H * (1 / 2 * p) = p * H by ring]
        rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, mul_comm]
    have hg := hlaw₀.map_eq ▸ integrable_abs_rpow_gaussianReal v hp.le
    have hint_Y₀ : Integrable (fun ω ↦ |Y₀ t ω - Y₀ s ω| ^ p) P :=
      (integrable_map_measure hg.aestronglyMeasurable hlaw₀.aemeasurable).mp hg
    have hlint := ofReal_integral_eq_lintegral_ofReal hint_Y₀
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    refine le_of_eq ?_
    calc ∫⁻ ω, edist (Y₀ s ω) (Y₀ t ω) ^ p ∂P
        = ∫⁻ ω, ENNReal.ofReal (|Y₀ t ω - Y₀ s ω| ^ p) ∂P := lintegral_congr fun ω ↦ by
            rw [edist_dist, Real.dist_eq, abs_sub_comm,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
      _ = ENNReal.ofReal (∫ ω, |Y₀ t ω - Y₀ s ω| ^ p ∂P) := hlint.symm
      _ = ((stdGaussianAbsMoment p).toNNReal : ℝ≥0∞) * edist s t ^ (p * H) := by
            rw [hint_real, ENNReal.ofReal_mul (stdGaussianAbsMoment_nonneg p),
              ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← edist_dist]; rfl
  have hseq (k : ℕ) : ∀ᵐ ω ∂P, ∀ (γ : ℝ≥0),
      0 < (γ : ℝ) → (γ : ℝ) < H - H / ((k : ℝ) + 2) → ∀ T : ℝ≥0,
      MemHolderOn γ (Y · ω) (Icc 0 T) := by
    have hpk : 0 < ((k : ℝ) + 2) / H := div_pos (by positivity) hH0
    have hqk : 1 < ((k : ℝ) + 2) / H * H := by rw [div_mul_cancel₀ _ hH0.ne']; linarith
    obtain ⟨Yk, hYk_mod, hYk_cont, hYk_hold, _, _⟩ :=
      (hkolm hpk).exists_locallyHolder_modification_nnreal hqk
    have hind := hYk_mod.indistinguishable_of_continuous hY.ae_continuous (.of_forall hYk_cont)
    refine hind.mono fun ω hω γ hγ₀ hγ T ↦ ?_
    rw [show (Y · ω) = (Yk · ω) by ext t; exact hω t]
    refine hYk_hold ω γ hγ₀ ?_ T
    have hthresh : (((k : ℝ) + 2) / H * H - 1) / (((k : ℝ) + 2) / H) = H - H / ((k : ℝ) + 2) := by
      field_simp [hH0.ne', (by positivity : (0 : ℝ) < (k : ℝ) + 2).ne']
    rwa [hthresh]
  filter_upwards [ae_all_iff.mpr hseq] with ω hω γ hγ₀ hγ T
  have hgap : 0 < H - (γ : ℝ) := sub_pos.mpr hγ
  obtain ⟨k, hk⟩ := exists_nat_gt (H / (H - (γ : ℝ)))
  have hdiv_lt : H / ((k : ℝ) + 2) < H - (γ : ℝ) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    have hk1 : H < (k : ℝ) * (H - (γ : ℝ)) := (div_lt_iff₀ hgap).mp hk
    nlinarith
  exact hω k γ hγ₀ (by linarith) T

/-- Almost-sure simultaneous local `γ`-Hölder regularity for any `m`-dimensional fractional Brownian
motion `X` with Hurst parameter `0 < H`. -/
theorem IsFractionalBrownianMotionVec.ae_memHolderOn_Icc {H : ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {P : Measure Ω}
    (hX : IsFractionalBrownianMotionVec H X P) (hH0 : 0 < H) :
    ∀ᵐ ω ∂P, ∀ (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H → ∀ T : ℝ≥0,
      MemHolderOn γ (X · ω) (Icc 0 T) := by
  have hall : ∀ᵐ ω ∂P, ∀ (i : Fin m) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H → ∀ T : ℝ≥0,
      MemHolderOn γ (fun t ↦ X t ω i) (Icc 0 T) :=
    ae_all_iff.mpr fun i ↦ (hX.coord i).ae_memHolderOn_Icc hH0
  refine hall.mono fun ω hω γ hγ₀ hγ T ↦ ?_
  have hchoose (i : Fin m) := hω i γ hγ₀ hγ T
  choose C hC using hchoose
  refine ⟨(Real.sqrt (m : ℝ)).toNNReal * ∑ i : Fin m, C i,
    HolderOnWith.of_dist_le fun t ht s hs ↦ ?_⟩
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _), NNReal.coe_sum]
  have hcoord (i : Fin m) : |X t ω i - X s ω i| ≤ (C i : ℝ) * dist t s ^ (γ : ℝ) := by
    simpa [Real.dist_eq] using (hC i).dist_le ht hs
  have hsq : dist (X t ω) (X s ω) ^ 2 ≤
      (Real.sqrt (m : ℝ) * (∑ i : Fin m, (C i : ℝ)) * dist t s ^ (γ : ℝ)) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    calc ∑ i : Fin m, |X t ω i - X s ω i| ^ 2
        ≤ ∑ i : Fin m, ((C i : ℝ) * dist t s ^ (γ : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ ≤ (m : ℝ) * ((∑ i : Fin m, (C i : ℝ)) * dist t s ^ (γ : ℝ)) ^ 2 := by
          have hle_sum (i : Fin m) : (C i : ℝ) ≤ ∑ j : Fin m, (C j : ℝ) :=
            Finset.single_le_sum (fun j _ ↦ (C j).coe_nonneg) (Finset.mem_univ i)
          calc ∑ i : Fin m, ((C i : ℝ) * dist t s ^ (γ : ℝ)) ^ 2
              ≤ ∑ _ : Fin m, ((∑ j : Fin m, (C j : ℝ)) * dist t s ^ (γ : ℝ)) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (by positivity)
                  (mul_le_mul_of_nonneg_right (hle_sum i) (Real.rpow_nonneg dist_nonneg _)) 2
            _ = (m : ℝ) * ((∑ j : Fin m, (C j : ℝ)) * dist t s ^ (γ : ℝ)) ^ 2 := by simp
      _ = (Real.sqrt (m : ℝ) * (∑ i : Fin m, (C i : ℝ)) * dist t s ^ (γ : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), mul_assoc]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at hsqrt

/-- Any `1`-dimensional fractional Brownian motion lifts canonically to an
`IsFractionalBrownianMotionVec H · P` in `EuclideanSpace ℝ (Fin 1)`. -/
theorem IsFractionalBrownianMotion.isFractionalBrownianMotionVec_fin_one {H : ℝ}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsFractionalBrownianMotion H B P) :
    IsFractionalBrownianMotionVec H (fun t ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ B t ω)) P := by
  have := hB.isProbabilityMeasure
  refine ⟨hB.isProbabilityMeasure, fun _ ↦ hB, ?_⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i, hi⟩
  · simp
  · have hS : S = {i} := by
      ext j; simp [Subsingleton.elim j i, hi]
    subst hS
    simp

/-- **Canonical existence of `m`-dimensional fractional Brownian motion**: for every `m : ℕ` and
`0 < H ≤ 1`, the canonical product path space `Fin m → (ℝ≥0 → ℝ)` carries a probability measure `P`
and an everywhere-continuous `m`-dimensional fractional Brownian motion with Hurst parameter `H`. -/
theorem exists_continuous_isFractionalBrownianMotionVec (m : ℕ) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1) :
    ∃ (P : Measure (Fin m → ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (X : ℝ≥0 → (Fin m → ℝ≥0 → ℝ) → EuclideanSpace ℝ (Fin m)),
      IsFractionalBrownianMotionVec H X P ∧ (∀ ω, Continuous (X · ω)) := by
  obtain ⟨P₁, hP₁_prob, X₁, hX₁_fbm, hX₁_cont, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion hH0 hH1
  let Φ : (ℝ≥0 → ℝ) → C(ℝ≥0, ℝ) := fun u ↦ ⟨fun t ↦ X₁ t u, hX₁_cont u⟩
  have hΦ : AEMeasurable Φ P₁ :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ hX₁_fbm.aemeasurable t
  let Φ₀ : (ℝ≥0 → ℝ) → C(ℝ≥0, ℝ) := hΦ.mk Φ
  have hΦ₀_meas : Measurable Φ₀ := hΦ.measurable_mk
  let Y₁ : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t u ↦ Φ₀ u t
  have hY₁_meas_t (t : ℝ≥0) : Measurable (Y₁ t) := by
    have heq : Y₁ t = (fun q : C(ℝ≥0, ℝ) × ℝ≥0 ↦ q.1 q.2) ∘ fun u ↦ (Φ₀ u, t) := by
      ext u; rfl
    rw [heq]
    exact continuous_eval.measurable.comp (hΦ₀_meas.prodMk measurable_const)
  have hY₁_path_meas : Measurable (fun (u : ℝ≥0 → ℝ) (t : ℝ≥0) ↦ Y₁ t u) :=
    Measurable.of_eval hY₁_meas_t
  have hY₁_mod : IsModification P₁ X₁ Y₁ := fun t ↦
    hΦ.ae_eq_mk.mono fun u hu ↦ DFunLike.congr_fun hu t
  have hY₁_fbm : IsFractionalBrownianMotion H Y₁ P₁ :=
    hX₁_fbm.congr hY₁_mod (.of_forall fun u ↦ (Φ₀ u).continuous)
  let P : Measure (Fin m → ℝ≥0 → ℝ) := Measure.pi fun _ : Fin m ↦ P₁
  let X : ℝ≥0 → (Fin m → ℝ≥0 → ℝ) → EuclideanSpace ℝ (Fin m) :=
    fun t ω ↦ WithLp.toLp 2 (fun i : Fin m ↦ Y₁ t (ω i))
  have hproj (i : Fin m) : MeasurePreserving (Function.eval i) P P₁ :=
    measurePreserving_eval (fun _ : Fin m ↦ P₁) i
  have hcoord (i : Fin m) : IsFractionalBrownianMotion H (fun t ω ↦ X t ω i) P :=
    { isGaussianProcess := ⟨fun I ↦ by
        have hI := hY₁_fbm.isGaussianProcess.hasGaussianLaw I
        have hmap_eq : P.map (fun ω ↦ I.restrict (Y₁ · (ω i))) =
            P₁.map (fun u ↦ I.restrict (Y₁ · u)) := by
          have h1 := Measure.map_map
            (g := fun u : ℝ≥0 → ℝ ↦ I.restrict (Y₁ · u))
            (f := Function.eval i) (μ := P)
            (Measurable.of_eval fun t : I ↦ hY₁_meas_t t.val) (measurable_pi_apply i)
          rw [(hproj i).map_eq] at h1
          exact h1.symm
        exact {
          aemeasurable := (Measurable.of_eval fun t : I ↦
            (hY₁_meas_t t.val).comp (measurable_pi_apply i)).aemeasurable
          isGaussian_map := hmap_eq ▸ hI.isGaussian_map }⟩
      integral_eval := fun t ↦ by
        have h1 : ∫ ω, Y₁ t (ω i) ∂P = ∫ u, Y₁ t u ∂(P.map (Function.eval i)) :=
          (integral_map (measurable_pi_apply i).aemeasurable
            (by rw [(hproj i).map_eq]; exact (hY₁_meas_t t).aestronglyMeasurable)).symm
        rw [h1, (hproj i).map_eq]
        exact hY₁_fbm.integral_eval t
      covariance_eval := fun s t ↦ by
        have hcov := covariance_map_fun (μ := P) (Z := Function.eval i) (X := Y₁ s) (Y := Y₁ t)
          (by rw [(hproj i).map_eq]; exact (hY₁_meas_t s).aestronglyMeasurable)
          (by rw [(hproj i).map_eq]; exact (hY₁_meas_t t).aestronglyMeasurable)
          (measurable_pi_apply i).aemeasurable
        rw [(hproj i).map_eq] at hcov
        exact hcov.symm.trans (hY₁_fbm.covariance_eval s t)
      ae_continuous := .of_forall fun ω ↦ (Φ₀ (ω i)).continuous }
  have hindep_eval : iIndepFun (fun (i : Fin m) (ω : Fin m → ℝ≥0 → ℝ) ↦ ω i) P :=
    (iIndepFun_iff_hasLaw_pi_pi (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (hproj i).map_eq⟩)).mpr ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hindep_X : iIndepFun (fun (i : Fin m) ω (t : ℝ≥0) ↦ X t ω i) P :=
    hindep_eval.comp (fun _ u t ↦ Y₁ t u) (fun _ ↦ hY₁_path_meas)
  refine ⟨P, inferInstance, X, ⟨inferInstance, hcoord, hindep_X⟩, fun ω ↦ ?_⟩
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
    (continuous_pi fun i ↦ (Φ₀ (ω i)).continuous)

end MultidimensionalFbm

/-! ### 2. Isotropic Gaussian Riesz Kernel Estimates via Coordinate Peeling -/

section GaussianRieszPeeling

private lemma gaussianPDF_zero_one_le_one (x : ℝ) : gaussianPDF 0 1 x ≤ 1 := by
  rw [gaussianPDF, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hsqrt : 1 ≤ Real.sqrt (2 * π) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hinv : (Real.sqrt (2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) zero_le_two)
  calc (Real.sqrt (2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)
      ≤ 1 * 1 := mul_le_mul hinv hexp (Real.exp_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma lintegral_stdGaussian_le_volume {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(gaussianReal 0 1) ≤ ∫⁻ x, g x ∂volume := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1) hg]
  exact lintegral_mono fun x ↦ mul_le_of_le_one_left' (gaussianPDF_zero_one_le_one x)

private lemma continuous_sum_abs_fin {n : ℕ} :
    Continuous (fun z : Fin n → ℝ ↦ ∑ i : Fin n, |z i|) := by
  induction n with
  | zero => simp [continuous_const]
  | succ k ih =>
    have heq : (fun z : Fin (k + 1) → ℝ ↦ ∑ i : Fin (k + 1), |z i|) =
        fun z ↦ |z 0| + ∑ j : Fin k, |z j.succ| := funext fun z ↦ Fin.sum_univ_succ _
    rw [heq]
    exact (continuous_abs.comp (continuous_apply 0)).add
      (ih.comp (continuous_pi fun j ↦ continuous_apply j.succ))

private lemma measurable_ofReal_add_sum_abs_rpow (n : ℕ) {A b : ℝ} (hA : 0 < A) (hb : 0 ≤ b)
    (q : ℝ) :
    Measurable (fun z : Fin n → ℝ ↦ ENNReal.ofReal ((A + b * ∑ i : Fin n, |z i|) ^ q)) := by
  refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
  refine Continuous.rpow_const ?_ fun z ↦ Or.inl ?_
  · exact continuous_const.add (continuous_const.mul continuous_sum_abs_fin)
  · have : 0 ≤ b * ∑ i : Fin n, |z i| :=
      mul_nonneg hb (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    linarith

private lemma lintegral_stdGaussian_rpow_le_of_one_lt {α A b : ℝ}
    (hα : 1 < α) (hA : 0 < A) (hb : 0 < b) :
    ∫⁻ x : ℝ, ENNReal.ofReal ((A + b * |x|) ^ (-α)) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (2 / (α - 1) * b⁻¹ * A ^ (1 - α)) := by
  let f : ℝ → ℝ := fun x ↦ (A + b * |x|) ^ (-α)
  have hf_cont : Continuous f := by
    refine Continuous.rpow_const ?_ fun x ↦ Or.inl ?_
    · exact continuous_const.add (continuous_const.mul continuous_abs)
    · have : 0 ≤ b * |x| := mul_nonneg hb.le (abs_nonneg x)
      linarith
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp hf_cont.measurable
  refine (lintegral_stdGaussian_le_volume hg_meas).trans ?_
  let gn : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator g
  have hgn_meas (n : ℕ) : Measurable (gn n) := hg_meas.indicator measurableSet_Icc
  have hgn_mono : Monotone gn := fun m n hmn x ↦ by
    refine indicator_le_indicator_of_subset (Icc_subset_Icc ?_ ?_) (fun _ ↦ bot_le) x
    · have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    · have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
  have hgn_sup (x : ℝ) : (⨆ n : ℕ, gn n x) = g x := by
    refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ x) ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have hx_mem : x ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      rw [abs_lt] at hn
      exact ⟨by linarith, by linarith⟩
    calc g x = gn n x := (indicator_of_mem hx_mem g).symm
      _ ≤ ⨆ k : ℕ, gn k x := le_iSup (fun k ↦ gn k x) n
  simp_rw [← hgn_sup]
  rw [lintegral_iSup hgn_meas hgn_mono]
  refine iSup_le fun n ↦ ?_
  set R : ℝ := (n : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  rw [lintegral_indicator measurableSet_Icc]
  have hf_int_Icc : IntegrableOn f (Icc (-R) R) volume := hf_cont.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int_Icc
    (.of_forall fun x ↦ Real.rpow_nonneg (by positivity) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hsplit : (∫ x in (-R)..R, f x) = (∫ x in (-R)..0, f x) + ∫ x in (0 : ℝ)..R, f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-R) 0) (hf_cont.intervalIntegrable 0 R)).symm
  have heven : (∫ x in (-R)..0, f x) = ∫ x in (0 : ℝ)..R, f x := by
    have hcomp := intervalIntegral.integral_comp_neg f (a := 0) (b := R)
    simpa [f, abs_neg] using hcomp.symm
  have hpos_eq : (∫ x in (0 : ℝ)..R, f x) = ∫ x in (0 : ℝ)..R, (A + b * x) ^ (-α) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hR_pos.le] at hx
    simp [f, abs_of_nonneg hx.1]
  let F : ℝ → ℝ := fun x ↦ -(A + b * x) ^ (1 - α) / ((α - 1) * b)
  have hF_deriv : ∀ x ∈ uIcc (0 : ℝ) R, HasDerivAt F ((A + b * x) ^ (-α)) x := by
    intro x hx
    rw [uIcc_of_le hR_pos.le] at hx
    have hAb_pos : 0 < A + b * x := add_pos_of_pos_of_nonneg hA (mul_nonneg hb.le hx.1)
    have hd1 : HasDerivAt (fun y : ℝ ↦ A + b * y) b x := by
      simpa using ((hasDerivAt_id x).const_mul b).const_add A
    refine (((hd1.rpow_const (p := 1 - α) (Or.inl hAb_pos.ne')).neg).div_const
      ((α - 1) * b)).congr_deriv ?_
    rw [show 1 - α - 1 = -α by ring]
    have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
    field_simp [hα1, hb.ne']
    ring
  have hftc : (∫ x in (0 : ℝ)..R, (A + b * x) ^ (-α)) = F R - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hR_pos.le]
        exact ContinuousOn.rpow_const
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          fun x hx ↦ Or.inl (add_pos_of_pos_of_nonneg hA (mul_nonneg hb.le hx.1)).ne')
  have hFR_nonpos : F R ≤ 0 := by
    dsimp only [F]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Real.rpow_nonneg (by positivity) _))
      (mul_nonneg (sub_nonneg.mpr hα.le) hb.le)
  have hF0 : -F 0 = (α - 1)⁻¹ * b⁻¹ * A ^ (1 - α) := by
    dsimp only [F]
    rw [mul_zero, add_zero, neg_div, neg_neg]
    have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
    field_simp [hα1, hb.ne']
  calc ∫ x in (-R)..R, f x
      = 2 * (F R - F 0) := by linarith [hsplit, heven, hpos_eq, hftc]
    _ ≤ 2 * (-F 0) := by linarith
    _ = 2 / (α - 1) * b⁻¹ * A ^ (1 - α) := by rw [hF0]; ring

private lemma lintegral_stdGaussian_rpow_le_of_lt_one {α A b : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hA : 0 < A) (hb : 0 < b) :
    ∫⁻ x : ℝ, ENNReal.ofReal ((A + b * |x|) ^ (-α)) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (stdGaussianAbsMoment (-α) * b ^ (-α)) := by
  have hint : Integrable (fun z : ℝ ↦ |z| ^ (-α)) (gaussianReal 0 1) := by
    by_contra hnot
    have h0 : stdGaussianAbsMoment (-α) = 0 := by
      rw [stdGaussianAbsMoment_def]
      exact integral_undef hnot
    exact (stdGaussianAbsMoment_pos (by linarith : -1 < -α)).ne' h0
  have hlint_mom :
      ∫⁻ z : ℝ, ENNReal.ofReal (|z| ^ (-α)) ∂(gaussianReal 0 1) =
        ENNReal.ofReal (stdGaussianAbsMoment (-α)) := by
    rw [stdGaussianAbsMoment_def,
      ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun z ↦ Real.rpow_nonneg (abs_nonneg z) _)]
  have hae_ne : ∀ᵐ x : ℝ ∂(gaussianReal 0 1), x ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    exact ae_iff.mpr (by simp)
  have hae_le : ∀ᵐ x : ℝ ∂(gaussianReal 0 1),
      ENNReal.ofReal ((A + b * |x|) ^ (-α)) ≤
        ENNReal.ofReal (b ^ (-α)) * ENNReal.ofReal (|x| ^ (-α)) := by
    refine hae_ne.mono fun x hx ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _),
      ← Real.mul_rpow hb.le (abs_nonneg x)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbx_pos : 0 < b * |x| := mul_pos hb (abs_pos.mpr hx)
    have hle : b * |x| ≤ A + b * |x| := by linarith
    have hinv := Real.rpow_le_rpow hbx_pos.le hle hα₀.le
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hbx_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hbx_pos α) hinv
  calc ∫⁻ x : ℝ, ENNReal.ofReal ((A + b * |x|) ^ (-α)) ∂(gaussianReal 0 1)
      ≤ ∫⁻ x : ℝ, ENNReal.ofReal (b ^ (-α)) * ENNReal.ofReal (|x| ^ (-α)) ∂(gaussianReal 0 1) :=
        lintegral_mono_ae hae_le
    _ = ENNReal.ofReal (b ^ (-α)) * ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ (-α)) ∂(gaussianReal 0 1) :=
        lintegral_const_mul _ (by fun_prop)
    _ = ENNReal.ofReal (stdGaussianAbsMoment (-α) * b ^ (-α)) := by
        rw [hlint_mom, ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _), mul_comm]

private lemma lintegral_pi_stdGaussian_cons {k : ℕ} {g : (Fin (k + 1) → ℝ) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z : Fin (k + 1) → ℝ, g z ∂(Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal 0 1) =
      ∫⁻ z' : Fin k → ℝ,
        (∫⁻ x₀ : ℝ, g (Fin.cons x₀ z') ∂(gaussianReal 0 1))
        ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) 0).symm
  have he_symm : ∀ p : ℝ × (Fin k → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p ↦ by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
  rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding g]
  have hprod := lintegral_prod_symm (μ := gaussianReal 0 1)
    (ν := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)
    (fun p : ℝ × (Fin k → ℝ) ↦ g (e.symm p))
    (hg.comp e.symm.measurable).aemeasurable
  rw [hprod]
  simp_rw [he_symm]

/-- **Supercritical isotropic Gaussian Riesz kernel estimate (`m < s`)**: for every `m : ℕ` and
`s : ℝ` with `(m : ℝ) < s`, there exists `C : ℝ≥0` such that for all `A > 0` and `b > 0`,
`∫⁻ z, (A + b * ∑ i, |z i|) ^ (-s) ∂(Measure.pi (gaussianReal 0 1)) ≤
  C * b ^ (-m) * A ^ (m - s)`. -/
theorem lintegral_pi_stdGaussian_rpow_le_of_nat_lt (m : ℕ) {s : ℝ} (hs : (m : ℝ) < s) :
    ∃ C : ℝ≥0, ∀ {A b : ℝ}, 0 < A → 0 < b →
      ∫⁻ z : Fin m → ℝ, ENNReal.ofReal ((A + b * ∑ i : Fin m, |z i|) ^ (-s))
          ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (b ^ (-(m : ℝ)) * A ^ ((m : ℝ) - s)) := by
  induction m generalizing s with
  | zero =>
    refine ⟨1, fun {A b} _ _ ↦ ?_⟩
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul, zero_sub,
      Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, ENNReal.coe_one,
      lintegral_const, measure_univ, mul_one]
    exact le_rfl
  | succ k ih =>
    push_cast at hs
    have hs1 : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsk : (k : ℝ) < s - 1 := by linarith
    obtain ⟨Ck, hCk⟩ := ih hsk
    let c₁ : ℝ≥0 := (2 / (s - 1)).toNNReal
    refine ⟨c₁ * Ck, fun {A b} hA hb ↦ ?_⟩
    rw [lintegral_pi_stdGaussian_cons (measurable_ofReal_add_sum_abs_rpow (k + 1) hA hb.le (-s))]
    have hinner_le (z' : Fin k → ℝ) :
        (∫⁻ x₀ : ℝ,
          ENNReal.ofReal ((A + b * ∑ i : Fin (k + 1), |Fin.cons x₀ z' i|) ^ (-s))
          ∂(gaussianReal 0 1)) ≤
          (c₁ : ℝ≥0∞) * ENNReal.ofReal b⁻¹ *
            ENNReal.ofReal ((A + b * ∑ j : Fin k, |z' j|) ^ (-(s - 1))) := by
      set A' : ℝ := A + b * ∑ j : Fin k, |z' j|
      have hA'_pos : 0 < A' :=
        add_pos_of_pos_of_nonneg hA (mul_nonneg hb.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      have hsum_eq (x₀ : ℝ) : A + b * ∑ i : Fin (k + 1), |Fin.cons x₀ z' i| = A' + b * |x₀| := by
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; dsimp only [A']; ring
      simp_rw [hsum_eq]
      refine (lintegral_stdGaussian_rpow_le_of_one_lt hs1 hA'_pos hb).trans ?_
      have hc₁_coe : (c₁ : ℝ) = 2 / (s - 1) :=
        Real.coe_toNNReal _ (div_nonneg zero_le_two (sub_nonneg.mpr hs1.le))
      rw [show 1 - s = -(s - 1) by ring,
        ENNReal.ofReal_mul (mul_nonneg (div_nonneg zero_le_two (sub_nonneg.mpr hs1.le))
          (inv_nonneg.mpr hb.le)),
        ENNReal.ofReal_mul (div_nonneg zero_le_two (sub_nonneg.mpr hs1.le)),
        ← hc₁_coe, ENNReal.ofReal_coe_nnreal]
    calc ∫⁻ z' : Fin k → ℝ,
          (∫⁻ x₀ : ℝ, ENNReal.ofReal ((A + b * ∑ i : Fin (k + 1), |Fin.cons x₀ z' i|) ^ (-s))
            ∂(gaussianReal 0 1)) ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)
        ≤ ∫⁻ z' : Fin k → ℝ,
            ((c₁ : ℝ≥0∞) * ENNReal.ofReal b⁻¹) *
              ENNReal.ofReal ((A + b * ∑ j : Fin k, |z' j|) ^ (-(s - 1)))
            ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) :=
          lintegral_mono hinner_le
      _ = ((c₁ : ℝ≥0∞) * ENNReal.ofReal b⁻¹) *
            ∫⁻ z' : Fin k → ℝ, ENNReal.ofReal ((A + b * ∑ j : Fin k, |z' j|) ^ (-(s - 1)))
              ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) :=
          lintegral_const_mul _ (measurable_ofReal_add_sum_abs_rpow k hA hb.le (-(s - 1)))
      _ ≤ ((c₁ : ℝ≥0∞) * ENNReal.ofReal b⁻¹) *
            ((Ck : ℝ≥0∞) * ENNReal.ofReal (b ^ (-(k : ℝ)) * A ^ ((k : ℝ) - (s - 1)))) :=
          mul_le_mul_right (hCk hA hb) _
      _ = ((c₁ * Ck : ℝ≥0) : ℝ≥0∞) *
            ENNReal.ofReal (b ^ (-((k + 1 : ℕ) : ℝ)) * A ^ (((k + 1 : ℕ) : ℝ) - s)) := by
          push_cast
          rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le)]
          congr 1
          rw [← Real.rpow_neg_one b, ← mul_assoc, ← Real.rpow_add hb,
            show (-1 : ℝ) + -(k : ℝ) = -((k : ℝ) + 1) by ring,
            show (k : ℝ) - (s - 1) = (k : ℝ) + 1 - s by ring]

/-- **Subcritical isotropic Gaussian Riesz kernel estimate (`0 < s < m`, `s ∉ ℕ`)**: for every
`m : ℕ` and `s : ℝ` with `0 < s`, `s < (m : ℝ)`, and `∀ j : ℕ, s ≠ (j : ℝ)`, there exists
`C : ℝ≥0` such that for all `A > 0` and `b > 0`,
`∫⁻ z, (A + b * ∑ i, |z i|) ^ (-s) ∂(Measure.pi (gaussianReal 0 1)) ≤ C * b ^ (-s)`. -/
theorem lintegral_pi_stdGaussian_rpow_le_of_lt_nat (m : ℕ) {s : ℝ}
    (hs₀ : 0 < s) (hsm : s < (m : ℝ)) (hs_nat : ∀ j : ℕ, s ≠ (j : ℝ)) :
    ∃ C : ℝ≥0, ∀ {A b : ℝ}, 0 < A → 0 < b →
      ∫⁻ z : Fin m → ℝ, ENNReal.ofReal ((A + b * ∑ i : Fin m, |z i|) ^ (-s))
          ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (b ^ (-s)) := by
  induction m generalizing s with
  | zero =>
    simp only [Nat.cast_zero] at hsm
    exact (lt_asymm hs₀ hsm).elim
  | succ k ih =>
    have hs_ne_one : s ≠ 1 := by simpa using hs_nat 1
    rcases lt_trichotomy s 1 with hs_lt_one | rfl | hs_gt_one
    · let c₀ : ℝ≥0 := (stdGaussianAbsMoment (-s)).toNNReal
      refine ⟨c₀, fun {A b} hA hb ↦ ?_⟩
      rw [lintegral_pi_stdGaussian_cons (measurable_ofReal_add_sum_abs_rpow (k + 1) hA hb.le (-s))]
      have hinner_le (z' : Fin k → ℝ) :
          (∫⁻ x₀ : ℝ,
            ENNReal.ofReal ((A + b * ∑ i : Fin (k + 1), |Fin.cons x₀ z' i|) ^ (-s))
            ∂(gaussianReal 0 1)) ≤ (c₀ : ℝ≥0∞) * ENNReal.ofReal (b ^ (-s)) := by
        set A' : ℝ := A + b * ∑ j : Fin k, |z' j|
        have hA'_pos : 0 < A' :=
          add_pos_of_pos_of_nonneg hA (mul_nonneg hb.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        have hsum_eq (x₀ : ℝ) : A + b * ∑ i : Fin (k + 1), |Fin.cons x₀ z' i| = A' + b * |x₀| := by
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; dsimp only [A']; ring
        simp_rw [hsum_eq]
        refine (lintegral_stdGaussian_rpow_le_of_lt_one hs₀ hs_lt_one hA'_pos hb).trans ?_
        rw [ENNReal.ofReal_mul (stdGaussianAbsMoment_nonneg (-s)),
          ← Real.coe_toNNReal _ (stdGaussianAbsMoment_nonneg (-s)), ENNReal.ofReal_coe_nnreal]
      calc ∫⁻ z' : Fin k → ℝ,
            (∫⁻ x₀ : ℝ, ENNReal.ofReal ((A + b * ∑ i : Fin (k + 1), |Fin.cons x₀ z' i|) ^ (-s))
              ∂(gaussianReal 0 1)) ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)
          ≤ ∫⁻ _ : Fin k → ℝ, (c₀ : ℝ≥0∞) * ENNReal.ofReal (b ^ (-s))
              ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) :=
            lintegral_mono hinner_le
        _ = (c₀ : ℝ≥0∞) * ENNReal.ofReal (b ^ (-s)) := by simp
    · exact (hs_ne_one rfl).elim
    · push_cast at hsm
      have hs1_pos : 0 < s - 1 := sub_pos.mpr hs_gt_one
      have hs1_lt : s - 1 < (k : ℝ) := by linarith
      have hs1_nat (j : ℕ) : s - 1 ≠ (j : ℝ) := fun h ↦
        hs_nat (j + 1) (by push_cast; linarith)
      obtain ⟨Ck, hCk⟩ := ih hs1_pos hs1_lt hs1_nat
      let c₁ : ℝ≥0 := (2 / (s - 1)).toNNReal
      refine ⟨c₁ * Ck, fun {A b} hA hb ↦ ?_⟩
      rw [lintegral_pi_stdGaussian_cons (measurable_ofReal_add_sum_abs_rpow (k + 1) hA hb.le (-s))]
      have hinner_le (z' : Fin k → ℝ) :
          (∫⁻ x₀ : ℝ,
            ENNReal.ofReal ((A + b * ∑ i : Fin (k + 1), |Fin.cons x₀ z' i|) ^ (-s))
            ∂(gaussianReal 0 1)) ≤
            (c₁ : ℝ≥0∞) * ENNReal.ofReal b⁻¹ *
              ENNReal.ofReal ((A + b * ∑ j : Fin k, |z' j|) ^ (-(s - 1))) := by
        set A' : ℝ := A + b * ∑ j : Fin k, |z' j|
        have hA'_pos : 0 < A' :=
          add_pos_of_pos_of_nonneg hA (mul_nonneg hb.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        have hsum_eq (x₀ : ℝ) : A + b * ∑ i : Fin (k + 1), |Fin.cons x₀ z' i| = A' + b * |x₀| := by
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; dsimp only [A']; ring
        simp_rw [hsum_eq]
        refine (lintegral_stdGaussian_rpow_le_of_one_lt hs_gt_one hA'_pos hb).trans ?_
        have hc₁_coe : (c₁ : ℝ) = 2 / (s - 1) :=
          Real.coe_toNNReal _ (div_nonneg zero_le_two hs1_pos.le)
        rw [show 1 - s = -(s - 1) by ring,
          ENNReal.ofReal_mul (mul_nonneg (div_nonneg zero_le_two hs1_pos.le)
            (inv_nonneg.mpr hb.le)),
          ENNReal.ofReal_mul (div_nonneg zero_le_two hs1_pos.le),
          ← hc₁_coe, ENNReal.ofReal_coe_nnreal]
      calc ∫⁻ z' : Fin k → ℝ,
            (∫⁻ x₀ : ℝ, ENNReal.ofReal ((A + b * ∑ i : Fin (k + 1), |Fin.cons x₀ z' i|) ^ (-s))
              ∂(gaussianReal 0 1)) ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)
          ≤ ∫⁻ z' : Fin k → ℝ,
              ((c₁ : ℝ≥0∞) * ENNReal.ofReal b⁻¹) *
                ENNReal.ofReal ((A + b * ∑ j : Fin k, |z' j|) ^ (-(s - 1)))
              ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) :=
            lintegral_mono hinner_le
        _ = ((c₁ : ℝ≥0∞) * ENNReal.ofReal b⁻¹) *
              ∫⁻ z' : Fin k → ℝ, ENNReal.ofReal ((A + b * ∑ j : Fin k, |z' j|) ^ (-(s - 1)))
                ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) :=
            lintegral_const_mul _ (measurable_ofReal_add_sum_abs_rpow k hA hb.le (-(s - 1)))
        _ ≤ ((c₁ : ℝ≥0∞) * ENNReal.ofReal b⁻¹) *
              ((Ck : ℝ≥0∞) * ENNReal.ofReal (b ^ (-(s - 1)))) :=
            mul_le_mul_right (hCk hA hb) _
        _ = ((c₁ * Ck : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (b ^ (-s)) := by
            push_cast
            rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le)]
            congr 1
            rw [← Real.rpow_neg_one b, ← Real.rpow_add hb,
              show (-1 : ℝ) + -(s - 1) = -s by ring]

end GaussianRieszPeeling

/-! ### 3. Kahane's Hausdorff Dimension Theorem for Fractional Brownian Graphs -/

section KahaneGraphDimension

private lemma pi_gaussianReal_eq_map_std {m : ℕ} (v : ℝ≥0) :
    (Measure.pi fun _ : Fin m ↦ gaussianReal 0 v) =
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map
        (fun (z : Fin m → ℝ) (i : Fin m) ↦ Real.sqrt (v : ℝ) * z i) := by
  have h1d : gaussianReal 0 v =
      (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt (v : ℝ) * x) := by
    rw [gaussianReal_map_const_mul]; congr 1
    · ring
    · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin m ↦ gaussianReal 0 1)
    (f := fun (_ : Fin m) (x : ℝ) ↦ Real.sqrt (v : ℝ) * x) (fun _ ↦ by fun_prop)
  simpa only [← h1d] using hpi.symm

/-- **Almost-sure upper bound on the Hausdorff dimension of fractional Brownian graphs**: for
`0 < H ≤ 1`, `m : ℕ`, and `0 ≤ a ≤ b`, an `m`-dimensional fractional Brownian motion `X` satisfies
`dimH (euclideanGraphSet (fun t ↦ X t.toNNReal ω) (Set.Icc a b)) ≤
  ENNReal.ofReal (min (1 / H) (m + 1 - m * H))` `P`-almost surely. -/
theorem IsFractionalBrownianMotionVec.dimH_euclideanGraphSet_le_ae {m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {H a b : ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {P : Measure Ω}
    (hX : IsFractionalBrownianMotionVec H X P) (hH0 : 0 < H) (hH1 : H ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ᵐ ω ∂P, dimH (euclideanGraphSet (fun t ↦ X t.toNNReal ω) (Icc a b)) ≤
      ENNReal.ofReal (min (1 / H) ((m : ℝ) + 1 - (m : ℝ) * H)) := by
  filter_upwards [hX.ae_memHolderOn_Icc hH0] with ω hω
  let γseq : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1) / ((n : ℝ) + 2)) * H
  have hγ_pos (n : ℕ) : 0 < γseq n := by dsimp only [γseq]; positivity
  have hγ_lt_H (n : ℕ) : γseq n < H := by
    dsimp only [γseq]
    have hfrac : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  have hle_n (n : ℕ) : dimH (euclideanGraphSet (fun t ↦ X t.toNNReal ω) (Icc a b)) ≤
      ENNReal.ofReal (min (1 / γseq n) ((m : ℝ) + 1 - (m : ℝ) * γseq n)) := by
    let γn : ℝ≥0 := ⟨γseq n, (hγ_pos n).le⟩
    have hγn₀ : 0 < γn := NNReal.coe_pos.mp (hγ_pos n)
    have hγn₁ : (γn : ℝ) ≤ 1 := (hγ_lt_H n).le.trans hH1
    obtain ⟨C, hC⟩ := hω γn (hγ_pos n) (hγ_lt_H n) b.toNNReal
    have hf_hold : HolderOnWith C γn (fun t : ℝ ↦ X t.toNNReal ω) (Icc a b) := by
      refine HolderOnWith.of_dist_le fun t ht s hs ↦ ?_
      have ht' : t.toNNReal ∈ Icc 0 b.toNNReal := ⟨bot_le, Real.toNNReal_mono ht.2⟩
      have hs' : s.toNNReal ∈ Icc 0 b.toNNReal := ⟨bot_le, Real.toNNReal_mono hs.2⟩
      have hdist_eq : dist t.toNNReal s.toNNReal = dist t s := by
        rw [NNReal.dist_eq, Real.dist_eq, Real.coe_toNNReal t (ha.trans ht.1),
          Real.coe_toNNReal s (ha.trans hs.1)]
      simpa [hdist_eq] using hC.dist_le ht' hs'
    exact dimH_euclideanGraphSet_le_of_holderOnWith hab hγn₀ hγn₁ hf_hold
  have hγ_tendsto : Tendsto γseq atTop (𝓝 H) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
          fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 2) := funext fun n ↦ by
        field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 2).ne']
        ring
      rw [heq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simpa only [one_mul] using h1.mul_const H
  have hcont : ContinuousAt
      (fun x : ℝ ↦ ENNReal.ofReal (min (1 / x) ((m : ℝ) + 1 - (m : ℝ) * x))) H := by
    refine ENNReal.continuous_ofReal.continuousAt.comp ?_
    exact (continuousAt_const.div continuousAt_id hH0.ne').min
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
  exact ge_of_tendsto' (hcont.tendsto.comp hγ_tendsto) hle_n

private lemma exists_non_nat_in_Ioo {u v : ℝ} (huv : u < v) :
    ∃ s : ℝ, u < s ∧ s < v ∧ ∀ j : ℕ, s ≠ (j : ℝ) := by
  set v' : ℝ := min v (u + 1 / 2)
  have huv' : u < v' := lt_min huv (by linarith)
  have hv'_le : v' ≤ v := min_le_left _ _
  have hlen : v' - u ≤ 1 / 2 := by
    have : v' ≤ u + 1 / 2 := min_le_right _ _
    linarith
  let m₁ : ℝ := (u + v') / 2
  let m₂ : ℝ := (m₁ + v') / 2
  by_cases hm₁ : ∀ j : ℕ, m₁ ≠ (j : ℝ)
  · exact ⟨m₁, by dsimp [m₁]; linarith, by dsimp [m₁]; linarith, hm₁⟩
  · push Not at hm₁
    obtain ⟨j₁, hj₁⟩ := hm₁
    refine ⟨m₂, by dsimp [m₂, m₁]; linarith, by dsimp [m₂, m₁]; linarith, fun j₂ hj₂ ↦ ?_⟩
    have hdiff_pos : (0 : ℝ) < (j₂ : ℝ) - (j₁ : ℝ) := by
      rw [← hj₁, ← hj₂]; dsimp [m₂, m₁]; linarith
    have hdiff_lt : (j₂ : ℝ) - (j₁ : ℝ) < 1 := by
      rw [← hj₁, ← hj₂]; dsimp [m₂, m₁]; linarith
    have hj_lt : j₁ < j₂ := Nat.cast_lt.mp (sub_pos.mp hdiff_pos)
    have hj_le : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj_lt
    linarith

private lemma exists_riesz_expectation_bound {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {H a b s : ℝ} {X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {P : Measure Ω}
    (hX₀ : IsFractionalBrownianMotionVec H X₀ P)
    (hX₀_meas : Measurable (Function.uncurry X₀))
    (hH0 : 0 < H) (ha : 0 ≤ a) (hs₀ : 0 < s)
    (hs_inv : s < 1 / H) (hs_bu : s < (m : ℝ) + 1 - (m : ℝ) * H)
    (hs_nat : ∀ j : ℕ, s ≠ (j : ℝ)) :
    ∃ (K₀ : ℝ≥0∞) (α : ℝ), K₀ ≠ ⊤ ∧ α < 1 ∧
      ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, t ≠ u →
        (∫⁻ ω, edist (euclideanGraphPt t (X₀ t.toNNReal ω))
            (euclideanGraphPt u (X₀ u.toNNReal ω)) ^ (-s) ∂P) ≤
          K₀ * ENNReal.ofReal (|t - u| ^ (-α)) := by
  have := hX₀.isProbabilityMeasure
  let c_dim : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt ((m : ℝ) + 1) ^ s)
  have hc_dim_top : c_dim ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpt_reduce (t u : ℝ) (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) (hne : t ≠ u) :
      (∫⁻ ω, edist (euclideanGraphPt t (X₀ t.toNNReal ω))
          (euclideanGraphPt u (X₀ u.toNNReal ω)) ^ (-s) ∂P) ≤
        c_dim * ∫⁻ z : Fin m → ℝ,
          ENNReal.ofReal ((|t - u| + |t - u| ^ H * ∑ i : Fin m, |z i|) ^ (-s))
          ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
    set δ : ℝ := |t - u|
    have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hpw (ω : Ω) :
        edist (euclideanGraphPt t (X₀ t.toNNReal ω))
          (euclideanGraphPt u (X₀ u.toNNReal ω)) ^ (-s) ≤
          c_dim * ENNReal.ofReal
            ((δ + ∑ i : Fin m, |X₀ t.toNNReal ω i - X₀ u.toNNReal ω i|) ^ (-s)) := by
      have hsum_pos : 0 < δ + ∑ i : Fin m, |X₀ t.toNNReal ω i - X₀ u.toNNReal ω i| :=
        add_pos_of_pos_of_nonneg hδ_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have hcs := sum_abs_le_sqrt_mul_dist_euclideanGraphPt t u
        (X₀ t.toNNReal ω) (X₀ u.toNNReal ω)
      have hdist_pos : 0 < dist (euclideanGraphPt t (X₀ t.toNNReal ω))
          (euclideanGraphPt u (X₀ u.toNNReal ω)) := by
        by_contra hd0
        have hd_eq : dist (euclideanGraphPt t (X₀ t.toNNReal ω))
            (euclideanGraphPt u (X₀ u.toNNReal ω)) = 0 :=
          le_antisymm (not_lt.mp hd0) dist_nonneg
        rw [hd_eq, mul_zero] at hcs
        linarith
      rw [edist_dist, ENNReal.ofReal_rpow_of_pos hdist_pos]
      dsimp only [c_dim]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.sqrt_nonneg _) s)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have h1 := Real.rpow_le_rpow hsum_pos.le hcs hs₀.le
      rw [Real.mul_rpow hsqrt_pos.le hdist_pos.le] at h1
      have h2 := inv_anti₀ (Real.rpow_pos_of_pos hsum_pos s) h1
      rw [mul_inv, ← Real.rpow_neg hdist_pos.le, ← Real.rpow_neg hsum_pos.le] at h2
      calc dist (euclideanGraphPt t (X₀ t.toNNReal ω))
              (euclideanGraphPt u (X₀ u.toNNReal ω)) ^ (-s)
          = Real.sqrt ((m : ℝ) + 1) ^ s *
              ((Real.sqrt ((m : ℝ) + 1) ^ s)⁻¹ *
                dist (euclideanGraphPt t (X₀ t.toNNReal ω))
                  (euclideanGraphPt u (X₀ u.toNNReal ω)) ^ (-s)) := by
              rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hsqrt_pos s).ne', one_mul]
        _ ≤ Real.sqrt ((m : ℝ) + 1) ^ s *
              (δ + ∑ i : Fin m, |X₀ t.toNNReal ω i - X₀ u.toNNReal ω i|) ^ (-s) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hsqrt_pos.le s)
    have hker_vec_meas : Measurable (fun y : Fin m → ℝ ↦
        ENNReal.ofReal ((δ + ∑ i : Fin m, |y i|) ^ (-s))) := by
      simpa only [one_mul] using measurable_ofReal_add_sum_abs_rpow m hδ_pos zero_le_one (-s)
    have hinc_meas : Measurable (fun ω (i : Fin m) ↦
        X₀ t.toNNReal ω i - X₀ u.toNNReal ω i) :=
      Measurable.of_eval fun i ↦
        ((EuclideanSpace.proj i).continuous.measurable.comp
          (hX₀_meas.comp ((measurable_const (a := t.toNNReal)).prodMk measurable_id))).sub
        ((EuclideanSpace.proj i).continuous.measurable.comp
          (hX₀_meas.comp ((measurable_const (a := u.toNNReal)).prodMk measurable_id)))
    have hlaw_inc := hX₀.hasLaw_sub_pi hH0.ne' u.toNNReal t.toNNReal
    have hnn_sub : |(t.toNNReal : ℝ) - (u.toNNReal : ℝ)| = δ := by
      rw [Real.coe_toNNReal t (ha.trans ht.1), Real.coe_toNNReal u (ha.trans hu.1)]
    set v : ℝ≥0 := (δ ^ (2 * H)).toNNReal
    have hv_coe : (v : ℝ) = δ ^ (2 * H) :=
      Real.coe_toNNReal _ (Real.rpow_nonneg hδ_pos.le _)
    have hsqrt_v : Real.sqrt (v : ℝ) = δ ^ H := by
      rw [hv_coe, Real.sqrt_eq_rpow, ← Real.rpow_mul hδ_pos.le]
      congr 1; ring
    have hlaw_eq : P.map (fun ω (i : Fin m) ↦ X₀ t.toNNReal ω i - X₀ u.toNNReal ω i) =
        (Measure.pi fun _ : Fin m ↦ gaussianReal 0 v) := by
      simpa only [hnn_sub] using hlaw_inc.map_eq
    calc ∫⁻ ω, edist (euclideanGraphPt t (X₀ t.toNNReal ω))
            (euclideanGraphPt u (X₀ u.toNNReal ω)) ^ (-s) ∂P
        ≤ ∫⁻ ω, c_dim * ENNReal.ofReal
            ((δ + ∑ i : Fin m, |X₀ t.toNNReal ω i - X₀ u.toNNReal ω i|) ^ (-s)) ∂P :=
          lintegral_mono hpw
      _ = c_dim * ∫⁻ ω, ENNReal.ofReal
            ((δ + ∑ i : Fin m, |X₀ t.toNNReal ω i - X₀ u.toNNReal ω i|) ^ (-s)) ∂P :=
          lintegral_const_mul c_dim (hker_vec_meas.comp hinc_meas)
      _ = c_dim * ∫⁻ y : Fin m → ℝ, ENNReal.ofReal ((δ + ∑ i : Fin m, |y i|) ^ (-s))
            ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 v) := by
          rw [← hlaw_eq, lintegral_map hker_vec_meas hinc_meas]
      _ = c_dim * ∫⁻ z : Fin m → ℝ,
            ENNReal.ofReal ((δ + δ ^ H * ∑ i : Fin m, |z i|) ^ (-s))
            ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
          rw [pi_gaussianReal_eq_map_std v, lintegral_map hker_vec_meas (by fun_prop)]
          congr 1
          refine lintegral_congr fun z ↦ ?_
          have hsum_scale : (∑ i : Fin m, |Real.sqrt (v : ℝ) * z i|) =
              δ ^ H * ∑ i : Fin m, |z i| := by
            rw [hsqrt_v, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ_pos H)]
          rw [hsum_scale]
  rcases lt_or_gt_of_ne (hs_nat m) with hs_lt_m | hs_gt_m
  · obtain ⟨C, hC⟩ := lintegral_pi_stdGaussian_rpow_le_of_lt_nat m hs₀ hs_lt_m hs_nat
    refine ⟨c_dim * C, H * s, ENNReal.mul_ne_top hc_dim_top ENNReal.coe_ne_top,
      (lt_div_iff₀' hH0).mp hs_inv, fun t ht u hu hne ↦ ?_⟩
    have hδ_pos : 0 < |t - u| := abs_pos.mpr (sub_ne_zero.mpr hne)
    refine (hpt_reduce t u ht hu hne).trans ?_
    calc c_dim * ∫⁻ z : Fin m → ℝ,
            ENNReal.ofReal ((|t - u| + |t - u| ^ H * ∑ i : Fin m, |z i|) ^ (-s))
            ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        ≤ c_dim * ((C : ℝ≥0∞) * ENNReal.ofReal ((|t - u| ^ H) ^ (-s))) :=
          mul_le_mul_right (hC hδ_pos (Real.rpow_pos_of_pos hδ_pos H)) c_dim
      _ = (c_dim * C) * ENNReal.ofReal (|t - u| ^ (-(H * s))) := by
          rw [← mul_assoc, ← Real.rpow_mul hδ_pos.le, show H * -s = -(H * s) by ring]
  · obtain ⟨C, hC⟩ := lintegral_pi_stdGaussian_rpow_le_of_nat_lt m hs_gt_m
    refine ⟨c_dim * C, s - (m : ℝ) + (m : ℝ) * H,
      ENNReal.mul_ne_top hc_dim_top ENNReal.coe_ne_top, by linarith,
      fun t ht u hu hne ↦ ?_⟩
    have hδ_pos : 0 < |t - u| := abs_pos.mpr (sub_ne_zero.mpr hne)
    refine (hpt_reduce t u ht hu hne).trans ?_
    calc c_dim * ∫⁻ z : Fin m → ℝ,
            ENNReal.ofReal ((|t - u| + |t - u| ^ H * ∑ i : Fin m, |z i|) ^ (-s))
            ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        ≤ c_dim * ((C : ℝ≥0∞) *
            ENNReal.ofReal ((|t - u| ^ H) ^ (-(m : ℝ)) * |t - u| ^ ((m : ℝ) - s))) :=
          mul_le_mul_right (hC hδ_pos (Real.rpow_pos_of_pos hδ_pos H)) c_dim
      _ = (c_dim * C) * ENNReal.ofReal (|t - u| ^ (-(s - (m : ℝ) + (m : ℝ) * H))) := by
          rw [← mul_assoc, ← Real.rpow_mul hδ_pos.le, ← Real.rpow_add hδ_pos]
          congr 3; ring

private lemma ae_double_lintegral_lt_top_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b α : ℝ} {K₀ : ℝ≥0∞}
    (hab : a < b) (hK₀_top : K₀ ≠ ⊤) (hα_lt : α < 1)
    {Φ_ker : (ℝ × ℝ) → Ω → ℝ≥0∞} (hΦ_meas : Measurable (Function.uncurry Φ_ker))
    (hpt_bound : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, t ≠ u →
      (∫⁻ ω, Φ_ker (t, u) ω ∂P) ≤ K₀ * ENNReal.ofReal (|t - u| ^ (-α))) :
    ∀ᵐ ω ∂P, (∫⁻ t in Icc a b, ∫⁻ u in Icc a b, Φ_ker (t, u) ω ∂volume ∂volume) < ⊤ := by
  let μI : Measure ℝ := volume.restrict (Icc a b)
  have hμI_fin : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hΦ_swap_meas : Measurable (Function.uncurry fun ω (p : ℝ × ℝ) ↦ Φ_ker p ω) := by
    have heq : (Function.uncurry fun ω (p : ℝ × ℝ) ↦ Φ_ker p ω) =
        Function.uncurry Φ_ker ∘ Prod.swap := by ext ⟨ω, p⟩; rfl
    rw [heq]
    exact hΦ_meas.comp measurable_swap
  have hprod_eq (ω : Ω) :
      (∫⁻ t in Icc a b, ∫⁻ u in Icc a b, Φ_ker (t, u) ω ∂volume ∂volume) =
        ∫⁻ p : ℝ × ℝ, Φ_ker p ω ∂(μI.prod μI) :=
    (lintegral_prod (fun p ↦ Φ_ker p ω)
      (hΦ_meas.comp (measurable_id.prodMk (measurable_const (a := ω)))).aemeasurable).symm
  have hdouble_lt :
      (∫⁻ ω, (∫⁻ t in Icc a b, ∫⁻ u in Icc a b, Φ_ker (t, u) ω ∂volume ∂volume) ∂P) < ⊤ := by
    simp_rw [hprod_eq]
    have hswap := lintegral_lintegral_swap (μ := P) (ν := μI.prod μI)
      (f := fun ω p ↦ Φ_ker p ω) hΦ_swap_meas.aemeasurable
    have hinner_meas : Measurable (fun p : ℝ × ℝ ↦ ∫⁻ ω, Φ_ker p ω ∂P) := by
      have heq : (fun p : ℝ × ℝ ↦ ∫⁻ ω, Φ_ker p ω ∂P) =
          fun p : ℝ × ℝ ↦ ∫⁻ ω, Function.uncurry Φ_ker (p, ω) ∂P := rfl
      rw [heq]
      exact hΦ_meas.lintegral_prod_right'
    rw [hswap, lintegral_prod (fun p : ℝ × ℝ ↦ ∫⁻ ω, Φ_ker p ω ∂P) hinner_meas.aemeasurable]
    have hinner_t (t : ℝ) (ht : t ∈ Icc a b) :
        (∫⁻ u in Icc a b, (∫⁻ ω, Φ_ker (t, u) ω ∂P) ∂volume) ≤
          ∫⁻ u in Icc a b, K₀ * ENNReal.ofReal (|t - u| ^ (-α)) ∂volume := by
      have hae_ne : ∀ᵐ u ∂(volume.restrict (Icc a b)), t ≠ u := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
        have hsub : {u | ¬t ≠ u} ∩ Icc a b ⊆ {t} := fun u hu ↦ by simp [not_not.mp hu.1]
        exact measure_mono_null hsub (measure_singleton t)
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with u hu hne
      exact hpt_bound t ht u hu hne
    have hmeas_α (t : ℝ) : Measurable (fun u : ℝ ↦ ENNReal.ofReal (|t - u| ^ (-α))) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_const.sub continuous_id).abs.measurable).pow_const (-α))
    calc ∫⁻ t in Icc a b, ∫⁻ u in Icc a b, (∫⁻ ω, Φ_ker (t, u) ω ∂P) ∂volume ∂volume
        ≤ ∫⁻ t in Icc a b, ∫⁻ u in Icc a b,
            K₀ * ENNReal.ofReal (|t - u| ^ (-α)) ∂volume ∂volume :=
          setLIntegral_mono' measurableSet_Icc fun t ht ↦ hinner_t t ht
      _ = K₀ * ∫⁻ t in Icc a b, ∫⁻ u in Icc a b,
            ENNReal.ofReal (|t - u| ^ (-α)) ∂volume ∂volume := by
          have hpull (t : ℝ) :
              (∫⁻ u in Icc a b, K₀ * ENNReal.ofReal (|t - u| ^ (-α)) ∂volume) =
                K₀ * ∫⁻ u in Icc a b, ENNReal.ofReal (|t - u| ^ (-α)) ∂volume :=
            lintegral_const_mul K₀ (hmeas_α t)
          simp_rw [hpull]
          refine lintegral_const_mul K₀ ?_
          have hpair : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (|p.1 - p.2| ^ (-α))) :=
            ENNReal.measurable_ofReal.comp
              (((continuous_fst.sub continuous_snd).abs.measurable).pow_const (-α))
          exact hpair.lintegral_prod_right'
      _ < ⊤ := ENNReal.mul_lt_top hK₀_top.lt_top (double_lintegral_abs_sub_rpow_lt_top hab hα_lt)
  have hmeas_E : Measurable (fun ω : Ω ↦
      ∫⁻ t in Icc a b, ∫⁻ u in Icc a b, Φ_ker (t, u) ω ∂volume ∂volume) := by
    rw [funext hprod_eq]
    exact hΦ_meas.lintegral_prod_left'
  exact ae_lt_top hmeas_E hdouble_lt.ne

/-- **Almost-sure lower bound on the Hausdorff dimension of fractional Brownian graphs**: for
`0 < H ≤ 1`, `m : ℕ`, and `0 ≤ a < b`, an `m`-dimensional fractional Brownian motion `X` satisfies
`ENNReal.ofReal (min (1 / H) (m + 1 - m * H)) ≤
  dimH (euclideanGraphSet (fun t ↦ X t.toNNReal ω) (Set.Icc a b))` `P`-almost surely. -/
theorem IsFractionalBrownianMotionVec.ofReal_le_dimH_euclideanGraphSet_ae {m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {H a b : ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {P : Measure Ω}
    (hX : IsFractionalBrownianMotionVec H X P) (hH0 : 0 < H) (hH1 : H ≤ 1)
    (ha : 0 ≤ a) (hab : a < b) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (min (1 / H) ((m : ℝ) + 1 - (m : ℝ) * H)) ≤
      dimH (euclideanGraphSet (fun t ↦ X t.toNNReal ω) (Icc a b)) := by
  set dStar : ℝ := min (1 / H) ((m : ℝ) + 1 - (m : ℝ) * H)
  have hdStar_ge_one : 1 ≤ dStar := by
    refine le_min ((one_le_div hH0).mpr hH1) ?_
    have : 0 ≤ (m : ℝ) * (1 - H) := mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hH1)
    linarith
  rcases hdStar_ge_one.eq_or_lt with hd1 | hd_gt_one
  · rw [← hd1, ENNReal.ofReal_one]
    exact .of_forall fun ω ↦ one_le_dimH_euclideanGraphSet_Icc _ hab
  obtain ⟨X₀, hind, hX₀_cont, hX₀_meas⟩ := hX.exists_measurable_continuous_modification
  have hX₀ : IsFractionalBrownianMotionVec H X₀ P := hX.congr_indistinguishable hind
  have := hX₀.isProbabilityMeasure
  have hsingle_s {s : ℝ} (hs₀ : 0 < s) (hs_lt : s < dStar) (hs_nat : ∀ j : ℕ, s ≠ (j : ℝ)) :
      ∀ᵐ ω ∂P, ENNReal.ofReal s ≤
        dimH (euclideanGraphSet (fun t ↦ X₀ t.toNNReal ω) (Icc a b)) := by
    obtain ⟨K₀, α, hK₀_top, hα_lt, hpt_bound⟩ := exists_riesz_expectation_bound hX₀ hX₀_meas
      hH0 ha hs₀ (hs_lt.trans_le (min_le_left _ _)) (hs_lt.trans_le (min_le_right _ _)) hs_nat
    let Φ_ker : (ℝ × ℝ) → Ω → ℝ≥0∞ := fun p ω ↦
      edist (euclideanGraphPt p.1 (X₀ p.1.toNNReal ω))
        (euclideanGraphPt p.2 (X₀ p.2.toNNReal ω)) ^ (-s)
    have hΦ_meas : Measurable (Function.uncurry Φ_ker) := by
      have htoNN : Measurable Real.toNNReal := continuous_real_toNNReal.measurable
      have hg1 : Measurable (fun q : (ℝ × ℝ) × Ω ↦
          euclideanGraphPt q.1.1 (X₀ q.1.1.toNNReal q.2)) :=
        continuous_euclideanGraphPt.measurable.comp
          ((measurable_fst.comp measurable_fst).prodMk
            (hX₀_meas.comp ((htoNN.comp (measurable_fst.comp measurable_fst)).prodMk
              measurable_snd)))
      have hg2 : Measurable (fun q : (ℝ × ℝ) × Ω ↦
          euclideanGraphPt q.1.2 (X₀ q.1.2.toNNReal q.2)) :=
        continuous_euclideanGraphPt.measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk
            (hX₀_meas.comp ((htoNN.comp (measurable_snd.comp measurable_fst)).prodMk
              measurable_snd)))
      exact (ENNReal.continuous_rpow_const (y := -s)).measurable.comp
        (continuous_edist.measurable.comp (hg1.prodMk hg2))
    filter_upwards [ae_double_lintegral_lt_top_of_bound hab hK₀_top hα_lt hΦ_meas hpt_bound]
      with ω hω_lt
    have hf_aem : AEMeasurable (fun t : ℝ ↦ X₀ t.toNNReal ω) (volume.restrict (Icc a b)) :=
      ((hX₀_cont ω).comp continuous_real_toNNReal).measurable.aemeasurable
    exact ofReal_le_dimH_euclideanGraphSet_of_lintegral_lt_top hab hs₀.le hf_aem hω_lt
  have hex_seq (n : ℕ) : ∃ s : ℝ,
      max 1 (dStar - (1 : ℝ) / ((n : ℝ) + 1)) < s ∧ s < dStar ∧ ∀ j : ℕ, s ≠ (j : ℝ) :=
    exists_non_nat_in_Ioo (max_lt hd_gt_one (sub_lt_self dStar (by positivity)))
  choose sseq hs_gt_max hs_lt_d hs_not_nat using hex_seq
  have hae_all : ∀ᵐ ω ∂P, ∀ n : ℕ, ENNReal.ofReal (sseq n) ≤
      dimH (euclideanGraphSet (fun t ↦ X₀ t.toNNReal ω) (Icc a b)) :=
    ae_all_iff.mpr fun n ↦
      hsingle_s (zero_lt_one.trans_le (le_max_left _ _) |>.trans (hs_gt_max n))
        (hs_lt_d n) (hs_not_nat n)
  have hs_tendsto : Tendsto sseq atTop (𝓝 dStar) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n ↦ (le_max_right _ _).trans (hs_gt_max n).le) (fun n ↦ (hs_lt_d n).le)
    simpa using (tendsto_const_nhds (x := dStar)).sub h0
  filter_upwards [hind, hae_all] with ω hω_eq hω_le
  have hgraph_eq : euclideanGraphSet (fun t ↦ X t.toNNReal ω) (Icc a b) =
      euclideanGraphSet (fun t ↦ X₀ t.toNNReal ω) (Icc a b) := by
    ext z
    simp only [mem_euclideanGraphSet_iff]
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
    rw [hω_eq t.toNNReal]
  rw [hgraph_eq]
  exact le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hs_tendsto) hω_le

/-- **Kahane's Hausdorff dimension theorem for `m`-dimensional fractional Brownian graphs**: for
every Hurst parameter `0 < H ≤ 1`, target dimension `m : ℕ`, and nondegenerate compact interval
`[a, b] ⊆ [0, ∞)` (`0 ≤ a < b`), the Euclidean graph of an `m`-dimensional fractional Brownian
motion `X` over `[a, b]` has exact Hausdorff dimension
`ENNReal.ofReal (min (1 / H) (m + 1 - m * H))` `P`-almost surely. -/
theorem IsFractionalBrownianMotionVec.dimH_euclideanGraphSet_ae {m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {H a b : ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {P : Measure Ω}
    (hX : IsFractionalBrownianMotionVec H X P) (hH0 : 0 < H) (hH1 : H ≤ 1)
    (ha : 0 ≤ a) (hab : a < b) :
    ∀ᵐ ω ∂P, dimH (euclideanGraphSet (fun t ↦ X t.toNNReal ω) (Icc a b)) =
      ENNReal.ofReal (min (1 / H) ((m : ℝ) + 1 - (m : ℝ) * H)) := by
  filter_upwards [hX.dimH_euclideanGraphSet_le_ae hH0 hH1 ha hab.le,
    hX.ofReal_le_dimH_euclideanGraphSet_ae hH0 hH1 ha hab] with ω hle hge
  exact le_antisymm hle hge

end KahaneGraphDimension

/-! ### 4. Regime Specializations, Brownian Corollaries, and Sharpness Witnesses -/

section SpecializationsAndWitnesses

/-- **Low-dimensional regime (`m * H ≤ 1`)**: when `(m : ℝ) * H ≤ 1` (`0 < H ≤ 1`, `0 ≤ a < b`),
the graph of `m`-dimensional fractional Brownian motion has Hausdorff dimension `m + 1 - m * H`
`P`-almost surely. -/
theorem IsFractionalBrownianMotionVec.dimH_euclideanGraphSet_ae_of_mul_le_one {m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {H a b : ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {P : Measure Ω}
    (hX : IsFractionalBrownianMotionVec H X P) (hH0 : 0 < H) (hH1 : H ≤ 1)
    (hmH : (m : ℝ) * H ≤ 1) (ha : 0 ≤ a) (hab : a < b) :
    ∀ᵐ ω ∂P, dimH (euclideanGraphSet (fun t ↦ X t.toNNReal ω) (Icc a b)) =
      ENNReal.ofReal ((m : ℝ) + 1 - (m : ℝ) * H) := by
  have hmin : min (1 / H) ((m : ℝ) + 1 - (m : ℝ) * H) = (m : ℝ) + 1 - (m : ℝ) * H := by
    refine min_eq_right ((le_div_iff₀ hH0).mpr ?_)
    have hprod : 0 ≤ (1 - (m : ℝ) * H) * (1 - H) :=
      mul_nonneg (sub_nonneg.mpr hmH) (sub_nonneg.mpr hH1)
    nlinarith
  simpa only [hmin] using hX.dimH_euclideanGraphSet_ae hH0 hH1 ha hab

/-- **High-dimensional regime (`1 ≤ m * H`)**: when `1 ≤ (m : ℝ) * H` (`0 < H ≤ 1`, `0 ≤ a < b`),
the graph of `m`-dimensional fractional Brownian motion has Hausdorff dimension `1 / H` `P`-almost
surely. -/
theorem IsFractionalBrownianMotionVec.dimH_euclideanGraphSet_ae_of_one_le_mul {m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {H a b : ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {P : Measure Ω}
    (hX : IsFractionalBrownianMotionVec H X P) (hH0 : 0 < H) (hH1 : H ≤ 1)
    (hmH : 1 ≤ (m : ℝ) * H) (ha : 0 ≤ a) (hab : a < b) :
    ∀ᵐ ω ∂P, dimH (euclideanGraphSet (fun t ↦ X t.toNNReal ω) (Icc a b)) =
      ENNReal.ofReal (1 / H) := by
  have hmin : min (1 / H) ((m : ℝ) + 1 - (m : ℝ) * H) = 1 / H := by
    refine min_eq_left ((div_le_iff₀ hH0).mpr ?_)
    have hprod : 0 ≤ ((m : ℝ) * H - 1) * (1 - H) :=
      mul_nonneg (sub_nonneg.mpr hmH) (sub_nonneg.mpr hH1)
    nlinarith
  simpa only [hmin] using hX.dimH_euclideanGraphSet_ae hH0 hH1 ha hab

/-- **Orey's theorem (`m = 1`)**: for `0 < H ≤ 1` and `0 ≤ a < b`, the graph in
`EuclideanSpace ℝ (Fin 2)` of any real-valued fractional Brownian motion `B` over `[a, b]` has
Hausdorff dimension `ENNReal.ofReal (2 - H)` `P`-almost surely. -/
theorem IsFractionalBrownianMotion.dimH_euclideanGraphSet_ae
    {Ω : Type*} [MeasurableSpace Ω] {H a b : ℝ}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFractionalBrownianMotion H B P) (hH0 : 0 < H) (hH1 : H ≤ 1)
    (ha : 0 ≤ a) (hab : a < b) :
    ∀ᵐ ω ∂P, dimH (euclideanGraphSet
      (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ B t.toNNReal ω)) (Icc a b)) =
      ENNReal.ofReal (2 - H) := by
  have hvec := hB.isFractionalBrownianMotionVec_fin_one.dimH_euclideanGraphSet_ae_of_mul_le_one
    hH0 hH1 (by simpa using hH1) ha hab
  have heq : ((1 : ℕ) : ℝ) + 1 - ((1 : ℕ) : ℝ) * H = 2 - H := by norm_num
  simpa only [heq] using hvec

/-- **Taylor's theorem for `1`-dimensional standard Brownian motion**: for `0 ≤ a < b`, the graph
in `EuclideanSpace ℝ (Fin 2)` of a real-valued Brownian motion `B` (`IsBrownianReal B P`) over
`[a, b]` has Hausdorff dimension `ENNReal.ofReal (3 / 2)` `P`-almost surely. -/
theorem dimH_euclideanGraphSet_brownian_fin_one_ae
    {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsBrownianReal B P) (ha : 0 ≤ a) (hab : a < b) :
    ∀ᵐ ω ∂P, dimH (euclideanGraphSet
      (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ B t.toNNReal ω)) (Icc a b)) =
      ENNReal.ofReal (3 / 2) := by
  have hfbm : IsFractionalBrownianMotion (1 / 2) B P :=
    isBrownianReal_iff_isFractionalBrownianMotion_half.mp hB
  have heq : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
  simpa only [heq] using hfbm.dimH_euclideanGraphSet_ae (by norm_num) (by norm_num) ha hab

/-- **High-dimensional standard Brownian graph dimension (`2 ≤ m`, `H = 1 / 2`)**: for `2 ≤ m` and
`0 ≤ a < b`, the graph of an `m`-dimensional standard Brownian motion
(`IsFractionalBrownianMotionVec (1 / 2) X P`) over `[a, b]` has Hausdorff dimension `2` `P`-almost
surely. -/
theorem dimH_euclideanGraphSet_brownian_ae_of_two_le {m : ℕ} (hm : 2 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {P : Measure Ω}
    (hX : IsFractionalBrownianMotionVec (1 / 2) X P) (ha : 0 ≤ a) (hab : a < b) :
    ∀ᵐ ω ∂P, dimH (euclideanGraphSet (fun t ↦ X t.toNNReal ω) (Icc a b)) = 2 := by
  have hmH : 1 ≤ (m : ℝ) * (1 / 2) := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  have h := hX.dimH_euclideanGraphSet_ae_of_one_le_mul (by norm_num) (by norm_num) hmH ha hab
  simpa [show (1 : ℝ) / (1 / 2) = 2 by norm_num] using h

/-- **Negative witness**: for `1 ≤ m` and `H ≠ 0`, the identically zero process is never an
`m`-dimensional fractional Brownian motion under any measure `P`. -/
theorem not_isFractionalBrownianMotionVec_zero {m : ℕ} (hm : 1 ≤ m) {H : ℝ} (hH : H ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    ¬ IsFractionalBrownianMotionVec H
        (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : EuclideanSpace ℝ (Fin m))) P := by
  intro hX
  have := hX.isProbabilityMeasure
  let i₀ : Fin m := ⟨0, hm⟩
  have hcov := (hX.coord i₀).covariance_eval 1 1
  simp only [PiLp.zero_apply, covariance_const_left, fbmCov_self hH, NNReal.coe_one,
    Real.one_rpow] at hcov
  norm_num at hcov

/-- **Diagonal-dependence dimension collapse witness**: if `B` is a `1`-dimensional fractional
Brownian motion (`0 < H ≤ 1`) and `X_diag t ω = (B t ω, …, B t ω)` in `EuclideanSpace ℝ (Fin m)`
(`1 ≤ m`), then every coordinate of `X_diag` is an `H`-fractional Brownian motion, yet its graph
over `[a, b]` (`0 ≤ a < b`) has Hausdorff dimension `ENNReal.ofReal (2 - H)` `P`-almost surely
(strictly smaller than `min (1 / H) (m + 1 - m * H)` whenever `2 ≤ m` and `0 < H < 1`). -/
theorem dimH_euclideanGraphSet_diag_fbm_ae {m : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {H a b : ℝ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFractionalBrownianMotion H B P) (hH0 : 0 < H) (hH1 : H ≤ 1)
    (ha : 0 ≤ a) (hab : a < b) :
    ∀ᵐ ω ∂P, dimH (euclideanGraphSet
      (fun t ↦ WithLp.toLp 2 (fun _ : Fin m ↦ B t.toNNReal ω)) (Icc a b)) =
      ENNReal.ofReal (2 - H) := by
  let emb : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun z ↦ WithLp.toLp 2 (Fin.cons (z 0) (fun _ : Fin m ↦ z 1))
  let proj : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ WithLp.toLp 2 (Fin.cons (w 0) (fun _ : Fin 1 ↦ w ⟨1, Nat.succ_lt_succ hm⟩))
  have hemb_lip : LipschitzWith (Real.sqrt ((m : ℝ) + 1)).toNNReal emb :=
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      have hsq : dist (emb z₁) (emb z₂) ^ 2 ≤ ((m : ℝ) + 1) * dist z₁ z₂ ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_succ, Fin.sum_univ_two]
        simp only [emb, PiLp.sub_apply, Fin.cons_zero, Fin.cons_succ,
          Real.norm_eq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h0 : |z₁ 0 - z₂ 0| ^ 2 ≤ |z₁ 0 - z₂ 0| ^ 2 + |z₁ 1 - z₂ 1| ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg _)
        have h1 : |z₁ 1 - z₂ 1| ^ 2 ≤ |z₁ 0 - z₂ 0| ^ 2 + |z₁ 1 - z₂ 1| ^ 2 :=
          le_add_of_nonneg_left (sq_nonneg _)
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      calc dist (emb z₁) (emb z₂)
          = Real.sqrt (dist (emb z₁) (emb z₂) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ Real.sqrt (((m : ℝ) + 1) * dist z₁ z₂ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt ((m : ℝ) + 1) * dist z₁ z₂ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg]
  have hproj_lip : LipschitzWith 1 proj :=
    LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      rw [NNReal.coe_one, one_mul]
      have hsq : dist (proj w₁) (proj w₂) ^ 2 ≤ dist w₁ w₂ ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_succ]
        have hcons1 (w : EuclideanSpace ℝ (Fin (m + 1))) :
            (proj w) 1 = w ⟨1, Nat.succ_lt_succ hm⟩ := rfl
        simp only [PiLp.sub_apply, Real.norm_eq_abs, hcons1]
        have hcons0 (w : EuclideanSpace ℝ (Fin (m + 1))) : (proj w) 0 = w 0 := rfl
        rw [hcons0, hcons0]
        have h1 : |w₁ ⟨1, Nat.succ_lt_succ hm⟩ - w₂ ⟨1, Nat.succ_lt_succ hm⟩| ^ 2 ≤
            ∑ j : Fin m, |w₁ j.succ - w₂ j.succ| ^ 2 := by
          let j₀ : Fin m := ⟨0, hm⟩
          have hj₀ : j₀.succ = ⟨1, Nat.succ_lt_succ hm⟩ := rfl
          rw [← hj₀]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (|w₁ j.succ - w₂ j.succ|))
            (Finset.mem_univ j₀)
        linarith
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at hsqrt
  filter_upwards [hB.dimH_euclideanGraphSet_ae hH0 hH1 ha hab] with ω hω
  let G₁ := euclideanGraphSet (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ B t.toNNReal ω)) (Icc a b)
  let Gₘ := euclideanGraphSet (fun t ↦ WithLp.toLp 2 (fun _ : Fin m ↦ B t.toNNReal ω)) (Icc a b)
  have himg₁ : emb '' G₁ = Gₘ := by
    ext w
    simp only [G₁, Gₘ, mem_image, mem_euclideanGraphSet_iff]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      ext k; refine Fin.cases rfl (fun _ ↦ rfl) k
    · rintro ⟨t, ht, rfl⟩
      refine ⟨euclideanGraphPt t (WithLp.toLp 2 (fun _ : Fin 1 ↦ B t.toNNReal ω)),
        ⟨t, ht, rfl⟩, ?_⟩
      ext k; refine Fin.cases rfl (fun _ ↦ rfl) k
  have himg₂ : proj '' Gₘ = G₁ := by
    ext z
    simp only [G₁, Gₘ, mem_image, mem_euclideanGraphSet_iff]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      ext k; refine Fin.cases rfl (fun _ ↦ rfl) k
    · rintro ⟨t, ht, rfl⟩
      refine ⟨euclideanGraphPt t (WithLp.toLp 2 (fun _ : Fin m ↦ B t.toNNReal ω)),
        ⟨t, ht, rfl⟩, ?_⟩
      ext k; refine Fin.cases rfl (fun _ ↦ rfl) k
  have hle : dimH Gₘ ≤ dimH G₁ := himg₁ ▸ hemb_lip.dimH_image_le G₁
  have hge : dimH G₁ ≤ dimH Gₘ := himg₂ ▸ hproj_lip.dimH_image_le Gₘ
  exact (le_antisymm hle hge).trans hω

/-- **Sharpness of coordinate independence**: for `2 ≤ m` and `0 < H < 1`, the diagonal process
`X_diag t ω = (B t ω, …, B t ω)` driven by a single `1`-dimensional fractional Brownian motion `B`
has `IsFractionalBrownianMotion H` marginals in every coordinate, yet fails
`IsFractionalBrownianMotionVec H X_diag P` because its graph Hausdorff dimension `2 - H` is
strictly smaller than `min (1 / H) (m + 1 - m * H)`. -/
theorem not_isFractionalBrownianMotionVec_diag {m : ℕ} (hm : 2 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFractionalBrownianMotion H B P) (hH0 : 0 < H) (hH1 : H < 1) :
    ¬ IsFractionalBrownianMotionVec H
        (fun t ω ↦ WithLp.toLp 2 (fun _ : Fin m ↦ B t ω)) P := by
  intro hvec
  have := hB.isProbabilityMeasure
  have hae₁ := dimH_euclideanGraphSet_diag_fbm_ae (by omega : 1 ≤ m) hB hH0 hH1.le
    (le_refl (0 : ℝ)) zero_lt_one
  have hae₂ := hvec.dimH_euclideanGraphSet_ae hH0 hH1.le (le_refl (0 : ℝ)) zero_lt_one
  obtain ⟨ω, h₁, h₂⟩ := (hae₁.and hae₂).exists
  have heq : ENNReal.ofReal (2 - H) =
      ENNReal.ofReal (min (1 / H) ((m : ℝ) + 1 - (m : ℝ) * H)) := h₁.symm.trans h₂
  have hlt : 2 - H < min (1 / H) ((m : ℝ) + 1 - (m : ℝ) * H) := by
    refine lt_min ?_ ?_
    · rw [lt_div_iff₀ hH0]
      have hsq : 0 < (1 - H) ^ 2 := sq_pos_of_pos (sub_pos.mpr hH1)
      nlinarith
    · have hm_cast : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have hprod : 1 - H < (m : ℝ) * (1 - H) := by
        have : 0 < 1 - H := sub_pos.mpr hH1
        nlinarith
      linarith
  have hreal_eq := (ENNReal.ofReal_eq_ofReal_iff (by linarith)
    (le_trans (by linarith) hlt.le)).mp heq
  exact hlt.ne hreal_eq

end SpecializationsAndWitnesses

end ProbabilityTheory
