module

public import PaperLib.Probability.StochasticDifferentialEquation.MultidimMomentEstimate

import PaperLib.Probability.BrownianMotion.EuclideanExit
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.LocalVectorIto
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeIto
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization

/-!
# Feynman–Kac Representation for Second-Order Parabolic Cauchy Problems

Probabilistic Feynman–Kac representation connecting classical $C^{1,2}$ solutions of linear
second-order parabolic Cauchy problems on `EuclideanSpace ℝ (Fin N)` with quadratic spatial growth
to expectations of multidimensional Itô SDE solutions driven by mutually independent filtered
Brownian motions, following M. I. Freidlin, *Functional Integration and Partial Differential
Equations*, Annals of Mathematics Studies 109, Princeton University Press (1985, Chapter II,
Theorem 1.1) and I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed.,
Springer (1991, Chapter 5, Theorem 5.7.6 and Corollary 5.7.8).

## Main declarations
* `ProbabilityTheory.integrable_feynmanKac_cauchy`: $L^1(P)$ integrability of
  $g(Z_t)\exp(\int_0^t c(Z_s)\,\mathrm{d}s)$ under quadratic growth of $u$ and bounded $c$.
* `ProbabilityTheory.freidlin_feynman_kac_cauchy`: parabolic Feynman–Kac Cauchy representation on
  $\mathbb{R}^N$.
* `ProbabilityTheory.freidlin_feynman_kac_cauchy_zero_potential`: Kolmogorov backward expectation
  identity $u(t, z) = \mathbb{E}[g(Z_t)]$ when $c \equiv 0$.
* `ProbabilityTheory.feynman_kac_degenerate_kolmogorov`: Feynman–Kac formula for degenerate
  space-observation PDEs $\partial_t v = \mathcal{L} v - h\,\partial_y v$.
* `ProbabilityTheory.feynman_kac_cauchy_zero_diffusion`: Feynman–Kac Cauchy representation in the
  deterministic zero-diffusion regime $\sigma \equiv 0$.
* `ProbabilityTheory.exists_not_feynman_kac_without_joint_continuity`: sharpness counterexample
  refuting the Feynman–Kac identity without joint continuity up to $t = 0$.

## Formalization notes
None.

## References

* Alberto Lanconelli, Ramiro Scorolli, *A small time approximation for the solution to the Zakai
  Equation*, arXiv:2105.12416 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory
local notation "Euc(" n ")" => EuclideanSpace ℝ (Fin n)

/-! ### 1. Private Analytical, Euclidean Splitting, and Stochastic Integral Helpers -/

private lemma restrict_Iic_nnvolume (s : ℝ≥0) :
    nnvolume.restrict (Iic s) = nnvolume.restrict (Ioc 0 s) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Ioc_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Ioc 0 t, f s ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal := by
  have hmap : ∫ r in Ioc (0 : ℝ) (t : ℝ), f r.toNNReal ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) =
      ∫ s in ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ), f s ∂nnvolume := by
    simpa only [Real.toNNReal_coe] using NNReal.isClosedEmbedding_coe.measurableEmbedding
      |>.setIntegral_map (fun r : ℝ ↦ f r.toNNReal) (Ioc (0 : ℝ) (t : ℝ))
  rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le] at hmap
  rw [intervalIntegral.integral_of_le t.coe_nonneg, hmap,
    show ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc 0 t by ext; simp]

private def snocVec {d : ℕ} (x : Euc(d)) (y : ℝ) : Euc(d + 1) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp y)

private def initVec {d : ℕ} (z : Euc(d + 1)) : Euc(d) := WithLp.toLp 2 (Fin.init z.ofLp)

private def lastCoord {d : ℕ} (z : Euc(d + 1)) : ℝ := z.ofLp (Fin.last d)

private def splitCLM (d : ℕ) : Euc(d + 1) →L[ℝ] Euc(d) × ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ (initVec z, lastCoord z),
    fun _ _ ↦ Prod.ext (by ext i; simp [initVec, Fin.init]) rfl⟩,
    fun _ _ ↦ Prod.ext (by ext i; simp [initVec, Fin.init]) rfl⟩

private lemma initVec_snocVec {d : ℕ} (x : Euc(d)) (y : ℝ) : initVec (snocVec x y) = x := by
  ext i; simp [initVec, snocVec]

private lemma lastCoord_snocVec {d : ℕ} (x : Euc(d)) (y : ℝ) : lastCoord (snocVec x y) = y := by
  simp [lastCoord, snocVec]

private lemma splitCLM_apply {d : ℕ} (z : Euc(d + 1)) :
    splitCLM d z = (initVec z, lastCoord z) := rfl

private lemma norm_sq_snocVec {d : ℕ} (x : Euc(d)) (y : ℝ) :
    ‖snocVec x y‖ ^ 2 = ‖x‖ ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [snocVec, Real.norm_eq_abs, sq_abs]

private lemma snocVec_initVec_lastCoord {d : ℕ} (z : Euc(d + 1)) :
    snocVec (initVec z) (lastCoord z) = z := by
  ext i; exact Fin.lastCases (by simp [snocVec, lastCoord]) (by simp [snocVec, initVec, Fin.init]) i

private lemma norm_initVec_sub_le {d : ℕ} (z₁ z₂ : Euc(d + 1)) :
    ‖initVec z₁ - initVec z₂‖ ≤ ‖z₁ - z₂‖ := by
  have heq := norm_sq_snocVec (initVec (z₁ - z₂)) (lastCoord (z₁ - z₂))
  rw [snocVec_initVec_lastCoord, show initVec (z₁ - z₂) = initVec z₁ - initVec z₂ by
    ext i; simp [initVec, Fin.init]] at heq
  nlinarith [sq_nonneg (lastCoord (z₁ - z₂)), norm_nonneg (initVec z₁ - initVec z₂),
    norm_nonneg (z₁ - z₂)]

private lemma norm_snocVec_sub_le {d : ℕ} (x₁ x₂ : Euc(d)) (y₁ y₂ : ℝ) :
    ‖snocVec x₁ y₁ - snocVec x₂ y₂‖ ≤ ‖x₁ - x₂‖ + |y₁ - y₂| := by
  rw [show snocVec x₁ y₁ - snocVec x₂ y₂ = snocVec (x₁ - x₂) (y₁ - y₂) by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [snocVec]]
  nlinarith [norm_sq_snocVec (x₁ - x₂) (y₁ - y₂), norm_nonneg (snocVec (x₁ - x₂) (y₁ - y₂)),
    norm_nonneg (x₁ - x₂), abs_nonneg (y₁ - y₂), sq_abs (y₁ - y₂)]

private lemma eucCoordPartial_comm {N : ℕ} {φ : Euc(N) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (i j : Fin N) (z : Euc(N)) :
    eucCoordPartial i (eucCoordPartial j φ) z = eucCoordPartial j (eucCoordPartial i φ) z := by
  have hd := (hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
  have hpt (a b : Fin N) : eucCoordPartial a (eucCoordPartial b φ) z =
      fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    have hc : HasFDerivAt (fun w ↦ (fderiv ℝ φ w) (EuclideanSpace.single b 1)) _ z :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt.comp
        z (hd z).hasFDerivAt
    simpa [eucCoordPartial_def] using DFunLike.congr_fun hc.fderiv (EuclideanSpace.single a 1)
  rw [hpt i j, hpt j i]; exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private lemma eucCoordPartial_split {d : ℕ} {F : Euc(d) × ℝ → ℝ} (hF : Differentiable ℝ F) :
    (∀ i : Fin d, eucCoordPartial (Fin.castSucc i) (F ∘ splitCLM d) =
      (fun q ↦ eucCoordPartial i (fun w ↦ F (w, q.2)) q.1) ∘ splitCLM d) ∧
    eucCoordPartial (Fin.last d) (F ∘ splitCLM d) =
      (fun q ↦ deriv (fun r ↦ F (q.1, r)) q.2) ∘ splitCLM d := by
  refine ⟨fun i ↦ funext fun z ↦ ?_, funext fun z ↦ ?_⟩
  · have hsc : splitCLM d (EuclideanSpace.single (Fin.castSucc i) (1 : ℝ)) =
        (EuclideanSpace.single i (1 : ℝ), 0) := Prod.ext (by ext j; by_cases hji : j = i <;>
        simp [splitCLM, initVec, Fin.init, EuclideanSpace.single, hji])
      (by simp [splitCLM, lastCoord, (Fin.castSucc_ne_last i).symm])
    have hc := (hF (splitCLM d z)).hasFDerivAt.comp (initVec z)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (initVec z) (lastCoord z))
    rw [eucCoordPartial_apply,
      ((hF (splitCLM d z)).hasFDerivAt.comp z (splitCLM d).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hsc]
    exact (eucCoordPartial_apply i (fun w ↦ F (w, lastCoord z)) (initVec z)).trans
      (by rw [hc.fderiv (f := fun w ↦ F (w, lastCoord z))]; rfl) |>.symm
  · have hsl : splitCLM d (EuclideanSpace.single (Fin.last d) (1 : ℝ)) = (0, 1) := Prod.ext
      (by ext j; simp [splitCLM, initVec, Fin.init, Fin.castSucc_ne_last])
      (by simp [splitCLM, lastCoord])
    have hinr : HasDerivAt (fun r : ℝ ↦ (initVec z, r)) (0, 1) (lastCoord z) :=
      (hasDerivAt_const (lastCoord z) (initVec z)).prodMk (hasDerivAt_id (lastCoord z))
    rw [eucCoordPartial_apply,
      ((hF (splitCLM d z)).hasFDerivAt.comp z (splitCLM d).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hsl]
    exact (((hF (splitCLM d z)).hasFDerivAt.comp_hasDerivAt (lastCoord z) hinr).deriv
      (f := fun r ↦ F (initVec z, r))).symm

private lemma differentiable_split_partials {d : ℕ} {F : Euc(d) × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    (∀ j : Fin d, Differentiable ℝ (fun q : Euc(d) × ℝ ↦
      eucCoordPartial j (fun w ↦ F (w, q.2)) q.1)) ∧
    Differentiable ℝ (fun q : Euc(d) × ℝ ↦ deriv (fun r ↦ F (q.1, r)) q.2) := by
  have hd (dir : Euc(d) × ℝ) : Differentiable ℝ (fun q : Euc(d) × ℝ ↦ fderiv ℝ F q dir) :=
    ((hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      contDiff_const).differentiable one_ne_zero
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [show (fun q : Euc(d) × ℝ ↦ eucCoordPartial j (fun w ↦ F (w, q.2)) q.1) =
        fun q ↦ fderiv ℝ F q (EuclideanSpace.single j 1, 0) from funext fun q ↦ by
      rw [eucCoordPartial_apply, (((hF.differentiable two_ne_zero) q).hasFDerivAt.comp q.1
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)).fderiv (f := fun w ↦ F (w, q.2))]; rfl]
    exact hd _
  · rw [show (fun q : Euc(d) × ℝ ↦ deriv (fun r ↦ F (q.1, r)) q.2) =
        fun q ↦ fderiv ℝ F q (0, 1) from funext fun q ↦ by
      have hinr : HasDerivAt (fun r : ℝ ↦ (q.1, r)) (0, 1) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      exact (((hF.differentiable two_ne_zero) q).hasFDerivAt.comp_hasDerivAt q.2 hinr).deriv
        (f := fun r ↦ F (q.1, r))]
    exact hd _

section PreBrownianHelpers
variable {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hB : ∀ k : κ, IsFilteredPreBrownianReal ℱ (B k) P}

private lemma brownianIntegrable_of_lipschitz_sde {d : ℕ}
    (hB_cont : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) κ ℝ} {ξ₀ : Ω → Euc(d)} {ξ : ℝ≥0 → Ω → Euc(d)}
    (hξ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ) {f : Euc(d) → ℝ} {L : ℝ}
    (hf : ∀ x₁ x₂, |f x₁ - f x₂| ≤ L * ‖x₁ - x₂‖) :
    BrownianIntegrable ℱ P (fun s ω ↦ f (ξ s ω)) := by
  have hpred := (LipschitzWith.of_dist_le' (K := L) fun x₁ x₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact hf x₁ x₂).continuous.comp_stronglyMeasurable
    hξ.isStronglyPredictable
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def,
    ← timeMeasure_eq_nnvolume_restrict]
  have : IsFiniteMeasure (timeMeasure T) := ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
  have hm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ f (ξ p.1 p.2)) ((timeMeasure T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have hdom : Integrable (fun p : ℝ≥0 × Ω ↦
      2 * |f 0| ^ 2 + 2 * L ^ 2 * ‖ξ p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) :=
    (integrable_const _).add (((integrable_finsetSum univ fun i _ ↦
      ((hξ.coord i).memLp_timeMeasure hB_cont T).integrable_sq).congr (.of_forall fun p ↦ by
        simp [Function.uncurry, EuclideanSpace.norm_sq_eq, sq_abs])).const_mul _)
  refine (memLp_two_iff_integrable_sq hm).mpr (hdom.mono' (hm.pow 2) (.of_forall fun p ↦ ?_))
  have h0 := hf (ξ p.1 p.2) 0; rw [sub_zero] at h0; rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (by
    linarith [abs_sub_abs_le_abs_sub (f (ξ p.1 p.2)) (f 0)] :
    |f (ξ p.1 p.2)| ≤ |f 0| + L * ‖ξ p.1 p.2‖) 2
  rw [sq_abs] at hsq; nlinarith [sq_nonneg (|f 0| - L * ‖ξ p.1 p.2‖)]

private lemma isMultiItoProcess_drift_sub
    (hB_cont : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (y : ℝ) {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (hH_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ H s ω)) :
    IsMultiItoProcess ℱ B P hB (fun s ω ↦ y - ∫ r in Ioc 0 s, H r ω ∂nnvolume)
      (fun _ ↦ y) (fun s ω ↦ -H s ω) (fun _ _ _ ↦ 0) := by
  have hint_pred := isStronglyPredictable_integral_Ioc hH.isStronglyPredictable
  refine isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const y,
    stronglyMeasurable_const.sub hint_pred, ?_, fun s ↦ ?_,
    ⟨hH.isStronglyPredictable.neg, fun T ↦ (hH.memLp T).neg⟩,
    fun _ ↦ (brownianIntegrable_const_iff (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const 0⟩, fun s ↦ ?_⟩
  · filter_upwards [hH_cont] with ω hω
    rw [show (fun s : ℝ≥0 ↦ y - ∫ r in Ioc 0 s, H r ω ∂nnvolume) =
        fun s : ℝ≥0 ↦ y - ∫ u in (0 : ℝ)..(s : ℝ), H u.toNNReal ω from
      funext fun s ↦ congrArg (y - ·) (integral_Ioc_nnvolume_eq_intervalIntegral s)]
    exact continuous_const.sub ((intervalIntegral.continuous_primitive (fun a b ↦
      (hω.comp continuous_real_toNNReal).intervalIntegrable a b) 0).comp NNReal.continuous_coe)
  · have hsq := (hH.memLp_timeMeasure s).integrable_sq
    have hm := ((hint_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable (μ := P)
    refine (memLp_const y).sub ((memLp_two_iff_integrable_sq hm).mpr
      ((((by simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry] using
        hsq.integral_prod_right) : Integrable (fun ω ↦ ∫ r in Ioc 0 s, (H r ω) ^ 2 ∂nnvolume) P
        ).const_mul (s : ℝ)).mono' (hm.pow 2) ?_))
    filter_upwards [hsq.prod_left_ae,
      ((hH.memLp_timeMeasure s).integrable one_le_two).prod_left_ae] with ω h1 h2
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have habs : |∫ r in Ioc 0 s, H r ω ∂nnvolume| ≤ ∫ r in Ioc 0 s, |H r ω| ∂nnvolume := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun r ↦ H r ω)
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
      (sq_setIntegral_Ioc_abs_le ((memLp_two_iff_integrable_sq h2.aestronglyMeasurable).mpr h1))
  · filter_upwards [ae_all_iff.mpr fun k ↦
      ((hB k).itoIntegral_zero_indist (hB_cont k)).ae_eq_eval s] with ω h0
    have hsum : ∑ k : κ, (hB k).itoIntegral (fun _ _ ↦ (0 : ℝ)) s ω = 0 :=
      Finset.sum_eq_zero fun k _ ↦ h0 k
    rw [hsum, add_zero, integral_neg, sub_eq_add_neg]

/-! ### 2. Standard-Axiom Integrability, Cauchy Representation, and Parabolic Corollaries -/

/-- Under the regularity and quadratic-growth hypotheses of a classical parabolic Cauchy solution
on $[0, T] \times \mathbb{R}^N$ ($0 \le T$) and a continuous bounded potential $c$, the
Feynman–Kac functional $\omega \mapsto g(Z_t(\omega)) \exp(\int_0^t c(Z_s(\omega))\,\mathrm{d}s)$
of any $L^2$ multidimensional Itô SDE solution $Z$ is $P$-integrable for every $t \ge 0$. -/
theorem integrable_feynmanKac_cauchy {N : ℕ} {b : Euc(N) → Euc(N)}
    {σ : Euc(N) → Matrix (Fin N) κ ℝ} {c g : Euc(N) → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → Euc(N) → ℝ} (hu : IsClassicalParabolicCauchySolution b σ c g T u)
    (hc_cont : Continuous c) (hc_bdd : ∃ C_c : ℝ, 0 ≤ C_c ∧ ∀ z : Euc(N), |c z| ≤ C_c)
    {ξ₀ : Ω → Euc(N)} {Z : ℝ≥0 → Ω → Euc(N)} (hZ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀ Z)
    (t : ℝ≥0) :
    Integrable (fun ω ↦ g (Z t ω) * Real.exp (∫ s in (0 : ℝ)..(t : ℝ), c (Z s.toNNReal ω))) P := by
  obtain ⟨hu_cont, _, _, _, ⟨C_u, _, hCu⟩, _, hu_init⟩ :=
    isClassicalParabolicCauchySolution_iff.mp hu
  obtain ⟨C_c, _, hCc⟩ := hc_bdd; have hg_eq : g = u 0 := funext fun y ↦ (hu_init y).symm
  have hg_cont : Continuous g := hg_eq ▸ hu_cont.comp_continuous
    (continuous_const.prodMk continuous_id) fun _ ↦ ⟨⟨le_rfl, hT⟩, trivial⟩
  have hg_int : Integrable (fun ω ↦ g (Z t ω)) P :=
    (((integrable_const (1 : ℝ)).add ((memLp_two_iff_integrable_sq_norm
      (hZ.memLp t).aestronglyMeasurable).mp (hZ.memLp t))).const_mul C_u).mono'
      (hg_cont.comp_aestronglyMeasurable (hZ.memLp t).aestronglyMeasurable)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, hg_eq]; exact hCu 0 ⟨le_rfl, hT⟩ (Z t ω))
  have hexp_meas : AEStronglyMeasurable (fun ω ↦
      Real.exp (∫ s in (0 : ℝ)..(t : ℝ), c (Z s.toNNReal ω))) P := by
    simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
    exact (Real.continuous_exp.comp_stronglyMeasurable
      (hc_cont.comp_stronglyMeasurable ((hZ.isStronglyPredictable.mono ℱ.predictable_le_prod)
        |>.comp_measurable ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk
          measurable_fst))).integral_prod_right).aestronglyMeasurable
  simpa only [mul_comm (g _)] using hg_int.bdd_mul hexp_meas (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s ↦ c (Z s.toNNReal ω)) fun _ _ ↦ by rw [Real.norm_eq_abs]; exact hCc _))

end PreBrownianHelpers

section FeynmanKacProofHelpers

private lemma fderiv_apply_eq_sum_eucCoordPartial {N : ℕ} (φ : Euc(N) → ℝ) (w v : Euc(N)) :
    fderiv ℝ φ w v = ∑ i : Fin N, v.ofLp i * eucCoordPartial i φ w := by
  conv_lhs => rw [show v = ∑ i : Fin N, v.ofLp i • EuclideanSpace.single i (1 : ℝ) by
    ext i; simp [EuclideanSpace.single, Pi.single_apply]]
  simp [map_sum, map_smul, eucCoordPartial_apply]

private lemma fderiv_eq_sum_eucCoordPartial {N : ℕ} (φ : Euc(N) → ℝ) (w : Euc(N)) :
    fderiv ℝ φ w =
      ∑ i : Fin N, eucCoordPartial i φ w • (EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ) := by
  ext v; simpa [sum_apply, smul_apply, smul_eq_mul, mul_comm] using
    fderiv_apply_eq_sum_eucCoordPartial φ w v

private lemma exists_smooth_time_cutoff {T a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ 2 θ ∧ (∀ r : ℝ, θ r ∈ Ioo 0 T) ∧ ∀ r ∈ Icc a b, θ r = r := by
  let a' : ℝ := a / 2; let b' : ℝ := (b + T) / 2; let m : ℝ := (a + b) / 2
  have ha' : 0 < a' := half_pos ha
  have ha'a : a' < a := by dsimp only [a']; linarith
  have hbb' : b < b' := by dsimp only [b']; linarith
  have hb'T : b' < T := by dsimp only [b']; linarith
  let χ : ℝ → ℝ := fun r ↦
    Real.smoothTransition ((r - a') / (a - a')) * Real.smoothTransition ((b' - r) / (b' - b))
  let θ : ℝ → ℝ := fun r ↦ m + χ r * (r - m)
  refine ⟨θ, contDiff_const.add ((((Real.smoothTransition.contDiff (n := (2 : ℕ∞))).comp
      ((contDiff_id.sub contDiff_const).div_const _)).mul
      ((Real.smoothTransition.contDiff (n := (2 : ℕ∞))).comp
      ((contDiff_const.sub contDiff_id).div_const _))).mul (contDiff_id.sub contDiff_const)),
    fun r ↦ ?_, fun r hr ↦ ?_⟩
  · have hχ_nn : 0 ≤ χ r :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have hχ_le : χ r ≤ 1 :=
      (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hm_oo : m ∈ Ioo a' b' := ⟨by dsimp only [a', m]; linarith, by dsimp only [b', m]; linarith⟩
    rcases le_or_gt r a' with hra' | ha'r
    · have h0 : Real.smoothTransition ((r - a') / (a - a')) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr ha'a).le)
      rw [show θ r = m by simp [θ, χ, h0]]; exact ⟨ha'.trans hm_oo.1, hm_oo.2.trans hb'T⟩
    · rcases le_or_gt b' r with hb'r | hrb'
      · have h0 : Real.smoothTransition ((b' - r) / (b' - b)) = 0 :=
          Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hbb').le)
        rw [show θ r = m by simp [θ, χ, h0]]; exact ⟨ha'.trans hm_oo.1, hm_oo.2.trans hb'T⟩
      · have h1 : θ r - a' = (1 - χ r) * (m - a') + χ r * (r - a') := by dsimp only [θ]; ring
        have h2 : b' - θ r = (1 - χ r) * (b' - m) + χ r * (b' - r) := by dsimp only [θ]; ring
        have hpos₁ : 0 < θ r - a' := h1 ▸ lt_of_lt_of_le (lt_min (sub_pos.mpr hm_oo.1)
          (sub_pos.mpr ha'r)) (by
            nlinarith [min_le_left (m - a') (r - a'), min_le_right (m - a') (r - a'),
              sub_nonneg.mpr hχ_le])
        have hpos₂ : 0 < b' - θ r := h2 ▸ lt_of_lt_of_le (lt_min (sub_pos.mpr hm_oo.2)
          (sub_pos.mpr hrb')) (by
            nlinarith [min_le_left (b' - m) (b' - r), min_le_right (b' - m) (b' - r),
              sub_nonneg.mpr hχ_le])
        exact ⟨by linarith, by linarith⟩
  · have h1 : Real.smoothTransition ((r - a') / (a - a')) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr ha'a)).mpr (by linarith [hr.1]))
    have h2 : Real.smoothTransition ((b' - r) / (b' - b)) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hbb')).mpr (by linarith [hr.2]))
    simp [θ, χ, h1, h2]

private lemma isSpaceTimeC12_comp_time {N : ℕ} {T : ℝ} {u : ℝ → Euc(N) → ℝ} {θ : ℝ → ℝ}
    (hu_cd : ∀ r ∈ Ioc 0 T, ContDiff ℝ 2 (u r))
    (hu_dt : ∀ r ∈ Ioc 0 T, ∀ w : Euc(N), DifferentiableAt ℝ (fun s ↦ u s w) r)
    (hu_dt_cont : ContinuousOn (fun p : ℝ × Euc(N) ↦ deriv (fun s ↦ u s p.2) p.1)
      (Ioc 0 T ×ˢ univ))
    (hu_dx_cont : ∀ i : Fin N, ContinuousOn (fun p : ℝ × Euc(N) ↦ eucCoordPartial i (u p.1) p.2)
      (Ioc 0 T ×ˢ univ))
    (hu_dx2_cont : ∀ i j : Fin N, ContinuousOn
      (fun p : ℝ × Euc(N) ↦ eucCoordPartial i (eucCoordPartial j (u p.1)) p.2) (Ioc 0 T ×ˢ univ))
    (hθ_cd : ContDiff ℝ 2 θ) (hθ_mem : ∀ r : ℝ, θ r ∈ Ioo 0 T) (t : ℝ) :
    IsSpaceTimeC12 (fun s w ↦ u (θ (t - s)) w) := by
  let F : ℝ → Euc(N) → ℝ := fun s w ↦ u (θ (t - s)) w
  have hpull {f : ℝ × Euc(N) → ℝ} (hf : ContinuousOn f (Ioc 0 T ×ˢ univ)) :
      Continuous (fun p : ℝ × Euc(N) ↦ f (θ (t - p.1), p.2)) :=
    continuous_iff_continuousAt.mpr fun p ↦ (hf.continuousAt (Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hθ_mem _, trivial⟩)
      (prod_mono Ioo_subset_Ioc_self Subset.rfl))).comp
      ((hθ_cd.continuous.comp (continuous_const.sub continuous_fst)).prodMk
        continuous_snd).continuousAt
  have hθ_sub_deriv (s : ℝ) : HasDerivAt (fun τ : ℝ ↦ θ (t - τ)) (-deriv θ (t - s)) s := by
    have hsub : HasDerivAt (fun τ : ℝ ↦ t - τ) (-1) s := by
      have hd := (hasDerivAt_const s t).sub (hasDerivAt_id s)
      rw [zero_sub] at hd; exact hd.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    simpa only [Function.comp_def, mul_neg_one] using
      ((hθ_cd.differentiable two_ne_zero) (t - s)).hasDerivAt.comp s hsub
  have hF_deriv (w : Euc(N)) (s : ℝ) :
      HasDerivAt (fun τ ↦ F τ w)
        (deriv (fun r ↦ u r w) (θ (t - s)) * (-deriv θ (t - s))) s :=
    ((hu_dt (θ (t - s)) ⟨(hθ_mem _).1, (hθ_mem _).2.le⟩ w).hasDerivAt.comp s
      (hθ_sub_deriv s)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  have hfd2_eq (r : ℝ) (hr : r ∈ Ioc 0 T) (w : Euc(N)) :
      fderiv ℝ (fun y ↦ fderiv ℝ (u r) y) w =
        ∑ i : Fin N, (∑ j : Fin N, eucCoordPartial j (eucCoordPartial i (u r)) w •
          (EuclideanSpace.proj j : Euc(N) →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ) := by
    rw [show (fun y ↦ fderiv ℝ (u r) y) = fun y ↦ ∑ i : Fin N, eucCoordPartial i (u r) y •
        (EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ) from funext (fderiv_eq_sum_eucCoordPartial (u r))]
    have hdiff_dx (i : Fin N) : Differentiable ℝ (eucCoordPartial i (u r)) := by
      rw [show eucCoordPartial i (u r) = fun y ↦ (fderiv ℝ (u r) y) (EuclideanSpace.single i 1)
          from funext fun y ↦ eucCoordPartial_apply i (u r) y]
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
        ((hu_cd r hr).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).differentiable
          one_ne_zero
    have hsum_deriv : HasFDerivAt (fun y ↦ ∑ i : Fin N, eucCoordPartial i (u r) y •
          (EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ))
        (∑ i : Fin N, (fderiv ℝ (eucCoordPartial i (u r)) w).smulRight
          (EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ)) w :=
      HasFDerivAt.fun_sum fun i _ ↦
        (hdiff_dx i w).hasFDerivAt.smul_const (EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ)
    rw [hsum_deriv.fderiv]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [fderiv_eq_sum_eucCoordPartial]
  refine (isSpaceTimeC12_iff F).mpr ⟨fun w s ↦ (hF_deriv w s).differentiableAt, ?_,
    fun s ↦ hu_cd (θ (t - s)) ⟨(hθ_mem _).1, (hθ_mem _).2.le⟩, ?_, ?_⟩
  · rw [show (Function.uncurry fun s w ↦ deriv (fun τ ↦ F τ w) s) = fun p : ℝ × Euc(N) ↦
        deriv (fun r ↦ u r p.2) (θ (t - p.1)) * (-deriv θ (t - p.1)) from
      funext fun p ↦ (hF_deriv p.2 p.1).deriv]
    exact (hpull hu_dt_cont).mul
      (((hθ_cd.continuous_deriv (by norm_num)).comp (continuous_const.sub continuous_fst)).neg)
  · rw [show (Function.uncurry fun s w ↦ fderiv ℝ (F s) w) = fun p : ℝ × Euc(N) ↦
        ∑ i : Fin N, eucCoordPartial i (u (θ (t - p.1))) p.2 •
          (EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ) from
      funext fun p ↦ fderiv_eq_sum_eucCoordPartial (u (θ (t - p.1))) p.2]
    exact continuous_finsetSum Finset.univ fun i _ ↦ (hpull (hu_dx_cont i)).smul continuous_const
  · rw [show (Function.uncurry fun s w ↦ fderiv ℝ (fun y ↦ fderiv ℝ (F s) y) w) =
        fun p : ℝ × Euc(N) ↦ ∑ i : Fin N,
          (∑ j : Fin N, eucCoordPartial j (eucCoordPartial i (u (θ (t - p.1)))) p.2 •
            (EuclideanSpace.proj j : Euc(N) →L[ℝ] ℝ)).smulRight
            (EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ) from
      funext fun p ↦ hfd2_eq (θ (t - p.1)) ⟨(hθ_mem _).1, (hθ_mem _).2.le⟩ p.2]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    let S : (Euc(N) →L[ℝ] ℝ) →L[ℝ] (Euc(N) →L[ℝ] Euc(N) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Euc(N)) (Euc(N) →L[ℝ] ℝ)).flip
        (EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ)
    exact S.continuous.comp (continuous_finsetSum Finset.univ fun j _ ↦
      (hpull (hu_dx2_cont j i)).smul continuous_const)

private lemma clean_sde_solution_Iic
    {κ : Type*} [Fintype κ] {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {b : Euc(N) → Euc(N)} (hb_cont : Continuous b)
    {σ : Euc(N) → Matrix (Fin N) κ ℝ} (hσ_cont : Continuous σ)
    {z : Euc(N)} {Z : ℝ≥0 → Ω → Euc(N)}
    (hZ : IsMultiItoSDESolution ℱ B P
      (fun k ↦ hB.coord_isFilteredPreBrownianReal k) b σ (fun _ ↦ z) Z)
    (t : ℝ≥0) :
    ∃ Z' : ℝ≥0 → Ω → Euc(N),
      Adapted (ℱ.ambientNullAugmentation P) Z' ∧
      IsStronglyPredictable (ℱ.ambientNullAugmentation P) Z' ∧
      (∀ ω, Continuous (fun s ↦ Z' s ω)) ∧
      (∀ ω, Z' 0 ω = z) ∧
      Z' ≡ᵐ[P] Z ∧
      ∀ᵐ ω ∂P, ∀ s ≤ t, ∀ i : Fin N,
        (Z' s ω).ofLp i = (Z' 0 ω).ofLp i +
          multiLocalItoIntegral hB.ambientNullAugmentation
            (fun k r ω' ↦ σ (Z' r ω') i k) s ω +
          ∫ r in Iic s, (b (Z' r ω)).ofLp i ∂nnvolume := by
  classical
  let ℱ' := ℱ.ambientNullAugmentation P
  let hB' := hB.ambientNullAugmentation
  have hZ_ad : Adapted ℱ Z := fun s ↦ (hZ.isStronglyPredictable.stronglyAdapted s).measurable
  obtain ⟨Z₀, hZ₀_ad, hZ₀_cont, hZ₀_eq⟩ :=
    exists_continuous_adapted_ambientNullAugmentation hZ_ad hZ.ae_continuous
  let Z' : ℝ≥0 → Ω → Euc(N) := fun s ω ↦ if Z₀ 0 ω = z then Z₀ s ω else z
  have hS_meas : MeasurableSet[ℱ' 0] {ω | Z₀ 0 ω = z} :=
    (hZ₀_ad 0) (MeasurableSet.singleton z)
  have hZ'_ad : Adapted ℱ' Z' := fun s ↦
    (hZ₀_ad s).ite (ℱ'.mono (zero_le : 0 ≤ s) _ hS_meas) measurable_const
  have hZ'_cont (ω : Ω) : Continuous (fun s ↦ Z' s ω) := by
    dsimp only [Z']; split_ifs; exacts [hZ₀_cont ω, continuous_const]
  have hZ'_pred : IsStronglyPredictable ℱ' Z' :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun s ↦ (hZ'_ad s).stronglyMeasurable) hZ'_cont
  have hZ'_zero (ω : Ω) : Z' 0 ω = z := by dsimp only [Z']; split_ifs with h; exacts [h, rfl]
  have hZ'_eq : Z' ≡ᵐ[P] Z := by
    filter_upwards [hZ₀_eq, hZ.zero_ae_eq hB_cont] with ω hω h0 s
    simp [Z', (hω 0).trans h0, hω s]
  have hσ_loc (i : Fin N) (k : κ) :
      LocallyBrownianIntegrable ℱ' P (fun r ω' ↦ σ (Z' r ω') i k) := by
    refine StronglyAdapted.locallyBrownianIntegrable_of_continuous (fun r ↦ ?_) (fun ω ↦ ?_)
    · let : MeasurableSpace Ω := ℱ' r
      exact (((continuous_apply k).comp ((continuous_apply i).comp hσ_cont)).measurable.comp
        (hZ'_ad r)).stronglyMeasurable
    · exact ((continuous_apply k).comp ((continuous_apply i).comp hσ_cont)).comp (hZ'_cont ω)
  have hσ_orig_loc (i : Fin N) (k : κ) :
      LocallyBrownianIntegrable ℱ P (fun r ω' ↦ σ (Z r ω') i k) :=
    ((hZ.coord i).brownianIntegrable_diff k).locallyBrownianIntegrable
  have hσ_congr (i : Fin N) (k : κ) :
      (hB'.coord_isFilteredPreBrownianReal k).localItoIntegral (fun r ω' ↦ σ (Z' r ω') i k) ≡ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun r ω' ↦ σ (Z r ω') i k) :=
    ((hB'.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hB_cont k) (hσ_loc i k)
      (locallyBrownianIntegrable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ)
        (hσ_orig_loc i k)).isStronglyPredictable
      (fun _ ↦ hZ'_eq.mono fun ω hω ↦ .of_forall fun s ↦ by rw [hω s])).trans
      (((hB.coord_isFilteredPreBrownianReal k).localItoIntegral_ambientNullAugmentation_indist
        (hB_cont k) (hσ_orig_loc i k)).trans
      ((hB.coord_isFilteredPreBrownianReal k).localItoIntegral_eq_itoIntegral_indist (hB_cont k)
        ((hZ.coord i).brownianIntegrable_diff k)))
  have hfixed (s : ℝ≥0) (i : Fin N) : (fun ω ↦ (Z' s ω).ofLp i) =ᵐ[P] fun ω ↦
      (Z' 0 ω).ofLp i + multiLocalItoIntegral hB' (fun k r ω' ↦ σ (Z' r ω') i k) s ω +
        ∫ r in Iic s, (b (Z' r ω)).ofLp i ∂nnvolume := by
    filter_upwards [hZ.ae_eq_coord i s, hZ'_eq,
      ae_all_iff.mpr fun k ↦ (hσ_congr i k).ae_eq_eval s] with ω hcoord hZω hσω
    rw [hZω s, hZ'_zero ω, hcoord, integral_Ioc_nnvolume_eq_intervalIntegral]
    have hdrift : ∫ r in (0 : ℝ)..(s : ℝ), (b (Z r.toNNReal ω)).ofLp i =
        ∫ r in Iic s, (b (Z' r ω)).ofLp i ∂nnvolume := by
      rw [← integral_Ioc_nnvolume_eq_intervalIntegral (f := fun r ↦ (b (Z r ω)).ofLp i) s,
        restrict_Iic_nnvolume]
      exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by rw [hZω r]
    have hdiff : multiLocalItoIntegral hB' (fun k r ω' ↦ σ (Z' r ω') i k) s ω = ∑ k : κ,
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun r ω' ↦ σ (Z r ω') i k) s ω := by
      simp only [multiLocalItoIntegral_apply]; exact Finset.sum_congr rfl fun k _ ↦ hσω k
    rw [hdiff, hdrift]; ring
  refine ⟨Z', hZ'_ad, hZ'_pred, hZ'_cont, hZ'_zero, hZ'_eq, ?_⟩
  have hall_i (i : Fin N) : ∀ᵐ ω ∂P, ∀ s ≤ t, (Z' s ω).ofLp i = (Z' 0 ω).ofLp i +
      multiLocalItoIntegral hB' (fun k r ω' ↦ σ (Z' r ω') i k) s ω +
      ∫ r in Iic s, (b (Z' r ω)).ofLp i ∂nnvolume := by
    have hLc : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ (Z' s ω).ofLp i) (Icc 0 t) :=
      .of_forall fun ω ↦ ((EuclideanSpace.proj i).continuous.comp (hZ'_cont ω)).continuousOn
    have hRc : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ (Z' 0 ω).ofLp i +
        multiLocalItoIntegral hB' (fun k r ω' ↦ σ (Z' r ω') i k) s ω +
        ∫ r in Iic s, (b (Z' r ω)).ofLp i ∂nnvolume) (Icc 0 t) := by
      filter_upwards [hB'.ae_continuous_multiLocalItoIntegral hB_cont (hσ_loc i)] with ω hM
      have hb_cont_i : Continuous (fun r : ℝ≥0 ↦ (b (Z' r ω)).ofLp i) :=
        (EuclideanSpace.proj i).continuous.comp (hb_cont.comp (hZ'_cont ω))
      have hI_cont : Continuous (fun s : ℝ≥0 ↦ ∫ r in Ioc 0 s, (b (Z' r ω)).ofLp i ∂nnvolume) :=
        continuous_integral_Ioc_of_forall_integrable fun T' ↦
          hb_cont_i.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      simp_rw [restrict_Iic_nnvolume]; exact (continuous_const.add hM).add hI_cont |>.continuousOn
    exact ae_forall_Iic_of_rat_and_T hLc hRc (hfixed t i) (hfixed 0 i) fun q hq ↦ hfixed ⟨q, hq.1⟩ i
  filter_upwards [ae_all_iff.mpr hall_i] with ω hω s hs i; exact hω i s hs

private lemma integrable_feynmanKac_sup_majorant
    {κ : Type*} [Fintype κ] {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hB : ∀ k : κ, IsFilteredPreBrownianReal ℱ (B k) P}
    (hB_cont : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {b : Euc(N) → Euc(N)} {σ : Euc(N) → Matrix (Fin N) κ ℝ}
    {z : Euc(N)} {Z Z' : ℝ≥0 → Ω → Euc(N)}
    (hZ : IsMultiItoSDESolution ℱ B P hB b σ (fun _ ↦ z) Z)
    (hZ'_eq : Z' ≡ᵐ[P] Z) (C_u C_c : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ C_u * (1 + ∑ i : Fin N,
      (sSup ((fun r ↦ |(Z' r ω).ofLp i|) '' Icc 0 t)) ^ 2) * Real.exp (C_c * (t : ℝ))) P := by
  have hS_int (i : Fin N) :
      Integrable (fun ω ↦ (sSup ((fun r ↦ |(Z' r ω).ofLp i|) '' Icc 0 t)) ^ 2) P := by
    refine ((hZ.coord i).memLp_sSup_abs_Icc hB_cont t).integrable_sq.congr ?_
    filter_upwards [hZ'_eq] with ω hω
    have heq : ((fun r ↦ |(Z r ω).ofLp i|) '' Icc 0 t) =
        (fun r ↦ |(Z' r ω).ofLp i|) '' Icc 0 t := by
      ext y; simp only [mem_image]
      exact ⟨fun ⟨r, hr, hy⟩ ↦ ⟨r, hr, by rw [hω r, hy]⟩,
        fun ⟨r, hr, hy⟩ ↦ ⟨r, hr, by rw [← hω r, hy]⟩⟩
    rw [heq]
  exact ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun i _ ↦
    hS_int i)).const_mul C_u |>.mul_const _

private lemma feynman_kac_ball_exit_stop_eq
    {κ : Type*} [Fintype κ] {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {σ : Euc(N) → Matrix (Fin N) κ ℝ} (hσ_cont : Continuous σ)
    {C_c : ℝ} {z : Euc(N)} {Z' : ℝ≥0 → Ω → Euc(N)}
    (hZ'_ad : Adapted (ℱ.ambientNullAugmentation P) Z')
    (hZ'_cont : ∀ ω, Continuous (fun s ↦ Z' s ω)) (hZ'_zero : ∀ ω, Z' 0 ω = z)
    {A : ℝ≥0 → Ω → ℝ} (hA_pred : IsStronglyPredictable (ℱ.ambientNullAugmentation P) A)
    (hA_cont : ∀ ω, Continuous (fun s ↦ A s ω))
    (hA_le : ∀ {r S : ℝ≥0}, r ≤ S → ∀ ω, A r ω ≤ C_c * (S : ℝ))
    {F : ℝ → Euc(N) → ℝ} (hF : IsSpaceTimeC12 F)
    {M D : ℝ≥0 → Ω → ℝ} (hM_ad : StronglyAdapted (ℱ.ambientNullAugmentation P) M)
    (hM_cont : ∀ ω, Continuous (fun r ↦ M r ω)) (hD_cont : ∀ ω, Continuous (fun r ↦ D r ω))
    {t s₀ s₁ : ℝ≥0} (hs₀₁ : s₀ < s₁) (hs₁ : s₁ < t) (hD_zero : ∀ r ∈ Ioc s₀ s₁, ∀ ω, D r ω = 0)
    {W_max : Ω → ℝ} (hW_int : Integrable W_max P) (hM_bound : ∀ u₀ ≤ t, ∀ ω, |M u₀ ω| ≤ W_max ω)
    (hito_M : ∀ᵐ ω ∂P, ∀ r ≤ t, M r ω - M 0 ω =
      multiLocalItoIntegral hB.ambientNullAugmentation
        (fun k r ω' ↦ Real.exp (A r ω') *
          ∑ i : Fin N, spaceTimeGradCoord F i (r : ℝ) (Z' r ω') * σ (Z' r ω') i k) r ω +
        ∫ v in Iic r, D v ω ∂nnvolume)
    {R : ℝ} (hzR : z ∈ Metric.ball 0 R) :
    let τ := firstExitTime Z' (Metric.ball (0 : Euc(N)) R)
    ∫ ω, stoppedProcess M τ s₁ ω ∂P = ∫ ω, stoppedProcess M τ s₀ ω ∂P := by
  intro τ; let ℱ' := ℱ.ambientNullAugmentation P; let hB' := hB.ambientNullAugmentation
  let H : κ → ℝ≥0 → Ω → ℝ := fun k r ω' ↦ Real.exp (A r ω') *
    ∑ i : Fin N, spaceTimeGradCoord F i (r : ℝ) (Z' r ω') * σ (Z' r ω') i k
  have hτ : IsStoppingTime ℱ' τ :=
    Adapted.isStoppingTime_firstExitTime hZ'_ad hZ'_cont Metric.isOpen_ball
  have hH_loc (k : κ) : LocallyBrownianIntegrable ℱ' P (H k) :=
    StronglyAdapted.locallyBrownianIntegrable_of_continuous (fun r ↦ by
      let : MeasurableSpace Ω := ℱ' r
      have hη_sm : StronglyMeasurable[ℱ' r] (fun ω' ↦
          ∑ i : Fin N, spaceTimeGradCoord F i (r : ℝ) (Z' r ω') * σ (Z' r ω') i k) :=
        Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          ((((hF.continuous_spaceTimeGradCoord i).comp
            (continuous_const.prodMk continuous_id)).measurable.comp (hZ'_ad r)).mul
            (((continuous_apply k).comp ((continuous_apply i).comp hσ_cont)).measurable.comp
              (hZ'_ad r))).stronglyMeasurable
      exact ((Real.continuous_exp.measurable.comp (hA_pred.stronglyAdapted r).measurable).mul
        hη_sm.measurable).stronglyMeasurable)
      (fun ω ↦ (Real.continuous_exp.comp (hA_cont ω)).mul
        (continuous_finsetSum Finset.univ fun i _ ↦
          ((hF.continuous_spaceTimeGradCoord i).comp
            (NNReal.continuous_coe.prodMk (hZ'_cont ω))).mul
            (((continuous_apply k).comp ((continuous_apply i).comp hσ_cont)).comp (hZ'_cont ω))))
  let H_R : κ → ℝ≥0 → Ω → ℝ := fun k r ω' ↦ if (r : WithTop ℝ≥0) ≤ τ ω' then H k r ω' else 0
  have hH_R_bi (k : κ) : BrownianIntegrable ℱ' P (H_R k) := by
    have hH_R_loc : LocallyBrownianIntegrable ℱ' P (H_R k) := (hH_loc k).ite_le hτ
    refine ⟨hH_R_loc.isStronglyPredictable, fun S ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
    have hK_ball : IsCompact (Metric.closedBall (0 : Euc(N)) R) :=
      let : ProperSpace (Euc(N)) := FiniteDimensional.proper ℝ (Euc(N)); isCompact_closedBall 0 R
    have hcomp_grad (i : Fin N) : ∃ G_i : ℝ, 0 ≤ G_i ∧
        ∀ r ∈ Icc (0 : ℝ≥0) S, ∀ w ∈ Metric.closedBall (0 : Euc(N)) R,
          |spaceTimeGradCoord F i (r : ℝ) w| ≤ G_i := by
      obtain ⟨G_i, hG_i⟩ := (isCompact_Icc.prod hK_ball).exists_bound_of_continuousOn
        (hF.continuous_spaceTimeGradCoord i).continuousOn
      exact ⟨max 0 G_i, le_max_left _ _, fun r hr w hw ↦
        (Real.norm_eq_abs _ ▸ hG_i (r, w) ⟨⟨r.coe_nonneg, NNReal.coe_le_coe.mpr hr.2⟩, hw⟩).trans
          (le_max_right _ _)⟩
    choose G_b hG_nn hG_b using hcomp_grad
    have hσ_bd (i : Fin N) : ∃ S_i : ℝ, 0 ≤ S_i ∧
        ∀ w ∈ Metric.closedBall (0 : Euc(N)) R, |σ w i k| ≤ S_i := by
      obtain ⟨S_i, hS_i⟩ := hK_ball.exists_bound_of_continuousOn
        ((continuous_apply k).comp ((continuous_apply i).comp hσ_cont)).continuousOn
      exact ⟨max 0 S_i, le_max_left _ _,
        fun w hw ↦ (Real.norm_eq_abs _ ▸ hS_i w hw).trans (le_max_right _ _)⟩
    choose S_b hS_nn hS_b using hσ_bd
    let K_bound : ℝ := Real.exp (C_c * (S : ℝ)) * ∑ i : Fin N, G_b i * S_b i
    have hsm := (hH_R_loc.isStronglyPredictable.mono
      ℱ'.predictable_le_prod).aestronglyMeasurable (μ := (nnvolume.restrict (Ioc 0 S)).prod P)
    have hfin_m : IsFiniteMeasure (nnvolume.restrict (Ioc 0 S)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    refine MemLp.of_bound hsm K_bound ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ioc)] with ⟨r, ω'⟩ hr
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, H_R]
    split_ifs with hle
    · have hZ'_mem : Z' r ω' ∈ Metric.closedBall (0 : Euc(N)) R :=
        Metric.isClosed_closedBall.closure_subset_iff.mpr Metric.ball_subset_closedBall
          (mem_closure_of_le_firstExitTime (hZ'_cont ω')
            (subset_closure (by rw [hZ'_zero ω']; exact hzR)) hle)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (Real.exp_le_exp.mpr (hA_le hr.2 ω')) ((abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hG_b i r ⟨zero_le, hr.2⟩ (Z' r ω') hZ'_mem)
            (hS_b i (Z' r ω') hZ'_mem) (abs_nonneg _) (hG_nn i)))
        (abs_nonneg _) (Real.exp_pos _).le
    · rw [abs_zero]
      exact mul_nonneg (Real.exp_pos _).le (sum_nonneg fun i _ ↦ mul_nonneg (hG_nn i) (hS_nn i))
  have hstop_diff :
      (fun ω ↦ stoppedProcess M τ s₁ ω - stoppedProcess M τ s₀ ω) =ᵐ[P]
      fun ω ↦ stoppedProcess (multiLocalItoIntegral hB' H) τ s₁ ω -
        stoppedProcess (multiLocalItoIntegral hB' H) τ s₀ ω := by
    filter_upwards [hito_M] with ω hω
    rcases lt_or_ge (τ ω) (s₀ : WithTop ℝ≥0) with hlt0 | hge0
    · have hlt1 : τ ω < (s₁ : WithTop ℝ≥0) := hlt0.trans (WithTop.coe_lt_coe.mpr hs₀₁)
      rw [stoppedProcess_eq_of_ge hlt1.le, stoppedProcess_eq_of_ge hlt0.le, sub_self,
        stoppedProcess_eq_of_ge hlt1.le, stoppedProcess_eq_of_ge hlt0.le, sub_self]
    · have hs₀t : s₀ ≤ t := hs₀₁.le.trans hs₁.le
      have hD_int_ω : IntegrableOn (fun v ↦ D v ω) (Iic t) nnvolume :=
        (hD_cont ω).continuousOn.integrableOn_Icc.mono_set fun _ hx ↦ ⟨zero_le, hx⟩
      have heval (u₁ : ℝ≥0) (hu₁₀ : s₀ ≤ u₁) (hu₁₁ : u₁ ≤ s₁) :
          M u₁ ω - M s₀ ω =
            multiLocalItoIntegral hB' H u₁ ω - multiLocalItoIntegral hB' H s₀ ω := by
        have h1 := hω u₁ (hu₁₁.trans hs₁.le); have h0 := hω s₀ hs₀t
        have hIic : (∫ v in Iic u₁, D v ω ∂nnvolume) - ∫ v in Iic s₀, D v ω ∂nnvolume = 0 := by
          rw [restrict_Iic_nnvolume, restrict_Iic_nnvolume, ← Ioc_union_Ioc_eq_Ioc zero_le hu₁₀,
            setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 s₀)
              (h2 : _ ∈ Ioc s₀ u₁) ↦ h1.2.not_gt h2.1) measurableSet_Ioc
              (hD_int_ω.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hs₀t)))
              (hD_int_ω.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr
                (hu₁₁.trans hs₁.le)))), add_sub_cancel_left]
          exact setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ hD_zero v ⟨hv.1, hv.2.trans hu₁₁⟩ ω
        dsimp only [H] at h1 h0 hIic ⊢; linarith
      rw [stoppedProcess_eq_of_le hge0, stoppedProcess_eq_of_le (τ := τ) hge0]
      rcases le_or_gt (s₁ : WithTop ℝ≥0) (τ ω) with hle1 | hgt1
      · rw [stoppedProcess_eq_of_le hle1, stoppedProcess_eq_of_le hle1]
        exact heval s₁ hs₀₁.le le_rfl
      · cases hτ_val : τ ω with
        | top => exact absurd (hτ_val ▸ hgt1) (not_lt_of_ge le_top)
        | coe u₁ =>
          have hu₁₁ : u₁ ≤ s₁ := (WithTop.coe_lt_coe.mp (hτ_val ▸ hgt1)).le
          rw [stoppedProcess_eq_of_ge (hτ_val ▸ WithTop.coe_le_coe.mpr hu₁₁),
            stoppedProcess_eq_of_ge (τ := τ) (hτ_val ▸ WithTop.coe_le_coe.mpr hu₁₁),
            show (τ ω).untopA = u₁ by rw [hτ_val]; rfl]
          exact heval u₁ (WithTop.coe_le_coe.mp (hτ_val ▸ hge0)) hu₁₁
  have hI_ae (s : ℝ≥0) :
      stoppedProcess (multiLocalItoIntegral hB' H) τ s =ᵐ[P] indepMultiIto hB' H_R s :=
    ((hB'.stoppedProcess_multiLocalItoIntegral_indist hB_cont hH_loc hτ).trans
      (hB'.multiLocalItoIntegral_eq_indepMultiIto_indist hB_cont hH_R_bi)).ae_eq_eval s
  have hstop_zero (s : ℝ≥0) : ∫ ω, stoppedProcess (multiLocalItoIntegral hB' H) τ s ω ∂P = 0 := by
    rw [integral_congr_ae (hI_ae s)]; exact hB'.integral_indepMultiIto_eq_zero hB_cont hH_R_bi s
  have hstop_int (s : ℝ≥0) (hs : s ≤ t) : Integrable (stoppedProcess M τ s) P := by
    refine hW_int.mono' ((((hM_ad.isStronglyPredictable_of_continuous hM_cont
      |>.isStronglyProgressive).stoppedProcess hτ).stronglyAdapted s).mono
      (ℱ'.le s)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    rcases lt_or_ge (τ ω) (s : WithTop ℝ≥0) with hlt | hle
    · cases hτ_val : τ ω with
      | top => exact absurd (hτ_val ▸ hlt) (not_lt_of_ge le_top)
      | coe u =>
        rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u by rw [hτ_val]; rfl]
        exact hM_bound u ((WithTop.coe_lt_coe.mp (hτ_val ▸ hlt)).le.trans hs) ω
    · rw [stoppedProcess_eq_of_le hle]; exact hM_bound s hs ω
  have hI_int (s : ℝ≥0) : Integrable (stoppedProcess (multiLocalItoIntegral hB' H) τ s) P :=
    ((hB'.memLp_indepMultiIto hB_cont hH_R_bi s).integrable one_le_two).congr (hI_ae s).symm
  have hdiff_eq0 : ∫ ω, (stoppedProcess M τ s₁ ω - stoppedProcess M τ s₀ ω) ∂P = 0 := by
    rw [integral_congr_ae hstop_diff, integral_sub (hI_int s₁) (hI_int s₀),
      hstop_zero s₁, hstop_zero s₀, sub_zero]
  rw [integral_sub (hstop_int s₁ hs₁.le) (hstop_int s₀ (hs₀₁.le.trans hs₁.le)),
    sub_eq_zero] at hdiff_eq0
  exact hdiff_eq0

end FeynmanKacProofHelpers

/-- Freidlin–Karatzas–Shreve parabolic Feynman–Kac Cauchy representation: if $u$ is a classical
$C^{1,2}((0, T] \times \mathbb{R}^N) \cap C([0, T] \times \mathbb{R}^N)$ solution of
$\partial_t u = \mathcal{L}_{b,\sigma,c} u$ with quadratic spatial growth and initial datum
$u(0, \cdot) = g$, where $(b, \sigma)$ are globally Lipschitz and $c$ is continuous and bounded,
then for any $L^2$ multidimensional Itô SDE solution $Z$ starting from $z \in \mathbb{R}^N$ driven
by mutually independent continuous filtered Brownian motions and every $t \in [0, T]$, the
expectation of the Feynman–Kac functional equals $u(t, z)$.

Established via smooth time reparametrization, multidimensional space-time Itô's formula applied
to $u(t - s, Z_s)\exp(\int_0^s c(Z_r)\,\mathrm{d}r)$, ball-exit localization, and
quadratic-growth dominated convergence. -/
theorem freidlin_feynman_kac_cauchy
    {κ : Type*} [Fintype κ] {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {σ : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) κ ℝ} {c g : EuclideanSpace ℝ (Fin N) → ℝ}
    {T : ℝ} (hT : 0 < T) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsClassicalParabolicCauchySolution b σ c g T u)
    (hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ z₂ : EuclideanSpace ℝ (Fin N), ‖b z₁ - b z₂‖ ≤ L * ‖z₁ - z₂‖ ∧
      ∀ i : Fin N, ∀ k : κ, |σ z₁ i k - σ z₂ i k| ≤ L * ‖z₁ - z₂‖)
    (hc_cont : Continuous c)
    (hc_bdd : ∃ C_c : ℝ, 0 ≤ C_c ∧ ∀ z : EuclideanSpace ℝ (Fin N), |c z| ≤ C_c)
    {z : EuclideanSpace ℝ (Fin N)} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    (hZ : IsMultiItoSDESolution ℱ B P
      (fun k ↦ hB.coord_isFilteredPreBrownianReal k) b σ (fun _ ↦ z) Z)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    u (t : ℝ) z = ∫ ω, g (Z t ω) * Real.exp (∫ s in (0 : ℝ)..(t : ℝ), c (Z s.toNNReal ω)) ∂P := by
  obtain ⟨hu_cont, hu_cd, hu_dt, ⟨hu_dt_cont, hu_dx_cont, hu_dx2_cont⟩,
    ⟨C_u, hCu_nn, hCu⟩, hu_pde, hu_init⟩ := isClassicalParabolicCauchySolution_iff.mp hu
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · simp only [NNReal.coe_zero, hu_init z, intervalIntegral.integral_same, Real.exp_zero, mul_one]
    have hae : (fun ω ↦ g (Z 0 ω)) =ᵐ[P] fun _ ↦ g z :=
      (hZ.zero_ae_eq hB_cont).mono fun ω hω ↦ congrArg g hω
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  obtain ⟨L, hL_nn, hlip_all⟩ := hlip; obtain ⟨C_c, hCc_nn, hCc⟩ := hc_bdd
  have hb_cont : Continuous b := (LipschitzWith.of_dist_le' (K := L) fun x₁ x₂ ↦ by
    simpa only [dist_eq_norm] using (hlip_all x₁ x₂).1).continuous
  have hσ_cont : Continuous σ := continuous_pi fun i ↦ continuous_pi fun k ↦
    (LipschitzWith.of_dist_le' (K := L) fun x₁ x₂ ↦ by
      simpa only [Real.dist_eq, dist_eq_norm,
        Real.norm_eq_abs] using (hlip_all x₁ x₂).2 i k).continuous
  obtain ⟨Z', hZ'_ad, hZ'_pred, hZ'_cont, hZ'_zero, hZ'_eq, hZ'_sde⟩ :=
    clean_sde_solution_Iic hB hB_cont hb_cont hσ_cont hZ t
  let ℱ' := ℱ.ambientNullAugmentation P; let hB' := hB.ambientNullAugmentation
  let A : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∫ r in Ioc 0 s, c (Z' r ω) ∂nnvolume
  have hA_pred : IsStronglyPredictable ℱ' A :=
    isStronglyPredictable_integral_Ioc (hc_cont.comp_stronglyMeasurable hZ'_pred)
  have hcZ'_cont (ω : Ω) : Continuous (fun r ↦ c (Z' r ω)) := hc_cont.comp (hZ'_cont ω)
  have hA_cont (ω : Ω) : Continuous (fun s ↦ A s ω) :=
    continuous_integral_Ioc_of_forall_integrable fun T' ↦
      (hcZ'_cont ω).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hA_eq (ω : Ω) (s : ℝ≥0) : A s ω = A 0 ω + ∫ r in Iic s, c (Z' r ω) ∂nnvolume := by
    rw [show A 0 ω = 0 by simp [A], zero_add, restrict_Iic_nnvolume]
  have hA_le {r S : ℝ≥0} (hr : r ≤ S) (ω : Ω) : A r ω ≤ C_c * (S : ℝ) := by
    have h1 : A r ω ≤ ∫ _ in Ioc 0 r, C_c ∂nnvolume :=
      setIntegral_mono_on ((hcZ'_cont ω).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
        measurableSet_Ioc fun v _ ↦ (le_abs_self _).trans (hCc _)
    rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
      smul_eq_mul, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr) hCc_nn)
  let W_max : Ω → ℝ := fun ω ↦ C_u * (1 + ∑ i : Fin N,
    (sSup ((fun r ↦ |(Z' r ω).ofLp i|) '' Icc 0 t)) ^ 2) * Real.exp (C_c * (t : ℝ))
  have hW_int : Integrable W_max P := integrable_feynmanKac_sup_majorant hB_cont hZ hZ'_eq C_u C_c t
  have hW_bound (r : ℝ) (hr : r ∈ Icc 0 T) (u₀ : ℝ≥0) (hu₀ : u₀ ≤ t) (ω : Ω) :
      |u r (Z' u₀ ω) * Real.exp (A u₀ ω)| ≤ W_max ω := by
    have hZ'_le : ‖Z' u₀ ω‖ ^ 2 ≤
        ∑ i : Fin N, (sSup ((fun v ↦ |(Z' v ω).ofLp i|) '' Icc 0 t)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hbdd : BddAbove ((fun v ↦ |(Z' v ω).ofLp i|) '' Icc 0 t) :=
        (isCompact_Icc.image (continuous_abs.comp ((EuclideanSpace.proj i).continuous.comp
          (hZ'_cont ω)))).bddAbove
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
        (le_csSup hbdd ⟨u₀, ⟨zero_le, hu₀⟩, rfl⟩) 2
    have hu_le : |u r (Z' u₀ ω)| ≤ C_u * (1 + ∑ i : Fin N,
        (sSup ((fun v ↦ |(Z' v ω).ofLp i|) '' Icc 0 t)) ^ 2) :=
      (hCu r hr (Z' u₀ ω)).trans (mul_le_mul_of_nonneg_left (by linarith) hCu_nn)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hu_le (Real.exp_le_exp.mpr (hA_le hu₀ ω))
      (Real.exp_pos _).le (mul_nonneg hCu_nn (by positivity))
  have hstep_eq {s₀ s₁ : ℝ≥0} (hs₀ : 0 < s₀) (hs₀₁ : s₀ < s₁) (hs₁ : s₁ < t) :
      ∫ ω, u ((t : ℝ) - s₁) (Z' s₁ ω) * Real.exp (A s₁ ω) ∂P =
        ∫ ω, u ((t : ℝ) - s₀) (Z' s₀ ω) * Real.exp (A s₀ ω) ∂P := by
    have ha : 0 < ((t : ℝ) - (s₁ : ℝ)) / 2 := half_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs₁))
    have hts0 : (t : ℝ) - (s₀ : ℝ) < T := (sub_lt_self (t : ℝ) (NNReal.coe_pos.mpr hs₀)).trans_le ht
    obtain ⟨θ, hθ_cd, hθ_mem, hθ_id⟩ := exists_smooth_time_cutoff ha
      (by linarith [sub_lt_sub_left (NNReal.coe_lt_coe.mpr hs₀₁) (t : ℝ)])
      (by linarith : ((t : ℝ) - s₀ + T) / 2 < T)
    let F : ℝ → Euc(N) → ℝ := fun s w ↦ u (θ ((t : ℝ) - s)) w
    have hF : IsSpaceTimeC12 F := isSpaceTimeC12_comp_time hu_cd hu_dt hu_dt_cont hu_dx_cont
      hu_dx2_cont hθ_cd hθ_mem (t : ℝ)
    let σ_loc : Fin N → κ → ℝ≥0 → Ω → ℝ := fun i k r ω' ↦ σ (Z' r ω') i k
    have hσZ_cont (i : Fin N) (k : κ) (ω : Ω) : Continuous (fun r ↦ σ (Z' r ω) i k) :=
      ((continuous_apply k).comp ((continuous_apply i).comp hσ_cont)).comp (hZ'_cont ω)
    have hσ_loc (i : Fin N) (k : κ) : LocallyBrownianIntegrable ℱ' P (σ_loc i k) :=
      StronglyAdapted.locallyBrownianIntegrable_of_continuous (fun r ↦ by
        let : MeasurableSpace Ω := ℱ' r
        exact (((continuous_apply k).comp ((continuous_apply i).comp hσ_cont)).measurable.comp
          (hZ'_ad r)).stronglyMeasurable) (hσZ_cont i k)
    have hb_int (i : Fin N) : ∀ᵐ ω ∂P,
        IntegrableOn (fun r ↦ (b (Z' r ω)).ofLp i) (Iic t) nnvolume :=
      .of_forall fun ω ↦ ((EuclideanSpace.proj i).continuous.comp
        (hb_cont.comp (hZ'_cont ω))).continuousOn.integrableOn_Icc.mono_set fun _ hx ↦ ⟨zero_le, hx⟩
    have hito_U := hB'.ito_formula_spacetime_multidim_predictable hB_cont hF hZ'_pred
      (.of_forall hZ'_cont) hσ_loc hb_int (hZ'_sde.mono fun ω hω r hr i ↦ hω r hr i)
    let U : ℝ≥0 → Ω → ℝ := fun r ω ↦ F (r : ℝ) (Z' r ω)
    let η : κ → ℝ≥0 → Ω → ℝ :=
      fun k r ω' ↦ ∑ i : Fin N, spaceTimeGradCoord F i (r : ℝ) (Z' r ω') * σ (Z' r ω') i k
    let b_U : ℝ≥0 → Ω → ℝ := fun r ω ↦
      spaceTimeTimeDeriv F (r : ℝ) (Z' r ω) +
      ∑ i : Fin N, spaceTimeGradCoord F i (r : ℝ) (Z' r ω) * (b (Z' r ω)).ofLp i +
      (1 / 2) * ∑ i : Fin N, ∑ j : Fin N, spaceTimeHessCoord F i j (r : ℝ) (Z' r ω) *
        (∑ k : κ, σ (Z' r ω) i k * σ (Z' r ω) j k)
    have hU_ad : Adapted ℱ' U := fun r ↦ by
      let : MeasurableSpace Ω := ℱ' r
      exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).measurable.comp (hZ'_ad r)
    have hU_cont (ω : Ω) : Continuous (fun r ↦ U r ω) :=
      hF.continuous.comp (NNReal.continuous_coe.prodMk (hZ'_cont ω))
    have hη_cont (k : κ) (ω : Ω) : Continuous (fun r ↦ η k r ω) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        ((hF.continuous_spaceTimeGradCoord i).comp
          (NNReal.continuous_coe.prodMk (hZ'_cont ω))).mul (hσZ_cont i k ω)
    have hη_loc (k : κ) : LocallyBrownianIntegrable ℱ' P (η k) :=
      StronglyAdapted.locallyBrownianIntegrable_of_continuous (fun r ↦ by
        let : MeasurableSpace Ω := ℱ' r
        exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          ((((hF.continuous_spaceTimeGradCoord i).comp
            (continuous_const.prodMk continuous_id)).measurable.comp (hZ'_ad r)).mul
            (((continuous_apply k).comp ((continuous_apply i).comp hσ_cont)).measurable.comp
              (hZ'_ad r))).stronglyMeasurable) (hη_cont k)
    have hb_U_cont (ω : Ω) : Continuous (fun r : ℝ≥0 ↦ b_U r ω) :=
      ((hF.continuous_spaceTimeTimeDeriv.comp (NNReal.continuous_coe.prodMk (hZ'_cont ω))).add
        (continuous_finsetSum Finset.univ fun i _ ↦ ((hF.continuous_spaceTimeGradCoord i).comp
          (NNReal.continuous_coe.prodMk (hZ'_cont ω))).mul
          ((EuclideanSpace.proj i).continuous.comp (hb_cont.comp (hZ'_cont ω))))).add
        (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
          continuous_finsetSum Finset.univ fun j _ ↦
            ((hF.continuous_spaceTimeHessCoord i j).comp
              (NNReal.continuous_coe.prodMk (hZ'_cont ω))).mul
              (continuous_finsetSum Finset.univ fun k _ ↦ (hσZ_cont i k ω).mul (hσZ_cont j k ω))))
    have hb_U_int : ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ b_U r ω) (Iic t) nnvolume := .of_forall fun ω ↦
      (hb_U_cont ω).continuousOn.integrableOn_Icc.mono_set fun _ hx ↦ ⟨zero_le, hx⟩
    have ha_int : ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ c (Z' r ω)) (Iic t) nnvolume := .of_forall fun ω ↦
      (hcZ'_cont ω).continuousOn.integrableOn_Icc.mono_set fun _ hx ↦ ⟨zero_le, hx⟩
    have hU_eq : ∀ᵐ ω ∂P, ∀ r ≤ t,
        U r ω = U 0 ω + multiLocalItoIntegral hB' η r ω + ∫ v in Iic r, b_U v ω ∂nnvolume :=
      hito_U.mono fun ω hω r hr ↦ by
        have h := hω r hr; dsimp only [σ_loc] at h
        change U r ω - U 0 ω =
          multiLocalItoIntegral hB' η r ω + ∫ v in Iic r, b_U v ω ∂nnvolume at h; linarith
    have hito_M := hB'.ito_formula_exp_drift_mul_multiSemimartingale_predictable hB_cont
      hA_pred (.of_forall hA_cont) hU_ad (.of_forall hU_cont) hη_loc ha_int hb_U_int
      (.of_forall fun ω r _ ↦ hA_eq ω r) hU_eq
    let M : ℝ≥0 → Ω → ℝ := fun r ω ↦ Real.exp (A r ω) * U r ω
    have hM_ad : StronglyAdapted ℱ' M := fun r ↦
      (Real.continuous_exp.comp_stronglyMeasurable (hA_pred.stronglyAdapted r)).mul
        (hU_ad r).stronglyMeasurable
    have hM_cont (ω : Ω) : Continuous (fun r ↦ M r ω) :=
      (Real.continuous_exp.comp (hA_cont ω)).mul (hU_cont ω)
    let D : ℝ≥0 → Ω → ℝ := fun r ω ↦ Real.exp (A r ω) * (c (Z' r ω) * U r ω + b_U r ω)
    have hD_cont (ω : Ω) : Continuous (fun r ↦ D r ω) :=
      (Real.continuous_exp.comp (hA_cont ω)).mul (((hcZ'_cont ω).mul (hU_cont ω)).add (hb_U_cont ω))
    have hD_zero (r : ℝ≥0) (hr : r ∈ Ioc s₀ s₁) (ω : Ω) : D r ω = 0 := by
      have htr_oo : (t : ℝ) - (r : ℝ) ∈
          Ioo (((t : ℝ) - (s₁ : ℝ)) / 2) (((t : ℝ) - (s₀ : ℝ) + T) / 2) :=
        ⟨by linarith [sub_le_sub_left (NNReal.coe_le_coe.mpr hr.2) (t : ℝ),
            sub_pos.mpr (NNReal.coe_lt_coe.mpr hs₁)],
          by linarith [sub_lt_sub_left (NNReal.coe_lt_coe.mpr hr.1) (t : ℝ)]⟩
      have hθ_nhd : (fun τ ↦ θ ((t : ℝ) - τ)) =ᶠ[𝓝 (r : ℝ)] fun τ ↦ (t : ℝ) - τ :=
        Filter.Eventually.mono ((continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds htr_oo)) fun τ hτ ↦ hθ_id _ ⟨hτ.1.le, hτ.2.le⟩
      have hθ_r : θ ((t : ℝ) - (r : ℝ)) = (t : ℝ) - (r : ℝ) := hθ_id _ ⟨htr_oo.1.le, htr_oo.2.le⟩
      have htr_oc : (t : ℝ) - (r : ℝ) ∈ Ioc 0 T :=
        ⟨ha.trans htr_oo.1, by linarith [htr_oo.2]⟩
      have hdt_eq : spaceTimeTimeDeriv F (r : ℝ) (Z' r ω) =
          -deriv (fun τ ↦ u τ (Z' r ω)) ((t : ℝ) - (r : ℝ)) := by
        have hF_eq : (fun τ ↦ F τ (Z' r ω)) =ᶠ[𝓝 (r : ℝ)] fun τ ↦ u ((t : ℝ) - τ) (Z' r ω) :=
          hθ_nhd.mono fun τ hτ ↦ by dsimp only [F]; exact congrArg (fun s ↦ u s (Z' r ω)) hτ
        rw [spaceTimeTimeDeriv_apply, hF_eq.deriv_eq]
        have hsub : HasDerivAt (fun τ : ℝ ↦ (t : ℝ) - τ) (-1) (r : ℝ) :=
          (((hasDerivAt_const (r : ℝ) (t : ℝ)).sub (hasDerivAt_id (r : ℝ))).congr_deriv
            (zero_sub 1)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
        simpa only [Function.comp_def, mul_neg_one] using
          ((hu_dt _ htr_oc (Z' r ω)).hasDerivAt.comp (r : ℝ) hsub).deriv
      have hF_fun : F (r : ℝ) = u ((t : ℝ) - (r : ℝ)) := funext fun w ↦ by dsimp only [F]; rw [hθ_r]
      have hgrad_eq (i : Fin N) : spaceTimeGradCoord F i (r : ℝ) (Z' r ω) =
          eucCoordPartial i (u ((t : ℝ) - (r : ℝ))) (Z' r ω) := by
        rw [spaceTimeGradCoord_apply, hF_fun, eucCoordPartial_apply]
      have hhess_eq (i j : Fin N) : spaceTimeHessCoord F i j (r : ℝ) (Z' r ω) =
          eucCoordPartial i (eucCoordPartial j (u ((t : ℝ) - (r : ℝ)))) (Z' r ω) := by
        rw [spaceTimeHessCoord_apply, hF_fun]; simp_rw [← eucCoordPartial_apply]
        exact (eucCoordPartial_comm (hu_cd _ htr_oc) i j (Z' r ω)).symm
      have hpde := hu_pde ((t : ℝ) - (r : ℝ)) htr_oc (Z' r ω); rw [parabolicGenerator_apply] at hpde
      have hb_eq : b_U r ω = -c (Z' r ω) * U r ω := by
        dsimp only [b_U]; rw [hdt_eq, show U r ω = u ((t : ℝ) - (r : ℝ)) (Z' r ω) by
          dsimp only [U, F]; rw [hθ_r]]
        simp_rw [hgrad_eq, hhess_eq, show ∀ i j : Fin N, ∑ k : κ, σ (Z' r ω) i k * σ (Z' r ω) j k =
          (σ (Z' r ω) * (σ (Z' r ω))ᵀ) i j from fun i j ↦ by simp [Matrix.mul_apply],
          mul_comm _ ((σ (Z' r ω) * (σ (Z' r ω))ᵀ) _ _), mul_comm _ ((b (Z' r ω)).ofLp _)]
        linarith
      dsimp only [D]; rw [hb_eq]; ring
    have hM_bound (u₀ : ℝ≥0) (hu₀ : u₀ ≤ t) (ω : Ω) : |M u₀ ω| ≤ W_max ω := by
      dsimp only [M, U, F]; rw [mul_comm]
      exact hW_bound _ ⟨(hθ_mem _).1.le, (hθ_mem _).2.le⟩ u₀ hu₀ ω
    have hM_sub_eq (n : ℕ) :
        ∫ ω, stoppedProcess M (firstExitTime Z' (Metric.ball (0 : Euc(N)) (‖z‖ + (n : ℝ) +
          1))) s₁ ω ∂P =
        ∫ ω, stoppedProcess M (firstExitTime Z' (Metric.ball (0 : Euc(N)) (‖z‖ + (n : ℝ) +
          1))) s₀ ω ∂P :=
      feynman_kac_ball_exit_stop_eq hB hB_cont hσ_cont hZ'_ad hZ'_cont hZ'_zero hA_pred hA_cont
        hA_le hF hM_ad hM_cont hD_cont hs₀₁ hs₁ hD_zero hW_int hM_bound hito_M
        (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    have hlim_M (s : ℝ≥0) (hs : s ∈ Icc s₀ s₁) :
        Tendsto (fun n : ℕ ↦
          ∫ ω, stoppedProcess M (firstExitTime Z' (Metric.ball (0 : Euc(N)) (‖z‖ + (n : ℝ) + 1)))
            s ω ∂P) atTop (𝓝 (∫ ω, u ((t : ℝ) - s) (Z' s ω) * Real.exp (A s ω) ∂P)) := by
      have hθ_s : θ ((t : ℝ) - (s : ℝ)) = (t : ℝ) - (s : ℝ) := hθ_id _
        ⟨by linarith [sub_le_sub_left (NNReal.coe_le_coe.mpr hs.2) (t : ℝ),
            sub_pos.mpr (NNReal.coe_lt_coe.mpr hs₁)],
          by linarith [sub_le_sub_left (NNReal.coe_le_coe.mpr hs.1) (t : ℝ)]⟩
      have hMs_eq (ω : Ω) : M s ω = u ((t : ℝ) - s) (Z' s ω) * Real.exp (A s ω) := by
        dsimp only [M, U, F]; rw [hθ_s, mul_comm]
      simp_rw [← hMs_eq]
      refine tendsto_integral_of_dominated_convergence W_max (fun n ↦ ?_) hW_int (fun n ↦ ?_) ?_
      · exact ((((hM_ad.isStronglyPredictable_of_continuous hM_cont
          |>.isStronglyProgressive).stoppedProcess (Adapted.isStoppingTime_firstExitTime hZ'_ad
          hZ'_cont Metric.isOpen_ball)).stronglyAdapted s).mono (ℱ'.le s)).aestronglyMeasurable
      · filter_upwards with ω
        rcases le_total (s : WithTop ℝ≥0)
            (firstExitTime Z' (Metric.ball (0 : Euc(N)) (‖z‖ + (n : ℝ) + 1)) ω) with h | h
        · rw [stoppedProcess_eq_of_le h, Real.norm_eq_abs]; exact hM_bound s (hs.2.trans hs₁.le) ω
        · cases hτ_val : firstExitTime Z' (Metric.ball (0 : Euc(N)) (‖z‖ + (n : ℝ) + 1)) ω with
          | top => exact absurd (hτ_val ▸ h) (not_le_of_gt (WithTop.coe_lt_top _))
          | coe u₁ =>
            rw [stoppedProcess_eq_of_ge h, show (firstExitTime Z' _ ω).untopA = u₁ by
              rw [hτ_val]; rfl, Real.norm_eq_abs]
            exact hM_bound u₁ ((WithTop.coe_le_coe.mp (hτ_val ▸ h)).trans (hs.2.trans hs₁.le)) ω
      · filter_upwards with ω
        obtain ⟨w_max, _, hw_max⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
          ⟨0, zero_le, zero_le⟩ (hZ'_cont ω).norm.continuousOn
        obtain ⟨n₀, hn₀⟩ := exists_nat_gt (‖Z' w_max ω‖ - ‖z‖)
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop n₀).mono fun n hn ↦ ?_)
        have hlt : (s : WithTop ℝ≥0) <
            firstExitTime Z' (Metric.ball (0 : Euc(N)) (‖z‖ + (n : ℝ) + 1)) ω := by
          by_contra! hle
          obtain ⟨v, hv_le, hv_not⟩ := (firstExitTime_le_iff_of_isOpen Metric.isOpen_ball
            (hZ'_cont ω) s).mp hle
          have hv_mem : ‖Z' v ω‖ ≤ ‖Z' w_max ω‖ := hw_max ⟨zero_le, hv_le.trans (hs.2.trans hs₁.le)⟩
          exact hv_not (by
            rw [Metric.mem_ball, dist_zero_right]
            have : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith)
        exact (stoppedProcess_eq_of_le hlt.le).symm
    exact tendsto_nhds_unique (hlim_M s₁ ⟨hs₀₁.le, le_rfl⟩)
      ((hlim_M s₀ ⟨le_rfl, hs₀₁.le⟩).congr fun n ↦ (hM_sub_eq n).symm)
  let s₀ : ℕ → ℝ≥0 := fun n ↦ t / ((n : ℝ≥0) + 3); let s₁ : ℕ → ℝ≥0 := fun n ↦ t - s₀ n
  have hs₀_pos (n : ℕ) : 0 < s₀ n := div_pos ht_pos (by positivity)
  have hs₀₁ (n : ℕ) : s₀ n < s₁ n := by
    have h2 : 2 * s₀ n < t := by
      dsimp only [s₀]; rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ≥0) < (n : ℝ≥0) + 3)]
      have h3 : (2 : ℝ≥0) < (n : ℝ≥0) + 3 := by exact_mod_cast (by omega : 2 < n + 3)
      rw [mul_comm 2 t]; exact mul_lt_mul_of_pos_left h3 ht_pos
    exact (lt_tsub_iff_right).mpr (by rwa [two_mul] at h2)
  have hs₁_lt (n : ℕ) : s₁ n < t := tsub_lt_self ht_pos (hs₀_pos n)
  have hs_mem {s : ℝ≥0} (hs : s ≤ t) : (t : ℝ) - (s : ℝ) ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs), (sub_le_self (t : ℝ) s.coe_nonneg).trans ht⟩
  have hconst_n (n : ℕ) : ∫ ω, u ((t : ℝ) - s₁ n) (Z' (s₁ n) ω) * Real.exp (A (s₁ n) ω) ∂P =
      ∫ ω, u ((t : ℝ) - s₀ n) (Z' (s₀ n) ω) * Real.exp (A (s₀ n) ω) ∂P :=
    hstep_eq (hs₀_pos n) (hs₀₁ n) (hs₁_lt n)
  have hs₀_tendsto : Tendsto s₀ atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]; simpa [s₀, div_eq_mul_inv] using
      (tendsto_const_nhds (x := (t : ℝ))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hs₁_tendsto : Tendsto s₁ atTop (𝓝 t) := by
    simpa only [tsub_zero] using tendsto_const_nhds.sub hs₀_tendsto
  have hterm_aem (s : ℝ≥0) (hs : (t : ℝ) - (s : ℝ) ∈ Icc 0 T) :
      AEStronglyMeasurable (fun ω ↦ u ((t : ℝ) - s) (Z' s ω) * Real.exp (A s ω)) P :=
    ((hu_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hs,
      trivial⟩).comp_stronglyMeasurable
      ((hZ'_ad s).stronglyMeasurable.mono (ℱ'.le s))).mul
      (Real.continuous_exp.comp_stronglyMeasurable ((hA_pred.stronglyAdapted s).mono (ℱ'.le s)))
      |>.aestronglyMeasurable
  have hLHS : Tendsto (fun n ↦ ∫ ω, u ((t : ℝ) - s₁ n) (Z' (s₁ n) ω) * Real.exp (A (s₁ n) ω) ∂P)
      atTop (𝓝 (∫ ω, g (Z' t ω) * Real.exp (A t ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence W_max
      (fun n ↦ hterm_aem (s₁ n) (hs_mem (hs₁_lt n).le)) hW_int (fun n ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hW_bound _ (hs_mem (hs₁_lt n).le) _ (hs₁_lt n).le ω)
      (.of_forall fun ω ↦ ?_)
    rw [← hu_init (Z' t ω)]
    have hpair : Tendsto (fun n ↦ ((t : ℝ) - (s₁ n : ℝ), Z' (s₁ n) ω))
        atTop (𝓝[Icc 0 T ×ˢ (Set.univ : Set Euc(N))] (0, Z' t ω)) :=
      tendsto_nhdsWithin_iff.mpr ⟨Tendsto.prodMk_nhds (by
          simpa [sub_self] using (tendsto_const_nhds (x :=
            (t : ℝ))).sub (NNReal.tendsto_coe.mpr hs₁_tendsto))
        ((hZ'_cont ω).continuousAt.tendsto.comp hs₁_tendsto),
        .of_forall fun n ↦ ⟨hs_mem (hs₁_lt n).le, trivial⟩⟩
    exact ((hu_cont.continuousWithinAt ⟨⟨le_rfl, hT.le⟩, trivial⟩).tendsto.comp hpair).mul
      ((Real.continuous_exp.tendsto _).comp ((hA_cont ω).continuousAt.tendsto.comp hs₁_tendsto))
  have hRHS : Tendsto (fun n ↦ ∫ ω, u ((t : ℝ) - s₀ n) (Z' (s₀ n) ω) * Real.exp (A (s₀ n) ω) ∂P)
      atTop (𝓝 (u (t : ℝ) z)) := by
    rw [show u (t : ℝ) z = ∫ _ : Ω, u (t : ℝ) z ∂P by simp]
    refine tendsto_integral_of_dominated_convergence W_max
      (fun n ↦ hterm_aem (s₀ n) (hs_mem ((hs₀₁ n).le.trans (hs₁_lt n).le))) hW_int
      (fun n ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact hW_bound _ (hs_mem ((hs₀₁ n).le.trans (hs₁_lt n).le)) _
          ((hs₀₁ n).le.trans (hs₁_lt n).le) ω) (.of_forall fun ω ↦ ?_)
    have hpair : Tendsto (fun n ↦ ((t : ℝ) - (s₀ n : ℝ), Z' (s₀ n) ω))
        atTop (𝓝[Icc 0 T ×ˢ (Set.univ : Set Euc(N))] ((t : ℝ), z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨Tendsto.prodMk_nhds (by
          simpa [sub_zero] using (tendsto_const_nhds (x :=
            (t : ℝ))).sub (NNReal.tendsto_coe.mpr hs₀_tendsto))
        (by rw [← hZ'_zero ω]; exact (hZ'_cont ω).continuousAt.tendsto.comp hs₀_tendsto),
        .of_forall fun n ↦ ⟨hs_mem ((hs₀₁ n).le.trans (hs₁_lt n).le), trivial⟩⟩
    have hexp0 : Tendsto (fun n ↦ Real.exp (A (s₀ n) ω)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, show A 0 ω = 0 by simp [A], Real.exp_zero] using
        (Real.continuous_exp.tendsto _).comp ((hA_cont ω).continuousAt.tendsto.comp hs₀_tendsto)
    simpa only [Function.comp_apply, mul_one] using
      ((hu_cont.continuousWithinAt ⟨⟨t.coe_nonneg, ht⟩, trivial⟩).tendsto.comp hpair).mul hexp0
  rw [tendsto_nhds_unique hRHS (hLHS.congr fun n ↦ hconst_n n)]
  refine integral_congr_ae (hZ'_eq.mono fun ω hω ↦ ?_)
  dsimp only [A]; rw [hω t, integral_Ioc_nnvolume_eq_intervalIntegral]
  exact congrArg (g (Z t ω) * Real.exp ·)
    (intervalIntegral.integral_congr fun s _ ↦ congrArg c (hω s.toNNReal))

section IndepCorollaries
variable {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Kolmogorov backward Cauchy representation ($c \equiv 0$): when the potential vanishes
identically, any classical solution $u$ of $\partial_t u = \mathcal{L}_{b,\sigma,0} u$ with
quadratic growth and initial datum $g$ satisfies $u(t, z) = \mathbb{E}[g(Z_t)]$ for all
$t \in [0, T]$. -/
theorem freidlin_feynman_kac_cauchy_zero_potential {N : ℕ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {b : Euc(N) → Euc(N)} {σ : Euc(N) → Matrix (Fin N) κ ℝ} {g : Euc(N) → ℝ} {T : ℝ} (hT : 0 < T)
    {u : ℝ → Euc(N) → ℝ} (hu : IsClassicalParabolicCauchySolution b σ (fun _ ↦ 0) g T u)
    (hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ z₂ : Euc(N), ‖b z₁ - b z₂‖ ≤ L * ‖z₁ - z₂‖ ∧
      ∀ i : Fin N, ∀ k : κ, |σ z₁ i k - σ z₂ i k| ≤ L * ‖z₁ - z₂‖)
    {z : Euc(N)} {Z : ℝ≥0 → Ω → Euc(N)}
    (hZ : IsMultiItoSDESolution ℱ B P
      (fun k ↦ hB.coord_isFilteredPreBrownianReal k) b σ (fun _ ↦ z) Z)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    Integrable (fun ω ↦ g (Z t ω)) P ∧ u (t : ℝ) z = ∫ ω, g (Z t ω) ∂P := by
  simpa only [intervalIntegral.integral_zero, Real.exp_zero, mul_one] using And.intro
    (integrable_feynmanKac_cauchy hT.le hu continuous_const ⟨0, le_rfl, fun _ ↦ by simp⟩ hZ t)
    (freidlin_feynman_kac_cauchy hB hB_cont hT hu hlip continuous_const
      ⟨0, le_rfl, fun _ ↦ by simp⟩ hZ ht)

private lemma isClassicalParabolicCauchySolution_degenerate_kolmogorov {d : ℕ}
    {bStar : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) κ ℝ} {c h : Euc(d) → ℝ}
    {g : Euc(d) → ℝ → ℝ} {T : ℝ} {v : ℝ → Euc(d) → ℝ → ℝ}
    (hv_cont : ContinuousOn (fun p : ℝ × Euc(d) × ℝ ↦ v p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ))
    (hv_cd : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun q : Euc(d) × ℝ ↦ v t q.1 q.2))
    (hv_dt : ∀ t ∈ Ioc 0 T, ∀ x y, DifferentiableAt ℝ (fun s ↦ v s x y) t)
    (hv_cont_dt : ContinuousOn (fun p : ℝ × Euc(d) × ℝ ↦ deriv (fun s ↦ v s p.2.1 p.2.2) p.1)
      (Ioc 0 T ×ˢ univ ×ˢ univ))
    (hv_cont_dy : ContinuousOn (fun p : ℝ × Euc(d) × ℝ ↦ deriv (fun r ↦ v p.1 p.2.1 r) p.2.2)
      (Ioc 0 T ×ˢ univ ×ˢ univ))
    (hv_cont_dy2 : ContinuousOn
      (fun p : ℝ × Euc(d) × ℝ ↦ deriv (deriv (fun r ↦ v p.1 p.2.1 r)) p.2.2)
      (Ioc 0 T ×ˢ univ ×ˢ univ))
    (hv_cont_dx : ∀ i : Fin d, ContinuousOn (fun p : ℝ × Euc(d) × ℝ ↦
      eucCoordPartial i (fun z ↦ v p.1 z p.2.2) p.2.1) (Ioc 0 T ×ˢ univ ×ˢ univ))
    (hv_cont_dx2 : ∀ i j : Fin d, ContinuousOn (fun p : ℝ × Euc(d) × ℝ ↦
      eucCoordPartial i (eucCoordPartial j (fun z ↦ v p.1 z p.2.2)) p.2.1)
      (Ioc 0 T ×ˢ univ ×ˢ univ))
    (hv_cont_dxdy : ∀ i : Fin d, ContinuousOn (fun p : ℝ × Euc(d) × ℝ ↦
      eucCoordPartial i (fun z ↦ deriv (fun r ↦ v p.1 z r) p.2.2) p.2.1) (Ioc 0 T ×ˢ univ ×ˢ univ))
    (hv_quad : ∃ C_v : ℝ, 0 ≤ C_v ∧ ∀ t ∈ Icc 0 T, ∀ x y, |v t x y| ≤ C_v * (1 + ‖x‖ ^ 2 + y ^ 2))
    (hv_pde : ∀ t ∈ Ioc 0 T, ∀ x y, deriv (fun s ↦ v s x y) t =
      parabolicGenerator bStar σ c (fun z ↦ v t z y) x - h x * deriv (fun r ↦ v t x r) y)
    (hv_init : ∀ x y, v 0 x y = g x y) :
    IsClassicalParabolicCauchySolution
      (fun z : Euc(d + 1) ↦ snocVec (bStar (initVec z)) (-h (initVec z)))
      (fun z ↦ Matrix.of fun I k ↦ Fin.lastCases 0 (fun i ↦ σ (initVec z) i k) I)
      (fun z ↦ c (initVec z)) (fun z ↦ g (initVec z) (lastCoord z)) T
      (fun s ↦ (fun q : Euc(d) × ℝ ↦ v s q.1 q.2) ∘ splitCLM d) := by
  let vU (s : ℝ) (q : Euc(d) × ℝ) : ℝ := v s q.1 q.2
  let uExt (s : ℝ) : Euc(d + 1) → ℝ := vU s ∘ splitCLM d
  let bExt (z : Euc(d + 1)) : Euc(d + 1) := snocVec (bStar (initVec z)) (-h (initVec z))
  let σExt (z : Euc(d + 1)) : Matrix (Fin (d + 1)) κ ℝ :=
    Matrix.of fun I k ↦ Fin.lastCases 0 (fun i ↦ σ (initVec z) i k) I
  have hpull {S : Set ℝ} {f : ℝ × Euc(d) × ℝ → ℝ} (hf : ContinuousOn f (S ×ˢ univ ×ˢ univ)) :
      ContinuousOn (f ∘ fun p : ℝ × Euc(d + 1) ↦ (p.1, splitCLM d p.2)) (S ×ˢ univ) :=
    hf.comp (continuous_fst.prodMk ((splitCLM d).continuous.comp continuous_snd)).continuousOn
      fun p hp ↦ ⟨hp.1, trivial, trivial⟩
  have hu_cd s (hs : s ∈ Ioc 0 T) : ContDiff ℝ 2 (uExt s) := (hv_cd s hs).comp (splitCLM d).contDiff
  have hv_d s (hs : s ∈ Ioc 0 T) : Differentiable ℝ (vU s) :=
    (hv_cd s hs).differentiable two_ne_zero
  have hp2_cc s (hs : s ∈ Ioc 0 T) i j z :
      eucCoordPartial (Fin.castSucc i) (eucCoordPartial (Fin.castSucc j) (uExt s)) z =
        eucCoordPartial i (eucCoordPartial j (fun w ↦ v s w (lastCoord z))) (initVec z) := by
    rw [(eucCoordPartial_split (hv_d s hs)).1 j,
      (eucCoordPartial_split ((differentiable_split_partials (hv_cd s hs)).1 j)).1 i]; rfl
  have hp2_cl s (hs : s ∈ Ioc 0 T) i z :
      eucCoordPartial (Fin.castSucc i) (eucCoordPartial (Fin.last d) (uExt s)) z =
        eucCoordPartial i (fun w ↦ deriv (fun r ↦ v s w r) (lastCoord z)) (initVec z) := by
    rw [(eucCoordPartial_split (hv_d s hs)).2,
      (eucCoordPartial_split (differentiable_split_partials (hv_cd s hs)).2).1 i]; rfl
  refine isClassicalParabolicCauchySolution_iff.mpr ⟨hpull hv_cont, hu_cd,
    fun s hs z ↦ hv_dt s hs (initVec z) (lastCoord z),
    ⟨hpull hv_cont_dt,
      Fin.lastCases ((hpull hv_cont_dy).congr fun p hp ↦
          congrFun (eucCoordPartial_split (hv_d p.1 hp.1)).2 p.2)
        (fun i ↦ (hpull (hv_cont_dx i)).congr fun p hp ↦
          congrFun ((eucCoordPartial_split (hv_d p.1 hp.1)).1 i) p.2),
      Fin.lastCases (Fin.lastCases ((hpull hv_cont_dy2).congr fun p hp ↦ by
            rw [(eucCoordPartial_split (hv_d p.1 hp.1)).2,
              (eucCoordPartial_split (differentiable_split_partials (hv_cd p.1 hp.1)).2).2]; rfl)
          fun j ↦ (hpull (hv_cont_dxdy j)).congr fun p hp ↦
            (eucCoordPartial_comm (hu_cd p.1 hp.1) (Fin.last d)
              (Fin.castSucc j) p.2).trans (hp2_cl p.1 hp.1 j p.2))
        fun i ↦ Fin.lastCases ((hpull (hv_cont_dxdy i)).congr fun p hp ↦ hp2_cl p.1 hp.1 i p.2)
          fun j ↦ (hpull (hv_cont_dx2 i j)).congr fun p hp ↦ hp2_cc p.1 hp.1 i j p.2⟩, ?_, ?_,
            fun z ↦ hv_init (initVec z) (lastCoord z)⟩
  · obtain ⟨C_v, hCv_nn, hCv⟩ := hv_quad
    refine ⟨C_v, hCv_nn, fun s hs z ↦ (hCv s hs (initVec z) (lastCoord z)).trans_eq ?_⟩
    rw [show ‖z‖ ^ 2 = ‖initVec z‖ ^ 2 + lastCoord z ^ 2 by
      conv_lhs => rw [← snocVec_initVec_lastCoord z]; exact norm_sq_snocVec _ _]; ring
  · intro s hs z; change deriv (fun r ↦ v r (initVec z) (lastCoord z)) s = _
    rw [hv_pde s hs (initVec z) (lastCoord z), parabolicGenerator_apply, parabolicGenerator_apply]
    have hlast_row : (∑ J : Fin (d + 1), (σExt z * (σExt z)ᵀ) (Fin.last d) J *
        eucCoordPartial (Fin.last d) (eucCoordPartial J (uExt s)) z) = 0 :=
      sum_eq_zero fun _ _ ↦ by simp [σExt, Matrix.mul_apply]
    have hdiff_sum : (∑ I : Fin (d + 1), ∑ J : Fin (d + 1),
        (σExt z * (σExt z)ᵀ) I J * eucCoordPartial I (eucCoordPartial J (uExt s)) z) =
        ∑ i : Fin d, ∑ j : Fin d, (σ (initVec z) * (σ (initVec z))ᵀ) i j *
          eucCoordPartial i (eucCoordPartial j (fun w ↦ v s w (lastCoord z))) (initVec z) := by
      rw [Fin.sum_univ_castSucc, hlast_row, add_zero]; refine sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_castSucc, show (σExt z * (σExt z)ᵀ) (Fin.castSucc i) (Fin.last d) *
          eucCoordPartial (Fin.castSucc i) (eucCoordPartial (Fin.last d) (uExt s)) z = 0 by
        simp [σExt, Matrix.mul_apply, Function.swap], add_zero]
      exact sum_congr rfl fun j _ ↦ by
        rw [hp2_cc s hs i j z]; congr 1; simp [σExt, Matrix.mul_apply, Function.swap]
    have hdrift_sum : (∑ I : Fin (d + 1), (bExt z).ofLp I * eucCoordPartial I (uExt s) z) =
        (∑ i : Fin d, (bStar (initVec z)).ofLp i *
          eucCoordPartial i (fun w ↦ v s w (lastCoord z)) (initVec z)) -
          h (initVec z) * deriv (fun r ↦ v s (initVec z) r) (lastCoord z) := by
      rw [Fin.sum_univ_castSucc, congrFun (eucCoordPartial_split (hv_d s hs)).2 z,
        show (∑ i : Fin d,
          (bExt z).ofLp (Fin.castSucc i) * eucCoordPartial (Fin.castSucc i) (uExt s) z) =
          ∑ i : Fin d, (bStar (initVec z)).ofLp i * eucCoordPartial i (fun w ↦ v s w (lastCoord z))
            (initVec z) from sum_congr rfl fun i _ ↦ by
          rw [congrFun ((eucCoordPartial_split (hv_d s hs)).1 i) z]
          simp [bExt, snocVec, vU, Function.comp_apply, splitCLM]]
      simp [bExt, snocVec, vU, Function.comp_apply, splitCLM, sub_eq_add_neg]
    rw [hdiff_sum, hdrift_sum, show ((fun q : Euc(d) × ℝ ↦ v s q.1 q.2) ∘ splitCLM d) z =
      v s (initVec z) (lastCoord z) from rfl]; ring

/-- Degenerate space-observation parabolic Feynman–Kac representation: for a classical
$C^{1,2}((0, T] \times \mathbb{R}^d \times \mathbb{R}) \cap
  C([0, T] \times \mathbb{R}^d \times \mathbb{R})$
solution $v(t, x, y)$ of $\partial_t v = \mathcal{L}_{b^\star,\sigma,c} v - h(x)\,\partial_y v$
with $v(0, x, y) = g(x, y)$ and quadratic growth in $(x, y)$, coupled to an $L^2$ multidimensional
Itô SDE solution $\xi$ on $\mathbb{R}^d$ starting at $x$, one has
$v(t, x, y) = \mathbb{E}[g(\xi_t, y - \int_0^t h(\xi_s)\,\mathrm{d}s)
  \exp(\int_0^t c(\xi_s)\,\mathrm{d}s)]$
for every $t \in [0, T]$ and $y \in \mathbb{R}$. -/
theorem feynman_kac_degenerate_kolmogorov {d : ℕ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {bStar : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) κ ℝ} {c h : Euc(d) → ℝ}
    {g : Euc(d) → ℝ → ℝ} {T : ℝ} (hT : 0 < T) {v : ℝ → Euc(d) → ℝ → ℝ}
    (hv_cont : ContinuousOn (fun p : ℝ × Euc(d) × ℝ ↦ v p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ))
    (hv_cd : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun q : Euc(d) × ℝ ↦ v t q.1 q.2))
    (hv_dt : ∀ t ∈ Ioc 0 T, ∀ x y, DifferentiableAt ℝ (fun s ↦ v s x y) t)
    (hv_cont_dt : ContinuousOn (fun p : ℝ × Euc(d) × ℝ ↦ deriv (fun s ↦ v s p.2.1 p.2.2) p.1)
      (Ioc 0 T ×ˢ univ ×ˢ univ))
    (hv_cont_dy : ContinuousOn (fun p : ℝ × Euc(d) × ℝ ↦ deriv (fun r ↦ v p.1 p.2.1 r) p.2.2)
      (Ioc 0 T ×ˢ univ ×ˢ univ))
    (hv_cont_dy2 : ContinuousOn
      (fun p : ℝ × Euc(d) × ℝ ↦ deriv (deriv (fun r ↦ v p.1 p.2.1 r)) p.2.2)
      (Ioc 0 T ×ˢ univ ×ˢ univ))
    (hv_cont_dx : ∀ i : Fin d, ContinuousOn (fun p : ℝ × Euc(d) × ℝ ↦
      eucCoordPartial i (fun z ↦ v p.1 z p.2.2) p.2.1) (Ioc 0 T ×ˢ univ ×ˢ univ))
    (hv_cont_dx2 : ∀ i j : Fin d, ContinuousOn (fun p : ℝ × Euc(d) × ℝ ↦
      eucCoordPartial i (eucCoordPartial j (fun z ↦ v p.1 z p.2.2)) p.2.1)
      (Ioc 0 T ×ˢ univ ×ˢ univ))
    (hv_cont_dxdy : ∀ i : Fin d, ContinuousOn (fun p : ℝ × Euc(d) × ℝ ↦
      eucCoordPartial i (fun z ↦ deriv (fun r ↦ v p.1 z r) p.2.2) p.2.1) (Ioc 0 T ×ˢ univ ×ˢ univ))
    (hv_quad : ∃ C_v : ℝ, 0 ≤ C_v ∧ ∀ t ∈ Icc 0 T, ∀ x y, |v t x y| ≤ C_v * (1 + ‖x‖ ^ 2 + y ^ 2))
    (hv_pde : ∀ t ∈ Ioc 0 T, ∀ x y, deriv (fun s ↦ v s x y) t =
      parabolicGenerator bStar σ c (fun z ↦ v t z y) x - h x * deriv (fun r ↦ v t x r) y)
    (hv_init : ∀ x y, v 0 x y = g x y)
    (hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ x₂ : Euc(d), ‖bStar x₁ - bStar x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      (∀ i : Fin d, ∀ k : κ, |σ x₁ i k - σ x₂ i k| ≤ L * ‖x₁ - x₂‖) ∧ |h x₁ - h x₂| ≤ L * ‖x₁ - x₂‖)
    (hc_cont : Continuous c) (hc_bdd : ∃ C_c : ℝ, 0 ≤ C_c ∧ ∀ x : Euc(d), |c x| ≤ C_c)
    {x : Euc(d)} (y : ℝ) {ξ : ℝ≥0 → Ω → Euc(d)}
    (hξ : IsMultiItoSDESolution ℱ B P
      (fun k ↦ hB.coord_isFilteredPreBrownianReal k) bStar σ (fun _ ↦ x) ξ)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    Integrable (fun ω ↦ g (ξ t ω) (y - ∫ s in (0 : ℝ)..(t : ℝ), h (ξ s.toNNReal ω)) *
      Real.exp (∫ s in (0 : ℝ)..(t : ℝ), c (ξ s.toNNReal ω))) P ∧
      v (t : ℝ) x y = ∫ ω, g (ξ t ω) (y - ∫ s in (0 : ℝ)..(t : ℝ), h (ξ s.toNNReal ω)) *
        Real.exp (∫ s in (0 : ℝ)..(t : ℝ), c (ξ s.toNNReal ω)) ∂P := by
  let bExt (z : Euc(d + 1)) : Euc(d + 1) := snocVec (bStar (initVec z)) (-h (initVec z))
  let σExt (z : Euc(d + 1)) : Matrix (Fin (d + 1)) κ ℝ :=
    Matrix.of fun I k ↦ Fin.lastCases 0 (fun i ↦ σ (initVec z) i k) I
  obtain ⟨L, hL_nn, hlip_all⟩ := hlip; obtain ⟨C_c, hCc_nn, hCc⟩ := hc_bdd
  let Z (s : ℝ≥0) (ω : Ω) : Euc(d + 1) :=
    snocVec (ξ s ω) (y - ∫ r in Ioc 0 s, h (ξ r ω) ∂nnvolume)
  have hlip_ext : ∃ L' : ℝ, 0 ≤ L' ∧ ∀ z₁ z₂ : Euc(d + 1), ‖bExt z₁ - bExt z₂‖ ≤ L' * ‖z₁ - z₂‖ ∧
      ∀ I : Fin (d + 1), ∀ k : κ, |σExt z₁ I k - σExt z₂ I k| ≤ L' * ‖z₁ - z₂‖ := by
    refine ⟨2 * L, by positivity, fun z₁ z₂ ↦ ⟨?_, fun I k ↦ Fin.lastCases ?_ (fun i ↦ ?_) I⟩⟩
    · have hb_le := norm_snocVec_sub_le (bStar (initVec z₁)) (bStar (initVec z₂))
        (-h (initVec z₁)) (-h (initVec z₂))
      rw [← neg_sub', abs_neg] at hb_le
      nlinarith [(hlip_all (initVec z₁) (initVec z₂)).1, (hlip_all (initVec z₁) (initVec z₂)).2.2,
        norm_initVec_sub_le z₁ z₂]
    · simp only [σExt, Matrix.of_apply, Fin.lastCases_last, sub_self, abs_zero]; positivity
    · simp only [σExt, Matrix.of_apply, Fin.lastCases_castSucc]
      exact ((hlip_all _ _).2.1 i k).trans (by
        nlinarith [norm_initVec_sub_le z₁ z₂, norm_nonneg (initVec z₁ - initVec z₂)])
  have hZ_sol : IsMultiItoSDESolution ℱ B P (fun k ↦ hB.coord_isFilteredPreBrownianReal k)
      bExt σExt (fun _ ↦ snocVec x y) Z := by
    refine IsMultiItoSDESolution.of_coord fun I ↦ Fin.lastCases ?_ (fun i ↦ ?_) I
    · have hlast := isMultiItoProcess_drift_sub (hB :=
        fun k ↦ hB.coord_isFilteredPreBrownianReal k) hB_cont y
        (brownianIntegrable_of_lipschitz_sde hB_cont hξ fun x₁ x₂ ↦ (hlip_all x₁ x₂).2.2)
        (hξ.ae_continuous.mono fun _ hω ↦ ((LipschitzWith.of_dist_le' (K := L) fun x₁ x₂ ↦ by
          rw [Real.dist_eq, dist_eq_norm]; exact (hlip_all x₁ x₂).2.2).continuous).comp hω)
      simp only [Z, bExt, σExt, initVec_snocVec, Matrix.of_apply, Fin.lastCases_last]
      simpa [snocVec] using hlast
    · simp only [Z, bExt, σExt, initVec_snocVec, Matrix.of_apply, Fin.lastCases_castSucc]
      simpa [snocVec] using hξ.coord i
  let hcExt := hc_cont.comp (continuous_fst.comp (splitCLM d).continuous)
  have huExt := isClassicalParabolicCauchySolution_degenerate_kolmogorov (bStar := bStar) (σ := σ)
    (c := c) (h := h) hv_cont hv_cd hv_dt hv_cont_dt hv_cont_dy hv_cont_dy2 hv_cont_dx hv_cont_dx2
    hv_cont_dxdy hv_quad hv_pde hv_init
  have hfk := And.intro (integrable_feynmanKac_cauchy hT.le huExt hcExt ⟨C_c, hCc_nn, fun z ↦
      hCc (initVec z)⟩ hZ_sol t) (freidlin_feynman_kac_cauchy hB hB_cont hT huExt hlip_ext hcExt
      ⟨C_c, hCc_nn, fun z ↦ hCc (initVec z)⟩ hZ_sol ht)
  simpa only [Function.comp_apply, splitCLM_apply, Z, initVec_snocVec, lastCoord_snocVec,
    integral_Ioc_nnvolume_eq_intervalIntegral] using hfk

end IndepCorollaries

/-! ### 3. Unmarked Zero-Diffusion Base Case Under Standard Lean Axioms -/

private lemma hasDerivAt_backward_comp {N : ℕ} {T t : ℝ} {u : ℝ → Euc(N) → ℝ}
    (hu_cd : ∀ r ∈ Ioc 0 T, ContDiff ℝ 2 (u r))
    (hu_dt : ∀ r ∈ Ioc 0 T, ∀ w : Euc(N), DifferentiableAt ℝ (fun s ↦ u s w) r)
    (hu_dx_cont : ∀ i : Fin N,
      ContinuousOn (fun p : ℝ × Euc(N) ↦ eucCoordPartial i (u p.1) p.2) (Ioc 0 T ×ˢ univ))
    {γ : ℝ → Euc(N)} {v₀ : Euc(N)} {s : ℝ} (hrt : t - s ∈ Ioo 0 T) (hγ : HasDerivAt γ v₀ s) :
    HasDerivAt (fun τ ↦ u (t - τ) (γ τ)) (-deriv (fun r ↦ u r (γ s)) (t - s) +
      ∑ i : Fin N, v₀.ofLp i * eucCoordPartial i (u (t - s)) (γ s)) s := by
  set r₀ : ℝ := t - s; set y₀ : Euc(N) := γ s
  have hsub : HasDerivAt (fun τ : ℝ ↦ t - τ) (-1) s :=
    (((hasDerivAt_const s t).sub (hasDerivAt_id s)).congr_deriv (zero_sub 1)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)
  have hterm1 : HasDerivAt (fun τ ↦ u (t - τ) y₀) (-deriv (fun r ↦ u r y₀) r₀) s := by
    simpa only [Function.comp_def, mul_neg_one] using
      (hu_dt r₀ ⟨hrt.1, hrt.2.le⟩ y₀).hasDerivAt.comp s hsub
  let L₀ : Euc(N) →L[ℝ] ℝ := fderiv ℝ (u r₀) y₀
  let rem (τ : ℝ) : ℝ := (u (t - τ) (γ τ) - u (t - τ) y₀) - L₀ (γ τ - y₀)
  have hrem_o : rem =o[𝓝 s] fun τ ↦ γ τ - y₀ := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    let η : ℝ := c / ((N : ℝ) + 1); have hη_pos : 0 < η := by positivity
    have hdx_at (i : Fin N) :
        ContinuousAt (fun p : ℝ × Euc(N) ↦ eucCoordPartial i (u p.1) p.2) (r₀, y₀) :=
      (hu_dx_cont i).continuousAt (Filter.mem_of_superset
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hrt, trivial⟩)
        (prod_mono Ioo_subset_Ioc_self Subset.rfl))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (eventually_all.mpr fun i ↦ Metric.tendsto_nhds.mp (hdx_at i) η hη_pos)
    filter_upwards [hsub.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hrt),
      Metric.tendsto_nhds.mp hsub.continuousAt δ hδ_pos,
      Metric.tendsto_nhds.mp hγ.continuousAt δ hδ_pos] with τ htτ ht_δ hγ_δ
    have hN : (N : ℝ) * η ≤ c := by
      dsimp only [η]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hc.le]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w ↦ u (t - τ) w - L₀ w)
      (fun w _ ↦ ((((hu_cd (t - τ) ⟨htτ.1, htτ.2.le⟩).differentiable two_ne_zero) w).hasFDerivAt
        |>.sub L₀.hasFDerivAt).hasFDerivWithinAt)
      (fun w hw ↦ ContinuousLinearMap.opNorm_le_bound _ hc.le fun v ↦ by
        have hp_dist : dist (t - τ, w) (r₀, y₀) < δ :=
          max_lt ht_δ ((Metric.mem_closedBall.mp hw).trans_lt (by simpa [dist_eq_norm] using hγ_δ))
        rw [sub_apply, fderiv_apply_eq_sum_eucCoordPartial, fderiv_apply_eq_sum_eucCoordPartial,
          ← sum_sub_distrib, Real.norm_eq_abs]
        refine (abs_sum_le_sum_abs _ _).trans (((sum_le_sum (g := fun _ ↦ ‖v‖ * η) fun i _ ↦ by
          rw [← mul_sub, abs_mul]
          exact mul_le_mul (PiLp.norm_apply_le v i) (hδ hp_dist i).le (abs_nonneg _)
            (norm_nonneg v)).trans_eq
          (by simp [nsmul_eq_mul]; ring)).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg v))))
      (convex_closedBall y₀ ‖γ τ - y₀‖) (Metric.mem_closedBall_self (norm_nonneg _))
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
    rwa [show (u (t - τ) (γ τ) - L₀ (γ τ)) - (u (t - τ) y₀ - L₀ y₀) =
      rem τ by dsimp only [rem]; rw [map_sub]; ring] at hmvt
  have hrem : HasDerivAt rem 0 s :=
    hasDerivAt_iff_isLittleO.mpr (by simpa [rem, y₀] using hrem_o.trans_isBigO hγ.isBigO_sub)
  have htot := (hterm1.add (L₀.hasFDerivAt.comp_hasDerivAt s (hγ.sub_const y₀))).add hrem
  rw [add_zero, show L₀ v₀ = ∑ i : Fin N, v₀.ofLp i * eucCoordPartial i (u r₀) y₀ from
    fderiv_apply_eq_sum_eucCoordPartial (u r₀) y₀ v₀] at htot
  exact htot.congr_of_eventuallyEq (.of_forall fun τ ↦ by
    simp only [Pi.add_apply, Function.comp_apply, rem]; ring)

section ZeroDiffusion
variable {κ : Type*} [Fintype κ] {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hB : ∀ k : κ, IsFilteredPreBrownianReal ℱ (B k) P}

private lemma ae_ode_of_zero_diffusion (hB_cont : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {b : Euc(N) → Euc(N)} (hb_cont : Continuous b) {z : Euc(N)} {Z : ℝ≥0 → Ω → Euc(N)}
    (hZ : IsMultiItoSDESolution ℱ B P hB b 0 (fun _ ↦ z) Z) :
    ∀ᵐ ω ∂P, Continuous (fun u ↦ Z u ω) ∧ ∀ s : ℝ, 0 ≤ s →
      Z s.toNNReal ω = z + ∫ r in (0 : ℝ)..s, b (Z r.toNNReal ω) := by
  have hrat_ae (q : ℚ) (i : Fin N) : ∀ᵐ ω ∂P, (Z (q : ℝ).toNNReal ω).ofLp i =
      z.ofLp i + ∫ r in (0 : ℝ)..(((q : ℝ).toNNReal : ℝ)), (b (Z r.toNNReal ω)).ofLp i := by
    let u : ℝ≥0 := (q : ℝ).toNNReal
    filter_upwards [hZ.ae_eq_coord i u, ae_all_iff.mpr fun k ↦
      ((hB k).itoIntegral_zero_indist (hB_cont k)).ae_eq_eval u] with ω hcoord h0
    simp only [Pi.zero_apply, Matrix.zero_apply] at hcoord
    have hsum : ∑ k : κ, (hB k).itoIntegral (fun _ _ ↦ (0 : ℝ)) u ω = 0 :=
      Finset.sum_eq_zero fun k _ ↦ h0 k
    rw [hcoord, hsum, add_zero, integral_Ioc_nnvolume_eq_intervalIntegral]
  filter_upwards [hZ.ae_continuous,
    ae_all_iff.mpr fun q : ℚ ↦ ae_all_iff.mpr fun i : Fin N ↦ hrat_ae q i] with ω hω_cont hω_rat
  refine ⟨hω_cont, fun s hs ↦ ?_⟩
  have hdense : DenseRange (fun q : ℚ ↦ (q : ℝ).toNNReal) :=
    DenseRange.comp (Function.Surjective.denseRange fun u : ℝ≥0 ↦ ⟨(u : ℝ), Real.toNNReal_coe⟩)
      Rat.denseRange_cast continuous_real_toNNReal
  ext i
  have hi := congrFun (hdense.equalizer ((EuclideanSpace.proj i).continuous.comp hω_cont)
    (continuous_const.add ((intervalIntegral.continuous_primitive (fun a c ↦
      ((EuclideanSpace.proj i).continuous.comp
        (hb_cont.comp (hω_cont.comp continuous_real_toNNReal))).intervalIntegrable a c) 0).comp
      NNReal.continuous_coe)) (funext fun q ↦ hω_rat q i)) s.toNNReal
  change (Z s.toNNReal ω).ofLp i =
    z.ofLp i + ∫ r in (0 : ℝ)..((s.toNNReal : ℝ≥0) : ℝ), (b (Z r.toNNReal ω)).ofLp i at hi
  rw [Real.coe_toNNReal s hs] at hi; rw [hi]
  exact congrArg (z.ofLp i + ·) ((EuclideanSpace.proj i).intervalIntegral_comp_comm (μ := volume)
    ((hb_cont.comp (hω_cont.comp continuous_real_toNNReal)).intervalIntegrable 0 s))

/-- Deterministic zero-diffusion Feynman–Kac representation ($\sigma \equiv 0$): when the
diffusion dispersion matrix vanishes identically, any classical solution $u$ of the first-order
transport-reaction Cauchy problem $\partial_t u = \langle b, \nabla u\rangle + c\,u$ with
$u(0, \cdot) = g$, continuous drift $b$, and continuous potential $c$ satisfies
$u(t, z) = \mathbb{E}[g(Z_t)\exp(\int_0^t c(Z_s)\,\mathrm{d}s)]$ for every $L^2$ multidimensional
Itô SDE solution $Z$ starting from $z$ and every $t \in \mathbb{R}_{\ge 0}$ with $t \le T$. -/
theorem feynman_kac_cauchy_zero_diffusion [IsProbabilityMeasure P]
    (hB_cont : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {b : Euc(N) → Euc(N)} (hb_cont : Continuous b) {c g : Euc(N) → ℝ} (hc_cont : Continuous c)
    {T : ℝ} {u : ℝ → Euc(N) → ℝ}
    (hu : IsClassicalParabolicCauchySolution b (0 : Euc(N) → Matrix (Fin N) κ ℝ) c g T u)
    {z : Euc(N)} {Z : ℝ≥0 → Ω → Euc(N)}
    (hZ : IsMultiItoSDESolution ℱ B P hB b (0 : Euc(N) → Matrix (Fin N) κ ℝ) (fun _ ↦ z) Z)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    Integrable (fun ω ↦ g (Z t ω) * Real.exp (∫ s in (0 : ℝ)..(t : ℝ), c (Z s.toNNReal ω))) P ∧
      u (t : ℝ) z = ∫ ω, g (Z t ω) * Real.exp (∫ s in (0 : ℝ)..(t : ℝ), c (Z s.toNNReal ω)) ∂P := by
  obtain ⟨hu_cont, hu_cd, hu_dt, ⟨_, hu_dx_cont, _⟩, _, hu_pde, hu_init⟩ :=
    isClassicalParabolicCauchySolution_iff.mp hu
  have hae : (fun ω ↦ g (Z t ω) * Real.exp (∫ s in (0 : ℝ)..(t : ℝ),
      c (Z s.toNNReal ω))) =ᵐ[P] fun _ ↦ u (t : ℝ) z := by
    filter_upwards [ae_ode_of_zero_diffusion hB_cont hb_cont hZ] with ω ⟨hω_cont, hω_ode⟩
    rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
    · obtain rfl : t = 0 := NNReal.coe_eq_zero.mp ht0.symm
      simp [show Z 0 ω = z by simpa using hω_ode 0 le_rfl, hu_init]
    · let γ (s : ℝ) : Euc(N) := z + ∫ r in (0 : ℝ)..s, b (Z r.toNNReal ω)
      let CInt (s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, c (Z r.toNNReal ω)
      let Φ (s : ℝ) : ℝ := u ((t : ℝ) - s) (γ s) * Real.exp (CInt s)
      have hbZ := hb_cont.comp (hω_cont.comp continuous_real_toNNReal)
      have hcZ := hc_cont.comp (hω_cont.comp continuous_real_toNNReal)
      have hγ_deriv (s : ℝ) : HasDerivAt γ (b (Z s.toNNReal ω)) s :=
        (((hasDerivAt_const s z).add ((intervalIntegral.integral_hasStrictDerivAt_right
          (hbZ.intervalIntegrable 0 s) (hbZ.stronglyMeasurableAtFilter volume (𝓝 s))
          hbZ.continuousAt).hasDerivAt)).congr_deriv (zero_add _)).congr_of_eventuallyEq
          (.of_forall fun _ ↦ rfl)
      have hC_deriv (s : ℝ) : HasDerivAt CInt (c (Z s.toNNReal ω)) s :=
        (intervalIntegral.integral_hasStrictDerivAt_right (hcZ.intervalIntegrable 0 s)
          (hcZ.stronglyMeasurableAtFilter volume (𝓝 s)) hcZ.continuousAt).hasDerivAt
      have hΦ_cont : ContinuousOn Φ (Icc 0 (t : ℝ)) :=
        (hu_cont.comp (s := Icc 0 (t : ℝ)) ((continuous_const.sub continuous_id).prodMk
          (continuous_iff_continuousAt.mpr fun s ↦ (hγ_deriv s).continuousAt)).continuousOn
          fun s hs ↦ ⟨⟨sub_nonneg.mpr hs.2, (sub_le_self (t : ℝ) hs.1).trans ht⟩, trivial⟩).mul
          (Real.continuous_exp.comp
            (continuous_iff_continuousAt.mpr fun s ↦ (hC_deriv s).continuousAt)).continuousOn
      have hΦ_deriv (s : ℝ) (hs : s ∈ Ioo 0 (t : ℝ)) : HasDerivAt Φ 0 s := by
        have hts_oo : (t : ℝ) - s ∈ Ioo 0 T :=
          ⟨sub_pos.mpr hs.2, (sub_lt_self (t : ℝ) hs.1).trans_le ht⟩
        have hγ_eq : Z s.toNNReal ω = γ s := hω_ode s hs.1.le
        have hmul := (hasDerivAt_backward_comp hu_cd hu_dt hu_dx_cont hts_oo
          (hγ_eq ▸ hγ_deriv s)).mul (hγ_eq ▸ (hC_deriv s).exp)
        have hpde := hu_pde ((t : ℝ) - s) ⟨hts_oo.1, hts_oo.2.le⟩ (γ s)
        have h0mat : ((0 : Matrix (Fin N) κ ℝ) * (0 : Matrix (Fin N) κ ℝ)ᵀ) = 0 := by
          ext i j; simp [Matrix.mul_apply]
        rw [parabolicGenerator_apply] at hpde; simp only [Pi.zero_apply, h0mat, Matrix.zero_apply,
          zero_mul, sum_const_zero] at hpde
        rwa [show (-deriv (fun r ↦ u r (γ s)) ((t : ℝ) - s) +
            ∑ i : Fin N, (b (γ s)).ofLp i * eucCoordPartial i (u ((t : ℝ) - s)) (γ s)) *
            Real.exp (CInt s) + u ((t : ℝ) - s) (γ s) * (Real.exp (CInt s) * c (γ s)) =
              0 by rw [hpde]; ring] at hmul
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope Φ (fun _ ↦ 0) ht_pos hΦ_cont hΦ_deriv
      simpa [Φ, CInt, show γ (t : ℝ) = Z t ω by
        simpa [Real.toNNReal_coe] using (hω_ode (t : ℝ) t.coe_nonneg).symm, γ, hu_init] using
        sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne'))
  refine ⟨(integrable_const (u (t : ℝ) z)).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

end ZeroDiffusion

/-! ### 4. Unmarked Joint-Continuity Sharpness Counterexample Under Standard Lean Axioms -/

private lemma isFilteredIndepPreBrownian_multiWienerCoord_fin1 :
    IsFilteredIndepPreBrownian (multiWienerFiltration (Fin 1))
      (multiWienerCoord (κ := Fin 1)) (multiWienerMeasure (Fin 1)) := by
  refine isFilteredIndepPreBrownian_iff.mpr
    ⟨inferInstance, fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
      fun k ↦ adapted_multiWienerCoord k, fun s t hst ↦ ⟨iIndepFun_sub_multiWienerCoord, ?_⟩⟩
  rw [show MeasurableSpace.comap (fun (ω : MultiWienerSpace (Fin 1)) (k : Fin 1) ↦
      multiWienerCoord k t ω - multiWienerCoord k s ω) inferInstance =
      ⨆ k : Fin 1, MeasurableSpace.comap (multiWienerCoord (κ := Fin 1) k t - multiWienerCoord (κ :=
        Fin 1) k s) inferInstance by
    change MeasurableSpace.comap _ MeasurableSpace.pi = _; rw [MeasurableSpace.pi,
      MeasurableSpace.comap_iSup]; exact iSup_congr fun k ↦ by rw [MeasurableSpace.comap_comp]; rfl]
  exact indep_iSup_comap_sub_multiWienerFiltration hst

/-- Sharpness of joint continuity on $[0, T] \times \mathbb{R}^N$ in the Feynman–Kac theorem: on
canonical one-dimensional Wiener space `MultiWienerSpace (Fin 1)`, the function $u(t, z) := 0$ for
$t = 0$ and $u(t, z) := 1$ for $t \ne 0$ satisfies every interior regularity, quadratic-growth,
PDE, and initial-value clause of `IsClassicalParabolicCauchySolution` on
$[0, 1] \times \mathbb{R}^1$ with $b = 0$, $\sigma = 0$, $c = 0$, $g = 0$ except joint continuity
up to $t = 0$, while failing the Feynman–Kac representation identity at $t = 1$. -/
theorem exists_not_feynman_kac_without_joint_continuity :
    ∃ (b : Euc(1) → Euc(1)) (σ : Euc(1) → Matrix (Fin 1) (Fin 1) ℝ) (c g : Euc(1) → ℝ) (T : ℝ)
      (u : ℝ → Euc(1) → ℝ) (z : Euc(1)) (Z : ℝ≥0 → MultiWienerSpace (Fin 1) → Euc(1)) (t : ℝ≥0)
      (hB : IsFilteredIndepPreBrownian (multiWienerFiltration (Fin 1))
        (multiWienerCoord (κ := Fin 1)) (multiWienerMeasure (Fin 1))),
      (∀ k : Fin 1, ∀ᵐ ω ∂(multiWienerMeasure (Fin 1)),
        Continuous (fun s ↦ multiWienerCoord k s ω)) ∧
      0 < T ∧ (t : ℝ) ≤ T ∧ (∀ s ∈ Ioc 0 T, ContDiff ℝ 2 (u s)) ∧
      (∀ s ∈ Ioc 0 T, ∀ w, DifferentiableAt ℝ (fun r ↦ u r w) s) ∧
      ContinuousOn (fun p : ℝ × Euc(1) ↦ deriv (fun r ↦ u r p.2) p.1) (Ioc 0 T ×ˢ univ) ∧
      (∀ i, ContinuousOn (fun p : ℝ × Euc(1) ↦ eucCoordPartial i (u p.1) p.2) (Ioc 0 T ×ˢ univ)) ∧
      (∀ i j, ContinuousOn (fun p : ℝ × Euc(1) ↦ eucCoordPartial i (eucCoordPartial j (u p.1)) p.2)
        (Ioc 0 T ×ˢ univ)) ∧
      (∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ s ∈ Icc 0 T, ∀ w, |u s w| ≤ C_u * (1 + ‖w‖ ^ 2)) ∧
      (∀ s ∈ Ioc 0 T, ∀ w, deriv (fun r ↦ u r w) s = parabolicGenerator b σ c (u s) w) ∧
      (∀ w, u 0 w = g w) ∧ ¬ ContinuousOn (fun p : ℝ × Euc(1) ↦ u p.1 p.2) (Icc 0 T ×ˢ univ) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ z₂, ‖b z₁ - b z₂‖ ≤ L * ‖z₁ - z₂‖ ∧
        ∀ i k, |σ z₁ i k - σ z₂ i k| ≤ L * ‖z₁ - z₂‖) ∧
      Continuous c ∧ (∃ C_c : ℝ, 0 ≤ C_c ∧ ∀ w, |c w| ≤ C_c) ∧
      IsMultiItoSDESolution (multiWienerFiltration (Fin 1)) (multiWienerCoord (κ := Fin 1))
        (multiWienerMeasure (Fin 1))
          (fun k ↦ hB.coord_isFilteredPreBrownianReal k) b σ (fun _ ↦ z) Z ∧
      u (t : ℝ) z ≠ ∫ ω, g (Z t ω) * Real.exp (∫ s in (0 : ℝ)..(t : ℝ),
        c (Z s.toNNReal ω)) ∂(multiWienerMeasure (Fin 1)) := by
  let u : ℝ → Euc(1) → ℝ := fun s _ ↦ if s = 0 then 0 else 1
  have hu_pos (s : ℝ) (hs : 0 < s) : u s = fun _ ↦ 1 := funext fun _ ↦ by simp [u, hs.ne']
  have hdt_pos (s : ℝ) (hs : 0 < s) (w : Euc(1)) : HasDerivAt (fun r ↦ u r w) 0 s :=
    (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs) fun r hr ↦ by simp [u, hr.ne'])
  have hp1_pos (s : ℝ) (hs : 0 < s) (i : Fin 1) : eucCoordPartial i (u s) = 0 := by
    rw [hu_pos s hs]; ext; simp
  have hZ0 : IsMultiItoSDESolution (multiWienerFiltration (Fin 1)) (multiWienerCoord (κ := Fin 1))
      (multiWienerMeasure (Fin 1))
      (fun k ↦ isFilteredIndepPreBrownian_multiWienerCoord_fin1.coord_isFilteredPreBrownianReal k)
      0 (0 : Euc(1) → Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 0) (fun _ _ ↦ 0) := by
    have h := isMultiItoSDESolution_smul_multiWienerCoord 0
    rwa [show (fun _ : Euc(1) ↦ Matrix.of fun (_ _ : Fin 1) ↦ (0 : ℝ)) = 0 from rfl,
      show (fun (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦ (0 : ℝ) • WithLp.toLp 2
        (fun i : Fin 1 ↦ multiWienerCoord i t ω)) = fun _ _ ↦ 0 from funext fun _ ↦ funext
        fun _ ↦ by ext _; exact congrArg (fun v : Euc(1) ↦ v.ofLp _) (zero_smul ℝ _)] at h
  refine ⟨0, 0, 0, 0, 1, u, 0, fun _ _ ↦ 0, 1, isFilteredIndepPreBrownian_multiWienerCoord_fin1,
    fun k ↦ .of_forall (continuous_multiWienerCoord k), zero_lt_one, le_rfl,
    fun s hs ↦ by rw [hu_pos s hs.1]; exact contDiff_const,
    fun s hs w ↦ (hdt_pos s hs.1 w).differentiableAt,
    (continuousOn_const (c := (0 : ℝ))).congr (fun p hp ↦ (hdt_pos p.1 hp.1.1 p.2).deriv),
    fun i ↦ (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ by rw [hp1_pos p.1 hp.1.1 i]; rfl,
    fun i j ↦ (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ by
      rw [hp1_pos p.1 hp.1.1 j]; simp,
    ⟨1, zero_le_one, fun s _ w ↦ by dsimp only [u]; split_ifs <;> simp only [abs_zero,
      abs_one] <;> nlinarith [sq_nonneg ‖w‖]⟩,
    fun s hs w ↦ by rw [(hdt_pos s hs.1 w).deriv, parabolicGenerator_apply]; simp,
    fun _ ↦ by simp [u], fun hc ↦ ?_, ⟨0, le_rfl, fun _ _ ↦ by simp⟩, continuous_const, ⟨0, le_rfl,
      fun _ ↦ by simp⟩, hZ0, by simp [u]⟩
  let seq (n : ℕ) : ℝ × Euc(1) := (1 / ((n : ℝ) + 1), 0)
  have hcont_seq := (hc.continuousWithinAt ⟨⟨le_rfl, zero_le_one⟩, trivial⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨Tendsto.prodMk_nhds (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 :=
      ℝ)) tendsto_const_nhds, .of_forall fun n : ℕ ↦ (⟨⟨by positivity,
        div_le_one_of_le₀ (by linarith) (by positivity)⟩, trivial⟩ :
        seq n ∈ Icc (0 : ℝ) 1 ×ˢ univ)⟩)
  rw [show (fun p : ℝ × Euc(1) ↦ u p.1 p.2) ∘ seq = fun _ ↦ (1 : ℝ) from funext fun n ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (one_div_ne_zero (by positivity)),
    show u 0 0 = 0 by simp [u]] at hcont_seq
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hcont_seq)

end ProbabilityTheory
