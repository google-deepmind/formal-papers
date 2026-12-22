module

public import PaperLib.Probability.Diffusion.MultivariateOUPathwise
public import PaperLib.Probability.MarkovProcess.FellerStrongMarkov

import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Canonical Path-Space Law, Feller Property, and Gaussian Marginals for OU Diffusions

This module constructs the canonical continuous-path representation and path-space law of the
multivariate affine Ornstein–Uhlenbeck diffusion
$$\mathrm{d}X_t = (-M X_t + b)\,\mathrm{d}t + \sigma_0\,\mathrm{d}W_t$$
on $C(\mathbb{R}_{\ge 0}, \mathbb{R}^\iota)$ and proves its Feller, Markov, and Gaussian marginal
properties under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.canonicalWienerFamilyMeasure`,
  `ProbabilityTheory.canonicalWienerFamilyMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureCanonicalWienerFamilyMeasure`,
  `ProbabilityTheory.canonicalWienerFamilyProcess`,
  `ProbabilityTheory.canonicalWienerFamilyProcess_def`,
  `ProbabilityTheory.canonicalWienerFamilyProcess_apply`,
  `ProbabilityTheory.isBrownianVector_canonicalWienerFamilyProcess`: canonical product Wiener
  probability measure on $\iota \to C(\mathbb{R}_{\ge 0}, \mathbb{R})$ and its coordinate
  independent Brownian motion.
* `ProbabilityTheory.multivariateOUPathMap`, `ProbabilityTheory.multivariateOUPathMap_def`,
  `ProbabilityTheory.multivariateOUPathMap_apply`,
  `ProbabilityTheory.multivariateOUPathMap_zero`,
  `ProbabilityTheory.continuous_multivariateOUPathMap`,
  `ProbabilityTheory.measurable_multivariateOUPathMap`: continuous-path Ornstein–Uhlenbeck
  solution map into $C(\mathbb{R}_{\ge 0}, \mathbb{R}^\iota)$ and its joint continuity and
  measurability.
* `ProbabilityTheory.multivariateOUPathLaw`, `ProbabilityTheory.multivariateOUPathLaw_def`,
  `ProbabilityTheory.instIsProbabilityMeasureMultivariateOUPathLaw`,
  `ProbabilityTheory.isMarkovPathLawFamily_multivariateOUPathLaw`,
  `ProbabilityTheory.isFellerPathLawFamily_multivariateOUPathLaw`: canonical path-space law
  family and its Markov and Feller properties.
* `ProbabilityTheory.hasLaw_eval_multivariateOUPathLaw`,
  `TauCeti.Probability.IsBrownianVector.exists_path_hasLaw_multivariateOUPathLaw`,
  `TauCeti.Probability.IsBrownianVector.hasLaw_multivariateOUPathwise`: finite-horizon Gaussian
  marginal laws and continuous-path law transfer for arbitrary independent Brownian motions.

## References

* Sriram Nagaraj, *Joint Lyapunov Certificates for K-Agent Generative AI Governance: Stochastic
  Stability, Emergent Ensemble Risk, and Zero-Knowledge Governance Attestation*,
  arXiv:2608.09087 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Matrix TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-- Rational normed-algebra instance on continuous linear endomorphisms for `NormedSpace.exp`. -/
local instance instNormedAlgebraRatOUPathLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedAlgebra ℚ (E →L[ℝ] E) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

/-! ### 1. Canonical Wiener family and continuous-path OU map -/

section CanonicalWienerAndPathMap

/-- Canonical product Wiener probability measure on
$\iota \to C(\mathbb{R}_{\ge 0}, \mathbb{R})$. -/
def canonicalWienerFamilyMeasure (ι : Type*) [Fintype ι] :
    Measure (ι → C(ℝ≥0, ℝ)) :=
  Measure.pi fun _ : ι ↦ canonicalWienerMeasure

/-- Unapplied definitional equality for `ProbabilityTheory.canonicalWienerFamilyMeasure`. -/
theorem canonicalWienerFamilyMeasure_def (ι : Type*) [Fintype ι] :
    canonicalWienerFamilyMeasure ι = Measure.pi fun _ : ι ↦ canonicalWienerMeasure := by
  unfold canonicalWienerFamilyMeasure; rfl

/-- `canonicalWienerFamilyMeasure ι` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalWienerFamilyMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (canonicalWienerFamilyMeasure ι) := by
  rw [canonicalWienerFamilyMeasure_def]; infer_instance

/-- Canonical coordinate evaluation process on $\iota \to C(\mathbb{R}_{\ge 0}, \mathbb{R})$. -/
def canonicalWienerFamilyProcess (ι : Type*) (i : ι) (t : ℝ≥0)
    (ω : ι → C(ℝ≥0, ℝ)) : ℝ :=
  ω i t

/-- Unapplied definitional equality for `ProbabilityTheory.canonicalWienerFamilyProcess`. -/
theorem canonicalWienerFamilyProcess_def (ι : Type*) :
    canonicalWienerFamilyProcess ι = fun i t ω ↦ ω i t := by
  unfold canonicalWienerFamilyProcess; rfl

/-- Pointwise evaluation of `ProbabilityTheory.canonicalWienerFamilyProcess`. -/
@[simp, grind =]
theorem canonicalWienerFamilyProcess_apply (ι : Type*) (i : ι) (t : ℝ≥0)
    (ω : ι → C(ℝ≥0, ℝ)) : canonicalWienerFamilyProcess ι i t ω = ω i t := by
  unfold canonicalWienerFamilyProcess; rfl

/-- Under `canonicalWienerFamilyMeasure ι`, the coordinate process
`canonicalWienerFamilyProcess ι` is an independent Brownian motion (`IsBrownianVector`). -/
theorem isBrownianVector_canonicalWienerFamilyProcess (ι : Type*) [Fintype ι] :
    IsBrownianVector (canonicalWienerFamilyProcess ι) (canonicalWienerFamilyMeasure ι) :=
  isBrownianVector_pi fun _ ↦ isBrownianReal_eval_canonicalWienerMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exp_add_smul_clm' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]; refine NormedSpace.exp_add_of_commute ?_
  change (s • A) * (t • A) = (t • A) * (s • A)
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm s t]

private lemma exp_neg_sub_smul_eq' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (r s : ℝ) (v : E) :
    NormedSpace.exp (-(r - s) • A) v =
      NormedSpace.exp (-r • A) (NormedSpace.exp (s • A) v) := by
  rw [show -(r - s) = -r + s by ring, exp_add_smul_clm', ContinuousLinearMap.mul_def]; rfl

/-- Continuous-path Ornstein–Uhlenbeck solution map sending initial condition $x_0$ and
coordinate Brownian paths $\omega : \iota \to C(\mathbb{R}_{\ge 0}, \mathbb{R})$ to
$t \mapsto X_t(\omega) \in C(\mathbb{R}_{\ge 0}, \mathbb{R}^\iota)$. -/
def multivariateOUPathMap (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) (ω : ι → C(ℝ≥0, ℝ)) :
    C(ℝ≥0, EuclideanSpace ℝ ι) :=
  ⟨fun t ↦ multivariateOUPathwise M b σ₀ x₀ (canonicalWienerFamilyProcess ι) t ω,
    continuous_multivariateOUPathwise M b σ₀ x₀ fun i ↦ by
      simp only [canonicalWienerFamilyProcess_apply]; exact (ω i).continuous⟩

/-- Unapplied definitional equality for `ProbabilityTheory.multivariateOUPathMap`. -/
theorem multivariateOUPathMap_def (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    multivariateOUPathMap M b σ₀ x₀ = fun ω ↦
      ⟨fun t ↦ multivariateOUPathwise M b σ₀ x₀ (canonicalWienerFamilyProcess ι) t ω,
        continuous_multivariateOUPathwise M b σ₀ x₀ fun i ↦ by
          simp only [canonicalWienerFamilyProcess_apply]; exact (ω i).continuous⟩ := by
  unfold multivariateOUPathMap; rfl

/-- Pointwise evaluation of `ProbabilityTheory.multivariateOUPathMap`. -/
@[simp, grind =]
theorem multivariateOUPathMap_apply (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) (ω : ι → C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    multivariateOUPathMap M b σ₀ x₀ ω t =
      multivariateOUPathwise M b σ₀ x₀ (canonicalWienerFamilyProcess ι) t ω := by
  unfold multivariateOUPathMap; rfl

/-- Initial value `multivariateOUPathMap M b σ₀ x₀ ω 0 = x₀`. -/
theorem multivariateOUPathMap_zero (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) (ω : ι → C(ℝ≥0, ℝ)) :
    multivariateOUPathMap M b σ₀ x₀ ω 0 = x₀ := by
  rw [multivariateOUPathMap_apply, multivariateOUPathwise_zero]

private lemma continuous_parametric_intervalIntegral {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {G : X → ℝ → E}
    (hG : Continuous (Function.uncurry G)) :
    Continuous (fun p : X × ℝ ↦ ∫ s in (0 : ℝ)..p.2, G p.1 s) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, t₀⟩; rw [Metric.continuousAt_iff']; intro ε hε
  let a : ℝ := min 0 (t₀ - 1); let M₀ : ℝ := max 0 (t₀ + 1)
  have hden : 0 < M₀ - a + 1 := by
    linarith [min_le_left (0 : ℝ) (t₀ - 1), le_max_left (0 : ℝ) (t₀ + 1)]
  let η : ℝ := ε / (2 * (M₀ - a + 1)); have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨V, W, hV, _, hx₀V, hIW, hVW⟩ := generalized_tube_lemma (s := {x₀}) (t := Icc a M₀)
    isCompact_singleton isCompact_Icc (isOpen_lt ((hG.comp (continuous_fst.prodMk
      continuous_snd)).dist (hG.comp ((continuous_const (y := x₀)).prodMk continuous_snd)))
      continuous_const)
    fun ⟨x, s⟩ ⟨hx, _⟩ ↦ by rw [mem_singleton_iff] at hx; subst hx; simpa using hη
  have hGx₀ : Continuous (G x₀) := hG.comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
    ((intervalIntegral.continuous_primitive (μ := volume)
      (fun u v ↦ hGx₀.intervalIntegrable u v) 0).continuousAt (x := t₀)) (ε / 2) (half_pos hε)
  rw [nhds_prod_eq]
  refine Filter.mem_of_superset (Filter.prod_mem_prod (hV.mem_nhds (hx₀V rfl))
    (Metric.ball_mem_nhds t₀ (lt_min one_pos hδ₀_pos))) ?_
  rintro ⟨x, t⟩ ⟨hxV, ht_ball⟩; rw [Metric.mem_ball, Real.dist_eq] at ht_ball
  rcases abs_lt.mp (lt_of_lt_of_le ht_ball (min_le_left _ _)) with ⟨_, _⟩
  have ht_len : |t - 0| ≤ M₀ - a := by
    dsimp only [M₀, a]; rw [sub_zero, abs_le]
    exact ⟨by linarith [min_le_right (0 : ℝ) (t₀ - 1), le_max_left (0 : ℝ) (t₀ + 1)],
      by linarith [le_max_right (0 : ℝ) (t₀ + 1), min_le_left (0 : ℝ) (t₀ - 1)]⟩
  have hGx : Continuous (G x) := hG.comp (continuous_const.prodMk continuous_id)
  have h1 : dist (∫ s in (0 : ℝ)..t, G x s) (∫ s in (0 : ℝ)..t, G x₀ s) < ε / 2 := by
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (hGx.intervalIntegrable _ _)
      (hGx₀.intervalIntegrable _ _)]
    refine ((intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans
      (mul_le_mul_of_nonneg_left ht_len hη.le)).trans_lt
      ((mul_lt_mul_of_pos_left (lt_add_one _) hη).trans_eq
        (by dsimp only [η]; have hne := hden.ne'; field_simp))
    have hsub : uIcc (0 : ℝ) t ⊆ Icc a M₀ := fun u hu ↦ by
      rcases mem_uIcc.mp hu with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · exact ⟨(min_le_left _ _).trans h0, h1.trans (le_max_of_le_right (by linarith))⟩
      · exact ⟨(min_le_right _ _ |>.trans (by linarith)).trans h1, h0.trans (le_max_left _ _)⟩
    have hmem : (x, s) ∈ V ×ˢ W := ⟨hxV, hIW (hsub (uIoc_subset_uIcc hs))⟩
    exact ((dist_eq_norm _ _).symm.trans_lt (hVW hmem)).le
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add h1 (hδ₀ (lt_of_lt_of_le ht_ball (min_le_right _ _)))).trans_eq (add_halves ε))

/-- Joint continuity of `(x₀, ω) ↦ multivariateOUPathMap M b σ₀ x₀ ω` into
$C(\mathbb{R}_{\ge 0}, \mathbb{R}^\iota)$ with the compact-open topology. -/
theorem continuous_multivariateOUPathMap (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ)) ↦
      multivariateOUPathMap M b σ₀ p.1 p.2) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  let A := toEuclideanCLM (𝕜 := ℝ) M
  let wVec : (ι → C(ℝ≥0, ℝ)) → ℝ≥0 → EuclideanSpace ℝ ι :=
    fun ω s ↦ WithLp.toLp 2 fun i ↦ ω i s - ω i 0
  have hw_joint : Continuous (fun p : (ι → C(ℝ≥0, ℝ)) × ℝ≥0 ↦ wVec p.1 p.2) :=
    (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).comp (continuous_pi fun i ↦
      (continuous_eval.comp (((continuous_apply i).comp continuous_fst).prodMk
        continuous_snd)).sub (continuous_eval.comp (((continuous_apply i).comp
          continuous_fst).prodMk continuous_const)))
  have hexp_pos : Continuous fun r : ℝ ↦ NormedSpace.exp (r • A) :=
    NormedSpace.exp_continuous.comp ((continuous_id (X := ℝ)).smul continuous_const)
  have hexp_neg : Continuous fun r : ℝ ↦ NormedSpace.exp (-r • A) :=
    NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)
  have heq : (Function.uncurry fun (p : EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) (t : ℝ≥0) ↦
        multivariateOUPathMap M b σ₀ p.1 p.2 t) =
      fun q ↦ multivariateOUMean M b (q.2 : ℝ) q.1.1 + σ₀ • wVec q.1.2 q.2 -
        σ₀ • (A (NormedSpace.exp (-(q.2 : ℝ) • A)
          (∫ s in (0 : ℝ)..(q.2 : ℝ), NormedSpace.exp (s • A) (wVec q.1.2 s.toNNReal)))) := by
    ext ⟨⟨x₀, ω⟩, t⟩ i
    have hcomm := (NormedSpace.exp (-(t : ℝ) • A)).intervalIntegral_comp_comm
      ((hexp_pos.clm_apply (hw_joint.comp
        ((continuous_const (y := ω)).prodMk continuous_real_toNNReal))).intervalIntegrable
          (μ := volume) 0 (t : ℝ))
    simp only [Function.comp_apply] at hcomm
    have hcongr : (∫ s in (0 : ℝ)..(t : ℝ),
          NormedSpace.exp (-(t : ℝ) • A) (NormedSpace.exp (s • A) (wVec ω s.toNNReal))) =
        ∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp (-((t : ℝ) - s) • A) (wVec ω s.toNNReal) :=
      intervalIntegral.integral_congr fun s _ ↦ (exp_neg_sub_smul_eq' A (t : ℝ) s _).symm
    rw [hcongr] at hcomm
    simp only [Function.uncurry_apply_pair, multivariateOUPathMap_apply,
      multivariateOUPathwise_apply, canonicalWienerFamilyProcess_apply, wVec, A, hcomm]
  rw [heq]
  have hm_joint : Continuous (fun q : (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) × ℝ≥0 ↦
      multivariateOUMean M b (q.2 : ℝ) q.1.1) := by
    simp_rw [multivariateOUMean_apply]
    exact ((hexp_neg.comp (NNReal.continuous_coe.comp continuous_snd)).clm_apply
      continuous_fst.fst).add ((intervalIntegral.continuous_primitive (μ := volume)
      (fun u v ↦ (hexp_neg.clm_apply continuous_const).intervalIntegrable u v) 0).comp
      (NNReal.continuous_coe.comp continuous_snd))
  have hint_joint : Continuous (fun q : (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) × ℝ≥0 ↦
      ∫ s in (0 : ℝ)..(q.2 : ℝ), NormedSpace.exp (s • A) (wVec q.1.2 s.toNNReal)) :=
    (continuous_parametric_intervalIntegral
      (G := fun (ω : ι → C(ℝ≥0, ℝ)) (s : ℝ) ↦ NormedSpace.exp (s • A) (wVec ω s.toNNReal))
      ((hexp_pos.comp continuous_snd).clm_apply (hw_joint.comp (continuous_fst.prodMk
        (continuous_real_toNNReal.comp continuous_snd))))).comp
      ((continuous_snd.comp continuous_fst).prodMk (NNReal.continuous_coe.comp continuous_snd))
  exact (hm_joint.add ((continuous_const (y := σ₀)).smul (hw_joint.comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).sub
    ((continuous_const (y := σ₀)).smul (A.continuous.comp
      ((hexp_neg.comp (NNReal.continuous_coe.comp continuous_snd)).clm_apply hint_joint)))

/-- Measurability of `ω ↦ multivariateOUPathMap M b σ₀ x₀ ω` for fixed initial state `x₀`. -/
theorem measurable_multivariateOUPathMap (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    Measurable (multivariateOUPathMap M b σ₀ x₀) :=
  ((continuous_multivariateOUPathMap M b σ₀).comp (.prodMk_right x₀)).measurable

end CanonicalWienerAndPathMap

/-! ### 2. Canonical path-space law, Markov/Feller properties, and Gaussian marginals -/

section PathLawAndGaussianMarginals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical path-space law of the multivariate affine Ornstein–Uhlenbeck diffusion started
at $x_0 \in \mathbb{R}^\iota$, defined as the pushforward of `canonicalWienerFamilyMeasure ι`
under `multivariateOUPathMap M b σ₀ x₀`. -/
def multivariateOUPathLaw (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) : Measure C(ℝ≥0, EuclideanSpace ℝ ι) :=
  (canonicalWienerFamilyMeasure ι).map (multivariateOUPathMap M b σ₀ x₀)

/-- Definitional equality for `ProbabilityTheory.multivariateOUPathLaw`. -/
theorem multivariateOUPathLaw_def (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    multivariateOUPathLaw M b σ₀ x₀ =
      (canonicalWienerFamilyMeasure ι).map (multivariateOUPathMap M b σ₀ x₀) := by
  unfold multivariateOUPathLaw; rfl

/-- Each `multivariateOUPathLaw M b σ₀ x₀` is a probability measure. -/
instance instIsProbabilityMeasureMultivariateOUPathLaw (M : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (multivariateOUPathLaw M b σ₀ x₀) :=
  ⟨by rw [multivariateOUPathLaw_def,
      Measure.map_apply (measurable_multivariateOUPathMap M b σ₀ x₀) .univ,
      preimage_univ, measure_univ]⟩

private def gluePathFamily (s : ℝ≥0) (ω₁ ω₂ : ι → C(ℝ≥0, ℝ)) : ι → C(ℝ≥0, ℝ) :=
  fun i ↦ gluePath s (ω₁ i) (ω₂ i)

omit [Fintype ι] [DecidableEq ι] in
private lemma measurable_uncurry_gluePathFamily (s : ℝ≥0) :
    Measurable (fun p : (ι → C(ℝ≥0, ℝ)) × (ι → C(ℝ≥0, ℝ)) ↦ gluePathFamily s p.1 p.2) := by
  unfold gluePathFamily; refine measurable_pi_iff.mpr fun i ↦ ?_
  have hp : Measurable fun p : (ι → C(ℝ≥0, ℝ)) × (ι → C(ℝ≥0, ℝ)) ↦ (p.1 i, p.2 i) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact (measurable_uncurry_gluePath s).comp hp

omit [DecidableEq ι] in
private lemma map_gluePathFamily_canonicalWienerFamilyMeasure (s : ℝ≥0) :
    ((canonicalWienerFamilyMeasure ι).prod (canonicalWienerFamilyMeasure ι)).map
        (fun p ↦ gluePathFamily s p.1 p.2) = canonicalWienerFamilyMeasure ι := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow C(ℝ≥0, ℝ) C(ℝ≥0, ℝ) ι
  have hmp := measurePreserving_arrowProdEquivProdArrow C(ℝ≥0, ℝ) C(ℝ≥0, ℝ) ι
    (fun _ ↦ canonicalWienerMeasure) (fun _ ↦ canonicalWienerMeasure)
  rw [canonicalWienerFamilyMeasure_def, ← hmp.map_eq,
    Measure.map_map (measurable_uncurry_gluePathFamily s) e.measurable,
    show (fun p : (ι → C(ℝ≥0, ℝ)) × (ι → C(ℝ≥0, ℝ)) ↦ gluePathFamily s p.1 p.2) ∘ e =
      fun q i ↦ gluePath s (q i).1 (q i).2 from rfl,
    Measure.pi_map_pi fun _ ↦ (measurable_uncurry_gluePath s).aemeasurable]
  simp only [map_gluePath_canonicalWienerMeasure]

omit [DecidableEq ι] in
private lemma ae_zero_canonicalWienerFamilyMeasure :
    ∀ᵐ ω ∂(canonicalWienerFamilyMeasure ι), ∀ i : ι, ω i 0 = 0 := by
  rw [ae_all_iff]; intro i
  have heval : (canonicalWienerFamilyMeasure ι).map (fun ω : ι → C(ℝ≥0, ℝ) ↦ ω i) =
      canonicalWienerMeasure := by
    rw [canonicalWienerFamilyMeasure_def]; exact (measurePreserving_eval _ i).map_eq
  exact (ae_map_iff (measurable_pi_apply i).aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mp
    (heval.symm ▸ isPreBrownianReal_eval_canonicalWienerMeasure.eval_zero_ae_eq_zero)

private lemma pathStop_multivariateOUPathMap_gluePathFamily (M : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) (s : ℝ≥0)
    (ω₁ ω₂ : ι → C(ℝ≥0, ℝ)) :
    pathStop s (multivariateOUPathMap M b σ₀ x₀ (gluePathFamily s ω₁ ω₂)) =
      pathStop s (multivariateOUPathMap M b σ₀ x₀ ω₁) := by
  ext r i
  simp only [pathStop_apply, multivariateOUPathMap_apply, multivariateOUPathwise_apply,
    canonicalWienerFamilyProcess_apply]
  have hw_eq (u : ℝ≥0) (hu : u ≤ s) :
      (WithLp.toLp 2 fun j ↦ gluePathFamily s ω₁ ω₂ j u -
          gluePathFamily s ω₁ ω₂ j 0 : EuclideanSpace ℝ ι) =
        WithLp.toLp 2 fun j ↦ ω₁ j u - ω₁ j 0 := by
    ext j; simp [gluePathFamily, gluePath_apply_of_le hu, gluePath_apply_of_le (zero_le (a := s))]
  have hint_eq : (∫ u in (0 : ℝ)..(min r s : ℝ≥0), NormedSpace.exp (-(((min r s : ℝ≥0) : ℝ) - u) •
        toEuclideanCLM (𝕜 := ℝ) M) (WithLp.toLp 2 fun j ↦
          gluePathFamily s ω₁ ω₂ j u.toNNReal - gluePathFamily s ω₁ ω₂ j 0)) =
      ∫ u in (0 : ℝ)..(min r s : ℝ≥0), NormedSpace.exp (-(((min r s : ℝ≥0) : ℝ) - u) •
        toEuclideanCLM (𝕜 := ℝ) M) (WithLp.toLp 2 fun j ↦ ω₁ j u.toNNReal - ω₁ j 0) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le (min r s).coe_nonneg] at hu
      rw [hw_eq u.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans (min_le_right r s))]
  rw [hw_eq (min r s) (min_le_right r s), hint_eq]

private lemma pathShift_multivariateOUPathMap_gluePathFamily (M : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) (s : ℝ≥0)
    (ω₁ : ι → C(ℝ≥0, ℝ)) {ω₂ : ι → C(ℝ≥0, ℝ)} (hω₂ : ∀ i, ω₂ i 0 = 0) :
    pathShift s (multivariateOUPathMap M b σ₀ x₀ (gluePathFamily s ω₁ ω₂)) =
      multivariateOUPathMap M b σ₀ (multivariateOUPathMap M b σ₀ x₀ ω₁ s) ω₂ := by
  ext r i
  rw [pathShift_apply, add_comm r s, multivariateOUPathMap_apply, multivariateOUPathwise_add M b
    σ₀ x₀ (fun j ↦ by simp only [canonicalWienerFamilyProcess_apply]; exact
      (gluePathFamily s ω₁ ω₂ j).continuous) s r]
  have hstop_s : multivariateOUPathwise M b σ₀ x₀ (canonicalWienerFamilyProcess ι) s
      (gluePathFamily s ω₁ ω₂) = multivariateOUPathMap M b σ₀ x₀ ω₁ s := by
    simpa [pathStop_apply, multivariateOUPathMap_apply] using congrArg
      (fun γ : C(ℝ≥0, EuclideanSpace ℝ ι) ↦ γ s)
      (pathStop_multivariateOUPathMap_gluePathFamily M b σ₀ x₀ s ω₁ ω₂)
  have heq_w (u : ℝ≥0) :
      (WithLp.toLp 2 fun j ↦ (gluePathFamily s ω₁ ω₂ j (s + u) - gluePathFamily s ω₁ ω₂ j s) -
          (gluePathFamily s ω₁ ω₂ j (s + 0) - gluePathFamily s ω₁ ω₂ j s) :
          EuclideanSpace ℝ ι) = WithLp.toLp 2 fun j ↦ ω₂ j u - ω₂ j 0 := by
    ext j; simp only [gluePathFamily, add_zero, sub_self, sub_zero,
      gluePath_apply_of_ge (le_self_add : s ≤ s + u), gluePath_apply_of_le le_rfl,
      add_tsub_cancel_left, hω₂ j]
  simp only [hstop_s, multivariateOUPathMap_apply, multivariateOUPathwise_apply,
    canonicalWienerFamilyProcess_apply, heq_w]

private lemma measurable_multivariateOUPathLaw (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) : Measurable (multivariateOUPathLaw M b σ₀) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  let E := (fun p : EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ)) ↦
    multivariateOUPathMap M b σ₀ p.1 p.2) ⁻¹' A
  have hE : MeasurableSet E := (continuous_multivariateOUPathMap M b σ₀).measurable hA
  have heq : (fun x : EuclideanSpace ℝ ι ↦ multivariateOUPathLaw M b σ₀ x A) =
      fun x ↦ ∫⁻ ω, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, ω)
        ∂(canonicalWienerFamilyMeasure ι) := funext fun x ↦ by
    rw [multivariateOUPathLaw_def,
      Measure.map_apply (measurable_multivariateOUPathMap M b σ₀ x) hA,
      show (canonicalWienerFamilyMeasure ι) (multivariateOUPathMap M b σ₀ x ⁻¹' A) =
        ∫⁻ ω, (Prod.mk x ⁻¹' E).indicator (1 : (ι → C(ℝ≥0, ℝ)) → ℝ≥0∞) ω
          ∂(canonicalWienerFamilyMeasure ι) from
        (lintegral_indicator_one (hE.preimage measurable_prodMk_left)).symm]; rfl
  rw [heq]; exact (measurable_const.indicator hE).lintegral_prod_right'

/-- The canonical Ornstein–Uhlenbeck path law family `multivariateOUPathLaw M b σ₀` is a
Markov path law family on $C(\mathbb{R}_{\ge 0}, \mathbb{R}^\iota)$. -/
theorem isMarkovPathLawFamily_multivariateOUPathLaw (M : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) :
    IsMarkovPathLawFamily (multivariateOUPathLaw M b σ₀) := by
  refine IsMarkovPathLawFamily.mk (fun _ ↦ inferInstance) (fun x₀ ↦ ?_)
    (measurable_multivariateOUPathLaw M b σ₀) (fun s x₀ G H M₁ M₂ hG hH hG_bdd hH_bdd ↦ ?_)
  · rw [multivariateOUPathLaw_def, ae_map_iff
      (measurable_multivariateOUPathMap M b σ₀ x₀).aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
    exact Eventually.of_forall fun ω ↦ multivariateOUPathMap_zero M b σ₀ x₀ ω
  · let P := canonicalWienerFamilyMeasure ι
    let κ : Kernel (EuclideanSpace ℝ ι) C(ℝ≥0, EuclideanSpace ℝ ι) :=
      ⟨multivariateOUPathLaw M b σ₀, measurable_multivariateOUPathLaw M b σ₀⟩
    have : IsMarkovKernel κ := ⟨fun _ ↦ by dsimp [κ]; infer_instance⟩
    have hL_meas : Measurable (fun γ : C(ℝ≥0, EuclideanSpace ℝ ι) ↦
        G (pathStop s γ) * H (pathShift s γ)) :=
      (hG.comp (measurable_pathStop s)).mul (hH.comp (measurable_pathShift s))
    have hR_meas : Measurable (fun γ : C(ℝ≥0, EuclideanSpace ℝ ι) ↦
        G (pathStop s γ) * ∫ γ', H γ' ∂multivariateOUPathLaw M b σ₀ (γ s)) :=
      (hG.comp (measurable_pathStop s)).mul ((hH.stronglyMeasurable.integral_kernel
        (κ := κ)).measurable.comp (ContinuousMap.measurable_eval s))
    let F : (ι → C(ℝ≥0, ℝ)) → ℝ := fun ω ↦
      G (pathStop s (multivariateOUPathMap M b σ₀ x₀ ω)) *
        H (pathShift s (multivariateOUPathMap M b σ₀ x₀ ω))
    have hm_snd := measurable_multivariateOUPathMap (ι := ι) M b σ₀ x₀
    have hF_meas : Measurable F := hL_meas.comp hm_snd
    have hF_int : Integrable F P := Integrable.mono' (integrable_const (M₁ * M₂))
      hF_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hG_bdd _) (hH_bdd _) (abs_nonneg _)
          ((abs_nonneg _).trans (hG_bdd (ContinuousMap.const ℝ≥0 x₀))))
    have hmap_glue := map_gluePathFamily_canonicalWienerFamilyMeasure (ι := ι) s
    have hFg_int : Integrable (fun p : (ι → C(ℝ≥0, ℝ)) × (ι → C(ℝ≥0, ℝ)) ↦
        F (gluePathFamily s p.1 p.2)) (P.prod P) := by
      change Integrable (F ∘ fun p ↦ gluePathFamily s p.1 p.2) (P.prod P)
      rw [← integrable_map_measure hF_meas.aestronglyMeasurable
        (measurable_uncurry_gluePathFamily s).aemeasurable, hmap_glue]; exact hF_int
    rw [multivariateOUPathLaw_def,
      integral_map hm_snd.aemeasurable hL_meas.aestronglyMeasurable,
      integral_map hm_snd.aemeasurable hR_meas.aestronglyMeasurable]
    calc ∫ ω, F ω ∂P
        = ∫ p, F (gluePathFamily s p.1 p.2) ∂(P.prod P) := by
          dsimp only [P]
          conv_lhs => rw [← hmap_glue]
          exact integral_map (μ := (canonicalWienerFamilyMeasure ι).prod
            (canonicalWienerFamilyMeasure ι))
            (measurable_uncurry_gluePathFamily s).aemeasurable
            hF_meas.aestronglyMeasurable
      _ = ∫ ω₁, (∫ ω₂, F (gluePathFamily s ω₁ ω₂) ∂P) ∂P := integral_prod _ hFg_int
      _ = ∫ ω₁, G (pathStop s (multivariateOUPathMap M b σ₀ x₀ ω₁)) *
            (∫ γ', H γ' ∂multivariateOUPathLaw M b σ₀
              (multivariateOUPathMap M b σ₀ x₀ ω₁ s)) ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω₁ ↦ ?_); dsimp only
          have hae : (fun ω₂ ↦ F (gluePathFamily s ω₁ ω₂)) =ᵐ[P] fun ω₂ ↦
              G (pathStop s (multivariateOUPathMap M b σ₀ x₀ ω₁)) *
                H (multivariateOUPathMap M b σ₀ (multivariateOUPathMap M b σ₀ x₀ ω₁ s) ω₂) := by
            filter_upwards [ae_zero_canonicalWienerFamilyMeasure (ι := ι)] with ω₂ hω₂0
            dsimp only [F]; rw [pathStop_multivariateOUPathMap_gluePathFamily,
              pathShift_multivariateOUPathMap_gluePathFamily M b σ₀ x₀ s ω₁ hω₂0]
          rw [integral_congr_ae hae, integral_const_mul, multivariateOUPathLaw_def,
            integral_map (measurable_multivariateOUPathMap M b σ₀ _).aemeasurable
              hH.aestronglyMeasurable]

/-- The canonical Ornstein–Uhlenbeck path law family `multivariateOUPathLaw M b σ₀` is a
Feller path law family on $C(\mathbb{R}_{\ge 0}, \mathbb{R}^\iota)$. -/
theorem isFellerPathLawFamily_multivariateOUPathLaw (M : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) :
    IsFellerPathLawFamily (multivariateOUPathLaw M b σ₀) := by
  refine ⟨isMarkovPathLawFamily_multivariateOUPathLaw M b σ₀, fun f ↦ ?_⟩
  rw [show (fun x₀ : EuclideanSpace ℝ ι ↦ ∫ γ, f γ ∂multivariateOUPathLaw M b σ₀ x₀) =
      fun x₀ ↦ ∫ ω, f (multivariateOUPathMap M b σ₀ x₀ ω) ∂(canonicalWienerFamilyMeasure ι) from
    funext fun x₀ ↦ by rw [multivariateOUPathLaw_def, integral_map
      (measurable_multivariateOUPathMap M b σ₀ x₀).aemeasurable
      f.continuous.measurable.aestronglyMeasurable], continuous_iff_continuousAt]
  exact fun x₀ ↦ continuousAt_of_dominated (bound := fun _ ↦ ‖f‖)
    (.of_forall fun x ↦ (f.continuous.comp ((continuous_multivariateOUPathMap M b σ₀).comp
      (.prodMk_right x))).measurable.aestronglyMeasurable)
    (.of_forall fun _ ↦ .of_forall fun _ ↦ f.norm_coe_le_norm _) (integrable_const _)
    (.of_forall fun ω ↦ (f.continuous.comp
      ((continuous_multivariateOUPathMap M b σ₀).comp (.prodMk_left ω))).continuousAt)

private lemma sum_smul_sub_real_by_parts (a X : ℕ → ℝ) (hX0 : X 0 = 0) (M : ℕ) :
    ∑ k ∈ Finset.range M, a (k + 1) * (X (k + 1) - X k) =
      a M * X M - ∑ k ∈ Finset.range M, (a (k + 1) - a k) * X k := by
  induction M with
  | zero => simp [hX0]
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

omit [Fintype ι] [DecidableEq ι] in
private lemma tendsto_riemannSum_deriv_mul {t : ℝ≥0} (ht : 0 < t)
    {ψ ψ' g : ℝ → ℝ} (hψ : ∀ u, HasDerivAt ψ (ψ' u) u) (hψ' : Continuous ψ')
    (hg : Continuous g) (sample : ℕ → ℕ → ℝ≥0)
    (hsample : ∀ m (k : ℕ), ((k : ℕ) : ℝ≥0) * t / (m + 1) ≤ sample m k ∧
      sample m k ≤ ((k + 1 : ℕ) : ℝ≥0) * t / (m + 1)) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
        (ψ ((((k + 1 : ℕ) : ℝ≥0) * t / (m + 1) : ℝ≥0) : ℝ) -
          ψ (((k : ℝ≥0) * t / (m + 1) : ℝ≥0) : ℝ)) * g (sample m k))
      atTop (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), ψ' u * g u)) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  let τ : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) * t / (m + 1)
  let F : ℝ → ℝ := fun u ↦ ψ' u * g u; have hF_cont : Continuous F := hψ'.mul hg
  obtain ⟨Cψ', hCψ'⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := t)).image hψ' |>.isBounded.exists_norm_le
  let K : ℝ := max Cψ' 0 + 1; have hK_pos : 0 < K := by positivity
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := t)).uniformContinuousOn_of_continuous hg.continuousOn)
    (ε / (2 * K * t)) (div_pos hε (by positivity))
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  filter_upwards [eventually_ge_atTop N] with m hm
  let M : ℕ := m + 1
  have h2 : (N : ℝ) ≤ M := by exact_mod_cast hm.trans (Nat.le_succ m)
  have hmesh : (t : ℝ) / M < δ := (div_lt_iff₀ (by positivity : (0 : ℝ) < M)).mpr
    (((div_lt_iff₀ hδ_pos).mp hN).trans_le (by nlinarith))
  have hτ_mono : Monotone (τ m) := fun i j hij ↦ by dsimp only [τ]; gcongr
  have hτ0 : τ m 0 = 0 := by simp [τ]
  have hτM : τ m M = t := by ext; simp [τ, M]
  have hsum_int : (∑ k ∈ Finset.range M, (ψ (τ m (k + 1)) - ψ (τ m k)) * g (sample m k)) =
      ∑ k ∈ Finset.range M, ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), ψ' u * g (sample m k) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hψ u)
        (hψ'.intervalIntegrable _ _), intervalIntegral.integral_mul_const]
  have hsplit : (∫ u in (0 : ℝ)..(t : ℝ), F u) =
      ∑ k ∈ Finset.range M, ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), F u := by
    rw [show (0 : ℝ) = (τ m 0 : ℝ) by simp [hτ0], show (t : ℝ) = (τ m M : ℝ) by simp [hτM]]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k ↦ (τ m k : ℝ)) fun k _ ↦ hF_cont.intervalIntegrable _ _).symm
  rw [Real.dist_eq]
  change |∑ k ∈ Finset.range M, (ψ (τ m (k + 1)) - ψ (τ m k)) * g (sample m k) -
    ∫ u in (0 : ℝ)..(t : ℝ), F u| < ε
  rw [hsum_int, hsplit, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum
    (g := fun k ↦ (ε / (2 * t)) * ((τ m (k + 1) : ℝ) - (τ m k : ℝ))) fun k hk ↦ ?_).trans_lt ?_)
  · have hk_le : (τ m k : ℝ) ≤ (τ m (k + 1) : ℝ) := by exact_mod_cast hτ_mono (Nat.le_succ k)
    rw [← intervalIntegral.integral_sub ((hψ'.mul_const _).intervalIntegrable _ _)
        (hF_cont.intervalIntegrable _ _), ← Real.norm_eq_abs,
      ← abs_of_nonneg (sub_nonneg.mpr hk_le)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    rw [uIoc_of_le hk_le] at hu
    have hk1_t : (τ m (k + 1) : ℝ) ≤ t := by
      rw [← hτM]; exact_mod_cast hτ_mono (Finset.mem_range.mp hk)
    have hu_Icc : u ∈ Icc 0 (t : ℝ) := ⟨(τ m k).coe_nonneg.trans hu.1.le, hu.2.trans hk1_t⟩
    have hstep : (τ m (k + 1) : ℝ) - (τ m k : ℝ) = (t : ℝ) / M := by
      simp only [τ, M, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
        NNReal.coe_one, Nat.cast_add, Nat.cast_one]; ring
    have hg_diff : |g (sample m k) - g u| < ε / (2 * K * t) := by
      simpa only [Real.dist_eq] using hδ _ ⟨(τ m k).coe_nonneg.trans
        (NNReal.coe_le_coe.mpr (hsample m k).1), (NNReal.coe_le_coe.mpr (hsample m k).2).trans
        hk1_t⟩ _ hu_Icc (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2,
          NNReal.coe_le_coe.mpr (hsample m k).1, NNReal.coe_le_coe.mpr (hsample m k).2])
    have hψ'_le : |ψ' u| ≤ K := by
      have h1 : |ψ' u| ≤ Cψ' := by simpa [Real.norm_eq_abs] using hCψ' (ψ' u) ⟨u, hu_Icc, rfl⟩
      linarith [le_max_left Cψ' 0]
    dsimp only [F]; rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact (mul_le_mul hψ'_le hg_diff.le (abs_nonneg _) hK_pos.le).trans_eq (by field_simp)
  · rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ (τ m k : ℝ)), hτM, hτ0, NNReal.coe_zero,
      sub_zero, show ε / (2 * t) * t = ε / 2 by field_simp]; linarith

private lemma wVec_eq_sum_single (w : ι → ℝ) :
    (WithLp.toLp 2 w : EuclideanSpace ℝ ι) = ∑ i : ι, w i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

private lemma norm_wienerSum_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (τ : ℕ → ℝ≥0) (hτ : Monotone τ)
    (c : ℕ → ℝ) (M : ℕ) :
    ‖∑ k ∈ Finset.range M, c k • (hB.toL2 (τ (k + 1)) - hB.toL2 (τ k))‖ ^ 2 =
      ∑ k ∈ Finset.range M, c k ^ 2 * ((τ (k + 1) : ℝ) - (τ k : ℝ)) := by
  let v : ℕ → Lp ℝ 2 P := fun k ↦ c k • (hB.toL2 (τ (k + 1)) - hB.toL2 (τ k))
  have hinner_lt {j k : ℕ} (hjk : j < k) : ⟪v j, v k⟫_ℝ = 0 := by
    have h1 := hτ (Nat.le_succ j); have h2 := hτ hjk; have h3 := hτ (Nat.le_succ k)
    dsimp only [v]; rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, hB.inner_toL2, hB.inner_toL2, hB.inner_toL2, hB.inner_toL2,
      min_eq_left (h2.trans h3), min_eq_left h2, min_eq_left (h1.trans (h2.trans h3)),
      min_eq_left (h1.trans h2)]; ring
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [inner_sum]
  refine (Finset.sum_eq_single k (fun j _ hj ↦ (lt_or_gt_of_ne hj).elim
    (fun h ↦ by rw [real_inner_comm]; exact hinner_lt h) hinner_lt)
    (fun hk' ↦ absurd hk hk')).trans ?_
  have h1 := hτ (Nat.le_succ k); dsimp only [v]
  rw [inner_smul_left, inner_smul_right, conj_trivial, inner_sub_left, inner_sub_right,
    inner_sub_right, hB.inner_toL2, hB.inner_toL2, hB.inner_toL2, hB.inner_toL2,
    min_self, min_eq_right h1, min_eq_left h1, min_self]; ring

private lemma intervalIntegral_finset_sum {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf' : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    have hsum : IntervalIntegrable (fun u ↦ ∑ j ∈ s, f j u) volume a b := by
      convert IntervalIntegrable.sum s hf' using 1; ext u; simp
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum, ih hf']

/-- **Gaussian marginal law of the canonical OU path law**: at any time $t \ge 0$, evaluating
$\gamma \mapsto \gamma(t)$ under `multivariateOUPathLaw M b σ₀ x₀` has distribution
`multivariateOUKernel M b σ₀ t x₀`. -/
theorem hasLaw_eval_multivariateOUPathLaw (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℝ≥0) :
    HasLaw (fun γ : C(ℝ≥0, EuclideanSpace ℝ ι) ↦ γ t)
      (multivariateOUKernel M b σ₀ t x₀) (multivariateOUPathLaw M b σ₀ x₀) := by
  refine ⟨(ContinuousMap.measurable_eval t).aemeasurable, ?_⟩
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
  · rw [show ((0 : ℝ≥0) : ℝ) = 0 from rfl, multivariateOUKernel_zero, Kernel.id_apply]
    have hae : (fun γ : C(ℝ≥0, EuclideanSpace ℝ ι) ↦ γ 0) =ᵐ[multivariateOUPathLaw M b σ₀ x₀]
        fun _ ↦ x₀ := by
      rw [multivariateOUPathLaw_def]
      exact (ae_map_iff (measurable_multivariateOUPathMap M b σ₀ x₀).aemeasurable
        (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mpr
        (Eventually.of_forall fun ω ↦ multivariateOUPathMap_zero M b σ₀ x₀ ω)
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  · let P := canonicalWienerFamilyMeasure ι
    have hP := (isBrownianVector_canonicalWienerFamilyProcess ι).isPreBrownianReal
    rw [multivariateOUPathLaw_def, Measure.map_map (ContinuousMap.measurable_eval t)
        (measurable_multivariateOUPathMap M b σ₀ x₀),
      multivariateOUKernel_of_nonneg M b σ₀ t.coe_nonneg x₀]
    apply Measure.ext_of_charFun; ext ξ
    let A := toEuclideanCLM (𝕜 := ℝ) M; let m₀ := multivariateOUMean M b (t : ℝ) x₀
    let E : ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
      fun s ↦ NormedSpace.exp (-((t : ℝ) - s) • A)
    let φ : ι → ℝ → ℝ := fun i s ↦ ⟪E s (EuclideanSpace.single i 1), ξ⟫_ℝ
    let φ' : ι → ℝ → ℝ := fun i s ↦ ⟪A (E s (EuclideanSpace.single i 1)), ξ⟫_ℝ
    have hE_cont : Continuous E := NormedSpace.exp_continuous.comp
      ((continuous_const.sub continuous_id).neg.smul continuous_const)
    have hφ_deriv (i : ι) (s : ℝ) : HasDerivAt (φ i) (φ' i s) s := by
      let v₀ := NormedSpace.exp (-(t : ℝ) • A) (EuclideanSpace.single i (1 : ℝ))
      let L₁ := (innerSL ℝ ξ).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) v₀)
      have hmul (u : ℝ) : NormedSpace.exp (u • A) v₀ = E u (EuclideanSpace.single i (1 : ℝ)) := by
        dsimp only [v₀, E]; rw [← mul_apply_eq_comp, ← exp_add_smul_clm',
          show u + -(t : ℝ) = -((t : ℝ) - u) by ring]
      exact ((L₁.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_exp_smul_const' A s)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
          simp only [Function.comp_apply, L₁, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.apply_apply, innerSL_apply_apply, hmul, φ,
            real_inner_comm _ ξ])).congr_deriv (by
          simp only [L₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
            innerSL_apply_apply, mul_apply_eq_comp, hmul, φ', real_inner_comm _ ξ])
    have hφ'_cont (i : ι) : Continuous (φ' i) :=
      (A.continuous.comp (hE_cont.clm_apply continuous_const)).inner continuous_const
    have hφ_cont (i : ι) : Continuous (φ i) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hφ_deriv i s).continuousAt
    have hX_inner (ω : ι → C(ℝ≥0, ℝ)) : ⟪multivariateOUPathMap M b σ₀ x₀ ω t, ξ⟫_ℝ =
        ⟪m₀, ξ⟫_ℝ + σ₀ * ∑ i : ι, (φ i t * (ω i t - ω i 0) -
          ∫ u in (0 : ℝ)..(t : ℝ), φ' i u * (ω i u.toNNReal - ω i 0)) := by
      let wVec : ℝ≥0 → EuclideanSpace ℝ ι := fun s ↦ WithLp.toLp 2 fun i ↦ ω i s - ω i 0
      have hw_t : ⟪wVec t, ξ⟫_ℝ = ∑ i : ι, φ i t * (ω i t - ω i 0) := by
        dsimp only [wVec]; rw [wVec_eq_sum_single, sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [real_inner_smul_left, show φ i t = ⟪EuclideanSpace.single i 1, ξ⟫_ℝ by simp [φ, E],
            mul_comm]
      let Lξ : EuclideanSpace ℝ ι →L[ℝ] ℝ := (innerSL ℝ ξ).comp A
      have hcomm_sum : ⟪A (∫ u in (0 : ℝ)..(t : ℝ), E u (wVec u.toNNReal)), ξ⟫_ℝ =
          ∑ i : ι, ∫ u in (0 : ℝ)..(t : ℝ), φ' i u * (ω i u.toNNReal - ω i 0) := by
        have hint_w : IntervalIntegrable (fun u : ℝ ↦ E u (wVec u.toNNReal)) volume 0 (t : ℝ) :=
          (hE_cont.clm_apply ((PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).comp ((continuous_pi fun i ↦
            (ω i).continuous.sub continuous_const).comp
            continuous_real_toNNReal))).intervalIntegrable 0 (t : ℝ)
        rw [show ⟪A (∫ u in (0 : ℝ)..(t : ℝ), E u (wVec u.toNNReal)), ξ⟫_ℝ =
            Lξ (∫ u in (0 : ℝ)..(t : ℝ), E u (wVec u.toNNReal)) by
              simp [Lξ, innerSL_apply_apply, real_inner_comm],
          ← Lξ.intervalIntegral_comp_comm hint_w]
        simp_rw [show ∀ u : ℝ, Lξ (E u (wVec u.toNNReal)) =
            ∑ i : ι, φ' i u * (ω i u.toNNReal - ω i 0) from fun u ↦ by
          simp only [Lξ, ContinuousLinearMap.comp_apply, innerSL_apply_apply]; dsimp only [wVec]
          rw [wVec_eq_sum_single, map_sum, map_sum, inner_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, map_smul, real_inner_smul_right, real_inner_comm, mul_comm]]
        exact intervalIntegral_finset_sum _ _ fun i _ ↦ ((hφ'_cont i).mul (((ω i).continuous.sub
          continuous_const).comp continuous_real_toNNReal)).intervalIntegrable 0 (t : ℝ)
      rw [multivariateOUPathMap_apply, multivariateOUPathwise_apply]
      dsimp only [canonicalWienerFamilyProcess_apply]
      change ⟪m₀ + σ₀ • wVec t -
        σ₀ • (A (∫ u in (0 : ℝ)..(t : ℝ), E u (wVec u.toNNReal))), ξ⟫_ℝ = _
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hw_t, hcomm_sum, add_sub_assoc, ← mul_sub, ← Finset.sum_sub_distrib]
    let τ : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) * t / (m + 1)
    let R : ℕ → ι → C(ℝ≥0, ℝ) → ℝ := fun m i γ ↦
      ∑ k ∈ Finset.range (m + 1), φ i (τ m (k + 1)) * (γ (τ m (k + 1)) - γ (τ m k))
    have hR_cont (m : ℕ) (i : ι) : Continuous (R m i) := continuous_finsetSum _ fun k _ ↦
      continuous_const.mul ((continuous_eval.comp (continuous_id.prodMk continuous_const)).sub
        (continuous_eval.comp (continuous_id.prodMk continuous_const)))
    let stepLp : ℕ → ι → Lp ℝ 2 (timeMeasure t) := fun m i ↦
      ∑ k ∈ Finset.range (m + 1), indicatorConstLp 2 (s := Ioc (τ m k) (τ m (k + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (φ i (τ m (k + 1)))
    have hτ_mono (m : ℕ) : Monotone (τ m) := fun a b hab ↦ by dsimp only [τ]; gcongr
    have hτM (m : ℕ) : τ m (m + 1) = t := by ext; simp [τ]
    have hstep_eq (m : ℕ) (i : ι) : (hP i).wienerIntegralL2 t (stepLp m i) =
        ∑ k ∈ Finset.range (m + 1), φ i (τ m (k + 1)) • ((hP i).toL2 (τ m (k + 1)) -
          (hP i).toL2 (τ m k)) := by
      dsimp only [stepLp]; rw [map_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : τ m (k + 1) ≤ t := by rw [← hτM m]; exact hτ_mono m (Finset.mem_range.mp hk)
      rw [(hP i).wienerIntegralL2_indicatorConstLp_Ioc_of_le t
        (hτ_mono m (Nat.le_succ k)), min_eq_left hk1,
        min_eq_left ((hτ_mono m (Nat.le_succ k)).trans hk1)]
    have hR_ae_wiener (m : ℕ) (i : ι) : (fun ω : ι → C(ℝ≥0, ℝ) ↦ R m i (ω i)) =ᵐ[P]
        ⇑((hP i).wienerIntegralL2 t (stepLp m i)) := by
      rw [hstep_eq m i]
      have hterm : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (m + 1), (φ i (τ m (k + 1)) •
          ((hP i).toL2 (τ m (k + 1)) - (hP i).toL2 (τ m k))) ω =
          φ i (τ m (k + 1)) * (ω i (τ m (k + 1)) - ω i (τ m k)) :=
        (eventually_all_finset (Finset.range (m + 1))).mpr fun k _ ↦ by
          filter_upwards [Lp.coeFn_smul (φ i (τ m (k + 1))) ((hP i).toL2 (τ m (k + 1)) -
            (hP i).toL2 (τ m k)), Lp.coeFn_sub ((hP i).toL2 (τ m (k + 1)))
            ((hP i).toL2 (τ m k)), (hP i).coeFn_toL2 (τ m (k + 1)),
            (hP i).coeFn_toL2 (τ m k)] with ω hsm hsb h1 h0
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            canonicalWienerFamilyProcess_apply] at hsm hsb h1 h0; rw [hsm, hsb, h1, h0]
      filter_upwards [Lp.coeFn_finsetSum (s := Finset.range (m + 1)) (fun k ↦ φ i (τ m (k + 1)) •
        ((hP i).toL2 (τ m (k + 1)) - (hP i).toL2 (τ m k))), hterm] with ω hs ht'
      rw [hs, Finset.sum_apply, Finset.sum_congr rfl ht']
    have hnorm_step (m : ℕ) (i : ι) : ‖stepLp m i‖ ^ 2 = ∑ k ∈ Finset.range (m + 1),
        φ i (τ m (k + 1)) ^ 2 * ((τ m (k + 1) : ℝ) - (τ m k : ℝ)) := by
      rw [← (hP i).norm_wienerIntegralL2 t (stepLp m i), hstep_eq m i]
      exact norm_wienerSum_sq (hP i) (τ m) (hτ_mono m) (fun k ↦ φ i (τ m (k + 1))) (m + 1)
    have hR_tend (ω : ι → C(ℝ≥0, ℝ)) (i : ι) : Tendsto (fun m ↦ R m i (ω i)) atTop
        (𝓝 (φ i t * (ω i t - ω i 0) -
          ∫ u in (0 : ℝ)..(t : ℝ), φ' i u * (ω i u.toNNReal - ω i 0))) := by
      have hbp (m : ℕ) : R m i (ω i) = φ i t * (ω i t - ω i 0) - ∑ k ∈ Finset.range (m + 1),
          (φ i (τ m (k + 1)) - φ i (τ m k)) * (ω i (τ m k) - ω i 0) := by
        have heq := sum_smul_sub_real_by_parts (fun k ↦ φ i (τ m k))
          (fun k ↦ ω i (τ m k) - ω i 0) (by simp [τ]) (m + 1)
        rw [hτM m] at heq; convert heq using 2 with k; ring
      simp_rw [hbp]; refine tendsto_const_nhds.sub ?_
      simpa only [Pi.sub_apply, Function.comp_apply, Real.toNNReal_coe] using
        tendsto_riemannSum_deriv_mul ht (hφ_deriv i) (hφ'_cont i)
          (((ω i).continuous.comp continuous_real_toNNReal).sub (continuous_const (y := ω i 0)))
          τ fun m k ↦ ⟨le_rfl, by dsimp only [τ]; gcongr; exact Nat.le_succ k⟩
    have hLHS : Tendsto (fun m : ℕ ↦ ∫ ω, Complex.exp (((⟪m₀, ξ⟫_ℝ +
        σ₀ * ∑ i : ι, R m i (ω i) : ℝ) : ℂ) * Complex.I) ∂P) atTop
        (𝓝 (charFun (P.map ((fun γ : C(ℝ≥0, EuclideanSpace ℝ ι) ↦ γ t) ∘
          multivariateOUPathMap M b σ₀ x₀)) ξ)) := by
      rw [show charFun (P.map ((fun γ : C(ℝ≥0, EuclideanSpace ℝ ι) ↦ γ t) ∘
          multivariateOUPathMap M b σ₀ x₀)) ξ = ∫ ω, Complex.exp (((⟪multivariateOUPathMap M b σ₀
            x₀ ω t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂P by
        rw [charFun_apply]
        exact integral_map (((ContinuousMap.measurable_eval t).comp
          (measurable_multivariateOUPathMap M b σ₀ x₀)).aemeasurable)
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const)).mul
            continuous_const)).aestronglyMeasurable]
      refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ)) (fun m ↦
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.add
          (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (hR_cont m i).comp
            (continuous_apply i))))).mul (continuous_const (y := Complex.I)))
          ).aestronglyMeasurable) (integrable_const 1)
        (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
        (Eventually.of_forall fun ω ↦ by
          rw [hX_inner ω]; exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul
            (continuous_const (y := Complex.I)))).continuousAt.tendsto.comp
            (tendsto_const_nhds.add ((tendsto_finsetSum _ fun i _ ↦ hR_tend ω i).const_mul σ₀)))
    have hRHS_eq (m : ℕ) : ∫ ω, Complex.exp (((⟪m₀, ξ⟫_ℝ +
        σ₀ * ∑ i : ι, R m i (ω i) : ℝ) : ℂ) * Complex.I) ∂P = Complex.exp (⟪m₀, ξ⟫_ℝ *
          Complex.I - (σ₀ ^ 2 * ∑ i : ι, ‖stepLp m i‖ ^ 2 : ℝ) / 2) := by
      simp_rw [show ∀ ω : ι → C(ℝ≥0, ℝ), Complex.exp (((⟪m₀, ξ⟫_ℝ +
          σ₀ * ∑ i : ι, R m i (ω i) : ℝ) : ℂ) * Complex.I) = Complex.exp (⟪m₀, ξ⟫_ℝ * Complex.I) *
            ∏ i : ι, Complex.exp (((σ₀ * R m i (ω i) : ℝ) : ℂ) * Complex.I) from fun ω ↦ by
        rw [← Complex.exp_sum, ← Complex.exp_add]; congr 1; push_cast
        rw [Finset.mul_sum, add_mul, Finset.sum_mul], integral_const_mul]
      have hindep : iIndepFun (fun i (ω : ι → C(ℝ≥0, ℝ)) ↦ ω i) P := by
        rw [show P = Measure.pi fun _ : ι ↦ canonicalWienerMeasure from
          canonicalWienerFamilyMeasure_def ι]; exact iIndepFun_pi fun _ ↦ aemeasurable_id
      have hind_int := hindep.integral_fun_prod_comp (X := fun i (ω : ι → C(ℝ≥0, ℝ)) ↦ ω i)
        (f := fun i γ ↦ Complex.exp (((σ₀ * R m i γ : ℝ) : ℂ) * Complex.I))
        (fun i ↦ (measurable_pi_apply i).aemeasurable)
        (fun i ↦ (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (hR_cont m i))).mul continuous_const)).aestronglyMeasurable)
      rw [hind_int]
      have hfac (i : ι) : ∫ ω, Complex.exp (((σ₀ * R m i (ω i) : ℝ) : ℂ) * Complex.I) ∂P =
          Complex.exp (-(σ₀ ^ 2 * ‖stepLp m i‖ ^ 2 : ℝ) / 2) := by
        have hlaw := ((hP i).hasLaw_wienerIntegralL2 t (stepLp m i)).congr
          (by simpa only [P] using hR_ae_wiener m i)
        have hcg : Complex.exp (-(σ₀ ^ 2 * ‖stepLp m i‖ ^ 2 : ℝ) / 2) =
            charFun (gaussianReal 0 (‖stepLp m i‖₊ ^ 2)) σ₀ := by
          rw [charFun_gaussianReal]; congr 1; push_cast; ring
        have hg_meas : AEStronglyMeasurable
            (fun x : ℝ ↦ Complex.exp ((σ₀ : ℂ) * (x : ℂ) * Complex.I))
            ((canonicalWienerFamilyMeasure ι).map (fun ω : ι → C(ℝ≥0, ℝ) ↦ R m i (ω i))) :=
          (Complex.continuous_exp.comp (((continuous_const (y := (σ₀ : ℂ))).mul
            Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
        dsimp only [P]
        rw [hcg, charFun_apply_real, ← hlaw.map_eq,
          integral_map (φ := fun ω : ι → C(ℝ≥0, ℝ) ↦ R m i (ω i))
            ((hR_cont m i).measurable.comp (measurable_pi_apply i)).aemeasurable hg_meas]
        simp_rw [Complex.ofReal_mul]
      simp_rw [hfac, ← Complex.exp_sum, ← Complex.exp_add]; congr 1; push_cast
      rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    have hRHS : Tendsto (fun m : ℕ ↦ Complex.exp (⟪m₀, ξ⟫_ℝ * Complex.I -
        (σ₀ ^ 2 * ∑ i : ι, ‖stepLp m i‖ ^ 2 : ℝ) / 2)) atTop
        (𝓝 (charFun (multivariateGaussian m₀ (multivariateOUCov M σ₀ t)) ξ)) := by
      have hvar_tend (i : ι) : Tendsto (fun m ↦ ‖stepLp m i‖ ^ 2) atTop
          (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), φ i u ^ 2)) := by
        simp_rw [hnorm_step]
        have h := tendsto_riemannSum_deriv_mul ht (fun u ↦ hasDerivAt_id u) continuous_const
          ((hφ_cont i).pow 2) (fun m k ↦ τ m (k + 1))
          (fun m k ↦ ⟨by dsimp only [τ]; gcongr; exact Nat.le_succ k, le_rfl⟩)
        simp only [id_eq, one_mul, Pi.pow_apply] at h
        exact h.congr fun m ↦ Finset.sum_congr rfl fun k _ ↦ by dsimp only [τ]; push_cast; ring
      have hsum_eq : σ₀ ^ 2 * ∑ i : ι, ∫ u in (0 : ℝ)..(t : ℝ), φ i u ^ 2 =
          ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp := by
        rw [← intervalIntegral_finset_sum Finset.univ (fun i u ↦ φ i u ^ 2) fun i _ ↦
            ((hφ_cont i).pow 2).intervalIntegrable 0 (t : ℝ),
          dotProduct_multivariateOUCov_mulVec M σ₀ t.coe_nonneg ξ]
        congr 1
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun u : ℝ ↦ ‖(NormedSpace.exp (-u • A)).adjoint ξ‖ ^ 2) (t : ℝ) (a := (0 : ℝ)) (b := t)
        rw [sub_zero, sub_self] at hcomp; rw [← hcomp]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [φ, E]; rw [Real.norm_eq_abs, sq_abs]
        rw [← ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_left,
          conj_trivial, one_mul]
      have hsum_var := hsum_eq ▸ (tendsto_finsetSum _ fun i _ ↦ hvar_tend i).const_mul (σ₀ ^ 2)
      rw [charFun_multivariateGaussian (posSemidef_multivariateOUCov M σ₀ t) ξ, real_inner_comm ξ]
      exact Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hsum_var).div_const 2))
    simp_rw [hRHS_eq] at hLHS; exact tendsto_nhds_unique hLHS hRHS

end PathLawAndGaussianMarginals

end ProbabilityTheory

namespace TauCeti.Probability

section PathLawTransfer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def contPathModification {Ω : Type*} (W : ι → ℝ≥0 → Ω → ℝ)
    (ω : Ω) (i : ι) : C(ℝ≥0, ℝ) :=
  @dite _ (Continuous fun t ↦ W i t ω) (Classical.propDecidable _)
    (fun h ↦ ⟨fun t ↦ W i t ω, h⟩) (fun _ ↦ 0)

omit [Fintype ι] [DecidableEq ι] in
private lemma aemeasurable_contPathModification {Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {Q : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsBrownianVector W Q) :
    AEMeasurable (contPathModification W) Q :=
  aemeasurable_pi_iff.mpr fun i ↦ (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr
    fun t _ ↦ ((hW.isPreBrownianReal i).aemeasurable t).congr (by
      filter_upwards [hW.ae_continuous i] with ω hω; simp [contPathModification, hω])

omit [DecidableEq ι] in
private lemma map_contPathModification_eq_canonicalWienerFamilyMeasure
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianVector W Q) :
    Q.map (contPathModification W) = canonicalWienerFamilyMeasure ι := by
  have := hW.isProbabilityMeasure; have hae := aemeasurable_contPathModification hW
  have hcoord (i : ι) : Q.map (fun ω ↦ contPathModification W ω i) = canonicalWienerMeasure := by
    have hae_i : AEMeasurable (fun ω ↦ contPathModification W ω i) Q :=
      (measurable_pi_apply i).comp_aemeasurable hae
    have : IsProbabilityMeasure (Q.map (fun ω ↦ contPathModification W ω i)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hae_i .univ, preimage_univ, measure_univ]⟩
    refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
    have hmap_mk : (Q.map (fun ω ↦ contPathModification W ω i)).map
        (ContinuousMap.evalFinset I) =
        Q.map (fun ω ↦ ContinuousMap.evalFinset I (contPathModification W ω i)) := by
      rw [Measure.map_congr hae_i.ae_eq_mk,
        Measure.map_map (ContinuousMap.measurable_evalFinset I) hae_i.measurable_mk]
      exact Measure.map_congr (hae_i.ae_eq_mk.symm.fun_comp (ContinuousMap.evalFinset I))
    have hcongr : (fun ω ↦ ContinuousMap.evalFinset I (contPathModification W ω i)) =ᵐ[Q]
        fun ω ↦ I.restrict fun x ↦ W i x ω := by
      filter_upwards [hW.ae_continuous i] with ω hω; ext t; simp [contPathModification, hω]
    rw [hmap_mk, Measure.map_congr hcongr, ((hW.isPreBrownianReal i).hasLaw I).map_eq,
      ← (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).map_eq,
      show (ContinuousMap.evalFinset I : C(ℝ≥0, ℝ) → I → ℝ) = fun ω x ↦ ω x.val from
        funext fun ω ↦ funext fun x ↦ ContinuousMap.evalFinset_apply I ω x]; rfl
  rw [canonicalWienerFamilyMeasure_def]; refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply_of_aemeasurable hae (MeasurableSet.univ_pi hs)]
  have hB (i : ι) : ∃ B : Set (↥(Set.univ : Set ℝ≥0) → ℝ), MeasurableSet B ∧
      (fun γ : C(ℝ≥0, ℝ) ↦ Set.univ.domRestrict γ) ⁻¹' B = s i :=
    MeasurableSpace.measurableSet_comap.mp
      ((ContinuousMap.measurableSpace_eq_comap_domRestrict_of_dense (T := ℝ≥0) (E := ℝ)
        dense_univ) ▸ hs i)
  choose B hB_meas hB_pre using hB
  let Y : ι → Ω → ↥(Set.univ : Set ℝ≥0) → ℝ := fun i ω t ↦ W i t.val ω
  have hY : iIndepFun Y Q := hW.iIndepFun.comp
    (fun _ (f : ℝ≥0 → ℝ) (t : ↥(Set.univ : Set ℝ≥0)) ↦ f t.val)
    (fun _ ↦ Measurable.of_eval fun t ↦ measurable_pi_apply t.val)
  have hmem (i : ι) : ∀ᵐ ω ∂Q, (contPathModification W ω i ∈ s i ↔ Y i ω ∈ B i) := by
    filter_upwards [hW.ae_continuous i] with ω hω
    rw [← hB_pre i, mem_preimage, show Set.univ.domRestrict (contPathModification W ω i) = Y i ω
      from funext fun t ↦ by simp [contPathModification, hω, Y]]
  have hinter_eq : (contPathModification W ⁻¹' (Set.univ.pi s)) =ᵐ[Q] (⋂ i : ι, Y i ⁻¹' B i) :=
    (eventually_all.mpr hmem).mono fun _ hω ↦ ⟨fun h ↦ mem_iInter.mpr fun i ↦
      (hω i).mp (h i trivial), fun h i _ ↦ (hω i).mpr (mem_iInter.mp h i)⟩
  rw [measure_congr hinter_eq, hY.meas_iInter fun i ↦ ⟨B i, hB_meas i, rfl⟩]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmem_i : (fun ω ↦ contPathModification W ω i) ⁻¹' s i =ᵐ[Q] Y i ⁻¹' B i := hmem i
  rw [← measure_congr hmem_i, ← hcoord i]
  exact (Measure.map_apply_of_aemeasurable
    ((measurable_pi_apply i).comp_aemeasurable hae) (hs i)).symm

private lemma ae_multivariateOUPathwise_eq_pathMap {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsBrownianVector W Q)
    (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, multivariateOUPathwise M b σ₀ x₀ W t ω =
        multivariateOUPathMap M b σ₀ x₀ (contPathModification W ω) t := by
  filter_upwards [eventually_all.mpr hW.ae_continuous] with ω hω t
  simp only [multivariateOUPathMap_apply, multivariateOUPathwise_apply,
    canonicalWienerFamilyProcess_apply]
  simp_rw [show ∀ s : ℝ≥0, (WithLp.toLp 2 fun i ↦ W i s ω - W i 0 ω : EuclideanSpace ℝ ι) =
      WithLp.toLp 2 fun i ↦ contPathModification W ω i s - contPathModification W ω i 0 from
    fun s ↦ by ext i; simp [contPathModification, hω i]]

private lemma map_contPathModification_pathMap_eq {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsBrownianVector W Q)
    (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    Q.map (fun ω ↦ multivariateOUPathMap M b σ₀ x₀ (contPathModification W ω)) =
      multivariateOUPathLaw M b σ₀ x₀ := by
  have hae := aemeasurable_contPathModification hW
  have hcongr : (fun ω ↦ multivariateOUPathMap M b σ₀ x₀ (contPathModification W ω)) =ᵐ[Q]
      multivariateOUPathMap M b σ₀ x₀ ∘ hae.mk (contPathModification W) :=
    hae.ae_eq_mk.mono fun _ h ↦ congrArg _ h
  rw [Measure.map_congr hcongr,
    ← Measure.map_map (measurable_multivariateOUPathMap M b σ₀ x₀) hae.measurable_mk,
    ← Measure.map_congr hae.ae_eq_mk,
    map_contPathModification_eq_canonicalWienerFamilyMeasure hW, multivariateOUPathLaw_def]

/-- **Continuous-path law transfer for arbitrary independent Brownian motions**: for any
independent Brownian motion `W` on `(Ω, Q)`, there exists an `AEMeasurable` continuous-path map
`X : Ω → C(ℝ≥0, EuclideanSpace ℝ ι)` having path law `multivariateOUPathLaw M b σ₀ x₀` under `Q`
and agreeing `Q`-almost everywhere at all times with `multivariateOUPathwise M b σ₀ x₀ W`. -/
theorem IsBrownianVector.exists_path_hasLaw_multivariateOUPathLaw {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsBrownianVector W Q)
    (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ∃ X : Ω → C(ℝ≥0, EuclideanSpace ℝ ι),
      HasLaw X (multivariateOUPathLaw M b σ₀ x₀) Q ∧
        (∀ᵐ ω ∂Q, ∀ t : ℝ≥0, multivariateOUPathwise M b σ₀ x₀ W t ω = X ω t) :=
  ⟨fun ω ↦ multivariateOUPathMap M b σ₀ x₀ (contPathModification W ω),
    ⟨(measurable_multivariateOUPathMap M b σ₀ x₀).comp_aemeasurable
        (aemeasurable_contPathModification hW),
      map_contPathModification_pathMap_eq hW M b σ₀ x₀⟩,
    ae_multivariateOUPathwise_eq_pathMap hW M b σ₀ x₀⟩

/-- **Gaussian marginal law of pathwise OU solutions**: for any independent Brownian motion
`W` on `(Ω, Q)`, `ω ↦ multivariateOUPathwise M b σ₀ x₀ W t ω` has distribution
`multivariateOUKernel M b σ₀ t x₀` under `Q`. -/
theorem IsBrownianVector.hasLaw_multivariateOUPathwise {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsBrownianVector W Q)
    (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (t : ℝ≥0) :
    HasLaw (fun ω ↦ multivariateOUPathwise M b σ₀ x₀ W t ω)
      (multivariateOUKernel M b σ₀ t x₀) Q := by
  obtain ⟨X, hX_law, hX_ae⟩ := hW.exists_path_hasLaw_multivariateOUPathLaw M b σ₀ x₀
  exact ((hasLaw_eval_multivariateOUPathLaw M b σ₀ x₀ t).comp hX_law).congr
    (hX_ae.mono fun _ h ↦ h t)

end PathLawTransfer

end TauCeti.Probability
