module

public import PaperLib.Probability.StochasticIntegration.BifractionalKernel.Basic
public import PaperLib.Probability.StochasticProcess.BifractionalBrownian
public import TauCeti.Probability.Process.TimeMeasure

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Deterministic Wiener Integral with Respect to Bifractional Brownian Motion

For a bifractional Brownian motion `W : ℝ≥0 → Ω → ℝ` under `P` with parameters `0 < H` and
`K ∈ (0, 1]` satisfying `1 / 2 < H * K`, and any finite horizon `T : ℝ≥0`, the rectangle FTC
identity for `bifbmSecondDerivKernel H K` expresses the covariance of any two increments on
`(0, T]` as a double integral against `bifbmSecondDerivKernel H K`. Combined with the `L²((0, T])`
bilinear bound `abs_integral_Ioc_prod_mul_bifbmSecondDerivKernel_le`, this extends elementary
step integrals uniquely by continuity to a bounded linear operator
`IsBifractionalBrownianMotion.wienerIntegralL2 : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P` whose
values are centered Gaussian random variables with explicit double-integral covariance and variance
against `bifbmSecondDerivKernel H K`.

## Main declarations

* `ProbabilityTheory.IsBifractionalBrownianMotion.toL2`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.coeFn_toL2`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.inner_toL2`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.toL2_zero`: `L²(P)` evaluation classes and their
  inner products.
* `ProbabilityTheory.IsBifractionalBrownianMotion.wienerIntegralL2`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.wienerIntegralL2_indicatorConstLp_Ioc`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.wienerIntegralL2_indicatorConstLp_Ioc_of_le`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.eq_wienerIntegralL2_of_indicatorConstLp_Ioc`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.existsUnique_wienerIntegralL2`: bounded linear
  extension and characterization on interval indicators.
* `ProbabilityTheory.IsBifractionalBrownianMotion.opNorm_wienerIntegralL2_le`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.norm_wienerIntegralL2_sq_le`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.integral_wienerIntegralL2_eq_zero`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.inner_wienerIntegralL2`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.covariance_wienerIntegralL2`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.variance_wienerIntegralL2`: exact second-order
  covariance and variance identities.
* `ProbabilityTheory.IsBifractionalBrownianMotion.hasLaw_wienerIntegralL2`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.hasGaussianLaw_wienerIntegralL2`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.wienerIntegralL2_zero`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.wienerIntegralL2_const`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.wienerIntegralL2_lpConst`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.wienerIntegralL2_one`: centered Gaussian law
  and horizon/constant specializations.
* `ProbabilityTheory.IsBifractionalBrownianMotion.bifbmTimeRep`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.memLp_timeMeasure_iff_memLp_Ioc`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.memLp_bifbmTimeRep`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.integral_sq_bifbmTimeRep_eq_norm_sq`: isometric
  pushforward identification between `Lp ℝ 2 (timeMeasure T)` and `L²(volume.restrict (Ioc 0 T))`.

## References

* C. Houdré and J. Villa, *An example of infinite dimensional quasi-helix*, Stochastic Models
  (Contemp. Math. **336**, Amer. Math. Soc., 2003), 195–201.
* I. Kruk, F. Russo, and C. A. Tudor, *Wiener integrals, Malliavin calculus and covariance measure
  structure*, J. Funct. Anal. **249** (2007), no. 1, 92–142.
* F. Russo and C. A. Tudor, *On bifractional Brownian motion*, Stochastic Process. Appl. **116**
  (2006), no. 5, 830–856.
* B. L. S. Prakasa Rao, *Nonparametric estimation of linear multiplier for processes driven by a
  bifractional Brownian motion*, arXiv:2406.07889 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Topology

namespace ProbabilityTheory

namespace IsBifractionalBrownianMotion

/-! ### 1. $L^2(P)$ evaluation classes and time-measure bridge -/

section L2EvalAndTimeBridge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Evaluation of a bifractional Brownian motion as an element of `Lp ℝ 2 P`. -/
def toL2 (hW : IsBifractionalBrownianMotion H K W P) (t : ℝ≥0) : Lp ℝ 2 P :=
  (hW.memLp_two_eval t).toLp (W t)

/-- The `Lp ℝ 2 P` representative `hW.toL2 t` agrees `P`-a.e. with `W t`. -/
theorem coeFn_toL2 (hW : IsBifractionalBrownianMotion H K W P) (t : ℝ≥0) :
    ⇑(hW.toL2 t) =ᵐ[P] W t :=
  MemLp.coeFn_toLp _

/-- Inner product of two evaluation classes in `Lp ℝ 2 P`:
`⟪hW.toL2 s, hW.toL2 t⟫_ℝ = bifbmCov H K s t`. -/
@[simp]
theorem inner_toL2 (hW : IsBifractionalBrownianMotion H K W P) (s t : ℝ≥0) :
    ⟪hW.toL2 s, hW.toL2 t⟫_ℝ = bifbmCov H K s t := by
  have := hW.isProbabilityMeasure
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  have hae : (fun ω ↦ (hW.toL2 t) ω * (hW.toL2 s) ω) =ᵐ[P] fun ω ↦ W t ω * W s ω := by
    filter_upwards [hW.coeFn_toL2 t, hW.coeFn_toL2 s] with ω ht hs
    rw [ht, hs]
  rw [integral_congr_ae hae]
  have hcov := covariance_eq_sub (hW.memLp_two_eval t) (hW.memLp_two_eval s)
  simpa [hW.integral_eval, bifbmCov_symm] using (hcov.symm.trans (hW.covariance_eval t s))

/-- At time `0`, `hW.toL2 0 = 0` whenever `H ≠ 0` and `K ≠ 0`. -/
@[simp, grind =]
theorem toL2_zero (hW : IsBifractionalBrownianMotion H K W P) (hH : H ≠ 0) (hK : K ≠ 0) :
    hW.toL2 0 = 0 := by
  apply norm_eq_zero.mp
  have h := hW.inner_toL2 0 0
  rw [real_inner_self_eq_norm_sq, bifbmCov_self hH hK 0, NNReal.coe_zero,
    Real.zero_rpow (mul_ne_zero (mul_ne_zero two_ne_zero hH) hK), sq_eq_zero_iff] at h
  exact h

/-- Canonical real extension of an `L²(timeMeasure T)` class to `ℝ`, vanishing outside `[0, ∞)`. -/
@[expose] def bifbmTimeRep (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) (u : ℝ) : ℝ :=
  if 0 ≤ u then f u.toNNReal else 0

theorem bifbmTimeRep_def (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) (u : ℝ) :
    bifbmTimeRep T f u = if 0 ≤ u then f u.toNNReal else 0 :=
  rfl

@[simp]
theorem bifbmTimeRep_of_nonneg (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) {u : ℝ} (hu : 0 ≤ u) :
    bifbmTimeRep T f u = f u.toNNReal :=
  ite_eq_left hu

theorem bifbmTimeRep_coe (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) (u : ℝ≥0) :
    bifbmTimeRep T f u = f u := by
  rw [bifbmTimeRep_of_nonneg T f u.coe_nonneg, Real.toNNReal_coe]

private lemma map_coe_timeMeasure (T : ℝ≥0) :
    (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
  have hsub : Ioc (0 : ℝ) (T : ℝ) ⊆ Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
  rw [timeMeasure_def, ← Measure.comap_coe_nnreal_restrict_Ioc, NNReal.coe_zero,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
    Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr hsub]

private lemma comap_map_coe_timeMeasure_memLp {T : ℝ≥0} {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) T))) :
    MemLp (fun s : ℝ≥0 ↦ g s) 2 (timeMeasure T) := by
  rw [← map_coe_timeMeasure T] at hg
  exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.memLp_map_measure_iff).1 hg

/-- Equivalence of `MemLp` between `timeMeasure T` on `ℝ≥0` and `volume.restrict (Ioc 0 T)` on `ℝ`.
-/
theorem memLp_timeMeasure_iff_memLp_Ioc (T : ℝ≥0) (g : ℝ → ℝ) :
    MemLp (fun s : ℝ≥0 ↦ g s) 2 (timeMeasure T) ↔
      MemLp g 2 (volume.restrict (Ioc (0 : ℝ) T)) := by
  constructor
  · intro hg
    rw [← map_coe_timeMeasure T]
    exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.memLp_map_measure_iff).2 hg
  · exact comap_map_coe_timeMeasure_memLp

private lemma measurable_bifbmTimeRep (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    Measurable (bifbmTimeRep T f) :=
  Measurable.ite measurableSet_Ici
    ((Lp.stronglyMeasurable f).measurable.comp continuous_real_toNNReal.measurable)
    measurable_const

/-- The real extension `bifbmTimeRep T f` belongs to `L²(volume.restrict (Ioc 0 T))`. -/
theorem memLp_bifbmTimeRep (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    MemLp (bifbmTimeRep T f) 2 (volume.restrict (Ioc (0 : ℝ) T)) := by
  have hmem : MemLp (fun s : ℝ≥0 ↦ bifbmTimeRep T f s) 2 (timeMeasure T) :=
    (Lp.memLp f).ae_eq (Filter.Eventually.of_forall fun s ↦ (bifbmTimeRep_coe T f s).symm)
  change MemLp (bifbmTimeRep T f ∘ ((↑) : ℝ≥0 → ℝ)) 2 (timeMeasure T) at hmem
  have hmap := (NNReal.isClosedEmbedding_coe.measurableEmbedding.memLp_map_measure_iff).2 hmem
  rwa [map_coe_timeMeasure T] at hmap

private lemma bifbmTimeRep_add (T : ℝ≥0) (f g : Lp ℝ 2 (timeMeasure T)) :
    ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) T)),
      bifbmTimeRep T (f + g) u = bifbmTimeRep T f u + bifbmTimeRep T g u := by
  rw [← map_coe_timeMeasure T]
  have hm : MeasurableSet {u : ℝ |
      bifbmTimeRep T (f + g) u = bifbmTimeRep T f u + bifbmTimeRep T g u} :=
    measurableSet_eq_fun (measurable_bifbmTimeRep T (f + g))
      ((measurable_bifbmTimeRep T f).add (measurable_bifbmTimeRep T g))
  rw [ae_map_iff NNReal.continuous_coe.measurable.aemeasurable hm]
  filter_upwards [Lp.coeFn_add f g] with s hs
  simpa only [Set.mem_ofPred_eq, bifbmTimeRep_coe, Pi.add_apply] using hs

private lemma bifbmTimeRep_smul (T : ℝ≥0) (c : ℝ) (f : Lp ℝ 2 (timeMeasure T)) :
    ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) T)),
      bifbmTimeRep T (c • f) u = c * bifbmTimeRep T f u := by
  have hae : ∀ᵐ s ∂timeMeasure T, (c • f) s = c * f s := by
    filter_upwards [Lp.coeFn_smul c f] with s hs
    simpa [Pi.smul_apply, smul_eq_mul] using hs
  rw [← map_coe_timeMeasure T]
  have hm : MeasurableSet {u : ℝ | bifbmTimeRep T (c • f) u = c * bifbmTimeRep T f u} :=
    measurableSet_eq_fun (measurable_bifbmTimeRep T (c • f))
      (measurable_const.mul (measurable_bifbmTimeRep T f))
  rw [ae_map_iff NNReal.continuous_coe.measurable.aemeasurable hm]
  filter_upwards [hae] with s hs
  simpa only [Set.mem_ofPred_eq, bifbmTimeRep_coe] using hs

/-- `L²` isometry between `Lp ℝ 2 (timeMeasure T)` and `bifbmTimeRep T f` on `Ioc 0 T`. -/
theorem integral_sq_bifbmTimeRep_eq_norm_sq (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    ∫ u in Ioc (0 : ℝ) T, (bifbmTimeRep T f u) ^ 2 = ‖f‖ ^ 2 := by
  have hint_sq : Integrable (fun u : ℝ ↦ (bifbmTimeRep T f u) ^ 2)
      (volume.restrict (Ioc (0 : ℝ) T)) :=
    (memLp_two_iff_integrable_sq (memLp_bifbmTimeRep T f).aestronglyMeasurable).1
      (memLp_bifbmTimeRep T f)
  have h1 : ∫ u in Ioc (0 : ℝ) T, (bifbmTimeRep T f u) ^ 2 = ∫ s, (f s) ^ 2 ∂timeMeasure T := by
    rw [← map_coe_timeMeasure T]
    rw [← map_coe_timeMeasure T] at hint_sq
    rw [integral_map NNReal.continuous_coe.measurable.aemeasurable hint_sq.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [bifbmTimeRep_coe]
  rw [h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp [sq]

end L2EvalAndTimeBridge

/-! ### 2. Construction and uniqueness of the deterministic Wiener integral -/

section WienerConstruction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma smul_indicatorConstLp_one (T : ℝ≥0) {s : Set ℝ≥0} (hs : MeasurableSet s) (c : ℝ) :
    c • indicatorConstLp (μ := timeMeasure T) 2 hs (measure_ne_top _ _) (1 : ℝ) =
      indicatorConstLp (μ := timeMeasure T) 2 hs (measure_ne_top _ _) c := by
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_smul c (indicatorConstLp (μ := timeMeasure T) 2 hs (measure_ne_top _ _) (1 : ℝ)),
    indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (hs := hs)
      (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (hs := hs)
      (hμs := measure_ne_top _ _) (c := c)] with x hx1 hx2 hx3
  rw [hx1, hx3]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hx2]
  by_cases hxs : x ∈ s <;> simp [hxs]

private lemma dense_span_indicatorConstLp_Ioc (T : ℝ≥0) :
    (Submodule.span ℝ {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
      g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
        (measure_ne_top _ _) 1}).topologicalClosure = ⊤ := by
  let S : Set (Set ℝ≥0) := insert {0} {s | ∃ a b : ℝ≥0, s = Ioc a b}
  have hgen : NNReal.measurableSpace = MeasurableSpace.generateFrom S := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioc_le ℝ≥0]
      apply MeasurableSpace.generateFrom_le
      rintro s ⟨a, b, _, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨a, b, rfl⟩)
    · apply MeasurableSpace.generateFrom_le
      rintro s (rfl | ⟨a, b, rfl⟩)
      · exact measurableSet_singleton 0
      · exact measurableSet_Ioc
  have hpi : IsPiSystem S := by
    rintro u (rfl | ⟨a, b, rfl⟩) v (rfl | ⟨c, d, rfl⟩) hne
    · exact Or.inl (inter_self {0})
    · obtain ⟨x, hx0, hx⟩ := hne
      simp [mem_singleton_iff.mp hx0] at hx
    · obtain ⟨x, hx, hx0⟩ := hne
      simp [mem_singleton_iff.mp hx0] at hx
    · exact Or.inr ⟨max a c, min b d, Ioc_inter_Ioc⟩
  have hcover : IsCountablySpanning S := by
    refine ⟨fun n ↦ match n with | 0 => {0} | m + 1 => Ioc 0 (m + 1), ?_, ?_⟩
    · rintro (_ | m)
      · exact Or.inl rfl
      · exact Or.inr ⟨0, m + 1, rfl⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x = 0
      · exact ⟨0, hx⟩
      · obtain ⟨m, hm⟩ := exists_nat_ge x
        refine ⟨m + 1, pos_iff_ne_zero.mpr hx, hm.trans ?_⟩
        exact_mod_cast Nat.le_succ m
  have hfin : ∀ s ∈ S, timeMeasure T s ≠ ∞ := fun s _ ↦ measure_ne_top _ _
  have hd := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    hgen hpi hcover hfin
  apply top_unique
  rw [← hd]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro g ⟨s, hs, rfl⟩
  rcases hs with rfl | ⟨a, b, rfl⟩
  · have hz : indicatorConstLp (μ := timeMeasure T) 2 (s := {0})
        (measurableSet_singleton 0) (hfin {0} (Or.inl rfl)) (1 : ℝ) = 0 := by
      apply norm_eq_zero.mp
      simp [norm_indicatorConstLp, measureReal_def]
    rw [hz]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨a, b, rfl⟩

private noncomputable def stepToLp (T : ℝ≥0) :
    ((ℝ≥0 × ℝ≥0) →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 (timeMeasure T) :=
  Finsupp.linearCombination ℝ fun p : ℝ≥0 × ℝ≥0 ↦
    indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
      measurableSet_Ioc (measure_ne_top _ _) 1

private noncomputable def stepWiener (hW : IsBifractionalBrownianMotion H K W P) (T : ℝ≥0) :
    ((ℝ≥0 × ℝ≥0) →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 P :=
  Finsupp.linearCombination ℝ fun p : ℝ≥0 × ℝ≥0 ↦
    if p.1 ≤ p.2 then hW.toL2 (min p.2 T) - hW.toL2 (min p.1 T) else 0

private lemma denseRange_stepToLp (T : ℝ≥0) : DenseRange (stepToLp T) := by
  change Dense (Set.range (stepToLp T))
  have hset : Set.range (fun p : ℝ≥0 × ℝ≥0 ↦
      indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)) =
      {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
        g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1} := by
    ext g
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨a, b, rfl⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨(a, b), rfl⟩
  have hrange : Set.range (stepToLp T) =
      (Submodule.span ℝ {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
        g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1} :
        Set (Lp ℝ 2 (timeMeasure T))) := by
    rw [← LinearMap.coe_range, stepToLp, Finsupp.range_linearCombination, hset]
  rw [hrange, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    dense_span_indicatorConstLp_Ioc T, Submodule.top_coe]

private lemma stepWiener_eq_sum (hW : IsBifractionalBrownianMotion H K W P) (T : ℝ≥0)
    (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    stepWiener hW T v =
      v.sum fun p c ↦ if p.1 ≤ p.2 then c • (hW.toL2 (min p.2 T) - hW.toL2 (min p.1 T)) else 0 := by
  rw [stepWiener, Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only
  split_ifs <;> simp

private lemma stepToLp_eq_sum (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    stepToLp T v =
      v.sum fun p c ↦ indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (measure_ne_top _ _) c := by
  rw [stepToLp, Finsupp.linearCombination_apply]
  exact Finset.sum_congr rfl fun p _ ↦ smul_indicatorConstLp_one T measurableSet_Ioc (v p)

private lemma inner_sub_toL2_eq_integral_bifbmSecondDerivKernel
    (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hcd : c ≤ d) :
    ⟪hW.toL2 b - hW.toL2 a, hW.toL2 d - hW.toL2 c⟫_ℝ =
      ∫ p in (Ioc (a : ℝ) b) ×ˢ (Ioc (c : ℝ) d), bifbmSecondDerivKernel H K p.1 p.2 := by
  have hrect (s t : ℝ≥0) :
      bifbmCov H K s t =
        ∫ p in (Ioc (0 : ℝ) s) ×ˢ (Ioc (0 : ℝ) t), bifbmSecondDerivKernel H K p.1 p.2 := by
    rw [bifbmCov_apply,
      integral_Ioc_prod_bifbmSecondDerivKernel hH hK hK1 hHK s.coe_nonneg t.coe_nonneg]
  have hinter (p q r s : ℝ≥0) :
      IntegrableOn (fun x : ℝ × ℝ ↦ bifbmSecondDerivKernel H K x.1 x.2)
        ((Ioc (p : ℝ) q) ×ˢ (Ioc (r : ℝ) s)) := by
    set M : ℝ := max (max p q) (max r s)
    have hM : 0 ≤ M := le_trans p.coe_nonneg (le_trans (le_max_left _ _) (le_max_left _ _))
    have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc 0 M)) := memLp_const 1
    have hfull := integrable_mul_bifbmSecondDerivKernel hH hK hK1 hHK hM h1 h1
    have hfull_on : IntegrableOn (fun x : ℝ × ℝ ↦ bifbmSecondDerivKernel H K x.1 x.2)
        ((Ioc 0 M) ×ˢ (Ioc 0 M)) := by
      rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      simpa only [one_mul] using hfull
    refine hfull_on.mono_set (Set.prod_mono ?_ ?_)
    · exact Ioc_subset_Ioc p.coe_nonneg (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact Ioc_subset_Ioc r.coe_nonneg (le_trans (le_max_right _ _) (le_max_right _ _))
  have hsplit_left (r s : ℝ≥0) :
      (∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioc (r : ℝ) s), bifbmSecondDerivKernel H K p.1 p.2) =
        (∫ p in (Ioc (0 : ℝ) a) ×ˢ (Ioc (r : ℝ) s), bifbmSecondDerivKernel H K p.1 p.2) +
          ∫ p in (Ioc (a : ℝ) b) ×ˢ (Ioc (r : ℝ) s), bifbmSecondDerivKernel H K p.1 p.2 := by
    have hu : (Ioc (0 : ℝ) a ∪ Ioc (a : ℝ) b) ×ˢ (Ioc (r : ℝ) s) =
        (Ioc (0 : ℝ) a) ×ˢ (Ioc (r : ℝ) s) ∪ (Ioc (a : ℝ) b) ×ˢ (Ioc (r : ℝ) s) := Set.union_prod
    have hdisj : Disjoint ((Ioc (0 : ℝ) a) ×ˢ (Ioc (r : ℝ) s))
        ((Ioc (a : ℝ) b) ×ˢ (Ioc (r : ℝ) s)) :=
      Set.disjoint_iff.mpr fun ⟨x, _⟩ ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩ ↦ by linarith [hx1.2, hx2.1]
    rw [← Ioc_union_Ioc_eq_Ioc a.coe_nonneg (by exact_mod_cast hab), hu]
    exact setIntegral_union hdisj (measurableSet_Ioc.prod measurableSet_Ioc)
      (hinter 0 a r s) (hinter a b r s)
  have hsplit_right (p q : ℝ≥0) :
      (∫ x in (Ioc (p : ℝ) q) ×ˢ (Ioc (0 : ℝ) d), bifbmSecondDerivKernel H K x.1 x.2) =
        (∫ x in (Ioc (p : ℝ) q) ×ˢ (Ioc (0 : ℝ) c), bifbmSecondDerivKernel H K x.1 x.2) +
          ∫ x in (Ioc (p : ℝ) q) ×ˢ (Ioc (c : ℝ) d), bifbmSecondDerivKernel H K x.1 x.2 := by
    have hu : (Ioc (p : ℝ) q) ×ˢ (Ioc (0 : ℝ) c ∪ Ioc (c : ℝ) d) =
        (Ioc (p : ℝ) q) ×ˢ (Ioc (0 : ℝ) c) ∪ (Ioc (p : ℝ) q) ×ˢ (Ioc (c : ℝ) d) := Set.prod_union
    have hdisj : Disjoint ((Ioc (p : ℝ) q) ×ˢ (Ioc (0 : ℝ) c))
        ((Ioc (p : ℝ) q) ×ˢ (Ioc (c : ℝ) d)) :=
      Set.disjoint_iff.mpr fun ⟨_, y⟩ ⟨⟨_, hy1⟩, ⟨_, hy2⟩⟩ ↦ by linarith [hy1.2, hy2.1]
    rw [← Ioc_union_Ioc_eq_Ioc c.coe_nonneg (by exact_mod_cast hcd), hu]
    exact setIntegral_union hdisj (measurableSet_Ioc.prod measurableSet_Ioc)
      (hinter p q 0 c) (hinter p q c d)
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    hW.inner_toL2 b d, hW.inner_toL2 b c, hW.inner_toL2 a d, hW.inner_toL2 a c,
    hrect b d, hrect b c, hrect a d, hrect a c]
  have hb0 := hsplit_right 0 b
  have ha0 := hsplit_right 0 a
  have hlcd := hsplit_left c d
  simp only [NNReal.coe_zero] at hb0 ha0
  linarith

private lemma inner_stepWiener_eq (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) (v w : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    ⟪stepWiener hW T v, stepWiener hW T w⟫_ℝ =
      ∫ p in (Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T),
        bifbmTimeRep T (stepToLp T v) p.1 * bifbmTimeRep T (stepToLp T w) p.2 *
          bifbmSecondDerivKernel H K p.1 p.2 := by
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict ((Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T)) =
      (volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (0 : ℝ) T)) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  let rep : ((ℝ≥0 × ℝ≥0) →₀ ℝ) → ℝ → ℝ := fun z u ↦
    z.sum fun q c ↦ if q.1 ≤ q.2 then c * (Ioc (q.1 : ℝ) (min q.2 T : ℝ≥0)).indicator (fun _ ↦ 1) u
      else 0
  have hrep_ae (z : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
      ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) T)), bifbmTimeRep T (stepToLp T z) u = rep z u := by
    rw [stepToLp_eq_sum]
    rw [← map_coe_timeMeasure T]
    have hm_set : MeasurableSet {u : ℝ | bifbmTimeRep T (z.sum fun q c ↦
        indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc q.1 q.2)
          measurableSet_Ioc (measure_ne_top _ _) c) u = rep z u} := by
      have m1 : Measurable (bifbmTimeRep T (z.sum fun q c ↦
          indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc q.1 q.2)
            measurableSet_Ioc (measure_ne_top _ _) c)) :=
        measurable_bifbmTimeRep T _
      have m2 : Measurable (rep z) := by
        refine Finset.measurable_sum _ fun q _ ↦ ?_
        by_cases hq : q.1 ≤ q.2
        · simp only [hq, ↓reduceIte]
          exact measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
        · simp only [hq, ↓reduceIte]
          exact measurable_const
      exact measurableSet_eq_fun m1 m2
    rw [ae_map_iff NNReal.continuous_coe.measurable.aemeasurable hm_set]
    have hcoe_sum := Lp.coeFn_finsetSum (s := z.support) (fun q ↦
      indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc q.1 q.2)
        measurableSet_Ioc (measure_ne_top _ _) (z q))
    have ht : ∀ᶠ s in ae (timeMeasure T), ∀ q ∈ z.support,
        indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc q.1 q.2)
          measurableSet_Ioc (measure_ne_top _ _) (z q) s =
          (Ioc q.1 q.2).indicator (fun _ ↦ z q) s :=
      eventually_all_finset z.support |>.mpr fun q _ ↦ indicatorConstLp_coeFn
    have hmem_T : ∀ᵐ s ∂timeMeasure T, s ∈ Ioc 0 T := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [hcoe_sum, ht, hmem_T] with s hs_sum hs_ind hs_T
    simp only [bifbmTimeRep_coe]
    rw [Finsupp.sum, hs_sum, Finset.sum_apply, Finset.sum_congr rfl hs_ind]
    dsimp only [rep]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with hq
    · by_cases hqs : s ∈ Ioc q.1 q.2
      · have hqs' : (s : ℝ) ∈ Ioc (q.1 : ℝ) (min q.2 T : ℝ≥0) :=
          ⟨hqs.1, le_min hqs.2 hs_T.2⟩
        rw [Set.indicator_of_mem hqs, Set.indicator_of_mem hqs', mul_one]
      · have hqs' : (s : ℝ) ∉ Ioc (q.1 : ℝ) (min q.2 T : ℝ≥0) := fun h ↦
          hqs ⟨h.1, h.2.trans (by exact_mod_cast min_le_left q.2 T)⟩
        rw [Set.indicator_of_notMem hqs, Set.indicator_of_notMem hqs', mul_zero]
    · have hqs : s ∉ Ioc q.1 q.2 := fun h ↦ hq (h.1.le.trans h.2)
      rw [Set.indicator_of_notMem hqs]
  have hprod_ae :
      (fun p : ℝ × ℝ ↦ bifbmTimeRep T (stepToLp T v) p.1 * bifbmTimeRep T (stepToLp T w) p.2 *
          bifbmSecondDerivKernel H K p.1 p.2) =ᵐ[(volume.restrict (Ioc (0 : ℝ) T)).prod
            (volume.restrict (Ioc (0 : ℝ) T))]
        fun p : ℝ × ℝ ↦ rep v p.1 * rep w p.2 * bifbmSecondDerivKernel H K p.1 p.2 := by
    have hm_rep (z : (ℝ≥0 × ℝ≥0) →₀ ℝ) : Measurable (rep z) := by
      refine Finset.measurable_sum _ fun q _ ↦ ?_
      by_cases hq : q.1 ≤ q.2
      · simp only [hq, ↓reduceIte]
        exact measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
      · simp only [hq, ↓reduceIte]
        exact measurable_const
    have hm_fst : MeasurableSet
        {p : ℝ × ℝ | bifbmTimeRep T (stepToLp T v) p.1 = rep v p.1} :=
      measurableSet_eq_fun ((measurable_bifbmTimeRep T _).comp measurable_fst)
        ((hm_rep v).comp measurable_fst)
    have hm_snd : MeasurableSet
        {p : ℝ × ℝ | bifbmTimeRep T (stepToLp T w) p.2 = rep w p.2} :=
      measurableSet_eq_fun ((measurable_bifbmTimeRep T _).comp measurable_snd)
        ((hm_rep w).comp measurable_snd)
    have hfst : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) T)).prod
        (volume.restrict (Ioc (0 : ℝ) T))),
        bifbmTimeRep T (stepToLp T v) p.1 = rep v p.1 :=
      (Measure.ae_prod_iff_ae_ae hm_fst).mpr (Filter.Eventually.mono (hrep_ae v) fun _ hu ↦
        Filter.Eventually.of_forall fun _ ↦ hu)
    have hsnd : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) T)).prod
        (volume.restrict (Ioc (0 : ℝ) T))),
        bifbmTimeRep T (stepToLp T w) p.2 = rep w p.2 :=
      (Measure.ae_prod_iff_ae_ae hm_snd).mpr (Filter.Eventually.of_forall fun _ ↦ hrep_ae w)
    filter_upwards [hfst, hsnd] with ⟨u, y⟩ hu hy
    rw [hu, hy]
  rw [hprod_eq, integral_congr_ae hprod_ae]
  have hind_memLp (a b : ℝ) :
      MemLp (fun u : ℝ ↦ (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) u) 2
        (volume.restrict (Ioc (0 : ℝ) T)) := by
    have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) := ⟨by simp⟩
    refine MemLp.of_bound (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases h : u ∈ Ioc a b
    · simp [h]
    · simp [h]
  have hterm_eq (p q : ℝ≥0 × ℝ≥0) :
      ⟪if p.1 ≤ p.2 then v p • (hW.toL2 (min p.2 T) - hW.toL2 (min p.1 T)) else 0,
       if q.1 ≤ q.2 then w q • (hW.toL2 (min q.2 T) - hW.toL2 (min q.1 T)) else 0⟫_ℝ =
        ∫ x in (Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T),
          (if p.1 ≤ p.2 then v p * (Ioc (p.1 : ℝ) (min p.2 T : ℝ≥0)).indicator (fun _ ↦ 1) x.1
            else 0) *
          (if q.1 ≤ q.2 then w q * (Ioc (q.1 : ℝ) (min q.2 T : ℝ≥0)).indicator (fun _ ↦ 1) x.2
            else 0) *
          bifbmSecondDerivKernel H K x.1 x.2 := by
    by_cases hp : p.1 ≤ p.2
    · by_cases hq : q.1 ≤ q.2
      · simp only [hp, hq, ↓reduceIte, inner_smul_left, inner_smul_right, starRingEnd_apply,
          star_trivial]
        have hmin_p : min p.1 T ≤ min p.2 T := min_le_min_right T hp
        have hmin_q : min q.1 T ≤ min q.2 T := min_le_min_right T hq
        rw [hW.inner_sub_toL2_eq_integral_bifbmSecondDerivKernel hH hK hK1 hHK hmin_p hmin_q]
        have hsub_p' : Ioc (p.1 : ℝ) (min p.2 T : ℝ≥0) ∩ Ioc (0 : ℝ) T =
            Ioc ((min p.1 T : ℝ≥0) : ℝ) (min p.2 T : ℝ≥0) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Ioc]
          rcases le_or_gt p.1 T with hpT | hpT
          · rw [min_eq_left hpT]
            constructor
            · rintro ⟨⟨h1, h2⟩, _, _⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, lt_of_le_of_lt p.1.coe_nonneg h1,
                h2.trans (by exact_mod_cast min_le_right p.2 T)⟩
          · rw [min_eq_right hpT.le, min_eq_right (hpT.le.trans hp)]
            constructor
            · rintro ⟨⟨h1, _⟩, _, h3⟩
              have hTp : (T : ℝ) < p.1 := by exact_mod_cast hpT
              linarith
            · rintro ⟨h1, h2⟩; linarith
        have hsub_q' : Ioc (q.1 : ℝ) (min q.2 T : ℝ≥0) ∩ Ioc (0 : ℝ) T =
            Ioc ((min q.1 T : ℝ≥0) : ℝ) (min q.2 T : ℝ≥0) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Ioc]
          rcases le_or_gt q.1 T with hqT | hqT
          · rw [min_eq_left hqT]
            constructor
            · rintro ⟨⟨h1, h2⟩, _, _⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, lt_of_le_of_lt q.1.coe_nonneg h1,
                h2.trans (by exact_mod_cast min_le_right q.2 T)⟩
          · rw [min_eq_right hqT.le, min_eq_right (hqT.le.trans hq)]
            constructor
            · rintro ⟨⟨h1, _⟩, _, h3⟩
              have hTq : (T : ℝ) < q.1 := by exact_mod_cast hqT
              linarith
            · rintro ⟨h1, h2⟩; linarith
        have hbox : ((Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T)) ∩
            ((Ioc (p.1 : ℝ) (min p.2 T : ℝ≥0)) ×ˢ (Ioc (q.1 : ℝ) (min q.2 T : ℝ≥0))) =
            (Ioc ((min p.1 T : ℝ≥0) : ℝ) (min p.2 T : ℝ≥0)) ×ˢ
              (Ioc ((min q.1 T : ℝ≥0) : ℝ) (min q.2 T : ℝ≥0)) := by
          rw [Set.prod_inter_prod, inter_comm (Ioc (0 : ℝ) T), hsub_p',
            inter_comm (Ioc (0 : ℝ) T), hsub_q']
        have hpull : ∫ x in (Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T),
            (v p * (Ioc (p.1 : ℝ) (min p.2 T : ℝ≥0)).indicator (fun _ ↦ 1) x.1) *
            (w q * (Ioc (q.1 : ℝ) (min q.2 T : ℝ≥0)).indicator (fun _ ↦ 1) x.2) *
            bifbmSecondDerivKernel H K x.1 x.2 =
            (v p * w q) * ∫ x in (Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T),
              ((Ioc (p.1 : ℝ) (min p.2 T : ℝ≥0)) ×ˢ (Ioc (q.1 : ℝ) (min q.2 T : ℝ≥0))).indicator
                (fun x ↦ bifbmSecondDerivKernel H K x.1 x.2) x := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun ⟨u, y⟩ _ ↦ ?_
          by_cases hu : u ∈ Ioc (p.1 : ℝ) (min p.2 T : ℝ≥0) <;>
            by_cases hy : y ∈ Ioc (q.1 : ℝ) (min q.2 T : ℝ≥0)
          · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hy,
              Set.indicator_of_mem (Set.mk_mem_prod hu hy)]
            ring
          · rw [Set.indicator_of_notMem hy,
              Set.indicator_of_notMem (fun h ↦ hy (Set.mem_prod.mp h).2)]
            ring
          · rw [Set.indicator_of_notMem hu,
              Set.indicator_of_notMem (fun h ↦ hu (Set.mem_prod.mp h).1)]
            ring
          · rw [Set.indicator_of_notMem hu,
              Set.indicator_of_notMem (fun h ↦ hu (Set.mem_prod.mp h).1)]
            ring
        rw [hpull, setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioc), hbox]
        ring
      · simp [hp, hq]
    · simp [hp]
  have hsum_int : ∀ p ∈ v.support, ∀ q ∈ w.support,
      Integrable (fun x : ℝ × ℝ ↦
        (if p.1 ≤ p.2 then v p * (Ioc (p.1 : ℝ) (min p.2 T : ℝ≥0)).indicator (fun _ ↦ 1) x.1
          else 0) *
        (if q.1 ≤ q.2 then w q * (Ioc (q.1 : ℝ) (min q.2 T : ℝ≥0)).indicator (fun _ ↦ 1) x.2
          else 0) *
        bifbmSecondDerivKernel H K x.1 x.2)
      ((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (0 : ℝ) T))) := by
    intro p _ q _
    by_cases hp : p.1 ≤ p.2
    · by_cases hq : q.1 ≤ q.2
      · simp only [hp, hq, ↓reduceIte]
        exact integrable_mul_bifbmSecondDerivKernel hH hK hK1 hHK T.coe_nonneg
          ((hind_memLp (p.1 : ℝ) (min p.2 T : ℝ≥0)).const_mul (v p))
          ((hind_memLp (q.1 : ℝ) (min q.2 T : ℝ≥0)).const_mul (w q))
      · simp only [hq, ↓reduceIte, mul_zero, zero_mul]
        exact integrable_zero _ _ _
    · simp only [hp, ↓reduceIte, zero_mul]
      exact integrable_zero _ _ _
  rw [hW.stepWiener_eq_sum, hW.stepWiener_eq_sum, Finsupp.sum, Finsupp.sum, sum_inner]
  have hswap_inner : (∑ p ∈ v.support, ⟪if p.1 ≤ p.2 then v p •
        (hW.toL2 (min p.2 T) - hW.toL2 (min p.1 T)) else 0,
        ∑ q ∈ w.support, if q.1 ≤ q.2 then w q •
          (hW.toL2 (min q.2 T) - hW.toL2 (min q.1 T)) else 0⟫_ℝ) =
      ∑ p ∈ v.support, ∑ q ∈ w.support,
        ⟪if p.1 ≤ p.2 then v p • (hW.toL2 (min p.2 T) - hW.toL2 (min p.1 T)) else 0,
         if q.1 ≤ q.2 then w q • (hW.toL2 (min q.2 T) - hW.toL2 (min q.1 T)) else 0⟫_ℝ :=
    Finset.sum_congr rfl fun p _ ↦ inner_sum _ _ _
  rw [hswap_inner]
  simp_rw [hterm_eq, hprod_eq]
  have hinner_sum : ∀ p ∈ v.support,
      (∑ q ∈ w.support, ∫ x : ℝ × ℝ,
        (if p.1 ≤ p.2 then v p * (Ioc (p.1 : ℝ) (min p.2 T : ℝ≥0)).indicator (fun _ ↦ 1) x.1
          else 0) *
        (if q.1 ≤ q.2 then w q * (Ioc (q.1 : ℝ) (min q.2 T : ℝ≥0)).indicator (fun _ ↦ 1) x.2
          else 0) *
        bifbmSecondDerivKernel H K x.1 x.2
        ∂((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (0 : ℝ) T)))) =
      ∫ x : ℝ × ℝ, ∑ q ∈ w.support,
        (if p.1 ≤ p.2 then v p * (Ioc (p.1 : ℝ) (min p.2 T : ℝ≥0)).indicator (fun _ ↦ 1) x.1
          else 0) *
        (if q.1 ≤ q.2 then w q * (Ioc (q.1 : ℝ) (min q.2 T : ℝ≥0)).indicator (fun _ ↦ 1) x.2
          else 0) *
        bifbmSecondDerivKernel H K x.1 x.2
        ∂((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (0 : ℝ) T))) := fun p hp ↦
    (integral_finsetSum w.support fun q hq ↦ hsum_int p hp q hq).symm
  rw [Finset.sum_congr rfl hinner_sum]
  rw [← integral_finsetSum v.support fun p hp ↦
    integrable_finsetSum w.support fun q hq ↦ hsum_int p hp q hq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨u, y⟩ ↦ ?_)
  dsimp only [rep, Finsupp.sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]

private lemma norm_stepWiener_le (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    ‖stepWiener hW T v‖ ≤ √(bifbmKernelNormBound H K T) * ‖stepToLp T v‖ := by
  have hbound_nonneg : 0 ≤ bifbmKernelNormBound H K T :=
    bifbmKernelNormBound_nonneg hH hK hHK T.coe_nonneg
  have hsq : ‖stepWiener hW T v‖ ^ 2 ≤ bifbmKernelNormBound H K T * ‖stepToLp T v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      hW.inner_stepWiener_eq hH hK hK1 hHK T v v]
    have hrep := memLp_bifbmTimeRep T (stepToLp T v)
    have hle := abs_integral_Ioc_prod_mul_bifbmSecondDerivKernel_le hH hK hK1 hHK T.coe_nonneg
      hrep hrep
    have hint_eq := integral_sq_bifbmTimeRep_eq_norm_sq T (stepToLp T v)
    calc ∫ p in (Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T),
          bifbmTimeRep T (stepToLp T v) p.1 * bifbmTimeRep T (stepToLp T v) p.2 *
            bifbmSecondDerivKernel H K p.1 p.2
        ≤ |∫ p in (Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T),
            bifbmTimeRep T (stepToLp T v) p.1 * bifbmTimeRep T (stepToLp T v) p.2 *
              bifbmSecondDerivKernel H K p.1 p.2| := le_abs_self _
      _ ≤ bifbmKernelNormBound H K T *
            (∫ u in Ioc (0 : ℝ) T, (bifbmTimeRep T (stepToLp T v) u) ^ 2) ^ (1 / 2 : ℝ) *
            (∫ u in Ioc (0 : ℝ) T, (bifbmTimeRep T (stepToLp T v) u) ^ 2) ^ (1 / 2 : ℝ) := hle
      _ = bifbmKernelNormBound H K T * ‖stepToLp T v‖ ^ 2 := by
          rw [hint_eq, mul_assoc, ← Real.rpow_add' (sq_nonneg _) (by norm_num),
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hbound_nonneg,
    Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- **Deterministic Wiener integral with respect to bifractional Brownian motion**: for
`0 < H`, `0 < K ≤ 1` with `1 / 2 < H * K`, and `T : ℝ≥0`, the unique continuous real linear
map `Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P` sending `c · 1_{(a, b]}` (`a ≤ b`) to
`c • (hW.toL2 (min b T) - hW.toL2 (min a T))`. -/
def wienerIntegralL2 (hW : IsBifractionalBrownianMotion H K W P) (T : ℝ≥0) :
    Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P :=
  (stepWiener hW T).extendOfNorm (stepToLp T)

private lemma wienerIntegralL2_stepToLp (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    hW.wienerIntegralL2 T (stepToLp T v) = stepWiener hW T v := by
  rw [wienerIntegralL2]
  exact LinearMap.extendOfNorm_eq (denseRange_stepToLp T)
    ⟨√(bifbmKernelNormBound H K T), hW.norm_stepWiener_le hH hK hK1 hHK T⟩ v

/-- Evaluation of `wienerIntegralL2` on an arbitrary half-open interval indicator
`indicatorConstLp 2 measurableSet_Ioc _ c` (vanishing when `b < a`). -/
@[grind =]
theorem wienerIntegralL2_indicatorConstLp_Ioc (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T a b : ℝ≥0) (c : ℝ) :
    hW.wienerIntegralL2 T
      (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) c) =
      if a ≤ b then c • (hW.toL2 (min b T) - hW.toL2 (min a T)) else 0 := by
  have heq : indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc a b)
      measurableSet_Ioc (measure_ne_top _ _) c = stepToLp T (Finsupp.single (a, b) c) := by
    rw [stepToLp, Finsupp.linearCombination_single, smul_indicatorConstLp_one]
  rw [heq, hW.wienerIntegralL2_stepToLp hH hK hK1 hHK, stepWiener,
    Finsupp.linearCombination_single]
  dsimp only
  split_ifs <;> simp

/-- For `a ≤ b` in `ℝ≥0`, `wienerIntegralL2 T` sends `c · 1_{(a, b]}` to
`c • (hW.toL2 (min b T) - hW.toL2 (min a T))`. -/
theorem wienerIntegralL2_indicatorConstLp_Ioc_of_le (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) (c : ℝ) :
    hW.wienerIntegralL2 T
      (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) c) =
      c • (hW.toL2 (min b T) - hW.toL2 (min a T)) := by
  rw [hW.wienerIntegralL2_indicatorConstLp_Ioc hH hK hK1 hHK,
    ite_eq_left_iff.mpr fun h ↦ absurd hab h]

/-- Uniqueness of the deterministic bifractional Wiener integral continuous linear operator
characterized by ordered interval indicators `1_{(a, b]}` (`a ≤ b`). -/
theorem eq_wienerIntegralL2_of_indicatorConstLp_Ioc (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) (L : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P)
    (hL : ∀ ⦃a b : ℝ≥0⦄, a ≤ b →
      L (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1) =
        hW.toL2 (min b T) - hW.toL2 (min a T)) :
    L = hW.wienerIntegralL2 T := by
  symm
  rw [wienerIntegralL2]
  refine LinearMap.extendOfNorm_unique (denseRange_stepToLp T)
    (√(bifbmKernelNormBound H K T)) (hW.norm_stepWiener_le hH hK hK1 hHK T) L ?_
  apply Finsupp.lhom_ext'
  intro ⟨a, b⟩
  apply LinearMap.ext_ring
  change L (stepToLp T (Finsupp.single (a, b) 1)) = stepWiener hW T (Finsupp.single (a, b) 1)
  rw [stepToLp, stepWiener, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    one_smul, one_smul]
  dsimp only
  rcases le_or_gt a b with hab | hab
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h, hL hab]
  · have hemp : Ioc a b = ∅ := Set.Ioc_eq_empty hab.not_gt
    have hz : indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc a b)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) = 0 := by
      apply norm_eq_zero.mp
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), hemp, measureReal_empty]
      norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab.not_ge, hz, map_zero]

/-- Existence and uniqueness of the deterministic bifractional Wiener integral continuous linear
operator characterized by ordered interval indicators `1_{(a, b]}` (`a ≤ b`). -/
theorem existsUnique_wienerIntegralL2 (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) :
    ∃! L : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P,
      ∀ ⦃a b : ℝ≥0⦄, a ≤ b →
        L (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1) =
          hW.toL2 (min b T) - hW.toL2 (min a T) :=
  ⟨hW.wienerIntegralL2 T,
    fun _ _ hab ↦ by
      simpa using hW.wienerIntegralL2_indicatorConstLp_Ioc_of_le hH hK hK1 hHK T hab 1,
    fun L hL ↦ hW.eq_wienerIntegralL2_of_indicatorConstLp_Ioc hH hK hK1 hHK T L hL⟩

/-- Operator-norm bound for `hW.wienerIntegralL2 T`:
`‖hW.wienerIntegralL2 T‖ ≤ √(bifbmKernelNormBound H K T)`. -/
theorem opNorm_wienerIntegralL2_le (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) :
    ‖hW.wienerIntegralL2 T‖ ≤ √(bifbmKernelNormBound H K T) := by
  rw [wienerIntegralL2]
  exact LinearMap.opNorm_extendOfNorm_le (denseRange_stepToLp T) (Real.sqrt_nonneg _)
    (hW.norm_stepWiener_le hH hK hK1 hHK T)

/-- Squared `L²(P)` upper bound for `hW.wienerIntegralL2 T f`:
`‖hW.wienerIntegralL2 T f‖ ^ 2 ≤ bifbmKernelNormBound H K T * ‖f‖ ^ 2`. -/
theorem norm_wienerIntegralL2_sq_le (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    ‖hW.wienerIntegralL2 T f‖ ^ 2 ≤ bifbmKernelNormBound H K T * ‖f‖ ^ 2 := by
  have h1 : ‖hW.wienerIntegralL2 T f‖ ≤ √(bifbmKernelNormBound H K T) * ‖f‖ := by
    rw [wienerIntegralL2]
    exact LinearMap.norm_extendOfNorm_apply_le (denseRange_stepToLp T)
      (√(bifbmKernelNormBound H K T)) (hW.norm_stepWiener_le hH hK hK1 hHK T) f
  calc ‖hW.wienerIntegralL2 T f‖ ^ 2
      ≤ (√(bifbmKernelNormBound H K T) * ‖f‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = bifbmKernelNormBound H K T * ‖f‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (bifbmKernelNormBound_nonneg hH hK hHK T.coe_nonneg)]

end WienerConstruction

/-! ### 3. Expectation, covariance, variance, Gaussian law, and specializations -/

section SecondOrderAndGaussian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Every deterministic bifractional Wiener integral has expectation zero under `P`. -/
@[grind =]
theorem integral_wienerIntegralL2_eq_zero (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    ∫ ω, hW.wienerIntegralL2 T f ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  let oneP : Lp ℝ 2 P := Lp.const 2 P (1 : ℝ)
  have hint_eq (Y : Lp ℝ 2 P) : ∫ ω, Y ω ∂P = ⟪oneP, Y⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1
    rw [h1]
    simp [RCLike.inner_apply]
  let Φ : Lp ℝ 2 (timeMeasure T) →L[ℝ] ℝ :=
    (innerSL ℝ oneP).comp (hW.wienerIntegralL2 T)
  have hΦ_eq (g : Lp ℝ 2 (timeMeasure T)) : Φ g = ∫ ω, hW.wienerIntegralL2 T g ω ∂P := by
    simpa [Φ, innerSL_apply_apply] using (hint_eq (hW.wienerIntegralL2 T g)).symm
  rw [← hΦ_eq f]
  refine (denseRange_stepToLp T).induction ?_ (isClosed_eq Φ.continuous continuous_const) f
  rintro _ ⟨v, rfl⟩
  rw [stepToLp_eq_sum, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [hΦ_eq, hW.wienerIntegralL2_indicatorConstLp_Ioc hH hK hK1 hHK]
  rcases le_or_gt p.1 p.2 with hp | hp
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    have hsub : ∫ ω, (v p • (hW.toL2 (min p.2 T) - hW.toL2 (min p.1 T)) : Lp ℝ 2 P) ω ∂P =
        ∫ ω, v p * (W (min p.2 T) ω - W (min p.1 T) ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (v p) (hW.toL2 (min p.2 T) - hW.toL2 (min p.1 T)),
        Lp.coeFn_sub (hW.toL2 (min p.2 T)) (hW.toL2 (min p.1 T)),
        hW.coeFn_toL2 (min p.2 T), hW.coeFn_toL2 (min p.1 T)] with ω h0 h1 h2 h3
      rw [h0]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h1, Pi.sub_apply, h2, h3]
    rw [hsub, integral_const_mul, integral_sub (hW.integrable_eval _) (hW.integrable_eval _),
      hW.integral_eval, hW.integral_eval, sub_self, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp.not_ge]
    refine (integral_congr_ae (Lp.coeFn_zero ℝ 2 P)).trans ?_
    simp

/-- Exact Hilbert-space inner product of two deterministic bifractional Wiener integrals in terms
of the second-derivative covariance kernel `bifbmSecondDerivKernel H K`. -/
theorem inner_wienerIntegralL2 (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) (f g : Lp ℝ 2 (timeMeasure T)) :
    ⟪hW.wienerIntegralL2 T f, hW.wienerIntegralL2 T g⟫_ℝ =
      ∫ p in (Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T),
        bifbmTimeRep T f p.1 * bifbmTimeRep T g p.2 * bifbmSecondDerivKernel H K p.1 p.2 := by
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict ((Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T)) =
      (volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (0 : ℝ) T)) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  let bil : Lp ℝ 2 (timeMeasure T) → Lp ℝ 2 (timeMeasure T) → ℝ := fun a b ↦
    ∫ p in (Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T),
      bifbmTimeRep T a p.1 * bifbmTimeRep T b p.2 * bifbmSecondDerivKernel H K p.1 p.2
  have hbil_bound (a b : Lp ℝ 2 (timeMeasure T)) :
      |bil a b| ≤ bifbmKernelNormBound H K T * ‖a‖ * ‖b‖ := by
    have ha := memLp_bifbmTimeRep T a
    have hb := memLp_bifbmTimeRep T b
    have hle := abs_integral_Ioc_prod_mul_bifbmSecondDerivKernel_le hH hK hK1 hHK T.coe_nonneg ha hb
    have hna : (∫ u in Ioc (0 : ℝ) T, (bifbmTimeRep T a u) ^ 2) ^ (1 / 2 : ℝ) = ‖a‖ := by
      rw [integral_sq_bifbmTimeRep_eq_norm_sq, ← Real.rpow_natCast ‖a‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      simp
    have hnb : (∫ v in Ioc (0 : ℝ) T, (bifbmTimeRep T b v) ^ 2) ^ (1 / 2 : ℝ) = ‖b‖ := by
      rw [integral_sq_bifbmTimeRep_eq_norm_sq, ← Real.rpow_natCast ‖b‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      simp
    rwa [hna, hnb] at hle
  have hbil_sub_left (a₁ a₂ b : Lp ℝ 2 (timeMeasure T)) :
      bil a₁ b - bil a₂ b = bil (a₁ - a₂) b := by
    have ha1 := memLp_bifbmTimeRep T a₁
    have ha2 := memLp_bifbmTimeRep T a₂
    have hb := memLp_bifbmTimeRep T b
    have hi1 : Integrable (fun p : ℝ × ℝ ↦
        bifbmTimeRep T a₁ p.1 * bifbmTimeRep T b p.2 * bifbmSecondDerivKernel H K p.1 p.2)
        ((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (0 : ℝ) T))) :=
      integrable_mul_bifbmSecondDerivKernel hH hK hK1 hHK T.coe_nonneg ha1 hb
    have hi2 : Integrable (fun p : ℝ × ℝ ↦
        bifbmTimeRep T a₂ p.1 * bifbmTimeRep T b p.2 * bifbmSecondDerivKernel H K p.1 p.2)
        ((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (0 : ℝ) T))) :=
      integrable_mul_bifbmSecondDerivKernel hH hK hK1 hHK T.coe_nonneg ha2 hb
    have hae_sub : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) T)),
        bifbmTimeRep T (a₁ - a₂) u = bifbmTimeRep T a₁ u - bifbmTimeRep T a₂ u := by
      have hadd := bifbmTimeRep_add T (a₁ - a₂) a₂
      filter_upwards [hadd] with u hu
      rw [sub_add_cancel] at hu
      linarith
    have hm_fst : MeasurableSet
        {p : ℝ × ℝ |
          bifbmTimeRep T (a₁ - a₂) p.1 = bifbmTimeRep T a₁ p.1 - bifbmTimeRep T a₂ p.1} :=
      measurableSet_eq_fun ((measurable_bifbmTimeRep T (a₁ - a₂)).comp measurable_fst)
        (((measurable_bifbmTimeRep T a₁).comp measurable_fst).sub
          ((measurable_bifbmTimeRep T a₂).comp measurable_fst))
    have hfst : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) T)).prod
        (volume.restrict (Ioc (0 : ℝ) T))),
        bifbmTimeRep T (a₁ - a₂) p.1 = bifbmTimeRep T a₁ p.1 - bifbmTimeRep T a₂ p.1 :=
      (Measure.ae_prod_iff_ae_ae hm_fst).mpr (Filter.Eventually.mono hae_sub fun _ hu ↦
        Filter.Eventually.of_forall fun _ ↦ hu)
    dsimp only [bil]
    rw [hprod_eq, ← integral_sub hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [hfst] with ⟨u, y⟩ hu
    rw [hu]
    ring
  have hbil_sub_right (a b₁ b₂ : Lp ℝ 2 (timeMeasure T)) :
      bil a b₁ - bil a b₂ = bil a (b₁ - b₂) := by
    have ha := memLp_bifbmTimeRep T a
    have hb1 := memLp_bifbmTimeRep T b₁
    have hb2 := memLp_bifbmTimeRep T b₂
    have hi1 : Integrable (fun p : ℝ × ℝ ↦
        bifbmTimeRep T a p.1 * bifbmTimeRep T b₁ p.2 * bifbmSecondDerivKernel H K p.1 p.2)
        ((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (0 : ℝ) T))) :=
      integrable_mul_bifbmSecondDerivKernel hH hK hK1 hHK T.coe_nonneg ha hb1
    have hi2 : Integrable (fun p : ℝ × ℝ ↦
        bifbmTimeRep T a p.1 * bifbmTimeRep T b₂ p.2 * bifbmSecondDerivKernel H K p.1 p.2)
        ((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (0 : ℝ) T))) :=
      integrable_mul_bifbmSecondDerivKernel hH hK hK1 hHK T.coe_nonneg ha hb2
    have hae_sub : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) T)),
        bifbmTimeRep T (b₁ - b₂) u = bifbmTimeRep T b₁ u - bifbmTimeRep T b₂ u := by
      have hadd := bifbmTimeRep_add T (b₁ - b₂) b₂
      filter_upwards [hadd] with u hu
      rw [sub_add_cancel] at hu
      linarith
    have hm_snd : MeasurableSet
        {p : ℝ × ℝ |
          bifbmTimeRep T (b₁ - b₂) p.2 = bifbmTimeRep T b₁ p.2 - bifbmTimeRep T b₂ p.2} :=
      measurableSet_eq_fun ((measurable_bifbmTimeRep T (b₁ - b₂)).comp measurable_snd)
        (((measurable_bifbmTimeRep T b₁).comp measurable_snd).sub
          ((measurable_bifbmTimeRep T b₂).comp measurable_snd))
    have hsnd : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) T)).prod
        (volume.restrict (Ioc (0 : ℝ) T))),
        bifbmTimeRep T (b₁ - b₂) p.2 = bifbmTimeRep T b₁ p.2 - bifbmTimeRep T b₂ p.2 :=
      (Measure.ae_prod_iff_ae_ae hm_snd).mpr (Filter.Eventually.of_forall fun _ ↦ hae_sub)
    dsimp only [bil]
    rw [hprod_eq, ← integral_sub hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [hsnd] with ⟨u, y⟩ hy
    rw [hy]
    ring
  have hcont_left (b : Lp ℝ 2 (timeMeasure T)) : Continuous (fun a ↦ bil a b) := by
    rw [Metric.continuous_iff]
    intro a₀ ε hε
    let C : ℝ := bifbmKernelNormBound H K T * ‖b‖ + 1
    have hC : 0 < C := by
      have := bifbmKernelNormBound_nonneg hH hK hHK T.coe_nonneg
      positivity
    refine ⟨ε / C, div_pos hε hC, fun a ha ↦ ?_⟩
    rw [Real.dist_eq, hbil_sub_left]
    have hle : bifbmKernelNormBound H K T * ‖b‖ ≤ C := by dsimp [C]; linarith
    have hnorm : ‖a - a₀‖ = dist a a₀ := (dist_eq_norm a a₀).symm
    calc |bil (a - a₀) b|
        ≤ bifbmKernelNormBound H K T * ‖a - a₀‖ * ‖b‖ := hbil_bound (a - a₀) b
      _ = (bifbmKernelNormBound H K T * ‖b‖) * dist a a₀ := by rw [hnorm]; ring
      _ ≤ C * dist a a₀ := mul_le_mul_of_nonneg_right hle dist_nonneg
      _ < C * (ε / C) := mul_lt_mul_of_pos_left ha hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  have hcont_right (a : Lp ℝ 2 (timeMeasure T)) : Continuous (fun b ↦ bil a b) := by
    rw [Metric.continuous_iff]
    intro b₀ ε hε
    let C : ℝ := bifbmKernelNormBound H K T * ‖a‖ + 1
    have hC : 0 < C := by
      have := bifbmKernelNormBound_nonneg hH hK hHK T.coe_nonneg
      positivity
    refine ⟨ε / C, div_pos hε hC, fun b hb ↦ ?_⟩
    rw [Real.dist_eq, hbil_sub_right]
    have hle : bifbmKernelNormBound H K T * ‖a‖ ≤ C := by dsimp [C]; linarith
    have hnorm : ‖b - b₀‖ = dist b b₀ := (dist_eq_norm b b₀).symm
    have h1 : |bil a (b - b₀)| ≤ (bifbmKernelNormBound H K T * ‖a‖) * dist b b₀ := by
      have h0 := hbil_bound a (b - b₀)
      rw [hnorm] at h0
      linarith
    have h2 : (bifbmKernelNormBound H K T * ‖a‖) * dist b b₀ ≤ C * dist b b₀ :=
      mul_le_mul_of_nonneg_right hle dist_nonneg
    have h3 : C * dist b b₀ < C * (ε / C) := mul_lt_mul_of_pos_left hb hC
    rw [mul_div_cancel₀ ε hC.ne'] at h3
    exact lt_of_le_of_lt (h1.trans h2) h3
  change ⟪hW.wienerIntegralL2 T f, hW.wienerIntegralL2 T g⟫_ℝ = bil f g
  refine (denseRange_stepToLp T).induction ?_ (isClosed_eq
    ((continuous_inner.comp ((hW.wienerIntegralL2 T).continuous.prodMk continuous_const)))
    (hcont_left g)) f
  rintro _ ⟨v, rfl⟩
  refine (denseRange_stepToLp T).induction ?_ (isClosed_eq
    ((continuous_inner.comp (continuous_const.prodMk (hW.wienerIntegralL2 T).continuous)))
    (hcont_right (stepToLp T v))) g
  rintro _ ⟨w, rfl⟩
  rw [hW.wienerIntegralL2_stepToLp hH hK hK1 hHK,
    hW.wienerIntegralL2_stepToLp hH hK hK1 hHK]
  exact hW.inner_stepWiener_eq hH hK hK1 hHK T v w

/-- Covariance of two deterministic bifractional Wiener integrals equals the double integral
against `bifbmSecondDerivKernel H K`. -/
@[grind =]
theorem covariance_wienerIntegralL2 (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) (f g : Lp ℝ 2 (timeMeasure T)) :
    cov[hW.wienerIntegralL2 T f, hW.wienerIntegralL2 T g; P] =
      ∫ p in (Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T),
        bifbmTimeRep T f p.1 * bifbmTimeRep T g p.2 * bifbmSecondDerivKernel H K p.1 p.2 := by
  have := hW.isProbabilityMeasure
  rw [covariance_eq_sub (Lp.memLp (hW.wienerIntegralL2 T f)) (Lp.memLp (hW.wienerIntegralL2 T g)),
    hW.integral_wienerIntegralL2_eq_zero hH hK hK1 hHK,
    hW.integral_wienerIntegralL2_eq_zero hH hK hK1 hHK, mul_zero, sub_zero,
    ← hW.inner_wienerIntegralL2 hH hK hK1 hHK T f g, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- Variance of a deterministic bifractional Wiener integral equals the quadratic double integral
against `bifbmSecondDerivKernel H K`. -/
@[grind =]
theorem variance_wienerIntegralL2 (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    Var[hW.wienerIntegralL2 T f; P] =
      ∫ p in (Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T),
        bifbmTimeRep T f p.1 * bifbmTimeRep T f p.2 * bifbmSecondDerivKernel H K p.1 p.2 := by
  have := hW.isProbabilityMeasure
  rw [← covariance_self (Lp.stronglyMeasurable _).aemeasurable,
    hW.covariance_wienerIntegralL2 hH hK hK1 hHK]

private lemma hasGaussianLaw_stepWiener (hW : IsBifractionalBrownianMotion H K W P) (T : ℝ≥0)
    (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    HasGaussianLaw (stepWiener hW T v) P := by
  classical
  let J : Finset ℝ≥0 :=
    (v.support.image Prod.fst ∪ v.support.image Prod.snd).image (fun t ↦ min t T)
  have hmem1 (p : ℝ≥0 × ℝ≥0) (hp : p ∈ v.support) : min p.1 T ∈ J :=
    Finset.mem_image.mpr ⟨p.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp), rfl⟩
  have hmem2 (p : ℝ≥0 × ℝ≥0) (hp : p ∈ v.support) : min p.2 T ∈ J :=
    Finset.mem_image.mpr ⟨p.2, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), rfl⟩
  let termCLM (p : {q // q ∈ v.support}) : (J → ℝ) →L[ℝ] ℝ :=
    if p.val.1 ≤ p.val.2 then
      v p.val •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ)
            ⟨min p.val.2 T, hmem2 p.val p.property⟩ -
         ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ)
            ⟨min p.val.1 T, hmem1 p.val p.property⟩)
    else 0
  let L : (J → ℝ) →L[ℝ] ℝ := ∑ p ∈ v.support.attach, termCLM p
  have hG : HasGaussianLaw (fun ω ↦ L (J.restrict (W · ω))) P :=
    (hW.isGaussianProcess.hasGaussianLaw J).map_fun L
  refine hG.congr ?_
  rw [hW.stepWiener_eq_sum, Finsupp.sum]
  have hcoe_sum := Lp.coeFn_finsetSum (s := v.support) (fun p ↦
    if p.1 ≤ p.2 then v p • (hW.toL2 (min p.2 T) - hW.toL2 (min p.1 T)) else 0)
  have hcoe_terms : ∀ᶠ ω in ae P, ∀ p ∈ v.support,
      ((if p.1 ≤ p.2 then v p • (hW.toL2 (min p.2 T) - hW.toL2 (min p.1 T)) else 0 : Lp ℝ 2 P)
        ω) =
        if p.1 ≤ p.2 then v p * (W (min p.2 T) ω - W (min p.1 T) ω) else 0 := by
    refine eventually_all_finset v.support |>.mpr fun p _ ↦ ?_
    by_cases hp : p.1 ≤ p.2
    · simp only [hp, ↓reduceIte]
      filter_upwards [Lp.coeFn_smul (v p) (hW.toL2 (min p.2 T) - hW.toL2 (min p.1 T)),
        Lp.coeFn_sub (hW.toL2 (min p.2 T)) (hW.toL2 (min p.1 T)),
        hW.coeFn_toL2 (min p.2 T), hW.coeFn_toL2 (min p.1 T)] with ω h1 h2 h3 h4
      rw [h1]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h2, Pi.sub_apply, h3, h4]
    · simp only [hp, ↓reduceIte]
      exact Lp.coeFn_zero ℝ 2 P
  filter_upwards [hcoe_sum, hcoe_terms] with ω hsum hterms
  rw [hsum, Finset.sum_apply, Finset.sum_congr rfl hterms]
  simp only [L, sum_apply]
  rw [← Finset.sum_coe_sort v.support]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [termCLM]
  split_ifs <;> simp [Finset.restrict_def, smul_eq_mul]

private lemma hasLaw_stepWiener (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    HasLaw (hW.wienerIntegralL2 T (stepToLp T v))
      (gaussianReal 0 (‖hW.wienerIntegralL2 T (stepToLp T v)‖₊ ^ 2)) P := by
  have := hW.isProbabilityMeasure
  have hG : HasGaussianLaw (hW.wienerIntegralL2 T (stepToLp T v)) P := by
    rw [hW.wienerIntegralL2_stepToLp hH hK hK1 hHK]
    exact hW.hasGaussianLaw_stepWiener T v
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hW.integral_wienerIntegralL2_eq_zero hH hK hK1 hHK]
  congr 1
  ext
  have hvar : Var[hW.wienerIntegralL2 T (stepToLp T v); P] =
      ‖hW.wienerIntegralL2 T (stepToLp T v)‖ ^ 2 := by
    rw [hW.variance_wienerIntegralL2 hH hK hK1 hHK,
      ← hW.inner_wienerIntegralL2 hH hK hK1 hHK, real_inner_self_eq_norm_sq]
  rw [hvar, Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_pow, coe_nnNorm]

/-- **Centered Gaussian law of the deterministic bifractional Wiener integral**:
`hW.wienerIntegralL2 T f` has distribution `gaussianReal 0 (‖hW.wienerIntegralL2 T f‖₊ ^ 2)`
under `P`. -/
theorem hasLaw_wienerIntegralL2 (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    HasLaw (hW.wienerIntegralL2 T f)
      (gaussianReal 0 (‖hW.wienerIntegralL2 T f‖₊ ^ 2)) P := by
  have := hW.isProbabilityMeasure
  have hmem : f ∈ closure (Set.range (stepToLp T)) := (denseRange_stepToLp T) f
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hmem
  choose v hv using hu_mem
  let g : ℕ → Lp ℝ 2 P := fun n ↦ hW.wienerIntegralL2 T (stepToLp T (v n))
  let target : Lp ℝ 2 P := hW.wienerIntegralL2 T f
  have hg_tend : Tendsto g atTop (𝓝 target) := by
    have hu' : Tendsto (fun n ↦ stepToLp T (v n)) atTop (𝓝 f) := by
      simpa only [hv] using hu_tend
    exact (hW.wienerIntegralL2 T).continuous.tendsto f |>.comp hu'
  have heLp : Tendsto (fun n ↦ eLpNorm (⇑(g n) - ⇑target) 2 P) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖g n - target‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hg_tend
    have hcoe : (fun n ↦ ENNReal.ofReal ‖g n - target‖) =
        fun n ↦ eLpNorm (⇑(g n) - ⇑target) 2 P := by
      ext n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae (Lp.coeFn_sub (g n) target)]
    rw [← hcoe, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  have hprob : TendstoInMeasure P (fun n ↦ ⇑(g n)) atTop (⇑target) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp
  have hdist : TendstoInDistribution (fun n ↦ ⇑(g n)) atTop (⇑target) (fun _ ↦ P) P :=
    hprob.tendstoInDistribution fun n ↦ (Lp.stronglyMeasurable (g n)).aemeasurable
  refine ⟨(Lp.stronglyMeasurable target).aemeasurable, ?_⟩
  apply Measure.ext_of_charFun
  ext t
  have hcf := hdist.tendsto_charFun t
  have hcf_n : (fun n ↦ charFun (P.map (⇑(g n))) t) =
      fun n ↦ Complex.exp (Complex.ofReal (-(‖g n‖ ^ 2 * t ^ 2 / 2))) := by
    ext n
    rw [(hW.hasLaw_stepWiener hH hK hK1 hHK T (v n)).map_eq, charFun_gaussianReal]
    dsimp only [g]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow, coe_nnNorm,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, zero_sub]
  rw [hcf_n] at hcf
  have hcf_lim : Tendsto (fun n ↦ Complex.exp (Complex.ofReal (-(‖g n‖ ^ 2 * t ^ 2 / 2)))) atTop
      (𝓝 (Complex.exp (Complex.ofReal (-(‖target‖ ^ 2 * t ^ 2 / 2))))) := by
    have hnorm_t : Tendsto (fun n ↦ ‖g n‖) atTop (𝓝 ‖target‖) :=
      (continuous_norm.tendsto target).comp hg_tend
    have hr : Tendsto (fun n ↦ -(‖g n‖ ^ 2 * t ^ 2 / 2)) atTop
        (𝓝 (-(‖target‖ ^ 2 * t ^ 2 / 2))) :=
      (((hnorm_t.pow 2).mul_const (t ^ 2)).div_const 2).neg
    have hc : Tendsto (fun n ↦ Complex.ofReal (-(‖g n‖ ^ 2 * t ^ 2 / 2))) atTop
        (𝓝 (Complex.ofReal (-(‖target‖ ^ 2 * t ^ 2 / 2)))) :=
      (Complex.continuous_ofReal.tendsto _).comp hr
    exact (Complex.continuous_exp.tendsto _).comp hc
  have heq : charFun (P.map (⇑target)) t =
      Complex.exp (Complex.ofReal (-(‖target‖ ^ 2 * t ^ 2 / 2))) :=
    tendsto_nhds_unique hcf hcf_lim
  change charFun (P.map (⇑target)) t = charFun (gaussianReal 0 (‖target‖₊ ^ 2)) t
  rw [heq, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow, coe_nnNorm,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, zero_sub]

/-- Every deterministic bifractional Wiener integral `hW.wienerIntegralL2 T f` has a Gaussian law
under `P`. -/
theorem hasGaussianLaw_wienerIntegralL2 (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    HasGaussianLaw (hW.wienerIntegralL2 T f) P :=
  (hW.hasLaw_wienerIntegralL2 hH hK hK1 hHK T f).hasGaussianLaw

/-- At horizon `T = 0`, the deterministic bifractional Wiener integral vanishes identically. -/
@[grind =]
theorem wienerIntegralL2_zero (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (f : Lp ℝ 2 (timeMeasure 0)) :
    hW.wienerIntegralL2 0 f = 0 := by
  apply norm_eq_zero.mp
  have hsq := hW.norm_wienerIntegralL2_sq_le hH hK hK1 hHK 0 f
  have h0 : eLpNorm (⇑f) 2 (timeMeasure 0) = 0 := by simp [timeMeasure_zero]
  have hnorm0 : ‖f‖ = 0 := by rw [Lp.norm_def, h0, ENNReal.toReal_zero]
  rw [hnorm0, zero_pow two_ne_zero, mul_zero] at hsq
  have hnn : 0 ≤ ‖hW.wienerIntegralL2 0 f‖ ^ 2 := sq_nonneg _
  exact sq_eq_zero_iff.mp (le_antisymm hsq hnn)

/-- On a constant integrand `c`, `wienerIntegralL2 T` evaluates to `c • hW.toL2 T`. -/
theorem wienerIntegralL2_const (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) (c : ℝ) :
    hW.wienerIntegralL2 T ((memLp_const c).toLp (fun _ ↦ c)) = c • hW.toL2 T := by
  have heq : (memLp_const (μ := timeMeasure T) (p := 2) c).toLp (fun _ ↦ c) =
      indicatorConstLp 2 (s := Ioc 0 T) measurableSet_Ioc (measure_ne_top _ _) c := by
    apply Lp.ext
    have hae : ∀ᵐ s ∂timeMeasure T, s ∈ Ioc 0 T := by
      rw [timeMeasure_def]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [(memLp_const (μ := timeMeasure T) (p := 2) c).coeFn_toLp,
      indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (hs := measurableSet_Ioc)
        (hμs := measure_ne_top _ _) (c := c), hae] with s hs1 hs2 hs_mem
    rw [hs1, hs2, Set.indicator_of_mem hs_mem]
  rw [heq, hW.wienerIntegralL2_indicatorConstLp_Ioc_of_le hH hK hK1 hHK T
    (zero_le : (0 : ℝ≥0) ≤ T) c, min_self, min_eq_left (zero_le : (0 : ℝ≥0) ≤ T),
    hW.toL2_zero hH.ne' hK.ne', sub_zero]

/-- On `Lp.const 2 (timeMeasure T) c`, `wienerIntegralL2 T` evaluates to `c • hW.toL2 T`. -/
@[grind =]
theorem wienerIntegralL2_lpConst (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) (c : ℝ) :
    hW.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) c) = c • hW.toL2 T := by
  have heq : Lp.const 2 (timeMeasure T) c = (memLp_const c).toLp (fun _ ↦ c) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 (timeMeasure T) c,
      (memLp_const (μ := timeMeasure T) (p := 2) c).coeFn_toLp] with s h1 h2
    rw [h1, h2]
    rfl
  rw [heq, hW.wienerIntegralL2_const hH hK hK1 hHK]

/-- For the constant integrand `1` (`Lp.const 2 (timeMeasure T) 1`), `wienerIntegralL2 T` equals
`hW.toL2 T`. -/
theorem wienerIntegralL2_one (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (T : ℝ≥0) :
    hW.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) 1) = hW.toL2 T := by
  rw [hW.wienerIntegralL2_lpConst hH hK hK1 hHK, one_smul]

end SecondOrderAndGaussian

end IsBifractionalBrownianMotion

end ProbabilityTheory
