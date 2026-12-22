module

public import PaperLib.Probability.StochasticProcess.TwoSidedFbm
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# The Two-Sided Paley–Wiener–Zygmund Deterministic $L^2(\mathbb{R})$ Wiener Integral

For a two-sided Brownian motion `B : ℝ → Ω → ℝ` under `P` (`IsTwoSidedFBM (1 / 2) B P`),
increment inner products in `L²(P)` match Lebesgue overlap `volume.real (Ioc a b ∩ Ioc c d)`,
extending elementary step integrals uniquely from half-open interval indicators
`indicatorConstLp 2 measurableSet_Ioc _ c` to a real linear isometry
`IsTwoSidedFBM.twoSidedWienerL2 : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P`. Its values are
centered Gaussian random variables with independence equivalent to `L²(ℝ)` orthogonality, and
Wiener integrals driven by two independent two-sided Brownian motions are jointly Gaussian,
orthogonal, and stochastically independent.

## Main declarations

* `ProbabilityTheory.IsTwoSidedFBM.toL2`, `ProbabilityTheory.IsTwoSidedFBM.toL2_def`,
  `ProbabilityTheory.IsTwoSidedFBM.coeFn_toL2`, `ProbabilityTheory.IsTwoSidedFBM.toL2_zero`,
  `ProbabilityTheory.IsTwoSidedFBM.inner_toL2`,
  `ProbabilityTheory.IsTwoSidedFBM.norm_toL2_sub_sq`,
  `ProbabilityTheory.IsTwoSidedFBM.continuous_toL2`,
  `ProbabilityTheory.IsTwoSidedFBM.inner_toL2_sub`: `L²(P)` path evaluation, covariance
  inner-product identity, `L²` continuity, and increment overlap formula.
* `ProbabilityTheory.IsTwoSidedFBM.twoSidedWienerL2`,
  `ProbabilityTheory.IsTwoSidedFBM.twoSidedWienerL2_indicatorConstLp_Ioc`,
  `ProbabilityTheory.IsTwoSidedFBM.twoSidedWienerL2_indicatorConstLp_Ioc_of_le`,
  `ProbabilityTheory.IsTwoSidedFBM.eq_twoSidedWienerL2_of_indicatorConstLp_Ioc`,
  `ProbabilityTheory.IsTwoSidedFBM.existsUnique_twoSidedWienerL2_clm`: bundled linear isometry,
  interval-indicator evaluation, and continuous-linear uniqueness.
* `ProbabilityTheory.IsTwoSidedFBM.norm_twoSidedWienerL2`,
  `ProbabilityTheory.IsTwoSidedFBM.inner_twoSidedWienerL2`,
  `ProbabilityTheory.IsTwoSidedFBM.integral_twoSidedWienerL2_eq_zero`,
  `ProbabilityTheory.IsTwoSidedFBM.covariance_twoSidedWienerL2`,
  `ProbabilityTheory.IsTwoSidedFBM.variance_twoSidedWienerL2`: isometry and second-order moments.
* `ProbabilityTheory.IsTwoSidedFBM.hasLaw_twoSidedWienerL2`,
  `ProbabilityTheory.IsTwoSidedFBM.hasGaussianLaw_twoSidedWienerL2`,
  `ProbabilityTheory.IsTwoSidedFBM.hasGaussianLaw_prod_twoSidedWienerL2`,
  `ProbabilityTheory.IsTwoSidedFBM.indepFun_twoSidedWienerL2_iff`: Gaussian laws and
  orthogonality–independence equivalence for a single two-sided Brownian motion.
* `ProbabilityTheory.IsTwoSidedFBM.inner_twoSidedWienerL2_of_indepFun`,
  `ProbabilityTheory.IsTwoSidedFBM.covariance_twoSidedWienerL2_of_indepFun`,
  `ProbabilityTheory.IsTwoSidedFBM.hasLaw_twoSidedWienerL2_add_of_indepFun`,
  `ProbabilityTheory.IsTwoSidedFBM.hasGaussianLaw_twoSidedWienerL2_pair_pi`,
  `ProbabilityTheory.IsTwoSidedFBM.isGaussianProcess_twoSidedWienerL2_comb`,
  `ProbabilityTheory.IsTwoSidedFBM.indepFun_twoSidedWienerL2_of_indepFun`: orthogonality,
  joint Gaussianity, Gaussian linear-combination processes, and independence for two independent
  two-sided Brownian motions.
* `ProbabilityTheory.exists_twoSidedWienerL2_variance_eq_sub`,
  `ProbabilityTheory.exists_twoSidedWienerL2_indep_and_not_indep`: concrete variance and
  independence examples on `exists_continuous_isTwoSidedFBM`.

## References

* Michał Balcerek, Adrian Pacheco-Pozo, Agnieszka Wyłomańska, Krzysztof Burnecki, Diego Krapf,
  *Two-dimensional fractional Brownian motion: Analysis in time and frequency domains*,
  arXiv:2509.07537 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

namespace IsTwoSidedFBM

/-! ### `L²(P)` path evaluation and increment inner products -/

section PathL2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ}

/-- The `L²(P)` equivalence class of the coordinate `B t` of a two-sided Brownian motion. -/
@[expose]
def toL2 (hB : IsTwoSidedFBM (1 / 2) B P) (t : ℝ) : Lp ℝ 2 P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.toLp (B t)

/-- Definitional expansion of `toL2`. -/
theorem toL2_def (hB : IsTwoSidedFBM (1 / 2) B P) :
    hB.toL2 = fun t ↦ (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.toLp (B t) :=
  rfl

/-- Almost-everywhere pointwise representative of `hB.toL2 t`. -/
theorem coeFn_toL2 (hB : IsTwoSidedFBM (1 / 2) B P) (t : ℝ) : hB.toL2 t =ᵐ[P] B t :=
  (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.coeFn_toLp

/-- Inner product of two `L²(P)` path evaluations equals the Brownian covariance
`twoSidedFbmCov (1 / 2) s t = (|s| + |t| - |t - s|) / 2`. -/
theorem inner_toL2 (hB : IsTwoSidedFBM (1 / 2) B P) (s t : ℝ) :
    ⟪hB.toL2 s, hB.toL2 t⟫_ℝ = twoSidedFbmCov (1 / 2) s t := by
  have := hB.isProbabilityMeasure
  have hcov := hB.covariance_eval s t
  rw [covariance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
      (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two,
    hB.integral_eval s, hB.integral_eval t, mul_zero, sub_zero] at hcov
  rw [L2.inner_def, ← hcov]
  refine integral_congr_ae ?_
  filter_upwards [hB.coeFn_toL2 s, hB.coeFn_toL2 t] with ω hs ht
  rw [hs, ht]
  simp [RCLike.inner_apply, mul_comm]

/-- At time `0`, the `L²(P)` path evaluation of a two-sided Brownian motion vanishes. -/
@[simp, grind =]
theorem toL2_zero (hB : IsTwoSidedFBM (1 / 2) B P) : hB.toL2 0 = 0 := by
  apply norm_eq_zero.mp
  have h := hB.inner_toL2 0 0
  rw [real_inner_self_eq_norm_sq, twoSidedFbmCov_zero_left (by norm_num), sq_eq_zero_iff] at h
  exact h

/-- Squared `L²(P)` increment norm `‖hB.toL2 s - hB.toL2 t‖ ^ 2 = |s - t|`. -/
theorem norm_toL2_sub_sq (hB : IsTwoSidedFBM (1 / 2) B P) (s t : ℝ) :
    ‖hB.toL2 s - hB.toL2 t‖ ^ 2 = |s - t| := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    hB.inner_toL2, hB.inner_toL2, hB.inner_toL2, hB.inner_toL2,
    twoSidedFbmCov_self (by norm_num), twoSidedFbmCov_self (by norm_num),
    twoSidedFbmCov_symm, twoSidedFbmCov_apply, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    Real.rpow_one, Real.rpow_one, Real.rpow_one]
  ring

/-- The map `t ↦ hB.toL2 t` is continuous from `ℝ` into `L²(P)`. -/
theorem continuous_toL2 (hB : IsTwoSidedFBM (1 / 2) B P) : Continuous hB.toL2 := by
  rw [Metric.continuous_iff]
  intro s ε hε
  refine ⟨ε ^ 2, sq_pos_of_pos hε, fun t ht ↦ ?_⟩
  rw [dist_eq_norm, Real.norm_eq_abs] at ht
  rw [dist_eq_norm]
  have hsq : ‖hB.toL2 t - hB.toL2 s‖ ^ 2 < ε ^ 2 := by
    rw [hB.norm_toL2_sub_sq]
    exact ht
  nlinarith [norm_nonneg (hB.toL2 t - hB.toL2 s)]

/-- **Increment overlap identity**: for all `a ≤ b` and `c ≤ d` in `ℝ`, the `L²(P)` inner product
of `hB.toL2 b - hB.toL2 a` and `hB.toL2 d - hB.toL2 c` equals the Lebesgue measure
`volume.real (Ioc a b ∩ Ioc c d)`. -/
theorem inner_toL2_sub (hB : IsTwoSidedFBM (1 / 2) B P)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ⟪hB.toL2 b - hB.toL2 a, hB.toL2 d - hB.toL2 c⟫_ℝ = volume.real (Ioc a b ∩ Ioc c d) := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    hB.inner_toL2, hB.inner_toL2, hB.inner_toL2, hB.inner_toL2,
    Ioc_inter_Ioc, Real.volume_real_Ioc]
  simp only [twoSidedFbmCov_apply, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  rcases le_total b c with hbc | hcb
  · rw [abs_of_nonneg (by linarith : 0 ≤ d - b), abs_of_nonneg (by linarith : 0 ≤ c - b),
      abs_of_nonneg (by linarith : 0 ≤ d - a), abs_of_nonneg (by linarith : 0 ≤ c - a),
      min_eq_left (hbc.trans hcd), max_eq_right (hab.trans hbc),
      max_eq_right (by linarith : b - c ≤ 0)]
    ring
  · rcases le_total d a with hda | had
    · rw [abs_of_nonpos (by linarith : d - b ≤ 0), abs_of_nonpos (by linarith : c - b ≤ 0),
        abs_of_nonpos (by linarith : d - a ≤ 0), abs_of_nonpos (by linarith : c - a ≤ 0),
        min_eq_right (hda.trans hab), max_eq_left (hcd.trans hda),
        max_eq_right (by linarith : d - a ≤ 0)]
      ring
    · rw [abs_of_nonpos (by linarith : c - b ≤ 0), abs_of_nonneg (by linarith : 0 ≤ d - a)]
      rcases le_total a c with hac | hca <;> rcases le_total b d with hbd | hdb
      · rw [abs_of_nonneg (by linarith : 0 ≤ d - b), abs_of_nonneg (by linarith : 0 ≤ c - a),
          max_eq_right hac, min_eq_left hbd, max_eq_left (by linarith : 0 ≤ b - c)]
        ring
      · rw [abs_of_nonpos (by linarith : d - b ≤ 0), abs_of_nonneg (by linarith : 0 ≤ c - a),
          max_eq_right hac, min_eq_right hdb, max_eq_left (by linarith : 0 ≤ d - c)]
        ring
      · rw [abs_of_nonneg (by linarith : 0 ≤ d - b), abs_of_nonpos (by linarith : c - a ≤ 0),
          max_eq_left hca, min_eq_left hbd, max_eq_left (by linarith : 0 ≤ b - a)]
        ring
      · rw [abs_of_nonpos (by linarith : d - b ≤ 0), abs_of_nonpos (by linarith : c - a ≤ 0),
          max_eq_left hca, min_eq_right hdb, max_eq_left (by linarith : 0 ≤ d - a)]
        ring

end PathL2

/-! ### Construction and uniqueness of the two-sided Wiener integral linear isometry -/

section Construction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ}

private lemma smul_indicatorConstLp_one {s : Set ℝ} (hs : MeasurableSet s)
    (hμs : (volume : Measure ℝ) s ≠ ∞) (c : ℝ) :
    c • indicatorConstLp (μ := (volume : Measure ℝ)) 2 hs hμs (1 : ℝ) =
      indicatorConstLp (μ := (volume : Measure ℝ)) 2 hs hμs c := by
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_smul c (indicatorConstLp (μ := (volume : Measure ℝ)) 2 hs hμs (1 : ℝ)),
    indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2) (hs := hs) (hμs := hμs)
      (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2) (hs := hs) (hμs := hμs) (c := c)]
    with x hx1 hx2 hx3
  rw [hx1, hx3]
  simp only [Pi.smul_apply, smul_eq_mul, hx2]
  by_cases hxs : x ∈ s <;> simp [hxs]

private lemma dense_span_indicatorConstLp_Ioc :
    (Submodule.span ℝ {g : Lp ℝ 2 (volume : Measure ℝ) | ∃ a b : ℝ,
      g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
        measure_Ioc_lt_top.ne 1}).topologicalClosure = ⊤ := by
  let S : Set (Set ℝ) := {s | ∃ a b : ℝ, s = Ioc a b}
  have hgen : Real.measurableSpace = MeasurableSpace.generateFrom S := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioc_le ℝ]
      apply MeasurableSpace.generateFrom_le
      rintro s ⟨a, b, _, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨a, b, rfl⟩
    · apply MeasurableSpace.generateFrom_le
      rintro s ⟨a, b, rfl⟩
      exact measurableSet_Ioc
  have hpi : IsPiSystem S := by
    rintro u ⟨a, b, rfl⟩ v ⟨c, d, rfl⟩ _
    exact ⟨max a c, min b d, Ioc_inter_Ioc⟩
  have hcover : IsCountablySpanning S := by
    refine ⟨fun n : ℕ ↦ Ioc (-(n : ℝ)) (n : ℝ), fun n ↦ ⟨-(n : ℝ), (n : ℝ), rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Set.mem_Ioc]
    refine ⟨⌈|x|⌉₊ + 1, ?_, ?_⟩
    · have h1 : |x| ≤ (⌈|x|⌉₊ : ℝ) := Nat.le_ceil |x|
      have h2 : -|x| ≤ x := neg_abs_le x
      push_cast
      linarith
    · have h1 : |x| ≤ (⌈|x|⌉₊ : ℝ) := Nat.le_ceil |x|
      have h2 : x ≤ |x| := le_abs_self x
      push_cast
      linarith
  have hfin : ∀ s ∈ S, (volume : Measure ℝ) s ≠ ∞ := by
    rintro _ ⟨a, b, rfl⟩
    exact measure_Ioc_lt_top.ne
  have hd := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    hgen hpi hcover hfin
  apply top_unique
  rw [← hd]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro g ⟨s, ⟨a, b, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨a, b, rfl⟩

private def stepToLp : ((ℝ × ℝ) →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  Finsupp.linearCombination ℝ fun p : ℝ × ℝ ↦
    indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc p.1 p.2)
      measurableSet_Ioc measure_Ioc_lt_top.ne 1

private def stepWiener (hB : IsTwoSidedFBM (1 / 2) B P) :
    ((ℝ × ℝ) →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 P :=
  Finsupp.linearCombination ℝ fun p : ℝ × ℝ ↦
    if p.1 ≤ p.2 then hB.toL2 p.2 - hB.toL2 p.1 else 0

private lemma denseRange_stepToLp : DenseRange stepToLp := by
  change Dense (Set.range stepToLp)
  have hset : Set.range (fun p : ℝ × ℝ ↦
      indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℝ)) =
      {g : Lp ℝ 2 (volume : Measure ℝ) | ∃ a b : ℝ,
        g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc measure_Ioc_lt_top.ne 1} := by
    ext g
    exact ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨(a, b), h.symm⟩⟩
  have hrange : Set.range stepToLp =
      (Submodule.span ℝ {g : Lp ℝ 2 (volume : Measure ℝ) | ∃ a b : ℝ,
        g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc measure_Ioc_lt_top.ne 1} :
        Set (Lp ℝ 2 (volume : Measure ℝ))) := by
    rw [← LinearMap.coe_range, stepToLp, Finsupp.range_linearCombination, hset]
  rw [hrange, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    dense_span_indicatorConstLp_Ioc, Submodule.top_coe]

private lemma stepWiener_eq_sum (hB : IsTwoSidedFBM (1 / 2) B P) (v : (ℝ × ℝ) →₀ ℝ) :
    stepWiener hB v =
      v.sum fun p c ↦ if p.1 ≤ p.2 then c • (hB.toL2 p.2 - hB.toL2 p.1) else 0 := by
  rw [stepWiener, Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only
  split_ifs <;> simp

private lemma stepToLp_eq_sum (v : (ℝ × ℝ) →₀ ℝ) :
    stepToLp v =
      v.sum fun p c ↦ indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc measure_Ioc_lt_top.ne c := by
  rw [stepToLp, Finsupp.linearCombination_apply]
  exact Finset.sum_congr rfl fun p _ ↦
    smul_indicatorConstLp_one measurableSet_Ioc measure_Ioc_lt_top.ne (v p)

private lemma indicatorConstLp_Ioc_eq_zero_of_gt {a b : ℝ} (hab : b < a) (c : ℝ) :
    indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc a b)
      measurableSet_Ioc measure_Ioc_lt_top.ne c = 0 := by
  apply norm_eq_zero.mp
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), Set.Ioc_eq_empty hab.not_gt,
    measureReal_empty]
  norm_num

private lemma inner_stepAtom_eq (hB : IsTwoSidedFBM (1 / 2) B P) (p q : ℝ × ℝ) :
    ⟪if p.1 ≤ p.2 then hB.toL2 p.2 - hB.toL2 p.1 else 0,
      if q.1 ≤ q.2 then hB.toL2 q.2 - hB.toL2 q.1 else 0⟫_ℝ =
      ⟪indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc p.1 p.2)
          measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℝ),
        indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc q.1 q.2)
          measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℝ)⟫_ℝ := by
  rcases le_or_gt p.1 p.2 with hp | hp
  · rcases le_or_gt q.1 q.2 with hq | hq
    · simp only [hp, hq, ↓reduceIte, hB.inner_toL2_sub hp hq,
        L2.inner_indicatorConstLp_indicatorConstLp (hμs := measure_Ioc_lt_top.ne)
          (hμt := measure_Ioc_lt_top.ne) measurableSet_Ioc measurableSet_Ioc]
      simp
    · simp only [hp, hq.not_ge, ↓reduceIte, inner_zero_right,
        indicatorConstLp_Ioc_eq_zero_of_gt hq 1]
  · simp only [hp.not_ge, ↓reduceIte, inner_zero_left,
      indicatorConstLp_Ioc_eq_zero_of_gt hp 1]

private lemma norm_stepWiener_eq (hB : IsTwoSidedFBM (1 / 2) B P) (v : (ℝ × ℝ) →₀ ℝ) :
    ‖stepWiener hB v‖ = ‖stepToLp v‖ := by
  have hsq : ‖stepWiener hB v‖ ^ 2 = ‖stepToLp v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      stepWiener, stepToLp, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, Finsupp.sum]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hB.inner_stepAtom_eq q p]
  nlinarith [norm_nonneg (stepWiener hB v), norm_nonneg (stepToLp v)]

/-- **The two-sided Paley–Wiener–Zygmund deterministic Wiener integral** on `ℝ`: the unique real
linear isometry `Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P` sending the half-open interval
indicator `c · 1_{(a, b]}` (`a ≤ b`) to the Brownian increment
`c • (hB.toL2 b - hB.toL2 a)`. -/
def twoSidedWienerL2 (hB : IsTwoSidedFBM (1 / 2) B P) :
    Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (stepWiener hB).extendOfIsometry denseRange_stepToLp (hB.norm_stepWiener_eq)

private lemma twoSidedWienerL2_stepToLp (hB : IsTwoSidedFBM (1 / 2) B P) (v : (ℝ × ℝ) →₀ ℝ) :
    hB.twoSidedWienerL2 (stepToLp v) = stepWiener hB v :=
  LinearMap.extendOfIsometry_eq _ denseRange_stepToLp hB.norm_stepWiener_eq v

/-- Evaluation of `twoSidedWienerL2` on an arbitrary half-open interval indicator
`indicatorConstLp 2 measurableSet_Ioc _ c` (vanishing when `b < a`). -/
@[simp, grind =]
theorem twoSidedWienerL2_indicatorConstLp_Ioc (hB : IsTwoSidedFBM (1 / 2) B P) (a b c : ℝ)
    {hμs : (volume : Measure ℝ) (Ioc a b) ≠ ∞} :
    hB.twoSidedWienerL2 (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc hμs c) =
      if a ≤ b then c • (hB.toL2 b - hB.toL2 a) else 0 := by
  have heq : indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc a b)
      measurableSet_Ioc hμs c = stepToLp (Finsupp.single (a, b) c) := by
    rw [stepToLp, Finsupp.linearCombination_single, smul_indicatorConstLp_one]
  rw [heq, hB.twoSidedWienerL2_stepToLp, stepWiener, Finsupp.linearCombination_single]
  dsimp only
  split_ifs <;> simp

/-- For `a ≤ b` in `ℝ`, `twoSidedWienerL2` sends `c · 1_{(a, b]}` to
`c • (hB.toL2 b - hB.toL2 a)`. -/
theorem twoSidedWienerL2_indicatorConstLp_Ioc_of_le (hB : IsTwoSidedFBM (1 / 2) B P)
    {a b : ℝ} (hab : a ≤ b) (c : ℝ) {hμs : (volume : Measure ℝ) (Ioc a b) ≠ ∞} :
    hB.twoSidedWienerL2 (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc hμs c) =
      c • (hB.toL2 b - hB.toL2 a) := by
  rw [hB.twoSidedWienerL2_indicatorConstLp_Ioc, ite_eq_left_iff.mpr fun h ↦ absurd hab h]

/-- **Uniqueness of the two-sided Paley–Wiener–Zygmund continuous linear operator**: any continuous
linear map `L : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 P` matching `hB.toL2 b - hB.toL2 a` on
every ordered half-open interval indicator `1_{(a, b]}` (`a ≤ b`) coincides with
`hB.twoSidedWienerL2.toContinuousLinearMap`. -/
theorem eq_twoSidedWienerL2_of_indicatorConstLp_Ioc (hB : IsTwoSidedFBM (1 / 2) B P)
    (L : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 P)
    (hL : ∀ ⦃a b : ℝ⦄, a ≤ b →
      L (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc measure_Ioc_lt_top.ne 1) =
        hB.toL2 b - hB.toL2 a) :
    L = hB.twoSidedWienerL2.toContinuousLinearMap := by
  symm
  change (stepWiener hB).extendOfNorm stepToLp = L
  refine LinearMap.extendOfNorm_unique denseRange_stepToLp 1
    (fun v ↦ by simp [hB.norm_stepWiener_eq v]) L ?_
  apply Finsupp.lhom_ext'
  intro ⟨a, b⟩
  apply LinearMap.ext_ring
  change L (stepToLp (Finsupp.single (a, b) 1)) = stepWiener hB (Finsupp.single (a, b) 1)
  rw [stepToLp, stepWiener, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    one_smul, one_smul]
  dsimp only
  rcases le_or_gt a b with hab | hab
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h, hL hab]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab.not_ge,
      indicatorConstLp_Ioc_eq_zero_of_gt hab 1, map_zero]

/-- **Existence and uniqueness of the two-sided Wiener integral continuous linear map**
characterized by ordered interval indicators `1_{(a, b]}` (`a ≤ b`). -/
theorem existsUnique_twoSidedWienerL2_clm (hB : IsTwoSidedFBM (1 / 2) B P) :
    ∃! L : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 P,
      ∀ ⦃a b : ℝ⦄, a ≤ b →
        L (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc measure_Ioc_lt_top.ne 1) =
          hB.toL2 b - hB.toL2 a :=
  ⟨hB.twoSidedWienerL2.toContinuousLinearMap,
    fun _ _ hab ↦ by
      simpa using hB.twoSidedWienerL2_indicatorConstLp_Ioc_of_le hab 1
        (hμs := measure_Ioc_lt_top.ne),
    fun L hL ↦ hB.eq_twoSidedWienerL2_of_indicatorConstLp_Ioc L hL⟩

/-- Norm preservation (`L²` Itô–Wiener isometry) for two-sided deterministic integrands. -/
@[grind =]
theorem norm_twoSidedWienerL2 (hB : IsTwoSidedFBM (1 / 2) B P)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖hB.twoSidedWienerL2 f‖ = ‖f‖ :=
  hB.twoSidedWienerL2.norm_map f

/-- Inner product preservation for two-sided deterministic Wiener integrals. -/
@[grind =]
theorem inner_twoSidedWienerL2 (hB : IsTwoSidedFBM (1 / 2) B P)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪hB.twoSidedWienerL2 f, hB.twoSidedWienerL2 g⟫_ℝ = ⟪f, g⟫_ℝ :=
  hB.twoSidedWienerL2.inner_map_map f g

/-- Every two-sided deterministic Wiener integral has expectation zero under `P`. -/
@[simp, grind =]
theorem integral_twoSidedWienerL2_eq_zero (hB : IsTwoSidedFBM (1 / 2) B P)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ ω, hB.twoSidedWienerL2 f ω ∂P = 0 := by
  have := hB.isProbabilityMeasure
  let oneP : Lp ℝ 2 P := Lp.const 2 P (1 : ℝ)
  have hint_eq (Y : Lp ℝ 2 P) : ∫ ω, Y ω ∂P = ⟪oneP, Y⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1
    rw [h1]
    simp [RCLike.inner_apply]
  let Φ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ oneP).comp hB.twoSidedWienerL2.toContinuousLinearMap
  have hΦ_eq (g : Lp ℝ 2 (volume : Measure ℝ)) : Φ g = ∫ ω, hB.twoSidedWienerL2 g ω ∂P := by
    simpa [Φ, innerSL_apply_apply] using (hint_eq (hB.twoSidedWienerL2 g)).symm
  rw [← hΦ_eq f]
  refine denseRange_stepToLp.induction ?_ (isClosed_eq Φ.continuous continuous_const) f
  rintro _ ⟨v, rfl⟩
  rw [stepToLp_eq_sum, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [hΦ_eq, hB.twoSidedWienerL2_indicatorConstLp_Ioc]
  rcases le_or_gt p.1 p.2 with hp | hp
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    have hsub : ∫ ω, (v p • (hB.toL2 p.2 - hB.toL2 p.1) : Lp ℝ 2 P) ω ∂P =
        ∫ ω, v p * (B p.2 ω - B p.1 ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (v p) (hB.toL2 p.2 - hB.toL2 p.1),
        Lp.coeFn_sub (hB.toL2 p.2) (hB.toL2 p.1), hB.coeFn_toL2 p.2, hB.coeFn_toL2 p.1]
        with ω h0 h1 h2 h3
      rw [h0]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h1, Pi.sub_apply, h2, h3]
    rw [hsub, integral_const_mul, integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
      hB.integral_eval, hB.integral_eval, sub_self, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp.not_ge]
    refine (integral_congr_ae (Lp.coeFn_zero ℝ 2 P)).trans ?_
    simp

/-- Covariance of two two-sided deterministic Wiener integrals equals their `L²(ℝ)` inner
product. -/
@[simp, grind =]
theorem covariance_twoSidedWienerL2 (hB : IsTwoSidedFBM (1 / 2) B P)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    cov[hB.twoSidedWienerL2 f, hB.twoSidedWienerL2 g; P] = ⟪f, g⟫_ℝ := by
  have := hB.isProbabilityMeasure
  rw [covariance_eq_sub (Lp.memLp (hB.twoSidedWienerL2 f)) (Lp.memLp (hB.twoSidedWienerL2 g)),
    hB.integral_twoSidedWienerL2_eq_zero, hB.integral_twoSidedWienerL2_eq_zero, mul_zero,
    sub_zero, ← hB.inner_twoSidedWienerL2 f g, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- Variance of a two-sided deterministic Wiener integral equals its squared `L²(ℝ)` norm. -/
@[simp, grind =]
theorem variance_twoSidedWienerL2 (hB : IsTwoSidedFBM (1 / 2) B P)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Var[hB.twoSidedWienerL2 f; P] = ‖f‖ ^ 2 := by
  have := hB.isProbabilityMeasure
  rw [← covariance_self (Lp.stronglyMeasurable _).aemeasurable,
    hB.covariance_twoSidedWienerL2, real_inner_self_eq_norm_sq]

end Construction

/-! ### Centered Gaussian law, orthogonality–independence, and independent Brownian motions -/

section GaussianAndIndependence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B B₁ B₂ : ℝ → Ω → ℝ}

private lemma hasLaw_gaussianReal_of_tendsto_L2 [IsProbabilityMeasure P]
    {g : ℕ → Lp ℝ 2 P} {target : Lp ℝ 2 P} {v : ℕ → ℝ≥0} {v₀ : ℝ≥0}
    (hg_tend : Tendsto g atTop (𝓝 target))
    (hlaw : ∀ n, HasLaw (g n) (gaussianReal 0 (v n)) P)
    (hv_tend : Tendsto (fun n ↦ (v n : ℝ)) atTop (𝓝 (v₀ : ℝ))) :
    HasLaw target (gaussianReal 0 v₀) P := by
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
      fun n ↦ Complex.exp (Complex.ofReal (-((v n : ℝ) * t ^ 2 / 2))) := by
    ext n
    rw [(hlaw n).map_eq, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, zero_sub]
  rw [hcf_n] at hcf
  have hcf_lim : Tendsto (fun n ↦ Complex.exp (Complex.ofReal (-((v n : ℝ) * t ^ 2 / 2)))) atTop
      (𝓝 (Complex.exp (Complex.ofReal (-((v₀ : ℝ) * t ^ 2 / 2))))) := by
    have hr : Tendsto (fun n ↦ -((v n : ℝ) * t ^ 2 / 2)) atTop
        (𝓝 (-((v₀ : ℝ) * t ^ 2 / 2))) :=
      ((hv_tend.mul_const (t ^ 2)).div_const 2).neg
    have hc : Tendsto (fun n ↦ Complex.ofReal (-((v n : ℝ) * t ^ 2 / 2))) atTop
        (𝓝 (Complex.ofReal (-((v₀ : ℝ) * t ^ 2 / 2)))) :=
      (Complex.continuous_ofReal.tendsto _).comp hr
    exact (Complex.continuous_exp.tendsto _).comp hc
  have heq : charFun (P.map (⇑target)) t =
      Complex.exp (Complex.ofReal (-((v₀ : ℝ) * t ^ 2 / 2))) :=
    tendsto_nhds_unique hcf hcf_lim
  change charFun (P.map (⇑target)) t = charFun (gaussianReal 0 v₀) t
  rw [heq, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, zero_sub]

private lemma stepWiener_ae_eq_eval (hB : IsTwoSidedFBM (1 / 2) B P) (v : (ℝ × ℝ) →₀ ℝ) :
    (stepWiener hB v : Lp ℝ 2 P) =ᵐ[P] fun ω ↦
      ∑ p ∈ v.support, if p.1 ≤ p.2 then v p * (B p.2 ω - B p.1 ω) else 0 := by
  rw [hB.stepWiener_eq_sum, Finsupp.sum]
  have hcoe_sum := Lp.coeFn_finsetSum (s := v.support)
    (fun p ↦ if p.1 ≤ p.2 then v p • (hB.toL2 p.2 - hB.toL2 p.1) else 0)
  have hcoe_terms : ∀ᶠ ω in ae P, ∀ p ∈ v.support,
      (if p.1 ≤ p.2 then v p • (hB.toL2 p.2 - hB.toL2 p.1) else (0 : Lp ℝ 2 P)) ω =
        if p.1 ≤ p.2 then v p * (B p.2 ω - B p.1 ω) else 0 := by
    refine eventually_all_finset v.support |>.mpr fun p _ ↦ ?_
    by_cases hp : p.1 ≤ p.2
    · simp only [hp, ↓reduceIte]
      filter_upwards [Lp.coeFn_smul (v p) (hB.toL2 p.2 - hB.toL2 p.1),
        Lp.coeFn_sub (hB.toL2 p.2) (hB.toL2 p.1), hB.coeFn_toL2 p.2, hB.coeFn_toL2 p.1]
        with ω h1 h2 h3 h4
      rw [h1]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h2, Pi.sub_apply, h3, h4]
    · simp only [hp, ↓reduceIte]
      exact Lp.coeFn_zero ℝ 2 P
  filter_upwards [hcoe_sum, hcoe_terms] with ω hsum hterms
  rw [hsum, Finset.sum_apply, Finset.sum_congr rfl hterms]

private lemma hasGaussianLaw_stepWiener (hB : IsTwoSidedFBM (1 / 2) B P) (v : (ℝ × ℝ) →₀ ℝ) :
    HasGaussianLaw (stepWiener hB v) P := by
  classical
  let J : Finset ℝ := v.support.image Prod.fst ∪ v.support.image Prod.snd
  have hmem1 (p : ℝ × ℝ) (hp : p ∈ v.support) : p.1 ∈ J :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
  have hmem2 (p : ℝ × ℝ) (hp : p ∈ v.support) : p.2 ∈ J :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
  let termCLM (p : {q // q ∈ v.support}) : (J → ℝ) →L[ℝ] ℝ :=
    if p.val.1 ≤ p.val.2 then
      v p.val •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) ⟨p.val.2, hmem2 p.val p.property⟩ -
         ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) ⟨p.val.1, hmem1 p.val p.property⟩)
    else 0
  let L : (J → ℝ) →L[ℝ] ℝ := ∑ p ∈ v.support.attach, termCLM p
  have hG : HasGaussianLaw (fun ω ↦ L (J.restrict (B · ω))) P :=
    (hB.isGaussianProcess.hasGaussianLaw J).map_fun L
  refine hG.congr ?_
  filter_upwards [hB.stepWiener_ae_eq_eval v] with ω hω
  rw [hω]
  simp only [L, termCLM, sum_apply]
  rw [← Finset.sum_attach v.support fun p ↦
    if p.1 ≤ p.2 then v p * (B p.2 ω - B p.1 ω) else 0]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp [Finset.restrict_def, smul_eq_mul]

private lemma hasLaw_stepWiener (hB : IsTwoSidedFBM (1 / 2) B P) (v : (ℝ × ℝ) →₀ ℝ) :
    HasLaw (hB.twoSidedWienerL2 (stepToLp v)) (gaussianReal 0 (‖stepToLp v‖₊ ^ 2)) P := by
  have := hB.isProbabilityMeasure
  have hG : HasGaussianLaw (hB.twoSidedWienerL2 (stepToLp v)) P := by
    rw [hB.twoSidedWienerL2_stepToLp]
    exact hB.hasGaussianLaw_stepWiener v
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hB.integral_twoSidedWienerL2_eq_zero,
    hB.variance_twoSidedWienerL2]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_pow, coe_nnNorm]

/-- **Centered Gaussian law of the two-sided Wiener integral**: for every
`f : Lp ℝ 2 (volume : Measure ℝ)`, `hB.twoSidedWienerL2 f` has distribution
`gaussianReal 0 (‖f‖₊ ^ 2)` under `P`. -/
theorem hasLaw_twoSidedWienerL2 (hB : IsTwoSidedFBM (1 / 2) B P)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    HasLaw (hB.twoSidedWienerL2 f) (gaussianReal 0 (‖f‖₊ ^ 2)) P := by
  have := hB.isProbabilityMeasure
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (denseRange_stepToLp f)
  choose v hv using hu_mem
  have hu' : Tendsto (fun n ↦ stepToLp (v n)) atTop (𝓝 f) := by
    simpa only [hv] using hu_tend
  have hg_tend : Tendsto (fun n ↦ hB.twoSidedWienerL2 (stepToLp (v n))) atTop
      (𝓝 (hB.twoSidedWienerL2 f)) :=
    (hB.twoSidedWienerL2.continuous.tendsto f).comp hu'
  have hv_tend : Tendsto (fun n ↦ ((‖stepToLp (v n)‖₊ ^ 2 : ℝ≥0) : ℝ)) atTop
      (𝓝 ((‖f‖₊ ^ 2 : ℝ≥0) : ℝ)) := by
    simpa only [NNReal.coe_pow, coe_nnNorm, Function.comp_apply] using
      ((continuous_norm.tendsto f).comp hu').pow 2
  exact hasLaw_gaussianReal_of_tendsto_L2 hg_tend (fun n ↦ hB.hasLaw_stepWiener (v n)) hv_tend

/-- Every two-sided deterministic Wiener integral `hB.twoSidedWienerL2 f` has a Gaussian law
under `P`. -/
theorem hasGaussianLaw_twoSidedWienerL2 (hB : IsTwoSidedFBM (1 / 2) B P)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    HasGaussianLaw (hB.twoSidedWienerL2 f) P :=
  (hB.hasLaw_twoSidedWienerL2 f).hasGaussianLaw

/-- Any pair of two-sided deterministic Wiener integrals
`(hB.twoSidedWienerL2 f, hB.twoSidedWienerL2 g)` is jointly Gaussian on `ℝ × ℝ` under `P`. -/
theorem hasGaussianLaw_prod_twoSidedWienerL2 (hB : IsTwoSidedFBM (1 / 2) B P)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    HasGaussianLaw (fun ω ↦ (hB.twoSidedWienerL2 f ω, hB.twoSidedWienerL2 g ω)) P := by
  have := hB.isProbabilityMeasure
  have haemeas : AEMeasurable
      (fun ω ↦ (hB.twoSidedWienerL2 f ω, hB.twoSidedWienerL2 g ω)) P :=
    (Lp.stronglyMeasurable _).aemeasurable.prodMk (Lp.stronglyMeasurable _).aemeasurable
  refine ⟨haemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let α : ℝ := L (1, 0)
  let β : ℝ := L (0, 1)
  have hL_pair (x y : ℝ) : L (x, y) = α * x + β * y := by
    have hdecomp : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [α, β]
    ring
  let h : Lp ℝ 2 (volume : Measure ℝ) := α • f + β • g
  refine ⟨0, ‖h‖₊ ^ 2, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable haemeas]
  have hae : L ∘ (fun ω ↦ (hB.twoSidedWienerL2 f ω, hB.twoSidedWienerL2 g ω)) =ᵐ[P]
      hB.twoSidedWienerL2 h := by
    have hlin : hB.twoSidedWienerL2 h =
        α • hB.twoSidedWienerL2 f + β • hB.twoSidedWienerL2 g := by
      simp [h, map_add, map_smul]
    rw [hlin]
    filter_upwards [
      Lp.coeFn_add (α • hB.twoSidedWienerL2 f) (β • hB.twoSidedWienerL2 g),
      Lp.coeFn_smul α (hB.twoSidedWienerL2 f),
      Lp.coeFn_smul β (hB.twoSidedWienerL2 g)] with ω hadd hsmul1 hsmul2
    simp only [Function.comp_apply, hL_pair]
    rw [hadd, Pi.add_apply, hsmul1, hsmul2]
    simp [Pi.smul_apply, smul_eq_mul]
  rw [Measure.map_congr hae, (hB.hasLaw_twoSidedWienerL2 h).map_eq]

/-- **Orthogonality–independence equivalence for two-sided Wiener integrals**:
`hB.twoSidedWienerL2 f` and `hB.twoSidedWienerL2 g` are stochastically independent under `P`
if and only if `⟪f, g⟫_ℝ = 0` in `Lp ℝ 2 (volume : Measure ℝ)`. -/
theorem indepFun_twoSidedWienerL2_iff (hB : IsTwoSidedFBM (1 / 2) B P)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    IndepFun (hB.twoSidedWienerL2 f) (hB.twoSidedWienerL2 g) P ↔ ⟪f, g⟫_ℝ = 0 := by
  have := hB.isProbabilityMeasure
  constructor
  · intro hind
    rw [← hB.covariance_twoSidedWienerL2 f g]
    exact hind.covariance_eq_zero (Lp.memLp _) (Lp.memLp _)
  · intro horth
    refine (hB.hasGaussianLaw_prod_twoSidedWienerL2 f g).indepFun_of_covariance_eq_zero ?_
    rw [hB.covariance_twoSidedWienerL2 f g, horth]

private lemma indepFun_stepWiener_of_indepFun
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    (v₁ v₂ : (ℝ × ℝ) →₀ ℝ) :
    IndepFun (stepWiener hB₁ v₁) (stepWiener hB₂ v₂) P := by
  let φ₁ : (ℝ → ℝ) → ℝ := fun x ↦ ∑ p ∈ v₁.support, if p.1 ≤ p.2 then v₁ p * (x p.2 - x p.1) else 0
  let φ₂ : (ℝ → ℝ) → ℝ := fun x ↦ ∑ p ∈ v₂.support, if p.1 ≤ p.2 then v₂ p * (x p.2 - x p.1) else 0
  have hφ₁ : Measurable φ₁ := by
    refine Finset.measurable_sum v₁.support fun p _ ↦ ?_
    by_cases hp : p.1 ≤ p.2
    · simp only [hp, ↓reduceIte]
      exact measurable_const.mul ((measurable_pi_apply p.2).sub (measurable_pi_apply p.1))
    · simp only [hp, ↓reduceIte]
      exact measurable_const
  have hφ₂ : Measurable φ₂ := by
    refine Finset.measurable_sum v₂.support fun p _ ↦ ?_
    by_cases hp : p.1 ≤ p.2
    · simp only [hp, ↓reduceIte]
      exact measurable_const.mul ((measurable_pi_apply p.2).sub (measurable_pi_apply p.1))
    · simp only [hp, ↓reduceIte]
      exact measurable_const
  exact (hind.comp hφ₁ hφ₂).congr (hB₁.stepWiener_ae_eq_eval v₁).symm
    (hB₂.stepWiener_ae_eq_eval v₂).symm

/-- **Orthogonality across independent two-sided Brownian motions**: if `B₁` and `B₂` are
independent two-sided Brownian motions under `P`, then their deterministic Wiener integrals are
orthogonal in `L²(P)`. -/
theorem inner_twoSidedWienerL2_of_indepFun
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪hB₁.twoSidedWienerL2 f, hB₂.twoSidedWienerL2 g⟫_ℝ = 0 := by
  have := hB₁.isProbabilityMeasure
  have hstep (v₁ v₂ : (ℝ × ℝ) →₀ ℝ) :
      ⟪hB₁.twoSidedWienerL2 (stepToLp v₁), hB₂.twoSidedWienerL2 (stepToLp v₂)⟫_ℝ = 0 := by
    have hcov : cov[hB₁.twoSidedWienerL2 (stepToLp v₁), hB₂.twoSidedWienerL2 (stepToLp v₂); P] =
        0 := by
      rw [hB₁.twoSidedWienerL2_stepToLp, hB₂.twoSidedWienerL2_stepToLp]
      exact (indepFun_stepWiener_of_indepFun hB₁ hB₂ hind v₁ v₂).covariance_eq_zero
        (Lp.memLp _) (Lp.memLp _)
    rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), hB₁.integral_twoSidedWienerL2_eq_zero,
      hB₂.integral_twoSidedWienerL2_eq_zero, mul_zero, sub_zero] at hcov
    rw [L2.inner_def, ← hcov]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [RCLike.inner_apply, mul_comm]
  have hleft (v₂ : (ℝ × ℝ) →₀ ℝ) :
      ⟪hB₁.twoSidedWienerL2 f, hB₂.twoSidedWienerL2 (stepToLp v₂)⟫_ℝ = 0 := by
    let Φ : Lp ℝ 2 (volume : Measure ℝ) → ℝ :=
      fun h ↦ ⟪hB₁.twoSidedWienerL2 h, hB₂.twoSidedWienerL2 (stepToLp v₂)⟫_ℝ
    have hcont : Continuous Φ :=
      (Continuous.inner hB₁.twoSidedWienerL2.continuous continuous_const)
    exact denseRange_stepToLp.induction (fun _ ⟨v₁, hv₁⟩ ↦ hv₁ ▸ hstep v₁ v₂)
      (isClosed_eq hcont continuous_const) f
  let Ψ : Lp ℝ 2 (volume : Measure ℝ) → ℝ :=
    fun h ↦ ⟪hB₁.twoSidedWienerL2 f, hB₂.twoSidedWienerL2 h⟫_ℝ
  have hcont : Continuous Ψ :=
    Continuous.inner continuous_const hB₂.twoSidedWienerL2.continuous
  exact denseRange_stepToLp.induction (fun _ ⟨v₂, hv₂⟩ ↦ hv₂ ▸ hleft v₂)
    (isClosed_eq hcont continuous_const) g

/-- Covariance of two-sided Wiener integrals driven by two independent two-sided Brownian motions
vanishes. -/
theorem covariance_twoSidedWienerL2_of_indepFun
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    cov[hB₁.twoSidedWienerL2 f, hB₂.twoSidedWienerL2 g; P] = 0 := by
  have := hB₁.isProbabilityMeasure
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), hB₁.integral_twoSidedWienerL2_eq_zero,
    hB₂.integral_twoSidedWienerL2_eq_zero, mul_zero, sub_zero,
    ← inner_twoSidedWienerL2_of_indepFun hB₁ hB₂ hind f g, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- **Gaussian sum law across independent two-sided Brownian motions**: for independent two-sided
Brownian motions `B₁` and `B₂`, the `L²(P)` sum
`hB₁.twoSidedWienerL2 f + hB₂.twoSidedWienerL2 g` has law
`gaussianReal 0 (‖f‖₊ ^ 2 + ‖g‖₊ ^ 2)` under `P`. -/
theorem hasLaw_twoSidedWienerL2_add_of_indepFun
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    HasLaw (hB₁.twoSidedWienerL2 f + hB₂.twoSidedWienerL2 g)
      (gaussianReal 0 (‖f‖₊ ^ 2 + ‖g‖₊ ^ 2)) P := by
  have := hB₁.isProbabilityMeasure
  have hstep (v₁ v₂ : (ℝ × ℝ) →₀ ℝ) :
      HasLaw (hB₁.twoSidedWienerL2 (stepToLp v₁) + hB₂.twoSidedWienerL2 (stepToLp v₂))
        (gaussianReal 0 (‖stepToLp v₁‖₊ ^ 2 + ‖stepToLp v₂‖₊ ^ 2)) P := by
    have hind_s : IndepFun (hB₁.twoSidedWienerL2 (stepToLp v₁))
        (hB₂.twoSidedWienerL2 (stepToLp v₂)) P := by
      rw [hB₁.twoSidedWienerL2_stepToLp, hB₂.twoSidedWienerL2_stepToLp]
      exact indepFun_stepWiener_of_indepFun hB₁ hB₂ hind v₁ v₂
    have hG_add : HasGaussianLaw
        (⇑(hB₁.twoSidedWienerL2 (stepToLp v₁)) + ⇑(hB₂.twoSidedWienerL2 (stepToLp v₂))) P :=
      iIndepFun.hasGaussianLaw_add (hB₁.hasGaussianLaw_twoSidedWienerL2 _)
        (hB₂.hasGaussianLaw_twoSidedWienerL2 _) hind_s
    have hG : HasGaussianLaw
        (hB₁.twoSidedWienerL2 (stepToLp v₁) + hB₂.twoSidedWienerL2 (stepToLp v₂)) P :=
      hG_add.congr (Lp.coeFn_add _ _).symm
    refine ⟨hG.aemeasurable, ?_⟩
    rw [hG.map_eq_gaussianReal]
    have hmean : ∫ ω, (hB₁.twoSidedWienerL2 (stepToLp v₁) +
        hB₂.twoSidedWienerL2 (stepToLp v₂) : Lp ℝ 2 P) ω ∂P = 0 := by
      have hae : (hB₁.twoSidedWienerL2 (stepToLp v₁) +
          hB₂.twoSidedWienerL2 (stepToLp v₂) : Lp ℝ 2 P) =ᵐ[P] fun ω ↦
            hB₁.twoSidedWienerL2 (stepToLp v₁) ω + hB₂.twoSidedWienerL2 (stepToLp v₂) ω := by
        filter_upwards [Lp.coeFn_add (hB₁.twoSidedWienerL2 (stepToLp v₁))
          (hB₂.twoSidedWienerL2 (stepToLp v₂))] with ω hω
        simpa [Pi.add_apply] using hω
      rw [integral_congr_ae hae,
        integral_add ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
        hB₁.integral_twoSidedWienerL2_eq_zero, hB₂.integral_twoSidedWienerL2_eq_zero, add_zero]
    have hvar : Var[hB₁.twoSidedWienerL2 (stepToLp v₁) +
        hB₂.twoSidedWienerL2 (stepToLp v₂); P] = ‖stepToLp v₁‖ ^ 2 + ‖stepToLp v₂‖ ^ 2 := by
      rw [variance_congr (Lp.coeFn_add _ _),
        variance_add (Lp.memLp _) (Lp.memLp _),
        hB₁.variance_twoSidedWienerL2, hB₂.variance_twoSidedWienerL2,
        covariance_twoSidedWienerL2_of_indepFun hB₁ hB₂ hind, mul_zero, add_zero]
    rw [hmean, hvar]
    congr 1
    ext
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_add, NNReal.coe_pow, NNReal.coe_pow,
      coe_nnNorm, coe_nnNorm]
  obtain ⟨u₁, hu₁_mem, hu₁_tend⟩ := mem_closure_iff_seq_limit.mp (denseRange_stepToLp f)
  obtain ⟨u₂, hu₂_mem, hu₂_tend⟩ := mem_closure_iff_seq_limit.mp (denseRange_stepToLp g)
  choose v₁ hv₁ using hu₁_mem
  choose v₂ hv₂ using hu₂_mem
  have hu₁' : Tendsto (fun n ↦ stepToLp (v₁ n)) atTop (𝓝 f) := by simpa only [hv₁] using hu₁_tend
  have hu₂' : Tendsto (fun n ↦ stepToLp (v₂ n)) atTop (𝓝 g) := by simpa only [hv₂] using hu₂_tend
  have hg_tend : Tendsto (fun n ↦ hB₁.twoSidedWienerL2 (stepToLp (v₁ n)) +
      hB₂.twoSidedWienerL2 (stepToLp (v₂ n))) atTop
      (𝓝 (hB₁.twoSidedWienerL2 f + hB₂.twoSidedWienerL2 g)) :=
    ((hB₁.twoSidedWienerL2.continuous.tendsto f).comp hu₁').add
      ((hB₂.twoSidedWienerL2.continuous.tendsto g).comp hu₂')
  have hv_tend : Tendsto (fun n ↦ ((‖stepToLp (v₁ n)‖₊ ^ 2 + ‖stepToLp (v₂ n)‖₊ ^ 2 : ℝ≥0) : ℝ))
      atTop (𝓝 ((‖f‖₊ ^ 2 + ‖g‖₊ ^ 2 : ℝ≥0) : ℝ)) := by
    simpa only [NNReal.coe_add, NNReal.coe_pow, coe_nnNorm, Function.comp_apply] using
      (((continuous_norm.tendsto f).comp hu₁').pow 2).add
        (((continuous_norm.tendsto g).comp hu₂').pow 2)
  exact hasLaw_gaussianReal_of_tendsto_L2 hg_tend (fun n ↦ hstep (v₁ n) (v₂ n)) hv_tend

/-- **Joint finite-dimensional Gaussianity across independent two-sided Brownian motions**: for any
finite index type `ι` and families `f g : ι → Lp ℝ 2 (volume : Measure ℝ)`, the vector
`ω ↦ fun i ↦ (hB₁.twoSidedWienerL2 (f i) ω, hB₂.twoSidedWienerL2 (g i) ω)` has a Gaussian law on
`ι → ℝ × ℝ` under `P`. -/
theorem hasGaussianLaw_twoSidedWienerL2_pair_pi
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {ι : Type*} [Finite ι] (f g : ι → Lp ℝ 2 (volume : Measure ℝ)) :
    HasGaussianLaw
      (fun ω (i : ι) ↦ (hB₁.twoSidedWienerL2 (f i) ω, hB₂.twoSidedWienerL2 (g i) ω)) P := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have := hB₁.isProbabilityMeasure
  have haemeas : AEMeasurable
      (fun ω (i : ι) ↦ (hB₁.twoSidedWienerL2 (f i) ω, hB₂.twoSidedWienerL2 (g i) ω)) P :=
    aemeasurable_pi_iff.mpr fun i ↦
      (Lp.stronglyMeasurable _).aemeasurable.prodMk (Lp.stronglyMeasurable _).aemeasurable
  refine ⟨haemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let α : ι → ℝ := fun i ↦ L (Pi.single i ((1 : ℝ), (0 : ℝ)))
  let β : ι → ℝ := fun i ↦ L (Pi.single i ((0 : ℝ), (1 : ℝ)))
  have hL_eval (z : ι → ℝ × ℝ) : L z = ∑ i : ι, (α i * (z i).1 + β i * (z i).2) := by
    have hdecomp : z = ∑ i : ι, ((z i).1 • (Pi.single i ((1 : ℝ), (0 : ℝ)) : ι → ℝ × ℝ) +
        (z i).2 • (Pi.single i ((0 : ℝ), (1 : ℝ)) : ι → ℝ × ℝ)) := by
      ext i
      · simp [Finset.sum_apply, Pi.single_apply, Prod.fst_sum, apply_ite Prod.fst]
      · simp [Finset.sum_apply, Pi.single_apply, Prod.snd_sum, apply_ite Prod.snd]
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [α, β]
    ring
  let F : Lp ℝ 2 (volume : Measure ℝ) := ∑ i : ι, α i • f i
  let G : Lp ℝ 2 (volume : Measure ℝ) := ∑ i : ι, β i • g i
  refine ⟨0, ‖F‖₊ ^ 2 + ‖G‖₊ ^ 2, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable haemeas]
  have hae : L ∘ (fun ω (i : ι) ↦ (hB₁.twoSidedWienerL2 (f i) ω, hB₂.twoSidedWienerL2 (g i) ω))
      =ᵐ[P] (hB₁.twoSidedWienerL2 F + hB₂.twoSidedWienerL2 G : Lp ℝ 2 P) := by
    have hF : hB₁.twoSidedWienerL2 F = ∑ i : ι, α i • hB₁.twoSidedWienerL2 (f i) := by
      simp [F, map_sum, map_smul]
    have hG : hB₂.twoSidedWienerL2 G = ∑ i : ι, β i • hB₂.twoSidedWienerL2 (g i) := by
      simp [G, map_sum, map_smul]
    rw [hF, hG]
    have hsmul1 : ∀ᶠ ω in ae P, ∀ i ∈ (Finset.univ : Finset ι),
        (α i • hB₁.twoSidedWienerL2 (f i) : Lp ℝ 2 P) ω = α i * hB₁.twoSidedWienerL2 (f i) ω :=
      eventually_all_finset Finset.univ |>.mpr fun i _ ↦ by
        filter_upwards [Lp.coeFn_smul (α i) (hB₁.twoSidedWienerL2 (f i))] with ω hω
        simpa [Pi.smul_apply, smul_eq_mul] using hω
    have hsmul2 : ∀ᶠ ω in ae P, ∀ i ∈ (Finset.univ : Finset ι),
        (β i • hB₂.twoSidedWienerL2 (g i) : Lp ℝ 2 P) ω = β i * hB₂.twoSidedWienerL2 (g i) ω :=
      eventually_all_finset Finset.univ |>.mpr fun i _ ↦ by
        filter_upwards [Lp.coeFn_smul (β i) (hB₂.twoSidedWienerL2 (g i))] with ω hω
        simpa [Pi.smul_apply, smul_eq_mul] using hω
    filter_upwards [
      Lp.coeFn_add (∑ i : ι, α i • hB₁.twoSidedWienerL2 (f i))
        (∑ i : ι, β i • hB₂.twoSidedWienerL2 (g i)),
      Lp.coeFn_finsetSum (s := Finset.univ) (fun i ↦ α i • hB₁.twoSidedWienerL2 (f i)),
      Lp.coeFn_finsetSum (s := Finset.univ) (fun i ↦ β i • hB₂.twoSidedWienerL2 (g i)),
      hsmul1, hsmul2] with ω hadd hsum1 hsum2 hs1 hs2
    simp only [Function.comp_apply, hL_eval]
    rw [hadd, Pi.add_apply, hsum1, hsum2, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_congr rfl hs1, Finset.sum_congr rfl hs2, ← Finset.sum_add_distrib]
  rw [Measure.map_congr hae, (hasLaw_twoSidedWienerL2_add_of_indepFun hB₁ hB₂ hind F G).map_eq]

/-- **Gaussianity of linear-combination Wiener integral processes**: for independent two-sided
Brownian motions `B₁` and `B₂`, any index set `T`, real coefficients `a₁ a₂ : ℝ`, and kernel
families `f₁ f₂ : T → Lp ℝ 2 (volume : Measure ℝ)`, the process
`t ↦ a₁ • hB₁.twoSidedWienerL2 (f₁ t) + a₂ • hB₂.twoSidedWienerL2 (f₂ t)` is a Gaussian process
under `P`. -/
theorem isGaussianProcess_twoSidedWienerL2_comb
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {T : Type*} (a₁ a₂ : ℝ) (f₁ f₂ : T → Lp ℝ 2 (volume : Measure ℝ)) :
    IsGaussianProcess
      (fun t ↦ ⇑(a₁ • hB₁.twoSidedWienerL2 (f₁ t) + a₂ • hB₂.twoSidedWienerL2 (f₂ t))) P := by
  refine ⟨fun I ↦ ?_⟩
  have hpair := hasGaussianLaw_twoSidedWienerL2_pair_pi hB₁ hB₂ hind
    (fun i : I ↦ f₁ i.val) (fun i : I ↦ f₂ i.val)
  let L : (I → ℝ × ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i : I ↦
      (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₂ • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.proj i)
  refine (hpair.map_fun L).congr ?_
  have hae : ∀ᶠ ω in ae P, ∀ i ∈ (Finset.univ : Finset I),
      a₁ * hB₁.twoSidedWienerL2 (f₁ i.val) ω + a₂ * hB₂.twoSidedWienerL2 (f₂ i.val) ω =
        (a₁ • hB₁.twoSidedWienerL2 (f₁ i.val) +
            a₂ • hB₂.twoSidedWienerL2 (f₂ i.val) : Lp ℝ 2 P) ω :=
    eventually_all_finset Finset.univ |>.mpr fun i _ ↦ by
      filter_upwards [Lp.coeFn_add (a₁ • hB₁.twoSidedWienerL2 (f₁ i.val))
          (a₂ • hB₂.twoSidedWienerL2 (f₂ i.val)),
        Lp.coeFn_smul a₁ (hB₁.twoSidedWienerL2 (f₁ i.val)),
        Lp.coeFn_smul a₂ (hB₂.twoSidedWienerL2 (f₂ i.val))] with ω hadd hs1 hs2
      rw [hadd, Pi.add_apply, hs1, hs2]
      simp [Pi.smul_apply, smul_eq_mul]
  filter_upwards [hae] with ω hω
  ext i
  simpa [L, Finset.restrict_def, smul_eq_mul] using hω i (Finset.mem_univ i)

/-- **Independence of two-sided Wiener integrals driven by independent Brownian motions**:
if `B₁` and `B₂` are independent two-sided Brownian motions under `P`, then
`hB₁.twoSidedWienerL2 f` and `hB₂.twoSidedWienerL2 g` are independent under `P`. -/
theorem indepFun_twoSidedWienerL2_of_indepFun
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    IndepFun (hB₁.twoSidedWienerL2 f) (hB₂.twoSidedWienerL2 g) P := by
  have hpi := hasGaussianLaw_twoSidedWienerL2_pair_pi hB₁ hB₂ hind
    (fun _ : Unit ↦ f) (fun _ : Unit ↦ g)
  have hprod : HasGaussianLaw
      (fun ω ↦ (hB₁.twoSidedWienerL2 f ω, hB₂.twoSidedWienerL2 g ω)) P :=
    hpi.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ × ℝ) ())
  exact hprod.indepFun_of_covariance_eq_zero
    (covariance_twoSidedWienerL2_of_indepFun hB₁ hB₂ hind f g)

end GaussianAndIndependence

end IsTwoSidedFBM

/-! ### Concrete examples on canonical two-sided Brownian motion -/

section Examples

/-- On the canonical continuous two-sided Brownian motion (`exists_continuous_isTwoSidedFBM`),
the Wiener integral of `1_{(a, b]}` has variance `b - a` for every `a < b`. -/
theorem exists_twoSidedWienerL2_variance_eq_sub :
    ∃ B : ℝ → (ℝ → ℝ) → ℝ,
      ∃ hB : IsTwoSidedFBM (1 / 2) B
          (gaussianProcessLaw 0 (twoSidedFbmCov (1 / 2))
            (isCovarianceKernel_twoSidedFbmCov (by norm_num) (by norm_num))),
        ∀ a b : ℝ, a < b →
          Var[hB.twoSidedWienerL2
              (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc measure_Ioc_lt_top.ne 1);
            gaussianProcessLaw 0 (twoSidedFbmCov (1 / 2))
              (isCovarianceKernel_twoSidedFbmCov (by norm_num) (by norm_num))] = b - a := by
  obtain ⟨B, hB, -⟩ :=
    exists_continuous_isTwoSidedFBM (H := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨B, hB, fun a b hab ↦ ?_⟩
  rw [hB.variance_twoSidedWienerL2, ← real_inner_self_eq_norm_sq,
    L2.inner_indicatorConstLp_indicatorConstLp (hμs := measure_Ioc_lt_top.ne)
      (hμt := measure_Ioc_lt_top.ne) measurableSet_Ioc measurableSet_Ioc,
    inter_self, Real.volume_real_Ioc_of_le hab.le]
  simp

/-- On the canonical continuous two-sided Brownian motion, the Wiener integrals of the disjoint
indicators `1_{(0, 1]}` and `1_{(-1, 0]}` are independent, whereas those of the overlapping
indicators `1_{(0, 2]}` and `1_{(1, 3]}` are not independent. -/
theorem exists_twoSidedWienerL2_indep_and_not_indep :
    ∃ B : ℝ → (ℝ → ℝ) → ℝ,
      ∃ hB : IsTwoSidedFBM (1 / 2) B
          (gaussianProcessLaw 0 (twoSidedFbmCov (1 / 2))
            (isCovarianceKernel_twoSidedFbmCov (by norm_num) (by norm_num))),
        IndepFun
            (hB.twoSidedWienerL2
              (indicatorConstLp 2 (s := Ioc 0 1) measurableSet_Ioc measure_Ioc_lt_top.ne 1))
            (hB.twoSidedWienerL2
              (indicatorConstLp 2 (s := Ioc (-1) 0) measurableSet_Ioc measure_Ioc_lt_top.ne 1))
            (gaussianProcessLaw 0 (twoSidedFbmCov (1 / 2))
              (isCovarianceKernel_twoSidedFbmCov (by norm_num) (by norm_num))) ∧
          ¬ IndepFun
              (hB.twoSidedWienerL2
                (indicatorConstLp 2 (s := Ioc 0 2) measurableSet_Ioc measure_Ioc_lt_top.ne 1))
              (hB.twoSidedWienerL2
                (indicatorConstLp 2 (s := Ioc 1 3) measurableSet_Ioc measure_Ioc_lt_top.ne 1))
              (gaussianProcessLaw 0 (twoSidedFbmCov (1 / 2))
                (isCovarianceKernel_twoSidedFbmCov (by norm_num) (by norm_num))) := by
  obtain ⟨B, hB, -⟩ :=
    exists_continuous_isTwoSidedFBM (H := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨B, hB, ?_, ?_⟩
  · rw [hB.indepFun_twoSidedWienerL2_iff,
      L2.inner_indicatorConstLp_indicatorConstLp (hμs := measure_Ioc_lt_top.ne)
        (hμt := measure_Ioc_lt_top.ne) measurableSet_Ioc measurableSet_Ioc,
      Ioc_inter_Ioc]
    norm_num [Real.volume_real_Ioc]
  · rw [hB.indepFun_twoSidedWienerL2_iff,
      L2.inner_indicatorConstLp_indicatorConstLp (hμs := measure_Ioc_lt_top.ne)
        (hμt := measure_Ioc_lt_top.ne) measurableSet_Ioc measurableSet_Ioc,
      Ioc_inter_Ioc]
    norm_num [Real.volume_real_Ioc]

end Examples

end ProbabilityTheory
