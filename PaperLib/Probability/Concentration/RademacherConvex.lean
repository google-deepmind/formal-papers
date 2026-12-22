module

public import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
public import PaperLib.Probability.Decision.OnlineRegret.MinimaxLowerBound
public import PaperLib.Probability.LogSobolev.Entropy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Probability.Concentration.EntropyMethod
import PaperLib.Probability.Concentration.VectorBernstein
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EntropyMethod.Herbst

/-!
# Rademacher Euclidean-Norm Concentration and Without-Replacement Vector Bernstein

This module develops two reusable concentration tools on top of functional entropy tensorization
(`TauCeti.MeasureTheory.Integral.Entropy.Pi`), Herbst's sub-Gaussian argument
(`TauCeti.Probability.Concentration.EntropyMethod.Herbst`), the one-coordinate modified log-Sobolev
inequality (`PaperLib.Probability.Concentration.EntropyMethod`), Pinelis–Gross vector Bernstein
bounds (`PaperLib.Probability.Concentration.VectorBernstein`), and Hoeffding's finite-population
convex comparison (`PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison`):

1. **Rademacher Euclidean-norm concentration**: for any finite index type `ι`, real inner product
   space `E`, and bounded linear operator `T : EuclideanSpace ℝ ι →L[ℝ] E` with `‖T‖ ≤ L`, the
   norm `‖T (rademacherVec x)‖` under the uniform product Rademacher measure
   `rademacherPiMeasure ι` satisfies the deterministic positive-increment bound
   `∑ i, (max (‖T (rademacherVec x)‖ - ‖T (rademacherVec (update x i (!x i)))‖) 0) ^ 2`
   `≤ 4 * ‖T‖ ^ 2`,
   the quadratic entropy bound with variance factor `4 * ‖T‖ ^ 2`, exact second moment
   `∫ ‖T (rademacherVec x)‖ ^ 2 = ∑ i, ‖T (EuclideanSpace.single i 1)‖ ^ 2`, and sharp Gaussian tail
   bounds with exact constant `exp (-t ^ 2 / 8)` around both the mean and the `L²` norm.
2. **Without-replacement Pinelis–Gross vector Bernstein inequality**: combining Hoeffding's convex
   comparison on `v ↦ exp (lam * ‖v‖)` with the independent Pinelis–Gross MGF and `L²` bounds yields
   dimension-free Hilbert-space tail concentration `exp (-τ ^ 2 / (4 * σ ^ 2))` for uniform
   without-replacement sample sums and scaled sample-mean deviations.
3. **Non-vacuity witnesses**: concrete `[Nontrivial]` witnesses on `Fin 2` and
   `EuclideanSpace ℝ (Fin 2)` for both Rademacher norm concentration and without-replacement vector
   Bernstein.

## Main declarations

- Rademacher vectors, product measure, and Euclidean-norm concentration:
  `ProbabilityTheory.rademacherVec`, `ProbabilityTheory.rademacherVec_def`,
  `ProbabilityTheory.rademacherVec_apply`, `ProbabilityTheory.rademacherVec_eq_sum`,
  `ProbabilityTheory.rademacherVec_update_not`,
  `ProbabilityTheory.rademacherPiMeasure`, `ProbabilityTheory.rademacherPiMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureRademacherPiMeasure`,
  `ProbabilityTheory.sum_sq_posPart_norm_rademacherVec_le`,
  `ProbabilityTheory.entropy_exp_mul_norm_rademacherVec_le`,
  `ProbabilityTheory.measureReal_norm_rademacherVec_sub_integral_ge_le`,
  `ProbabilityTheory.measureReal_norm_rademacherVec_sub_integral_gt_le`,
  `ProbabilityTheory.integral_norm_rademacherVec_sq_eq`,
  `ProbabilityTheory.integral_norm_rademacherVec_le_sqrt`,
  `ProbabilityTheory.measureReal_norm_rademacherVec_ge_sqrt_add_le`,
  `ProbabilityTheory.measureReal_norm_rademacherVec_gt_sqrt_add_le`.
- Without-replacement Pinelis–Gross vector Bernstein:
  `ProbabilityTheory.IsUniformFintype.measureReal_norm_sum_withoutReplacement_ge_le`,
  `ProbabilityTheory.IsUniformFintype.measureReal_norm_scaled_sum_sub_sum_ge_le`.
- Non-vacuity witnesses:
  `ProbabilityTheory.exists_nontrivial_rademacherNorm_witness`,
  `ProbabilityTheory.exists_nontrivial_withoutReplacement_vectorBernstein_witness`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Rademacher Euclidean-norm concentration -/

section RademacherNorm

/-- The Rademacher sign vector in `EuclideanSpace ℝ ι` associated with a Boolean tuple
`x : ι → Bool`, whose `i`-th coordinate is `rademacherSign (x i) ∈ {-1, 1}`. -/
def rademacherVec {ι : Type*} (x : ι → Bool) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ rademacherSign (x i))

/-- Definitional unfolding of `ProbabilityTheory.rademacherVec`. -/
lemma rademacherVec_def {ι : Type*} (x : ι → Bool) :
    rademacherVec x = WithLp.toLp 2 (fun i ↦ rademacherSign (x i)) := by rfl

/-- Coordinate evaluation of `ProbabilityTheory.rademacherVec`. -/
@[simp, grind =]
lemma rademacherVec_apply {ι : Type*} (x : ι → Bool) (i : ι) :
    rademacherVec x i = rademacherSign (x i) := by rfl

/-- Basis expansion of `ProbabilityTheory.rademacherVec` over the standard orthonormal basis of
`EuclideanSpace ℝ ι`. -/
lemma rademacherVec_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Bool) :
    rademacherVec x = ∑ i : ι, rademacherSign (x i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

/-- Flipping coordinate `i` of a Boolean tuple shifts `rademacherVec` by
`-(2 * rademacherSign (x i)) • EuclideanSpace.single i 1`. -/
lemma rademacherVec_update_not {ι : Type*} [DecidableEq ι] (x : ι → Bool) (i : ι) :
    rademacherVec (Function.update x i (!x i)) =
      rademacherVec x - (2 * rademacherSign (x i)) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp
    ring
  · simp [hji]

/-- The uniform product Rademacher probability measure on `ι → Bool`, defined as the finite product
of `MeasureTheory.Measure.fairCoinBool`. -/
noncomputable def rademacherPiMeasure (ι : Type*) [Fintype ι] : Measure (ι → Bool) :=
  Measure.pi (fun _ : ι ↦ Measure.fairCoinBool)

/-- Definitional unfolding of `ProbabilityTheory.rademacherPiMeasure`. -/
lemma rademacherPiMeasure_def (ι : Type*) [Fintype ι] :
    rademacherPiMeasure ι = Measure.pi (fun _ : ι ↦ Measure.fairCoinBool) := by rfl

/-- `ProbabilityTheory.rademacherPiMeasure ι` is a probability measure on `ι → Bool`. -/
instance instIsProbabilityMeasureRademacherPiMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (rademacherPiMeasure ι) := by
  rw [rademacherPiMeasure_def]
  infer_instance

private lemma integral_fairCoinBool (f : Bool → ℝ) :
    ∫ b, f b ∂Measure.fairCoinBool = (f true + f false) / 2 := by
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.fairCoinBool_def, measureReal_def]
  ring

private lemma integral_fairCoinBool_sq_posPart_sub (f : Bool → ℝ) (b : Bool) :
    ∫ b', (max (f b - f b') 0) ^ 2 ∂Measure.fairCoinBool =
      (max (f b - f (!b)) 0) ^ 2 / 2 := by
  rw [integral_fairCoinBool]
  cases b <;> simp

private lemma integral_rademacherSign_fairCoinBool :
    ∫ b, rademacherSign b ∂Measure.fairCoinBool = 0 := by
  rw [integral_fairCoinBool]
  norm_num

private lemma integral_rademacherSign_mul_eq_zero {ι : Type*} [Fintype ι] {i j : ι} (hij : i ≠ j) :
    ∫ x, rademacherSign (x i) * rademacherSign (x j) ∂rademacherPiMeasure ι = 0 := by
  classical
  let P : Measure (ι → Bool) := rademacherPiMeasure ι
  have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : ι ↦ Measure.fairCoinBool) i
  have h1 : ∫ x, rademacherSign (x i) * rademacherSign (x j) ∂P =
      ∫ p : (ι → Bool) × Bool,
        rademacherSign (Function.update p.1 i p.2 i) *
          rademacherSign (Function.update p.1 i p.2 j) ∂(P.prod Measure.fairCoinBool) := by
    have hmap := integral_map (μ := P.prod Measure.fairCoinBool)
      (φ := fun p : (ι → Bool) × Bool ↦ Function.update p.1 i p.2)
      (f := fun x : ι → Bool ↦ rademacherSign (x i) * rademacherSign (x j))
      (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable
    rw [show P = Measure.pi (fun _ : ι ↦ Measure.fairCoinBool) from rfl, hmp.map_eq] at hmap
    exact hmap
  rw [show rademacherPiMeasure ι = P from rfl, h1, integral_prod _ Integrable.of_finite]
  simp_rw [Function.update_self, Function.update_of_ne hij.symm, integral_mul_const,
    integral_rademacherSign_fairCoinBool, zero_mul, integral_zero]

/-- **Deterministic positive-increment gradient bound for Rademacher norms**: for any finite index
type `ι`, real inner product space `E`, and bounded linear operator
`T : EuclideanSpace ℝ ι →L[ℝ] E`, every sign configuration `x : ι → Bool` satisfies
`∑ i, (max (‖T (rademacherVec x)‖ - ‖T (rademacherVec (update x i (!x i)))‖) 0) ^ 2 ≤ 4 * ‖T‖ ^ 2`.
-/
theorem sum_sq_posPart_norm_rademacherVec_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : EuclideanSpace ℝ ι →L[ℝ] E) (x : ι → Bool) :
    ∑ i : ι, (max (‖T (rademacherVec x)‖ -
        ‖T (rademacherVec (Function.update x i (!x i)))‖) 0) ^ 2 ≤
      4 * ‖T‖ ^ 2 := by
  by_cases hTx : T (rademacherVec x) = 0
  · have hzero : ∀ i : ι,
        (max (‖T (rademacherVec x)‖ -
          ‖T (rademacherVec (Function.update x i (!x i)))‖) 0) ^ 2 = 0 := fun i ↦ by
      rw [hTx, norm_zero, zero_sub, max_eq_right (neg_nonpos.mpr (norm_nonneg _)),
        zero_pow two_ne_zero]
    simp_rw [hzero, Finset.sum_const_zero]
    positivity
  · have hnorm_pos : 0 < ‖T (rademacherVec x)‖ := norm_pos_iff.mpr hTx
    set u : E := ‖T (rademacherVec x)‖⁻¹ • T (rademacherVec x)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hu_inner : ⟪u, T (rademacherVec x)⟫ = ‖T (rademacherVec x)‖ := by
      rw [inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
      field_simp [hnorm_pos.ne']
    set c : ι → ℝ := fun i ↦ ⟪u, T (EuclideanSpace.single i (1 : ℝ))⟫
    have hterm : ∀ i : ι,
        (max (‖T (rademacherVec x)‖ -
          ‖T (rademacherVec (Function.update x i (!x i)))‖) 0) ^ 2 ≤ 4 * c i ^ 2 := fun i ↦ by
      have hcs : ⟪u, T (rademacherVec (Function.update x i (!x i)))⟫ ≤
          ‖T (rademacherVec (Function.update x i (!x i)))‖ := by
        simpa [hu_norm] using real_inner_le_norm u (T (rademacherVec (Function.update x i (!x i))))
      have hdiff : ‖T (rademacherVec x)‖ - ‖T (rademacherVec (Function.update x i (!x i)))‖ ≤
          2 * rademacherSign (x i) * c i := by
        calc
          ‖T (rademacherVec x)‖ - ‖T (rademacherVec (Function.update x i (!x i)))‖
              ≤ ⟪u, T (rademacherVec x)⟫ -
                ⟪u, T (rademacherVec (Function.update x i (!x i)))⟫ := by linarith
          _ = ⟪u, T (rademacherVec x - rademacherVec (Function.update x i (!x i)))⟫ := by
                rw [← inner_sub_right, ← map_sub]
          _ = ⟪u, T ((2 * rademacherSign (x i)) • EuclideanSpace.single i (1 : ℝ))⟫ := by
                rw [rademacherVec_update_not, sub_sub_cancel]
          _ = 2 * rademacherSign (x i) * c i := by
                rw [map_smul, inner_smul_right]
      have hmax_le : max (‖T (rademacherVec x)‖ -
          ‖T (rademacherVec (Function.update x i (!x i)))‖) 0 ≤ |2 * rademacherSign (x i) * c i| :=
        max_le (hdiff.trans (le_abs_self _)) (abs_nonneg _)
      calc
        (max (‖T (rademacherVec x)‖ -
            ‖T (rademacherVec (Function.update x i (!x i)))‖) 0) ^ 2
            ≤ |2 * rademacherSign (x i) * c i| ^ 2 :=
              pow_le_pow_left₀ (le_max_right _ _) hmax_le 2
        _ = (2 * rademacherSign (x i) * c i) ^ 2 := sq_abs _
        _ = 4 * rademacherSign (x i) ^ 2 * c i ^ 2 := by ring
        _ = 4 * c i ^ 2 := by rw [rademacherSign_sq, mul_one]
    set w : EuclideanSpace ℝ ι := WithLp.toLp 2 c
    have hw_sq : ‖w‖ ^ 2 = ∑ i : ι, c i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [w, Real.norm_eq_abs, sq_abs]
    have hw_sum : w = ∑ i : ι, c i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [w, Pi.single_apply]
    have hw_inner : ⟪u, T w⟫ = ‖w‖ ^ 2 := by
      rw [hw_sq]
      conv_lhs => rw [hw_sum]
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, inner_smul_right]; dsimp [c]; ring
    have hw_le : ‖w‖ ^ 2 ≤ ‖T‖ * ‖w‖ := by
      rw [← hw_inner]
      calc
        ⟪u, T w⟫ ≤ ‖u‖ * ‖T w‖ := real_inner_le_norm u (T w)
        _ = ‖T w‖ := by rw [hu_norm, one_mul]
        _ ≤ ‖T‖ * ‖w‖ := T.le_opNorm w
    have hsum_c : ∑ i : ι, c i ^ 2 ≤ ‖T‖ ^ 2 := by
      rw [← hw_sq]
      rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
      · rw [← hw0]; simp
      · have hw_le_T : ‖w‖ ≤ ‖T‖ := le_of_mul_le_mul_right (by simpa [sq] using hw_le) hw_pos
        exact pow_le_pow_left₀ (norm_nonneg w) hw_le_T 2
    calc
      ∑ i : ι, (max (‖T (rademacherVec x)‖ -
          ‖T (rademacherVec (Function.update x i (!x i)))‖) 0) ^ 2
          ≤ ∑ i : ι, 4 * c i ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 4 * ∑ i : ι, c i ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 4 * ‖T‖ ^ 2 := mul_le_mul_of_nonneg_left hsum_c (by norm_num)

/-- **Quadratic exponential entropy inequality for Rademacher norms**: for any finite index type
`ι`, real inner product space `E`, bounded linear operator `T : EuclideanSpace ℝ ι →L[ℝ] E`, and
`lam ≥ 0`, `(rademacherPiMeasure ι).entropy (fun x ↦ exp (lam * ‖T (rademacherVec x)‖))` is at most
`2 * ‖T‖ ^ 2 * lam ^ 2 * ∫ x, exp (lam * ‖T (rademacherVec x)‖)`. -/
theorem entropy_exp_mul_norm_rademacherVec_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : EuclideanSpace ℝ ι →L[ℝ] E) {lam : ℝ} (hlam : 0 ≤ lam) :
    (rademacherPiMeasure ι).entropy (fun x ↦ Real.exp (lam * ‖T (rademacherVec x)‖)) ≤
      2 * ‖T‖ ^ 2 * lam ^ 2 *
        ∫ x, Real.exp (lam * ‖T (rademacherVec x)‖) ∂rademacherPiMeasure ι := by
  classical
  set P : Measure (ι → Bool) := rademacherPiMeasure ι
  set Z : (ι → Bool) → ℝ := fun x ↦ ‖T (rademacherVec x)‖
  have hZ_bdd : ∀ x, |Z x| ≤ ‖T‖ * Real.sqrt (Fintype.card ι : ℝ) := fun x ↦ by
    rw [abs_of_nonneg (norm_nonneg _)]
    have hr_norm : ‖rademacherVec x‖ = Real.sqrt (Fintype.card ι : ℝ) := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs]
    exact (T.le_opNorm _).trans_eq (by rw [hr_norm])
  have hslice : ∀ i : ι,
      ∫ x, TauCeti.entropyAlong (fun _ : ι ↦ Measure.fairCoinBool)
          (fun x ↦ Real.exp (lam * Z x)) i x ∂P ≤
        lam ^ 2 * ∫ x, Real.exp (lam * Z x) *
          ((max (Z x - Z (Function.update x i (!x i))) 0) ^ 2 / 2) ∂P := fun i ↦ by
    let hfn : (ι → Bool) → ℝ := fun x ↦
      Real.exp (lam * Z x) *
        (∫ y', (max (Z x - Z (Function.update x i y')) 0) ^ 2 ∂Measure.fairCoinBool)
    let H : (ι → Bool) × Bool → ℝ := fun p ↦ hfn (Function.update p.1 i p.2)
    have hpt : ∀ x,
        TauCeti.entropyAlong (fun _ : ι ↦ Measure.fairCoinBool)
          (fun x ↦ Real.exp (lam * Z x)) i x ≤
          lam ^ 2 * ∫ y, H (x, y) ∂Measure.fairCoinBool := fun x ↦ by
      rw [TauCeti.entropyAlong_def]
      simpa only [H, hfn, Function.update_idem] using
        PaperLib.ProbabilityTheory.entropy_exp_le_sq_posPart_sub (μ := Measure.fairCoinBool)
          (Z := fun y ↦ Z (Function.update x i y))
          (M := ‖T‖ * Real.sqrt (Fintype.card ι : ℝ))
          (measurable_of_finite _) (fun y ↦ hZ_bdd _) hlam
    have hrhs_eq : ∫ x, (∫ y, H (x, y) ∂Measure.fairCoinBool) ∂P = ∫ x, hfn x ∂P :=
      TauCeti.integral_integral_update_pi (fun _ : ι ↦ Measure.fairCoinBool) i (h := hfn)
        Integrable.of_finite
    have hfn_eq : ∀ x, hfn x =
        Real.exp (lam * Z x) * ((max (Z x - Z (Function.update x i (!x i))) 0) ^ 2 / 2) :=
      fun x ↦ by
        dsimp only [hfn]
        congr 1
        simpa only [Function.update_eq_self] using
          integral_fairCoinBool_sq_posPart_sub (fun y ↦ Z (Function.update x i y)) (x i)
    calc
      ∫ x, TauCeti.entropyAlong (fun _ : ι ↦ Measure.fairCoinBool)
          (fun x ↦ Real.exp (lam * Z x)) i x ∂P
          ≤ ∫ x, lam ^ 2 * (∫ y, H (x, y) ∂Measure.fairCoinBool) ∂P :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = lam ^ 2 * ∫ x, hfn x ∂P := by rw [integral_const_mul, hrhs_eq]
      _ = lam ^ 2 * ∫ x, Real.exp (lam * Z x) *
            ((max (Z x - Z (Function.update x i (!x i))) 0) ^ 2 / 2) ∂P := by simp_rw [hfn_eq]
  calc
    P.entropy (fun x ↦ Real.exp (lam * Z x))
        ≤ ∑ i : ι, ∫ x, TauCeti.entropyAlong (fun _ : ι ↦ Measure.fairCoinBool)
            (fun x ↦ Real.exp (lam * Z x)) i x ∂P :=
          TauCeti.entropy_pi_le_sum_integral (fun _ : ι ↦ Measure.fairCoinBool)
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
            (measurable_of_finite _).aestronglyMeasurable Integrable.of_finite
    _ ≤ ∑ i : ι, lam ^ 2 * ∫ x, Real.exp (lam * Z x) *
          ((max (Z x - Z (Function.update x i (!x i))) 0) ^ 2 / 2) ∂P :=
          Finset.sum_le_sum fun i _ ↦ hslice i
    _ = lam ^ 2 * ∫ x, ∑ i : ι, Real.exp (lam * Z x) *
          ((max (Z x - Z (Function.update x i (!x i))) 0) ^ 2 / 2) ∂P := by
          rw [← Finset.mul_sum, ← integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    _ ≤ lam ^ 2 * ∫ x, Real.exp (lam * Z x) * (2 * ‖T‖ ^ 2) ∂P := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ ?_) (sq_nonneg _)
          rw [← Finset.mul_sum, ← Finset.sum_div]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          have hgrad := sum_sq_posPart_norm_rademacherVec_le T x
          linarith
    _ = 2 * ‖T‖ ^ 2 * lam ^ 2 * ∫ x, Real.exp (lam * Z x) ∂P := by
          rw [integral_mul_const]; ring

/-- **Rademacher Euclidean-norm concentration around the mean (non-strict threshold)**: for any
finite index type `ι`, real inner product space `E`, `T : EuclideanSpace ℝ ι →L[ℝ] E`, `0 < L`
with `‖T‖ ≤ L`, and `0 ≤ t`,
`(rademacherPiMeasure ι).real {x | t * L ≤ ‖T (rademacherVec x)‖ - ∫ y, ‖T (rademacherVec y)‖}`
is at most `exp (-t ^ 2 / 8)`. -/
theorem measureReal_norm_rademacherVec_sub_integral_ge_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : EuclideanSpace ℝ ι →L[ℝ] E) {L t : ℝ} (hL : 0 < L) (hT : ‖T‖ ≤ L) (ht : 0 ≤ t) :
    (rademacherPiMeasure ι).real
        {x | t * L ≤ ‖T (rademacherVec x)‖ -
          ∫ y, ‖T (rademacherVec y)‖ ∂rademacherPiMeasure ι} ≤
      Real.exp (-(t ^ 2) / 8) := by
  let v : ℝ≥0 := ⟨4 * L ^ 2, by positivity⟩
  have hsg : TauCeti.HasSubgammaMGF
      (fun x ↦ ‖T (rademacherVec x)‖ - ∫ y, ‖T (rademacherVec y)‖ ∂rademacherPiMeasure ι)
      v 0 (rademacherPiMeasure ι) :=
    TauCeti.hasSubgammaMGF_zero_of_entropy_le Integrable.of_finite
      (fun _ _ ↦ Integrable.of_finite) fun lam hlam ↦ by
        refine (entropy_exp_mul_norm_rademacherVec_le T hlam.le).trans ?_
        have hint_nn : 0 ≤ ∫ x, Real.exp (lam * ‖T (rademacherVec x)‖) ∂rademacherPiMeasure ι :=
          integral_nonneg fun _ ↦ Real.exp_nonneg _
        have hsq : ‖T‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg T) hT 2
        have hcoeff : 2 * ‖T‖ ^ 2 * lam ^ 2 ≤ lam ^ 2 * (v : ℝ) / 2 := by
          change 2 * ‖T‖ ^ 2 * lam ^ 2 ≤ lam ^ 2 * (4 * L ^ 2) / 2
          nlinarith [sq_nonneg lam]
        exact mul_le_mul_of_nonneg_right hcoeff hint_nn
  refine (hsg.measureReal_ge_le (mul_nonneg ht hL.le)).trans_eq ?_
  congr 1
  change -((t * L) ^ 2 / (2 * (4 * L ^ 2 + 0 * (t * L)))) = -(t ^ 2) / 8
  field_simp [hL.ne']
  ring

/-- **Rademacher Euclidean-norm concentration around the mean (strict threshold)**: holds for all
`0 ≤ L` (including the degenerate case `L = 0`), `‖T‖ ≤ L`, and `0 ≤ t`, with exact constant
`exp (-t ^ 2 / 8)`. -/
theorem measureReal_norm_rademacherVec_sub_integral_gt_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : EuclideanSpace ℝ ι →L[ℝ] E) {L t : ℝ} (hL : 0 ≤ L) (hT : ‖T‖ ≤ L) (ht : 0 ≤ t) :
    (rademacherPiMeasure ι).real
        {x | t * L < ‖T (rademacherVec x)‖ -
          ∫ y, ‖T (rademacherVec y)‖ ∂rademacherPiMeasure ι} ≤
      Real.exp (-(t ^ 2) / 8) := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · have hT0 : T = 0 := norm_le_zero_iff.mp hT
    have hempty : {x : ι → Bool | t * 0 < ‖T (rademacherVec x)‖ -
        ∫ y, ‖T (rademacherVec y)‖ ∂rademacherPiMeasure ι} = ∅ := by
      ext x; simp [hT0]
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  · exact (measureReal_mono fun _ h ↦ by
      simp only [Set.mem_ofPred_eq] at h ⊢; exact le_of_lt h).trans
      (measureReal_norm_rademacherVec_sub_integral_ge_le T hL_pos hT ht)

/-- **Exact second moment of `‖T (rademacherVec x)‖`**: by Rademacher orthogonality in a real
inner product space,
`∫ x, ‖T (rademacherVec x)‖ ^ 2 ∂rademacherPiMeasure ι = ∑ i, ‖T (EuclideanSpace.single i 1)‖ ^ 2`.
-/
theorem integral_norm_rademacherVec_sq_eq {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : EuclideanSpace ℝ ι →L[ℝ] E) :
    ∫ x, ‖T (rademacherVec x)‖ ^ 2 ∂rademacherPiMeasure ι =
      ∑ i : ι, ‖T (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := by
  have hexpand : ∀ x : ι → Bool,
      ‖T (rademacherVec x)‖ ^ 2 =
        ∑ i : ι, ∑ j : ι, (rademacherSign (x i) * rademacherSign (x j)) *
          ⟪T (EuclideanSpace.single i (1 : ℝ)), T (EuclideanSpace.single j (1 : ℝ))⟫ := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, rademacherVec_eq_sum, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
    Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [integral_mul_const, integral_rademacherSign_mul_eq_zero hji.symm, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  have hsq : ∀ x : ι → Bool, rademacherSign (x i) * rademacherSign (x i) = 1 := fun x ↦ by
    simpa [sq] using rademacherSign_sq (x i)
  simp_rw [hsq, one_mul, real_inner_self_eq_norm_sq]
  simp

/-- **Cauchy–Schwarz upper bound on the expected Rademacher norm**:
`∫ x, ‖T (rademacherVec x)‖ ∂rademacherPiMeasure ι ≤ √(∑ i, ‖T (EuclideanSpace.single i 1)‖ ^ 2)`.
-/
theorem integral_norm_rademacherVec_le_sqrt {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : EuclideanSpace ℝ ι →L[ℝ] E) :
    ∫ x, ‖T (rademacherVec x)‖ ∂rademacherPiMeasure ι ≤
      Real.sqrt (∑ i : ι, ‖T (EuclideanSpace.single i (1 : ℝ))‖ ^ 2) := by
  set P : Measure (ι → Bool) := rademacherPiMeasure ι
  set m : ℝ := ∫ x, ‖T (rademacherVec x)‖ ∂P
  have h0 : 0 ≤ ∫ x, (‖T (rademacherVec x)‖ - m) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hvar : ∫ x, (‖T (rademacherVec x)‖ - m) ^ 2 ∂P =
      (∫ x, ‖T (rademacherVec x)‖ ^ 2 ∂P) - m ^ 2 := by
    simp_rw [show ∀ x : ι → Bool, (‖T (rademacherVec x)‖ - m) ^ 2 =
      ‖T (rademacherVec x)‖ ^ 2 - (2 * m * ‖T (rademacherVec x)‖ - m ^ 2) from fun _ ↦ by ring]
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
    dsimp [m]; ring
  rw [← integral_norm_rademacherVec_sq_eq T]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- **Rademacher Euclidean-norm concentration above the `L²` scale (non-strict threshold)**: for
`0 < L`, `‖T‖ ≤ L`, and `0 ≤ t`,
`(rademacherPiMeasure ι).real {x | √(∑ i, ‖T (e i)‖ ^ 2) + t * L ≤ ‖T (rademacherVec x)‖}`
is at most `exp (-t ^ 2 / 8)`. -/
theorem measureReal_norm_rademacherVec_ge_sqrt_add_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : EuclideanSpace ℝ ι →L[ℝ] E) {L t : ℝ} (hL : 0 < L) (hT : ‖T‖ ≤ L) (ht : 0 ≤ t) :
    (rademacherPiMeasure ι).real
        {x | Real.sqrt (∑ i : ι, ‖T (EuclideanSpace.single i (1 : ℝ))‖ ^ 2) + t * L ≤
          ‖T (rademacherVec x)‖} ≤
      Real.exp (-(t ^ 2) / 8) := by
  have hm := integral_norm_rademacherVec_le_sqrt T
  exact (measureReal_mono fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢; linarith).trans
    (measureReal_norm_rademacherVec_sub_integral_ge_le T hL hT ht)

/-- **Rademacher Euclidean-norm concentration above the `L²` scale (strict threshold)**: for all
`0 ≤ L`, `‖T‖ ≤ L`, and `0 ≤ t`,
`(rademacherPiMeasure ι).real {x | √(∑ i, ‖T (e i)‖ ^ 2) + t * L < ‖T (rademacherVec x)‖}`
is at most `exp (-t ^ 2 / 8)`. -/
theorem measureReal_norm_rademacherVec_gt_sqrt_add_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : EuclideanSpace ℝ ι →L[ℝ] E) {L t : ℝ} (hL : 0 ≤ L) (hT : ‖T‖ ≤ L) (ht : 0 ≤ t) :
    (rademacherPiMeasure ι).real
        {x | Real.sqrt (∑ i : ι, ‖T (EuclideanSpace.single i (1 : ℝ))‖ ^ 2) + t * L <
          ‖T (rademacherVec x)‖} ≤
      Real.exp (-(t ^ 2) / 8) := by
  have hm := integral_norm_rademacherVec_le_sqrt T
  exact (measureReal_mono fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢; linarith).trans
    (measureReal_norm_rademacherVec_sub_integral_gt_le T hL hT ht)

end RademacherNorm

/-! ### 2. Without-replacement Pinelis–Gross vector Bernstein inequality -/

section WithoutReplacementVectorBernstein

private lemma convexOn_exp_mul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (fun v : E ↦ Real.exp (lam * ‖v‖)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : lam * ‖a • x + b • y‖ ≤ a * (lam * ‖x‖) + b * (lam * ‖y‖) := by
    have hnorm := convexOn_univ_norm.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hnorm
    nlinarith
  have h2 := convexOn_exp.2 (mem_univ (lam * ‖x‖)) (mem_univ (lam * ‖y‖)) ha hb hab
  simp only [smul_eq_mul] at h2 ⊢
  exact (Real.exp_monotone h1).trans h2

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Without-replacement Pinelis–Gross vector Bernstein inequality**: for a uniform random
permutation `π : Ω → Equiv.Perm (Fin N)` and a zero-sum population `b : Fin N → E` in a separable
real Hilbert space with `‖b i‖ ≤ M` and `(k / N) * ∑ i, ‖b i‖ ^ 2 ≤ σ ^ 2` (`1 ≤ k ≤ N`, `0 < σ`),
every `0 ≤ τ` with `M * τ ≤ σ ^ 2` satisfies
`P.real {ω | σ + τ ≤ ‖∑ r : Fin k, b (π ω (Fin.castLE hkN r))‖} ≤ exp (-τ ^ 2 / (4 * σ ^ 2))`. -/
theorem IsUniformFintype.measureReal_norm_sum_withoutReplacement_ge_le
    {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) {π : Ω → Equiv.Perm (Fin N)}
    (hπ : IsUniformFintype π P) {b : Fin N → E} {M σ τ : ℝ}
    (hb_sum : ∑ i : Fin N, b i = 0) (hb_norm : ∀ i : Fin N, ‖b i‖ ≤ M)
    (hb_var : (k : ℝ) / (N : ℝ) * ∑ i : Fin N, ‖b i‖ ^ 2 ≤ σ ^ 2)
    (hσ : 0 < σ) (hτ : 0 ≤ τ) (hMτ : M * τ ≤ σ ^ 2) :
    P.real {ω | σ + τ ≤ ‖∑ r : Fin k, b (π ω (Fin.castLE hkN r))‖} ≤
      Real.exp (-(τ ^ 2) / (4 * σ ^ 2)) := by
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hkN
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  have : IsProbabilityMeasure P := hπ.isProbabilityMeasure
  let μ₀ : Measure (Fin N) := (N : ℝ≥0∞)⁻¹ • Measure.count
  have hμ₀_unif : IsUniformFintype (id : Fin N → Fin N) μ₀ :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ₀]⟩
  have : IsProbabilityMeasure μ₀ := hμ₀_unif.isProbabilityMeasure
  let P' : Measure (Fin k → Fin N) := Measure.pi fun _ : Fin k ↦ μ₀
  let idx : Fin k → (Fin k → Fin N) → Fin N := fun r ω' ↦ ω' r
  have hidx_ind : iIndepFun idx P' :=
    iIndepFun_pi (μ := fun _ : Fin k ↦ μ₀) (X := fun _ a ↦ a)
      (fun _ ↦ measurable_id.aemeasurable)
  have hidx_unif : ∀ r : Fin k, IsUniformFintype (idx r) P' := fun r ↦ by
    have hmp : MeasurePreserving (idx r) P' μ₀ := measurePreserving_eval (fun _ : Fin k ↦ μ₀) r
    refine isUniformFintype_iff.mpr ⟨fun a ↦ hmp.measurable (measurableSet_singleton a), fun a ↦ ?_⟩
    rw [hmp.measure_preimage (measurableSet_singleton a).nullMeasurableSet]
    simpa using hμ₀_unif.measure_preimage_singleton a
  let X : Fin k → (Fin k → Fin N) → E := fun r ω' ↦ b (ω' r)
  have hX_ind : iIndepFun X P' :=
    hidx_ind.comp (fun _ ↦ b) (fun _ ↦ measurable_of_finite b)
  have hX_meas : ∀ r : Fin k, AEMeasurable (X r) P' := fun r ↦
    (measurable_of_finite (X r)).aemeasurable
  have hX_mean : ∀ r : Fin k, ∫ ω', X r ω' ∂P' = 0 := fun r ↦ by
    simpa [X, idx, hb_sum] using (hidx_unif r).integral_comp b
  have hX_bound : ∀ r : Fin k, ∀ᵐ ω' ∂P', ‖X r ω'‖ ≤ M := fun r ↦
    ae_of_all _ fun ω' ↦ hb_norm (ω' r)
  set s : ℝ := σ / Real.sqrt (k : ℝ)
  have hs_sq : s ^ 2 = σ ^ 2 / (k : ℝ) := by
    rw [div_pow, Real.sq_sqrt hk_pos.le]
  have hX_sq : ∀ r : Fin k, ∫ ω', ‖X r ω'‖ ^ 2 ∂P' ≤ s ^ 2 := fun r ↦ by
    have hcomp := (hidx_unif r).integral_comp (fun i : Fin N ↦ ‖b i‖ ^ 2)
    simp only [idx, Fintype.card_fin, smul_eq_mul] at hcomp
    rw [show (fun ω' ↦ ‖X r ω'‖ ^ 2) = fun ω' ↦ ‖b (ω' r)‖ ^ 2 from rfl, hcomp, hs_sq,
      le_div_iff₀ hk_pos]
    calc
      (N : ℝ)⁻¹ * (∑ i : Fin N, ‖b i‖ ^ 2) * (k : ℝ)
          = (k : ℝ) / (N : ℝ) * ∑ i : Fin N, ‖b i‖ ^ 2 := by ring
      _ ≤ σ ^ 2 := hb_var
  have hmean_wr : ∫ ω', ‖∑ r : Fin k, X r ω'‖ ∂P' ≤ σ := by
    have hle :=
      PaperLib.ProbabilityTheory.iIndepFun.integral_norm_sum_le_sqrt hX_ind hX_meas
        (s := Finset.univ) (fun r _ ↦ hX_mean r) (fun r _ ↦ hX_bound r) (fun r _ ↦ hX_sq r)
    rw [Finset.card_univ, Fintype.card_fin, hs_sq, mul_div_cancel₀ _ hk_pos.ne',
      Real.sqrt_sq hσ.le] at hle
    exact hle
  set lam : ℝ := τ / (2 * σ ^ 2)
  have hlam : 0 ≤ lam := div_nonneg hτ (by positivity)
  have hlamM_half : lam * M ≤ 1 / 2 := by
    dsimp [lam]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlamM_lt : lam * M < 3 := by linarith
  have hdenom : (1 : ℝ) ≤ 2 * (1 - lam * M / 3) := by linarith
  have hmgf_wr : ∫ ω', Real.exp (lam * ‖∑ r : Fin k, X r ω'‖) ∂P' ≤
      Real.exp (lam * σ + lam ^ 2 * σ ^ 2) := by
    have hstep :=
      PaperLib.ProbabilityTheory.iIndepFun.integral_exp_mul_comp_sum_le hX_ind hX_meas
        (s := Finset.univ) (fun r _ ↦ hX_mean r) (fun r _ ↦ hX_bound r) (fun r _ ↦ hX_sq r)
        convexOn_univ_norm abs_norm_sub_norm_le hlam hlamM_lt
    refine hstep.trans (Real.exp_le_exp.mpr ?_)
    rw [Finset.card_univ, Fintype.card_fin, hs_sq]
    have hterm1 : lam * ∫ ω', ‖∑ r : Fin k, X r ω'‖ ∂P' ≤ lam * σ :=
      mul_le_mul_of_nonneg_left hmean_wr hlam
    have hterm2 : (k : ℝ) * lam ^ 2 * (σ ^ 2 / (k : ℝ)) / (2 * (1 - lam * M / 3)) ≤
        lam ^ 2 * σ ^ 2 := by
      have hnum : (k : ℝ) * lam ^ 2 * (σ ^ 2 / (k : ℝ)) = lam ^ 2 * σ ^ 2 := by
        field_simp [hk_pos.ne']
      rw [hnum, div_le_iff₀ (by linarith)]
      exact le_mul_of_one_le_right (by positivity) hdenom
    linarith
  have hhoeff :
      ∫ ω, Real.exp (lam * ‖∑ r : Fin k, b (π ω (Fin.castLE hkN r))‖) ∂P ≤
        ∫ ω', Real.exp (lam * ‖∑ r : Fin k, X r ω'‖) ∂P' := by
    simpa [X, idx, Fin.castLEEmb_apply] using
      hoeffding_withoutReplacement_le_withReplacement_integral_univ (Fin.castLEEmb hkN)
        (convexOn_exp_mul_norm hlam) b hπ hidx_ind hidx_unif
  have hint_wor :
      Integrable (fun ω ↦ Real.exp (lam * ‖∑ r : Fin k, b (π ω (Fin.castLE hkN r))‖)) P :=
    hπ.integrable_comp (fun p : Equiv.Perm (Fin N) ↦
      Real.exp (lam * ‖∑ r : Fin k, b (p (Fin.castLE hkN r))‖))
  calc
    P.real {ω | σ + τ ≤ ‖∑ r : Fin k, b (π ω (Fin.castLE hkN r))‖}
        ≤ Real.exp (-lam * (σ + τ)) *
            mgf (fun ω ↦ ‖∑ r : Fin k, b (π ω (Fin.castLE hkN r))‖) P lam :=
          measure_ge_le_exp_mul_mgf (σ + τ) hlam hint_wor
    _ ≤ Real.exp (-lam * (σ + τ)) * Real.exp (lam * σ + lam ^ 2 * σ ^ 2) :=
          mul_le_mul_of_nonneg_left (hhoeff.trans hmgf_wr) (Real.exp_pos _).le
    _ = Real.exp (-(τ ^ 2) / (4 * σ ^ 2)) := by
          rw [← Real.exp_add]; congr 1; dsimp [lam]; field_simp [hσ.ne']; ring

/-- **Centered-sample without-replacement vector Bernstein inequality**: for an arbitrary
population `a : Fin N → E` in a separable real Hilbert space, uniform random permutation
`π : Ω → Equiv.Perm (Fin N)`, `1 ≤ k ≤ N`, `(2 * N / k) * ‖a i‖ ≤ M`,
`(N / k) * ∑ i, ‖a i‖ ^ 2 ≤ σ ^ 2` (`0 < σ`), and `0 ≤ τ` with `M * τ ≤ σ ^ 2`,
`P.real {ω | σ + τ ≤ ‖(N / k) • (∑ r : Fin k, a (π ω (Fin.castLE hkN r))) - ∑ i, a i‖}`
is at most `exp (-τ ^ 2 / (4 * σ ^ 2))`. -/
theorem IsUniformFintype.measureReal_norm_scaled_sum_sub_sum_ge_le
    {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) {π : Ω → Equiv.Perm (Fin N)}
    (hπ : IsUniformFintype π P) {a : Fin N → E} {M σ τ : ℝ}
    (ha_norm : ∀ i : Fin N, (2 * (N : ℝ) / (k : ℝ)) * ‖a i‖ ≤ M)
    (ha_var : (N : ℝ) / (k : ℝ) * ∑ i : Fin N, ‖a i‖ ^ 2 ≤ σ ^ 2)
    (hσ : 0 < σ) (hτ : 0 ≤ τ) (hMτ : M * τ ≤ σ ^ 2) :
    P.real {ω | σ + τ ≤ ‖((N : ℝ) / (k : ℝ)) • (∑ r : Fin k, a (π ω (Fin.castLE hkN r))) -
        ∑ i : Fin N, a i‖} ≤
      Real.exp (-(τ ^ 2) / (4 * σ ^ 2)) := by
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hkN
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  set μa : E := (N : ℝ)⁻¹ • ∑ i : Fin N, a i
  let b : Fin N → E := fun i ↦ ((N : ℝ) / (k : ℝ)) • (a i - μa)
  have hb_sum : ∑ i : Fin N, b i = 0 := by
    simp only [b, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, μa, smul_smul, inv_mul_cancel₀ hN_pos_r.ne',
      one_smul, sub_self, smul_zero]
  have hμa_norm : ((N : ℝ) / (k : ℝ)) * ‖μa‖ ≤ M / 2 := by
    have htri : ‖μa‖ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖a i‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos_r.le)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos_r.le)
    have hsum_le : ∑ i : Fin N, ((N : ℝ) / (k : ℝ)) * ‖a i‖ ≤ (N : ℝ) * (M / 2) := by
      calc
        ∑ i : Fin N, ((N : ℝ) / (k : ℝ)) * ‖a i‖
            ≤ ∑ _i : Fin N, (M / 2) := Finset.sum_le_sum fun i _ ↦ by
              linarith [ha_norm i, show (2 * (N : ℝ) / (k : ℝ)) * ‖a i‖ =
                2 * (((N : ℝ) / (k : ℝ)) * ‖a i‖) by ring]
        _ = (N : ℝ) * (M / 2) := by simp
    calc
      ((N : ℝ) / (k : ℝ)) * ‖μa‖
          ≤ ((N : ℝ) / (k : ℝ)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖a i‖) :=
            mul_le_mul_of_nonneg_left htri (div_nonneg hN_pos_r.le hk_pos.le)
      _ = (N : ℝ)⁻¹ * ∑ i : Fin N, ((N : ℝ) / (k : ℝ)) * ‖a i‖ := by
            rw [← Finset.mul_sum]; ring
      _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (M / 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos_r.le)
      _ = M / 2 := by field_simp [hN_pos_r.ne']
  have hb_norm : ∀ i : Fin N, ‖b i‖ ≤ M := fun i ↦ by
    dsimp only [b]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hN_pos_r.le hk_pos.le)]
    have hi : ((N : ℝ) / (k : ℝ)) * ‖a i‖ ≤ M / 2 := by
      linarith [ha_norm i, show (2 * (N : ℝ) / (k : ℝ)) * ‖a i‖ =
        2 * (((N : ℝ) / (k : ℝ)) * ‖a i‖) by ring]
    have htri : ‖a i - μa‖ ≤ ‖a i‖ + ‖μa‖ := norm_sub_le (a i) μa
    have hmul := mul_le_mul_of_nonneg_left htri (div_nonneg hN_pos_r.le hk_pos.le)
    linarith
  have hsum_sub_sq : ∑ i : Fin N, ‖a i - μa‖ ^ 2 ≤ ∑ i : Fin N, ‖a i‖ ^ 2 := by
    have hident : ∑ i : Fin N, ‖a i - μa‖ ^ 2 =
        (∑ i : Fin N, ‖a i‖ ^ 2) - (N : ℝ) * ‖μa‖ ^ 2 := by
      have hexp : ∀ i : Fin N, ‖a i - μa‖ ^ 2 = ‖a i‖ ^ 2 - 2 * ⟪a i, μa⟫ + ‖μa‖ ^ 2 :=
        fun i ↦ norm_sub_sq_real (a i) μa
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_eq : ∑ i : Fin N, a i = (N : ℝ) • μa := by
        simp [μa, smul_smul, mul_inv_cancel₀ hN_pos_r.ne']
      rw [hsum_eq, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
      ring
    rw [hident]
    nlinarith [sq_nonneg ‖μa‖]
  have hb_var : (k : ℝ) / (N : ℝ) * ∑ i : Fin N, ‖b i‖ ^ 2 ≤ σ ^ 2 := by
    have hsq_eq : (k : ℝ) / (N : ℝ) * ∑ i : Fin N, ‖b i‖ ^ 2 =
        (N : ℝ) / (k : ℝ) * ∑ i : Fin N, ‖a i - μa‖ ^ 2 := by
      simp_rw [b, norm_smul, Real.norm_of_nonneg (div_nonneg hN_pos_r.le hk_pos.le), mul_pow,
        ← Finset.mul_sum]
      field_simp [hk_pos.ne', hN_pos_r.ne']
    rw [hsq_eq]
    exact (mul_le_mul_of_nonneg_left hsum_sub_sq (div_nonneg hN_pos_r.le hk_pos.le)).trans ha_var
  have hsum_eq : ∀ ω : Ω,
      ∑ r : Fin k, b (π ω (Fin.castLE hkN r)) =
        ((N : ℝ) / (k : ℝ)) • (∑ r : Fin k, a (π ω (Fin.castLE hkN r))) - ∑ i : Fin N, a i := by
    intro ω
    simp only [b, ← Finset.smul_sum, Finset.sum_sub_distrib, smul_sub, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, μa, smul_smul]
    congr 2
    have hcoeff : (N : ℝ) / (k : ℝ) * (N : ℝ)⁻¹ * (k : ℝ) = 1 := by
      field_simp [hk_pos.ne', hN_pos_r.ne']
    rw [hcoeff, one_smul]
  simpa only [hsum_eq] using
    hπ.measureReal_norm_sum_withoutReplacement_ge_le hk hkN hb_sum hb_norm hb_var hσ hτ hMτ

end WithoutReplacementVectorBernstein

/-! ### 3. Non-vacuity witnesses on `Fin 2` -/

section NonVacuityWitnesses

/-- **Non-vacuity witness for Rademacher Euclidean-norm concentration**: on the nontrivial Hilbert
space `EuclideanSpace ℝ (Fin 2)`, the rank-one operator `T v = (v 0 + v 1) • e₀` has `‖T‖ ≤ 2`,
non-constant norm `‖T (rademacherVec x)‖`, exact second moment `2`, and satisfies the sharp
`exp (-t ^ 2 / 8)` tail bound with strictly nontrivial RHS `exp (-1 / 2) < 1`. -/
theorem exists_nontrivial_rademacherNorm_witness :
    ∃ T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
        ‖T‖ ≤ (2 : ℝ) ∧
        ‖T (rademacherVec (fun _ : Fin 2 ↦ true))‖ ≠
          ‖T (rademacherVec ![true, false])‖ ∧
        ∫ x, ‖T (rademacherVec x)‖ ^ 2 ∂rademacherPiMeasure (Fin 2) = 2 ∧
        (rademacherPiMeasure (Fin 2)).real
            {x | Real.sqrt 2 + 2 * 2 ≤ ‖T (rademacherVec x)‖} ≤ Real.exp (-1 / 2) ∧
        Real.exp (-1 / 2 : ℝ) < 1 := by
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (innerSL ℝ w).smulRight e₀
  have hw_sq : ‖w‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [w]
  have hw_le : ‖w‖ ≤ 2 := by nlinarith [norm_nonneg w]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hT_norm : ‖T‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    simp only [T, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, he₀_norm,
      mul_one, Real.norm_eq_abs]
    calc
      |⟪w, v⟫| ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
      _ ≤ 2 * ‖v‖ := mul_le_mul_of_nonneg_right hw_le (norm_nonneg v)
  have hT_apply : ∀ v : EuclideanSpace ℝ (Fin 2), T v = (v 0 + v 1) • e₀ := fun v ↦ by
    simp only [T, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, star_trivial, dotProduct]
    congr 1; simp [w]
  have hT_ne : ‖T (rademacherVec (fun _ : Fin 2 ↦ true))‖ ≠
      ‖T (rademacherVec ![true, false])‖ := by
    rw [hT_apply, hT_apply]
    simp [norm_smul, he₀_norm]
  have hsum_e : ∑ i : Fin 2, ‖T (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 = 2 := by
    rw [Fin.sum_univ_two, hT_apply, hT_apply]
    simp [he₀_norm]
    norm_num
  have hsq : ∫ x, ‖T (rademacherVec x)‖ ^ 2 ∂rademacherPiMeasure (Fin 2) = 2 := by
    rw [integral_norm_rademacherVec_sq_eq, hsum_e]
  have htail :
      (rademacherPiMeasure (Fin 2)).real
          {x | Real.sqrt 2 + 2 * 2 ≤ ‖T (rademacherVec x)‖} ≤ Real.exp (-1 / 2) := by
    have h := measureReal_norm_rademacherVec_ge_sqrt_add_le T (L := 2) (t := 2)
      (by norm_num) hT_norm (by norm_num)
    rw [hsum_e, show -((2 : ℝ) ^ 2) / 8 = -1 / 2 by norm_num] at h
    exact h
  exact ⟨T, inferInstance, hT_norm, hT_ne, hsq, htail, by rw [Real.exp_lt_one_iff]; norm_num⟩

/-- **Non-vacuity witness for without-replacement vector Bernstein**: on `Equiv.Perm (Fin 2)` with
its uniform probability measure and the centered population `![e₀, -e₀]` in
`EuclideanSpace ℝ (Fin 2)` sampled without replacement (`k = 1`, `N = 2`), all hypotheses of
`IsUniformFintype.measureReal_norm_sum_withoutReplacement_ge_le` hold and yield the strictly
nontrivial tail bound `exp (-1 / 4) < 1`. -/
theorem exists_nontrivial_withoutReplacement_vectorBernstein_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (π : Ω → Equiv.Perm (Fin 2)) (b : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ IsUniformFintype π P ∧
        b 0 ≠ b 1 ∧ ∑ i : Fin 2, b i = 0 ∧
        (∀ i : Fin 2, ‖b i‖ ≤ (1 : ℝ)) ∧
        (1 : ℝ) / (2 : ℝ) * ∑ i : Fin 2, ‖b i‖ ^ 2 ≤ (1 : ℝ) ^ 2 ∧
        P.real {ω | 1 + 1 ≤ ‖∑ r : Fin 1, b (π ω (Fin.castLE (by decide : 1 ≤ 2) r))‖} ≤
          Real.exp (-1 / 4) ∧
        Real.exp (-1 / 4 : ℝ) < 1 := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 2)) := ⊤
  have : MeasurableSingletonClass (Equiv.Perm (Fin 2)) := ⟨fun _ ↦ trivial⟩
  obtain ⟨P, hP_prob, hP_unif⟩ := exists_isUniformFintype (Equiv.Perm (Fin 2))
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hb_ne : b 0 ≠ b 1 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [b, e₀] at h0
    norm_num at h0
  have hb_sum : ∑ i : Fin 2, b i = 0 := by
    rw [Fin.sum_univ_two]; simp [b]
  have hb_norm : ∀ i : Fin 2, ‖b i‖ ≤ (1 : ℝ) := fun i ↦ by
    fin_cases i <;> simp [b, he₀_norm]
  have hb_var : (1 : ℝ) / (2 : ℝ) * ∑ i : Fin 2, ‖b i‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [Fin.sum_univ_two]; simp [b, he₀_norm]; norm_num
  have htail := hP_unif.measureReal_norm_sum_withoutReplacement_ge_le
    (hk := le_rfl) (hkN := by decide) (M := 1) (σ := 1) (τ := 1)
    hb_sum hb_norm (by simpa using hb_var) zero_lt_one zero_le_one (by norm_num)
  rw [show -((1 : ℝ) ^ 2) / (4 * (1 : ℝ) ^ 2) = -1 / 4 by norm_num] at htail
  have hnt : Nontrivial (Equiv.Perm (Fin 2)) := ⟨⟨1, Equiv.swap 0 1, by decide⟩⟩
  exact ⟨Equiv.Perm (Fin 2), hnt, ⊤, P, id, b, hP_prob, hP_unif, hb_ne, hb_sum, hb_norm, hb_var,
    htail, by rw [Real.exp_lt_one_iff]; norm_num⟩

end NonVacuityWitnesses

end ProbabilityTheory
