module

public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Viscosity
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.EulerPerturbation
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlowRegularity

import PaperLib.Probability.SPDE.StochasticWave.Gronwall
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Linear Kolmogorov Operators, Brownian Semigroups, and Smooth Spatial Regularity

This module establishes the operator-theoretic, probabilistic semigroup, and `C²` spatial
differentiation foundations for linear Kolmogorov backward PDEs associated with multivariate
additive-noise SDEs on `ℝ^d` (`EuclideanSpace ℝ (Fin d)`):

1. **Linear Kolmogorov backward PDE operator (`ProbabilityTheory.kolmogorovOperator`)**:
   `F(t, x, r, p, M) = ⟪p, φ₁ x⟫ + ∑ i, ∑ j, A i j * M i j`, trace and positive-semidefinite
   contraction identities, and degenerate ellipticity (`TauCeti.PDE.IsDegenerateEllipticOn`)
   whenever `A.PosSemidef`.
2. **Law uniqueness, measurability, and Chapman–Kolmogorov semigroup**: proves that any two
   standard `d`-dimensional Brownian motions have identical laws on `ℝ≥0`, constructs the joint
   measurable functional of the pathwise flow via uniform Euler–Maruyama grid approximations,
   deduces law-invariance of pathwise-flow expectations across probability spaces, and proves the
   Chapman–Kolmogorov semigroup identity via Brownian path concatenation.
3. **Space-time continuity, `C²` spatial regularity, and uniform gradient bounds**: proves joint
   space-time continuity on `[0, ∞) × ℝ^d`, first and second spatial Fréchet differentiability
   under the expectation, `ContDiff ℝ 2` spatial regularity, and the higher-derivative-free uniform
   gradient bound `‖∇_x v(t, x)‖ ≤ M₁ * exp(K * t)` together with time continuity of `D_x v` and
   `D²_x v` on `[0, ∞)`.

## Main declarations

* `ProbabilityTheory.kolmogorovOperator`, `ProbabilityTheory.kolmogorovOperator_def`,
  `ProbabilityTheory.kolmogorovOperator_apply`, `ProbabilityTheory.sum_mul_eq_trace_mul`,
  `ProbabilityTheory.sum_mul_nonneg_of_posSemidef`,
  `ProbabilityTheory.isDegenerateEllipticOn_kolmogorovOperator`: canonical linear Kolmogorov PDE
  operator and its degenerate ellipticity for `A.PosSemidef`.
* `ProbabilityTheory.IsStandardBrownianVec.identDistrib_nonneg`,
  `ProbabilityTheory.IsStandardBrownianVec.measurable_uncurry_pathwiseFlow`,
  `ProbabilityTheory.IsStandardBrownianVec.measurable_pathwiseFlow`,
  `ProbabilityTheory.IsStandardBrownianVec.integral_pathwiseFlow_eq`,
  `ProbabilityTheory.IsStandardBrownianVec.integral_pathwiseFlow_add`: law uniqueness of standard
  multivariate Brownian motion on `ℝ≥0`, measurability and law-independence of pathwise flow
  expectations, and the Chapman–Kolmogorov semigroup identity.
* `IsStandardBrownianVec.continuous_uncurry_integral_pathwiseFlow`,
  `IsStandardBrownianVec.hasFDerivAt_integral_pathwiseFlow`,
  `IsStandardBrownianVec.norm_gradient_integral_pathwiseFlow_le`,
  `IsStandardBrownianVec.hasFDerivAt_fderiv_and_contDiff_two_integral_pathwiseFlow`:
  space-time continuity, `C²` spatial regularity, and uniform gradient bound.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Set Topology WithLp
open scoped ENNReal Gradient MatrixOrder NNReal Real

namespace ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Section 1: Linear Kolmogorov PDE operator and degenerate ellipticity -/

section KolmogorovOperator

variable {d : ℕ}

/-- Linear Kolmogorov backward PDE operator
`F(t, x, r, p, M) = ⟪p, φ₁ x⟫ + ∑ i, ∑ j, A i j * M i j` on `EuclideanSpace ℝ (Fin d)`. -/
def kolmogorovOperator (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (t : ℝ) (x : Euc(d)) (r : ℝ) (p : Euc(d)) (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let _ := (t, r)
  @inner ℝ _ _ p (φ₁ x) + ∑ i : Fin d, ∑ j : Fin d, A i j * M i j

/-- Definitional unfolding of `ProbabilityTheory.kolmogorovOperator`. -/
theorem kolmogorovOperator_def (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (t : ℝ) (x : Euc(d)) (r : ℝ) (p : Euc(d)) (M : Matrix (Fin d) (Fin d) ℝ) :
    kolmogorovOperator A φ₁ t x r p M =
      @inner ℝ _ _ p (φ₁ x) + ∑ i : Fin d, ∑ j : Fin d, A i j * M i j := by
  rfl

/-- Evaluation lemma for `ProbabilityTheory.kolmogorovOperator`. -/
@[simp, grind =]
theorem kolmogorovOperator_apply (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (t : ℝ) (x : Euc(d)) (r : ℝ) (p : Euc(d)) (M : Matrix (Fin d) (Fin d) ℝ) :
    kolmogorovOperator A φ₁ t x r p M =
      @inner ℝ _ _ p (φ₁ x) + ∑ i : Fin d, ∑ j : Fin d, A i j * M i j := by
  rfl

/-- For symmetric `A`, `∑ i, ∑ j, A i j * M i j = Matrix.trace (A * M)`. -/
theorem sum_mul_eq_trace_mul {A M : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    ∑ i : Fin d, ∑ j : Fin d, A i j * M i j = Matrix.trace (A * M) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : A j i = A i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hA.eq i) j
  rw [hij]

/-- For positive semidefinite `A` and `B`, `0 ≤ ∑ i, ∑ j, A i j * B i j`. -/
theorem sum_mul_nonneg_of_posSemidef {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ∑ i : Fin d, ∑ j : Fin d, A i j * B i j := by
  have hAB : (diffSqrt A * B * (diffSqrt A)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hB.mul_mul_conjTranspose_same (diffSqrt A)
  have htr_nn : 0 ≤ Matrix.trace (diffSqrt A * B * (diffSqrt A)ᵀ) := hAB.trace_nonneg
  have htr_eq : Matrix.trace (diffSqrt A * B * (diffSqrt A)ᵀ) =
      2 * ∑ i : Fin d, ∑ j : Fin d, A i j * B i j := by
    rw [Matrix.trace_mul_cycle (diffSqrt A) B (diffSqrt A)ᵀ,
      transpose_diffSqrt_mul_self hA, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      sum_mul_eq_trace_mul (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)]
  linarith

/-- Whenever `A.PosSemidef`, `kolmogorovOperator A φ₁` is degenerate elliptic on every `Q`. -/
theorem isDegenerateEllipticOn_kolmogorovOperator {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (φ₁ : Euc(d) → Euc(d)) (Q : Set (ℝ × Euc(d))) :
    TauCeti.PDE.IsDegenerateEllipticOn Q (kolmogorovOperator A φ₁) := by
  rw [TauCeti.PDE.isDegenerateEllipticOn_iff]
  intro t x _ r p M N _ _ hMN
  simp only [kolmogorovOperator_apply]
  have hdiff := sum_mul_nonneg_of_posSemidef hA (Matrix.le_iff.mp hMN)
  have hsub : (∑ i : Fin d, ∑ j : Fin d, A i j * N i j) -
      (∑ i : Fin d, ∑ j : Fin d, A i j * M i j) =
      ∑ i : Fin d, ∑ j : Fin d, A i j * (N - M) i j := by
    simp_rw [← Finset.sum_sub_distrib, Matrix.sub_apply, mul_sub]
  linarith

end KolmogorovOperator

/-! ### Section 2: Law uniqueness and Chapman–Kolmogorov semigroup for Brownian pathwise flows -/

section BrownianLawAndSemigroup

variable {d : ℕ}

/-- Two standard `d`-dimensional Brownian motions have identical laws as processes on `ℝ≥0`. -/
theorem IsStandardBrownianVec.identDistrib_nonneg {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {W₁ : ℝ → Ω₁ → Euc(d)} {W₂ : ℝ → Ω₂ → Euc(d)}
    (hW₁ : IsStandardBrownianVec W₁ P₁) (hW₂ : IsStandardBrownianVec W₂ P₂) :
    IdentDistrib (fun a (t : ℝ≥0) ↦ W₁ t a) (fun a (t : ℝ≥0) ↦ W₂ t a) P₁ P₂ := by
  have : IsProbabilityMeasure P₁ := hW₁.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hW₂.isProbabilityMeasure
  have hm₁ : Measurable (fun a (t : ℝ≥0) ↦ W₁ t a) :=
    measurable_pi_iff.mpr fun t ↦ hW₁.measurable_eval t
  have hm₂ : Measurable (fun a (t : ℝ≥0) ↦ W₂ t a) :=
    measurable_pi_iff.mpr fun t ↦ hW₂.measurable_eval t
  refine ⟨hm₁.aemeasurable, hm₂.aemeasurable, ?_⟩
  let Φ : (ℝ≥0 → Euc(d)) ≃ᵐ (Fin d → ℝ≥0 → ℝ) :=
    { toFun := fun f i t ↦ f t i
      invFun := fun g t ↦ WithLp.toLp 2 fun i ↦ g i t
      left_inv := fun f ↦ by ext t i; rfl
      right_inv := fun g ↦ by ext i t; rfl
      measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (measurable_pi_apply t)
      measurable_invFun := measurable_pi_iff.mpr fun t ↦
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
          (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply t).comp (measurable_pi_apply i)) }
  apply Φ.map_measurableEquiv_injective
  rw [Measure.map_map Φ.measurable hm₁, Measure.map_map Φ.measurable hm₂]
  have hcomp₁ : (⇑Φ ∘ fun a (t : ℝ≥0) ↦ W₁ t a) = fun a (i : Fin d) (t : ℝ≥0) ↦ W₁ t a i := rfl
  have hcomp₂ : (⇑Φ ∘ fun a (t : ℝ≥0) ↦ W₂ t a) = fun a (i : Fin d) (t : ℝ≥0) ↦ W₂ t a i := rfl
  rw [hcomp₁, hcomp₂]
  have hc₁ : ∀ i : Fin d, Measurable (fun a (t : ℝ≥0) ↦ W₁ t a i) := fun i ↦
    measurable_pi_iff.mpr fun t ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW₁.measurable_eval t)
  have hc₂ : ∀ i : Fin d, Measurable (fun a (t : ℝ≥0) ↦ W₂ t a i) := fun i ↦
    measurable_pi_iff.mpr fun t ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW₂.measurable_eval t)
  rw [hW₁.coord_indep.map_fun_eq_pi_map fun i ↦ (hc₁ i).aemeasurable,
    hW₂.coord_indep.map_fun_eq_pi_map fun i ↦ (hc₂ i).aemeasurable]
  congr 1; funext i
  have hres_m : ∀ I : Finset ℝ≥0, Measurable (I.restrict : (ℝ≥0 → ℝ) → (I → ℝ)) := fun I ↦
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
  have hlim₁ : IsProjectiveLimit (P₁.map fun a (t : ℝ≥0) ↦ W₁ t a i)
      BrownianReal.projectiveFamily := fun I ↦ by
    rw [Measure.map_map (hres_m I) (hc₁ i)]
    exact ((hW₁.coord_preBrownian i).hasLaw I).map_eq
  have hlim₂ : IsProjectiveLimit (P₂.map fun a (t : ℝ≥0) ↦ W₂ t a i)
      BrownianReal.projectiveFamily := fun I ↦ by
    rw [Measure.map_map (hres_m I) (hc₂ i)]
    exact ((hW₂.coord_preBrownian i).hasLaw I).map_eq
  exact hlim₁.unique hlim₂

/-- Pathwise flow depends on the driving path only on `[0, t]` (`t ≥ 0`), via the Euler–Maruyama
limit on uniform grids; in particular it is a measurable functional of `s : ℝ≥0 ↦ W s a`. -/
private lemma measurable_pathwiseFlow_of_nonneg {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0}
    (hφ₁ : LipschitzWith K φ₁) (B : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ F : Euc(d) → (ℝ≥0 → Euc(d)) → Euc(d),
      Measurable (Function.uncurry F) ∧
      ∀ (x : Euc(d)) (w : ℝ → Euc(d)), w 0 = 0 → Continuous w →
        pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (w s)) x t = F x (fun s : ℝ≥0 ↦ w s) := by
  let extPath : (ℝ≥0 → Euc(d)) → (ℝ → Euc(d)) := fun f s ↦ f s.toNNReal
  let h_n : ℕ → ℝ := fun n ↦ (t + 1) / ((n : ℝ) + 1)
  let Fn : ℕ → Euc(d) × (ℝ≥0 → Euc(d)) → Euc(d) := fun n p ↦
    eulerProcessPath (h_n n) φ₁ B (extPath p.2) p.1 t
  have hFn_meas : ∀ n : ℕ, Measurable (Fn n) := fun n ↦ by
    have hstep : ∀ k : ℕ,
        Measurable (fun p : Euc(d) × (ℝ≥0 → Euc(d)) ↦
          eulerGridState (h_n n) φ₁ B (extPath p.2) p.1 k) := by
      intro k; induction k with
      | zero => simpa only [eulerGridState_zero] using measurable_fst
      | succ k ih =>
        have hinc : Measurable (fun p : Euc(d) × (ℝ≥0 → Euc(d)) ↦
            Matrix.toEuclideanLin B
              (extPath p.2 (((k : ℝ) + 1) * h_n n) - extPath p.2 ((k : ℝ) * h_n n))) :=
          (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
            (((measurable_pi_apply (((k : ℝ) + 1) * h_n n).toNNReal).comp measurable_snd).sub
              ((measurable_pi_apply ((k : ℝ) * h_n n).toNNReal).comp measurable_snd))
        have hsum := (ih.add ((hφ₁.continuous.measurable.comp ih).const_smul (h_n n))).add hinc
        have heq_step : (fun p : Euc(d) × (ℝ≥0 → Euc(d)) ↦
            eulerGridState (h_n n) φ₁ B (extPath p.2) p.1 (k + 1)) =
            fun p ↦ eulerGridState (h_n n) φ₁ B (extPath p.2) p.1 k +
              h_n n • φ₁ (eulerGridState (h_n n) φ₁ B (extPath p.2) p.1 k) +
              Matrix.toEuclideanLin B
                (extPath p.2 (((k : ℝ) + 1) * h_n n) - extPath p.2 ((k : ℝ) * h_n n)) :=
          funext fun p ↦ eulerGridState_succ _ _ _ _ _ k
        rwa [heq_step]
    have hk := hstep ⌊t / h_n n⌋₊
    have hinc : Measurable (fun p : Euc(d) × (ℝ≥0 → Euc(d)) ↦
        Matrix.toEuclideanLin B (extPath p.2 t - extPath p.2 (eulerGridFloor (h_n n) t))) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
        (((measurable_pi_apply t.toNNReal).comp measurable_snd).sub
          ((measurable_pi_apply (eulerGridFloor (h_n n) t).toNNReal).comp measurable_snd))
    have hsum := (hk.add ((hφ₁.continuous.measurable.comp hk).const_smul
      (t - eulerGridFloor (h_n n) t))).add hinc
    have heq_fn : Fn n = fun p : Euc(d) × (ℝ≥0 → Euc(d)) ↦
        eulerGridState (h_n n) φ₁ B (extPath p.2) p.1 ⌊t / h_n n⌋₊ +
          (t - eulerGridFloor (h_n n) t) •
            φ₁ (eulerGridState (h_n n) φ₁ B (extPath p.2) p.1 ⌊t / h_n n⌋₊) +
          Matrix.toEuclideanLin B (extPath p.2 t - extPath p.2 (eulerGridFloor (h_n n) t)) :=
      funext fun p ↦ eulerProcessPath_def _ _ _ _ _ t
    rwa [heq_fn]
  have hconv : ∀ (x : Euc(d)) (w : ℝ → Euc(d)), w 0 = 0 → Continuous w →
      Tendsto (fun n ↦ Fn n (x, fun s : ℝ≥0 ↦ w s)) atTop
        (𝓝 (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (w s)) x t)) := by
    intro x w hw0 hw
    let Bw : ℝ → Euc(d) := fun s ↦ Matrix.toEuclideanLin B (w s)
    have hBw_cont : Continuous Bw :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp hw
    have hBw0 : Bw 0 = 0 := by simp [Bw, hw0]
    let X : ℝ → Unit → Euc(d) := fun s _ ↦ pathwiseFlow φ₁ Bw x s
    have hX : IsAdditiveNoiseProcess t (fun _ ↦ x) φ₁ id B (fun s _ ↦ w s) X := by
      rw [isAdditiveNoiseProcess_iff]
      exact ⟨fun _ ↦ (continuous_pathwiseFlow φ₁ hBw_cont x).continuousOn, fun s _ _ ↦ by
        simpa [X, Bw, hBw0] using pathwiseFlow_eq_integral hφ₁ hBw_cont x s⟩
    have hFn_eq : ∀ n, Fn n (x, fun s : ℝ≥0 ↦ w s) = eulerProcessPath (h_n n) φ₁ B w x t := by
      intro n
      have hgrid : ∀ k : ℕ, eulerGridState (h_n n) φ₁ B (extPath fun s : ℝ≥0 ↦ w s) x k =
          eulerGridState (h_n n) φ₁ B w x k := by
        intro k; induction k with
        | zero => simp only [eulerGridState_zero]
        | succ k ih =>
          simp only [eulerGridState_succ, ih, extPath,
            Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * h_n n),
            Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (k : ℝ) * h_n n)]
      simp only [Fn, eulerProcessPath_def, hgrid, extPath, Real.coe_toNNReal _ ht,
        Real.coe_toNNReal _ (eulerGridFloor_nonneg (h_n n) t)]
    simp_rw [hFn_eq]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨Mw, hMw⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
      hBw_cont.continuousOn
    have hBw_le : ∀ s ∈ Icc 0 t, ‖Bw s‖ ≤ max Mw 0 := fun s hs ↦ (hMw s hs).trans (le_max_left _ _)
    let C_bound : ℝ := (‖x‖ + ‖φ₁ 0‖ * t + max Mw 0) * Real.exp (K * t)
    have hY_bound : ∀ (n : ℕ) (s : ℝ), s ∈ Icc 0 t →
        ‖eulerProcessPath (h_n n) φ₁ B w x s‖ ≤ C_bound := by
      intro n s hs
      have hhn : 0 < h_n n := by positivity
      let Y : ℝ → Unit → Euc(d) := eulerProcess (h_n n) φ₁ B (fun r _ ↦ w r) x
      have hY : IsAdditiveNoiseProcess t (fun _ ↦ x) φ₁ (eulerGridFloor (h_n n)) B
          (fun r _ ↦ w r) Y :=
        isAdditiveNoiseProcess_eulerProcess hhn φ₁ B (fun _ ↦ hw0) (fun _ ↦ hw) x
      have hlip_g : ∀ z, ‖φ₁ z‖ ≤ ‖φ₁ 0‖ + K * ‖z‖ := fun z ↦ by
        have h1 := hφ₁.norm_sub_le z 0
        have h2 := norm_sub_norm_le (φ₁ z) (φ₁ 0)
        simp only [sub_zero] at h1; linarith
      let M_s : ℝ → ℝ := fun r ↦ sSup ((fun u ↦ ‖Y u ()‖) '' Icc 0 (min t (max 0 r)))
      have hcontY : ContinuousOn (fun u ↦ ‖Y u ()‖) (Icc 0 t) := (hY.continuousOn_path ()).norm
      have hbdd : BddAbove ((fun u ↦ ‖Y u ()‖) '' Icc 0 t) :=
        (isCompact_Icc.image_of_continuousOn hcontY).bddAbove
      have hM_bdd : ∀ r, BddAbove ((fun u ↦ ‖Y u ()‖) '' Icc 0 (min t (max 0 r))) := fun r ↦
        hbdd.mono (image_mono (Icc_subset_Icc_right (min_le_left _ _)))
      have hM_mono : Monotone M_s := fun r₁ r₂ hr ↦
        csSup_le_csSup (hM_bdd r₂)
          ⟨‖Y 0 ()‖, 0, ⟨le_rfl, le_min ht (le_max_left _ _)⟩, rfl⟩
          (image_mono (Icc_subset_Icc_right (min_le_min_left t (max_le_max_left 0 hr))))
      have hM_nn : ∀ r, 0 ≤ M_s r := fun r ↦
        (norm_nonneg _).trans
          (le_csSup (hM_bdd r) ⟨0, ⟨le_rfl, le_min ht (le_max_left _ _)⟩, rfl⟩)
      have hM_eq : ∀ u ∈ Icc 0 t, M_s u = sSup ((fun r ↦ ‖Y r ()‖) '' Icc 0 u) := fun u hu ↦ by
        simp only [M_s, max_eq_right hu.1, min_eq_right hu.2]
      have hstep : ∀ u ∈ Icc 0 t,
          ‖Y u ()‖ ≤ (‖x‖ + ‖φ₁ 0‖ * t + max Mw 0) + K * ∫ r in (0 : ℝ)..u, M_s r := fun u hu ↦ by
        have hnorm := norm_le_add_integral_of_isAdditiveNoiseProcess hφ₁.continuous.measurable
          hlip_g (measurable_eulerGridFloor (h_n n))
          (fun r hr ↦ ⟨eulerGridFloor_nonneg _ _, (eulerGridFloor_le _ hr.1).trans hr.2⟩)
          hY hu ()
        have hmono_int : ∫ r in (0 : ℝ)..u, ‖Y (eulerGridFloor (h_n n) r) ()‖ ≤
            ∫ r in (0 : ℝ)..u, M_s r := by
          refine intervalIntegral.integral_mono_on hu.1 ?_ hM_mono.intervalIntegrable fun r hr ↦ ?_
          · have hpi : Measurable ((Icc 0 t).piecewise (fun u ↦ ‖Y u ()‖) 0) :=
              hcontY.measurable_piecewise continuousOn_const measurableSet_Icc
            obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontY
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1]
            refine IntegrableOn.of_bound measure_Ioc_lt_top
              ((hpi.comp (measurable_eulerGridFloor (h_n n))).aestronglyMeasurable.congr <|
                (ae_restrict_mem measurableSet_Ioc).mono fun q hq ↦
                  Set.piecewise_eq_of_mem _ _ _ ⟨eulerGridFloor_nonneg _ _,
                    (eulerGridFloor_le _ hq.1.le).trans (hq.2.trans hu.2)⟩)
              |My| ((ae_restrict_mem measurableSet_Ioc).mono fun q hq ↦ ?_)
            exact (hMy (eulerGridFloor (h_n n) q) ⟨eulerGridFloor_nonneg _ _,
              (eulerGridFloor_le _ hq.1.le).trans (hq.2.trans hu.2)⟩).trans (le_abs_self _)
          · exact le_csSup (hM_bdd r) ⟨eulerGridFloor (h_n n) r,
              ⟨eulerGridFloor_nonneg _ _,
                le_min ((eulerGridFloor_le _ hr.1).trans (hr.2.trans hu.2))
                  ((eulerGridFloor_le _ hr.1).trans (le_max_right 0 r))⟩, rfl⟩
        have hct : ‖φ₁ 0‖ * u ≤ ‖φ₁ 0‖ * t := mul_le_mul_of_nonneg_left hu.2 (norm_nonneg _)
        have hbw : ‖Matrix.toEuclideanLin B (w u)‖ ≤ max Mw 0 := hBw_le u hu
        have hKint := mul_le_mul_of_nonneg_left hmono_int K.coe_nonneg
        linarith
      have hM_gron : ∀ u ∈ Icc 0 t,
          M_s u ≤ (‖x‖ + ‖φ₁ 0‖ * t + max Mw 0) + K * ∫ r in (0 : ℝ)..u, M_s r := fun u hu ↦ by
        rw [hM_eq u hu]
        refine csSup_le ⟨‖Y 0 ()‖, 0, ⟨le_rfl, hu.1⟩, rfl⟩ ?_
        rintro _ ⟨v, hv, rfl⟩
        refine (hstep v ⟨hv.1, hv.2.trans hu.2⟩).trans ?_
        gcongr
        exact intervalIntegral.integral_mono_interval le_rfl hv.1 hv.2 (.of_forall hM_nn)
          hM_mono.intervalIntegrable
      have hgr := PaperLib.ProbabilityTheory.le_mul_exp_of_integrable_integral_gronwall
        hM_mono.intervalIntegrable K.coe_nonneg hM_gron s hs
      have hleM : ‖Y s ()‖ ≤ M_s s := by
        rw [hM_eq s hs]
        exact le_csSup (hbdd.mono (image_mono (Icc_subset_Icc_right hs.2))) ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩
      have hexp : Real.exp (K * s) ≤ Real.exp (K * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg)
      have hpos : 0 ≤ ‖x‖ + ‖φ₁ 0‖ * t + max Mw 0 := by positivity
      simpa only [Y, eulerProcess_apply] using
        (hleM.trans hgr).trans (mul_le_mul_of_nonneg_left hexp hpos)
    let C_err : ℝ := Real.exp (K * t) * K * t + 1
    have hC_err_pos : 0 < C_err := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hBw_cont.continuousOn)
      (ε / (2 * C_err)) (by positivity)
    let M_drift : ℝ := ‖φ₁ 0‖ + K * max C_bound 0 + 1
    have hM_drift_pos : 0 < M_drift := by positivity
    let δ₀ : ℝ := min δ (ε / (2 * C_err * M_drift))
    have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt ((t + 1) / δ₀)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hhn_pos : 0 < h_n n := by positivity
    have hhn_lt : h_n n < δ₀ := by
      rw [show h_n n = (t + 1) / ((n : ℝ) + 1) from rfl, div_lt_iff₀ (by positivity)]
      have h1 : (t + 1) / δ₀ < (n : ℝ) + 1 :=
        hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
      exact ((div_lt_iff₀ hδ₀_pos).mp h1).trans_eq (mul_comm _ _)
    let Y : ℝ → Unit → Euc(d) := eulerProcess (h_n n) φ₁ B (fun r _ ↦ w r) x
    have hY : IsAdditiveNoiseProcess t (fun _ ↦ x) φ₁ (eulerGridFloor (h_n n)) B
        (fun r _ ↦ w r) Y :=
      isAdditiveNoiseProcess_eulerProcess hhn_pos φ₁ B (fun _ ↦ hw0) (fun _ ↦ hw) x
    have hpert := norm_sub_le_exp_mul_integral_of_isAdditiveNoiseProcess K.coe_nonneg
      hφ₁.norm_sub_le (measurable_eulerGridFloor (h_n n))
      (fun s hs ↦ ⟨eulerGridFloor_nonneg _ _, (eulerGridFloor_le _ hs.1).trans hs.2⟩)
      hX hY ⟨ht, le_rfl⟩ ()
    have hstep_le : ∀ s ∈ Icc 0 t,
        ‖Y s () - Y (eulerGridFloor (h_n n) s) ()‖ ≤ ε / C_err := fun s hs ↦ by
      rw [sub_eulerGridFloor_eq_of_isAdditiveNoiseProcess hhn_pos hY hs ()]
      have hdt_nn : 0 ≤ s - eulerGridFloor (h_n n) s := sub_nonneg.mpr (eulerGridFloor_le _ hs.1)
      have hdt_le : s - eulerGridFloor (h_n n) s ≤ h_n n := sub_eulerGridFloor_le hhn_pos s
      have hχs : eulerGridFloor (h_n n) s ∈ Icc 0 t :=
        ⟨eulerGridFloor_nonneg _ _, (eulerGridFloor_le _ hs.1).trans hs.2⟩
      have hdrift : ‖(s - eulerGridFloor (h_n n) s) • φ₁ (Y (eulerGridFloor (h_n n) s) ())‖ ≤
          ε / (2 * C_err) := by
        rw [norm_smul, Real.norm_of_nonneg hdt_nn]
        have h1 : ‖φ₁ (Y (eulerGridFloor (h_n n) s) ())‖ ≤ M_drift := by
          have ha := hφ₁.norm_sub_le (Y (eulerGridFloor (h_n n) s) ()) 0
          have hb := norm_sub_norm_le (φ₁ (Y (eulerGridFloor (h_n n) s) ())) (φ₁ 0)
          simp only [sub_zero] at ha
          have hc : ‖Y (eulerGridFloor (h_n n) s) ()‖ ≤ max C_bound 0 := by
            simpa only [Y, eulerProcess_apply] using
              (hY_bound n (eulerGridFloor (h_n n) s) hχs).trans (le_max_left C_bound 0)
          have hd := mul_le_mul_of_nonneg_left hc K.coe_nonneg
          dsimp only [M_drift]; linarith
        calc (s - eulerGridFloor (h_n n) s) * ‖φ₁ (Y (eulerGridFloor (h_n n) s) ())‖
            ≤ h_n n * M_drift := mul_le_mul hdt_le h1 (norm_nonneg _) hhn_pos.le
          _ ≤ (ε / (2 * C_err * M_drift)) * M_drift :=
              mul_le_mul_of_nonneg_right (hhn_lt.le.trans (min_le_right _ _)) hM_drift_pos.le
          _ = ε / (2 * C_err) := by field_simp [hM_drift_pos.ne']
      have hnoise : ‖Matrix.toEuclideanLin B (w s - w (eulerGridFloor (h_n n) s))‖ ≤
          ε / (2 * C_err) := by
        have hdist : dist s (eulerGridFloor (h_n n) s) < δ := by
          rw [Real.dist_eq, abs_of_nonneg hdt_nn]
          exact hdt_le.trans_lt (hhn_lt.trans_le (min_le_left _ _))
        simpa [Bw, dist_eq_norm, map_sub] using (hδ s hs (eulerGridFloor (h_n n) s) hχs hdist).le
      have htri := norm_add_le
        ((s - eulerGridFloor (h_n n) s) • φ₁ (Y (eulerGridFloor (h_n n) s) ()))
        (Matrix.toEuclideanLin B (w s - w (eulerGridFloor (h_n n) s)))
      have hhalf : ε / (2 * C_err) + ε / (2 * C_err) = ε / C_err := by field_simp; ring
      linarith
    have hint_le : ∫ s in (0 : ℝ)..t, ‖Y s () - Y (eulerGridFloor (h_n n) s) ()‖ ≤
        t * (ε / C_err) := by
      have hcontY : ContinuousOn (fun s ↦ Y s ()) (Icc 0 t) := hY.continuousOn_path ()
      have h2 : IntervalIntegrable (fun s ↦ Y (eulerGridFloor (h_n n) s) ()) volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
        have hpi : Measurable ((Icc 0 t).piecewise (fun s ↦ Y s ()) 0) :=
          hcontY.measurable_piecewise continuousOn_const measurableSet_Icc
        obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontY
        refine IntegrableOn.of_bound measure_Ioc_lt_top
          ((hpi.comp (measurable_eulerGridFloor (h_n n))).aestronglyMeasurable.congr <|
            (ae_restrict_mem measurableSet_Ioc).mono fun q hq ↦
              Set.piecewise_eq_of_mem _ _ _
                ⟨eulerGridFloor_nonneg _ _, (eulerGridFloor_le _ hq.1.le).trans hq.2⟩)
          |My| ((ae_restrict_mem measurableSet_Ioc).mono fun q hq ↦
            (hMy _ ⟨eulerGridFloor_nonneg _ _,
              (eulerGridFloor_le _ hq.1.le).trans hq.2⟩).trans (le_abs_self _))
      calc ∫ s in (0 : ℝ)..t, ‖Y s () - Y (eulerGridFloor (h_n n) s) ()‖
          ≤ ∫ _s in (0 : ℝ)..t, (ε / C_err) :=
            intervalIntegral.integral_mono_on ht
              ((hcontY.intervalIntegrable_of_Icc ht).sub h2).norm intervalIntegrable_const hstep_le
        _ = t * (ε / C_err) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [dist_comm, dist_eq_norm, ← eulerProcess_apply (h := h_n n) (f₁ := φ₁) (B := B)
      (W := fun r (_ : Unit) ↦ w r) (x := x) (t := t) (ω := ())]
    have hbound_tot : ‖X t () - Y t ()‖ ≤ (Real.exp (K * t) * K * t) * (ε / C_err) := by
      have h1 := mul_le_mul_of_nonneg_left hint_le
        (mul_nonneg (Real.exp_pos (K * t)).le K.coe_nonneg)
      linarith
    have hfrac : (Real.exp (K * t) * K * t) / C_err < 1 := by
      rw [div_lt_one hC_err_pos]; dsimp only [C_err]; linarith
    calc ‖X t () - Y t ()‖ ≤ (Real.exp (K * t) * K * t) * (ε / C_err) := hbound_tot
      _ = ((Real.exp (K * t) * K * t) / C_err) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right hfrac hε
      _ = ε := one_mul ε
  classical
  let F : Euc(d) → (ℝ≥0 → Euc(d)) → Euc(d) := fun x f ↦
    if ∃ v : Euc(d), Tendsto (fun n ↦ Fn n (x, f)) atTop (𝓝 v) then
      limUnder atTop (fun n ↦ Fn n (x, f))
    else 0
  have hFn_lim : Tendsto (fun n (p : Euc(d) × (ℝ≥0 → Euc(d))) ↦
      if ∃ v : Euc(d), Tendsto (fun m ↦ Fn m p) atTop (𝓝 v) then Fn n p else 0)
      atTop (𝓝 (Function.uncurry F)) := by
    rw [tendsto_pi_nhds]
    rintro ⟨x, f⟩
    by_cases hp : ∃ v : Euc(d), Tendsto (fun m ↦ Fn m (x, f)) atTop (𝓝 v)
    · have hval : Function.uncurry F (x, f) = limUnder atTop (fun m ↦ Fn m (x, f)) := by
        simp only [Function.uncurry_apply_pair, F, hp, ite_true]
      have hseq : (fun n ↦ if ∃ v : Euc(d), Tendsto (fun m ↦ Fn m (x, f)) atTop (𝓝 v) then
          Fn n (x, f) else 0) = fun n ↦ Fn n (x, f) := funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦
          (h hp).elim
      obtain ⟨v, hv⟩ := hp
      rw [hval, hv.limUnder_eq, hseq]
      exact hv
    · have hval : Function.uncurry F (x, f) = 0 := by
        simp only [Function.uncurry_apply_pair, F, hp, ite_false]
      rw [hval]
      simpa only [hp, ite_false] using tendsto_const_nhds
  have hset_meas : MeasurableSet {p : Euc(d) × (ℝ≥0 → Euc(d)) |
      ∃ v : Euc(d), Tendsto (fun m ↦ Fn m p) atTop (𝓝 v)} := by
    have hcauchy : {p : Euc(d) × (ℝ≥0 → Euc(d)) |
        ∃ v : Euc(d), Tendsto (fun m ↦ Fn m p) atTop (𝓝 v)} =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ n : ℕ,
          if m ≥ N ∧ n ≥ N then
            {p | dist (Fn m p) (Fn n p) ≤ (1 : ℝ) / ((k : ℝ) + 1)}
          else univ := by
      ext p; simp only [mem_ofPred, mem_iInter, mem_iUnion]
      constructor
      · rintro ⟨v, hv⟩ k
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv ((1 / ((k : ℝ) + 1)) / 2) (by positivity)
        refine ⟨N, fun m n ↦ ?_⟩
        split_ifs with hmn
        · rw [mem_ofPred]
          have hd1 := hN m hmn.1
          have hd2 := hN n hmn.2
          rw [dist_comm] at hd2
          linarith [dist_triangle (Fn m p) v (Fn n p)]
        · exact mem_univ p
      · intro hc
        refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
        have hle : 1 / ((k : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          linarith [(div_lt_iff₀ hε).mp hk]
        obtain ⟨N, hN⟩ := hc k
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hmem := hN m n
        rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hm, hn⟩).elim, mem_ofPred] at hmem
        exact hmem.trans_lt hle
    rw [hcauchy]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun n ↦ ?_
    split_ifs
    · exact measurableSet_le ((hFn_meas m).dist (hFn_meas n)) measurable_const
    · exact MeasurableSet.univ
  have hF_meas : Measurable (Function.uncurry F) :=
    measurable_of_tendsto_metrizable
      (fun n ↦ Measurable.ite hset_meas (hFn_meas n) measurable_const) hFn_lim
  refine ⟨F, hF_meas, fun x w hw0 hw ↦ ?_⟩
  have hex : ∃ v : Euc(d), Tendsto (fun n ↦ Fn n (x, fun s : ℝ≥0 ↦ w s)) atTop (𝓝 v) :=
    ⟨_, hconv x w hw0 hw⟩
  simp only [F, hex, ite_true, (hconv x w hw0 hw).limUnder_eq]

/-- Measurability of `(x, a) ↦ pathwiseFlow φ₁ (B W a) x t` for `t ≥ 0`. -/
theorem IsStandardBrownianVec.measurable_uncurry_pathwiseFlow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    (B : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun p : Euc(d) × Ω ↦
      pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s p.2)) p.1 t) := by
  obtain ⟨F, hF_meas, hF_eq⟩ := measurable_pathwiseFlow_of_nonneg hφ₁ B ht
  have heq : (fun p : Euc(d) × Ω ↦
      pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s p.2)) p.1 t) =
      fun p : Euc(d) × Ω ↦ Function.uncurry F (p.1, fun s : ℝ≥0 ↦ W s p.2) :=
    funext fun p ↦ hF_eq p.1 (fun s ↦ W s p.2) (hW.init_zero p.2) (hW.continuous_path p.2)
  rw [heq]
  exact hF_meas.comp (measurable_fst.prodMk
    ((measurable_pi_iff.mpr fun s : ℝ≥0 ↦ hW.measurable_eval s).comp measurable_snd))

/-- Measurability of `a ↦ pathwiseFlow φ₁ (B W a) x t` for `t ≥ 0`. -/
theorem IsStandardBrownianVec.measurable_pathwiseFlow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    (B : Matrix (Fin d) (Fin d) ℝ) (x : Euc(d)) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun a ↦ pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) x t) :=
  (IsStandardBrownianVec.measurable_uncurry_pathwiseFlow hW hφ₁ B ht).comp
    (measurable_const.prodMk measurable_id)

/-- **Law-independence of the pathwise flow expectation**: for any two standard `d`-dimensional
Brownian motions `(W₁, P₁)` and `(W₂, P₂)`, any measurable `φ₀ : ℝ^d → ℝ`, any globally Lipschitz
`φ₁`, any matrix `B`, any `x`, and any `t ≥ 0`,
`∫ a, φ₀ (pathwiseFlow φ₁ (B W₁ a) x t) ∂P₁ = ∫ a, φ₀ (pathwiseFlow φ₁ (B W₂ a) x t) ∂P₂`. -/
theorem IsStandardBrownianVec.integral_pathwiseFlow_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {W₁ : ℝ → Ω₁ → Euc(d)} {W₂ : ℝ → Ω₂ → Euc(d)}
    (hW₁ : IsStandardBrownianVec W₁ P₁) (hW₂ : IsStandardBrownianVec W₂ P₂)
    {φ₀ : Euc(d) → ℝ} (hφ₀ : Measurable φ₀) {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0}
    (hφ₁ : LipschitzWith K φ₁) (B : Matrix (Fin d) (Fin d) ℝ) (x : Euc(d)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ a, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W₁ s a)) x t) ∂P₁ =
      ∫ a, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W₂ s a)) x t) ∂P₂ := by
  obtain ⟨F, hF_meas, hF_eq⟩ := measurable_pathwiseFlow_of_nonneg hφ₁ B ht
  have heq₁ : (fun a ↦ φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W₁ s a)) x t)) =
      fun a ↦ φ₀ (F x (fun s : ℝ≥0 ↦ W₁ s a)) :=
    funext fun a ↦ congrArg φ₀ (hF_eq x _ (hW₁.init_zero a) (hW₁.continuous_path a))
  have heq₂ : (fun a ↦ φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W₂ s a)) x t)) =
      fun a ↦ φ₀ (F x (fun s : ℝ≥0 ↦ W₂ s a)) :=
    funext fun a ↦ congrArg φ₀ (hF_eq x _ (hW₂.init_zero a) (hW₂.continuous_path a))
  rw [heq₁, heq₂]
  have hFx_meas : Measurable (fun f : ℝ≥0 → Euc(d) ↦ φ₀ (F x f)) :=
    hφ₀.comp (hF_meas.comp (measurable_const.prodMk measurable_id))
  exact ((hW₁.identDistrib_nonneg hW₂).comp hFx_meas).integral_eq

/-- Concatenation of two independent standard Brownian motions at time `h ≥ 0` is a standard
`d`-dimensional Brownian motion on the product probability space `Ω₁ × Ω₂`. -/
private lemma isStandardBrownianVec_concat {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {W₁ : ℝ → Ω₁ → Euc(d)} {W₂ : ℝ → Ω₂ → Euc(d)}
    (hW₁ : IsStandardBrownianVec W₁ P₁) (hW₂ : IsStandardBrownianVec W₂ P₂)
    {h : ℝ} (hh : 0 ≤ h) :
    IsStandardBrownianVec
      (fun t (p : Ω₁ × Ω₂) ↦ if t ≤ h then W₁ t p.1 else W₁ h p.1 + W₂ (t - h) p.2)
      (P₁.prod P₂) := by
  have : IsProbabilityMeasure P₁ := hW₁.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hW₂.isProbabilityMeasure
  let Wc : ℝ → Ω₁ × Ω₂ → Euc(d) :=
    fun t p ↦ if t ≤ h then W₁ t p.1 else W₁ h p.1 + W₂ (t - h) p.2
  refine ⟨fun p ↦ by simp [hh, hW₁.init_zero], fun p ↦ ?_, fun t ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hjoin : (fun t ↦ Wc t p) =
        fun t ↦ W₁ (min t h) p.1 + W₂ (max (t - h) 0) p.2 := funext fun t ↦ by
      dsimp only [Wc]
      split_ifs with ht
      · rw [min_eq_left ht, max_eq_right (sub_nonpos.mpr ht), hW₂.init_zero, add_zero]
      · push Not at ht
        rw [min_eq_right ht.le, max_eq_left (sub_nonneg.mpr ht.le)]
    rw [hjoin]
    exact ((hW₁.continuous_path p.1).comp (continuous_id.min continuous_const)).add
      ((hW₂.continuous_path p.2).comp ((continuous_id.sub continuous_const).max continuous_const))
  · by_cases ht : t ≤ h
    · have heq : (fun p : Ω₁ × Ω₂ ↦ if t ≤ h then W₁ t p.1 else W₁ h p.1 + W₂ (t - h) p.2) =
          fun p ↦ W₁ t p.1 := funext fun _ ↦ by simp [ht]
      rw [heq]; exact (hW₁.measurable_eval t).comp measurable_fst
    · have heq : (fun p : Ω₁ × Ω₂ ↦ if t ≤ h then W₁ t p.1 else W₁ h p.1 + W₂ (t - h) p.2) =
          fun p ↦ W₁ h p.1 + W₂ (t - h) p.2 := funext fun _ ↦ by simp [ht]
      rw [heq]
      exact ((hW₁.measurable_eval h).comp measurable_fst).add
        ((hW₂.measurable_eval (t - h)).comp measurable_snd)
  · let h' : ℝ≥0 := ⟨h, hh⟩
    let B₁ : ℝ≥0 → Ω₁ × Ω₂ → ℝ := fun t p ↦ W₁ t p.1 i
    let B₂ : ℝ≥0 → Ω₁ × Ω₂ → ℝ := fun t p ↦ W₂ t p.2 i
    have hfst : HasLaw (Prod.fst : Ω₁ × Ω₂ → Ω₁) P₁ (P₁.prod P₂) :=
      (MeasureTheory.measurePreserving_fst (μ := P₁) (ν := P₂)).hasLaw
    have hsnd : HasLaw (Prod.snd : Ω₁ × Ω₂ → Ω₂) P₂ (P₁.prod P₂) :=
      (MeasureTheory.measurePreserving_snd (μ := P₁) (ν := P₂)).hasLaw
    have hB₁ : IsPreBrownianReal B₁ (P₁.prod P₂) :=
      ⟨fun I ↦ ((hW₁.coord_preBrownian i).hasLaw I).fun_comp hfst⟩
    have hB₂ : IsPreBrownianReal B₂ (P₁.prod P₂) :=
      ⟨fun I ↦ ((hW₂.coord_preBrownian i).hasLaw I).fun_comp hsnd⟩
    have hBc_eq : (fun (t : ℝ≥0) p ↦ Wc t p i) =
        fun (t : ℝ≥0) p ↦ B₁ (min t h') p + B₂ (t - h') p := funext fun t ↦ funext fun p ↦ by
      dsimp only [Wc, B₁, B₂]
      split_ifs with ht
      · have hle : t ≤ h' := ht
        rw [min_eq_left hle, tsub_eq_zero_of_le hle, NNReal.coe_zero, hW₂.init_zero]
        simp
      · push Not at ht
        have hlt : h' < t := ht
        have hsub : ((t - h' : ℝ≥0) : ℝ) = (t : ℝ) - h := NNReal.coe_sub hlt.le
        rw [min_eq_right hlt.le, hsub]; rfl
    rw [hBc_eq]
    have hgp : IsGaussianProcess (fun (t : ℝ≥0) p ↦ B₁ (min t h') p + B₂ (t - h') p)
        (P₁.prod P₂) := by
      refine ⟨fun I ↦ ?_⟩
      let J₁ : Finset ℝ≥0 := I.image fun t ↦ min t h'
      let L₁ : (J₁ → ℝ) →ₗ[ℝ] (I → ℝ) :=
        { toFun := fun f t ↦ f ⟨min t.val h', Finset.mem_image_of_mem _ t.property⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have h1 : HasGaussianLaw (fun p (t : I) ↦ B₁ (min t.val h') p) (P₁.prod P₂) :=
        (hB₁.isGaussianProcess.hasGaussianLaw J₁).map_fun L₁.toContinuousLinearMap
      let J₂ : Finset ℝ≥0 := I.image fun t ↦ t - h'
      let L₂ : (J₂ → ℝ) →ₗ[ℝ] (I → ℝ) :=
        { toFun := fun f t ↦ f ⟨t.val - h', Finset.mem_image_of_mem _ t.property⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have h2 : HasGaussianLaw (fun p (t : I) ↦ B₂ (t.val - h') p) (P₁.prod P₂) :=
        (hB₂.isGaussianProcess.hasGaussianLaw J₂).map_fun L₂.toContinuousLinearMap
      have hm_1 : Measurable (fun a₁ (t : I) ↦ W₁ ((min t.val h' : ℝ≥0) : ℝ) a₁ i) :=
        measurable_pi_iff.mpr fun t ↦
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
            (hW₁.measurable_eval ((min t.val h' : ℝ≥0) : ℝ))
      have hm_2 : Measurable (fun a₂ (t : I) ↦ W₂ ((t.val - h' : ℝ≥0) : ℝ) a₂ i) :=
        measurable_pi_iff.mpr fun t ↦
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
            (hW₂.measurable_eval ((t.val - h' : ℝ≥0) : ℝ))
      have hind : IndepFun (fun p : Ω₁ × Ω₂ ↦ fun t : I ↦ B₁ (min t.val h') p)
          (fun p : Ω₁ × Ω₂ ↦ fun t : I ↦ B₂ (t.val - h') p) (P₁.prod P₂) :=
        indepFun_prod (μ := P₁) (ν := P₂) hm_1 hm_2
      exact (iIndepFun.hasGaussianLaw_fun_add h1 h2 hind).congr
        (.of_forall fun p ↦ by ext t; rfl)
    refine hgp.isPreBrownianReal_of_covariance (fun t ↦ ?_) (fun s t hst ↦ ?_)
    · change ∫ p, (B₁ (min t h') p + B₂ (t - h') p) ∂(P₁.prod P₂) = 0
      rw [integral_add (hB₁.integrable_eval _) (hB₂.integrable_eval _),
        hB₁.integral_eval, hB₂.integral_eval, add_zero]
    · have hind : ∀ u v : ℝ≥0, IndepFun (B₁ u) (B₂ v) (P₁.prod P₂) := fun u v ↦
        indepFun_prod (μ := P₁) (ν := P₂)
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW₁.measurable_eval u))
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW₂.measurable_eval v))
      have hm1 : ∀ u, MemLp (B₁ u) 2 (P₁.prod P₂) := fun u ↦
        (hB₁.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
      have hm2 : ∀ u, MemLp (B₂ u) 2 (P₁.prod P₂) := fun u ↦
        (hB₂.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
      change cov[B₁ (min s h') + B₂ (s - h'), B₁ (min t h') + B₂ (t - h'); P₁.prod P₂] = (s : ℝ)
      rw [covariance_add_left (hm1 _) (hm2 _) ((hm1 _).add (hm2 _)),
        covariance_add_right (hm1 _) (hm1 _) (hm2 _),
        covariance_add_right (hm2 _) (hm1 _) (hm2 _),
        (hind _ _).covariance_eq_zero (hm1 _) (hm2 _),
        (hind _ _).symm.covariance_eq_zero (hm2 _) (hm1 _),
        add_zero, zero_add, hB₁.covariance_eval, hB₂.covariance_eval,
        min_eq_left (min_le_min_right h' hst), min_eq_left (tsub_le_tsub_right hst h')]
      rcases le_total s h' with hs | hs
      · simp [min_eq_left hs, tsub_eq_zero_of_le hs]
      · simp [min_eq_right hs, NNReal.coe_sub hs]
  · have hc1 : ∀ i : Fin d, Measurable (fun a₁ (t : ℝ≥0) ↦ W₁ t a₁ i) := fun i ↦
      measurable_pi_iff.mpr fun t ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW₁.measurable_eval t)
    have hc2 : ∀ i : Fin d, Measurable (fun a₂ (t : ℝ≥0) ↦ W₂ t a₂ i) := fun i ↦
      measurable_pi_iff.mpr fun t ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW₂.measurable_eval t)
    let h' : ℝ≥0 := ⟨h, hh⟩
    let ψ : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) :=
      fun fg t ↦ if (t : ℝ) ≤ h then fg.1 t else fg.1 h' + fg.2 (t - h')
    have hψ_meas : Measurable ψ := measurable_pi_iff.mpr fun t ↦ by
      dsimp only [ψ]
      by_cases ht : (t : ℝ) ≤ h
      · have heq : (fun fg : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦
            if (t : ℝ) ≤ h then fg.1 t else fg.1 h' + fg.2 (t - h')) = fun fg ↦ fg.1 t :=
          funext fun _ ↦ by simp [ht]
        rw [heq]; exact (measurable_pi_apply t).comp measurable_fst
      · have heq : (fun fg : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦
            if (t : ℝ) ≤ h then fg.1 t else fg.1 h' + fg.2 (t - h')) =
            fun fg ↦ fg.1 h' + fg.2 (t - h') :=
          funext fun _ ↦ by simp [ht]
        rw [heq]
        exact ((measurable_pi_apply h').comp measurable_fst).add
          ((measurable_pi_apply (t - h')).comp measurable_snd)
    have hpair_meas : ∀ i : Fin d, Measurable (fun p : Ω₁ × Ω₂ ↦
        ((fun (t : ℝ≥0) ↦ W₁ t p.1 i), (fun (t : ℝ≥0) ↦ W₂ t p.2 i))) := fun i ↦
      ((hc1 i).comp measurable_fst).prodMk ((hc2 i).comp measurable_snd)
    have hpair_indep :
        iIndepFun (fun (i : Fin d) (p : Ω₁ × Ω₂) ↦
          ((fun (t : ℝ≥0) ↦ W₁ t p.1 i), (fun (t : ℝ≥0) ↦ W₂ t p.2 i))) (P₁.prod P₂) := by
      rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hpair_meas i).aemeasurable]
      let e := MeasurableEquiv.arrowProdEquivProdArrow (ℝ≥0 → ℝ) (ℝ≥0 → ℝ) (Fin d)
      have hfactor : (fun p : Ω₁ × Ω₂ ↦ fun i : Fin d ↦
          ((fun (t : ℝ≥0) ↦ W₁ t p.1 i), (fun (t : ℝ≥0) ↦ W₂ t p.2 i))) =
          e.symm ∘ Prod.map (fun a₁ i (t : ℝ≥0) ↦ W₁ t a₁ i)
            (fun a₂ i (t : ℝ≥0) ↦ W₂ t a₂ i) := rfl
      rw [hfactor, ← Measure.map_map e.symm.measurable
          ((measurable_pi_iff.mpr hc1).prodMap (measurable_pi_iff.mpr hc2)),
        ← Measure.map_prod_map _ _ (measurable_pi_iff.mpr hc1) (measurable_pi_iff.mpr hc2),
        hW₁.coord_indep.map_fun_eq_pi_map fun i ↦ (hc1 i).aemeasurable,
        hW₂.coord_indep.map_fun_eq_pi_map fun i ↦ (hc2 i).aemeasurable]
      have hmp := measurePreserving_arrowProdEquivProdArrow (ℝ≥0 → ℝ) (ℝ≥0 → ℝ) (Fin d)
        (fun i ↦ P₁.map (fun a₁ (t : ℝ≥0) ↦ W₁ t a₁ i))
        (fun i ↦ P₂.map (fun a₂ (t : ℝ≥0) ↦ W₂ t a₂ i))
      rw [hmp.symm.map_eq]
      congr 1; funext i
      rw [Measure.map_prod_map _ _ (hc1 i) (hc2 i)]
      rfl
    have heq_fn : (fun (i : Fin d) (p : Ω₁ × Ω₂) (t : ℝ≥0) ↦ Wc t p i) =
        fun i p ↦ ψ ((fun (t : ℝ≥0) ↦ W₁ t p.1 i), (fun (t : ℝ≥0) ↦ W₂ t p.2 i)) := by
      ext i p t
      dsimp only [Wc, ψ]
      split_ifs with ht
      · rfl
      · push Not at ht
        have hsub : ((t - h' : ℝ≥0) : ℝ) = (t : ℝ) - h := NNReal.coe_sub ht.le
        rw [hsub]; rfl
    rw [heq_fn]
    exact hpair_indep.comp (fun _ ↦ ψ) (fun _ ↦ hψ_meas)

/-- **Chapman–Kolmogorov semigroup identity**: for bounded measurable `φ₀ : ℝ^d → ℝ`, globally
Lipschitz `φ₁`, matrix `B`, standard Brownian motion `(W, P)`, `h ≥ 0`, `t ≥ 0`, and `x ∈ ℝ^d`,
`∫ a, φ₀ (pathwiseFlow φ₁ (B W a) x (h + t)) ∂P =`
`∫ a₁, (∫ a₂, φ₀ (pathwiseFlow φ₁ (B W a₂) (pathwiseFlow φ₁ (B W a₁) x h) t) ∂P) ∂P`. -/
theorem IsStandardBrownianVec.integral_pathwiseFlow_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {φ₀ : Euc(d) → ℝ} (hφ₀_meas : Measurable φ₀) {M₀ : ℝ} (hφ₀_bd : ∀ y, |φ₀ y| ≤ M₀)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    (B : Matrix (Fin d) (Fin d) ℝ) (x : Euc(d)) {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) :
    ∫ a, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) x (h + t)) ∂P =
      ∫ a₁, (∫ a₂, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a₂))
        (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a₁)) x h) t) ∂P) ∂P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let Wc : ℝ → Ω × Ω → Euc(d) :=
    fun s p ↦ if s ≤ h then W s p.1 else W h p.1 + W (s - h) p.2
  have hWc : IsStandardBrownianVec Wc (P.prod P) := isStandardBrownianVec_concat hW hW hh
  rw [hW.integral_pathwiseFlow_eq hWc hφ₀_meas hφ₁ B x (add_nonneg hh ht)]
  have hcocycle : ∀ p : Ω × Ω,
      pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (Wc s p)) x (h + t) =
        pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s p.2))
          (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s p.1)) x h) t := by
    intro p
    have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (Wc s p)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hWc.continuous_path p)
    rw [pathwiseFlow_add hφ₁ hBw x h t]
    have hfirst : pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (Wc s p)) x h =
        pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s p.1)) x h := by
      have hsol₁ : SolvesAdditiveIntegralEqOn h φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s p.1)) x
          (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (Wc s p)) x) := by
        rw [solvesAdditiveIntegralEqOn_iff]
        exact ⟨(continuous_pathwiseFlow φ₁ hBw x).continuousOn, fun s hs ↦ by
          simpa [Wc, hs.2, hh, hW.init_zero] using pathwiseFlow_eq_integral hφ₁ hBw x s⟩
      exact eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn hφ₁
        ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path p.1))
        hsol₁ ⟨hh, le_rfl⟩
    rw [hfirst]
    set z := pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s p.1)) x h
    have hBw₂ : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s p.2)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path p.2)
    have hshift : ∀ s ≥ 0, Matrix.toEuclideanLin B (Wc (h + s) p) -
        Matrix.toEuclideanLin B (Wc h p) = Matrix.toEuclideanLin B (W s p.2) := fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · simp [hW.init_zero]
      · have hnot : ¬ (h + s ≤ h) := by linarith
        simp [Wc, hnot, map_add]
    have hBw_sh : Continuous (fun s ↦ Matrix.toEuclideanLin B (Wc (h + s) p) -
        Matrix.toEuclideanLin B (Wc h p)) :=
      (hBw.comp (continuous_const.add continuous_id)).sub continuous_const
    have hsol₂ : SolvesAdditiveIntegralEqOn t φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s p.2)) z
        (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (Wc (h + s) p) -
          Matrix.toEuclideanLin B (Wc h p)) z) := by
      rw [solvesAdditiveIntegralEqOn_iff]
      exact ⟨(continuous_pathwiseFlow φ₁ hBw_sh z).continuousOn, fun s hs ↦ by
        simpa [hshift s hs.1, hW.init_zero] using pathwiseFlow_eq_integral hφ₁ hBw_sh z s⟩
    exact eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn hφ₁ hBw₂ hsol₂ ⟨ht, le_rfl⟩
  simp_rw [hcocycle]
  have hmeas_prod : Measurable (fun p : Ω × Ω ↦
      φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s p.2))
        (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s p.1)) x h) t)) :=
    hφ₀_meas.comp ((IsStandardBrownianVec.measurable_uncurry_pathwiseFlow hW hφ₁ B ht).comp
      (((IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x hh).comp measurable_fst).prodMk
        measurable_snd))
  exact integral_prod _ (Integrable.of_bound hmeas_prod.aestronglyMeasurable M₀
    (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hφ₀_bd _))

end BrownianLawAndSemigroup

/-! ### Section 3: Space-time continuity, `C²` spatial regularity, and uniform gradient bounds -/

section SmoothRegularity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
  {W : ℝ → Ω → Euc(d)}

/-- Basis expansion `v = ∑ i, (v i) • EuclideanSpace.single i 1` in `EuclideanSpace ℝ (Fin d)`. -/
theorem euclideanSpace_eq_sum_single (v : Euc(d)) :
    v = ∑ i : Fin d, (v i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Space-time continuity of `(t, x) ↦ ∫ a, φ₀ (pathwiseFlow φ₁ (B W a) x t) ∂P` on `[0, ∞) × ℝ^d`
for bounded continuous `φ₀` and globally Lipschitz `φ₁`. -/
theorem IsStandardBrownianVec.continuous_uncurry_integral_pathwiseFlow
    (hW : IsStandardBrownianVec W P) {φ₀ : Euc(d) → ℝ} (hφ₀ : Continuous φ₀) {M₀ : ℝ}
    (hφ₀_bd : ∀ y, |φ₀ y| ≤ M₀) {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    ContinuousOn (fun p : ℝ × Euc(d) ↦
      ∫ a, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) p.2 p.1) ∂P)
      (Ici 0 ×ˢ univ) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_dominated (bound := fun _ ↦ M₀)
    (fun p ↦ (hφ₀.measurable.comp
      (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B p.val.2
          p.property.1)).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hφ₀_bd _)
    (integrable_const M₀) (.of_forall fun a ↦ ?_)
  have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
  exact hφ₀.comp ((continuous_uncurry_pathwiseFlow hφ₁ hBw).comp
    ((continuous_snd.comp continuous_subtypeVal).prodMk
      (continuous_fst.comp continuous_subtypeVal)))

/-- Pointwise second Fréchet derivative chain rule
`D²(g ∘ f)(x)(u, w) = D²g(f x)(Df(x) u, Df(x) w) + Dg(f x)(D²f(x)(u, w))`. -/
theorem fderiv_fderiv_comp_apply {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E} (hg : ContDiffAt ℝ 2 g (f x)) (hf : ContDiffAt ℝ 2 f x)
    (u w : E) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) x u w =
      fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x u) (fderiv ℝ f x w) +
        fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x u w) := by
  have hfd_f : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hfd_df : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd_dg : DifferentiableAt ℝ (fderiv ℝ g) (f x) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp_eq : (fun y ↦ fderiv ℝ (g ∘ f) y w) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ g (f y) (fderiv ℝ f y w) := by
    filter_upwards [hf.eventually (by simp),
      hfd_f.continuousAt.eventually (hg.eventually (by simp))] with y hyf hyg
    rw [fderiv_comp y (hyg.differentiableAt (by norm_num)) (hyf.differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply]
  have h1 : HasFDerivAt (fun y ↦ fderiv ℝ g (f y))
      ((fderiv ℝ (fderiv ℝ g) (f x)).comp (fderiv ℝ f x)) x :=
    hfd_dg.hasFDerivAt.comp x hfd_f.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ fderiv ℝ f y w)
      ((ContinuousLinearMap.apply ℝ F w).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp x hfd_df.hasFDerivAt
  have hbilin := h1.clm_apply h2
  have hlhs : HasFDerivAt (fun y ↦ fderiv ℝ (g ∘ f) y w)
      ((ContinuousLinearMap.apply ℝ G w).comp (fderiv ℝ (fderiv ℝ (g ∘ f)) x)) x :=
    (ContinuousLinearMap.apply ℝ G w).hasFDerivAt.comp x
      (((hg.comp x hf).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt
  have heq := (hbilin.congr_of_eventuallyEq hcomp_eq).unique hlhs
  have happ := congrArg (fun L : E →L[ℝ] G ↦ L u) heq
  simpa [ContinuousLinearMap.comp_apply, add_comm] using happ.symm

/-- Pointwise second Fréchet derivative chain-rule norm bound
`‖D²(g ∘ f)(x)‖ ≤ ‖D²g(f x)‖ * ‖Df(x)‖^2 + ‖Dg(f x)‖ * ‖D²f(x)‖`. -/
theorem norm_iteratedFDeriv_two_comp_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E} (hg : ContDiffAt ℝ 2 g (f x)) (hf : ContDiffAt ℝ 2 f x) :
    ‖iteratedFDeriv ℝ 2 (g ∘ f) x‖ ≤
      ‖iteratedFDeriv ℝ 2 g (f x)‖ * ‖fderiv ℝ f x‖ ^ 2 +
        ‖fderiv ℝ g (f x)‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  rw [Fin.prod_univ_two fun i ↦ ‖m i‖, iteratedFDeriv_two_apply,
    fderiv_fderiv_comp_apply hg hf (m 0) (m 1)]
  have hterm1 : ‖(fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x (m 0))) (fderiv ℝ f x (m 1))‖ ≤
      ‖iteratedFDeriv ℝ 2 g (f x)‖ * ‖fderiv ℝ f x‖ ^ 2 * (‖m 0‖ * ‖m 1‖) := by
    have hiter : (fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x (m 0))) (fderiv ℝ f x (m 1)) =
        iteratedFDeriv ℝ 2 g (f x) ![fderiv ℝ f x (m 0), fderiv ℝ f x (m 1)] := by
      simp [iteratedFDeriv_two_apply]
    rw [hiter]
    calc ‖iteratedFDeriv ℝ 2 g (f x) ![fderiv ℝ f x (m 0), fderiv ℝ f x (m 1)]‖
        ≤ ‖iteratedFDeriv ℝ 2 g (f x)‖ * (‖fderiv ℝ f x (m 0)‖ * ‖fderiv ℝ f x (m 1)‖) := by
          simpa [Fin.prod_univ_two] using
            (iteratedFDeriv ℝ 2 g (f x)).le_opNorm ![fderiv ℝ f x (m 0), fderiv ℝ f x (m 1)]
      _ ≤ ‖iteratedFDeriv ℝ 2 g (f x)‖ *
            ((‖fderiv ℝ f x‖ * ‖m 0‖) * (‖fderiv ℝ f x‖ * ‖m 1‖)) := by
          gcongr <;> exact (fderiv ℝ f x).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 2 g (f x)‖ * ‖fderiv ℝ f x‖ ^ 2 * (‖m 0‖ * ‖m 1‖) := by ring
  have hterm2 : ‖fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x (m 0) (m 1))‖ ≤
      ‖fderiv ℝ g (f x)‖ * ‖iteratedFDeriv ℝ 2 f x‖ * (‖m 0‖ * ‖m 1‖) := by
    have hiter : fderiv ℝ (fderiv ℝ f) x (m 0) (m 1) = iteratedFDeriv ℝ 2 f x m := by
      rw [iteratedFDeriv_two_apply]
    rw [hiter]
    calc ‖fderiv ℝ g (f x) (iteratedFDeriv ℝ 2 f x m)‖
        ≤ ‖fderiv ℝ g (f x)‖ * ‖iteratedFDeriv ℝ 2 f x m‖ := (fderiv ℝ g (f x)).le_opNorm _
      _ ≤ ‖fderiv ℝ g (f x)‖ * (‖iteratedFDeriv ℝ 2 f x‖ * (‖m 0‖ * ‖m 1‖)) := by
          gcongr; simpa [Fin.prod_univ_two] using (iteratedFDeriv ℝ 2 f x).le_opNorm m
      _ = ‖fderiv ℝ g (f x)‖ * ‖iteratedFDeriv ℝ 2 f x‖ * (‖m 0‖ * ‖m 1‖) := by ring
  exact (norm_add_le _ _).trans (by linarith)

/-- Strong measurability of `a ↦ D_x (φ₀ ∘ Φ_t(·, a))(x)` for `C¹` `φ₀` and `C¹` Lipschitz `φ₁`. -/
theorem IsStandardBrownianVec.aestronglyMeasurable_fderiv_comp_pathwiseFlow
    (hW : IsStandardBrownianVec W P) {φ₀ : Euc(d) → ℝ} (hφ₀_c1 : ContDiff ℝ 1 φ₀)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁) (hφ₁_c1 : ContDiff ℝ 1 φ₁)
    (B : Matrix (Fin d) (Fin d) ℝ) (x : Euc(d)) {t : ℝ} (ht : 0 ≤ t) :
    AEStronglyMeasurable
      (fun a ↦ fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t)) x) P := by
  let rebuild : (Fin d → ℝ) → (Euc(d) →L[ℝ] ℝ) :=
    fun v ↦ ∑ i : Fin d, (v i) • (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ)
  have hrebuild_cont : Continuous rebuild :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).smul continuous_const
  have hrebuild_eq : ∀ f : Euc(d) →L[ℝ] ℝ,
      rebuild (fun i ↦ f (EuclideanSpace.single i 1)) = f := fun f ↦ by
    ext y
    simp only [rebuild, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      PiLp.proj_apply, smul_eq_mul]
    conv_rhs => rw [euclideanSpace_eq_sum_single y, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hmeas_coord : ∀ i : Fin d, Measurable (fun a ↦
      fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t)) x (EuclideanSpace.single i 1)) := fun i ↦ by
    let e_i : Euc(d) := EuclideanSpace.single i 1
    let g_n : ℕ → Ω → ℝ := fun n a ↦
      ((n : ℝ) + 1) * (φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a))
          (x + (((n : ℝ) + 1)⁻¹) • e_i) t) -
        φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) x t))
    refine measurable_of_tendsto_metrizable (f := g_n) (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun a ↦ ?_)
    · exact measurable_const.mul
        ((hφ₀_c1.continuous.measurable.comp
          (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁_lip B _ ht)).sub
          (hφ₀_c1.continuous.measurable.comp
            (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁_lip B _ ht)))
    · have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
        (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
      let ψ : Euc(d) → ℝ := fun y ↦ φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t)
      have hdiff : DifferentiableAt ℝ ψ x :=
        (hφ₀_c1.comp (contDiff_pathwiseFlow_left (n := 0) hφ₁_lip hφ₁_c1 hBw t)).differentiable
          one_ne_zero x
      have h0 : x + (0 : ℝ) • e_i = x := by rw [zero_smul, add_zero]
      have hd0 : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • e_i) := h0.symm ▸ hdiff.hasFDerivAt
      have hdline : HasDerivAt (fun r : ℝ ↦ x + r • e_i) e_i 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_i).const_add x
      have hcomp : HasDerivAt (fun r : ℝ ↦ ψ (x + r • e_i)) (fderiv ℝ ψ x e_i) 0 :=
        HasFDerivAt.comp_hasDerivAt (l := ψ) (f := fun r : ℝ ↦ x + r • e_i) 0 hd0 hdline
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (.of_forall fun n ↦ inv_pos.mpr (by positivity))
      have hsl := hcomp.tendsto_slope_zero_right.comp hinv
      refine hsl.congr fun n ↦ ?_
      dsimp only [Function.comp_apply, g_n, ψ, e_i]
      rw [zero_add, inv_inv, smul_eq_mul, zero_smul, add_zero]
  have heq : (fun a ↦ fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t)) x) =
      rebuild ∘ (fun a (i : Fin d) ↦ fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t)) x (EuclideanSpace.single i 1)) :=
    funext fun a ↦ (hrebuild_eq _).symm
  rw [heq]
  exact (hrebuild_cont.measurable.comp (measurable_pi_iff.mpr hmeas_coord)).aestronglyMeasurable

/-- Strong measurability of `a ↦ D²_x (φ₀ ∘ Φ_t(·, a))(x)` for `C²` `φ₀` and `C²` Lipschitz `φ₁`. -/
theorem IsStandardBrownianVec.aestronglyMeasurable_fderiv_fderiv_comp_pathwiseFlow
    (hW : IsStandardBrownianVec W P) {φ₀ : Euc(d) → ℝ} (hφ₀_c2 : ContDiff ℝ 2 φ₀)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁) (hφ₁_c2 : ContDiff ℝ 2 φ₁)
    (B : Matrix (Fin d) (Fin d) ℝ) (x : Euc(d)) {t : ℝ} (ht : 0 ≤ t) :
    AEStronglyMeasurable
      (fun a ↦ fderiv ℝ (fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t))) x) P := by
  have hrebuild_eq : ∀ T : Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ,
      (∑ i : Fin d, (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ).smulRight
        (T (EuclideanSpace.single i 1))) = T := fun T ↦ by
    ext u v
    simp only [FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_apply, smul_eq_mul]
    conv_rhs => rw [euclideanSpace_eq_sum_single u, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_apply, smul_eq_mul]
  have hφ₀_c1 : ContDiff ℝ 1 φ₀ := hφ₀_c2.of_le one_le_two
  have hφ₁_c1 : ContDiff ℝ 1 φ₁ := hφ₁_c2.of_le one_le_two
  have hmeas_coord : ∀ i : Fin d, AEStronglyMeasurable (fun a ↦
      fderiv ℝ (fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t))) x (EuclideanSpace.single i 1)) P :=
    fun i ↦ by
      let e_i : Euc(d) := EuclideanSpace.single i 1
      let g_n : ℕ → Ω → (Euc(d) →L[ℝ] ℝ) := fun n a ↦
        ((n : ℝ) + 1) • (fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
            (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t)) (x + (((n : ℝ) + 1)⁻¹) • e_i) -
          fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
            (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t)) x)
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := g_n) (fun n ↦ ?_)
        (.of_forall fun a ↦ ?_)
      · have h1 := hW.aestronglyMeasurable_fderiv_comp_pathwiseFlow hφ₀_c1 hφ₁_lip hφ₁_c1 B
          (x + (((n : ℝ) + 1)⁻¹) • e_i) ht
        have h2 := hW.aestronglyMeasurable_fderiv_comp_pathwiseFlow hφ₀_c1 hφ₁_lip hφ₁_c1 B x ht
        exact (h1.sub h2).const_smul ((n : ℝ) + 1)
      · have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
          (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
        let ψ : Euc(d) → Euc(d) →L[ℝ] ℝ := fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t))
        have hc2 := hφ₀_c2.comp (contDiff_pathwiseFlow_left (n := 1) hφ₁_lip hφ₁_c2 hBw t)
        have hdiff : DifferentiableAt ℝ ψ x :=
          (hc2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
        have h0 : x + (0 : ℝ) • e_i = x := by rw [zero_smul, add_zero]
        have hd0 : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • e_i) := h0.symm ▸ hdiff.hasFDerivAt
        have hdline : HasDerivAt (fun r : ℝ ↦ x + r • e_i) e_i 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_i).const_add x
        have hcomp : HasDerivAt (fun r : ℝ ↦ ψ (x + r • e_i)) (fderiv ℝ ψ x e_i) 0 :=
          HasFDerivAt.comp_hasDerivAt (l := ψ) (f := fun r : ℝ ↦ x + r • e_i) 0 hd0 hdline
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            (.of_forall fun n ↦ inv_pos.mpr (by positivity))
        have hsl := hcomp.tendsto_slope_zero_right.comp hinv
        refine hsl.congr fun n ↦ ?_
        dsimp only [Function.comp_apply, g_n, ψ, e_i]
        rw [zero_add, inv_inv, zero_smul, add_zero]
  have heq : (fun a ↦ fderiv ℝ (fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t))) x) =
      fun a ↦ ∑ i : Fin d, (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ).smulRight
        (fderiv ℝ (fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t))) x (EuclideanSpace.single i 1)) :=
    funext fun a ↦ (hrebuild_eq _).symm
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (StrongDual.smulRightL ℝ (Euc(d)) (Euc(d) →L[ℝ] ℝ)
      (EuclideanSpace.proj i)).continuous.comp_aestronglyMeasurable (hmeas_coord i)

/-- **First spatial Fréchet derivative under the expectation**: for `C¹` bounded `φ₀` with
`‖fderiv ℝ φ₀ y‖ ≤ M₁` and `K`-Lipschitz `C¹` drift `φ₁`, the map
`x ↦ ∫ a, φ₀ (pathwiseFlow φ₁ (B W a) x t) ∂P` has Fréchet derivative
`∫ a, fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁ (B W a) y t)) x ∂P`. -/
theorem IsStandardBrownianVec.hasFDerivAt_integral_pathwiseFlow
    (hW : IsStandardBrownianVec W P) {φ₀ : Euc(d) → ℝ} (hφ₀_c1 : ContDiff ℝ 1 φ₀)
    {M₀ M₁ : ℝ} (hφ₀_bd : ∀ y, |φ₀ y| ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hφ₀_d1 : ∀ y, ‖fderiv ℝ φ₀ y‖ ≤ M₁)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁) (hφ₁_c1 : ContDiff ℝ 1 φ₁)
    (B : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    HasFDerivAt
      (fun y ↦ ∫ a, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t) ∂P)
      (∫ a, fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t)) x ∂P) x := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let F : Euc(d) → Ω → ℝ := fun y a ↦
    φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t)
  let F' : Euc(d) → Ω → Euc(d) →L[ℝ] ℝ := fun y a ↦ fderiv ℝ (F · a) y
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
    (bound := fun _ ↦ M₁ * Real.exp (K * t)) (s := univ) univ_mem
    (.of_forall fun y ↦ (hφ₀_c1.continuous.measurable.comp
      (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁_lip B y ht)).aestronglyMeasurable)
    (Integrable.of_bound (hφ₀_c1.continuous.measurable.comp
      (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁_lip B x ht)).aestronglyMeasurable M₀
      (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hφ₀_bd _))
    (hW.aestronglyMeasurable_fderiv_comp_pathwiseFlow hφ₀_c1 hφ₁_lip hφ₁_c1 B x ht)
    (.of_forall fun a y _ ↦ by
      have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
        (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
      have hΦ := (contDiff_pathwiseFlow_left (n := 0) hφ₁_lip hφ₁_c1 hBw t).differentiable
        one_ne_zero y
      change ‖fderiv ℝ (φ₀ ∘ fun z ↦ pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t) y‖ ≤ _
      rw [fderiv_comp y (hφ₀_c1.differentiable one_ne_zero _) hΦ]
      have h1 := norm_fderiv_pathwiseFlow_left_le hφ₁_lip hBw y t
      rw [abs_of_nonneg ht] at h1
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hφ₀_d1 _) h1 (norm_nonneg _) hM₁))
    (integrable_const (M₁ * Real.exp (K * t)))
    (.of_forall fun a y _ ↦ by
      have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
        (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
      exact ((hφ₀_c1.comp (contDiff_pathwiseFlow_left (n := 0) hφ₁_lip hφ₁_c1 hBw t)).differentiable
        one_ne_zero y).hasFDerivAt)

/-- **Uniform gradient bound** (independent of higher derivatives of `φ₁` and of `B`):
`‖∇_x (∫ a, φ₀ (pathwiseFlow φ₁ (B W a) x t) ∂P)‖ ≤ M₁ * exp (K * t)`. -/
theorem IsStandardBrownianVec.norm_gradient_integral_pathwiseFlow_le
    (hW : IsStandardBrownianVec W P) {φ₀ : Euc(d) → ℝ} (hφ₀_c1 : ContDiff ℝ 1 φ₀)
    {M₀ M₁ : ℝ} (hφ₀_bd : ∀ y, |φ₀ y| ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hφ₀_d1 : ∀ y, ‖fderiv ℝ φ₀ y‖ ≤ M₁)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁) (hφ₁_c1 : ContDiff ℝ 1 φ₁)
    (B : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    ‖∇ (fun y ↦ ∫ a, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t) ∂P) x‖ ≤
      M₁ * Real.exp (K * t) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hfd := hW.hasFDerivAt_integral_pathwiseFlow hφ₀_c1 hφ₀_bd hM₁ hφ₀_d1 hφ₁_lip hφ₁_c1 B ht x
  have hnorm_grad : ‖∇ (fun y ↦ ∫ a, φ₀ (pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t) ∂P) x‖ =
      ‖fderiv ℝ (fun y ↦ ∫ a, φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t) ∂P) x‖ := by simp [gradient]
  rw [hnorm_grad, hfd.fderiv]
  calc ‖∫ a, fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t)) x ∂P‖
      ≤ ∫ _a, M₁ * Real.exp (K * t) ∂P := by
        refine norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun a ↦ ?_)
        have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
          (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
        have hΦ := (contDiff_pathwiseFlow_left (n := 0) hφ₁_lip hφ₁_c1 hBw t).differentiable
          one_ne_zero x
        change ‖fderiv ℝ (φ₀ ∘ fun z ↦ pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t) x‖ ≤ _
        rw [fderiv_comp x (hφ₀_c1.differentiable one_ne_zero _) hΦ]
        have h1 := norm_fderiv_pathwiseFlow_left_le hφ₁_lip hBw x t
        rw [abs_of_nonneg ht] at h1
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hφ₀_d1 _) h1 (norm_nonneg _) hM₁)
    _ = M₁ * Real.exp (K * t) := by simp

/-- **Second spatial Fréchet derivative and `C²` regularity** of
`x ↦ ∫ a, φ₀ (pathwiseFlow φ₁ (B W a) x t) ∂P`, with uniform deterministic bound on `D²_x v`. -/
theorem IsStandardBrownianVec.hasFDerivAt_fderiv_and_contDiff_two_integral_pathwiseFlow
    (hW : IsStandardBrownianVec W P) {φ₀ : Euc(d) → ℝ} (hφ₀_c2 : ContDiff ℝ 2 φ₀)
    {M₀ M₁ M₂ : ℝ} (hφ₀_bd : ∀ y, |φ₀ y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hφ₀_d1 : ∀ y, ‖fderiv ℝ φ₀ y‖ ≤ M₁) (hφ₀_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₀ y‖ ≤ M₂)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} {L₂ : ℝ} (hφ₁_lip : LipschitzWith K φ₁)
    (hφ₁_c2 : ContDiff ℝ 2 φ₁) (hL₂ : 0 ≤ L₂) (hφ₁_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₁ y‖ ≤ L₂)
    (B : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let v : Euc(d) → ℝ := fun y ↦
      ∫ a, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t) ∂P
    let C₂ : ℝ := M₂ * Real.exp (2 * K * t) + M₁ * (L₂ * t * Real.exp (3 * K * t))
    (∀ x, HasFDerivAt (fderiv ℝ v)
      (∫ a, fderiv ℝ (fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t))) x ∂P) x) ∧
    ContDiff ℝ 2 v ∧
    ∀ x, ‖iteratedFDeriv ℝ 2 v x‖ ≤ C₂ := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hφ₀_c1 : ContDiff ℝ 1 φ₀ := hφ₀_c2.of_le one_le_two
  have hφ₁_c1 : ContDiff ℝ 1 φ₁ := hφ₁_c2.of_le one_le_two
  let v : Euc(d) → ℝ := fun y ↦
    ∫ a, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t) ∂P
  let C₂ : ℝ := M₂ * Real.exp (2 * K * t) + M₁ * (L₂ * t * Real.exp (3 * K * t))
  have hfd_v : ∀ y, fderiv ℝ v y =
      ∫ a, fderiv ℝ (fun z ↦ φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t)) y ∂P := fun y ↦
    (hW.hasFDerivAt_integral_pathwiseFlow hφ₀_c1 hφ₀_bd hM₁ hφ₀_d1 hφ₁_lip hφ₁_c1 B ht y).fderiv
  have hd2_pt : ∀ a y,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t))) y‖ ≤ C₂ := fun a y ↦ by
    have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
    have hΦ_c2 := contDiff_pathwiseFlow_left (n := 1) hφ₁_lip hφ₁_c2 hBw t
    have hiter_eq : ‖fderiv ℝ (fderiv ℝ (fun z ↦ φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t))) y‖ =
        ‖iteratedFDeriv ℝ 2 (φ₀ ∘ fun z ↦ pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t) y‖ := by
      rw [← norm_iteratedFDeriv_one (fderiv ℝ _), norm_iteratedFDeriv_fderiv (n := 1)]; rfl
    rw [hiter_eq]
    have hcomp := norm_iteratedFDeriv_two_comp_le (g := φ₀)
      (f := fun z ↦ pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t) (x := y)
      hφ₀_c2.contDiffAt hΦ_c2.contDiffAt
    have hd1_le : ‖fderiv ℝ (fun z ↦ pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t) y‖ ≤ Real.exp (K * t) := by
      simpa [abs_of_nonneg ht] using norm_fderiv_pathwiseFlow_left_le hφ₁_lip hBw y t
    have hd2_le := norm_iteratedFDeriv_two_pathwiseFlow_left_le hφ₁_lip hφ₁_c2 hL₂ hφ₁_d2 hBw y ht
    have hsq_exp : Real.exp (K * t) ^ 2 = Real.exp (2 * K * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h1 := mul_le_mul (hφ₀_d2 (pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t))
      (pow_le_pow_left₀ (norm_nonneg _) hd1_le 2) (sq_nonneg _) hM₂
    rw [hsq_exp] at h1
    have h2 := mul_le_mul (hφ₀_d1 (pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t)) hd2_le (norm_nonneg _) hM₁
    exact hcomp.trans (by dsimp only [C₂]; linarith)
  have hhas2 : ∀ x, HasFDerivAt (fderiv ℝ v)
      (∫ a, fderiv ℝ (fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t))) x ∂P) x := fun x ↦ by
    let F₁ : Euc(d) → Ω → Euc(d) →L[ℝ] ℝ := fun y a ↦
      fderiv ℝ (fun z ↦ φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t)) y
    let F₂ : Euc(d) → Ω → Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ := fun y a ↦ fderiv ℝ (F₁ · a) y
    rw [show fderiv ℝ v = fun y ↦ ∫ a, F₁ y a ∂P from funext hfd_v]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F₁) (F' := F₂)
      (bound := fun _ ↦ C₂) (s := univ) univ_mem
      (.of_forall fun y ↦ hW.aestronglyMeasurable_fderiv_comp_pathwiseFlow hφ₀_c1 hφ₁_lip hφ₁_c1
        B y ht)
      (Integrable.of_bound
        (hW.aestronglyMeasurable_fderiv_comp_pathwiseFlow hφ₀_c1 hφ₁_lip hφ₁_c1 B x ht)
        (M₁ * Real.exp (K * t)) (.of_forall fun a ↦ by
          have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
            (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
          have hΦ := (contDiff_pathwiseFlow_left (n := 0) hφ₁_lip hφ₁_c1 hBw t).differentiable
            one_ne_zero x
          change ‖fderiv ℝ (φ₀ ∘ fun z ↦ pathwiseFlow φ₁
            (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t) x‖ ≤ _
          rw [fderiv_comp x (hφ₀_c1.differentiable one_ne_zero _) hΦ]
          have h1 := norm_fderiv_pathwiseFlow_left_le hφ₁_lip hBw x t
          rw [abs_of_nonneg ht] at h1
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hφ₀_d1 _) h1 (norm_nonneg _) hM₁)))
      (hW.aestronglyMeasurable_fderiv_fderiv_comp_pathwiseFlow hφ₀_c2 hφ₁_lip hφ₁_c2 B x ht)
      (.of_forall fun a y _ ↦ hd2_pt a y)
      (integrable_const C₂)
      (.of_forall fun a y _ ↦ by
        have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
          (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
        have hc2 := hφ₀_c2.comp (contDiff_pathwiseFlow_left (n := 1) hφ₁_lip hφ₁_c2 hBw t)
        exact ((hc2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y).hasFDerivAt)
  have hcont_d2 : Continuous (fderiv ℝ (fderiv ℝ v)) := by
    rw [show fderiv ℝ (fderiv ℝ v) = fun x ↦ ∫ a, fderiv ℝ (fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t))) x ∂P from funext fun x ↦ (hhas2 x).fderiv]
    refine continuous_of_dominated (bound := fun _ ↦ C₂)
      (fun x ↦ hW.aestronglyMeasurable_fderiv_fderiv_comp_pathwiseFlow hφ₀_c2 hφ₁_lip hφ₁_c2
        B x ht)
      (fun x ↦ .of_forall fun a ↦ hd2_pt a x) (integrable_const C₂) (.of_forall fun a ↦ ?_)
    have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
    exact ((hφ₀_c2.comp (contDiff_pathwiseFlow_left (n := 1) hφ₁_lip hφ₁_c2 hBw t)).fderiv_right
      (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hvc2 : ContDiff ℝ 2 v := by
    have hv1 : ContDiff ℝ 1 (fderiv ℝ v) :=
      contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hhas2 x).differentiableAt, hcont_d2⟩
    exact (contDiff_succ_iff_fderiv (n := 1)).mpr
      ⟨fun x ↦ (hW.hasFDerivAt_integral_pathwiseFlow hφ₀_c1 hφ₀_bd hM₁ hφ₀_d1 hφ₁_lip hφ₁_c1
        B ht x).differentiableAt, ⟨by simp, hv1⟩⟩
  refine ⟨hhas2, hvc2, fun x ↦ ?_⟩
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, (hhas2 x).fderiv]
  calc ‖∫ a, fderiv ℝ (fderiv ℝ (fun y ↦ φ₀ (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t))) x ∂P‖
      ≤ ∫ _a, C₂ ∂P :=
        norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun a ↦ hd2_pt a x)
    _ = C₂ := by simp

end SmoothRegularity

/-- Quantitative second-order Taylor remainder bound for a globally `C²` function with uniformly
bounded Hessian and local modulus of continuity of the Hessian at `x`. -/
theorem second_order_taylor_bound {d : ℕ} {f : Euc(d) → ℝ} (hf : ContDiff ℝ 2 f) {x : Euc(d)}
    {M₂ ε r : ℝ} (hM₂ : 0 ≤ M₂) (hε : 0 ≤ ε) (hr : 0 < r)
    (hf_d2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M₂)
    (hf_loc : ∀ z, ‖z - x‖ < r → ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) x‖ ≤ ε)
    (y : Euc(d)) :
    |f (x + y) - f x - fderiv ℝ f x y - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x y y| ≤
      (ε / 2) * ‖y‖ ^ 2 + (M₂ / r) * ‖y‖ ^ 3 := by
  let g : ℝ → ℝ := fun s ↦ f (x + s • y)
  have hg_d1 : ∀ s, HasDerivAt g (fderiv ℝ f (x + s • y) y) s := fun s ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ x + u • y) y s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_add x
    exact (hf.differentiable (by norm_num) (x + s • y)).hasFDerivAt.comp_hasDerivAt s hd
  have hg_d2 : ∀ s, HasDerivAt (fun u ↦ fderiv ℝ f (x + u • y) y)
      (fderiv ℝ (fderiv ℝ f) (x + s • y) y y) s := fun s ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ x + u • y) y s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_add x
    have hfd2 := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x + s • y)
    exact (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp_hasDerivAt s
      (hfd2.hasFDerivAt.comp_hasDerivAt s hd)
  have hline_cont : Continuous (fun s : ℝ ↦ x + s • y) :=
    continuous_const.add (continuous_id.smul (continuous_const (y := y)))
  have hg_d2_cont : Continuous (fun s ↦ fderiv ℝ (fderiv ℝ f) (x + s • y) y y) :=
    ((ContinuousLinearMap.apply ℝ ℝ y).continuous.comp
      ((ContinuousLinearMap.apply ℝ (Euc(d) →L[ℝ] ℝ) y).continuous.comp
        ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero))).comp hline_cont
  have h1_sub_cont : Continuous (fun s : ℝ ↦ 1 - s) := continuous_const.sub continuous_id
  have hint_half : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ s - s ^ 2 / 2) (f' := fun s : ℝ ↦ 1 - s) (a := 0) (b := 1)
      (fun s _ ↦ by
        have hd1 : HasDerivAt (fun u : ℝ ↦ u) 1 s := hasDerivAt_id s
        have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
          simpa using ((hasDerivAt_pow 2 s).div_const 2)
        exact hd1.sub hd2)
      (h1_sub_cont.intervalIntegrable 0 1)
    linarith
  have htay : g 1 - g 0 - fderiv ℝ f x y =
      ∫ s in (0 : ℝ)..1, (1 - s) * fderiv ℝ (fderiv ℝ f) (x + s • y) y y := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ g s + (1 - s) * fderiv ℝ f (x + s • y) y)
      (f' := fun s ↦ (1 - s) * fderiv ℝ (fderiv ℝ f) (x + s • y) y y)
      (a := 0) (b := 1) (fun s _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
        have hprod := (hg_d1 s).fun_add (hlin.fun_mul (hg_d2 s))
        simpa [
          show fderiv ℝ f (x + s • y) y +
              ((-1) * fderiv ℝ f (x + s • y) y +
                (1 - s) * fderiv ℝ (fderiv ℝ f) (x + s • y) y y) =
            (1 - s) * fderiv ℝ (fderiv ℝ f) (x + s • y) y y by ring] using hprod)
      ((h1_sub_cont.mul hg_d2_cont).intervalIntegrable 0 1)
    simp only [sub_self, zero_mul, add_zero, sub_zero, one_mul, zero_smul] at h1; linarith
  have hrem_eq : f (x + y) - f x - fderiv ℝ f x y - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x y y =
      ∫ s in (0 : ℝ)..1, (1 - s) *
        (fderiv ℝ (fderiv ℝ f) (x + s • y) y y - fderiv ℝ (fderiv ℝ f) x y y) := by
    have h0 : g 1 = f (x + y) := by simp [g]
    have h1 : g 0 = f x := by simp [g]
    have hhalf : (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x y y =
        ∫ s in (0 : ℝ)..1, (1 - s) * fderiv ℝ (fderiv ℝ f) x y y := by
      rw [intervalIntegral.integral_mul_const, hint_half]
    have hiA : IntervalIntegrable
        (fun s : ℝ ↦ (1 - s) * fderiv ℝ (fderiv ℝ f) (x + s • y) y y) volume 0 1 :=
      (h1_sub_cont.mul hg_d2_cont).intervalIntegrable 0 1
    have hiB : IntervalIntegrable
        (fun s : ℝ ↦ (1 - s) * fderiv ℝ (fderiv ℝ f) x y y) volume 0 1 :=
      (h1_sub_cont.mul continuous_const).intervalIntegrable 0 1
    rw [← h0, ← h1, htay, hhalf, ← intervalIntegral.integral_sub hiA hiB]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hrem_eq]
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (f := fun s ↦ (1 - s) *
      (fderiv ℝ (fderiv ℝ f) (x + s • y) y y - fderiv ℝ (fderiv ℝ f) x y y))
    (g := fun s ↦ (1 - s) * (ε * ‖y‖ ^ 2 + (2 * M₂ / r) * ‖y‖ ^ 3))
    (.of_forall fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hs.2)
      have hdiff_op : |fderiv ℝ (fderiv ℝ f) (x + s • y) y y - fderiv ℝ (fderiv ℝ f) x y y| ≤
          ‖fderiv ℝ (fderiv ℝ f) (x + s • y) - fderiv ℝ (fderiv ℝ f) x‖ * ‖y‖ ^ 2 := by
        have heq : fderiv ℝ (fderiv ℝ f) (x + s • y) y y - fderiv ℝ (fderiv ℝ f) x y y =
            ((fderiv ℝ (fderiv ℝ f) (x + s • y) - fderiv ℝ (fderiv ℝ f) x) y) y := by simp
        rw [heq, ← Real.norm_eq_abs, sq]
        exact ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg y))).trans_eq
          (by ring)
      by_cases hy : ‖y‖ < r
      · have hsy : ‖(x + s • y) - x‖ < r := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
          exact (mul_le_of_le_one_left (norm_nonneg y) hs.2).trans_lt hy
        linarith [mul_le_mul_of_nonneg_right (hf_loc (x + s • y) hsy) (sq_nonneg ‖y‖),
          (by positivity : 0 ≤ (2 * M₂ / r) * ‖y‖ ^ 3)]
      · push Not at hy
        have hnorm_le : ‖fderiv ℝ (fderiv ℝ f) (x + s • y) - fderiv ℝ (fderiv ℝ f) x‖ ≤ 2 * M₂ :=
          (norm_sub_le _ _).trans (by linarith [hf_d2 (x + s • y), hf_d2 x])
        have h1 : 2 * M₂ * ‖y‖ ^ 2 ≤ (2 * M₂ / r) * ‖y‖ ^ 3 := by
          calc 2 * M₂ * ‖y‖ ^ 2 = (2 * M₂ * ‖y‖ ^ 2) * 1 := (mul_one _).symm
            _ ≤ (2 * M₂ * ‖y‖ ^ 2) * (‖y‖ / r) :=
                mul_le_mul_of_nonneg_left ((one_le_div hr).mpr hy) (by positivity)
            _ = (2 * M₂ / r) * ‖y‖ ^ 3 := by ring
        linarith [mul_le_mul_of_nonneg_right hnorm_le (sq_nonneg ‖y‖),
          (by positivity : 0 ≤ ε * ‖y‖ ^ 2)])
    ((h1_sub_cont.mul continuous_const).intervalIntegrable (μ := volume) 0 1)
  rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, hint_half] at hnorm_int
  exact hnorm_int.trans_eq (by ring)

end ProbabilityTheory
