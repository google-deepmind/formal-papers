module

public import PaperLib.Statistics.HighDimensional.MEstimator.LogDensityStein
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution

/-!
# Bellec–Zhang Second-Order Stein Identity for Product Log-Densities

This module establishes the Bellec–Zhang second-order Stein identity
for product measures `ProbabilityTheory.prodLogDensityMeasure n φ` on `Fin n → ℝ` with $C^2$
coordinate log-potential $\varphi$ satisfying $|\varphi''(x)| \le B$:

1. **Smooth bounded vector fields (`secondOrderStein_eq_of_contDiff`)**: for $C^2$ maps
   $f : (\mathrm{Fin}\,n \to \mathbb{R}) \to (\mathrm{Fin}\,n \to \mathbb{R})$ with bounded
   values, first derivative, and second derivative, expanding the square and integrating by parts
   coordinatewise via Fubini and Schwarz symmetry of mixed partials gives
   $$\mathbb{E}\Bigl[\Bigl(\sum_{i=1}^n \varphi'(z_i) f_i(z)
     - \sum_{i=1}^n \partial_i f_i(z)\Bigr)^2\Bigr]
     = \mathbb{E}\Bigl[\sum_{i=1}^n \varphi''(z_i) f_i(z)^2
       + \sum_{i,j=1}^n \partial_j f_i(z)\, \partial_i f_j(z)\Bigr].$$
2. **Bounded Lipschitz vector fields (`secondOrderStein_eq_of_lipschitzWith`)**: for any bounded
   Lipschitz map $f$ (such as the score-residual difference $\bm\psi - \bm\psi_\mu$),
   Rademacher's theorem provides almost-everywhere differentiability with respect to
   `prodLogDensityMeasure n φ`, and shrinking-bump mollification passes the identity to the limit.
3. **Trace-square and Euclidean operator-norm bounds (`Matrix.trace_sq_le_card_mul_norm_sq`,
   `secondOrderStein_sq_le_of_lipschitzWith`, `secondOrderStein_sq_le_mul_nat_of_lipschitzWith`)**:
   proves $\mathrm{tr}(A^2) \le n \|A\|_{\mathrm{op}}^2$ and deduces the expected Euclidean
   Jacobian-norm bound and the $O(n)$ bound $(B M^2 + L_E^2) n$.
4. **Gaussian non-vacuity witness (`secondOrderStein_stdGaussian_huber_score_witness`)**:
   instantiates the $O(n)$ bound on the non-smooth bounded Lipschitz Huber score under
   `stdGaussianRealPotential`.

## Main declarations

- `Matrix.trace_sq_le_card_mul_norm_sq`: $\mathrm{tr}(A^2) \le |\iota|\, \|A\|_{\mathrm{op}}^2$.
- `ProbabilityTheory.integral_deriv_mul_eq_integral_fderiv_prodLogDensityMeasure_of_contDiff`:
  coordinatewise first-order Stein integration by parts on `prodLogDensityMeasure n φ`.
- `ProbabilityTheory.secondOrderStein_eq_of_contDiff`: second-order Stein identity for bounded
  $C^2$ vector fields with bounded first and second derivatives.
- `ProbabilityTheory.secondOrderStein_eq_of_lipschitzWith`: second-order Stein identity for
  bounded Lipschitz vector fields on `Fin n → ℝ`.
- `ProbabilityTheory.secondOrderStein_sq_le_of_lipschitzWith`: expected Euclidean norm and
  operator-norm upper bound for bounded Lipschitz vector fields.
- `ProbabilityTheory.secondOrderStein_sq_le_mul_nat_of_lipschitzWith`: explicit $(B M^2 + L_E^2) n$
  moment bound for coordinatewise bounded and Euclidean-Lipschitz vector fields.
- `ProbabilityTheory.secondOrderStein_stdGaussian_huber_score_witness`: concrete non-degenerate
  Huber-score witness on `Fin n → ℝ` under `stdGaussianRealPotential`.

## References

* Pierre C. Bellec, Takuya Koriyama, *Error estimation and adaptive tuning for unregularized
  robust M-estimator*, arXiv:2312.13257 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ENNReal NNReal Topology ContDiff Convolution Real Matrix.Norms.L2Operator

/-! ### 1. Matrix trace-square versus Euclidean operator-norm bound -/

namespace Matrix

/-- For any real square matrix $A \in \mathbb{R}^{\iota \times \iota}$, the trace of $A^2$ is at
most $|\iota|\, \|A\|_{\mathrm{op}}^2$ with respect to the $\ell_2$ operator norm. -/
theorem trace_sq_le_card_mul_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    Matrix.trace (A ^ 2) ≤ (Fintype.card ι : ℝ) * ‖A‖ ^ 2 := by
  have htr : Matrix.trace (A ^ 2) = ∑ i, ∑ j, A i j * A j i := by
    simp [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hcs : ∑ i, ∑ j, A i j * A j i ≤ ∑ j, ∑ i, (A i j) ^ 2 := by
    have h2 : 2 * ∑ i, ∑ j, A i j * A j i ≤
        (∑ i, ∑ j, (A i j) ^ 2) + ∑ i, ∑ j, (A j i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsq : 0 ≤ (A i j - A j i) ^ 2 := sq_nonneg _
      nlinarith
    have hswap : (∑ i, ∑ j, (A j i) ^ 2) = ∑ j, ∑ i, (A i j) ^ 2 := by
      rw [Finset.sum_comm]
    have hcomm : (∑ i, ∑ j, (A i j) ^ 2) = ∑ j, ∑ i, (A i j) ^ 2 := by
      rw [Finset.sum_comm]
    linarith
  have hcol : ∀ j : ι, ∑ i, (A i j) ^ 2 ≤ ‖A‖ ^ 2 := fun j ↦ by
    let ej : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
    have hej_norm : ‖ej‖ = 1 := by simp [ej]
    have hcol_eq : ∑ i, (A i j) ^ 2 = ‖(EuclideanSpace.equiv ι ℝ).symm (A *ᵥ ej.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmv : (A *ᵥ ej.ofLp) i = A i j := by
        simp [Matrix.mulVec, dotProduct, ej, PiLp.single_apply]
      simp [hmv]
    have hop : ‖(EuclideanSpace.equiv ι ℝ).symm (A *ᵥ ej.ofLp)‖ ≤ ‖A‖ * ‖ej‖ :=
      Matrix.l2_opNorm_mulVec A ej
    rw [hej_norm, mul_one] at hop
    rw [hcol_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hop 2
  calc Matrix.trace (A ^ 2)
    _ = ∑ i, ∑ j, A i j * A j i := htr
    _ ≤ ∑ j, ∑ i, (A i j) ^ 2 := hcs
    _ ≤ ∑ _ : ι, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (Fintype.card ι : ℝ) * ‖A‖ ^ 2 := by simp

end Matrix

namespace ProbabilityTheory

/-! ### 2. Coordinatewise integration by parts on `prodLogDensityMeasure` -/

/-- Directional derivative along coordinate `i` of a differentiable function on `Fin n → ℝ` equals
the 1D derivative along `Function.update z i`. -/
private lemma deriv_comp_update_eq_fderiv_single {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : (Fin n → ℝ) → E} (z : Fin n → ℝ) (i : Fin n)
    (hG : DifferentiableAt ℝ G z) :
    deriv (fun t ↦ G (Function.update z i t)) (z i) = fderiv ℝ G z (Pi.single i 1) := by
  have h1 : HasDerivAt (Function.update z i) (Pi.single i (1 : ℝ)) (z i) :=
    hasDerivAt_update z i (z i)
  have h2 : HasFDerivAt G (fderiv ℝ G z) (Function.update z i (z i)) := by
    simpa [Function.update_eq_self] using hG.hasFDerivAt
  exact (h2.comp_hasDerivAt (z i) h1).deriv

/-- Coordinatewise first-order Stein integration by parts on `prodLogDensityMeasure n φ` for a
bounded $C^1$ scalar function with bounded gradient. -/
theorem integral_deriv_mul_eq_integral_fderiv_prodLogDensityMeasure_of_contDiff
    {n : ℕ} {φ : ℝ → ℝ} {G : (Fin n → ℝ) → ℝ} {B M L : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)]
    (hG : ContDiff ℝ 1 G) (hGM : ∀ z, |G z| ≤ M) (hGL : ∀ z, ‖fderiv ℝ G z‖ ≤ L)
    (i : Fin n) :
    ∫ z, deriv φ (z i) * G z ∂(prodLogDensityMeasure n φ) =
      ∫ z, fderiv ℝ G z (Pi.single i 1) ∂(prodLogDensityMeasure n φ) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    set ν := logDensityMeasure φ
    set μ := Measure.pi (fun _ : Fin (m + 1) ↦ ν)
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) i).symm
    set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
    have hint_φ' : Integrable (fun z : Fin (m + 1) → ℝ ↦ deriv φ (z i)) μ :=
      MeasureTheory.integrable_comp_eval (integrable_deriv_logDensityMeasure hφ hB)
    have hint_lhs : Integrable (fun z ↦ deriv φ (z i) * G z) μ := by
      refine (hint_φ'.norm.const_mul (|M|)).mono' ?_ (Eventually.of_forall fun z ↦ ?_)
      · exact ((hφ.differentiable_deriv_two.continuous.comp (continuous_apply i)).mul
          hG.continuous).aestronglyMeasurable
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have hM' : |G z| ≤ |M| := (hGM z).trans (le_abs_self M)
        calc |deriv φ (z i)| * |G z|
          _ ≤ |deriv φ (z i)| * |M| := by gcongr
          _ = |M| * |deriv φ (z i)| := mul_comm _ _
    have h_fderiv_le : ∀ z, ‖fderiv ℝ G z (Pi.single i 1)‖ ≤ |L| := fun z ↦ by
      have h1 : ‖(Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ)‖ ≤ 1 := by simp [Pi.norm_single]
      calc ‖fderiv ℝ G z (Pi.single i 1)‖
        _ ≤ ‖fderiv ℝ G z‖ * ‖(Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ)‖ :=
          (fderiv ℝ G z).le_opNorm _
        _ ≤ |L| * 1 := mul_le_mul ((hGL z).trans (le_abs_self L)) h1 (norm_nonneg _) (abs_nonneg _)
        _ = |L| := mul_one _
    have hint_rhs : Integrable (fun z ↦ fderiv ℝ G z (Pi.single i 1)) μ :=
      Integrable.of_bound
        ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
        (|L|) (Eventually.of_forall h_fderiv_le)
    rw [prodLogDensityMeasure_def, ← hmp.integral_comp', ← hmp.integral_comp']
    have hint_lhs_prod : Integrable
        (fun p : ℝ × (Fin m → ℝ) ↦ deriv φ ((e p) i) * G (e p))
        (ν.prod (Measure.pi fun _ : Fin m ↦ ν)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).2 hint_lhs
    have hint_rhs_prod : Integrable
        (fun p : ℝ × (Fin m → ℝ) ↦ fderiv ℝ G (e p) (Pi.single i 1))
        (ν.prod (Measure.pi fun _ : Fin m ↦ ν)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).2 hint_rhs
    rw [integral_prod_symm _ hint_lhs_prod, integral_prod_symm _ hint_rhs_prod]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have he_eq : ∀ t : ℝ, e (t, y) = i.insertNth t y := fun _ ↦ rfl
    let z₀ : Fin (m + 1) → ℝ := i.insertNth 0 y
    let g : ℝ → ℝ := fun t ↦ G (i.insertNth t y)
    have hg_eq_upd : g = fun t ↦ G (Function.update z₀ i t) := by
      ext t; dsimp [g, z₀]; rw [Fin.update_insertNth]
    have hg_cd : ContDiff ℝ 1 g := by
      rw [hg_eq_upd]
      refine hG.comp (contDiff_pi.2 fun j ↦ ?_)
      rcases eq_or_ne j i with rfl | hji
      · simpa using contDiff_fun_id
      · simp [Function.update_of_ne hji, contDiff_const]
    have hg_deriv : ∀ t : ℝ, deriv g t = fderiv ℝ G (i.insertNth t y) (Pi.single i 1) := fun t ↦ by
      let z_t : Fin (m + 1) → ℝ := i.insertNth t y
      have heq : g = fun s ↦ G (Function.update z_t i s) := by
        ext s; dsimp [g, z_t]; rw [Fin.update_insertNth]
      have hd := deriv_comp_update_eq_fderiv_single z_t i (hG.differentiable one_ne_zero _)
      have hzt_i : z_t i = t := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i t y
      rw [hzt_i, ← heq] at hd
      exact hd
    have hibp := integral_deriv_mul_eq_integral_deriv_logDensityMeasure_of_contDiff
      hφ hB hg_cd (fun _ ↦ hGM _)
      (fun t ↦ by rw [hg_deriv t, ← Real.norm_eq_abs]; exact h_fderiv_le _)
    simpa [he_eq, Fin.insertNth_apply_same, g, hg_deriv] using hibp

/-- Pairwise product of $\varphi'(z_i)$ and $\varphi'(z_j)$ is integrable on
`prodLogDensityMeasure n φ`. -/
private lemma integrable_deriv_mul_deriv_prodLogDensityMeasure {n : ℕ} {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)] (i j : Fin n) :
    Integrable (fun z : Fin n → ℝ ↦ deriv φ (z i) * deriv φ (z j))
      (prodLogDensityMeasure n φ) := by
  rw [prodLogDensityMeasure_def]
  have hint_sq_i : Integrable (fun z : Fin n → ℝ ↦ deriv φ (z i) ^ 2)
      (Measure.pi fun _ : Fin n ↦ logDensityMeasure φ) :=
    MeasureTheory.integrable_comp_eval (ι := Fin n) (X := fun _ ↦ ℝ)
      (μ := fun _ ↦ logDensityMeasure φ) (i := i) (integrable_deriv_sq_logDensityMeasure hφ hB)
  have hint_sq_j : Integrable (fun z : Fin n → ℝ ↦ deriv φ (z j) ^ 2)
      (Measure.pi fun _ : Fin n ↦ logDensityMeasure φ) :=
    MeasureTheory.integrable_comp_eval (ι := Fin n) (X := fun _ ↦ ℝ)
      (μ := fun _ ↦ logDensityMeasure φ) (i := j) (integrable_deriv_sq_logDensityMeasure hφ hB)
  refine (hint_sq_i.add hint_sq_j).mono' ?_ (Eventually.of_forall fun z ↦ ?_)
  · have hc : Continuous (deriv φ) := hφ.differentiable_deriv_two.continuous
    exact ((hc.comp (continuous_apply i)).mul
      (hc.comp (continuous_apply j))).aestronglyMeasurable
  · simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul]
    have hnn : 0 ≤ (|deriv φ (z i)| - |deriv φ (z j)|) ^ 2 := sq_nonneg _
    have hsq_i : |deriv φ (z i)| ^ 2 = deriv φ (z i) ^ 2 := sq_abs _
    have hsq_j : |deriv φ (z j)| ^ 2 = deriv φ (z j) ^ 2 := sq_abs _
    nlinarith

/-- Multivariate coordinatewise integration by parts for $\varphi'(z_i) \varphi'(z_j) G(z)$ on
`prodLogDensityMeasure n φ` for bounded $C^1$ scalar $G$ with bounded gradient. -/
private lemma integral_deriv_mul_deriv_mul_eq_prodLogDensityMeasure_of_contDiff
    {n : ℕ} {φ : ℝ → ℝ} {G : (Fin n → ℝ) → ℝ} {B M L : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)]
    (hG : ContDiff ℝ 1 G) (hGM : ∀ z, |G z| ≤ M) (hGL : ∀ z, ‖fderiv ℝ G z‖ ≤ L)
    (i j : Fin n) :
    ∫ z, deriv φ (z i) * deriv φ (z j) * G z ∂(prodLogDensityMeasure n φ) =
      (if i = j then ∫ z, deriv (deriv φ) (z i) * G z ∂(prodLogDensityMeasure n φ) else 0) +
      ∫ z, deriv φ (z j) * fderiv ℝ G z (Pi.single i 1) ∂(prodLogDensityMeasure n φ) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    set ν := logDensityMeasure φ
    set μ := Measure.pi (fun _ : Fin (m + 1) ↦ ν)
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) i).symm
    set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
    have h_fderiv_le : ∀ z, ‖fderiv ℝ G z (Pi.single i 1)‖ ≤ |L| := fun z ↦ by
      have h1 : ‖(Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ)‖ ≤ 1 := by simp [Pi.norm_single]
      calc ‖fderiv ℝ G z (Pi.single i 1)‖
        _ ≤ ‖fderiv ℝ G z‖ * ‖(Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ)‖ :=
          (fderiv ℝ G z).le_opNorm _
        _ ≤ |L| * 1 := mul_le_mul ((hGL z).trans (le_abs_self L)) h1 (norm_nonneg _) (abs_nonneg _)
        _ = |L| := mul_one _
    have hint_ij := integrable_deriv_mul_deriv_prodLogDensityMeasure hφ hB i j
    rw [prodLogDensityMeasure_def] at hint_ij
    have hint_lhs : Integrable (fun z ↦ deriv φ (z i) * deriv φ (z j) * G z) μ := by
      refine (hint_ij.norm.const_mul (|M|)).mono' ?_ (Eventually.of_forall fun z ↦ ?_)
      · have hc : Continuous (deriv φ) := hφ.differentiable_deriv_two.continuous
        exact (((hc.comp (continuous_apply i)).mul
          (hc.comp (continuous_apply j))).mul hG.continuous).aestronglyMeasurable
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have hM' : |G z| ≤ |M| := (hGM z).trans (le_abs_self M)
        calc |deriv φ (z i) * deriv φ (z j)| * |G z|
          _ = (|deriv φ (z i)| * |deriv φ (z j)|) * |G z| := by rw [abs_mul]
          _ ≤ (|deriv φ (z i)| * |deriv φ (z j)|) * |M| := by gcongr
          _ = |M| * (|deriv φ (z i)| * |deriv φ (z j)|) := by ring
          _ = |M| * |deriv φ (z i) * deriv φ (z j)| := by rw [abs_mul]
    have hint_φ'j : Integrable (fun z : Fin (m + 1) → ℝ ↦ deriv φ (z j)) μ :=
      MeasureTheory.integrable_comp_eval (integrable_deriv_logDensityMeasure hφ hB)
    have hint_rhs2 : Integrable (fun z ↦ deriv φ (z j) * fderiv ℝ G z (Pi.single i 1)) μ := by
      refine (hint_φ'j.norm.const_mul (|L|)).mono' ?_ (Eventually.of_forall fun z ↦ ?_)
      · have hc : Continuous (deriv φ) := hφ.differentiable_deriv_two.continuous
        exact ((hc.comp (continuous_apply j)).mul
          ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have hL' : |fderiv ℝ G z (Pi.single i 1)| ≤ |L| := by
          rw [← Real.norm_eq_abs]; exact h_fderiv_le z
        calc |deriv φ (z j)| * |fderiv ℝ G z (Pi.single i 1)|
          _ ≤ |deriv φ (z j)| * |L| := by gcongr
          _ = |L| * |deriv φ (z j)| := mul_comm _ _
    rcases eq_or_ne i j with rfl | hij
    · simp only [↓reduceIte]
      have hc_d2 : Continuous (deriv (deriv φ)) :=
        (hφ.deriv' : ContDiff ℝ (1 : ℕ) (deriv φ)).continuous_deriv le_rfl
      have hint_rhs1 : Integrable (fun z : Fin (m + 1) → ℝ ↦ deriv (deriv φ) (z i) * G z) μ := by
        refine Integrable.of_bound
          ((hc_d2.comp (continuous_apply i)).mul hG.continuous).aestronglyMeasurable
          (|B| * |M|) (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hB _).trans (le_abs_self B)) ((hGM z).trans (le_abs_self M))
          (abs_nonneg _) (abs_nonneg _)
      rw [prodLogDensityMeasure_def, ← integral_add hint_rhs1 hint_rhs2,
        ← hmp.integral_comp', ← hmp.integral_comp']
      have hint_lhs_prod : Integrable
          (fun p : ℝ × (Fin m → ℝ) ↦ deriv φ ((e p) i) * deriv φ ((e p) i) * G (e p))
          (ν.prod (Measure.pi fun _ : Fin m ↦ ν)) :=
        (hmp.integrable_comp_emb e.measurableEmbedding).2 hint_lhs
      have hint_rhs_prod : Integrable
          (fun p : ℝ × (Fin m → ℝ) ↦ deriv (deriv φ) ((e p) i) * G (e p) +
            deriv φ ((e p) i) * fderiv ℝ G (e p) (Pi.single i 1))
          (ν.prod (Measure.pi fun _ : Fin m ↦ ν)) :=
        (hmp.integrable_comp_emb e.measurableEmbedding).2 (hint_rhs1.add hint_rhs2)
      rw [integral_prod_symm _ hint_lhs_prod, integral_prod_symm _ hint_rhs_prod]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      have he_eq : ∀ t : ℝ, e (t, y) = i.insertNth t y := fun _ ↦ rfl
      let z₀ : Fin (m + 1) → ℝ := i.insertNth 0 y
      let g : ℝ → ℝ := fun t ↦ G (i.insertNth t y)
      have hg_eq_upd : g = fun t ↦ G (Function.update z₀ i t) := by
        ext t; dsimp [g, z₀]; rw [Fin.update_insertNth]
      have hg_cd : ContDiff ℝ 1 g := by
        rw [hg_eq_upd]
        refine hG.comp (contDiff_pi.2 fun k ↦ ?_)
        rcases eq_or_ne k i with rfl | hki
        · simpa using contDiff_fun_id
        · simp [Function.update_of_ne hki, contDiff_const]
      have hg_deriv : ∀ t : ℝ, deriv g t = fderiv ℝ G (i.insertNth t y) (Pi.single i 1) :=
        fun t ↦ by
          let z_t : Fin (m + 1) → ℝ := i.insertNth t y
          have heq : g = fun s ↦ G (Function.update z_t i s) := by
            ext s; dsimp [g, z_t]; rw [Fin.update_insertNth]
          have hd := deriv_comp_update_eq_fderiv_single z_t i (hG.differentiable one_ne_zero _)
          have hzt_i : z_t i = t := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i t y
          rw [hzt_i, ← heq] at hd
          exact hd
      have hibp := integral_deriv_sq_mul_eq_logDensityMeasure_of_contDiff hφ hB hg_cd
        (fun _ ↦ hGM _) (fun t ↦ by rw [hg_deriv t, ← Real.norm_eq_abs]; exact h_fderiv_le _)
      simpa [he_eq, Fin.insertNth_apply_same, sq, g, hg_deriv] using hibp
    · simp only [hij, ↓reduceIte, zero_add]
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
      rw [prodLogDensityMeasure_def, ← hmp.integral_comp', ← hmp.integral_comp']
      have hint_lhs_prod : Integrable
          (fun p : ℝ × (Fin m → ℝ) ↦
            deriv φ ((e p) i) * deriv φ ((e p) (i.succAbove j')) * G (e p))
          (ν.prod (Measure.pi fun _ : Fin m ↦ ν)) :=
        (hmp.integrable_comp_emb e.measurableEmbedding).2 hint_lhs
      have hint_rhs_prod : Integrable
          (fun p : ℝ × (Fin m → ℝ) ↦
            deriv φ ((e p) (i.succAbove j')) * fderiv ℝ G (e p) (Pi.single i 1))
          (ν.prod (Measure.pi fun _ : Fin m ↦ ν)) :=
        (hmp.integrable_comp_emb e.measurableEmbedding).2 hint_rhs2
      rw [integral_prod_symm _ hint_lhs_prod, integral_prod_symm _ hint_rhs_prod]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have he_eq : ∀ t : ℝ, e (t, y) = i.insertNth t y := fun _ ↦ rfl
      let z₀ : Fin (m + 1) → ℝ := i.insertNth 0 y
      let g : ℝ → ℝ := fun t ↦ G (i.insertNth t y)
      have hg_eq_upd : g = fun t ↦ G (Function.update z₀ i t) := by
        ext t; dsimp [g, z₀]; rw [Fin.update_insertNth]
      have hg_cd : ContDiff ℝ 1 g := by
        rw [hg_eq_upd]
        refine hG.comp (contDiff_pi.2 fun k ↦ ?_)
        rcases eq_or_ne k i with rfl | hki
        · simpa using contDiff_fun_id
        · simp [Function.update_of_ne hki, contDiff_const]
      have hg_deriv : ∀ t : ℝ, deriv g t = fderiv ℝ G (i.insertNth t y) (Pi.single i 1) :=
        fun t ↦ by
          let z_t : Fin (m + 1) → ℝ := i.insertNth t y
          have heq : g = fun s ↦ G (Function.update z_t i s) := by
            ext s; dsimp [g, z_t]; rw [Fin.update_insertNth]
          have hd := deriv_comp_update_eq_fderiv_single z_t i (hG.differentiable one_ne_zero _)
          have hzt_i : z_t i = t := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i t y
          rw [hzt_i, ← heq] at hd
          exact hd
      have hibp := integral_deriv_mul_eq_integral_deriv_logDensityMeasure_of_contDiff hφ hB hg_cd
        (fun _ ↦ hGM _) (fun t ↦ by rw [hg_deriv t, ← Real.norm_eq_abs]; exact h_fderiv_le _)
      have hibp_mul := congr_arg (fun v ↦ deriv φ (y j') * v) hibp
      rw [← integral_const_mul, ← integral_const_mul] at hibp_mul
      have hlhs_eq : (∫ t, deriv φ ((e (t, y)) i) * deriv φ ((e (t, y)) (i.succAbove j')) *
          G (e (t, y)) ∂ν) = ∫ t, deriv φ (y j') * (deriv φ t * g t) ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only [g]
        rw [he_eq t, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        ring
      have hrhs_eq : (∫ t, deriv φ ((e (t, y)) (i.succAbove j')) *
          fderiv ℝ G (e (t, y)) (Pi.single i 1) ∂ν) =
          ∫ t, deriv φ (y j') * deriv g t ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [he_eq t, Fin.insertNth_apply_succAbove, hg_deriv t]
      rw [hlhs_eq, hrhs_eq]
      exact hibp_mul

/-! ### 3. Second-order Stein identity for smooth bounded vector fields -/

/-- Single-term second-order integration by parts for $(i, j)$ on `prodLogDensityMeasure n φ`. -/
private lemma integral_deriv_mul_deriv_mul_mul_eq {n : ℕ} {φ : ℝ → ℝ}
    {f : (Fin n → ℝ) → Fin n → ℝ} {B M L H : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)]
    (hf : ContDiff ℝ 2 f) (hfM : ∀ z, ‖f z‖ ≤ M)
    (hfL : ∀ z, ‖fderiv ℝ f z‖ ≤ L) (hfH : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ H)
    (i j : Fin n) :
    ∫ z, deriv φ (z i) * deriv φ (z j) * (f z i * f z j) ∂(prodLogDensityMeasure n φ) =
      (if i = j then
        ∫ z, deriv (deriv φ) (z i) * (f z i) ^ 2 ∂(prodLogDensityMeasure n φ)
      else 0) +
      ∫ z, (deriv φ (z j) * f z j * fderiv ℝ f z (Pi.single i 1) i +
        deriv φ (z i) * f z i * fderiv ℝ f z (Pi.single j 1) j +
        fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j -
        fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j)
        ∂(prodLogDensityMeasure n φ) := by
  set μ := prodLogDensityMeasure n φ
  have hM0 : 0 ≤ |M| := abs_nonneg M
  have hL0 : 0 ≤ |L| := abs_nonneg L
  have hH0 : 0 ≤ |H| := abs_nonneg H
  have hf_coord_M : ∀ k z, |f z k| ≤ |M| := fun k z ↦
    ((norm_le_pi_norm (f z) k).trans (hfM z)).trans (le_abs_self M)
  have hf_diff : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdf_diff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hf_coord_cd : ∀ k, ContDiff ℝ 2 (fun z ↦ f z k) := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).contDiff.comp hf
  have hf_coord_fderiv : ∀ k z v,
      fderiv ℝ (fun w ↦ f w k) z v = fderiv ℝ f z v k := fun k z v ↦ by
    have hp : HasFDerivAt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k)
        (ContinuousLinearMap.proj k) (f z) :=
      ContinuousLinearMap.hasFDerivAt _
    exact congr_fun (congr_arg DFunLike.coe (hp.comp z (hf_diff z).hasFDerivAt).fderiv) v
  have hf_coord_norm_L : ∀ k z, ‖fderiv ℝ (fun w ↦ f w k) z‖ ≤ |L| := fun k z ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ hL0 fun v ↦ ?_
    rw [hf_coord_fderiv]
    calc ‖fderiv ℝ f z v k‖
      _ ≤ ‖fderiv ℝ f z v‖ := norm_le_pi_norm _ k
      _ ≤ ‖fderiv ℝ f z‖ * ‖v‖ := (fderiv ℝ f z).le_opNorm v
      _ ≤ |L| * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((hfL z).trans (le_abs_self L)) (norm_nonneg v)
  have hf_partial_L : ∀ k l z, |fderiv ℝ f z (Pi.single l 1) k| ≤ |L| := fun k l z ↦ by
    have hs : ‖(Pi.single l (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by simp [Pi.norm_single]
    rw [← Real.norm_eq_abs, ← hf_coord_fderiv]
    calc ‖fderiv ℝ (fun w ↦ f w k) z (Pi.single l 1)‖
      _ ≤ ‖fderiv ℝ (fun w ↦ f w k) z‖ * ‖(Pi.single l (1 : ℝ) : Fin n → ℝ)‖ :=
        (fderiv ℝ _ z).le_opNorm _
      _ ≤ |L| * 1 := mul_le_mul (hf_coord_norm_L k z) hs (norm_nonneg _) hL0
      _ = |L| := mul_one _
  let G₁ : (Fin n → ℝ) → ℝ := fun z ↦ f z i * f z j
  have hG₁_cd : ContDiff ℝ 1 G₁ :=
    ((hf_coord_cd i).of_le one_le_two).mul ((hf_coord_cd j).of_le one_le_two)
  have hG₁_M : ∀ z, |G₁ z| ≤ |M| * |M| := fun z ↦ by
    dsimp [G₁]; rw [abs_mul]
    exact mul_le_mul (hf_coord_M i z) (hf_coord_M j z) (abs_nonneg _) hM0
  have hG₁_fderiv : ∀ z v, fderiv ℝ G₁ z v =
      f z i * fderiv ℝ f z v j + fderiv ℝ f z v i * f z j := fun z v ↦ by
    have hd_i := ((hf_coord_cd i).differentiable two_ne_zero z).hasFDerivAt
    have hd_j := ((hf_coord_cd j).differentiable two_ne_zero z).hasFDerivAt
    have happ := congr_fun (congr_arg DFunLike.coe (hd_i.fun_mul hd_j).fderiv) v
    simpa [G₁, hf_coord_fderiv, mul_comm] using happ
  have hG₁_L : ∀ z, ‖fderiv ℝ G₁ z‖ ≤ 2 * |M| * |L| := fun z ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hG₁_fderiv z v, Real.norm_eq_abs]
    have h1 : |f z i * fderiv ℝ f z v j| ≤ |M| * |L| * ‖v‖ := by
      rw [abs_mul, ← hf_coord_fderiv j z v, ← Real.norm_eq_abs]
      calc |f z i| * ‖fderiv ℝ (fun w ↦ f w j) z v‖
        _ ≤ |M| * (|L| * ‖v‖) := mul_le_mul (hf_coord_M i z)
          (((fderiv ℝ _ z).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hf_coord_norm_L j z) (norm_nonneg v)))
          (norm_nonneg _) hM0
        _ = |M| * |L| * ‖v‖ := by ring
    have h2 : |fderiv ℝ f z v i * f z j| ≤ |M| * |L| * ‖v‖ := by
      rw [abs_mul, mul_comm, ← hf_coord_fderiv i z v, ← Real.norm_eq_abs]
      calc |f z j| * ‖fderiv ℝ (fun w ↦ f w i) z v‖
        _ ≤ |M| * (|L| * ‖v‖) := mul_le_mul (hf_coord_M j z)
          (((fderiv ℝ _ z).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hf_coord_norm_L i z) (norm_nonneg v)))
          (norm_nonneg _) hM0
        _ = |M| * |L| * ‖v‖ := by ring
    calc |f z i * fderiv ℝ f z v j + fderiv ℝ f z v i * f z j|
      _ ≤ |f z i * fderiv ℝ f z v j| + |fderiv ℝ f z v i * f z j| := abs_add_le _ _
      _ ≤ |M| * |L| * ‖v‖ + |M| * |L| * ‖v‖ := add_le_add h1 h2
      _ = 2 * |M| * |L| * ‖v‖ := by ring
  have hstep1 := integral_deriv_mul_deriv_mul_eq_prodLogDensityMeasure_of_contDiff
    hφ hB hG₁_cd hG₁_M hG₁_L i j
  have h_eval2 : ∀ k a b z,
      fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single b 1) k) z (Pi.single a 1) =
        fderiv ℝ (fderiv ℝ f) z (Pi.single a 1) (Pi.single b 1) k := fun k a b z ↦ by
    have h_in : HasFDerivAt (fun w ↦ fderiv ℝ f w (Pi.single b 1))
        ((fderiv ℝ (fderiv ℝ f) z).flip (Pi.single b 1)) z := by
      simpa using ((hdf_diff z).hasFDerivAt.clm_apply (hasFDerivAt_const _ _))
    have hp : HasFDerivAt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k)
        (ContinuousLinearMap.proj k) (fderiv ℝ f z (Pi.single b 1)) :=
      ContinuousLinearMap.hasFDerivAt _
    exact congr_fun (congr_arg DFunLike.coe (hp.comp z h_in).fderiv) (Pi.single a 1)
  have h_partial_cd : ∀ k b, ContDiff ℝ 1 (fun w ↦ fderiv ℝ f w (Pi.single b 1) k) := fun k b ↦ by
    have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).contDiff.comp
      (h1.clm_apply contDiff_const)
  have h_partial_fderiv_norm : ∀ k b z,
      ‖fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single b 1) k) z‖ ≤ |H| := fun k b z ↦ by
    have h_in : HasFDerivAt (fun w ↦ fderiv ℝ f w (Pi.single b 1))
        ((fderiv ℝ (fderiv ℝ f) z).flip (Pi.single b 1)) z := by
      simpa using ((hdf_diff z).hasFDerivAt.clm_apply (hasFDerivAt_const _ _))
    have hp : HasFDerivAt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k)
        (ContinuousLinearMap.proj k) (fderiv ℝ f z (Pi.single b 1)) :=
      ContinuousLinearMap.hasFDerivAt _
    have hfd := (hp.comp z h_in).fderiv
    refine ContinuousLinearMap.opNorm_le_bound _ hH0 fun v ↦ ?_
    have happ : fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single b 1) k) z v =
        fderiv ℝ (fderiv ℝ f) z v (Pi.single b 1) k :=
      congr_fun (congr_arg DFunLike.coe hfd) v
    rw [happ]
    have hs_b : ‖(Pi.single b (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by simp [Pi.norm_single]
    calc ‖fderiv ℝ (fderiv ℝ f) z v (Pi.single b 1) k‖
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) z v (Pi.single b 1)‖ := norm_le_pi_norm _ k
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) z v‖ * ‖(Pi.single b (1 : ℝ) : Fin n → ℝ)‖ :=
        (fderiv ℝ (fderiv ℝ f) z v).le_opNorm _
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) z v‖ * 1 :=
        mul_le_mul_of_nonneg_left hs_b (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ f) z v‖ := mul_one _
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) z‖ * ‖v‖ := (fderiv ℝ (fderiv ℝ f) z).le_opNorm v
      _ ≤ |H| * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((hfH z).trans (le_abs_self H)) (norm_nonneg v)
  let G₂ : (Fin n → ℝ) → ℝ := fun z ↦ f z i * fderiv ℝ f z (Pi.single i 1) j
  let G₃ : (Fin n → ℝ) → ℝ := fun z ↦ f z i * fderiv ℝ f z (Pi.single j 1) j
  have hG₂_cd : ContDiff ℝ 1 G₂ := ((hf_coord_cd i).of_le one_le_two).mul (h_partial_cd j i)
  have hG₃_cd : ContDiff ℝ 1 G₃ := ((hf_coord_cd i).of_le one_le_two).mul (h_partial_cd j j)
  have hG₂_M : ∀ z, |G₂ z| ≤ |M| * |L| := fun z ↦ by
    dsimp [G₂]; rw [abs_mul]
    exact mul_le_mul (hf_coord_M i z) (hf_partial_L j i z) (abs_nonneg _) hM0
  have hG₃_M : ∀ z, |G₃ z| ≤ |M| * |L| := fun z ↦ by
    dsimp [G₃]; rw [abs_mul]
    exact mul_le_mul (hf_coord_M i z) (hf_partial_L j j z) (abs_nonneg _) hM0
  have hG₂_fderiv : ∀ z v, fderiv ℝ G₂ z v =
      f z i * fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single i 1) j) z v +
        fderiv ℝ f z v i * fderiv ℝ f z (Pi.single i 1) j := fun z v ↦ by
    have hd1 := ((hf_coord_cd i).differentiable two_ne_zero z).hasFDerivAt
    have hd2 := ((h_partial_cd j i).differentiable one_ne_zero z).hasFDerivAt
    have happ := congr_fun (congr_arg DFunLike.coe (hd1.fun_mul hd2).fderiv) v
    simpa [G₂, hf_coord_fderiv, mul_comm] using happ
  have hG₃_fderiv : ∀ z v, fderiv ℝ G₃ z v =
      f z i * fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single j 1) j) z v +
        fderiv ℝ f z v i * fderiv ℝ f z (Pi.single j 1) j := fun z v ↦ by
    have hd1 := ((hf_coord_cd i).differentiable two_ne_zero z).hasFDerivAt
    have hd2 := ((h_partial_cd j j).differentiable one_ne_zero z).hasFDerivAt
    have happ := congr_fun (congr_arg DFunLike.coe (hd1.fun_mul hd2).fderiv) v
    simpa [G₃, hf_coord_fderiv, mul_comm] using happ
  have hG₂_L : ∀ z, ‖fderiv ℝ G₂ z‖ ≤ |M| * |H| + |L| * |L| := fun z ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hG₂_fderiv z v, Real.norm_eq_abs]
    have h1 : |f z i * fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single i 1) j) z v| ≤
        |M| * |H| * ‖v‖ := by
      rw [abs_mul, ← Real.norm_eq_abs (fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single i 1) j) z v)]
      calc |f z i| * ‖fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single i 1) j) z v‖
        _ ≤ |M| * (|H| * ‖v‖) := mul_le_mul (hf_coord_M i z)
          (((fderiv ℝ _ z).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (h_partial_fderiv_norm j i z) (norm_nonneg v)))
          (norm_nonneg _) hM0
        _ = |M| * |H| * ‖v‖ := by ring
    have h2 : |fderiv ℝ f z v i * fderiv ℝ f z (Pi.single i 1) j| ≤ |L| * |L| * ‖v‖ := by
      rw [abs_mul, mul_comm, ← hf_coord_fderiv i z v,
        ← Real.norm_eq_abs (fderiv ℝ (fun w ↦ f w i) z v)]
      calc |fderiv ℝ f z (Pi.single i 1) j| * ‖fderiv ℝ (fun w ↦ f w i) z v‖
        _ ≤ |L| * (|L| * ‖v‖) := mul_le_mul (hf_partial_L j i z)
          (((fderiv ℝ _ z).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hf_coord_norm_L i z) (norm_nonneg v)))
          (norm_nonneg _) hL0
        _ = |L| * |L| * ‖v‖ := by ring
    calc |f z i * fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single i 1) j) z v +
            fderiv ℝ f z v i * fderiv ℝ f z (Pi.single i 1) j|
      _ ≤ |f z i * fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single i 1) j) z v| +
            |fderiv ℝ f z v i * fderiv ℝ f z (Pi.single i 1) j| := abs_add_le _ _
      _ ≤ |M| * |H| * ‖v‖ + |L| * |L| * ‖v‖ := add_le_add h1 h2
      _ = (|M| * |H| + |L| * |L|) * ‖v‖ := by ring
  have hG₃_L : ∀ z, ‖fderiv ℝ G₃ z‖ ≤ |M| * |H| + |L| * |L| := fun z ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hG₃_fderiv z v, Real.norm_eq_abs]
    have h1 : |f z i * fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single j 1) j) z v| ≤
        |M| * |H| * ‖v‖ := by
      rw [abs_mul, ← Real.norm_eq_abs (fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single j 1) j) z v)]
      calc |f z i| * ‖fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single j 1) j) z v‖
        _ ≤ |M| * (|H| * ‖v‖) := mul_le_mul (hf_coord_M i z)
          (((fderiv ℝ _ z).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (h_partial_fderiv_norm j j z) (norm_nonneg v)))
          (norm_nonneg _) hM0
        _ = |M| * |H| * ‖v‖ := by ring
    have h2 : |fderiv ℝ f z v i * fderiv ℝ f z (Pi.single j 1) j| ≤ |L| * |L| * ‖v‖ := by
      rw [abs_mul, mul_comm, ← hf_coord_fderiv i z v,
        ← Real.norm_eq_abs (fderiv ℝ (fun w ↦ f w i) z v)]
      calc |fderiv ℝ f z (Pi.single j 1) j| * ‖fderiv ℝ (fun w ↦ f w i) z v‖
        _ ≤ |L| * (|L| * ‖v‖) := mul_le_mul (hf_partial_L j j z)
          (((fderiv ℝ _ z).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hf_coord_norm_L i z) (norm_nonneg v)))
          (norm_nonneg _) hL0
        _ = |L| * |L| * ‖v‖ := by ring
    calc |f z i * fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single j 1) j) z v +
            fderiv ℝ f z v i * fderiv ℝ f z (Pi.single j 1) j|
      _ ≤ |f z i * fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single j 1) j) z v| +
            |fderiv ℝ f z v i * fderiv ℝ f z (Pi.single j 1) j| := abs_add_le _ _
      _ ≤ |M| * |H| * ‖v‖ + |L| * |L| * ‖v‖ := add_le_add h1 h2
      _ = (|M| * |H| + |L| * |L|) * ‖v‖ := by ring
  have hibp_G₂ := integral_deriv_mul_eq_integral_fderiv_prodLogDensityMeasure_of_contDiff
    hφ hB hG₂_cd hG₂_M hG₂_L j
  have hibp_G₃ := integral_deriv_mul_eq_integral_fderiv_prodLogDensityMeasure_of_contDiff
    hφ hB hG₃_cd hG₃_M hG₃_L i
  have h_schwarz_j : ∀ z,
      fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single i 1) j) z (Pi.single j 1) =
      fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single j 1) j) z (Pi.single i 1) := fun z ↦ by
    have hsymm : IsSymmSndFDerivAt ℝ f z := (hf.contDiffAt).isSymmSndFDerivAt (by simp)
    rw [h_eval2 j j i z, h_eval2 j i j z, hsymm.eq (Pi.single j 1) (Pi.single i 1)]
  have hint_φ' : ∀ k : Fin n, Integrable (fun z : Fin n → ℝ ↦ deriv φ (z k)) μ := fun k ↦ by
    rw [show μ = Measure.pi (fun _ : Fin n ↦ logDensityMeasure φ) from rfl]
    exact MeasureTheory.integrable_comp_eval (integrable_deriv_logDensityMeasure hφ hB)
  have hint_bdd : ∀ (q : (Fin n → ℝ) → ℝ), Continuous q → ∀ C : ℝ, (∀ z, |q z| ≤ C) →
      Integrable q μ := fun q hq C hC ↦
    Integrable.of_bound hq.aestronglyMeasurable C
      (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hC z)
  have hint_score_bdd : ∀ (k : Fin n) (q : (Fin n → ℝ) → ℝ), Continuous q → ∀ C : ℝ,
      (∀ z, |q z| ≤ C) → Integrable (fun z ↦ deriv φ (z k) * q z) μ := fun k q hq C hC ↦ by
    refine ((hint_φ' k).norm.const_mul (|C|)).mono' ?_ (Eventually.of_forall fun z ↦ ?_)
    · exact ((hφ.differentiable_deriv_two.continuous.comp (continuous_apply k)).mul
        hq).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hC' : |q z| ≤ |C| := (hC z).trans (le_abs_self C)
      calc |deriv φ (z k)| * |q z|
        _ ≤ |deriv φ (z k)| * |C| := by gcongr
        _ = |C| * |deriv φ (z k)| := mul_comm _ _
  have hint_t1 : Integrable (fun z ↦ deriv φ (z j) * G₂ z) μ :=
    hint_score_bdd j _ hG₂_cd.continuous (|M| * |L|) hG₂_M
  have hint_t2 : Integrable
      (fun z ↦ deriv φ (z j) * (f z j * fderiv ℝ f z (Pi.single i 1) i)) μ :=
    hint_score_bdd j _ (((hf_coord_cd j).continuous).mul (h_partial_cd i i).continuous)
      (|M| * |L|) (fun z ↦ by
        rw [abs_mul]; exact mul_le_mul (hf_coord_M j z) (hf_partial_L i i z) (abs_nonneg _) hM0)
  have hint_t3 : Integrable (fun z ↦ deriv φ (z i) * G₃ z) μ :=
    hint_score_bdd i _ hG₃_cd.continuous (|M| * |L|) hG₃_M
  have hint_p1 : Integrable
      (fun z ↦ fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j) μ :=
    hint_bdd _ ((h_partial_cd i j).continuous.mul (h_partial_cd j i).continuous)
      (|L| * |L|) (fun z ↦ by
        rw [abs_mul]; exact mul_le_mul (hf_partial_L i j z) (hf_partial_L j i z) (abs_nonneg _) hL0)
  have hint_p2 : Integrable
      (fun z ↦ fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j) μ :=
    hint_bdd _ ((h_partial_cd i i).continuous.mul (h_partial_cd j j).continuous)
      (|L| * |L|) (fun z ↦ by
        rw [abs_mul]; exact mul_le_mul (hf_partial_L i i z) (hf_partial_L j j z) (abs_nonneg _) hL0)
  have hint_sec : Integrable
      (fun z ↦ f z i * fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single j 1) j) z (Pi.single i 1)) μ := by
    have hc : Continuous
        (fun z ↦ f z i * fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single j 1) j) z (Pi.single i 1)) :=
      (hf_coord_cd i).continuous.mul
        (((h_partial_cd j j).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    refine hint_bdd _ hc (|M| * |H|) (fun z ↦ ?_)
    rw [abs_mul,
      ← Real.norm_eq_abs (fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single j 1) j) z (Pi.single i 1))]
    have hs : ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by simp [Pi.norm_single]
    have hb : ‖fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single j 1) j) z (Pi.single i 1)‖ ≤ |H| := by
      calc ‖fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single j 1) j) z (Pi.single i 1)‖
        _ ≤ ‖fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single j 1) j) z‖ *
            ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ := (fderiv ℝ _ z).le_opNorm _
        _ ≤ |H| * 1 := mul_le_mul (h_partial_fderiv_norm j j z) hs (norm_nonneg _) hH0
        _ = |H| := mul_one _
    exact mul_le_mul (hf_coord_M i z) hb (norm_nonneg _) hM0
  have hG₂_int_eq : ∫ z, deriv φ (z j) * G₂ z ∂μ =
      (∫ z, f z i * fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single j 1) j) z (Pi.single i 1) ∂μ) +
        ∫ z, fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j ∂μ := by
    rw [hibp_G₂, ← integral_add hint_sec hint_p1]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change fderiv ℝ G₂ z (Pi.single j 1) = _
    rw [hG₂_fderiv, h_schwarz_j]
  have hG₃_int_eq : ∫ z, deriv φ (z i) * G₃ z ∂μ =
      (∫ z, f z i * fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single j 1) j) z (Pi.single i 1) ∂μ) +
        ∫ z, fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j ∂μ := by
    rw [hibp_G₃, ← integral_add hint_sec hint_p2]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change fderiv ℝ G₃ z (Pi.single i 1) = _
    rw [hG₃_fderiv]
  have hstep1_split : ∫ z, deriv φ (z j) * fderiv ℝ G₁ z (Pi.single i 1) ∂μ =
      (∫ z, deriv φ (z j) * G₂ z ∂μ) +
        ∫ z, deriv φ (z j) * (f z j * fderiv ℝ f z (Pi.single i 1) i) ∂μ := by
    rw [← integral_add hint_t1 hint_t2]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change deriv φ (z j) * fderiv ℝ G₁ z (Pi.single i 1) =
      deriv φ (z j) * G₂ z + deriv φ (z j) * (f z j * fderiv ℝ f z (Pi.single i 1) i)
    dsimp only [G₂]
    rw [hG₁_fderiv]
    ring
  have hrhs_split : ∫ z, (deriv φ (z j) * f z j * fderiv ℝ f z (Pi.single i 1) i +
        deriv φ (z i) * f z i * fderiv ℝ f z (Pi.single j 1) j +
        fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j -
        fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j) ∂μ =
      (∫ z, deriv φ (z j) * (f z j * fderiv ℝ f z (Pi.single i 1) i) ∂μ) +
        (∫ z, deriv φ (z i) * G₃ z ∂μ) +
        (∫ z, fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j ∂μ) -
        (∫ z, fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j ∂μ) := by
    have hsub := integral_sub (μ := μ)
      (f := fun z ↦ (deriv φ (z j) * (f z j * fderiv ℝ f z (Pi.single i 1) i) +
        deriv φ (z i) * G₃ z) + fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j)
      (g := fun z ↦ fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j)
      ((hint_t2.add hint_t3).add hint_p1) hint_p2
    have hadd1 := integral_add (μ := μ)
      (f := fun z ↦ deriv φ (z j) * (f z j * fderiv ℝ f z (Pi.single i 1) i) +
        deriv φ (z i) * G₃ z)
      (g := fun z ↦ fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j)
      (hint_t2.add hint_t3) hint_p1
    have hadd2 := integral_add (μ := μ) hint_t2 hint_t3
    have hcongr : ∫ z, (deriv φ (z j) * f z j * fderiv ℝ f z (Pi.single i 1) i +
          deriv φ (z i) * f z i * fderiv ℝ f z (Pi.single j 1) j +
          fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j -
          fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j) ∂μ =
        ∫ z, (((deriv φ (z j) * (f z j * fderiv ℝ f z (Pi.single i 1) i) +
          deriv φ (z i) * G₃ z) +
          fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j) -
          fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp [G₃]; ring)
    rw [hcongr]
    exact by
      have h1 := hsub; have h2 := hadd1; have h3 := hadd2
      change _ = _ at h1 h2 h3
      rw [h1, h2, h3]
  have hdiag : (if i = j then ∫ z, deriv (deriv φ) (z i) * G₁ z ∂μ else 0) =
      (if i = j then ∫ z, deriv (deriv φ) (z i) * (f z i) ^ 2 ∂μ else 0) := by
    split_ifs with hij
    · subst hij
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp [G₁]; ring
    · rfl
  change ∫ z, deriv φ (z i) * deriv φ (z j) * G₁ z ∂μ = _
  rw [hstep1, hdiag, hstep1_split, hrhs_split, hG₂_int_eq, hG₃_int_eq]
  ring

/-- **Bellec–Zhang second-order Stein identity** for smooth bounded vector
fields with bounded first and second derivatives under `prodLogDensityMeasure n φ`. -/
theorem secondOrderStein_eq_of_contDiff {n : ℕ} {φ : ℝ → ℝ}
    {f : (Fin n → ℝ) → Fin n → ℝ} {B M L H : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)]
    (hf : ContDiff ℝ 2 f) (hfM : ∀ z, ‖f z‖ ≤ M)
    (hfL : ∀ z, ‖fderiv ℝ f z‖ ≤ L) (hfH : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ H) :
    ∫ z, ((∑ i, deriv φ (z i) * f z i) - ∑ i, fderiv ℝ f z (Pi.single i 1) i) ^ 2
        ∂(prodLogDensityMeasure n φ) =
      ∫ z, (∑ i, deriv (deriv φ) (z i) * (f z i) ^ 2 +
          ∑ i, ∑ j, fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j)
        ∂(prodLogDensityMeasure n φ) := by
  set μ := prodLogDensityMeasure n φ
  have hM0 : 0 ≤ |M| := abs_nonneg M
  have hL0 : 0 ≤ |L| := abs_nonneg L
  have hf_coord_M : ∀ k z, |f z k| ≤ |M| := fun k z ↦
    ((norm_le_pi_norm (f z) k).trans (hfM z)).trans (le_abs_self M)
  have hf_partial_L : ∀ k l z, |fderiv ℝ f z (Pi.single l 1) k| ≤ |L| := fun k l z ↦ by
    have hs : ‖(Pi.single l (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by simp [Pi.norm_single]
    have h1 : ‖fderiv ℝ f z (Pi.single l 1)‖ ≤ |L| := by
      calc ‖fderiv ℝ f z (Pi.single l 1)‖
        _ ≤ ‖fderiv ℝ f z‖ * ‖(Pi.single l (1 : ℝ) : Fin n → ℝ)‖ := (fderiv ℝ f z).le_opNorm _
        _ ≤ |L| * 1 := mul_le_mul ((hfL z).trans (le_abs_self L)) hs (norm_nonneg _) hL0
        _ = |L| := mul_one _
    exact (norm_le_pi_norm _ k).trans h1
  have h_partial_cd : ∀ k b, ContDiff ℝ 1 (fun w ↦ fderiv ℝ f w (Pi.single b 1) k) := fun k b ↦ by
    have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).contDiff.comp
      (h1.clm_apply contDiff_const)
  have hf_coord_cd : ∀ k, ContDiff ℝ 2 (fun z ↦ f z k) := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).contDiff.comp hf
  have hc_d2 : Continuous (deriv (deriv φ)) :=
    (hφ.deriv' : ContDiff ℝ (1 : ℕ) (deriv φ)).continuous_deriv le_rfl
  have hint_φ' : ∀ k : Fin n, Integrable (fun z : Fin n → ℝ ↦ deriv φ (z k)) μ := fun k ↦ by
    rw [show μ = Measure.pi (fun _ : Fin n ↦ logDensityMeasure φ) from rfl]
    exact MeasureTheory.integrable_comp_eval (integrable_deriv_logDensityMeasure hφ hB)
  have hint_A : ∀ i j : Fin n,
      Integrable (fun z ↦ deriv φ (z i) * deriv φ (z j) * (f z i * f z j)) μ := fun i j ↦ by
    have hij := integrable_deriv_mul_deriv_prodLogDensityMeasure hφ hB i j
    refine (hij.norm.const_mul (|M| * |M|)).mono' ?_ (Eventually.of_forall fun z ↦ ?_)
    · have hc : Continuous (deriv φ) := hφ.differentiable_deriv_two.continuous
      exact (((hc.comp (continuous_apply i)).mul (hc.comp (continuous_apply j))).mul
        ((hf_coord_cd i).continuous.mul (hf_coord_cd j).continuous)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hMM : |f z i| * |f z j| ≤ |M| * |M| :=
        mul_le_mul (hf_coord_M i z) (hf_coord_M j z) (abs_nonneg _) hM0
      calc |deriv φ (z i) * deriv φ (z j)| * |f z i * f z j|
        _ = |deriv φ (z i) * deriv φ (z j)| * (|f z i| * |f z j|) := by rw [abs_mul (f z i) (f z j)]
        _ ≤ |deriv φ (z i) * deriv φ (z j)| * (|M| * |M|) := by gcongr
        _ = |M| * |M| * |deriv φ (z i) * deriv φ (z j)| := by ring
  have hint_cross : ∀ i j : Fin n,
      Integrable (fun z ↦ deriv φ (z i) * f z i * fderiv ℝ f z (Pi.single j 1) j) μ :=
    fun i j ↦ by
      refine ((hint_φ' i).norm.const_mul (|M| * |L|)).mono' ?_ (Eventually.of_forall fun z ↦ ?_)
      · have hc : Continuous (deriv φ) := hφ.differentiable_deriv_two.continuous
        exact (((hc.comp (continuous_apply i)).mul (hf_coord_cd i).continuous).mul
          (h_partial_cd j j).continuous).aestronglyMeasurable
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
        have hML : |f z i| * |fderiv ℝ f z (Pi.single j 1) j| ≤ |M| * |L| :=
          mul_le_mul (hf_coord_M i z) (hf_partial_L j j z) (abs_nonneg _) hM0
        calc |deriv φ (z i)| * |f z i| * |fderiv ℝ f z (Pi.single j 1) j|
          _ = |deriv φ (z i)| * (|f z i| * |fderiv ℝ f z (Pi.single j 1) j|) := by ring
          _ ≤ |deriv φ (z i)| * (|M| * |L|) := by gcongr
          _ = |M| * |L| * |deriv φ (z i)| := by ring
  have hint_tr2 : ∀ i j : Fin n,
      Integrable (fun z ↦ fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j) μ :=
    fun i j ↦ Integrable.of_bound
      ((h_partial_cd i i).continuous.mul (h_partial_cd j j).continuous).aestronglyMeasurable
      (|L| * |L|) (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_partial_L i i z) (hf_partial_L j j z) (abs_nonneg _) hL0)
  have hint_Vsq : ∀ i j : Fin n,
      Integrable (fun z ↦ fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j) μ :=
    fun i j ↦ Integrable.of_bound
      ((h_partial_cd i j).continuous.mul (h_partial_cd j i).continuous).aestronglyMeasurable
      (|L| * |L|) (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_partial_L i j z) (hf_partial_L j i z) (abs_nonneg _) hL0)
  have hint_hess : ∀ i : Fin n,
      Integrable (fun z ↦ deriv (deriv φ) (z i) * (f z i) ^ 2) μ := fun i ↦
    Integrable.of_bound
      ((hc_d2.comp (continuous_apply i)).mul
        ((hf_coord_cd i).continuous.pow 2)).aestronglyMeasurable
      (|B| * |M| ^ 2) (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f z i))]
        have hsq : (f z i) ^ 2 ≤ |M| ^ 2 := by
          rw [← sq_abs (f z i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf_coord_M i z) 2
        exact mul_le_mul ((hB _).trans (le_abs_self B)) hsq (sq_nonneg _) (abs_nonneg _))
  have hexpand : ∀ z : Fin n → ℝ,
      ((∑ i, deriv φ (z i) * f z i) - ∑ i, fderiv ℝ f z (Pi.single i 1) i) ^ 2 =
        ∑ i, ∑ j, (deriv φ (z i) * deriv φ (z j) * (f z i * f z j) -
          deriv φ (z i) * f z i * fderiv ℝ f z (Pi.single j 1) j -
          deriv φ (z j) * f z j * fderiv ℝ f z (Pi.single i 1) i +
          fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j) := fun z ↦ by
    have h1 : (∑ i, deriv φ (z i) * f z i) ^ 2 =
        ∑ i, ∑ j, deriv φ (z i) * deriv φ (z j) * (f z i * f z j) := by
      rw [sq, Fintype.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ i, deriv φ (z i) * f z i) * (∑ j, fderiv ℝ f z (Pi.single j 1) j) =
        ∑ i, ∑ j, deriv φ (z i) * f z i * fderiv ℝ f z (Pi.single j 1) j :=
      Fintype.sum_mul_sum _ _
    have h3 : (∑ i, deriv φ (z i) * f z i) * (∑ j, fderiv ℝ f z (Pi.single j 1) j) =
        ∑ i, ∑ j, deriv φ (z j) * f z j * fderiv ℝ f z (Pi.single i 1) i := by
      rw [Finset.sum_comm, Fintype.sum_mul_sum]
    have h4 : (∑ i, fderiv ℝ f z (Pi.single i 1) i) ^ 2 =
        ∑ i, ∑ j, fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j := by
      rw [sq, Fintype.sum_mul_sum]
    have hring : ((∑ i, deriv φ (z i) * f z i) - ∑ i, fderiv ℝ f z (Pi.single i 1) i) ^ 2 =
        (∑ i, deriv φ (z i) * f z i) ^ 2 -
          (∑ i, deriv φ (z i) * f z i) * (∑ j, fderiv ℝ f z (Pi.single j 1) j) -
          (∑ i, deriv φ (z i) * f z i) * (∑ j, fderiv ℝ f z (Pi.single j 1) j) +
          (∑ i, fderiv ℝ f z (Pi.single i 1) i) ^ 2 := by ring
    rw [hring, h1]
    nth_rw 1 [h2]
    rw [h3, h4]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp_rw [hexpand]
  have hint_term : ∀ i j : Fin n, Integrable (fun z ↦
      deriv φ (z i) * deriv φ (z j) * (f z i * f z j) -
        deriv φ (z i) * f z i * fderiv ℝ f z (Pi.single j 1) j -
        deriv φ (z j) * f z j * fderiv ℝ f z (Pi.single i 1) i +
        fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j) μ :=
    fun i j ↦ (((hint_A i j).sub (hint_cross i j)).sub (hint_cross j i)).add (hint_tr2 i j)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_term i j]
  have h_each : ∀ i j : Fin n,
      ∫ z, (deriv φ (z i) * deriv φ (z j) * (f z i * f z j) -
          deriv φ (z i) * f z i * fderiv ℝ f z (Pi.single j 1) j -
          deriv φ (z j) * f z j * fderiv ℝ f z (Pi.single i 1) i +
          fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j) ∂μ =
        (if i = j then ∫ z, deriv (deriv φ) (z i) * (f z i) ^ 2 ∂μ else 0) +
          ∫ z, fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j ∂μ := fun i j ↦ by
    have ha1 := integral_add (μ := μ)
      (((hint_A i j).sub (hint_cross i j)).sub (hint_cross j i)) (hint_tr2 i j)
    have hs1 := integral_sub (μ := μ) ((hint_A i j).sub (hint_cross i j)) (hint_cross j i)
    have hs2 := integral_sub (μ := μ) (hint_A i j) (hint_cross i j)
    have hb1 := integral_sub (μ := μ)
      (((hint_cross j i).add (hint_cross i j)).add (hint_Vsq i j)) (hint_tr2 i j)
    have hb2 := integral_add (μ := μ) ((hint_cross j i).add (hint_cross i j)) (hint_Vsq i j)
    have hb3 := integral_add (μ := μ) (hint_cross j i) (hint_cross i j)
    have h_lhs_split : ∫ z, (deriv φ (z i) * deriv φ (z j) * (f z i * f z j) -
          deriv φ (z i) * f z i * fderiv ℝ f z (Pi.single j 1) j -
          deriv φ (z j) * f z j * fderiv ℝ f z (Pi.single i 1) i +
          fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j) ∂μ =
        ((∫ z, deriv φ (z i) * deriv φ (z j) * (f z i * f z j) ∂μ) -
          ∫ z, deriv φ (z i) * f z i * fderiv ℝ f z (Pi.single j 1) j ∂μ) -
          (∫ z, deriv φ (z j) * f z j * fderiv ℝ f z (Pi.single i 1) i ∂μ) +
          ∫ z, fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j ∂μ := by
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 hs1 hs2
      rw [← hs2, ← hs1, ← ha1]
    have h_rhs_split : ∫ z, (deriv φ (z j) * f z j * fderiv ℝ f z (Pi.single i 1) i +
          deriv φ (z i) * f z i * fderiv ℝ f z (Pi.single j 1) j +
          fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j -
          fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j) ∂μ =
        ((∫ z, deriv φ (z j) * f z j * fderiv ℝ f z (Pi.single i 1) i ∂μ) +
          ∫ z, deriv φ (z i) * f z i * fderiv ℝ f z (Pi.single j 1) j ∂μ) +
          (∫ z, fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j ∂μ) -
          ∫ z, fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j ∂μ := by
      dsimp only [Pi.add_apply, Pi.sub_apply] at hb1 hb2 hb3
      rw [← hb3, ← hb2, ← hb1]
    rw [h_lhs_split, integral_deriv_mul_deriv_mul_mul_eq hφ hB hf hfM hfL hfH i j, h_rhs_split]
    ring
  have hsum_lhs : (∑ i : Fin n, ∫ z, ∑ j : Fin n,
      (deriv φ (z i) * deriv φ (z j) * (f z i * f z j) -
        deriv φ (z i) * f z i * fderiv ℝ f z (Pi.single j 1) j -
        deriv φ (z j) * f z j * fderiv ℝ f z (Pi.single i 1) i +
        fderiv ℝ f z (Pi.single i 1) i * fderiv ℝ f z (Pi.single j 1) j) ∂μ) =
      (∑ i : Fin n, ∫ z, deriv (deriv φ) (z i) * (f z i) ^ 2 ∂μ) +
        ∑ i : Fin n, ∑ j : Fin n,
          ∫ z, fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j ∂μ := by
    trans ∑ i : Fin n, ∑ j : Fin n,
        ((if i = j then ∫ z, deriv (deriv φ) (z i) * (f z i) ^ 2 ∂μ else 0) +
          ∫ z, fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j ∂μ)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_term i j]
      exact Finset.sum_congr rfl fun j _ ↦ h_each i j
    · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsum_lhs, integral_add (integrable_finsetSum _ fun i _ ↦ hint_hess i)
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_Vsq i j),
    integral_finsetSum _ fun i _ ↦ hint_hess i,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_Vsq i j]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint_Vsq i j]

/-! ### 4. Extension to bounded Lipschitz vector fields & explicit $O(n)$ bounds -/

/-- **Bellec–Zhang second-order Stein identity for bounded Lipschitz vector fields**:
if $f : (\mathrm{Fin}\, n \to \mathbb{R}) \to (\mathrm{Fin}\, n \to \mathbb{R})$ is bounded
($\|f(z)\|_\infty \le M$) and $L$-Lipschitz, then the second-order Stein identity holds on
`prodLogDensityMeasure n φ` for its almost-everywhere Fréchet derivative `fderiv ℝ f`. -/
theorem secondOrderStein_eq_of_lipschitzWith {n : ℕ} {φ : ℝ → ℝ}
    {f : (Fin n → ℝ) → Fin n → ℝ} {B M : ℝ} {L : ℝ≥0}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)]
    (hfM : ∀ z, ‖f z‖ ≤ M) (hfL : LipschitzWith L f) :
    ∫ z, ((∑ i, deriv φ (z i) * f z i) - ∑ i, fderiv ℝ f z (Pi.single i 1) i) ^ 2
        ∂(prodLogDensityMeasure n φ) =
      ∫ z, (∑ i, deriv (deriv φ) (z i) * (f z i) ^ 2 +
          ∑ i, ∑ j, fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j)
        ∂(prodLogDensityMeasure n φ) := by
  set μ := prodLogDensityMeasure n φ
  have hac : μ ≪ volume := prodLogDensityMeasure_absolutelyContinuous n
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hfM 0)
  let ρ : ℕ → ContDiffBump (0 : Fin n → ℝ) := ContDiffBump.shrinking one_pos
  have hρ_out : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have hρ_ratio : ∀ᶠ k in atTop, (ρ k).rOut ≤ 2 * (ρ k).rIn :=
    Eventually.of_forall fun k ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos k).le
  let f_seq : ℕ → (Fin n → ℝ) → Fin n → ℝ :=
    fun k z i ↦ ((ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] (fun w ↦ f w i)) z
  have hf_coord_lip : ∀ i : Fin n, LipschitzWith L (fun w ↦ f w i) := fun i ↦
    LipschitzWith.of_dist_le_mul fun x y ↦
      ((dist_le_pi_dist _ _ i).trans (hfL.dist_le_mul x y))
  have hf_coord_M : ∀ (i : Fin n) z, |f z i| ≤ M := fun i z ↦
    (norm_le_pi_norm (f z) i).trans (hfM z)
  have hf_seq_cd : ∀ k, ContDiff ℝ 2 (f_seq k) := fun k ↦ by
    refine contDiff_pi.2 fun i ↦ ?_
    exact (((ρ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ k).contDiff_normed (hf_coord_lip i).continuous.locallyIntegrable :
      ContDiff ℝ ∞ (fun z ↦ f_seq k z i)).of_le (by simp))
  have hf_seq_M : ∀ k z, ‖f_seq k z‖ ≤ M := fun k z ↦ by
    refine (pi_norm_le_iff_of_nonneg hM0).2 fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_le.2 ((ρ k).normed_convolution_mem_Icc (μ := volume)
      (hf_coord_lip i).continuous.locallyIntegrable
      (Eventually.of_forall fun w ↦ abs_le.1 (hf_coord_M i w)) z)
  have hf_seq_lip : ∀ k, LipschitzWith L (f_seq k) := fun k ↦ by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_pi_le_iff (mul_nonneg L.coe_nonneg dist_nonneg)]
    intro i
    exact ((hf_coord_lip i).normed_convolution (ρ k)).dist_le_mul x y
  have hf_seq_L : ∀ k z, ‖fderiv ℝ (f_seq k) z‖ ≤ L := fun k z ↦
    norm_fderiv_le_of_lipschitz ℝ (hf_seq_lip k)
  have hf_seq_H : ∀ k, ∃ Hk : ℝ, ∀ z, ‖fderiv ℝ (fderiv ℝ (f_seq k)) z‖ ≤ Hk := fun k ↦ by
    let ψk : (Fin n → ℝ) → ℝ := (ρ k).normed volume
    let Ck : ℝ := ∑ _ : Fin n, ∫ y : Fin n → ℝ, ‖fderiv ℝ (fderiv ℝ ψk) y‖ ∂volume
    refine ⟨L + M * Ck, fun z ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _
      (add_nonneg L.coe_nonneg (mul_nonneg hM0 (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ norm_nonneg _))) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (add_nonneg L.coe_nonneg (mul_nonneg hM0 (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ norm_nonneg _))) (norm_nonneg u)) fun v ↦ ?_
    have h_pi : ‖fderiv ℝ (fderiv ℝ (f_seq k)) z u v‖ ≤
        ∑ i : Fin n, ‖fderiv ℝ (fderiv ℝ (f_seq k)) z u v i‖ :=
      (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2 fun i ↦
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    refine h_pi.trans ?_
    have h_each_i : ∀ i : Fin n,
        ‖fderiv ℝ (fderiv ℝ (f_seq k)) z u v i‖ ≤
          (M * ∫ y : Fin n → ℝ, ‖fderiv ℝ (fderiv ℝ ψk) y‖ ∂volume) *
            ‖u‖ * ‖v‖ := fun i ↦ by
      have hψk_cd : ContDiff ℝ ∞ ψk := (ρ k).contDiff_normed
      have hψk_cs : HasCompactSupport ψk := (ρ k).hasCompactSupport_normed
      have hψk_2 : ContDiff ℝ (2 : ℕ∞) ψk := hψk_cd.of_le (by simp)
      have h_eq1 : ∀ w, fderiv ℝ (f_seq k) w v i =
          ((fun y ↦ fderiv ℝ ψk y v) ⋆[lsmul ℝ ℝ, volume] (fun y ↦ f y i)) w := fun w ↦ by
        have hdf := (hf_seq_cd k).differentiable two_ne_zero w
        have hp : HasFDerivAt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
            (ContinuousLinearMap.proj i) (f_seq k w) := ContinuousLinearMap.hasFDerivAt _
        have hcoord : fderiv ℝ (f_seq k) w v i = fderiv ℝ (fun x ↦ f_seq k x i) w v :=
          (congr_fun (congr_arg DFunLike.coe (hp.comp w hdf.hasFDerivAt).fderiv) v).symm
        rw [hcoord]
        have hflip : (fun x ↦ f_seq k x i) = (fun y ↦ f y i) ⋆[(lsmul ℝ ℝ).flip, volume] ψk := by
          ext x; dsimp [f_seq]; rw [convolution_flip]
        rw [hflip, hψk_cs.fderiv_convolution_right_apply (lsmul ℝ ℝ).flip
          (hf_coord_lip i).continuous.locallyIntegrable (hψk_cd.of_le (by simp)) w v]
        exact congr_fun (convolution_flip (f := fun y ↦ f y i) (g := fun y ↦ fderiv ℝ ψk y v)
          (L := (lsmul ℝ ℝ).flip) (μ := volume)).symm w
      let η : (Fin n → ℝ) → ℝ := fun y ↦ fderiv ℝ ψk y v
      have hη_cd : ContDiff ℝ 1 η :=
        (hψk_2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
      have hη_cs : HasCompactSupport η :=
        (hψk_cs.fderiv ℝ).comp_left (g := fun A : (Fin n → ℝ) →L[ℝ] ℝ ↦ A v) (zero_apply v)
      have h_eq2 : fderiv ℝ (fderiv ℝ (f_seq k)) z u v i =
          fderiv ℝ (η ⋆[lsmul ℝ ℝ, volume] (fun y ↦ f y i)) z u := by
        have hd_2 : Differentiable ℝ (fderiv ℝ (f_seq k)) :=
          ((hf_seq_cd k).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
        have h_in : HasFDerivAt (fun w ↦ fderiv ℝ (f_seq k) w v)
            ((fderiv ℝ (fderiv ℝ (f_seq k)) z).flip v) z := by
          simpa using ((hd_2 z).hasFDerivAt.clm_apply (hasFDerivAt_const _ _))
        have hp : HasFDerivAt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
            (ContinuousLinearMap.proj i) (fderiv ℝ (f_seq k) z v) :=
          ContinuousLinearMap.hasFDerivAt _
        have hlhs : fderiv ℝ (fun w ↦ fderiv ℝ (f_seq k) w v i) z u =
            fderiv ℝ (fderiv ℝ (f_seq k)) z u v i :=
          congr_fun (congr_arg DFunLike.coe (hp.comp z h_in).fderiv) u
        rw [← hlhs, funext h_eq1]
      rw [h_eq2]
      have hconv_bound := hη_cs.norm_fderiv_convolution_left_le (μ := volume) hη_cd
        (hf_coord_lip i).continuous.locallyIntegrable
        (fun y ↦ by rw [Real.norm_eq_abs]; exact hf_coord_M i y) z
      have hη_fderiv : ∀ y, ‖fderiv ℝ η y‖ ≤ ‖fderiv ℝ (fderiv ℝ ψk) y‖ * ‖v‖ := fun y ↦ by
        have hd_ψ : DifferentiableAt ℝ (fderiv ℝ ψk) y :=
          (hψk_2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
        have h_in : HasFDerivAt η ((fderiv ℝ (fderiv ℝ ψk) y).flip v) y := by
          simpa [η] using (hd_ψ.hasFDerivAt.clm_apply (hasFDerivAt_const _ _))
        rw [h_in.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w ↦ ?_
        calc ‖fderiv ℝ (fderiv ℝ ψk) y w v‖
          _ ≤ ‖fderiv ℝ (fderiv ℝ ψk) y w‖ * ‖v‖ := (fderiv ℝ (fderiv ℝ ψk) y w).le_opNorm v
          _ ≤ (‖fderiv ℝ (fderiv ℝ ψk) y‖ * ‖w‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ ψk) y).le_opNorm w) (norm_nonneg v)
          _ = (‖fderiv ℝ (fderiv ℝ ψk) y‖ * ‖v‖) * ‖w‖ := by ring
      have hint_D2 : Integrable (fun y ↦ ‖fderiv ℝ (fderiv ℝ ψk) y‖) volume := by
        have hc2 : Continuous (fderiv ℝ (fderiv ℝ ψk)) :=
          (hψk_2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
        exact hc2.norm.integrable_of_hasCompactSupport ((hψk_cs.fderiv ℝ).fderiv ℝ).norm
      have hint_η : Integrable (fun y ↦ ‖fderiv ℝ η y‖) volume :=
        (hη_cd.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport
          (hη_cs.fderiv ℝ).norm
      have hint_le : (∫ y, ‖fderiv ℝ η y‖ ∂volume) ≤
          (∫ y, ‖fderiv ℝ (fderiv ℝ ψk) y‖ ∂volume) * ‖v‖ := by
        rw [← integral_mul_const]
        exact integral_mono hint_η (hint_D2.mul_const ‖v‖) hη_fderiv
      calc ‖fderiv ℝ (η ⋆[lsmul ℝ ℝ, volume] (fun y ↦ f y i)) z u‖
        _ ≤ ‖fderiv ℝ (η ⋆[lsmul ℝ ℝ, volume] (fun y ↦ f y i)) z‖ * ‖u‖ :=
          (fderiv ℝ _ z).le_opNorm u
        _ ≤ (M * ∫ y, ‖fderiv ℝ η y‖ ∂volume) * ‖u‖ :=
          mul_le_mul_of_nonneg_right hconv_bound (norm_nonneg u)
        _ ≤ (M * ((∫ y, ‖fderiv ℝ (fderiv ℝ ψk) y‖ ∂volume) * ‖v‖)) * ‖u‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hint_le hM0) (norm_nonneg u)
        _ = (M * ∫ y, ‖fderiv ℝ (fderiv ℝ ψk) y‖ ∂volume) * ‖u‖ * ‖v‖ := by ring
    calc ∑ i : Fin n, ‖fderiv ℝ (fderiv ℝ (f_seq k)) z u v i‖
      _ ≤ ∑ i : Fin n,
          (M * ∫ y : Fin n → ℝ, ‖fderiv ℝ (fderiv ℝ ((ρ k).normed volume)) y‖ ∂volume) *
            ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦ h_each_i i
      _ = (M * Ck) * (‖u‖ * ‖v‖) := by
        dsimp [Ck]
        rw [Finset.mul_sum]
        simp_rw [← Finset.sum_mul]
        ring
      _ ≤ (↑L + M * Ck) * ‖u‖ * ‖v‖ := by
        have : 0 ≤ (L : ℝ) * (‖u‖ * ‖v‖) := by positivity
        linarith
  have h_stein_seq : ∀ k,
      ∫ z, ((∑ i, deriv φ (z i) * f_seq k z i) - ∑ i, fderiv ℝ (f_seq k) z (Pi.single i 1) i) ^ 2
          ∂μ =
        ∫ z, (∑ i, deriv (deriv φ) (z i) * (f_seq k z i) ^ 2 +
            ∑ i, ∑ j, fderiv ℝ (f_seq k) z (Pi.single j 1) i *
              fderiv ℝ (f_seq k) z (Pi.single i 1) j) ∂μ := fun k ↦ by
    obtain ⟨Hk, hHk⟩ := hf_seq_H k
    exact secondOrderStein_eq_of_contDiff hφ hB (hf_seq_cd k) (hf_seq_M k) (hf_seq_L k) hHk
  -- Almost-everywhere convergence of `f_seq k` and `fderiv ℝ (f_seq k) · (Pi.single j 1) i`:
  have h_unif_coord : ∀ i : Fin n, TendstoUniformly (fun k z ↦ f_seq k z i) (fun z ↦ f z i) atTop :=
    fun i ↦ ContDiffBump.tendstoUniformly_normed_convolution hρ_out
      (hf_coord_lip i).uniformContinuous
  have h_pt_coord : ∀ (i : Fin n) z, Tendsto (fun k ↦ f_seq k z i) atTop (𝓝 (f z i)) :=
    fun i z ↦ (h_unif_coord i).tendsto_at z
  have h_ae_diff_vol : ∀ᵐ z ∂volume, DifferentiableAt ℝ f z :=
    LipschitzWith.ae_differentiableAt (μ := volume) hfL
  have h_ae_fderiv_vol : ∀ i j : Fin n, ∀ᵐ z ∂volume,
      Tendsto (fun k ↦ fderiv ℝ (f_seq k) z (Pi.single j 1) i) atTop
        (𝓝 (fderiv ℝ f z (Pi.single j 1) i)) := fun i j ↦ by
    have h_moll := (hf_coord_lip i).ae_tendsto_fderiv_normed_convolution_apply (μ := volume)
      hρ_out hρ_ratio (Pi.single j 1)
    filter_upwards [h_moll, h_ae_diff_vol] with z hz hdiff
    have hp : ∀ g : (Fin n → ℝ) → Fin n → ℝ, DifferentiableAt ℝ g z →
        fderiv ℝ (fun w ↦ g w i) z (Pi.single j 1) = fderiv ℝ g z (Pi.single j 1) i :=
      fun g hg ↦ by
        have hproj : HasFDerivAt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
            (ContinuousLinearMap.proj i) (g z) := ContinuousLinearMap.hasFDerivAt _
        exact congr_fun (congr_arg DFunLike.coe (hproj.comp z hg.hasFDerivAt).fderiv) _
    have hdiff_i : DifferentiableAt ℝ (fun w ↦ f w i) z :=
      (differentiableAt_pi.1 hdiff) i
    have hline : lineDeriv ℝ (fun w ↦ f w i) z (Pi.single j 1) =
        fderiv ℝ f z (Pi.single j 1) i := by
      rw [hdiff_i.lineDeriv_eq_fderiv, hp f hdiff]
    rw [hline] at hz
    refine hz.congr fun k ↦ ?_
    exact hp (f_seq k) ((hf_seq_cd k).differentiable two_ne_zero z)
  have h_ae_all_vol : ∀ᵐ z ∂volume, ∀ i j : Fin n,
      Tendsto (fun k ↦ fderiv ℝ (f_seq k) z (Pi.single j 1) i) atTop
        (𝓝 (fderiv ℝ f z (Pi.single j 1) i)) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; exact h_ae_fderiv_vol i j
  have h_ae_all : ∀ᵐ z ∂μ, ∀ i j : Fin n,
      Tendsto (fun k ↦ fderiv ℝ (f_seq k) z (Pi.single j 1) i) atTop
        (𝓝 (fderiv ℝ f z (Pi.single j 1) i)) := hac.ae_le h_ae_all_vol
  -- Dominated convergence for LHS and RHS on `μ`:
  have hint_φ'_sq : ∀ i : Fin n, Integrable (fun z : Fin n → ℝ ↦ deriv φ (z i) ^ 2) μ := fun i ↦ by
    rw [show μ = Measure.pi (fun _ : Fin n ↦ logDensityMeasure φ) from rfl]
    exact MeasureTheory.integrable_comp_eval (ι := Fin n) (X := fun _ ↦ ℝ)
      (μ := fun _ ↦ logDensityMeasure φ) (i := i) (integrable_deriv_sq_logDensityMeasure hφ hB)
  have h_partial_seq_bound : ∀ k (i j : Fin n) z,
      |fderiv ℝ (f_seq k) z (Pi.single j 1) i| ≤ L := fun k i j z ↦ by
    have hs : ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by simp [Pi.norm_single]
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ (f_seq k) z (Pi.single j 1) i‖
      _ ≤ ‖fderiv ℝ (f_seq k) z (Pi.single j 1)‖ := norm_le_pi_norm _ i
      _ ≤ ‖fderiv ℝ (f_seq k) z‖ * ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ :=
        (fderiv ℝ (f_seq k) z).le_opNorm _
      _ ≤ L * 1 := mul_le_mul (hf_seq_L k z) hs (norm_nonneg _) L.coe_nonneg
      _ = L := mul_one _
  let dom_lhs : (Fin n → ℝ) → ℝ :=
    fun z ↦ 2 * (n : ℝ) * M ^ 2 * (∑ i : Fin n, deriv φ (z i) ^ 2) + 2 * ((n : ℝ) * L) ^ 2
  have hdom_lhs_int : Integrable dom_lhs μ := by
    refine ((integrable_finsetSum _ fun i _ ↦ hint_φ'_sq i).const_mul
      (2 * (n : ℝ) * M ^ 2)).add (integrable_const _)
  have hlhs_bound : ∀ k z,
      ‖((∑ i, deriv φ (z i) * f_seq k z i) - ∑ i, fderiv ℝ (f_seq k) z (Pi.single i 1) i) ^ 2‖ ≤
        dom_lhs z := fun k z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    set A := ∑ i, deriv φ (z i) * f_seq k z i
    set C := ∑ i, fderiv ℝ (f_seq k) z (Pi.single i 1) i
    have hsub_sq : (A - C) ^ 2 ≤ 2 * A ^ 2 + 2 * C ^ 2 := by
      have : 0 ≤ (A + C) ^ 2 := sq_nonneg _; nlinarith
    have hA_sq : A ^ 2 ≤ (n : ℝ) * M ^ 2 * ∑ i, deriv φ (z i) ^ 2 := by
      have hcs : (∑ i : Fin n, deriv φ (z i) * f_seq k z i) ^ 2 ≤
          (∑ _ : Fin n, M ^ 2) * ∑ i : Fin n, deriv φ (z i) ^ 2 := by
        calc (∑ i : Fin n, deriv φ (z i) * f_seq k z i) ^ 2
          _ ≤ (∑ i : Fin n, |f_seq k z i| * |deriv φ (z i)|) ^ 2 := by
            have hle : |∑ i : Fin n, deriv φ (z i) * f_seq k z i| ≤
                ∑ i : Fin n, |f_seq k z i| * |deriv φ (z i)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, mul_comm])
            rw [← sq_abs (∑ i, _)]
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          _ ≤ (∑ i : Fin n, (f_seq k z i) ^ 2) * ∑ i : Fin n, deriv φ (z i) ^ 2 := by
            simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (fun i ↦ |f_seq k z i|) (fun i ↦ |deriv φ (z i)|)
          _ ≤ (∑ _ : Fin n, M ^ 2) * ∑ i : Fin n, deriv φ (z i) ^ 2 := by
            refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            rw [← sq_abs (f_seq k z i)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((norm_le_pi_norm _ i).trans (hf_seq_M k z)) 2
      simpa [mul_assoc] using hcs
    have hC_sq : C ^ 2 ≤ ((n : ℝ) * L) ^ 2 := by
      have hC_abs : |C| ≤ (n : ℝ) * L := by
        calc |∑ i : Fin n, fderiv ℝ (f_seq k) z (Pi.single i 1) i|
          _ ≤ ∑ i : Fin n, |fderiv ℝ (f_seq k) z (Pi.single i 1) i| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin n, (L : ℝ) := Finset.sum_le_sum fun i _ ↦ h_partial_seq_bound k i i z
          _ = (n : ℝ) * L := by simp
      rw [← sq_abs C]
      exact pow_le_pow_left₀ (abs_nonneg C) hC_abs 2
    dsimp [dom_lhs]
    linarith
  have hlhs_tendsto : Tendsto
      (fun k ↦ ∫ z, ((∑ i, deriv φ (z i) * f_seq k z i) -
        ∑ i, fderiv ℝ (f_seq k) z (Pi.single i 1) i) ^ 2 ∂μ) atTop
      (𝓝 (∫ z, ((∑ i, deriv φ (z i) * f z i) -
        ∑ i, fderiv ℝ f z (Pi.single i 1) i) ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence dom_lhs ?_ hdom_lhs_int
      (fun k ↦ Eventually.of_forall (hlhs_bound k)) ?_
    · intro k
      have hc1 : Continuous (fun z ↦ ∑ i, deriv φ (z i) * f_seq k z i) :=
        continuous_finsetSum _ fun i _ ↦
          (hφ.differentiable_deriv_two.continuous.comp (continuous_apply i)).mul
            ((continuous_apply i).comp (hf_seq_cd k).continuous)
      have hc2 : Continuous (fun z ↦ ∑ i, fderiv ℝ (f_seq k) z (Pi.single i 1) i) :=
        continuous_finsetSum _ fun i _ ↦
          (continuous_apply i).comp
            ((((hf_seq_cd k).of_le one_le_two).continuous_fderiv one_ne_zero).clm_apply
              continuous_const)
      exact ((hc1.sub hc2).pow 2).aestronglyMeasurable
    · filter_upwards [h_ae_all] with z hz
      exact (((tendsto_finsetSum _ fun i _ ↦
        tendsto_const_nhds.mul (h_pt_coord i z)).sub
        (tendsto_finsetSum _ fun i _ ↦ hz i i)).pow 2)
  let dom_rhs : ℝ := (n : ℝ) * |B| * M ^ 2 + (n : ℝ) ^ 2 * (L : ℝ) ^ 2
  have hrhs_bound : ∀ k z,
      ‖∑ i, deriv (deriv φ) (z i) * (f_seq k z i) ^ 2 +
        ∑ i, ∑ j, fderiv ℝ (f_seq k) z (Pi.single j 1) i *
          fderiv ℝ (f_seq k) z (Pi.single i 1) j‖ ≤ dom_rhs := fun k z ↦ by
    rw [Real.norm_eq_abs]
    have h1 : |∑ i : Fin n, deriv (deriv φ) (z i) * (f_seq k z i) ^ 2| ≤
        (n : ℝ) * |B| * M ^ 2 := by
      calc |∑ i : Fin n, deriv (deriv φ) (z i) * (f_seq k z i) ^ 2|
        _ ≤ ∑ i : Fin n, |deriv (deriv φ) (z i) * (f_seq k z i) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin n, |B| * M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (f_seq k z i))]
          have hsq : (f_seq k z i) ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs (f_seq k z i)]
            exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm _ i).trans (hf_seq_M k z)) 2
          exact mul_le_mul ((hB _).trans (le_abs_self B)) hsq (sq_nonneg _) (abs_nonneg _)
        _ = (n : ℝ) * |B| * M ^ 2 := by simp [mul_assoc]
    have h2 : |∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (f_seq k) z (Pi.single j 1) i * fderiv ℝ (f_seq k) z (Pi.single i 1) j| ≤
        (n : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
      calc |∑ i : Fin n, ∑ j : Fin n,
            fderiv ℝ (f_seq k) z (Pi.single j 1) i * fderiv ℝ (f_seq k) z (Pi.single i 1) j|
        _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            |fderiv ℝ (f_seq k) z (Pi.single j 1) i * fderiv ℝ (f_seq k) z (Pi.single i 1) j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, (L : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, sq]
            exact mul_le_mul (h_partial_seq_bound k i j z) (h_partial_seq_bound k j i z)
              (abs_nonneg _) L.coe_nonneg
        _ = (n : ℝ) ^ 2 * (L : ℝ) ^ 2 := by simp [sq]; ring
    exact (abs_add_le _ _).trans (by dsimp [dom_rhs]; linarith)
  have hrhs_tendsto : Tendsto
      (fun k ↦ ∫ z, (∑ i, deriv (deriv φ) (z i) * (f_seq k z i) ^ 2 +
        ∑ i, ∑ j, fderiv ℝ (f_seq k) z (Pi.single j 1) i *
          fderiv ℝ (f_seq k) z (Pi.single i 1) j) ∂μ) atTop
      (𝓝 (∫ z, (∑ i, deriv (deriv φ) (z i) * (f z i) ^ 2 +
        ∑ i, ∑ j, fderiv ℝ f z (Pi.single j 1) i *
          fderiv ℝ f z (Pi.single i 1) j) ∂μ)) := by
    have hc_d2 : Continuous (deriv (deriv φ)) :=
      (hφ.deriv' : ContDiff ℝ (1 : ℕ) (deriv φ)).continuous_deriv le_rfl
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ dom_rhs) ?_
      (integrable_const dom_rhs) (fun k ↦ Eventually.of_forall (hrhs_bound k)) ?_
    · intro k
      have hc1 : Continuous (fun z ↦ ∑ i, deriv (deriv φ) (z i) * (f_seq k z i) ^ 2) :=
        continuous_finsetSum _ fun i _ ↦ (hc_d2.comp (continuous_apply i)).mul
          (((continuous_apply i).comp (hf_seq_cd k).continuous).pow 2)
      have hc2 : Continuous (fun z ↦ ∑ i, ∑ j,
          fderiv ℝ (f_seq k) z (Pi.single j 1) i * fderiv ℝ (f_seq k) z (Pi.single i 1) j) :=
        continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          ((continuous_apply i).comp
            ((((hf_seq_cd k).of_le one_le_two).continuous_fderiv one_ne_zero).clm_apply
              continuous_const)).mul
          ((continuous_apply j).comp
            ((((hf_seq_cd k).of_le one_le_two).continuous_fderiv one_ne_zero).clm_apply
              continuous_const))
      exact (hc1.add hc2).aestronglyMeasurable
    · filter_upwards [h_ae_all] with z hz
      exact (tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.mul ((h_pt_coord i z).pow 2)).add
        (tendsto_finsetSum _ fun i _ ↦
          tendsto_finsetSum _ fun j _ ↦ (hz i j).mul (hz j i))
  exact tendsto_nhds_unique (hlhs_tendsto.congr h_stein_seq) hrhs_tendsto

/-- Expected Euclidean norm and Euclidean Jacobian operator-norm upper bound for the
second-order Stein residual (Bellec–Zhang 2021, Theorem 6): for bounded Lipschitz $f$,
$\mathbb{E}[(\sum_i \varphi'(z_i) f_i(z) - \sum_i \partial_i f_i(z))^2]
  \le B\,\mathbb{E}[\sum_i f_i(z)^2]
    + n\,\mathbb{E}[\|D f_{\mathrm{Eucl}}(z)\|_{\mathrm{op}}^2]$. -/
theorem secondOrderStein_sq_le_of_lipschitzWith {n : ℕ} {φ : ℝ → ℝ}
    {f : (Fin n → ℝ) → Fin n → ℝ} {B M : ℝ} {L : ℝ≥0}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)]
    (hfM : ∀ z, ‖f z‖ ≤ M) (hfL : LipschitzWith L f) :
    ∫ z, ((∑ i, deriv φ (z i) * f z i) - ∑ i, fderiv ℝ f z (Pi.single i 1) i) ^ 2
        ∂(prodLogDensityMeasure n φ) ≤
      B * ∫ z, (∑ i, (f z i) ^ 2) ∂(prodLogDensityMeasure n φ) +
        (n : ℝ) * ∫ z, ‖fderiv ℝ
          (fun w : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (f w.ofLp))
          (WithLp.toLp 2 z)‖ ^ 2 ∂(prodLogDensityMeasure n φ) := by
  set μ := prodLogDensityMeasure n φ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hfM 0)
  rw [secondOrderStein_eq_of_lipschitzWith hφ hB hfM hfL]
  let fE : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w ↦ WithLp.toLp 2 (f w.ofLp)
  have hfE_lip : LipschitzWith ((Fintype.card (Fin n) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal * L * 1)
      fE :=
    ((PiLp.lipschitzWith_toLp 2 (fun _ : Fin n ↦ ℝ)).comp hfL).comp
      (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin n ↦ ℝ))
  have h_jac_le : ∀ z : Fin n → ℝ,
      ∑ i, ∑ j, fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j ≤
        (n : ℝ) * ‖fderiv ℝ fE (WithLp.toLp 2 z)‖ ^ 2 := fun z ↦ by
    by_cases hdiff : DifferentiableAt ℝ f z
    · let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ fderiv ℝ f z (Pi.single j 1) i
      have htr : ∑ i, ∑ j, fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j =
          Matrix.trace (J ^ 2) := by
        simp [J, sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      have hfE_fderiv : fderiv ℝ fE (WithLp.toLp 2 z) =
          ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp (fderiv ℝ f z)).comp
            (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap := by
        have h1 : HasFDerivAt (WithLp.ofLp (p := 2) (V := Fin n → ℝ))
            (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap (WithLp.toLp 2 z) :=
          PiLp.hasFDerivAt_ofLp 2 (WithLp.toLp 2 z)
        have h2 : HasFDerivAt f (fderiv ℝ f z) z := hdiff.hasFDerivAt
        have h3 : HasFDerivAt (WithLp.toLp 2 (V := Fin n → ℝ))
            (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap (f z) :=
          PiLp.hasFDerivAt_toLp 2 (f z)
        exact ((h3.comp z h2).comp (WithLp.toLp 2 z) h1).fderiv
      have hJ_op : ‖J‖ ≤ ‖fderiv ℝ fE (WithLp.toLp 2 z)‖ := by
        rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
        have h_eq_vec : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) J) v =
            fderiv ℝ fE (WithLp.toLp 2 z) v := by
          rw [hfE_fderiv]
          ext i
          simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
            ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv,
            PiLp.coe_symm_continuousLinearEquiv]
          change (Matrix.mulVec J v.ofLp) i = fderiv ℝ f z v.ofLp i
          have hv_sum : v.ofLp = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
            ext k; simp [Pi.single_apply]
          conv_rhs => rw [hv_sum, map_sum]
          simp [J, Matrix.mulVec, dotProduct, mul_comm]
        rw [h_eq_vec]
        exact (fderiv ℝ fE (WithLp.toLp 2 z)).le_opNorm v
      calc ∑ i, ∑ j, fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j
        _ = Matrix.trace (J ^ 2) := htr
        _ ≤ (n : ℝ) * ‖J‖ ^ 2 := by simpa using Matrix.trace_sq_le_card_mul_norm_sq J
        _ ≤ (n : ℝ) * ‖fderiv ℝ fE (WithLp.toLp 2 z)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hJ_op 2) (Nat.cast_nonneg n)
    · have hzero : fderiv ℝ f z = 0 := fderiv_zero_of_not_differentiableAt hdiff
      simp only [hzero, zero_apply, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero]
      positivity
  have h_hess_le : ∀ z : Fin n → ℝ,
      ∑ i, deriv (deriv φ) (z i) * (f z i) ^ 2 ≤ B * ∑ i, (f z i) ^ 2 := fun z ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right ((abs_le.1 (hB (z i))).2) (sq_nonneg _)
  have hc_d2 : Continuous (deriv (deriv φ)) :=
    (hφ.deriv' : ContDiff ℝ (1 : ℕ) (deriv φ)).continuous_deriv le_rfl
  have hint_hess_lhs : Integrable (fun z ↦ ∑ i, deriv (deriv φ) (z i) * (f z i) ^ 2) μ := by
    refine integrable_finsetSum _ fun i _ ↦ Integrable.of_bound ?_ (B * M ^ 2)
      (Eventually.of_forall fun z ↦ ?_)
    · exact ((hc_d2.comp (continuous_apply i)).mul
        (((continuous_apply i).comp hfL.continuous).pow 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f z i))]
      have hsq : (f z i) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (f z i)]
        exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (f z) i).trans (hfM z)) 2
      exact mul_le_mul (hB _) hsq (sq_nonneg _) hB0
  have hint_f_sq : Integrable (fun z ↦ ∑ i, (f z i) ^ 2) μ := by
    refine integrable_finsetSum _ fun i _ ↦ Integrable.of_bound ?_ (M ^ 2)
      (Eventually.of_forall fun z ↦ ?_)
    · exact (((continuous_apply i).comp hfL.continuous).pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (f z i)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (f z) i).trans (hfM z)) 2
  have hint_Vsq : Integrable
      (fun z ↦ ∑ i, ∑ j, fderiv ℝ f z (Pi.single j 1) i * fderiv ℝ f z (Pi.single i 1) j) μ := by
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      Integrable.of_bound ?_ ((L : ℝ) ^ 2) (Eventually.of_forall fun z ↦ ?_)
    · have hm1 : Measurable (fun z ↦ fderiv ℝ f z (Pi.single j 1) i) :=
        (measurable_pi_apply i).comp (measurable_fderiv_apply_const ℝ f (Pi.single j 1))
      have hm2 : Measurable (fun z ↦ fderiv ℝ f z (Pi.single i 1) j) :=
        (measurable_pi_apply j).comp (measurable_fderiv_apply_const ℝ f (Pi.single i 1))
      exact (hm1.mul hm2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, sq]
      have hb : ∀ a b : Fin n, |fderiv ℝ f z (Pi.single b 1) a| ≤ L := fun a b ↦ by
        have hs : ‖(Pi.single b (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by simp [Pi.norm_single]
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ f z (Pi.single b 1) a‖
          _ ≤ ‖fderiv ℝ f z (Pi.single b 1)‖ := norm_le_pi_norm _ a
          _ ≤ ‖fderiv ℝ f z‖ * ‖(Pi.single b (1 : ℝ) : Fin n → ℝ)‖ := (fderiv ℝ f z).le_opNorm _
          _ ≤ L * 1 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hfL) hs (norm_nonneg _)
            L.coe_nonneg
          _ = L := mul_one _
      exact mul_le_mul (hb i j) (hb j i) (abs_nonneg _) L.coe_nonneg
  have hint_fE_op : Integrable (fun z ↦ ‖fderiv ℝ fE (WithLp.toLp 2 z)‖ ^ 2) μ := by
    set KE := (Fintype.card (Fin n) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal * L * 1
    refine Integrable.of_bound ?_ ((KE : ℝ) ^ 2) (Eventually.of_forall fun z ↦ ?_)
    · have hm : Measurable (fun z : Fin n → ℝ ↦ ‖fderiv ℝ fE (WithLp.toLp 2 z)‖ ^ 2) :=
        (((measurable_fderiv ℝ fE).comp
          (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable).norm.pow_const 2)
      exact hm.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hfE_lip) 2
  rw [integral_add hint_hess_lhs hint_Vsq, ← integral_const_mul, ← integral_const_mul]
  exact add_le_add (integral_mono hint_hess_lhs (hint_f_sq.const_mul B) h_hess_le)
    (integral_mono hint_Vsq (hint_fE_op.const_mul n) h_jac_le)

/-- Explicit $O(n)$ moment bound: if $f$ has coordinatewise sup-norm at
most $M$ and its Euclidean conjugate $f_{\mathrm{Eucl}}$ is $L_E$-Lipschitz on
`EuclideanSpace ℝ (Fin n)`, then
$$\mathbb{E}\Bigl[\Bigl(\sum_{i=1}^n \varphi'(z_i) f_i(z)
  - \sum_{i=1}^n \partial_i f_i(z)\Bigr)^2\Bigr]
  \le (B M^2 + L_E^2)\, n.$$ -/
theorem secondOrderStein_sq_le_mul_nat_of_lipschitzWith {n : ℕ} {φ : ℝ → ℝ}
    {f : (Fin n → ℝ) → Fin n → ℝ} {B M : ℝ} {LE : ℝ≥0}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)]
    (hfM : ∀ z, ‖f z‖ ≤ M)
    (hfLE : LipschitzWith LE (fun w : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (f w.ofLp))) :
    ∫ z, ((∑ i, deriv φ (z i) * f z i) - ∑ i, fderiv ℝ f z (Pi.single i 1) i) ^ 2
        ∂(prodLogDensityMeasure n φ) ≤
      (B * M ^ 2 + (LE : ℝ) ^ 2) * (n : ℝ) := by
  set μ := prodLogDensityMeasure n φ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hfM 0)
  let fE : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ WithLp.toLp 2 (f w.ofLp)
  have hf_lip : LipschitzWith (1 * (LE * (Fintype.card (Fin n) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal))
      f := by
    have hcomp := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp
      (hfLE.comp (PiLp.lipschitzWith_toLp 2 (fun _ : Fin n ↦ ℝ)))
    simpa [fE, Function.comp_def] using hcomp
  refine (secondOrderStein_sq_le_of_lipschitzWith hφ hB hfM hf_lip).trans ?_
  have hint_f_sq : Integrable (fun z ↦ ∑ i, (f z i) ^ 2) μ := by
    refine integrable_finsetSum _ fun i _ ↦ Integrable.of_bound
      (((continuous_apply i).comp hf_lip.continuous).pow 2).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (f z i)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (f z) i).trans (hfM z)) 2
  have hint_fE_op : Integrable (fun z ↦ ‖fderiv ℝ fE (WithLp.toLp 2 z)‖ ^ 2) μ := by
    refine Integrable.of_bound ?_ ((LE : ℝ) ^ 2) (Eventually.of_forall fun z ↦ ?_)
    · exact (((measurable_fderiv ℝ fE).comp
        (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable).norm.pow_const
        2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hfLE) 2
  have h1 : ∫ z, (∑ i, (f z i) ^ 2) ∂μ ≤ (n : ℝ) * M ^ 2 := by
    have h_pt : ∀ z, ∑ i, (f z i) ^ 2 ≤ (n : ℝ) * M ^ 2 := fun z ↦ by
      calc ∑ i : Fin n, (f z i) ^ 2
        _ ≤ ∑ _ : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs (f z i)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (f z) i).trans (hfM z)) 2
        _ = (n : ℝ) * M ^ 2 := by simp
    exact (integral_mono hint_f_sq (integrable_const ((n : ℝ) * M ^ 2)) h_pt).trans_eq (by simp)
  have h2 : ∫ z, ‖fderiv ℝ fE (WithLp.toLp 2 z)‖ ^ 2 ∂μ ≤ (LE : ℝ) ^ 2 :=
    (integral_mono hint_fE_op (integrable_const ((LE : ℝ) ^ 2)) fun z ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hfLE) 2).trans_eq (by simp)
  have hb1 : B * ∫ z, (∑ i, (f z i) ^ 2) ∂μ ≤ B * ((n : ℝ) * M ^ 2) :=
    mul_le_mul_of_nonneg_left h1 hB0
  have hb2 : (n : ℝ) * ∫ z, ‖fderiv ℝ fE (WithLp.toLp 2 z)‖ ^ 2 ∂μ ≤ (n : ℝ) * (LE : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
  linarith

/-! ### 5. Non-degenerate bounded non-smooth Lipschitz witness under standard Gaussian law -/

/-- Non-vacuity witness on intended high-dimensional carriers: the coordinatewise soft-clipping map
$f_i(z) = \max(-1, \min(1, z_i))$ (the Huber score) is not $C^2$, yet satisfies all hypotheses of
`secondOrderStein_eq_of_lipschitzWith` and `secondOrderStein_sq_le_mul_nat_of_lipschitzWith`
on `prodLogDensityMeasure n stdGaussianRealPotential` with $B = 1$, $M = 1$, $L_E = 1$. -/
theorem secondOrderStein_stdGaussian_huber_score_witness (n : ℕ) :
    let f : (Fin n → ℝ) → Fin n → ℝ := fun z i ↦ max (-1) (min 1 (z i))
    (∀ z, ‖f z‖ ≤ 1) ∧
    LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (f w.ofLp)) ∧
    ∫ z, ((∑ i, z i * f z i) - ∑ i, fderiv ℝ f z (Pi.single i 1) i) ^ 2
        ∂(prodLogDensityMeasure n stdGaussianRealPotential) ≤ 2 * (n : ℝ) := by
  intro f
  have h_clip_M : ∀ x : ℝ, |max (-1 : ℝ) (min 1 x)| ≤ 1 := fun x ↦ by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hfM : ∀ z, ‖f z‖ ≤ 1 := fun z ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
      rw [Real.norm_eq_abs]; exact h_clip_M (z i)
  have h_clip_lip : LipschitzWith 1 (fun x : ℝ ↦ max (-1 : ℝ) (min 1 x)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp)
        ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)))
  have hfE_lip : LipschitzWith 1
      (fun w : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (f w.ofLp)) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_one, one_mul, ← sq_le_sq₀ dist_nonneg dist_nonneg,
      EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := h_clip_lip.dist_le_mul (u i) (v i)
    rw [NNReal.coe_one, one_mul] at h1
    exact pow_le_pow_left₀ dist_nonneg h1 2
  refine ⟨hfM, hfE_lip, ?_⟩
  have hbound := secondOrderStein_sq_le_mul_nat_of_lipschitzWith
    (n := n) (φ := stdGaussianRealPotential) (f := f) (B := 1) (M := 1) (LE := 1)
    (contDiff_stdGaussianRealPotential (k := 2))
    (fun x ↦ by simp [deriv_deriv_stdGaussianRealPotential]) hfM hfE_lip
  have h2 : (1 : ℝ) * 1 ^ 2 + ((1 : ℝ≥0) : ℝ) ^ 2 = 2 := by norm_num
  rw [h2] at hbound
  simpa [deriv_stdGaussianRealPotential] using hbound

end ProbabilityTheory
