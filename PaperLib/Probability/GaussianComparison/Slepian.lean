module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import PaperLib.Probability.GaussianCorrelation.Royen
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Correlation Matrices, Slepian's Inequality, and the Šidák–Khatri Inequality

This module develops correlation matrices and the classical Gaussian comparison inequalities on
`EuclideanSpace ℝ ι` and arbitrary probability spaces:

1. **Correlation matrices**: `ProbabilityTheory.IsCorrelationMatrix` characterizes real positive
   semidefinite matrices with unit diagonal, together with entrywise bounds (`|S i j| ≤ 1`, and
   strict inequality off the diagonal when positive definite) and stability under identity and
   principal submatrices.
2. **Slepian's inequality (1962)**: if `S₁` and `S₂` are positive-semidefinite matrices on a finite
   index type `ι` with matching diagonals `S₁ i i = S₂ i i` and entrywise order `S₁ i j ≤ S₂ i j`,
   then for every shared mean `m` and threshold vector `t : ι → ℝ`,
   $$
     \mathcal{N}(m, S_1)(\{x : \forall i,\, x_i \le t_i\})
       \le \mathcal{N}(m, S_2)(\{x : \forall i,\, x_i \le t_i\}).
   $$
   The proof establishes Kahane's separable smooth comparison inequality via trigonometric
   interpolation $Z(\theta) = \cos\theta\, Y + \sin\theta\, X$ between independent Gaussian vectors
   realized via `CFC.sqrt`, coordinatewise Gaussian integration by parts, and smooth decreasing
   cutoffs built from `Real.smoothTransition` converging boundedly to the indicator of the lower
   orthant.
3. **Šidák–Khatri inequality (1967)**: derived cleanly from Royen's Gaussian correlation inequality
   (`PaperLib.Probability.GaussianCorrelation.Royen`), comparing the joint probability of an
   origin-symmetric coordinate rectangle against the product of its coordinate slab probabilities.

## Main declarations

- `ProbabilityTheory.IsCorrelationMatrix`, `ProbabilityTheory.isCorrelationMatrix_def`,
  `ProbabilityTheory.isCorrelationMatrix_iff`, `ProbabilityTheory.IsCorrelationMatrix.posSemidef`,
  `ProbabilityTheory.IsCorrelationMatrix.diag_eq_one`,
  `ProbabilityTheory.IsCorrelationMatrix.isSymm`,
  `ProbabilityTheory.IsCorrelationMatrix.abs_le_one`,
  `ProbabilityTheory.IsCorrelationMatrix.abs_lt_one_of_posDef`,
  `ProbabilityTheory.isCorrelationMatrix_one`,
  `ProbabilityTheory.IsCorrelationMatrix.submatrix`: correlation matrix predicate and basic API.
- `ProbabilityTheory.multivariateGaussian_integral_prod_le_of_entrywise_le`:
  Kahane's separable Gaussian comparison inequality for products of bounded nonincreasing `C^2`
  coordinate functions.
- `ProbabilityTheory.multivariateGaussian_le_of_entrywise_le`,
  `ProbabilityTheory.multivariateGaussian_real_le_of_entrywise_le`,
  `ProbabilityTheory.IsCorrelationMatrix.multivariateGaussian_one_le_of_nonneg`:
  Slepian's inequality for multivariate Gaussians and nonnegative correlation matrices.
- `ProbabilityTheory.multivariateGaussian_prod_abs_le_inter`,
  `ProbabilityTheory.HasGaussianLaw.prod_abs_le_measure_forall_abs_le`:
  the Šidák–Khatri inequality.

## References

* Jiashun Jin, Zheng Tracy Ke, Jingming Wang, *Applications of Royen's Gaussian Correlation
  Inequality in high-dimensional testing*, arXiv:2610.15188 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Real
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Correlation Matrices -/

section CorrelationMatrix

/-- A real matrix `S : Matrix ι ι ℝ` is a **correlation matrix** if it is positive semidefinite
(in particular symmetric) and has unit diagonal `S i i = 1` for all `i : ι`. -/
@[expose] def IsCorrelationMatrix {ι : Type*} (S : Matrix ι ι ℝ) : Prop :=
  S.PosSemidef ∧ ∀ i, S i i = 1

/-- Definitional unfolding of `IsCorrelationMatrix`. -/
theorem isCorrelationMatrix_def {ι : Type*} (S : Matrix ι ι ℝ) :
    IsCorrelationMatrix S = (S.PosSemidef ∧ ∀ i, S i i = 1) :=
  rfl

/-- Characterization of `IsCorrelationMatrix`. -/
@[simp, grind =]
theorem isCorrelationMatrix_iff {ι : Type*} (S : Matrix ι ι ℝ) :
    IsCorrelationMatrix S ↔ S.PosSemidef ∧ ∀ i, S i i = 1 :=
  Iff.rfl

/-- Every correlation matrix is positive semidefinite. -/
theorem IsCorrelationMatrix.posSemidef {ι : Type*} {S : Matrix ι ι ℝ}
    (hS : IsCorrelationMatrix S) : S.PosSemidef :=
  hS.1

/-- Every diagonal entry of a correlation matrix equals `1`. -/
theorem IsCorrelationMatrix.diag_eq_one {ι : Type*} {S : Matrix ι ι ℝ}
    (hS : IsCorrelationMatrix S) (i : ι) : S i i = 1 :=
  hS.2 i

/-- Every correlation matrix is symmetric. -/
theorem IsCorrelationMatrix.isSymm {ι : Type*} {S : Matrix ι ι ℝ}
    (hS : IsCorrelationMatrix S) : S.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hS.posSemidef.isHermitian

private lemma finsentry_quad_pair {ι : Type*} (S : Matrix ι ι ℝ) {i j : ι}
    (hij : i ≠ j) (hsym : S j i = S i j) (hd_i : S i i = 1) (hd_j : S j j = 1) (ε : ℝ) :
    let x : ι →₀ ℝ := Finsupp.single i 1 + Finsupp.single j ε
    (x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * S a b * xb) = 1 + ε ^ 2 + 2 * ε * S i j := by
  classical
  intro x
  have hsupp : x.support ⊆ ({i, j} : Finset ι) :=
    Finsupp.support_add.trans (Finset.union_subset
      (Finsupp.support_single_subset.trans (by simp))
      (Finsupp.support_single_subset.trans (by simp)))
  change (∑ a ∈ x.support, ∑ b ∈ x.support, star (x a) * S a b * x b) =
    1 + ε ^ 2 + 2 * ε * S i j
  rw [Finset.sum_subset hsupp fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
    simp [Finsupp.notMem_support_iff.mp ha]]
  have hinner (a : ι) :
      (∑ b ∈ x.support, star (x a) * S a b * x b) =
        ∑ b ∈ ({i, j} : Finset ι), star (x a) * S a b * x b :=
    Finset.sum_subset hsupp fun b _ hb ↦ by simp [Finsupp.notMem_support_iff.mp hb]
  simp_rw [hinner, Finset.sum_pair hij]
  have hxi : x i = 1 := by simp [x, hij]
  have hxj : x j = ε := by simp [x, hij.symm]
  rw [hxi, hxj, star_trivial, star_trivial, hd_i, hd_j, hsym]
  ring

/-- Every entry of a correlation matrix has absolute value at most `1`. -/
theorem IsCorrelationMatrix.abs_le_one {ι : Type*} {S : Matrix ι ι ℝ}
    (hS : IsCorrelationMatrix S) (i j : ι) : |S i j| ≤ 1 := by
  classical
  by_cases hij : i = j
  · subst hij; simp [hS.diag_eq_one i]
  have hsym : S j i = S i j := (hS.isSymm.apply j i).symm
  have hquad (ε : ℝ) : 0 ≤ 1 + ε ^ 2 + 2 * ε * S i j := by
    rw [← finsentry_quad_pair S hij hsym (hS.diag_eq_one i) (hS.diag_eq_one j) ε]
    exact hS.posSemidef.2 _
  have h1 := hquad 1
  have h2 := hquad (-1)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every off-diagonal entry of a positive-definite correlation matrix has absolute value strictly
less than `1`. -/
theorem IsCorrelationMatrix.abs_lt_one_of_posDef {ι : Type*} {S : Matrix ι ι ℝ}
    (hS : IsCorrelationMatrix S) (hS_pd : S.PosDef) {i j : ι} (hij : i ≠ j) :
    |S i j| < 1 := by
  classical
  have hsym : S j i = S i j := (hS.isSymm.apply j i).symm
  have hquad (ε : ℝ) : 0 < 1 + ε ^ 2 + 2 * ε * S i j := by
    have hne : Finsupp.single i (1 : ℝ) + Finsupp.single j ε ≠ 0 := by
      intro h0
      have hi := DFunLike.congr_fun h0 i
      simp [hij] at hi
    rw [← finsentry_quad_pair S hij hsym (hS.diag_eq_one i) (hS.diag_eq_one j) ε]
    exact hS_pd.2 hne
  have h1 := hquad 1
  have h2 := hquad (-1)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The identity matrix is a correlation matrix. -/
theorem isCorrelationMatrix_one {ι : Type*} [DecidableEq ι] :
    IsCorrelationMatrix (1 : Matrix ι ι ℝ) :=
  ⟨Matrix.PosSemidef.one, fun i ↦ Matrix.one_apply_eq i⟩

/-- Principal submatrices (and arbitrary symmetric reindexings `S.submatrix f f`) of a correlation
matrix are correlation matrices. -/
theorem IsCorrelationMatrix.submatrix {ι κ : Type*} {S : Matrix ι ι ℝ}
    (hS : IsCorrelationMatrix S) (f : κ → ι) :
    IsCorrelationMatrix (S.submatrix f f) :=
  ⟨hS.posSemidef.submatrix f, fun k ↦ hS.diag_eq_one (f k)⟩

end CorrelationMatrix

/-! ### 2. Slepian's Inequality via Trigonometric Gaussian Interpolation -/

section SlepianInequality

private def smoothDecCutoff (u : ℝ) : ℝ := 1 - Real.smoothTransition u

private lemma smoothDecCutoff_nonneg (u : ℝ) : 0 ≤ smoothDecCutoff u := by
  dsimp [smoothDecCutoff]
  linarith [Real.smoothTransition.le_one u]

private lemma smoothDecCutoff_le_one (u : ℝ) : smoothDecCutoff u ≤ 1 := by
  dsimp [smoothDecCutoff]
  linarith [Real.smoothTransition.nonneg u]

private lemma smoothDecCutoff_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    smoothDecCutoff u = 0 := by
  simp [smoothDecCutoff, Real.smoothTransition.one_of_one_le hu]

private lemma smoothDecCutoff_one_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    smoothDecCutoff u = 1 := by
  simp [smoothDecCutoff, Real.smoothTransition.zero_of_nonpos hu]

private lemma contDiff_smoothDecCutoff {n : ℕ∞} : ContDiff ℝ n smoothDecCutoff :=
  contDiff_const.sub Real.smoothTransition.contDiff

private lemma deriv_smoothDecCutoff_nonpos (u : ℝ) : deriv smoothDecCutoff u ≤ 0 := by
  have h1 : deriv smoothDecCutoff u = -deriv Real.smoothTransition u := by
    change deriv (fun x ↦ 1 - Real.smoothTransition x) u = _
    rw [deriv_const_sub]
  rw [h1]
  exact neg_nonpos.mpr (Real.smoothTransition.monotone.deriv_nonneg)

private lemma deriv_smoothDecCutoff_eq_zero_of_not_mem {u : ℝ} (hu : u ∉ Set.Icc (0 : ℝ) 1) :
    deriv smoothDecCutoff u = 0 ∧ deriv (deriv smoothDecCutoff) u = 0 := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hu
  have hev : smoothDecCutoff =ᶠ[𝓝 u] fun _ ↦ if u < 0 then 1 else 0 := by
    rcases hu with hu0 | hu1
    · filter_upwards [gt_mem_nhds hu0] with y hy
      simp [hu0, smoothDecCutoff_one_of_nonpos hy.le]
    · filter_upwards [lt_mem_nhds hu1] with y hy
      simp [not_lt.mpr (by linarith : 0 ≤ u), smoothDecCutoff_zero_of_one_le hy.le]
  have hd_ev : deriv smoothDecCutoff =ᶠ[𝓝 u] fun _ ↦ 0 := by
    rcases hu with hu0 | hu1
    · filter_upwards [gt_mem_nhds hu0] with y hy
      have hev_y : smoothDecCutoff =ᶠ[𝓝 y] fun _ ↦ 1 := by
        filter_upwards [gt_mem_nhds hy] with z hz
        exact smoothDecCutoff_one_of_nonpos hz.le
      rw [hev_y.deriv_eq, deriv_const]
    · filter_upwards [lt_mem_nhds hu1] with y hy
      have hev_y : smoothDecCutoff =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [lt_mem_nhds hy] with z hz
        exact smoothDecCutoff_zero_of_one_le hz.le
      rw [hev_y.deriv_eq, deriv_const]
  exact ⟨hev.deriv_eq.trans (deriv_const u _), hd_ev.deriv_eq.trans (deriv_const u 0)⟩

private lemma exists_bound_deriv_smoothDecCutoff :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      (∀ u, |deriv smoothDecCutoff u| ≤ B₁) ∧
      (∀ u, |deriv (deriv smoothDecCutoff) u| ≤ B₂) := by
  have hcd2 : ContDiff ℝ 2 smoothDecCutoff := contDiff_smoothDecCutoff
  have hc1 : Continuous (fun u ↦ |deriv smoothDecCutoff u|) :=
    (hcd2.continuous_deriv (by norm_num)).abs
  have hc2 : Continuous (fun u ↦ |deriv (deriv smoothDecCutoff) u|) := by
    have hcd1 : ContDiff ℝ 1 (deriv smoothDecCutoff) :=
      (contDiff_succ_iff_deriv.mp hcd2).2.2
    exact (hcd1.continuous_deriv le_rfl).abs
  obtain ⟨u₁, _, hu₁⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    hc1.continuousOn
  obtain ⟨u₂, _, hu₂⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    hc2.continuousOn
  refine ⟨|deriv smoothDecCutoff u₁|, |deriv (deriv smoothDecCutoff) u₂|,
    abs_nonneg _, abs_nonneg _, fun u ↦ ?_, fun u ↦ ?_⟩
  · by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · exact hu₁ hu
    · rw [(deriv_smoothDecCutoff_eq_zero_of_not_mem hu).1, abs_zero]
      exact abs_nonneg _
  · by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · exact hu₂ hu
    · rw [(deriv_smoothDecCutoff_eq_zero_of_not_mem hu).2, abs_zero]
      exact abs_nonneg _

private lemma tendsto_smoothDecCutoff_scaled (s : ℝ) :
    Tendsto (fun k : ℕ ↦ smoothDecCutoff ((k + 1 : ℝ) * s)) atTop
      (𝓝 (if s ≤ 0 then 1 else 0)) := by
  by_cases hs : s ≤ 0
  · simp only [hs, ↓reduceIte]
    have hconst : (fun k : ℕ ↦ smoothDecCutoff ((k + 1 : ℝ) * s)) = fun _ ↦ 1 := by
      ext k
      exact smoothDecCutoff_one_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)
    rw [hconst]
    exact tendsto_const_nhds
  · have hs_pos : 0 < s := not_le.mp hs
    simp only [hs, ↓reduceIte]
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / s)
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
    refine smoothDecCutoff_zero_of_one_le ?_
    have hk' : 1 / s < (k + 1 : ℝ) := by
      have hk1 : (K : ℝ) < (k : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hk
      exact hK.trans hk1
    exact ((div_lt_iff₀ hs_pos).mp hk').le

private lemma integrable_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun g : ι → ℝ ↦ |g a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a
  exact hmp.integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

private lemma integral_eval_mul_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (f : (ι → ℝ) → ℝ) {A B : ℝ}
    (hf_cont : Continuous f)
    (hf_cd : ∀ g : ι → ℝ, ContDiff ℝ 1 (fun v ↦ f (Function.update g a v)))
    (hf_bdd : ∀ g, |f g| ≤ A)
    (hf'_cont : Continuous fun g : ι → ℝ ↦ deriv (fun v ↦ f (Function.update g a v)) (g a))
    (hf'_bdd : ∀ g, |deriv (fun v ↦ f (Function.update g a v)) (g a)| ≤ B) :
    ∫ g : ι → ℝ, g a * f g ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ g : ι → ℝ, deriv (fun v ↦ f (Function.update g a v)) (g a)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hLHS_int : Integrable (fun g : ι → ℝ ↦ g a * f g) μ₀ := by
    refine ((integrable_eval_pi_gaussianReal a).const_mul A).mono'
      (((continuous_apply a).mul hf_cont).aestronglyMeasurable) (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hf_bdd g) (abs_nonneg _)
  have hRHS_int : Integrable
      (fun g : ι → ℝ ↦ deriv (fun v ↦ f (Function.update g a v)) (g a)) μ₀ := by
    refine (integrable_const B).mono' hf'_cont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hf'_bdd g
  calc ∫ g : ι → ℝ, g a * f g ∂μ₀
      = ∫ g : ι → ℝ, ∫ v : ℝ,
          Function.update g a v a * f (Function.update g a v) ∂gaussianReal 0 1 ∂μ₀ :=
        (TauCeti.integral_integral_update_pi _ a hLHS_int).symm
    _ = ∫ g : ι → ℝ, ∫ v : ℝ,
          deriv (fun u ↦ f (Function.update g a u)) v ∂gaussianReal 0 1 ∂μ₀ := by
        refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
        have h1d := TauCeti.Probability.integral_mul_comp_affine_gaussianReal
          (f := fun v ↦ f (Function.update g a v)) (hf_cd g)
          (fun v ↦ hf_bdd _)
          (fun v ↦ by
            have heq : (fun u ↦ f (Function.update g a u)) =
                fun u ↦ f (Function.update (Function.update g a v) a u) := by
              ext u
              rw [Function.update_idem]
            simpa only [Function.update_self, ← heq] using hf'_bdd (Function.update g a v)) 0 1
        simpa only [Function.update_self, zero_add, one_mul] using h1d
    _ = ∫ g : ι → ℝ, deriv (fun v ↦ f (Function.update g a v)) (g a) ∂μ₀ := by
        have heq_in : (fun g : ι → ℝ ↦ ∫ v : ℝ,
              deriv (fun u ↦ f (Function.update g a u)) v ∂gaussianReal 0 1) =
            fun g : ι → ℝ ↦ ∫ v : ℝ,
              deriv (fun u ↦ f (Function.update (Function.update g a v) a u))
                ((Function.update g a v) a) ∂gaussianReal 0 1 := by
          ext g
          refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
          have heq : (fun u ↦ f (Function.update g a u)) =
              fun u ↦ f (Function.update (Function.update g a v) a u) := by
            ext u
            rw [Function.update_idem]
          simp only [Function.update_self, ← heq]
        rw [heq_in]
        exact TauCeti.integral_integral_update_pi _ a hRHS_int

private lemma ibp_affine_G {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ℝ → ℝ) (B₁ B₂ : ι → ℝ)
    (hφ_cd : ∀ i, ContDiff ℝ 2 (φ i))
    (hφ_nn : ∀ i x, 0 ≤ φ i x) (hφ_le : ∀ i x, φ i x ≤ 1)
    (hB₁_nn : ∀ i, 0 ≤ B₁ i) (hB₁ : ∀ i x, |deriv (φ i) x| ≤ B₁ i)
    (hB₂_nn : ∀ i, 0 ≤ B₂ i) (hB₂ : ∀ i x, |deriv (deriv (φ i)) x| ≤ B₂ i)
    (M : Matrix ι ι ℝ) (hM_symm : M.IsSymm) (c : ℝ) (w : ι → ℝ) (i : ι) :
    let z : (ι → ℝ) → ι → ℝ := fun v j ↦ c * (∑ b, M j b * v b) + w j
    let G : (ι → ℝ) → ℝ := fun z ↦ deriv (φ i) (z i) * ∏ k ∈ Finset.univ.erase i, φ k (z k)
    let H : ι → (ι → ℝ) → ℝ := fun j z ↦
      if j = i then
        deriv (deriv (φ i)) (z i) * ∏ k ∈ Finset.univ.erase i, φ k (z k)
      else
        deriv (φ i) (z i) * deriv (φ j) (z j) * ∏ k ∈ (Finset.univ.erase i).erase j, φ k (z k)
    ∫ v : ι → ℝ, (∑ b, M i b * v b) * G (z v) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      c * ∑ j : ι, (M * M) i j * ∫ v : ι → ℝ, H j (z v)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  intro z G H
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hφ_cd1 (k : ι) : ContDiff ℝ 1 (φ k) := (hφ_cd k).of_le one_le_two
  have hφ_d_cd1 (k : ι) : ContDiff ℝ 1 (deriv (φ k)) := (contDiff_succ_iff_deriv.mp (hφ_cd k)).2.2
  have hφ_cont (k : ι) : Continuous (φ k) := (hφ_cd1 k).continuous
  have hφ_d_cont (k : ι) : Continuous (deriv (φ k)) := (hφ_d_cd1 k).continuous
  have hφ_d2_cont (k : ι) : Continuous (deriv (deriv (φ k))) :=
    (hφ_d_cd1 k).continuous_deriv le_rfl
  have hφ_abs (k : ι) (x : ℝ) : |φ k x| ≤ 1 := by
    rw [abs_of_nonneg (hφ_nn k x)]; exact hφ_le k x
  have hG_bdd (u : ι → ℝ) : |G u| ≤ B₁ i := by
    dsimp [G]; rw [abs_mul, Finset.abs_prod]
    calc |deriv (φ i) (u i)| * ∏ k ∈ Finset.univ.erase i, |φ k (u k)|
        ≤ B₁ i * 1 := mul_le_mul (hB₁ i (u i))
          (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hφ_abs k (u k))
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (hB₁_nn i)
      _ = B₁ i := mul_one _
  have hH_bdd (j : ι) (u : ι → ℝ) : |H j u| ≤ max (B₂ i) (B₁ i * B₁ j) := by
    dsimp [H]; split_ifs with hji
    · subst j; rw [abs_mul, Finset.abs_prod]
      refine le_trans (mul_le_mul (hB₂ i (u i))
        (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hφ_abs k (u k))
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (hB₂_nn i)) ?_
      rw [mul_one]; exact le_max_left _ _
    · rw [abs_mul, abs_mul, Finset.abs_prod]
      refine le_trans (mul_le_mul (mul_le_mul (hB₁ i (u i)) (hB₁ j (u j))
          (abs_nonneg _) (hB₁_nn i))
        (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hφ_abs k (u k))
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg (hB₁_nn i) (hB₁_nn j))) ?_
      rw [mul_one]; exact le_max_right _ _
  have hz_cont (j : ι) : Continuous (fun v : ι → ℝ ↦ z v j) := by
    dsimp [z]; fun_prop
  have hG_cont : Continuous (fun v : ι → ℝ ↦ G (z v)) :=
    ((hφ_d_cont i).comp (hz_cont i)).mul
      (continuous_finsetProd (Finset.univ.erase i) fun k _ ↦ (hφ_cont k).comp (hz_cont k))
  have hH_cont (j : ι) : Continuous (fun v : ι → ℝ ↦ H j (z v)) := by
    dsimp [H]; split_ifs
    · exact ((hφ_d2_cont i).comp (hz_cont i)).mul
        (continuous_finsetProd (Finset.univ.erase i) fun k _ ↦ (hφ_cont k).comp (hz_cont k))
    · exact (((hφ_d_cont i).comp (hz_cont i)).mul ((hφ_d_cont j).comp (hz_cont j))).mul
        (continuous_finsetProd ((Finset.univ.erase i).erase j) fun k _ ↦
          (hφ_cont k).comp (hz_cont k))
  have hH_int (j : ι) : Integrable (fun v : ι → ℝ ↦ H j (z v)) μ₀ :=
    (integrable_const (max (B₂ i) (B₁ i * B₁ j))).mono' (hH_cont j).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by rw [Real.norm_eq_abs]; exact hH_bdd j _)
  have ha_int (a : ι) : Integrable (fun v : ι → ℝ ↦ v a * G (z v)) μ₀ :=
    ((integrable_eval_pi_gaussianReal a).const_mul (B₁ i)).mono'
      (((continuous_apply a).mul hG_cont).aestronglyMeasurable)
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm (B₁ i)]
        exact mul_le_mul_of_nonneg_left (hG_bdd _) (abs_nonneg _))
  have hsplit : (fun v : ι → ℝ ↦ (∑ a, M i a * v a) * G (z v)) =
      fun v ↦ ∑ a, M i a * (v a * G (z v)) := by
    ext v; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsplit, integral_finsetSum Finset.univ fun a _ ↦ (ha_int a).const_mul _]
  have hterm (a : ι) :
      ∫ v : ι → ℝ, M i a * (v a * G (z v)) ∂μ₀ =
        M i a * (c * ∑ j : ι, M j a * ∫ v : ι → ℝ, H j (z v) ∂μ₀) := by
    rw [integral_const_mul]
    congr 1
    have hz_upd (v : ι → ℝ) (j : ι) : (fun u : ℝ ↦ z (Function.update v a u) j) =
        fun u ↦ c * ((∑ b ∈ Finset.univ.erase a, M j b * v b) + M j a * u) + w j := by
      ext u; dsimp [z]; congr 2
      rw [← Finset.sum_erase_add Finset.univ (fun b ↦ M j b * Function.update v a u b)
        (Finset.mem_univ a)]
      simp only [Function.update_self]; congr 1
      exact Finset.sum_congr rfl fun b hb ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
    have hz_cd (v : ι → ℝ) (j : ι) : ContDiff ℝ 1 (fun u : ℝ ↦ z (Function.update v a u) j) := by
      rw [hz_upd v j]; fun_prop
    have hz_deriv (v : ι → ℝ) (j : ι) (u : ℝ) :
        HasDerivAt (fun s ↦ z (Function.update v a s) j) (c * M j a) u := by
      rw [hz_upd v j]
      have h1 : HasDerivAt (fun s : ℝ ↦ (∑ b ∈ Finset.univ.erase a, M j b * v b) + M j a * s)
          (M j a) u := by
        simpa using ((hasDerivAt_id u).const_mul (M j a)).const_add
          (∑ b ∈ Finset.univ.erase a, M j b * v b)
      simpa using (h1.const_mul c).add_const (w j)
    have hG_deriv (v : ι → ℝ) (u : ℝ) :
        HasDerivAt (fun s ↦ G (z (Function.update v a s)))
          (∑ j : ι, H j (z (Function.update v a u)) * (c * M j a)) u := by
      have h1 : HasDerivAt (fun s ↦ deriv (φ i) (z (Function.update v a s) i))
          (deriv (deriv (φ i)) (z (Function.update v a u) i) * (c * M i a)) u :=
        ((hφ_d_cd1 i).differentiable one_ne_zero _).hasDerivAt.comp u (hz_deriv v i u)
      have h2 : HasDerivAt (fun s ↦ ∏ k ∈ Finset.univ.erase i, φ k (z (Function.update v a s) k))
          (∑ j ∈ Finset.univ.erase i,
            (∏ k ∈ (Finset.univ.erase i).erase j, φ k (z (Function.update v a u) k)) •
              (deriv (φ j) (z (Function.update v a u) j) * (c * M j a))) u :=
        HasDerivAt.fun_finsetProd fun k _ ↦
          ((hφ_cd1 k).differentiable one_ne_zero _).hasDerivAt.comp u (hz_deriv v k u)
      refine (h1.mul h2).congr_deriv ?_
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ H j (z (Function.update v a u)) * (c * M j a)) (Finset.mem_univ i)]
      dsimp only [H]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp hj).1), smul_eq_mul]; ring
    have hG_cd (v : ι → ℝ) : ContDiff ℝ 1 (fun u ↦ G (z (Function.update v a u))) := by
      dsimp [G]
      refine ((hφ_d_cd1 i).comp (hz_cd v i)).mul ?_
      exact contDiff_prod fun k _ ↦ (hφ_cd1 k).comp (hz_cd v k)
    have hderiv_eq : (fun v : ι → ℝ ↦ deriv (fun u ↦ G (z (Function.update v a u))) (v a)) =
        fun v ↦ ∑ j : ι, (c * M j a) * H j (z v) := by
      ext v
      rw [(hG_deriv v (v a)).deriv, Function.update_eq_self]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hderiv_cont : Continuous (fun v : ι → ℝ ↦
        deriv (fun u ↦ G (z (Function.update v a u))) (v a)) := by
      rw [hderiv_eq]
      exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (hH_cont j)
    have hderiv_bdd (v : ι → ℝ) :
        |deriv (fun u ↦ G (z (Function.update v a u))) (v a)| ≤
          ∑ j : ι, |c * M j a| * max (B₂ i) (B₁ i * B₁ j) := by
      rw [congrFun hderiv_eq v]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hH_bdd j _) (abs_nonneg _)
    rw [integral_eval_mul_pi_gaussianReal a (fun v ↦ G (z v)) hG_cont hG_cd
        (fun v ↦ hG_bdd _) hderiv_cont hderiv_bdd,
      hderiv_eq, integral_finsetSum Finset.univ fun j _ ↦ (hH_int j).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    ring
  simp_rw [hterm]
  calc ∑ a : ι, M i a * (c * ∑ j : ι, M j a * ∫ v, H j (z v) ∂μ₀)
      = c * ∑ a : ι, ∑ j : ι, (M i a * M j a) * ∫ v, H j (z v) ∂μ₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = c * ∑ j : ι, (∑ a : ι, M i a * M a j) * ∫ v, H j (z v) ∂μ₀ := by
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hM_symm.apply j a]
    _ = c * ∑ j : ι, (M * M) i j * ∫ v, H j (z v) ∂μ₀ := by
        simp_rw [← Matrix.mul_apply]

/-- **Kahane's separable Gaussian comparison inequality**: if `S₁, S₂ : Matrix ι ι ℝ` are
positive semidefinite (possibly singular) with equal diagonals (`S₁ i i = S₂ i i`) and
off-diagonal inequality `S₁ i j ≤ S₂ i j` (`i ≠ j`), and each `φ i : ℝ → ℝ` is `C^2`, takes
values in `[0, 1]`, and has nonpositive first derivative and bounded first and second
derivatives, then
`∫ x, (∏ i, φ i (x i)) ∂(multivariateGaussian 0 S₁) ≤`
`∫ x, (∏ i, φ i (x i)) ∂(multivariateGaussian 0 S₂)`. -/
theorem multivariateGaussian_integral_prod_le_of_entrywise_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hdiag : ∀ i, S₁ i i = S₂ i i) (hoff : ∀ i j, i ≠ j → S₁ i j ≤ S₂ i j)
    (φ : ι → ℝ → ℝ) (hφ_cd : ∀ i, ContDiff ℝ 2 (φ i))
    (hφ_nn : ∀ i x, 0 ≤ φ i x) (hφ_le : ∀ i x, φ i x ≤ 1)
    (hφ_d_nonpos : ∀ i x, deriv (φ i) x ≤ 0)
    (hφ_d_bdd : ∀ i, ∃ B₁, ∀ x, |deriv (φ i) x| ≤ B₁)
    (hφ_d2_bdd : ∀ i, ∃ B₂, ∀ x, |deriv (deriv (φ i)) x| ≤ B₂) :
    ∫ x : EuclideanSpace ℝ ι, (∏ i, φ i (x i)) ∂(multivariateGaussian 0 S₁) ≤
      ∫ x : EuclideanSpace ℝ ι, (∏ i, φ i (x i)) ∂(multivariateGaussian 0 S₂) := by
  choose B₁ hB₁ using hφ_d_bdd
  choose B₂ hB₂ using hφ_d2_bdd
  have hB₁_nn (i : ι) : 0 ≤ B₁ i := (abs_nonneg _).trans (hB₁ i 0)
  have hB₂_nn (i : ι) : 0 ≤ B₂ i := (abs_nonneg _).trans (hB₂ i 0)
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let μ : Measure ((ι → ℝ) × (ι → ℝ)) := μ₀.prod μ₀
  let R₁ : Matrix ι ι ℝ := CFC.sqrt S₁
  let R₂ : Matrix ι ι ℝ := CFC.sqrt S₂
  have hR₁_psd : R₁.PosSemidef := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₁))
  have hR₂_psd : R₂.PosSemidef := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₂))
  have hR₁_symm : R₁.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR₁_psd.isHermitian
  have hR₂_symm : R₂.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR₂_psd.isHermitian
  have hR₁_sq : R₁ * R₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.nonneg
  have hR₂_sq : R₂ * R₂ = S₂ := CFC.sqrt_mul_sqrt_self S₂ hS₂.nonneg
  let X : (ι → ℝ) → (ι → ℝ) := fun g i ↦ ∑ a, R₁ i a * g a
  let Y : (ι → ℝ) → (ι → ℝ) := fun h i ↦ ∑ a, R₂ i a * h a
  let Z : ℝ → (ι → ℝ) × (ι → ℝ) → (ι → ℝ) :=
    fun θ p i ↦ Real.cos θ * Y p.2 i + Real.sin θ * X p.1 i
  let F : (ι → ℝ) → ℝ := fun z ↦ ∏ i, φ i (z i)
  let G : ι → (ι → ℝ) → ℝ := fun i z ↦ deriv (φ i) (z i) * ∏ k ∈ Finset.univ.erase i, φ k (z k)
  let H : ι → ι → (ι → ℝ) → ℝ := fun i j z ↦
    if j = i then
      deriv (deriv (φ i)) (z i) * ∏ k ∈ Finset.univ.erase i, φ k (z k)
    else
      deriv (φ i) (z i) * deriv (φ j) (z j) * ∏ k ∈ (Finset.univ.erase i).erase j, φ k (z k)
  let Φ : ℝ → ℝ := fun θ ↦ ∫ p, F (Z θ p) ∂μ
  have hφ_cd1 (i : ι) : ContDiff ℝ 1 (φ i) := (hφ_cd i).of_le one_le_two
  have hφ_d_cd1 (i : ι) : ContDiff ℝ 1 (deriv (φ i)) :=
    (contDiff_succ_iff_deriv.mp (hφ_cd i)).2.2
  have hφ_cont (i : ι) : Continuous (φ i) := (hφ_cd1 i).continuous
  have hφ_d_cont (i : ι) : Continuous (deriv (φ i)) := (hφ_d_cd1 i).continuous
  have hφ_d2_cont (i : ι) : Continuous (deriv (deriv (φ i))) :=
    (hφ_d_cd1 i).continuous_deriv le_rfl
  have hφ_abs (i : ι) (x : ℝ) : |φ i x| ≤ 1 := by
    rw [abs_of_nonneg (hφ_nn i x)]; exact hφ_le i x
  have hF_bdd (z : ι → ℝ) : |F z| ≤ 1 := by
    dsimp [F]; rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hφ_abs i (z i)
  have hG_bdd (i : ι) (z : ι → ℝ) : |G i z| ≤ B₁ i := by
    dsimp [G]; rw [abs_mul, Finset.abs_prod]
    calc |deriv (φ i) (z i)| * ∏ k ∈ Finset.univ.erase i, |φ k (z k)|
        ≤ B₁ i * 1 := mul_le_mul (hB₁ i (z i))
          (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hφ_abs k (z k))
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (hB₁_nn i)
      _ = B₁ i := mul_one _
  have hH_bdd (i j : ι) (z : ι → ℝ) : |H i j z| ≤ max (B₂ i) (B₁ i * B₁ j) := by
    dsimp [H]; split_ifs with hji
    · subst j; rw [abs_mul, Finset.abs_prod]
      refine le_trans (mul_le_mul (hB₂ i (z i))
        (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hφ_abs k (z k))
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (hB₂_nn i)) ?_
      rw [mul_one]; exact le_max_left _ _
    · rw [abs_mul, abs_mul, Finset.abs_prod]
      refine le_trans (mul_le_mul (mul_le_mul (hB₁ i (z i)) (hB₁ j (z j))
          (abs_nonneg _) (hB₁_nn i))
        (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hφ_abs k (z k))
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg (hB₁_nn i) (hB₁_nn j))) ?_
      rw [mul_one]; exact le_max_right _ _
  have hH_nn (i j : ι) (hij : i ≠ j) (z : ι → ℝ) : 0 ≤ H i j z := by
    dsimp [H]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij.symm)]
    refine mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (hφ_d_nonpos i (z i)) (hφ_d_nonpos j (z j)))
      (Finset.prod_nonneg fun k _ ↦ hφ_nn k (z k))
  have hX_cont (i : ι) : Continuous (fun g : ι → ℝ ↦ X g i) := by dsimp [X]; fun_prop
  have hY_cont (i : ι) : Continuous (fun h : ι → ℝ ↦ Y h i) := by dsimp [Y]; fun_prop
  have hZ_cont (θ : ℝ) (i : ι) : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦ Z θ p i) := by
    dsimp [Z]
    exact (continuous_const.mul ((hY_cont i).comp continuous_snd)).add
      (continuous_const.mul ((hX_cont i).comp continuous_fst))
  have hF_cont (θ : ℝ) : Continuous (fun p ↦ F (Z θ p)) :=
    continuous_finsetProd Finset.univ fun i _ ↦ (hφ_cont i).comp (hZ_cont θ i)
  have hG_cont (θ : ℝ) (i : ι) : Continuous (fun p ↦ G i (Z θ p)) :=
    ((hφ_d_cont i).comp (hZ_cont θ i)).mul
      (continuous_finsetProd (Finset.univ.erase i) fun k _ ↦ (hφ_cont k).comp (hZ_cont θ k))
  have hH_cont (θ : ℝ) (i j : ι) : Continuous (fun p ↦ H i j (Z θ p)) := by
    dsimp [H]; split_ifs
    · exact ((hφ_d2_cont i).comp (hZ_cont θ i)).mul
        (continuous_finsetProd (Finset.univ.erase i) fun k _ ↦ (hφ_cont k).comp (hZ_cont θ k))
    · exact (((hφ_d_cont i).comp (hZ_cont θ i)).mul ((hφ_d_cont j).comp (hZ_cont θ j))).mul
        (continuous_finsetProd ((Finset.univ.erase i).erase j) fun k _ ↦
          (hφ_cont k).comp (hZ_cont θ k))
  have hX_int (i : ι) : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ |X p.1 i|) μ := by
    have hx : Integrable (fun g : ι → ℝ ↦ ∑ a, |R₁ i a| * |g a|) μ₀ :=
      integrable_finsetSum Finset.univ fun a _ ↦ (integrable_eval_pi_gaussianReal a).const_mul _
    refine (hx.comp_fst μ₀).mono' (((hX_cont i).comp continuous_fst).abs.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    calc |X p.1 i| = |∑ a, R₁ i a * p.1 a| := rfl
      _ ≤ ∑ a, |R₁ i a * p.1 a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a, |R₁ i a| * |p.1 a| := Finset.sum_congr rfl fun a _ ↦ abs_mul _ _
  have hY_int (i : ι) : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ |Y p.2 i|) μ := by
    have hy : Integrable (fun h : ι → ℝ ↦ ∑ a, |R₂ i a| * |h a|) μ₀ :=
      integrable_finsetSum Finset.univ fun a _ ↦ (integrable_eval_pi_gaussianReal a).const_mul _
    refine (hy.comp_snd μ₀).mono' (((hY_cont i).comp continuous_snd).abs.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    calc |Y p.2 i| = |∑ a, R₂ i a * p.2 a| := rfl
      _ ≤ ∑ a, |R₂ i a * p.2 a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a, |R₂ i a| * |p.2 a| := Finset.sum_congr rfl fun a _ ↦ abs_mul _ _
  have h_deriv_Φ : ∀ θ : ℝ, HasDerivAt Φ
      (∑ i : ι, (Real.cos θ * ∫ p, X p.1 i * G i (Z θ p) ∂μ -
        Real.sin θ * ∫ p, Y p.2 i * G i (Z θ p) ∂μ)) θ := by
    intro θ₀
    let F' : ℝ → (ι → ℝ) × (ι → ℝ) → ℝ := fun θ p ↦
      ∑ i : ι, G i (Z θ p) * (-Real.sin θ * Y p.2 i + Real.cos θ * X p.1 i)
    let bound : (ι → ℝ) × (ι → ℝ) → ℝ := fun p ↦ ∑ i : ι, B₁ i * (|Y p.2 i| + |X p.1 i|)
    have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun p ↦ F (Z θ p)) μ :=
      .of_forall fun θ ↦ (hF_cont θ).aestronglyMeasurable
    have hF_int : Integrable (fun p ↦ F (Z θ₀ p)) μ :=
      (integrable_const (1 : ℝ)).mono' (hF_cont θ₀).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hF_bdd _)
    have hF'_meas : AEStronglyMeasurable (F' θ₀) μ := by
      have hc : Continuous (F' θ₀) := continuous_finsetSum Finset.univ fun i _ ↦
        (hG_cont θ₀ i).mul ((continuous_const.mul ((hY_cont i).comp continuous_snd)).add
          (continuous_const.mul ((hX_cont i).comp continuous_fst)))
      exact hc.aestronglyMeasurable
    have h_bound_int : Integrable bound μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ ((hY_int i).add (hX_int i)).const_mul (B₁ i)
    have h_bound : ∀ᵐ p ∂μ, ∀ θ ∈ Set.univ, ‖F' θ p‖ ≤ bound p := by
      refine ae_of_all _ fun p θ _ ↦ ?_
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul (hG_bdd i (Z θ p)) ?_ (abs_nonneg _) (hB₁_nn i)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_neg]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)
      · rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)
    have h_diff : ∀ᵐ p ∂μ, ∀ θ ∈ Set.univ, HasDerivAt (fun t ↦ F (Z t p)) (F' θ p) θ := by
      refine ae_of_all _ fun p θ _ ↦ ?_
      have hZi (i : ι) : HasDerivAt (fun t ↦ Z t p i)
          (-Real.sin θ * Y p.2 i + Real.cos θ * X p.1 i) θ :=
        ((Real.hasDerivAt_cos θ).mul_const (Y p.2 i)).add
          ((Real.hasDerivAt_sin θ).mul_const (X p.1 i))
      have hφi (i : ι) : HasDerivAt (fun t ↦ φ i (Z t p i))
          (deriv (φ i) (Z θ p i) * (-Real.sin θ * Y p.2 i + Real.cos θ * X p.1 i)) θ :=
        ((hφ_cd1 i).differentiable one_ne_zero _).hasDerivAt.comp θ (hZi i)
      refine (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ ↦ hφi i).congr_deriv ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_eq_mul]; dsimp only [G]; ring
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
      hF_meas hF_int hF'_meas h_bound h_bound_int h_diff).2
    refine hd.congr_deriv ?_
    have hXG_int (i : ι) : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ X p.1 i * G i (Z θ₀ p)) μ :=
      ((hX_int i).const_mul (B₁ i)).mono'
        (((hX_cont i).comp continuous_fst).mul (hG_cont θ₀ i)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm (B₁ i)]
          exact mul_le_mul_of_nonneg_left (hG_bdd i _) (abs_nonneg _))
    have hYG_int (i : ι) : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ Y p.2 i * G i (Z θ₀ p)) μ :=
      ((hY_int i).const_mul (B₁ i)).mono'
        (((hY_cont i).comp continuous_snd).mul (hG_cont θ₀ i)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm (B₁ i)]
          exact mul_le_mul_of_nonneg_left (hG_bdd i _) (abs_nonneg _))
    have hterm_int (i : ι) : Integrable
        (fun p : (ι → ℝ) × (ι → ℝ) ↦
          G i (Z θ₀ p) * (-Real.sin θ₀ * Y p.2 i + Real.cos θ₀ * X p.1 i)) μ := by
      have heq : (fun p : (ι → ℝ) × (ι → ℝ) ↦
            G i (Z θ₀ p) * (-Real.sin θ₀ * Y p.2 i + Real.cos θ₀ * X p.1 i)) =
          fun p ↦ Real.cos θ₀ * (X p.1 i * G i (Z θ₀ p)) -
            Real.sin θ₀ * (Y p.2 i * G i (Z θ₀ p)) := by ext p; ring
      rw [heq]; exact ((hXG_int i).const_mul _).sub ((hYG_int i).const_mul _)
    dsimp only [F']
    rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (fun p : (ι → ℝ) × (ι → ℝ) ↦
          G i (Z θ₀ p) * (-Real.sin θ₀ * Y p.2 i + Real.cos θ₀ * X p.1 i)) =
        fun p ↦ Real.cos θ₀ * (X p.1 i * G i (Z θ₀ p)) -
          Real.sin θ₀ * (Y p.2 i * G i (Z θ₀ p)) := by ext p; ring
    rw [heq, integral_sub ((hXG_int i).const_mul _) ((hYG_int i).const_mul _),
      integral_const_mul, integral_const_mul]
  have hH_int (θ : ℝ) (i j : ι) : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ H i j (Z θ p)) μ :=
    (integrable_const (max (B₂ i) (B₁ i * B₁ j))).mono'
      (hH_cont θ i j).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hH_bdd i j _)
  have hXG_int (θ : ℝ) (i : ι) : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ X p.1 i * G i (Z θ p)) μ :=
    ((hX_int i).const_mul (B₁ i)).mono'
      (((hX_cont i).comp continuous_fst).mul (hG_cont θ i)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm (B₁ i)]
        exact mul_le_mul_of_nonneg_left (hG_bdd i _) (abs_nonneg _))
  have hYG_int (θ : ℝ) (i : ι) : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ Y p.2 i * G i (Z θ p)) μ :=
    ((hY_int i).const_mul (B₁ i)).mono'
      (((hY_cont i).comp continuous_snd).mul (hG_cont θ i)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm (B₁ i)]
        exact mul_le_mul_of_nonneg_left (hG_bdd i _) (abs_nonneg _))
  have hX_ibp (θ : ℝ) (i : ι) :
      ∫ p : (ι → ℝ) × (ι → ℝ), X p.1 i * G i (Z θ p) ∂μ =
        Real.sin θ * ∑ j : ι, S₁ i j * ∫ p, H i j (Z θ p) ∂μ := by
    rw [integral_prod_symm _ (hXG_int θ i)]
    have hinner (h : ι → ℝ) :
        ∫ g : ι → ℝ, X g i * G i (Z θ (g, h)) ∂μ₀ =
          ∑ j : ι, ∫ g : ι → ℝ, (Real.sin θ * S₁ i j) * H i j (Z θ (g, h)) ∂μ₀ := by
      have hz_eq (g : ι → ℝ) (k : ι) :
          Real.sin θ * (∑ b, R₁ k b * g b) + Real.cos θ * Y h k = Z θ (g, h) k := by
        dsimp [Z, X]; ring
      have hibp := ibp_affine_G φ B₁ B₂ hφ_cd hφ_nn hφ_le hB₁_nn hB₁
        hB₂_nn hB₂ R₁ hR₁_symm (Real.sin θ) (fun k ↦ Real.cos θ * Y h k) i
      simp only [hz_eq] at hibp
      rw [hibp, hR₁_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, integral_const_mul]
    simp_rw [hinner]
    rw [integral_finsetSum Finset.univ fun j _ ↦
        ((hH_int θ i j).const_mul (Real.sin θ * S₁ i j)).integral_prod_right,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_prod_symm _ ((hH_int θ i j).const_mul (Real.sin θ * S₁ i j)),
      integral_const_mul, mul_assoc]
  have hY_ibp (θ : ℝ) (i : ι) :
      ∫ p : (ι → ℝ) × (ι → ℝ), Y p.2 i * G i (Z θ p) ∂μ =
        Real.cos θ * ∑ j : ι, S₂ i j * ∫ p, H i j (Z θ p) ∂μ := by
    rw [integral_prod _ (hYG_int θ i)]
    have hinner (g : ι → ℝ) :
        ∫ h : ι → ℝ, Y h i * G i (Z θ (g, h)) ∂μ₀ =
          ∑ j : ι, ∫ h : ι → ℝ, (Real.cos θ * S₂ i j) * H i j (Z θ (g, h)) ∂μ₀ := by
      have hz_eq (h : ι → ℝ) (k : ι) :
          Real.cos θ * (∑ b, R₂ k b * h b) + Real.sin θ * X g k = Z θ (g, h) k := by
        dsimp [Z, Y]
      have hibp := ibp_affine_G φ B₁ B₂ hφ_cd hφ_nn hφ_le hB₁_nn hB₁
        hB₂_nn hB₂ R₂ hR₂_symm (Real.cos θ) (fun k ↦ Real.sin θ * X g k) i
      simp only [hz_eq] at hibp
      rw [hibp, hR₂_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, integral_const_mul]
    simp_rw [hinner]
    rw [integral_finsetSum Finset.univ fun j _ ↦
        ((hH_int θ i j).const_mul (Real.cos θ * S₂ i j)).integral_prod_left,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_prod _ ((hH_int θ i j).const_mul (Real.cos θ * S₂ i j)),
      integral_const_mul, mul_assoc]
  have hΦ_anti : AntitoneOn Φ (Set.Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (h_deriv_Φ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (h_deriv_Φ θ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ ?_
    rw [(h_deriv_Φ θ).deriv]
    have hθ_mem : θ ∈ Set.Icc 0 (Real.pi / 2) := interior_subset hθ
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_mem_Icc ⟨hθ_mem.1, hθ_mem.2.trans (by linarith [Real.pi_pos])⟩
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ_mem.1], hθ_mem.2⟩
    have hrew :
        (∑ i : ι, (Real.cos θ * ∫ p, X p.1 i * G i (Z θ p) ∂μ -
          Real.sin θ * ∫ p, Y p.2 i * G i (Z θ p) ∂μ)) =
        (Real.sin θ * Real.cos θ) *
          ∑ i : ι, ∑ j : ι, (S₁ i j - S₂ i j) * ∫ p, H i j (Z θ p) ∂μ := by
      simp_rw [hX_ibp θ, hY_ibp θ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsin hcos) ?_
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hoff i j hij))
        (integral_nonneg fun p ↦ hH_nn i j hij (Z θ p))
  have hle_Φ : Φ (Real.pi / 2) ≤ Φ 0 :=
    hΦ_anti ⟨le_rfl, Real.pi_div_two_pos.le⟩ ⟨Real.pi_div_two_pos.le, le_rfl⟩
      Real.pi_div_two_pos.le
  have h_push (S : Matrix ι ι ℝ) (L : (ι → ℝ) → (ι → ℝ))
      (hL : ∀ g, Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 g) =
        WithLp.toLp 2 (L g)) :
      ∫ x : EuclideanSpace ℝ ι, (∏ i, φ i (x i)) ∂(multivariateGaussian 0 S) =
        ∫ g : ι → ℝ, F (L g) ∂μ₀ := by
    let T : (ι → ℝ) → EuclideanSpace ℝ ι :=
      fun g ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 g)
    have hT_cont : Continuous T :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.comp (PiLp.continuous_toLp 2 _)
    have hF_euclid : Continuous (fun x : EuclideanSpace ℝ ι ↦ ∏ i, φ i (x i)) :=
      continuous_finsetProd Finset.univ fun i _ ↦ (hφ_cont i).comp (PiLp.continuous_apply 2 _ i)
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
      ← map_pi_eq_stdGaussian, Measure.map_map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable
        (PiLp.continuous_toLp 2 _).measurable]
    have hmap_int : ∫ x : EuclideanSpace ℝ ι, ∏ i, φ i (x i) ∂μ₀.map T =
        ∫ g : ι → ℝ, ∏ i, φ i ((T g) i) ∂μ₀ :=
      integral_map hT_cont.measurable.aemeasurable hF_euclid.aestronglyMeasurable
    change ∫ x : EuclideanSpace ℝ ι, ∏ i, φ i (x i) ∂μ₀.map T = _
    rw [hmap_int]
    exact integral_congr_ae (ae_of_all _ fun g ↦ congrArg F (funext fun k ↦
      congrArg (fun v : EuclideanSpace ℝ ι ↦ v k) (hL g)))
  have hΦ0 : Φ 0 = ∫ x : EuclideanSpace ℝ ι, (∏ i, φ i (x i)) ∂(multivariateGaussian 0 S₂) := by
    have hZ0 : (fun p : (ι → ℝ) × (ι → ℝ) ↦ F (Z 0 p)) = fun p ↦ F (Y p.2) := by
      ext p; simp [Z]
    have hF_Y_cont : Continuous (fun h : ι → ℝ ↦ F (Y h)) :=
      continuous_finsetProd Finset.univ fun i _ ↦ (hφ_cont i).comp (hY_cont i)
    have hΦ0' : Φ 0 = ∫ h : ι → ℝ, F (Y h) ∂μ₀ := by
      dsimp [Φ]; rw [hZ0]
      have hmp : MeasurePreserving Prod.snd μ μ₀ := measurePreserving_snd
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF_Y_cont.aestronglyMeasurable]
    rw [hΦ0', h_push S₂ Y fun h ↦ by
      rw [Matrix.toEuclideanCLM_toLp]
      ext i; simp [Y, R₂, Matrix.mulVec, dotProduct]]
  have hΦpi2 : Φ (Real.pi / 2) =
      ∫ x : EuclideanSpace ℝ ι, (∏ i, φ i (x i)) ∂(multivariateGaussian 0 S₁) := by
    have hZpi2 : (fun p : (ι → ℝ) × (ι → ℝ) ↦ F (Z (Real.pi / 2) p)) = fun p ↦ F (X p.1) := by
      ext p; simp [Z]
    have hF_X_cont : Continuous (fun g : ι → ℝ ↦ F (X g)) :=
      continuous_finsetProd Finset.univ fun i _ ↦ (hφ_cont i).comp (hX_cont i)
    have hΦpi2' : Φ (Real.pi / 2) = ∫ g : ι → ℝ, F (X g) ∂μ₀ := by
      dsimp [Φ]; rw [hZpi2]
      have hmp : MeasurePreserving Prod.fst μ μ₀ := measurePreserving_fst
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF_X_cont.aestronglyMeasurable]
    rw [hΦpi2', h_push S₁ X fun g ↦ by
      rw [Matrix.toEuclideanCLM_toLp]
      ext i; simp [X, R₁, Matrix.mulVec, dotProduct]]
  linarith [hle_Φ, hΦ0, hΦpi2]

private lemma multivariateGaussian_zero_le_of_entrywise_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hdiag : ∀ i, S₁ i i = S₂ i i) (hle : ∀ i j, S₁ i j ≤ S₂ i j) (t : ι → ℝ) :
    multivariateGaussian 0 S₁ {x | ∀ i, x i ≤ t i} ≤
      multivariateGaussian 0 S₂ {x | ∀ i, x i ≤ t i} := by
  obtain ⟨B₁, B₂, hB₁_nn, hB₂_nn, hB₁, hB₂⟩ := exists_bound_deriv_smoothDecCutoff
  let φ : ℕ → ι → ℝ → ℝ := fun k i x ↦ smoothDecCutoff ((k + 1 : ℝ) * (x - t i))
  have hsmooth (k : ℕ) :
      ∫ x : EuclideanSpace ℝ ι, (∏ i, φ k i (x i)) ∂(multivariateGaussian 0 S₁) ≤
        ∫ x : EuclideanSpace ℝ ι, (∏ i, φ k i (x i)) ∂(multivariateGaussian 0 S₂) := by
    have hder (i : ι) (y : ℝ) :
        deriv (φ k i) y = (k + 1 : ℝ) * deriv smoothDecCutoff ((k + 1 : ℝ) * (y - t i)) := by
      have ha : HasDerivAt (fun z : ℝ ↦ (k + 1 : ℝ) * (z - t i)) (k + 1 : ℝ) y := by
        simpa using ((hasDerivAt_id y).sub_const (t i)).const_mul (k + 1 : ℝ)
      have hd :=
        ((contDiff_smoothDecCutoff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp y ha
      change deriv (smoothDecCutoff ∘ fun z ↦ (k + 1 : ℝ) * (z - t i)) y = _
      rw [hd.deriv, mul_comm]
    refine multivariateGaussian_integral_prod_le_of_entrywise_le hS₁ hS₂ hdiag
      (fun i j _ ↦ hle i j) (φ k)
      (fun i ↦ contDiff_smoothDecCutoff.comp (by fun_prop))
      (fun i x ↦ smoothDecCutoff_nonneg _) (fun i x ↦ smoothDecCutoff_le_one _)
      (fun i x ↦ by
        rw [hder i x]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (deriv_smoothDecCutoff_nonpos _))
      (fun i ↦ ⟨(k + 1 : ℝ) * B₁, fun x ↦ by
        rw [hder i x, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1)]
        exact mul_le_mul_of_nonneg_left (hB₁ _) (by positivity)⟩)
      (fun i ↦ ⟨(k + 1 : ℝ) ^ 2 * B₂, fun x ↦ ?_⟩)
    have hcd1 : ContDiff ℝ 1 (deriv smoothDecCutoff) :=
      (contDiff_succ_iff_deriv.mp (contDiff_smoothDecCutoff (n := 2))).2.2
    have ha : HasDerivAt (fun z : ℝ ↦ (k + 1 : ℝ) * (z - t i)) (k + 1 : ℝ) x := by
      simpa using ((hasDerivAt_id x).sub_const (t i)).const_mul (k + 1 : ℝ)
    have hd2 : HasDerivAt (fun y ↦ (k + 1 : ℝ) * deriv smoothDecCutoff ((k + 1 : ℝ) * (y - t i)))
        ((k + 1 : ℝ) * (deriv (deriv smoothDecCutoff) ((k + 1 : ℝ) * (x - t i)) *
          (k + 1 : ℝ))) x :=
      ((hcd1.differentiable one_ne_zero _).hasDerivAt.comp x ha).const_mul (k + 1 : ℝ)
    have hder_fn : (fun y ↦ deriv (φ k i) y) =
        fun y ↦ (k + 1 : ℝ) * deriv smoothDecCutoff ((k + 1 : ℝ) * (y - t i)) :=
      funext (hder i)
    have hder2 : deriv (deriv (φ k i)) x =
        deriv (fun y ↦ (k + 1 : ℝ) * deriv smoothDecCutoff ((k + 1 : ℝ) * (y - t i))) x :=
      congrArg (fun f ↦ deriv f x) hder_fn
    rw [hder2, hd2.deriv, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1)]
    calc (k + 1 : ℝ) * (|deriv (deriv smoothDecCutoff) ((k + 1 : ℝ) * (x - t i))| * (k + 1 : ℝ))
        ≤ (k + 1 : ℝ) * (B₂ * (k + 1 : ℝ)) := by gcongr; exact hB₂ _
      _ = (k + 1 : ℝ) ^ 2 * B₂ := by ring
  let A : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i ≤ t i}
  have hA_meas : MeasurableSet A := by
    have heq : A = ⋂ i : ι, {x : EuclideanSpace ℝ ι | x i ≤ t i} := by ext x; simp [A]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet
  have h_tendsto (S : Matrix ι ι ℝ) :
      Tendsto (fun k ↦ ∫ x : EuclideanSpace ℝ ι, (∏ i, φ k i (x i)) ∂(multivariateGaussian 0 S))
        atTop (𝓝 ((multivariateGaussian 0 S).real A)) := by
    have h_lim : ∀ x : EuclideanSpace ℝ ι,
        Tendsto (fun k ↦ ∏ i, φ k i (x i)) atTop (𝓝 (A.indicator (fun _ ↦ (1 : ℝ)) x)) := by
      intro x
      have hpt : A.indicator (fun _ ↦ (1 : ℝ)) x =
          ∏ i : ι, (if x i - t i ≤ 0 then (1 : ℝ) else 0) := by
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx]
          symm
          exact Finset.prod_eq_one fun i _ ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (sub_nonpos.mpr (hx i)) h
        · rw [Set.indicator_of_notMem hx]
          simp only [A, mem_ofPred_eq, not_forall, not_le] at hx
          obtain ⟨i₀, hi₀⟩ := hx
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ i₀)
            (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (sub_pos.mpr hi₀)))
      rw [hpt]
      exact tendsto_finsetProd Finset.univ fun i _ ↦ tendsto_smoothDecCutoff_scaled (x i - t i)
    have h_meas (k : ℕ) : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ ∏ i, φ k i (x i))
        (multivariateGaussian 0 S) := by
      have hc : Continuous (fun x : EuclideanSpace ℝ ι ↦ ∏ i, φ k i (x i)) :=
        continuous_finsetProd Finset.univ fun i _ ↦
          (contDiff_smoothDecCutoff (n := 0)).continuous.comp
            (continuous_const.mul ((PiLp.continuous_apply 2 _ i).sub continuous_const))
      exact hc.aestronglyMeasurable
    have h_bdd (k : ℕ) : ∀ᵐ x ∂(multivariateGaussian 0 S), ‖∏ i, φ k i (x i)‖ ≤ (1 : ℝ) := by
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
      rw [abs_of_nonneg (smoothDecCutoff_nonneg _)]
      exact smoothDecCutoff_le_one _
    have h_dc := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      h_meas (integrable_const _) h_bdd (ae_of_all _ h_lim)
    have hind : (∫ x : EuclideanSpace ℝ ι, A.indicator (fun _ ↦ (1 : ℝ)) x
        ∂(multivariateGaussian 0 S)) = (multivariateGaussian 0 S).real A := by
      simpa [Pi.one_def] using MeasureTheory.integral_indicator_one hA_meas
    rwa [hind] at h_dc
  have hreal_le : (multivariateGaussian 0 S₁).real A ≤ (multivariateGaussian 0 S₂).real A :=
    le_of_tendsto_of_tendsto (h_tendsto S₁) (h_tendsto S₂) (Eventually.of_forall hsmooth)
  rwa [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]

/-- **Slepian's Inequality (1962)** for multivariate Gaussian distributions: if `S₁` and `S₂` are
positive-semidefinite matrices on a finite index type `ι` with equal diagonals (`S₁ i i = S₂ i i`)
and entrywise inequality `S₁ i j ≤ S₂ i j` for all `i, j`, then for any shared mean `m` and
threshold vector `t : ι → ℝ`,
`multivariateGaussian m S₁ {x | ∀ i, x i ≤ t i} ≤ multivariateGaussian m S₂ {x | ∀ i, x i ≤ t i}`.
-/
theorem multivariateGaussian_le_of_entrywise_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hdiag : ∀ i, S₁ i i = S₂ i i) (hle : ∀ i j, S₁ i j ≤ S₂ i j) (t : ι → ℝ) :
    multivariateGaussian m S₁ {x | ∀ i, x i ≤ t i} ≤
      multivariateGaussian m S₂ {x | ∀ i, x i ≤ t i} := by
  have hA_meas : MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ t i} := by
    have heq : {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ t i} =
        ⋂ i : ι, {x : EuclideanSpace ℝ ι | x i ≤ t i} := by ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hmap (S : Matrix ι ι ℝ) (hS : S.PosSemidef) :
      multivariateGaussian m S {x | ∀ i, x i ≤ t i} =
        multivariateGaussian 0 S {x | ∀ i, x i ≤ t i - m i} := by
    have hshift : (multivariateGaussian 0 S).map (fun z ↦ m + (1 : ℝ) • z) =
        multivariateGaussian m S := by
      simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) hS m 1
    rw [← hshift, Measure.map_apply (by fun_prop) hA_meas]
    congr 1
    ext z
    simp [le_sub_iff_add_le']
  rw [hmap S₁ hS₁, hmap S₂ hS₂]
  exact multivariateGaussian_zero_le_of_entrywise_le hS₁ hS₂ hdiag hle (fun i ↦ t i - m i)

/-- Real-valued measure form of **Slepian's Inequality (1962)** for `multivariateGaussian`. -/
theorem multivariateGaussian_real_le_of_entrywise_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hdiag : ∀ i, S₁ i i = S₂ i i) (hle : ∀ i j, S₁ i j ≤ S₂ i j) (t : ι → ℝ) :
    (multivariateGaussian m S₁).real {x | ∀ i, x i ≤ t i} ≤
      (multivariateGaussian m S₂).real {x | ∀ i, x i ≤ t i} :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (multivariateGaussian_le_of_entrywise_le m hS₁ hS₂ hdiag hle t)

/-- For any entrywise nonnegative correlation matrix `S`, Slepian's inequality bounds the
independent lower-orthant probability from below by the correlated one:
`multivariateGaussian m 1 {x | ∀ i, x i ≤ t i} ≤ multivariateGaussian m S {x | ∀ i, x i ≤ t i}`. -/
theorem IsCorrelationMatrix.multivariateGaussian_one_le_of_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : IsCorrelationMatrix S) (hnonneg : ∀ i j, 0 ≤ S i j)
    (m : EuclideanSpace ℝ ι) (t : ι → ℝ) :
    multivariateGaussian m 1 {x | ∀ i, x i ≤ t i} ≤
      multivariateGaussian m S {x | ∀ i, x i ≤ t i} := by
  refine multivariateGaussian_le_of_entrywise_le m Matrix.PosSemidef.one hS.posSemidef
    (fun i ↦ by simp [hS.diag_eq_one i]) (fun i j ↦ ?_) t
  by_cases hij : i = j
  · subst hij; simp [hS.diag_eq_one i]
  · simp [Matrix.one_apply_ne hij, hnonneg i j]

end SlepianInequality

/-! ### 3. The Šidák–Khatri Inequality -/

section SidakKhatri

/-- **Šidák–Khatri Inequality (1967)** for `multivariateGaussian 0 S`: for any matrix
`S : Matrix ι ι ℝ` and thresholds `t : ι → ℝ`, the joint probability of the symmetric rectangle
`{|x i| ≤ t i}` is at least the product of the marginal slab probabilities. Derived from Royen's
Gaussian correlation inequality (`IsGaussian.measure_finset_prod_le_iInter_of_convex_symmetric`). -/
theorem multivariateGaussian_prod_abs_le_inter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (t : ι → ℝ) :
    ∏ i : ι, multivariateGaussian 0 S {x | |x i| ≤ t i} ≤
      multivariateGaussian 0 S {x | ∀ i, |x i| ≤ t i} := by
  by_cases ht : ∀ i, 0 ≤ t i
  · have hmean : ∫ x : EuclideanSpace ℝ ι, x ∂(multivariateGaussian 0 S) = 0 := by
      simp [integral_id_multivariateGaussian]
    have hroyen := IsGaussian.measure_finset_prod_le_iInter_of_convex_symmetric
      (multivariateGaussian 0 S) hmean (Finset.univ : Finset ι)
      (K := fun i ↦ {x : EuclideanSpace ℝ ι | |x i| ≤ t i})
      (fun i _ ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet)
      (fun i _ x hx y hy a b ha hb hab ↦ by
        simp only [mem_ofPred_eq, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at hx hy ⊢
        calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * t i + b * t i := add_le_add (mul_le_mul_of_nonneg_left hx ha)
            (mul_le_mul_of_nonneg_left hy hb)
          _ = t i := by rw [← add_mul, hab, one_mul])
      (fun i _ x hx ↦ by simpa using hx)
    have hinter : (⋂ i ∈ (Finset.univ : Finset ι), {x : EuclideanSpace ℝ ι | |x i| ≤ t i}) =
        {x : EuclideanSpace ℝ ι | ∀ i, |x i| ≤ t i} := by
      ext x; simp
    simpa only [hinter] using hroyen
  · push Not at ht
    obtain ⟨i₀, hi₀⟩ := ht
    have hempty : {x : EuclideanSpace ℝ ι | |x i₀| ≤ t i₀} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hi₀.trans_le (abs_nonneg _)
    have hprod_zero :
        ∏ i : ι, multivariateGaussian 0 S {x | |x i| ≤ t i} = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hempty])
    rw [hprod_zero]
    exact bot_le

/-- **Šidák–Khatri Inequality (1967) for Jointly Gaussian Random Vectors** on arbitrary probability
spaces: if `X : Ω → ι → ℝ` is centered jointly Gaussian (`∀ i, ∫ ω, X ω i ∂P = 0`), then for any
thresholds `t : ι → ℝ`, `∏ i, P {ω | |X ω i| ≤ t i} ≤ P {ω | ∀ i, |X ω i| ≤ t i}`. -/
theorem HasGaussianLaw.prod_abs_le_measure_forall_abs_le {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] {X : Ω → ι → ℝ}
    (hX : HasGaussianLaw X P) (hmean : ∀ i, ∫ ω, X ω i ∂P = 0) (t : ι → ℝ) :
    ∏ i : ι, P {ω | |X ω i| ≤ t i} ≤ P {ω | ∀ i, |X ω i| ≤ t i} := by
  classical
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  let Φ : Ω → EuclideanSpace ℝ ι := fun ω ↦ e (X ω)
  have hΦ : HasGaussianLaw Φ P := hX.map_equiv e
  have hΦ_mean : ∫ ω, Φ ω ∂P = 0 := by
    ext i
    have hi : (∫ ω, Φ ω ∂P) i = ∫ ω, (Φ ω) i ∂P := by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hΦ.integrable).symm
    rw [hi]
    simpa [Φ, e] using hmean i
  by_cases ht : ∀ i, 0 ≤ t i
  · have hroyen := hΦ.measure_finset_prod_le_iInter_of_convex_symmetric hΦ_mean
      (Finset.univ : Finset ι)
      (K := fun i ↦ {x : EuclideanSpace ℝ ι | |x i| ≤ t i})
      (fun i _ ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet)
      (fun i _ x hx y hy a b ha hb hab ↦ by
        simp only [mem_ofPred_eq, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at hx hy ⊢
        calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * t i + b * t i := add_le_add (mul_le_mul_of_nonneg_left hx ha)
            (mul_le_mul_of_nonneg_left hy hb)
          _ = t i := by rw [← add_mul, hab, one_mul])
      (fun i _ x hx ↦ by simpa using hx)
    have hpre (i : ι) : Φ ⁻¹' {x : EuclideanSpace ℝ ι | |x i| ≤ t i} = {ω | |X ω i| ≤ t i} := by
      ext ω; simp [Φ, e]
    have hpre_all : Φ ⁻¹' (⋂ i ∈ (Finset.univ : Finset ι),
          {x : EuclideanSpace ℝ ι | |x i| ≤ t i}) =
        {ω | ∀ i, |X ω i| ≤ t i} := by
      ext ω; simp [Φ, e]
    simpa only [hpre, hpre_all] using hroyen
  · push Not at ht
    obtain ⟨i₀, hi₀⟩ := ht
    have hempty : {ω : Ω | |X ω i₀| ≤ t i₀} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hi₀.trans_le (abs_nonneg _)
    have hprod_zero : ∏ i : ι, P {ω | |X ω i| ≤ t i} = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hempty])
    rw [hprod_zero]
    exact bot_le

end SidakKhatri

/-! ### 4. Positive and Sharpness Witnesses -/

section Witnesses

private lemma multivariateGaussian_one_forall_le_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℝ) :
    multivariateGaussian 0 (1 : Matrix ι ι ℝ) {x | ∀ i, x i ≤ t i} =
      ∏ i : ι, gaussianReal 0 1 (Set.Iic (t i)) := by
  have hpi : multivariateGaussian 0 (1 : Matrix ι ι ℝ) =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    simpa using TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ ι)
  have hA_meas : MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ t i} := by
    have heq : {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ t i} =
        ⋂ i : ι, {x : EuclideanSpace ℝ ι | x i ≤ t i} := by ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hpre : (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ⁻¹'
      {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ t i} = Set.univ.pi fun i ↦ Set.Iic (t i) := by
    ext g; constructor <;> intro hg i <;> [exact fun _ ↦ hg i; exact hg i (Set.mem_univ i)]
  rw [hpi, Measure.map_apply (PiLp.continuous_toLp 2 _).measurable hA_meas, hpre,
    Measure.pi_pi]

/-- **Non-vacuity positive witness on `Fin 2`**: for `S₁ = 1` and the rank-one correlation matrix
`S₂ = Matrix.of (fun _ _ ↦ 1)` on `Fin 2`, both are correlation matrices with `S₁ i j ≤ S₂ i j`,
`multivariateGaussian 0 S₁ {x | ∀ i, x i ≤ 0} = 1 / 4`,
`multivariateGaussian 0 S₂ {x | ∀ i, x i ≤ 0} = 1 / 2`, and `1 / 4 < 1 / 2`. -/
private theorem slepian_fin2_witness :
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    IsCorrelationMatrix S₁ ∧ IsCorrelationMatrix S₂ ∧
      (∀ i j, S₁ i j ≤ S₂ i j) ∧
      multivariateGaussian 0 S₁ {x | ∀ i, x i ≤ 0} = 1 / 4 ∧
      multivariateGaussian 0 S₂ {x | ∀ i, x i ≤ 0} = 1 / 2 ∧
      multivariateGaussian 0 S₁ {x | ∀ i, x i ≤ 0} <
        multivariateGaussian 0 S₂ {x | ∀ i, x i ≤ 0} := by
  intro S₁ S₂
  have hS₁ : IsCorrelationMatrix S₁ := isCorrelationMatrix_one
  have hS₂_psd : S₂.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [S₂]) fun x ↦ ?_
    have hquad : star x ⬝ᵥ (S₂ *ᵥ x) = (x 0 + x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, Fin.isValue, S₂,
        Matrix.of_apply]
      ring
    rw [hquad]
    exact sq_nonneg _
  have hS₂ : IsCorrelationMatrix S₂ := ⟨hS₂_psd, fun _ ↦ rfl⟩
  have hle : ∀ i j, S₁ i j ≤ S₂ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [S₁, S₂]
  have hv₁ : multivariateGaussian 0 S₁ {x | ∀ i, x i ≤ 0} = 1 / 4 := by
    rw [multivariateGaussian_one_forall_le_eq_prod, Fin.prod_univ_two,
      TauCeti.Probability.gaussianReal_zero_Iic_zero one_ne_zero, ← sq, ← ENNReal.inv_pow,
      show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num, one_div]
  have hv₂ : multivariateGaussian 0 S₂ {x | ∀ i, x i ≤ 0} = 1 / 2 := by
    let μ := multivariateGaussian 0 S₂
    have hint_diff : ∫ x : EuclideanSpace ℝ (Fin 2), (x 0 - x 1) ^ 2 ∂μ = 0 := by
      have hcov00 := covariance_eval_multivariateGaussian (μ := 0) hS₂_psd 0 0
      have hcov01 := covariance_eval_multivariateGaussian (μ := 0) hS₂_psd 0 1
      have hcov10 := covariance_eval_multivariateGaussian (μ := 0) hS₂_psd 1 0
      have hcov11 := covariance_eval_multivariateGaussian (μ := 0) hS₂_psd 1 1
      have hmem (i : Fin 2) : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) 2 μ :=
        IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 (by simp)
      have hmean_sub : ∫ x : EuclideanSpace ℝ (Fin 2), (x 0 - x 1) ∂μ = 0 := by
        rw [integral_sub ((hmem 0).integrable one_le_two) ((hmem 1).integrable one_le_two)]
        simp [μ]
      have hsub_fn : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - x 1) =
          (fun x ↦ x 0) - (fun x ↦ x 1) := rfl
      have hae_sub : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - x 1) μ :=
        (hmem 0).aemeasurable.sub (hmem 1).aemeasurable
      have hvar_sub : Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - x 1; μ] = 0 := by
        rw [← covariance_self hae_sub]
        change cov[fun x ↦ x 0 - x 1, (fun x ↦ x 0) - fun x ↦ x 1; μ] = 0
        rw [covariance_fun_sub_left (hmem 0) (hmem 1) ((hmem 0).sub (hmem 1))]
        change cov[fun x ↦ x 0, fun x ↦ x 0 - x 1; μ] -
          cov[fun x ↦ x 1, fun x ↦ x 0 - x 1; μ] = 0
        rw [covariance_fun_sub_right (hmem 0) (hmem 0) (hmem 1),
          covariance_fun_sub_right (hmem 1) (hmem 0) (hmem 1),
          hcov00, hcov01, hcov10, hcov11]
        simp [S₂]
      rw [hsub_fn, variance_eq_sub ((hmem 0).sub (hmem 1))] at hvar_sub
      change (∫ x, (x 0 - x 1) ^ 2 ∂μ) - (∫ x, (x 0 - x 1) ∂μ) ^ 2 = 0 at hvar_sub
      rw [hmean_sub, zero_pow two_ne_zero, sub_zero] at hvar_sub
      exact hvar_sub
    have hae_sq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - x 1) ^ 2) =ᵐ[μ] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg _) ?_).mp hint_diff
      have hmem (i : Fin 2) : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) 2 μ :=
        IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 (by simp)
      exact ((hmem 0).sub (hmem 1)).integrable_sq
    have hae_eq : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂μ, x 0 = x 1 := by
      filter_upwards [hae_sq] with x hx
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    have hset_eq : μ {x | ∀ i, x i ≤ 0} = μ {x | x 0 ≤ 0} := by
      refine le_antisymm (measure_mono fun x hx ↦ hx 0) ?_
      refine measure_mono_ae (hae_eq.mono fun x hx hx0 i ↦ ?_)
      have hx0' : x 0 ≤ 0 := hx0
      fin_cases i
      · exact hx0'
      · simpa [← hx] using hx0'
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS₂_psd (i := 0)
    have hmp_apply : μ {x | x 0 ≤ 0} =
        gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) 0) (S₂ 0 0).toNNReal (Set.Iic 0) := by
      rw [← hmp.map_eq, Measure.map_apply hmp.measurable measurableSet_Iic]
      rfl
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have hS00 : (S₂ 0 0).toNNReal = 1 := by simp [S₂]
    rw [hset_eq, hmp_apply, h0, hS00, TauCeti.Probability.gaussianReal_zero_Iic_zero one_ne_zero,
      one_div]
  refine ⟨hS₁, hS₂, hle, hv₁, hv₂, ?_⟩
  rw [hv₁, hv₂]
  norm_num

/-- **Sharpness witness for the equal-diagonal assumption**: for `S₁ = 1` and
`S₂ = Matrix.of (fun i j ↦ if i = j then 16 else 1)` (which is positive definite and satisfies
`S₁ i j < S₂ i j` for every pair `(i, j)`), at `t = fun _ ↦ 2` the inequality reverses:
`multivariateGaussian 0 S₂ {x | ∀ i, x i ≤ 2} < 3 / 4 < 81 / 100` while
`81 / 100 < multivariateGaussian 0 S₁ {x | ∀ i, x i ≤ 2}`. -/
private theorem slepian_not_equal_diag_witness :
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 16 else 1
    S₁.PosDef ∧ S₂.PosDef ∧ (∀ i j, S₁ i j < S₂ i j) ∧
      multivariateGaussian 0 S₂ {x | ∀ i, x i ≤ 2} < (3 / 4 : ℝ≥0∞) ∧
      (81 / 100 : ℝ≥0∞) < multivariateGaussian 0 S₁ {x | ∀ i, x i ≤ 2} ∧
      multivariateGaussian 0 S₂ {x | ∀ i, x i ≤ 2} <
        multivariateGaussian 0 S₁ {x | ∀ i, x i ≤ 2} := by
  intro S₁ S₂
  have hS₁_pd : S₁.PosDef := Matrix.PosDef.one
  have hS₂_pd : S₂.PosDef := by
    have hherm : S₂.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S₂]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (S₂ *ᵥ x) = 15 * (x 0 ^ 2 + x 1 ^ 2) + (x 0 + x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, Fin.isValue, S₂,
        Matrix.of_apply]
      norm_num
      ring
    rw [hquad]
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
    linarith [sq_nonneg (x 0 + x 1)]
  have hlt : ∀ i j, S₁ i j < S₂ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [S₁, S₂]
  have hsqrt2pi : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_three]
  have hinv_sqrt : (Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) hsqrt2pi
  have hexp2 : (5 : ℝ) < Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
    norm_num [Nat.factorial] at hsum; linarith
  have hcdf_two : (9 / 10 : ℝ) < cdf (gaussianReal 0 1) 2 := by
    have htail_eq :
        1 - cdf (gaussianReal 0 1) 2 = ∫ t in Set.Ioi (2 : ℝ), gaussianPDFReal 0 1 t := by
      rw [← TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      convert (TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero 2).symm
        using 2
      simp
    have hdom : ∫ t in Set.Ioi (2 : ℝ), gaussianPDFReal 0 1 t ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) := by
      calc ∫ t in Set.Ioi (2 : ℝ), gaussianPDFReal 0 1 t
          ≤ ∫ t in Set.Ioi (2 : ℝ), (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t) := by
            refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
              ((integrableOn_exp_neg_Ioi 2).const_mul _) measurableSet_Ioi fun t (ht : 2 < t) ↦ ?_
            rw [TauCeti.Probability.gaussianPDFReal_zero_one]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) := by
            rw [integral_const_mul, integral_exp_neg_Ioi 2]
    have hexp_neg2 : Real.exp (-2 : ℝ) < 1 / 5 := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) hexp2
    have hbound : 1 - cdf (gaussianReal 0 1) 2 < 1 / 10 := by
      have hm := mul_lt_mul'' hinv_sqrt hexp_neg2 (by positivity) (Real.exp_pos _).le
      linarith
    linarith
  have h81 : (81 / 100 : ℝ≥0∞) = ENNReal.ofReal (81 / 100) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h34 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hlow₁ : (81 / 100 : ℝ≥0∞) < multivariateGaussian 0 S₁ {x | ∀ i, x i ≤ 2} := by
    rw [multivariateGaussian_one_forall_le_eq_prod, Fin.prod_univ_two]
    have hIic2 : gaussianReal 0 1 (Set.Iic (2 : ℝ)) =
        ENNReal.ofReal (cdf (gaussianReal 0 1) 2) := by
      rw [cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hIic2, ← ENNReal.ofReal_mul (cdf_nonneg _ _), h81]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)
  have hcdf_half : cdf (gaussianReal 0 1) (1 / 2) < 3 / 4 := by
    have hdiff : cdf (gaussianReal 0 1) (1 / 2) - cdf (gaussianReal 0 1) 0 =
        ∫ t in (0 : ℝ)..(1 / 2), gaussianPDFReal 0 1 t := by
      rw [TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) 0 (1 / 2),
        TauCeti.Probability.cdf_gaussianReal_zero_one,
        TauCeti.Probability.cdf_gaussianReal_zero_one]
      simp only [zero_div, TauCeti.Real.erf_zero, NNReal.coe_one, mul_one, sub_zero]
      ring
    have hint_le : ∫ t in (0 : ℝ)..(1 / 2), gaussianPDFReal 0 1 t ≤
        (1 / 2 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      have hle_pt : ∀ t : ℝ, gaussianPDFReal 0 1 t ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun t ↦ by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
      have hpdf_cont : Continuous (gaussianPDFReal 0 1) :=
        continuous_iff_continuousAt.mpr fun t ↦
          (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t).continuousAt
      have hi := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (hpdf_cont.intervalIntegrable _ _)
        (intervalIntegrable_const (μ := volume)) (fun t _ ↦ hle_pt t)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
      exact hi
    have h0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
    linarith
  have hup₂ : multivariateGaussian 0 S₂ {x | ∀ i, x i ≤ 2} < (3 / 4 : ℝ≥0∞) := by
    have hle_marg : multivariateGaussian 0 S₂ {x | ∀ i, x i ≤ 2} ≤
        multivariateGaussian 0 S₂ {x | x 0 ≤ 2} :=
      measure_mono fun x hx ↦ hx 0
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS₂_pd.posSemidef (i := 0)
    have hmarg : multivariateGaussian 0 S₂ {x | x 0 ≤ 2} =
        gaussianReal 0 16 (Set.Iic 2) := by
      have hmp_apply : multivariateGaussian 0 S₂ {x | x 0 ≤ 2} =
          gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) 0) (S₂ 0 0).toNNReal (Set.Iic 2) := by
        rw [← hmp.map_eq, Measure.map_apply hmp.measurable measurableSet_Iic]
        rfl
      have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
      have hS00 : (S₂ 0 0).toNNReal = 16 := by simp [S₂]
      rw [hmp_apply, h0, hS00]
    have hIic_16 : gaussianReal 0 16 (Set.Iic (2 : ℝ)) =
        ENNReal.ofReal (cdf (gaussianReal 0 1) (1 / 2)) := by
      have hc : cdf (gaussianReal 0 (16 : ℝ≥0)) 2 = cdf (gaussianReal 0 1) (1 / 2) := by
        rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 (by norm_num : (16 : ℝ≥0) ≠ 0) 2]
        congr 1
        rw [NNReal.coe_ofNat, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      rw [← hc, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hlt_34 : ENNReal.ofReal (cdf (gaussianReal 0 1) (1 / 2)) < (3 / 4 : ℝ≥0∞) := by
      rw [h34]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hcdf_half
    exact (hle_marg.trans_eq (hmarg.trans hIic_16)).trans_lt hlt_34
  refine ⟨hS₁_pd, hS₂_pd, hlt, hup₂, hlow₁, ?_⟩
  have h34_lt_81 : (3 / 4 : ℝ≥0∞) < 81 / 100 := by
    rw [h34, h81]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact hup₂.trans (h34_lt_81.trans hlow₁)

end Witnesses

end ProbabilityTheory
