module

public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraInterpolation
public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleCascade

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Comparison for Finite Log-Sum-Exp Functions

Proves the Slepian–Kahane covariance comparison bound: for any two centered finite-dimensional
Gaussian fields `X` and `Y` on `S` with covariance discrepancy bounded by `Δ`,
`|E[log ∑_s exp(b s + X s)] - E[log ∑_s exp(b s + Y s)]| ≤ Δ`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology Matrix MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

section GaussianComparison

private lemma hasGaussianLaw_matMul_pi {S : Type*} [Fintype S] (A : Matrix S S ℝ) :
    HasGaussianLaw (fun g : S → ℝ ↦ fun s : S ↦ ∑ k : S, A s k * g k)
      (Measure.pi fun _ : S ↦ gaussianReal 0 1) := by
  classical
  let μ₀ : Measure (S → ℝ) := Measure.pi fun _ : S ↦ gaussianReal 0 1
  have hind : iIndepFun (fun (k : S) (g : S → ℝ) ↦ g k) μ₀ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcoord (k : S) : HasGaussianLaw (fun g : S → ℝ ↦ g k) μ₀ := by
    refine ⟨(measurable_pi_apply k).aemeasurable, ?_⟩
    have hmp : μ₀.map (Function.eval k) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : S ↦ gaussianReal 0 1) k).map_eq
    change IsGaussian (μ₀.map (Function.eval k))
    rw [hmp]
    infer_instance
  have hg : HasGaussianLaw (fun g : S → ℝ ↦ g) μ₀ := hind.hasGaussianLaw hcoord
  let L : (S → ℝ) →L[ℝ] (S → ℝ) :=
    { toFun g s := ∑ k : S, A s k * g k
      map_add' g₁ g₂ := by ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' c g := by ext s; simp [Finset.mul_sum, mul_left_comm]
      cont := continuous_pi fun s ↦ continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul (continuous_apply k) }
  exact hg.map_fun L

private lemma integral_matMul_pi {S : Type*} [Fintype S] (A : Matrix S S ℝ) (s : S) :
    ∫ g : S → ℝ, (∑ k : S, A s k * g k)
      ∂(Measure.pi fun _ : S ↦ gaussianReal 0 1) = 0 := by
  classical
  let μ₀ : Measure (S → ℝ) := Measure.pi fun _ : S ↦ gaussianReal 0 1
  have hint (k : S) : Integrable (fun g : S → ℝ ↦ A s k * g k) μ₀ := by
    have hmp := measurePreserving_eval (fun _ : S ↦ gaussianReal 0 1) k
    exact (hmp.integrable_comp_of_integrable
      (memLp_id_gaussianReal' 2 (by simp) |>.integrable one_le_two)).const_mul (A s k)
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_const_mul]
  have hmp := measurePreserving_eval (fun _ : S ↦ gaussianReal 0 1) k
  have hev : (∫ g : S → ℝ, g k ∂μ₀) = ∫ x : ℝ, x ∂gaussianReal 0 1 := by
    have him := integral_map (μ := μ₀) (φ := Function.eval k) (f := fun x : ℝ ↦ x)
      (measurable_pi_apply k).aemeasurable continuous_id.aestronglyMeasurable
    calc (∫ g : S → ℝ, g k ∂μ₀)
        = ∫ x : ℝ, x ∂(μ₀.map (Function.eval k)) := him.symm
      _ = ∫ x : ℝ, x ∂gaussianReal 0 1 := by rw [hmp.map_eq]
  rw [hev, integral_id_gaussianReal, mul_zero]

private lemma cov_matMul_pi {S : Type*} [Fintype S]
    {A C : Matrix S S ℝ} (hAsa : IsSelfAdjoint A) (hAA : A * A = C) (s t : S) :
    cov[fun g : S → ℝ ↦ ∑ k : S, A s k * g k, fun g : S → ℝ ↦ ∑ k : S, A t k * g k;
      Measure.pi fun _ : S ↦ gaussianReal 0 1] = C s t := by
  classical
  let μ₀ : Measure (S → ℝ) := Measure.pi fun _ : S ↦ gaussianReal 0 1
  let A₀ : S → S → ℝ := fun u v ↦ A u v
  have hmem0 (k : S) : MemLp (fun g : S → ℝ ↦ g k) 2 μ₀ :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : S ↦ gaussianReal 0 1) k)
  have hind : iIndepFun (fun (k : S) (g : S → ℝ) ↦ g k) μ₀ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcov0 (k l : S) : cov[fun g : S → ℝ ↦ g k, fun g : S → ℝ ↦ g l; μ₀] =
      if k = l then 1 else 0 := by
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, covariance_self (hmem0 k).aemeasurable]
      have hmp := measurePreserving_eval (fun _ : S ↦ gaussianReal 0 1) k
      have hv : Var[id; μ₀.map (Function.eval k)] = Var[fun g : S → ℝ ↦ g k; μ₀] :=
        variance_map aemeasurable_id hmp.measurable.aemeasurable
      rw [← hv, hmp.map_eq, variance_id_gaussianReal, NNReal.coe_one]
    · simp only [hkl, ↓reduceIte]
      exact (hind.indepFun hkl).covariance_eq_zero (hmem0 k) (hmem0 l)
  change cov[fun g : S → ℝ ↦ ∑ k : S, A₀ s k * g k,
      fun g : S → ℝ ↦ ∑ k : S, A₀ t k * g k; μ₀] = C s t
  rw [covariance_fun_sum_left (fun k ↦ (hmem0 k).const_mul (A₀ s k))
    (memLp_finsetSum _ fun l _ ↦ (hmem0 l).const_mul (A₀ t l))]
  have hsum :
      (∑ k : S, cov[fun g ↦ A₀ s k * g k, fun g ↦ ∑ l : S, A₀ t l * g l; μ₀]) =
      ∑ k : S, A₀ s k * A₀ k t := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covariance_fun_sum_right (fun l ↦ (hmem0 l).const_mul (A₀ t l))
      ((hmem0 k).const_mul (A₀ s k))]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov0 k]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk])
      (fun hm ↦ absurd (Finset.mem_univ k) hm)]
    simp only [↓reduceIte]
    have hsymm : A₀ t k = A₀ k t :=
      (congr_fun (congr_fun hAsa.star_eq t) k).symm
    rw [hsymm]; ring
  rw [hsum, ← Matrix.mul_apply, hAA]

private lemma integrable_abs_matMul_pi {S : Type*} [Fintype S] (A : Matrix S S ℝ) (s : S) :
    Integrable (fun g : S → ℝ ↦ |∑ k : S, A s k * g k|)
      (Measure.pi fun _ : S ↦ gaussianReal 0 1) := by
  classical
  let μ₀ : Measure (S → ℝ) := Measure.pi fun _ : S ↦ gaussianReal 0 1
  have hint (k : S) : Integrable (fun g : S → ℝ ↦ |A s k| * |g k|) μ₀ := by
    have hmp := measurePreserving_eval (fun _ : S ↦ gaussianReal 0 1) k
    exact (hmp.integrable_comp_of_integrable
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1)).const_mul |A s k|
  refine (integrable_finsetSum Finset.univ fun k _ ↦ hint k).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun k _ ↦ abs_mul _ _

private lemma ibp_coord_softmax_pi {S : Type*} [Fintype S] [Nonempty S]
    (c : S → ℝ) (A : S → S → ℝ) (s k : S) :
    ∫ g : S → ℝ, g k * (Real.exp (c s + ∑ j : S, A s j * g j) /
        ∑ τ : S, Real.exp (c τ + ∑ j : S, A τ j * g j))
      ∂(Measure.pi fun _ : S ↦ gaussianReal 0 1) =
      ∫ g : S → ℝ,
        (Real.exp (c s + ∑ j : S, A s j * g j) /
            ∑ τ : S, Real.exp (c τ + ∑ j : S, A τ j * g j)) *
          (A s k - ∑ τ : S,
            (Real.exp (c τ + ∑ j : S, A τ j * g j) /
              ∑ υ : S, Real.exp (c υ + ∑ j : S, A υ j * g j)) * A τ k)
        ∂(Measure.pi fun _ : S ↦ gaussianReal 0 1) := by
  classical
  let μ₀ : Measure (S → ℝ) := Measure.pi fun _ : S ↦ gaussianReal 0 1
  let w (g : S → ℝ) (τ : S) : ℝ :=
    Real.exp (c τ + ∑ j : S, A τ j * g j) /
      ∑ υ : S, Real.exp (c υ + ∑ j : S, A υ j * g j)
  have hw_nn (g : S → ℝ) (τ : S) : 0 ≤ w g τ :=
    div_nonneg (Real.exp_pos _).le
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).le
  have hw_le (g : S → ℝ) (τ : S) : w g τ ≤ 1 :=
    div_le_one_of_le₀ (Finset.single_le_sum
      (f := fun υ ↦ Real.exp (c υ + ∑ j : S, A υ j * g j))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ τ))
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).le
  have hw_cont (τ : S) : Continuous (fun g : S → ℝ ↦ w g τ) :=
    Continuous.div
      (Real.continuous_exp.comp (continuous_const.add
        (continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul (continuous_apply j))))
      (continuous_finsetSum Finset.univ fun υ _ ↦
        Real.continuous_exp.comp (continuous_const.add
          (continuous_finsetSum Finset.univ fun j _ ↦
            continuous_const.mul (continuous_apply j))))
      (fun g ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
  have hw_upd_cont (g : S → ℝ) (τ : S) :
      Continuous (fun y : ℝ ↦ w (Function.update g k y) τ) := by
    refine (hw_cont τ).comp (continuous_pi fun j ↦ ?_)
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
      exact continuous_id
    · simpa [hj] using continuous_const
  have hLHS_int : Integrable (fun g : S → ℝ ↦ g k * w g s) μ₀ := by
    have hgk : Integrable (fun g : S → ℝ ↦ |g k|) μ₀ :=
      (measurePreserving_eval (fun _ : S ↦ gaussianReal 0 1) k).integrable_comp_of_integrable
        (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    refine hgk.mono'
      ((continuous_apply k).mul (hw_cont s)).aestronglyMeasurable
      (.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn g s)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hw_le g s)
  let hM : ℝ := |A s k| + ∑ τ : S, |A τ k|
  have hRHS_bnd (g : S → ℝ) :
      |w g s * (A s k - ∑ τ : S, w g τ * A τ k)| ≤ hM := by
    rw [abs_mul, abs_of_nonneg (hw_nn g s)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hw_le g s)).trans ?_
    refine (abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (hw_nn g τ)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw_le g τ)
  have hslice_deriv (g : S → ℝ) (x : ℝ) :
      HasDerivAt (fun y : ℝ ↦ w (Function.update g k y) s)
        (w (Function.update g k x) s *
          (A s k - ∑ τ : S, w (Function.update g k x) τ * A τ k)) x := by
    have hupd (τ : S) (y : ℝ) :
        c τ + ∑ j : S, A τ j * Function.update g k y j =
          (c τ + ∑ j ∈ Finset.univ.erase k, A τ j * g j) + A τ k * y := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      have hc : ∑ j ∈ Finset.univ.erase k, A τ j * Function.update g k y j =
          ∑ j ∈ Finset.univ.erase k, A τ j * g j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hc]; ring
    have heq : (fun y : ℝ ↦ w (Function.update g k y) s) =
        fun y ↦ Finset.univ.softmax (fun τ ↦
          (c τ + ∑ j ∈ Finset.univ.erase k, A τ j * g j) + A τ k * y) s := by
      ext y
      simp only [w, Finset.softmax_apply, hupd]
    rw [heq]
    have hf (τ : S) : HasDerivAt (fun y : ℝ ↦
        (c τ + ∑ j ∈ Finset.univ.erase k, A τ j * g j) + A τ k * y) (A τ k) x := by
      simpa using ((hasDerivAt_id x).const_mul (A τ k)).const_add
        (c τ + ∑ j ∈ Finset.univ.erase k, A τ j * g j)
    have hd := hasDerivAt_softmax_comp (S := (Finset.univ : Finset S)) (Finset.mem_univ s)
      (fun τ _ ↦ hf τ)
    refine hd.congr_deriv ?_
    simp only [Finset.softmax_apply, ← hupd]
    rfl
  have h1d (g : S → ℝ) :
      ∫ y : ℝ, y * w (Function.update g k y) s ∂gaussianReal 0 1 =
        ∫ y : ℝ, w (Function.update g k y) s *
          (A s k - ∑ τ : S, w (Function.update g k y) τ * A τ k) ∂gaussianReal 0 1 := by
    have hdiff : Differentiable ℝ (fun y : ℝ ↦ w (Function.update g k y) s) :=
      fun y ↦ (hslice_deriv g y).differentiableAt
    have hderiv_eq : deriv (fun y : ℝ ↦ w (Function.update g k y) s) =
        fun y ↦ w (Function.update g k y) s *
          (A s k - ∑ τ : S, w (Function.update g k y) τ * A τ k) := by
      ext y; exact (hslice_deriv g y).deriv
    have hyw : Integrable (fun y : ℝ ↦ y * w (Function.update g k y) s) (gaussianReal 0 1) := by
      refine (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
        (continuous_id.mul (hw_upd_cont g s)).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn _ s)]
      exact mul_le_of_le_one_right (abs_nonneg _) (hw_le _ s)
    have hdw :
        Integrable (deriv (fun y : ℝ ↦ w (Function.update g k y) s)) (gaussianReal 0 1) := by
      rw [hderiv_eq]
      refine Integrable.of_bound
        ((hw_upd_cont g s).mul (continuous_const.sub
          (continuous_finsetSum Finset.univ fun τ _ ↦
            (hw_upd_cont g τ).mul continuous_const))).aestronglyMeasurable
        hM (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs]; exact hRHS_bnd _
    rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal _ hdiff hyw hdw,
      hderiv_eq]
  have hRHS_int :
      Integrable (fun g : S → ℝ ↦ w g s * (A s k - ∑ τ : S, w g τ * A τ k)) μ₀ :=
    Integrable.of_bound
      ((hw_cont s).mul (continuous_const.sub
        (continuous_finsetSum Finset.univ fun τ _ ↦
          (hw_cont τ).mul continuous_const))).aestronglyMeasurable
      hM (.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hRHS_bnd g)
  calc ∫ g : S → ℝ, g k * w g s ∂μ₀
      = ∫ g : S → ℝ, ∫ y : ℝ, Function.update g k y k * w (Function.update g k y) s
          ∂gaussianReal 0 1 ∂μ₀ :=
        (TauCeti.integral_integral_update_pi _ k hLHS_int).symm
    _ = ∫ g : S → ℝ, ∫ y : ℝ, w (Function.update g k y) s *
          (A s k - ∑ τ : S, w (Function.update g k y) τ * A τ k)
          ∂gaussianReal 0 1 ∂μ₀ := by
        refine integral_congr_ae (.of_forall fun g ↦ ?_)
        simp only [Function.update_self]; exact h1d g
    _ = ∫ g : S → ℝ, w g s * (A s k - ∑ τ : S, w g τ * A τ k) ∂μ₀ :=
        TauCeti.integral_integral_update_pi _ k hRHS_int

private lemma integral_logSumExp_eq_matMul_pi {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [Nonempty S] {P : Measure Ω} (b : S → ℝ)
    {X : Ω → S → ℝ} (hX : HasGaussianLaw X P) (hEX : ∀ s, ∫ ω, X ω s ∂P = 0)
    {A : Matrix S S ℝ} (hAsa : IsSelfAdjoint A)
    (hAA : A * A = Matrix.of fun u v ↦ cov[fun ω ↦ X ω u, fun ω ↦ X ω v; P]) :
    ∫ ω, Real.log (∑ s : S, Real.exp (b s + X ω s)) ∂P =
      ∫ g : S → ℝ, Real.log (∑ s : S, Real.exp (b s + ∑ k : S, A s k * g k))
        ∂(Measure.pi fun _ : S ↦ gaussianReal 0 1) := by
  classical
  let μ₀ : Measure (S → ℝ) := Measure.pi fun _ : S ↦ gaussianReal 0 1
  let GX : (S → ℝ) → S → ℝ := fun g s ↦ ∑ k : S, A s k * g k
  have hGX : HasGaussianLaw GX μ₀ := hasGaussianLaw_matMul_pi A
  have hEGX (s : S) : ∫ g, GX g s ∂μ₀ = 0 := integral_matMul_pi A s
  have hmap : P.map X = μ₀.map GX :=
    measure_map_eq_of_hasGaussianLaw_of_cov_eq hX hGX hEX hEGX fun s t ↦ by
      rw [cov_matMul_pi hAsa hAA s t]; rfl
  have hcont : Continuous (fun v : S → ℝ ↦ Real.log (∑ s : S, Real.exp (b s + v s))) :=
    Continuous.log (continuous_finsetSum Finset.univ fun s _ ↦
      Real.continuous_exp.comp (continuous_const.add (continuous_apply s)))
      (fun v ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
  calc ∫ ω, Real.log (∑ s : S, Real.exp (b s + X ω s)) ∂P
      = ∫ v : S → ℝ, Real.log (∑ s : S, Real.exp (b s + v s)) ∂(P.map X) :=
        (integral_map hX.aemeasurable hcont.aestronglyMeasurable).symm
    _ = ∫ v : S → ℝ, Real.log (∑ s : S, Real.exp (b s + v s)) ∂(μ₀.map GX) := by
        rw [hmap]
    _ = ∫ g : S → ℝ, Real.log (∑ s : S, Real.exp (b s + GX g s)) ∂μ₀ :=
        integral_map hGX.aemeasurable hcont.aestronglyMeasurable

/-- **Gaussian covariance comparison bound for log-sum-exp**: if `X` and `Y` are centered
Gaussian fields on a nonempty finite set `S` whose covariances satisfy
`|Cov(X_s, X_t) - Cov(Y_s, Y_t)| ≤ Δ`, then
`|E[log ∑_s exp(b_s + X_s)] - E[log ∑_s exp(b_s + Y_s)]| ≤ Δ`. -/
theorem abs_integral_logSumExp_sub_le {Ω₁ Ω₂ S : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype S] [Nonempty S]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    (b : S → ℝ)
    {X : Ω₁ → S → ℝ} (hX : HasGaussianLaw X P₁) (hEX : ∀ s, ∫ ω, X ω s ∂P₁ = 0)
    {Y : Ω₂ → S → ℝ} (hY : HasGaussianLaw Y P₂) (hEY : ∀ s, ∫ ω, Y ω s ∂P₂ = 0)
    {Δ : ℝ} (hΔ : ∀ s t : S,
      |cov[fun ω ↦ X ω s, fun ω ↦ X ω t; P₁] -
        cov[fun ω ↦ Y ω s, fun ω ↦ Y ω t; P₂]| ≤ Δ) :
    |(∫ ω, Real.log (∑ s : S, Real.exp (b s + X ω s)) ∂P₁) -
      (∫ ω, Real.log (∑ s : S, Real.exp (b s + Y ω s)) ∂P₂)| ≤ Δ := by
  classical
  let CX : Matrix S S ℝ := Matrix.of fun u v ↦ cov[fun ω ↦ X ω u, fun ω ↦ X ω v; P₁]
  let CY : Matrix S S ℝ := Matrix.of fun u v ↦ cov[fun ω ↦ Y ω u, fun ω ↦ Y ω v; P₂]
  have hCX : CX.PosSemidef := by
    have hmem (s : S) : MemLp (fun ω ↦ X ω s) 2 P₁ := (hX.eval s).memLp_two
    have hherm : CX.IsHermitian := by
      ext s t; simp [CX, Matrix.conjTranspose_apply, covariance_comm]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun c ↦ ?_
    have hsum_mem : MemLp (fun ω ↦ ∑ s : S, c s * X ω s) 2 P₁ := by
      simpa only [Finset.sum_apply] using
        memLp_finsetSum Finset.univ fun s _ ↦ (hmem s).const_mul (c s)
    have hdot : star c ⬝ᵥ (CX *ᵥ c) = Var[fun ω ↦ ∑ s : S, c s * X ω s; P₁] := by
      rw [(covariance_self hsum_mem.aemeasurable).symm,
        covariance_fun_sum_left (fun s ↦ (hmem s).const_mul (c s)) hsum_mem]
      change ∑ s : S, c s * (∑ t : S, CX s t * c t) = _
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [covariance_fun_sum_right (fun t ↦ (hmem t).const_mul (c t))
        ((hmem s).const_mul (c s)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]
      change c s * (cov[fun ω ↦ X ω s, fun ω ↦ X ω t; P₁] * c t) = _
      ring
    rw [hdot]; exact variance_nonneg _ P₁
  have hCY : CY.PosSemidef := by
    have hmem (s : S) : MemLp (fun ω ↦ Y ω s) 2 P₂ := (hY.eval s).memLp_two
    have hherm : CY.IsHermitian := by
      ext s t; simp [CY, Matrix.conjTranspose_apply, covariance_comm]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun c ↦ ?_
    have hsum_mem : MemLp (fun ω ↦ ∑ s : S, c s * Y ω s) 2 P₂ := by
      simpa only [Finset.sum_apply] using
        memLp_finsetSum Finset.univ fun s _ ↦ (hmem s).const_mul (c s)
    have hdot : star c ⬝ᵥ (CY *ᵥ c) = Var[fun ω ↦ ∑ s : S, c s * Y ω s; P₂] := by
      rw [(covariance_self hsum_mem.aemeasurable).symm,
        covariance_fun_sum_left (fun s ↦ (hmem s).const_mul (c s)) hsum_mem]
      change ∑ s : S, c s * (∑ t : S, CY s t * c t) = _
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [covariance_fun_sum_right (fun t ↦ (hmem t).const_mul (c t))
        ((hmem s).const_mul (c s)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]
      change c s * (cov[fun ω ↦ Y ω s, fun ω ↦ Y ω t; P₂] * c t) = _
      ring
    rw [hdot]; exact variance_nonneg _ P₂
  let AX := CFC.sqrt CX
  let AY := CFC.sqrt CY
  have hAX_sa : IsSelfAdjoint AX := (CFC.sqrt_nonneg CX).isSelfAdjoint
  have hAY_sa : IsSelfAdjoint AY := (CFC.sqrt_nonneg CY).isSelfAdjoint
  have hAX_sq : AX * AX = CX := CFC.sqrt_mul_sqrt_self CX hCX.nonneg
  have hAY_sq : AY * AY = CY := CFC.sqrt_mul_sqrt_self CY hCY.nonneg
  let A₀ : S → S → ℝ := fun u v ↦ AX u v
  let B₀m : S → S → ℝ := fun u v ↦ AY u v
  let μ₀ : Measure (S → ℝ) := Measure.pi fun _ : S ↦ gaussianReal 0 1
  let μ : Measure ((S → ℝ) × (S → ℝ)) := μ₀.prod μ₀
  let GX (g : S → ℝ) (s : S) : ℝ := ∑ k : S, A₀ s k * g k
  let GY (g' : S → ℝ) (s : S) : ℝ := ∑ k : S, B₀m s k * g' k
  let H (t : ℝ) (p : (S → ℝ) × (S → ℝ)) (s : S) : ℝ :=
    b s + Real.sqrt t * GX p.1 s + Real.sqrt (1 - t) * GY p.2 s
  let w (t : ℝ) (p : (S → ℝ) × (S → ℝ)) (s : S) : ℝ :=
    Real.exp (H t p s) / ∑ τ : S, Real.exp (H t p τ)
  let Φ (t : ℝ) : ℝ := ∫ p, Real.log (∑ s : S, Real.exp (H t p s)) ∂μ
  let Φ' (t : ℝ) : ℝ := (1 / 2 : ℝ) * ∫ p,
    (∑ s : S, w t p s * (CX s s - CY s s) -
      ∑ s : S, ∑ τ : S, w t p s * w t p τ * (CX s τ - CY s τ)) ∂μ
  have hw_nn (t : ℝ) (p : (S → ℝ) × (S → ℝ)) (s : S) : 0 ≤ w t p s :=
    div_nonneg (Real.exp_pos _).le
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).le
  have hw_sum (t : ℝ) (p : (S → ℝ) × (S → ℝ)) : ∑ s : S, w t p s = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  have hw_le (t : ℝ) (p : (S → ℝ) × (S → ℝ)) (s : S) : w t p s ≤ 1 :=
    div_le_one_of_le₀ (Finset.single_le_sum (f := fun τ ↦ Real.exp (H t p τ))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ s))
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).le
  have hcont_H (t : ℝ) (s : S) : Continuous (fun p : (S → ℝ) × (S → ℝ) ↦ H t p s) := by
    refine (continuous_const.add (continuous_const.mul ?_)).add (continuous_const.mul ?_)
    · exact continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul ((continuous_apply k).comp continuous_fst)
    · exact continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul ((continuous_apply k).comp continuous_snd)
  have hcont_w (t : ℝ) (s : S) : Continuous (fun p : (S → ℝ) × (S → ℝ) ↦ w t p s) :=
    Continuous.div (Real.continuous_exp.comp (hcont_H t s))
      (continuous_finsetSum Finset.univ fun τ _ ↦ Real.continuous_exp.comp (hcont_H t τ))
      (fun p ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
  have hcont_t (p : (S → ℝ) × (S → ℝ)) :
      Continuous (fun t : ℝ ↦ Real.log (∑ s : S, Real.exp (H t p s))) := by
    refine Continuous.log (continuous_finsetSum Finset.univ fun s _ ↦
      Real.continuous_exp.comp ?_) (fun t ↦
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
    exact (continuous_const.add (continuous_id.sqrt.mul continuous_const)).add
      (((continuous_const.sub continuous_id).sqrt).mul continuous_const)
  have hcont_p (t : ℝ) :
      Continuous (fun p : (S → ℝ) × (S → ℝ) ↦
        Real.log (∑ s : S, Real.exp (H t p s))) :=
    Continuous.log (continuous_finsetSum Finset.univ fun s _ ↦
      Real.continuous_exp.comp (hcont_H t s)) (fun p ↦
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
  have hlog_bnd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : (S → ℝ) × (S → ℝ)) :
      |Real.log (∑ s : S, Real.exp (H t p s))| ≤
        Real.log (Fintype.card S : ℝ) + ∑ s : S, (|b s| + |GX p.1 s| + |GY p.2 s|) := by
    have hsqrt_t : |Real.sqrt t| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr ht.2
    have hsqrt_1t : |Real.sqrt (1 - t)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (by linarith [ht.1])
    let M : ℝ := ∑ s : S, (|b s| + |GX p.1 s| + |GY p.2 s|)
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun s _ ↦ by positivity
    have hH (s : S) : |H t p s| ≤ M := by
      have hs : |H t p s| ≤ |b s| + |GX p.1 s| + |GY p.2 s| := by
        calc |H t p s|
            ≤ |b s + Real.sqrt t * GX p.1 s| + |Real.sqrt (1 - t) * GY p.2 s| :=
              abs_add_le _ _
          _ ≤ (|b s| + |Real.sqrt t * GX p.1 s|) + |Real.sqrt (1 - t) * GY p.2 s| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ = |b s| + |Real.sqrt t| * |GX p.1 s| + |Real.sqrt (1 - t)| * |GY p.2 s| := by
              rw [abs_mul, abs_mul]
          _ ≤ |b s| + 1 * |GX p.1 s| + 1 * |GY p.2 s| := by gcongr
          _ = |b s| + |GX p.1 s| + |GY p.2 s| := by ring
      exact hs.trans (Finset.single_le_sum (f := fun τ ↦ |b τ| + |GX p.1 τ| + |GY p.2 τ|)
        (fun τ _ ↦ by positivity) (Finset.mem_univ s))
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hlo : Real.exp (-M) ≤ ∑ s : S, Real.exp (H t p s) :=
      (Real.exp_le_exp.mpr (neg_le_of_abs_le (hH s₀))).trans
        (Finset.single_le_sum (f := fun s ↦ Real.exp (H t p s))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ s₀))
    have hhi : ∑ s : S, Real.exp (H t p s) ≤ (Fintype.card S : ℝ) * Real.exp M := by
      calc ∑ s : S, Real.exp (H t p s)
          ≤ ∑ _s : S, Real.exp M := Finset.sum_le_sum fun s _ ↦
            Real.exp_le_exp.mpr ((le_abs_self _).trans (hH s))
        _ = (Fintype.card S : ℝ) * Real.exp M := by simp
    have hlog_lo : -M ≤ Real.log (∑ s : S, Real.exp (H t p s)) := by
      have h1 := Real.log_le_log (Real.exp_pos (-M)) hlo
      rwa [Real.log_exp] at h1
    have hlog_hi : Real.log (∑ s : S, Real.exp (H t p s)) ≤
        Real.log (Fintype.card S : ℝ) + M := by
      have h1 := Real.log_le_log
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty) hhi
      rwa [Real.log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (Real.exp_ne_zero _),
        Real.log_exp] at h1
    have hcard_nn : 0 ≤ Real.log (Fintype.card S : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let dom : (S → ℝ) × (S → ℝ) → ℝ := fun p ↦
    Real.log (Fintype.card S : ℝ) + ∑ s : S, (|b s| + |GX p.1 s| + |GY p.2 s|)
  have hdom_int : Integrable dom μ := by
    refine (integrable_const _).add (integrable_finsetSum Finset.univ fun s _ ↦ ?_)
    exact ((integrable_const |b s|).add ((integrable_abs_matMul_pi AX s).comp_fst μ₀)).add
      ((integrable_abs_matMul_pi AY s).comp_snd μ₀)
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) :=
    continuousOn_of_dominated (fun t _ ↦ (hcont_p t).aestronglyMeasurable)
      (fun t ht ↦ ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hlog_bnd t ht p)
      hdom_int (ae_of_all _ fun p ↦ (hcont_t p).continuousOn)
  have hΦ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := by
    intro t₀ ht₀
    have ht₀_pos : 0 < t₀ := ht₀.1
    have h1t₀_pos : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
    let η : ℝ := min t₀ (1 - t₀) / 2
    have hη_pos : 0 < η := by positivity
    let F' (t : ℝ) (p : (S → ℝ) × (S → ℝ)) : ℝ :=
      ∑ s : S, w t p s *
        ((2 * Real.sqrt t)⁻¹ * GX p.1 s - (2 * Real.sqrt (1 - t))⁻¹ * GY p.2 s)
    let B₀ : (S → ℝ) × (S → ℝ) → ℝ := fun p ↦
      (2 * Real.sqrt (t₀ / 2))⁻¹ * ∑ s : S, |GX p.1 s| +
        (2 * Real.sqrt ((1 - t₀) / 2))⁻¹ * ∑ s : S, |GY p.2 s|
    have hF_meas : ∀ᶠ t in 𝓝 t₀,
        AEStronglyMeasurable (fun p ↦ Real.log (∑ s : S, Real.exp (H t p s))) μ :=
      .of_forall fun t ↦ (hcont_p t).aestronglyMeasurable
    have hF_int : Integrable (fun p ↦ Real.log (∑ s : S, Real.exp (H t₀ p s))) μ :=
      hdom_int.mono' (hcont_p t₀).aestronglyMeasurable (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact hlog_bnd t₀ ⟨ht₀.1.le, ht₀.2.le⟩ p)
    have hF'_meas : AEStronglyMeasurable (F' t₀) μ := by
      have hcont' : Continuous (F' t₀) := by
        refine continuous_finsetSum Finset.univ fun s _ ↦ (hcont_w t₀ s).mul ?_
        exact (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
          continuous_const.mul ((continuous_apply k).comp continuous_fst))).sub
          (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
            continuous_const.mul ((continuous_apply k).comp continuous_snd)))
      exact hcont'.aestronglyMeasurable
    have hB_int : Integrable B₀ μ :=
      ((integrable_finsetSum Finset.univ fun s _ ↦
        (integrable_abs_matMul_pi AX s).comp_fst μ₀).const_mul _).add
      ((integrable_finsetSum Finset.univ fun s _ ↦
        (integrable_abs_matMul_pi AY s).comp_snd μ₀).const_mul _)
    have hη_t : η ≤ t₀ / 2 := by
      dsimp only [η]; linarith [min_le_left t₀ (1 - t₀)]
    have hη_1t : η ≤ (1 - t₀) / 2 := by
      dsimp only [η]; linarith [min_le_right t₀ (1 - t₀)]
    have h_bound : ∀ᵐ p ∂μ, ∀ t ∈ Metric.ball t₀ η, ‖F' t p‖ ≤ B₀ p := by
      refine ae_of_all _ fun p t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have ht_lo : t₀ / 2 < t := by linarith
      have h1t_lo : (1 - t₀) / 2 < 1 - t := by linarith
      have hsq_t : (2 * Real.sqrt t)⁻¹ ≤ (2 * Real.sqrt (t₀ / 2))⁻¹ := by gcongr
      have hsq_1t :
          (2 * Real.sqrt (1 - t))⁻¹ ≤ (2 * Real.sqrt ((1 - t₀) / 2))⁻¹ := by gcongr
      have hinv1 : 0 ≤ (2 * Real.sqrt t)⁻¹ := by positivity
      have hinv2 : 0 ≤ (2 * Real.sqrt (1 - t))⁻¹ := by positivity
      rw [Real.norm_eq_abs]
      calc |F' t p| ≤ ∑ s : S, |w t p s *
              ((2 * Real.sqrt t)⁻¹ * GX p.1 s - (2 * Real.sqrt (1 - t))⁻¹ * GY p.2 s)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : S,
              ((2 * Real.sqrt (t₀ / 2))⁻¹ * |GX p.1 s| +
                (2 * Real.sqrt ((1 - t₀) / 2))⁻¹ * |GY p.2 s|) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hw_nn t p s)]
            refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (hw_le t p s)) ?_
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hinv1, abs_of_nonneg hinv2]
            exact add_le_add
              (mul_le_mul_of_nonneg_right hsq_t (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hsq_1t (abs_nonneg _))
        _ = B₀ p := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h_diff : ∀ᵐ p ∂μ, ∀ t ∈ Metric.ball t₀ η,
        HasDerivAt (fun u ↦ Real.log (∑ s : S, Real.exp (H u p s))) (F' t p) t := by
      refine ae_of_all _ fun p t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have ht_pos : 0 < t := by linarith
      have h1t_pos : 0 < 1 - t := by linarith
      have heq : (fun u ↦ Real.log (∑ s : S, Real.exp (H u p s))) =
          fun u ↦ Finset.univ.logSumExp (fun s ↦ H u p s) := by
        ext u; rw [Finset.logSumExp_def]
      rw [heq]
      have hHs (s : S) : HasDerivAt (fun u ↦ H u p s)
          ((2 * Real.sqrt t)⁻¹ * GX p.1 s - (2 * Real.sqrt (1 - t))⁻¹ * GY p.2 s) t := by
        have h1 : HasDerivAt (fun u ↦ b s + Real.sqrt u * GX p.1 s)
            ((2 * Real.sqrt t)⁻¹ * GX p.1 s) t := by
          have hd : HasDerivAt (fun u : ℝ ↦ Real.sqrt u) (1 / (2 * Real.sqrt t)) t :=
            Real.hasDerivAt_sqrt ht_pos.ne'
          exact ((hd.mul_const (GX p.1 s)).const_add (b s)).congr_deriv (by simp [one_div])
        have h2 : HasDerivAt (fun u ↦ Real.sqrt (1 - u) * GY p.2 s)
            (-((2 * Real.sqrt (1 - t))⁻¹ * GY p.2 s)) t := by
          have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
          have hd : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u))
              (1 / (2 * Real.sqrt (1 - t)) * (-1)) t :=
            (Real.hasDerivAt_sqrt h1t_pos.ne').comp t hd1
          refine (hd.mul_const (GY p.2 s)).congr_deriv ?_
          ring
        refine (h1.fun_add h2).congr_deriv ?_
        ring
      have hd := hasDerivAt_logSumExp_comp Finset.univ_nonempty (fun s _ ↦ hHs s)
      refine hd.congr_deriv ?_
      simp only [Finset.softmax_apply]; rfl
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))
      hF_meas hF_int hF'_meas h_bound hB_int h_diff).2
    refine hderiv.congr_deriv ?_
    have hwGX_int (s : S) :
        Integrable (fun p : (S → ℝ) × (S → ℝ) ↦ w t₀ p s * GX p.1 s) μ := by
      refine ((integrable_abs_matMul_pi AX s).comp_fst μ₀).mono'
        ((hcont_w t₀ s).mul (continuous_finsetSum Finset.univ fun k _ ↦
          continuous_const.mul ((continuous_apply k).comp continuous_fst))).aestronglyMeasurable
        (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn t₀ p s)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw_le t₀ p s)
    have hwGY_int (s : S) :
        Integrable (fun p : (S → ℝ) × (S → ℝ) ↦ w t₀ p s * GY p.2 s) μ := by
      refine ((integrable_abs_matMul_pi AY s).comp_snd μ₀).mono'
        ((hcont_w t₀ s).mul (continuous_finsetSum Finset.univ fun k _ ↦
          continuous_const.mul ((continuous_apply k).comp continuous_snd))).aestronglyMeasurable
        (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn t₀ p s)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw_le t₀ p s)
    have hsplit : ∫ p, F' t₀ p ∂μ =
        (2 * Real.sqrt t₀)⁻¹ * (∑ s : S, ∫ p, w t₀ p s * GX p.1 s ∂μ) -
        (2 * Real.sqrt (1 - t₀))⁻¹ * (∑ s : S, ∫ p, w t₀ p s * GY p.2 s ∂μ) := by
      have hF_eq : (fun p : (S → ℝ) × (S → ℝ) ↦ F' t₀ p) = fun p ↦ ∑ s : S,
          ((2 * Real.sqrt t₀)⁻¹ * (w t₀ p s * GX p.1 s) -
            (2 * Real.sqrt (1 - t₀))⁻¹ * (w t₀ p s * GY p.2 s)) := by
        ext p
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
      have hterm_int (s : S) : Integrable (fun p : (S → ℝ) × (S → ℝ) ↦
          (2 * Real.sqrt t₀)⁻¹ * (w t₀ p s * GX p.1 s) -
            (2 * Real.sqrt (1 - t₀))⁻¹ * (w t₀ p s * GY p.2 s)) μ :=
        ((hwGX_int s).const_mul _).sub ((hwGY_int s).const_mul _)
      rw [hF_eq, integral_finsetSum Finset.univ fun s _ ↦ hterm_int s]
      have hterm (s : S) : (∫ p, ((2 * Real.sqrt t₀)⁻¹ * (w t₀ p s * GX p.1 s) -
          (2 * Real.sqrt (1 - t₀))⁻¹ * (w t₀ p s * GY p.2 s)) ∂μ) =
          (2 * Real.sqrt t₀)⁻¹ * (∫ p, w t₀ p s * GX p.1 s ∂μ) -
            (2 * Real.sqrt (1 - t₀))⁻¹ * (∫ p, w t₀ p s * GY p.2 s ∂μ) := by
        rw [integral_sub ((hwGX_int s).const_mul _) ((hwGY_int s).const_mul _),
          integral_const_mul, integral_const_mul]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hX_ibp (s : S) :
        (2 * Real.sqrt t₀)⁻¹ * ∫ p, w t₀ p s * GX p.1 s ∂μ =
          (1 / 2 : ℝ) *
            ∫ p, w t₀ p s * CX s s - ∑ τ : S, w t₀ p s * w t₀ p τ * CX s τ ∂μ := by
      have hint_prod (k : S) :
          Integrable (fun p : (S → ℝ) × (S → ℝ) ↦ p.1 k * w t₀ p s) μ := by
        have hk : Integrable (fun g : S → ℝ ↦ |g k|) μ₀ :=
          (measurePreserving_eval (fun _ : S ↦ gaussianReal 0 1) k).integrable_comp_of_integrable
            (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
        refine (hk.comp_fst μ₀).mono'
          (((continuous_apply k).comp continuous_fst).mul (hcont_w t₀ s)).aestronglyMeasurable
          (.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn t₀ p s)]
            exact mul_le_of_le_one_right (abs_nonneg _) (hw_le t₀ p s))
      have hterm_ibp (k : S) :
          ∫ p, p.1 k * w t₀ p s ∂μ =
            Real.sqrt t₀ *
              ∫ p, w t₀ p s * (A₀ s k - ∑ τ : S, w t₀ p τ * A₀ τ k) ∂μ := by
        rw [integral_prod_symm _ (hint_prod k)]
        have hslice (g' : S → ℝ) :
            ∫ g : S → ℝ, g k * w t₀ (g, g') s ∂μ₀ =
              Real.sqrt t₀ * ∫ g : S → ℝ, w t₀ (g, g') s *
                (A₀ s k - ∑ τ : S, w t₀ (g, g') τ * A₀ τ k) ∂μ₀ := by
          have hibp := ibp_coord_softmax_pi (fun τ ↦ b τ + Real.sqrt (1 - t₀) * GY g' τ)
            (fun τ j ↦ Real.sqrt t₀ * A₀ τ j) s k
          have hτ (g : S → ℝ) (τ : S) :
              Real.exp (b τ + Real.sqrt (1 - t₀) * GY g' τ +
                ∑ j : S, Real.sqrt t₀ * A₀ τ j * g j) /
                ∑ υ : S, Real.exp (b υ + Real.sqrt (1 - t₀) * GY g' υ +
                  ∑ j : S, Real.sqrt t₀ * A₀ υ j * g j) =
              w t₀ (g, g') τ := by
            simp only [w, H, GX, Finset.mul_sum, mul_assoc, add_assoc]
            ring_nf
          have hLHS :
              (fun g : S → ℝ ↦ g k *
                (Real.exp (b s + Real.sqrt (1 - t₀) * GY g' s +
                  ∑ j : S, Real.sqrt t₀ * A₀ s j * g j) /
                  ∑ τ : S, Real.exp (b τ + Real.sqrt (1 - t₀) * GY g' τ +
                    ∑ j : S, Real.sqrt t₀ * A₀ τ j * g j))) =
                fun g ↦ g k * w t₀ (g, g') s :=
            funext fun g ↦ by rw [hτ g s]
          have hRHS :
              (fun g : S → ℝ ↦
                (Real.exp (b s + Real.sqrt (1 - t₀) * GY g' s +
                    ∑ j : S, Real.sqrt t₀ * A₀ s j * g j) /
                  ∑ τ : S, Real.exp (b τ + Real.sqrt (1 - t₀) * GY g' τ +
                    ∑ j : S, Real.sqrt t₀ * A₀ τ j * g j)) *
                  (Real.sqrt t₀ * A₀ s k - ∑ τ : S,
                    (Real.exp (b τ + Real.sqrt (1 - t₀) * GY g' τ +
                      ∑ j : S, Real.sqrt t₀ * A₀ τ j * g j) /
                    ∑ υ : S, Real.exp (b υ + Real.sqrt (1 - t₀) * GY g' υ +
                      ∑ j : S, Real.sqrt t₀ * A₀ υ j * g j)) *
                      (Real.sqrt t₀ * A₀ τ k))) =
                fun g ↦ Real.sqrt t₀ *
                  (w t₀ (g, g') s * (A₀ s k - ∑ τ : S, w t₀ (g, g') τ * A₀ τ k)) := by
            ext g
            rw [hτ g s]
            have hsum_τ : ∑ τ : S,
                (Real.exp (b τ + Real.sqrt (1 - t₀) * GY g' τ +
                    ∑ j : S, Real.sqrt t₀ * A₀ τ j * g j) /
                  ∑ υ : S, Real.exp (b υ + Real.sqrt (1 - t₀) * GY g' υ +
                    ∑ j : S, Real.sqrt t₀ * A₀ υ j * g j)) * (Real.sqrt t₀ * A₀ τ k) =
                Real.sqrt t₀ * ∑ τ : S, w t₀ (g, g') τ * A₀ τ k := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun τ _ ↦ by rw [hτ g τ]; ring
            rw [hsum_τ]; ring
          change (∫ g : S → ℝ, (fun g ↦ g k * _) g ∂μ₀) =
              ∫ g : S → ℝ, (fun g ↦ _ * _) g ∂μ₀ at hibp
          rw [hLHS, hRHS] at hibp
          rw [hibp, integral_const_mul]
        simp_rw [hslice]
        rw [integral_const_mul]
        congr 1
        let G : (S → ℝ) × (S → ℝ) → ℝ := fun p ↦
          w t₀ p s * (A₀ s k - ∑ τ : S, w t₀ p τ * A₀ τ k)
        have hG_int : Integrable G μ := by
          refine Integrable.of_bound ((hcont_w t₀ s).mul (continuous_const.sub
            (continuous_finsetSum Finset.univ fun τ _ ↦
              (hcont_w t₀ τ).mul continuous_const))).aestronglyMeasurable
            (|A₀ s k| + ∑ τ : S, |A₀ τ k|) (.of_forall fun p ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn t₀ p s)]
          refine (mul_le_of_le_one_left (abs_nonneg _) (hw_le t₀ p s)).trans ?_
          refine (abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
          refine Finset.sum_le_sum fun τ _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hw_nn t₀ p τ)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hw_le t₀ p τ)
        exact (integral_prod_symm G hG_int).symm
      have hwGX_eq : ∫ p, w t₀ p s * GX p.1 s ∂μ =
          ∑ k : S, A₀ s k * ∫ p, p.1 k * w t₀ p s ∂μ := by
        have hsum : (fun p : (S → ℝ) × (S → ℝ) ↦ w t₀ p s * GX p.1 s) =
            fun p ↦ ∑ k : S, A₀ s k * (p.1 k * w t₀ p s) := by
          ext p; simp only [GX, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum, integral_finsetSum Finset.univ fun k _ ↦ (hint_prod k).const_mul (A₀ s k)]
        refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      have hint_ibp (k : S) : Integrable (fun p : (S → ℝ) × (S → ℝ) ↦
          A₀ s k * (w t₀ p s * (A₀ s k - ∑ τ : S, w t₀ p τ * A₀ τ k))) μ := by
        refine Integrable.of_bound (continuous_const.mul ((hcont_w t₀ s).mul (continuous_const.sub
          (continuous_finsetSum Finset.univ fun τ _ ↦
            (hcont_w t₀ τ).mul continuous_const)))).aestronglyMeasurable
          (|A₀ s k| * (|A₀ s k| + ∑ τ : S, |A₀ τ k|)) (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw_nn t₀ p s)]
        refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
          (hw_le t₀ p s)).trans ((abs_sub _ _).trans (add_le_add le_rfl
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ by
              rw [abs_mul, abs_of_nonneg (hw_nn t₀ p τ)]
              exact mul_le_of_le_one_left (abs_nonneg _) (hw_le t₀ p τ)))))) (abs_nonneg _)
      have hA_eq (u v : S) : ∑ k : S, A₀ u k * A₀ v k = CX u v := by
        have hsym (k : S) : A₀ v k = A₀ k v :=
          (congr_fun (congr_fun hAX_sa.star_eq v) k).symm
        have hmul : ∑ k : S, A₀ u k * A₀ k v = (AX * AX) u v :=
          (Matrix.mul_apply (M := AX) (N := AX) (i := u) (k := v)).symm
        calc ∑ k : S, A₀ u k * A₀ v k = ∑ k : S, A₀ u k * A₀ k v :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hsym k]
          _ = (AX * AX) u v := hmul
          _ = CX u v := by rw [hAX_sq]
      calc (2 * Real.sqrt t₀)⁻¹ * ∫ p, w t₀ p s * GX p.1 s ∂μ
          = (2 * Real.sqrt t₀)⁻¹ * ∑ k : S, A₀ s k *
              (Real.sqrt t₀ *
                ∫ p, w t₀ p s * (A₀ s k - ∑ τ : S, w t₀ p τ * A₀ τ k) ∂μ) := by
            rw [hwGX_eq]; simp_rw [hterm_ibp]
        _ = ((2 * Real.sqrt t₀)⁻¹ * Real.sqrt t₀) *
              ∑ k : S, ∫ p, A₀ s k *
                (w t₀ p s * (A₀ s k - ∑ τ : S, w t₀ p τ * A₀ τ k)) ∂μ := by
            have hpull : ∑ k : S, A₀ s k *
                (Real.sqrt t₀ *
                  ∫ p, w t₀ p s * (A₀ s k - ∑ τ : S, w t₀ p τ * A₀ τ k) ∂μ) =
                Real.sqrt t₀ * ∑ k : S, ∫ p, A₀ s k *
                  (w t₀ p s * (A₀ s k - ∑ τ : S, w t₀ p τ * A₀ τ k)) ∂μ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring
            rw [hpull, ← mul_assoc]
        _ = (1 / 2 : ℝ) * ∫ p, ∑ k : S,
              A₀ s k * (w t₀ p s * (A₀ s k - ∑ τ : S, w t₀ p τ * A₀ τ k)) ∂μ := by
            have hcancel : (2 * Real.sqrt t₀)⁻¹ * Real.sqrt t₀ = 1 / 2 := by
              have hsq : Real.sqrt t₀ ≠ 0 := (Real.sqrt_pos.mpr ht₀_pos).ne'
              field_simp [hsq]
            rw [hcancel, ← integral_finsetSum Finset.univ fun k _ ↦ hint_ibp k]
        _ = (1 / 2 : ℝ) * ∫ p,
              w t₀ p s * CX s s - ∑ τ : S, w t₀ p s * w t₀ p τ * CX s τ ∂μ := by
            congr 1
            refine integral_congr_ae (.of_forall fun p ↦ ?_)
            calc ∑ k : S,
                  A₀ s k * (w t₀ p s * (A₀ s k - ∑ τ : S, w t₀ p τ * A₀ τ k))
                = ∑ k : S, (w t₀ p s * (A₀ s k * A₀ s k) -
                    ∑ τ : S, w t₀ p s * w t₀ p τ * (A₀ s k * A₀ τ k)) :=
                  Finset.sum_congr rfl fun k _ ↦ by
                    rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
                    congr 1
                    · ring
                    · exact Finset.sum_congr rfl fun τ _ ↦ by ring
              _ = w t₀ p s * (∑ k : S, A₀ s k * A₀ s k) -
                    ∑ τ : S, w t₀ p s * w t₀ p τ * (∑ k : S, A₀ s k * A₀ τ k) := by
                  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
                  congr 1
                  exact Finset.sum_congr rfl fun τ _ ↦ by rw [← Finset.mul_sum]
              _ = w t₀ p s * CX s s - ∑ τ : S, w t₀ p s * w t₀ p τ * CX s τ := by
                  rw [hA_eq s s]
                  congr 1
                  refine Finset.sum_congr rfl fun τ _ ↦ by rw [hA_eq s τ]
    have hY_ibp (s : S) :
        (2 * Real.sqrt (1 - t₀))⁻¹ * ∫ p, w t₀ p s * GY p.2 s ∂μ =
          (1 / 2 : ℝ) *
            ∫ p, w t₀ p s * CY s s - ∑ τ : S, w t₀ p s * w t₀ p τ * CY s τ ∂μ := by
      have hint_prod (k : S) :
          Integrable (fun p : (S → ℝ) × (S → ℝ) ↦ p.2 k * w t₀ p s) μ := by
        have hk : Integrable (fun g : S → ℝ ↦ |g k|) μ₀ :=
          (measurePreserving_eval (fun _ : S ↦ gaussianReal 0 1) k).integrable_comp_of_integrable
            (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
        refine (hk.comp_snd μ₀).mono'
          (((continuous_apply k).comp continuous_snd).mul (hcont_w t₀ s)).aestronglyMeasurable
          (.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn t₀ p s)]
            exact mul_le_of_le_one_right (abs_nonneg _) (hw_le t₀ p s))
      have hterm_ibp (k : S) :
          ∫ p, p.2 k * w t₀ p s ∂μ =
            Real.sqrt (1 - t₀) *
              ∫ p, w t₀ p s * (B₀m s k - ∑ τ : S, w t₀ p τ * B₀m τ k) ∂μ := by
        rw [integral_prod _ (hint_prod k)]
        have hslice (g : S → ℝ) :
            ∫ g' : S → ℝ, g' k * w t₀ (g, g') s ∂μ₀ =
              Real.sqrt (1 - t₀) * ∫ g' : S → ℝ, w t₀ (g, g') s *
                (B₀m s k - ∑ τ : S, w t₀ (g, g') τ * B₀m τ k) ∂μ₀ := by
          have hibp := ibp_coord_softmax_pi (fun τ ↦ b τ + Real.sqrt t₀ * GX g τ)
            (fun τ j ↦ Real.sqrt (1 - t₀) * B₀m τ j) s k
          have hτ (g' : S → ℝ) (τ : S) :
              Real.exp (b τ + Real.sqrt t₀ * GX g τ +
                ∑ j : S, Real.sqrt (1 - t₀) * B₀m τ j * g' j) /
                ∑ υ : S, Real.exp (b υ + Real.sqrt t₀ * GX g υ +
                  ∑ j : S, Real.sqrt (1 - t₀) * B₀m υ j * g' j) =
              w t₀ (g, g') τ := by
            simp only [w, H, GY, Finset.mul_sum, mul_assoc]
          have hLHS :
              (fun g' : S → ℝ ↦ g' k *
                (Real.exp (b s + Real.sqrt t₀ * GX g s +
                  ∑ j : S, Real.sqrt (1 - t₀) * B₀m s j * g' j) /
                  ∑ τ : S, Real.exp (b τ + Real.sqrt t₀ * GX g τ +
                    ∑ j : S, Real.sqrt (1 - t₀) * B₀m τ j * g' j))) =
                fun g' ↦ g' k * w t₀ (g, g') s :=
            funext fun g' ↦ by rw [hτ g' s]
          have hRHS :
              (fun g' : S → ℝ ↦
                (Real.exp (b s + Real.sqrt t₀ * GX g s +
                    ∑ j : S, Real.sqrt (1 - t₀) * B₀m s j * g' j) /
                  ∑ τ : S, Real.exp (b τ + Real.sqrt t₀ * GX g τ +
                    ∑ j : S, Real.sqrt (1 - t₀) * B₀m τ j * g' j)) *
                  (Real.sqrt (1 - t₀) * B₀m s k - ∑ τ : S,
                    (Real.exp (b τ + Real.sqrt t₀ * GX g τ +
                      ∑ j : S, Real.sqrt (1 - t₀) * B₀m τ j * g' j) /
                    ∑ υ : S, Real.exp (b υ + Real.sqrt t₀ * GX g υ +
                      ∑ j : S, Real.sqrt (1 - t₀) * B₀m υ j * g' j)) *
                    (Real.sqrt (1 - t₀) * B₀m τ k))) =
                fun g' ↦ Real.sqrt (1 - t₀) * (w t₀ (g, g') s *
                  (B₀m s k - ∑ τ : S, w t₀ (g, g') τ * B₀m τ k)) := by
            ext g'
            rw [hτ g' s]
            have hsum_τ : ∑ τ : S,
                (Real.exp (b τ + Real.sqrt t₀ * GX g τ +
                    ∑ j : S, Real.sqrt (1 - t₀) * B₀m τ j * g' j) /
                  ∑ υ : S, Real.exp (b υ + Real.sqrt t₀ * GX g υ +
                    ∑ j : S, Real.sqrt (1 - t₀) * B₀m υ j * g' j)) *
                  (Real.sqrt (1 - t₀) * B₀m τ k) =
                Real.sqrt (1 - t₀) * ∑ τ : S, w t₀ (g, g') τ * B₀m τ k := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun τ _ ↦ by rw [hτ g' τ]; ring
            rw [hsum_τ]; ring
          change (∫ g' : S → ℝ, (fun g' ↦ g' k * _) g' ∂μ₀) =
              ∫ g' : S → ℝ, (fun g' ↦ _ * _) g' ∂μ₀ at hibp
          rw [hLHS, hRHS] at hibp
          rw [hibp, integral_const_mul]
        simp_rw [hslice]
        rw [integral_const_mul]
        congr 1
        let G : (S → ℝ) × (S → ℝ) → ℝ := fun p ↦
          w t₀ p s * (B₀m s k - ∑ τ : S, w t₀ p τ * B₀m τ k)
        have hG_int : Integrable G μ := by
          refine Integrable.of_bound ((hcont_w t₀ s).mul (continuous_const.sub
            (continuous_finsetSum Finset.univ fun τ _ ↦
              (hcont_w t₀ τ).mul continuous_const))).aestronglyMeasurable
            (|B₀m s k| + ∑ τ : S, |B₀m τ k|) (.of_forall fun p ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn t₀ p s)]
          refine (mul_le_of_le_one_left (abs_nonneg _) (hw_le t₀ p s)).trans ?_
          refine (abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
          refine Finset.sum_le_sum fun τ _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hw_nn t₀ p τ)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hw_le t₀ p τ)
        exact (integral_prod G hG_int).symm
      have hwGY_eq : ∫ p, w t₀ p s * GY p.2 s ∂μ =
          ∑ k : S, B₀m s k * ∫ p, p.2 k * w t₀ p s ∂μ := by
        have hsum : (fun p : (S → ℝ) × (S → ℝ) ↦ w t₀ p s * GY p.2 s) =
            fun p ↦ ∑ k : S, B₀m s k * (p.2 k * w t₀ p s) := by
          ext p; simp only [GY, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum, integral_finsetSum Finset.univ fun k _ ↦ (hint_prod k).const_mul (B₀m s k)]
        refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      have hint_ibp (k : S) : Integrable (fun p : (S → ℝ) × (S → ℝ) ↦
          B₀m s k * (w t₀ p s * (B₀m s k - ∑ τ : S, w t₀ p τ * B₀m τ k))) μ := by
        refine Integrable.of_bound (continuous_const.mul ((hcont_w t₀ s).mul (continuous_const.sub
          (continuous_finsetSum Finset.univ fun τ _ ↦
            (hcont_w t₀ τ).mul continuous_const)))).aestronglyMeasurable
          (|B₀m s k| * (|B₀m s k| + ∑ τ : S, |B₀m τ k|)) (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw_nn t₀ p s)]
        refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
          (hw_le t₀ p s)).trans ((abs_sub _ _).trans (add_le_add le_rfl
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ by
              rw [abs_mul, abs_of_nonneg (hw_nn t₀ p τ)]
              exact mul_le_of_le_one_left (abs_nonneg _) (hw_le t₀ p τ)))))) (abs_nonneg _)
      have hA_eq (u v : S) : ∑ k : S, B₀m u k * B₀m v k = CY u v := by
        have hsym (k : S) : B₀m v k = B₀m k v :=
          (congr_fun (congr_fun hAY_sa.star_eq v) k).symm
        have hmul : ∑ k : S, B₀m u k * B₀m k v = (AY * AY) u v :=
          (Matrix.mul_apply (M := AY) (N := AY) (i := u) (k := v)).symm
        calc ∑ k : S, B₀m u k * B₀m v k = ∑ k : S, B₀m u k * B₀m k v :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hsym k]
          _ = (AY * AY) u v := hmul
          _ = CY u v := by rw [hAY_sq]
      calc (2 * Real.sqrt (1 - t₀))⁻¹ * ∫ p, w t₀ p s * GY p.2 s ∂μ
          = (2 * Real.sqrt (1 - t₀))⁻¹ * ∑ k : S, B₀m s k *
              (Real.sqrt (1 - t₀) *
                ∫ p, w t₀ p s * (B₀m s k - ∑ τ : S, w t₀ p τ * B₀m τ k) ∂μ) := by
            rw [hwGY_eq]; simp_rw [hterm_ibp]
        _ = ((2 * Real.sqrt (1 - t₀))⁻¹ * Real.sqrt (1 - t₀)) *
              ∑ k : S, ∫ p, B₀m s k *
                (w t₀ p s * (B₀m s k - ∑ τ : S, w t₀ p τ * B₀m τ k)) ∂μ := by
            have hpull : ∑ k : S, B₀m s k *
                (Real.sqrt (1 - t₀) *
                  ∫ p, w t₀ p s * (B₀m s k - ∑ τ : S, w t₀ p τ * B₀m τ k) ∂μ) =
                Real.sqrt (1 - t₀) * ∑ k : S, ∫ p, B₀m s k *
                  (w t₀ p s * (B₀m s k - ∑ τ : S, w t₀ p τ * B₀m τ k)) ∂μ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring
            rw [hpull, ← mul_assoc]
        _ = (1 / 2 : ℝ) * ∫ p, ∑ k : S, B₀m s k *
              (w t₀ p s * (B₀m s k - ∑ τ : S, w t₀ p τ * B₀m τ k)) ∂μ := by
            have hcancel : (2 * Real.sqrt (1 - t₀))⁻¹ * Real.sqrt (1 - t₀) = 1 / 2 := by
              have hsq : Real.sqrt (1 - t₀) ≠ 0 := (Real.sqrt_pos.mpr h1t₀_pos).ne'
              field_simp [hsq]
            rw [hcancel, ← integral_finsetSum Finset.univ fun k _ ↦ hint_ibp k]
        _ = (1 / 2 : ℝ) * ∫ p,
              w t₀ p s * CY s s - ∑ τ : S, w t₀ p s * w t₀ p τ * CY s τ ∂μ := by
            congr 1
            refine integral_congr_ae (.of_forall fun p ↦ ?_)
            calc ∑ k : S,
                  B₀m s k * (w t₀ p s * (B₀m s k - ∑ τ : S, w t₀ p τ * B₀m τ k))
                = ∑ k : S, (w t₀ p s * (B₀m s k * B₀m s k) -
                    ∑ τ : S, w t₀ p s * w t₀ p τ * (B₀m s k * B₀m τ k)) :=
                  Finset.sum_congr rfl fun k _ ↦ by
                    rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
                    congr 1
                    · ring
                    · exact Finset.sum_congr rfl fun τ _ ↦ by ring
              _ = w t₀ p s * (∑ k : S, B₀m s k * B₀m s k) -
                    ∑ τ : S, w t₀ p s * w t₀ p τ * (∑ k : S, B₀m s k * B₀m τ k) := by
                  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
                  congr 1
                  exact Finset.sum_congr rfl fun τ _ ↦ by rw [← Finset.mul_sum]
              _ = w t₀ p s * CY s s - ∑ τ : S, w t₀ p s * w t₀ p τ * CY s τ := by
                  rw [hA_eq s s]
                  congr 1
                  refine Finset.sum_congr rfl fun τ _ ↦ by rw [hA_eq s τ]
    have hX_sum : (2 * Real.sqrt t₀)⁻¹ * ∑ s : S, ∫ p, w t₀ p s * GX p.1 s ∂μ =
        (1 / 2 : ℝ) * ∑ s : S,
          ∫ p, w t₀ p s * CX s s - ∑ τ : S, w t₀ p s * w t₀ p τ * CX s τ ∂μ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ hX_ibp s
    have hY_sum : (2 * Real.sqrt (1 - t₀))⁻¹ * ∑ s : S, ∫ p, w t₀ p s * GY p.2 s ∂μ =
        (1 / 2 : ℝ) * ∑ s : S,
          ∫ p, w t₀ p s * CY s s - ∑ τ : S, w t₀ p s * w t₀ p τ * CY s τ ∂μ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ hY_ibp s
    have hint_CX (s : S) : Integrable (fun p : (S → ℝ) × (S → ℝ) ↦
        w t₀ p s * CX s s - ∑ τ : S, w t₀ p s * w t₀ p τ * CX s τ) μ := by
      refine Integrable.of_bound (((hcont_w t₀ s).mul continuous_const).sub
        (continuous_finsetSum Finset.univ fun τ _ ↦
          ((hcont_w t₀ s).mul (hcont_w t₀ τ)).mul continuous_const)).aestronglyMeasurable
        (|CX s s| + ∑ τ : S, |CX s τ|) (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun τ _ ↦ ?_)))
      · rw [abs_mul, abs_of_nonneg (hw_nn t₀ p s)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hw_le t₀ p s)
      · rw [abs_mul, abs_mul, abs_of_nonneg (hw_nn t₀ p s), abs_of_nonneg (hw_nn t₀ p τ)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          ((mul_le_of_le_one_left (hw_nn t₀ p τ) (hw_le t₀ p s)).trans (hw_le t₀ p τ))
    have hint_CY (s : S) : Integrable (fun p : (S → ℝ) × (S → ℝ) ↦
        w t₀ p s * CY s s - ∑ τ : S, w t₀ p s * w t₀ p τ * CY s τ) μ := by
      refine Integrable.of_bound (((hcont_w t₀ s).mul continuous_const).sub
        (continuous_finsetSum Finset.univ fun τ _ ↦
          ((hcont_w t₀ s).mul (hcont_w t₀ τ)).mul continuous_const)).aestronglyMeasurable
        (|CY s s| + ∑ τ : S, |CY s τ|) (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun τ _ ↦ ?_)))
      · rw [abs_mul, abs_of_nonneg (hw_nn t₀ p s)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hw_le t₀ p s)
      · rw [abs_mul, abs_mul, abs_of_nonneg (hw_nn t₀ p s), abs_of_nonneg (hw_nn t₀ p τ)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          ((mul_le_of_le_one_left (hw_nn t₀ p τ) (hw_le t₀ p s)).trans (hw_le t₀ p τ))
    rw [hsplit, hX_sum, hY_sum, ← mul_sub]
    dsimp only [Φ']
    congr 1
    rw [← integral_finsetSum Finset.univ fun s _ ↦ hint_CX s,
      ← integral_finsetSum Finset.univ fun s _ ↦ hint_CY s,
      ← integral_sub (integrable_finsetSum Finset.univ fun s _ ↦ hint_CX s)
        (integrable_finsetSum Finset.univ fun s _ ↦ hint_CY s)]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [Finset.sum_sub_distrib, mul_sub]
    ring
  obtain ⟨c, hc, hc_eq⟩ :=
    exists_hasDerivAt_eq_slope Φ Φ' zero_lt_one hΦ_cont hΦ_deriv
  have hdiff_eq : Φ 1 - Φ 0 = Φ' c := by
    rw [hc_eq, sub_zero, div_one]
  have hΦ'_le : |Φ' c| ≤ Δ := by
    dsimp only [Φ']
    have hΔ0 : 0 ≤ Δ :=
      (abs_nonneg _).trans (hΔ (Classical.arbitrary S) (Classical.arbitrary S))
    have hpt (p : (S → ℝ) × (S → ℝ)) :
        |∑ s : S, w c p s * (CX s s - CY s s) -
          ∑ s : S, ∑ τ : S, w c p s * w c p τ * (CX s τ - CY s τ)| ≤ 2 * Δ := by
      have h1 : |∑ s : S, w c p s * (CX s s - CY s s)| ≤ Δ := by
        calc |∑ s : S, w c p s * (CX s s - CY s s)|
            ≤ ∑ s : S, w c p s * |CX s s - CY s s| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              exact Finset.sum_congr rfl fun s _ ↦ by rw [abs_mul, abs_of_nonneg (hw_nn c p s)]
          _ ≤ ∑ s : S, w c p s * Δ := Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_left (hΔ s s) (hw_nn c p s)
          _ = Δ := by rw [← Finset.sum_mul, hw_sum c p, one_mul]
      have h2 : |∑ s : S, ∑ τ : S, w c p s * w c p τ * (CX s τ - CY s τ)| ≤ Δ := by
        calc |∑ s : S, ∑ τ : S, w c p s * w c p τ * (CX s τ - CY s τ)|
            ≤ ∑ s : S, ∑ τ : S, w c p s * w c p τ * |CX s τ - CY s τ| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              exact Finset.sum_congr rfl fun τ _ ↦ by
                rw [abs_mul, abs_of_nonneg (mul_nonneg (hw_nn c p s) (hw_nn c p τ))]
          _ ≤ ∑ s : S, ∑ τ : S, w c p s * w c p τ * Δ :=
              Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun τ _ ↦
                mul_le_mul_of_nonneg_left (hΔ s τ) (mul_nonneg (hw_nn c p s) (hw_nn c p τ))
          _ = Δ := by
              have hsum2 : ∑ s : S, ∑ τ : S, w c p s * w c p τ = 1 := by
                simp_rw [← Finset.mul_sum, hw_sum c p, mul_one, hw_sum c p]
              simp_rw [← Finset.sum_mul]
              rw [hsum2, one_mul]
      exact (abs_sub _ _).trans (by linarith)
    let diffFn : (S → ℝ) × (S → ℝ) → ℝ := fun p ↦
      ∑ s : S, w c p s * (CX s s - CY s s) -
        ∑ s : S, ∑ τ : S, w c p s * w c p τ * (CX s τ - CY s τ)
    have hint_f : Integrable diffFn μ := by
      refine Integrable.of_bound ?_ (2 * Δ) (.of_forall hpt)
      refine ((continuous_finsetSum Finset.univ fun s _ ↦
        (hcont_w c s).mul continuous_const).sub
        (continuous_finsetSum Finset.univ fun s _ ↦ continuous_finsetSum Finset.univ fun τ _ ↦
          ((hcont_w c s).mul (hcont_w c τ)).mul continuous_const)).aestronglyMeasurable
    calc |(1 / 2 : ℝ) * ∫ p, diffFn p ∂μ|
        = (1 / 2 : ℝ) * |∫ p, diffFn p ∂μ| := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * ∫ p, |diffFn p| ∂μ := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm diffFn
      _ ≤ (1 / 2 : ℝ) * ∫ _p, 2 * Δ ∂μ := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono hint_f.abs (integrable_const _) hpt) (by norm_num)
      _ = Δ := by
          rw [integral_const, probReal_univ, one_smul]
          ring
  have hΦ1 : Φ 1 = ∫ ω, Real.log (∑ s : S, Real.exp (b s + X ω s)) ∂P₁ := by
    rw [integral_logSumExp_eq_matMul_pi b hX hEX hAX_sa hAX_sq]
    have h1 : Φ 1 = ∫ p : (S → ℝ) × (S → ℝ),
        Real.log (∑ s : S, Real.exp (b s + GX p.1 s)) ∂μ := by
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      simp [H, GX]
    rw [h1, integral_prod_symm _ (by
      have hi : Integrable (fun g : S → ℝ ↦
          Real.log (∑ s : S, Real.exp (b s + GX g s))) μ₀ := by
        have hdom_g : Integrable (fun g : S → ℝ ↦
            Real.log (Fintype.card S : ℝ) + ∑ s : S, (|b s| + |GX g s| + 0)) μ₀ :=
          (integrable_const _).add (integrable_finsetSum Finset.univ fun s _ ↦
            ((integrable_const _).add (integrable_abs_matMul_pi AX s)).add (integrable_const 0))
        refine hdom_g.mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun g ↦ ?_)
        · refine Continuous.log (continuous_finsetSum Finset.univ fun s _ ↦
            Real.continuous_exp.comp (continuous_const.add (continuous_finsetSum Finset.univ
              fun k _ ↦ continuous_const.mul (continuous_apply k))))
            (fun g ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
        · rw [Real.norm_eq_abs]
          have hb0 := hlog_bnd 1 ⟨zero_le_one, le_rfl⟩ (g, 0)
          simpa [H, GY, GX] using hb0
      exact hi.comp_fst μ₀)]
    simp only [integral_const, probReal_univ, one_smul]
    rfl
  have hΦ0 : Φ 0 = ∫ ω, Real.log (∑ s : S, Real.exp (b s + Y ω s)) ∂P₂ := by
    rw [integral_logSumExp_eq_matMul_pi b hY hEY hAY_sa hAY_sq]
    have h0 : Φ 0 = ∫ p : (S → ℝ) × (S → ℝ),
        Real.log (∑ s : S, Real.exp (b s + GY p.2 s)) ∂μ := by
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      simp [H, GY]
    rw [h0, integral_prod _ (by
      have hi : Integrable (fun g' : S → ℝ ↦
          Real.log (∑ s : S, Real.exp (b s + GY g' s))) μ₀ := by
        have hdom_g : Integrable (fun g' : S → ℝ ↦
            Real.log (Fintype.card S : ℝ) + ∑ s : S, (|b s| + 0 + |GY g' s|)) μ₀ :=
          (integrable_const _).add (integrable_finsetSum Finset.univ fun s _ ↦
            ((integrable_const _).add (integrable_const 0)).add (integrable_abs_matMul_pi AY s))
        refine hdom_g.mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun g' ↦ ?_)
        · refine Continuous.log (continuous_finsetSum Finset.univ fun s _ ↦
            Real.continuous_exp.comp (continuous_const.add (continuous_finsetSum Finset.univ
              fun k _ ↦ continuous_const.mul (continuous_apply k))))
            (fun g' ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
        · rw [Real.norm_eq_abs]
          have hb0 := hlog_bnd 0 ⟨le_rfl, zero_le_one⟩ (0, g')
          simpa [H, GY, GX] using hb0
      exact hi.comp_snd μ₀)]
    simp only [integral_const, probReal_univ, one_smul]
    rfl
  rw [← hΦ1, ← hΦ0, hdiff_eq]
  exact hΦ'_le

end GaussianComparison

end ProbabilityTheory
