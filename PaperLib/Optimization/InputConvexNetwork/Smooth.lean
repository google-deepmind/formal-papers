module

public import PaperLib.Analysis.Approximation.SoftplusNetwork.Activation
public import PaperLib.Optimization.InputConvexNetwork.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Smooth Softplus Regularity, Spectral Curvature Bounds, and Gradient Lipschitzness

This module establishes global $C^\infty$ regularity, global convexity, explicit recursive
spectral-norm Jacobian and Hessian bounds, and global gradient Lipschitz constants for
Softplus-activated fully input convex neural networks (`Optimization.Ficnn`) on
`EuclideanSpace ℝ (Fin nIn)`:

1. **Smoothness and convexity of Softplus FICNNs**: every hidden pre-activation
   `WithLp.toLp 2 (net.preAct Real.softplus x.ofLp l)`, hidden activation
   `WithLp.toLp 2 (net.evalHidden Real.softplus x.ofLp l)`, and scalar output
   `net.evalScalar Real.softplus x.ofLp` is `ContDiff ℝ ∞`, and `net.IsNonnegWeights` implies
   global convexity of the scalar output on `EuclideanSpace ℝ (Fin nIn)`.
2. **Recursive spectral-norm Jacobian and Hessian bounds**: `Ficnn.jacobianBound`,
   `Ficnn.hessianBound`, and `Ficnn.softplusLipschitzBound` defined inductively using the Euclidean
   $\ell^2$ matrix operator norm (`Matrix.Norms.L2Operator`).
3. **Derivative bounds and global gradient Lipschitzness**: uniform operator-norm bounds on the
   first Fréchet derivatives of hidden pre-activations and activations
   (`Ficnn.opNorm_fderiv_preAct_softplus_le`, `Ficnn.opNorm_fderiv_evalHidden_softplus_le`),
   inductive bilinear bounds on the second derivative of hidden layers
   (`Ficnn.norm_sndFDeriv_evalHidden_softplus_le`), scalar output Hessian bound
   (`Ficnn.abs_sndFDeriv_evalScalar_softplus_le`), operator-norm bound on `fderiv ℝ (gradient ...)`
   (`Ficnn.opNorm_fderiv_gradient_evalScalar_softplus_le`), and global `LipschitzWith` regularity of
   the gradient (`Ficnn.lipschitzWith_gradient_evalScalar_softplus`).
4. **Nontrivial witnesses and curvature sharpness**: a concrete two-hidden-layer
   `Ficnn (k := 1) 2 1 (fun _ ↦ 2)` witness with nonnegative nonzero weights, convexity, positive
   `softplusLipschitzBound`, and gradient Lipschitzness; a 1D sharpness witness attaining
   `‖w_Y‖ * H_Y = 1 / 4` at `0` (`deriv (deriv Real.softplus) 0 = 1 / 4`); and a negative-weight
   `Fin 2` witness showing that `IsNonnegWeights` is essential for convexity while gradient
   Lipschitzness persists unconditionally.

## Main declarations

- **Smoothness and convexity**: `Optimization.Ficnn.contDiff_preAct_softplus`,
  `Optimization.Ficnn.contDiff_evalHidden_softplus`,
  `Optimization.Ficnn.contDiff_evalScalar_softplus`,
  `Optimization.Ficnn.convexOn_evalScalar_softplus`.
- **Spectral-norm Jacobian and Hessian bounds**: `Optimization.Ficnn.jacobianBound`,
  `Optimization.Ficnn.jacobianBound_def`, `Optimization.Ficnn.jacobianBound_zero`,
  `Optimization.Ficnn.jacobianBound_succ`, `Optimization.Ficnn.jacobianBound_nonneg`,
  `Optimization.Ficnn.hessianBound`, `Optimization.Ficnn.hessianBound_def`,
  `Optimization.Ficnn.hessianBound_zero`, `Optimization.Ficnn.hessianBound_succ`,
  `Optimization.Ficnn.hessianBound_nonneg`, `Optimization.Ficnn.softplusLipschitzBound`,
  `Optimization.Ficnn.softplusLipschitzBound_def`,
  `Optimization.Ficnn.softplusLipschitzBound_nonneg`.
- **Derivative bounds and gradient Lipschitzness**:
  `Optimization.Ficnn.opNorm_fderiv_preAct_softplus_le`,
  `Optimization.Ficnn.opNorm_fderiv_evalHidden_softplus_le`,
  `Optimization.Ficnn.norm_sndFDeriv_evalHidden_softplus_le`,
  `Optimization.Ficnn.abs_sndFDeriv_evalScalar_softplus_le`,
  `Optimization.Ficnn.opNorm_fderiv_gradient_evalScalar_softplus_le`,
  `Optimization.Ficnn.lipschitzWith_gradient_evalScalar_softplus`.
- **Nontrivial witnesses and sharpness**:
  `Optimization.exists_ficnn_softplus_lipschitz_grad_fin2`,
  `Optimization.exists_ficnn_softplus_curvature_sharpness`,
  `Optimization.exists_ficnn_not_isNonnegWeights_softplus_not_convex_fin2`.

## References

* Alberto Bemporad, Tatiana Tatarenko, *Learning Parametric Monotone Games*, arXiv:2609.02494
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix
open scoped ContDiff Gradient InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Optimization

/-! ### 1. Private Softplus, Euclidean Coordinate, and Spectral Helpers -/

section Helpers

private lemma softplus_eq_rescaledSoftplus_one : Real.softplus = Real.rescaledSoftplus 1 :=
  funext fun z ↦ (Real.rescaledSoftplus_one z).symm

private lemma contDiff_softplus {n : WithTop ℕ∞} : ContDiff ℝ n Real.softplus := by
  rw [softplus_eq_rescaledSoftplus_one]
  exact Real.contDiff_rescaledSoftplus 1

private lemma abs_deriv_softplus_le_one (t : ℝ) : |deriv Real.softplus t| ≤ 1 := by
  rw [softplus_eq_rescaledSoftplus_one]
  exact Real.abs_deriv_rescaledSoftplus_le_one 1 t

private lemma hasDerivAt_deriv_softplus (t : ℝ) :
    HasDerivAt (deriv Real.softplus) (Real.exp t / (1 + Real.exp t) ^ 2) t := by
  rw [softplus_eq_rescaledSoftplus_one]
  simpa only [one_mul] using Real.hasDerivAt_deriv_rescaledSoftplus one_ne_zero t

private lemma abs_deriv_deriv_softplus_le (t : ℝ) :
    |deriv (deriv Real.softplus) t| ≤ 1 / 4 := by
  rw [softplus_eq_rescaledSoftplus_one]
  exact Real.abs_deriv_deriv_rescaledSoftplus_le zero_lt_one t

private def mulVecCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

private lemma mulVecCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mulVecCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by rfl

private lemma norm_mulVecCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖mulVecCLM A‖ = ‖A‖ :=
  (Matrix.l2_opNorm_def A).symm

private def projCLM (m : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) i

private lemma projCLM_apply {m : ℕ} (i : Fin m) (v : EuclideanSpace ℝ (Fin m)) :
    projCLM m i v = v.ofLp i := by rfl

private def toLpCLM (m : ℕ) : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap

private lemma contDiff_applyCoord_softplus (m : ℕ) :
    ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin m) ↦
      WithLp.toLp 2 (fun i ↦ Real.softplus (v.ofLp i))) := by
  change ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin m) ↦
    toLpCLM m (fun i ↦ Real.softplus (projCLM m i v)))
  exact (toLpCLM m).contDiff.comp
    (contDiff_pi.mpr fun i ↦ contDiff_softplus.comp (projCLM m i).contDiff)

private lemma fderiv_ofLp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → EuclideanSpace ℝ (Fin m)} (hf : Differentiable ℝ f)
    (x u : E) (i : Fin m) :
    (fderiv ℝ f x u).ofLp i = fderiv ℝ (fun y ↦ (f y).ofLp i) x u := by
  have hcomp : fderiv ℝ (fun y ↦ projCLM m i (f y)) x =
      (projCLM m i).comp (fderiv ℝ f x) :=
    ((projCLM m i).hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv
  exact (DFunLike.congr_fun hcomp u).symm

private lemma fderiv_eq_toLp_ofLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → EuclideanSpace ℝ (Fin m)} (hf : Differentiable ℝ f) (x u : E) :
    fderiv ℝ f x u = WithLp.toLp 2 (fun i ↦ fderiv ℝ (fun y ↦ (f y).ofLp i) x u) := by
  apply WithLp.ofLp_injective 2
  ext i
  exact fderiv_ofLp_apply hf x u i

private lemma norm_toLp_mul_le_of_abs_le {m : ℕ} (c v : Fin m → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ i, |c i| ≤ M) :
    ‖WithLp.toLp 2 (fun i ↦ c i * v i)‖ ≤ M * ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hM (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← sq_abs (c i)]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hM).mpr (hc i)) (sq_nonneg _)

private lemma norm_toLp_hadamard_le {m : ℕ} (a b : Fin m → ℝ) :
    ‖WithLp.toLp 2 (fun i ↦ a i * b i)‖ ≤ ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ i)) (sq_nonneg (a i))

private lemma opNorm_fderiv_comp_softplus_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {p : E → EuclideanSpace ℝ (Fin m)} (hp : Differentiable ℝ p) (x : E) :
    ‖fderiv ℝ (fun y ↦ WithLp.toLp 2 (fun i ↦ Real.softplus ((p y).ofLp i))) x‖ ≤
      ‖fderiv ℝ p x‖ := by
  let h : E → EuclideanSpace ℝ (Fin m) :=
    fun y ↦ WithLp.toLp 2 (fun i ↦ Real.softplus ((p y).ofLp i))
  have hh : Differentiable ℝ h := fun y ↦
    (toLpCLM m).differentiableAt.comp y <| differentiableAt_pi.mpr fun i ↦
      (Real.hasDerivAt_softplus _).differentiableAt.comp y
        ((projCLM m i).differentiableAt.comp y (hp y))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  have hcoord : ∀ i, fderiv ℝ (fun y ↦ (h y).ofLp i) x u =
      deriv Real.softplus ((p x).ofLp i) * (fderiv ℝ p x u).ofLp i := fun i ↦ by
    have hp_i : HasFDerivAt (fun y ↦ (p y).ofLp i) ((projCLM m i).comp (fderiv ℝ p x)) x :=
      (projCLM m i).hasFDerivAt.comp x (hp x).hasFDerivAt
    have hcomp := (Real.hasDerivAt_softplus ((p x).ofLp i)).comp_hasFDerivAt x hp_i
    rw [Real.deriv_softplus, show (fun y ↦ (h y).ofLp i) = Real.softplus ∘ fun y ↦ (p y).ofLp i
      from rfl, hcomp.fderiv]
    simp [projCLM_apply, smul_eq_mul]
  rw [fderiv_eq_toLp_ofLp hh x u]
  simp_rw [hcoord]
  calc ‖WithLp.toLp 2 (fun i ↦ deriv Real.softplus ((p x).ofLp i) * (fderiv ℝ p x u).ofLp i)‖
      ≤ 1 * ‖WithLp.toLp 2 (fderiv ℝ p x u).ofLp‖ :=
        norm_toLp_mul_le_of_abs_le _ _ zero_le_one fun i ↦ abs_deriv_softplus_le_one _
    _ = ‖fderiv ℝ p x u‖ := by rw [one_mul]
    _ ≤ ‖fderiv ℝ p x‖ * ‖u‖ := (fderiv ℝ p x).le_opNorm u

private lemma norm_sndFDeriv_comp_softplus_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {p : E → EuclideanSpace ℝ (Fin m)} (hp : ContDiff ℝ ∞ p) (x u v : E) :
    ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦
      WithLp.toLp 2 (fun i ↦ Real.softplus ((p z).ofLp i))) y u) x v‖ ≤
      (1 / 4 : ℝ) * ‖fderiv ℝ p x‖ ^ 2 * ‖u‖ * ‖v‖ +
        ‖fderiv ℝ (fun y ↦ fderiv ℝ p y u) x v‖ := by
  let h : E → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ WithLp.toLp 2 (fun i ↦ Real.softplus ((p z).ofLp i))
  have hh_cd : ContDiff ℝ ∞ h := (contDiff_applyCoord_softplus m).comp hp
  have hp_diff : Differentiable ℝ p := hp.differentiable (by simp)
  have hh_diff : Differentiable ℝ h := hh_cd.differentiable (by simp)
  have hdp_diff : Differentiable ℝ (fun y ↦ fderiv ℝ p y u) :=
    ((hp.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  have hdh_diff : Differentiable ℝ (fun y ↦ fderiv ℝ h y u) :=
    ((hh_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  have hcoord : ∀ i, fderiv ℝ (fun y ↦ (fderiv ℝ h y u).ofLp i) x v =
      deriv (deriv Real.softplus) ((p x).ofLp i) *
        ((fderiv ℝ p x u).ofLp i * (fderiv ℝ p x v).ofLp i) +
      deriv Real.softplus ((p x).ofLp i) *
        (fderiv ℝ (fun y ↦ fderiv ℝ p y u) x v).ofLp i := fun i ↦ by
    have hfun : (fun y ↦ (fderiv ℝ h y u).ofLp i) =
        fun y ↦ deriv Real.softplus ((p y).ofLp i) * (fderiv ℝ p y u).ofLp i := by
      ext y
      rw [fderiv_ofLp_apply hh_diff y u i]
      have hp_i : HasFDerivAt (fun z ↦ (p z).ofLp i) ((projCLM m i).comp (fderiv ℝ p y)) y :=
        (projCLM m i).hasFDerivAt.comp y (hp_diff y).hasFDerivAt
      have hcomp := (Real.hasDerivAt_softplus ((p y).ofLp i)).comp_hasFDerivAt y hp_i
      rw [show (fun z ↦ (h z).ofLp i) = Real.softplus ∘ fun z ↦ (p z).ofLp i from rfl,
        hcomp.fderiv, smul_apply, smul_eq_mul, Real.deriv_softplus]
      simp [projCLM_apply]
    have hd2 := (hasDerivAt_deriv_softplus ((p x).ofLp i)).differentiableAt.hasDerivAt
    have hp_i : HasFDerivAt (fun y ↦ (p y).ofLp i) ((projCLM m i).comp (fderiv ℝ p x)) x :=
      (projCLM m i).hasFDerivAt.comp x (hp_diff x).hasFDerivAt
    have h1 : HasFDerivAt (fun y ↦ deriv Real.softplus ((p y).ofLp i))
        (deriv (deriv Real.softplus) ((p x).ofLp i) • ((projCLM m i).comp (fderiv ℝ p x))) x := by
      simpa only [Function.comp_def] using hd2.comp_hasFDerivAt x hp_i
    have h2 : HasFDerivAt (fun y ↦ (fderiv ℝ p y u).ofLp i)
        ((projCLM m i).comp (fderiv ℝ (fun y ↦ fderiv ℝ p y u) x)) x :=
      (projCLM m i).hasFDerivAt.comp x (hdp_diff x).hasFDerivAt
    have hmul : HasFDerivAt
        (fun y ↦ deriv Real.softplus ((p y).ofLp i) * (fderiv ℝ p y u).ofLp i) _ x :=
      h1.mul h2
    rw [hfun, hmul.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, projCLM_apply, smul_eq_mul]
    ring
  rw [fderiv_eq_toLp_ofLp hdh_diff x v]
  simp_rw [hcoord]
  have hsplit : WithLp.toLp 2 (fun i ↦
        deriv (deriv Real.softplus) ((p x).ofLp i) *
          ((fderiv ℝ p x u).ofLp i * (fderiv ℝ p x v).ofLp i) +
        deriv Real.softplus ((p x).ofLp i) *
          (fderiv ℝ (fun y ↦ fderiv ℝ p y u) x v).ofLp i) =
      WithLp.toLp 2 (fun i ↦ deriv (deriv Real.softplus) ((p x).ofLp i) *
        ((fderiv ℝ p x u).ofLp i * (fderiv ℝ p x v).ofLp i)) +
      WithLp.toLp 2 (fun i ↦ deriv Real.softplus ((p x).ofLp i) *
        (fderiv ℝ (fun y ↦ fderiv ℝ p y u) x v).ofLp i) := by rfl
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖WithLp.toLp 2 (fun i ↦ deriv (deriv Real.softplus) ((p x).ofLp i) *
            ((fderiv ℝ p x u).ofLp i * (fderiv ℝ p x v).ofLp i))‖
        ≤ (1 / 4 : ℝ) * ‖WithLp.toLp 2 (fun i ↦
            (fderiv ℝ p x u).ofLp i * (fderiv ℝ p x v).ofLp i)‖ :=
          norm_toLp_mul_le_of_abs_le _ _ (by norm_num) fun i ↦ abs_deriv_deriv_softplus_le _
      _ ≤ (1 / 4 : ℝ) * (‖WithLp.toLp 2 (fderiv ℝ p x u).ofLp‖ *
            ‖WithLp.toLp 2 (fderiv ℝ p x v).ofLp‖) :=
          mul_le_mul_of_nonneg_left (norm_toLp_hadamard_le _ _) (by norm_num)
      _ ≤ (1 / 4 : ℝ) * ((‖fderiv ℝ p x‖ * ‖u‖) * (‖fderiv ℝ p x‖ * ‖v‖)) := by
          gcongr <;> exact (fderiv ℝ p x).le_opNorm _
      _ = (1 / 4 : ℝ) * ‖fderiv ℝ p x‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
  · calc ‖WithLp.toLp 2 (fun i ↦ deriv Real.softplus ((p x).ofLp i) *
            (fderiv ℝ (fun y ↦ fderiv ℝ p y u) x v).ofLp i)‖
        ≤ 1 * ‖WithLp.toLp 2 (fderiv ℝ (fun y ↦ fderiv ℝ p y u) x v).ofLp‖ :=
          norm_toLp_mul_le_of_abs_le _ _ zero_le_one fun i ↦ abs_deriv_softplus_le_one _
      _ = ‖fderiv ℝ (fun y ↦ fderiv ℝ p y u) x v‖ := by rw [one_mul]

end Helpers

namespace Ficnn

/-! ### 2. Smoothness and Global Convexity of Softplus FICNNs -/

section SmoothnessAndConvexity

variable {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}

private def preActLp (net : Ficnn nIn nOut width) (l : Fin (k + 1))
    (x : EuclideanSpace ℝ (Fin nIn)) : EuclideanSpace ℝ (Fin (width l)) :=
  WithLp.toLp 2 (net.preAct Real.softplus x.ofLp l)

private def evalHiddenLp (net : Ficnn nIn nOut width) (l : Fin (k + 1))
    (x : EuclideanSpace ℝ (Fin nIn)) : EuclideanSpace ℝ (Fin (width l)) :=
  WithLp.toLp 2 (net.evalHidden Real.softplus x.ofLp l)

private lemma preActLp_zero_eq (net : Ficnn nIn nOut width) :
    net.preActLp 0 = fun x ↦ mulVecCLM net.firstSkip x + WithLp.toLp 2 net.firstBias := by
  ext x i; simp [preActLp, preAct_zero, mulVecCLM_apply]

private lemma preActLp_succ_eq (net : Ficnn nIn nOut width) (l : Fin k) :
    net.preActLp l.succ = fun x ↦
      mulVecCLM (net.interWeight l) (net.evalHiddenLp l.castSucc x) +
        mulVecCLM (net.interSkip l) x + WithLp.toLp 2 (net.interBias l) := by
  ext x i; simp [preActLp, evalHiddenLp, preAct_succ, mulVecCLM_apply]

private lemma evalHiddenLp_eq_comp (net : Ficnn nIn nOut width) (l : Fin (k + 1)) :
    net.evalHiddenLp l =
      fun x ↦ WithLp.toLp 2 (fun i ↦ Real.softplus ((net.preActLp l x).ofLp i)) := by
  ext x i; rw [evalHiddenLp, evalHidden_eq_comp_preAct]; rfl

private lemma contDiff_preAct_and_evalHidden_softplus (net : Ficnn nIn nOut width)
    (l : Fin (k + 1)) :
    ContDiff ℝ ∞ (net.preActLp l) ∧ ContDiff ℝ ∞ (net.evalHiddenLp l) := by
  induction l using Fin.induction with
  | zero =>
    have hp : ContDiff ℝ ∞ (net.preActLp 0) := by
      rw [preActLp_zero_eq]
      exact (mulVecCLM net.firstSkip).contDiff.add contDiff_const
    refine ⟨hp, ?_⟩
    rw [evalHiddenLp_eq_comp]
    exact (contDiff_applyCoord_softplus (width 0)).comp hp
  | succ l ih =>
    have hp : ContDiff ℝ ∞ (net.preActLp l.succ) := by
      rw [preActLp_succ_eq]
      exact (((mulVecCLM (net.interWeight l)).contDiff.comp ih.2).add
        (mulVecCLM (net.interSkip l)).contDiff).add contDiff_const
    refine ⟨hp, ?_⟩
    rw [evalHiddenLp_eq_comp]
    exact (contDiff_applyCoord_softplus (width l.succ)).comp hp

/-- For every hidden layer `l : Fin (k + 1)`, the `Real.softplus` pre-activation map on
`EuclideanSpace ℝ (Fin nIn)` is `C^∞`. -/
theorem contDiff_preAct_softplus (net : Ficnn nIn nOut width) (l : Fin (k + 1)) :
    ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin nIn) ↦ WithLp.toLp 2 (net.preAct Real.softplus x.ofLp l)) :=
  (contDiff_preAct_and_evalHidden_softplus net l).1

/-- For every hidden layer `l : Fin (k + 1)`, the `Real.softplus` hidden activation map on
`EuclideanSpace ℝ (Fin nIn)` is `C^∞`. -/
theorem contDiff_evalHidden_softplus (net : Ficnn nIn nOut width) (l : Fin (k + 1)) :
    ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin nIn) ↦
        WithLp.toLp 2 (net.evalHidden Real.softplus x.ofLp l)) :=
  (contDiff_preAct_and_evalHidden_softplus net l).2

private lemma evalScalar_softplus_eq (net : Ficnn nIn 1 width) :
    (fun x : EuclideanSpace ℝ (Fin nIn) ↦ net.evalScalar Real.softplus x.ofLp) =
      fun x ↦
        (innerSL ℝ (WithLp.toLp 2 (net.outWeight 0))) (net.evalHiddenLp (Fin.last k) x) +
          ((projCLM 1 0).comp (mulVecCLM net.outSkip)) x + net.outBias 0 := by
  ext x
  rw [evalScalar_def, eval_apply]
  simp only [Pi.add_apply, ContinuousLinearMap.comp_apply, projCLM_apply, mulVecCLM_apply,
    innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.mulVec,
    dotProduct, evalHiddenLp]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The scalar output `x ↦ net.evalScalar Real.softplus x.ofLp` of a single-output `Ficnn` on
`EuclideanSpace ℝ (Fin nIn)` is `C^∞`. -/
theorem contDiff_evalScalar_softplus (net : Ficnn nIn 1 width) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin nIn) ↦ net.evalScalar Real.softplus x.ofLp) := by
  rw [evalScalar_softplus_eq]
  exact (((innerSL ℝ (WithLp.toLp 2 (net.outWeight 0))).contDiff.comp
    (net.contDiff_evalHidden_softplus (Fin.last k))).add
      ((projCLM 1 0).comp (mulVecCLM net.outSkip)).contDiff).add contDiff_const

/-- Under `net.IsNonnegWeights`, the scalar `Real.softplus` output of a `Ficnn` is globally convex
on `EuclideanSpace ℝ (Fin nIn)`. -/
theorem convexOn_evalScalar_softplus (net : Ficnn nIn 1 width) (hW : net.IsNonnegWeights) :
    ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin nIn) ↦ net.evalScalar Real.softplus x.ofLp) := by
  have hconv := net.convexOn_evalScalar hW Real.convexOn_softplus Real.strictMono_softplus.monotone
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  exact hconv.2 (Set.mem_univ x.ofLp) (Set.mem_univ y.ofLp) ha hb hab

end SmoothnessAndConvexity

/-! ### 3. Recursive Spectral-Norm Jacobian and Hessian Bounds -/

section RecursiveBounds

variable {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}

/-- Recursive spectral-norm upper bound on the Jacobian of hidden layer `l : Fin (k + 1)` under a
$1$-Lipschitz activation (such as `Real.softplus`), measured in `Matrix.Norms.L2Operator`:
`J_0 = ‖S^{(1)}‖` and `J_{l+1} = ‖W^{(l+2)}‖ * J_l + ‖S^{(l+2)}‖`. -/
def jacobianBound (net : Ficnn nIn nOut width) : Fin (k + 1) → ℝ :=
  Fin.induction ‖net.firstSkip‖ fun l jb ↦ ‖net.interWeight l‖ * jb + ‖net.interSkip l‖

/-- Definitional expansion of `Ficnn.jacobianBound`. -/
theorem jacobianBound_def (net : Ficnn nIn nOut width) :
    net.jacobianBound =
      Fin.induction ‖net.firstSkip‖ fun l jb ↦ ‖net.interWeight l‖ * jb + ‖net.interSkip l‖ :=
  by rfl

@[simp, grind =]
theorem jacobianBound_zero (net : Ficnn nIn nOut width) :
    net.jacobianBound 0 = ‖net.firstSkip‖ :=
  Fin.induction_zero ..

@[simp, grind =]
theorem jacobianBound_succ (net : Ficnn nIn nOut width) (l : Fin k) :
    net.jacobianBound l.succ =
      ‖net.interWeight l‖ * net.jacobianBound l.castSucc + ‖net.interSkip l‖ :=
  Fin.induction_succ ..

/-- `Ficnn.jacobianBound` is everywhere nonnegative. -/
theorem jacobianBound_nonneg (net : Ficnn nIn nOut width) (l : Fin (k + 1)) :
    0 ≤ net.jacobianBound l := by
  induction l using Fin.induction with
  | zero => simp only [jacobianBound_zero]; exact norm_nonneg _
  | succ l ih =>
    simp only [jacobianBound_succ]
    exact add_nonneg (mul_nonneg (norm_nonneg _) ih) (norm_nonneg _)

/-- Recursive spectral-norm upper bound on the second derivative of hidden layer `l : Fin (k + 1)`
under `Real.softplus`, using `|softplus''| ≤ 1 / 4` and `|softplus'| ≤ 1`:
`H_0 = (1 / 4) * J_0^2` and `H_{l+1} = (1 / 4) * J_{l+1}^2 + ‖W^{(l+2)}‖ * H_l`. -/
def hessianBound (net : Ficnn nIn nOut width) : Fin (k + 1) → ℝ :=
  Fin.induction ((1 / 4 : ℝ) * net.jacobianBound 0 ^ 2)
    fun l hb ↦ (1 / 4 : ℝ) * net.jacobianBound l.succ ^ 2 + ‖net.interWeight l‖ * hb

/-- Definitional expansion of `Ficnn.hessianBound`. -/
theorem hessianBound_def (net : Ficnn nIn nOut width) :
    net.hessianBound =
      Fin.induction ((1 / 4 : ℝ) * net.jacobianBound 0 ^ 2)
        fun l hb ↦ (1 / 4 : ℝ) * net.jacobianBound l.succ ^ 2 + ‖net.interWeight l‖ * hb :=
  by rfl

@[simp, grind =]
theorem hessianBound_zero (net : Ficnn nIn nOut width) :
    net.hessianBound 0 = (1 / 4 : ℝ) * net.jacobianBound 0 ^ 2 :=
  Fin.induction_zero ..

@[simp, grind =]
theorem hessianBound_succ (net : Ficnn nIn nOut width) (l : Fin k) :
    net.hessianBound l.succ =
      (1 / 4 : ℝ) * net.jacobianBound l.succ ^ 2 +
        ‖net.interWeight l‖ * net.hessianBound l.castSucc :=
  Fin.induction_succ ..

/-- `Ficnn.hessianBound` is everywhere nonnegative. -/
theorem hessianBound_nonneg (net : Ficnn nIn nOut width) (l : Fin (k + 1)) :
    0 ≤ net.hessianBound l := by
  induction l using Fin.induction with
  | zero => simp only [hessianBound_zero]; exact mul_nonneg (by norm_num) (sq_nonneg _)
  | succ l ih =>
    simp only [hessianBound_succ]
    exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (norm_nonneg _) ih)

/-- Global gradient Lipschitz constant `‖w_L‖₂ * H_k` for a single-output `Real.softplus`
`Ficnn`. -/
def softplusLipschitzBound (net : Ficnn nIn 1 width) : ℝ :=
  ‖WithLp.toLp 2 (net.outWeight 0)‖ * net.hessianBound (Fin.last k)

/-- Definitional expansion of `Ficnn.softplusLipschitzBound`. -/
theorem softplusLipschitzBound_def (net : Ficnn nIn 1 width) :
    net.softplusLipschitzBound =
      ‖WithLp.toLp 2 (net.outWeight 0)‖ * net.hessianBound (Fin.last k) :=
  by rfl

/-- `Ficnn.softplusLipschitzBound` is nonnegative. -/
theorem softplusLipschitzBound_nonneg (net : Ficnn nIn 1 width) :
    0 ≤ net.softplusLipschitzBound :=
  mul_nonneg (norm_nonneg _) (net.hessianBound_nonneg (Fin.last k))

end RecursiveBounds

/-! ### 4. Jacobian, Second-Derivative, and Gradient Lipschitz Theorems -/

section DerivativeAndLipschitzBounds

variable {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}

private lemma fderiv_preActLp_zero (net : Ficnn nIn nOut width) (x : EuclideanSpace ℝ (Fin nIn)) :
    fderiv ℝ (net.preActLp 0) x = mulVecCLM net.firstSkip := by
  rw [preActLp_zero_eq]
  exact ((mulVecCLM net.firstSkip).hasFDerivAt.add_const _).fderiv

private lemma fderiv_preActLp_succ (net : Ficnn nIn nOut width) (l : Fin k)
    (x : EuclideanSpace ℝ (Fin nIn)) :
    fderiv ℝ (net.preActLp l.succ) x =
      (mulVecCLM (net.interWeight l)).comp (fderiv ℝ (net.evalHiddenLp l.castSucc) x) +
        mulVecCLM (net.interSkip l) := by
  have hh := ((net.contDiff_evalHidden_softplus l.castSucc).differentiable (by simp)) x
  rw [preActLp_succ_eq]
  exact ((((mulVecCLM (net.interWeight l)).hasFDerivAt.comp x hh.hasFDerivAt).add
    ((mulVecCLM (net.interSkip l)).hasFDerivAt (x := x))).add_const _).fderiv

private lemma opNorm_fderiv_preAct_and_evalHidden_softplus_le (net : Ficnn nIn nOut width)
    (l : Fin (k + 1)) (x : EuclideanSpace ℝ (Fin nIn)) :
    ‖fderiv ℝ (net.preActLp l) x‖ ≤ net.jacobianBound l ∧
      ‖fderiv ℝ (net.evalHiddenLp l) x‖ ≤ net.jacobianBound l := by
  induction l using Fin.induction with
  | zero =>
    have hpre : ‖fderiv ℝ (net.preActLp 0) x‖ ≤ net.jacobianBound 0 := by
      rw [fderiv_preActLp_zero, norm_mulVecCLM, jacobianBound_zero]
    refine ⟨hpre, ?_⟩
    rw [evalHiddenLp_eq_comp]
    exact (opNorm_fderiv_comp_softplus_le
      ((net.contDiff_preAct_softplus 0).differentiable (by simp)) x).trans hpre
  | succ l ih =>
    have hpre : ‖fderiv ℝ (net.preActLp l.succ) x‖ ≤ net.jacobianBound l.succ := by
      rw [fderiv_preActLp_succ, jacobianBound_succ]
      calc ‖(mulVecCLM (net.interWeight l)).comp (fderiv ℝ (net.evalHiddenLp l.castSucc) x) +
              mulVecCLM (net.interSkip l)‖
          ≤ ‖(mulVecCLM (net.interWeight l)).comp (fderiv ℝ (net.evalHiddenLp l.castSucc) x)‖ +
              ‖mulVecCLM (net.interSkip l)‖ := norm_add_le _ _
        _ ≤ ‖mulVecCLM (net.interWeight l)‖ * ‖fderiv ℝ (net.evalHiddenLp l.castSucc) x‖ +
              ‖mulVecCLM (net.interSkip l)‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) le_rfl
        _ ≤ ‖net.interWeight l‖ * net.jacobianBound l.castSucc + ‖net.interSkip l‖ := by
            rw [norm_mulVecCLM, norm_mulVecCLM]
            exact add_le_add (mul_le_mul_of_nonneg_left ih.2 (norm_nonneg _)) le_rfl
    refine ⟨hpre, ?_⟩
    rw [evalHiddenLp_eq_comp]
    exact (opNorm_fderiv_comp_softplus_le
      ((net.contDiff_preAct_softplus l.succ).differentiable (by simp)) x).trans hpre

/-- Uniform operator-norm bound on the Fréchet derivative of hidden pre-activations for a
`Real.softplus` `Ficnn`. -/
theorem opNorm_fderiv_preAct_softplus_le (net : Ficnn nIn nOut width) (l : Fin (k + 1))
    (x : EuclideanSpace ℝ (Fin nIn)) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin nIn) ↦
      WithLp.toLp 2 (net.preAct Real.softplus y.ofLp l)) x‖ ≤ net.jacobianBound l :=
  (opNorm_fderiv_preAct_and_evalHidden_softplus_le net l x).1

/-- Uniform operator-norm bound on the Fréchet derivative of hidden activations for a
`Real.softplus` `Ficnn`. -/
theorem opNorm_fderiv_evalHidden_softplus_le (net : Ficnn nIn nOut width) (l : Fin (k + 1))
    (x : EuclideanSpace ℝ (Fin nIn)) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin nIn) ↦
      WithLp.toLp 2 (net.evalHidden Real.softplus y.ofLp l)) x‖ ≤ net.jacobianBound l :=
  (opNorm_fderiv_preAct_and_evalHidden_softplus_le net l x).2

/-- Inductive spectral-norm bound on the second Fréchet derivative of hidden activations for a
`Real.softplus` `Ficnn`:
`‖D² h^{(l+1)}(x)[u, v]‖ ≤ net.hessianBound l * ‖u‖ * ‖v‖`. -/
theorem norm_sndFDeriv_evalHidden_softplus_le (net : Ficnn nIn nOut width) (l : Fin (k + 1))
    (x u v : EuclideanSpace ℝ (Fin nIn)) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin nIn) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin nIn) ↦
          WithLp.toLp 2 (net.evalHidden Real.softplus z.ofLp l)) y u) x v‖ ≤
      net.hessianBound l * ‖u‖ * ‖v‖ := by
  change ‖fderiv ℝ (fun y ↦ fderiv ℝ (net.evalHiddenLp l) y u) x v‖ ≤
    net.hessianBound l * ‖u‖ * ‖v‖
  induction l using Fin.induction with
  | zero =>
    have hpre_const : (fun y ↦ fderiv ℝ (net.preActLp 0) y u) = fun _ ↦ mulVecCLM net.firstSkip u :=
      funext fun y ↦ by rw [fderiv_preActLp_zero]
    have hpre_d2 : fderiv ℝ (fun y ↦ fderiv ℝ (net.preActLp 0) y u) x v = 0 := by
      rw [hpre_const, fderiv_const_apply]; simp
    have hbase := norm_sndFDeriv_comp_softplus_le (p := net.preActLp 0)
      (net.contDiff_preAct_softplus 0) x u v
    rw [hpre_d2, norm_zero, add_zero] at hbase
    rw [evalHiddenLp_eq_comp]
    refine hbase.trans ?_
    rw [hessianBound_zero]
    have hj_sq : ‖fderiv ℝ (net.preActLp 0) x‖ ^ 2 ≤ net.jacobianBound 0 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (net.opNorm_fderiv_preAct_softplus_le 0 x) 2
    gcongr
  | succ l ih =>
    have hdhPrev_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (net.evalHiddenLp l.castSucc) y u) x :=
      (((net.contDiff_evalHidden_softplus l.castSucc).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const).differentiable (by simp) x
    have hpre_eq : (fun y ↦ fderiv ℝ (net.preActLp l.succ) y u) =
        fun y ↦ mulVecCLM (net.interWeight l) (fderiv ℝ (net.evalHiddenLp l.castSucc) y u) +
          mulVecCLM (net.interSkip l) u :=
      funext fun y ↦ by rw [fderiv_preActLp_succ]; rfl
    have hpre_d2 : fderiv ℝ (fun y ↦ fderiv ℝ (net.preActLp l.succ) y u) x v =
        mulVecCLM (net.interWeight l)
          (fderiv ℝ (fun y ↦ fderiv ℝ (net.evalHiddenLp l.castSucc) y u) x v) := by
      rw [hpre_eq]
      have hfd : fderiv ℝ (fun y ↦
            mulVecCLM (net.interWeight l) (fderiv ℝ (net.evalHiddenLp l.castSucc) y u) +
            mulVecCLM (net.interSkip l) u) x =
          (mulVecCLM (net.interWeight l)).comp
            (fderiv ℝ (fun y ↦ fderiv ℝ (net.evalHiddenLp l.castSucc) y u) x) :=
        (((mulVecCLM (net.interWeight l)).hasFDerivAt.comp x
          hdhPrev_diff.hasFDerivAt).add_const (mulVecCLM (net.interSkip l) u)).fderiv
      rw [hfd]; rfl
    have hpre_d2_norm : ‖fderiv ℝ (fun y ↦ fderiv ℝ (net.preActLp l.succ) y u) x v‖ ≤
        ‖net.interWeight l‖ * (net.hessianBound l.castSucc * ‖u‖ * ‖v‖) := by
      rw [hpre_d2]
      calc ‖mulVecCLM (net.interWeight l)
              (fderiv ℝ (fun y ↦ fderiv ℝ (net.evalHiddenLp l.castSucc) y u) x v)‖
          ≤ ‖mulVecCLM (net.interWeight l)‖ *
              ‖fderiv ℝ (fun y ↦ fderiv ℝ (net.evalHiddenLp l.castSucc) y u) x v‖ :=
            (mulVecCLM (net.interWeight l)).le_opNorm _
        _ ≤ ‖net.interWeight l‖ * (net.hessianBound l.castSucc * ‖u‖ * ‖v‖) := by
            rw [norm_mulVecCLM]; exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
    have hstep := norm_sndFDeriv_comp_softplus_le (p := net.preActLp l.succ)
      (net.contDiff_preAct_softplus l.succ) x u v
    rw [evalHiddenLp_eq_comp]
    refine hstep.trans ?_
    rw [hessianBound_succ]
    have hj_sq : ‖fderiv ℝ (net.preActLp l.succ) x‖ ^ 2 ≤ net.jacobianBound l.succ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (net.opNorm_fderiv_preAct_softplus_le l.succ x) 2
    have h1 : (1 / 4 : ℝ) * ‖fderiv ℝ (net.preActLp l.succ) x‖ ^ 2 * ‖u‖ * ‖v‖ ≤
        (1 / 4 : ℝ) * net.jacobianBound l.succ ^ 2 * ‖u‖ * ‖v‖ := by gcongr
    linarith [h1, hpre_d2_norm]

/-- Uniform bilinear bound on the second Fréchet derivative of the scalar output of a
`Real.softplus` `Ficnn`. -/
theorem abs_sndFDeriv_evalScalar_softplus_le (net : Ficnn nIn 1 width)
    (x u v : EuclideanSpace ℝ (Fin nIn)) :
    ‖fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin nIn) ↦
        net.evalScalar Real.softplus z.ofLp)) x u v‖ ≤
      net.softplusLipschitzBound * ‖u‖ * ‖v‖ := by
  let F : EuclideanSpace ℝ (Fin nIn) → ℝ := fun z ↦ net.evalScalar Real.softplus z.ofLp
  let wOut : EuclideanSpace ℝ (Fin (width (Fin.last k))) := WithLp.toLp 2 (net.outWeight 0)
  have hhLast_cd : ContDiff ℝ ∞ (net.evalHiddenLp (Fin.last k)) :=
    net.contDiff_evalHidden_softplus (Fin.last k)
  have hhLast_diff : Differentiable ℝ (net.evalHiddenLp (Fin.last k)) :=
    hhLast_cd.differentiable (by simp)
  have hdhLast_diff : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ (net.evalHiddenLp (Fin.last k)) y v) x :=
    ((hhLast_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable
      (by simp) x
  have hF_fd_diff : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (net.contDiff_evalScalar_softplus.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hflip : fderiv ℝ (fderiv ℝ F) x u v = fderiv ℝ (fun y ↦ fderiv ℝ F y v) x u := by
    have hclm := fderiv_clm_apply hF_fd_diff (differentiableAt_const v)
    have hzero : (fderiv ℝ F x).comp (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin nIn) ↦ v) x) = 0 := by
      rw [fderiv_const_apply]; simp
    rw [hclm, hzero, zero_add]; rfl
  have hF_eval_v : (fun y ↦ fderiv ℝ F y v) =
      fun y ↦ inner ℝ wOut (fderiv ℝ (net.evalHiddenLp (Fin.last k)) y v) +
        ((projCLM 1 0).comp (mulVecCLM net.outSkip)) v := by
    ext y
    have hF_eq : F = fun z ↦ (innerSL ℝ wOut) (net.evalHiddenLp (Fin.last k) z) +
        ((projCLM 1 0).comp (mulVecCLM net.outSkip)) z + net.outBias 0 :=
      evalScalar_softplus_eq net
    have hfd : fderiv ℝ F y =
        (innerSL ℝ wOut).comp (fderiv ℝ (net.evalHiddenLp (Fin.last k)) y) +
          (projCLM 1 0).comp (mulVecCLM net.outSkip) := by
      rw [hF_eq]
      exact (((innerSL ℝ wOut).hasFDerivAt.comp y (hhLast_diff y).hasFDerivAt).add
        ((projCLM 1 0).comp (mulVecCLM net.outSkip)).hasFDerivAt |>.add_const _).fderiv
    rw [hfd]; simp [innerSL_apply_apply]
  have hd2_eq : fderiv ℝ (fun y ↦ fderiv ℝ F y v) x u =
      inner ℝ wOut (fderiv ℝ (fun y ↦ fderiv ℝ (net.evalHiddenLp (Fin.last k)) y v) x u) := by
    rw [hF_eval_v]
    have hfd : fderiv ℝ (fun y ↦ inner ℝ wOut (fderiv ℝ (net.evalHiddenLp (Fin.last k)) y v) +
          ((projCLM 1 0).comp (mulVecCLM net.outSkip)) v) x =
        (innerSL ℝ wOut).comp
          (fderiv ℝ (fun y ↦ fderiv ℝ (net.evalHiddenLp (Fin.last k)) y v) x) :=
      (((innerSL ℝ wOut).hasFDerivAt.comp x hdhLast_diff.hasFDerivAt).add_const
        (((projCLM 1 0).comp (mulVecCLM net.outSkip)) v)).fderiv
    rw [hfd]; simp [innerSL_apply_apply]
  rw [hflip, hd2_eq, Real.norm_eq_abs]
  calc |⟪wOut, fderiv ℝ (fun y ↦ fderiv ℝ (net.evalHiddenLp (Fin.last k)) y v) x u⟫_ℝ|
      ≤ ‖wOut‖ * ‖fderiv ℝ (fun y ↦ fderiv ℝ (net.evalHiddenLp (Fin.last k)) y v) x u‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖wOut‖ * (net.hessianBound (Fin.last k) * ‖v‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left
          (net.norm_sndFDeriv_evalHidden_softplus_le (Fin.last k) x v u) (norm_nonneg _)
    _ = net.softplusLipschitzBound * ‖u‖ * ‖v‖ := by
        rw [softplusLipschitzBound_def]; ring

/-- Uniform operator-norm bound on
`fderiv ℝ (gradient (fun z ↦ net.evalScalar Real.softplus z.ofLp)) x` by
`net.softplusLipschitzBound`. -/
theorem opNorm_fderiv_gradient_evalScalar_softplus_le (net : Ficnn nIn 1 width)
    (x : EuclideanSpace ℝ (Fin nIn)) :
    ‖fderiv ℝ (gradient (fun z : EuclideanSpace ℝ (Fin nIn) ↦
        net.evalScalar Real.softplus z.ofLp)) x‖ ≤
      net.softplusLipschitzBound := by
  let F : EuclideanSpace ℝ (Fin nIn) → ℝ := fun z ↦ net.evalScalar Real.softplus z.ofLp
  let iso := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nIn))).symm
  have hcomp : fderiv ℝ (gradient F) x =
      iso.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ F) x) := by
    rw [show gradient F = iso ∘ fderiv ℝ F from funext fun _ ↦ rfl]
    exact iso.comp_fderiv
  rw [hcomp, iso.toLinearIsometry.norm_toContinuousLinearMap_comp]
  refine ContinuousLinearMap.opNorm_le_bound _ net.softplusLipschitzBound_nonneg fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg net.softplusLipschitzBound_nonneg (norm_nonneg u)) fun v ↦ ?_
  exact net.abs_sndFDeriv_evalScalar_softplus_le x u v

/-- Global gradient Lipschitzness of a `Real.softplus` `Ficnn`:
`gradient (fun z ↦ net.evalScalar Real.softplus z.ofLp)` is `net.softplusLipschitzBound`-Lipschitz
on `EuclideanSpace ℝ (Fin nIn)`. -/
theorem lipschitzWith_gradient_evalScalar_softplus (net : Ficnn nIn 1 width) :
    LipschitzWith (Real.toNNReal net.softplusLipschitzBound)
      (gradient (fun z : EuclideanSpace ℝ (Fin nIn) ↦ net.evalScalar Real.softplus z.ofLp)) := by
  let F : EuclideanSpace ℝ (Fin nIn) → ℝ := fun z ↦ net.evalScalar Real.softplus z.ofLp
  let iso := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nIn))).symm
  have hdiff : Differentiable ℝ (gradient F) := by
    rw [show gradient F = iso ∘ fderiv ℝ F from funext fun _ ↦ rfl]
    exact iso.toLinearIsometry.toContinuousLinearMap.differentiable.comp
      ((net.contDiff_evalScalar_softplus.fderiv_right (m := ∞) (by simp)).differentiable
        (by simp))
  refine lipschitzWith_of_nnNorm_fderiv_le hdiff fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ net.softplusLipschitzBound_nonneg]
  exact net.opNorm_fderiv_gradient_evalScalar_softplus_le x

end DerivativeAndLipschitzBounds

end Ficnn

/-! ### 5. Nontrivial `Fin 2` Witnesses and Curvature Sharpness -/

section Witnesses

private lemma l2_opNorm_one_fin {n : ℕ} [NeZero n] :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
  have hid : mulVecCLM (1 : Matrix (Fin n) (Fin n) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    ext x i; simp [mulVecCLM_apply]
  refine le_antisymm ?_ ?_
  · rw [← norm_mulVecCLM, hid]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  · let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hle := (mulVecCLM (1 : Matrix (Fin n) (Fin n) ℝ)).le_opNorm e0
    rw [hid, ContinuousLinearMap.id_apply, he0, mul_one] at hle
    rwa [← norm_mulVecCLM, hid]

/-- Positive `Fin 2` witness: a concrete two-hidden-layer `Ficnn (k := 1) 2 1 (fun _ ↦ 2)` with
nonnegative nonzero weights has `softplusLipschitzBound = 1 / 2 > 0`, nonzero evaluation at `0`,
global convexity, and a `(1 / 2)`-Lipschitz gradient on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_ficnn_softplus_lipschitz_grad_fin2 :
    ∃ net : Ficnn (k := 1) 2 1 (fun _ ↦ 2),
      net.IsNonnegWeights ∧
      net.softplusLipschitzBound = 1 / 2 ∧
      0 < net.softplusLipschitzBound ∧
      net.evalScalar Real.softplus 0 ≠ 0 ∧
      ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ net.evalScalar Real.softplus x.ofLp) ∧
      LipschitzWith (Real.toNNReal net.softplusLipschitzBound)
        (gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ net.evalScalar Real.softplus x.ofLp)) := by
  let Wout : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let net : Ficnn (k := 1) 2 1 (fun _ ↦ 2) :=
    { firstSkip := 1, firstBias := 0, interWeight := fun _ ↦ 1, interSkip := fun _ ↦ 0,
      interBias := fun _ ↦ 0, outWeight := Wout, outSkip := 0, outBias := 0 }
  have hW : net.IsNonnegWeights := by
    refine ⟨fun _ i j ↦ ?_, fun i j ↦ ?_⟩
    · simp only [net, Matrix.one_apply]; split_ifs <;> norm_num
    · simp only [net, Wout, Matrix.of_apply]; split_ifs <;> norm_num
  have hj0 : net.jacobianBound 0 = 1 := by rw [Ficnn.jacobianBound_zero]; exact l2_opNorm_one_fin
  have hj1 : net.jacobianBound 1 = 1 := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Ficnn.jacobianBound_succ,
      show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, hj0]; simp [net]
  have hh0 : net.hessianBound 0 = 1 / 4 := by rw [Ficnn.hessianBound_zero, hj0]; norm_num
  have hh1 : net.hessianBound (Fin.last 1) = 1 / 2 := by
    rw [show Fin.last 1 = (0 : Fin 1).succ from rfl, Ficnn.hessianBound_succ,
      show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
      show (0 : Fin 1).succ = (1 : Fin 2) from rfl, hj1, hh0]; simp [net]; norm_num
  have hwOut : ‖WithLp.toLp 2 (net.outWeight 0)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [net, Wout]
  have hL : net.softplusLipschitzBound = 1 / 2 := by
    rw [Ficnn.softplusLipschitzBound_def, hwOut, hh1, one_mul]
  have heval0 : net.evalScalar Real.softplus 0 ≠ 0 := by
    rw [Ficnn.evalScalar_def, Ficnn.eval_apply,
      show Fin.last 1 = (0 : Fin 1).succ from rfl, Ficnn.evalHidden_succ,
      show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, Ficnn.evalHidden_zero]
    simp only [net, Wout, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.zero_apply,
      Matrix.zero_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue]
    norm_num; exact (Real.softplus_pos _).ne'
  refine ⟨net, hW, hL, by norm_num [hL], heval0, net.convexOn_evalScalar_softplus hW,
    net.lipschitzWith_gradient_evalScalar_softplus⟩

/-- Sharpness witness for the `1 / 4` curvature constant: `deriv (deriv Real.softplus) 0 = 1 / 4`,
and for the 1D identity-weighted `Ficnn (k := 0) 1 1 (fun _ ↦ 1)`, `softplusLipschitzBound = 1 / 4`
is attained at `x = 0` along the unit basis vector `EuclideanSpace.single 0 1`. -/
theorem exists_ficnn_softplus_curvature_sharpness :
    deriv (deriv Real.softplus) 0 = 1 / 4 ∧
    ∃ (net : Ficnn (k := 0) 1 1 (fun _ ↦ 1)) (e : EuclideanSpace ℝ (Fin 1)),
      net.IsNonnegWeights ∧
      ‖e‖ = 1 ∧
      net.softplusLipschitzBound = 1 / 4 ∧
      fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦
        net.evalScalar Real.softplus z.ofLp)) 0 e e = 1 / 4 ∧
      ‖fderiv ℝ (gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦
        net.evalScalar Real.softplus z.ofLp)) 0‖ = net.softplusLipschitzBound := by
  have hd2_0 : deriv (deriv Real.softplus) 0 = 1 / 4 := by
    rw [(hasDerivAt_deriv_softplus 0).deriv, Real.exp_zero]; norm_num
  let net : Ficnn (k := 0) 1 1 (fun _ ↦ 1) :=
    { firstSkip := 1, firstBias := 0, interWeight := fun l ↦ Fin.elim0 l,
      interSkip := fun l ↦ Fin.elim0 l, interBias := fun l ↦ Fin.elim0 l,
      outWeight := 1, outSkip := 0, outBias := 0 }
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hW : net.IsNonnegWeights := ⟨fun l ↦ Fin.elim0 l, fun i j ↦ by
    fin_cases i; fin_cases j; simp [net]⟩
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hj0 : net.jacobianBound 0 = 1 := by rw [Ficnn.jacobianBound_zero]; exact l2_opNorm_one_fin
  have hh0 : net.hessianBound (Fin.last 0) = 1 / 4 := by
    rw [show Fin.last 0 = (0 : Fin 1) from rfl, Ficnn.hessianBound_zero, hj0]; norm_num
  have hwOut : ‖WithLp.toLp 2 (net.outWeight 0)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [net]
  have hL : net.softplusLipschitzBound = 1 / 4 := by
    rw [Ficnn.softplusLipschitzBound_def, hwOut, hh0, one_mul]
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ net.evalScalar Real.softplus z.ofLp
  have hF_eq : F = fun z ↦ Real.softplus (z.ofLp 0) := by
    ext z; simp [F, Ficnn.evalScalar_def, Ficnn.eval_apply, net]
  have hF_fd : ∀ y : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ F y = deriv Real.softplus (y.ofLp 0) • projCLM 1 0 := fun y ↦ by
    rw [hF_eq]
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) (projCLM 1 0) y :=
      (projCLM 1 0).hasFDerivAt
    exact ((Real.hasDerivAt_softplus (y.ofLp 0)).comp_hasFDerivAt y hproj).fderiv.trans <| by
      rw [Real.deriv_softplus]
  have hF_d2 : fderiv ℝ (fderiv ℝ F) 0 =
      (deriv (deriv Real.softplus) 0 • projCLM 1 0).smulRight (projCLM 1 0) := by
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) (projCLM 1 0) 0 :=
      (projCLM 1 0).hasFDerivAt
    have hd2 := (hasDerivAt_deriv_softplus 0).differentiableAt.hasDerivAt
    have hscalar : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ deriv Real.softplus (z.ofLp 0))
        (deriv (deriv Real.softplus) 0 • projCLM 1 0) 0 := by
      simpa only [Function.comp_def, Pi.zero_apply, WithLp.ofLp_zero] using
        hd2.comp_hasFDerivAt 0 hproj
    rw [show fderiv ℝ F = fun y ↦ deriv Real.softplus (y.ofLp 0) • projCLM 1 0 from
      funext hF_fd]
    exact (hscalar.smul_const (projCLM 1 0)).fderiv
  have hd2_eval : fderiv ℝ (fderiv ℝ F) 0 e e = 1 / 4 := by
    rw [hF_d2]; simp [e, projCLM_apply, hd2_0]
  have hnorm_grad : ‖fderiv ℝ (gradient F) 0‖ = net.softplusLipschitzBound := by
    have hle : ‖fderiv ℝ (gradient F) 0‖ ≤ net.softplusLipschitzBound :=
      net.opNorm_fderiv_gradient_evalScalar_softplus_le 0
    have hge : 1 / 4 ≤ ‖fderiv ℝ (gradient F) 0‖ := by
      let iso := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
      have hcomp : fderiv ℝ (gradient F) 0 =
          iso.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ F) 0) := by
        rw [show gradient F = iso ∘ fderiv ℝ F from funext fun _ ↦ rfl]; exact iso.comp_fderiv
      rw [hcomp, iso.toLinearIsometry.norm_toContinuousLinearMap_comp]
      have h1 := (fderiv ℝ (fderiv ℝ F) 0 e).le_opNorm e
      have h2 := (fderiv ℝ (fderiv ℝ F) 0).le_opNorm e
      rw [hd2_eval, he_norm, mul_one] at h1
      rw [he_norm, mul_one] at h2
      have h1' : (1 / 4 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ F) 0 e‖ := by
        simpa [Real.norm_eq_abs] using h1
      linarith
    linarith [hL]
  exact ⟨hd2_0, net, e, hW, he_norm, hL, hd2_eval, hnorm_grad⟩

/-- Sharpness witness on `Fin 2`: a `Ficnn` with negative output weight violates
`IsNonnegWeights` and yields a strictly non-convex `Real.softplus` output `x ↦ -softplus (x₀)`,
even though its gradient remains globally `softplusLipschitzBound`-Lipschitz. -/
theorem exists_ficnn_not_isNonnegWeights_softplus_not_convex_fin2 :
    ∃ net : Ficnn (k := 1) 2 1 (fun _ ↦ 2),
      ¬ net.IsNonnegWeights ∧
      ¬ ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ net.evalScalar Real.softplus x.ofLp) ∧
      LipschitzWith (Real.toNNReal net.softplusLipschitzBound)
        (gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ net.evalScalar Real.softplus x.ofLp)) := by
  let Wout : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -1 else 0
  let net : Ficnn (k := 1) 2 1 (fun _ ↦ 2) :=
    { firstSkip := 0, firstBias := 0, interWeight := fun _ ↦ 0,
      interSkip := fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0,
      interBias := fun _ ↦ 0, outWeight := Wout, outSkip := 0, outBias := 0 }
  have heval : ∀ x : EuclideanSpace ℝ (Fin 2),
      net.evalScalar Real.softplus x.ofLp = -Real.softplus (x.ofLp 0) := fun x ↦ by
    rw [Ficnn.evalScalar_def, Ficnn.eval_apply,
      show Fin.last 1 = (0 : Fin 1).succ from rfl, Ficnn.evalHidden_succ,
      show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, Ficnn.evalHidden_zero]
    simp [net, Wout, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨net, ?_, ?_, net.lipschitzWith_gradient_evalScalar_softplus⟩
  · intro hW; have h00 := hW.2 0 0
    simp only [net, Wout, Matrix.of_apply, Fin.isValue, ↓reduceIte] at h00; norm_num at h00
  · intro hconv
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-1)
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hineq := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y).ofLp 0 = 0 := by simp [x, y]
    dsimp only at hineq
    rw [heval, heval, heval, hmid] at hineq
    rw [show x.ofLp 0 = -1 by simp [x], show y.ofLp 0 = 1 by simp [y]] at hineq
    have hexp_pos : (0 : ℝ) < (Real.exp 1 - 1) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr zero_lt_one).ne')
    have hprod : 4 < (1 + Real.exp (-1)) * (1 + Real.exp 1) := by
      have hmul : Real.exp (-1) * Real.exp 1 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos 1]
    have hlog : 2 * Real.softplus 0 < Real.softplus (-1) + Real.softplus 1 := by
      rw [Real.softplus_zero, Real.softplus_def, Real.softplus_def,
        ← Real.log_mul (by positivity) (by positivity),
        show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by norm_num) (by linarith)
    simp only [smul_eq_mul] at hineq; linarith

end Witnesses

end Optimization
