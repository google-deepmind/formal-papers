module

public import PaperLib.NumericalAnalysis.Approximation.GridError
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Physics-Informed Neural Networks: Smoothness, Collocation Losses, and Discrete Error Metrics

This module develops foundational mathematical infrastructure for physics-informed neural networks
(PINNs) and multi-output discrete error evaluation:

1. **Smoothness (`ContDiff`) of feedforward realizations**: if a scalar activation `a : ℝ → ℝ`
   satisfies `ContDiff ℝ n a` for any `n : WithTop ℕ∞`, then `multidimAct a`, every
   `AffineLayer.eval`, `ANNChain.realize`, `ANN.realize`, `ANN.realizeAt`,
   `ANN.realizeEuclidVec`, and `ANN.realizeEuclidScalar` are `ContDiff ℝ n`. Specialized
   smoothness (`ContDiff ℝ ⊤`) is also established for `Real.tanh`-activated networks.
2. **Physics residuals and weighted PINN collocation losses**: for a differential or operator
   equation `D u = f` with boundary/initial trace operator `B_op u = φ` and optional observational
   data `(obs_x, obs_u)`, we define `physicsResidual`, `physicsLoss`, `boundaryLoss`,
   `dirichletBoundaryLoss`, `dataLoss`, `pinnLoss`, and `pinnDataLoss`, together with their
   nonnegativity, exact-zero characterizations on nonempty finite collocation grids (and explicit
   empty-grid degeneration lemmas), global optimality (`IsMinOn`) of exact solutions, Euclidean
   coordinate norm-squared expansion for multi-component ODE/PDE systems, and network-realization
   evaluation lemmas.
3. **Discrete MAE, MaxAE, and multi-output overall RMSE**: complementing
   `NumericalAnalysis.rootMeanSquareError`, we define `meanAbsError` (MAE), `maxAbsError`
   (MaxAE), and `overallRootMeanSquareError` (multi-coordinate RMSE), proving their metric axioms,
   the sharp inequality chain `meanAbsError ≤ rootMeanSquareError ≤ maxAbsError` on nonempty
   finite grids, the coordinate-squared-mean decomposition and double-sum formula for
   `overallRootMeanSquareError`, and nontrivial positive and negative witnesses.

## Main declarations

- **Smoothness of feedforward networks**:
  `NeuralNetwork.contDiff_castVec`, `NeuralNetwork.contDiff_multidimAct`,
  `NeuralNetwork.AffineLayer.contDiff_eval`, `NeuralNetwork.ANNChain.contDiff_realize`,
  `NeuralNetwork.ANN.contDiff_realize`, `NeuralNetwork.ANN.contDiff_realizeAt`,
  `NeuralNetwork.ANN.contDiff_realizeEuclidVec`,
  `NeuralNetwork.ANN.contDiff_realizeEuclidScalar`, `NeuralNetwork.contDiff_tanh`,
  `NeuralNetwork.ANN.contDiff_realize_tanh`, `NeuralNetwork.ANN.contDiff_realizeEuclidVec_tanh`,
  `NeuralNetwork.ANN.contDiff_realizeEuclidScalar_tanh`.
- **Physics residuals and PINN loss functionals**:
  `NeuralNetwork.physicsResidual`, `NeuralNetwork.physicsResidual_eq_zero_iff`,
  `NeuralNetwork.physicsResidual_eq_zero_on_iff`, `NeuralNetwork.physicsLoss`,
  `NeuralNetwork.boundaryLoss`, `NeuralNetwork.dirichletBoundaryLoss`,
  `NeuralNetwork.dataLoss`, `NeuralNetwork.pinnLoss`, `NeuralNetwork.pinnDataLoss`,
  `NeuralNetwork.physicsLoss_nonneg`, `NeuralNetwork.boundaryLoss_nonneg`,
  `NeuralNetwork.dirichletBoundaryLoss_nonneg`, `NeuralNetwork.dataLoss_nonneg`,
  `NeuralNetwork.pinnLoss_nonneg`, `NeuralNetwork.pinnDataLoss_nonneg`,
  `NeuralNetwork.physicsLoss_eq_zero_of_isEmpty`,
  `NeuralNetwork.physicsLoss_eq_zero_iff`, `NeuralNetwork.boundaryLoss_eq_zero_iff`,
  `NeuralNetwork.dirichletBoundaryLoss_eq_zero_iff`, `NeuralNetwork.dataLoss_eq_zero_iff`,
  `NeuralNetwork.pinnLoss_eq_zero_iff`, `NeuralNetwork.pinnDataLoss_eq_zero_iff`,
  `NeuralNetwork.isMinOn_pinnLoss_of_exact`, `NeuralNetwork.isMinOn_pinnDataLoss_of_exact`,
  `NeuralNetwork.physicsLoss_euclideanSpace_eq`, `NeuralNetwork.boundaryLoss_euclideanSpace_eq`.
- **Discrete MAE, MaxAE, and multi-output overall RMSE**:
  `NeuralNetwork.meanAbsError`, `NeuralNetwork.maxAbsError`,
  `NeuralNetwork.overallRootMeanSquareError`, `NeuralNetwork.meanAbsError_le_rootMeanSquareError`,
  `NeuralNetwork.rootMeanSquareError_le_maxAbsError`,
  `NeuralNetwork.overallRootMeanSquareError_sq_eq_mean_sq`,
  `NeuralNetwork.overallRootMeanSquareError_eq_sqrt_double_sum`,
  `NeuralNetwork.overallRootMeanSquareError_triangle`.
- **Non-vacuity and sharpness witnesses**:
  `NeuralNetwork.exists_exact_and_nonexact_pinnLoss`,
  `NeuralNetwork.exists_strict_error_chain_finTwo`,
  `NeuralNetwork.exists_tight_error_chain_finTwo`.

## References

* Francesco Calabrò, Gianluca Fabiani, Constantinos Siettos, *Extreme learning machine
  collocation for the numerical solution of elliptic PDEs with sharp gradients*,
  arXiv:2012.05871 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NeuralNetwork

/-! ### Smoothness (`ContDiff`) of Feedforward Neural Network Realizations -/

section Smoothness

/-- Dimension transport `castVec h` is `ContDiff ℝ k` for every regularity order `k`. -/
theorem contDiff_castVec {m n : ℕ} (h : m = n) {k : WithTop ℕ∞} :
    ContDiff ℝ k (castVec h) :=
  contDiff_pi.mpr fun i ↦ contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) (i.cast h)

/-- If `a : ℝ → ℝ` is `ContDiff ℝ k`, then its coordinatewise `d`-dimensional activation
`multidimAct a` is `ContDiff ℝ k` on `Fin d → ℝ`. -/
theorem contDiff_multidimAct {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a)
    {d : ℕ} : ContDiff ℝ k (multidimAct a (d := d)) :=
  contDiff_pi.mpr fun i ↦ ha.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)

/-- Every affine layer evaluation `L.eval` is `ContDiff ℝ k` for every regularity order `k`. -/
theorem AffineLayer.contDiff_eval {m n : ℕ} (L : AffineLayer m n) {k : WithTop ℕ∞} :
    ContDiff ℝ k L.eval := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ k fun x : Fin m → ℝ ↦ (∑ j : Fin m, L.weight i j * x j) + L.bias i
  exact (ContDiff.sum fun j _ ↦
    contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j)).add contDiff_const

/-- If `a : ℝ → ℝ` is `ContDiff ℝ k`, then every chain realization `c.realize a` is
`ContDiff ℝ k`. -/
theorem ANNChain.contDiff_realize {m n : ℕ} (c : ANNChain m n) {k : WithTop ℕ∞}
    {a : ℝ → ℝ} (ha : ContDiff ℝ k a) : ContDiff ℝ k (c.realize a) := by
  induction c with
  | single L => exact L.contDiff_eval
  | cons head tail ih =>
    exact ih.comp ((contDiff_multidimAct ha).comp head.contDiff_eval)

/-- If `a : ℝ → ℝ` is `ContDiff ℝ k`, then the network realization `Φ.realize a` is
`ContDiff ℝ k`. -/
theorem ANN.contDiff_realize (Φ : ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) : ContDiff ℝ k (Φ.realize a) :=
  Φ.chain.contDiff_realize ha

/-- If `a : ℝ → ℝ` is `ContDiff ℝ k`, then the dimension-transported realization
`Φ.realizeAt a hin hout` is `ContDiff ℝ k`. -/
theorem ANN.contDiff_realizeAt (Φ : ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n) :
    ContDiff ℝ k (Φ.realizeAt a hin hout) :=
  (contDiff_castVec hout.symm).comp ((Φ.contDiff_realize ha).comp (contDiff_castVec hin))

/-- If the activation `a : ℝ → ℝ` is `ContDiff ℝ k`, then the Euclidean vector realization
`Φ.realizeEuclidVec a hin hout` is `ContDiff ℝ k`. -/
theorem ANN.contDiff_realizeEuclidVec (Φ : ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = d) :
    ContDiff ℝ k (Φ.realizeEuclidVec a hin hout) :=
  (PiLp.contDiff_toLp (p := 2)).comp
    ((Φ.contDiff_realizeAt ha hin hout).comp (PiLp.contDiff_ofLp (p := 2)))

/-- If the activation `a : ℝ → ℝ` is `ContDiff ℝ k`, then the Euclidean scalar realization
`Φ.realizeEuclidScalar a hin hout` is `ContDiff ℝ k`. -/
theorem ANN.contDiff_realizeEuclidScalar (Φ : ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    ContDiff ℝ k (Φ.realizeEuclidScalar a hin hout) :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    ((Φ.contDiff_realizeAt ha hin hout).comp (PiLp.contDiff_ofLp (p := 2)))

/-- The real hyperbolic tangent `Real.tanh` is `ContDiff ℝ k` for every regularity order `k`
(including `k = ⊤` / `k = ∞`). -/
theorem contDiff_tanh {k : WithTop ℕ∞} : ContDiff ℝ k Real.tanh := by
  have hfun : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- Every `Real.tanh`-activated network realization `Φ.realize Real.tanh` is smooth (`C^∞`). -/
theorem ANN.contDiff_realize_tanh (Φ : ANN) {k : WithTop ℕ∞} :
    ContDiff ℝ k (Φ.realize Real.tanh) :=
  Φ.contDiff_realize contDiff_tanh

/-- Every `Real.tanh`-activated Euclidean vector realization is smooth (`C^∞`). -/
theorem ANN.contDiff_realizeEuclidVec_tanh (Φ : ANN) {k : WithTop ℕ∞} {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) :
    ContDiff ℝ k (Φ.realizeEuclidVec Real.tanh hin hout) :=
  Φ.contDiff_realizeEuclidVec contDiff_tanh hin hout

/-- Every `Real.tanh`-activated Euclidean scalar realization is smooth (`C^∞`). -/
theorem ANN.contDiff_realizeEuclidScalar_tanh (Φ : ANN) {k : WithTop ℕ∞} {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    ContDiff ℝ k (Φ.realizeEuclidScalar Real.tanh hin hout) :=
  Φ.contDiff_realizeEuclidScalar contDiff_tanh hin hout

end Smoothness

/-! ### Physics Residuals and Weighted PINN Collocation Losses -/

section PhysicsResidual

variable {X Y W : Type*} [AddGroup W]

/-- Pointwise physics residual `p(x) = D u x - f x` for an operator equation `D u = f`. -/
def physicsResidual (D : (X → Y) → X → W) (f : X → W) (u : X → Y) (x : X) : W :=
  D u x - f x

/-- Definitional expansion of `NeuralNetwork.physicsResidual`. -/
lemma physicsResidual_def (D : (X → Y) → X → W) (f : X → W) (u : X → Y) (x : X) :
    physicsResidual D f u x = D u x - f x := rfl

@[simp, grind =]
lemma physicsResidual_apply (D : (X → Y) → X → W) (f : X → W) (u : X → Y) (x : X) :
    physicsResidual D f u x = D u x - f x := rfl

/-- Pointwise vanishing of the physics residual is equivalent to solving `D u x = f x`. -/
@[grind =]
theorem physicsResidual_eq_zero_iff (D : (X → Y) → X → W) (f : X → W) (u : X → Y)
    (x : X) : physicsResidual D f u x = 0 ↔ D u x = f x :=
  sub_eq_zero

/-- Vanishing of the physics residual on a domain `Ω : Set X` is equivalent to solving `D u = f`
throughout `Ω`. -/
theorem physicsResidual_eq_zero_on_iff (D : (X → Y) → X → W) (f : X → W) (u : X → Y)
    (Ω : Set X) : (∀ x ∈ Ω, physicsResidual D f u x = 0) ↔ ∀ x ∈ Ω, D u x = f x := by
  simp only [physicsResidual_eq_zero_iff]

end PhysicsResidual

section CollocationLosses

variable {X Y W B : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup B]
variable {ι_p ι_b ι_d : Type*} [Fintype ι_p] [Fintype ι_b] [Fintype ι_d]

private lemma card_pos_real {ι : Type*} [Fintype ι] [Nonempty ι] :
    (0 : ℝ) < (Fintype.card ι : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

private lemma meanSqNorm_nonneg {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (g : ι → E) : 0 ≤ (∑ i : ι, ‖g i‖ ^ 2) / (Fintype.card ι : ℝ) :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

private lemma meanSqNorm_eq_zero_iff {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] (g : ι → E) :
    (∑ i : ι, ‖g i‖ ^ 2) / (Fintype.card ι : ℝ) = 0 ↔ ∀ i, g i = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := (card_pos_real (ι := ι)).ne'
  rw [div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero]

/-- Mean-squared physics collocation loss `(∑ i, ‖D u (pts_p i) - f (pts_p i)‖ ^ 2) / |ι_p|`.
On an empty collocation grid (`IsEmpty ι_p`), real division totalizes this loss to `0`;
meaningful residual control requires `[Nonempty ι_p]`. -/
noncomputable def physicsLoss (D : (X → Y) → X → W) (f : X → W) (pts_p : ι_p → X)
    (u : X → Y) : ℝ :=
  (∑ i : ι_p, ‖physicsResidual D f u (pts_p i)‖ ^ 2) / (Fintype.card ι_p : ℝ)

/-- Definitional expansion of `NeuralNetwork.physicsLoss`. -/
lemma physicsLoss_def (D : (X → Y) → X → W) (f : X → W) (pts_p : ι_p → X) (u : X → Y) :
    physicsLoss D f pts_p u =
      (∑ i : ι_p, ‖physicsResidual D f u (pts_p i)‖ ^ 2) / (Fintype.card ι_p : ℝ) := rfl

/-- Mean-squared boundary/initial collocation loss
`(∑ i, ‖B_op u (pts_b i) - φ (pts_b i)‖ ^ 2) / |ι_b|` for a general trace operator `B_op`.
On an empty boundary grid (`IsEmpty ι_b`), real division totalizes this loss to `0`. -/
noncomputable def boundaryLoss (B_op : (X → Y) → X → B) (φ : X → B) (pts_b : ι_b → X)
    (u : X → Y) : ℝ :=
  (∑ i : ι_b, ‖B_op u (pts_b i) - φ (pts_b i)‖ ^ 2) / (Fintype.card ι_b : ℝ)

/-- Definitional expansion of `NeuralNetwork.boundaryLoss`. -/
lemma boundaryLoss_def (B_op : (X → Y) → X → B) (φ : X → B) (pts_b : ι_b → X)
    (u : X → Y) :
    boundaryLoss B_op φ pts_b u =
      (∑ i : ι_b, ‖B_op u (pts_b i) - φ (pts_b i)‖ ^ 2) / (Fintype.card ι_b : ℝ) := rfl

/-- Dirichlet boundary loss specializing `boundaryLoss` to the identity trace operator
`B_op = id`. -/
noncomputable def dirichletBoundaryLoss [SeminormedAddCommGroup Y] (φ : X → Y)
    (pts_b : ι_b → X) (u : X → Y) : ℝ :=
  boundaryLoss id φ pts_b u

/-- Definitional expansion of `NeuralNetwork.dirichletBoundaryLoss`. -/
lemma dirichletBoundaryLoss_def [SeminormedAddCommGroup Y] (φ : X → Y)
    (pts_b : ι_b → X) (u : X → Y) :
    dirichletBoundaryLoss φ pts_b u = boundaryLoss id φ pts_b u := rfl

lemma dirichletBoundaryLoss_eq [SeminormedAddCommGroup Y] (φ : X → Y)
    (pts_b : ι_b → X) (u : X → Y) :
    dirichletBoundaryLoss φ pts_b u =
      (∑ i : ι_b, ‖u (pts_b i) - φ (pts_b i)‖ ^ 2) / (Fintype.card ι_b : ℝ) := rfl

/-- Mean-squared observational data loss `(∑ i, ‖u (obs_x i) - obs_u i‖ ^ 2) / |ι_d|`.
On an empty observation set (`IsEmpty ι_d`), real division totalizes this loss to `0`. -/
noncomputable def dataLoss [SeminormedAddCommGroup Y] (obs_x : ι_d → X) (obs_u : ι_d → Y)
    (u : X → Y) : ℝ :=
  (∑ i : ι_d, ‖u (obs_x i) - obs_u i‖ ^ 2) / (Fintype.card ι_d : ℝ)

/-- Definitional expansion of `NeuralNetwork.dataLoss`. -/
lemma dataLoss_def [SeminormedAddCommGroup Y] (obs_x : ι_d → X) (obs_u : ι_d → Y)
    (u : X → Y) :
    dataLoss obs_x obs_u u =
      (∑ i : ι_d, ‖u (obs_x i) - obs_u i‖ ^ 2) / (Fintype.card ι_d : ℝ) := rfl

/-- Weighted PINN total loss `w_p * physicsLoss + w_b * boundaryLoss` without observational data. -/
noncomputable def pinnLoss (w_p w_b : ℝ) (D : (X → Y) → X → W) (f : X → W)
    (B_op : (X → Y) → X → B) (φ : X → B) (pts_p : ι_p → X) (pts_b : ι_b → X)
    (u : X → Y) : ℝ :=
  w_p * physicsLoss D f pts_p u + w_b * boundaryLoss B_op φ pts_b u

/-- Definitional expansion of `NeuralNetwork.pinnLoss`. -/
lemma pinnLoss_def (w_p w_b : ℝ) (D : (X → Y) → X → W) (f : X → W)
    (B_op : (X → Y) → X → B) (φ : X → B) (pts_p : ι_p → X) (pts_b : ι_b → X)
    (u : X → Y) :
    pinnLoss w_p w_b D f B_op φ pts_p pts_b u =
      w_p * physicsLoss D f pts_p u + w_b * boundaryLoss B_op φ pts_b u := rfl

/-- Weighted PINN total loss incorporating an observational data-fitting term
`w_d * dataLoss obs_x obs_u u`. -/
noncomputable def pinnDataLoss [SeminormedAddCommGroup Y] (w_p w_b w_d : ℝ)
    (D : (X → Y) → X → W) (f : X → W) (B_op : (X → Y) → X → B) (φ : X → B)
    (pts_p : ι_p → X) (pts_b : ι_b → X) (obs_x : ι_d → X) (obs_u : ι_d → Y)
    (u : X → Y) : ℝ :=
  pinnLoss w_p w_b D f B_op φ pts_p pts_b u + w_d * dataLoss obs_x obs_u u

/-- Definitional expansion of `NeuralNetwork.pinnDataLoss`. -/
lemma pinnDataLoss_def [SeminormedAddCommGroup Y] (w_p w_b w_d : ℝ)
    (D : (X → Y) → X → W) (f : X → W) (B_op : (X → Y) → X → B) (φ : X → B)
    (pts_p : ι_p → X) (pts_b : ι_b → X) (obs_x : ι_d → X) (obs_u : ι_d → Y)
    (u : X → Y) :
    pinnDataLoss w_p w_b w_d D f B_op φ pts_p pts_b obs_x obs_u u =
      pinnLoss w_p w_b D f B_op φ pts_p pts_b u + w_d * dataLoss obs_x obs_u u := rfl

/-- Compatibility between `pinnDataLoss` and `pinnLoss` when the data weight vanishes. -/
@[simp, grind =]
theorem pinnDataLoss_zero_dataWeight [SeminormedAddCommGroup Y] (w_p w_b : ℝ)
    (D : (X → Y) → X → W) (f : X → W) (B_op : (X → Y) → X → B) (φ : X → B)
    (pts_p : ι_p → X) (pts_b : ι_b → X) (obs_x : ι_d → X) (obs_u : ι_d → Y)
    (u : X → Y) :
    pinnDataLoss w_p w_b 0 D f B_op φ pts_p pts_b obs_x obs_u u =
      pinnLoss w_p w_b D f B_op φ pts_p pts_b u := by
  simp [pinnDataLoss_def]

/-! #### Nonnegativity and Empty-Grid Behavior -/

/-- `physicsLoss` is always nonnegative. -/
theorem physicsLoss_nonneg (D : (X → Y) → X → W) (f : X → W) (pts_p : ι_p → X)
    (u : X → Y) : 0 ≤ physicsLoss D f pts_p u :=
  meanSqNorm_nonneg fun i ↦ physicsResidual D f u (pts_p i)

/-- `boundaryLoss` is always nonnegative. -/
theorem boundaryLoss_nonneg (B_op : (X → Y) → X → B) (φ : X → B) (pts_b : ι_b → X)
    (u : X → Y) : 0 ≤ boundaryLoss B_op φ pts_b u :=
  meanSqNorm_nonneg fun i ↦ B_op u (pts_b i) - φ (pts_b i)

/-- `dirichletBoundaryLoss` is always nonnegative. -/
theorem dirichletBoundaryLoss_nonneg [SeminormedAddCommGroup Y] (φ : X → Y)
    (pts_b : ι_b → X) (u : X → Y) : 0 ≤ dirichletBoundaryLoss φ pts_b u :=
  boundaryLoss_nonneg id φ pts_b u

/-- `dataLoss` is always nonnegative. -/
theorem dataLoss_nonneg [SeminormedAddCommGroup Y] (obs_x : ι_d → X) (obs_u : ι_d → Y)
    (u : X → Y) : 0 ≤ dataLoss obs_x obs_u u :=
  meanSqNorm_nonneg fun i ↦ u (obs_x i) - obs_u i

/-- `pinnLoss` is nonnegative whenever the physics and boundary weights are nonnegative. -/
theorem pinnLoss_nonneg {w_p w_b : ℝ} (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b)
    (D : (X → Y) → X → W) (f : X → W) (B_op : (X → Y) → X → B) (φ : X → B)
    (pts_p : ι_p → X) (pts_b : ι_b → X) (u : X → Y) :
    0 ≤ pinnLoss w_p w_b D f B_op φ pts_p pts_b u :=
  add_nonneg (mul_nonneg hwp (physicsLoss_nonneg D f pts_p u))
    (mul_nonneg hwb (boundaryLoss_nonneg B_op φ pts_b u))

/-- `pinnDataLoss` is nonnegative whenever all three weights are nonnegative. -/
theorem pinnDataLoss_nonneg [SeminormedAddCommGroup Y] {w_p w_b w_d : ℝ}
    (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwd : 0 ≤ w_d)
    (D : (X → Y) → X → W) (f : X → W) (B_op : (X → Y) → X → B) (φ : X → B)
    (pts_p : ι_p → X) (pts_b : ι_b → X) (obs_x : ι_d → X) (obs_u : ι_d → Y)
    (u : X → Y) :
    0 ≤ pinnDataLoss w_p w_b w_d D f B_op φ pts_p pts_b obs_x obs_u u :=
  add_nonneg (pinnLoss_nonneg hwp hwb D f B_op φ pts_p pts_b u)
    (mul_nonneg hwd (dataLoss_nonneg obs_x obs_u u))

/-- Degenerate totalized-division behavior: on an empty collocation index set (`IsEmpty ι_p`),
`physicsLoss` vanishes identically regardless of `D`, `f`, and `u`. -/
theorem physicsLoss_eq_zero_of_isEmpty [IsEmpty ι_p] (D : (X → Y) → X → W) (f : X → W)
    (pts_p : ι_p → X) (u : X → Y) : physicsLoss D f pts_p u = 0 := by
  simp [physicsLoss_def]

/-- Degenerate totalized-division behavior: on an empty boundary index set (`IsEmpty ι_b`),
`boundaryLoss` vanishes identically regardless of `B_op`, `φ`, and `u`. -/
theorem boundaryLoss_eq_zero_of_isEmpty [IsEmpty ι_b] (B_op : (X → Y) → X → B) (φ : X → B)
    (pts_b : ι_b → X) (u : X → Y) : boundaryLoss B_op φ pts_b u = 0 := by
  simp [boundaryLoss_def]

/-- Degenerate totalized-division behavior: on an empty observation index set (`IsEmpty ι_d`),
`dataLoss` vanishes identically regardless of `obs_u` and `u`. -/
theorem dataLoss_eq_zero_of_isEmpty [SeminormedAddCommGroup Y] [IsEmpty ι_d]
    (obs_x : ι_d → X) (obs_u : ι_d → Y) (u : X → Y) : dataLoss obs_x obs_u u = 0 := by
  simp [dataLoss_def]

/-! #### Zero-Loss Characterizations and Exact-Solution Optimality -/

/-- On a nonempty finite collocation grid with normed residual space `W`, `physicsLoss` vanishes
if and only if `u` satisfies `D u (pts_p i) = f (pts_p i)` at every collocation point. -/
theorem physicsLoss_eq_zero_iff {W' : Type*} [NormedAddCommGroup W'] [Nonempty ι_p]
    (D : (X → Y) → X → W') (f : X → W') (pts_p : ι_p → X) (u : X → Y) :
    physicsLoss D f pts_p u = 0 ↔ ∀ i, D u (pts_p i) = f (pts_p i) := by
  rw [physicsLoss_def, meanSqNorm_eq_zero_iff]
  simp only [physicsResidual_eq_zero_iff]

/-- On a nonempty finite boundary grid with normed trace space `B`, `boundaryLoss` vanishes
if and only if `B_op u (pts_b i) = φ (pts_b i)` at every boundary point. -/
theorem boundaryLoss_eq_zero_iff {B' : Type*} [NormedAddCommGroup B'] [Nonempty ι_b]
    (B_op : (X → Y) → X → B') (φ : X → B') (pts_b : ι_b → X) (u : X → Y) :
    boundaryLoss B_op φ pts_b u = 0 ↔ ∀ i, B_op u (pts_b i) = φ (pts_b i) := by
  rw [boundaryLoss_def, meanSqNorm_eq_zero_iff]
  simp only [sub_eq_zero]

/-- On a nonempty finite boundary grid with normed codomain `Y`, `dirichletBoundaryLoss` vanishes
if and only if `u (pts_b i) = φ (pts_b i)` at every boundary point. -/
theorem dirichletBoundaryLoss_eq_zero_iff [NormedAddCommGroup Y] [Nonempty ι_b]
    (φ : X → Y) (pts_b : ι_b → X) (u : X → Y) :
    dirichletBoundaryLoss φ pts_b u = 0 ↔ ∀ i, u (pts_b i) = φ (pts_b i) :=
  boundaryLoss_eq_zero_iff id φ pts_b u

/-- On a nonempty finite observation set with normed codomain `Y`, `dataLoss` vanishes if and
only if `u (obs_x i) = obs_u i` at every observation point. -/
theorem dataLoss_eq_zero_iff [NormedAddCommGroup Y] [Nonempty ι_d]
    (obs_x : ι_d → X) (obs_u : ι_d → Y) (u : X → Y) :
    dataLoss obs_x obs_u u = 0 ↔ ∀ i, u (obs_x i) = obs_u i := by
  rw [dataLoss_def, meanSqNorm_eq_zero_iff]
  simp only [sub_eq_zero]

/-- With strictly positive weights `w_p, w_b > 0` on nonempty collocation and boundary grids in
normed spaces, `pinnLoss` vanishes if and only if both the governing equation and boundary
conditions hold at all sampled points. -/
theorem pinnLoss_eq_zero_iff {W' B' : Type*} [NormedAddCommGroup W'] [NormedAddCommGroup B']
    [Nonempty ι_p] [Nonempty ι_b] {w_p w_b : ℝ} (hwp : 0 < w_p) (hwb : 0 < w_b)
    (D : (X → Y) → X → W') (f : X → W') (B_op : (X → Y) → X → B') (φ : X → B')
    (pts_p : ι_p → X) (pts_b : ι_b → X) (u : X → Y) :
    pinnLoss w_p w_b D f B_op φ pts_p pts_b u = 0 ↔
      (∀ i, D u (pts_p i) = f (pts_p i)) ∧ (∀ j, B_op u (pts_b j) = φ (pts_b j)) := by
  rw [pinnLoss_def,
    add_eq_zero_iff_of_nonneg (mul_nonneg hwp.le (physicsLoss_nonneg D f pts_p u))
      (mul_nonneg hwb.le (boundaryLoss_nonneg B_op φ pts_b u)),
    mul_eq_zero, mul_eq_zero, or_iff_right hwp.ne', or_iff_right hwb.ne',
    physicsLoss_eq_zero_iff, boundaryLoss_eq_zero_iff]

/-- With strictly positive weights `w_p, w_b, w_d > 0` on nonempty collocation, boundary, and
data grids in normed spaces, `pinnDataLoss` vanishes if and only if the governing equation,
boundary conditions, and all observations are matched exactly. -/
theorem pinnDataLoss_eq_zero_iff {W' B' : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup W']
    [NormedAddCommGroup B'] [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_d]
    {w_p w_b w_d : ℝ} (hwp : 0 < w_p) (hwb : 0 < w_b) (hwd : 0 < w_d)
    (D : (X → Y) → X → W') (f : X → W') (B_op : (X → Y) → X → B') (φ : X → B')
    (pts_p : ι_p → X) (pts_b : ι_b → X) (obs_x : ι_d → X) (obs_u : ι_d → Y)
    (u : X → Y) :
    pinnDataLoss w_p w_b w_d D f B_op φ pts_p pts_b obs_x obs_u u = 0 ↔
      (∀ i, D u (pts_p i) = f (pts_p i)) ∧
      (∀ j, B_op u (pts_b j) = φ (pts_b j)) ∧
      (∀ k, u (obs_x k) = obs_u k) := by
  rw [pinnDataLoss_def,
    add_eq_zero_iff_of_nonneg (pinnLoss_nonneg hwp.le hwb.le D f B_op φ pts_p pts_b u)
      (mul_nonneg hwd.le (dataLoss_nonneg obs_x obs_u u)),
    mul_eq_zero, or_iff_right hwd.ne', pinnLoss_eq_zero_iff hwp hwb, dataLoss_eq_zero_iff,
    and_assoc]

/-- Any function `u` satisfying `D u = f` at all collocation points has zero `physicsLoss`
(even in a seminormed space and without assuming `Nonempty ι_p`). -/
theorem physicsLoss_eq_zero_of_exact (D : (X → Y) → X → W) (f : X → W) (pts_p : ι_p → X)
    {u : X → Y} (h : ∀ i, D u (pts_p i) = f (pts_p i)) : physicsLoss D f pts_p u = 0 := by
  rw [physicsLoss_def]
  simp [physicsResidual_apply, h]

/-- Any function `u` satisfying `B_op u = φ` at all boundary points has zero `boundaryLoss`. -/
theorem boundaryLoss_eq_zero_of_exact (B_op : (X → Y) → X → B) (φ : X → B)
    (pts_b : ι_b → X) {u : X → Y} (h : ∀ j, B_op u (pts_b j) = φ (pts_b j)) :
    boundaryLoss B_op φ pts_b u = 0 := by
  rw [boundaryLoss_def]
  have h0 : ∀ j, ‖B_op u (pts_b j) - φ (pts_b j)‖ ^ 2 = 0 := fun j ↦ by simp [h j]
  simp [h0]

/-- Any function `u` matching all observations has zero `dataLoss`. -/
theorem dataLoss_eq_zero_of_exact [SeminormedAddCommGroup Y] (obs_x : ι_d → X)
    (obs_u : ι_d → Y) {u : X → Y} (h : ∀ k, u (obs_x k) = obs_u k) :
    dataLoss obs_x obs_u u = 0 := by
  rw [dataLoss_def]
  have h0 : ∀ k, ‖u (obs_x k) - obs_u k‖ ^ 2 = 0 := fun k ↦ by simp [h k]
  simp [h0]

/-- Global optimality of exact solutions for `pinnLoss`: if `0 ≤ w_p`, `0 ≤ w_b`, and `u`
satisfies the governing equation at all collocation points and boundary conditions at all
boundary points, then `u` is a global minimizer (`IsMinOn ... Set.univ`) of `pinnLoss`. -/
theorem isMinOn_pinnLoss_of_exact {w_p w_b : ℝ} (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b)
    (D : (X → Y) → X → W) (f : X → W) (B_op : (X → Y) → X → B) (φ : X → B)
    (pts_p : ι_p → X) (pts_b : ι_b → X) {u : X → Y}
    (hp : ∀ i, D u (pts_p i) = f (pts_p i)) (hb : ∀ j, B_op u (pts_b j) = φ (pts_b j)) :
    IsMinOn (pinnLoss w_p w_b D f B_op φ pts_p pts_b) Set.univ u := by
  intro v _
  have hu : pinnLoss w_p w_b D f B_op φ pts_p pts_b u = 0 := by
    rw [pinnLoss_def, physicsLoss_eq_zero_of_exact D f pts_p hp,
      boundaryLoss_eq_zero_of_exact B_op φ pts_b hb, mul_zero, mul_zero, add_zero]
  rw [hu]
  exact pinnLoss_nonneg hwp hwb D f B_op φ pts_p pts_b v

/-- Global optimality of exact solutions for `pinnDataLoss`: if `0 ≤ w_p`, `0 ≤ w_b`,
`0 ≤ w_d`, and `u` matches the governing equation, boundary conditions, and observations at
all sampled points, then `u` is a global minimizer (`IsMinOn ... Set.univ`) of `pinnDataLoss`. -/
theorem isMinOn_pinnDataLoss_of_exact [SeminormedAddCommGroup Y] {w_p w_b w_d : ℝ}
    (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwd : 0 ≤ w_d)
    (D : (X → Y) → X → W) (f : X → W) (B_op : (X → Y) → X → B) (φ : X → B)
    (pts_p : ι_p → X) (pts_b : ι_b → X) (obs_x : ι_d → X) (obs_u : ι_d → Y)
    {u : X → Y} (hp : ∀ i, D u (pts_p i) = f (pts_p i))
    (hb : ∀ j, B_op u (pts_b j) = φ (pts_b j)) (hd : ∀ k, u (obs_x k) = obs_u k) :
    IsMinOn (pinnDataLoss w_p w_b w_d D f B_op φ pts_p pts_b obs_x obs_u) Set.univ u := by
  intro v _
  have hu : pinnDataLoss w_p w_b w_d D f B_op φ pts_p pts_b obs_x obs_u u = 0 := by
    rw [pinnDataLoss_def, pinnLoss_def, physicsLoss_eq_zero_of_exact D f pts_p hp,
      boundaryLoss_eq_zero_of_exact B_op φ pts_b hb, dataLoss_eq_zero_of_exact obs_x obs_u hd]
    ring
  rw [hu]
  exact pinnDataLoss_nonneg hwp hwb hwd D f B_op φ pts_p pts_b obs_x obs_u v

/-! #### Coordinate Expansion on Euclidean Spaces and Network Evaluation Helpers -/

/-- Coordinate expansion of `physicsLoss` when the residual space is `EuclideanSpace ℝ (Fin d)`:
each squared Euclidean residual norm expands as the sum of squared coordinate residuals. -/
theorem physicsLoss_euclideanSpace_eq {d : ℕ}
    (D : (X → Y) → X → EuclideanSpace ℝ (Fin d)) (f : X → EuclideanSpace ℝ (Fin d))
    (pts_p : ι_p → X) (u : X → Y) :
    physicsLoss D f pts_p u =
      (∑ i : ι_p, ∑ j : Fin d, (D u (pts_p i) j - f (pts_p i) j) ^ 2) /
        (Fintype.card ι_p : ℝ) := by
  rw [physicsLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [physicsResidual_apply, PiLp.sub_apply]

/-- Coordinate expansion of `boundaryLoss` when the boundary trace space is
`EuclideanSpace ℝ (Fin d)`. -/
theorem boundaryLoss_euclideanSpace_eq {d : ℕ}
    (B_op : (X → Y) → X → EuclideanSpace ℝ (Fin d)) (φ : X → EuclideanSpace ℝ (Fin d))
    (pts_b : ι_b → X) (u : X → Y) :
    boundaryLoss B_op φ pts_b u =
      (∑ i : ι_b, ∑ j : Fin d, (B_op u (pts_b i) j - φ (pts_b i) j) ^ 2) /
        (Fintype.card ι_b : ℝ) := by
  rw [boundaryLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply]

/-- Evaluating `pinnLoss` on a network realization `Φ.realize a` matches the weighted sum of its
physics and boundary collocation losses. -/
@[simp]
lemma pinnLoss_realize (w_p w_b : ℝ) (Φ : ANN) (a : ℝ → ℝ)
    (D : ((Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℝ)) → (Fin Φ.inDim → ℝ) → W)
    (f : (Fin Φ.inDim → ℝ) → W)
    (B_op : ((Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℝ)) → (Fin Φ.inDim → ℝ) → B)
    (φ : (Fin Φ.inDim → ℝ) → B)
    (pts_p : ι_p → (Fin Φ.inDim → ℝ)) (pts_b : ι_b → (Fin Φ.inDim → ℝ)) :
    pinnLoss w_p w_b D f B_op φ pts_p pts_b (Φ.realize a) =
      w_p * physicsLoss D f pts_p (Φ.realize a) +
        w_b * boundaryLoss B_op φ pts_b (Φ.realize a) := rfl

/-- Evaluating `pinnLoss` on a Euclidean vector network realization `Φ.realizeEuclidVec a hin hout`
matches the weighted sum of its physics and boundary collocation losses. -/
@[simp]
lemma pinnLoss_realizeEuclidVec (w_p w_b : ℝ) (Φ : ANN) (a : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d)
    (D : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → W)
    (f : EuclideanSpace ℝ (Fin d) → W)
    (B_op : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → B)
    (φ : EuclideanSpace ℝ (Fin d) → B)
    (pts_p : ι_p → EuclideanSpace ℝ (Fin d)) (pts_b : ι_b → EuclideanSpace ℝ (Fin d)) :
    pinnLoss w_p w_b D f B_op φ pts_p pts_b (Φ.realizeEuclidVec a hin hout) =
      w_p * physicsLoss D f pts_p (Φ.realizeEuclidVec a hin hout) +
        w_b * boundaryLoss B_op φ pts_b (Φ.realizeEuclidVec a hin hout) := rfl

end CollocationLosses

/-! ### Discrete MAE, MaxAE, and Multi-Output Overall RMSE -/

section DiscreteErrors

section MeanAbsError

variable {ι : Type*} [Fintype ι]

/-- Mean absolute error `(∑ i, |u i - v i|) / |ι|` between two real-valued profiles on a finite
grid. On an empty grid (`IsEmpty ι`), real division totalizes this quantity to `0`. -/
noncomputable def meanAbsError (u v : ι → ℝ) : ℝ :=
  (∑ i : ι, |u i - v i|) / (Fintype.card ι : ℝ)

/-- Definitional expansion of `NeuralNetwork.meanAbsError`. -/
lemma meanAbsError_def (u v : ι → ℝ) :
    meanAbsError u v = (∑ i : ι, |u i - v i|) / (Fintype.card ι : ℝ) := rfl

/-- `meanAbsError` is always nonnegative. -/
theorem meanAbsError_nonneg (u v : ι → ℝ) : 0 ≤ meanAbsError u v :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

/-- Reflexivity of `meanAbsError`. -/
@[simp, grind =]
theorem meanAbsError_self (u : ι → ℝ) : meanAbsError u u = 0 := by
  simp [meanAbsError_def]

/-- Symmetry of `meanAbsError`. -/
theorem meanAbsError_comm (u v : ι → ℝ) : meanAbsError u v = meanAbsError v u := by
  rw [meanAbsError_def, meanAbsError_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (u i) (v i)

/-- Triangle inequality for `meanAbsError`. -/
theorem meanAbsError_triangle (u v w : ι → ℝ) :
    meanAbsError u w ≤ meanAbsError u v + meanAbsError v w := by
  rw [meanAbsError_def, meanAbsError_def, meanAbsError_def, ← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ abs_sub_le (u i) (v i) (w i)) (Nat.cast_nonneg _)

/-- Definiteness of `meanAbsError`: on a finite grid, `meanAbsError u v = 0` if and only if
`u = v`. -/
theorem meanAbsError_eq_zero_iff (u v : ι → ℝ) : meanAbsError u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, meanAbsError_self]⟩
  ext i
  have : Nonempty ι := ⟨i⟩
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := (card_pos_real (ι := ι)).ne'
  rw [meanAbsError_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (h i (Finset.mem_univ i)))

end MeanAbsError

section MaxAbsError

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum absolute error `max_{i ∈ ι} |u i - v i|` between two real-valued profiles on a
nonempty finite grid. -/
noncomputable def maxAbsError (u v : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |u i - v i|)

/-- Definitional expansion of `NeuralNetwork.maxAbsError`. -/
lemma maxAbsError_def (u v : ι → ℝ) :
    maxAbsError u v = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |u i - v i|) := rfl

/-- Pointwise bound: every nodal error `|u i - v i|` is at most `maxAbsError u v`. -/
theorem abs_sub_le_maxAbsError (u v : ι → ℝ) (i : ι) : |u i - v i| ≤ maxAbsError u v :=
  Finset.le_sup' (fun j ↦ |u j - v j|) (Finset.mem_univ i)

/-- Upper-bound characterization of `maxAbsError`. -/
theorem maxAbsError_le_iff (u v : ι → ℝ) {c : ℝ} :
    maxAbsError u v ≤ c ↔ ∀ i, |u i - v i| ≤ c := by
  rw [maxAbsError_def, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_const]

/-- `maxAbsError` is always nonnegative. -/
theorem maxAbsError_nonneg (u v : ι → ℝ) : 0 ≤ maxAbsError u v := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (abs_nonneg _).trans (abs_sub_le_maxAbsError u v i₀)

/-- Reflexivity of `maxAbsError`. -/
@[simp, grind =]
theorem maxAbsError_self (u : ι → ℝ) : maxAbsError u u = 0 := by
  simp [maxAbsError_def]

/-- Symmetry of `maxAbsError`. -/
theorem maxAbsError_comm (u v : ι → ℝ) : maxAbsError u v = maxAbsError v u := by
  rw [maxAbsError_def, maxAbsError_def]
  congr 1
  ext i
  exact abs_sub_comm (u i) (v i)

/-- Triangle inequality for `maxAbsError`. -/
theorem maxAbsError_triangle (u v w : ι → ℝ) :
    maxAbsError u w ≤ maxAbsError u v + maxAbsError v w :=
  (maxAbsError_le_iff u w).mpr fun i ↦
    (abs_sub_le (u i) (v i) (w i)).trans
      (add_le_add (abs_sub_le_maxAbsError u v i) (abs_sub_le_maxAbsError v w i))

/-- Definiteness of `maxAbsError`: `maxAbsError u v = 0` if and only if `u = v`. -/
theorem maxAbsError_eq_zero_iff (u v : ι → ℝ) : maxAbsError u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, maxAbsError_self]⟩
  ext i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (h ▸ abs_sub_le_maxAbsError u v i))

/-! #### Fundamental Sharp Inequality Chain: MAE ≤ RMSE ≤ MaxAE -/

/-- Cauchy–Schwarz / Jensen comparison on a nonempty finite grid:
`meanAbsError u v ≤ NumericalAnalysis.rootMeanSquareError u v`. -/
theorem meanAbsError_le_rootMeanSquareError (u v : ι → ℝ) :
    meanAbsError u v ≤ NumericalAnalysis.rootMeanSquareError u v := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := card_pos_real (ι := ι)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ))
    (fun i : ι ↦ |u i - v i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have hsq : meanAbsError u v ^ 2 ≤ NumericalAnalysis.rootMeanSquareError u v ^ 2 := by
    rw [meanAbsError_def, div_pow, NumericalAnalysis.rootMeanSquareError_sq]
    rw [div_le_div_iff₀ (sq_pos_of_pos hcard) hcard]
    nlinarith
  nlinarith [meanAbsError_nonneg u v, NumericalAnalysis.rootMeanSquareError_nonneg u v]

/-- Uniform comparison on a nonempty finite grid:
`NumericalAnalysis.rootMeanSquareError u v ≤ maxAbsError u v`. -/
theorem rootMeanSquareError_le_maxAbsError (u v : ι → ℝ) :
    NumericalAnalysis.rootMeanSquareError u v ≤ maxAbsError u v :=
  NumericalAnalysis.rootMeanSquareError_le_sup u v

end MaxAbsError

section OverallRootMeanSquareError

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Multi-coordinate overall root mean square error across grid points `ι` and output coordinates
`κ`, defined as `NumericalAnalysis.rootMeanSquareError` on the product grid `ι × κ`. -/
noncomputable def overallRootMeanSquareError (u v : ι → κ → ℝ) : ℝ :=
  NumericalAnalysis.rootMeanSquareError (Function.uncurry u) (Function.uncurry v)

/-- Definitional expansion of `NeuralNetwork.overallRootMeanSquareError`. -/
lemma overallRootMeanSquareError_def (u v : ι → κ → ℝ) :
    overallRootMeanSquareError u v =
      NumericalAnalysis.rootMeanSquareError (Function.uncurry u) (Function.uncurry v) := rfl

/-- `overallRootMeanSquareError` is always nonnegative. -/
theorem overallRootMeanSquareError_nonneg (u v : ι → κ → ℝ) :
    0 ≤ overallRootMeanSquareError u v :=
  NumericalAnalysis.rootMeanSquareError_nonneg _ _

/-- Reflexivity of `overallRootMeanSquareError`. -/
@[simp, grind =]
theorem overallRootMeanSquareError_self (u : ι → κ → ℝ) :
    overallRootMeanSquareError u u = 0 :=
  NumericalAnalysis.rootMeanSquareError_self _

/-- Symmetry of `overallRootMeanSquareError`. -/
theorem overallRootMeanSquareError_comm (u v : ι → κ → ℝ) :
    overallRootMeanSquareError u v = overallRootMeanSquareError v u :=
  NumericalAnalysis.rootMeanSquareError_comm _ _

/-- Triangle inequality for `overallRootMeanSquareError`. -/
theorem overallRootMeanSquareError_triangle (u v w : ι → κ → ℝ) :
    overallRootMeanSquareError u w ≤
      overallRootMeanSquareError u v + overallRootMeanSquareError v w :=
  NumericalAnalysis.rootMeanSquareError_triangle _ _ _

/-- Definiteness of `overallRootMeanSquareError`: it vanishes if and only if `u = v`. -/
theorem overallRootMeanSquareError_eq_zero_iff (u v : ι → κ → ℝ) :
    overallRootMeanSquareError u v = 0 ↔ u = v := by
  rw [overallRootMeanSquareError_def, NumericalAnalysis.rootMeanSquareError_eq_zero_iff]
  exact ⟨fun h ↦ by ext i j; exact congrFun h (i, j), fun h ↦ by rw [h]⟩

/-- Double-sum formula for `overallRootMeanSquareError`:
`√((∑ i, ∑ j, (u i j - v i j) ^ 2) / ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)))`. -/
theorem overallRootMeanSquareError_eq_sqrt_double_sum (u v : ι → κ → ℝ) :
    overallRootMeanSquareError u v =
      Real.sqrt ((∑ i : ι, ∑ j : κ, (u i j - v i j) ^ 2) /
        ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))) := by
  rw [overallRootMeanSquareError_def, NumericalAnalysis.rootMeanSquareError_def,
    Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  rfl

/-- Coordinatewise squared-RMSE decomposition on finite grids `ι` and `κ`: the squared overall
RMSE is the arithmetic mean of the squared per-coordinate RMSEs. -/
theorem overallRootMeanSquareError_sq_eq_mean_sq
    (u v : ι → κ → ℝ) :
    overallRootMeanSquareError u v ^ 2 =
      (∑ j : κ, NumericalAnalysis.rootMeanSquareError (fun i ↦ u i j) (fun i ↦ v i j) ^ 2) /
        (Fintype.card κ : ℝ) := by
  rw [overallRootMeanSquareError_def, NumericalAnalysis.rootMeanSquareError_sq,
    Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type_right]
  simp_rw [NumericalAnalysis.rootMeanSquareError_sq]
  rw [← Finset.sum_div, div_div, mul_comm (Fintype.card ι : ℝ) (Fintype.card κ : ℝ)]
  rfl

end OverallRootMeanSquareError

end DiscreteErrors

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def zeroProfile : Fin 2 → ℝ := fun _ ↦ 0

private def unitProfile : Fin 2 → ℝ := fun _ ↦ 1

private def stepProfile : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2

/-- Non-vacuity positive and negative witness for `pinnLoss`: on `X = Y = W = B = ℝ` with a
2-point collocation grid and 2-point boundary grid, the exact solution `u(x) = x` achieves zero
`pinnLoss` and is a global minimizer, whereas `v(x) = x + 1` has strictly positive `pinnLoss`. -/
theorem exists_exact_and_nonexact_pinnLoss :
    ∃ (D : (ℝ → ℝ) → ℝ → ℝ) (f : ℝ → ℝ) (B_op : (ℝ → ℝ) → ℝ → ℝ)
      (φ : ℝ → ℝ) (pts_p pts_b : Fin 2 → ℝ) (u_exact u_bad : ℝ → ℝ),
      pinnLoss 1 1 D f B_op φ pts_p pts_b u_exact = 0 ∧
      IsMinOn (pinnLoss 1 1 D f B_op φ pts_p pts_b) Set.univ u_exact ∧
      0 < pinnLoss 1 1 D f B_op φ pts_p pts_b u_bad := by
  refine ⟨id, id, id, id, fun i ↦ (i : ℝ), fun i ↦ (i : ℝ), id,
    fun x ↦ x + 1, ?_, ?_, ?_⟩
  · exact (pinnLoss_eq_zero_iff (by norm_num) (by norm_num) _ _ _ _ _ _ _).mpr
      ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact isMinOn_pinnLoss_of_exact (by norm_num) (by norm_num) _ _ _ _ _ _
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rw [pinnLoss_def, physicsLoss_def, boundaryLoss_def]
    simp only [physicsResidual_apply, id_eq, Fin.sum_univ_two, Fintype.card_fin]
    norm_num

/-- Sharpness witness on `Fin 2`: for the non-uniform error profile `(0, 2)`, both inequalities
in `meanAbsError < rootMeanSquareError < maxAbsError` are strict (`1 < √2 < 2`). -/
theorem exists_strict_error_chain_finTwo :
    ∃ u v : Fin 2 → ℝ,
      meanAbsError u v < NumericalAnalysis.rootMeanSquareError u v ∧
      NumericalAnalysis.rootMeanSquareError u v < maxAbsError u v := by
  have hmae : meanAbsError stepProfile zeroProfile = 1 := by
    rw [meanAbsError_def, Fin.sum_univ_two]
    norm_num [stepProfile, zeroProfile]
  have hrmse : NumericalAnalysis.rootMeanSquareError stepProfile zeroProfile = Real.sqrt 2 := by
    rw [NumericalAnalysis.rootMeanSquareError_def, Fin.sum_univ_two]
    norm_num [stepProfile, zeroProfile]
  have hmax : maxAbsError stepProfile zeroProfile = 2 := by
    refine le_antisymm ((maxAbsError_le_iff _ _).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num [stepProfile, zeroProfile]
    · calc (2 : ℝ) = |stepProfile 1 - zeroProfile 1| := by norm_num [stepProfile, zeroProfile]
        _ ≤ maxAbsError stepProfile zeroProfile := abs_sub_le_maxAbsError _ _ 1
  refine ⟨stepProfile, zeroProfile, ?_, ?_⟩
  · rw [hmae, hrmse]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [hrmse, hmax]
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

/-- Tightness witness on `Fin 2`: for the uniform unit error profile `(1, 1)`, both inequalities
in `meanAbsError ≤ rootMeanSquareError ≤ maxAbsError` hold with equality (`1 = 1 = 1`). -/
theorem exists_tight_error_chain_finTwo :
    ∃ u v : Fin 2 → ℝ,
      meanAbsError u v = 1 ∧
      NumericalAnalysis.rootMeanSquareError u v = 1 ∧
      maxAbsError u v = 1 := by
  refine ⟨unitProfile, zeroProfile, ?_, ?_, ?_⟩
  · rw [meanAbsError_def, Fin.sum_univ_two]
    norm_num [unitProfile, zeroProfile]
  · rw [NumericalAnalysis.rootMeanSquareError_def, Fin.sum_univ_two]
    norm_num [unitProfile, zeroProfile]
  · refine le_antisymm ((maxAbsError_le_iff _ _).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num [unitProfile, zeroProfile]
    · calc (1 : ℝ) = |unitProfile 0 - zeroProfile 0| := by norm_num [unitProfile, zeroProfile]
        _ ≤ maxAbsError unitProfile zeroProfile := abs_sub_le_maxAbsError _ _ 0

end Witnesses

end NeuralNetwork
