module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Kolmogorov–Arnold Edge-Activation Layers and Deep Chains

This module develops the foundational algebraic and analytic calculus of unscaled and scaled
residual Kolmogorov–Arnold network (KAN) layers and dimension-typed multi-layer chains over
finite-dimensional real coordinate spaces `Fin d → ℝ` and Euclidean spaces
`EuclideanSpace ℝ (Fin d)`:

1. **Unscaled edge-activation layers (`PaperLib.NeuralNetwork.KANLayer`)**: real vector space
   structure on univariate edge families `ϕ_{j,i} : ℝ → ℝ`, coordinate and Euclidean layer
   evaluations, edge activation matrices `A_Φ(x)`, the row-sum identity `A_Φ(x) *ᵥ 1 = Φ(x)`, and
   `Continuous` / `ContDiff` transfer theorems.
2. **Scaled residual edge layers (`PaperLib.NeuralNetwork.ScaledKANLayer`)**: multiplicative
   edge-scaling matrices `M`, residual base-weight matrices `W`, scaled edge-evaluation matrices
   `M ⊙ A_Φ(x)`, the matrix-before-row-sum identity
   `(M ⊙ A_Φ(x)) *ᵥ 1 + W *ᵥ σ(x) = Φ^*_{M,W,σ}(x)`, unscaled reduction when `M = 1` and `W = 0`,
   `ℝ`-linearity in `(M, W)`, and the post-summation non-commutativity theorem
   (`not_forall_postSumScale_eq_eval`, plus its `(2, 5)` specialization).
3. **Hyperbolic-tangent clamping and deep chains (`PaperLib.NeuralNetwork.tanhVec`,
   `PaperLib.NeuralNetwork.KANChain`)**: inductive multi-layer chains indexed by `(dIn, dOut, hs)`,
   associative serial composition `KANChain.comp`, unconstrained and intermediate `tanh`-clamped
   forward propagation (`eval`, `evalTanh`, `evalEuclid`, `evalTanhEuclid`), strict containment of
   every hidden-layer state in `(-1, 1)^d ⊆ [-1, 1]^d`, unbounded final-layer surjectivity
   `exists_kanChain_evalTanh_eq` whenever `hs.getLastD dIn ≥ 1` (and vanishing when `= 0`), exact
   realization of Kolmogorov–Arnold two-layer multivariate superpositions via
   `kanSuperpositionChain`, arbitrary-depth `Continuous` and `ContDiff ℝ r` preservation (including
   `σ = Real.tanh`), and concrete positive and negative benchmark witnesses on `Fin 2`.

## Main definitions

* `PaperLib.NeuralNetwork.KANLayer`, `PaperLib.NeuralNetwork.KANLayer.eval`,
  `PaperLib.NeuralNetwork.KANLayer.evalEuclid`, `PaperLib.NeuralNetwork.KANLayer.actMatrix`,
  `PaperLib.NeuralNetwork.KANLayer.HasContinuous`, `PaperLib.NeuralNetwork.KANLayer.HasContDiff`
* `PaperLib.NeuralNetwork.ScaledKANLayer`, `PaperLib.NeuralNetwork.ScaledKANLayer.toKANLayer`,
  `PaperLib.NeuralNetwork.KANLayer.toScaledKANLayer`,
  `PaperLib.NeuralNetwork.ScaledKANLayer.scaledAct`,
  `PaperLib.NeuralNetwork.ScaledKANLayer.scaledMatrix`,
  `PaperLib.NeuralNetwork.ScaledKANLayer.eval`,
  `PaperLib.NeuralNetwork.ScaledKANLayer.evalEuclid`,
  `PaperLib.NeuralNetwork.ScaledKANLayer.paramEvalLinearMap`,
  `PaperLib.NeuralNetwork.ScaledKANLayer.HasContinuous`,
  `PaperLib.NeuralNetwork.ScaledKANLayer.HasContDiff`
* `PaperLib.NeuralNetwork.tanhVec`
* `PaperLib.NeuralNetwork.KANChain`, `PaperLib.NeuralNetwork.KANChain.depth`,
  `PaperLib.NeuralNetwork.KANChain.archDims`, `PaperLib.NeuralNetwork.KANChain.castHidden`,
  `PaperLib.NeuralNetwork.KANChain.comp`, `PaperLib.NeuralNetwork.KANChain.eval`,
  `PaperLib.NeuralNetwork.KANChain.evalEuclid`, `PaperLib.NeuralNetwork.KANChain.evalTanh`,
  `PaperLib.NeuralNetwork.KANChain.evalTanhEuclid`, `PaperLib.NeuralNetwork.KANChain.hiddenAct`,
  `PaperLib.NeuralNetwork.KANChain.HasContinuous`, `PaperLib.NeuralNetwork.KANChain.HasContDiff`
* `PaperLib.NeuralNetwork.kanSuperpositionChain`

## Main results

* `PaperLib.NeuralNetwork.KANLayer.actMatrix_mulVec_one`
* `PaperLib.NeuralNetwork.ScaledKANLayer.scaledMatrix_mulVec_one_add_baseWeight_mulVec`,
  `PaperLib.NeuralNetwork.ScaledKANLayer.eval_eq_toKANLayer_eval`
* `PaperLib.NeuralNetwork.not_forall_postSumScale_eq_eval`,
  `PaperLib.NeuralNetwork.not_forall_postSumScale_eq_eval_two_five`
* `PaperLib.NeuralNetwork.abs_tanhVec_lt_one`, `PaperLib.NeuralNetwork.tanhVec_mem_Ioo`,
  `PaperLib.NeuralNetwork.tanhVec_mem_Icc`, `PaperLib.NeuralNetwork.continuous_tanhVec`,
  `PaperLib.NeuralNetwork.contDiff_tanhVec`
* `PaperLib.NeuralNetwork.KANChain.comp_heq_assoc`, `PaperLib.NeuralNetwork.KANChain.comp_assoc`,
  `PaperLib.NeuralNetwork.KANChain.hiddenAct_mem_Ioo`,
  `PaperLib.NeuralNetwork.KANChain.hiddenAct_mem_Icc`,
  `PaperLib.NeuralNetwork.KANChain.evalTanh_eq_zero_of_getLastD_eq_zero`
* `PaperLib.NeuralNetwork.exists_kanChain_evalTanh_eq`,
  `PaperLib.NeuralNetwork.exists_kanChain_evalTanhEuclid_eq`,
  `PaperLib.NeuralNetwork.kanSuperpositionChain_eval`,
  `PaperLib.NeuralNetwork.exists_smooth_kanChain_finTwo`,
  `PaperLib.NeuralNetwork.exists_continuous_not_contDiff_kanChain_finTwo`,
  `PaperLib.NeuralNetwork.exists_not_continuous_kanChain_finTwo`

## References

* Z. Liu, M. Tegmark, P. Ma, W. Matusik, and Y. Wang, *Kolmogorov–Arnold Networks Meet Science*,
  Physical Review X (2025), `doi:10.1103/4t7t-v19l`.
* G. G. Lorentz, M. von Golitschek, and Y. Makovoz,
  *Constructive Approximation: Advanced Problems*, Springer-Verlag, Berlin, 1996,
  `doi:10.1007/978-3-642-60932-9`.
* C. de Boor, *A Practical Guide to Splines*, Springer-Verlag, New York, 1978,
  `doi:10.1007/978-1-4612-6333-3`.
* A. Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica (1999),
  `doi:10.1017/s0962492900002919`.
* Yanpeng Gong, Yida He, Yue Mei, Xiaoying Zhuang, Fei Qin, et al., *Physics-Informed
  Kolmogorov-Arnold Networks for multi-material elasticity problems in electronic packaging*,
  arXiv:2508.16999 (2025) (source licensed under CC BY 4.0).

## Tags

Kolmogorov–Arnold network, KAN, edge activation, residual layer, deep chain, superposition, tanh
-/

public section

namespace PaperLib.NeuralNetwork

private lemma contDiff_real_tanh {r : WithTop ℕ∞} : ContDiff ℝ r Real.tanh := by
  have hfun : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma continuous_real_tanh : Continuous Real.tanh :=
  (contDiff_real_tanh (r := (0 : WithTop ℕ∞))).continuous

/-! ### 1. Unscaled Edge-Activation Layers -/

/-- An unscaled Kolmogorov–Arnold network layer mapping `ℝ^nIn` to `ℝ^nOut` via univariate edge
activations `edgeAct j i : ℝ → ℝ` on each directed edge `i → j`. -/
@[ext]
structure KANLayer (nIn nOut : ℕ) where
  /-- Univariate activation function `ϕ_{j,i} : ℝ → ℝ` on edge `i → j`. -/
  edgeAct : Fin nOut → Fin nIn → ℝ → ℝ

namespace KANLayer

section AlgebraAndEval

variable {nIn nOut : ℕ}

/-- Zero unscaled KAN layer with identically zero edge activations. -/
instance instZero : Zero (KANLayer nIn nOut) := ⟨⟨0⟩⟩

/-- Default inhabited instance on `KANLayer` given by the zero layer. -/
instance instInhabited : Inhabited (KANLayer nIn nOut) := ⟨0⟩

/-- Pointwise sum of two unscaled KAN layers. -/
instance instAdd : Add (KANLayer nIn nOut) := ⟨fun L₁ L₂ ↦ ⟨L₁.edgeAct + L₂.edgeAct⟩⟩

/-- Pointwise negation of an unscaled KAN layer. -/
instance instNeg : Neg (KANLayer nIn nOut) := ⟨fun L ↦ ⟨-L.edgeAct⟩⟩

/-- Pointwise difference of two unscaled KAN layers. -/
instance instSub : Sub (KANLayer nIn nOut) := ⟨fun L₁ L₂ ↦ ⟨L₁.edgeAct - L₂.edgeAct⟩⟩

/-- Pointwise scalar multiplication of an unscaled KAN layer by any scalar acting on `ℝ`. -/
instance instSMul {R : Type*} [SMul R ℝ] : SMul R (KANLayer nIn nOut) :=
  ⟨fun c L ↦ ⟨c • L.edgeAct⟩⟩

@[simp, grind =] lemma zero_edgeAct (j : Fin nOut) (i : Fin nIn) (t : ℝ) :
    (0 : KANLayer nIn nOut).edgeAct j i t = 0 := rfl

@[simp, grind =] lemma add_edgeAct (L₁ L₂ : KANLayer nIn nOut) (j : Fin nOut) (i : Fin nIn)
    (t : ℝ) : (L₁ + L₂).edgeAct j i t = L₁.edgeAct j i t + L₂.edgeAct j i t := rfl

@[simp, grind =] lemma neg_edgeAct (L : KANLayer nIn nOut) : (-L).edgeAct = -L.edgeAct := rfl

@[simp, grind =] lemma sub_edgeAct (L₁ L₂ : KANLayer nIn nOut) :
    (L₁ - L₂).edgeAct = L₁.edgeAct - L₂.edgeAct := rfl

@[simp, grind =] lemma smul_edgeAct {R : Type*} [SMul R ℝ] (c : R) (L : KANLayer nIn nOut) :
    (c • L).edgeAct = c • L.edgeAct := rfl

/-- Injectivity of the `KANLayer.edgeAct` projection. -/
lemma edgeAct_injective :
    Function.Injective (KANLayer.edgeAct (nIn := nIn) (nOut := nOut)) :=
  fun _ _ h ↦ KANLayer.ext h

/-- Additive commutative group structure on `KANLayer nIn nOut` induced from its edge-activation
family. -/
instance instAddCommGroup : AddCommGroup (KANLayer nIn nOut) :=
  edgeAct_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `KANLayer nIn nOut`. -/
instance instModuleReal : Module ℝ (KANLayer nIn nOut) :=
  edgeAct_injective.module ℝ ⟨⟨KANLayer.edgeAct, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Nontriviality of `KANLayer nIn nOut` whenever both widths are positive. -/
instance instNontrivial [NeZero nIn] [NeZero nOut] : Nontrivial (KANLayer nIn nOut) := by
  refine ⟨0, ⟨fun _ _ _ ↦ 1⟩, fun h ↦ ?_⟩
  have h01 : (0 : ℝ) = 1 :=
    congr_fun (congr_fun (congr_fun (congrArg KANLayer.edgeAct h) 0) 0) 0
  norm_num at h01

/-- Coordinate forward evaluation `(Φ(x))_j = ∑ i, ϕ_{j,i}(x_i)` of an unscaled KAN layer. -/
@[expose] def eval (L : KANLayer nIn nOut) (x : Fin nIn → ℝ) : Fin nOut → ℝ :=
  fun j ↦ ∑ i, L.edgeAct j i (x i)

lemma eval_def (L : KANLayer nIn nOut) (x : Fin nIn → ℝ) :
    L.eval x = fun j ↦ ∑ i, L.edgeAct j i (x i) := rfl

@[simp, grind =] lemma eval_apply (L : KANLayer nIn nOut) (x : Fin nIn → ℝ) (j : Fin nOut) :
    L.eval x j = ∑ i, L.edgeAct j i (x i) := rfl

@[simp, grind =] lemma eval_zero (x : Fin nIn → ℝ) : (0 : KANLayer nIn nOut).eval x = 0 := by
  ext j; simp

@[simp, grind =] lemma eval_add (L₁ L₂ : KANLayer nIn nOut) (x : Fin nIn → ℝ) :
    (L₁ + L₂).eval x = L₁.eval x + L₂.eval x := by ext j; simp [Finset.sum_add_distrib]

@[simp, grind =] lemma eval_neg (L : KANLayer nIn nOut) (x : Fin nIn → ℝ) :
    (-L).eval x = -L.eval x := by ext j; simp [Finset.sum_neg_distrib]

@[simp, grind =] lemma eval_sub (L₁ L₂ : KANLayer nIn nOut) (x : Fin nIn → ℝ) :
    (L₁ - L₂).eval x = L₁.eval x - L₂.eval x := by ext j; simp [Finset.sum_sub_distrib]

@[simp, grind =] lemma eval_smul (c : ℝ) (L : KANLayer nIn nOut) (x : Fin nIn → ℝ) :
    (c • L).eval x = c • L.eval x := by ext j; simp [Finset.mul_sum]

/-- Euclidean `L²` forward evaluation of an unscaled KAN layer. -/
@[expose] def evalEuclid (L : KANLayer nIn nOut) (x : EuclideanSpace ℝ (Fin nIn)) :
    EuclideanSpace ℝ (Fin nOut) := WithLp.toLp 2 (L.eval x.ofLp)

lemma evalEuclid_def (L : KANLayer nIn nOut) (x : EuclideanSpace ℝ (Fin nIn)) :
    L.evalEuclid x = WithLp.toLp 2 (L.eval x.ofLp) := rfl

@[simp, grind =] lemma evalEuclid_ofLp (L : KANLayer nIn nOut) (x : EuclideanSpace ℝ (Fin nIn)) :
    (L.evalEuclid x).ofLp = L.eval x.ofLp := rfl

@[simp, grind =] lemma evalEuclid_apply (L : KANLayer nIn nOut)
    (x : EuclideanSpace ℝ (Fin nIn)) (j : Fin nOut) :
    L.evalEuclid x j = ∑ i, L.edgeAct j i (x i) := rfl

@[simp, grind =] lemma evalEuclid_zero (x : EuclideanSpace ℝ (Fin nIn)) :
    (0 : KANLayer nIn nOut).evalEuclid x = 0 := by ext j; simp

@[simp, grind =] lemma evalEuclid_add (L₁ L₂ : KANLayer nIn nOut)
    (x : EuclideanSpace ℝ (Fin nIn)) :
    (L₁ + L₂).evalEuclid x = L₁.evalEuclid x + L₂.evalEuclid x := by
  ext j; simp [Finset.sum_add_distrib]

@[simp, grind =] lemma evalEuclid_neg (L : KANLayer nIn nOut)
    (x : EuclideanSpace ℝ (Fin nIn)) :
    (-L).evalEuclid x = -L.evalEuclid x := by
  ext j; simp [Finset.sum_neg_distrib]

@[simp, grind =] lemma evalEuclid_sub (L₁ L₂ : KANLayer nIn nOut)
    (x : EuclideanSpace ℝ (Fin nIn)) :
    (L₁ - L₂).evalEuclid x = L₁.evalEuclid x - L₂.evalEuclid x := by
  ext j; simp [Finset.sum_sub_distrib]

@[simp, grind =] lemma evalEuclid_smul (c : ℝ) (L : KANLayer nIn nOut)
    (x : EuclideanSpace ℝ (Fin nIn)) :
    (c • L).evalEuclid x = c • L.evalEuclid x := by
  ext j; simp [Finset.mul_sum]

/-- Edge-evaluation matrix `A_Φ(x) = [ϕ_{j,i}(x_i)]` of an unscaled KAN layer at `x`. -/
@[expose] def actMatrix (L : KANLayer nIn nOut) (x : Fin nIn → ℝ) :
    Matrix (Fin nOut) (Fin nIn) ℝ :=
  Matrix.of fun j i ↦ L.edgeAct j i (x i)

lemma actMatrix_def (L : KANLayer nIn nOut) (x : Fin nIn → ℝ) :
    L.actMatrix x = Matrix.of fun j i ↦ L.edgeAct j i (x i) := rfl

@[simp, grind =] lemma actMatrix_apply (L : KANLayer nIn nOut) (x : Fin nIn → ℝ)
    (j : Fin nOut) (i : Fin nIn) : L.actMatrix x j i = L.edgeAct j i (x i) := rfl

@[simp, grind =] lemma actMatrix_zero (x : Fin nIn → ℝ) :
    (0 : KANLayer nIn nOut).actMatrix x = 0 := by ext; simp

@[simp, grind =] lemma actMatrix_add (L₁ L₂ : KANLayer nIn nOut) (x : Fin nIn → ℝ) :
    (L₁ + L₂).actMatrix x = L₁.actMatrix x + L₂.actMatrix x := by ext j i; simp

@[simp, grind =] lemma actMatrix_smul (c : ℝ) (L : KANLayer nIn nOut) (x : Fin nIn → ℝ) :
    (c • L).actMatrix x = c • L.actMatrix x := by ext j i; simp

/-- Row-sum identity `A_Φ(x) *ᵥ 1 = Φ(x)` expressing unscaled KAN layer evaluation as
matrix–vector multiplication of `actMatrix` against the all-ones vector. -/
@[simp, grind =] theorem actMatrix_mulVec_one (L : KANLayer nIn nOut) (x : Fin nIn → ℝ) :
    (L.actMatrix x).mulVec (fun _ ↦ 1) = L.eval x := by ext j; simp [Matrix.mulVec, dotProduct]

/-- Continuity predicate asserting that every univariate edge activation in `L` is continuous. -/
@[expose] def HasContinuous (L : KANLayer nIn nOut) : Prop := ∀ j i, Continuous (L.edgeAct j i)

lemma hasContinuous_def (L : KANLayer nIn nOut) :
    L.HasContinuous = ∀ j i, Continuous (L.edgeAct j i) := rfl

@[grind =] lemma hasContinuous_iff (L : KANLayer nIn nOut) :
    L.HasContinuous ↔ ∀ j i, Continuous (L.edgeAct j i) := Iff.rfl

/-- `C^r` smoothness predicate asserting that every edge activation in `L` is `ContDiff ℝ r`. -/
@[expose] def HasContDiff (r : WithTop ℕ∞) (L : KANLayer nIn nOut) : Prop :=
  ∀ j i, ContDiff ℝ r (L.edgeAct j i)

lemma hasContDiff_def (r : WithTop ℕ∞) (L : KANLayer nIn nOut) :
    L.HasContDiff r = ∀ j i, ContDiff ℝ r (L.edgeAct j i) := rfl

@[grind =] lemma hasContDiff_iff (r : WithTop ℕ∞) (L : KANLayer nIn nOut) :
    L.HasContDiff r ↔ ∀ j i, ContDiff ℝ r (L.edgeAct j i) := Iff.rfl

/-- Every `C^r` KAN layer has continuous edge activations. -/
theorem HasContDiff.hasContinuous {r : WithTop ℕ∞} {L : KANLayer nIn nOut}
    (hL : L.HasContDiff r) : L.HasContinuous := fun j i ↦ (hL j i).continuous

/-- If every edge activation of `L` is `ContDiff ℝ r`, then `L.eval` is `ContDiff ℝ r`. -/
theorem HasContDiff.contDiff_eval {r : WithTop ℕ∞} {L : KANLayer nIn nOut}
    (hL : L.HasContDiff r) : ContDiff ℝ r L.eval := by
  refine contDiff_pi.mpr fun j ↦ ?_
  change ContDiff ℝ r fun x : Fin nIn → ℝ ↦ ∑ i : Fin nIn, L.edgeAct j i (x i)
  exact ContDiff.sum fun i _ ↦ (hL j i).comp (contDiff_apply ℝ (fun _ : Fin nIn ↦ ℝ) i)

/-- If every edge activation of `L` is `ContDiff ℝ r`, then `L.evalEuclid` is `ContDiff ℝ r`. -/
theorem HasContDiff.contDiff_evalEuclid {r : WithTop ℕ∞} {L : KANLayer nIn nOut}
    (hL : L.HasContDiff r) : ContDiff ℝ r L.evalEuclid :=
  (PiLp.contDiff_toLp (p := 2)).comp (hL.contDiff_eval.comp (PiLp.contDiff_ofLp (p := 2)))

/-- If every edge activation of `L` is continuous, then `L.eval` is continuous. -/
theorem HasContinuous.continuous_eval {L : KANLayer nIn nOut} (hL : L.HasContinuous) :
    Continuous L.eval :=
  (HasContDiff.contDiff_eval (r := 0) fun j i ↦ contDiff_zero.mpr (hL j i)).continuous

/-- If every edge activation of `L` is continuous, then `L.evalEuclid` is continuous. -/
theorem HasContinuous.continuous_evalEuclid {L : KANLayer nIn nOut} (hL : L.HasContinuous) :
    Continuous L.evalEuclid :=
  (PiLp.continuous_toLp 2 _).comp (hL.continuous_eval.comp (PiLp.continuous_ofLp 2 _))

end AlgebraAndEval

end KANLayer

/-! ### 2. Scaled Residual Edge-Activation Layers -/

/-- A scaled residual Kolmogorov–Arnold network layer from `ℝ^nIn` to `ℝ^nOut`, combining
univariate edge activations `edgeAct j i : ℝ → ℝ`, multiplicative edge-scaling matrix `scale`, and
residual linear-pathway weight matrix `baseWeight`. -/
@[ext]
structure ScaledKANLayer (nIn nOut : ℕ) where
  /-- Univariate edge activation `ϕ_{j,i} : ℝ → ℝ` on edge `i → j`. -/
  edgeAct : Fin nOut → Fin nIn → ℝ → ℝ
  /-- Multiplicative scaling matrix `M = [m_{j,i}] ∈ ℝ^{nOut × nIn}`. -/
  scale : Matrix (Fin nOut) (Fin nIn) ℝ
  /-- Residual base-activation weight matrix `W = [w_{j,i}] ∈ ℝ^{nOut × nIn}`. -/
  baseWeight : Matrix (Fin nOut) (Fin nIn) ℝ

namespace KANLayer

/-- Canonical embedding of an unscaled `KANLayer` as a `ScaledKANLayer` with all-ones scaling
matrix and zero residual base weights. -/
@[expose] def toScaledKANLayer {nIn nOut : ℕ} (L : KANLayer nIn nOut) :
    ScaledKANLayer nIn nOut :=
  ⟨L.edgeAct, Matrix.of (fun _ _ ↦ 1), 0⟩

lemma toScaledKANLayer_def {nIn nOut : ℕ} (L : KANLayer nIn nOut) :
    L.toScaledKANLayer = ⟨L.edgeAct, Matrix.of (fun _ _ ↦ 1), 0⟩ := rfl

@[simp, grind =] lemma toScaledKANLayer_edgeAct {nIn nOut : ℕ} (L : KANLayer nIn nOut) :
    L.toScaledKANLayer.edgeAct = L.edgeAct := rfl

@[simp, grind =] lemma toScaledKANLayer_scale {nIn nOut : ℕ} (L : KANLayer nIn nOut)
    (j : Fin nOut) (i : Fin nIn) : L.toScaledKANLayer.scale j i = 1 := rfl

@[simp, grind =] lemma toScaledKANLayer_baseWeight {nIn nOut : ℕ} (L : KANLayer nIn nOut) :
    L.toScaledKANLayer.baseWeight = 0 := rfl

end KANLayer

namespace ScaledKANLayer

section BasicAndRegularity

variable {nIn nOut : ℕ}

/-- Zero scaled residual KAN layer with zero edge maps, zero scales, and zero residual weights. -/
instance instZero : Zero (ScaledKANLayer nIn nOut) := ⟨⟨0, 0, 0⟩⟩

/-- Default inhabited instance on `ScaledKANLayer` given by the zero layer. -/
instance instInhabited : Inhabited (ScaledKANLayer nIn nOut) := ⟨0⟩

@[simp, grind =] lemma zero_edgeAct (j : Fin nOut) (i : Fin nIn) (t : ℝ) :
    (0 : ScaledKANLayer nIn nOut).edgeAct j i t = 0 := rfl

@[simp, grind =] lemma zero_scale : (0 : ScaledKANLayer nIn nOut).scale = 0 := rfl

@[simp, grind =] lemma zero_baseWeight : (0 : ScaledKANLayer nIn nOut).baseWeight = 0 := rfl

/-- Nontriviality of `ScaledKANLayer nIn nOut` whenever both widths are positive. -/
instance instNontrivial [NeZero nIn] [NeZero nOut] : Nontrivial (ScaledKANLayer nIn nOut) := by
  refine ⟨0, ⟨0, Matrix.of (fun _ _ ↦ 1), 0⟩, fun h ↦ ?_⟩
  have h01 : (0 : ℝ) = 1 := congr_fun (congr_fun (congrArg ScaledKANLayer.scale h) 0) 0
  norm_num at h01

/-- Underlying unscaled `KANLayer` obtained by forgetting `scale` and `baseWeight`. -/
@[expose] def toKANLayer (L : ScaledKANLayer nIn nOut) : KANLayer nIn nOut := ⟨L.edgeAct⟩

lemma toKANLayer_def (L : ScaledKANLayer nIn nOut) : L.toKANLayer = ⟨L.edgeAct⟩ := rfl

@[simp, grind =] lemma toKANLayer_edgeAct (L : ScaledKANLayer nIn nOut) :
    L.toKANLayer.edgeAct = L.edgeAct := rfl

/-- Scaled univariate edge activation `ϕ^*_{j,i}(t) = m_{j,i} * ϕ_{j,i}(t)`. -/
@[expose] def scaledAct (L : ScaledKANLayer nIn nOut) (j : Fin nOut) (i : Fin nIn)
    (t : ℝ) : ℝ :=
  L.scale j i * L.edgeAct j i t

lemma scaledAct_def (L : ScaledKANLayer nIn nOut) (j : Fin nOut) (i : Fin nIn) :
    L.scaledAct j i = fun t ↦ L.scale j i * L.edgeAct j i t := rfl

@[simp, grind =] lemma scaledAct_apply (L : ScaledKANLayer nIn nOut) (j : Fin nOut)
    (i : Fin nIn) (t : ℝ) : L.scaledAct j i t = L.scale j i * L.edgeAct j i t := rfl

/-- Scaled edge-evaluation matrix `A^*_{Φ,M}(x) = [m_{j,i} * ϕ_{j,i}(x_i)]`. -/
@[expose] def scaledMatrix (L : ScaledKANLayer nIn nOut) (x : Fin nIn → ℝ) :
    Matrix (Fin nOut) (Fin nIn) ℝ := Matrix.of fun j i ↦ L.scale j i * L.edgeAct j i (x i)

lemma scaledMatrix_def (L : ScaledKANLayer nIn nOut) (x : Fin nIn → ℝ) :
    L.scaledMatrix x = Matrix.of fun j i ↦ L.scale j i * L.edgeAct j i (x i) := rfl

@[simp, grind =] lemma scaledMatrix_apply (L : ScaledKANLayer nIn nOut) (x : Fin nIn → ℝ)
    (j : Fin nOut) (i : Fin nIn) : L.scaledMatrix x j i = L.scale j i * L.edgeAct j i (x i) := rfl

/-- Entrywise (Hadamard) factorization `A^*_{Φ,M}(x)_{j,i} = M_{j,i} * A_Φ(x)_{j,i}`. -/
theorem scaledMatrix_eq_entrywise (L : ScaledKANLayer nIn nOut) (x : Fin nIn → ℝ) :
    L.scaledMatrix x = Matrix.of fun j i ↦ L.scale j i * L.toKANLayer.actMatrix x j i := rfl

/-- Coordinate forward evaluation
`(Φ^*_{M,W,σ}(x))_j = (∑ i, m_{j,i} ϕ_{j,i}(x_i)) + ∑ i, w_{j,i} σ(x_i)`
of a scaled residual KAN layer with residual base activation `σ : ℝ → ℝ`. -/
@[expose] def eval (σ : ℝ → ℝ) (L : ScaledKANLayer nIn nOut) (x : Fin nIn → ℝ) : Fin nOut → ℝ :=
  fun j ↦ (∑ i, L.scale j i * L.edgeAct j i (x i)) + ∑ i, L.baseWeight j i * σ (x i)

lemma eval_def (σ : ℝ → ℝ) (L : ScaledKANLayer nIn nOut) (x : Fin nIn → ℝ) :
    L.eval σ x =
      fun j ↦ (∑ i, L.scale j i * L.edgeAct j i (x i)) + ∑ i, L.baseWeight j i * σ (x i) := rfl

@[simp, grind =] lemma eval_apply (σ : ℝ → ℝ) (L : ScaledKANLayer nIn nOut) (x : Fin nIn → ℝ)
    (j : Fin nOut) : L.eval σ x j =
      (∑ i, L.scale j i * L.edgeAct j i (x i)) + ∑ i, L.baseWeight j i * σ (x i) := rfl

@[simp, grind =] lemma eval_zero (σ : ℝ → ℝ) (x : Fin nIn → ℝ) :
    (0 : ScaledKANLayer nIn nOut).eval σ x = 0 := by ext j; simp

/-- Euclidean `L²` forward evaluation of a scaled residual KAN layer. -/
@[expose] def evalEuclid (σ : ℝ → ℝ) (L : ScaledKANLayer nIn nOut)
    (x : EuclideanSpace ℝ (Fin nIn)) : EuclideanSpace ℝ (Fin nOut) :=
  WithLp.toLp 2 (L.eval σ x.ofLp)

lemma evalEuclid_def (σ : ℝ → ℝ) (L : ScaledKANLayer nIn nOut)
    (x : EuclideanSpace ℝ (Fin nIn)) : L.evalEuclid σ x = WithLp.toLp 2 (L.eval σ x.ofLp) := rfl

@[simp, grind =] lemma evalEuclid_ofLp (σ : ℝ → ℝ) (L : ScaledKANLayer nIn nOut)
    (x : EuclideanSpace ℝ (Fin nIn)) : (L.evalEuclid σ x).ofLp = L.eval σ x.ofLp := rfl

@[simp, grind =] lemma evalEuclid_apply (σ : ℝ → ℝ) (L : ScaledKANLayer nIn nOut)
    (x : EuclideanSpace ℝ (Fin nIn)) (j : Fin nOut) : L.evalEuclid σ x j =
      (∑ i, L.scale j i * L.edgeAct j i (x i)) + ∑ i, L.baseWeight j i * σ (x i) := rfl

/-- Exact matrix-before-row-sum identity `(M ⊙ A_Φ(x)) *ᵥ 1 + W *ᵥ σ(x) = Φ^*_{M,W,σ}(x)`. -/
@[simp] theorem scaledMatrix_mulVec_one_add_baseWeight_mulVec (σ : ℝ → ℝ)
    (L : ScaledKANLayer nIn nOut) (x : Fin nIn → ℝ) :
    (L.scaledMatrix x).mulVec (fun _ ↦ 1) + L.baseWeight.mulVec (fun i ↦ σ (x i)) =
      L.eval σ x := by ext j; simp [Matrix.mulVec, dotProduct]

/-- When `scale` is the all-ones matrix and `baseWeight = 0`, `ScaledKANLayer.eval` reduces to
`KANLayer.eval` regardless of the base activation `σ`. -/
theorem eval_eq_toKANLayer_eval (σ : ℝ → ℝ) (L : ScaledKANLayer nIn nOut)
    (hscale : L.scale = Matrix.of (fun _ _ ↦ 1)) (hbase : L.baseWeight = 0) (x : Fin nIn → ℝ) :
    L.eval σ x = L.toKANLayer.eval x := by ext j; simp [hscale, hbase]

/-- Zero scaling and zero residual weight matrices produce zero output for arbitrary edge maps. -/
@[simp, grind =] theorem eval_zero_params (σ : ℝ → ℝ) (edgeAct : Fin nOut → Fin nIn → ℝ → ℝ)
    (x : Fin nIn → ℝ) : (⟨edgeAct, 0, 0⟩ : ScaledKANLayer nIn nOut).eval σ x = 0 := by
  ext j; simp

/-- Additivity of `ScaledKANLayer.eval` with respect to `(scale, baseWeight)`. -/
theorem eval_add_params (σ : ℝ → ℝ) (edgeAct : Fin nOut → Fin nIn → ℝ → ℝ)
    (M₁ M₂ W₁ W₂ : Matrix (Fin nOut) (Fin nIn) ℝ) (x : Fin nIn → ℝ) :
    (⟨edgeAct, M₁ + M₂, W₁ + W₂⟩ : ScaledKANLayer nIn nOut).eval σ x =
      (⟨edgeAct, M₁, W₁⟩ : ScaledKANLayer nIn nOut).eval σ x +
        (⟨edgeAct, M₂, W₂⟩ : ScaledKANLayer nIn nOut).eval σ x := by
  ext j
  simp only [eval_apply, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  abel

/-- Scalar homogeneity of `ScaledKANLayer.eval` with respect to `(scale, baseWeight)`. -/
theorem eval_smul_params (σ : ℝ → ℝ) (edgeAct : Fin nOut → Fin nIn → ℝ → ℝ) (c : ℝ)
    (M W : Matrix (Fin nOut) (Fin nIn) ℝ) (x : Fin nIn → ℝ) :
    (⟨edgeAct, c • M, c • W⟩ : ScaledKANLayer nIn nOut).eval σ x =
      c • (⟨edgeAct, M, W⟩ : ScaledKANLayer nIn nOut).eval σ x := by
  ext j
  simp only [eval_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, mul_add]

/-- Bundled `ℝ`-linear map `(M, W) ↦ Φ^*_{M,W,σ}(x)` for fixed edge maps, `σ`, and `x`. -/
@[expose] def paramEvalLinearMap (edgeAct : Fin nOut → Fin nIn → ℝ → ℝ) (σ : ℝ → ℝ)
    (x : Fin nIn → ℝ) :
    (Matrix (Fin nOut) (Fin nIn) ℝ × Matrix (Fin nOut) (Fin nIn) ℝ) →ₗ[ℝ] (Fin nOut → ℝ) where
  toFun MW := (⟨edgeAct, MW.1, MW.2⟩ : ScaledKANLayer nIn nOut).eval σ x
  map_add' MW₁ MW₂ := eval_add_params σ edgeAct MW₁.1 MW₂.1 MW₁.2 MW₂.2 x
  map_smul' c MW := by simpa using eval_smul_params σ edgeAct c MW.1 MW.2 x

@[simp, grind =] lemma paramEvalLinearMap_apply (edgeAct : Fin nOut → Fin nIn → ℝ → ℝ)
    (σ : ℝ → ℝ) (x : Fin nIn → ℝ)
    (MW : Matrix (Fin nOut) (Fin nIn) ℝ × Matrix (Fin nOut) (Fin nIn) ℝ) :
    paramEvalLinearMap edgeAct σ x MW =
      (⟨edgeAct, MW.1, MW.2⟩ : ScaledKANLayer nIn nOut).eval σ x := rfl

/-- Continuity predicate asserting that every univariate edge activation in `L` is continuous. -/
@[expose] def HasContinuous (L : ScaledKANLayer nIn nOut) : Prop :=
  ∀ j i, Continuous (L.edgeAct j i)

lemma hasContinuous_def (L : ScaledKANLayer nIn nOut) :
    L.HasContinuous = ∀ j i, Continuous (L.edgeAct j i) := rfl

@[grind =] lemma hasContinuous_iff (L : ScaledKANLayer nIn nOut) :
    L.HasContinuous ↔ ∀ j i, Continuous (L.edgeAct j i) := Iff.rfl

/-- `L.toKANLayer` has continuous edge activations if and only if `L` does. -/
@[grind =] lemma toKANLayer_hasContinuous_iff (L : ScaledKANLayer nIn nOut) :
    L.toKANLayer.HasContinuous ↔ L.HasContinuous := Iff.rfl

/-- `C^r` smoothness predicate asserting that every edge activation in `L` is `ContDiff ℝ r`. -/
@[expose] def HasContDiff (r : WithTop ℕ∞) (L : ScaledKANLayer nIn nOut) : Prop :=
  ∀ j i, ContDiff ℝ r (L.edgeAct j i)

lemma hasContDiff_def (r : WithTop ℕ∞) (L : ScaledKANLayer nIn nOut) :
    L.HasContDiff r = ∀ j i, ContDiff ℝ r (L.edgeAct j i) := rfl

@[grind =] lemma hasContDiff_iff (r : WithTop ℕ∞) (L : ScaledKANLayer nIn nOut) :
    L.HasContDiff r ↔ ∀ j i, ContDiff ℝ r (L.edgeAct j i) := Iff.rfl

/-- `L.toKANLayer` is `C^r`-smooth if and only if `L` is. -/
@[grind =] lemma toKANLayer_hasContDiff_iff (r : WithTop ℕ∞) (L : ScaledKANLayer nIn nOut) :
    L.toKANLayer.HasContDiff r ↔ L.HasContDiff r := Iff.rfl

/-- Every `C^r` scaled KAN layer has continuous edge activations. -/
theorem HasContDiff.hasContinuous {r : WithTop ℕ∞} {L : ScaledKANLayer nIn nOut}
    (hL : L.HasContDiff r) : L.HasContinuous := fun j i ↦ (hL j i).continuous

/-- If every edge activation of `L` and `σ` are `ContDiff ℝ r`, then `L.eval σ` is
`ContDiff ℝ r`. -/
theorem HasContDiff.contDiff_eval {r : WithTop ℕ∞} {L : ScaledKANLayer nIn nOut} {σ : ℝ → ℝ}
    (hL : L.HasContDiff r) (hσ : ContDiff ℝ r σ) : ContDiff ℝ r (L.eval σ) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  change ContDiff ℝ r fun x : Fin nIn → ℝ ↦
    (∑ i : Fin nIn, L.scale j i * L.edgeAct j i (x i)) +
      ∑ i : Fin nIn, L.baseWeight j i * σ (x i)
  exact (ContDiff.sum fun i _ ↦
      contDiff_const.mul ((hL j i).comp (contDiff_apply ℝ (fun _ : Fin nIn ↦ ℝ) i))).add
    (ContDiff.sum fun i _ ↦
      contDiff_const.mul (hσ.comp (contDiff_apply ℝ (fun _ : Fin nIn ↦ ℝ) i)))

/-- If every edge activation of `L` and `σ` are `ContDiff ℝ r`, then `L.evalEuclid σ` is
`ContDiff ℝ r`. -/
theorem HasContDiff.contDiff_evalEuclid {r : WithTop ℕ∞} {L : ScaledKANLayer nIn nOut}
    {σ : ℝ → ℝ} (hL : L.HasContDiff r) (hσ : ContDiff ℝ r σ) :
    ContDiff ℝ r (L.evalEuclid σ) :=
  (PiLp.contDiff_toLp (p := 2)).comp ((hL.contDiff_eval hσ).comp (PiLp.contDiff_ofLp (p := 2)))

/-- If every edge activation of `L` is `ContDiff ℝ r`, then `L.eval Real.tanh` is
`ContDiff ℝ r`. -/
theorem HasContDiff.contDiff_eval_tanh {r : WithTop ℕ∞} {L : ScaledKANLayer nIn nOut}
    (hL : L.HasContDiff r) : ContDiff ℝ r (L.eval Real.tanh) :=
  hL.contDiff_eval contDiff_real_tanh

/-- If every edge activation of `L` and `σ` are continuous, then `L.eval σ` is continuous. -/
theorem HasContinuous.continuous_eval {L : ScaledKANLayer nIn nOut} {σ : ℝ → ℝ}
    (hL : L.HasContinuous) (hσ : Continuous σ) : Continuous (L.eval σ) :=
  (HasContDiff.contDiff_eval (r := 0) (fun j i ↦ contDiff_zero.mpr (hL j i))
    (contDiff_zero.mpr hσ)).continuous

/-- If every edge activation of `L` and `σ` are continuous, then `L.evalEuclid σ` is continuous. -/
theorem HasContinuous.continuous_evalEuclid {L : ScaledKANLayer nIn nOut} {σ : ℝ → ℝ}
    (hL : L.HasContinuous) (hσ : Continuous σ) : Continuous (L.evalEuclid σ) :=
  (PiLp.continuous_toLp 2 _).comp ((hL.continuous_eval hσ).comp (PiLp.continuous_ofLp 2 _))

end BasicAndRegularity

end ScaledKANLayer

namespace KANLayer

@[simp, grind =] lemma toScaledKANLayer_toKANLayer {nIn nOut : ℕ} (L : KANLayer nIn nOut) :
    L.toScaledKANLayer.toKANLayer = L := rfl

/-- Evaluating `L.toScaledKANLayer` recovers `L.eval` for every base activation `σ`. -/
@[simp, grind =] theorem toScaledKANLayer_eval {nIn nOut : ℕ} (σ : ℝ → ℝ)
    (L : KANLayer nIn nOut) (x : Fin nIn → ℝ) : L.toScaledKANLayer.eval σ x = L.eval x :=
  ScaledKANLayer.eval_eq_toKANLayer_eval σ L.toScaledKANLayer rfl rfl x

end KANLayer

/-! ### 3. Non-Commutativity of Hadamard Edge Scaling with Row Summation -/

/-- Whenever `2 ≤ nIn` and `1 ≤ nOut`, Hadamard edge scaling does not factor through row
summation: there exists a `ScaledKANLayer nIn nOut` with `baseWeight = 0` and identity edge
activations such that no post-summation vector `s : Fin nOut → ℝ` satisfies
`(fun j ↦ s j * L.toKANLayer.eval x j) = L.eval σ x` for all `x`. -/
theorem not_forall_postSumScale_eq_eval {nIn nOut : ℕ} (hnIn : 2 ≤ nIn) (hnOut : 1 ≤ nOut)
    (σ : ℝ → ℝ) :
    ∃ L : ScaledKANLayer nIn nOut,
      L.baseWeight = 0 ∧ L.edgeAct = (fun _ _ ↦ id) ∧
        ¬ ∃ s : Fin nOut → ℝ, ∀ x : Fin nIn → ℝ,
          (fun j ↦ s j * L.toKANLayer.eval x j) = L.eval σ x := by
  let i₀ : Fin nIn := ⟨0, by omega⟩
  let i₁ : Fin nIn := ⟨1, by omega⟩
  let j₀ : Fin nOut := ⟨0, by omega⟩
  have hi₀₁ : i₁ ≠ i₀ := fun h ↦ by have hv : (1 : ℕ) = 0 := congrArg Fin.val h; omega
  let L : ScaledKANLayer nIn nOut :=
    ⟨fun _ _ ↦ id, Matrix.of fun j i ↦
      if j = j₀ then (if i = i₀ then 1 else if i = i₁ then 2 else 0) else 0, 0⟩
  refine ⟨L, rfl, rfl, fun ⟨s, hs⟩ ↦ ?_⟩
  let e₀ : Fin nIn → ℝ := fun i ↦ if i = i₀ then 1 else 0
  let e₁ : Fin nIn → ℝ := fun i ↦ if i = i₁ then 1 else 0
  have h₀ : s j₀ * L.toKANLayer.eval e₀ j₀ = L.eval σ e₀ j₀ := congr_fun (hs e₀) j₀
  have h₁ : s j₀ * L.toKANLayer.eval e₁ j₀ = L.eval σ e₁ j₀ := congr_fun (hs e₁) j₀
  have heval₀ : L.toKANLayer.eval e₀ j₀ = 1 := by simp [KANLayer.eval_apply, L, e₀]
  have heval₁ : L.toKANLayer.eval e₁ j₀ = 1 := by simp [KANLayer.eval_apply, L, e₁]
  have hscaled₀ : L.eval σ e₀ j₀ = 1 := by simp [ScaledKANLayer.eval_apply, L, e₀]
  have hscaled₁ : L.eval σ e₁ j₀ = 2 := by simp [ScaledKANLayer.eval_apply, L, e₁, hi₀₁]
  rw [heval₀, mul_one, hscaled₀] at h₀
  rw [heval₁, mul_one, hscaled₁] at h₁
  linarith

/-- Concrete `(nIn, nOut) = (2, 5)` specialization of `not_forall_postSumScale_eq_eval`. -/
theorem not_forall_postSumScale_eq_eval_two_five (σ : ℝ → ℝ) :
    ∃ L : ScaledKANLayer 2 5,
      L.baseWeight = 0 ∧ L.edgeAct = (fun _ _ ↦ id) ∧
        ¬ ∃ s : Fin 5 → ℝ, ∀ x : Fin 2 → ℝ,
          (fun j ↦ s j * L.toKANLayer.eval x j) = L.eval σ x :=
  not_forall_postSumScale_eq_eval (by omega) (by omega) σ

/-! ### 4. Coordinatewise Hyperbolic-Tangent Clamping -/

/-- Coordinatewise hyperbolic-tangent map `v ↦ (tanh (v j))_j` on `Fin d → ℝ`, used to clamp
intermediate KAN hidden activations into `(-1, 1)^d`. -/
@[expose] noncomputable def tanhVec {d : ℕ} (v : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ Real.tanh (v j)

lemma tanhVec_def {d : ℕ} (v : Fin d → ℝ) : tanhVec v = fun j ↦ Real.tanh (v j) := rfl

@[simp, grind =] lemma tanhVec_apply {d : ℕ} (v : Fin d → ℝ) (j : Fin d) :
    tanhVec v j = Real.tanh (v j) := rfl

@[simp, grind =] lemma tanhVec_zero {d : ℕ} : tanhVec (0 : Fin d → ℝ) = 0 := by ext j; simp

@[simp, grind =] lemma tanhVec_neg {d : ℕ} (v : Fin d → ℝ) : tanhVec (-v) = -tanhVec v := by
  ext j; simp [Real.tanh_neg]

/-- Every coordinate of `tanhVec v` is strictly greater than `-1`. -/
theorem neg_one_lt_tanhVec {d : ℕ} (v : Fin d → ℝ) (j : Fin d) : -1 < tanhVec v j :=
  Real.neg_one_lt_tanh (v j)

/-- Every coordinate of `tanhVec v` is strictly less than `1`. -/
theorem tanhVec_lt_one {d : ℕ} (v : Fin d → ℝ) (j : Fin d) : tanhVec v j < 1 :=
  Real.tanh_lt_one (v j)

/-- Every coordinate of `tanhVec v` has absolute value strictly less than `1`. -/
theorem abs_tanhVec_lt_one {d : ℕ} (v : Fin d → ℝ) (j : Fin d) : |tanhVec v j| < 1 :=
  abs_lt.mpr ⟨neg_one_lt_tanhVec v j, tanhVec_lt_one v j⟩

/-- Every coordinate of `tanhVec v` lies strictly inside `(-1, 1)`. -/
theorem tanhVec_mem_Ioo {d : ℕ} (v : Fin d → ℝ) (j : Fin d) :
    tanhVec v j ∈ Set.Ioo (-1 : ℝ) 1 := ⟨neg_one_lt_tanhVec v j, tanhVec_lt_one v j⟩

/-- Every coordinate of `tanhVec v` lies in the closed unit interval `[-1, 1]`. -/
theorem tanhVec_mem_Icc {d : ℕ} (v : Fin d → ℝ) (j : Fin d) :
    tanhVec v j ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self (tanhVec_mem_Ioo v j)

/-- Coordinatewise `tanhVec` is continuous on `Fin d → ℝ`. -/
theorem continuous_tanhVec {d : ℕ} : Continuous (tanhVec (d := d)) :=
  continuous_pi fun j ↦ continuous_real_tanh.comp (continuous_apply j)

/-- Coordinatewise `tanhVec` is `ContDiff ℝ r` for every regularity order `r` (including `⊤`). -/
theorem contDiff_tanhVec {d : ℕ} {r : WithTop ℕ∞} : ContDiff ℝ r (tanhVec (d := d)) :=
  contDiff_pi.mpr fun j ↦ contDiff_real_tanh.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j)

/-! ### 5. Dimension-Typed Multi-Layer KAN Chains -/

/-- A dimension-typed multi-layer Kolmogorov–Arnold network chain with input width `dIn`, output
width `dOut`, and hidden-layer width list `hs : List ℕ`, representing the architecture
`dIn :: (hs ++ [dOut])`. -/
inductive KANChain : ℕ → ℕ → List ℕ → Type
  /-- Single-layer KAN chain of architecture `[dIn, dOut]` with no hidden layers. -/
  | single {dIn dOut : ℕ} (layer : ScaledKANLayer dIn dOut) : KANChain dIn dOut []
  /-- Prepending a hidden transition `layer : ScaledKANLayer dIn dMid` before a chain
  `rest : KANChain dMid dOut hs`. -/
  | cons {dIn dMid dOut : ℕ} {hs : List ℕ} (layer : ScaledKANLayer dIn dMid)
      (rest : KANChain dMid dOut hs) : KANChain dIn dOut (dMid :: hs)

namespace KANChain

section StructureAndComp

/-- Number of scaled residual layers (depth `L ≥ 1`) in a `KANChain`. -/
@[expose] def depth {dIn dOut : ℕ} {hs : List ℕ} : KANChain dIn dOut hs → ℕ
  | single _ => 1
  | cons _ rest => rest.depth + 1

@[simp, grind =] lemma depth_single {dIn dOut : ℕ} (L : ScaledKANLayer dIn dOut) :
    (single L).depth = 1 := rfl

@[simp, grind =] lemma depth_cons {dIn dMid dOut : ℕ} {hs : List ℕ} (L : ScaledKANLayer dIn dMid)
    (rest : KANChain dMid dOut hs) : (cons L rest).depth = rest.depth + 1 := rfl

/-- The depth of a `KANChain dIn dOut hs` equals `hs.length + 1`. -/
theorem depth_eq_length_add_one {dIn dOut : ℕ} {hs : List ℕ} (C : KANChain dIn dOut hs) :
    C.depth = hs.length + 1 := by
  induction C with
  | single _ => rfl
  | cons _ _ ih => simp [ih]

/-- Every `KANChain` has depth at least `1`. -/
theorem one_le_depth {dIn dOut : ℕ} {hs : List ℕ} (C : KANChain dIn dOut hs) : 1 ≤ C.depth := by
  rw [C.depth_eq_length_add_one]; omega

/-- Every `KANChain` has strictly positive depth. -/
theorem depth_pos {dIn dOut : ℕ} {hs : List ℕ} (C : KANChain dIn dOut hs) : 0 < C.depth :=
  C.one_le_depth

/-- Full layer-width list `[d_0, d_1, ..., d_L] = dIn :: (hs ++ [dOut])` of a `KANChain`. -/
@[expose] def archDims {dIn dOut : ℕ} {hs : List ℕ} (_ : KANChain dIn dOut hs) : List ℕ :=
  dIn :: (hs ++ [dOut])

lemma archDims_def {dIn dOut : ℕ} {hs : List ℕ} (C : KANChain dIn dOut hs) :
    C.archDims = dIn :: (hs ++ [dOut]) := rfl

@[simp, grind =] lemma archDims_single {dIn dOut : ℕ} (L : ScaledKANLayer dIn dOut) :
    (single L).archDims = [dIn, dOut] := rfl

@[simp, grind =] lemma archDims_cons {dIn dMid dOut : ℕ} {hs : List ℕ}
    (L : ScaledKANLayer dIn dMid) (rest : KANChain dMid dOut hs) :
    (cons L rest).archDims = dIn :: rest.archDims := rfl

@[simp, grind =] lemma length_archDims {dIn dOut : ℕ} {hs : List ℕ} (C : KANChain dIn dOut hs) :
    C.archDims.length = C.depth + 1 := by simp [archDims, C.depth_eq_length_add_one]

/-- Canonical zero chain for any architecture `(dIn, dOut, hs)`. -/
@[expose] def zeroChain (dIn dOut : ℕ) : (hs : List ℕ) → KANChain dIn dOut hs
  | [] => single 0
  | dMid :: hs => cons 0 (zeroChain dMid dOut hs)

/-- Zero instance on `KANChain dIn dOut hs`. -/
instance instZero {dIn dOut : ℕ} {hs : List ℕ} : Zero (KANChain dIn dOut hs) :=
  ⟨zeroChain dIn dOut hs⟩

/-- Inhabited instance on `KANChain dIn dOut hs`. -/
instance instInhabited {dIn dOut : ℕ} {hs : List ℕ} : Inhabited (KANChain dIn dOut hs) := ⟨0⟩

/-- Transport a `KANChain` along an equality `h : hs = hs'` of hidden-width lists. -/
@[expose] def castHidden {dIn dOut : ℕ} {hs hs' : List ℕ} (h : hs = hs')
    (C : KANChain dIn dOut hs) : KANChain dIn dOut hs' := h ▸ C

@[simp, grind =] lemma castHidden_rfl {dIn dOut : ℕ} {hs : List ℕ} (C : KANChain dIn dOut hs) :
    C.castHidden rfl = C := rfl

@[simp, grind =] lemma castHidden_castHidden {dIn dOut : ℕ} {hs hs' hs'' : List ℕ}
    (h₁ : hs = hs') (h₂ : hs' = hs'') (C : KANChain dIn dOut hs) :
    (C.castHidden h₁).castHidden h₂ = C.castHidden (h₁.trans h₂) := by subst h₁; subst h₂; rfl

@[simp, grind =] lemma depth_castHidden {dIn dOut : ℕ} {hs hs' : List ℕ} (h : hs = hs')
    (C : KANChain dIn dOut hs) : (C.castHidden h).depth = C.depth := by subst h; rfl

private lemma castHidden_heq {dIn dOut : ℕ} {hs hs' : List ℕ} (h : hs = hs')
    (C : KANChain dIn dOut hs) : HEq (C.castHidden h) C := by subst h; rfl

private lemma cons_heq {dIn dMid dOut : ℕ} {hs₁ hs₂ : List ℕ} (h : hs₁ = hs₂)
    (L : ScaledKANLayer dIn dMid) {r₁ : KANChain dMid dOut hs₁}
    {r₂ : KANChain dMid dOut hs₂} (hr : HEq r₁ r₂) : HEq (cons L r₁) (cons L r₂) := by
  subst h; cases eq_of_heq hr; rfl

/-- Associative serial composition `C₂.comp C₁` of `C₂ : KANChain dMid dOut hs₂` after
`C₁ : KANChain dIn dMid hs₁`, yielding a chain of hidden-width list `hs₁ ++ dMid :: hs₂`. -/
@[expose] def comp {dIn dMid dOut : ℕ} {hs₁ hs₂ : List ℕ} (C₂ : KANChain dMid dOut hs₂) :
    KANChain dIn dMid hs₁ → KANChain dIn dOut (hs₁ ++ dMid :: hs₂)
  | single L => cons L C₂
  | cons L rest => cons L (C₂.comp rest)

@[simp, grind =] lemma comp_single {dIn dMid dOut : ℕ} {hs₂ : List ℕ}
    (C₂ : KANChain dMid dOut hs₂) (L : ScaledKANLayer dIn dMid) :
    C₂.comp (single L) = cons L C₂ := rfl

@[simp, grind =] lemma comp_cons {dIn d₁ dMid dOut : ℕ} {hs₁ hs₂ : List ℕ}
    (C₂ : KANChain dMid dOut hs₂) (L : ScaledKANLayer dIn d₁) (rest : KANChain d₁ dMid hs₁) :
    C₂.comp (cons L rest) = cons L (C₂.comp rest) := rfl

/-- Depth of a serial chain composition is the sum of the constituent depths. -/
@[simp, grind =] theorem depth_comp {dIn dMid dOut : ℕ} {hs₁ hs₂ : List ℕ}
    (C₂ : KANChain dMid dOut hs₂) (C₁ : KANChain dIn dMid hs₁) :
    (C₂.comp C₁).depth = C₁.depth + C₂.depth := by
  induction C₁ with
  | single _ => simp [Nat.add_comm]
  | cons _ _ ih => simp [ih, Nat.add_right_comm]

/-- Heterogeneous associativity of `KANChain.comp` across `List.append_assoc`. -/
theorem comp_heq_assoc {d₀ d₁ d₂ d₃ : ℕ} {hs₁ hs₂ hs₃ : List ℕ}
    (C₃ : KANChain d₂ d₃ hs₃) (C₂ : KANChain d₁ d₂ hs₂) (C₁ : KANChain d₀ d₁ hs₁) :
    HEq ((C₃.comp C₂).comp C₁) (C₃.comp (C₂.comp C₁)) := by
  induction C₁ with
  | single L => rfl
  | cons L rest ih => exact cons_heq (by simp [List.append_assoc]) L (ih C₂)

/-- Associativity of `KANChain.comp` transported along `List.append_assoc`. -/
theorem comp_assoc {d₀ d₁ d₂ d₃ : ℕ} {hs₁ hs₂ hs₃ : List ℕ}
    (C₃ : KANChain d₂ d₃ hs₃) (C₂ : KANChain d₁ d₂ hs₂) (C₁ : KANChain d₀ d₁ hs₁) :
    (C₃.comp (C₂.comp C₁)).castHidden (by simp [List.append_assoc]) =
      (C₃.comp C₂).comp C₁ :=
  eq_of_heq ((castHidden_heq _ _).trans (comp_heq_assoc C₃ C₂ C₁).symm)

end StructureAndComp

section PropagationAndRegularity

/-- Unconstrained forward propagation of a `KANChain` with residual base activation `σ`. -/
@[expose] def eval {dIn dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ) :
    KANChain dIn dOut hs → (Fin dIn → ℝ) → (Fin dOut → ℝ)
  | single L, x => L.eval σ x
  | cons L rest, x => rest.eval σ (L.eval σ x)

@[simp, grind =] lemma eval_single {dIn dOut : ℕ} (σ : ℝ → ℝ) (L : ScaledKANLayer dIn dOut)
    (x : Fin dIn → ℝ) : (single L).eval σ x = L.eval σ x := rfl

@[simp, grind =] lemma eval_cons {dIn dMid dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ)
    (L : ScaledKANLayer dIn dMid) (rest : KANChain dMid dOut hs) (x : Fin dIn → ℝ) :
    (cons L rest).eval σ x = rest.eval σ (L.eval σ x) := rfl

@[simp, grind =] lemma eval_castHidden {dIn dOut : ℕ} {hs hs' : List ℕ} (h : hs = hs')
    (σ : ℝ → ℝ) (C : KANChain dIn dOut hs) (x : Fin dIn → ℝ) :
    (C.castHidden h).eval σ x = C.eval σ x := by subst h; rfl

/-- Unconstrained forward evaluation is functorial under serial chain composition. -/
@[simp, grind =] theorem eval_comp {dIn dMid dOut : ℕ} {hs₁ hs₂ : List ℕ} (σ : ℝ → ℝ)
    (C₂ : KANChain dMid dOut hs₂) (C₁ : KANChain dIn dMid hs₁) (x : Fin dIn → ℝ) :
    (C₂.comp C₁).eval σ x = C₂.eval σ (C₁.eval σ x) := by
  induction C₁ with
  | single L => rfl
  | cons L _ ih => exact ih C₂ (L.eval σ x)

/-- Euclidean `L²` unconstrained forward evaluation of a `KANChain`. -/
@[expose] def evalEuclid {dIn dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ) (C : KANChain dIn dOut hs)
    (x : EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin dOut) :=
  WithLp.toLp 2 (C.eval σ x.ofLp)

lemma evalEuclid_def {dIn dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ) (C : KANChain dIn dOut hs)
    (x : EuclideanSpace ℝ (Fin dIn)) : C.evalEuclid σ x = WithLp.toLp 2 (C.eval σ x.ofLp) := rfl

@[simp, grind =] lemma evalEuclid_ofLp {dIn dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ)
    (C : KANChain dIn dOut hs) (x : EuclideanSpace ℝ (Fin dIn)) :
    (C.evalEuclid σ x).ofLp = C.eval σ x.ofLp := rfl

@[simp, grind =] lemma evalEuclid_comp {dIn dMid dOut : ℕ} {hs₁ hs₂ : List ℕ} (σ : ℝ → ℝ)
    (C₂ : KANChain dMid dOut hs₂) (C₁ : KANChain dIn dMid hs₁)
    (x : EuclideanSpace ℝ (Fin dIn)) :
    (C₂.comp C₁).evalEuclid σ x = C₂.evalEuclid σ (C₁.evalEuclid σ x) := by
  ext j; simp [evalEuclid]

/-- Intermediate `tanh`-constrained forward propagation of a `KANChain`: applies `tanhVec`
after every hidden transition `0 ≤ ℓ ≤ L - 2` while leaving the final output layer `ℓ = L - 1`
unconstrained. -/
@[expose] noncomputable def evalTanh {dIn dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ) :
    KANChain dIn dOut hs → (Fin dIn → ℝ) → (Fin dOut → ℝ)
  | single L, x => L.eval σ x
  | cons L rest, x => rest.evalTanh σ (tanhVec (L.eval σ x))

@[simp, grind =] lemma evalTanh_single {dIn dOut : ℕ} (σ : ℝ → ℝ) (L : ScaledKANLayer dIn dOut)
    (x : Fin dIn → ℝ) : (single L).evalTanh σ x = L.eval σ x := rfl

@[simp, grind =] lemma evalTanh_cons {dIn dMid dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ)
    (L : ScaledKANLayer dIn dMid) (rest : KANChain dMid dOut hs) (x : Fin dIn → ℝ) :
    (cons L rest).evalTanh σ x = rest.evalTanh σ (tanhVec (L.eval σ x)) := rfl

@[simp, grind =] lemma evalTanh_castHidden {dIn dOut : ℕ} {hs hs' : List ℕ} (h : hs = hs')
    (σ : ℝ → ℝ) (C : KANChain dIn dOut hs) (x : Fin dIn → ℝ) :
    (C.castHidden h).evalTanh σ x = C.evalTanh σ x := by subst h; rfl

/-- Euclidean `L²` intermediate `tanh`-constrained forward evaluation of a `KANChain`. -/
@[expose] noncomputable def evalTanhEuclid {dIn dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ)
    (C : KANChain dIn dOut hs) (x : EuclideanSpace ℝ (Fin dIn)) :
    EuclideanSpace ℝ (Fin dOut) := WithLp.toLp 2 (C.evalTanh σ x.ofLp)

lemma evalTanhEuclid_def {dIn dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ) (C : KANChain dIn dOut hs)
    (x : EuclideanSpace ℝ (Fin dIn)) :
    C.evalTanhEuclid σ x = WithLp.toLp 2 (C.evalTanh σ x.ofLp) := rfl

@[simp, grind =] lemma evalTanhEuclid_ofLp {dIn dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ)
    (C : KANChain dIn dOut hs) (x : EuclideanSpace ℝ (Fin dIn)) :
    (C.evalTanhEuclid σ x).ofLp = C.evalTanh σ x.ofLp := rfl

/-- The `ℓ`-th clamped hidden-layer state vector `x̃^{(ℓ+1)} ∈ ℝ^{hs[ℓ]}` produced along
`evalTanh` for any hidden transition index `ℓ : Fin hs.length`. -/
@[expose] noncomputable def hiddenAct {dIn dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ) :
    KANChain dIn dOut hs → (Fin dIn → ℝ) → (ℓ : Fin hs.length) → Fin (hs.get ℓ) → ℝ
  | cons L _, x, ⟨0, _⟩ => tanhVec (L.eval σ x)
  | cons L rest, x, ⟨ℓ + 1, hℓ⟩ =>
      rest.hiddenAct σ (tanhVec (L.eval σ x)) ⟨ℓ, Nat.lt_of_succ_lt_succ hℓ⟩

@[simp, grind =] lemma hiddenAct_cons_zero {dIn dMid dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ)
    (L : ScaledKANLayer dIn dMid) (rest : KANChain dMid dOut hs) (x : Fin dIn → ℝ) :
    (cons L rest).hiddenAct σ x 0 = tanhVec (L.eval σ x) := rfl

@[simp, grind =] lemma hiddenAct_cons_succ {dIn dMid dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ)
    (L : ScaledKANLayer dIn dMid) (rest : KANChain dMid dOut hs) (x : Fin dIn → ℝ)
    (ℓ : Fin hs.length) :
    (cons L rest).hiddenAct σ x ℓ.succ = rest.hiddenAct σ (tanhVec (L.eval σ x)) ℓ := rfl

/-- Every hidden-layer coordinate along `evalTanh` has absolute value strictly less than `1`. -/
theorem abs_hiddenAct_lt_one {dIn dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ)
    (C : KANChain dIn dOut hs) (x : Fin dIn → ℝ) (ℓ : Fin hs.length) (j : Fin (hs.get ℓ)) :
    |C.hiddenAct σ x ℓ j| < 1 := by
  induction C with
  | single _ => exact Fin.elim0 ℓ
  | cons L rest ih =>
    rcases ℓ with ⟨_ | ℓ, hℓ⟩
    · exact abs_tanhVec_lt_one (L.eval σ x) j
    · exact ih (tanhVec (L.eval σ x)) ⟨ℓ, Nat.lt_of_succ_lt_succ hℓ⟩ j

/-- Every hidden-layer activation coordinate along `evalTanh` lies strictly in `(-1, 1)`. -/
theorem hiddenAct_mem_Ioo {dIn dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ)
    (C : KANChain dIn dOut hs) (x : Fin dIn → ℝ) (ℓ : Fin hs.length) (j : Fin (hs.get ℓ)) :
    C.hiddenAct σ x ℓ j ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (C.abs_hiddenAct_lt_one σ x ℓ j)

/-- Every hidden-layer activation coordinate along `evalTanh` lies in `[-1, 1]`. -/
theorem hiddenAct_mem_Icc {dIn dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ)
    (C : KANChain dIn dOut hs) (x : Fin dIn → ℝ) (ℓ : Fin hs.length) (j : Fin (hs.get ℓ)) :
    C.hiddenAct σ x ℓ j ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (C.hiddenAct_mem_Ioo σ x ℓ j)

/-- Sharpness of `1 ≤ hs.getLastD dIn`: when `hs.getLastD dIn = 0`, `evalTanh` vanishes. -/
theorem evalTanh_eq_zero_of_getLastD_eq_zero {dIn dOut : ℕ} {hs : List ℕ} (σ : ℝ → ℝ)
    (hlast : hs.getLastD dIn = 0) (C : KANChain dIn dOut hs) (x : Fin dIn → ℝ) :
    C.evalTanh σ x = 0 := by
  induction C with
  | single L => subst hlast; ext j; simp [ScaledKANLayer.eval_apply]
  | cons L _ ih =>
    rw [List.getLastD_cons] at hlast; exact ih hlast (tanhVec (L.eval σ x))

/-- Continuity predicate asserting that every layer in a `KANChain` has continuous edge maps. -/
@[expose] def HasContinuous {dIn dOut : ℕ} {hs : List ℕ} : KANChain dIn dOut hs → Prop
  | single L => L.HasContinuous
  | cons L rest => L.HasContinuous ∧ rest.HasContinuous

@[simp, grind =] lemma hasContinuous_single {dIn dOut : ℕ} (L : ScaledKANLayer dIn dOut) :
    (single L).HasContinuous ↔ L.HasContinuous := Iff.rfl

@[simp, grind =] lemma hasContinuous_cons {dIn dMid dOut : ℕ} {hs : List ℕ}
    (L : ScaledKANLayer dIn dMid) (rest : KANChain dMid dOut hs) :
    (cons L rest).HasContinuous ↔ L.HasContinuous ∧ rest.HasContinuous := Iff.rfl

/-- Serial composition preserves `KANChain.HasContinuous`. -/
@[simp, grind =] theorem hasContinuous_comp {dIn dMid dOut : ℕ} {hs₁ hs₂ : List ℕ}
    (C₂ : KANChain dMid dOut hs₂) (C₁ : KANChain dIn dMid hs₁) :
    (C₂.comp C₁).HasContinuous ↔ C₁.HasContinuous ∧ C₂.HasContinuous := by
  induction C₁ with
  | single L => simp
  | cons L rest ih => simp [ih, and_assoc]

/-- `C^r` smoothness predicate asserting that every layer in a `KANChain` is `ContDiff ℝ r`. -/
@[expose] def HasContDiff {dIn dOut : ℕ} {hs : List ℕ} (r : WithTop ℕ∞) :
    KANChain dIn dOut hs → Prop
  | single L => L.HasContDiff r
  | cons L rest => L.HasContDiff r ∧ rest.HasContDiff r

@[simp, grind =] lemma hasContDiff_single {dIn dOut : ℕ} (r : WithTop ℕ∞)
    (L : ScaledKANLayer dIn dOut) : (single L).HasContDiff r ↔ L.HasContDiff r := Iff.rfl

@[simp, grind =] lemma hasContDiff_cons {dIn dMid dOut : ℕ} {hs : List ℕ} (r : WithTop ℕ∞)
    (L : ScaledKANLayer dIn dMid) (rest : KANChain dMid dOut hs) :
    (cons L rest).HasContDiff r ↔ L.HasContDiff r ∧ rest.HasContDiff r := Iff.rfl

/-- Serial composition preserves `KANChain.HasContDiff r`. -/
@[simp, grind =] theorem hasContDiff_comp {dIn dMid dOut : ℕ} {hs₁ hs₂ : List ℕ} (r : WithTop ℕ∞)
    (C₂ : KANChain dMid dOut hs₂) (C₁ : KANChain dIn dMid hs₁) :
    (C₂.comp C₁).HasContDiff r ↔ C₁.HasContDiff r ∧ C₂.HasContDiff r := by
  induction C₁ with
  | single L => simp
  | cons L rest ih => simp [ih, and_assoc]

/-- Every `C^r` KAN chain has continuous edge activations. -/
theorem HasContDiff.hasContinuous {dIn dOut : ℕ} {hs : List ℕ} {r : WithTop ℕ∞}
    {C : KANChain dIn dOut hs} (hC : C.HasContDiff r) : C.HasContinuous := by
  induction C with
  | single L => exact ScaledKANLayer.HasContDiff.hasContinuous hC
  | cons L rest ih => exact ⟨ScaledKANLayer.HasContDiff.hasContinuous hC.1, ih hC.2⟩

private lemma HasContinuous.hasContDiff_zero {dIn dOut : ℕ} {hs : List ℕ}
    {C : KANChain dIn dOut hs} (hC : C.HasContinuous) : C.HasContDiff 0 := by
  induction C with
  | single L => exact fun j i ↦ contDiff_zero.mpr (hC j i)
  | cons L rest ih => exact ⟨fun j i ↦ contDiff_zero.mpr (hC.1 j i), ih hC.2⟩

/-- If `C` and `σ` are `ContDiff ℝ r`, then `C.eval σ` is `ContDiff ℝ r`. -/
theorem HasContDiff.contDiff_eval {dIn dOut : ℕ} {hs : List ℕ} {r : WithTop ℕ∞}
    {C : KANChain dIn dOut hs} {σ : ℝ → ℝ} (hC : C.HasContDiff r) (hσ : ContDiff ℝ r σ) :
    ContDiff ℝ r (C.eval σ) := by
  induction C with
  | single L => exact ScaledKANLayer.HasContDiff.contDiff_eval hC hσ
  | cons L rest ih =>
    exact (ih hC.2).comp (ScaledKANLayer.HasContDiff.contDiff_eval hC.1 hσ)

/-- If `C` and `σ` are `ContDiff ℝ r`, then `C.evalTanh σ` is `ContDiff ℝ r`. -/
theorem HasContDiff.contDiff_evalTanh {dIn dOut : ℕ} {hs : List ℕ} {r : WithTop ℕ∞}
    {C : KANChain dIn dOut hs} {σ : ℝ → ℝ} (hC : C.HasContDiff r) (hσ : ContDiff ℝ r σ) :
    ContDiff ℝ r (C.evalTanh σ) := by
  induction C with
  | single L => exact ScaledKANLayer.HasContDiff.contDiff_eval hC hσ
  | cons L rest ih =>
    exact (ih hC.2).comp
      (contDiff_tanhVec.comp (ScaledKANLayer.HasContDiff.contDiff_eval hC.1 hσ))

/-- If `C` and `σ` are `ContDiff ℝ r`, then `C.evalEuclid σ` is `ContDiff ℝ r`. -/
theorem HasContDiff.contDiff_evalEuclid {dIn dOut : ℕ} {hs : List ℕ} {r : WithTop ℕ∞}
    {C : KANChain dIn dOut hs} {σ : ℝ → ℝ} (hC : C.HasContDiff r) (hσ : ContDiff ℝ r σ) :
    ContDiff ℝ r (C.evalEuclid σ) :=
  (PiLp.contDiff_toLp (p := 2)).comp ((hC.contDiff_eval hσ).comp (PiLp.contDiff_ofLp (p := 2)))

/-- If `C` and `σ` are `ContDiff ℝ r`, then `C.evalTanhEuclid σ` is `ContDiff ℝ r`. -/
theorem HasContDiff.contDiff_evalTanhEuclid {dIn dOut : ℕ} {hs : List ℕ} {r : WithTop ℕ∞}
    {C : KANChain dIn dOut hs} {σ : ℝ → ℝ} (hC : C.HasContDiff r) (hσ : ContDiff ℝ r σ) :
    ContDiff ℝ r (C.evalTanhEuclid σ) :=
  (PiLp.contDiff_toLp (p := 2)).comp
    ((hC.contDiff_evalTanh hσ).comp (PiLp.contDiff_ofLp (p := 2)))

/-- If `C` is `ContDiff ℝ r`, then `C.eval Real.tanh` is `ContDiff ℝ r`. -/
theorem HasContDiff.contDiff_eval_tanh {dIn dOut : ℕ} {hs : List ℕ} {r : WithTop ℕ∞}
    {C : KANChain dIn dOut hs} (hC : C.HasContDiff r) : ContDiff ℝ r (C.eval Real.tanh) :=
  hC.contDiff_eval contDiff_real_tanh

/-- If `C` is `ContDiff ℝ r`, then `C.evalTanh Real.tanh` is `ContDiff ℝ r`. -/
theorem HasContDiff.contDiff_evalTanh_tanh {dIn dOut : ℕ} {hs : List ℕ} {r : WithTop ℕ∞}
    {C : KANChain dIn dOut hs} (hC : C.HasContDiff r) : ContDiff ℝ r (C.evalTanh Real.tanh) :=
  hC.contDiff_evalTanh contDiff_real_tanh

/-- If `C` is `ContDiff ℝ r`, then `C.evalEuclid Real.tanh` is `ContDiff ℝ r`. -/
theorem HasContDiff.contDiff_evalEuclid_tanh {dIn dOut : ℕ} {hs : List ℕ} {r : WithTop ℕ∞}
    {C : KANChain dIn dOut hs} (hC : C.HasContDiff r) :
    ContDiff ℝ r (C.evalEuclid Real.tanh) := hC.contDiff_evalEuclid contDiff_real_tanh

/-- If `C` is `ContDiff ℝ r`, then `C.evalTanhEuclid Real.tanh` is `ContDiff ℝ r`. -/
theorem HasContDiff.contDiff_evalTanhEuclid_tanh {dIn dOut : ℕ} {hs : List ℕ} {r : WithTop ℕ∞}
    {C : KANChain dIn dOut hs} (hC : C.HasContDiff r) :
    ContDiff ℝ r (C.evalTanhEuclid Real.tanh) := hC.contDiff_evalTanhEuclid contDiff_real_tanh

/-- If `C` has continuous edge activations and `σ` is continuous, `C.eval σ` is continuous. -/
theorem HasContinuous.continuous_eval {dIn dOut : ℕ} {hs : List ℕ}
    {C : KANChain dIn dOut hs} {σ : ℝ → ℝ} (hC : C.HasContinuous) (hσ : Continuous σ) :
    Continuous (C.eval σ) :=
  (hC.hasContDiff_zero.contDiff_eval (contDiff_zero.mpr hσ)).continuous

/-- If `C` has continuous edge activations and `σ` is continuous, `C.evalTanh σ` is continuous. -/
theorem HasContinuous.continuous_evalTanh {dIn dOut : ℕ} {hs : List ℕ}
    {C : KANChain dIn dOut hs} {σ : ℝ → ℝ} (hC : C.HasContinuous) (hσ : Continuous σ) :
    Continuous (C.evalTanh σ) :=
  (hC.hasContDiff_zero.contDiff_evalTanh (contDiff_zero.mpr hσ)).continuous

/-- If `C` has continuous edge activations and `σ` is continuous, `C.evalEuclid σ` is
continuous. -/
theorem HasContinuous.continuous_evalEuclid {dIn dOut : ℕ} {hs : List ℕ}
    {C : KANChain dIn dOut hs} {σ : ℝ → ℝ} (hC : C.HasContinuous) (hσ : Continuous σ) :
    Continuous (C.evalEuclid σ) :=
  (PiLp.continuous_toLp 2 _).comp ((hC.continuous_eval hσ).comp (PiLp.continuous_ofLp 2 _))

/-- If `C` has continuous edge activations and `σ` is continuous, `C.evalTanhEuclid σ` is
continuous. -/
theorem HasContinuous.continuous_evalTanhEuclid {dIn dOut : ℕ} {hs : List ℕ}
    {C : KANChain dIn dOut hs} {σ : ℝ → ℝ} (hC : C.HasContinuous) (hσ : Continuous σ) :
    Continuous (C.evalTanhEuclid σ) :=
  (PiLp.continuous_toLp 2 _).comp ((hC.continuous_evalTanh hσ).comp (PiLp.continuous_ofLp 2 _))

end PropagationAndRegularity

end KANChain

/-! ### 6. Final-Layer Unboundedness and Kolmogorov–Arnold Superposition Realization -/

/-- Final-layer unboundedness under `tanh`-clamped hidden propagation: whenever the penultimate
width `hs.getLastD dIn` is at least `1`, for every base activation `σ`, every input `x₀`, and
every target vector `y : Fin dOut → ℝ` of arbitrary magnitude, there exists a chain
`C : KANChain dIn dOut hs` with `C.evalTanh σ x₀ = y`. -/
theorem exists_kanChain_evalTanh_eq {dIn dOut : ℕ} {hs : List ℕ}
    (hlast : 1 ≤ hs.getLastD dIn) (σ : ℝ → ℝ) (x₀ : Fin dIn → ℝ) (y : Fin dOut → ℝ) :
    ∃ C : KANChain dIn dOut hs, C.evalTanh σ x₀ = y := by
  induction hs generalizing dIn with
  | nil =>
    let i₀ : Fin dIn := ⟨0, hlast⟩
    let L : ScaledKANLayer dIn dOut :=
      ⟨fun j i _ ↦ if i = i₀ then y j else 0, Matrix.of (fun _ _ ↦ 1), 0⟩
    exact ⟨KANChain.single L, by ext j; simp [L]⟩
  | cons dMid hs' ih =>
    rw [List.getLastD_cons] at hlast
    obtain ⟨rest, hrest⟩ := ih hlast (tanhVec ((0 : ScaledKANLayer dIn dMid).eval σ x₀))
    exact ⟨KANChain.cons 0 rest, hrest⟩

/-- Euclidean counterpart of `exists_kanChain_evalTanh_eq`. -/
theorem exists_kanChain_evalTanhEuclid_eq {dIn dOut : ℕ} {hs : List ℕ}
    (hlast : 1 ≤ hs.getLastD dIn) (σ : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin dIn))
    (y : EuclideanSpace ℝ (Fin dOut)) :
    ∃ C : KANChain dIn dOut hs, C.evalTanhEuclid σ x₀ = y := by
  obtain ⟨C, hC⟩ := exists_kanChain_evalTanh_eq hlast σ x₀.ofLp y.ofLp
  exact ⟨C, by ext j; exact congr_fun hC j⟩

/-- Two-layer Kolmogorov–Arnold superposition chain of architecture `[n, 2 * n + 1, 1]` built
from inner univariate maps `inner` and outer univariate maps `outer` with unit scales and zero
residual weights. -/
@[expose] def kanSuperpositionChain {n : ℕ} (inner : Fin (2 * n + 1) → Fin n → ℝ → ℝ)
    (outer : Fin (2 * n + 1) → ℝ → ℝ) : KANChain n 1 [2 * n + 1] :=
  KANChain.cons (KANLayer.mk inner).toScaledKANLayer
    (KANChain.single (KANLayer.mk (fun _ h ↦ outer h)).toScaledKANLayer)

lemma kanSuperpositionChain_def {n : ℕ} (inner : Fin (2 * n + 1) → Fin n → ℝ → ℝ)
    (outer : Fin (2 * n + 1) → ℝ → ℝ) :
    kanSuperpositionChain inner outer =
      KANChain.cons (KANLayer.mk inner).toScaledKANLayer
        (KANChain.single (KANLayer.mk (fun _ h ↦ outer h)).toScaledKANLayer) := rfl

@[simp, grind =] lemma depth_kanSuperpositionChain {n : ℕ}
    (inner : Fin (2 * n + 1) → Fin n → ℝ → ℝ) (outer : Fin (2 * n + 1) → ℝ → ℝ) :
    (kanSuperpositionChain inner outer).depth = 2 := rfl

/-- Exact realization of the classical Kolmogorov–Arnold multivariate superposition
`∑ h : Fin (2 * n + 1), outer h (∑ g : Fin n, inner h g (x g))` by `kanSuperpositionChain`. -/
@[simp, grind =] theorem kanSuperpositionChain_eval {n : ℕ}
    (inner : Fin (2 * n + 1) → Fin n → ℝ → ℝ) (outer : Fin (2 * n + 1) → ℝ → ℝ)
    (σ : ℝ → ℝ) (x : Fin n → ℝ) :
    (kanSuperpositionChain inner outer).eval σ x 0 =
      ∑ h : Fin (2 * n + 1), outer h (∑ g : Fin n, inner h g (x g)) := by
  simp [kanSuperpositionChain]

/-- Continuity characterization for `kanSuperpositionChain`. -/
@[grind =] theorem hasContinuous_kanSuperpositionChain {n : ℕ}
    (inner : Fin (2 * n + 1) → Fin n → ℝ → ℝ) (outer : Fin (2 * n + 1) → ℝ → ℝ) :
    (kanSuperpositionChain inner outer).HasContinuous ↔
      (∀ h g, Continuous (inner h g)) ∧ ∀ h, Continuous (outer h) := by
  simp [kanSuperpositionChain, ScaledKANLayer.HasContinuous]

/-- `C^r` smoothness characterization for `kanSuperpositionChain`. -/
@[grind =] theorem hasContDiff_kanSuperpositionChain {n : ℕ} (r : WithTop ℕ∞)
    (inner : Fin (2 * n + 1) → Fin n → ℝ → ℝ) (outer : Fin (2 * n + 1) → ℝ → ℝ) :
    (kanSuperpositionChain inner outer).HasContDiff r ↔
      (∀ h g, ContDiff ℝ r (inner h g)) ∧ ∀ h, ContDiff ℝ r (outer h) := by
  simp [kanSuperpositionChain, ScaledKANLayer.HasContDiff]

/-! ### 7. Nontriviality and Benchmark Witnesses on `Fin 2` -/

/-- Nontriviality of `KANChain 2 2 [2]`. -/
instance instNontrivialKANChainFinTwo : Nontrivial (KANChain 2 2 [2]) := by
  obtain ⟨C₀, hC₀⟩ := exists_kanChain_evalTanh_eq (dIn := 2) (dOut := 2) (hs := [2])
    (by simp) Real.tanh 0 0
  obtain ⟨C₁, hC₁⟩ := exists_kanChain_evalTanh_eq (dIn := 2) (dOut := 2) (hs := [2])
    (by simp) Real.tanh 0 (fun _ ↦ 1)
  refine ⟨C₀, C₁, fun h ↦ ?_⟩
  have heq : C₀.evalTanh Real.tanh 0 0 = C₁.evalTanh Real.tanh 0 0 := by rw [h]
  simp [hC₀, hC₁] at heq

private lemma not_differentiableAt_abs_zero' : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  intro h
  have h₁ : deriv (abs : ℝ → ℝ) 0 = 1 :=
    (uniqueDiffOn_Ici _ _ Set.self_mem_Ici).eq_deriv _ h.hasDerivAt.hasDerivWithinAt <|
      (hasDerivWithinAt_id _ _).congr_of_mem (fun _ hx ↦ abs_of_nonneg hx) Set.self_mem_Ici
  have h₂ : deriv (abs : ℝ → ℝ) 0 = -1 :=
    (uniqueDiffOn_Iic _ _ Set.self_mem_Iic).eq_deriv _ h.hasDerivAt.hasDerivWithinAt <|
      (hasDerivWithinAt_neg _ _).congr_of_mem (fun _ hx ↦ abs_of_nonpos hx) Set.self_mem_Iic
  linarith

/-- Positive benchmark witness on `Fin 2 → ℝ`: there exists a smooth (`C^∞`) two-layer chain
`C : KANChain 2 2 [2]` whose `tanh`-clamped realization is smooth, separates `0` from `(1, 1)`,
and maps every input at its hidden layer strictly into `(-1, 1)²`. -/
theorem exists_smooth_kanChain_finTwo :
    ∃ C : KANChain 2 2 [2],
      C.HasContDiff ⊤ ∧ ContDiff ℝ ⊤ (C.evalTanh Real.tanh) ∧
        C.evalTanh Real.tanh 0 ≠ C.evalTanh Real.tanh (fun _ ↦ 1) ∧
        ∀ (x : Fin 2 → ℝ) (j : Fin 2),
          C.hiddenAct Real.tanh x ⟨0, Nat.succ_pos 0⟩ j ∈ Set.Ioo (-1 : ℝ) 1 := by
  let L₁ : ScaledKANLayer 2 2 := ⟨fun _ _ t ↦ t ^ 2, Matrix.of (fun _ _ ↦ 1), 0⟩
  let L₂ : ScaledKANLayer 2 2 := ⟨fun _ _ t ↦ t, Matrix.of (fun _ _ ↦ 1), 0⟩
  let C : KANChain 2 2 [2] := KANChain.cons L₁ (KANChain.single L₂)
  have hC : C.HasContDiff ⊤ := by
    simp only [C, KANChain.hasContDiff_cons, KANChain.hasContDiff_single,
      ScaledKANLayer.hasContDiff_iff]
    exact ⟨fun _ _ ↦ contDiff_fun_id.pow 2, fun _ _ ↦ contDiff_fun_id⟩
  refine ⟨C, hC, hC.contDiff_evalTanh_tanh, fun heq ↦ ?_,
    fun x j ↦ C.hiddenAct_mem_Ioo Real.tanh x ⟨0, Nat.succ_pos 0⟩ j⟩
  have h0 := congr_fun heq 0
  have hval0 : C.evalTanh Real.tanh 0 0 = 0 := by simp [C, L₁, L₂]
  have hval1 : C.evalTanh Real.tanh (fun _ ↦ 1) 0 = 2 * Real.tanh 2 := by simp [C, L₁, L₂]
  have htanh2_pos : 0 < Real.tanh 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos 2)
  linarith

/-- Intermediate regularity benchmark on `Fin 2 → ℝ`: there exists a piecewise-linear chain
`C : KANChain 2 2 [2]` satisfying `C.HasContinuous` while failing `ContDiff ℝ 1` at `0`. -/
theorem exists_continuous_not_contDiff_kanChain_finTwo :
    ∃ C : KANChain 2 2 [2],
      C.HasContinuous ∧ Continuous (C.eval Real.tanh) ∧
        ¬ C.HasContDiff 1 ∧ ¬ ContDiff ℝ 1 (C.eval Real.tanh) := by
  let L₁ : ScaledKANLayer 2 2 :=
    ⟨fun j i t ↦ if j = 0 ∧ i = 0 then |t| else 0, Matrix.of (fun _ _ ↦ 1), 0⟩
  let L₂ : ScaledKANLayer 2 2 :=
    ⟨fun j i t ↦ if j = 0 ∧ i = 0 then t else 0, Matrix.of (fun _ _ ↦ 1), 0⟩
  let C : KANChain 2 2 [2] := KANChain.cons L₁ (KANChain.single L₂)
  have hCcont : C.HasContinuous := by
    simp only [C, KANChain.hasContinuous_cons, KANChain.hasContinuous_single,
      ScaledKANLayer.hasContinuous_iff]
    refine ⟨fun j i ↦ ?_, fun j i ↦ ?_⟩
    · by_cases h : j = 0 ∧ i = 0 <;> simp [L₁, h, continuous_abs, continuous_const]
    · by_cases h : j = 0 ∧ i = 0
      · simpa [L₂, h] using continuous_id'
      · simp [L₂, h, continuous_const]
  have hnotCdiff : ¬ ContDiff ℝ 1 (C.eval Real.tanh) := by
    intro hcd
    let ι : ℝ → (Fin 2 → ℝ) := fun t i ↦ if i = 0 then t else 0
    have hι : ContDiff ℝ 1 ι := contDiff_pi.mpr fun i ↦ by
      by_cases hi : i = 0
      · simpa [ι, hi] using contDiff_fun_id
      · simp [ι, hi, contDiff_const]
    have hslice : ContDiff ℝ 1 (fun t : ℝ ↦ C.eval Real.tanh (ι t) 0) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp (hcd.comp hι)
    have hfun : (fun t : ℝ ↦ C.eval Real.tanh (ι t) 0) = (abs : ℝ → ℝ) := by
      ext t; simp [C, L₁, L₂, ι, Fin.sum_univ_two]
    rw [hfun] at hslice
    exact not_differentiableAt_abs_zero' (hslice.differentiable one_ne_zero).differentiableAt
  exact ⟨C, hCcont, hCcont.continuous_eval continuous_real_tanh,
    fun h ↦ hnotCdiff h.contDiff_eval_tanh, hnotCdiff⟩

/-- Negative benchmark witness on `Fin 2 → ℝ`: there exists a chain `C : KANChain 2 2 [2]` with
a discontinuous step edge activation failing both `C.HasContinuous` and `Continuous (C.eval _)`. -/
theorem exists_not_continuous_kanChain_finTwo :
    ∃ C : KANChain 2 2 [2], ¬ C.HasContinuous ∧ ¬ Continuous (C.eval Real.tanh) := by
  let step : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else 0
  let L₁ : ScaledKANLayer 2 2 :=
    ⟨fun j i t ↦ if j = 0 ∧ i = 0 then step t else 0, Matrix.of (fun _ _ ↦ 1), 0⟩
  let L₂ : ScaledKANLayer 2 2 :=
    ⟨fun j i t ↦ if j = 0 ∧ i = 0 then t else 0, Matrix.of (fun _ _ ↦ 1), 0⟩
  let C : KANChain 2 2 [2] := KANChain.cons L₁ (KANChain.single L₂)
  have hnotStep : ¬ Continuous step := by
    intro hcont
    have hmem : IsClosed (step ⁻¹' Set.Iic (1 / 2 : ℝ)) := isClosed_Iic.preimage hcont
    have hset : step ⁻¹' Set.Iic (1 / 2 : ℝ) = Set.Iio (0 : ℝ) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Iio, step]
      split_ifs with ht
      · exact ⟨fun hle ↦ by linarith, fun hlt ↦ by linarith⟩
      · exact ⟨fun _ ↦ lt_of_not_ge ht, fun _ ↦ by norm_num⟩
    rw [hset] at hmem
    have h0 : (0 : ℝ) ∈ closure (Set.Iio (0 : ℝ)) := by rw [closure_Iio]; exact Set.self_mem_Iic
    exact lt_irrefl 0 (hmem.closure_subset h0)
  have hnotEval : ¬ Continuous (C.eval Real.tanh) := by
    intro hcont
    let ι : ℝ → (Fin 2 → ℝ) := fun t i ↦ if i = 0 then t else 0
    have hι : Continuous ι := continuous_pi fun i ↦ by
      by_cases hi : i = 0
      · simpa [ι, hi] using continuous_id'
      · simp [ι, hi, continuous_const]
    have hslice : Continuous (fun t : ℝ ↦ C.eval Real.tanh (ι t) 0) :=
      (continuous_apply 0).comp (hcont.comp hι)
    have hfun : (fun t : ℝ ↦ C.eval Real.tanh (ι t) 0) = step := by
      ext t; simp [C, L₁, L₂, ι, Fin.sum_univ_two]
    rw [hfun] at hslice
    exact hnotStep hslice
  exact ⟨C, fun h ↦ hnotEval (h.continuous_eval continuous_real_tanh), hnotEval⟩

end PaperLib.NeuralNetwork
