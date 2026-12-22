module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Stochastic Quadrature Rules on Master Elements and Quasi-Uniform Affine Meshes

Nodal quadrature rules, polynomial exactness, master-element Taylor error bounds, affine and
nonlinear pullback/pushforward rules, global quasi-uniform finite-element mesh error and variance
bounds, and the antipodal hypercube rule in `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Quadrature.QuadratureRule`, `Quadrature.QuadratureRule.eval`,
  `Quadrature.QuadratureRule.HasNonnegWeights`, `Quadrature.QuadratureRule.SupportedIn`,
  `Quadrature.evalMvPoly`, `Quadrature.QuadratureRule.IsExactOrder`,
  `Quadrature.IsStochasticOrder`, `Quadrature.IsUnbiasedRule`
* `Quadrature.derivSupNormOn`, `Quadrature.AffineElement`, `Quadrature.AffineElement.pushRule`,
  `Quadrature.nonlinearPullbackEval`, `Quadrature.meshEval`
* `Quadrature.abs_eval_sub_setIntegral_le_of_isExactOrder_center`,
  `Quadrature.abs_eval_sub_setIntegral_le_of_isExactOrder`,
  `Quadrature.abs_pushRule_eval_sub_setIntegral_le`, `Quadrature.integral_nonlinearPullbackEval`,
  `Quadrature.meshSampleMeasure`, `Quadrature.integral_meshEval`, `Quadrature.meshElementConst`,
  `Quadrature.abs_meshEval_sub_setIntegral_le`, `Quadrature.variance_meshEval_le`
* `Quadrature.symmCube`, `Quadrature.volume_symmCube`, `Quadrature.antipodalCubeRule`,
  `Quadrature.isExactOrder_antipodalCubeRule_one`,
  `Quadrature.isUnbiasedRule_map_antipodalCubeRule`, `Quadrature.setIntegral_sq_coord_symmCube`,
  `Quadrature.not_isExactOrder_antipodalCubeRule_ones_two`

## References

* Jamie M. Taylor, David Pardo, *Stochastic Quadrature Rules for Solving PDEs using Neural
  Networks*, arXiv:2504.11976 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal ProbabilityTheory Pointwise

namespace Quadrature

local notation3 "E^" d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Nodal Quadrature Rules, Polynomial Exactness, and Unbiasedness -/

/-- A `J`-point nodal quadrature rule in `ℝ^d`, with `nodes` and real `weights`. -/
@[ext]
structure QuadratureRule (d J : ℕ) where
  /-- Quadrature node locations in `EuclideanSpace ℝ (Fin d)`. -/
  nodes : Fin J → EuclideanSpace ℝ (Fin d)
  /-- Real quadrature weights associated with the nodes. -/
  weights : Fin J → ℝ

namespace QuadratureRule

/-- Equivalence between `QuadratureRule d J` and its node-weight product space. -/
def equivProd (d J : ℕ) : QuadratureRule d J ≃ (Fin J → E^d) × (Fin J → ℝ) where
  toFun ξ := (ξ.nodes, ξ.weights)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp, grind =] theorem equivProd_apply {d J : ℕ} (ξ : QuadratureRule d J) :
    equivProd d J ξ = (ξ.nodes, ξ.weights) := rfl
@[simp, grind =] theorem equivProd_symm_apply {d J : ℕ} (p : (Fin J → E^d) × (Fin J → ℝ)) :
    (equivProd d J).symm p = ⟨p.1, p.2⟩ := rfl
/-- Product topology on `QuadratureRule d J` induced via `QuadratureRule.equivProd`. -/
instance instTopologicalSpace (d J : ℕ) : TopologicalSpace (QuadratureRule d J) :=
  TopologicalSpace.induced (equivProd d J) inferInstance
/-- Homeomorphism between `QuadratureRule d J` and its node-weight product space. -/
def homeomorphProd (d J : ℕ) : QuadratureRule d J ≃ₜ (Fin J → E^d) × (Fin J → ℝ) :=
  (equivProd d J).toHomeomorphOfIsInducing ⟨rfl⟩
@[simp, grind =] theorem homeomorphProd_apply {d J : ℕ} (ξ : QuadratureRule d J) :
    homeomorphProd d J ξ = (ξ.nodes, ξ.weights) := rfl
@[simp, grind =] theorem homeomorphProd_symm_apply {d J : ℕ} (p : (Fin J → E^d) × (Fin J → ℝ)) :
    (homeomorphProd d J).symm p = ⟨p.1, p.2⟩ := rfl
/-- Hausdorff separation on `QuadratureRule d J`. -/
instance instT2Space (d J : ℕ) : T2Space (QuadratureRule d J) := (homeomorphProd d J).symm.t2Space
/-- Second-countability of `QuadratureRule d J`. -/
instance instSecondCountableTopology (d J : ℕ) : SecondCountableTopology (QuadratureRule d J) :=
  (homeomorphProd d J).secondCountableTopology
/-- Borel measurable space on `QuadratureRule d J`. -/
instance instMeasurableSpace (d J : ℕ) : MeasurableSpace (QuadratureRule d J) :=
  borel (QuadratureRule d J)
/-- Canonical `BorelSpace` instance on `QuadratureRule d J`. -/
instance instBorelSpace (d J : ℕ) : BorelSpace (QuadratureRule d J) := ⟨rfl⟩
/-- Measurable equivalence between `QuadratureRule d J` and its node-weight product space. -/
def measurableEquivProd (d J : ℕ) : QuadratureRule d J ≃ᵐ (Fin J → E^d) × (Fin J → ℝ) :=
  (homeomorphProd d J).toMeasurableEquiv
@[simp, grind =] theorem measurableEquivProd_apply {d J : ℕ} (ξ : QuadratureRule d J) :
    measurableEquivProd d J ξ = (ξ.nodes, ξ.weights) := rfl
@[simp, grind =] theorem measurableEquivProd_symm_apply {d J : ℕ}
    (p : (Fin J → E^d) × (Fin J → ℝ)) : (measurableEquivProd d J).symm p = ⟨p.1, p.2⟩ := rfl
/-- Continuity of `QuadratureRule.nodes`. -/
@[fun_prop] theorem continuous_nodes {d J : ℕ} : Continuous (nodes (d := d) (J := J)) :=
  continuous_fst.comp (homeomorphProd d J).continuous
/-- Continuity of `QuadratureRule.weights`. -/
@[fun_prop] theorem continuous_weights {d J : ℕ} : Continuous (weights (d := d) (J := J)) :=
  continuous_snd.comp (homeomorphProd d J).continuous
/-- Measurability of `QuadratureRule.nodes`. -/
@[fun_prop] theorem measurable_nodes {d J : ℕ} : Measurable (nodes (d := d) (J := J)) :=
  continuous_nodes.measurable
/-- Measurability of `QuadratureRule.weights`. -/
@[fun_prop] theorem measurable_weights {d J : ℕ} : Measurable (weights (d := d) (J := J)) :=
  continuous_weights.measurable
/-- Continuity of assembling a `QuadratureRule` from continuous node and weight maps. -/
theorem continuous_mk {α : Type*} [TopologicalSpace α] {d J : ℕ}
    {u : α → Fin J → E^d} {v : α → Fin J → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun a ↦ QuadratureRule.mk (u a) (v a)) :=
  (homeomorphProd d J).symm.continuous.comp (hu.prodMk hv)
/-- Measurability of assembling a `QuadratureRule` from measurable node and weight maps. -/
theorem measurable_mk {α : Type*} [MeasurableSpace α] {d J : ℕ}
    {u : α → Fin J → E^d} {v : α → Fin J → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a ↦ QuadratureRule.mk (u a) (v a)) :=
  (measurableEquivProd d J).symm.measurable.comp (hu.prodMk hv)
/-- Evaluation $Q(\xi, f) = \sum_{j=1}^J w_j f(x_j)$ of a nodal quadrature rule `ξ` on `f`. -/
def eval {d J : ℕ} (ξ : QuadratureRule d J) (f : E^d → ℝ) : ℝ :=
  ∑ j : Fin J, ξ.weights j * f (ξ.nodes j)
theorem eval_def {d J : ℕ} (ξ : QuadratureRule d J) (f : E^d → ℝ) :
    ξ.eval f = ∑ j : Fin J, ξ.weights j * f (ξ.nodes j) := rfl
@[simp] theorem eval_add {d J : ℕ} (ξ : QuadratureRule d J) (f g : E^d → ℝ) :
    ξ.eval (fun x ↦ f x + g x) = ξ.eval f + ξ.eval g := by
  simp_rw [eval_def, mul_add, Finset.sum_add_distrib]
@[simp] theorem eval_sub {d J : ℕ} (ξ : QuadratureRule d J) (f g : E^d → ℝ) :
    ξ.eval (fun x ↦ f x - g x) = ξ.eval f - ξ.eval g := by
  simp_rw [eval_def, mul_sub, Finset.sum_sub_distrib]
@[simp] theorem eval_neg {d J : ℕ} (ξ : QuadratureRule d J) (f : E^d → ℝ) :
    ξ.eval (fun x ↦ -f x) = -ξ.eval f := by simp_rw [eval_def, mul_neg, Finset.sum_neg_distrib]
@[simp, grind =] theorem eval_smul {d J : ℕ} (ξ : QuadratureRule d J) (c : ℝ) (f : E^d → ℝ) :
    ξ.eval (c • f) = c * ξ.eval f := by
  rw [eval_def, eval_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
@[simp] theorem eval_const_mul {d J : ℕ} (ξ : QuadratureRule d J) (c : ℝ) (f : E^d → ℝ) :
    ξ.eval (fun x ↦ c * f x) = c * ξ.eval f := ξ.eval_smul c f
@[simp, grind =] theorem eval_zero {d J : ℕ} (ξ : QuadratureRule d J) : ξ.eval (fun _ ↦ 0) = 0 := by
  simp [eval_def]
@[simp] theorem eval_const {d J : ℕ} (ξ : QuadratureRule d J) (c : ℝ) :
    ξ.eval (fun _ ↦ c) = (∑ j : Fin J, ξ.weights j) * c := by rw [eval_def, Finset.sum_mul]
/-- Continuity of `ξ ↦ ξ.eval f` for continuous `f`. -/
theorem continuous_eval {d J : ℕ} {f : E^d → ℝ} (hf : Continuous f) :
    Continuous (fun ξ : QuadratureRule d J ↦ ξ.eval f) := by unfold eval; fun_prop
/-- Measurability of `ξ ↦ ξ.eval f` for measurable `f`. -/
theorem measurable_eval {d J : ℕ} {f : E^d → ℝ} (hf : Measurable f) :
    Measurable (fun ξ : QuadratureRule d J ↦ ξ.eval f) := by
  unfold eval
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact ((measurable_pi_apply j).comp measurable_weights).mul
    (hf.comp ((measurable_pi_apply j).comp measurable_nodes))
/-- Nonnegativity of all quadrature weights $w_j \ge 0$. -/
def HasNonnegWeights {d J : ℕ} (ξ : QuadratureRule d J) : Prop := ∀ j : Fin J, 0 ≤ ξ.weights j
theorem hasNonnegWeights_def {d J : ℕ} (ξ : QuadratureRule d J) :
    ξ.HasNonnegWeights = ∀ j : Fin J, 0 ≤ ξ.weights j := rfl
@[simp, grind =] theorem hasNonnegWeights_iff {d J : ℕ} {ξ : QuadratureRule d J} :
    ξ.HasNonnegWeights ↔ ∀ j : Fin J, 0 ≤ ξ.weights j := Iff.rfl
/-- Support inclusion $x_j \in K$ for all nodes of `ξ`. -/
def SupportedIn {d J : ℕ} (ξ : QuadratureRule d J) (K : Set (E^d)) : Prop :=
  ∀ j : Fin J, ξ.nodes j ∈ K
theorem supportedIn_def {d J : ℕ} (ξ : QuadratureRule d J) (K : Set (E^d)) :
    ξ.SupportedIn K = ∀ j : Fin J, ξ.nodes j ∈ K := rfl
@[simp, grind =] theorem supportedIn_iff {d J : ℕ} {ξ : QuadratureRule d J} {K : Set (E^d)} :
    ξ.SupportedIn K ↔ ∀ j : Fin J, ξ.nodes j ∈ K := Iff.rfl

end QuadratureRule
/-- Evaluation of `P : MvPolynomial (Fin d) ℝ` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def evalMvPoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : E^d) : ℝ :=
  MvPolynomial.eval (WithLp.ofLp x) P
theorem evalMvPoly_def {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : E^d) :
    evalMvPoly P x = MvPolynomial.eval (WithLp.ofLp x) P := rfl
@[simp, grind =] theorem evalMvPoly_C {d : ℕ} (c : ℝ) (x : E^d) :
    evalMvPoly (MvPolynomial.C c) x = c := by simp [evalMvPoly]
@[simp, grind =] theorem evalMvPoly_X {d : ℕ} (i : Fin d) (x : E^d) :
    evalMvPoly (MvPolynomial.X i) x = x i := by simp [evalMvPoly]
@[simp, grind =] theorem evalMvPoly_zero {d : ℕ} (x : E^d) : evalMvPoly 0 x = 0 := by
  simp [evalMvPoly]
@[simp, grind =] theorem evalMvPoly_one {d : ℕ} (x : E^d) : evalMvPoly 1 x = 1 := by
  simp [evalMvPoly]
@[simp, grind =] theorem evalMvPoly_add {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) (x : E^d) :
    evalMvPoly (P + Q) x = evalMvPoly P x + evalMvPoly Q x := by simp [evalMvPoly]
@[simp, grind =] theorem evalMvPoly_sub {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) (x : E^d) :
    evalMvPoly (P - Q) x = evalMvPoly P x - evalMvPoly Q x := by simp [evalMvPoly]
@[simp, grind =] theorem evalMvPoly_neg {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : E^d) :
    evalMvPoly (-P) x = -evalMvPoly P x := by simp [evalMvPoly]
@[simp, grind =] theorem evalMvPoly_mul {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) (x : E^d) :
    evalMvPoly (P * Q) x = evalMvPoly P x * evalMvPoly Q x := by simp [evalMvPoly]
@[simp, grind =] theorem evalMvPoly_pow {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (k : ℕ) (x : E^d) :
    evalMvPoly (P ^ k) x = evalMvPoly P x ^ k := by simp [evalMvPoly]
@[simp, grind =] theorem evalMvPoly_smul {d : ℕ} (c : ℝ) (P : MvPolynomial (Fin d) ℝ) (x : E^d) :
    evalMvPoly (c • P) x = c * evalMvPoly P x := by
  rw [MvPolynomial.smul_eq_C_mul, evalMvPoly_mul, evalMvPoly_C]
/-- Every multivariate polynomial induces a smooth ($C^n$) map on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_evalMvPoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (evalMvPoly P) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact (show evalMvPoly (d := d) (MvPolynomial.C a) = fun _ ↦ a by ext; simp) ▸
      contDiff_const
  | add p q hp hq =>
    exact (show evalMvPoly (p + q) = fun x ↦ evalMvPoly p x + evalMvPoly q x by ext; simp) ▸
      hp.add hq
  | mul_X p i hp =>
    let pr : E^d →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (show evalMvPoly (p * MvPolynomial.X i) = fun x ↦ evalMvPoly p x * pr x by
      ext; simp [pr]) ▸ hp.mul pr.contDiff
/-- Continuity of `evalMvPoly P` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop] theorem continuous_evalMvPoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Continuous (evalMvPoly P) := (contDiff_evalMvPoly P (n := 0)).continuous
/-- Deterministic polynomial exactness of order `p` on `Ω₀`. -/
def QuadratureRule.IsExactOrder {d J : ℕ} (Ω₀ : Set (E^d)) (p : ℕ)
    (ξ : QuadratureRule d J) : Prop :=
  ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ p →
    ξ.eval (evalMvPoly P) = ∫ y in Ω₀, evalMvPoly P y
theorem QuadratureRule.isExactOrder_def {d J : ℕ} (Ω₀ : Set (E^d)) (p : ℕ)
    (ξ : QuadratureRule d J) :
    ξ.IsExactOrder Ω₀ p = ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ p →
      ξ.eval (evalMvPoly P) = ∫ y in Ω₀, evalMvPoly P y := rfl
@[simp, grind =] theorem QuadratureRule.isExactOrder_iff {d J : ℕ} {Ω₀ : Set (E^d)} {p : ℕ}
    {ξ : QuadratureRule d J} :
    ξ.IsExactOrder Ω₀ p ↔ ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ p →
      ξ.eval (evalMvPoly P) = ∫ y in Ω₀, evalMvPoly P y := Iff.rfl
/-- Monotonicity of `QuadratureRule.IsExactOrder` in the polynomial degree `p`. -/
theorem QuadratureRule.IsExactOrder.mono {d J : ℕ} {Ω₀ : Set (E^d)} {p q : ℕ}
    {ξ : QuadratureRule d J} (hpq : p ≤ q) (hξ : ξ.IsExactOrder Ω₀ q) : ξ.IsExactOrder Ω₀ p :=
  fun P hP ↦ hξ P (hP.trans hpq)
/-- Exactness of any order `p` on `Ω₀` (`volume Ω₀ ≠ ⊤`) gives `ofReal (∑ w_j) = volume Ω₀`. -/
theorem QuadratureRule.IsExactOrder.ofReal_sum_weights_eq_volume {d J : ℕ} {Ω₀ : Set (E^d)}
    {p : ℕ} {ξ : QuadratureRule d J} (hξ : ξ.IsExactOrder Ω₀ p) (hvol : volume Ω₀ ≠ ⊤) :
    ENNReal.ofReal (∑ j : Fin J, ξ.weights j) = volume Ω₀ := by
  have h1 := hξ 1 (by simp)
  have hfun1 : evalMvPoly (1 : MvPolynomial (Fin d) ℝ) = fun _ ↦ (1 : ℝ) := by ext; simp
  have h_eval : ξ.eval (evalMvPoly 1) = ∑ j : Fin J, ξ.weights j := by
    rw [hfun1, ξ.eval_const, mul_one]
  rw [h_eval, hfun1] at h1
  rw [h1, ofReal_integral_eq_lintegral_ofReal (integrableOn_const hvol)
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one)]; simp
/-- Exactness of any order `p` on `Ω₀` (`volume Ω₀ ≠ ⊤`) gives `∑ j, ξ.weights j = |Ω₀|`. -/
theorem QuadratureRule.IsExactOrder.sum_weights_eq_volume {d J : ℕ} {Ω₀ : Set (E^d)}
    {p : ℕ} {ξ : QuadratureRule d J} (hξ : ξ.IsExactOrder Ω₀ p) (hvol : volume Ω₀ ≠ ⊤) :
    ∑ j : Fin J, ξ.weights j = (volume Ω₀).toReal := by
  have h_ofReal := hξ.ofReal_sum_weights_eq_volume hvol
  have h1 := hξ 1 (by simp)
  have hfun1 : evalMvPoly (1 : MvPolynomial (Fin d) ℝ) = fun _ ↦ (1 : ℝ) := by ext; simp
  have h_nonneg : 0 ≤ ∑ j : Fin J, ξ.weights j := by
    have h_eval : ξ.eval (evalMvPoly 1) = ∑ j : Fin J, ξ.weights j := by
      rw [hfun1, ξ.eval_const, mul_one]
    rw [← h_eval, h1, hfun1]; exact integral_nonneg fun _ ↦ zero_le_one
  simpa [ENNReal.toReal_ofReal h_nonneg] using congrArg ENNReal.toReal h_ofReal
/-- Stochastic polynomial order `p`: `μ`-almost every realization is exact of order `p` on `Ω₀`. -/
def IsStochasticOrder {d J : ℕ} (μ : Measure (QuadratureRule d J)) (Ω₀ : Set (E^d)) (p : ℕ) :
    Prop := ∀ᵐ ξ ∂μ, ξ.IsExactOrder Ω₀ p
theorem isStochasticOrder_def {d J : ℕ} (μ : Measure (QuadratureRule d J)) (Ω₀ : Set (E^d))
    (p : ℕ) : IsStochasticOrder μ Ω₀ p = (∀ᵐ ξ ∂μ, ξ.IsExactOrder Ω₀ p) := rfl
@[simp, grind =] theorem isStochasticOrder_iff {d J : ℕ} {μ : Measure (QuadratureRule d J)}
    {Ω₀ : Set (E^d)} {p : ℕ} : IsStochasticOrder μ Ω₀ p ↔ ∀ᵐ ξ ∂μ, ξ.IsExactOrder Ω₀ p := Iff.rfl
/-- Unbiasedness of `μ` on `Ω₀`: for every `f` integrable on `Ω₀`, `ξ ↦ ξ.eval f` is `μ`-integrable
with expectation `∫ y in Ω₀, f y`. -/
def IsUnbiasedRule {d J : ℕ} (μ : Measure (QuadratureRule d J)) (Ω₀ : Set (E^d)) : Prop :=
  ∀ f : E^d → ℝ, IntegrableOn f Ω₀ volume →
    Integrable (fun ξ ↦ ξ.eval f) μ ∧ ∫ ξ, ξ.eval f ∂μ = ∫ y in Ω₀, f y
theorem isUnbiasedRule_def {d J : ℕ} (μ : Measure (QuadratureRule d J)) (Ω₀ : Set (E^d)) :
    IsUnbiasedRule μ Ω₀ = ∀ f : E^d → ℝ, IntegrableOn f Ω₀ volume →
      Integrable (fun ξ ↦ ξ.eval f) μ ∧ ∫ ξ, ξ.eval f ∂μ = ∫ y in Ω₀, f y := rfl
@[simp, grind =] theorem isUnbiasedRule_iff {d J : ℕ} {μ : Measure (QuadratureRule d J)}
    {Ω₀ : Set (E^d)} : IsUnbiasedRule μ Ω₀ ↔ ∀ f : E^d → ℝ, IntegrableOn f Ω₀ volume →
      Integrable (fun ξ ↦ ξ.eval f) μ ∧ ∫ ξ, ξ.eval f ∂μ = ∫ y in Ω₀, f y := Iff.rfl

/-! ### 2. Derivative Supremum Seminorms and Affine / Nonlinear Mesh Pushforwards -/

/-- Order-`m` derivative supremum seminorm $|f|_{C^m(K)} = \sup_{z \in K} \|D_K^m f(z)\|$. -/
noncomputable def derivSupNormOn {d : ℕ} (K : Set (E^d)) (m : ℕ) (f : E^d → ℝ) : ℝ :=
  sSup ((fun z ↦ ‖iteratedFDerivWithin ℝ m f K z‖) '' K)
theorem derivSupNormOn_def {d : ℕ} (K : Set (E^d)) (m : ℕ) (f : E^d → ℝ) :
    derivSupNormOn K m f = sSup ((fun z ↦ ‖iteratedFDerivWithin ℝ m f K z‖) '' K) := rfl
/-- `derivSupNormOn K m f` is always nonnegative. -/
theorem derivSupNormOn_nonneg {d : ℕ} (K : Set (E^d)) (m : ℕ) (f : E^d → ℝ) :
    0 ≤ derivSupNormOn K m f := by
  rw [derivSupNormOn_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _
/-- On a compact `UniqueDiffOn` set `K`, `z ↦ ‖iteratedFDerivWithin ℝ m f K z‖` is bounded above
for every `f` that is $C^m$ within `K`. -/
theorem bddAbove_norm_iteratedFDerivWithin_of_isCompact {d m : ℕ} {K : Set (E^d)}
    (hK : IsCompact K) (hU : UniqueDiffOn ℝ K) {f : E^d → ℝ} (hf : ContDiffOn ℝ m f K) :
    BddAbove ((fun z ↦ ‖iteratedFDerivWithin ℝ m f K z‖) '' K) :=
  (hK.image_of_continuousOn
    (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_rfl) hU).norm).bddAbove
/-- Pointwise operator-norm bound by `derivSupNormOn` under `BddAbove`. -/
theorem norm_iteratedFDerivWithin_le_derivSupNormOn_of_bddAbove {d m : ℕ} {K : Set (E^d)}
    {f : E^d → ℝ} (hbdd : BddAbove ((fun z ↦ ‖iteratedFDerivWithin ℝ m f K z‖) '' K))
    {z : E^d} (hz : z ∈ K) : ‖iteratedFDerivWithin ℝ m f K z‖ ≤ derivSupNormOn K m f :=
  le_csSup hbdd (Set.mem_image_of_mem _ hz)
/-- Pointwise operator-norm bound by `derivSupNormOn` on compact `UniqueDiffOn` sets. -/
theorem norm_iteratedFDerivWithin_le_derivSupNormOn {d m : ℕ} {K : Set (E^d)}
    (hK : IsCompact K) (hU : UniqueDiffOn ℝ K) {f : E^d → ℝ} (hf : ContDiffOn ℝ m f K)
    {z : E^d} (hz : z ∈ K) : ‖iteratedFDerivWithin ℝ m f K z‖ ≤ derivSupNormOn K m f :=
  norm_iteratedFDerivWithin_le_derivSupNormOn_of_bddAbove
    (bddAbove_norm_iteratedFDerivWithin_of_isCompact hK hU hf) hz
/-- Restriction monotonicity of `derivSupNormOn` under `BddAbove` on convex sets of nonempty
interior. -/
theorem derivSupNormOn_mono_of_bddAbove {d m : ℕ} {K₁ K₂ : Set (E^d)} (hsub : K₁ ⊆ K₂)
    (hconv₁ : Convex ℝ K₁) (hint₁ : (interior K₁).Nonempty)
    (hconv₂ : Convex ℝ K₂) (hint₂ : (interior K₂).Nonempty) {f : E^d → ℝ}
    (hf : ContDiffOn ℝ m f K₂)
    (hbdd₂ : BddAbove ((fun z ↦ ‖iteratedFDerivWithin ℝ m f K₂ z‖) '' K₂)) :
    derivSupNormOn K₁ m f ≤ derivSupNormOn K₂ m f := by
  rw [derivSupNormOn_def]; refine csSup_le ((hint₁.mono interior_subset).image _) ?_
  rintro _ ⟨z, hz, rfl⟩; dsimp only
  rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_convex hconv₁ hint₁)
    (uniqueDiffOn_convex hconv₂ hint₂) hf hz]
  exact norm_iteratedFDerivWithin_le_derivSupNormOn_of_bddAbove hbdd₂ (hsub hz)
/-- Restriction monotonicity of `derivSupNormOn` when `K₂` is compact and convex with nonempty
interior. -/
theorem derivSupNormOn_mono {d m : ℕ} {K₁ K₂ : Set (E^d)} (hsub : K₁ ⊆ K₂)
    (hconv₁ : Convex ℝ K₁) (hint₁ : (interior K₁).Nonempty)
    (hconv₂ : Convex ℝ K₂) (hint₂ : (interior K₂).Nonempty) (hK₂ : IsCompact K₂)
    {f : E^d → ℝ} (hf : ContDiffOn ℝ m f K₂) :
    derivSupNormOn K₁ m f ≤ derivSupNormOn K₂ m f :=
  derivSupNormOn_mono_of_bddAbove hsub hconv₁ hint₁ hconv₂ hint₂ hf
    (bddAbove_norm_iteratedFDerivWithin_of_isCompact hK₂ (uniqueDiffOn_convex hconv₂ hint₂) hf)
/-- An orientation-preserving affine mesh element $\mathcal{A}(z) = y + A z$ in `ℝ^d`. -/
@[ext]
structure AffineElement (d : ℕ) where
  /-- Invertible linear part $A : \mathbb{R}^d \simeq_L \mathbb{R}^d$. -/
  linear : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)
  /-- Translation vector $y \in \mathbb{R}^d$. -/
  shift : EuclideanSpace ℝ (Fin d)
  /-- Positive-orientation condition $\det(A) > 0$. -/
  det_pos : 0 < LinearMap.det linear.toLinearMap

namespace AffineElement

/-- Forward affine map $z \mapsto y + A z$ associated with `A : AffineElement d`. -/
def toMap {d : ℕ} (A : AffineElement d) (z : E^d) : E^d := A.shift + A.linear z
theorem toMap_def {d : ℕ} (A : AffineElement d) (z : E^d) : A.toMap z = A.shift + A.linear z :=
  rfl
@[simp, grind =] theorem toMap_apply {d : ℕ} (A : AffineElement d) (z : E^d) :
    A.toMap z = A.shift + A.linear z := rfl
/-- Continuity of `AffineElement.toMap`. -/
@[fun_prop] theorem continuous_toMap {d : ℕ} (A : AffineElement d) : Continuous A.toMap :=
  continuous_const.add A.linear.continuous
/-- `AffineElement.toMap` is smooth of arbitrary order. -/
theorem contDiff_toMap {d : ℕ} (A : AffineElement d) (n : WithTop ℕ∞) : ContDiff ℝ n A.toMap :=
  contDiff_const.add A.linear.contDiff
/-- Canonical homeomorphism $z \mapsto y + A z$ induced by `A : AffineElement d`. -/
def toHomeomorph {d : ℕ} (A : AffineElement d) : E^d ≃ₜ E^d where
  toFun := A.toMap
  invFun x := A.linear.symm (x - A.shift)
  left_inv _ := by simp [toMap]
  right_inv _ := by simp [toMap]
  continuous_toFun := A.continuous_toMap
  continuous_invFun := A.linear.symm.continuous.comp (continuous_id.sub continuous_const)
@[simp] theorem coe_toHomeomorph {d : ℕ} (A : AffineElement d) :
    (A.toHomeomorph : E^d → E^d) = A.toMap := rfl
@[simp] theorem toHomeomorph_symm_apply {d : ℕ} (A : AffineElement d) (x : E^d) :
    A.toHomeomorph.symm x = A.linear.symm (x - A.shift) := rfl
/-- Physical mesh element $E = \mathcal{A}(\Omega_0) = \{y + A z : z \in \Omega_0\}$. -/
def region {d : ℕ} (A : AffineElement d) (Ω₀ : Set (E^d)) : Set (E^d) := A.toMap '' Ω₀
theorem region_def {d : ℕ} (A : AffineElement d) (Ω₀ : Set (E^d)) :
    A.region Ω₀ = A.toMap '' Ω₀ := rfl
/-- Closure commutes with `AffineElement.region`. -/
theorem closure_region {d : ℕ} (A : AffineElement d) (Ω₀ : Set (E^d)) :
    closure (A.region Ω₀) = A.toMap '' closure Ω₀ := (A.toHomeomorph.image_closure Ω₀).symm
/-- Interior commutes with `AffineElement.region`. -/
theorem interior_region {d : ℕ} (A : AffineElement d) (Ω₀ : Set (E^d)) :
    interior (A.region Ω₀) = A.toMap '' interior Ω₀ := (A.toHomeomorph.image_interior Ω₀).symm
/-- `AffineElement.toMap` preserves convexity. -/
theorem convex_image_toMap {d : ℕ} (A : AffineElement d) {S : Set (E^d)} (hS : Convex ℝ S) :
    Convex ℝ (A.toMap '' S) := by
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
  refine ⟨a • z₁ + b • z₂, hS hz₁ hz₂ ha hb hab, ?_⟩
  simp only [toMap_apply, map_add, map_smul, smul_add]
  conv_lhs => rw [← one_smul ℝ A.shift, ← hab, add_smul]
  abel
/-- `AffineElement.region` preserves boundedness. -/
theorem isBounded_region {d : ℕ} (A : AffineElement d) {Ω₀ : Set (E^d)}
    (hbdd : Bornology.IsBounded Ω₀) : Bornology.IsBounded (A.region Ω₀) := by
  rw [Metric.isBounded_iff] at hbdd ⊢
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨‖(A.linear : E^d →L[ℝ] E^d)‖ * max C 0, ?_⟩
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
  have hsub_eq : A.toMap z₁ - A.toMap z₂ = A.linear (z₁ - z₂) := by simp [toMap, ← map_sub]
  rw [dist_eq_norm, hsub_eq]
  refine (A.linear.toContinuousLinearMap.le_opNorm _).trans ?_
  rw [← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left ((hC hz₁ hz₂).trans (le_max_left C 0)) (norm_nonneg _)
/-- `AffineElement.region` preserves measurability. -/
theorem measurableSet_region {d : ℕ} (A : AffineElement d) {Ω₀ : Set (E^d)}
    (hΩ₀ : MeasurableSet Ω₀) : MeasurableSet (A.region Ω₀) :=
  A.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hΩ₀
/-- Jacobian determinant $\det(A) > 0$ of `A : AffineElement d`. -/
noncomputable def det {d : ℕ} (A : AffineElement d) : ℝ := LinearMap.det A.linear.toLinearMap
theorem det_def {d : ℕ} (A : AffineElement d) : A.det = LinearMap.det A.linear.toLinearMap := rfl
/-- Positivity of `AffineElement.det`. -/
theorem det_pos' {d : ℕ} (A : AffineElement d) : 0 < A.det := A.det_pos
/-- Spectral/operator condition number $\|A\|\,\|A^{-1}\|$ of `A : AffineElement d`. -/
noncomputable def condNumber {d : ℕ} (A : AffineElement d) : ℝ :=
  ‖(A.linear : E^d →L[ℝ] E^d)‖ * ‖(A.linear.symm : E^d →L[ℝ] E^d)‖
theorem condNumber_def {d : ℕ} (A : AffineElement d) :
    A.condNumber = ‖(A.linear : E^d →L[ℝ] E^d)‖ * ‖(A.linear.symm : E^d →L[ℝ] E^d)‖ := rfl
/-- Nonnegativity of `AffineElement.condNumber`. -/
theorem condNumber_nonneg {d : ℕ} (A : AffineElement d) : 0 ≤ A.condNumber :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)
/-- Affine pushforward $\mathcal{A}_\star \xi = ((y + A x_j)_j, (\det(A) w_j)_j)$ of `ξ`. -/
noncomputable def pushRule {d J : ℕ} (A : AffineElement d) (ξ : QuadratureRule d J) :
    QuadratureRule d J := ⟨fun j ↦ A.toMap (ξ.nodes j), fun j ↦ A.det * ξ.weights j⟩
theorem pushRule_def {d J : ℕ} (A : AffineElement d) (ξ : QuadratureRule d J) :
    A.pushRule ξ = ⟨fun j ↦ A.toMap (ξ.nodes j), fun j ↦ A.det * ξ.weights j⟩ := rfl
@[simp, grind =] theorem pushRule_nodes {d J : ℕ} (A : AffineElement d)
    (ξ : QuadratureRule d J) (j : Fin J) : (A.pushRule ξ).nodes j = A.toMap (ξ.nodes j) := rfl
@[simp, grind =] theorem pushRule_weights {d J : ℕ} (A : AffineElement d)
    (ξ : QuadratureRule d J) (j : Fin J) : (A.pushRule ξ).weights j = A.det * ξ.weights j := rfl
/-- Continuity of `AffineElement.pushRule`. -/
theorem continuous_pushRule {d J : ℕ} (A : AffineElement d) : Continuous (A.pushRule (J := J)) :=
  QuadratureRule.continuous_mk
    (continuous_pi fun j ↦ A.continuous_toMap.comp
      ((continuous_apply j).comp QuadratureRule.continuous_nodes))
    (continuous_pi fun j ↦ continuous_const.mul
      ((continuous_apply j).comp QuadratureRule.continuous_weights))
/-- Measurability of `AffineElement.pushRule`. -/
theorem measurable_pushRule {d J : ℕ} (A : AffineElement d) : Measurable (A.pushRule (J := J)) :=
  A.continuous_pushRule.measurable
/-- Evaluating `A.pushRule ξ` on `f` scales master evaluation on `z ↦ f (A.toMap z)` by `A.det`. -/
@[simp, grind =] theorem pushRule_eval {d J : ℕ} (A : AffineElement d)
    (ξ : QuadratureRule d J) (f : E^d → ℝ) :
    (A.pushRule ξ).eval f = A.det * ξ.eval (fun z ↦ f (A.toMap z)) := by
  rw [QuadratureRule.eval_def, QuadratureRule.eval_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [pushRule_weights, pushRule_nodes, mul_assoc]
private lemma map_toHomeomorph_symm_volume {d : ℕ} (A : AffineElement d) :
    Measure.map A.toHomeomorph.symm (volume : Measure (E^d)) = ENNReal.ofReal A.det • volume := by
  have hcomp : (A.toHomeomorph.symm : E^d → E^d) =
      (A.linear.symm.toLinearMap : E^d → E^d) ∘ fun x ↦ -A.shift + x := by
    ext x; simp [sub_eq_neg_add]
  have hmeas_lin : Measurable (A.linear.symm.toLinearMap : E^d → E^d) :=
    A.linear.symm.continuous.measurable
  have hdet_symm : LinearMap.det A.linear.symm.toLinearMap = A.det⁻¹ :=
    LinearEquiv.det_coe_symm A.linear.toLinearEquiv
  have hdet_ne : LinearMap.det A.linear.symm.toLinearMap ≠ 0 :=
    hdet_symm ▸ inv_ne_zero A.det_pos'.ne'
  rw [hcomp, ← Measure.map_map hmeas_lin (measurable_const_add (-A.shift)), map_add_left_eq_self,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne, hdet_symm, inv_inv,
    abs_of_pos A.det_pos']
/-- Lebesgue measure of `A.region Ω₀` equals `ENNReal.ofReal A.det * volume Ω₀`. -/
theorem volume_region {d : ℕ} (A : AffineElement d) (Ω₀ : Set (E^d)) :
    volume (A.region Ω₀) = ENNReal.ofReal A.det * volume Ω₀ := by
  have hpre : A.region Ω₀ = A.toHomeomorph.symm ⁻¹' Ω₀ :=
    A.toHomeomorph.toEquiv.image_eq_preimage_symm Ω₀
  have hmap : Measure.map A.toHomeomorph.symm volume Ω₀ = volume (A.toHomeomorph.symm ⁻¹' Ω₀) :=
    A.toHomeomorph.symm.toMeasurableEquiv.map_apply Ω₀
  rw [hpre, ← hmap, map_toHomeomorph_symm_volume, smul_apply, smul_eq_mul]
/-- Real Lebesgue volume of `A.region Ω₀` equals `A.det * (volume Ω₀).toReal`. -/
theorem volume_region_toReal {d : ℕ} (A : AffineElement d) (Ω₀ : Set (E^d)) :
    (volume (A.region Ω₀)).toReal = A.det * (volume Ω₀).toReal := by
  rw [A.volume_region, ENNReal.toReal_mul, ENNReal.toReal_ofReal A.det_pos'.le]
/-- Integrability on `A.region Ω₀` is equivalent to integrability of `z ↦ f (A.toMap z)` on `Ω₀`. -/
theorem integrableOn_region_iff {d : ℕ} (A : AffineElement d) (Ω₀ : Set (E^d)) (f : E^d → ℝ) :
    IntegrableOn f (A.region Ω₀) volume ↔ IntegrableOn (fun z ↦ f (A.toMap z)) Ω₀ volume := by
  let e := A.toHomeomorph.toMeasurableEquiv
  have hpre : A.region Ω₀ = e.symm ⁻¹' Ω₀ := A.toHomeomorph.toEquiv.image_eq_preimage_symm Ω₀
  have hf_eq : f = (fun z ↦ f (A.toMap z)) ∘ e.symm :=
    funext fun x ↦ (congrArg f (A.toHomeomorph.apply_symm_apply x)).symm
  have hc₀ : ENNReal.ofReal A.det ≠ 0 := (ENNReal.ofReal_pos.mpr A.det_pos').ne'
  have hmap : Measure.map e.symm (volume : Measure (E^d)) = ENNReal.ofReal A.det • volume :=
    map_toHomeomorph_symm_volume A
  rw [hpre]; conv_lhs => rw [hf_eq]
  rw [IntegrableOn, ← e.symm.measurableEmbedding.integrable_map_iff,
    ← e.symm.measurableEmbedding.restrict_map, hmap, Measure.restrict_smul,
    integrable_smul_measure hc₀ ENNReal.ofReal_ne_top]; rfl
/-- Affine change-of-variables identity on `A.region Ω₀`. -/
theorem setIntegral_region {d : ℕ} (A : AffineElement d) (Ω₀ : Set (E^d)) (f : E^d → ℝ) :
    ∫ x in A.region Ω₀, f x = A.det * ∫ z in Ω₀, f (A.toMap z) := by
  let e := A.toHomeomorph.toMeasurableEquiv
  have hpre : A.region Ω₀ = e.symm ⁻¹' Ω₀ := A.toHomeomorph.toEquiv.image_eq_preimage_symm Ω₀
  have hmap : Measure.map e.symm (volume : Measure (E^d)) = ENNReal.ofReal A.det • volume :=
    map_toHomeomorph_symm_volume A
  have hf_eq : f = fun x ↦ f (A.toMap (e.symm x)) :=
    funext fun x ↦ (congrArg f (A.toHomeomorph.apply_symm_apply x)).symm
  have hint_eq := (e.symm.measurableEmbedding.integral_map
    (μ := (volume : Measure (E^d)).restrict (e.symm ⁻¹' Ω₀))
    (g := fun z ↦ f (A.toMap z))).symm
  rw [hpre]; conv_lhs => rw [hf_eq]
  rw [hint_eq, ← e.symm.measurableEmbedding.restrict_map, hmap, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal A.det_pos'.le, smul_eq_mul]
/-- Chain-rule bound on `derivSupNormOn` under composition with `AffineElement.toMap` on a
compact convex set `K` with nonempty interior. -/
theorem derivSupNormOn_comp_toMap_le {d m : ℕ} (A : AffineElement d) {K : Set (E^d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty) {f : E^d → ℝ}
    (hf : ContDiffOn ℝ m f (A.toMap '' K)) :
    derivSupNormOn K m (fun z ↦ f (A.toMap z)) ≤
      ‖(A.linear : E^d →L[ℝ] E^d)‖ ^ m * derivSupNormOn (A.toMap '' K) m f := by
  let s : Set (E^d) := A.linear '' K
  have hs_pre : A.linear ⁻¹' s = K := Set.preimage_image_eq K A.linear.injective
  have hs_uniq : UniqueDiffOn ℝ s := by
    have hsymm : A.linear.symm ⁻¹' K = s := Set.ext fun x ↦
      ⟨fun hx ↦ ⟨A.linear.symm x, hx, A.linear.apply_symm_apply x⟩,
        fun ⟨_, hz, h⟩ ↦ by simpa [← h] using hz⟩
    exact hsymm ▸ A.linear.symm.uniqueDiffOn_preimage_iff.mpr (uniqueDiffOn_convex hconv hint)
  have hshift_s : A.shift +ᵥ s = A.toMap '' K := by
    ext x; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, s, Set.mem_image, toMap_apply]
    exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, by rw [h]; abel⟩, fun ⟨z, hz, h⟩ ↦ ⟨z, hz, by rw [← h]; abel⟩⟩
  have hbdd := bddAbove_norm_iteratedFDerivWithin_of_isCompact (hK.image A.continuous_toMap)
    (uniqueDiffOn_convex (A.convex_image_toMap hconv)
      ((A.toHomeomorph.image_interior K).symm ▸ hint.image _)) hf
  rw [derivSupNormOn_def]; refine csSup_le ((hint.mono interior_subset).image _) ?_
  rintro _ ⟨z, hz, rfl⟩; dsimp only
  have hfun : (fun w ↦ f (A.toMap w)) = (fun u ↦ f (A.shift + u)) ∘ A.linear := rfl
  have hchain : iteratedFDerivWithin ℝ m (fun w ↦ f (A.toMap w)) K z =
      (iteratedFDerivWithin ℝ m f (A.toMap '' K) (A.toMap z)).compContinuousLinearMap
        fun _ ↦ (A.linear : E^d →L[ℝ] E^d) := by
    conv_lhs => rw [hfun, ← hs_pre]
    rw [A.linear.iteratedFDerivWithin_comp_right _ hs_uniq (Set.mem_image_of_mem _ hz) m,
      iteratedFDerivWithin_comp_add_left, hshift_s, toMap_apply]
  rw [hchain]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_fin, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (norm_iteratedFDerivWithin_le_derivSupNormOn_of_bddAbove hbdd (Set.mem_image_of_mem _ hz))
    (pow_nonneg (norm_nonneg _) _)

end AffineElement
/-- Nonlinear pullback quadrature $\sum_{j=1}^J w_j |\det D\varphi(x_j)| f(\varphi(x_j))$. -/
noncomputable def nonlinearPullbackEval {d J : ℕ} (φ : E^d → E^d) (ξ : QuadratureRule d J)
    (f : E^d → ℝ) : ℝ :=
  ∑ j : Fin J, ξ.weights j * |(fderiv ℝ φ (ξ.nodes j)).det| * f (φ (ξ.nodes j))
theorem nonlinearPullbackEval_def {d J : ℕ} (φ : E^d → E^d) (ξ : QuadratureRule d J)
    (f : E^d → ℝ) :
    nonlinearPullbackEval φ ξ f =
      ∑ j : Fin J, ξ.weights j * |(fderiv ℝ φ (ξ.nodes j)).det| * f (φ (ξ.nodes j)) := rfl
/-- `nonlinearPullbackEval` coincides with master evaluation on the Jacobian-weighted pullback. -/
theorem nonlinearPullbackEval_eq_eval {d J : ℕ} (φ : E^d → E^d) (ξ : QuadratureRule d J)
    (f : E^d → ℝ) :
    nonlinearPullbackEval φ ξ f = ξ.eval (fun z ↦ |(fderiv ℝ φ z).det| * f (φ z)) := by
  rw [nonlinearPullbackEval_def, QuadratureRule.eval_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
/-- Global finite-element mesh quadrature sum $\sum_{n=1}^{N_e} Q(\mathcal{A}_{n\star}\xi_n, f)$. -/
noncomputable def meshEval {d J N_e : ℕ} (elems : Fin N_e → AffineElement d)
    (ξ : Fin N_e → QuadratureRule d J) (f : E^d → ℝ) : ℝ :=
  ∑ n : Fin N_e, ((elems n).pushRule (ξ n)).eval f
theorem meshEval_def {d J N_e : ℕ} (elems : Fin N_e → AffineElement d)
    (ξ : Fin N_e → QuadratureRule d J) (f : E^d → ℝ) :
    meshEval elems ξ f = ∑ n : Fin N_e, ((elems n).pushRule (ξ n)).eval f := rfl

/-! ### 3. Master-Element Taylor Error Bound -/

private lemma add_smul_sub_mem_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {y w : E} (hy : y ∈ S) (hw : w ∈ S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : y + t • (w - y) ∈ S := by
  have hcomb : (1 - t) • y + t • w = y + t • (w - y) := by rw [sub_smul, one_smul, smul_sub]; abel
  exact hcomb ▸ hS hy hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
private lemma continuousMultilinearMap_apply_const_eq_sum_single {d k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E^d) ℝ) (z : E^d) :
    L (fun _ ↦ z) = ∑ w : Fin k → Fin d, (∏ r : Fin k, z (w r)) *
      L (fun r ↦ EuclideanSpace.single (w r) 1) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hz : (fun _ : Fin k ↦ z) = fun _ ↦ ∑ j : Fin d, z j • EuclideanSpace.single j (1 : ℝ) := by
    ext r j; simpa [b] using congrFun (congrArg WithLp.ofLp ((b.sum_repr z).symm)) j
  conv_lhs => rw [hz, L.map_sum]; simp only [L.map_smul_univ, smul_eq_mul]
private noncomputable def multilinearMvPoly {d k : ℕ} (z₀ : E^d)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E^d) ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ w : Fin k → Fin d, MvPolynomial.C (L (fun r ↦ EuclideanSpace.single (w r) 1)) *
    ∏ r : Fin k, (MvPolynomial.X (w r) - MvPolynomial.C (z₀ (w r)))
private lemma evalMvPoly_multilinearMvPoly {d k : ℕ} (z₀ : E^d)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E^d) ℝ) (y : E^d) :
    evalMvPoly (multilinearMvPoly z₀ L) y = L (fun _ ↦ y - z₀) := by
  rw [multilinearMvPoly, evalMvPoly_def, map_sum,
    continuousMultilinearMap_apply_const_eq_sum_single]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_sub, MvPolynomial.eval_X, PiLp.sub_apply]
  exact mul_comm _ _
private lemma totalDegree_multilinearMvPoly_le {d k : ℕ} (z₀ : E^d)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E^d) ℝ) :
    (multilinearMvPoly z₀ L).totalDegree ≤ k := by
  rw [multilinearMvPoly]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun w _ ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have h1 : ∑ r : Fin k, (MvPolynomial.X (w r) - MvPolynomial.C (z₀ (w r))).totalDegree ≤
      ∑ _ : Fin k, 1 := Finset.sum_le_sum fun r _ ↦ by
    rw [sub_eq_add_neg, ← (MvPolynomial.C (R := ℝ) (σ := Fin d)).map_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X (w r)).le
      (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans (h1.trans_eq (by simp))
private noncomputable def taylorMvPoly {d : ℕ} (p : ℕ) (K : Set (E^d)) (z₀ : E^d)
    (f : E^d → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ k ∈ Finset.range (p + 1),
    (k.factorial : ℝ)⁻¹ • multilinearMvPoly z₀ (iteratedFDerivWithin ℝ k f K z₀)
private lemma evalMvPoly_taylorMvPoly {d : ℕ} (p : ℕ) (K : Set (E^d)) (z₀ : E^d)
    (f : E^d → ℝ) (y : E^d) :
    evalMvPoly (taylorMvPoly p K z₀ f) y =
      ∑ k ∈ Finset.range (p + 1),
        (k.factorial : ℝ)⁻¹ * iteratedFDerivWithin ℝ k f K z₀ (fun _ ↦ y - z₀) := by
  rw [taylorMvPoly, evalMvPoly_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, ← evalMvPoly_def,
    evalMvPoly_multilinearMvPoly]
private lemma totalDegree_taylorMvPoly_le {d : ℕ} (p : ℕ) (K : Set (E^d)) (z₀ : E^d)
    (f : E^d → ℝ) : (taylorMvPoly p K z₀ f).totalDegree ≤ p := by
  rw [taylorMvPoly]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  exact (MvPolynomial.totalDegree_smul_le _ _).trans
    ((totalDegree_multilinearMvPoly_le z₀ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
private lemma hasDerivWithinAt_iteratedFDerivWithin_segment {d : ℕ} {K : Set (E^d)}
    (hconv : Convex ℝ K) (hU : UniqueDiffOn ℝ K) {n k : ℕ} {f : E^d → ℝ}
    (hf : ContDiffOn ℝ (n + 1) f K) (hk : k ≤ n) {z₀ y : E^d} (hz₀ : z₀ ∈ K) (hy : y ∈ K)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun s : ℝ ↦ iteratedFDerivWithin ℝ k f K (z₀ + s • (y - z₀)) (fun _ ↦ y - z₀))
      (iteratedFDerivWithin ℝ (k + 1) f K (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀))
      (Set.Icc 0 1) t := by
  have hmaps : Set.MapsTo (fun s : ℝ ↦ z₀ + s • (y - z₀)) (Set.Icc 0 1) K :=
    fun _ hs ↦ add_smul_sub_mem_of_convex hconv hz₀ hy hs
  have hlt : (k : WithTop ℕ∞) < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_of_le hk
  have hdiff := (hf.differentiableOn_iteratedFDerivWithin hlt hU _ (hmaps ht)).hasFDerivWithinAt
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E^d) ℝ (fun _ ↦ y - z₀)
  have hγ : HasDerivWithinAt (fun s : ℝ ↦ z₀ + s • (y - z₀)) (y - z₀) (Set.Icc 0 1) t := by
    simpa using ((hasDerivWithinAt_id t (Set.Icc (0 : ℝ) 1)).smul_const (y - z₀)).const_add z₀
  exact (ev.hasFDerivAt.comp_hasFDerivWithinAt (z₀ + t • (y - z₀)) hdiff).comp_hasDerivWithinAt
    t hγ hmaps
private lemma continuousOn_iteratedFDerivWithin_segment {d : ℕ} {K : Set (E^d)}
    (hconv : Convex ℝ K) (hU : UniqueDiffOn ℝ K) {m k : ℕ} {f : E^d → ℝ}
    (hf : ContDiffOn ℝ m f K) (hk : k ≤ m) {z₀ y : E^d} (hz₀ : z₀ ∈ K) (hy : y ∈ K) :
    ContinuousOn (fun s : ℝ ↦ iteratedFDerivWithin ℝ k f K (z₀ + s • (y - z₀)) (fun _ ↦ y - z₀))
      (Set.Icc 0 1) :=
  ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hU).comp
    (by fun_prop : Continuous fun s : ℝ ↦ z₀ + s • (y - z₀)).continuousOn
    (fun _ hs ↦ add_smul_sub_mem_of_convex hconv hz₀ hy hs)).eval_const _
private lemma sub_evalMvPoly_taylorMvPoly_eq_integral {d p : ℕ} {K : Set (E^d)}
    (hconv : Convex ℝ K) (hU : UniqueDiffOn ℝ K) {f : E^d → ℝ}
    (hf : ContDiffOn ℝ (p + 1) f K) {z₀ y : E^d} (hz₀ : z₀ ∈ K) (hy : y ∈ K) :
    f y - evalMvPoly (taylorMvPoly p K z₀ f) y =
      (p.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ p * iteratedFDerivWithin ℝ (p + 1) f K (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀) := by
  suffices h : ∀ k : ℕ, ContDiffOn ℝ (k + 1 : ℕ) f K →
      f y = evalMvPoly (taylorMvPoly k K z₀ f) y + (k.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ k * iteratedFDerivWithin ℝ (k + 1) f K (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀) by
    linarith [h p hf]
  intro k; induction k with
  | zero =>
    intro hfk
    have hcont0 := continuousOn_iteratedFDerivWithin_segment hconv hU hfk (Nat.zero_le 1) hz₀ hy
    have hcont1 := continuousOn_iteratedFDerivWithin_segment hconv hU hfk le_rfl hz₀ hy
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt
        (fun s : ℝ ↦ iteratedFDerivWithin ℝ 0 f K (z₀ + s • (y - z₀)) (fun _ ↦ y - z₀))
        (iteratedFDerivWithin ℝ 1 f K (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀)) (Set.Ioi t) t :=
      fun t ht ↦ (hasDerivWithinAt_iteratedFDerivWithin_segment hconv hU hfk le_rfl hz₀ hy
        (Set.Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hcont0
      hderiv (hcont1.mono (by simp)).intervalIntegrable
    rw [evalMvPoly_taylorMvPoly]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_mul, pow_zero, zero_add, iteratedFDerivWithin_zero_apply, zero_smul, add_zero, one_smul,
      add_sub_cancel] at hftc ⊢; linarith
  | succ k ih =>
    intro hfk
    have hprev := ih (hfk.of_le (by exact_mod_cast Nat.le_succ (k + 1)))
    let u : ℕ → ℝ → ℝ := fun j t ↦ (j.factorial : ℝ)⁻¹ * (1 - t) ^ j
    let v : ℕ → ℝ → ℝ :=
      fun j t ↦ iteratedFDerivWithin ℝ j f K (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀)
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivWithinAt (u (k + 1)) (-u k t) (Set.uIcc 0 1) t := fun t _ ↦ by
      have hcoef : -((k.factorial : ℝ)⁻¹ * (1 - t) ^ k) =
          ((k + 1).factorial : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) * (1 - t) ^ k * (-1)) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
      dsimp only [u]; rw [hcoef]
      have hsub_t : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      exact ((hsub_t.pow (k + 1)).const_mul
        (((k + 1).factorial : ℝ)⁻¹)).hasDerivWithinAt.congr_deriv (by simp)
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivWithinAt (v (k + 1)) (v (k + 2) t) (Set.uIcc 0 1) t := by
      rw [Set.uIcc_of_le zero_le_one]
      exact fun t ht ↦ hasDerivWithinAt_iteratedFDerivWithin_segment hconv hU hfk le_rfl hz₀ hy ht
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv
      ((by fun_prop : Continuous fun t ↦ -u k t).intervalIntegrable 0 1)
      (((continuousOn_iteratedFDerivWithin_segment hconv hU hfk le_rfl hz₀ hy).mono
        (by simp)).intervalIntegrable)
    rw [(show u (k + 1) 1 * v (k + 1) 1 - u (k + 1) 0 * v (k + 1) 0 =
        -((k + 1).factorial : ℝ)⁻¹ * iteratedFDerivWithin ℝ (k + 1) f K z₀ (fun _ ↦ y - z₀) by
        simp [u, v]),
      (show (∫ t in (0 : ℝ)..1, -u k t * v (k + 1) t) =
        -(k.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ k * v (k + 1) t by
        rw [(show (fun t ↦ -u k t * v (k + 1) t) =
          fun t ↦ -(k.factorial : ℝ)⁻¹ * ((1 - t) ^ k * v (k + 1) t) by ext; dsimp [u]; ring),
          intervalIntegral.integral_const_mul]),
      (show (∫ t in (0 : ℝ)..1, u (k + 1) t * v (k + 2) t) =
        ((k + 1).factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ (k + 1) * v (k + 2) t by
        simp_rw [u, mul_assoc, intervalIntegral.integral_const_mul])] at hibp
    rw [evalMvPoly_taylorMvPoly] at hprev ⊢; rw [Finset.sum_range_succ]; dsimp only [v] at hibp
    linarith
private lemma integral_one_sub_pow (p : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ p = ((p + 1 : ℕ) : ℝ)⁻¹ := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ (p + 1) / ((p + 1 : ℕ) : ℝ))) ((1 - t) ^ p) t :=
    fun t ↦ by
    have hsub_t : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    refine (((hsub_t.pow (p + 1)).div_const ((p + 1 : ℕ) : ℝ)).neg).congr_deriv ?_
    have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
    simp only [Nat.add_sub_cancel]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ p).intervalIntegrable 0 1)]; simp [one_div]
private lemma abs_sub_evalMvPoly_taylorMvPoly_le {d p : ℕ} {K : Set (E^d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hU : UniqueDiffOn ℝ K) {f : E^d → ℝ}
    (hf : ContDiffOn ℝ (p + 1) f K) {z₀ y : E^d} (hz₀ : z₀ ∈ K) (hy : y ∈ K) :
    |f y - evalMvPoly (taylorMvPoly p K z₀ f) y| ≤
      derivSupNormOn K (p + 1) f / ((p + 1).factorial : ℝ) * ‖y - z₀‖ ^ (p + 1) := by
  rw [sub_evalMvPoly_taylorMvPoly_eq_integral hconv hU hf hz₀ hy, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  let M := derivSupNormOn K (p + 1) f
  have hpoint : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) ^ p * iteratedFDerivWithin ℝ (p + 1) f K (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀)‖ ≤
        (1 - t) ^ p * (M * ‖y - z₀‖ ^ (p + 1)) := fun t ht ↦ by
    have ht_Icc := Set.Ioc_subset_Icc_self ht
    have hnonneg : 0 ≤ (1 - t) ^ p := pow_nonneg (sub_nonneg.mpr ht_Icc.2) p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg]
    refine mul_le_mul_of_nonneg_left ?_ hnonneg
    rw [← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Finset.prod_const, Finset.card_fin]
    exact mul_le_mul_of_nonneg_right
      (norm_iteratedFDerivWithin_le_derivSupNormOn hK hU hf
        (add_smul_sub_mem_of_convex hconv hz₀ hy ht_Icc)) (pow_nonneg (norm_nonneg _) _)
  have hcont_maj : Continuous fun t : ℝ ↦ (1 - t) ^ p * (M * ‖y - z₀‖ ^ (p + 1)) := by fun_prop
  have hint_bound := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (Filter.Eventually.of_forall fun t ht ↦ hpoint t ht) (hcont_maj.intervalIntegrable 0 1)
  rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, integral_one_sub_pow] at hint_bound
  refine (mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [Nat.factorial_succ, Nat.cast_mul]; ring
/-- **Centered master-element Taylor error bound**: for a bounded convex measurable master element
`Ω₀` with nonempty interior, a center `z₀ ∈ closure Ω₀`, and a `J`-point quadrature rule `ξ`
supported in `closure Ω₀` with nonnegative weights and polynomial exactness order `p`, every
`f ∈ C^{p+1}(closure Ω₀)` satisfies
$|Q(\xi, f) - \int_{\Omega_0} f| \le \frac{|\Omega_0| (\mathrm{diam}\,\Omega_0)^{p+1} +
\int_{\Omega_0} \|y - z_0\|^{p+1}\,\mathrm{d}y}{(p+1)!} |f|_{C^{p+1}(\overline{\Omega}_0)}$. -/
theorem abs_eval_sub_setIntegral_le_of_isExactOrder_center {d J p : ℕ} {Ω₀ : Set (E^d)}
    (hconv : Convex ℝ Ω₀) (hbdd : Bornology.IsBounded Ω₀) (hint : (interior Ω₀).Nonempty)
    (hmeas : MeasurableSet Ω₀) {ξ : QuadratureRule d J} (hsupp : ξ.SupportedIn (closure Ω₀))
    (hnonneg : ξ.HasNonnegWeights) (hexact : ξ.IsExactOrder Ω₀ p) {z₀ : E^d}
    (hz₀ : z₀ ∈ closure Ω₀) {f : E^d → ℝ} (hf : ContDiffOn ℝ (p + 1) f (closure Ω₀)) :
    |ξ.eval f - ∫ y in Ω₀, f y| ≤
      (((volume Ω₀).toReal * (Metric.diam Ω₀) ^ (p + 1) +
        ∫ y in Ω₀, ‖y - z₀‖ ^ (p + 1)) / ((p + 1).factorial : ℝ)) *
        derivSupNormOn (closure Ω₀) (p + 1) f := by
  let K := closure Ω₀
  have hK_compact : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hK_uniq : UniqueDiffOn ℝ K :=
    uniqueDiffOn_convex hconv.closure (hint.mono (interior_mono subset_closure))
  let P := taylorMvPoly p K z₀ f
  let R : E^d → ℝ := fun y ↦ f y - evalMvPoly P y
  have hf_int : IntegrableOn f Ω₀ volume :=
    (hf.continuousOn.integrableOn_compact hK_compact).mono_set subset_closure
  have hP_int : IntegrableOn (evalMvPoly P) Ω₀ volume :=
    ((continuous_evalMvPoly P).continuousOn.integrableOn_compact hK_compact).mono_set subset_closure
  have herr_eq : ξ.eval f - ∫ y in Ω₀, f y = ξ.eval R - ∫ y in Ω₀, R y := by
    linarith [ξ.eval_sub f (evalMvPoly P), integral_sub hf_int hP_int,
      hexact P (totalDegree_taylorMvPoly_le p K z₀ f)]
  let M := derivSupNormOn K (p + 1) f
  have hR_bound : ∀ y ∈ K, |R y| ≤ M / ((p + 1).factorial : ℝ) * ‖y - z₀‖ ^ (p + 1) :=
    fun y hy ↦ abs_sub_evalMvPoly_taylorMvPoly_le hK_compact hconv.closure hK_uniq hf hz₀ hy
  have hR_diam : ∀ y ∈ K, |R y| ≤ M / ((p + 1).factorial : ℝ) * (Metric.diam Ω₀) ^ (p + 1) :=
    fun y hy ↦ (hR_bound y hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (by
        rw [← dist_eq_norm, ← Metric.diam_closure]
        exact Metric.dist_le_diam_of_mem hbdd.closure hy hz₀) (p + 1))
      (div_nonneg (derivSupNormOn_nonneg K (p + 1) f) (Nat.cast_nonneg _)))
  have hQ_bound : |ξ.eval R| ≤
      (volume Ω₀).toReal * (Metric.diam Ω₀) ^ (p + 1) / ((p + 1).factorial : ℝ) * M := by
    have hsum : ∑ j : Fin J, |ξ.weights j * R (ξ.nodes j)| ≤
        ∑ j : Fin J, ξ.weights j * (M / ((p + 1).factorial : ℝ) * (Metric.diam Ω₀) ^ (p + 1)) :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (hnonneg j)]
        exact mul_le_mul_of_nonneg_left (hR_diam _ (hsupp j)) (hnonneg j)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans_eq
      (by rw [← Finset.sum_mul, hexact.sum_weights_eq_volume hbdd.measure_lt_top.ne]; ring))
  have hpow_int : IntegrableOn (fun y ↦ ‖y - z₀‖ ^ (p + 1)) Ω₀ volume :=
    (((continuous_id.sub continuous_const).norm.pow (p + 1)).continuousOn.integrableOn_compact
      hK_compact).mono_set subset_closure
  have hInt_bound : |∫ y in Ω₀, R y| ≤
      (∫ y in Ω₀, ‖y - z₀‖ ^ (p + 1)) / ((p + 1).factorial : ℝ) * M := by
    have hmono_int := setIntegral_mono_on (hf_int.sub hP_int).norm
      (hpow_int.const_mul (M / ((p + 1).factorial : ℝ))) hmeas
      fun y hy ↦ by rw [Real.norm_eq_abs]; exact hR_bound y (subset_closure hy)
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm R).trans
      (hmono_int.trans_eq (by rw [integral_const_mul]; ring))
  rw [herr_eq]; exact (abs_sub _ _).trans ((add_le_add hQ_bound hInt_bound).trans_eq (by ring))
/-- **Diameter-uniform master-element Taylor error bound**: under the hypotheses of
`abs_eval_sub_setIntegral_le_of_isExactOrder_center`, every `f ∈ C^{p+1}(closure Ω₀)` satisfies
$|Q(\xi, f) - \int_{\Omega_0} f| \le
(2\,|\Omega_0|\,(\mathrm{diam}\,\Omega_0)^{p+1} / (p+1)!) |f|_{C^{p+1}(\overline{\Omega}_0)}$. -/
theorem abs_eval_sub_setIntegral_le_of_isExactOrder {d J p : ℕ} {Ω₀ : Set (E^d)}
    (hconv : Convex ℝ Ω₀) (hbdd : Bornology.IsBounded Ω₀) (hint : (interior Ω₀).Nonempty)
    (hmeas : MeasurableSet Ω₀) {ξ : QuadratureRule d J} (hsupp : ξ.SupportedIn (closure Ω₀))
    (hnonneg : ξ.HasNonnegWeights) (hexact : ξ.IsExactOrder Ω₀ p) {f : E^d → ℝ}
    (hf : ContDiffOn ℝ (p + 1) f (closure Ω₀)) :
    |ξ.eval f - ∫ y in Ω₀, f y| ≤
      (2 * (volume Ω₀).toReal * (Metric.diam Ω₀) ^ (p + 1) / ((p + 1).factorial : ℝ)) *
        derivSupNormOn (closure Ω₀) (p + 1) f := by
  obtain ⟨z₀, hz₀_int⟩ := id hint
  have hz₀ : z₀ ∈ closure Ω₀ := subset_closure (interior_subset hz₀_int)
  refine (abs_eval_sub_setIntegral_le_of_isExactOrder_center hconv hbdd hint hmeas
    hsupp hnonneg hexact hz₀ hf).trans (mul_le_mul_of_nonneg_right ?_
      (derivSupNormOn_nonneg (closure Ω₀) (p + 1) f))
  have hK_compact := Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hpow_int : IntegrableOn (fun y ↦ ‖y - z₀‖ ^ (p + 1)) Ω₀ volume :=
    (((continuous_id.sub continuous_const).norm.pow (p + 1)).continuousOn.integrableOn_compact
      hK_compact).mono_set subset_closure
  have hint_le :
      (∫ y in Ω₀, ‖y - z₀‖ ^ (p + 1)) ≤ (volume Ω₀).toReal * (Metric.diam Ω₀) ^ (p + 1) :=
    (setIntegral_mono_on hpow_int
      (integrableOn_const (C := (Metric.diam Ω₀) ^ (p + 1)) hbdd.measure_lt_top.ne) hmeas fun y hy ↦
      pow_le_pow_left₀ (norm_nonneg _) (by
        rw [← dist_eq_norm, ← Metric.diam_closure]
        exact Metric.dist_le_diam_of_mem hbdd.closure (subset_closure hy) hz₀) (p + 1)).trans_eq
      (by rw [setIntegral_const, Measure.real, smul_eq_mul])
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-! ### 4. Affine Element Pushforward Bound and Nonlinear Diffeomorphism Unbiasedness -/

private lemma volume_toReal_pos_of_interior_nonempty {d : ℕ} {Ω₀ : Set (E^d)}
    (hbdd : Bornology.IsBounded Ω₀) (hint : (interior Ω₀).Nonempty) : 0 < (volume Ω₀).toReal :=
  ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume hint).trans_le (measure_mono interior_subset)).ne'
    hbdd.measure_lt_top.ne
private lemma diam_pos_of_interior_nonempty {d : ℕ} (hd : 0 < d) {Ω₀ : Set (E^d)}
    (hbdd : Bornology.IsBounded Ω₀) (hint : (interior Ω₀).Nonempty) : 0 < Metric.diam Ω₀ := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let e₀ : E^d := EuclideanSpace.single ⟨0, hd⟩ 1
  let x₁ : E^d := x₀ + (r / 2) • e₀
  have hdist : dist x₁ x₀ = r / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith)]; simp [e₀]
  exact (half_pos hr_pos).trans_le (hdist ▸ Metric.dist_le_diam_of_mem hbdd
    (interior_subset (hball (by rw [Metric.mem_ball, hdist]; linarith))) (interior_subset hx₀))
/-- **Affine element pushforward error bound**: condition-number scaling of a master-element error
bound across an orientation-preserving affine element `A` with `A.condNumber ≤ κ`. -/
theorem abs_pushRule_eval_sub_setIntegral_le {d J p : ℕ} (hd : 0 < d) {Ω₀ : Set (E^d)}
    (hconv : Convex ℝ Ω₀) (hbdd : Bornology.IsBounded Ω₀) (hint : (interior Ω₀).Nonempty)
    {C_M κ : ℝ} (hC_M : 0 ≤ C_M) {ξ : QuadratureRule d J}
    (hmaster : ∀ g : E^d → ℝ, ContDiffOn ℝ (p + 1) g (closure Ω₀) →
      |ξ.eval g - ∫ z in Ω₀, g z| ≤ C_M * derivSupNormOn (closure Ω₀) (p + 1) g)
    {A : AffineElement d} (hcond : A.condNumber ≤ κ) {f : E^d → ℝ}
    (hf : ContDiffOn ℝ (p + 1) f (closure (A.region Ω₀))) :
    |(A.pushRule ξ).eval f - ∫ x in A.region Ω₀, f x| ≤
      (C_M * κ ^ (p + 1) / ((volume Ω₀).toReal * (Metric.diam Ω₀) ^ (p + 1))) *
        (volume (A.region Ω₀)).toReal * (Metric.diam (A.region Ω₀)) ^ (p + 1) *
        derivSupNormOn (closure (A.region Ω₀)) (p + 1) f := by
  let E := A.region Ω₀
  have hvol₀_pos := volume_toReal_pos_of_interior_nonempty hbdd hint
  have hdiam₀_pos := diam_pos_of_interior_nonempty hd hbdd hint
  have hE_bdd := A.isBounded_region hbdd
  have hcl_eq := A.closure_region Ω₀
  let g : E^d → ℝ := fun z ↦ f (A.toMap z)
  have hg_smooth : ContDiffOn ℝ (p + 1) g (closure Ω₀) :=
    hf.comp (A.contDiff_toMap (p + 1)).contDiffOn fun z hz ↦
      hcl_eq.symm ▸ Set.mem_image_of_mem _ hz
  have hchain : derivSupNormOn (closure Ω₀) (p + 1) g ≤
      ‖(A.linear : E^d →L[ℝ] E^d)‖ ^ (p + 1) * derivSupNormOn (closure E) (p + 1) f := by
    simpa [g, ← hcl_eq] using A.derivSupNormOn_comp_toMap_le
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure)
      hconv.closure (hint.mono (interior_mono subset_closure)) (hcl_eq ▸ hf)
  have hdiam_inv : Metric.diam Ω₀ ≤ ‖(A.linear.symm : E^d →L[ℝ] E^d)‖ * Metric.diam E := by
    refine Metric.diam_le_of_forall_dist_le
      (mul_nonneg (norm_nonneg _) Metric.diam_nonneg) fun z₁ hz₁ z₂ hz₂ ↦ ?_
    have hdiff : z₁ - z₂ = A.linear.symm (A.toMap z₁ - A.toMap z₂) := by
      simp [AffineElement.toMap, ← map_sub]
    rw [dist_eq_norm, hdiff]
    refine (A.linear.symm.toContinuousLinearMap.le_opNorm _).trans ?_
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem hE_bdd (Set.mem_image_of_mem _ hz₁)
        (Set.mem_image_of_mem _ hz₂)) (norm_nonneg _)
  have hpow_norm :
      ‖(A.linear : E^d →L[ℝ] E^d)‖ ^ (p + 1) ≤
        (κ * Metric.diam E / Metric.diam Ω₀) ^ (p + 1) := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀ hdiam₀_pos).mpr ?_) (p + 1)
    exact (mul_le_mul_of_nonneg_left hdiam_inv (norm_nonneg _)).trans
      (by rw [← mul_assoc, ← AffineElement.condNumber_def]
          exact mul_le_mul_of_nonneg_right hcond Metric.diam_nonneg)
  have hdet_vol : A.det = (volume E).toReal / (volume Ω₀).toReal := by
    rw [A.volume_region_toReal, mul_div_cancel_right₀ _ hvol₀_pos.ne']
  rw [A.pushRule_eval, A.setIntegral_region, ← mul_sub, abs_mul, abs_of_pos A.det_pos']
  refine (mul_le_mul_of_nonneg_left (hmaster g hg_smooth) A.det_pos'.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hchain.trans (mul_le_mul_of_nonneg_right hpow_norm (derivSupNormOn_nonneg _ _ _))) hC_M)
    A.det_pos'.le).trans_eq ?_
  rw [hdet_vol, div_pow, mul_pow]; field_simp [hvol₀_pos.ne', hdiam₀_pos.ne']; ring
/-- Integrability of `ξ ↦ nonlinearPullbackEval φ ξ f` under an unbiased master rule `μ`. -/
theorem integrable_nonlinearPullbackEval {d J : ℕ} {Ω₀ : Set (E^d)} (hopen : IsOpen Ω₀)
    {μ : Measure (QuadratureRule d J)} (hunb : IsUnbiasedRule μ Ω₀) {φ : E^d → E^d}
    (hinj : InjOn φ Ω₀) (hdiff : ∀ x ∈ Ω₀, DifferentiableAt ℝ φ x) {f : E^d → ℝ}
    (hf : IntegrableOn f (φ '' Ω₀) volume) :
    Integrable (fun ξ ↦ nonlinearPullbackEval φ ξ f) μ := by
  have hg : IntegrableOn (fun z ↦ |(fderiv ℝ φ z).det| * f (φ z)) Ω₀ volume := by
    simpa only [smul_eq_mul] using (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      hopen.measurableSet (fun x hx ↦ (hdiff x hx).hasFDerivAt.hasFDerivWithinAt) hinj f).mp hf
  simpa only [nonlinearPullbackEval_eq_eval] using (hunb _ hg).1
/-- **Nonlinear pullback unbiasedness**: if `Ω₀` is open, `μ` is unbiased on `Ω₀`, and `φ` is
injective and differentiable on `Ω₀`, `nonlinearPullbackEval φ` integrates to `∫_{φ '' Ω₀} f`. -/
theorem integral_nonlinearPullbackEval {d J : ℕ} {Ω₀ : Set (E^d)} (hopen : IsOpen Ω₀)
    {μ : Measure (QuadratureRule d J)} (hunb : IsUnbiasedRule μ Ω₀) {φ : E^d → E^d}
    (hinj : InjOn φ Ω₀) (hdiff : ∀ x ∈ Ω₀, DifferentiableAt ℝ φ x) {f : E^d → ℝ}
    (hf : IntegrableOn f (φ '' Ω₀) volume) :
    ∫ ξ, nonlinearPullbackEval φ ξ f ∂μ = ∫ x in φ '' Ω₀, f x := by
  have hφ' : ∀ x ∈ Ω₀, HasFDerivWithinAt φ (fderiv ℝ φ x) Ω₀ x :=
    fun x hx ↦ (hdiff x hx).hasFDerivAt.hasFDerivWithinAt
  have hg : IntegrableOn (fun z ↦ |(fderiv ℝ φ z).det| * f (φ z)) Ω₀ volume := by
    simpa only [smul_eq_mul] using (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      hopen.measurableSet hφ' hinj f).mp hf
  simp_rw [nonlinearPullbackEval_eq_eval]
  rw [(hunb _ hg).2, integral_image_eq_integral_abs_det_fderiv_smul volume
    hopen.measurableSet hφ' hinj f]; simp_rw [smul_eq_mul]

/-! ### 5. Global Mesh Unbiasedness, Uniform Error, and Variance Bounds -/

/-- Product sample measure $\mu^{\otimes N_e}$ on `N_e` independent element quadrature rules. -/
noncomputable def meshSampleMeasure {d J : ℕ} (μ : Measure (QuadratureRule d J)) (N_e : ℕ) :
    Measure (Fin N_e → QuadratureRule d J) := Measure.pi fun _ : Fin N_e ↦ μ
theorem meshSampleMeasure_def {d J : ℕ} (μ : Measure (QuadratureRule d J)) (N_e : ℕ) :
    meshSampleMeasure μ N_e = Measure.pi fun _ : Fin N_e ↦ μ := rfl
/-- `meshSampleMeasure μ N_e` is a probability measure whenever `μ` is. -/
instance instIsProbabilityMeasureMeshSampleMeasure {d J N_e : ℕ}
    (μ : Measure (QuadratureRule d J)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (meshSampleMeasure μ N_e) := by rw [meshSampleMeasure_def]; infer_instance
private lemma setIntegral_eq_sum_regions {d N_e : ℕ} {Ω₀ Ω : Set (E^d)} (hΩ₀ : MeasurableSet Ω₀)
    {elems : Fin N_e → AffineElement d}
    (hdisj : Pairwise fun m n ↦ AEDisjoint volume ((elems m).region Ω₀) ((elems n).region Ω₀))
    (hcov : volume (symmDiff Ω (⋃ n, (elems n).region Ω₀)) = 0) {f : E^d → ℝ}
    (hf : IntegrableOn f Ω volume) :
    (∀ n : Fin N_e, IntegrableOn f ((elems n).region Ω₀) volume) ∧
      ∫ x in Ω, f x = ∑ n : Fin N_e, ∫ x in (elems n).region Ω₀, f x := by
  have hae : Ω =ᵐ[volume] ⋃ n, (elems n).region Ω₀ := measure_symmDiff_eq_zero_iff.mp hcov
  have hf_u : IntegrableOn f (⋃ n, (elems n).region Ω₀) volume := by
    simpa only [IntegrableOn, ← Measure.restrict_congr_set hae] using hf
  refine ⟨fun n ↦ hf_u.mono_set (Set.subset_iUnion (fun m ↦ (elems m).region Ω₀) n), ?_⟩
  rw [setIntegral_congr_set hae, integral_iUnion_ae
    (fun n ↦ ((elems n).measurableSet_region hΩ₀).nullMeasurableSet) hdisj hf_u, tsum_fintype]
/-- Integrability of `ξ ↦ meshEval elems ξ f` under `meshSampleMeasure μ N_e`. -/
theorem integrable_meshEval {d J N_e : ℕ} {μ : Measure (QuadratureRule d J)}
    [IsProbabilityMeasure μ] {Ω₀ Ω : Set (E^d)} (hunb : IsUnbiasedRule μ Ω₀)
    (hΩ₀ : MeasurableSet Ω₀) {elems : Fin N_e → AffineElement d}
    (hdisj : Pairwise fun m n ↦ AEDisjoint volume ((elems m).region Ω₀) ((elems n).region Ω₀))
    (hcov : volume (symmDiff Ω (⋃ n, (elems n).region Ω₀)) = 0) {f : E^d → ℝ}
    (hf : IntegrableOn f Ω volume) :
    Integrable (fun ξ ↦ meshEval elems ξ f) (meshSampleMeasure μ N_e) := by
  obtain ⟨hf_elem, -⟩ := setIntegral_eq_sum_regions hΩ₀ hdisj hcov hf
  rw [meshSampleMeasure_def]; unfold meshEval
  refine integrable_finsetSum Finset.univ fun n _ ↦ ?_
  have hYn : Integrable (fun ξ_n : QuadratureRule d J ↦ ((elems n).pushRule ξ_n).eval f) μ := by
    simp_rw [AffineElement.pushRule_eval]
    exact (hunb _ (((elems n).integrableOn_region_iff Ω₀ f).mp (hf_elem n))).1.const_mul _
  exact integrable_comp_eval (μ := fun _ : Fin N_e ↦ μ) hYn
/-- **Global mesh unbiasedness** of `meshEval` under `meshSampleMeasure μ N_e`. -/
theorem integral_meshEval {d J N_e : ℕ} {μ : Measure (QuadratureRule d J)}
    [IsProbabilityMeasure μ] {Ω₀ Ω : Set (E^d)} (hunb : IsUnbiasedRule μ Ω₀)
    (hΩ₀ : MeasurableSet Ω₀) {elems : Fin N_e → AffineElement d}
    (hdisj : Pairwise fun m n ↦ AEDisjoint volume ((elems m).region Ω₀) ((elems n).region Ω₀))
    (hcov : volume (symmDiff Ω (⋃ n, (elems n).region Ω₀)) = 0) {f : E^d → ℝ}
    (hf : IntegrableOn f Ω volume) :
    ∫ ξ, meshEval elems ξ f ∂(meshSampleMeasure μ N_e) = ∫ x in Ω, f x := by
  obtain ⟨hf_elem, hsum_int⟩ := setIntegral_eq_sum_regions hΩ₀ hdisj hcov hf
  have hYn : ∀ n : Fin N_e,
      Integrable (fun ξ_n : QuadratureRule d J ↦ ((elems n).pushRule ξ_n).eval f) μ := fun n ↦ by
    simp_rw [AffineElement.pushRule_eval]
    exact (hunb _ (((elems n).integrableOn_region_iff Ω₀ f).mp (hf_elem n))).1.const_mul _
  rw [meshSampleMeasure_def]; unfold meshEval
  rw [integral_finsetSum Finset.univ fun n _ ↦
    integrable_comp_eval (μ := fun _ : Fin N_e ↦ μ) (hYn n), hsum_int]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_comp_eval (μ := fun _ : Fin N_e ↦ μ) (hYn n).aestronglyMeasurable]
  simp_rw [AffineElement.pushRule_eval]
  rw [integral_const_mul, (hunb _ (((elems n).integrableOn_region_iff Ω₀ f).mp (hf_elem n))).2,
    ← (elems n).setIntegral_region]
/-- Elementwise quasi-uniform quadrature error prefactor $C_E$ for affine meshes over `Ω₀`. -/
noncomputable def meshElementConst {d : ℕ} (Ω₀ : Set (E^d)) (p : ℕ)
    (C_M κ c_vol c_diam : ℝ) : ℝ :=
  (C_M * κ ^ (p + 1) / ((volume Ω₀).toReal * (Metric.diam Ω₀) ^ (p + 1))) *
    c_vol * c_diam ^ (p + 1)
theorem meshElementConst_def {d : ℕ} (Ω₀ : Set (E^d)) (p : ℕ) (C_M κ c_vol c_diam : ℝ) :
    meshElementConst Ω₀ p C_M κ c_vol c_diam =
      (C_M * κ ^ (p + 1) / ((volume Ω₀).toReal * (Metric.diam Ω₀) ^ (p + 1))) *
        c_vol * c_diam ^ (p + 1) := rfl
/-- Nonnegativity of `meshElementConst` under nonnegative parameters. -/
theorem meshElementConst_nonneg {d p : ℕ} {Ω₀ : Set (E^d)} {C_M κ c_vol c_diam : ℝ}
    (hC_M : 0 ≤ C_M) (hκ : 0 ≤ κ) (hc_vol : 0 ≤ c_vol) (hc_diam : 0 ≤ c_diam) :
    0 ≤ meshElementConst Ω₀ p C_M κ c_vol c_diam := by
  rw [meshElementConst_def]
  exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hC_M (pow_nonneg hκ _))
    (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg Metric.diam_nonneg _))) hc_vol)
    (pow_nonneg hc_diam _)
private lemma element_pushRule_error_le_h {d J p : ℕ} (hd : 0 < d) {Ω₀ Ω : Set (E^d)}
    (hΩ₀_conv : Convex ℝ Ω₀) (hΩ₀_bdd : Bornology.IsBounded Ω₀) (hΩ₀_int : (interior Ω₀).Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ (closure Ω)) {A : AffineElement d}
    (hsub : A.region Ω₀ ⊆ closure Ω) {C_M h c_diam c_vol κ : ℝ} (hC_M : 0 ≤ C_M) (hh : 0 ≤ h)
    (hc_diam : 0 ≤ c_diam) (hc_vol : 0 ≤ c_vol) (hdiam : Metric.diam (A.region Ω₀) ≤ c_diam * h)
    (hvol : (volume (A.region Ω₀)).toReal ≤ c_vol * h ^ d) (hcond : A.condNumber ≤ κ)
    {ξ : QuadratureRule d J}
    (hmaster : ∀ g : E^d → ℝ, ContDiffOn ℝ (p + 1) g (closure Ω₀) →
      |ξ.eval g - ∫ z in Ω₀, g z| ≤ C_M * derivSupNormOn (closure Ω₀) (p + 1) g)
    {f : E^d → ℝ} (hf : ContDiffOn ℝ (p + 1) f (closure Ω)) :
    |(A.pushRule ξ).eval f - ∫ x in A.region Ω₀, f x| ≤
      meshElementConst Ω₀ p C_M κ c_vol c_diam * h ^ (d + p + 1) *
        derivSupNormOn (closure Ω) (p + 1) f := by
  have hcl_sub : closure (A.region Ω₀) ⊆ closure Ω := closure_minimal hsub isClosed_closure
  have hKE_int : (interior (closure (A.region Ω₀))).Nonempty :=
    ((A.interior_region Ω₀).symm ▸ hΩ₀_int.image _).mono (interior_mono subset_closure)
  have hmono := derivSupNormOn_mono hcl_sub
    ((A.closure_region Ω₀).symm ▸ A.convex_image_toMap hΩ₀_conv.closure) hKE_int hΩ_conv
    (hKE_int.mono (interior_mono hcl_sub))
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure) hf
  have helem := abs_pushRule_eval_sub_setIntegral_le hd hΩ₀_conv hΩ₀_bdd hΩ₀_int hC_M
    hmaster hcond (hf.mono hcl_sub)
  have hpref : 0 ≤ C_M * κ ^ (p + 1) / ((volume Ω₀).toReal * (Metric.diam Ω₀) ^ (p + 1)) :=
    div_nonneg (mul_nonneg hC_M (pow_nonneg (A.condNumber_nonneg.trans hcond) _))
      (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg Metric.diam_nonneg _))
  have hvd : (volume (A.region Ω₀)).toReal * (Metric.diam (A.region Ω₀)) ^ (p + 1) ≤
      (c_vol * h ^ d) * (c_diam * h) ^ (p + 1) :=
    mul_le_mul hvol (pow_le_pow_left₀ Metric.diam_nonneg hdiam (p + 1))
      (pow_nonneg Metric.diam_nonneg _) (mul_nonneg hc_vol (pow_nonneg hh _))
  have helem' : |(A.pushRule ξ).eval f - ∫ x in A.region Ω₀, f x| ≤
      (C_M * κ ^ (p + 1) / ((volume Ω₀).toReal * (Metric.diam Ω₀) ^ (p + 1))) *
        ((volume (A.region Ω₀)).toReal * (Metric.diam (A.region Ω₀)) ^ (p + 1)) *
        derivSupNormOn (closure (A.region Ω₀)) (p + 1) f := by simpa only [mul_assoc] using helem
  refine helem'.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hvd hpref) hmono
    (derivSupNormOn_nonneg _ _ _) (mul_nonneg hpref
      (mul_nonneg (mul_nonneg hc_vol (pow_nonneg hh _))
        (pow_nonneg (mul_nonneg hc_diam hh) _)))).trans_eq ?_)
  rw [meshElementConst_def, mul_pow, pow_add]; ring
/-- **Global mesh uniform error bound at mesh scale `h`**. -/
theorem abs_meshEval_sub_setIntegral_le_h {d J N_e p : ℕ} (hd : 0 < d) {Ω₀ Ω : Set (E^d)}
    (hΩ₀_conv : Convex ℝ Ω₀) (hΩ₀_bdd : Bornology.IsBounded Ω₀) (hΩ₀_int : (interior Ω₀).Nonempty)
    (hΩ₀_meas : MeasurableSet Ω₀) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_conv : Convex ℝ (closure Ω)) {elems : Fin N_e → AffineElement d}
    (hsub : ∀ n : Fin N_e, (elems n).region Ω₀ ⊆ closure Ω)
    (hdisj : Pairwise fun m n ↦ AEDisjoint volume ((elems m).region Ω₀) ((elems n).region Ω₀))
    (hcov : volume (symmDiff Ω (⋃ n, (elems n).region Ω₀)) = 0)
    {C_M h c_diam c_vol κ : ℝ} (hC_M : 0 ≤ C_M) (hh : 0 ≤ h) (hc_diam : 0 ≤ c_diam)
    (hc_vol : 0 ≤ c_vol) (hdiam : ∀ n : Fin N_e, Metric.diam ((elems n).region Ω₀) ≤ c_diam * h)
    (hvol : ∀ n : Fin N_e, (volume ((elems n).region Ω₀)).toReal ≤ c_vol * h ^ d)
    (hcond : ∀ n : Fin N_e, (elems n).condNumber ≤ κ) {ξ : Fin N_e → QuadratureRule d J}
    (hmaster : ∀ n : Fin N_e, ∀ g : E^d → ℝ, ContDiffOn ℝ (p + 1) g (closure Ω₀) →
      |(ξ n).eval g - ∫ z in Ω₀, g z| ≤ C_M * derivSupNormOn (closure Ω₀) (p + 1) g)
    {f : E^d → ℝ} (hf : ContDiffOn ℝ (p + 1) f (closure Ω)) :
    |meshEval elems ξ f - ∫ x in Ω, f x| ≤
      (N_e : ℝ) * meshElementConst Ω₀ p C_M κ c_vol c_diam * h ^ (d + p + 1) *
        derivSupNormOn (closure Ω) (p + 1) f := by
  have hf_int : IntegrableOn f Ω volume := (hf.continuousOn.integrableOn_compact
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)).mono_set
    subset_closure
  obtain ⟨-, hsum_int⟩ := setIntegral_eq_sum_regions hΩ₀_meas hdisj hcov hf_int
  rw [meshEval_def, hsum_int, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ ↦
    element_pushRule_error_le_h hd hΩ₀_conv hΩ₀_bdd hΩ₀_int hΩ_bdd hΩ_conv (hsub n) hC_M hh
      hc_diam hc_vol (hdiam n) (hvol n) (hcond n) (hmaster n) hf).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
/-- **Global mesh $O(N^{-(p+1)/d})$ uniform error bound** for $N = J N_e$. -/
theorem abs_meshEval_sub_setIntegral_le {d J N_e p : ℕ} (hd : 0 < d) (hJ : 0 < J) (hNe : 0 < N_e)
    {Ω₀ Ω : Set (E^d)} (hΩ₀_conv : Convex ℝ Ω₀) (hΩ₀_bdd : Bornology.IsBounded Ω₀)
    (hΩ₀_int : (interior Ω₀).Nonempty) (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ (closure Ω))
    {elems : Fin N_e → AffineElement d} (hsub : ∀ n : Fin N_e, (elems n).region Ω₀ ⊆ closure Ω)
    (hdisj : Pairwise fun m n ↦ AEDisjoint volume ((elems m).region Ω₀) ((elems n).region Ω₀))
    (hcov : volume (symmDiff Ω (⋃ n, (elems n).region Ω₀)) = 0)
    {C_M h c_diam c_vol κ c_num : ℝ} (hC_M : 0 ≤ C_M) (hh : 0 < h) (hc_diam : 0 < c_diam)
    (hc_vol : 0 < c_vol) (hc_num : 0 < c_num)
    (hdiam : ∀ n : Fin N_e, Metric.diam ((elems n).region Ω₀) ≤ c_diam * h)
    (hvol : ∀ n : Fin N_e, (volume ((elems n).region Ω₀)).toReal ≤ c_vol * h ^ d)
    (hcond : ∀ n : Fin N_e, (elems n).condNumber ≤ κ) (hNe_h : (N_e : ℝ) * h ^ d ≤ c_num)
    (hh_N : h ≤ c_num * ((J * N_e : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)))
    {ξ : Fin N_e → QuadratureRule d J}
    (hmaster : ∀ n : Fin N_e, ∀ g : E^d → ℝ, ContDiffOn ℝ (p + 1) g (closure Ω₀) →
      |(ξ n).eval g - ∫ z in Ω₀, g z| ≤ C_M * derivSupNormOn (closure Ω₀) (p + 1) g)
    {f : E^d → ℝ} (hf : ContDiffOn ℝ (p + 1) f (closure Ω)) :
    |meshEval elems ξ f - ∫ x in Ω, f x| ≤
      meshElementConst Ω₀ p C_M κ c_vol c_diam * c_num ^ (p + 2) *
        (((J * N_e : ℕ) : ℝ) ^ (-(((p + 1 : ℕ) : ℝ) / (d : ℝ)))) *
        derivSupNormOn (closure Ω) (p + 1) f := by
  have hstep := abs_meshEval_sub_setIntegral_le_h hd hΩ₀_conv hΩ₀_bdd hΩ₀_int hΩ₀_meas
    hΩ_bdd hΩ_conv hsub hdisj hcov hC_M hh.le hc_diam.le hc_vol.le hdiam hvol hcond hmaster hf
  let N : ℝ := ((J * N_e : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.mul_pos hJ hNe)
  have hCE := meshElementConst_nonneg (Ω₀ := Ω₀) (p := p) hC_M
    ((elems ⟨0, hNe⟩).condNumber_nonneg.trans (hcond ⟨0, hNe⟩)) hc_vol.le hc_diam.le
  have hrpow : (N ^ (-(1 : ℝ) / (d : ℝ))) ^ (p + 1) = N ^ (-(((p + 1 : ℕ) : ℝ) / (d : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; ring
  have hscale : (N_e : ℝ) * h ^ (d + p + 1) ≤
      c_num ^ (p + 2) * N ^ (-(((p + 1 : ℕ) : ℝ) / (d : ℝ))) := by
    have hexp : d + p + 1 = d + (p + 1) := by omega
    rw [hexp, pow_add, ← mul_assoc]
    exact (mul_le_mul hNe_h (pow_le_pow_left₀ hh.le hh_N (p + 1))
      (pow_nonneg hh.le _) hc_num.le).trans_eq (by rw [mul_pow, hrpow]; ring)
  calc
    |meshEval elems ξ f - ∫ x in Ω, f x|
      ≤ meshElementConst Ω₀ p C_M κ c_vol c_diam * ((N_e : ℝ) * h ^ (d + p + 1)) *
          derivSupNormOn (closure Ω) (p + 1) f := hstep.trans_eq (by ring)
    _ ≤ meshElementConst Ω₀ p C_M κ c_vol c_diam *
          (c_num ^ (p + 2) * N ^ (-(((p + 1 : ℕ) : ℝ) / (d : ℝ)))) *
          derivSupNormOn (closure Ω) (p + 1) f :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hCE)
          (derivSupNormOn_nonneg _ _ _)
    _ = _ := by ring
/-- **Global mesh variance bound at mesh scale `h`** under i.i.d. sampling $\mu^{\otimes N_e}$. -/
theorem variance_meshEval_le_h {d J N_e p : ℕ} (hd : 0 < d) {μ : Measure (QuadratureRule d J)}
    [IsProbabilityMeasure μ] {Ω₀ Ω : Set (E^d)} (hunb : IsUnbiasedRule μ Ω₀)
    (hΩ₀_conv : Convex ℝ Ω₀) (hΩ₀_bdd : Bornology.IsBounded Ω₀) (hΩ₀_int : (interior Ω₀).Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ (closure Ω))
    {elems : Fin N_e → AffineElement d} (hsub : ∀ n : Fin N_e, (elems n).region Ω₀ ⊆ closure Ω)
    {C_M h c_diam c_vol κ : ℝ} (hC_M : 0 ≤ C_M) (hh : 0 ≤ h) (hc_diam : 0 ≤ c_diam)
    (hc_vol : 0 ≤ c_vol) (hdiam : ∀ n : Fin N_e, Metric.diam ((elems n).region Ω₀) ≤ c_diam * h)
    (hvol : ∀ n : Fin N_e, (volume ((elems n).region Ω₀)).toReal ≤ c_vol * h ^ d)
    (hcond : ∀ n : Fin N_e, (elems n).condNumber ≤ κ)
    (hmaster : ∀ᵐ ξ ∂μ, ∀ g : E^d → ℝ, ContDiffOn ℝ (p + 1) g (closure Ω₀) →
      |ξ.eval g - ∫ z in Ω₀, g z| ≤ C_M * derivSupNormOn (closure Ω₀) (p + 1) g)
    {f : E^d → ℝ} (hf : ContDiffOn ℝ (p + 1) f (closure Ω)) :
    ProbabilityTheory.variance (fun ξ ↦ meshEval elems ξ f) (meshSampleMeasure μ N_e) ≤
      (N_e : ℝ) * (meshElementConst Ω₀ p C_M κ c_vol c_diam) ^ 2 * h ^ (2 * d + 2 * p + 2) *
        (derivSupNormOn (closure Ω) (p + 1) f) ^ 2 := by
  let Y : Fin N_e → QuadratureRule d J → ℝ := fun n ξ_n ↦ ((elems n).pushRule ξ_n).eval f
  let B : ℝ := meshElementConst Ω₀ p C_M κ c_vol c_diam * h ^ (d + p + 1) *
    derivSupNormOn (closure Ω) (p + 1) f
  have hf_KΩ : IntegrableOn f (closure Ω) volume := hf.continuousOn.integrableOn_compact
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  have hY_ae : ∀ n : Fin N_e, ∀ᵐ ξ_n ∂μ, |Y n ξ_n - ∫ x in (elems n).region Ω₀, f x| ≤ B :=
    fun n ↦ hmaster.mono fun _ hξ_n ↦ element_pushRule_error_le_h hd hΩ₀_conv hΩ₀_bdd hΩ₀_int
      hΩ_bdd hΩ_conv (hsub n) hC_M hh hc_diam hc_vol (hdiam n) (hvol n) (hcond n) hξ_n hf
  have hY_exp : ∀ n : Fin N_e,
      Integrable (Y n) μ ∧ ∫ ξ_n, Y n ξ_n ∂μ = ∫ x in (elems n).region Ω₀, f x := fun n ↦ by
    obtain ⟨h1, h2⟩ := hunb _ (((elems n).integrableOn_region_iff Ω₀ f).mp
      (hf_KΩ.mono_set (hsub n)))
    refine ⟨by simp only [Y, AffineElement.pushRule_eval]; exact h1.const_mul _, ?_⟩
    simp only [Y, AffineElement.pushRule_eval]
    rw [integral_const_mul, h2, ← (elems n).setIntegral_region]
  have hY_memLp : ∀ n : Fin N_e, MemLp (Y n) 2 μ := fun n ↦
    MemLp.of_bound (hY_exp n).1.aestronglyMeasurable (|∫ x in (elems n).region Ω₀, f x| + |B|)
      ((hY_ae n).mono fun ξ_n hξ_n ↦ by
        rw [Real.norm_eq_abs]
        have htri := abs_add_le (Y n ξ_n - ∫ x in (elems n).region Ω₀, f x)
          (∫ x in (elems n).region Ω₀, f x)
        rw [sub_add_cancel] at htri; linarith [hξ_n.trans (le_abs_self B)])
  have hmesh_fn : (fun ξ : Fin N_e → QuadratureRule d J ↦ meshEval elems ξ f) =
      ∑ n : Fin N_e, fun ξ ↦ Y n (ξ n) := by ext; simp [meshEval, Y]
  rw [hmesh_fn, meshSampleMeasure_def, ProbabilityTheory.variance_sum_pi hY_memLp]
  have hsum_var : ∑ n : Fin N_e, ProbabilityTheory.variance (Y n) μ ≤ ∑ _ : Fin N_e, B ^ 2 :=
    Finset.sum_le_sum fun n _ ↦ by
      rw [ProbabilityTheory.variance_eq_integral (hY_memLp n).aemeasurable, (hY_exp n).2]
      have hae_sq :
          (fun ξ_n ↦ (Y n ξ_n - ∫ x in (elems n).region Ω₀, f x) ^ 2) ≤ᵐ[μ] fun _ ↦ B ^ 2 :=
        (hY_ae n).mono fun _ hξ_n ↦
          (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hξ_n 2)
      exact (integral_mono_ae (((hY_memLp n).sub (memLp_const _)).integrable_sq)
        (integrable_const (B ^ 2)) hae_sq).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
  refine hsum_var.trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp only [B]
  rw [mul_pow, mul_pow, ← pow_mul, (show (d + p + 1) * 2 = 2 * d + 2 * p + 2 by omega)]; ring
/-- **Global mesh $O(N^{-1 - (2p+2)/d})$ variance bound** under $\mu^{\otimes N_e}$. -/
theorem variance_meshEval_le {d J N_e p : ℕ} (hd : 0 < d) (hJ : 0 < J) (hNe : 0 < N_e)
    {μ : Measure (QuadratureRule d J)} [IsProbabilityMeasure μ] {Ω₀ Ω : Set (E^d)}
    (hunb : IsUnbiasedRule μ Ω₀) (hΩ₀_conv : Convex ℝ Ω₀) (hΩ₀_bdd : Bornology.IsBounded Ω₀)
    (hΩ₀_int : (interior Ω₀).Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_conv : Convex ℝ (closure Ω)) {elems : Fin N_e → AffineElement d}
    (hsub : ∀ n : Fin N_e, (elems n).region Ω₀ ⊆ closure Ω)
    {C_M h c_diam c_vol κ c_num : ℝ} (hC_M : 0 ≤ C_M) (hh : 0 < h) (hc_diam : 0 < c_diam)
    (hc_vol : 0 < c_vol) (hc_num : 0 < c_num)
    (hdiam : ∀ n : Fin N_e, Metric.diam ((elems n).region Ω₀) ≤ c_diam * h)
    (hvol : ∀ n : Fin N_e, (volume ((elems n).region Ω₀)).toReal ≤ c_vol * h ^ d)
    (hcond : ∀ n : Fin N_e, (elems n).condNumber ≤ κ) (hNe_h : (N_e : ℝ) * h ^ d ≤ c_num)
    (hh_N : h ≤ c_num * ((J * N_e : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)))
    (hmaster : ∀ᵐ ξ ∂μ, ∀ g : E^d → ℝ, ContDiffOn ℝ (p + 1) g (closure Ω₀) →
      |ξ.eval g - ∫ z in Ω₀, g z| ≤ C_M * derivSupNormOn (closure Ω₀) (p + 1) g)
    {f : E^d → ℝ} (hf : ContDiffOn ℝ (p + 1) f (closure Ω)) :
    ProbabilityTheory.variance (fun ξ ↦ meshEval elems ξ f) (meshSampleMeasure μ N_e) ≤
      (meshElementConst Ω₀ p C_M κ c_vol c_diam) ^ 2 * c_num ^ (d + 2 * p + 3) *
        (((J * N_e : ℕ) : ℝ) ^ (-1 - (((2 * p + 2 : ℕ) : ℝ) / (d : ℝ)))) *
        (derivSupNormOn (closure Ω) (p + 1) f) ^ 2 := by
  have hstep := variance_meshEval_le_h hd hunb hΩ₀_conv hΩ₀_bdd hΩ₀_int hΩ_bdd hΩ_conv hsub
    hC_M hh.le hc_diam.le hc_vol.le hdiam hvol hcond hmaster hf
  let N : ℝ := ((J * N_e : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.mul_pos hJ hNe)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hrpow : (N ^ (-(1 : ℝ) / (d : ℝ))) ^ (d + 2 * p + 2) =
      N ^ (-1 - (((2 * p + 2 : ℕ) : ℝ) / (d : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    congr 1; push_cast; field_simp [hd_ne]; ring
  have hscale : (N_e : ℝ) * h ^ (2 * d + 2 * p + 2) ≤
      c_num ^ (d + 2 * p + 3) * N ^ (-1 - (((2 * p + 2 : ℕ) : ℝ) / (d : ℝ))) := by
    rw [(show 2 * d + 2 * p + 2 = d + (d + 2 * p + 2) by omega), pow_add, ← mul_assoc]
    exact (mul_le_mul hNe_h (pow_le_pow_left₀ hh.le hh_N (d + 2 * p + 2))
      (pow_nonneg hh.le _) hc_num.le).trans_eq
      (by rw [mul_pow, hrpow, (show d + 2 * p + 3 = (d + 2 * p + 2) + 1 by omega), pow_succ]; ring)
  calc
    ProbabilityTheory.variance (fun ξ ↦ meshEval elems ξ f) (meshSampleMeasure μ N_e)
      ≤ (meshElementConst Ω₀ p C_M κ c_vol c_diam) ^ 2 * ((N_e : ℝ) * h ^ (2 * d + 2 * p + 2)) *
          (derivSupNormOn (closure Ω) (p + 1) f) ^ 2 := hstep.trans_eq (by ring)
    _ ≤ (meshElementConst Ω₀ p C_M κ c_vol c_diam) ^ 2 *
          (c_num ^ (d + 2 * p + 3) * N ^ (-1 - (((2 * p + 2 : ℕ) : ℝ) / (d : ℝ)))) *
          (derivSupNormOn (closure Ω) (p + 1) f) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

/-! ### 6. Antipodal Hypercube Rule and Order Sharpness -/

/-- The symmetric unit hypercube $[-1, 1]^d \subset \mathbb{R}^d$. -/
def symmCube (d : ℕ) : Set (E^d) := {x | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1}
theorem symmCube_def (d : ℕ) : symmCube d = {x | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1} := rfl
@[simp, grind =] theorem mem_symmCube_iff {d : ℕ} {x : E^d} :
    x ∈ symmCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl
private lemma symmCube_eq_preimage_pi (d : ℕ) : symmCube d =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) :=
  Set.ext fun _ ↦ ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i (Set.mem_univ i)⟩
/-- `symmCube d` is closed. -/
theorem isClosed_symmCube (d : ℕ) : IsClosed (symmCube d) := by
  rw [symmCube_def, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
/-- `symmCube d` is compact. -/
theorem isCompact_symmCube (d : ℕ) : IsCompact (symmCube d) := by
  have himg : symmCube d = (EuclideanSpace.equiv (Fin d) ℝ).symm ''
      Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) :=
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨WithLp.ofLp x, fun i _ ↦ hx i, rfl⟩,
      fun ⟨y, hy, hxy⟩ i ↦ hxy ▸ hy i (Set.mem_univ i)⟩
  exact himg ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
/-- `symmCube d` is Borel measurable. -/
theorem measurableSet_symmCube (d : ℕ) : MeasurableSet (symmCube d) :=
  (isClosed_symmCube d).measurableSet
/-- `symmCube d` is convex. -/
theorem convex_symmCube (d : ℕ) : Convex ℝ (symmCube d) := fun _ hx _ hy _ _ ha hb hab i ↦ by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact convex_Icc (-1 : ℝ) 1 (hx i) (hy i) ha hb hab
/-- Negation invariance of `symmCube d`. -/
@[grind =] theorem neg_mem_symmCube_iff {d : ℕ} {x : E^d} :
    -x ∈ symmCube d ↔ x ∈ symmCube d := by
  simp only [mem_symmCube_iff, PiLp.neg_apply, Set.mem_Icc]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Lebesgue volume of `symmCube d` equals `ENNReal.ofReal ((2 : ℝ) ^ d)`. -/
@[simp] theorem volume_symmCube (d : ℕ) : volume (symmCube d) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
  rw [symmCube_eq_preimage_pi, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_fin]; norm_num
/-- Real Lebesgue volume of `symmCube d` equals `(2 : ℝ) ^ d`. -/
theorem volume_symmCube_toReal (d : ℕ) : (volume (symmCube d)).toReal = (2 : ℝ) ^ d := by
  rw [volume_symmCube, ENNReal.toReal_ofReal (by positivity)]
/-- Two-point antipodal quadrature rule $\xi_{\mathrm{ant}}(x) = ((x, -x), (2^{d-1}, 2^{d-1}))$. -/
def antipodalCubeRule {d : ℕ} (x : E^d) : QuadratureRule d 2 :=
  ⟨![x, -x], fun _ ↦ (2 : ℝ) ^ (d - 1)⟩
theorem antipodalCubeRule_def {d : ℕ} (x : E^d) :
    antipodalCubeRule x = ⟨![x, -x], fun _ ↦ (2 : ℝ) ^ (d - 1)⟩ := rfl
@[simp, grind =] theorem antipodalCubeRule_nodes {d : ℕ} (x : E^d) :
    (antipodalCubeRule x).nodes = ![x, -x] := rfl
@[simp, grind =] theorem antipodalCubeRule_weights {d : ℕ} (x : E^d) (j : Fin 2) :
    (antipodalCubeRule x).weights j = (2 : ℝ) ^ (d - 1) := rfl
@[simp] theorem antipodalCubeRule_eval {d : ℕ} (x : E^d) (f : E^d → ℝ) :
    (antipodalCubeRule x).eval f = (2 : ℝ) ^ (d - 1) * (f x + f (-x)) := by
  rw [QuadratureRule.eval_def, Fin.sum_univ_two]; simp [antipodalCubeRule, mul_add]
/-- Continuity of `antipodalCubeRule`. -/
@[fun_prop] theorem continuous_antipodalCubeRule {d : ℕ} :
    Continuous (antipodalCubeRule (d := d)) := by
  refine QuadratureRule.continuous_mk (continuous_pi fun j ↦ ?_) continuous_const
  fin_cases j
  · exact continuous_id
  · exact continuous_neg
/-- Measurability of `antipodalCubeRule`. -/
@[fun_prop] theorem measurable_antipodalCubeRule {d : ℕ} :
    Measurable (antipodalCubeRule (d := d)) :=
  continuous_antipodalCubeRule.measurable
/-- `antipodalCubeRule x` has nonnegative weights. -/
theorem hasNonnegWeights_antipodalCubeRule {d : ℕ} (x : E^d) :
    (antipodalCubeRule x).HasNonnegWeights := fun _ ↦ pow_nonneg (by norm_num) _
private lemma measurePreserving_neg_symmCube (d : ℕ) : MeasurePreserving (fun y : E^d ↦ -y)
      (volume.restrict (symmCube d)) (volume.restrict (symmCube d)) := by
  have hmap : Measure.map (fun y : E^d ↦ -y) volume = volume := by
    let L : E^d →ₗ[ℝ] E^d := (-1 : ℝ) • LinearMap.id
    have hdet : LinearMap.det L = (-1 : ℝ) ^ d := by
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    have hne : LinearMap.det L ≠ 0 := by rw [hdet]; positivity
    rw [(show (fun y : E^d ↦ -y) = L by ext; simp [L]),
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne, hdet, abs_inv, abs_pow, abs_neg,
      abs_one, one_pow, inv_one, ENNReal.ofReal_one, one_smul]
  have hpre : (fun y : E^d ↦ -y) ⁻¹' symmCube d = symmCube d := by ext; exact neg_mem_symmCube_iff
  simpa [hpre] using (⟨measurable_neg, hmap⟩ : MeasurePreserving (fun y : E^d ↦ -y) volume volume)
    |>.restrict_preimage_emb (Homeomorph.neg (E^d)).toMeasurableEquiv.measurableEmbedding
    (symmCube d)
private lemma setIntegral_coord_symmCube_eq_zero {d : ℕ} (i : Fin d) :
    ∫ y in symmCube d, y i = 0 := by
  have hneg : (∫ y in symmCube d, y i) = -(∫ y in symmCube d, y i) := by
    refine ((measurePreserving_neg_symmCube d).integral_comp
      (Homeomorph.neg (E^d)).toMeasurableEquiv.measurableEmbedding
      (fun y : E^d ↦ y i)).symm.trans ?_
    simp_rw [PiLp.neg_apply, integral_neg]
  linarith
/-- For `0 < d`, every `antipodalCubeRule x` is exact of polynomial order `1` on `symmCube d`. -/
theorem isExactOrder_antipodalCubeRule_one {d : ℕ} (hd : 0 < d) (x : E^d) :
    (antipodalCubeRule x).IsExactOrder (symmCube d) 1 := by
  intro P hP
  have htwo_pow : 2 * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
    rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨k, rfl⟩; simp [pow_succ']
  have hfun : evalMvPoly P =
      fun y ↦ ∑ s ∈ P.support, evalMvPoly (MvPolynomial.monomial s (P.coeff s)) y := by
    ext y; conv_lhs => rw [P.as_sum]
    simp_rw [evalMvPoly_def]; exact map_sum (MvPolynomial.eval (WithLp.ofLp y)) _ P.support
  have hmono_int : ∀ s ∈ P.support,
      IntegrableOn (evalMvPoly (MvPolynomial.monomial s (P.coeff s))) (symmCube d) volume :=
    fun _ _ ↦ (continuous_evalMvPoly _).continuousOn.integrableOn_compact (isCompact_symmCube d)
  have hmono_exact : ∀ s ∈ P.support,
      (antipodalCubeRule x).eval (evalMvPoly (MvPolynomial.monomial s (P.coeff s))) =
        ∫ y in symmCube d, evalMvPoly (MvPolynomial.monomial s (P.coeff s)) y := fun s hs ↦ by
    have hs_le : (s.sum fun _ e ↦ e) ≤ 1 := (Finset.le_sup hs).trans hP
    by_cases hs0 : s = 0
    · subst hs0
      rw [(show evalMvPoly (d := d) (MvPolynomial.monomial 0 (P.coeff 0)) = fun _ ↦ P.coeff 0 by
        ext; simp [evalMvPoly_def]), antipodalCubeRule_eval, setIntegral_const, Measure.real,
        volume_symmCube_toReal, smul_eq_mul]
      linarith [congrArg (· * P.coeff 0) htwo_pow]
    · obtain ⟨i, hi_supp, hi_pos⟩ : ∃ i ∈ s.support, 0 < s i := by
        by_contra hall; push Not at hall
        exact hs0 (Finsupp.ext fun i ↦ if hi : i ∈ s.support then Nat.le_zero.mp (hall i hi)
          else Finsupp.notMem_support_iff.mp hi)
      have hs_eq : s = Finsupp.single i 1 := Finsupp.ext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [Finsupp.single_eq_same]
          have hj_le : s j ≤ s.sum fun _ e ↦ e := by
            rw [Finsupp.sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi_supp
          omega
        · simp only [Finsupp.single_eq_of_ne hji]
          by_contra hj_ne
          have hpair : s i + s j ≤ s.sum fun _ e ↦ e := by
            rw [Finsupp.sum]; exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) hi_supp
              (Finsupp.mem_support_iff.mpr hj_ne) (Ne.symm hji)
          have := Nat.pos_of_ne_zero hj_ne; omega
      subst hs_eq
      rw [(show evalMvPoly (MvPolynomial.monomial (Finsupp.single i 1)
        (P.coeff (Finsupp.single i 1))) = fun y ↦ P.coeff (Finsupp.single i 1) * y i by
        ext; simp [evalMvPoly_def, MvPolynomial.eval_monomial]), antipodalCubeRule_eval,
        PiLp.neg_apply, integral_const_mul, setIntegral_coord_symmCube_eq_zero, mul_zero]; ring
  rw [hfun, antipodalCubeRule_eval]; simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun _ _ ↦ (antipodalCubeRule_eval x _).symm,
    integral_finsetSum P.support hmono_int]
  exact Finset.sum_congr rfl hmono_exact
private lemma isClosedEmbedding_antipodalCubeRule (d : ℕ) :
    Topology.IsClosedEmbedding (antipodalCubeRule (d := d)) :=
  (show Function.LeftInverse (fun ξ : QuadratureRule d 2 ↦ ξ.nodes 0) (antipodalCubeRule (d := d))
    from fun _ ↦ rfl).isClosedEmbedding
    ((continuous_apply 0).comp QuadratureRule.continuous_nodes) continuous_antipodalCubeRule
/-- Pushing forward any measure along `antipodalCubeRule` gives stochastic order `1`. -/
theorem isStochasticOrder_map_antipodalCubeRule_one {d : ℕ} (hd : 0 < d) (ν : Measure (E^d)) :
    IsStochasticOrder (ν.map antipodalCubeRule) (symmCube d) 1 := by
  rw [isStochasticOrder_iff]
  have hmeas := (isClosedEmbedding_antipodalCubeRule d).isClosed_range.measurableSet
  have hae : ∀ᵐ ξ ∂(ν.map antipodalCubeRule), ξ ∈ Set.range (antipodalCubeRule (d := d)) := by
    rw [ae_iff]
    change (ν.map antipodalCubeRule) (Set.range (antipodalCubeRule (d := d)))ᶜ = 0
    rw [Measure.map_apply measurable_antipodalCubeRule hmeas.compl]
    simp [show antipodalCubeRule ⁻¹' (Set.range (antipodalCubeRule (d := d)))ᶜ = ∅ by ext; simp]
  filter_upwards [hae] with ξ hξ
  rcases hξ with ⟨x, rfl⟩; exact isExactOrder_antipodalCubeRule_one hd x
/-- Pushing forward `volume[|symmCube d]` along `antipodalCubeRule` yields an unbiased rule. -/
theorem isUnbiasedRule_map_antipodalCubeRule {d : ℕ} (hd : 0 < d) :
    IsUnbiasedRule ((ProbabilityTheory.cond volume (symmCube d)).map antipodalCubeRule)
      (symmCube d) := by
  intro f hf
  have hemb := (isClosedEmbedding_antipodalCubeRule d).measurableEmbedding
  have htwo_pow : 2 * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
    rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨k, rfl⟩; simp [pow_succ']
  have hmp_neg := measurePreserving_neg_symmCube d
  have hemb_neg := (Homeomorph.neg (E^d)).toMeasurableEquiv.measurableEmbedding
  have hf_neg : IntegrableOn (fun x ↦ f (-x)) (symmCube d) volume :=
    (hmp_neg.integrable_comp_emb hemb_neg).mpr hf
  have hc_top : (volume (symmCube d))⁻¹ ≠ ⊤ := by
    rw [volume_symmCube, ENNReal.inv_ne_top]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc_zero : (volume (symmCube d))⁻¹ ≠ 0 := by
    rw [volume_symmCube, ENNReal.inv_ne_zero]; exact ENNReal.ofReal_ne_top
  refine ⟨?_, ?_⟩
  · rw [hemb.integrable_map_iff,
      (show ((fun ξ : QuadratureRule d 2 ↦ ξ.eval f) ∘ antipodalCubeRule) =
        fun x ↦ (2 : ℝ) ^ (d - 1) * (f x + f (-x)) from funext fun x ↦ antipodalCubeRule_eval x f)]
    exact (integrable_smul_measure hc_zero hc_top).mpr ((hf.add hf_neg).const_mul _)
  · rw [hemb.integral_map]; simp_rw [antipodalCubeRule_eval]
    rw [ProbabilityTheory.cond, integral_smul_measure, volume_symmCube, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, integral_const_mul,
      integral_add hf hf_neg, hmp_neg.integral_comp hemb_neg f,
      (show ((2 : ℝ) ^ (d - 1) * ((∫ a in symmCube d, f a) + ∫ y in symmCube d, f y)) =
        (2 : ℝ) ^ d * ∫ y in symmCube d, f y by
        linarith [congrArg (· * ∫ y in symmCube d, f y) htwo_pow]),
      inv_mul_cancel_left₀ (by positivity)]
/-- Exact integral of a squared coordinate over `symmCube d`: $\int_{[-1, 1]^d} y_i^2 = 2^d / 3$. -/
theorem setIntegral_sq_coord_symmCube {d : ℕ} (i : Fin d) :
    ∫ y in symmCube d, (y i) ^ 2 = (2 : ℝ) ^ d / 3 := by
  have htwo_pow : 2 * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
    rcases Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne' with ⟨k, rfl⟩; simp [pow_succ']
  let S : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1
  rw [(show (∫ y in symmCube d, (y i) ^ 2) = ∫ u in S, (u i) ^ 2 by
    rw [symmCube_eq_preimage_pi]
    exact (PiLp.volume_preserving_ofLp (Fin d)).setIntegral_preimage_emb
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun u : Fin d → ℝ ↦ (u i) ^ 2) S),
    (show (volume : Measure (Fin d → ℝ)).restrict S =
      Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1) by
      rw [volume_pi, Measure.restrict_pi_pi])]
  let factor : Fin d → ℝ → ℝ := fun j t ↦ if j = i then t ^ 2 else 1
  have hint_sq : ∫ t in Set.Icc (-1 : ℝ) 1, t ^ 2 = (2 : ℝ) / 3 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ by simpa using ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring))
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).intervalIntegrable (-1) 1)]; norm_num
  have hint_one : ∫ _ in Set.Icc (-1 : ℝ) 1, (1 : ℝ) = 2 := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul]; norm_num
  rw [(show (fun u : Fin d → ℝ ↦ (u i) ^ 2) = fun u ↦ ∏ j : Fin d, factor j (u j) by
    ext; simp [factor]), integral_fintype_prod_eq_prod]
  have hfactor_int : ∀ j : Fin d,
      (∫ t in Set.Icc (-1 : ℝ) 1, factor j t) = if j = i then (2 : ℝ) / 3 else 2 := fun j ↦ by
    by_cases hji : j = i <;> simp [factor, hji, hint_sq, hint_one]
  simp_rw [hfactor_int]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have herase : ∏ j ∈ Finset.univ.erase i, (if j = i then (2 : ℝ) / 3 else 2) =
      (2 : ℝ) ^ (d - 1) := by
    have hcongr : ∏ j ∈ Finset.univ.erase i, (if j = i then (2 : ℝ) / 3 else 2) =
        ∏ _ ∈ Finset.univ.erase i, (2 : ℝ) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  rw [(show (if i = i then (2 : ℝ) / 3 else 2) = (2 : ℝ) / 3 by simp), herase]; linarith
/-- **Order sharpness**: at `x = (1, …, 1)`, `antipodalCubeRule x` is not exact of order `2`. -/
theorem not_isExactOrder_antipodalCubeRule_ones_two {d : ℕ} (hd : 0 < d) :
    ¬ (antipodalCubeRule (WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ))).IsExactOrder (symmCube d) 2 := by
  intro hexact
  let i₀ : Fin d := ⟨0, hd⟩
  have heq := hexact ((MvPolynomial.X i₀) ^ 2) ((MvPolynomial.totalDegree_pow _ _).trans (by simp))
  have htwo_pow : 2 * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
    rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨k, rfl⟩; simp [pow_succ']
  rw [antipodalCubeRule_eval,
    (show evalMvPoly ((MvPolynomial.X i₀ : MvPolynomial (Fin d) ℝ) ^ 2) =
      fun y : E^d ↦ (y i₀) ^ 2 by ext; simp),
    setIntegral_sq_coord_symmCube] at heq
  simp only [PiLp.neg_apply] at heq
  linarith [htwo_pow, show (0 : ℝ) < (2 : ℝ) ^ d by positivity]

end Quadrature
