module

public import PaperLib.Optimization.SumOfSquares.LasserreHierarchy
public import PaperLib.Algebra.Order.Positivstellensatz
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Lasserre Moment–SOS Hierarchy for Parametric Min-Max Polynomial Optimization

This module formalizes parametric constrained real polynomial optimization problems (POPs) and
Lasserre's sum-of-squares (SOS) polynomial lower-bound approximation scheme for the min-max value
function:

1. **Parametric semialgebraic POPs**: `ParametricSemialgebraicPOP σ τ ιEq ιIneq` bundling an
   objective `obj : MvPolynomial (σ ⊕ τ) ℝ`, equality constraints `eqCon`, inequality constraints
   `ineqCon`, and a parameter set `paramSet : Set (τ → ℝ)`, together with parameter specialization
   `specializePoly`, fiber problems `ParametricSemialgebraicPOP.fiberPOP`, fiber infima
   `ParametricSemialgebraicPOP.fiberInf`, and the min-max supremum
   `ParametricSemialgebraicPOP.minimaxSup`.
2. **Joint quadratic module and bounded-degree SOS certificates**:
   `ParametricSemialgebraicPOP.jointQuadraticModule`, parameter polynomial lifting
   `liftParamPoly`, the degree-`ν` SOS lower-bound certificate
   `ParametricSemialgebraicPOP.IsBoundedDegreeSOSLowerBound`, pointwise lower-bound soundness
   (`ParametricSemialgebraicPOP.eval_le_fiberInf_of_isBoundedDegreeSOSLowerBound`), degree
   monotonicity (`ParametricSemialgebraicPOP.isBoundedDegreeSOSLowerBound_mono`), and the
   moment-weighted supremum value `ParametricSemialgebraicPOP.sosLowerBoundSup`.
3. **Asymptotic convergence of the parametric SOS hierarchy**:
   - `ParametricSemialgebraicPOP.tendsto_sosLowerBoundSup_integral`: under Putinar's Archimedean
     condition on the joint quadratic module, compact nonempty `paramSet`, nonempty fibers, and
     a probability measure `μ` supported on `paramSet`, the degree-`ν` SOS supremum converges to
     `∫ θ, (P.fiberInf θ).toReal ∂μ` via Vitali–Carathéodory Lipschitz approximation from below,
     Stone–Weierstrass polynomial approximation, and Putinar's Positivstellensatz.
   - `ParametricSemialgebraicPOP.minimax_sos_convergence`: any asymptotically optimal sequence of
     degree-`ν` SOS lower-bound polynomials `(V_seq ν)` yields uniform lower bounds on `paramSet`,
     `L¹(μ)` convergence to the fiber value function `V`, almost-everywhere and Egorov
     almost-uniform convergence of the running-maximum envelope `V_tilde`, convergence of the
     upper-envelope suprema `V_hat_star` to `P.minimaxSup.toReal` when `μ` has full support on
     `paramSet`, and convergence of approximate maximizers when `V` is continuous on `paramSet`.
4. **Concrete `Fin 1 × Fin 1` witnesses**: positive and negative witnesses on
   `parametricQuadraticPOPFin1`.

## Main declarations

- `Optimization.SumOfSquares.ParametricSemialgebraicPOP`,
  `Optimization.SumOfSquares.specializePoly`,
  `Optimization.SumOfSquares.eval_specializePoly`,
  `Optimization.SumOfSquares.ParametricSemialgebraicPOP.fiberPOP`,
  `Optimization.SumOfSquares.ParametricSemialgebraicPOP.fiberInf`,
  `Optimization.SumOfSquares.ParametricSemialgebraicPOP.minimaxSup`.
- `Optimization.SumOfSquares.ParametricSemialgebraicPOP.jointQuadraticModule`,
  `Optimization.SumOfSquares.ParametricSemialgebraicPOP.basicClosedSet_jointQuadraticModule`,
  `Optimization.SumOfSquares.liftParamPoly`,
  `Optimization.SumOfSquares.eval_liftParamPoly`,
  `Optimization.SumOfSquares.ParametricSemialgebraicPOP.IsBoundedDegreeSOSLowerBound`,
  `ParametricSemialgebraicPOP.eval_le_fiberInf_of_isBoundedDegreeSOSLowerBound`,
  `Optimization.SumOfSquares.ParametricSemialgebraicPOP.isBoundedDegreeSOSLowerBound_mono`,
  `Optimization.SumOfSquares.ParametricSemialgebraicPOP.sosLowerBoundSup`.
- `Optimization.SumOfSquares.ParametricSemialgebraicPOP.tendsto_sosLowerBoundSup_integral`,
  `Optimization.SumOfSquares.ParametricSemialgebraicPOP.minimax_sos_convergence`.
- `Optimization.SumOfSquares.parametricQuadraticPOPFin1`,
  `Optimization.SumOfSquares.isBoundedDegreeSOSLowerBound_parametricQuadraticPOPFin1`,
  `Optimization.SumOfSquares.not_isBoundedDegreeSOSLowerBound_parametricQuadraticPOPFin1`.

## References

* Shucheng Kang, Yuxiao Chen, Heng Yang, Marco Pavone, *Verification and Synthesis of Robust
  Control Barrier Functions: Multilevel Polynomial Optimization and Semidefinite Relaxation*,
  arXiv:2303.10081 (2023) (source licensed under CC BY 4.0).
-/

public section

open MvPolynomial MeasureTheory Filter
open scoped Topology ENNReal

namespace Optimization.SumOfSquares

/-! ### Parametric semialgebraic polynomial optimization problems -/

/-- A parametric constrained real polynomial optimization problem on `σ → ℝ` parameterized by
`θ ∈ paramSet ⊆ (τ → ℝ)`, minimizing `obj` over `x : σ → ℝ` subject to `eqCon i = 0` and
`0 ≤ ineqCon j` and maximizing the resulting infimum over `θ ∈ paramSet`. -/
@[ext] structure ParametricSemialgebraicPOP (σ τ ιEq ιIneq : Type*) where
  /-- Joint objective polynomial in decision variables `σ` and parameter variables `τ`. -/
  obj : MvPolynomial (σ ⊕ τ) ℝ
  /-- Indexed family of joint polynomial equality constraints `eqCon i = 0`. -/
  eqCon : ιEq → MvPolynomial (σ ⊕ τ) ℝ
  /-- Indexed family of joint polynomial inequality constraints `0 ≤ ineqCon j`. -/
  ineqCon : ιIneq → MvPolynomial (σ ⊕ τ) ℝ
  /-- Parameter constraint set `Θ ⊆ (τ → ℝ)`. -/
  paramSet : Set (τ → ℝ)

section ParametricBasic

variable {σ τ ιEq ιIneq : Type*}

/-- Specialize a joint polynomial `p : MvPolynomial (σ ⊕ τ) ℝ` at a fixed parameter vector
`θ : τ → ℝ` by substituting `X s` for `Sum.inl s` and `C (θ t)` for `Sum.inr t`. -/
noncomputable def specializePoly (p : MvPolynomial (σ ⊕ τ) ℝ) (θ : τ → ℝ) : MvPolynomial σ ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C (Sum.elim MvPolynomial.X (fun t ↦ MvPolynomial.C (θ t))) p

/-- Explicit definitional formula for `specializePoly`. -/
theorem specializePoly_def (p : MvPolynomial (σ ⊕ τ) ℝ) (θ : τ → ℝ) :
    specializePoly p θ =
      MvPolynomial.eval₂ MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun t ↦ MvPolynomial.C (θ t))) p := by rfl

/-- Evaluating `specializePoly p θ` at `y : σ → ℝ` equals evaluating `p` at `Sum.elim y θ`. -/
@[simp, grind =] theorem eval_specializePoly (p : MvPolynomial (σ ⊕ τ) ℝ) (y : σ → ℝ)
    (θ : τ → ℝ) :
    eval y (specializePoly p θ) = eval (Sum.elim y θ) p := by
  have hhom : (MvPolynomial.eval y).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun t ↦ MvPolynomial.C (θ t)))) =
      MvPolynomial.eval (Sum.elim y θ) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro z; cases z <;> simp
  rw [specializePoly_def]
  exact RingHom.congr_fun hhom p

/-- The fiber polynomial optimization problem obtained by fixing `θ : τ → ℝ` in `P`. -/
noncomputable def ParametricSemialgebraicPOP.fiberPOP
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) (θ : τ → ℝ) :
    SemialgebraicPOP σ ιEq ιIneq where
  obj := specializePoly P.obj θ
  eqCon i := specializePoly (P.eqCon i) θ
  ineqCon j := specializePoly (P.ineqCon j) θ

/-- Explicit definitional formula for `ParametricSemialgebraicPOP.fiberPOP`. -/
theorem ParametricSemialgebraicPOP.fiberPOP_def (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq)
    (θ : τ → ℝ) :
    P.fiberPOP θ =
      SemialgebraicPOP.mk (specializePoly P.obj θ)
        (fun i ↦ specializePoly (P.eqCon i) θ)
        (fun j ↦ specializePoly (P.ineqCon j) θ) := by rfl

@[simp, grind =] theorem ParametricSemialgebraicPOP.fiberPOP_obj
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) (θ : τ → ℝ) :
    (P.fiberPOP θ).obj = specializePoly P.obj θ := by rfl

@[simp, grind =] theorem ParametricSemialgebraicPOP.fiberPOP_eqCon
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) (θ : τ → ℝ) (i : ιEq) :
    (P.fiberPOP θ).eqCon i = specializePoly (P.eqCon i) θ := by rfl

@[simp, grind =] theorem ParametricSemialgebraicPOP.fiberPOP_ineqCon
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) (θ : τ → ℝ) (j : ιIneq) :
    (P.fiberPOP θ).ineqCon j = specializePoly (P.ineqCon j) θ := by rfl

/-- Characterization of feasibility in the fiber POP at `θ : τ → ℝ`. -/
theorem ParametricSemialgebraicPOP.mem_fiberPOP_popFeasibleSet_iff
    {P : ParametricSemialgebraicPOP σ τ ιEq ιIneq} {θ : τ → ℝ} {y : σ → ℝ} :
    y ∈ (P.fiberPOP θ).popFeasibleSet ↔
      (∀ i, eval (Sum.elim y θ) (P.eqCon i) = 0) ∧
        (∀ j, 0 ≤ eval (Sum.elim y θ) (P.ineqCon j)) := by
  simp [SemialgebraicPOP.mem_popFeasibleSet_iff]

/-- The extended-real fiber infimum `V(θ) = inf_{y ∈ K(θ)} P.obj(y, θ)` in `EReal`. -/
noncomputable def ParametricSemialgebraicPOP.fiberInf
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) (θ : τ → ℝ) : EReal :=
  (P.fiberPOP θ).popInf

/-- Explicit definitional formula for `ParametricSemialgebraicPOP.fiberInf`. -/
theorem ParametricSemialgebraicPOP.fiberInf_def
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) (θ : τ → ℝ) :
    P.fiberInf θ = (P.fiberPOP θ).popInf := by rfl

/-- The extended-real min-max supremum `sup_{θ ∈ P.paramSet} P.fiberInf θ` in `EReal`. -/
noncomputable def ParametricSemialgebraicPOP.minimaxSup
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) : EReal :=
  sSup (P.fiberInf '' P.paramSet)

/-- Explicit definitional formula for `ParametricSemialgebraicPOP.minimaxSup`. -/
theorem ParametricSemialgebraicPOP.minimaxSup_def
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) :
    P.minimaxSup = sSup (P.fiberInf '' P.paramSet) := by rfl

/-! ### Joint quadratic module and bounded-degree SOS lower-bound certificates -/

/-- The joint quadratic module on `MvPolynomial (σ ⊕ τ) ℝ` generated by `P.ineqCon j` and
`± P.eqCon i`. -/
noncomputable def ParametricSemialgebraicPOP.jointQuadraticModule
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) : AddSubmonoid (MvPolynomial (σ ⊕ τ) ℝ) :=
  AddSubmonoid.quadraticModuleClosure
    (Set.range P.ineqCon ∪ Set.range P.eqCon ∪ Set.range (fun i ↦ -P.eqCon i))

/-- Explicit definitional formula for `ParametricSemialgebraicPOP.jointQuadraticModule`. -/
theorem ParametricSemialgebraicPOP.jointQuadraticModule_def
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) :
    P.jointQuadraticModule =
      AddSubmonoid.quadraticModuleClosure
        (Set.range P.ineqCon ∪ Set.range P.eqCon ∪ Set.range (fun i ↦ -P.eqCon i)) := by rfl

/-- The basic closed semialgebraic locus cut out by `P.jointQuadraticModule`. -/
@[simp, grind =] theorem ParametricSemialgebraicPOP.basicClosedSet_jointQuadraticModule
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) :
    basicClosedSet (P.jointQuadraticModule : Set (MvPolynomial (σ ⊕ τ) ℝ)) =
      {z : σ ⊕ τ → ℝ | (∀ i, eval z (P.eqCon i) = 0) ∧ (∀ j, 0 ≤ eval z (P.ineqCon j))} := by
  rw [jointQuadraticModule_def, basicClosedSet_quadraticModuleClosure]
  ext z
  rw [basicClosedSet_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · intro hz
    refine ⟨fun i ↦ le_antisymm ?_ ?_, fun j ↦ hz _ (Or.inl (Or.inl ⟨j, rfl⟩))⟩
    · have hneg := hz (-P.eqCon i) (Or.inr ⟨i, rfl⟩)
      rw [map_neg] at hneg
      linarith
    · exact hz (P.eqCon i) (Or.inl (Or.inr ⟨i, rfl⟩))
  · rintro ⟨heq, hineq⟩ f hf
    rcases hf with (⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact hineq j
    · simp [heq i]
    · simp [heq i]

/-- Membership of `Sum.elim y θ` in `basicClosedSet P.jointQuadraticModule` is equivalent to
fiber feasibility `y ∈ (P.fiberPOP θ).popFeasibleSet`. -/
theorem ParametricSemialgebraicPOP.sum_elim_mem_basicClosedSet_iff
    {P : ParametricSemialgebraicPOP σ τ ιEq ιIneq} {y : σ → ℝ} {θ : τ → ℝ} :
    Sum.elim y θ ∈ basicClosedSet (P.jointQuadraticModule : Set (MvPolynomial (σ ⊕ τ) ℝ)) ↔
      y ∈ (P.fiberPOP θ).popFeasibleSet := by
  rw [basicClosedSet_jointQuadraticModule, mem_fiberPOP_popFeasibleSet_iff]
  rfl

/-- Lift a parameter polynomial `q : MvPolynomial τ ℝ` to `MvPolynomial (σ ⊕ τ) ℝ` along
`Sum.inr`. -/
noncomputable def liftParamPoly (q : MvPolynomial τ ℝ) : MvPolynomial (σ ⊕ τ) ℝ :=
  MvPolynomial.rename Sum.inr q

/-- Explicit definitional formula for `liftParamPoly`. -/
theorem liftParamPoly_def (q : MvPolynomial τ ℝ) :
    liftParamPoly (σ := σ) q = MvPolynomial.rename Sum.inr q := by rfl

/-- Evaluating `liftParamPoly q` at `Sum.elim y θ` recovers `eval θ q`. -/
@[simp, grind =] theorem eval_liftParamPoly (q : MvPolynomial τ ℝ) (y : σ → ℝ) (θ : τ → ℝ) :
    eval (Sum.elim y θ) (liftParamPoly (σ := σ) q) = eval θ q := by
  rw [liftParamPoly_def, eval_rename]
  rfl

/-- Order-`ν` bounded-degree sum-of-squares lower-bound certificate for a parameter polynomial
`q : MvPolynomial τ ℝ` relative to `P`: `q.totalDegree ≤ 2 * ν` and `P.obj - liftParamPoly q`
decomposes as `σ₀ + ∑ j, σIneq j * P.ineqCon j + ∑ i, μEq i * P.eqCon i` with bounded-degree SOS
weights `σ₀`, `σIneq j` and bounded-degree multipliers `μEq i`. -/
def ParametricSemialgebraicPOP.IsBoundedDegreeSOSLowerBound
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) (ν : ℕ) (q : MvPolynomial τ ℝ) : Prop :=
  q.totalDegree ≤ 2 * ν ∧
    ∃ (σ₀ : MvPolynomial (σ ⊕ τ) ℝ)
      (σIneq : ιIneq →₀ MvPolynomial (σ ⊕ τ) ℝ)
      (μEq : ιEq →₀ MvPolynomial (σ ⊕ τ) ℝ),
      IsBoundedDegreeSOS ν σ₀ ∧
      (∀ j, IsBoundedDegreeSOS (ν - polyHalfDegree (P.ineqCon j)) (σIneq j)) ∧
      (∀ i, (μEq i).totalDegree ≤ 2 * (ν - polyHalfDegree (P.eqCon i))) ∧
      P.obj - liftParamPoly q =
        σ₀ + Finsupp.sum σIneq (fun j s ↦ s * P.ineqCon j) +
          Finsupp.sum μEq (fun i m ↦ m * P.eqCon i)

/-- Explicit definitional formula for `ParametricSemialgebraicPOP.IsBoundedDegreeSOSLowerBound`. -/
theorem ParametricSemialgebraicPOP.isBoundedDegreeSOSLowerBound_def
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) (ν : ℕ) (q : MvPolynomial τ ℝ) :
    P.IsBoundedDegreeSOSLowerBound ν q =
      (q.totalDegree ≤ 2 * ν ∧
        ∃ (σ₀ : MvPolynomial (σ ⊕ τ) ℝ)
          (σIneq : ιIneq →₀ MvPolynomial (σ ⊕ τ) ℝ)
          (μEq : ιEq →₀ MvPolynomial (σ ⊕ τ) ℝ),
          IsBoundedDegreeSOS ν σ₀ ∧
          (∀ j, IsBoundedDegreeSOS (ν - polyHalfDegree (P.ineqCon j)) (σIneq j)) ∧
          (∀ i, (μEq i).totalDegree ≤ 2 * (ν - polyHalfDegree (P.eqCon i))) ∧
          P.obj - liftParamPoly q =
            σ₀ + Finsupp.sum σIneq (fun j s ↦ s * P.ineqCon j) +
              Finsupp.sum μEq (fun i m ↦ m * P.eqCon i)) := by rfl

/-- Characterization of `ParametricSemialgebraicPOP.IsBoundedDegreeSOSLowerBound`. -/
@[simp, grind =] theorem ParametricSemialgebraicPOP.isBoundedDegreeSOSLowerBound_iff
    {P : ParametricSemialgebraicPOP σ τ ιEq ιIneq} {ν : ℕ} {q : MvPolynomial τ ℝ} :
    P.IsBoundedDegreeSOSLowerBound ν q ↔
      q.totalDegree ≤ 2 * ν ∧
        ∃ (σ₀ : MvPolynomial (σ ⊕ τ) ℝ)
          (σIneq : ιIneq →₀ MvPolynomial (σ ⊕ τ) ℝ)
          (μEq : ιEq →₀ MvPolynomial (σ ⊕ τ) ℝ),
          IsBoundedDegreeSOS ν σ₀ ∧
          (∀ j, IsBoundedDegreeSOS (ν - polyHalfDegree (P.ineqCon j)) (σIneq j)) ∧
          (∀ i, (μEq i).totalDegree ≤ 2 * (ν - polyHalfDegree (P.eqCon i))) ∧
          P.obj - liftParamPoly q =
            σ₀ + Finsupp.sum σIneq (fun j s ↦ s * P.ineqCon j) +
              Finsupp.sum μEq (fun i m ↦ m * P.eqCon i) := by rfl

/-- **Pointwise Lower-Bound Soundness**: if `P.IsBoundedDegreeSOSLowerBound ν q`, then for every
parameter `θ : τ → ℝ` and every fiber-feasible `y ∈ (P.fiberPOP θ).popFeasibleSet`,
`eval θ q ≤ eval y (P.fiberPOP θ).obj`, and consequently `(eval θ q : EReal) ≤ P.fiberInf θ`. -/
theorem ParametricSemialgebraicPOP.eval_le_fiberInf_of_isBoundedDegreeSOSLowerBound
    {P : ParametricSemialgebraicPOP σ τ ιEq ιIneq} {ν : ℕ} {q : MvPolynomial τ ℝ}
    (hq : P.IsBoundedDegreeSOSLowerBound ν q) (θ : τ → ℝ) :
    (∀ y ∈ (P.fiberPOP θ).popFeasibleSet, eval θ q ≤ eval y (P.fiberPOP θ).obj) ∧
      (eval θ q : EReal) ≤ P.fiberInf θ := by
  rcases isBoundedDegreeSOSLowerBound_iff.mp hq with
    ⟨_, σ₀, σIneq, μEq, hσ₀, hσIneq, _, hdecomp⟩
  have hpoint : ∀ y ∈ (P.fiberPOP θ).popFeasibleSet, eval θ q ≤ eval y (P.fiberPOP θ).obj := by
    intro y hy
    rw [mem_fiberPOP_popFeasibleSet_iff] at hy
    have hev := congrArg (eval (Sum.elim y θ)) hdecomp
    simp only [map_sub, eval_liftParamPoly, map_add, Finsupp.sum, map_sum, map_mul] at hev
    have h0 : 0 ≤ eval (Sum.elim y θ) σ₀ := hσ₀.eval_nonneg _
    have hineq : 0 ≤ ∑ j ∈ σIneq.support, eval (Sum.elim y θ) (σIneq j) *
        eval (Sum.elim y θ) (P.ineqCon j) :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg ((hσIneq j).eval_nonneg _) (hy.2 j)
    have heq : ∑ i ∈ μEq.support, eval (Sum.elim y θ) (μEq i) *
        eval (Sum.elim y θ) (P.eqCon i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hy.1 i]
    rw [fiberPOP_obj, eval_specializePoly]
    linarith
  refine ⟨hpoint, ?_⟩
  rw [fiberInf_def, SemialgebraicPOP.le_popInf_iff]
  intro y hy
  exact EReal.coe_le_coe_iff.mpr (hpoint y hy)

/-- **Degree Monotonicity of SOS Lower-Bound Certificates**: if `ν₁ ≤ ν₂` and
`P.IsBoundedDegreeSOSLowerBound ν₁ q`, then `P.IsBoundedDegreeSOSLowerBound ν₂ q`. -/
theorem ParametricSemialgebraicPOP.isBoundedDegreeSOSLowerBound_mono
    {P : ParametricSemialgebraicPOP σ τ ιEq ιIneq} {ν₁ ν₂ : ℕ} (hν : ν₁ ≤ ν₂)
    {q : MvPolynomial τ ℝ} (hq : P.IsBoundedDegreeSOSLowerBound ν₁ q) :
    P.IsBoundedDegreeSOSLowerBound ν₂ q := by
  rcases isBoundedDegreeSOSLowerBound_iff.mp hq with
    ⟨hqdeg, σ₀, σIneq, μEq, hσ₀, hσIneq, hμEq, hdecomp⟩
  refine isBoundedDegreeSOSLowerBound_iff.mpr
    ⟨hqdeg.trans (Nat.mul_le_mul_left 2 hν), σ₀, σIneq, μEq,
      hσ₀.mono hν,
      fun j ↦ (hσIneq j).mono (Nat.sub_le_sub_right hν _),
      fun i ↦ (hμEq i).trans (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right hν _)),
      hdecomp⟩

/-- Every element of `P.jointQuadraticModule` admits a bounded-degree decomposition into
bounded-degree SOS weights and bounded-degree equality multipliers at some finite degree `ν₀`. -/
private lemma exists_boundedDegree_decomp_of_mem_jointQuadraticModule
    {P : ParametricSemialgebraicPOP σ τ ιEq ιIneq} {f : MvPolynomial (σ ⊕ τ) ℝ}
    (hf : f ∈ P.jointQuadraticModule) :
    ∃ (ν₀ : ℕ) (σ₀ : MvPolynomial (σ ⊕ τ) ℝ)
      (σIneq : ιIneq →₀ MvPolynomial (σ ⊕ τ) ℝ)
      (μEq : ιEq →₀ MvPolynomial (σ ⊕ τ) ℝ),
      IsBoundedDegreeSOS ν₀ σ₀ ∧
      (∀ j, IsBoundedDegreeSOS (ν₀ - polyHalfDegree (P.ineqCon j)) (σIneq j)) ∧
      (∀ i, (μEq i).totalDegree ≤ 2 * (ν₀ - polyHalfDegree (P.eqCon i))) ∧
      f = σ₀ + Finsupp.sum σIneq (fun j s ↦ s * P.ineqCon j) +
        Finsupp.sum μEq (fun i m ↦ m * P.eqCon i) := by
  classical
  rw [ParametricSemialgebraicPOP.jointQuadraticModule_def,
    AddSubmonoid.quadraticModuleClosure_def] at hf
  induction hf using AddSubmonoid.closure_induction with
  | mem p hp =>
    rcases hp with ⟨a, rfl⟩ | ⟨a, g, hg, rfl⟩
    · refine ⟨a.totalDegree, a ^ 2, 0, 0, isBoundedDegreeSOS_sq le_rfl,
        fun _ ↦ isBoundedDegreeSOS_zero _, fun _ ↦ by simp, by simp⟩
    · rcases hg with (⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · refine ⟨a.totalDegree + polyHalfDegree (P.ineqCon j), 0, Finsupp.single j (a ^ 2), 0,
          isBoundedDegreeSOS_zero _, fun j' ↦ ?_, fun _ ↦ by simp, ?_⟩
        · by_cases hj : j' = j
          · subst hj; rw [Finsupp.single_eq_same, Nat.add_sub_cancel]
            exact isBoundedDegreeSOS_sq le_rfl
          · rw [Finsupp.single_eq_of_ne hj]; exact isBoundedDegreeSOS_zero _
        · rw [Finsupp.sum_single_index (by simp)]; simp
      · refine ⟨a.totalDegree + polyHalfDegree (P.eqCon i), 0, 0, Finsupp.single i (a ^ 2),
          isBoundedDegreeSOS_zero _, fun _ ↦ isBoundedDegreeSOS_zero _, fun i' ↦ ?_, ?_⟩
        · by_cases hi : i' = i
          · subst hi; rw [Finsupp.single_eq_same, Nat.add_sub_cancel]
            exact (totalDegree_pow a 2).trans (by omega)
          · rw [Finsupp.single_eq_of_ne hi]; simp
        · rw [Finsupp.sum_single_index (by simp)]; simp
      · refine ⟨a.totalDegree + polyHalfDegree (P.eqCon i), 0, 0, Finsupp.single i (-(a ^ 2)),
          isBoundedDegreeSOS_zero _, fun _ ↦ isBoundedDegreeSOS_zero _, fun i' ↦ ?_, ?_⟩
        · by_cases hi : i' = i
          · subst hi; rw [Finsupp.single_eq_same, Nat.add_sub_cancel]
            have hneg : (-(a ^ 2)).totalDegree ≤ (a ^ 2).totalDegree := by
              rw [show -(a ^ 2) = (-1 : ℝ) • (a ^ 2) by simp]
              exact totalDegree_smul_le (-1 : ℝ) (a ^ 2)
            exact hneg.trans ((totalDegree_pow a 2).trans (by omega))
          · rw [Finsupp.single_eq_of_ne hi]; simp
        · rw [Finsupp.sum_single_index (by simp)]; simp [mul_neg]
  | zero =>
    exact ⟨0, 0, 0, 0, isBoundedDegreeSOS_zero 0, fun _ ↦ isBoundedDegreeSOS_zero _,
      fun _ ↦ by simp, by simp⟩
  | add p₁ p₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨ν₁, σ₀₁, σIneq₁, μEq₁, hσ₀₁, hσIneq₁, hμEq₁, hp₁⟩
    rcases ih₂ with ⟨ν₂, σ₀₂, σIneq₂, μEq₂, hσ₀₂, hσIneq₂, hμEq₂, hp₂⟩
    refine ⟨max ν₁ ν₂, σ₀₁ + σ₀₂, σIneq₁ + σIneq₂, μEq₁ + μEq₂,
      (hσ₀₁.mono (le_max_left _ _)).add (hσ₀₂.mono (le_max_right _ _)),
      fun j ↦ ?_, fun i ↦ ?_, ?_⟩
    · rw [add_apply]
      exact ((hσIneq₁ j).mono (Nat.sub_le_sub_right (le_max_left _ _) _)).add
        ((hσIneq₂ j).mono (Nat.sub_le_sub_right (le_max_right _ _) _))
    · rw [add_apply]
      exact (totalDegree_add _ _).trans (max_le
        ((hμEq₁ i).trans (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right (le_max_left _ _) _)))
        ((hμEq₂ i).trans (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right (le_max_right _ _) _))))
    · rw [hp₁, hp₂, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring),
        Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
      ring

/-- If `P.obj - liftParamPoly q ∈ P.jointQuadraticModule`, then `q` is a bounded-degree SOS
lower-bound certificate for all sufficiently large degrees `ν ≥ ν₀`. -/
private lemma exists_isBoundedDegreeSOSLowerBound_of_mem_jointQuadraticModule
    {P : ParametricSemialgebraicPOP σ τ ιEq ιIneq} {q : MvPolynomial τ ℝ}
    (hmem : P.obj - liftParamPoly q ∈ P.jointQuadraticModule) :
    ∃ ν₀ : ℕ, ∀ ν ≥ ν₀, P.IsBoundedDegreeSOSLowerBound ν q := by
  obtain ⟨ν₁, σ₀, σIneq, μEq, hσ₀, hσIneq, hμEq, hdecomp⟩ :=
    exists_boundedDegree_decomp_of_mem_jointQuadraticModule hmem
  let ν₀ : ℕ := max ν₁ (polyHalfDegree q)
  have hbase : P.IsBoundedDegreeSOSLowerBound ν₀ q :=
    ParametricSemialgebraicPOP.isBoundedDegreeSOSLowerBound_iff.mpr
      ⟨(totalDegree_le_two_mul_polyHalfDegree q).trans
          (Nat.mul_le_mul_left 2 (le_max_right _ _)),
        σ₀, σIneq, μEq, hσ₀.mono (le_max_left _ _),
        fun j ↦ (hσIneq j).mono (Nat.sub_le_sub_right (le_max_left _ _) _),
        fun i ↦ (hμEq i).trans (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right (le_max_left _ _) _)),
        hdecomp⟩
  exact ⟨ν₀, fun ν hν ↦ ParametricSemialgebraicPOP.isBoundedDegreeSOSLowerBound_mono hν hbase⟩

/-! ### Moment-weighted SOS maximization value -/

/-- The order-`ν` moment-weighted SOS maximization value
`sup { (∫ θ, eval θ q ∂μ : EReal) | P.IsBoundedDegreeSOSLowerBound ν q }` in `EReal`. -/
noncomputable def ParametricSemialgebraicPOP.sosLowerBoundSup
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) (μ : Measure (τ → ℝ)) (ν : ℕ) : EReal :=
  sSup ((fun q : MvPolynomial τ ℝ ↦ ((∫ θ, eval θ q ∂μ : ℝ) : EReal)) ''
    {q | P.IsBoundedDegreeSOSLowerBound ν q})

/-- Explicit definitional formula for `ParametricSemialgebraicPOP.sosLowerBoundSup`. -/
theorem ParametricSemialgebraicPOP.sosLowerBoundSup_def
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) (μ : Measure (τ → ℝ)) (ν : ℕ) :
    P.sosLowerBoundSup μ ν =
      sSup ((fun q : MvPolynomial τ ℝ ↦ ((∫ θ, eval θ q ∂μ : ℝ) : EReal)) ''
        {q | P.IsBoundedDegreeSOSLowerBound ν q}) := by rfl

/-- Every order-`ν` SOS lower-bound polynomial `q` bounds `P.sosLowerBoundSup μ ν` from below. -/
theorem ParametricSemialgebraicPOP.le_sosLowerBoundSup_of_feasible
    {P : ParametricSemialgebraicPOP σ τ ιEq ιIneq} {μ : Measure (τ → ℝ)} {ν : ℕ}
    {q : MvPolynomial τ ℝ} (hq : P.IsBoundedDegreeSOSLowerBound ν q) :
    ((∫ θ, eval θ q ∂μ : ℝ) : EReal) ≤ P.sosLowerBoundSup μ ν := by
  rw [sosLowerBoundSup_def]
  exact le_sSup ⟨q, hq, rfl⟩

/-- **Degree Monotonicity of `sosLowerBoundSup`**:
`P.sosLowerBoundSup μ ν₁ ≤ P.sosLowerBoundSup μ ν₂` for all `ν₁ ≤ ν₂`. -/
theorem ParametricSemialgebraicPOP.sosLowerBoundSup_mono
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) (μ : Measure (τ → ℝ))
    {ν₁ ν₂ : ℕ} (hν : ν₁ ≤ ν₂) :
    P.sosLowerBoundSup μ ν₁ ≤ P.sosLowerBoundSup μ ν₂ := by
  rw [sosLowerBoundSup_def, sosLowerBoundSup_def]
  refine sSup_le_sSup ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, P.isBoundedDegreeSOSLowerBound_mono hν hq, rfl⟩

end ParametricBasic

/-! ### Asymptotic convergence of the parametric min-max SOS hierarchy -/

section MinimaxConvergence

/-- Any continuous real-valued function on `τ → ℝ` is `μ`-integrable when `μ` is a finite measure
supported on a compact set `s`. -/
private lemma integrable_of_continuous_on_compact_supp
    {τ : Type*} [Finite τ] {s : Set (τ → ℝ)} (hs_compact : IsCompact s)
    {μ : Measure (τ → ℝ)} [IsFiniteMeasure μ] (hμ_supp : μ sᶜ = 0)
    {f : (τ → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  cases nonempty_fintype τ
  have hae : ∀ᵐ θ ∂μ, θ ∈ s := by
    rw [ae_iff]
    exact hμ_supp
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp (by simpa using hμ_supp)
    rw [hμ0]
    exact integrable_zero_measure
  · obtain ⟨B, hB⟩ := (hs_compact.image hf.abs).bddAbove
    refine Integrable.of_bound hf.aestronglyMeasurable (max B 0) ?_
    filter_upwards [hae] with θ hθ
    rw [Real.norm_eq_abs]
    exact (hB ⟨θ, hθ, rfl⟩).trans (le_max_left B 0)

/-- Finite-supremum continuity helper on `τ → ℝ`. -/
private lemma continuous_finset_sup'
    {τ : Type*} (s : Finset ℕ) (hs : s.Nonempty)
    (f : ℕ → (τ → ℝ) → ℝ) (hf : ∀ l ∈ s, Continuous (f l)) :
    Continuous (fun θ : τ → ℝ ↦ s.sup' hs (fun l ↦ f l θ)) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd rfl (Finset.Nonempty.ne_empty hs)
  | cons a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_cons_self a ∅)
    · have heq : (fun θ : τ → ℝ ↦
          (Finset.cons a t ha).sup' hs (fun l ↦ f l θ)) =
          fun θ : τ → ℝ ↦ max (f a θ) (t.sup' ht (fun l ↦ f l θ)) := by
        ext θ
        exact Finset.sup'_cons (f := fun l ↦ f l θ) ht
      rw [heq]
      exact (hf a (Finset.mem_cons_self a t)).max
        (ih ht fun l hl ↦ hf l (Finset.mem_cons_of_mem hl))

/-- Uniform boundedness and finite attainment of `P.fiberInf` on `P.paramSet` under the
Archimedean condition on `P.jointQuadraticModule`. -/
private lemma exists_fiberInf_bound_and_minimizer
    {σ τ ιEq ιIneq : Type*} [Finite σ] [Finite τ]
    {P : ParametricSemialgebraicPOP σ τ ιEq ιIneq}
    (hΘ_ne : P.paramSet.Nonempty)
    (hfiber_ne : ∀ θ ∈ P.paramSet, (P.fiberPOP θ).popFeasibleSet.Nonempty)
    (harch : P.jointQuadraticModule.IsArchimedeanQuadraticModule) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ θ ∈ P.paramSet,
        P.fiberInf θ = ((P.fiberInf θ).toReal : EReal) ∧
        |(P.fiberInf θ).toReal| ≤ M ∧
        ∃ y ∈ (P.fiberPOP θ).popFeasibleSet,
          eval (Sum.elim y θ) P.obj = (P.fiberInf θ).toReal ∧
          ∀ y' ∈ (P.fiberPOP θ).popFeasibleSet,
            (P.fiberInf θ).toReal ≤ eval (Sum.elim y' θ) P.obj := by
  cases nonempty_fintype σ
  cases nonempty_fintype τ
  let K_joint := basicClosedSet (P.jointQuadraticModule : Set (MvPolynomial (σ ⊕ τ) ℝ))
  have hK_compact : IsCompact K_joint := harch.isCompact_basicClosedSet
  obtain ⟨θ₀, hθ₀⟩ := hΘ_ne
  obtain ⟨y₀, hy₀⟩ := hfiber_ne θ₀ hθ₀
  have hK_ne : K_joint.Nonempty := ⟨Sum.elim y₀ θ₀, P.sum_elim_mem_basicClosedSet_iff.mpr hy₀⟩
  have hcont : Continuous (fun z : σ ⊕ τ → ℝ ↦ eval z P.obj) := continuous_eval P.obj
  obtain ⟨u_hi, hu_hi⟩ := (hK_compact.image hcont).bddAbove
  obtain ⟨u_lo, hu_lo⟩ := (hK_compact.image hcont).bddBelow
  let M : ℝ := max |u_hi| |u_lo|
  refine ⟨M, by positivity, fun θ hθ ↦ ?_⟩
  let K_θ := (P.fiberPOP θ).popFeasibleSet
  have hKθ_closed : IsClosed K_θ := by
    have heq : K_θ = (fun y : σ → ℝ ↦ Sum.elim y θ) ⁻¹' K_joint := by
      ext y
      exact P.sum_elim_mem_basicClosedSet_iff.symm
    rw [heq]
    exact (isClosed_basicClosedSet _).preimage
      (continuous_pi fun z : σ ⊕ τ ↦ match z with
        | Sum.inl s => continuous_apply s
        | Sum.inr _ => continuous_const)
  have hKθ_sub : K_θ ⊆ (fun z : σ ⊕ τ → ℝ ↦ z ∘ Sum.inl) '' K_joint := fun y hy ↦
    ⟨Sum.elim y θ, P.sum_elim_mem_basicClosedSet_iff.mpr hy, rfl⟩
  have hKθ_compact : IsCompact K_θ :=
    (IsCompact.image (Y := σ → ℝ) hK_compact
      (continuous_pi fun s : σ ↦ continuous_apply (Sum.inl s))).of_isClosed_subset
      hKθ_closed hKθ_sub
  have hobj_cont : Continuous (fun y : σ → ℝ ↦ eval y (P.fiberPOP θ).obj) :=
    continuous_eval _
  obtain ⟨y_min, hy_min, hmin_le⟩ :=
    hKθ_compact.exists_isMinOn (hfiber_ne θ hθ) hobj_cont.continuousOn
  have hinf_eq : P.fiberInf θ = (eval y_min (P.fiberPOP θ).obj : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [ParametricSemialgebraicPOP.fiberInf_def]
      exact (P.fiberPOP θ).popInf_le_of_mem hy_min
    · rw [ParametricSemialgebraicPOP.fiberInf_def, SemialgebraicPOP.le_popInf_iff]
      intro y hy
      exact EReal.coe_le_coe_iff.mpr (hmin_le hy)
  have htoReal : (P.fiberInf θ).toReal = eval y_min (P.fiberPOP θ).obj := by
    rw [hinf_eq, EReal.toReal_coe]
  have hz_mem : Sum.elim y_min θ ∈ K_joint := P.sum_elim_mem_basicClosedSet_iff.mpr hy_min
  have hle_hi : eval (Sum.elim y_min θ) P.obj ≤ u_hi := hu_hi ⟨_, hz_mem, rfl⟩
  have hge_lo : u_lo ≤ eval (Sum.elim y_min θ) P.obj := hu_lo ⟨_, hz_mem, rfl⟩
  have habs : |(P.fiberInf θ).toReal| ≤ M := by
    rw [htoReal, ParametricSemialgebraicPOP.fiberPOP_obj, eval_specializePoly]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [neg_abs_le u_lo, show |u_lo| ≤ M from le_max_right _ _]
    · linarith [le_abs_self u_hi, show |u_hi| ≤ M from le_max_left _ _]
  refine ⟨by rw [htoReal]; exact hinf_eq, habs, y_min, hy_min, ?_, fun y' hy' ↦ ?_⟩
  · rw [htoReal, ParametricSemialgebraicPOP.fiberPOP_obj, eval_specializePoly]
  · have hle := hmin_le hy'
    rw [htoReal]
    simpa [ParametricSemialgebraicPOP.fiberPOP_obj, eval_specializePoly] using hle

/-- Lower semicontinuity of `θ ↦ (P.fiberInf θ).toReal` on `P.paramSet` under the Archimedean
condition. -/
private lemma lowerSemicontinuousOn_fiberInf_toReal
    {σ τ ιEq ιIneq : Type*} [Finite σ] [Finite τ]
    {P : ParametricSemialgebraicPOP σ τ ιEq ιIneq}
    (hΘ_ne : P.paramSet.Nonempty)
    (hfiber_ne : ∀ θ ∈ P.paramSet, (P.fiberPOP θ).popFeasibleSet.Nonempty)
    (harch : P.jointQuadraticModule.IsArchimedeanQuadraticModule) :
    LowerSemicontinuousOn (fun θ : τ → ℝ ↦ (P.fiberInf θ).toReal) P.paramSet := by
  cases nonempty_fintype σ
  cases nonempty_fintype τ
  obtain ⟨_, _, hbound⟩ := exists_fiberInf_bound_and_minimizer hΘ_ne hfiber_ne harch
  let K_joint := basicClosedSet (P.jointQuadraticModule : Set (MvPolynomial (σ ⊕ τ) ℝ))
  have hK_compact : IsCompact K_joint := harch.isCompact_basicClosedSet
  intro θ hθ c hc
  by_contra hnot
  rw [nhdsWithin, Filter.eventually_inf_principal] at hnot
  have hball : ∀ n : ℕ, ∃ θ' ∈ P.paramSet,
      dist θ' θ < 1 / ((n : ℝ) + 1) ∧ (P.fiberInf θ').toReal ≤ c := by
    intro n; by_contra hno; push Not at hno; apply hnot
    filter_upwards [Metric.ball_mem_nhds θ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))] with
      η hη hηΘ
    exact hno η hηΘ (Metric.mem_ball.mp hη)
  choose θ_seq hθ_mem hdist hV_le using hball
  have hθ_tendsto : Tendsto θ_seq atTop (𝓝 θ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hy_ex : ∀ n : ℕ, ∃ y ∈ (P.fiberPOP (θ_seq n)).popFeasibleSet,
      eval (Sum.elim y (θ_seq n)) P.obj = (P.fiberInf (θ_seq n)).toReal := fun n ↦
    ⟨(hbound (θ_seq n) (hθ_mem n)).2.2.choose,
      (hbound (θ_seq n) (hθ_mem n)).2.2.choose_spec.1,
      (hbound (θ_seq n) (hθ_mem n)).2.2.choose_spec.2.1⟩
  choose y_seq hy_feas hy_val using hy_ex
  let z_seq : ℕ → (σ ⊕ τ → ℝ) := fun n ↦ Sum.elim (y_seq n) (θ_seq n)
  have hz_mem : ∀ n, z_seq n ∈ K_joint := fun n ↦
    P.sum_elim_mem_basicClosedSet_iff.mpr (hy_feas n)
  obtain ⟨z_bar, hz_bar, φ, hφ_mono, hz_tendsto⟩ := hK_compact.tendsto_subseq hz_mem
  have hθ_bar : z_bar ∘ Sum.inr = θ := by
    have h1 : Tendsto (fun k ↦ z_seq (φ k) ∘ Sum.inr) atTop (𝓝 (z_bar ∘ Sum.inr)) :=
      (continuous_pi fun t ↦ continuous_apply (Sum.inr t)).continuousAt.tendsto.comp hz_tendsto
    exact tendsto_nhds_unique h1 (hθ_tendsto.comp hφ_mono.tendsto_atTop)
  have hz_eq : z_bar = Sum.elim (z_bar ∘ Sum.inl) θ := by
    ext w; cases w with
    | inl s => rfl
    | inr t => exact congrFun hθ_bar t
  have hy_bar_feas : z_bar ∘ Sum.inl ∈ (P.fiberPOP θ).popFeasibleSet := by
    rw [← P.sum_elim_mem_basicClosedSet_iff, ← hz_eq]; exact hz_bar
  have heval_tendsto : Tendsto (fun k ↦ eval (z_seq (φ k)) P.obj) atTop (𝓝 (eval z_bar P.obj)) :=
    (continuous_eval P.obj).continuousAt.tendsto.comp hz_tendsto
  have heval_le_c : eval z_bar P.obj ≤ c :=
    le_of_tendsto_of_tendsto' heval_tendsto tendsto_const_nhds fun k ↦ by
      rw [hy_val (φ k)]; exact hV_le (φ k)
  have hV_le_eval : (P.fiberInf θ).toReal ≤ eval z_bar P.obj := by
    rw [hz_eq]; exact (hbound θ hθ).2.2.choose_spec.2.2 _ hy_bar_feas
  linarith

/-- Measurability and `μ`-integrability of `θ ↦ (P.fiberInf θ).toReal` when `P.paramSet` is
compact, `P.jointQuadraticModule` is Archimedean, `K_joint` projects into `P.paramSet`, and `μ`
is a probability measure. -/
private lemma measurable_and_integrable_fiberInf_toReal
    {σ τ ιEq ιIneq : Type*} [Finite σ] [Finite τ]
    {P : ParametricSemialgebraicPOP σ τ ιEq ιIneq}
    (hΘ_compact : IsCompact P.paramSet) (hΘ_ne : P.paramSet.Nonempty)
    (hfiber_ne : ∀ θ ∈ P.paramSet, (P.fiberPOP θ).popFeasibleSet.Nonempty)
    (harch : P.jointQuadraticModule.IsArchimedeanQuadraticModule)
    (hjoint_proj : ∀ y : σ → ℝ, ∀ θ : τ → ℝ,
      Sum.elim y θ ∈ basicClosedSet (P.jointQuadraticModule : Set (MvPolynomial (σ ⊕ τ) ℝ)) →
        θ ∈ P.paramSet)
    (μ : Measure (τ → ℝ)) [IsProbabilityMeasure μ] :
    Measurable (fun θ : τ → ℝ ↦ (P.fiberInf θ).toReal) ∧
      Integrable (fun θ : τ → ℝ ↦ (P.fiberInf θ).toReal) μ := by
  let V : (τ → ℝ) → ℝ := fun θ ↦ (P.fiberInf θ).toReal
  obtain ⟨M, hM_nonneg, hbound⟩ := exists_fiberInf_bound_and_minimizer hΘ_ne hfiber_ne harch
  have hlsc : LowerSemicontinuousOn V P.paramSet :=
    lowerSemicontinuousOn_fiberInf_toReal hΘ_ne hfiber_ne harch
  have hV_off : ∀ θ ∉ P.paramSet, V θ = 0 := by
    intro θ hθ
    have hemp : (P.fiberPOP θ).popFeasibleSet = ∅ := by
      ext y; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hy ↦ hθ (hjoint_proj y θ (P.sum_elim_mem_basicClosedSet_iff.mpr hy))
    simp [V, ParametricSemialgebraicPOP.fiberInf_def, SemialgebraicPOP.popInf_def, hemp]
  have hV_meas : Measurable V := by
    refine measurable_of_Ioi fun c ↦ ?_
    change MeasurableSet {θ : τ → ℝ | c < V θ}
    have hsplit : {θ : τ → ℝ | c < V θ} =
        ({θ ∈ P.paramSet | c < V θ}) ∪ (P.paramSetᶜ ∩ {θ : τ → ℝ | c < 0}) := by
      ext θ; by_cases hθ : θ ∈ P.paramSet <;> simp [hθ, hV_off]
    rw [hsplit]
    let Idx := {θ : τ → ℝ // θ ∈ P.paramSet ∧ c < V θ}
    have hopen_pt (p : Idx) : ∃ W : Set (τ → ℝ), IsOpen W ∧ p.val ∈ W ∧
        ∀ η ∈ W, η ∈ P.paramSet → c < V η := by
      have hnhds := hlsc p.val p.property.1 c p.property.2
      rw [nhdsWithin, Filter.eventually_inf_principal, eventually_nhds_iff] at hnhds
      obtain ⟨W, hW_sub, hW_open, hp_W⟩ := hnhds
      exact ⟨W, hW_open, hp_W, fun η hηW hηΘ ↦ hW_sub η hηW hηΘ⟩
    let U : Set (τ → ℝ) := ⋃ p : Idx, (hopen_pt p).choose
    have hU_open : IsOpen U := isOpen_iUnion fun p ↦ (hopen_pt p).choose_spec.1
    have h1 : MeasurableSet {θ ∈ P.paramSet | c < V θ} := by
      have heq : {θ ∈ P.paramSet | c < V θ} = P.paramSet ∩ U := by
        ext θ; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, U, Set.mem_iUnion]
        refine ⟨fun ⟨hθ, hc⟩ ↦ ⟨hθ, ⟨⟨θ, hθ, hc⟩, (hopen_pt ⟨θ, hθ, hc⟩).choose_spec.2.1⟩⟩,
          fun ⟨hθ, ⟨p, hpW⟩⟩ ↦ ⟨hθ, (hopen_pt p).choose_spec.2.2 θ hpW hθ⟩⟩
      rw [heq]; exact hΘ_compact.isClosed.measurableSet.inter hU_open.measurableSet
    have h2 : MeasurableSet (P.paramSetᶜ ∩ {θ : τ → ℝ | c < 0}) := by
      by_cases hc0 : c < 0
      · rw [Set.eq_univ_of_forall (s := {θ : τ → ℝ | c < 0}) fun _ ↦ hc0, Set.inter_univ]
        exact hΘ_compact.isClosed.measurableSet.compl
      · rw [Set.eq_empty_of_forall_notMem (s := {θ : τ → ℝ | c < 0}) fun _ ↦ hc0, Set.inter_empty]
        exact MeasurableSet.empty
    exact h1.union h2
  have hV_int : Integrable V μ := by
    refine Integrable.of_bound hV_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hθ : θ ∈ P.paramSet
    · exact (hbound θ hθ).2.1
    · rw [hV_off θ hθ, abs_zero]; exact hM_nonneg
  exact ⟨hV_meas, hV_int⟩

/-- Infimal-convolution Lipschitz approximation
`f_k(θ) = inf_{η ∈ P.paramSet} (V(η) + k * dist θ η)` from below of `V(θ) = (P.fiberInf θ).toReal`
on compact `P.paramSet`. -/
private noncomputable def lipschitzLowerApprox
    {σ τ ιEq ιIneq : Type*} [Fintype τ]
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq) (k : ℕ) (θ : τ → ℝ) : ℝ :=
  sInf ((fun η : τ → ℝ ↦ (P.fiberInf η).toReal + (k : ℝ) * dist θ η) '' P.paramSet)

/-- Properties of `lipschitzLowerApprox`: continuity, `f_k ≤ V` on `P.paramSet`, and
`L¹(μ)` convergence `∫ θ, (V θ - f_k θ) ∂μ → 0`. -/
private lemma lipschitzLowerApprox_properties
    {σ τ ιEq ιIneq : Type*} [Finite σ] [Fintype τ]
    {P : ParametricSemialgebraicPOP σ τ ιEq ιIneq}
    (hΘ_compact : IsCompact P.paramSet) (hΘ_ne : P.paramSet.Nonempty)
    (hfiber_ne : ∀ θ ∈ P.paramSet, (P.fiberPOP θ).popFeasibleSet.Nonempty)
    (harch : P.jointQuadraticModule.IsArchimedeanQuadraticModule)
    (hjoint_proj : ∀ y : σ → ℝ, ∀ θ : τ → ℝ,
      Sum.elim y θ ∈ basicClosedSet (P.jointQuadraticModule : Set (MvPolynomial (σ ⊕ τ) ℝ)) →
        θ ∈ P.paramSet)
    (μ : Measure (τ → ℝ)) [IsProbabilityMeasure μ] (hμ_supp : μ P.paramSetᶜ = 0) :
    (∀ k : ℕ, Continuous (lipschitzLowerApprox P k)) ∧
      (∀ k : ℕ, ∀ θ ∈ P.paramSet, lipschitzLowerApprox P k θ ≤ (P.fiberInf θ).toReal) ∧
      Tendsto (fun k : ℕ ↦
        ∫ θ, ((P.fiberInf θ).toReal - lipschitzLowerApprox P k θ) ∂μ) atTop (𝓝 0) := by
  let V : (τ → ℝ) → ℝ := fun θ ↦ (P.fiberInf θ).toReal
  obtain ⟨M, _, hbound⟩ := exists_fiberInf_bound_and_minimizer hΘ_ne hfiber_ne harch
  have hlsc : LowerSemicontinuousOn V P.paramSet :=
    lowerSemicontinuousOn_fiberInf_toReal hΘ_ne hfiber_ne harch
  obtain ⟨hV_meas, hV_int⟩ :=
    measurable_and_integrable_fiberInf_toReal hΘ_compact hΘ_ne hfiber_ne harch hjoint_proj μ
  have hbdd (k : ℕ) (θ : τ → ℝ) :
      BddBelow ((fun η : τ → ℝ ↦ V η + (k : ℝ) * dist θ η) '' P.paramSet) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    have h1 : -M ≤ V η := (abs_le.mp (hbound η hη).2.1).1
    have h2 : 0 ≤ (k : ℝ) * dist θ η := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
    linarith
  have hle_V (k : ℕ) (θ : τ → ℝ) (hθ : θ ∈ P.paramSet) : lipschitzLowerApprox P k θ ≤ V θ := by
    have h := csInf_le (hbdd k θ) ⟨θ, hθ, rfl⟩
    simpa [lipschitzLowerApprox, V] using h
  have hcont (k : ℕ) : Continuous (lipschitzLowerApprox P k) := by
    refine Metric.continuous_iff.mpr fun θ₁ ε hε ↦ ?_
    refine ⟨ε / ((k : ℝ) + 1), by positivity, fun θ₂ hdist ↦ ?_⟩
    have hstep (a b : τ → ℝ) :
        lipschitzLowerApprox P k a ≤ lipschitzLowerApprox P k b + (k : ℝ) * dist a b := by
      rw [← sub_le_iff_le_add]
      refine le_csInf (hΘ_ne.image _) ?_
      rintro _ ⟨η, hη, rfl⟩
      have h1 : lipschitzLowerApprox P k a ≤ V η + (k : ℝ) * dist a η :=
        csInf_le (hbdd k a) ⟨η, hη, rfl⟩
      have h2 : dist a η ≤ dist a b + dist b η := dist_triangle a b η
      have h3 : (k : ℝ) * dist a η ≤ (k : ℝ) * (dist a b + dist b η) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
      linarith
    have hs1 := hstep θ₁ θ₂
    rw [dist_comm θ₁ θ₂] at hs1
    have hdiff : |lipschitzLowerApprox P k θ₂ - lipschitzLowerApprox P k θ₁| ≤
        (k : ℝ) * dist θ₂ θ₁ :=
      abs_le.mpr ⟨by linarith, by linarith [hstep θ₂ θ₁]⟩
    rw [Real.dist_eq]
    have hk_lt : (k : ℝ) * dist θ₂ θ₁ < ε := by
      have hk1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      calc (k : ℝ) * dist θ₂ θ₁ ≤ ((k : ℝ) + 1) * dist θ₂ θ₁ :=
            mul_le_mul_of_nonneg_right hk1 dist_nonneg
        _ < ((k : ℝ) + 1) * (ε / ((k : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact lt_of_le_of_lt hdiff hk_lt
  have hmono_k (θ : τ → ℝ) : Monotone (fun k : ℕ ↦ lipschitzLowerApprox P k θ) := by
    intro k₁ k₂ hk
    refine le_csInf (hΘ_ne.image _) ?_
    rintro _ ⟨η, hη, rfl⟩
    have h1 : lipschitzLowerApprox P k₁ θ ≤ V η + (k₁ : ℝ) * dist θ η :=
      csInf_le (hbdd k₁ θ) ⟨η, hη, rfl⟩
    have h2 : (k₁ : ℝ) * dist θ η ≤ (k₂ : ℝ) * dist θ η :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) dist_nonneg
    linarith
  have htendsto_pt (θ : τ → ℝ) (hθ : θ ∈ P.paramSet) :
      Tendsto (fun k : ℕ ↦ lipschitzLowerApprox P k θ) atTop (𝓝 (V θ)) := by
    have hbdd_above : BddAbove (Set.range fun k : ℕ ↦ lipschitzLowerApprox P k θ) :=
      ⟨V θ, by rintro _ ⟨k, rfl⟩; exact hle_V k θ hθ⟩
    have hsup_le : (⨆ k : ℕ, lipschitzLowerApprox P k θ) ≤ V θ :=
      ciSup_le fun k ↦ hle_V k θ hθ
    have hsup_eq : (⨆ k : ℕ, lipschitzLowerApprox P k θ) = V θ := by
      refine le_antisymm hsup_le ?_
      by_contra hlt
      push Not at hlt
      obtain ⟨c, hsup_lt, hc_lt⟩ := exists_between hlt
      have hnhds := hlsc θ hθ c hc_lt
      rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hnhds
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := hnhds
      let K : ℕ := ⌈(c + M) / δ⌉₊ + 1
      have hK_ge : c + M ≤ (K : ℝ) * δ := by
        have hceil := Nat.le_ceil ((c + M) / δ)
        rw [div_le_iff₀ hδ_pos] at hceil
        have hk1 : (⌈(c + M) / δ⌉₊ : ℝ) ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
        nlinarith
      have hc_le_fK : c ≤ lipschitzLowerApprox P K θ := by
        refine le_csInf (hΘ_ne.image _) ?_
        rintro _ ⟨η, hη, rfl⟩
        by_cases hd : dist η θ < δ
        · have hVη : c < V η := hδ_ball ⟨Metric.mem_ball.mpr hd, hη⟩
          have hnonneg : 0 ≤ (K : ℝ) * dist θ η := mul_nonneg (Nat.cast_nonneg K) dist_nonneg
          linarith
        · push Not at hd
          rw [dist_comm] at hd
          have h1 : -M ≤ V η := (abs_le.mp (hbound η hη).2.1).1
          have h2 : (K : ℝ) * δ ≤ (K : ℝ) * dist θ η :=
            mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg K)
          linarith
      have hfK_le_sup : lipschitzLowerApprox P K θ ≤ ⨆ k : ℕ, lipschitzLowerApprox P k θ :=
        le_ciSup hbdd_above K
      linarith
    rw [← hsup_eq]
    exact tendsto_atTop_ciSup (hmono_k θ) hbdd_above
  refine ⟨hcont, hle_V, ?_⟩
  let g : ℕ → (τ → ℝ) → ℝ := fun k θ ↦ V θ - lipschitzLowerApprox P k θ
  have hg0_int : Integrable (g 0) μ :=
    hV_int.sub (integrable_of_continuous_on_compact_supp hΘ_compact hμ_supp (hcont 0))
  have hae_Θ : ∀ᵐ θ ∂μ, θ ∈ P.paramSet := by
    rw [ae_iff]
    exact hμ_supp
  have hdct : Tendsto (fun k : ℕ ↦ ∫ θ, g k θ ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun θ ↦ ‖g 0 θ‖)
      (fun k ↦ (hV_meas.sub (hcont k).measurable).aestronglyMeasurable)
      hg0_int.norm (fun k ↦ ?_) ?_
    · filter_upwards [hae_Θ] with θ hθ
      have hnonneg : 0 ≤ g k θ := sub_nonneg.mpr (hle_V k θ hθ)
      have hle_g0 : g k θ ≤ g 0 θ := sub_le_sub_left (hmono_k θ (Nat.zero_le k)) (V θ)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg,
        abs_of_nonneg (hnonneg.trans hle_g0)]
      exact hle_g0
    · filter_upwards [hae_Θ] with θ hθ
      simpa [g] using (tendsto_const_nhds (x := V θ)).sub (htendsto_pt θ hθ)
  simpa [g] using hdct

/-- **Convergence of Moment-Weighted SOS Suprema**: under Putinar's Archimedean condition on
`P.jointQuadraticModule`, compact nonempty `P.paramSet`, nonempty fibers, and a probability
measure `μ` supported on `P.paramSet`, `P.sosLowerBoundSup μ ν` converges to
`∫ θ, (P.fiberInf θ).toReal ∂μ` as `ν → ∞`. -/
theorem ParametricSemialgebraicPOP.tendsto_sosLowerBoundSup_integral
    {σ τ ιEq ιIneq : Type*} [Finite σ] [Finite τ]
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq)
    (hΘ_compact : IsCompact P.paramSet) (hΘ_ne : P.paramSet.Nonempty)
    (hfiber_ne : ∀ θ ∈ P.paramSet, (P.fiberPOP θ).popFeasibleSet.Nonempty)
    (harch : P.jointQuadraticModule.IsArchimedeanQuadraticModule)
    (hjoint_proj : ∀ y : σ → ℝ, ∀ θ : τ → ℝ,
      Sum.elim y θ ∈ basicClosedSet (P.jointQuadraticModule : Set (MvPolynomial (σ ⊕ τ) ℝ)) →
        θ ∈ P.paramSet)
    (μ : Measure (τ → ℝ)) [IsProbabilityMeasure μ] (hμ_supp : μ P.paramSetᶜ = 0) :
    Tendsto (fun ν : ℕ ↦ P.sosLowerBoundSup μ ν) atTop
      (𝓝 ((∫ θ, (P.fiberInf θ).toReal ∂μ : ℝ) : EReal)) := by
  cases nonempty_fintype σ
  cases nonempty_fintype τ
  let V : (τ → ℝ) → ℝ := fun θ ↦ (P.fiberInf θ).toReal
  let I_V : ℝ := ∫ θ, V θ ∂μ
  obtain ⟨_, _, hbound⟩ := exists_fiberInf_bound_and_minimizer hΘ_ne hfiber_ne harch
  obtain ⟨_, hV_int⟩ :=
    measurable_and_integrable_fiberInf_toReal hΘ_compact hΘ_ne hfiber_ne harch hjoint_proj μ
  obtain ⟨hf_cont, hf_le, hf_int_tendsto⟩ :=
    lipschitzLowerApprox_properties hΘ_compact hΘ_ne hfiber_ne harch hjoint_proj μ hμ_supp
  have hae_Θ : ∀ᵐ θ ∂μ, θ ∈ P.paramSet := by
    rw [ae_iff]
    exact hμ_supp
  have hsup_le_IV : ∀ ν : ℕ, P.sosLowerBoundSup μ ν ≤ (I_V : EReal) := by
    intro ν
    rw [sosLowerBoundSup_def, sSup_le_iff]
    rintro _ ⟨q, hq, rfl⟩
    rw [EReal.coe_le_coe_iff]
    refine integral_mono_ae
      (integrable_of_continuous_on_compact_supp hΘ_compact hμ_supp (continuous_eval q)) hV_int ?_
    filter_upwards [hae_Θ] with θ hθ
    have h1 := (P.eval_le_fiberInf_of_isBoundedDegreeSOSLowerBound hq θ).1
      _ (hbound θ hθ).2.2.choose_spec.1
    rw [fiberPOP_obj, eval_specializePoly] at h1
    exact h1.trans (le_of_eq (hbound θ hθ).2.2.choose_spec.2.1)
  let polyAlg : MvPolynomial τ ℝ →ₐ[ℝ] C(τ → ℝ, ℝ) :=
    MvPolynomial.aeval (fun t : τ ↦ ⟨fun θ : τ → ℝ ↦ θ t, continuous_apply t⟩)
  have hpoly_sep : polyAlg.range.SeparatesPoints := by
    intro θ₁ θ₂ hne
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
    refine ⟨⇑(polyAlg (X t)), ⟨polyAlg (X t), AlgHom.mem_range_self polyAlg (X t), rfl⟩, ?_⟩
    simpa [polyAlg] using ht
  have hex_near : ∀ ε > 0, ∃ ν₀ : ℕ, ((I_V - ε : ℝ) : EReal) ≤ P.sosLowerBoundSup μ ν₀ := by
    intro ε hε
    rw [Metric.tendsto_atTop] at hf_int_tendsto
    obtain ⟨k, hk⟩ := hf_int_tendsto (ε / 3) (by positivity)
    have hk_int : ∫ θ, (V θ - lipschitzLowerApprox P k θ) ∂μ < ε / 3 := by
      have h1 := hk k le_rfl
      rw [Real.dist_eq, sub_zero] at h1
      exact lt_of_le_of_lt (le_abs_self _) h1
    let target : C(τ → ℝ, ℝ) :=
      ⟨fun θ ↦ lipschitzLowerApprox P k θ - ε / 3, (hf_cont k).sub continuous_const⟩
    obtain ⟨g, ⟨q, hq_eq⟩, hq_near⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        hpoly_sep target hΘ_compact (by positivity : (0 : ℝ) < ε / 6)
    have heval_alg (θ : τ → ℝ) (p : MvPolynomial τ ℝ) : polyAlg p θ = eval θ p := by
      induction p using MvPolynomial.induction_on with
      | C r => simp [polyAlg]
      | add p₁ p₂ ih₁ ih₂ => simp [polyAlg, ih₁, ih₂]
      | mul_X p t ihp => simp [polyAlg, ihp]
    have hq_eval : ∀ θ : τ → ℝ, g θ = eval θ q := by
      intro θ
      rw [← hq_eq]
      exact heval_alg θ q
    have hq_lt_V : ∀ θ ∈ P.paramSet, eval θ q ≤ V θ - ε / 6 := by
      intro θ hθ
      have hd := hq_near θ hθ
      rw [hq_eval, Real.norm_eq_abs, abs_lt] at hd
      dsimp [target] at hd
      have hfV := hf_le k θ hθ
      linarith
    have hpos_joint : ∀ z ∈ basicClosedSet (P.jointQuadraticModule : Set (MvPolynomial (σ ⊕ τ) ℝ)),
        0 < eval z (P.obj - liftParamPoly q) := by
      intro z hz
      let y : σ → ℝ := z ∘ Sum.inl
      let θ : τ → ℝ := z ∘ Sum.inr
      have hz_eq : z = Sum.elim y θ := by
        ext w
        cases w <;> rfl
      rw [hz_eq] at hz ⊢
      have hθ : θ ∈ P.paramSet := hjoint_proj y θ hz
      have hy : y ∈ (P.fiberPOP θ).popFeasibleSet :=
        P.sum_elim_mem_basicClosedSet_iff.mp hz
      have hV_le_obj : V θ ≤ eval (Sum.elim y θ) P.obj :=
        (hbound θ hθ).2.2.choose_spec.2.2 y hy
      have hq_ub := hq_lt_V θ hθ
      rw [map_sub, eval_liftParamPoly]
      linarith
    have hmem_qm : P.obj - liftParamPoly q ∈ P.jointQuadraticModule :=
      MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule harch hpos_joint
    obtain ⟨ν₀, hν₀⟩ := exists_isBoundedDegreeSOSLowerBound_of_mem_jointQuadraticModule hmem_qm
    have hq_int : Integrable (fun θ : τ → ℝ ↦ eval θ q) μ :=
      integrable_of_continuous_on_compact_supp hΘ_compact hμ_supp (continuous_eval q)
    have hfk_int : Integrable (lipschitzLowerApprox P k) μ :=
      integrable_of_continuous_on_compact_supp hΘ_compact hμ_supp (hf_cont k)
    have hdiff_le : ∫ θ, (V θ - eval θ q) ∂μ ≤
        ∫ θ, ((V θ - lipschitzLowerApprox P k θ) + ε / 2) ∂μ := by
      refine integral_mono_ae (hV_int.sub hq_int)
        ((hV_int.sub hfk_int).add (integrable_const _)) ?_
      filter_upwards [hae_Θ] with θ hθ
      have hd := hq_near θ hθ
      rw [hq_eval, Real.norm_eq_abs, abs_lt] at hd
      dsimp [target] at hd
      linarith
    have hadd_int : ∫ θ, ((V θ - lipschitzLowerApprox P k θ) + ε / 2) ∂μ =
        (∫ θ, (V θ - lipschitzLowerApprox P k θ) ∂μ) + ε / 2 := by
      have h := integral_add (hV_int.sub hfk_int) (integrable_const (ε / 2))
      simpa [integral_const, probReal_univ] using h
    have hsub_int : ∫ θ, (V θ - eval θ q) ∂μ = I_V - ∫ θ, eval θ q ∂μ :=
      integral_sub hV_int hq_int
    have hIV_le : I_V - ε ≤ ∫ θ, eval θ q ∂μ := by linarith
    refine ⟨ν₀, ?_⟩
    exact (EReal.coe_le_coe_iff.mpr hIV_le).trans
      (P.le_sosLowerBoundSup_of_feasible (hν₀ ν₀ le_rfl))
  have hmono : Monotone (P.sosLowerBoundSup μ) := fun _ _ hν ↦ P.sosLowerBoundSup_mono μ hν
  have hsup_eq : (⨆ ν : ℕ, P.sosLowerBoundSup μ ν) = (I_V : EReal) := by
    refine le_antisymm (iSup_le hsup_le_IV) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hsup_lt, hc_lt⟩ := EReal.exists_between_coe_real hlt
    have hc_real : c < I_V := EReal.coe_lt_coe_iff.mp hc_lt
    obtain ⟨ν₀, hν₀⟩ := hex_near ((I_V - c) / 2) (by linarith)
    have hle1 : ((I_V - (I_V - c) / 2 : ℝ) : EReal) ≤ ⨆ ν : ℕ, P.sosLowerBoundSup μ ν :=
      hν₀.trans (le_iSup (P.sosLowerBoundSup μ) ν₀)
    have hle2 : (c : EReal) < ((I_V - (I_V - c) / 2 : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by linarith)
    exact not_lt_of_ge hle1 (hsup_lt.trans hle2)
  rw [← hsup_eq]
  exact tendsto_atTop_iSup hmono

/-- Almost-everywhere convergence of a monotone bounded sequence of continuous approximations
dominated below by an `L¹`-convergent sequence. -/
private lemma ae_tendsto_of_monotone_sandwich
    {τ : Type*} [Finite τ] {s : Set (τ → ℝ)} (hs_compact : IsCompact s)
    {μ : Measure (τ → ℝ)} [IsProbabilityMeasure μ] (hμ_supp : μ sᶜ = 0)
    {V : (τ → ℝ) → ℝ} (hV_meas : Measurable V) (hV_int : Integrable V μ)
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hV_bound : ∀ θ ∈ s, |V θ| ≤ M)
    {W : ℕ → (τ → ℝ) → ℝ} (hW_cont : ∀ ν, Continuous (W ν))
    (hW_mono : ∀ θ, Monotone (fun ν ↦ W ν θ))
    (hW_le : ∀ θ ∈ s, ∀ ν, W ν θ ≤ V θ)
    (hW_L1 : Tendsto (fun ν : ℕ ↦ ∫ θ, (V θ - W ν θ) ∂μ) atTop (𝓝 0)) :
    ∀ᵐ θ ∂μ, Tendsto (fun ν : ℕ ↦ W ν θ) atTop (𝓝 (V θ)) := by
  cases nonempty_fintype τ
  classical
  have hae_s : ∀ᵐ θ ∂μ, θ ∈ s := by
    rw [ae_iff]
    exact hμ_supp
  let L_lim : (τ → ℝ) → ℝ := fun θ ↦ if θ ∈ s then ⨆ ν : ℕ, W ν θ else 0
  have hL_bdd (θ : τ → ℝ) (hθ : θ ∈ s) : BddAbove (Set.range fun ν : ℕ ↦ W ν θ) :=
    ⟨M, by rintro _ ⟨ν, rfl⟩; exact (hW_le θ hθ ν).trans ((le_abs_self _).trans (hV_bound θ hθ))⟩
  have hL_tendsto : ∀ θ ∈ s, Tendsto (fun ν : ℕ ↦ W ν θ) atTop (𝓝 (L_lim θ)) := by
    intro θ hθ
    simp only [L_lim, hθ, ↓reduceIte]
    exact tendsto_atTop_ciSup (hW_mono θ) (hL_bdd θ hθ)
  have hL_le_V : ∀ θ ∈ s, L_lim θ ≤ V θ := by
    intro θ hθ
    simp only [L_lim, hθ, ↓reduceIte]
    exact ciSup_le fun ν ↦ hW_le θ hθ ν
  have hdiff_tendsto : Tendsto (fun ν : ℕ ↦ ∫ θ, (V θ - W ν θ) ∂μ) atTop
      (𝓝 (∫ θ, (V θ - L_lim θ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun θ ↦ ‖V θ - W 0 θ‖)
      (fun ν ↦ (hV_meas.sub (hW_cont ν).measurable).aestronglyMeasurable)
      (hV_int.sub (integrable_of_continuous_on_compact_supp hs_compact hμ_supp (hW_cont 0))).norm
      (fun ν ↦ ?_) ?_
    · filter_upwards [hae_s] with θ hθ
      have h1 : 0 ≤ V θ - W ν θ := sub_nonneg.mpr (hW_le θ hθ ν)
      have h2 : V θ - W ν θ ≤ V θ - W 0 θ :=
        sub_le_sub_left (hW_mono θ (Nat.zero_le ν)) (V θ)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
      exact h2
    · filter_upwards [hae_s] with θ hθ
      exact (tendsto_const_nhds (x := V θ)).sub (hL_tendsto θ hθ)
  have hdiff_zero : ∫ θ, (V θ - L_lim θ) ∂μ = 0 :=
    tendsto_nhds_unique hdiff_tendsto hW_L1
  have hL_meas : Measurable L_lim :=
    (Measurable.iSup fun ν ↦ (hW_cont ν).measurable).ite hs_compact.isClosed.measurableSet
      measurable_const
  obtain ⟨B0, hB0⟩ := (hs_compact.image (hW_cont 0).abs).bddAbove
  have hL_int : Integrable L_lim μ := by
    refine Integrable.of_bound hL_meas.aestronglyMeasurable (max M (max B0 0))
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hθ : θ ∈ s
    · rw [abs_le]
      have hhi : L_lim θ ≤ max M (max B0 0) :=
        (hL_le_V θ hθ).trans ((le_abs_self _).trans ((hV_bound θ hθ).trans (le_max_left _ _)))
      have h0 : W 0 θ ≤ L_lim θ := by
        simp only [L_lim, hθ, ↓reduceIte]
        exact le_ciSup (hL_bdd θ hθ) 0
      have habs0 : -max B0 0 ≤ W 0 θ := by
        have := (hB0 ⟨θ, hθ, rfl⟩).trans (le_max_left B0 0)
        linarith [neg_abs_le (W 0 θ)]
      exact ⟨by linarith [le_max_right M (max B0 0)], hhi⟩
    · simp [L_lim, hθ, hM_nonneg]
  have hae_eq : (fun θ ↦ V θ - L_lim θ) =ᶠ[ae μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [hae_s] with θ hθ; exact sub_nonneg.mpr (hL_le_V θ hθ))
      (hV_int.sub hL_int)).mp hdiff_zero
  filter_upwards [hae_s, hae_eq] with θ hθ hzero
  have hV_eq_L : L_lim θ = V θ := by
    have : V θ - L_lim θ = 0 := hzero
    linarith
  rw [← hV_eq_L]
  exact hL_tendsto θ hθ

/-- **Lasserre Parametric Min-Max SOS Convergence Theorem**: suppose `[Finite σ] [Finite τ]`,
`P.paramSet` is compact and nonempty, every fiber `(P.fiberPOP θ).popFeasibleSet` (`θ ∈ P.paramSet`)
is nonempty, `P.jointQuadraticModule` is Archimedean, `basicClosedSet P.jointQuadraticModule`
projects into `P.paramSet`, and `μ` is a probability measure supported on `P.paramSet` with full
support on `P.paramSet`. Let `V θ := (P.fiberInf θ).toReal`, `VStar := P.minimaxSup.toReal`, and
suppose `(V_seq : ℕ → MvPolynomial τ ℝ)` satisfies `P.IsBoundedDegreeSOSLowerBound ν (V_seq ν)` for
all `ν ≥ ν₀` and `∫ θ, eval θ (V_seq ν) ∂μ → ∫ θ, V θ ∂μ`. Then:
1. `eval θ (V_seq ν) ≤ V θ` and `(eval θ (V_seq ν) : EReal) ≤ P.fiberInf θ` for all `ν ≥ ν₀` and
   `θ ∈ P.paramSet`;
2. `∫ θ, |V θ - eval θ (V_seq ν)| ∂μ → 0` as `ν → ∞`;
3. the running-maximum polynomial envelope `V_tilde ν θ := sup_{ν₀ ≤ l ≤ max ν₀ ν} eval θ (V_seq l)`
   satisfies `eval θ (V_seq ν) ≤ V_tilde ν θ ≤ V θ` on `P.paramSet`, converges `μ`-almost
   everywhere to `V`, and converges uniformly to `V` outside measurable sets of arbitrarily small
   `μ`-measure (Egorov);
4. the upper-envelope suprema `V_hat_star ν := sup_{ν₀ ≤ l ≤ max ν₀ ν} sup_{θ ∈ P.paramSet}
   eval θ (V_seq l)` converge monotonically to `VStar`;
5. if `ContinuousOn V P.paramSet`, then `V` attains `VStar` on `P.paramSet`, every cluster point of
   approximate maximizers `θ_seq ν ∈ argmax_{P.paramSet} V_tilde ν` lies in `P.paramSet` and
   attains `VStar`, and if the global maximizer `θStar` is unique then `θ_seq ν → θStar`. -/
theorem ParametricSemialgebraicPOP.minimax_sos_convergence
    {σ τ ιEq ιIneq : Type*} [Finite σ] [Finite τ]
    (P : ParametricSemialgebraicPOP σ τ ιEq ιIneq)
    (hΘ_compact : IsCompact P.paramSet) (hΘ_ne : P.paramSet.Nonempty)
    (hfiber_ne : ∀ θ ∈ P.paramSet, (P.fiberPOP θ).popFeasibleSet.Nonempty)
    (harch : P.jointQuadraticModule.IsArchimedeanQuadraticModule)
    (hjoint_proj : ∀ y : σ → ℝ, ∀ θ : τ → ℝ,
      Sum.elim y θ ∈ basicClosedSet (P.jointQuadraticModule : Set (MvPolynomial (σ ⊕ τ) ℝ)) →
        θ ∈ P.paramSet)
    (μ : Measure (τ → ℝ)) [IsProbabilityMeasure μ] (hμ_supp : μ P.paramSetᶜ = 0)
    (hμ_full : ∀ U : Set (τ → ℝ), IsOpen U → (U ∩ P.paramSet).Nonempty → 0 < μ (U ∩ P.paramSet))
    {ν₀ : ℕ} {V_seq : ℕ → MvPolynomial τ ℝ}
    (hV_feas : ∀ ν ≥ ν₀, P.IsBoundedDegreeSOSLowerBound ν (V_seq ν))
    (hV_tendsto : Tendsto (fun ν : ℕ ↦ ∫ θ, eval θ (V_seq ν) ∂μ) atTop
      (𝓝 (∫ θ, (P.fiberInf θ).toReal ∂μ))) :
    let V : (τ → ℝ) → ℝ := fun θ ↦ (P.fiberInf θ).toReal
    let VStar : ℝ := P.minimaxSup.toReal
    let V_tilde : ℕ → (τ → ℝ) → ℝ := fun ν θ ↦
      Finset.sup' (Finset.Icc ν₀ (max ν₀ ν)) ⟨ν₀, Finset.left_mem_Icc.mpr (le_max_left ν₀ ν)⟩
        (fun l ↦ eval θ (V_seq l))
    let V_hat_star : ℕ → ℝ := fun ν ↦
      Finset.sup' (Finset.Icc ν₀ (max ν₀ ν)) ⟨ν₀, Finset.left_mem_Icc.mpr (le_max_left ν₀ ν)⟩
        (fun l ↦ sSup ((fun θ : τ → ℝ ↦ eval θ (V_seq l)) '' P.paramSet))
    (∀ ν ≥ ν₀, ∀ θ ∈ P.paramSet,
      eval θ (V_seq ν) ≤ V θ ∧ (eval θ (V_seq ν) : EReal) ≤ P.fiberInf θ) ∧
      Tendsto (fun ν : ℕ ↦ ∫ θ, |V θ - eval θ (V_seq ν)| ∂μ) atTop (𝓝 0) ∧
      ((∀ ν ≥ ν₀, ∀ θ ∈ P.paramSet, eval θ (V_seq ν) ≤ V_tilde ν θ ∧ V_tilde ν θ ≤ V θ) ∧
        (∀ᵐ θ ∂μ, Tendsto (fun ν : ℕ ↦ V_tilde ν θ) atTop (𝓝 (V θ))) ∧
        (∀ ε > 0, ∃ E : Set (τ → ℝ), MeasurableSet E ∧ μ E < ENNReal.ofReal ε ∧
          TendstoUniformlyOn V_tilde V atTop (P.paramSet \ E))) ∧
      Tendsto V_hat_star atTop (𝓝 VStar) ∧
      (ContinuousOn V P.paramSet →
        (∃ θStar ∈ P.paramSet, V θStar = VStar) ∧
        ∀ θ_seq : ℕ → (τ → ℝ),
          (∀ ν ≥ ν₀, θ_seq ν ∈ P.paramSet ∧ V_tilde ν (θ_seq ν) = V_hat_star ν) →
          (∀ θBar : τ → ℝ, MapClusterPt θBar atTop θ_seq → θBar ∈ P.paramSet ∧ V θBar = VStar) ∧
          (∀ θStar ∈ P.paramSet, (∀ θ ∈ P.paramSet, V θ = VStar → θ = θStar) →
            Tendsto θ_seq atTop (𝓝 θStar))) := by
  cases nonempty_fintype σ
  cases nonempty_fintype τ
  intro V VStar V_tilde V_hat_star
  obtain ⟨M, hM_nonneg, hbound⟩ := exists_fiberInf_bound_and_minimizer hΘ_ne hfiber_ne harch
  have hlsc : LowerSemicontinuousOn V P.paramSet :=
    lowerSemicontinuousOn_fiberInf_toReal hΘ_ne hfiber_ne harch
  obtain ⟨hV_meas, hV_int⟩ :=
    measurable_and_integrable_fiberInf_toReal hΘ_compact hΘ_ne hfiber_ne harch hjoint_proj μ
  have hae_Θ : ∀ᵐ θ ∂μ, θ ∈ P.paramSet := ae_iff.mpr hμ_supp
  have hpart1 : ∀ ν ≥ ν₀, ∀ θ ∈ P.paramSet,
      eval θ (V_seq ν) ≤ V θ ∧ (eval θ (V_seq ν) : EReal) ≤ P.fiberInf θ := by
    intro ν hν θ hθ
    have h1 := P.eval_le_fiberInf_of_isBoundedDegreeSOSLowerBound (hV_feas ν hν) θ
    exact ⟨by rw [← EReal.coe_le_coe_iff, ← (hbound θ hθ).1]; exact h1.2, h1.2⟩
  have hL1_sub : Tendsto (fun ν : ℕ ↦ ∫ θ, (V θ - eval θ (V_seq ν)) ∂μ) atTop (𝓝 0) := by
    have hsub : (fun ν : ℕ ↦ ∫ θ, (V θ - eval θ (V_seq ν)) ∂μ) =
        fun ν : ℕ ↦ (∫ θ, V θ ∂μ) - ∫ θ, eval θ (V_seq ν) ∂μ := funext fun ν ↦
      integral_sub hV_int
        (integrable_of_continuous_on_compact_supp hΘ_compact hμ_supp (continuous_eval (V_seq ν)))
    rw [hsub]
    have hlim := (tendsto_const_nhds (x := ∫ θ, V θ ∂μ)).sub hV_tendsto
    dsimp [V] at hlim
    rwa [sub_self] at hlim
  have hpart2 : Tendsto (fun ν : ℕ ↦ ∫ θ, |V θ - eval θ (V_seq ν)| ∂μ) atTop (𝓝 0) := by
    have hev : (fun ν : ℕ ↦ ∫ θ, |V θ - eval θ (V_seq ν)| ∂μ) =ᶠ[atTop]
        fun ν : ℕ ↦ ∫ θ, (V θ - eval θ (V_seq ν)) ∂μ := by
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨ν₀, fun ν hν ↦ integral_congr_ae ?_⟩
      filter_upwards [hae_Θ] with θ hθ
      exact abs_of_nonneg (sub_nonneg.mpr (hpart1 ν hν θ hθ).1)
    exact hL1_sub.congr' hev.symm
  have htilde_bounds : ∀ ν ≥ ν₀, ∀ θ ∈ P.paramSet,
      eval θ (V_seq ν) ≤ V_tilde ν θ ∧ V_tilde ν θ ≤ V θ := fun ν hν θ hθ ↦
    ⟨Finset.le_sup' (fun l ↦ eval θ (V_seq l)) (Finset.mem_Icc.mpr ⟨hν, le_max_right _ _⟩),
      Finset.sup'_le _ _ fun l hl ↦ (hpart1 l (Finset.mem_Icc.mp hl).1 θ hθ).1⟩
  have htilde_mono : ∀ θ : τ → ℝ, Monotone (fun ν : ℕ ↦ V_tilde ν θ) := fun θ _ _ hν ↦
    Finset.sup'_mono (f := fun l ↦ eval θ (V_seq l))
      (Finset.Icc_subset_Icc_right (max_le_max_left ν₀ hν)) _
  have htilde_cont (ν : ℕ) : Continuous (V_tilde ν) :=
    continuous_finset_sup' _ _ (fun l θ ↦ eval θ (V_seq l))
      fun l _ ↦ continuous_eval (V_seq l)
  have htilde_all_le : ∀ θ ∈ P.paramSet, ∀ ν : ℕ, V_tilde ν θ ≤ V θ := fun θ hθ ν ↦ by
    rcases le_total ν ν₀ with hle | hge
    · exact (htilde_mono θ hle).trans (htilde_bounds ν₀ le_rfl θ hθ).2
    · exact (htilde_bounds ν hge θ hθ).2
  have htilde_L1 : Tendsto (fun ν : ℕ ↦ ∫ θ, (V θ - V_tilde ν θ) ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun ν ↦ integral_nonneg_of_ae ?_) ?_ hL1_sub
    · filter_upwards [hae_Θ] with θ hθ; exact sub_nonneg.mpr (htilde_all_le θ hθ ν)
    · rw [Filter.eventually_atTop]
      refine ⟨ν₀, fun ν hν ↦ integral_mono_ae
        (hV_int.sub (integrable_of_continuous_on_compact_supp
          hΘ_compact hμ_supp (htilde_cont ν)))
        (hV_int.sub (integrable_of_continuous_on_compact_supp
          hΘ_compact hμ_supp (continuous_eval (V_seq ν)))) ?_⟩
      filter_upwards [hae_Θ] with θ hθ
      exact sub_le_sub_left (htilde_bounds ν hν θ hθ).1 (V θ)
  have htilde_ae : ∀ᵐ θ ∂μ, Tendsto (fun ν : ℕ ↦ V_tilde ν θ) atTop (𝓝 (V θ)) :=
    ae_tendsto_of_monotone_sandwich hΘ_compact hμ_supp hV_meas hV_int hM_nonneg
      (fun θ hθ ↦ (hbound θ hθ).2.1) htilde_cont htilde_mono htilde_all_le htilde_L1
  have hegorov : ∀ ε > 0, ∃ E : Set (τ → ℝ), MeasurableSet E ∧ μ E < ENNReal.ofReal ε ∧
      TendstoUniformlyOn V_tilde V atTop (P.paramSet \ E) := by
    intro ε hε
    have hae_impl : ∀ᵐ θ ∂μ, θ ∈ P.paramSet → Tendsto (fun n ↦ V_tilde n θ) atTop (𝓝 (V θ)) := by
      filter_upwards [htilde_ae] with θ hθ _; exact hθ
    obtain ⟨E, _, hE_meas, hE_le, hunif⟩ := MeasureTheory.tendstoUniformlyOn_of_ae_tendsto (β := ℝ)
      (fun n ↦ (htilde_cont n).stronglyMeasurable) hV_meas.stronglyMeasurable
      hΘ_compact.isClosed.measurableSet (measure_ne_top μ P.paramSet) hae_impl
      (ENNReal.ofReal_pos.mpr (half_pos hε))
    exact ⟨E, hE_meas, hE_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)),
      hunif⟩
  have hbdd_V : BddAbove (V '' P.paramSet) :=
    ⟨M, by rintro _ ⟨θ, hθ, rfl⟩; exact (abs_le.mp (hbound θ hθ).2.1).2⟩
  have hVStar_eq : VStar = sSup (V '' P.paramSet) ∧ P.minimaxSup = (VStar : EReal) := by
    obtain ⟨θ₀, hθ₀⟩ := hΘ_ne
    have hminimax_ne_bot : P.minimaxSup ≠ ⊥ := by
      intro hbot
      have hle : P.fiberInf θ₀ ≤ P.minimaxSup :=
        ParametricSemialgebraicPOP.minimaxSup_def (P := P) ▸ le_sSup ⟨θ₀, hθ₀, rfl⟩
      rw [hbot, le_bot_iff, (hbound θ₀ hθ₀).1] at hle
      exact EReal.coe_ne_bot _ hle
    have hminimax_ne_top : P.minimaxSup ≠ ⊤ := by
      intro htop
      have hle : P.minimaxSup ≤ (M : EReal) := by
        rw [ParametricSemialgebraicPOP.minimaxSup_def, sSup_le_iff]
        rintro _ ⟨θ, hθ, rfl⟩
        rw [(hbound θ hθ).1, EReal.coe_le_coe_iff]
        exact (abs_le.mp (hbound θ hθ).2.1).2
      rw [htop, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    have hminimax_coe : P.minimaxSup = (VStar : EReal) :=
      (EReal.coe_toReal hminimax_ne_top hminimax_ne_bot).symm
    have htoReal : VStar = sSup (V '' P.paramSet) := by
      refine le_antisymm ?_ ?_
      · rw [← EReal.coe_le_coe_iff, ← hminimax_coe, ParametricSemialgebraicPOP.minimaxSup_def,
          sSup_le_iff]
        rintro _ ⟨θ, hθ, rfl⟩
        rw [(hbound θ hθ).1, EReal.coe_le_coe_iff]
        exact le_csSup hbdd_V ⟨θ, hθ, rfl⟩
      · refine csSup_le ⟨V θ₀, θ₀, hθ₀, rfl⟩ ?_
        rintro _ ⟨θ, hθ, rfl⟩
        rw [← EReal.coe_le_coe_iff, ← hminimax_coe, ← (hbound θ hθ).1,
          ParametricSemialgebraicPOP.minimaxSup_def]
        exact le_sSup ⟨θ, hθ, rfl⟩
    exact ⟨htoReal, hminimax_coe⟩
  have hhat_le_VStar : ∀ ν : ℕ, V_hat_star ν ≤ VStar := fun ν ↦
    Finset.sup'_le _ _ fun l hl ↦ csSup_le (hΘ_ne.image _) fun _ ⟨θ, hθ, h_eq⟩ ↦
      h_eq ▸ (hpart1 l (Finset.mem_Icc.mp hl).1 θ hθ).1.trans
        (hVStar_eq.1 ▸ le_csSup hbdd_V ⟨θ, hθ, rfl⟩)
  have hpart4 : Tendsto V_hat_star atTop (𝓝 VStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨θ_ε, hθ_ε, rfl⟩, hV_near⟩ := exists_lt_of_lt_csSup (hΘ_ne.image V)
      (by linarith [hVStar_eq.1] : VStar - ε / 2 < sSup (V '' P.paramSet))
    obtain ⟨U, hU_open, hθ_U, hU_sub⟩ := mem_nhdsWithin.mp (hlsc θ_ε hθ_ε (VStar - ε / 2) hV_near)
    have hμU_pos : 0 < μ (U ∩ P.paramSet) := hμ_full U hU_open ⟨θ_ε, hθ_U, hθ_ε⟩
    have hμU_ne_top : μ (U ∩ P.paramSet) ≠ ∞ := measure_ne_top μ _
    let δ : ℝ := (μ (U ∩ P.paramSet)).toReal / 2
    have hδ_pos : 0 < δ := half_pos (ENNReal.toReal_pos hμU_pos.ne' hμU_ne_top)
    obtain ⟨E, _, hμE_lt, hunif⟩ := hegorov δ hδ_pos
    have hδ_lt_μU : ENNReal.ofReal δ < μ (U ∩ P.paramSet) := by
      rw [← ENNReal.ofReal_toReal hμU_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hμU_pos.ne' hμU_ne_top)).mpr
        (half_lt_self (ENNReal.toReal_pos hμU_pos.ne' hμU_ne_top))
    have hdiff_ne : ((U ∩ P.paramSet) \ E).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      exact not_lt_of_ge (measure_mono hemp) (hμE_lt.trans hδ_lt_μU)
    obtain ⟨θ₁, ⟨hθ₁_U, hθ₁_Θ⟩, hθ₁_notE⟩ := hdiff_ne
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
    refine ⟨max ν₀ N₁, fun ν hν ↦ ?_⟩
    have hdist_θ₁ : dist (V θ₁) (V_tilde ν θ₁) < ε / 2 :=
      hN₁ ν ((le_max_right _ _).trans hν) θ₁ ⟨hθ₁_Θ, hθ₁_notE⟩
    have hVθ₁_gt : VStar - ε / 2 < V θ₁ := hU_sub ⟨hθ₁_U, hθ₁_Θ⟩
    have htilde_le_hat : V_tilde ν θ₁ ≤ V_hat_star ν := by
      refine Finset.sup'_le _ _ fun l hl ↦ ?_
      have hbdd_l : BddAbove ((fun θ : τ → ℝ ↦ eval θ (V_seq l)) '' P.paramSet) :=
        (hΘ_compact.image (continuous_eval (V_seq l))).bddAbove
      exact (le_csSup hbdd_l ⟨θ₁, hθ₁_Θ, rfl⟩).trans
        (Finset.le_sup' (fun m ↦ sSup ((fun θ : τ → ℝ ↦ eval θ (V_seq m)) '' P.paramSet)) hl)
    rw [Real.dist_eq, abs_lt] at hdist_θ₁ ⊢
    exact ⟨by linarith, by linarith [hhat_le_VStar ν]⟩
  refine ⟨hpart1, hpart2, ⟨htilde_bounds, htilde_ae, hegorov⟩, hpart4, fun hV_cont ↦ ?_⟩
  obtain ⟨θStar₀, hθStar₀, hmax₀⟩ := hΘ_compact.exists_isMaxOn hΘ_ne hV_cont
  have hθStar₀_eq : V θStar₀ = VStar := by
    rw [hVStar_eq.1]
    exact le_antisymm
      (le_csSup (hΘ_compact.image_of_continuousOn hV_cont).bddAbove ⟨θStar₀, hθStar₀, rfl⟩)
      (csSup_le (hΘ_ne.image V) (by rintro _ ⟨θ, hθ, rfl⟩; exact hmax₀ hθ))
  refine ⟨⟨θStar₀, hθStar₀, hθStar₀_eq⟩, fun θ_seq hθ_seq ↦ ?_⟩
  have hcluster : ∀ θBar : τ → ℝ, MapClusterPt θBar atTop θ_seq →
      θBar ∈ P.paramSet ∧ V θBar = VStar := by
    intro θBar hcl
    have hθBar_mem : θBar ∈ P.paramSet := hΘ_compact.isClosed.mem_of_mapClusterPt hcl
      (Filter.eventually_atTop.mpr ⟨ν₀, fun ν hν ↦ (hθ_seq ν hν).1⟩)
    obtain ⟨φ, hφ_mono, hφ_tendsto⟩ := subseq_tendsto_of_neBot hcl
    let ψ : ℕ → ℕ := fun k ↦ φ (k + ν₀)
    have hψ_ge : ∀ k : ℕ, ν₀ ≤ ψ k := fun k ↦
      (Nat.le_add_left ν₀ k).trans (hφ_mono.id_le (k + ν₀))
    have hψ_tendsto : Tendsto ψ atTop atTop :=
      hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat ν₀)
    have hθ_ψ_tendsto : Tendsto (fun k : ℕ ↦ θ_seq (ψ k)) atTop (𝓝 θBar) :=
      hφ_tendsto.comp (tendsto_add_atTop_nat ν₀)
    have hψ_mem : ∀ᶠ k in atTop, θ_seq (ψ k) ∈ P.paramSet :=
      Eventually.of_forall fun k ↦ (hθ_seq (ψ k) (hψ_ge k)).1
    have hV_comp : Tendsto (fun k : ℕ ↦ V (θ_seq (ψ k))) atTop (𝓝 (V θBar)) :=
      Filter.Tendsto.comp (hV_cont.continuousWithinAt hθBar_mem)
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_ψ_tendsto hψ_mem)
    have hhat_comp : Tendsto (fun k : ℕ ↦ V_hat_star (ψ k)) atTop (𝓝 VStar) :=
      hpart4.comp hψ_tendsto
    have hV_le_VStar : V θBar ≤ VStar := le_of_tendsto' hV_comp fun k ↦
      hVStar_eq.1 ▸ le_csSup (hΘ_compact.image_of_continuousOn hV_cont).bddAbove
        ⟨_, (hθ_seq (ψ k) (hψ_ge k)).1, rfl⟩
    have hVStar_le_V : VStar ≤ V θBar := by
      refine le_of_tendsto_of_tendsto' hhat_comp hV_comp fun k ↦ ?_
      rw [← (hθ_seq (ψ k) (hψ_ge k)).2]
      exact (htilde_bounds (ψ k) (hψ_ge k) _ (hθ_seq (ψ k) (hψ_ge k)).1).2
    exact ⟨hθBar_mem, le_antisymm hV_le_VStar hVStar_le_V⟩
  refine ⟨hcluster, fun θStar hθStar huniq ↦ ?_⟩
  refine hΘ_compact.tendsto_nhds_of_unique_mapClusterPt
    (Filter.eventually_atTop.mpr ⟨ν₀, fun ν hν ↦ (hθ_seq ν hν).1⟩) fun θBar _ hcl ↦ ?_
  exact huniq θBar (hcluster θBar hcl).1 (hcluster θBar hcl).2

end MinimaxConvergence

/-! ### Concrete `Fin 1 × Fin 1` witnesses -/

section Witnesses

/-- Nontrivial parametric quadratic POP on `(Fin 1) ⊕ (Fin 1)` minimizing
`(X (Sum.inl 0) - X (Sum.inr 0)) ^ 2 + X (Sum.inr 0)` subject to `1 - X (Sum.inl 0) ^ 2 ≥ 0`
and `1 - X (Sum.inr 0) ^ 2 ≥ 0` over `paramSet = {θ | θ 0 ∈ [-1, 1]}`, with fiber value function
`V(θ) = θ 0` and min-max value `1`. -/
noncomputable def parametricQuadraticPOPFin1 :
    ParametricSemialgebraicPOP (Fin 1) (Fin 1) Empty (Fin 2) where
  obj := (X (Sum.inl 0) - X (Sum.inr 0)) ^ 2 + X (Sum.inr 0)
  eqCon := Empty.elim
  ineqCon := ![1 - X (Sum.inl 0) ^ 2, 1 - X (Sum.inr 0) ^ 2]
  paramSet := {θ : Fin 1 → ℝ | θ 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Explicit definitional formula for `parametricQuadraticPOPFin1`. -/
theorem parametricQuadraticPOPFin1_def :
    parametricQuadraticPOPFin1 =
      ParametricSemialgebraicPOP.mk
        ((X (Sum.inl 0) - X (Sum.inr 0)) ^ 2 + X (Sum.inr 0))
        Empty.elim
        ![1 - X (Sum.inl 0) ^ 2, 1 - X (Sum.inr 0) ^ 2]
        {θ : Fin 1 → ℝ | θ 0 ∈ Set.Icc (-1 : ℝ) 1} := by rfl

@[simp, grind =] theorem parametricQuadraticPOPFin1_obj :
    parametricQuadraticPOPFin1.obj =
      (X (Sum.inl 0) - X (Sum.inr 0)) ^ 2 + X (Sum.inr 0) := by rfl

@[simp, grind =] theorem parametricQuadraticPOPFin1_eqCon (i : Empty) :
    parametricQuadraticPOPFin1.eqCon i = i.elim := by cases i

@[simp, grind =] theorem parametricQuadraticPOPFin1_ineqCon (j : Fin 2) :
    parametricQuadraticPOPFin1.ineqCon j =
      (![1 - X (Sum.inl 0) ^ 2, 1 - X (Sum.inr 0) ^ 2] :
        Fin 2 → MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) j := by rfl

@[simp, grind =] theorem parametricQuadraticPOPFin1_paramSet :
    parametricQuadraticPOPFin1.paramSet =
      {θ : Fin 1 → ℝ | θ 0 ∈ Set.Icc (-1 : ℝ) 1} := by rfl

/-- Positive witness: `q = X 0` is an exact order-`1` SOS lower-bound certificate for
`parametricQuadraticPOPFin1` attaining `eval θ q = θ 0` and `minimaxSup = 1`. -/
theorem isBoundedDegreeSOSLowerBound_parametricQuadraticPOPFin1 :
    parametricQuadraticPOPFin1.IsBoundedDegreeSOSLowerBound 1 (X 0) ∧
      parametricQuadraticPOPFin1.jointQuadraticModule.IsArchimedeanQuadraticModule ∧
      (∀ θ ∈ parametricQuadraticPOPFin1.paramSet,
        parametricQuadraticPOPFin1.fiberInf θ = (θ 0 : EReal)) ∧
      parametricQuadraticPOPFin1.minimaxSup = (1 : EReal) := by
  have hfiber_val : ∀ θ ∈ parametricQuadraticPOPFin1.paramSet,
      parametricQuadraticPOPFin1.fiberInf θ = (θ 0 : EReal) := by
    intro θ hθ
    rw [parametricQuadraticPOPFin1_paramSet, Set.mem_ofPred_eq, Set.mem_Icc] at hθ
    have hy_feas : θ ∈ (parametricQuadraticPOPFin1.fiberPOP θ).popFeasibleSet := by
      rw [ParametricSemialgebraicPOP.mem_fiberPOP_popFeasibleSet_iff]
      refine ⟨fun i ↦ i.elim, fun j ↦ ?_⟩
      fin_cases j <;> simp [parametricQuadraticPOPFin1_ineqCon, abs_le, hθ.1, hθ.2]
    refine le_antisymm ?_ ?_
    · have hle := (parametricQuadraticPOPFin1.fiberPOP θ).popInf_le_of_mem hy_feas
      simpa [ParametricSemialgebraicPOP.fiberInf_def] using hle
    · rw [ParametricSemialgebraicPOP.fiberInf_def, SemialgebraicPOP.le_popInf_iff]
      intro y hy
      rw [EReal.coe_le_coe_iff, ParametricSemialgebraicPOP.fiberPOP_obj, eval_specializePoly]
      simp only [parametricQuadraticPOPFin1_obj, map_add, map_pow, map_sub, eval_X, Sum.elim_inl,
        Sum.elim_inr]
      nlinarith [sq_nonneg (y 0 - θ 0)]
  refine ⟨?_, ?_, hfiber_val, ?_⟩
  · rw [ParametricSemialgebraicPOP.isBoundedDegreeSOSLowerBound_iff]
    refine ⟨by simp [MvPolynomial.totalDegree_X],
      (X (Sum.inl 0) - X (Sum.inr 0)) ^ 2, 0, 0,
      isBoundedDegreeSOS_sq ?_, fun j ↦ ?_, fun i ↦ i.elim, ?_⟩
    · have h1 : (X (Sum.inl (0 : Fin 1)) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ).totalDegree ≤ 1 := by
        rw [MvPolynomial.totalDegree_X]
      have h2 : (X (Sum.inr (0 : Fin 1)) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ).totalDegree ≤ 1 := by
        rw [MvPolynomial.totalDegree_X]
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le h1 ?_)
      rw [show -(X (Sum.inr (0 : Fin 1)) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) =
        (-1 : ℝ) • X (Sum.inr 0) by simp]
      exact (MvPolynomial.totalDegree_smul_le _ _).trans h2
    · fin_cases j <;> exact isBoundedDegreeSOS_zero _
    · simp [liftParamPoly_def]
  · refine AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr
      ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _, 2, ?_⟩
    have hg0 : (1 : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) - X (Sum.inl 0) ^ 2 ∈
        parametricQuadraticPOPFin1.jointQuadraticModule :=
      AddSubmonoid.subset_quadraticModuleClosure _ (Or.inl (Or.inl ⟨0, rfl⟩))
    have hg1 : (1 : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) - X (Sum.inr 0) ^ 2 ∈
        parametricQuadraticPOPFin1.jointQuadraticModule :=
      AddSubmonoid.subset_quadraticModuleClosure _ (Or.inl (Or.inl ⟨1, rfl⟩))
    have hsum : ((2 : ℕ) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) -
        ∑ i : Fin 1 ⊕ Fin 1, X i ^ 2 =
        ((1 : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) - X (Sum.inl 0) ^ 2) +
          ((1 : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) - X (Sum.inr 0) ^ 2) := by
      simp [Fintype.sum_sum_type]; ring
    rw [hsum]
    exact parametricQuadraticPOPFin1.jointQuadraticModule.add_mem hg0 hg1
  · refine le_antisymm ?_ ?_
    · rw [ParametricSemialgebraicPOP.minimaxSup_def, sSup_le_iff]
      rintro _ ⟨θ, hθ, rfl⟩
      rw [hfiber_val θ hθ, ← EReal.coe_one, EReal.coe_le_coe_iff]
      rw [parametricQuadraticPOPFin1_paramSet, Set.mem_ofPred_eq, Set.mem_Icc] at hθ
      exact hθ.2
    · have h1_mem : (![1] : Fin 1 → ℝ) ∈ parametricQuadraticPOPFin1.paramSet := by simp
      have h1_val : parametricQuadraticPOPFin1.fiberInf ![1] = (1 : EReal) := by
        simpa using hfiber_val ![1] h1_mem
      rw [← h1_val, ParametricSemialgebraicPOP.minimaxSup_def]
      exact le_sSup ⟨![1], h1_mem, rfl⟩

/-- Negative non-tautology witness: `q = X 0 + C 1` is not an order-`1` SOS lower-bound
certificate for `parametricQuadraticPOPFin1` because it exceeds the fiber infimum `0` at
`θ = ![0]`. -/
theorem not_isBoundedDegreeSOSLowerBound_parametricQuadraticPOPFin1 :
    ¬ parametricQuadraticPOPFin1.IsBoundedDegreeSOSLowerBound 1 (X 0 + C 1) := by
  intro hq
  have h0 : (![0] : Fin 1 → ℝ) ∈ (parametricQuadraticPOPFin1.fiberPOP ![0]).popFeasibleSet := by
    rw [ParametricSemialgebraicPOP.mem_fiberPOP_popFeasibleSet_iff]
    refine ⟨fun i ↦ i.elim, fun j ↦ ?_⟩
    fin_cases j <;> simp
  have hle :=
    (parametricQuadraticPOPFin1.eval_le_fiberInf_of_isBoundedDegreeSOSLowerBound hq ![0]).1 ![0] h0
  simp only [ParametricSemialgebraicPOP.fiberPOP_obj, eval_specializePoly,
    parametricQuadraticPOPFin1_obj, map_add, eval_X, eval_C, map_pow, map_sub, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero] at hle
  linarith

end Witnesses

end Optimization.SumOfSquares
