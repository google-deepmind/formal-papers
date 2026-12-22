module

public import PaperLib.Optimization.GeometricProgramming.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Log-Space Differential Calculus and First-Order Linearization

Differential calculus of the coordinatewise exponential log-space transformation
$\tilde{f}(y) = \log(f(\exp(y)))$ over finite index types `ι`:

1. **Coordinatewise exponential derivative**: `Optimization.diagMulCLM`,
   `Optimization.hasFDerivAt_coordExp`, and `Optimization.fderiv_coordExp`.
2. **Log-space chain rule & gradient formula**: `Optimization.logTransform`,
   `Optimization.hasFDerivAt_logTransform`, `Optimization.fderiv_logTransform`,
   `Optimization.fderiv_logTransform_single` (the coordinate formula
   $\partial \tilde{f} / \partial y_i = (x_i / f(x)) (\partial f / \partial x_i)$), and
   `Optimization.fderiv_logTransform_eq_dotProduct` (the Hadamard-product inner-product formula
   $D\tilde{f}(y)(d) = \frac{1}{f(x)} (x \odot \nabla f(x))^\top d$).
3. **First-order log-space linearization**: `Optimization.logLinearization`,
   exactness on monomials (`Monomial.hasFDerivAt_log_eval_coordExp`,
   `Monomial.logLinearization_eq`), explicit softmax-weighted derivative of transformed posynomials
   (`Posynomial.hasFDerivAt_log_eval_coordExp`, `Posynomial.fderiv_log_eval_coordExp`),
   global supporting-hyperplane lower bound for posynomials
   (`Posynomial.logLinearization_le_log_eval_coordExp`), feasibility inclusion
   (`Posynomial.logLinearization_le_zero_of_log_eval_le_zero`), and strict overshoot witness
   (`Optimization.exists_posynomial_linearization_overshoot_fin2`).

## Main declarations

- `Optimization.logTransform`, `Optimization.logTransform_def`, `Optimization.logTransform_apply`,
  `Optimization.diagMulCLM`, `Optimization.diagMulCLM_def`, `Optimization.diagMulCLM_apply`,
  `Optimization.dotProductCLM`, `Optimization.dotProductCLM_def`,
  `Optimization.dotProductCLM_apply`,
  `Optimization.hasFDerivAt_coordExp`, `Optimization.fderiv_coordExp`,
  `Optimization.hasFDerivAt_logTransform`, `Optimization.fderiv_logTransform`,
  `Optimization.fderiv_logTransform_single`, `Optimization.fderiv_logTransform_eq_dotProduct`.
- `Optimization.logLinearization`, `Optimization.logLinearization_def`,
  `Optimization.logLinearization_zero`, `Optimization.logLinearization_eq_of_hasFDerivAt`.
- `Optimization.Monomial.hasFDerivAt_log_eval_coordExp`,
  `Optimization.Monomial.fderiv_log_eval_coordExp`,
  `Optimization.Monomial.logLinearization_eq`.
- `Optimization.Posynomial.hasFDerivAt_log_eval_coordExp`,
  `Optimization.Posynomial.fderiv_log_eval_coordExp`,
  `Optimization.Posynomial.logLinearization_eq_sum_softmax`,
  `Optimization.Posynomial.logLinearization_le_log_eval_coordExp`,
  `Optimization.Posynomial.logLinearization_le_zero_of_log_eval_le_zero`.
- `Optimization.exists_posynomial_linearization_overshoot_fin2`.

## References

* Cody Karcher, Robert Haimes, *A Method of Sequential Log-Convex Programming for Engineering
  Design*, arXiv:2201.08436 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set BigOperators

namespace Optimization

section LogTransformBasic

variable {ι : Type*}

/-- Log-space transform $\tilde{f}(y) = \log(f(\exp(y)))$ of a scalar function
$f : (\iota \to \mathbb{R}) \to \mathbb{R}$. -/
@[expose]
noncomputable def logTransform (f : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  Real.log (f (coordExp y))

/-- Definitional unfolding of `Optimization.logTransform`. -/
lemma logTransform_def (f : (ι → ℝ) → ℝ) :
    logTransform f = fun y ↦ Real.log (f (coordExp y)) := rfl

@[simp, grind =]
lemma logTransform_apply (f : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    logTransform f y = Real.log (f (coordExp y)) := rfl

end LogTransformBasic

section GeneralCalculus

variable {ι : Type*}

/-- Continuous linear map scaling each coordinate `i` by `w i` (Hadamard multiplication `w ⊙ d`). -/
@[expose]
noncomputable def diagMulCLM (w : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ w i • ContinuousLinearMap.proj i

/-- Definitional unfolding of `Optimization.diagMulCLM`. -/
lemma diagMulCLM_def (w : ι → ℝ) :
    diagMulCLM w = ContinuousLinearMap.pi fun i ↦ w i • ContinuousLinearMap.proj i := rfl

@[simp, grind =]
lemma diagMulCLM_apply (w d : ι → ℝ) (i : ι) :
    diagMulCLM w d i = w i * d i := rfl

section FiniteIndex

variable [Finite ι]

/-- Fréchet derivative of `coordExp` at `y`: `d ↦ coordExp y ⊙ d`. -/
theorem hasFDerivAt_coordExp (y : ι → ℝ) :
    HasFDerivAt (coordExp (ι := ι)) (diagMulCLM (coordExp y)) y := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hpi : HasFDerivAt (fun z : ι → ℝ ↦ fun i : ι ↦ Real.exp (z i))
      (ContinuousLinearMap.pi fun i ↦
        (Real.exp (y i)) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)) y := by
    rw [hasFDerivAt_pi]
    intro i
    have h1 := (Real.hasDerivAt_exp (y i)).hasFDerivAt.comp y
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (y i)) ∘L
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i =
        (Real.exp (y i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i := by
      ext d
      simp [mul_comm]
    rwa [heq] at h1
  exact hpi

/-- Explicit formula for `fderiv ℝ coordExp y`. -/
theorem fderiv_coordExp (y : ι → ℝ) :
    fderiv ℝ (coordExp (ι := ι)) y = diagMulCLM (coordExp y) :=
  (hasFDerivAt_coordExp y).fderiv

/-- **Log-space chain rule**: if `f` has Fréchet derivative `L` at `coordExp y` and
`f (coordExp y) ≠ 0`, then `logTransform f` has Fréchet derivative
`((f (coordExp y))⁻¹) • (L.comp (diagMulCLM (coordExp y)))` at `y`. -/
theorem hasFDerivAt_logTransform {f : (ι → ℝ) → ℝ} {L : (ι → ℝ) →L[ℝ] ℝ} {y : ι → ℝ}
    (hf : HasFDerivAt f L (coordExp y)) (hf0 : f (coordExp y) ≠ 0) :
    HasFDerivAt (logTransform f) ((f (coordExp y))⁻¹ • (L.comp (diagMulCLM (coordExp y)))) y := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfe : HasFDerivAt (fun z ↦ f (coordExp z)) (L.comp (diagMulCLM (coordExp y))) y :=
    hf.comp y (hasFDerivAt_coordExp y)
  have hlog := (Real.hasDerivAt_log hf0).hasFDerivAt.comp y hfe
  have heq : ContinuousLinearMap.toSpanSingleton ℝ (f (coordExp y))⁻¹ ∘L
      (L.comp (diagMulCLM (coordExp y))) =
      (f (coordExp y))⁻¹ • (L.comp (diagMulCLM (coordExp y))) := by
    ext d
    simp [mul_comm]
  rw [heq] at hlog
  exact hlog

/-- Explicit `fderiv` identity for `logTransform f`. -/
theorem fderiv_logTransform {f : (ι → ℝ) → ℝ} {L : (ι → ℝ) →L[ℝ] ℝ} {y : ι → ℝ}
    (hf : HasFDerivAt f L (coordExp y)) (hf0 : f (coordExp y) ≠ 0) (d : ι → ℝ) :
    fderiv ℝ (logTransform f) y d = L (diagMulCLM (coordExp y) d) / f (coordExp y) := by
  rw [(hasFDerivAt_logTransform hf hf0).fderiv]
  simp [div_eq_inv_mul]

/-- **Coordinatewise log-space gradient identity**:
`∂(log (f ∘ exp))/∂y_i = (x_i / f(x)) * (∂f/∂x_i)` at `x = coordExp y`. -/
theorem fderiv_logTransform_single [DecidableEq ι] {f : (ι → ℝ) → ℝ} {L : (ι → ℝ) →L[ℝ] ℝ}
    {y : ι → ℝ} (hf : HasFDerivAt f L (coordExp y)) (hf0 : f (coordExp y) ≠ 0) (i : ι) :
    fderiv ℝ (logTransform f) y (Pi.single i 1) =
      (coordExp y i / f (coordExp y)) * L (Pi.single i 1) := by
  rw [fderiv_logTransform hf hf0]
  have hdiag : diagMulCLM (coordExp y) (Pi.single i 1) = coordExp y i • Pi.single i (1 : ℝ) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  rw [hdiag, map_smul, smul_eq_mul, mul_div_right_comm]

end FiniteIndex

/-! ### First-Order Log-Space Linearization -/

/-- First-order log-space linearization of `f` at `y₀` evaluated at displacement `d`:
`log f(exp y₀) + D(log(f ∘ exp))(y₀)(d)`. -/
@[expose]
noncomputable def logLinearization (f : (ι → ℝ) → ℝ) (y₀ d : ι → ℝ) : ℝ :=
  logTransform f y₀ + fderiv ℝ (logTransform f) y₀ d

/-- Definitional unfolding of `Optimization.logLinearization`. -/
lemma logLinearization_def (f : (ι → ℝ) → ℝ) (y₀ d : ι → ℝ) :
    logLinearization f y₀ d = logTransform f y₀ + fderiv ℝ (logTransform f) y₀ d := rfl

@[simp, grind =]
lemma logLinearization_zero (f : (ι → ℝ) → ℝ) (y₀ : ι → ℝ) :
    logLinearization f y₀ 0 = logTransform f y₀ := by
  simp [logLinearization_def]

end GeneralCalculus

section FiniteCalculus

variable {ι : Type*} [Fintype ι]

/-- **Hadamard-product inner-product form of the log-space directional derivative**:
`D(log(f ∘ exp))(y)(d) = (1 / f(x)) * ((x ⊙ ∇f(x)) ⬝ᵥ d)` at `x = coordExp y`, where
`(∇f(x))_i = L (Pi.single i 1)`. -/
theorem fderiv_logTransform_eq_dotProduct [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {L : (ι → ℝ) →L[ℝ] ℝ} {y : ι → ℝ}
    (hf : HasFDerivAt f L (coordExp y)) (hf0 : f (coordExp y) ≠ 0) (d : ι → ℝ) :
    fderiv ℝ (logTransform f) y d =
      (1 / f (coordExp y)) * ((fun i ↦ coordExp y i * L (Pi.single i 1)) ⬝ᵥ d) := by
  rw [fderiv_logTransform hf hf0]
  have hexp : diagMulCLM (coordExp y) d = ∑ i : ι, (coordExp y i * d i) • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hexp, map_sum, one_div, div_eq_inv_mul]
  congr 1
  simp only [map_smul, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Explicit Hadamard-product evaluation of `logLinearization f y₀ d` at `x₀ = coordExp y₀`. -/
theorem logLinearization_eq_of_hasFDerivAt [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {L : (ι → ℝ) →L[ℝ] ℝ} {y₀ : ι → ℝ}
    (hf : HasFDerivAt f L (coordExp y₀)) (hf0 : f (coordExp y₀) ≠ 0) (d : ι → ℝ) :
    logLinearization f y₀ d =
      Real.log (f (coordExp y₀)) +
        (1 / f (coordExp y₀)) * ((fun i ↦ coordExp y₀ i * L (Pi.single i 1)) ⬝ᵥ d) := by
  rw [logLinearization_def, logTransform_apply, fderiv_logTransform_eq_dotProduct hf hf0]

/-! ### Derivatives and Linearizations of Monomials and Posynomials -/

/-- Continuous linear functional `d ↦ a ⬝ᵥ d` on `ι → ℝ`. -/
@[expose]
noncomputable def dotProductCLM (a : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, a i • ContinuousLinearMap.proj i

/-- Definitional unfolding of `Optimization.dotProductCLM`. -/
lemma dotProductCLM_def (a : ι → ℝ) :
    dotProductCLM a = ∑ i : ι, a i • ContinuousLinearMap.proj i := rfl

@[simp, grind =]
lemma dotProductCLM_apply (a d : ι → ℝ) : dotProductCLM a d = a ⬝ᵥ d := by
  simp [dotProductCLM, dotProduct]

/-- Fréchet derivative of a log-transformed monomial `log (m (coordExp y))` is `d ↦ m.exp ⬝ᵥ d`. -/
theorem Monomial.hasFDerivAt_log_eval_coordExp (m : Monomial ι) (y : ι → ℝ) :
    HasFDerivAt (logTransform m.eval) (dotProductCLM m.exp) y := by
  have heq : logTransform m.eval = fun z ↦ dotProductCLM m.exp z + Real.log m.coeff := by
    ext z
    simp [logTransform_apply, Monomial.log_eval_coordExp]
  rw [heq]
  exact (dotProductCLM m.exp).hasFDerivAt.add_const (Real.log m.coeff)

/-- Explicit `fderiv` of a log-transformed monomial. -/
theorem Monomial.fderiv_log_eval_coordExp (m : Monomial ι) (y d : ι → ℝ) :
    fderiv ℝ (logTransform m.eval) y d = m.exp ⬝ᵥ d := by
  rw [(m.hasFDerivAt_log_eval_coordExp y).fderiv, dotProductCLM_apply]

/-- **Exactness of log-space linearization on monomials**:
`logLinearization m.eval y₀ d = Real.log (m.eval (coordExp (y₀ + d)))` for every `d`. -/
theorem Monomial.logLinearization_eq (m : Monomial ι) (y₀ d : ι → ℝ) :
    logLinearization m.eval y₀ d = Real.log (m.eval (coordExp (y₀ + d))) := by
  rw [logLinearization_def, logTransform_apply, m.fderiv_log_eval_coordExp,
    m.log_eval_coordExp, m.log_eval_coordExp, dotProduct_add]
  ring

/-- Fréchet derivative of a log-transformed posynomial `y ↦ log (p (coordExp y))` at `y₀` is the
softmax-weighted convex combination of the monomial exponent vectors. -/
theorem Posynomial.hasFDerivAt_log_eval_coordExp {κ : Type*} [Fintype κ] [Nonempty κ]
    (p : Posynomial ι κ) (y₀ : ι → ℝ) :
    HasFDerivAt (logTransform p.eval)
      (∑ k : κ, ((p.terms k).eval (coordExp y₀) / p.eval (coordExp y₀)) •
        dotProductCLM (p.terms k).exp) y₀ := by
  have hterm (k : κ) :
      HasFDerivAt (fun z ↦ (p.terms k).eval (coordExp z))
        (((p.terms k).eval (coordExp y₀)) • dotProductCLM (p.terms k).exp) y₀ := by
    have heq : (fun z ↦ (p.terms k).eval (coordExp z)) =
        fun z ↦ Real.exp (dotProductCLM (p.terms k).exp z + Real.log (p.terms k).coeff) := by
      ext z
      simp [Monomial.eval_coordExp]
    rw [heq]
    have hlin : HasFDerivAt (fun z ↦ dotProductCLM (p.terms k).exp z + Real.log (p.terms k).coeff)
        (dotProductCLM (p.terms k).exp) y₀ :=
      (dotProductCLM (p.terms k).exp).hasFDerivAt.add_const _
    have hexp := (Real.hasDerivAt_exp _).hasFDerivAt.comp y₀ hlin
    have hmap : ContinuousLinearMap.toSpanSingleton ℝ
          (Real.exp (dotProductCLM (p.terms k).exp y₀ + Real.log (p.terms k).coeff)) ∘L
          dotProductCLM (p.terms k).exp =
        ((p.terms k).eval (coordExp y₀)) • dotProductCLM (p.terms k).exp := by
      ext d
      simp [Monomial.eval_coordExp, mul_comm]
    rw [hmap] at hexp
    exact hexp
  have hsum : HasFDerivAt (fun z ↦ p.eval (coordExp z))
      (∑ k : κ, ((p.terms k).eval (coordExp y₀)) • dotProductCLM (p.terms k).exp) y₀ := by
    have heq : (fun z ↦ p.eval (coordExp z)) = fun z ↦ ∑ k : κ, (p.terms k).eval (coordExp z) := by
      ext z
      exact p.eval_def (coordExp z)
    rw [heq]
    exact HasFDerivAt.fun_sum fun k _ ↦ hterm k
  have hp_pos : 0 < p.eval (coordExp y₀) := p.eval_pos (coordExp_mem_positiveOrthant y₀)
  have hlog := (Real.hasDerivAt_log hp_pos.ne').hasFDerivAt.comp y₀ hsum
  have hmap : ContinuousLinearMap.toSpanSingleton ℝ (p.eval (coordExp y₀))⁻¹ ∘L
        (∑ k : κ, ((p.terms k).eval (coordExp y₀)) • dotProductCLM (p.terms k).exp) =
      ∑ k : κ, ((p.terms k).eval (coordExp y₀) / p.eval (coordExp y₀)) •
        dotProductCLM (p.terms k).exp := by
    ext d
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      sum_apply, smul_apply, smul_eq_mul, Finset.sum_mul, div_eq_inv_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hmap] at hlog
  exact hlog

/-- Explicit directional derivative of a log-transformed posynomial at `y₀`. -/
theorem Posynomial.fderiv_log_eval_coordExp {κ : Type*} [Fintype κ] [Nonempty κ]
    (p : Posynomial ι κ) (y₀ d : ι → ℝ) :
    fderiv ℝ (logTransform p.eval) y₀ d =
      ∑ k : κ, ((p.terms k).eval (coordExp y₀) / p.eval (coordExp y₀)) *
        ((p.terms k).exp ⬝ᵥ d) := by
  rw [(p.hasFDerivAt_log_eval_coordExp y₀).fderiv]
  simp

/-- Explicit softmax-weighted formula for `logLinearization p.eval y₀ d`. -/
theorem Posynomial.logLinearization_eq_sum_softmax {κ : Type*} [Fintype κ] [Nonempty κ]
    (p : Posynomial ι κ) (y₀ d : ι → ℝ) :
    logLinearization p.eval y₀ d =
      Real.log (p.eval (coordExp y₀)) +
        ∑ k : κ, ((p.terms k).eval (coordExp y₀) / p.eval (coordExp y₀)) *
          ((p.terms k).exp ⬝ᵥ d) := by
  rw [logLinearization_def, logTransform_apply, p.fderiv_log_eval_coordExp]

/-- **Global tangent lower bound for transformed posynomials**:
for every nonempty finite `κ` and every displacement `d : ι → ℝ`, the first-order log-space
linearization globally under-approximates the exact log-transformed posynomial:
`logLinearization p.eval y₀ d ≤ Real.log (p.eval (coordExp (y₀ + d)))`. -/
theorem Posynomial.logLinearization_le_log_eval_coordExp {κ : Type*} [Fintype κ] [Nonempty κ]
    (p : Posynomial ι κ) (y₀ d : ι → ℝ) :
    logLinearization p.eval y₀ d ≤ Real.log (p.eval (coordExp (y₀ + d))) := by
  rw [p.logLinearization_eq_sum_softmax]
  have hp0 : 0 < p.eval (coordExp y₀) := p.eval_pos (coordExp_mem_positiveOrthant y₀)
  have hp1 : 0 < p.eval (coordExp (y₀ + d)) := p.eval_pos (coordExp_mem_positiveOrthant (y₀ + d))
  set w : κ → ℝ := fun k ↦ (p.terms k).eval (coordExp y₀) / p.eval (coordExp y₀)
  set a : κ → ℝ := fun k ↦ (p.terms k).exp ⬝ᵥ d
  have hw_nonneg : ∀ k : κ, 0 ≤ w k := fun k ↦
    div_nonneg ((p.terms k).eval_pos (coordExp_mem_positiveOrthant y₀)).le hp0.le
  have hw_sum : ∑ k : κ, w k = 1 := by
    simp only [w, ← Finset.sum_div, ← Posynomial.eval_def]
    exact div_self hp0.ne'
  have hratio : p.eval (coordExp (y₀ + d)) / p.eval (coordExp y₀) =
      ∑ k : κ, w k * Real.exp (a k) := by
    rw [Posynomial.eval_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [w, a, Monomial.eval_coordExp, dotProduct_add, Real.exp_add]
    ring
  have hjensen : Real.exp (∑ k : κ, w k * a k) ≤ ∑ k : κ, w k * Real.exp (a k) := by
    simpa only [smul_eq_mul] using
      convexOn_exp.map_sum_le (t := Finset.univ) (fun k _ ↦ hw_nonneg k) hw_sum
        (fun k _ ↦ Set.mem_univ (a k))
  rw [← hratio] at hjensen
  have hlog : ∑ k : κ, w k * a k ≤
      Real.log (p.eval (coordExp (y₀ + d)) / p.eval (coordExp y₀)) := by
    rwa [← Real.exp_le_exp, Real.exp_log (div_pos hp1 hp0)]
  rw [Real.log_div hp1.ne' hp0.ne'] at hlog
  linarith

/-- **Feasibility relaxation inclusion**: any step `d` satisfying the exact posynomial constraint
`Real.log (p.eval (coordExp (y₀ + d))) ≤ 0` automatically satisfies its linearized constraint
`logLinearization p.eval y₀ d ≤ 0`. -/
theorem Posynomial.logLinearization_le_zero_of_log_eval_le_zero {κ : Type*} [Fintype κ]
    [Nonempty κ] (p : Posynomial ι κ) {y₀ d : ι → ℝ}
    (h : Real.log (p.eval (coordExp (y₀ + d))) ≤ 0) :
    logLinearization p.eval y₀ d ≤ 0 :=
  (p.logLinearization_le_log_eval_coordExp y₀ d).trans h

end FiniteCalculus

/-! ### Concrete `Fin 2` Linearization Overshoot Witness -/

/-- Concrete `Fin 2` witness demonstrating that linearizing a posynomial constraint can overshoot
the exact feasible region: for $p(x_0, x_1) = \tfrac{1}{2} x_0 + \tfrac{1}{2} x_1$ at $y_0 = 0$
and step $d = (1, -1)$, the linearized constraint holds with equality (`logLinearization = 0`)
while the true posynomial violates the constraint (`Real.log (p (coordExp (y₀ + d))) > 0`, since
$\cosh(1) > 1$). -/
theorem exists_posynomial_linearization_overshoot_fin2 :
    ∃ (p : Posynomial (Fin 2) (Fin 2)) (y₀ d : Fin 2 → ℝ),
      logLinearization p.eval y₀ d = 0 ∧
      0 < Real.log (p.eval (coordExp (y₀ + d))) := by
  let p : Posynomial (Fin 2) (Fin 2) :=
    ⟨![⟨1 / 2, by norm_num, ![1, 0]⟩, ⟨1 / 2, by norm_num, ![0, 1]⟩]⟩
  let y₀ : Fin 2 → ℝ := 0
  let d : Fin 2 → ℝ := ![1, -1]
  refine ⟨p, y₀, d, ?_, ?_⟩
  · rw [p.logLinearization_eq_sum_softmax]
    have h0 : p.eval (coordExp y₀) = 1 := by
      simp only [p, y₀, Posynomial.eval_coordExp, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, dotProduct_zero, zero_add]
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
    have ht0 : (p.terms 0).eval (coordExp y₀) = 1 / 2 := by
      simp only [p, y₀, Monomial.eval_coordExp, Matrix.cons_val_zero, dotProduct_zero, zero_add]
      exact Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)
    have ht1 : (p.terms 1).eval (coordExp y₀) = 1 / 2 := by
      simp only [p, y₀, Monomial.eval_coordExp, Matrix.cons_val_one, dotProduct_zero, zero_add]
      exact Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)
    rw [h0, Real.log_one, zero_add, Fin.sum_univ_two, ht0, ht1]
    simp [p, d, dotProduct, Fin.sum_univ_two]
  · rw [Real.log_pos_iff (p.eval_pos (coordExp_mem_positiveOrthant (y₀ + d))).le]
    have hval : p.eval (coordExp (y₀ + d)) = (Real.exp 1 + Real.exp (-1)) / 2 := by
      simp only [p, y₀, zero_add, Posynomial.eval_coordExp, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, d]
      rw [show (1 : ℝ) * 1 + 0 * (-1) + Real.log (1 / 2) = 1 + Real.log (1 / 2) by ring,
        show (0 : ℝ) * 1 + 1 * (-1) + Real.log (1 / 2) = (-1) + Real.log (1 / 2) by ring,
        Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    rw [hval]
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq : 0 < (Real.exp 1 - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith

end Optimization
