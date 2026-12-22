module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Classical Divergence-Form Variational Euler–Lagrange Equations

Reusable infrastructure on `EuclideanSpace ℝ (Fin n)` (`namespace DirectionalCaccioppoli`) for
second-order variational partial differential equations in divergence form,
`∑ᵢ ∂ᵢ ((∇ f (∇ u))ᵢ)(x) = 0`, arising as Euler–Lagrange equations of gradient functionals
`∫ f (∇ u)`.

## Main declarations

* `DirectionalCaccioppoli.variationalDivOp`: classical divergence-form variational operator
  `∑ i, fderiv ℝ (fun y ↦ (∇ f (∇ u y)) i) x (EuclideanSpace.single i 1)`.
* `DirectionalCaccioppoli.variationalDivOp_def`, `DirectionalCaccioppoli.variationalDivOp_apply`,
  `DirectionalCaccioppoli.variationalDivOp_neg`,
  `DirectionalCaccioppoli.variationalDivOp_add_const`,
  `DirectionalCaccioppoli.variationalDivOp_add_const_right`,
  `DirectionalCaccioppoli.variationalDivOp_const_smul`,
  `DirectionalCaccioppoli.variationalDivOp_eq_sum_hessian`: algebraic identities and
  double-Hessian expansion.
* `DirectionalCaccioppoli.IsWeakVariationalSolution`,
  `DirectionalCaccioppoli.hasDerivAt_integral_lagrangian`,
  `DirectionalCaccioppoli.isWeakVariationalSolution_iff_forall_deriv_integral_eq_zero`,
  `DirectionalCaccioppoli.integral_inner_gradient_lagrangian_eq_neg_integral_variationalDivOp`,
  `DirectionalCaccioppoli.isWeakVariationalSolution_iff_variationalDivOp_eq_zero`: first-variation
  characterization and weak-classical equivalence for `C²` Lagrangians and solutions.
* `DirectionalCaccioppoli.gradient_comp_linearEquiv`,
  `DirectionalCaccioppoli.gradient_comp_linearEquiv_adjoint`,
  `DirectionalCaccioppoli.fderiv_fderiv_comp_linearEquiv_adjoint`,
  `DirectionalCaccioppoli.variationalDivOp_comp_linearEquiv`,
  `DirectionalCaccioppoli.isWeakVariationalSolution_comp_linearEquiv`,
  `DirectionalCaccioppoli.directionalDerivative`,
  `DirectionalCaccioppoli.directionalDerivative_def`,
  `DirectionalCaccioppoli.directionalDerivative_apply`,
  `DirectionalCaccioppoli.directionalDerivative_comp_linearEquiv`,
  `DirectionalCaccioppoli.gradient_directionalDerivative_comp_linearEquiv`: covariance under linear
  coordinate changes `T` paired with `A = (T⁻¹)†`.
* `DirectionalCaccioppoli.integral_divergence_mul_eq_neg_integral_inner_gradient`: integration by
  parts on `ℝⁿ` against compactly supported `C¹` test functions.
* `DirectionalCaccioppoli.integral_hessian_gradient_partial_eq_zero`,
  `DirectionalCaccioppoli.integral_hessian_gradient_directional_eq_zero`: differentiated weak
  Euler–Lagrange equation `∫ x, D²f(∇ u x)(∇ (∂_v u) x, ∇ ψ x) = 0` for `C²` solutions.

## Source correspondence

Corresponds to Section 1 (`sec:pde-dc-variational-pde`, `def:pde-dc-vpde-weak-el`,
`prop:pde-dc-vpde-first-variation`, `thm:pde-dc-vpde-div-nondiv-equiv`,
`thm:pde-dc-vpde-gl-invariance`, and `thm:pde-dc-vpde-differentiated-weak`) of the companion topic
outline.

## References

* Michael Bildhauer, Martin Fuchs, *Variants of Bernstein's theorem for variational integrals
  with linear and nearly linear growth*, arXiv:2402.11225 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient Pointwise RealInnerProductSpace Topology

namespace DirectionalCaccioppoli

open TauCeti

/-! ### Part 1: Divergence-form operator, first variation, and weak-classical equivalence -/

section VariationalDivOp

variable {n : ℕ}

private theorem gradient_coord_eq_fderiv (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∇ g x) i = fderiv ℝ g x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left (f := g) (x := x) (y := EuclideanSpace.single i 1),
    EuclideanSpace.inner_single_right]; simp

/-- Classical divergence-form variational Euler–Lagrange operator
`∑ᵢ ∂ᵢ ((∇ f (∇ u))ᵢ)(x)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def variationalDivOp (f u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (fun y ↦ (∇ f (∇ u y)) i) x (EuclideanSpace.single i 1)

/-- Function-level unfolding identity for `DirectionalCaccioppoli.variationalDivOp`. -/
theorem variationalDivOp_def (f u : EuclideanSpace ℝ (Fin n) → ℝ) :
    variationalDivOp f u = fun x ↦
      ∑ i : Fin n, fderiv ℝ (fun y ↦ (∇ f (∇ u y)) i) x (EuclideanSpace.single i 1) := by
  ext x; rw [variationalDivOp]

/-- Pointwise evaluation formula for `DirectionalCaccioppoli.variationalDivOp`. -/
@[simp, grind =]
theorem variationalDivOp_apply (f u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    variationalDivOp f u x =
      ∑ i : Fin n, fderiv ℝ (fun y ↦ (∇ f (∇ u y)) i) x (EuclideanSpace.single i 1) := by
  rw [variationalDivOp]

/-- Negating the Lagrangian `f` negates `DirectionalCaccioppoli.variationalDivOp f u x`. -/
theorem variationalDivOp_neg (f u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    variationalDivOp (-f) u x = -variationalDivOp f u x := by
  simp only [variationalDivOp_apply, gradient_neg, PiLp.neg_apply, fderiv_fun_neg,
    neg_apply, Finset.sum_neg_distrib]

/-- Adding a constant to the Lagrangian `f` leaves `DirectionalCaccioppoli.variationalDivOp f u x`
unchanged. -/
theorem variationalDivOp_add_const (f u : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    variationalDivOp (fun p ↦ f p + c) u x = variationalDivOp f u x := by
  have hgrad : (fun p ↦ ∇ (fun q ↦ f q + c) p) = ∇ f := by
    ext p i; simp [gradient, fderiv_add_const]
  simp only [variationalDivOp_apply, hgrad]

/-- Adding a constant to `u` leaves `DirectionalCaccioppoli.variationalDivOp f u x` unchanged. -/
theorem variationalDivOp_add_const_right (f u : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    variationalDivOp f (fun y ↦ u y + c) x = variationalDivOp f u x := by
  have hgrad : (fun y ↦ ∇ (fun z ↦ u z + c) y) = ∇ u := by
    ext y i; simp [gradient, fderiv_add_const]
  simp only [variationalDivOp_apply, hgrad]

/-- Scaling the Lagrangian `f` by `c : ℝ` scales `DirectionalCaccioppoli.variationalDivOp f u x`
by `c`. -/
theorem variationalDivOp_const_smul (c : ℝ) (f u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    variationalDivOp (c • f) u x = c * variationalDivOp f u x := by
  simp only [variationalDivOp_apply, gradient_const_smul, conj_trivial, PiLp.smul_apply]
  have hterm : ∀ i : Fin n, fderiv ℝ (fun y ↦ c • (∇ f (∇ u y)) i) x (EuclideanSpace.single i 1) =
      c * fderiv ℝ (fun y ↦ (∇ f (∇ u y)) i) x (EuclideanSpace.single i 1) := fun i ↦ by
    have hfun : (fun y ↦ c • (∇ f (∇ u y)) i) = c • fun y ↦ (∇ f (∇ u y)) i := rfl
    rw [hfun, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]
  simp_rw [hterm, Finset.mul_sum]

/-- Double-Hessian expansion of `DirectionalCaccioppoli.variationalDivOp` for `C²` functions `f`
and `u`: `variationalDivOp f u x = ∑ i, ∑ j, D²f(∇ u x)(eᵢ, eⱼ) * D²u(x)(eᵢ, eⱼ)`. -/
theorem variationalDivOp_eq_sum_hessian {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin n)) :
    variationalDivOp f u x =
      ∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fderiv ℝ f) (∇ u x) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [variationalDivOp_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (fun y ↦ (∇ f (∇ u y)) i) =
      (fun p ↦ fderiv ℝ f p (EuclideanSpace.single i 1)) ∘ ∇ u :=
    funext fun y ↦ gradient_coord_eq_fderiv f (∇ u y) i
  have hf_deriv : HasFDerivAt (fun p ↦ fderiv ℝ f p (EuclideanSpace.single i 1))
      ((fderiv ℝ (fderiv ℝ f) (∇ u x)).flip (EuclideanSpace.single i 1)) (∇ u x) :=
    hf.contDiffAt.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)
  have hu_grad_diff : DifferentiableAt ℝ (∇ u) x :=
    (hu.gradient_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hcomp : fderiv ℝ (fun y ↦ (∇ f (∇ u y)) i) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ f) (∇ u x) (fderiv ℝ (∇ u) x (EuclideanSpace.single i 1))
        (EuclideanSpace.single i 1) := by
    rw [hcoord, (hf_deriv.comp x hu_grad_diff.hasFDerivAt).fderiv]; simp
  have hv_decomp : fderiv ℝ (∇ u) x (EuclideanSpace.single i 1) =
      ∑ j : Fin n, (fderiv ℝ (∇ u) x (EuclideanSpace.single i 1)) j •
        EuclideanSpace.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  have hv_coord : ∀ j : Fin n, (fderiv ℝ (∇ u) x (EuclideanSpace.single i 1)) j =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun j ↦ by
    have hproj : HasFDerivAt (fun y ↦ (∇ u y) j)
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ (∇ u) x)) x :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x
        hu_grad_diff.hasFDerivAt
    have h1 : (fderiv ℝ (∇ u) x (EuclideanSpace.single i 1)) j =
        fderiv ℝ (fun y ↦ (∇ u y) j) x (EuclideanSpace.single i 1) := by rw [hproj.fderiv]; rfl
    have h2 : (fun y ↦ (∇ u y) j) = fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) :=
      funext fun y ↦ gradient_coord_eq_fderiv u y j
    rw [h1, h2, (hu.contDiffAt.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)).fderiv]
    simp
  rw [hcomp]; conv_lhs => rw [hv_decomp, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, hv_coord j, mul_comm,
    (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1)]

private theorem continuous_variationalDivOp {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u) :
    Continuous (variationalDivOp f u) := by
  have heq : variationalDivOp f u = fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
      fderiv ℝ (fderiv ℝ f) (∇ u x) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    funext (variationalDivOp_eq_sum_hessian hf hu)
  rw [heq]
  have hterm : ∀ i j : Fin n, Continuous (fun x ↦
      fderiv ℝ (fderiv ℝ f) (∇ u x) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) := fun i j ↦ by
    have hfd2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
    have hud2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
      (hu.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
    exact (((hfd2.comp (hu.continuous_gradient two_ne_zero)).clm_apply continuous_const).clm_apply
      continuous_const).mul ((hud2.clm_apply continuous_const).clm_apply continuous_const)
  have hrow : ∀ i : Fin n, Continuous (fun x ↦ ∑ j : Fin n,
      fderiv ℝ (fderiv ℝ f) (∇ u x) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) := fun i ↦ by
    have hfin : ∀ s : Finset (Fin n), Continuous (fun x ↦ ∑ j ∈ s,
        fderiv ℝ (fderiv ℝ f) (∇ u x) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert j s hj ih => simp_rw [Finset.sum_insert hj]; exact (hterm i j).add ih
    exact hfin Finset.univ
  have hfin : ∀ s : Finset (Fin n), Continuous (fun x ↦ ∑ i ∈ s, ∑ j : Fin n,
      fderiv ℝ (fderiv ℝ f) (∇ u x) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert i s hj ih => simp_rw [Finset.sum_insert hj]; exact (hrow i).add ih
  exact hfin Finset.univ

/-- Weak solution predicate for `div[Df(∇ u)] = 0` on `EuclideanSpace ℝ (Fin n)`:
`∫ x, ⟪∇ f (∇ u x), ∇ φ x⟫_ℝ = 0` for every compactly supported `C¹` test function `φ`. -/
def IsWeakVariationalSolution (f u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    ∫ x, ⟪∇ f (∇ u x), ∇ φ x⟫_ℝ = 0

/-- Unfolding lemma for `DirectionalCaccioppoli.IsWeakVariationalSolution`. -/
theorem isWeakVariationalSolution_def (f u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsWeakVariationalSolution f u ↔
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, ⟪∇ f (∇ u x), ∇ φ x⟫_ℝ = 0 := Iff.rfl

private theorem exists_max_norm_on_prod {α E : Type*} [TopologicalSpace α]
    [SeminormedAddCommGroup E] {s : Set α} (hs : IsCompact s) (hne : s.Nonempty)
    (g : α → E) (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ s, ‖g a‖ ≤ M := by
  obtain ⟨a₀, _, ha₀⟩ := hs.exists_isMaxOn hne hg.norm.continuousOn
  exact ⟨‖g a₀‖, norm_nonneg _, fun a ha ↦ ha₀ ha⟩

private theorem exists_bound_lagrangian_variation
    {f u φ : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u)
    (hφ : ContDiff ℝ 1 φ) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Metric.closedBall (0 : ℝ) 1,
      ∀ x ∈ closure Ω, ‖∇ f (∇ u x + t • ∇ φ x)‖ ≤ M := by
  by_cases hne : (closure Ω).Nonempty
  · have hK_cpct : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ closure Ω) :=
      (isCompact_closedBall (0 : ℝ) 1).prod hΩ_bdd.isCompact_closure
    have hgrad_u : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ∇ u q.2) :=
      (hu.continuous_gradient one_ne_zero).comp continuous_snd
    have hgrad_φ : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ∇ φ q.2) :=
      (hφ.continuous_gradient one_ne_zero).comp continuous_snd
    have harg : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ∇ u q.2 + q.1 • ∇ φ q.2) :=
      hgrad_u.add (continuous_fst.smul hgrad_φ)
    obtain ⟨M, hM0, hmax⟩ := exists_max_norm_on_prod hK_cpct
      ⟨(0, hne.some), Metric.mem_closedBall_self zero_le_one, hne.some_mem⟩
      (fun q ↦ ∇ f (∇ u q.2 + q.1 • ∇ φ q.2))
      ((hf.continuous_gradient one_ne_zero).comp harg)
    exact ⟨M, hM0, fun t ht x hx ↦ hmax (t, x) (Set.mk_mem_prod ht hx)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun _ _ x hx ↦ by simp [hne] at hx⟩

private theorem hasDerivAt_lagrangian_pointwise
    {f u φ : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (∇ u x + s • ∇ φ x))
      ⟪∇ f (∇ u x + t • ∇ φ x), ∇ φ x⟫_ℝ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ ∇ u x + s • ∇ φ x) (∇ φ x) t := by
    simpa using ((hasDerivAt_id t).smul_const (∇ φ x)).const_add (∇ u x)
  have hfd : HasDerivAt (fun s : ℝ ↦ f (∇ u x + s • ∇ φ x))
      (fderiv ℝ f (∇ u x + t • ∇ φ x) (∇ φ x)) t :=
    (hf.differentiable one_ne_zero (∇ u x + t • ∇ φ x)).hasFDerivAt.comp_hasDerivAt t hline
  exact (inner_gradient_left (f := f) (x := ∇ u x + t • ∇ φ x) (y := ∇ φ x)).symm ▸ hfd

/-- First-variation formula for the gradient functional `t ↦ ∫ x in Ω, f (∇ u x + t • ∇ φ x)` at
`t = 0` for a bounded measurable set `Ω` and a `C¹` function `φ` with compact support contained
in `Ω`. -/
theorem hasDerivAt_integral_lagrangian
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) (hsupp_sub : tsupport φ ⊆ Ω) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in Ω, f (∇ u x + t • ∇ φ x))
      (∫ x, ⟪∇ f (∇ u x), ∇ φ x⟫_ℝ) 0 := by
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ f (∇ u x + t • ∇ φ x)
  let F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ ⟪∇ f (∇ u x + t • ∇ φ x), ∇ φ x⟫_ℝ
  have hgrad_u : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ∇ u q.2) :=
    (hu.continuous_gradient one_ne_zero).comp continuous_snd
  have hgrad_φ : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ∇ φ q.2) :=
    (hφ.continuous_gradient one_ne_zero).comp continuous_snd
  have harg : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ∇ u q.2 + q.1 • ∇ φ q.2) :=
    hgrad_u.add (continuous_fst.smul hgrad_φ)
  have hF_cont : Continuous (Function.uncurry F) := hf.continuous.comp harg
  have hF'_cont : Continuous (Function.uncurry F') :=
    Continuous.inner ((hf.continuous_gradient one_ne_zero).comp harg) hgrad_φ
  obtain ⟨M, hM⟩ := exists_bound_lagrangian_variation hf hu hφ hΩ_bdd
  have hbound_supp : HasCompactSupport (fun x ↦ M * ‖∇ φ x‖) :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp.gradient.isCompact fun x hx ↦
      subset_tsupport (∇ φ) fun h0 ↦ hx (by simp [h0])
  have hbound_int : IntegrableOn (fun x ↦ M * ‖∇ φ x‖) Ω :=
    ((continuous_const.mul
      (hφ.continuous_gradient one_ne_zero).norm).integrable_of_hasCompactSupport
      hbound_supp).integrableOn
  have hF0_eq : F 0 = fun x ↦ f (∇ u x) := by ext x; simp [F]
  have hF0_int : IntegrableOn (F 0) Ω := by
    rw [hF0_eq]
    exact ((hf.continuous.comp
      (hu.continuous_gradient one_ne_zero)).continuousOn.integrableOn_compact
      hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (volume.restrict Ω) :=
    Eventually.of_forall fun t ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict Ω) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂(volume.restrict Ω),
      ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t x‖ ≤ M * ‖∇ φ x‖ :=
    (ae_restrict_iff' hΩ_meas).mpr (Eventually.of_forall fun x hx t ht ↦
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (hM.2 t (Metric.ball_subset_closedBall ht) x (subset_closure hx)) (norm_nonneg _)))
  have h_diff : ∀ᵐ x ∂(volume.restrict Ω),
      ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (F · x) (F' t x) t :=
    Eventually.of_forall fun x t _ ↦ hasDerivAt_lagrangian_pointwise hf x t
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF0_int hF'_meas h_bound hbound_int h_diff).2
  have hint_eq : (∫ x in Ω, F' 0 x) = ∫ x, ⟪∇ f (∇ u x), ∇ φ x⟫_ℝ := by
    have h0 : ∀ x, F' 0 x = ⟪∇ f (∇ u x), ∇ φ x⟫_ℝ := fun x ↦ by simp [F']
    simp_rw [h0]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hgrad0 : ∇ φ x = 0 := gradient_of_notMem_tsupport fun h ↦ hx (hsupp_sub h)
      simp [hgrad0]
  exact hint_eq ▸ hderiv

/-- First-variation characterization: `u` is a weak solution of `div[Df(∇ u)] = 0` iff the
first variation of `∫_Ω f(∇ u + t ∇ φ)` at `t = 0` vanishes for every bounded open set `Ω` and
every `φ ∈ C¹_c(Ω)`. -/
theorem isWeakVariationalSolution_iff_forall_deriv_integral_eq_zero
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u) :
    IsWeakVariationalSolution f u ↔
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))), IsOpen Ω → Bornology.IsBounded Ω →
        ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ Ω → deriv (fun t : ℝ ↦ ∫ x in Ω, f (∇ u x + t • ∇ φ x)) 0 = 0 := by
  constructor
  · intro hweak Ω hΩ hΩ_bdd φ hφ hφ_supp hsupp
    rw [(hasDerivAt_integral_lagrangian hf hu hΩ.measurableSet hΩ_bdd hφ hφ_supp hsupp).deriv]
    exact hweak φ hφ hφ_supp
  · intro hderiv φ hφ hφ_supp
    obtain ⟨R₀, hR₀⟩ := hφ_supp.isCompact.isBounded.subset_ball 0
    let R : ℝ := max R₀ 1
    have hsupp : tsupport φ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R :=
      hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
    have hd := (hasDerivAt_integral_lagrangian hf hu measurableSet_ball
      (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R))
      hφ hφ_supp hsupp).deriv
    rw [← hd]
    exact hderiv (Metric.ball 0 R) Metric.isOpen_ball Metric.isBounded_ball φ hφ hφ_supp hsupp

end VariationalDivOp

/-! ### Part 2: Linear coordinate transformation invariance -/

section LinearTransformInvariance

variable {n : ℕ}

private noncomputable def adjointLinearEquiv
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    T.symm.toContinuousLinearMap.adjoint T.toContinuousLinearMap.adjoint
    (ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (fun z ↦ ⟪x, z⟫_ℝ) (T.apply_symm_apply y))
    (ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (fun z ↦ ⟪x, z⟫_ℝ) (T.symm_apply_apply y))

private theorem fderiv_fderiv_comp_continuousLinearEquiv {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] F) (g : F → G) (x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ g (e y))) x v w = fderiv ℝ (fderiv ℝ g) (e x) (e v) (e w) := by
  let Ψ : (F →L[ℝ] G) ≃L[ℝ] (E →L[ℝ] G) :=
    { toFun := fun M ↦ M.comp (e : E →L[ℝ] F), invFun := fun N ↦ N.comp (e.symm : F →L[ℝ] E),
      left_inv := fun M ↦ by ext z; simp, right_inv := fun N ↦ by ext z; simp,
      map_add' := fun M N ↦ by ext z; simp, map_smul' := fun c M ↦ by ext z; simp,
      continuous_toFun := ((ContinuousLinearMap.compL ℝ E F G).flip (e : E →L[ℝ] F)).continuous,
      continuous_invFun :=
        ((ContinuousLinearMap.compL ℝ F E G).flip (e.symm : F →L[ℝ] E)).continuous }
  have h1 : (fderiv ℝ fun y ↦ g (e y)) = Ψ ∘ (fderiv ℝ g) ∘ e := by
    ext y z; change fderiv ℝ (g ∘ e) y z = (fderiv ℝ g (e y)).comp (e : E →L[ℝ] F) z
    rw [e.comp_right_fderiv]
  rw [h1, Ψ.comp_fderiv, e.comp_right_fderiv]; rfl

/-- Gradient transformation rule under right composition by a continuous linear equivalence `T`:
`∇ (fun y ↦ u (T y)) x = T† (∇ u (T x))`. -/
theorem gradient_comp_linearEquiv
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y ↦ u (T y)) x = T.toContinuousLinearMap.adjoint (∇ u (T x)) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, ContinuousLinearMap.adjoint_inner_left, inner_gradient_left]
  change fderiv ℝ (u ∘ T) x v = fderiv ℝ u (T x) (T v); rw [T.comp_right_fderiv]; rfl

/-- Gradient transformation rule under right composition by `A = (T⁻¹)†`:
`∇ (fun q ↦ f (A q)) p = T⁻¹ (∇ f (A p))`. -/
theorem gradient_comp_linearEquiv_adjoint
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun q ↦ f (T.symm.toContinuousLinearMap.adjoint q)) p =
      T.symm (∇ f (T.symm.toContinuousLinearMap.adjoint p)) := by
  let eA := adjointLinearEquiv T
  have heA : ∀ z, eA z = T.symm.toContinuousLinearMap.adjoint z := fun _ ↦ rfl
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gradient_left]; change fderiv ℝ (f ∘ eA) p w = _; rw [eA.comp_right_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, heA,
    ← inner_gradient_left, ContinuousLinearMap.adjoint_inner_right]

/-- Second derivative transformation rule under right composition by `A = (T⁻¹)†`:
`D²(f ∘ A)(p)(v, w) = D²f(A p)(A v, A w)`. -/
theorem fderiv_fderiv_comp_linearEquiv_adjoint
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun q ↦ f (T.symm.toContinuousLinearMap.adjoint q))) p v w =
      fderiv ℝ (fderiv ℝ f) (T.symm.toContinuousLinearMap.adjoint p)
        (T.symm.toContinuousLinearMap.adjoint v)
        (T.symm.toContinuousLinearMap.adjoint w) :=
  fderiv_fderiv_comp_continuousLinearEquiv (adjointLinearEquiv T) f p v w

/-- Coordinate invariance of `DirectionalCaccioppoli.variationalDivOp`: for a linear equivalence
`T` and `A = (T⁻¹)†`, `variationalDivOp (f ∘ A) (u ∘ T) x = variationalDivOp f u (T x)`. -/
theorem variationalDivOp_comp_linearEquiv
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin n)) :
    variationalDivOp (fun p ↦ f (T.symm.toContinuousLinearMap.adjoint p))
      (fun y ↦ u (T y)) x = variationalDivOp f u (T x) := by
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    T.symm.toContinuousLinearMap.adjoint
  have hfA : ContDiff ℝ 2 (fun p ↦ f (A p)) := hf.comp A.contDiff
  have huT : ContDiff ℝ 2 (fun y ↦ u (T y)) := hu.comp T.contDiff
  rw [variationalDivOp_eq_sum_hessian hfA huT x, variationalDivOp_eq_sum_hessian hf hu (T x)]
  have hgrad_u : A (∇ (fun y ↦ u (T y)) x) = ∇ u (T x) := by
    rw [gradient_comp_linearEquiv]; exact (adjointLinearEquiv T).apply_symm_apply (∇ u (T x))
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have hdecomp : ∀ v : EuclideanSpace ℝ (Fin n), v = ∑ k : Fin n, ⟪e k, v⟫_ℝ • e k := fun v ↦ by
    ext m; simp [e, Pi.single_apply, EuclideanSpace.inner_single_left]
  have hsum_T : ∀ k : Fin n, (∑ i : Fin n, ⟪e k, A (e i)⟫_ℝ • T (e i)) = e k := fun k ↦ by
    have hcoeff : ∀ i : Fin n, ⟪e k, A (e i)⟫_ℝ = (T.symm (e k)) i := fun i ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact (EuclideanSpace.inner_single_right i (1 : ℝ) (T.symm (e k))).trans (by simp)
    calc (∑ i : Fin n, ⟪e k, A (e i)⟫_ℝ • T (e i))
        = ∑ i : Fin n, (T.symm (e k)) i • T (e i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]
      _ = T (∑ i : Fin n, (T.symm (e k)) i • e i) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (T.map_smul _ _).symm
      _ = e k := by
          have hvec : (∑ i : Fin n, (T.symm (e k)) i • e i) = T.symm (e k) := by
            ext m; simp [e, Pi.single_apply]
          rw [hvec, T.apply_symm_apply]
  let Hf := fderiv ℝ (fderiv ℝ f) (∇ u (T x))
  let Hu := fderiv ℝ (fderiv ℝ u) (T x)
  have hbilin_f : ∀ a b : EuclideanSpace ℝ (Fin n),
      Hf a b = ∑ k : Fin n, ∑ l : Fin n, ⟪e k, a⟫_ℝ * ⟪e l, b⟫_ℝ * Hf (e k) (e l) := fun a b ↦ by
    conv_lhs => rw [hdecomp a, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul]; conv_lhs => rw [hdecomp b, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [map_smul, smul_eq_mul]; ring
  have hterm : ∀ i j : Fin n,
      fderiv ℝ (fderiv ℝ (fun p ↦ f (A p))) (∇ (fun y ↦ u (T y)) x) (e i) (e j) *
        fderiv ℝ (fderiv ℝ (fun y ↦ u (T y))) x (e i) (e j) =
      ∑ k : Fin n, ∑ l : Fin n,
        Hf (e k) (e l) * Hu (⟪e k, A (e i)⟫_ℝ • T (e i)) (⟪e l, A (e j)⟫_ℝ • T (e j)) := by
    intro i j
    rw [fderiv_fderiv_comp_linearEquiv_adjoint, hgrad_u,
      fderiv_fderiv_comp_continuousLinearEquiv T u x (e i) (e j)]
    change Hf (A (e i)) (A (e j)) * Hu (T (e i)) (T (e j)) = _
    rw [hbilin_f (A (e i)) (A (e j)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Hu.map_smul, smul_apply, (Hu (T (e i))).map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hsum_eq : (∑ i : Fin n, ∑ j : Fin n,
      fderiv ℝ (fderiv ℝ (fun p ↦ f (A p))) (∇ (fun y ↦ u (T y)) x) (e i) (e j) *
        fderiv ℝ (fderiv ℝ (fun y ↦ u (T y))) x (e i) (e j)) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        Hf (e k) (e l) * Hu (⟪e k, A (e i)⟫_ℝ • T (e i)) (⟪e l, A (e j)⟫_ℝ • T (e j)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
  rw [hsum_eq, Finset.sum_comm]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hbilin_u : (∑ x_1 : Fin n, ∑ x_2 : Fin n,
      Hf (e k) (e l) * Hu (⟪e k, A (e x_1)⟫_ℝ • T (e x_1)) (⟪e l, A (e x_2)⟫_ℝ • T (e x_2))) =
      Hf (e k) (e l) *
        Hu (∑ x_1 : Fin n, ⟪e k, A (e x_1)⟫_ℝ • T (e x_1))
          (∑ x_2 : Fin n, ⟪e l, A (e x_2)⟫_ℝ • T (e x_2)) := by
    simp only [map_sum, sum_apply, Finset.mul_sum]; exact Finset.sum_comm
  rw [Finset.sum_comm, hbilin_u, hsum_T k, hsum_T l]

/-- Directional derivative `∂_v u(x) = ⟪∇ u(x), v⟫_ℝ` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def directionalDerivative (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (v x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪∇ u x, v⟫_ℝ

/-- Function-level unfolding identity for `DirectionalCaccioppoli.directionalDerivative`. -/
theorem directionalDerivative_def (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    directionalDerivative u v = fun x ↦ ⟪∇ u x, v⟫_ℝ := by
  ext x; rw [directionalDerivative]

/-- Pointwise evaluation formula for `DirectionalCaccioppoli.directionalDerivative`. -/
@[simp, grind =]
theorem directionalDerivative_apply (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (v x : EuclideanSpace ℝ (Fin n)) :
    directionalDerivative u v x = ⟪∇ u x, v⟫_ℝ := by
  rw [directionalDerivative]

/-- Coordinate basis specialization `∂_{eᵢ} u(x) = (∇ u x) i`. -/
theorem directionalDerivative_single (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    directionalDerivative u (EuclideanSpace.single i 1) x = (∇ u x) i := by
  rw [directionalDerivative_apply, EuclideanSpace.inner_single_right]; simp

/-- Directional alignment under linear coordinate transformation `T`:
`∂_w (u ∘ T)(x) = ∂_{T w} u(T x)`. -/
theorem directionalDerivative_comp_linearEquiv
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (w x : EuclideanSpace ℝ (Fin n)) :
    directionalDerivative (fun y ↦ u (T y)) w x = directionalDerivative u (T w) (T x) := by
  rw [directionalDerivative_apply, gradient_comp_linearEquiv,
    ContinuousLinearMap.adjoint_inner_left]; rfl

/-- Gradient transformation of directional derivatives under `T`:
`∇ (∂_w (u ∘ T))(x) = T† (∇ (∂_{T w} u)(T x))`. -/
theorem gradient_directionalDerivative_comp_linearEquiv
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (w x : EuclideanSpace ℝ (Fin n)) :
    ∇ (directionalDerivative (fun y ↦ u (T y)) w) x =
      T.toContinuousLinearMap.adjoint (∇ (directionalDerivative u (T w)) (T x)) := by
  have hfun : directionalDerivative (fun y ↦ u (T y)) w =
      fun y ↦ directionalDerivative u (T w) (T y) :=
    funext (directionalDerivative_comp_linearEquiv T u w)
  rw [hfun]; exact gradient_comp_linearEquiv T (directionalDerivative u (T w)) x

end LinearTransformInvariance

/-! ### Part 3: Integration by parts, weak-classical equivalence, and differentiated weak EL -/

section IntegrationByPartsAndWeakEL

private theorem integral_cube_div_eq_zero {n m : ℕ} (σ : Fin n ≃ Fin (m + 1)) {R : ℝ} (hR : 0 < R)
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hV : ContDiff ℝ 1 V) (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)
    (a b : EuclideanSpace ℝ (Fin n)) (ha : ∀ j, a j = -R) (hb : ∀ j, b j = R) :
    (∫ x in Set.Icc a b,
      (∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) * φ x +
        ⟪V x, ∇ φ x⟫_ℝ) = 0 := by
  let eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).trans
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (m + 1) ↦ ℝ) σ)
  let W : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ V x (σ.symm i) * φ x
  let DW : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun i x ↦ V x (σ.symm i) • fderiv ℝ φ x + φ x • fderiv ℝ (fun y ↦ V y (σ.symm i)) x
  have hW_fderiv : ∀ x ∈ interior (Set.Icc a b) \ (∅ : Set (EuclideanSpace ℝ (Fin n))),
      ∀ i, HasFDerivAt (W i) (DW i x) x := fun x _ i ↦
    (((EuclideanSpace.proj (σ.symm i) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
      hV).differentiable one_ne_zero x).hasFDerivAt.fun_mul
      (hφ.differentiable one_ne_zero x).hasFDerivAt
  have hW_cont : ∀ i, ContinuousOn (W i) (Set.Icc a b) := fun i ↦
    (((EuclideanSpace.proj (σ.symm i) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
      hV).continuous.mul hφ.continuous).continuousOn
  have he_ord : ∀ x y : EuclideanSpace ℝ (Fin n), eL x ≤ eL y ↔ x ≤ y := fun x y ↦ by
    constructor
    · intro h j
      have hj : (eL x) (σ j) ≤ (eL y) (σ j) := h (σ j)
      have hx : (eL x) (σ j) = x.ofLp j :=
        Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) ↦ ℝ) σ (WithLp.ofLp x) j
      have hy : (eL y) (σ j) = y.ofLp j :=
        Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) ↦ ℝ) σ (WithLp.ofLp y) j
      rw [hx, hy] at hj; exact hj
    · intro h i; obtain ⟨j, rfl⟩ := σ.surjective i
      have hj : x.ofLp j ≤ y.ofLp j := h j
      have hx : (eL x) (σ j) = x.ofLp j :=
        Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) ↦ ℝ) σ (WithLp.ofLp x) j
      have hy : (eL y) (σ j) = y.ofLp j :=
        Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) ↦ ℝ) σ (WithLp.ofLp y) j
      rw [hx, hy]; exact hj
  have he_vol : MeasurePreserving eL volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) σ).comp
      (PiLp.volume_preserving_ofLp (Fin n))
  have hle : a ≤ b := fun j ↦ by change a.ofLp j ≤ b.ofLp j; rw [ha j, hb j]; linarith
  have he_single : ∀ i : Fin (m + 1),
      eL.symm (Pi.single i 1) = EuclideanSpace.single (σ.symm i) 1 := fun i ↦ by
    ext j
    have h1 := congrFun (eL.apply_symm_apply (Pi.single i (1 : ℝ))) (σ j)
    have h2 : (eL (eL.symm (Pi.single i (1 : ℝ)))) (σ j) =
        (WithLp.ofLp (eL.symm (Pi.single i (1 : ℝ)))) j :=
      Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) ↦ ℝ) σ
        (WithLp.ofLp (eL.symm (Pi.single i (1 : ℝ)))) j
    rw [h2] at h1; rw [h1]; simp [Pi.single_apply, σ.eq_symm_apply]
  have hdiv_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin (m + 1), DW i x (eL.symm (Pi.single i 1))) =
        (∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) * φ x +
          ⟪V x, ∇ φ x⟫_ℝ := fun x ↦ by
    simp_rw [he_single]
    have hreidx : (∑ i : Fin (m + 1),
        (V x (σ.symm i) * fderiv ℝ φ x (EuclideanSpace.single (σ.symm i) 1) +
          φ x * fderiv ℝ (fun y ↦ V y (σ.symm i)) x (EuclideanSpace.single (σ.symm i) 1))) =
        ∑ j : Fin n,
          (V x j * fderiv ℝ φ x (EuclideanSpace.single j 1) +
            φ x * fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) :=
      Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl
    have hsum1 : (∑ j : Fin n,
        (V x j * fderiv ℝ φ x (EuclideanSpace.single j 1) +
          φ x * fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1))) =
        (∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) * φ x +
          ∑ j : Fin n, V x j * (∇ φ x) j := by
      rw [Finset.sum_add_distrib, Finset.sum_mul, add_comm]; congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [gradient_coord_eq_fderiv]
    have hinner : (∑ j : Fin n, V x j * (∇ φ x) j) = ⟪V x, ∇ φ x⟫_ℝ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    simp only [DW, add_apply, smul_apply, smul_eq_mul]; rw [hreidx, hsum1, hinner]
  have hdiv_sum_cont : Continuous (fun x ↦
      ∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) := by
    have hfin : ∀ s : Finset (Fin n), Continuous (fun x ↦
        ∑ j ∈ s, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          have hVj : ContDiff ℝ 1 (fun y ↦ V y j) :=
            (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hV
          exact ((hVj.continuous_fderiv one_ne_zero).clm_apply continuous_const).add ih
    exact hfin Finset.univ
  have hdiv_cont : Continuous (fun x ↦
      (∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) * φ x +
        ⟪V x, ∇ φ x⟫_ℝ) :=
    (hdiv_sum_cont.mul hφ.continuous).add
      (Continuous.inner hV.continuous (hφ.continuous_gradient one_ne_zero))
  have hcube_eq : Set.Icc a b = eL.symm '' Set.Icc (eL a) (eL b) := by
    ext x; simp only [Set.mem_Icc, Set.mem_image]; constructor
    · intro hx; exact ⟨eL x, ⟨(he_ord a x).mpr hx.1, (he_ord x b).mpr hx.2⟩, eL.symm_apply_apply x⟩
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨(he_ord a _).mp (by simpa using hy1), (he_ord _ b).mp (by simpa using hy2)⟩
  have hcpct : IsCompact (Set.Icc a b) := hcube_eq ▸ isCompact_Icc.image eL.symm.continuous
  have hdiv_thm := integral_divergence_of_hasFDerivAt_off_countable_of_equiv eL he_ord he_vol
    W DW ∅ countable_empty a b hle hW_cont hW_fderiv
    (fun x ↦ (∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) * φ x +
      ⟪V x, ∇ φ x⟫_ℝ)
    (fun x ↦ (hdiv_eq x).symm) (hdiv_cont.continuousOn.integrableOn_compact hcpct)
  rw [hdiv_thm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hface_pt : ∀ (c : ℝ) (hc : |c| = R) (y : Fin m → ℝ),
      W i (eL.symm (Fin.insertNth i c y)) = 0 := fun c hc y ↦ by
    have hx_not_ball : eL.symm (Fin.insertNth i c y) ∉
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := fun hx_ball ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hx_ball
      have hle_norm : |(eL.symm (Fin.insertNth i c y)) (σ.symm i)| ≤
          ‖eL.symm (Fin.insertNth i c y)‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (eL.symm (Fin.insertNth i c y)) (σ.symm i)
      have h1 := congrFun (eL.apply_symm_apply (Fin.insertNth i c y)) i
      have h2 : (eL (eL.symm (Fin.insertNth i c y))) i =
          (WithLp.ofLp (eL.symm (Fin.insertNth i c y))) (σ.symm i) := by
        obtain ⟨j, hj⟩ := σ.surjective i; rw [← hj, σ.symm_apply_apply]
        exact Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) ↦ ℝ) σ
          (WithLp.ofLp (eL.symm (Fin.insertNth (σ j) c y))) j
      have hcoord : (eL.symm (Fin.insertNth i c y)) (σ.symm i) = c := by
        rw [← h2, h1]; simp
      rw [hcoord, hc] at hle_norm; linarith
    have hφ0 : φ (eL.symm (Fin.insertNth i c y)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx_not_ball (hsupp h)
    simp [W, hφ0]
  have hb_val : |(eL b) i| = R := by
    obtain ⟨j, hj⟩ := σ.surjective i; rw [← hj]
    have hval : (eL b) (σ j) = b.ofLp j :=
      Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) ↦ ℝ) σ (WithLp.ofLp b) j
    rw [hval, hb j, abs_of_pos hR]
  have ha_val : |(eL a) i| = R := by
    obtain ⟨j, hj⟩ := σ.surjective i; rw [← hj]
    have hval : (eL a) (σ j) = a.ofLp j :=
      Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) ↦ ℝ) σ (WithLp.ofLp a) j
    rw [hval, ha j, abs_neg, abs_of_pos hR]
  have hb_eq : (∫ x in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
      W i (eL.symm (Fin.insertNth i (eL b i) x))) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ hface_pt (eL b i) hb_val y
  have ha_eq : (∫ x in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
      W i (eL.symm (Fin.insertNth i (eL a i) x))) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ hface_pt (eL a i) ha_val y
  rw [hb_eq, ha_eq, sub_zero]

private theorem integral_add_eq_zero_of_cube {n : ℕ}
    (a b : EuclideanSpace ℝ (Fin n)) (F1 F2 : EuclideanSpace ℝ (Fin n) → ℝ)
    (hF1_int : Integrable F1) (hF2_int : Integrable F2)
    (hcube : (∫ x in Set.Icc a b, F1 x + F2 x) = 0)
    (hcompl : ∀ x ∉ Set.Icc a b, F1 x + F2 x = 0) :
    (∫ x, F1 x) = - ∫ x, F2 x := by
  have hint_all : (∫ x, F1 x + F2 x) = 0 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Set.Icc a b)
      hcompl).symm.trans hcube
  rw [integral_add hF1_int hF2_int] at hint_all
  exact eq_neg_of_add_eq_zero_left hint_all

private theorem integral_divergence_succ_aux {n m : ℕ} (σ : Fin n ≃ Fin (m + 1))
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hV : ContDiff ℝ 1 V) (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    ∫ x, (∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) * φ x =
      - ∫ x, ⟪V x, ∇ φ x⟫_ℝ := by
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isCompact.isBounded.subset_ball 0
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hsupp : tsupport φ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  have hdiv_sum_cont : Continuous (fun x ↦
      ∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) := by
    have hfin : ∀ s : Finset (Fin n), Continuous (fun x ↦
        ∑ j ∈ s, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          have hVj : ContDiff ℝ 1 (fun y ↦ V y j) :=
            (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hV
          exact ((hVj.continuous_fderiv one_ne_zero).clm_apply continuous_const).add ih
    exact hfin Finset.univ
  have hF1_int : Integrable (fun x ↦
      (∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) * φ x) := by
    change Integrable ((fun x ↦
      ∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) * φ)
    exact (hdiv_sum_cont.mul hφ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun x hx ↦
        subset_tsupport φ (right_ne_zero_of_mul hx))
  have hF2_int : Integrable (fun x ↦ ⟪V x, ∇ φ x⟫_ℝ) :=
    (Continuous.inner hV.continuous
      (hφ.continuous_gradient one_ne_zero)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hφ_supp.gradient.isCompact fun x hx ↦
        subset_tsupport (∇ φ) fun h0 ↦ hx (by simp [h0]))
  obtain ⟨a, ha⟩ : ∃ a : EuclideanSpace ℝ (Fin n), ∀ j, a j = -R :=
    ⟨WithLp.toLp 2 (fun _ ↦ -R), fun _ ↦ rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : EuclideanSpace ℝ (Fin n), ∀ j, b j = R :=
    ⟨WithLp.toLp 2 (fun _ ↦ R), fun _ ↦ rfl⟩
  have hcube := integral_cube_div_eq_zero σ hR V φ hV hφ hsupp a b ha hb
  have hcompl : ∀ x ∉ Set.Icc a b,
      (∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) * φ x +
        ⟪V x, ∇ φ x⟫_ℝ = 0 := fun x hx ↦ by
    have hx_not_ball : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := fun hx_ball ↦ by
      refine hx ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · have hle_norm : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
        rw [Metric.mem_ball, dist_zero_right] at hx_ball
        change a.ofLp j ≤ x.ofLp j; rw [ha j]; exact (abs_lt.mp (hle_norm.trans_lt hx_ball)).1.le
      · have hle_norm : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
        rw [Metric.mem_ball, dist_zero_right] at hx_ball
        change x.ofLp j ≤ b.ofLp j; rw [hb j]; exact (abs_lt.mp (hle_norm.trans_lt hx_ball)).2.le
    have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx_not_ball (hsupp h)
    have h2 : ∇ φ x = 0 := gradient_of_notMem_tsupport fun h ↦ hx_not_ball (hsupp h)
    simp [h1, h2]
  exact integral_add_eq_zero_of_cube a b
    (fun x ↦ (∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) * φ x)
    (fun x ↦ ⟪V x, ∇ φ x⟫_ℝ) hF1_int hF2_int hcube hcompl

/-- Divergence theorem integration by parts against a compactly supported `C¹` test function on
`EuclideanSpace ℝ (Fin n)`:
`∫ x, (∑ i, ∂ᵢ Vᵢ(x)) * φ(x) = - ∫ x, ⟪V(x), ∇ φ(x)⟫_ℝ`. -/
theorem integral_divergence_mul_eq_neg_integral_inner_gradient {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ 1 V) (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    ∫ x, (∑ i : Fin n, fderiv ℝ (fun y ↦ V y i) x (EuclideanSpace.single i 1)) * φ x =
      - ∫ x, ⟪V x, ∇ φ x⟫_ℝ := by
  by_cases hn0 : n = 0
  · subst hn0; simp [Subsingleton.elim (∇ φ _) 0]
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)).symm⟩
  exact integral_divergence_succ_aux (finCongr hm) V φ hV hφ hφ_supp

/-- Integration by parts for the weak Euler–Lagrange pairing: for `C²` functions `f` and `u` and
every compactly supported `C¹` test function `φ`,
`∫ x, ⟪∇ f (∇ u x), ∇ φ x⟫_ℝ = - ∫ x, variationalDivOp f u x * φ x`. -/
theorem integral_inner_gradient_lagrangian_eq_neg_integral_variationalDivOp {n : ℕ}
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    ∫ x, ⟪∇ f (∇ u x), ∇ φ x⟫_ℝ = - ∫ x, variationalDivOp f u x * φ x := by
  have hV : ContDiff ℝ 1 (fun x ↦ ∇ f (∇ u x)) :=
    (hf.gradient_right (m := 1) le_rfl).comp (hu.gradient_right (m := 1) le_rfl)
  have hibp := integral_divergence_mul_eq_neg_integral_inner_gradient hV hφ hφ_supp
  simp_rw [variationalDivOp_apply]; linarith

private theorem contDiff_one_posPartSq :
    ContDiff ℝ 1 (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else t ^ 2) := by
  let b : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else t ^ 2
  let b' : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else 2 * t
  have hb' : ∀ t : ℝ, HasDerivAt b (b' t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : b =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) :=
        eventually_of_mem (Iio_mem_nhds ht) fun s (hs : s < 0) ↦ by
          dsimp [b]; split_ifs <;> linarith
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev |>.congr_deriv
        (by dsimp [b']; split_ifs <;> linarith)
    · have hb0 : b 0 = 0 := by dsimp [b]; split_ifs <;> linarith
      have hb'0 : b' 0 = 0 := by dsimp [b']; split_ifs <;> linarith
      have hlim0 : Tendsto (fun h : ℝ ↦ ‖h‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
        tendsto_norm_zero.mono_left nhdsWithin_le_nhds
      rw [hb'0, hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm (fun h ↦ ?_) hlim0
      rw [hb0, zero_add, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_inv]
      dsimp [b]; split_ifs with hh
      · simp
      · push Not at hh
        rw [abs_of_pos (sq_pos_of_pos hh), abs_of_pos hh, sq, ← mul_assoc,
          inv_mul_cancel₀ hh.ne', one_mul]
    · have hev : b =ᶠ[𝓝 t] fun s : ℝ ↦ s * s :=
        eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by
          dsimp [b]; split_ifs <;> [linarith; exact sq s]
      have hsq : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
        (hasDerivAt_id t).mul (hasDerivAt_id t)
      exact hsq.congr_of_eventuallyEq hev |>.congr_deriv
        (by dsimp [b']; split_ifs <;> linarith)
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hb' t).differentiableAt, ?_⟩
  rw [show deriv b = b' from funext fun t ↦ (hb' t).deriv]
  exact Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const (by norm_num)

private theorem variationalDivOp_le_zero_of_isWeakVariationalSolution {n : ℕ}
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hweak : IsWeakVariationalSolution f u) (x₀ : EuclideanSpace ℝ (Fin n)) :
    variationalDivOp f u x₀ ≤ 0 := by
  by_contra hpos; push Not at hpos
  obtain ⟨r, hr_pos, hr_ge⟩ := Metric.continuous_iff.mp (continuous_variationalDivOp hf hu)
    x₀ (variationalDivOp f u x₀ / 2) (by linarith)
  let b : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else t ^ 2
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ b (r ^ 2 - ‖x - x₀‖ ^ 2)
  have hsub_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x - x₀) :=
    contDiff_id.sub contDiff_const
  have hnorm_sq : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖ ^ 2) := by
    have hinner : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x - x₀, x - x₀⟫_ℝ) :=
      ContDiff.inner ℝ hsub_cd hsub_cd
    simpa only [real_inner_self_eq_norm_sq] using hinner
  have hφ : ContDiff ℝ 1 φ := contDiff_one_posPartSq.comp (contDiff_const.sub hnorm_sq)
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r) fun x hx ↦ ?_
    by_contra hmem; rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hmem
    have hle0 : r ^ 2 - ‖x - x₀‖ ^ 2 ≤ 0 := by
      have : r ^ 2 < ‖x - x₀‖ ^ 2 := sq_lt_sq' (by linarith) hmem
      linarith
    have h0 : φ x = 0 := by dsimp [φ, b]; split_ifs; linarith
    exact hx h0
  have hint0 : (∫ x, variationalDivOp f u x * φ x) = 0 := by
    have hibp := integral_inner_gradient_lagrangian_eq_neg_integral_variationalDivOp hf hu hφ
      hφ_supp
    rw [hweak φ hφ hφ_supp, eq_comm, neg_eq_zero] at hibp; exact hibp
  have hint_cont : Continuous (fun x ↦ variationalDivOp f u x * φ x) :=
    (continuous_variationalDivOp hf hu).mul hφ.continuous
  have hint_supp : HasCompactSupport (fun x ↦ variationalDivOp f u x * φ x) :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun x hx ↦
      subset_tsupport φ (right_ne_zero_of_mul hx)
  have hint_int : Integrable (fun x ↦ variationalDivOp f u x * φ x) :=
    hint_cont.integrable_of_hasCompactSupport hint_supp
  let δ : ℝ := r / (4 * ((n : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  let aQ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ x₀ i - δ)
  let bQ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ x₀ i + δ)
  have haQ : ∀ i, aQ i = x₀ i - δ := fun _ ↦ rfl
  have hbQ : ∀ i, bQ i = x₀ i + δ := fun _ ↦ rfl
  have hQ_sub : Set.Icc aQ bQ ⊆ Metric.ball x₀ (r / 2) := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hcoord : ∀ i : Fin n, ‖(x - x₀) i‖ ≤ δ := fun i ↦ by
      have h1 : aQ.ofLp i ≤ x.ofLp i := hx.1 i
      have h2 : x.ofLp i ≤ bQ.ofLp i := hx.2 i
      rw [haQ i] at h1; rw [hbQ i] at h2
      simpa [Real.norm_eq_abs, abs_le] using ⟨by linarith, by linarith⟩
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin n, ‖(x - x₀) i‖ ^ 2 ≤ (n : ℝ) * δ ^ 2 :=
      (Finset.sum_le_card_nsmul Finset.univ _ (δ ^ 2) fun i _ ↦
        sq_le_sq' (by linarith [norm_nonneg ((x - x₀) i), hcoord i]) (hcoord i)).trans_eq
        (by simp [nsmul_eq_mul])
    have hlt : (n : ℝ) * δ ^ 2 < (r / 2) ^ 2 := by
      have h1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have h2 : ((n : ℝ) + 1) * δ ^ 2 < (r / 2) ^ 2 := by
        have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        calc ((n : ℝ) + 1) * (r / (4 * ((n : ℝ) + 1))) ^ 2
            = r ^ 2 / (16 * ((n : ℝ) + 1)) := by field_simp; ring
          _ ≤ r ^ 2 / 16 := div_le_div_of_nonneg_left (sq_nonneg r) (by norm_num) (by linarith)
          _ < r ^ 2 / 4 := by linarith [sq_pos_of_pos hr_pos]
          _ = (r / 2) ^ 2 := by ring
      nlinarith [sq_nonneg δ]
    exact (Real.sqrt_lt' (by positivity)).mpr (hsum.trans_lt hlt)
  have hnonneg : ∀ x, 0 ≤ variationalDivOp f u x * φ x := fun x ↦ by
    by_cases hmem : x ∈ Metric.ball x₀ r
    · have hg : 0 ≤ variationalDivOp f u x := by
        have := (abs_lt.mp (@hr_ge x hmem)).1; linarith
      have hφ_nn : 0 ≤ φ x := by
        dsimp [φ, b]; split_ifs
        · exact le_rfl
        · positivity
      exact mul_nonneg hg hφ_nn
    · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hmem
      have hle0 : r ^ 2 - ‖x - x₀‖ ^ 2 ≤ 0 := by nlinarith
      have h0 : φ x = 0 := by dsimp [φ, b]; split_ifs; linarith
      rw [h0, mul_zero]
  let c₀ : ℝ := (variationalDivOp f u x₀ / 2) * (9 / 16 * r ^ 4)
  have h4 : 0 < r ^ 4 := pow_pos hr_pos 4
  have hc₀ : 0 < c₀ := by dsimp [c₀]; nlinarith [half_pos hpos]
  have hQ_lower : ∀ x ∈ Set.Icc aQ bQ, c₀ ≤ variationalDivOp f u x * φ x := fun x hx ↦ by
    have hball2 : x ∈ Metric.ball x₀ (r / 2) := hQ_sub hx
    have hball : x ∈ Metric.ball x₀ r := Metric.ball_subset_ball (by linarith) hball2
    have hg : variationalDivOp f u x₀ / 2 ≤ variationalDivOp f u x := by
      have := (abs_lt.mp (@hr_ge x hball)).1; linarith
    rw [Metric.mem_ball, dist_eq_norm] at hball2
    have hsub_pos : 0 < r ^ 2 - ‖x - x₀‖ ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
    have hsub_ge : 3 / 4 * r ^ 2 ≤ r ^ 2 - ‖x - x₀‖ ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
    have hφ_ge : 9 / 16 * r ^ 4 ≤ φ x := by
      dsimp [φ, b]; split_ifs
      · exfalso; linarith
      · nlinarith
    exact mul_le_mul hg hφ_ge (by linarith) (by linarith)
  let eL := EuclideanSpace.equiv (Fin n) ℝ
  have hpre : eL.symm ⁻¹' Set.Icc aQ bQ =
      Set.Icc (fun i : Fin n ↦ x₀ i - δ) (fun i : Fin n ↦ x₀ i + δ) := by
    ext y; change (∀ i, aQ.ofLp i ≤ y i) ∧ (∀ i, y i ≤ bQ.ofLp i) ↔ _
    simp only [haQ, hbQ, Set.mem_Icc]; rfl
  have hQ_eq : Set.Icc aQ bQ =
      eL.symm '' Set.Icc (fun i : Fin n ↦ x₀ i - δ) (fun i : Fin n ↦ x₀ i + δ) := by
    rw [← hpre]; exact (eL.symm.image_preimage (Set.Icc aQ bQ)).symm
  have hcpctQ : IsCompact (Set.Icc aQ bQ) := hQ_eq ▸ isCompact_Icc.image eL.symm.continuous
  have hQ_int : IntegrableOn (fun _ ↦ c₀) (Set.Icc aQ bQ) :=
    integrableOn_const hcpctQ.measure_lt_top.ne
  have hmono : (∫ _ in Set.Icc aQ bQ, c₀) ≤ ∫ x, variationalDivOp f u x * φ x :=
    (setIntegral_mono_on hQ_int hint_int.integrableOn measurableSet_Icc hQ_lower).trans
      (setIntegral_le_integral hint_int (Eventually.of_forall hnonneg))
  rw [hint0, setIntegral_const, smul_eq_mul] at hmono
  have hvol_pos : 0 < volume.real (Set.Icc aQ bQ) := by
    have hmp : MeasurePreserving eL.symm volume volume := (PiLp.volume_preserving_toLp (Fin n))
    rw [Measure.real_def, ← hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, hpre,
      Real.volume_Icc_pi_toReal (fun _ ↦ by linarith)]
    exact Finset.prod_pos fun _ _ ↦ by linarith
  nlinarith

/-- Equivalence of weak and classical Euler–Lagrange equations for `C²` functions `f` and `u`:
`u` solves `div[Df(∇ u)] = 0` weakly on `ℝⁿ` iff `variationalDivOp f u x = 0` for all `x`. -/
theorem isWeakVariationalSolution_iff_variationalDivOp_eq_zero {n : ℕ}
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u) :
    IsWeakVariationalSolution f u ↔ ∀ x, variationalDivOp f u x = 0 := by
  constructor
  · intro hweak x₀
    have h1 := variationalDivOp_le_zero_of_isWeakVariationalSolution hf hu hweak x₀
    have hweak_neg : IsWeakVariationalSolution (-f) u := fun φ hφ hφ_supp ↦ by
      simp only [gradient_neg, inner_neg_left, integral_neg, hweak φ hφ hφ_supp, neg_zero]
    have h2 := variationalDivOp_le_zero_of_isWeakVariationalSolution hf.neg hu hweak_neg x₀
    change variationalDivOp (-f) u x₀ ≤ 0 at h2
    rw [variationalDivOp_neg] at h2
    linarith
  · intro hsol φ hφ hφ_supp
    rw [integral_inner_gradient_lagrangian_eq_neg_integral_variationalDivOp hf hu hφ hφ_supp]
    simp only [hsol, zero_mul, integral_zero, neg_zero]

/-- Weak Euler–Lagrange invariance under `GL_n(ℝ)` coordinate transformations `T` paired with
`A = (T⁻¹)†`: `u` is a weak solution for `f` iff `u ∘ T` is a weak solution for `f ∘ A`. -/
theorem isWeakVariationalSolution_comp_linearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u) :
    IsWeakVariationalSolution (fun p ↦ f (T.symm.toContinuousLinearMap.adjoint p))
      (fun y ↦ u (T y)) ↔ IsWeakVariationalSolution f u := by
  have hfA : ContDiff ℝ 2 (fun p ↦ f (T.symm.toContinuousLinearMap.adjoint p)) :=
    hf.comp T.symm.toContinuousLinearMap.adjoint.contDiff
  have huT : ContDiff ℝ 2 (fun y ↦ u (T y)) := hu.comp T.contDiff
  rw [isWeakVariationalSolution_iff_variationalDivOp_eq_zero hfA huT,
    isWeakVariationalSolution_iff_variationalDivOp_eq_zero hf hu]
  simp_rw [variationalDivOp_comp_linearEquiv T hf hu]
  exact ⟨fun h y ↦ by simpa using h (T.symm y), fun h x ↦ h (T x)⟩

private theorem integral_shift_inner_gradient_eq_zero {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hV : ContDiff ℝ 1 V)
    (hdivV : ∀ x, (∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) = 0)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (∫ x, ⟪V (x + v), ∇ ψ x⟫_ℝ) = 0 := by
  let ψh : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ψ (x - v)
  have hgrad_ψh : ∀ x, ∇ ψh x = ∇ ψ (x - v) := fun x ↦ ext_inner_right ℝ fun w ↦ by
    have hd : HasFDerivAt ψh (fderiv ℝ ψ (x - v)) x :=
      (hψ.differentiable one_ne_zero (x - v)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const v)
    rw [inner_gradient_left, inner_gradient_left, hd.fderiv]
  have hibp := integral_divergence_mul_eq_neg_integral_inner_gradient hV
    (hψ.comp (contDiff_id.sub contDiff_const))
    (hψ_supp.comp_homeomorph (Homeomorph.subRight v))
  change (∫ x, (∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x
      (EuclideanSpace.single j 1)) * ψh x) = - ∫ x, ⟪V x, ∇ ψh x⟫_ℝ at hibp
  have hzero_lhs : (∫ x, (∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x
      (EuclideanSpace.single j 1)) * ψh x) = 0 := by simp [hdivV]
  rw [hzero_lhs, eq_comm, neg_eq_zero] at hibp; simp_rw [hgrad_ψh] at hibp
  have htrans := integral_add_right_eq_self (μ := volume)
    (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪V y, ∇ ψ (y - v)⟫_ℝ) v
  simp_rw [add_sub_cancel_right] at htrans; exact htrans.trans hibp

private theorem exists_bound_fderiv_dir_inner_gradient {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hV : ContDiff ℝ 1 V)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ)
    (ei : EuclideanSpace ℝ (Fin n)) (hei_norm : ‖ei‖ ≤ 1)
    (hseq : ℕ → ℝ) (hh_pos : ∀ k, 0 < hseq k) (hh_le : ∀ k, hseq k ≤ 1) :
    ∃ bound : EuclideanSpace ℝ (Fin n) → ℝ, Integrable bound ∧
      ∀ k : ℕ, ∀ y, ‖⟪(hseq k)⁻¹ • (V (y + hseq k • ei) - V y), ∇ ψ y⟫_ℝ‖ ≤ bound y := by
  by_cases hsupp_ne : (tsupport ψ).Nonempty
  · let K : Set (EuclideanSpace ℝ (Fin n)) :=
      tsupport ψ + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
    obtain ⟨y₀, _, hy₀_max⟩ :=
      (hψ_supp.isCompact.add
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).exists_isMaxOn
        (hsupp_ne.add ⟨(0 : EuclideanSpace ℝ (Fin n)), Metric.mem_closedBall_self zero_le_one⟩)
        (hV.continuous_fderiv one_ne_zero).norm.continuousOn
    let M : ℝ := ‖fderiv ℝ V y₀‖
    have hM_nonneg : 0 ≤ M := norm_nonneg _
    have hbound_supp : HasCompactSupport (fun y ↦ M * ‖∇ ψ y‖) :=
      HasCompactSupport.of_support_subset_isCompact hψ_supp.gradient.isCompact fun y hy ↦
        subset_tsupport (∇ ψ) fun h0 ↦ hy (by simp [h0])
    refine ⟨fun y ↦ M * ‖∇ ψ y‖, ?_, fun k y ↦ ?_⟩
    · exact (continuous_const.mul
        (hψ.continuous_gradient one_ne_zero).norm).integrable_of_hasCompactSupport hbound_supp
    · by_cases hy : y ∈ tsupport ψ
      · have hsub_K : Metric.closedBall y (hseq k) ⊆ K := fun z hz ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm] at hz
          refine ⟨y, hy, z - y, ?_, by simp⟩
          rw [Metric.mem_closedBall, dist_zero_right]; exact hz.trans (hh_le k)
        have hmvt : ‖V (y + hseq k • ei) - V y‖ ≤ M * ‖(y + hseq k • ei) - y‖ := by
          refine (convex_closedBall y (hseq k)).norm_image_sub_le_of_norm_fderiv_le
            (fun z _ ↦ hV.differentiable one_ne_zero z)
            (fun z hz ↦ hy₀_max (hsub_K hz))
            (Metric.mem_closedBall_self (hh_pos k).le) ?_
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (hh_pos k).le]
          exact mul_le_of_le_one_right (hh_pos k).le hei_norm
        have hdiff_norm : ‖(hseq k)⁻¹ • (V (y + hseq k • ei) - V y)‖ ≤ M := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hh_pos k).le)]
          have h1 : ‖(y + hseq k • ei) - y‖ ≤ hseq k := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hh_pos k).le]
            exact mul_le_of_le_one_right (hh_pos k).le hei_norm
          have h2 : ‖V (y + hseq k • ei) - V y‖ ≤ M * hseq k :=
            hmvt.trans (mul_le_mul_of_nonneg_left h1 hM_nonneg)
          rw [inv_mul_le_iff₀ (hh_pos k), mul_comm]; exact h2
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg _))
      · have hgrad0 : ∇ ψ y = 0 := gradient_of_notMem_tsupport hy
        simp [hgrad0]
  · rw [Set.not_nonempty_iff_eq_empty] at hsupp_ne
    refine ⟨0, integrable_zero _ _ _, fun k y ↦ ?_⟩
    have hgrad0 : ∇ ψ y = 0 := gradient_of_notMem_tsupport (by simp [hsupp_ne])
    simp [hgrad0]

private theorem integral_diff_quot_inner_gradient_eq_zero {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hV : ContDiff ℝ 1 V)
    (hdivV : ∀ x, (∑ j : Fin n, fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1)) = 0)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ)
    (ei : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    (∫ y, ⟪h⁻¹ • (V (y + h • ei) - V y), ∇ ψ y⟫_ℝ) = 0 := by
  have hint0 : (∫ x, ⟪V x, ∇ ψ x⟫_ℝ) = 0 := by
    have h0 := integral_shift_inner_gradient_eq_zero V hV hdivV ψ hψ hψ_supp 0
    simpa only [add_zero] using h0
  have hc1 : Continuous (fun y ↦ ⟪V (y + h • ei), ∇ ψ y⟫_ℝ) :=
    Continuous.inner (hV.continuous.comp (continuous_id.add continuous_const))
      (hψ.continuous_gradient one_ne_zero)
  have hc2 : Continuous (fun y ↦ ⟪V y, ∇ ψ y⟫_ℝ) :=
    Continuous.inner hV.continuous (hψ.continuous_gradient one_ne_zero)
  have hi1 : Integrable (fun y ↦ ⟪V (y + h • ei), ∇ ψ y⟫_ℝ) :=
    hc1.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hψ_supp.gradient.isCompact fun y hy ↦
        subset_tsupport (∇ ψ) fun h0 ↦ hy (by simp [h0]))
  have hi2 : Integrable (fun y ↦ ⟪V y, ∇ ψ y⟫_ℝ) :=
    hc2.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hψ_supp.gradient.isCompact fun y hy ↦
        subset_tsupport (∇ ψ) fun h0 ↦ hy (by simp [h0]))
  have hF_eq : (fun y ↦ ⟪h⁻¹ • (V (y + h • ei) - V y), ∇ ψ y⟫_ℝ) =
      fun y ↦ h⁻¹ * (⟪V (y + h • ei), ∇ ψ y⟫_ℝ - ⟪V y, ∇ ψ y⟫_ℝ) := by
    ext y; simp only [real_inner_smul_left, inner_sub_left]
  rw [hF_eq, integral_const_mul, integral_sub hi1 hi2,
    integral_shift_inner_gradient_eq_zero V hV hdivV ψ hψ hψ_supp (h • ei), hint0,
    sub_zero, mul_zero]

private theorem integral_fderiv_dir_inner_gradient_of_seq {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hV : ContDiff ℝ 1 V)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (ei : EuclideanSpace ℝ (Fin n))
    (hseq : ℕ → ℝ) (hh_pos : ∀ k, 0 < hseq k) (hh_tendsto : Tendsto hseq atTop (𝓝 0))
    (F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF_def : ∀ k y, F k y = ⟪(hseq k)⁻¹ • (V (y + hseq k • ei) - V y), ∇ ψ y⟫_ℝ)
    (hF_int_zero : ∀ k : ℕ, (∫ y, F k y) = 0)
    (bound : EuclideanSpace ℝ (Fin n) → ℝ) (hbound_int : Integrable bound)
    (hbound_le : ∀ k : ℕ, ∀ y, ‖F k y‖ ≤ bound y) :
    (∫ y, ⟪fderiv ℝ V y ei, ∇ ψ y⟫_ℝ) = 0 := by
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) volume := fun k ↦ by
    have hF_eq : F k = fun y ↦ ⟪(hseq k)⁻¹ • (V (y + hseq k • ei) - V y), ∇ ψ y⟫_ℝ :=
      funext (hF_def k)
    have hsmul : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
        (hseq k)⁻¹ • (V (y + hseq k • ei) - V y)) :=
      Continuous.smul (continuous_const (X := EuclideanSpace ℝ (Fin n)) (y := (hseq k)⁻¹))
        ((hV.continuous.comp (continuous_id.add
          (continuous_const (X := EuclideanSpace ℝ (Fin n)) (y := hseq k • ei)))).sub
          hV.continuous)
    rw [hF_eq]
    exact (Continuous.inner hsmul (hψ.continuous_gradient one_ne_zero)).aestronglyMeasurable
  have hlim : ∀ y, Tendsto (fun k ↦ F k y) atTop (𝓝 ⟪fderiv ℝ V y ei, ∇ ψ y⟫_ℝ) := fun y ↦ by
    simp_rw [hF_def]
    have hd0 : HasFDerivAt V (fderiv ℝ V y) (y + (0 : ℝ) • ei) := by
      simpa only [zero_smul, add_zero] using (hV.differentiable one_ne_zero y).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ V (y + t • ei)) (fderiv ℝ V y ei) 0 := by
      have h := hd0.comp_hasDerivAt 0 (((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add y)
      simpa only [Function.comp_def, id_eq, one_smul] using h
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (V (y + t • ei) - V y))
        (𝓝[≠] 0) (𝓝 (fderiv ℝ V y ei)) := by
      simpa [slope_def_module] using hd.tendsto_slope_zero
    have hh_nhds : Tendsto hseq atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within hseq hh_tendsto
        (Eventually.of_forall fun k ↦ (hh_pos k).ne')
    exact (hslope.comp hh_nhds).inner tendsto_const_nhds
  have htend := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hF_meas)
    (Eventually.of_forall fun k ↦ Eventually.of_forall (hbound_le k))
    hbound_int (Eventually.of_forall hlim)
  refine tendsto_nhds_unique htend ?_; simp only [hF_int_zero]; exact tendsto_const_nhds

/-- Differentiated weak Euler–Lagrange equation in coordinate directions: if `f` and `u` are
`C²` and `variationalDivOp f u = 0` everywhere, then for every coordinate `i : Fin n` and every
compactly supported `C¹` test function `ψ`,
`∫ x, D²f(∇ u x)(∇ (∂ᵢ u) x, ∇ ψ x) = 0`. -/
theorem integral_hessian_gradient_partial_eq_zero {n : ℕ}
    {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hsol : ∀ x, variationalDivOp f u x = 0) (i : Fin n)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ_supp : HasCompactSupport ψ) :
    ∫ x, fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ ψ x) = 0 := by
  let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ ∇ f (∇ u x)
  have hV : ContDiff ℝ 1 V :=
    (hf.gradient_right (m := 1) le_rfl).comp (hu.gradient_right (m := 1) le_rfl)
  let hseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hh_pos : ∀ k : ℕ, 0 < hseq k := fun k ↦ by positivity
  have hh_le : ∀ k : ℕ, hseq k ≤ 1 := fun k ↦ by
    rw [inv_le_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hh_tendsto : Tendsto hseq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨bound, hbound_int, hbound_le⟩ :=
    exists_bound_fderiv_dir_inner_gradient V hV ψ hψ hψ_supp ei (by simp [ei]) hseq hh_pos hh_le
  have hint_lim := integral_fderiv_dir_inner_gradient_of_seq V hV ψ hψ ei hseq hh_pos hh_tendsto
    (fun k y ↦ ⟪(hseq k)⁻¹ • (V (y + hseq k • ei) - V y), ∇ ψ y⟫_ℝ) (fun _ _ ↦ rfl)
    (fun k ↦ integral_diff_quot_inner_gradient_eq_zero V hV hsol ψ hψ hψ_supp ei (hseq k))
    bound hbound_int hbound_le
  have hid : ∀ y, ⟪fderiv ℝ V y ei, ∇ ψ y⟫_ℝ =
      fderiv ℝ (fderiv ℝ f) (∇ u y) (∇ (fun z ↦ ∇ u z i) y) (∇ ψ y) := fun y ↦ by
    have hfdV : fderiv ℝ V y = (fderiv ℝ (∇ f) (∇ u y)).comp (fderiv ℝ (∇ u) y) :=
      (((hf.gradient_right (m := 1) le_rfl).differentiable one_ne_zero (∇ u y)).hasFDerivAt.comp y
        ((hu.gradient_right (m := 1) le_rfl).differentiable one_ne_zero y).hasFDerivAt).fderiv
    have hgrad_symm : fderiv ℝ (∇ u) y ei = ∇ (fun z ↦ ∇ u z i) y := by
      have hsymm : (fderiv ℝ (∇ u) y :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
        isSymmetric_of_hasFDerivAt_gradient
          (Eventually.of_forall fun z ↦ hu.differentiable two_ne_zero z)
          ((hu.gradient_right (m := 1) le_rfl).differentiable one_ne_zero y).hasFDerivAt
      refine ext_inner_right ℝ fun v ↦ ?_
      change ⟪(fderiv ℝ (∇ u) y :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ei, v⟫_ℝ = _
      rw [hsymm ei v, inner_gradient_left]
      have hproj : HasFDerivAt (fun z ↦ ∇ u z i)
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ (∇ u) y)) y :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp y
          ((hu.gradient_right (m := 1) le_rfl).differentiable one_ne_zero y).hasFDerivAt
      rw [hproj.fderiv]
      change ⟪ei, fderiv ℝ (∇ u) y v⟫_ℝ = (fderiv ℝ (∇ u) y v) i
      exact (EuclideanSpace.inner_single_left i (1 : ℝ) (fderiv ℝ (∇ u) y v)).trans (by simp)
    have hhess_f : ∀ p w z,
        ⟪fderiv ℝ (∇ f) p w, z⟫_ℝ = fderiv ℝ (fderiv ℝ f) p w z := fun p w z ↦ by
      have htoDual : fderiv ℝ (∇ f) p =
          (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.comp
            (fderiv ℝ (fderiv ℝ f) p) := by
        have h1 : ∇ f = (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ f := rfl
        rw [h1, (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.comp_fderiv]; rfl
      rw [htoDual, ContinuousLinearMap.comp_apply]
      change ⟪(toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ (fderiv ℝ f) p w), z⟫_ℝ = _
      rw [← toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [hfdV, ContinuousLinearMap.comp_apply, hgrad_symm, hhess_f]
  simp_rw [← hid]; exact hint_lim

private theorem differentiableAt_finset_sum {n : ℕ} (s : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, g i y) x := by
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hg i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private theorem gradient_sum_smul {n : ℕ} (s : Finset (Fin n)) (c : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    ∇ (fun y ↦ ∑ i ∈ s, c i * g i y) x = ∑ i ∈ s, c i • ∇ (g i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have h1 : DifferentiableAt ℝ (fun y ↦ c i * g i y) x :=
        (hg i (Finset.mem_insert_self i s)).const_mul (c i)
      have h2 : DifferentiableAt ℝ (fun y ↦ ∑ j ∈ s, c j * g j y) x :=
        differentiableAt_finset_sum s (fun j y ↦ c j * g j y) x
          fun j hj ↦ (hg j (Finset.mem_insert_of_mem hj)).const_mul (c j)
      change ∇ ((fun y ↦ c i * g i y) + (fun y ↦ ∑ j ∈ s, c j * g j y)) x = _
      rw [gradient_add h1 h2, show (fun y ↦ c i * g i y) = c i • g i from rfl,
        gradient_const_smul, conj_trivial, ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private theorem integrable_finset_sum_aux {n : ℕ} (s : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i)) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hg i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum_aux {n : ℕ} (s : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i)) :
    (∫ x, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x, g i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add (hg i (Finset.mem_insert_self i s))
        (integrable_finset_sum_aux s g fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-- Differentiated weak Euler–Lagrange equation in arbitrary directions `v`: if `f` and `u` are
`C²` and `variationalDivOp f u = 0` everywhere, then for every `v : EuclideanSpace ℝ (Fin n)` and
every compactly supported `C¹` test function `ψ`,
`∫ x, D²f(∇ u x)(∇ (directionalDerivative u v) x, ∇ ψ x) = 0`. -/
theorem integral_hessian_gradient_directional_eq_zero {n : ℕ}
    {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hsol : ∀ x, variationalDivOp f u x = 0) (v : EuclideanSpace ℝ (Fin n))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ_supp : HasCompactSupport ψ) :
    ∫ x, fderiv ℝ (fderiv ℝ f) (∇ u x)
      (∇ (directionalDerivative u v) x) (∇ ψ x) = 0 := by
  have hdir_eq : directionalDerivative u v =
      fun y ↦ ∑ i : Fin n, v i * ∇ u y i := by
    ext y; rw [directionalDerivative_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
  have hgrad_dir : ∀ x, ∇ (directionalDerivative u v) x =
      ∑ i : Fin n, v i • ∇ (fun y ↦ ∇ u y i) x := fun x ↦ by
    rw [hdir_eq]
    exact gradient_sum_smul Finset.univ (fun i ↦ v i) (fun i y ↦ ∇ u y i) x fun i _ ↦
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
        (hu.gradient_right (m := 1) le_rfl)).differentiable one_ne_zero x
  have hterm_eq : ∀ x,
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (directionalDerivative u v) x) (∇ ψ x) =
        ∑ i : Fin n, v i *
          fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ ψ x) := fun x ↦ by
    rw [hgrad_dir x, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, smul_apply, smul_eq_mul]
  simp_rw [hterm_eq]
  have hint_i : ∀ i ∈ Finset.univ, Integrable (fun x ↦
      v i * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ ψ x)) := fun i _ ↦ by
    have hfd2_f : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
    have hgrad_i : ContDiff ℝ 1 (fun y ↦ ∇ u y i) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
        (hu.gradient_right (m := 1) le_rfl)
    have hcont : Continuous (fun x ↦
        v i * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ ψ x)) :=
      continuous_const.mul
        ((((hfd2_f.comp (hu.continuous_gradient two_ne_zero)).clm_apply
          (hgrad_i.continuous_gradient one_ne_zero)).clm_apply
          (hψ.continuous_gradient one_ne_zero)))
    have hsupp : HasCompactSupport (fun x ↦
        v i * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ ψ x)) :=
      HasCompactSupport.of_support_subset_isCompact hψ_supp.gradient.isCompact fun x hx ↦
        subset_tsupport (∇ ψ) fun h0 ↦ hx (by simp [h0])
    exact hcont.integrable_of_hasCompactSupport hsupp
  rw [integral_finset_sum_aux Finset.univ _ hint_i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, integral_hessian_gradient_partial_eq_zero hf hu hsol i hψ hψ_supp,
    mul_zero]

end IntegrationByPartsAndWeakEL

end DirectionalCaccioppoli
