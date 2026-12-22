module

public import PaperLib.Analysis.ODE.DarbouxPolynomial.Defs
public import Mathlib.Analysis.ODE.Basic

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Continuous Darboux Polynomials, Continuum-Limit Bridges, and Trajectory Evolution

This module develops continuous-time Darboux theory on real normed spaces and finite coordinate
spaces `ι → ℝ` (verified under standard Lean axioms):

1. **Algebraic and analytic continuous Darboux polynomials**: additivity and the Leibniz product
   rule for `ODE.polyLieDeriv`, multiplicative closure `ODE.IsContinuousDarbouxPoly.mul`,
   differentiability and real-analyticity of multivariate polynomial evaluation via
   `MvPolynomial.hasFDerivAt_eval` and `TauCeti.analyticOnNhd_eval_family`, identification of the
   analytic Lie derivative `ODE.lieDeriv` with `ODE.polyLieDeriv`, and passage from
   `ODE.IsContinuousDarbouxPoly` to `ODE.IsContinuousDarbouxOn`.
2. **Continuum-limit bridges**: derivation of the continuous Lie-derivative Darboux relation
   `ODE.lieDeriv f pbar x = cbar x * pbar x` from step-size-dependent and step-size-independent
   discrete Darboux relations `P h (ϕ h x) = C h x * P h x` as `h → 0` (`h ≠ 0`), together with
   domain-level versions on `U`.
3. **Multiplicative cofactor slope bridge**: convergence of `((∏ r ∈ s, C r h) - 1) / h` to
   `∑ r ∈ s, cbar r` as `h → 0` (`h ≠ 0`), equating the sum of continuous cofactors to the
   infinitesimal slope of a factored discrete cofactor or Jacobian determinant.
4. **Goriely's multiplicative Darboux calculus**: Lie-derivative product rule `ODE.lieDeriv_mul`,
   differentiability, combined cofactors, and `ODE.IsContinuousDarbouxOn` closure for finite
   integer-power products `ODE.darbouxZPowProd` and real-power products `ODE.darbouxRPowProd`.
5. **Trajectory evolution along integral curves**: chain rule along
   `IsIntegralCurveOn γ (fun _ ↦ f) J`, integrating-factor evolution
   `p (γ t) = exp (∫ u in s..t, cbar (γ u)) * p (γ s)` via
   `TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul`, nonvanishing invariance of `{p = 0}`,
   conservation of first integrals when `cbar = 0`, and exponential growth/decay laws for
   constant cofactors.

## Main declarations

- `ODE.polyLieDeriv_add`, `ODE.polyLieDeriv_mul`, `ODE.IsContinuousDarbouxPoly.mul`,
  `ODE.IsContinuousDarbouxOn.mono`, `ODE.differentiable_mvPolynomial_eval`,
  `ODE.analyticOnNhd_mvPolynomial_eval`, `ODE.lieDeriv_mvPolynomial_eval`,
  `ODE.IsContinuousDarbouxPoly.isContinuousDarbouxOn`
- `ODE.lieDeriv_eq_of_discreteDarboux_tendsto_dep`, `ODE.lieDeriv_eq_of_discreteDarboux_tendsto`,
  `ODE.isContinuousDarbouxOn_of_discreteDarboux_tendsto_dep`,
  `ODE.isContinuousDarbouxOn_of_discreteDarboux_tendsto`
- `ODE.tendsto_finset_prod_slope_eq_sum`, `ODE.sum_contCofactors_eq_of_prod_tendsto`
- `ODE.lieDeriv_mul`, `ODE.differentiableAt_darbouxZPowProd`, `ODE.lieDeriv_darbouxZPowProd`,
  `ODE.isContinuousDarbouxOn_darbouxZPowProd`, `ODE.differentiableAt_darbouxRPowProd`,
  `ODE.lieDeriv_darbouxRPowProd`, `ODE.isContinuousDarbouxOn_darbouxRPowProd`
- `ODE.IsContinuousDarbouxOn.hasDerivWithinAt_comp`,
  `ODE.IsContinuousDarbouxOn.eq_exp_integral_mul`, `ODE.IsContinuousDarbouxOn.ne_zero_iff`,
  `ODE.IsContinuousDarbouxOn.first_integral`, `ODE.IsContinuousDarbouxOn.eq_mul_exp_const_sub`,
  `ODE.IsContinuousDarbouxOn.eq_mul_exp_const`

## References

* G. R. W. Quispel, D. I. McLaren, C. Evripidou, *Deducing properties of ODEs from their
  discretization*, arXiv:2104.05951 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ODE

open Filter Set
open scoped BigOperators Topology

/-! ## 1. Algebraic and Analytic Continuous Darboux Polynomials -/

/-- The polynomial Lie derivative is additive in the polynomial argument. -/
theorem polyLieDeriv_add {ι : Type*} [Fintype ι] (F : ι → MvPolynomial ι ℝ)
    (P Q : MvPolynomial ι ℝ) :
    polyLieDeriv F (P + Q) = polyLieDeriv F P + polyLieDeriv F Q := by
  simp only [polyLieDeriv_apply, map_add, mul_add, Finset.sum_add_distrib]

/-- The polynomial Lie derivative satisfies the Leibniz product rule. -/
theorem polyLieDeriv_mul {ι : Type*} [Fintype ι] (F : ι → MvPolynomial ι ℝ)
    (P Q : MvPolynomial ι ℝ) :
    polyLieDeriv F (P * Q) = polyLieDeriv F P * Q + P * polyLieDeriv F Q := by
  simp only [polyLieDeriv_apply, MvPolynomial.pderiv_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- The product of two algebraic continuous Darboux polynomials is a continuous Darboux
polynomial whose cofactor is the sum of their cofactors. -/
theorem IsContinuousDarbouxPoly.mul {ι : Type*} [Fintype ι] {F : ι → MvPolynomial ι ℝ}
    {P Q C1 C2 : MvPolynomial ι ℝ} (hP : IsContinuousDarbouxPoly F P C1)
    (hQ : IsContinuousDarbouxPoly F Q C2) :
    IsContinuousDarbouxPoly F (P * Q) (C1 + C2) := by
  rw [isContinuousDarbouxPoly_iff, polyLieDeriv_mul, isContinuousDarbouxPoly_iff.mp hP,
    isContinuousDarbouxPoly_iff.mp hQ]
  ring

/-- Restricting the domain preserves the analytic continuous Darboux property. -/
theorem IsContinuousDarbouxOn.mono {ι : Type*} [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)}
    {U V : Set (ι → ℝ)} {p cbar : (ι → ℝ) → ℝ} (hp : IsContinuousDarbouxOn f U p cbar)
    (hVU : V ⊆ U) :
    IsContinuousDarbouxOn f V p cbar :=
  isContinuousDarbouxOn_iff.mpr fun x hx ↦ isContinuousDarbouxOn_iff.mp hp x (hVU hx)

/-- Evaluation of a multivariate real polynomial on a finite coordinate space is Fréchet
differentiable everywhere. -/
theorem differentiable_mvPolynomial_eval {ι : Type*} [Finite ι] (P : MvPolynomial ι ℝ) :
    Differentiable ℝ (fun x : ι → ℝ ↦ MvPolynomial.eval x P) := by
  let _ := Fintype.ofFinite ι
  exact fun x ↦ (P.hasFDerivAt_eval x).differentiableAt

/-- Evaluation of a multivariate real polynomial on a finite coordinate space is real-analytic
everywhere. -/
theorem analyticOnNhd_mvPolynomial_eval {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ) :
    AnalyticOnNhd ℝ (fun x : ι → ℝ ↦ MvPolynomial.eval x P) Set.univ := by
  intro x _
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()).analyticAt _).comp
    ((TauCeti.analyticOnNhd_eval_family (fun _ : Unit ↦ P)) x (Set.mem_univ x))

/-- The analytic Lie derivative of the evaluation of a multivariate polynomial `P` along the
vector field induced by a polynomial tuple `F` equals the evaluation of `polyLieDeriv F P`. -/
theorem lieDeriv_mvPolynomial_eval {ι : Type*} [Fintype ι] (F : ι → MvPolynomial ι ℝ)
    (P : MvPolynomial ι ℝ) (x : ι → ℝ) :
    ODE.lieDeriv (fun y i ↦ MvPolynomial.eval y (F i))
      (fun y ↦ MvPolynomial.eval y P) x = MvPolynomial.eval x (polyLieDeriv F P) := by
  rw [ODE.lieDeriv_apply, (P.hasFDerivAt_eval x).fderiv]
  simp only [polyLieDeriv_apply, MvPolynomial.eval_sum, MvPolynomial.eval_mul, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]

/-- Every algebraic continuous Darboux polynomial defines an analytic continuous Darboux
function on any subset `U ⊆ (ι → ℝ)`. -/
theorem IsContinuousDarbouxPoly.isContinuousDarbouxOn {ι : Type*} [Fintype ι]
    {F : ι → MvPolynomial ι ℝ} {P Cbar : MvPolynomial ι ℝ}
    (hP : IsContinuousDarbouxPoly F P Cbar) (U : Set (ι → ℝ)) :
    IsContinuousDarbouxOn (fun y i ↦ MvPolynomial.eval y (F i)) U
      (fun y ↦ MvPolynomial.eval y P) (fun y ↦ MvPolynomial.eval y Cbar) :=
  isContinuousDarbouxOn_iff.mpr fun x _ ↦
    ⟨differentiable_mvPolynomial_eval P x,
      by rw [lieDeriv_mvPolynomial_eval, isContinuousDarbouxPoly_iff.mp hP, MvPolynomial.eval_mul]⟩

/-! ## 2. Continuum-Limit Bridge from Discrete to Continuous Darboux Cofactors -/

/-- **Continuum-limit bridge (step-size-dependent family).** Suppose a step-size-dependent
family `P : ℝ → E → ℝ` converges at `x` to `pbar x`, its Fréchet derivatives `fderiv ℝ (P h) y`
converge jointly along `𝓝[≠] 0 ×ˢ 𝓝 x` to `fderiv ℝ pbar x`, the difference quotients
`h⁻¹ • (ϕ h x - x)` converge to `f x`, and `P h (ϕ h x) = C h x * P h x` near `h = 0` (`h ≠ 0`)
with `(C h x - 1) / h → cbar x`. Then `ODE.lieDeriv f pbar x = cbar x * pbar x`. -/
theorem lieDeriv_eq_of_discreteDarboux_tendsto_dep {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ϕ : ℝ → E → E} {f : E → E} {P : ℝ → E → ℝ} {pbar : E → ℝ}
    {C : ℝ → E → ℝ} {cbar : E → ℝ} {x : E}
    (hP_val : Tendsto (fun h ↦ P h x) (𝓝[≠] 0) (𝓝 (pbar x)))
    (hP_diff : ∀ᶠ q : ℝ × E in 𝓝[≠] 0 ×ˢ 𝓝 x, DifferentiableAt ℝ (P q.1) q.2)
    (hP_fderiv : Tendsto (fun q : ℝ × E ↦ fderiv ℝ (P q.1) q.2)
      (𝓝[≠] 0 ×ˢ 𝓝 x) (𝓝 (fderiv ℝ pbar x)))
    (hϕ : Tendsto (fun h ↦ h⁻¹ • (ϕ h x - x)) (𝓝[≠] 0) (𝓝 (f x)))
    (hDarb : ∀ᶠ h in 𝓝[≠] 0, P h (ϕ h x) = C h x * P h x)
    (hC : Tendsto (fun h ↦ (C h x - 1) / h) (𝓝[≠] 0) (𝓝 (cbar x))) :
    ODE.lieDeriv f pbar x = cbar x * pbar x := by
  set L : E →L[ℝ] ℝ := fderiv ℝ pbar x
  have hϕ_tendsto : Tendsto (fun h ↦ ϕ h x) (𝓝[≠] 0) (𝓝 x) := by
    have hdiff0 : Tendsto (fun h : ℝ ↦ h • (h⁻¹ • (ϕ h x - x))) (𝓝[≠] 0) (𝓝 ((0 : ℝ) • f x)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul hϕ
    rw [zero_smul] at hdiff0
    have hdiff1 : Tendsto (fun h : ℝ ↦ ϕ h x - x) (𝓝[≠] 0) (𝓝 0) := by
      refine hdiff0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [smul_smul, mul_inv_cancel₀ hh, one_smul]
    simpa only [sub_add_cancel, zero_add] using hdiff1.add_const x
  have hRem : Tendsto (fun h : ℝ ↦ h⁻¹ * (P h (ϕ h x) - P h x - L (ϕ h x - x)))
      (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M : ℝ := ‖f x‖ + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
    set η : ℝ := ε / (2 * M)
    have hη : 0 < η := div_pos hε (mul_pos two_pos hM)
    have hjoint : ∀ᶠ q : ℝ × E in 𝓝[≠] 0 ×ˢ 𝓝 x,
        DifferentiableAt ℝ (P q.1) q.2 ∧ dist (fderiv ℝ (P q.1) q.2) L < η :=
      hP_diff.and (Metric.tendsto_nhds.mp hP_fderiv η hη)
    rw [eventually_prod_iff] at hjoint
    obtain ⟨p1, hp1, p2, hp2, hprod⟩ := hjoint
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hp2
    have hnorm_bd : ∀ᶠ h : ℝ in 𝓝[≠] 0, ‖h⁻¹ • (ϕ h x - x)‖ < M := by
      have hnt := (tendsto_norm.comp hϕ)
      exact (Metric.tendsto_nhds.mp hnt 1 zero_lt_one).mono fun h hh ↦ by
        dsimp only [Function.comp_def] at hh
        rw [Real.dist_eq] at hh
        have := le_abs_self (‖h⁻¹ • (ϕ h x - x)‖ - ‖f x‖)
        linarith
    filter_upwards [self_mem_nhdsWithin, hp1, hϕ_tendsto.eventually (Metric.ball_mem_nhds x hδ),
      hnorm_bd] with h hh hhp1 hϕ_ball hM_h
    have hMVT : ‖(P h (ϕ h x) - L (ϕ h x)) - (P h x - L x)‖ ≤ η * ‖ϕ h x - x‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun y ↦ P h y - L y)
        (f' := fun y ↦ fderiv ℝ (P h) y - L)
        (fun y hy ↦ ((hprod hhp1 (hball hy)).1.hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt)
        (fun y hy ↦ by
          simpa only [dist_eq_norm] using (hprod hhp1 (hball hy)).2.le)
        (convex_ball x δ) (Metric.mem_ball_self hδ) hϕ_ball
    have hsub_eq : (P h (ϕ h x) - L (ϕ h x)) - (P h x - L x) =
        P h (ϕ h x) - P h x - L (ϕ h x - x) := by
      rw [map_sub]
      ring
    rw [hsub_eq] at hMVT
    rw [Real.dist_eq, sub_zero, abs_mul]
    calc
      |h⁻¹| * |P h (ϕ h x) - P h x - L (ϕ h x - x)|
        = |h⁻¹| * ‖P h (ϕ h x) - P h x - L (ϕ h x - x)‖ := by rw [Real.norm_eq_abs]
      _ ≤ |h⁻¹| * (η * ‖ϕ h x - x‖) := mul_le_mul_of_nonneg_left hMVT (abs_nonneg _)
      _ = η * (|h⁻¹| * ‖ϕ h x - x‖) := by ring
      _ = η * ‖h⁻¹ • (ϕ h x - x)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ η * M := mul_le_mul_of_nonneg_left hM_h.le hη.le
      _ = ε / 2 := by simp only [η]; field_simp
      _ < ε := half_lt_self hε
  have hLHS : Tendsto (fun h : ℝ ↦ h⁻¹ * (P h (ϕ h x) - P h x))
      (𝓝[≠] 0) (𝓝 (ODE.lieDeriv f pbar x)) := by
    have hL_tendsto : Tendsto (fun h : ℝ ↦ L (h⁻¹ • (ϕ h x - x))) (𝓝[≠] 0) (𝓝 (L (f x))) :=
      (L.continuous.tendsto (f x)).comp hϕ
    have hsum := hRem.add hL_tendsto
    rw [zero_add, ← ODE.lieDeriv_apply] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [map_smul, smul_eq_mul, map_sub]
    ring
  have hRHS : Tendsto (fun h : ℝ ↦ h⁻¹ * (P h (ϕ h x) - P h x))
      (𝓝[≠] 0) (𝓝 (cbar x * pbar x)) := by
    refine (hC.mul hP_val).congr' ?_
    filter_upwards [hDarb] with h hh
    rw [hh]
    ring
  exact tendsto_nhds_unique hLHS hRHS

/-- **Continuum-limit bridge (fixed function).** Specialization of
`ODE.lieDeriv_eq_of_discreteDarboux_tendsto_dep` to a step-size-independent function `p : E → ℝ`
that is continuously Fréchet differentiable near `x`. -/
theorem lieDeriv_eq_of_discreteDarboux_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ϕ : ℝ → E → E} {f : E → E} {p : E → ℝ} {C : ℝ → E → ℝ}
    {cbar : E → ℝ} {x : E}
    (hp_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ p y)
    (hp_fderiv : ContinuousAt (fderiv ℝ p) x)
    (hϕ : Tendsto (fun h ↦ h⁻¹ • (ϕ h x - x)) (𝓝[≠] 0) (𝓝 (f x)))
    (hDarb : ∀ᶠ h in 𝓝[≠] 0, p (ϕ h x) = C h x * p x)
    (hC : Tendsto (fun h ↦ (C h x - 1) / h) (𝓝[≠] 0) (𝓝 (cbar x))) :
    ODE.lieDeriv f p x = cbar x * p x :=
  lieDeriv_eq_of_discreteDarboux_tendsto_dep (P := fun _ y ↦ p y)
    tendsto_const_nhds (tendsto_snd.eventually hp_diff)
    (hp_fderiv.tendsto.comp tendsto_snd) hϕ hDarb hC

/-- Domain-level continuum-limit bridge from step-size-dependent discrete Darboux functions on
`U` to an analytic continuous Darboux function on `U`. -/
theorem isContinuousDarbouxOn_of_discreteDarboux_tendsto_dep {ι : Type*} [Fintype ι]
    {ϕ : ℝ → (ι → ℝ) → (ι → ℝ)} {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {P : ℝ → (ι → ℝ) → ℝ} {pbar : (ι → ℝ) → ℝ} {C : ℝ → (ι → ℝ) → ℝ}
    {cbar : (ι → ℝ) → ℝ}
    (hpbar_diff : ∀ x ∈ U, DifferentiableAt ℝ pbar x)
    (hP_val : ∀ x ∈ U, Tendsto (fun h ↦ P h x) (𝓝[≠] 0) (𝓝 (pbar x)))
    (hP_diff : ∀ x ∈ U, ∀ᶠ q : ℝ × (ι → ℝ) in 𝓝[≠] 0 ×ˢ 𝓝 x, DifferentiableAt ℝ (P q.1) q.2)
    (hP_fderiv : ∀ x ∈ U, Tendsto (fun q : ℝ × (ι → ℝ) ↦ fderiv ℝ (P q.1) q.2)
      (𝓝[≠] 0 ×ˢ 𝓝 x) (𝓝 (fderiv ℝ pbar x)))
    (hϕ : ∀ x ∈ U, Tendsto (fun h ↦ h⁻¹ • (ϕ h x - x)) (𝓝[≠] 0) (𝓝 (f x)))
    (hDarb : ∀ x ∈ U, ∀ᶠ h in 𝓝[≠] 0, IsDiscreteDarbouxFunOn (ϕ h) U (P h) (C h))
    (hC : ∀ x ∈ U, Tendsto (fun h ↦ (C h x - 1) / h) (𝓝[≠] 0) (𝓝 (cbar x))) :
    IsContinuousDarbouxOn f U pbar cbar := by
  refine isContinuousDarbouxOn_iff.mpr fun x hx ↦ ⟨hpbar_diff x hx, ?_⟩
  refine lieDeriv_eq_of_discreteDarboux_tendsto_dep (hP_val x hx) (hP_diff x hx)
    (hP_fderiv x hx) (hϕ x hx) ?_ (hC x hx)
  exact (hDarb x hx).mono fun h hh ↦ isDiscreteDarbouxFunOn_iff.mp hh x hx

/-- Domain-level continuum-limit bridge from discrete Darboux functions `p` along `ϕ h` on `U`
to an analytic continuous Darboux function on `U`. -/
theorem isContinuousDarbouxOn_of_discreteDarboux_tendsto {ι : Type*} [Fintype ι]
    {ϕ : ℝ → (ι → ℝ) → (ι → ℝ)} {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {p : (ι → ℝ) → ℝ} {C : ℝ → (ι → ℝ) → ℝ} {cbar : (ι → ℝ) → ℝ}
    (hp_diff : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ p y)
    (hp_fderiv : ∀ x ∈ U, ContinuousAt (fderiv ℝ p) x)
    (hϕ : ∀ x ∈ U, Tendsto (fun h ↦ h⁻¹ • (ϕ h x - x)) (𝓝[≠] 0) (𝓝 (f x)))
    (hDarb : ∀ x ∈ U, ∀ᶠ h in 𝓝[≠] 0, IsDiscreteDarbouxFunOn (ϕ h) U p (C h))
    (hC : ∀ x ∈ U, Tendsto (fun h ↦ (C h x - 1) / h) (𝓝[≠] 0) (𝓝 (cbar x))) :
    IsContinuousDarbouxOn f U p cbar := by
  refine isContinuousDarbouxOn_iff.mpr fun x hx ↦ ⟨(hp_diff x hx).self_of_nhds, ?_⟩
  refine lieDeriv_eq_of_discreteDarboux_tendsto (hp_diff x hx) (hp_fderiv x hx)
    (hϕ x hx) ?_ (hC x hx)
  exact (hDarb x hx).mono fun h hh ↦ isDiscreteDarbouxFunOn_iff.mp hh x hx

/-! ## 3. Discrete-to-Continuous Multiplicative Cofactor Sum and Divergence Bridge -/

/-- If each discrete cofactor `C r h` has infinitesimal slope `(C r h - 1) / h → cbar r` as
`h → 0` (`h ≠ 0`), then the finite product `∏ r ∈ s, C r h` has infinitesimal slope
`∑ r ∈ s, cbar r`. -/
theorem tendsto_finset_prod_slope_eq_sum {κ : Type*} (s : Finset κ) (C : κ → ℝ → ℝ)
    (cbar : κ → ℝ) (hC : ∀ r ∈ s, Tendsto (fun h : ℝ ↦ (C r h - 1) / h) (𝓝[≠] 0) (𝓝 (cbar r))) :
    Tendsto (fun h : ℝ ↦ ((∏ r ∈ s, C r h) - 1) / h) (𝓝[≠] 0) (𝓝 (∑ r ∈ s, cbar r)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, sub_self, zero_div, Finset.sum_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[≠] 0) (𝓝 0))
  | @insert a s ha ih =>
    have hCa_slope := hC a (Finset.mem_insert_self a s)
    have hCa_one : Tendsto (C a) (𝓝[≠] 0) (𝓝 1) := by
      have h1 : Tendsto (fun h : ℝ ↦ 1 + h * ((C a h - 1) / h))
          (𝓝[≠] 0) (𝓝 (1 + 0 * cbar a)) :=
        tendsto_const_nhds.add ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hCa_slope)
      rw [zero_mul, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : h ≠ 0 := hh
      field_simp
      ring
    have ih' := ih fun r hr ↦ hC r (Finset.mem_insert_of_mem hr)
    have hstep := (hCa_one.mul ih').add hCa_slope
    rw [one_mul, add_comm (∑ r ∈ s, cbar r), ← Finset.sum_insert ha] at hstep
    refine hstep.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := hh
    rw [Finset.prod_insert ha]
    field_simp
    ring

/-- If a quantity `J h` (such as a Jacobian determinant) eventually equals `∏ r ∈ s, C r h`
near `h = 0` (`h ≠ 0`) and has infinitesimal slope `(J h - 1) / h → d`, while each `C r h` has
infinitesimal slope `(C r h - 1) / h → cbar r`, then `∑ r ∈ s, cbar r = d`. -/
theorem sum_contCofactors_eq_of_prod_tendsto {κ : Type*} (s : Finset κ) (J : ℝ → ℝ)
    (C : κ → ℝ → ℝ) (cbar : κ → ℝ) (d : ℝ)
    (hJ_eq : ∀ᶠ h in 𝓝[≠] 0, J h = ∏ r ∈ s, C r h)
    (hJ_tendsto : Tendsto (fun h : ℝ ↦ (J h - 1) / h) (𝓝[≠] 0) (𝓝 d))
    (hC : ∀ r ∈ s, Tendsto (fun h : ℝ ↦ (C r h - 1) / h) (𝓝[≠] 0) (𝓝 (cbar r))) :
    ∑ r ∈ s, cbar r = d := by
  have hprod : Tendsto (fun h : ℝ ↦ ((∏ r ∈ s, C r h) - 1) / h) (𝓝[≠] 0) (𝓝 d) :=
    hJ_tendsto.congr' (hJ_eq.mono fun h hh ↦ by rw [hh])
  exact tendsto_nhds_unique (tendsto_finset_prod_slope_eq_sum s C cbar hC) hprod

/-! ## 4. Goriely's Multiplicative Darboux Calculus -/

/-- The analytic Lie derivative satisfies the Leibniz product rule at any point where both
factors are Fréchet differentiable. -/
theorem lieDeriv_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E)
    (p q : E → ℝ) (x : E) (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    ODE.lieDeriv f (fun y ↦ p y * q y) x =
      ODE.lieDeriv f p x * q x + p x * ODE.lieDeriv f q x := by
  have hfd : HasFDerivAt (fun y ↦ p y * q y) (p x • fderiv ℝ q x + q x • fderiv ℝ p x) x :=
    hp.hasFDerivAt.mul hq.hasFDerivAt
  rw [ODE.lieDeriv_apply, ODE.lieDeriv_apply, ODE.lieDeriv_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem differentiableAt_finset_prod {E ι' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι') {g : ι' → E → ℝ} {x : E}
    (hg : ∀ r ∈ s, DifferentiableAt ℝ (g r) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ r ∈ s, g r y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiableAt_const (1 : ℝ)
  | @insert a s ha ih =>
    have hprod : (fun y ↦ ∏ r ∈ insert a s, g r y) = fun y ↦ g a y * ∏ r ∈ s, g r y := by
      ext y; exact Finset.prod_insert ha
    rw [hprod]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun r hr ↦ hg r (Finset.mem_insert_of_mem hr))

private theorem differentiableAt_and_lieDeriv_finset_prod {ι k : Type*} [Fintype ι]
    (s : Finset k) (f : (ι → ℝ) → (ι → ℝ)) (g c : k → (ι → ℝ) → ℝ) (x : ι → ℝ)
    (hg : ∀ r ∈ s, DifferentiableAt ℝ (g r) x)
    (hlie : ∀ r ∈ s, ODE.lieDeriv f (g r) x = c r x * g r x) :
    DifferentiableAt ℝ (fun y ↦ ∏ r ∈ s, g r y) x ∧
      ODE.lieDeriv f (fun y ↦ ∏ r ∈ s, g r y) x = (∑ r ∈ s, c r x) * (∏ r ∈ s, g r x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨differentiableAt_const 1, ?_⟩
    simp only [Finset.prod_empty, ODE.lieDeriv_apply, fderiv_const_apply, zero_apply,
      Finset.sum_empty, zero_mul]
  | @insert a s ha ih =>
    have hga := hg a (Finset.mem_insert_self a s)
    obtain ⟨hgs_diff, hgs_lie⟩ := ih (fun r hr ↦ hg r (Finset.mem_insert_of_mem hr))
      (fun r hr ↦ hlie r (Finset.mem_insert_of_mem hr))
    have hprod_eq : (fun y ↦ ∏ r ∈ insert a s, g r y) = fun y ↦ g a y * ∏ r ∈ s, g r y := by
      ext y
      exact Finset.prod_insert ha
    rw [hprod_eq]
    refine ⟨hga.mul hgs_diff, ?_⟩
    rw [lieDeriv_mul f (g a) (fun y ↦ ∏ r ∈ s, g r y) x hga hgs_diff,
      hlie a (Finset.mem_insert_self a s), hgs_lie, Finset.sum_insert ha, Finset.prod_insert ha]
    ring

private theorem differentiableAt_and_lieDeriv_zpow_factor {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → (ι → ℝ)) (p cbar : (ι → ℝ) → ℝ) (m : ℤ) (x : ι → ℝ)
    (hp : DifferentiableAt ℝ p x) (hne : p x ≠ 0)
    (hlie : ODE.lieDeriv f p x = cbar x * p x) :
    DifferentiableAt ℝ (fun y ↦ p y ^ m) x ∧
      ODE.lieDeriv f (fun y ↦ p y ^ m) x = ((m : ℝ) * cbar x) * (p x ^ m) := by
  have hfd : HasFDerivAt (fun y ↦ p y ^ m)
      (((m : ℝ) * p x ^ (m - 1)) • fderiv ℝ p x) x :=
    (hasDerivAt_zpow m (p x) (.inl hne)).comp_hasFDerivAt x hp.hasFDerivAt
  refine ⟨hfd.differentiableAt, ?_⟩
  rw [ODE.lieDeriv_apply, hfd.fderiv, smul_apply, smul_eq_mul, ← ODE.lieDeriv_apply, hlie]
  calc
    (m : ℝ) * p x ^ (m - 1) * (cbar x * p x)
      = ((m : ℝ) * cbar x) * (p x ^ (m - 1) * p x) := by ring
    _ = ((m : ℝ) * cbar x) * p x ^ m := by
      rw [← zpow_add_one₀ hne, sub_add_cancel]

private theorem differentiableAt_and_lieDeriv_rpow_factor {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → (ι → ℝ)) (p cbar : (ι → ℝ) → ℝ) (a : ℝ) (x : ι → ℝ)
    (hp : DifferentiableAt ℝ p x) (hne : p x ≠ 0)
    (hlie : ODE.lieDeriv f p x = cbar x * p x) :
    DifferentiableAt ℝ (fun y ↦ Real.rpow (p y) a) x ∧
      ODE.lieDeriv f (fun y ↦ Real.rpow (p y) a) x = (a * cbar x) * Real.rpow (p x) a := by
  have hfd : HasFDerivAt (fun y ↦ Real.rpow (p y) a)
      ((a * Real.rpow (p x) (a - 1)) • fderiv ℝ p x) x :=
    hp.hasFDerivAt.rpow_const (.inl hne)
  refine ⟨hfd.differentiableAt, ?_⟩
  rw [ODE.lieDeriv_apply, hfd.fderiv, smul_apply, smul_eq_mul, ← ODE.lieDeriv_apply, hlie]
  calc
    a * Real.rpow (p x) (a - 1) * (cbar x * p x)
      = (a * cbar x) * (Real.rpow (p x) (a - 1) * p x) := by ring
    _ = (a * cbar x) * Real.rpow (p x) a := by
      change (a * cbar x) * (p x ^ (a - 1) * p x) = (a * cbar x) * p x ^ a
      rw [← Real.rpow_add_one hne, sub_add_cancel]

/-- An integer-power Darboux product `ODE.darbouxZPowProd p α` is Fréchet differentiable at `x`
whenever each factor `p r` is Fréchet differentiable and nonvanishing at `x`. -/
theorem differentiableAt_darbouxZPowProd {ι k : Type*} [Finite ι] [Fintype k]
    (p : k → (ι → ℝ) → ℝ) (α : k → ℤ) (x : ι → ℝ)
    (hp : ∀ r, DifferentiableAt ℝ (p r) x) (hne : ∀ r, p r x ≠ 0) :
    DifferentiableAt ℝ (darbouxZPowProd p α) x := by
  let _ := Fintype.ofFinite ι
  rw [darbouxZPowProd_def]
  exact differentiableAt_finset_prod Finset.univ fun r _ ↦ (hp r).zpow (.inl (hne r))

/-- **Goriely's multiplicative Darboux formula (integer exponents).** Along any vector field `f`,
if each `p r` is differentiable at `x`, nonvanishing at `x`, and satisfies
`ODE.lieDeriv f (p r) x = cbar r x * p r x`, then `darbouxZPowProd p α` has Lie derivative
`darbouxZPowCofactor cbar α x * darbouxZPowProd p α x`. -/
theorem lieDeriv_darbouxZPowProd {ι k : Type*} [Fintype ι] [Fintype k]
    (f : (ι → ℝ) → (ι → ℝ)) (p cbar : k → (ι → ℝ) → ℝ) (α : k → ℤ) (x : ι → ℝ)
    (hp : ∀ r, DifferentiableAt ℝ (p r) x) (hne : ∀ r, p r x ≠ 0)
    (hlie : ∀ r, ODE.lieDeriv f (p r) x = cbar r x * p r x) :
    ODE.lieDeriv f (darbouxZPowProd p α) x =
      darbouxZPowCofactor cbar α x * darbouxZPowProd p α x := by
  rw [darbouxZPowProd_apply, darbouxZPowCofactor_apply, darbouxZPowProd_def]
  exact (differentiableAt_and_lieDeriv_finset_prod Finset.univ f
    (fun r y ↦ p r y ^ α r) (fun r y ↦ (α r : ℝ) * cbar r y) x
    (fun r _ ↦ (differentiableAt_and_lieDeriv_zpow_factor f (p r) (cbar r) (α r) x
      (hp r) (hne r) (hlie r)).1)
    (fun r _ ↦ (differentiableAt_and_lieDeriv_zpow_factor f (p r) (cbar r) (α r) x
      (hp r) (hne r) (hlie r)).2)).2

/-- An integer-power Darboux product of nonvanishing analytic continuous Darboux functions on `U`
is an analytic continuous Darboux function on `U` with combined cofactor
`ODE.darbouxZPowCofactor cbar α`. -/
theorem isContinuousDarbouxOn_darbouxZPowProd {ι k : Type*} [Fintype ι] [Fintype k]
    {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} {p cbar : k → (ι → ℝ) → ℝ}
    (hp : ∀ r, IsContinuousDarbouxOn f U (p r) (cbar r))
    (hne : ∀ x ∈ U, ∀ r, p r x ≠ 0) (α : k → ℤ) :
    IsContinuousDarbouxOn f U (darbouxZPowProd p α) (darbouxZPowCofactor cbar α) := by
  refine isContinuousDarbouxOn_iff.mpr fun x hx ↦ ?_
  have hpx : ∀ r, DifferentiableAt ℝ (p r) x := fun r ↦ (isContinuousDarbouxOn_iff.mp (hp r) x hx).1
  have hliex : ∀ r, ODE.lieDeriv f (p r) x = cbar r x * p r x :=
    fun r ↦ (isContinuousDarbouxOn_iff.mp (hp r) x hx).2
  exact ⟨differentiableAt_darbouxZPowProd p α x hpx (hne x hx),
    lieDeriv_darbouxZPowProd f p cbar α x hpx (hne x hx) hliex⟩

/-- A real-power Darboux product `ODE.darbouxRPowProd p α` is Fréchet differentiable at `x`
whenever each factor `p r` is Fréchet differentiable and nonvanishing at `x`. -/
theorem differentiableAt_darbouxRPowProd {ι k : Type*} [Finite ι] [Fintype k]
    (p : k → (ι → ℝ) → ℝ) (α : k → ℝ) (x : ι → ℝ)
    (hp : ∀ r, DifferentiableAt ℝ (p r) x) (hne : ∀ r, p r x ≠ 0) :
    DifferentiableAt ℝ (darbouxRPowProd p α) x := by
  let _ := Fintype.ofFinite ι
  rw [darbouxRPowProd_def]
  exact differentiableAt_finset_prod Finset.univ fun r _ ↦ (hp r).rpow_const (.inl (hne r))

/-- **Goriely's multiplicative Darboux formula (real exponents).** Along any vector field `f`, if
each `p r` is differentiable at `x`, nonvanishing at `x`, and satisfies
`ODE.lieDeriv f (p r) x = cbar r x * p r x`, then `darbouxRPowProd p α` has Lie derivative
`darbouxRPowCofactor cbar α x * darbouxRPowProd p α x`. -/
theorem lieDeriv_darbouxRPowProd {ι k : Type*} [Fintype ι] [Fintype k]
    (f : (ι → ℝ) → (ι → ℝ)) (p cbar : k → (ι → ℝ) → ℝ) (α : k → ℝ) (x : ι → ℝ)
    (hp : ∀ r, DifferentiableAt ℝ (p r) x) (hne : ∀ r, p r x ≠ 0)
    (hlie : ∀ r, ODE.lieDeriv f (p r) x = cbar r x * p r x) :
    ODE.lieDeriv f (darbouxRPowProd p α) x =
      darbouxRPowCofactor cbar α x * darbouxRPowProd p α x := by
  rw [darbouxRPowProd_apply, darbouxRPowCofactor_apply, darbouxRPowProd_def]
  exact (differentiableAt_and_lieDeriv_finset_prod Finset.univ f
    (fun r y ↦ Real.rpow (p r y) (α r)) (fun r y ↦ α r * cbar r y) x
    (fun r _ ↦ (differentiableAt_and_lieDeriv_rpow_factor f (p r) (cbar r) (α r) x
      (hp r) (hne r) (hlie r)).1)
    (fun r _ ↦ (differentiableAt_and_lieDeriv_rpow_factor f (p r) (cbar r) (α r) x
      (hp r) (hne r) (hlie r)).2)).2

/-- A real-power Darboux product of nonvanishing analytic continuous Darboux functions on `U` is
an analytic continuous Darboux function on `U` with combined cofactor
`ODE.darbouxRPowCofactor cbar α`. -/
theorem isContinuousDarbouxOn_darbouxRPowProd {ι k : Type*} [Fintype ι] [Fintype k]
    {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} {p cbar : k → (ι → ℝ) → ℝ}
    (hp : ∀ r, IsContinuousDarbouxOn f U (p r) (cbar r))
    (hne : ∀ x ∈ U, ∀ r, p r x ≠ 0) (α : k → ℝ) :
    IsContinuousDarbouxOn f U (darbouxRPowProd p α) (darbouxRPowCofactor cbar α) := by
  refine isContinuousDarbouxOn_iff.mpr fun x hx ↦ ?_
  have hpx : ∀ r, DifferentiableAt ℝ (p r) x := fun r ↦ (isContinuousDarbouxOn_iff.mp (hp r) x hx).1
  have hliex : ∀ r, ODE.lieDeriv f (p r) x = cbar r x * p r x :=
    fun r ↦ (isContinuousDarbouxOn_iff.mp (hp r) x hx).2
  exact ⟨differentiableAt_darbouxRPowProd p α x hpx (hne x hx),
    lieDeriv_darbouxRPowProd f p cbar α x hpx (hne x hx) hliex⟩

/-! ## 5. Trajectory Implications along Integral Curves -/

/-- Along an integral curve `γ` of `f` remaining in `U`, any analytic continuous Darboux
function `p` with cofactor `cbar` satisfies the scalar linear differential equation
`(p ∘ γ)'(t) = cbar(γ(t)) * p(γ(t))` within `J`. -/
theorem IsContinuousDarbouxOn.hasDerivWithinAt_comp {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} {p cbar : (ι → ℝ) → ℝ}
    (hp : IsContinuousDarbouxOn f U p cbar) {γ : ℝ → (ι → ℝ)} {J : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ f) J) (hγU : ∀ t ∈ J, γ t ∈ U)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun u ↦ p (γ u)) (cbar (γ t) * p (γ t)) J t := by
  obtain ⟨hdiff, hlie⟩ := isContinuousDarbouxOn_iff.mp hp (γ t) (hγU t ht)
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
  rwa [← ODE.lieDeriv_apply, hlie] at hcomp

/-- **Integrating-factor evolution along trajectories.** On an order-connected time set `J`, if
`u ↦ cbar (γ u)` is continuous on `J`, then `p (γ t) = exp (∫ u in s..t, cbar (γ u)) * p (γ s)`
for all `s, t ∈ J`. -/
theorem IsContinuousDarbouxOn.eq_exp_integral_mul {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} {p cbar : (ι → ℝ) → ℝ}
    (hp : IsContinuousDarbouxOn f U p cbar) {γ : ℝ → (ι → ℝ)} {J : Set ℝ}
    (hJc : J.OrdConnected) (hcbar : ContinuousOn (fun u ↦ cbar (γ u)) J)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ f) J) (hγU : ∀ u ∈ J, γ u ∈ U)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    p (γ t) = Real.exp (∫ u in s..t, cbar (γ u)) * p (γ s) :=
  TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJc hcbar
    (fun _ hu ↦ hp.hasDerivWithinAt_comp hγ hγU hu) hs ht

/-- **Invariant hypersurface property.** Along an integral curve in `U` with continuous cofactor
`cbar ∘ γ` on an order-connected set `J`, `p (γ t) ≠ 0` if and only if `p (γ s) ≠ 0`; in
particular, the zero locus `{x ∈ U | p x = 0}` is invariant along trajectories. -/
theorem IsContinuousDarbouxOn.ne_zero_iff {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} {p cbar : (ι → ℝ) → ℝ}
    (hp : IsContinuousDarbouxOn f U p cbar) {γ : ℝ → (ι → ℝ)} {J : Set ℝ}
    (hJc : J.OrdConnected) (hcbar : ContinuousOn (fun u ↦ cbar (γ u)) J)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ f) J) (hγU : ∀ u ∈ J, γ u ∈ U)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    p (γ t) ≠ 0 ↔ p (γ s) ≠ 0 := by
  refine ⟨fun hne ↦ ?_, fun hne ↦ ?_⟩
  · rw [hp.eq_exp_integral_mul hJc hcbar hγ hγU hs ht] at hne
    exact right_ne_zero_of_mul hne
  · rw [hp.eq_exp_integral_mul hJc hcbar hγ hγU ht hs] at hne
    exact right_ne_zero_of_mul hne

/-- **First integral conservation.** If the cofactor `cbar` vanishes identically on `U`, then `p`
is constant along every integral curve `γ` on an order-connected time set `J` remaining in `U`. -/
theorem IsContinuousDarbouxOn.first_integral {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} {p cbar : (ι → ℝ) → ℝ}
    (hp : IsContinuousDarbouxOn f U p cbar) {γ : ℝ → (ι → ℝ)} {J : Set ℝ}
    (hJc : J.OrdConnected) (hcbar0 : ∀ x ∈ U, cbar x = 0)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ f) J) (hγU : ∀ u ∈ J, γ u ∈ U)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    p (γ t) = p (γ s) := by
  have hcont : ContinuousOn (fun u ↦ cbar (γ u)) J :=
    continuousOn_const.congr fun u hu ↦ hcbar0 (γ u) (hγU u hu)
  rw [hp.eq_exp_integral_mul hJc hcont hγ hγU hs ht]
  have hint : (∫ u in s..t, cbar (γ u)) = 0 := by
    have hcongr : (∫ u in s..t, cbar (γ u)) = ∫ _ in s..t, (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu ↦ hcbar0 (γ u) (hγU u (hJc.uIcc_subset hs ht hu))
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hint, Real.exp_zero, one_mul]

/-- **Exponential trajectory law (two-time form).** If the cofactor equals a constant `c` on `U`,
then `p (γ t) = p (γ s) * exp (c * (t - s))` for all `s, t ∈ J`. -/
theorem IsContinuousDarbouxOn.eq_mul_exp_const_sub {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} {p cbar : (ι → ℝ) → ℝ} {c : ℝ}
    (hp : IsContinuousDarbouxOn f U p cbar) {γ : ℝ → (ι → ℝ)} {J : Set ℝ}
    (hJc : J.OrdConnected) (hcbar : ∀ x ∈ U, cbar x = c)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ f) J) (hγU : ∀ u ∈ J, γ u ∈ U)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    p (γ t) = p (γ s) * Real.exp (c * (t - s)) := by
  have hcont : ContinuousOn (fun u ↦ cbar (γ u)) J :=
    continuousOn_const.congr fun u hu ↦ hcbar (γ u) (hγU u hu)
  rw [hp.eq_exp_integral_mul hJc hcont hγ hγU hs ht, mul_comm]
  have hint : (∫ u in s..t, cbar (γ u)) = c * (t - s) := by
    have hcongr : (∫ u in s..t, cbar (γ u)) = ∫ _ in s..t, c :=
      intervalIntegral.integral_congr fun u hu ↦ hcbar (γ u) (hγU u (hJc.uIcc_subset hs ht hu))
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hint]

/-- **Exponential trajectory law (initial-value form at `t = 0`).** If `0 ∈ J` and the cofactor
equals a constant `c` on `U`, then `p (γ t) = p (γ 0) * exp (c * t)` for all `t ∈ J`. -/
theorem IsContinuousDarbouxOn.eq_mul_exp_const {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} {p cbar : (ι → ℝ) → ℝ} {c : ℝ}
    (hp : IsContinuousDarbouxOn f U p cbar) {γ : ℝ → (ι → ℝ)} {J : Set ℝ}
    (hJc : J.OrdConnected) (hcbar : ∀ x ∈ U, cbar x = c)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ f) J) (hγU : ∀ u ∈ J, γ u ∈ U)
    (h0 : (0 : ℝ) ∈ J) {t : ℝ} (ht : t ∈ J) :
    p (γ t) = p (γ 0) * Real.exp (c * t) := by
  simpa only [sub_zero] using hp.eq_mul_exp_const_sub hJc hcbar hγ hγU h0 ht

end ODE

end
