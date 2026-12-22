module

public import PaperLib.Analysis.PDE.SturmLiouville.RobinOscillation
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# One-Dimensional Sturm--Liouville Robin and Periodic Eigenvalue Spectra

This module classifies eigenvalues, eigenfunctions, eigenspace dimensions, nodal signs, and
drift-induced spectral collapse for one-dimensional advection--diffusion operators
$-d\varphi'' - b\varphi' = \lambda\varphi$ under outward-normal and co-oriented Robin boundary
conditions on $[0, \ell]$ ($\ell > 0$) and under $T$-periodic boundary conditions on $\mathbb{R}$
($T > 0$) under standard Lean axioms:

1. **Outward-normal and co-oriented Robin problems on $[0, \ell]$**: strict positivity and
   simplicity of eigenvalues for $\sigma > 0$, exact characteristic matching
   `robinMatch ℓ σ d b lam = 0`, Dirichlet non-coincidence, complete spectral enumeration by a
   strictly increasing interlacing sequence $(\lambda_n^{\mathrm{R}})_{n \ge 0}$ with
   $0 < \lambda_0^{\mathrm{R}} < \lambda_1^{\mathrm{D}}$, strict sign definiteness on $[0, \ell]$
   of ground-state eigenfunctions and strict interior sign change of excited eigenfunctions,
   non-existence when $d = 0$ and $b \neq 0$, an explicit zero-eigenvalue witness at
   $\sigma = -\ell/2$ ($b = 0$), and an explicit nonzero eigenpair at $d = 0$ under co-oriented
   boundary conditions $\varphi + \sigma\varphi' = 0$.
2. **Periodic problem on $\mathbb{R}$**: exact spectral classification $\lambda_n = d n^2$
   ($n \in \mathbb{N}$) for $b = 0$ and $T = 2\pi$ via Fourier coefficient completeness,
   multiplicity $1$ for $\lambda_0 = 0$ and multiplicity $2$ (spanned by $\cos(nx)$ and
   $\sin(nx)$) for $n \ge 1$, and drift spectral collapse to $\lambda = 0$ (constant
   eigenfunctions only) whenever $b \neq 0$.

## Main declarations

* `SturmLiouville.IsRobinEigenpair1D`, `SturmLiouville.isRobinEigenpair1D_def`,
  `SturmLiouville.isRobinEigenpair1D_iff`, `SturmLiouville.IsRobinEigenvalue1D`,
  `SturmLiouville.isRobinEigenvalue1D_def`, `SturmLiouville.isRobinEigenvalue1D_iff`,
  `SturmLiouville.pos_of_isRobinEigenvalue1D`, `SturmLiouville.not_isRobinEigenvalue1D_zero`,
  `SturmLiouville.exists_smul_eq_of_isRobinEigenpair1D`,
  `SturmLiouville.isRobinEigenvalue1D_iff_robinMatch_eq_zero`,
  `SturmLiouville.not_isRobinEigenvalue1D_dirichletEigenval1D`,
  `SturmLiouville.exists_robinEigenvalue1D_seq`,
  `SturmLiouville.exists_pos_or_neg_of_isRobinEigenpair1D_groundState`,
  `SturmLiouville.exists_pos_and_neg_robinEigenpair1D_succ`,
  `SturmLiouville.not_isRobinEigenvalue1D_zero_diffusion_of_ne`,
  `SturmLiouville.isRobinEigenpair1D_zero_neg_half_length`,
  `SturmLiouville.IsFixedRobinEigenpair1D`, `SturmLiouville.isFixedRobinEigenpair1D_def`,
  `SturmLiouville.isFixedRobinEigenpair1D_iff`,
  `SturmLiouville.isFixedRobinEigenpair1D_zero_diffusion`.
* `SturmLiouville.IsPeriodicEigenpair1D`, `SturmLiouville.isPeriodicEigenpair1D_def`,
  `SturmLiouville.isPeriodicEigenpair1D_iff`, `SturmLiouville.IsPeriodicEigenvalue1D`,
  `SturmLiouville.isPeriodicEigenvalue1D_def`, `SturmLiouville.isPeriodicEigenvalue1D_iff`,
  `SturmLiouville.isPeriodicEigenpair1D_cos`, `SturmLiouville.isPeriodicEigenpair1D_sin`,
  `SturmLiouville.isPeriodicEigenvalue1D_noDrift_iff`,
  `SturmLiouville.eq_const_of_isPeriodicEigenpair1D_zero`,
  `SturmLiouville.exists_cos_sin_of_isPeriodicEigenpair1D`,
  `SturmLiouville.eq_const_and_zero_of_isPeriodicEigenpair1D_of_drift_ne_zero`,
  `SturmLiouville.isPeriodicEigenvalue1D_of_drift_ne_zero`,
  `SturmLiouville.not_isPeriodicEigenvalue1D_pos_of_drift_ne_zero`.

## References

* Yurij Salmaniw, Alexander P Browning, *Structural identifiability of linear-in-parameter
  parabolic PDEs through auxiliary elliptic operators*, arXiv:2411.17553 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace SturmLiouville

/-! ### Private Calculus, ODE, and Integral Helpers -/

private lemma iteratedDeriv_two_const (c x : ℝ) :
    iteratedDeriv 2 (fun _ : ℝ ↦ c) x = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; simp

private lemma hasDerivAt_rexp_mul (r x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (r * t)) (r * Real.exp (r * x)) x := by
  simpa only [mul_one, mul_comm (Real.exp _)] using ((hasDerivAt_id' x).const_mul r).exp

private lemma hasDerivAt_sin_mul (ω x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (ω * Real.cos (ω * x)) x := by
  simpa only [mul_one, mul_comm (Real.cos _)] using ((hasDerivAt_id' x).const_mul ω).sin

private lemma hasDerivAt_cos_mul (ω x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-(ω * Real.sin (ω * x))) x := by
  convert ((hasDerivAt_id' x).const_mul ω).cos using 1; simp only [mul_one]; ring

private lemma iteratedDeriv_two_sin_mul (ω x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.sin (ω * t)) x = -(ω ^ 2 * Real.sin (ω * x)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun t : ℝ ↦ Real.sin (ω * t)) = fun t : ℝ ↦ ω * Real.cos (ω * t) from
      funext fun t ↦ (hasDerivAt_sin_mul ω t).deriv]
  have h : HasDerivAt (fun t : ℝ ↦ ω * Real.cos (ω * t)) (-(ω ^ 2 * Real.sin (ω * x))) x := by
    convert (hasDerivAt_cos_mul ω x).const_mul ω using 1; generalize Real.sin (ω * x) = s; ring
  exact h.deriv

private lemma iteratedDeriv_two_cos_mul (ω x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.cos (ω * t)) x = -(ω ^ 2 * Real.cos (ω * x)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun t : ℝ ↦ Real.cos (ω * t)) = fun t : ℝ ↦ -(ω * Real.sin (ω * t)) from
      funext fun t ↦ (hasDerivAt_cos_mul ω t).deriv,
    show (fun t : ℝ ↦ -(ω * Real.sin (ω * t))) = fun t : ℝ ↦ -ω * Real.sin (ω * t) from
      funext fun t ↦ by ring,
    ((hasDerivAt_sin_mul ω x).const_mul (-ω)).deriv]
  ring

private lemma hasDerivAt_of_contDiff_two {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (x : ℝ) :
    HasDerivAt φ (deriv φ x) x ∧ HasDerivAt (deriv φ) (iteratedDeriv 2 φ x) x := by
  refine ⟨(hφ.differentiable (by norm_num) x).hasDerivAt, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hφ.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt

private lemma eq_of_hasDerivAt_zero_on_Icc {f : ℝ → ℝ} {a b x y : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : f x = f y := by
  have hmono : MonotoneOn f (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hf t (interior_subset ht)).deriv]
  have hanti : AntitoneOn f (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hf t (interior_subset ht)).deriv]
  rcases le_total x y with hxy | hyx
  · exact le_antisymm (hmono hx hy hxy) (hanti hx hy hxy)
  · exact le_antisymm (hanti hy hx hyx) (hmono hy hx hyx)

private lemma eqOn_Icc_zero_of_intervalIntegral_eq_zero {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hint : ∫ x in a..b, g x = 0) : Set.EqOn g 0 (Set.Icc a b) := by
  have hae : g =ᵐ[MeasureTheory.volume.restrict (Set.Ioc a b)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
      (Filter.Eventually.of_forall hg_nonneg) (hg_cont.intervalIntegrable a b)).mp hint
  have hIoo : Set.EqOn g 0 (Set.Ioo a b) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq
      (MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae)
      isOpen_Ioo hg_cont.continuousOn continuousOn_const
  exact hIoo.of_subset_closure hg_cont.continuousOn continuousOn_const
    Set.Ioo_subset_Icc_self (closure_Ioo hab.ne).ge

private lemma intervalIntegral_pos_of_nonneg_of_ne_zero {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ x, 0 ≤ g x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hgx₀ : g x₀ ≠ 0) : 0 < ∫ x in a..b, g x := by
  rcases eq_or_lt_of_le (intervalIntegral.integral_nonneg hab.le fun x _ ↦ hg_nonneg x) with
    heq | hpos
  · exact False.elim (hgx₀ (eqOn_Icc_zero_of_intervalIntegral_eq_zero hab hg_cont
      hg_nonneg heq.symm hx₀))
  · exact hpos

private lemma eq_zero_on_Icc_of_zero_diffusion_ode {ℓ b lam x₀ : ℝ} (hb : b ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsol : ∀ x ∈ Set.Icc 0 ℓ, b * deriv φ x + lam * φ x = 0)
    (hx₀ : x₀ ∈ Set.Icc 0 ℓ) (hφx₀ : φ x₀ = 0) :
    ∀ x ∈ Set.Icc 0 ℓ, φ x = 0 := by
  let F : ℝ → ℝ := fun t ↦ Real.exp ((lam / b) * t) * φ t
  have hF_deriv : ∀ t ∈ Set.Icc 0 ℓ, HasDerivAt F 0 t := fun t ht ↦ by
    have hprod := (hasDerivAt_rexp_mul (lam / b) t).fun_mul
      (hφ.differentiable one_ne_zero t).hasDerivAt
    have hzero : (lam / b) * Real.exp ((lam / b) * t) * φ t +
        Real.exp ((lam / b) * t) * deriv φ t = 0 := by
      have hode := hsol t ht
      calc
        (lam / b) * Real.exp ((lam / b) * t) * φ t + Real.exp ((lam / b) * t) * deriv φ t
            = (Real.exp ((lam / b) * t) / b) * (b * deriv φ t + lam * φ t) := by
              field_simp [hb]; ring
        _ = 0 := by rw [hode, mul_zero]
    exact hzero ▸ hprod
  intro x hx
  have hFx : F x = F x₀ := eq_of_hasDerivAt_zero_on_Icc hF_deriv hx hx₀
  have hFx₀ : F x₀ = 0 := by dsimp only [F]; rw [hφx₀, mul_zero]
  rw [hFx₀] at hFx; exact (mul_eq_zero.mp hFx).resolve_left (Real.exp_ne_zero _)

private lemma hasDerivAt_integratingFactor_energy {d b lam : ℝ} (hd : d ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {s : Set ℝ}
    (hsol : ∀ x ∈ s, advDiffOp1D d b lam φ x = 0) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (fun t : ℝ ↦ d * Real.exp (b * t / d) * φ t * deriv φ t)
      (d * Real.exp (b * x / d) * deriv φ x ^ 2 -
        lam * Real.exp (b * x / d) * φ x ^ 2) x := by
  obtain ⟨hd1, hd2⟩ := hasDerivAt_of_contDiff_two hφ x
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (b * t / d))
      ((b / d) * Real.exp (b * x / d)) x := by
    convert hasDerivAt_rexp_mul (b / d) x using 3 <;> ring
  have h1 : HasDerivAt (fun t : ℝ ↦ d * Real.exp (b * t / d) * φ t)
      (b * Real.exp (b * x / d) * φ x + d * Real.exp (b * x / d) * deriv φ x) x := by
    convert (hexp.const_mul d).fun_mul hd1 using 1; field_simp [hd]
  have hode := hsol x hx; rw [advDiffOp1D_apply] at hode
  have hsub : d * iteratedDeriv 2 φ x + b * deriv φ x = -lam * φ x := by linarith
  convert h1.fun_mul hd2 using 1
  calc
    d * Real.exp (b * x / d) * deriv φ x ^ 2 - lam * Real.exp (b * x / d) * φ x ^ 2
        = Real.exp (b * x / d) * φ x * (-lam * φ x) +
            d * Real.exp (b * x / d) * deriv φ x ^ 2 := by ring
    _ = Real.exp (b * x / d) * φ x * (d * iteratedDeriv 2 φ x + b * deriv φ x) +
          d * Real.exp (b * x / d) * deriv φ x ^ 2 := by rw [hsub]
    _ = (b * Real.exp (b * x / d) * φ x + d * Real.exp (b * x / d) * deriv φ x) * deriv φ x +
          d * Real.exp (b * x / d) * φ x * iteratedDeriv 2 φ x := by ring

/-! ### 1. Outward-Normal and Co-Oriented Robin Eigenproblems on `[0, ℓ]` -/

/-- Predicate stating that $(\lambda, \varphi)$ is a classical $C^2$ outward-normal Robin
eigenpair of `advDiffOp1D d b lam` on $[0, \ell]$ with parameter $\sigma$:
$\varphi(0) - \sigma\varphi'(0) = 0$ and $\varphi(\ell) + \sigma\varphi'(\ell) = 0$. -/
def IsRobinEigenpair1D (ℓ σ d b lam : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ (∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b lam φ x = 0) ∧
    φ 0 - σ * deriv φ 0 = 0 ∧ φ ℓ + σ * deriv φ ℓ = 0 ∧ ∃ x ∈ Set.Icc 0 ℓ, φ x ≠ 0

/-- Definitional unfolding of `IsRobinEigenpair1D`. -/
theorem isRobinEigenpair1D_def (ℓ σ d b lam : ℝ) (φ : ℝ → ℝ) :
    IsRobinEigenpair1D ℓ σ d b lam φ =
      (ContDiff ℝ 2 φ ∧ (∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b lam φ x = 0) ∧
        φ 0 - σ * deriv φ 0 = 0 ∧ φ ℓ + σ * deriv φ ℓ = 0 ∧ ∃ x ∈ Set.Icc 0 ℓ, φ x ≠ 0) := by
  rfl

/-- Characterization of `IsRobinEigenpair1D`. -/
theorem isRobinEigenpair1D_iff (ℓ σ d b lam : ℝ) (φ : ℝ → ℝ) :
    IsRobinEigenpair1D ℓ σ d b lam φ ↔
      ContDiff ℝ 2 φ ∧ (∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b lam φ x = 0) ∧
        φ 0 - σ * deriv φ 0 = 0 ∧ φ ℓ + σ * deriv φ ℓ = 0 ∧ ∃ x ∈ Set.Icc 0 ℓ, φ x ≠ 0 :=
  Iff.rfl

/-- Predicate stating that $\lambda$ is a classical outward-normal Robin eigenvalue of
`advDiffOp1D d b` on $[0, \ell]$ with parameter $\sigma$. -/
def IsRobinEigenvalue1D (ℓ σ d b lam : ℝ) : Prop :=
  ∃ φ, IsRobinEigenpair1D ℓ σ d b lam φ

/-- Definitional unfolding of `IsRobinEigenvalue1D`. -/
theorem isRobinEigenvalue1D_def (ℓ σ d b lam : ℝ) :
    IsRobinEigenvalue1D ℓ σ d b lam = ∃ φ, IsRobinEigenpair1D ℓ σ d b lam φ := by
  rfl

/-- Characterization of `IsRobinEigenvalue1D` via existence of a Robin eigenpair. -/
theorem isRobinEigenvalue1D_iff (ℓ σ d b lam : ℝ) :
    IsRobinEigenvalue1D ℓ σ d b lam ↔ ∃ φ, IsRobinEigenpair1D ℓ σ d b lam φ :=
  Iff.rfl

/-- Strict positivity of outward-normal Robin eigenvalues when $\ell > 0$, $\sigma > 0$, and
$d > 0$, proved via the self-adjoint Sturm--Liouville integrating factor $\mathrm{e}^{bx/d}$. -/
theorem pos_of_isRobinEigenvalue1D {ℓ σ d b lam : ℝ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d) (hlam : IsRobinEigenvalue1D ℓ σ d b lam) :
    0 < lam := by
  obtain ⟨φ, hφ_cont, hφ_ode, hbc0, hbcℓ, x₀, hx₀, hφx₀⟩ := hlam
  have hφ'_cont : Continuous (deriv φ) := (hφ_cont.deriv' (n := 1)).continuous
  let w : ℝ → ℝ := fun x ↦ Real.exp (b * x / d)
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const d)
  let g₁ : ℝ → ℝ := fun x ↦ w x * φ x ^ 2
  let g₂ : ℝ → ℝ := fun x ↦ w x * deriv φ x ^ 2
  have hg₁_cont : Continuous g₁ := hw_cont.mul (hφ_cont.continuous.pow 2)
  have hg₂_cont : Continuous g₂ := hw_cont.mul (hφ'_cont.pow 2)
  have hint_sub : (d * ∫ x in (0 : ℝ)..ℓ, g₂ x) - lam * ∫ x in (0 : ℝ)..ℓ, g₁ x =
      d * w ℓ * φ ℓ * deriv φ ℓ - d * w 0 * φ 0 * deriv φ 0 := by
    have hderiv : ∀ x ∈ Set.uIcc 0 ℓ,
        HasDerivAt (fun t : ℝ ↦ d * Real.exp (b * t / d) * φ t * deriv φ t)
          (d * g₂ x - lam * g₁ x) x := fun x hx ↦ by
      have hd0 := hasDerivAt_integratingFactor_energy hd.ne' hφ_cont hφ_ode
        (Set.uIcc_of_le hℓ.le ▸ hx)
      have hval : d * Real.exp (b * x / d) * deriv φ x ^ 2 -
          lam * Real.exp (b * x / d) * φ x ^ 2 = d * g₂ x - lam * g₁ x := by
        dsimp only [g₁, g₂, w]; ring
      exact hval ▸ hd0
    have hint : IntervalIntegrable (fun x : ℝ ↦ d * g₂ x - lam * g₁ x)
        MeasureTheory.volume 0 ℓ :=
      ((hg₂_cont.const_mul d).fun_sub (hg₁_cont.const_mul lam)).intervalIntegrable 0 ℓ
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_sub (hg₂_cont.const_mul d |>.intervalIntegrable 0 ℓ)
      (hg₁_cont.const_mul lam |>.intervalIntegrable 0 ℓ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at heq
    exact heq
  have hφ0_eq : φ 0 = σ * deriv φ 0 := sub_eq_zero.mp hbc0
  have hφℓ_eq : φ ℓ = -(σ * deriv φ ℓ) := eq_neg_of_add_eq_zero_left hbcℓ
  have hw0 : w 0 = 1 := by simp [w]
  have henergy : lam * ∫ x in (0 : ℝ)..ℓ, g₁ x =
      d * σ * (w ℓ * deriv φ ℓ ^ 2 + deriv φ 0 ^ 2) + d * ∫ x in (0 : ℝ)..ℓ, g₂ x := by
    rw [hφ0_eq, hφℓ_eq, hw0] at hint_sub; linarith
  have hI₁_pos : 0 < ∫ x in (0 : ℝ)..ℓ, g₁ x :=
    intervalIntegral_pos_of_nonneg_of_ne_zero hℓ hg₁_cont
      (fun x ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hx₀
      (mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 hφx₀))
  have hI₂_nonneg : 0 ≤ ∫ x in (0 : ℝ)..ℓ, g₂ x :=
    intervalIntegral.integral_nonneg hℓ.le
      fun x _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hbd_nonneg : 0 ≤ d * σ * (w ℓ * deriv φ ℓ ^ 2 + deriv φ 0 ^ 2) := by
    have hwℓ : 0 ≤ w ℓ := (Real.exp_pos _).le; positivity
  have hlam_nonneg : 0 ≤ lam := by
    have hmul : 0 ≤ lam * ∫ x in (0 : ℝ)..ℓ, g₁ x := by
      rw [henergy]; exact add_nonneg hbd_nonneg (mul_nonneg hd.le hI₂_nonneg)
    exact nonneg_of_mul_nonneg_left hmul hI₁_pos
  refine lt_of_le_of_ne hlam_nonneg fun hlam0 ↦ ?_
  rw [← hlam0, zero_mul] at henergy
  have hI₂_zero : ∫ x in (0 : ℝ)..ℓ, g₂ x = 0 := by
    by_contra! hne
    have hpos : 0 < ∫ x in (0 : ℝ)..ℓ, g₂ x := lt_of_le_of_ne hI₂_nonneg hne.symm
    linarith [mul_pos hd hpos]
  have hg₂_zero := eqOn_Icc_zero_of_intervalIntegral_eq_zero hℓ hg₂_cont
    (fun x ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hI₂_zero
  have hderiv_zero : ∀ x ∈ Set.Icc 0 ℓ, deriv φ x = 0 := fun x hx ↦
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (hg₂_zero hx)).resolve_left (Real.exp_ne_zero _))
  have hconst : φ x₀ = φ 0 := eq_of_hasDerivAt_zero_on_Icc
    (fun t ht ↦ by
      rw [← hderiv_zero t ht]
      exact (hφ_cont.differentiable (by norm_num) t).hasDerivAt)
    hx₀ ⟨le_rfl, hℓ.le⟩
  rw [hφ0_eq, hderiv_zero 0 ⟨le_rfl, hℓ.le⟩, mul_zero] at hconst; exact hφx₀ hconst

/-- Zero is never an outward-normal Robin eigenvalue when $\ell > 0$, $\sigma > 0$, and
$d > 0$. -/
theorem not_isRobinEigenvalue1D_zero {ℓ σ d b : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d) :
    ¬ IsRobinEigenvalue1D ℓ σ d b 0 :=
  fun h0 ↦ (pos_of_isRobinEigenvalue1D hℓ hσ hd h0).false

/-- Simplicity of outward-normal Robin eigenspaces on $[0, \ell]$ for $\ell > 0$, $d > 0$,
and any $\sigma \in \mathbb{R}$. -/
theorem exists_smul_eq_of_isRobinEigenpair1D {ℓ σ d b lam : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d)
    {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : IsRobinEigenpair1D ℓ σ d b lam φ₁)
    (hφ₂ : IsRobinEigenpair1D ℓ σ d b lam φ₂) :
    ∃ α : ℝ, ∀ x ∈ Set.Icc 0 ℓ, φ₂ x = α * φ₁ x := by
  obtain ⟨hφ₁_cont, hφ₁_ode, hbc1, _, x₁, hx₁, hφ₁x₁⟩ := hφ₁
  obtain ⟨hφ₂_cont, hφ₂_ode, hbc2, _, _⟩ := hφ₂
  have hw0 : TauCeti.scalarWronskian φ₁ (deriv φ₁) φ₂ (deriv φ₂) 0 = 0 := by
    rw [TauCeti.scalarWronskian_apply, sub_eq_zero.mp hbc1, sub_eq_zero.mp hbc2]; ring
  exact exists_smul_eq_of_advDiffOp1D_eq_zero hd hφ₁_cont hφ₂_cont hφ₁_ode hφ₂_ode
    ⟨0, ⟨le_rfl, hℓ.le⟩, hw0⟩ ⟨x₁, hx₁, hφ₁x₁⟩

private lemma isRobinEigenpair1D_robinTrial_of_match_eq_zero
    {ℓ σ d b lam : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d)
    (hmatch : robinMatch ℓ σ d b lam = 0) :
    IsRobinEigenpair1D ℓ σ d b lam (robinTrial σ d b lam) :=
  ⟨contDiff_robinTrial σ d b lam, fun x _ ↦ advDiffOp1D_robinTrial_eq_zero hd.ne' x,
    by rw [robinTrial_zero, deriv_robinTrial_zero, mul_one, sub_self],
    by rw [← robinMatch_eq_bc, hmatch],
    0, ⟨le_rfl, hℓ.le⟩, by rw [robinTrial_zero]; exact hσ.ne'⟩

/-- Exact characterization of outward-normal Robin eigenvalues on $[0, \ell]$
($\ell, \sigma, d > 0$) as roots of the canonical shooting matching functional `robinMatch`. -/
theorem isRobinEigenvalue1D_iff_robinMatch_eq_zero {ℓ σ d b lam : ℝ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d) :
    IsRobinEigenvalue1D ℓ σ d b lam ↔ robinMatch ℓ σ d b lam = 0 := by
  refine ⟨?_, fun h ↦ ⟨robinTrial σ d b lam,
    isRobinEigenpair1D_robinTrial_of_match_eq_zero hℓ hσ hd h⟩⟩
  rintro ⟨φ, hφ_cont, hφ_ode, hbc0, hbcℓ, x₀, hx₀, hφx₀⟩
  have ht_cont := contDiff_robinTrial σ d b lam
  have ht_ode : ∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b lam (robinTrial σ d b lam) x = 0 :=
    fun x _ ↦ advDiffOp1D_robinTrial_eq_zero hd.ne' x
  have ht0 : robinTrial σ d b lam 0 = σ := robinTrial_zero σ d b lam
  have htd0 : deriv (robinTrial σ d b lam) 0 = 1 := deriv_robinTrial_zero σ d b lam
  have hw0 : TauCeti.scalarWronskian (robinTrial σ d b lam)
      (deriv (robinTrial σ d b lam)) φ (deriv φ) 0 = 0 := by
    rw [TauCeti.scalarWronskian_apply, ht0, htd0, sub_eq_zero.mp hbc0]; ring
  obtain ⟨α, hα⟩ := exists_smul_eq_of_advDiffOp1D_eq_zero hd ht_cont hφ_cont
    ht_ode hφ_ode ⟨0, ⟨le_rfl, hℓ.le⟩, hw0⟩
    ⟨0, ⟨le_rfl, hℓ.le⟩, by rw [ht0]; exact hσ.ne'⟩
  have hα_ne : α ≠ 0 := fun h0 ↦ hφx₀ (by rw [hα x₀ hx₀, h0, zero_mul])
  have hdℓ : deriv φ ℓ = α * deriv (robinTrial σ d b lam) ℓ := by
    have h1 : HasDerivWithinAt φ (deriv φ ℓ) (Set.Icc 0 ℓ) ℓ :=
      (hφ_cont.differentiable (by norm_num) ℓ).hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt φ (α * deriv (robinTrial σ d b lam) ℓ) (Set.Icc 0 ℓ) ℓ :=
      ((ht_cont.differentiable (by norm_num) ℓ).hasDerivAt.const_mul
        α).hasDerivWithinAt.congr (fun x hx ↦ hα x hx) (hα ℓ ⟨hℓ.le, le_rfl⟩)
    exact (h1.derivWithin (uniqueDiffOn_Icc hℓ ℓ ⟨hℓ.le, le_rfl⟩)).symm.trans
      (h2.derivWithin (uniqueDiffOn_Icc hℓ ℓ ⟨hℓ.le, le_rfl⟩))
  rw [robinMatch_eq_bc]
  have hmul : α * (robinTrial σ d b lam ℓ + σ * deriv (robinTrial σ d b lam) ℓ) = 0 := by
    rw [hα ℓ ⟨hℓ.le, le_rfl⟩] at hbcℓ
    linear_combination hbcℓ - σ * hdℓ
  exact (mul_eq_zero.mp hmul).resolve_left hα_ne

/-- Non-coincidence of outward-normal Robin and Dirichlet eigenvalues for $\ell, \sigma, d > 0$
and $k \ge 1$. -/
theorem not_isRobinEigenvalue1D_dirichletEigenval1D {ℓ σ d b : ℝ} {k : ℕ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d) (hk : 0 < k) :
    ¬ IsRobinEigenvalue1D ℓ σ d b (dirichletEigenval1D ℓ d b k) := by
  rw [isRobinEigenvalue1D_iff_robinMatch_eq_zero hℓ hσ hd,
    robinMatch_dirichletEigenval1D hd.ne' hℓ hk]
  exact mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero (by positivity)
    (pow_ne_zero _ (by norm_num)))

/-- Complete discrete spectral enumeration for the outward-normal Robin problem when $\ell > 0$,
$\sigma > 0$, $d > 0$, and $b \in \mathbb{R}$: there exists a strictly increasing sequence
$(\lambda_n^{\mathrm{R}})_{n \in \mathbb{N}}$ of eigenvalues interlacing the Dirichlet spectrum
with $0 < \lambda_0^{\mathrm{R}} < \lambda_1^{\mathrm{D}}$, exhausting every outward-normal
Robin eigenvalue. -/
theorem exists_robinEigenvalue1D_seq {ℓ σ d : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d)
    (b : ℝ) :
    ∃ lam : ℕ → ℝ, StrictMono lam ∧ 0 < lam 0 ∧ lam 0 < dirichletEigenval1D ℓ d b 1 ∧
      (∀ n : ℕ, IsRobinEigenvalue1D ℓ σ d b (lam n)) ∧
      (∀ n : ℕ, dirichletEigenval1D ℓ d b (n + 1) < lam (n + 1) ∧
        lam (n + 1) < dirichletEigenval1D ℓ d b (n + 2)) ∧
      (∀ c : ℝ, IsRobinEigenvalue1D ℓ σ d b c ↔ ∃ n : ℕ, c = lam n) := by
  classical
  obtain ⟨lam0, ⟨⟨hlam0_pos, hlam0_lt⟩, hlam0_eq⟩, hlam0_uniq⟩ :=
    existsUnique_robinMatch_zero_Ioo_groundState (b := b) hℓ hσ hd
  choose lamSucc hlamSucc_spec hlamSucc_uniq using
    fun n : ℕ ↦ existsUnique_robinMatch_zero_Ioo_succ (b := b) hℓ hσ hd n
  let lam : ℕ → ℝ := Nat.rec lam0 (fun n _ ↦ lamSucc n)
  have heig : ∀ n : ℕ, IsRobinEigenvalue1D ℓ σ d b (lam n) := fun n ↦ by
    rw [isRobinEigenvalue1D_iff_robinMatch_eq_zero hℓ hσ hd]
    cases n with
    | zero => exact hlam0_eq
    | succ k => exact (hlamSucc_spec k).2
  have hinter : ∀ n : ℕ, dirichletEigenval1D ℓ d b (n + 1) < lam (n + 1) ∧
      lam (n + 1) < dirichletEigenval1D ℓ d b (n + 2) :=
    fun n ↦ ⟨(hlamSucc_spec n).1.1, (hlamSucc_spec n).1.2⟩
  have hmono : StrictMono lam := strictMono_nat_of_lt_succ fun n ↦ by
    cases n with
    | zero => exact hlam0_lt.trans (hlamSucc_spec 0).1.1
    | succ k => exact (hlamSucc_spec k).1.2.trans (hlamSucc_spec (k + 1)).1.1
  refine ⟨lam, hmono, hlam0_pos, hlam0_lt, heig, hinter, fun c ↦
    ⟨fun hc ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸ heig n⟩⟩
  have hc_pos : 0 < c := pos_of_isRobinEigenvalue1D hℓ hσ hd hc
  have hcm : robinMatch ℓ σ d b c = 0 :=
    (isRobinEigenvalue1D_iff_robinMatch_eq_zero hℓ hσ hd).mp hc
  have hbound : ∀ y : ℝ, ∃ k : ℕ, 1 ≤ k ∧ y < dirichletEigenval1D ℓ d b k := by
    intro y
    obtain ⟨N, hN⟩ := exists_nat_gt (max (y / d) 0 * (ℓ / Real.pi) ^ 2)
    refine ⟨N + 1, Nat.succ_pos N, ?_⟩
    have hk_ge1 : (1 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.succ_pos N
    have hk_le_sq : ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hltN : max (y / d) 0 * (ℓ / Real.pi) ^ 2 < ((N + 1 : ℕ) : ℝ) ^ 2 :=
      lt_of_lt_of_le (hN.trans (by push_cast; linarith)) hk_le_sq
    have hpiℓ_pos : 0 < (Real.pi / ℓ) ^ 2 := by positivity
    have hy_div : y / d < (((N + 1 : ℕ) : ℝ) * Real.pi / ℓ) ^ 2 := by
      have hmax : y / d * (ℓ / Real.pi) ^ 2 < ((N + 1 : ℕ) : ℝ) ^ 2 :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans_lt hltN
      calc y / d = (y / d * (ℓ / Real.pi) ^ 2) * (Real.pi / ℓ) ^ 2 := by
            field_simp [hℓ.ne', Real.pi_ne_zero]
        _ < ((N + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / ℓ) ^ 2 := mul_lt_mul_of_pos_right hmax hpiℓ_pos
        _ = (((N + 1 : ℕ) : ℝ) * Real.pi / ℓ) ^ 2 := by ring
    have hy_lt_mul : y < d * (((N + 1 : ℕ) : ℝ) * Real.pi / ℓ) ^ 2 := by
      rw [mul_comm]; exact (div_lt_iff₀ hd).mp hy_div
    rw [dirichletEigenval1D_apply]
    have hb2 : 0 ≤ b ^ 2 / (4 * d) := by positivity
    linarith
  let P : ℕ → Prop := fun k ↦ 1 ≤ k ∧ c < dirichletEigenval1D ℓ d b k
  let k₀ : ℕ := Nat.find (hbound c)
  have hk₀ : P k₀ := Nat.find_spec (hbound c)
  rcases Nat.eq_or_lt_of_le hk₀.1 with hk1 | hk_gt1
  · have hc_lt : c < dirichletEigenval1D ℓ d b 1 := hk1 ▸ hk₀.2
    exact ⟨0, hlam0_uniq c ⟨⟨hc_pos, hc_lt⟩, hcm⟩⟩
  · have hge2 : 2 ≤ k₀ := hk_gt1
    obtain ⟨n, hn⟩ : ∃ n : ℕ, k₀ = n + 2 := ⟨k₀ - 2, by omega⟩
    have hk₀_lt : c < dirichletEigenval1D ℓ d b (n + 2) := hn ▸ hk₀.2
    have hnot : ¬ P (n + 1) := Nat.find_min (hbound c) (by omega)
    have hc_ge : dirichletEigenval1D ℓ d b (n + 1) ≤ c := by
      by_contra! hlt
      exact hnot ⟨Nat.succ_pos n, hlt⟩
    have hc_ne : c ≠ dirichletEigenval1D ℓ d b (n + 1) := fun heq ↦
      not_isRobinEigenvalue1D_dirichletEigenval1D hℓ hσ hd (Nat.succ_pos n) (heq ▸ hc)
    have hc_gt : dirichletEigenval1D ℓ d b (n + 1) < c :=
      lt_of_le_of_ne hc_ge hc_ne.symm
    exact ⟨n + 1, hlamSucc_uniq n c ⟨⟨hc_gt, hk₀_lt⟩, hcm⟩⟩

/-- Strict positivity or negativity on $[0, \ell]$ of every ground-state outward-normal Robin
eigenfunction ($0 < \lambda < \lambda_1^{\mathrm{D}}(\ell, d, b)$) for $\ell, \sigma, d > 0$. -/
theorem exists_pos_or_neg_of_isRobinEigenpair1D_groundState {ℓ σ d b lam : ℝ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d)
    (hlam_pos : 0 < lam) (hlam_lt : lam < dirichletEigenval1D ℓ d b 1)
    {φ : ℝ → ℝ} (hφ : IsRobinEigenpair1D ℓ σ d b lam φ) :
    (∀ x ∈ Set.Icc 0 ℓ, 0 < φ x) ∨ (∀ x ∈ Set.Icc 0 ℓ, φ x < 0) := by
  have hmatch : robinMatch ℓ σ d b lam = 0 :=
    (isRobinEigenvalue1D_iff_robinMatch_eq_zero hℓ hσ hd).mp ⟨φ, hφ⟩
  have htrial : IsRobinEigenpair1D ℓ σ d b lam (robinTrial σ d b lam) :=
    isRobinEigenpair1D_robinTrial_of_match_eq_zero hℓ hσ hd hmatch
  obtain ⟨α, hα⟩ := exists_smul_eq_of_isRobinEigenpair1D hℓ hd htrial hφ
  obtain ⟨_, _, _, _, x₀, hx₀, hφx₀⟩ := hφ
  have hα_ne : α ≠ 0 := fun h0 ↦ hφx₀ (by rw [hα x₀ hx₀, h0, zero_mul])
  have hpos_trial := robinTrial_groundState_pos hℓ hσ hd hlam_pos hlam_lt hmatch
  rcases lt_or_gt_of_ne hα_ne with hneg | hpos
  · refine Or.inr fun x hx ↦ ?_
    rw [hα x hx]; exact mul_neg_of_neg_of_pos hneg (hpos_trial x hx)
  · refine Or.inl fun x hx ↦ ?_
    rw [hα x hx]; exact mul_pos hpos (hpos_trial x hx)

/-- Strict interior sign change on $(0, \ell)$ of every excited outward-normal Robin
eigenfunction ($\lambda_{n+1}^{\mathrm{D}} < \lambda < \lambda_{n+2}^{\mathrm{D}}$) when
$\ell, \sigma, d > 0$. -/
theorem exists_pos_and_neg_robinEigenpair1D_succ {ℓ σ d b lam : ℝ} {n : ℕ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d)
    (hlo : dirichletEigenval1D ℓ d b (n + 1) < lam)
    (hhi : lam < dirichletEigenval1D ℓ d b (n + 2))
    {φ : ℝ → ℝ} (hφ : IsRobinEigenpair1D ℓ σ d b lam φ) :
    (∃ x₁ ∈ Set.Ioo 0 ℓ, 0 < φ x₁) ∧ (∃ x₂ ∈ Set.Ioo 0 ℓ, φ x₂ < 0) := by
  have hmatch : robinMatch ℓ σ d b lam = 0 :=
    (isRobinEigenvalue1D_iff_robinMatch_eq_zero hℓ hσ hd).mp ⟨φ, hφ⟩
  have htrial : IsRobinEigenpair1D ℓ σ d b lam (robinTrial σ d b lam) :=
    isRobinEigenpair1D_robinTrial_of_match_eq_zero hℓ hσ hd hmatch
  obtain ⟨α, hα⟩ := exists_smul_eq_of_isRobinEigenpair1D hℓ hd htrial hφ
  obtain ⟨_, _, _, _, x₀, hx₀, hφx₀⟩ := hφ
  have hα_ne : α ≠ 0 := fun h0 ↦ hφx₀ (by rw [hα x₀ hx₀, h0, zero_mul])
  obtain ⟨⟨x₁, hx₁, hx₁_pos⟩, ⟨x₂, hx₂, hx₂_neg⟩⟩ :=
    robinTrial_succ_sign_change hℓ hσ hd hlo hhi hmatch
  rcases lt_or_gt_of_ne hα_ne with hneg | hpos
  · refine ⟨⟨x₂, hx₂, ?_⟩, ⟨x₁, hx₁, ?_⟩⟩
    · rw [hα x₂ (Set.Ioo_subset_Icc_self hx₂)]; exact mul_pos_of_neg_of_neg hneg hx₂_neg
    · rw [hα x₁ (Set.Ioo_subset_Icc_self hx₁)]; exact mul_neg_of_neg_of_pos hneg hx₁_pos
  · refine ⟨⟨x₁, hx₁, ?_⟩, ⟨x₂, hx₂, ?_⟩⟩
    · rw [hα x₁ (Set.Ioo_subset_Icc_self hx₁)]; exact mul_pos hpos hx₁_pos
    · rw [hα x₂ (Set.Ioo_subset_Icc_self hx₂)]; exact mul_neg_of_pos_of_neg hpos hx₂_neg

/-- Degenerate zero-diffusion outward-normal Robin theorem: when $d = 0$, $\ell > 0$, and
$b \neq 0$, no classical outward-normal Robin eigenvalue exists for any
$\sigma \in \mathbb{R}$. -/
theorem not_isRobinEigenvalue1D_zero_diffusion_of_ne {ℓ σ b lam : ℝ}
    (hℓ : 0 < ℓ) (hb : b ≠ 0) : ¬ IsRobinEigenvalue1D ℓ σ 0 b lam := by
  rintro ⟨φ, hφ_cont, hφ_ode, hbc0, hbcℓ, x₀, hx₀, hφx₀⟩
  have hsol : ∀ x ∈ Set.Icc 0 ℓ, b * deriv φ x + lam * φ x = 0 := fun x hx ↦ by
    have hL := hφ_ode x hx; rw [advDiffOp1D_apply, zero_mul, zero_add] at hL; exact hL
  have hφ0_ne : φ 0 ≠ 0 := fun h0 ↦
    hφx₀ (eq_zero_on_Icc_of_zero_diffusion_ode hb
      (hφ_cont.of_le (by norm_num)) hsol ⟨le_rfl, hℓ.le⟩ h0 x₀ hx₀)
  have hφℓ_ne : φ ℓ ≠ 0 := fun hℓ0 ↦
    hφx₀ (eq_zero_on_Icc_of_zero_diffusion_ode hb
      (hφ_cont.of_le (by norm_num)) hsol ⟨hℓ.le, le_rfl⟩ hℓ0 x₀ hx₀)
  have hd0 : deriv φ 0 = -(lam / b) * φ 0 := by
    have hL := hsol 0 ⟨le_rfl, hℓ.le⟩; field_simp [hb]; linarith
  have hdℓ : deriv φ ℓ = -(lam / b) * φ ℓ := by
    have hL := hsol ℓ ⟨hℓ.le, le_rfl⟩; field_simp [hb]; linarith
  have h1 : (1 + σ * lam / b) * φ 0 = 0 := by rw [hd0] at hbc0; linear_combination hbc0
  have h2 : (1 - σ * lam / b) * φ ℓ = 0 := by rw [hdℓ] at hbcℓ; linear_combination hbcℓ
  linarith [(mul_eq_zero.mp h1).resolve_right hφ0_ne,
    (mul_eq_zero.mp h2).resolve_right hφℓ_ne]

/-- Negative-$\sigma$ zero-eigenvalue witness: for $\ell > 0$, $\sigma = -\ell/2$, and
$b = 0$, $\lambda = 0$ is an outward-normal Robin eigenvalue with eigenfunction
$x \mapsto x - \ell/2$. -/
theorem isRobinEigenpair1D_zero_neg_half_length {ℓ d : ℝ} (hℓ : 0 < ℓ) :
    IsRobinEigenpair1D ℓ (-(ℓ / 2)) d 0 0 (fun x ↦ x - ℓ / 2) := by
  let φ : ℝ → ℝ := fun x ↦ x - ℓ / 2
  have hd : ∀ x : ℝ, deriv φ x = 1 := fun x ↦ by
    simpa only [sub_zero] using ((hasDerivAt_id' x).sub_const (ℓ / 2)).deriv
  have hode : ∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d 0 0 φ x = 0 := fun x _ ↦ by
    have hid2 : iteratedDeriv 2 φ x = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd]; simp
    rw [advDiffOp1D_apply, hid2]; simp
  refine ⟨contDiff_id.sub contDiff_const, hode,
    by rw [hd 0]; dsimp only [φ]; ring, by rw [hd ℓ]; dsimp only [φ]; ring,
    0, ⟨le_rfl, hℓ.le⟩, by dsimp only [φ]; linarith⟩

/-- Predicate stating that $(\lambda, \varphi)$ is a classical $C^2$ co-oriented
(fixed-direction) Robin eigenpair of `advDiffOp1D d b lam` on $[0, \ell]$ with parameter
$\sigma$: $\varphi(0) + \sigma\varphi'(0) = 0$ and $\varphi(\ell) + \sigma\varphi'(\ell) = 0$. -/
def IsFixedRobinEigenpair1D (ℓ σ d b lam : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ (∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b lam φ x = 0) ∧
    φ 0 + σ * deriv φ 0 = 0 ∧ φ ℓ + σ * deriv φ ℓ = 0 ∧ ∃ x ∈ Set.Icc 0 ℓ, φ x ≠ 0

/-- Definitional unfolding of `IsFixedRobinEigenpair1D`. -/
theorem isFixedRobinEigenpair1D_def (ℓ σ d b lam : ℝ) (φ : ℝ → ℝ) :
    IsFixedRobinEigenpair1D ℓ σ d b lam φ =
      (ContDiff ℝ 2 φ ∧ (∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b lam φ x = 0) ∧
        φ 0 + σ * deriv φ 0 = 0 ∧ φ ℓ + σ * deriv φ ℓ = 0 ∧ ∃ x ∈ Set.Icc 0 ℓ, φ x ≠ 0) := by
  rfl

/-- Characterization of `IsFixedRobinEigenpair1D`. -/
theorem isFixedRobinEigenpair1D_iff (ℓ σ d b lam : ℝ) (φ : ℝ → ℝ) :
    IsFixedRobinEigenpair1D ℓ σ d b lam φ ↔
      ContDiff ℝ 2 φ ∧ (∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b lam φ x = 0) ∧
        φ 0 + σ * deriv φ 0 = 0 ∧ φ ℓ + σ * deriv φ ℓ = 0 ∧ ∃ x ∈ Set.Icc 0 ℓ, φ x ≠ 0 :=
  Iff.rfl

/-- Explicit zero-diffusion eigenpair under co-oriented Robin boundary conditions: for $\ell > 0$
and $\sigma \neq 0$, $(\lambda, \varphi) = (b/\sigma, x \mapsto \mathrm{e}^{-x/\sigma})$ is a
co-oriented Robin eigenpair at $d = 0$. -/
theorem isFixedRobinEigenpair1D_zero_diffusion {ℓ σ b : ℝ} (hℓ : 0 < ℓ) (hσ : σ ≠ 0) :
    IsFixedRobinEigenpair1D ℓ σ 0 b (b / σ) (fun x ↦ Real.exp (-(x / σ))) := by
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-(x / σ))
  have hd : ∀ x : ℝ, deriv φ x = -(1 / σ) * φ x := fun x ↦ by
    have h := hasDerivAt_rexp_mul (-(1 / σ)) x
    have hfn : (fun t : ℝ ↦ Real.exp (-(1 / σ) * t)) = φ := funext fun t ↦ by
      dsimp only [φ]; congr 1; ring
    rw [hfn, congr_fun hfn x] at h; exact h.deriv
  have hode : ∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D 0 b (b / σ) φ x = 0 := fun x _ ↦ by
    rw [advDiffOp1D_apply, hd x, zero_mul, zero_add]; field_simp [hσ]; ring
  exact ⟨Real.contDiff_exp.comp (contDiff_id.div_const σ).neg, hode,
    by rw [hd 0]; field_simp [hσ]; ring, by rw [hd ℓ]; field_simp [hσ]; ring,
    0, ⟨le_rfl, hℓ.le⟩, Real.exp_ne_zero _⟩

/-! ### 2. Periodic Eigenproblem on `ℝ` -/

/-- Predicate stating that $(\lambda, \varphi)$ is a classical $C^2$ $T$-periodic eigenpair of
`advDiffOp1D d b lam` on $\mathbb{R}$. -/
def IsPeriodicEigenpair1D (T d b lam : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ Function.Periodic φ T ∧
    (∀ x : ℝ, advDiffOp1D d b lam φ x = 0) ∧ ∃ x : ℝ, φ x ≠ 0

/-- Definitional unfolding of `IsPeriodicEigenpair1D`. -/
theorem isPeriodicEigenpair1D_def (T d b lam : ℝ) (φ : ℝ → ℝ) :
    IsPeriodicEigenpair1D T d b lam φ =
      (ContDiff ℝ 2 φ ∧ Function.Periodic φ T ∧
        (∀ x : ℝ, advDiffOp1D d b lam φ x = 0) ∧ ∃ x : ℝ, φ x ≠ 0) := by
  rfl

/-- Characterization of `IsPeriodicEigenpair1D`. -/
theorem isPeriodicEigenpair1D_iff (T d b lam : ℝ) (φ : ℝ → ℝ) :
    IsPeriodicEigenpair1D T d b lam φ ↔
      ContDiff ℝ 2 φ ∧ Function.Periodic φ T ∧
        (∀ x : ℝ, advDiffOp1D d b lam φ x = 0) ∧ ∃ x : ℝ, φ x ≠ 0 :=
  Iff.rfl

/-- Predicate stating that $\lambda$ is a classical $T$-periodic eigenvalue of
`advDiffOp1D d b`. -/
def IsPeriodicEigenvalue1D (T d b lam : ℝ) : Prop :=
  ∃ φ, IsPeriodicEigenpair1D T d b lam φ

/-- Definitional unfolding of `IsPeriodicEigenvalue1D`. -/
theorem isPeriodicEigenvalue1D_def (T d b lam : ℝ) :
    IsPeriodicEigenvalue1D T d b lam = ∃ φ, IsPeriodicEigenpair1D T d b lam φ := by
  rfl

/-- Characterization of `IsPeriodicEigenvalue1D` via existence of a periodic eigenpair. -/
theorem isPeriodicEigenvalue1D_iff (T d b lam : ℝ) :
    IsPeriodicEigenvalue1D T d b lam ↔ ∃ φ, IsPeriodicEigenpair1D T d b lam φ :=
  Iff.rfl

private lemma periodic_deriv {φ : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic φ T) :
    Function.Periodic (deriv φ) T := fun x ↦ by
  have hcomp : (fun t : ℝ ↦ φ (t + T)) = φ := funext hper
  rw [← deriv_comp_add_const φ T x, hcomp]

/-- Cosine mode $x \mapsto \cos(nx)$ is a $2\pi$-periodic eigenfunction at
$\lambda = d n^2$ for every $n \in \mathbb{N}$ when $b = 0$. -/
theorem isPeriodicEigenpair1D_cos (d : ℝ) (n : ℕ) :
    IsPeriodicEigenpair1D (2 * Real.pi) d 0 (d * (n : ℝ) ^ 2)
      (fun x ↦ Real.cos (n * x)) := by
  refine ⟨Real.contDiff_cos.comp (contDiff_const.mul contDiff_id), fun x ↦ ?_, fun x ↦ ?_,
    0, by simp⟩
  · dsimp only; rw [mul_add, Real.cos_add_nat_mul_two_pi]
  · rw [advDiffOp1D_apply, iteratedDeriv_two_cos_mul]; ring

/-- Sine mode $x \mapsto \sin(nx)$ is a $2\pi$-periodic eigenfunction at
$\lambda = d n^2$ for every $n \ge 1$ when $b = 0$. -/
theorem isPeriodicEigenpair1D_sin (d : ℝ) {n : ℕ} (hn : 0 < n) :
    IsPeriodicEigenpair1D (2 * Real.pi) d 0 (d * (n : ℝ) ^ 2)
      (fun x ↦ Real.sin (n * x)) := by
  refine ⟨Real.contDiff_sin.comp (contDiff_const.mul contDiff_id), fun x ↦ ?_, fun x ↦ ?_,
    Real.pi / (2 * n), ?_⟩
  · dsimp only; rw [mul_add, Real.sin_add_nat_mul_two_pi]
  · rw [advDiffOp1D_apply, iteratedDeriv_two_sin_mul]; ring
  · dsimp only
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have harg : (n : ℝ) * (Real.pi / (2 * n)) = Real.pi / 2 := by field_simp [hn']
    rw [harg, Real.sin_pi_div_two]; exact one_ne_zero

/-- Complete classification of the drift-free $2\pi$-periodic spectrum for $d > 0$:
$\lambda$ is a $2\pi$-periodic eigenvalue of $-d\varphi'' = \lambda\varphi$ if and only if
$\lambda = d n^2$ for some $n \in \mathbb{N}$. -/
theorem isPeriodicEigenvalue1D_noDrift_iff {d lam : ℝ} (hd : 0 < d) :
    IsPeriodicEigenvalue1D (2 * Real.pi) d 0 lam ↔ ∃ n : ℕ, lam = d * (n : ℝ) ^ 2 := by
  refine ⟨fun ⟨φ, hφ_cont, hφ_per, hφ_ode, x₀, hφx₀⟩ ↦ ?_, ?_⟩
  · by_contra hne; push Not at hne
    have h02pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let f : ℝ → ℂ := fun x ↦ (φ x : ℂ)
    let f' : ℝ → ℂ := fun x ↦ ((deriv φ x : ℝ) : ℂ)
    let f'' : ℝ → ℂ := fun x ↦ ((iteratedDeriv 2 φ x : ℝ) : ℂ)
    have hf_cont : Continuous f := Complex.continuous_ofReal.comp hφ_cont.continuous
    have hf'_cont : Continuous f' :=
      Complex.continuous_ofReal.comp (hφ_cont.deriv' (n := 1)).continuous
    have hf_mem : MeasureTheory.MemLp f 2
        (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
      exact MeasureTheory.MemLp.of_bound hf_cont.aestronglyMeasurable C
        (Filter.eventually_of_mem (MeasureTheory.ae_restrict_mem measurableSet_Ioc)
          fun x hx ↦ hC x (Set.Ioc_subset_Icc_self hx))
    have hf_per : f (2 * Real.pi) = f 0 := by
      dsimp only [f]; rw [← zero_add (2 * Real.pi), hφ_per 0]
    have hf'_per : f' (2 * Real.pi) = f' 0 := by
      dsimp only [f']; rw [← zero_add (2 * Real.pi), periodic_deriv hφ_per 0]
    have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x :=
      fun x ↦ (hasDerivAt_of_contDiff_two hφ_cont x).1.ofReal_comp
    have hf'_deriv : ∀ x : ℝ, HasDerivAt f' (f'' x) x :=
      fun x ↦ (hasDerivAt_of_contDiff_two hφ_cont x).2.ofReal_comp
    have hf''_int : IntervalIntegrable f'' MeasureTheory.volume 0 (2 * Real.pi) := by
      have h2 : Continuous (iteratedDeriv 2 φ) := by
        rw [show iteratedDeriv 2 φ = deriv (deriv φ) from by
          ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]]
        exact ((hφ_cont.deriv' (n := 1)).deriv' (n := 0)).continuous
      exact (Complex.continuous_ofReal.comp h2).intervalIntegrable 0 (2 * Real.pi)
    have hf''_eq : ∀ x : ℝ, f'' x = -(((lam / d : ℝ) : ℂ)) * f x := fun x ↦ by
      have hL := hφ_ode x; rw [advDiffOp1D_apply, zero_mul, add_zero] at hL
      have hid2 : iteratedDeriv 2 φ x = -(lam / d) * φ x := by field_simp [hd.ne']; linarith
      dsimp only [f'', f]; rw [hid2]; push_cast; ring
    have hfc_zero : ∀ k : ℤ, AddCircle.fourierCoeffOn h02pi f k = 0 := by
      intro k
      have hfc_f'' : AddCircle.fourierCoeffOn h02pi f'' k =
          -(((lam / d : ℝ) : ℂ)) * AddCircle.fourierCoeffOn h02pi f k := by
        rw [show f'' = fun x ↦ -(((lam / d : ℝ) : ℂ)) * f x from funext hf''_eq,
          AddCircle.fourierCoeffOn_const_mul]
      rcases eq_or_ne k 0 with rfl | hk
      · have h0'' : AddCircle.fourierCoeffOn h02pi f'' 0 = 0 := by
          rw [AddCircle.fourierCoeffOn_eq_integral]; simp only [neg_zero, AddCircle.fourier_zero,
              one_smul]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf'_deriv x) hf''_int,
            hf'_per, sub_self, smul_zero]
        rw [h0'', eq_comm, mul_eq_zero, neg_eq_zero, Complex.ofReal_eq_zero,
          div_eq_zero_iff] at hfc_f''
        exact hfc_f''.resolve_left (not_or.mpr ⟨by simpa using hne 0, hd.ne'⟩)
      · have h1 := AddCircle.fourierCoeffOn_of_hasDerivAt h02pi hk (fun x _ ↦ hf_deriv x)
          (hf'_cont.intervalIntegrable 0 (2 * Real.pi))
        have h2 := AddCircle.fourierCoeffOn_of_hasDerivAt h02pi hk (fun x _ ↦ hf'_deriv x) hf''_int
        rw [hf_per, sub_self, mul_zero, zero_sub] at h1
        rw [hf'_per, sub_self, mul_zero, zero_sub] at h2
        have hk_c : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hcomb : ((k : ℂ) ^ 2 -
            (((lam / d : ℝ) : ℂ))) * AddCircle.fourierCoeffOn h02pi f k = 0 := by
          rw [h2, hfc_f''] at h1
          have hstep : AddCircle.fourierCoeffOn h02pi f k =
              (((lam / d : ℝ) : ℂ)) / (k : ℂ) ^ 2 * AddCircle.fourierCoeffOn h02pi f k := by
            calc
              AddCircle.fourierCoeffOn h02pi f k
                  = 1 / (-2 * ↑Real.pi * Complex.I * ↑k) *
                      -((↑(2 * Real.pi) - 0) * (1 / (-2 * ↑Real.pi * Complex.I * ↑k) *
                        -((↑(2 * Real.pi) - 0) *
                          (-↑(lam / d) * AddCircle.fourierCoeffOn h02pi f k)))) := h1
              _ = (((lam / d : ℝ) : ℂ)) / (k : ℂ) ^ 2 * AddCircle.fourierCoeffOn h02pi f k := by
                push_cast; field_simp [hpi_c, hk_c]; ring_nf; rw [Complex.I_sq]; ring
          calc
            ((k : ℂ) ^ 2 - (((lam / d : ℝ) : ℂ))) * AddCircle.fourierCoeffOn h02pi f k
                = (k : ℂ) ^ 2 * (AddCircle.fourierCoeffOn h02pi f k -
                    (((lam / d : ℝ) : ℂ)) / (k : ℂ) ^ 2 * AddCircle.fourierCoeffOn h02pi f k) := by
                  field_simp [hk_c]
            _ = 0 := by rw [← hstep, sub_self, mul_zero]
        refine (mul_eq_zero.mp hcomb).resolve_left fun hdiff ↦ ?_
        have hk2 : ((k : ℝ) : ℂ) ^ 2 = (((lam / d : ℝ) : ℂ)) := by
          simpa using sub_eq_zero.mp hdiff
        have hk2_real : (k : ℝ) ^ 2 = lam / d := by exact_mod_cast hk2
        have hz : ((k.natAbs : ℕ) : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
          rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
        have hreal : (k.natAbs : ℝ) ^ 2 = lam / d := hz.trans hk2_real
        apply hne k.natAbs; rw [hreal]; field_simp [hd.ne']
    have hae := MeasureTheory.IntegrableOn.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero h02pi
      (hf_mem.integrable one_le_two) hfc_zero
    have hae_real : φ =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))] 0 := by
      filter_upwards [hae] with x hx; exact Complex.ofReal_eq_zero.mp hx
    have hIcc : Set.EqOn φ 0 (Set.Icc 0 (2 * Real.pi)) := by
      have hIoo : Set.EqOn φ 0 (Set.Ioo 0 (2 * Real.pi)) :=
        MeasureTheory.Measure.eqOn_open_of_ae_eq
          (MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae_real)
          isOpen_Ioo hφ_cont.continuous.continuousOn continuousOn_const
      exact hIoo.of_subset_closure hφ_cont.continuous.continuousOn continuousOn_const
        Set.Ioo_subset_Icc_self (closure_Ioo h02pi.ne).ge
    obtain ⟨y, hy, hxy⟩ := hφ_per.exists_mem_Ico₀ h02pi x₀
    exact hφx₀ (hxy.trans (hIcc (Set.Ico_subset_Icc_self hy)))
  · rintro ⟨n, rfl⟩; exact ⟨fun x ↦ Real.cos (n * x), isPeriodicEigenpair1D_cos d n⟩

/-- Simplicity of the zero periodic eigenspace: any $T$-periodic eigenfunction ($T > 0$) at
$\lambda = 0$ with $b = 0$ is globally constant on $\mathbb{R}$. -/
theorem eq_const_of_isPeriodicEigenpair1D_zero {T d : ℝ} (hT : 0 < T) (hd : 0 < d)
    {φ : ℝ → ℝ} (hφ : IsPeriodicEigenpair1D T d 0 0 φ) :
    ∀ x : ℝ, φ x = φ 0 := by
  obtain ⟨hφ_cont, hφ_per, hφ_ode, _⟩ := hφ
  have hid2_zero : ∀ x : ℝ, iteratedDeriv 2 φ x = 0 := fun x ↦ by
    have hL := hφ_ode x; rw [advDiffOp1D_apply, zero_mul, zero_mul, add_zero, add_zero] at hL
    exact (mul_eq_zero.mp hL).resolve_left hd.ne'
  have hderiv_const : ∀ x : ℝ, deriv φ x = deriv φ 0 := fun x ↦
    is_const_of_deriv_eq_zero ((hφ_cont.deriv' (n := 1)).differentiable one_ne_zero)
      (fun t ↦ by
        have h := hid2_zero t; rw [iteratedDeriv_succ, iteratedDeriv_one] at h; exact h)
      x 0
  have haff : ∀ x : ℝ, φ x = φ 0 + deriv φ 0 * x := fun x ↦ by
    let g : ℝ → ℝ := fun t ↦ φ t - (φ 0 + deriv φ 0 * t)
    have hg_deriv : ∀ t : ℝ, deriv g t = 0 := fun t ↦ by
      have hd1 := (hφ_cont.differentiable (by norm_num) t).hasDerivAt
      have hd2 : HasDerivAt (fun s : ℝ ↦ φ 0 + deriv φ 0 * s) (deriv φ 0) t := by
        simpa only [zero_add, mul_one] using
          ((hasDerivAt_id' t).const_mul (deriv φ 0)).const_add (φ 0)
      convert (hd1.fun_sub hd2).deriv using 1; rw [hderiv_const t, sub_self]
    have hgx := is_const_of_deriv_eq_zero
      ((hφ_cont.differentiable (by norm_num)).sub
        (differentiable_const _ |>.add (differentiable_id.const_mul _))) hg_deriv x 0
    change φ x - (φ 0 + deriv φ 0 * x) = φ 0 - (φ 0 + deriv φ 0 * 0) at hgx
    linarith
  have hd0 : deriv φ 0 = 0 := by
    have hT_eq := haff T; rw [← zero_add T, hφ_per 0] at hT_eq
    exact (mul_eq_zero.mp (by linarith : deriv φ 0 * T = 0)).resolve_right hT.ne'
  intro x; rw [haff x, hd0, zero_mul, add_zero]

/-- Two-dimensional eigenspace characterization for positive periodic eigenvalues: every
eigenpair of $-d\varphi'' = d n^2 \varphi$ ($d > 0$, $n \ge 1$) is a nontrivial linear
combination of $\cos(nx)$ and $\sin(nx)$. -/
theorem exists_cos_sin_of_isPeriodicEigenpair1D {T d : ℝ} {n : ℕ}
    (hd : 0 < d) (hn : 0 < n) {φ : ℝ → ℝ}
    (hφ : IsPeriodicEigenpair1D T d 0 (d * (n : ℝ) ^ 2) φ) :
    ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      ∀ x : ℝ, φ x = α * Real.cos (n * x) + β * Real.sin (n * x) := by
  obtain ⟨hφ_cont, _, hφ_ode, x₀, hφx₀⟩ := hφ
  let α : ℝ := φ 0
  let β : ℝ := deriv φ 0 / n
  let y : ℝ → ℝ := fun x ↦ φ x - (α * Real.cos (n * x) + β * Real.sin (n * x))
  have hy_smooth : ContDiff ℝ 2 y :=
    hφ_cont.sub ((contDiff_const.mul (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
  have hy_ode : ∀ x : ℝ, advDiffOp1D 1 0 ((n : ℝ) ^ 2) y x = 0 := fun x ↦ by
    have hy_d1 : deriv y = fun t : ℝ ↦
        deriv φ t - (α * -((n : ℝ) * Real.sin (n * t)) +
          β * ((n : ℝ) * Real.cos (n * t))) := by
      ext t
      have h : HasDerivAt y
          (deriv φ t - (α * -((n : ℝ) * Real.sin (n * t)) +
            β * ((n : ℝ) * Real.cos (n * t)))) t := by
        convert (hφ_cont.differentiable (by norm_num) t).hasDerivAt.fun_sub
          (((hasDerivAt_cos_mul n t).const_mul α).fun_add
            ((hasDerivAt_sin_mul n t).const_mul β)) using 1
      exact h.deriv
    have hid2_y : iteratedDeriv 2 y x =
        iteratedDeriv 2 φ x +
          (n : ℝ) ^ 2 * (α * Real.cos (n * x) + β * Real.sin (n * x)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hy_d1]
      have hd2 := (hasDerivAt_of_contDiff_two hφ_cont x).2
      have hd_trig : HasDerivAt
          (fun t : ℝ ↦ deriv φ t -
            (α * -((n : ℝ) * Real.sin (n * t)) + β * ((n : ℝ) * Real.cos (n * t))))
          (iteratedDeriv 2 φ x -
            (α * -((n : ℝ) * ((n : ℝ) * Real.cos (n * x))) +
              β * ((n : ℝ) * -((n : ℝ) * Real.sin (n * x))))) x := by
        convert hd2.fun_sub
          ((((hasDerivAt_sin_mul n x).const_mul (n : ℝ)).const_mul (-α)).fun_add
            (((hasDerivAt_cos_mul n x).const_mul (n : ℝ)).const_mul β)) using 1
        · ext t; ring
        · ring
      rw [hd_trig.deriv]; ring
    have hL := hφ_ode x; rw [advDiffOp1D_apply, zero_mul, add_zero] at hL
    have hid2_φ : iteratedDeriv 2 φ x = -((n : ℝ) ^ 2 * φ x) :=
      mul_left_cancel₀ hd.ne' (by linarith)
    rw [advDiffOp1D_apply, hid2_y, hid2_φ]; dsimp only [y]; ring
  have hy0 : y 0 = 0 := by simp [y, α]
  have hy'0 : deriv y 0 = 0 := by
    have hd1 := (hφ_cont.differentiable (by norm_num) 0).hasDerivAt
    have hd2 := ((hasDerivAt_cos_mul n 0).const_mul α).fun_add
      ((hasDerivAt_sin_mul n 0).const_mul β)
    convert (hd1.fun_sub hd2).deriv using 1
    simp only [mul_zero, Real.sin_zero, neg_zero, Real.cos_zero, mul_one, zero_add, β]
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), sub_self]
  have hy_eq : ∀ x : ℝ, φ x = α * Real.cos (n * x) + β * Real.sin (n * x) := fun x ↦
    sub_eq_zero.mp (eq_zero_of_advDiffOp1D_eq_zero_at (a := min 0 x) (u := max 0 x)
      zero_lt_one ⟨min_le_left 0 x, le_max_left 0 x⟩ hy_smooth
      (fun t _ ↦ hy_ode t) hy0 hy'0 x ⟨min_le_right 0 x, le_max_right 0 x⟩)
  refine ⟨α, β, ?_, hy_eq⟩
  by_contra hboth; push Not at hboth
  have hx₀_eq := hy_eq x₀
  rw [hboth.1, hboth.2, zero_mul, zero_mul, add_zero] at hx₀_eq; exact hφx₀ hx₀_eq

/-- Drift spectral collapse for periodic eigenpairs: if $T > 0$, $d > 0$, and $b \neq 0$, then
every $T$-periodic eigenpair $(\lambda, \varphi)$ of $-d\varphi'' - b\varphi' = \lambda\varphi$
has $\lambda = 0$ and $\varphi$ globally constant on $\mathbb{R}$. -/
theorem eq_const_and_zero_of_isPeriodicEigenpair1D_of_drift_ne_zero
    {T d b lam : ℝ} (hT : 0 < T) (hd : 0 < d) (hb : b ≠ 0)
    {φ : ℝ → ℝ} (hφ : IsPeriodicEigenpair1D T d b lam φ) :
    lam = 0 ∧ ∀ x : ℝ, φ x = φ 0 := by
  obtain ⟨hφ_cont, hφ_per, hφ_ode, x₀, hφx₀⟩ := hφ
  have hφ'_cont : Continuous (deriv φ) := (hφ_cont.deriv' (n := 1)).continuous
  let G : ℝ → ℝ := fun x ↦ (1 / 2) * deriv φ x ^ 2 + (lam / (2 * d)) * φ x ^ 2
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (-(b / d) * deriv φ x ^ 2) x := fun x ↦ by
    obtain ⟨hd1, hd2⟩ := hasDerivAt_of_contDiff_two hφ_cont x
    have hL := hφ_ode x; rw [advDiffOp1D_apply] at hL
    have hcomb := ((hd2.pow 2).const_mul (1 / 2)).fun_add
      ((hd1.pow 2).const_mul (lam / (2 * d)))
    have hstep : (1 / 2 : ℝ) * (2 * deriv φ x ^ (2 - 1) * iteratedDeriv 2 φ x) +
        (lam / (2 * d)) * (2 * φ x ^ (2 - 1) * deriv φ x) =
        (deriv φ x / d) * (d * iteratedDeriv 2 φ x + b * deriv φ x + lam * φ x) -
          (b / d) * deriv φ x ^ 2 := by
      field_simp [hd.ne']; ring
    convert hcomb using 1
    simp only [Nat.cast_ofNat]
    rw [hstep, hL]; ring
  have hint : (∫ x in (0 : ℝ)..T, (-(b / d) * deriv φ x ^ 2)) = G T - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hG_deriv x)
      ((hφ'_cont.pow 2).const_mul (-(b / d)) |>.intervalIntegrable 0 T)
  have hGT : G T = G 0 := by
    dsimp only [G]; rw [← zero_add T, hφ_per 0, periodic_deriv hφ_per 0]
  rw [hGT, sub_self, intervalIntegral.integral_const_mul] at hint
  have hint_sq : (∫ x in (0 : ℝ)..T, deriv φ x ^ 2) = 0 :=
    (mul_eq_zero.mp hint).resolve_left (neg_ne_zero.mpr (div_ne_zero hb hd.ne'))
  have hIcc_sq : Set.EqOn (fun x : ℝ ↦ deriv φ x ^ 2) 0 (Set.Icc 0 T) :=
    eqOn_Icc_zero_of_intervalIntegral_eq_zero hT (hφ'_cont.pow 2) (fun _ ↦ sq_nonneg _) hint_sq
  have hderiv_zero : ∀ x : ℝ, deriv φ x = 0 := fun x ↦ by
    obtain ⟨y, hy, hxy⟩ := (periodic_deriv hφ_per).exists_mem_Ico₀ hT x
    rw [hxy]; exact sq_eq_zero_iff.mp (hIcc_sq (Set.Ico_subset_Icc_self hy))
  have hconst : ∀ x : ℝ, φ x = φ 0 :=
    fun x ↦ is_const_of_deriv_eq_zero (hφ_cont.differentiable (by norm_num)) hderiv_zero x 0
  have hid2_0 : iteratedDeriv 2 φ 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hderiv_zero]; simp
  have hL0 := hφ_ode 0
  rw [advDiffOp1D_apply, hid2_0, hderiv_zero 0, mul_zero, mul_zero, add_zero, zero_add] at hL0
  have hφ0_ne : φ 0 ≠ 0 := fun h0 ↦ hφx₀ ((hconst x₀).trans h0)
  exact ⟨(mul_eq_zero.mp hL0).resolve_right hφ0_ne, hconst⟩

/-- Drift spectral collapse for periodic eigenvalues: when $T > 0$, $d > 0$, and $b \neq 0$,
$\lambda = 0$ is the unique real $T$-periodic eigenvalue. -/
theorem isPeriodicEigenvalue1D_of_drift_ne_zero {T d b lam : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hb : b ≠ 0) :
    IsPeriodicEigenvalue1D T d b lam ↔ lam = 0 := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ (eq_const_and_zero_of_isPeriodicEigenpair1D_of_drift_ne_zero
    hT hd hb hφ).1, ?_⟩
  rintro rfl
  refine ⟨fun _ ↦ 1, contDiff_const, fun _ ↦ rfl, fun x ↦ ?_, 0, one_ne_zero⟩
  rw [advDiffOp1D_apply, iteratedDeriv_two_const]; simp

/-- Absence of positive real $T$-periodic eigenvalues when $T > 0$, $d > 0$, and $b \neq 0$. -/
theorem not_isPeriodicEigenvalue1D_pos_of_drift_ne_zero {T d b lam : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hb : b ≠ 0) (hlam : 0 < lam) :
    ¬ IsPeriodicEigenvalue1D T d b lam := by
  rw [isPeriodicEigenvalue1D_of_drift_ne_zero hT hd hb]
  exact hlam.ne'

end SturmLiouville

end
