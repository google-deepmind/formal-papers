module

public import PaperLib.Analysis.PDE.SturmLiouville.LiouvilleGauge
public import Mathlib.Data.PNat.Notation
public import TauCeti.Analysis.PDE.Spectrum.Interval.Basic
public import TauCeti.Analysis.PDE.Spectrum.Interval.SineBasis

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Sturm--Liouville Dirichlet and Neumann Spectra on Intervals

This module classifies eigenvalues, eigenfunctions, interior nodal sign properties, and eigenspace
dimensions for one-dimensional advection--diffusion operators $-d\varphi'' - b\varphi' =
\lambda\varphi$ under classical Dirichlet and Neumann boundary conditions on $[0, \ell]$
($\ell > 0$) under standard Lean axioms:

1. **Dirichlet problem on $[0, \ell]$**: eigenvalues
   $\lambda_n^{\mathrm{D}}(d, b) = \frac{b^2}{4d} + d\frac{n^2 \pi^2}{\ell^2}$ ($n \ge 1$) with
   one-dimensional eigenspaces spanned by
   $\varphi_n^{\mathrm{D}}(x) = \mathrm{e}^{-bx/(2d)} \sin(n\pi x / \ell)$, strict interior
   positivity of the ground-state mode $\varphi_1^{\mathrm{D}}$ on $(0, \ell)$ with strict
   interior sign changes of every excited mode $\varphi_n^{\mathrm{D}}$ ($n \ge 2$), weak-form
   equivalence with `TauCeti.PDE.isDirichletEigenvalue_laplacian_intervalDomain_iff` when
   $(d, b) = (1, 0)$, and non-existence of nontrivial $C^1$ solutions when $d = 0$ unless
   $b = \lambda = 0$.
2. **Neumann problem on $[0, \ell]$**: eigenvalues $\lambda_0 = 0$ (spanned by constants) and
   $\lambda_n^{\mathrm{D}}(d, b)$ ($n \ge 1$, spanned by
   $\varphi_n^{\mathrm{N}}(x) = \mathrm{e}^{-bx/(2d)}
   (\frac{dn\pi}{\ell}\cos(\frac{n\pi x}{\ell}) + \frac{b}{2}\sin(\frac{n\pi x}{\ell}))$),
   nonnegativity of the Neumann spectrum, one-dimensional eigenspaces, and spectral collapse to
   $\{0\}$ when $d = 0$.

## Main declarations

* `SturmLiouville.dirichletEigenval1D`, `SturmLiouville.dirichletEigenval1D_def`,
  `SturmLiouville.dirichletEigenval1D_apply`, `SturmLiouville.dirichletEigenval1D_pos`,
  `SturmLiouville.dirichletEigenval1D_strictMono`, `SturmLiouville.dirichletEigenfun1D`,
  `SturmLiouville.dirichletEigenfun1D_def`, `SturmLiouville.dirichletEigenfun1D_apply`,
  `SturmLiouville.dirichletEigenfun1D_one_pos`,
  `SturmLiouville.exists_pos_and_neg_dirichletEigenfun1D_of_two_le`.
* `SturmLiouville.IsDirichletEigenpair1D`, `SturmLiouville.isDirichletEigenpair1D_def`,
  `SturmLiouville.isDirichletEigenpair1D_iff`, `SturmLiouville.IsDirichletEigenvalue1D`,
  `SturmLiouville.isDirichletEigenvalue1D_def`,
  `SturmLiouville.isDirichletEigenvalue1D_iff_exists`,
  `SturmLiouville.isDirichletEigenpair1D_dirichletEigenfun1D`,
  `SturmLiouville.isDirichletEigenvalue1D_iff`,
  `SturmLiouville.eq_const_mul_dirichletEigenfun1D`,
  `SturmLiouville.isDirichletEigenvalue1D_noDrift_iff_weak`,
  `SturmLiouville.not_isDirichletEigenvalue1D_zero_diffusion`,
  `SturmLiouville.not_isDirichletEigenvalue1D_of_zero_diffusion`.
* `SturmLiouville.neumannEigenfun1D`, `SturmLiouville.neumannEigenfun1D_def`,
  `SturmLiouville.neumannEigenfun1D_apply`, `SturmLiouville.neumannEigenfun1D_zero`,
  `SturmLiouville.IsNeumannEigenpair1D`, `SturmLiouville.isNeumannEigenpair1D_def`,
  `SturmLiouville.isNeumannEigenpair1D_iff`, `SturmLiouville.IsNeumannEigenvalue1D`,
  `SturmLiouville.isNeumannEigenvalue1D_def`, `SturmLiouville.isNeumannEigenvalue1D_iff_exists`,
  `SturmLiouville.isNeumannEigenpair1D_zero`,
  `SturmLiouville.isNeumannEigenpair1D_neumannEigenfun1D`,
  `SturmLiouville.isNeumannEigenvalue1D_iff`, `SturmLiouville.nonneg_of_isNeumannEigenvalue1D`,
  `SturmLiouville.eq_const_of_isNeumannEigenpair1D_zero`,
  `SturmLiouville.eq_const_mul_neumannEigenfun1D`,
  `SturmLiouville.exists_pos_and_neg_neumannEigenfun1D_of_pos`,
  `SturmLiouville.isNeumannEigenvalue1D_zero_diffusion_iff`.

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

/-! ### 1. Dirichlet Advection--Diffusion Eigenproblem on `[0, ℓ]` -/

/-- The $n$-th Dirichlet eigenvalue
$\lambda_n^{\mathrm{D}}(d, b) = \frac{b^2}{4d} + d\frac{n^2\pi^2}{\ell^2}$ of
$-d\varphi'' - b\varphi' = \lambda\varphi$ on $[0, \ell]$. -/
def dirichletEigenval1D (ℓ d b : ℝ) (n : ℕ) : ℝ :=
  b ^ 2 / (4 * d) + d * (n * Real.pi / ℓ) ^ 2

/-- Definitional unfolding of `dirichletEigenval1D`. -/
theorem dirichletEigenval1D_def (ℓ d b : ℝ) (n : ℕ) :
    dirichletEigenval1D ℓ d b n = b ^ 2 / (4 * d) + d * (n * Real.pi / ℓ) ^ 2 := by
  rfl

/-- Pointwise evaluation of `dirichletEigenval1D`. -/
@[simp, grind =]
theorem dirichletEigenval1D_apply (ℓ d b : ℝ) (n : ℕ) :
    dirichletEigenval1D ℓ d b n = b ^ 2 / (4 * d) + d * (n * Real.pi / ℓ) ^ 2 := by
  rfl

/-- Positivity of `dirichletEigenval1D` for $d > 0$, $\ell > 0$, and $n \ge 1$. -/
theorem dirichletEigenval1D_pos {ℓ d b : ℝ} {n : ℕ} (hd : 0 < d) (hℓ : 0 < ℓ) (hn : 0 < n) :
    0 < dirichletEigenval1D ℓ d b n := by
  rw [dirichletEigenval1D_apply]
  have h1 : 0 ≤ b ^ 2 / (4 * d) := by positivity
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2 : 0 < d * (n * Real.pi / ℓ) ^ 2 := by positivity
  linarith

/-- Strict monotonicity of `n ↦ dirichletEigenval1D ℓ d b n` on `ℕ+` for $d > 0$ and
$\ell > 0$. -/
theorem dirichletEigenval1D_strictMono {ℓ d b : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ) :
    StrictMono (fun n : ℕ+ ↦ dirichletEigenval1D ℓ d b n) := by
  intro m n hmn; simp only [dirichletEigenval1D_apply]
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hlt : (m : ℝ) < n := Nat.cast_lt.mpr hmn
  gcongr

/-- The $n$-th Dirichlet eigenfunction
$\varphi_n^{\mathrm{D}}(x) = \mathrm{e}^{-bx/(2d)} \sin(n\pi x / \ell)$ on $[0, \ell]$. -/
def dirichletEigenfun1D (ℓ d b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(b * x / (2 * d))) * Real.sin (n * Real.pi * x / ℓ)

/-- Definitional unfolding of `dirichletEigenfun1D`. -/
theorem dirichletEigenfun1D_def (ℓ d b : ℝ) (n : ℕ) :
    dirichletEigenfun1D ℓ d b n =
      fun x ↦ Real.exp (-(b * x / (2 * d))) * Real.sin (n * Real.pi * x / ℓ) := by
  rfl

/-- Pointwise evaluation of `dirichletEigenfun1D`. -/
@[simp, grind =]
theorem dirichletEigenfun1D_apply (ℓ d b : ℝ) (n : ℕ) (x : ℝ) :
    dirichletEigenfun1D ℓ d b n x =
      Real.exp (-(b * x / (2 * d))) * Real.sin (n * Real.pi * x / ℓ) := by
  rfl

/-- Strict positivity of the ground-state Dirichlet eigenfunction `dirichletEigenfun1D ℓ d b 1`
on the open interval $(0, \ell)$ when $\ell > 0$. -/
theorem dirichletEigenfun1D_one_pos {ℓ d b : ℝ} (hℓ : 0 < ℓ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ℓ) :
    0 < dirichletEigenfun1D ℓ d b 1 x := by
  rw [dirichletEigenfun1D_apply]
  have hpos : 0 < (1 : ℕ) * Real.pi * x / ℓ := by
    simp only [Nat.cast_one, one_mul]
    exact div_pos (mul_pos Real.pi_pos hx.1) hℓ
  have hlt : (1 : ℕ) * Real.pi * x / ℓ < Real.pi := by
    simp only [Nat.cast_one, one_mul]
    exact (div_lt_iff₀ hℓ).mpr (mul_lt_mul_of_pos_left hx.2 Real.pi_pos)
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hpos hlt)

/-- Interior nodal sign change of excited Dirichlet modes: for $\ell > 0$ and $n \ge 2$,
`dirichletEigenfun1D ℓ d b n` attains both strictly positive and strictly negative values on
$(0, \ell)$. -/
theorem exists_pos_and_neg_dirichletEigenfun1D_of_two_le {ℓ d b : ℝ} {n : ℕ}
    (hℓ : 0 < ℓ) (hn : 2 ≤ n) :
    (∃ x₁ ∈ Set.Ioo 0 ℓ, 0 < dirichletEigenfun1D ℓ d b n x₁) ∧
      (∃ x₂ ∈ Set.Ioo 0 ℓ, dirichletEigenfun1D ℓ d b n x₂ < 0) := by
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hden_pos : 0 < 2 * (n : ℝ) := by positivity
  refine ⟨⟨ℓ / (2 * n), ?_, ?_⟩, ⟨3 * ℓ / (2 * n), ?_, ?_⟩⟩
  · exact ⟨div_pos hℓ hden_pos, (div_lt_iff₀ hden_pos).mpr (by nlinarith)⟩
  · rw [dirichletEigenfun1D_apply]
    have harg : (n : ℝ) * Real.pi * (ℓ / (2 * n)) / ℓ = Real.pi / 2 := by
      field_simp [hn_pos.ne', hℓ.ne']
    rw [harg, Real.sin_pi_div_two, mul_one]
    exact Real.exp_pos _
  · exact ⟨div_pos (by positivity) hden_pos, (div_lt_iff₀ hden_pos).mpr (by nlinarith)⟩
  · rw [dirichletEigenfun1D_apply]
    have harg : (n : ℝ) * Real.pi * (3 * ℓ / (2 * n)) / ℓ = Real.pi / 2 + Real.pi := by
      field_simp [hn_pos.ne', hℓ.ne']; ring
    rw [harg, Real.sin_add_pi, Real.sin_pi_div_two, mul_neg_one]
    exact neg_lt_zero.mpr (Real.exp_pos _)

/-- Predicate stating that $(\lambda, \varphi)$ is a classical $C^2$ Dirichlet eigenpair of
`advDiffOp1D d b lam` on $[0, \ell]$. -/
def IsDirichletEigenpair1D (ℓ d b lam : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ (∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b lam φ x = 0) ∧
    φ 0 = 0 ∧ φ ℓ = 0 ∧ ∃ x ∈ Set.Ioo 0 ℓ, φ x ≠ 0

/-- Definitional unfolding of `IsDirichletEigenpair1D`. -/
theorem isDirichletEigenpair1D_def (ℓ d b lam : ℝ) (φ : ℝ → ℝ) :
    IsDirichletEigenpair1D ℓ d b lam φ =
      (ContDiff ℝ 2 φ ∧ (∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b lam φ x = 0) ∧
        φ 0 = 0 ∧ φ ℓ = 0 ∧ ∃ x ∈ Set.Ioo 0 ℓ, φ x ≠ 0) := by
  rfl

/-- Characterization of `IsDirichletEigenpair1D`. -/
@[simp, grind =]
theorem isDirichletEigenpair1D_iff (ℓ d b lam : ℝ) (φ : ℝ → ℝ) :
    IsDirichletEigenpair1D ℓ d b lam φ ↔
      ContDiff ℝ 2 φ ∧ (∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b lam φ x = 0) ∧
        φ 0 = 0 ∧ φ ℓ = 0 ∧ ∃ x ∈ Set.Ioo 0 ℓ, φ x ≠ 0 := by
  exact Iff.rfl

/-- Predicate stating that $\lambda$ is a classical Dirichlet eigenvalue of
`advDiffOp1D d b` on $[0, \ell]$. -/
def IsDirichletEigenvalue1D (ℓ d b lam : ℝ) : Prop :=
  ∃ φ, IsDirichletEigenpair1D ℓ d b lam φ

/-- Definitional unfolding of `IsDirichletEigenvalue1D`. -/
theorem isDirichletEigenvalue1D_def (ℓ d b lam : ℝ) :
    IsDirichletEigenvalue1D ℓ d b lam = ∃ φ, IsDirichletEigenpair1D ℓ d b lam φ := by
  rfl

/-- Characterization of `IsDirichletEigenvalue1D` via existence of a Dirichlet eigenpair. -/
@[simp, grind =]
theorem isDirichletEigenvalue1D_iff_exists (ℓ d b lam : ℝ) :
    IsDirichletEigenvalue1D ℓ d b lam ↔ ∃ φ, IsDirichletEigenpair1D ℓ d b lam φ := by
  exact Iff.rfl

private lemma contDiff_dirichletEigenfun1D (ℓ d b : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (dirichletEigenfun1D ℓ d b n) := by
  rw [dirichletEigenfun1D_def]
  exact (Real.contDiff_exp.comp
    ((contDiff_const.mul contDiff_id).div_const (2 * d)).neg).mul
    (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const ℓ))

/-- For $d > 0$, $\ell > 0$, and $n \ge 1$, `(dirichletEigenval1D ℓ d b n,
dirichletEigenfun1D ℓ d b n)` is a classical Dirichlet eigenpair on $[0, \ell]$. -/
theorem isDirichletEigenpair1D_dirichletEigenfun1D {ℓ d b : ℝ} {n : ℕ}
    (hd : 0 < d) (hℓ : 0 < ℓ) (hn : 0 < n) :
    IsDirichletEigenpair1D ℓ d b (dirichletEigenval1D ℓ d b n)
      (dirichletEigenfun1D ℓ d b n) := by
  have hsmooth := contDiff_dirichletEigenfun1D ℓ d b n
  have hode : ∀ x ∈ Set.Icc 0 ℓ,
      advDiffOp1D d b (dirichletEigenval1D ℓ d b n)
        (dirichletEigenfun1D ℓ d b n) x = 0 := fun x _ ↦ by
    have hgauge : liouvilleGauge d b (dirichletEigenfun1D ℓ d b n) =
        fun t : ℝ ↦ Real.sin ((n * Real.pi / ℓ) * t) := by
      ext t
      rw [liouvilleGauge_apply, dirichletEigenfun1D_apply, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul, mul_div_right_comm]
    have hred := (advDiffOp1D_eq_zero_iff_liouvilleGauge
      (b := b) (lam := dirichletEigenval1D ℓ d b n) hd.ne' hsmooth.contDiffAt (x := x)).mpr
    rw [hgauge, iteratedDeriv_two_sin_mul] at hred
    have hreq : -(-((n * Real.pi / ℓ) ^ 2 * Real.sin (n * Real.pi / ℓ * x))) =
        (dirichletEigenval1D ℓ d b n / d - b ^ 2 / (4 * d ^ 2)) *
          Real.sin (n * Real.pi / ℓ * x) := by
      rw [dirichletEigenval1D_apply]; field_simp [hd.ne']; ring
    rw [advDiffOp1D_apply]; linarith [hred hreq]
  have hℓ_bc : dirichletEigenfun1D ℓ d b n ℓ = 0 := by
    rw [dirichletEigenfun1D_apply, mul_div_cancel_right₀ _ hℓ.ne',
      Real.sin_nat_mul_pi, mul_zero]
  refine ⟨hsmooth, hode, by simp [dirichletEigenfun1D_apply], hℓ_bc, ℓ / (2 * n), ?_, ?_⟩
  · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hle : ℓ / (2 * n) ≤ ℓ / 2 := div_le_div_of_nonneg_left hℓ.le two_pos (by linarith)
    exact ⟨by positivity, by linarith⟩
  · rw [dirichletEigenfun1D_apply]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have harg : (n : ℝ) * Real.pi * (ℓ / (2 * n)) / ℓ = Real.pi / 2 := by
      field_simp [hn', hℓ.ne']
    rw [harg, Real.sin_pi_div_two, mul_one]; exact Real.exp_ne_zero _

/-- Complete spectral classification of the 1D Dirichlet advection--diffusion problem on
$[0, \ell]$ for $d > 0$ and $\ell > 0$: $\lambda$ is a Dirichlet eigenvalue if and only if
$\lambda = \lambda_n^{\mathrm{D}}(d, b)$ for some $n \ge 1$. -/
theorem isDirichletEigenvalue1D_iff {ℓ d b lam : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ) :
    IsDirichletEigenvalue1D ℓ d b lam ↔
      ∃ n : ℕ, 0 < n ∧ lam = dirichletEigenval1D ℓ d b n := by
  refine ⟨fun ⟨φ, hφ_cont, hφ_ode, hφ0, hφℓ, x₀, hx₀, hφx₀⟩ ↦ ?_, ?_⟩
  · let ψ : ℝ → ℝ := liouvilleGauge d b φ
    have hψ_cont : ContDiff ℝ 2 ψ := contDiff_liouvilleGauge hφ_cont d b
    have hψ0 : ψ 0 = 0 := by simp [ψ, liouvilleGauge_apply, hφ0]
    have hψℓ : ψ ℓ = 0 := by simp [ψ, liouvilleGauge_apply, hφℓ]
    have hψx₀ : ψ x₀ ≠ 0 := by
      dsimp only [ψ]; rw [liouvilleGauge_apply]
      exact mul_ne_zero (Real.exp_ne_zero _) hφx₀
    let μ : ℝ := lam / d - b ^ 2 / (4 * d ^ 2)
    have hψ_ode : ∀ x ∈ Set.Icc 0 ℓ, -iteratedDeriv 2 ψ x = μ * ψ x := fun x hx ↦ by
      have hL := hφ_ode x hx; rw [advDiffOp1D_apply] at hL
      exact (advDiffOp1D_eq_zero_iff_liouvilleGauge hd.ne' hφ_cont.contDiffAt).mp (by linarith)
    rcases le_or_gt μ 0 with hμ | hμ
    · exact False.elim (hψx₀ (eq_zero_of_iteratedDeriv_two_eq_mul_of_nonneg hψ_cont hℓ.le
        (neg_nonneg.mpr hμ) (fun x hx ↦ by linarith [hψ_ode x hx]) hψ0 hψℓ
        x₀ (Set.Ioo_subset_Icc_self hx₀)))
    · let ω : ℝ := Real.sqrt μ
      have hω : 0 < ω := Real.sqrt_pos.mpr hμ
      have hω_sq : ω ^ 2 = μ := Real.sq_sqrt hμ.le
      have hsin_form := eq_sin_div_of_iteratedDeriv_two_add_sq_mul_eq_zero hψ_cont hω
        (fun x hx ↦ by rw [hω_sq]; linarith [hψ_ode x hx]) hψ0
      have hderiv_ne : deriv ψ 0 / ω ≠ 0 := fun hzero ↦ by
        have hx₀_eq := hsin_form x₀ (Set.Ioo_subset_Icc_self hx₀)
        rw [hzero, zero_mul] at hx₀_eq; exact hψx₀ hx₀_eq
      have hsin_ℓ : Real.sin (ω * ℓ) = 0 := by
        have hℓ_eq := hsin_form ℓ ⟨hℓ.le, le_rfl⟩; rw [hψℓ] at hℓ_eq
        exact (mul_eq_zero.mp hℓ_eq.symm).resolve_left hderiv_ne
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_ℓ
      have hk_pos : 0 < k := Int.cast_pos.mp (pos_of_mul_pos_left
        (by linarith [mul_pos hω hℓ] : 0 < (k : ℝ) * Real.pi) Real.pi_pos.le)
      refine ⟨k.natAbs, Int.natAbs_pos.mpr hk_pos.ne', ?_⟩
      have hk_cast : ((k.natAbs : ℕ) : ℝ) = k := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hk_pos.le]
      have hω_eq : ω = k.natAbs * Real.pi / ℓ := by
        rw [hk_cast]; field_simp [hℓ.ne']; linarith
      have hμ_eq : lam / d - b ^ 2 / (4 * d ^ 2) = (k.natAbs * Real.pi / ℓ) ^ 2 := by
        rw [← hω_eq, hω_sq]
      rw [dirichletEigenval1D_apply]; field_simp [hd.ne'] at hμ_eq ⊢; linarith
  · rintro ⟨n, hn, rfl⟩
    exact ⟨dirichletEigenfun1D ℓ d b n, isDirichletEigenpair1D_dirichletEigenfun1D hd hℓ hn⟩

/-- Simplicity of Dirichlet eigenspaces on $[0, \ell]$: every eigenpair at
`dirichletEigenval1D ℓ d b n` is a nonzero scalar multiple of `dirichletEigenfun1D ℓ d b n`. -/
theorem eq_const_mul_dirichletEigenfun1D {ℓ d b : ℝ} {n : ℕ}
    (hd : 0 < d) (hℓ : 0 < ℓ) (hn : 0 < n) {φ : ℝ → ℝ}
    (hφ : IsDirichletEigenpair1D ℓ d b (dirichletEigenval1D ℓ d b n) φ) :
    ∃ α ≠ 0, ∀ x ∈ Set.Icc 0 ℓ, φ x = α * dirichletEigenfun1D ℓ d b n x := by
  obtain ⟨hφ_cont, hφ_ode, hφ0, _, x₂, hx₂, hφx₂⟩ := hφ
  obtain ⟨h1_cont, h1_ode, h1_0, _, x₁, hx₁, h1_x₁⟩ :=
    isDirichletEigenpair1D_dirichletEigenfun1D (b := b) hd hℓ hn
  have hw0 : TauCeti.scalarWronskian (dirichletEigenfun1D ℓ d b n)
      (deriv (dirichletEigenfun1D ℓ d b n)) φ (deriv φ) 0 = 0 := by
    rw [TauCeti.scalarWronskian_apply, h1_0, hφ0, zero_mul, mul_zero, sub_zero]
  obtain ⟨α, hα⟩ := exists_smul_eq_of_advDiffOp1D_eq_zero hd h1_cont hφ_cont h1_ode hφ_ode
    ⟨0, ⟨le_rfl, hℓ.le⟩, hw0⟩ ⟨x₁, Set.Ioo_subset_Icc_self hx₁, h1_x₁⟩
  refine ⟨α, fun hα0 ↦ ?_, hα⟩
  have hx₂_eq := hα x₂ (Set.Ioo_subset_Icc_self hx₂)
  rw [hα0, zero_mul] at hx₂_eq; exact hφx₂ hx₂_eq

/-- Bridge between the classical 1D Dirichlet spectrum (`d = 1, b = 0`) and the weak Sobolev
Dirichlet spectrum `TauCeti.PDE.isDirichletEigenvalue_laplacian_intervalDomain_iff` on
`TauCeti.PDE.intervalDomain 0 ℓ`. -/
theorem isDirichletEigenvalue1D_noDrift_iff_weak {ℓ lam : ℝ} (hℓ : 0 < ℓ) :
    IsDirichletEigenvalue1D ℓ 1 0 lam ↔
      TauCeti.PDE.IsDirichletEigenvalue MeasureTheory.volume
        (TauCeti.PDE.intervalDomain 0 ℓ) (fun _ ↦ 1) 0 0 lam := by
  rw [isDirichletEigenvalue1D_iff zero_lt_one hℓ,
    TauCeti.PDE.isDirichletEigenvalue_laplacian_intervalDomain_iff hℓ]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [dirichletEigenval1D_apply]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one, zero_div,
    zero_add, one_mul, sub_zero]

/-- Non-existence of nontrivial $C^1$ Dirichlet solutions when $d = 0$ unless
$b = \lambda = 0$. -/
theorem not_isDirichletEigenvalue1D_zero_diffusion {ℓ b lam : ℝ} (hℓ : 0 < ℓ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsol : ∀ x ∈ Set.Icc 0 ℓ, b * deriv φ x + lam * φ x = 0)
    (hφ0 : φ 0 = 0) (hne : b ≠ 0 ∨ lam ≠ 0) :
    ∀ x ∈ Set.Icc 0 ℓ, φ x = 0 := by
  rcases ne_or_eq b 0 with hb | rfl
  · exact eq_zero_on_Icc_of_zero_diffusion_ode hb hφ hsol ⟨le_rfl, hℓ.le⟩ hφ0
  · have hlam : lam ≠ 0 := hne.resolve_left (not_not.mpr rfl)
    intro x hx; have h := hsol x hx; rw [zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left hlam

/-- Corollary for `IsDirichletEigenvalue1D`: when $d = 0$ and $(b, \lambda) \neq (0, 0)$, no
classical Dirichlet eigenvalue exists on $[0, \ell]$. -/
theorem not_isDirichletEigenvalue1D_of_zero_diffusion {ℓ b lam : ℝ} (hℓ : 0 < ℓ)
    (hne : b ≠ 0 ∨ lam ≠ 0) : ¬ IsDirichletEigenvalue1D ℓ 0 b lam := by
  rintro ⟨φ, hφ_cont, hφ_ode, hφ0, _, x₀, hx₀, hφx₀⟩
  have hsol : ∀ x ∈ Set.Icc 0 ℓ, b * deriv φ x + lam * φ x = 0 := fun x hx ↦ by
    have hL := hφ_ode x hx; rw [advDiffOp1D_apply, zero_mul, zero_add] at hL; exact hL
  exact hφx₀ (not_isDirichletEigenvalue1D_zero_diffusion hℓ
    (hφ_cont.of_le (by norm_num)) hsol hφ0 hne x₀ (Set.Ioo_subset_Icc_self hx₀))

/-! ### 2. Neumann Advection--Diffusion Eigenproblem on `[0, ℓ]` -/

/-- The $n$-th Neumann eigenfunction on $[0, \ell]$: constant $1$ for $n = 0$, and
$\varphi_n^{\mathrm{N}}(x) = \mathrm{e}^{-bx/(2d)}
\bigl(\frac{dn\pi}{\ell}\cos(\frac{n\pi x}{\ell}) + \frac{b}{2}\sin(\frac{n\pi x}{\ell})\bigr)$
for $n \ge 1$. -/
def neumannEigenfun1D (ℓ d b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 1 else
    Real.exp (-(b * x / (2 * d))) *
      ((d * n * Real.pi / ℓ) * Real.cos (n * Real.pi * x / ℓ) +
        (b / 2) * Real.sin (n * Real.pi * x / ℓ))

/-- Definitional unfolding of `neumannEigenfun1D`. -/
theorem neumannEigenfun1D_def (ℓ d b : ℝ) (n : ℕ) :
    neumannEigenfun1D ℓ d b n = fun x ↦
      if n = 0 then 1 else
        Real.exp (-(b * x / (2 * d))) *
          ((d * n * Real.pi / ℓ) * Real.cos (n * Real.pi * x / ℓ) +
            (b / 2) * Real.sin (n * Real.pi * x / ℓ)) := by
  rfl

/-- Pointwise evaluation of `neumannEigenfun1D`. -/
@[simp, grind =]
theorem neumannEigenfun1D_apply (ℓ d b : ℝ) (n : ℕ) (x : ℝ) :
    neumannEigenfun1D ℓ d b n x =
      if n = 0 then 1 else
        Real.exp (-(b * x / (2 * d))) *
          ((d * n * Real.pi / ℓ) * Real.cos (n * Real.pi * x / ℓ) +
            (b / 2) * Real.sin (n * Real.pi * x / ℓ)) := by
  rfl

/-- Zeroth Neumann eigenfunction is identically `1`. -/
theorem neumannEigenfun1D_zero (ℓ d b : ℝ) :
    neumannEigenfun1D ℓ d b 0 = fun _ ↦ 1 := by
  ext x; simp [neumannEigenfun1D_apply]

/-- Predicate stating that $(\lambda, \varphi)$ is a classical $C^2$ Neumann eigenpair of
`advDiffOp1D d b lam` on $[0, \ell]$. -/
def IsNeumannEigenpair1D (ℓ d b lam : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ (∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b lam φ x = 0) ∧
    deriv φ 0 = 0 ∧ deriv φ ℓ = 0 ∧ ∃ x ∈ Set.Icc 0 ℓ, φ x ≠ 0

/-- Definitional unfolding of `IsNeumannEigenpair1D`. -/
theorem isNeumannEigenpair1D_def (ℓ d b lam : ℝ) (φ : ℝ → ℝ) :
    IsNeumannEigenpair1D ℓ d b lam φ =
      (ContDiff ℝ 2 φ ∧ (∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b lam φ x = 0) ∧
        deriv φ 0 = 0 ∧ deriv φ ℓ = 0 ∧ ∃ x ∈ Set.Icc 0 ℓ, φ x ≠ 0) := by
  rfl

/-- Characterization of `IsNeumannEigenpair1D`. -/
@[simp, grind =]
theorem isNeumannEigenpair1D_iff (ℓ d b lam : ℝ) (φ : ℝ → ℝ) :
    IsNeumannEigenpair1D ℓ d b lam φ ↔
      ContDiff ℝ 2 φ ∧ (∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b lam φ x = 0) ∧
        deriv φ 0 = 0 ∧ deriv φ ℓ = 0 ∧ ∃ x ∈ Set.Icc 0 ℓ, φ x ≠ 0 := by
  exact Iff.rfl

/-- Predicate stating that $\lambda$ is a classical Neumann eigenvalue of
`advDiffOp1D d b` on $[0, \ell]$. -/
def IsNeumannEigenvalue1D (ℓ d b lam : ℝ) : Prop :=
  ∃ φ, IsNeumannEigenpair1D ℓ d b lam φ

/-- Definitional unfolding of `IsNeumannEigenvalue1D`. -/
theorem isNeumannEigenvalue1D_def (ℓ d b lam : ℝ) :
    IsNeumannEigenvalue1D ℓ d b lam = ∃ φ, IsNeumannEigenpair1D ℓ d b lam φ := by
  rfl

/-- Characterization of `IsNeumannEigenvalue1D` via existence of a Neumann eigenpair. -/
@[simp, grind =]
theorem isNeumannEigenvalue1D_iff_exists (ℓ d b lam : ℝ) :
    IsNeumannEigenvalue1D ℓ d b lam ↔ ∃ φ, IsNeumannEigenpair1D ℓ d b lam φ := by
  exact Iff.rfl

/-- Constant functions form a Neumann eigenpair at $\lambda = 0$ for any $d, b \in \mathbb{R}$
and $\ell > 0$. -/
theorem isNeumannEigenpair1D_zero {ℓ d b : ℝ} (hℓ : 0 < ℓ) :
    IsNeumannEigenpair1D ℓ d b 0 (fun _ ↦ 1) := by
  refine ⟨contDiff_const, fun x _ ↦ ?_, by simp, by simp, 0, ⟨le_rfl, hℓ.le⟩, one_ne_zero⟩
  rw [advDiffOp1D_apply, iteratedDeriv_two_const]; simp

private lemma deriv_dirichletEigenfun1D (ℓ d b : ℝ) (n : ℕ) (x : ℝ) :
    deriv (dirichletEigenfun1D ℓ d b n) x =
      Real.exp (-(b * x / (2 * d))) *
        ((n * Real.pi / ℓ) * Real.cos (n * Real.pi * x / ℓ) -
          (b / (2 * d)) * Real.sin (n * Real.pi * x / ℓ)) := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(b * t / (2 * d))))
      (-(b / (2 * d)) * Real.exp (-(b * x / (2 * d)))) x := by
    convert hasDerivAt_rexp_mul (-(b / (2 * d))) x using 3 <;> ring
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (n * Real.pi * t / ℓ))
      ((n * Real.pi / ℓ) * Real.cos (n * Real.pi * x / ℓ)) x := by
    convert hasDerivAt_sin_mul (n * Real.pi / ℓ) x using 3 <;> ring
  rw [dirichletEigenfun1D_def]; convert (hexp.fun_mul hsin).deriv using 1; ring

private lemma deriv_neumannEigenfun1D {ℓ d b : ℝ} {n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) (x : ℝ) :
    deriv (neumannEigenfun1D ℓ d b n) x =
      -dirichletEigenval1D ℓ d b n * dirichletEigenfun1D ℓ d b n x := by
  have hfn : neumannEigenfun1D ℓ d b n = fun t : ℝ ↦
      Real.exp (-(b * t / (2 * d))) *
        ((d * n * Real.pi / ℓ) * Real.cos (n * Real.pi * t / ℓ) +
          (b / 2) * Real.sin (n * Real.pi * t / ℓ)) :=
    funext fun _ ↦ ite_eq_right hn
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(b * t / (2 * d))))
      (-(b / (2 * d)) * Real.exp (-(b * x / (2 * d)))) x := by
    convert hasDerivAt_rexp_mul (-(b / (2 * d))) x using 4 <;> ring
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (n * Real.pi * t / ℓ))
      (-((n * Real.pi / ℓ) * Real.sin (n * Real.pi * x / ℓ))) x := by
    convert hasDerivAt_cos_mul (n * Real.pi / ℓ) x using 4 <;> ring
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (n * Real.pi * t / ℓ))
      ((n * Real.pi / ℓ) * Real.cos (n * Real.pi * x / ℓ)) x := by
    convert hasDerivAt_sin_mul (n * Real.pi / ℓ) x using 4 <;> ring
  rw [hfn]
  convert (hexp.fun_mul ((hcos.const_mul _).fun_add (hsin.const_mul _))).deriv using 1
  rw [dirichletEigenval1D_apply, dirichletEigenfun1D_apply]
  generalize Real.exp (-(b * x / (2 * d))) = e
  generalize Real.sin (n * Real.pi * x / ℓ) = s
  generalize Real.cos (n * Real.pi * x / ℓ) = c
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0; simp only [div_zero, zero_mul, add_zero, sq, mul_zero]; ring
  · field_simp [hd, hℓ0]; ring

/-- For $d > 0$, $\ell > 0$, and $n \ge 1$, `(dirichletEigenval1D ℓ d b n,
neumannEigenfun1D ℓ d b n)` is a classical Neumann eigenpair on $[0, \ell]$. -/
theorem isNeumannEigenpair1D_neumannEigenfun1D {ℓ d b : ℝ} {n : ℕ}
    (hd : 0 < d) (hℓ : 0 < ℓ) (hn : 0 < n) :
    IsNeumannEigenpair1D ℓ d b (dirichletEigenval1D ℓ d b n)
      (neumannEigenfun1D ℓ d b n) := by
  have hfn : neumannEigenfun1D ℓ d b n = fun t : ℝ ↦
      Real.exp (-(b * t / (2 * d))) *
        ((d * n * Real.pi / ℓ) * Real.cos (n * Real.pi * t / ℓ) +
          (b / 2) * Real.sin (n * Real.pi * t / ℓ)) :=
    funext fun _ ↦ ite_eq_right hn.ne'
  have hsmooth : ContDiff ℝ 2 (neumannEigenfun1D ℓ d b n) := by
    rw [hfn]
    exact (Real.contDiff_exp.comp
      ((contDiff_const.mul contDiff_id).div_const (2 * d)).neg).mul
      ((contDiff_const.mul (Real.contDiff_cos.comp
        ((contDiff_const.mul contDiff_id).div_const ℓ))).add
        (contDiff_const.mul (Real.contDiff_sin.comp
          ((contDiff_const.mul contDiff_id).div_const ℓ))))
  have hderiv_eq : deriv (neumannEigenfun1D ℓ d b n) =
      fun t : ℝ ↦ -dirichletEigenval1D ℓ d b n * dirichletEigenfun1D ℓ d b n t :=
    funext fun t ↦ deriv_neumannEigenfun1D hd.ne' hn.ne' t
  have hode : ∀ x ∈ Set.Icc 0 ℓ,
      advDiffOp1D d b (dirichletEigenval1D ℓ d b n)
        (neumannEigenfun1D ℓ d b n) x = 0 := fun x _ ↦ by
    have hid2 : iteratedDeriv 2 (neumannEigenfun1D ℓ d b n) x =
        -dirichletEigenval1D ℓ d b n * deriv (dirichletEigenfun1D ℓ d b n) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq]
      exact (((contDiff_dirichletEigenfun1D ℓ d b n).differentiable
        (by norm_num) x).hasDerivAt.const_mul (-dirichletEigenval1D ℓ d b n)).deriv
    rw [advDiffOp1D_apply, hid2, deriv_neumannEigenfun1D hd.ne' hn.ne' x,
      deriv_dirichletEigenfun1D, dirichletEigenfun1D_apply, hfn]
    field_simp [hd.ne', hℓ.ne']; ring
  have hd0 : deriv (neumannEigenfun1D ℓ d b n) 0 = 0 := by
    rw [deriv_neumannEigenfun1D hd.ne' hn.ne' 0, dirichletEigenfun1D_apply]; simp
  have hdℓ : deriv (neumannEigenfun1D ℓ d b n) ℓ = 0 := by
    rw [deriv_neumannEigenfun1D hd.ne' hn.ne' ℓ, dirichletEigenfun1D_apply,
      mul_div_cancel_right₀ _ hℓ.ne', Real.sin_nat_mul_pi, mul_zero, mul_zero]
  refine ⟨hsmooth, hode, hd0, hdℓ, 0, ⟨le_rfl, hℓ.le⟩, ?_⟩
  rw [hfn]
  simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, Real.cos_zero, mul_one, Real.sin_zero,
    add_zero, one_mul]
  positivity

private lemma neumann_deriv_eq_zero_or_eigenval {ℓ d b lam : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ)
    {φ : ℝ → ℝ} (hφ_cont : ContDiff ℝ 2 φ)
    (hφ_ode : ∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b lam φ x = 0)
    (hφ'0 : deriv φ 0 = 0) (hφ'ℓ : deriv φ ℓ = 0) :
    (∀ x ∈ Set.Icc 0 ℓ, deriv φ x = 0) ∨
      ∃ n : ℕ, 0 < n ∧ lam = dirichletEigenval1D ℓ d b n := by
  let μ : ℝ := lam / d - b ^ 2 / (4 * d ^ 2)
  let w : ℝ → ℝ := fun x ↦ Real.exp (b * x / (2 * d)) * deriv φ x
  let w₁ : ℝ → ℝ := fun x ↦
    Real.exp (b * x / (2 * d)) * (-(b / (2 * d)) * deriv φ x - (lam / d) * φ x)
  have hφ'_cont : Continuous (deriv φ) := (hφ_cont.deriv' (n := 1)).continuous
  have hw_cont : Continuous w :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const (2 * d))).mul
      hφ'_cont
  have hw₁_cont : Continuous w₁ :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const (2 * d))).mul
      ((continuous_const.mul hφ'_cont).sub (continuous_const.mul hφ_cont.continuous))
  have hid2_eq : ∀ x ∈ Set.Icc 0 ℓ,
      iteratedDeriv 2 φ x = -(b / d) * deriv φ x - (lam / d) * φ x := fun x hx ↦ by
    have hL := hφ_ode x hx; rw [advDiffOp1D_apply] at hL; field_simp [hd.ne']; linarith
  have hw_deriv : ∀ x ∈ Set.Icc 0 ℓ, HasDerivAt w (w₁ x) x := fun x hx ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (b * t / (2 * d)))
        ((b / (2 * d)) * Real.exp (b * x / (2 * d))) x := by
      convert hasDerivAt_rexp_mul (b / (2 * d)) x using 3 <;> ring
    have hd2 : HasDerivAt (deriv φ) (-(b / d) * deriv φ x - (lam / d) * φ x) x := by
      rw [← hid2_eq x hx]; exact (hasDerivAt_of_contDiff_two hφ_cont x).2
    convert hexp.fun_mul hd2 using 1; dsimp only [w₁]; field_simp [hd.ne']; ring
  have hw₁_deriv : ∀ x ∈ Set.Icc 0 ℓ, HasDerivAt w₁ (-μ * w x) x := fun x hx ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (b * t / (2 * d)))
        ((b / (2 * d)) * Real.exp (b * x / (2 * d))) x := by
      convert hasDerivAt_rexp_mul (b / (2 * d)) x using 3 <;> ring
    obtain ⟨hd1, hd2⟩ := hasDerivAt_of_contDiff_two hφ_cont x
    convert hexp.fun_mul ((hd2.const_mul (-(b / (2 * d)))).fun_sub
      (hd1.const_mul (lam / d))) using 1
    rw [hid2_eq x hx]; dsimp only [w, μ]; field_simp [hd.ne']; ring
  have hw0 : w 0 = 0 := by simp [w, hφ'0]
  have hwℓ : w ℓ = 0 := by simp [w, hφ'ℓ]
  rcases le_or_gt μ 0 with hμ | hμ
  · left
    let g : ℝ → ℝ := fun x ↦ w₁ x ^ 2 + (-μ) * w x ^ 2
    have hg_cont : Continuous g := (hw₁_cont.pow 2).add (continuous_const.mul (hw_cont.pow 2))
    have hg_nonneg : ∀ x, 0 ≤ g x :=
      fun x ↦ add_nonneg (sq_nonneg _) (mul_nonneg (neg_nonneg.mpr hμ) (sq_nonneg _))
    have hH : ∀ x ∈ Set.Icc 0 ℓ, HasDerivAt (fun t : ℝ ↦ w t * w₁ t) (g x) x := fun x hx ↦ by
      convert (hw_deriv x hx).fun_mul (hw₁_deriv x hx) using 1; dsimp only [g]; ring
    have hint : ∫ x in (0 : ℝ)..ℓ, g x = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hH x (Set.uIcc_of_le hℓ.le ▸ hx)) (hg_cont.intervalIntegrable 0 ℓ),
        hwℓ, hw0, zero_mul, zero_mul, sub_zero]
    have hg_zero := eqOn_Icc_zero_of_intervalIntegral_eq_zero hℓ hg_cont hg_nonneg hint
    have hw₁_zero : ∀ x ∈ Set.Icc 0 ℓ, w₁ x = 0 := fun x hx ↦ by
      have hgx : w₁ x ^ 2 + (-μ) * w x ^ 2 = 0 := hg_zero hx
      have hsq : w₁ x ^ 2 ≤ 0 := by nlinarith [mul_nonneg (neg_nonneg.mpr hμ) (sq_nonneg (w x))]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    intro x hx
    have hwx : w x = w 0 := eq_of_hasDerivAt_zero_on_Icc
      (fun t ht ↦ by rw [← hw₁_zero t ht]; exact hw_deriv t ht) hx ⟨le_rfl, hℓ.le⟩
    rw [hw0] at hwx; exact (mul_eq_zero.mp hwx).resolve_left (Real.exp_ne_zero _)
  · let ω : ℝ := Real.sqrt μ
    have hω : 0 < ω := Real.sqrt_pos.mpr hμ
    have hω_sq : ω ^ 2 = μ := Real.sq_sqrt hμ.le
    let z : ℝ → ℝ := fun x ↦ w x - (w₁ 0 / ω) * Real.sin (ω * x)
    let z₁ : ℝ → ℝ := fun x ↦ w₁ x - w₁ 0 * Real.cos (ω * x)
    have hz_deriv : ∀ x ∈ Set.Icc 0 ℓ, HasDerivAt z (z₁ x) x := fun x hx ↦ by
      convert (hw_deriv x hx).fun_sub ((hasDerivAt_sin_mul ω x).const_mul (w₁ 0 / ω)) using 1
      dsimp only [z₁]; field_simp [hω.ne']
    have hz₁_deriv : ∀ x ∈ Set.Icc 0 ℓ, HasDerivAt z₁ (-ω ^ 2 * z x) x := fun x hx ↦ by
      convert (hw₁_deriv x hx).fun_sub ((hasDerivAt_cos_mul ω x).const_mul (w₁ 0)) using 1
      dsimp only [z]; rw [← hω_sq]; field_simp [hω.ne']; ring
    have hz_zero := eq_zero_of_hasDerivAt_second_order_abs_le ⟨le_rfl, hℓ.le⟩ hz_deriv hz₁_deriv
      (K₀ := ω ^ 2) (K₁ := 0) (fun x _ ↦ by
        rw [zero_mul, zero_add, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hω)])
      (by simp [z, hw0]) (by simp [z₁])
    rcases eq_or_ne (w₁ 0) 0 with hw₁0 | hw₁0
    · left; intro x hx
      have hzx := (hz_zero x hx).1; dsimp only [z] at hzx
      rw [hw₁0, zero_div, zero_mul, sub_zero] at hzx
      exact (mul_eq_zero.mp hzx).resolve_left (Real.exp_ne_zero _)
    · right
      have hzℓ := (hz_zero ℓ ⟨hℓ.le, le_rfl⟩).1; dsimp only [z] at hzℓ
      rw [hwℓ, zero_sub, neg_eq_zero] at hzℓ
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp
        ((mul_eq_zero.mp hzℓ).resolve_left (div_ne_zero hw₁0 hω.ne'))
      have hk_pos : 0 < k := Int.cast_pos.mp (pos_of_mul_pos_left
        (by linarith [mul_pos hω hℓ] : 0 < (k : ℝ) * Real.pi) Real.pi_pos.le)
      refine ⟨k.natAbs, Int.natAbs_pos.mpr hk_pos.ne', ?_⟩
      have hk_cast : ((k.natAbs : ℕ) : ℝ) = k := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hk_pos.le]
      have hω_eq : ω = k.natAbs * Real.pi / ℓ := by
        rw [hk_cast]; field_simp [hℓ.ne']; linarith
      have hμ_eq : lam / d - b ^ 2 / (4 * d ^ 2) = (k.natAbs * Real.pi / ℓ) ^ 2 := by
        rw [← hω_eq, hω_sq]
      rw [dirichletEigenval1D_apply]
      field_simp [hd.ne'] at hμ_eq ⊢
      linarith

/-- Complete spectral classification of the 1D Neumann advection--diffusion problem on
$[0, \ell]$ for $d > 0$ and $\ell > 0$: $\lambda$ is a Neumann eigenvalue if and only if
$\lambda = 0$ or $\lambda = \lambda_n^{\mathrm{D}}(d, b)$ for some $n \ge 1$. -/
theorem isNeumannEigenvalue1D_iff {ℓ d b lam : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ) :
    IsNeumannEigenvalue1D ℓ d b lam ↔
      lam = 0 ∨ ∃ n : ℕ, 0 < n ∧ lam = dirichletEigenval1D ℓ d b n := by
  refine ⟨fun ⟨φ, hφ_cont, hφ_ode, hφ'0, hφ'ℓ, x₀, hx₀, hφx₀⟩ ↦ ?_, ?_⟩
  · rcases neumann_deriv_eq_zero_or_eigenval hd hℓ hφ_cont hφ_ode hφ'0 hφ'ℓ with
      hderiv0 | heig
    · left
      have hconst : ∀ x ∈ Set.Icc 0 ℓ, φ x = φ x₀ := fun x hx ↦
        eq_of_hasDerivAt_zero_on_Icc
          (fun t ht ↦ by
            rw [← hderiv0 t ht]
            exact (hφ_cont.differentiable (by norm_num) t).hasDerivAt)
          hx hx₀
      have hm_mem : ℓ / 2 ∈ Set.Icc 0 ℓ := ⟨by positivity, half_le_self hℓ.le⟩
      have hid2 : iteratedDeriv 2 φ (ℓ / 2) = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have heq_on : Set.EqOn (deriv φ) 0 (Set.Ioo 0 ℓ) :=
          fun t ht ↦ hderiv0 t (Set.Ioo_subset_Icc_self ht)
        have hnhds : Set.Ioo 0 ℓ ∈ nhds (ℓ / 2) :=
          isOpen_Ioo.mem_nhds ⟨by positivity, half_lt_self hℓ⟩
        rw [← derivWithin_of_mem_nhds hnhds,
          derivWithin_congr heq_on (heq_on ⟨by positivity, half_lt_self hℓ⟩)]
        simp
      have hL := hφ_ode (ℓ / 2) hm_mem
      rw [advDiffOp1D_apply, hid2, hderiv0 (ℓ / 2) hm_mem, mul_zero, mul_zero, add_zero,
        zero_add, hconst (ℓ / 2) hm_mem] at hL
      exact (mul_eq_zero.mp hL).resolve_right hφx₀
    · exact Or.inr heig
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · exact ⟨fun _ ↦ 1, isNeumannEigenpair1D_zero hℓ⟩
    · exact ⟨neumannEigenfun1D ℓ d b n, isNeumannEigenpair1D_neumannEigenfun1D hd hℓ hn⟩

/-- Nonnegativity of all classical Neumann eigenvalues for $d > 0$ and $\ell > 0$. -/
theorem nonneg_of_isNeumannEigenvalue1D {ℓ d b lam : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ)
    (hlam : IsNeumannEigenvalue1D ℓ d b lam) : 0 ≤ lam := by
  rcases (isNeumannEigenvalue1D_iff hd hℓ).mp hlam with rfl | ⟨n, hn, rfl⟩
  · exact le_rfl
  · exact (dirichletEigenval1D_pos hd hℓ hn).le

/-- Simplicity of the zero Neumann eigenspace: any Neumann eigenfunction at $\lambda = 0$ is
constant on $[0, \ell]$. -/
theorem eq_const_of_isNeumannEigenpair1D_zero {ℓ d b : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ)
    {φ : ℝ → ℝ} (hφ : IsNeumannEigenpair1D ℓ d b 0 φ) :
    ∀ x ∈ Set.Icc 0 ℓ, φ x = φ 0 := by
  obtain ⟨hφ_cont, hφ_ode, hφ'0, hφ'ℓ, _⟩ := hφ
  rcases neumann_deriv_eq_zero_or_eigenval hd hℓ hφ_cont hφ_ode hφ'0 hφ'ℓ with
    hderiv0 | ⟨n, hn, hzero⟩
  · exact fun x hx ↦ eq_of_hasDerivAt_zero_on_Icc
      (fun t ht ↦ by
        rw [← hderiv0 t ht]
        exact (hφ_cont.differentiable (by norm_num) t).hasDerivAt)
      hx ⟨le_rfl, hℓ.le⟩
  · exact False.elim ((dirichletEigenval1D_pos hd hℓ hn).ne hzero)

/-- Simplicity of positive Neumann eigenspaces on $[0, \ell]$: every eigenpair at
`dirichletEigenval1D ℓ d b n` ($n \ge 1$) is a nonzero scalar multiple of
`neumannEigenfun1D ℓ d b n`. -/
theorem eq_const_mul_neumannEigenfun1D {ℓ d b : ℝ} {n : ℕ}
    (hd : 0 < d) (hℓ : 0 < ℓ) (hn : 0 < n) {φ : ℝ → ℝ}
    (hφ : IsNeumannEigenpair1D ℓ d b (dirichletEigenval1D ℓ d b n) φ) :
    ∃ α ≠ 0, ∀ x ∈ Set.Icc 0 ℓ, φ x = α * neumannEigenfun1D ℓ d b n x := by
  obtain ⟨hφ_cont, hφ_ode, hφ'0, _, x₂, hx₂, hφx₂⟩ := hφ
  obtain ⟨h1_cont, h1_ode, h1_'0, _, x₁, hx₁, h1_x₁⟩ :=
    isNeumannEigenpair1D_neumannEigenfun1D (b := b) hd hℓ hn
  have hw0 : TauCeti.scalarWronskian (neumannEigenfun1D ℓ d b n)
      (deriv (neumannEigenfun1D ℓ d b n)) φ (deriv φ) 0 = 0 := by
    rw [TauCeti.scalarWronskian_apply, hφ'0, h1_'0, mul_zero, zero_mul, sub_zero]
  obtain ⟨α, hα⟩ := exists_smul_eq_of_advDiffOp1D_eq_zero hd h1_cont hφ_cont h1_ode hφ_ode
    ⟨0, ⟨le_rfl, hℓ.le⟩, hw0⟩ ⟨x₁, hx₁, h1_x₁⟩
  refine ⟨α, fun hα0 ↦ ?_, hα⟩
  have hx₂_eq := hα x₂ hx₂; rw [hα0, zero_mul] at hx₂_eq; exact hφx₂ hx₂_eq

/-- Interior sign change of every positive Neumann eigenfunction ($n \ge 1$): for $d > 0$,
$\ell > 0$, and $n \ge 1$, `neumannEigenfun1D ℓ d b n` attains both strictly positive and strictly
negative values on $(0, \ell)$. -/
theorem exists_pos_and_neg_neumannEigenfun1D_of_pos {ℓ d b : ℝ} {n : ℕ}
    (hd : 0 < d) (hℓ : 0 < ℓ) (hn : 0 < n) :
    (∃ x₁ ∈ Set.Ioo 0 ℓ, 0 < neumannEigenfun1D ℓ d b n x₁) ∧
      (∃ x₂ ∈ Set.Ioo 0 ℓ, neumannEigenfun1D ℓ d b n x₂ < 0) := by
  let φ : ℝ → ℝ := neumannEigenfun1D ℓ d b n
  have hfn : φ = fun x : ℝ ↦
      Real.exp (-(b * x / (2 * d))) *
        ((d * n * Real.pi / ℓ) * Real.cos (n * Real.pi * x / ℓ) +
          (b / 2) * Real.sin (n * Real.pi * x / ℓ)) :=
    funext fun _ ↦ ite_eq_right hn.ne'
  have hcont : Continuous φ := by
    rw [hfn]
    exact (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).div_const (2 * d)).neg).mul
      ((continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).div_const ℓ))).add
        (continuous_const.mul (Real.continuous_sin.comp
          ((continuous_const.mul continuous_id).div_const ℓ))))
  have h0_pos : 0 < φ 0 := by
    rw [hfn]
    simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, Real.cos_zero, mul_one, Real.sin_zero,
      add_zero, one_mul]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds h0_pos))
  let x₁ : ℝ := min (δ₁ / 2) (ℓ / 2)
  have hx₁_pos : 0 < x₁ := lt_min (half_pos hδ₁_pos) (half_pos hℓ)
  refine ⟨⟨x₁, ⟨hx₁_pos, (min_le_right _ _).trans_lt (half_lt_self hℓ)⟩, hδ₁ ?_⟩, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx₁_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  · rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · have hℓ_neg : φ ℓ < 0 := by
        rw [hfn]
        simp only [Nat.cast_one, one_mul, mul_div_cancel_right₀ _ hℓ.ne', Real.cos_pi,
          mul_neg_one, Real.sin_pi, mul_zero, add_zero]
        exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.mpr (by positivity))
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp
        (hcont.continuousAt.eventually (isOpen_Iio.mem_nhds hℓ_neg))
      let x₂ : ℝ := max (ℓ / 2) (ℓ - δ₂ / 2)
      have hx₂_lt : x₂ < ℓ := max_lt (half_lt_self hℓ) (by linarith)
      refine ⟨x₂, ⟨(half_pos hℓ).trans_le (le_max_left _ _), hx₂_lt⟩, hδ₂ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx₂_lt)]
      have hge : ℓ - δ₂ / 2 ≤ x₂ := le_max_right _ _
      linarith
    · have hn2' : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn2
      have hn' : (0 : ℝ) < n := by linarith
      refine ⟨ℓ / n, ⟨div_pos hℓ hn', (div_lt_iff₀ hn').mpr (by nlinarith)⟩, ?_⟩
      change φ (ℓ / n) < 0
      rw [hfn]
      dsimp only
      have harg : (n : ℝ) * Real.pi * (ℓ / n) / ℓ = Real.pi := by
        field_simp [hn'.ne', hℓ.ne']
      rw [harg, Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero, add_zero]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.mpr (by positivity))

/-- Degenerate zero-diffusion Neumann spectrum on $[0, \ell]$: for $d = 0$ and $\ell > 0$,
$\lambda$ is a Neumann eigenvalue if and only if $\lambda = 0$. -/
theorem isNeumannEigenvalue1D_zero_diffusion_iff {ℓ b lam : ℝ} (hℓ : 0 < ℓ) :
    IsNeumannEigenvalue1D ℓ 0 b lam ↔ lam = 0 := by
  refine ⟨fun ⟨φ, hφ_cont, hφ_ode, hφ'0, _, x₀, hx₀, hφx₀⟩ ↦ ?_, ?_⟩
  · by_contra hlam
    rcases eq_or_ne b 0 with rfl | hb
    · have hL := hφ_ode x₀ hx₀
      rw [advDiffOp1D_apply, zero_mul, zero_mul, zero_add, zero_add] at hL
      exact hφx₀ ((mul_eq_zero.mp hL).resolve_left hlam)
    · have hsol : ∀ x ∈ Set.Icc 0 ℓ, b * deriv φ x + lam * φ x = 0 := fun x hx ↦ by
        have hL := hφ_ode x hx; rw [advDiffOp1D_apply, zero_mul, zero_add] at hL; exact hL
      have hL0 := hsol 0 ⟨le_rfl, hℓ.le⟩; rw [hφ'0, mul_zero, zero_add] at hL0
      have hφ0 : φ 0 = 0 := (mul_eq_zero.mp hL0).resolve_left hlam
      exact hφx₀ (eq_zero_on_Icc_of_zero_diffusion_ode hb
        (hφ_cont.of_le (by norm_num)) hsol ⟨le_rfl, hℓ.le⟩ hφ0 x₀ hx₀)
  · rintro rfl; exact ⟨fun _ ↦ 1, isNeumannEigenpair1D_zero hℓ⟩

end SturmLiouville

end
