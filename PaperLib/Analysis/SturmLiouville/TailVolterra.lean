module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oscillatory Tail Volterra Integral Equations and Liouville–Green Asymptotics

This module develops the Neumann-series solvability, $C^2$ regularity, half-line asymptotics, and
holomorphic parameter dependence for oscillatory tail Volterra integral equations on $[x_0, \infty)$
and their Liouville–Green (WKB) specialization:
$$\psi(x) = g(x) + \int_{y \in (x, \infty)} K(x, y)\,\rho(y)\,\psi(y)\,dy, \qquad x \ge x_0,$$
and, for $K_{\mathrm{LG}}(x, y) = (2i)^{-1}\bigl(1 - e^{-2i\Xi(x)} e^{2i\Xi(y)}\bigr)$ with real
phase $\Xi' = \xi > 0$,
$$\psi(x) = 1 + \int_{y \in (x, \infty)} K_{\mathrm{LG}}(x, y)\,\rho(y)\,\psi(y)\,dy,
  \qquad x \ge x_0.$$

## Main declarations

* `SturmLiouville.tailVolterraOp`, `SturmLiouville.tailVolterraIter`,
  `SturmLiouville.tailVolterraSol`, `SturmLiouville.IsTailVolterraSolOn`:
  tail Volterra operator, Neumann iterates, Neumann-series solution, and bounded continuous solution
  predicate on $[x_0, \infty)$.
* `SturmLiouville.norm_tailVolterraIter_le`, `SturmLiouville.summable_tailVolterraIter`,
  `SturmLiouville.tendstoUniformlyOn_tailVolterraIter`,
  `SturmLiouville.isTailVolterraSolOn_tailVolterraSol`,
  `SturmLiouville.IsTailVolterraSolOn.eqOn_Ici`,
  `SturmLiouville.existsUnique_isTailVolterraSolOn`,
  `SturmLiouville.norm_tailVolterraSol_le`, `SturmLiouville.tendsto_tailVolterraSol_sub_zero`:
  simplex bounds, uniform convergence, existence and uniqueness, exponential bound, and decay.
* `SturmLiouville.lgKernel`, `SturmLiouville.norm_lgKernel_le`, `SturmLiouville.lgVolterraSol`,
  `SturmLiouville.lgVolterraSolDeriv`, `SturmLiouville.lgVolterraSolDeriv₂`,
  `SturmLiouville.isTailVolterraSolOn_lgVolterraSol`,
  `SturmLiouville.eqOn_lgVolterraSol_of_isTailVolterraSolOn`,
  `SturmLiouville.hasDerivWithinAt_lgVolterraSol`,
  `SturmLiouville.hasDerivWithinAt_lgVolterraSolDeriv`, `SturmLiouville.lgVolterraSol_ode`,
  `SturmLiouville.tendsto_lgVolterraSol_one`, `SturmLiouville.isLittleO_lgVolterraSolDeriv`,
  `SturmLiouville.tendsto_lgVolterraSolDeriv_div_xi`:
  Liouville–Green specialization, $C^2$ derivatives, modulated ODE, and WKB asymptotics.
* `SturmLiouville.differentiable_tailVolterraSol_affine`,
  `SturmLiouville.differentiable_lgVolterraSol_affine`,
  `SturmLiouville.differentiable_lgVolterraSolDeriv_affine`:
  entire holomorphic dependence for affine perturbations $\rho_z(y) = \rho_0(y) + z\rho_1(y)$.
* `SturmLiouville.isTailVolterraSolOn_lgVolterraSol_exp_neg`,
  `SturmLiouville.tendsto_lgVolterraSol_exp_neg_one`,
  `SturmLiouville.lgVolterraSol_exp_neg_ode`, `SturmLiouville.exists_lgVolterraSol_exp_neg_ne_one`:
  concrete non-vacuity witness on $[0, \infty)$ with $\Xi(x) = x$ and $\rho(y) = e^{-y}$.

## References

* D. R. Yafaev, *Semiclassical analysis in the limit circle case*, arXiv:2106.04196 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Asymptotics
open scoped Nat Topology

namespace SturmLiouville

/-! ### 1. Tail Integral Calculus and Remainder Simplex Identities -/

private lemma tsum_pow_div_factorial_eq_exp (x : ℝ) :
    (∑' n : ℕ, x ^ n / (n ! : ℝ)) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma hasDerivWithinAt_tailIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {x₀ x : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici x₀)) (hf_int : IntegrableOn f (Set.Ici x₀))
    (hx : x ∈ Set.Ici x₀) :
    HasDerivWithinAt (fun t ↦ ∫ y in Set.Ioi t, f y) (-f x) (Set.Ici x₀) x := by
  have h₀ : IntegrableOn f (Set.Ioi x₀) := hf_int.mono_set Ioi_subset_Ici_self
  have hint : IntervalIntegrable f volume x₀ x :=
    (hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx
  have hmeas : StronglyMeasurableAtFilter f (𝓝[Set.Ioi x] x) volume :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hf_cont.aestronglyMeasurable measurableSet_Ici)
      (Filter.mem_of_superset self_mem_nhdsWithin (Ioi_subset_Ici hx))
  have hftc : HasDerivWithinAt (fun t ↦ ∫ y in x₀..t, f y) (f x) (Set.Ici x₀) x := by
    rcases hx.out.eq_or_lt with rfl | hlt
    · exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas
        ((hf_cont x₀ hx).mono (Ioi_subset_Ici hx))
    · have hmeas_nhds : StronglyMeasurableAtFilter f (𝓝 x) volume :=
        AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
          (hf_cont.aestronglyMeasurable measurableSet_Ici) (Ici_mem_nhds hlt)
      exact (intervalIntegral.integral_hasDerivAt_right hint hmeas_nhds
        ((hf_cont x hx).continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt
  have hsub := (hasDerivWithinAt_const x (Set.Ici x₀) (∫ y in Set.Ioi x₀, f y)).sub hftc
  rw [zero_sub] at hsub
  exact hsub.congr
    (fun t ht ↦ eq_sub_of_add_eq'
      (intervalIntegral.integral_interval_add_Ioi h₀ (hf_int.mono_set (Ioi_subset_Ici ht))))
    (eq_sub_of_add_eq'
      (intervalIntegral.integral_interval_add_Ioi h₀ (hf_int.mono_set (Ioi_subset_Ici hx))))

private lemma tailNormInt_nonneg (ρ : ℝ → ℂ) (x : ℝ) : 0 ≤ ∫ y in Set.Ioi x, ‖ρ y‖ :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _

private lemma tailNormInt_antitoneOn {ρ : ℝ → ℂ} {x₀ : ℝ} (hρ_int : IntegrableOn ρ (Set.Ici x₀)) :
    AntitoneOn (fun x ↦ ∫ y in Set.Ioi x, ‖ρ y‖) (Set.Ici x₀) := fun _ hx _ _ hxy ↦
  setIntegral_mono_set (hρ_int.mono_set (Ioi_subset_Ici hx)).norm
    (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall (Ioi_subset_Ioi hxy))

private lemma continuousOn_tailNormInt {ρ : ℝ → ℂ} {x₀ : ℝ}
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀)) :
    ContinuousOn (fun x ↦ ∫ y in Set.Ioi x, ‖ρ y‖) (Set.Ici x₀) :=
  fun _ hx ↦ (hasDerivWithinAt_tailIntegral hρ_cont.norm hρ_int.norm hx).continuousWithinAt

private lemma integrableOn_norm_mul_pow_tailNormInt {ρ : ℝ → ℂ} {x₀ x : ℝ}
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hx : x ∈ Set.Ici x₀) (n : ℕ) :
    IntegrableOn (fun y ↦ ‖ρ y‖ * (∫ t in Set.Ioi y, ‖ρ t‖) ^ n / (n ! : ℝ)) (Set.Ioi x) := by
  let R : ℝ → ℝ := fun y ↦ ∫ t in Set.Ioi y, ‖ρ t‖
  have hf_cont : ContinuousOn (fun y ↦ ‖ρ y‖ * R y ^ n / (n ! : ℝ)) (Set.Ici x₀) :=
    (hρ_cont.norm.mul ((continuousOn_tailNormInt hρ_cont hρ_int).pow n)).div_const _
  refine (((hρ_int.mono_set (Ioi_subset_Ici hx)).norm).const_mul (R x ^ n / (n ! : ℝ))).mono'
    ((hf_cont.aestronglyMeasurable measurableSet_Ici).mono_set (Ioi_subset_Ici hx)) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with y hy
  have hRy0 : 0 ≤ R y := tailNormInt_nonneg ρ y
  have hRy_le : R y ≤ R x := tailNormInt_antitoneOn hρ_int hx (hx.out.trans hy.out.le) hy.out.le
  rw [Real.norm_of_nonneg
    (div_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hRy0 n)) (Nat.cast_nonneg _))]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hRy0 hRy_le n) (norm_nonneg _)) (Nat.cast_nonneg _)).trans_eq (by ring)

private lemma setIntegral_Ioi_norm_mul_pow_tailNormInt {ρ : ℝ → ℂ} {x₀ x : ℝ}
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hx : x ∈ Set.Ici x₀) (n : ℕ) :
    (∫ y in Set.Ioi x, ‖ρ y‖ * (∫ t in Set.Ioi y, ‖ρ t‖) ^ n / (n ! : ℝ)) =
      (∫ t in Set.Ioi x, ‖ρ t‖) ^ (n + 1) / ((n + 1)! : ℝ) := by
  let R : ℝ → ℝ := fun y ↦ ∫ t in Set.Ioi y, ‖ρ t‖
  let F : ℝ → ℝ := fun y ↦ -(R y ^ (n + 1) / ((n + 1)! : ℝ))
  let f : ℝ → ℝ := fun y ↦ ‖ρ y‖ * R y ^ n / (n ! : ℝ)
  have hF_cont : ContinuousOn F (Set.Ici x₀) :=
    (((continuousOn_tailNormInt hρ_cont hρ_int).pow (n + 1)).div_const _).neg
  have hF_deriv : ∀ y ∈ Set.Ici x₀, HasDerivWithinAt F (f y) (Set.Ici x₀) y := fun y hy ↦ by
    have hd : HasDerivWithinAt R (-‖ρ y‖) (Set.Ici x₀) y :=
      hasDerivWithinAt_tailIntegral hρ_cont.norm hρ_int.norm hy
    refine ((hd.pow (n + 1)).div_const ((n + 1)! : ℝ)).neg.congr_deriv ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul]; dsimp [f]; field_simp [hn1]
  have hf_int := integrableOn_norm_mul_pow_tailNormInt hρ_cont hρ_int hx n
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have hR0 : Tendsto R atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
    simpa [F] using ((hR0.pow (n + 1)).div_const ((n + 1)! : ℝ)).neg
  have h_imp : Tendsto (fun b ↦ ∫ y in x..b, f y) atTop (𝓝 (0 - F x)) := by
    refine (hF_tendsto.sub_const (F x)).congr' ?_
    filter_upwards [Ici_mem_atTop x] with b hb
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb
      (hF_cont.mono fun y hy ↦ hx.out.trans hy.1)
      (fun y hy ↦ (hF_deriv y (hx.out.trans hy.1.le)).mono (Ioi_subset_Ici (hx.out.trans hy.1.le)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
        (hf_int.mono_set Ioc_subset_Ioi_self))).symm
  simpa [F, f, R] using
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi x hf_int tendsto_id) h_imp

/-! ### 2. General Tail Volterra Operator and Neumann Series -/

/-- The tail Volterra integral operator $(T u)(x) = \int_{(x, \infty)} K(x, y)\,\rho(y)\,u(y)\,dy$
on $\mathbb{R} \to \mathbb{C}$. -/
def tailVolterraOp (K : ℝ → ℝ → ℂ) (ρ u : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in Set.Ioi x, K x y * ρ y * u y

theorem tailVolterraOp_def (K : ℝ → ℝ → ℂ) (ρ u : ℝ → ℂ) :
    tailVolterraOp K ρ u = fun x ↦ ∫ y in Set.Ioi x, K x y * ρ y * u y := rfl

@[simp, grind =]
theorem tailVolterraOp_apply (K : ℝ → ℝ → ℂ) (ρ u : ℝ → ℂ) (x : ℝ) :
    tailVolterraOp K ρ u x = ∫ y in Set.Ioi x, K x y * ρ y * u y := rfl

/-- Iterates $T^n g$ of the tail Volterra operator `tailVolterraOp K ρ`. -/
def tailVolterraIter (K : ℝ → ℝ → ℂ) (ρ : ℝ → ℂ) : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, g => g
  | n + 1, g => tailVolterraOp K ρ (tailVolterraIter K ρ n g)

theorem tailVolterraIter_def (K : ℝ → ℝ → ℂ) (ρ : ℝ → ℂ) :
    ∀ n g, tailVolterraIter K ρ n g = Nat.recOn n g (fun _ ih ↦ tailVolterraOp K ρ ih)
  | 0, _ => rfl
  | n + 1, g => congrArg (tailVolterraOp K ρ) (tailVolterraIter_def K ρ n g)

@[simp, grind =]
theorem tailVolterraIter_zero (K : ℝ → ℝ → ℂ) (ρ g : ℝ → ℂ) :
    tailVolterraIter K ρ 0 g = g := rfl

@[simp, grind =]
theorem tailVolterraIter_succ (K : ℝ → ℝ → ℂ) (ρ : ℝ → ℂ) (n : ℕ) (g : ℝ → ℂ) :
    tailVolterraIter K ρ (n + 1) g = tailVolterraOp K ρ (tailVolterraIter K ρ n g) := rfl

theorem tailVolterraIter_succ_apply (K : ℝ → ℝ → ℂ) (ρ : ℝ → ℂ) (n : ℕ) (g : ℝ → ℂ) (x : ℝ) :
    tailVolterraIter K ρ (n + 1) g x =
      ∫ y in Set.Ioi x, K x y * ρ y * tailVolterraIter K ρ n g y := rfl

/-- The Neumann-series solution $\psi(x) = \sum_{n=0}^\infty (T^n g)(x)$ of the tail Volterra
integral equation $\psi = g + T \psi$. -/
def tailVolterraSol (K : ℝ → ℝ → ℂ) (ρ g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' n, tailVolterraIter K ρ n g x

theorem tailVolterraSol_def (K : ℝ → ℝ → ℂ) (ρ g : ℝ → ℂ) :
    tailVolterraSol K ρ g = fun x ↦ ∑' n, tailVolterraIter K ρ n g x := rfl

@[simp, grind =]
theorem tailVolterraSol_apply (K : ℝ → ℝ → ℂ) (ρ g : ℝ → ℂ) (x : ℝ) :
    tailVolterraSol K ρ g x = ∑' n, tailVolterraIter K ρ n g x := rfl

/-- A function $u : \mathbb{R} \to \mathbb{C}$ is a bounded continuous solution of $u = g + T u$ on
$[x_0, \infty)$ if $u$ is continuous and norm-bounded on $[x_0, \infty)$ and satisfies
$u(x) = g(x) + (T u)(x)$ for every $x \ge x_0$. -/
def IsTailVolterraSolOn (K : ℝ → ℝ → ℂ) (ρ g u : ℝ → ℂ) (x₀ : ℝ) : Prop :=
  ContinuousOn u (Set.Ici x₀) ∧ BddAbove ((fun x ↦ ‖u x‖) '' Set.Ici x₀) ∧
    ∀ x ∈ Set.Ici x₀, u x = g x + tailVolterraOp K ρ u x

theorem isTailVolterraSolOn_def (K : ℝ → ℝ → ℂ) (ρ g u : ℝ → ℂ) (x₀ : ℝ) :
    IsTailVolterraSolOn K ρ g u x₀ =
      (ContinuousOn u (Set.Ici x₀) ∧ BddAbove ((fun x ↦ ‖u x‖) '' Set.Ici x₀) ∧
        ∀ x ∈ Set.Ici x₀, u x = g x + tailVolterraOp K ρ u x) := rfl

@[simp, grind =]
theorem isTailVolterraSolOn_iff (K : ℝ → ℝ → ℂ) (ρ g u : ℝ → ℂ) (x₀ : ℝ) :
    IsTailVolterraSolOn K ρ g u x₀ ↔
      ContinuousOn u (Set.Ici x₀) ∧ BddAbove ((fun x ↦ ‖u x‖) '' Set.Ici x₀) ∧
        ∀ x ∈ Set.Ici x₀, u x = g x + tailVolterraOp K ρ u x := Iff.rfl

private lemma norm_kernel_mul_le {K : ℝ → ℝ → ℂ} {ρ u : ℝ → ℂ} {x₀ M D x y : ℝ}
    (hK_bdd : ∀ s t, x₀ ≤ s → s ≤ t → ‖K s t‖ ≤ M) (hu_bdd : ∀ t ∈ Set.Ici x₀, ‖u t‖ ≤ D)
    (hx : x ∈ Set.Ici x₀) (hy : y ∈ Set.Ioi x) :
    ‖K x y * ρ y * u y‖ ≤ (M * D) * ‖ρ y‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hK_bdd x₀ x₀ le_rfl le_rfl)
  rw [norm_mul, norm_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (hK_bdd x y hx hy.out.le) (norm_nonneg _))
    (hu_bdd y (hx.out.trans hy.out.le)) (norm_nonneg _)
    (mul_nonneg hM (norm_nonneg _))).trans_eq (by ring)

private lemma integrableOn_kernel_mul {K : ℝ → ℝ → ℂ} {ρ u : ℝ → ℂ} {x₀ M D x : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ x y, x₀ ≤ x → x ≤ y → ‖K x y‖ ≤ M)
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hu_cont : ContinuousOn u (Set.Ici x₀)) (hu_bdd : ∀ x ∈ Set.Ici x₀, ‖u x‖ ≤ D)
    (hx : x ∈ Set.Ici x₀) :
    IntegrableOn (fun y ↦ K x y * ρ y * u y) (Set.Ioi x) := by
  have hK_x : ContinuousOn (fun y ↦ K x y) (Set.Ici x) :=
    hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
  have h_cont : ContinuousOn (fun y ↦ K x y * ρ y * u y) (Set.Ici x) :=
    (hK_x.mul (hρ_cont.mono (Ici_subset_Ici.mpr hx))).mul (hu_cont.mono (Ici_subset_Ici.mpr hx))
  refine (((hρ_int.mono_set (Ioi_subset_Ici hx)).norm).const_mul (M * D)).mono'
    ((h_cont.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with y hy
  exact norm_kernel_mul_le hK_bdd hu_bdd hx hy

private lemma norm_tailVolterraOp_le_const {K : ℝ → ℝ → ℂ} {ρ u : ℝ → ℂ} {x₀ M D x : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ x y, x₀ ≤ x → x ≤ y → ‖K x y‖ ≤ M)
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hu_cont : ContinuousOn u (Set.Ici x₀)) (hu_bdd : ∀ x ∈ Set.Ici x₀, ‖u x‖ ≤ D)
    (hx : x ∈ Set.Ici x₀) :
    ‖tailVolterraOp K ρ u x‖ ≤ (M * D) * ∫ y in Set.Ioi x, ‖ρ y‖ := by
  have h_int := integrableOn_kernel_mul hK_cont hK_bdd hρ_cont hρ_int hu_cont hu_bdd hx
  rw [tailVolterraOp_apply]
  exact (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on h_int.norm
      (((hρ_int.mono_set (Ioi_subset_Ici hx)).norm).const_mul _) measurableSet_Ioi
      fun y hy ↦ norm_kernel_mul_le hK_bdd hu_bdd hx hy).trans_eq (integral_const_mul _ _))

private lemma continuousOn_tailVolterraOp {K : ℝ → ℝ → ℂ} {ρ u : ℝ → ℂ} {x₀ M D : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ x y, x₀ ≤ x → x ≤ y → ‖K x y‖ ≤ M)
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hu_cont : ContinuousOn u (Set.Ici x₀)) (hu_bdd : ∀ x ∈ Set.Ici x₀, ‖u x‖ ≤ D) :
    ContinuousOn (tailVolterraOp K ρ u) (Set.Ici x₀) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hK_bdd x₀ x₀ le_rfl le_rfl)
  let μ : Measure ℝ := volume.restrict (Set.Ici x₀)
  let F : ℝ → ℝ → ℂ := fun x y ↦ (Set.Ioi x).indicator (fun y ↦ K x y * ρ y * u y) y
  have h_cont_F : ContinuousOn (fun x ↦ ∫ y, F x y ∂μ) (Set.Ici x₀) := fun x hx ↦ by
    refine MeasureTheory.continuousWithinAt_of_dominated
      (bound := fun y ↦ (M * D) * ‖ρ y‖) ?_ ?_ ((hρ_int.norm).const_mul (M * D)) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hK_t : ContinuousOn (fun y ↦ K t y) (Set.Ici t) :=
        hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨ht, hy⟩
      have h_ct : ContinuousOn (fun y ↦ K t y * ρ y * u y) (Set.Ici t) :=
        (hK_t.mul (hρ_cont.mono (Ici_subset_Ici.mpr ht))).mul
          (hu_cont.mono (Ici_subset_Ici.mpr ht))
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
        ((h_ct.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self)
        |>.mono_measure Measure.restrict_le_self
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [self_mem_ae_restrict measurableSet_Ici] with y _
      by_cases hty : y ∈ Set.Ioi t
      · simpa only [F, Set.indicator_of_mem hty] using norm_kernel_mul_le hK_bdd hu_bdd ht hty
      · simp only [F, Set.indicator_of_notMem hty, norm_zero]
        have hD : 0 ≤ D := (norm_nonneg _).trans (hu_bdd x₀ self_mem_Ici)
        positivity
    · filter_upwards [Measure.ae_ne μ x, self_mem_ae_restrict measurableSet_Ici] with y hy_ne _
      rcases lt_or_gt_of_ne hy_ne with hyx | hxy
      · refine (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℂ)) (Set.Ici x₀) x
          ).congr_of_eventuallyEq ?_ (by simp [F, not_lt.mpr hyx.le])
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hyx)] with t ht
        simp [F, not_lt.mpr ht.out.le]
      · have h_mem : Set.Ico x₀ y ∈ 𝓝[Set.Ici x₀] x := by
          rw [← Set.Ici_inter_Iio]
          exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hxy))
        have hK_on : ContinuousOn (fun t ↦ K t y) (Set.Icc x₀ y) :=
          hK_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht.1, ht.2⟩
        have h_prod : ContinuousWithinAt (fun t ↦ K t y * ρ y * u y) (Set.Ici x₀) x :=
          (((hK_on x ⟨hx, hxy.le⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset h_mem Ico_subset_Icc_self)).mul
              continuousWithinAt_const).mul continuousWithinAt_const
        refine h_prod.congr_of_eventuallyEq ?_ (by simp [F, hxy])
        filter_upwards [h_mem] with t ht; simp [F, ht.2]
  refine h_cont_F.congr fun x hx ↦ ?_
  dsimp [tailVolterraOp, F, μ]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Ioi_subset_Ici hx)]

private lemma continuousOn_and_norm_tailVolterraIter_le {K : ℝ → ℝ → ℂ} {ρ g : ℝ → ℂ}
    {x₀ M C : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ x y, x₀ ≤ x → x ≤ y → ‖K x y‖ ≤ M)
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hg_cont : ContinuousOn g (Set.Ici x₀)) (hg_bdd : ∀ x ∈ Set.Ici x₀, ‖g x‖ ≤ C) :
    ∀ n : ℕ, ContinuousOn (tailVolterraIter K ρ n g) (Set.Ici x₀) ∧
      ∀ x ∈ Set.Ici x₀,
        ‖tailVolterraIter K ρ n g x‖ ≤
          C * (M * ∫ y in Set.Ioi x, ‖ρ y‖) ^ n / (n ! : ℝ)
  | 0 => ⟨hg_cont, fun x hx ↦ by simpa using hg_bdd x hx⟩
  | n + 1 => by
    obtain ⟨h_cont_n, h_bdd_n⟩ :=
      continuousOn_and_norm_tailVolterraIter_le hK_cont hK_bdd hρ_cont hρ_int hg_cont hg_bdd n
    have hM : 0 ≤ M := (norm_nonneg _).trans (hK_bdd x₀ x₀ le_rfl le_rfl)
    have hC : 0 ≤ C := (norm_nonneg _).trans (hg_bdd x₀ self_mem_Ici)
    let R : ℝ → ℝ := fun x ↦ ∫ y in Set.Ioi x, ‖ρ y‖
    have h_unif_n : ∀ x ∈ Set.Ici x₀,
        ‖tailVolterraIter K ρ n g x‖ ≤ C * (M * R x₀) ^ n / (n ! : ℝ) := fun x hx ↦ by
      have hRx : R x ≤ R x₀ := tailNormInt_antitoneOn hρ_int self_mem_Ici hx hx
      have hRx0 : 0 ≤ R x := tailNormInt_nonneg ρ x
      exact (h_bdd_n x hx).trans (by gcongr)
    refine ⟨continuousOn_tailVolterraOp hK_cont hK_bdd hρ_cont hρ_int h_cont_n h_unif_n,
      fun x hx ↦ ?_⟩
    rw [tailVolterraIter_succ_apply]
    have h_int := integrableOn_kernel_mul hK_cont hK_bdd hρ_cont hρ_int h_cont_n h_unif_n hx
    have h_maj := (integrableOn_norm_mul_pow_tailNormInt hρ_cont hρ_int hx n).const_mul
      (C * M ^ (n + 1))
    calc
      ‖∫ y in Set.Ioi x, K x y * ρ y * tailVolterraIter K ρ n g y‖
        ≤ ∫ y in Set.Ioi x, ‖K x y * ρ y * tailVolterraIter K ρ n g y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in Set.Ioi x, (C * M ^ (n + 1)) * (‖ρ y‖ * R y ^ n / (n ! : ℝ)) :=
          setIntegral_mono_on h_int.norm h_maj measurableSet_Ioi fun y hy ↦ by
            rw [norm_mul, norm_mul]
            exact (mul_le_mul
              (mul_le_mul_of_nonneg_right (hK_bdd x y hx hy.out.le) (norm_nonneg _))
              (h_bdd_n y (hx.out.trans hy.out.le)) (norm_nonneg _)
              (mul_nonneg hM (norm_nonneg _))).trans_eq (by ring)
      _ = C * (M * R x) ^ (n + 1) / ((n + 1)! : ℝ) := by
          rw [integral_const_mul, setIntegral_Ioi_norm_mul_pow_tailNormInt hρ_cont hρ_int hx n]
          ring

/-- Simplex factorial bound for the iterates of the tail Volterra operator: if $|K(x, y)| \le M$
for $x_0 \le x \le y$ and $\|g(x)\| \le C$ on $[x_0, \infty)$, then
$\|(T^n g)(x)\| \le C (M \int_x^\infty \|\rho\|)^n / n!$ for every $x \ge x_0$. -/
theorem norm_tailVolterraIter_le {K : ℝ → ℝ → ℂ} {ρ g : ℝ → ℂ} {x₀ M C : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ x y, x₀ ≤ x → x ≤ y → ‖K x y‖ ≤ M)
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hg_cont : ContinuousOn g (Set.Ici x₀)) (hg_bdd : ∀ x ∈ Set.Ici x₀, ‖g x‖ ≤ C)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ici x₀) :
    ‖tailVolterraIter K ρ n g x‖ ≤
      C * (M * ∫ y in Set.Ioi x, ‖ρ y‖) ^ n / (n ! : ℝ) :=
  (continuousOn_and_norm_tailVolterraIter_le hK_cont hK_bdd hρ_cont hρ_int hg_cont hg_bdd n).2 x hx

/-- Pointwise absolute summability of the Neumann series $\sum_{n=0}^\infty (T^n g)(x)$ on
$[x_0, \infty)$. -/
theorem summable_tailVolterraIter {K : ℝ → ℝ → ℂ} {ρ g : ℝ → ℂ} {x₀ M C : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ x y, x₀ ≤ x → x ≤ y → ‖K x y‖ ≤ M)
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hg_cont : ContinuousOn g (Set.Ici x₀)) (hg_bdd : ∀ x ∈ Set.Ici x₀, ‖g x‖ ≤ C)
    {x : ℝ} (hx : x ∈ Set.Ici x₀) :
    Summable (fun n ↦ tailVolterraIter K ρ n g x) := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (M * ∫ y in Set.Ioi x, ‖ρ y‖)).mul_left C) fun n ↦ ?_
  rw [← mul_div_assoc]
  exact norm_tailVolterraIter_le hK_cont hK_bdd hρ_cont hρ_int hg_cont hg_bdd n hx

/-- Uniform convergence of the Neumann partial sums $\sum_{n < N} (T^n g)(x)$ to
`tailVolterraSol K ρ g` on $[x_0, \infty)$. -/
theorem tendstoUniformlyOn_tailVolterraIter {K : ℝ → ℝ → ℂ} {ρ g : ℝ → ℂ} {x₀ M C : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ x y, x₀ ≤ x → x ≤ y → ‖K x y‖ ≤ M)
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hg_cont : ContinuousOn g (Set.Ici x₀)) (hg_bdd : ∀ x ∈ Set.Ici x₀, ‖g x‖ ≤ C) :
    TendstoUniformlyOn (fun N x ↦ ∑ n ∈ Finset.range N, tailVolterraIter K ρ n g x)
      (tailVolterraSol K ρ g) atTop (Set.Ici x₀) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hK_bdd x₀ x₀ le_rfl le_rfl)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg_bdd x₀ self_mem_Ici)
  let R₀ : ℝ := ∫ y in Set.Ioi x₀, ‖ρ y‖
  refine tendstoUniformlyOn_tsum_nat ((Real.summable_pow_div_factorial (M * R₀)).mul_left C)
    fun n x hx ↦ ?_
  have hRx : (∫ y in Set.Ioi x, ‖ρ y‖) ≤ R₀ := tailNormInt_antitoneOn hρ_int self_mem_Ici hx hx
  have hRx0 : 0 ≤ ∫ y in Set.Ioi x, ‖ρ y‖ := tailNormInt_nonneg ρ x
  rw [← mul_div_assoc]
  exact (norm_tailVolterraIter_le hK_cont hK_bdd hρ_cont hρ_int hg_cont hg_bdd n hx).trans
    (by gcongr)

/-- Exponential norm bound $\|\psi(x)\| \le C \exp(M \int_x^\infty \|\rho\|)$ for the Neumann-series
solution on $[x_0, \infty)$. -/
theorem norm_tailVolterraSol_le {K : ℝ → ℝ → ℂ} {ρ g : ℝ → ℂ} {x₀ M C : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ x y, x₀ ≤ x → x ≤ y → ‖K x y‖ ≤ M)
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hg_cont : ContinuousOn g (Set.Ici x₀)) (hg_bdd : ∀ x ∈ Set.Ici x₀, ‖g x‖ ≤ C)
    {x : ℝ} (hx : x ∈ Set.Ici x₀) :
    ‖tailVolterraSol K ρ g x‖ ≤ C * Real.exp (M * ∫ y in Set.Ioi x, ‖ρ y‖) := by
  let R : ℝ := ∫ y in Set.Ioi x, ‖ρ y‖
  have hsum_maj := (Real.summable_pow_div_factorial (M * R)).mul_left C
  have h_le : ∀ n : ℕ, ‖tailVolterraIter K ρ n g x‖ ≤ C * ((M * R) ^ n / (n ! : ℝ)) := fun n ↦ by
    rw [← mul_div_assoc]
    exact norm_tailVolterraIter_le hK_cont hK_bdd hρ_cont hρ_int hg_cont hg_bdd n hx
  have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_le hsum_maj
  rw [tailVolterraSol_apply]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum h_le hsum_maj).trans_eq
      (by rw [tsum_mul_left, tsum_pow_div_factorial_eq_exp]))

private lemma integral_kernel_mul_tailVolterraSol {K K₁ : ℝ → ℝ → ℂ} {ρ g : ℝ → ℂ}
    {x₀ M M₁ C x : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ u v, x₀ ≤ u → u ≤ v → ‖K u v‖ ≤ M)
    (hK₁_cont : ContinuousOn (Function.uncurry K₁) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK₁_bdd : ∀ u v, x₀ ≤ u → u ≤ v → ‖K₁ u v‖ ≤ M₁)
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hg_cont : ContinuousOn g (Set.Ici x₀)) (hg_bdd : ∀ u ∈ Set.Ici x₀, ‖g u‖ ≤ C)
    (hx : x ∈ Set.Ici x₀) :
    (∫ y in Set.Ioi x, K₁ x y * ρ y * tailVolterraSol K ρ g y) =
      ∑' n, ∫ y in Set.Ioi x, K₁ x y * ρ y * tailVolterraIter K ρ n g y := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hK_bdd x₀ x₀ le_rfl le_rfl)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg_bdd x₀ self_mem_Ici)
  let R₀ : ℝ := ∫ y in Set.Ioi x₀, ‖ρ y‖
  have hsum_R₀ := (Real.summable_pow_div_factorial (M * R₀)).mul_left C
  have h_unif_iter : ∀ n y, y ∈ Set.Ici x₀ →
      ‖tailVolterraIter K ρ n g y‖ ≤ C * ((M * R₀) ^ n / (n ! : ℝ)) := fun n y hy ↦ by
    have hRy : (∫ t in Set.Ioi y, ‖ρ t‖) ≤ R₀ := tailNormInt_antitoneOn hρ_int self_mem_Ici hy hy
    have hRy0 : 0 ≤ ∫ t in Set.Ioi y, ‖ρ t‖ := tailNormInt_nonneg ρ y
    rw [← mul_div_assoc]
    exact (norm_tailVolterraIter_le hK_cont hK_bdd hρ_cont hρ_int hg_cont hg_bdd n hy).trans
      (by gcongr)
  let F : ℕ → ℝ → ℂ := fun n y ↦ K₁ x y * ρ y * tailVolterraIter K ρ n g y
  have hF_int : ∀ n, IntegrableOn (F n) (Set.Ioi x) := fun n ↦
    integrableOn_kernel_mul hK₁_cont hK₁_bdd hρ_cont hρ_int
      (continuousOn_and_norm_tailVolterraIter_le hK_cont hK_bdd hρ_cont hρ_int hg_cont hg_bdd n).1
      (h_unif_iter n) hx
  have hF_sum : Summable (fun n ↦ ∫ y in Set.Ioi x, ‖F n y‖) := by
    have hρ_x : IntegrableOn (fun y ↦ ‖ρ y‖) (Set.Ioi x) :=
      (hρ_int.mono_set (Ioi_subset_Ici hx)).norm
    refine Summable.of_nonneg_of_le
      (fun n ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hsum_R₀.mul_left (M₁ * ∫ y in Set.Ioi x, ‖ρ y‖))
    exact (setIntegral_mono_on (hF_int n).norm (hρ_x.const_mul _) measurableSet_Ioi fun y hy ↦
      norm_kernel_mul_le hK₁_bdd (h_unif_iter n) hx hy).trans_eq
      ((integral_const_mul _ _).trans (by ring))
  refine (setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_).trans
    (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  exact (tsum_mul_left (a := K₁ x y * ρ y)).symm

/-- The Neumann-series solution `tailVolterraSol K ρ g` is a bounded continuous solution of
$u = g + T u$ on $[x_0, \infty)$. -/
theorem isTailVolterraSolOn_tailVolterraSol {K : ℝ → ℝ → ℂ} {ρ g : ℝ → ℂ} {x₀ M C : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ x y, x₀ ≤ x → x ≤ y → ‖K x y‖ ≤ M)
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hg_cont : ContinuousOn g (Set.Ici x₀)) (hg_bdd : ∀ x ∈ Set.Ici x₀, ‖g x‖ ≤ C) :
    IsTailVolterraSolOn K ρ g (tailVolterraSol K ρ g) x₀ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hK_bdd x₀ x₀ le_rfl le_rfl)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg_bdd x₀ self_mem_Ici)
  let R₀ : ℝ := ∫ y in Set.Ioi x₀, ‖ρ y‖
  have h_unif_iter : ∀ n x, x ∈ Set.Ici x₀ →
      ‖tailVolterraIter K ρ n g x‖ ≤ C * ((M * R₀) ^ n / (n ! : ℝ)) := fun n x hx ↦ by
    have hRx : (∫ y in Set.Ioi x, ‖ρ y‖) ≤ R₀ := tailNormInt_antitoneOn hρ_int self_mem_Ici hx hx
    have hRx0 : 0 ≤ ∫ y in Set.Ioi x, ‖ρ y‖ := tailNormInt_nonneg ρ x
    rw [← mul_div_assoc]
    exact (norm_tailVolterraIter_le hK_cont hK_bdd hρ_cont hρ_int hg_cont hg_bdd n hx).trans
      (by gcongr)
  have h_cont : ContinuousOn (tailVolterraSol K ρ g) (Set.Ici x₀) :=
    continuousOn_tsum
      (fun n ↦ (continuousOn_and_norm_tailVolterraIter_le hK_cont hK_bdd hρ_cont hρ_int
        hg_cont hg_bdd n).1)
      ((Real.summable_pow_div_factorial (M * R₀)).mul_left C) h_unif_iter
  have h_bdd : BddAbove ((fun x ↦ ‖tailVolterraSol K ρ g x‖) '' Set.Ici x₀) := by
    refine ⟨C * Real.exp (M * R₀), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hRx : (∫ y in Set.Ioi x, ‖ρ y‖) ≤ R₀ := tailNormInt_antitoneOn hρ_int self_mem_Ici hx hx
    exact (norm_tailVolterraSol_le hK_cont hK_bdd hρ_cont hρ_int hg_cont hg_bdd hx).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hRx hM)) hC)
  refine ⟨h_cont, h_bdd, fun x hx ↦ ?_⟩
  have h_summable_x := summable_tailVolterraIter hK_cont hK_bdd hρ_cont hρ_int hg_cont hg_bdd hx
  rw [tailVolterraSol_apply, h_summable_x.tsum_eq_zero_add]
  simp only [tailVolterraIter_zero, tailVolterraIter_succ_apply, tailVolterraOp_apply]
  rw [integral_kernel_mul_tailVolterraSol hK_cont hK_bdd hK_cont hK_bdd hρ_cont hρ_int
    hg_cont hg_bdd hx]

/-- Uniqueness of bounded continuous solutions to $u = g + T u$ on $[x_0, \infty)$. -/
theorem IsTailVolterraSolOn.eqOn_Ici {K : ℝ → ℝ → ℂ} {ρ g u₁ u₂ : ℝ → ℂ} {x₀ M : ℝ}
    (hu₁ : IsTailVolterraSolOn K ρ g u₁ x₀) (hu₂ : IsTailVolterraSolOn K ρ g u₂ x₀)
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ x y, x₀ ≤ x → x ≤ y → ‖K x y‖ ≤ M)
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀)) :
    Set.EqOn u₁ u₂ (Set.Ici x₀) := by
  obtain ⟨h₁_cont, ⟨D₁, hD₁⟩, h₁_eq⟩ := hu₁
  obtain ⟨h₂_cont, ⟨D₂, hD₂⟩, h₂_eq⟩ := hu₂
  let d : ℝ → ℂ := fun x ↦ u₁ x - u₂ x
  have hd_cont : ContinuousOn d (Set.Ici x₀) := h₁_cont.sub h₂_cont
  have hd_bdd : ∀ x ∈ Set.Ici x₀, ‖d x‖ ≤ D₁ + D₂ := fun x hx ↦
    (norm_sub_le _ _).trans (add_le_add (hD₁ ⟨x, hx, rfl⟩) (hD₂ ⟨x, hx, rfl⟩))
  have hd_eq_iter : ∀ n : ℕ, ∀ x ∈ Set.Ici x₀, d x = tailVolterraIter K ρ n d x := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro x hx
      have h_int₁ := integrableOn_kernel_mul hK_cont hK_bdd hρ_cont hρ_int h₁_cont
        (fun y hy ↦ hD₁ ⟨y, hy, rfl⟩) hx
      have h_int₂ := integrableOn_kernel_mul hK_cont hK_bdd hρ_cont hρ_int h₂_cont
        (fun y hy ↦ hD₂ ⟨y, hy, rfl⟩) hx
      have h_dx : d x = tailVolterraOp K ρ d x := by
        change u₁ x - u₂ x = tailVolterraOp K ρ d x
        rw [h₁_eq x hx, h₂_eq x hx, add_sub_add_left_eq_sub, tailVolterraOp_apply,
          tailVolterraOp_apply, tailVolterraOp_apply, ← integral_sub h_int₁ h_int₂]
        exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp [d]; ring
      rw [h_dx, tailVolterraIter_succ_apply, tailVolterraOp_apply]
      exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        rw [← ih y (hx.out.trans hy.out.le)]
  intro x hx
  suffices h0 : ‖d x‖ = 0 from sub_eq_zero.mp (norm_eq_zero.mp h0)
  have h_bound_n : ∀ n : ℕ,
      ‖d x‖ ≤ (D₁ + D₂) * ((M * ∫ y in Set.Ioi x, ‖ρ y‖) ^ n / (n ! : ℝ)) := fun n ↦ by
    rw [hd_eq_iter n x hx, ← mul_div_assoc]
    exact norm_tailVolterraIter_le hK_cont hK_bdd hρ_cont hρ_int hd_cont hd_bdd n hx
  have h_tendsto : Tendsto
      (fun n : ℕ ↦ (D₁ + D₂) * ((M * ∫ y in Set.Ioi x, ‖ρ y‖) ^ n / (n ! : ℝ)))
      atTop (𝓝 0) := by
    simpa using ((Real.summable_pow_div_factorial
      (M * ∫ y in Set.Ioi x, ‖ρ y‖)).mul_left (D₁ + D₂)).tendsto_atTop_zero
  exact le_antisymm (ge_of_tendsto' h_tendsto h_bound_n) (norm_nonneg _)

/-- Global existence and uniqueness on $[x_0, \infty)$ of bounded continuous solutions to the tail
Volterra integral equation. -/
theorem existsUnique_isTailVolterraSolOn {K : ℝ → ℝ → ℂ} {ρ g : ℝ → ℂ} {x₀ M C : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ x y, x₀ ≤ x → x ≤ y → ‖K x y‖ ≤ M)
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hg_cont : ContinuousOn g (Set.Ici x₀)) (hg_bdd : ∀ x ∈ Set.Ici x₀, ‖g x‖ ≤ C) :
    ∃ u, IsTailVolterraSolOn K ρ g u x₀ ∧
      ∀ v, IsTailVolterraSolOn K ρ g v x₀ → Set.EqOn v u (Set.Ici x₀) :=
  ⟨tailVolterraSol K ρ g,
    isTailVolterraSolOn_tailVolterraSol hK_cont hK_bdd hρ_cont hρ_int hg_cont hg_bdd,
    fun _ hv ↦ hv.eqOn_Ici
      (isTailVolterraSolOn_tailVolterraSol hK_cont hK_bdd hρ_cont hρ_int hg_cont hg_bdd)
      hK_cont hK_bdd hρ_cont hρ_int⟩

/-- Asymptotic decay $\|\psi(x) - g(x)\| \to 0$ as $x \to \infty$ for `tailVolterraSol K ρ g`. -/
theorem tendsto_tailVolterraSol_sub_zero {K : ℝ → ℝ → ℂ} {ρ g : ℝ → ℂ} {x₀ M C : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ x y, x₀ ≤ x → x ≤ y → ‖K x y‖ ≤ M)
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hg_cont : ContinuousOn g (Set.Ici x₀)) (hg_bdd : ∀ x ∈ Set.Ici x₀, ‖g x‖ ≤ C) :
    Tendsto (fun x ↦ tailVolterraSol K ρ g x - g x) atTop (𝓝 0) := by
  have hsol := isTailVolterraSolOn_tailVolterraSol hK_cont hK_bdd hρ_cont hρ_int hg_cont hg_bdd
  have hM : 0 ≤ M := (norm_nonneg _).trans (hK_bdd x₀ x₀ le_rfl le_rfl)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg_bdd x₀ self_mem_Ici)
  let B : ℝ := C * Real.exp (M * ∫ y in Set.Ioi x₀, ‖ρ y‖)
  have h_unif : ∀ x ∈ Set.Ici x₀, ‖tailVolterraSol K ρ g x‖ ≤ B := fun x hx ↦
    (norm_tailVolterraSol_le hK_cont hK_bdd hρ_cont hρ_int hg_cont hg_bdd hx).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (tailNormInt_antitoneOn hρ_int self_mem_Ici hx hx) hM)) hC)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h_zero : Tendsto (fun x ↦ (M * B) * ∫ y in Set.Ioi x, ‖ρ y‖) atTop (𝓝 0) := by
    simpa using (tendsto_integral_Ioi_zero (f := fun y ↦ ‖ρ y‖) tendsto_id).const_mul (M * B)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_zero
  filter_upwards [Ici_mem_atTop x₀] with x hx
  rw [hsol.2.2 x hx, add_sub_cancel_left]
  exact norm_tailVolterraOp_le_const hK_cont hK_bdd hρ_cont hρ_int hsol.1 h_unif hx

/-! ### 3. Oscillatory Liouville–Green Kernel Specialization -/

/-- The Liouville–Green oscillatory kernel
$K_{\mathrm{LG}}(x, y) = (2i)^{-1}\bigl(1 - e^{-2i\Xi(x)} e^{2i\Xi(y)}\bigr)$. -/
def lgKernel (Ξ : ℝ → ℝ) (x y : ℝ) : ℂ :=
  (2 * Complex.I)⁻¹ *
    (1 - Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) * Complex.exp (2 * Complex.I * (Ξ y : ℂ)))

theorem lgKernel_def (Ξ : ℝ → ℝ) :
    lgKernel Ξ = fun x y ↦ (2 * Complex.I)⁻¹ *
      (1 - Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) * Complex.exp (2 * Complex.I * (Ξ y : ℂ))) :=
  rfl

@[simp, grind =]
theorem lgKernel_apply (Ξ : ℝ → ℝ) (x y : ℝ) :
    lgKernel Ξ x y = (2 * Complex.I)⁻¹ *
      (1 - Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) * Complex.exp (2 * Complex.I * (Ξ y : ℂ))) :=
  rfl

private lemma norm_cexp_two_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (2 * Complex.I * (θ : ℂ))‖ = 1 := by
  have h : 2 * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_two_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (-2 * Complex.I * (θ : ℂ))‖ = 1 := by
  have h : -2 * Complex.I * (θ : ℂ) = ((-2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Pointwise unit norm bound $\|K_{\mathrm{LG}}(x, y)\| \le 1$ for every real phase $\Xi$ and
$x, y \in \mathbb{R}$. -/
theorem norm_lgKernel_le (Ξ : ℝ → ℝ) (x y : ℝ) : ‖lgKernel Ξ x y‖ ≤ 1 := by
  rw [lgKernel_apply, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have h_sub : ‖(1 : ℂ) -
      Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) * Complex.exp (2 * Complex.I * (Ξ y : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq
      (by rw [norm_one, norm_mul, norm_cexp_neg_two_I_mul_ofReal, norm_cexp_two_I_mul_ofReal]; ring)
  linarith

private lemma continuousOn_uncurry_lgKernel {Ξ : ℝ → ℝ} {x₀ : ℝ}
    (hΞ_cont : ContinuousOn Ξ (Set.Ici x₀)) :
    ContinuousOn (Function.uncurry (lgKernel Ξ)) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2} := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (Ξ p.1 : ℂ)) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2} :=
    Complex.continuous_ofReal.comp_continuousOn (hΞ_cont.comp continuousOn_fst fun _ hp ↦ hp.1)
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (Ξ p.2 : ℂ)) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2} :=
    Complex.continuous_ofReal.comp_continuousOn
      (hΞ_cont.comp continuousOn_snd fun _ hp ↦ hp.1.trans hp.2)
  exact continuousOn_const.mul (continuousOn_const.sub
    ((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul h1)).mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul h2))))

/-- The Liouville–Green Neumann-series solution $\psi(x)$ of
$\psi(x) = 1 + \int_x^\infty K_{\mathrm{LG}}(x, y)\,\rho(y)\,\psi(y)\,dy$. -/
def lgVolterraSol (Ξ : ℝ → ℝ) (ρ : ℝ → ℂ) (x : ℝ) : ℂ :=
  tailVolterraSol (lgKernel Ξ) ρ (fun _ ↦ 1) x

theorem lgVolterraSol_def (Ξ : ℝ → ℝ) (ρ : ℝ → ℂ) :
    lgVolterraSol Ξ ρ = fun x ↦ tailVolterraSol (lgKernel Ξ) ρ (fun _ ↦ 1) x := rfl

@[simp, grind =]
theorem lgVolterraSol_apply (Ξ : ℝ → ℝ) (ρ : ℝ → ℂ) (x : ℝ) :
    lgVolterraSol Ξ ρ x = tailVolterraSol (lgKernel Ξ) ρ (fun _ ↦ 1) x := rfl

/-- Explicit first derivative $\psi'(x) = \xi(x) e^{-2i\Xi(x)} \int_x^\infty e^{2i\Xi(y)}
\rho(y)\,\psi(y)\,dy$ of the Liouville–Green solution. -/
def lgVolterraSolDeriv (Ξ ξ : ℝ → ℝ) (ρ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (ξ x : ℂ) * Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) *
    ∫ y in Set.Ioi x, Complex.exp (2 * Complex.I * (Ξ y : ℂ)) * ρ y * lgVolterraSol Ξ ρ y

theorem lgVolterraSolDeriv_def (Ξ ξ : ℝ → ℝ) (ρ : ℝ → ℂ) :
    lgVolterraSolDeriv Ξ ξ ρ = fun x ↦
      (ξ x : ℂ) * Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) *
        ∫ y in Set.Ioi x, Complex.exp (2 * Complex.I * (Ξ y : ℂ)) * ρ y * lgVolterraSol Ξ ρ y :=
  rfl

@[simp, grind =]
theorem lgVolterraSolDeriv_apply (Ξ ξ : ℝ → ℝ) (ρ : ℝ → ℂ) (x : ℝ) :
    lgVolterraSolDeriv Ξ ξ ρ x =
      (ξ x : ℂ) * Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) *
        ∫ y in Set.Ioi x, Complex.exp (2 * Complex.I * (Ξ y : ℂ)) * ρ y * lgVolterraSol Ξ ρ y :=
  rfl

/-- Explicit second derivative $\psi''(x)$ of the Liouville–Green solution. -/
def lgVolterraSolDeriv₂ (Ξ ξ ξ' : ℝ → ℝ) (ρ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(ξ x : ℂ) * ρ x * lgVolterraSol Ξ ρ x +
    ((ξ' x : ℂ) - 2 * Complex.I * (ξ x : ℂ) ^ 2) *
      Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) *
      ∫ y in Set.Ioi x, Complex.exp (2 * Complex.I * (Ξ y : ℂ)) * ρ y * lgVolterraSol Ξ ρ y

theorem lgVolterraSolDeriv₂_def (Ξ ξ ξ' : ℝ → ℝ) (ρ : ℝ → ℂ) :
    lgVolterraSolDeriv₂ Ξ ξ ξ' ρ = fun x ↦
      -(ξ x : ℂ) * ρ x * lgVolterraSol Ξ ρ x +
        ((ξ' x : ℂ) - 2 * Complex.I * (ξ x : ℂ) ^ 2) *
          Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) *
          ∫ y in Set.Ioi x, Complex.exp (2 * Complex.I * (Ξ y : ℂ)) * ρ y * lgVolterraSol Ξ ρ y :=
  rfl

@[simp, grind =]
theorem lgVolterraSolDeriv₂_apply (Ξ ξ ξ' : ℝ → ℝ) (ρ : ℝ → ℂ) (x : ℝ) :
    lgVolterraSolDeriv₂ Ξ ξ ξ' ρ x =
      -(ξ x : ℂ) * ρ x * lgVolterraSol Ξ ρ x +
        ((ξ' x : ℂ) - 2 * Complex.I * (ξ x : ℂ) ^ 2) *
          Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) *
          ∫ y in Set.Ioi x, Complex.exp (2 * Complex.I * (Ξ y : ℂ)) * ρ y * lgVolterraSol Ξ ρ y :=
  rfl

/-- `lgVolterraSol Ξ ρ` is a bounded continuous solution of the Liouville–Green tail Volterra
equation on $[x_0, \infty)$. -/
theorem isTailVolterraSolOn_lgVolterraSol {Ξ : ℝ → ℝ} {ρ : ℝ → ℂ} {x₀ : ℝ}
    (hΞ_cont : ContinuousOn Ξ (Set.Ici x₀))
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀)) :
    IsTailVolterraSolOn (lgKernel Ξ) ρ (fun _ ↦ 1) (lgVolterraSol Ξ ρ) x₀ :=
  isTailVolterraSolOn_tailVolterraSol (continuousOn_uncurry_lgKernel hΞ_cont)
    (fun x y _ _ ↦ norm_lgKernel_le Ξ x y) hρ_cont hρ_int continuousOn_const
    (C := 1) (fun _ _ ↦ norm_one.le)

/-- Uniqueness of bounded continuous solutions to the Liouville–Green tail Volterra equation on
$[x_0, \infty)$. -/
theorem eqOn_lgVolterraSol_of_isTailVolterraSolOn {Ξ : ℝ → ℝ} {ρ u : ℝ → ℂ} {x₀ : ℝ}
    (hu : IsTailVolterraSolOn (lgKernel Ξ) ρ (fun _ ↦ 1) u x₀)
    (hΞ_cont : ContinuousOn Ξ (Set.Ici x₀))
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀)) :
    Set.EqOn u (lgVolterraSol Ξ ρ) (Set.Ici x₀) :=
  hu.eqOn_Ici (isTailVolterraSolOn_lgVolterraSol hΞ_cont hρ_cont hρ_int)
    (continuousOn_uncurry_lgKernel hΞ_cont) (fun x y _ _ ↦ norm_lgKernel_le Ξ x y)
    hρ_cont hρ_int

private lemma integrableOn_rho_mul_lgVolterraSol {Ξ : ℝ → ℝ} {ρ : ℝ → ℂ} {x₀ : ℝ}
    (hΞ_cont : ContinuousOn Ξ (Set.Ici x₀))
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀)) :
    IntegrableOn (fun y ↦ ρ y * lgVolterraSol Ξ ρ y) (Set.Ici x₀) := by
  have hsol := isTailVolterraSolOn_lgVolterraSol hΞ_cont hρ_cont hρ_int
  obtain ⟨D, hD⟩ := hsol.2.1
  refine (hρ_int.norm.const_mul D).mono' ((hρ_cont.mul hsol.1).aestronglyMeasurable
    measurableSet_Ici) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ici] with y hy
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hD ⟨y, hy, rfl⟩) (norm_nonneg _)

private lemma integrableOn_cexp_mul_rho_mul_lgVolterraSol {Ξ : ℝ → ℝ} {ρ : ℝ → ℂ} {x₀ : ℝ}
    (hΞ_cont : ContinuousOn Ξ (Set.Ici x₀))
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀)) :
    IntegrableOn (fun y ↦ Complex.exp (2 * Complex.I * (Ξ y : ℂ)) * ρ y * lgVolterraSol Ξ ρ y)
      (Set.Ici x₀) := by
  have hsol := isTailVolterraSolOn_lgVolterraSol hΞ_cont hρ_cont hρ_int
  obtain ⟨D, hD⟩ := hsol.2.1
  have h_cexp_cont : ContinuousOn (fun y ↦ Complex.exp (2 * Complex.I * (Ξ y : ℂ))) (Set.Ici x₀) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΞ_cont))
  refine (hρ_int.norm.const_mul D).mono'
    (((h_cexp_cont.mul hρ_cont).mul hsol.1).aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ici] with y hy
  rw [norm_mul, norm_mul, norm_cexp_two_I_mul_ofReal, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hD ⟨y, hy, rfl⟩) (norm_nonneg _)

private lemma cexp_neg_two_I_mul_cexp_two_I (θ : ℝ) :
    Complex.exp (-2 * Complex.I * (θ : ℂ)) * Complex.exp (2 * Complex.I * (θ : ℂ)) = 1 := by
  rw [← Complex.exp_add]; convert Complex.exp_zero; ring

/-- Differentiability of `lgVolterraSol Ξ ρ` within $[x_0, \infty)$ with derivative
`lgVolterraSolDeriv Ξ ξ ρ x`. -/
theorem hasDerivWithinAt_lgVolterraSol {Ξ ξ : ℝ → ℝ} {ρ : ℝ → ℂ} {x₀ x : ℝ}
    (hΞ_deriv : ∀ t ∈ Set.Ici x₀, HasDerivWithinAt Ξ (ξ t) (Set.Ici x₀) t)
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hx : x ∈ Set.Ici x₀) :
    HasDerivWithinAt (lgVolterraSol Ξ ρ) (lgVolterraSolDeriv Ξ ξ ρ x) (Set.Ici x₀) x := by
  have hΞ_cont : ContinuousOn Ξ (Set.Ici x₀) := fun t ht ↦ (hΞ_deriv t ht).continuousWithinAt
  have hsol := isTailVolterraSolOn_lgVolterraSol hΞ_cont hρ_cont hρ_int
  let f₁ : ℝ → ℂ := fun y ↦ ρ y * lgVolterraSol Ξ ρ y
  let f₂ : ℝ → ℂ := fun y ↦ Complex.exp (2 * Complex.I * (Ξ y : ℂ)) * ρ y * lgVolterraSol Ξ ρ y
  have h_cexp_cont : ContinuousOn (fun y ↦ Complex.exp (2 * Complex.I * (Ξ y : ℂ))) (Set.Ici x₀) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΞ_cont))
  have hf₁_int := integrableOn_rho_mul_lgVolterraSol hΞ_cont hρ_cont hρ_int
  have hf₂_int := integrableOn_cexp_mul_rho_mul_lgVolterraSol hΞ_cont hρ_cont hρ_int
  have hd_I₁ : HasDerivWithinAt (fun t ↦ ∫ y in Set.Ioi t, f₁ y) (-f₁ x) (Set.Ici x₀) x :=
    hasDerivWithinAt_tailIntegral (hρ_cont.mul hsol.1) hf₁_int hx
  have hd_I₂ : HasDerivWithinAt (fun t ↦ ∫ y in Set.Ioi t, f₂ y) (-f₂ x) (Set.Ici x₀) x :=
    hasDerivWithinAt_tailIntegral ((h_cexp_cont.mul hρ_cont).mul hsol.1) hf₂_int hx
  have hd_exp := ((hΞ_deriv x hx).ofReal_comp.const_mul (-2 * Complex.I)).cexp
  let G : ℝ → ℂ := fun t ↦ (1 : ℂ) + (2 * Complex.I)⁻¹ *
    ((∫ y in Set.Ioi t, f₁ y) -
      Complex.exp (-2 * Complex.I * (Ξ t : ℂ)) * ∫ y in Set.Ioi t, f₂ y)
  have hd_G := (hasDerivWithinAt_const x (Set.Ici x₀) (1 : ℂ)).add
    ((hd_I₁.sub (hd_exp.mul hd_I₂)).const_mul (2 * Complex.I)⁻¹)
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hd_G' : HasDerivWithinAt G (lgVolterraSolDeriv Ξ ξ ρ x) (Set.Ici x₀) x := by
    refine hd_G.congr_deriv ?_
    have hprod : Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) * (-f₂ x) = -f₁ x := by
      change Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) *
          -(Complex.exp (2 * Complex.I * (Ξ x : ℂ)) * ρ x * lgVolterraSol Ξ ρ x) =
          -(ρ x * lgVolterraSol Ξ ρ x)
      rw [show Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) *
            -(Complex.exp (2 * Complex.I * (Ξ x : ℂ)) * ρ x * lgVolterraSol Ξ ρ x) =
          -(Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) * Complex.exp (2 * Complex.I * (Ξ x : ℂ))) *
            (ρ x * lgVolterraSol Ξ ρ x) by ring,
        cexp_neg_two_I_mul_cexp_two_I, neg_one_mul]
    rw [hprod]
    change 0 + (2 * Complex.I)⁻¹ * (-f₁ x -
        (Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) * (-2 * Complex.I * (ξ x : ℂ)) *
          (∫ y in Set.Ioi x, f₂ y) + -f₁ x)) =
      (ξ x : ℂ) * Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) * ∫ y in Set.Ioi x, f₂ y
    field_simp [h2I]; ring
  have h_eq : ∀ t ∈ Set.Ici x₀, lgVolterraSol Ξ ρ t = G t := fun t ht ↦ by
    rw [hsol.2.2 t ht, tailVolterraOp_apply]
    change (1 : ℂ) + (∫ y in Set.Ioi t, lgKernel Ξ t y * ρ y * lgVolterraSol Ξ ρ y) =
      (1 : ℂ) + (2 * Complex.I)⁻¹ *
        ((∫ y in Set.Ioi t, f₁ y) -
          Complex.exp (-2 * Complex.I * (Ξ t : ℂ)) * ∫ y in Set.Ioi t, f₂ y)
    congr 1
    have h_split : ∀ y ∈ Set.Ioi t, lgKernel Ξ t y * ρ y * lgVolterraSol Ξ ρ y =
        (2 * Complex.I)⁻¹ * (f₁ y - Complex.exp (-2 * Complex.I * (Ξ t : ℂ)) * f₂ y) :=
      fun y _ ↦ by
        change (2 * Complex.I)⁻¹ * (1 - Complex.exp (-2 * Complex.I * (Ξ t : ℂ)) *
            Complex.exp (2 * Complex.I * (Ξ y : ℂ))) * ρ y * lgVolterraSol Ξ ρ y =
          (2 * Complex.I)⁻¹ * (ρ y * lgVolterraSol Ξ ρ y -
            Complex.exp (-2 * Complex.I * (Ξ t : ℂ)) *
              (Complex.exp (2 * Complex.I * (Ξ y : ℂ)) * ρ y * lgVolterraSol Ξ ρ y))
        ring
    rw [setIntegral_congr_fun measurableSet_Ioi h_split, integral_const_mul,
      integral_sub (hf₁_int.mono_set (Ioi_subset_Ici ht))
        ((hf₂_int.mono_set (Ioi_subset_Ici ht)).const_mul _), integral_const_mul]
  exact hd_G'.congr h_eq (h_eq x hx)

/-- Differentiability of `lgVolterraSolDeriv Ξ ξ ρ` within $[x_0, \infty)$ with derivative
`lgVolterraSolDeriv₂ Ξ ξ ξ' ρ x`. -/
theorem hasDerivWithinAt_lgVolterraSolDeriv {Ξ ξ ξ' : ℝ → ℝ} {ρ : ℝ → ℂ} {x₀ x : ℝ}
    (hξ_deriv : ∀ t ∈ Set.Ici x₀, HasDerivWithinAt ξ (ξ' t) (Set.Ici x₀) t)
    (hΞ_deriv : ∀ t ∈ Set.Ici x₀, HasDerivWithinAt Ξ (ξ t) (Set.Ici x₀) t)
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀))
    (hx : x ∈ Set.Ici x₀) :
    HasDerivWithinAt (lgVolterraSolDeriv Ξ ξ ρ) (lgVolterraSolDeriv₂ Ξ ξ ξ' ρ x)
      (Set.Ici x₀) x := by
  have hΞ_cont : ContinuousOn Ξ (Set.Ici x₀) := fun t ht ↦ (hΞ_deriv t ht).continuousWithinAt
  have hsol := isTailVolterraSolOn_lgVolterraSol hΞ_cont hρ_cont hρ_int
  let f₂ : ℝ → ℂ := fun y ↦ Complex.exp (2 * Complex.I * (Ξ y : ℂ)) * ρ y * lgVolterraSol Ξ ρ y
  have h_cexp_cont : ContinuousOn (fun y ↦ Complex.exp (2 * Complex.I * (Ξ y : ℂ))) (Set.Ici x₀) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΞ_cont))
  have hd_I₂ : HasDerivWithinAt (fun t ↦ ∫ y in Set.Ioi t, f₂ y) (-f₂ x) (Set.Ici x₀) x :=
    hasDerivWithinAt_tailIntegral ((h_cexp_cont.mul hρ_cont).mul hsol.1)
      (integrableOn_cexp_mul_rho_mul_lgVolterraSol hΞ_cont hρ_cont hρ_int) hx
  have hd_prod := ((hξ_deriv x hx).ofReal_comp.mul
    (((hΞ_deriv x hx).ofReal_comp.const_mul (-2 * Complex.I)).cexp)).mul hd_I₂
  refine hd_prod.congr_deriv ?_
  change ((ξ' x : ℂ) * Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) +
      (ξ x : ℂ) * (Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) * (-2 * Complex.I * (ξ x : ℂ)))) *
      (∫ y in Set.Ioi x, f₂ y) +
    (ξ x : ℂ) * Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) *
      -(Complex.exp (2 * Complex.I * (Ξ x : ℂ)) * ρ x * lgVolterraSol Ξ ρ x) =
    -(ξ x : ℂ) * ρ x * lgVolterraSol Ξ ρ x +
      ((ξ' x : ℂ) - 2 * Complex.I * (ξ x : ℂ) ^ 2) * Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) *
        ∫ y in Set.Ioi x, f₂ y
  calc
    ((ξ' x : ℂ) * Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) +
        (ξ x : ℂ) * (Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) * (-2 * Complex.I * (ξ x : ℂ)))) *
        (∫ y in Set.Ioi x, f₂ y) +
      (ξ x : ℂ) * Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) *
        -(Complex.exp (2 * Complex.I * (Ξ x : ℂ)) * ρ x * lgVolterraSol Ξ ρ x)
      = -(ξ x : ℂ) * (Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) *
            Complex.exp (2 * Complex.I * (Ξ x : ℂ))) * ρ x * lgVolterraSol Ξ ρ x +
          ((ξ' x : ℂ) - 2 * Complex.I * (ξ x : ℂ) ^ 2) *
            Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) * ∫ y in Set.Ioi x, f₂ y := by ring
    _ = -(ξ x : ℂ) * ρ x * lgVolterraSol Ξ ρ x +
          ((ξ' x : ℂ) - 2 * Complex.I * (ξ x : ℂ) ^ 2) *
            Complex.exp (-2 * Complex.I * (Ξ x : ℂ)) * ∫ y in Set.Ioi x, f₂ y := by
          rw [cexp_neg_two_I_mul_cexp_two_I]; ring

/-- The Liouville–Green solution satisfies the modulated second-order differential equation
$\psi''(x) + \bigl(2i\xi(x) - \xi'(x)/\xi(x)\bigr)\psi'(x) + \rho(x)\xi(x)\psi(x) = 0$ on
$[x_0, \infty)$ whenever $\xi(x) > 0$. -/
theorem lgVolterraSol_ode {Ξ ξ ξ' : ℝ → ℝ} {ρ : ℝ → ℂ} {x₀ x : ℝ}
    (hξ_pos : ∀ t ∈ Set.Ici x₀, 0 < ξ t) (hx : x ∈ Set.Ici x₀) :
    lgVolterraSolDeriv₂ Ξ ξ ξ' ρ x +
      (2 * Complex.I * (ξ x : ℂ) - (ξ' x : ℂ) / (ξ x : ℂ)) * lgVolterraSolDeriv Ξ ξ ρ x +
      ρ x * (ξ x : ℂ) * lgVolterraSol Ξ ρ x = 0 := by
  have hξ_ne : (ξ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hξ_pos x hx).ne'
  rw [lgVolterraSolDeriv₂_apply, lgVolterraSolDeriv_apply]
  field_simp [hξ_ne]; ring

/-- Asymptotic convergence $\psi(x) \to 1$ as $x \to \infty$ for `lgVolterraSol Ξ ρ`. -/
theorem tendsto_lgVolterraSol_one {Ξ : ℝ → ℝ} {ρ : ℝ → ℂ} {x₀ : ℝ}
    (hΞ_cont : ContinuousOn Ξ (Set.Ici x₀))
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀)) :
    Tendsto (lgVolterraSol Ξ ρ) atTop (𝓝 1) := by
  have h_sub := tendsto_tailVolterraSol_sub_zero (continuousOn_uncurry_lgKernel hΞ_cont)
    (fun x y _ _ ↦ norm_lgKernel_le Ξ x y) hρ_cont hρ_int
    (g := fun _ ↦ (1 : ℂ)) continuousOn_const (C := 1) (fun _ _ ↦ norm_one.le)
  have h_add := h_sub.add_const (1 : ℂ)
  rw [zero_add] at h_add
  exact h_add.congr fun _ ↦ by rw [sub_add_cancel]; rfl

/-- Asymptotic bound $\psi'(x) = o(\xi(x))$ as $x \to \infty$ for `lgVolterraSolDeriv Ξ ξ ρ`. -/
theorem isLittleO_lgVolterraSolDeriv {Ξ ξ : ℝ → ℝ} {ρ : ℝ → ℂ} {x₀ : ℝ}
    (hΞ_cont : ContinuousOn Ξ (Set.Ici x₀))
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀)) :
    lgVolterraSolDeriv Ξ ξ ρ =o[atTop] fun x ↦ (ξ x : ℂ) := by
  have hsol := isTailVolterraSolOn_lgVolterraSol hΞ_cont hρ_cont hρ_int
  let B : ℝ := Real.exp (∫ y in Set.Ioi x₀, ‖ρ y‖)
  have h_unif : ∀ x ∈ Set.Ici x₀, ‖lgVolterraSol Ξ ρ x‖ ≤ B := fun x hx ↦ by
    have hRx := tailNormInt_antitoneOn hρ_int self_mem_Ici hx hx
    have hle := norm_tailVolterraSol_le (continuousOn_uncurry_lgKernel hΞ_cont)
      (fun u v _ _ ↦ norm_lgKernel_le Ξ u v) hρ_cont hρ_int
      (g := fun _ ↦ (1 : ℂ)) continuousOn_const (C := 1) (fun _ _ ↦ norm_one.le) hx
    rw [lgVolterraSol_apply]
    exact (hle.trans (by rw [one_mul, one_mul])).trans (Real.exp_le_exp.mpr hRx)
  let K_exp : ℝ → ℝ → ℂ := fun _ y ↦ Complex.exp (2 * Complex.I * (Ξ y : ℂ))
  have hK_exp_cont : ContinuousOn (Function.uncurry K_exp) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2} :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (hΞ_cont.comp continuousOn_snd fun _ hp ↦ hp.1.trans hp.2)))
  let c : ℝ → ℝ := fun x ↦ (1 * B) * ∫ y in Set.Ioi x, ‖ρ y‖
  have hc_zero : Tendsto c atTop (𝓝 0) := by
    simpa [c] using (tendsto_integral_Ioi_zero (f := fun y ↦ ‖ρ y‖) tendsto_id).const_mul (1 * B)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Ici_mem_atTop x₀, hc_zero.eventually (gt_mem_nhds hε)] with x hx hcx
  rw [lgVolterraSolDeriv_apply, norm_mul, norm_mul, norm_cexp_neg_two_I_mul_ofReal, mul_one]
  have h_int_le := norm_tailVolterraOp_le_const hK_exp_cont
    (fun _ v _ _ ↦ (norm_cexp_two_I_mul_ofReal (Ξ v)).le) hρ_cont hρ_int hsol.1 h_unif hx
  exact ((mul_le_mul_of_nonneg_left h_int_le (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hcx.le (norm_nonneg _))).trans_eq (mul_comm _ _)

/-- Quotient form $\psi'(x) / \xi(x) \to 0$ as $x \to \infty$ of the Liouville–Green derivative
asymptotics. -/
theorem tendsto_lgVolterraSolDeriv_div_xi {Ξ ξ : ℝ → ℝ} {ρ : ℝ → ℂ} {x₀ : ℝ}
    (hΞ_cont : ContinuousOn Ξ (Set.Ici x₀))
    (hρ_cont : ContinuousOn ρ (Set.Ici x₀)) (hρ_int : IntegrableOn ρ (Set.Ici x₀)) :
    Tendsto (fun x ↦ lgVolterraSolDeriv Ξ ξ ρ x / (ξ x : ℂ)) atTop (𝓝 0) :=
  (isLittleO_lgVolterraSolDeriv hΞ_cont hρ_cont hρ_int).tendsto_div_nhds_zero

/-! ### 4. Entire Affine Parameter Dependence -/

private def affineVolterraCoeff (K : ℝ → ℝ → ℂ) (ρ₀ ρ₁ : ℝ → ℂ) :
    ℕ → ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, 0, g => g
  | 0, _ + 1, _ => 0
  | n + 1, 0, g => tailVolterraOp K ρ₀ (affineVolterraCoeff K ρ₀ ρ₁ n 0 g)
  | n + 1, k + 1, g =>
      fun x ↦ tailVolterraOp K ρ₀ (affineVolterraCoeff K ρ₀ ρ₁ n (k + 1) g) x +
        tailVolterraOp K ρ₁ (affineVolterraCoeff K ρ₀ ρ₁ n k g) x

private lemma affineVolterraCoeff_eq_zero_of_gt {K : ℝ → ℝ → ℂ} {ρ₀ ρ₁ : ℝ → ℂ} (g : ℝ → ℂ) :
    ∀ n k, n < k → affineVolterraCoeff K ρ₀ ρ₁ n k g = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have hk : n < k := Nat.lt_of_succ_lt_succ h
    ext x
    simp [affineVolterraCoeff, affineVolterraCoeff_eq_zero_of_gt g n k hk,
      affineVolterraCoeff_eq_zero_of_gt g n (k + 1) (Nat.lt_succ_of_lt hk), tailVolterraOp_apply]

private lemma continuousOn_and_norm_affineVolterraCoeff_le {K : ℝ → ℝ → ℂ} {ρ₀ ρ₁ g : ℝ → ℂ}
    {x₀ M C : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ x y, x₀ ≤ x → x ≤ y → ‖K x y‖ ≤ M)
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Ici x₀)) (hρ₀_int : IntegrableOn ρ₀ (Set.Ici x₀))
    (hρ₁_cont : ContinuousOn ρ₁ (Set.Ici x₀)) (hρ₁_int : IntegrableOn ρ₁ (Set.Ici x₀))
    (hg_cont : ContinuousOn g (Set.Ici x₀)) (hg_bdd : ∀ x ∈ Set.Ici x₀, ‖g x‖ ≤ C) :
    ∀ n k : ℕ, ContinuousOn (affineVolterraCoeff K ρ₀ ρ₁ n k g) (Set.Ici x₀) ∧
      ∃ B : ℝ, ∀ x ∈ Set.Ici x₀, ‖affineVolterraCoeff K ρ₀ ρ₁ n k g x‖ ≤ B
  | 0, 0 => ⟨hg_cont, C, hg_bdd⟩
  | 0, _ + 1 => ⟨continuousOn_const, 0, fun _ _ ↦ by simp [affineVolterraCoeff]⟩
  | n + 1, 0 => by
    obtain ⟨hc, B, hB⟩ := continuousOn_and_norm_affineVolterraCoeff_le
      hK_cont hK_bdd hρ₀_cont hρ₀_int hρ₁_cont hρ₁_int hg_cont hg_bdd n 0
    have hM : 0 ≤ M := (norm_nonneg _).trans (hK_bdd x₀ x₀ le_rfl le_rfl)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀ self_mem_Ici)
    refine ⟨continuousOn_tailVolterraOp hK_cont hK_bdd hρ₀_cont hρ₀_int hc hB,
      (M * B) * ∫ y in Set.Ioi x₀, ‖ρ₀ y‖, fun x hx ↦
      (norm_tailVolterraOp_le_const hK_cont hK_bdd hρ₀_cont hρ₀_int hc hB hx).trans
        (mul_le_mul_of_nonneg_left (tailNormInt_antitoneOn hρ₀_int self_mem_Ici hx hx)
          (mul_nonneg hM hB0))⟩
  | n + 1, k + 1 => by
    obtain ⟨hc₁, B₁, hB₁⟩ := continuousOn_and_norm_affineVolterraCoeff_le
      hK_cont hK_bdd hρ₀_cont hρ₀_int hρ₁_cont hρ₁_int hg_cont hg_bdd n (k + 1)
    obtain ⟨hc₀, B₀, hB₀⟩ := continuousOn_and_norm_affineVolterraCoeff_le
      hK_cont hK_bdd hρ₀_cont hρ₀_int hρ₁_cont hρ₁_int hg_cont hg_bdd n k
    have hM : 0 ≤ M := (norm_nonneg _).trans (hK_bdd x₀ x₀ le_rfl le_rfl)
    have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ x₀ self_mem_Ici)
    have hB₀0 : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ x₀ self_mem_Ici)
    refine ⟨(continuousOn_tailVolterraOp hK_cont hK_bdd hρ₀_cont hρ₀_int hc₁ hB₁).add
        (continuousOn_tailVolterraOp hK_cont hK_bdd hρ₁_cont hρ₁_int hc₀ hB₀),
      (M * B₁) * (∫ y in Set.Ioi x₀, ‖ρ₀ y‖) + (M * B₀) * (∫ y in Set.Ioi x₀, ‖ρ₁ y‖),
      fun x hx ↦ (norm_add_le _ _).trans (add_le_add
        ((norm_tailVolterraOp_le_const hK_cont hK_bdd hρ₀_cont hρ₀_int hc₁ hB₁ hx).trans
          (mul_le_mul_of_nonneg_left (tailNormInt_antitoneOn hρ₀_int self_mem_Ici hx hx)
            (mul_nonneg hM hB₁0)))
        ((norm_tailVolterraOp_le_const hK_cont hK_bdd hρ₁_cont hρ₁_int hc₀ hB₀ hx).trans
          (mul_le_mul_of_nonneg_left (tailNormInt_antitoneOn hρ₁_int self_mem_Ici hx hx)
            (mul_nonneg hM hB₀0))))⟩

private lemma tailVolterraOp_affine_sum {K K₁ : ℝ → ℝ → ℂ} {ρ₀ ρ₁ g : ℝ → ℂ}
    {x₀ M M₁ C x : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ u v, x₀ ≤ u → u ≤ v → ‖K u v‖ ≤ M)
    (hK₁_cont : ContinuousOn (Function.uncurry K₁) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK₁_bdd : ∀ u v, x₀ ≤ u → u ≤ v → ‖K₁ u v‖ ≤ M₁)
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Ici x₀)) (hρ₀_int : IntegrableOn ρ₀ (Set.Ici x₀))
    (hρ₁_cont : ContinuousOn ρ₁ (Set.Ici x₀)) (hρ₁_int : IntegrableOn ρ₁ (Set.Ici x₀))
    (hg_cont : ContinuousOn g (Set.Ici x₀)) (hg_bdd : ∀ u ∈ Set.Ici x₀, ‖g u‖ ≤ C)
    (z : ℂ) (n : ℕ) {u : ℝ → ℂ}
    (hu_eq : ∀ y ∈ Set.Ici x₀,
      u y = ∑ k ∈ Finset.range (n + 1), z ^ k * affineVolterraCoeff K ρ₀ ρ₁ n k g y)
    (hx : x ∈ Set.Ici x₀) :
    (∫ y in Set.Ioi x, K₁ x y * (ρ₀ y + z * ρ₁ y) * u y) =
      ∑ k ∈ Finset.range (n + 1),
        (z ^ k * tailVolterraOp K₁ ρ₀ (affineVolterraCoeff K ρ₀ ρ₁ n k g) x +
          z ^ (k + 1) * tailVolterraOp K₁ ρ₁ (affineVolterraCoeff K ρ₀ ρ₁ n k g) x) := by
  have h_congr :
      (∫ y in Set.Ioi x, K₁ x y * (ρ₀ y + z * ρ₁ y) * u y) =
      ∫ y in Set.Ioi x, ∑ k ∈ Finset.range (n + 1),
        (z ^ k * (K₁ x y * ρ₀ y * affineVolterraCoeff K ρ₀ ρ₁ n k g y) +
          z ^ (k + 1) * (K₁ x y * ρ₁ y * affineVolterraCoeff K ρ₀ ρ₁ n k g y)) :=
    setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
      rw [hu_eq y (hx.out.trans hy.out.le), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h_int_k : ∀ k ∈ Finset.range (n + 1),
      IntegrableOn (fun y ↦
        z ^ k * (K₁ x y * ρ₀ y * affineVolterraCoeff K ρ₀ ρ₁ n k g y) +
        z ^ (k + 1) * (K₁ x y * ρ₁ y * affineVolterraCoeff K ρ₀ ρ₁ n k g y)) (Set.Ioi x) := by
    intro k _
    obtain ⟨hc, B, hB⟩ := continuousOn_and_norm_affineVolterraCoeff_le
      hK_cont hK_bdd hρ₀_cont hρ₀_int hρ₁_cont hρ₁_int hg_cont hg_bdd n k
    exact ((integrableOn_kernel_mul hK₁_cont hK₁_bdd hρ₀_cont hρ₀_int hc hB hx).const_mul _).add
      ((integrableOn_kernel_mul hK₁_cont hK₁_bdd hρ₁_cont hρ₁_int hc hB hx).const_mul _)
  rw [h_congr, integral_finsetSum _ h_int_k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hc, B, hB⟩ := continuousOn_and_norm_affineVolterraCoeff_le
    hK_cont hK_bdd hρ₀_cont hρ₀_int hρ₁_cont hρ₁_int hg_cont hg_bdd n k
  have hi₀ := integrableOn_kernel_mul hK₁_cont hK₁_bdd hρ₀_cont hρ₀_int hc hB hx
  have hi₁ := integrableOn_kernel_mul hK₁_cont hK₁_bdd hρ₁_cont hρ₁_int hc hB hx
  rw [integral_add (hi₀.const_mul _) (hi₁.const_mul _), integral_const_mul, integral_const_mul,
    tailVolterraOp_apply, tailVolterraOp_apply]

private lemma tailVolterraIter_affine_eq_sum {K : ℝ → ℝ → ℂ} {ρ₀ ρ₁ g : ℝ → ℂ}
    {x₀ M C : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ x y, x₀ ≤ x → x ≤ y → ‖K x y‖ ≤ M)
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Ici x₀)) (hρ₀_int : IntegrableOn ρ₀ (Set.Ici x₀))
    (hρ₁_cont : ContinuousOn ρ₁ (Set.Ici x₀)) (hρ₁_int : IntegrableOn ρ₁ (Set.Ici x₀))
    (hg_cont : ContinuousOn g (Set.Ici x₀)) (hg_bdd : ∀ x ∈ Set.Ici x₀, ‖g x‖ ≤ C) (z : ℂ) :
    ∀ n : ℕ, ∀ x ∈ Set.Ici x₀,
      tailVolterraIter K (fun y ↦ ρ₀ y + z * ρ₁ y) n g x =
        ∑ k ∈ Finset.range (n + 1), z ^ k * affineVolterraCoeff K ρ₀ ρ₁ n k g x
  | 0, _, _ => by simp [affineVolterraCoeff]
  | n + 1, x, hx => by
    have ih := tailVolterraIter_affine_eq_sum
      hK_cont hK_bdd hρ₀_cont hρ₀_int hρ₁_cont hρ₁_int hg_cont hg_bdd z n
    rw [tailVolterraIter_succ_apply, tailVolterraOp_affine_sum hK_cont hK_bdd hK_cont hK_bdd
      hρ₀_cont hρ₀_int hρ₁_cont hρ₁_int hg_cont hg_bdd z n ih hx, Finset.sum_add_distrib]
    have h_zero_top : tailVolterraOp K ρ₀ (affineVolterraCoeff K ρ₀ ρ₁ n (n + 1) g) x = 0 := by
      rw [affineVolterraCoeff_eq_zero_of_gt g n (n + 1) (Nat.lt_succ_self n)]
      simp [tailVolterraOp_apply]
    have h1 : (∑ k ∈ Finset.range (n + 1),
          z ^ k * tailVolterraOp K ρ₀ (affineVolterraCoeff K ρ₀ ρ₁ n k g) x) =
        (∑ k ∈ Finset.range (n + 1),
          z ^ (k + 1) * tailVolterraOp K ρ₀ (affineVolterraCoeff K ρ₀ ρ₁ n (k + 1) g) x) +
        z ^ 0 * tailVolterraOp K ρ₀ (affineVolterraCoeff K ρ₀ ρ₁ n 0 g) x := by
      have hs := Finset.sum_range_succ'
        (fun k ↦ z ^ k * tailVolterraOp K ρ₀ (affineVolterraCoeff K ρ₀ ρ₁ n k g) x) (n + 1)
      rw [Finset.sum_range_succ _ (n + 1), h_zero_top, mul_zero, add_zero] at hs
      exact hs
    rw [h1, show ((∑ k ∈ Finset.range (n + 1),
          z ^ (k + 1) * tailVolterraOp K ρ₀ (affineVolterraCoeff K ρ₀ ρ₁ n (k + 1) g) x) +
        z ^ 0 * tailVolterraOp K ρ₀ (affineVolterraCoeff K ρ₀ ρ₁ n 0 g) x) +
        (∑ k ∈ Finset.range (n + 1),
          z ^ (k + 1) * tailVolterraOp K ρ₁ (affineVolterraCoeff K ρ₀ ρ₁ n k g) x) =
        ((∑ k ∈ Finset.range (n + 1),
          z ^ (k + 1) * tailVolterraOp K ρ₀ (affineVolterraCoeff K ρ₀ ρ₁ n (k + 1) g) x) +
        (∑ k ∈ Finset.range (n + 1),
          z ^ (k + 1) * tailVolterraOp K ρ₁ (affineVolterraCoeff K ρ₀ ρ₁ n k g) x)) +
        z ^ 0 * tailVolterraOp K ρ₀ (affineVolterraCoeff K ρ₀ ρ₁ n 0 g) x by ring,
      ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (n + 1)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [affineVolterraCoeff]; ring

private lemma tailNormInt_affine_le {ρ₀ ρ₁ : ℝ → ℂ} {x₀ x r : ℝ} {z : ℂ}
    (hρ₀_int : IntegrableOn ρ₀ (Set.Ici x₀)) (hρ₁_int : IntegrableOn ρ₁ (Set.Ici x₀))
    (hx : x ∈ Set.Ici x₀) (hz : ‖z‖ ≤ r) :
    (∫ y in Set.Ioi x, ‖ρ₀ y + z * ρ₁ y‖) ≤
      (∫ y in Set.Ioi x, ‖ρ₀ y‖) + r * (∫ y in Set.Ioi x, ‖ρ₁ y‖) := by
  have hi₀ : IntegrableOn (fun y ↦ ‖ρ₀ y‖) (Set.Ioi x) :=
    (hρ₀_int.mono_set (Ioi_subset_Ici hx)).norm
  have hi₁ : IntegrableOn (fun y ↦ ‖ρ₁ y‖) (Set.Ioi x) :=
    (hρ₁_int.mono_set (Ioi_subset_Ici hx)).norm
  have hρz_int : IntegrableOn (fun y ↦ ρ₀ y + z * ρ₁ y) (Set.Ioi x) :=
    (hρ₀_int.add (hρ₁_int.const_mul z)).mono_set (Ioi_subset_Ici hx)
  refine (setIntegral_mono_on hρz_int.norm (hi₀.add (hi₁.const_mul r)) measurableSet_Ioi
    fun y _ ↦ ?_).trans_eq (by rw [integral_add' hi₀ (hi₁.const_mul r), integral_const_mul])
  exact (norm_add_le _ _).trans (by
    rw [norm_mul]; exact add_le_add_right (mul_le_mul_of_nonneg_right hz (norm_nonneg _)) _)

/-- Entire holomorphic dependence of `tailVolterraSol` on an affine coupling parameter
$\rho_z(y) = \rho_0(y) + z \rho_1(y)$. -/
theorem differentiable_tailVolterraSol_affine {K : ℝ → ℝ → ℂ} {ρ₀ ρ₁ g : ℝ → ℂ}
    {x₀ M C x : ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2})
    (hK_bdd : ∀ x y, x₀ ≤ x → x ≤ y → ‖K x y‖ ≤ M)
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Ici x₀)) (hρ₀_int : IntegrableOn ρ₀ (Set.Ici x₀))
    (hρ₁_cont : ContinuousOn ρ₁ (Set.Ici x₀)) (hρ₁_int : IntegrableOn ρ₁ (Set.Ici x₀))
    (hg_cont : ContinuousOn g (Set.Ici x₀)) (hg_bdd : ∀ x ∈ Set.Ici x₀, ‖g x‖ ≤ C)
    (hx : x ∈ Set.Ici x₀) :
    Differentiable ℂ (fun z ↦ tailVolterraSol K (fun y ↦ ρ₀ y + z * ρ₁ y) g x) := by
  intro z₀
  let r : ℝ := ‖z₀‖ + 1
  have hM : 0 ≤ M := (norm_nonneg _).trans (hK_bdd x₀ x₀ le_rfl le_rfl)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg_bdd x₀ self_mem_Ici)
  let R_r : ℝ := (∫ y in Set.Ioi x, ‖ρ₀ y‖) + r * (∫ y in Set.Ioi x, ‖ρ₁ y‖)
  have hdiff_iter : ∀ n : ℕ, DifferentiableOn ℂ
      (fun z ↦ tailVolterraIter K (fun y ↦ ρ₀ y + z * ρ₁ y) n g x) (Metric.ball 0 r) := fun n ↦
    (DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_id.pow k).mul_const _).congr fun z _ ↦
      tailVolterraIter_affine_eq_sum hK_cont hK_bdd hρ₀_cont hρ₀_int hρ₁_cont hρ₁_int
        hg_cont hg_bdd z n x hx
  have hbound_iter : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) r →
      ‖tailVolterraIter K (fun y ↦ ρ₀ y + z * ρ₁ y) n g x‖ ≤
        C * ((M * R_r) ^ n / (n ! : ℝ)) := fun n z hz ↦ by
    let ρz : ℝ → ℂ := fun y ↦ ρ₀ y + z * ρ₁ y
    have hρz_cont : ContinuousOn ρz (Set.Ici x₀) :=
      hρ₀_cont.add (continuousOn_const.mul hρ₁_cont)
    have hρz_int : IntegrableOn ρz (Set.Ici x₀) := hρ₀_int.add (hρ₁_int.const_mul z)
    have hRz_le : (∫ y in Set.Ioi x, ‖ρz y‖) ≤ R_r :=
      tailNormInt_affine_le hρ₀_int hρ₁_int hx (mem_ball_zero_iff.mp hz).le
    have hRz0 : 0 ≤ ∫ y in Set.Ioi x, ‖ρz y‖ := tailNormInt_nonneg ρz x
    rw [← mul_div_assoc]
    exact (norm_tailVolterraIter_le hK_cont hK_bdd hρz_cont hρz_int hg_cont hg_bdd n hx).trans
      (by gcongr)
  exact (Complex.differentiableOn_tsum_of_summable_norm
    ((Real.summable_pow_div_factorial (M * R_r)).mul_left C)
    hdiff_iter Metric.isOpen_ball hbound_iter).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))

/-- Entire holomorphic dependence of `lgVolterraSol Ξ (ρ₀ + z ρ₁) x` in $z \in \mathbb{C}$. -/
theorem differentiable_lgVolterraSol_affine {Ξ : ℝ → ℝ} {ρ₀ ρ₁ : ℝ → ℂ} {x₀ x : ℝ}
    (hΞ_cont : ContinuousOn Ξ (Set.Ici x₀))
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Ici x₀)) (hρ₀_int : IntegrableOn ρ₀ (Set.Ici x₀))
    (hρ₁_cont : ContinuousOn ρ₁ (Set.Ici x₀)) (hρ₁_int : IntegrableOn ρ₁ (Set.Ici x₀))
    (hx : x ∈ Set.Ici x₀) :
    Differentiable ℂ (fun z ↦ lgVolterraSol Ξ (fun y ↦ ρ₀ y + z * ρ₁ y) x) :=
  differentiable_tailVolterraSol_affine (continuousOn_uncurry_lgKernel hΞ_cont)
    (fun u v _ _ ↦ norm_lgKernel_le Ξ u v) hρ₀_cont hρ₀_int hρ₁_cont hρ₁_int
    continuousOn_const (C := 1) (fun _ _ ↦ norm_one.le) hx

/-- Entire holomorphic dependence of `lgVolterraSolDeriv Ξ ξ (ρ₀ + z ρ₁) x` in
$z \in \mathbb{C}$. -/
theorem differentiable_lgVolterraSolDeriv_affine {Ξ ξ : ℝ → ℝ} {ρ₀ ρ₁ : ℝ → ℂ} {x₀ x : ℝ}
    (hΞ_cont : ContinuousOn Ξ (Set.Ici x₀))
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Ici x₀)) (hρ₀_int : IntegrableOn ρ₀ (Set.Ici x₀))
    (hρ₁_cont : ContinuousOn ρ₁ (Set.Ici x₀)) (hρ₁_int : IntegrableOn ρ₁ (Set.Ici x₀))
    (hx : x ∈ Set.Ici x₀) :
    Differentiable ℂ (fun z ↦ lgVolterraSolDeriv Ξ ξ (fun y ↦ ρ₀ y + z * ρ₁ y) x) := by
  let K_exp : ℝ → ℝ → ℂ := fun _ y ↦ Complex.exp (2 * Complex.I * (Ξ y : ℂ))
  have hK_exp_cont : ContinuousOn (Function.uncurry K_exp) {p : ℝ × ℝ | x₀ ≤ p.1 ∧ p.1 ≤ p.2} :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (hΞ_cont.comp continuousOn_snd fun _ hp ↦ hp.1.trans hp.2)))
  have hK_exp_bdd : ∀ u v, x₀ ≤ u → u ≤ v → ‖K_exp u v‖ ≤ 1 :=
    fun _ v _ _ ↦ (norm_cexp_two_I_mul_ofReal (Ξ v)).le
  have hK_lg_cont := continuousOn_uncurry_lgKernel hΞ_cont
  have hK_lg_bdd : ∀ u v, x₀ ≤ u → u ≤ v → ‖lgKernel Ξ u v‖ ≤ 1 :=
    fun u v _ _ ↦ norm_lgKernel_le Ξ u v
  let g₁ : ℝ → ℂ := fun _ ↦ 1
  have hg₁_bdd : ∀ u ∈ Set.Ici x₀, ‖g₁ u‖ ≤ 1 := fun _ _ ↦ norm_one.le
  let term : ℕ → ℂ → ℂ := fun n z ↦
    ∫ y in Set.Ioi x, K_exp x y * (ρ₀ y + z * ρ₁ y) *
      tailVolterraIter (lgKernel Ξ) (fun t ↦ ρ₀ t + z * ρ₁ t) n g₁ y
  suffices h_diff_tsum : Differentiable ℂ (fun z ↦ ∑' n, term n z) by
    have h_eq : (fun z ↦ lgVolterraSolDeriv Ξ ξ (fun y ↦ ρ₀ y + z * ρ₁ y) x) =
        fun z ↦ ((ξ x : ℂ) * Complex.exp (-2 * Complex.I * (Ξ x : ℂ))) * ∑' n, term n z := by
      ext z; rw [lgVolterraSolDeriv_apply]; congr 1
      exact integral_kernel_mul_tailVolterraSol hK_lg_cont hK_lg_bdd hK_exp_cont hK_exp_bdd
        (hρ₀_cont.add (continuousOn_const.mul hρ₁_cont)) (hρ₀_int.add (hρ₁_int.const_mul z))
        continuousOn_const hg₁_bdd hx
    rw [h_eq]; exact h_diff_tsum.const_mul _
  intro z₀
  let r : ℝ := ‖z₀‖ + 1
  let R_r : ℝ := (∫ y in Set.Ioi x, ‖ρ₀ y‖) + r * (∫ y in Set.Ioi x, ‖ρ₁ y‖)
  have hsum : Summable (fun n : ℕ ↦ R_r ^ (n + 1) / ((n + 1)! : ℝ)) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial R_r)
  have hdiff_term : ∀ n : ℕ, DifferentiableOn ℂ (term n) (Metric.ball 0 r) := fun n ↦
    (DifferentiableOn.fun_sum fun k _ ↦
      ((differentiableOn_id.pow k).mul_const _).add
        ((differentiableOn_id.pow (k + 1)).mul_const _)).congr fun z _ ↦
      tailVolterraOp_affine_sum hK_lg_cont hK_lg_bdd hK_exp_cont hK_exp_bdd
        hρ₀_cont hρ₀_int hρ₁_cont hρ₁_int continuousOn_const hg₁_bdd z n
        (tailVolterraIter_affine_eq_sum hK_lg_cont hK_lg_bdd hρ₀_cont hρ₀_int hρ₁_cont hρ₁_int
          continuousOn_const hg₁_bdd z n) hx
  have hbound_term : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) r →
      ‖term n z‖ ≤ R_r ^ (n + 1) / ((n + 1)! : ℝ) := fun n z hz ↦ by
    let ρz : ℝ → ℂ := fun t ↦ ρ₀ t + z * ρ₁ t
    have hρz_cont : ContinuousOn ρz (Set.Ici x₀) := hρ₀_cont.add (continuousOn_const.mul hρ₁_cont)
    have hρz_int : IntegrableOn ρz (Set.Ici x₀) := hρ₀_int.add (hρ₁_int.const_mul z)
    let Rz : ℝ → ℝ := fun y ↦ ∫ t in Set.Ioi y, ‖ρz t‖
    have hRz_x_le : Rz x ≤ R_r :=
      tailNormInt_affine_le hρ₀_int hρ₁_int hx (mem_ball_zero_iff.mp hz).le
    have hRz_x0 : 0 ≤ Rz x := tailNormInt_nonneg ρz x
    obtain ⟨h_iter_cont, h_iter_bdd⟩ := continuousOn_and_norm_tailVolterraIter_le
      (g := g₁) hK_lg_cont hK_lg_bdd hρz_cont hρz_int continuousOn_const hg₁_bdd n
    have h_iter_bdd' : ∀ y ∈ Set.Ici x₀,
        ‖tailVolterraIter (lgKernel Ξ) ρz n g₁ y‖ ≤ Rz y ^ n / (n ! : ℝ) := fun y hy ↦ by
      have hb := h_iter_bdd y hy; rw [one_mul, one_mul] at hb; exact hb
    have h_unif_n : ∀ y ∈ Set.Ici x₀,
        ‖tailVolterraIter (lgKernel Ξ) ρz n g₁ y‖ ≤ Rz x₀ ^ n / (n ! : ℝ) := fun y hy ↦ by
      have hRy : Rz y ≤ Rz x₀ := tailNormInt_antitoneOn hρz_int self_mem_Ici hy hy
      have hRy0 : 0 ≤ Rz y := tailNormInt_nonneg ρz y
      exact (h_iter_bdd' y hy).trans (by gcongr)
    have h_int_term := integrableOn_kernel_mul hK_exp_cont hK_exp_bdd hρz_cont hρz_int
      h_iter_cont h_unif_n hx
    dsimp [term]
    exact ((norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on h_int_term.norm
        (integrableOn_norm_mul_pow_tailNormInt hρz_cont hρz_int hx n)
        measurableSet_Ioi fun y hy ↦ by
          dsimp [K_exp]; rw [norm_mul, norm_mul, norm_cexp_two_I_mul_ofReal, one_mul, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (h_iter_bdd' y (hx.out.trans hy.out.le))
            (norm_nonneg _)).trans_eq
        (setIntegral_Ioi_norm_mul_pow_tailNormInt hρz_cont hρz_int hx n))).trans (by gcongr)
  exact (Complex.differentiableOn_tsum_of_summable_norm hsum hdiff_term Metric.isOpen_ball
    hbound_term).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))

/-! ### 5. Nontrivial Concrete Witness on $[0, \infty)$ -/

private lemma continuousOn_cexp_neg : ContinuousOn (fun y : ℝ ↦ (Real.exp (-y) : ℂ)) (Set.Ici 0) :=
  Complex.continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp continuous_neg).continuousOn

private lemma integrableOn_cexp_neg_Ici_zero :
    IntegrableOn (fun y : ℝ ↦ (Real.exp (-y) : ℂ)) (Set.Ici 0) :=
  Complex.ofRealCLM.integrable_comp
    ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr (integrableOn_exp_neg_Ioi 0))

/-- Concrete witness: `lgVolterraSol id (fun y ↦ (Real.exp (-y) : ℂ))` solves the Liouville–Green
tail Volterra equation on $[0, \infty)$. -/
theorem isTailVolterraSolOn_lgVolterraSol_exp_neg :
    IsTailVolterraSolOn (lgKernel id) (fun y ↦ (Real.exp (-y) : ℂ)) (fun _ ↦ 1)
      (lgVolterraSol id (fun y ↦ (Real.exp (-y) : ℂ))) 0 :=
  isTailVolterraSolOn_lgVolterraSol continuousOn_id
    continuousOn_cexp_neg integrableOn_cexp_neg_Ici_zero

/-- Concrete witness: `lgVolterraSol id (fun y ↦ (Real.exp (-y) : ℂ))` converges to $1$ as
$x \to \infty$. -/
theorem tendsto_lgVolterraSol_exp_neg_one :
    Tendsto (lgVolterraSol id (fun y ↦ (Real.exp (-y) : ℂ))) atTop (𝓝 1) :=
  tendsto_lgVolterraSol_one continuousOn_id
    continuousOn_cexp_neg integrableOn_cexp_neg_Ici_zero

/-- Concrete witness: on $[0, \infty)$ with $\Xi(x) = x$, $\xi \equiv 1$, $\xi' \equiv 0$, and
$\rho(y) = e^{-y}$, the solution satisfies $\psi''(x) + 2i\psi'(x) + e^{-x}\psi(x) = 0$. -/
theorem lgVolterraSol_exp_neg_ode {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    lgVolterraSolDeriv₂ id (fun _ ↦ 1) (fun _ ↦ 0) (fun y ↦ (Real.exp (-y) : ℂ)) x +
      2 * Complex.I *
        lgVolterraSolDeriv id (fun _ ↦ 1) (fun y ↦ (Real.exp (-y) : ℂ)) x +
      (Real.exp (-x) : ℂ) * lgVolterraSol id (fun y ↦ (Real.exp (-y) : ℂ)) x = 0 := by
  simpa using lgVolterraSol_ode (Ξ := id) (ξ := fun _ ↦ 1) (ξ' := fun _ ↦ 0)
    (ρ := fun y ↦ (Real.exp (-y) : ℂ)) (x₀ := 0) (fun _ _ ↦ zero_lt_one) hx

/-- Concrete non-vacuity witness: `lgVolterraSol id (fun y ↦ (Real.exp (-y) : ℂ))` is not
identically $1$ on $[0, \infty)$. -/
theorem exists_lgVolterraSol_exp_neg_ne_one :
    ∃ x ∈ Set.Ici (0 : ℝ),
      lgVolterraSol id (fun y ↦ (Real.exp (-y) : ℂ)) x ≠ 1 := by
  by_contra! h_all_one
  have hd_all_zero : ∀ x ∈ Set.Ici (0 : ℝ),
      lgVolterraSolDeriv id (fun _ ↦ 1) (fun y ↦ (Real.exp (-y) : ℂ)) x = 0 := fun x hx ↦
    ((hasDerivWithinAt_lgVolterraSol (fun t _ ↦ hasDerivWithinAt_id t (Set.Ici 0))
      continuousOn_cexp_neg integrableOn_cexp_neg_Ici_zero hx).derivWithin
      (uniqueDiffOn_Ici 0 x hx)).symm.trans
      (((hasDerivWithinAt_const x (Set.Ici 0) (1 : ℂ)).congr
        (fun t ht ↦ h_all_one t ht) (h_all_one x hx)).derivWithin (uniqueDiffOn_Ici 0 x hx))
  have hd2_eq_zero :
      lgVolterraSolDeriv₂ id (fun _ ↦ 1) (fun _ ↦ 0) (fun y ↦ (Real.exp (-y) : ℂ)) 0 = 0 :=
    ((hasDerivWithinAt_lgVolterraSolDeriv
      (fun t _ ↦ hasDerivWithinAt_const t (Set.Ici 0) (1 : ℝ))
      (fun t _ ↦ hasDerivWithinAt_id t (Set.Ici 0))
      continuousOn_cexp_neg integrableOn_cexp_neg_Ici_zero self_mem_Ici).derivWithin
      (uniqueDiffOn_Ici 0 0 self_mem_Ici)).symm.trans
      (((hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℂ)).congr
        (fun x hx ↦ hd_all_zero x hx) (hd_all_zero 0 self_mem_Ici)).derivWithin
        (uniqueDiffOn_Ici 0 0 self_mem_Ici))
  have hode := lgVolterraSol_exp_neg_ode (x := 0) self_mem_Ici
  rw [hd2_eq_zero, hd_all_zero 0 self_mem_Ici, h_all_one 0 self_mem_Ici] at hode
  simp at hode

end SturmLiouville
