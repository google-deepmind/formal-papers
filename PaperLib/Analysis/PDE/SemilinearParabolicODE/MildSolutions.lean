module

public import PaperLib.Analysis.PDE.SemilinearParabolicODE.ClassicalSolutions
public import PaperLib.Analysis.PDE.SemilinearParabolicODE.EnergyBounds
public import PaperLib.Analysis.PDE.SemilinearParabolicODE.SpectralSemigroup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Mild Solutions, Local Existence, and Concatenation for Coupled Parabolic--ODE Systems

Variation-of-constants (mild) solution theory on $[t_0, T)$ ($T \in (t_0, \infty]$) for coupled
one-dimensional semilinear parabolic--ODE systems on $(0, l)$ ($l > 0$):
$$\partial_t x = a^2 \partial_{zz} x + f_1(t, x, y), \qquad
  \dot{y} = c^2 y + f_2(t, x, y), \qquad x(0, t) = x(l, t) = 0.$$

All declarations in this file are proved under standard Lean axioms.

## Main declarations

* `PaperLib.SemilinearParabolicODE.IsMildCoupledParabolicODESol` (with `_def`, `_iff`): mild
  solution predicate on $[t_0, T)$.
* `PaperLib.SemilinearParabolicODE.isClassical_implies_isMild`: every classical solution under
  locally Hölder--Lipschitz forcing is mild.
* `PaperLib.SemilinearParabolicODE.local_mild_existence`: local mild existence via the Banach
  fixed-point theorem.
* `PaperLib.SemilinearParabolicODE.mild_concat`: concatenation of mild solutions across a
  left-limit point.

## References

* Sergey Dashkovskiy, Vitalii Slynko, *Dwell-time stability conditions for infinite dimensional
  impulsive systems*, arXiv:2106.11224 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open SemilinearParabolicODE

namespace PaperLib.SemilinearParabolicODE

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped InnerProductSpace NNReal Real Topology

/-! ### 1. Mild Solution Definition and Scalar Duhamel Helpers -/

section MildDefs

/-- Mild (variation-of-constants) solution of the coupled parabolic--ODE system on `[t₀, T)`
(`T ∈ (t₀, ∞]`) with initial datum `(x₀, y₀) ∈ H₀¹(0, l) × ℝ`. -/
def IsMildCoupledParabolicODESol {l : ℝ} (hl : 0 < l) (a c t₀ : ℝ) (T : WithTop ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ)
    (x₀ : DirichletH10Space l) (y₀ : ℝ)
    (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ) : Prop :=
  (t₀ : WithTop ℝ) < T ∧
    ContinuousOn x {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} ∧
    ContinuousOn y {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} ∧
    ∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < T →
      x t = dirichletDuhamel hl a t₀ x₀ (fun s ↦ f₁ s (x s) (y s)) t ∧
      y t = Real.exp (c ^ 2 * (t - t₀)) * y₀ +
        ∫ s in t₀..t, Real.exp (c ^ 2 * (t - s)) * f₂ s (x s) (y s)

/-- Definitional equality for `PaperLib.SemilinearParabolicODE.IsMildCoupledParabolicODESol`. -/
theorem isMildCoupledParabolicODESol_def {l : ℝ} (hl : 0 < l) (a c t₀ : ℝ) (T : WithTop ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ)
    (x₀ : DirichletH10Space l) (y₀ : ℝ)
    (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ) :
    IsMildCoupledParabolicODESol hl a c t₀ T f₁ f₂ x₀ y₀ x y =
      ((t₀ : WithTop ℝ) < T ∧
        ContinuousOn x {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} ∧
        ContinuousOn y {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} ∧
        ∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < T →
          x t = dirichletDuhamel hl a t₀ x₀ (fun s ↦ f₁ s (x s) (y s)) t ∧
          y t = Real.exp (c ^ 2 * (t - t₀)) * y₀ +
            ∫ s in t₀..t, Real.exp (c ^ 2 * (t - s)) * f₂ s (x s) (y s)) :=
  by rfl

@[grind =]
theorem isMildCoupledParabolicODESol_iff {l : ℝ} (hl : 0 < l) (a c t₀ : ℝ) (T : WithTop ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ)
    (x₀ : DirichletH10Space l) (y₀ : ℝ)
    (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ) :
    IsMildCoupledParabolicODESol hl a c t₀ T f₁ f₂ x₀ y₀ x y ↔
      (t₀ : WithTop ℝ) < T ∧
        ContinuousOn x {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} ∧
        ContinuousOn y {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} ∧
        ∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < T →
          x t = dirichletDuhamel hl a t₀ x₀ (fun s ↦ f₁ s (x s) (y s)) t ∧
          y t = Real.exp (c ^ 2 * (t - t₀)) * y₀ +
            ∫ s in t₀..t, Real.exp (c ^ 2 * (t - s)) * f₂ s (x s) (y s) :=
  by exact Iff.rfl

private lemma scalarDuhamel_factor (c t₀ t : ℝ) (g : ℝ → ℝ) :
    ∫ s in t₀..t, Real.exp (c ^ 2 * (t - s)) * g s =
      Real.exp (c ^ 2 * t) * ∫ s in t₀..t, Real.exp (-c ^ 2 * s) * g s := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma continuousOn_scalarDuhamel (c t₀ T y₀ : ℝ) (hT : t₀ ≤ T)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc t₀ T)) :
    ContinuousOn (fun t ↦ Real.exp (c ^ 2 * (t - t₀)) * y₀ +
        ∫ s in t₀..t, Real.exp (c ^ 2 * (t - s)) * g s) (Set.Icc t₀ T) := by
  have hint_on : IntegrableOn (fun s ↦ Real.exp (-c ^ 2 * s) * g s) (uIcc t₀ T) volume := by
    rw [uIcc_of_le hT]
    exact ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.mul hg).integrableOn_Icc
  have hprim : ContinuousOn (fun t ↦ ∫ s in t₀..t, Real.exp (-c ^ 2 * s) * g s) (Set.Icc t₀ T) := by
    simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hint_on
  have h1 : ContinuousOn (fun t : ℝ ↦ Real.exp (c ^ 2 * (t - t₀)) * y₀) (Set.Icc t₀ T) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      continuous_const).continuousOn
  have hexp : ContinuousOn (fun t : ℝ ↦ Real.exp (c ^ 2 * t)) (Set.Icc t₀ T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  exact h1.add ((hexp.mul hprim).congr fun t _ ↦ scalarDuhamel_factor c t₀ t g)

private lemma scalarDuhamel_restart (c t₀ t₁ t y₀ : ℝ) (ht₀₁ : t₀ ≤ t₁) (ht₁t : t₁ ≤ t)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc t₀ t)) :
    Real.exp (c ^ 2 * (t - t₀)) * y₀ + ∫ s in t₀..t, Real.exp (c ^ 2 * (t - s)) * g s =
      Real.exp (c ^ 2 * (t - t₁)) * (Real.exp (c ^ 2 * (t₁ - t₀)) * y₀ +
        ∫ s in t₀..t₁, Real.exp (c ^ 2 * (t₁ - s)) * g s) +
        ∫ s in t₁..t, Real.exp (c ^ 2 * (t - s)) * g s := by
  have hc : ContinuousOn (fun s ↦ Real.exp (-c ^ 2 * s) * g s) (Set.Icc t₀ t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hg
  have hi1 : IntervalIntegrable (fun s ↦ Real.exp (-c ^ 2 * s) * g s) volume t₀ t₁ :=
    (hc.mono (Icc_subset_Icc_right ht₁t)).intervalIntegrable_of_Icc ht₀₁
  have hi2 : IntervalIntegrable (fun s ↦ Real.exp (-c ^ 2 * s) * g s) volume t₁ t :=
    (hc.mono (Icc_subset_Icc_left ht₀₁)).intervalIntegrable_of_Icc ht₁t
  rw [scalarDuhamel_factor c t₀ t g, scalarDuhamel_factor c t₀ t₁ g, scalarDuhamel_factor c t₁ t g,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    show Real.exp (c ^ 2 * (t - t₀)) = Real.exp (c ^ 2 * (t - t₁)) * Real.exp (c ^ 2 * (t₁ - t₀))
      by rw [← Real.exp_add]; congr 1; ring,
    show Real.exp (c ^ 2 * t) = Real.exp (c ^ 2 * (t - t₁)) * Real.exp (c ^ 2 * t₁)
      by rw [← Real.exp_add]; congr 1; ring]
  ring

end MildDefs

/-! ### 2. Classical Solutions Are Mild -/

section ClassicalImpliesMild

/-- Modal ODE identity for a classical parabolic evolution equation at a single interior time. -/
private lemma inner_deriv_dirichletSinMode_of_pde {l a : ℝ} (hl : 0 < l)
    {u u' g : DirichletH10Space l} {w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2}
    (hw_lo : (u.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w)
    (hw_pde : dirichletH10ToL2L l u' =
      a ^ 2 • W1p.gradient (Wkp.derivW1pL 0 l 2 w) + dirichletH10ToL2L l g) (k : ℕ) :
    ⟪u', dirichletSinMode hl k⟫_ℝ =
      -dirichletDecayRate l a k * ⟪u, dirichletSinMode hl k⟫_ℝ + ⟪g, dirichletSinMode hl k⟫_ℝ := by
  let ψ := dirichletSinMode hl k
  have hgrad_mem : MemLp (fun z ↦ Wkp.iteratedGradient 1 w z 1) 2 (volume.restrict (Ioo 0 l)) :=
    (Lp.memLp (W1p.gradient (Wkp.derivW1pL 0 l 2 w))).ae_eq (Wkp.gradient_derivW1pL_ae w)
  have hψ_mem : MemLp (fun z ↦ dirichletH10ToL2L l ψ z) 2 (volume.restrict (Ioo 0 l)) :=
    Lp.memLp (dirichletH10ToL2L l ψ)
  have hi1 : Integrable (fun z ↦ a ^ 2 * ((Wkp.iteratedGradient 1 w z 1) *
      dirichletH10ToL2L l ψ z)) (volume.restrict (Ioo 0 l)) :=
    (hgrad_mem.integrable_mul hψ_mem).const_mul (a ^ 2)
  have hi2 : Integrable (fun z ↦ dirichletH10ToL2L l ψ z * dirichletH10ToL2L l g z)
      (volume.restrict (Ioo 0 l)) := hψ_mem.integrable_mul (Lp.memLp (dirichletH10ToL2L l g))
  have hae : (fun z ↦ dirichletH10ToL2L l ψ z * dirichletH10ToL2L l u' z)
      =ᵐ[volume.restrict (Ioo 0 l)] fun z ↦
        a ^ 2 * ((Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l ψ z) +
          dirichletH10ToL2L l ψ z * dirichletH10ToL2L l g z := by
    filter_upwards [hw_pde ▸ Lp.coeFn_add (a ^ 2 • W1p.gradient (Wkp.derivW1pL 0 l 2 w))
      (dirichletH10ToL2L l g), Lp.coeFn_smul (a ^ 2) (W1p.gradient (Wkp.derivW1pL 0 l 2 w)),
      Wkp.gradient_derivW1pL_ae w] with z h1 h2 h3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2, h3]; ring
  have hint_eq : ∫ z in (0 : ℝ)..l, dirichletH10ToL2L l ψ z * dirichletH10ToL2L l u' z =
      a ^ 2 * (∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l ψ z) +
        ∫ z in (0 : ℝ)..l, dirichletH10ToL2L l ψ z * dirichletH10ToL2L l g z := by
    rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le,
      intervalIntegral.integral_of_le hl.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hae, integral_add hi1 hi2, integral_const_mul]
  rw [inner_dirichletSinMode_eq_eigVal_mul_integral hl u' k, hint_eq,
    integral_iteratedGradient_mul_dirichletSinMode_eq hl hw_lo k, mul_add,
    ← inner_dirichletSinMode_eq_eigVal_mul_integral hl g k, dirichletDecayRate_def]
  ring

/-- Scalar variation-of-constants formula via 1D fundamental theorem of calculus. -/
private lemma scalar_ode_duhamel {α t₀ t : ℝ} (ht : t₀ ≤ t) {u h : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc t₀ t)) (hh_cont : ContinuousOn h (Set.Icc t₀ t))
    (hderiv : ∀ s ∈ Set.Ioo t₀ t, HasDerivAt u (α * u s + h s) s) :
    u t = Real.exp (α * (t - t₀)) * u t₀ + ∫ s in t₀..t, Real.exp (α * (t - s)) * h s := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * u s
  have hexp_c : ContinuousOn (fun s : ℝ ↦ Real.exp (-α * s)) (Set.Icc t₀ t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hF_deriv : ∀ s ∈ Set.Ioo t₀ t, HasDerivAt F (Real.exp (-α * s) * h s) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-α * r)) (Real.exp (-α * s) * (-α)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-α)).exp
    convert hexp.mul (hderiv s hs) using 1; ring
  have hmul := congrArg (Real.exp (α * t) * ·)
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (show ContinuousOn F (Set.Icc t₀ t) from hexp_c.mul hu_cont) hF_deriv
      ((hexp_c.mul hh_cont).intervalIntegrable_of_Icc ht))
  have h1 : Real.exp (α * t) * (F t - F t₀) = u t - Real.exp (α * (t - t₀)) * u t₀ := by
    dsimp only [F]
    have ha : Real.exp (α * t) * Real.exp (-α * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hb : Real.exp (α * t) * Real.exp (-α * t₀) = Real.exp (α * (t - t₀)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination u t * ha - u t₀ * hb
  have h2 : Real.exp (α * t) * ∫ s in t₀..t, Real.exp (-α * s) * h s =
      ∫ s in t₀..t, Real.exp (α * (t - s)) * h s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  linarith

/-- **Classical implies mild**: under locally Hölder--Lipschitz forcing on `[t₀, ∞)`, every
classical solution of the coupled parabolic--ODE system on `[t₀, T)` is a mild solution. -/
theorem isClassical_implies_isMild
    {l a c t₀ : ℝ} (hl : 0 < l) {T : WithTop ℝ}
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l (Set.Ici t₀) f₁ f₂)
    {x₀ : DirichletH10Space l} {y₀ : ℝ}
    {x : ℝ → DirichletH10Space l} {y : ℝ → ℝ}
    (hsol : IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y) :
    IsMildCoupledParabolicODESol hl a c t₀ T f₁ f₂ x₀ y₀ x y := by
  refine ⟨hsol.lt_horizon, hsol.continuousOn_x, hsol.continuousOn_y, fun t ht₀ htT ↦ ?_⟩
  have hsub : Set.Icc t₀ t ⊆ {s : ℝ | t₀ ≤ s ∧ (s : WithTop ℝ) < T} := fun _ ⟨h1, h2⟩ ↦
    ⟨h1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr h2) htT⟩
  have hx_cont : ContinuousOn x (Set.Icc t₀ t) := hsol.continuousOn_x.mono hsub
  have hy_cont : ContinuousOn y (Set.Icc t₀ t) := hsol.continuousOn_y.mono hsub
  obtain ⟨hg₁, hg₂⟩ := continuousOn_forcing_of_isLocHolderLocLipCoupledOn (S := Set.Icc t₀ t)
    hf_reg (fun _ hs ↦ hs.1) hx_cont hy_cont
  constructor
  · refine eq_of_inner_dirichletSinMode_eq hl fun k ↦ ?_
    rw [inner_dirichletDuhamel_dirichletSinMode hl a t₀ x₀ ht₀ hg₁ k]
    have hmode := scalar_ode_duhamel (α := -dirichletDecayRate l a k) ht₀
      (u := fun s ↦ ⟪x s, dirichletSinMode hl k⟫_ℝ)
      (h := fun s ↦ ⟪f₁ s (x s) (y s), dirichletSinMode hl k⟫_ℝ)
      (hx_cont.inner continuousOn_const) (hg₁.inner continuousOn_const) (fun s hs ↦ ?_)
    · simpa only [hsol.init_x] using hmode
    · have hsT : (s : WithTop ℝ) < T := lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2.le) htT
      obtain ⟨w, hw_lo, hw_pde, _⟩ := hsol.evolution_at hs.1 hsT
      have hd : HasDerivAt (fun r ↦ ⟪x r, dirichletSinMode hl k⟫_ℝ)
          ⟪deriv x s, dirichletSinMode hl k⟫_ℝ s := by
        simpa using (hsol.hasDerivAt_x hs.1 hsT).inner ℝ
          (hasDerivAt_const s (dirichletSinMode hl k))
      rwa [inner_deriv_dirichletSinMode_of_pde hl hw_lo hw_pde k] at hd
  · have hy_eq := scalar_ode_duhamel (α := c ^ 2) ht₀ hy_cont hg₂ (fun s hs ↦ ?_)
    · simpa only [hsol.init_y] using hy_eq
    · have hsT : (s : WithTop ℝ) < T := lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2.le) htT
      obtain ⟨_, _, _, hw_ode⟩ := hsol.evolution_at hs.1 hsT
      simpa only [hw_ode] using hsol.hasDerivAt_y hs.1 hsT

end ClassicalImpliesMild

/-! ### 3. Local Mild Existence via Banach Fixed-Point Theorem -/

section LocalExistence

private lemma continuous_eval_compact {α E : Type*} [TopologicalSpace α] [CompactSpace α]
    [NormedAddCommGroup E] (t : α) : Continuous (fun p : C(α, E) ↦ p t) :=
  Metric.continuous_iff.mpr fun p ε hε ↦ ⟨ε, hε, fun q hq ↦ by
    rw [dist_eq_norm] at hq ⊢
    exact (ContinuousMap.norm_coe_le_norm (q - p) t).trans_lt hq⟩

/-- **Local existence of mild coupled parabolic--ODE solutions**: under local Hölder-in-time and
local Lipschitz-in-state forcing on `[t₀, ∞)`, for every initial datum `(x₀, y₀)` there exists a
horizon `T > t₀` and a mild solution `(x, y)` on `[t₀, T)`. -/
theorem local_mild_existence
    {l a c t₀ : ℝ} (hl : 0 < l)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l (Set.Ici t₀) f₁ f₂)
    (x₀ : DirichletH10Space l) (y₀ : ℝ) :
    ∃ T : ℝ, t₀ < T ∧
      ∃ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
        IsMildCoupledParabolicODESol hl a c t₀ (T : WithTop ℝ) f₁ f₂ x₀ y₀ x y := by
  obtain ⟨ρ, hρ, L, hL, ν, hν, hbd⟩ :=
    (isLocHolderLocLipCoupledOn_iff ..).mp hf_reg t₀ le_rfl x₀ y₀
  let M : ℝ := ‖f₁ t₀ x₀ y₀‖ + |f₂ t₀ x₀ y₀| + L * (ρ ^ ν + 2 * ρ) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ L * (ρ ^ ν + 2 * ρ) := mul_nonneg hL (by linarith [Real.rpow_nonneg hρ.le ν])
    linarith [norm_nonneg (f₁ t₀ x₀ y₀), abs_nonneg (f₂ t₀ x₀ y₀)]
  have hf_bd : ∀ s ∈ Set.Icc t₀ (t₀ + ρ / 2), ∀ u : DirichletH10Space l, ∀ v : ℝ,
      ‖u - x₀‖ ≤ ρ / 2 → |v - y₀| ≤ ρ / 2 → ‖f₁ s u v‖ + |f₂ s u v| ≤ M := by
    intro s hs u v hu hv
    have hs_dist : |s - t₀| < ρ := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
    have hdiff := hbd s hs.1 t₀ le_rfl u x₀ v y₀ hs_dist (by linarith) (by linarith)
      (by simpa using hρ) (by simpa using hρ) (by simpa using hρ)
    have hrpow : |s - t₀| ^ ν ≤ ρ ^ ν := Real.rpow_le_rpow (abs_nonneg _) hs_dist.le hν.1.le
    have h1 : ‖f₁ s u v‖ ≤ ‖f₁ s u v - f₁ t₀ x₀ y₀‖ + ‖f₁ t₀ x₀ y₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (f₁ s u v - f₁ t₀ x₀ y₀) (f₁ t₀ x₀ y₀)
    have h2 : |f₂ s u v| ≤ |f₂ s u v - f₂ t₀ x₀ y₀| + |f₂ t₀ x₀ y₀| := by
      simpa [sub_add_cancel] using abs_add_le (f₂ s u v - f₂ t₀ x₀ y₀) (f₂ t₀ x₀ y₀)
    have hLbd := mul_le_mul_of_nonneg_left (show |s - t₀| ^ ν + ‖u - x₀‖ + |v - y₀| ≤
      ρ ^ ν + 2 * ρ by linarith) hL
    dsimp only [M]; linarith
  have hheat_ev : ∀ᶠ t in 𝓝 t₀, ‖dirichletHeatOp hl a (t - t₀) x₀ - x₀‖ < ρ / 4 := by
    have h0 : dirichletHeatOp hl a (t₀ - t₀) x₀ = x₀ := by
      rw [sub_self, dirichletHeatOp_zero, ContinuousLinearMap.id_apply]
    have hc : Continuous (fun t : ℝ ↦ dirichletHeatOp hl a (t - t₀) x₀) :=
      (continuous_dirichletHeatOp_apply hl a).comp
        ((continuous_id.sub continuous_const).prodMk continuous_const)
    simpa [Metric.mem_ball, dist_eq_norm, h0] using
      (hc.tendsto t₀).eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ρ / 4))
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.eventually_nhds_iff.mp hheat_ev
  have hexp_ev : ∀ᶠ t in 𝓝 t₀, |Real.exp (c ^ 2 * (t - t₀)) * y₀ - y₀| < ρ / 4 := by
    have h0 : Real.exp (c ^ 2 * (t₀ - t₀)) * y₀ = y₀ := by simp
    have hc : Continuous (fun t : ℝ ↦ Real.exp (c ^ 2 * (t - t₀)) * y₀) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
        continuous_const
    simpa [Metric.mem_ball, Real.dist_eq, h0] using
      (hc.tendsto t₀).eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ρ / 4))
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.eventually_nhds_iff.mp hexp_ev
  let E₁ : ℝ := Real.exp (c ^ 2)
  have hE₁_ge : 1 ≤ E₁ := Real.one_le_exp (sq_nonneg c)
  have hE₁_pos : 0 < E₁ := lt_of_lt_of_le zero_lt_one hE₁_ge
  let δ : ℝ := min (min (min (δ₁ / 2) (δ₂ / 2)) (min (ρ / 2) 1))
    (min (ρ / (4 * E₁ * M)) (1 / (2 * E₁ * (2 * L + 1))))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (lt_min (half_pos hρ) zero_lt_one))
      (lt_min (div_pos hρ (by positivity)) (div_pos zero_lt_one (by positivity)))
  have hδ_lt_δ₁ : δ < δ₁ := by
    have : δ ≤ δ₁ / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    linarith
  have hδ_lt_δ₂ : δ < δ₂ := by
    have : δ ≤ δ₂ / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith
  have hδ_le_ρ2 : δ ≤ ρ / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_le_one : δ ≤ 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδ_M : δ * E₁ * M ≤ ρ / 4 := by
    have h2 := mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _) : δ ≤ ρ / (4 * E₁ * M))
      (show 0 ≤ 4 * E₁ * M by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h2; linarith
  have hδ_L : δ * E₁ * (2 * L) ≤ 1 / 2 := by
    have h2 := mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _) : δ ≤ 1 / (2 * E₁ * (2 * L + 1)))
      (show 0 ≤ 2 * E₁ * (2 * L + 1) by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h2; nlinarith
  have hδ_le : t₀ ≤ t₀ + δ := by linarith
  let I := Set.Icc t₀ (t₀ + δ)
  let extX : C(I, DirichletH10Space l × ℝ) → ℝ → DirichletH10Space l :=
    fun p s ↦ (p (Set.projIcc t₀ (t₀ + δ) hδ_le s)).1
  let extY : C(I, DirichletH10Space l × ℝ) → ℝ → ℝ :=
    fun p s ↦ (p (Set.projIcc t₀ (t₀ + δ) hδ_le s)).2
  have hext_cont : ∀ p : C(I, DirichletH10Space l × ℝ),
      ContinuousOn (fun s ↦ f₁ s (extX p s) (extY p s)) I ∧
        ContinuousOn (fun s ↦ f₂ s (extX p s) (extY p s)) I := fun p ↦
    continuousOn_forcing_of_isLocHolderLocLipCoupledOn (S := I) hf_reg (fun _ hs ↦ hs.1)
      ((continuous_fst.comp (p.continuous.comp continuous_projIcc)).continuousOn)
      ((continuous_snd.comp (p.continuous.comp continuous_projIcc)).continuousOn)
  let Φ : C(I, DirichletH10Space l × ℝ) → C(I, DirichletH10Space l × ℝ) := fun p ↦
    ⟨fun t ↦ (dirichletDuhamel hl a t₀ x₀ (fun s ↦ f₁ s (extX p s) (extY p s)) t.val,
      Real.exp (c ^ 2 * (t.val - t₀)) * y₀ +
        ∫ s in t₀..t.val, Real.exp (c ^ 2 * (t.val - s)) * f₂ s (extX p s) (extY p s)),
      ((continuousOn_dirichletDuhamel hl a t₀ (t₀ + δ) hδ_le x₀
        (hext_cont p).1).comp_continuous continuous_subtypeVal (fun t ↦ t.property)).prodMk
      ((continuousOn_scalarDuhamel c t₀ (t₀ + δ) y₀ hδ_le
        (hext_cont p).2).comp_continuous continuous_subtypeVal (fun t ↦ t.property))⟩
  let S : Set C(I, DirichletH10Space l × ℝ) :=
    {p | ∀ t : I, ‖(p t).1 - x₀‖ ≤ ρ / 2 ∧ |(p t).2 - y₀| ≤ ρ / 2}
  have hS_closed : IsClosed S := by
    have hEq : S = ⋂ t : I, ({p : C(I, DirichletH10Space l × ℝ) | ‖(p t).1 - x₀‖ ≤ ρ / 2} ∩
        {p : C(I, DirichletH10Space l × ℝ) | |(p t).2 - y₀| ≤ ρ / 2}) := by ext p; simp [S]
    rw [hEq]
    exact isClosed_iInter fun t ↦ (isClosed_le
      ((continuous_fst.comp (continuous_eval_compact t)).sub continuous_const).norm
      continuous_const).inter (isClosed_le
      ((continuous_snd.comp (continuous_eval_compact t)).sub continuous_const).abs continuous_const)
  have hexp_le_E₁ : ∀ {t s : ℝ}, t ∈ I → s ∈ I → s ≤ t → Real.exp (c ^ 2 * (t - s)) ≤ E₁ :=
    fun ht hs _ ↦ Real.exp_le_exp.mpr (by nlinarith [sq_nonneg c, ht.2, hs.1])
  have hmaps : MapsTo Φ S S := by
    intro p hp t
    have ht_len : |t.val - t₀| ≤ δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr t.property.1)]; linarith [t.property.2]
    have ht_d1 : dist t.val t₀ < δ₁ := by rw [Real.dist_eq]; linarith
    have ht_d2 : dist t.val t₀ < δ₂ := by rw [Real.dist_eq]; linarith
    have hs_mem : ∀ s ∈ uIoc t₀ t.val, ‖f₁ s (extX p s) (extY p s)‖ +
        |f₂ s (extX p s) (extY p s)| ≤ M := fun s hs ↦ by
      rw [uIoc_of_le t.property.1] at hs
      exact hf_bd s ⟨hs.1.le, by linarith [hs.2, t.property.2]⟩ _ _
        (hp (Set.projIcc t₀ (t₀ + δ) hδ_le s)).1 (hp (Set.projIcc t₀ (t₀ + δ) hδ_le s)).2
    constructor
    · change ‖dirichletDuhamel hl a t₀ x₀ (fun s ↦ f₁ s (extX p s) (extY p s)) t.val - x₀‖ ≤ ρ / 2
      rw [dirichletDuhamel_def, add_sub_right_comm]
      have h1 : ‖∫ s in t₀..t.val,
          dirichletHeatOp hl a (t.val - s) (f₁ s (extX p s) (extY p s))‖ ≤ M * |t.val - t₀| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
          linarith [norm_dirichletHeatOp_apply_le hl a (t.val - s) (f₁ s (extX p s) (extY p s)),
            hs_mem s hs, abs_nonneg (f₂ s (extX p s) (extY p s))]
      have h2 := norm_add_le (dirichletHeatOp hl a (t.val - t₀) x₀ - x₀)
        (∫ s in t₀..t.val, dirichletHeatOp hl a (t.val - s) (f₁ s (extX p s) (extY p s)))
      have h3 := (hδ₁_bd ht_d1).le
      nlinarith [mul_le_mul_of_nonneg_left ht_len hM_pos.le]
    · change |Real.exp (c ^ 2 * (t.val - t₀)) * y₀ +
        (∫ s in t₀..t.val, Real.exp (c ^ 2 * (t.val - s)) * f₂ s (extX p s) (extY p s)) - y₀| ≤
            ρ / 2
      rw [add_sub_right_comm]
      have h1 : |∫ s in t₀..t.val,
          Real.exp (c ^ 2 * (t.val - s)) * f₂ s (extX p s) (extY p s)| ≤ E₁ * M * |t.val - t₀| := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hs' : s ∈ Set.Ioc t₀ t.val := uIoc_of_le t.property.1 ▸ hs
        exact mul_le_mul (hexp_le_E₁ t.property ⟨hs'.1.le, hs'.2.trans t.property.2⟩ hs'.2)
          (by linarith [hs_mem s hs, norm_nonneg (f₁ s (extX p s) (extY p s))])
          (abs_nonneg _) hE₁_pos.le
      have h2 := abs_add_le (Real.exp (c ^ 2 * (t.val - t₀)) * y₀ - y₀)
        (∫ s in t₀..t.val, Real.exp (c ^ 2 * (t.val - s)) * f₂ s (extX p s) (extY p s))
      have h3 := (hδ₂_bd ht_d2).le
      nlinarith [mul_le_mul_of_nonneg_left ht_len (show 0 ≤ E₁ * M by positivity)]
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict Φ S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ?_⟩
    change dist (Φ p) (Φ q) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist p q
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    have ht_len : |t.val - t₀| ≤ δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr t.property.1)]; linarith [t.property.2]
    have hdiff_bd : ∀ s ∈ uIoc t₀ t.val,
        ‖f₁ s (extX p s) (extY p s) - f₁ s (extX q s) (extY q s)‖ +
          |f₂ s (extX p s) (extY p s) - f₂ s (extX q s) (extY q s)| ≤ 2 * L * ‖p - q‖ := by
      intro s hs; rw [uIoc_of_le t.property.1] at hs
      let sI : I := Set.projIcc t₀ (t₀ + δ) hδ_le s
      have hs_dist : |s - t₀| < ρ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]; linarith [hs.2, t.property.2]
      have hlip := hbd s hs.1.le s hs.1.le (extX p s) (extX q s) (extY p s) (extY q s)
        hs_dist (by linarith [(hp sI).1]) (by linarith [(hp sI).2])
        hs_dist (by linarith [(hq sI).1]) (by linarith [(hq sI).2])
      rw [sub_self, abs_zero, Real.zero_rpow hν.1.ne', zero_add] at hlip
      have h1 : ‖extX p s - extX q s‖ ≤ ‖p - q‖ := (le_max_left _ _).trans
        ((Prod.norm_def _).symm.trans_le (ContinuousMap.norm_coe_le_norm (p - q) sI))
      have h2 : |extY p s - extY q s| ≤ ‖p - q‖ := by
        rw [← Real.norm_eq_abs]
        exact (le_max_right _ _).trans
          ((Prod.norm_def _).symm.trans_le (ContinuousMap.norm_coe_le_norm (p - q) sI))
      calc ‖f₁ s (extX p s) (extY p s) - f₁ s (extX q s) (extY q s)‖ +
              |f₂ s (extX p s) (extY p s) - f₂ s (extX q s) (extY q s)|
          ≤ L * (‖extX p s - extX q s‖ + |extY p s - extY q s|) := hlip
        _ ≤ L * (‖p - q‖ + ‖p - q‖) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hL
        _ = 2 * L * ‖p - q‖ := by ring
    change ‖((Φ p t).1 - (Φ q t).1, (Φ p t).2 - (Φ q t).2)‖ ≤ (1 / 2) * ‖p - q‖
    rw [Prod.norm_def]; refine max_le ?_ ?_
    · have hint1 : ∀ r : C(I, DirichletH10Space l × ℝ), IntervalIntegrable
          (fun s ↦ dirichletHeatOp hl a (t.val - s) (f₁ s (extX r s) (extY r s))) volume t₀ t.val :=
        fun r ↦ ((continuous_dirichletHeatOp_apply hl a).continuousOn.comp
          ((continuousOn_const.sub continuousOn_id).prodMk
            ((hext_cont r).1.mono (Icc_subset_Icc_right t.property.2)))
          (mapsTo_univ _ _)).intervalIntegrable_of_Icc t.property.1
      have hsub_eq : (Φ p t).1 - (Φ q t).1 = ∫ s in t₀..t.val, dirichletHeatOp hl a (t.val - s)
            (f₁ s (extX p s) (extY p s) - f₁ s (extX q s) (extY q s)) := by
        change dirichletDuhamel hl a t₀ x₀ (fun s ↦ f₁ s (extX p s) (extY p s)) t.val -
          dirichletDuhamel hl a t₀ x₀ (fun s ↦ f₁ s (extX q s) (extY q s)) t.val = _
        rw [dirichletDuhamel_def, dirichletDuhamel_def, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub (hint1 p) (hint1 q)]
        exact intervalIntegral.integral_congr fun _ _ ↦ (map_sub _ _ _).symm
      rw [hsub_eq]
      calc _ ≤ (2 * L * ‖p - q‖) * |t.val - t₀| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
              linarith [norm_dirichletHeatOp_apply_le hl a (t.val - s)
                (f₁ s (extX p s) (extY p s) - f₁ s (extX q s) (extY q s)), hdiff_bd s hs,
                abs_nonneg (f₂ s (extX p s) (extY p s) - f₂ s (extX q s) (extY q s))]
        _ ≤ (2 * L * ‖p - q‖) * δ := mul_le_mul_of_nonneg_left ht_len (by positivity)
        _ ≤ (1 / 2) * ‖p - q‖ := by nlinarith [norm_nonneg (p - q)]
    · have hint2 : ∀ r : C(I, DirichletH10Space l × ℝ), IntervalIntegrable
          (fun s ↦ Real.exp (c ^ 2 * (t.val - s)) * f₂ s (extX r s) (extY r s)) volume t₀ t.val :=
        fun r ↦ ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
          ((hext_cont r).2.mono
              (Icc_subset_Icc_right t.property.2))).intervalIntegrable_of_Icc t.property.1
      have hsub_eq : (Φ p t).2 - (Φ q t).2 = ∫ s in t₀..t.val, Real.exp (c ^ 2 * (t.val - s)) *
            (f₂ s (extX p s) (extY p s) - f₂ s (extX q s) (extY q s)) := by
        dsimp only [Φ, ContinuousMap.coe_mk]
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint2 p) (hint2 q)]
        exact intervalIntegral.integral_congr fun _ _ ↦ (mul_sub _ _ _).symm
      rw [hsub_eq]
      calc _ ≤ (E₁ * (2 * L * ‖p - q‖)) * |t.val - t₀| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hs' : s ∈ Set.Ioc t₀ t.val := uIoc_of_le t.property.1 ▸ hs
              exact mul_le_mul (hexp_le_E₁ t.property ⟨hs'.1.le, hs'.2.trans t.property.2⟩ hs'.2)
                (by linarith [hdiff_bd s hs,
                  norm_nonneg (f₁ s (extX p s) (extY p s) - f₁ s (extX q s) (extY q s))])
                (abs_nonneg _) hE₁_pos.le
        _ ≤ (E₁ * (2 * L * ‖p - q‖)) * δ := mul_le_mul_of_nonneg_left ht_len (by positivity)
        _ ≤ (1 / 2) * ‖p - q‖ := by nlinarith [norm_nonneg (p - q)]
  let p₀ : C(I, DirichletH10Space l × ℝ) := ContinuousMap.const I (x₀, y₀)
  obtain ⟨pStar, _, hpStar_fix, _⟩ := hcontr.exists_fixedPoint' hS_closed.isComplete hmaps
    (show p₀ ∈ S from fun _ ↦ ⟨by simp [p₀]; linarith, by simp [p₀]; linarith⟩) (edist_ne_top _ _)
  refine ⟨t₀ + δ, lt_add_of_pos_right t₀ hδ_pos, extX pStar, extY pStar,
    WithTop.coe_lt_coe.mpr (lt_add_of_pos_right t₀ hδ_pos),
    (continuous_fst.comp (pStar.continuous.comp continuous_projIcc)).continuousOn,
    (continuous_snd.comp (pStar.continuous.comp continuous_projIcc)).continuousOn,
    fun t ht₀ htT ↦ ?_⟩
  have htI : t ∈ I := ⟨ht₀, (WithTop.coe_lt_coe.mp htT).le⟩
  have hfix := congrArg (fun q : C(I, DirichletH10Space l × ℝ) ↦ q ⟨t, htI⟩) hpStar_fix
  have hproj : Set.projIcc t₀ (t₀ + δ) hδ_le t = ⟨t, htI⟩ := Set.projIcc_of_mem hδ_le htI
  exact ⟨by change (pStar (Set.projIcc t₀ (t₀ + δ) hδ_le t)).1 = ((Φ pStar) ⟨t, htI⟩).1
            rw [hproj]; exact (congrArg Prod.fst hfix).symm,
         by change (pStar (Set.projIcc t₀ (t₀ + δ) hδ_le t)).2 = ((Φ pStar) ⟨t, htI⟩).2
            rw [hproj]; exact (congrArg Prod.snd hfix).symm⟩

end LocalExistence

/-! ### 4. Concatenation of Mild Solutions Across a Left-Limit Point -/

section Concatenation

private lemma continuousOn_concat_Ico {α : Type*} [TopologicalSpace α]
    {t₀ T₁ T₂ : ℝ} (h01 : t₀ < T₁) (h12 : T₁ < T₂) {u₁ u₂ : ℝ → α} {uStar : α}
    (h₁ : ContinuousOn u₁ (Set.Ico t₀ T₁)) (hlim : Tendsto u₁ (𝓝[<] T₁) (𝓝 uStar))
    (h₂ : ContinuousOn u₂ (Set.Ico T₁ T₂)) (hu₂ : u₂ T₁ = uStar) :
    ContinuousOn (fun t ↦ if t < T₁ then u₁ t else u₂ t) (Set.Ico t₀ T₂) := by
  let u : ℝ → α := fun t ↦ if t < T₁ then u₁ t else u₂ t
  change ContinuousOn u (Set.Ico t₀ T₂)
  intro t ht
  rcases lt_trichotomy t T₁ with hlt | heq_t | hgt
  · have hu_eq : u t = u₁ t := ite_eq_left_iff.mpr fun h ↦ (h hlt).elim
    have heq : u =ᶠ[𝓝[Set.Ico t₀ T₂] t] u₁ :=
      Filter.Eventually.mono (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)) fun _ hs ↦
        ite_eq_left_iff.mpr fun h ↦ (h hs).elim
    have hmem : Set.Ico t₀ T₁ ∈ 𝓝[Set.Ico t₀ T₂] t :=
      mem_nhdsWithin.mpr ⟨Set.Iio T₁, isOpen_Iio, hlt, fun _ ⟨h1, h2⟩ ↦ ⟨h2.1, h1⟩⟩
    rw [ContinuousWithinAt, hu_eq]
    exact ((h₁ t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin hmem).congr' heq.symm
  · subst heq_t
    have hU : Set.Ico t₀ T₂ = Set.Ico t₀ t ∪ Set.Ico t T₂ :=
      (Set.Ico_union_Ico_eq_Ico h01.le h12.le).symm
    have huT₁ : u t = uStar := by
      rw [← hu₂]; exact ite_eq_right_iff.mpr fun h ↦ (lt_irrefl t h).elim
    rw [ContinuousWithinAt, huT₁, hU, nhdsWithin_union, Filter.tendsto_sup]
    constructor
    · have heq : u =ᶠ[𝓝[Set.Ico t₀ t] t] u₁ :=
        Filter.Eventually.mono self_mem_nhdsWithin fun _ hs ↦
          ite_eq_left_iff.mpr fun h ↦ (h hs.2).elim
      exact (hlim.mono_left (nhdsWithin_mono t (s := Set.Ico t₀ t) fun _ hs ↦ hs.2)).congr' heq.symm
    · have heq : u =ᶠ[𝓝[Set.Ico t T₂] t] u₂ :=
        Filter.Eventually.mono self_mem_nhdsWithin fun _ hs ↦
          ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hs.1 h).elim
      have h2T : Tendsto u₂ (𝓝[Set.Ico t T₂] t) (𝓝 uStar) := by
        simpa only [ContinuousWithinAt, hu₂] using h₂ t ⟨le_rfl, h12⟩
      exact h2T.congr' heq.symm
  · have hu_eq : u t = u₂ t := ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hgt.le h).elim
    have heq : u =ᶠ[𝓝[Set.Ico t₀ T₂] t] u₂ :=
      Filter.Eventually.mono (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)) fun _ hs ↦
        ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hs.le h).elim
    have hmem : Set.Ico T₁ T₂ ∈ 𝓝[Set.Ico t₀ T₂] t :=
      mem_nhdsWithin.mpr ⟨Set.Ioi T₁, isOpen_Ioi, hgt, fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.2⟩⟩
    rw [ContinuousWithinAt, hu_eq]
    exact ((h₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hmem).congr' heq.symm

/-- **Mild solution concatenation**: gluing a mild solution `(x₁, y₁)` on `[t₀, T₁)` with left
limit `(xStar, yStar)` at `T₁⁻` to a mild solution `(x₂, y₂)` on `[T₁, T₂)` starting at
`(xStar, yStar)` yields a mild solution on `[t₀, T₂)`. -/
theorem mild_concat
    {l a c t₀ T₁ T₂ : ℝ} (hl : 0 < l) (h01 : t₀ < T₁) (h12 : T₁ < T₂)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l (Set.Ici t₀) f₁ f₂)
    {x₀ xStar : DirichletH10Space l} {y₀ yStar : ℝ}
    {x₁ x₂ : ℝ → DirichletH10Space l} {y₁ y₂ : ℝ → ℝ}
    (h₁ : IsMildCoupledParabolicODESol hl a c t₀ (T₁ : WithTop ℝ) f₁ f₂ x₀ y₀ x₁ y₁)
    (hx_lim : Tendsto x₁ (𝓝[<] T₁) (𝓝 xStar))
    (hy_lim : Tendsto y₁ (𝓝[<] T₁) (𝓝 yStar))
    (h₂ : IsMildCoupledParabolicODESol hl a c T₁ (T₂ : WithTop ℝ) f₁ f₂ xStar yStar x₂ y₂) :
    let x : ℝ → DirichletH10Space l := fun t ↦ if t < T₁ then x₁ t else x₂ t
    let y : ℝ → ℝ := fun t ↦ if t < T₁ then y₁ t else y₂ t
    IsMildCoupledParabolicODESol hl a c t₀ (T₂ : WithTop ℝ) f₁ f₂ x₀ y₀ x y := by
  intro x y
  obtain ⟨_, hx₁_c, hy₁_c, h₁_eq⟩ := (isMildCoupledParabolicODESol_iff ..).mp h₁
  obtain ⟨_, hx₂_c, hy₂_c, h₂_eq⟩ := (isMildCoupledParabolicODESol_iff ..).mp h₂
  have hIco_eq : ∀ α β : ℝ, {t : ℝ | α ≤ t ∧ (t : WithTop ℝ) < (β : WithTop ℝ)} = Set.Ico α β :=
    fun _ _ ↦ by ext t; simp [Set.mem_Ico]
  rw [hIco_eq] at hx₁_c hy₁_c hx₂_c hy₂_c
  obtain ⟨hx₂_init, hy₂_init⟩ := h₂_eq T₁ le_rfl (WithTop.coe_lt_coe.mpr h12)
  rw [dirichletDuhamel_init] at hx₂_init
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same,
    add_zero] at hy₂_init
  have hx_cont := continuousOn_concat_Ico h01 h12 hx₁_c hx_lim hx₂_c hx₂_init
  have hy_cont := continuousOn_concat_Ico h01 h12 hy₁_c hy_lim hy₂_c hy₂_init
  obtain ⟨hg₁_cont, hg₂_cont⟩ := continuousOn_forcing_of_isLocHolderLocLipCoupledOn
    (S := Set.Ico t₀ T₂) hf_reg (fun _ hs ↦ hs.1) hx_cont hy_cont
  have hleft_eq : ∀ t : ℝ, t₀ ≤ t → t < T₁ →
      x₁ t = dirichletDuhamel hl a t₀ x₀ (fun s ↦ f₁ s (x s) (y s)) t ∧
      y₁ t = Real.exp (c ^ 2 * (t - t₀)) * y₀ +
        ∫ s in t₀..t, Real.exp (c ^ 2 * (t - s)) * f₂ s (x s) (y s) := fun t ht₀ ht₁ ↦ by
    obtain ⟨h1x, h1y⟩ := h₁_eq t ht₀ (WithTop.coe_lt_coe.mpr ht₁)
    refine ⟨by rw [h1x, dirichletDuhamel_def, dirichletDuhamel_def]; congr 1
               exact intervalIntegral.integral_congr fun s hs ↦ by
                 have : s < T₁ :=
                   lt_of_le_of_lt (uIcc_of_le ht₀ ▸ hs).2 ht₁; dsimp only [x, y]; split_ifs; rfl,
            by rw [h1y]; congr 1
               exact intervalIntegral.integral_congr fun s hs ↦ by
                 have : s < T₁ :=
                   lt_of_le_of_lt (uIcc_of_le ht₀ ▸ hs).2 ht₁; dsimp only [x, y]; split_ifs; rfl⟩
  have hne : Filter.NeBot (𝓝[Set.Ico t₀ T₁] T₁) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h01.ne]; exact right_mem_Icc.mpr h01.le
  have hx_ev : x₁ =ᶠ[𝓝[Set.Ico t₀ T₁] T₁]
      dirichletDuhamel hl a t₀ x₀ (fun s ↦ f₁ s (x s) (y s)) :=
    Filter.Eventually.mono self_mem_nhdsWithin fun s hs ↦ (hleft_eq s hs.1 hs.2).1
  have hy_ev : y₁ =ᶠ[𝓝[Set.Ico t₀ T₁] T₁] fun t ↦ Real.exp (c ^ 2 * (t - t₀)) * y₀ +
      ∫ s in t₀..t, Real.exp (c ^ 2 * (t - s)) * f₂ s (x s) (y s) :=
    Filter.Eventually.mono self_mem_nhdsWithin fun s hs ↦ (hleft_eq s hs.1 hs.2).2
  have hxStar_eq : xStar = dirichletDuhamel hl a t₀ x₀ (fun s ↦ f₁ s (x s) (y s)) T₁ :=
    tendsto_nhds_unique (hx_lim.mono_left (nhdsWithin_mono T₁ (s := Set.Ico t₀ T₁) fun _ hs ↦ hs.2))
      ((((continuousOn_dirichletDuhamel hl a t₀ T₁ h01.le x₀
        (hg₁_cont.mono (Icc_subset_Ico_right h12))) T₁ (right_mem_Icc.mpr h01.le)).mono_left
        (nhdsWithin_mono T₁ Ico_subset_Icc_self)).congr' hx_ev.symm)
  have hyStar_eq : yStar = Real.exp (c ^ 2 * (T₁ - t₀)) * y₀ +
      ∫ s in t₀..T₁, Real.exp (c ^ 2 * (T₁ - s)) * f₂ s (x s) (y s) :=
    tendsto_nhds_unique (hy_lim.mono_left (nhdsWithin_mono T₁ (s := Set.Ico t₀ T₁) fun _ hs ↦ hs.2))
      ((((continuousOn_scalarDuhamel c t₀ T₁ y₀ h01.le
        (hg₂_cont.mono (Icc_subset_Ico_right h12))) T₁ (right_mem_Icc.mpr h01.le)).mono_left
        (nhdsWithin_mono T₁ Ico_subset_Icc_self)).congr' hy_ev.symm)
  rw [isMildCoupledParabolicODESol_iff, hIco_eq]
  refine ⟨WithTop.coe_lt_coe.mpr (h01.trans h12), hx_cont, hy_cont, fun t ht₀ ht₂ ↦ ?_⟩
  have ht₂_r : t < T₂ := WithTop.coe_lt_coe.mp ht₂
  by_cases ht₁ : t < T₁
  · dsimp only [x, y]; split_ifs; exact hleft_eq t ht₀ ht₁
  · push Not at ht₁
    obtain ⟨h2x, h2y⟩ := h₂_eq t ht₁ ht₂
    have hxt : x t = x₂ t := ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht₁ h).elim
    have hyt : y t = y₂ t := ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht₁ h).elim
    rw [hxt, hyt]
    refine ⟨by rw [dirichletDuhamel_restart hl a t₀ T₁ t h01.le ht₁ x₀
                 (hg₁_cont.mono (Icc_subset_Ico_right ht₂_r)), ← hxStar_eq, h2x,
                 dirichletDuhamel_def, dirichletDuhamel_def]; congr 1
               exact intervalIntegral.integral_congr fun s hs ↦ by
                 have : ¬ s < T₁ := not_lt.mpr (uIcc_of_le ht₁ ▸ hs).1; split_ifs; rfl,
            by rw [scalarDuhamel_restart c t₀ T₁ t y₀ h01.le ht₁
                 (hg₂_cont.mono (Icc_subset_Ico_right ht₂_r)), ← hyStar_eq, h2y]; congr 1
               exact intervalIntegral.integral_congr fun s hs ↦ by
                 have : ¬ s < T₁ := not_lt.mpr (uIcc_of_le ht₁ ▸ hs).1; split_ifs; rfl⟩

end Concatenation

end PaperLib.SemilinearParabolicODE

end
