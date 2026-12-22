module

public import PaperLib.Analysis.ODE.Riccati
public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Connected.Basic

/-!
# Schwarzian Differential Equations, Riccati & Sturm–Liouville Reductions, and Exact Solutions

This module develops the differential-equation theory of the real Schwarzian derivative
`Dynamics.schwarzian`: its Riccati reduction for $w = f'' / f'$ via `ODE.IsRiccatiSolOn`, its
Sturm–Liouville reduction for $( \sigma f' )^{-1/2}$, global Möbius rigidity for $S(f) = 0$ on
open connected intervals, constant negative Schwarzian solutions $S(f) = -a^2 / 2$, the
Polyanin–Zaitsev transformation law connecting two Sturm–Liouville weights, and exact solution
classifications for the nonlinear ODEs $S(u) - \frac{\alpha^2}{2}(u')^2 = 0$ and
$S(u) - \frac{\alpha^2}{2}(u')^2 = -\frac{\alpha^2}{2}$.

## Main declarations

- `Dynamics.schwarzian_riccati_reduction`, `Dynamics.isRiccatiSolOn_schwarzian`: Riccati
  differential equation for $w = f'' / f'$ and its `ODE.IsRiccatiSolOn` formulation.
- `Dynamics.schwarzian_sturmLiouville_reduction`: linear Sturm–Liouville ODE
  $g'' = -\frac{1}{2} S(f) g$ satisfied by $g = (\sigma f')^{-1/2}$.
- `Dynamics.schwarzian_eq_zero_iff_eqOn_moebius`: on an open connected interval $I$,
  $S(f) = 0$ if and only if $f$ agrees on $I$ with a nondegenerate Möbius transformation.
- `Dynamics.schwarzian_exp_mul`, `Dynamics.schwarzian_moebius_exp_mul`,
  `Dynamics.schwarzian_exp_mul_comp`, `Dynamics.schwarzian_inv_log`,
  `Dynamics.schwarzian_eq_neg_half_sq_iff`: Schwarzian of $\exp(a y)$, Möbius transforms in
  $\exp(a y)$, $a^{-1} \log t$, exponential composition formula, and classification of
  $S(f) = -a^2 / 2$ on open connected intervals.
- `Dynamics.schwarzian_polyanin_zaitsev`, `Dynamics.schwarzian_polyanin_zaitsev_mul`:
  Polyanin–Zaitsev transformation identity in Schwarzian and cleared-denominator forms.
- `Dynamics.schwarzian_sub_half_sq_mul_deriv_sq_eq_zero_iff`,
  `Dynamics.schwarzian_sub_half_sq_mul_deriv_sq_eq_neg_half_sq_iff`: classifications of
  $S(u) - \frac{\alpha^2}{2}(u')^2 = 0$ and $-\frac{\alpha^2}{2}$ on open connected intervals.
- `Dynamics.schwarzian_exp_mul_ne_neg_sq`, `Dynamics.exists_schwarzian_eq_zero_Ioi`,
  `Dynamics.isRiccatiSolOn_schwarzian_exp`, `Dynamics.schwarzian_tanh_half`,
  `Dynamics.schwarzian_log_add_one_sub_half_deriv_sq`,
  `Dynamics.schwarzian_log_exp_add_one_sub_half_deriv_sq`,
  `Dynamics.exists_schwarzian_eq_zero_not_eqOn_moebius_disconnected`: non-vacuity and
  connectedness-sharpness witnesses.

## References

* Rakesh K Jha, Akhil U Nair, Prasant Samantray, Sashideep Gutti, *Generation and purification
  of excited spacetimes using Schwarzian derivative*, arXiv:2607.26693 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Topology Set

namespace Dynamics

section RiccatiAndSturmLiouville

/-- **Riccati reduction of the Schwarzian derivative**: if $f : \mathbb{R} \to \mathbb{R}$ is $C^3$
at $x$ with $f'(x) \ne 0$, then $w = f'' / f'$ satisfies $w'(x) = S(f)(x) + \frac{1}{2} w(x)^2$.
-/
theorem schwarzian_riccati_reduction {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hderiv : deriv f x ≠ 0) :
    HasDerivAt (fun y ↦ iteratedDeriv 2 f y / deriv f y)
      (schwarzian f x + (1 / 2 : ℝ) * (iteratedDeriv 2 f x / deriv f x) ^ 2) x := by
  have hdf : ContDiffAt ℝ 2 (deriv f) x := hf.derivWithin (by norm_num)
  have hddf : ContDiffAt ℝ 1 (deriv (deriv f)) x := hdf.derivWithin (by norm_num)
  have hd1 : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    (hdf.differentiableAt (by norm_num)).hasDerivAt
  have hd2 : HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) x) x :=
    (hddf.differentiableAt (by norm_num)).hasDerivAt
  have hfn : (fun y ↦ iteratedDeriv 2 f y / deriv f y) =
      fun y ↦ deriv (deriv f) y / deriv f y := by
    ext y; simp [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [hfn]
  refine (hd2.fun_div hd1 hderiv).congr_deriv ?_
  rw [schwarzian_def]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  field_simp [hderiv]
  ring

/-- Interval Riccati reduction: if $f : \mathbb{R} \to \mathbb{R}$ is $C^3$ on $I$ with $f' \ne 0$
on $I$, then $w = f'' / f'$ solves the Riccati equation $w' = S(f) + \frac{1}{2} w^2$ on $I$. -/
theorem isRiccatiSolOn_schwarzian {f : ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ x ∈ I, ContDiffAt ℝ 3 f x) (hderiv : ∀ x ∈ I, deriv f x ≠ 0) :
    ODE.IsRiccatiSolOn (fun x ↦ schwarzian f x) 0 (fun _ ↦ 1 / 2)
      (fun x ↦ iteratedDeriv 2 f x / deriv f x) I := by
  rw [ODE.isRiccatiSolOn_iff]
  intro x hx
  refine (schwarzian_riccati_reduction (hf x hx) (hderiv x hx)).hasDerivWithinAt.congr_deriv ?_
  simp

private lemma hasDerivAt_inv_sqrt_deriv {f : ℝ → ℝ} {x σ : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hpos : 0 < σ * deriv f x) :
    HasDerivAt (fun y ↦ (σ * deriv f y) ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * (iteratedDeriv 2 f x / deriv f x) *
        (σ * deriv f x) ^ (-(1 / 2 : ℝ))) x := by
  have hσf : σ ≠ 0 ∧ deriv f x ≠ 0 := mul_ne_zero_iff.mp hpos.ne'
  have hdf : ContDiffAt ℝ 2 (deriv f) x := hf.derivWithin (by norm_num)
  have hdu : HasDerivAt (fun y ↦ σ * deriv f y) (σ * deriv (deriv f) x) x :=
    (hdf.differentiableAt (by norm_num)).hasDerivAt.const_mul σ
  have hrpow := hdu.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
  have hrpow_eq : (σ * deriv f x) ^ (-(1 / 2 : ℝ) - 1) =
      (σ * deriv f x) ^ (-(1 / 2 : ℝ)) / (σ * deriv f x) := by
    rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one]
    exact (div_eq_mul_inv _ _).symm
  refine hrpow.congr_deriv ?_
  rw [hrpow_eq]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  field_simp [hσf.1, hσf.2]

/-- **Sturm–Liouville reduction of the Schwarzian derivative**: if $f : \mathbb{R} \to \mathbb{R}$
is $C^3$ at $x$ and $\sigma f'(x) > 0$, then $g(y) = (\sigma f'(y))^{-1/2}$ satisfies
$g''(x) = -\frac{1}{2} S(f)(x) g(x)$. -/
theorem schwarzian_sturmLiouville_reduction {f : ℝ → ℝ} {x σ : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hpos : 0 < σ * deriv f x) :
    HasDerivAt (deriv (fun y ↦ (σ * deriv f y) ^ (-(1 / 2 : ℝ))))
      (-(1 / 2 : ℝ) * schwarzian f x * (σ * deriv f x) ^ (-(1 / 2 : ℝ))) x := by
  have hderiv : deriv f x ≠ 0 := (mul_ne_zero_iff.mp hpos.ne').2
  have hdf : ContDiffAt ℝ 2 (deriv f) x := hf.derivWithin (by norm_num)
  have h_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 f y ∧ 0 < σ * deriv f y :=
    (hf.eventually (by norm_num)).and
      ((hdf.continuousAt.const_mul σ).eventually (lt_mem_nhds hpos))
  have hd_ev : deriv (fun y ↦ (σ * deriv f y) ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 x]
      fun y ↦ -(1 / 2 : ℝ) * (iteratedDeriv 2 f y / deriv f y) *
        (σ * deriv f y) ^ (-(1 / 2 : ℝ)) :=
    h_ev.mono fun y ⟨hyf, hypos⟩ ↦ (hasDerivAt_inv_sqrt_deriv hyf hypos).deriv
  have hw := schwarzian_riccati_reduction hf hderiv
  have hg := hasDerivAt_inv_sqrt_deriv hf hpos
  refine ((hw.const_mul (-(1 / 2 : ℝ))).fun_mul hg |>.congr_of_eventuallyEq
    hd_ev).congr_deriv ?_
  ring

end RiccatiAndSturmLiouville

section ConstantSchwarzian

/-- **Möbius classification of vanishing Schwarzian**: on an open connected subset
$I \subseteq \mathbb{R}$, a $C^3$ map $f : \mathbb{R} \to \mathbb{R}$ with $f' \ne 0$ on $I$ has
$S(f) = 0$ on $I$ if and only if $f$ agrees on $I$ with a nondegenerate Möbius transformation. -/
theorem schwarzian_eq_zero_iff_eqOn_moebius {I : Set ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    {f : ℝ → ℝ} (hf : ∀ x ∈ I, ContDiffAt ℝ 3 f x) (hderiv : ∀ x ∈ I, deriv f x ≠ 0) :
    (∀ x ∈ I, schwarzian f x = 0) ↔
      ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
        ∀ x ∈ I, c * x + d ≠ 0 ∧ f x = (a * x + b) / (c * x + d) := by
  constructor
  · intro hS
    have hdf_cont : ContinuousOn (deriv f) I := fun x hx ↦ by
      have hdf : ContDiffAt ℝ 2 (deriv f) x := (hf x hx).derivWithin (by norm_num)
      exact (hdf.differentiableAt (by norm_num)).continuousAt.continuousWithinAt
    obtain ⟨σ, hσ_ne, hσ_inv, hpos⟩ :
        ∃ σ : ℝ, σ ≠ 0 ∧ σ⁻¹ = σ ∧ ∀ x ∈ I, 0 < σ * deriv f x := by
      rcases hIc.isPreconnected.mapsTo_Ioi_or_Iio hdf_cont hderiv with hgt | hlt
      · exact ⟨1, one_ne_zero, inv_one, fun x hx ↦ by simpa using hgt hx⟩
      · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, inv_neg_one,
          fun x hx ↦ by have : deriv f x < 0 := hlt hx; linarith⟩
    let g : ℝ → ℝ := fun y ↦ (σ * deriv f y) ^ (-(1 / 2 : ℝ))
    have hg_d1 : ∀ x ∈ I, DifferentiableAt ℝ g x := fun x hx ↦
      (hasDerivAt_inv_sqrt_deriv (hf x hx) (hpos x hx)).differentiableAt
    have hg_d2 : ∀ x ∈ I, HasDerivAt (deriv g) 0 x := fun x hx ↦ by
      have h := schwarzian_sturmLiouville_reduction (hf x hx) (hpos x hx)
      rw [hS x hx, mul_zero, zero_mul] at h
      exact h
    obtain ⟨x₀, hx₀⟩ := hIc.nonempty
    let α : ℝ := deriv g x₀
    have hg'_const : ∀ x ∈ I, deriv g x = α := fun x hx ↦
      hI.is_const_of_deriv_eq_zero hIc.isPreconnected
        (fun y hy ↦ (hg_d2 y hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hg_d2 y hy).deriv) hx hx₀
    have hlin_zero : ∀ x ∈ I, HasDerivAt (fun y ↦ g y - α * y) 0 x := fun x hx ↦ by
      have hg1 := (hg_d1 x hx).hasDerivAt
      rw [hg'_const x hx] at hg1
      simpa using hg1.fun_sub ((hasDerivAt_id' x).const_mul α)
    let β : ℝ := g x₀ - α * x₀
    have hg_lin : ∀ x ∈ I, g x = α * x + β := fun x hx ↦ by
      have h := hI.is_const_of_deriv_eq_zero hIc.isPreconnected
        (fun y hy ↦ (hlin_zero y hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hlin_zero y hy).deriv) hx hx₀
      linarith
    have hden_ne : ∀ x ∈ I, α * x + β ≠ 0 := fun x hx ↦ by
      rw [← hg_lin x hx]
      exact (Real.rpow_pos_of_pos (hpos x hx) _).ne'
    have hderiv_eq : ∀ x ∈ I, deriv f x = σ / (α * x + β) ^ 2 := fun x hx ↦ by
      have hsq : g x ^ 2 = (σ * deriv f x)⁻¹ := by
        dsimp [g]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos x hx).le,
          show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      rw [hg_lin x hx] at hsq
      have hmul : σ * deriv f x = ((α * x + β) ^ 2)⁻¹ := by
        rw [hsq, inv_inv]
      calc
        deriv f x = σ⁻¹ * (σ * deriv f x) := by field_simp [hσ_ne]
        _ = σ / (α * x + β) ^ 2 := by rw [hmul, hσ_inv, div_eq_mul_inv]
    by_cases hα : α = 0
    · have hβ : β ≠ 0 := by simpa [hα] using hden_ne x₀ hx₀
      have hdiff_const : ∀ x ∈ I, HasDerivAt (fun y ↦ f y - (σ / β ^ 2) * y) 0 x :=
        fun x hx ↦ by
          have hf1 := ((hf x hx).differentiableAt (by norm_num)).hasDerivAt
          rw [hderiv_eq x hx, hα, zero_mul, zero_add] at hf1
          exact (hf1.fun_sub ((hasDerivAt_id' x).const_mul (σ / β ^ 2))).congr_deriv (by ring)
      let b : ℝ := f x₀ - (σ / β ^ 2) * x₀
      refine ⟨σ / β ^ 2, b, 0, 1, ?_, fun x hx ↦ ⟨by norm_num, ?_⟩⟩
      · simp [hσ_ne, hβ]
      · have h := hI.is_const_of_deriv_eq_zero hIc.isPreconnected
          (fun y hy ↦ (hdiff_const y hy).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ (hdiff_const y hy).deriv) hx hx₀
        dsimp [b]
        simp only [zero_mul, zero_add, div_one]
        linarith
    · have hdiff_const : ∀ x ∈ I,
          HasDerivAt (fun y ↦ f y - (-(σ / α) / (α * y + β))) 0 x := fun x hx ↦ by
        have hf1 := ((hf x hx).differentiableAt (by norm_num)).hasDerivAt
        rw [hderiv_eq x hx] at hf1
        have hrat : HasDerivAt (fun y ↦ -(σ / α) / (α * y + β)) (σ / (α * x + β) ^ 2) x := by
          have hden_d : HasDerivAt (fun y ↦ α * y + β) α x := by
            simpa using ((hasDerivAt_id' x).const_mul α).add_const β
          refine ((hasDerivAt_const x (-(σ / α))).fun_div hden_d (hden_ne x hx)).congr_deriv ?_
          field_simp [hα, hden_ne x hx]
          ring
        simpa using hf1.fun_sub hrat
      let γ : ℝ := f x₀ - -(σ / α) / (α * x₀ + β)
      refine ⟨γ * α, γ * β - σ / α, α, β, ?_, fun x hx ↦ ⟨hden_ne x hx, ?_⟩⟩
      · have heq : (γ * α) * β - (γ * β - σ / α) * α = σ := by
          field_simp [hα]
          ring
        rw [heq]
        exact hσ_ne
      · have h := hI.is_const_of_deriv_eq_zero hIc.isPreconnected
          (fun y hy ↦ (hdiff_const y hy).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ (hdiff_const y hy).deriv) hx hx₀
        have hfx : f x = γ - (σ / α) / (α * x + β) := by
          dsimp [γ] at h ⊢
          have hneg : -(σ / α) / (α * x + β) = -((σ / α) / (α * x + β)) := neg_div _ _
          linarith [h, hneg]
        rw [hfx]
        field_simp [hα, hden_ne x hx]
        ring
  · rintro ⟨a, b, c, d, -, hmoeb⟩ x hx
    have h_ev : f =ᶠ[𝓝 x] fun y ↦ (a * y + b) / (c * y + d) :=
      Filter.eventually_of_mem (hI.mem_nhds hx) fun y hy ↦ (hmoeb y hy).2
    rw [schwarzian_congr_nhds h_ev, schwarzian_moebius (hmoeb x hx).1]

/-- The Schwarzian derivative of $y \mapsto \exp(a y)$ equals $-a^2 / 2$ everywhere. -/
theorem schwarzian_exp_mul (a x : ℝ) :
    schwarzian (fun y ↦ Real.exp (a * y)) x = -(a ^ 2) / 2 := by
  by_cases ha : a = 0
  · subst ha
    refine (schwarzian_of_deriv_eq_zero ?_).trans (by norm_num)
    simp
  · have hd1 : deriv (fun y ↦ Real.exp (a * y)) = fun y ↦ a * Real.exp (a * y) := by
      ext y
      have h : HasDerivAt (fun z ↦ Real.exp (a * z)) (Real.exp (a * y) * a) y :=
        (((hasDerivAt_id' y).const_mul a).exp).congr_deriv (by ring)
      rw [h.deriv]; ring
    have hd2 : deriv (deriv (fun y ↦ Real.exp (a * y))) =
        fun y ↦ a ^ 2 * Real.exp (a * y) := by
      rw [hd1]; ext y
      have h : HasDerivAt (fun z ↦ a * Real.exp (a * z)) (a * (Real.exp (a * y) * a)) y :=
        ((((hasDerivAt_id' y).const_mul a).exp).const_mul a).congr_deriv (by ring)
      rw [h.deriv]; ring
    have hd3 : deriv (deriv (deriv (fun y ↦ Real.exp (a * y)))) x =
        a ^ 3 * Real.exp (a * x) := by
      rw [hd2]
      have h : HasDerivAt (fun z ↦ a ^ 2 * Real.exp (a * z))
          (a ^ 2 * (Real.exp (a * x) * a)) x :=
        ((((hasDerivAt_id' x).const_mul a).exp).const_mul (a ^ 2)).congr_deriv (by ring)
      rw [h.deriv]; ring
    rw [schwarzian_def]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hd3, hd2, hd1]
    have hexp : Real.exp (a * x) ≠ 0 := Real.exp_ne_zero _
    field_simp [ha, hexp]
    ring

/-- Any nondegenerate Möbius transformation of $y \mapsto \exp(a y)$ has constant Schwarzian
$-a^2 / 2$ wherever its denominator is nonzero. -/
theorem schwarzian_moebius_exp_mul {a A B C D x : ℝ} (ha : a ≠ 0)
    (hdet : A * D - B * C ≠ 0) (hden : C * Real.exp (a * x) + D ≠ 0) :
    schwarzian (fun y ↦ (A * Real.exp (a * y) + B) / (C * Real.exp (a * y) + D)) x =
      -(a ^ 2) / 2 := by
  have hg : ContDiffAt ℝ 3 (fun y ↦ Real.exp (a * y)) x := by fun_prop
  have hcomp := schwarzian_comp hg (contDiffAt_three_moebius hden) (deriv_moebius_ne_zero hdet hden)
  have hmoeb := schwarzian_moebius (a := A) (b := B) (c := C) (d := D) hden
  have hexp : deriv (fun y ↦ Real.exp (a * y)) x ≠ 0 := by
    have h : HasDerivAt (fun y ↦ Real.exp (a * y)) (Real.exp (a * x) * a) x :=
      (((hasDerivAt_id' x).const_mul a).exp).congr_deriv (by ring)
    rw [h.deriv]
    exact mul_ne_zero (Real.exp_ne_zero _) ha
  change schwarzian ((fun w ↦ (A * w + B) / (C * w + D)) ∘ (fun y ↦ Real.exp (a * y))) x =
    -(a ^ 2) / 2
  rw [hcomp, hmoeb, zero_mul, zero_add, schwarzian_exp_mul]

/-- Composition law for $y \mapsto \exp(a g(y))$ when $a \ne 0$ and $g$ is $C^3$ at $x$:
$S(\exp(a g))(x) = S(g)(x) - \frac{a^2}{2} (g'(x))^2$. -/
theorem schwarzian_exp_mul_comp {a x : ℝ} {g : ℝ → ℝ} (ha : a ≠ 0)
    (hg : ContDiffAt ℝ 3 g x) :
    schwarzian (fun y ↦ Real.exp (a * g y)) x =
      schwarzian g x - (a ^ 2 / 2) * deriv g x ^ 2 := by
  have hφ : ContDiffAt ℝ 3 (fun y ↦ Real.exp (a * y)) (g x) := by fun_prop
  have hφ' : deriv (fun y ↦ Real.exp (a * y)) (g x) ≠ 0 := by
    have h : HasDerivAt (fun y ↦ Real.exp (a * y)) (Real.exp (a * g x) * a) (g x) :=
      (((hasDerivAt_id' (g x)).const_mul a).exp).congr_deriv (by ring)
    rw [h.deriv]
    exact mul_ne_zero (Real.exp_ne_zero _) ha
  change schwarzian ((fun y ↦ Real.exp (a * y)) ∘ g) x = _
  rw [schwarzian_comp hg hφ hφ', schwarzian_exp_mul]
  ring

/-- For $a \ne 0$ and $t > 0$, the Schwarzian derivative of $s \mapsto a^{-1} \log s$ at $t$ is
$1 / (2 t^2)$. -/
theorem schwarzian_inv_log {a t : ℝ} (ha : a ≠ 0) (ht : 0 < t) :
    schwarzian (fun s ↦ a⁻¹ * Real.log s) t = 1 / (2 * t ^ 2) := by
  have h_ev : ∀ᶠ s in 𝓝 t, s ≠ 0 := continuousAt_id.eventually_ne ht.ne'
  have hd1_ev : deriv (fun s ↦ a⁻¹ * Real.log s) =ᶠ[𝓝 t] fun s ↦ a⁻¹ / s :=
    h_ev.mono fun s hs ↦ by
      have h := (Real.hasDerivAt_log hs).const_mul a⁻¹
      rw [h.deriv, ← div_eq_mul_inv]
  have hd2_ev : deriv (deriv (fun s ↦ a⁻¹ * Real.log s)) =ᶠ[𝓝 t]
      fun s ↦ -a⁻¹ / s ^ 2 := by
    refine hd1_ev.deriv.trans (h_ev.mono fun s hs ↦ ?_)
    have h := (hasDerivAt_const s a⁻¹).fun_div (hasDerivAt_id' s) hs
    rw [h.deriv]
    ring
  have hd3 : deriv (deriv (deriv (fun s ↦ a⁻¹ * Real.log s))) t =
      2 * a⁻¹ / t ^ 3 := by
    rw [hd2_ev.deriv_eq]
    have h := (hasDerivAt_const t (-a⁻¹)).fun_div
      (HasDerivAt.fun_pow (hasDerivAt_id' t) 2) (pow_ne_zero 2 ht.ne')
    rw [h.deriv]
    push_cast
    field_simp [ht.ne']
    ring
  rw [schwarzian_def]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd3, hd2_ev.eq_of_nhds, hd1_ev.eq_of_nhds]
  field_simp [ha, ht.ne']
  ring

/-- **Classification of constant negative Schwarzian**: on an open connected subset
$I \subseteq \mathbb{R}$, for $a \ne 0$, a $C^3$ map $f$ with $f' \ne 0$ on $I$ satisfies
$S(f) = -a^2 / 2$ on $I$ if and only if $f$ agrees on $I$ with a nondegenerate Möbius
transformation of $\exp(a x)$. -/
theorem schwarzian_eq_neg_half_sq_iff {I : Set ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    {a : ℝ} (ha : a ≠ 0) {f : ℝ → ℝ} (hf : ∀ x ∈ I, ContDiffAt ℝ 3 f x)
    (hderiv : ∀ x ∈ I, deriv f x ≠ 0) :
    (∀ x ∈ I, schwarzian f x = -(a ^ 2) / 2) ↔
      ∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
        ∀ x ∈ I, C * Real.exp (a * x) + D ≠ 0 ∧
          f x = (A * Real.exp (a * x) + B) / (C * Real.exp (a * x) + D) := by
  constructor
  · intro hS
    let φ : ℝ → ℝ := fun x ↦ Real.exp (a * x)
    let ψ : ℝ → ℝ := fun t ↦ a⁻¹ * Real.log t
    let J : Set ℝ := φ '' I
    have hJ_iff : ∀ t : ℝ, t ∈ J ↔ 0 < t ∧ ψ t ∈ I := fun t ↦ by
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨Real.exp_pos _, ?_⟩
        dsimp [φ, ψ]
        rw [Real.log_exp, inv_mul_cancel_left₀ ha]
        exact hx
      · rintro ⟨ht, hmem⟩
        refine ⟨ψ t, hmem, ?_⟩
        dsimp [φ, ψ]
        rw [mul_inv_cancel_left₀ ha, Real.exp_log ht]
    have hJ_open : IsOpen J := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨ht_pos, hmem⟩ := (hJ_iff t).mp ht
      have hcont : ContinuousAt ψ t := (Real.continuousAt_log ht_pos.ne').const_mul a⁻¹
      filter_upwards [Ioi_mem_nhds ht_pos, hcont.preimage_mem_nhds (hI.mem_nhds hmem)]
        with s hs1 hs2
      exact (hJ_iff s).mpr ⟨hs1, hs2⟩
    have hJ_conn : IsConnected J :=
      hIc.image φ (by fun_prop : Continuous φ).continuousOn
    have hψ_diff : ∀ t ∈ J, ContDiffAt ℝ 3 ψ t := fun t ht ↦ by
      have ht_pos : 0 < t := ((hJ_iff t).mp ht).1
      have hlog : ContDiffAt ℝ 3 Real.log t := Real.contDiffAt_log.mpr ht_pos.ne'
      exact hlog.const_smul a⁻¹
    have hψ_deriv : ∀ t ∈ J, deriv ψ t = a⁻¹ * t⁻¹ := fun t ht ↦ by
      have ht_pos : 0 < t := ((hJ_iff t).mp ht).1
      exact ((Real.hasDerivAt_log ht_pos.ne').const_mul a⁻¹).deriv
    have hF_c3 : ∀ t ∈ J, ContDiffAt ℝ 3 (f ∘ ψ) t := fun t ht ↦
      (hf (ψ t) ((hJ_iff t).mp ht).2).comp t (hψ_diff t ht)
    have hF_deriv : ∀ t ∈ J, deriv (f ∘ ψ) t ≠ 0 := fun t ht ↦ by
      obtain ⟨ht_pos, hmem⟩ := (hJ_iff t).mp ht
      rw [deriv_comp t ((hf (ψ t) hmem).differentiableAt (by norm_num))
        ((hψ_diff t ht).differentiableAt (by norm_num)), hψ_deriv t ht]
      exact mul_ne_zero (hderiv (ψ t) hmem) (mul_ne_zero (inv_ne_zero ha) (inv_ne_zero ht_pos.ne'))
    have hF_S : ∀ t ∈ J, schwarzian (f ∘ ψ) t = 0 := fun t ht ↦ by
      obtain ⟨ht_pos, hmem⟩ := (hJ_iff t).mp ht
      rw [schwarzian_comp (hψ_diff t ht) (hf (ψ t) hmem) (hderiv (ψ t) hmem),
        hS (ψ t) hmem, hψ_deriv t ht, schwarzian_inv_log ha ht_pos]
      field_simp [ha, ht_pos.ne']
      ring
    obtain ⟨A, B, C, D, hdet, hmoeb⟩ :=
      (schwarzian_eq_zero_iff_eqOn_moebius hJ_open hJ_conn hF_c3 hF_deriv).mp hF_S
    refine ⟨A, B, C, D, hdet, fun x hx ↦ ?_⟩
    have hmemJ : φ x ∈ J := Set.mem_image_of_mem φ hx
    obtain ⟨hden, heq⟩ := hmoeb (φ x) hmemJ
    have hψφ : ψ (φ x) = x := by
      dsimp [φ, ψ]
      rw [Real.log_exp, inv_mul_cancel_left₀ ha]
    rw [Function.comp_apply, hψφ] at heq
    exact ⟨hden, heq⟩
  · rintro ⟨A, B, C, D, hdet, hmoeb⟩ x hx
    have h_ev : f =ᶠ[𝓝 x]
        fun y ↦ (A * Real.exp (a * y) + B) / (C * Real.exp (a * y) + D) :=
      Filter.eventually_of_mem (hI.mem_nhds hx) fun y hy ↦ (hmoeb y hy).2
    rw [schwarzian_congr_nhds h_ev, schwarzian_moebius_exp_mul ha hdet (hmoeb x hx).1]

end ConstantSchwarzian

section PolyaninZaitsev

private lemma schwarzian_of_deriv_eventuallyEq_inv_sq {w t : ℝ → ℝ} {x : ℝ}
    (hw : ContDiffAt ℝ 2 w x) (hw0 : w x ≠ 0)
    (ht_deriv : ∀ᶠ z in 𝓝 x, deriv t z = (w z)⁻¹ ^ 2) :
    schwarzian t x = -2 * iteratedDeriv 2 w x / w x := by
  have hw_ev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 w z ∧ w z ≠ 0 :=
    (hw.eventually (by norm_num)).and (hw.continuousAt.eventually_ne hw0)
  have hd2_ev : deriv (deriv t) =ᶠ[𝓝 x] fun z ↦ -2 * deriv w z / w z ^ 3 := by
    refine (Filter.EventuallyEq.deriv ht_deriv).trans (hw_ev.mono fun z ⟨hz, hz0⟩ ↦ ?_)
    have hdz : HasDerivAt w (deriv w z) z := (hz.differentiableAt (by norm_num)).hasDerivAt
    have hinv : HasDerivAt (fun r ↦ (w r)⁻¹) (-deriv w z / w z ^ 2) z :=
      (hdz.inv hz0).congr_deriv (by ring)
    have hsq := hinv.fun_pow 2
    rw [hsq.deriv]
    push_cast
    field_simp [hz0]
  have hd3 : deriv (deriv (deriv t)) x =
      (-2 * deriv (deriv w) x * w x + 6 * deriv w x ^ 2) / w x ^ 4 := by
    rw [hd2_ev.deriv_eq]
    have hw1 : HasDerivAt w (deriv w x) x := (hw.differentiableAt (by norm_num)).hasDerivAt
    have hw' : ContDiffAt ℝ 1 (deriv w) x := hw.derivWithin (by norm_num)
    have hw2 : HasDerivAt (deriv w) (deriv (deriv w) x) x :=
      (hw'.differentiableAt (by norm_num)).hasDerivAt
    have hnum : HasDerivAt (fun z ↦ -2 * deriv w z) (-2 * deriv (deriv w) x) x :=
      hw2.const_mul (-2)
    have hden : HasDerivAt (fun z ↦ w z ^ 3) (3 * w x ^ 2 * deriv w x) x := by
      have h := hw1.fun_pow 3
      push_cast at h
      exact h.congr_deriv (by ring)
    rw [(hnum.fun_div hden (pow_ne_zero 3 hw0)).deriv]
    field_simp [hw0]
    ring
  rw [schwarzian_def]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd3, hd2_ev.eq_of_nhds,
    ht_deriv.self_of_nhds]
  field_simp [hw0]
  ring

/-- **Polyanin–Zaitsev Schwarzian transformation law**: if $y$ is $C^3$ at $x$, $w$ is $C^2$ at $x$
with $w(x) \ne 0$, $u$ is $C^2$ at $y(x)$ with $u(y(x)) \ne 0$, $s$ is $C^3$ at $y(x)$,
$t' = w^{-2}$ near $x$, $s' = u^{-2}$ near $y(x)$, and $s(y(z)) = t(z) + C$ near $x$, then
$$S(y)(x) = -2 \frac{w''(x)}{w(x)} + 2 \frac{u''(y(x))}{u(y(x))} (y'(x))^2.$$ -/
theorem schwarzian_polyanin_zaitsev {y w u t s : ℝ → ℝ} {x C : ℝ}
    (hy : ContDiffAt ℝ 3 y x)
    (hw : ContDiffAt ℝ 2 w x) (hw0 : w x ≠ 0)
    (hu : ContDiffAt ℝ 2 u (y x)) (hu0 : u (y x) ≠ 0)
    (hs : ContDiffAt ℝ 3 s (y x))
    (ht_deriv : ∀ᶠ z in 𝓝 x, deriv t z = (w z)⁻¹ ^ 2)
    (hs_deriv : ∀ᶠ z in 𝓝 (y x), deriv s z = (u z)⁻¹ ^ 2)
    (hconj : ∀ᶠ z in 𝓝 x, s (y z) = t z + C) :
    schwarzian y x =
      -2 * iteratedDeriv 2 w x / w x +
        2 * (iteratedDeriv 2 u (y x) / u (y x)) * deriv y x ^ 2 := by
  have hs' : deriv s (y x) ≠ 0 := by
    rw [hs_deriv.self_of_nhds]
    exact pow_ne_zero 2 (inv_ne_zero hu0)
  have hcomp := schwarzian_comp hy hs hs'
  have hS_t : schwarzian (fun z ↦ t z + C) x = schwarzian t x := by
    have hd : deriv (fun z ↦ t z + C) = deriv t := by
      ext z
      exact deriv_add_const C
    rw [schwarzian_def, schwarzian_def]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd]
  have h_eq : schwarzian (s ∘ y) x = schwarzian t x := by
    change schwarzian (fun z ↦ s (y z)) x = schwarzian t x
    rw [schwarzian_congr_nhds hconj, hS_t]
  have hSt := schwarzian_of_deriv_eventuallyEq_inv_sq hw hw0 ht_deriv
  have hSs := schwarzian_of_deriv_eventuallyEq_inv_sq hu hu0 hs_deriv
  rw [h_eq, hSt, hSs] at hcomp
  rw [eq_sub_of_add_eq' hcomp.symm]
  ring

/-- **Cleared-denominator Polyanin–Zaitsev identity**: under the hypotheses of
`Dynamics.schwarzian_polyanin_zaitsev`,
$$2 y'''(x) y'(x) - 3 (y''(x))^2 = \left(-4\frac{w''(x)}{w(x)}\right)(y'(x))^2 +
\left(4\frac{u''(y(x))}{u(y(x))}\right)(y'(x))^4.$$ -/
theorem schwarzian_polyanin_zaitsev_mul {y w u t s : ℝ → ℝ} {x C : ℝ}
    (hy : ContDiffAt ℝ 3 y x)
    (hw : ContDiffAt ℝ 2 w x) (hw0 : w x ≠ 0)
    (hu : ContDiffAt ℝ 2 u (y x)) (hu0 : u (y x) ≠ 0)
    (hs : ContDiffAt ℝ 3 s (y x))
    (ht_deriv : ∀ᶠ z in 𝓝 x, deriv t z = (w z)⁻¹ ^ 2)
    (hs_deriv : ∀ᶠ z in 𝓝 (y x), deriv s z = (u z)⁻¹ ^ 2)
    (hconj : ∀ᶠ z in 𝓝 x, s (y z) = t z + C) :
    2 * iteratedDeriv 3 y x * deriv y x - 3 * iteratedDeriv 2 y x ^ 2 =
      (-4 * iteratedDeriv 2 w x / w x) * deriv y x ^ 2 +
        (4 * iteratedDeriv 2 u (y x) / u (y x)) * deriv y x ^ 4 := by
  have hy' : deriv y x ≠ 0 := by
    have hcomp_deriv : deriv (s ∘ y) x = deriv t x := by
      have heq := Filter.EventuallyEq.deriv_eq hconj
      change deriv (s ∘ y) x = deriv (fun z ↦ t z + C) x at heq
      rwa [deriv_add_const] at heq
    rw [deriv_comp x (hs.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num)),
      ht_deriv.self_of_nhds] at hcomp_deriv
    have hmul_ne : deriv s (y x) * deriv y x ≠ 0 := by
      rw [hcomp_deriv]
      exact pow_ne_zero 2 (inv_ne_zero hw0)
    exact right_ne_zero_of_mul hmul_ne
  have hS := schwarzian_polyanin_zaitsev hy hw hw0 hu hu0 hs ht_deriv hs_deriv hconj
  rw [schwarzian_eq_common_denom y x,
    div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hy'))] at hS
  rw [hS]
  ring

/-- **Exact solution of $S(u) - \frac{\alpha^2}{2}(u')^2 = 0$**: on an open connected subset
$I \subseteq \mathbb{R}$, for $\alpha \ne 0$, a $C^3$ map $u$ with $u' \ne 0$ on $I$ satisfies
$S(u) - \frac{\alpha^2}{2}(u')^2 = 0$ on $I$ if and only if
$u(x) = \alpha^{-1} \log \lvert (a x + b)/(c x + d)\rvert$ on $I$ for a nondegenerate Möbius
transformation with $(a x + b)/(c x + d) > 0$ on $I$. -/
theorem schwarzian_sub_half_sq_mul_deriv_sq_eq_zero_iff {I : Set ℝ}
    (hI : IsOpen I) (hIc : IsConnected I) {α : ℝ} (hα : α ≠ 0) {u : ℝ → ℝ}
    (hu : ∀ x ∈ I, ContDiffAt ℝ 3 u x) (hderiv : ∀ x ∈ I, deriv u x ≠ 0) :
    (∀ x ∈ I, schwarzian u x - (α ^ 2 / 2) * deriv u x ^ 2 = 0) ↔
      ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
        ∀ x ∈ I, c * x + d ≠ 0 ∧ 0 < (a * x + b) / (c * x + d) ∧
          u x = α⁻¹ * Real.log |(a * x + b) / (c * x + d)| := by
  let f : ℝ → ℝ := fun y ↦ Real.exp (α * u y)
  have hf_c3 : ∀ x ∈ I, ContDiffAt ℝ 3 f x := fun x hx ↦
    ((hu x hx).const_smul α).exp
  have hf_deriv : ∀ x ∈ I, deriv f x ≠ 0 := fun x hx ↦ by
    have hdu : HasDerivAt u (deriv u x) x :=
      ((hu x hx).differentiableAt (by norm_num)).hasDerivAt
    have hdf := (hdu.const_mul α).exp
    rw [show deriv f x = Real.exp (α * u x) * (α * deriv u x) from hdf.deriv]
    exact mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero hα (hderiv x hx))
  have hf_S : ∀ x ∈ I, schwarzian f x = schwarzian u x - (α ^ 2 / 2) * deriv u x ^ 2 :=
    fun x hx ↦ schwarzian_exp_mul_comp hα (hu x hx)
  have hmoeb_iff :
      (∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
        ∀ x ∈ I, c * x + d ≠ 0 ∧ f x = (a * x + b) / (c * x + d)) ↔
      (∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
        ∀ x ∈ I, c * x + d ≠ 0 ∧ 0 < (a * x + b) / (c * x + d) ∧
          u x = α⁻¹ * Real.log |(a * x + b) / (c * x + d)|) := by
    constructor
    · rintro ⟨a, b, c, d, hdet, h⟩
      refine ⟨a, b, c, d, hdet, fun x hx ↦ ?_⟩
      obtain ⟨hden, heq⟩ := h x hx
      have hpos : 0 < (a * x + b) / (c * x + d) := by rw [← heq]; exact Real.exp_pos _
      refine ⟨hden, hpos, ?_⟩
      rw [abs_of_pos hpos, ← heq]
      dsimp [f]
      rw [Real.log_exp, inv_mul_cancel_left₀ hα]
    · rintro ⟨a, b, c, d, hdet, h⟩
      refine ⟨a, b, c, d, hdet, fun x hx ↦ ?_⟩
      obtain ⟨hden, hpos, hu_eq⟩ := h x hx
      refine ⟨hden, ?_⟩
      dsimp [f]
      rw [hu_eq, abs_of_pos hpos, mul_inv_cancel_left₀ hα, Real.exp_log hpos]
  calc
    (∀ x ∈ I, schwarzian u x - (α ^ 2 / 2) * deriv u x ^ 2 = 0)
        ↔ (∀ x ∈ I, schwarzian f x = 0) :=
      ⟨fun h x hx ↦ (hf_S x hx).trans (h x hx), fun h x hx ↦ (hf_S x hx).symm.trans (h x hx)⟩
    _ ↔ (∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
          ∀ x ∈ I, c * x + d ≠ 0 ∧ f x = (a * x + b) / (c * x + d)) :=
      schwarzian_eq_zero_iff_eqOn_moebius hI hIc hf_c3 hf_deriv
    _ ↔ _ := hmoeb_iff

/-- **Exact solution of $S(u) - \frac{\alpha^2}{2}(u')^2 = -\frac{\alpha^2}{2}$**: on an open
connected subset $I \subseteq \mathbb{R}$, for $\alpha \ne 0$, a $C^3$ map $u$ with $u' \ne 0$
on $I$ satisfies $S(u) - \frac{\alpha^2}{2}(u')^2 = -\frac{\alpha^2}{2}$ on $I$ if and only if
$\exp(\alpha u(x)) = (A \exp(\alpha x) + B)/(C \exp(\alpha x) + D)$ on $I$ for a nondegenerate
positive-valued Möbius transformation of $\exp(\alpha x)$. -/
theorem schwarzian_sub_half_sq_mul_deriv_sq_eq_neg_half_sq_iff {I : Set ℝ}
    (hI : IsOpen I) (hIc : IsConnected I) {α : ℝ} (hα : α ≠ 0) {u : ℝ → ℝ}
    (hu : ∀ x ∈ I, ContDiffAt ℝ 3 u x) (hderiv : ∀ x ∈ I, deriv u x ≠ 0) :
    (∀ x ∈ I, schwarzian u x - (α ^ 2 / 2) * deriv u x ^ 2 = -(α ^ 2) / 2) ↔
      ∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
        ∀ x ∈ I, C * Real.exp (α * x) + D ≠ 0 ∧
          0 < (A * Real.exp (α * x) + B) / (C * Real.exp (α * x) + D) ∧
          Real.exp (α * u x) = (A * Real.exp (α * x) + B) / (C * Real.exp (α * x) + D) := by
  let f : ℝ → ℝ := fun y ↦ Real.exp (α * u y)
  have hf_c3 : ∀ x ∈ I, ContDiffAt ℝ 3 f x := fun x hx ↦
    ((hu x hx).const_smul α).exp
  have hf_deriv : ∀ x ∈ I, deriv f x ≠ 0 := fun x hx ↦ by
    have hdu : HasDerivAt u (deriv u x) x :=
      ((hu x hx).differentiableAt (by norm_num)).hasDerivAt
    have hdf := (hdu.const_mul α).exp
    rw [show deriv f x = Real.exp (α * u x) * (α * deriv u x) from hdf.deriv]
    exact mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero hα (hderiv x hx))
  have hf_S : ∀ x ∈ I, schwarzian f x = schwarzian u x - (α ^ 2 / 2) * deriv u x ^ 2 :=
    fun x hx ↦ schwarzian_exp_mul_comp hα (hu x hx)
  have hmoeb_iff :
      (∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
        ∀ x ∈ I, C * Real.exp (α * x) + D ≠ 0 ∧
          f x = (A * Real.exp (α * x) + B) / (C * Real.exp (α * x) + D)) ↔
      (∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
        ∀ x ∈ I, C * Real.exp (α * x) + D ≠ 0 ∧
          0 < (A * Real.exp (α * x) + B) / (C * Real.exp (α * x) + D) ∧
          Real.exp (α * u x) =
            (A * Real.exp (α * x) + B) / (C * Real.exp (α * x) + D)) := by
    constructor
    · rintro ⟨A, B, C, D, hdet, h⟩
      refine ⟨A, B, C, D, hdet, fun x hx ↦ ?_⟩
      obtain ⟨hden, heq⟩ := h x hx
      exact ⟨hden, by rw [← heq]; exact Real.exp_pos _, heq⟩
    · rintro ⟨A, B, C, D, hdet, h⟩
      exact ⟨A, B, C, D, hdet, fun x hx ↦ ⟨(h x hx).1, (h x hx).2.2⟩⟩
  calc
    (∀ x ∈ I, schwarzian u x - (α ^ 2 / 2) * deriv u x ^ 2 = -(α ^ 2) / 2)
        ↔ (∀ x ∈ I, schwarzian f x = -(α ^ 2) / 2) :=
      ⟨fun h x hx ↦ (hf_S x hx).trans (h x hx), fun h x hx ↦ (hf_S x hx).symm.trans (h x hx)⟩
    _ ↔ (∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
          ∀ x ∈ I, C * Real.exp (α * x) + D ≠ 0 ∧
            f x = (A * Real.exp (α * x) + B) / (C * Real.exp (α * x) + D)) :=
      schwarzian_eq_neg_half_sq_iff hI hIc hα hf_c3 hf_deriv
    _ ↔ _ := hmoeb_iff

end PolyaninZaitsev

section Witnesses

/-- Non-tautology witness: for $a \ne 0$, $S(\exp(a y))(x) = -a^2/2 \ne -a^2$ everywhere. -/
theorem schwarzian_exp_mul_ne_neg_sq {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    schwarzian (fun y ↦ Real.exp (a * y)) x ≠ -(a ^ 2) := by
  rw [schwarzian_exp_mul]
  intro h
  have ha2 : a ^ 2 = 0 := by linarith
  exact ha (sq_eq_zero_iff.mp ha2)

/-- Non-vacuity witness for $S(f) = 0$: the non-affine Möbius map $f(x) = (x + 1)^{-1}$ on
$(0, \infty)$ is $C^3$, critical-free, and satisfies $S(f)(x) = 0$ on $(0, \infty)$. -/
theorem exists_schwarzian_eq_zero_Ioi :
    ∃ f : ℝ → ℝ, ∀ x ∈ Set.Ioi (0 : ℝ),
      ContDiffAt ℝ 3 f x ∧ deriv f x ≠ 0 ∧ schwarzian f x = 0 := by
  refine ⟨fun x ↦ (0 * x + 1) / (1 * x + 1), fun x (hx : 0 < x) ↦ ?_⟩
  have hden : 1 * x + 1 ≠ 0 := by linarith
  exact ⟨contDiffAt_three_moebius hden,
    deriv_moebius_ne_zero (by norm_num) hden, schwarzian_moebius hden⟩

/-- Non-vacuity witness for Riccati and Sturm–Liouville Schwarzian reductions: for
$f = \exp$, $w \equiv 1$ solves `ODE.IsRiccatiSolOn (fun _ ↦ -(1 / 2)) 0 (fun _ ↦ 1 / 2) w univ`
and $g(y) = (1 \cdot \exp'(y))^{-1/2}$ satisfies $g''(x) = -\frac{1}{2} S(\exp)(x) g(x)$. -/
theorem isRiccatiSolOn_schwarzian_exp :
    ODE.IsRiccatiSolOn (fun _ ↦ -(1 / 2 : ℝ)) 0 (fun _ ↦ 1 / 2) (fun _ ↦ 1) Set.univ ∧
      ∀ x : ℝ, HasDerivAt (deriv (fun y ↦ (1 * deriv Real.exp y) ^ (-(1 / 2 : ℝ))))
        (-(1 / 2 : ℝ) * schwarzian Real.exp x * (1 * deriv Real.exp x) ^ (-(1 / 2 : ℝ))) x := by
  constructor
  · have h := isRiccatiSolOn_schwarzian (f := Real.exp) (I := Set.univ)
      (fun x _ ↦ by fun_prop) (fun x _ ↦ by rw [Real.deriv_exp]; exact Real.exp_ne_zero x)
    refine h.congr (fun x _ ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun x _ ↦ ?_)
    · have hexp1 : (fun y : ℝ ↦ Real.exp (1 * y)) = Real.exp := by
        ext y
        rw [one_mul]
      dsimp only
      rw [← hexp1, schwarzian_exp_mul]
      norm_num
    · have h2 : iteratedDeriv 2 Real.exp x = Real.exp x := by
        simp [iteratedDeriv_succ, iteratedDeriv_zero, Real.deriv_exp]
      dsimp only
      rw [h2, Real.deriv_exp, div_self (Real.exp_ne_zero x)]
  · intro x
    refine schwarzian_sturmLiouville_reduction (by fun_prop) ?_
    rw [one_mul, Real.deriv_exp]
    exact Real.exp_pos x

/-- Non-vacuity witness for $S(f) = -1/2$: the bounded sigmoid
$f(x) = (\exp x - 1) / (\exp x + 1)$ is $C^3$, critical-free, and satisfies $S(f)(x) = -1/2$ on
all of $\mathbb{R}$. -/
theorem schwarzian_tanh_half :
    ∀ x : ℝ, ContDiffAt ℝ 3 (fun y ↦ (Real.exp y - 1) / (Real.exp y + 1)) x ∧
      deriv (fun y ↦ (Real.exp y - 1) / (Real.exp y + 1)) x ≠ 0 ∧
      schwarzian (fun y ↦ (Real.exp y - 1) / (Real.exp y + 1)) x = -(1 / 2 : ℝ) := by
  intro x
  have hden : 1 * Real.exp (1 * x) + 1 ≠ 0 := by positivity
  refine ⟨by fun_prop (disch := positivity), ?_, ?_⟩
  · have h1 : HasDerivAt (fun y ↦ Real.exp y - 1) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).sub_const 1
    have h2 : HasDerivAt (fun y ↦ Real.exp y + 1) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).add_const 1
    rw [(h1.fun_div h2 (by positivity)).deriv]
    have hnum : Real.exp x * (Real.exp x + 1) - (Real.exp x - 1) * Real.exp x =
        2 * Real.exp x := by ring
    rw [hnum]
    exact div_ne_zero (mul_ne_zero two_ne_zero (Real.exp_ne_zero x)) (by positivity)
  · have hfn : (fun y : ℝ ↦ (Real.exp y - 1) / (Real.exp y + 1)) =
        fun y ↦ (1 * Real.exp (1 * y) + (-1)) / (1 * Real.exp (1 * y) + 1) := by
      ext y
      ring_nf
    rw [hfn, schwarzian_moebius_exp_mul one_ne_zero (by norm_num) hden]
    norm_num

/-- Non-vacuity witness for $S(u) - \frac{1}{2}(u')^2 = 0$: $u(x) = \log(x + 1)$ is $C^3$ and
critical-free on $(-1, \infty)$ and satisfies $S(u)(x) - \frac{1}{2}(u'(x))^2 = 0$. -/
theorem schwarzian_log_add_one_sub_half_deriv_sq :
    ∀ x ∈ Set.Ioi (-1 : ℝ),
      ContDiffAt ℝ 3 (fun y ↦ Real.log (y + 1)) x ∧
      deriv (fun y ↦ Real.log (y + 1)) x ≠ 0 ∧
      schwarzian (fun y ↦ Real.log (y + 1)) x -
        (1 ^ 2 / 2) * deriv (fun y ↦ Real.log (y + 1)) x ^ 2 = 0 := by
  have hu : ∀ x ∈ Set.Ioi (-1 : ℝ), ContDiffAt ℝ 3 (fun y ↦ Real.log (y + 1)) x :=
    fun x (hx : -1 < x) ↦
      (Real.contDiffAt_log.mpr (by linarith)).comp x (by fun_prop)
  have hderiv : ∀ x ∈ Set.Ioi (-1 : ℝ), deriv (fun y ↦ Real.log (y + 1)) x ≠ 0 :=
    fun x (hx : -1 < x) ↦ by
      have h := ((hasDerivAt_id' x).add_const 1).log (by linarith)
      rw [h.deriv]
      exact div_ne_zero one_ne_zero (by linarith)
  have hsol : ∀ x ∈ Set.Ioi (-1 : ℝ),
      schwarzian (fun y ↦ Real.log (y + 1)) x -
        (1 ^ 2 / 2) * deriv (fun y ↦ Real.log (y + 1)) x ^ 2 = 0 := by
    refine (schwarzian_sub_half_sq_mul_deriv_sq_eq_zero_iff isOpen_Ioi isConnected_Ioi
      one_ne_zero hu hderiv).mpr ⟨1, 1, 0, 1, by norm_num, fun x (hx : -1 < x) ↦ ?_⟩
    refine ⟨by simp only [zero_mul, zero_add]; exact one_ne_zero,
      by simp only [one_mul, zero_mul, zero_add, div_one]; linarith, ?_⟩
    have hpos : 0 < (1 * x + 1) / (0 * x + 1) := by
      simp only [one_mul, zero_mul, zero_add, div_one]
      linarith
    rw [abs_of_pos hpos]
    simp only [one_mul, zero_mul, zero_add, div_one, inv_one]
  exact fun x hx ↦ ⟨hu x hx, hderiv x hx, hsol x hx⟩

/-- Non-vacuity witness for $S(u) - \frac{1}{2}(u')^2 = -\frac{1}{2}$: the softplus function
$u(x) = \log(\exp x + 1)$ is $C^3$ and critical-free on $\mathbb{R}$ and satisfies
$S(u)(x) - \frac{1}{2}(u'(x))^2 = -\frac{1}{2}$. -/
theorem schwarzian_log_exp_add_one_sub_half_deriv_sq :
    ∀ x : ℝ,
      ContDiffAt ℝ 3 (fun y ↦ Real.log (Real.exp y + 1)) x ∧
      deriv (fun y ↦ Real.log (Real.exp y + 1)) x ≠ 0 ∧
      schwarzian (fun y ↦ Real.log (Real.exp y + 1)) x -
        (1 ^ 2 / 2) * deriv (fun y ↦ Real.log (Real.exp y + 1)) x ^ 2 = -(1 ^ 2) / 2 := by
  have hu : ∀ x ∈ Set.univ, ContDiffAt ℝ 3 (fun y ↦ Real.log (Real.exp y + 1)) x :=
    fun x _ ↦ (Real.contDiffAt_log.mpr (by positivity)).comp x (by fun_prop)
  have hderiv : ∀ x ∈ Set.univ, deriv (fun y ↦ Real.log (Real.exp y + 1)) x ≠ 0 :=
    fun x _ ↦ by
      have h := ((Real.hasDerivAt_exp x).add_const 1).log (by positivity)
      rw [h.deriv]
      exact div_ne_zero (Real.exp_ne_zero x) (by positivity)
  have hsol : ∀ x ∈ Set.univ,
      schwarzian (fun y ↦ Real.log (Real.exp y + 1)) x -
        (1 ^ 2 / 2) * deriv (fun y ↦ Real.log (Real.exp y + 1)) x ^ 2 = -(1 ^ 2) / 2 := by
    refine (schwarzian_sub_half_sq_mul_deriv_sq_eq_neg_half_sq_iff isOpen_univ isConnected_univ
      one_ne_zero hu hderiv).mpr ⟨1, 1, 0, 1, by norm_num, fun x _ ↦ ?_⟩
    refine ⟨by norm_num, by positivity, ?_⟩
    rw [one_mul, Real.exp_log (by positivity)]
    ring_nf
  exact fun x ↦ ⟨hu x (Set.mem_univ x), hderiv x (Set.mem_univ x), hsol x (Set.mem_univ x)⟩

/-- Connectedness sharpness witness: on the disconnected open set $\{x \in \mathbb{R} : x \ne 0\}$,
the piecewise-affine map $f(x) = x$ ($x > 0$), $f(x) = x + 1$ ($x < 0$) is $C^3$, critical-free,
and satisfies $S(f) = 0$ everywhere on $I$, yet agrees with no single Möbius transformation on
$I$. -/
theorem exists_schwarzian_eq_zero_not_eqOn_moebius_disconnected :
    ∃ (I : Set ℝ) (f : ℝ → ℝ), IsOpen I ∧ (∀ x ∈ I, ContDiffAt ℝ 3 f x) ∧
      (∀ x ∈ I, deriv f x ≠ 0) ∧ (∀ x ∈ I, schwarzian f x = 0) ∧
      ¬ ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
        ∀ x ∈ I, c * x + d ≠ 0 ∧ f x = (a * x + b) / (c * x + d) := by
  let I : Set ℝ := {x : ℝ | x ≠ 0}
  let f : ℝ → ℝ := fun x ↦ if 0 < x then x else x + 1
  have hI : IsOpen I := isOpen_ne
  have h_pos : ∀ {x : ℝ}, 0 < x → f =ᶠ[𝓝 x] id := fun hx ↦
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y (hy : 0 < y) ↦ by simp [f, hy]
  have h_neg : ∀ {x : ℝ}, x < 0 → f =ᶠ[𝓝 x] fun y ↦ y + 1 := fun hx ↦
    Filter.eventually_of_mem (Iio_mem_nhds hx) fun y (hy : y < 0) ↦ by
      simp [f, not_lt_of_gt hy]
  refine ⟨I, f, hI, ?_, ?_, ?_, ?_⟩
  · intro x (hx : x ≠ 0)
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact ((by fun_prop : ContDiffAt ℝ 3 (fun y : ℝ ↦ y + 1) x).congr_of_eventuallyEq
        (h_neg hlt))
    · exact ((contDiffAt_id : ContDiffAt ℝ 3 id x).congr_of_eventuallyEq (h_pos hgt))
  · intro x (hx : x ≠ 0)
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [(h_neg hlt).deriv_eq]
      have h : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x := (hasDerivAt_id x).add_const 1
      rw [h.deriv]
      exact one_ne_zero
    · rw [(h_pos hgt).deriv_eq, deriv_id]
      exact one_ne_zero
  · intro x (hx : x ≠ 0)
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [schwarzian_congr_nhds (h_neg hlt)]
      have h : (fun y : ℝ ↦ y + 1) = fun y ↦ (1 * y + 1) / (0 * y + 1) := by ext y; simp
      rw [h]
      exact schwarzian_moebius (by norm_num)
    · rw [schwarzian_congr_nhds (h_pos hgt), schwarzian_id]
  · rintro ⟨a, b, c, d, hdet, hmoeb⟩
    have heq : ∀ x ∈ ({1, 2, 3} : Set ℝ), c * x ^ 2 + (d - a) * x - b = 0 := fun x hx ↦ by
      have hx_pos : 0 < x := by rcases hx with rfl | rfl | rfl <;> norm_num
      have hxI : x ∈ I := hx_pos.ne'
      obtain ⟨hden, hfx⟩ := hmoeb x hxI
      have hfx' : x = (a * x + b) / (c * x + d) := by simpa [f, hx_pos] using hfx
      rw [eq_div_iff hden] at hfx'
      linarith
    have h1 := heq 1 (by simp)
    have h2 := heq 2 (by simp)
    have h3 := heq 3 (by simp)
    have hc : c = 0 := by linarith
    have hda : d = a := by linarith
    have hb : b = 0 := by linarith
    have hd_ne : d ≠ 0 := by
      intro hd0
      rw [hc, hb, hd0] at hdet
      simp at hdet
    have hm1 := hmoeb (-1) (by norm_num : (-1 : ℝ) ≠ 0)
    have hneg1 : f (-1) = 0 := by simp [f]
    rw [hneg1, hc, hb, hda] at hm1
    have hcontra : (0 : ℝ) = (a * (-1) + 0) / (0 * (-1) + a) := hm1.2
    rw [hda] at hd_ne
    have hval : (a * (-1) + 0) / (0 * (-1) + a) = -1 := by field_simp [hd_ne]; ring
    linarith

end Witnesses

end Dynamics
