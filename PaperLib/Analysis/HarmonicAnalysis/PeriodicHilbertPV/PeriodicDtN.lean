module

public import PaperLib.Analysis.HarmonicAnalysis.PeriodicHilbertPV.PeriodicPower

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Pointwise Periodic Dirichlet-to-Neumann Operator and $C^2$-Conormal Spaces

Pointwise periodic Dirichlet-to-Neumann operator $K_\infty f = -\mathcal{H}(f')$ on
$2\pi$-periodic functions, model evaluations on Fourier modes and singular power kernels, and
$C^2$-conormal little-$o$ spaces at the origin.

## Main declarations

* `PaperLib.MeasureTheory.HasPeriodicDtN`, `PaperLib.MeasureTheory.periodicDtN` (`_def`,
  `periodicDtN_eq`, `unique`, `const`, `zero`, `neg`, `smul`, `add`, `sub`, `congr_ae_deriv`,
  `periodic_periodicDtN`, `neg_arg_of_even`, `neg_arg_of_odd`): pointwise periodic
  Dirichlet-to-Neumann operator.
* `PaperLib.MeasureTheory.hasPeriodicDtN_cos_mul`, `PaperLib.MeasureTheory.periodicDtN_cos_mul`,
  `PaperLib.MeasureTheory.hasPeriodicDtN_sin_mul`, `PaperLib.MeasureTheory.periodicDtN_sin_mul`,
  `PaperLib.MeasureTheory.hasPeriodicDtN_periodicSymmExt_abs_rpow`,
  `PaperLib.MeasureTheory.periodicDtN_periodicSymmExt_abs_rpow`,
  `PaperLib.MeasureTheory.hasPeriodicDtN_periodicSymmExt_abs`,
  `PaperLib.MeasureTheory.periodicDtN_periodicSymmExt_abs`,
  `PaperLib.MeasureTheory.contDiffOn_periodicDtN_periodicSymmExt_sq`: model evaluations of
  $K_\infty$.
* `PaperLib.MeasureTheory.HasConormalOrder` (`_def`, `mono`, `zero`, `neg`, `smul`, `add`, `sub`,
  `neg_arg`, `mul_abs_rpow`, `mul`, `sq`, `contDiffAt_one_of_one_lt`): $C^2$-conormal little-$o$
  remainders at `0`.

## References

* Spencer Locke, Dmitry E. Pelinovsky, *Peaked Stokes waves as solutions of Babenko's equation*,
  arXiv:2410.20452 (2024) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped ContDiff Interval

namespace PaperLib.MeasureTheory

/-! ### 1. Pointwise Periodic Dirichlet-to-Neumann Operator -/

section PeriodicDtN

private lemma deriv_neg_fun (f : ℝ → ℝ) : (deriv fun x ↦ -f x) = fun x ↦ -deriv f x :=
  deriv.neg' (f := f)

private lemma deriv_comp_neg_apply (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun t ↦ f (-t)) x = -deriv f (-x) := by
  by_cases hd : DifferentiableAt ℝ f (-x)
  · have hcomp : HasDerivAt (fun t : ℝ ↦ f (-t)) (deriv f (-x) * (-1)) x :=
      hd.hasDerivAt.comp x (hasDerivAt_id x).neg
    simpa [mul_neg, mul_one] using hcomp.deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun t ↦ f (-t)) x := by
      intro h
      have hneg : DifferentiableAt ℝ (fun s : ℝ ↦ -s) (-x) :=
        (hasDerivAt_id (-x)).neg.differentiableAt
      have h1 : DifferentiableAt ℝ (fun t ↦ f (-t)) (- -x) := by rwa [neg_neg]
      have h' : DifferentiableAt ℝ ((fun t ↦ f (-t)) ∘ fun s ↦ -s) (-x) := h1.comp (-x) hneg
      have heq : ((fun t ↦ f (-t)) ∘ fun s ↦ -s) = f := funext fun t ↦ by simp
      rw [heq] at h'
      exact hd h'
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, neg_zero]

/-- `HasPeriodicDtN f u L` holds when the pointwise `2π`-periodic Dirichlet-to-Neumann operator
$K_\infty f = -\mathcal{H}(f')$ exists at `u` and equals `L`. -/
@[expose] def HasPeriodicDtN (f : ℝ → ℝ) (u L : ℝ) : Prop :=
  HasPeriodicHilbertPV (deriv f) u (-L)

/-- Definitional expansion of `PaperLib.MeasureTheory.HasPeriodicDtN`. -/
theorem hasPeriodicDtN_def (f : ℝ → ℝ) (u L : ℝ) :
    HasPeriodicDtN f u L ↔ HasPeriodicHilbertPV (deriv f) u (-L) := Iff.rfl

/-- Pointwise `2π`-periodic Dirichlet-to-Neumann operator $K_\infty f(u) = -\mathcal{H}(f')(u)$,
acting as $|n|$ on Fourier modes `cos (n * t)` and `sin (n * t)`. -/
@[expose] noncomputable def periodicDtN (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  -periodicHilbertPV (deriv f) u

/-- Definitional expansion of `PaperLib.MeasureTheory.periodicDtN`. -/
theorem periodicDtN_def (f : ℝ → ℝ) (u : ℝ) :
    periodicDtN f u = -periodicHilbertPV (deriv f) u := rfl

/-- If `HasPeriodicDtN f u L`, then `periodicDtN f u = L`. -/
theorem HasPeriodicDtN.periodicDtN_eq {f : ℝ → ℝ} {u L : ℝ} (h : HasPeriodicDtN f u L) :
    periodicDtN f u = L := by
  rw [periodicDtN_def, h.periodicHilbertPV_eq, neg_neg]

/-- Uniqueness of the pointwise periodic Dirichlet-to-Neumann value. -/
theorem HasPeriodicDtN.unique {f : ℝ → ℝ} {u L₁ L₂ : ℝ}
    (h₁ : HasPeriodicDtN f u L₁) (h₂ : HasPeriodicDtN f u L₂) : L₁ = L₂ :=
  neg_inj.mp (h₁.periodicHilbertPV_eq.symm.trans h₂.periodicHilbertPV_eq)

/-- Every constant function has `HasPeriodicDtN (fun _ ↦ c) u 0`. -/
theorem HasPeriodicDtN.const (c u : ℝ) : HasPeriodicDtN (fun _ : ℝ ↦ c) u 0 := by
  rw [hasPeriodicDtN_def, neg_zero, deriv_const']
  exact HasPeriodicHilbertPV.const 0 u

/-- The zero function has `HasPeriodicDtN (fun _ ↦ 0) u 0`. -/
theorem HasPeriodicDtN.zero (u : ℝ) : HasPeriodicDtN (fun _ : ℝ ↦ (0 : ℝ)) u 0 :=
  HasPeriodicDtN.const 0 u

/-- Pointwise evaluation `periodicDtN (fun _ ↦ c) u = 0`. -/
theorem periodicDtN_const (c u : ℝ) : periodicDtN (fun _ : ℝ ↦ c) u = 0 :=
  (HasPeriodicDtN.const c u).periodicDtN_eq

@[simp, grind =] theorem periodicDtN_zero (u : ℝ) : periodicDtN (fun _ : ℝ ↦ (0 : ℝ)) u = 0 :=
  (HasPeriodicDtN.zero u).periodicDtN_eq

private lemma deriv_const_mul_fun (c : ℝ) (f : ℝ → ℝ) :
    (deriv fun x ↦ c * f x) = fun x ↦ c * deriv f x :=
  funext fun _ ↦ deriv_const_mul_field c

/-- Negation of `HasPeriodicDtN`. -/
theorem HasPeriodicDtN.neg {f : ℝ → ℝ} {u L : ℝ} (h : HasPeriodicDtN f u L) :
    HasPeriodicDtN (fun x ↦ -f x) u (-L) := by
  rw [hasPeriodicDtN_def, deriv_neg_fun, neg_neg]
  simpa using HasPeriodicHilbertPV.neg h

/-- Scalar multiplication of `HasPeriodicDtN`. -/
theorem HasPeriodicDtN.smul {f : ℝ → ℝ} {u L : ℝ} (c : ℝ) (h : HasPeriodicDtN f u L) :
    HasPeriodicDtN (fun x ↦ c * f x) u (c * L) := by
  rw [hasPeriodicDtN_def, deriv_const_mul_fun, show -(c * L) = c * (-L) by ring]
  exact HasPeriodicHilbertPV.smul c h

/-- Additivity of `HasPeriodicDtN` when derivatives add pointwise and the excised integrals are
eventually integrable. -/
theorem HasPeriodicDtN.add {f g : ℝ → ℝ} {u L₁ L₂ : ℝ}
    (hf : HasPeriodicDtN f u L₁) (hg : HasPeriodicDtN g u L₂)
    (hderiv : deriv (fun x ↦ f x + g x) = fun x ↦ deriv f x + deriv g x)
    (hf_int : ∀ᶠ η in 𝓝[>] 0,
      IntegrableOn (fun t ↦ deriv f (u + t) * Real.cot (t / 2))
        {t : ℝ | η < |t| ∧ |t| < Real.pi})
    (hg_int : ∀ᶠ η in 𝓝[>] 0,
      IntegrableOn (fun t ↦ deriv g (u + t) * Real.cot (t / 2))
        {t : ℝ | η < |t| ∧ |t| < Real.pi}) :
    HasPeriodicDtN (fun x ↦ f x + g x) u (L₁ + L₂) := by
  rw [hasPeriodicDtN_def, hderiv, show -(L₁ + L₂) = -L₁ + -L₂ by ring]
  exact HasPeriodicHilbertPV.add hf hg hf_int hg_int

/-- Subtractivity of `HasPeriodicDtN` when derivatives subtract pointwise and the excised integrals
are eventually integrable. -/
theorem HasPeriodicDtN.sub {f g : ℝ → ℝ} {u L₁ L₂ : ℝ}
    (hf : HasPeriodicDtN f u L₁) (hg : HasPeriodicDtN g u L₂)
    (hderiv : deriv (fun x ↦ f x - g x) = fun x ↦ deriv f x - deriv g x)
    (hf_int : ∀ᶠ η in 𝓝[>] 0,
      IntegrableOn (fun t ↦ deriv f (u + t) * Real.cot (t / 2))
        {t : ℝ | η < |t| ∧ |t| < Real.pi})
    (hg_int : ∀ᶠ η in 𝓝[>] 0,
      IntegrableOn (fun t ↦ deriv g (u + t) * Real.cot (t / 2))
        {t : ℝ | η < |t| ∧ |t| < Real.pi}) :
    HasPeriodicDtN (fun x ↦ f x - g x) u (L₁ - L₂) := by
  rw [hasPeriodicDtN_def, hderiv, show -(L₁ - L₂) = -L₁ - -L₂ by ring]
  exact HasPeriodicHilbertPV.sub hf hg hf_int hg_int

/-- Congruence of `HasPeriodicDtN` under almost-everywhere equality of derivatives. -/
theorem HasPeriodicDtN.congr_ae_deriv {f g : ℝ → ℝ} {u L : ℝ}
    (hf : HasPeriodicDtN f u L) (hfg : deriv f =ᵐ[volume] deriv g) :
    HasPeriodicDtN g u L :=
  hf.congr_ae hfg

private lemma periodic_deriv_of_periodic {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  have heq : (fun t : ℝ ↦ f (t + T)) = f := funext hf
  have h1 : deriv (fun t : ℝ ↦ f (t + T)) x = deriv f (x + T) := deriv_comp_add_const f T x
  rw [heq] at h1
  exact h1.symm

/-- For a `2π`-periodic function `f`, `periodicDtN f` is `2π`-periodic. -/
theorem periodic_periodicDtN {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (periodicDtN f) (2 * Real.pi) := fun u ↦ by
  simp only [periodicDtN_def, periodic_periodicHilbertPV (periodic_deriv_of_periodic hf) u]

private lemma odd_deriv_of_even {f : ℝ → ℝ} (hf : Function.Even f) :
    Function.Odd (deriv f) := by
  intro x
  have h1 := deriv_comp_neg_apply f x
  have heq : (fun t ↦ f (-t)) = f := funext hf
  rw [heq] at h1
  linarith

private lemma even_deriv_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) :
    Function.Even (deriv f) := by
  intro x
  have h1 := deriv_comp_neg_apply f x
  have heq : (fun t ↦ f (-t)) = fun t ↦ -f t := funext hf
  rw [heq, deriv_neg_fun] at h1
  dsimp only at h1
  linarith

/-- An even function has even periodic Dirichlet-to-Neumann value. -/
theorem HasPeriodicDtN.neg_arg_of_even {f : ℝ → ℝ} (hf : Function.Even f) {u L : ℝ}
    (h : HasPeriodicDtN f u L) : HasPeriodicDtN f (-u) L :=
  HasPeriodicHilbertPV.neg_arg_of_odd (odd_deriv_of_even hf) h

/-- An odd function has odd periodic Dirichlet-to-Neumann value. -/
theorem HasPeriodicDtN.neg_arg_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) {u L : ℝ}
    (h : HasPeriodicDtN f u L) : HasPeriodicDtN f (-u) (-L) := by
  rw [hasPeriodicDtN_def, neg_neg]
  simpa using HasPeriodicHilbertPV.neg_arg_of_even (even_deriv_of_odd hf) h

/-- Action of `HasPeriodicDtN` on cosine modes (`n ≥ 1`):
`HasPeriodicDtN (fun t ↦ Real.cos (n * t)) θ (n * Real.cos (n * θ))`. -/
theorem hasPeriodicDtN_cos_mul {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    HasPeriodicDtN (fun t : ℝ ↦ Real.cos ((n : ℝ) * t)) θ ((n : ℝ) * Real.cos ((n : ℝ) * θ)) := by
  rw [hasPeriodicDtN_def]
  have hd : deriv (fun t : ℝ ↦ Real.cos ((n : ℝ) * t)) =
      fun t : ℝ ↦ (-(n : ℝ)) * Real.sin ((n : ℝ) * t) := funext fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s) ((n : ℝ) * 1) t :=
      (hasDerivAt_id t).const_mul (n : ℝ)
    have h2 := ((Real.hasDerivAt_cos ((n : ℝ) * t)).comp t h1).deriv
    exact h2.trans (by ring)
  rw [hd, show -((n : ℝ) * Real.cos ((n : ℝ) * θ)) = (-(n : ℝ)) * Real.cos ((n : ℝ) * θ) by ring]
  exact (hasPeriodicHilbertPV_sin_mul hn θ).smul (-(n : ℝ))

/-- Pointwise evaluation `periodicDtN (fun t ↦ Real.cos (n * t)) θ = n * Real.cos (n * θ)`. -/
theorem periodicDtN_cos_mul {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    periodicDtN (fun t : ℝ ↦ Real.cos ((n : ℝ) * t)) θ = (n : ℝ) * Real.cos ((n : ℝ) * θ) :=
  (hasPeriodicDtN_cos_mul hn θ).periodicDtN_eq

/-- Action of `HasPeriodicDtN` on sine modes (`n ≥ 1`):
`HasPeriodicDtN (fun t ↦ Real.sin (n * t)) θ (n * Real.sin (n * θ))`. -/
theorem hasPeriodicDtN_sin_mul {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    HasPeriodicDtN (fun t : ℝ ↦ Real.sin ((n : ℝ) * t)) θ ((n : ℝ) * Real.sin ((n : ℝ) * θ)) := by
  rw [hasPeriodicDtN_def]
  have hd : deriv (fun t : ℝ ↦ Real.sin ((n : ℝ) * t)) =
      fun t : ℝ ↦ (n : ℝ) * Real.cos ((n : ℝ) * t) := funext fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s) ((n : ℝ) * 1) t :=
      (hasDerivAt_id t).const_mul (n : ℝ)
    have h2 := ((Real.hasDerivAt_sin ((n : ℝ) * t)).comp t h1).deriv
    exact h2.trans (by ring)
  rw [hd, show -((n : ℝ) * Real.sin ((n : ℝ) * θ)) = (n : ℝ) * (-Real.sin ((n : ℝ) * θ)) by ring]
  exact (hasPeriodicHilbertPV_cos_mul hn θ).smul (n : ℝ)

/-- Pointwise evaluation `periodicDtN (fun t ↦ Real.sin (n * t)) θ = n * Real.sin (n * θ)`. -/
theorem periodicDtN_sin_mul {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    periodicDtN (fun t : ℝ ↦ Real.sin ((n : ℝ) * t)) θ = (n : ℝ) * Real.sin ((n : ℝ) * θ) :=
  (hasPeriodicDtN_sin_mul hn θ).periodicDtN_eq

private lemma hasDerivAt_abs_rpow {α y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ α) (α * |y| ^ (α - 1) * Real.sign y) y := by
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hev : (fun x : ℝ ↦ |x| ^ α) =ᶠ[𝓝 y] fun x : ℝ ↦ (-x) ^ α :=
      Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun x (hx : x < 0) ↦ by
        dsimp only; rw [abs_of_neg hx]
    have hd : HasDerivAt (fun x : ℝ ↦ (-x) ^ α) (α * (-y) ^ (α - 1) * (-1)) y :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hlt).ne')).comp y ((hasDerivAt_id y).neg)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    simp [abs_of_neg hlt, Real.sign_of_neg hlt]
  · have hev : (fun x : ℝ ↦ |x| ^ α) =ᶠ[𝓝 y] fun x : ℝ ↦ x ^ α :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun x (hx : 0 < x) ↦ by
        dsimp only; rw [abs_of_pos hx]
    refine ((Real.hasDerivAt_rpow_const (Or.inl hgt.ne')).congr_of_eventuallyEq hev).congr_deriv ?_
    simp [abs_of_pos hgt, Real.sign_of_pos hgt]

private lemma deriv_periodicSymmExt_abs_rpow_ae {α : ℝ} :
    deriv (periodicSymmExt fun y : ℝ ↦ |y| ^ α) =ᵐ[volume]
      fun x : ℝ ↦ α * periodicSymmExt (fun y : ℝ ↦ |y| ^ (α - 1) * Real.sign y) x := by
  have hae1 : deriv (periodicSymmExt fun y : ℝ ↦ |y| ^ α) =ᵐ[volume]
      periodicSymmExt (fun y : ℝ ↦ α * (|y| ^ (α - 1) * Real.sign y)) := by
    refine ae_eq_periodicSymmExt_of_periodic
      (periodic_deriv_of_periodic (periodic_periodicSymmExt fun y : ℝ ↦ |y| ^ α)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
      with y hy hy0
    have hev : periodicSymmExt (fun z : ℝ ↦ |z| ^ α) =ᶠ[𝓝 y] fun z : ℝ ↦ |z| ^ α :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hy) fun z hz ↦ periodicSymmExt_of_mem_Ioo hz
    rw [(hasDerivAt_abs_rpow hy0 |>.congr_of_eventuallyEq hev).deriv]; ring
  refine hae1.mono fun x hx ↦ ?_
  rw [hx]
  simp only [periodicSymmExt_def]
  split_ifs <;> ring

/-- Singular-integral evaluation of `HasPeriodicDtN` on `periodicSymmExt (fun y ↦ |y| ^ α)`
for `α ∈ (0, 3) \ {1}` and nonzero `u ∈ (-π, π)`. -/
theorem hasPeriodicDtN_periodicSymmExt_abs_rpow {α u : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 3) (hα1 : α ≠ 1) (hu : u ∈ Ioo (-Real.pi) Real.pi) (hu0 : u ≠ 0) :
    HasPeriodicDtN (periodicSymmExt fun y : ℝ ↦ |y| ^ α) u
      (-α * Real.tan (Real.pi * α / 2) * |u| ^ (α - 1) - α * periodicOddPowerRem α u) := by
  rw [hasPeriodicDtN_def]
  have hbase := (hasPeriodicHilbertPV_periodicSymmExt_abs_rpow_sign hα hα1 hu hu0).smul α
  have hL : -(-α * Real.tan (Real.pi * α / 2) * |u| ^ (α - 1) - α * periodicOddPowerRem α u) =
      α * (Real.tan (Real.pi * α / 2) * |u| ^ (α - 1) + periodicOddPowerRem α u) := by ring
  rw [hL]
  exact hbase.congr_ae deriv_periodicSymmExt_abs_rpow_ae.symm

/-- Pointwise evaluation of `periodicDtN (periodicSymmExt fun y ↦ |y| ^ α)` for `α ∈ (0, 3) \ {1}`
and nonzero `u ∈ (-π, π)`. -/
theorem periodicDtN_periodicSymmExt_abs_rpow {α u : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 3) (hα1 : α ≠ 1) (hu : u ∈ Ioo (-Real.pi) Real.pi) (hu0 : u ≠ 0) :
    periodicDtN (periodicSymmExt fun y : ℝ ↦ |y| ^ α) u =
      -α * Real.tan (Real.pi * α / 2) * |u| ^ (α - 1) - α * periodicOddPowerRem α u :=
  (hasPeriodicDtN_periodicSymmExt_abs_rpow hα hα1 hu hu0).periodicDtN_eq

/-- Singular-integral evaluation of `HasPeriodicDtN` on `periodicSymmExt abs` at nonzero
`u ∈ (-π, π)`. -/
theorem hasPeriodicDtN_periodicSymmExt_abs {u : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi) (hu0 : u ≠ 0) :
    HasPeriodicDtN (periodicSymmExt abs) u ((2 / Real.pi) * Real.log |u| - periodicSignRem u) := by
  rw [hasPeriodicDtN_def]
  have hae : deriv (periodicSymmExt abs) =ᵐ[volume] periodicSymmExt Real.sign := by
    refine ae_eq_periodicSymmExt_of_periodic
      (periodic_deriv_of_periodic (periodic_periodicSymmExt abs)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
      with y hy hy0
    have hev : periodicSymmExt abs =ᶠ[𝓝 y] abs :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hy) fun z hz ↦ periodicSymmExt_of_mem_Ioo hz
    have hd : HasDerivAt abs (Real.sign y) y := by
      simpa using (hasDerivAt_abs_rpow (α := 1) hy0)
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hbase := hasPeriodicHilbertPV_periodicSymmExt_sign hu hu0
  have hL : -((2 / Real.pi) * Real.log |u| - periodicSignRem u) =
      -(2 / Real.pi) * Real.log |u| + periodicSignRem u := by ring
  rw [hL]
  exact hbase.congr_ae hae.symm

/-- Pointwise evaluation of `periodicDtN (periodicSymmExt abs)` at nonzero `u ∈ (-π, π)`. -/
theorem periodicDtN_periodicSymmExt_abs {u : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi) (hu0 : u ≠ 0) :
    periodicDtN (periodicSymmExt abs) u = (2 / Real.pi) * Real.log |u| - periodicSignRem u :=
  (hasPeriodicDtN_periodicSymmExt_abs hu hu0).periodicDtN_eq

/-- Smoothness of `periodicDtN` applied to `periodicSymmExt (fun y : ℝ ↦ y ^ 2)` across all of
`(-π, π)` (including at `u = 0`). -/
theorem contDiffOn_periodicDtN_periodicSymmExt_sq :
    ∃ F : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-Real.pi) Real.pi) ∧
      ∀ u ∈ Ioo (-Real.pi) Real.pi, HasPeriodicDtN (periodicSymmExt fun y : ℝ ↦ y ^ 2) u (F u) := by
  have hrem2 : ContDiffOn ℝ (⊤ : ℕ∞) (periodicOddPowerRem 2) (Ioo (-Real.pi) Real.pi) :=
    contDiffOn_periodicOddPowerRem (α := 2) ⟨by norm_num, by norm_num⟩ (by norm_num)
  refine ⟨fun u ↦ -2 * periodicOddPowerRem 2 u,
    (contDiffOn_const (c := (-2 : ℝ))).mul hrem2, fun u hu ↦ ?_⟩
  have hsq_eq : (fun y : ℝ ↦ y ^ 2) = fun y : ℝ ↦ |y| ^ (2 : ℝ) :=
    funext fun y ↦ by rw [← sq_abs, Real.rpow_two]
  rw [hsq_eq, hasPeriodicDtN_def]
  have hd_ae : deriv (periodicSymmExt fun y : ℝ ↦ |y| ^ (2 : ℝ)) =ᵐ[volume]
      fun x : ℝ ↦ 2 * periodicSymmExt (fun y : ℝ ↦ |y| ^ ((2 : ℝ) - 1) * Real.sign y) x :=
    deriv_periodicSymmExt_abs_rpow_ae
  have h0 : HasPeriodicHilbertPV (periodicSymmExt fun y : ℝ ↦ |y| ^ ((2 : ℝ) - 1) * Real.sign y)
      u (periodicOddPowerRem 2 u) := by
    have hfun2 : (fun y : ℝ ↦ |y| ^ ((2 : ℝ) - 1) * Real.sign y) = fun y ↦ y := funext fun y ↦ by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      rcases lt_trichotomy y 0 with hy | rfl | hy
      · simp [abs_of_neg hy, Real.sign_of_neg hy]
      · simp
      · simp [abs_of_pos hy, Real.sign_of_pos hy]
    have hfun2_ext :
        periodicSymmExt (fun y : ℝ ↦ |y| ^ ((2 : ℝ) - 1) * Real.sign y) =
          periodicSymmExt (fun y : ℝ ↦ y) := by rw [hfun2]
    rw [hfun2_ext]
    rw [hasPeriodicHilbertPV_iff_hasCauchyPV (periodic_periodicSymmExt (fun y : ℝ ↦ y))
      (integrableOn_periodicSymmExt_Ioo_iff.mpr
        (continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)) hu,
      periodicHilbertCorrection_periodicSymmExt]
    have hval : Real.pi * (periodicOddPowerRem 2 u - periodicHilbertCorrection (fun y ↦ y) u) =
        2 * Real.pi + u * Real.log ((Real.pi - u) / (Real.pi + u)) := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num] at hfun2
      rw [periodicOddPowerRem_def, show (2 : ℝ) - 1 = 1 by norm_num, hfun2,
        Real.log_div (by linarith [hu.2]) (by linarith [hu.1])]
      simp only [show ¬((2 : ℝ) < 1) by norm_num, show ¬((2 : ℝ) < 2) by norm_num, ↓reduceIte]
      field_simp [Real.pi_ne_zero]; ring
    rw [hval]
    exact (hasCauchyPV_id_div_sub_Ioo hu).congr_ae (Eventually.of_forall fun y ↦ by
      by_cases hy : y ∈ Ioo (-Real.pi) Real.pi <;> simp [hy])
  have h2 := h0.smul 2
  have hL : -(-2 * periodicOddPowerRem 2 u) = 2 * periodicOddPowerRem 2 u := by ring
  rw [hL]
  exact h2.congr_ae hd_ae.symm

end PeriodicDtN

/-! ### 2. $C^2$-Conormal Little-$o$ Remainders at the Origin -/

section ConormalOrder

/-- `HasConormalOrder R α` holds when `R` is $C^2$ on a punctured neighborhood `(-δ, δ) \ {0}` of
`0` with punctured-neighborhood asymptotics `R(u) = o(|u| ^ α)`, `R'(u) = o(|u| ^ (α - 1))`, and
`R''(u) = o(|u| ^ (α - 2))` as `u → 0` (`u ≠ 0`). -/
@[expose] def HasConormalOrder (R : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ δ > 0, ContDiffOn ℝ 2 R (Ioo (-δ) δ \ {0}) ∧
    (R =o[𝓝[≠] 0] fun u ↦ |u| ^ α) ∧
    (deriv R =o[𝓝[≠] 0] fun u ↦ |u| ^ (α - 1)) ∧
    (deriv (deriv R) =o[𝓝[≠] 0] fun u ↦ |u| ^ (α - 2))

/-- Definitional expansion of `PaperLib.MeasureTheory.HasConormalOrder`. -/
theorem hasConormalOrder_def (R : ℝ → ℝ) (α : ℝ) :
    HasConormalOrder R α ↔
      ∃ δ > 0, ContDiffOn ℝ 2 R (Ioo (-δ) δ \ {0}) ∧
        (R =o[𝓝[≠] 0] fun u ↦ |u| ^ α) ∧
        (deriv R =o[𝓝[≠] 0] fun u ↦ |u| ^ (α - 1)) ∧
        (deriv (deriv R) =o[𝓝[≠] 0] fun u ↦ |u| ^ (α - 2)) := Iff.rfl

private lemma mem_nhdsNE_Ioo_sdiff_zero {δ : ℝ} (hδ : 0 < δ) :
    Ioo (-δ) δ \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
  Filter.inter_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩))
    self_mem_nhdsWithin

private lemma abs_rpow_isBigO_of_le {p q : ℝ} (hpq : p ≤ q) :
    (fun u : ℝ ↦ |u| ^ q) =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ p := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [mem_nhdsNE_Ioo_sdiff_zero zero_lt_one] with u hu
  have hu0 : 0 < |u| := abs_pos.mpr hu.2
  have hu1 : |u| ≤ 1 := by
    have hlt : |u| < 1 := abs_lt.mpr hu.1
    exact hlt.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu0.le _),
    abs_of_nonneg (Real.rpow_nonneg hu0.le _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hpq

/-- Monotonicity of `HasConormalOrder` in the order exponent: smaller order `α₁ ≤ α₂` is a weaker
condition (`HasConormalOrder R α₂ → HasConormalOrder R α₁`). -/
theorem HasConormalOrder.mono {R : ℝ → ℝ} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (h : HasConormalOrder R α₂) : HasConormalOrder R α₁ := by
  rcases h with ⟨δ, hδ, hc, ho0, ho1, ho2⟩
  exact ⟨δ, hδ, hc,
    ho0.trans_isBigO (abs_rpow_isBigO_of_le hα),
    ho1.trans_isBigO (abs_rpow_isBigO_of_le (by linarith)),
    ho2.trans_isBigO (abs_rpow_isBigO_of_le (by linarith))⟩

/-- The zero function has `HasConormalOrder (fun _ ↦ 0) α` for every `α : ℝ`. -/
theorem HasConormalOrder.zero (α : ℝ) : HasConormalOrder (fun _ : ℝ ↦ (0 : ℝ)) α :=
  ⟨1, zero_lt_one, contDiffOn_const, isLittleO_zero _ _,
    by rw [deriv_const']; exact isLittleO_zero _ _,
    by simp only [deriv_const']; exact isLittleO_zero _ _⟩

/-- Negation preserves `HasConormalOrder`. -/
theorem HasConormalOrder.neg {R : ℝ → ℝ} {α : ℝ} (h : HasConormalOrder R α) :
    HasConormalOrder (fun u ↦ -R u) α := by
  rcases h with ⟨δ, hδ, hc, ho0, ho1, ho2⟩
  refine ⟨δ, hδ, hc.neg, ho0.neg_left, ?_, ?_⟩
  · rw [deriv_neg_fun]; exact ho1.neg_left
  · rw [deriv_neg_fun, deriv_neg_fun]; exact ho2.neg_left

/-- Scalar multiplication preserves `HasConormalOrder`. -/
theorem HasConormalOrder.smul {R : ℝ → ℝ} {α : ℝ} (c : ℝ) (h : HasConormalOrder R α) :
    HasConormalOrder (fun u ↦ c * R u) α := by
  rcases h with ⟨δ, hδ, hc, ho0, ho1, ho2⟩
  refine ⟨δ, hδ, contDiffOn_const.mul hc, ho0.const_mul_left c, ?_, ?_⟩
  · rw [deriv_const_mul_fun]; exact ho1.const_mul_left c
  · rw [deriv_const_mul_fun, deriv_const_mul_fun]; exact ho2.const_mul_left c

private lemma contDiffOn_two_deriv_props {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hc : ContDiffOn ℝ 2 f U) :
    DifferentiableOn ℝ f U ∧ DifferentiableOn ℝ (deriv f) U ∧ ContDiffOn ℝ 1 (deriv f) U := by
  have hd1 : ContDiffOn ℝ ((1 : ℕ) + 1) f U := hc
  obtain ⟨hdf, hcd1⟩ := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hU).mp hd1
  have hcd1' : ContDiffOn ℝ 1 (deriv f) U := by simpa using hcd1
  have hddf : DifferentiableOn ℝ (deriv f) U := hcd1'.differentiableOn one_ne_zero
  exact ⟨hdf, hddf, hcd1'⟩

private lemma isOpen_Ioo_sdiff_zero (δ : ℝ) : IsOpen (Ioo (-δ) δ \ {0}) :=
  isOpen_Ioo.sdiff isClosed_singleton

/-- Sum of two conormal remainders of order `α` has conormal order `α`. -/
theorem HasConormalOrder.add {R₁ R₂ : ℝ → ℝ} {α : ℝ}
    (h₁ : HasConormalOrder R₁ α) (h₂ : HasConormalOrder R₂ α) :
    HasConormalOrder (fun u ↦ R₁ u + R₂ u) α := by
  rcases h₁ with ⟨δ₁, hδ₁, hc₁, ho₁0, ho₁1, ho₁2⟩
  rcases h₂ with ⟨δ₂, hδ₂, hc₂, ho₂0, ho₂1, ho₂2⟩
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set U := Ioo (-δ) δ \ {0}
  have hU : IsOpen U := isOpen_Ioo_sdiff_zero δ
  have hsub₁ : U ⊆ Ioo (-δ₁) δ₁ \ {0} :=
    sdiff_subset_sdiff_left (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have hsub₂ : U ⊆ Ioo (-δ₂) δ₂ \ {0} :=
    sdiff_subset_sdiff_left (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  obtain ⟨hd₁, hdd₁, _⟩ := contDiffOn_two_deriv_props hU (hc₁.mono hsub₁)
  obtain ⟨hd₂, hdd₂, _⟩ := contDiffOn_two_deriv_props hU (hc₂.mono hsub₂)
  have hU_mem : U ∈ 𝓝[≠] (0 : ℝ) := mem_nhdsNE_Ioo_sdiff_zero hδ
  have heq1 : deriv (fun u ↦ R₁ u + R₂ u) =ᶠ[𝓝[≠] 0] fun u ↦ deriv R₁ u + deriv R₂ u := by
    filter_upwards [hU_mem] with u hu
    change deriv (R₁ + R₂) u = _
    exact deriv_add (hd₁.differentiableAt (hU.mem_nhds hu)) (hd₂.differentiableAt (hU.mem_nhds hu))
  have heq2 : deriv (deriv (fun u ↦ R₁ u + R₂ u)) =ᶠ[𝓝[≠] 0]
      fun u ↦ deriv (deriv R₁) u + deriv (deriv R₂) u := by
    filter_upwards [hU_mem] with u hu
    have hloc : deriv (fun x ↦ R₁ x + R₂ x) =ᶠ[𝓝 u] fun x ↦ deriv R₁ x + deriv R₂ x :=
      Filter.Eventually.mono (hU.mem_nhds hu) fun x hx ↦ by
        change deriv (R₁ + R₂) x = _
        exact deriv_add (hd₁.differentiableAt (hU.mem_nhds hx))
          (hd₂.differentiableAt (hU.mem_nhds hx))
    rw [hloc.deriv_eq]
    change deriv (deriv R₁ + deriv R₂) u = _
    exact deriv_add (hdd₁.differentiableAt (hU.mem_nhds hu))
      (hdd₂.differentiableAt (hU.mem_nhds hu))
  exact ⟨δ, hδ, (hc₁.mono hsub₁).add (hc₂.mono hsub₂), ho₁0.add ho₂0,
    (ho₁1.add ho₂1).congr' heq1.symm EventuallyEq.rfl,
    (ho₁2.add ho₂2).congr' heq2.symm EventuallyEq.rfl⟩

/-- Difference of two conormal remainders of order `α` has conormal order `α`. -/
theorem HasConormalOrder.sub {R₁ R₂ : ℝ → ℝ} {α : ℝ}
    (h₁ : HasConormalOrder R₁ α) (h₂ : HasConormalOrder R₂ α) :
    HasConormalOrder (fun u ↦ R₁ u - R₂ u) α := by
  have heq : (fun u ↦ R₁ u - R₂ u) = fun u ↦ R₁ u + (-R₂ u) := funext fun u ↦ sub_eq_add_neg _ _
  rw [heq]
  exact h₁.add h₂.neg

private lemma isLittleO_comp_neg {f g : ℝ → ℝ} (h : f =o[𝓝[≠] (0 : ℝ)] g) :
    (fun u ↦ f (-u)) =o[𝓝[≠] (0 : ℝ)] fun u ↦ g (-u) := by
  have ht : Tendsto (fun u : ℝ ↦ -u) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans
      (by simp), Eventually.mono self_mem_nhdsWithin fun u hu ↦ neg_ne_zero.mpr hu⟩
  exact h.comp_tendsto ht

/-- Argument reflection `u ↦ R (-u)` preserves `HasConormalOrder`. -/
theorem HasConormalOrder.neg_arg {R : ℝ → ℝ} {α : ℝ} (h : HasConormalOrder R α) :
    HasConormalOrder (fun u ↦ R (-u)) α := by
  rcases h with ⟨δ, hδ, hc, ho0, ho1, ho2⟩
  have hmaps : MapsTo (fun u : ℝ ↦ -u) (Ioo (-δ) δ \ {0}) (Ioo (-δ) δ \ {0}) := fun u hu ↦
    ⟨⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩, neg_ne_zero.mpr hu.2⟩
  have hd1 : deriv (fun u ↦ R (-u)) = fun u ↦ -deriv R (-u) :=
    funext fun u ↦ deriv_comp_neg_apply R u
  have hd2 : deriv (deriv (fun u ↦ R (-u))) = fun u ↦ deriv (deriv R) (-u) := funext fun u ↦ by
    rw [hd1, deriv_neg_fun]
    dsimp only
    rw [deriv_comp_neg_apply]
    ring
  have habs_p : ∀ p : ℝ, (fun u : ℝ ↦ |-u| ^ p) = fun u : ℝ ↦ |u| ^ p :=
    fun p ↦ funext fun u ↦ by rw [abs_neg]
  refine ⟨δ, hδ, hc.comp contDiff_neg.contDiffOn hmaps, ?_, ?_, ?_⟩
  · simpa [habs_p α] using isLittleO_comp_neg ho0
  · rw [hd1]
    simpa [habs_p (α - 1)] using (isLittleO_comp_neg ho1).neg_left
  · rw [hd2]
    simpa [habs_p (α - 2)] using isLittleO_comp_neg ho2

private lemma contDiffAt_abs_rpow {β u : ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ |x| ^ β) u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hev : (fun x : ℝ ↦ |x| ^ β) =ᶠ[𝓝 u] fun x : ℝ ↦ (-x) ^ β :=
      Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun x (hx : x < 0) ↦ by
        dsimp only; rw [abs_of_neg hx]
    exact ((Real.contDiffAt_rpow_const_of_ne (neg_pos.mpr hlt).ne').comp u
      contDiff_neg.contDiffAt).congr_of_eventuallyEq hev
  · have hev : (fun x : ℝ ↦ |x| ^ β) =ᶠ[𝓝 u] fun x : ℝ ↦ x ^ β :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun x (hx : 0 < x) ↦ by
        dsimp only; rw [abs_of_pos hx]
    exact (Real.contDiffAt_rpow_const_of_ne hgt.ne').congr_of_eventuallyEq hev

private lemma deriv_abs_rpow_of_ne {β u : ℝ} (hu : u ≠ 0) :
    deriv (fun x : ℝ ↦ |x| ^ β) u = β * |u| ^ (β - 1) * Real.sign u :=
  (hasDerivAt_abs_rpow hu).deriv

private lemma deriv_deriv_abs_rpow_of_ne {β u : ℝ} (hu : u ≠ 0) :
    deriv (deriv (fun x : ℝ ↦ |x| ^ β)) u = β * (β - 1) * |u| ^ (β - 2) := by
  have hev : deriv (fun x : ℝ ↦ |x| ^ β) =ᶠ[𝓝 u] fun x : ℝ ↦ β * |x| ^ (β - 1) * Real.sign x :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hu) fun x hx ↦ deriv_abs_rpow_of_ne hx
  rw [hev.deriv_eq]
  have hsgn_const : (fun x : ℝ ↦ β * |x| ^ (β - 1) * Real.sign x) =ᶠ[𝓝 u]
      fun x : ℝ ↦ (β * Real.sign u) * |x| ^ (β - 1) := by
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · exact Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun x (hx : x < 0) ↦ by
        dsimp only; simp [Real.sign_of_neg hx, Real.sign_of_neg hlt]
    · exact Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun x (hx : 0 < x) ↦ by
        dsimp only; simp [Real.sign_of_pos hx, Real.sign_of_pos hgt]
  rw [hsgn_const.deriv_eq]
  have hd := ((hasDerivAt_abs_rpow (α := β - 1) hu).const_mul (β * Real.sign u)).deriv
  rw [hd, show β - 1 - 1 = β - 2 by ring]
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · simp [Real.sign_of_neg hlt]; ring
  · simp [Real.sign_of_pos hgt]; ring

private lemma hasConormalOrder_mul_of_isBigO {f g : ℝ → ℝ} {α β δ : ℝ} (hδ : 0 < δ)
    (hcf : ContDiffOn ℝ 2 f (Ioo (-δ) δ \ {0})) (hcg : ContDiffOn ℝ 2 g (Ioo (-δ) δ \ {0}))
    (hf0 : f =O[𝓝[≠] 0] fun u ↦ |u| ^ β)
    (hf1 : deriv f =O[𝓝[≠] 0] fun u ↦ |u| ^ (β - 1))
    (hf2 : deriv (deriv f) =O[𝓝[≠] 0] fun u ↦ |u| ^ (β - 2))
    (hg0 : g =o[𝓝[≠] 0] fun u ↦ |u| ^ α)
    (hg1 : deriv g =o[𝓝[≠] 0] fun u ↦ |u| ^ (α - 1))
    (hg2 : deriv (deriv g) =o[𝓝[≠] 0] fun u ↦ |u| ^ (α - 2)) :
    HasConormalOrder (fun u ↦ f u * g u) (α + β) := by
  set U := Ioo (-δ) δ \ {0}
  have hU : IsOpen U := isOpen_Ioo_sdiff_zero δ
  obtain ⟨hdf, hddf, _⟩ := contDiffOn_two_deriv_props hU hcf
  obtain ⟨hdg, hddg, _⟩ := contDiffOn_two_deriv_props hU hcg
  have hU_mem : U ∈ 𝓝[≠] (0 : ℝ) := mem_nhdsNE_Ioo_sdiff_zero hδ
  have heq1 : deriv (fun u ↦ f u * g u) =ᶠ[𝓝[≠] 0] fun u ↦ deriv f u * g u + f u * deriv g u := by
    filter_upwards [hU_mem] with u hu
    change deriv (f * g) u = _
    exact deriv_mul (hdf.differentiableAt (hU.mem_nhds hu)) (hdg.differentiableAt (hU.mem_nhds hu))
  have heq2 : deriv (deriv (fun u ↦ f u * g u)) =ᶠ[𝓝[≠] 0]
      fun u ↦ deriv (deriv f) u * g u + 2 * (deriv f u * deriv g u) + f u * deriv (deriv g) u := by
    filter_upwards [hU_mem] with u hu
    have hloc : deriv (fun x ↦ f x * g x) =ᶠ[𝓝 u] fun x ↦ deriv f x * g x + f x * deriv g x :=
      Filter.Eventually.mono (hU.mem_nhds hu) fun x hx ↦ by
        change deriv (f * g) x = _
        exact deriv_mul (hdf.differentiableAt (hU.mem_nhds hx))
          (hdg.differentiableAt (hU.mem_nhds hx))
    rw [hloc.deriv_eq]
    change deriv (deriv f * g + f * deriv g) u = _
    rw [deriv_add
        ((hddf.differentiableAt (hU.mem_nhds hu)).mul (hdg.differentiableAt (hU.mem_nhds hu)))
        ((hdf.differentiableAt (hU.mem_nhds hu)).mul (hddg.differentiableAt (hU.mem_nhds hu))),
      deriv_mul (hddf.differentiableAt (hU.mem_nhds hu)) (hdg.differentiableAt (hU.mem_nhds hu)),
      deriv_mul (hdf.differentiableAt (hU.mem_nhds hu)) (hddg.differentiableAt (hU.mem_nhds hu))]
    ring
  have hp_eq : ∀ p q : ℝ, (fun u : ℝ ↦ |u| ^ p * |u| ^ q) =ᶠ[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (p + q) := by
    intro p q
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
    rw [← Real.rpow_add (abs_pos.mpr hu)]
  refine ⟨δ, hδ, hcf.mul hcg, ?_, ?_, ?_⟩
  · exact (hf0.mul_isLittleO hg0).congr' EventuallyEq.rfl
      ((hp_eq β α).mono fun _ h ↦ by rw [h, add_comm])
  · refine ((hf1.mul_isLittleO hg0).congr' EventuallyEq.rfl
        ((hp_eq (β - 1) α).mono fun _ h ↦
          by rw [h, show β - 1 + α = α + β - 1 by ring]) |>.add
      ((hf0.mul_isLittleO hg1).congr' EventuallyEq.rfl
        ((hp_eq β (α - 1)).mono fun _ h ↦
          by rw [h, show β + (α - 1) = α + β - 1 by ring]))).congr'
      heq1.symm EventuallyEq.rfl
  · have ht1 := (hf2.mul_isLittleO hg0).congr' EventuallyEq.rfl
      ((hp_eq (β - 2) α).mono fun _ h ↦ by rw [h, show β - 2 + α = α + β - 2 by ring])
    have ht2 := ((hf1.mul_isLittleO hg1).congr' EventuallyEq.rfl
      ((hp_eq (β - 1) (α - 1)).mono fun _ h ↦
        by rw [h, show β - 1 + (α - 1) = α + β - 2 by ring])).const_mul_left 2
    have ht3 := (hf0.mul_isLittleO hg2).congr' EventuallyEq.rfl
      ((hp_eq β (α - 2)).mono fun _ h ↦ by rw [h, show β + (α - 2) = α + β - 2 by ring])
    exact ((ht1.add ht2).add ht3).congr' heq2.symm EventuallyEq.rfl

/-- Multiplying by `|u| ^ β` shifts conormal order from `α` to `α + β`. -/
theorem HasConormalOrder.mul_abs_rpow {R : ℝ → ℝ} {α : ℝ} (β : ℝ)
    (h : HasConormalOrder R α) : HasConormalOrder (fun u ↦ |u| ^ β * R u) (α + β) := by
  rcases h with ⟨δ, hδ, hc, ho0, ho1, ho2⟩
  have hw_cd : ContDiffOn ℝ 2 (fun u : ℝ ↦ |u| ^ β) (Ioo (-δ) δ \ {0}) :=
    fun _ hu ↦ ((contDiffAt_abs_rpow hu.2).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  have hw1 : deriv (fun u : ℝ ↦ |u| ^ β) =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (β - 1) := by
    refine (IsBigO.of_bound |β| (Eventually.of_forall fun u ↦ ?_)).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun u hu ↦ (deriv_abs_rpow_of_ne hu).symm)
      EventuallyEq.rfl
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
    calc |β| * |u| ^ (β - 1) * |Real.sign u|
        ≤ |β| * |u| ^ (β - 1) * 1 := by
          gcongr; rcases Real.sign_apply_eq u with h | h | h <;> rw [h] <;> norm_num
      _ = |β| * |u| ^ (β - 1) := mul_one _
  have hw2 : deriv (deriv (fun u : ℝ ↦ |u| ^ β)) =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (β - 2) := by
    refine (IsBigO.of_bound |β * (β - 1)| (Eventually.of_forall fun u ↦ ?_)).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun u hu ↦ (deriv_deriv_abs_rpow_of_ne hu).symm)
      EventuallyEq.rfl
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
  exact hasConormalOrder_mul_of_isBigO hδ hw_cd hc (isBigO_refl _ _) hw1 hw2 ho0 ho1 ho2

/-- Product of two conormal remainders of orders `α₁` and `α₂` has conormal order `α₁ + α₂`. -/
theorem HasConormalOrder.mul {R₁ R₂ : ℝ → ℝ} {α₁ α₂ : ℝ}
    (h₁ : HasConormalOrder R₁ α₁) (h₂ : HasConormalOrder R₂ α₂) :
    HasConormalOrder (fun u ↦ R₁ u * R₂ u) (α₁ + α₂) := by
  rcases h₁ with ⟨δ₁, hδ₁, hc₁, ho₁0, ho₁1, ho₁2⟩
  rcases h₂ with ⟨δ₂, hδ₂, hc₂, ho₂0, ho₂1, ho₂2⟩
  set δ := min δ₁ δ₂
  have hsub₁ : Ioo (-δ) δ \ {0} ⊆ Ioo (-δ₁) δ₁ \ {0} :=
    sdiff_subset_sdiff_left (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have hsub₂ : Ioo (-δ) δ \ {0} ⊆ Ioo (-δ₂) δ₂ \ {0} :=
    sdiff_subset_sdiff_left (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  have hmul := hasConormalOrder_mul_of_isBigO (lt_min hδ₁ hδ₂) (hc₁.mono hsub₁) (hc₂.mono hsub₂)
    ho₁0.isBigO ho₁1.isBigO ho₁2.isBigO ho₂0 ho₂1 ho₂2
  rwa [add_comm α₂ α₁] at hmul

/-- Square of a conormal remainder of order `α` has conormal order `2 * α`. -/
theorem HasConormalOrder.sq {R : ℝ → ℝ} {α : ℝ} (h : HasConormalOrder R α) :
    HasConormalOrder (fun u ↦ R u ^ 2) (2 * α) := by
  have heq : (fun u ↦ R u ^ 2) = fun u ↦ R u * R u := funext fun u ↦ _root_.sq (R u)
  rw [heq, two_mul]
  exact h.mul h

private lemma tendsto_abs_rpow_nhdsNE_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun u : ℝ ↦ |u| ^ p) (𝓝[≠] 0) (𝓝 0) := by
  have hcont : Tendsto (fun u : ℝ ↦ |u| ^ p) (𝓝 (0 : ℝ)) (𝓝 (|0| ^ p)) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).continuousAt.tendsto
  rw [abs_zero, Real.zero_rpow hp.ne'] at hcont
  exact hcont.mono_left nhdsWithin_le_nhds

/-- For `1 < α`, any conormal remainder of order `α` with `R 0 = 0` is $C^1$ at the origin
with `deriv R 0 = 0`. -/
theorem HasConormalOrder.contDiffAt_one_of_one_lt {R : ℝ → ℝ} {α : ℝ}
    (hα : 1 < α) (h : HasConormalOrder R α) (h0 : R 0 = 0) :
    ContDiffAt ℝ 1 R 0 ∧ deriv R 0 = 0 := by
  rcases h with ⟨δ, hδ, hc, ho0, ho1, _⟩
  set U := Ioo (-δ) δ \ {0}
  have hU : IsOpen U := isOpen_Ioo_sdiff_zero δ
  obtain ⟨hdU, _, hcd1U⟩ := contDiffOn_two_deriv_props hU hc
  have ho_id : (fun u : ℝ ↦ |u| ^ α) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (1 : ℝ) := by
    rw [isLittleO_iff]
    intro c hc0
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_abs_rpow_nhdsNE_zero (sub_pos.mpr hα)).eventually (Metric.ball_mem_nhds 0 hc0)]
      with u (hu : u ≠ 0) hball
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
    have hball' : |u| ^ (α - 1) < c := by
      simpa [Real.dist_eq, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)] using hball
    calc |u| ^ α = |u| ^ (α - 1) * |u| ^ (1 : ℝ) := by
          rw [← Real.rpow_add (abs_pos.mpr hu)]; ring_nf
      _ ≤ c * |u| ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_right hball'.le (Real.rpow_nonneg (abs_nonneg u) _)
  have ho_lin : R =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (1 : ℝ) := ho0.trans ho_id
  have hderiv0 : HasDerivAt R 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : Tendsto (fun u : ℝ ↦ u⁻¹ • (R u - R 0)) (𝓝[≠] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro c hc0
      filter_upwards [self_mem_nhdsWithin, (isLittleO_iff.mp ho_lin) (half_pos hc0)]
        with u (hu : u ≠ 0) hR
      rw [Real.dist_eq, sub_zero, smul_eq_mul, abs_mul, abs_inv, h0, sub_zero]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one,
        abs_of_nonneg (abs_nonneg u)] at hR
      calc |u|⁻¹ * |R u| ≤ |u|⁻¹ * (c / 2 * |u|) :=
            mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr (abs_nonneg u))
        _ = c / 2 := by field_simp [abs_ne_zero.mpr hu]
        _ < c := half_lt_self hc0
    simpa [zero_add] using hslope
  have hd_on : DifferentiableOn ℝ R (Ioo (-δ) δ) := fun u hu ↦ by
    by_cases hu0 : u = 0
    · subst hu0; exact hderiv0.differentiableAt.differentiableWithinAt
    · exact (hdU.differentiableAt (hU.mem_nhds ⟨hu, hu0⟩)).differentiableWithinAt
  have hderiv_tendsto : Tendsto (deriv R) (𝓝[≠] 0) (𝓝 0) :=
    ho1.trans_tendsto (tendsto_abs_rpow_nhdsNE_zero (sub_pos.mpr hα))
  have hderiv_cont0 : ContinuousAt (deriv R) 0 := by
    have hcw : ContinuousWithinAt (deriv R) ({0}ᶜ) 0 := by
      simpa [ContinuousWithinAt, hderiv0.deriv] using hderiv_tendsto
    exact continuousWithinAt_compl_self.mp hcw
  have hderiv_cont : ContinuousOn (deriv R) (Ioo (-δ) δ) := fun u hu ↦ by
    by_cases hu0 : u = 0
    · subst hu0; exact hderiv_cont0.continuousWithinAt
    · have hmem : u ∈ U := ⟨hu, hu0⟩
      exact (hcd1U.continuousOn.continuousAt (hU.mem_nhds hmem)).continuousWithinAt
  have hcd_one : ContDiffOn ℝ 1 R (Ioo (-δ) δ) := by
    have h1 : ContDiffOn ℝ ((0 : ℕ) + 1) R (Ioo (-δ) δ) :=
      (contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : ℕ)) isOpen_Ioo).mpr
        ⟨hd_on, by simp, contDiffOn_zero.mpr hderiv_cont⟩
    exact h1
  exact ⟨hcd_one.contDiffAt (isOpen_Ioo.mem_nhds (mem_Ioo.mpr ⟨neg_lt_zero.mpr hδ, hδ⟩)),
    hderiv0.deriv⟩

end ConormalOrder

end PaperLib.MeasureTheory
