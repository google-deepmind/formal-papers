module

public import PaperLib.Analysis.SpecialFunctions.ParabolicCylinder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Real Weber Parabolic Cylinder Function

This module exposes the real Weber parabolic cylinder function `Real.parabolicCylinderD` ($D_p(z)$)
for negative real order $p < 0$ via the canonical real specialization `Real.parabolicCylinderDNeg`
(itself the real restriction of `Complex.parabolicCylinderU`), matching the Laplace--Gaussian
integral representation
$$D_p(z) = \frac{e^{-z^2 / 4}}{\Gamma(-p)} \int_0^\infty t^{-p - 1} e^{-z t - t^2 / 2}\,dt,$$
and establishes its basic analytic and differential-equation properties under standard Lean axioms.

## Main declarations

* `Real.parabolicCylinderD`, `Real.parabolicCylinderD_def`: definition of $D_p(z)$ for $p < 0$
  via `Real.parabolicCylinderDNeg (-p) z` (totalized to `0` for $p \ge 0$, where it does not
  extend the classical entire Weber function).
* `Real.parabolicCylinderD_pos`, `Real.parabolicCylinderD_ne_zero`: strict positivity and
  nonvanishing of $D_p(z)$ for all $p < 0$ and $z \in \mathbb{R}$.
* `Real.hasDerivAt_parabolicCylinderD`, `Real.differentiable_parabolicCylinderD`,
  `Real.continuous_parabolicCylinderD`, `Real.deriv_parabolicCylinderD`,
  `Real.contDiff_parabolicCylinderD`: derivative recurrence
  $D_p'(z) = -\frac{z}{2} D_p(z) + p D_{p - 1}(z)$, continuity, differentiability, and
  $C^\infty$-smoothness on $\mathbb{R}$ for $p < 0$.
* `Real.parabolicCylinderD_ode`, `Real.parabolicCylinderD_neg_ode`: second-order Weber
  differential equation $y''(z) + \bigl(p + \frac{1}{2} - \frac{z^2}{4}\bigr) y(z) = 0$ for
  $D_p(z)$ and its reflected companion $D_p(-z)$.
* `Real.parabolicCylinderD_deriv_zero_neg`, `Real.wronskian_parabolicCylinderD`,
  `Real.wronskian_parabolicCylinderD_pos`: strict negativity of $D_p'(0)$ and the constant positive
  Wronskian $W(D_p(z), D_p(-z)) = -2 p D_p(0) D_{p - 1}(0) > 0$.
* `Real.eq_zero_of_mul_parabolicCylinderD_add_mul_neg_eq_zero`,
  `Real.eq_mul_parabolicCylinderD_add_mul_neg_of_ode`: linear independence of $D_p(z)$ and
  $D_p(-z)$ and unique basis representation of every twice-differentiable solution to the Weber
  parabolic cylinder ODE on $\mathbb{R}$.
* `Real.parabolicCylinderD_neg_one_zero`: exact special value $D_{-1}(0) = \sqrt{\pi / 2}$.

## References

* Oscar Castillo-Felisola, Bastian Grez, Jose Perdiguero, Aureliano Skirzewski, *Inflationary
  scenarios in an effective polynomial affine model of gravity*, arXiv:2312.07312 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Real

/-! ### Definition and positivity -/

/-- The real Weber parabolic cylinder function $D_p(z)$ for real order $p < 0$, factored onto
`Real.parabolicCylinderDNeg (-p) z` (the real restriction of `Complex.parabolicCylinderU`).
For $p < 0$, it agrees with the convergent Laplace--Gaussian integral representation
$D_p(z) = \Gamma(-p)^{-1} e^{-z^2 / 4} \int_0^\infty t^{-p - 1} e^{-z t - t^2 / 2}\,dt$.
For $p \ge 0$, it is totalized to `0` and does not coincide with the classical entire Weber
function (e.g., classical $D_0(z) = e^{-z^2 / 4}$). -/
@[expose] def parabolicCylinderD (p z : ℝ) : ℝ :=
  parabolicCylinderDNeg (-p) z

/-- Definitional unfolding of `Real.parabolicCylinderD` (giving classical $D_p(z)$ for $p < 0$
and totalized to `0` for $p \ge 0$). -/
theorem parabolicCylinderD_def (p z : ℝ) :
    parabolicCylinderD p z = (Real.Gamma (-p))⁻¹ * Real.exp (-(z ^ 2 / 4)) *
      ∫ t : ℝ in Set.Ioi 0, t ^ (-p - 1) * Real.exp (-z * t - t ^ 2 / 2) := by
  rw [parabolicCylinderD, parabolicCylinderDNeg_def]
  have hint :
      (∫ t : ℝ in Set.Ioi (0 : ℝ), t ^ (-p - 1) * Real.exp (-t ^ 2 / 2 - z * t)) =
        ∫ t : ℝ in Set.Ioi (0 : ℝ), t ^ (-p - 1) * Real.exp (-z * t - t ^ 2 / 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring_nf
  rw [hint, show -z ^ 2 / 4 = -(z ^ 2 / 4) by ring, div_eq_mul_inv]
  ring

/-- Strict positivity $D_p(z) > 0$ for every $p < 0$ and $z \in \mathbb{R}$. -/
theorem parabolicCylinderD_pos {p : ℝ} (hp : p < 0) (z : ℝ) : 0 < parabolicCylinderD p z :=
  parabolicCylinderDNeg_pos (neg_pos.mpr hp) z

/-- Nonvanishing $D_p(z) \ne 0$ for every $p < 0$ and $z \in \mathbb{R}$. -/
theorem parabolicCylinderD_ne_zero {p : ℝ} (hp : p < 0) (z : ℝ) : parabolicCylinderD p z ≠ 0 :=
  (parabolicCylinderD_pos hp z).ne'

/-! ### Derivative recurrence, regularity, and the Weber differential equation -/

private lemma parabolicCylinderD_eq_complex_re {p : ℝ} (hp : p < 0) :
    parabolicCylinderD p =
      fun x : ℝ ↦ (Complex.parabolicCylinderU ((-p : ℂ) - 1 / 2) (x : ℂ)).re := by
  ext x
  rw [parabolicCylinderD, parabolicCylinderDNeg,
    ite_eq_left_of_eq_true _ _ (eq_true (neg_pos.mpr hp))]
  simp

private lemma hasDerivAt_re_comp_ofReal {f : ℂ → ℂ} {f' : ℂ} {z : ℝ}
    (hf : HasDerivAt f f' (z : ℂ)) :
    HasDerivAt (fun t : ℝ ↦ (f (t : ℂ)).re) f'.re z := by
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hf.comp_ofReal <;> rfl

private lemma deriv_re_comp_ofReal {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℝ) :
    deriv (fun t : ℝ ↦ (f (t : ℂ)).re) z = (deriv f (z : ℂ)).re :=
  (hasDerivAt_re_comp_ofReal (hf (z : ℂ)).hasDerivAt).deriv

/-- Differentiability and derivative recurrence for `Real.parabolicCylinderD`: for $p < 0$,
$D_p'(z) = -\frac{z}{2} D_p(z) + p D_{p - 1}(z)$. -/
theorem hasDerivAt_parabolicCylinderD {p : ℝ} (hp : p < 0) (z : ℝ) :
    HasDerivAt (parabolicCylinderD p)
      (-(z / 2) * parabolicCylinderD p z + p * parabolicCylinderD (p - 1) z) z := by
  rw [parabolicCylinderD_eq_complex_re hp]
  have hC := Complex.hasDerivAt_parabolicCylinderU_add ((-p : ℂ) - 1 / 2) (z : ℂ)
  refine (hasDerivAt_re_comp_ofReal hC).congr_deriv ?_
  have h1 : (-p : ℂ) - 1 / 2 + 1 / 2 = (-p : ℂ) := by ring
  have h2 : (-p : ℂ) - 1 / 2 + 1 = ((-(p - 1) : ℝ) : ℂ) - 1 / 2 := by push_cast; ring
  have hre1 : (-((z : ℂ) / 2) * Complex.parabolicCylinderU ((-p : ℂ) - 1 / 2) (z : ℂ)).re =
      -(z / 2) * (Complex.parabolicCylinderU ((-p : ℂ) - 1 / 2) (z : ℂ)).re := by
    have hz : -((z : ℂ) / 2) = ((-(z / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hz, Complex.re_ofReal_mul]
  have hre2 :
      (((-p : ℂ)) * Complex.parabolicCylinderU (((-(p - 1) : ℝ) : ℂ) - 1 / 2) (z : ℂ)).re =
      (-p) * (Complex.parabolicCylinderU (((-(p - 1) : ℝ) : ℂ) - 1 / 2) (z : ℂ)).re := by
    rw [show (-p : ℂ) = ((-p : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [h1, h2, Complex.sub_re, hre1, hre2, parabolicCylinderD, parabolicCylinderDNeg,
    ite_eq_left_of_eq_true _ _ (eq_true (by linarith : 0 < -(p - 1)))]
  simp only [Complex.ofReal_neg]
  ring

/-- Global differentiability of `Real.parabolicCylinderD p` on $\mathbb{R}$ for $p < 0$. -/
theorem differentiable_parabolicCylinderD {p : ℝ} (hp : p < 0) :
    Differentiable ℝ (parabolicCylinderD p) :=
  fun z ↦ (hasDerivAt_parabolicCylinderD hp z).differentiableAt

/-- Global continuity of `Real.parabolicCylinderD p` on $\mathbb{R}$ for $p < 0$. -/
theorem continuous_parabolicCylinderD {p : ℝ} (hp : p < 0) :
    Continuous (parabolicCylinderD p) :=
  (differentiable_parabolicCylinderD hp).continuous

/-- Derivative formula `deriv (Real.parabolicCylinderD p) z = -(z / 2) * D_p(z) + p * D_{p - 1}(z)`
for $p < 0$. -/
theorem deriv_parabolicCylinderD {p : ℝ} (hp : p < 0) (z : ℝ) :
    deriv (parabolicCylinderD p) z =
      -(z / 2) * parabolicCylinderD p z + p * parabolicCylinderD (p - 1) z :=
  (hasDerivAt_parabolicCylinderD hp z).deriv

/-- Global $C^\infty$-smoothness of `Real.parabolicCylinderD p` on $\mathbb{R}$ for $p < 0$. -/
theorem contDiff_parabolicCylinderD {p : ℝ} (hp : p < 0) :
    ContDiff ℝ ∞ (parabolicCylinderD p) := by
  rw [parabolicCylinderD_eq_complex_re hp]
  have hC : ContDiff ℝ ∞
      (fun x : ℝ ↦ Complex.parabolicCylinderU ((-p : ℂ) - 1 / 2) (x : ℂ)) :=
    ((Complex.analyticOnNhd_parabolicCylinderU ((-p : ℂ) - 1 / 2)).contDiff.restrict_scalars
      ℝ).comp Complex.ofRealCLM.contDiff
  exact Complex.reCLM.contDiff.comp hC

private lemma differentiable_deriv_parabolicCylinderD {p : ℝ} (hp : p < 0) :
    Differentiable ℝ (deriv (parabolicCylinderD p)) := by
  have hderiv : deriv (parabolicCylinderD p) =
      fun z ↦ -(z / 2) * parabolicCylinderD p z + p * parabolicCylinderD (p - 1) z :=
    funext fun z ↦ deriv_parabolicCylinderD hp z
  rw [hderiv]
  exact (((differentiable_id.div_const 2).neg).mul (differentiable_parabolicCylinderD hp)).add
    ((differentiable_parabolicCylinderD (by linarith : p - 1 < 0)).const_mul p)

/-- **Weber parabolic cylinder differential equation**: for $p < 0$ and all $z \in \mathbb{R}$,
$D_p''(z) + \bigl(p + \frac{1}{2} - \frac{z^2}{4}\bigr) D_p(z) = 0$. -/
theorem parabolicCylinderD_ode {p : ℝ} (hp : p < 0) (z : ℝ) :
    deriv (deriv (parabolicCylinderD p)) z +
      (p + 1 / 2 - z ^ 2 / 4) * parabolicCylinderD p z = 0 := by
  set a : ℂ := (-p : ℂ) - 1 / 2
  have hfn : parabolicCylinderD p = fun t : ℝ ↦ (Complex.parabolicCylinderU a (t : ℂ)).re :=
    parabolicCylinderD_eq_complex_re hp
  have hd1 : deriv (parabolicCylinderD p) =
      fun t : ℝ ↦ (deriv (Complex.parabolicCylinderU a) (t : ℂ)).re := by
    ext t
    rw [hfn]
    exact deriv_re_comp_ofReal (Complex.differentiable_parabolicCylinderU a) t
  have hdiff' : Differentiable ℂ (deriv (Complex.parabolicCylinderU a)) :=
    fun w ↦ (Complex.analyticAt_parabolicCylinderU a w).deriv.differentiableAt
  have hd2 : deriv (deriv (parabolicCylinderD p)) z =
      (deriv (deriv (Complex.parabolicCylinderU a)) (z : ℂ)).re := by
    rw [hd1]
    exact deriv_re_comp_ofReal hdiff' z
  have hode := congrArg Complex.re (Complex.parabolicCylinderU_ode a (z : ℂ))
  have hcoeff : (((z : ℂ) ^ 2 / 4 + a) * Complex.parabolicCylinderU a (z : ℂ)).re =
      (z ^ 2 / 4 + (-p - 1 / 2)) * parabolicCylinderD p z := by
    have hz : (z : ℂ) ^ 2 / 4 + a = ((z ^ 2 / 4 + (-p - 1 / 2) : ℝ) : ℂ) := by
      dsimp only [a]; push_cast; ring
    rw [hz, Complex.re_ofReal_mul, hfn]
  rw [Complex.sub_re, Complex.zero_re, hcoeff] at hode
  rw [hd2]
  linarith

private lemma hasDerivAt_neg_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) (s : ℝ) :
    HasDerivAt (fun t ↦ f (-t)) (-deriv f (-s)) s := by
  have h : HasDerivAt (f ∘ Neg.neg) (deriv f (-s) * -1) s :=
    (hf (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
  rw [mul_neg_one] at h
  exact h

/-- The reflected parabolic cylinder function $z \mapsto D_p(-z)$ solves the same Weber ODE
$y''(z) + \bigl(p + \frac{1}{2} - \frac{z^2}{4}\bigr) y(z) = 0$ on $\mathbb{R}$. -/
theorem parabolicCylinderD_neg_ode {p : ℝ} (hp : p < 0) (z : ℝ) :
    deriv (deriv (fun s ↦ parabolicCylinderD p (-s))) z +
      (p + 1 / 2 - z ^ 2 / 4) * parabolicCylinderD p (-z) = 0 := by
  have h1 : deriv (fun s ↦ parabolicCylinderD p (-s)) =
      fun s ↦ -deriv (parabolicCylinderD p) (-s) :=
    funext fun s ↦ (hasDerivAt_neg_comp (differentiable_parabolicCylinderD hp) s).deriv
  have hd2 : HasDerivAt (fun s ↦ -deriv (parabolicCylinderD p) (-s))
      (deriv (deriv (parabolicCylinderD p)) (-z)) z := by
    have hcomp := (hasDerivAt_neg_comp (differentiable_deriv_parabolicCylinderD hp) z).fun_neg
    simpa [neg_neg] using hcomp
  rw [h1, hd2.deriv]
  have hode := parabolicCylinderD_ode hp (-z)
  rwa [neg_sq] at hode

/-! ### Origin slope, Wronskian, linear independence, and ODE basis theorem -/

/-- Strict negativity of the slope at the origin: $D_p'(0) < 0$ for every $p < 0$. -/
theorem parabolicCylinderD_deriv_zero_neg {p : ℝ} (hp : p < 0) :
    deriv (parabolicCylinderD p) 0 < 0 := by
  rw [deriv_parabolicCylinderD hp 0]
  have hpos : 0 < parabolicCylinderD (p - 1) 0 := parabolicCylinderD_pos (by linarith) 0
  nlinarith [mul_neg_of_neg_of_pos hp hpos]

private lemma wronskian_eq_at_zero_weber {p : ℝ} {u v : ℝ → ℝ}
    (hu₁ : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
    (hv₁ : Differentiable ℝ v) (hv₂ : Differentiable ℝ (deriv v))
    (hode_u : ∀ z, deriv (deriv u) z + (p + 1 / 2 - z ^ 2 / 4) * u z = 0)
    (hode_v : ∀ z, deriv (deriv v) z + (p + 1 / 2 - z ^ 2 / 4) * v z = 0) (z : ℝ) :
    u z * deriv v z - deriv u z * v z = u 0 * deriv v 0 - deriv u 0 * v 0 := by
  let W : ℝ → ℝ := fun w ↦ u w * deriv v w - deriv u w * v w
  have hW_deriv (w : ℝ) : HasDerivAt W 0 w := by
    refine (((hu₁ w).hasDerivAt.mul (hv₂ w).hasDerivAt).sub
      ((hu₂ w).hasDerivAt.mul (hv₁ w).hasDerivAt)).congr_deriv ?_
    linear_combination u w * hode_v w - v w * hode_u w
  exact is_const_of_deriv_eq_zero (fun w ↦ (hW_deriv w).differentiableAt)
    (fun w ↦ (hW_deriv w).deriv) z 0

private lemma differentiable_parabolicCylinderD_neg {p : ℝ} (hp : p < 0) :
    Differentiable ℝ (fun s ↦ parabolicCylinderD p (-s)) :=
  (differentiable_parabolicCylinderD hp).comp differentiable_neg

private lemma differentiable_deriv_parabolicCylinderD_neg {p : ℝ} (hp : p < 0) :
    Differentiable ℝ (deriv (fun s ↦ parabolicCylinderD p (-s))) := by
  have h1 : deriv (fun s ↦ parabolicCylinderD p (-s)) =
      fun s ↦ -deriv (parabolicCylinderD p) (-s) :=
    funext fun s ↦ (hasDerivAt_neg_comp (differentiable_parabolicCylinderD hp) s).deriv
  rw [h1]
  exact ((differentiable_deriv_parabolicCylinderD hp).comp differentiable_neg).neg

private lemma deriv_parabolicCylinderD_neg_zero {p : ℝ} (hp : p < 0) :
    deriv (fun s ↦ parabolicCylinderD p (-s)) 0 = -p * parabolicCylinderD (p - 1) 0 := by
  rw [(hasDerivAt_neg_comp (differentiable_parabolicCylinderD hp) 0).deriv, neg_zero,
    deriv_parabolicCylinderD hp 0]
  ring

/-- **Constant Wronskian of $D_p(z)$ and $D_p(-z)$**: for $p < 0$ and every $z \in \mathbb{R}$,
$W(D_p(z), D_p(-z)) = -2 p D_p(0) D_{p - 1}(0)$. -/
theorem wronskian_parabolicCylinderD {p : ℝ} (hp : p < 0) (z : ℝ) :
    parabolicCylinderD p z * deriv (fun s ↦ parabolicCylinderD p (-s)) z -
      deriv (parabolicCylinderD p) z * parabolicCylinderD p (-z) =
      -2 * p * parabolicCylinderD p 0 * parabolicCylinderD (p - 1) 0 := by
  rw [wronskian_eq_at_zero_weber (differentiable_parabolicCylinderD hp)
    (differentiable_deriv_parabolicCylinderD hp) (differentiable_parabolicCylinderD_neg hp)
    (differentiable_deriv_parabolicCylinderD_neg hp) (parabolicCylinderD_ode hp)
    (parabolicCylinderD_neg_ode hp) z]
  rw [deriv_parabolicCylinderD_neg_zero hp, deriv_parabolicCylinderD hp 0, neg_zero]
  ring

/-- Strict positivity of the Wronskian $W(D_p(z), D_p(-z)) > 0$ for $p < 0$ and
$z \in \mathbb{R}$. -/
theorem wronskian_parabolicCylinderD_pos {p : ℝ} (hp : p < 0) (z : ℝ) :
    0 < parabolicCylinderD p z * deriv (fun s ↦ parabolicCylinderD p (-s)) z -
      deriv (parabolicCylinderD p) z * parabolicCylinderD p (-z) := by
  rw [wronskian_parabolicCylinderD hp z]
  have h0 := parabolicCylinderD_pos hp 0
  have h1 := parabolicCylinderD_pos (by linarith : p - 1 < 0) 0
  have h2p : 0 < -2 * p := by linarith
  exact mul_pos (mul_pos h2p h0) h1

/-- Linear independence of $D_p(z)$ and $D_p(-z)$ on $\mathbb{R}$ for $p < 0$. -/
theorem eq_zero_of_mul_parabolicCylinderD_add_mul_neg_eq_zero {p : ℝ} (hp : p < 0)
    {c₁ c₂ : ℝ} (h : ∀ z, c₁ * parabolicCylinderD p z + c₂ * parabolicCylinderD p (-z) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  let u : ℝ → ℝ := parabolicCylinderD p
  let v : ℝ → ℝ := fun s ↦ parabolicCylinderD p (-s)
  have hu := differentiable_parabolicCylinderD hp
  have hv := differentiable_parabolicCylinderD_neg hp
  have hder : c₁ * deriv u 0 + c₂ * deriv v 0 = 0 := by
    have hd := (((hu 0).hasDerivAt.const_mul c₁).add ((hv 0).hasDerivAt.const_mul c₂)).deriv
    rw [Pi.add_def, funext h, deriv_const] at hd
    exact hd.symm
  have hW : u 0 * deriv v 0 - deriv u 0 * v 0 ≠ 0 :=
    (wronskian_parabolicCylinderD_pos hp 0).ne'
  have hc1 : c₁ * (u 0 * deriv v 0 - deriv u 0 * v 0) = 0 := by
    linear_combination deriv v 0 * h 0 - v 0 * hder
  have hc2 : c₂ * (u 0 * deriv v 0 - deriv u 0 * v 0) = 0 := by
    linear_combination u 0 * hder - deriv u 0 * h 0
  exact ⟨(mul_eq_zero.mp hc1).resolve_right hW, (mul_eq_zero.mp hc2).resolve_right hW⟩

/-- **Basis representation for the Weber parabolic cylinder ODE**: for $p < 0$, every
twice-differentiable solution $y : \mathbb{R} \to \mathbb{R}$ of
$y''(z) + \bigl(p + \frac{1}{2} - \frac{z^2}{4}\bigr) y(z) = 0$ is uniquely a linear combination
$c_1 D_p(z) + c_2 D_p(-z)$. -/
theorem eq_mul_parabolicCylinderD_add_mul_neg_of_ode {p : ℝ} (hp : p < 0) {y : ℝ → ℝ}
    (hy₁ : Differentiable ℝ y) (hy₂ : Differentiable ℝ (deriv y))
    (hode : ∀ z, deriv (deriv y) z + (p + 1 / 2 - z ^ 2 / 4) * y z = 0) :
    ∃! c : ℝ × ℝ, ∀ z, y z = c.1 * parabolicCylinderD p z + c.2 * parabolicCylinderD p (-z) := by
  let u : ℝ → ℝ := parabolicCylinderD p
  let v : ℝ → ℝ := fun s ↦ parabolicCylinderD p (-s)
  let W₀ : ℝ := -2 * p * parabolicCylinderD p 0 * parabolicCylinderD (p - 1) 0
  have hW₀_pos : 0 < W₀ := by
    simpa only [W₀, wronskian_parabolicCylinderD hp 0] using wronskian_parabolicCylinderD_pos hp 0
  have hW₀_ne : W₀ ≠ 0 := hW₀_pos.ne'
  let c₁ : ℝ := (y 0 * deriv v 0 - deriv y 0 * v 0) / W₀
  let c₂ : ℝ := (u 0 * deriv y 0 - deriv u 0 * y 0) / W₀
  have hexist (z : ℝ) : y z = c₁ * u z + c₂ * v z := by
    have hWyv := wronskian_eq_at_zero_weber hy₁ hy₂ (differentiable_parabolicCylinderD_neg hp)
      (differentiable_deriv_parabolicCylinderD_neg hp) hode (parabolicCylinderD_neg_ode hp) z
    have hWuy := wronskian_eq_at_zero_weber (differentiable_parabolicCylinderD hp)
      (differentiable_deriv_parabolicCylinderD hp) hy₁ hy₂ (parabolicCylinderD_ode hp) hode z
    have hWuv := wronskian_parabolicCylinderD hp z
    have hWmul : W₀ * y z =
        (y 0 * deriv v 0 - deriv y 0 * v 0) * u z +
          (u 0 * deriv y 0 - deriv u 0 * y 0) * v z := by
      dsimp only [W₀, u, v] at hWuv ⊢
      linear_combination y z * hWuv.symm + u z * hWyv + v z * hWuy
    calc
      y z = (W₀ * y z) / W₀ := (mul_div_cancel_left₀ (y z) hW₀_ne).symm
      _ = ((y 0 * deriv v 0 - deriv y 0 * v 0) * u z +
            (u 0 * deriv y 0 - deriv u 0 * y 0) * v z) / W₀ := by rw [hWmul]
      _ = c₁ * u z + c₂ * v z := by dsimp only [c₁, c₂]; ring
  refine ⟨(c₁, c₂), hexist, ?_⟩
  rintro ⟨d₁, d₂⟩ hd
  have hdiff (z : ℝ) : (d₁ - c₁) * u z + (d₂ - c₂) * v z = 0 := by
    linarith [hd z, hexist z]
  obtain ⟨h1, h2⟩ := eq_zero_of_mul_parabolicCylinderD_add_mul_neg_eq_zero hp hdiff
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

/-! ### Exact origin value at order $p = -1$ -/

/-- Exact value of the parabolic cylinder function of order $-1$ at the origin:
$D_{-1}(0) = \sqrt{\pi / 2}$. -/
theorem parabolicCylinderD_neg_one_zero :
    parabolicCylinderD (-1) 0 = Real.sqrt (Real.pi / 2) := by
  simp [parabolicCylinderD]

end Real
