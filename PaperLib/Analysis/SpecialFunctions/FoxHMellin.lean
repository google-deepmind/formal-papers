module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Fin.VecNotation

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values

/-!
# Fox H-Function via Mellin–Barnes Contour Inversion

This module develops the Fox $H$-function $H^{m,n}_{p,q}(z)$ along vertical Mellin–Barnes lines
$\mathrm{Re}(s) = \sigma$ via the inverse Mellin transform `mellinInv`, following Fox (1961) and
Kilbas–Saigo (2004, Chapters 1–2), proved strictly under standard Lean axioms.

Given $m, n, p, q \in \mathbb{N}$ and parameter tuples $a \in (\mathbb{C} \times \mathbb{R})^p$,
$b \in (\mathbb{C} \times \mathbb{R})^q$, the Mellin–Barnes kernel $\mathcal{H}^{m,n}_{p,q}(s)$ is
`Complex.foxHMellinIntegrand`, and the vertical-line Fox $H$-function at abscissa $\sigma$ and
argument $z \in \mathbb{R}$ is
`Complex.foxHMellin σ m n a b z = mellinInv σ (foxHMellinIntegrand m n a b) z` with real part
`Real.foxHMellin`.

## Main declarations

* `Complex.foxHMellinIntegrand`, `Complex.foxHMellinIntegrand_def`,
  `Complex.foxHMellinIntegrand_apply`, `Complex.foxHMellin`, `Complex.foxHMellin_def`,
  `Complex.foxHMellin_apply`, `Complex.foxHMellin_eq_integral`,
  `Complex.eq_foxHMellin_of_foxHMellinIntegrand_eq`: Mellin–Barnes kernel, vertical-line Fox
  $H$-function, explicit Bochner integral representation, and vertical-line congruence.
* `Complex.foxHMellinIntegrand_one_zero_zero_one`, `Complex.foxHMellin_one_zero_zero_one_exp`:
  exponential reduction $H^{1,0}_{0,1}[z \mid - ; (0, 1)] = \mathrm{e}^{-z}$ for $\sigma, z > 0$.
* `Complex.foxHMellinIntegrand_neg`, `Complex.foxHMellin_inv`, `Complex.foxHMellinIntegrand_mul`,
  `Complex.foxHMellin_rpow`, `Complex.rpow_mul_foxHMellin`: argument inversion $H(z^{-1})$,
  positive power scaling $H(z^c)$, and real power-multiplier parameter shifts $z^\gamma H(z)$.
* `Complex.foxHMellinIntegrand_cons_snoc`, `Complex.foxHMellin_cons_snoc`,
  `Complex.foxHMellinIntegrand_snoc_cons`, `Complex.foxHMellin_snoc_cons`: Gamma-factor order
  reductions.
* `Complex.eq_foxHMellin_of_mellin_eq`, `Complex.foxHMellinIntegrand_three_zero_one_three`,
  `Complex.verticalIntegrable_foxHMellinIntegrand_three_zero_one_three`: Mellin-inversion bridge and
  Stirling vertical integrability for balanced $(3, 0, 1, 3)$ Gamma ratios.
* `Real.foxHMellin`, `Real.foxHMellin_def`, `Real.foxHMellin_apply`,
  `Real.foxHMellin_one_zero_zero_one_exp`, `Real.foxHMellin_inv`, `Real.foxHMellin_rpow`,
  `Real.eq_foxHMellin_of_mellin_eq`: real Fox $H$-function API.
* `Real.foxHMellin_one_zero_zero_one_one`, `Real.foxHMellin_one_zero_zero_one_pos`,
  `Complex.foxHMellinIntegrand_one_zero_zero_one_neg_nat`, `Complex.foxHMellin_zero_of_ne_zero`,
  `Complex.foxHMellin_one_zero_zero_one_zero_ne_exp`,
  `Complex.foxHMellin_cons_snoc_ne_of_snd_eq_zero`: concrete evaluation, pole-vanishing, and
  hypothesis-sharpness witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-! ### Mellin–Barnes Kernel and Vertical-Line Fox H-Function -/

/-- The Mellin–Barnes Gamma-ratio kernel $\mathcal{H}^{m,n}_{p,q}(s)$ of the Fox $H$-function. -/
noncomputable def foxHMellinIntegrand (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (s : ℂ) : ℂ :=
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
      Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * s)) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < n),
      Complex.Gamma (1 - (a i).1 - ((a i).2 : ℂ) * s))) /
  ((∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ i.val),
      Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * s)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
      Complex.Gamma (1 - (b j).1 - ((b j).2 : ℂ) * s)))

/-- Unapplied function-level unfolding of `Complex.foxHMellinIntegrand`. -/
theorem foxHMellinIntegrand_def (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) :
    foxHMellinIntegrand m n a b = fun s : ℂ ↦
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
          Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * s)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < n),
          Complex.Gamma (1 - (a i).1 - ((a i).2 : ℂ) * s))) /
      ((∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ i.val),
          Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * s)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
          Complex.Gamma (1 - (b j).1 - ((b j).2 : ℂ) * s))) := by rfl

/-- Pointwise unfolding of `Complex.foxHMellinIntegrand`. -/
@[simp]
theorem foxHMellinIntegrand_apply (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (s : ℂ) :
    foxHMellinIntegrand m n a b s =
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
          Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * s)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < n),
          Complex.Gamma (1 - (a i).1 - ((a i).2 : ℂ) * s))) /
      ((∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ i.val),
          Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * s)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
          Complex.Gamma (1 - (b j).1 - ((b j).2 : ℂ) * s))) := by rfl

/-- The Fox $H$-function $H^{m,n}_{p,q}(z)$ along the vertical Mellin–Barnes line
$\mathrm{Re}(s) = \sigma$, defined via `mellinInv` of `Complex.foxHMellinIntegrand`. -/
noncomputable def foxHMellin (σ : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (z : ℝ) : ℂ :=
  mellinInv σ (foxHMellinIntegrand m n a b) z

/-- Unapplied function-level unfolding of `Complex.foxHMellin`. -/
theorem foxHMellin_def (σ : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) :
    foxHMellin σ m n a b = mellinInv σ (foxHMellinIntegrand m n a b) := by rfl

/-- Pointwise unfolding of `Complex.foxHMellin`. -/
@[simp]
theorem foxHMellin_apply (σ : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (z : ℝ) :
    foxHMellin σ m n a b z = mellinInv σ (foxHMellinIntegrand m n a b) z := by rfl

/-- Explicit vertical-line Bochner integral representation of `Complex.foxHMellin`:
$(2\pi)^{-1} \int_{\mathbb{R}} \mathcal{H}^{m,n}_{p,q}(\sigma + \mathrm{i}y)
z^{-(\sigma + \mathrm{i}y)}\,\mathrm{d}y$. -/
theorem foxHMellin_eq_integral (σ : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ)
    (b : Fin q → ℂ × ℝ) (z : ℝ) :
    foxHMellin σ m n a b z = (2 * Real.pi)⁻¹ *
      ∫ y : ℝ, foxHMellinIntegrand m n a b (σ + y * Complex.I) *
        (z : ℂ) ^ (-(σ + y * Complex.I)) := by
  rw [foxHMellin_apply, mellinInv, Complex.real_smul]
  congr 1
  · push_cast; ring
  · exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [mul_comm])

private lemma foxHMellin_congr_ae {σ z : ℝ} {m n p q m' n' p' q' : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {a' : Fin p' → ℂ × ℝ} {b' : Fin q' → ℂ × ℝ}
    (h : ∀ᵐ y : ℝ, foxHMellinIntegrand m n a b (σ + y * Complex.I) =
      foxHMellinIntegrand m' n' a' b' (σ + y * Complex.I)) :
    foxHMellin σ m n a b z = foxHMellin σ m' n' a' b' z := by
  rw [foxHMellin_eq_integral, foxHMellin_eq_integral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-- Vertical-line congruence for `Complex.foxHMellin`: pointwise agreement of
`foxHMellinIntegrand` along $\sigma + \mathrm{i}\mathbb{R}$ implies equality of `foxHMellin`. -/
theorem eq_foxHMellin_of_foxHMellinIntegrand_eq {σ z : ℝ} {m n p q m' n' p' q' : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {a' : Fin p' → ℂ × ℝ} {b' : Fin q' → ℂ × ℝ}
    (h : ∀ y : ℝ, foxHMellinIntegrand m n a b (σ + y * Complex.I) =
      foxHMellinIntegrand m' n' a' b' (σ + y * Complex.I)) :
    foxHMellin σ m n a b z = foxHMellin σ m' n' a' b' z := by
  exact foxHMellin_congr_ae (Filter.Eventually.of_forall h)

/-! ### Exponential Base Case -/

/-- For $(m, n, p, q) = (1, 0, 0, 1)$ and $b = ((0, 1))$, the Fox $H$-kernel is $\Gamma(s)$. -/
theorem foxHMellinIntegrand_one_zero_zero_one (s : ℂ) :
    foxHMellinIntegrand 1 0 ![] ![(0, 1)] s = Complex.Gamma s := by
  have hlt : Finset.univ.filter (fun j : Fin 1 ↦ j.val < 1) = {0} := by decide
  have hge : Finset.univ.filter (fun j : Fin 1 ↦ 1 ≤ j.val) = ∅ := by decide
  rw [foxHMellinIntegrand_apply, hlt, hge]; simp

/-- Classical exponential specialization $H^{1,0}_{0,1}[z \mid - ; (0, 1)] = \mathrm{e}^{-z}$ for
$\sigma > 0$ and $z > 0$, obtained from Mellin inversion of the Euler Gamma function. -/
theorem foxHMellin_one_zero_zero_one_exp {σ z : ℝ} (hσ : 0 < σ) (hz : 0 < z) :
    foxHMellin σ 1 0 ![] ![(0, 1)] z = Real.exp (-z) := by
  rw [foxHMellin_apply, show foxHMellinIntegrand 1 0 ![] ![(0, 1)] = Complex.Gamma from
    funext foxHMellinIntegrand_one_zero_zero_one]
  exact Complex.mellinInv_Gamma hσ hz

/-! ### Argument Inversion, Power Scaling, and Parameter Shifts -/

/-- Reflection identity $\mathcal{H}^{n,m}_{q,p}(-s) = \mathcal{H}^{m,n}_{p,q}(s)$ under
$(a'_j, \alpha'_j) = (1 - b_j, \beta_j)$ and $(b'_i, \beta'_i) = (1 - a_i, \alpha_i)$. -/
theorem foxHMellinIntegrand_neg (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (s : ℂ) :
    foxHMellinIntegrand n m (fun j ↦ (1 - (b j).1, (b j).2))
      (fun i ↦ (1 - (a i).1, (a i).2)) (-s) = foxHMellinIntegrand m n a b s := by
  simp only [foxHMellinIntegrand_apply, mul_neg]
  have h1 : ∀ i : Fin p, (1 - (a i).1) + -(((a i).2 : ℂ) * s) = 1 - (a i).1 - ((a i).2 : ℂ) * s :=
    fun _ ↦ by ring
  have h2 : ∀ j : Fin q, 1 - (1 - (b j).1) - -(((b j).2 : ℂ) * s) = (b j).1 + ((b j).2 : ℂ) * s :=
    fun _ ↦ by ring
  have h3 : ∀ j : Fin q, (1 - (b j).1) + -(((b j).2 : ℂ) * s) = 1 - (b j).1 - ((b j).2 : ℂ) * s :=
    fun _ ↦ by ring
  have h4 : ∀ i : Fin p, 1 - (1 - (a i).1) - -(((a i).2 : ℂ) * s) = (a i).1 + ((a i).2 : ℂ) * s :=
    fun _ ↦ by ring
  simp_rw [h1, h2, h3, h4]
  rw [mul_comm (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < n), _),
    mul_comm (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val), _)]

/-- Argument inversion identity $H^{m,n}_{p,q}(z^{-1}) = H^{n,m}_{q,p}(z)$ for $z > 0$, mapping
the vertical contour $\mathrm{Re}(s) = \sigma$ to $\mathrm{Re}(s) = -\sigma$. -/
theorem foxHMellin_inv (σ : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    {z : ℝ} (hz : 0 < z) :
    foxHMellin σ m n a b z⁻¹ =
      foxHMellin (-σ) n m (fun j ↦ (1 - (b j).1, (b j).2)) (fun i ↦ (1 - (a i).1, (a i).2)) z := by
  rw [foxHMellin_eq_integral, foxHMellin_eq_integral]
  congr 1
  conv_rhs => rw [← MeasureTheory.integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hs : ((-σ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I = -((σ : ℂ) + (y : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hs, foxHMellinIntegrand_neg, neg_neg]
  congr 1
  have hz0 : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  have hzi0 : ((z⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (inv_pos.mpr hz).ne'
  rw [cpow_def_of_ne_zero hzi0, cpow_def_of_ne_zero hz0, ← ofReal_log (inv_pos.mpr hz).le,
    ← ofReal_log hz.le, Real.log_inv, ofReal_neg, neg_mul_neg]

/-- Scaling identity $\mathcal{H}_{a/c, b/c}(c s) = \mathcal{H}_{a, b}(s)$ for $c \neq 0$. -/
theorem foxHMellinIntegrand_mul (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    {c : ℝ} (hc : c ≠ 0) (s : ℂ) :
    foxHMellinIntegrand m n (fun i ↦ ((a i).1, (a i).2 / c))
      (fun j ↦ ((b j).1, (b j).2 / c)) ((c : ℂ) * s) = foxHMellinIntegrand m n a b s := by
  have hcC : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc
  have hmul : ∀ r : ℝ, ((r / c : ℝ) : ℂ) * ((c : ℂ) * s) = (r : ℂ) * s := fun r ↦ by
    push_cast; field_simp [hcC]
  simp only [foxHMellinIntegrand_apply, hmul]

/-- Positive power scaling identity for `Complex.foxHMellin`: for $c > 0$ and $z > 0$,
$H^{m,n}_{p,q}(z^c) = c^{-1}\,H^{m,n}_{p,q}(z)$ with abscissa $c\sigma$ and scaling parameters
divided by $c$. -/
theorem foxHMellin_rpow (σ : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    {c z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    foxHMellin σ m n a b (z ^ c) = ((c : ℝ) : ℂ)⁻¹ *
      foxHMellin (c * σ) m n (fun i ↦ ((a i).1, (a i).2 / c))
        (fun j ↦ ((b j).1, (b j).2 / c)) z := by
  rw [foxHMellin_eq_integral, foxHMellin_eq_integral]
  set g : ℝ → ℂ := fun u ↦
    foxHMellinIntegrand m n (fun i ↦ ((a i).1, (a i).2 / c)) (fun j ↦ ((b j).1, (b j).2 / c))
        (((c * σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
      (z : ℂ) ^ (-(((c * σ : ℝ) : ℂ) + (u : ℂ) * Complex.I))
  have hsub := Measure.integral_comp_mul_left g (a := c)
  rw [abs_of_pos (inv_pos.mpr hc), Complex.real_smul, ofReal_inv] at hsub
  have hg : ∀ y : ℝ, g (c * y) = foxHMellinIntegrand m n a b ((σ : ℂ) + (y : ℂ) * Complex.I) *
      ((z ^ c : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    intro y; dsimp [g]
    have hs : ((c * σ : ℝ) : ℂ) + ((c * y : ℝ) : ℂ) * Complex.I =
        (c : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I) := by push_cast; ring
    rw [hs, foxHMellinIntegrand_mul m n a b hc.ne']
    congr 1
    have hz0 : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
    have hzc0 : ((z ^ c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hz c).ne'
    rw [cpow_def_of_ne_zero hz0, cpow_def_of_ne_zero hzc0, ← ofReal_log hz.le,
      ← ofReal_log (Real.rpow_pos_of_pos hz c).le, Real.log_rpow hz]
    push_cast; congr 1; ring
  simp_rw [← hg]; rw [hsub]; ring

/-- Real power-multiplier identity $z^\gamma H^{m,n}_{p,q}(z) = H^{m,n}_{p,q}(z)$ with contour
shifted to $\sigma - \gamma$ and parameters shifted by $\gamma\alpha_i, \gamma\beta_j$. -/
theorem rpow_mul_foxHMellin (σ γ : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    {z : ℝ} (hz : 0 < z) :
    ((z ^ γ : ℝ) : ℂ) * foxHMellin σ m n a b z =
      foxHMellin (σ - γ) m n (fun i ↦ ((a i).1 + ((γ * (a i).2 : ℝ) : ℂ), (a i).2))
        (fun j ↦ ((b j).1 + ((γ * (b j).2 : ℝ) : ℂ), (b j).2)) z := by
  rw [foxHMellin_eq_integral, foxHMellin_eq_integral, ← mul_assoc, mul_comm ((z ^ γ : ℝ) : ℂ),
    mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have h1 : ∀ (w : ℂ) (r : ℝ),
      w + ((γ * r : ℝ) : ℂ) + (r : ℂ) * (((σ - γ : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        w + (r : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I) := fun _ _ ↦ by push_cast; ring
  have h2 : ∀ (w : ℂ) (r : ℝ),
      1 - (w + ((γ * r : ℝ) : ℂ)) - (r : ℂ) * (((σ - γ : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        1 - w - (r : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I) := fun _ _ ↦ by push_cast; ring
  have hint : foxHMellinIntegrand m n (fun i ↦ ((a i).1 + ((γ * (a i).2 : ℝ) : ℂ), (a i).2))
      (fun j ↦ ((b j).1 + ((γ * (b j).2 : ℝ) : ℂ), (b j).2))
      (((σ - γ : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      foxHMellinIntegrand m n a b ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    simp only [foxHMellinIntegrand_apply, h1, h2]
  rw [hint]
  have hpow : ((z ^ γ : ℝ) : ℂ) * (z : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) =
      (z : ℂ) ^ (-(((σ - γ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [ofReal_cpow hz.le, ← cpow_add _ _ (ofReal_ne_zero.mpr hz.ne')]
    congr 1; push_cast; ring
  rw [← mul_assoc, mul_comm ((z ^ γ : ℝ) : ℂ), mul_assoc, hpow]

/-! ### Parameter Cancellation Reductions -/

private lemma prod_filter_succ_lt {α : Type*} [CommMonoid α] {p n : ℕ} (f : Fin (p + 1) → α) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ i.val < n + 1), f i =
      f 0 * ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < n), f i.succ := by
  simp only [Finset.prod_filter, Fin.prod_univ_succ, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte,
    Fin.val_succ, add_lt_add_iff_right]

private lemma prod_filter_succ_ge {α : Type*} [CommMonoid α] {p n : ℕ} (f : Fin (p + 1) → α) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ n + 1 ≤ i.val), f i =
      ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ i.val), f i.succ := by
  have h0 : ¬ (n + 1 ≤ 0) := by omega
  simp only [Finset.prod_filter, Fin.prod_univ_succ, Fin.val_zero, h0, ↓reduceIte, one_mul,
    Fin.val_succ, add_le_add_iff_right]

private lemma prod_filter_castSucc_lt {α : Type*} [CommMonoid α] {q m : ℕ} (hm : m ≤ q)
    (f : Fin (q + 1) → α) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin (q + 1) ↦ j.val < m), f j =
      ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m), f j.castSucc := by
  simp only [Finset.prod_filter, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last,
    not_lt_of_ge hm, ↓reduceIte, mul_one]

private lemma prod_filter_castSucc_ge {α : Type*} [CommMonoid α] {q m : ℕ} (hm : m ≤ q)
    (f : Fin (q + 1) → α) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin (q + 1) ↦ m ≤ j.val), f j =
      (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val), f j.castSucc) * f (Fin.last q) := by
  simp only [Finset.prod_filter, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last, hm,
    ↓reduceIte]

private lemma ae_Gamma_linear_ne_zero (σ : ℝ) (w : ℂ) {r : ℝ} (hr : r ≠ 0) :
    ∀ᵐ y : ℝ, Complex.Gamma (w + (r : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
  have hae : ∀ᵐ y : ℝ, y ≠ -w.im / r := by rw [ae_iff]; simp
  filter_upwards [hae] with y hy
  refine Complex.Gamma_ne_zero fun k hk ↦ hy ?_
  have him := congrArg Complex.im hk
  simp only [add_im, mul_im, ofReal_re, ofReal_im, add_re, mul_re, I_re, I_im, mul_zero,
    add_zero, zero_mul, neg_im, natCast_im, neg_zero] at him
  rw [eq_div_iff hr]; linarith

/-- Pointwise cancellation of a matching upper-left parameter `Fin.cons c a` and lower-right
parameter `Fin.snoc b c` (for $m \le q$) whenever $\Gamma(1 - c_1 - c_2 s) \neq 0$. -/
theorem foxHMellinIntegrand_cons_snoc {m n p q : ℕ} (hm : m ≤ q) (c : ℂ × ℝ)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) {s : ℂ}
    (hΓ : Complex.Gamma (1 - c.1 - (c.2 : ℂ) * s) ≠ 0) :
    foxHMellinIntegrand m (n + 1) (Fin.cons c a) (Fin.snoc b c) s =
      foxHMellinIntegrand m n a b s := by
  rw [foxHMellinIntegrand_apply, foxHMellinIntegrand_apply, prod_filter_castSucc_lt hm,
    prod_filter_succ_lt, prod_filter_succ_ge, prod_filter_castSucc_ge hm]
  simp only [Fin.snoc_castSucc, Fin.cons_zero, Fin.cons_succ, Fin.snoc_last]
  have hmul : ∀ x y u v w : ℂ, w ≠ 0 → (x * (w * y)) / (u * (v * w)) = (x * y) / (u * v) := by
    intro x y u v w hw
    rw [show x * (w * y) = (x * y) * w by ring, show u * (v * w) = (u * v) * w by ring]
    exact mul_div_mul_right (x * y) (u * v) hw
  exact hmul _ _ _ _ _ hΓ

/-- Order-reduction identity $H^{m,n+1}_{p+1,q+1} = H^{m,n}_{p,q}$ cancelling a matching
upper-left parameter `Fin.cons c a` and lower-right parameter `Fin.snoc b c` when $m \le q$ and
$c_2 \neq 0$. -/
theorem foxHMellin_cons_snoc (σ : ℝ) {m n p q : ℕ} (hm : m ≤ q) (c : ℂ × ℝ) (hc : c.2 ≠ 0)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (z : ℝ) :
    foxHMellin σ m (n + 1) (Fin.cons c a) (Fin.snoc b c) z = foxHMellin σ m n a b z := by
  refine foxHMellin_congr_ae ?_
  filter_upwards [ae_Gamma_linear_ne_zero σ (1 - c.1) (neg_ne_zero.mpr hc)] with y hy
  refine foxHMellinIntegrand_cons_snoc hm c a b ?_
  simpa [sub_eq_add_neg, neg_mul] using hy

/-- Pointwise cancellation of a matching upper-right parameter `Fin.snoc a c` and lower-left
parameter `Fin.cons c b` (for $n \le p$) whenever $\Gamma(c_1 + c_2 s) \neq 0$. -/
theorem foxHMellinIntegrand_snoc_cons {m n p q : ℕ} (hn : n ≤ p) (c : ℂ × ℝ)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) {s : ℂ}
    (hΓ : Complex.Gamma (c.1 + (c.2 : ℂ) * s) ≠ 0) :
    foxHMellinIntegrand (m + 1) n (Fin.snoc a c) (Fin.cons c b) s =
      foxHMellinIntegrand m n a b s := by
  rw [foxHMellinIntegrand_apply, foxHMellinIntegrand_apply, prod_filter_succ_lt,
    prod_filter_castSucc_lt hn, prod_filter_castSucc_ge hn, prod_filter_succ_ge]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
  have hmul : ∀ w x y u v : ℂ, w ≠ 0 → ((w * x) * y) / ((u * w) * v) = (x * y) / (u * v) := by
    intro w x y u v hw
    rw [show (w * x) * y = (x * y) * w by ring, show (u * w) * v = (u * v) * w by ring]
    exact mul_div_mul_right (x * y) (u * v) hw
  exact hmul _ _ _ _ _ hΓ

/-- Order-reduction identity $H^{m+1,n}_{p+1,q+1} = H^{m,n}_{p,q}$ cancelling a matching
upper-right parameter `Fin.snoc a c` and lower-left parameter `Fin.cons c b` when $n \le p$ and
$c_2 \neq 0$. -/
theorem foxHMellin_snoc_cons (σ : ℝ) {m n p q : ℕ} (hn : n ≤ p) (c : ℂ × ℝ) (hc : c.2 ≠ 0)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (z : ℝ) :
    foxHMellin σ (m + 1) n (Fin.snoc a c) (Fin.cons c b) z = foxHMellin σ m n a b z := by
  refine foxHMellin_congr_ae ?_
  filter_upwards [ae_Gamma_linear_ne_zero σ c.1 hc] with y hy
  exact foxHMellinIntegrand_snoc_cons hn c a b hy

/-! ### Mellin-Inversion Bridge and Stirling Vertical Integrability -/

/-- Mellin-inversion bridge for `Complex.foxHMellin`: if `f : ℝ → ℂ` is continuous at $z > 0$,
`MellinConvergent` at $\sigma$, and its Mellin transform agrees along
$\sigma + \mathrm{i}\mathbb{R}$ with a `VerticalIntegrable` Fox $H$-kernel, then
`foxHMellin σ m n a b z = f z`. -/
theorem eq_foxHMellin_of_mellin_eq {σ z : ℝ} {m n p q : ℕ} {a : Fin p → ℂ × ℝ}
    {b : Fin q → ℂ × ℝ} {f : ℝ → ℂ} (hz : 0 < z) (hcont : ContinuousAt f z)
    (hconv : MellinConvergent f σ) (hvert : VerticalIntegrable (foxHMellinIntegrand m n a b) σ)
    (hmellin : ∀ y : ℝ,
      mellin f (σ + y * Complex.I) = foxHMellinIntegrand m n a b (σ + y * Complex.I)) :
    foxHMellin σ m n a b z = f z := by
  have hvert_m : VerticalIntegrable (mellin f) σ :=
    hvert.congr (Filter.Eventually.of_forall fun y ↦ (hmellin y).symm)
  rw [foxHMellin_apply, ← mellinInv_mellin_eq σ f hz hconv hvert_m hcont, mellinInv, mellinInv]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [hmellin y]

/-- Explicit Gamma-ratio form of the $(3, 0, 1, 3)$ Fox $H$-kernel with upper parameter
$(a_1, \alpha)$ and lower parameters $((b_1, \alpha), (b_2, 1), (b_3, 1))$. -/
theorem foxHMellinIntegrand_three_zero_one_three (a₁ b₁ b₂ b₃ : ℂ) (α : ℝ) (s : ℂ) :
    foxHMellinIntegrand 3 0 ![(a₁, α)] ![(b₁, α), (b₂, 1), (b₃, 1)] s =
      (Complex.Gamma (b₁ + (α : ℂ) * s) * Complex.Gamma (b₂ + s) * Complex.Gamma (b₃ + s)) /
        Complex.Gamma (a₁ + (α : ℂ) * s) := by
  have hb_lt : Finset.univ.filter (fun j : Fin 3 ↦ j.val < 3) = Finset.univ := by decide
  have hb_ge : Finset.univ.filter (fun j : Fin 3 ↦ 3 ≤ j.val) = ∅ := by decide
  have ha_lt : Finset.univ.filter (fun i : Fin 1 ↦ i.val < 0) = ∅ := by decide
  have ha_ge : Finset.univ.filter (fun i : Fin 1 ↦ 0 ≤ i.val) = Finset.univ := by decide
  rw [foxHMellinIntegrand_apply, hb_lt, hb_ge, ha_lt, ha_ge, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Finset.prod_empty, mul_one, Fin.prod_univ_one, ofReal_one, one_mul]

private lemma continuous_Gamma_add_mul_I_of_pos {r : ℝ} (hr : 0 < r) :
    Continuous (fun t : ℝ ↦ Complex.Gamma ((r : ℂ) + (t : ℂ) * Complex.I)) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  refine (differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
  have hre := congrArg Complex.re hm
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, neg_re,
    natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Stirling vertical integrability for the $(3, 0, 1, 3)$ Fox $H$-kernel with balanced
$\alpha$-scaled Gamma ratio $\Gamma(b_1 + \alpha s) / \Gamma(a_1 + \alpha s)$ and two unit-scaled
numerator factors $\Gamma(b_2 + s)\,\Gamma(b_3 + s)$ in the right half-plane. -/
theorem verticalIntegrable_foxHMellinIntegrand_three_zero_one_three
    {a₁ b₁ b₂ b₃ : ℂ} {α σ : ℝ} (hα : 0 < α)
    (ha₁_im : a₁.im = 0) (hb₁_im : b₁.im = 0) (hb₂_im : b₂.im = 0) (hb₃_im : b₃.im = 0)
    (hb₁ : 0 < b₁.re + α * σ) (hb₂ : 0 < b₂.re + σ) (hb₃ : 0 < b₃.re + σ)
    (ha₁ : 0 < a₁.re + α * σ) :
    VerticalIntegrable (foxHMellinIntegrand 3 0 ![(a₁, α)] ![(b₁, α), (b₂, 1), (b₃, 1)]) σ := by
  set A₁ : ℝ := a₁.re + α * σ
  set B₁ : ℝ := b₁.re + α * σ
  set B₂ : ℝ := b₂.re + σ
  set B₃ : ℝ := b₃.re + σ
  set g : ℝ → ℂ := fun y ↦
    (Complex.Gamma ((B₁ : ℂ) + ((α * y : ℝ) : ℂ) * Complex.I) *
      Complex.Gamma ((B₂ : ℂ) + (y : ℂ) * Complex.I) *
      Complex.Gamma ((B₃ : ℂ) + (y : ℂ) * Complex.I)) /
      Complex.Gamma ((A₁ : ℂ) + ((α * y : ℝ) : ℂ) * Complex.I)
  have hline : ∀ y : ℝ,
      foxHMellinIntegrand 3 0 ![(a₁, α)] ![(b₁, α), (b₂, 1), (b₃, 1)] (σ + y * Complex.I) =
        g y := by
    intro y
    have hlin : ∀ (w : ℂ) (r : ℝ), w.im = 0 →
        w + (r : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I) =
          ((w.re + r * σ : ℝ) : ℂ) + ((r * y : ℝ) : ℂ) * Complex.I := by
      intro w r hw; apply Complex.ext <;> simp [hw]
    rw [foxHMellinIntegrand_three_zero_one_three, hlin b₁ α hb₁_im, hlin a₁ α ha₁_im]
    have hb2_eq := hlin b₂ 1 hb₂_im
    have hb3_eq := hlin b₃ 1 hb₃_im
    simp only [ofReal_one, one_mul] at hb2_eq hb3_eq; rw [hb2_eq, hb3_eq]
  have hg_cont : Continuous g := by
    refine Continuous.div ?_
      ((continuous_Gamma_add_mul_I_of_pos ha₁).comp (continuous_const.mul continuous_id))
      fun y ↦ Complex.Gamma_ne_zero_of_re_pos (by simp [ha₁])
    exact (((continuous_Gamma_add_mul_I_of_pos hb₁).comp
      (continuous_const.mul continuous_id)).mul
      (continuous_Gamma_add_mul_I_of_pos hb₂)).mul (continuous_Gamma_add_mul_I_of_pos hb₃)
  set R : ℝ := max 1 α⁻¹
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hg_cont.continuousOn
  set M' : ℝ := max M 0
  obtain ⟨_, c₂, _, hc₂_pos, hdiv⟩ := Complex.exists_vertical_Gamma_div_bounds B₁ A₁
  set k : ℕ := ⌈max 0 (B₁ - A₁)⌉₊
  obtain ⟨C₂, hC₂⟩ := Complex.exists_norm_Gamma_le_mul_inv_one_add_sq_pow (σ := B₂)
    (fun n hn ↦ by linarith [hb₂, Nat.cast_nonneg (α := ℝ) n]) (k + 1)
  set C₂' : ℝ := max C₂ 0
  set K : ℝ := max (M' * (1 + R ^ 2)) (c₂ * α ^ k * C₂' * Real.Gamma B₃)
  refine ((integrable_inv_one_add_sq.const_mul K).mono' hg_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)).congr
    (Filter.Eventually.of_forall fun y ↦ (hline y).symm)
  have hy2_pos : 0 < 1 + y ^ 2 := by positivity
  by_cases hyR : |y| ≤ R
  · have hgy : ‖g y‖ ≤ M' := (hM y (abs_le.mp hyR)).trans (le_max_left _ _)
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsq : 1 + y ^ 2 ≤ 1 + R ^ 2 := by
      nlinarith [sq_le_sq.mpr (show |y| ≤ |R| by rwa [abs_of_pos hR0])]
    calc ‖g y‖ = ‖g y‖ * 1 := (mul_one _).symm
      _ ≤ M' * ((1 + R ^ 2) * (1 + y ^ 2)⁻¹) :=
          mul_le_mul hgy ((le_mul_inv_iff₀ hy2_pos).mpr (by linarith)) zero_le_one
            (le_max_right _ _)
      _ = (M' * (1 + R ^ 2)) * (1 + y ^ 2)⁻¹ := by ring
      _ ≤ K * (1 + y ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hy2_pos.le)
  · push Not at hyR
    have hαy : 1 ≤ |α * y| := by
      rw [abs_mul, abs_of_pos hα]
      calc (1 : ℝ) = α * α⁻¹ := (mul_inv_cancel₀ hα.ne').symm
        _ ≤ α * R := mul_le_mul_of_nonneg_left (le_max_right 1 α⁻¹) hα.le
        _ ≤ α * |y| := mul_le_mul_of_nonneg_left hyR.le hα.le
    have hquot : ‖Complex.Gamma ((B₁ : ℂ) + ((α * y : ℝ) : ℂ) * Complex.I) /
        Complex.Gamma ((A₁ : ℂ) + ((α * y : ℝ) : ℂ) * Complex.I)‖ ≤
        c₂ * (α ^ k * (1 + y ^ 2) ^ k) := by
      have hexp : B₁ - A₁ ≤ (k : ℝ) := (le_max_right 0 (B₁ - A₁)).trans (Nat.le_ceil _)
      have hrpow : |α * y| ^ (B₁ - A₁) ≤ α ^ k * |y| ^ k := by
        calc |α * y| ^ (B₁ - A₁) ≤ |α * y| ^ (k : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hαy hexp
          _ = α ^ k * |y| ^ k := by rw [Real.rpow_natCast, abs_mul, abs_of_pos hα, mul_pow]
      have hpow : |y| ^ k ≤ (1 + y ^ 2) ^ k :=
        pow_le_pow_left₀ (abs_nonneg y) (by nlinarith [sq_abs y]) k
      exact ((hdiv (α * y) hαy).2).trans (mul_le_mul_of_nonneg_left
        (hrpow.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) hc₂_pos.le)
    have hb2_le : ‖Complex.Gamma ((B₂ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C₂' * ((1 + y ^ 2) ^ (k + 1))⁻¹ :=
      (hC₂ y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hb3_le : ‖Complex.Gamma ((B₃ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.Gamma B₃ := by
      simpa using Complex.norm_Gamma_le_Gamma_re (s := (B₃ : ℂ) + (y : ℂ) * Complex.I)
        (by simp [hb₃])
    have hnorm_eq : ‖g y‖ =
        ‖Complex.Gamma ((B₁ : ℂ) + ((α * y : ℝ) : ℂ) * Complex.I) /
          Complex.Gamma ((A₁ : ℂ) + ((α * y : ℝ) : ℂ) * Complex.I)‖ *
        ‖Complex.Gamma ((B₂ : ℂ) + (y : ℂ) * Complex.I)‖ *
        ‖Complex.Gamma ((B₃ : ℂ) + (y : ℂ) * Complex.I)‖ := by
      dsimp [g]; rw [norm_div, norm_mul, norm_mul, norm_div]; ring
    have hΓ3_nn : 0 ≤ Real.Gamma B₃ := (Real.Gamma_pos_of_pos hb₃).le
    have hC₂'_nn : 0 ≤ C₂' := le_max_right _ _
    calc ‖g y‖
        ≤ (c₂ * (α ^ k * (1 + y ^ 2) ^ k)) * (C₂' * ((1 + y ^ 2) ^ (k + 1))⁻¹) *
            Real.Gamma B₃ := by
          rw [hnorm_eq]
          exact mul_le_mul (mul_le_mul hquot hb2_le (norm_nonneg _) (by positivity))
            hb3_le (norm_nonneg _) (by positivity)
      _ = (c₂ * α ^ k * C₂' * Real.Gamma B₃) * (1 + y ^ 2)⁻¹ := by
          rw [pow_succ (1 + y ^ 2) k, mul_inv,
            show (c₂ * (α ^ k * (1 + y ^ 2) ^ k)) *
              (C₂' * (((1 + y ^ 2) ^ k)⁻¹ * (1 + y ^ 2)⁻¹)) * Real.Gamma B₃ =
              (c₂ * α ^ k * C₂' * Real.Gamma B₃) *
                ((1 + y ^ 2) ^ k * ((1 + y ^ 2) ^ k)⁻¹) * (1 + y ^ 2)⁻¹ by ring,
            mul_inv_cancel₀ (pow_ne_zero k hy2_pos.ne'), mul_one]
      _ ≤ K * (1 + y ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hy2_pos.le)

/-! ### Pole Behavior and Hypothesis-Sharpness Witnesses -/

/-- At every nonpositive integer $-k$ ($k \in \mathbb{N}$), the exponential Fox $H$-kernel
$\mathcal{H}^{1,0}_{0,1}(-k) = \Gamma(-k)$ vanishes under Mathlib's totalized division. -/
theorem foxHMellinIntegrand_one_zero_zero_one_neg_nat (k : ℕ) :
    foxHMellinIntegrand 1 0 ![] ![(0, 1)] (-(k : ℂ)) = 0 := by
  rw [foxHMellinIntegrand_one_zero_zero_one]
  exact Complex.Gamma_neg_nat_eq_zero k

/-- Whenever $\sigma \neq 0$, $(0 : \mathbb{C})^{-(\sigma + \mathrm{i}y)} = 0$ along the entire
vertical line, so `Complex.foxHMellin` vanishes at $z = 0$. -/
theorem foxHMellin_zero_of_ne_zero {σ : ℝ} (hσ : σ ≠ 0) (m n : ℕ) {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) :
    foxHMellin σ m n a b 0 = 0 := by
  rw [foxHMellin_eq_integral]
  have hzero : ∀ y : ℝ, ((0 : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) = 0 := fun y ↦ by
    rw [ofReal_zero]
    exact zero_cpow fun h ↦ hσ (by simpa using congrArg Complex.re h)
  simp_rw [hzero]; simp

/-- Sharpness of $0 < z$ in `Complex.foxHMellin_one_zero_zero_one_exp`: at $z = 0$, for every
$\sigma > 0$, `foxHMellin σ 1 0 ![] ![(0, 1)] 0 = 0 ≠ exp (-0)`. -/
theorem foxHMellin_one_zero_zero_one_zero_ne_exp {σ : ℝ} (hσ : 0 < σ) :
    foxHMellin σ 1 0 ![] ![(0, 1)] 0 ≠ Real.exp (-0) := by
  rw [foxHMellin_zero_of_ne_zero hσ.ne']; simp

/-- Sharpness of $c_2 \neq 0$ in `Complex.foxHMellin_cons_snoc`: with $c = (1, 0)$, the factor
$\Gamma(0) = 0$ annihilates the integrand, whereas $H^{1,0}_{0,1}[1 \mid - ; (0, 1)] =
\mathrm{e}^{-1} \neq 0$. -/
theorem foxHMellin_cons_snoc_ne_of_snd_eq_zero :
    foxHMellin 1 1 1 (Fin.cons ((1 : ℂ), (0 : ℝ)) ![]) (Fin.snoc ![(0, 1)] ((1 : ℂ), (0 : ℝ))) 1 ≠
      foxHMellin 1 1 0 ![] ![(0, 1)] 1 := by
  have hlhs : foxHMellin 1 1 1 (Fin.cons ((1 : ℂ), (0 : ℝ)) ![])
      (Fin.snoc ![(0, 1)] ((1 : ℂ), (0 : ℝ))) 1 = 0 := by
    rw [foxHMellin_eq_integral]
    have hzero : ∀ y : ℝ, foxHMellinIntegrand 1 1 (Fin.cons ((1 : ℂ), (0 : ℝ)) ![])
        (Fin.snoc ![(0, 1)] ((1 : ℂ), (0 : ℝ))) (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = 0 := by
      intro y
      rw [foxHMellinIntegrand_apply, prod_filter_succ_lt]
      simp [Complex.Gamma_zero]
    simp_rw [hzero]; simp
  rw [hlhs, foxHMellin_one_zero_zero_one_exp zero_lt_one zero_lt_one]
  exact (ofReal_ne_zero.mpr (Real.exp_pos (-1)).ne').symm

end Complex

namespace Real

/-! ### Real-Valued Fox H-Function -/

/-- Real part of the vertical-line Fox $H$-function `Complex.foxHMellin`. -/
noncomputable def foxHMellin (σ : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (z : ℝ) : ℝ :=
  (Complex.foxHMellin σ m n a b z).re

/-- Unapplied function-level unfolding of `Real.foxHMellin`. -/
theorem foxHMellin_def (σ : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) :
    foxHMellin σ m n a b = fun z : ℝ ↦ (Complex.foxHMellin σ m n a b z).re := by rfl

/-- Pointwise unfolding of `Real.foxHMellin`. -/
@[simp]
theorem foxHMellin_apply (σ : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (z : ℝ) :
    foxHMellin σ m n a b z = (Complex.foxHMellin σ m n a b z).re := by rfl

/-- Real exponential specialization $H^{1,0}_{0,1}[z \mid - ; (0, 1)] = \mathrm{e}^{-z}$ for
$\sigma > 0$ and $z > 0$. -/
theorem foxHMellin_one_zero_zero_one_exp {σ z : ℝ} (hσ : 0 < σ) (hz : 0 < z) :
    foxHMellin σ 1 0 ![] ![(0, 1)] z = Real.exp (-z) := by
  rw [foxHMellin_apply, Complex.foxHMellin_one_zero_zero_one_exp hσ hz, Complex.ofReal_re]

/-- Argument inversion identity for `Real.foxHMellin` at $z > 0$. -/
theorem foxHMellin_inv (σ : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    {z : ℝ} (hz : 0 < z) :
    foxHMellin σ m n a b z⁻¹ =
      foxHMellin (-σ) n m (fun j ↦ (1 - (b j).1, (b j).2)) (fun i ↦ (1 - (a i).1, (a i).2)) z := by
  rw [foxHMellin_apply, Complex.foxHMellin_inv σ m n a b hz, foxHMellin_apply]

/-- Positive power scaling identity for `Real.foxHMellin` at $c > 0$ and $z > 0$. -/
theorem foxHMellin_rpow (σ : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    {c z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    foxHMellin σ m n a b (z ^ c) =
      c⁻¹ * foxHMellin (c * σ) m n (fun i ↦ ((a i).1, (a i).2 / c))
        (fun j ↦ ((b j).1, (b j).2 / c)) z := by
  rw [foxHMellin_apply, Complex.foxHMellin_rpow σ m n a b hc hz, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, foxHMellin_apply]

/-- Real Mellin-inversion bridge: if `f : ℝ → ℝ` is continuous at $z > 0$ and its complexified
Mellin transform is `MellinConvergent` at $\sigma$ and agrees on $\sigma + \mathrm{i}\mathbb{R}$
with a `VerticalIntegrable` Fox $H$-kernel, then `Real.foxHMellin σ m n a b z = f z`. -/
theorem eq_foxHMellin_of_mellin_eq {σ z : ℝ} {m n p q : ℕ} {a : Fin p → ℂ × ℝ}
    {b : Fin q → ℂ × ℝ} {f : ℝ → ℝ} (hz : 0 < z) (hcont : ContinuousAt f z)
    (hconv : MellinConvergent (fun t : ℝ ↦ (f t : ℂ)) σ)
    (hvert : Complex.VerticalIntegrable (Complex.foxHMellinIntegrand m n a b) σ)
    (hmellin : ∀ y : ℝ,
      mellin (fun t : ℝ ↦ (f t : ℂ)) (σ + y * Complex.I) =
        Complex.foxHMellinIntegrand m n a b (σ + y * Complex.I)) :
    foxHMellin σ m n a b z = f z := by
  have hcontC : ContinuousAt (fun t : ℝ ↦ (f t : ℂ)) z :=
    Complex.continuous_ofReal.continuousAt.comp hcont
  rw [foxHMellin_apply, Complex.eq_foxHMellin_of_mellin_eq hz hcontC hconv hvert hmellin,
    Complex.ofReal_re]

/-- Concrete evaluation $H^{1,0}_{0,1}[1 \mid - ; (0, 1)] = \mathrm{e}^{-1}$ at $\sigma = 1$. -/
theorem foxHMellin_one_zero_zero_one_one : foxHMellin 1 1 0 ![] ![(0, 1)] 1 = Real.exp (-1) := by
  exact foxHMellin_one_zero_zero_one_exp zero_lt_one zero_lt_one

/-- Strict positivity $0 < H^{1,0}_{0,1}[z \mid - ; (0, 1)]$ for $\sigma > 0$ and $z > 0$. -/
theorem foxHMellin_one_zero_zero_one_pos {σ z : ℝ} (hσ : 0 < σ) (hz : 0 < z) :
    0 < foxHMellin σ 1 0 ![] ![(0, 1)] z := by
  rw [foxHMellin_one_zero_zero_one_exp hσ hz]
  exact Real.exp_pos (-z)

end Real
