module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mellin--Barnes Integrals, Fox $H$-Functions, and Meijer $G$-Functions

This module defines the Mellin--Barnes Gamma-ratio kernel `Complex.mellinBarnesKernel`, Fox's
$H$-function `Complex.foxH`, and Meijer's $G$-function `Complex.meijerG` along vertical contours
$\mathrm{Re}(s) = c$, proves their basic `@[simp]` specializations and scaling laws, evaluates
$G_{0,1}^{1,0}$, establishes the Mellin--Barnes and Meijer $G_{1,2}^{1,1}$ representations of
`TauCeti.lowerIncompleteGamma` and `Real.upperIncompleteGamma`, and provides positive and
contour-sharpness benchmark witnesses.

## Main declarations

* `Complex.mellinBarnesKernel`, `Complex.foxH`, `Complex.meijerG`: Mellin--Barnes kernel, Fox's
  $H_{p,q}^{m,n}$, and Meijer's $G_{p,q}^{m,n}$ with `_def`, `_eq_contour`, `_eq_integral`,
  `@[simp]` specializations, power helpers `Complex.ofReal_rpow_cpow` and
  `Complex.ofReal_mul_rpow_cpow`, and scaling laws `Complex.foxH_const_mul`,
  `Complex.foxH_mul_rpow`, and `Complex.foxH_rpow_arg`.
* `Complex.meijerG_zero_one_one_zero`: closed-form evaluation $G_{0,1}^{1,0}(x \mid 0) = e^{-x}$.
* `Complex.lowerIncompleteGamma_eq_mellinBarnes`, `Complex.lowerIncompleteGamma_eq_meijerG`,
  `Complex.upperIncompleteGamma_eq_neg_meijerG`, `Real.lowerIncompleteGamma_eq_meijerG`,
  `Real.lowerIncompleteGamma_eq_mellinBarnes`: Mellin--Barnes and Meijer $G_{1,2}^{1,1}$ identities
  for $\gamma(a, x)$ and $\Gamma(a, x)$.
* `Complex.meijerG_zero_one_one_zero_one`, `Complex.meijerG_one_two_one_one_neg_contour`,
  `Complex.meijerG_one_two_one_one_boundary_pole`, `Real.lowerIncompleteGamma_one_one_eq_meijerG`:
  positive and contour-strip sharpness witnesses.
-/

@[expose] public section

noncomputable section

open Real Filter MeasureTheory Set
open scoped Topology Interval

namespace Complex

/-! ### Mellin--Barnes kernel, Fox $H$-function, and Meijer $G$-function -/

/-- The Mellin--Barnes Gamma-ratio kernel of Fox's $H$-function $H_{p,q}^{m,n}$ at
$s \in \mathbb{C}$, given by
$$\frac{\prod_{j < m} \Gamma(b_j - B_j s) \prod_{i < n} \Gamma(1 - a_i + A_i s)}
{\prod_{j \ge m} \Gamma(1 - b_j + B_j s) \prod_{i \ge n} \Gamma(a_i - A_i s)}.$$ -/
def mellinBarnesKernel (p q m n : ℕ) (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (s : ℂ) : ℂ :=
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < m),
      Gamma ((b j).1 - ((b j).2 : ℂ) * s)) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ (i : ℕ) < n),
      Gamma (1 - (a i).1 + ((a i).2 : ℂ) * s))) /
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ (j : ℕ)),
      Gamma (1 - (b j).1 + ((b j).2 : ℂ) * s)) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ (i : ℕ)),
      Gamma ((a i).1 - ((a i).2 : ℂ) * s)))

/-- Unfolding lemma for `Complex.mellinBarnesKernel`. -/
theorem mellinBarnesKernel_def (p q m n : ℕ) (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (s : ℂ) :
    mellinBarnesKernel p q m n a b s =
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < m),
          Gamma ((b j).1 - ((b j).2 : ℂ) * s)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ (i : ℕ) < n),
          Gamma (1 - (a i).1 + ((a i).2 : ℂ) * s))) /
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ (j : ℕ)),
          Gamma (1 - (b j).1 + ((b j).2 : ℂ) * s)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ (i : ℕ)),
          Gamma ((a i).1 - ((a i).2 : ℂ) * s))) :=
  rfl

/-- Parameter congruence for `Complex.mellinBarnesKernel`. -/
theorem mellinBarnesKernel_congr {p q m n : ℕ}
    {a a' : Fin p → ℂ × ℝ} {b b' : Fin q → ℂ × ℝ} {s s' : ℂ}
    (ha1 : ∀ i : Fin p, (i : ℕ) < n →
      1 - (a i).1 + ((a i).2 : ℂ) * s = 1 - (a' i).1 + ((a' i).2 : ℂ) * s')
    (ha2 : ∀ i : Fin p, n ≤ (i : ℕ) →
      (a i).1 - ((a i).2 : ℂ) * s = (a' i).1 - ((a' i).2 : ℂ) * s')
    (hb1 : ∀ j : Fin q, (j : ℕ) < m →
      (b j).1 - ((b j).2 : ℂ) * s = (b' j).1 - ((b' j).2 : ℂ) * s')
    (hb2 : ∀ j : Fin q, m ≤ (j : ℕ) →
      1 - (b j).1 + ((b j).2 : ℂ) * s = 1 - (b' j).1 + ((b' j).2 : ℂ) * s') :
    mellinBarnesKernel p q m n a b s = mellinBarnesKernel p q m n a' b' s' := by
  rw [mellinBarnesKernel_def, mellinBarnesKernel_def]
  refine congrArg₂ (· / ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_) <;>
    refine Finset.prod_congr rfl fun x hx ↦ congrArg Gamma ?_
  · exact hb1 x (Finset.mem_filter.1 hx).2
  · exact ha1 x (Finset.mem_filter.1 hx).2
  · exact hb2 x (Finset.mem_filter.1 hx).2
  · exact ha2 x (Finset.mem_filter.1 hx).2

/-- Fox's $H$-function $H_{p,q}^{m,n}$ along the vertical Mellin--Barnes contour
$\mathrm{Re}(s) = c$:
$$H_{p,q}^{m,n}\left[ z \,\middle|\, \begin{matrix} (a_i, A_i) \\ (b_j, B_j) \end{matrix}
\right] = \frac{1}{2\pi} \int_{-\infty}^{\infty} \Theta_{p,q}^{m,n}(c + i t)\, z^{c + i t}\,dt.$$ -/
def foxH (p q m n : ℕ) (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (c : ℝ) (z : ℂ) : ℂ :=
  (2 * (π : ℂ))⁻¹ * ∫ t : ℝ, mellinBarnesKernel p q m n a b (c + t * I) * z ^ (c + t * I)

/-- Unfolding lemma for `Complex.foxH`. -/
theorem foxH_def (p q m n : ℕ) (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (c : ℝ) (z : ℂ) :
    foxH p q m n a b c z =
      (2 * (π : ℂ))⁻¹ *
        ∫ t : ℝ, mellinBarnesKernel p q m n a b (c + t * I) * z ^ (c + t * I) :=
  rfl

/-- Equivalent contour-differential form of `Complex.foxH` with $ds = i\,dt$ and prefactor
$(2\pi i)^{-1}$. -/
theorem foxH_eq_contour (p q m n : ℕ) (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (c : ℝ)
    (z : ℂ) :
    foxH p q m n a b c z =
      (2 * (π : ℂ) * I)⁻¹ *
        ∫ t : ℝ, mellinBarnesKernel p q m n a b (c + t * I) * z ^ (c + t * I) * I := by
  rw [foxH_def]
  have hint :
      ∫ t : ℝ, mellinBarnesKernel p q m n a b (c + t * I) * z ^ (c + t * I) * I =
        I * ∫ t : ℝ, mellinBarnesKernel p q m n a b (c + t * I) * z ^ (c + t * I) := by
    simp_rw [mul_comm _ I, ← smul_eq_mul, integral_smul]
  have hpi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [hint, ← mul_assoc]; congr 1; field_simp [hpi, I_ne_zero]

/-- Meijer's $G$-function $G_{p,q}^{m,n}$ along the vertical contour $\mathrm{Re}(s) = c$,
defined as the unit-scaling specialization $A_i = B_j = 1$ of Fox's $H$-function. -/
def meijerG (p q m n : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  foxH p q m n (fun i ↦ (a i, 1)) (fun j ↦ (b j, 1)) c z

/-- Unfolding lemma for `Complex.meijerG`. -/
theorem meijerG_def (p q m n : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (c : ℝ) (z : ℂ) :
    meijerG p q m n a b c z = foxH p q m n (fun i ↦ (a i, 1)) (fun j ↦ (b j, 1)) c z :=
  rfl

/-- Integral representation of `Complex.meijerG`. -/
theorem meijerG_eq_integral (p q m n : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (c : ℝ)
    (z : ℂ) :
    meijerG p q m n a b c z =
      (2 * (π : ℂ))⁻¹ *
        ∫ t : ℝ, mellinBarnesKernel p q m n (fun i ↦ (a i, 1)) (fun j ↦ (b j, 1)) (c + t * I) *
          z ^ (c + t * I) :=
  rfl

@[simp]
theorem foxH_zero (p q m n : ℕ) (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (c : ℝ) :
    foxH p q m n a b c 0 = 0 := by
  rw [foxH_def]
  have hae :
      (fun t : ℝ ↦ mellinBarnesKernel p q m n a b (c + t * I) * (0 : ℂ) ^ (c + t * I)) =ᵐ[volume]
        fun _ ↦ (0 : ℂ) := by
    filter_upwards [ae_iff.2 (by simp : volume {t : ℝ | ¬ t ≠ 0} = 0)] with t ht
    rw [zero_cpow (fun h ↦ ht (by simpa using congrArg im h)), mul_zero]
  rw [integral_congr_ae hae, integral_zero, mul_zero]

@[simp]
theorem meijerG_zero (p q m n : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (c : ℝ) :
    meijerG p q m n a b c 0 = 0 :=
  foxH_zero p q m n (fun i ↦ (a i, 1)) (fun j ↦ (b j, 1)) c

@[simp]
theorem mellinBarnesKernel_zero_m_zero_n (p q : ℕ) (a : Fin p → ℂ × ℝ)
    (b : Fin q → ℂ × ℝ) (s : ℂ) :
    mellinBarnesKernel p q 0 0 a b s =
      1 / ((∏ j : Fin q, Gamma (1 - (b j).1 + ((b j).2 : ℂ) * s)) *
        (∏ i : Fin p, Gamma ((a i).1 - ((a i).2 : ℂ) * s))) := by
  rw [mellinBarnesKernel_def]; simp

@[simp]
theorem mellinBarnesKernel_self_m_self_n (p q : ℕ) (a : Fin p → ℂ × ℝ)
    (b : Fin q → ℂ × ℝ) (s : ℂ) :
    mellinBarnesKernel p q q p a b s =
      (∏ j : Fin q, Gamma ((b j).1 - ((b j).2 : ℂ) * s)) *
        (∏ i : Fin p, Gamma (1 - (a i).1 + ((a i).2 : ℂ) * s)) := by
  rw [mellinBarnesKernel_def, Finset.filter_true_of_mem fun j _ ↦ j.isLt,
    Finset.filter_true_of_mem fun i _ ↦ i.isLt,
    Finset.filter_false_of_mem fun j _ ↦ not_le.2 j.isLt,
    Finset.filter_false_of_mem fun i _ ↦ not_le.2 i.isLt]; simp

theorem mellinBarnesKernel_zero_one_one_zero (a : Fin 0 → ℂ × ℝ) (b : Fin 1 → ℂ × ℝ)
    (s : ℂ) :
    mellinBarnesKernel 0 1 1 0 a b s = Gamma ((b 0).1 - ((b 0).2 : ℂ) * s) := by
  rw [mellinBarnesKernel_def, Finset.filter_true_of_mem fun j _ ↦ j.isLt,
    Finset.filter_false_of_mem fun j _ ↦ not_le.2 j.isLt]; simp

@[simp]
theorem mellinBarnesKernel_one_two_one_one (a : Fin 1 → ℂ × ℝ) (b : Fin 2 → ℂ × ℝ)
    (s : ℂ) :
    mellinBarnesKernel 1 2 1 1 a b s =
      Gamma ((b 0).1 - ((b 0).2 : ℂ) * s) * Gamma (1 - (a 0).1 + ((a 0).2 : ℂ) * s) /
        Gamma (1 - (b 1).1 + ((b 1).2 : ℂ) * s) := by
  rw [mellinBarnesKernel_def,
    show Finset.univ.filter (fun j : Fin 2 ↦ (j : ℕ) < 1) = {0} by ext j; fin_cases j <;> simp,
    show Finset.univ.filter (fun i : Fin 1 ↦ (i : ℕ) < 1) = {0} by ext i; fin_cases i; simp,
    show Finset.univ.filter (fun j : Fin 2 ↦ 1 ≤ (j : ℕ)) = {1} by ext j; fin_cases j <;> simp,
    show Finset.univ.filter (fun i : Fin 1 ↦ 1 ≤ (i : ℕ)) = ∅ by ext i; fin_cases i; simp]
  simp

@[simp]
theorem mellinBarnesKernel_two_three_one_two (a : Fin 2 → ℂ × ℝ) (b : Fin 3 → ℂ × ℝ)
    (s : ℂ) :
    mellinBarnesKernel 2 3 1 2 a b s =
      (Gamma ((b 0).1 - ((b 0).2 : ℂ) * s) *
        (Gamma (1 - (a 0).1 + ((a 0).2 : ℂ) * s) *
          Gamma (1 - (a 1).1 + ((a 1).2 : ℂ) * s))) /
      (Gamma (1 - (b 1).1 + ((b 1).2 : ℂ) * s) *
        Gamma (1 - (b 2).1 + ((b 2).2 : ℂ) * s)) := by
  rw [mellinBarnesKernel_def,
    show Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < 1) = {0} by ext j; fin_cases j <;> simp,
    show Finset.univ.filter (fun i : Fin 2 ↦ (i : ℕ) < 2) = {0, 1} by ext i; fin_cases i <;> simp,
    show Finset.univ.filter (fun j : Fin 3 ↦ 1 ≤ (j : ℕ)) = {1, 2} by ext j; fin_cases j <;> simp,
    show Finset.univ.filter (fun i : Fin 2 ↦ 2 ≤ (i : ℕ)) = ∅ by ext i; fin_cases i <;> simp]
  simp

/-- Scaling invariance of `Complex.foxH` under multiplication by a constant. -/
theorem foxH_const_mul (p q m n : ℕ) (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (c : ℝ) (z w : ℂ) :
    w * foxH p q m n a b c z =
      (2 * (π : ℂ))⁻¹ *
        ∫ t : ℝ, w * (mellinBarnesKernel p q m n a b (c + t * I) * z ^ (c + t * I)) := by
  rw [foxH_def, integral_const_mul]; ring

/-- Power-weight absorption for `Complex.foxH`: for `0 < x` and `σ : ℝ`,
$$x^\sigma H_{p,q}^{m,n}\left[ x \,\middle|\, \begin{matrix} (a_i, A_i) \\ (b_j, B_j) \end{matrix}
\right] = H_{p,q}^{m,n}\left[ x \,\middle|\,
\begin{matrix} (a_i + \sigma A_i, A_i) \\ (b_j + \sigma B_j, B_j) \end{matrix} \right]$$
along the shifted contour $\mathrm{Re}(s) = c + \sigma$. -/
theorem foxH_mul_rpow (p q m n : ℕ) (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (c : ℝ) {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    (x : ℂ) ^ (σ : ℂ) * foxH p q m n a b c x =
      foxH p q m n
        (fun i ↦ ((a i).1 + (σ : ℂ) * ((a i).2 : ℂ), (a i).2))
        (fun j ↦ ((b j).1 + (σ : ℂ) * ((b j).2 : ℂ), (b j).2))
        (c + σ) x := by
  rw [foxH_const_mul, foxH_def]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
  have hpow : (x : ℂ) ^ (σ : ℂ) * (x : ℂ) ^ ((c : ℂ) + t * I) =
      (x : ℂ) ^ (((c + σ : ℝ) : ℂ) + t * I) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.2 hx.ne')]; congr 1; push_cast; ring
  have hker := mellinBarnesKernel_congr (p := p) (q := q) (m := m) (n := n)
    (a := a) (a' := fun i ↦ ((a i).1 + (σ : ℂ) * ((a i).2 : ℂ), (a i).2))
    (b := b) (b' := fun j ↦ ((b j).1 + (σ : ℂ) * ((b j).2 : ℂ), (b j).2))
    (s := (c : ℂ) + t * I) (s' := ((c + σ : ℝ) : ℂ) + t * I)
    (fun i _ ↦ by push_cast; ring) (fun i _ ↦ by push_cast; ring)
    (fun j _ ↦ by push_cast; ring) (fun j _ ↦ by push_cast; ring)
  rw [hker, ← mul_assoc, mul_comm ((x : ℂ) ^ (σ : ℂ)), mul_assoc, hpow]

/-- Complex power law `((x ^ α : ℝ) : ℂ) ^ s = (x : ℂ) ^ ((α : ℂ) * s)` for `0 < x`. -/
theorem ofReal_rpow_cpow {x : ℝ} (hx : 0 < x) (α : ℝ) (s : ℂ) :
    ((x ^ α : ℝ) : ℂ) ^ s = (x : ℂ) ^ ((α : ℂ) * s) := by
  rw [ofReal_cpow hx.le, ← cpow_mul]
  · rw [← ofReal_log hx.le, ← ofReal_mul, ofReal_im]; exact neg_lt_zero.2 Real.pi_pos
  · rw [← ofReal_log hx.le, ← ofReal_mul, ofReal_im]; exact Real.pi_pos.le

/-- Complex power law `((A * x ^ α : ℝ) : ℂ) ^ s = (A : ℂ) ^ s * (x : ℂ) ^ ((α : ℂ) * s)` for
`0 < A` and `0 < x`. -/
theorem ofReal_mul_rpow_cpow {A x : ℝ} (hA : 0 < A) (hx : 0 < x) (α : ℝ) (s : ℂ) :
    ((A * x ^ α : ℝ) : ℂ) ^ s = (A : ℂ) ^ s * (x : ℂ) ^ ((α : ℂ) * s) := by
  rw [ofReal_mul, ofReal_mul_cpow hA.le, ofReal_rpow_cpow hx α s]

/-- Argument-power scaling for `Complex.foxH`: for `0 < x` and `0 < k`,
$$H_{p,q}^{m,n}\left[ x^k \,\middle|\, \begin{matrix} (a_i, A_i) \\ (b_j, B_j) \end{matrix}
\right] = \frac{1}{k} H_{p,q}^{m,n}\left[ x \,\middle|\,
\begin{matrix} (a_i, A_i / k) \\ (b_j, B_j / k) \end{matrix} \right]$$
along the scaled contour $\mathrm{Re}(s) = k c$. -/
theorem foxH_rpow_arg (p q m n : ℕ) (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (c : ℝ) {x k : ℝ} (hx : 0 < x) (hk : 0 < k) :
    foxH p q m n a b c ((x ^ k : ℝ) : ℂ) =
      (k : ℂ)⁻¹ *
        foxH p q m n
          (fun i ↦ ((a i).1, (a i).2 / k))
          (fun j ↦ ((b j).1, (b j).2 / k))
          (k * c) x := by
  rw [foxH_def, foxH_def]
  have hkC : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  have hcomp := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ mellinBarnesKernel p q m n (fun i ↦ ((a i).1, (a i).2 / k))
      (fun j ↦ ((b j).1, (b j).2 / k)) (((k * c : ℝ) : ℂ) + u * I) *
      (x : ℂ) ^ (((k * c : ℝ) : ℂ) + u * I)) k
  rw [abs_of_pos (inv_pos.2 hk), real_smul, ofReal_inv] at hcomp
  have hcongr :
      (∫ t : ℝ, mellinBarnesKernel p q m n (fun i ↦ ((a i).1, (a i).2 / k))
        (fun j ↦ ((b j).1, (b j).2 / k)) (((k * c : ℝ) : ℂ) + ((k * t : ℝ) : ℂ) * I) *
        (x : ℂ) ^ (((k * c : ℝ) : ℂ) + ((k * t : ℝ) : ℂ) * I)) =
      ∫ t : ℝ, mellinBarnesKernel p q m n a b ((c : ℂ) + t * I) *
        ((x ^ k : ℝ) : ℂ) ^ ((c : ℂ) + t * I) := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
    have hpow : (x : ℂ) ^ (((k * c : ℝ) : ℂ) + ((k * t : ℝ) : ℂ) * I) =
        ((x ^ k : ℝ) : ℂ) ^ ((c : ℂ) + t * I) := by
      rw [ofReal_rpow_cpow hx k ((c : ℂ) + t * I)]; congr 1; push_cast; ring
    have hker := mellinBarnesKernel_congr (p := p) (q := q) (m := m) (n := n)
      (a := fun i ↦ ((a i).1, (a i).2 / k)) (a' := a)
      (b := fun j ↦ ((b j).1, (b j).2 / k)) (b' := b)
      (s := ((k * c : ℝ) : ℂ) + ((k * t : ℝ) : ℂ) * I) (s' := (c : ℂ) + t * I)
      (fun i _ ↦ by push_cast; field_simp [hkC])
      (fun i _ ↦ by push_cast; field_simp [hkC])
      (fun j _ ↦ by push_cast; field_simp [hkC])
      (fun j _ ↦ by push_cast; field_simp [hkC])
    rw [hpow, hker]
  rw [hcongr] at hcomp; rw [hcomp]; ring

/-- Benchmark evaluation of Meijer's $G_{0,1}^{1,0}$ function: for `0 < x` and `c < 0`,
$$G_{0,1}^{1,0}\left( x \,\middle|\, \begin{matrix} - \\ 0 \end{matrix} \right) = e^{-x}.$$ -/
theorem meijerG_zero_one_one_zero {x c : ℝ} (hx : 0 < x) (hc : c < 0) :
    meijerG 0 1 1 0 ![] ![0] c x = Real.exp (-x) := by
  rw [meijerG_eq_integral]
  have hcongr :
      (fun t : ℝ ↦ mellinBarnesKernel 0 1 1 0 (fun i ↦ ((![]) i, 1))
        (fun j ↦ ((![0] : Fin 1 → ℂ) j, 1)) (c + t * I) * (x : ℂ) ^ (c + t * I)) =
      (fun t : ℝ ↦ (x : ℂ) ^ (-(((-c : ℝ) : ℂ) + ((-1 * t : ℝ) : ℂ) * I)) *
        Gamma (((-c : ℝ) : ℂ) + ((-1 * t : ℝ) : ℂ) * I)) := by
    ext t; simp only [mellinBarnesKernel_zero_one_one_zero, Matrix.cons_val_zero, ofReal_one,
      one_mul, zero_sub]; rw [mul_comm]; congr 2 <;> push_cast <;> ring
  have hneg := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ (x : ℂ) ^ (-(((-c : ℝ) : ℂ) + t * I)) * Gamma (((-c : ℝ) : ℂ) + t * I)) (-1 : ℝ)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
  rw [hcongr, hneg, integral_cpow_neg_mul_Gamma (by linarith : 0 < -c) hx]
  have hpi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  field_simp [hpi]

/-! ### Lower incomplete Gamma Mellin--Barnes and Meijer $G_{1,2}^{1,1}$ identities -/

/-- Continuity of $t \mapsto \Gamma(\sigma + i t)$ on $\mathbb{R}$ for `0 < σ`. -/
theorem continuous_Gamma_add_vertical {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun t : ℝ ↦ Gamma ((σ : ℂ) + t * I)) := by
  refine continuous_iff_continuousAt.2 fun t ↦
    (differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
  have hre := congrArg re hm
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    neg_re, natCast_re] at hre
  linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]

private lemma norm_Gamma_sub_vertical_le {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, ∀ t : ℝ, ‖Gamma ((σ : ℂ) - t * I)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  obtain ⟨C, hC⟩ := exists_norm_Gamma_le_mul_inv_one_add_sq_pow (σ := σ)
    (fun n h ↦ by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) 1
  exact ⟨C, fun t ↦ by
    simpa only [pow_one, neg_sq, ofReal_neg, neg_mul, sub_eq_add_neg] using hC (-t)⟩

/-- Set-integral compatibility between real and complex Bochner integrals. -/
theorem integral_ofReal_set {s : Set ℝ} (f : ℝ → ℝ) :
    (∫ u in s, (f u : ℂ)) = ((∫ u in s, f u : ℝ) : ℂ) := by
  simpa only [Complex.coe_algebraMap] using
    _root_.integral_ofReal (𝕜 := ℂ) (μ := volume.restrict s) (f := f)

/-- Product `AEStronglyMeasurable` criterion on `s ×ˢ univ` for `s ⊆ Ioi 0`. -/
theorem aestronglyMeasurable_prod_Ioi {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} {s : Set ℝ} (hs : s ⊆ Ioi 0)
    (hcont : ContinuousOn f (Ioi 0 ×ˢ univ)) :
    AEStronglyMeasurable f ((volume.restrict s).prod volume) := by
  have hasm := hcont.aestronglyMeasurable (μ := volume.prod volume)
    (measurableSet_Ioi.prod MeasurableSet.univ)
  have h1 : (volume.restrict s).prod (volume.restrict (univ : Set ℝ)) =
      ((volume : Measure ℝ).prod volume).restrict (s ×ˢ univ) :=
    Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) s univ
  rw [Measure.restrict_univ] at h1
  have hle :
      (volume.restrict s).prod (volume : Measure ℝ) ≤
        ((volume : Measure ℝ).prod volume).restrict (Ioi 0 ×ˢ univ) := by
    rw [h1]; exact Measure.restrict_mono (Set.prod_mono hs Subset.rfl) le_rfl
  exact hasm.mono_measure hle

/-- Almost-everywhere first-coordinate membership for `(volume.restrict s).prod volume`. -/
theorem ae_mem_prod_fst {s : Set ℝ} (hms : MeasurableSet s) :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict s).prod volume), p.1 ∈ s :=
  ((Measure.ae_prod_iff_ae_ae (hms.prod MeasurableSet.univ)).2
    ((ae_restrict_mem hms).mono fun _ hu ↦ Eventually.of_forall fun _ ↦ ⟨hu, trivial⟩)).mono
    fun _ hp ↦ hp.1

private lemma integrable_Gamma_sub_cpow_prod {a c : ℝ} (hca : c < a) {s : Set ℝ}
    (hs : s ⊆ Ioi 0) (hms : MeasurableSet s)
    (hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (c - 1)) s) :
    Integrable
      (Function.uncurry
        fun u t : ℝ ↦ Gamma ((a : ℂ) - ((c : ℂ) + t * I)) * (u : ℂ) ^ ((c : ℂ) + t * I - 1))
      ((volume.restrict s).prod volume) := by
  obtain ⟨C, hC⟩ := norm_Gamma_sub_vertical_le (by linarith : 0 < a - c)
  refine (hint_u.mul_prod (integrable_inv_one_add_sq.const_mul C)).mono' ?_ ?_
  · refine aestronglyMeasurable_prod_Ioi hs fun p hp ↦ ?_
    have hEq : (fun q : ℝ × ℝ ↦ Gamma ((a : ℂ) - ((c : ℂ) + q.2 * I))) =
        (fun t : ℝ ↦ Gamma (((a - c : ℝ) : ℂ) + (-t : ℝ) * I)) ∘ Prod.snd := by
      ext q; simp only [Function.comp_apply]; congr 1; push_cast; ring
    have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ Gamma ((a : ℂ) - ((c : ℂ) + q.2 * I))) p := by
      rw [hEq]; exact (continuous_Gamma_add_vertical (by linarith : 0 < a - c)).continuousAt.comp
        continuousAt_snd.neg
    have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ ((c : ℂ) + q.2 * I - 1)) p :=
      (continuous_ofReal.comp continuous_fst).continuousAt.cpow (by fun_prop)
        (Or.inl (by simpa using hp.1))
    exact (h1.mul h2).continuousWithinAt
  · filter_upwards [ae_mem_prod_fst hms] with p hp
    have hu : 0 < p.1 := hs hp; dsimp only [Function.uncurry]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu,
      show ((c : ℂ) + p.2 * I - 1).re = c - 1 by simp, mul_comm (p.1 ^ (c - 1))]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hu.le _)
    have hG : Gamma ((a : ℂ) - ((c : ℂ) + p.2 * I)) = Gamma (((a - c : ℝ) : ℂ) - p.2 * I) := by
      congr 1; push_cast; ring
    rw [hG]; exact hC p.2

private lemma vertical_Gamma_lhs_integral {a c : ℝ} (hca : c < a) {s : Set ℝ}
    (hs : s ⊆ Ioi 0) (hms : MeasurableSet s) :
    (∫ u in s, ∫ t : ℝ, Gamma ((a : ℂ) - ((c : ℂ) + t * I)) * (u : ℂ) ^ ((c : ℂ) + t * I - 1)) =
      2 * (π : ℂ) * ((∫ u in s, u ^ (a - 1) * Real.exp (-u) : ℝ) : ℂ) := by
  have hcongr :
      (∫ u in s, ∫ t : ℝ, Gamma ((a : ℂ) - ((c : ℂ) + t * I)) * (u : ℂ) ^ ((c : ℂ) + t * I - 1)) =
        ∫ u in s, (2 * (π : ℂ)) * ((u ^ (a - 1) * Real.exp (-u) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun hms fun u hu ↦ ?_
    have hu0 : 0 < u := hs hu
    have hsplit :
        (fun t : ℝ ↦ Gamma ((a : ℂ) - ((c : ℂ) + t * I)) * (u : ℂ) ^ ((c : ℂ) + t * I - 1)) =
          fun t : ℝ ↦ (u : ℂ) ^ ((a - 1 : ℝ) : ℂ) *
            ((u : ℂ) ^ (-(((a - c : ℝ) : ℂ) + ((-1 * t : ℝ) : ℂ) * I)) *
              Gamma (((a - c : ℝ) : ℂ) + ((-1 * t : ℝ) : ℂ) * I)) := by
      ext t
      have h1 : Gamma ((a : ℂ) - ((c : ℂ) + t * I)) =
          Gamma (((a - c : ℝ) : ℂ) + ((-1 * t : ℝ) : ℂ) * I) := by congr 1; push_cast; ring
      have h2 : (u : ℂ) ^ ((c : ℂ) + t * I - 1) = (u : ℂ) ^ ((a - 1 : ℝ) : ℂ) *
          (u : ℂ) ^ (-(((a - c : ℝ) : ℂ) + ((-1 * t : ℝ) : ℂ) * I)) := by
        rw [← cpow_add _ _ (ofReal_ne_zero.2 hu0.ne')]; congr 1; push_cast; ring
      rw [h1, h2]; ring
    have hneg := Measure.integral_comp_mul_left (fun t : ℝ ↦
      (u : ℂ) ^ (-(((a - c : ℝ) : ℂ) + t * I)) * Gamma (((a - c : ℝ) : ℂ) + t * I)) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
    rw [hsplit, integral_const_mul, hneg,
      integral_cpow_neg_mul_Gamma (by linarith : 0 < a - c) hu0, ← ofReal_cpow hu0.le]
    push_cast; ring
  rw [hcongr, integral_const_mul, integral_ofReal_set]

/-- Mellin--Barnes vertical contour representation of the lower incomplete Gamma function:
for all `a x c : ℝ` with `0 < x`, `0 < c`, and `c < a`,
$$(\gamma(a, x) : \mathbb{C}) = \frac{1}{2\pi} \int_{-\infty}^{\infty}
\frac{\Gamma(a - (c + i t))\,\Gamma(c + i t)}{\Gamma(1 + c + i t)}\, x^{c + i t}\,dt.$$ -/
theorem lowerIncompleteGamma_eq_mellinBarnes {a x c : ℝ} (hx : 0 < x)
    (hc : 0 < c) (hca : c < a) :
    (TauCeti.lowerIncompleteGamma a x : ℂ) =
      (2 * (π : ℂ))⁻¹ *
        ∫ t : ℝ,
          (Gamma ((a : ℂ) - ((c : ℂ) + t * I)) * Gamma ((c : ℂ) + t * I) /
            Gamma (1 + ((c : ℂ) + t * I))) * (x : ℂ) ^ ((c : ℂ) + t * I) := by
  let F : ℝ → ℝ → ℂ :=
    fun u t ↦ Gamma ((a : ℂ) - ((c : ℂ) + t * I)) * (u : ℂ) ^ ((c : ℂ) + t * I - 1)
  have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (c - 1)) (Ioc 0 x) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < c - 1)).1
  have hint := integrable_Gamma_sub_cpow_prod hca Ioc_subset_Ioi_self measurableSet_Ioc hint_u
  have hswap := integral_integral_swap hint
  have hlhs : (∫ u in Ioc 0 x, ∫ t : ℝ, F u t) =
      2 * (π : ℂ) * (TauCeti.lowerIncompleteGamma a x : ℂ) := by
    rw [vertical_Gamma_lhs_integral hca Ioc_subset_Ioi_self measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hx.le, ← TauCeti.lowerIncompleteGamma_eq_integral hx.le]
  have hrhs :
      (∫ t : ℝ, ∫ u in Ioc 0 x, F u t) =
        ∫ t : ℝ, (Gamma ((a : ℂ) - ((c : ℂ) + t * I)) * Gamma ((c : ℂ) + t * I) /
          Gamma (1 + ((c : ℂ) + t * I))) * (x : ℂ) ^ ((c : ℂ) + t * I) := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only [F]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hx.le]
    have hs0 : (c : ℂ) + t * I ≠ 0 := fun h ↦ hc.ne' (by simpa using congrArg re h)
    have hint_cp := _root_.integral_cpow (a := (0 : ℝ)) (b := x)
      (r := (c : ℂ) + t * I - 1) (Or.inl (by simp; linarith))
    rw [show ((c : ℂ) + t * I - 1) + 1 = (c : ℂ) + t * I by ring,
      ofReal_zero, zero_cpow hs0, sub_zero] at hint_cp
    have hG1 : Gamma (1 + ((c : ℂ) + t * I)) = ((c : ℂ) + t * I) * Gamma ((c : ℂ) + t * I) := by
      rw [add_comm]; exact Gamma_add_one ((c : ℂ) + t * I) hs0
    have hG0 : Gamma ((c : ℂ) + t * I) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp [hc])
    rw [hint_cp, hG1]; field_simp [hs0, hG0]
  have hpi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [← hrhs, ← hswap, hlhs, ← mul_assoc]; field_simp [hpi]

/-- Contour-differential Mellin--Barnes identity for `TauCeti.lowerIncompleteGamma`. -/
theorem lowerIncompleteGamma_eq_mellinBarnes_contour {a x c : ℝ} (hx : 0 < x)
    (hc : 0 < c) (hca : c < a) :
    (TauCeti.lowerIncompleteGamma a x : ℂ) =
      (2 * (π : ℂ) * I)⁻¹ *
        ∫ t : ℝ,
          (Gamma ((a : ℂ) - ((c : ℂ) + t * I)) * Gamma ((c : ℂ) + t * I) /
            Gamma (1 + ((c : ℂ) + t * I))) * (x : ℂ) ^ ((c : ℂ) + t * I) * I := by
  rw [lowerIncompleteGamma_eq_mellinBarnes hx hc hca]
  have hint :
      ∫ t : ℝ, (Gamma ((a : ℂ) - ((c : ℂ) + t * I)) * Gamma ((c : ℂ) + t * I) /
          Gamma (1 + ((c : ℂ) + t * I))) * (x : ℂ) ^ ((c : ℂ) + t * I) * I =
        I * ∫ t : ℝ, (Gamma ((a : ℂ) - ((c : ℂ) + t * I)) * Gamma ((c : ℂ) + t * I) /
          Gamma (1 + ((c : ℂ) + t * I))) * (x : ℂ) ^ ((c : ℂ) + t * I) := by
    simp_rw [mul_comm _ I, ← smul_eq_mul, integral_smul]
  have hpi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [hint, ← mul_assoc]; congr 1; field_simp [hpi, I_ne_zero]

/-- Meijer $G_{1,2}^{1,1}$ identity for the lower incomplete Gamma function in `Complex`:
for `0 < x`, `0 < c`, and `c < a`,
$$(\gamma(a, x) : \mathbb{C}) = G_{1,2}^{1,1}\left( x \,\middle|\,
\begin{matrix} 1 \\ a, 0 \end{matrix} \right).$$ -/
theorem lowerIncompleteGamma_eq_meijerG {a x c : ℝ} (hx : 0 < x) (hc : 0 < c) (hca : c < a) :
    (TauCeti.lowerIncompleteGamma a x : ℂ) = meijerG 1 2 1 1 ![1] ![a, 0] c x := by
  rw [lowerIncompleteGamma_eq_mellinBarnes hx hc hca, meijerG_eq_integral]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); simp

/-- Left-of-zero contour shift for Meijer's $G_{1,2}^{1,1}$ function: for `0 < a`, `0 < x`, and
`c < 0` (to the left of the pole at $s = 0$), the vertical contour integral evaluates to
$-\Gamma(a, x)$, where $\Gamma(a, x)$ is `Real.upperIncompleteGamma a x`. -/
theorem upperIncompleteGamma_eq_neg_meijerG {a x c : ℝ} (ha : 0 < a) (hx : 0 < x) (hc : c < 0) :
    -(Real.upperIncompleteGamma a x : ℂ) = meijerG 1 2 1 1 ![1] ![a, 0] c x := by
  have hca : c < a := hc.trans ha
  let F : ℝ → ℝ → ℂ :=
    fun u t ↦ Gamma ((a : ℂ) - ((c : ℂ) + t * I)) * (u : ℂ) ^ ((c : ℂ) + t * I - 1)
  have hint := integrable_Gamma_sub_cpow_prod hca (Ioi_subset_Ioi hx.le) measurableSet_Ioi
    (integrableOn_Ioi_rpow_of_lt (by linarith : c - 1 < -1) hx)
  have hswap := integral_integral_swap hint
  have hlhs : (∫ u in Ioi x, ∫ t : ℝ, F u t) =
      2 * (π : ℂ) * (Real.upperIncompleteGamma a x : ℂ) := by
    rw [vertical_Gamma_lhs_integral hca (Ioi_subset_Ioi hx.le) measurableSet_Ioi,
      ← Real.upperIncompleteGamma_eq_integral hx.le]
  have hrhs :
      (∫ t : ℝ, ∫ u in Ioi x, F u t) =
        -∫ t : ℝ, (Gamma ((a : ℂ) - ((c : ℂ) + t * I)) * Gamma ((c : ℂ) + t * I) /
          Gamma (1 + ((c : ℂ) + t * I))) * (x : ℂ) ^ ((c : ℂ) + t * I) := by
    rw [← integral_neg]; refine integral_congr_ae ?_
    filter_upwards [ae_iff.2 (by simp : volume {t : ℝ | ¬ t ≠ 0} = 0)] with t ht
    dsimp only [F]; rw [integral_const_mul]
    have hs0 : (c : ℂ) + t * I ≠ 0 := fun h ↦ ht (by simpa using congrArg im h)
    have hs_ne_neg_one : (c : ℂ) + t * I - 1 ≠ -1 := fun h ↦ hs0 (by linear_combination h)
    have hint_Ioi : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ ((c : ℂ) + t * I - 1)) (Ioi x) := by
      refine (integrableOn_Ioi_rpow_of_lt (by linarith : c - 1 < -1) hx).mono'
        (ContinuousOn.aestronglyMeasurable (fun u (hu : x < u) ↦
          ((continuous_ofReal.continuousAt.cpow continuousAt_const
            (Or.inl (by simpa using hx.trans hu)))).continuousWithinAt) measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : x < u)
      rw [norm_cpow_eq_rpow_re_of_pos (hx.trans hu)]; simp
    have hderiv : ∀ u ∈ Ici x, HasDerivAt (fun v : ℝ ↦ (v : ℂ) ^ ((c : ℂ) + t * I) /
        ((c : ℂ) + t * I)) ((u : ℂ) ^ ((c : ℂ) + t * I - 1)) u := fun u (hu : x ≤ u) ↦ by
      have hd := hasDerivAt_ofReal_cpow_const' (hx.trans_le hu).ne' hs_ne_neg_one
      simpa only [show (c : ℂ) + t * I - 1 + 1 = (c : ℂ) + t * I by ring] using hd
    have htend :
        Tendsto (fun v : ℝ ↦ (v : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun v : ℝ ↦ (v : ℂ) ^ ((c : ℂ) + t * I)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have heq : (fun v : ℝ ↦ ‖(v : ℂ) ^ ((c : ℂ) + t * I)‖) =ᶠ[atTop] fun v : ℝ ↦ v ^ c := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
          rw [norm_cpow_eq_rpow_re_of_pos hv]; simp
        rw [tendsto_congr' heq]
        exact (tendsto_rpow_neg_atTop (by linarith : 0 < -c)).congr fun v ↦ by rw [neg_neg]
      simpa only [zero_div] using h0.div_const ((c : ℂ) + t * I)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_Ioi htend
    rw [zero_sub] at hftc
    have hG1 : Gamma (1 + ((c : ℂ) + t * I)) = ((c : ℂ) + t * I) * Gamma ((c : ℂ) + t * I) := by
      rw [add_comm]; exact Gamma_add_one ((c : ℂ) + t * I) hs0
    have hG0 : Gamma ((c : ℂ) + t * I) ≠ 0 :=
      Gamma_ne_zero fun n h ↦ ht (by simpa using congrArg im h)
    rw [hftc, hG1]; field_simp [hs0, hG0]
  rw [meijerG_eq_integral]
  have hmeq :
      (∫ t : ℝ, mellinBarnesKernel 1 2 1 1 (fun i ↦ ((![1] : Fin 1 → ℂ) i, 1))
        (fun j ↦ ((![a, 0] : Fin 2 → ℂ) j, 1)) (c + t * I) * (x : ℂ) ^ (c + t * I)) =
      ∫ t : ℝ, (Gamma ((a : ℂ) - ((c : ℂ) + t * I)) * Gamma ((c : ℂ) + t * I) /
        Gamma (1 + ((c : ℂ) + t * I))) * (x : ℂ) ^ ((c : ℂ) + t * I) := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); simp
  have hpi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [hmeq, ← neg_eq_iff_eq_neg.2 hrhs, ← hswap, hlhs]; field_simp [hpi]

/-! ### Positive and contour-sharpness benchmark witnesses for Meijer's $G$-function -/

/-- Positive benchmark witness for `Complex.meijerG`:
$G_{0,1}^{1,0}(1 \mid 0) = e^{-1}$ with strictly positive real part. -/
theorem meijerG_zero_one_one_zero_one :
    meijerG 0 1 1 0 ![] ![0] (-1) 1 = Real.exp (-1) ∧
      0 < (meijerG 0 1 1 0 ![] ![0] (-1) 1).re := by
  have heq : meijerG 0 1 1 0 ![] ![0] (-1) 1 = Real.exp (-1) := by
    simpa using meijerG_zero_one_one_zero (x := 1) (c := -1) zero_lt_one (by norm_num)
  refine ⟨heq, ?_⟩; rw [heq, ofReal_re]; exact Real.exp_pos (-1)

/-- Contour-strip lower-endpoint sharpness witness: for `a = 1`, `x = 1`, crossing the pole at
$s = 0$ to `c = -1 / 2 < 0` yields `meijerG 1 2 1 1 ![1] ![1, 0] (-1 / 2) 1 = -Real.exp (-1)`,
whose real part is strictly negative, showing `0 < c` cannot be dropped in
`Real.lowerIncompleteGamma_eq_meijerG`. -/
theorem meijerG_one_two_one_one_neg_contour :
    meijerG 1 2 1 1 ![1] ![1, 0] (-1 / 2) 1 = -Real.exp (-1) ∧
      (meijerG 1 2 1 1 ![1] ![1, 0] (-1 / 2) 1).re < 0 := by
  have heq : meijerG 1 2 1 1 ![1] ![1, 0] (-1 / 2) 1 = -Real.exp (-1) := by
    have h := upperIncompleteGamma_eq_neg_meijerG (a := 1) (x := 1) (c := -1 / 2)
      zero_lt_one zero_lt_one (by norm_num)
    rw [Real.upperIncompleteGamma_one_one] at h; simpa using h.symm
  refine ⟨heq, ?_⟩; rw [heq, neg_re, ofReal_re]; exact neg_lt_zero.2 (Real.exp_pos (-1))

/-- Contour-strip upper-endpoint sharpness witness: on the pole line `c = a = 1`, the
Mellin--Barnes integrand of `meijerG 1 2 1 1 ![1] ![1, 0] 1 1` fails to be integrable on `ℝ` and
the Bochner integral takes the default value `0 ≠ 1 - Real.exp (-1)`, showing `c < a` is sharp. -/
theorem meijerG_one_two_one_one_boundary_pole :
    meijerG 1 2 1 1 ![1] ![1, 0] 1 1 = 0 ∧
      meijerG 1 2 1 1 ![1] ![1, 0] 1 1 ≠ (TauCeti.lowerIncompleteGamma 1 1 : ℂ) := by
  have hzero : meijerG 1 2 1 1 ![1] ![1, 0] 1 1 = 0 := by
    rw [meijerG_eq_integral]
    have hnot : ¬ Integrable (fun t : ℝ ↦
        mellinBarnesKernel 1 2 1 1 (fun i ↦ ((![1] : Fin 1 → ℂ) i, 1))
          (fun j ↦ ((![1, 0] : Fin 2 → ℂ) j, 1)) ((1 : ℝ) + t * I) *
          (1 : ℂ) ^ ((1 : ℝ) + t * I)) := by
      intro hint
      have hint_Ioo := hint.integrableOn (s := Ioo 0 1)
      have hcont : ContinuousOn (fun t : ℝ ↦ ‖Gamma (1 - t * I)‖) (Icc 0 1) := by
        refine Continuous.continuousOn
          (continuous_norm.comp (continuous_iff_continuousAt.2 fun t ↦ ?_))
        refine (differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
        have hre := congrArg re hm; simp at hre
        linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMinOn (⟨0, left_mem_Icc.2 zero_le_one⟩) hcont
      have hm₀ : 0 < ‖Gamma (1 - t₀ * I)‖ := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by simp))
      have hinv_int : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioo 0 1) := by
        have hlow : ∀ t ∈ Ioo (0 : ℝ) 1, (‖Gamma (1 - t₀ * I)‖ / √2) * t⁻¹ ≤
            ‖mellinBarnesKernel 1 2 1 1 (fun i ↦ ((![1] : Fin 1 → ℂ) i, 1))
              (fun j ↦ ((![1, 0] : Fin 2 → ℂ) j, 1)) ((1 : ℝ) + t * I) *
              (1 : ℂ) ^ ((1 : ℝ) + t * I)‖ := by
          intro t (ht : t ∈ Ioo 0 1)
          simp only [mellinBarnesKernel_one_two_one_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, ofReal_one, one_mul, sub_self, zero_add, one_cpow, mul_one]
          have hsub : (1 : ℂ) - ((1 : ℂ) + t * I) = -t * I := by ring
          have hadd2 : (1 : ℂ) - 0 + ((1 : ℂ) + t * I) = (1 + t * I) + 1 := by ring
          have hs0 : (1 : ℂ) + t * I ≠ 0 := fun h ↦ by have hre := congrArg re h; simp at hre
          have ht0 : (-t : ℂ) * I ≠ 0 := fun h ↦ by
            have him := congrArg im h; simp [ht.1.ne'] at him
          have hG1 : Gamma (1 - t * I) = (-t * I) * Gamma (-t * I) := by
            have h := Gamma_add_one (-t * I) ht0; convert h using 2; ring
          have hG2 : Gamma ((1 : ℂ) + t * I + 1) = (1 + t * I) * Gamma (1 + t * I) :=
            Gamma_add_one (1 + t * I) hs0
          have hG0 : Gamma (1 + t * I) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
          rw [hsub, hadd2, hG2, mul_div_mul_right _ _ hG0, norm_div]
          have hnorm_num : ‖Gamma (1 - t₀ * I)‖ ≤ t * ‖Gamma (-t * I)‖ := calc
            ‖Gamma (1 - t₀ * I)‖ ≤ ‖Gamma (1 - t * I)‖ := ht₀ ⟨ht.1.le, ht.2.le⟩
            _ = ‖(-t * I) * Gamma (-t * I)‖ := by rw [hG1]
            _ = t * ‖Gamma (-t * I)‖ := by simp [abs_of_pos ht.1]
          have hnorm_den : ‖(1 : ℂ) + t * I‖ ≤ √2 := by
            have hsq : ‖(1 : ℂ) + t * I‖ ^ 2 ≤ (√2) ^ 2 := by
              rw [← normSq_eq_norm_sq, normSq_apply, Real.sq_sqrt (by norm_num)]
              simp; nlinarith [ht.1, ht.2]
            exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg 2) hsq
          have hnum_div : ‖Gamma (1 - t₀ * I)‖ * t⁻¹ ≤ ‖Gamma (-t * I)‖ := by
            rw [← div_le_iff₀' ht.1, div_eq_mul_inv] at hnorm_num; exact hnorm_num
          calc (‖Gamma (1 - t₀ * I)‖ / √2) * t⁻¹ = (‖Gamma (1 - t₀ * I)‖ * t⁻¹) / √2 := by ring
            _ ≤ ‖Gamma (-t * I)‖ / ‖(1 : ℂ) + t * I‖ :=
                div_le_div₀ (norm_nonneg _) hnum_div (norm_pos_iff.2 hs0) hnorm_den
        have hsc : IntegrableOn (fun t : ℝ ↦ (‖Gamma (1 - t₀ * I)‖ / √2) * t⁻¹) (Ioo 0 1) := by
          refine hint_Ioo.norm.mono' ?_ ?_
          · exact ((continuousOn_inv₀.mono fun t (ht : t ∈ Ioo 0 1) ↦ ht.1.ne').const_mul
              _).aestronglyMeasurable measurableSet_Ioo
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 ht.1.le))]
            exact hlow t ht
        have hc0 : (‖Gamma (1 - t₀ * I)‖ / √2) ≠ 0 := by positivity
        refine Integrable.congr (hsc.const_mul (‖Gamma (1 - t₀ * I)‖ / √2)⁻¹)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ ↦ ?_)
        field_simp [hc0]
      have hnot_inv : ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioo 0 1) := by
        rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]; norm_num
      exact hnot_inv (hinv_int.congr_fun (fun t _ ↦ (Real.rpow_neg_one t).symm) measurableSet_Ioo)
    rw [integral_undef hnot, mul_zero]
  refine ⟨hzero, ?_⟩; rw [hzero]; intro h
  have hre := congrArg re h
  rw [zero_re, ofReal_re, TauCeti.lowerIncompleteGamma_one zero_le_one] at hre
  linarith [Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0)]

end Complex

namespace Real

/-- Meijer $G_{1,2}^{1,1}$ identity for the lower incomplete Gamma function in `Real`:
for all `a x c : ℝ` with `0 < x`, `0 < c`, and `c < a`,
$$(\gamma(a, x) : \mathbb{C}) = G_{1,2}^{1,1}\left( x \,\middle|\,
\begin{matrix} 1 \\ a, 0 \end{matrix} \right).$$ -/
theorem lowerIncompleteGamma_eq_meijerG {a x c : ℝ} (hx : 0 < x) (hc : 0 < c) (hca : c < a) :
    (TauCeti.lowerIncompleteGamma a x : ℂ) = Complex.meijerG 1 2 1 1 ![1] ![a, 0] c x :=
  Complex.lowerIncompleteGamma_eq_meijerG hx hc hca

/-- Mellin--Barnes vertical contour representation of the lower incomplete Gamma function in
`Real`. -/
theorem lowerIncompleteGamma_eq_mellinBarnes {a x c : ℝ} (hx : 0 < x)
    (hc : 0 < c) (hca : c < a) :
    (TauCeti.lowerIncompleteGamma a x : ℂ) =
      (2 * (π : ℂ))⁻¹ *
        ∫ t : ℝ,
          (Complex.Gamma ((a : ℂ) - ((c : ℂ) + t * Complex.I)) *
            Complex.Gamma ((c : ℂ) + t * Complex.I) /
            Complex.Gamma (1 + ((c : ℂ) + t * Complex.I))) *
            (x : ℂ) ^ ((c : ℂ) + t * Complex.I) :=
  Complex.lowerIncompleteGamma_eq_mellinBarnes hx hc hca

/-- Concrete positive witness for `Real.lowerIncompleteGamma_eq_meijerG` at
`(a, x, c) = (1, 1, 1/2)`: `meijerG 1 2 1 1 ![1] ![1, 0] (1 / 2) 1 = 1 - exp (-1)` with strictly
positive real part. -/
theorem lowerIncompleteGamma_one_one_eq_meijerG :
    (Complex.meijerG 1 2 1 1 ![1] ![1, 0] (1 / 2) 1).re = 1 - Real.exp (-1) ∧
      0 < (Complex.meijerG 1 2 1 1 ![1] ![1, 0] (1 / 2) 1).re := by
  have h := lowerIncompleteGamma_eq_meijerG (a := 1) (x := 1) (c := 1 / 2)
    zero_lt_one (by norm_num) (by norm_num)
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re, TauCeti.lowerIncompleteGamma_one zero_le_one] at hre
  have hre' : (Complex.meijerG 1 2 1 1 ![1] ![1, 0] (1 / 2) 1).re = 1 - Real.exp (-1) := by
    simpa using hre.symm
  refine ⟨hre', ?_⟩; rw [hre']; linarith [Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0)]

end Real

end
