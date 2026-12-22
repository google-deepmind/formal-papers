module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import PaperLib.Analysis.MellinTransform.Asymptotics
import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values

/-!
# Fox $H$-Function, Mellin--Barnes Strip Theory, and Integral Identities

This module develops the complex-analytic theory of the Fox $H$-function
$H_{p,q}^{m,n}\!\left[z \;\middle|\; \begin{smallmatrix} (a, A) \\ (b, B) \end{smallmatrix}\right]$
via its Mellin--Barnes vertical-contour integral representation (Mathai, Saxena, and Haubold,
*The H-Function: Theory and Applications*, §§1.1--1.2, 2.1--2.2):

1. **Mellin--Barnes kernel and algebraic symmetries**: `Hypergeometric.foxHKernel`,
   `Hypergeometric.foxHKernel_def`, `Hypergeometric.foxHKernel_zero_zero`,
   `Hypergeometric.foxHKernel_shift`, and `Hypergeometric.foxHKernel_neg`.
2. **Convergence strip predicates and vertical Stirling bounds**: the Mathai--Saxena--Haubold
   convergence parameter `Hypergeometric.foxHConvergenceCoeff`, the vertical-line strip predicate
   `Hypergeometric.IsFoxHStrip` (`Hypergeometric.isFoxHStrip_iff`), the vertical-Stirling
   sufficiency theorem `Hypergeometric.isFoxHStrip_of_foxHConvergenceCoeff_pos`, and the open-strip
   predicate `Hypergeometric.IsFoxHOpenStrip` (`Hypergeometric.isFoxHOpenStrip_iff`).
3. **Fox $H$-function definitions**: `Hypergeometric.foxH` on `ℂ`, `Hypergeometric.foxHReal` on
   `ℝ`, `Hypergeometric.foxHReal_eq_foxH`, and `Hypergeometric.foxHReal_eq_mellinInv`.
4. **Contour-shift and argument-inversion identities on `(0, ∞)`**:
   `Hypergeometric.foxHReal_mul_rpow` and `Hypergeometric.foxHReal_inv`.
5. **Classical special-function realizations**: `Hypergeometric.foxH_zero_one_one_zero_eq_exp_neg`
   ($H_{0,1}^{1,0}(x) = e^{-x}$), `Hypergeometric.foxH_one_one_one_one_eq_one_add_rpow`
   ($\Gamma(\nu)^{-1} H_{1,1}^{1,1}(x) = (1 + x)^{-\nu}$), and
   `Hypergeometric.foxH_two_two_one_two_eq_log_one_add` ($H_{2,2}^{1,2}(x) = \log(1 + x)$).
6. **Mellin transform and half-line integral formulas**: `Hypergeometric.hasMellin_foxHReal`,
   `Hypergeometric.mellin_foxHReal`, `Hypergeometric.integral_Ioi_rpow_mul_foxHReal`,
   `Hypergeometric.integral_Ioc_rpow_mul_foxHReal`, and
   `Hypergeometric.integral_Ioi_exp_neg_mul_foxHReal`.
7. **Non-vacuity and sharpness witnesses**: `Hypergeometric.foxH_zero_one_one_zero_one_witness`,
   `Hypergeometric.foxH_one_one_one_one_witness`, and
   `Hypergeometric.not_isFoxHStrip_nonpos_abscissa`.

## References

* Wamberto J. L. Queiroz, Higo T. P. Silva, Hugerles S. Silva, Alexandros-Apostolos A.
  Boulogeorgos, *On the Performance of THz Wireless Systems over $α$-$\mathcal{F}$ Channels with
  Beam Misalignment, Mobility and Hardware Impairments*, arXiv:2509.19235 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Hypergeometric

open Filter MeasureTheory Set Topology
open scoped Real

/-! ### 1. Mellin--Barnes Kernel and Algebraic Identities -/

section Kernel

/-- Mellin--Barnes Gamma-ratio kernel of the Fox $H$-function $H_{p,q}^{m,n}$ at `s : ℂ`:
`((∏ j < m, Γ(b j + B j * s)) * (∏ j < n, Γ(1 - a j - A j * s))) /
 ((∏ m ≤ j, Γ(1 - b j - B j * s)) * (∏ n ≤ j, Γ(a j + A j * s)))`. -/
def foxHKernel {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (s : ℂ) : ℂ :=
  ((∏ j : Fin q with j.val < m, Complex.Gamma (b j + (B j : ℂ) * s)) *
    (∏ j : Fin p with j.val < n, Complex.Gamma (1 - a j - (A j : ℂ) * s))) /
  ((∏ j : Fin q with m ≤ j.val, Complex.Gamma (1 - b j - (B j : ℂ) * s)) *
    (∏ j : Fin p with n ≤ j.val, Complex.Gamma (a j + (A j : ℂ) * s)))

/-- Definitional expansion of `Hypergeometric.foxHKernel`. -/
theorem foxHKernel_def {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (s : ℂ) :
    foxHKernel m n a A b B s =
      ((∏ j : Fin q with j.val < m, Complex.Gamma (b j + (B j : ℂ) * s)) *
        (∏ j : Fin p with j.val < n, Complex.Gamma (1 - a j - (A j : ℂ) * s))) /
      ((∏ j : Fin q with m ≤ j.val, Complex.Gamma (1 - b j - (B j : ℂ) * s)) *
        (∏ j : Fin p with n ≤ j.val, Complex.Gamma (a j + (A j : ℂ) * s))) :=
  rfl

/-- Empty-parameter evaluation `foxHKernel 0 0 ![] ![] ![] ![] s = 1`. -/
@[simp, grind =]
theorem foxHKernel_zero_zero (s : ℂ) : foxHKernel 0 0 ![] ![] ![] ![] s = 1 := by
  simp [foxHKernel_def]

/-- Algebraic shift identity for `Hypergeometric.foxHKernel`: shifting `a j ↦ a j + σ * A j`,
`b j ↦ b j + σ * B j`, and `s ↦ s - σ` leaves `foxHKernel` invariant. -/
theorem foxHKernel_shift {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (σ s : ℂ) :
    foxHKernel m n (fun j ↦ a j + σ * (A j : ℂ)) A
        (fun j ↦ b j + σ * (B j : ℂ)) B (s - σ) =
      foxHKernel m n a A b B s := by
  simp only [foxHKernel_def]
  refine congrArg₂ (· / ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_) <;>
    exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring

/-- Argument-reflection identity for `Hypergeometric.foxHKernel`: negating `s ↦ -s` swaps
`(m, n)` and replaces `(a, A)` and `(b, B)` by `(1 - b, B)` and `(1 - a, A)`. -/
theorem foxHKernel_neg {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (s : ℂ) :
    foxHKernel n m (fun j ↦ 1 - b j) B (fun j ↦ 1 - a j) A (-s) =
      foxHKernel m n a A b B s := by
  simp only [foxHKernel_def]
  have h1 : (∏ j : Fin p with j.val < n, Complex.Gamma ((1 - a j) + (A j : ℂ) * (-s))) =
      ∏ j : Fin p with j.val < n, Complex.Gamma (1 - a j - (A j : ℂ) * s) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  have h2 : (∏ j : Fin q with j.val < m, Complex.Gamma (1 - (1 - b j) - (B j : ℂ) * (-s))) =
      ∏ j : Fin q with j.val < m, Complex.Gamma (b j + (B j : ℂ) * s) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  have h3 : (∏ j : Fin p with n ≤ j.val, Complex.Gamma (1 - (1 - a j) - (A j : ℂ) * (-s))) =
      ∏ j : Fin p with n ≤ j.val, Complex.Gamma (a j + (A j : ℂ) * s) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  have h4 : (∏ j : Fin q with m ≤ j.val, Complex.Gamma ((1 - b j) + (B j : ℂ) * (-s))) =
      ∏ j : Fin q with m ≤ j.val, Complex.Gamma (1 - b j - (B j : ℂ) * s) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  rw [h1, h2, h3, h4, mul_comm (∏ j : Fin p with j.val < n, _),
    mul_comm (∏ j : Fin p with n ≤ j.val, _)]

end Kernel

/-! ### 2. Convergence Strip Predicates and Vertical Stirling Bounds -/

section ConvergenceStrip

/-- The Mathai--Saxena--Haubold convergence coefficient
`a* = ∑_{j < n} A j - ∑_{n ≤ j} A j + ∑_{j < m} B j - ∑_{m ≤ j} B j` governing exponential
vertical decay `exp (-π * a* * |Im s| / 2)` of `Hypergeometric.foxHKernel`. -/
def foxHConvergenceCoeff {p q : ℕ} (m n : ℕ) (A : Fin p → ℝ) (B : Fin q → ℝ) : ℝ :=
  (∑ j : Fin p with j.val < n, A j) - (∑ j : Fin p with n ≤ j.val, A j) +
    (∑ j : Fin q with j.val < m, B j) - (∑ j : Fin q with m ≤ j.val, B j)

/-- Definitional expansion of `Hypergeometric.foxHConvergenceCoeff`. -/
theorem foxHConvergenceCoeff_def {p q : ℕ} (m n : ℕ) (A : Fin p → ℝ) (B : Fin q → ℝ) :
    foxHConvergenceCoeff m n A B =
      (∑ j : Fin p with j.val < n, A j) - (∑ j : Fin p with n ≤ j.val, A j) +
        (∑ j : Fin q with j.val < m, B j) - (∑ j : Fin q with m ≤ j.val, B j) :=
  rfl

/-- Validity predicate for the vertical Mellin--Barnes integration line `Re(s) = c` of the
Fox $H$-function: order bounds `m ≤ q`, `n ≤ p`, positivity `A j > 0`, `B j > 0`, separation of
numerator poles along `Re(s) = c`, and `Complex.VerticalIntegrable (foxHKernel m n a A b B) c`. -/
def IsFoxHStrip {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (c : ℝ) : Prop :=
  m ≤ q ∧ n ≤ p ∧ (∀ j, 0 < A j) ∧ (∀ j, 0 < B j) ∧
  (∀ j : Fin q, j.val < m → 0 < (b j).re + B j * c) ∧
  (∀ j : Fin p, j.val < n → 0 < 1 - (a j).re - A j * c) ∧
  Complex.VerticalIntegrable (foxHKernel m n a A b B) c

/-- Characterization of `Hypergeometric.IsFoxHStrip`. -/
@[simp, grind =]
theorem isFoxHStrip_iff {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (c : ℝ) :
    IsFoxHStrip m n a A b B c ↔
      m ≤ q ∧ n ≤ p ∧ (∀ j, 0 < A j) ∧ (∀ j, 0 < B j) ∧
      (∀ j : Fin q, j.val < m → 0 < (b j).re + B j * c) ∧
      (∀ j : Fin p, j.val < n → 0 < 1 - (a j).re - A j * c) ∧
      Complex.VerticalIntegrable (foxHKernel m n a A b B) c :=
  Iff.rfl

private lemma re_add_ofReal_mul_vert (u : ℂ) (α c t : ℝ) :
    (u + (α : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)).re = u.re + α * c := by
  simp

private lemma re_sub_ofReal_mul_vert (u : ℂ) (α c t : ℝ) :
    (1 - u - (α : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)).re = 1 - u.re - α * c := by
  simp

private lemma exists_vertical_strip_Gamma_affine_bounds (u : ℂ) {α : ℝ} (hα : α ≠ 0)
    {σ₁ σ₂ : ℝ} (_hσ : σ₁ ≤ σ₂) :
    ∃ c₁ c₂ μ₁ μ₂ T₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ T₀ ∧
      ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        c₁ * |t| ^ μ₁ * Real.exp (-π * |α| / 2 * |t|) ≤
          ‖Complex.Gamma (u + (α : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ∧
        ‖Complex.Gamma (u + (α : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          c₂ * |t| ^ μ₂ * Real.exp (-π * |α| / 2 * |t|) := by
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  let x₀ : ℝ := u.re + min (α * σ₁) (α * σ₂)
  let x₁ : ℝ := u.re + max (α * σ₁) (α * σ₂)
  obtain ⟨l₀, u₀, hl₀, hu₀, hG⟩ := Complex.exists_vertical_strip_Gamma_bounds x₀ x₁
  let T₀ : ℝ := max 1 (2 * (|u.im| + 1) / |α|)
  have hT₀ : 1 ≤ T₀ := le_max_left 1 _
  let μ₁ : ℝ := min (x₀ - 1 / 2) (x₁ - 1 / 2)
  let μ₂ : ℝ := max (x₀ - 1 / 2) (x₁ - 1 / 2)
  let K₁ : ℝ := min ((|α| / 2) ^ μ₁) ((2 * |α|) ^ μ₁)
  let K₂ : ℝ := max ((|α| / 2) ^ μ₂) ((2 * |α|) ^ μ₂)
  have hK₁ : 0 < K₁ := lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _)
  have hK₂ : 0 < K₂ := lt_max_of_lt_left (Real.rpow_pos_of_pos (by positivity) _)
  let E : ℝ := π * |u.im| / 2
  refine ⟨l₀ * K₁ * Real.exp (-E), u₀ * K₂ * Real.exp E, μ₁, μ₂, T₀,
    by positivity, by positivity, hT₀, fun σ hσ_mem t ht ↦ ?_⟩
  have ht_pos : 0 < |t| := zero_lt_one.trans_le (hT₀.trans ht)
  have hT_bound : 2 * (|u.im| + 1) ≤ |α| * |t| := by
    have h1 : 2 * (|u.im| + 1) / |α| ≤ |t| := (le_max_right 1 _).trans ht
    have h2 : 2 * (|u.im| + 1) ≤ |t| * |α| := (div_le_iff₀ hα_pos).mp h1
    linarith [mul_comm |t| |α|]
  let x : ℝ := u.re + α * σ
  let y : ℝ := u.im + α * t
  have harg_eq : u + (α : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (x : ℂ) + (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [x, y]
  have hx_mem : x ∈ Icc x₀ x₁ := by
    rcases le_total 0 α with hα0 | hα0
    · exact ⟨by dsimp [x, x₀]; nlinarith [hσ_mem.1, min_le_left (α * σ₁) (α * σ₂)],
        by dsimp [x, x₁]; nlinarith [hσ_mem.2, le_max_right (α * σ₁) (α * σ₂)]⟩
    · exact ⟨by dsimp [x, x₀]; nlinarith [hσ_mem.2, min_le_right (α * σ₁) (α * σ₂)],
        by dsimp [x, x₁]; nlinarith [hσ_mem.1, le_max_left (α * σ₁) (α * σ₂)]⟩
  have htri_lo : |α| * |t| - |u.im| ≤ |y| := by
    have htri : |α| * |t| ≤ |y| + |u.im| := by
      calc |α| * |t| = |(u.im + α * t) + (-u.im)| := by rw [← abs_mul]; ring_nf
        _ ≤ |y| + |u.im| := by simpa only [abs_neg] using abs_add_le y (-u.im)
    linarith
  have hy_lo : (|α| / 2) * |t| ≤ |y| := by
    rw [show (|α| / 2) * |t| = |α| * |t| / 2 by ring]; linarith [abs_nonneg u.im]
  have hy_hi : |y| ≤ 2 * |α| * |t| := by
    have := abs_add_le u.im (α * t); rw [abs_mul] at this
    dsimp [y]; linarith [mul_pos hα_pos ht_pos]
  have hy1 : 1 ≤ |y| := by linarith [abs_nonneg u.im]
  obtain ⟨hGlo, hGhi⟩ := hG x hx_mem y hy1
  rw [harg_eq]
  have hexp_lo : Real.exp (-E) * Real.exp (-π * |α| / 2 * |t|) ≤ Real.exp (-π * |y| / 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have := abs_add_le u.im (α * t); rw [abs_mul] at this
    dsimp [E, y]; nlinarith [Real.pi_pos]
  have hexp_hi : Real.exp (-π * |y| / 2) ≤ Real.exp E * Real.exp (-π * |α| / 2 * |t|) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; dsimp [E]; nlinarith [Real.pi_pos]
  have hpow_lo : K₁ * |t| ^ μ₁ ≤ |y| ^ (x - 1 / 2) := by
    refine (?_ : K₁ * |t| ^ μ₁ ≤ |y| ^ μ₁).trans
      (Real.rpow_le_rpow_of_exponent_le hy1 (min_le_of_left_le (by linarith [hx_mem.1])))
    rcases le_total 0 μ₁ with hμ | hμ
    · calc K₁ * |t| ^ μ₁ ≤ ((|α| / 2) * |t|) ^ μ₁ := by
            rw [Real.mul_rpow (by positivity) ht_pos.le]; gcongr; exact min_le_left _ _
        _ ≤ |y| ^ μ₁ := Real.rpow_le_rpow (by positivity) hy_lo hμ
    · calc K₁ * |t| ^ μ₁ ≤ (2 * |α| * |t|) ^ μ₁ := by
            rw [Real.mul_rpow (by positivity) ht_pos.le]; gcongr; exact min_le_right _ _
        _ ≤ |y| ^ μ₁ := Real.rpow_le_rpow_of_nonpos (by linarith) hy_hi hμ
  have hpow_hi : |y| ^ (x - 1 / 2) ≤ K₂ * |t| ^ μ₂ := by
    refine (Real.rpow_le_rpow_of_exponent_le hy1 ((by linarith [hx_mem.2] :
      x - 1 / 2 ≤ x₁ - 1 / 2).trans (le_max_right (x₀ - 1 / 2) (x₁ - 1 / 2)))).trans ?_
    rcases le_total 0 μ₂ with hμ | hμ
    · calc |y| ^ μ₂ ≤ (2 * |α| * |t|) ^ μ₂ := Real.rpow_le_rpow (by linarith) hy_hi hμ
        _ ≤ K₂ * |t| ^ μ₂ := by
            rw [Real.mul_rpow (by positivity) ht_pos.le]; gcongr; exact le_max_right _ _
    · calc |y| ^ μ₂ ≤ ((|α| / 2) * |t|) ^ μ₂ := Real.rpow_le_rpow_of_nonpos (by positivity) hy_lo hμ
        _ ≤ K₂ * |t| ^ μ₂ := by
            rw [Real.mul_rpow (by positivity) ht_pos.le]; gcongr; exact le_max_left _ _
  have hres_lo : l₀ * K₁ * Real.exp (-E) * |t| ^ μ₁ * Real.exp (-π * |α| / 2 * |t|) ≤
      l₀ * |y| ^ (x - 1 / 2) * Real.exp (-π * |y| / 2) := by
    calc l₀ * K₁ * Real.exp (-E) * |t| ^ μ₁ * Real.exp (-π * |α| / 2 * |t|)
        = l₀ * (K₁ * |t| ^ μ₁) * (Real.exp (-E) * Real.exp (-π * |α| / 2 * |t|)) := by ring
      _ ≤ l₀ * |y| ^ (x - 1 / 2) * Real.exp (-π * |y| / 2) := by gcongr
  have hres_hi : u₀ * |y| ^ (x - 1 / 2) * Real.exp (-π * |y| / 2) ≤
      u₀ * K₂ * Real.exp E * |t| ^ μ₂ * Real.exp (-π * |α| / 2 * |t|) := by
    calc u₀ * |y| ^ (x - 1 / 2) * Real.exp (-π * |y| / 2)
        ≤ u₀ * (K₂ * |t| ^ μ₂) * (Real.exp E * Real.exp (-π * |α| / 2 * |t|)) := by gcongr
      _ = u₀ * K₂ * Real.exp E * |t| ^ μ₂ * Real.exp (-π * |α| / 2 * |t|) := by ring
  exact ⟨hres_lo.trans hGlo, hGhi.trans hres_hi⟩

private lemma le_finset_fold_max {ι : Type*} (S : Finset ι) (b : ℝ) (f : ι → ℝ) :
    b ≤ S.fold max b f ∧ ∀ i ∈ S, f i ≤ S.fold max b f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.fold_insert ha]
    refine ⟨ih.1.trans (le_max_right _ _), fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · exact le_max_left _ _
    · exact (ih.2 i hiS).trans (le_max_right _ _)

private lemma prod_norm_le_rpow_exp {ι : Type*} (S : Finset ι) (f : ι → ℂ) (C μ w : ι → ℝ)
    {t : ℝ} (ht : 0 < |t|)
    (hf : ∀ j ∈ S, ‖f j‖ ≤ C j * |t| ^ μ j * Real.exp (-π * w j / 2 * |t|)) :
    ‖∏ j ∈ S, f j‖ ≤
      (∏ j ∈ S, C j) * |t| ^ (∑ j ∈ S, μ j) * Real.exp (-π * (∑ j ∈ S, w j) / 2 * |t|) := by
  rw [norm_prod]
  calc _ ≤ ∏ j ∈ S, (C j * |t| ^ μ j * Real.exp (-π * w j / 2 * |t|)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hf
    _ = _ := by
        simp only [Finset.prod_mul_distrib]
        rw [← Real.rpow_sum_of_pos ht, ← Real.exp_sum]
        congr 2; simp only [← Finset.sum_mul, ← Finset.mul_sum, div_eq_mul_inv]

private lemma prod_rpow_exp_le_norm {ι : Type*} (S : Finset ι) (f : ι → ℂ) (C μ w : ι → ℝ)
    {t : ℝ} (ht : 0 < |t|) (hC : ∀ j ∈ S, 0 < C j)
    (hf : ∀ j ∈ S, C j * |t| ^ μ j * Real.exp (-π * w j / 2 * |t|) ≤ ‖f j‖) :
    (∏ j ∈ S, C j) * |t| ^ (∑ j ∈ S, μ j) * Real.exp (-π * (∑ j ∈ S, w j) / 2 * |t|) ≤
      ‖∏ j ∈ S, f j‖ := by
  rw [norm_prod]
  calc _ = ∏ j ∈ S, (C j * |t| ^ μ j * Real.exp (-π * w j / 2 * |t|)) := by
        simp only [Finset.prod_mul_distrib]
        rw [← Real.rpow_sum_of_pos ht, ← Real.exp_sum]
        congr 2; simp only [← Finset.sum_mul, ← Finset.mul_sum, div_eq_mul_inv]
    _ ≤ _ := Finset.prod_le_prod₀ (fun j hj ↦ by have := hC j hj; positivity) hf

private lemma exists_vertical_strip_foxHKernel_bound {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ) {A : Fin p → ℝ} (hA : ∀ j, 0 < A j)
    (b : Fin q → ℂ) {B : Fin q → ℝ} (hB : ∀ j, 0 < B j)
    {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    ∃ C μ T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖foxHKernel m n a A b B ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ μ * Real.exp (-π * foxHConvergenceCoeff m n A B / 2 * |t|) := by
  have h1 : ∀ j : Fin q, ∃ C μ T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖Complex.Gamma (b j + (B j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          C * |t| ^ μ * Real.exp (-π * B j / 2 * |t|) := fun j ↦ by
    obtain ⟨_, c₂, _, μ₂, T₀, _, hc₂, hT₀, h⟩ :=
      exists_vertical_strip_Gamma_affine_bounds (b j) (hB j).ne' hσ
    exact ⟨c₂, μ₂, T₀, hc₂, hT₀, fun σ hm t ht ↦ by
      simpa only [abs_of_pos (hB j)] using (h σ hm t ht).2⟩
  have h2 : ∀ j : Fin p, ∃ C μ T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖Complex.Gamma (1 - a j - (A j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          C * |t| ^ μ * Real.exp (-π * A j / 2 * |t|) := fun j ↦ by
    obtain ⟨_, c₂, _, μ₂, T₀, _, hc₂, hT₀, h⟩ :=
      exists_vertical_strip_Gamma_affine_bounds (1 - a j) (neg_ne_zero.mpr (hA j).ne') hσ
    refine ⟨c₂, μ₂, T₀, hc₂, hT₀, fun σ hm t ht ↦ ?_⟩
    rw [show 1 - a j - (A j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (1 - a j) + ((-A j : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) by push_cast; ring]
    simpa only [abs_neg, abs_of_pos (hA j)] using (h σ hm t ht).2
  have h3 : ∀ j : Fin q, ∃ C μ T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        C * |t| ^ μ * Real.exp (-π * B j / 2 * |t|) ≤
          ‖Complex.Gamma (1 - b j - (B j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ := fun j ↦ by
    obtain ⟨c₁, _, μ₁, _, T₀, hc₁, _, hT₀, h⟩ :=
      exists_vertical_strip_Gamma_affine_bounds (1 - b j) (neg_ne_zero.mpr (hB j).ne') hσ
    refine ⟨c₁, μ₁, T₀, hc₁, hT₀, fun σ hm t ht ↦ ?_⟩
    rw [show 1 - b j - (B j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (1 - b j) + ((-B j : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) by push_cast; ring]
    simpa only [abs_neg, abs_of_pos (hB j)] using (h σ hm t ht).1
  have h4 : ∀ j : Fin p, ∃ C μ T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        C * |t| ^ μ * Real.exp (-π * A j / 2 * |t|) ≤
          ‖Complex.Gamma (a j + (A j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ := fun j ↦ by
    obtain ⟨c₁, _, μ₁, _, T₀, hc₁, _, hT₀, h⟩ :=
      exists_vertical_strip_Gamma_affine_bounds (a j) (hA j).ne' hσ
    exact ⟨c₁, μ₁, T₀, hc₁, hT₀, fun σ hm t ht ↦ by
      simpa only [abs_of_pos (hA j)] using (h σ hm t ht).1⟩
  choose C₁ μ₁ T₁ hC₁ _ hb₁ using h1
  choose C₂ μ₂ T₂ hC₂ _ hb₂ using h2
  choose C₃ μ₃ T₃ hC₃ _ hb₃ using h3
  choose C₄ μ₄ T₄ hC₄ _ hb₄ using h4
  let T₀ : ℝ := max (max (Finset.univ.fold max 1 T₁) (Finset.univ.fold max 1 T₂))
    (max (Finset.univ.fold max 1 T₃) (Finset.univ.fold max 1 T₄))
  have hT₀ : 1 ≤ T₀ := (le_finset_fold_max Finset.univ 1 T₁).1.trans
    ((le_max_left _ _).trans (le_max_left _ _))
  have hT₁_le : ∀ j, T₁ j ≤ T₀ := fun j ↦
    ((le_finset_fold_max _ 1 T₁).2 j (Finset.mem_univ j)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hT₂_le : ∀ j, T₂ j ≤ T₀ := fun j ↦
    ((le_finset_fold_max _ 1 T₂).2 j (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have hT₃_le : ∀ j, T₃ j ≤ T₀ := fun j ↦
    ((le_finset_fold_max _ 1 T₃).2 j (Finset.mem_univ j)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hT₄_le : ∀ j, T₄ j ≤ T₀ := fun j ↦
    ((le_finset_fold_max _ 1 T₄).2 j (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hP₁ : 0 < ∏ j : Fin q with j.val < m, C₁ j := Finset.prod_pos fun j _ ↦ hC₁ j
  have hP₂ : 0 < ∏ j : Fin p with j.val < n, C₂ j := Finset.prod_pos fun j _ ↦ hC₂ j
  have hP₃ : 0 < ∏ j : Fin q with m ≤ j.val, C₃ j := Finset.prod_pos fun j _ ↦ hC₃ j
  have hP₄ : 0 < ∏ j : Fin p with n ≤ j.val, C₄ j := Finset.prod_pos fun j _ ↦ hC₄ j
  let C : ℝ := ((∏ j : Fin q with j.val < m, C₁ j) * (∏ j : Fin p with j.val < n, C₂ j)) /
    ((∏ j : Fin q with m ≤ j.val, C₃ j) * (∏ j : Fin p with n ≤ j.val, C₄ j))
  let μ : ℝ := ((∑ j : Fin q with j.val < m, μ₁ j) + (∑ j : Fin p with j.val < n, μ₂ j)) -
    ((∑ j : Fin q with m ≤ j.val, μ₃ j) + (∑ j : Fin p with n ≤ j.val, μ₄ j))
  refine ⟨C, μ, T₀, div_pos (mul_pos hP₁ hP₂) (mul_pos hP₃ hP₄), hT₀, fun σ hσm t ht ↦ ?_⟩
  have ht_pos : 0 < |t| := zero_lt_one.trans_le (hT₀.trans ht)
  have hnum1 := prod_norm_le_rpow_exp (Finset.univ.filter fun j : Fin q ↦ j.val < m)
    (fun j ↦ Complex.Gamma (b j + (B j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))
    C₁ μ₁ B ht_pos fun j _ ↦ hb₁ j σ hσm t ((hT₁_le j).trans ht)
  have hnum2 := prod_norm_le_rpow_exp (Finset.univ.filter fun j : Fin p ↦ j.val < n)
    (fun j ↦ Complex.Gamma (1 - a j - (A j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))
    C₂ μ₂ A ht_pos fun j _ ↦ hb₂ j σ hσm t ((hT₂_le j).trans ht)
  have hden1 := prod_rpow_exp_le_norm (Finset.univ.filter fun j : Fin q ↦ m ≤ j.val)
    (fun j ↦ Complex.Gamma (1 - b j - (B j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))
    C₃ μ₃ B ht_pos (fun j _ ↦ hC₃ j) fun j _ ↦ hb₃ j σ hσm t ((hT₃_le j).trans ht)
  have hden2 := prod_rpow_exp_le_norm (Finset.univ.filter fun j : Fin p ↦ n ≤ j.val)
    (fun j ↦ Complex.Gamma (a j + (A j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))
    C₄ μ₄ A ht_pos (fun j _ ↦ hC₄ j) fun j _ ↦ hb₄ j σ hσm t ((hT₄_le j).trans ht)
  rw [foxHKernel_def, norm_div, norm_mul, norm_mul]
  refine (div_le_div₀ (by positivity) (mul_le_mul hnum1 hnum2 (norm_nonneg _) (by positivity))
    (by positivity) (mul_le_mul hden1 hden2 (by positivity) (norm_nonneg _))).trans_eq ?_
  dsimp [C, μ, foxHConvergenceCoeff]
  rw [Real.rpow_sub ht_pos, Real.rpow_add ht_pos, Real.rpow_add ht_pos,
    show Real.exp (-π * ((∑ j : Fin p with j.val < n, A j) - (∑ j : Fin p with n ≤ j.val, A j) +
      (∑ j : Fin q with j.val < m, B j) - (∑ j : Fin q with m ≤ j.val, B j)) / 2 * |t|) =
      (Real.exp (-π * (∑ j : Fin q with j.val < m, B j) / 2 * |t|) *
        Real.exp (-π * (∑ j : Fin p with j.val < n, A j) / 2 * |t|)) /
      (Real.exp (-π * (∑ j : Fin q with m ≤ j.val, B j) / 2 * |t|) *
        Real.exp (-π * (∑ j : Fin p with n ≤ j.val, A j) / 2 * |t|)) by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring]
  field_simp [hP₃.ne', hP₄.ne', (Real.rpow_pos_of_pos ht_pos _).ne', (Real.exp_pos _).ne']

private lemma differentiableAt_finset_prod_aux {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (s : ℂ) (hf : ∀ j ∈ S, DifferentiableAt ℂ (f j) s) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ∏ j ∈ S, f j z) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a S ha ih =>
    have heq : (fun z : ℂ ↦ ∏ j ∈ insert a S, f j z) = fun z ↦ f a z * ∏ j ∈ S, f j z := by
      ext z; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a S)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma differentiableAt_foxHKernel_of_not_neg_nat {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ) (A : Fin p → ℝ) (b : Fin q → ℂ) (B : Fin q → ℝ) {s : ℂ}
    (hb_num : ∀ j : Fin q, j.val < m → ∀ k : ℕ, b j + (B j : ℂ) * s ≠ -(k : ℂ))
    (ha_num : ∀ j : Fin p, j.val < n → ∀ k : ℕ, 1 - a j - (A j : ℂ) * s ≠ -(k : ℂ))
    (hb_den : ∀ j : Fin q, m ≤ j.val → ∀ k : ℕ, 1 - b j - (B j : ℂ) * s ≠ -(k : ℂ))
    (ha_den : ∀ j : Fin p, n ≤ j.val → ∀ k : ℕ, a j + (A j : ℂ) * s ≠ -(k : ℂ)) :
    DifferentiableAt ℂ (foxHKernel m n a A b B) s := by
  refine ((differentiableAt_finset_prod_aux _ _ s fun j hj ↦
      (Complex.differentiableAt_Gamma _ (hb_num j (Finset.mem_filter.mp hj).2)).comp s
        (by fun_prop)).mul
    (differentiableAt_finset_prod_aux _ _ s fun j hj ↦
      (Complex.differentiableAt_Gamma _ (ha_num j (Finset.mem_filter.mp hj).2)).comp s
        (by fun_prop))).div
    ((differentiableAt_finset_prod_aux _ _ s fun j hj ↦
      (Complex.differentiableAt_Gamma _ (hb_den j (Finset.mem_filter.mp hj).2)).comp s
        (by fun_prop)).mul
    (differentiableAt_finset_prod_aux _ _ s fun j hj ↦
      (Complex.differentiableAt_Gamma _ (ha_den j (Finset.mem_filter.mp hj).2)).comp s
        (by fun_prop))) ?_
  exact mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun j hj ↦
      Complex.Gamma_ne_zero (hb_den j (Finset.mem_filter.mp hj).2))
    (Finset.prod_ne_zero_iff.mpr fun j hj ↦
      Complex.Gamma_ne_zero (ha_den j (Finset.mem_filter.mp hj).2))

private lemma differentiableAt_foxHKernel_of_re_pos {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ) (A : Fin p → ℝ) (b : Fin q → ℂ) (B : Fin q → ℝ) {s : ℂ}
    (hb_num : ∀ j : Fin q, j.val < m → 0 < (b j).re + B j * s.re)
    (ha_num : ∀ j : Fin p, j.val < n → 0 < 1 - (a j).re - A j * s.re)
    (hb_den : ∀ j : Fin q, m ≤ j.val → 0 < 1 - (b j).re - B j * s.re)
    (ha_den : ∀ j : Fin p, n ≤ j.val → 0 < (a j).re + A j * s.re) :
    DifferentiableAt ℂ (foxHKernel m n a A b B) s := by
  refine differentiableAt_foxHKernel_of_not_neg_nat m n a A b B
    (fun j hj k hk ↦ ?_) (fun j hj k hk ↦ ?_) (fun j hj k hk ↦ ?_) (fun j hj k hk ↦ ?_)
  · have hre := congrArg Complex.re hk; simp at hre
    linarith [hb_num j hj, Nat.cast_nonneg (α := ℝ) k]
  · have hre := congrArg Complex.re hk; simp at hre
    linarith [ha_num j hj, Nat.cast_nonneg (α := ℝ) k]
  · have hre := congrArg Complex.re hk; simp at hre
    linarith [hb_den j hj, Nat.cast_nonneg (α := ℝ) k]
  · have hre := congrArg Complex.re hk; simp at hre
    linarith [ha_den j hj, Nat.cast_nonneg (α := ℝ) k]

private lemma integrable_rpow_abs_mul_exp_neg_tail {C μ δ T₀ : ℝ}
    (hδ : 0 < δ) (hT₀ : 1 ≤ T₀) :
    IntegrableOn (fun t : ℝ ↦ C * |t| ^ μ * Real.exp (-δ * |t|)) {t : ℝ | T₀ ≤ |t|} := by
  have hlim : Tendsto (fun r : ℝ ↦ r ^ (μ + 2) * Real.exp (-δ * r)) atTop (𝓝 0) := by
    simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (μ + 2) δ hδ
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let M : ℝ := max R T₀
  have hM : 1 ≤ M := hT₀.trans (le_max_right R T₀)
  have hmeas : Measurable fun t : ℝ ↦ C * |t| ^ μ * Real.exp (-δ * |t|) := by fun_prop
  have htail : IntegrableOn (fun t : ℝ ↦ C * |t| ^ μ * Real.exp (-δ * |t|)) {t : ℝ | M ≤ |t|} := by
    refine ((integrable_inv_one_add_sq.const_mul (2 * |C|)).integrableOn).mono'
      hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_mem (measurableSet_le measurable_const measurable_norm)).mono fun t ht ↦ ?_
    have ht1 : 1 ≤ |t| := hM.trans ht
    have ht_pos : 0 < |t| := zero_lt_one.trans_le ht1
    have hball : |t| ^ (μ + 2) * Real.exp (-δ * |t|) ≤ 1 := by
      have hb := Metric.mem_ball.mp (hR |t| ((le_max_left R T₀).trans ht))
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hb; exact hb.le
    have hinv : (|t| ^ 2)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
      have ht_sq : 1 ≤ t ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
      rw [inv_le_comm₀ (sq_pos_of_pos ht_pos) (by positivity),
        show 2 * (1 + t ^ 2)⁻¹ = 2 / (1 + t ^ 2) by ring, inv_div, div_le_iff₀ (by positivity)]
      rw [sq_abs]; linarith
    have hrpow_eq : |t| ^ μ * Real.exp (-δ * |t|) =
        (|t| ^ (μ + 2) * Real.exp (-δ * |t|)) * (|t| ^ 2)⁻¹ := by
      rw [Real.rpow_add ht_pos, Real.rpow_two]; field_simp [(sq_pos_of_pos ht_pos).ne']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _),
      abs_of_pos (Real.exp_pos _), mul_assoc |C|, hrpow_eq]
    calc |C| * ((|t| ^ (μ + 2) * Real.exp (-δ * |t|)) * (|t| ^ 2)⁻¹)
        ≤ |C| * (1 * (2 * (1 + t ^ 2)⁻¹)) := by gcongr
      _ = 2 * |C| * (1 + t ^ 2)⁻¹ := by ring
  have hmid : IntegrableOn (fun t : ℝ ↦ C * |t| ^ μ * Real.exp (-δ * |t|))
      (Icc (-M) M ∩ {t : ℝ | T₀ ≤ |t|}) := by
    refine ContinuousOn.integrableOn_compact
      (isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)) fun x hx ↦ ?_
    have hx_ne : |x| ≠ 0 := (zero_lt_one.trans_le (hT₀.trans hx.2)).ne'
    exact (by fun_prop (disch := exact Or.inl hx_ne) :
      ContinuousAt (fun t : ℝ ↦ C * |t| ^ μ * Real.exp (-δ * |t|)) x).continuousWithinAt
  have hunion : {t : ℝ | T₀ ≤ |t|} =
      (Icc (-M) M ∩ {t : ℝ | T₀ ≤ |t|}) ∪ {t : ℝ | M ≤ |t|} := by
    ext t; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_Icc]
    exact ⟨fun ht ↦ if hle : |t| ≤ M then Or.inl ⟨abs_le.mp hle, ht⟩ else Or.inr (le_of_not_ge hle),
      fun h ↦ h.elim And.right ((le_max_right R T₀).trans ·)⟩
  rw [hunion]; exact hmid.union htail

/-- Vertical-Stirling sufficiency for `Hypergeometric.IsFoxHStrip`: if `m ≤ q`, `n ≤ p`,
`A j > 0`, `B j > 0`, the Mathai--Saxena--Haubold convergence coefficient
`foxHConvergenceCoeff m n A B` is strictly positive, the numerator Gamma arguments have positive
real part at `Re(s) = c`, and no denominator Gamma argument hits a nonpositive integer along
`Re(s) = c`, then `IsFoxHStrip m n a A b B c` holds. -/
theorem isFoxHStrip_of_foxHConvergenceCoeff_pos {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ) (A : Fin p → ℝ) (b : Fin q → ℂ) (B : Fin q → ℝ) (c : ℝ)
    (hm : m ≤ q) (hn : n ≤ p) (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 < B j)
    (hconv : 0 < foxHConvergenceCoeff m n A B)
    (hb_num : ∀ j : Fin q, j.val < m → 0 < (b j).re + B j * c)
    (ha_num : ∀ j : Fin p, j.val < n → 0 < 1 - (a j).re - A j * c)
    (hb_den : ∀ j : Fin q, m ≤ j.val → ∀ k : ℕ, 1 - (b j).re - B j * c ≠ -(k : ℝ))
    (ha_den : ∀ j : Fin p, n ≤ j.val → ∀ k : ℕ, (a j).re + A j * c ≠ -(k : ℝ)) :
    IsFoxHStrip m n a A b B c := by
  refine ⟨hm, hn, hA, hB, hb_num, ha_num, ?_⟩
  have hcont : Continuous fun t : ℝ ↦ foxHKernel m n a A b B ((c : ℂ) + (t : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hd := differentiableAt_foxHKernel_of_not_neg_nat m n a A b B
      (s := (c : ℂ) + (t : ℂ) * Complex.I)
      (fun j hj k h ↦ ?_) (fun j hj k h ↦ ?_) (fun j hj k h ↦ ?_) (fun j hj k h ↦ ?_)
    · exact hd.continuousAt.comp (f := fun y : ℝ ↦ (c : ℂ) + (y : ℂ) * Complex.I) (by fun_prop)
    · have hre := congrArg Complex.re h; rw [re_add_ofReal_mul_vert] at hre
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [hb_num j hj, Nat.cast_nonneg (α := ℝ) k]
    · have hre := congrArg Complex.re h; rw [re_sub_ofReal_mul_vert] at hre
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [ha_num j hj, Nat.cast_nonneg (α := ℝ) k]
    · have hre := congrArg Complex.re h; rw [re_sub_ofReal_mul_vert] at hre
      simp only [Complex.neg_re, Complex.natCast_re] at hre; exact hb_den j hj k hre
    · have hre := congrArg Complex.re h; rw [re_add_ofReal_mul_vert] at hre
      simp only [Complex.neg_re, Complex.natCast_re] at hre; exact ha_den j hj k hre
  obtain ⟨C, μ, T₀, _, hT₀, hbound⟩ :=
    exists_vertical_strip_foxHKernel_bound m n a hA b hB (le_refl c)
  have htail : IntegrableOn
      (fun t : ℝ ↦ foxHKernel m n a A b B ((c : ℂ) + (t : ℂ) * Complex.I)) {t : ℝ | T₀ ≤ |t|} := by
    refine (integrable_rpow_abs_mul_exp_neg_tail (C := C) (μ := μ)
      (by positivity : 0 < π * foxHConvergenceCoeff m n A B / 2) hT₀).mono'
      hcont.aestronglyMeasurable ?_
    refine (ae_restrict_mem (measurableSet_le measurable_const measurable_norm)).mono fun t ht ↦ ?_
    simpa [div_eq_mul_inv] using hbound c (left_mem_Icc.mpr le_rfl) t ht
  have huniv : (univ : Set ℝ) = Icc (-T₀) T₀ ∪ {t : ℝ | T₀ ≤ |t|} := by
    ext t; simp only [mem_univ, mem_union, mem_Icc, mem_ofPred_eq, true_iff]
    exact if hle : |t| ≤ T₀ then Or.inl (abs_le.mp hle) else Or.inr (le_of_not_ge hle)
  rw [Complex.VerticalIntegrable, ← integrableOn_univ, huniv]
  exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).union htail

/-- Open vertical-strip validity predicate `IsFoxHOpenStrip m n a A b B c₁ c₂`: `c₁ < c₂`,
order bounds `m ≤ q`, `n ≤ p`, positive `A j, B j`, strictly positive convergence coefficient
`foxHConvergenceCoeff m n A B`, and pole-free real-part conditions on `(c₁, c₂)`. -/
def IsFoxHOpenStrip {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (c₁ c₂ : ℝ) : Prop :=
  c₁ < c₂ ∧ m ≤ q ∧ n ≤ p ∧ (∀ j, 0 < A j) ∧ (∀ j, 0 < B j) ∧
  0 < foxHConvergenceCoeff m n A B ∧
  (∀ j : Fin q, j.val < m → 0 ≤ (b j).re + B j * c₁) ∧
  (∀ j : Fin p, j.val < n → 0 ≤ 1 - (a j).re - A j * c₂) ∧
  (∀ j : Fin q, m ≤ j.val → 0 ≤ 1 - (b j).re - B j * c₂) ∧
  (∀ j : Fin p, n ≤ j.val → 0 ≤ (a j).re + A j * c₁)

/-- Characterization of `Hypergeometric.IsFoxHOpenStrip`. -/
@[simp, grind =]
theorem isFoxHOpenStrip_iff {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (c₁ c₂ : ℝ) :
    IsFoxHOpenStrip m n a A b B c₁ c₂ ↔
      c₁ < c₂ ∧ m ≤ q ∧ n ≤ p ∧ (∀ j, 0 < A j) ∧ (∀ j, 0 < B j) ∧
      0 < foxHConvergenceCoeff m n A B ∧
      (∀ j : Fin q, j.val < m → 0 ≤ (b j).re + B j * c₁) ∧
      (∀ j : Fin p, j.val < n → 0 ≤ 1 - (a j).re - A j * c₂) ∧
      (∀ j : Fin q, m ≤ j.val → 0 ≤ 1 - (b j).re - B j * c₂) ∧
      (∀ j : Fin p, n ≤ j.val → 0 ≤ (a j).re + A j * c₁) := Iff.rfl

private lemma IsFoxHOpenStrip.isFoxHStrip {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ} {c₁ c₂ c : ℝ}
    (h : IsFoxHOpenStrip m n a A b B c₁ c₂) (hc : c ∈ Ioo c₁ c₂) : IsFoxHStrip m n a A b B c := by
  obtain ⟨_, hm, hn, hA, hB, hconv, hb₁, ha₂, hb₂, ha₁⟩ := h
  refine isFoxHStrip_of_foxHConvergenceCoeff_pos m n a A b B c hm hn hA hB hconv
    (fun j hj ↦ by nlinarith [hb₁ j hj, hB j, hc.1])
    (fun j hj ↦ by nlinarith [ha₂ j hj, hA j, hc.2])
    (fun j hj k _ ↦ by
      have hpos : 0 < 1 - (b j).re - B j * c := by nlinarith [hb₂ j hj, hB j, hc.2]
      linarith [Nat.cast_nonneg (α := ℝ) k])
    (fun j hj k _ ↦ by
      have hpos : 0 < (a j).re + A j * c := by nlinarith [ha₁ j hj, hA j, hc.1]
      linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma IsFoxHOpenStrip.differentiableOn_foxHKernel {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ} {c₁ c₂ : ℝ}
    (h : IsFoxHOpenStrip m n a A b B c₁ c₂) :
    DifferentiableOn ℂ (foxHKernel m n a A b B) {z : ℂ | c₁ < z.re ∧ z.re < c₂} := by
  obtain ⟨_, _, _, hA, hB, _, hb₁, ha₂, hb₂, ha₁⟩ := h; intro z hz
  exact (differentiableAt_foxHKernel_of_re_pos m n a A b B
    (fun j hj ↦ by nlinarith [hb₁ j hj, hB j, hz.1])
    (fun j hj ↦ by nlinarith [ha₂ j hj, hA j, hz.2])
    (fun j hj ↦ by nlinarith [hb₂ j hj, hB j, hz.2])
    (fun j hj ↦ by nlinarith [ha₁ j hj, hA j, hz.1])).differentiableWithinAt

private lemma IsFoxHOpenStrip.tendsto_foxHKernel_horizontal {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ} {c₁ c₂ : ℝ}
    (h : IsFoxHOpenStrip m n a A b B c₁ c₂) (σ₁ σ₂ : ℝ) (_ : c₁ < σ₁) (_ : σ₂ < c₂) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| →
      ∀ σ ∈ Icc σ₁ σ₂, ‖foxHKernel m n a A b B ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε := by
  rcases lt_or_ge σ₂ σ₁ with hlt | hle
  · exact fun _ _ ↦ ⟨0, fun _ _ _ hσ ↦ absurd (hσ.1.trans hσ.2) (not_le.mpr hlt)⟩
  obtain ⟨_, _, _, hA, hB, hconv, _, _, _, _⟩ := h
  obtain ⟨C, μ, T₁, hC, hT₁, hbound⟩ := exists_vertical_strip_foxHKernel_bound m n a hA b hB hle
  let δ : ℝ := π * foxHConvergenceCoeff m n A B / 2; have hδ : 0 < δ := by positivity
  have hlim : Tendsto (fun r : ℝ ↦ C * (r ^ μ * Real.exp (-δ * r))) atTop (𝓝 0) := by
    simpa [neg_mul] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero μ δ hδ).const_mul C
  intro ε hε; obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 hε))
  refine ⟨max R T₁, fun t ht σ hσ ↦ ?_⟩
  have hle_bd := hbound σ hσ t ((le_max_right R T₁).trans ht)
  have hdist := Metric.mem_ball.mp (hR |t| ((le_max_left R T₁).trans ht))
  have ht_pos : 0 < |t| := zero_lt_one.trans_le (hT₁.trans ((le_max_right R T₁).trans ht))
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hdist
  have hrew : C * |t| ^ μ * Real.exp (-π * foxHConvergenceCoeff m n A B / 2 * |t|) =
      C * (|t| ^ μ * Real.exp (-δ * |t|)) := by dsimp [δ]; ring_nf
  linarith

end ConvergenceStrip

/-! ### 3. Fox $H$-Function on $\mathbb{C}$ and $(0, \infty)$ -/

section Definitions

/-- The Fox $H$-function $H_{p,q}^{m,n}(z)$ defined as the Mellin--Barnes vertical-line integral
`(2 * π : ℂ)⁻¹ * ∫ t : ℝ, foxHKernel m n a A b B (c + t * I) * z ^ (-(c + t * I))` along
`Re(s) = c`. -/
def foxH {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (c : ℝ) (z : ℂ) : ℂ :=
  ((2 * Real.pi : ℂ)⁻¹) *
    ∫ t : ℝ, foxHKernel m n a A b B ((c : ℂ) + (t : ℂ) * Complex.I) *
      z ^ (-((c : ℂ) + (t : ℂ) * Complex.I))

/-- Definitional expansion of `Hypergeometric.foxH`. -/
theorem foxH_def {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (c : ℝ) (z : ℂ) :
    foxH m n a A b B c z =
      ((2 * Real.pi : ℂ)⁻¹) *
        ∫ t : ℝ, foxHKernel m n a A b B ((c : ℂ) + (t : ℂ) * Complex.I) *
          z ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) := rfl

/-- Real-argument specialization `foxHReal m n a A b B c x = foxH m n a A b B c (x : ℂ)` of the
Fox $H$-function. -/
def foxHReal {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (c : ℝ) (x : ℝ) : ℂ := foxH m n a A b B c (x : ℂ)

/-- Definitional expansion of `Hypergeometric.foxHReal`. -/
theorem foxHReal_def {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (c : ℝ) (x : ℝ) :
    foxHReal m n a A b B c x = foxH m n a A b B c (x : ℂ) := rfl

/-- Equivalence `foxHReal m n a A b B c x = foxH m n a A b B c (x : ℂ)`. -/
@[simp, grind =]
theorem foxHReal_eq_foxH {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (c : ℝ) (x : ℝ) :
    foxHReal m n a A b B c x = foxH m n a A b B c (x : ℂ) := rfl

/-- Identification of `Hypergeometric.foxHReal` with Mathlib's inverse Mellin transform
`mellinInv c (foxHKernel m n a A b B) x`. -/
theorem foxHReal_eq_mellinInv {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (c : ℝ) (x : ℝ) :
    foxHReal m n a A b B c x = mellinInv c (foxHKernel m n a A b B) x := by
  rw [foxHReal_def, foxH_def, mellinInv, Complex.real_smul, one_div]
  have hcast : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; rfl
  rw [hcast]; congr 1; exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)

end Definitions

/-! ### 4. Power-Shift and Argument-Inversion Identities on $(0, \infty)$ -/

section Symmetries

/-- **Power-shift identity for the Fox $H$-function**: for `0 < x`, multiplying `foxHReal` by
`(x : ℂ) ^ σ` shifts `a j ↦ a j + σ * A j`, `b j ↦ b j + σ * B j`, and the vertical contour
abscissa `c ↦ c - σ.re`. -/
theorem foxHReal_mul_rpow {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (c : ℝ) (σ : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ σ * foxHReal m n a A b B c x =
      foxHReal m n (fun j ↦ a j + σ * (A j : ℂ)) A
        (fun j ↦ b j + σ * (B j : ℂ)) B (c - σ.re) x := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [foxHReal_def, foxH_def, foxHReal_def, foxH_def,
    ← mul_assoc, mul_comm ((x : ℂ) ^ σ), mul_assoc, ← integral_const_mul]; congr 1
  have hsub := integral_sub_right_eq_self (μ := volume)
    (fun t : ℝ ↦ foxHKernel m n (fun j ↦ a j + σ * (A j : ℂ)) A
      (fun j ↦ b j + σ * (B j : ℂ)) B (((c - σ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      (x : ℂ) ^ (-(((c - σ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I))) σ.im
  rw [← hsub]; refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
  have hs_eq : ((c - σ.re : ℝ) : ℂ) + ((t - σ.im : ℝ) : ℂ) * Complex.I =
      ((c : ℂ) + (t : ℂ) * Complex.I) - σ := by apply Complex.ext <;> simp
  rw [hs_eq, foxHKernel_shift, mul_left_comm, ← Complex.cpow_add _ _ hx0]; congr 2; ring

/-- **Argument-inversion identity for the Fox $H$-function**: for `0 < x`, evaluating
`foxHReal m n a A b B c` at `x⁻¹` equals `foxHReal n m (fun j ↦ 1 - b j) B (fun j ↦ 1 - a j) A (-c)`
at `x`. -/
theorem foxHReal_inv {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    foxHReal m n a A b B c x⁻¹ = foxHReal n m (fun j ↦ 1 - b j) B (fun j ↦ 1 - a j) A (-c) x := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [foxHReal_def, foxH_def, foxHReal_def, foxH_def]; congr 1; rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
  have hs_neg : (c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I =
      -(((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by apply Complex.ext <;> simp
  rw [hs_neg, ← foxHKernel_neg, neg_neg]; congr 1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hx.ne')),
    Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log (inv_nonneg.mpr hx.le),
    Real.log_inv, Complex.ofReal_neg, ← Complex.ofReal_log hx.le]; congr 1; ring

end Symmetries

/-! ### 5. Classical Special-Function Realizations on $(0, \infty)$ -/

section SpecialFunctions

/-- **Exponential specialization**: $H_{0,1}^{1,0}\!\left[x \;\middle|\; (0, 1)\right] = e^{-x}$
for `0 < x` and `0 < c`. -/
theorem foxH_zero_one_one_zero_eq_exp_neg {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    foxHReal 1 0 ![] ![] ![0] ![1] c x = Complex.exp (-x) := by
  rw [foxHReal_eq_mellinInv]
  have hker : foxHKernel 1 0 ![] ![] ![0] ![1] = Complex.Gamma := by ext s; simp [foxHKernel_def]
  rw [hker, Complex.mellinInv_Gamma hc hx, Complex.ofReal_exp, Complex.ofReal_neg]

/-- **Binomial / algebraic specialization**:
$\Gamma(\nu)^{-1} H_{1,1}^{1,1}[x \mid (1 - \nu, 1); (0, 1)] = (1 + x)^{-\nu}$
for `0 < x`, `0 < ν.re`, and `0 < c < ν.re`. -/
theorem foxH_one_one_one_one_eq_one_add_rpow {ν : ℂ} {c x : ℝ}
    (hx : 0 < x) (hν : 0 < ν.re) (hc₀ : 0 < c) (hcν : c < ν.re) :
    (Complex.Gamma ν)⁻¹ * foxHReal 1 1 ![1 - ν] ![1] ![0] ![1] c x = ((1 + x : ℝ) : ℂ) ^ (-ν) := by
  let f : ℝ → ℂ := fun t ↦ (1 + (t : ℂ)) ^ (-ν)
  have hker : ∀ s : ℂ, foxHKernel 1 1 ![1 - ν] ![1] ![0] ![1] s =
      Complex.Gamma s * Complex.Gamma (ν - s) := fun s ↦ by simp [foxHKernel_def]
  have hstrip : IsFoxHOpenStrip 1 1 ![1 - ν] ![1] ![0] ![1] 0 ν.re := by
    refine ⟨hν, le_rfl, le_rfl, fun j ↦ by fin_cases j; exact zero_lt_one,
      fun j ↦ by fin_cases j; exact zero_lt_one, by simp [foxHConvergenceCoeff_def],
      fun j _ ↦ by fin_cases j; simp, fun j _ ↦ by fin_cases j; simp [Complex.sub_re],
      fun j hj ↦ by fin_cases j; exact absurd hj (Nat.not_succ_le_zero 0),
      fun j hj ↦ by fin_cases j; exact absurd hj (Nat.not_succ_le_zero 0)⟩
  have hline : ∀ t : ℝ,
      (Complex.Gamma ν)⁻¹ * foxHKernel 1 1 ![1 - ν] ![1] ![0] ![1] ((c : ℂ) + (t : ℂ) * Complex.I) =
        mellin f ((c : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    rw [hker, (MeasureTheory.hasMellin_one_add_cpow_neg (by simp [hc₀]) (by simp [hcν])).2]; ring
  have hconv : MellinConvergent f c :=
    (MeasureTheory.hasMellin_one_add_cpow_neg (s := (c : ℂ)) (by simpa using hc₀)
      (by simpa using hcν)).1
  have hvi : Complex.VerticalIntegrable (mellin f) c :=
    ((hstrip.isFoxHStrip ⟨hc₀, hcν⟩).2.2.2.2.2.2.const_mul (Complex.Gamma ν)⁻¹).congr
      (Eventually.of_forall hline)
  have hcont : ContinuousAt f x := by
    have hf_eq : f = fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-ν) := by ext t; simp [f]
    rw [hf_eq]
    exact (Complex.continuousAt_ofReal_cpow_const (1 + x) (-ν) (Or.inr (by linarith))).comp
      (continuous_const.add continuous_id).continuousAt
  have hinv := mellinInv_mellin_eq c f hx hconv hvi hcont
  rw [foxHReal_def, foxH_def, ← mul_assoc, mul_comm (Complex.Gamma ν)⁻¹, mul_assoc,
    ← integral_const_mul]
  have heq_int : (∫ t : ℝ, (Complex.Gamma ν)⁻¹ *
      (foxHKernel 1 1 ![1 - ν] ![1] ![0] ![1] ((c : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)))) =
      ∫ t : ℝ, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) •
        mellin f ((c : ℂ) + (t : ℂ) * Complex.I) := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [← mul_assoc, hline t, smul_eq_mul, mul_comm]
  rw [heq_int]
  have hmellinInv_eq : ((2 * Real.pi : ℂ)⁻¹) *
      ∫ t : ℝ, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) •
        mellin f ((c : ℂ) + (t : ℂ) * Complex.I) = mellinInv c (mellin f) x := by
    rw [mellinInv, Complex.real_smul, one_div]
    have hcast : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; rfl
    rw [hcast]
  rw [hmellinInv_eq, hinv]; simp [f]

private lemma real_log_one_add_eq_integral {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) = ∫ u in (0 : ℝ)..1, t / (1 + u * t) := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ ↦ Real.log (1 + v * t)) (t / (1 + u * t)) u := by
    intro u hu; rw [uIcc_of_le zero_le_one] at hu
    have hd : HasDerivAt (fun v : ℝ ↦ 1 + v * t) t u := by
      simpa using ((hasDerivAt_id u).mul_const t).const_add 1
    simpa [div_eq_inv_mul] using hd.log (by nlinarith [hu.1])
  have hint : IntervalIntegrable (fun u : ℝ ↦ t / (1 + u * t)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_; rw [uIcc_of_le zero_le_one] at hu
    exact (ContinuousAt.div continuousAt_const
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
      (by simp only [Pi.add_apply, Pi.mul_apply, id_eq]; nlinarith [hu.1])).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp [mul_comm]

private lemma hasMellin_log_one_add {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 0) :
    HasMellin (fun t : ℝ ↦ (Real.log (1 + t) : ℂ)) s
      (-(Complex.Gamma s * Complex.Gamma (-s))) := by
  have hbeta := MeasureTheory.hasMellin_one_add_inv (s := s + 1)
    (by simp; linarith) (by simp; linarith)
  have hbeta_norm : IntegrableOn (fun v : ℝ ↦ v ^ s.re / (1 + v)) (Ioi 0) := by
    refine IntegrableOn.congr_fun hbeta.1.norm (fun v (hv : 0 < v) ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hv,
      Complex.sub_re, Complex.add_re, Complex.one_re, add_sub_cancel_right]
    congr 1; rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hu_int : IntegrableOn (fun u : ℝ ↦ u ^ (-s.re - 1)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  let G : ℝ × ℝ → ℂ := fun q ↦ (q.2 : ℂ) ^ s / (1 + (q.1 : ℂ) * (q.2 : ℂ))
  have hG_meas : AEStronglyMeasurable G
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioi 0))) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable (fun q hq ↦ ?_)
      (measurableSet_Ioc.prod measurableSet_Ioi)
    have hden : 1 + (q.1 : ℂ) * (q.2 : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by linarith [mul_pos hq.1.1 hq.2])
    exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hq.2.ne')).comp
      continuous_snd.continuousAt).div (by fun_prop) hden |>.continuousWithinAt
  have hG_prod : Integrable G ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hG_meas]; constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      have hscale := (integrableOn_Ioi_comp_mul_left_iff
        (fun v : ℝ ↦ v ^ s.re / (1 + v)) 0 hu0).mpr (by simpa [mul_zero] using hbeta_norm)
      have hG_u : AEStronglyMeasurable (fun t ↦ G (u, t)) (volume.restrict (Ioi 0)) :=
        ContinuousOn.aestronglyMeasurable (fun t (ht : 0 < t) ↦
          ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.ne')).div (by fun_prop) (by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add]
            exact Complex.ofReal_ne_zero.mpr (by linarith [mul_pos hu0 ht]))).continuousWithinAt)
          measurableSet_Ioi
      refine (hscale.const_mul (u ^ (-s.re))).mono' hG_u ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t); dsimp only [G]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.mul_rpow hu0.le ht.le, ← mul_div_assoc, ← mul_assoc,
        ← Real.rpow_add hu0, neg_add_cancel, Real.rpow_zero, one_mul]
    · refine (hu_int.const_mul (∫ v in Ioi (0 : ℝ), v ^ s.re / (1 + v))).mono'
        (AEStronglyMeasurable.integral_prod_right' hG_meas.norm) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hcongr : ∀ t ∈ Ioi (0 : ℝ), ‖G (u, t)‖ =
          u ^ (-s.re - 1) * (u * ((u * t) ^ s.re / (1 + u * t))) := by
        intro t (ht : 0 < t); dsimp only [G]
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht,
          ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.mul_rpow hu0.le ht.le,
          sub_eq_add_neg, Real.rpow_add hu0, Real.rpow_neg hu0.le, Real.rpow_neg_one]
        field_simp [hu0.ne', (Real.rpow_pos_of_pos hu0 _).ne']
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, integral_const_mul,
        integral_comp_mul_left_Ioi (fun v : ℝ ↦ v ^ s.re / (1 + v)) 0 hu0, mul_zero,
        smul_eq_mul, ← mul_assoc u, mul_inv_cancel₀ hu0.ne', one_mul, mul_comm]
  have hinner_t : ∀ t ∈ Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) * (Real.log (1 + t) : ℂ) = ∫ u in Ioc (0 : ℝ) 1, G (u, t) := by
    intro t (ht : 0 < t)
    rw [real_log_one_add_eq_integral ht.le, intervalIntegral.integral_of_le zero_le_one]
    simp only [← Complex.coe_algebraMap, ← integral_ofReal, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_; dsimp only [G]
    simp only [Complex.coe_algebraMap, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_mul]
    rw [← mul_div_assoc]; congr 1
    conv_lhs => arg 2; rw [← Complex.cpow_one (t : ℂ)]
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'), sub_add_cancel]
  have hright : IntegrableOn (fun t : ℝ ↦ ∫ u in Ioc (0 : ℝ) 1, G (u, t)) (Ioi 0) :=
    Integrable.integral_prod_right hG_prod
  have hconv : MellinConvergent (fun t : ℝ ↦ (Real.log (1 + t) : ℂ)) s :=
    IntegrableOn.congr_fun hright (fun t ht ↦ by rw [smul_eq_mul, hinner_t t ht]) measurableSet_Ioi
  refine ⟨hconv, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi
    (fun t ht ↦ by rw [smul_eq_mul, hinner_t t ht]), ← integral_integral_swap hG_prod]
  have hinner_u : ∀ u ∈ Ioc (0 : ℝ) 1,
      (∫ t in Ioi (0 : ℝ), G (u, t)) =
        (u : ℂ) ^ (-s - 1) * (Complex.Gamma (s + 1) * Complex.Gamma (-s)) := by
    intro u hu; have hu0 : 0 < u := hu.1
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have hcongr : EqOn (fun t : ℝ ↦ G (u, t))
        (fun t : ℝ ↦ ((u : ℂ) ^ (-s - 1) * (u : ℂ)) *
          (((u * t : ℝ) : ℂ) ^ ((s + 1) - 1) * (1 + ((u * t : ℝ) : ℂ))⁻¹)) (Ioi 0) := by
      intro t _; dsimp only [G]
      rw [add_sub_cancel_right, Complex.ofReal_mul, Complex.ofReal_mul_cpow hu0.le]
      have hpow_eq : (u : ℂ) ^ (-s - 1) * ((u : ℂ) * (u : ℂ) ^ s) = 1 := by
        calc (u : ℂ) ^ (-s - 1) * ((u : ℂ) * (u : ℂ) ^ s)
            = (u : ℂ) ^ (-s - 1) * ((u : ℂ) ^ (1 : ℂ) * (u : ℂ) ^ s) := by rw [Complex.cpow_one]
          _ = (u : ℂ) ^ ((-s - 1) + (1 + s)) := by
              rw [← Complex.cpow_add _ _ hu_ne, ← Complex.cpow_add _ _ hu_ne]
          _ = 1 := by rw [show -s - 1 + (1 + s) = 0 by ring, Complex.cpow_zero]
      calc (t : ℂ) ^ s / (1 + (u : ℂ) * (t : ℂ))
          = ((u : ℂ) ^ (-s - 1) * ((u : ℂ) * (u : ℂ) ^ s)) *
              ((t : ℂ) ^ s * (1 + (u : ℂ) * (t : ℂ))⁻¹) := by rw [hpow_eq, one_mul, div_eq_mul_inv]
        _ = _ := by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_comp_mul_left_Ioi
        (fun v : ℝ ↦ (v : ℂ) ^ ((s + 1) - 1) * (1 + (v : ℂ))⁻¹) 0 hu0,
      mul_zero, Complex.real_smul, ← mul_assoc]
    have hG := Complex.Gamma_mul_Gamma_one_sub (s + 1)
    rw [show 1 - (s + 1) = -s by ring] at hG
    have h2 := hbeta.2; rw [mellin, ← hG] at h2
    rw [show (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ ((s + 1) - 1) * (1 + (v : ℂ))⁻¹) =
      Complex.Gamma (s + 1) * Complex.Gamma (-s) by simpa only [smul_eq_mul] using h2]
    push_cast; field_simp [hu_ne]
  rw [setIntegral_congr_fun measurableSet_Ioc hinner_u, integral_mul_const]
  have hu_cpow : (∫ u in Ioc (0 : ℝ) 1, (u : ℂ) ^ (-s - 1)) = -(1 / s) := by
    have h1 := (hasMellin_one_Ioc (s := -s) (by rw [Complex.neg_re]; linarith)).2
    rw [mellin, ← integral_indicator measurableSet_Ioi] at h1
    have hsupp : (Ioi (0 : ℝ)).indicator
        (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1) • (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) u) =
        (Ioc (0 : ℝ) 1).indicator (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1)) := by
      ext u; by_cases hu : u ∈ Ioc (0 : ℝ) 1
      · simp [hu, Ioc_subset_Ioi_self hu]
      · simp [hu]
    rw [hsupp, integral_indicator measurableSet_Ioc] at h1; rw [h1]; ring
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs₁; linarith
  rw [hu_cpow, Complex.Gamma_add_one s hs_ne]; field_simp [hs_ne]

/-- **Logarithm specialization**:
$H_{2,2}^{1,2}[x \mid (1, 1), (1, 1); (1, 1), (0, 1)] = \log(1 + x)$
for `0 < x` and `-1 < c < 0`. -/
theorem foxH_two_two_one_two_eq_log_one_add {c x : ℝ}
    (hx : 0 < x) (hc₀ : -1 < c) (hc₁ : c < 0) :
    foxHReal 1 2 ![1, 1] ![1, 1] ![1, 0] ![1, 1] c x = (Real.log (1 + x) : ℂ) := by
  let f : ℝ → ℂ := fun t ↦ (Real.log (1 + t) : ℂ)
  have hker : ∀ s : ℂ, s ≠ 0 →
      foxHKernel 1 2 ![1, 1] ![1, 1] ![1, 0] ![1, 1] s =
        -(Complex.Gamma s * Complex.Gamma (-s)) := by
    intro s hs
    have hker₀ : foxHKernel 1 2 ![1, 1] ![1, 1] ![1, 0] ![1, 1] s =
        Complex.Gamma (1 + s) * (Complex.Gamma (-s) * Complex.Gamma (-s)) /
          Complex.Gamma (1 - s) := by
      simp [foxHKernel_def, Finset.prod_filter, Fin.prod_univ_two]
    rw [hker₀, show 1 + s = s + 1 by ring, Complex.Gamma_add_one s hs,
      show (1 : ℂ) - s = -s + 1 by ring, Complex.Gamma_add_one (-s) (neg_ne_zero.mpr hs)]
    rcases eq_or_ne (Complex.Gamma (-s)) 0 with hG0 | hGne
    · simp [hG0]
    · field_simp [hs, hGne]
  have hstrip : IsFoxHOpenStrip 1 2 ![1, 1] ![1, 1] ![1, 0] ![1, 1] (-1) 0 := by
    refine ⟨by norm_num, by decide, by decide,
      fun j ↦ by fin_cases j <;> exact zero_lt_one,
      fun j ↦ by fin_cases j <;> exact zero_lt_one,
      by simp [foxHConvergenceCoeff_def, Finset.sum_filter, Fin.sum_univ_two],
      fun j hj ↦ by fin_cases j <;> simp at hj ⊢, fun j _ ↦ by fin_cases j <;> simp,
      fun j hj ↦ by fin_cases j <;> simp at hj ⊢, fun j hj ↦ by fin_cases j <;> simp at hj⟩
  have hline : ∀ t : ℝ,
      foxHKernel 1 2 ![1, 1] ![1, 1] ![1, 0] ![1, 1] ((c : ℂ) + (t : ℂ) * Complex.I) =
        mellin f ((c : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    have h0 : -1 < ((c : ℂ) + (t : ℂ) * Complex.I).re := by simp [hc₀]
    have h1 : ((c : ℂ) + (t : ℂ) * Complex.I).re < 0 := by simp [hc₁]
    have hs_ne : ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := fun h0' ↦ by
      rw [h0', Complex.zero_re] at h1; linarith
    rw [hker _ hs_ne, (hasMellin_log_one_add h0 h1).2]
  have hconv : MellinConvergent f c :=
    (hasMellin_log_one_add (s := (c : ℂ)) (by simpa using hc₀) (by simpa using hc₁)).1
  have hvi : Complex.VerticalIntegrable (mellin f) c :=
    (hstrip.isFoxHStrip ⟨hc₀, hc₁⟩).2.2.2.2.2.2.congr (Eventually.of_forall hline)
  have hcont : ContinuousAt f x := Complex.continuous_ofReal.continuousAt.comp
    ((Real.continuousAt_log (by linarith)).comp (by fun_prop))
  have hinv := mellinInv_mellin_eq c f hx hconv hvi hcont
  rw [foxHReal_eq_mellinInv]
  have heq : mellinInv c (foxHKernel 1 2 ![1, 1] ![1, 1] ![1, 0] ![1, 1]) x =
      mellinInv c (mellin f) x := by
    simp only [mellinInv]; congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only; rw [hline y]
  rw [heq]; exact hinv

end SpecialFunctions

/-! ### 6. Mellin Transform and Half-Line Integral Formulas -/

section IntegralIdentities

/-- **Mellin transform of `Hypergeometric.foxHReal` (`HasMellin` form)**: inside an open valid
vertical strip `IsFoxHOpenStrip m n a A b B c₁ c₂`, for every `c ∈ (c₁, c₂)` and every `s : ℂ`
with `c₁ < s.re < c₂`, `foxHReal m n a A b B c` has Mellin transform `foxHKernel m n a A b B s`. -/
theorem hasMellin_foxHReal {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ}
    {c₁ c₂ c : ℝ} {s : ℂ}
    (hstrip : IsFoxHOpenStrip m n a A b B c₁ c₂)
    (hc : c ∈ Ioo c₁ c₂) (hs₀ : c₁ < s.re) (hs₁ : s.re < c₂) :
    HasMellin (foxHReal m n a A b B c) s (foxHKernel m n a A b B s) := by
  have hm := MeasureTheory.hasMellin_mellinInv_of_strip hc hs₀ hs₁
    hstrip.differentiableOn_foxHKernel
    (fun σ hσ ↦ (hstrip.isFoxHStrip hσ).2.2.2.2.2.2)
    hstrip.tendsto_foxHKernel_horizontal
  refine ⟨hm.1.congr_fun
    (fun x _ ↦ by dsimp only; rw [foxHReal_eq_mellinInv]) measurableSet_Ioi, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi
    (fun x _ ↦ by rw [foxHReal_eq_mellinInv])]
  exact hm.2

/-- **Mellin transform of `Hypergeometric.foxHReal`**: inside an open valid vertical strip
`IsFoxHOpenStrip m n a A b B c₁ c₂`, for `c ∈ (c₁, c₂)` and `c₁ < s.re < c₂`,
`mellin (foxHReal m n a A b B c) s = foxHKernel m n a A b B s`. -/
theorem mellin_foxHReal {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ}
    {c₁ c₂ c : ℝ} {s : ℂ}
    (hstrip : IsFoxHOpenStrip m n a A b B c₁ c₂)
    (hc : c ∈ Ioo c₁ c₂) (hs₀ : c₁ < s.re) (hs₁ : s.re < c₂) :
    mellin (foxHReal m n a A b B c) s = foxHKernel m n a A b B s :=
  (hasMellin_foxHReal hstrip hc hs₀ hs₁).2

/-- **Scaled power-law Mellin integral of `Hypergeometric.foxHReal`**: for `0 < α`, `0 < σ`, and
`w : ℂ` with `(w / (σ : ℂ)).re = c` inside an open valid strip `IsFoxHOpenStrip m n a A b B c₁ c₂`,
`∫ x in Set.Ioi 0, (x : ℂ) ^ (w - 1) * foxHReal m n a A b B c (α * x ^ σ)` equals
`(σ : ℂ)⁻¹ * (α : ℂ) ^ (-w / (σ : ℂ)) * foxHKernel m n a A b B (w / (σ : ℂ))`. -/
theorem integral_Ioi_rpow_mul_foxHReal {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ}
    {c₁ c₂ c α σ : ℝ} {w : ℂ}
    (hstrip : IsFoxHOpenStrip m n a A b B c₁ c₂)
    (hc : c ∈ Ioo c₁ c₂) (hα : 0 < α) (hσ : 0 < σ)
    (hw : (w / (σ : ℂ)).re = c) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (w - 1) * foxHReal m n a A b B c (α * x ^ σ)) =
      (σ : ℂ)⁻¹ * (α : ℂ) ^ (-w / (σ : ℂ)) * foxHKernel m n a A b B (w / (σ : ℂ)) := by
  have hs₀ : c₁ < (w / (σ : ℂ)).re := hw ▸ hc.1
  have hs₁ : (w / (σ : ℂ)).re < c₂ := hw ▸ hc.2
  have h1 := mellin_comp_rpow (fun y : ℝ ↦ foxHReal m n a A b B c (α * y)) w σ
  have h2 := mellin_comp_mul_left (foxHReal m n a A b B c) (w / (σ : ℂ)) hα
  rw [mellin] at h1; simp only [smul_eq_mul, abs_of_pos hσ, Complex.real_smul] at h1 h2
  rw [h1, h2, mellin_foxHReal hstrip hc hs₀ hs₁, Complex.ofReal_inv,
    show -w / (σ : ℂ) = -(w / (σ : ℂ)) from neg_div (σ : ℂ) w]
  ring

private lemma norm_cpow_ofReal_mul_rpow_neg {α x σ c t : ℝ} (hα : 0 < α) (hx : 0 < x) :
    ‖((α * x ^ σ : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))‖ =
      α ^ (-c) * x ^ (σ * -c) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hα (Real.rpow_pos_of_pos hx _)),
    Real.mul_rpow hα.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]; simp

private lemma ofReal_mul_rpow_cpow_neg {α x σ : ℝ} (hα : 0 < α) (hx : 0 < x) (s : ℂ) :
    ((α * x ^ σ : ℝ) : ℂ) ^ (-s) = (α : ℂ) ^ (-s) * (x : ℂ) ^ (-((σ : ℂ) * s)) := by
  rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hα.le,
    Complex.ofReal_cpow hx.le σ, show -((σ : ℂ) * s) = (σ : ℂ) * (-s) by ring,
    Complex.cpow_mul_ofReal_nonneg hx.le, Complex.ofReal_cpow hx.le σ]

private lemma prod_fin_cons_lt {p : ℕ} (n : ℕ) (a₀ : ℂ) (a : Fin p → ℂ)
    (σ₀ : ℝ) (A : Fin p → ℝ) (s : ℂ) :
    (∏ j : Fin (p + 1) with j.val < n + 1,
      Complex.Gamma (1 - (Fin.cons a₀ a : Fin (p + 1) → ℂ) j -
        ((Fin.cons σ₀ A : Fin (p + 1) → ℝ) j : ℂ) * s)) =
      Complex.Gamma (1 - a₀ - (σ₀ : ℂ) * s) *
        ∏ j : Fin p with j.val < n, Complex.Gamma (1 - a j - (A j : ℂ) * s) := by
  simp only [Finset.prod_filter, Fin.prod_univ_succ]; simp

private lemma prod_fin_cons_ge {p : ℕ} (n : ℕ) (a₀ : ℂ) (a : Fin p → ℂ)
    (σ₀ : ℝ) (A : Fin p → ℝ) (s : ℂ) :
    (∏ j : Fin (p + 1) with n + 1 ≤ j.val,
      Complex.Gamma ((Fin.cons a₀ a : Fin (p + 1) → ℂ) j +
        ((Fin.cons σ₀ A : Fin (p + 1) → ℝ) j : ℂ) * s)) =
      ∏ j : Fin p with n ≤ j.val, Complex.Gamma (a j + (A j : ℂ) * s) := by
  simp only [Finset.prod_filter, Fin.prod_univ_succ]; simp

private lemma integrable_mul_foxHKernel_cpow_prod {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ) (A : Fin p → ℝ) (b : Fin q → ℂ) (B : Fin q → ℝ)
    (c α σ : ℝ) (hα : 0 < α)
    (hvi : Complex.VerticalIntegrable (foxHKernel m n a A b B) c)
    (S : Set ℝ) (hS : S ⊆ Ioi 0) (hS_meas : MeasurableSet S)
    (g : ℝ → ℂ) (B_x : ℝ → ℝ) (hg_meas : AEStronglyMeasurable g (volume.restrict S))
    (hg_bound : ∀ x ∈ S, ‖g x‖ ≤ B_x x)
    (hB_int : IntegrableOn (fun x : ℝ ↦ B_x x * x ^ (σ * -c)) S) :
    Integrable
      (fun pt : ℝ × ℝ ↦ g pt.1 * (foxHKernel m n a A b B ((c : ℂ) + (pt.2 : ℂ) * Complex.I) *
        ((α * pt.1 ^ σ : ℝ) : ℂ) ^ (-((c : ℂ) + (pt.2 : ℂ) * Complex.I))))
      ((volume.restrict S).prod volume) := by
  have hcpow_meas : AEStronglyMeasurable
      (fun pt : ℝ × ℝ ↦ ((α * pt.1 ^ σ : ℝ) : ℂ) ^ (-((c : ℂ) + (pt.2 : ℂ) * Complex.I)))
      ((volume.restrict S).prod volume) := by
    have hprod : (volume.restrict S).prod volume =
        (volume.restrict S).prod (volume.restrict (univ : Set ℝ)) := by rw [Measure.restrict_univ]
    rw [hprod, Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable (fun pt hp ↦ ?_) (hS_meas.prod MeasurableSet.univ)
    have hx : 0 < pt.1 := hS hp.1
    have hbase : ContinuousAt (fun q : ℝ × ℝ ↦ ((α * q.1 ^ σ : ℝ) : ℂ)) pt :=
      Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul (continuous_fst.continuousAt.rpow_const (Or.inl hx.ne')))
    exact (hbase.cpow (by fun_prop)
      (Complex.ofReal_mem_slitPlane.mpr (mul_pos hα (Real.rpow_pos_of_pos hx _)))
      ).continuousWithinAt
  have hΦ_meas : AEStronglyMeasurable
      (fun pt : ℝ × ℝ ↦ g pt.1 * (foxHKernel m n a A b B ((c : ℂ) + (pt.2 : ℂ) * Complex.I) *
        ((α * pt.1 ^ σ : ℝ) : ℂ) ^ (-((c : ℂ) + (pt.2 : ℂ) * Complex.I))))
      ((volume.restrict S).prod volume) :=
    hg_meas.comp_fst.mul (hvi.aestronglyMeasurable.comp_snd.mul hcpow_meas)
  rw [integrable_prod_iff hΦ_meas]; constructor
  · filter_upwards [ae_restrict_mem hS_meas] with x hx
    have hcpow_t : AEStronglyMeasurable
        (fun t : ℝ ↦ ((α * x ^ σ : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) volume :=
      (continuous_const.cpow (by fun_prop) (fun _ ↦
        Complex.ofReal_mem_slitPlane.mpr (mul_pos hα (Real.rpow_pos_of_pos (hS hx) _)))
      ).aestronglyMeasurable
    refine (hvi.norm.const_mul (‖g x‖ * (α ^ (-c) * x ^ (σ * -c)))).mono'
      (aestronglyMeasurable_const.mul (hvi.aestronglyMeasurable.mul hcpow_t)) ?_
    filter_upwards with t
    rw [norm_mul, norm_mul, norm_cpow_ofReal_mul_rpow_neg hα (hS hx)]; ring_nf; rfl
  · refine (hB_int.const_mul (α ^ (-c) * ∫ t : ℝ,
        ‖foxHKernel m n a A b B ((c : ℂ) + (t : ℂ) * Complex.I)‖)).mono'
      (AEStronglyMeasurable.integral_prod_right' hΦ_meas.norm) ?_
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    have hx0 : 0 < x := hS hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hcongr : ∀ t : ℝ, ‖g x * (foxHKernel m n a A b B ((c : ℂ) + (t : ℂ) * Complex.I) *
        ((α * x ^ σ : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)))‖ =
        (‖g x‖ * (α ^ (-c) * x ^ (σ * -c))) *
          ‖foxHKernel m n a A b B ((c : ℂ) + (t : ℂ) * Complex.I)‖ := fun t ↦ by
      rw [norm_mul, norm_mul, norm_cpow_ofReal_mul_rpow_neg hα hx0]; ring
    rw [integral_congr_ae (.of_forall hcongr), integral_const_mul]
    have hle : ‖g x‖ * (α ^ (-c) * x ^ (σ * -c)) ≤ B_x x * (α ^ (-c) * x ^ (σ * -c)) := by
      gcongr; exact hg_bound x hx
    calc (‖g x‖ * (α ^ (-c) * x ^ (σ * -c))) *
          ∫ t : ℝ, ‖foxHKernel m n a A b B ((c : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (B_x x * (α ^ (-c) * x ^ (σ * -c))) *
            ∫ t : ℝ, ‖foxHKernel m n a A b B ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by gcongr
      _ = _ := by ring

/-- **Incomplete Mellin integral of `Hypergeometric.foxHReal` on `(0, γ]`**: for `0 < γ`, `0 < α`,
`0 < σ`, and `0 < w.re - σ * c` along a valid contour line `IsFoxHStrip m n a A b B c`,
`∫ x in Set.Ioc 0 γ, (x : ℂ) ^ (w - 1) * foxHReal m n a A b B c (α * x ^ σ)` equals
`(γ : ℂ) ^ w * (σ : ℂ)⁻¹` times the augmented `(p + 1, q + 1)` Fox $H$-function of order
`(m, n + 1)`. -/
theorem integral_Ioc_rpow_mul_foxHReal {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ} {c γ α σ : ℝ} {w : ℂ}
    (hstrip : IsFoxHStrip m n a A b B c)
    (hγ : 0 < γ) (hα : 0 < α) (hσ : 0 < σ) (hw : 0 < w.re - σ * c) :
    (∫ x in Ioc (0 : ℝ) γ, (x : ℂ) ^ (w - 1) * foxHReal m n a A b B c (α * x ^ σ)) =
      (γ : ℂ) ^ w * (σ : ℂ)⁻¹ *
        foxHReal m (n + 1) (Fin.cons (1 - w / (σ : ℂ)) a) (Fin.cons 1 A)
          (Fin.snoc b (-w / (σ : ℂ))) (Fin.snoc B 1) c (α * γ ^ σ) := by
  obtain ⟨hm, _, _, _, _, _, hvi⟩ := hstrip
  have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  let Φ : ℝ × ℝ → ℂ := fun pt ↦
    (pt.1 : ℂ) ^ (w - 1) * (foxHKernel m n a A b B ((c : ℂ) + (pt.2 : ℂ) * Complex.I) *
      ((α * pt.1 ^ σ : ℝ) : ℂ) ^ (-((c : ℂ) + (pt.2 : ℂ) * Complex.I)))
  have hx_int : IntegrableOn (fun x : ℝ ↦ x ^ (w.re - 1) * x ^ (σ * -c)) (Ioc 0 γ) := by
    have h0 : IntegrableOn (fun x : ℝ ↦ x ^ (w.re - σ * c - 1)) (Ioc 0 γ) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.le]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine IntegrableOn.congr_fun h0 (fun x hx ↦ ?_) measurableSet_Ioc
    rw [← Real.rpow_add hx.1]; congr 1; ring
  have hΦ_prod : Integrable Φ ((volume.restrict (Ioc 0 γ)).prod volume) :=
    integrable_mul_foxHKernel_cpow_prod m n a A b B c α σ hα hvi (Ioc 0 γ) Ioc_subset_Ioi_self
      measurableSet_Ioc (fun x : ℝ ↦ (x : ℂ) ^ (w - 1)) (fun x : ℝ ↦ x ^ (w.re - 1))
      (ContinuousOn.aestronglyMeasurable
        (fun x hx ↦ (Complex.continuousAt_ofReal_cpow_const _ _
          (Or.inr hx.1.ne')).continuousWithinAt) measurableSet_Ioc)
      (fun x hx ↦ by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re]) hx_int
  have hrewrite_lhs : (∫ x in Ioc (0 : ℝ) γ,
      (x : ℂ) ^ (w - 1) * foxHReal m n a A b B c (α * x ^ σ)) =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ x in Ioc (0 : ℝ) γ, ∫ t : ℝ, Φ (x, t) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [foxHReal_def, foxH_def, ← mul_assoc, mul_comm ((x : ℂ) ^ (w - 1)), mul_assoc,
      ← integral_const_mul]
  rw [hrewrite_lhs, integral_integral_swap hΦ_prod]
  have hinner_t : ∀ t : ℝ, (∫ x in Ioc (0 : ℝ) γ, Φ (x, t)) = (γ : ℂ) ^ w * (σ : ℂ)⁻¹ *
      (foxHKernel m (n + 1) (Fin.cons (1 - w / (σ : ℂ)) a) (Fin.cons 1 A)
        (Fin.snoc b (-w / (σ : ℂ))) (Fin.snoc B 1) ((c : ℂ) + (t : ℂ) * Complex.I) *
        ((α * γ ^ σ : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) := by
    intro t; let s_t : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have hcongr_x : EqOn (fun x : ℝ ↦ Φ (x, t))
        (fun x : ℝ ↦ (foxHKernel m n a A b B s_t * (α : ℂ) ^ (-s_t)) *
          (x : ℂ) ^ ((w - (σ : ℂ) * s_t) - 1)) (Ioc 0 γ) := by
      intro x hx; have hx0 : 0 < x := hx.1; dsimp only [Φ, s_t]
      rw [ofReal_mul_rpow_cpow_neg hα hx0]
      have hpow_x : (x : ℂ) ^ (w - 1) * (x : ℂ) ^ (-((σ : ℂ) * s_t)) =
          (x : ℂ) ^ ((w - (σ : ℂ) * s_t) - 1) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne')]; congr 2; ring
      rw [← hpow_x]; dsimp [s_t]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr_x, integral_const_mul]
    let u : ℂ := w - (σ : ℂ) * s_t
    have hu_re : 0 < u.re := by dsimp [u, s_t]; simp; linarith
    have hu_ne : u ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hu_re; linarith
    have hint_cpow : (∫ x in Ioc (0 : ℝ) γ, (x : ℂ) ^ (u - 1)) = (γ : ℂ) ^ u / u := by
      rw [← intervalIntegral.integral_of_le hγ.le,
        integral_cpow (Or.inl (by rw [Complex.sub_re, Complex.one_re]; linarith)),
        sub_add_cancel, Complex.ofReal_zero, Complex.zero_cpow hu_ne, sub_zero]
    rw [hint_cpow]
    have hker_aug : foxHKernel m (n + 1) (Fin.cons (1 - w / (σ : ℂ)) a) (Fin.cons 1 A)
        (Fin.snoc b (-w / (σ : ℂ))) (Fin.snoc B 1) s_t =
        foxHKernel m n a A b B s_t * (w / (σ : ℂ) - s_t)⁻¹ := by
      dsimp only [foxHKernel]
      have hnum_b : (∏ j : Fin (q + 1) with j.val < m,
          Complex.Gamma ((Fin.snoc b (-w / (σ : ℂ)) : Fin (q + 1) → ℂ) j +
            ((Fin.snoc B 1 : Fin (q + 1) → ℝ) j : ℂ) * s_t)) =
          ∏ j : Fin q with j.val < m, Complex.Gamma (b j + (B j : ℂ) * s_t) := by
        simp only [Finset.prod_filter, Fin.prod_univ_succAbove _ (Fin.last q)]
        simp [not_lt.mpr hm]
      have hden_b : (∏ j : Fin (q + 1) with m ≤ j.val,
          Complex.Gamma (1 - (Fin.snoc b (-w / (σ : ℂ)) : Fin (q + 1) → ℂ) j -
            ((Fin.snoc B 1 : Fin (q + 1) → ℝ) j : ℂ) * s_t)) =
          Complex.Gamma (1 + w / (σ : ℂ) - s_t) *
            ∏ j : Fin q with m ≤ j.val, Complex.Gamma (1 - b j - (B j : ℂ) * s_t) := by
        simp only [Finset.prod_filter, Fin.prod_univ_succAbove _ (Fin.last q),
          Fin.val_last, hm, ↓reduceIte, Fin.snoc_last, Complex.ofReal_one, one_mul,
          Fin.succAbove_last, Fin.val_castSucc, Fin.snoc_castSucc]
        congr 2; ring
      have hwσ_ne : w / (σ : ℂ) - s_t ≠ 0 := by
        intro h0; apply hu_ne; dsimp [u]
        have := sub_eq_zero.mp h0; rw [div_eq_iff hσ0] at this
        exact sub_eq_zero.mpr (by linear_combination this)
      have hG_rec : Complex.Gamma (1 + w / (σ : ℂ) - s_t) =
          (w / (σ : ℂ) - s_t) * Complex.Gamma (w / (σ : ℂ) - s_t) := by
        rw [show 1 + w / (σ : ℂ) - s_t = (w / (σ : ℂ) - s_t) + 1 by ring,
          Complex.Gamma_add_one _ hwσ_ne]
      have hG_ne : Complex.Gamma (w / (σ : ℂ) - s_t) ≠ 0 := by
        refine Complex.Gamma_ne_zero fun k hk ↦ ?_
        have hre := congrArg Complex.re hk
        have hmul : ((σ : ℂ) * (w / (σ : ℂ) - s_t)).re = (w - (σ : ℂ) * s_t).re := by
          congr 1; field_simp [hσ0]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.sub_re] at hmul
        simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re] at hre
        have hu_pos : 0 < (w - (σ : ℂ) * s_t).re := hu_re
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hG_arg : 1 - (1 - w / (σ : ℂ)) - s_t = w / (σ : ℂ) - s_t := by ring
      rw [hnum_b, prod_fin_cons_lt, hden_b, prod_fin_cons_ge, Complex.ofReal_one, one_mul,
        hG_arg, hG_rec]
      generalize (∏ j : Fin q with j.val < m, Complex.Gamma (b j + (B j : ℂ) * s_t)) = P₁
      generalize (∏ j : Fin p with j.val < n, Complex.Gamma (1 - a j - (A j : ℂ) * s_t)) = P₂
      generalize (∏ j : Fin q with m ≤ j.val, Complex.Gamma (1 - b j - (B j : ℂ) * s_t)) = Q₁
      generalize (∏ j : Fin p with n ≤ j.val, Complex.Gamma (a j + (A j : ℂ) * s_t)) = Q₂
      generalize Complex.Gamma (w / (σ : ℂ) - s_t) = G₀ at hG_ne ⊢
      field_simp [hwσ_ne, hG_ne]
    rw [hker_aug, ofReal_mul_rpow_cpow_neg hα hγ]
    have hγ_split : (γ : ℂ) ^ u = (γ : ℂ) ^ w * (γ : ℂ) ^ (-((σ : ℂ) * s_t)) := by
      dsimp [u]; rw [sub_eq_add_neg, Complex.cpow_add _ _ hγ0]
    have hu_eq : u = (σ : ℂ) * (w / (σ : ℂ) - s_t) := by dsimp [u]; field_simp [hσ0]
    rw [hγ_split, hu_eq]; dsimp only [s_t]; field_simp [hσ0]
  rw [integral_congr_ae (.of_forall hinner_t), integral_const_mul, foxHReal_def, foxH_def]; ring

private lemma integral_Ioi_cpow_mul_cexp_neg_mul {s u : ℂ} (hs : 0 < s.re) (hu : 0 < u.re) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (u - 1) * Complex.exp (-s * (x : ℂ))) =
      s ^ (-u) * Complex.Gamma u := by
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  let F : ℂ → ℂ := fun z ↦ ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (u - 1) * Complex.exp (-z * (x : ℂ))
  let G : ℂ → ℂ := fun z ↦ z ^ (-u) * Complex.Gamma u
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
    intro z₀ hz₀; let r : ℝ := z₀.re / 2; have hr : 0 < r := half_pos hz₀
    have hgamma_r : ∀ α : ℝ, 0 < α →
        IntegrableOn (fun x : ℝ ↦ x ^ (α - 1) * Real.exp (-r * x)) (Ioi 0) := by
      intro α hα
      have h0 : IntegrableOn
          (fun x : ℝ ↦ r ^ (-(α - 1)) * (Real.exp (-(r * x)) * (r * x) ^ (α - 1))) (Ioi 0) :=
        ((integrableOn_Ioi_comp_mul_left_iff
          (fun x : ℝ ↦ Real.exp (-x) * x ^ (α - 1)) 0 hr).mpr
          (by simpa [mul_zero] using Real.GammaIntegral_convergent hα)).const_mul (r ^ (-(α - 1)))
      refine IntegrableOn.congr_fun h0 (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      rw [Real.mul_rpow hr.le hx.le, mul_left_comm (r ^ (-(α - 1))) (Real.exp (-(r * x))),
        ← mul_assoc (r ^ (-(α - 1))), ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero,
        one_mul, mul_comm, neg_mul]
    have hbound_int : IntegrableOn (fun x : ℝ ↦ x ^ u.re * Real.exp (-r * x)) (Ioi 0) := by
      simpa using hgamma_r (u.re + 1) (by linarith)
    have hmeas_exp : ∀ z : ℂ, AEStronglyMeasurable
        (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) * Complex.exp (-z * (x : ℂ))) (volume.restrict (Ioi 0)) :=
      fun z ↦ ContinuousOn.aestronglyMeasurable (fun x (hx : 0 < x) ↦
        ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx.ne')).mul
          (by fun_prop)).continuousWithinAt) measurableSet_Ioi
    have hF_int : Integrable (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) * Complex.exp (-z₀ * (x : ℂ)))
        (volume.restrict (Ioi 0)) := by
      refine (hgamma_r u.re hu).mono' (hmeas_exp z₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hexp_le : Real.exp (-z₀.re * x) ≤ Real.exp (-r * x) :=
        Real.exp_le_exp.mpr (by nlinarith [show z₀.re = 2 * r by dsimp [r]; ring])
      exact mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hx.le (u.re - 1))
    have hmeas_F' : AEStronglyMeasurable
        (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) * (-(x : ℂ) * Complex.exp (-z₀ * (x : ℂ))))
        (volume.restrict (Ioi 0)) :=
      ContinuousOn.aestronglyMeasurable (fun x (hx : 0 < x) ↦
        ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx.ne')).mul
          (by fun_prop)).continuousWithinAt) measurableSet_Ioi
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
      (F := fun z (x : ℝ) ↦ (x : ℂ) ^ (u - 1) * Complex.exp (-z * (x : ℂ)))
      (F' := fun z (x : ℝ) ↦ (x : ℂ) ^ (u - 1) * (-(x : ℂ) * Complex.exp (-z * (x : ℂ))))
      (Filter.Eventually.of_forall hmeas_exp) hF_int hmeas_F'
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) z hz
        have hdist : |z.re - z₀.re| < r := (Complex.abs_re_le_norm (z - z₀)).trans_lt
          (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
        have hz_re : r < z.re := by have := (abs_lt.mp hdist).1; dsimp [r] at *; linarith
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx,
          Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_exp]
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.neg_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        rw [← mul_assoc, ← Real.rpow_add_one hx.ne', sub_add_cancel]
        have hexp_le : Real.exp (-z.re * x) ≤ Real.exp (-r * x) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hx.le _))
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ z _
        simpa [mul_comm] using (((hasDerivAt_neg z).mul_const (x : ℂ)).cexp).const_mul
          ((x : ℂ) ^ (u - 1)))
    exact hderiv.2.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} := fun z hz ↦
    ((differentiableAt_id.cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).mul_const _).differentiableWithinAt
  have h_eq_real : ∀ r : ℝ, 0 < r → F (r : ℂ) = G (r : ℂ) := by
    intro r hr; dsimp only [F, G]
    have hcongr : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) * Complex.exp (-(r : ℂ) * (x : ℂ)))
        (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) • ((Real.exp (-(r * x)) : ℝ) : ℂ)) (Ioi 0) := by
      intro x _; dsimp only
      rw [smul_eq_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]; ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    change mellin (fun x : ℝ ↦ (Real.exp (-(r * x)) : ℂ)) u = _
    rw [mellin_comp_mul_left (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) u hr, smul_eq_mul]
    congr 1; rw [Complex.Gamma_eq_integral hu, Complex.GammaIntegral, mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    rw [frequently_nhdsWithin_iff]
    refine (Metric.nhds_basis_ball).frequently_iff.mpr fun ε hε ↦ ?_
    let δ : ℝ := min (ε / 2) (1 / 2); have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨((1 + δ : ℝ) : ℂ), ?_, h_eq_real (1 + δ) (by linarith), ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show ((1 + δ : ℝ) : ℂ) - 1 = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · intro h1; have := congrArg Complex.re h1; simp at this; linarith
  exact (hF_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hG_diff.analyticOnNhd hU_open) (convex_halfSpace_re_gt 0).isPreconnected (by simp) hfreq hs

/-- **Laplace-type integral of `Hypergeometric.foxHReal` on `(0, ∞)`**: for `0 < s.re`, `0 < α`,
`0 < σ` with `σ * |s.arg| < π`, and `0 < w.re - σ * c` along a valid contour line
`IsFoxHStrip m n a A b B c`,
`∫ x in Set.Ioi 0, (x : ℂ) ^ (w - 1) * Complex.exp (-s * x) * foxHReal m n a A b B c (α * x ^ σ)`
equals `s ^ (-w)` times the augmented `(p + 1, q)` Fox $H$-function of order `(m, n + 1)` at
`(α : ℂ) * s ^ (-(σ : ℂ))`. -/
theorem integral_Ioi_exp_neg_mul_foxHReal {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ} {c α σ : ℝ} {s w : ℂ}
    (hstrip : IsFoxHStrip m n a A b B c) (hs : 0 < s.re) (hα : 0 < α) (hσ : 0 < σ)
    (hσ_arg : σ * |s.arg| < π) (hw : 0 < w.re - σ * c) :
    (∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (w - 1) * Complex.exp (-s * (x : ℂ)) * foxHReal m n a A b B c (α * x ^ σ)) =
      s ^ (-w) *
        foxH m (n + 1) (Fin.cons (1 - w) a) (Fin.cons σ A) b B c ((α : ℂ) * s ^ (-(σ : ℂ))) := by
  obtain ⟨_, _, _, _, _, _, hvi⟩ := hstrip
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  let Φ : ℝ × ℝ → ℂ := fun pt ↦
    (pt.1 : ℂ) ^ (w - 1) * Complex.exp (-s * (pt.1 : ℂ)) *
      (foxHKernel m n a A b B ((c : ℂ) + (pt.2 : ℂ) * Complex.I) *
        ((α * pt.1 ^ σ : ℝ) : ℂ) ^ (-((c : ℂ) + (pt.2 : ℂ) * Complex.I)))
  have hx_int : IntegrableOn
      (fun x : ℝ ↦ (x ^ (w.re - 1) * Real.exp (-s.re * x)) * x ^ (σ * -c)) (Ioi 0) := by
    have h0 : IntegrableOn (fun x : ℝ ↦ s.re ^ (-(w.re - σ * c - 1)) *
        (Real.exp (-(s.re * x)) * (s.re * x) ^ (w.re - σ * c - 1))) (Ioi 0) :=
      ((integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ ↦ Real.exp (-x) * x ^ (w.re - σ * c - 1)) 0 hs).mpr
        (by simpa [mul_zero] using Real.GammaIntegral_convergent (s := w.re - σ * c) hw)
      ).const_mul (s.re ^ (-(w.re - σ * c - 1)))
    refine IntegrableOn.congr_fun h0 (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    rw [Real.mul_rpow hs.le hx.le,
      mul_left_comm (s.re ^ (-(w.re - σ * c - 1))) (Real.exp (-(s.re * x))),
      ← mul_assoc (s.re ^ (-(w.re - σ * c - 1))), ← Real.rpow_add hs, neg_add_cancel,
      Real.rpow_zero, one_mul, mul_comm (Real.exp _),
      mul_right_comm (x ^ (w.re - 1)) (Real.exp (-s.re * x)), ← Real.rpow_add hx, neg_mul]
    congr 2; ring
  have hΦ_prod : Integrable Φ ((volume.restrict (Ioi 0)).prod volume) :=
    integrable_mul_foxHKernel_cpow_prod m n a A b B c α σ hα hvi (Ioi 0) Subset.rfl
      measurableSet_Ioi
      (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) * Complex.exp (-s * (x : ℂ)))
      (fun x : ℝ ↦ x ^ (w.re - 1) * Real.exp (-s.re * x))
      (ContinuousOn.aestronglyMeasurable
        (fun x (hx : 0 < x) ↦ ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx.ne')).mul
          (by fun_prop)).continuousWithinAt) measurableSet_Ioi)
      (fun x (hx : 0 < x) ↦ by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp,
          Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.neg_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero])
      hx_int
  have hrewrite_lhs : (∫ x in Ioi (0 : ℝ),
      (x : ℂ) ^ (w - 1) * Complex.exp (-s * (x : ℂ)) * foxHReal m n a A b B c (α * x ^ σ)) =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ x in Ioi (0 : ℝ), ∫ t : ℝ, Φ (x, t) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [foxHReal_def, foxH_def, ← mul_assoc,
      mul_comm ((x : ℂ) ^ (w - 1) * Complex.exp (-s * (x : ℂ))), mul_assoc, ← integral_const_mul]
  rw [hrewrite_lhs, integral_integral_swap hΦ_prod]
  have hs_cpow_ne : s ^ (-(σ : ℂ)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hs0
  have hlog_pow : Complex.log ((α : ℂ) * s ^ (-(σ : ℂ))) =
      Complex.log (α : ℂ) + -(σ : ℂ) * Complex.log s := by
    have him : |(-(σ : ℂ) * Complex.log s).im| < π := by
      simpa [Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, Complex.log_im, abs_mul, abs_of_pos hσ] using hσ_arg
    have hlog_s : Complex.log (s ^ (-(σ : ℂ))) = -(σ : ℂ) * Complex.log s := by
      rw [Complex.cpow_def_of_ne_zero hs0, mul_comm (Complex.log s)]
      exact Complex.log_exp (neg_lt_of_abs_lt him) (lt_of_abs_lt him).le
    rw [Complex.log_mul hα0 hs_cpow_ne (by
      rw [Complex.arg_ofReal_of_nonneg hα.le, zero_add, ← Complex.log_im, hlog_s]
      exact ⟨neg_lt_of_abs_lt him, (lt_of_abs_lt him).le⟩), hlog_s]
  have hinner_t : ∀ t : ℝ, (∫ x in Ioi (0 : ℝ), Φ (x, t)) = s ^ (-w) *
      (foxHKernel m (n + 1) (Fin.cons (1 - w) a) (Fin.cons σ A) b B
          ((c : ℂ) + (t : ℂ) * Complex.I) *
        ((α : ℂ) * s ^ (-(σ : ℂ))) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) := by
    intro t; let s_t : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have hcongr_x : EqOn (fun x : ℝ ↦ Φ (x, t))
        (fun x : ℝ ↦ (foxHKernel m n a A b B s_t * (α : ℂ) ^ (-s_t)) *
          ((x : ℂ) ^ ((w - (σ : ℂ) * s_t) - 1) * Complex.exp (-s * (x : ℂ)))) (Ioi 0) := by
      intro x (hx : 0 < x); dsimp only [Φ, s_t]; rw [ofReal_mul_rpow_cpow_neg hα hx]
      have hpow_x : (x : ℂ) ^ (w - 1) * (x : ℂ) ^ (-((σ : ℂ) * s_t)) =
          (x : ℂ) ^ ((w - (σ : ℂ) * s_t) - 1) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]; congr 2; ring
      rw [← hpow_x]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_x, integral_const_mul]
    let u : ℂ := w - (σ : ℂ) * s_t
    have hu_re : 0 < u.re := by dsimp [u, s_t]; simp; linarith
    rw [integral_Ioi_cpow_mul_cexp_neg_mul hs hu_re]
    have hker_aug : foxHKernel m (n + 1) (Fin.cons (1 - w) a) (Fin.cons σ A) b B s_t =
        foxHKernel m n a A b B s_t * Complex.Gamma u := by
      dsimp only [foxHKernel]; rw [prod_fin_cons_lt, prod_fin_cons_ge]
      have h1 : 1 - (1 - w) - (σ : ℂ) * s_t = u := by dsimp [u]; ring
      rw [h1]; ring
    have hpow_split : ((α : ℂ) * s ^ (-(σ : ℂ))) ^ (-s_t) =
        (α : ℂ) ^ (-s_t) * s ^ ((σ : ℂ) * s_t) := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hα0 hs_cpow_ne), hlog_pow,
        Complex.cpow_def_of_ne_zero hα0, Complex.cpow_def_of_ne_zero hs0, ← Complex.exp_add]
      congr 1; ring
    have hs_split : s ^ (-u) = s ^ (-w) * s ^ ((σ : ℂ) * s_t) := by
      dsimp [u]
      rw [show -(w - (σ : ℂ) * s_t) = -w + (σ : ℂ) * s_t by ring, Complex.cpow_add _ _ hs0]
    rw [hker_aug, hpow_split, hs_split]; ring
  rw [integral_congr_ae (.of_forall hinner_t), integral_const_mul, foxH_def]; ring

/-- Corollary of `Hypergeometric.integral_Ioi_exp_neg_mul_foxHReal` for `0 < σ ≤ 2`, where
`σ * |s.arg| < π` holds automatically across the entire right half-plane `0 < s.re`. -/
theorem integral_Ioi_exp_neg_mul_foxHReal_of_le_two {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ} {c α σ : ℝ} {s w : ℂ}
    (hstrip : IsFoxHStrip m n a A b B c) (hs : 0 < s.re) (hα : 0 < α) (hσ₀ : 0 < σ)
    (hσ₂ : σ ≤ 2) (hw : 0 < w.re - σ * c) :
    (∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (w - 1) * Complex.exp (-s * (x : ℂ)) * foxHReal m n a A b B c (α * x ^ σ)) =
      s ^ (-w) *
        foxH m (n + 1) (Fin.cons (1 - w) a) (Fin.cons σ A) b B c ((α : ℂ) * s ^ (-(σ : ℂ))) :=
  integral_Ioi_exp_neg_mul_foxHReal hstrip hs hα hσ₀
    (by have := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs); nlinarith [abs_nonneg s.arg]) hw

/-- Real-parameter Laplace integral of `Hypergeometric.foxHReal`: for `0 < s`, `0 < α`, `0 < σ`,
and `0 < w.re - σ * c`,
`∫ x in Set.Ioi 0, (x : ℂ) ^ (w - 1) * Complex.exp (-s * x) * foxHReal m n a A b B c (α * x ^ σ)`
equals `(s : ℂ) ^ (-w) * foxHReal m (n + 1) (Fin.cons (1 - w) a) (Fin.cons σ A) b B c`
evaluated at `α * s ^ (-σ)`. -/
theorem integral_Ioi_exp_neg_mul_foxHReal_ofReal {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ} {c s α σ : ℝ} {w : ℂ}
    (hstrip : IsFoxHStrip m n a A b B c) (hs : 0 < s) (hα : 0 < α) (hσ : 0 < σ)
    (hw : 0 < w.re - σ * c) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (w - 1) *
        Complex.exp (-(s : ℂ) * (x : ℂ)) * foxHReal m n a A b B c (α * x ^ σ)) =
      (s : ℂ) ^ (-w) *
        foxHReal m (n + 1) (Fin.cons (1 - w) a) (Fin.cons σ A) b B c (α * s ^ (-σ)) := by
  have hσ_arg : σ * |(s : ℂ).arg| < π := by
    rw [Complex.arg_ofReal_of_nonneg hs.le, abs_zero, mul_zero]; exact Real.pi_pos
  rw [integral_Ioi_exp_neg_mul_foxHReal hstrip hs hα hσ hσ_arg hw, foxHReal_def]
  congr 2; rw [Complex.ofReal_mul, Complex.ofReal_cpow hs.le, Complex.ofReal_neg]

end IntegralIdentities

/-! ### 7. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete evaluation witness: `foxHReal 1 0 ![] ![] ![0] ![1] 1 1 = Complex.exp (-1)`. -/
theorem foxH_zero_one_one_zero_one_witness :
    foxHReal 1 0 ![] ![] ![0] ![1] 1 1 = Complex.exp (-1) := by
  simpa using foxH_zero_one_one_zero_eq_exp_neg zero_lt_one zero_lt_one

/-- Concrete evaluation witness: `foxHReal 1 1 ![0] ![1] ![0] ![1] (1 / 2) 1 = (1 / 2 : ℂ)`. -/
theorem foxH_one_one_one_one_witness :
    foxHReal 1 1 ![0] ![1] ![0] ![1] (1 / 2) 1 = (1 / 2 : ℂ) := by
  have h := foxH_one_one_one_one_eq_one_add_rpow (ν := (1 : ℂ)) (c := 1 / 2) (x := 1)
    zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  simp only [sub_self, Complex.Gamma_one, inv_one, one_mul] at h
  rw [h, Complex.cpow_neg_one]; norm_num

/-- Sharpness witness for `Hypergeometric.IsFoxHStrip`: at `c = 0`, the pole condition
`0 < (b 0).re + B 0 * c` fails for `(m, n, p, q) = (1, 0, 0, 1)`, `b = ![0]`, `B = ![1]`, so
`¬ IsFoxHStrip 1 0 ![] ![] ![0] ![1] 0`. -/
theorem not_isFoxHStrip_nonpos_abscissa : ¬ IsFoxHStrip 1 0 ![] ![] ![0] ![1] 0 := by
  intro h; have h0 := h.2.2.2.2.1 0 Nat.zero_lt_one; simp at h0

end Witnesses

end Hypergeometric
