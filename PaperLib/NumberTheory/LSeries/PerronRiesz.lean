module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Perron–Riesz Inversion Formula and Contour Shift

This module establishes the scalar Perron–Riesz integral identity, the Perron–Riesz inversion
formula for absolutely convergent Dirichlet series, and horizontal contour-shift error bounds
for meromorphic continuations of Dirichlet series under standard Lean axioms.

For a positive integer order $r \ge 1$, the Riesz denominator is
$$P_r(s) = \prod_{j=0}^{r} (s + j),$$
and the scalar Perron–Riesz kernel along $\mathrm{Re}(s) = c > 0$ for $u > 0$ is
$$K_r(c, u) = \frac{1}{2\pi} \int_{-\infty}^{\infty}
  \frac{u^{c + it}}{P_r(c + it)} \, \mathrm{d}t.$$
Shifting the contour to $\mathrm{Re}(s) = -R$ ($R \to \infty$) for $u > 1$ picks up the simple
poles at $s = -j$ ($0 \le j \le r$) and yields $(1 - u^{-1})^r / r!$, whereas shifting to
$\mathrm{Re}(s) = R$ ($R \to \infty$) for $0 < u \le 1$ yields $0$. Term-by-term integration
gives the Riesz mean inversion identity for any $L$-series summable at $\mathrm{Re}(s) = c$, and
shifting to an abscissa $b < c$ across a finite polar set $S$ produces an $O(x^b)$ remainder.

## Main declarations

- `LSeries.rieszDenom`: the shifted polynomial denominator $\prod_{j=0}^r (s + j)$.
- `LSeries.rieszKernel`: the scalar Perron–Riesz vertical integral kernel.
- `LSeries.rieszKernel_eq`: exact evaluation of `LSeries.rieszKernel` for $r \ge 1$, $c > 0$,
  $u > 0$.
- `LSeries.perronRiesz_inversion`: the Perron–Riesz inversion formula for $L$-series.
- `LSeries.exists_perronRiesz_shift_bound` and
  `LSeries.exists_perronRiesz_shift_bound_of_meromorphic`: contour-shift $O(x^b)$ remainder
  estimates across a finite polar set $S$.
-/

public section

open Complex Filter Finset MeasureTheory Set Topology

namespace LSeries

/-! ### Riesz denominator and lower bounds -/

/-- The Riesz denominator $\prod_{j=0}^{r} (s + j)$ of order $r \in \mathbb{N}$ at
$s \in \mathbb{C}$. -/
@[expose]
def rieszDenom (r : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range (r + 1), (s + (j : ℂ))

/-- Defining equation of `LSeries.rieszDenom`. -/
@[simp]
theorem rieszDenom_def (r : ℕ) (s : ℂ) :
    rieszDenom r s = ∏ j ∈ Finset.range (r + 1), (s + (j : ℂ)) := rfl

/-- At order $0$, `LSeries.rieszDenom 0 s` reduces to $s$. -/
theorem rieszDenom_zero (s : ℂ) : rieszDenom 0 s = s := by
  simp [rieszDenom_def]

/-- Recurrence relation for `LSeries.rieszDenom` in the order $r$. -/
theorem rieszDenom_succ (r : ℕ) (s : ℂ) :
    rieszDenom (r + 1) s = rieszDenom r s * (s + ((r + 1 : ℕ) : ℂ)) := by
  simp only [rieszDenom_def, Finset.prod_range_succ]

/-- The zeros of `LSeries.rieszDenom r` are precisely the nonpositive integers $-j$ for
$0 \le j \le r$. -/
theorem rieszDenom_eq_zero_iff (r : ℕ) (s : ℂ) :
    rieszDenom r s = 0 ↔ ∃ j ≤ r, s = -(j : ℂ) := by
  rw [rieszDenom_def, Finset.prod_eq_zero_iff]
  refine exists_congr fun j ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff, add_eq_zero_iff_eq_neg]

private theorem rieszDenom_ne_zero_of_re_ne {r : ℕ} {s : ℂ} (hs : ∀ j ≤ r, s.re ≠ -(j : ℝ)) :
    rieszDenom r s ≠ 0 := by
  rw [ne_eq, rieszDenom_eq_zero_iff]
  rintro ⟨j, hj, rfl⟩
  exact hs j hj (by simp)

/-- `LSeries.rieszDenom r s` is nonzero in the open right half-plane $\mathrm{Re}(s) > 0$. -/
theorem rieszDenom_ne_zero_of_re_pos {r : ℕ} {s : ℂ} (hs : 0 < s.re) :
    rieszDenom r s ≠ 0 :=
  rieszDenom_ne_zero_of_re_ne fun j _ h ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]

/-- `LSeries.rieszDenom r s` is nonzero off the real axis. -/
theorem rieszDenom_ne_zero_of_im_ne_zero {r : ℕ} {s : ℂ} (hs : s.im ≠ 0) :
    rieszDenom r s ≠ 0 := by
  rw [ne_eq, rieszDenom_eq_zero_iff]
  rintro ⟨j, -, rfl⟩
  simp at hs

/-- Lower bound on $\lVert \mathrm{rieszDenom}\, r\, s \rVert$ in terms of
$\lvert \mathrm{Im}(s) \rvert^{r+1}$. -/
theorem norm_rieszDenom_ge_pow_abs_im (r : ℕ) (s : ℂ) :
    |s.im| ^ (r + 1) ≤ ‖rieszDenom r s‖ := by
  have hnn : (∏ _j ∈ Finset.range (r + 1), ‖s.im‖₊) ≤
      ∏ j ∈ Finset.range (r + 1), ‖s + (j : ℂ)‖₊ :=
    Finset.prod_le_prod fun j _ ↦ by
      have him : (s + (j : ℂ)).im = s.im := by simp
      simpa [← NNReal.coe_le_coe, him] using Complex.abs_im_le_norm (s + (j : ℂ))
  have hcoe := NNReal.coe_le_coe.mpr hnn
  push_cast at hcoe
  simpa [rieszDenom_def, norm_prod] using hcoe

private theorem norm_rieszDenom_ge_of_forall_abs_add_le {r : ℕ} {σ a : ℝ} (ha : 0 ≤ a)
    (hσ : ∀ j ≤ r, a ≤ |σ + (j : ℝ)|) (t : ℝ) :
    (a ^ 2 + t ^ 2) ^ (((r + 1 : ℕ) : ℝ) / 2) ≤
      ‖rieszDenom r ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hbase_nonneg : 0 ≤ a ^ 2 + t ^ 2 := by positivity
  let c₀ : NNReal := ⟨Real.sqrt (a ^ 2 + t ^ 2), Real.sqrt_nonneg _⟩
  have hnn : (∏ _j ∈ Finset.range (r + 1), c₀) ≤
      ∏ j ∈ Finset.range (r + 1), ‖(σ : ℂ) + (t : ℂ) * Complex.I + (j : ℂ)‖₊ :=
    Finset.prod_le_prod fun j hj ↦ by
      rw [← NNReal.coe_le_coe]
      have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hre_eq : ((σ : ℂ) + (t : ℂ) * Complex.I + (j : ℂ)) =
          (((σ + (j : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by push_cast; ring
      change Real.sqrt (a ^ 2 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I + (j : ℂ)‖
      rw [hre_eq, Complex.norm_add_mul_I]
      refine Real.sqrt_le_sqrt ?_
      have habs : a ^ 2 ≤ (σ + (j : ℝ)) ^ 2 := by nlinarith [hσ j hj_le, sq_abs (σ + (j : ℝ))]
      linarith
  have hcoe := NNReal.coe_le_coe.mpr hnn
  push_cast at hcoe
  have hpow : (a ^ 2 + t ^ 2) ^ (((r + 1 : ℕ) : ℝ) / 2) =
      ∏ _j ∈ Finset.range (r + 1), (c₀ : ℝ) := by
    change _ = ∏ _j ∈ Finset.range (r + 1), Real.sqrt (a ^ 2 + t ^ 2)
    rw [Finset.prod_const, Finset.card_range, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast ((a ^ 2 + t ^ 2) ^ ((1 : ℝ) / 2)) (r + 1),
      ← Real.rpow_mul hbase_nonneg]
    ring_nf
  rw [rieszDenom_def, norm_prod, hpow]
  exact hcoe

/-- Lower bound for `LSeries.rieszDenom` along vertical lines $\mathrm{Re}(s) = R \ge 0$. -/
theorem norm_rieszDenom_ge_of_re_nonneg {r : ℕ} {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    (R ^ 2 + t ^ 2) ^ (((r + 1 : ℕ) : ℝ) / 2) ≤
      ‖rieszDenom r ((R : ℂ) + (t : ℂ) * Complex.I)‖ :=
  norm_rieszDenom_ge_of_forall_abs_add_le hR (fun j _ ↦ by
    rw [abs_of_nonneg (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]) t

/-- Lower bound for `LSeries.rieszDenom` along negative vertical lines $\mathrm{Re}(s) = -R$
with $R \ge r$. -/
theorem norm_rieszDenom_neg_ge_sub {r : ℕ} {R : ℝ} (hR : (r : ℝ) ≤ R) (t : ℝ) :
    ((R - (r : ℝ)) ^ 2 + t ^ 2) ^ (((r + 1 : ℕ) : ℝ) / 2) ≤
      ‖rieszDenom r ((-R : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hcast : ((-R : ℂ) + (t : ℂ) * Complex.I) = (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    push_cast; rfl
  rw [hcast]
  refine norm_rieszDenom_ge_of_forall_abs_add_le (sub_nonneg.mpr hR) (fun j hj ↦ ?_) t
  have hj_real : (j : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hj
  rw [abs_of_nonpos (by linarith)]; linarith

/-- Lower bound for `LSeries.rieszDenom` along negative vertical lines $\mathrm{Re}(s) = -R$
with $R \ge 2r$. -/
theorem norm_rieszDenom_neg_ge_half {r : ℕ} {R : ℝ} (hR : 2 * (r : ℝ) ≤ R) (t : ℝ) :
    ((R / 2) ^ 2 + t ^ 2) ^ (((r + 1 : ℕ) : ℝ) / 2) ≤
      ‖rieszDenom r ((-R : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hcast : ((-R : ℂ) + (t : ℂ) * Complex.I) = (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    push_cast; rfl
  rw [hcast]
  refine norm_rieszDenom_ge_of_forall_abs_add_le (by linarith) (fun j hj ↦ ?_) t
  have hj_real : (j : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hj
  rw [abs_of_nonpos (by linarith)]; linarith

private theorem differentiable_rieszDenom (r : ℕ) : Differentiable ℂ (rieszDenom r) := by
  have hfun : rieszDenom r = fun s ↦ ∏ j ∈ Finset.range (r + 1), (s + (j : ℂ)) := by
    ext s; exact rieszDenom_def r s
  rw [hfun]; fun_prop

private theorem analyticAt_rieszDenom (r : ℕ) (s : ℂ) : AnalyticAt ℂ (rieszDenom r) s :=
  (differentiable_rieszDenom r).analyticAt s

/-! ### Scalar Perron–Riesz kernel and vertical line integrability -/

/-- The scalar Perron–Riesz kernel of order $r \in \mathbb{N}$ along $\mathrm{Re}(s) = c$ at
ratio $u > 0$:
$$K_r(c, u) = \frac{1}{2\pi} \int_{-\infty}^{\infty}
  \frac{u^{c + it}}{\mathrm{rieszDenom}\, r\, (c + it)} \, \mathrm{d}t.$$ -/
noncomputable def rieszKernel (r : ℕ) (c u : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t : ℝ, (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
      rieszDenom r ((c : ℂ) + (t : ℂ) * Complex.I)

/-- Defining equation of `LSeries.rieszKernel`. -/
theorem rieszKernel_def (r : ℕ) (c u : ℝ) :
    rieszKernel r c u =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
          rieszDenom r ((c : ℂ) + (t : ℂ) * Complex.I) := by
  rfl

private theorem integrable_one_add_sq_rpow {p : ℝ} (hp : 1 < p) :
    Integrable (fun y : ℝ ↦ (1 + y ^ 2) ^ (-(p / 2))) volume :=
  (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (by simpa using hp)).congr
    (.of_forall fun y ↦ by simp [neg_div])

private theorem sq_add_sq_rpow_eq {a p : ℝ} (ha : 0 < a) (t : ℝ) :
    (a ^ 2 + t ^ 2) ^ (-(p / 2)) = a ^ (-p) * (1 + (t / a) ^ 2) ^ (-(p / 2)) := by
  have hbase : a ^ 2 + t ^ 2 = a ^ 2 * (1 + (t / a) ^ 2) := by field_simp
  have hap : (a ^ 2) ^ (-(p / 2)) = a ^ (-p) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]; ring_nf
  rw [hbase, Real.mul_rpow (by positivity) (by positivity), hap]

private theorem integrable_sq_add_sq_rpow {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    Integrable (fun t : ℝ ↦ (a ^ 2 + t ^ 2) ^ (-(p / 2))) volume :=
  ((integrable_one_add_sq_rpow hp).comp_div ha.ne').const_mul (a ^ (-p)) |>.congr
    (.of_forall fun t ↦ (sq_add_sq_rpow_eq ha t).symm)

private theorem integral_sq_add_sq_rpow {a p : ℝ} (ha : 0 < a) :
    (∫ t : ℝ, (a ^ 2 + t ^ 2) ^ (-(p / 2))) =
      (∫ y : ℝ, (1 + y ^ 2) ^ (-(p / 2))) * a ^ (1 - p) := by
  simp_rw [sq_add_sq_rpow_eq ha]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_div (fun y : ℝ ↦ (1 + y ^ 2) ^ (-(p / 2))) a,
    smul_eq_mul, abs_of_pos ha]
  have hap1 : a ^ (-p) * a = a ^ (1 - p) := by
    nth_rw 2 [← Real.rpow_one a]
    rw [← Real.rpow_add ha, sub_eq_neg_add]
  calc a ^ (-p) * (a * ∫ y : ℝ, (1 + y ^ 2) ^ (-(p / 2)))
      = (∫ y : ℝ, (1 + y ^ 2) ^ (-(p / 2))) * (a ^ (-p) * a) := by ring
    _ = (∫ y : ℝ, (1 + y ^ 2) ^ (-(p / 2))) * a ^ (1 - p) := by rw [hap1]

private theorem norm_cpow_div_rieszDenom_le {r : ℕ} {σ a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hσ : ∀ j ≤ r, a ≤ |σ + (j : ℝ)|) (t : ℝ) :
    ‖(u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
        rieszDenom r ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      u ^ σ * (a ^ 2 + t ^ 2) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) := by
  have hden := norm_rieszDenom_ge_of_forall_abs_add_le ha.le hσ t
  have hnum : ‖(u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ = u ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]; simp
  have hbase_pos : 0 < a ^ 2 + t ^ 2 := by positivity
  have hpow_pos : 0 < (a ^ 2 + t ^ 2) ^ (((r + 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos hbase_pos _
  rw [norm_div, hnum, Real.rpow_neg hbase_pos.le, ← div_eq_mul_inv]
  gcongr

private theorem continuous_cpow_div_rieszDenom {r : ℕ} {σ u : ℝ} (hu : 0 < u)
    (hσ : ∀ j ≤ r, σ ≠ -(j : ℝ)) :
    Continuous fun t : ℝ ↦ (u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
      rieszDenom r ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  have hline : Continuous fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I := by fun_prop
  have hnum : Continuous fun s : ℂ ↦ (u : ℂ) ^ s :=
    continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_const_cpow (mod_cast hu.ne')
  exact (hnum.comp hline).div ((differentiable_rieszDenom r).continuous.comp hline) fun t ↦
    rieszDenom_ne_zero_of_re_ne (fun j hj ↦ by simpa using hσ j hj)

/-- Vertical-line integrability of $t \mapsto u^{\sigma + it} / \mathrm{rieszDenom}\, r\,
(\sigma + it)$ for $r \ge 1$, $u > 0$, and $\sigma \notin \{0, -1, \dots, -r\}$. -/
theorem integrable_cpow_div_rieszDenom {r : ℕ} (hr : 1 ≤ r) {σ u : ℝ} (hu : 0 < u)
    (hσ : ∀ j ≤ r, σ ≠ -(j : ℝ)) :
    Integrable
      (fun t : ℝ ↦ (u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
        rieszDenom r ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hne : (Finset.range (r + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
  let a : ℝ := (Finset.range (r + 1)).inf' hne fun j ↦ |σ + (j : ℝ)|
  have ha_pos : 0 < a := (Finset.lt_inf'_iff _).mpr fun j hj ↦ abs_pos.mpr fun h ↦
    hσ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (eq_neg_of_add_eq_zero_left h)
  have ha_le : ∀ j ≤ r, a ≤ |σ + (j : ℝ)| := fun j hj ↦
    Finset.inf'_le (fun k : ℕ ↦ |σ + (k : ℝ)|) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
  have hp : (1 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < r + 1)
  have hdom : Integrable (fun t : ℝ ↦ u ^ σ * (a ^ 2 + t ^ 2) ^ (-(((r + 1 : ℕ) : ℝ) / 2))) :=
    (integrable_sq_add_sq_rpow ha_pos hp).const_mul (u ^ σ)
  refine hdom.mono' (continuous_cpow_div_rieszDenom hu hσ).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ u ^ σ * (a ^ 2 + t ^ 2) ^ (-(((r + 1 : ℕ) : ℝ) / 2)))] using
    norm_cpow_div_rieszDenom_le ha_pos hu ha_le t

private theorem norm_integral_cpow_div_rieszDenom_le {r : ℕ} (hr : 1 ≤ r) {σ a u : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hσ : ∀ j ≤ r, a ≤ |σ + (j : ℝ)|) :
    ‖∫ t : ℝ, (u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
        rieszDenom r ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      u ^ σ * ((∫ y : ℝ, (1 + y ^ 2) ^ (-(((r + 1 : ℕ) : ℝ) / 2))) * a ^ (-(r : ℝ))) := by
  have hp_gt : (1 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < r + 1)
  calc ‖∫ t : ℝ, (u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
          rieszDenom r ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ∫ t : ℝ, ‖(u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
          rieszDenom r ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, u ^ σ * (a ^ 2 + t ^ 2) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) :=
        MeasureTheory.integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_sq_add_sq_rpow ha hp_gt).const_mul (u ^ σ))
          (.of_forall (norm_cpow_div_rieszDenom_le ha hu hσ))
    _ = u ^ σ * ((∫ y : ℝ, (1 + y ^ 2) ^ (-(((r + 1 : ℕ) : ℝ) / 2))) * a ^ (-(r : ℝ))) := by
        rw [MeasureTheory.integral_const_mul, integral_sq_add_sq_rpow ha,
          show (1 : ℝ) - ((r + 1 : ℕ) : ℝ) = -(r : ℝ) by push_cast; ring]

/-! ### Rectangle residue shift engine -/

private theorem vertical_shift_eq_sum_residue {b c T₀ : ℝ} (hbc : b < c) (hT₀ : 1 ≤ T₀)
    {U : Set ℂ} (hU : IsOpen U) (hstrip : {s : ℂ | b ≤ s.re ∧ s.re ≤ c} ⊆ U)
    {S : Finset ℂ} (hS : ∀ ρ ∈ S, b < ρ.re ∧ ρ.re < c ∧ |ρ.im| < T₀)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (U \ (S : Set ℂ)))
    (hb_int : Integrable (fun t : ℝ ↦ F ((b : ℂ) + (t : ℂ) * Complex.I)))
    (hc_int : Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I)))
    (hbot : Tendsto (fun T : ℝ ↦ ∫ σ in b..c, F ((σ : ℂ) + (-T : ℝ) * Complex.I))
      atTop (𝓝 0))
    (htop : Tendsto (fun T : ℝ ↦ ∫ σ in b..c, F ((σ : ℂ) + (T : ℝ) * Complex.I))
      atTop (𝓝 0)) :
    (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t : ℝ, F ((b : ℂ) + (t : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * ∑ ρ ∈ S, TauCeti.Contour.residue F ρ := by
  have hrect_eq : ∀ T : ℝ, T₀ ≤ T →
      (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t in (-T)..T, F ((b : ℂ) + (t : ℂ) * Complex.I)) =
        2 * (Real.pi : ℂ) * (∑ ρ ∈ S, TauCeti.Contour.residue F ρ) +
          Complex.I * (∫ σ in b..c, F ((σ : ℂ) + (-T : ℝ) * Complex.I)) -
          Complex.I * (∫ σ in b..c, F ((σ : ℂ) + (T : ℝ) * Complex.I)) := by
    intro T hT
    let z : ℂ := (b : ℂ) + (-T : ℝ) * Complex.I
    let w : ℂ := (c : ℂ) + (T : ℝ) * Complex.I
    have hz_re : z.re = b := by simp [z]
    have hz_im : z.im = -T := by simp [z]
    have hw_re : w.re = c := by simp [w]
    have hw_im : w.im = T := by simp [w]
    have hrectU : Complex.Rectangle z w ⊆ U := fun s hs ↦ by
      have hsre : s.re ∈ Set.uIcc z.re w.re := hs.1
      rw [hz_re, hw_re, Set.uIcc_of_le hbc.le] at hsre
      exact hstrip hsre
    have hS_rect : ∀ ρ ∈ S, ρ ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im := fun ρ hρ ↦ by
      obtain ⟨h1, h2, h3⟩ := hS ρ hρ
      exact ⟨by rw [hz_re, hw_re]; exact ⟨h1, h2⟩,
        by rw [hz_im, hw_im]; exact abs_lt.mp (lt_of_lt_of_le h3 hT)⟩
    have hS_not_frontier : ∀ ρ ∈ S, ρ ∉ frontier (Complex.Rectangle z w) := fun ρ hρ hfr ↦
      disjoint_left.1 disjoint_interior_frontier
        (by rw [Complex.interior_rectangle (by linarith) (by linarith)]; exact hS_rect ρ hρ) hfr
    have hF_cont : ContinuousOn F (frontier (Complex.Rectangle z w)) :=
      hF_diff.continuousOn.mono fun s hs ↦
        ⟨hrectU ((Complex.isClosed_rectangle z w).frontier_subset hs),
          fun hsS ↦ hS_not_frontier s (Finset.mem_coe.mp hsS) hs⟩
    have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous
      hU hF_diff (Complex.isPiecewiseC1On_rectBoundary z w).absolutelyContinuousOnInterval
      (fun t _ ↦ hrectU (Complex.rectBoundary_mem_rectangle t))
      ((Complex.rectBoundary_zero z w).trans (Complex.rectBoundary_four z w).symm)
      (fun t _ htS ↦ hS_not_frontier _ (Finset.mem_coe.mp htS)
        (Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hrectU)
    have hsum_wind :
        (∑ ρ ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 ρ •
            TauCeti.Contour.residue F ρ) = ∑ ρ ∈ S, TauCeti.Contour.residue F ρ :=
      Finset.sum_congr rfl fun ρ hρ ↦ by
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (hS_rect ρ hρ), one_smul]
    rw [Complex.integral_rectBoundary hF_cont, hsum_wind] at hres_thm
    simp only [hz_re, hz_im, hw_re, hw_im, smul_eq_mul] at hres_thm
    set Vc : ℂ := ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * Complex.I)
    set Vb : ℂ := ∫ t in (-T)..T, F ((b : ℂ) + (t : ℂ) * Complex.I)
    set Hb : ℂ := ∫ σ in b..c, F ((σ : ℂ) + (-T : ℝ) * Complex.I)
    set Ht : ℂ := ∫ σ in b..c, F ((σ : ℂ) + (T : ℝ) * Complex.I)
    set Rs : ℂ := ∑ ρ ∈ S, TauCeti.Contour.residue F ρ
    calc Vc - Vb
        = -Complex.I * (Hb - Ht + Complex.I * Vc - Complex.I * Vb) +
            Complex.I * Hb - Complex.I * Ht := by ring_nf; rw [Complex.I_sq]; ring
      _ = 2 * (Real.pi : ℂ) * Rs + Complex.I * Hb - Complex.I * Ht := by
          rw [hres_thm]; ring_nf; rw [Complex.I_sq]; ring
  have h_lhs : Tendsto
      (fun T : ℝ ↦ (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t in (-T)..T, F ((b : ℂ) + (t : ℂ) * Complex.I)))
      atTop (𝓝 ((∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t : ℝ, F ((b : ℂ) + (t : ℂ) * Complex.I)))) :=
    (MeasureTheory.intervalIntegral_tendsto_integral hc_int tendsto_neg_atTop_atBot tendsto_id).sub
      (MeasureTheory.intervalIntegral_tendsto_integral hb_int tendsto_neg_atTop_atBot tendsto_id)
  have h2 : Tendsto
      (fun T : ℝ ↦ 2 * (Real.pi : ℂ) * (∑ ρ ∈ S, TauCeti.Contour.residue F ρ) +
        Complex.I * (∫ σ in b..c, F ((σ : ℂ) + (-T : ℝ) * Complex.I)) -
        Complex.I * (∫ σ in b..c, F ((σ : ℂ) + (T : ℝ) * Complex.I)))
      atTop (𝓝 (2 * (Real.pi : ℂ) * ∑ ρ ∈ S, TauCeti.Contour.residue F ρ)) := by
    simpa using (tendsto_const_nhds.add (hbot.const_mul Complex.I)).sub (htop.const_mul Complex.I)
  exact tendsto_nhds_unique h_lhs
    (h2.congr' (by filter_upwards [eventually_ge_atTop T₀] with T hT; exact (hrect_eq T hT).symm))

/-! ### Residue computation for $u^s / \mathrm{rieszDenom}\, r\,
  s$ and evaluation of `rieszKernel` -/

private theorem prod_range_sub_natCast_eq_factorial (j : ℕ) :
    (∏ k ∈ Finset.range j, ((k : ℂ) - (j : ℂ))) = (-1 : ℂ) ^ j * (j.factorial : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ']
    have hshift : (∏ k ∈ Finset.range j, (((k + 1 : ℕ) : ℂ) - ((j + 1 : ℕ) : ℂ))) =
        ∏ k ∈ Finset.range j, ((k : ℂ) - (j : ℂ)) :=
      Finset.prod_congr rfl fun k _ ↦ by push_cast; ring
    rw [hshift, ih, Nat.cast_zero, zero_sub, Nat.factorial_succ]; push_cast; ring

private theorem prod_Ico_sub_natCast_eq_factorial {r j : ℕ} (hj : j ≤ r) :
    (∏ k ∈ Finset.Ico (j + 1) (r + 1), ((k : ℂ) - (j : ℂ))) = ((r - j).factorial : ℂ) := by
  rw [Finset.prod_Ico_eq_prod_range, show r + 1 - (j + 1) = r - j by omega]
  have hfun : (∏ m ∈ Finset.range (r - j), (((j + 1 + m : ℕ) : ℂ) - (j : ℂ))) =
      (((∏ m ∈ Finset.range (r - j), (m + 1) : ℕ) : ℂ)) := by
    push_cast; exact Finset.prod_congr rfl fun m _ ↦ by ring
  rw [hfun, Finset.prod_range_add_one_eq_factorial]

private theorem residue_cpow_div_rieszDenom {r j : ℕ} (hj : j ∈ Finset.range (r + 1))
    {u : ℝ} (hu : 0 < u) :
    TauCeti.Contour.residue (fun s : ℂ ↦ (u : ℂ) ^ s / rieszDenom r s) (-(j : ℂ)) =
      ((r.choose j : ℂ) * (-(u⁻¹ : ℝ) : ℂ) ^ j) / (r.factorial : ℂ) := by
  have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  let P : ℂ → ℂ := fun s ↦ ∏ k ∈ (Finset.range (r + 1)).erase j, (s + (k : ℂ))
  have hsplit : (Finset.range (r + 1)).erase j =
      Finset.range j ∪ Finset.Ico (j + 1) (r + 1) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ico (j + 1) (r + 1)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
  have hP_val : P (-(j : ℂ)) = (-1 : ℂ) ^ j * (j.factorial : ℂ) * ((r - j).factorial : ℂ) := by
    dsimp [P]
    have hsub : (∏ k ∈ (Finset.range (r + 1)).erase j, (-(j : ℂ) + (k : ℂ))) =
        ∏ k ∈ (Finset.range (r + 1)).erase j, ((k : ℂ) - (j : ℂ)) :=
      Finset.prod_congr rfl fun k _ ↦ by ring
    rw [hsub, hsplit, Finset.prod_union hdisj, prod_range_sub_natCast_eq_factorial j,
      prod_Ico_sub_natCast_eq_factorial hj_le]
  have hP_ne : P (-(j : ℂ)) ≠ 0 := by
    rw [hP_val]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero j (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - j)))
  have hg_an : AnalyticAt ℂ (fun s : ℂ ↦ (u : ℂ) ^ s / P s) (-(j : ℂ)) :=
    ((differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))).analyticAt _).div
      ((by dsimp [P]; fun_prop : Differentiable ℂ P).analyticAt _) hP_ne
  have hfun_eq : (fun s : ℂ ↦ (u : ℂ) ^ s / rieszDenom r s) =
      fun s : ℂ ↦ ((u : ℂ) ^ s / P s) / (s - (-(j : ℂ))) ^ (0 + 1) := by
    ext s
    have hprod : rieszDenom r s = (s - (-(j : ℂ))) * P s := by
      rw [rieszDenom_def, ← Finset.mul_prod_erase (Finset.range (r + 1)) (fun k ↦ s + (k : ℂ)) hj,
        sub_neg_eq_add]
    rw [hprod, pow_one, div_div, mul_comm (s - (-(j : ℂ))) (P s)]
  rw [hfun_eq, TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_an 0, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, hP_val,
    Complex.cpow_neg, Complex.cpow_natCast, ← inv_pow, ← Complex.ofReal_inv]
  have hchoose : (r.factorial : ℂ) =
      (r.choose j : ℂ) * (j.factorial : ℂ) * ((r - j).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hj_le).symm
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero j (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - j))))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), hchoose]
  have hneg1 : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow]; norm_num
  have hpow : (-(u⁻¹ : ℝ) : ℂ) ^ j = (-1 : ℂ) ^ j * ((u⁻¹ : ℝ) : ℂ) ^ j := by
    rw [← mul_pow]; congr 1; push_cast; ring
  calc ((u⁻¹ : ℝ) : ℂ) ^ j * ((r.choose j : ℂ) * (j.factorial : ℂ) * ((r - j).factorial : ℂ))
      = ((u⁻¹ : ℝ) : ℂ) ^ j * ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) *
          ((r.choose j : ℂ) * (j.factorial : ℂ) * ((r - j).factorial : ℂ)) := by rw [hneg1, mul_one]
    _ = (r.choose j : ℂ) * (-(u⁻¹ : ℝ) : ℂ) ^ j *
          ((-1 : ℂ) ^ j * (j.factorial : ℂ) * ((r - j).factorial : ℂ)) := by rw [hpow]; ring

private theorem sum_residue_cpow_div_rieszDenom (r : ℕ) {u : ℝ} (hu : 0 < u) :
    (∑ j ∈ Finset.range (r + 1),
        TauCeti.Contour.residue (fun s : ℂ ↦ (u : ℂ) ^ s / rieszDenom r s) (-(j : ℂ))) =
      (((1 - u⁻¹) ^ r / (r.factorial : ℝ) : ℝ) : ℂ) := by
  rw [Finset.sum_congr rfl (fun j hj ↦ residue_cpow_div_rieszDenom hj hu), ← Finset.sum_div]
  have hbinom : (∑ j ∈ Finset.range (r + 1), (r.choose j : ℂ) * (-(u⁻¹ : ℝ) : ℂ) ^ j) =
      (((1 - u⁻¹) ^ r : ℝ) : ℂ) := by
    have h := add_pow (-(u : ℂ)⁻¹) (1 : ℂ) r
    rw [show -(u : ℂ)⁻¹ + (1 : ℂ) = 1 - (u : ℂ)⁻¹ by ring] at h
    rw [Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv, h]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
  rw [hbinom]; push_cast; rfl

private theorem horizontal_cpow_div_rieszDenom_tendsto {r : ℕ} {b c u : ℝ}
    (hbc : b < c) (hu : 0 < u) (s_sign : ℝ) (hs_abs : |s_sign| = 1) :
    Tendsto
      (fun T : ℝ ↦ ∫ σ in b..c,
        (u : ℂ) ^ ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I) /
          rieszDenom r ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  let M_u : ℝ := max (u ^ b) (u ^ c)
  have hM_nonneg : 0 ≤ M_u := le_trans (Real.rpow_nonneg hu.le b) (le_max_left _ _)
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    (by simpa using (tendsto_rpow_neg_atTop hr1_pos).const_mul ((c - b) * M_u))
    (.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT_pos : 0 < T := by linarith
  have h_integrand : ∀ σ ∈ Set.uIcc b c,
      ‖(u : ℂ) ^ ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I) /
          rieszDenom r ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)‖ ≤
        M_u * T ^ (-((r + 1 : ℕ) : ℝ)) := by
    intro σ hσ
    rw [Set.uIcc_of_le hbc.le] at hσ
    have hnum : ‖(u : ℂ) ^ ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)‖ = u ^ σ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]; simp
    have him : |((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I).im| = T := by
      simp [abs_mul, hs_abs, abs_of_pos hT_pos]
    have hden : T ^ (r + 1) ≤
        ‖rieszDenom r ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)‖ := by
      have hden0 := norm_rieszDenom_ge_pow_abs_im r ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)
      rwa [him] at hden0
    have hpow_pos : 0 < T ^ (r + 1) := pow_pos hT_pos (r + 1)
    have hu_le : u ^ σ ≤ M_u := by
      rcases le_total 1 u with hu1 | hu1
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le hu1 hσ.2) (le_max_right _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hu hu1 hσ.1) (le_max_left _ _)
    rw [norm_div, hnum]
    calc u ^ σ / ‖rieszDenom r ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)‖
        ≤ M_u / T ^ (r + 1) := by gcongr
      _ = M_u * T ^ (-((r + 1 : ℕ) : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast T (r + 1), ← Real.rpow_neg hT_pos.le]
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun σ hσ ↦ h_integrand σ (Set.uIoc_subset_uIcc hσ))
  simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hbc), mul_assoc, mul_comm, mul_left_comm] using
    hnorm_le

/-- **Scalar Perron–Riesz kernel identity.** For integer order $r \ge 1$, vertical abscissa
$c > 0$, and positive ratio $u > 0$,
$$\frac{1}{2\pi} \int_{-\infty}^{\infty}
    \frac{u^{c + it}}{\prod_{j=0}^r (c + it + j)} \, \mathrm{d}t =
  \begin{cases}
    \dfrac{(1 - u^{-1})^r}{r!} & \text{if } u > 1, \\
    0 & \text{if } 0 < u \le 1.
  \end{cases}$$ -/
theorem rieszKernel_eq {r : ℕ} (hr : 1 ≤ r) {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    rieszKernel r c u =
      if 1 < u then (((1 - u⁻¹) ^ r / (r.factorial : ℝ) : ℝ) : ℂ) else 0 := by
  let f : ℂ → ℂ := fun s ↦ (u : ℂ) ^ s / rieszDenom r s
  have hcpow_diff : Differentiable ℂ (fun z : ℂ ↦ (u : ℂ) ^ z) :=
    differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
  have hf_diff : DifferentiableOn ℂ f
      (Set.univ \ (((Finset.range (r + 1)).image (fun j : ℕ ↦ -(j : ℂ)) : Finset ℂ) : Set ℂ)) := by
    intro s hs
    have hs_ne : rieszDenom r s ≠ 0 := by
      rw [ne_eq, rieszDenom_eq_zero_iff]
      rintro ⟨j, hj, rfl⟩
      exact hs.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨j, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj), rfl⟩))
    exact ((hcpow_diff s).div (differentiable_rieszDenom r s) hs_ne).differentiableWithinAt
  have hf_mero : ∀ ρ, MeromorphicAt f ρ := fun ρ ↦
    (hcpow_diff.analyticAt ρ).meromorphicAt.div (analyticAt_rieszDenom r ρ).meromorphicAt
  have hc_int : Integrable (fun t : ℝ ↦ f ((c : ℂ) + (t : ℂ) * Complex.I)) :=
    integrable_cpow_div_rieszDenom hr hu (fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
  let I_r : ℝ := ∫ y : ℝ, (1 + y ^ 2) ^ (-(((r + 1 : ℕ) : ℝ) / 2))
  have hI_nonneg : 0 ≤ I_r := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  split_ifs with hu1
  · let S : Finset ℂ := (Finset.range (r + 1)).image (fun j : ℕ ↦ -(j : ℂ))
    have hshift : ∀ R : ℝ, 2 * (r : ℝ) + 1 < R →
        (∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * Complex.I)) -
            (∫ t : ℝ, f (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
          2 * (Real.pi : ℂ) * (((1 - u⁻¹) ^ r / (r.factorial : ℝ) : ℝ) : ℂ) := by
      intro R hR
      have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hRc : -R < c := by linarith
      have hS_in : ∀ ρ ∈ S, -R < ρ.re ∧ ρ.re < c ∧ |ρ.im| < 1 := fun ρ hρ ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hρ
        have hj_le : (j : ℝ) ≤ (r : ℝ) :=
          Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        exact ⟨by simp; linarith, by simp; linarith, by simp⟩
      have hb_int : Integrable (fun t : ℝ ↦ f (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
        integrable_cpow_div_rieszDenom hr hu (fun j hj ↦ by
          have hj_le : (j : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hj; linarith)
      have hvs := vertical_shift_eq_sum_residue hRc le_rfl isOpen_univ
        (fun _ _ ↦ Set.mem_univ _) hS_in hf_diff hb_int hc_int
        (by simpa [f] using horizontal_cpow_div_rieszDenom_tendsto hRc hu (-1) (by norm_num))
        (by simpa [f] using horizontal_cpow_div_rieszDenom_tendsto hRc hu 1 (by norm_num))
      rwa [Finset.sum_image (fun j₁ _ j₂ _ h ↦ Nat.cast_injective (neg_inj.mp h)),
        sum_residue_cpow_div_rieszDenom r hu] at hvs
    have hleft_zero : Tendsto
        (fun R : ℝ ↦ ∫ t : ℝ, f (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
      have htend_u : Tendsto (fun R : ℝ ↦ u ^ (-R)) atTop (𝓝 0) := by
        simpa [Real.rpow_neg hu.le, Real.inv_rpow hu.le] using
          tendsto_rpow_atTop_of_base_lt_one u⁻¹ (by linarith [inv_pos.mpr hu])
            (inv_lt_one_of_one_lt₀ hu1)
      have htend_r : Tendsto (fun R : ℝ ↦ I_r * (R / 2) ^ (-(r : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (Nat.cast_pos.mpr hr)).comp
          (tendsto_id.atTop_div_const (by norm_num))).const_mul I_r
      have htend_prod := htend_u.mul htend_r
      rw [mul_zero] at htend_prod
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds htend_prod (.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [eventually_gt_atTop (2 * (r : ℝ) + 1)] with R hR
      have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      exact norm_integral_cpow_div_rieszDenom_le hr (a := R / 2) (by linarith) hu (σ := -R)
        (fun j hj ↦ by
          have hj_le : (j : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hj
          rw [abs_of_nonpos (by linarith)]; linarith)
    have h_const : Tendsto
        (fun R : ℝ ↦ (∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ, f (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
        atTop (𝓝 (∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * Complex.I))) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hleft_zero
    have hint_eq := tendsto_nhds_unique h_const (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (2 * (r : ℝ) + 1)] with R hR; exact (hshift R hR).symm))
    rw [rieszKernel_def]
    change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * Complex.I)) = _
    rw [hint_eq, ← mul_assoc]
    have hpi_eq : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [hpi_eq, inv_mul_cancel₀ hpi_ne, one_mul]
  · have hu_le1 : u ≤ 1 := le_of_not_gt hu1
    have hf_diff_pos : DifferentiableOn ℂ f ({s : ℂ | 0 < s.re} \ ((∅ : Finset ℂ) : Set ℂ)) :=
      fun s hs ↦ ((hcpow_diff s).div (differentiable_rieszDenom r s)
        (rieszDenom_ne_zero_of_re_pos hs.1)).differentiableWithinAt
    have hshift : ∀ R : ℝ, c < R →
        (∫ t : ℝ, f ((R : ℂ) + (t : ℂ) * Complex.I)) -
            (∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
      intro R hR
      have hR_int : Integrable (fun t : ℝ ↦ f ((R : ℂ) + (t : ℂ) * Complex.I)) :=
        integrable_cpow_div_rieszDenom hr hu (fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
      have hvs := vertical_shift_eq_sum_residue hR le_rfl
        (isOpen_lt continuous_const Complex.continuous_re) (fun s hs ↦ lt_of_lt_of_le hc hs.1)
        (by simp) hf_diff_pos hc_int hR_int
        (by simpa [f] using horizontal_cpow_div_rieszDenom_tendsto hR hu (-1) (by norm_num))
        (by simpa [f] using horizontal_cpow_div_rieszDenom_tendsto hR hu 1 (by norm_num))
      simpa only [Finset.sum_empty, mul_zero] using hvs
    have hright_zero : Tendsto
        (fun R : ℝ ↦ ∫ t : ℝ, f ((R : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
      have htend_r : Tendsto (fun R : ℝ ↦ I_r * R ^ (-(r : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (Nat.cast_pos.mpr hr)).const_mul I_r
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds htend_r (.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [eventually_gt_atTop c] with R hR
      have hR_pos : 0 < R := lt_trans hc hR
      have h_le := norm_integral_cpow_div_rieszDenom_le hr hR_pos hu (σ := R) (fun j _ ↦ by
        rw [abs_of_nonneg (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j])
      have h_nonneg : 0 ≤ I_r * R ^ (-(r : ℝ)) :=
        mul_nonneg hI_nonneg (Real.rpow_nonneg hR_pos.le _)
      calc ‖∫ t : ℝ, f ((R : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ u ^ R * (I_r * R ^ (-(r : ℝ))) := h_le
        _ ≤ 1 * (I_r * R ^ (-(r : ℝ))) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_one hu.le hu_le1 hR_pos.le) h_nonneg
        _ = I_r * R ^ (-(r : ℝ)) := one_mul _
    have hint_eq : ∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * Complex.I) = 0 :=
      neg_eq_zero.mp (tendsto_nhds_unique (by simpa using hright_zero.sub tendsto_const_nhds)
        (tendsto_const_nhds.congr' (by
          filter_upwards [eventually_gt_atTop c] with R hR; exact (hshift R hR).symm)))
    rw [rieszKernel_def]
    change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * Complex.I)) = 0
    rw [hint_eq, mul_zero]

/-! ### Perron–Riesz inversion formula for L-series -/

private theorem continuous_term_vertical_line (u : ℕ → ℂ) (c : ℝ) (n : ℕ) :
    Continuous fun t : ℝ ↦ _root_.LSeries.term u ((c : ℂ) + (t : ℂ) * Complex.I) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using continuous_const
  · have hline : Continuous fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I := by fun_prop
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [_root_.LSeries.term_of_ne_zero hn]
    exact continuous_const.div (hline.const_cpow (Or.inl hn0)) fun t h ↦
      hn0 ((Complex.cpow_eq_zero_iff _ _).mp h).1

private theorem lintegral_norm_term_cpow_div_rieszDenom_ne_top {r : ℕ} (hr : 1 ≤ r)
    {c x : ℝ} (hc : 0 < c) (hx : 0 < x) {u : ℕ → ℂ} (hu : LSeriesSummable u c) :
    ∑' n : ℕ, ∫⁻ t : ℝ,
        ‖_root_.LSeries.term u ((c : ℂ) + (t : ℂ) * Complex.I) n *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
          rieszDenom r ((c : ℂ) + (t : ℂ) * Complex.I)‖ₑ ≠ ⊤ := by
  have hp_gt : (1 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < r + 1)
  have hJ_lt : (∫⁻ t : ℝ, ‖(c ^ 2 + t ^ 2) ^ (-(((r + 1 : ℕ) : ℝ) / 2))‖ₑ) < ⊤ :=
    (integrable_sq_add_sq_rpow hc hp_gt).2
  have hstep : ∀ n : ℕ, ∫⁻ t : ℝ,
      ‖_root_.LSeries.term u ((c : ℂ) + (t : ℂ) * Complex.I) n *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        rieszDenom r ((c : ℂ) + (t : ℂ) * Complex.I)‖ₑ ≤
      ENNReal.ofReal (‖_root_.LSeries.term u (c : ℂ) n‖ * x ^ c) *
        ∫⁻ t : ℝ, ‖(c ^ 2 + t ^ 2) ^ (-(((r + 1 : ℕ) : ℝ) / 2))‖ₑ := fun n ↦ by
    refine (lintegral_mono fun t ↦ ?_).trans_eq (lintegral_const_mul' _ _ ENNReal.coe_ne_top)
    have hbase_pos : 0 < c ^ 2 + t ^ 2 := by positivity
    rw [← ofReal_norm, Real.eNorm_of_nonneg (Real.rpow_nonneg hbase_pos.le _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hterm := _root_.LSeries.norm_term_le_of_re_le_re u
      (by simp : (c : ℂ).re ≤ ((c : ℂ) + (t : ℂ) * Complex.I).re) n
    have hnum : ‖(x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)‖ = x ^ c := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
    have hden := norm_rieszDenom_ge_of_re_nonneg (r := r) hc.le t
    rw [norm_div, norm_mul, hnum, Real.rpow_neg hbase_pos.le, ← div_eq_mul_inv]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hterm (by positivity))
      (Real.rpow_pos_of_pos hbase_pos _) hden
  refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hstep) ?_)
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ hJ_lt
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hu.norm.mul_right (x ^ c))]
  exact ENNReal.ofReal_lt_top

private theorem aestronglyMeasurable_term_cpow_div_rieszDenom {r : ℕ} {c x : ℝ} (hc : 0 < c)
    (hx : 0 < x) (u : ℕ → ℂ) (n : ℕ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ _root_.LSeries.term u ((c : ℂ) + (t : ℂ) * Complex.I) n *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        rieszDenom r ((c : ℂ) + (t : ℂ) * Complex.I)) volume := by
  have hline : Continuous fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I := by fun_prop
  have hnum : Continuous fun s : ℂ ↦ (x : ℂ) ^ s :=
    continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_const_cpow (mod_cast hx.ne')
  exact (((continuous_term_vertical_line u c n).mul (hnum.comp hline)).div
    ((differentiable_rieszDenom r).continuous.comp hline) fun _ ↦
      rieszDenom_ne_zero_of_re_pos (by simp [hc])).aestronglyMeasurable

private theorem LSeries_mul_cpow_div_rieszDenom_eq_tsum (r : ℕ) (c x : ℝ) (u : ℕ → ℂ) :
    (fun t : ℝ ↦ LSeries u ((c : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        rieszDenom r ((c : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ ↦ ∑' n : ℕ, _root_.LSeries.term u ((c : ℂ) + (t : ℂ) * Complex.I) n *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        rieszDenom r ((c : ℂ) + (t : ℂ) * Complex.I) := by
  ext t
  change (∑' n : ℕ, _root_.LSeries.term u ((c : ℂ) + (t : ℂ) * Complex.I) n) * _ / _ = _
  rw [div_eq_mul_inv, mul_assoc, ← tsum_mul_right]
  exact tsum_congr fun n ↦ by ring

private theorem integrable_LSeries_mul_cpow_div_rieszDenom {r : ℕ} (hr : 1 ≤ r) {c x : ℝ}
    (hc : 0 < c) (hx : 0 < x) {u : ℕ → ℂ} (hu : LSeriesSummable u c) :
    Integrable
      (fun t : ℝ ↦ LSeries u ((c : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        rieszDenom r ((c : ℂ) + (t : ℂ) * Complex.I)) := by
  have hline : Continuous fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I := by fun_prop
  have hnum : Continuous fun s : ℂ ↦ (x : ℂ) ^ s :=
    continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_const_cpow (mod_cast hx.ne')
  have hcont : Continuous fun t : ℝ ↦ LSeries u ((c : ℂ) + (t : ℂ) * Complex.I) *
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
      rieszDenom r ((c : ℂ) + (t : ℂ) * Complex.I) :=
    ((continuous_tsum (continuous_term_vertical_line u c) hu.norm
      (fun n t ↦ _root_.LSeries.norm_term_le_of_re_le_re u (by simp) n)).mul
        (hnum.comp hline)).div ((differentiable_rieszDenom r).continuous.comp hline)
      fun _ ↦ rieszDenom_ne_zero_of_re_pos (by simp [hc])
  let M_L : ℝ := ∑' n : ℕ, ‖_root_.LSeries.term u (c : ℂ) n‖
  have hp_gt : (1 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < r + 1)
  refine ((integrable_sq_add_sq_rpow hc hp_gt).const_mul (M_L * x ^ c)).mono'
    hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  have hL_bd : ‖LSeries u ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M_L := by
    have hsumm : Summable
        fun n : ℕ ↦ _root_.LSeries.term u ((c : ℂ) + (t : ℂ) * Complex.I) n :=
      Summable.of_norm_bounded hu.norm
        (fun n ↦ _root_.LSeries.norm_term_le_of_re_le_re u (by simp) n)
    exact (norm_tsum_le_tsum_norm hsumm.norm).trans (Summable.tsum_le_tsum
      (fun n ↦ _root_.LSeries.norm_term_le_of_re_le_re u (by simp) n) hsumm.norm hu.norm)
  have hnum_bd : ‖(x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)‖ = x ^ c := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
  have hden_bd := norm_rieszDenom_ge_of_re_nonneg (r := r) hc.le t
  have hbase_pos : 0 < c ^ 2 + t ^ 2 := by positivity
  rw [norm_div, norm_mul, hnum_bd, Real.rpow_neg hbase_pos.le, ← div_eq_mul_inv]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hL_bd (by positivity))
    (Real.rpow_pos_of_pos hbase_pos _) hden_bd

/-- **Perron–Riesz inversion formula.** For integer order $r \ge 1$, vertical abscissa $c > 0$,
$x > 0$, and $u : \mathbb{N} \to \mathbb{C}$ with `LSeriesSummable u c`,
$$\sum_{1 \le n \le x} u(n) \left(1 - \frac{n}{x}\right)^r =
  \frac{r!}{2\pi} \int_{-\infty}^{\infty}
    L(u, c + it) \, \frac{x^{c + it}}{\prod_{j=0}^r (c + it + j)} \, \mathrm{d}t.$$ -/
theorem perronRiesz_inversion {r : ℕ} (hr : 1 ≤ r) {c x : ℝ} (hc : 0 < c) (hx : 0 < x)
    {u : ℕ → ℂ} (hu : LSeriesSummable u c) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, u n * (((1 - (n : ℝ) / x) ^ r : ℝ) : ℂ) =
      ((r.factorial : ℂ) / (2 * Real.pi : ℝ)) *
        ∫ t : ℝ, LSeries u ((c : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
          rieszDenom r ((c : ℂ) + (t : ℂ) * Complex.I) := by
  rw [LSeries_mul_cpow_div_rieszDenom_eq_tsum,
    MeasureTheory.integral_tsum (aestronglyMeasurable_term_cpow_div_rieszDenom hc hx u)
      (lintegral_norm_term_cpow_div_rieszDenom_ne_top hr hc hx hu),
    ← tsum_mul_left]
  have hterm_eval : ∀ n : ℕ,
      ((r.factorial : ℂ) / (2 * Real.pi : ℝ)) *
          (∫ t : ℝ, _root_.LSeries.term u ((c : ℂ) + (t : ℂ) * Complex.I) n *
            (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
            rieszDenom r ((c : ℂ) + (t : ℂ) * Complex.I)) =
        if n ∈ Finset.Icc 1 ⌊x⌋₊ then u n * (((1 - (n : ℝ) / x) ^ r : ℝ) : ℂ) else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hn1 : 1 ≤ n := hn_pos
      have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have h_int_eq : (∫ t : ℝ, _root_.LSeries.term u ((c : ℂ) + (t : ℂ) * Complex.I) n *
            (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
            rieszDenom r ((c : ℂ) + (t : ℂ) * Complex.I)) =
          u n * ∫ t : ℝ, ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
            rieszDenom r ((c : ℂ) + (t : ℂ) * Complex.I) := by
        rw [← MeasureTheory.integral_const_mul]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [_root_.LSeries.term_of_ne_zero hn, Complex.ofReal_div,
          Complex.div_cpow_ofReal_nonneg hx.le hn_real.le, Complex.ofReal_natCast]
        ring
      have hker := rieszKernel_eq hr hc (div_pos hx hn_real)
      rw [rieszKernel_def] at hker
      have hmul_ker : ((r.factorial : ℂ) / (2 * Real.pi : ℝ)) *
            (u n * ∫ t : ℝ, ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
              rieszDenom r ((c : ℂ) + (t : ℂ) * Complex.I)) =
          u n * ((r.factorial : ℂ) *
            (if 1 < x / (n : ℝ) then
              (((1 - (x / (n : ℝ))⁻¹) ^ r / (r.factorial : ℝ) : ℝ) : ℂ) else 0)) := by
        rw [← hker]; ring
      rw [h_int_eq, hmul_ker]
      by_cases hmem : n ∈ Finset.Icc 1 ⌊x⌋₊
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
        have hle_x : (n : ℝ) ≤ x :=
          le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hmem).2) (Nat.floor_le hx.le)
        rcases eq_or_lt_of_le hle_x with h_eq_x | hlt_x
        · have hnot : ¬(1 < x / (n : ℝ)) := by rw [h_eq_x, div_self hx.ne']; exact lt_irrefl _
          have hr_ne : r ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero, mul_zero,
            h_eq_x, div_self hx.ne', sub_self, zero_pow hr_ne, Complex.ofReal_zero, mul_zero]
        · have hlt : 1 < x / (n : ℝ) := (one_lt_div hn_real).mpr hlt_x
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, inv_div]
          congr 1; push_cast
          have hfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          field_simp
      · have hnot_le : ¬(n ≤ ⌊x⌋₊) := fun hle ↦ hmem (Finset.mem_Icc.mpr ⟨hn1, hle⟩)
        have hx_lt : x < (n : ℝ) := by
          have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
          have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hnot_le)
          linarith
        have hnot : ¬(1 < x / (n : ℝ)) := not_lt.mpr ((div_le_one hn_real).mpr hx_lt.le)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero, mul_zero]
  rw [tsum_congr hterm_eval,
    tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn]
  exact Finset.sum_congr rfl fun n hn ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hn h).symm

/-! ### Perron–Riesz contour shift estimates -/

private theorem integrable_vertical_line_of_growth {r : ℕ} {b c M C_D T₀ : ℝ} (hbc : b < c)
    (hM0 : 0 ≤ M) (hMr : M < (r : ℝ)) (hCD : 0 ≤ C_D) (hT₀ : 1 ≤ T₀)
    {U : Set ℂ} (hstrip : {s : ℂ | b ≤ s.re ∧ s.re ≤ c} ⊆ U) {S : Finset ℂ}
    (hS : ∀ ρ ∈ S, b < ρ.re ∧ ρ.re < c ∧ |ρ.im| < T₀) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (U \ (S : Set ℂ)))
    (hF_bound : ∀ σ t : ℝ, b ≤ σ → σ ≤ c → T₀ ≤ |t| →
      ‖F ((σ : ℂ) + (t : ℂ) * Complex.I) *
        rieszDenom r ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_D * (1 + |t|) ^ M) :
    Integrable (fun t : ℝ ↦ F ((b : ℂ) + (t : ℂ) * Complex.I)) := by
  have hb_mem : ∀ t : ℝ, (b : ℂ) + (t : ℂ) * Complex.I ∈ U \ (S : Set ℂ) := fun t ↦
    ⟨hstrip ⟨by simp, by simp [hbc.le]⟩, fun hmem ↦ by
      have h1 := (hS _ (Finset.mem_coe.mp hmem)).1; simp at h1⟩
  have hF_cont : Continuous fun t : ℝ ↦ F ((b : ℂ) + (t : ℂ) * Complex.I) :=
    hF_diff.continuousOn.comp_continuous (by fun_prop) hb_mem
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF_cont.continuousOn : ContinuousOn _ (Set.Icc (-T₀) T₀))
  let K : ℝ := max K₀ 0
  have hK_nonneg : 0 ≤ K := le_max_right _ _
  let q : ℝ := (r : ℝ) + 1 - M
  have hq_gt : 1 < q := by dsimp [q]; linarith
  have hbase0_pos : 0 < (1 + T₀ ^ 2) ^ (-(q / 2)) := Real.rpow_pos_of_pos (by positivity) _
  let C_b : ℝ := max (K / (1 + T₀ ^ 2) ^ (-(q / 2))) (C_D * 2 ^ M * 2 ^ (q / 2))
  have h_dom : ∀ t : ℝ,
      ‖F ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_b * (1 + t ^ 2) ^ (-(q / 2)) := by
    intro t
    rcases le_total |t| T₀ with ht | ht
    · have hFt : ‖F ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K :=
        le_trans (hK₀ t (abs_le.mp ht)) (le_max_left _ _)
      have hrpow : (1 + T₀ ^ 2) ^ (-(q / 2)) ≤ (1 + t ^ 2) ^ (-(q / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_abs t, abs_nonneg t])
          (by linarith)
      calc ‖F ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K := hFt
        _ = (K / (1 + T₀ ^ 2) ^ (-(q / 2))) * (1 + T₀ ^ 2) ^ (-(q / 2)) := by field_simp
        _ ≤ C_b * (1 + t ^ 2) ^ (-(q / 2)) := mul_le_mul (le_max_left _ _) hrpow
            hbase0_pos.le (le_trans (div_nonneg hK_nonneg hbase0_pos.le) (le_max_left _ _))
    · have ht1 : 1 ≤ |t| := le_trans hT₀ ht
      have ht_pos : 0 < |t| := by linarith
      have him : |((b : ℂ) + (t : ℂ) * Complex.I).im| = |t| := by simp
      have hden_ge : |t| ^ (r + 1) ≤ ‖rieszDenom r ((b : ℂ) + (t : ℂ) * Complex.I)‖ := by
        have h0 := norm_rieszDenom_ge_pow_abs_im r ((b : ℂ) + (t : ℂ) * Complex.I)
        rwa [him] at h0
      have hden_ne : rieszDenom r ((b : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (pow_pos ht_pos (r + 1)) hden_ge)
      have hF_bd : ‖F ((b : ℂ) + (t : ℂ) * Complex.I) *
          rieszDenom r ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_D * (2 ^ M * |t| ^ M) :=
        (hF_bound b t le_rfl hbc.le ht).trans (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow (by positivity) (by linarith) hM0).trans_eq
            (Real.mul_rpow (by norm_num) ht_pos.le)) hCD)
      have hnorm_eq : ‖F ((b : ℂ) + (t : ℂ) * Complex.I)‖ =
          ‖F ((b : ℂ) + (t : ℂ) * Complex.I) * rieszDenom r ((b : ℂ) + (t : ℂ) * Complex.I)‖ /
            ‖rieszDenom r ((b : ℂ) + (t : ℂ) * Complex.I)‖ := by
        rw [norm_mul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hden_ne)]
      have hpow_q : |t| ^ M / |t| ^ (r + 1) = |t| ^ (-q) := by
        rw [← Real.rpow_natCast |t| (r + 1), ← Real.rpow_sub ht_pos]
        congr 1; dsimp [q]; push_cast; ring
      have hrpow_sq : 2 ^ (-(q / 2)) * |t| ^ (-q) ≤ (1 + t ^ 2) ^ (-(q / 2)) := by
        have hsq1 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
        have hsplit : (2 * t ^ 2) ^ (-(q / 2)) = 2 ^ (-(q / 2)) * |t| ^ (-q) := by
          rw [Real.mul_rpow (by norm_num) (sq_nonneg t), ← sq_abs t,
            ← Real.rpow_natCast |t| 2, ← Real.rpow_mul ht_pos.le]; ring_nf
        rw [← hsplit]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have ht_q_le : |t| ^ (-q) ≤ 2 ^ (q / 2) * (1 + t ^ 2) ^ (-(q / 2)) := by
        have h2_pos : 0 < (2 : ℝ) ^ (-(q / 2)) := Real.rpow_pos_of_pos (by norm_num) _
        calc |t| ^ (-q) = (2 ^ (-(q / 2)))⁻¹ * (2 ^ (-(q / 2)) * |t| ^ (-q)) := by field_simp
          _ ≤ (2 ^ (-(q / 2)))⁻¹ * (1 + t ^ 2) ^ (-(q / 2)) := by gcongr
          _ = 2 ^ (q / 2) * (1 + t ^ 2) ^ (-(q / 2)) := by
              rw [← Real.rpow_neg (by norm_num), neg_neg]
      calc ‖F ((b : ℂ) + (t : ℂ) * Complex.I)‖
          = ‖F ((b : ℂ) + (t : ℂ) * Complex.I) * rieszDenom r ((b : ℂ) + (t : ℂ) * Complex.I)‖ /
              ‖rieszDenom r ((b : ℂ) + (t : ℂ) * Complex.I)‖ := hnorm_eq
        _ ≤ C_D * (2 ^ M * |t| ^ M) / |t| ^ (r + 1) := by gcongr
        _ = C_D * 2 ^ M * |t| ^ (-q) := by rw [← hpow_q]; ring
        _ ≤ C_D * 2 ^ M * (2 ^ (q / 2) * (1 + t ^ 2) ^ (-(q / 2))) := by gcongr
        _ ≤ C_b * (1 + t ^ 2) ^ (-(q / 2)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
  exact ((integrable_one_add_sq_rpow hq_gt).const_mul C_b).mono' hF_cont.aestronglyMeasurable
    (.of_forall h_dom)

private theorem horizontal_mul_cpow_tendsto {r : ℕ} {b c M C_D T₀ x : ℝ} (hbc : b < c)
    (hM0 : 0 ≤ M) (hMr : M < (r : ℝ)) (hCD : 0 ≤ C_D) (hT₀ : 1 ≤ T₀) (hx : 0 < x)
    {F : ℂ → ℂ}
    (hF_bound : ∀ σ t : ℝ, b ≤ σ → σ ≤ c → T₀ ≤ |t| →
      ‖F ((σ : ℂ) + (t : ℂ) * Complex.I) *
        rieszDenom r ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_D * (1 + |t|) ^ M)
    (s_sign : ℝ) (hs_abs : |s_sign| = 1) :
    Tendsto (fun T : ℝ ↦ ∫ σ in b..c,
        (F ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I) *
          (x : ℂ) ^ ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  let M_x : ℝ := max (x ^ b) (x ^ c)
  have hM_nonneg : 0 ≤ M_x := le_trans (Real.rpow_nonneg hx.le b) (le_max_left _ _)
  let q : ℝ := (r : ℝ) + 1 - M
  have hq_pos : 0 < q := by dsimp [q]; linarith
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    (by simpa using (tendsto_rpow_neg_atTop hq_pos).const_mul ((c - b) * (M_x * C_D * 2 ^ M)))
    (.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have hT_pos : 0 < T := by linarith
  have h_integrand : ∀ σ ∈ Set.uIcc b c,
      ‖F ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I) *
          (x : ℂ) ^ ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)‖ ≤
        (M_x * C_D * 2 ^ M) * T ^ (-q) := by
    intro σ hσ
    rw [Set.uIcc_of_le hbc.le] at hσ
    have hnum : ‖(x : ℂ) ^ ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)‖ = x ^ σ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
    have hx_le : x ^ σ ≤ M_x := by
      rcases le_total 1 x with hx1 | hx1
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le hx1 hσ.2) (le_max_right _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hx hx1 hσ.1) (le_max_left _ _)
    have hden_ge : T ^ (r + 1) ≤
        ‖rieszDenom r ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)‖ := by
      have h0 := norm_rieszDenom_ge_pow_abs_im r ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)
      rwa [show |((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I).im| = T by
        simp [abs_mul, hs_abs, abs_of_pos hT_pos]] at h0
    have hden_ne : rieszDenom r ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (pow_pos hT_pos (r + 1)) hden_ge)
    have hF_bd0 := hF_bound σ (s_sign * T) hσ.1 hσ.2
      (by rwa [abs_mul, hs_abs, one_mul, abs_of_pos hT_pos])
    rw [abs_mul, hs_abs, one_mul, abs_of_pos hT_pos] at hF_bd0
    have hF_bd : ‖F ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I) *
        rieszDenom r ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)‖ ≤ C_D * (2 ^ M * T ^ M) :=
      hF_bd0.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow (by positivity) (by linarith) hM0).trans_eq
          (Real.mul_rpow (by norm_num) hT_pos.le)) hCD)
    have hnorm_eq : ‖F ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)‖ =
        ‖F ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I) *
          rieszDenom r ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)‖ /
          ‖rieszDenom r ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)‖ := by
      rw [norm_mul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hden_ne)]
    have hpow_q : T ^ M / T ^ (r + 1) = T ^ (-q) := by
      rw [← Real.rpow_natCast T (r + 1), ← Real.rpow_sub hT_pos]
      congr 1; dsimp [q]; push_cast; ring
    rw [norm_mul, hnum]
    calc ‖F ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)‖ * x ^ σ
        = (‖F ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I) *
            rieszDenom r ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)‖ /
            ‖rieszDenom r ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * Complex.I)‖) * x ^ σ := by
          rw [hnorm_eq]
      _ ≤ (C_D * (2 ^ M * T ^ M) / T ^ (r + 1)) * M_x := by gcongr
      _ = (M_x * C_D * 2 ^ M) * T ^ (-q) := by rw [← hpow_q]; ring
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun σ hσ ↦ h_integrand σ (Set.uIoc_subset_uIcc hσ))
  simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hbc), mul_assoc, mul_comm, mul_left_comm] using
    hnorm_le

/-- **Perron–Riesz contour shift estimate.** Given an order $r \ge 1$, strip $b < c$ with
$c > 0$, open neighborhood $U \supseteq \{b \le \mathrm{Re}(s) \le c\}$, finite polar set
$S \subset (b, c) \times (-T_0, T_0)$ ($T_0 \ge 1$), and $F : \mathbb{C} \to \mathbb{C}$
holomorphic on $U \setminus S$, meromorphic on $S$, agreeing with
$L(u, c + it) / \mathrm{rieszDenom}\, r\, (c + it)$ on $\mathrm{Re}(s) = c$, and satisfying
$\lVert F(\sigma + it)\, \mathrm{rieszDenom}\, r\, (\sigma + it) \rVert \le C_D (1 + |t|)^M$
for $b \le \sigma \le c$, $|t| \ge T_0$ with $0 \le M < r$, there exists $C_{\mathrm{err}} > 0$
such that for all $x > 0$,
$$\left\lVert \sum_{1 \le n \le x} u(n) \left(1 - \frac{n}{x}\right)^r -
    r! \sum_{\rho \in S} \mathrm{Res}_{\rho}\bigl(F(s) x^s\bigr) \right\rVert \le
  C_{\mathrm{err}} x^b.$$ -/
theorem exists_perronRiesz_shift_bound {r : ℕ} (hr : 1 ≤ r) {b c M C_D T₀ : ℝ}
    (hc : 0 < c) (hbc : b < c) (hM0 : 0 ≤ M) (hMr : M < (r : ℝ)) (hCD : 0 ≤ C_D) (hT₀ : 1 ≤ T₀)
    {u : ℕ → ℂ} (hu : LSeriesSummable u c) {F : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ}
    (hU : IsOpen U) (hstrip : {s : ℂ | b ≤ s.re ∧ s.re ≤ c} ⊆ U)
    (hS : ∀ ρ ∈ S, b < ρ.re ∧ ρ.re < c ∧ |ρ.im| < T₀)
    (hF_diff : DifferentiableOn ℂ F (U \ (S : Set ℂ)))
    (_hF_mero : ∀ ρ ∈ S, MeromorphicAt F ρ)
    (hF_eq : ∀ t : ℝ, F ((c : ℂ) + (t : ℂ) * Complex.I) =
      LSeries u ((c : ℂ) + (t : ℂ) * Complex.I) /
        rieszDenom r ((c : ℂ) + (t : ℂ) * Complex.I))
    (hF_bound : ∀ σ t : ℝ, b ≤ σ → σ ≤ c → T₀ ≤ |t| →
      ‖F ((σ : ℂ) + (t : ℂ) * Complex.I) *
        rieszDenom r ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_D * (1 + |t|) ^ M) :
    ∃ C_err > 0, ∀ x : ℝ, 0 < x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, u n * (((1 - (n : ℝ) / x) ^ r : ℝ) : ℂ)) -
          (r.factorial : ℂ) * ∑ ρ ∈ S, TauCeti.Contour.residue (fun s ↦ F s * (x : ℂ) ^ s) ρ‖ ≤
        C_err * x ^ b := by
  have hb_int := integrable_vertical_line_of_growth hbc hM0 hMr hCD hT₀ hstrip hS hF_diff hF_bound
  let C_line : ℝ := ∫ t : ℝ, ‖F ((b : ℂ) + (t : ℂ) * Complex.I)‖
  let C_err : ℝ := ((r.factorial : ℝ) / (2 * Real.pi)) * C_line + 1
  have hC_line_nonneg : 0 ≤ C_line := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨C_err, by positivity, fun x hx ↦ ?_⟩
  let G : ℂ → ℂ := fun s ↦ F s * (x : ℂ) ^ s
  have hcpow_diff : Differentiable ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) :=
    differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have hG_b_int : Integrable (fun t : ℝ ↦ G ((b : ℂ) + (t : ℂ) * Complex.I)) := by
    have hG_cont : Continuous fun t : ℝ ↦ G ((b : ℂ) + (t : ℂ) * Complex.I) :=
      (hF_diff.mul hcpow_diff.differentiableOn).continuousOn.comp_continuous (by fun_prop)
        fun t ↦ ⟨hstrip ⟨by simp, by simp [hbc.le]⟩, fun hmem ↦ by
          have h1 := (hS _ (Finset.mem_coe.mp hmem)).1; simp at h1⟩
    refine (hb_int.norm.mul_const (x ^ b)).mono'
      hG_cont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    have hnum : ‖(x : ℂ) ^ ((b : ℂ) + (t : ℂ) * Complex.I)‖ = x ^ b := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
    simp [G, hnum]
  have hG_c_int : Integrable (fun t : ℝ ↦ G ((c : ℂ) + (t : ℂ) * Complex.I)) :=
    (integrable_LSeries_mul_cpow_div_rieszDenom hr hc hx hu).congr (.of_forall fun t ↦ by
      dsimp [G]; rw [hF_eq t, div_mul_eq_mul_div]; simp only [← rieszDenom_def])
  have hG_bot : Tendsto (fun T : ℝ ↦ ∫ σ in b..c, G ((σ : ℂ) + (-T : ℝ) * Complex.I))
      atTop (𝓝 0) := by
    simpa [G] using horizontal_mul_cpow_tendsto hbc hM0 hMr hCD hT₀ hx hF_bound (-1) (by norm_num)
  have hG_top : Tendsto (fun T : ℝ ↦ ∫ σ in b..c, G ((σ : ℂ) + (T : ℝ) * Complex.I))
      atTop (𝓝 0) := by
    simpa [G] using horizontal_mul_cpow_tendsto hbc hM0 hMr hCD hT₀ hx hF_bound 1 (by norm_num)
  have hshift := vertical_shift_eq_sum_residue hbc hT₀ hU hstrip hS
    (hF_diff.mul hcpow_diff.differentiableOn)
    hG_b_int hG_c_int hG_bot hG_top
  have hinv' : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, u n * (((1 - (n : ℝ) / x) ^ r : ℝ) : ℂ)) =
      ((r.factorial : ℂ) / (2 * Real.pi : ℝ)) * ∫ t : ℝ, G ((c : ℂ) + (t : ℂ) * Complex.I) := by
    rw [perronRiesz_inversion hr hc hx hu]; congr 1
    exact integral_congr_ae (.of_forall fun t ↦ by
      dsimp [G]; rw [hF_eq t, div_mul_eq_mul_div]; simp only [← rieszDenom_def])
  have hdiff_eq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, u n * (((1 - (n : ℝ) / x) ^ r : ℝ) : ℂ)) -
        (r.factorial : ℂ) * ∑ ρ ∈ S, TauCeti.Contour.residue G ρ =
      ((r.factorial : ℂ) / (2 * Real.pi : ℝ)) * ∫ t : ℝ, G ((b : ℂ) + (t : ℂ) * Complex.I) := by
    rw [hinv']
    have hmul := congrArg (fun ξ : ℂ ↦ ((r.factorial : ℂ) / (2 * Real.pi : ℝ)) * ξ) hshift
    have hpi_eq : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [mul_sub, ← mul_assoc, hpi_eq,
      div_mul_cancel₀ _ (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero)] at hmul
    linear_combination hmul
  have hpref_norm : ‖((r.factorial : ℂ) / (2 * Real.pi : ℝ))‖ =
      (r.factorial : ℝ) / (2 * Real.pi) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hint_norm : ‖∫ t : ℝ, G ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_line * x ^ b := by
    have hpt : ∀ t : ℝ, ‖G ((b : ℂ) + (t : ℂ) * Complex.I)‖ =
        ‖F ((b : ℂ) + (t : ℂ) * Complex.I)‖ * x ^ b := fun t ↦ by
      have hnum : ‖(x : ℂ) ^ ((b : ℂ) + (t : ℂ) * Complex.I)‖ = x ^ b := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
      simp [G, hnum]
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans_eq
      (by simp_rw [hpt]; exact MeasureTheory.integral_mul_const _ _)
  rw [hdiff_eq, norm_mul, hpref_norm]
  calc ((r.factorial : ℝ) / (2 * Real.pi)) * ‖∫ t : ℝ, G ((b : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ((r.factorial : ℝ) / (2 * Real.pi)) * (C_line * x ^ b) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ ≤ C_err * x ^ b := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp [C_err]; linarith)
          (Real.rpow_pos_of_pos hx b).le

/-- **Perron–Riesz contour shift estimate for a meromorphic numerator.** Specialization of
`LSeries.exists_perronRiesz_shift_bound` to $F(s) = D(s) / \mathrm{rieszDenom}\, r\, s$,
assuming every nonpositive integer $-j \ge b$ ($0 \le j \le r$) is included in the polar set
$S$. -/
theorem exists_perronRiesz_shift_bound_of_meromorphic {r : ℕ} (hr : 1 ≤ r)
    {b c M C_D T₀ : ℝ} (hc : 0 < c) (hbc : b < c) (hM0 : 0 ≤ M) (hMr : M < (r : ℝ))
    (hCD : 0 ≤ C_D) (hT₀ : 1 ≤ T₀) {u : ℕ → ℂ} (hu : LSeriesSummable u c)
    {D : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ}
    (hU : IsOpen U) (hstrip : {s : ℂ | b ≤ s.re ∧ s.re ≤ c} ⊆ U)
    (hS : ∀ ρ ∈ S, b < ρ.re ∧ ρ.re < c ∧ |ρ.im| < T₀)
    (hD_diff : DifferentiableOn ℂ D (U \ (S : Set ℂ)))
    (hD_mero : ∀ ρ ∈ S, MeromorphicAt D ρ)
    (hS_poles : ∀ j ≤ r, b ≤ -(j : ℝ) → (-(j : ℂ)) ∈ S)
    (hD_eq : ∀ t : ℝ, D ((c : ℂ) + (t : ℂ) * Complex.I) =
      LSeries u ((c : ℂ) + (t : ℂ) * Complex.I))
    (hD_bound : ∀ σ t : ℝ, b ≤ σ → σ ≤ c → T₀ ≤ |t| →
      ‖D ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_D * (1 + |t|) ^ M) :
    ∃ C_err > 0, ∀ x : ℝ, 0 < x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, u n * (((1 - (n : ℝ) / x) ^ r : ℝ) : ℂ)) -
          (r.factorial : ℂ) * ∑ ρ ∈ S,
            TauCeti.Contour.residue (fun s ↦ (D s / rieszDenom r s) * (x : ℂ) ^ s) ρ‖ ≤
        C_err * x ^ b := by
  let S_extra : Finset ℂ :=
    ((Finset.range (r + 1)).image (fun j : ℕ ↦ -(j : ℂ))).filter (fun z ↦ z ∉ S)
  let U' : Set ℂ := U \ (S_extra : Set ℂ)
  have hstrip' : {s : ℂ | b ≤ s.re ∧ s.re ≤ c} ⊆ U' := fun s hs ↦ by
    refine ⟨hstrip hs, fun hs_ex ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hs_ex
    obtain ⟨⟨j, hj, rfl⟩, hjS⟩ := hs_ex
    exact hjS (hS_poles j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (by simpa using hs.1))
  have hF_diff : DifferentiableOn ℂ (fun s ↦ D s / rieszDenom r s) (U' \ (S : Set ℂ)) := by
    intro s hs
    have hD_at : DifferentiableAt ℂ D s :=
      hD_diff.differentiableAt ((hU.sdiff S.finite_toSet.isClosed).mem_nhds ⟨hs.1.1, hs.2⟩)
    have hden_ne : rieszDenom r s ≠ 0 := by
      rw [ne_eq, rieszDenom_eq_zero_iff]
      rintro ⟨j, hj, rfl⟩
      exact hs.1.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj), rfl⟩, hs.2⟩))
    exact (hD_at.div (differentiable_rieszDenom r s) hden_ne).differentiableWithinAt
  have hF_bound : ∀ σ t : ℝ, b ≤ σ → σ ≤ c → T₀ ≤ |t| →
      ‖(D ((σ : ℂ) + (t : ℂ) * Complex.I) / rieszDenom r ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        rieszDenom r ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_D * (1 + |t|) ^ M := by
    intro σ t hσ1 hσ2 ht
    have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at ht; linarith
    rw [div_mul_cancel₀ _ (rieszDenom_ne_zero_of_im_ne_zero (by simpa using ht_ne))]
    exact hD_bound σ t hσ1 hσ2 ht
  exact exists_perronRiesz_shift_bound hr hc hbc hM0 hMr hCD hT₀ hu
    (hU.sdiff S_extra.finite_toSet.isClosed) hstrip' hS hF_diff
    (fun ρ hρ ↦ (hD_mero ρ hρ).div (analyticAt_rieszDenom r ρ).meromorphicAt)
    (fun t ↦ by rw [hD_eq t]) hF_bound

/-! ### Concrete standard-axiom witnesses -/

/-- Exact evaluation of `LSeries.rieszKernel 1 1 2` as $1 / 2$. -/
theorem rieszKernel_one_one_two : rieszKernel 1 1 2 = (1 / 2 : ℂ) := by
  rw [rieszKernel_eq le_rfl zero_lt_one (by norm_num)]
  norm_num

/-- Residue evaluation at $s = 0$ for the order-$1$ Riesz kernel integrand $x^s / (s(s + 1))$. -/
theorem residue_one_div_rieszDenom_one_mul_cpow {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (fun s : ℂ ↦ (1 / rieszDenom 1 s) * (x : ℂ) ^ s) 0 = 1 := by
  have hnum : AnalyticAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) 0 :=
    (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).analyticAt 0
  have hg_an : AnalyticAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ s / (s + 1)) 0 :=
    hnum.div (by fun_prop) (by norm_num)
  have hfun_eq : (fun s : ℂ ↦ (1 / rieszDenom 1 s) * (x : ℂ) ^ s) =
      fun s : ℂ ↦ ((x : ℂ) ^ s / (s + 1)) / (s - 0) ^ (0 + 1) := by
    ext s
    have hden : rieszDenom 1 s = s * (s + 1) := by
      rw [rieszDenom_succ, rieszDenom_zero]; push_cast; ring
    rw [hden, sub_zero, pow_one]; field_simp
  rw [hfun_eq, TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_an 0]
  simp

/-- Concrete witness for `LSeries.exists_perronRiesz_shift_bound` on the Dirac series
$u(n) = \mathbf{1}_{n = 1}$ with $r = 1$, $c = 1$, $b = -1/2$, and $S = \{0\}$. -/
theorem exists_perronRiesz_shift_bound_diracOne :
    ∃ C_err > 0, ∀ x : ℝ, 0 < x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (if n = 1 then (1 : ℂ) else 0) * (((1 - (n : ℝ) / x) ^ 1 : ℝ) : ℂ)) -
          ((1 : ℕ).factorial : ℂ) * ∑ ρ ∈ ({0} : Finset ℂ),
            TauCeti.Contour.residue (fun s ↦ (1 / rieszDenom 1 s) * (x : ℂ) ^ s) ρ‖ ≤
        C_err * x ^ (-1 / 2 : ℝ) := by
  let u : ℕ → ℂ := fun n ↦ if n = 1 then 1 else 0
  have hu : LSeriesSummable u (1 : ℂ) :=
    summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
      simp [_root_.LSeries.term, u, show n ≠ 1 by simpa using hn]
  have hL_eq : ∀ s : ℂ, LSeries u s = 1 := fun s ↦ by
    have hterm_eq : ∀ n : ℕ, _root_.LSeries.term u s n = if n = 1 then 1 else 0 := fun n ↦ by
      rcases eq_or_ne n 1 with rfl | hn <;> simp [_root_.LSeries.term, u, *]
    rw [LSeries, tsum_congr hterm_eq, tsum_ite_eq]
  have hF_diff : DifferentiableOn ℂ (fun s : ℂ ↦ 1 / rieszDenom 1 s)
      ({s : ℂ | -1 < s.re} \ (({0} : Finset ℂ) : Set ℂ)) := by
    intro s hs
    have hs0 : s ≠ 0 := by simpa using hs.2
    have hs1 : s + 1 ≠ 0 := fun h ↦ by
      have hre : s.re = -1 := by have := congrArg Complex.re h; simp at this; linarith
      have hsU : -1 < s.re := hs.1
      linarith
    have hden_ne : rieszDenom 1 s ≠ 0 := by
      rw [rieszDenom_succ, rieszDenom_zero]; push_cast; exact mul_ne_zero hs0 hs1
    exact ((differentiable_const (1 : ℂ) s).div (differentiable_rieszDenom 1 s)
      hden_ne).differentiableWithinAt
  have hF_bound : ∀ σ t : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 1 → 1 ≤ |t| →
      ‖(1 / rieszDenom 1 ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        rieszDenom 1 ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 * (1 + |t|) ^ (0 : ℝ) := by
    intro σ t _ _ ht
    have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at ht; linarith
    rw [one_div_mul_cancel (rieszDenom_ne_zero_of_im_ne_zero (by simpa using ht_ne)), norm_one]
    norm_num
  exact exists_perronRiesz_shift_bound le_rfl zero_lt_one (by norm_num) le_rfl (by norm_num)
    zero_le_one le_rfl hu (isOpen_lt continuous_const Complex.continuous_re)
    (fun s hs ↦ by change -1 < s.re; linarith [hs.1])
    (fun ρ hρ ↦ by rw [Finset.mem_singleton] at hρ; subst hρ; norm_num)
    hF_diff (fun ρ _ ↦
      (analyticAt_const (v := (1 : ℂ))).meromorphicAt.div (analyticAt_rieszDenom 1 ρ).meromorphicAt)
    (fun t ↦ by rw [hL_eq]) hF_bound

end LSeries
