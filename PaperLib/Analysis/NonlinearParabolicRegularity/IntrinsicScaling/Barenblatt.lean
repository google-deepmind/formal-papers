module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Porous-Medium Scaling Exponents and Barenblatt–Pattle Profiles

This module defines the anomalous porous-medium scaling exponents $\alpha_{n, m}$, $\beta_{n, m}$,
quadratic profile coefficient $\kappa_{n, m}$, free-boundary interface radius $R_{n, m, A}(t)$,
Barenblatt–Pattle self-similar fundamental profile $B_{m, A}(t, x)$, and Darcy pressure
$v_{m, A}(t, x)$ on a real inner product space $E$, and establishes their scaling identities,
algebraic constitutive relation $v = \frac{m}{m - 1} B^{m - 1}$, self-similar invariance, finite
propagation speed, positivity ball characterization, topological support, and spatial continuity.

## Main declarations

* `TauCeti.PDE.porousMediumAlpha`, `TauCeti.PDE.porousMediumBeta`, `TauCeti.PDE.porousMediumKappa`,
  `TauCeti.PDE.barenblattRadius`: totalized-safe anomalous porous-medium scaling exponents,
  quadratic profile coefficient, and free-boundary interface radius.
* `TauCeti.PDE.porousMediumAlpha_pos`, `TauCeti.PDE.porousMediumAlpha_finrank_pos`,
  `TauCeti.PDE.porousMediumBeta_pos`, `TauCeti.PDE.porousMediumKappa_pos`,
  `TauCeti.PDE.porousMediumAlpha_eq_mul_beta`,
  `TauCeti.PDE.sub_one_mul_porousMediumAlpha_add_two_mul_beta_of_one_lt`: positivity and
  dimensional scaling identities for the porous-medium exponents.
* `TauCeti.PDE.barenblattProfile`, `TauCeti.PDE.barenblattPressure`,
  `TauCeti.PDE.barenblattPressure_eq_mul_rpow`: the Barenblatt–Pattle profile and Darcy pressure
  on a real inner product space $E$, linked by $v = \frac{m}{m - 1} B^{m - 1}$.
* `TauCeti.PDE.barenblattProfile_mul_smul`, `TauCeti.PDE.barenblattProfile_nonneg`,
  `TauCeti.PDE.sub_porousMediumKappa_mul_norm_sq_pos_iff`,
  `TauCeti.PDE.barenblattProfile_pos_iff`, `TauCeti.PDE.barenblattProfile_zero_pos`,
  `TauCeti.PDE.exists_barenblattProfile_eq_zero`, `TauCeti.PDE.support_barenblattProfile`,
  `TauCeti.PDE.tsupport_barenblattProfile`, `TauCeti.PDE.continuous_barenblattProfile`:
  self-similar scaling, positivity ball characterization, non-vacuity and compact-support
  witnesses, closed-ball topological support, and spatial continuity.

## References

* Menahem Krief, Ryan G. McClarren, *A unified theory of the self-similar supersonic Marshak
  wave problem*, arXiv:2405.04981 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Metric

/-! ### Porous-medium scaling exponents and free-boundary radius -/

/-- The anomalous porous-medium mass-decay exponent $\alpha_{n, m} = \frac{n}{n(m - 1) + 2}$,
guarded by $0$ when the denominator $n(m - 1) + 2$ vanishes. -/
def porousMediumAlpha (n : ℕ) (m : ℝ) : ℝ :=
  if (n : ℝ) * (m - 1) + 2 = 0 then 0 else (n : ℝ) / ((n : ℝ) * (m - 1) + 2)

/-- Definitional unfolding of `porousMediumAlpha`. -/
theorem porousMediumAlpha_def (n : ℕ) (m : ℝ) :
    porousMediumAlpha n m =
      if (n : ℝ) * (m - 1) + 2 = 0 then 0 else (n : ℝ) / ((n : ℝ) * (m - 1) + 2) := by rfl

/-- Evaluation of `porousMediumAlpha` when the denominator $n(m - 1) + 2$ is nonzero. -/
theorem porousMediumAlpha_of_ne_zero {n : ℕ} {m : ℝ} (h : (n : ℝ) * (m - 1) + 2 ≠ 0) :
    porousMediumAlpha n m = (n : ℝ) / ((n : ℝ) * (m - 1) + 2) := by
  simp [porousMediumAlpha, h]

/-- In dimension $0$, the porous-medium mass-decay exponent $\alpha_{0, m}$ vanishes. -/
@[simp, grind =]
theorem porousMediumAlpha_zero_dim (m : ℝ) : porousMediumAlpha 0 m = 0 := by
  simp [porousMediumAlpha]

/-- The anomalous porous-medium spatial spreading exponent
$\beta_{n, m} = \frac{1}{n(m - 1) + 2}$, guarded by $0$ when $n(m - 1) + 2 = 0$. -/
def porousMediumBeta (n : ℕ) (m : ℝ) : ℝ :=
  if (n : ℝ) * (m - 1) + 2 = 0 then 0 else 1 / ((n : ℝ) * (m - 1) + 2)

/-- Definitional unfolding of `porousMediumBeta`. -/
theorem porousMediumBeta_def (n : ℕ) (m : ℝ) :
    porousMediumBeta n m =
      if (n : ℝ) * (m - 1) + 2 = 0 then 0 else 1 / ((n : ℝ) * (m - 1) + 2) := by rfl

/-- Evaluation of `porousMediumBeta` when the denominator $n(m - 1) + 2$ is nonzero. -/
theorem porousMediumBeta_of_ne_zero {n : ℕ} {m : ℝ} (h : (n : ℝ) * (m - 1) + 2 ≠ 0) :
    porousMediumBeta n m = 1 / ((n : ℝ) * (m - 1) + 2) := by
  simp [porousMediumBeta, h]

/-- In dimension $0$, the porous-medium spatial spreading exponent $\beta_{0, m}$ equals $1/2$. -/
@[simp, grind =]
theorem porousMediumBeta_zero_dim (m : ℝ) : porousMediumBeta 0 m = 2⁻¹ := by
  norm_num [porousMediumBeta]

/-- The porous-medium quadratic profile coefficient
$\kappa_{n, m} = \frac{m - 1}{2 m (n(m - 1) + 2)}$, guarded by $0$ when $m = 0$ or
$n(m - 1) + 2 = 0$. -/
def porousMediumKappa (n : ℕ) (m : ℝ) : ℝ :=
  if m = 0 ∨ (n : ℝ) * (m - 1) + 2 = 0 then 0
  else (m - 1) / (2 * m * ((n : ℝ) * (m - 1) + 2))

/-- Definitional unfolding of `porousMediumKappa`. -/
theorem porousMediumKappa_def (n : ℕ) (m : ℝ) :
    porousMediumKappa n m =
      if m = 0 ∨ (n : ℝ) * (m - 1) + 2 = 0 then 0
      else (m - 1) / (2 * m * ((n : ℝ) * (m - 1) + 2)) := by rfl

/-- Evaluation of `porousMediumKappa` when $m \ne 0$ and $n(m - 1) + 2 \ne 0$. -/
theorem porousMediumKappa_of_ne_zero {n : ℕ} {m : ℝ} (hm : m ≠ 0)
    (h : (n : ℝ) * (m - 1) + 2 ≠ 0) :
    porousMediumKappa n m = (m - 1) / (2 * m * ((n : ℝ) * (m - 1) + 2)) := by
  simp [porousMediumKappa, hm, h]

/-- Guarded value of `porousMediumKappa` at $m = 0$. -/
@[simp, grind =]
theorem porousMediumKappa_zero_right (n : ℕ) : porousMediumKappa n 0 = 0 := by
  simp [porousMediumKappa]

/-- At the linear heat-equation exponent $m = 1$, the quadratic profile coefficient vanishes. -/
@[simp, grind =]
theorem porousMediumKappa_one (n : ℕ) : porousMediumKappa n 1 = 0 := by
  simp [porousMediumKappa]

private lemma denom_pos_of_one_lt (n : ℕ) {m : ℝ} (hm : 1 < m) :
    0 < (n : ℝ) * (m - 1) + 2 := by
  have hn : 0 ≤ (n : ℝ) * (m - 1) := mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr hm).le
  linarith

/-- For $n \ge 1$ and $m > 1$, the porous-medium mass-decay exponent $\alpha_{n, m}$ is strictly
positive. -/
theorem porousMediumAlpha_pos {n : ℕ} {m : ℝ} (hn : 1 ≤ n) (hm : 1 < m) :
    0 < porousMediumAlpha n m := by
  have hd : 0 < (n : ℝ) * (m - 1) + 2 := denom_pos_of_one_lt n hm
  rw [porousMediumAlpha_of_ne_zero hd.ne']
  exact div_pos (by exact_mod_cast hn) hd

/-- For $m > 1$, the porous-medium spatial spreading exponent $\beta_{n, m}$ is strictly
positive. -/
theorem porousMediumBeta_pos (n : ℕ) {m : ℝ} (hm : 1 < m) :
    0 < porousMediumBeta n m := by
  have hd : 0 < (n : ℝ) * (m - 1) + 2 := denom_pos_of_one_lt n hm
  rw [porousMediumBeta_of_ne_zero hd.ne']
  exact div_pos zero_lt_one hd

/-- For $m > 1$, the porous-medium quadratic profile coefficient $\kappa_{n, m}$ is strictly
positive. -/
theorem porousMediumKappa_pos (n : ℕ) {m : ℝ} (hm : 1 < m) :
    0 < porousMediumKappa n m := by
  have hd : 0 < (n : ℝ) * (m - 1) + 2 := denom_pos_of_one_lt n hm
  have hm0 : 0 < m := zero_lt_one.trans hm
  rw [porousMediumKappa_of_ne_zero hm0.ne' hd.ne']
  exact div_pos (sub_pos.mpr hm) (by positivity)

/-- The anomalous porous-medium scaling exponents satisfy $\alpha_{n, m} = n \beta_{n, m}$. -/
theorem porousMediumAlpha_eq_mul_beta (n : ℕ) (m : ℝ) :
    porousMediumAlpha n m = (n : ℝ) * porousMediumBeta n m := by
  by_cases h : (n : ℝ) * (m - 1) + 2 = 0
  · simp [porousMediumAlpha, porousMediumBeta, h]
  · rw [porousMediumAlpha_of_ne_zero h, porousMediumBeta_of_ne_zero h]; ring

/-- Whenever $n(m - 1) + 2 \ne 0$, the porous-medium scaling exponents satisfy the fundamental
partition identity $(m - 1) \alpha_{n, m} + 2 \beta_{n, m} = 1$. -/
theorem sub_one_mul_porousMediumAlpha_add_two_mul_beta {n : ℕ} {m : ℝ}
    (h : (n : ℝ) * (m - 1) + 2 ≠ 0) :
    (m - 1) * porousMediumAlpha n m + 2 * porousMediumBeta n m = 1 := by
  rw [porousMediumAlpha_of_ne_zero h, porousMediumBeta_of_ne_zero h, ← mul_div_assoc,
    ← mul_div_assoc, mul_one, ← add_div, mul_comm (m - 1), div_self h]

/-- For $m > 1$, the porous-medium scaling exponents satisfy
$(m - 1) \alpha_{n, m} + 2 \beta_{n, m} = 1$. -/
theorem sub_one_mul_porousMediumAlpha_add_two_mul_beta_of_one_lt (n : ℕ) {m : ℝ} (hm : 1 < m) :
    (m - 1) * porousMediumAlpha n m + 2 * porousMediumBeta n m = 1 :=
  sub_one_mul_porousMediumAlpha_add_two_mul_beta (denom_pos_of_one_lt n hm).ne'

/-- The free-boundary interface radius
$R_{n, m, A}(t) = \sqrt{A / \kappa_{n, m}} \, t^{\beta_{n, m}}$ of the Barenblatt profile for
$m > 1$, $A > 0$, and $t > 0$, guarded by $0$ outside the physical regime. -/
def barenblattRadius (n : ℕ) (m A t : ℝ) : ℝ :=
  if 1 < m ∧ 0 < A ∧ 0 < t then
    Real.sqrt (A / porousMediumKappa n m) * t ^ porousMediumBeta n m
  else 0

/-- Definitional unfolding of `barenblattRadius`. -/
theorem barenblattRadius_def (n : ℕ) (m A t : ℝ) :
    barenblattRadius n m A t =
      if 1 < m ∧ 0 < A ∧ 0 < t then
        Real.sqrt (A / porousMediumKappa n m) * t ^ porousMediumBeta n m
      else 0 := by rfl

/-- Evaluation of `barenblattRadius` in the physical porous-medium regime $m > 1$, $A > 0$,
$t > 0$. -/
@[simp, grind =]
theorem barenblattRadius_of_pos (n : ℕ) {m A t : ℝ} (hm : 1 < m) (hA : 0 < A) (ht : 0 < t) :
    barenblattRadius n m A t =
      Real.sqrt (A / porousMediumKappa n m) * t ^ porousMediumBeta n m := by
  simp [barenblattRadius, hm, hA, ht]

/-- Guarded vanishing of `barenblattRadius` for nonpositive times $t \le 0$. -/
@[simp, grind =]
theorem barenblattRadius_of_nonpos (n : ℕ) (m A : ℝ) {t : ℝ} (ht : t ≤ 0) :
    barenblattRadius n m A t = 0 := by
  simp [barenblattRadius, not_lt.mpr ht]

/-- Guarded vanishing of `barenblattRadius` at initial time $t = 0$. -/
theorem barenblattRadius_zero_time (n : ℕ) (m A : ℝ) : barenblattRadius n m A 0 = 0 :=
  barenblattRadius_of_nonpos n m A le_rfl

/-- The Barenblatt free-boundary radius is nonnegative for all parameters. -/
theorem barenblattRadius_nonneg (n : ℕ) (m A t : ℝ) : 0 ≤ barenblattRadius n m A t := by
  by_cases h : 1 < m ∧ 0 < A ∧ 0 < t
  · rw [barenblattRadius_of_pos n h.1 h.2.1 h.2.2]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h.2.2.le _)
  · simp [barenblattRadius, h]

/-- In the porous-medium regime $m > 1$, $A > 0$, $t > 0$, the free-boundary radius
$R_{n, m, A}(t)$ is strictly positive. -/
theorem barenblattRadius_pos (n : ℕ) {m A t : ℝ} (hm : 1 < m) (hA : 0 < A) (ht : 0 < t) :
    0 < barenblattRadius n m A t := by
  rw [barenblattRadius_of_pos n hm hA ht]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hA (porousMediumKappa_pos n hm)))
    (Real.rpow_pos_of_pos ht _)

/-! ### Barenblatt profile, Darcy pressure, and support -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Barenblatt–Pattle self-similar profile $B_{m, A}(t, x)$ on a real inner product space $E$,
defined for finite-dimensional $E$ ($n = \mathrm{finrank}_{\mathbb{R}} E$) and $t > 0$ by
$t^{-\alpha_{n, m}} \max(A - \kappa_{n, m} \|x\|^2 t^{-2\beta_{n, m}}, 0)^{1 / (m - 1)}$, and
guarded by $0$ when $t \le 0$ or $E$ is infinite-dimensional. -/
def barenblattProfile (m A t : ℝ) (x : E) : ℝ :=
  have := Classical.propDecidable (FiniteDimensional ℝ E ∧ 0 < t)
  if FiniteDimensional ℝ E ∧ 0 < t then
    t ^ (-porousMediumAlpha (Module.finrank ℝ E) m) *
      max (A - porousMediumKappa (Module.finrank ℝ E) m * ‖x‖ ^ 2 *
        t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m))) 0 ^ (1 / (m - 1))
  else 0

/-- Definitional unfolding of `barenblattProfile`. -/
theorem barenblattProfile_def (m A t : ℝ) (x : E) :
    barenblattProfile m A t x =
      (have := Classical.propDecidable (FiniteDimensional ℝ E ∧ 0 < t)
      if FiniteDimensional ℝ E ∧ 0 < t then
        t ^ (-porousMediumAlpha (Module.finrank ℝ E) m) *
          max (A - porousMediumKappa (Module.finrank ℝ E) m * ‖x‖ ^ 2 *
            t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m))) 0 ^ (1 / (m - 1))
      else 0) := by rfl

/-- Guarded vanishing of `barenblattProfile` for nonpositive times $t \le 0$. -/
@[simp, grind =]
theorem barenblattProfile_of_nonpos (m A : ℝ) {t : ℝ} (ht : t ≤ 0) (x : E) :
    barenblattProfile m A t x = 0 := by
  simp [barenblattProfile, not_lt.mpr ht]

/-- Guarded vanishing of `barenblattProfile` at initial time $t = 0$. -/
theorem barenblattProfile_zero_time (m A : ℝ) (x : E) : barenblattProfile m A 0 x = 0 :=
  barenblattProfile_of_nonpos m A le_rfl x

/-- Guarded vanishing of `barenblattProfile` on infinite-dimensional spaces. -/
@[simp, grind =]
theorem barenblattProfile_of_not_finiteDimensional (hE : ¬ FiniteDimensional ℝ E)
    (m A t : ℝ) (x : E) :
    barenblattProfile m A t x = 0 := by
  simp [barenblattProfile, hE]

/-- The Barenblatt profile is everywhere nonnegative. -/
theorem barenblattProfile_nonneg (m A t : ℝ) (x : E) : 0 ≤ barenblattProfile m A t x := by
  classical
  by_cases h : FiniteDimensional ℝ E ∧ 0 < t
  · simp only [barenblattProfile, h]
    exact mul_nonneg (Real.rpow_nonneg h.2.le _) (Real.rpow_nonneg (le_max_right _ _) _)
  · simp [barenblattProfile, h]

/-- The Darcy pressure $v_{m, A}(t, x)$ associated with the Barenblatt profile on a real inner
product space $E$, defined for finite-dimensional $E$ ($n = \mathrm{finrank}_{\mathbb{R}} E$) and
$t > 0$ by $\frac{m}{m - 1} t^{-(m - 1) \alpha_{n, m}}
\max(A - \kappa_{n, m} \|x\|^2 t^{-2\beta_{n, m}}, 0)$, and guarded by $0$ when $t \le 0$ or $E$
is infinite-dimensional. -/
def barenblattPressure (m A t : ℝ) (x : E) : ℝ :=
  have := Classical.propDecidable (FiniteDimensional ℝ E ∧ 0 < t)
  if FiniteDimensional ℝ E ∧ 0 < t then
    m / (m - 1) * t ^ (-(m - 1) * porousMediumAlpha (Module.finrank ℝ E) m) *
      max (A - porousMediumKappa (Module.finrank ℝ E) m * ‖x‖ ^ 2 *
        t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m))) 0
  else 0

/-- Definitional unfolding of `barenblattPressure`. -/
theorem barenblattPressure_def (m A t : ℝ) (x : E) :
    barenblattPressure m A t x =
      (have := Classical.propDecidable (FiniteDimensional ℝ E ∧ 0 < t)
      if FiniteDimensional ℝ E ∧ 0 < t then
        m / (m - 1) * t ^ (-(m - 1) * porousMediumAlpha (Module.finrank ℝ E) m) *
          max (A - porousMediumKappa (Module.finrank ℝ E) m * ‖x‖ ^ 2 *
            t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m))) 0
      else 0) := by rfl

/-- Guarded vanishing of `barenblattPressure` for nonpositive times $t \le 0$. -/
@[simp, grind =]
theorem barenblattPressure_of_nonpos (m A : ℝ) {t : ℝ} (ht : t ≤ 0) (x : E) :
    barenblattPressure m A t x = 0 := by
  simp [barenblattPressure, not_lt.mpr ht]

/-- Guarded vanishing of `barenblattPressure` at initial time $t = 0$. -/
theorem barenblattPressure_zero_time (m A : ℝ) (x : E) : barenblattPressure m A 0 x = 0 :=
  barenblattPressure_of_nonpos m A le_rfl x

/-- Guarded vanishing of `barenblattPressure` on infinite-dimensional spaces. -/
@[simp, grind =]
theorem barenblattPressure_of_not_finiteDimensional (hE : ¬ FiniteDimensional ℝ E)
    (m A t : ℝ) (x : E) :
    barenblattPressure m A t x = 0 := by
  simp [barenblattPressure, hE]

/-- For $m > 1$, $A > 0$, and $t > 0$, the quadratic core
$A - \kappa_{n, m} \|x\|^2 t^{-2\beta_{n, m}}$ of the Barenblatt profile is strictly positive if
and only if $\|x\| < R_{n, m, A}(t)$. -/
theorem sub_porousMediumKappa_mul_norm_sq_pos_iff {m A t : ℝ} (hm : 1 < m) (hA : 0 < A)
    (ht : 0 < t) (x : E) :
    0 < A - porousMediumKappa (Module.finrank ℝ E) m * ‖x‖ ^ 2 *
        t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m)) ↔
      ‖x‖ < barenblattRadius (Module.finrank ℝ E) m A t := by
  set n := Module.finrank ℝ E
  set β := porousMediumBeta n m
  set κ := porousMediumKappa n m
  have hκ : 0 < κ := porousMediumKappa_pos n hm
  have ht2 : 0 < t ^ (2 * β) := Real.rpow_pos_of_pos ht (2 * β)
  have htn2 : 0 < t ^ (-(2 * β)) := Real.rpow_pos_of_pos ht (-(2 * β))
  have ht_inv : t ^ (2 * β) * t ^ (-(2 * β)) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  have hR_pos : 0 < barenblattRadius n m A t := barenblattRadius_pos n hm hA ht
  have hR_sq : barenblattRadius n m A t ^ 2 = A / κ * t ^ (2 * β) := by
    rw [barenblattRadius_of_pos n hm hA ht, mul_pow, Real.sq_sqrt (div_nonneg hA.le hκ.le),
      ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    dsimp only [β, κ]; ring_nf
  constructor
  · intro hpos
    have h2 : κ * ‖x‖ ^ 2 < A * t ^ (2 * β) := by
      calc κ * ‖x‖ ^ 2 = κ * ‖x‖ ^ 2 * (t ^ (2 * β) * t ^ (-(2 * β))) := by rw [ht_inv, mul_one]
        _ = (κ * ‖x‖ ^ 2 * t ^ (-(2 * β))) * t ^ (2 * β) := by ring
        _ < A * t ^ (2 * β) := mul_lt_mul_of_pos_right (by linarith) ht2
    have hlt_sq : ‖x‖ ^ 2 < barenblattRadius n m A t ^ 2 := by
      rw [hR_sq, div_mul_eq_mul_div, lt_div_iff₀ hκ]; linarith
    nlinarith [norm_nonneg x]
  · intro hlt
    have hlt_sq : ‖x‖ ^ 2 < A / κ * t ^ (2 * β) := by
      rw [← hR_sq]; exact sq_lt_sq' (by linarith [norm_nonneg x]) hlt
    have hmul := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt_sq htn2) hκ
    have hrhs : κ * (A / κ * t ^ (2 * β) * t ^ (-(2 * β))) = A := by
      rw [mul_assoc (A / κ), ht_inv, mul_one, mul_div_cancel₀ _ hκ.ne']
    linarith

variable [FiniteDimensional ℝ E]

/-- On a nontrivial finite-dimensional real inner product space $E$, the anomalous porous-medium
mass-decay exponent $\alpha_{\dim E, m}$ is strictly positive for $m > 1$. -/
theorem porousMediumAlpha_finrank_pos [Nontrivial E] {m : ℝ} (hm : 1 < m) :
    0 < porousMediumAlpha (Module.finrank ℝ E) m :=
  porousMediumAlpha_pos (Nat.succ_le_of_lt Module.finrank_pos) hm

/-- Evaluation of `barenblattProfile` on a finite-dimensional real inner product space for
$t > 0$. -/
@[simp, grind =]
theorem barenblattProfile_of_pos (m A : ℝ) {t : ℝ} (ht : 0 < t) (x : E) :
    barenblattProfile m A t x =
      t ^ (-porousMediumAlpha (Module.finrank ℝ E) m) *
        max (A - porousMediumKappa (Module.finrank ℝ E) m * ‖x‖ ^ 2 *
          t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m))) 0 ^ (1 / (m - 1)) := by
  simp [barenblattProfile, ht, ‹FiniteDimensional ℝ E›]

/-- Evaluation of `barenblattPressure` on a finite-dimensional real inner product space for
$t > 0$. -/
@[simp, grind =]
theorem barenblattPressure_of_pos (m A : ℝ) {t : ℝ} (ht : 0 < t) (x : E) :
    barenblattPressure m A t x =
      m / (m - 1) * t ^ (-(m - 1) * porousMediumAlpha (Module.finrank ℝ E) m) *
        max (A - porousMediumKappa (Module.finrank ℝ E) m * ‖x‖ ^ 2 *
          t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m))) 0 := by
  simp [barenblattPressure, ht, ‹FiniteDimensional ℝ E›]

/-- For $m > 1$ and $t > 0$, the Darcy pressure satisfies the algebraic constitutive relation
$v_{m, A}(t, x) = \frac{m}{m - 1} B_{m, A}(t, x)^{m - 1}$. -/
theorem barenblattPressure_eq_mul_rpow {m : ℝ} (hm : 1 < m) (A : ℝ) {t : ℝ} (ht : 0 < t)
    (x : E) :
    barenblattPressure m A t x = m / (m - 1) * barenblattProfile m A t x ^ (m - 1) := by
  rw [barenblattPressure_of_pos m A ht x, barenblattProfile_of_pos m A ht x]
  set M := max (A - porousMediumKappa (Module.finrank ℝ E) m * ‖x‖ ^ 2 *
    t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m))) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hM _), ← Real.rpow_mul ht.le,
    ← Real.rpow_mul hM, one_div_mul_cancel hm1, Real.rpow_one]
  ring_nf

/-! ### Self-similarity, positivity ball, and topological support -/

/-- Exact self-similar scaling of the Barenblatt profile: for $\lambda > 0$ and $t > 0$,
$B_{m, A}(\lambda t, \lambda^{\beta_{n, m}} x) = \lambda^{-\alpha_{n, m}} B_{m, A}(t, x)$. -/
theorem barenblattProfile_mul_smul (m A : ℝ) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) (x : E) :
    barenblattProfile m A (lam * t)
        (lam ^ porousMediumBeta (Module.finrank ℝ E) m • x) =
      lam ^ (-porousMediumAlpha (Module.finrank ℝ E) m) * barenblattProfile m A t x := by
  rw [barenblattProfile_of_pos m A (mul_pos hlam ht), barenblattProfile_of_pos m A ht]
  set β := porousMediumBeta (Module.finrank ℝ E) m
  set κ := porousMediumKappa (Module.finrank ℝ E) m
  have hnorm : ‖lam ^ β • x‖ ^ 2 = lam ^ (2 * β) * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le β), mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hlam.le]
    ring_nf
  have hcancel :
      κ * ‖lam ^ β • x‖ ^ 2 * (lam * t) ^ (-(2 * β)) = κ * ‖x‖ ^ 2 * t ^ (-(2 * β)) := by
    rw [hnorm, Real.mul_rpow hlam.le ht.le]
    calc κ * (lam ^ (2 * β) * ‖x‖ ^ 2) * (lam ^ (-(2 * β)) * t ^ (-(2 * β)))
        = κ * ‖x‖ ^ 2 * (lam ^ (2 * β) * lam ^ (-(2 * β))) * t ^ (-(2 * β)) := by ring
      _ = κ * ‖x‖ ^ 2 * t ^ (-(2 * β)) := by
        rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [hcancel, Real.mul_rpow hlam.le ht.le, mul_assoc]

/-- Finite speed of propagation: for $m > 1$, $A > 0$, and $t > 0$, the Barenblatt profile is
strictly positive at $x \in E$ if and only if $\|x\| < R_{n, m, A}(t)$. -/
theorem barenblattProfile_pos_iff {m A t : ℝ} (hm : 1 < m) (hA : 0 < A) (ht : 0 < t) (x : E) :
    0 < barenblattProfile m A t x ↔
      ‖x‖ < barenblattRadius (Module.finrank ℝ E) m A t := by
  rw [barenblattProfile_of_pos m A ht x,
    mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos ht (-porousMediumAlpha (Module.finrank ℝ E) m))]
  have hm1 : 0 < 1 / (m - 1) := div_pos zero_lt_one (sub_pos.mpr hm)
  constructor
  · intro hpos
    by_contra hnot
    have hle := not_lt.mp (mt (sub_porousMediumKappa_mul_norm_sq_pos_iff hm hA ht x).mp hnot)
    rw [max_eq_right hle, Real.zero_rpow hm1.ne'] at hpos
    exact lt_irrefl 0 hpos
  · intro hlt
    have hcore := (sub_porousMediumKappa_mul_norm_sq_pos_iff hm hA ht x).mpr hlt
    rw [max_eq_left hcore.le]
    exact Real.rpow_pos_of_pos hcore _

/-- Non-vacuity witness: for $m > 1$, $A > 0$, and $t > 0$, the Barenblatt profile is strictly
positive at the origin $0 \in E$. -/
theorem barenblattProfile_zero_pos {m A t : ℝ} (hm : 1 < m) (hA : 0 < A) (ht : 0 < t) :
    0 < barenblattProfile (E := E) m A t 0 := by
  rw [barenblattProfile_pos_iff hm hA ht 0, norm_zero]
  exact barenblattRadius_pos (Module.finrank ℝ E) hm hA ht

/-- Non-tautology and compact-support witness: on any nontrivial finite-dimensional real inner
product space $E$, for $m > 1$, $A > 0$, and $t > 0$, there exists $x \in E$ outside the
positivity ball where the Barenblatt profile vanishes. -/
theorem exists_barenblattProfile_eq_zero [Nontrivial E] {m A t : ℝ} (hm : 1 < m) (hA : 0 < A)
    (ht : 0 < t) :
    ∃ x : E, barenblattProfile m A t x = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hR : 0 ≤ barenblattRadius (Module.finrank ℝ E) m A t :=
    barenblattRadius_nonneg (Module.finrank ℝ E) m A t
  refine ⟨(barenblattRadius (Module.finrank ℝ E) m A t / ‖v‖) • v, ?_⟩
  have hnot : ¬ 0 < barenblattProfile m A t
      ((barenblattRadius (Module.finrank ℝ E) m A t / ‖v‖) • v) := by
    rw [barenblattProfile_pos_iff hm hA ht, norm_smul,
      Real.norm_of_nonneg (div_nonneg hR hvn.le), div_mul_cancel₀ _ hvn.ne']
    exact lt_irrefl _
  exact le_antisymm (not_lt.mp hnot) (barenblattProfile_nonneg m A t _)

/-- For $m > 1$, $A > 0$, and $t > 0$, the algebraic support of $x \mapsto B_{m, A}(t, x)$ is the
open ball $B_{R_{n, m, A}(t)}(0)$. -/
theorem support_barenblattProfile {m A t : ℝ} (hm : 1 < m) (hA : 0 < A) (ht : 0 < t) :
    Function.support (barenblattProfile (E := E) m A t) =
      ball 0 (barenblattRadius (Module.finrank ℝ E) m A t) := by
  ext x
  rw [Function.mem_support, mem_ball_zero_iff, ← barenblattProfile_pos_iff hm hA ht x]
  exact ⟨fun hne ↦ lt_of_le_of_ne (barenblattProfile_nonneg m A t x) hne.symm, ne_of_gt⟩

/-- For $m > 1$, $A > 0$, and $t > 0$, the topological support of $x \mapsto B_{m, A}(t, x)$ is
the closed ball $\overline{B}_{R_{n, m, A}(t)}(0)$. -/
theorem tsupport_barenblattProfile {m A t : ℝ} (hm : 1 < m) (hA : 0 < A) (ht : 0 < t) :
    tsupport (barenblattProfile (E := E) m A t) =
      closedBall 0 (barenblattRadius (Module.finrank ℝ E) m A t) := by
  rw [tsupport, support_barenblattProfile hm hA ht,
    closure_ball 0 (barenblattRadius_pos (Module.finrank ℝ E) hm hA ht).ne']

/-- For $m > 1$, every spatial slice $x \mapsto B_{m, A}(t, x)$ is continuous on $E$. -/
theorem continuous_barenblattProfile {m : ℝ} (hm : 1 < m) (A t : ℝ) :
    Continuous (barenblattProfile (E := E) m A t) := by
  by_cases ht : 0 < t
  · have hfn : barenblattProfile (E := E) m A t = fun x ↦
        t ^ (-porousMediumAlpha (Module.finrank ℝ E) m) *
          max (A - porousMediumKappa (Module.finrank ℝ E) m * ‖x‖ ^ 2 *
            t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m))) 0 ^ (1 / (m - 1)) :=
      funext (barenblattProfile_of_pos m A ht)
    rw [hfn]
    have hexp : 0 ≤ 1 / (m - 1) := div_nonneg zero_le_one (sub_pos.mpr hm).le
    have hinner : Continuous fun x : E ↦
        max (A - porousMediumKappa (Module.finrank ℝ E) m * ‖x‖ ^ 2 *
          t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m))) 0 :=
      (continuous_const.sub
        ((continuous_const.mul (continuous_norm.pow 2)).mul continuous_const)).max continuous_const
    exact continuous_const.mul (hinner.rpow_const fun _ ↦ Or.inr hexp)
  · rw [show barenblattProfile (E := E) m A t = 0 from
      funext (barenblattProfile_of_nonpos m A (not_lt.mp ht))]
    exact continuous_zero

end InnerProductSpace

end TauCeti.PDE
