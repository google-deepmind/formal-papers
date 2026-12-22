module

public import Mathlib.Analysis.Analytic.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Reciprocal-Modulus Real Jacobi Elliptic Extension

For real moduli `k` with `k ^ 2 < 1`, `TauCeti.Real` defines the classical Jacobi elliptic functions
`jacobiSn k u`, `jacobiCn k u`, and `jacobiDn k u`. This module extends them to total real
analytic functions `jacobiSnExt k u`, `jacobiCnExt k u`, and `jacobiDnExt k u` for all `k u : ℝ`
by attaching the hyperbolic separatrix at `k ^ 2 = 1` and Jacobi's reciprocal-modulus
transformation (DLMF §22.17) for `1 < k ^ 2`:

* for `k ^ 2 < 1`: `sn(u, k)`, `cn(u, k)`, `dn(u, k)`;
* for `k ^ 2 = 1`: `tanh u`, `(cosh u)⁻¹`, `(cosh u)⁻¹`;
* for `1 < k ^ 2`: `k⁻¹ * sn(k u, k⁻¹)`, `dn(k u, k⁻¹)`, `cn(k u, k⁻¹)`.

With this convention, the Pythagorean identities `sn² + cn² = 1` and `dn² + k² sn² = 1`, the
first-order autonomous ODE system `sn' = cn * dn`, `cn' = -sn * dn`, `dn' = -k² * sn * cn`, and
real-analyticity on all of `ℝ` hold unconditionally for every real modulus `k : ℝ`.

## Main declarations

* `TauCeti.Real.jacobiSnExt`, `TauCeti.Real.jacobiCnExt`, `TauCeti.Real.jacobiDnExt`:
  extended real Jacobi elliptic functions across all `k u : ℝ`.
* `TauCeti.Real.jacobiSnExt_def`, `TauCeti.Real.jacobiCnExt_def`,
  `TauCeti.Real.jacobiDnExt_def`, branch reduction lemmas (`_of_sq_lt_one`, `_of_sq_eq_one`,
  `_of_one_lt_sq`), values at zero, parity in argument and modulus, and degenerate moduli
  `k = 0`, `k = 1`.
* `TauCeti.Real.jacobiSnExt_sq_add_jacobiCnExt_sq`,
  `TauCeti.Real.jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq`,
  `TauCeti.Real.jacobiDnExt_pos_of_sq_le_one`, `TauCeti.Real.jacobiCnExt_pos_of_one_le_sq`,
  `TauCeti.Real.abs_jacobiSnExt_le_one`, `TauCeti.Real.abs_jacobiCnExt_le_one`,
  `TauCeti.Real.abs_jacobiDnExt_le_one`: universal algebraic identities, positivity, and bounds.
* `TauCeti.Real.hasDerivAt_jacobiSnExt`, `TauCeti.Real.hasDerivAt_jacobiCnExt`,
  `TauCeti.Real.hasDerivAt_jacobiDnExt`, `TauCeti.Real.continuous_jacobiSnExt`,
  `TauCeti.Real.continuous_jacobiCnExt`, `TauCeti.Real.continuous_jacobiDnExt`:
  universal ODE system and continuity for every real modulus.
* `TauCeti.Real.analyticAt_jacobiSnExt`, `TauCeti.Real.analyticAt_jacobiCnExt`,
  `TauCeti.Real.analyticAt_jacobiDnExt`, `TauCeti.Real.analyticOnNhd_jacobiSnExt`,
  `TauCeti.Real.analyticOnNhd_jacobiCnExt`, `TauCeti.Real.analyticOnNhd_jacobiDnExt`:
  global real-analyticity on `ℝ` via `ODE.analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc`.
* `TauCeti.Real.exists_jacobiSnExt_cnExt_eq_of_sq_lt_one`,
  `TauCeti.Real.exists_jacobiSnExt_dnExt_eq_of_one_lt_sq`: parameter matching on level curves.
* `TauCeti.Real.exists_jacobiDnExt_eq_zero_at_two`, `TauCeti.Real.jacobiExt_zero_modulus_witness`,
  `TauCeti.Real.jacobiExt_one_modulus_witness`: nontrivial witnesses at `k = 2, 0, 1` and
  sharpness counterexamples for `k ^ 2 ≤ 1` and `1 ≤ k ^ 2`.

## References

* Toshiaki Fujiwara, Ernesto Pérez-Chavela, Shuqiang Zhu, *Equivalence of Rigid Motions and
  Relative Equilibria in the N-Body Problem on the Two-Sphere*, arXiv:2409.16545 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti.Real

open _root_.Real Filter Set

/-! ### Definitions and branch reductions -/

/-- The extended real Jacobi elliptic function `sn(u, k)` for all real moduli `k : ℝ`: equals
`jacobiSn k u` for `k ^ 2 < 1`, `_root_.Real.tanh u` for `k ^ 2 = 1`, and
`k⁻¹ * jacobiSn k⁻¹ (k * u)` for `1 < k ^ 2`. -/
noncomputable def jacobiSnExt (k u : ℝ) : ℝ :=
  if k ^ 2 < 1 then jacobiSn k u
  else if k ^ 2 = 1 then _root_.Real.tanh u
  else k⁻¹ * jacobiSn k⁻¹ (k * u)

/-- The extended real Jacobi elliptic function `cn(u, k)` for all real moduli `k : ℝ`: equals
`jacobiCn k u` for `k ^ 2 < 1`, `(_root_.Real.cosh u)⁻¹` for `k ^ 2 = 1`, and
`jacobiDn k⁻¹ (k * u)` for `1 < k ^ 2`. -/
noncomputable def jacobiCnExt (k u : ℝ) : ℝ :=
  if k ^ 2 < 1 then jacobiCn k u
  else if k ^ 2 = 1 then (_root_.Real.cosh u)⁻¹
  else jacobiDn k⁻¹ (k * u)

/-- The extended real Jacobi elliptic function `dn(u, k)` for all real moduli `k : ℝ`: equals
`jacobiDn k u` for `k ^ 2 < 1`, `(_root_.Real.cosh u)⁻¹` for `k ^ 2 = 1`, and
`jacobiCn k⁻¹ (k * u)` for `1 < k ^ 2`. -/
noncomputable def jacobiDnExt (k u : ℝ) : ℝ :=
  if k ^ 2 < 1 then jacobiDn k u
  else if k ^ 2 = 1 then (_root_.Real.cosh u)⁻¹
  else jacobiCn k⁻¹ (k * u)

/-- Unfolding identity for `TauCeti.Real.jacobiSnExt`. -/
theorem jacobiSnExt_def (k u : ℝ) :
    jacobiSnExt k u =
      if k ^ 2 < 1 then jacobiSn k u
      else if k ^ 2 = 1 then _root_.Real.tanh u
      else k⁻¹ * jacobiSn k⁻¹ (k * u) :=
  rfl

/-- Unfolding identity for `TauCeti.Real.jacobiCnExt`. -/
theorem jacobiCnExt_def (k u : ℝ) :
    jacobiCnExt k u =
      if k ^ 2 < 1 then jacobiCn k u
      else if k ^ 2 = 1 then (_root_.Real.cosh u)⁻¹
      else jacobiDn k⁻¹ (k * u) :=
  rfl

/-- Unfolding identity for `TauCeti.Real.jacobiDnExt`. -/
theorem jacobiDnExt_def (k u : ℝ) :
    jacobiDnExt k u =
      if k ^ 2 < 1 then jacobiDn k u
      else if k ^ 2 = 1 then (_root_.Real.cosh u)⁻¹
      else jacobiCn k⁻¹ (k * u) :=
  rfl

/-- Branch reduction of `jacobiSnExt` in the classical regime `k ^ 2 < 1`. -/
theorem jacobiSnExt_of_sq_lt_one {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSnExt k u = jacobiSn k u := by
  simp only [jacobiSnExt_def, hk, ↓reduceIte]

/-- Branch reduction of `jacobiCnExt` in the classical regime `k ^ 2 < 1`. -/
theorem jacobiCnExt_of_sq_lt_one {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCnExt k u = jacobiCn k u := by
  simp only [jacobiCnExt_def, hk, ↓reduceIte]

/-- Branch reduction of `jacobiDnExt` in the classical regime `k ^ 2 < 1`. -/
theorem jacobiDnExt_of_sq_lt_one {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiDnExt k u = jacobiDn k u := by
  simp only [jacobiDnExt_def, hk, ↓reduceIte]

/-- Branch reduction of `jacobiSnExt` on the hyperbolic separatrix `k ^ 2 = 1`. -/
theorem jacobiSnExt_of_sq_eq_one {k : ℝ} (hk : k ^ 2 = 1) (u : ℝ) :
    jacobiSnExt k u = _root_.Real.tanh u := by
  simp only [jacobiSnExt_def, hk, lt_self_iff_false, ↓reduceIte]

/-- Branch reduction of `jacobiCnExt` on the hyperbolic separatrix `k ^ 2 = 1`. -/
theorem jacobiCnExt_of_sq_eq_one {k : ℝ} (hk : k ^ 2 = 1) (u : ℝ) :
    jacobiCnExt k u = (_root_.Real.cosh u)⁻¹ := by
  simp only [jacobiCnExt_def, hk, lt_self_iff_false, ↓reduceIte]

/-- Branch reduction of `jacobiDnExt` on the hyperbolic separatrix `k ^ 2 = 1`. -/
theorem jacobiDnExt_of_sq_eq_one {k : ℝ} (hk : k ^ 2 = 1) (u : ℝ) :
    jacobiDnExt k u = (_root_.Real.cosh u)⁻¹ := by
  simp only [jacobiDnExt_def, hk, lt_self_iff_false, ↓reduceIte]

/-- Reciprocal-modulus branch reduction of `jacobiSnExt` for `1 < k ^ 2`. -/
theorem jacobiSnExt_of_one_lt_sq {k : ℝ} (hk : 1 < k ^ 2) (u : ℝ) :
    jacobiSnExt k u = k⁻¹ * jacobiSn k⁻¹ (k * u) := by
  simp only [jacobiSnExt_def, not_lt_of_gt hk, hk.ne', ↓reduceIte]

/-- Reciprocal-modulus branch reduction of `jacobiCnExt` for `1 < k ^ 2`. -/
theorem jacobiCnExt_of_one_lt_sq {k : ℝ} (hk : 1 < k ^ 2) (u : ℝ) :
    jacobiCnExt k u = jacobiDn k⁻¹ (k * u) := by
  simp only [jacobiCnExt_def, not_lt_of_gt hk, hk.ne', ↓reduceIte]

/-- Reciprocal-modulus branch reduction of `jacobiDnExt` for `1 < k ^ 2`. -/
theorem jacobiDnExt_of_one_lt_sq {k : ℝ} (hk : 1 < k ^ 2) (u : ℝ) :
    jacobiDnExt k u = jacobiCn k⁻¹ (k * u) := by
  simp only [jacobiDnExt_def, not_lt_of_gt hk, hk.ne', ↓reduceIte]

private lemma inv_sq_lt_one_of_one_lt_sq {k : ℝ} (hk : 1 < k ^ 2) : (k⁻¹) ^ 2 < 1 := by
  rw [inv_pow]
  exact inv_lt_one_of_one_lt₀ hk

private lemma ne_zero_of_one_lt_sq {k : ℝ} (hk : 1 < k ^ 2) : k ≠ 0 := by
  rintro rfl
  norm_num at hk

/-! ### Values at zero, parity, and degenerate moduli -/

@[simp]
theorem jacobiSnExt_zero (k : ℝ) : jacobiSnExt k 0 = 0 := by
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · simp [jacobiSnExt_of_sq_lt_one hk]
  · simp [jacobiSnExt_of_sq_eq_one hk]
  · simp [jacobiSnExt_of_one_lt_sq hk]

@[simp]
theorem jacobiCnExt_zero (k : ℝ) : jacobiCnExt k 0 = 1 := by
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · simp [jacobiCnExt_of_sq_lt_one hk]
  · simp [jacobiCnExt_of_sq_eq_one hk]
  · simp [jacobiCnExt_of_one_lt_sq hk]

@[simp]
theorem jacobiDnExt_zero (k : ℝ) : jacobiDnExt k 0 = 1 := by
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · simp [jacobiDnExt_of_sq_lt_one hk]
  · simp [jacobiDnExt_of_sq_eq_one hk]
  · simp [jacobiDnExt_of_one_lt_sq hk]

@[simp]
theorem jacobiSnExt_neg (k u : ℝ) : jacobiSnExt k (-u) = -jacobiSnExt k u := by
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · simp [jacobiSnExt_of_sq_lt_one hk]
  · simp [jacobiSnExt_of_sq_eq_one hk, _root_.Real.tanh_neg]
  · simp [jacobiSnExt_of_one_lt_sq hk, mul_neg]

@[simp]
theorem jacobiCnExt_neg (k u : ℝ) : jacobiCnExt k (-u) = jacobiCnExt k u := by
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · simp [jacobiCnExt_of_sq_lt_one hk]
  · simp [jacobiCnExt_of_sq_eq_one hk]
  · simp [jacobiCnExt_of_one_lt_sq hk, mul_neg]

@[simp]
theorem jacobiDnExt_neg (k u : ℝ) : jacobiDnExt k (-u) = jacobiDnExt k u := by
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · simp [jacobiDnExt_of_sq_lt_one hk]
  · simp [jacobiDnExt_of_sq_eq_one hk]
  · simp [jacobiDnExt_of_one_lt_sq hk, mul_neg]

@[simp]
theorem jacobiSnExt_neg_modulus (k : ℝ) : jacobiSnExt (-k) = jacobiSnExt k := by
  ext u
  have hsq : (-k) ^ 2 = k ^ 2 := neg_sq k
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · simp [jacobiSnExt_of_sq_lt_one hk, jacobiSnExt_of_sq_lt_one (hsq ▸ hk)]
  · simp [jacobiSnExt_of_sq_eq_one hk, jacobiSnExt_of_sq_eq_one (hsq ▸ hk)]
  · simp [jacobiSnExt_of_one_lt_sq hk, jacobiSnExt_of_one_lt_sq (hsq ▸ hk), inv_neg, neg_mul]

@[simp]
theorem jacobiCnExt_neg_modulus (k : ℝ) : jacobiCnExt (-k) = jacobiCnExt k := by
  ext u
  have hsq : (-k) ^ 2 = k ^ 2 := neg_sq k
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · simp [jacobiCnExt_of_sq_lt_one hk, jacobiCnExt_of_sq_lt_one (hsq ▸ hk)]
  · simp [jacobiCnExt_of_sq_eq_one hk, jacobiCnExt_of_sq_eq_one (hsq ▸ hk)]
  · simp [jacobiCnExt_of_one_lt_sq hk, jacobiCnExt_of_one_lt_sq (hsq ▸ hk), inv_neg, neg_mul]

@[simp]
theorem jacobiDnExt_neg_modulus (k : ℝ) : jacobiDnExt (-k) = jacobiDnExt k := by
  ext u
  have hsq : (-k) ^ 2 = k ^ 2 := neg_sq k
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · simp [jacobiDnExt_of_sq_lt_one hk, jacobiDnExt_of_sq_lt_one (hsq ▸ hk)]
  · simp [jacobiDnExt_of_sq_eq_one hk, jacobiDnExt_of_sq_eq_one (hsq ▸ hk)]
  · simp [jacobiDnExt_of_one_lt_sq hk, jacobiDnExt_of_one_lt_sq (hsq ▸ hk), inv_neg, neg_mul]

@[simp]
theorem jacobiSnExt_zero_modulus : jacobiSnExt 0 = _root_.Real.sin := by
  ext u
  rw [jacobiSnExt_of_sq_lt_one (by norm_num), jacobiSn_zero_modulus]

@[simp]
theorem jacobiCnExt_zero_modulus : jacobiCnExt 0 = _root_.Real.cos := by
  ext u
  rw [jacobiCnExt_of_sq_lt_one (by norm_num), jacobiCn_zero_modulus]

@[simp]
theorem jacobiDnExt_zero_modulus : jacobiDnExt 0 = 1 := by
  ext u
  rw [jacobiDnExt_of_sq_lt_one (by norm_num), jacobiDn_zero_modulus]

@[simp]
theorem jacobiSnExt_one_modulus : jacobiSnExt 1 = _root_.Real.tanh := by
  ext u
  exact jacobiSnExt_of_sq_eq_one (by norm_num) u

@[simp]
theorem jacobiCnExt_one_modulus : jacobiCnExt 1 = fun u ↦ (_root_.Real.cosh u)⁻¹ := by
  ext u
  exact jacobiCnExt_of_sq_eq_one (by norm_num) u

@[simp]
theorem jacobiDnExt_one_modulus : jacobiDnExt 1 = fun u ↦ (_root_.Real.cosh u)⁻¹ := by
  ext u
  exact jacobiDnExt_of_sq_eq_one (by norm_num) u

/-! ### Universal algebraic identities, positivity, and bounds -/

/-- Universal Pythagorean identity `sn² + cn² = 1` for every real modulus `k : ℝ`. -/
@[simp]
theorem jacobiSnExt_sq_add_jacobiCnExt_sq (k u : ℝ) :
    jacobiSnExt k u ^ 2 + jacobiCnExt k u ^ 2 = 1 := by
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · rw [jacobiSnExt_of_sq_lt_one hk, jacobiCnExt_of_sq_lt_one hk, jacobiSn_sq_add_jacobiCn_sq]
  · rw [jacobiSnExt_of_sq_eq_one hk, jacobiCnExt_of_sq_eq_one hk]
    have h := _root_.Real.one_sub_tanh_sq u
    rw [one_div, ← inv_pow] at h
    linarith
  · rw [jacobiSnExt_of_one_lt_sq hk, jacobiCnExt_of_one_lt_sq hk, mul_pow, add_comm]
    simpa [inv_pow] using
      jacobiDn_sq_add_sq_mul_jacobiSn_sq (inv_sq_lt_one_of_one_lt_sq hk).le (k * u)

/-- Universal elliptic energy identity `dn² + k² sn² = 1` for every real modulus `k : ℝ`. -/
theorem jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq (k u : ℝ) :
    jacobiDnExt k u ^ 2 + k ^ 2 * jacobiSnExt k u ^ 2 = 1 := by
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · rw [jacobiDnExt_of_sq_lt_one hk, jacobiSnExt_of_sq_lt_one hk,
      jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u]
  · rw [jacobiDnExt_of_sq_eq_one hk, jacobiSnExt_of_sq_eq_one hk, hk, one_mul]
    have h := _root_.Real.one_sub_tanh_sq u
    rw [one_div, ← inv_pow] at h
    linarith
  · have hk0 : k ≠ 0 := ne_zero_of_one_lt_sq hk
    rw [jacobiDnExt_of_one_lt_sq hk, jacobiSnExt_of_one_lt_sq hk, mul_pow,
      show k ^ 2 * (k⁻¹ ^ 2 * jacobiSn k⁻¹ (k * u) ^ 2) = jacobiSn k⁻¹ (k * u) ^ 2 by
        field_simp [hk0], add_comm, jacobiSn_sq_add_jacobiCn_sq]

/-- For `k ^ 2 ≤ 1`, `jacobiDnExt k u` is strictly positive everywhere on `ℝ`. -/
theorem jacobiDnExt_pos_of_sq_le_one {k : ℝ} (hk : k ^ 2 ≤ 1) (u : ℝ) :
    0 < jacobiDnExt k u := by
  rcases hk.lt_or_eq with hk' | hk'
  · rw [jacobiDnExt_of_sq_lt_one hk']
    exact jacobiDn_pos hk' u
  · rw [jacobiDnExt_of_sq_eq_one hk']
    exact inv_pos.mpr (_root_.Real.cosh_pos u)

/-- For `1 ≤ k ^ 2`, `jacobiCnExt k u` is strictly positive everywhere on `ℝ`. -/
theorem jacobiCnExt_pos_of_one_le_sq {k : ℝ} (hk : 1 ≤ k ^ 2) (u : ℝ) :
    0 < jacobiCnExt k u := by
  rcases hk.eq_or_lt with hk' | hk'
  · rw [jacobiCnExt_of_sq_eq_one hk'.symm]
    exact inv_pos.mpr (_root_.Real.cosh_pos u)
  · rw [jacobiCnExt_of_one_lt_sq hk']
    exact jacobiDn_pos (inv_sq_lt_one_of_one_lt_sq hk') (k * u)

/-- Universal bound `|jacobiSnExt k u| ≤ 1` for all `k u : ℝ`. -/
theorem abs_jacobiSnExt_le_one (k u : ℝ) : |jacobiSnExt k u| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  linarith [jacobiSnExt_sq_add_jacobiCnExt_sq k u, sq_nonneg (jacobiCnExt k u)]

/-- Universal bound `|jacobiCnExt k u| ≤ 1` for all `k u : ℝ`. -/
theorem abs_jacobiCnExt_le_one (k u : ℝ) : |jacobiCnExt k u| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  linarith [jacobiSnExt_sq_add_jacobiCnExt_sq k u, sq_nonneg (jacobiSnExt k u)]

/-- Universal bound `|jacobiDnExt k u| ≤ 1` for all `k u : ℝ`. -/
theorem abs_jacobiDnExt_le_one (k u : ℝ) : |jacobiDnExt k u| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  rcases le_or_gt (k ^ 2) 1 with hk | hk
  · linarith [jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k u,
      mul_nonneg (sq_nonneg k) (sq_nonneg (jacobiSnExt k u))]
  · rw [jacobiDnExt_of_one_lt_sq hk]
    linarith [jacobiSn_sq_add_jacobiCn_sq k⁻¹ (k * u), sq_nonneg (jacobiSn k⁻¹ (k * u))]

/-! ### Universal ODE system, continuity, and real-analyticity on `ℝ` -/

/-- Universal ODE `sn' = cn * dn` for every real modulus `k : ℝ`. -/
theorem hasDerivAt_jacobiSnExt (k u : ℝ) :
    HasDerivAt (jacobiSnExt k) (jacobiCnExt k u * jacobiDnExt k u) u := by
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · have hfun : jacobiSnExt k = jacobiSn k := funext (jacobiSnExt_of_sq_lt_one hk)
    rw [hfun, jacobiCnExt_of_sq_lt_one hk, jacobiDnExt_of_sq_lt_one hk]
    exact hasDerivAt_jacobiSn hk u
  · have hfun : jacobiSnExt k = _root_.Real.tanh := funext (jacobiSnExt_of_sq_eq_one hk)
    rw [hfun, jacobiCnExt_of_sq_eq_one hk, jacobiDnExt_of_sq_eq_one hk]
    refine (_root_.Real.hasDerivAt_tanh u).congr_deriv ?_
    rw [one_div, sq, mul_inv]
  · have hfun : jacobiSnExt k = fun v ↦ k⁻¹ * jacobiSn k⁻¹ (k * v) :=
      funext (jacobiSnExt_of_one_lt_sq hk)
    have hmul : HasDerivAt (fun v : ℝ ↦ k * v) k u := by
      simpa using (hasDerivAt_id u).const_mul k
    have hcomp :=
      (((hasDerivAt_jacobiSn (inv_sq_lt_one_of_one_lt_sq hk) (k * u)).comp u hmul).const_mul k⁻¹)
    rw [hfun, jacobiCnExt_of_one_lt_sq hk, jacobiDnExt_of_one_lt_sq hk]
    refine hcomp.congr_deriv ?_
    have hk0 : k ≠ 0 := ne_zero_of_one_lt_sq hk
    field_simp [hk0]

/-- Universal ODE `cn' = -sn * dn` for every real modulus `k : ℝ`. -/
theorem hasDerivAt_jacobiCnExt (k u : ℝ) :
    HasDerivAt (jacobiCnExt k) (-jacobiSnExt k u * jacobiDnExt k u) u := by
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · have hfun : jacobiCnExt k = jacobiCn k := funext (jacobiCnExt_of_sq_lt_one hk)
    rw [hfun, jacobiSnExt_of_sq_lt_one hk, jacobiDnExt_of_sq_lt_one hk]
    exact hasDerivAt_jacobiCn hk u
  · have hfun : jacobiCnExt k = fun v ↦ (_root_.Real.cosh v)⁻¹ :=
      funext (jacobiCnExt_of_sq_eq_one hk)
    rw [hfun, jacobiSnExt_of_sq_eq_one hk, jacobiDnExt_of_sq_eq_one hk]
    exact _root_.Real.hasDerivAt_inv_cosh u
  · have hfun : jacobiCnExt k = fun v ↦ jacobiDn k⁻¹ (k * v) :=
      funext (jacobiCnExt_of_one_lt_sq hk)
    have hmul : HasDerivAt (fun v : ℝ ↦ k * v) k u := by
      simpa using (hasDerivAt_id u).const_mul k
    have hcomp := (hasDerivAt_jacobiDn (inv_sq_lt_one_of_one_lt_sq hk) (k * u)).comp u hmul
    rw [hfun, jacobiSnExt_of_one_lt_sq hk, jacobiDnExt_of_one_lt_sq hk]
    refine hcomp.congr_deriv ?_
    have hk0 : k ≠ 0 := ne_zero_of_one_lt_sq hk
    field_simp [hk0]

/-- Universal ODE `dn' = -k² * sn * cn` for every real modulus `k : ℝ`. -/
theorem hasDerivAt_jacobiDnExt (k u : ℝ) :
    HasDerivAt (jacobiDnExt k) (-k ^ 2 * jacobiSnExt k u * jacobiCnExt k u) u := by
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · have hfun : jacobiDnExt k = jacobiDn k := funext (jacobiDnExt_of_sq_lt_one hk)
    rw [hfun, jacobiSnExt_of_sq_lt_one hk, jacobiCnExt_of_sq_lt_one hk]
    exact hasDerivAt_jacobiDn hk u
  · have hfun : jacobiDnExt k = fun v ↦ (_root_.Real.cosh v)⁻¹ :=
      funext (jacobiDnExt_of_sq_eq_one hk)
    rw [hfun, jacobiSnExt_of_sq_eq_one hk, jacobiCnExt_of_sq_eq_one hk]
    refine (_root_.Real.hasDerivAt_inv_cosh u).congr_deriv ?_
    rw [hk]
    ring
  · have hfun : jacobiDnExt k = fun v ↦ jacobiCn k⁻¹ (k * v) :=
      funext (jacobiDnExt_of_one_lt_sq hk)
    have hmul : HasDerivAt (fun v : ℝ ↦ k * v) k u := by
      simpa using (hasDerivAt_id u).const_mul k
    have hcomp := (hasDerivAt_jacobiCn (inv_sq_lt_one_of_one_lt_sq hk) (k * u)).comp u hmul
    rw [hfun, jacobiSnExt_of_one_lt_sq hk, jacobiCnExt_of_one_lt_sq hk]
    refine hcomp.congr_deriv ?_
    have hk0 : k ≠ 0 := ne_zero_of_one_lt_sq hk
    field_simp [hk0]

/-- `jacobiSnExt k` is continuous on `ℝ` for every real modulus `k : ℝ`. -/
theorem continuous_jacobiSnExt (k : ℝ) : Continuous (jacobiSnExt k) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_jacobiSnExt k u).continuousAt

/-- `jacobiCnExt k` is continuous on `ℝ` for every real modulus `k : ℝ`. -/
theorem continuous_jacobiCnExt (k : ℝ) : Continuous (jacobiCnExt k) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_jacobiCnExt k u).continuousAt

/-- `jacobiDnExt k` is continuous on `ℝ` for every real modulus `k : ℝ`. -/
theorem continuous_jacobiDnExt (k : ℝ) : Continuous (jacobiDnExt k) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_jacobiDnExt k u).continuousAt

private noncomputable def jacobiTriple (k t : ℝ) : Fin 3 → ℝ :=
  ![jacobiSnExt k t, jacobiCnExt k t, jacobiDnExt k t]

private noncomputable def jacobiField (k : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![z 1 * z 2, -z 0 * z 2, -k ^ 2 * z 0 * z 1]

private lemma jacobiField_analyticAt (k : ℝ) (z : Fin 3 → ℝ) :
    AnalyticAt ℝ (jacobiField k) z := by
  have hcoord : ∀ i : Fin 3, AnalyticAt ℝ (fun w : Fin 3 → ℝ ↦ w i) z := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).analyticAt z
  rw [analyticAt_pi_iff]
  intro i
  fin_cases i
  · exact (hcoord 1).mul (hcoord 2)
  · exact (hcoord 0).neg.mul (hcoord 2)
  · exact (((analyticAt_const (v := -k ^ 2)).mul (hcoord 0)).mul (hcoord 1)).congr
      (Eventually.of_forall fun w ↦ by simp [jacobiField])

private lemma jacobiTriple_hasDerivAt (k t : ℝ) :
    HasDerivAt (jacobiTriple k) (jacobiField k (jacobiTriple k t)) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [jacobiTriple, jacobiField] using hasDerivAt_jacobiSnExt k t
  · simpa [jacobiTriple, jacobiField] using hasDerivAt_jacobiCnExt k t
  · simpa [jacobiTriple, jacobiField] using hasDerivAt_jacobiDnExt k t

private lemma jacobiTriple_analyticAt (k u : ℝ) : AnalyticAt ℝ (jacobiTriple k) u := by
  have hIoo : AnalyticOnNhd ℝ (jacobiTriple k) (Ioo (u - 1) (u + 1)) :=
    ODE.analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc
      (fun t _ ↦ (jacobiTriple_hasDerivAt k t).hasDerivWithinAt)
      (fun t _ ↦ jacobiField_analyticAt k (jacobiTriple k t))
  exact hIoo u ⟨by linarith, by linarith⟩

/-- `jacobiSnExt k` is real-analytic at every `u : ℝ` for every real modulus `k : ℝ`. -/
theorem analyticAt_jacobiSnExt (k u : ℝ) : AnalyticAt ℝ (jacobiSnExt k) u := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).analyticAt
    (jacobiTriple k u)).comp (jacobiTriple_analyticAt k u)
  exact h.congr (Eventually.of_forall fun t ↦ rfl)

/-- `jacobiCnExt k` is real-analytic at every `u : ℝ` for every real modulus `k : ℝ`. -/
theorem analyticAt_jacobiCnExt (k u : ℝ) : AnalyticAt ℝ (jacobiCnExt k) u := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)).analyticAt
    (jacobiTriple k u)).comp (jacobiTriple_analyticAt k u)
  exact h.congr (Eventually.of_forall fun t ↦ rfl)

/-- `jacobiDnExt k` is real-analytic at every `u : ℝ` for every real modulus `k : ℝ`. -/
theorem analyticAt_jacobiDnExt (k u : ℝ) : AnalyticAt ℝ (jacobiDnExt k) u := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)).analyticAt
    (jacobiTriple k u)).comp (jacobiTriple_analyticAt k u)
  exact h.congr (Eventually.of_forall fun t ↦ rfl)

/-- `jacobiSnExt k` is real-analytic on all of `ℝ` for every real modulus `k : ℝ`. -/
theorem analyticOnNhd_jacobiSnExt (k : ℝ) : AnalyticOnNhd ℝ (jacobiSnExt k) Set.univ :=
  fun u _ ↦ analyticAt_jacobiSnExt k u

/-- `jacobiCnExt k` is real-analytic on all of `ℝ` for every real modulus `k : ℝ`. -/
theorem analyticOnNhd_jacobiCnExt (k : ℝ) : AnalyticOnNhd ℝ (jacobiCnExt k) Set.univ :=
  fun u _ ↦ analyticAt_jacobiCnExt k u

/-- `jacobiDnExt k` is real-analytic on all of `ℝ` for every real modulus `k : ℝ`. -/
theorem analyticOnNhd_jacobiDnExt (k : ℝ) : AnalyticOnNhd ℝ (jacobiDnExt k) Set.univ :=
  fun u _ ↦ analyticAt_jacobiDnExt k u

/-! ### Parameter matching on level curves -/

/-- Level-curve surjectivity for `k ^ 2 < 1`: every point `(s, c)` on the circle
`s ^ 2 + c ^ 2 = 1` is realized as `(jacobiSnExt k u₀, jacobiCnExt k u₀)`. -/
theorem exists_jacobiSnExt_cnExt_eq_of_sq_lt_one {k s c : ℝ} (hk : k ^ 2 < 1)
    (h : s ^ 2 + c ^ 2 = 1) :
    ∃ u₀ : ℝ, jacobiSnExt k u₀ = s ∧ jacobiCnExt k u₀ = c := by
  have hs_le : |s| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    linarith [sq_nonneg c]
  have hs_bounds : -1 ≤ s ∧ s ≤ 1 := abs_le.mp hs_le
  have hc_sq : 1 - s ^ 2 = c ^ 2 := by linarith
  let u₁ : ℝ := legendreF (arcsin s) k
  have hsn_u₁ : jacobiSn k u₁ = s := by
    rw [jacobiSn_def, show jacobiAm k u₁ = arcsin s from jacobiAm_legendreF hk (arcsin s),
      sin_arcsin hs_bounds.1 hs_bounds.2]
  have hcn_u₁ : jacobiCn k u₁ = √(c ^ 2) := by
    rw [jacobiCn_def, show jacobiAm k u₁ = arcsin s from jacobiAm_legendreF hk (arcsin s),
      cos_arcsin, hc_sq]
  rcases le_or_gt 0 c with hc | hc
  · refine ⟨u₁, ?_, ?_⟩
    · rw [jacobiSnExt_of_sq_lt_one hk, hsn_u₁]
    · rw [jacobiCnExt_of_sq_lt_one hk, hcn_u₁, sqrt_sq hc]
  · refine ⟨-u₁ + 2 * legendreK k, ?_, ?_⟩
    · rw [jacobiSnExt_of_sq_lt_one hk, jacobiSn_antiperiodic hk (-u₁), jacobiSn_neg, hsn_u₁,
        neg_neg]
    · rw [jacobiCnExt_of_sq_lt_one hk, jacobiCn_antiperiodic hk (-u₁), jacobiCn_neg, hcn_u₁,
        sqrt_sq_eq_abs, abs_of_neg hc, neg_neg]

/-- Reciprocal level-curve surjectivity for `1 < k ^ 2`: every point `(s, d)` on the ellipse
`d ^ 2 + k ^ 2 * s ^ 2 = 1` is realized as `(jacobiSnExt k u₀, jacobiDnExt k u₀)`. -/
theorem exists_jacobiSnExt_dnExt_eq_of_one_lt_sq {k s d : ℝ} (hk : 1 < k ^ 2)
    (h : d ^ 2 + k ^ 2 * s ^ 2 = 1) :
    ∃ u₀ : ℝ, jacobiSnExt k u₀ = s ∧ jacobiDnExt k u₀ = d := by
  have hk0 : k ≠ 0 := ne_zero_of_one_lt_sq hk
  have hkinv : (k⁻¹) ^ 2 < 1 := inv_sq_lt_one_of_one_lt_sq hk
  have hcircle : (k * s) ^ 2 + d ^ 2 = 1 := by
    rw [mul_pow]
    linarith
  obtain ⟨v₀, hv_sn, hv_cn⟩ := exists_jacobiSnExt_cnExt_eq_of_sq_lt_one hkinv hcircle
  refine ⟨k⁻¹ * v₀, ?_, ?_⟩
  · rw [jacobiSnExt_of_one_lt_sq hk, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul,
      ← jacobiSnExt_of_sq_lt_one hkinv, hv_sn]
    field_simp [hk0]
  · rw [jacobiDnExt_of_one_lt_sq hk, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul,
      ← jacobiCnExt_of_sq_lt_one hkinv, hv_cn]

/-! ### Nontrivial witnesses and sharpness counterexamples -/

/-- Witness at `k = 2` (reciprocal-modulus regime `1 < k ^ 2`): `jacobiDnExt 2` attains `0` where
`jacobiSnExt 2` attains `1 / 2`, demonstrating sharpness of `k ^ 2 ≤ 1` in
`jacobiDnExt_pos_of_sq_le_one`. -/
theorem exists_jacobiDnExt_eq_zero_at_two :
    ∃ u₀ : ℝ, jacobiSnExt 2 u₀ = 1 / 2 ∧ jacobiDnExt 2 u₀ = 0 :=
  exists_jacobiSnExt_dnExt_eq_of_one_lt_sq (by norm_num) (by norm_num)

/-- Witness at `k = 0` (trigonometric regime): `jacobiCnExt 0` attains `0` at `π / 2`,
demonstrating sharpness of `1 ≤ k ^ 2` in `jacobiCnExt_pos_of_one_le_sq`. -/
theorem jacobiExt_zero_modulus_witness :
    jacobiSnExt 0 (π / 2) = 1 ∧ jacobiCnExt 0 (π / 2) = 0 ∧ jacobiDnExt 0 (π / 2) = 1 := by
  simp

/-- Witness at `k = 1` (hyperbolic separatrix regime): `jacobiSnExt 1 1` takes the strictly
interior value `_root_.Real.tanh 1 ∈ (0, 1)`, and `jacobiCnExt 1 1 = jacobiDnExt 1 1`. -/
theorem jacobiExt_one_modulus_witness :
    jacobiSnExt 1 1 = _root_.Real.tanh 1 ∧ 0 < jacobiSnExt 1 1 ∧ jacobiSnExt 1 1 < 1 ∧
      jacobiCnExt 1 1 = jacobiDnExt 1 1 := by
  refine ⟨by simp, ?_, ?_, by simp⟩
  · simp only [jacobiSnExt_one_modulus]
    simpa only [_root_.Real.tanh_zero] using _root_.Real.tanh_lt_tanh_iff.mpr one_pos
  · simp only [jacobiSnExt_one_modulus]
    exact _root_.Real.tanh_lt_one 1

end TauCeti.Real
