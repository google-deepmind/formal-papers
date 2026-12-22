module

public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Principal Real Branch of the Lambert W Function

This module provides a compatibility layer `PaperLib.Real.lambertW0` backed by the canonical
principal real branch `_root_.Real.lambertW` from `PaperLib.Analysis.SpecialFunctions.LambertW`,
preserving the `PaperLib.Real.lambertW0` API (defining identities, strict monotonicity, order
characterizations, continuity, six-decimal bounds on the omega constant
`Ω = W_0(1) ∈ (0.567143, 0.567144)`, and the closed-form solution of
`1 - exp (-ξ) = a * (1 - ξ)`) under standard Lean axioms.

## Main definitions

* `PaperLib.Real.lambertW0`: compatibility alias for `_root_.Real.lambertW`.

## Main results

* `PaperLib.Real.lambertW0_eq_lambertW`: definitional equality
  `lambertW0 x = _root_.Real.lambertW x`.
* `PaperLib.Real.strictMonoOn_mul_exp`: `w ↦ w * exp w` is strictly increasing on `[-1, ∞)`.
* `PaperLib.Real.lambertW0_mul_exp`: `lambertW0 x * exp (lambertW0 x) = x` for `-exp (-1) ≤ x`.
* `PaperLib.Real.lambertW0_self_mul_exp`: `lambertW0 (w * exp w) = w` for `-1 ≤ w`.
* `PaperLib.Real.eq_lambertW0_iff`: `w = lambertW0 x ↔ -1 ≤ w ∧ w * exp w = x`.
* `PaperLib.Real.strictMonoOn_lambertW0` and `PaperLib.Real.continuousOn_lambertW0`: strict
  monotonicity and continuity on `[-exp (-1), ∞)`.
* `PaperLib.Real.lambertW0_one_bounds`: `567143 / 1000000 < lambertW0 1 < 567144 / 1000000`.
* `PaperLib.Real.one_sub_exp_neg_eq_mul_one_sub_iff`: exact solution of
  `1 - exp (-ξ) = a * (1 - ξ)` for `0 < a`.

## References

* R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey, and D. E. Knuth, "On the Lambert `W`
  function", *Advances in Computational Mathematics* **5** (1996), no. 1, 329–359,
  doi:10.1007/BF02124750.
* Daniel García Solla, *On the time complexity analysis of numerical percolation threshold
  estimation*, arXiv:2410.11874 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Real

open Set _root_.Real

/-- The function `w ↦ w * exp w` is strictly increasing on `[-1, ∞)`. -/
theorem strictMonoOn_mul_exp : StrictMonoOn (fun w : ℝ ↦ w * exp w) (Ici (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (-1)) ?_ fun w hw ↦ ?_
  · exact (continuous_id.mul continuous_exp).continuousOn
  · rw [interior_Ici] at hw
    have hd : HasDerivAt (fun t : ℝ ↦ t * exp t) (1 * exp w + w * exp w) w :=
      (hasDerivAt_id w).mul (hasDerivAt_exp w)
    rw [hd.deriv, show 1 * exp w + w * exp w = (w + 1) * exp w by ring]
    exact mul_pos (by linarith [mem_Ioi.mp hw]) (exp_pos w)

/-- For every `w ≥ -1`, `w * exp w ≥ -exp (-1)`. -/
theorem neg_exp_neg_one_le_mul_exp {w : ℝ} (hw : -1 ≤ w) : -exp (-1) ≤ w * exp w := by
  rcases eq_or_lt_of_le hw with rfl | hlt
  · linarith
  · have h1 : (-1 : ℝ) ∈ Ici (-1 : ℝ) := le_rfl
    have hlt' : (-1 : ℝ) * exp (-1) < w * exp w := strictMonoOn_mul_exp h1 hw hlt
    linarith

/-- The principal real branch `W_0(x)` of the Lambert `W` function, defined directly in terms of
the canonical branch `_root_.Real.lambertW`. -/
@[expose] noncomputable def lambertW0 (x : ℝ) : ℝ :=
  _root_.Real.lambertW x

/-- Definitional identification of `PaperLib.Real.lambertW0` with `_root_.Real.lambertW`. -/
theorem lambertW0_eq_lambertW (x : ℝ) : lambertW0 x = _root_.Real.lambertW x :=
  rfl

/-- On its domain `[-exp (-1), ∞)`, `lambertW0 x ≥ -1`. -/
theorem neg_one_le_lambertW0 {x : ℝ} (hx : -exp (-1) ≤ x) : -1 ≤ lambertW0 x :=
  _root_.Real.lambertW_ge_neg_one hx

/-- Defining functional equation of the principal Lambert `W` branch:
`lambertW0 x * exp (lambertW0 x) = x` for `-exp (-1) ≤ x`. -/
theorem lambertW0_mul_exp {x : ℝ} (hx : -exp (-1) ≤ x) :
    lambertW0 x * exp (lambertW0 x) = x :=
  _root_.Real.lambertW_mul_exp hx

/-- Left-inverse identity on `[-1, ∞)`: `lambertW0 (w * exp w) = w`. -/
@[simp]
theorem lambertW0_self_mul_exp {w : ℝ} (hw : -1 ≤ w) :
    lambertW0 (w * exp w) = w :=
  _root_.Real.lambertW_mul_exp_self hw

/-- Characterization of `lambertW0 x` for `x ≥ -exp (-1)`. -/
theorem eq_lambertW0_iff {x w : ℝ} (hx : -exp (-1) ≤ x) :
    w = lambertW0 x ↔ -1 ≤ w ∧ w * exp w = x := by
  constructor
  · rintro rfl
    exact ⟨neg_one_le_lambertW0 hx, lambertW0_mul_exp hx⟩
  · rintro ⟨hw, hwx⟩
    exact ((_root_.Real.lambertW_eq_iff hx hw).mpr hwx).symm

@[simp]
theorem lambertW0_zero : lambertW0 0 = 0 :=
  _root_.Real.lambertW_zero

@[simp]
theorem lambertW0_neg_exp_neg_one : lambertW0 (-exp (-1)) = -1 :=
  _root_.Real.lambertW_neg_exp_neg_one

@[simp]
theorem lambertW0_exp_one : lambertW0 (exp 1) = 1 :=
  _root_.Real.lambertW_exp_one

/-- Order characterization `lambertW0 x ≤ w ↔ x ≤ w * exp w` on the principal branch. -/
theorem lambertW0_le_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hw : -1 ≤ w) :
    lambertW0 x ≤ w ↔ x ≤ w * exp w :=
  _root_.Real.lambertW_le_iff hx hw

/-- Strict upper-bound characterization `lambertW0 x < w ↔ x < w * exp w`. -/
theorem lambertW0_lt_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hw : -1 ≤ w) :
    lambertW0 x < w ↔ x < w * exp w :=
  _root_.Real.lambertW_lt_iff hx hw

/-- Strict lower-bound characterization `w < lambertW0 x ↔ w * exp w < x`. -/
theorem lt_lambertW0_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hw : -1 ≤ w) :
    w < lambertW0 x ↔ w * exp w < x :=
  _root_.Real.lt_lambertW_iff hx hw

/-- The principal branch `lambertW0` is strictly increasing on `[-exp (-1), ∞)`. -/
@[gcongr]
theorem strictMonoOn_lambertW0 : StrictMonoOn lambertW0 (Ici (-exp (-1))) :=
  _root_.Real.lambertW_strictMonoOn

/-- For `x > 0`, `lambertW0 x > 0`. -/
theorem lambertW0_pos {x : ℝ} (hx : 0 < x) : 0 < lambertW0 x :=
  _root_.Real.lambertW_pos hx

/-- The principal branch `lambertW0` is continuous on `[-exp (-1), ∞)`. -/
theorem continuousOn_lambertW0 : ContinuousOn lambertW0 (Ici (-exp (-1))) :=
  _root_.Real.continuousOn_lambertW

/-- Exponential identity `exp (-lambertW0 1) = lambertW0 1` for the omega constant `Ω = W_0(1)`. -/
theorem exp_neg_lambertW0_one : exp (-lambertW0 1) = lambertW0 1 :=
  _root_.Real.exp_neg_lambertW_one

/-- Six-decimal enclosure of the omega constant:
`567143 / 1000000 < lambertW0 1 < 567144 / 1000000`. -/
theorem lambertW0_one_bounds :
    (567143 / 1000000 : ℝ) < lambertW0 1 ∧ lambertW0 1 < (567144 / 1000000 : ℝ) :=
  _root_.Real.lambertW_one_bounds

/-- Exact solution of `1 - exp (-ξ) = a * (1 - ξ)` for `a > 0`: the unique real root is
`ξ = lambertW0 (a⁻¹ * exp (a⁻¹ - 1)) - a⁻¹ + 1`. -/
theorem one_sub_exp_neg_eq_mul_one_sub_iff {a ξ : ℝ} (ha : 0 < a) :
    1 - exp (-ξ) = a * (1 - ξ) ↔
      ξ = lambertW0 (a⁻¹ * exp (a⁻¹ - 1)) - a⁻¹ + 1 :=
  _root_.Real.one_sub_exp_neg_eq_mul_one_sub_iff ha

/-- Special case `a = 1`: `1 - exp (-ξ) = 1 - ξ ↔ ξ = lambertW0 1`. -/
theorem one_sub_exp_neg_eq_one_sub_iff {ξ : ℝ} :
    1 - exp (-ξ) = 1 - ξ ↔ ξ = lambertW0 1 :=
  _root_.Real.one_sub_exp_neg_eq_one_sub_iff

example : (432856 / 1000000 : ℝ) < 1 - lambertW0 1 ∧
    1 - lambertW0 1 < (432857 / 1000000 : ℝ) := by
  have h := lambertW0_one_bounds
  exact ⟨by linarith, by linarith⟩

end PaperLib.Real
