/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.OnlineConvex.VirtualQueue

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale-Free Follow-the-Regularized-Leader and Discounted Regret

Reusable online convex optimization infrastructure for scale-free Follow-the-Regularized-
Leader (`Optimization.scaleFreeFTRL`) and exponentially discounted online linear optimization
(`Optimization.discountedRegret`, `Optimization.discountedFTRL`) on real inner product spaces `E`:

1. **Euclidean closed-ball clipping (`Optimization.clipBall`)**: explicit radial clipping
   `min (D / ‖x‖) 1 • x`, coincidence with `TauCeti.projClosedBall 0 D` for `0 ≤ D`, continuity,
   measurability on Borel spaces, and scalar specialization on `ℝ`.
2. **Scale-free FTRL (`Optimization.scaleFreeFTRL`, `Optimization.scaleFreeFTRLObj`)**: closed-form
   clipped normalized-gradient-sum updates, positive-scaling invariance
   (`scaleFreeFTRL_const_smul`), measurability under `[MeasurableAdd₂ E]`, variational optimality
   over `Metric.closedBall 0 D` (`Optimization.isMinOn_scaleFreeFTRLObj`,
   `Optimization.scaleFreeFTRLObj_add_norm_sq_le`), and the gradient-adaptive regret bound
   `∑ t < T, ⟪v t, scaleFreeFTRL D v t - u⟫ ≤ (7 / 2) * D * √(∑ t < T, ‖v t‖ ^ 2)`
   (and its `4`-factor corollary `Optimization.scaleFreeFTRL_regret_le`).
3. **Discounted regret and discounted scale-free FTRL (`Optimization.discountedRegret`,
   `Optimization.discountedFTRL`)**: exponential discounting `β ^ (T - 1 - s)` reduced via
   `β ^ T`-rescaled gradients `s ↦ (β ^ (s + 1))⁻¹ • g s` to `scaleFreeFTRL`, explicit clipped
   weighted-gradient-sum representation (`Optimization.discountedFTRL_eq_neg_clipBall`), positive
   scaling invariance, measurability, and the discounted adaptive regret bounds
   `Optimization.discountedFTRL_regret_le_seven_halves` and `Optimization.discountedFTRL_regret_le`.
4. **Positive and sharpness witnesses**: concrete `EuclideanSpace ℝ (Fin 2)` trajectory with
   strictly active clipping (`Optimization.discountedFTRL_finTwo_witness`), plus `ℝ` counterexamples
   for `‖u‖ > D` and omission of the `1 / 2` regularizer factor.

## Main declarations

- `Optimization.clipBall`, `Optimization.clipBall_def`, `Optimization.clipBall_zero`,
  `Optimization.clipBall_of_norm_le`, `Optimization.clipBall_of_lt_norm`,
  `Optimization.norm_clipBall_le`, `Optimization.norm_clipBall_le_norm`,
  `Optimization.clipBall_eq_projClosedBall`, `Optimization.continuous_clipBall`,
  `Optimization.measurable_clipBall`, `Optimization.clipBall_real_eq`.
- `Optimization.scaleFreeFTRL`, `Optimization.scaleFreeFTRL_def`, `Optimization.scaleFreeFTRL_zero`,
  `Optimization.scaleFreeFTRL_of_sum_norm_sq_eq_zero`, `Optimization.norm_scaleFreeFTRL_le`,
  `Optimization.scaleFreeFTRL_const_smul`, `Optimization.measurable_scaleFreeFTRL`.
- `Optimization.scaleFreeFTRLObj`, `Optimization.scaleFreeFTRLObj_def`,
  `Optimization.scaleFreeFTRLObj_apply`, `Optimization.isMinOn_scaleFreeFTRLObj`,
  `Optimization.scaleFreeFTRLObj_add_norm_sq_le`,
  `Optimization.scaleFreeFTRL_regret_le_seven_halves`, `Optimization.scaleFreeFTRL_regret_le`.
- `Optimization.discountedRegret`, `Optimization.discountedRegret_def`,
  `Optimization.discountedRegret_zero`, `Optimization.discountedRegret_eq_pow_mul_sum`.
- `Optimization.discountedFTRL`, `Optimization.discountedFTRL_def`,
  `Optimization.discountedFTRL_zero`, `Optimization.norm_discountedFTRL_le`,
  `Optimization.discountedFTRL_eq_neg_clipBall`, `Optimization.discountedFTRL_const_smul`,
  `Optimization.measurable_discountedFTRL`,
  `Optimization.discountedFTRL_regret_le_seven_halves`, `Optimization.discountedFTRL_regret_le`.
- `Optimization.discountedFTRL_finTwo_witness`,
  `Optimization.exists_not_scaleFreeFTRL_regret_of_norm_gt`,
  `Optimization.exists_not_isMinOn_without_half_scaleFreeFTRL`.

## References

* Kwangjun Ahn, Ashok Cutkosky, *Adam with model exponential moving average is effective for
  nonconvex optimization*, arXiv:2405.18199 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Optimization

/-! ### Euclidean closed-ball clipping -/

section ClipBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial clipping onto the closed ball of radius `D`: `min (D / ‖x‖) 1 • x`.
For `0 ≤ D`, this coincides with `TauCeti.projClosedBall 0 D x`. -/
noncomputable def clipBall (D : ℝ) (x : E) : E :=
  min (D / ‖x‖) 1 • x

/-- Definitional formula for `Optimization.clipBall`. -/
theorem clipBall_def (D : ℝ) (x : E) : clipBall D x = min (D / ‖x‖) 1 • x :=
  rfl

/-- Clipping the origin always returns `0`. -/
@[simp, grind =]
theorem clipBall_zero (D : ℝ) : clipBall D (0 : E) = 0 := by
  simp [clipBall_def]

/-- Clipping to radius `0` maps every vector to `0`. -/
@[simp, grind =]
theorem clipBall_zero_radius (x : E) : clipBall 0 x = 0 := by
  simp [clipBall_def]

/-- Clipping is odd: `clipBall D (-x) = -clipBall D x`. -/
theorem clipBall_neg (D : ℝ) (x : E) : clipBall D (-x) = -clipBall D x := by
  simp [clipBall_def]

/-- Inside the closed ball `‖x‖ ≤ D`, `clipBall D` acts as the identity. -/
theorem clipBall_of_norm_le {D : ℝ} {x : E} (hx : ‖x‖ ≤ D) : clipBall D x = x := by
  rw [clipBall_def]
  rcases (norm_nonneg x).eq_or_lt with hx0 | hxpos
  · have hxzero : x = 0 := norm_eq_zero.mp hx0.symm
    simp [hxzero]
  · have hge : 1 ≤ D / ‖x‖ := (one_le_div₀ hxpos).mpr hx
    rw [min_eq_right hge, one_smul]

/-- Outside the closed ball `D < ‖x‖`, `clipBall D` rescales radially by `D / ‖x‖`. -/
theorem clipBall_of_lt_norm {D : ℝ} {x : E} (hx : D < ‖x‖) :
    clipBall D x = (D / ‖x‖) • x := by
  rw [clipBall_def]
  rcases (norm_nonneg x).eq_or_lt with hx0 | hxpos
  · have hxzero : x = 0 := norm_eq_zero.mp hx0.symm
    simp [hxzero]
  · have hle : D / ‖x‖ ≤ 1 := (div_le_one hxpos).mpr hx.le
    rw [min_eq_left hle]

private lemma clipBall_eq_projClosedBall_aux (D : ℝ) (x : E) :
    clipBall D x = TauCeti.projClosedBall 0 D x := by
  by_cases hx : ‖x‖ ≤ D
  · rw [clipBall_of_norm_le hx, TauCeti.projClosedBall_of_norm_sub_le (by simpa using hx)]
  · have hlt : D < ‖x‖ := not_le.mp hx
    rw [clipBall_of_lt_norm hlt,
      TauCeti.projClosedBall_of_lt_norm_sub (by simpa using hlt)]
    simp

/-- For `0 ≤ D`, `clipBall D x` coincides with `TauCeti.projClosedBall 0 D x`. -/
theorem clipBall_eq_projClosedBall {D : ℝ} (hD : 0 ≤ D) (x : E) :
    clipBall D x = TauCeti.projClosedBall 0 D x := by
  by_cases hx : ‖x‖ ≤ D
  · rw [clipBall_of_norm_le hx, TauCeti.projClosedBall_of_norm_sub_le (by simpa using hx)]
  · have hlt : D < ‖x‖ := not_le.mp hx
    have hxpos : 0 < ‖x‖ := hD.trans_lt hlt
    rw [clipBall_of_lt_norm hlt,
      TauCeti.projClosedBall_of_lt_norm_sub (by simpa using hlt)]
    simp

/-- For `0 ≤ D`, `clipBall D x` lies in `Metric.closedBall 0 D`. -/
theorem mem_closedBall_clipBall {D : ℝ} (hD : 0 ≤ D) (x : E) :
    clipBall D x ∈ Metric.closedBall (0 : E) D := by
  rw [clipBall_eq_projClosedBall hD x]
  exact TauCeti.mem_closedBall_projClosedBall hD x

/-- For `0 ≤ D`, `‖clipBall D x‖ ≤ D`. -/
theorem norm_clipBall_le {D : ℝ} (hD : 0 ≤ D) (x : E) : ‖clipBall D x‖ ≤ D := by
  simpa using mem_closedBall_clipBall hD x

/-- For `0 ≤ D`, clipping does not increase the norm: `‖clipBall D x‖ ≤ ‖x‖`. -/
theorem norm_clipBall_le_norm {D : ℝ} (hD : 0 ≤ D) (x : E) : ‖clipBall D x‖ ≤ ‖x‖ := by
  rw [clipBall_def, norm_smul, Real.norm_of_nonneg]
  · exact mul_le_of_le_one_left (norm_nonneg x) (min_le_right _ _)
  · exact le_min (div_nonneg hD (norm_nonneg x)) zero_le_one

/-- For `0 ≤ D`, `clipBall D` is globally continuous. -/
theorem continuous_clipBall {D : ℝ} (hD : 0 ≤ D) : Continuous (clipBall D : E → E) := by
  have heq : (clipBall D : E → E) = TauCeti.projClosedBall 0 D :=
    funext (clipBall_eq_projClosedBall hD)
  rw [heq]
  exact TauCeti.continuous_projClosedBall 0 hD

/-- For every `D : ℝ`, `clipBall D` is Borel measurable. -/
theorem measurable_clipBall [MeasurableSpace E] [BorelSpace E] (D : ℝ) :
    Measurable (clipBall D : E → E) := by
  have heq : (clipBall D : E → E) = TauCeti.projClosedBall 0 D :=
    funext (clipBall_eq_projClosedBall_aux D)
  rw [heq]
  exact TauCeti.measurable_projClosedBall 0 D

/-- Specialization of `clipBall` to `E = ℝ`: `clipBall D x = min (D / |x|) 1 * x`. -/
theorem clipBall_real_eq (D x : ℝ) : clipBall D x = min (D / |x|) 1 * x := by
  simp [clipBall_def, Real.norm_eq_abs]

end ClipBall

/-! ### Scale-free Follow-the-Regularized-Leader and adaptive regret -/

section ScaleFreeFTRL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scale-free Follow-the-Regularized-Leader iterate at round `t` with radius `D` and gradient
sequence `v`: `-clipBall D ((D / √(∑ s < t, ‖v s‖ ^ 2)) • ∑ s < t, v s)`. -/
noncomputable def scaleFreeFTRL (D : ℝ) (v : ℕ → E) (t : ℕ) : E :=
  -clipBall D ((D / Real.sqrt (∑ s ∈ Finset.range t, ‖v s‖ ^ 2)) • ∑ s ∈ Finset.range t, v s)

/-- Definitional formula for `Optimization.scaleFreeFTRL`. -/
theorem scaleFreeFTRL_def (D : ℝ) (v : ℕ → E) (t : ℕ) :
    scaleFreeFTRL D v t =
      -clipBall D ((D / Real.sqrt (∑ s ∈ Finset.range t, ‖v s‖ ^ 2)) •
        ∑ s ∈ Finset.range t, v s) :=
  rfl

/-- At round `0`, `scaleFreeFTRL D v 0 = 0`. -/
@[simp, grind =]
theorem scaleFreeFTRL_zero (D : ℝ) (v : ℕ → E) : scaleFreeFTRL D v 0 = 0 := by
  simp [scaleFreeFTRL_def]

/-- Congruence of `scaleFreeFTRL` on prefix gradients `s < t`. -/
theorem scaleFreeFTRL_congr {D : ℝ} {v₁ v₂ : ℕ → E} {t : ℕ}
    (hv : ∀ s < t, v₁ s = v₂ s) :
    scaleFreeFTRL D v₁ t = scaleFreeFTRL D v₂ t := by
  simp only [scaleFreeFTRL_def]
  have h1 : ∑ s ∈ Finset.range t, ‖v₁ s‖ ^ 2 = ∑ s ∈ Finset.range t, ‖v₂ s‖ ^ 2 :=
    Finset.sum_congr rfl fun s hs ↦ by rw [hv s (Finset.mem_range.mp hs)]
  have h2 : ∑ s ∈ Finset.range t, v₁ s = ∑ s ∈ Finset.range t, v₂ s :=
    Finset.sum_congr rfl fun s hs ↦ hv s (Finset.mem_range.mp hs)
  rw [h1, h2]

/-- Whenever the cumulative squared gradient norm vanishes, `scaleFreeFTRL` returns `0`. -/
theorem scaleFreeFTRL_of_sum_norm_sq_eq_zero (D : ℝ) {v : ℕ → E} {t : ℕ}
    (hsum : ∑ s ∈ Finset.range t, ‖v s‖ ^ 2 = 0) :
    scaleFreeFTRL D v t = 0 := by
  rw [scaleFreeFTRL_def, hsum, Real.sqrt_zero, div_zero, zero_smul, clipBall_zero, neg_zero]

/-- For `0 ≤ D`, every iterate of `scaleFreeFTRL` lies inside the closed ball of radius `D`. -/
theorem norm_scaleFreeFTRL_le {D : ℝ} (hD : 0 ≤ D) (v : ℕ → E) (t : ℕ) :
    ‖scaleFreeFTRL D v t‖ ≤ D := by
  rw [scaleFreeFTRL_def, norm_neg]
  exact norm_clipBall_le hD _

/-- For `0 ≤ D`, `scaleFreeFTRL D v t ∈ Metric.closedBall 0 D`. -/
theorem mem_closedBall_scaleFreeFTRL {D : ℝ} (hD : 0 ≤ D) (v : ℕ → E) (t : ℕ) :
    scaleFreeFTRL D v t ∈ Metric.closedBall (0 : E) D := by
  simpa using norm_scaleFreeFTRL_le hD v t

/-- **Scale invariance**: rescaling all gradients by `c > 0` leaves `scaleFreeFTRL` unchanged. -/
theorem scaleFreeFTRL_const_smul (D : ℝ) {c : ℝ} (hc : 0 < c) (v : ℕ → E) (t : ℕ) :
    scaleFreeFTRL D (fun s ↦ c • v s) t = scaleFreeFTRL D v t := by
  rw [scaleFreeFTRL_def, scaleFreeFTRL_def]
  have hnorm_sq : ∑ s ∈ Finset.range t, ‖c • v s‖ ^ 2 =
      c ^ 2 * ∑ s ∈ Finset.range t, ‖v s‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
  have hsqrt : Real.sqrt (∑ s ∈ Finset.range t, ‖c • v s‖ ^ 2) =
      c * Real.sqrt (∑ s ∈ Finset.range t, ‖v s‖ ^ 2) := by
    rw [hnorm_sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hvec : ∑ s ∈ Finset.range t, c • v s = c • ∑ s ∈ Finset.range t, v s := by
    rw [← Finset.smul_sum]
  rw [hsqrt, hvec, smul_smul]
  congr 2
  rcases eq_or_ne (Real.sqrt (∑ s ∈ Finset.range t, ‖v s‖ ^ 2)) 0 with h0 | hne
  · simp [h0]
  · have heq : D / (c * Real.sqrt (∑ s ∈ Finset.range t, ‖v s‖ ^ 2)) * c =
        D / Real.sqrt (∑ s ∈ Finset.range t, ‖v s‖ ^ 2) := by
      field_simp [hc.ne', hne]
    rw [heq]

/-- Joint Borel measurability of `scaleFreeFTRL` in the first `t` gradients `Fin t → E`, assuming
`MeasurableAdd₂ E` (automatically satisfied on second-countable or finite-dimensional spaces). -/
theorem measurable_scaleFreeFTRL [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (D : ℝ) (t : ℕ) :
    Measurable fun (vs : Fin t → E) ↦
      scaleFreeFTRL D (fun s ↦ if h : s < t then vs ⟨s, h⟩ else 0) t := by
  simp only [scaleFreeFTRL_def]
  have hcoord : ∀ s ∈ Finset.range t,
      Measurable fun vs : Fin t → E ↦ if h : s < t then vs ⟨s, h⟩ else (0 : E) := by
    intro s hs
    have hst : s < t := Finset.mem_range.mp hs
    simp only [hst, ↓reduceDIte]
    exact measurable_pi_apply (⟨s, hst⟩ : Fin t)
  have hvec : Measurable fun vs : Fin t → E ↦
      ∑ s ∈ Finset.range t, if h : s < t then vs ⟨s, h⟩ else (0 : E) :=
    Finset.measurable_fun_sum _ hcoord
  have hnorm : Measurable fun vs : Fin t → E ↦
      ∑ s ∈ Finset.range t, ‖if h : s < t then vs ⟨s, h⟩ else (0 : E)‖ ^ 2 :=
    Finset.measurable_fun_sum _ fun s hs ↦
      ((continuous_norm.measurable.comp (hcoord s hs)).pow_const 2)
  have hcoeff : Measurable fun vs : Fin t → E ↦
      D / Real.sqrt (∑ s ∈ Finset.range t, ‖if h : s < t then vs ⟨s, h⟩ else (0 : E)‖ ^ 2) :=
    measurable_const.div (Real.continuous_sqrt.measurable.comp hnorm)
  exact continuous_neg.measurable.comp ((measurable_clipBall D).comp (hcoeff.smul hvec))

/-- Variational FTRL potential objective at round `t` for radius `D > 0`:
`z ↦ (√(∑ s < t, ‖v s‖ ^ 2) / (2 * D)) * ‖z‖ ^ 2 + ∑ s < t, ⟪v s, z⟫`. -/
noncomputable def scaleFreeFTRLObj (D : ℝ) (v : ℕ → E) (t : ℕ) (z : E) : ℝ :=
  (Real.sqrt (∑ s ∈ Finset.range t, ‖v s‖ ^ 2) / (2 * D)) * ‖z‖ ^ 2 +
    ∑ s ∈ Finset.range t, ⟪v s, z⟫

/-- Definitional formula for `Optimization.scaleFreeFTRLObj`. -/
theorem scaleFreeFTRLObj_def (D : ℝ) (v : ℕ → E) (t : ℕ) :
    scaleFreeFTRLObj D v t = fun z ↦
      (Real.sqrt (∑ s ∈ Finset.range t, ‖v s‖ ^ 2) / (2 * D)) * ‖z‖ ^ 2 +
        ∑ s ∈ Finset.range t, ⟪v s, z⟫ :=
  rfl

/-- Pointwise evaluation of `Optimization.scaleFreeFTRLObj`. -/
@[simp, grind =]
theorem scaleFreeFTRLObj_apply (D : ℝ) (v : ℕ → E) (t : ℕ) (z : E) :
    scaleFreeFTRLObj D v t z =
      (Real.sqrt (∑ s ∈ Finset.range t, ‖v s‖ ^ 2) / (2 * D)) * ‖z‖ ^ 2 +
        ∑ s ∈ Finset.range t, ⟪v s, z⟫ :=
  rfl

private lemma scaleFreeFTRLObj_complete_square {D : ℝ} (hD : 0 < D) (v : ℕ → E) (t : ℕ)
    (hpos : 0 < ∑ s ∈ Finset.range t, ‖v s‖ ^ 2) (z : E) :
    let A := Real.sqrt (∑ s ∈ Finset.range t, ‖v s‖ ^ 2)
    let x₀ := -(D / A) • ∑ s ∈ Finset.range t, v s
    scaleFreeFTRLObj D v t z = (A / (2 * D)) * ‖z - x₀‖ ^ 2 - (A / (2 * D)) * ‖x₀‖ ^ 2 := by
  intro A x₀
  have hA : 0 < A := Real.sqrt_pos.mpr hpos
  have hsub : ‖z - x₀‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, x₀⟫ + ‖x₀‖ ^ 2 := norm_sub_sq_real z x₀
  have hinner : ⟪z, x₀⟫ = -(D / A) * ∑ s ∈ Finset.range t, ⟪v s, z⟫ := by
    simp only [x₀, real_inner_smul_right, real_inner_comm z, inner_sum]
  rw [scaleFreeFTRLObj_apply, hsub, hinner]
  change (A / (2 * D)) * ‖z‖ ^ 2 + ∑ s ∈ Finset.range t, ⟪v s, z⟫ =
    (A / (2 * D)) * (‖z‖ ^ 2 - 2 * (-(D / A) * ∑ s ∈ Finset.range t, ⟪v s, z⟫) + ‖x₀‖ ^ 2) -
      (A / (2 * D)) * ‖x₀‖ ^ 2
  field_simp [hD.ne', hA.ne']
  ring

/-- **Variational characterization of `scaleFreeFTRL`**: for `D > 0`, `scaleFreeFTRL D v t`
minimizes `scaleFreeFTRLObj D v t` over `Metric.closedBall 0 D`. -/
theorem isMinOn_scaleFreeFTRLObj {D : ℝ} (hD : 0 < D) (v : ℕ → E) (t : ℕ) :
    IsMinOn (scaleFreeFTRLObj D v t) (Metric.closedBall 0 D) (scaleFreeFTRL D v t) := by
  intro y hy
  change scaleFreeFTRLObj D v t (scaleFreeFTRL D v t) ≤ scaleFreeFTRLObj D v t y
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.range t, ‖v s‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hsum_nn.eq_or_lt with h0 | hpos
  · have hv0 : ∀ s ∈ Finset.range t, v s = 0 := by
      intro s hs
      have hsq : ‖v s‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0.symm s hs
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hzero_obj : ∀ z : E, scaleFreeFTRLObj D v t z = 0 := fun z ↦ by
      rw [scaleFreeFTRLObj_apply, ← h0, Real.sqrt_zero, zero_div, zero_mul, zero_add]
      exact Finset.sum_eq_zero fun s hs ↦ by rw [hv0 s hs, inner_zero_left]
    rw [hzero_obj, hzero_obj]
  · set A := Real.sqrt (∑ s ∈ Finset.range t, ‖v s‖ ^ 2)
    set x₀ := -(D / A) • ∑ s ∈ Finset.range t, v s
    have hA : 0 < A := Real.sqrt_pos.mpr hpos
    have hz : scaleFreeFTRL D v t = TauCeti.projClosedBall 0 D x₀ := by
      rw [scaleFreeFTRL_def, ← clipBall_neg, ← neg_smul, clipBall_eq_projClosedBall hD.le]
    have hfirm := TauCeti.norm_projClosedBall_sub_sq_add_norm_sq_le 0 D x₀ hy
    have hproj : ‖TauCeti.projClosedBall 0 D x₀ - x₀‖ ^ 2 ≤ ‖y - x₀‖ ^ 2 := by
      rw [norm_sub_rev (TauCeti.projClosedBall 0 D x₀) x₀, norm_sub_rev y x₀]
      linarith [sq_nonneg ‖TauCeti.projClosedBall 0 D x₀ - y‖]
    rw [scaleFreeFTRLObj_complete_square hD v t hpos,
      scaleFreeFTRLObj_complete_square hD v t hpos, hz]
    have hcoeff : 0 ≤ A / (2 * D) := by positivity
    linarith [mul_le_mul_of_nonneg_left hproj hcoeff]

/-- Strong-convexity variational optimality inequality for `scaleFreeFTRLObj`: for `D > 0`
and every `y ∈ Metric.closedBall 0 D`, `scaleFreeFTRL D v t` satisfies
`Φ_t(z_t) + (A_t / (2D)) ‖z_t - y‖^2 ≤ Φ_t(y)`. -/
theorem scaleFreeFTRLObj_add_norm_sq_le {D : ℝ} (hD : 0 < D) (v : ℕ → E) (t : ℕ)
    {y : E} (hy : y ∈ Metric.closedBall (0 : E) D) :
    scaleFreeFTRLObj D v t (scaleFreeFTRL D v t) +
        (Real.sqrt (∑ s ∈ Finset.range t, ‖v s‖ ^ 2) / (2 * D)) *
          ‖scaleFreeFTRL D v t - y‖ ^ 2 ≤
      scaleFreeFTRLObj D v t y := by
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.range t, ‖v s‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hsum_nn.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero, zero_div, zero_mul, add_zero]
    exact isMinOn_scaleFreeFTRLObj hD v t hy
  · set A := Real.sqrt (∑ s ∈ Finset.range t, ‖v s‖ ^ 2)
    have hA : 0 < A := Real.sqrt_pos.mpr hpos
    set w := scaleFreeFTRL D v t
    have hw_mem : w ∈ Metric.closedBall (0 : E) D := mem_closedBall_scaleFreeFTRL hD.le v t
    let φ : E → ℝ := fun z ↦ (2 * D / A) * ∑ s ∈ Finset.range t, ⟪v s, z⟫
    have hφ_conv : ConvexOn ℝ (Metric.closedBall (0 : E) D) φ := by
      refine ⟨convex_closedBall 0 D, fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩
      simp only [φ, smul_eq_mul, inner_add_right, real_inner_smul_right,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      ring_nf
      exact le_rfl
    have hmin_φ : IsMinOn (fun z ↦ φ z + ‖z - 0‖ ^ 2) (Metric.closedBall (0 : E) D) w := by
      intro z hz
      change (fun q ↦ φ q + ‖q - 0‖ ^ 2) w ≤ (fun q ↦ φ q + ‖q - 0‖ ^ 2) z
      have hmin := isMinOn_scaleFreeFTRLObj hD v t hz
      change scaleFreeFTRLObj D v t w ≤ scaleFreeFTRLObj D v t z at hmin
      have hscale : ∀ q : E, scaleFreeFTRLObj D v t q = (A / (2 * D)) * (φ q + ‖q - 0‖ ^ 2) := by
        intro q
        simp only [scaleFreeFTRLObj_apply, φ, sub_zero]
        field_simp [hD.ne', hA.ne']
        ring
      rw [hscale w, hscale z] at hmin
      exact le_of_mul_le_mul_left hmin (by positivity)
    have hvi := (isMinOn_add_norm_sq_iff hφ_conv hw_mem).mp hmin_φ y hy
    have hmul := mul_le_mul_of_nonneg_left hvi (show 0 ≤ A / (2 * D) by positivity)
    have hleft : (A / (2 * D)) * (φ w - φ y) =
        ∑ s ∈ Finset.range t, ⟪v s, w⟫ - ∑ s ∈ Finset.range t, ⟪v s, y⟫ := by
      simp only [φ]
      field_simp [hD.ne', hA.ne']
    have hright : (A / (2 * D)) * (‖y - 0‖ ^ 2 - ‖y - w‖ ^ 2 - ‖w - 0‖ ^ 2) =
        (A / (2 * D)) * ‖y‖ ^ 2 - (A / (2 * D)) * ‖w - y‖ ^ 2 -
          (A / (2 * D)) * ‖w‖ ^ 2 := by
      simp only [sub_zero, norm_sub_rev y w]
      ring
    rw [hleft, hright] at hmul
    simp only [scaleFreeFTRLObj_apply]
    linarith

private lemma min_two_mul_div_le_three_mul_sqrt_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min (2 * b) (b ^ 2 / (2 * a)) ≤ 3 * (Real.sqrt (a ^ 2 + b ^ 2) - a) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [hb]
  · have hsqrt_nn : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_nonneg _
    have hsq_sqrt : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 :=
      Real.sq_sqrt (by positivity)
    by_cases hba : b ≤ 4 * a
    · refine min_le_of_right_le ?_
      have hden : 0 < 6 * a := by positivity
      have hnonneg : 0 ≤ b ^ 2 / (6 * a) + a := by positivity
      have hsq : (b ^ 2 / (6 * a) + a) ^ 2 ≤ Real.sqrt (a ^ 2 + b ^ 2) ^ 2 := by
        rw [hsq_sqrt]
        have heq : (b ^ 2 / (6 * a) + a) ^ 2 =
            a ^ 2 + b ^ 2 + b ^ 2 * (b ^ 2 - 24 * a ^ 2) / (36 * a ^ 2) := by
          field_simp [ha_pos.ne']
          ring
        rw [heq]
        have hb2 : b ^ 2 ≤ 16 * a ^ 2 := by nlinarith
        have hnum : b ^ 2 * (b ^ 2 - 24 * a ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) (by nlinarith)
        have hdiv : b ^ 2 * (b ^ 2 - 24 * a ^ 2) / (36 * a ^ 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
        linarith
      have hroot : b ^ 2 / (6 * a) + a ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
        nlinarith [sq_nonneg (Real.sqrt (a ^ 2 + b ^ 2) - (b ^ 2 / (6 * a) + a))]
      linarith [show b ^ 2 / (2 * a) = 3 * (b ^ 2 / (6 * a)) by ring]
    · refine min_le_of_left_le ?_
      have hab : 4 * a < b := not_le.mp hba
      have hsq : (2 * b + 3 * a) ^ 2 ≤ (3 * Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
        rw [mul_pow, hsq_sqrt]
        nlinarith
      have hroot : 2 * b + 3 * a ≤ 3 * Real.sqrt (a ^ 2 + b ^ 2) := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 3) hsqrt_nn]
      linarith

private lemma inner_sub_quad_le_three_mul {D a b : ℝ} (hD : 0 < D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {v d : E} (hv : ‖v‖ = b) (hd : ‖d‖ ≤ 2 * D) :
    ⟪v, d⟫ - (a / (2 * D)) * ‖d‖ ^ 2 ≤ 3 * D * (Real.sqrt (a ^ 2 + b ^ 2) - a) := by
  have hcs : ⟪v, d⟫ ≤ b * ‖d‖ := by
    rw [← hv]
    exact real_inner_le_norm v d
  rcases ha.eq_or_lt with rfl | ha_pos
  · have h1 : b * ‖d‖ ≤ b * (2 * D) := mul_le_mul_of_nonneg_left hd hb
    have h2 : Real.sqrt (0 ^ 2 + b ^ 2) = b := by
      rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq hb]
    rw [zero_div, zero_mul, sub_zero, h2, sub_zero]
    linarith [mul_nonneg hb hD.le]
  · have hcase1 : ⟪v, d⟫ - (a / (2 * D)) * ‖d‖ ^ 2 ≤ D * (2 * b) := by
      have hq : 0 ≤ (a / (2 * D)) * ‖d‖ ^ 2 := by positivity
      have h1 : b * ‖d‖ ≤ b * (2 * D) := mul_le_mul_of_nonneg_left hd hb
      linarith
    have hcase2 : ⟪v, d⟫ - (a / (2 * D)) * ‖d‖ ^ 2 ≤ D * (b ^ 2 / (2 * a)) := by
      have hsq : 0 ≤ (a * ‖d‖ - D * b) ^ 2 := sq_nonneg _
      have h2Da : 0 < 2 * D * a := by positivity
      have hstep : b * ‖d‖ - (a / (2 * D)) * ‖d‖ ^ 2 ≤ D * (b ^ 2 / (2 * a)) := by
        rw [← mul_le_mul_iff_left₀ h2Da]
        have hlhs : (b * ‖d‖ - (a / (2 * D)) * ‖d‖ ^ 2) * (2 * D * a) =
            2 * D * a * b * ‖d‖ - a ^ 2 * ‖d‖ ^ 2 := by
          field_simp [hD.ne']
        have hrhs : D * (b ^ 2 / (2 * a)) * (2 * D * a) = D ^ 2 * b ^ 2 := by
          field_simp [ha_pos.ne']
        rw [hlhs, hrhs]
        nlinarith
      linarith
    have hmin : ⟪v, d⟫ - (a / (2 * D)) * ‖d‖ ^ 2 ≤ D * min (2 * b) (b ^ 2 / (2 * a)) := by
      rw [mul_min_of_nonneg _ _ hD.le]
      exact le_min hcase1 hcase2
    have hmin3 := mul_le_mul_of_nonneg_left (min_two_mul_div_le_three_mul_sqrt_sub ha hb) hD.le
    linarith

/-- **Gradient-adaptive regret bound for `scaleFreeFTRL` (`7 / 2` constant)**: for any `0 ≤ D`,
`T : ℕ`, `v : ℕ → E`, and `u : E` with `‖u‖ ≤ D`,
`∑ t ∈ Finset.range T, ⟪v t, scaleFreeFTRL D v t - u⟫ ≤`
`(7 / 2) * D * √(∑ t ∈ Finset.range T, ‖v t‖ ^ 2)`. -/
theorem scaleFreeFTRL_regret_le_seven_halves {D : ℝ} (hD : 0 ≤ D) (T : ℕ) (v : ℕ → E) {u : E}
    (hu : ‖u‖ ≤ D) :
    ∑ t ∈ Finset.range T, ⟪v t, scaleFreeFTRL D v t - u⟫ ≤
      (7 / 2 : ℝ) * D * Real.sqrt (∑ t ∈ Finset.range T, ‖v t‖ ^ 2) := by
  rcases hD.eq_or_lt with rfl | hD_pos
  · have hu0 : u = 0 := norm_eq_zero.mp (le_antisymm hu (norm_nonneg u))
    have hsum0 : ∑ t ∈ Finset.range T, ⟪v t, scaleFreeFTRL 0 v t - u⟫ = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        have hz : scaleFreeFTRL 0 v t = 0 :=
          norm_eq_zero.mp (le_antisymm (norm_scaleFreeFTRL_le le_rfl v t) (norm_nonneg _))
        rw [hz, hu0, sub_zero, inner_zero_right]
    simp [hsum0]
  · let z : ℕ → E := scaleFreeFTRL D v
    let A : ℕ → ℝ := fun t ↦ Real.sqrt (∑ s ∈ Finset.range t, ‖v s‖ ^ 2)
    let Φ : ℕ → E → ℝ := scaleFreeFTRLObj D v
    have hA_mono : ∀ t : ℕ, A t ≤ A (t + 1) := fun t ↦ by
      apply Real.sqrt_le_sqrt
      rw [Finset.sum_range_succ]
      linarith [sq_nonneg ‖v t‖]
    have hstep_le : ∀ t : ℕ, ⟪v t, z t - u⟫ ≤
        (Φ (t + 1) (z (t + 1)) - Φ t (z t)) - ⟪v t, u⟫ +
          3 * D * (A (t + 1) - A t) := by
      intro t
      have hz_next_mem : z (t + 1) ∈ Metric.closedBall (0 : E) D :=
        mem_closedBall_scaleFreeFTRL hD v (t + 1)
      have hsc := scaleFreeFTRLObj_add_norm_sq_le hD_pos v t hz_next_mem
      have hΦ_diff : Φ (t + 1) (z (t + 1)) - Φ t (z (t + 1)) =
          ((A (t + 1) - A t) / (2 * D)) * ‖z (t + 1)‖ ^ 2 + ⟪v t, z (t + 1)⟫ := by
        simp only [Φ, scaleFreeFTRLObj_apply, A, Finset.sum_range_succ]
        ring
      have hreg_nn : 0 ≤ ((A (t + 1) - A t) / (2 * D)) * ‖z (t + 1)‖ ^ 2 :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr (hA_mono t)) (by positivity)) (sq_nonneg _)
      have hd_bd : ‖z t - z (t + 1)‖ ≤ 2 * D := by
        have h1 : ‖z t‖ ≤ D := norm_scaleFreeFTRL_le hD v t
        have h2 : ‖z (t + 1)‖ ≤ D := norm_scaleFreeFTRL_le hD v (t + 1)
        exact (norm_sub_le (z t) (z (t + 1))).trans (by linarith)
      have hA_succ : A (t + 1) = Real.sqrt ((A t) ^ 2 + ‖v t‖ ^ 2) := by
        have hsqA : (A t) ^ 2 = ∑ s ∈ Finset.range t, ‖v s‖ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        simp only [A, Finset.sum_range_succ, hsqA]
      have hquad := inner_sub_quad_le_three_mul hD_pos (Real.sqrt_nonneg _) (norm_nonneg (v t))
        (a := A t) (b := ‖v t‖) (v := v t) (d := z t - z (t + 1)) rfl hd_bd
      rw [← hA_succ] at hquad
      have hsplit : ⟪v t, z t - u⟫ =
          ⟪v t, z t - z (t + 1)⟫ + ⟪v t, z (t + 1)⟫ - ⟪v t, u⟫ := by
        have hvec : z t - u = (z t - z (t + 1)) + z (t + 1) - u := by abel
        rw [hvec, inner_sub_right, inner_add_right]
      change Φ t (z t) + (A t / (2 * D)) * ‖z t - z (t + 1)‖ ^ 2 ≤ Φ t (z (t + 1)) at hsc
      linarith
    have hsum_step : ∑ t ∈ Finset.range T, ⟪v t, z t - u⟫ ≤
        ∑ t ∈ Finset.range T, (Φ (t + 1) (z (t + 1)) - Φ t (z t)) -
          ∑ t ∈ Finset.range T, ⟪v t, u⟫ +
          ∑ t ∈ Finset.range T, 3 * D * (A (t + 1) - A t) := by
      have h := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦ hstep_le t
      simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib] using h
    have htelΦ : ∑ t ∈ Finset.range T, (Φ (t + 1) (z (t + 1)) - Φ t (z t)) =
        Φ T (z T) - Φ 0 (z 0) :=
      Finset.sum_range_sub (fun t ↦ Φ t (z t)) T
    have hΦ0 : Φ 0 (z 0) = 0 := by simp [Φ, scaleFreeFTRLObj_apply]
    have hΦT_le : Φ T (z T) ≤ Φ T u := isMinOn_scaleFreeFTRLObj hD_pos v T (by simpa using hu)
    have hΦTu : Φ T u ≤ (1 / 2 : ℝ) * D * A T + ∑ t ∈ Finset.range T, ⟪v t, u⟫ := by
      simp only [Φ, scaleFreeFTRLObj_apply, A]
      have hu2 : ‖u‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
      have hterm : (Real.sqrt (∑ s ∈ Finset.range T, ‖v s‖ ^ 2) / (2 * D)) * ‖u‖ ^ 2 ≤
          (Real.sqrt (∑ s ∈ Finset.range T, ‖v s‖ ^ 2) / (2 * D)) * D ^ 2 :=
        mul_le_mul_of_nonneg_left hu2 (by positivity)
      have heq : (Real.sqrt (∑ s ∈ Finset.range T, ‖v s‖ ^ 2) / (2 * D)) * D ^ 2 =
          (1 / 2 : ℝ) * D * Real.sqrt (∑ s ∈ Finset.range T, ‖v s‖ ^ 2) := by
        field_simp [hD_pos.ne']
      linarith
    have htelA : ∑ t ∈ Finset.range T, 3 * D * (A (t + 1) - A t) = 3 * D * A T := by
      rw [← Finset.mul_sum, Finset.sum_range_sub A T]
      have hA0 : A 0 = 0 := by simp [A]
      rw [hA0, sub_zero]
    rw [htelΦ, hΦ0, sub_zero, htelA] at hsum_step
    have hfin : ∑ t ∈ Finset.range T, ⟪v t, z t - u⟫ ≤
        (1 / 2 : ℝ) * D * A T + 3 * D * A T := by linarith
    have hcoef : (1 / 2 : ℝ) * D * A T + 3 * D * A T = (7 / 2 : ℝ) * D * A T := by ring
    simpa only [z, A, hcoef] using hfin

/-- **Gradient-adaptive regret bound for `scaleFreeFTRL` (`4` constant)**: for any `0 ≤ D`,
`T : ℕ`, `v : ℕ → E`, and `u : E` with `‖u‖ ≤ D`,
`∑ t ∈ Finset.range T, ⟪v t, scaleFreeFTRL D v t - u⟫ ≤`
`4 * D * √(∑ t ∈ Finset.range T, ‖v t‖ ^ 2)`. -/
theorem scaleFreeFTRL_regret_le {D : ℝ} (hD : 0 ≤ D) (T : ℕ) (v : ℕ → E) {u : E}
    (hu : ‖u‖ ≤ D) :
    ∑ t ∈ Finset.range T, ⟪v t, scaleFreeFTRL D v t - u⟫ ≤
      4 * D * Real.sqrt (∑ t ∈ Finset.range T, ‖v t‖ ^ 2) := by
  have hbase := scaleFreeFTRL_regret_le_seven_halves hD T v hu
  have hnn : 0 ≤ D * Real.sqrt (∑ t ∈ Finset.range T, ‖v t‖ ^ 2) :=
    mul_nonneg hD (Real.sqrt_nonneg _)
  linarith

end ScaleFreeFTRL

/-! ### Discounted regret and discounted scale-free FTRL -/

section DiscountedFTRL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exponentially discounted linear regret with discount factor `β`:
`∑ s < T, β ^ (T - 1 - s) * ⟪g s, z s - u⟫`. -/
noncomputable def discountedRegret (β : ℝ) (g z : ℕ → E) (T : ℕ) (u : E) : ℝ :=
  ∑ s ∈ Finset.range T, β ^ (T - 1 - s) * ⟪g s, z s - u⟫

/-- Definitional formula for `Optimization.discountedRegret`. -/
theorem discountedRegret_def (β : ℝ) (g z : ℕ → E) (T : ℕ) (u : E) :
    discountedRegret β g z T u =
      ∑ s ∈ Finset.range T, β ^ (T - 1 - s) * ⟪g s, z s - u⟫ :=
  rfl

/-- Over horizon `0`, `discountedRegret` is `0`. -/
@[simp, grind =]
theorem discountedRegret_zero (β : ℝ) (g z : ℕ → E) (u : E) :
    discountedRegret β g z 0 u = 0 := by
  simp [discountedRegret_def]

/-- Reduction of discounted regret to `β ^ T` times the unweighted regret of the rescaled
gradients `(β ^ (s + 1))⁻¹ • g s`, for any `β ≠ 0`. -/
theorem discountedRegret_eq_pow_mul_sum {β : ℝ} (hβ : β ≠ 0) (g z : ℕ → E) (T : ℕ) (u : E) :
    β ^ T * ∑ s ∈ Finset.range T, ⟪(β ^ (s + 1))⁻¹ • g s, z s - u⟫ =
      discountedRegret β g z T u := by
  rw [discountedRegret_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hst : s < T := Finset.mem_range.mp hs
  rw [real_inner_smul_left, ← mul_assoc]
  congr 1
  have hexp : T - 1 - s + (s + 1) = T := by omega
  have hpow : β ^ T * (β ^ (s + 1))⁻¹ = β ^ (T - 1 - s) := by
    conv_lhs => rw [← hexp, pow_add]
    field_simp [pow_ne_zero (s + 1) hβ]
  exact hpow

/-- Discounted scale-free FTRL iterate: `scaleFreeFTRL` applied to the exponentially reweighted
gradient sequence `s ↦ (β ^ (s + 1))⁻¹ • g s`. -/
noncomputable def discountedFTRL (D β : ℝ) (g : ℕ → E) (t : ℕ) : E :=
  scaleFreeFTRL D (fun s ↦ (β ^ (s + 1))⁻¹ • g s) t

/-- Definitional formula for `Optimization.discountedFTRL`. -/
theorem discountedFTRL_def (D β : ℝ) (g : ℕ → E) (t : ℕ) :
    discountedFTRL D β g t = scaleFreeFTRL D (fun s ↦ (β ^ (s + 1))⁻¹ • g s) t :=
  rfl

/-- At round `0`, `discountedFTRL D β g 0 = 0`. -/
@[simp, grind =]
theorem discountedFTRL_zero (D β : ℝ) (g : ℕ → E) : discountedFTRL D β g 0 = 0 := by
  simp [discountedFTRL_def]

/-- For `0 ≤ D`, every iterate of `discountedFTRL` lies in the closed ball of radius `D`. -/
theorem norm_discountedFTRL_le {D : ℝ} (hD : 0 ≤ D) (β : ℝ) (g : ℕ → E) (t : ℕ) :
    ‖discountedFTRL D β g t‖ ≤ D :=
  norm_scaleFreeFTRL_le hD _ t

/-- Explicit weighted-gradient-sum clipping formula for `discountedFTRL` when `0 < β`:
`-clipBall D ((D / √(∑ s < t, β^(2*(t-1-s)) * ‖g s‖^2)) • ∑ s < t, β^(t-1-s) • g s)`. -/
theorem discountedFTRL_eq_neg_clipBall (D : ℝ) {β : ℝ} (hβ : 0 < β) (g : ℕ → E) (t : ℕ) :
    discountedFTRL D β g t =
      -clipBall D ((D / Real.sqrt (∑ s ∈ Finset.range t, β ^ (2 * (t - 1 - s)) * ‖g s‖ ^ 2)) •
        ∑ s ∈ Finset.range t, β ^ (t - 1 - s) • g s) := by
  rw [discountedFTRL_def]
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  · have hβt : 0 < β ^ t := pow_pos hβ t
    rw [← scaleFreeFTRL_const_smul D hβt]
    have hcongr : scaleFreeFTRL D (fun s ↦ β ^ t • (β ^ (s + 1))⁻¹ • g s) t =
        scaleFreeFTRL D (fun s ↦ β ^ (t - 1 - s) • g s) t := by
      refine scaleFreeFTRL_congr fun s hs ↦ ?_
      rw [smul_smul]
      have hexp : t - 1 - s + (s + 1) = t := by omega
      have hpow : β ^ t * (β ^ (s + 1))⁻¹ = β ^ (t - 1 - s) := by
        conv_lhs => rw [← hexp, pow_add]
        field_simp [pow_ne_zero (s + 1) hβ.ne']
      rw [hpow]
    rw [hcongr, scaleFreeFTRL_def]
    congr 2
    have hnorm_sum : ∑ s ∈ Finset.range t, ‖β ^ (t - 1 - s) • g s‖ ^ 2 =
        ∑ s ∈ Finset.range t, β ^ (2 * (t - 1 - s)) * ‖g s‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hβ.le _), mul_pow, ← pow_mul']
    rw [hnorm_sum]

/-- **Scale invariance**: rescaling all gradients by `c > 0` leaves `discountedFTRL` unchanged. -/
theorem discountedFTRL_const_smul (D β : ℝ) {c : ℝ} (hc : 0 < c) (g : ℕ → E) (t : ℕ) :
    discountedFTRL D β (fun s ↦ c • g s) t = discountedFTRL D β g t := by
  simp only [discountedFTRL_def]
  have heq : (fun s ↦ (β ^ (s + 1))⁻¹ • (c • g s)) =
      (fun s ↦ c • ((β ^ (s + 1))⁻¹ • g s)) := by
    ext s
    exact smul_comm _ _ _
  rw [heq]
  exact scaleFreeFTRL_const_smul D hc _ t

/-- Joint Borel measurability of `discountedFTRL` in the first `t` gradients `Fin t → E`, assuming
`MeasurableAdd₂ E` (automatically satisfied on second-countable or finite-dimensional spaces). -/
theorem measurable_discountedFTRL [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (D β : ℝ) (t : ℕ) :
    Measurable fun (gs : Fin t → E) ↦
      discountedFTRL D β (fun s ↦ if h : s < t then gs ⟨s, h⟩ else 0) t := by
  let scale : (Fin t → E) → (Fin t → E) := fun gs s ↦ (β ^ ((s : ℕ) + 1))⁻¹ • gs s
  have hscale : Measurable scale :=
    Measurable.of_eval fun s ↦ (measurable_pi_apply s).const_smul _
  have hcomp := (measurable_scaleFreeFTRL D t).comp hscale
  have heq : (fun gs : Fin t → E ↦
      discountedFTRL D β (fun s ↦ if h : s < t then gs ⟨s, h⟩ else 0) t) =
      (fun gs : Fin t → E ↦
        scaleFreeFTRL D (fun s ↦ if h : s < t then scale gs ⟨s, h⟩ else 0) t) := by
    ext gs
    rw [discountedFTRL_def]
    refine scaleFreeFTRL_congr fun s hs ↦ ?_
    simp [scale, hs]
  rw [heq]
  exact hcomp

/-- **Discounted gradient-adaptive regret bound (`7 / 2` constant)**: for `0 ≤ D`, `0 < β`,
`T : ℕ`, `g : ℕ → E`, and `u : E` with `‖u‖ ≤ D`,
`discountedRegret β g (discountedFTRL D β g) T u ≤`
`(7 / 2) * D * √(∑ t < T, β ^ (2 * (T - 1 - t)) * ‖g t‖ ^ 2)`. -/
theorem discountedFTRL_regret_le_seven_halves {D β : ℝ} (hD : 0 ≤ D) (hβ : 0 < β) (T : ℕ)
    (g : ℕ → E) {u : E} (hu : ‖u‖ ≤ D) :
    discountedRegret β g (discountedFTRL D β g) T u ≤
      (7 / 2 : ℝ) * D * Real.sqrt (∑ t ∈ Finset.range T, β ^ (2 * (T - 1 - t)) * ‖g t‖ ^ 2) := by
  let v : ℕ → E := fun s ↦ (β ^ (s + 1))⁻¹ • g s
  have hβT : 0 < β ^ T := pow_pos hβ T
  rw [← discountedRegret_eq_pow_mul_sum hβ.ne']
  have hbase := scaleFreeFTRL_regret_le_seven_halves hD T v hu
  have hmul := mul_le_mul_of_nonneg_left hbase hβT.le
  have hsum_eq : ∑ t ∈ Finset.range T, β ^ (2 * (T - 1 - t)) * ‖g t‖ ^ 2 =
      (β ^ T) ^ 2 * ∑ t ∈ Finset.range T, ‖v t‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htT : t < T := Finset.mem_range.mp ht
    simp only [v, norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg hβ.le, mul_pow]
    have hexp : T - 1 - t + (t + 1) = T := by omega
    have hpow : β ^ T * (β ^ (t + 1))⁻¹ = β ^ (T - 1 - t) := by
      conv_lhs => rw [← hexp, pow_add]
      field_simp [pow_ne_zero (t + 1) hβ.ne']
    have hsq : (β ^ T) ^ 2 * ((β ^ (t + 1))⁻¹) ^ 2 = β ^ (2 * (T - 1 - t)) := by
      calc (β ^ T) ^ 2 * ((β ^ (t + 1))⁻¹) ^ 2
          = (β ^ T * (β ^ (t + 1))⁻¹) ^ 2 := by ring
      _ = (β ^ (T - 1 - t)) ^ 2 := by rw [hpow]
      _ = β ^ (2 * (T - 1 - t)) := by rw [← pow_mul']
    rw [← mul_assoc, hsq]
  have hsqrt_eq : β ^ T * Real.sqrt (∑ t ∈ Finset.range T, ‖v t‖ ^ 2) =
      Real.sqrt (∑ t ∈ Finset.range T, β ^ (2 * (T - 1 - t)) * ‖g t‖ ^ 2) := by
    rw [hsum_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβT.le]
  calc
    β ^ T * ∑ s ∈ Finset.range T, ⟪v s, discountedFTRL D β g s - u⟫
        ≤ β ^ T * ((7 / 2 : ℝ) * D * Real.sqrt (∑ t ∈ Finset.range T, ‖v t‖ ^ 2)) := hmul
    _ = (7 / 2 : ℝ) * D * (β ^ T * Real.sqrt (∑ t ∈ Finset.range T, ‖v t‖ ^ 2)) := by ring
    _ = (7 / 2 : ℝ) * D *
          Real.sqrt (∑ t ∈ Finset.range T, β ^ (2 * (T - 1 - t)) * ‖g t‖ ^ 2) := by
        rw [hsqrt_eq]

/-- **Discounted gradient-adaptive regret bound (`4` constant)**: for `0 ≤ D`, `0 < β`,
`T : ℕ`, `g : ℕ → E`, and `u : E` with `‖u‖ ≤ D`,
`discountedRegret β g (discountedFTRL D β g) T u ≤`
`4 * D * √(∑ t < T, β ^ (2 * (T - 1 - t)) * ‖g t‖ ^ 2)`. -/
theorem discountedFTRL_regret_le {D β : ℝ} (hD : 0 ≤ D) (hβ : 0 < β) (T : ℕ) (g : ℕ → E)
    {u : E} (hu : ‖u‖ ≤ D) :
    discountedRegret β g (discountedFTRL D β g) T u ≤
      4 * D * Real.sqrt (∑ t ∈ Finset.range T, β ^ (2 * (T - 1 - t)) * ‖g t‖ ^ 2) := by
  have hbase := discountedFTRL_regret_le_seven_halves hD hβ T g hu
  have hnn : 0 ≤ D * Real.sqrt (∑ t ∈ Finset.range T, β ^ (2 * (T - 1 - t)) * ‖g t‖ ^ 2) :=
    mul_nonneg hD (Real.sqrt_nonneg _)
  linarith

end DiscountedFTRL

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: with `D = 1`, `β = 1 / 2`, `T = 2`,
non-collinear gradients `g 0 = 2 • e₀`, `g 1 = 2 • e₀ + e₁`, and `u = (1 / 2) • e₀ + (1 / 2) • e₁`,
clipping strictly activates at round `t = 2` (unclipped norm `√(5 / 3) > 1`), and
`discountedFTRL_regret_le` holds. -/
theorem discountedFTRL_finTwo_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let g : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ if t = 0 then (2 : ℝ) • e₀ else (2 : ℝ) • e₀ + e₁
    let u : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁
    let D : ℝ := 1
    let β : ℝ := 1 / 2
    let unclipped₂ :=
      (D / Real.sqrt (∑ s ∈ Finset.range 2, β ^ (2 * (2 - 1 - s)) * ‖g s‖ ^ 2)) •
        ∑ s ∈ Finset.range 2, β ^ (2 - 1 - s) • g s
    D < ‖unclipped₂‖ ∧
      discountedRegret β g (discountedFTRL D β g) 2 u ≤
        4 * D * Real.sqrt (∑ t ∈ Finset.range 2, β ^ (2 * (2 - 1 - t)) * ‖g t‖ ^ 2) := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then (2 : ℝ) • e₀ else (2 : ℝ) • e₀ + e₁
  let u : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁
  have he0_norm : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
  have he1_norm : ‖e₁‖ ^ 2 = 1 := by simp [e₁]
  have he01_inner : ⟪e₀, e₁⟫ = 0 := by
    simp [e₀, e₁, PiLp.inner_apply]
  have hg0_norm_sq : ‖g 0‖ ^ 2 = 4 := by
    simp only [g, ↓reduceIte, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow,
      he0_norm]
    norm_num
  have hg1_norm_sq : ‖g 1‖ ^ 2 = 5 := by
    have hg1 : g 1 = (2 : ℝ) • e₀ + e₁ := by simp [g]
    rw [hg1, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      inner_smul_left, he01_inner, mul_pow, he0_norm, he1_norm]
    norm_num
  have hsum_sq : ∑ s ∈ Finset.range 2, (1 / 2 : ℝ) ^ (2 * (2 - 1 - s)) * ‖g s‖ ^ 2 = 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, mul_one, mul_zero, pow_zero, one_mul, hg0_norm_sq, hg1_norm_sq]
    norm_num
  have hvec : ∑ s ∈ Finset.range 2, (1 / 2 : ℝ) ^ (2 - 1 - s) • g s = (3 : ℝ) • e₀ + e₁ := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, pow_one, pow_zero, one_smul, g, ↓reduceIte, one_ne_zero]
    module
  have hvec_norm_sq : ‖(3 : ℝ) • e₀ + e₁‖ ^ 2 = 10 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      inner_smul_left, he01_inner, mul_pow, he0_norm, he1_norm]
    norm_num
  have hclip_sq :
      (1 : ℝ) < ‖((1 : ℝ) / Real.sqrt 6) • ((3 : ℝ) • e₀ + e₁)‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)), mul_pow,
      div_pow, one_pow, Real.sq_sqrt (by norm_num), hvec_norm_sq]
    norm_num
  have hclip : (1 : ℝ) < ‖((1 : ℝ) / Real.sqrt 6) • ((3 : ℝ) • e₀ + e₁)‖ := by
    by_contra! hle
    have hsq : ‖((1 : ℝ) / Real.sqrt 6) • ((3 : ℝ) • e₀ + e₁)‖ ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith
  have hu_norm : ‖u‖ ≤ (1 : ℝ) := by
    have hu_sq : ‖u‖ ^ 2 = 1 / 2 := by
      simp only [u]
      rw [norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        inner_smul_left, inner_smul_right, he01_inner, mul_pow, mul_pow, he0_norm, he1_norm]
      norm_num
    by_contra! hlt
    have hsq : (1 : ℝ) ^ 2 < ‖u‖ ^ 2 := by nlinarith
    linarith
  refine ⟨?_, discountedFTRL_regret_le zero_le_one (by norm_num) 2 g hu_norm⟩
  change (1 : ℝ) < ‖((1 : ℝ) / Real.sqrt (∑ s ∈ Finset.range 2,
    (1 / 2 : ℝ) ^ (2 * (2 - 1 - s)) * ‖g s‖ ^ 2)) •
      ∑ s ∈ Finset.range 2, (1 / 2 : ℝ) ^ (2 - 1 - s) • g s‖
  rw [hsum_sq, hvec]
  exact hclip

/-- Sharpness witness: when the comparator norm constraint `‖u‖ ≤ D` is violated (`D = 1`,
`u = 10`, `v t = -1`, `T = 1`), the `4 * D * √(∑ ‖v t‖ ^ 2)` regret bound fails (`10 > 4`). -/
theorem exists_not_scaleFreeFTRL_regret_of_norm_gt :
    let D : ℝ := 1
    let u : ℝ := 10
    let v : ℕ → ℝ := fun _ ↦ -1
    D < ‖u‖ ∧
      4 * D * Real.sqrt (∑ t ∈ Finset.range 1, ‖v t‖ ^ 2) <
        ∑ t ∈ Finset.range 1, ⟪v t, scaleFreeFTRL D v t - u⟫ := by
  dsimp only
  simp only [Finset.sum_range_one, scaleFreeFTRL_zero, zero_sub, Real.norm_eq_abs, abs_neg,
    abs_of_pos, zero_lt_one, one_pow, Real.sqrt_one, mul_one, RCLike.inner_apply, conj_trivial]
  norm_num

/-- Sharpness witness: omitting the `1 / 2` factor in the quadratic regularizer of
`scaleFreeFTRLObj` (`(√(∑ ‖v s‖ ^ 2) / D) * ‖z‖ ^ 2 + ∑ ⟪v s, z⟫`) on `ℝ` with `D = 1`, `v _ = 1`,
and `t = 1` shifts the closed-ball minimizer to `-1 / 2`, whereas `scaleFreeFTRL 1 v 1 = -1` fails
to minimize the unscaled objective. -/
theorem exists_not_isMinOn_without_half_scaleFreeFTRL :
    let D : ℝ := 1
    let v : ℕ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun z ↦
      (Real.sqrt (∑ s ∈ Finset.range 1, ‖v s‖ ^ 2) / D) * ‖z‖ ^ 2 +
        ∑ s ∈ Finset.range 1, ⟪v s, z⟫
    scaleFreeFTRL D v 1 = -1 ∧
      IsMinOn f (Metric.closedBall (0 : ℝ) D) (-1 / 2) ∧
      ¬ IsMinOn f (Metric.closedBall (0 : ℝ) D) (scaleFreeFTRL D v 1) := by
  dsimp only
  have hval : scaleFreeFTRL (1 : ℝ) (fun _ ↦ (1 : ℝ)) 1 = -1 := by
    simp [scaleFreeFTRL_def, clipBall_def]
  have hf : ∀ z : ℝ,
      (Real.sqrt (∑ s ∈ Finset.range 1, ‖(1 : ℝ)‖ ^ 2) / (1 : ℝ)) * ‖z‖ ^ 2 +
        ∑ s ∈ Finset.range 1, ⟪(1 : ℝ), z⟫ = z ^ 2 + z := by
    intro z
    simp [Real.norm_eq_abs]
  refine ⟨hval, ?_, ?_⟩
  · intro z _
    change
      (Real.sqrt (∑ s ∈ Finset.range 1, ‖(1 : ℝ)‖ ^ 2) / (1 : ℝ)) * ‖(-1 / 2 : ℝ)‖ ^ 2 +
          ∑ s ∈ Finset.range 1, ⟪(1 : ℝ), (-1 / 2 : ℝ)⟫ ≤
        (Real.sqrt (∑ s ∈ Finset.range 1, ‖(1 : ℝ)‖ ^ 2) / (1 : ℝ)) * ‖z‖ ^ 2 +
          ∑ s ∈ Finset.range 1, ⟪(1 : ℝ), z⟫
    rw [hf (-1 / 2), hf z]
    nlinarith [sq_nonneg (z + 1 / 2)]
  · intro hmin
    have hmem : (-1 / 2 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := by
      simp [Metric.mem_closedBall]
      norm_num
    have hle := hmin hmem
    change
      (Real.sqrt (∑ s ∈ Finset.range 1, ‖(1 : ℝ)‖ ^ 2) / (1 : ℝ)) *
            ‖scaleFreeFTRL (1 : ℝ) (fun _ ↦ (1 : ℝ)) 1‖ ^ 2 +
          ∑ s ∈ Finset.range 1, ⟪(1 : ℝ), scaleFreeFTRL (1 : ℝ) (fun _ ↦ (1 : ℝ)) 1⟫ ≤
        (Real.sqrt (∑ s ∈ Finset.range 1, ‖(1 : ℝ)‖ ^ 2) / (1 : ℝ)) * ‖(-1 / 2 : ℝ)‖ ^ 2 +
          ∑ s ∈ Finset.range 1, ⟪(1 : ℝ), (-1 / 2 : ℝ)⟫ at hle
    rw [hval, hf (-1), hf (-1 / 2)] at hle
    norm_num at hle

end Witnesses

end Optimization
