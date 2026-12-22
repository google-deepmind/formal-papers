module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.FilippovSignum

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import PaperLib.Analysis.ODE.SqrtDissipation
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Fixed-Time Lyapunov Comparison, Scalar Bi-Power Flows, and Time-Varying Schedules

Autonomous and time-varying fixed-time Lyapunov comparison principles, scalar bi-power ODEs, and
Hilbert-space fixed-time convergence theorems in `PaperLib.ODE`, proved under standard Lean axioms.

## Main definitions

* `PaperLib.ODE.signedRpow`: signed power $\lfloor x \rceil^\alpha = |x|^\alpha \mathrm{sgn}(x)$.
* `PaperLib.ODE.polyakovSettlingBound`: Polyakov bound $\frac{\pi \mu}{2 \sqrt{\alpha \beta}}$.
* `PaperLib.ODE.IsRadiallyUnbounded`, `PaperLib.ODE.IsLyapunovPosDef`,
  `PaperLib.ODE.IsGloballyFixedTimeStable`: Lyapunov regularity and global fixed-time stability.
* `PaperLib.ODE.biPowerField`, `PaperLib.ODE.biPowerSettlingBound`,
  `PaperLib.ODE.biPowerEnvelope`, `PaperLib.ODE.biPowerKL`, `PaperLib.ODE.biPowerTrajectory`:
  scalar bi-power ODE field, decay envelope, class-$\mathcal{KL}$ majorant, and closed-form flow.
* `PaperLib.ODE.cumulativeWeight`, `PaperLib.ODE.improperWeight`,
  `PaperLib.ODE.cumulativeWeightInv`, `PaperLib.ODE.fixedTimeSettlingBound`: time-varying gain
  integrals (using `ℝ≥0∞` improper weights to guard against Bochner totalization) and hitting times.

## Main results

* `PaperLib.ODE.eq_zero_of_ac_deriv_le_polyakov`, `PaperLib.ODE.eq_zero_of_hasDerivAt_le_polyakov`,
  `PaperLib.ODE.eq_zero_of_polyakov_lyapunov`, `PaperLib.ODE.polyakov_fixedTime_lyapunov`:
  autonomous Polyakov comparison and fixed-time Lyapunov stability.
* `PaperLib.ODE.isClassKL_biPowerKL`, `PaperLib.ODE.isGlobalForwardODESol_biPowerTrajectory`,
  `PaperLib.ODE.abs_le_biPowerEnvelope_of_ac_biPowerField`,
  `PaperLib.ODE.eq_zero_of_ac_biPowerField`: closed-form scalar bi-power ODE theory.
* `PaperLib.ODE.ofReal_lt_improperWeight_iff`, `PaperLib.ODE.existsUnique_cumulativeWeight_eq`,
  `PaperLib.ODE.fixedTimeSettlingBound_const`,
  `PaperLib.ODE.eq_zero_of_hasDerivWithinAt_fixedTimeLyapunov`,
  `PaperLib.ODE.exists_settlingTime_of_hasDerivWithinAt_fixedTimeLyapunov`,
  `PaperLib.ODE.hilbert_fixedTime_convergence`: time-varying comparison and Hilbert convergence.
* `PaperLib.ODE.not_isGloballyFixedTimeStable_neg_id`,
  `PaperLib.ODE.not_exists_uniform_settling_sublinear_only`,
  `PaperLib.ODE.not_fixedTime_of_p2_eq_one`, `PaperLib.ODE.not_fixedTime_of_integrable_weight`:
  sharpness counterexamples.

## References

* A. Polyakov, *Nonlinear feedback design for fixed-time stabilization of linear control systems*,
  IEEE Trans. Automat. Control 57 (2012), no. 8, 2106–2110.
* W. Lu, X. Liu, and T. Chen, *A note on finite-time and fixed-time stability*, Neural Networks 81
  (2016), 11–15.
* S. P. Bhat and D. S. Bernstein, *Finite-time stability of continuous autonomous systems*, SIAM J.
  Control Optim. 38 (2000), no. 3, 751–766.
* E. Jiménez-Rodríguez, A. J. Muñoz-Vázquez, J. D. Sánchez-Torres, M. Defoort, and A. G. Loukianov,
  *A Lyapunov-like characterization of predefined-time stability*, IEEE Trans. Automat. Control 65
  (2020), no. 11, 4922–4927.
* A. F. Filippov, *Differential Equations with Discontinuous Righthand Sides*, Mathematics and its
  Applications, vol. 18, Kluwer Academic Publishers, Dordrecht, 1988.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics, vol. 140, American Mathematical Society, Providence, RI, 2012.
* Vajahat Karim Khan, Vijendra Kumar Varshney, Md. Kalimuddin Ahmad, *Fixed-Time Convergence of
  Time-Varying Neurodynamic Systems for Mixed Variational Inequalities*, arXiv:2605.00002 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric ODE Set
open scoped ENNReal intervalIntegral RealInnerProductSpace Topology

namespace PaperLib.ODE

/-! ## 1. Signed Power Function -/

section SignedRpow

/-- Signed real power function $\lfloor x \rceil^\alpha = |x|^\alpha \mathrm{sgn}(x)$. -/
@[expose] noncomputable def signedRpow (α x : ℝ) : ℝ := |x| ^ α * scalarSgn x

/-- `PaperLib.ODE.signedRpow α` vanishes at `0`. -/
@[simp, grind =] theorem signedRpow_zero_right (α : ℝ) : signedRpow α 0 = 0 := by simp [signedRpow]

/-- On `(0, ∞)`, `PaperLib.ODE.signedRpow α x` equals `x ^ α`. -/
@[simp] theorem signedRpow_of_pos {x : ℝ} (hx : 0 < x) (α : ℝ) : signedRpow α x = x ^ α := by
  rw [signedRpow, scalarSgn_of_pos hx, abs_of_pos hx, mul_one]

/-- On `(-∞, 0)`, `PaperLib.ODE.signedRpow α x` equals `-((-x) ^ α)`. -/
@[simp] theorem signedRpow_of_neg {x : ℝ} (hx : x < 0) (α : ℝ) : signedRpow α x = -((-x) ^ α) := by
  rw [signedRpow, scalarSgn_of_neg hx, abs_of_neg hx, mul_neg_one]

/-- Oddness of `PaperLib.ODE.signedRpow α`. -/
@[simp, grind =] theorem signedRpow_neg (α x : ℝ) : signedRpow α (-x) = -signedRpow α x := by
  rw [signedRpow, signedRpow, abs_neg, scalarSgn_neg, mul_neg]

/-- Absolute value of `PaperLib.ODE.signedRpow α x` for `0 < α`. -/
@[simp] theorem abs_signedRpow {α : ℝ} (hα : 0 < α) (x : ℝ) : |signedRpow α x| = |x| ^ α := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedRpow_of_neg hx, abs_neg, abs_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx) α),
      abs_of_neg hx]
  · rw [signedRpow_zero_right, abs_zero, Real.zero_rpow hα.ne']
  · rw [signedRpow_of_pos hx, abs_of_pos (Real.rpow_pos_of_pos hx α), abs_of_pos hx]

/-- Multiplying `x` by `PaperLib.ODE.signedRpow α x` (`0 < α`) yields `|x| ^ (α + 1)`. -/
theorem mul_signedRpow_eq_abs_rpow {α : ℝ} (hα : 0 < α) (x : ℝ) :
    x * signedRpow α x = |x| ^ (α + 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_mul, abs_zero, Real.zero_rpow (by positivity)]
  · rw [show x * signedRpow α x = |x| ^ α * (x * scalarSgn x) by rw [signedRpow]; ring,
      mul_scalarSgn_eq_abs, Real.rpow_add (abs_pos.mpr hx), Real.rpow_one]

/-- Multiplying `PaperLib.ODE.signedRpow α x` (`0 < α`) by `x` yields `|x| ^ (α + 1)`. -/
theorem signedRpow_mul_eq_abs_rpow {α : ℝ} (hα : 0 < α) (x : ℝ) :
    signedRpow α x * x = |x| ^ (α + 1) := by rw [mul_comm, mul_signedRpow_eq_abs_rpow hα x]

/-- At exponent `1`, `PaperLib.ODE.signedRpow 1` is the identity on `ℝ`. -/
@[simp] theorem signedRpow_one (x : ℝ) : signedRpow 1 x = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedRpow_of_neg hx, Real.rpow_one, neg_neg]
  · exact signedRpow_zero_right 1
  · rw [signedRpow_of_pos hx, Real.rpow_one]

/-- For `0 < α`, `PaperLib.ODE.signedRpow α` is strictly increasing on `ℝ`. -/
theorem strictMono_signedRpow {α : ℝ} (hα : 0 < α) : StrictMono (signedRpow α) := fun x y hxy ↦ by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [signedRpow_of_neg hx, signedRpow_of_neg hy, neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (neg_pos.mpr hy).le (neg_lt_neg hxy) hα
    · rw [signedRpow_of_neg hx, signedRpow_zero_right]
      exact neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx) α)
    · rw [signedRpow_of_neg hx, signedRpow_of_pos hy]
      exact (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx) α)).trans
        (Real.rpow_pos_of_pos hy α)
  · rw [signedRpow_zero_right, signedRpow_of_pos hxy]; exact Real.rpow_pos_of_pos hxy α
  · rw [signedRpow_of_pos hx, signedRpow_of_pos (hx.trans hxy)]
    exact Real.rpow_lt_rpow hx.le hxy hα

/-- For `0 < α`, `PaperLib.ODE.signedRpow α x = 0` if and only if `x = 0`. -/
theorem signedRpow_eq_zero_iff {α : ℝ} (hα : 0 < α) {x : ℝ} : signedRpow α x = 0 ↔ x = 0 :=
  ⟨fun h ↦ (strictMono_signedRpow hα).injective (h.trans (signedRpow_zero_right α).symm),
    fun h ↦ by simp [h]⟩

/-- For `0 < α`, `0 < PaperLib.ODE.signedRpow α x` if and only if `0 < x`. -/
theorem signedRpow_pos_iff {α : ℝ} (hα : 0 < α) {x : ℝ} : 0 < signedRpow α x ↔ 0 < x := by
  simpa only [signedRpow_zero_right] using (strictMono_signedRpow hα).lt_iff_lt (a := 0) (b := x)

/-- For `0 < α`, `PaperLib.ODE.signedRpow α x < 0` if and only if `x < 0`. -/
theorem signedRpow_neg_iff {α : ℝ} (hα : 0 < α) {x : ℝ} : signedRpow α x < 0 ↔ x < 0 := by
  simpa only [signedRpow_zero_right] using (strictMono_signedRpow hα).lt_iff_lt (a := x) (b := 0)

/-- For `0 < α`, `PaperLib.ODE.signedRpow α` is continuous on `ℝ`. -/
theorem continuous_signedRpow {α : ℝ} (hα : 0 < α) : Continuous (signedRpow α) := by
  have hif : Continuous (fun x : ℝ ↦ if x ≤ 0 then -((-x) ^ α) else x ^ α) :=
    Continuous.if_le ((continuous_neg.rpow_const fun _ ↦ Or.inr hα.le).neg)
      (continuous_id.rpow_const fun _ ↦ Or.inr hα.le) continuous_id continuous_const
      fun x hx ↦ by simp [hx, Real.zero_rpow hα.ne']
  refine hif.congr fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_left hx.le, signedRpow_of_neg hx]
  · simp [Real.zero_rpow hα.ne']
  · rw [ite_eq_right (not_le.mpr hx), signedRpow_of_pos hx]

end SignedRpow

/-! ## 2. Polyakov Settling Bound and Scalar Bi-Power Comparison -/

section PolyakovComparison

/-- Polyakov's uniform settling-time bound $\frac{\pi \mu}{2 \sqrt{\alpha \beta}}$. -/
@[expose] noncomputable def polyakovSettlingBound (α β μ : ℝ) : ℝ :=
  Real.pi * μ / (2 * Real.sqrt (α * β))

/-- Positivity of `PaperLib.ODE.polyakovSettlingBound α β μ` for `0 < α`, `0 < β`, `0 < μ`. -/
theorem polyakovSettlingBound_pos {α β μ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hμ : 0 < μ) :
    0 < polyakovSettlingBound α β μ := by
  rw [polyakovSettlingBound]; positivity [Real.sqrt_pos.mpr (mul_pos hα hβ)]

private lemma sqrt_div_mul_right {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Real.sqrt (α / β) * β = Real.sqrt (α * β) :=
  ((Real.sqrt_eq_iff_eq_sq (mul_nonneg hα.le hβ.le) (mul_nonneg (Real.sqrt_nonneg _) hβ.le)).mpr
    (by rw [mul_pow, Real.sq_sqrt (div_nonneg hα.le hβ.le)]; field_simp [hβ.ne'])).symm

private lemma hasDerivAt_arctan_polyakov {α β μ v' : ℝ} {v : ℝ → ℝ} {s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμ : 0 < μ) (hy : 0 < v s) (hv' : HasDerivAt v v' s)
    (hle : v' ≤ -α * (v s) ^ (1 + 1 / μ) - β * (v s) ^ (1 - 1 / μ)) :
    ∃ d : ℝ, HasDerivAt (fun u ↦ Real.arctan (Real.sqrt (α / β) * (v u) ^ (1 / μ))) d s ∧
      d ≤ -(Real.sqrt (α * β) / μ) := by
  set y : ℝ := v s
  let ψ' : ℝ := (1 / (1 + (Real.sqrt (α / β) * y ^ (1 / μ)) ^ 2)) *
    (Real.sqrt (α / β) * ((1 / μ) * y ^ (1 / μ - 1)))
  have hψ_nn : 0 ≤ ψ' := by positivity [Real.rpow_nonneg hy.le (1 / μ - 1)]
  refine ⟨ψ' * v', (((hv'.rpow_const (p := 1 / μ) (Or.inl hy.ne')).const_mul
    (Real.sqrt (α / β))).arctan).congr_deriv (by dsimp only [ψ', y]; ring),
    (mul_le_mul_of_nonneg_left hle hψ_nn).trans_eq ?_⟩
  have hz_sq : (Real.sqrt (α / β) * y ^ (1 / μ)) ^ 2 = (α / β) * y ^ (2 / μ) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hα.le hβ.le), ← Real.rpow_natCast (y ^ (1 / μ)) 2,
      ← Real.rpow_mul hy.le]; congr 2; ring
  have hden : 0 < 1 + (α / β) * y ^ (2 / μ) := by
    linarith [mul_nonneg (div_nonneg hα.le hβ.le) (Real.rpow_nonneg hy.le (2 / μ))]
  have hsum : y ^ (1 / μ - 1) * (-α * y ^ (1 + 1 / μ) - β * y ^ (1 - 1 / μ)) =
      -β * (1 + (α / β) * y ^ (2 / μ)) := by
    rw [show y ^ (1 / μ - 1) * (-α * y ^ (1 + 1 / μ) - β * y ^ (1 - 1 / μ)) =
      -α * (y ^ (1 / μ - 1) * y ^ (1 + 1 / μ)) - β * (y ^ (1 / μ - 1) * y ^ (1 - 1 / μ)) by ring,
      ← Real.rpow_add hy, ← Real.rpow_add hy, show 1 / μ - 1 + (1 + 1 / μ) = 2 / μ by ring,
      show 1 / μ - 1 + (1 - 1 / μ) = 0 by ring, Real.rpow_zero]
    field_simp [hβ.ne']; ring
  dsimp only [ψ']; rw [hz_sq, show (1 / (1 + α / β * y ^ (2 / μ))) *
    (Real.sqrt (α / β) * (1 / μ * y ^ (1 / μ - 1))) * (-α * y ^ (1 + 1 / μ) - β * y ^ (1 - 1 / μ))
    = (1 / (1 + α / β * y ^ (2 / μ))) * (Real.sqrt (α / β) * (1 / μ) *
    (y ^ (1 / μ - 1) * (-α * y ^ (1 + 1 / μ) - β * y ^ (1 - 1 / μ)))) by ring, hsum,
    show (1 / (1 + α / β * y ^ (2 / μ))) *
    (Real.sqrt (α / β) * (1 / μ) * (-β * (1 + α / β * y ^ (2 / μ)))) =
    -((Real.sqrt (α / β) * β) / μ) * ((1 + α / β * y ^ (2 / μ)) / (1 + α / β * y ^ (2 / μ)))
    by ring, sqrt_div_mul_right hα hβ, div_self hden.ne', mul_one]

private lemma arctan_polyakov_of_pos_case {α β μ t₀ : ℝ} {v : ℝ → ℝ} (hμ : 0 < μ)
    (hv_nn : ∀ t ≥ t₀, 0 ≤ v t)
    (hpos : ∀ t > t₀, 0 < v t → Real.arctan (Real.sqrt (α / β) * (v t) ^ (1 / μ)) ≤
      Real.arctan (Real.sqrt (α / β) * (v t₀) ^ (1 / μ)) - (Real.sqrt (α * β) / μ) * (t - t₀)) :
    ∀ t ≥ t₀, Real.arctan (Real.sqrt (α / β) * (v t) ^ (1 / μ)) ≤
      max 0 (Real.arctan (Real.sqrt (α / β) * (v t₀) ^ (1 / μ)) -
        (Real.sqrt (α * β) / μ) * (t - t₀)) := fun t ht ↦ by
  rcases ht.eq_or_lt with rfl | hlt
  · rw [sub_self, mul_zero, sub_zero]; exact le_max_right 0 _
  by_cases hvt : 0 < v t
  · exact (hpos t hlt hvt).trans (le_max_right 0 _)
  · rw [le_antisymm (not_lt.mp hvt) (hv_nn t ht), Real.zero_rpow (one_div_pos.mpr hμ).ne',
      mul_zero, Real.arctan_zero]; exact le_max_left 0 _

private lemma eq_zero_of_arctan_polyakov_bound {α β μ t₀ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμ : 0 < μ) (hv_nn : ∀ t ≥ t₀, 0 ≤ v t)
    (harctan : ∀ t ≥ t₀, Real.arctan (Real.sqrt (α / β) * (v t) ^ (1 / μ)) ≤
      max 0 (Real.arctan (Real.sqrt (α / β) * (v t₀) ^ (1 / μ)) -
        (Real.sqrt (α * β) / μ) * (t - t₀))) :
    ∀ t ≥ t₀ + polyakovSettlingBound α β μ, v t = 0 := fun t ht ↦ by
  have ht0 : t₀ ≤ t := by linarith [polyakovSettlingBound_pos hα hβ hμ]
  have hsq_pos : 0 < Real.sqrt (α * β) := Real.sqrt_pos.mpr (mul_pos hα hβ)
  have hprod_ge : Real.pi / 2 ≤ (Real.sqrt (α * β) / μ) * (t - t₀) :=
    (show Real.pi / 2 = (Real.sqrt (α * β) / μ) * polyakovSettlingBound α β μ by
      rw [polyakovSettlingBound]; field_simp [hμ.ne', hsq_pos.ne']).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hsq_pos.le hμ.le))
  have harg_le : Real.sqrt (α / β) * (v t) ^ (1 / μ) ≤ 0 := by
    rw [← Real.arctan_le_arctan_iff, Real.arctan_zero]
    exact (harctan t ht0).trans_eq <| max_eq_left
      (by linarith [Real.arctan_lt_pi_div_two (Real.sqrt (α / β) * (v t₀) ^ (1 / μ))])
  by_contra hne
  linarith [mul_pos (Real.sqrt_pos.mpr (div_pos hα hβ))
    (Real.rpow_pos_of_pos (lt_of_le_of_ne (hv_nn t ht0) (Ne.symm hne)) (1 / μ))]

/-- Antitonicity on `[t₀, ∞)` under the AC Polyakov differential inequality (`0 < α`, `0 < β`). -/
theorem antitoneOn_of_ac_deriv_le_polyakov {α β μ t₀ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hv_nn : ∀ t ≥ t₀, 0 ≤ v t)
    (hv_ac : ∀ T > t₀, IsAbsolutelyContinuousOn v t₀ T)
    (hv_deriv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
      0 < v t → deriv v t ≤ -α * (v t) ^ (1 + 1 / μ) - β * (v t) ^ (1 - 1 / μ)) :
    AntitoneOn v (Ici t₀) := fun t₁ ht₁ t₂ _ hle ↦ by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  let T : ℝ := t₂ + 1; have hT : t₀ < T := by linarith [mem_Ici.mp ht₁]
  have hsub : Icc t₁ t₂ ⊆ Icc t₀ T := Icc_subset_Icc ht₁ (by linarith)
  refine antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hle
    ((hv_ac T hT).mono ht₁ hle (by linarith)) ?_
  have hae_gt : ∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)), t₀ < t := by
    rcases (mem_Ici.mp ht₁).eq_or_lt with hEq | hgt
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [show ∀ᵐ t : ℝ, t ≠ t₀ by simp [ae_iff, measure_singleton]] with t hne htmem
      exact (hEq.trans_le htmem.1).lt_of_ne' hne
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t htmem; exact hgt.trans_le htmem.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
    ((hv_ac T hT).ae_hasDerivAt_deriv hT.le),
    ae_restrict_of_ae_restrict_of_subset hsub (hv_deriv T hT), hae_gt] with t hdt hineq ht_gt
  by_cases hv_pos : 0 < v t
  · linarith [hineq hv_pos, mul_pos hα (Real.rpow_pos_of_pos hv_pos (1 + 1 / μ)),
      mul_pos hβ (Real.rpow_pos_of_pos hv_pos (1 - 1 / μ))]
  · have hmin : IsLocalMin v t := by
      filter_upwards [Ici_mem_nhds ht_gt] with s hs
      rw [le_antisymm (not_lt.mp hv_pos) (hv_nn t ht_gt.le)]; exact hv_nn s hs
    rw [hmin.hasDerivAt_eq_zero hdt]

/-- Arctangent upper envelope under the AC Polyakov differential inequality. -/
theorem arctan_le_of_ac_deriv_le_polyakov {α β μ t₀ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμ : 1 < μ) (hv_nn : ∀ t ≥ t₀, 0 ≤ v t)
    (hv_ac : ∀ T > t₀, IsAbsolutelyContinuousOn v t₀ T)
    (hv_deriv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
      0 < v t → deriv v t ≤ -α * (v t) ^ (1 + 1 / μ) - β * (v t) ^ (1 - 1 / μ)) :
    ∀ t ≥ t₀, Real.arctan (Real.sqrt (α / β) * (v t) ^ (1 / μ)) ≤
      max 0 (Real.arctan (Real.sqrt (α / β) * (v t₀) ^ (1 / μ)) -
        (Real.sqrt (α * β) / μ) * (t - t₀)) := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hanti := antitoneOn_of_ac_deriv_le_polyakov hα hβ hv_nn hv_ac hv_deriv
  refine arctan_polyakov_of_pos_case hμ_pos hv_nn fun t hlt hvt ↦ ?_
  have hvs_pos : ∀ s ∈ Icc t₀ t, 0 < v s := fun s hs ↦
    hvt.trans_le (hanti (mem_Ici.mpr hs.1) hlt.le hs.2)
  let ψ : ℝ → ℝ := fun y ↦ Real.arctan (Real.sqrt (α / β) * y ^ (1 / μ))
  have hΦ_ac : AbsolutelyContinuousOnInterval (fun s ↦ ψ (v s)) t₀ t :=
    ((hv_ac t hlt).absolutelyContinuousOnInterval hlt.le).comp_of_contDiffAt (φ := ψ)
      fun y ⟨s, hs, hEq⟩ ↦ (contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne
        (hEq ▸ hvs_pos s (uIcc_of_le hlt.le ▸ hs)).ne').of_le le_top)).arctan
  have hΦ_deriv : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)),
      deriv (fun u ↦ ψ (v u)) s ≤ -(Real.sqrt (α * β) / μ) := by
    filter_upwards [(hv_ac t hlt).ae_hasDerivAt_deriv hlt.le, hv_deriv t hlt,
      ae_restrict_mem measurableSet_Icc] with s hds hineq hsmem
    obtain ⟨_, hd, hdle⟩ :=
      hasDerivAt_arctan_polyakov hα hβ hμ_pos (hvs_pos s hsmem) hds (hineq (hvs_pos s hsmem))
    rwa [hd.deriv]
  have hint_le : ψ (v t) - ψ (v t₀) ≤ -(Real.sqrt (α * β) / μ) * (t - t₀) := by
    rw [← hΦ_ac.integral_deriv_eq_sub]
    refine (intervalIntegral.integral_mono_ae_restrict hlt.le hΦ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hΦ_deriv).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  linarith

/-- Uniform fixed-time vanishing under the AC Polyakov differential inequality. -/
theorem eq_zero_of_ac_deriv_le_polyakov {α β μ t₀ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμ : 1 < μ) (hv_nn : ∀ t ≥ t₀, 0 ≤ v t)
    (hv_ac : ∀ T > t₀, IsAbsolutelyContinuousOn v t₀ T)
    (hv_deriv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
      0 < v t → deriv v t ≤ -α * (v t) ^ (1 + 1 / μ) - β * (v t) ^ (1 - 1 / μ)) :
    ∀ t ≥ t₀ + polyakovSettlingBound α β μ, v t = 0 :=
  eq_zero_of_arctan_polyakov_bound hα hβ (zero_lt_one.trans hμ) hv_nn
    (arctan_le_of_ac_deriv_le_polyakov hα hβ hμ hv_nn hv_ac hv_deriv)

private lemma antitoneOn_of_hasDerivAt_le_polyakov {α β μ t₀ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hv_cont : ContinuousOn v (Ici t₀)) (hv_nn : ∀ t ≥ t₀, 0 ≤ v t)
    (hv_deriv : ∀ t > t₀, 0 < v t →
      ∃ v', HasDerivAt v v' t ∧ v' ≤ -α * (v t) ^ (1 + 1 / μ) - β * (v t) ^ (1 - 1 / μ)) :
    AntitoneOn v (Ici t₀) :=
  Real.antitoneOn_of_lowerLeftDini_nonpos_off_countable (convex_Ici t₀) hv_cont
    (countable_singleton t₀) fun t ht ↦ by
      have ht_gt : t₀ < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
      by_cases hv_pos : 0 < v t
      · obtain ⟨v', hv', hle⟩ := hv_deriv t ht_gt hv_pos
        rw [(Real.hasDerivWithinAt_Iio_iff_dini.mp hv'.hasDerivWithinAt).2]
        exact EReal.coe_le_coe_iff.mpr (by
          linarith [mul_pos hα (Real.rpow_pos_of_pos hv_pos (1 + 1 / μ)),
            mul_pos hβ (Real.rpow_pos_of_pos hv_pos (1 - 1 / μ))])
      · have hmin : IsLocalMin v t := by
          filter_upwards [Ici_mem_nhds ht_gt] with s hs
          rw [le_antisymm (not_lt.mp hv_pos) (hv_nn t ht.1)]; exact hv_nn s hs
        exact (Real.lowerLeftDini_le_upperLeftDini v t).trans hmin.upperLeftDini_nonpos

/-- Uniform fixed-time vanishing under the classical `HasDerivAt` Polyakov inequality. -/
theorem eq_zero_of_hasDerivAt_le_polyakov {α β μ t₀ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμ : 1 < μ)
    (hv_cont : ContinuousOn v (Ici t₀)) (hv_nn : ∀ t ≥ t₀, 0 ≤ v t)
    (hv_deriv : ∀ t > t₀, 0 < v t →
      ∃ v', HasDerivAt v v' t ∧ v' ≤ -α * (v t) ^ (1 + 1 / μ) - β * (v t) ^ (1 - 1 / μ)) :
    ∀ t ≥ t₀ + polyakovSettlingBound α β μ, v t = 0 := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hanti := antitoneOn_of_hasDerivAt_le_polyakov hα hβ hv_cont hv_nn hv_deriv
  refine eq_zero_of_arctan_polyakov_bound hα hβ hμ_pos hv_nn
    (arctan_polyakov_of_pos_case hμ_pos hv_nn fun t hlt hvt ↦ ?_)
  have hvs_pos : ∀ s ∈ Icc t₀ t, 0 < v s := fun s hs ↦
    hvt.trans_le (hanti (mem_Ici.mpr hs.1) hlt.le hs.2)
  let c : ℝ := Real.sqrt (α * β) / μ
  let g : ℝ → ℝ := fun s ↦ Real.arctan (Real.sqrt (α / β) * (v s) ^ (1 / μ)) + c * (s - t₀)
  have hg_cont : ContinuousOn g (Icc t₀ t) :=
    (Real.continuous_arctan.comp_continuousOn (continuousOn_const.mul
      ((hv_cont.mono Icc_subset_Ici_self).rpow_const fun s hs ↦
        Or.inl (hvs_pos s hs).ne'))).add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hgt_le : g t ≤ g t₀ := Real.antitoneOn_of_lowerRightDini_nonpos_off_countable
    (convex_Icc t₀ t) hg_cont (countable_singleton t₀) (fun s hs ↦ by
      obtain ⟨v', hv', hle⟩ := hv_deriv s (lt_of_le_of_ne hs.1.1 (Ne.symm hs.2)) (hvs_pos s hs.1)
      obtain ⟨d, hd, hdle⟩ := hasDerivAt_arctan_polyakov hα hβ hμ_pos (hvs_pos s hs.1) hv' hle
      have hgd : HasDerivAt g (d + c) s :=
        hd.add (by simpa using ((hasDerivAt_id s).sub_const t₀).const_mul c)
      rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp hgd.hasDerivWithinAt).2]
      exact EReal.coe_le_coe_iff.mpr (by linarith)) ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  dsimp only [g, c] at hgt_le; rw [sub_self, mul_zero, add_zero] at hgt_le; linarith

end PolyakovComparison

/-! ## 3. Autonomous Polyakov Fixed-Time Lyapunov Stability -/

section LyapunovPredicates

variable {E : Type*} [NormedAddCommGroup E]

/-- Radial unboundedness (`V x → +∞` as `‖x‖ → +∞`). -/
@[expose] def IsRadiallyUnbounded (V : E → ℝ) : Prop :=
  ∀ R : ℝ, ∃ r > 0, ∀ x : E, r ≤ ‖x‖ → R ≤ V x

/-- Characterization of `PaperLib.ODE.IsRadiallyUnbounded`. -/
@[grind =] theorem isRadiallyUnbounded_iff {V : E → ℝ} :
    IsRadiallyUnbounded V ↔ ∀ R : ℝ, ∃ r > 0, ∀ x : E, r ≤ ‖x‖ → R ≤ V x := Iff.rfl

/-- Positive definiteness (`V 0 = 0` and `0 < V x` for `x ≠ 0`). -/
@[expose] def IsLyapunovPosDef (V : E → ℝ) : Prop := V 0 = 0 ∧ ∀ x : E, x ≠ 0 → 0 < V x

/-- Characterization of `PaperLib.ODE.IsLyapunovPosDef`. -/
@[grind =] theorem isLyapunovPosDef_iff {V : E → ℝ} :
    IsLyapunovPosDef V ↔ V 0 = 0 ∧ ∀ x : E, x ≠ 0 → 0 < V x := Iff.rfl

/-- Every positive-definite Lyapunov function is everywhere nonnegative. -/
theorem IsLyapunovPosDef.nonneg {V : E → ℝ} (hV : IsLyapunovPosDef V) (x : E) : 0 ≤ V x :=
  (eq_or_ne x 0).elim (fun h ↦ h ▸ hV.1.ge) fun hx ↦ (hV.2 x hx).le

/-- For a positive-definite Lyapunov function, `V x = 0` if and only if `x = 0`. -/
theorem IsLyapunovPosDef.eq_zero_iff {V : E → ℝ} (hV : IsLyapunovPosDef V) {x : E} :
    V x = 0 ↔ x = 0 := ⟨fun h ↦ by_contra fun hx ↦ (hV.2 x hx).ne' h, fun h ↦ h ▸ hV.1⟩

/-- Any functional minorized in norm by a class-$\mathcal{K}_\infty$ function is radially
unbounded. -/
theorem IsRadiallyUnbounded.of_isClassKInf_le {V : E → ℝ} {γ : ℝ → ℝ}
    (hγ : IsClassKInf γ) (hle : ∀ x : E, γ ‖x‖ ≤ V x) : IsRadiallyUnbounded V := fun R ↦
  let ⟨r₀, hr₀⟩ := eventually_atTop.mp (hγ.tendsto_atTop.eventually_ge_atTop R)
  ⟨max r₀ 1, by positivity, fun x hx ↦ (hr₀ ‖x‖ ((le_max_left r₀ 1).trans hx)).trans (hle x)⟩

end LyapunovPredicates

section PolyakovLyapunov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global fixed-time stability of `f : E → E` at `0`: global Lyapunov stability plus an
initial-state-independent settling horizon `Tmax ≥ 0`. -/
@[expose] def IsGloballyFixedTimeStable (f : E → E) : Prop :=
  IsLyapunovStableOn f Set.univ 0 ∧
    ∃ Tmax ≥ 0, ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x → ∀ t ≥ Tmax, x t = 0

/-- Characterization of `PaperLib.ODE.IsGloballyFixedTimeStable`. -/
@[grind =] theorem isGloballyFixedTimeStable_iff {f : E → E} :
    IsGloballyFixedTimeStable f ↔ IsLyapunovStableOn f Set.univ 0 ∧
      ∃ Tmax ≥ 0, ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x → ∀ t ≥ Tmax, x t = 0 :=
  Iff.rfl

private lemma lyapunov_comp_deriv {f : E → E} {V : E → ℝ} {α β μ : ℝ} {x₀ : E} {x : ℝ → E}
    (hV_pos : IsLyapunovPosDef V)
    (hV_deriv : ∀ z : E, z ≠ 0 → ∃ V' : E →L[ℝ] ℝ, HasFDerivAt V V' z ∧
      V' (f z) ≤ -α * (V z) ^ (1 + 1 / μ) - β * (V z) ^ (1 - 1 / μ))
    (hx : IsGlobalForwardODESol f Set.univ x₀ x) {t : ℝ} (ht : t > 0) (hVt : 0 < V (x t)) :
    ∃ v', HasDerivAt (fun s ↦ V (x s)) v' t ∧
      v' ≤ -α * (V (x t)) ^ (1 + 1 / μ) - β * (V (x t)) ^ (1 - 1 / μ) :=
  let ⟨V', hV', hle⟩ := hV_deriv (x t) fun h0 ↦ by rw [h0, hV_pos.1] at hVt; linarith
  ⟨V' (f (x t)), hV'.comp_hasDerivAt t (hx.hasDerivAt ht), hle⟩

/-- Unrestricted Polyakov fixed-time settling on arbitrary real normed spaces. -/
theorem eq_zero_of_polyakov_lyapunov {f : E → E} {V : E → ℝ} {α β μ : ℝ} {x₀ : E} {x : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hμ : 1 < μ) (hV_cont : Continuous V) (hV_pos : IsLyapunovPosDef V)
    (hV_deriv : ∀ z : E, z ≠ 0 → ∃ V' : E →L[ℝ] ℝ, HasFDerivAt V V' z ∧
      V' (f z) ≤ -α * (V z) ^ (1 + 1 / μ) - β * (V z) ^ (1 - 1 / μ))
    (hx : IsGlobalForwardODESol f Set.univ x₀ x) :
    ∀ t ≥ polyakovSettlingBound α β μ, x t = 0 := fun t ht ↦
  hV_pos.eq_zero_iff.mp <| eq_zero_of_hasDerivAt_le_polyakov hα hβ hμ
    (hV_cont.comp_continuousOn hx.continuousOn) (fun s _ ↦ hV_pos.nonneg (x s))
    (fun _ hs hVs ↦ lyapunov_comp_deriv hV_pos hV_deriv hx hs hVs) t
    (by simpa only [zero_add] using ht)

/-- Autonomous Polyakov fixed-time Lyapunov stability theorem on proper real normed spaces. -/
theorem polyakov_fixedTime_lyapunov [ProperSpace E] {f : E → E} {V : E → ℝ} {α β μ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμ : 1 < μ) (hV_cont : Continuous V)
    (hV_pos : IsLyapunovPosDef V) (hV_rad : IsRadiallyUnbounded V)
    (hV_deriv : ∀ z : E, z ≠ 0 → ∃ V' : E →L[ℝ] ℝ, HasFDerivAt V V' z ∧
      V' (f z) ≤ -α * (V z) ^ (1 + 1 / μ) - β * (V z) ^ (1 - 1 / μ)) :
    IsGloballyFixedTimeStable f ∧
      ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x →
        ∀ t ≥ polyakovSettlingBound α β μ, x t = 0 := by
  have hsettle : ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x →
      ∀ t ≥ polyakovSettlingBound α β μ, x t = 0 := fun x hx ↦
    eq_zero_of_polyakov_lyapunov hα hβ hμ hV_cont hV_pos hV_deriv hx
  refine ⟨⟨isLyapunovStableOn_iff.mpr fun ε hε ↦ ?_, polyakovSettlingBound α β μ,
    (polyakovSettlingBound_pos hα hβ (zero_lt_one.trans hμ)).le, hsettle⟩, hsettle⟩
  rcases subsingleton_or_nontrivial E with hsub | _
  · exact ⟨1, zero_lt_one, fun _ _ _ x _ t _ ↦ by simpa [Subsingleton.elim (x t) 0] using hε⟩
  · obtain ⟨zε, hzε⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := ε)).mpr hε.le
    obtain ⟨r, _, hr⟩ := hV_rad (V zε)
    have hzε_mem : zε ∈ closedBall (0 : E) (max ε r) \ ball (0 : E) ε := by
      simp [mem_sphere_zero_iff_norm.mp hzε]
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      ((isCompact_closedBall (0 : E) (max ε r)).diff isOpen_ball).exists_isMinOn
        ⟨zε, hzε_mem⟩ hV_cont.continuousOn
    have hm_pos : 0 < V z₀ := hV_pos.2 z₀ fun h0 ↦ by simp [h0, hε] at hz₀_mem
    have hcoercive : ∀ z : E, ε ≤ ‖z‖ → V z₀ ≤ V z := fun z hz ↦
      (le_or_gt ‖z‖ (max ε r)).elim
        (fun hle ↦ hz₀_min ⟨by simpa [mem_closedBall_zero_iff] using hle,
          by simpa [mem_ball_zero_iff] using hz⟩)
        fun hgt ↦ (hz₀_min hzε_mem).trans (hr z ((le_max_right ε r).trans hgt.le))
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
      (hV_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by rwa [hV_pos.1])))
    refine ⟨δ, hδ_pos, fun x₀ _ hx₀ x hx t ht ↦ ?_⟩
    have hanti := antitoneOn_of_hasDerivAt_le_polyakov hα hβ
      (hV_cont.comp_continuousOn hx.continuousOn) (fun s _ ↦ hV_pos.nonneg (x s))
      fun _ hs hVs ↦ lyapunov_comp_deriv hV_pos hV_deriv hx hs hVs
    have hVt_lt : V (x t) < V z₀ :=
      (by simpa only [Function.comp_def, hx.apply_zero] using
        hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht : V (x t) ≤ V x₀).trans_lt (hball hx₀)
    rw [dist_zero_right]; exact lt_of_not_ge fun hge ↦ not_le_of_gt hVt_lt (hcoercive (x t) hge)

end PolyakovLyapunov

/-! ## 4. Scalar Bi-Power Fixed-Time ODE -/

section BiPowerODE

/-- Scalar bi-power field $-\alpha \lfloor x \rceil^{1+\delta} - \beta \lfloor x \rceil^{1-\delta}$.
-/
@[expose] noncomputable def biPowerField (α β δ x : ℝ) : ℝ :=
  -α * signedRpow (1 + δ) x - β * signedRpow (1 - δ) x

/-- `PaperLib.ODE.biPowerField` vanishes at `0`. -/
@[simp] theorem biPowerField_zero (α β δ : ℝ) : biPowerField α β δ 0 = 0 := by simp [biPowerField]

/-- Oddness of `PaperLib.ODE.biPowerField`. -/
@[simp, grind =] theorem biPowerField_neg (α β δ x : ℝ) :
    biPowerField α β δ (-x) = -biPowerField α β δ x := by
  simp only [biPowerField, signedRpow_neg]; ring

/-- Continuity of `PaperLib.ODE.biPowerField α β δ` for `0 < δ < 1`. -/
theorem continuous_biPowerField {α β δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    Continuous (biPowerField α β δ) :=
  (continuous_const.mul (continuous_signedRpow (by linarith))).sub
    (continuous_const.mul (continuous_signedRpow (by linarith)))

/-- Exact uniform settling-time bound $\frac{\pi}{2 \delta \sqrt{\alpha \beta}}$. -/
@[expose] noncomputable def biPowerSettlingBound (α β δ : ℝ) : ℝ :=
  Real.pi / (2 * δ * Real.sqrt (α * β))

/-- Positivity of `PaperLib.ODE.biPowerSettlingBound α β δ` for `0 < α`, `0 < β`, `0 < δ`. -/
theorem biPowerSettlingBound_pos {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) :
    0 < biPowerSettlingBound α β δ := by
  rw [biPowerSettlingBound]; positivity [Real.sqrt_pos.mpr (mul_pos hα hβ)]

private lemma sqrt_two_rpow_prod (α β δ : ℝ) :
    Real.sqrt ((2 ^ (1 + δ / 2) * α) * (2 ^ (1 - δ / 2) * β)) = 2 * Real.sqrt (α * β) := by
  rw [show (2 ^ (1 + δ / 2) * α) * (2 ^ (1 - δ / 2) * β) =
    ((2 : ℝ) ^ (1 + δ / 2) * (2 : ℝ) ^ (1 - δ / 2)) * (α * β) by ring, ← Real.rpow_add two_pos,
    show (1 + δ / 2) + (1 - δ / 2) = (2 : ℝ) by ring, Real.rpow_two,
    Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq two_pos.le]

/-- Quadratic Lyapunov parameter equivalence between `polyakovSettlingBound` and
`biPowerSettlingBound`. -/
theorem polyakovSettlingBound_eq_biPowerSettlingBound {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) :
    polyakovSettlingBound (2 ^ (1 + δ / 2) * α) (2 ^ (1 - δ / 2) * β) (2 / δ) =
      biPowerSettlingBound α β δ := by
  rw [polyakovSettlingBound, biPowerSettlingBound, sqrt_two_rpow_prod]
  field_simp [hδ.ne', (Real.sqrt_pos.mpr (mul_pos hα hβ)).ne']

private lemma two_rpow_mul_half_sq_rpow (p z : ℝ) :
    (2 : ℝ) ^ p * ((1 / 2) * z ^ 2) ^ p = |z| ^ (2 * p) := by
  rw [← Real.mul_rpow two_pos.le (by positivity), show (2 : ℝ) * ((1 / 2) * z ^ 2) = |z| ^ (2 : ℝ)
    by rw [Real.rpow_two, sq_abs]; ring, ← Real.rpow_mul (abs_nonneg z) 2 p]

/-- Quadratic Lyapunov derivative identity for the scalar bi-power ODE (`0 < δ < 1`). -/
theorem hasDerivAt_half_sq_of_biPowerField {α β δ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hx : HasDerivAt x (biPowerField α β δ (x t)) t) :
    HasDerivAt (fun s ↦ (1 / 2) * (x s) ^ 2)
      (-(2 : ℝ) ^ (1 + δ / 2) * α * ((1 / 2) * (x t) ^ 2) ^ (1 + δ / 2) -
        (2 : ℝ) ^ (1 - δ / 2) * β * ((1 / 2) * (x t) ^ 2) ^ (1 - δ / 2)) t := by
  refine (by simpa [mul_assoc] using (hx.pow 2).const_mul (1 / 2 : ℝ) :
    HasDerivAt (fun s ↦ (1 / 2) * (x s) ^ 2) (x t * biPowerField α β δ (x t)) t).congr_deriv ?_
  rw [biPowerField, show x t * (-α * signedRpow (1 + δ) (x t) - β * signedRpow (1 - δ) (x t)) =
    -α * (x t * signedRpow (1 + δ) (x t)) - β * (x t * signedRpow (1 - δ) (x t)) by ring,
    mul_signedRpow_eq_abs_rpow (by linarith), mul_signedRpow_eq_abs_rpow (by linarith),
    show 1 + δ + 1 = 2 * (1 + δ / 2) by ring, show 1 - δ + 1 = 2 * (1 - δ / 2) by ring,
    ← two_rpow_mul_half_sq_rpow, ← two_rpow_mul_half_sq_rpow]; ring

/-- Closed-form decay envelope for the scalar bi-power ODE. -/
@[expose] noncomputable def biPowerEnvelope (α β δ r t : ℝ) : ℝ :=
  if r ≤ 0 then 0
  else (Real.sqrt (β / α) * Real.tan (max 0 (Real.arctan (Real.sqrt (α / β) * r ^ δ) -
    δ * Real.sqrt (α * β) * max 0 t))) ^ (1 / δ)

/-- `PaperLib.ODE.biPowerEnvelope` vanishes whenever `r ≤ 0`. -/
theorem biPowerEnvelope_of_nonpos {α β δ r t : ℝ} (hr : r ≤ 0) :
    biPowerEnvelope α β δ r t = 0 := ite_eq_left hr

/-- `PaperLib.ODE.biPowerEnvelope` vanishes at `r = 0`. -/
@[simp] theorem biPowerEnvelope_zero_left (α β δ t : ℝ) : biPowerEnvelope α β δ 0 t = 0 :=
  biPowerEnvelope_of_nonpos le_rfl

private noncomputable def biPowerUnclamped (α β δ r s : ℝ) : ℝ :=
  (Real.sqrt (β / α) * Real.tan (max 0 (Real.arctan (Real.sqrt (α / β) * r ^ δ) -
    δ * Real.sqrt (α * β) * s))) ^ (1 / δ)

private lemma biPowerUnclamped_of_angle_nonpos {α β δ r s : ℝ} (hδ : 0 < δ)
    (h : Real.arctan (Real.sqrt (α / β) * r ^ δ) - δ * Real.sqrt (α * β) * s ≤ 0) :
    biPowerUnclamped α β δ r s = 0 := by
  rw [biPowerUnclamped, max_eq_left h, Real.tan_zero, mul_zero,
    Real.zero_rpow (one_div_pos.mpr hδ).ne']

private lemma biPowerEnvelope_eq_unclamped {α β δ : ℝ} (hδ : 0 < δ) (r t : ℝ) :
    biPowerEnvelope α β δ r t = biPowerUnclamped α β δ (max 0 r) (max 0 t) := by
  by_cases hr : r ≤ 0
  · rw [biPowerEnvelope_of_nonpos hr, biPowerUnclamped_of_angle_nonpos hδ]
    rw [max_eq_left hr, Real.zero_rpow hδ.ne', mul_zero, Real.arctan_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hδ.le (Real.sqrt_nonneg _)) (le_max_left 0 t))
  · rw [biPowerEnvelope, ite_eq_right hr, biPowerUnclamped, max_eq_right (not_le.mp hr).le]

private lemma biPowerAngle_bounds {α β δ : ℝ} (hδ : 0 < δ) (r t : ℝ) :
    0 ≤ max 0 (Real.arctan (Real.sqrt (α / β) * r ^ δ) - δ * Real.sqrt (α * β) * max 0 t) ∧
      max 0 (Real.arctan (Real.sqrt (α / β) * r ^ δ) - δ * Real.sqrt (α * β) * max 0 t) <
        Real.pi / 2 :=
  ⟨le_max_left 0 _, max_lt Real.pi_div_two_pos <|
    (sub_le_self _ (mul_nonneg (mul_nonneg hδ.le (Real.sqrt_nonneg _))
      (le_max_left 0 t))).trans_lt (Real.arctan_lt_pi_div_two _)⟩

private lemma tan_le_tan_of_mem_Ioo {x y : ℝ} (hx0 : -(Real.pi / 2) < x)
    (hx1 : x < Real.pi / 2) (hy1 : y < Real.pi / 2) (hxy : x ≤ y) : Real.tan x ≤ Real.tan y :=
  Real.strictMonoOn_tan.monotoneOn ⟨hx0, hx1⟩ ⟨hx0.trans_le hxy, hy1⟩ hxy

private lemma tan_nonneg_of_mem_Ico {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < Real.pi / 2) :
    0 ≤ Real.tan x := by
  simpa only [Real.tan_zero] using
    tan_le_tan_of_mem_Ioo (neg_neg_of_pos Real.pi_div_two_pos) Real.pi_div_two_pos hx1 hx0

private lemma sqrt_div_mul_inv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Real.sqrt (β / α) * Real.sqrt (α / β) = 1 := by
  rw [← Real.sqrt_mul (div_nonneg hβ.le hα.le), div_mul_div_cancel₀ hα.ne',
    div_self hβ.ne', Real.sqrt_one]

private lemma rpow_tan_mono {c p θ₁ θ₂ : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (h1_0 : 0 ≤ θ₁) (h1_lt : θ₁ < Real.pi / 2) (h2_lt : θ₂ < Real.pi / 2) (hle : θ₁ ≤ θ₂) :
    (c * Real.tan θ₁) ^ p ≤ (c * Real.tan θ₂) ^ p :=
  Real.rpow_le_rpow (mul_nonneg hc (tan_nonneg_of_mem_Ico h1_0 h1_lt))
    (mul_le_mul_of_nonneg_left
      (tan_le_tan_of_mem_Ioo (by linarith [Real.pi_div_two_pos]) h1_lt h2_lt hle) hc) hp

/-- Nonnegativity of `PaperLib.ODE.biPowerEnvelope` for `0 < δ`. -/
theorem biPowerEnvelope_nonneg {α β δ : ℝ} (hδ : 0 < δ) (r t : ℝ) :
    0 ≤ biPowerEnvelope α β δ r t := by
  rw [biPowerEnvelope_eq_unclamped hδ, biPowerUnclamped]
  obtain ⟨h0, hlt⟩ := biPowerAngle_bounds (α := α) (β := β) hδ (max 0 r) t
  exact Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (tan_nonneg_of_mem_Ico h0 hlt)) _

/-- At `t = 0`, `biPowerEnvelope α β δ r 0 = max 0 r` (`0 < α`, `0 < β`, `0 < δ`). -/
theorem biPowerEnvelope_zero_right {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (r : ℝ) :
    biPowerEnvelope α β δ r 0 = max 0 r := by
  by_cases hr : r ≤ 0
  · rw [biPowerEnvelope_of_nonpos hr, max_eq_left hr]
  · have hr_pos : 0 < r := not_le.mp hr
    rw [biPowerEnvelope, ite_eq_right hr, max_self, mul_zero, sub_zero, max_eq_right hr_pos.le,
      max_eq_right (Real.arctan_zero ▸ Real.arctan_le_arctan_iff.mpr
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hr_pos.le _))),
      Real.tan_arctan, ← mul_assoc, sqrt_div_mul_inv hα hβ, one_mul,
      ← Real.rpow_mul hr_pos.le, mul_one_div_cancel hδ.ne', Real.rpow_one]

/-- Monotonicity of `PaperLib.ODE.biPowerEnvelope α β δ r t` in radius `r` (`0 < δ`). -/
theorem monotone_biPowerEnvelope_left {α β δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Monotone (fun r ↦ biPowerEnvelope α β δ r t) := fun r₁ r₂ hr ↦ by
  dsimp only; rw [biPowerEnvelope_eq_unclamped hδ, biPowerEnvelope_eq_unclamped hδ,
    biPowerUnclamped, biPowerUnclamped]
  have hb₁ := biPowerAngle_bounds (α := α) (β := β) hδ (max 0 r₁) t
  exact rpow_tan_mono (Real.sqrt_nonneg _) (one_div_pos.mpr hδ).le hb₁.1 hb₁.2
    (biPowerAngle_bounds (α := α) (β := β) hδ (max 0 r₂) t).2 (by gcongr)

/-- Antitonicity of `PaperLib.ODE.biPowerEnvelope α β δ r t` in time `t` (`0 < δ`). -/
theorem antitone_biPowerEnvelope_right {α β δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    Antitone (fun t ↦ biPowerEnvelope α β δ r t) := fun t₁ t₂ ht ↦ by
  dsimp only; rw [biPowerEnvelope_eq_unclamped hδ, biPowerEnvelope_eq_unclamped hδ,
    biPowerUnclamped, biPowerUnclamped]
  have hb₂ := biPowerAngle_bounds (α := α) (β := β) hδ (max 0 r) t₂
  exact rpow_tan_mono (Real.sqrt_nonneg _) (one_div_pos.mpr hδ).le hb₂.1 hb₂.2
    (biPowerAngle_bounds (α := α) (β := β) hδ (max 0 r) t₁).2 (by gcongr)

/-- Joint continuity of `(r, t) ↦ PaperLib.ODE.biPowerEnvelope α β δ r t` on `ℝ × ℝ` (`0 < δ`). -/
theorem continuous_biPowerEnvelope {α β δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun p : ℝ × ℝ ↦ biPowerEnvelope α β δ p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ biPowerEnvelope α β δ p.1 p.2) =
    fun p : ℝ × ℝ ↦ biPowerUnclamped α β δ (max 0 p.1) (max 0 p.2) from
    funext fun ⟨r, t⟩ ↦ biPowerEnvelope_eq_unclamped hδ r t]
  let θ : ℝ × ℝ → ℝ := fun p ↦ max 0 (Real.arctan (Real.sqrt (α / β) * (max 0 p.1) ^ δ) -
    δ * Real.sqrt (α * β) * max 0 p.2)
  have hθ : Continuous θ :=
    continuous_const.max ((Real.continuous_arctan.comp (continuous_const.mul
      ((continuous_const.max continuous_fst).rpow_const fun _ ↦ Or.inr hδ.le))).sub
      (continuous_const.mul (continuous_const.max continuous_snd)))
  refine (continuous_const.mul (continuous_iff_continuousAt.mpr fun p ↦
    ContinuousAt.comp (g := Real.tan) (f := θ) (Real.continuousAt_tan.mpr
      (Real.cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos Real.pi_div_two_pos).trans_le (le_max_left 0 _),
        (biPowerAngle_bounds (α := α) (β := β) hδ (max 0 p.1) p.2).2⟩).ne')
      hθ.continuousAt)).rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hδ).le

/-- Uniform vanishing of `biPowerEnvelope` for `t ≥ biPowerSettlingBound α β δ`. -/
theorem biPowerEnvelope_eq_zero_of_ge {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (r : ℝ) {t : ℝ} (ht : biPowerSettlingBound α β δ ≤ t) :
    biPowerEnvelope α β δ r t = 0 := by
  by_cases hr : r ≤ 0
  · exact biPowerEnvelope_of_nonpos hr
  · rw [biPowerEnvelope, ite_eq_right hr]
    have hsq : 0 < Real.sqrt (α * β) := Real.sqrt_pos.mpr (mul_pos hα hβ)
    have hge : Real.pi / 2 ≤ δ * Real.sqrt (α * β) * max 0 t := by
      rw [max_eq_right ((biPowerSettlingBound_pos hα hβ hδ).le.trans ht)]
      exact (show Real.pi / 2 = δ * Real.sqrt (α * β) * biPowerSettlingBound α β δ by
        rw [biPowerSettlingBound]; field_simp [hδ.ne', hsq.ne']).trans_le
        (mul_le_mul_of_nonneg_left ht (mul_nonneg hδ.le hsq.le))
    rw [max_eq_left (by linarith [Real.arctan_lt_pi_div_two (Real.sqrt (α / β) * r ^ δ)]),
      Real.tan_zero, mul_zero, Real.zero_rpow (one_div_pos.mpr hδ).ne']

/-- Strictly monotone class-$\mathcal{KL}$ comparison upper bound for `biPowerEnvelope`. -/
@[expose] noncomputable def biPowerKL (α β δ r t : ℝ) : ℝ :=
  biPowerEnvelope α β δ r t + max 0 r * Real.exp (-t)

/-- For `0 < α`, `0 < β`, `0 < δ`, `PaperLib.ODE.biPowerKL α β δ` belongs to `ODE.IsClassKL`. -/
theorem isClassKL_biPowerKL {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) :
    IsClassKL (biPowerKL α β δ) := by
  rw [isClassKL_iff]
  refine ⟨fun t _ ↦ ⟨(((continuous_biPowerEnvelope hδ).comp
    (continuous_id.prodMk continuous_const)).add
    ((continuous_const.max continuous_id).mul continuous_const)).continuousOn,
    by simp [biPowerKL], fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_⟩,
    fun r _ ↦ ⟨fun t₁ _ t₂ _ hle ↦ add_le_add (antitone_biPowerEnvelope_right hδ r hle)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle)) (le_max_left 0 r)), ?_⟩⟩
  · simp only [biPowerKL]; rw [max_eq_right hr₁, max_eq_right hr₂]
    exact add_lt_add_of_le_of_lt (monotone_biPowerEnvelope_left hδ t hlt.le)
      (mul_lt_mul_of_pos_right hlt (Real.exp_pos (-t)))
  · refine (by simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (max 0 r) :
      Tendsto (fun t : ℝ ↦ max 0 r * Real.exp (-t)) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_ge_atTop (biPowerSettlingBound α β δ)] with t ht
    rw [biPowerKL, biPowerEnvelope_eq_zero_of_ge hα hβ hδ r ht, zero_add]

/-- Explicit closed-form global forward solution of the scalar bi-power ODE from `(t₀, x₀)`. -/
@[expose] noncomputable def biPowerTrajectory (α β δ t₀ x₀ t : ℝ) : ℝ :=
  scalarSgn x₀ * biPowerEnvelope α β δ |x₀| (t - t₀)

private lemma scalarSgn_mul_abs (x : ℝ) : scalarSgn x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [scalarSgn_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [scalarSgn_of_pos hx, abs_of_pos hx, one_mul]

/-- Initial condition `biPowerTrajectory α β δ t₀ x₀ t₀ = x₀` (`0 < α`, `0 < β`, `0 < δ`). -/
@[simp] theorem biPowerTrajectory_init {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (t₀ x₀ : ℝ) : biPowerTrajectory α β δ t₀ x₀ t₀ = x₀ := by
  rw [biPowerTrajectory, sub_self, biPowerEnvelope_zero_right hα hβ hδ,
    max_eq_right (abs_nonneg x₀), scalarSgn_mul_abs]

/-- Uniform vanishing of `biPowerTrajectory` for `t ≥ t₀ + biPowerSettlingBound α β δ`. -/
theorem biPowerTrajectory_eq_zero_of_ge {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (t₀ x₀ : ℝ) {t : ℝ} (ht : t₀ + biPowerSettlingBound α β δ ≤ t) :
    biPowerTrajectory α β δ t₀ x₀ t = 0 := by
  rw [biPowerTrajectory, biPowerEnvelope_eq_zero_of_ge hα hβ hδ |x₀| (by linarith), mul_zero]

private lemma hasDerivAt_max_zero_rpow {p : ℝ} (hp : 1 < p) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (max 0 z) ^ p) (p * (max 0 y) ^ (p - 1)) y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [max_eq_left hy.le, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy] with z hz; rw [max_eq_left hz.le, Real.zero_rpow hp0.ne']
  · rw [max_self, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero,
      hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [max_self, Real.zero_rpow hp0.ne', sub_zero, smul_eq_mul, zero_add]
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne'] using
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with h hne
    have habs : 0 < |h| := abs_pos.mpr hne
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (le_max_left 0 h) p)]
    calc |h|⁻¹ * (max 0 h) ^ p ≤ |h|⁻¹ * |h| ^ p := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (le_max_left 0 h) (max_le (abs_nonneg h) (le_abs_self h)) hp0.le)
          (inv_nonneg.mpr habs.le)
      _ = |h| ^ (p - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add habs (-1) p, show -1 + p = p - 1 by ring]
  · rw [max_eq_right hy.le]
    refine (Real.hasDerivAt_rpow_const (p := p) (Or.inl hy.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz; rw [max_eq_right hz.le]

private lemma hasDerivAt_biPowerUnclamped {α β δ r τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hτ : 0 ≤ τ) :
    HasDerivAt (biPowerUnclamped α β δ r)
      (biPowerField α β δ (biPowerUnclamped α β δ r τ)) τ := by
  let θ₀ : ℝ := Real.arctan (Real.sqrt (α / β) * r ^ δ); let ω : ℝ := δ * Real.sqrt (α * β)
  have hω_pos : 0 < ω := mul_pos hδ₀ (Real.sqrt_pos.mpr (mul_pos hα hβ))
  have hp_gt : 1 < 1 / δ := one_lt_one_div hδ₀ hδ₁
  have hlin_cont : Continuous (fun s ↦ θ₀ - ω * s) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  rcases lt_or_ge (θ₀ - ω * τ) 0 with hneg | hnn
  · rw [biPowerUnclamped_of_angle_nonpos hδ₀ hneg.le, biPowerField_zero]
    refine (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hlin_cont.continuousAt.eventually (Iio_mem_nhds hneg)] with s hs
    exact biPowerUnclamped_of_angle_nonpos hδ₀ hs.le
  · have hθ_lt : θ₀ - ω * τ < Real.pi / 2 := by
      linarith [mul_nonneg hω_pos.le hτ, Real.arctan_lt_pi_div_two (Real.sqrt (α / β) * r ^ δ)]
    have hθ_gt : -(Real.pi / 2) < θ₀ - ω * τ := by linarith [Real.pi_div_two_pos]
    let u : ℝ → ℝ := fun s ↦ Real.sqrt (β / α) * Real.tan (θ₀ - ω * s)
    have hev : biPowerUnclamped α β δ r =ᶠ[𝓝 τ] fun s ↦ (max 0 (u s)) ^ (1 / δ) := by
      filter_upwards [hlin_cont.continuousAt.eventually (Ioo_mem_nhds hθ_gt hθ_lt)] with s hs
      rw [biPowerUnclamped]
      rcases le_or_gt (θ₀ - ω * s) 0 with hs_le | hs_pos
      · have htan_le : Real.tan (θ₀ - ω * s) ≤ 0 := by
          simpa only [Real.tan_zero] using tan_le_tan_of_mem_Ioo hs.1 hs.2 Real.pi_div_two_pos hs_le
        rw [max_eq_left hs_le, Real.tan_zero, mul_zero,
          max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) htan_le)]
      · rw [max_eq_right hs_pos.le,
          max_eq_right (mul_nonneg (Real.sqrt_nonneg _) (tan_nonneg_of_mem_Ico hs_pos.le hs.2))]
    have hcos_ne : Real.cos (θ₀ - ω * τ) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨hθ_gt, hθ_lt⟩).ne'
    have hu_d := (HasDerivAt.comp τ (Real.hasDerivAt_tan hcos_ne)
      (by simpa using ((hasDerivAt_id τ).const_mul ω).const_sub θ₀ :
        HasDerivAt (fun s ↦ θ₀ - ω * s) (-ω) τ)).const_mul (Real.sqrt (β / α))
    have hpow_d := HasDerivAt.comp (h₂ := fun z : ℝ ↦ (max 0 z) ^ (1 / δ)) (h := u) τ
      (hasDerivAt_max_zero_rpow hp_gt (u τ)) hu_d
    refine (hpow_d.congr_of_eventuallyEq hev).congr_deriv ?_
    rcases hnn.eq_or_lt with hzero | hpos
    · have hu0 : u τ = 0 := by dsimp only [u]; rw [← hzero, Real.tan_zero, mul_zero]
      rw [biPowerUnclamped_of_angle_nonpos hδ₀ hzero.symm.le, biPowerField_zero, hu0, max_self,
        Real.zero_rpow (sub_pos.mpr hp_gt).ne']; ring
    · have hu_pos : 0 < u τ := mul_pos (Real.sqrt_pos.mpr (div_pos hβ hα))
        (Real.tan_pos_of_pos_of_lt_pi_div_two hpos hθ_lt)
      set Eτ : ℝ := biPowerUnclamped α β δ r τ
      have hEτ_eq : Eτ = (u τ) ^ (1 / δ) := by
        dsimp only [Eτ]; rw [biPowerUnclamped, max_eq_right hpos.le]
      have hEτ_pos : 0 < Eτ := hEτ_eq ▸ Real.rpow_pos_of_pos hu_pos _
      have hsec_sq : 1 / Real.cos (θ₀ - ω * τ) ^ 2 = 1 + Real.tan (θ₀ - ω * τ) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_ne),
          add_comm, Real.sin_sq_add_cos_sq]
      have hsqrt_ω : Real.sqrt (β / α) * ω = δ * β := by
        dsimp only [ω]; rw [mul_left_comm, ← Real.sqrt_mul (div_nonneg hβ.le hα.le),
          div_mul_eq_mul_div, mul_comm β, mul_assoc, mul_div_cancel_left₀ _ hα.ne',
          Real.sqrt_mul_self hβ.le]
      have hu_rpow : Eτ ^ δ = u τ := by
        rw [hEτ_eq, ← Real.rpow_mul hu_pos.le, one_div_mul_cancel hδ₀.ne', Real.rpow_one]
      have htan_sq : Real.tan (θ₀ - ω * τ) ^ 2 = (α / β) * Eτ ^ (2 * δ) := by
        have hu2 : (β / α) * Real.tan (θ₀ - ω * τ) ^ 2 = Eτ ^ (2 * δ) := by
          rw [show (β / α) * Real.tan (θ₀ - ω * τ) ^ 2 = u τ ^ 2 by
                dsimp only [u]; rw [mul_pow, Real.sq_sqrt (div_nonneg hβ.le hα.le)],
              ← hu_rpow, ← Real.rpow_natCast (Eτ ^ δ) 2, ← Real.rpow_mul hEτ_pos.le]
          congr 1; ring
        rw [← hu2]; field_simp [hα.ne', hβ.ne']
      have hu_pow1 : (u τ) ^ (1 / δ - 1) = Eτ ^ (1 - δ) := by
        rw [← hu_rpow, ← Real.rpow_mul hEτ_pos.le]; congr 1; field_simp [hδ₀.ne']
      rw [max_eq_right hu_pos.le, biPowerField, signedRpow_of_pos hEτ_pos,
        signedRpow_of_pos hEτ_pos, hsec_sq, htan_sq, hu_pow1,
        show 1 / δ * Eτ ^ (1 - δ) * (Real.sqrt (β / α) * ((1 + α / β * Eτ ^ (2 * δ)) * -ω)) =
        -((1 / δ) * (Real.sqrt (β / α) * ω)) *
        (Eτ ^ (1 - δ) + (α / β) * (Eτ ^ (1 - δ) * Eτ ^ (2 * δ))) by ring,
        hsqrt_ω, ← Real.rpow_add hEτ_pos, show 1 - δ + 2 * δ = 1 + δ by ring]
      field_simp [hδ₀.ne', hβ.ne']; ring

/-- Right-sided forward ODE derivative of `biPowerTrajectory` on `[t₀, ∞)`. -/
theorem hasDerivWithinAt_biPowerTrajectory {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (t₀ x₀ : ℝ) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt (biPowerTrajectory α β δ t₀ x₀)
      (biPowerField α β δ (biPowerTrajectory α β δ t₀ x₀ t)) (Ici t₀) t := by
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · rw [show biPowerTrajectory α β δ t₀ 0 = fun _ ↦ (0 : ℝ) from by ext s; simp [biPowerTrajectory],
      biPowerField_zero]
    exact hasDerivWithinAt_const t (Ici t₀) 0
  · have hdE := (HasDerivAt.comp (h₂ := biPowerUnclamped α β δ |x₀|) (h := fun s ↦ s - t₀) t
      (hasDerivAt_biPowerUnclamped hα hβ hδ₀ hδ₁ (sub_nonneg.mpr ht))
      ((hasDerivAt_id t).sub_const t₀)).congr_deriv (mul_one _)
    have hsgn : ∀ y, scalarSgn x₀ * biPowerField α β δ y =
        biPowerField α β δ (scalarSgn x₀ * y) := fun y ↦ by
      rcases lt_or_gt_of_ne hx₀ with h | h <;> simp [scalarSgn_of_neg, scalarSgn_of_pos, h]
    have hd_s : HasDerivWithinAt (fun s ↦ scalarSgn x₀ * biPowerUnclamped α β δ |x₀| (s - t₀))
        (biPowerField α β δ (scalarSgn x₀ * biPowerUnclamped α β δ |x₀| (t - t₀))) (Ici t₀) t := by
      rw [← hsgn]; exact (hdE.const_mul (scalarSgn x₀)).hasDerivWithinAt
    have hcongr : EqOn (biPowerTrajectory α β δ t₀ x₀)
        (fun s ↦ scalarSgn x₀ * biPowerUnclamped α β δ |x₀| (s - t₀)) (Ici t₀) := fun s hs ↦ by
      rw [biPowerTrajectory, biPowerEnvelope_eq_unclamped hδ₀,
        max_eq_right (abs_nonneg x₀), max_eq_right (sub_nonneg.mpr hs)]
    rw [hcongr ht]; exact hd_s.congr hcongr (hcongr ht)

/-- Two-sided derivative of `biPowerTrajectory` at `t > t₀`. -/
theorem hasDerivAt_biPowerTrajectory {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (t₀ x₀ : ℝ) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (biPowerTrajectory α β δ t₀ x₀)
      (biPowerField α β δ (biPowerTrajectory α β δ t₀ x₀ t)) t :=
  (hasDerivWithinAt_biPowerTrajectory hα hβ hδ₀ hδ₁ t₀ x₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- `biPowerTrajectory α β δ 0 x₀` is a global forward ODE solution of `biPowerField α β δ`. -/
theorem isGlobalForwardODESol_biPowerTrajectory {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (x₀ : ℝ) :
    IsGlobalForwardODESol (biPowerField α β δ) Set.univ x₀ (biPowerTrajectory α β δ 0 x₀) :=
  ⟨biPowerTrajectory_init hα hβ hδ₀ 0 x₀, fun _ _ ↦ mem_univ _,
    fun _ ht ↦ hasDerivWithinAt_biPowerTrajectory hα hβ hδ₀ hδ₁ 0 x₀ ht⟩

/-- AC trajectory upper bound `|x t| ≤ biPowerEnvelope α β δ |x t₀| (t - t₀)` for the scalar
bi-power ODE (`0 < α`, `0 < β`, `0 < δ < 1`). -/
theorem abs_le_biPowerEnvelope_of_ac_biPowerField {α β δ t₀ : ℝ} {x : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hx_ac : ∀ T > t₀, IsAbsolutelyContinuousOn x t₀ T)
    (hx_deriv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
      deriv x t = biPowerField α β δ (x t)) :
    ∀ t ≥ t₀, |x t| ≤ biPowerEnvelope α β δ |x t₀| (t - t₀) := by
  let v : ℝ → ℝ := fun s ↦ (1 / 2) * (x s) ^ 2; let μ' : ℝ := 2 / δ
  let α' : ℝ := (2 : ℝ) ^ (1 + δ / 2) * α; let β' : ℝ := (2 : ℝ) ^ (1 - δ / 2) * β
  have hv_deriv : ∀ T > t₀, ∀ᵐ s ∂(volume.restrict (Icc t₀ T)),
      0 < v s → deriv v s ≤ -α' * (v s) ^ (1 + 1 / μ') - β' * (v s) ^ (1 - 1 / μ') := fun T hT ↦ by
    filter_upwards [(hx_ac T hT).ae_hasDerivAt_deriv hT.le, hx_deriv T hT] with s hds heq _
    rw [heq] at hds; rw [(hasDerivAt_half_sq_of_biPowerField hδ₀ hδ₁ hds).deriv,
      show 1 + 1 / μ' = 1 + δ / 2 by dsimp only [μ']; field_simp [hδ₀.ne'],
      show 1 - 1 / μ' = 1 - δ / 2 by dsimp only [μ']; field_simp [hδ₀.ne']]
    dsimp only [v, α', β']; linarith
  have harctan := arctan_le_of_ac_deriv_le_polyakov
    (mul_pos (Real.rpow_pos_of_pos two_pos _) hα) (mul_pos (Real.rpow_pos_of_pos two_pos _) hβ)
    (by dsimp only [μ']; rw [one_lt_div hδ₀]; linarith) (fun s _ ↦ by dsimp only [v]; positivity)
    (fun T hT ↦ by simpa only [v, Real.norm_eq_abs, sq_abs] using
      isAbsolutelyContinuousOn_half_norm_sq hT.le (hx_ac T hT)) hv_deriv
  have hscale : ∀ z : ℝ, Real.sqrt (α' / β') * ((1 / 2) * z ^ 2) ^ (1 / μ') =
      Real.sqrt (α / β) * |z| ^ δ := fun z ↦ by
    have hdiv : α' / β' = (2 : ℝ) ^ δ * (α / β) := by
      dsimp only [α', β']; rw [mul_div_mul_comm, ← Real.rpow_sub two_pos]; congr 2; ring
    rw [show 1 / μ' = δ / 2 by dsimp only [μ']; field_simp [hδ₀.ne'], hdiv,
      Real.sqrt_mul (Real.rpow_nonneg two_pos.le δ), Real.sqrt_eq_rpow ((2 : ℝ) ^ δ),
      ← Real.rpow_mul two_pos.le, show δ * (1 / 2) = δ / 2 by ring, mul_right_comm,
      two_rpow_mul_half_sq_rpow, show 2 * (δ / 2) = δ by ring, mul_comm]
  intro t ht; have hineq := harctan t ht; dsimp only [v] at hineq
  rw [hscale (x t), hscale (x t₀), show Real.sqrt (α' * β') / μ' = δ * Real.sqrt (α * β) by
    dsimp only [α', β', μ']; rw [sqrt_two_rpow_prod]; field_simp [hδ₀.ne'],
    ← max_eq_right (sub_nonneg.mpr ht)] at hineq
  rw [biPowerEnvelope_eq_unclamped hδ₀ |x t₀| (t - t₀), max_eq_right (abs_nonneg (x t₀)),
    biPowerUnclamped]
  have hatan_nn : 0 ≤ Real.arctan (Real.sqrt (α / β) * |x t| ^ δ) :=
    Real.arctan_zero ▸ Real.arctan_le_arctan_iff.mpr
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
  calc |x t|
      = (Real.sqrt (β / α) * Real.tan (Real.arctan (Real.sqrt (α / β) * |x t| ^ δ))) ^ (1 / δ) := by
        rw [Real.tan_arctan, ← mul_assoc, sqrt_div_mul_inv hα hβ, one_mul]
        rcases eq_or_ne |x t| 0 with h0 | _
        · rw [h0, Real.zero_rpow hδ₀.ne', Real.zero_rpow (one_div_pos.mpr hδ₀).ne']
        · rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hδ₀.ne', Real.rpow_one]
    _ ≤ _ := rpow_tan_mono (Real.sqrt_nonneg _) (one_div_pos.mpr hδ₀).le hatan_nn
        (Real.arctan_lt_pi_div_two _)
        (biPowerAngle_bounds (α := α) (β := β) hδ₀ |x t₀| (t - t₀)).2 hineq

/-- Uniform fixed-time vanishing for AC solutions of the scalar bi-power ODE. -/
theorem eq_zero_of_ac_biPowerField {α β δ t₀ : ℝ} {x : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hx_ac : ∀ T > t₀, IsAbsolutelyContinuousOn x t₀ T)
    (hx_deriv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
      deriv x t = biPowerField α β δ (x t)) :
    ∀ t ≥ t₀ + biPowerSettlingBound α β δ, x t = 0 := fun t ht ↦ by
  have hb_pos : 0 < biPowerSettlingBound α β δ := biPowerSettlingBound_pos hα hβ hδ₀
  have hle := abs_le_biPowerEnvelope_of_ac_biPowerField hα hβ hδ₀ hδ₁ hx_ac hx_deriv t (by linarith)
  rw [biPowerEnvelope_eq_zero_of_ge hα hβ hδ₀ |x t₀| (by linarith)] at hle
  exact abs_nonpos_iff.mp hle

end BiPowerODE

/-! ## 5. Time-Varying Cumulative and Improper Gain Weights -/

section CumulativeWeights

/-- Cumulative gain weight `N(t) = ∫ s in t₀..t, g s` starting at `t₀`. -/
@[expose] noncomputable def cumulativeWeight (t₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in t₀..t, g s

/-- At the initial time `t₀`, the cumulative weight vanishes. -/
@[simp, grind =] theorem cumulativeWeight_self (t₀ : ℝ) (g : ℝ → ℝ) :
    cumulativeWeight t₀ g t₀ = 0 := by simp [cumulativeWeight]

/-- Cumulative weight of a constant gain schedule `β`. -/
@[simp] theorem cumulativeWeight_const (t₀ β t : ℝ) :
    cumulativeWeight t₀ (fun _ ↦ β) t = β * (t - t₀) := by
  simp [cumulativeWeight, smul_eq_mul, mul_comm]

private lemma intervalIntegrable_Ici {t₀ a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici t₀)) (ha : t₀ ≤ a) (hb : t₀ ≤ b) :
    IntervalIntegrable g volume a b :=
  ContinuousOn.intervalIntegrable (hg.mono fun _ hx ↦ le_trans (le_min ha hb) hx.1)

/-- Difference of cumulative weights equals the interval integral on `[a, b] ⊆ [t₀, +∞)`. -/
theorem cumulativeWeight_sub_cumulativeWeight {t₀ a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici t₀)) (ha : t₀ ≤ a) (hb : t₀ ≤ b) :
    cumulativeWeight t₀ g b - cumulativeWeight t₀ g a = ∫ s in a..b, g s := by
  simp only [cumulativeWeight]
  rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_Ici hg le_rfl ha) (intervalIntegrable_Ici hg ha hb)]

/-- Extended nonnegative improper integral `∫⁻ s in Ioi t₀, ENNReal.ofReal (g s)` on `(t₀, +∞)`. -/
@[expose] noncomputable def improperWeight (t₀ : ℝ) (g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi t₀, ENNReal.ofReal (g s)

/-- Any strictly positive constant gain schedule has infinite improper weight `⊤`. -/
@[simp] theorem improperWeight_const {t₀ β : ℝ} (hβ : 0 < β) :
    improperWeight t₀ (fun _ ↦ β) = ⊤ := by
  rw [improperWeight, setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top]
  exact (ENNReal.ofReal_pos.mpr hβ).ne'

/-- Inverse cumulative weight hitting time `N_g⁻¹(c)` on `[t₀, +∞)`. -/
@[expose] noncomputable def cumulativeWeightInv (t₀ : ℝ) (g : ℝ → ℝ) (c : ℝ) : ℝ :=
  Classical.epsilon (fun t ↦ t₀ ≤ t ∧ cumulativeWeight t₀ g t = c)

/-- Fixed-time settling bound `N₁⁻¹(N₁(N₂⁻¹(1 / (Θ₂ (p₂ - 1)))) + 1 / (Θ₁ (1 - p₁)))`. -/
@[expose] noncomputable def fixedTimeSettlingBound (t₀ Θ₁ Θ₂ p₁ p₂ : ℝ) (g₁ g₂ : ℝ → ℝ) : ℝ :=
  cumulativeWeightInv t₀ g₁
    (cumulativeWeight t₀ g₁ (cumulativeWeightInv t₀ g₂ (1 / (Θ₂ * (p₂ - 1)))) +
      1 / (Θ₁ * (1 - p₁)))

/-- Threshold equivalence: `ENNReal.ofReal c < improperWeight t₀ g` iff
`c < cumulativeWeight t₀ g t` for some `t ≥ t₀`. -/
theorem ofReal_lt_improperWeight_iff {t₀ c : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici t₀)) (hg_nonneg : ∀ s ∈ Ici t₀, 0 ≤ g s) (hc : 0 ≤ c) :
    ENNReal.ofReal c < improperWeight t₀ g ↔ ∃ t ≥ t₀, c < cumulativeWeight t₀ g t := by
  have hofReal_eq : ∀ t ≥ t₀,
      ENNReal.ofReal (cumulativeWeight t₀ g t) = ∫⁻ s in Ioc t₀ t, ENNReal.ofReal (g s) := by
    intro t ht; rw [cumulativeWeight, intervalIntegral.integral_of_le ht]
    refine ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
        (intervalIntegrable_Ici hg le_rfl ht)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hg_nonneg s hs.1.le
  constructor
  · intro hlt; by_contra hno; push Not at hno
    have hunion : Ioi t₀ = ⋃ n : ℕ, Ioc t₀ (t₀ + (n : ℝ)) := by
      ext s; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      exact ⟨fun hs ↦ let ⟨n, hn⟩ := exists_nat_ge (s - t₀); ⟨n, hs, by linarith⟩,
        fun ⟨_, hs, _⟩ ↦ hs⟩
    have himp_le : improperWeight t₀ g ≤ ENNReal.ofReal c := by
      rw [improperWeight, hunion, setLIntegral_iUnion_of_directed _
        (Monotone.directed_le fun m n hmn ↦ Ioc_subset_Ioc_right (by gcongr))]
      refine iSup_le fun n ↦ ?_
      have htn : t₀ ≤ t₀ + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
      rw [← hofReal_eq _ htn]; exact ENNReal.ofReal_le_ofReal (hno _ htn)
    exact not_lt_of_ge himp_le hlt
  · rintro ⟨t, ht, hct⟩
    calc ENNReal.ofReal c < ENNReal.ofReal (cumulativeWeight t₀ g t) :=
          (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hc hct)).mpr hct
      _ = ∫⁻ s in Ioc t₀ t, ENNReal.ofReal (g s) := hofReal_eq t ht
      _ ≤ improperWeight t₀ g :=
          lintegral_mono' (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl

/-- Continuity of `cumulativeWeight t₀ g` on `[t₀, +∞)` for continuous `g`. -/
theorem continuousOn_cumulativeWeight {t₀ : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Ici t₀)) :
    ContinuousOn (cumulativeWeight t₀ g) (Ici t₀) := fun t ht ↦ by
  have hint : IntervalIntegrable g volume t₀ (t + 1) :=
    intervalIntegrable_Ici hg le_rfl (by linarith [mem_Ici.mp ht])
  have hprim : ContinuousOn (cumulativeWeight t₀ g) (Icc t₀ (t + 1)) := by
    have h0 := intervalIntegral.continuousOn_primitive_interval' (a := t₀) hint left_mem_uIcc
    rwa [uIcc_of_le (by linarith [mem_Ici.mp ht])] at h0
  refine (hprim t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t))] with s hs hlt; exact ⟨hs, hlt.le⟩

/-- Right-hand derivative of `cumulativeWeight t₀ g` at every `t ≥ t₀`. -/
theorem hasDerivWithinAt_cumulativeWeight {t₀ t : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici t₀)) (ht : t₀ ≤ t) :
    HasDerivWithinAt (cumulativeWeight t₀ g) (g t) (Ici t) t := by
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici t) (t := Ioi t)
    (intervalIntegrable_Ici hg le_rfl ht)
    ((hg.mono (Ioi_subset_Ici ht)).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t)
    ((hg t ht).mono (Ioi_subset_Ici ht))
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hd ⊢
  simpa only [cumulativeWeight] using hd

/-- Strict monotonicity of `cumulativeWeight t₀ g` on `[t₀, +∞)` for positive continuous `g`. -/
theorem strictMonoOn_cumulativeWeight {t₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici t₀)) (hg_pos : ∀ s ∈ Ici t₀, 0 < g s) :
    StrictMonoOn (cumulativeWeight t₀ g) (Ici t₀) := fun a ha b hb hab ↦ by
  rw [← sub_pos, cumulativeWeight_sub_cumulativeWeight hg ha hb]
  exact intervalIntegral.integral_pos hab
    (hg.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)))
    (fun x (hx : x ∈ Ioc a b) ↦ (hg_pos x (ha.trans hx.1.le)).le)
    ⟨a, left_mem_Icc.mpr hab.le, hg_pos a ha⟩

/-- Existence and uniqueness of the hitting time solving `cumulativeWeight t₀ g t = c`. -/
theorem existsUnique_cumulativeWeight_eq {t₀ c : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici t₀)) (hg_pos : ∀ s ∈ Ici t₀, 0 < g s)
    (hc : 0 ≤ c) (himp : ENNReal.ofReal c < improperWeight t₀ g) :
    ∃! t, t₀ ≤ t ∧ cumulativeWeight t₀ g t = c := by
  obtain ⟨t₁, ht₁, hct₁⟩ :=
    (ofReal_lt_improperWeight_iff hg (fun s hs ↦ (hg_pos s hs).le) hc).mp himp
  obtain ⟨t, ht_icc, htc⟩ := intermediate_value_Icc ht₁
    ((continuousOn_cumulativeWeight hg).mono Icc_subset_Ici_self)
    (by rw [cumulativeWeight_self]; exact ⟨hc, hct₁.le⟩)
  exact ⟨t, ⟨ht_icc.1, htc⟩, fun y ⟨hy, hyc⟩ ↦
    (strictMonoOn_cumulativeWeight hg hg_pos).injOn hy ht_icc.1 (hyc.trans htc.symm)⟩

/-- Hitting-time specification for `PaperLib.ODE.cumulativeWeightInv`. -/
theorem cumulativeWeightInv_spec {t₀ c : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici t₀)) (hg_pos : ∀ s ∈ Ici t₀, 0 < g s)
    (hc : 0 ≤ c) (himp : ENNReal.ofReal c < improperWeight t₀ g) :
    t₀ ≤ cumulativeWeightInv t₀ g c ∧
      cumulativeWeight t₀ g (cumulativeWeightInv t₀ g c) = c :=
  Classical.epsilon_spec (existsUnique_cumulativeWeight_eq hg hg_pos hc himp).exists

/-- Characterization of `cumulativeWeightInv t₀ g c = t` under strict positivity. -/
theorem cumulativeWeightInv_eq_iff {t₀ c t : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici t₀)) (hg_pos : ∀ s ∈ Ici t₀, 0 < g s)
    (hc : 0 ≤ c) (himp : ENNReal.ofReal c < improperWeight t₀ g) :
    cumulativeWeightInv t₀ g c = t ↔ t₀ ≤ t ∧ cumulativeWeight t₀ g t = c := by
  have hspec := cumulativeWeightInv_spec hg hg_pos hc himp
  exact ⟨fun h ↦ h ▸ hspec, fun ⟨ht, htc⟩ ↦
    (strictMonoOn_cumulativeWeight hg hg_pos).injOn hspec.1 ht (hspec.2.trans htc.symm)⟩

/-- Strict inequality `t₀ < cumulativeWeightInv t₀ g c` for `0 < c`. -/
theorem lt_cumulativeWeightInv_of_pos {t₀ c : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici t₀)) (hg_pos : ∀ s ∈ Ici t₀, 0 < g s)
    (hc : 0 < c) (himp : ENNReal.ofReal c < improperWeight t₀ g) :
    t₀ < cumulativeWeightInv t₀ g c := by
  obtain ⟨hle, heq⟩ := cumulativeWeightInv_spec hg hg_pos hc.le himp
  refine lt_of_le_of_ne hle fun heq₀ ↦ ?_
  rw [← heq₀, cumulativeWeight_self] at heq; linarith

/-- At `c = 0`, `cumulativeWeightInv t₀ g 0 = t₀` for strictly positive continuous schedules. -/
@[simp, grind =] theorem cumulativeWeightInv_zero {t₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici t₀)) (hg_pos : ∀ s ∈ Ici t₀, 0 < g s) :
    cumulativeWeightInv t₀ g 0 = t₀ :=
  (cumulativeWeightInv_eq_iff hg hg_pos le_rfl
    ((ofReal_lt_improperWeight_iff hg (fun s hs ↦ (hg_pos s hs).le) le_rfl).mpr
      ⟨t₀ + 1, by linarith, cumulativeWeight_self t₀ g ▸
        strictMonoOn_cumulativeWeight hg hg_pos le_rfl (mem_Ici.mpr (by linarith))
          (by linarith)⟩)).mpr ⟨le_rfl, cumulativeWeight_self t₀ g⟩

/-- Closed-form inverse cumulative weight for a strictly positive constant gain `β`. -/
@[simp] theorem cumulativeWeightInv_const {t₀ β c : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) :
    cumulativeWeightInv t₀ (fun _ ↦ β) c = t₀ + c / β := by
  refine (cumulativeWeightInv_eq_iff continuousOn_const (fun _ _ ↦ hβ) hc
    (by rw [improperWeight_const hβ]; exact ENNReal.ofReal_lt_top)).mpr
    ⟨le_add_of_nonneg_right (div_nonneg hc hβ.le), ?_⟩
  rw [cumulativeWeight_const]; field_simp [hβ.ne']; ring

/-- Closed-form constant-gain fixed-time settling bound for positive constants `β₁, β₂`. -/
theorem fixedTimeSettlingBound_const {t₀ Θ₁ Θ₂ p₁ p₂ β₁ β₂ : ℝ}
    (hΘ₁ : 0 < Θ₁) (hΘ₂ : 0 < Θ₂) (hp₁ : p₁ < 1) (hp₂ : 1 < p₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    fixedTimeSettlingBound t₀ Θ₁ Θ₂ p₁ p₂ (fun _ ↦ β₁) (fun _ ↦ β₂) =
      t₀ + 1 / (Θ₂ * β₂ * (p₂ - 1)) + 1 / (Θ₁ * β₁ * (1 - p₁)) := by
  have hc₂ : 0 ≤ 1 / (Θ₂ * (p₂ - 1)) := by positivity [sub_pos.mpr hp₂]
  rw [fixedTimeSettlingBound, cumulativeWeightInv_const hβ₂ hc₂, cumulativeWeight_const,
    cumulativeWeightInv_const hβ₁ (by rw [add_sub_cancel_left]; positivity [sub_pos.mpr hp₁])]
  field_simp [hβ₁.ne', hβ₂.ne', hΘ₁.ne', hΘ₂.ne', (sub_pos.mpr hp₁).ne', (sub_pos.mpr hp₂).ne']
  ring

/-- Ordering `t₀ < t₂ < fixedTimeSettlingBound` under the divergent threshold inequalities. -/
theorem lt_fixedTimeSettlingBound {t₀ Θ₁ Θ₂ p₁ p₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hΘ₁ : 0 < Θ₁) (hΘ₂ : 0 < Θ₂) (hp₁ : p₁ < 1) (hp₂ : 1 < p₂)
    (hg₁ : ContinuousOn g₁ (Ici t₀)) (hg₁_pos : ∀ s ∈ Ici t₀, 0 < g₁ s)
    (hg₂ : ContinuousOn g₂ (Ici t₀)) (hg₂_pos : ∀ s ∈ Ici t₀, 0 < g₂ s)
    (hI₂ : ENNReal.ofReal (1 / (Θ₂ * (p₂ - 1))) < improperWeight t₀ g₂)
    (hI₁ : ENNReal.ofReal (cumulativeWeight t₀ g₁
        (cumulativeWeightInv t₀ g₂ (1 / (Θ₂ * (p₂ - 1)))) + 1 / (Θ₁ * (1 - p₁))) <
      improperWeight t₀ g₁) :
    t₀ < cumulativeWeightInv t₀ g₂ (1 / (Θ₂ * (p₂ - 1))) ∧
      cumulativeWeightInv t₀ g₂ (1 / (Θ₂ * (p₂ - 1))) <
        fixedTimeSettlingBound t₀ Θ₁ Θ₂ p₁ p₂ g₁ g₂ := by
  have hc₁ : 0 < 1 / (Θ₁ * (1 - p₁)) := by positivity [sub_pos.mpr hp₁]
  set t₂ := cumulativeWeightInv t₀ g₂ (1 / (Θ₂ * (p₂ - 1)))
  have ht₂ : t₀ < t₂ :=
    lt_cumulativeWeightInv_of_pos hg₂ hg₂_pos (by positivity [sub_pos.mpr hp₂]) hI₂
  have hnn : 0 ≤ cumulativeWeight t₀ g₁ t₂ :=
    cumulativeWeight_self t₀ g₁ ▸ (strictMonoOn_cumulativeWeight hg₁ hg₁_pos).monotoneOn
      le_rfl ht₂.le ht₂.le
  obtain ⟨hT_ge, hT_eq⟩ := cumulativeWeightInv_spec hg₁ hg₁_pos (by linarith) hI₁
  refine ⟨ht₂, by_contra fun hle ↦ ?_⟩
  linarith [(strictMonoOn_cumulativeWeight hg₁ hg₁_pos).monotoneOn hT_ge ht₂.le (not_lt.mp hle)]

end CumulativeWeights

/-! ## 6. Time-Varying Fixed-Time Comparison and Hilbert Convergence -/

section FixedTimeComparison

private lemma antitoneOn_of_right_deriv_pos_nonpos {t₀ : ℝ} {V V' : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Ici t₀)) (hV_nonneg : ∀ t ∈ Ici t₀, 0 ≤ V t)
    (hV_deriv : ∀ t ∈ Ici t₀, 0 < V t → HasDerivWithinAt V (V' t) (Ici t) t)
    (hV_nonpos : ∀ t ∈ Ici t₀, 0 < V t → V' t ≤ 0) :
    AntitoneOn V (Ici t₀) := fun a ha b _ hab ↦ by
  by_contra hlt; push Not at hlt
  let S : Set ℝ := {s ∈ Icc a b | V s ≤ V a}
  have hS_closed : IsClosed S :=
    (hV_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  let sStar := sSup S
  have hsStar : sStar ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, le_rfl⟩ hS_bdd
  have hsStar_lt : sStar < b := lt_of_le_of_ne hsStar.1.2 fun heq ↦ by
    rw [heq] at hsStar; exact not_lt_of_ge hsStar.2 hlt
  have hV_gt : ∀ s ∈ Ioc sStar b, V a < V s := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨hsStar.1.1.trans hs.1.le, hs.2⟩, hle⟩) hs.1
  have hV_le_on_Ioo : ∀ s₁ ∈ Ioo sStar b, V b ≤ V s₁ := fun s₁ hs₁ ↦ by
    have hs₁_ge : t₀ ≤ s₁ := ha.trans (hsStar.1.1.trans hs₁.1.le)
    have hcomp := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V) (V' := V')
      (a := s₁) (b := b) (lam := 0)
      (hV_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs₁_ge)))
      (fun s hs ↦ hV_deriv s (hs₁_ge.trans hs.1)
        ((hV_nonneg a ha).trans_lt (hV_gt s ⟨hs₁.1.trans_le hs.1, hs.2.le⟩)))
      (fun s hs ↦ by
        have h := hV_nonpos s (hs₁_ge.trans hs.1)
          ((hV_nonneg a ha).trans_lt (hV_gt s ⟨hs₁.1.trans_le hs.1, hs.2.le⟩))
        simpa only [neg_zero, zero_mul] using h) ⟨hs₁.2.le, le_rfl⟩
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using hcomp
  have hcont_r : ContinuousWithinAt V (Ioo sStar b) sStar :=
    (hV_cont sStar (ha.trans hsStar.1.1)).mono fun _ hx ↦ ha.trans (hsStar.1.1.trans hx.1.le)
  have hne_r : (𝓝[Ioo sStar b] sStar).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT hsStar_lt]; infer_instance
  linarith [hsStar.2, ge_of_tendsto hcont_r (eventually_nhdsWithin_of_forall hV_le_on_Ioo)]

private lemma power_weight_le_of_hasDerivWithinAt {t₀ a b Θ p : ℝ} {g V V' : ℝ → ℝ}
    (hp : p ≠ 1) (hg : ContinuousOn g (Ici t₀)) (ha : t₀ ≤ a) (hab : a ≤ b)
    (hV_cont : ContinuousOn V (Ici t₀)) (hV_pos : ∀ s ∈ Icc a b, 0 < V s)
    (hV_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV_dec : ∀ s ∈ Ico a b, V' s ≤ -Θ * g s * V s ^ p) :
    (1 - p)⁻¹ * V b ^ (1 - p) + Θ * cumulativeWeight t₀ g b ≤
      (1 - p)⁻¹ * V a ^ (1 - p) + Θ * cumulativeWeight t₀ g a := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  let Z : ℝ → ℝ := fun s ↦ (1 - p)⁻¹ * V s ^ (1 - p) + Θ * cumulativeWeight t₀ g s
  let Z' : ℝ → ℝ := fun s ↦ V s ^ (-p) * V' s + Θ * g s
  have hsub : Icc a b ⊆ Ici t₀ := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)
  have hZ_cont : ContinuousOn Z (Icc a b) :=
    (continuousOn_const.mul ((hV_cont.mono hsub).rpow_const fun s hs ↦
      Or.inl (hV_pos s hs).ne')).add
      (continuousOn_const.mul ((continuousOn_cumulativeWeight hg).mono hsub))
  have hZ_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt Z (Z' s) (Ici s) s := fun s hs ↦ by
    have hs_pos := hV_pos s (Ico_subset_Icc_self hs)
    have hpow : HasDerivWithinAt (fun u ↦ (1 - p)⁻¹ * V u ^ (1 - p))
        (V s ^ (-p) * V' s) (Ici s) s := by
      refine (((hV_deriv s hs).rpow_const (Or.inl hs_pos.ne')).const_mul (1 - p)⁻¹).congr_deriv ?_
      rw [show (1 - p) - 1 = -p by ring]; field_simp [h1p]
    exact hpow.add ((hasDerivWithinAt_cumulativeWeight hg (ha.trans hs.1)).const_mul Θ)
  have hZ_nonpos : ∀ s ∈ Ico a b, Z' s ≤ -0 * Z s := fun s hs ↦ by
    have hs_pos := hV_pos s (Ico_subset_Icc_self hs)
    have hmul := mul_le_mul_of_nonneg_left (hV_dec s hs) (Real.rpow_pos_of_pos hs_pos (-p)).le
    have hprod : V s ^ (-p) * (-Θ * g s * V s ^ p) = -Θ * g s := by
      rw [show V s ^ (-p) * (-Θ * g s * V s ^ p) = -Θ * g s * (V s ^ (-p) * V s ^ p) by ring,
        ← Real.rpow_add hs_pos]; simp
    rw [neg_zero, zero_mul]; linarith
  simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using
    le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hZ_cont hZ_deriv hZ_nonpos ⟨hab, le_rfl⟩

/-- **Time-varying fixed-time Lyapunov comparison principle**: if `V` is continuous and nonnegative
on `[t₀, +∞)` and has right-hand derivative `V'(t) ≤ -Θ₁ * g₁(t) * V(t)^p₁ - Θ₂ * g₂(t) * V(t)^p₂`
(`Θ₁, Θ₂ > 0`, `p₁ < 1 < p₂`, `g₁, g₂` continuous and strictly positive on `[t₀, +∞)` satisfying
the divergent weight-integral threshold inequalities) at every `t ≥ t₀` with `V(t) > 0`, then `V`
is antitone on `[t₀, +∞)` and vanishes identically for all
`t ≥ PaperLib.ODE.fixedTimeSettlingBound t₀ Θ₁ Θ₂ p₁ p₂ g₁ g₂`. -/
theorem eq_zero_of_hasDerivWithinAt_fixedTimeLyapunov
    {t₀ Θ₁ Θ₂ p₁ p₂ : ℝ} {g₁ g₂ V V' : ℝ → ℝ}
    (hΘ₁ : 0 < Θ₁) (hΘ₂ : 0 < Θ₂) (hp₁ : p₁ < 1) (hp₂ : 1 < p₂)
    (hg₁ : ContinuousOn g₁ (Ici t₀)) (hg₁_pos : ∀ s ∈ Ici t₀, 0 < g₁ s)
    (hg₂ : ContinuousOn g₂ (Ici t₀)) (hg₂_pos : ∀ s ∈ Ici t₀, 0 < g₂ s)
    (hI₂ : ENNReal.ofReal (1 / (Θ₂ * (p₂ - 1))) < improperWeight t₀ g₂)
    (hI₁ : ENNReal.ofReal (cumulativeWeight t₀ g₁
        (cumulativeWeightInv t₀ g₂ (1 / (Θ₂ * (p₂ - 1)))) + 1 / (Θ₁ * (1 - p₁))) <
      improperWeight t₀ g₁)
    (hV_cont : ContinuousOn V (Ici t₀)) (hV_nonneg : ∀ t ∈ Ici t₀, 0 ≤ V t)
    (hV_deriv : ∀ t ∈ Ici t₀, 0 < V t → HasDerivWithinAt V (V' t) (Ici t) t)
    (hV_dec : ∀ t ∈ Ici t₀, 0 < V t →
      V' t ≤ -Θ₁ * g₁ t * V t ^ p₁ - Θ₂ * g₂ t * V t ^ p₂) :
    AntitoneOn V (Ici t₀) ∧ ∀ t, fixedTimeSettlingBound t₀ Θ₁ Θ₂ p₁ p₂ g₁ g₂ ≤ t → V t = 0 := by
  have hp₂_pos : 0 < p₂ - 1 := sub_pos.mpr hp₂; have hp₁_pos : 0 < 1 - p₁ := sub_pos.mpr hp₁
  have hanti : AntitoneOn V (Ici t₀) :=
    antitoneOn_of_right_deriv_pos_nonpos hV_cont hV_nonneg hV_deriv fun t ht hVt ↦ by
      linarith [hV_dec t ht hVt,
        mul_pos (mul_pos hΘ₁ (hg₁_pos t ht)) (Real.rpow_pos_of_pos hVt p₁),
        mul_pos (mul_pos hΘ₂ (hg₂_pos t ht)) (Real.rpow_pos_of_pos hVt p₂)]
  set t₂ := cumulativeWeightInv t₀ g₂ (1 / (Θ₂ * (p₂ - 1)))
  set Tmax := fixedTimeSettlingBound t₀ Θ₁ Θ₂ p₁ p₂ g₁ g₂
  obtain ⟨_, hT_gt⟩ :=
    lt_fixedTimeSettlingBound hΘ₁ hΘ₂ hp₁ hp₂ hg₁ hg₁_pos hg₂ hg₂_pos hI₂ hI₁
  obtain ⟨ht₂_ge, ht₂_eq⟩ := cumulativeWeightInv_spec hg₂ hg₂_pos (by positivity) hI₂
  have hc₁_nn : 0 ≤ cumulativeWeight t₀ g₁ t₂ + 1 / (Θ₁ * (1 - p₁)) := by
    have h0 := (strictMonoOn_cumulativeWeight hg₁ hg₁_pos).monotoneOn le_rfl ht₂_ge ht₂_ge
    rw [cumulativeWeight_self] at h0; positivity
  obtain ⟨hT_ge, hT_eq⟩ := cumulativeWeightInv_spec hg₁ hg₁_pos hc₁_nn hI₁
  have hVt₂_le : V t₂ ≤ 1 := by
    by_contra hVt₂_gt; push Not at hVt₂_gt
    have hVs_pos : ∀ s ∈ Icc t₀ t₂, 0 < V s := fun s hs ↦
      zero_lt_one.trans (hVt₂_gt.trans_le (hanti hs.1 ht₂_ge hs.2))
    have hcmp := power_weight_le_of_hasDerivWithinAt (Θ := Θ₂) hp₂.ne' hg₂ le_rfl ht₂_ge hV_cont
      hVs_pos (fun s hs ↦ hV_deriv s hs.1 (hVs_pos s (Ico_subset_Icc_self hs))) fun s hs ↦ by
        have hs_pos := hVs_pos s (Ico_subset_Icc_self hs)
        linarith [hV_dec s hs.1 hs_pos,
          mul_pos (mul_pos hΘ₁ (hg₁_pos s hs.1)) (Real.rpow_pos_of_pos hs_pos p₁)]
    have hinv : (1 - p₂)⁻¹ = -(p₂ - 1)⁻¹ := by rw [← inv_neg]; congr 1; ring
    have hterm : Θ₂ * (1 / (Θ₂ * (p₂ - 1))) = (p₂ - 1)⁻¹ := by field_simp [hΘ₂.ne', hp₂_pos.ne']
    have hlt1 : V t₂ ^ (1 - p₂) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hVt₂_gt (by linarith)
    have ht₀_rpow : 0 < V t₀ ^ (1 - p₂) := Real.rpow_pos_of_pos (hVs_pos t₀ ⟨le_rfl, ht₂_ge⟩) _
    rw [hinv, ht₂_eq, hterm, cumulativeWeight_self, mul_zero, add_zero] at hcmp
    nlinarith [inv_pos.mpr hp₂_pos]
  have hVT_eq : V Tmax = 0 := by
    by_contra hVT_ne
    have hVT_pos : 0 < V Tmax := lt_of_le_of_ne (hV_nonneg Tmax hT_ge) (Ne.symm hVT_ne)
    have hVs_pos : ∀ s ∈ Icc t₂ Tmax, 0 < V s := fun s hs ↦
      hVT_pos.trans_le (hanti (ht₂_ge.trans hs.1) hT_ge hs.2)
    have hcmp := power_weight_le_of_hasDerivWithinAt (Θ := Θ₁) hp₁.ne hg₁ ht₂_ge hT_gt.le hV_cont
      hVs_pos (fun s hs ↦ hV_deriv s (ht₂_ge.trans hs.1) (hVs_pos s (Ico_subset_Icc_self hs)))
      fun s hs ↦ by
        have hs_pos := hVs_pos s (Ico_subset_Icc_self hs)
        linarith [hV_dec s (ht₂_ge.trans hs.1) hs_pos,
          mul_pos (mul_pos hΘ₂ (hg₂_pos s (ht₂_ge.trans hs.1))) (Real.rpow_pos_of_pos hs_pos p₂)]
    have hVt₂_pow : V t₂ ^ (1 - p₁) ≤ 1 :=
      Real.rpow_le_one (hV_nonneg t₂ ht₂_ge) hVt₂_le hp₁_pos.le
    have hVT_pow : 0 < (1 - p₁)⁻¹ * V Tmax ^ (1 - p₁) :=
      mul_pos (inv_pos.mpr hp₁_pos) (Real.rpow_pos_of_pos hVT_pos (1 - p₁))
    have hterm : Θ₁ * (1 / (Θ₁ * (1 - p₁))) = (1 - p₁)⁻¹ := by field_simp [hΘ₁.ne', hp₁_pos.ne']
    rw [show cumulativeWeight t₀ g₁ Tmax =
      cumulativeWeight t₀ g₁ t₂ + 1 / (Θ₁ * (1 - p₁)) from hT_eq, mul_add, hterm] at hcmp
    nlinarith [inv_pos.mpr hp₁_pos]
  exact ⟨hanti, fun t ht ↦ le_antisymm ((hanti hT_ge (hT_ge.trans ht) ht).trans_eq hVT_eq)
    (hV_nonneg t (hT_ge.trans ht))⟩

/-- Existential settling-time form of `eq_zero_of_hasDerivWithinAt_fixedTimeLyapunov`. -/
theorem exists_settlingTime_of_hasDerivWithinAt_fixedTimeLyapunov
    {t₀ Θ₁ Θ₂ p₁ p₂ : ℝ} {g₁ g₂ V V' : ℝ → ℝ}
    (hΘ₁ : 0 < Θ₁) (hΘ₂ : 0 < Θ₂) (hp₁ : p₁ < 1) (hp₂ : 1 < p₂)
    (hg₁ : ContinuousOn g₁ (Ici t₀)) (hg₁_pos : ∀ s ∈ Ici t₀, 0 < g₁ s)
    (hg₂ : ContinuousOn g₂ (Ici t₀)) (hg₂_pos : ∀ s ∈ Ici t₀, 0 < g₂ s)
    (hI₂ : ENNReal.ofReal (1 / (Θ₂ * (p₂ - 1))) < improperWeight t₀ g₂)
    (hI₁ : ENNReal.ofReal (cumulativeWeight t₀ g₁
        (cumulativeWeightInv t₀ g₂ (1 / (Θ₂ * (p₂ - 1)))) + 1 / (Θ₁ * (1 - p₁))) <
      improperWeight t₀ g₁)
    (hV_cont : ContinuousOn V (Ici t₀)) (hV_nonneg : ∀ t ∈ Ici t₀, 0 ≤ V t)
    (hV_deriv : ∀ t ∈ Ici t₀, 0 < V t → HasDerivWithinAt V (V' t) (Ici t) t)
    (hV_dec : ∀ t ∈ Ici t₀, 0 < V t →
      V' t ≤ -Θ₁ * g₁ t * V t ^ p₁ - Θ₂ * g₂ t * V t ^ p₂) :
    ∃ T > t₀, T ≤ fixedTimeSettlingBound t₀ Θ₁ Θ₂ p₁ p₂ g₁ g₂ ∧ ∀ t ≥ T, V t = 0 :=
  let ⟨ht₂, hT⟩ := lt_fixedTimeSettlingBound hΘ₁ hΘ₂ hp₁ hp₂ hg₁ hg₁_pos hg₂ hg₂_pos hI₂ hI₁
  let ⟨_, hzero⟩ := eq_zero_of_hasDerivWithinAt_fixedTimeLyapunov
    hΘ₁ hΘ₂ hp₁ hp₂ hg₁ hg₁_pos hg₂ hg₂_pos hI₂ hI₁ hV_cont hV_nonneg hV_deriv hV_dec
  ⟨fixedTimeSettlingBound t₀ Θ₁ Θ₂ p₁ p₂ g₁ g₂, ht₂.trans hT, le_rfl, hzero⟩

/-- **Hilbert-space fixed-time convergence principle**: `t ↦ ‖w t - wStar‖` is antitone on
`[t₀, +∞)` and `w t = wStar` for all `t ≥ fixedTimeSettlingBound t₀ Θ₁ Θ₂ p₁ p₂ g₁ g₂`. -/
theorem hilbert_fixedTime_convergence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t₀ Θ₁ Θ₂ p₁ p₂ : ℝ} {g₁ g₂ : ℝ → ℝ} {w w' : ℝ → H} {wStar : H}
    (hΘ₁ : 0 < Θ₁) (hΘ₂ : 0 < Θ₂) (hp₁ : p₁ < 1) (hp₂ : 1 < p₂)
    (hg₁ : ContinuousOn g₁ (Ici t₀)) (hg₁_pos : ∀ s ∈ Ici t₀, 0 < g₁ s)
    (hg₂ : ContinuousOn g₂ (Ici t₀)) (hg₂_pos : ∀ s ∈ Ici t₀, 0 < g₂ s)
    (hI₂ : ENNReal.ofReal (1 / (Θ₂ * (p₂ - 1))) < improperWeight t₀ g₂)
    (hI₁ : ENNReal.ofReal (cumulativeWeight t₀ g₁
        (cumulativeWeightInv t₀ g₂ (1 / (Θ₂ * (p₂ - 1)))) + 1 / (Θ₁ * (1 - p₁))) <
      improperWeight t₀ g₁)
    (hw_cont : ContinuousOn w (Ici t₀))
    (hw_deriv : ∀ t ∈ Ici t₀, w t ≠ wStar → HasDerivWithinAt w (w' t) (Ici t) t)
    (hw_dec : ∀ t ∈ Ici t₀, w t ≠ wStar →
      ⟪w t - wStar, w' t⟫ ≤
        -Θ₁ * g₁ t * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₁ -
          Θ₂ * g₂ t * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₂) :
    AntitoneOn (fun t ↦ ‖w t - wStar‖) (Ici t₀) ∧
      ∀ t, fixedTimeSettlingBound t₀ Θ₁ Θ₂ p₁ p₂ g₁ g₂ ≤ t → w t = wStar := by
  let V : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2
  have hV_cont : ContinuousOn V (Ici t₀) :=
    continuousOn_const.mul ((hw_cont.sub continuousOn_const).norm.pow 2)
  have hne : ∀ {t : ℝ}, 0 < V t → w t ≠ wStar := fun {t} hVt heq ↦ by simp [V, heq] at hVt
  obtain ⟨hanti_V, hzero_V⟩ := eq_zero_of_hasDerivWithinAt_fixedTimeLyapunov
    hΘ₁ hΘ₂ hp₁ hp₂ hg₁ hg₁_pos hg₂ hg₂_pos hI₂ hI₁ hV_cont (fun _ _ ↦ by positivity)
    (fun t ht hVt ↦ ((hasDerivWithinAt_norm_sq
      ((hw_deriv t ht (hne hVt)).sub_const wStar)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring))
    (fun t ht hVt ↦ hw_dec t ht (hne hVt))
  exact ⟨fun a ha b hb hab ↦ le_of_sq_le_sq
    (by have : (1 / 2 : ℝ) * ‖w b - wStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w a - wStar‖ ^ 2 :=
          hanti_V ha hb hab
        linarith) (norm_nonneg _),
    fun t ht ↦ sub_eq_zero.mp (norm_eq_zero.mp (by
      have : (1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2 = 0 := hzero_V t ht
      nlinarith [sq_nonneg ‖w t - wStar‖]))⟩

end FixedTimeComparison

/-! ## 7. Sharpness Counterexamples and Non-Vacuity -/

section Sharpness

/-- Linear damping $\dot{x} = -x$ on `ℝ` fails global fixed-time stability. -/
theorem not_isGloballyFixedTimeStable_neg_id :
    ¬ IsGloballyFixedTimeStable (fun x : ℝ ↦ -x) := by
  rintro ⟨_, Tmax, _, hsettle⟩
  exact (Real.exp_pos (-Tmax)).ne' (hsettle (fun t ↦ Real.exp (-t))
    ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦
      ((((hasDerivAt_id t).neg).exp).congr_deriv (by simp)).hasDerivWithinAt⟩ Tmax le_rfl)

/-- Sublinear-only damping $\dot{x} = -\beta \lfloor x \rceil^{1-\delta}$ (`0 < β`, `0 < δ < 1`)
admits no initial-state-independent settling horizon `Tmax`. -/
theorem not_exists_uniform_settling_sublinear_only {β δ : ℝ}
    (hβ : 0 < β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ¬ ∃ Tmax : ℝ, ∀ x : ℝ → ℝ,
      IsGlobalForwardODESol (fun u : ℝ ↦ -β * signedRpow (1 - δ) u) Set.univ (x 0) x →
        ∀ t ≥ Tmax, x t = 0 := by
  rintro ⟨Tmax, hsettle⟩
  let tstar : ℝ := max Tmax 0 + 1; let ω : ℝ := δ * β; let R : ℝ := ω * (tstar + 1)
  have hω_pos : 0 < ω := mul_pos hδ₀ hβ; have hp_gt : 1 < 1 / δ := one_lt_one_div hδ₀ hδ₁
  let x : ℝ → ℝ := fun t ↦ (max 0 (R - ω * t)) ^ (1 / δ)
  have hx_sol : IsGlobalForwardODESol (fun u : ℝ ↦ -β * signedRpow (1 - δ) u) Set.univ (x 0) x :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
      have hd := HasDerivAt.comp (h₂ := fun z : ℝ ↦ (max 0 z) ^ (1 / δ)) (h := fun s ↦ R - ω * s) t
        (hasDerivAt_max_zero_rpow hp_gt (R - ω * t))
        (by simpa using ((hasDerivAt_id t).const_mul ω).const_sub R)
      refine (hd.congr_deriv ?_).hasDerivWithinAt; dsimp only
      rcases le_or_gt (R - ω * t) 0 with hle | hpos
      · rw [show x t = 0 by dsimp only [x]; rw [max_eq_left hle,
          Real.zero_rpow (zero_lt_one.trans hp_gt).ne'], signedRpow_zero_right, mul_zero,
          max_eq_left hle, Real.zero_rpow (sub_pos.mpr hp_gt).ne']; ring
      · have hxt_eq : x t = (R - ω * t) ^ (1 / δ) := by dsimp only [x]; rw [max_eq_right hpos.le]
        rw [max_eq_right hpos.le, signedRpow_of_pos (hxt_eq ▸ Real.rpow_pos_of_pos hpos _), hxt_eq,
          ← Real.rpow_mul hpos.le, show (1 / δ) * (1 - δ) = 1 / δ - 1 by field_simp [hδ₀.ne']]
        dsimp only [ω]; field_simp [hδ₀.ne']⟩
  have hpos : 0 < x tstar := by
    dsimp only [x, R]; rw [show ω * (tstar + 1) - ω * tstar = ω by ring, max_eq_right hω_pos.le]
    exact Real.rpow_pos_of_pos hω_pos (1 / δ)
  exact hpos.ne' (hsettle x hx_sol tstar ((le_max_left Tmax 0).trans (by linarith)))

/-- Sharpness of `p₂ > 1`: when `p₂ = 1`, `V(0) = 2 * exp T` prevents settling before `T`. -/
theorem not_fixedTime_of_p2_eq_one {T : ℝ} :
    ∃ V : ℝ → ℝ, V 0 = 2 * Real.exp T ∧ ContinuousOn V (Ici 0) ∧ (∀ t ∈ Ici 0, 0 ≤ V t) ∧
      (∀ t ∈ Ici 0, HasDerivWithinAt V (-V t) (Ici t) t) ∧ V T = 2 :=
  ⟨fun t ↦ 2 * Real.exp (T - t), by simp, Continuous.continuousOn (by fun_prop),
    fun _ _ ↦ by positivity, fun t _ ↦
      (((by simpa using (hasDerivAt_id t).const_sub T :
        HasDerivAt (fun s : ℝ ↦ T - s) (-1) t).exp.const_mul 2).congr_deriv
        (by ring)).hasDerivWithinAt, by simp⟩

/-- Sharpness of the divergent improper-weight condition: for `g₁(t) = exp (-t)`,
`improperWeight 0 g₁ < ENNReal.ofReal 2`, and `V(t) = (exp (-t) + 1 / 2)^2 > 1 / 4` satisfies
`V'(t) ≤ -g₁(t) * V(t)^(1/2)` everywhere on `[0, +∞)` without ever reaching `0`. -/
theorem not_fixedTime_of_integrable_weight :
    let g₁ : ℝ → ℝ := fun t ↦ Real.exp (-t)
    improperWeight 0 g₁ < ENNReal.ofReal (1 / (1 * (1 - 1 / 2 : ℝ))) ∧
      ∃ V V' : ℝ → ℝ, ContinuousOn V (Ici 0) ∧ (∀ t ∈ Ici 0, (1 / 4 : ℝ) < V t) ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt V (V' t) (Ici t) t) ∧
        (∀ t ∈ Ici 0, V' t ≤ -1 * g₁ t * V t ^ (1 / 2 : ℝ)) ∧
        ∀ t ≥ (0 : ℝ), V t ≠ 0 := by
  dsimp only
  have himp_le : improperWeight 0 (fun t ↦ Real.exp (-t)) ≤ ENNReal.ofReal 1 := by
    by_contra hlt; push Not at hlt
    obtain ⟨t, _, hgt⟩ := (ofReal_lt_improperWeight_iff (Continuous.continuousOn (by fun_prop))
      (fun _ _ ↦ (Real.exp_pos _).le) zero_le_one).mp hlt
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := fun s : ℝ ↦ -Real.exp (-s)) (f' := fun s : ℝ ↦ Real.exp (-s))
      (fun s _ ↦ (((hasDerivAt_neg s).exp).neg).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    rw [cumulativeWeight, hint, neg_zero, Real.exp_zero] at hgt; linarith [Real.exp_pos (-t)]
  refine ⟨himp_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)),
    fun t ↦ (Real.exp (-t) + 1 / 2) ^ 2, fun t ↦ -2 * Real.exp (-t) * (Real.exp (-t) + 1 / 2),
    Continuous.continuousOn (by fun_prop), fun t _ ↦ by nlinarith [Real.exp_pos (-t)],
    fun t _ ↦ (((by simpa using ((hasDerivAt_id t).neg.exp).add_const (1 / 2 : ℝ) :
      HasDerivAt (fun s : ℝ ↦ Real.exp (-s) + 1 / 2) (-Real.exp (-t)) t).fun_pow 2).congr_deriv
      (by ring)).hasDerivWithinAt,
    fun t _ ↦ ?_, fun t _ h0 ↦ by nlinarith [Real.exp_pos (-t)]⟩
  have hu_pos : 0 < Real.exp (-t) + 1 / 2 := by positivity
  rw [show ((Real.exp (-t) + 1 / 2) ^ 2) ^ (1 / 2 : ℝ) = Real.exp (-t) + 1 / 2 by
    rw [← Real.rpow_natCast (Real.exp (-t) + 1 / 2) 2, ← Real.rpow_mul hu_pos.le]; norm_num]
  linarith [mul_pos (Real.exp_pos (-t)) hu_pos]

/-- Non-vacuity example: `V(t) = (max (1 - t) 0)^2` satisfies the constant-gain fixed-time
Lyapunov inequality with bound `4` and vanishes for all `t ≥ 4`. -/
example :
    ∃ V V' : ℝ → ℝ, V 0 = 1 ∧ ContinuousOn V (Ici 0) ∧ (∀ t ∈ Ici 0, 0 ≤ V t) ∧
      (∀ t ∈ Ici 0, 0 < V t → HasDerivWithinAt V (V' t) (Ici t) t) ∧
      (∀ t ∈ Ici 0, 0 < V t →
        V' t ≤ -(1 : ℝ) * (1 : ℝ) * V t ^ (1 / 2 : ℝ) - (1 : ℝ) * (1 : ℝ) * V t ^ (3 / 2 : ℝ)) ∧
      fixedTimeSettlingBound 0 1 1 (1 / 2) (3 / 2) (fun _ ↦ 1) (fun _ ↦ 1) = 4 ∧
      ∀ t ≥ (4 : ℝ), V t = 0 := by
  have hlt_of_pos : ∀ {t : ℝ}, 0 < (max (1 - t) 0) ^ 2 → t < 1 := fun {t} hVt ↦ by
    by_contra hge; push Not at hge
    simp only [max_eq_right (by linarith : 1 - t ≤ 0), sq, mul_zero, lt_self_iff_false] at hVt
  refine ⟨fun t ↦ (max (1 - t) 0) ^ 2, fun t ↦ -2 * (1 - t), by norm_num,
    Continuous.continuousOn (by fun_prop), fun _ _ ↦ by positivity, fun t _ hVt ↦ ?_,
    fun t ht hVt ↦ ?_, by
      rw [fixedTimeSettlingBound_const one_pos one_pos (by norm_num) (by norm_num) one_pos one_pos]
      norm_num,
    fun t ht ↦ by simp [max_eq_right (by linarith : 1 - t ≤ 0)]⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - t)) t :=
      (((by simpa using (hasDerivAt_id t).const_sub (1 : ℝ) :
        HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t).fun_pow 2).congr_deriv (by ring))
    refine (hd.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [Iio_mem_nhds (hlt_of_pos hVt)] with s hs
    rw [max_eq_left (by linarith [mem_Iio.mp hs])]
  · have hu_pos : 0 < 1 - t := sub_pos.mpr (hlt_of_pos hVt)
    have hrpow (p : ℝ) : ((1 - t) ^ 2) ^ p = (1 - t) ^ (2 * p) := by
      rw [← Real.rpow_natCast (1 - t) 2, ← Real.rpow_mul hu_pos.le]; norm_num
    dsimp only; rw [max_eq_left hu_pos.le, hrpow, hrpow]; norm_num
    have : 0 ≤ t := ht; nlinarith [sq_nonneg (1 - t)]

end Sharpness

end PaperLib.ODE
