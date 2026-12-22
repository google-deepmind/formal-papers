module

public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicABP

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Parabolic Gaussian Barrier, Rescaling, and Basic Measure Estimate

This module constructs the smooth quintic time ramp, the Gaussian parabolic subsolution
`h(x, t) = (t + τ₀)^(-p) exp(-q ‖x‖² / (t + τ₀))`, parabolic rescaling calculus lemmas, and the
unit-cylinder Krylov–Safonov basic measure estimate (`TauCeti.PDE.parabolic_unit_measure_estimate`)
derived from `TauCeti.PDE.parabolic_abp_measure`.

## Main declarations

* `TauCeti.PDE.parabolicTimeScale`, `TauCeti.PDE.parabolicBarrierHeight`,
  `TauCeti.PDE.parabolicMaxDrift`: explicit constants depending only on `n, lam₀, Lam₀`.
* `TauCeti.PDE.parabolicRescale`: parabolic affine rescaling `(y, s) ↦ (x₀ + r • y, a + r² * s)`,
  together with `C²` regularity, time-derivative, gradient, and Hessian chain rules
  (`TauCeti.PDE.contDiffAt_comp_parabolicRescale`, `TauCeti.PDE.deriv_comp_parabolicRescale`,
  `TauCeti.PDE.gradient_comp_parabolicRescale`,
  `TauCeti.PDE.hessianMatrix_comp_parabolicRescale`) and the Lebesgue change-of-variables lemma
  (`TauCeti.PDE.lintegral_image_parabolicRescale`).
* `TauCeti.PDE.parabolic_unit_measure_estimate`: basic measure estimate on the unit spatial ball
  with small drift and constant lower bound on `∂_t u - tr(A D² u) - ⟪b, ∇ u⟫`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ}

/-! ### Explicit scale constants depending only on `(n, lam₀, Lam₀)` -/

/-- The normalized barrier time horizon `T_bar = 1 / (8 n Lam₀ + 4)`. -/
def parabolicBarrierHeight (n : ℕ) (Lam₀ : ℝ) : ℝ :=
  1 / (8 * (n : ℝ) * Lam₀ + 4)

/-- Explicit formula for `parabolicBarrierHeight n Lam₀`. -/
theorem parabolicBarrierHeight_eq (n : ℕ) (Lam₀ : ℝ) :
    parabolicBarrierHeight n Lam₀ = 1 / (8 * (n : ℝ) * Lam₀ + 4) := by rfl

/-- `parabolicBarrierHeight n Lam₀` is positive whenever `0 < Lam₀`. -/
theorem parabolicBarrierHeight_pos {Lam₀ : ℝ} (hLam : 0 < Lam₀) :
    0 < parabolicBarrierHeight n Lam₀ := by
  rw [parabolicBarrierHeight_eq]
  positivity

/-- The base time scale `h_0 = 8 n T_bar` of unit-level parabolic dyadic boxes. -/
def parabolicTimeScale (n : ℕ) (Lam₀ : ℝ) : ℝ :=
  8 * (n : ℝ) * parabolicBarrierHeight n Lam₀

/-- Explicit formula for `parabolicTimeScale n Lam₀` in terms of `parabolicBarrierHeight`. -/
theorem parabolicTimeScale_eq (n : ℕ) (Lam₀ : ℝ) :
    parabolicTimeScale n Lam₀ = 8 * (n : ℝ) * parabolicBarrierHeight n Lam₀ := by rfl

/-- `parabolicTimeScale n Lam₀` is positive whenever `0 < n` and `0 < Lam₀`. -/
theorem parabolicTimeScale_pos (hn : 0 < n) {Lam₀ : ℝ} (hLam : 0 < Lam₀) :
    0 < parabolicTimeScale n Lam₀ := by
  rw [parabolicTimeScale_eq]
  have h1 := parabolicBarrierHeight_pos (n := n) hLam
  positivity

/-- The unit-ball drift threshold `B_max = min (1 / 2) (lam₀ / 2)`. -/
def parabolicMaxDrift (lam₀ : ℝ) : ℝ :=
  min (1 / 2) (lam₀ / 2)

/-- Explicit formula for `parabolicMaxDrift lam₀`. -/
theorem parabolicMaxDrift_eq (lam₀ : ℝ) :
    parabolicMaxDrift lam₀ = min (1 / 2) (lam₀ / 2) := by rfl

/-- `parabolicMaxDrift lam₀` is positive whenever `0 < lam₀`. -/
theorem parabolicMaxDrift_pos {lam₀ : ℝ} (hlam : 0 < lam₀) :
    0 < parabolicMaxDrift lam₀ := by
  rw [parabolicMaxDrift_eq]
  exact lt_min (by norm_num) (by linarith)

/-! ### `C²` quintic ramp on `[0, 1]` -/

private def quinticRamp (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 else 1

private def quinticRampDeriv (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4 else 0

private def quinticRampDeriv2 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 60 * u - 180 * u ^ 2 + 120 * u ^ 3 else 0

private lemma continuous_quinticRampDeriv2 : Continuous quinticRampDeriv2 := by
  have h1 : Continuous (fun u : ℝ ↦ if u ≤ 1 then 60 * u - 180 * u ^ 2 + 120 * u ^ 3 else 0) :=
    Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
      (fun u hu ↦ by subst hu; ring)
  exact Continuous.if_le continuous_const h1 continuous_id continuous_const
    (fun u hu ↦ by subst hu; norm_num)

private lemma hasDerivAt_quinticRamp (u : ℝ) :
    HasDerivAt quinticRamp (quinticRampDeriv u) u := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5)
      (30 * x ^ 2 - 60 * x ^ 3 + 30 * x ^ 4) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 5) (5 * x ^ 4) x := by simpa using hasDerivAt_pow 5 x
    convert ((h1.const_mul 10).sub (h2.const_mul 15)).add (h3.const_mul 6) using 1
    ring
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · have hev : quinticRamp =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu0) fun x hx ↦ by
        simp [quinticRamp, le_of_lt hx]
    simpa [quinticRampDeriv, le_of_lt hu0] using
      (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt quinticRamp 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
        (fun x hx ↦ ?_) (by simp [quinticRamp])
      simp [quinticRamp, mem_Iic.1 hx]
    have hright : HasDerivWithinAt quinticRamp 0 (Ici 0) 0 := by
      have hp : HasDerivWithinAt (fun t : ℝ ↦ 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) 0 (Ici 0) 0 := by
        simpa using (hpoly 0).hasDerivWithinAt (s := Ici 0)
      refine hp.congr_of_eventuallyEq_of_mem ?_ le_rfl
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin] with x hx1 hx0
      by_cases h0 : x = 0
      · subst h0; simp [quinticRamp]
      · have hgt : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
        simp [quinticRamp, not_le.2 hgt, le_of_lt hx1]
    have hu := (hleft.union hright).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
    simpa [quinticRampDeriv] using hu
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hev : quinticRamp =ᶠ[𝓝 u] fun t ↦ 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 :=
        Filter.eventually_of_mem (Ioo_mem_nhds hu0 hu1) fun x hx ↦ by
          simp [quinticRamp, not_le.2 hx.1, le_of_lt hx.2]
      simpa [quinticRampDeriv, not_le.2 hu0, le_of_lt hu1] using
        (hpoly u).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt quinticRamp 0 (Iic 1) 1 := by
        have hp : HasDerivWithinAt (fun t : ℝ ↦ 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5)
            0 (Iic 1) 1 := by
          convert (hpoly 1).hasDerivWithinAt (s := Iic 1) using 1; norm_num
        refine hp.congr_of_eventuallyEq_of_mem ?_ le_rfl
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with x hx0 hx1
        simp [quinticRamp, not_le.2 hx0, mem_Iic.1 hx1]
      have hright : HasDerivWithinAt quinticRamp 0 (Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr (fun x hx ↦ ?_)
          (by simp [quinticRamp]; norm_num)
        by_cases h1 : x = 1
        · subst h1; simp [quinticRamp]; norm_num
        · have hgt : 1 < x := lt_of_le_of_ne (mem_Ici.1 hx) (Ne.symm h1)
          simp [quinticRamp, not_le.2 (zero_lt_one.trans hgt), not_le.2 hgt]
      have hu := (hleft.union hright).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
      convert hu using 1
      simp [quinticRampDeriv]; norm_num
    · have hev : quinticRamp =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu1) fun x hx ↦ by
          simp [quinticRamp, not_le.2 (zero_lt_one.trans hx), not_le.2 hx]
      simpa [quinticRampDeriv, not_le.2 hu0, not_le.2 hu1] using
        (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_quinticRampDeriv (u : ℝ) :
    HasDerivAt quinticRampDeriv (quinticRampDeriv2 u) u := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4)
      (60 * x - 180 * x ^ 2 + 120 * x ^ 3) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
    convert ((h1.const_mul 30).sub (h2.const_mul 60)).add (h3.const_mul 30) using 1
    ring
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · have hev : quinticRampDeriv =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu0) fun x hx ↦ by
        simp [quinticRampDeriv, le_of_lt hx]
    simpa [quinticRampDeriv2, le_of_lt hu0] using
      (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt quinticRampDeriv 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr (fun x hx ↦ ?_)
        (by simp [quinticRampDeriv])
      simp [quinticRampDeriv, mem_Iic.1 hx]
    have hright : HasDerivWithinAt quinticRampDeriv 0 (Ici 0) 0 := by
      have hp : HasDerivWithinAt (fun t : ℝ ↦ 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4)
          0 (Ici 0) 0 := by
        simpa using (hpoly 0).hasDerivWithinAt (s := Ici 0)
      refine hp.congr_of_eventuallyEq_of_mem ?_ le_rfl
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin]
        with x hx1 hx0
      by_cases h0 : x = 0
      · subst h0; simp [quinticRampDeriv]
      · simp [quinticRampDeriv, not_le.2 (lt_of_le_of_ne hx0 (Ne.symm h0)), le_of_lt hx1]
    have hu := (hleft.union hright).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
    simpa [quinticRampDeriv2] using hu
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hev : quinticRampDeriv =ᶠ[𝓝 u] fun t ↦ 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4 :=
        Filter.eventually_of_mem (Ioo_mem_nhds hu0 hu1) fun x hx ↦ by
          simp [quinticRampDeriv, not_le.2 hx.1, le_of_lt hx.2]
      simpa [quinticRampDeriv2, not_le.2 hu0, le_of_lt hu1] using
        (hpoly u).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt quinticRampDeriv 0 (Iic 1) 1 := by
        have hp : HasDerivWithinAt (fun t : ℝ ↦ 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4)
            0 (Iic 1) 1 := by
          convert (hpoly 1).hasDerivWithinAt (s := Iic 1) using 1; norm_num
        refine hp.congr_of_eventuallyEq_of_mem ?_ le_rfl
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with x hx0 hx1
        simp [quinticRampDeriv, not_le.2 hx0, mem_Iic.1 hx1]
      have hright : HasDerivWithinAt quinticRampDeriv 0 (Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (0 : ℝ)).congr (fun x hx ↦ ?_)
          (by simp [quinticRampDeriv]; norm_num)
        by_cases h1 : x = 1
        · subst h1; simp [quinticRampDeriv]; norm_num
        · have hgt : 1 < x := lt_of_le_of_ne (mem_Ici.1 hx) (Ne.symm h1)
          simp [quinticRampDeriv, not_le.2 (zero_lt_one.trans hgt), not_le.2 hgt]
      have hu := (hleft.union hright).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
      convert hu using 1
      simp [quinticRampDeriv2]; norm_num
    · have hev : quinticRampDeriv =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu1) fun x hx ↦ by
          simp [quinticRampDeriv, not_le.2 (zero_lt_one.trans hx), not_le.2 hx]
      simpa [quinticRampDeriv2, not_le.2 hu0, not_le.2 hu1] using
        (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

private lemma contDiff_quinticRamp : ContDiff ℝ 2 quinticRamp := by
  have h1 : ContDiff ℝ 1 quinticRampDeriv := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun u ↦ (hasDerivAt_quinticRampDeriv u).differentiableAt, ?_⟩
    have heq : deriv quinticRampDeriv = quinticRampDeriv2 :=
      funext fun u ↦ (hasDerivAt_quinticRampDeriv u).deriv
    rw [heq]
    exact continuous_quinticRampDeriv2
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_quinticRamp u).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
  have heq : deriv quinticRamp = quinticRampDeriv :=
    funext fun u ↦ (hasDerivAt_quinticRamp u).deriv
  rw [heq]
  exact h1

private lemma quinticRampDeriv_bounds (u : ℝ) :
    0 ≤ quinticRampDeriv u ∧ quinticRampDeriv u ≤ 15 / 8 := by
  unfold quinticRampDeriv
  split_ifs with h0 h1
  · constructor <;> norm_num
  · have hfac : 30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4 = 30 * (u * (1 - u)) ^ 2 := by ring
    rw [hfac]
    have hprod_nn : 0 ≤ u * (1 - u) := mul_nonneg (by linarith) (by linarith)
    have hprod_le : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
    exact ⟨by positivity, by nlinarith⟩
  · constructor <;> norm_num

private lemma quinticRamp_bounds (u : ℝ) : 0 ≤ quinticRamp u ∧ quinticRamp u ≤ 1 := by
  have hmono : Monotone quinticRamp :=
    monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_quinticRamp x).differentiableAt)
      (fun x ↦ by rw [(hasDerivAt_quinticRamp x).deriv]; exact (quinticRampDeriv_bounds x).1)
  unfold quinticRamp
  split_ifs with h0 h1
  · constructor <;> norm_num
  · have hge : quinticRamp 0 ≤ quinticRamp u := hmono (le_of_not_ge h0)
    have hle : quinticRamp u ≤ quinticRamp 1 := hmono h1
    simp only [quinticRamp, le_refl, ↓reduceIte, not_le.2 (lt_of_not_ge h0), h1] at hge hle
    norm_num at hle
    exact ⟨hge, hle⟩
  · constructor <;> norm_num

private lemma quinticRamp_zero : quinticRamp 0 = 0 := by simp [quinticRamp]

private lemma quinticRamp_eq_one_of_one_le {u : ℝ} (hu : 1 ≤ u) : quinticRamp u = 1 := by
  unfold quinticRamp
  split_ifs with h0 h1
  · linarith
  · have h : u = 1 := le_antisymm h1 hu; subst h; norm_num
  · rfl

private lemma quinticRampDeriv_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    quinticRampDeriv u = 0 := by
  unfold quinticRampDeriv
  split_ifs with h0 h1
  · linarith
  · have h : u = 1 := le_antisymm h1 hu; subst h; norm_num
  · rfl

/-! ### Gaussian parabolic subsolution and its calculus -/

private def gaussBarrier (p q τ₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (t + τ₀) ^ (-p) * Real.exp (-q * ‖x‖ ^ 2 / (t + τ₀))

private lemma gaussBarrier_pos {p q τ₀ : ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hs : 0 < t + τ₀) : 0 < gaussBarrier p q τ₀ x t := by
  unfold gaussBarrier
  exact mul_pos (Real.rpow_pos_of_pos hs (-p)) (Real.exp_pos _)

private lemma contDiffAt_gaussBarrier {p q τ₀ : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hs : 0 < z.2 + τ₀) : ContDiffAt ℝ 2 (uncurry (gaussBarrier p q τ₀)) z := by
  have h1 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ (w.2 + τ₀) ^ (-p)) z :=
    ((contDiffAt_snd.add contDiffAt_const).rpow_const_of_ne (by linarith : z.2 + τ₀ ≠ 0))
  have hnorm : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖w.1‖ ^ 2) z := by
    have hinner : (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖w.1‖ ^ 2) =
        fun w ↦ ⟪w.1, w.1⟫ := funext fun w ↦ (real_inner_self_eq_norm_sq w.1).symm
    rw [hinner]
    exact contDiffAt_fst.inner ℝ contDiffAt_fst
  have h2 : ContDiffAt ℝ 2
      (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ Real.exp (-q * ‖w.1‖ ^ 2 / (w.2 + τ₀))) z :=
    ((contDiffAt_const.mul hnorm).div (contDiffAt_snd.add contDiffAt_const) (by linarith)).exp
  exact h1.mul h2

private lemma hasDerivAt_gaussBarrier_time {p q τ₀ : ℝ} (x : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (hs : 0 < t + τ₀) :
    HasDerivAt (fun s ↦ gaussBarrier p q τ₀ x s)
      (gaussBarrier p q τ₀ x t * (-p / (t + τ₀) + q * ‖x‖ ^ 2 / (t + τ₀) ^ 2)) t := by
  have hsne : t + τ₀ ≠ 0 := hs.ne'
  have hd1 : HasDerivAt (fun s : ℝ ↦ (s + τ₀) ^ (-p))
      ((-p) * (t + τ₀) ^ (-p - 1)) t := by
    have h := (hasDerivAt_id t).add_const τ₀
    simpa using h.rpow_const (p := -p) (Or.inl hsne)
  have hd_arg : HasDerivAt (fun s : ℝ ↦ -q * ‖x‖ ^ 2 / (s + τ₀))
      (q * ‖x‖ ^ 2 / (t + τ₀) ^ 2) t := by
    have hinv : HasDerivAt (fun s : ℝ ↦ (s + τ₀)⁻¹) (-1 / (t + τ₀) ^ 2) t :=
      ((hasDerivAt_id t).add_const τ₀).inv hsne
    have h := hinv.const_mul (-q * ‖x‖ ^ 2)
    convert h using 1
    · ext s; ring
    · ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-q * ‖x‖ ^ 2 / (s + τ₀)))
      (Real.exp (-q * ‖x‖ ^ 2 / (t + τ₀)) * (q * ‖x‖ ^ 2 / (t + τ₀) ^ 2)) t :=
    hd_arg.exp
  have hmul : HasDerivAt (fun s ↦ gaussBarrier p q τ₀ x s)
      ((-p) * (t + τ₀) ^ (-p - 1) * Real.exp (-q * ‖x‖ ^ 2 / (t + τ₀)) +
        (t + τ₀) ^ (-p) * (Real.exp (-q * ‖x‖ ^ 2 / (t + τ₀)) *
          (q * ‖x‖ ^ 2 / (t + τ₀) ^ 2))) t :=
    hd1.mul hd2
  convert hmul using 1
  have hrpow : (t + τ₀) ^ (-p - 1) = (t + τ₀) ^ (-p) / (t + τ₀) := by
    rw [Real.rpow_sub hs, Real.rpow_one]
  rw [hrpow]
  unfold gaussBarrier
  ring

private lemma hasFDerivAt_gaussBarrier_space {p q τ₀ t : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ gaussBarrier p q τ₀ y t)
      ((gaussBarrier p q τ₀ x t * (-2 * q / (t + τ₀))) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x)) x := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x)) x := by
    have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, y⟫)
        ((fderivInnerCLM ℝ (x, x)).comp
          ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))) x :=
      (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫ :=
      funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    convert h using 1
    ext v
    simp [fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm, two_mul]
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ -q * ‖y‖ ^ 2 / (t + τ₀))
      ((-2 * q / (t + τ₀)) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x)) x := by
    have h := (hnorm.const_mul (-q)).mul_const (t + τ₀)⁻¹
    convert h using 1
    · ext y; ring
    · ext v
      simp [InnerProductSpace.toDual_apply_apply]
      ring
  have hexp : HasFDerivAt (fun y ↦ gaussBarrier p q τ₀ y t)
      ((t + τ₀) ^ (-p) • (Real.exp (-q * ‖x‖ ^ 2 / (t + τ₀)) •
        ((-2 * q / (t + τ₀)) •
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x)))) x :=
    harg.exp.const_mul ((t + τ₀) ^ (-p))
  convert hexp using 1
  ext v
  unfold gaussBarrier
  simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  ring

private lemma gradient_gaussBarrier {p q τ₀ t : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ gaussBarrier p q τ₀ y t) x =
      (gaussBarrier p q τ₀ x t * (-2 * q / (t + τ₀))) • x := by
  have h := (hasFDerivAt_gaussBarrier_space (p := p) (q := q) (τ₀ := τ₀) (t := t) x).hasGradientAt
  rw [h.gradient]
  simp

private lemma hessianMatrix_gaussBarrier {p q τ₀ : ℝ} {t : ℝ} (hs : 0 < t + τ₀)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix (fun y ↦ gaussBarrier p q τ₀ y t) x i j =
      gaussBarrier p q τ₀ x t *
        ((-2 * q / (t + τ₀)) * (if i = j then (1 : ℝ) else 0) +
          (4 * q ^ 2 / (t + τ₀) ^ 2) * (x i * x j)) := by
  rw [hessianMatrix_apply]
  have hfderiv : fderiv ℝ (fun y ↦ gaussBarrier p q τ₀ y t) =
      fun y ↦ (gaussBarrier p q τ₀ y t * (-2 * q / (t + τ₀))) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) y) :=
    funext fun y ↦ (hasFDerivAt_gaussBarrier_space y).fderiv
  rw [hfderiv]
  set c : ℝ := -2 * q / (t + τ₀)
  have h1 : HasFDerivAt (fun y ↦ gaussBarrier p q τ₀ y t * c)
      (c • ((gaussBarrier p q τ₀ x t * c) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x)) x :=
    (hasFDerivAt_gaussBarrier_space x).mul_const c
  have h2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.hasFDerivAt
  have hprod : HasFDerivAt
      (fun y ↦ (gaussBarrier p q τ₀ y t * c) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) y)
      ((gaussBarrier p q τ₀ x t * c) •
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap +
        ContinuousLinearMap.smulRight
          (c • ((gaussBarrier p q τ₀ x t * c) •
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x)) x :=
    h1.smul h2
  have h2_app : ∀ v : EuclideanSpace ℝ (Fin n),
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap v =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v := fun _ ↦ rfl
  rw [hprod.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, h2_app,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  have hinner_x : ∀ k : Fin n, ⟪x, EuclideanSpace.single k (1 : ℝ)⟫ = x k := fun k ↦ by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  have hinner_e : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ =
      if i = j then (1 : ℝ) else 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [hinner_x i, hinner_x j, hinner_e]
  simp only [c]
  field_simp [hs.ne']
  ring

private lemma gaussBarrier_subsolution {lam₀ Lam₀ τ₀ : ℝ}
    (hlam : 0 < lam₀)
    {a : Matrix (Fin n) (Fin n) ℝ} {b x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ha_low : ∀ ξ : EuclideanSpace ℝ (Fin n), lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j * ξ i * ξ j)
    (ha_hi : ∀ ξ : EuclideanSpace ℝ (Fin n), ∑ i, ∑ j, a i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2)
    (hb : ‖b‖ ≤ 1 / 2) (hs_pos : 0 < t + τ₀) (hs_le : t + τ₀ ≤ 1) :
    let q := 1 / (2 * lam₀)
    let p := 2 * q * (n : ℝ) * Lam₀ + q
    deriv (fun s ↦ gaussBarrier p q τ₀ x s) t -
      (∑ i, ∑ j, a i j * hessianMatrix (fun y ↦ gaussBarrier p q τ₀ y t) x i j) -
      ⟪b, gradient (fun y ↦ gaussBarrier p q τ₀ y t) x⟫ ≤ 0 := by
  intro q p
  have hq_pos : 0 < q := by positivity
  have hval_pos : 0 < gaussBarrier p q τ₀ x t := gaussBarrier_pos hs_pos
  have hdt := (hasDerivAt_gaussBarrier_time (p := p) (q := q) (τ₀ := τ₀) x hs_pos).deriv
  have hgrad := gradient_gaussBarrier (p := p) (q := q) (τ₀ := τ₀) (t := t) x
  -- Trace bound `∑ i, a i i ≤ n * Lam₀`.
  have htr : ∑ i : Fin n, a i i ≤ (n : ℝ) * Lam₀ := by
    have hdiag : ∀ i : Fin n, a i i ≤ Lam₀ := fun i ↦ by
      have h := ha_hi (EuclideanSpace.single i 1)
      have hsum : ∑ k, ∑ l, a k l * (EuclideanSpace.single i (1 : ℝ)) k *
          (EuclideanSpace.single i (1 : ℝ)) l = a i i := by
        simp
      have hnorm : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
        simp [EuclideanSpace.single, PiLp.norm_single]
      rw [hsum, hnorm, one_pow, mul_one] at h
      exact h
    calc ∑ i : Fin n, a i i ≤ ∑ _i : Fin n, Lam₀ := Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = (n : ℝ) * Lam₀ := by simp
  -- Expand `∑ i, ∑ j, a i j * hessianMatrix h i j`.
  have hhess : ∑ i, ∑ j, a i j * hessianMatrix (fun y ↦ gaussBarrier p q τ₀ y t) x i j =
      gaussBarrier p q τ₀ x t *
        ((-2 * q / (t + τ₀)) * (∑ i : Fin n, a i i) +
          (4 * q ^ 2 / (t + τ₀) ^ 2) * (∑ i, ∑ j, a i j * x i * x j)) := by
    simp_rw [hessianMatrix_gaussBarrier hs_pos x]
    have h1 : ∀ i j : Fin n,
        a i j * (gaussBarrier p q τ₀ x t *
          ((-2 * q / (t + τ₀)) * (if i = j then (1 : ℝ) else 0) +
            (4 * q ^ 2 / (t + τ₀) ^ 2) * (x i * x j))) =
        gaussBarrier p q τ₀ x t *
          ((-2 * q / (t + τ₀)) * (if i = j then a i j else 0) +
            (4 * q ^ 2 / (t + τ₀) ^ 2) * (a i j * x i * x j)) := fun i j ↦ by
      split_ifs <;> ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then a i j else 0) =
        ∑ i : Fin n, a i i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hdiag]
  -- Bound the drift term `-⟪b, ∇ h⟫`.
  have hdrift : -⟪b, gradient (fun y ↦ gaussBarrier p q τ₀ y t) x⟫ ≤
      gaussBarrier p q τ₀ x t * (q / 2 * ‖x‖ ^ 2 / (t + τ₀) ^ 2 + q / 2) := by
    rw [hgrad, inner_smul_right]
    have hcs : |⟪b, x⟫| ≤ ‖b‖ * ‖x‖ := abs_real_inner_le_norm b x
    have h1 : -(gaussBarrier p q τ₀ x t * (-2 * q / (t + τ₀)) * ⟪b, x⟫) ≤
        gaussBarrier p q τ₀ x t * (2 * q / (t + τ₀) * (‖b‖ * ‖x‖)) := by
      have h2 : ⟪b, x⟫ ≤ ‖b‖ * ‖x‖ := (le_abs_self _).trans hcs
      have hc : 0 ≤ gaussBarrier p q τ₀ x t * (2 * q / (t + τ₀)) := by positivity
      have h3 : gaussBarrier p q τ₀ x t * (2 * q / (t + τ₀)) * ⟪b, x⟫ ≤
          gaussBarrier p q τ₀ x t * (2 * q / (t + τ₀)) * (‖b‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left h2 hc
      linarith [show -(gaussBarrier p q τ₀ x t * (-2 * q / (t + τ₀)) * ⟪b, x⟫) =
        gaussBarrier p q τ₀ x t * (2 * q / (t + τ₀)) * ⟪b, x⟫ by ring,
        show gaussBarrier p q τ₀ x t * (2 * q / (t + τ₀) * (‖b‖ * ‖x‖)) =
        gaussBarrier p q τ₀ x t * (2 * q / (t + τ₀)) * (‖b‖ * ‖x‖) by ring]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hval_pos.le)
    have hbx : 2 * q / (t + τ₀) * (‖b‖ * ‖x‖) ≤ q * ‖x‖ / (t + τ₀) := by
      have hstep : ‖b‖ * ‖x‖ ≤ (1 / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg x)
      have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 2 * q / (t + τ₀))
      linarith [show 2 * q / (t + τ₀) * (1 / 2 * ‖x‖) = q * ‖x‖ / (t + τ₀) by ring]
    have hyoung : q * ‖x‖ / (t + τ₀) ≤ q / 2 * ‖x‖ ^ 2 / (t + τ₀) ^ 2 + q / 2 := by
      have hsq : 0 ≤ q / 2 * (‖x‖ / (t + τ₀) - 1) ^ 2 := by positivity
      have hexp : q / 2 * (‖x‖ / (t + τ₀) - 1) ^ 2 =
          q / 2 * ‖x‖ ^ 2 / (t + τ₀) ^ 2 + q / 2 - q * ‖x‖ / (t + τ₀) := by
        field_simp [hs_pos.ne']
        ring
      linarith
    exact hbx.trans hyoung
  -- Combine all terms using `4 q² lam₀ = 2 q`, `p - 2 q n Lam₀ = q`, and `t + τ₀ ≤ 1`.
  have hquad := ha_low x
  have htr_term : (-2 * q / (t + τ₀)) * ((n : ℝ) * Lam₀) ≤
      (-2 * q / (t + τ₀)) * (∑ i : Fin n, a i i) :=
    mul_le_mul_of_nonpos_left htr (by
      have : 0 < 2 * q / (t + τ₀) := by positivity
      linarith [show -2 * q / (t + τ₀) = -(2 * q / (t + τ₀)) by ring])
  have hq_term : (4 * q ^ 2 / (t + τ₀) ^ 2) * (lam₀ * ‖x‖ ^ 2) ≤
      (4 * q ^ 2 / (t + τ₀) ^ 2) * (∑ i, ∑ j, a i j * x i * x j) :=
    mul_le_mul_of_nonneg_left hquad (by positivity)
  have hhess_lo : gaussBarrier p q τ₀ x t *
      ((-2 * q / (t + τ₀)) * ((n : ℝ) * Lam₀) +
        (4 * q ^ 2 / (t + τ₀) ^ 2) * (lam₀ * ‖x‖ ^ 2)) ≤
      ∑ i, ∑ j, a i j * hessianMatrix (fun y ↦ gaussBarrier p q τ₀ y t) x i j := by
    rw [hhess]
    exact mul_le_mul_of_nonneg_left (add_le_add htr_term hq_term) hval_pos.le
  rw [hdt]
  have hcomb : gaussBarrier p q τ₀ x t * (-p / (t + τ₀) + q * ‖x‖ ^ 2 / (t + τ₀) ^ 2) -
      (∑ i, ∑ j, a i j * hessianMatrix (fun y ↦ gaussBarrier p q τ₀ y t) x i j) -
      ⟪b, gradient (fun y ↦ gaussBarrier p q τ₀ y t) x⟫ ≤
      gaussBarrier p q τ₀ x t *
        ((-p / (t + τ₀) + q * ‖x‖ ^ 2 / (t + τ₀) ^ 2) -
          ((-2 * q / (t + τ₀)) * ((n : ℝ) * Lam₀) +
            (4 * q ^ 2 / (t + τ₀) ^ 2) * (lam₀ * ‖x‖ ^ 2)) +
          (q / 2 * ‖x‖ ^ 2 / (t + τ₀) ^ 2 + q / 2)) := by
    linarith [hhess_lo, hdrift]
  refine hcomb.trans (mul_nonpos_of_nonneg_of_nonpos hval_pos.le ?_)
  have h4q : 4 * q ^ 2 * lam₀ = 2 * q := by
    simp only [q]
    field_simp [hlam.ne']
    ring
  have hsimpl : (-p / (t + τ₀) + q * ‖x‖ ^ 2 / (t + τ₀) ^ 2) -
      ((-2 * q / (t + τ₀)) * ((n : ℝ) * Lam₀) +
        (4 * q ^ 2 / (t + τ₀) ^ 2) * (lam₀ * ‖x‖ ^ 2)) +
      (q / 2 * ‖x‖ ^ 2 / (t + τ₀) ^ 2 + q / 2) =
      -(q / (t + τ₀) - q / 2) - q / 2 * ‖x‖ ^ 2 / (t + τ₀) ^ 2 := by
    have h4q' : (4 * q ^ 2 / (t + τ₀) ^ 2) * (lam₀ * ‖x‖ ^ 2) =
        2 * q * ‖x‖ ^ 2 / (t + τ₀) ^ 2 := by
      have : (4 * q ^ 2 / (t + τ₀) ^ 2) * (lam₀ * ‖x‖ ^ 2) =
          (4 * q ^ 2 * lam₀) * ‖x‖ ^ 2 / (t + τ₀) ^ 2 := by ring
      rw [this, h4q]
    rw [h4q']
    simp only [p]
    ring
  rw [hsimpl]
  have hinv : q ≤ q / (t + τ₀) := by
    rw [le_div_iff₀ hs_pos]
    nlinarith
  have hsq_nn : 0 ≤ q / 2 * ‖x‖ ^ 2 / (t + τ₀) ^ 2 := by positivity
  linarith

/-! ### Monotonicity and limit of `σ ↦ σ^(-p) exp(-α / σ)` -/

private lemma rpow_neg_mul_exp_mono {p α σ₁ σ₂ : ℝ}
    (hp : 0 < p) (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂) (hσ₂ : σ₂ ≤ α / p) :
    σ₁ ^ (-p) * Real.exp (-α / σ₁) ≤ σ₂ ^ (-p) * Real.exp (-α / σ₂) := by
  have hσ₂_pos : 0 < σ₂ := hσ₁.trans_le hle
  set g : ℝ → ℝ := fun σ ↦ -p * Real.log σ - α / σ
  have hmono : MonotoneOn g (Ioc 0 (α / p)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (α / p)) ?_ ?_ ?_
    · refine ContinuousOn.sub
        (continuousOn_const.mul (Real.continuousOn_log.mono fun x hx ↦ hx.1.ne'))
        (continuousOn_const.div continuousOn_id fun x hx ↦ hx.1.ne')
    · intro x hx
      rw [interior_Ioc] at hx
      exact (((Real.hasDerivAt_log hx.1.ne').const_mul (-p)).sub
        ((hasDerivAt_inv hx.1.ne').const_mul α |>.congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by ring))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hd : HasDerivAt g (-p / x + α / x ^ 2) x := by
        have h1 := (Real.hasDerivAt_log hx.1.ne').const_mul (-p)
        have h2 : HasDerivAt (fun y : ℝ ↦ α / y) (-(α / x ^ 2)) x := by
          have := (hasDerivAt_inv hx.1.ne').const_mul α
          convert this using 1
          · ext y; ring
          · ring
        convert h1.sub h2 using 1
        ring
      rw [hd.deriv]
      have hxp : p * x ≤ α := (le_div_iff₀' hp).1 hx.2.le
      have hcomb : -p / x + α / x ^ 2 = (α - p * x) / x ^ 2 := by
        field_simp [hx.1.ne']
        ring
      rw [hcomb]
      exact div_nonneg (by linarith) (sq_nonneg x)
  have hgle : g σ₁ ≤ g σ₂ := hmono ⟨hσ₁, hle.trans hσ₂⟩ ⟨hσ₂_pos, hσ₂⟩ hle
  have hexp := Real.exp_le_exp.2 hgle
  have hrew : ∀ σ : ℝ, 0 < σ → Real.exp (g σ) = σ ^ (-p) * Real.exp (-α / σ) := fun σ hσ ↦ by
    simp only [g, sub_eq_add_neg, Real.exp_add]
    rw [Real.rpow_def_of_pos hσ, mul_comm (-p)]
    congr 2
    ring
  rwa [hrew σ₁ hσ₁, hrew σ₂ hσ₂_pos] at hexp

private lemma exists_small_rpow_neg_mul_exp {p α c₀ s_max : ℝ}
    (hp : 0 < p) (hα : 0 < α) (hc₀ : 0 < c₀) (hs : 0 < s_max) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ s_max ∧ 2 * τ₀ ≤ α / p ∧
      (2 * τ₀) ^ (-p) * Real.exp (-α / (2 * τ₀)) ≤ c₀ := by
  have htend : Tendsto (fun u : ℝ ↦ u ^ p * Real.exp (-α * u)) atTop (𝓝 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p α hα
    exact h1.congr fun u ↦ by ring_nf
  have hlt : ∀ᶠ u : ℝ in atTop, u ^ p * Real.exp (-α * u) < c₀ :=
    (tendsto_order.1 htend).2 c₀ hc₀
  obtain ⟨U, hU⟩ := eventually_atTop.1 hlt
  let u₀ : ℝ := max (max U 1) (max (1 / (2 * s_max)) (p / α))
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le zero_lt_one ((le_max_right U 1).trans (le_max_left _ _))
  have hu₀_U : U ≤ u₀ := (le_max_left U 1).trans (le_max_left _ _)
  have hu₀_s : 1 / (2 * s_max) ≤ u₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hu₀_p : p / α ≤ u₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨1 / (2 * u₀), by positivity, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * s_max)).1 hu₀_s
    linarith
  · have h2 : 2 * (1 / (2 * u₀)) = u₀⁻¹ := by field_simp [hu₀_pos.ne']
    rw [h2, inv_le_comm₀ hu₀_pos (by positivity)]
    simpa [inv_div] using hu₀_p
  · have h2 : 2 * (1 / (2 * u₀)) = u₀⁻¹ := by field_simp [hu₀_pos.ne']
    rw [h2, Real.inv_rpow hu₀_pos.le, Real.rpow_neg hu₀_pos.le, inv_inv, div_inv_eq_mul]
    exact (hU u₀ hu₀_U).le

/-! ### Parabolic affine rescaling lemmas -/

/-- Parabolic affine rescaling `(y, s) ↦ (x₀ + r • y, a + r² * s)`. -/
def parabolicRescale (x₀ : EuclideanSpace ℝ (Fin n)) (a r : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) : EuclideanSpace ℝ (Fin n) × ℝ :=
  (x₀ + r • z.1, a + r ^ 2 * z.2)

/-- Evaluation formula for `parabolicRescale x₀ a r z`. -/
@[simp]
theorem parabolicRescale_eq (x₀ : EuclideanSpace ℝ (Fin n)) (a r : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    parabolicRescale x₀ a r z = (x₀ + r • z.1, a + r ^ 2 * z.2) := by rfl

/-- Parabolic affine rescaling preserves local `C²` regularity of `uncurry u`. -/
theorem contDiffAt_comp_parabolicRescale {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {a r : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (parabolicRescale x₀ a r z)) :
    ContDiffAt ℝ 2 (uncurry fun y s ↦ u (x₀ + r • y) (a + r ^ 2 * s)) z := by
  have h1 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ x₀ + r • w.1) :=
    contDiff_const.add (contDiff_fst.const_smul r)
  have h2 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ a + r ^ 2 * w.2) :=
    contDiff_const.add (contDiff_const.mul contDiff_snd)
  have haff : ContDiff ℝ 2 (parabolicRescale x₀ a r) := h1.prodMk h2
  exact hu.comp z haff.contDiffAt

/-- Time-derivative chain rule under parabolic affine rescaling (`∂_s ↦ r² ∂_t`). -/
theorem deriv_comp_parabolicRescale {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)} {a r s : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (x₀ + r • y, a + r ^ 2 * s)) :
    deriv (fun τ ↦ u (x₀ + r • y) (a + r ^ 2 * τ)) s =
      r ^ 2 * deriv (u (x₀ + r • y)) (a + r ^ 2 * s) := by
  have hd_u : DifferentiableAt ℝ (u (x₀ + r • y)) (a + r ^ 2 * s) := by
    have h := (hu.differentiableAt (by decide)).comp (a + r ^ 2 * s)
      ((differentiableAt_const (x₀ + r • y)).prodMk differentiableAt_id)
    exact h
  have hd_lin : HasDerivAt (fun τ : ℝ ↦ a + r ^ 2 * τ) (r ^ 2) s := by
    simpa using ((hasDerivAt_id s).const_mul (r ^ 2)).const_add a
  have hcomp : HasDerivAt (fun τ ↦ u (x₀ + r • y) (a + r ^ 2 * τ))
      (deriv (u (x₀ + r • y)) (a + r ^ 2 * s) * r ^ 2) s := by
    have h := hd_u.hasDerivAt.comp s hd_lin
    exact h
  rw [hcomp.deriv, mul_comm]

/-- Spatial-gradient chain rule under parabolic affine rescaling (`∇_y ↦ r ∇_x`). -/
theorem gradient_comp_parabolicRescale {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)} {a r s : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (x₀ + r • y, a + r ^ 2 * s)) :
    gradient (fun w ↦ u (x₀ + r • w) (a + r ^ 2 * s)) y =
      r • gradient (fun x ↦ u x (a + r ^ 2 * s)) (x₀ + r • y) := by
  have hd_u : DifferentiableAt ℝ (fun x ↦ u x (a + r ^ 2 * s)) (x₀ + r • y) := by
    have h := (hu.differentiableAt (by decide)).comp (x₀ + r • y)
      ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (𝕜 := ℝ) (a + r ^ 2 * s)))
    exact h
  have hd_lin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ x₀ + r • w)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y := by
    simpa using ((hasFDerivAt_id y).const_smul r).const_add x₀
  have hcomp : HasFDerivAt (fun w ↦ u (x₀ + r • w) (a + r ^ 2 * s))
      ((fderiv ℝ (fun x ↦ u x (a + r ^ 2 * s)) (x₀ + r • y)).comp
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y := by
    have h := hd_u.hasFDerivAt.comp y hd_lin
    exact h
  rw [hcomp.hasGradientAt.gradient]
  have heq : (fderiv ℝ (fun x ↦ u x (a + r ^ 2 * s)) (x₀ + r • y)).comp
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) =
      r • fderiv ℝ (fun x ↦ u x (a + r ^ 2 * s)) (x₀ + r • y) := by
    ext v; simp
  rw [heq, map_smul, gradient]

/-- Spatial-Hessian chain rule under parabolic affine rescaling (`D²_y ↦ r² D²_x`). -/
theorem hessianMatrix_comp_parabolicRescale {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)} {a r s : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (x₀ + r • y, a + r ^ 2 * s)) (i j : Fin n) :
    hessianMatrix (fun w ↦ u (x₀ + r • w) (a + r ^ 2 * s)) y i j =
      r ^ 2 * hessianMatrix (fun x ↦ u x (a + r ^ 2 * s)) (x₀ + r • y) i j := by
  rw [hessianMatrix_apply, hessianMatrix_apply]
  have hcu : ContDiffAt ℝ 2 (fun x ↦ u x (a + r ^ 2 * s)) (x₀ + r • y) := by
    have h := hu.comp (x₀ + r • y) (contDiffAt_id.prodMk (contDiffAt_const (c := a + r ^ 2 * s)))
    exact h
  have hlin : ∀ w : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin n) ↦ x₀ + r • w')
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) w := fun w ↦ by
    simpa using ((hasFDerivAt_id w).const_smul r).const_add x₀
  have hev_diff : ∀ᶠ x in 𝓝 (x₀ + r • y),
      DifferentiableAt ℝ (fun x' ↦ u x' (a + r ^ 2 * s)) x :=
    (hcu.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by decide)
  have hcont_lin : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ x₀ + r • w) := by fun_prop
  have hev_fd : fderiv ℝ (fun w ↦ u (x₀ + r • w) (a + r ^ 2 * s)) =ᶠ[𝓝 y]
      fun w ↦ r • fderiv ℝ (fun x' ↦ u x' (a + r ^ 2 * s)) (x₀ + r • w) := by
    filter_upwards [hcont_lin.continuousAt.preimage_mem_nhds hev_diff] with w hw
    have hcomp := hw.hasFDerivAt.comp w (hlin w)
    rw [show (fun w' ↦ u (x₀ + r • w') (a + r ^ 2 * s)) =
        (fun x' ↦ u x' (a + r ^ 2 * s)) ∘ (fun w' ↦ x₀ + r • w') from rfl, hcomp.fderiv]
    ext v; simp
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun x' ↦ u x' (a + r ^ 2 * s))) (x₀ + r • y) :=
    (hcu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have h2 : HasFDerivAt
      (fun w ↦ r • fderiv ℝ (fun x' ↦ u x' (a + r ^ 2 * s)) (x₀ + r • w))
      (r • ((fderiv ℝ (fderiv ℝ (fun x' ↦ u x' (a + r ^ 2 * s))) (x₀ + r • y)).comp
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) y := by
    have h := (hfd_diff.hasFDerivAt.comp y (hlin y)).const_smul r
    exact h
  rw [hev_fd.fderiv_eq, h2.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, map_smul]
  ring

/-- Lebesgue change of variables for `parabolicRescale x₀ a r` (`0 < r`, Jacobian `r^(n+2)`). -/
theorem lintegral_image_parabolicRescale {x₀ : EuclideanSpace ℝ (Fin n)} {a r : ℝ} (hr : 0 < r)
    {s : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hs : MeasurableSet s)
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ≥0∞) :
    ∫⁻ z in parabolicRescale x₀ a r '' s, g z =
      ENNReal.ofReal (r ^ (n + 2)) * ∫⁻ w in s, g (parabolicRescale x₀ a r w) := by
  let L : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    ContinuousLinearMap.prodMap
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      (r ^ 2 • ContinuousLinearMap.id ℝ ℝ)
  have hfd : ∀ w ∈ s, HasFDerivWithinAt (parabolicRescale x₀ a r) L s w := fun w _ ↦ by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ x₀ + r • z.1)
        ((r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) w := by
      simpa using ((hasFDerivAt_fst (𝕜 := ℝ) (p := w)).const_smul r).const_add x₀
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ a + r ^ 2 * z.2)
        ((r ^ 2 • ContinuousLinearMap.id ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) w := by
      simpa [smul_eq_mul] using ((hasFDerivAt_snd (𝕜 := ℝ) (p := w)).const_mul (r ^ 2)).const_add a
    exact (h1.prodMk h2).hasFDerivWithinAt
  have hinj : InjOn (parabolicRescale x₀ a r) s := fun z₁ _ z₂ _ heq ↦ by
    simp only [parabolicRescale_eq, Prod.mk.injEq] at heq
    have h1 : r • z₁.1 = r • z₂.1 := add_left_cancel heq.1
    have h2 : r ^ 2 * z₁.2 = r ^ 2 * z₂.2 := add_left_cancel heq.2
    exact Prod.ext (smul_right_injective _ hr.ne' h1) (mul_left_cancel₀ (pow_ne_zero 2 hr.ne') h2)
  have hdet : L.det = r ^ (n + 2) := by
    have h1 : (L : (EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ)) =
        LinearMap.prodMap
          (r • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n)))
          (r ^ 2 • LinearMap.id (R := ℝ) (M := ℝ)) := by
      ext z <;> simp [L]
    rw [ContinuousLinearMap.det, h1, LinearMap.det_prodMap, LinearMap.det_smul,
      LinearMap.det_smul]
    simp only [LinearMap.det_id, mul_one, finrank_euclideanSpace,
      Fintype.card_fin, Module.finrank_self, pow_one, ← pow_add]
  rw [Measure.volume_eq_prod,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume.prod volume) hs hfd hinj g,
    hdet, abs_of_pos (pow_pos hr (n + 2)), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-! ### Private helper lemmas for the unit-ball measure estimate -/

private lemma barrier_abp_drift_le {lam₀ t_star : ℝ} (hlam : 0 < lam₀)
    (ht_pos : 0 < t_star) (ht_le1 : t_star ≤ 1) :
    (2 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam₀ ^ n) *
      (parabolicMaxDrift lam₀) ^ (n + 1) * (1 : ℝ) ^ (n - 1) * (t_star - 0) ≤ 1 := by
  have hB1 : parabolicMaxDrift lam₀ ≤ 1 / 2 := min_le_left _ _
  have hB2 : parabolicMaxDrift lam₀ ≤ lam₀ / 2 := min_le_right _ _
  have hBnn : 0 ≤ parabolicMaxDrift lam₀ := (parabolicMaxDrift_pos hlam).le
  have hpow : (parabolicMaxDrift lam₀) ^ (n + 1) ≤ (lam₀ / 2) ^ n * (1 / 2) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hBnn hB2 n) hB1 hBnn (by positivity)
  have h1 : (2 : ℝ) ^ n * (lam₀ / 2) ^ n = lam₀ ^ n := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero n two_ne_zero)]
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hstep1 : (2 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam₀ ^ n) *
      (parabolicMaxDrift lam₀) ^ (n + 1) ≤ 1 / 2 := by
    calc (2 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam₀ ^ n) *
          (parabolicMaxDrift lam₀) ^ (n + 1)
        ≤ (2 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam₀ ^ n) *
            ((lam₀ / 2) ^ n * (1 / 2)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (1 / 2) / ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
          have hne : lam₀ ^ n ≠ 0 := pow_ne_zero n hlam.ne'
          have hne2 : (((n + 1 : ℕ) : ℝ) ^ (n + 1)) ≠ 0 := by positivity
          have h2 : (2 : ℝ) ^ n * ((lam₀ / 2) ^ n * (1 / 2)) = lam₀ ^ n * (1 / 2) := by
            rw [← mul_assoc, h1]
          rw [div_mul_eq_mul_div, h2]
          field_simp
      _ ≤ 1 / 2 := div_le_self (by norm_num) hn1
  rw [one_pow, mul_one, sub_zero]
  calc _ ≤ (1 / 2) * 1 := mul_le_mul hstep1 ht_le1 ht_pos.le (by norm_num)
    _ ≤ 1 := by norm_num

private lemma barrier_pde_le {lam₀ Lam₀ τ₀ c₀ θ₀ A₀ C_bar : ℝ}
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀)
    (hτ₀_pos : 0 < τ₀) (hc₀_pos : 0 < c₀) (hθ₀_nn : 0 ≤ θ₀) (hA₀_pos : 0 < A₀)
    (hC_bar_def : C_bar = A₀ * (15 / (8 * τ₀)) * τ₀ ^ (-(2 * (1 / (2 * lam₀)) * (n : ℝ) * Lam₀ +
      1 / (2 * lam₀))))
    (h2τ₀_mono : 2 * τ₀ ≤ (1 / (2 * lam₀)) * θ₀ ^ 2 /
      (2 * (1 / (2 * lam₀)) * (n : ℝ) * Lam₀ + 1 / (2 * lam₀)))
    (h2τ₀_c₀ : (2 * τ₀) ^ (-(2 * (1 / (2 * lam₀)) * (n : ℝ) * Lam₀ + 1 / (2 * lam₀))) *
      Real.exp (-((1 / (2 * lam₀)) * θ₀ ^ 2) / (2 * τ₀)) ≤ c₀)
    {a : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hz_pos : 0 < z.2) (hσ_le : z.2 + τ₀ ≤ 1)
    (ha_low : ∀ ξ : EuclideanSpace ℝ (Fin n), lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j * ξ i * ξ j)
    (ha_hi : ∀ ξ : EuclideanSpace ℝ (Fin n), ∑ i, ∑ j, a i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2)
    (hb_bd : ‖b‖ ≤ 1 / 2) :
    let q := 1 / (2 * lam₀)
    let p := 2 * q * (n : ℝ) * Lam₀ + q
    let φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
      A₀ * quinticRamp (s / τ₀) * (gaussBarrier p q τ₀ y s - c₀)
    let S₀ : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      ball (0 : EuclideanSpace ℝ (Fin n)) θ₀ ×ˢ Ioo 0 τ₀
    deriv (φ z.1) z.2 -
      (∑ i, ∑ j, a i j * hessianMatrix (fun y ↦ φ y z.2) z.1 i j) -
      ⟪b, gradient (fun y ↦ φ y z.2) z.1⟫ ≤ S₀.indicator (fun _ ↦ C_bar) z := by
  intro q p φ S₀
  have hLam_pos : 0 < Lam₀ := hlam.trans_le hLam
  have hq_pos : 0 < q := by positivity
  have hp_pos : 0 < p := by positivity
  have hσ_pos : 0 < z.2 + τ₀ := by linarith
  have hχ_nn : 0 ≤ quinticRamp (z.2 / τ₀) := (quinticRamp_bounds _).1
  have hd_χ : HasDerivAt (fun s ↦ quinticRamp (s / τ₀))
      (quinticRampDeriv (z.2 / τ₀) / τ₀) z.2 := by
    have h := (hasDerivAt_quinticRamp (z.2 / τ₀)).comp z.2 ((hasDerivAt_id z.2).div_const τ₀)
    convert h using 1
    · ext s; rfl
    · ring
  have hd_h := hasDerivAt_gaussBarrier_time (p := p) (q := q) (τ₀ := τ₀) z.1 hσ_pos
  have hd_φ : HasDerivAt (φ z.1)
      (A₀ * (quinticRampDeriv (z.2 / τ₀) / τ₀) * (gaussBarrier p q τ₀ z.1 z.2 - c₀) +
        A₀ * quinticRamp (z.2 / τ₀) * deriv (fun s ↦ gaussBarrier p q τ₀ z.1 s) z.2) z.2 := by
    rw [hd_h.deriv]
    have h := (hd_χ.const_mul A₀).mul (hd_h.sub_const c₀)
    convert h using 1
  set coeff : ℝ := A₀ * quinticRamp (z.2 / τ₀)
  have hφ_eq : (fun y ↦ φ y z.2) = fun y ↦ coeff * gaussBarrier p q τ₀ y z.2 - coeff * c₀ := by
    ext y; simp only [φ, coeff]; ring
  have hgrad_φ : gradient (fun y ↦ φ y z.2) z.1 =
      coeff • gradient (fun y ↦ gaussBarrier p q τ₀ y z.2) z.1 := by
    rw [hφ_eq]
    have hd := hasFDerivAt_gaussBarrier_space (p := p) (q := q) (τ₀ := τ₀) (t := z.2) z.1
    have hd' := (hd.const_mul coeff).sub_const (coeff * c₀)
    rw [hd'.hasGradientAt.gradient, hd.hasGradientAt.gradient, map_smul]
  have hhess_φ : ∀ i j : Fin n, hessianMatrix (fun y ↦ φ y z.2) z.1 i j =
      coeff * hessianMatrix (fun y ↦ gaussBarrier p q τ₀ y z.2) z.1 i j := fun i j ↦ by
    have hh_sp : ContDiffAt ℝ 2 (fun y ↦ gaussBarrier p q τ₀ y z.2) z.1 := by
      have h := (contDiffAt_gaussBarrier (p := p) (q := q) (τ₀ := τ₀) (z := z) hσ_pos).comp z.1
        (contDiffAt_id.prodMk (contDiffAt_const (c := z.2)))
      exact h
    have hM : hessianMatrix (fun y ↦ φ y z.2) z.1 =
        coeff • hessianMatrix (fun y ↦ gaussBarrier p q τ₀ y z.2) z.1 := by
      have h1 : (fun y ↦ φ y z.2) =
          coeff • (fun y ↦ gaussBarrier p q τ₀ y z.2) + fun _ ↦ -(coeff * c₀) := by
        rw [hφ_eq]; ext y; simp [sub_eq_add_neg]
      have hsc : ContDiffAt ℝ 2 (coeff • (fun y ↦ gaussBarrier p q τ₀ y z.2)) z.1 :=
        hh_sp.const_smul coeff
      rw [h1, hessianMatrix_add hsc contDiffAt_const,
        hessianMatrix_smul, hessianMatrix_const, add_zero]
    rw [hM]
    rfl
  have hsub := gaussBarrier_subsolution (x := z.1) hlam ha_low ha_hi hb_bd hσ_pos hσ_le
  have hcoeff_nn : 0 ≤ coeff := mul_nonneg hA₀_pos.le hχ_nn
  have hrew : deriv (φ z.1) z.2 -
      (∑ i, ∑ j, a i j * hessianMatrix (fun y ↦ φ y z.2) z.1 i j) -
      ⟪b, gradient (fun y ↦ φ y z.2) z.1⟫ =
      coeff * (deriv (fun s ↦ gaussBarrier p q τ₀ z.1 s) z.2 -
        (∑ i, ∑ j, a i j * hessianMatrix (fun y ↦ gaussBarrier p q τ₀ y z.2) z.1 i j) -
        ⟪b, gradient (fun y ↦ gaussBarrier p q τ₀ y z.2) z.1⟫) +
      A₀ * (quinticRampDeriv (z.2 / τ₀) / τ₀) * (gaussBarrier p q τ₀ z.1 z.2 - c₀) := by
    rw [hd_φ.deriv, hgrad_φ, inner_smul_right]
    simp_rw [hhess_φ]
    have hsum : (∑ i, ∑ j, a i j *
        (coeff * hessianMatrix (fun y ↦ gaussBarrier p q τ₀ y z.2) z.1 i j)) =
        coeff * (∑ i, ∑ j, a i j *
          hessianMatrix (fun y ↦ gaussBarrier p q τ₀ y z.2) z.1 i j) := by
      simp_rw [← mul_left_comm coeff, ← Finset.mul_sum]
    rw [hsum]
    simp only [coeff]
    ring
  rw [hrew]
  have hfirst_le : coeff * (deriv (fun s ↦ gaussBarrier p q τ₀ z.1 s) z.2 -
      (∑ i, ∑ j, a i j * hessianMatrix (fun y ↦ gaussBarrier p q τ₀ y z.2) z.1 i j) -
      ⟪b, gradient (fun y ↦ gaussBarrier p q τ₀ y z.2) z.1⟫) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoeff_nn hsub
  have hsecond_le : A₀ * (quinticRampDeriv (z.2 / τ₀) / τ₀) *
      (gaussBarrier p q τ₀ z.1 z.2 - c₀) ≤ S₀.indicator (fun _ ↦ C_bar) z := by
    by_cases hzS : z ∈ S₀
    · rw [indicator_of_mem hzS]
      have hd_bd := (quinticRampDeriv_bounds (z.2 / τ₀)).2
      have hd_nn := (quinticRampDeriv_bounds (z.2 / τ₀)).1
      have hh_le : gaussBarrier p q τ₀ z.1 z.2 ≤ τ₀ ^ (-p) := by
        unfold gaussBarrier
        have hrpow : (z.2 + τ₀) ^ (-p) ≤ τ₀ ^ (-p) := by
          rw [Real.rpow_neg hσ_pos.le, Real.rpow_neg hτ₀_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hτ₀_pos p)
            (Real.rpow_le_rpow hτ₀_pos.le (by linarith) hp_pos.le)
        have hexp : Real.exp (-q * ‖z.1‖ ^ 2 / (z.2 + τ₀)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖z.1‖]) hσ_pos.le
        exact (mul_le_of_le_one_right (Real.rpow_pos_of_pos hσ_pos (-p)).le hexp).trans hrpow
      have hsub_le : gaussBarrier p q τ₀ z.1 z.2 - c₀ ≤ τ₀ ^ (-p) := by linarith
      have hstep1 : A₀ * (quinticRampDeriv (z.2 / τ₀) / τ₀) *
          (gaussBarrier p q τ₀ z.1 z.2 - c₀) ≤
          A₀ * (quinticRampDeriv (z.2 / τ₀) / τ₀) * τ₀ ^ (-p) :=
        mul_le_mul_of_nonneg_left hsub_le (by positivity)
      have hstep2 : A₀ * (quinticRampDeriv (z.2 / τ₀) / τ₀) * τ₀ ^ (-p) ≤ C_bar := by
        rw [hC_bar_def]
        have hdiv : quinticRampDeriv (z.2 / τ₀) / τ₀ ≤ 15 / (8 * τ₀) := by
          rw [show (15 : ℝ) / (8 * τ₀) = (15 / 8) / τ₀ by ring]
          exact div_le_div_of_nonneg_right hd_bd hτ₀_pos.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hA₀_pos.le)
          (Real.rpow_pos_of_pos hτ₀_pos (-p)).le
      exact hstep1.trans hstep2
    · rw [indicator_of_notMem hzS]
      by_cases htτ : τ₀ ≤ z.2
      · have hd0 : quinticRampDeriv (z.2 / τ₀) = 0 :=
          quinticRampDeriv_eq_zero_of_one_le ((one_le_div hτ₀_pos).2 htτ)
        simp [hd0]
      · push Not at htτ
        have hnorm_ge : θ₀ ≤ ‖z.1‖ := by
          by_contra hlt
          push Not at hlt
          exact hzS ⟨by simpa [Metric.mem_ball, dist_zero_right] using hlt, hz_pos, htτ⟩
        have hh_le : gaussBarrier p q τ₀ z.1 z.2 ≤ c₀ := by
          have h1 : gaussBarrier p q τ₀ z.1 z.2 ≤
              (z.2 + τ₀) ^ (-p) * Real.exp (-(q * θ₀ ^ 2) / (z.2 + τ₀)) := by
            unfold gaussBarrier
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
              (Real.rpow_pos_of_pos hσ_pos (-p)).le
            have hsq : θ₀ ^ 2 ≤ ‖z.1‖ ^ 2 := pow_le_pow_left₀ hθ₀_nn hnorm_ge 2
            exact div_le_div_of_nonneg_right (by nlinarith) hσ_pos.le
          have h2 := rpow_neg_mul_exp_mono hp_pos hσ_pos (by linarith : z.2 + τ₀ ≤ 2 * τ₀)
            h2τ₀_mono
          exact h1.trans (h2.trans h2τ₀_c₀)
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hA₀_pos.le (div_nonneg (quinticRampDeriv_bounds _).1 hτ₀_pos.le))
          (by linarith)
  linarith

private lemma barrier_rhs_lintegral_le {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {S₀ E_sub : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {t_star T_bar C_bar F₀ : ℝ}
    (ht_le : t_star ≤ T_bar) (hC_bar_nn : 0 ≤ C_bar) (hF₀_nn : 0 ≤ F₀)
    (hS₀_meas : MeasurableSet S₀)
    (hv_c2 : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star,
      ContDiffAt ℝ 2 (uncurry v) z)
    (hsub : (parabolicUpperContactSet v 0 1 0 t_star ∩ {z | 0 < v z.1 z.2}) ∩ S₀ ⊆ E_sub) :
    let Γ₀ := parabolicUpperContactSet v 0 1 0 t_star ∩ {z | 0 < v z.1 z.2}
    let f_v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
      S₀.indicator (fun _ ↦ C_bar) (y, s) + F₀
    let ω : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
    ∫⁻ z in Γ₀, ENNReal.ofReal ((max (f_v z.1 z.2) 0) ^ (n + 1)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * C_bar ^ (n + 1)) * volume E_sub +
      ENNReal.ofReal ((2 : ℝ) ^ n * F₀ ^ (n + 1) * (ω * T_bar)) := by
  intro Γ₀ f_v ω
  have hpt : ∀ z ∈ Γ₀, ENNReal.ofReal ((max (f_v z.1 z.2) 0) ^ (n + 1)) ≤
      (S₀.indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ n * C_bar ^ (n + 1))) z) +
      ENNReal.ofReal ((2 : ℝ) ^ n * F₀ ^ (n + 1)) := by
    intro z _
    have hpow_le : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        (x + y) ^ (n + 1) ≤ (2 : ℝ) ^ n * (x ^ (n + 1) + y ^ (n + 1)) := by
      intro x y hx hy
      have hconv := (convexOn_pow (n + 1)).2 (mem_Ici.2 hx) (mem_Ici.2 hy)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      have hrew : 1 / 2 * x + 1 / 2 * y = (x + y) / 2 := by ring
      rw [hrew, div_pow] at hconv
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hm := mul_le_mul_of_nonneg_left hconv h2p.le
      rw [mul_div_cancel₀ _ h2p.ne'] at hm
      calc (x + y) ^ (n + 1)
          ≤ (2 : ℝ) ^ (n + 1) * (1 / 2 * x ^ (n + 1) + 1 / 2 * y ^ (n + 1)) := hm
        _ = (2 : ℝ) ^ n * (x ^ (n + 1) + y ^ (n + 1)) := by rw [pow_succ]; ring
    by_cases hzS : z ∈ S₀
    · rw [indicator_of_mem hzS, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hf : max (f_v z.1 z.2) 0 = C_bar + F₀ := by
        simp only [f_v, indicator_of_mem hzS]
        exact max_eq_left (by linarith)
      rw [hf]
      have h := hpow_le C_bar F₀ hC_bar_nn hF₀_nn
      linarith
    · rw [indicator_of_notMem hzS, zero_add]
      refine ENNReal.ofReal_le_ofReal ?_
      have hf : max (f_v z.1 z.2) 0 = F₀ := by
        simp only [f_v, indicator_of_notMem hzS, zero_add]
        exact max_eq_left hF₀_nn
      rw [hf]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
      nlinarith [pow_nonneg hF₀_nn (n + 1)]
  have hvol_Γ₀ : volume Γ₀ ≤ ENNReal.ofReal (ω * T_bar) := by
    have hsub' : Γ₀ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioc 0 T_bar := fun z hz ↦ by
      have h := mem_parabolicUpperContactSet.1 hz.1
      exact ⟨h.1, h.2.1.1, h.2.1.2.trans ht_le⟩
    refine (measure_mono hsub').trans_eq ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume)
        (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)).ne,
      ← ENNReal.ofReal_mul (by positivity)]
  have hmeas_Γ₀ : MeasurableSet Γ₀ := by
    have hΓm := measurableSet_parabolicUpperContactSet hv_c2
    have hcl : MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star) :=
      isClosed_closedBall.measurableSet.prod measurableSet_Icc
    have hcont : ContinuousOn (uncurry v)
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star) :=
      fun z hz ↦ (hv_c2 z hz).continuousAt.continuousWithinAt
    have hpos_m : MeasurableSet ((closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star) ∩
        {z | 0 < v z.1 z.2}) := by
      have hs := (continuousOn_iff_continuous_domRestrict.1 hcont).measurable
        (isOpen_Ioi (a := (0 : ℝ))).measurableSet
      have hi := (MeasurableEmbedding.subtypeVal hcl).measurableSet_image.2 hs
      convert hi using 1
      ext z
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨z, h1⟩, h2, rfl⟩, fun ⟨⟨_, h1⟩, h2, rfl⟩ ↦ ⟨h1, h2⟩⟩
    have heq : Γ₀ = parabolicUpperContactSet v 0 1 0 t_star ∩
        ((closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star) ∩ {z | 0 < v z.1 z.2}) := by
      ext z
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
      have hm := mem_parabolicUpperContactSet.1 h1
      exact ⟨h1, ⟨ball_subset_closedBall hm.1, Ioc_subset_Icc_self hm.2.1⟩, h2⟩
    rw [heq]
    exact hΓm.inter hpos_m
  refine (setLIntegral_mono' hmeas_Γ₀ hpt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_indicator hS₀_meas, setLIntegral_const,
    setLIntegral_const, Measure.restrict_apply hS₀_meas, inter_comm S₀ Γ₀]
  refine add_le_add (mul_le_mul_right (measure_mono hsub) _) ?_
  calc ENNReal.ofReal ((2 : ℝ) ^ n * F₀ ^ (n + 1)) * volume Γ₀
      ≤ ENNReal.ofReal ((2 : ℝ) ^ n * F₀ ^ (n + 1)) * ENNReal.ofReal (ω * T_bar) := by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * F₀ ^ (n + 1) * (ω * T_bar)) :=
        (ENNReal.ofReal_mul (by positivity)).symm

private lemma barrier_phi_le_upper {p q τ₀ c₀ A₀ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hτ₀ : 0 < τ₀) (hc₀ : 0 < c₀) (hA₀ : 0 < A₀)
    {y : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs : 0 < s) :
    A₀ * quinticRamp (s / τ₀) * (gaussBarrier p q τ₀ y s - c₀) ≤ A₀ * τ₀ ^ (-p) := by
  have hσ_pos : 0 < s + τ₀ := by linarith
  have hh_le : gaussBarrier p q τ₀ y s ≤ τ₀ ^ (-p) := by
    unfold gaussBarrier
    have hrpow : (s + τ₀) ^ (-p) ≤ τ₀ ^ (-p) := by
      rw [Real.rpow_neg hσ_pos.le, Real.rpow_neg hτ₀.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hτ₀ p)
        (Real.rpow_le_rpow hτ₀.le (by linarith) hp.le)
    have hexp : Real.exp (-q * ‖y‖ ^ 2 / (s + τ₀)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hq.le) (sq_nonneg ‖y‖)) hσ_pos.le
    exact (mul_le_of_le_one_right (Real.rpow_pos_of_pos hσ_pos (-p)).le hexp).trans hrpow
  have hsub_le : gaussBarrier p q τ₀ y s - c₀ ≤ τ₀ ^ (-p) := by linarith
  have hχ_le : quinticRamp (s / τ₀) ≤ 1 := (quinticRamp_bounds _).2
  have hχ_nn : 0 ≤ quinticRamp (s / τ₀) := (quinticRamp_bounds _).1
  calc A₀ * quinticRamp (s / τ₀) * (gaussBarrier p q τ₀ y s - c₀)
      ≤ A₀ * quinticRamp (s / τ₀) * τ₀ ^ (-p) :=
        mul_le_mul_of_nonneg_left hsub_le (mul_nonneg hA₀.le hχ_nn)
    _ ≤ A₀ * 1 * τ₀ ^ (-p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχ_le hA₀.le)
          (Real.rpow_pos_of_pos hτ₀ (-p)).le
    _ = A₀ * τ₀ ^ (-p) := by ring

private lemma barrier_volume_from_abp {C_abp C_bar F₀ ω T_bar v_star : ℝ} {I_rhs vol_E : ℝ≥0∞}
    (hC_abp : 0 < C_abp) (hC_bar : 0 < C_bar) (hF₀_nn : 0 ≤ F₀) (hω : 0 < ω) (hT : 0 < T_bar)
    (hv_star : 1 ≤ v_star)
    (hF₀_le : F₀ ≤ min 1 (1 / (2 * (C_abp * (2 : ℝ) ^ n * (ω * T_bar)))))
    (habp : ENNReal.ofReal (v_star ^ (n + 1)) ≤ ENNReal.ofReal C_abp * I_rhs)
    (hint : I_rhs ≤ ENNReal.ofReal ((2 : ℝ) ^ n * C_bar ^ (n + 1)) * vol_E +
      ENNReal.ofReal ((2 : ℝ) ^ n * F₀ ^ (n + 1) * (ω * T_bar))) :
    ENNReal.ofReal (1 / (2 * C_abp * (2 : ℝ) ^ n * C_bar ^ (n + 1))) ≤ vol_E := by
  set K_F : ℝ := C_abp * (2 : ℝ) ^ n * (ω * T_bar)
  have hK_F : 0 < K_F := by positivity
  have hF₀_half : C_abp * ((2 : ℝ) ^ n * F₀ ^ (n + 1) * (ω * T_bar)) ≤ 1 / 2 := by
    have hF1 : F₀ ≤ 1 := hF₀_le.trans (min_le_left _ _)
    have hF2 : F₀ ≤ 1 / (2 * K_F) := hF₀_le.trans (min_le_right _ _)
    have hpow : F₀ ^ (n + 1) ≤ F₀ := by
      rw [pow_succ]; exact mul_le_of_le_one_left hF₀_nn (pow_le_one₀ hF₀_nn hF1)
    have hrew : C_abp * ((2 : ℝ) ^ n * F₀ ^ (n + 1) * (ω * T_bar)) = K_F * F₀ ^ (n + 1) := by
      simp only [K_F]; ring
    rw [hrew]
    calc K_F * F₀ ^ (n + 1) ≤ K_F * F₀ := mul_le_mul_of_nonneg_left hpow hK_F.le
      _ ≤ K_F * (1 / (2 * K_F)) := mul_le_mul_of_nonneg_left hF2 hK_F.le
      _ = 1 / 2 := by field_simp [hK_F.ne']
  set D : ℝ := C_abp * (2 : ℝ) ^ n * C_bar ^ (n + 1)
  have hD_pos : 0 < D := by positivity
  have hcomb : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤
      ENNReal.ofReal D * vol_E + ENNReal.ofReal (1 / 2) := by
    have h12 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = ENNReal.ofReal 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [h12]
    calc ENNReal.ofReal 1
        ≤ ENNReal.ofReal (v_star ^ (n + 1)) := ENNReal.ofReal_le_ofReal (one_le_pow₀ hv_star)
      _ ≤ ENNReal.ofReal C_abp * I_rhs := habp
      _ ≤ ENNReal.ofReal C_abp *
            (ENNReal.ofReal ((2 : ℝ) ^ n * C_bar ^ (n + 1)) * vol_E +
              ENNReal.ofReal ((2 : ℝ) ^ n * F₀ ^ (n + 1) * (ω * T_bar))) := by gcongr
      _ = ENNReal.ofReal D * vol_E +
            ENNReal.ofReal (C_abp * ((2 : ℝ) ^ n * F₀ ^ (n + 1) * (ω * T_bar))) := by
          rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hC_abp.le,
            ← ENNReal.ofReal_mul hC_abp.le]
          congr 1
          · congr 2; simp only [D]; ring
      _ ≤ ENNReal.ofReal D * vol_E + ENNReal.ofReal (1 / 2) := by gcongr
  have hhalf := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hcomb
  have hmul := mul_le_mul_right hhalf (ENNReal.ofReal (1 / D))
  have hlhs : ENNReal.ofReal (1 / D) * ENNReal.ofReal (1 / 2) =
      ENNReal.ofReal (1 / (2 * C_abp * (2 : ℝ) ^ n * C_bar ^ (n + 1))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [D]; ring
  have hrhs : ENNReal.ofReal (1 / D) * (ENNReal.ofReal D * vol_E) = vol_E := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hD_pos.ne',
      ENNReal.ofReal_one, one_mul]
  rw [← hlhs, ← hrhs]
  simpa only [mul_comm (ENNReal.ofReal (1 / D))] using hmul

/-! ### Unit-ball Krylov–Safonov basic measure estimate -/

/-- **Unit-ball parabolic Krylov–Safonov basic measure estimate.**
Given `n ≥ 1` and `0 < lam₀ ≤ Lam₀`, there exist constants `M > 1`, `c_vol > 0`, and `ε_F > 0`
(depending only on `n, lam₀, Lam₀`) such that whenever `(y_star, t_star) ∈ ball 0 (1 / 4) ×
[T_bar / 8, T_bar]` (where `T_bar = parabolicBarrierHeight n Lam₀`), `u ≥ 0` is `C²` on a
neighborhood of `closedBall 0 1 × [0, t_star]`, satisfies
`∂_t u - tr(A D² u) - ⟪b, ∇ u⟫ ≥ -F₀` on `ball 0 1 × (0, t_star]` with symmetric
`lam₀ I ≤ A ≤ Lam₀ I`, `‖b‖ ≤ parabolicMaxDrift lam₀`, `0 ≤ F₀ ≤ ε_F`, and
`u(y_star, t_star) ≤ 1`, the sublevel set `{u < M}` inside the bottom-center cylinder
`ball 0 (1 / (16 √n)) × (0, T_bar / 8)` has Lebesgue measure at least `c_vol`. -/
theorem parabolic_unit_measure_estimate {lam₀ Lam₀ : ℝ}
    (hn : 0 < n) (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) :
    ∃ M c_vol ε_F : ℝ, 1 < M ∧ 0 < c_vol ∧ 0 < ε_F ∧
      ∀ ⦃u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ⦄
        ⦃a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ⦄
        ⦃b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)⦄
        ⦃F₀ : ℝ⦄ ⦃y_star : EuclideanSpace ℝ (Fin n)⦄ ⦃t_star : ℝ⦄,
        0 ≤ F₀ → F₀ ≤ ε_F →
        (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star,
          ContDiffAt ℝ 2 (uncurry u) z) →
        (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star, 0 ≤ u z.1 z.2) →
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioc 0 t_star, (a z.1 z.2).IsSymm) →
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioc 0 t_star,
          ∀ ξ : EuclideanSpace ℝ (Fin n),
            lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a z.1 z.2 i j * ξ i * ξ j) →
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioc 0 t_star,
          ∀ ξ : EuclideanSpace ℝ (Fin n),
            ∑ i, ∑ j, a z.1 z.2 i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2) →
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioc 0 t_star,
          ‖b z.1 z.2‖ ≤ parabolicMaxDrift lam₀) →
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioc 0 t_star,
          -F₀ ≤ deriv (u z.1) z.2 -
            (∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ u y z.2) z.1 i j) -
            ⟪b z.1 z.2, gradient (fun y ↦ u y z.2) z.1⟫) →
        y_star ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) →
        t_star ∈ Icc (parabolicBarrierHeight n Lam₀ / 8) (parabolicBarrierHeight n Lam₀) →
        u y_star t_star ≤ 1 →
        ENNReal.ofReal c_vol ≤
          volume ((ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (16 * √(n : ℝ))) ×ˢ
            Ioo 0 (parabolicBarrierHeight n Lam₀ / 8)) ∩ {z | u z.1 z.2 < M}) := by
  have hLam_pos : 0 < Lam₀ := hlam.trans_le hLam
  set T_bar := parabolicBarrierHeight n Lam₀
  have hT_pos : 0 < T_bar := parabolicBarrierHeight_pos hLam_pos
  set s₁ := T_bar / 8
  have hs₁_def : s₁ = T_bar / 8 := rfl
  have hs₁_pos : 0 < s₁ := by positivity
  set q : ℝ := 1 / (2 * lam₀)
  set p : ℝ := 2 * q * (n : ℝ) * Lam₀ + q
  have hq_pos : 0 < q := by positivity
  have hp_pos : 0 < p := by positivity
  set θ₀ : ℝ := 1 / (16 * √(n : ℝ))
  have hθ₀_pos : 0 < θ₀ := by
    have : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
    positivity
  set c₀ : ℝ := ((9 / 8) * T_bar) ^ (-p) * Real.exp (-q / ((9 / 8) * T_bar))
  have hc₀_pos : 0 < c₀ := mul_pos (Real.rpow_pos_of_pos (by positivity) (-p)) (Real.exp_pos _)
  obtain ⟨τ₀, hτ₀_pos, hτ₀_le, h2τ₀_mono, h2τ₀_c₀⟩ :=
    exists_small_rpow_neg_mul_exp hp_pos (by positivity : 0 < q * θ₀ ^ 2) hc₀_pos
      (by positivity : 0 < s₁ / 2)
  have hτ₀_le_s₁ : τ₀ ≤ s₁ := hτ₀_le.trans (by linarith)
  set A₀ : ℝ := 2 / c₀
  have hA₀_pos : 0 < A₀ := by positivity
  set C_bar : ℝ := A₀ * (15 / (8 * τ₀)) * τ₀ ^ (-p)
  have hC_bar_pos : 0 < C_bar := mul_pos (by positivity) (Real.rpow_pos_of_pos hτ₀_pos (-p))
  set M : ℝ := max 2 (A₀ * τ₀ ^ (-p))
  have hM_gt : 1 < M := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  set ω : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set C_abp : ℝ := (4 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n /
    (ω * ((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam₀ ^ n)
  have hC_abp_pos : 0 < C_abp := by positivity
  set c_vol : ℝ := 1 / (2 * C_abp * (2 : ℝ) ^ n * C_bar ^ (n + 1))
  have hc_vol_pos : 0 < c_vol := by positivity
  set K_F : ℝ := C_abp * (2 : ℝ) ^ n * (ω * T_bar)
  have hK_F_pos : 0 < K_F := by positivity
  set ε_F : ℝ := min 1 (1 / (2 * K_F))
  have hε_F_pos : 0 < ε_F := lt_min zero_lt_one (by positivity)
  refine ⟨M, c_vol, ε_F, hM_gt, hc_vol_pos, hε_F_pos, ?_⟩
  intro u a b F₀ y_star t_star hF₀_nn hF₀_le hu_c2 hu_nn ha_symm ha_low ha_hi hb_bd hpde
    hy_star ht_star hu_star
  let φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
    A₀ * quinticRamp (s / τ₀) * (gaussBarrier p q τ₀ y s - c₀)
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ φ y s - u y s
  have ht_pos : 0 < t_star := hs₁_pos.trans_le ht_star.1
  have hT_le_qp : (9 / 8) * T_bar ≤ q / p := by
    have hqp : q / p = 1 / (2 * (n : ℝ) * Lam₀ + 1) := by
      simp only [p]
      have hne : 2 * (n : ℝ) * Lam₀ + 1 ≠ 0 := by positivity
      have hqne : q ≠ 0 := hq_pos.ne'
      field_simp
    rw [hqp]
    have hden : 0 < 8 * (n : ℝ) * Lam₀ + 4 := by positivity
    have hrew : (9 / 8) * T_bar = (9 / 32) * (1 / (2 * (n : ℝ) * Lam₀ + 1)) := by
      simp only [T_bar, parabolicBarrierHeight_eq]
      field_simp
      ring
    rw [hrew]
    have hpos : 0 < 1 / (2 * (n : ℝ) * Lam₀ + 1) := by positivity
    linarith
  have hT_le_one : (9 / 8) * T_bar ≤ 1 := by
    have hden : 4 ≤ 8 * (n : ℝ) * Lam₀ + 4 := by
      have : 0 ≤ 8 * (n : ℝ) * Lam₀ := by positivity
      linarith
    have hTle : T_bar ≤ 1 / 4 := by
      simp only [T_bar, parabolicBarrierHeight_eq]
      exact one_div_le_one_div_of_le (by norm_num) hden
    linarith
  have hφ_c2 : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star,
      ContDiffAt ℝ 2 (uncurry φ) z := fun z hz ↦ by
    have hχ : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ quinticRamp (w.2 / τ₀)) z :=
      contDiff_quinticRamp.contDiffAt.comp z (contDiffAt_snd.div_const τ₀)
    have hh : ContDiffAt ℝ 2 (uncurry (gaussBarrier p q τ₀)) z :=
      contDiffAt_gaussBarrier (by linarith [hz.2.1])
    exact (contDiffAt_const.mul hχ).mul (hh.sub contDiffAt_const)
  have hv_c2 : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star,
      ContDiffAt ℝ 2 (uncurry v) z := fun z hz ↦ (hφ_c2 z hz).sub (hu_c2 z hz)
  have hv_bot : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, v y 0 ≤ 0 := fun y hy ↦ by
    have h0 : φ y 0 = 0 := by simp [φ, quinticRamp_zero]
    have hu0 : 0 ≤ u y 0 := hu_nn (y, 0) ⟨hy, le_rfl, ht_pos.le⟩
    simp only [v, h0]; linarith
  have hv_lat : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ s ∈ Icc 0 t_star, v y s ≤ 0 := by
    intro y hy s hs
    have hnorm : ‖y‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hy
    have hσ_pos : 0 < s + τ₀ := by linarith [hs.1]
    have hσ_le : s + τ₀ ≤ (9 / 8) * T_bar := by linarith [hs.2, ht_star.2, hτ₀_le_s₁, hs₁_def]
    have hh_le : gaussBarrier p q τ₀ y s ≤ c₀ := by
      unfold gaussBarrier
      rw [hnorm, one_pow, mul_one]
      exact rpow_neg_mul_exp_mono hp_pos hσ_pos hσ_le hT_le_qp
    have hφ_le : φ y s ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hA₀_pos.le (quinticRamp_bounds _).1) (by linarith)
    have hu0 : 0 ≤ u y s := hu_nn (y, s) ⟨sphere_subset_closedBall hy, hs⟩
    simp only [v]; linarith
  have hv_star : 1 ≤ v y_star t_star := by
    have hχ1 : quinticRamp (t_star / τ₀) = 1 :=
      quinticRamp_eq_one_of_one_le ((one_le_div hτ₀_pos).2 (hτ₀_le_s₁.trans ht_star.1))
    have hy_norm : ‖y_star‖ ≤ 1 / 4 := by
      have h := Metric.mem_ball.1 hy_star
      rw [dist_zero_right] at h
      exact h.le
    have hσ_lo : s₁ ≤ t_star + τ₀ := by linarith [ht_star.1]
    have hσ_hi : t_star + τ₀ ≤ (9 / 8) * T_bar := by linarith [ht_star.2, hτ₀_le_s₁, hs₁_def]
    have hh_ge : 2 * c₀ ≤ gaussBarrier p q τ₀ y_star t_star := by
      have hrpow : ((9 / 8) * T_bar) ^ (-p) ≤ (t_star + τ₀) ^ (-p) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) p)
          (Real.rpow_le_rpow (by positivity) hσ_hi hp_pos.le)
      have hexp_arg : -q / (2 * T_bar) ≤ -q * ‖y_star‖ ^ 2 / (t_star + τ₀) := by
        have hsq : ‖y_star‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg y_star]
        have h1 : q * ‖y_star‖ ^ 2 / (t_star + τ₀) ≤ q * (1 / 16) / s₁ :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq hq_pos.le) hs₁_pos hσ_lo
        have h2 : q * (1 / 16) / s₁ = q / (2 * T_bar) := by
          rw [hs₁_def]; field_simp [hT_pos.ne']; ring
        have h3 : -q * ‖y_star‖ ^ 2 / (t_star + τ₀) = -(q * ‖y_star‖ ^ 2 / (t_star + τ₀)) := by
          ring
        have h4 : -q / (2 * T_bar) = -(q / (2 * T_bar)) := by ring
        rw [h3, h4]
        linarith
      have hge1 : ((9 / 8) * T_bar) ^ (-p) * Real.exp (-q / (2 * T_bar)) ≤
          gaussBarrier p q τ₀ y_star t_star := by
        unfold gaussBarrier
        exact mul_le_mul hrpow (Real.exp_le_exp.2 hexp_arg) (Real.exp_pos _).le
          (Real.rpow_pos_of_pos (by positivity) (-p)).le
      have hqT : 4 ≤ q / T_bar := by
        have hrew : q / T_bar = (8 * (n : ℝ) * Lam₀ + 4) / (2 * lam₀) := by
          simp only [q, T_bar, parabolicBarrierHeight_eq]
          field_simp [hlam.ne']
        rw [hrew, le_div_iff₀ (by positivity)]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
        nlinarith
      have hexp_gap : 1 ≤ -q / (2 * T_bar) - (-q / ((9 / 8) * T_bar)) := by
        have hrew : -q / (2 * T_bar) - (-q / ((9 / 8) * T_bar)) = (7 / 18) * (q / T_bar) := by
          field_simp [hT_pos.ne']; ring
        rw [hrew]; linarith
      have h2exp : (2 : ℝ) ≤ Real.exp (-q / (2 * T_bar) - (-q / ((9 / 8) * T_bar))) := by
        have h := Real.add_one_le_exp (1 : ℝ)
        exact (by linarith : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.2 hexp_gap)
      have hmul := mul_le_mul_of_nonneg_left h2exp hc₀_pos.le
      have hsimp : c₀ * Real.exp (-q / (2 * T_bar) - (-q / ((9 / 8) * T_bar))) =
          ((9 / 8) * T_bar) ^ (-p) * Real.exp (-q / (2 * T_bar)) := by
        simp only [c₀, mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [hsimp] at hmul
      linarith
    have hφ_ge : 2 ≤ φ y_star t_star := by
      simp only [φ, hχ1, mul_one]
      have h1 : A₀ * c₀ = 2 := by simp only [A₀]; field_simp [hc₀_pos.ne']
      nlinarith
    simp only [v]; linarith
  -- Step 4: Pointwise PDE bound `ℒ v ≤ f_v` on `Γ⁺ ∩ {v > 0}`.
  let S₀ : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    ball (0 : EuclideanSpace ℝ (Fin n)) θ₀ ×ˢ Ioo 0 τ₀
  let f_v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
    S₀.indicator (fun _ ↦ C_bar) (y, s) + F₀
  have hv_pde : ∀ z ∈ parabolicUpperContactSet v 0 1 0 t_star ∩ {z | 0 < v z.1 z.2},
      deriv (v z.1) z.2 -
        (∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ v y z.2) z.1 i j) -
        ⟪b z.1 z.2, gradient (fun y ↦ v y z.2) z.1⟫ ≤ f_v z.1 z.2 := by
    intro z hz
    have hm := mem_parabolicUpperContactSet.1 hz.1
    have hzQ : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioc 0 t_star := ⟨hm.1, hm.2.1⟩
    have hzCl : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star :=
      ⟨ball_subset_closedBall hzQ.1, Ioc_subset_Icc_self hzQ.2⟩
    have hφ_z := hφ_c2 z hzCl
    have hu_z := hu_c2 z hzCl
    have hdt_v : deriv (v z.1) z.2 = deriv (φ z.1) z.2 - deriv (u z.1) z.2 := by
      have h1 : DifferentiableAt ℝ (φ z.1) z.2 := by
        have h := (hφ_z.differentiableAt (by decide)).comp z.2
          ((differentiableAt_const (𝕜 := ℝ) z.1).prodMk (differentiableAt_id (𝕜 := ℝ)))
        exact h
      have h2 : DifferentiableAt ℝ (u z.1) z.2 := by
        have h := (hu_z.differentiableAt (by decide)).comp z.2
          ((differentiableAt_const (𝕜 := ℝ) z.1).prodMk (differentiableAt_id (𝕜 := ℝ)))
        exact h
      exact (h1.hasDerivAt.sub h2.hasDerivAt).deriv
    have hgrad_v : gradient (fun y ↦ v y z.2) z.1 =
        gradient (fun y ↦ φ y z.2) z.1 - gradient (fun y ↦ u y z.2) z.1 := by
      have h1 : DifferentiableAt ℝ (fun y ↦ φ y z.2) z.1 := by
        have h := (hφ_z.differentiableAt (by decide)).comp z.1
          ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (𝕜 := ℝ) z.2))
        exact h
      have h2 : DifferentiableAt ℝ (fun y ↦ u y z.2) z.1 := by
        have h := (hu_z.differentiableAt (by decide)).comp z.1
          ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (𝕜 := ℝ) z.2))
        exact h
      rw [gradient, gradient, gradient, show (fun y ↦ v y z.2) =
        (fun y ↦ φ y z.2) - (fun y ↦ u y z.2) from rfl, fderiv_sub h1 h2, map_sub]
    have hhess_v : ∀ i j : Fin n, hessianMatrix (fun y ↦ v y z.2) z.1 i j =
        hessianMatrix (fun y ↦ φ y z.2) z.1 i j - hessianMatrix (fun y ↦ u y z.2) z.1 i j := by
      intro i j
      have h1 : ContDiffAt ℝ 2 (fun y ↦ φ y z.2) z.1 := by
        have h := hφ_z.comp z.1 (contDiffAt_id.prodMk (contDiffAt_const (c := z.2)))
        exact h
      have h2 : ContDiffAt ℝ 2 (fun y ↦ u y z.2) z.1 := by
        have h := hu_z.comp z.1 (contDiffAt_id.prodMk (contDiffAt_const (c := z.2)))
        exact h
      have h2' : ContDiffAt ℝ 2 (-(fun y ↦ u y z.2)) z.1 := h2.neg
      have hM : hessianMatrix (fun y ↦ v y z.2) z.1 =
          hessianMatrix (fun y ↦ φ y z.2) z.1 - hessianMatrix (fun y ↦ u y z.2) z.1 := by
        have heq : (fun y ↦ v y z.2) = (fun y ↦ φ y z.2) + -(fun y ↦ u y z.2) := by
          ext y; simp [v, sub_eq_add_neg]
        rw [heq, hessianMatrix_add h1 h2', hessianMatrix_neg, sub_eq_add_neg]
      rw [hM]
      rfl
    rw [hdt_v, hgrad_v, inner_sub_right]
    have hsum : ∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ v y z.2) z.1 i j =
        (∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ φ y z.2) z.1 i j) -
        (∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ u y z.2) z.1 i j) := by
      simp_rw [hhess_v, mul_sub, Finset.sum_sub_distrib]
    rw [hsum]
    have hσ_le : z.2 + τ₀ ≤ 1 := by linarith [hzQ.2.2, ht_star.2, hτ₀_le_s₁, hs₁_def, hT_le_one]
    have h1 := barrier_pde_le hlam hLam hτ₀_pos hc₀_pos hθ₀_pos.le hA₀_pos rfl h2τ₀_mono h2τ₀_c₀
      hzQ.2.1 hσ_le (ha_low z hzQ) (ha_hi z hzQ)
      ((hb_bd z hzQ).trans (min_le_left _ _))
    have h2 := hpde z hzQ
    simp only [f_v]
    linarith
  -- Step 5: Apply `parabolic_abp_measure` to `v` on `B(0, 1) × [0, t_star]`.
  have hdrift_abp := barrier_abp_drift_le (n := n) hlam ht_pos
    (by linarith [ht_star.2, hT_le_one])
  have hy_in1 : y_star ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    have h := Metric.mem_ball.1 hy_star
    exact Metric.mem_ball.2 (h.trans (by norm_num))
  have habp := parabolic_abp_measure hn one_pos ht_pos hlam (parabolicMaxDrift_pos hlam).le
    hv_c2 hv_bot hv_lat hy_in1 ⟨ht_pos, le_rfl⟩ (zero_lt_one.trans_le hv_star)
    (fun z hz ↦ ha_symm z ⟨(mem_parabolicUpperContactSet.1 hz.1).1,
      (mem_parabolicUpperContactSet.1 hz.1).2.1⟩)
    (fun z hz ↦ ha_low z ⟨(mem_parabolicUpperContactSet.1 hz.1).1,
      (mem_parabolicUpperContactSet.1 hz.1).2.1⟩)
    (fun z hz ↦ hb_bd z ⟨(mem_parabolicUpperContactSet.1 hz.1).1,
      (mem_parabolicUpperContactSet.1 hz.1).2.1⟩)
    hv_pde hdrift_abp
  -- Step 6: Bound the RHS integral and absorb the `F₀` term `≤ 1 / 2`.
  set Γ₀ := parabolicUpperContactSet v 0 1 0 t_star ∩ {z | 0 < v z.1 z.2}
  set E_sub := (ball (0 : EuclideanSpace ℝ (Fin n)) θ₀ ×ˢ Ioo 0 s₁) ∩ {z | u z.1 z.2 < M}
  have hΓ₀_S₀_sub : Γ₀ ∩ S₀ ⊆ E_sub := by
    intro z ⟨⟨_, hvpos⟩, hzS⟩
    refine ⟨⟨hzS.1, hzS.2.1, hzS.2.2.trans_le hτ₀_le_s₁⟩, ?_⟩
    have hφ_le_M : φ z.1 z.2 ≤ M :=
      (barrier_phi_le_upper hp_pos hq_pos hτ₀_pos hc₀_pos hA₀_pos hzS.2.1).trans (le_max_right _ _)
    have hvpos' : 0 < φ z.1 z.2 - u z.1 z.2 := hvpos
    change u z.1 z.2 < M
    linarith
  have hint_le := barrier_rhs_lintegral_le ht_star.2 hC_bar_pos.le hF₀_nn
    (isOpen_ball.measurableSet.prod measurableSet_Ioo) hv_c2 hΓ₀_S₀_sub
  have habp' : ENNReal.ofReal (v y_star t_star ^ (n + 1)) ≤
      ENNReal.ofReal C_abp * ∫⁻ z in Γ₀, ENNReal.ofReal ((max (f_v z.1 z.2) 0) ^ (n + 1)) := by
    simpa only [one_pow, mul_one, C_abp, ω] using habp
  exact barrier_volume_from_abp hC_abp_pos hC_bar_pos hF₀_nn hω_pos hT_pos hv_star hF₀_le
    habp' hint_le

end TauCeti.PDE
