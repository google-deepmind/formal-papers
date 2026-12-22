module

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import Mathlib.Analysis.Distribution.TemperedDistribution

import PaperLib.Analysis.Fourier.HankelTransform
import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Hankel Decay and Outgoing Helmholtz Fundamental Solutions

Large-argument Sonin–Pólya decay and near-zero singularity and integrability estimates for
integer-order Weber–Bessel (`Real.besselYInt`) and cylindrical Hankel (`Complex.hankelH1Int`)
functions, together with the outgoing fundamental solutions of the Helmholtz operator `-Δ - 1` in
tempered distributions in dimensions `1` and `2` and nonvanishing witnesses.

## Main declarations

* **Decay & near-zero integrability**: `Real.exists_abs_besselYInt_le_rpow_neg_half`,
  `Real.exists_abs_besselYInt_zero_le_log`, `Real.tendsto_mul_deriv_besselYInt_zero_nhdsGT_zero`,
  `Complex.exists_norm_hankelH1Int_le_rpow_neg_half`,
  `Complex.tendsto_mul_hankelH1Int_zero_nhdsGT_zero`,
  `Complex.tendsto_mul_deriv_hankelH1Int_zero_nhdsGT_zero`,
  `Complex.integrableOn_hankelH1Int_zero_closedBall`,
  `Complex.exists_norm_integral_schwartz_mul_hankelH1Int_zero_le`,
  `Complex.integrable_schwartz_mul_hankelH1Int_zero`.
* **Helmholtz fundamental solutions**: `TemperedDistribution.helmholtzFundSol1D`,
  `TemperedDistribution.helmholtzFundSol1DTempered`,
  `TemperedDistribution.helmholtzFundSol1DFin1Tempered`,
  `TemperedDistribution.neg_laplacian_sub_helmholtzFundSol1DTempered`,
  `TemperedDistribution.neg_laplacian_sub_helmholtzFundSol1DFin1Tempered`,
  `TemperedDistribution.helmholtzFundSol2D`, `TemperedDistribution.helmholtzFundSol2DTempered`,
  `TemperedDistribution.exists_norm_helmholtzFundSol2D_le_rpow_neg_half`,
  `TemperedDistribution.neg_laplacian_sub_helmholtzFundSol2DTempered`.
* **Witnesses**: `TemperedDistribution.helmholtzFundSol1D_zero`,
  `TemperedDistribution.helmholtzFundSol2D_single_ne_zero`, `Real.exists_besselYInt_zero_ne_zero`.

## References

* Ashkan Javaherian, Ben Cox, *Ray-based inversion accounting for scattering for biomedical
  ultrasound computed tomography*, arXiv:2105.14098 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Real RealInnerProductSpace SchwartzMap

/-! ### Section 1: Sonin–Pólya Decay and Near-Zero Behavior of `besselYInt` and `hankelH1Int` -/

namespace Real

private lemma hasDerivAt_deriv_besselYInt_of_pos (n : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ deriv (besselYInt n) y) (deriv (deriv (besselYInt n)) x) x := by
  have hev := (eventually_gt_nhds hx).mono fun _ hy ↦ deriv_besselYInt_eq_sub_div n hy
  have hd := ((hasDerivAt_besselYInt_div (n - 1) hx).sub
    (hasDerivAt_besselYInt_div (n + 1) hx)).div_const 2 |>.congr_of_eventuallyEq hev
  simpa only [hd.deriv] using hd

private lemma continuousOn_deriv_besselYInt (n : ℤ) : ContinuousOn (deriv (besselYInt n)) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_deriv_besselYInt_of_pos n hx).continuousAt.continuousWithinAt

private lemma continuousOn_besselYInt (n : ℤ) : ContinuousOn (besselYInt n) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_besselYInt n hx).continuousAt.continuousWithinAt

private lemma liouville_ode_sqrt_mul_besselYInt (n : ℤ) {x : ℝ} (hx : 0 < x) :
    let u : ℝ → ℝ := fun y ↦ √y * besselYInt n y
    let u' : ℝ → ℝ := fun y ↦ 1 / (2 * √y) * besselYInt n y + √y * deriv (besselYInt n) y
    HasDerivAt u (u' x) x ∧
      HasDerivAt u' (-(1 - ((n : ℝ) ^ 2 - 1 / 4) / x ^ 2) * u x) x := by
  intro u u'
  have hs : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
  have hu := (hasDerivAt_sqrt hx.ne').mul (hasDerivAt_besselYInt n hx).differentiableAt.hasDerivAt
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y)) (-(1 / (4 * x * √x))) x := by
    have h := ((hasDerivAt_sqrt hx.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hs)
    refine (h.congr_of_eventuallyEq (.of_forall fun y ↦ one_div (2 * √y))).congr_deriv ?_
    field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; ring
  refine ⟨hu, ((hd_inv.mul (hasDerivAt_besselYInt n hx).differentiableAt.hasDerivAt).add
    ((hasDerivAt_sqrt hx.ne').mul (hasDerivAt_deriv_besselYInt_of_pos n hx))).congr_deriv ?_⟩
  have hode := sq_mul_deriv_deriv_besselYInt_add n hx
  dsimp only [u]; field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; linear_combination 8 * x * hode

/-- **Sonin–Pólya large-argument bound** for `Real.besselYInt`: for every integer order `n : ℤ`,
there exists `C > 0` such that `|Y_n(x)| ≤ C * x ^ (-1 / 2)` for all `1 ≤ x`. -/
theorem exists_abs_besselYInt_le_rpow_neg_half (n : ℤ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → |besselYInt n x| ≤ C * x ^ (-(1 / 2 : ℝ)) := by
  let a : ℝ := (n : ℝ) ^ 2 - 1 / 4
  let u : ℝ → ℝ := fun y ↦ √y * besselYInt n y
  let u' : ℝ → ℝ := fun y ↦ 1 / (2 * √y) * besselYInt n y + √y * deriv (besselYInt n) y
  let q : ℝ → ℝ := fun y ↦ 1 - a / y ^ 2
  have hu_cont : ContinuousOn u (Ioi 0) :=
    continuous_sqrt.continuousOn.mul (continuousOn_besselYInt n)
  have hu'_cont : ContinuousOn u' (Ioi 0) :=
    (ContinuousOn.div continuousOn_const (continuousOn_const.mul continuous_sqrt.continuousOn)
      (fun _ hy ↦ mul_ne_zero two_ne_zero (sqrt_pos.mpr hy).ne') |>.mul
      (continuousOn_besselYInt n)).add
      (continuous_sqrt.continuousOn.mul (continuousOn_deriv_besselYInt n))
  have hq_deriv : ∀ {y : ℝ}, 0 < y → HasDerivAt q (2 * a / y ^ 3) y := fun {y} hy ↦ by
    have hd := (((hasDerivAt_pow 2 y).inv (pow_ne_zero 2 hy.ne')).const_mul a).congr_of_eventuallyEq
      (.of_forall fun t ↦ div_eq_mul_inv a (t ^ 2)) |>.const_sub 1
    refine hd.congr_deriv ?_; field_simp [hy.ne']; ring
  have finish : ∀ C > 0, (∀ x : ℝ, 1 ≤ x → |u x| ≤ C) →
      ∃ C' > 0, ∀ x : ℝ, 1 ≤ x → |besselYInt n x| ≤ C' * x ^ (-(1 / 2 : ℝ)) :=
    fun C hC hu_bd ↦ ⟨C, hC, fun x hx1 ↦ by
      have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      rw [rpow_neg hx.le, ← sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀' (sqrt_pos.mpr hx)]
      simpa [u, abs_mul, abs_of_nonneg (sqrt_nonneg x)] using hu_bd x hx1⟩
  by_cases ha : a ≤ 0
  · let E₁ : ℝ → ℝ := fun y ↦ q y * (u y) ^ 2 + (u' y) ^ 2
    have hE₁_deriv : ∀ y ∈ Ici (1 : ℝ), HasDerivAt E₁ ((2 * a / y ^ 3) * (u y) ^ 2) y :=
      fun y hy ↦ by
        have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
        have hode := liouville_ode_sqrt_mul_besselYInt n hy0
        have hd_u : HasDerivAt (fun t ↦ (u t) ^ 2) (2 * u y * u' y) y := by
          convert (hode.1.pow 2) using 1; dsimp [u, u']; ring
        have hd_u' : HasDerivAt (fun t ↦ (u' t) ^ 2) (2 * u' y * (-q y * u y)) y := by
          convert (hode.2.pow 2) using 1; dsimp [q, u, u', a]; ring
        exact (((hq_deriv hy0).mul hd_u).add hd_u').congr_deriv (by ring)
    have hE₁_anti : AntitoneOn E₁ (Ici 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
        (((continuousOn_const.sub (continuousOn_const.div (by fun_prop)
          fun _ hy ↦ pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hy).ne')).mul
          ((hu_cont.mono fun _ hy ↦ lt_of_lt_of_le zero_lt_one hy).pow 2)).add
          ((hu'_cont.mono fun _ hy ↦ lt_of_lt_of_le zero_lt_one hy).pow 2))
        (fun y hy ↦ (hE₁_deriv y (interior_subset hy)).hasDerivWithinAt)
        (fun y hy ↦ mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (pow_nonneg (lt_of_lt_of_le zero_lt_one (interior_subset hy)).le _)) (sq_nonneg _))
    refine finish (√(max (E₁ 1) 1)) (sqrt_pos.mpr (lt_max_of_lt_right zero_lt_one)) fun x hx1 ↦ ?_
    have hq_ge : 1 ≤ q x := by dsimp [q]; linarith [div_nonpos_of_nonpos_of_nonneg ha (sq_nonneg x)]
    have hsq_le : (u x) ^ 2 ≤ (√(max (E₁ 1) 1)) ^ 2 := by
      rw [sq_sqrt (le_trans zero_le_one (le_max_right _ _))]
      exact (((le_mul_of_one_le_left (sq_nonneg _) hq_ge).trans
        (le_add_of_nonneg_right (sq_nonneg _))).trans
        (hE₁_anti (mem_Ici.mpr le_rfl) hx1 hx1)).trans (le_max_left _ _)
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (sqrt_nonneg _))
  · push Not at ha
    let x₀ : ℝ := max 1 (√(2 * a))
    have hx₀_ge1 : 1 ≤ x₀ := le_max_left _ _
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀_ge1
    have hq_ge_half : ∀ {y : ℝ}, x₀ ≤ y → 1 / 2 ≤ q y := fun {y} hy ↦ by
      have hsq : 2 * a ≤ y ^ 2 := (sq_sqrt (by linarith)).symm.le.trans
        (sq_le_sq' (by linarith [sqrt_nonneg (2 * a)]) ((le_max_right _ _).trans hy))
      have hdiv : a / y ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos (hx₀_pos.trans_le hy))]; linarith
      dsimp [q]; linarith
    let E₂ : ℝ → ℝ := fun y ↦ (u y) ^ 2 + (u' y) ^ 2 / q y
    have hE₂_deriv : ∀ y ∈ Ici x₀,
        HasDerivAt E₂ (-((u' y) ^ 2 * (2 * a / y ^ 3) / (q y) ^ 2)) y := fun y hy ↦ by
      have hy0 : 0 < y := hx₀_pos.trans_le hy
      have hqy : 0 < q y := lt_of_lt_of_le (by norm_num) (hq_ge_half hy)
      have hode := liouville_ode_sqrt_mul_besselYInt n hy0
      have hd_u : HasDerivAt (fun t ↦ (u t) ^ 2) (2 * u y * u' y) y := by
        convert (hode.1.pow 2) using 1; dsimp [u, u']; ring
      have hd_u'2 : HasDerivAt (fun t ↦ (u' t) ^ 2) (2 * u' y * (-q y * u y)) y := by
        convert (hode.2.pow 2) using 1; dsimp [q, u, u', a]; ring
      refine (hd_u.add (hd_u'2.div (hq_deriv hy0) hqy.ne')).congr_deriv ?_
      field_simp [hqy.ne']; ring
    have hE₂_anti : AntitoneOn E₂ (Ici x₀) := by
      have hq_cont : ContinuousOn q (Ici x₀) := continuousOn_const.sub (continuousOn_const.div
        (by fun_prop) fun y hy ↦ pow_ne_zero 2 (hx₀_pos.trans_le (mem_Ici.mp hy)).ne')
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici x₀)
        (((hu_cont.mono fun _ hy ↦ hx₀_pos.trans_le hy).pow 2).add
          (((hu'_cont.mono fun _ hy ↦ hx₀_pos.trans_le hy).pow 2).div hq_cont
            fun _ hy ↦ (lt_of_lt_of_le (by norm_num) (hq_ge_half hy)).ne'))
        (fun y hy ↦ (hE₂_deriv y (interior_subset hy)).hasDerivWithinAt) fun y hy ↦ by
          have hy0 : 0 < y := hx₀_pos.trans_le (interior_subset hy)
          have hqy : 0 < q y := lt_of_lt_of_le (by norm_num) (hq_ge_half (interior_subset hy))
          exact neg_nonpos.mpr (by positivity)
    obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn
      (⟨1, left_mem_Icc.mpr hx₀_ge1⟩ : (Icc (1 : ℝ) x₀).Nonempty)
      ((hu_cont.mono fun _ (hy : _ ∈ Icc 1 x₀) ↦ lt_of_lt_of_le zero_lt_one hy.1).abs)
    let C₂ : ℝ := √(max (E₂ x₀) 1)
    refine finish (max (max (|u xm|) 1) C₂) (lt_max_of_lt_left (lt_max_of_lt_right zero_lt_one))
      fun x hx1 ↦ ?_
    by_cases hxx₀ : x ≤ x₀
    · exact (hxm ⟨hx1, hxx₀⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    · push Not at hxx₀
      have hqx : 0 < q x := lt_of_lt_of_le (by norm_num) (hq_ge_half hxx₀.le)
      have hsq_le : (u x) ^ 2 ≤ C₂ ^ 2 := by
        rw [sq_sqrt (le_trans zero_le_one (le_max_right _ _))]
        exact ((le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hqx.le)).trans
          (hE₂_anti (mem_Ici.mpr le_rfl) hxx₀.le hxx₀.le)).trans (le_max_left _ _)
      exact (abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (sqrt_nonneg _))).trans (le_max_right _ _)

/-- Small-argument logarithmic upper bound for `Real.besselYInt 0` on `(0, 1]`. -/
theorem exists_abs_besselYInt_zero_le_log :
    ∃ C > 0, ∀ r : ℝ, 0 < r → r ≤ 1 → |besselYInt 0 r| ≤ C * (1 + |Real.log r|) := by
  obtain ⟨δ, hδ, hδ_bd⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp tendsto_besselYInt_zero_sub_log 1 zero_lt_one
  let δ₀ : ℝ := min δ 1
  have hδ₀ : 0 < δ₀ := lt_min hδ zero_lt_one
  obtain ⟨rm, _, hrm⟩ := isCompact_Icc.exists_isMaxOn
    (⟨δ₀, left_mem_Icc.mpr (min_le_right _ _)⟩ : (Icc δ₀ 1).Nonempty)
    ((continuousOn_besselYInt 0).mono fun r (hr : r ∈ Icc δ₀ 1) ↦ hδ₀.trans_le hr.1).abs
  let M₀ : ℝ := |besselYInt 0 rm| + 1 + 2 / π * (|Real.log 2| + |eulerMascheroniConstant|)
  let C : ℝ := max M₀ (2 / π)
  refine ⟨C, lt_max_of_lt_left (by positivity), fun r hr0 hr1 ↦ ?_⟩
  by_cases hrδ : r < δ₀
  · have hdist : |besselYInt 0 r - 2 / π * (Real.log (r / 2) + eulerMascheroniConstant)| < 1 := by
      simpa [Real.dist_eq, sub_zero] using hδ_bd hr0
        (by simpa [Real.dist_eq, sub_zero, abs_of_pos hr0] using hrδ.trans_le (min_le_left _ _))
    have hlog : |Real.log (r / 2)| ≤ |Real.log r| + |Real.log 2| := by
      rw [Real.log_div hr0.ne' two_ne_zero]; exact abs_sub _ _
    have h1 := (abs_sub_abs_le_abs_sub (besselYInt 0 r)
      (2 / π * (Real.log (r / 2) + eulerMascheroniConstant))).trans hdist.le
    have h2 : |2 / π * (Real.log (r / 2) + eulerMascheroniConstant)| ≤
        2 / π * (|Real.log r| + |Real.log 2| + |eulerMascheroniConstant|) := by
      rw [abs_mul, abs_of_pos (div_pos two_pos pi_pos)]
      gcongr; exact (abs_add_le _ _).trans (by gcongr)
    have hle1 : M₀ + 2 / π * |Real.log r| ≤ C * (1 + |Real.log r|) := by
      rw [mul_add, mul_one]
      exact add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    linarith [abs_nonneg (besselYInt 0 rm)]
  · push Not at hrδ
    have hbd : |besselYInt 0 r| ≤ M₀ := (hrm ⟨hrδ, hr1⟩).trans <| by
      dsimp [M₀]; have : 0 ≤ 2 / π * (|Real.log 2| + |eulerMascheroniConstant|) := by positivity
      linarith
    exact hbd.trans ((le_max_left _ _).trans (le_mul_of_one_le_right
      (le_trans (by positivity) (le_max_left _ _)) (le_add_of_nonneg_right (abs_nonneg _))))

/-- Small-argument derivative limit for `Real.besselYInt 0`:
`r * deriv (Real.besselYInt 0) r → 2 / π` as `r → 0⁺`. -/
theorem tendsto_mul_deriv_besselYInt_zero_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ r * deriv (besselYInt 0) r) (𝓝[>] 0) (𝓝 (2 / π)) := by
  refine ((tendsto_pow_mul_besselYInt_natCast (m := 1) le_rfl).neg.congr'
    (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)).trans_eq (by simp [neg_div])
  rw [deriv_besselYInt_zero hr, pow_one, Nat.cast_one]; ring

end Real

namespace Complex

/-- **Sonin–Pólya large-argument bound** for `Complex.hankelH1Int`: for every integer order
`n : ℤ`, there exists `C > 0` such that `‖H_n^{(1)}(x)‖ ≤ C * x ^ (-1 / 2)` for all `1 ≤ x`. -/
theorem exists_norm_hankelH1Int_le_rpow_neg_half (n : ℤ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → ‖hankelH1Int n x‖ ≤ C * x ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨CJ, hCJ, hJ⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (n : ℝ)
  obtain ⟨CY, hCY, hY⟩ := Real.exists_abs_besselYInt_le_rpow_neg_half n
  refine ⟨CJ + CY, add_pos hCJ hCY, fun x hx ↦ ?_⟩
  rw [hankelH1Int_def]
  calc ‖(Real.besselJ (n : ℝ) x : ℂ) + I * (Real.besselYInt n x : ℂ)‖
      ≤ ‖(Real.besselJ (n : ℝ) x : ℂ)‖ + ‖I * (Real.besselYInt n x : ℂ)‖ := norm_add_le _ _
    _ = |Real.besselJ (n : ℝ) x| + |Real.besselYInt n x| := by simp [norm_real, Real.norm_eq_abs]
    _ ≤ (CJ + CY) * x ^ (-(1 / 2 : ℝ)) := by linear_combination add_le_add (hJ x hx) (hY x hx)

/-- Small-argument limit `r * hankelH1Int 0 r → 0` as `r → 0⁺`. -/
theorem tendsto_mul_hankelH1Int_zero_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * hankelH1Int 0 r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := Real.exists_abs_besselYInt_zero_le_log
  refine squeeze_zero_norm' (a := fun r : ℝ ↦ (1 + C) * r + C * (r * |Real.log r|)) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hankelH1Int_def]
    have hJ : |Real.besselJ ((0 : ℤ) : ℝ) r| ≤ 1 := by simpa using Real.abs_besselJ_int_le_one 0 r
    have htri := ((norm_add_le ((Real.besselJ ((0 : ℤ) : ℝ) r : ℂ))
      (I * (Real.besselYInt 0 r : ℂ))).trans (by simp [norm_real, Real.norm_eq_abs])).trans
      (add_le_add hJ (hC r hr0 hr1.le))
    exact (mul_le_mul_of_nonneg_left htri hr0.le).trans (le_of_eq (by ring))
  · have hlog_abs : Tendsto (fun r : ℝ ↦ r * |Real.log r|) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ ↦ |Real.log r * r ^ (1 : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).abs
      exact h0.congr' (by
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        simp [abs_mul, abs_of_pos hr, mul_comm])
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (1 + C)).add
      (hlog_abs.const_mul C)

/-- Small-argument derivative limit `(r : ℂ) * deriv (hankelH1Int 0) r → 2 * I / π` as `r → 0⁺`. -/
theorem tendsto_mul_deriv_hankelH1Int_zero_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * deriv (hankelH1Int 0) r) (𝓝[>] 0) (𝓝 (2 * I / π)) := by
  have hev : (fun r : ℝ ↦ (r : ℂ) * deriv (hankelH1Int 0) r) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ ((r * deriv (Real.besselJ 0) r : ℝ) : ℂ) +
        I * ((r * deriv (Real.besselYInt 0) r : ℝ) : ℂ) :=
    eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ by
      dsimp only; rw [deriv_hankelH1Int_eq_add 0 hr, Int.cast_zero]; push_cast; ring
  rw [tendsto_congr' hev]
  have hc : Continuous (fun r : ℝ ↦ r * deriv (Real.besselJ 0) r) := by
    rw [show (fun r : ℝ ↦ r * deriv (Real.besselJ 0) r) =
        fun r : ℝ ↦ r * -Real.besselJ ((1 : ℤ) : ℝ) r from funext fun r ↦ by
      rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) from Int.cast_zero.symm, Real.deriv_besselJ_int_eq_sub_div,
        Int.cast_zero, zero_sub, zero_add, show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num,
        Real.besselJ_neg_int 1]; push_cast; ring]
    exact continuous_id.mul (Real.continuous_besselJ_int 1).neg
  have hJ : Tendsto (fun r : ℝ ↦ r * deriv (Real.besselJ 0) r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hJc : Tendsto (fun r : ℝ ↦ ((r * deriv (Real.besselJ 0) r : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hJ).congr' (.of_forall fun _ ↦ rfl)
  have hYc : Tendsto (fun r : ℝ ↦ I * ((r * deriv (Real.besselYInt 0) r : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (I * ((2 / π : ℝ) : ℂ))) :=
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      Real.tendsto_mul_deriv_besselYInt_zero_nhdsGT_zero).const_mul I).congr'
      (.of_forall fun _ ↦ rfl)
  simpa [mul_comm I (2 : ℂ), mul_div_assoc'] using hJc.add hYc

private lemma exists_radial_bound_hankelH1Int_zero :
    ∃ M > 0, ∀ r : ℝ, 0 < r → r * ‖hankelH1Int 0 r‖ ≤ M * (1 + r) := by
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    tendsto_mul_hankelH1Int_zero_nhdsGT_zero 1 zero_lt_one
  let δ₀ : ℝ := min δ 1
  have hδ₀ : 0 < δ₀ := lt_min hδ zero_lt_one
  obtain ⟨rm, _, hrm⟩ := isCompact_Icc.exists_isMaxOn
    (⟨δ₀, left_mem_Icc.mpr (min_le_right _ _)⟩ : (Icc δ₀ 1).Nonempty)
    (continuousOn_id.mul fun r (hr : r ∈ Icc δ₀ 1) ↦
      (contDiffAt_hankelH1Int 0 (hδ₀.trans_le hr.1)).continuousAt.norm.continuousWithinAt)
  obtain ⟨C₁, hC₁, hbd1⟩ := exists_norm_hankelH1Int_le_rpow_neg_half 0
  let M : ℝ := max (max 1 (rm * ‖hankelH1Int 0 rm‖)) C₁
  have hM : 0 < M := lt_max_of_lt_left (lt_max_of_lt_left zero_lt_one)
  refine ⟨M, hM, fun r hr ↦ ?_⟩
  by_cases hr1 : r ≤ 1
  · have hmul_le : r * ‖hankelH1Int 0 r‖ ≤ M := by
      by_cases hrδ : r < δ₀
      · have h1 : r * ‖hankelH1Int 0 r‖ < 1 := by
          simpa [dist_zero_right, Real.dist_eq, sub_zero, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.le] using hδ_bd hr (by
              simpa [Real.dist_eq, sub_zero, abs_of_pos hr] using hrδ.trans_le (min_le_left _ _))
        exact h1.le.trans ((le_max_left _ _).trans (le_max_left _ _))
      · push Not at hrδ; exact (hrm ⟨hrδ, hr1⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact hmul_le.trans (le_mul_of_one_le_right hM.le (by linarith))
  · push Not at hr1
    have hnorm : ‖hankelH1Int 0 r‖ ≤ M := (hbd1 r hr1.le).trans
      ((mul_le_of_le_one_right hC₁.le
        (Real.rpow_le_one_of_one_le_of_nonpos hr1.le (by norm_num))).trans (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_left hnorm hr.le).trans
      (by rw [mul_comm r M]; exact mul_le_mul_of_nonneg_left (by linarith) hM.le)

private lemma measurable_hankelH1Int_norm :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ hankelH1Int 0 ‖x‖) :=
  measurable_of_continuousOn_compl_singleton (0 : EuclideanSpace ℝ (Fin 2)) fun x hx ↦
    ((contDiffAt_hankelH1Int 0 (norm_pos_iff.mpr hx)).continuousAt.comp
      (continuous_norm.continuousAt (x := x))).continuousWithinAt

/-- Local integrability of `x ↦ Complex.hankelH1Int 0 ‖x‖` on every closed ball
`Metric.closedBall 0 R` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrableOn_hankelH1Int_zero_closedBall (R : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ hankelH1Int 0 ‖x‖)
      (Metric.closedBall 0 R) := by
  by_cases hR : R ≤ 0
  · have hvol : volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) = 0 :=
      measure_mono_null (fun x hx ↦ mem_singleton_iff.mpr (norm_eq_zero.mp
        (le_antisymm ((mem_closedBall_zero_iff.mp hx).trans hR) (norm_nonneg _))))
        (measure_singleton 0)
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hvol]; exact integrable_zero_measure
  push Not at hR
  rw [← integrable_indicator_iff measurableSet_closedBall,
    integrable_polar_euclideanFinTwo_iff
      (f := (closedBall 0 R).indicator fun x ↦ hankelH1Int 0 ‖x‖)]
  obtain ⟨M, hM, hbd⟩ := exists_radial_bound_hankelH1Int_zero
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 • (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        (fun x ↦ hankelH1Int 0 ‖x‖) (polarVec2D p.1 p.2))
      (volume.restrict (Ioi 0 ×ˢ Ioo (-π) π)) :=
    (continuous_fst.measurable.smul ((measurable_hankelH1Int_norm.indicator
      measurableSet_closedBall).comp measurable_polarVec2D)).aestronglyMeasurable
  have hmeas_dom : volume (Ioc (0 : ℝ) R ×ˢ Ioo (-π) π) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioo_lt_top
  refine (((integrableOn_const (C := M * (1 + R)) (hs := hmeas_dom.ne)).integrable_indicator
    (measurableSet_Ioc.prod measurableSet_Ioo)).restrict).mono' hm ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p ⟨hp1, hp2⟩
  rw [norm_smul, Real.norm_of_nonneg hp1.le]
  by_cases hpR : p.1 ≤ R
  · have hmem : polarVec2D p.1 p.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
      simpa [mem_closedBall_zero_iff, norm_polarVec2D_of_nonneg hp1.le] using hpR
    rw [indicator_of_mem hmem, norm_polarVec2D_of_nonneg hp1.le,
      indicator_of_mem (s := Ioc 0 R ×ˢ Ioo (-π) π) ⟨⟨hp1, hpR⟩, hp2⟩]
    exact (hbd p.1 hp1).trans (mul_le_mul_of_nonneg_left (by linarith) hM.le)
  · have hnot : polarVec2D p.1 p.2 ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
      simpa [mem_closedBall_zero_iff, norm_polarVec2D_of_nonneg hp1.le] using hpR
    rw [indicator_of_notMem hnot, norm_zero, mul_zero]
    exact indicator_nonneg (fun _ _ ↦ by positivity) _

private lemma integrableOn_inv_one_add_sq_Ioi :
    IntegrableOn (fun r : ℝ ↦ (1 + r) ^ (-2 : ℝ)) (Ioi (0 : ℝ)) volume := by
  have hbot : ContinuousWithinAt (fun r : ℝ ↦ -(1 + r)⁻¹) (Ici (0 : ℝ)) 0 :=
    ((continuousAt_id.const_add (1 : ℝ)).inv₀ (by norm_num)).neg.continuousWithinAt
  have hderiv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(1 + t)⁻¹) ((1 + r) ^ (-2 : ℝ)) r := fun r (hr : 0 < r) ↦ by
    have h1 : 0 < 1 + r := by linarith
    refine (((hasDerivAt_id' r).const_add 1).inv h1.ne').neg.congr_deriv ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1.le, Real.rpow_natCast]; ring
  have htop : Tendsto (fun r : ℝ ↦ -(1 + r)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)).neg
  exact integrableOn_Ioi_deriv_of_nonneg hbot hderiv
    (fun r hr ↦ Real.rpow_nonneg (by linarith [mem_Ioi.mp hr]) _) htop

/-- Global integrability of `x ↦ φ x * Complex.hankelH1Int 0 ‖x‖` for every 2D Schwartz
function `φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)`, together with an explicit seminorm bound. -/
theorem exists_norm_integral_schwartz_mul_hankelH1Int_zero_le :
    ∃ C > 0, ∀ φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ x * hankelH1Int 0 ‖x‖) ∧
        ‖∫ x : EuclideanSpace ℝ (Fin 2), φ x * hankelH1Int 0 ‖x‖‖ ≤
          C * (SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ 3 0 φ) := by
  obtain ⟨M, hM, hbd⟩ := exists_radial_bound_hankelH1Int_zero
  let I : ℝ := ∫ r in Ioi (0 : ℝ), (1 + r) ^ (-2 : ℝ)
  have hI_nonneg : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun r hr ↦
    Real.rpow_nonneg (by linarith [mem_Ioi.mp hr]) _
  refine ⟨8 * π * M * (I + 1), by positivity, fun φ ↦ ?_⟩
  let S : ℝ := SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ 3 0 φ
  have hS : 0 ≤ S := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hφ_bd : ∀ r : ℝ, 0 < r → ∀ θ : ℝ, ‖φ (polarVec2D r θ)‖ ≤ 4 * S * (1 + r) ^ (-3 : ℝ) :=
    fun r hr θ ↦ by
      have h0 : ‖φ (polarVec2D r θ)‖ ≤ SchwartzMap.seminorm ℂ 0 0 φ := by
        simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 φ (polarVec2D r θ)
      have h3 : r ^ 3 * ‖φ (polarVec2D r θ)‖ ≤ SchwartzMap.seminorm ℂ 3 0 φ := by
        simpa [norm_iteratedFDeriv_zero, norm_polarVec2D_of_nonneg hr.le] using
          SchwartzMap.le_seminorm ℂ 3 0 φ (polarVec2D r θ)
      have h1r : 0 < 1 + r := by linarith
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1r.le, Real.rpow_natCast,
        ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1r 3), mul_comm]
      exact (mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg (r - 1)] : (1 + r) ^ 3 ≤ 4 * (1 + r ^ 3))
        (norm_nonneg _)).trans (by dsimp [S]; linarith)
  have hdom : IntegrableOn (fun p : ℝ × ℝ ↦ (4 * M * S) * (1 + p.1) ^ (-2 : ℝ))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume := by
    have hmul := (integrableOn_inv_one_add_sq_Ioi.const_mul (4 * M * S)).mul_prod
      (integrableOn_const (μ := volume) (s := Ioo (-π) π) (C := (1 : ℝ))
        (hs := measure_Ioo_lt_top.ne))
    change Integrable _ _; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hmul
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 • (φ (polarVec2D p.1 p.2) * hankelH1Int 0 ‖polarVec2D p.1 p.2‖))
      (volume.restrict (Ioi 0 ×ˢ Ioo (-π) π)) :=
    (measurable_fst.smul ((φ.continuous.measurable.comp measurable_polarVec2D).mul
      (measurable_hankelH1Int_norm.comp measurable_polarVec2D))).aestronglyMeasurable
  have hpt : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ‖p.1 • (φ (polarVec2D p.1 p.2) * hankelH1Int 0 ‖polarVec2D p.1 p.2‖)‖ ≤
        (4 * M * S) * (1 + p.1) ^ (-2 : ℝ) := fun p ⟨(hp1 : 0 < p.1), _⟩ ↦ by
    have h1r : 0 < 1 + p.1 := by linarith
    rw [norm_smul, Real.norm_of_nonneg hp1.le, norm_mul, norm_polarVec2D_of_nonneg hp1.le]
    calc p.1 * (‖φ (polarVec2D p.1 p.2)‖ * ‖hankelH1Int 0 p.1‖)
        = (p.1 * ‖hankelH1Int 0 p.1‖) * ‖φ (polarVec2D p.1 p.2)‖ := by ring
      _ ≤ (M * (1 + p.1)) * (4 * S * (1 + p.1) ^ (-3 : ℝ)) :=
          mul_le_mul (hbd p.1 hp1) (hφ_bd p.1 hp1 p.2) (norm_nonneg _) (by positivity)
      _ = (4 * M * S) * ((1 + p.1) ^ (1 : ℝ) * (1 + p.1) ^ (-3 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = (4 * M * S) * (1 + p.1) ^ (-2 : ℝ) := by rw [← Real.rpow_add h1r]; norm_num
  have hint_polar : IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 • (φ (polarVec2D p.1 p.2) * hankelH1Int 0 ‖polarVec2D p.1 p.2‖))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume :=
    hdom.mono' hm ((ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)).mono hpt)
  have hint := integrable_polar_euclideanFinTwo_iff
    (f := fun x ↦ φ x * hankelH1Int 0 ‖x‖) |>.mpr hint_polar
  refine ⟨hint, ?_⟩
  have hnorm_le : ‖∫ x : EuclideanSpace ℝ (Fin 2), φ x * hankelH1Int 0 ‖x‖‖ ≤
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (4 * M * S) * (1 + p.1) ^ (-2 : ℝ) :=
    calc ‖∫ x : EuclideanSpace ℝ (Fin 2), φ x * hankelH1Int 0 ‖x‖‖
        ≤ ∫ x : EuclideanSpace ℝ (Fin 2), ‖φ x * hankelH1Int 0 ‖x‖‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ r in Ioi (0 : ℝ), r • ∫ θ in (-π)..π,
            ‖φ (polarVec2D r θ) * hankelH1Int 0 ‖polarVec2D r θ‖‖ :=
          integral_eq_polar_euclideanFinTwo hint.norm
      _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
            ‖p.1 • (φ (polarVec2D p.1 p.2) * hankelH1Int 0 ‖polarVec2D p.1 p.2‖)‖ := by
          rw [Measure.volume_eq_prod, setIntegral_prod _ hint_polar.norm]
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          simp only [smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
            intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
            ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (mem_Ioi.mp hr).le]
      _ ≤ ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (4 * M * S) * (1 + p.1) ^ (-2 : ℝ) :=
          setIntegral_mono_on hint_polar.norm hdom (measurableSet_Ioi.prod measurableSet_Ioo) hpt
  have hprod_eval : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (4 * M * S) * (1 + p.1) ^ (-2 : ℝ) =
      8 * π * M * I * S := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ hdom]
    simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
      Real.volume_Ioo, sub_neg_eq_add, ENNReal.toReal_ofReal (by positivity : 0 ≤ π + π)]
    rw [show (∫ x in Ioi (0 : ℝ), (π + π) * ((4 * M * S) * (1 + x) ^ (-2 : ℝ))) =
        (π + π) * (4 * M * S) * ∫ x in Ioi (0 : ℝ), (1 + x) ^ (-2 : ℝ) by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring]
    dsimp [I]; ring
  rw [hprod_eval] at hnorm_le
  change _ ≤ 8 * π * M * (I + 1) * S
  exact hnorm_le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hS)

/-- For every 2D Schwartz function `φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)`, the product
`x ↦ φ x * Complex.hankelH1Int 0 ‖x‖` is Lebesgue integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_schwartz_mul_hankelH1Int_zero (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ x * hankelH1Int 0 ‖x‖) :=
  (exists_norm_integral_schwartz_mul_hankelH1Int_zero_le.choose_spec.2 φ).1

end Complex

/-! ### Section 2: 1D and 2D Outgoing Helmholtz Fundamental Solutions in Tempered Distributions -/

namespace TemperedDistribution

/-! #### 2A. One-dimensional fundamental solution `(i / 2) e^{i |x|}` -/

/-- One-dimensional outgoing Helmholtz fundamental solution `Φ₁(x) = (i / 2) exp(i |x|)` solving
`(-Δ - 1) Φ₁ = δ₀` in `𝓢'(ℝ, ℂ)`. -/
@[expose] def helmholtzFundSol1D (x : ℝ) : ℂ := (Complex.I / 2) * Complex.exp (Complex.I * |x|)

/-- Definitional unfolding of `helmholtzFundSol1D`. -/
lemma helmholtzFundSol1D_def (x : ℝ) :
    helmholtzFundSol1D x = (Complex.I / 2) * Complex.exp (Complex.I * |x|) := rfl

/-- Evenness of `helmholtzFundSol1D`. -/
@[simp, grind =]
theorem helmholtzFundSol1D_neg (x : ℝ) : helmholtzFundSol1D (-x) = helmholtzFundSol1D x := by
  simp [helmholtzFundSol1D, abs_neg]

/-- Constant modulus `‖helmholtzFundSol1D x‖ = 1 / 2`. -/
@[simp, grind =]
theorem norm_helmholtzFundSol1D (x : ℝ) : ‖helmholtzFundSol1D x‖ = 1 / 2 := by
  rw [helmholtzFundSol1D_def, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat,
    show Complex.I * ((|x| : ℝ) : ℂ) = ((|x| : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Continuity of `helmholtzFundSol1D` on `ℝ`. -/
@[fun_prop]
theorem continuous_helmholtzFundSol1D : Continuous helmholtzFundSol1D :=
  continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_abs)))

/-- Integrability of `x ↦ φ x * helmholtzFundSol1D x` for every 1D Schwartz function `φ`. -/
theorem integrable_schwartz_mul_helmholtzFundSol1D (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ φ x * helmholtzFundSol1D x) := by
  refine (φ.integrable.norm.const_mul (1 / 2 : ℝ)).mono'
    (φ.continuous.aestronglyMeasurable.mul continuous_helmholtzFundSol1D.aestronglyMeasurable) ?_
  filter_upwards with x; rw [norm_mul, norm_helmholtzFundSol1D, mul_comm]

private def helmholtzFundSol1DCLM : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace
    (fun φ : 𝓢(ℝ, ℂ) ↦ ∫ x : ℝ, φ x * helmholtzFundSol1D x)
    (fun φ ψ ↦ by
      simp_rw [add_apply, add_mul]
      exact integral_add (integrable_schwartz_mul_helmholtzFundSol1D φ)
        (integrable_schwartz_mul_helmholtzFundSol1D ψ))
    (fun c φ ↦ by simp_rw [smul_apply, smul_eq_mul, mul_assoc]; exact integral_const_mul c _)
    ⟨{(0, 0), (2, 0)}, π, Real.pi_pos.le, fun φ ↦ by
      let S : ℝ := (({(0, 0), (2, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ
      have h0 : ∀ x, ‖φ x‖ ≤ S := fun x ↦ by
        have h := SchwartzMap.le_seminorm ℂ 0 0 φ x
        rw [norm_iteratedFDeriv_zero, pow_zero, one_mul] at h
        exact h.trans (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
          (Finset.mem_insert_self (0, 0) {(2, 0)})) φ)
      have h2 : ∀ x, x ^ 2 * ‖φ x‖ ≤ S := fun x ↦ by
        have h := SchwartzMap.le_seminorm ℂ 2 0 φ x
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at h
        exact h.trans (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self (2, 0)))) φ)
      have hint_inv : Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) := by
        simpa [add_comm] using integrable_inv_one_add_sq
      calc ‖∫ x : ℝ, φ x * helmholtzFundSol1D x‖
          ≤ ∫ x : ℝ, ‖φ x * helmholtzFundSol1D x‖ := norm_integral_le_integral_norm _
        _ = ∫ x : ℝ, (1 / 2 : ℝ) * ‖φ x‖ := integral_congr_ae (.of_forall fun x ↦ by
            dsimp only; rw [norm_mul, norm_helmholtzFundSol1D, mul_comm])
        _ ≤ ∫ x : ℝ, S * (1 + x ^ 2)⁻¹ :=
            integral_mono (φ.integrable.norm.const_mul _) (hint_inv.const_mul S) fun x ↦ by
              rw [mul_comm S, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < 1 + x ^ 2)]
              linarith [h0 x, h2 x]
        _ = π * S := by
            rw [integral_const_mul, show ∫ x : ℝ, (1 + x ^ 2)⁻¹ = π by
              simpa [add_comm] using integral_univ_inv_one_add_sq, mul_comm]⟩

/-- One-dimensional outgoing Helmholtz fundamental solution as a tempered distribution in
`𝓢'(ℝ, ℂ)`. -/
def helmholtzFundSol1DTempered : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ helmholtzFundSol1DCLM

/-- Evaluation of `helmholtzFundSol1DTempered` on a 1D Schwartz test function. -/
@[simp, grind =]
theorem helmholtzFundSol1DTempered_apply (φ : 𝓢(ℝ, ℂ)) :
    helmholtzFundSol1DTempered φ = ∫ x : ℝ, φ x * helmholtzFundSol1D x := by
  rfl

private lemma integral_Ioi_helmholtz1D (φ : 𝓢(ℝ, ℂ)) :
    ∫ x in Ioi (0 : ℝ), (-Δ (φ : ℝ → ℂ) x - φ x) * ((Complex.I / 2) * Complex.exp (Complex.I * x)) =
      deriv (φ : ℝ → ℂ) 0 * (Complex.I / 2) + (1 / 2 : ℂ) * φ 0 := by
  let F : ℝ → ℂ := fun x ↦ (Complex.I / 2) * Complex.exp (Complex.I * x)
  let F' : ℝ → ℂ := fun x ↦ -(1 / 2 : ℂ) * Complex.exp (Complex.I * x)
  let H : ℝ → ℂ := fun x ↦ -deriv (φ : ℝ → ℂ) x * F x + φ x * F' x
  have hmul : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I x := fun x ↦ by
    simpa using ((hasDerivAt_id' x).ofReal_comp).const_mul Complex.I
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x ↦ by
    refine (((Complex.hasDerivAt_exp (Complex.I * (x : ℂ))).scomp x (hmul x)).const_mul
      (Complex.I / 2)).congr_deriv ?_
    dsimp only [F', smul_eq_mul]; ring_nf; rw [Complex.I_sq]; ring
  have hF'_deriv : ∀ x : ℝ, HasDerivAt F' (-F x) x := fun x ↦ by
    refine (((Complex.hasDerivAt_exp (Complex.I * (x : ℂ))).scomp x (hmul x)).const_mul
      (-(1 / 2 : ℂ))).congr_deriv ?_
    dsimp only [F, smul_eq_mul]; ring
  have hφ_smooth : ContDiff ℝ ∞ (φ : ℝ → ℂ) := φ.smooth ⊤
  have hH_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H ((-Δ (φ : ℝ → ℂ) x - φ x) * F x) x := fun x _ ↦ by
    have hd1 := (hφ_smooth.differentiable (by simp) x).hasDerivAt
    have hd2 :=
      ((ContDiff.deriv' (n := ∞) (by simpa using hφ_smooth)).differentiable (by simp) x).hasDerivAt
    have hlap : Δ (φ : ℝ → ℂ) x = deriv (deriv (φ : ℝ → ℂ)) x := by
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
    refine ((hd2.neg.mul (hF_deriv x)).add (hd1.mul (hF'_deriv x))).congr_deriv ?_
    dsimp only [Pi.neg_apply, Pi.mul_apply]; rw [hlap]; ring
  have hFc : Continuous F := continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hF'c : Continuous F' := continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hH_cont : ContinuousWithinAt H (Ici (0 : ℝ)) 0 :=
    (((hφ_smooth.continuous_deriv (by simp)).neg.mul hFc).add
      (φ.continuous.mul hF'c)).continuousAt.continuousWithinAt
  have hF_norm : ∀ x : ℝ, ‖F x‖ = 1 / 2 := fun x ↦ by
    dsimp [F]; rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat,
      show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hint : IntegrableOn (fun x : ℝ ↦ (-Δ (φ : ℝ → ℂ) x - φ x) * F x) (Ioi (0 : ℝ)) := by
    let ψ : 𝓢(ℝ, ℂ) := -Δ φ - φ
    rw [show (fun x : ℝ ↦ (-Δ (φ : ℝ → ℂ) x - φ x) * F x) = fun x ↦ ψ x * F x from
      funext fun x ↦ by simp [ψ, SchwartzMap.laplacian_apply]]
    refine (ψ.integrable.norm.mul_const (1 / 2 : ℝ)).integrableOn.mono'
      (ψ.continuous.mul hFc).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _; rw [norm_mul, hF_norm x]
  have htop : Tendsto H atTop (𝓝 0) := by
    have hφ_lim : Tendsto (φ : ℝ → ℂ) atTop (𝓝 0) :=
      φ.tendsto_cocompact.mono_left atTop_le_cocompact
    have hd1_lim : Tendsto (deriv (φ : ℝ → ℂ)) atTop (𝓝 0) := by
      rw [← show (SchwartzMap.derivCLM ℂ ℂ φ : ℝ → ℂ) = deriv (φ : ℝ → ℂ) from
        funext fun x ↦ by simp [SchwartzMap.derivCLM_apply]]
      exact (SchwartzMap.derivCLM ℂ ℂ φ).tendsto_cocompact.mono_left atTop_le_cocompact
    have hF'_norm : ∀ x : ℝ, ‖F' x‖ = 1 / 2 := fun x ↦ by
      dsimp [F']; rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat,
        show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    refine squeeze_zero_norm (fun x ↦ ?_)
      (by simpa using ((hd1_lim.norm.add hφ_lim.norm).const_mul (1 / 2 : ℝ)))
    calc ‖H x‖ ≤ ‖-deriv (φ : ℝ → ℂ) x * F x‖ + ‖φ x * F' x‖ := norm_add_le _ _
      _ = 2⁻¹ * (‖deriv (φ : ℝ → ℂ) x‖ + ‖φ x‖) := by
          rw [norm_mul, norm_neg, hF_norm x, norm_mul, hF'_norm x]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hH_cont hH_deriv hint htop]
  dsimp only [H, F, F']
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; ring

/-- **1D Helmholtz distributional PDE**: `(-Δ - 1) Φ₁ = δ₀` in `𝓢'(ℝ, ℂ)`. -/
theorem neg_laplacian_sub_helmholtzFundSol1DTempered :
    -Δ helmholtzFundSol1DTempered - helmholtzFundSol1DTempered = TemperedDistribution.delta 0 := by
  ext φ
  have h1 := integrable_schwartz_mul_helmholtzFundSol1D (Δ φ)
  have h2 := integrable_schwartz_mul_helmholtzFundSol1D φ
  have h1' : Integrable (fun x : ℝ ↦ -(Δ (φ : ℝ → ℂ) x * helmholtzFundSol1D x)) :=
    h1.neg.congr (.of_forall fun x ↦ by simp [SchwartzMap.laplacian_apply])
  have h_eval : (-Δ helmholtzFundSol1DTempered - helmholtzFundSol1DTempered) φ =
      ∫ x : ℝ, (-Δ (φ : ℝ → ℂ) x - φ x) * helmholtzFundSol1D x := by
    simp only [sub_apply, neg_apply, laplacian_apply_apply, helmholtzFundSol1DTempered_apply,
      SchwartzMap.laplacian_apply]
    rw [← integral_neg, ← integral_sub (by simpa using h1') h2]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  rw [h_eval, TemperedDistribution.delta_apply]
  have hint : Integrable (fun x : ℝ ↦ (-Δ (φ : ℝ → ℂ) x - φ x) * helmholtzFundSol1D x) :=
    (h1'.sub h2).congr (.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
  have hsplit : ∫ x : ℝ, (-Δ (φ : ℝ → ℂ) x - φ x) * helmholtzFundSol1D x =
      (∫ x in Iio (0 : ℝ), (-Δ (φ : ℝ → ℂ) x - φ x) * helmholtzFundSol1D x) +
        ∫ x in Ioi (0 : ℝ), (-Δ (φ : ℝ → ℂ) x - φ x) * helmholtzFundSol1D x := by
    have hsplit' := integral_add_compl (s := Iio (0 : ℝ)) measurableSet_Iio hint
    rw [compl_Iio, integral_Ici_eq_integral_Ioi] at hsplit'
    exact hsplit'.symm
  have hpos : ∫ x in Ioi (0 : ℝ), (-Δ (φ : ℝ → ℂ) x - φ x) * helmholtzFundSol1D x =
      deriv (φ : ℝ → ℂ) 0 * (Complex.I / 2) + (1 / 2 : ℂ) * φ 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [helmholtzFundSol1D_def, abs_of_pos (mem_Ioi.mp hx)], integral_Ioi_helmholtz1D φ]
  let φ_neg : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) φ
  have hneg : ∫ x in Iio (0 : ℝ), (-Δ (φ : ℝ → ℂ) x - φ x) * helmholtzFundSol1D x =
      -deriv (φ : ℝ → ℂ) 0 * (Complex.I / 2) + (1 / 2 : ℂ) * φ 0 := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x ↦ (-Δ (φ : ℝ → ℂ) x - φ x) * helmholtzFundSol1D x) (Iio (0 : ℝ))
    simp only [show Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) by ext x; simp] at hcomp
    have hcongr : ∫ x in Ioi (0 : ℝ), (-Δ (φ : ℝ → ℂ) (-x) - φ (-x)) * helmholtzFundSol1D (-x) =
        ∫ x in Ioi (0 : ℝ), (-Δ (φ_neg : ℝ → ℂ) x - φ_neg x) *
          ((Complex.I / 2) * Complex.exp (Complex.I * x)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hlap_neg : Δ (φ_neg : ℝ → ℂ) x = Δ (φ : ℝ → ℂ) (-x) := by
        rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real,
          InnerProductSpace.laplacian_eq_iteratedDeriv_real]
        change iteratedDeriv 2 (fun y ↦ φ (-y)) x = _; simp [iteratedDeriv_comp_neg]
      rw [helmholtzFundSol1D_neg, helmholtzFundSol1D_def, abs_of_pos (mem_Ioi.mp hx), hlap_neg]; rfl
    rw [← hcomp, hcongr, integral_Ioi_helmholtz1D φ_neg]
    have hd_neg : deriv (φ_neg : ℝ → ℂ) 0 = -deriv (φ : ℝ → ℂ) 0 := by
      have hd := (((φ.smooth 1).differentiable (by simp) (-0 : ℝ)).hasDerivAt.scomp (0 : ℝ)
        (hasDerivAt_neg 0)).deriv
      rw [show (φ_neg : ℝ → ℂ) = (φ : ℝ → ℂ) ∘ Neg.neg from rfl, hd, neg_zero, neg_one_smul]
    rw [hd_neg]; simp [φ_neg]
  rw [hsplit, hpos, hneg]; ring

private def finOneEquivRealLocal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single (0 : Fin 1) t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; fin_cases i; simp
  right_inv t := by simp
  norm_map' x := by change |x 0| = ‖x‖; simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- One-dimensional outgoing Helmholtz fundamental solution as a tempered distribution on
`EuclideanSpace ℝ (Fin 1)`. -/
def helmholtzFundSol1DFin1Tempered : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ
    (helmholtzFundSol1DCLM.comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        finOneEquivRealLocal.symm.toContinuousLinearEquiv))

/-- Evaluation of `helmholtzFundSol1DFin1Tempered` on a Schwartz test function on
`EuclideanSpace ℝ (Fin 1)`. -/
@[simp, grind =]
theorem helmholtzFundSol1DFin1Tempered_apply (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    helmholtzFundSol1DFin1Tempered φ =
      ∫ x : EuclideanSpace ℝ (Fin 1), φ x * helmholtzFundSol1D (x 0) := by
  have h1 : helmholtzFundSol1DFin1Tempered φ =
      ∫ t : ℝ, (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ x * helmholtzFundSol1D (x 0))
        (finOneEquivRealLocal.symm t) := by
    change ∫ t : ℝ, φ (EuclideanSpace.single 0 t) * helmholtzFundSol1D t = _
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    change φ (EuclideanSpace.single 0 t) * helmholtzFundSol1D t =
      φ (EuclideanSpace.single 0 t) * helmholtzFundSol1D (EuclideanSpace.single 0 t 0)
    simp
  rw [h1]
  exact finOneEquivRealLocal.symm.measurePreserving.integral_comp
    finOneEquivRealLocal.symm.toHomeomorph.measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ x * helmholtzFundSol1D (x 0))

/-- **1D Helmholtz distributional PDE on `EuclideanSpace ℝ (Fin 1)`**:
`(-Δ - 1) Φ₁ = δ₀` in `𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)`. -/
theorem neg_laplacian_sub_helmholtzFundSol1DFin1Tempered :
    -Δ helmholtzFundSol1DFin1Tempered - helmholtzFundSol1DFin1Tempered =
      TemperedDistribution.delta 0 := by
  ext φ
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := finOneEquivRealLocal.symm.toContinuousLinearMap
  let ψ : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ finOneEquivRealLocal.symm.toContinuousLinearEquiv φ
  have hlap_eq :
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        finOneEquivRealLocal.symm.toContinuousLinearEquiv (Δ φ)) = Δ ψ := by
    ext t
    simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, SchwartzMap.laplacian_apply,
      Function.comp_apply]
    have hcomp := congrArg (fun M ↦ M (fun _ : Fin 2 ↦ (1 : ℝ)))
      (L.iteratedFDeriv_comp_right (φ.smooth 2) t (i := 2) le_rfl)
    have h1 : L 1 = EuclideanSpace.single (0 : Fin 1) 1 := by simp [L, finOneEquivRealLocal]
    have hfun : ![EuclideanSpace.single (0 : Fin 1) 1, EuclideanSpace.single (0 : Fin 1) 1] =
        fun _ : Fin 2 ↦ L 1 := by ext i; fin_cases i <;> simp [h1]
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
        (φ : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.basisFun (Fin 1) ℝ),
      InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_eq_iteratedFDeriv]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      EuclideanSpace.basisFun_apply, Finset.sum_singleton]
    rw [hfun]; exact hcomp.symm
  have h1d := congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ T ψ) neg_laplacian_sub_helmholtzFundSol1DTempered
  simp only [sub_apply, neg_apply, laplacian_apply_apply, TemperedDistribution.delta_apply] at h1d ⊢
  rw [← hlap_eq] at h1d
  have hψ0 : ψ 0 = φ 0 := by simp [ψ, finOneEquivRealLocal]
  rw [hψ0] at h1d; exact h1d

/-! #### 2B. Two-dimensional fundamental solution `(i / 4) H_0^{(1)}(‖x‖)` -/

/-- Two-dimensional outgoing Helmholtz fundamental solution `Φ₂(x) = (i / 4) H_0^{(1)}(‖x‖)` on
`EuclideanSpace ℝ (Fin 2)` solving `(-Δ - 1) Φ₂ = δ₀`. -/
@[expose] def helmholtzFundSol2D (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Complex.I / 4) * Complex.hankelH1Int 0 ‖x‖

/-- Definitional unfolding of `helmholtzFundSol2D`. -/
lemma helmholtzFundSol2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol2D x = (Complex.I / 4) * Complex.hankelH1Int 0 ‖x‖ := rfl

/-- Radial invariance of `helmholtzFundSol2D`. -/
theorem helmholtzFundSol2D_of_norm_eq {x y : EuclideanSpace ℝ (Fin 2)} (h : ‖x‖ = ‖y‖) :
    helmholtzFundSol2D x = helmholtzFundSol2D y := by simp [helmholtzFundSol2D_def, h]

/-- Large-argument decay `‖helmholtzFundSol2D x‖ ≤ C * ‖x‖ ^ (-1 / 2)` for `1 ≤ ‖x‖`. -/
theorem exists_norm_helmholtzFundSol2D_le_rpow_neg_half :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖x‖ →
      ‖helmholtzFundSol2D x‖ ≤ C * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  refine ⟨C₀ / 4, by positivity, fun x hx ↦ ?_⟩
  rw [helmholtzFundSol2D_def, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (hbd ‖x‖ hx) (by norm_num)).trans (le_of_eq (by ring))

/-- Integrability of `x ↦ φ x * helmholtzFundSol2D x` for every 2D Schwartz function `φ`. -/
theorem integrable_schwartz_mul_helmholtzFundSol2D (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ x * helmholtzFundSol2D x) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ x * helmholtzFundSol2D x) =
      fun x ↦ (Complex.I / 4) * (φ x * Complex.hankelH1Int 0 ‖x‖) from
    funext fun x ↦ by rw [helmholtzFundSol2D_def]; ring]
  exact (Complex.integrable_schwartz_mul_hankelH1Int_zero φ).const_mul _

private def helmholtzFundSol2DCLM : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) →L[ℂ] ℂ :=
  let hC := Complex.exists_norm_integral_schwartz_mul_hankelH1Int_zero_le
  SchwartzMap.mkCLMtoNormedSpace
    (fun φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) ↦
      ∫ x : EuclideanSpace ℝ (Fin 2), φ x * helmholtzFundSol2D x)
    (fun φ ψ ↦ by
      simp_rw [add_apply, add_mul]
      exact integral_add (integrable_schwartz_mul_helmholtzFundSol2D φ)
        (integrable_schwartz_mul_helmholtzFundSol2D ψ))
    (fun c φ ↦ by simp_rw [smul_apply, smul_eq_mul, mul_assoc]; exact integral_const_mul c _)
    ⟨{(0, 0), (3, 0)}, (1 / 2 : ℝ) * hC.choose, by linarith [hC.choose_spec.1], fun φ ↦ by
      have hbd := (hC.choose_spec.2 φ).2
      have heq : (∫ x : EuclideanSpace ℝ (Fin 2), φ x * helmholtzFundSol2D x) =
          (Complex.I / 4) * ∫ x : EuclideanSpace ℝ (Fin 2), φ x * Complex.hankelH1Int 0 ‖x‖ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [helmholtzFundSol2D_def]; ring)
      rw [heq, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
      let fam := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 2)) ℂ
      have hle0 : SchwartzMap.seminorm ℂ 0 0 φ ≤ (({(0, 0), (3, 0)} : Finset (ℕ × ℕ)).sup fam) φ :=
        Seminorm.le_def.mp (Finset.le_sup (f := fam) (Finset.mem_insert_self (0, 0) {(3, 0)})) φ
      have hle3 : SchwartzMap.seminorm ℂ 3 0 φ ≤ (({(0, 0), (3, 0)} : Finset (ℕ × ℕ)).sup fam) φ :=
        Seminorm.le_def.mp (Finset.le_sup (f := fam)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self (3, 0)))) φ
      calc (1 / 4 : ℝ) * ‖∫ x : EuclideanSpace ℝ (Fin 2), φ x * Complex.hankelH1Int 0 ‖x‖‖
          ≤ (1 / 4 : ℝ) * (hC.choose *
              (SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ 3 0 φ)) :=
            mul_le_mul_of_nonneg_left hbd (by norm_num)
        _ ≤ (1 / 4 : ℝ) * (hC.choose * (2 * (({(0, 0), (3, 0)} : Finset (ℕ × ℕ)).sup fam) φ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) hC.choose_spec.1.le) (by norm_num)
        _ = ((1 / 2 : ℝ) * hC.choose) * (({(0, 0), (3, 0)} : Finset (ℕ × ℕ)).sup fam) φ := by ring⟩

/-- Two-dimensional outgoing Helmholtz fundamental solution as a tempered distribution in
`𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)`. -/
def helmholtzFundSol2DTempered : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ helmholtzFundSol2DCLM

/-- Evaluation of `helmholtzFundSol2DTempered` on a 2D Schwartz test function. -/
@[simp, grind =]
theorem helmholtzFundSol2DTempered_apply (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    helmholtzFundSol2DTempered φ =
      ∫ x : EuclideanSpace ℝ (Fin 2), φ x * helmholtzFundSol2D x := by
  rfl

private lemma contDiff_polarVec2D :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ polarVec2D p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ polarVec2D p.1 p.2) =
      WithLp.toLp 2 ∘ fun p : ℝ × ℝ ↦ ![p.1 * Real.cos p.2, p.1 * Real.sin p.2] from
    funext fun p ↦ MeasureTheory.polarVec2D_def p.1 p.2]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]; intro i; fin_cases i <;> dsimp <;> fun_prop

private lemma hasDerivAt_intervalIntegral_of_contDiff {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (s : ℝ) :
    HasDerivAt (fun x ↦ ∫ θ in (0 : ℝ)..(2 * π), f (x, θ))
      (∫ θ in (0 : ℝ)..(2 * π), deriv (fun t ↦ f (t, θ)) s) s := by
  have hfd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun x θ ↦ f (x, θ)) (x₀ := s) (u := univ) univ_mem (a := 0) (b := 2 * π)
    (hf.of_le (by simp)).contDiffOn).hasDerivAt
  have hpi : (fun θ ↦ fderiv ℝ (fun t ↦ f (t, θ)) s) =
      fun θ ↦ (fderiv ℝ f (s, θ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
    ext θ
    have h1 : HasFDerivAt (fun t : ℝ ↦ (t, θ)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
      (hasFDerivAt_id s).prodMk (hasFDerivAt_const θ s)
    rw [show (fun t : ℝ ↦ f (t, θ)) = f ∘ fun t : ℝ ↦ (t, θ) from rfl,
      ((hf.differentiable (by simp) (s, θ)).hasFDerivAt.comp s h1).fderiv]
  have hc : Continuous (fun θ ↦ fderiv ℝ (fun t ↦ f (t, θ)) s) := by
    rw [hpi]
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℂ).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
      ((hf.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id))
  refine hfd.congr_deriv ?_
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable (μ := volume) _ _) 1]
  exact intervalIntegral.integral_congr fun θ _ ↦ by rw [fderiv_eq_smul_deriv, one_smul]

private lemma polar_laplacian_bilin_sum
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) (θ : ℝ) :
    B (polarVec2D 1 θ) (polarVec2D 1 θ) +
      B (polarVec2D 1 (θ + π / 2)) (polarVec2D 1 (θ + π / 2)) =
      B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hur : polarVec2D 1 θ = Real.cos θ • e₀ + Real.sin θ • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have huθ : polarVec2D 1 (θ + π / 2) = (-Real.sin θ) • e₀ + Real.cos θ • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [hur, huθ]
  simp only [map_add, map_smul, add_apply, smul_apply, Complex.real_smul, Complex.ofReal_neg]
  have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  linear_combination (B e₀ e₀ + B e₁ e₁) * hcs

private lemma laplacian_polarVec2D (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) {r : ℝ} (hr : r ≠ 0)
    (θ : ℝ) :
    Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) =
      deriv (fun s ↦ deriv (fun t ↦ φ (polarVec2D t θ)) s) r +
        (r : ℂ)⁻¹ * deriv (fun t ↦ φ (polarVec2D t θ)) r +
        ((r : ℂ) ^ 2)⁻¹ * deriv (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ) θ := by
  have hφ : ContDiff ℝ ∞ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) := φ.smooth ⊤
  let u_r : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ polarVec2D 1 τ
  let u_θ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ polarVec2D 1 (τ + π / 2)
  have hγ_r (t τ : ℝ) : HasDerivAt (fun s ↦ polarVec2D s τ) (u_r τ) t := by
    rw [show (fun s ↦ polarVec2D s τ) = fun s ↦ s • u_r τ from
      funext fun s ↦ by rw [MeasureTheory.smul_polarVec2D, mul_one]]
    simpa using (hasDerivAt_id' t).smul_const (u_r τ)
  have hγ_θ (s τ : ℝ) : HasDerivAt (fun α ↦ polarVec2D s α) (s • u_θ τ) τ := by
    have hpi : HasDerivAt (fun α ↦ ![s * Real.cos α, s * Real.sin α])
        ![s * (-Real.sin τ), s * Real.cos τ] τ := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact (Real.hasDerivAt_cos τ).const_mul s
      · exact (Real.hasDerivAt_sin τ).const_mul s
    refine ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt τ hpi).congr_of_eventuallyEq
      (.of_forall fun α ↦ by rw [Function.comp_apply, MeasureTheory.polarVec2D_def]; rfl)
      |>.congr_deriv ?_
    ext i; fin_cases i <;> simp [u_θ, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have hu_θ_deriv (τ : ℝ) : HasDerivAt u_θ (-u_r τ) τ := by
    have h1 : HasDerivAt (fun α ↦ polarVec2D 1 α) (u_θ (τ + π / 2)) (τ + π / 2) := by
      simpa [one_smul] using hγ_θ 1 (τ + π / 2)
    refine (h1.scomp τ ((hasDerivAt_id' τ).add_const (π / 2))).congr_deriv ?_
    ext i; fin_cases i <;> simp [u_θ, u_r, add_assoc]
  have hdf_diff : Differentiable ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)) :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h_dr1 : ∀ s : ℝ, deriv (fun t ↦ φ (polarVec2D t θ)) s =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D s θ) (u_r θ) := fun s ↦
    (((hφ.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s (hγ_r s θ)).deriv
  have h_dr2 : deriv (fun s ↦ deriv (fun t ↦ φ (polarVec2D t θ)) s) r =
      fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)) (polarVec2D r θ) (u_r θ) (u_r θ) := by
    rw [funext h_dr1]
    exact ((ContinuousLinearMap.apply ℝ ℂ (u_r θ)).hasFDerivAt.comp_hasDerivAt r
      ((hdf_diff (polarVec2D r θ)).hasFDerivAt.comp_hasDerivAt r (hγ_r r θ))).deriv
  have h_dθ1 : ∀ τ : ℝ, deriv (fun α ↦ φ (polarVec2D r α)) τ =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r τ) (r • u_θ τ) := fun τ ↦
    (((hφ.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt τ (hγ_θ r τ)).deriv
  have h_dθ2 : deriv (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ) θ =
      (r : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ))
        (polarVec2D r θ) (u_θ θ) (u_θ θ) -
      (r : ℂ) * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) (u_r θ) := by
    rw [show (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ) =
        fun τ ↦ (r : ℂ) * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
          (polarVec2D r τ) (u_θ τ) from funext fun τ ↦ by rw [h_dθ1 τ, map_smul, Complex.real_smul]]
    have hderiv := (((hdf_diff (polarVec2D r θ)).hasFDerivAt.comp_hasDerivAt θ
      (hγ_θ r θ)).clm_apply (hu_θ_deriv θ) |>.const_mul (r : ℂ)).deriv
    simp only [Function.comp_def, map_smul, map_neg, smul_apply, Complex.real_smul] at hderiv
    rw [hderiv]; ring
  have hlap_eq : Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) =
      fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)) (polarVec2D r θ)
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
      fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)) (polarVec2D r θ)
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp [Fin.sum_univ_two, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  rw [hlap_eq, ← polar_laplacian_bilin_sum
    (fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)) (polarVec2D r θ)) θ,
    h_dr2, h_dr1 r, h_dθ2]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  dsimp [u_r, u_θ]; field_simp [hrc]; ring

private lemma angular_average_laplacian (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) {r : ℝ} (hr : r ≠ 0) :
    let g : ℝ → ℂ := fun s ↦ ∫ θ in (0 : ℝ)..(2 * π), φ (polarVec2D s θ)
    ∫ θ in (0 : ℝ)..(2 * π), Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) =
      deriv (deriv g) r + (r : ℂ)⁻¹ * deriv g r := by
  intro g
  have hφ : ContDiff ℝ ∞ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) := φ.smooth ⊤
  have hcomp_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ φ (polarVec2D p.1 p.2)) :=
    hφ.comp contDiff_polarVec2D
  have hd1 (s : ℝ) := hasDerivAt_intervalIntegral_of_contDiff hcomp_smooth s
  dsimp only at hd1
  have hd1_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (polarVec2D t p.2)) p.1) := by
    have hpi : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (polarVec2D t p.2)) p.1) =
        fun p ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D p.1 p.2)
          (polarVec2D 1 p.2) := by
      ext ⟨s, θ⟩
      have hγ : HasDerivAt (fun t ↦ polarVec2D t θ) (polarVec2D 1 θ) s := by
        rw [show (fun t ↦ polarVec2D t θ) = fun t ↦ t • polarVec2D 1 θ from
          funext fun t ↦ by rw [MeasureTheory.smul_polarVec2D, mul_one]]
        simpa using (hasDerivAt_id' s).smul_const (polarVec2D 1 θ)
      exact ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hγ).deriv
    rw [hpi]
    exact ((hφ.fderiv_right (m := ∞) (by simp)).comp contDiff_polarVec2D).clm_apply
      (contDiff_polarVec2D.comp (contDiff_const.prodMk contDiff_snd))
  have hd2 : HasDerivAt (deriv g)
      (∫ θ in (0 : ℝ)..(2 * π), deriv (fun s ↦ deriv (fun t ↦ φ (polarVec2D t θ)) s) r) r := by
    rw [show deriv g = fun s ↦ ∫ θ in (0 : ℝ)..(2 * π), deriv (fun t ↦ φ (polarVec2D t θ)) s from
      funext fun s ↦ (hd1 s).deriv]
    simpa only using hasDerivAt_intervalIntegral_of_contDiff hd1_smooth r
  have hc_θ : ContDiff ℝ ∞ (fun τ ↦ φ (polarVec2D r τ)) :=
    hcomp_smooth.comp ((contDiff_const (c := r)).prodMk contDiff_id)
  have hd_θ2_cont : Continuous (fun θ ↦ deriv (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ) θ) :=
    (ContDiff.deriv' (n := ∞) (by simpa using hc_θ)).continuous_deriv (by simp)
  have hθ_int : ∫ θ in (0 : ℝ)..(2 * π),
      deriv (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ) θ = 0 := by
    have hper : Function.Periodic (fun τ ↦ φ (polarVec2D r τ)) (2 * π) := fun τ ↦ by
      simp [MeasureTheory.polarVec2D_add_two_pi]
    have hper' : Function.Periodic (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ) (2 * π) :=
      fun ψ ↦ by
        simpa [hper.funext] using (deriv_comp_add_const (fun τ ↦ φ (polarVec2D r τ)) (2 * π) ψ).symm
    have hd_θ : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ)
          (deriv (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ) θ) θ := fun θ _ ↦
      ((ContDiff.deriv' (n := ∞) (by simpa using hc_θ)).differentiable (by simp) θ).hasDerivAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_θ
      (hd_θ2_cont.intervalIntegrable (μ := volume) 0 (2 * π))]
    exact sub_eq_zero.mpr (by simpa using hper' 0)
  have hr2 : Continuous (fun θ ↦ deriv (fun s ↦ deriv (fun t ↦ φ (polarVec2D t θ)) s) r) := by
    have heq : (fun θ ↦ deriv (fun s ↦ deriv (fun t ↦ φ (polarVec2D t θ)) s) r) =
        fun θ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ deriv (fun t ↦ φ (polarVec2D t q.2)) q.1)
          (r, θ) (1, 0) := by
      ext θ
      have hd := ((hd1_smooth.differentiable (by simp) (r, θ)).hasFDerivAt).comp_hasDerivAt r
        ((hasDerivAt_id' r).prodMk (hasDerivAt_const r θ))
      rw [← hd.deriv]; rfl
    rw [heq]
    exact ((hd1_smooth.continuous_fderiv (by simp)).comp
      ((continuous_const (y := r)).prodMk continuous_id)).clm_apply continuous_const
  have hi1 := hr2.intervalIntegrable (μ := volume) 0 (2 * π)
  have hc_dr1 : Continuous (fun θ : ℝ ↦ deriv (fun t ↦ φ (polarVec2D t θ)) r) :=
    hd1_smooth.continuous.comp ((continuous_const (y := r)).prodMk continuous_id)
  have hi2 := (hc_dr1.const_mul ((r : ℂ)⁻¹)).intervalIntegrable (μ := volume) 0 (2 * π)
  have hi3 := (hd_θ2_cont.const_mul (((r : ℂ) ^ 2)⁻¹)).intervalIntegrable (μ := volume) 0 (2 * π)
  rw [intervalIntegral.integral_congr (fun θ _ ↦ laplacian_polarVec2D φ hr θ),
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hθ_int, mul_zero, add_zero, ← hd2.deriv, ← (hd1 r).deriv]

private lemma angular_average_decay (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    let g : ℝ → ℂ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * π), φ (polarVec2D r θ)
    ∃ C ≥ 0, ∀ r : ℝ, 0 ≤ r → r ^ 2 * ‖g r‖ ≤ C ∧ r ^ 2 * ‖deriv g r‖ ≤ C := by
  intro g
  have hcomp_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ φ (polarVec2D p.1 p.2)) :=
    (φ.smooth ⊤).comp contDiff_polarVec2D
  let Cφ : ℝ := SchwartzMap.seminorm ℂ 2 0 φ
  let Cdφ : ℝ := SchwartzMap.seminorm ℂ 2 1 φ
  refine ⟨2 * π * (Cφ + Cdφ), by positivity, fun r hr ↦ ?_⟩
  have h1 : r ^ 2 * ‖g r‖ ≤ 2 * π * Cφ := by
    have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun θ ↦ φ (polarVec2D r θ)) (by positivity : (0 : ℝ) ≤ 2 * π)
    have hc1 := ((φ.continuous.comp (continuous_polarVec2D_right r)).norm.const_mul
      (r ^ 2)).intervalIntegrable (μ := volume) 0 (2 * π)
    calc r ^ 2 * ‖g r‖ ≤ r ^ 2 * ∫ θ in (0 : ℝ)..(2 * π), ‖φ (polarVec2D r θ)‖ :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ∫ θ in (0 : ℝ)..(2 * π), r ^ 2 * ‖φ (polarVec2D r θ)‖ :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ _ in (0 : ℝ)..(2 * π), Cφ := intervalIntegral.integral_mono_on (by positivity)
          hc1 (intervalIntegrable_const (μ := volume)) fun θ _ ↦ by
            simpa [norm_iteratedFDeriv_zero, norm_polarVec2D_of_nonneg hr] using
              SchwartzMap.le_seminorm ℂ 2 0 φ (polarVec2D r θ)
      _ = 2 * π * Cφ := by simp [mul_comm]
  have h2 : r ^ 2 * ‖deriv g r‖ ≤ 2 * π * Cdφ := by
    have hd_eq : deriv g r = ∫ θ in (0 : ℝ)..(2 * π),
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) (polarVec2D 1 θ) := by
      have hhd := hasDerivAt_intervalIntegral_of_contDiff hcomp_smooth r
      dsimp only at hhd; rw [hhd.deriv]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hγ : HasDerivAt (fun t ↦ polarVec2D t θ) (polarVec2D 1 θ) r := by
        rw [show (fun t ↦ polarVec2D t θ) = fun t ↦ t • polarVec2D 1 θ from
          funext fun t ↦ by rw [MeasureTheory.smul_polarVec2D, mul_one]]
        simpa using (hasDerivAt_id' r).smul_const (polarVec2D 1 θ)
      exact (((φ.smooth ⊤).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hγ).deriv
    have hle : ‖deriv g r‖ ≤ ∫ θ in (0 : ℝ)..(2 * π),
        ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) (polarVec2D 1 θ)‖ :=
      hd_eq ▸ intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by positivity)
    have hc_int : Continuous (fun θ ↦ r ^ 2 * ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
        (polarVec2D r θ) (polarVec2D 1 θ)‖) :=
      continuous_const.mul (Continuous.norm ((((φ.smooth ⊤).continuous_fderiv (by simp)).comp
        (continuous_polarVec2D_right r)).clm_apply (continuous_polarVec2D.comp
          ((continuous_const (y := (1 : ℝ))).prodMk continuous_id))))
    calc r ^ 2 * ‖deriv g r‖ ≤ r ^ 2 * ∫ θ in (0 : ℝ)..(2 * π),
          ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) (polarVec2D 1 θ)‖ :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ∫ θ in (0 : ℝ)..(2 * π), r ^ 2 * ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
            (polarVec2D r θ) (polarVec2D 1 θ)‖ := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ _ in (0 : ℝ)..(2 * π), Cdφ := intervalIntegral.integral_mono_on (by positivity)
          (hc_int.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (μ := volume))
          fun θ _ ↦ by
            have hle_op : ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
                (polarVec2D r θ) (polarVec2D 1 θ)‖ ≤
                ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ)‖ := by
              simpa [norm_polarVec2D_of_nonneg zero_le_one] using
                (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ)).le_opNorm
                  (polarVec2D 1 θ)
            have hs := SchwartzMap.le_seminorm ℂ 2 1 φ (polarVec2D r θ)
            rw [norm_iteratedFDeriv_one, norm_polarVec2D_of_nonneg hr] at hs
            exact (mul_le_mul_of_nonneg_left hle_op (by positivity)).trans hs
      _ = 2 * π * Cdφ := by simp [mul_comm]
  exact ⟨h1.trans (by nlinarith [Real.pi_pos, apply_nonneg (SchwartzMap.seminorm ℂ 2 1) φ]),
    h2.trans (by nlinarith [Real.pi_pos, apply_nonneg (SchwartzMap.seminorm ℂ 2 0) φ])⟩

private lemma hasDerivAt_helmholtz2DRadialPrimitive (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {r : ℝ} (hr : 0 < r) :
    let g : ℝ → ℂ := fun s ↦ ∫ θ in (0 : ℝ)..(2 * π), φ (polarVec2D s θ)
    let H : ℝ → ℂ := Complex.hankelH1Int 0
    let ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := -Δ φ - φ
    HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * deriv g s * H s + (s : ℂ) * g s * deriv H s)
      ((r : ℂ) * (∫ θ in (0 : ℝ)..(2 * π), ψ (polarVec2D r θ)) * H r) r := by
  intro g H ψ
  have hg_smooth : ContDiff ℝ ∞ g :=
    ((φ.smooth ⊤).comp contDiff_polarVec2D).parametric_intervalIntegral
  have hH_smooth := Complex.contDiffAt_hankelH1Int 0 hr
  have hH1 : HasDerivAt H (deriv H r) r := (hH_smooth.differentiableAt (by simp)).hasDerivAt
  have hH2 : HasDerivAt (deriv H) (deriv (deriv H) r) r :=
    ((hH_smooth.derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero).hasDerivAt
  have hg1 : HasDerivAt g (deriv g r) r := (hg_smooth.differentiable (by simp) r).hasDerivAt
  have hg2 : HasDerivAt (deriv g) (deriv (deriv g) r) r :=
    ((ContDiff.deriv' (n := ∞) (by simpa using hg_smooth)).differentiable (by simp) r).hasDerivAt
  have hr_c : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r := (hasDerivAt_id' r).ofReal_comp
  have hA := ((hr_c.neg.mul hg2).mul hH1).congr_deriv (show _ =
    -((deriv g r + (r : ℂ) * deriv (deriv g) r) * H r) - (r : ℂ) * deriv g r * deriv H r by
    dsimp only [Pi.neg_apply, Pi.mul_apply]; ring)
  have hB := ((hr_c.mul hg1).mul hH2).congr_deriv (show _ =
    (g r + (r : ℂ) * deriv g r) * deriv H r + (r : ℂ) * g r * deriv (deriv H) r by
    dsimp only [Pi.mul_apply]; ring)
  refine (hA.add hB).congr_deriv ?_
  have hode := Complex.sq_mul_deriv_deriv_hankelH1Int_add 0 hr
  have hode' : deriv H r + (r : ℂ) * deriv (deriv H) r = -(r : ℂ) * H r := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')
    linear_combination hode
  have hψ_avg : ∫ θ in (0 : ℝ)..(2 * π), ψ (polarVec2D r θ) =
      -(deriv (deriv g) r + (r : ℂ)⁻¹ * deriv g r) - g r := by
    have hi1 : IntervalIntegrable
        (fun θ ↦ -Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ)) volume 0 (2 * π) :=
      (((Δ φ).continuous.neg.comp (continuous_polarVec2D_right r)).congr
        (fun θ ↦ by simp [SchwartzMap.laplacian_apply])).intervalIntegrable (μ := volume) _ _
    have hi2 : IntervalIntegrable (fun θ ↦ φ (polarVec2D r θ)) volume 0 (2 * π) :=
      (φ.continuous.comp (continuous_polarVec2D_right r)).intervalIntegrable (μ := volume) 0 (2 * π)
    have hcongr : ∫ θ in (0 : ℝ)..(2 * π), ψ (polarVec2D r θ) =
        ∫ θ in (0 : ℝ)..(2 * π),
          -Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) - φ (polarVec2D r θ) :=
      intervalIntegral.integral_congr fun θ _ ↦ by simp [ψ, SchwartzMap.laplacian_apply]
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_neg,
      angular_average_laplacian φ hr.ne']
  rw [hψ_avg]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  calc -((deriv g r + (r : ℂ) * deriv (deriv g) r) * H r) - (r : ℂ) * deriv g r * deriv H r +
        ((g r + (r : ℂ) * deriv g r) * deriv H r + (r : ℂ) * g r * deriv (deriv H) r)
      = (-(r : ℂ) * deriv (deriv g) r - deriv g r) * H r +
          g r * (deriv H r + (r : ℂ) * deriv (deriv H) r) := by ring
    _ = (r : ℂ) * (-(deriv (deriv g) r + (r : ℂ)⁻¹ * deriv g r) - g r) * H r := by
        rw [hode']; field_simp [hrc]; ring

/-- **2D Helmholtz distributional PDE**: `(-Δ - 1) Φ₂ = δ₀` in
`𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)`. -/
theorem neg_laplacian_sub_helmholtzFundSol2DTempered :
    -Δ helmholtzFundSol2DTempered - helmholtzFundSol2DTempered = TemperedDistribution.delta 0 := by
  ext φ
  have h_eval : (-Δ helmholtzFundSol2DTempered - helmholtzFundSol2DTempered) φ =
      (Complex.I / 4) * ∫ x : EuclideanSpace ℝ (Fin 2),
        (-Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x - φ x) * Complex.hankelH1Int 0 ‖x‖ := by
    simp only [sub_apply, neg_apply, laplacian_apply_apply, helmholtzFundSol2DTempered_apply]
    have h1 := integrable_schwartz_mul_helmholtzFundSol2D (Δ φ)
    have h2 := integrable_schwartz_mul_helmholtzFundSol2D φ
    rw [← integral_neg, ← integral_sub (by simpa using h1.neg) h2, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp [SchwartzMap.laplacian_apply, helmholtzFundSol2D_def]; ring)
  rw [h_eval, TemperedDistribution.delta_apply]
  let ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := -Δ φ - φ
  have hint_ψ := Complex.integrable_schwartz_mul_hankelH1Int_zero ψ
  let g : ℝ → ℂ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * π), φ (polarVec2D r θ)
  let H : ℝ → ℂ := Complex.hankelH1Int 0
  have hg_smooth : ContDiff ℝ ∞ g :=
    ((φ.smooth ⊤).comp contDiff_polarVec2D).parametric_intervalIntegral
  have hg_decay := angular_average_decay φ
  have hpolar : ∫ x : EuclideanSpace ℝ (Fin 2),
      (-Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x - φ x) * Complex.hankelH1Int 0 ‖x‖ =
      ∫ r in Ioi (0 : ℝ), (r : ℂ) * (∫ θ in (0 : ℝ)..(2 * π), ψ (polarVec2D r θ)) * H r := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (-Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x - φ x) * Complex.hankelH1Int 0 ‖x‖) =
        fun x ↦ ψ x * H ‖x‖ from funext fun x ↦ by simp [ψ, H, SchwartzMap.laplacian_apply],
      integral_eq_polar_euclideanFinTwo_zero_two_pi hint_ψ]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [Complex.real_smul, show ∫ θ in (0 : ℝ)..(2 * π), ψ (polarVec2D r θ) * H ‖polarVec2D r θ‖ =
        (∫ θ in (0 : ℝ)..(2 * π), ψ (polarVec2D r θ)) * H r by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        rw [norm_polarVec2D_of_nonneg (mem_Ioi.mp hr).le]]; ring
  let F_rad : ℝ → ℂ := fun r ↦ (r : ℂ) * (∫ θ in (0 : ℝ)..(2 * π), ψ (polarVec2D r θ)) * H r
  have hF_rad_int : IntegrableOn F_rad (Ioi (0 : ℝ)) volume := by
    have h1_on := integrable_polar_euclideanFinTwo_iff.mp hint_ψ
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1_on
    have heq : F_rad =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r ↦
        r • ∫ θ in (-π)..π, ψ (polarVec2D r θ) * H ‖polarVec2D r θ‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      dsimp only [F_rad]; rw [Complex.real_smul]
      have hper : Function.Periodic (fun θ ↦ ψ (polarVec2D r θ)) (2 * π) :=
        fun θ ↦ by simp [MeasureTheory.polarVec2D_add_two_pi]
      have hshift := hper.intervalIntegral_add_eq (-π) 0
      rw [zero_add, show -π + 2 * π = π by ring] at hshift
      have hcongr : ∫ θ in (-π)..π, ψ (polarVec2D r θ) * H ‖polarVec2D r θ‖ =
          (∫ θ in (-π)..π, ψ (polarVec2D r θ)) * H r := by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun θ _ ↦ by rw [norm_polarVec2D_of_nonneg hr.le]
      rw [hcongr, hshift]; ring
    refine Integrable.congr (h1_on.integral_prod_left.congr (.of_forall fun r ↦ by
      dsimp only; rw [← integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π), integral_smul]))
      heq.symm
  let K : ℝ → ℂ := fun r ↦ -(r : ℂ) * deriv g r * H r + (r : ℂ) * g r * deriv H r
  have hK_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt K (F_rad r) r := fun r hr ↦
    hasDerivAt_helmholtz2DRadialPrimitive φ hr
  have hK_top : Tendsto K atTop (𝓝 0) := by
    obtain ⟨C₂, hC₂, hbd₂⟩ := hg_decay
    obtain ⟨CH0, hCH0, hH0⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
    obtain ⟨CH1, hCH1, hH1⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 1
    refine squeeze_zero_norm' (a := fun r : ℝ ↦ (C₂ * (CH0 + CH1)) * r⁻¹) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul (C₂ * (CH0 + CH1)))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r (hr : 1 ≤ r)
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hH_le : ‖H r‖ ≤ CH0 := (hH0 r hr).trans
      (mul_le_of_le_one_right hCH0.le (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)))
    have hH'_le : ‖deriv H r‖ ≤ CH1 := by
      have hd : deriv H r = -Complex.hankelH1Int 1 r := by
        simpa [H] using Complex.deriv_hankelH1Int 0 hr0
      rw [hd, norm_neg]
      exact (hH1 r hr).trans (mul_le_of_le_one_right hCH1.le
        (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)))
    have hg2 := (hbd₂ r hr0.le).1; have hdg2 := (hbd₂ r hr0.le).2
    calc ‖K r‖ ≤ ‖-(r : ℂ) * deriv g r * H r‖ + ‖(r : ℂ) * g r * deriv H r‖ := norm_add_le _ _
      _ = r * ‖deriv g r‖ * ‖H r‖ + r * ‖g r‖ * ‖deriv H r‖ := by
          simp [Complex.norm_real, Real.norm_of_nonneg hr0.le]
      _ ≤ r * ‖deriv g r‖ * CH0 + r * ‖g r‖ * CH1 := by gcongr
      _ = r⁻¹ * ((r ^ 2 * ‖deriv g r‖) * CH0 + (r ^ 2 * ‖g r‖) * CH1) := by field_simp [hr0.ne']
      _ ≤ r⁻¹ * (C₂ * CH0 + C₂ * CH1) := by gcongr
      _ = (C₂ * (CH0 + CH1)) * r⁻¹ := by ring
  have hIoi_eps : ∀ ε : ℝ, 0 < ε → ∫ r in Ioi ε, F_rad r = -K ε := fun ε hε ↦ by
    have hbot : ContinuousWithinAt K (Ici ε) ε := by
      have hH_c := (Complex.contDiffAt_hankelH1Int 0 hε).continuousAt
      have hH'_c := ((Complex.contDiffAt_hankelH1Int 0 hε).derivWithin (m := 1) (by simp)
        |>.differentiableAt one_ne_zero).continuousAt
      exact (((Complex.continuous_ofReal.continuousAt.neg.mul
        ((hg_smooth.continuous_deriv (by simp)).continuousAt (x := ε))).mul hH_c).add
        ((Complex.continuous_ofReal.continuousAt.mul
          (hg_smooth.continuous.continuousAt (x := ε))).mul hH'_c)).continuousWithinAt
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hbot (fun r hr ↦ hK_deriv r (hε.trans hr))
      (hF_rad_int.mono_set (Ioi_subset_Ioi hε.le)) hK_top, zero_sub]
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ r in Ioi ε, F_rad r) (𝓝[>] 0)
      (𝓝 (∫ r in Ioi (0 : ℝ), F_rad r)) := by
    refine tendsto_nhdsWithin_congr (fun ε (hε : 0 < ε) ↦ by
      rw [← inter_eq_self_of_subset_right (Ioi_subset_Ioi hε.le),
        ← setIntegral_indicator measurableSet_Ioi]) ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ ‖F_rad r‖)
      (eventually_nhdsWithin_of_forall fun _ _ ↦
        hF_rad_int.aestronglyMeasurable.indicator measurableSet_Ioi)
      (eventually_nhdsWithin_of_forall fun _ _ ↦ .of_forall fun r ↦
        norm_indicator_le_norm_self F_rad r)
      hF_rad_int.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hev : (fun ε : ℝ ↦ (Ioi ε).indicator F_rad r) =ᶠ[𝓝[>] 0] fun _ ↦ F_rad r :=
      Filter.Eventually.mono (Ioo_mem_nhdsGT hr) fun _ hε ↦ indicator_of_mem hε.2 _
    exact tendsto_const_nhds.congr' hev.symm
  have hlim_K : Tendsto (fun ε : ℝ ↦ -K ε) (𝓝[>] 0) (𝓝 (-4 * Complex.I * φ 0)) := by
    have hg0 : g 0 = 2 * (π : ℂ) * φ 0 := by dsimp [g]; simp [mul_comm]
    have hdg_lim : Tendsto (deriv g) (𝓝[>] 0) (𝓝 (deriv g 0)) :=
      ((hg_smooth.continuous_deriv (by simp)).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 (2 * (π : ℂ) * φ 0)) := by
      rw [← hg0]
      exact (hg_smooth.continuous.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hterm1 : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * deriv g ε * H ε) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_assoc, mul_left_comm] using
        hdg_lim.mul Complex.tendsto_mul_hankelH1Int_zero_nhdsGT_zero
    have hterm2 : Tendsto (fun ε : ℝ ↦ -(ε : ℂ) * g ε * deriv H ε) (𝓝[>] 0)
        (𝓝 (-4 * Complex.I * φ 0)) := by
      have hlim := hg_lim.neg.mul Complex.tendsto_mul_deriv_hankelH1Int_zero_nhdsGT_zero
      rw [show -(2 * (π : ℂ) * φ 0) * (2 * Complex.I / (π : ℂ)) = -4 * Complex.I * φ 0 by
        field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring] at hlim
      simpa [mul_assoc, mul_left_comm, neg_mul] using hlim
    rw [show (fun ε : ℝ ↦ -K ε) = fun ε : ℝ ↦ (ε : ℂ) * deriv g ε * H ε +
        (-(ε : ℂ) * g ε * deriv H ε) from funext fun ε ↦ by dsimp [K]; ring]
    simpa using hterm1.add hterm2
  have heq_lim := tendsto_nhds_unique (hlim_int.congr' (eventually_nhdsWithin_of_forall hIoi_eps))
    hlim_K
  rw [hpolar]
  change (Complex.I / 4) * ∫ r in Ioi (0 : ℝ), F_rad r = φ 0
  rw [heq_lim,
    show (Complex.I / 4) * (-4 * Complex.I * φ 0) = -(Complex.I * Complex.I) * φ 0 by ring,
    Complex.I_mul_I]; ring

end TemperedDistribution

/-! ### Section 3: Non-Vacuity and Nonvanishing Witnesses -/

namespace TemperedDistribution

/-- Non-vanishing witness for the 1D fundamental solution at the origin:
`helmholtzFundSol1D 0 = Complex.I / 2 ≠ 0`. -/
theorem helmholtzFundSol1D_zero :
    helmholtzFundSol1D 0 = Complex.I / 2 ∧ helmholtzFundSol1D 0 ≠ 0 := by
  simp [helmholtzFundSol1D_def]

/-- Non-vanishing witness for the 2D fundamental solution at the first unit basis vector:
`helmholtzFundSol2D (EuclideanSpace.single 0 1) ≠ 0`. -/
theorem helmholtzFundSol2D_single_ne_zero :
    helmholtzFundSol2D (EuclideanSpace.single 0 1) ≠ 0 := by
  rw [helmholtzFundSol2D_def, PiLp.norm_single, norm_one]
  exact mul_ne_zero (by simp) (Complex.hankelH1Int_ne_zero 0 zero_lt_one)

end TemperedDistribution

namespace Real

/-- Nonvanishing witness for `Real.besselYInt 0` on `[1, ∞)` via Lommel's Wronskian. -/
theorem exists_besselYInt_zero_ne_zero : ∃ x : ℝ, 1 ≤ x ∧ besselYInt 0 x ≠ 0 := by
  by_contra h
  push Not at h
  have hw := wronskian_besselJ_besselYInt 0 zero_lt_two
  have hev : besselYInt 0 =ᶠ[𝓝 (2 : ℝ)] 0 :=
    Filter.Eventually.mono (Ioi_mem_nhds one_lt_two) fun y (hy : 1 < y) ↦ h y hy.le
  have hd : deriv (besselYInt 0) 2 = 0 := by rw [hev.deriv_eq]; exact deriv_const 2 (0 : ℝ)
  rw [h 2 one_le_two, hd] at hw
  simp only [mul_zero, sub_zero] at hw
  linarith [div_pos two_pos (mul_pos pi_pos zero_lt_two)]

end Real

end
