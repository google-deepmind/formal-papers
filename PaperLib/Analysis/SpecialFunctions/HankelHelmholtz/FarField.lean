module

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg

/-!
# Large-Argument Hankel Asymptotics and Two-Dimensional Far-Field Expansion

Strict interior bound `|J_0(x)| < 1` away from the origin, order-zero removable-singularity bridges
between `Complex.besselY` / `Complex.hankelH1` and Neumann's `Real.besselYInt` /
`Complex.hankelH1Int`, the exact Sonin–Pólya energy limit `2 / π` for `√x Y_0(x)`, `O(x^{-3/2})`
large-argument asymptotics for `Y_n`, `H_n^{(1)}`, and `H_n^{(2)}` across all integer orders
`n : ℤ`, and the uniform `O(‖x‖^{-3/2})` two-dimensional outgoing Hankel far-field expansion.

## Main declarations

* **Strict interior bound for `J_0`**: `Real.abs_besselJ_zero_lt_one_of_ne_zero`,
  `Real.besselJ_zero_sq_eq_one_iff`, `Real.besselJ_zero_eq_one_iff`,
  `Real.besselJ_zero_ne_neg_one`.
* **Order-zero bridges & near-origin divergence**: `Complex.besselY_zero_ofReal_eq_besselYInt`,
  `Complex.hankelH1_zero_ofReal_eq_hankelH1Int`,
  `Complex.tendsto_norm_hankelH1Int_zero_nhdsGT_zero`.
* **Sonin–Pólya energy limit & large-argument asymptotics**:
  `Real.tendsto_sonin_besselYInt_zero_atTop`, `Real.exists_abs_besselYInt_sub_sin_le`,
  `Complex.exists_norm_hankelH1Int_sub_exp_le`, `Complex.exists_norm_hankelH2Int_sub_exp_le`.
* **2D outgoing far-field expansion**:
  `Complex.exists_norm_hankelH1Int_zero_dist_sub_farField_le`,
  `Complex.exists_norm_neg_quarter_I_mul_hankelH1Int_zero_dist_sub_le`.

## References

* Won-Kwang Park, *Application of MUSIC algorithm in real-world microwave imaging of unknown
  anomalies from scattering matrix*, arXiv:2411.07460 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Real RealInnerProductSpace

/-! ### Section 1: Strict Interior Bound for `Real.besselJ 0` -/

namespace Real

/-- For every nonzero real argument `x ≠ 0`, `|J_0(x)| < 1`. -/
theorem abs_besselJ_zero_lt_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    |Real.besselJ 0 x| < 1 := by
  have hle : |Real.besselJ 0 x| ≤ 1 := by simpa using abs_besselJ_int_le_one 0 x
  refine lt_of_le_of_ne hle fun heq ↦ hx ?_
  have hsq0 : (Real.besselJ 0 x) ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
  have hsum_sq := hasSum_besselJ_sq x
  have hvanish : ∀ n : ℤ, n ≠ 0 → Real.besselJ (n : ℝ) x = 0 := fun n hn ↦ by
    have hpair := hsum_sq.summable.sum_le_tsum ({0, n} : Finset ℤ) (fun m _ ↦ sq_nonneg _)
    rw [Finset.sum_pair hn.symm, Int.cast_zero, hsq0, hsum_sq.tsum_eq] at hpair
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hconst : ∀ θ : ℝ,
      Complex.exp (Complex.I * (x : ℂ) * (Real.sin θ : ℂ)) = (Real.besselJ 0 x : ℂ) := fun θ ↦ by
    have hja := Complex.hasSum_jacobiAnger (x : ℂ) θ
    have hite : HasSum (fun n : ℤ ↦ if n = 0 then (Real.besselJ 0 x : ℂ) else 0)
        (Real.besselJ 0 x : ℂ) := hasSum_ite_eq 0 _
    refine hja.unique (hite.congr_fun fun n ↦ ?_)
    by_cases hn : n = 0
    · subst hn
      simpa using (ofReal_besselJ_intCast 0 x).symm
    · simp [hn, ← ofReal_besselJ_intCast n x, hvanish n hn]
  have hd_exp : HasDerivAt (fun θ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (Real.sin θ : ℂ)))
      (Complex.I * (x : ℂ)) 0 := by
    have hsin : HasDerivAt (fun θ : ℝ ↦ (Real.sin θ : ℂ)) 1 0 := by
      simpa using (Real.hasDerivAt_sin 0).ofReal_comp
    have hlin : HasDerivAt (fun θ : ℝ ↦ Complex.I * (x : ℂ) * (Real.sin θ : ℂ))
        (Complex.I * (x : ℂ)) 0 := by
      simpa using hsin.const_mul (Complex.I * (x : ℂ))
    exact hlin.cexp.congr_deriv (by simp)
  have hd_zero : HasDerivAt (fun θ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (Real.sin θ : ℂ)))
      0 0 := (hasDerivAt_const (0 : ℝ) (Real.besselJ 0 x : ℂ)).congr_of_eventuallyEq
    (Eventually.of_forall hconst)
  exact Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp (hd_exp.unique hd_zero)).resolve_left Complex.I_ne_zero)

/-- Characterization `J_0(x)^2 = 1 ↔ x = 0` for `x : ℝ`. -/
theorem besselJ_zero_sq_eq_one_iff {x : ℝ} : Real.besselJ 0 x ^ 2 = 1 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rw [besselJ_zero_zero, one_pow]⟩
  by_contra hx
  have hlt := abs_besselJ_zero_lt_one_of_ne_zero hx
  have hsq : Real.besselJ 0 x ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (Real.besselJ 0 x)]
  linarith

/-- Characterization `J_0(x) = 1 ↔ x = 0` for `x : ℝ`. -/
theorem besselJ_zero_eq_one_iff {x : ℝ} : Real.besselJ 0 x = 1 ↔ x = 0 :=
  ⟨fun h ↦ besselJ_zero_sq_eq_one_iff.mp (by rw [h, one_pow]),
    by rintro rfl; exact besselJ_zero_zero⟩

/-- Strict global non-attainment `J_0(x) ≠ -1` for every `x : ℝ`. -/
theorem besselJ_zero_ne_neg_one (x : ℝ) : Real.besselJ 0 x ≠ -1 := fun h ↦ by
  have hx0 : x = 0 := besselJ_zero_sq_eq_one_iff.mp (by rw [h]; norm_num)
  rw [hx0, besselJ_zero_zero] at h
  norm_num at h

end Real

/-! ### Section 2: Order-Zero Removable-Singularity Bridges and Near-Origin Singularity -/

namespace Complex

/-- Agreement of the general complex-order Weber–Bessel function `Complex.besselY 0` with Neumann's
`Real.besselYInt 0` along the positive real axis `(0, ∞)`. -/
theorem besselY_zero_ofReal_eq_besselYInt {x : ℝ} (hx : 0 < x) :
    Complex.besselY 0 (x : ℂ) = (Real.besselYInt 0 x : ℂ) := by
  have hz : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hcast := besselY_intCast 0 (z := (x : ℂ)) hz
  simp only [Int.cast_zero, zpow_zero, neg_zero, one_mul, ← two_mul] at hcast
  have hd_ord : deriv (fun κ : ℂ ↦ besselJ κ (x : ℂ)) 0 =
      ((deriv (fun t : ℝ ↦ Real.besselJ t x) 0 : ℝ) : ℂ) := by
    simpa using (Real.deriv_besselJ_order_ofReal hx 0).symm
  rw [hcast, hd_ord]
  have hser : 2 * deriv (fun t : ℝ ↦ Real.besselJ t x) 0 =
      2 * (Real.log (x / 2) + Real.eulerMascheroniConstant) * Real.besselJ 0 x -
        Real.besselYSeriesNat 0 x := by
    have hs1 := (Real.hasSum_deriv_order_besselJ_natCast hx 0).mul_left 2
    have hs2 := ((Real.hasSum_besselJ_natCast 0 x).mul_left
      (2 * (Real.log (x / 2) + Real.eulerMascheroniConstant))).sub
      (Real.hasSum_besselYSeriesNat 0 x)
    simp only [Nat.cast_zero, add_zero] at hs1 hs2
    exact hs1.unique (hs2.congr_fun fun _ ↦ by ring)
  rw [Real.besselYInt_zero_order, Real.besselYNat_of_pos 0 hx, Real.besselYSingularNat_zero,
    Nat.cast_zero]
  have hreal : (1 / Real.pi) * (2 * deriv (fun t : ℝ ↦ Real.besselJ t x) 0) =
      2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) * Real.besselJ 0 x -
        1 / Real.pi * 0 - 1 / Real.pi * Real.besselYSeriesNat 0 x := by
    rw [hser]; ring
  have hc := congrArg ofReal hreal
  push_cast at hc ⊢
  exact hc

/-- Agreement of the general complex-order Hankel function `Complex.hankelH1 0` with
`Complex.hankelH1Int 0` along the positive real axis `(0, ∞)`. -/
theorem hankelH1_zero_ofReal_eq_hankelH1Int {x : ℝ} (hx : 0 < x) :
    Complex.hankelH1 0 (x : ℂ) = Complex.hankelH1Int 0 x := by
  rw [hankelH1_eq 0 (ofReal_ne_zero.mpr hx.ne'), besselY_zero_ofReal_eq_besselYInt hx,
    hankelH1Int_def, Int.cast_zero, ← ofReal_zero, ← Real.ofReal_besselJ_of_pos 0 hx]

/-- Logarithmic blowup `‖Complex.hankelH1Int 0 x‖ → +∞` as `x → 0⁺`. -/
theorem tendsto_norm_hankelH1Int_zero_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ ‖Complex.hankelH1Int 0 x‖) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono (f := fun x : ℝ ↦ |Real.besselYInt 0 x|)
    (fun x ↦ by rw [← im_hankelH1Int 0 x]; exact abs_im_le_norm _) ?_
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hx ↦ half_pos hx⟩
  have hlead : Tendsto
      (fun x : ℝ ↦ 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant))
      (𝓝[>] 0) atBot :=
    ((Real.tendsto_log_nhdsGT_zero.comp hhalf).atBot_add tendsto_const_nhds).const_mul_atBot
      (div_pos two_pos Real.pi_pos)
  exact tendsto_abs_atBot_atTop.comp
    ((Real.tendsto_besselYInt_zero_sub_log.add_atBot hlead).congr fun _ ↦ sub_add_cancel _ _)

end Complex

private lemma besselY_one_ofReal_eq_neg_deriv_besselYInt_zero {x : ℝ} (hx : 0 < x) :
    Complex.besselY 1 (x : ℂ) = -((deriv (Real.besselYInt 0) x : ℝ) : ℂ) := by
  have hdC : HasDerivAt (fun y : ℝ ↦ Complex.besselY 0 (y : ℂ))
      (-Complex.besselY 1 (x : ℂ)) x := by
    simpa using (Complex.hasDerivAt_besselY 0 (Complex.ofReal_mem_slitPlane.mpr hx)).comp_ofReal
  have hdR : HasDerivAt (fun y : ℝ ↦ (Real.besselYInt 0 y : ℂ))
      ((deriv (Real.besselYInt 0) x : ℝ) : ℂ) x :=
    ((Real.hasDerivAt_besselYInt 0 hx).differentiableAt.hasDerivAt).ofReal_comp
  have hev : (fun y : ℝ ↦ Complex.besselY 0 (y : ℂ)) =ᶠ[𝓝 x]
      fun y : ℝ ↦ (Real.besselYInt 0 y : ℂ) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact Complex.besselY_zero_ofReal_eq_besselYInt hy
  linear_combination -((hdC.congr_of_eventuallyEq hev.symm).unique hdR)

/-! ### Section 3: Sonin–Pólya Energy Limit and Large-Argument Asymptotics -/

private lemma mul_sqrt_eq_rpow_three_halves {r : ℝ} (hr : 0 < r) :
    r * √r = r ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr, Real.rpow_one]

private lemma tendsto_mul_sub_of_bounded {a a₀ b b₀ : ℝ → ℝ} {Ma Mb : ℝ}
    (ha : Tendsto (fun x ↦ a x - a₀ x) atTop (𝓝 0))
    (hb : Tendsto (fun x ↦ b x - b₀ x) atTop (𝓝 0))
    (hMa : ∀ x, |a₀ x| ≤ Ma) (hMb : ∀ x, |b₀ x| ≤ Mb) :
    Tendsto (fun x ↦ a x * b x - a₀ x * b₀ x) atTop (𝓝 0) := by
  have hbound : ∀ x : ℝ, ‖a x * b x - a₀ x * b₀ x‖ ≤
      |a x - a₀ x| * |b x - b₀ x| + |Mb| * |a x - a₀ x| + |Ma| * |b x - b₀ x| := fun x ↦ by
    rw [Real.norm_eq_abs, show a x * b x - a₀ x * b₀ x =
      (a x - a₀ x) * (b x - b₀ x) + b₀ x * (a x - a₀ x) + a₀ x * (b x - b₀ x) by ring]
    calc |(a x - a₀ x) * (b x - b₀ x) + b₀ x * (a x - a₀ x) + a₀ x * (b x - b₀ x)|
        ≤ |(a x - a₀ x) * (b x - b₀ x) + b₀ x * (a x - a₀ x)| + |a₀ x * (b x - b₀ x)| :=
          abs_add_le _ _
      _ ≤ |(a x - a₀ x) * (b x - b₀ x)| + |b₀ x * (a x - a₀ x)| + |a₀ x * (b x - b₀ x)| :=
          add_le_add_left (abs_add_le _ _) _
      _ = |a x - a₀ x| * |b x - b₀ x| + |b₀ x| * |a x - a₀ x| + |a₀ x| * |b x - b₀ x| := by
          simp [abs_mul]
      _ ≤ |a x - a₀ x| * |b x - b₀ x| + |Mb| * |a x - a₀ x| + |Ma| * |b x - b₀ x| :=
          add_le_add
            (add_le_add le_rfl
              (mul_le_mul_of_nonneg_right ((hMb x).trans (le_abs_self _)) (abs_nonneg _)))
            (mul_le_mul_of_nonneg_right ((hMa x).trans (le_abs_self _)) (abs_nonneg _))
  have hlim := ((ha.abs.mul hb.abs).add (ha.abs.const_mul |Mb|)).add (hb.abs.const_mul |Ma|)
  exact squeeze_zero_norm hbound (by simpa using hlim)

namespace Real

private lemma exists_abs_besselJ_sub_cos_le {ν : ℝ} (hν : -1 / 2 < ν) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |besselJ ν x - √(2 / (π * x)) * cos (x - ν * π / 2 - π / 4)| ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_abs_besselJ_sub_hankelCosApprox_le hν 1
  refine ⟨C₀ + √(2 / π) * |hankelCoeff ν 1| + 1, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have heven : hankelEvenPoly ν 1 x = 1 := by
    rw [hankelEvenPoly_succ, hankelEvenPoly_zero]; simp
  have hodd : hankelOddPoly ν 1 x = hankelCoeff ν 1 * x⁻¹ := by
    rw [hankelOddPoly_succ, hankelOddPoly_zero]; simp
  have happrox : hankelCosApprox ν 1 x - √(2 / (π * x)) * cos (x - ν * π / 2 - π / 4) =
      -(√(2 / (π * x)) * sin (hankelPhase ν x) * hankelCoeff ν 1 * x⁻¹) := by
    rw [hankelCosApprox_def, heven, hodd, mul_one, hankelPhase_def]; ring
  have h1 : |besselJ ν x - hankelCosApprox ν 1 x| ≤ C₀ * x ^ (-(3 / 2 : ℝ)) := by
    have h := hbd x hx
    rw [Nat.cast_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hx (by norm_num)) hC₀)
  have h2 : |hankelCosApprox ν 1 x - √(2 / (π * x)) * cos (x - ν * π / 2 - π / 4)| ≤
      (√(2 / π) * |hankelCoeff ν 1|) * x ^ (-(3 / 2 : ℝ)) := by
    have hsq : √(2 / (π * x)) = √(2 / π) * x ^ (-(1 / 2 : ℝ)) := by
      rw [show 2 / (π * x) = (2 / π) * x⁻¹ by ring, sqrt_mul (by positivity), sqrt_inv,
        sqrt_eq_rpow x, ← rpow_neg hx0.le]
    have hpow : x ^ (-(1 / 2 : ℝ)) * x⁻¹ = x ^ (-(3 / 2 : ℝ)) := by
      rw [← rpow_neg_one, ← rpow_add hx0]; norm_num
    rw [happrox, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _),
      abs_inv, abs_of_pos hx0, hsq]
    calc √(2 / π) * x ^ (-(1 / 2 : ℝ)) * |sin (hankelPhase ν x)| * |hankelCoeff ν 1| * x⁻¹
        ≤ √(2 / π) * x ^ (-(1 / 2 : ℝ)) * 1 * |hankelCoeff ν 1| * x⁻¹ := by
          gcongr; exact abs_sin_le_one _
      _ = (√(2 / π) * |hankelCoeff ν 1|) * (x ^ (-(1 / 2 : ℝ)) * x⁻¹) := by ring
      _ = (√(2 / π) * |hankelCoeff ν 1|) * x ^ (-(3 / 2 : ℝ)) := by rw [hpow]
  have htri : |besselJ ν x - √(2 / (π * x)) * cos (x - ν * π / 2 - π / 4)| ≤
      |besselJ ν x - hankelCosApprox ν 1 x| +
        |hankelCosApprox ν 1 x - √(2 / (π * x)) * cos (x - ν * π / 2 - π / 4)| := by
    simpa using abs_add_le (besselJ ν x - hankelCosApprox ν 1 x)
      (hankelCosApprox ν 1 x - √(2 / (π * x)) * cos (x - ν * π / 2 - π / 4))
  linarith [htri, h1, h2, rpow_nonneg hx0.le (-(3 / 2 : ℝ))]

private lemma tendsto_sqrt_mul_besselJ_sub_cos {ν : ℝ} (hν : -1 / 2 < ν) :
    Tendsto (fun x : ℝ ↦ √x * besselJ ν x - √(2 / π) * cos (x - ν * π / 2 - π / 4))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_abs_besselJ_sub_cos_le hν
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ C * x⁻¹) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul C)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : √x * √(2 / (π * x)) = √(2 / π) := by
    rw [← sqrt_mul hx0.le, show x * (2 / (π * x)) = 2 / π by field_simp [hx0.ne']]
  have h2 : √x * (C * x ^ (-(3 / 2 : ℝ))) = C * x⁻¹ := by
    rw [sqrt_eq_rpow, mul_left_comm, ← rpow_add hx0,
      show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num, rpow_neg_one]
  rw [Real.norm_eq_abs, show √x * besselJ ν x - √(2 / π) * cos (x - ν * π / 2 - π / 4) =
    √x * (besselJ ν x - √(2 / (π * x)) * cos (x - ν * π / 2 - π / 4)) by
      rw [mul_sub, ← mul_assoc, h1],
    abs_mul, abs_of_nonneg (sqrt_nonneg x)]
  exact (mul_le_mul_of_nonneg_left (hC x hx) (sqrt_nonneg x)).trans_eq h2

private lemma liouville_ode_sqrt_mul {ν : ℝ} {y : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hd1 : DifferentiableAt ℝ y t) (hd2 : DifferentiableAt ℝ (deriv y) t)
    (hode : t ^ 2 * deriv (deriv y) t + t * deriv y t + (t ^ 2 - ν ^ 2) * y t = 0) :
    HasDerivAt (fun s : ℝ ↦ √s * y s) (1 / (2 * √t) * y t + √t * deriv y t) t ∧
      HasDerivAt (fun s : ℝ ↦ 1 / (2 * √s) * y s + √s * deriv y s)
        (-(1 - (ν ^ 2 - 1 / 4) / t ^ 2) * (√t * y t)) t := by
  have hs : √t ≠ 0 := (sqrt_pos.mpr ht).ne'
  have hu := (hasDerivAt_sqrt ht.ne').mul hd1.hasDerivAt
  have hd_inv : HasDerivAt (fun s : ℝ ↦ 1 / (2 * √s)) (-(1 / (4 * t * √t))) t := by
    have h := ((hasDerivAt_sqrt ht.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hs)
    refine (h.congr_of_eventuallyEq (.of_forall fun s ↦ one_div (2 * √s))).congr_deriv ?_
    field_simp [ht.ne', hs]; rw [sq_sqrt ht.le]; ring
  refine ⟨hu, ((hd_inv.mul hd1.hasDerivAt).add ((hasDerivAt_sqrt ht.ne').mul hd2.hasDerivAt))
    |>.congr_deriv ?_⟩
  field_simp [ht.ne', hs]; rw [sq_sqrt ht.le]; linear_combination 8 * t * hode

private lemma differentiableAt_deriv_besselJ {μ t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (deriv (besselJ μ)) t := by
  have hev : deriv (besselJ μ) =ᶠ[𝓝 t] fun s ↦ (besselJ (μ - 1) s - besselJ (μ + 1) s) / 2 := by
    filter_upwards [eventually_gt_nhds ht] with s hs using deriv_besselJ_eq_sub_div μ hs
  exact (((hasDerivAt_besselJ_div (μ - 1) ht).sub (hasDerivAt_besselJ_div (μ + 1) ht)).div_const 2
    |>.congr_of_eventuallyEq hev).differentiableAt

private def weberFrac (ν t : ℝ) : ℝ :=
  (cos (π * ν) * besselJ ν t - besselJ (-ν) t) / sin (π * ν)

private lemma weberFrac_eq_re_besselY {ν t : ℝ} (hsin : sin (π * ν) ≠ 0) (ht : 0 < t) :
    weberFrac ν t = (Complex.besselY (ν : ℂ) (t : ℂ)).re := by
  have hsinC : Complex.sin ((π : ℂ) * (ν : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hsin
  have hc : (weberFrac ν t : ℂ) = Complex.besselY (ν : ℂ) (t : ℂ) := by
    rw [Complex.besselY_eq_of_sin_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hsinC]
    dsimp only [weberFrac]; push_cast
    rw [ofReal_besselJ_of_pos ν ht, ofReal_besselJ_of_pos (-ν) ht, Complex.ofReal_neg]
  rw [← hc, Complex.ofReal_re]

private lemma deriv_weberFrac_eq_re_besselY {ν t : ℝ} (hsin : sin (π * ν) ≠ 0) (ht : 0 < t) :
    deriv (weberFrac ν) t =
      ν / t * (Complex.besselY (ν : ℂ) (t : ℂ)).re -
        (Complex.besselY ((ν + 1 : ℝ) : ℂ) (t : ℂ)).re := by
  have hdC := (Complex.hasDerivAt_besselY (ν : ℂ) (Complex.ofReal_mem_slitPlane.mpr ht)).comp_ofReal
  have hdR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdC
  have hev : weberFrac ν =ᶠ[𝓝 t]
      (Complex.reCLM ∘ fun s : ℝ ↦ Complex.besselY (ν : ℂ) (s : ℂ)) := by
    filter_upwards [eventually_gt_nhds ht] with s hs using weberFrac_eq_re_besselY hsin hs
  rw [(hdR.congr_of_eventuallyEq hev).deriv]
  simp only [Complex.reCLM_apply, Complex.sub_re, Complex.ofReal_add, Complex.ofReal_one]
  rw [show ((ν : ℂ) / (t : ℂ)) = ((ν / t : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]

private lemma liouville_ode_weberFrac {ν t : ℝ} (hsin : sin (π * ν) ≠ 0) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ √s * weberFrac ν s)
        (1 / (2 * √t) * weberFrac ν t + √t * deriv (weberFrac ν) t) t ∧
      HasDerivAt (fun s : ℝ ↦ 1 / (2 * √s) * weberFrac ν s + √s * deriv (weberFrac ν) s)
        (-(1 - (ν ^ 2 - 1 / 4) / t ^ 2) * (√t * weberFrac ν t)) t := by
  have hd1 : DifferentiableAt ℝ (weberFrac ν) t :=
    (((hasDerivAt_besselJ_div ν ht).differentiableAt.const_mul _).sub
      (hasDerivAt_besselJ_div (-ν) ht).differentiableAt).div_const _
  have hd_ev : deriv (weberFrac ν) =ᶠ[𝓝 t] fun s ↦
      (cos (π * ν) * deriv (besselJ ν) s - deriv (besselJ (-ν)) s) / sin (π * ν) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact ((((hasDerivAt_besselJ_div ν hs).differentiableAt.hasDerivAt.const_mul
      (cos (π * ν))).sub
      (hasDerivAt_besselJ_div (-ν) hs).differentiableAt.hasDerivAt).div_const (sin (π * ν))).deriv
  have hd2_has : HasDerivAt (deriv (weberFrac ν))
      ((cos (π * ν) * deriv (deriv (besselJ ν)) t - deriv (deriv (besselJ (-ν))) t) /
        sin (π * ν)) t :=
    ((((differentiableAt_deriv_besselJ ht).hasDerivAt.const_mul (cos (π * ν))).fun_sub
      (differentiableAt_deriv_besselJ ht).hasDerivAt).div_const (sin (π * ν))).congr_of_eventuallyEq
      hd_ev
  refine liouville_ode_sqrt_mul ht hd1 hd2_has.differentiableAt ?_
  rw [hd2_has.deriv, hd_ev.self_of_nhds]
  dsimp only [weberFrac]
  have hode1 := sq_mul_deriv_deriv_besselJ_add ν ht
  have hode2 := sq_mul_deriv_deriv_besselJ_add (-ν) ht
  rw [neg_sq] at hode2
  field_simp [hsin]; linear_combination cos (π * ν) * hode1 - hode2

private lemma tendsto_weberFrac_energy_atTop {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    let v : ℝ → ℝ := fun t ↦ √t * weberFrac ν t
    let v' : ℝ → ℝ := fun t ↦ 1 / (2 * √t) * weberFrac ν t + √t * deriv (weberFrac ν) t
    let q : ℝ → ℝ := fun t ↦ 1 + (1 / 4 - ν ^ 2) / t ^ 2
    Tendsto (fun t ↦ v t ^ 2 + v' t ^ 2 / q t) atTop (𝓝 (2 / π)) := by
  intro v v' q
  have hsin : sin (π * ν) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hν0) (by nlinarith [pi_pos])).ne'
  have hv_lim : Tendsto (fun t : ℝ ↦ v t - √(2 / π) * sin (t - ν * π / 2 - π / 4))
      atTop (𝓝 0) := by
    have hlin := (((tendsto_sqrt_mul_besselJ_sub_cos (ν := ν) (by linarith)).const_mul
      (cos (π * ν))).sub
      (tendsto_sqrt_mul_besselJ_sub_cos (ν := -ν) (by linarith))).div_const (sin (π * ν))
    simp only [mul_zero, sub_zero, zero_div] at hlin
    refine hlin.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun t _ ↦ ?_)
    dsimp only [v, weberFrac]
    set θ : ℝ := t - ν * π / 2 - π / 4
    rw [show t - -ν * π / 2 - π / 4 = θ + π * ν by dsimp [θ]; ring, cos_add]
    field_simp [hsin]; ring
  have hbd_dec : ∀ {μ : ℝ}, -1 / 2 < μ →
      Tendsto (fun t : ℝ ↦ t⁻¹ * (√t * besselJ μ t)) atTop (𝓝 0) := fun {μ} hμ ↦ by
    have h1 := tendsto_inv_atTop_zero.mul (tendsto_sqrt_mul_besselJ_sub_cos hμ)
    rw [mul_zero] at h1
    have h2 : Tendsto (fun t : ℝ ↦ t⁻¹ * (√(2 / π) * cos (t - μ * π / 2 - π / 4)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ √(2 / π) * t⁻¹) ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul √(2 / π))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht0, abs_mul,
        abs_of_nonneg (sqrt_nonneg _), mul_comm t⁻¹]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)) (inv_nonneg.mpr ht0.le)
    simpa [mul_sub] using h1.add h2
  have hv'_lim : Tendsto (fun t : ℝ ↦ v' t - √(2 / π) * cos (t - ν * π / 2 - π / 4))
      atTop (𝓝 0) := by
    have h1 := tendsto_sqrt_mul_besselJ_sub_cos (ν := ν + 1) (by linarith)
    have h2 := tendsto_sqrt_mul_besselJ_sub_cos (ν := -ν + 1) (by linarith)
    have hd1 := hbd_dec (μ := ν) (by linarith)
    have hd2 := hbd_dec (μ := -ν) (by linarith)
    have hmain := (((hd1.const_mul ((1 / 2 + ν) * cos (π * ν))).sub
      (hd2.const_mul (1 / 2 - ν))).sub
      ((h1.const_mul (cos (π * ν))).sub h2)).div_const (sin (π * ν))
    simp only [mul_zero, sub_zero, zero_div] at hmain
    refine hmain.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun t (ht : 0 < t) ↦ ?_)
    have hder : deriv (weberFrac ν) t =
        (cos (π * ν) * (ν / t * besselJ ν t - besselJ (ν + 1) t) -
          ((-ν) / t * besselJ (-ν) t - besselJ (-ν + 1) t)) / sin (π * ν) :=
      ((((hasDerivAt_besselJ ν ht).const_mul (cos (π * ν))).sub
        (hasDerivAt_besselJ (-ν) ht)).div_const (sin (π * ν))).deriv
    have hs_inv : 1 / (2 * √t) = t⁻¹ * √t / 2 := by
      have hs_ne : √t ≠ 0 := (sqrt_pos.mpr ht).ne'
      field_simp [ht.ne', hs_ne]; rw [sq_sqrt ht.le]
    have hsin' : sin (ν * π) ≠ 0 := by rwa [mul_comm]
    have hp1 : cos (t - (ν + 1) * π / 2 - π / 4) = sin (t - ν * π / 2 - π / 4) := by
      rw [show t - (ν + 1) * π / 2 - π / 4 = (t - ν * π / 2 - π / 4) - π / 2 by ring,
        cos_sub_pi_div_two]
    have hp2 : cos (t - (-ν + 1) * π / 2 - π / 4) =
        sin ((t - ν * π / 2 - π / 4) + π * ν) := by
      rw [show t - (-ν + 1) * π / 2 - π / 4 = ((t - ν * π / 2 - π / 4) + π * ν) - π / 2 by ring,
        cos_sub_pi_div_two]
    dsimp only [v', weberFrac]
    rw [hder, hs_inv, hp1, hp2, sin_add]
    field_simp [hsin, hsin']; ring
  have hsin_bd : ∀ t : ℝ, |√(2 / π) * sin (t - ν * π / 2 - π / 4)| ≤ √(2 / π) := fun t ↦ by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)
  have hcos_bd : ∀ t : ℝ, |√(2 / π) * cos (t - ν * π / 2 - π / 4)| ≤ √(2 / π) := fun t ↦ by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
  have hv2 := tendsto_mul_sub_of_bounded hv_lim hv_lim hsin_bd hsin_bd
  have hv'2 := tendsto_mul_sub_of_bounded hv'_lim hv'_lim hcos_bd hcos_bd
  simp only [← sq] at hv2 hv'2
  have hq_lim : Tendsto q atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ (1 / 4 - ν ^ 2) / t ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [q] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have hv'2_q : Tendsto
      (fun t : ℝ ↦ v' t ^ 2 / q t - (√(2 / π) * cos (t - ν * π / 2 - π / 4)) ^ 2)
      atTop (𝓝 0) := by
    have hq_inv : Tendsto (fun t : ℝ ↦ (q t)⁻¹ - 1) atTop (𝓝 0) := by
      simpa using (hq_lim.inv₀ one_ne_zero).sub_const 1
    have hcos2_bd : ∀ t : ℝ, |(√(2 / π) * cos (t - ν * π / 2 - π / 4)) ^ 2| ≤ 2 / π := fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _), mul_pow, sq_sqrt (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (cos_sq_le_one _)
    have hmul := tendsto_mul_sub_of_bounded hv'2 hq_inv hcos2_bd
      (fun _ ↦ (abs_one.le : |(1 : ℝ)| ≤ 1))
    simpa [div_eq_mul_inv] using hmul
  have hsum := (hv2.add hv'2_q).add_const (2 / π)
  rw [add_zero, zero_add] at hsum
  refine hsum.congr fun t ↦ ?_
  have hconst : (√(2 / π) * sin (t - ν * π / 2 - π / 4)) ^ 2 +
      (√(2 / π) * cos (t - ν * π / 2 - π / 4)) ^ 2 = 2 / π := by
    rw [mul_pow, mul_pow, ← mul_add, sin_sq_add_cos_sq, mul_one, sq_sqrt (by positivity)]
  linear_combination -hconst

private lemma sonin_recip_weberFrac_le {ν x : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) (hx : 0 < x) :
    (√x * weberFrac ν x) ^ 2 +
      (1 / (2 * √x) * weberFrac ν x + √x * deriv (weberFrac ν) x) ^ 2 /
        (1 + (1 / 4 - ν ^ 2) / x ^ 2) ≤ 2 / π := by
  let v : ℝ → ℝ := fun t ↦ √t * weberFrac ν t
  let v' : ℝ → ℝ := fun t ↦ 1 / (2 * √t) * weberFrac ν t + √t * deriv (weberFrac ν) t
  let q : ℝ → ℝ := fun t ↦ 1 + (1 / 4 - ν ^ 2) / t ^ 2
  let E : ℝ → ℝ := fun t ↦ v t ^ 2 + v' t ^ 2 / q t
  have hsin : sin (π * ν) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hν0) (by nlinarith [pi_pos])).ne'
  have ha_pos : 0 < 1 / 4 - ν ^ 2 := by nlinarith
  have hq_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt q (-(2 * (1 / 4 - ν ^ 2) / t ^ 3)) t :=
    fun {t} ht ↦ by
      have hd := (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.ne')).const_mul
        (1 / 4 - ν ^ 2)).congr_of_eventuallyEq
        (.of_forall fun s ↦ div_eq_mul_inv (1 / 4 - ν ^ 2) (s ^ 2)) |>.const_add 1
      refine hd.congr_deriv ?_; field_simp [ht.ne']; ring
  have hE_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt E (v' t ^ 2 * (2 * (1 / 4 - ν ^ 2) / t ^ 3) / q t ^ 2) t := fun t (ht : 0 < t) ↦ by
    have hqt : 0 < q t := by dsimp only [q]; linarith [div_pos ha_pos (sq_pos_of_pos ht)]
    have hode := liouville_ode_weberFrac hsin ht
    have hq_eq : 1 - (ν ^ 2 - 1 / 4) / t ^ 2 = q t := by dsimp only [q]; ring
    have hd_v : HasDerivAt (fun s ↦ v s ^ 2) (2 * v t * v' t) t := by
      convert hode.1.pow 2 using 1; dsimp [v, v']; ring
    have hd_v' : HasDerivAt (fun s ↦ v' s ^ 2) (2 * v' t * (-q t * v t)) t := by
      convert hode.2.pow 2 using 1; rw [hq_eq]; dsimp [v, v']; ring
    refine (hd_v.add (hd_v'.div (hq_deriv ht) hqt.ne')).congr_deriv ?_
    field_simp [hqt.ne']; ring
  have hE_mono : MonotoneOn E (Ici x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici x)
      (fun t (ht : x ≤ t) ↦ (hE_deriv t (hx.trans_le ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hE_deriv t (hx.trans_le (interior_subset ht))).hasDerivWithinAt)
      (fun t ht ↦ by have ht0 : 0 < t := hx.trans_le (interior_subset ht); positivity)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_weberFrac_energy_atTop hν0 hν1)
    (eventually_ge_atTop x |>.mono fun t hxt ↦ hE_mono (mem_Ici.mpr le_rfl) hxt hxt)

private lemma sonin_recip_besselYInt_zero_le {x : ℝ} (hx : 0 < x) :
    (√x * besselYInt 0 x) ^ 2 +
      (1 / (2 * √x) * besselYInt 0 x + √x * deriv (besselYInt 0) x) ^ 2 /
        (1 + 1 / (4 * x ^ 2)) ≤ 2 / π := by
  let ν : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
  have hν_pos : ∀ k : ℕ, 0 < ν k := fun k ↦ by dsimp [ν]; positivity
  have hν_lt : ∀ k : ℕ, ν k < 1 / 2 := fun k ↦ by
    dsimp [ν]; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith [k.cast_nonneg (α := ℝ)]
  have hν_tend : Tendsto ν atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hY_cont : Continuous (fun s : ℝ ↦ (Complex.besselY (s : ℂ) (x : ℂ)).re) :=
    Complex.continuous_re.comp
      ((Complex.differentiable_besselY_order (Complex.ofReal_ne_zero.mpr hx.ne')).continuous.comp
        Complex.continuous_ofReal)
  have hy_lim : Tendsto (fun k : ℕ ↦ weberFrac (ν k) x) atTop (𝓝 (besselYInt 0 x)) := by
    have h0 : (Complex.besselY ((0 : ℝ) : ℂ) (x : ℂ)).re = besselYInt 0 x := by
      rw [Complex.ofReal_zero, Complex.besselY_zero_ofReal_eq_besselYInt hx, Complex.ofReal_re]
    rw [← h0]
    refine ((hY_cont.tendsto 0).comp hν_tend).congr' (Eventually.of_forall fun k ↦ ?_)
    have hsin : sin (π * ν k) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (hν_pos k)) (by nlinarith [pi_pos, hν_lt k])).ne'
    exact (weberFrac_eq_re_besselY hsin hx).symm
  have hdy_lim : Tendsto (fun k : ℕ ↦ deriv (weberFrac (ν k)) x) atTop
      (𝓝 (deriv (besselYInt 0) x)) := by
    have h1 : (Complex.besselY ((1 : ℝ) : ℂ) (x : ℂ)).re = -deriv (besselYInt 0) x := by
      rw [Complex.ofReal_one, besselY_one_ofReal_eq_neg_deriv_besselYInt_zero hx, Complex.neg_re,
        Complex.ofReal_re]
    have ht1 : Tendsto (fun k : ℕ ↦ ν k / x * (Complex.besselY (ν k : ℂ) (x : ℂ)).re)
        atTop (𝓝 0) := by
      simpa using (hν_tend.div_const x).mul ((hY_cont.tendsto 0).comp hν_tend)
    have ht2 : Tendsto (fun k : ℕ ↦ (Complex.besselY ((ν k + 1 : ℝ) : ℂ) (x : ℂ)).re)
        atTop (𝓝 (-deriv (besselYInt 0) x)) := by
      rw [← h1]
      exact (hY_cont.tendsto 1).comp (by simpa using hν_tend.add_const (1 : ℝ))
    rw [show deriv (besselYInt 0) x = 0 - -deriv (besselYInt 0) x by ring]
    refine (ht1.sub ht2).congr' (Eventually.of_forall fun k ↦ ?_)
    have hsin : sin (π * ν k) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (hν_pos k)) (by nlinarith [pi_pos, hν_lt k])).ne'
    exact (deriv_weberFrac_eq_re_besselY hsin hx).symm
  have hv_lim := hy_lim.const_mul √x
  have hv'_lim := (hy_lim.const_mul (1 / (2 * √x))).add (hdy_lim.const_mul √x)
  have hq_lim : Tendsto (fun k : ℕ ↦ 1 + (1 / 4 - ν k ^ 2) / x ^ 2) atTop
      (𝓝 (1 + 1 / (4 * x ^ 2))) := by
    rw [show 1 + 1 / (4 * x ^ 2) = 1 + (1 / 4 - (0 : ℝ) ^ 2) / x ^ 2 by ring]
    exact tendsto_const_nhds.add ((tendsto_const_nhds.sub (hν_tend.pow 2)).div_const (x ^ 2))
  have hE_lim := (hv_lim.pow 2).add ((hv'_lim.pow 2).div hq_lim (by positivity))
  exact le_of_tendsto hE_lim
    (Eventually.of_forall fun k ↦ sonin_recip_weberFrac_le (hν_pos k) (hν_lt k) hx)

private lemma exists_besselYInt_zero_raw_envelope :
    ∃ (α β C : ℝ), 0 < C ∧
      (∀ x : ℝ, 1 ≤ x →
        |√x * besselYInt 0 x - (α * cos (x - π / 4) + β * sin (x - π / 4))| ≤ C / x ∧
          |(1 / (2 * √x) * besselYInt 0 x + √x * deriv (besselYInt 0) x) -
            (-α * sin (x - π / 4) + β * cos (x - π / 4))| ≤ C / x) ∧
      Tendsto (fun x : ℝ ↦ (√x * besselYInt 0 x) ^ 2 +
        (1 / (2 * √x) * besselYInt 0 x + √x * deriv (besselYInt 0) x) ^ 2)
        atTop (𝓝 (α ^ 2 + β ^ 2)) := by
  let v : ℝ → ℝ := fun x ↦ √x * besselYInt 0 x
  let v' : ℝ → ℝ := fun x ↦ 1 / (2 * √x) * besselYInt 0 x + √x * deriv (besselYInt 0) x
  let Z : ℝ → ℂ := fun x ↦
    ((v x : ℂ) - Complex.I * (v' x : ℂ)) * Complex.exp (-Complex.I * (x : ℂ))
  let Z' : ℝ → ℂ := fun x ↦
    Complex.I * ((v x / (4 * x ^ 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (x : ℂ))
  have hZ_deriv : ∀ {x : ℝ}, 0 < x → HasDerivAt Z (Z' x) x := fun {x} hx ↦ by
    have hd1 : DifferentiableAt ℝ (besselYInt 0) x :=
      (contDiffAt_besselYInt 0 hx).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (deriv (besselYInt 0)) x :=
      ((contDiffAt_besselYInt 0 hx).derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero
    have h := liouville_ode_sqrt_mul (ν := 0) hx hd1 hd2
      (by simpa using sq_mul_deriv_deriv_besselYInt_add 0 hx)
    have hv' : HasDerivAt v' (-(1 + 1 / (4 * x ^ 2)) * v x) x :=
      h.2.congr_deriv (by dsimp [v]; ring)
    have hw : HasDerivAt (fun t : ℝ ↦ (v t : ℂ) - Complex.I * (v' t : ℂ))
        ((v' x : ℂ) - Complex.I * ((-(1 + 1 / (4 * x ^ 2)) * v x : ℝ) : ℂ)) x :=
      h.1.ofReal_comp.sub (hv'.ofReal_comp.const_mul Complex.I)
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)))
        (Complex.exp (-Complex.I * (x : ℂ)) * (-Complex.I)) x := by
      simpa [mul_comm] using (((hasDerivAt_id' x).ofReal_comp).const_mul (-Complex.I)).cexp
    refine (hw.mul hexp).congr_deriv ?_
    dsimp only [Z']; push_cast
    linear_combination ((v' x : ℂ) * Complex.exp (-Complex.I * (x : ℂ))) * Complex.I_sq
  obtain ⟨CY, hCY, hY_bd⟩ := exists_abs_besselYInt_le_rpow_neg_half 0
  have hZ'_norm : ∀ {x : ℝ}, 1 ≤ x → ‖Z' x‖ ≤ (CY / 4) * x ^ (-2 : ℝ) := fun {x} hx1 ↦ by
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hm := mul_le_mul_of_nonneg_left (hY_bd x hx1) (sqrt_nonneg x)
    rw [sqrt_eq_rpow, mul_left_comm, ← rpow_add hx0, add_neg_cancel, rpow_zero, mul_one,
      ← sqrt_eq_rpow] at hm
    have hv_bd : |v x| ≤ CY := by simpa [v, abs_mul, abs_of_nonneg (sqrt_nonneg x)] using hm
    dsimp only [Z']
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos (by positivity : 0 < 4 * x ^ 2),
      show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hx0.le, rpow_natCast]
    exact (div_le_div_of_nonneg_right hv_bd (by positivity)).trans_eq (by ring)
  have hdom_int : ∀ {x : ℝ}, 1 ≤ x →
      IntegrableOn (fun t : ℝ ↦ (CY / 4) * t ^ (-2 : ℝ)) (Ioi x) ∧
        ∫ t in Ioi x, (CY / 4) * t ^ (-2 : ℝ) = (CY / 4) / x := fun {x} hx1 ↦ by
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hbot : ContinuousWithinAt (fun t : ℝ ↦ -((CY / 4) * t⁻¹)) (Ici x) x :=
      ((continuousAt_id.inv₀ hx0.ne').const_mul (CY / 4)).neg.continuousWithinAt
    have hder : ∀ t ∈ Ioi x,
        HasDerivAt (fun s : ℝ ↦ -((CY / 4) * s⁻¹)) ((CY / 4) * t ^ (-2 : ℝ)) t :=
      fun t (ht : x < t) ↦ by
        have ht0 : 0 < t := hx0.trans ht
        refine (((hasDerivAt_inv ht0.ne').const_mul (CY / 4)).neg).congr_deriv ?_
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg ht0.le, rpow_natCast]; ring
    have htop : Tendsto (fun t : ℝ ↦ -((CY / 4) * t⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (CY / 4)).neg
    have hint := integrableOn_Ioi_deriv_of_nonneg hbot hder
      (fun t ht ↦ mul_nonneg (by positivity) (rpow_nonneg (hx0.trans ht).le _)) htop
    exact ⟨hint, (integral_Ioi_of_hasDerivAt_of_tendsto hbot hder hint htop).trans (by ring)⟩
  have hY_cont : ContinuousOn (besselYInt 0) (Ioi 0) :=
    fun t (ht : 0 < t) ↦ (contDiffAt_besselYInt 0 ht).continuousAt.continuousWithinAt
  have hZ'_cont : ContinuousOn Z' (Ioi 0) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
      ((continuous_sqrt.continuousOn.mul hY_cont).div
        (by fun_prop) fun _ (ht : 0 < _) ↦ by positivity) (mapsTo_univ _ _))).mul (by fun_prop)
  have hZ'_int1 : IntegrableOn Z' (Ioi 1) :=
    (hdom_int le_rfl).1.mono'
      ((hZ'_cont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_mem measurableSet_Ioi |>.mono fun _ (ht : 1 < _) ↦ hZ'_norm ht.le)
  let Z_inf : ℂ := Z 1 + ∫ t in Ioi (1 : ℝ), Z' t
  have hZ_tail : ∀ x : ℝ, 1 ≤ x → ‖Z x - Z_inf‖ ≤ (CY / 4) / x := fun x hx1 ↦ by
    have hftc : ∫ t in (1 : ℝ)..x, Z' t = Z x - Z 1 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hZ_deriv (lt_of_lt_of_le zero_lt_one ((uIcc_of_le hx1 ▸ ht).1)))
        ((hZ'_cont.mono fun _ ht ↦
          lt_of_lt_of_le zero_lt_one ((uIcc_of_le hx1 ▸ ht).1)).intervalIntegrable)
    have hunion : Ioc (1 : ℝ) x ∪ Ioi x = Ioi 1 := Ioc_union_Ioi_eq_Ioi hx1
    have hsplit : ∫ t in Ioi (1 : ℝ), Z' t = (∫ t in Ioc 1 x, Z' t) + ∫ t in Ioi x, Z' t := by
      rw [← hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hZ'_int1.mono_set (by rw [← hunion]; exact subset_union_left))
        (hZ'_int1.mono_set (by rw [← hunion]; exact subset_union_right))]
    rw [intervalIntegral.integral_of_le hx1] at hftc
    rw [show Z x - Z_inf = -(∫ t in Ioi x, Z' t) by dsimp only [Z_inf]; rw [hsplit, hftc]; ring,
      norm_neg]
    exact (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on (hZ'_int1.mono_set (Ioi_subset_Ioi hx1)).norm (hdom_int hx1).1
        measurableSet_Ioi fun _ (ht : x < _) ↦ hZ'_norm (hx1.trans ht.le)).trans_eq
        (hdom_int hx1).2)
  let W : ℂ := Z_inf * Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ))
  let α : ℝ := W.re
  let β : ℝ := -W.im
  have hW_eq : W = (α : ℂ) - Complex.I * (β : ℂ) := by apply Complex.ext <;> simp [α, β]
  refine ⟨α, β, CY / 4, by positivity, fun x hx1 ↦ ?_, ?_⟩
  · set Δ : ℂ := ((v x : ℂ) - Complex.I * (v' x : ℂ)) -
      W * Complex.exp (Complex.I * ((x - π / 4 : ℝ) : ℂ))
    have hΔ_eq : Δ = (Z x - Z_inf) * Complex.exp (Complex.I * (x : ℂ)) := by
      dsimp only [Δ, Z, W]
      rw [sub_mul, mul_assoc ((v x : ℂ) - Complex.I * (v' x : ℂ)), ← Complex.exp_add,
        show -Complex.I * (x : ℂ) + Complex.I * (x : ℂ) = 0 by ring, Complex.exp_zero, mul_one,
        mul_assoc Z_inf, ← Complex.exp_add]
      congr 2; congr 1; push_cast; ring
    have hΔ_norm : ‖Δ‖ ≤ (CY / 4) / x := by
      rw [hΔ_eq, norm_mul, show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hZ_tail x hx1
    set c : ℝ := cos (x - π / 4)
    set s : ℝ := sin (x - π / 4)
    have hW_exp : W * Complex.exp (Complex.I * ((x - π / 4 : ℝ) : ℂ)) =
        ((α * c + β * s : ℝ) : ℂ) - Complex.I * ((-α * s + β * c : ℝ) : ℂ) := by
      rw [hW_eq, show Complex.I * ((x - π / 4 : ℝ) : ℂ) =
        ((x - π / 4 : ℝ) : ℂ) * Complex.I by ring, Complex.exp_ofReal_mul_I]
      change ((α : ℂ) - Complex.I * (β : ℂ)) * ((c : ℂ) + (s : ℂ) * Complex.I) = _
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
      linear_combination (-(β : ℂ) * (s : ℂ)) * Complex.I_sq
    have hre : Δ.re = v x - (α * c + β * s) := by
      dsimp only [Δ]; rw [hW_exp]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero]
    have him : Δ.im = -(v' x - (-α * s + β * c)) := by
      dsimp only [Δ]; rw [hW_exp]
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, one_mul, mul_zero, zero_sub]
      ring
    have him_le : |v' x - (-α * s + β * c)| ≤ ‖Δ‖ := by
      rw [← abs_neg, ← him]; exact Complex.abs_im_le_norm Δ
    exact ⟨(hre ▸ Complex.abs_re_le_norm Δ).trans hΔ_norm, him_le.trans hΔ_norm⟩
  · have hZ_lim : Tendsto Z atTop (𝓝 Z_inf) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' (a := fun x : ℝ ↦ (CY / 4) * x⁻¹) ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul (CY / 4))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← div_eq_mul_inv]
      exact hZ_tail x hx1
    have hnorm_eq : ∀ x : ℝ, ‖Z x‖ ^ 2 = v x ^ 2 + v' x ^ 2 := fun x ↦ by
      dsimp only [Z]
      rw [norm_mul, show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have hinf_eq : ‖Z_inf‖ ^ 2 = α ^ 2 + β ^ 2 := by
      have hw : ‖W‖ = ‖Z_inf‖ := by
        dsimp only [W]
        rw [norm_mul, show Complex.I * ((π / 4 : ℝ) : ℂ) = ((π / 4 : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [← hw, hW_eq, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    simpa only [hnorm_eq, hinf_eq] using (hZ_lim.norm.pow 2)

private lemma exists_besselYInt_zero_envelope :
    (∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |√x * besselYInt 0 x - √(2 / π) * sin (x - π / 4)| ≤ C / x ∧
        |(1 / (2 * √x) * besselYInt 0 x + √x * deriv (besselYInt 0) x) -
          √(2 / π) * cos (x - π / 4)| ≤ C / x) ∧
      Tendsto (fun x : ℝ ↦ (√x * besselYInt 0 x) ^ 2 +
        (1 / (2 * √x) * besselYInt 0 x + √x * deriv (besselYInt 0) x) ^ 2)
        atTop (𝓝 (2 / π)) := by
  obtain ⟨α, β, C, hC, henv, hE0_lim⟩ := exists_besselYInt_zero_raw_envelope
  let v : ℝ → ℝ := fun x ↦ √x * besselYInt 0 x
  let v' : ℝ → ℝ := fun x ↦ 1 / (2 * √x) * besselYInt 0 x + √x * deriv (besselYInt 0) x
  have hβ : β = √(2 / π) := by
    let u : ℝ → ℝ := fun x ↦ √x * besselJ 0 x
    let u' : ℝ → ℝ := fun x ↦ 1 / (2 * √x) * besselJ 0 x - √x * besselJ 1 x
    let u₀ : ℝ → ℝ := fun x ↦ √(2 / π) * cos (x - π / 4)
    let u₀' : ℝ → ℝ := fun x ↦ -√(2 / π) * sin (x - π / 4)
    let v₀ : ℝ → ℝ := fun x ↦ α * cos (x - π / 4) + β * sin (x - π / 4)
    let v₀' : ℝ → ℝ := fun x ↦ -α * sin (x - π / 4) + β * cos (x - π / 4)
    have hu_lim : Tendsto (fun x : ℝ ↦ u x - u₀ x) atTop (𝓝 0) := by
      simpa [u, u₀] using tendsto_sqrt_mul_besselJ_sub_cos (ν := 0) (by norm_num)
    have hu'_lim : Tendsto (fun x : ℝ ↦ u' x - u₀' x) atTop (𝓝 0) := by
      have h1 := tendsto_sqrt_mul_besselJ_sub_cos (ν := 1) (by norm_num)
      have h0 : Tendsto (fun x : ℝ ↦ 1 / (2 * √x) * besselJ 0 x) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun x : ℝ ↦ (1 / 2 : ℝ) * (√x)⁻¹) ?_
          (by simpa using (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul (1 / 2 : ℝ))
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_one, abs_mul, abs_of_pos two_pos,
          abs_of_pos (sqrt_pos.mpr hx0)]
        have hJ : |besselJ 0 x| ≤ 1 := by simpa using abs_besselJ_int_le_one 0 x
        exact (mul_le_of_le_one_right (by positivity) hJ).trans_eq (by ring)
      have hsub := h0.sub h1
      rw [sub_zero] at hsub
      refine hsub.congr fun x ↦ ?_
      dsimp only [u', u₀']
      rw [show x - (1 : ℝ) * π / 2 - π / 4 = (x - π / 4) - π / 2 by ring, cos_sub_pi_div_two]
      ring
    have hv_lim : Tendsto (fun x : ℝ ↦ v x - v₀ x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x : ℝ ↦ C * x⁻¹) ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul C)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
      rw [Real.norm_eq_abs, ← div_eq_mul_inv]; exact (henv x hx1).1
    have hv'_lim : Tendsto (fun x : ℝ ↦ v' x - v₀' x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x : ℝ ↦ C * x⁻¹) ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul C)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
      rw [Real.norm_eq_abs, ← div_eq_mul_inv]; exact (henv x hx1).2
    have hbd_u₀ : ∀ x, |u₀ x| ≤ √(2 / π) := fun x ↦ by
      dsimp [u₀]; rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
    have hbd_u₀' : ∀ x, |u₀' x| ≤ √(2 / π) := fun x ↦ by
      dsimp [u₀']; rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)
    have hbd_v₀ : ∀ x, |v₀ x| ≤ |α| + |β| := fun x ↦ by
      dsimp [v₀]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      · exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
      · exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    have hbd_v₀' : ∀ x, |v₀' x| ≤ |α| + |β| := fun x ↦ by
      dsimp [v₀']; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [neg_mul, abs_neg, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
      · rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    have hw_diff := (tendsto_mul_sub_of_bounded hu_lim hv'_lim hbd_u₀ hbd_v₀').sub
      (tendsto_mul_sub_of_bounded hu'_lim hv_lim hbd_u₀' hbd_v₀)
    rw [sub_zero] at hw_diff
    have hw_exact : ∀ x : ℝ, 0 < x → u x * v' x - u' x * v x = 2 / π := fun x hx ↦ by
      have hs : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
      have hw := wronskian_besselJ_besselYInt 0 hx
      rw [Int.cast_zero, deriv_besselJ_zero] at hw
      dsimp only [u, u', v, v']
      have halg : √x * besselJ 0 x * (1 / (2 * √x) * besselYInt 0 x + √x * deriv (besselYInt 0) x) -
          (1 / (2 * √x) * besselJ 0 x - √x * besselJ 1 x) * (√x * besselYInt 0 x) =
          x * (besselJ 0 x * deriv (besselYInt 0) x - -besselJ 1 x * besselYInt 0 x) := by
        field_simp [hs]; rw [sq_sqrt hx.le]; ring
      rw [halg, hw]; field_simp [hx.ne', pi_ne_zero]
    have hw_trig : ∀ x : ℝ, u₀ x * v₀' x - u₀' x * v₀ x = √(2 / π) * β := fun x ↦ by
      dsimp only [u₀, u₀', v₀, v₀']
      linear_combination (√(2 / π) * β) * cos_sq_add_sin_sq (x - π / 4)
    have hzero : Tendsto (fun _ : ℝ ↦ (2 / π - √(2 / π) * β : ℝ)) atTop (𝓝 0) :=
      hw_diff.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ by
        dsimp only
        rw [show u x * v' x - u₀ x * v₀' x - (u' x * v x - u₀' x * v₀ x) =
          (u x * v' x - u' x * v x) - (u₀ x * v₀' x - u₀' x * v₀ x) by ring,
          hw_exact x hx, hw_trig x])
    have heq : 2 / π - √(2 / π) * β = 0 := tendsto_nhds_unique tendsto_const_nhds hzero
    have hsq : √(2 / π) * √(2 / π) = 2 / π := mul_self_sqrt (by positivity)
    exact mul_left_cancel₀ (sqrt_pos.mpr (div_pos two_pos pi_pos)).ne' (by linarith)
  have hα : α = 0 := by
    have hq_lim : Tendsto (fun x : ℝ ↦ 1 + 1 / (4 * x ^ 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun x : ℝ ↦ (4 * x ^ 2)⁻¹) atTop (𝓝 0) :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop four_pos).inv_tendsto_atTop
      simpa [one_div] using tendsto_const_nhds.add h0
    have hdiv_lim : Tendsto (fun x : ℝ ↦ (v x ^ 2 + v' x ^ 2) / (1 + 1 / (4 * x ^ 2)))
        atTop (𝓝 (α ^ 2 + β ^ 2)) := by
      have hdiv := hE0_lim.div hq_lim one_ne_zero
      rwa [div_one] at hdiv
    have hle : α ^ 2 + β ^ 2 ≤ 2 / π := le_of_tendsto hdiv_lim
      (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ by
        have hq1 : 1 ≤ 1 + 1 / (4 * x ^ 2) := by linarith [show 0 ≤ 1 / (4 * x ^ 2) by positivity]
        calc (v x ^ 2 + v' x ^ 2) / (1 + 1 / (4 * x ^ 2))
            = v x ^ 2 / (1 + 1 / (4 * x ^ 2)) + v' x ^ 2 / (1 + 1 / (4 * x ^ 2)) := add_div _ _ _
          _ ≤ v x ^ 2 + v' x ^ 2 / (1 + 1 / (4 * x ^ 2)) :=
              add_le_add_left (div_le_self (sq_nonneg _) hq1) _
          _ ≤ 2 / π := sonin_recip_besselYInt_zero_le hx)
    rw [hβ, sq_sqrt (by positivity)] at hle
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg α))
  rw [hα, hβ] at henv hE0_lim
  simp only [zero_mul, zero_add, neg_zero, zero_pow two_ne_zero,
    sq_sqrt (by positivity : 0 ≤ 2 / π)] at henv hE0_lim
  exact ⟨⟨C, hC, henv⟩, hE0_lim⟩

/-- Exact Sonin–Pólya energy limit for `Real.besselYInt 0`: writing `v(x) = √x Y_0(x)`,
`v(x)^2 + v'(x)^2 → 2 / π` as `x → +∞`. -/
theorem tendsto_sonin_besselYInt_zero_atTop :
    Tendsto
      (fun x : ℝ ↦
        (Real.sqrt x * Real.besselYInt 0 x) ^ 2 +
          (1 / (2 * Real.sqrt x) * Real.besselYInt 0 x +
            Real.sqrt x * deriv (Real.besselYInt 0) x) ^ 2)
      atTop (𝓝 (2 / Real.pi)) :=
  exists_besselYInt_zero_envelope.2

private lemma exists_abs_besselYInt_natCast_sub_sin_le :
    ∀ m : ℕ, ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |besselYInt m x - √(2 / (π * x)) * sin (x - (m : ℝ) * π / 2 - π / 4)| ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨⟨C₀, hC₀, henv⟩, _⟩ := exists_besselYInt_zero_envelope
  have hbase0 : ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |besselYInt (0 : ℕ) x - √(2 / (π * x)) * sin (x - ((0 : ℕ) : ℝ) * π / 2 - π / 4)| ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
    refine ⟨C₀, hC₀, fun x hx1 ↦ ?_⟩
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hs : 0 < √x := sqrt_pos.mpr hx0
    have h1 := div_le_div_of_nonneg_right (henv x hx1).1 hs.le
    have hlhs : (√x * besselYInt 0 x - √(2 / π) * sin (x - π / 4)) / √x =
        besselYInt 0 x - √(2 / (π * x)) * sin (x - π / 4) := by
      rw [sub_div, mul_div_cancel_left₀ _ hs.ne', mul_div_right_comm, ← sqrt_div (by positivity),
        div_div]
    have hrhs : C₀ / x / √x = C₀ * x ^ (-(3 / 2 : ℝ)) := by
      rw [div_div, mul_sqrt_eq_rpow_three_halves hx0, div_eq_mul_inv, ← rpow_neg hx0.le]
    calc |besselYInt (0 : ℕ) x - √(2 / (π * x)) * sin (x - ((0 : ℕ) : ℝ) * π / 2 - π / 4)|
        = |besselYInt 0 x - √(2 / (π * x)) * sin (x - π / 4)| := by push_cast; simp
      _ = |(√x * besselYInt 0 x - √(2 / π) * sin (x - π / 4)) / √x| := by rw [hlhs]
      _ = |√x * besselYInt 0 x - √(2 / π) * sin (x - π / 4)| / √x := by rw [abs_div, abs_of_pos hs]
      _ ≤ C₀ / x / √x := h1
      _ = C₀ * x ^ (-(3 / 2 : ℝ)) := hrhs
  have hbase1 : ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |besselYInt (1 : ℕ) x - √(2 / (π * x)) * sin (x - ((1 : ℕ) : ℝ) * π / 2 - π / 4)| ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
    obtain ⟨CY0, hCY0, hY0⟩ := exists_abs_besselYInt_le_rpow_neg_half 0
    refine ⟨CY0 / 2 + C₀, by positivity, fun x hx1 ↦ ?_⟩
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hs : 0 < √x := sqrt_pos.mpr hx0
    have hY1_eq : besselYInt (1 : ℕ) x - √(2 / (π * x)) * sin (x - ((1 : ℕ) : ℝ) * π / 2 - π / 4) =
        (1 / (2 * x)) * besselYInt 0 x -
          ((1 / (2 * √x) * besselYInt 0 x + √x * deriv (besselYInt 0) x) -
            √(2 / π) * cos (x - π / 4)) / √x := by
      push_cast
      rw [one_mul, show x - π / 2 - π / 4 = (x - π / 4) - π / 2 by ring, sin_sub_pi_div_two,
        ← neg_neg (besselYInt 1 x), ← deriv_besselYInt_zero hx0,
        show √(2 / (π * x)) = √(2 / π) / √x by rw [← sqrt_div (by positivity), div_div],
        sub_div, add_div, mul_div_cancel_left₀ _ hs.ne', mul_div_right_comm, div_div,
        mul_assoc 2 √x √x, mul_self_sqrt hx0.le]
      ring
    rw [hY1_eq]
    have ht1 : |(1 / (2 * x)) * besselYInt 0 x| ≤ (CY0 / 2) * x ^ (-(3 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * x))]
      calc 1 / (2 * x) * |besselYInt 0 x|
          ≤ 1 / (2 * x) * (CY0 * x ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hY0 x hx1) (by positivity)
        _ = (CY0 / 2) * (x ^ (-1 : ℝ) * x ^ (-(1 / 2 : ℝ))) := by rw [rpow_neg_one]; ring
        _ = (CY0 / 2) * x ^ (-(3 / 2 : ℝ)) := by rw [← rpow_add hx0]; norm_num
    have ht2 : |((1 / (2 * √x) * besselYInt 0 x + √x * deriv (besselYInt 0) x) -
          √(2 / π) * cos (x - π / 4)) / √x| ≤ C₀ * x ^ (-(3 / 2 : ℝ)) := by
      rw [abs_div, abs_of_pos hs]
      refine (div_le_div_of_nonneg_right (henv x hx1).2 hs.le).trans_eq ?_
      rw [div_div, mul_sqrt_eq_rpow_three_halves hx0, div_eq_mul_inv, ← rpow_neg hx0.le]
    exact (abs_sub _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hpair : ∀ m : ℕ,
      (∃ C > 0, ∀ x : ℝ, 1 ≤ x →
        |besselYInt m x - √(2 / (π * x)) * sin (x - (m : ℝ) * π / 2 - π / 4)| ≤
          C * x ^ (-(3 / 2 : ℝ))) ∧
      (∃ C > 0, ∀ x : ℝ, 1 ≤ x →
        |besselYInt (m + 1 : ℕ) x -
          √(2 / (π * x)) * sin (x - ((m + 1 : ℕ) : ℝ) * π / 2 - π / 4)| ≤
          C * x ^ (-(3 / 2 : ℝ))) := fun m ↦ by
    induction m with
    | zero => exact ⟨hbase0, hbase1⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨Cm, hCm, hbd_m⟩ := ih.1
      obtain ⟨CY1, hCY1, hY1⟩ := exists_abs_besselYInt_le_rpow_neg_half ((m + 1 : ℕ) : ℤ)
      refine ⟨2 * ((m + 1 : ℕ) : ℝ) * CY1 + Cm, by positivity, fun x hx1 ↦ ?_⟩
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have hrec := besselYInt_sub_one_add ((m + 1 : ℕ) : ℤ) hx0
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
        show ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) by omega] at hrec
      have hm2 : besselYInt ((m + 2 : ℕ) : ℤ) x =
          2 * ((m + 1 : ℕ) : ℝ) / x * besselYInt ((m + 1 : ℕ) : ℤ) x - besselYInt m x := by
        push_cast at hrec ⊢; linarith
      have hphase : sin (x - ((m + 2 : ℕ) : ℝ) * π / 2 - π / 4) =
          -sin (x - (m : ℝ) * π / 2 - π / 4) := by
        rw [show x - ((m + 2 : ℕ) : ℝ) * π / 2 - π / 4 =
          (x - (m : ℝ) * π / 2 - π / 4) - π by push_cast; ring, sin_sub_pi]
      rw [show besselYInt ((m + 2 : ℕ) : ℤ) x -
          √(2 / (π * x)) * sin (x - ((m + 2 : ℕ) : ℝ) * π / 2 - π / 4) =
        2 * ((m + 1 : ℕ) : ℝ) / x * besselYInt ((m + 1 : ℕ) : ℤ) x -
          (besselYInt m x - √(2 / (π * x)) * sin (x - (m : ℝ) * π / 2 - π / 4)) by
        rw [hm2, hphase]; ring]
      have ht1 : |2 * ((m + 1 : ℕ) : ℝ) / x * besselYInt ((m + 1 : ℕ) : ℤ) x| ≤
          (2 * ((m + 1 : ℕ) : ℝ) * CY1) * x ^ (-(3 / 2 : ℝ)) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ((m + 1 : ℕ) : ℝ) / x)]
        calc 2 * ((m + 1 : ℕ) : ℝ) / x * |besselYInt ((m + 1 : ℕ) : ℤ) x|
            ≤ 2 * ((m + 1 : ℕ) : ℝ) / x * (CY1 * x ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (hY1 x hx1) (by positivity)
          _ = (2 * ((m + 1 : ℕ) : ℝ) * CY1) * (x ^ (-1 : ℝ) * x ^ (-(1 / 2 : ℝ))) := by
              rw [rpow_neg_one]; ring
          _ = (2 * ((m + 1 : ℕ) : ℝ) * CY1) * x ^ (-(3 / 2 : ℝ)) := by
              rw [← rpow_add hx0]; norm_num
      exact (abs_sub _ _).trans ((add_le_add ht1 (hbd_m x hx1)).trans_eq (by ring))
  exact fun m ↦ (hpair m).1

/-- **Large-argument asymptotic of `Real.besselYInt`**: for every integer order `n : ℤ`, there
exists `C > 0` such that for all `x ≥ 1`,
`|Y_n(x) - √(2 / (π x)) sin(x - n π / 2 - π / 4)| ≤ C * x ^ (-3 / 2)`. -/
theorem exists_abs_besselYInt_sub_sin_le (n : ℤ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |Real.besselYInt n x -
        Real.sqrt (2 / (Real.pi * x)) * Real.sin (x - (n : ℝ) * Real.pi / 2 - Real.pi / 4)| ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using exists_abs_besselYInt_natCast_sub_sin_le m
  · obtain ⟨C, hC, hbd⟩ := exists_abs_besselYInt_natCast_sub_sin_le m
    refine ⟨C, hC, fun x hx1 ↦ ?_⟩
    rw [besselYInt_neg_int, zpow_natCast, Int.cast_neg, Int.cast_natCast,
      show x - -(m : ℝ) * π / 2 - π / 4 = (x - (m : ℝ) * π / 2 - π / 4) + (m : ℝ) * π by ring,
      sin_add_nat_mul_pi,
      show (-1 : ℝ) ^ m * besselYInt m x -
        √(2 / (π * x)) * ((-1 : ℝ) ^ m * sin (x - (m : ℝ) * π / 2 - π / 4)) =
        (-1 : ℝ) ^ m * (besselYInt m x - √(2 / (π * x)) * sin (x - (m : ℝ) * π / 2 - π / 4)) by
        ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hbd x hx1

private lemma exists_abs_besselJ_int_sub_cos_le (n : ℤ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |besselJ (n : ℝ) x - √(2 / (π * x)) * cos (x - (n : ℝ) * π / 2 - π / 4)| ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [Int.cast_natCast]
    exact exists_abs_besselJ_sub_cos_le (by linarith [m.cast_nonneg (α := ℝ)])
  · obtain ⟨C, hC, hbd⟩ := exists_abs_besselJ_sub_cos_le
      (ν := (m : ℝ)) (by linarith [m.cast_nonneg (α := ℝ)])
    refine ⟨C, hC, fun x hx1 ↦ ?_⟩
    rw [besselJ_neg_int, zpow_natCast, Int.cast_neg, Int.cast_natCast,
      show x - -(m : ℝ) * π / 2 - π / 4 = (x - (m : ℝ) * π / 2 - π / 4) + (m : ℝ) * π by ring,
      cos_add_nat_mul_pi,
      show (-1 : ℝ) ^ m * besselJ (m : ℝ) x -
        √(2 / (π * x)) * ((-1 : ℝ) ^ m * cos (x - (m : ℝ) * π / 2 - π / 4)) =
        (-1 : ℝ) ^ m * (besselJ (m : ℝ) x -
          √(2 / (π * x)) * cos (x - (m : ℝ) * π / 2 - π / 4)) by ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hbd x hx1

end Real

namespace Complex

/-- **Large-argument asymptotic of `Complex.hankelH1Int`**: for every integer order `n : ℤ`, there
exists `C > 0` such that for all `x ≥ 1`,
`‖H_n^{(1)}(x) - √(2 / (π x)) exp(i (x - n π / 2 - π / 4))‖ ≤ C * x ^ (-3 / 2)`. -/
theorem exists_norm_hankelH1Int_sub_exp_le (n : ℤ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      ‖Complex.hankelH1Int n x -
        (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
          Complex.exp (Complex.I * ((x - (n : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ))‖ ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨CJ, hCJ, hJ⟩ := Real.exists_abs_besselJ_int_sub_cos_le n
  obtain ⟨CY, hCY, hY⟩ := Real.exists_abs_besselYInt_sub_sin_le n
  refine ⟨CJ + CY, add_pos hCJ hCY, fun x hx1 ↦ ?_⟩
  set θ : ℝ := x - (n : ℝ) * Real.pi / 2 - Real.pi / 4
  have hsplit : hankelH1Int n x -
        (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * (θ : ℂ)) =
      ((Real.besselJ (n : ℝ) x - Real.sqrt (2 / (Real.pi * x)) * Real.cos θ : ℝ) : ℂ) +
        I * ((Real.besselYInt n x - Real.sqrt (2 / (Real.pi * x)) * Real.sin θ : ℝ) : ℂ) := by
    rw [hankelH1Int_def, show I * (θ : ℂ) = (θ : ℂ) * I by ring, exp_ofReal_mul_I]
    push_cast; ring
  rw [hsplit]
  calc ‖((Real.besselJ (n : ℝ) x - Real.sqrt (2 / (Real.pi * x)) * Real.cos θ : ℝ) : ℂ) +
        I * ((Real.besselYInt n x - Real.sqrt (2 / (Real.pi * x)) * Real.sin θ : ℝ) : ℂ)‖
      ≤ ‖((Real.besselJ (n : ℝ) x - Real.sqrt (2 / (Real.pi * x)) * Real.cos θ : ℝ) : ℂ)‖ +
          ‖I * ((Real.besselYInt n x - Real.sqrt (2 / (Real.pi * x)) * Real.sin θ : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ = |Real.besselJ (n : ℝ) x - Real.sqrt (2 / (Real.pi * x)) * Real.cos θ| +
          |Real.besselYInt n x - Real.sqrt (2 / (Real.pi * x)) * Real.sin θ| := by
        rw [norm_real, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (CJ + CY) * x ^ (-(3 / 2 : ℝ)) := by linear_combination add_le_add (hJ x hx1) (hY x hx1)

/-- **Large-argument asymptotic of `Complex.hankelH2Int`**: for every integer order `n : ℤ`, there
exists `C > 0` such that for all `x ≥ 1`,
`‖H_n^{(2)}(x) - √(2 / (π x)) exp(-i (x - n π / 2 - π / 4))‖ ≤ C * x ^ (-3 / 2)`. -/
theorem exists_norm_hankelH2Int_sub_exp_le (n : ℤ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      ‖Complex.hankelH2Int n x -
        (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
          Complex.exp (-Complex.I * ((x - (n : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ))‖ ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_hankelH1Int_sub_exp_le n
  refine ⟨C, hC, fun x hx1 ↦ ?_⟩
  set θ : ℝ := x - (n : ℝ) * Real.pi / 2 - Real.pi / 4
  have hstar : hankelH2Int n x -
        (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (-I * (θ : ℂ)) =
      star (hankelH1Int n x - (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * (θ : ℂ))) := by
    rw [star_sub, star_hankelH1Int, star_mul', star_def, conj_ofReal, ← exp_conj]
    simp
  rw [hstar, norm_star]
  exact hbd x hx1

/-! ### Section 4: Two-Dimensional Outgoing Hankel Far-Field Expansion -/

private lemma norm_exp_I_mul_ofReal_sub_le (α β : ℝ) :
    ‖exp (I * (α : ℂ)) - exp (I * (β : ℂ))‖ ≤ |α - β| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ exp (I * (s : ℂ))) (exp (I * (t : ℂ)) * I) t :=
    fun t ↦ by simpa [mul_comm] using (((hasDerivAt_id' t).ofReal_comp).const_mul I).cexp
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ by
      rw [norm_mul, norm_I, mul_one, mul_comm, norm_exp_ofReal_mul_I])
    convex_univ (mem_univ β) (mem_univ α)
  simpa [Real.norm_eq_abs] using hle

private lemma farField_geom_bounds {M : ℝ} (hM : 0 ≤ M) {x y : EuclideanSpace ℝ (Fin 2)}
    (hy : ‖y‖ ≤ M) (hx : 2 * M + 1 ≤ ‖x‖) :
    let r : ℝ := ‖x‖
    let ρ : ℝ := dist x y
    let s : ℝ := @inner ℝ _ _ (r⁻¹ • x) y
    1 ≤ r ∧ r / 2 ≤ ρ ∧ |ρ - (r - s)| ≤ M ^ 2 / r ∧
      |(Real.sqrt ρ)⁻¹ - (Real.sqrt r)⁻¹| ≤ Real.sqrt 2 * M * r ^ (-(3 / 2 : ℝ)) := by
  intro r ρ s
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hρ_norm : ρ = ‖x - y‖ := dist_eq_norm x y
  have hρ_ge : r / 2 ≤ ρ := by
    have htri := norm_sub_norm_le x y
    rw [← hρ_norm] at htri; linarith [hy]
  have hρ0 : 0 < ρ := (half_pos hr0).trans_le hρ_ge
  have hs_abs : |s| ≤ ‖y‖ := by
    have hcs := abs_real_inner_le_norm (r⁻¹ • x) y
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), inv_mul_cancel₀ hr0.ne',
      one_mul] at hcs
  have hphase_geom : |ρ - (r - s)| ≤ M ^ 2 / r := by
    have hinner : r * s = @inner ℝ _ _ x y := by
      dsimp only [s]; rw [real_inner_smul_left, mul_inv_cancel_left₀ hr0.ne']
    have hsq_id : (ρ - (r - s)) * (ρ + (r - s)) = ‖y‖ ^ 2 - s ^ 2 := by
      have hn := norm_sub_sq_real x y; rw [← hρ_norm, ← hinner] at hn; linear_combination hn
    have hnonneg : 0 ≤ ‖y‖ ^ 2 - s ^ 2 :=
      sub_nonneg.mpr (sq_le_sq.mpr (hs_abs.trans (le_abs_self _)))
    have hden_ge : r ≤ ρ + (r - s) := by
      linarith [(le_abs_self s).trans (hs_abs.trans hy)]
    have hden_pos : 0 < ρ + (r - s) := hr0.trans_le hden_ge
    rw [abs_of_nonneg (nonneg_of_mul_nonneg_left (hnonneg.trans_eq hsq_id.symm) hden_pos),
      show ρ - (r - s) = (‖y‖ ^ 2 - s ^ 2) / (ρ + (r - s)) by
        field_simp [hden_pos.ne']; exact hsq_id]
    calc (‖y‖ ^ 2 - s ^ 2) / (ρ + (r - s))
        ≤ M ^ 2 / (ρ + (r - s)) := by
          gcongr
          linarith [pow_le_pow_left₀ (norm_nonneg y) hy 2, sq_nonneg s]
      _ ≤ M ^ 2 / r := div_le_div_of_nonneg_left (sq_nonneg M) hr0 hden_ge
  have hamp : |(Real.sqrt ρ)⁻¹ - (Real.sqrt r)⁻¹| ≤ Real.sqrt 2 * M * r ^ (-(3 / 2 : ℝ)) := by
    have hsρ : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    have hsum_pos : 0 < Real.sqrt r + Real.sqrt ρ := add_pos hsr hsρ
    have hden_pos : 0 < Real.sqrt ρ * Real.sqrt r * (Real.sqrt r + Real.sqrt ρ) :=
      mul_pos (mul_pos hsρ hsr) hsum_pos
    have hrat : (Real.sqrt ρ)⁻¹ - (Real.sqrt r)⁻¹ =
        (r - ρ) / (Real.sqrt ρ * Real.sqrt r * (Real.sqrt r + Real.sqrt ρ)) := by
      field_simp [hsρ.ne', hsr.ne', hsum_pos.ne']
      nlinarith [Real.sq_sqrt hr0.le, Real.sq_sqrt hρ0.le]
    have hden_ge : (Real.sqrt 2)⁻¹ * r ^ (3 / 2 : ℝ) ≤
        Real.sqrt ρ * Real.sqrt r * (Real.sqrt r + Real.sqrt ρ) := by
      have h1 : Real.sqrt r / Real.sqrt 2 ≤ Real.sqrt ρ := by
        rw [← Real.sqrt_div hr0.le]; exact Real.sqrt_le_sqrt hρ_ge
      have h2 : Real.sqrt r ≤ Real.sqrt r + Real.sqrt ρ := le_add_of_nonneg_right hsρ.le
      calc (Real.sqrt 2)⁻¹ * r ^ (3 / 2 : ℝ)
          = (Real.sqrt 2)⁻¹ * (r * Real.sqrt r) := by rw [mul_sqrt_eq_rpow_three_halves hr0]
        _ = Real.sqrt r / Real.sqrt 2 * Real.sqrt r * Real.sqrt r := by
            linear_combination -(Real.sqrt 2)⁻¹ * Real.sqrt r * Real.mul_self_sqrt hr0.le
        _ ≤ Real.sqrt ρ * Real.sqrt r * (Real.sqrt r + Real.sqrt ρ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 hsr.le) h2 hsr.le
              (mul_nonneg hsρ.le hsr.le)
    have hρ_sub_r : |ρ - r| ≤ M := by
      rw [hρ_norm]; exact (abs_norm_sub_norm_le (x - y) x).trans (by simp [hy])
    have hlow_pos : 0 < (Real.sqrt 2)⁻¹ * r ^ (3 / 2 : ℝ) :=
      mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr two_pos)) (Real.rpow_pos_of_pos hr0 _)
    rw [hrat, abs_div, abs_sub_comm, abs_of_pos hden_pos]
    calc |ρ - r| / (Real.sqrt ρ * Real.sqrt r * (Real.sqrt r + Real.sqrt ρ))
        ≤ M / ((Real.sqrt 2)⁻¹ * r ^ (3 / 2 : ℝ)) := div_le_div₀ hM hρ_sub_r hlow_pos hden_ge
      _ = Real.sqrt 2 * M * r ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg hr0.le, div_eq_mul_inv, mul_inv, inv_inv]; ring
  exact ⟨hr1, hρ_ge, hphase_geom, hamp⟩

/-- **Two-dimensional outgoing Hankel far-field expansion**: for every wavenumber `k > 0` and
radius `M ≥ 0`, there exists `C > 0` such that for all `y ∈ ℝ²` with `‖y‖ ≤ M` and `x ∈ ℝ²` with
`‖x‖ ≥ max (2 M + 1) (2 / k)`, `H_0^{(1)}(k dist x y)` is approximated within `C * ‖x‖ ^ (-3 / 2)`
by `√(2 / (π k)) e^{-i π / 4} (e^{i k ‖x‖} / √‖x‖) e^{-i k (x / ‖x‖) · y}`. -/
theorem exists_norm_hankelH1Int_zero_dist_sub_farField_le {k M : ℝ} (hk : 0 < k) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖y‖ ≤ M → max (2 * M + 1) (2 / k) ≤ ‖x‖ →
        ‖Complex.hankelH1Int 0 (k * dist x y) -
          (Real.sqrt (2 / (Real.pi * k)) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
            (Complex.exp (Complex.I * ((k * ‖x‖ : ℝ) : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) *
            Complex.exp (-Complex.I * ((k * @inner ℝ _ _ (‖x‖⁻¹ • x) y : ℝ) : ℂ))‖ ≤
          C * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨CH, hCH, hH⟩ := exists_norm_hankelH1Int_sub_exp_le 0
  let A : ℝ := Real.sqrt (2 / (Real.pi * k))
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  let C : ℝ := CH * (k / 2) ^ (-(3 / 2 : ℝ)) + A * Real.sqrt 2 * M + A * k * M ^ 2
  have hC_pos : 0 < C := by
    have h1 : 0 < CH * (k / 2) ^ (-(3 / 2 : ℝ)) :=
      mul_pos hCH (Real.rpow_pos_of_pos (half_pos hk) _)
    have h2 : 0 ≤ A * Real.sqrt 2 * M + A * k * M ^ 2 := by positivity
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun x y hy hx ↦ ?_⟩
  obtain ⟨hr1, hρ_ge, hphase_geom, hamp⟩ :=
    farField_geom_bounds hM hy ((le_max_left _ _).trans hx)
  set r : ℝ := ‖x‖
  set ρ : ℝ := dist x y
  set s : ℝ := @inner ℝ _ _ (r⁻¹ • x) y
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hρ0 : 0 < ρ := (half_pos hr0).trans_le hρ_ge
  have hkρ1 : 1 ≤ k * ρ := by
    have hkr : 2 ≤ r * k := (div_le_iff₀ hk).mp ((le_max_right _ _).trans hx)
    nlinarith [mul_le_mul_of_nonneg_left hρ_ge hk.le]
  let E_c : ℂ := (A : ℂ) * exp (-I * (Real.pi / 4))
  have hEc_norm : ‖E_c‖ = A := by
    dsimp only [E_c]
    rw [norm_mul, norm_real, Real.norm_of_nonneg hA_pos.le,
      show -I * ((Real.pi : ℂ) / 4) = ((-(Real.pi / 4) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one]
  let T₁ : ℂ := E_c * (exp (I * ((k * ρ : ℝ) : ℂ)) / (Real.sqrt ρ : ℂ))
  let T₂ : ℂ := E_c * (exp (I * ((k * ρ : ℝ) : ℂ)) / (Real.sqrt r : ℂ))
  let T₃ : ℂ := E_c * (exp (I * ((k * r : ℝ) : ℂ)) / (Real.sqrt r : ℂ)) *
    exp (-I * ((k * s : ℝ) : ℂ))
  have hT₁_eq : (Real.sqrt (2 / (Real.pi * (k * ρ))) : ℂ) *
      exp (I * ((k * ρ - (0 : ℤ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ)) = T₁ := by
    have hsq : Real.sqrt (2 / (Real.pi * (k * ρ))) = A / Real.sqrt ρ := by
      dsimp only [A]
      rw [show 2 / (Real.pi * (k * ρ)) = (2 / (Real.pi * k)) / ρ by ring,
        Real.sqrt_div (by positivity)]
    have hexp : exp (I * ((k * ρ - (0 : ℤ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ)) =
        exp (-I * (Real.pi / 4)) * exp (I * ((k * ρ : ℝ) : ℂ)) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [hsq, ofReal_div, hexp]; dsimp only [T₁, E_c]; ring
  have hb1 : ‖hankelH1Int 0 (k * ρ) - T₁‖ ≤
      (CH * (k / 2) ^ (-(3 / 2 : ℝ))) * r ^ (-(3 / 2 : ℝ)) := by
    rw [← hT₁_eq]
    have hkr_le : (k / 2) * r ≤ k * ρ := by linarith [mul_le_mul_of_nonneg_left hρ_ge hk.le]
    refine (hH (k * ρ) hkρ1).trans ?_
    calc CH * (k * ρ) ^ (-(3 / 2 : ℝ))
        ≤ CH * ((k / 2) * r) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (mul_pos (half_pos hk) hr0) hkr_le (by norm_num)) hCH.le
      _ = (CH * (k / 2) ^ (-(3 / 2 : ℝ))) * r ^ (-(3 / 2 : ℝ)) := by
          rw [Real.mul_rpow (half_pos hk).le hr0.le]; ring
  have hb2 : ‖T₁ - T₂‖ ≤ (A * Real.sqrt 2 * M) * r ^ (-(3 / 2 : ℝ)) := by
    have hdiff : T₁ - T₂ = E_c * exp (I * ((k * ρ : ℝ) : ℂ)) *
        (((Real.sqrt ρ)⁻¹ - (Real.sqrt r)⁻¹ : ℝ) : ℂ) := by
      dsimp only [T₁, T₂]; push_cast; ring
    rw [hdiff, norm_mul, norm_mul, hEc_norm,
      show I * ((k * ρ : ℝ) : ℂ) = ((k * ρ : ℝ) : ℂ) * I by ring, norm_exp_ofReal_mul_I, mul_one,
      norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hamp hA_pos.le).trans_eq (by ring)
  have hb3 : ‖T₂ - T₃‖ ≤ (A * k * M ^ 2) * r ^ (-(3 / 2 : ℝ)) := by
    have hdiff : T₂ - T₃ = (E_c / (Real.sqrt r : ℂ)) *
        (exp (I * ((k * ρ : ℝ) : ℂ)) - exp (I * ((k * (r - s) : ℝ) : ℂ))) := by
      dsimp only [T₂, T₃]
      have hexp : exp (I * ((k * r : ℝ) : ℂ)) * exp (-I * ((k * s : ℝ) : ℂ)) =
          exp (I * ((k * (r - s) : ℝ) : ℂ)) := by
        rw [← exp_add]; congr 1; push_cast; ring
      rw [mul_div_assoc', mul_assoc E_c, div_mul_eq_mul_div, hexp]; ring
    rw [hdiff, norm_mul, norm_div, hEc_norm, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r)]
    have hph : ‖exp (I * ((k * ρ : ℝ) : ℂ)) - exp (I * ((k * (r - s) : ℝ) : ℂ))‖ ≤
        k * M ^ 2 / r := by
      refine (norm_exp_I_mul_ofReal_sub_le (k * ρ) (k * (r - s))).trans ?_
      rw [← mul_sub, abs_mul, abs_of_pos hk]
      exact (mul_le_mul_of_nonneg_left hphase_geom hk.le).trans_eq (by ring)
    have hr32 : A / Real.sqrt r * (k * M ^ 2 / r) = (A * k * M ^ 2) * r ^ (-(3 / 2 : ℝ)) := by
      rw [div_mul_div_comm, mul_comm (Real.sqrt r) r, mul_sqrt_eq_rpow_three_halves hr0,
        div_eq_mul_inv, ← Real.rpow_neg hr0.le]
      ring
    exact (mul_le_mul_of_nonneg_left hph (div_nonneg hA_pos.le (Real.sqrt_nonneg r))).trans_eq hr32
  have htri : ‖hankelH1Int 0 (k * ρ) - T₃‖ ≤
      ‖hankelH1Int 0 (k * ρ) - T₁‖ + ‖T₁ - T₂‖ + ‖T₂ - T₃‖ := by
    calc ‖hankelH1Int 0 (k * ρ) - T₃‖
        = ‖(hankelH1Int 0 (k * ρ) - T₁) + (T₁ - T₂) + (T₂ - T₃)‖ := by ring_nf
      _ ≤ ‖(hankelH1Int 0 (k * ρ) - T₁) + (T₁ - T₂)‖ + ‖T₂ - T₃‖ := norm_add_le _ _
      _ ≤ ‖hankelH1Int 0 (k * ρ) - T₁‖ + ‖T₁ - T₂‖ + ‖T₂ - T₃‖ :=
          add_le_add_left (norm_add_le _ _) _
  exact htri.trans ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by dsimp [C]; ring))

/-- **Two-dimensional outgoing Helmholtz Green's function far-field expansion**: multiplying the
outgoing Hankel far-field asymptotic by `-(i / 4)` gives the leading amplitude
`-(1 + i) / (4 √(π k))` with uniform `O(‖x‖ ^ (-3 / 2))` remainder. -/
theorem exists_norm_neg_quarter_I_mul_hankelH1Int_zero_dist_sub_le
    {k M : ℝ} (hk : 0 < k) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖y‖ ≤ M → max (2 * M + 1) (2 / k) ≤ ‖x‖ →
        ‖-(Complex.I / 4) * Complex.hankelH1Int 0 (k * dist x y) -
          (-((1 + Complex.I) / (4 * (Real.sqrt (Real.pi * k) : ℂ)))) *
            (Complex.exp (Complex.I * ((k * ‖x‖ : ℝ) : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) *
            Complex.exp (-Complex.I * ((k * @inner ℝ _ _ (‖x‖⁻¹ • x) y : ℝ) : ℂ))‖ ≤
          C * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_hankelH1Int_zero_dist_sub_farField_le hk hM
  refine ⟨C / 4, by positivity, fun x y hy hx ↦ ?_⟩
  have hconst : -(I / 4) * ((Real.sqrt (2 / (Real.pi * k)) : ℂ) * exp (-I * (Real.pi / 4))) =
      -((1 + I) / (4 * (Real.sqrt (Real.pi * k) : ℂ))) := by
    have hexp : exp (-I * (Real.pi / 4)) =
        (Real.sqrt 2 / 2 : ℂ) - (Real.sqrt 2 / 2 : ℂ) * I := by
      rw [show -I * ((Real.pi : ℂ) / 4) = ((-(Real.pi / 4) : ℝ) : ℂ) * I by push_cast; ring,
        exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
      push_cast; ring
    have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt zero_le_two
    have hsp : (Real.sqrt (Real.pi * k) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hk)).ne'
    rw [Real.sqrt_div zero_le_two, ofReal_div, hexp]
    field_simp [hsp]
    linear_combination -((1 - I) * I) * hsq2 + 2 * I_sq
  have hfac : -(I / 4) * hankelH1Int 0 (k * dist x y) -
        (-((1 + I) / (4 * (Real.sqrt (Real.pi * k) : ℂ)))) *
          (exp (I * ((k * ‖x‖ : ℝ) : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) *
          exp (-I * ((k * @inner ℝ _ _ (‖x‖⁻¹ • x) y : ℝ) : ℂ)) =
      -(I / 4) * (hankelH1Int 0 (k * dist x y) -
        (Real.sqrt (2 / (Real.pi * k)) : ℂ) * exp (-I * (Real.pi / 4)) *
          (exp (I * ((k * ‖x‖ : ℝ) : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) *
          exp (-I * ((k * @inner ℝ _ _ (‖x‖⁻¹ • x) y : ℝ) : ℂ))) := by
    rw [← hconst]; ring
  rw [hfac, norm_mul, norm_neg, norm_div, norm_I, Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (hbd x y hy hx) (by norm_num)).trans_eq (by ring)

end Complex

end
