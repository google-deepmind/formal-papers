module

public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Invariants

/-!
# Hurwitz and Lacunary Mertens–Rolen Eisenstein Series Recurrences

This module develops the Hurwitz-normalized level-one Eisenstein series
$G_k = 2\zeta(k)\,E_k \in M_k(\mathrm{SL}_2(\mathbb{Z}))$ ($k \ge 3$), the elliptic
Laurent–Liouville coefficient-vanishing engine built from iterated derivatives of
`PeriodPair.weierstrassZeta`, Hurwitz's classical convolution recurrence for $G_{2n}$, the
Mertens–Rolen master two-parameter recurrence, the lacunary $1/3$-term recurrences of Romik and
Mertens–Rolen across all three even residue classes $6n + 2$, $6n$ (with sharpness of $2 \le n$ on
$\mathbb{Z}\rho + \mathbb{Z}$), and $6n + 4$, and explicit evaluations of $G_8, G_{10}, G_{12},
G_{14}$.

## Main declarations

- `ModularForm.eisensteinG`, `ModularForm.coe_eisensteinG`,
  `ModularForm.eisensteinG_eq_G_periodPair`, `ModularForm.eisensteinG_ne_zero`,
  `ModularForm.eisensteinG_eq_zero_of_odd`, `ModularForm.eisensteinG_four_apply`,
  `ModularForm.eisensteinG_six_apply`: the Hurwitz-normalized Eisenstein series
  $G_k = 2\zeta(k)\,E_k$.
- `PeriodPair.normalizedIteratedDerivZeta`, `PeriodPair.weierstrassZetaRegularPart`,
  `PeriodPair.normalizedIteratedDerivZetaRegular`,
  `PeriodPair.hasFPowerSeriesOnBall_normalizedIteratedDerivZetaRegular`,
  `PeriodPair.normalizedIteratedDerivZeta_eq_div_add_regular`,
  `PeriodPair.eq_const_and_coeff_eq_zero_of_periodic_punctured_eq`: normalized iterated Weierstrass
  $\zeta$-derivatives, Laurent decompositions around $0$, and elliptic Liouville vanishing.
- `PeriodPair.hurwitz_G_recurrence`, `PeriodPair.hurwitz_G_recurrence_antidiagonal`,
  `ModularForm.hurwitz_eisensteinG_recurrence`,
  `ModularForm.hurwitz_eisensteinG_recurrence_antidiagonal`: Hurwitz's quadratic recurrence.
- `PeriodPair.mertens_rolen_master_G_recurrence`,
  `ModularForm.mertens_rolen_master_eisensteinG_recurrence`: Mertens–Rolen two-parameter recurrence.
- `PeriodPair.mertens_rolen_six_mul_add_two_G_recurrence`,
  `PeriodPair.romik_six_mul_add_two_G_recurrence`,
  `ModularForm.mertens_rolen_six_mul_add_two_eisensteinG_recurrence`,
  `ModularForm.romik_six_mul_add_two_eisensteinG_recurrence`: weight-$(6n + 2)$ recurrences
  ($1 \le n$).
- `PeriodPair.mertens_rolen_six_mul_G_recurrence`,
  `PeriodPair.mertens_rolen_six_mul_G_one_ne_on_rho`,
  `ModularForm.mertens_rolen_six_mul_eisensteinG_recurrence`: weight-$6n$ recurrence ($2 \le n$)
  and sharpness at $n = 1$ on $\mathbb{Z}\rho + \mathbb{Z}$.
- `PeriodPair.mertens_rolen_six_mul_add_four_G_recurrence`,
  `ModularForm.mertens_rolen_six_mul_add_four_eisensteinG_recurrence`: weight-$(6n + 4)$ recurrence.
- `ModularForm.eisensteinG_eight_apply`, `ModularForm.eisensteinG_ten_apply`,
  `ModularForm.eisensteinG_twelve_apply`, `ModularForm.eisensteinG_fourteen_apply`: explicit
  polynomial formulas for $G_8, G_{10}, G_{12}, G_{14}$.

## References

* Liubomir Chiriac, Andrei Jorza, *Lacunary recurrences and 2-adic properties of Eisenstein
  series*, arXiv:2605.09738 (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Complex Filter PeriodPair Set Topology UpperHalfPlane
open scoped ENNReal MatrixGroups ModularForm NNReal Real

/-! ### 1. Hurwitz-Normalized Level-One Eisenstein Series `ModularForm.eisensteinG` -/

namespace ModularForm

/-- The Hurwitz-normalized level-one Eisenstein series $G_k(\tau) = 2\zeta(k)\,E_k(\tau) \in
M_k(\mathrm{SL}_2(\mathbb{Z}))$ for integer weight $k \ge 3$. -/
def eisensteinG {k : ℕ} (hk : 3 ≤ k) : ModularForm 𝒮ℒ k := (2 * riemannZeta k) • ModularForm.E hk

theorem eisensteinG_def {k : ℕ} (hk : 3 ≤ k) :
    eisensteinG hk = (2 * riemannZeta k) • ModularForm.E hk := (rfl)

@[simp, grind =]
theorem coe_eisensteinG {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    eisensteinG hk τ = 2 * riemannZeta k * ModularForm.E hk τ := (rfl)

/-- Pointwise bridge between `ModularForm.eisensteinG` on $\mathbb{H}$ and `PeriodPair.G` of
$\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem eisensteinG_eq_G_periodPair {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    eisensteinG hk τ = τ.periodPair.G k := (UpperHalfPlane.G_periodPair τ hk).symm

/-- For every even integer weight $k \ge 3$, `ModularForm.eisensteinG hk` is nonzero. -/
theorem eisensteinG_ne_zero {k : ℕ} (hk : 3 ≤ k) (heven : Even k) : eisensteinG hk ≠ 0 :=
  smul_ne_zero (mul_ne_zero two_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by norm_cast; omega)))
    (EisensteinSeries.E_ne_zero hk heven)

/-- For every odd integer weight $k \ge 3$, `ModularForm.eisensteinG hk` vanishes identically. -/
theorem eisensteinG_eq_zero_of_odd {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) : eisensteinG hk = 0 := by
  ext τ; rw [eisensteinG_eq_G_periodPair hk τ, τ.periodPair.G_eq_zero_of_odd k hodd]; rfl

private lemma riemannZeta_six_eq : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have hζ := riemannZeta_two_mul_nat (k := 3) (by decide)
  norm_num [Nat.factorial] at hζ; linear_combination hζ

/-- At weight $4$, $G_4 = \frac{\pi^4}{45}\,E_4$ as level-one modular forms. -/
theorem eisensteinG_four : eisensteinG (by decide : 3 ≤ 4) = ((Real.pi : ℂ) ^ 4 / 45) • E₄ := by
  ext τ; rw [coe_eisensteinG, show ((4 : ℕ) : ℂ) = 4 by norm_num, riemannZeta_four]
  change 2 * ((Real.pi : ℂ) ^ 4 / 90) * E₄ τ = ((Real.pi : ℂ) ^ 4 / 45) * E₄ τ; ring

/-- Pointwise relation $G_4(\tau) = \frac{\pi^4}{45}\,E_4(\tau)$ on $\mathbb{H}$. -/
theorem eisensteinG_four_apply (τ : ℍ) :
    eisensteinG (by decide : 3 ≤ 4) τ = ((Real.pi : ℂ) ^ 4 / 45) * E₄ τ :=
  congrArg (fun f : ModularForm 𝒮ℒ 4 ↦ f τ) eisensteinG_four

/-- At weight $6$, $G_6 = \frac{2\pi^6}{945}\,E_6$ as level-one modular forms. -/
theorem eisensteinG_six : eisensteinG (by decide : 3 ≤ 6) = (2 * (Real.pi : ℂ) ^ 6 / 945) • E₆ := by
  ext τ; rw [coe_eisensteinG, show ((6 : ℕ) : ℂ) = 6 by norm_num, riemannZeta_six_eq]
  change 2 * ((Real.pi : ℂ) ^ 6 / 945) * E₆ τ = (2 * (Real.pi : ℂ) ^ 6 / 945) * E₆ τ; ring

/-- Pointwise relation $G_6(\tau) = \frac{2\pi^6}{945}\,E_6(\tau)$ on $\mathbb{H}$. -/
theorem eisensteinG_six_apply (τ : ℍ) :
    eisensteinG (by decide : 3 ≤ 6) τ = (2 * (Real.pi : ℂ) ^ 6 / 945) * E₆ τ :=
  congrArg (fun f : ModularForm 𝒮ℒ 6 ↦ f τ) eisensteinG_six

end ModularForm

/-! ### 2. Scalar Power Series Calculus on Disks Centered at $0$ -/

section ScalarPowerSeries

private lemma hasFPowerSeriesOnBall_ofScalars_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0}
    (hr0 : 0 < r) (hsum : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 r where
  r_le := ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ by
    have hnorm : ‖((r' : ℝ) : ℂ)‖ < (r : ℝ) := by
      simpa [Complex.norm_real, NNReal.abs_eq] using (by exact_mod_cast hr' : (r' : ℝ) < (r : ℝ))
    apply FormalMultilinearSeries.le_radius_of_tendsto (l := 0)
    have ht := (hsum ((r' : ℝ) : ℂ) hnorm).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at ht; exact ht.congr fun n ↦ by simp
  r_pos := ENNReal.coe_pos.mpr hr0
  hasSum {y} hy := by
    rw [zero_add]
    exact (hsum y (by simpa [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] using hy)).congr_fun
      fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma hasFPowerSeriesOnBall_deriv_ofScalars {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0}
    (hf : HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 r) :
    HasFPowerSeriesOnBall (deriv f) (.ofScalars ℂ fun k : ℕ ↦ (k + 1 : ℂ) * c (k + 1)) 0 r := by
  have hfd := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).comp_hasFPowerSeriesOnBall hf.fderiv
  have hser : ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).compFormalMultilinearSeries
      (FormalMultilinearSeries.ofScalars ℂ c).derivSeries) =
      FormalMultilinearSeries.ofScalars ℂ fun k : ℕ ↦ (k + 1 : ℂ) * c (k + 1) := by
    ext k
    have hd := FormalMultilinearSeries.derivSeries_coeff_one
      (FormalMultilinearSeries.ofScalars (𝕜 := ℂ) ℂ c) k
    simp only [FormalMultilinearSeries.coeff_ofScalars, nsmul_eq_mul] at hd
    change (((FormalMultilinearSeries.ofScalars ℂ c).derivSeries.coeff k) 1) = _
    rw [hd, FormalMultilinearSeries.ofScalars_apply_eq]; simp
  rw [hser] at hfd; exact hfd.congr fun z _ ↦ by simp

private lemma hasFPowerSeriesOnBall_normalizedIteratedDeriv_ofScalars {f : ℂ → ℂ} {c : ℕ → ℂ}
    {r : ℝ≥0} (hf : HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 r) (m : ℕ) :
    HasFPowerSeriesOnBall (fun z ↦ ((m.factorial : ℂ)⁻¹) * iteratedDeriv m f z)
      (.ofScalars ℂ fun k : ℕ ↦ ((k + m).choose m : ℂ) * c (k + m)) 0 r := by
  induction m with
  | zero => simpa [Nat.factorial_zero, iteratedDeriv_zero] using hf
  | succ m ih =>
    have hsmul := (hasFPowerSeriesOnBall_deriv_ofScalars ih).const_smul
      (c := (((m + 1 : ℕ) : ℂ)⁻¹))
    rw [← FormalMultilinearSeries.ofScalars_smul] at hsmul
    have hcoeff : (((m + 1 : ℕ) : ℂ)⁻¹) •
        (fun k : ℕ ↦ (k + 1 : ℂ) * (((k + 1 + m).choose m : ℂ) * c (k + 1 + m))) =
        fun k : ℕ ↦ ((k + (m + 1)).choose (m + 1) : ℂ) * c (k + (m + 1)) := by
      ext k; simp only [Pi.smul_apply, smul_eq_mul]
      have hchoose : (k + m + 1).choose (m + 1) * (m + 1) = (k + m + 1).choose m * (k + 1) := by
        simpa [show k + m + 1 - m = k + 1 by omega] using Nat.choose_succ_right_eq (k + m + 1) m
      have hchoose' : ((k + m + 1).choose (m + 1) : ℂ) * (m + 1 : ℂ) =
          ((k + m + 1).choose m : ℂ) * (k + 1 : ℂ) := by exact_mod_cast hchoose
      have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rw [show k + 1 + m = k + m + 1 by omega, show k + (m + 1) = k + m + 1 by omega]
      push_cast at hm0 ⊢
      have hprod : ((k : ℂ) + 1) * (((k + m + 1).choose m : ℂ) * c (k + m + 1)) =
          ((m : ℂ) + 1) * (((k + m + 1).choose (m + 1) : ℂ) * c (k + m + 1)) := by
        linear_combination -c (k + m + 1) * hchoose'
      rw [hprod, inv_mul_cancel_left₀ hm0]
    rw [hcoeff] at hsmul; refine hsmul.congr fun z _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, iteratedDeriv_succ, deriv_const_mul_field,
      Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]; ring

private lemma hasSum_ofScalars_of_norm_lt {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0}
    (hf : HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 r) {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n : ℕ ↦ c n * z ^ n) (f z) := by
  have hs := hf.hasSum (y := z)
    (by simpa [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] using hz)
  rw [zero_add] at hs
  exact hs.congr_fun fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma summable_norm_ofScalars_of_norm_lt {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0}
    (hf : HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 r) {z : ℂ} (hz : ‖z‖ < r) :
    Summable fun n : ℕ ↦ ‖c n * z ^ n‖ :=
  (FormalMultilinearSeries.summable_norm_mul_pow (FormalMultilinearSeries.ofScalars ℂ c)
    (lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < r from hz)) hf.r_le)).congr
    fun n ↦ by simp

private lemma hasFPowerSeriesOnBall_mul_ofScalars {f g : ℂ → ℂ} {a b : ℕ → ℂ} {r : ℝ≥0}
    (hf : HasFPowerSeriesOnBall f (.ofScalars ℂ a) 0 r)
    (hg : HasFPowerSeriesOnBall g (.ofScalars ℂ b) 0 r) :
    HasFPowerSeriesOnBall (fun z ↦ f z * g z)
      (.ofScalars ℂ fun k : ℕ ↦
        ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal k, a uv.1 * b uv.2) 0 r := by
  refine hasFPowerSeriesOnBall_ofScalars_of_hasSum (ENNReal.coe_pos.mp hf.r_pos) fun z hz ↦ ?_
  have hfn := summable_norm_ofScalars_of_norm_lt hf hz
  have hgn := summable_norm_ofScalars_of_norm_lt hg hz
  have hprod_sum := (summable_norm_sum_mul_antidiagonal_of_summable_norm hfn hgn).of_norm
  have hprod_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn
  rw [(hasSum_ofScalars_of_norm_lt hf hz).tsum_eq,
    (hasSum_ofScalars_of_norm_lt hg hz).tsum_eq] at hprod_eq
  refine (hprod_sum.hasSum_iff.mpr hprod_eq.symm).congr_fun fun k ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun uv huv ↦ ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp huv, pow_add]; ring

private lemma exists_tail_hasFPowerSeriesOnBall_ofScalars {f : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ≥0}
    (hf : HasFPowerSeriesOnBall f (.ofScalars ℂ a) 0 r) (d : ℕ) :
    ∃ T : ℂ → ℂ, HasFPowerSeriesOnBall T (.ofScalars ℂ fun s : ℕ ↦ a (s + d)) 0 r ∧
      ∀ z : ℂ, ‖z‖ < r → f z = (∑ u ∈ Finset.range d, a u * z ^ u) + z ^ d * T z := by
  have hr0 : 0 < r := ENNReal.coe_pos.mp hf.r_pos
  let T : ℂ → ℂ := fun z ↦ ∑' s : ℕ, a (s + d) * z ^ s
  have hT_sum : ∀ z : ℂ, ‖z‖ < r → HasSum (fun s : ℕ ↦ a (s + d) * z ^ s) (T z) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; exact (summable_of_ne_finset_zero (s := {0}) fun s hs ↦ by
        simp [zero_pow (show s ≠ 0 by simpa using hs)]).hasSum
    · have hzd : z ^ d ≠ 0 := pow_ne_zero d hz0
      have hmul := ((hasSum_nat_add_iff' d).mpr (hasSum_ofScalars_of_norm_lt hf hz)).mul_left
        (z ^ d)⁻¹
      rw [show (fun s : ℕ ↦ (z ^ d)⁻¹ * (a (s + d) * z ^ (s + d))) = fun s : ℕ ↦ a (s + d) * z ^ s
        by ext s; rw [pow_add]; field_simp [hzd]] at hmul
      exact hmul.summable.hasSum
  refine ⟨T, hasFPowerSeriesOnBall_ofScalars_of_hasSum hr0 hT_sum, fun z hz ↦ ?_⟩
  have hshift := (hasSum_nat_add_iff' d).mpr (hasSum_ofScalars_of_norm_lt hf hz)
  have hmul := (hT_sum z hz).mul_left (z ^ d)
  rw [show (fun s : ℕ ↦ z ^ d * (a (s + d) * z ^ s)) = fun s : ℕ ↦ a (s + d) * z ^ (s + d) by
    ext s; rw [pow_add]; ring] at hmul
  linear_combination hshift.unique hmul

private lemma hasFPowerSeriesOnBall_sum_ofScalars {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    {C : ι → ℕ → ℂ} {r : ℝ≥0} (hr0 : 0 < r)
    (hF : ∀ i ∈ s, HasFPowerSeriesOnBall (F i) (.ofScalars ℂ (C i)) 0 r) :
    HasFPowerSeriesOnBall (fun z ↦ ∑ i ∈ s, F i z)
      (.ofScalars ℂ fun k : ℕ ↦ ∑ i ∈ s, C i k) 0 r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hasFPowerSeriesOnBall_ofScalars_of_hasSum hr0 fun z _ ↦ by simp
  | @insert a s ha ih =>
    have hadd := (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    rw [← FormalMultilinearSeries.ofScalars_add, show C a + (fun k : ℕ ↦ ∑ i ∈ s, C i k) =
      fun k : ℕ ↦ ∑ i ∈ insert a s, C i k by ext k; simp [Finset.sum_insert ha]] at hadd
    exact hadd.congr fun z _ ↦ by simp [Finset.sum_insert ha]

end ScalarPowerSeries

/-! ### 3. Elliptic Laurent–Liouville Engine for `PeriodPair` -/

namespace PeriodPair

/-- The $m$-th normalized derivative of the Weierstrass $\zeta$-function of $L$:
$H_m(L, z) = -\frac{1}{m!}\,\zeta_L^{(m)}(z)$. -/
def normalizedIteratedDerivZeta (L : PeriodPair) (m : ℕ) (z : ℂ) : ℂ :=
  -((m.factorial : ℂ)⁻¹) * iteratedDeriv m L.weierstrassZeta z

theorem normalizedIteratedDerivZeta_def (L : PeriodPair) (m : ℕ) (z : ℂ) :
    L.normalizedIteratedDerivZeta m z =
      -((m.factorial : ℂ)⁻¹) * iteratedDeriv m L.weierstrassZeta z := (rfl)

/-- The regular part at the origin of $\zeta_L$:
$B_L(z) = -\bigl(\zeta_L(z) - \frac{1}{z}\bigr)$. -/
def weierstrassZetaRegularPart (L : PeriodPair) (z : ℂ) : ℂ := -(L.weierstrassZeta z - 1 / z)

theorem weierstrassZetaRegularPart_def (L : PeriodPair) (z : ℂ) :
    L.weierstrassZetaRegularPart z = -(L.weierstrassZeta z - 1 / z) := (rfl)

@[simp, grind =]
theorem weierstrassZetaRegularPart_zero (L : PeriodPair) :
    L.weierstrassZetaRegularPart 0 = 0 := by simp [weierstrassZetaRegularPart_def]

/-- The $m$-th normalized derivative of $B_L$: $A_{L, m}(z) = \frac{1}{m!}\,B_L^{(m)}(z)$. -/
def normalizedIteratedDerivZetaRegular (L : PeriodPair) (m : ℕ) (z : ℂ) : ℂ :=
  ((m.factorial : ℂ)⁻¹) * iteratedDeriv m L.weierstrassZetaRegularPart z

theorem normalizedIteratedDerivZetaRegular_def (L : PeriodPair) (m : ℕ) (z : ℂ) :
    L.normalizedIteratedDerivZetaRegular m z =
      ((m.factorial : ℂ)⁻¹) * iteratedDeriv m L.weierstrassZetaRegularPart z := (rfl)

/-- For every $m \ge 1$, $H_m(L, \cdot)$ is strictly $L$-periodic on all of $\mathbb{C}$. -/
@[simp, grind =]
theorem normalizedIteratedDerivZeta_add_coe (L : PeriodPair) {m : ℕ} (hm : 1 ≤ m) (z : ℂ)
    (l : L.lattice) :
    L.normalizedIteratedDerivZeta m (z + l) = L.normalizedIteratedDerivZeta m z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [normalizedIteratedDerivZeta_def, normalizedIteratedDerivZeta_def]; congr 1
  have hcomp : iteratedDeriv (k + 1) (fun w : ℂ ↦ L.weierstrassZeta (w + l)) z =
      iteratedDeriv (k + 1) L.weierstrassZeta (z + l) := by
    simpa using congrFun (iteratedDeriv_comp_add_const (k + 1) L.weierstrassZeta (l : ℂ)) z
  rw [← hcomp, show (fun w : ℂ ↦ L.weierstrassZeta (w + l)) =
    fun w : ℂ ↦ L.weierstrassZeta w + L.quasiPeriod l from funext fun w ↦
      L.weierstrassZeta_add_coe w l, iteratedDeriv_succ', iteratedDeriv_succ', deriv_add_const']

private lemma analyticAt_iteratedDeriv_of_analyticAt {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (m : ℕ) : AnalyticAt ℂ (iteratedDeriv m f) z := by
  induction m generalizing z with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ih =>
    obtain ⟨ρ, hρ, hball⟩ := hf.exists_ball_analyticOnNhd
    simpa [iteratedDeriv_succ] using
      ((fun w hw ↦ ih (hball w hw) : AnalyticOnNhd ℂ (iteratedDeriv m f) (Metric.ball z ρ)) z
        (Metric.mem_ball_self hρ)).deriv

/-- Away from the lattice $L$, $H_m(L, \cdot)$ is complex analytic for every $m \in \mathbb{N}$. -/
theorem analyticAt_normalizedIteratedDerivZeta_of_notMem_lattice (L : PeriodPair) (m : ℕ) {z : ℂ}
    (hz : z ∉ L.lattice) : AnalyticAt ℂ (L.normalizedIteratedDerivZeta m) z :=
  analyticAt_const.mul
    (analyticAt_iteratedDeriv_of_analyticAt (L.analyticAt_weierstrassZeta_of_notMem_lattice hz) m)

/-- Power series expansion of $B_L(z) = -(\zeta_L(z) - 1/z)$ on any open disk $|z| < r$ avoiding
nonzero lattice points. -/
theorem hasFPowerSeriesOnBall_weierstrassZetaRegularPart (L : PeriodPair) {r : ℝ≥0} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → (r : ℝ) ≤ ‖(l : ℂ)‖) :
    HasFPowerSeriesOnBall L.weierstrassZetaRegularPart
      (.ofScalars ℂ fun j : ℕ ↦ if 2 ≤ j then L.G (j + 1) else 0) 0 r := by
  refine hasFPowerSeriesOnBall_ofScalars_of_hasSum hr0 fun z hz ↦ ?_
  have hneg := (L.hasSum_weierstrassZeta_sub_inv (by exact_mod_cast hr0) hr hz).neg
  rw [← weierstrassZetaRegularPart_def] at hneg
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 3) := fun a b hab ↦ by
    dsimp only at hab; omega
  have hzero : ∀ j ∉ Set.range (fun n : ℕ ↦ 2 * n + 3),
      (if 2 ≤ j then L.G (j + 1) else 0) * z ^ j = 0 := fun j hj ↦ by
    by_cases hj2 : 2 ≤ j
    · rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [hj2, L.G_eq_zero_of_odd _ (show Odd (m + m + 1) from ⟨m, by ring⟩)]
      · exact False.elim (hj ⟨m - 1, by dsimp only; omega⟩)
    · simp [hj2]
  exact (hinj.hasSum_iff hzero).mp (hneg.congr_fun fun n ↦ by
    simp [show 2 ≤ 2 * n + 3 by omega, show 2 * n + 3 + 1 = 2 * n + 4 by omega])

/-- Power series expansion of $A_{L, m}(z) = \frac{1}{m!}\,B_L^{(m)}(z)$ on any open disk $|z| < r$
avoiding nonzero lattice points. -/
theorem hasFPowerSeriesOnBall_normalizedIteratedDerivZetaRegular (L : PeriodPair) (m : ℕ)
    {r : ℝ≥0} (hr0 : 0 < r) (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → (r : ℝ) ≤ ‖(l : ℂ)‖) :
    HasFPowerSeriesOnBall (L.normalizedIteratedDerivZetaRegular m)
      (.ofScalars ℂ fun k : ℕ ↦
        if 2 ≤ k + m then ((k + m).choose m : ℂ) * L.G (k + m + 1) else 0) 0 r := by
  have h := hasFPowerSeriesOnBall_normalizedIteratedDeriv_ofScalars
    (L.hasFPowerSeriesOnBall_weierstrassZetaRegularPart hr0 hr) m
  have hser : (fun k : ℕ ↦ ((k + m).choose m : ℂ) *
        (if 2 ≤ k + m then L.G (k + m + 1) else 0)) =
      fun k : ℕ ↦ if 2 ≤ k + m then ((k + m).choose m : ℂ) * L.G (k + m + 1) else 0 := by
    ext k; split_ifs <;> simp
  rwa [show (fun z ↦ ((m.factorial : ℂ)⁻¹) * iteratedDeriv m L.weierstrassZetaRegularPart z) =
    L.normalizedIteratedDerivZetaRegular m from rfl, hser] at h

/-- Analyticity of $A_{L, m}$ on any open disk `Metric.ball 0 r` avoiding nonzero lattice points. -/
theorem analyticOnNhd_normalizedIteratedDerivZetaRegular_ball (L : PeriodPair) (m : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) :
    AnalyticOnNhd ℂ (L.normalizedIteratedDerivZetaRegular m) (Metric.ball 0 r) := by
  let r₀ : ℝ≥0 := ⟨r, hr0.le⟩
  have hfp := L.hasFPowerSeriesOnBall_normalizedIteratedDerivZetaRegular m
    (by exact_mod_cast hr0 : 0 < r₀) (fun l hl ↦ hr l hl)
  intro z hz; rw [Metric.mem_ball, dist_zero_right] at hz
  have hz' : ‖z‖ < (r₀ : ℝ) := hz
  simpa using hfp.analyticAt_of_mem
    (by simpa [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] using hz')

private lemma iteratedDeriv_inv_eq (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    iteratedDeriv m (fun w : ℂ ↦ w⁻¹) z = (-1 : ℂ) ^ m * (m.factorial : ℂ) / z ^ (m + 1) := by
  induction m generalizing z with
  | zero => simp [div_eq_mul_inv]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * z ^ m) z := by
      simpa using hasDerivAt_pow (m + 1) z
    have hd : HasDerivAt (fun w : ℂ ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) / w ^ (m + 1))
        ((-1 : ℂ) ^ (m + 1) * ((m + 1).factorial : ℂ) / z ^ (m + 2)) z := by
      refine ((hasDerivAt_const z ((-1 : ℂ) ^ m * (m.factorial : ℂ))).div hpow
        (pow_ne_zero (m + 1) hz)).congr_deriv ?_
      rw [Nat.factorial_succ]; push_cast; rw [pow_succ (-1 : ℂ) m]
      field_simp [hz, pow_ne_zero (m + 1) hz, pow_ne_zero (m + 2) hz]; ring
    rw [Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hz) fun _ hw ↦ ih hw), hd.deriv]

/-- **Laurent decomposition of $H_m(L, z)$ around $0$**: for $m \ge 1$ and $0 < \lVert z \rVert < r$
(with $r$ avoiding nonzero points of $L$),
$H_m(L, z) = \frac{(-1)^{m - 1}}{z^{m + 1}} + A_{L, m}(z)$. -/
theorem normalizedIteratedDerivZeta_eq_div_add_regular (L : PeriodPair) {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr0 : 0 < r) (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ}
    (hz0 : 0 < ‖z‖) (hzr : ‖z‖ < r) :
    L.normalizedIteratedDerivZeta m z =
      (-1 : ℂ) ^ (m - 1) / z ^ (m + 1) + L.normalizedIteratedDerivZetaRegular m z := by
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
  have hζ_eq : L.weierstrassZeta = fun w : ℂ ↦ w⁻¹ - L.weierstrassZetaRegularPart w := by
    ext w; rw [weierstrassZetaRegularPart_def, one_div]; ring
  have hB_an : AnalyticAt ℂ L.weierstrassZetaRegularPart z := by
    have h0 := L.analyticOnNhd_normalizedIteratedDerivZetaRegular_ball 0 hr0 hr z
      (by simpa [Metric.mem_ball, dist_zero_right] using hzr)
    rwa [show L.normalizedIteratedDerivZetaRegular 0 = L.weierstrassZetaRegularPart by
      ext w; simp [normalizedIteratedDerivZetaRegular_def]] at h0
  have hiter_sub : iteratedDeriv m (fun w : ℂ ↦ w⁻¹ - L.weierstrassZetaRegularPart w) z =
      iteratedDeriv m (fun w : ℂ ↦ w⁻¹) z - iteratedDeriv m L.weierstrassZetaRegularPart z :=
    iteratedDeriv_fun_sub ((analyticAt_id.inv hz_ne).contDiffAt.of_le le_top)
      (hB_an.contDiffAt.of_le le_top)
  rw [normalizedIteratedDerivZeta_def, normalizedIteratedDerivZetaRegular_def, hζ_eq, hiter_sub,
    iteratedDeriv_inv_eq m hz_ne]
  have hm_fac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]; rw [pow_succ (-1 : ℂ) k]
  field_simp [hm_fac, pow_ne_zero (k + 1 + 1) hz_ne]; ring

/-- **Elliptic Liouville Taylor-coefficient vanishing principle**: if $\Psi : \mathbb{C} \to
\mathbb{C}$ is $L$-periodic and complex differentiable away from $L$, and agrees on $0 < \lVert z
\rVert < r$ with a convergent power series $R(z) = \sum_{k = 0}^\infty c_k z^k$ on $\lVert z \rVert
< r$, then $R(z) = c_0$ on $\lVert z \rVert < r$ and $c_k = 0$ for every $k \ge 1$. -/
theorem eq_const_and_coeff_eq_zero_of_periodic_punctured_eq (L : PeriodPair) {Ψ R : ℂ → ℂ}
    {c : ℕ → ℂ} {r : ℝ≥0} (hr0 : 0 < r) (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → (r : ℝ) ≤ ‖(l : ℂ)‖)
    (hper : ∀ z : ℂ, ∀ l : L.lattice, Ψ (z + l) = Ψ z)
    (hoff : ∀ x ∉ L.lattice, DifferentiableAt ℂ Ψ x)
    (hR : HasFPowerSeriesOnBall R (.ofScalars ℂ c) 0 r)
    (heq : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r → Ψ z = R z) :
    (∀ z : ℂ, ‖z‖ < r → R z = c 0) ∧ ∀ k : ℕ, 1 ≤ k → c k = 0 := by
  classical
  have hR0 : R 0 = c 0 := by
    refine (hasSum_ofScalars_of_norm_lt hR (z := 0) (by exact_mod_cast hr0)).unique ?_
    simpa using hasSum_single (f := fun n : ℕ ↦ c n * (0 : ℂ) ^ n) 0 fun n hn ↦ by
      simp [zero_pow hn]
  let Φ : ℂ → ℂ := fun z ↦ if z ∈ L.lattice then c 0 else Ψ z
  have hΦ_per : ∀ w ∈ L.lattice, Function.Periodic Φ w := fun w hw z ↦ by
    have hmem : z + w ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hw
    by_cases hz : z ∈ L.lattice <;> simp [Φ, hz, hmem, hper z ⟨w, hw⟩]
  have hΦ_eq_R : ∀ z : ℂ, ‖z‖ < r → Φ z = R z := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; simp [Φ, L.lattice.zero_mem, hR0]
    · simp [Φ, show z ∉ L.lattice from fun hmem ↦ not_lt_of_ge (hr ⟨z, hmem⟩ hz0) hz,
        heq z (norm_pos_iff.mpr hz0) hz]
  have hr0' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have hΦ_zero : DifferentiableAt ℂ Φ 0 :=
    hR.analyticAt.differentiableAt.congr_of_eventuallyEq <| by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0')] with z hz
      exact hΦ_eq_R z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have hΦ_off : ∀ x ∉ L.lattice, DifferentiableAt ℂ Φ x := fun x hx ↦
    (hoff x hx).congr_of_eventuallyEq <| by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with y hy
      simp [Φ, show y ∉ L.lattice from hy]
  have hΦ_diff : Differentiable ℂ Φ := L.differentiable_of_periodic hΦ_per hΦ_zero hΦ_off
  have hR_const : ∀ z : ℂ, ‖z‖ < r → R z = c 0 := fun z hz ↦ by
    rw [← hΦ_eq_R z hz]
    simpa [Φ, L.lattice.zero_mem] using hΦ_diff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L.lattice Φ hΦ_diff.continuous
        fun y w hw ↦ hΦ_per w hw y).isBounded z 0
  refine ⟨hR_const, fun k hk ↦ ?_⟩
  have hc_fp : HasFPowerSeriesOnBall (fun _ : ℂ ↦ c 0)
      (.ofScalars ℂ fun j : ℕ ↦ if j = 0 then c 0 else 0) 0 r :=
    hasFPowerSeriesOnBall_ofScalars_of_hasSum hr0 fun z _ ↦ by
      simpa using hasSum_single (f := fun j : ℕ ↦ (if j = 0 then c 0 else 0) * z ^ j) 0
        fun j hj ↦ by simp [hj]
  have hev : R =ᶠ[𝓝 (0 : ℂ)] fun _ : ℂ ↦ c 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0')] with z hz
    exact hR_const z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  simpa [FormalMultilinearSeries.coeff_ofScalars, show k ≠ 0 by omega] using congrArg
    (fun p ↦ p.coeff k)
    (hR.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hc_fp.hasFPowerSeriesAt hev)

/-! ### 4. Hurwitz's Classical Recurrence -/

private lemma choose_three_two_mul_sub_one {n : ℕ} (hn : 3 ≤ n) :
    (6 : ℂ) * (((2 * n - 1).choose 3 : ℕ) : ℂ) =
      (2 * (n : ℂ) - 1) * (2 * (n : ℂ) - 2) * (2 * (n : ℂ) - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hnat : (2 * (m + 3) - 1).choose 3 * 6 =
      (2 * (m + 3) - 1) * (2 * (m + 3) - 2) * (2 * (m + 3) - 3) := by
    rw [show 2 * (m + 3) - 1 = 2 * m + 5 by omega, show 2 * (m + 3) - 2 = 2 * m + 4 by omega,
      show 2 * (m + 3) - 3 = 2 * m + 3 by omega]
    have h1 := Nat.choose_succ_right_eq (2 * m + 5) 2
    have h2 := Nat.choose_succ_right_eq (2 * m + 5) 1
    rw [show 2 * m + 5 - 2 = 2 * m + 3 by omega] at h1
    rw [show 2 * m + 5 - 1 = 2 * m + 4 by omega, Nat.choose_one_right] at h2
    calc (2 * m + 5).choose 3 * 6 = ((2 * m + 5).choose 3 * 3) * 2 := by ring
      _ = ((2 * m + 5).choose 2 * 2) * (2 * m + 3) := by rw [h1]; ring
      _ = (2 * m + 5) * (2 * m + 4) * (2 * m + 3) := by rw [h2]
  have hcast : (((2 * (m + 3) - 1).choose 3 * 6 : ℕ) : ℂ) =
      (((2 * (m + 3) - 1) * (2 * (m + 3) - 2) * (2 * (m + 3) - 3) : ℕ) : ℂ) := by
    exact_mod_cast hnat
  push_cast at hcast
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcast
  push_cast at hcast ⊢; linear_combination hcast

private def zetaRegCoeff (L : PeriodPair) (m k : ℕ) : ℂ :=
  if 2 ≤ k + m then ((k + m).choose m : ℂ) * L.G (k + m + 1) else 0

private lemma hasFPowerSeriesOnBall_zetaRegCoeff (L : PeriodPair) (m : ℕ) {r : ℝ≥0} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → (r : ℝ) ≤ ‖(l : ℂ)‖) :
    HasFPowerSeriesOnBall (L.normalizedIteratedDerivZetaRegular m)
      (.ofScalars ℂ (L.zetaRegCoeff m)) 0 r :=
  L.hasFPowerSeriesOnBall_normalizedIteratedDerivZetaRegular m hr0 hr

private lemma hurwitz_conv_eval (L : PeriodPair) {n : ℕ} (hn : 3 ≤ n) :
    (∑ uv ∈ Finset.HasAntidiagonal.antidiagonal (2 * n - 4),
        L.zetaRegCoeff 1 uv.1 * L.zetaRegCoeff 1 uv.2) =
      ∑ p ∈ Finset.Icc 2 (n - 2),
        (2 * (p : ℂ) - 1) * (2 * ((n - p : ℕ) : ℂ) - 1) * L.G (2 * p) * L.G (2 * (n - p)) := by
  classical
  have hc0 : L.zetaRegCoeff 1 0 = 0 := by simp [zetaRegCoeff]
  have hc1 : L.zetaRegCoeff 1 1 = 0 := by simp [zetaRegCoeff, L.G_eq_zero_of_odd 3 (by decide)]
  have hce : ∀ q : ℕ, 2 ≤ q → L.zetaRegCoeff 1 (2 * q - 2) = (2 * (q : ℂ) - 1) * L.G (2 * q) :=
    fun q hq ↦ by
      dsimp only [zetaRegCoeff]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, Nat.choose_one_right,
        show 2 * q - 2 + 1 = 2 * q - 1 by omega, show 2 * q - 1 + 1 = 2 * q by omega,
        Nat.cast_sub (by omega)]
      push_cast; ring
  have hsub : (∑ uv ∈ Finset.HasAntidiagonal.antidiagonal (2 * n - 4),
        L.zetaRegCoeff 1 uv.1 * L.zetaRegCoeff 1 uv.2) =
      ∑ uv ∈ (Finset.HasAntidiagonal.antidiagonal (2 * n - 4)).filter
        (fun uv : ℕ × ℕ ↦ 2 ≤ uv.1 ∧ 2 ≤ uv.2 ∧ Even uv.1),
        L.zetaRegCoeff 1 uv.1 * L.zetaRegCoeff 1 uv.2 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro uv huv hnot; rw [Finset.mem_filter] at hnot
    by_cases hu2 : 2 ≤ uv.1
    · by_cases hv2 : 2 ≤ uv.2
      · rcases Nat.even_or_odd uv.1 with he | ⟨m, hm⟩
        · exact False.elim (hnot ⟨huv, hu2, hv2, he⟩)
        · simp [zetaRegCoeff, L.G_eq_zero_of_odd (uv.1 + 1 + 1) ⟨m + 1, by omega⟩]
      · rcases (show uv.2 = 0 ∨ uv.2 = 1 by omega) with hv | hv <;> simp [hv, hc0, hc1]
    · rcases (show uv.1 = 0 ∨ uv.1 = 1 by omega) with hu | hu <;> simp [hu, hc0, hc1]
  rw [hsub]
  refine (Finset.sum_bij (fun (p : ℕ) (_ : p ∈ Finset.Icc 2 (n - 2)) ↦
      (2 * p - 2, 2 * (n - p) - 2)) ?_ ?_ ?_ ?_).symm
  · intro p hp; rw [Finset.mem_Icc] at hp
    exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega),
      by omega, by omega, ⟨p - 1, by omega⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_Icc] at hp₁ hp₂
    have h1 := congrArg Prod.fst heq; dsimp only at h1; omega
  · intro ⟨u, v⟩ huv; rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at huv
    rcases huv with ⟨huv_sum, hu2, hv2, ⟨m, rfl⟩⟩
    exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      by apply Prod.ext <;> (dsimp only; omega)⟩
  · intro p hp; rw [Finset.mem_Icc] at hp; rw [hce p hp.1, hce (n - p) (by omega)]; ring

/-- **Hurwitz's classical quadratic recurrence for lattice Eisenstein sums** ($n \ge 3$). -/
theorem hurwitz_G_recurrence (L : PeriodPair) {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℂ) - 3) * (2 * (n : ℂ) - 1) * (2 * (n : ℂ) + 1) * L.G (2 * n) =
      3 * ∑ p ∈ Finset.Icc 2 (n - 2),
        (2 * (p : ℂ) - 1) * (2 * ((n - p : ℕ) : ℂ) - 1) * L.G (2 * p) * L.G (2 * (n - p)) := by
  obtain ⟨r_real, hr_pos_real, hr_lat⟩ := L.exists_pos_norm_le_of_ne_zero
  let r₀ : ℝ≥0 := ⟨r_real, hr_pos_real.le⟩
  have hr₀_pos : 0 < r₀ := by exact_mod_cast hr_pos_real
  have hA₁ := L.hasFPowerSeriesOnBall_zetaRegCoeff 1 hr₀_pos hr_lat
  have hA₃ := L.hasFPowerSeriesOnBall_zetaRegCoeff 3 hr₀_pos hr_lat
  obtain ⟨T₁, hT₁_fp, hT₁_eq⟩ := exists_tail_hasFPowerSeriesOnBall_ofScalars hA₁ 2
  have hA₁_tail : ∀ z : ℂ, ‖z‖ < r₀ → L.normalizedIteratedDerivZetaRegular 1 z = z ^ 2 * T₁ z := by
    intro z hz; rw [hT₁_eq z hz, Finset.sum_range_succ, Finset.sum_range_one]
    simp [zetaRegCoeff, L.G_eq_zero_of_odd 3 (by decide)]
  let Ψ : ℂ → ℂ := fun z ↦
    L.normalizedIteratedDerivZeta 1 z ^ 2 - L.normalizedIteratedDerivZeta 3 z
  let R : ℂ → ℂ := fun z ↦ L.normalizedIteratedDerivZetaRegular 1 z ^ 2 + (2 : ℂ) * T₁ z -
    L.normalizedIteratedDerivZetaRegular 3 z
  set cR : ℕ → ℂ := fun k ↦
    (∑ uv ∈ Finset.HasAntidiagonal.antidiagonal k, L.zetaRegCoeff 1 uv.1 * L.zetaRegCoeff 1 uv.2) +
      2 * L.zetaRegCoeff 1 (k + 2) - L.zetaRegCoeff 3 k
  have hR_fp : HasFPowerSeriesOnBall R (.ofScalars ℂ cR) 0 r₀ := by
    have h2T := hT₁_fp.const_smul (c := (2 : ℂ))
    rw [← FormalMultilinearSeries.ofScalars_smul] at h2T
    have hadd := ((hasFPowerSeriesOnBall_mul_ofScalars hA₁ hA₁).add h2T).sub hA₃
    rw [← FormalMultilinearSeries.ofScalars_add, ← FormalMultilinearSeries.ofScalars_sub,
      show ((fun k : ℕ ↦ ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal k,
          L.zetaRegCoeff 1 uv.1 * L.zetaRegCoeff 1 uv.2) +
        (2 : ℂ) • (fun s : ℕ ↦ L.zetaRegCoeff 1 (s + 2)) - L.zetaRegCoeff 3) = cR by
      ext k; simp [cR]] at hadd
    exact hadd.congr fun z _ ↦ by simp [R, sq]
  have hΨ_per : ∀ z : ℂ, ∀ l : L.lattice, Ψ (z + l) = Ψ z := fun z l ↦ by
    simp [Ψ, L.normalizedIteratedDerivZeta_add_coe (by decide : 1 ≤ 1),
      L.normalizedIteratedDerivZeta_add_coe (by decide : 1 ≤ 3)]
  have hΨ_off : ∀ x ∉ L.lattice, DifferentiableAt ℂ Ψ x := fun x hx ↦
    (((L.analyticAt_normalizedIteratedDerivZeta_of_notMem_lattice 1 hx).differentiableAt).pow 2).sub
      (L.analyticAt_normalizedIteratedDerivZeta_of_notMem_lattice 3 hx).differentiableAt
  have hΨ_eq_R : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → Ψ z = R z := fun z hz0 hzr ↦ by
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
    have hcross : 2 * ((1 : ℂ) / z ^ 2) * L.normalizedIteratedDerivZetaRegular 1 z = 2 * T₁ z := by
      rw [hA₁_tail z hzr]; field_simp [pow_ne_zero 2 hz_ne]
    simp only [Ψ, R, L.normalizedIteratedDerivZeta_eq_div_add_regular (by decide : 1 ≤ 1)
      hr_pos_real hr_lat hz0 hzr, L.normalizedIteratedDerivZeta_eq_div_add_regular
      (by decide : 1 ≤ 3) hr_pos_real hr_lat hz0 hzr]
    have hpole : ((-1 : ℂ) ^ (1 - 1) / z ^ (1 + 1)) ^ 2 =
        (-1 : ℂ) ^ (3 - 1) / z ^ (3 + 1) := by norm_num; field_simp [hz_ne]
    linear_combination hpole + hcross
  have hcoeff_zero := (L.eq_const_and_coeff_eq_zero_of_periodic_punctured_eq hr₀_pos hr_lat
    hΨ_per hΨ_off hR_fp hΨ_eq_R).2 (2 * n - 4) (by omega)
  have hlin1 : L.zetaRegCoeff 1 (2 * n - 4 + 2) = (2 * (n : ℂ) - 1) * L.G (2 * n) := by
    dsimp only [zetaRegCoeff]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, Nat.choose_one_right,
      show 2 * n - 4 + 2 + 1 = 2 * n - 1 by omega, show 2 * n - 1 + 1 = 2 * n by omega,
      Nat.cast_sub (by omega)]
    push_cast; ring
  have hlin3 : (3 : ℂ) * L.zetaRegCoeff 3 (2 * n - 4) =
      (2 * (n : ℂ) - 1) * ((n : ℂ) - 1) * (2 * (n : ℂ) - 3) * L.G (2 * n) := by
    dsimp only [zetaRegCoeff]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      show 2 * n - 4 + 3 = 2 * n - 1 by omega, show 2 * n - 1 + 1 = 2 * n by omega]
    linear_combination (1 / 2 : ℂ) * L.G (2 * n) * choose_three_two_mul_sub_one hn
  have hcR_eq : (3 : ℂ) * cR (2 * n - 4) = 0 := by rw [hcoeff_zero, mul_zero]
  simp only [cR, L.hurwitz_conv_eval hn, hlin1] at hcR_eq; linear_combination -hcR_eq - hlin3

/-- Antidiagonal formulation of Hurwitz's quadratic recurrence for lattice Eisenstein sums. -/
theorem hurwitz_G_recurrence_antidiagonal (L : PeriodPair) {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℂ) - 3) * (2 * (n : ℂ) - 1) * (2 * (n : ℂ) + 1) * L.G (2 * n) =
      3 * ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun pq ↦ 2 ≤ pq.1 ∧ 2 ≤ pq.2),
        (2 * (pq.1 : ℂ) - 1) * (2 * (pq.2 : ℂ) - 1) * L.G (2 * pq.1) * L.G (2 * pq.2) := by
  rw [L.hurwitz_G_recurrence hn]; congr 1
  refine Finset.sum_bij (fun p _ ↦ (p, n - p)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro p hp; rw [Finset.mem_Icc] at hp
    exact Finset.mem_filter.mpr
      ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), hp.1, by omega⟩
  · exact fun _ _ _ _ heq ↦ congrArg Prod.fst heq
  · intro ⟨p, q⟩ hpq; rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hpq
    exact ⟨p, Finset.mem_Icc.mpr ⟨hpq.2.1, by omega⟩, Prod.ext rfl (by dsimp only; omega)⟩

end PeriodPair

namespace ModularForm

/-- **Hurwitz's classical recurrence for level-one Eisenstein series** (`Finset.Icc` form). -/
theorem hurwitz_eisensteinG_recurrence {n : ℕ} (hn : 3 ≤ n) (τ : ℍ) :
    ((n : ℂ) - 3) * (2 * (n : ℂ) - 1) * (2 * (n : ℂ) + 1) *
        eisensteinG (by omega : 3 ≤ 2 * n) τ =
      3 * ∑ p ∈ (Finset.Icc 2 (n - 2)).attach,
        (2 * (p.val : ℂ) - 1) * (2 * ((n - p.val : ℕ) : ℂ) - 1) *
          eisensteinG (by have := Finset.mem_Icc.mp p.property; omega : 3 ≤ 2 * p.val) τ *
          eisensteinG (by have := Finset.mem_Icc.mp p.property; omega : 3 ≤ 2 * (n - p.val)) τ := by
  rw [eisensteinG_eq_G_periodPair, τ.periodPair.hurwitz_G_recurrence hn, ← Finset.sum_attach]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair]

/-- **Hurwitz's classical recurrence for level-one Eisenstein series** (antidiagonal form). -/
theorem hurwitz_eisensteinG_recurrence_antidiagonal {n : ℕ} (hn : 3 ≤ n) (τ : ℍ) :
    ((n : ℂ) - 3) * (2 * (n : ℂ) - 1) * (2 * (n : ℂ) + 1) *
        eisensteinG (by omega : 3 ≤ 2 * n) τ =
      3 * ∑ pq ∈ ((Finset.HasAntidiagonal.antidiagonal n).filter
          (fun pq ↦ 2 ≤ pq.1 ∧ 2 ≤ pq.2)).attach,
        (2 * (pq.val.1 : ℂ) - 1) * (2 * (pq.val.2 : ℂ) - 1) *
          eisensteinG (by have :=
              (Finset.mem_filter.mp pq.property).2; omega : 3 ≤ 2 * pq.val.1) τ *
          eisensteinG (by have :=
              (Finset.mem_filter.mp pq.property).2; omega : 3 ≤ 2 * pq.val.2) τ := by
  rw [eisensteinG_eq_G_periodPair, τ.periodPair.hurwitz_G_recurrence_antidiagonal hn,
    ← Finset.sum_attach]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair]

end ModularForm

/-! ### 5. Mertens–Rolen Master Recurrence and Lacunary $1/3$-Term Recurrences -/

namespace PeriodPair

private lemma mertens_rolen_coeff_eval (L : PeriodPair) {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ((∑ uv ∈ Finset.HasAntidiagonal.antidiagonal (2 * r),
        L.zetaRegCoeff (2 * n) uv.1 * L.zetaRegCoeff (2 * n) uv.2) =
      ∑ j ∈ Finset.Icc 1 r,
        (((2 * n + 2 * j - 1).choose (2 * n) *
            (2 * n + 2 * r - 2 * j + 1).choose (2 * n) : ℕ) : ℂ) *
          L.G (2 * n + 2 * j) * L.G (2 * n + 2 * r - 2 * j + 2)) ∧
    L.zetaRegCoeff (2 * n) (2 * r + (2 * n + 1)) =
      (((4 * n + 2 * r + 1).choose (2 * n) : ℕ) : ℂ) * L.G (4 * n + 2 * r + 2) ∧
    L.zetaRegCoeff (4 * n + 1) (2 * r) =
      (((4 * n + 2 * r + 1).choose (2 * r) : ℕ) : ℂ) * L.G (4 * n + 2 * r + 2) ∧
    (∑ j ∈ Finset.Icc 1 n,
        (2 * ((((2 * n + 2 * j - 1).choose (2 * n) : ℕ) : ℂ) * L.G (2 * n + 2 * j))) *
          L.zetaRegCoeff (2 * n - 2 * j + 1) (2 * r)) =
      2 * ∑ j ∈ Finset.Icc 1 n,
        (((2 * n + 2 * j - 1).choose (2 * n) *
            (2 * n + 2 * r - 2 * j + 1).choose (2 * r) : ℕ) : ℂ) *
          L.G (2 * n + 2 * j) * L.G (2 * n + 2 * r - 2 * j + 2) := by
  have hC_even : ∀ s : ℕ, L.zetaRegCoeff (2 * n) (2 * s) = 0 := fun s ↦ by
    dsimp only [zetaRegCoeff]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      L.G_eq_zero_of_odd _ ⟨s + n, by ring⟩, mul_zero]
  have hC_odd : ∀ j : ℕ, 1 ≤ j → L.zetaRegCoeff (2 * n) (2 * j - 1) =
      (((2 * n + 2 * j - 1).choose (2 * n) : ℕ) : ℂ) * L.G (2 * n + 2 * j) := fun j hj ↦ by
    dsimp only [zetaRegCoeff]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      show 2 * j - 1 + 2 * n = 2 * n + 2 * j - 1 by omega,
      show 2 * n + 2 * j - 1 + 1 = 2 * n + 2 * j by omega]
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    rw [(Finset.sum_subset
        (Finset.filter_subset (fun uv : ℕ × ℕ ↦ Odd uv.1)
          (Finset.HasAntidiagonal.antidiagonal (2 * r))) fun uv huv hnot ↦ by
      rw [Finset.mem_filter] at hnot
      rcases Nat.even_or_odd uv.1 with ⟨s, hs⟩ | hodd
      · rw [hs, show s + s = 2 * s by ring, hC_even s, zero_mul]
      · exact False.elim (hnot ⟨huv, hodd⟩)).symm]
    refine (Finset.sum_bij (fun (j : ℕ) (_ : j ∈ Finset.Icc 1 r) ↦
        (2 * j - 1, 2 * r - 2 * j + 1)) ?_ ?_ ?_ ?_).symm
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact Finset.mem_filter.mpr
        ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), ⟨j - 1, by omega⟩⟩
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂
      have h1 := congrArg Prod.fst heq; dsimp only at h1; omega
    · intro ⟨u, v⟩ huv; rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at huv
      rcases huv with ⟨huv_sum, ⟨m, rfl⟩⟩
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by apply Prod.ext <;> (dsimp only; omega)⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      rw [hC_odd j hj.1, show 2 * r - 2 * j + 1 = 2 * (r - j + 1) - 1 by omega,
        hC_odd (r - j + 1) (by omega),
        show 2 * n + 2 * (r - j + 1) - 1 = 2 * n + 2 * r - 2 * j + 1 by omega,
        show 2 * n + 2 * (r - j + 1) = 2 * n + 2 * r - 2 * j + 2 by omega]
      push_cast; ring
  · dsimp only [zetaRegCoeff]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      show 2 * r + (2 * n + 1) + 2 * n = 4 * n + 2 * r + 1 by omega]
  · dsimp only [zetaRegCoeff]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      show 2 * r + (4 * n + 1) = 4 * n + 2 * r + 1 by omega,
      Nat.choose_symm_of_eq_add (by omega : 4 * n + 2 * r + 1 = (4 * n + 1) + 2 * r)]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj; dsimp only [zetaRegCoeff]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      show 2 * r + (2 * n - 2 * j + 1) = 2 * n + 2 * r - 2 * j + 1 by omega,
      Nat.choose_symm_of_eq_add
        (by omega : 2 * n + 2 * r - 2 * j + 1 = (2 * n - 2 * j + 1) + 2 * r)]
    push_cast; ring

/-- **Mertens–Rolen master two-parameter recurrence** for lattice Eisenstein sums ($n, r \ge 1$). -/
theorem mertens_rolen_master_G_recurrence (L : PeriodPair) {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (((4 * n + 2 * r + 1).choose (2 * r) + 2 * (4 * n + 2 * r + 1).choose (2 * n) : ℕ) : ℂ) *
        L.G (4 * n + 2 * r + 2) =
      (∑ j ∈ Finset.Icc 1 r,
        (((2 * n + 2 * j - 1).choose (2 * n) *
            (2 * n + 2 * r - 2 * j + 1).choose (2 * n) : ℕ) : ℂ) *
          L.G (2 * n + 2 * j) * L.G (2 * n + 2 * r - 2 * j + 2)) +
      2 * ∑ j ∈ Finset.Icc 1 n,
        (((2 * n + 2 * j - 1).choose (2 * n) *
            (2 * n + 2 * r - 2 * j + 1).choose (2 * r) : ℕ) : ℂ) *
          L.G (2 * n + 2 * j) * L.G (2 * n + 2 * r - 2 * j + 2) := by
  obtain ⟨r_real, hr_pos_real, hr_lat⟩ := L.exists_pos_norm_le_of_ne_zero
  let r₀ : ℝ≥0 := ⟨r_real, hr_pos_real.le⟩
  have hr₀_pos : 0 < r₀ := by exact_mod_cast hr_pos_real
  set α : ℕ → ℂ := fun j ↦ (((2 * n + 2 * j - 1).choose (2 * n) : ℕ) : ℂ) * L.G (2 * n + 2 * j)
  have hA : ∀ m : ℕ, HasFPowerSeriesOnBall (L.normalizedIteratedDerivZetaRegular m)
      (.ofScalars ℂ (L.zetaRegCoeff m)) 0 r₀ :=
    fun m ↦ L.hasFPowerSeriesOnBall_zetaRegCoeff m hr₀_pos hr_lat
  obtain ⟨T, hT_fp, hT_eq⟩ := exists_tail_hasFPowerSeriesOnBall_ofScalars (hA (2 * n)) (2 * n + 1)
  have htrunc_sum : ∀ z : ℂ, (∑ u ∈ Finset.range (2 * n + 1), L.zetaRegCoeff (2 * n) u * z ^ u) =
      ∑ j ∈ Finset.Icc 1 n, α j * z ^ (2 * j - 1) := fun z ↦ by
    classical
    rw [(Finset.sum_subset (Finset.filter_subset Odd (Finset.range (2 * n + 1))) fun u hu hnot ↦ by
      rw [Finset.mem_filter] at hnot
      rcases Nat.even_or_odd u with ⟨s, rfl⟩ | hodd
      · dsimp only [zetaRegCoeff]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
          L.G_eq_zero_of_odd _ ⟨s + n, by ring⟩, mul_zero, zero_mul]
      · exact False.elim (hnot ⟨hu, hodd⟩)).symm]
    refine (Finset.sum_bij (fun (j : ℕ) (_ : j ∈ Finset.Icc 1 n) ↦ 2 * j - 1) ?_ ?_ ?_ ?_).symm
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j - 1, by omega⟩⟩
    · intro _ _ _ _ heq; omega
    · intro u hu; rw [Finset.mem_filter, Finset.mem_range] at hu
      rcases hu with ⟨hu_lt, ⟨m, rfl⟩⟩
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; have hj1 := (Finset.mem_Icc.mp hj).1; dsimp only [zetaRegCoeff, α]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
        show 2 * j - 1 + 2 * n = 2 * n + 2 * j - 1 by omega,
        show 2 * n + 2 * j - 1 + 1 = 2 * n + 2 * j by omega]
  let Ψ : ℂ → ℂ := fun z ↦ L.normalizedIteratedDerivZeta (2 * n) z ^ 2 -
    (L.normalizedIteratedDerivZeta (4 * n + 1) z -
      2 * ∑ j ∈ Finset.Icc 1 n, α j * L.normalizedIteratedDerivZeta (2 * n - 2 * j + 1) z)
  let R : ℂ → ℂ := fun z ↦ L.normalizedIteratedDerivZetaRegular (2 * n) z ^ 2 - (2 : ℂ) * T z -
    L.normalizedIteratedDerivZetaRegular (4 * n + 1) z +
    ∑ j ∈ Finset.Icc 1 n,
      ((2 : ℂ) * α j) * L.normalizedIteratedDerivZetaRegular (2 * n - 2 * j + 1) z
  set cR : ℕ → ℂ := fun k ↦
    (∑ uv ∈ Finset.HasAntidiagonal.antidiagonal k,
        L.zetaRegCoeff (2 * n) uv.1 * L.zetaRegCoeff (2 * n) uv.2) -
      2 * L.zetaRegCoeff (2 * n) (k + (2 * n + 1)) - L.zetaRegCoeff (4 * n + 1) k +
      ∑ j ∈ Finset.Icc 1 n, (2 * α j) * L.zetaRegCoeff (2 * n - 2 * j + 1) k
  have hR_fp : HasFPowerSeriesOnBall R (.ofScalars ℂ cR) 0 r₀ := by
    have h2T := hT_fp.const_smul (c := (2 : ℂ))
    rw [← FormalMultilinearSeries.ofScalars_smul] at h2T
    have hsum_reg : HasFPowerSeriesOnBall
        (fun z ↦ ∑ j ∈ Finset.Icc 1 n,
          ((2 : ℂ) * α j) * L.normalizedIteratedDerivZetaRegular (2 * n - 2 * j + 1) z)
        (.ofScalars ℂ fun k : ℕ ↦
          ∑ j ∈ Finset.Icc 1 n, (2 * α j) * L.zetaRegCoeff (2 * n - 2 * j + 1) k) 0 r₀ := by
      refine hasFPowerSeriesOnBall_sum_ofScalars (Finset.Icc 1 n) hr₀_pos fun j _ ↦ ?_
      have hsj := (hA (2 * n - 2 * j + 1)).const_smul (c := (2 : ℂ) * α j)
      rwa [← FormalMultilinearSeries.ofScalars_smul] at hsj
    have hcomb := (((hasFPowerSeriesOnBall_mul_ofScalars (hA (2 * n)) (hA (2 * n))).sub h2T).sub
      (hA (4 * n + 1))).add hsum_reg
    rw [← FormalMultilinearSeries.ofScalars_sub, ← FormalMultilinearSeries.ofScalars_sub,
      ← FormalMultilinearSeries.ofScalars_add, show (((fun k : ℕ ↦
          ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal k,
            L.zetaRegCoeff (2 * n) uv.1 * L.zetaRegCoeff (2 * n) uv.2) -
        (2 : ℂ) • (fun s : ℕ ↦ L.zetaRegCoeff (2 * n) (s + (2 * n + 1))) -
          L.zetaRegCoeff (4 * n + 1)) +
        fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, (2 * α j) * L.zetaRegCoeff (2 * n - 2 * j + 1) k) = cR by
      ext k; simp [cR]] at hcomb
    exact hcomb.congr fun z _ ↦ by simp [R, sq]
  have hΨ_per : ∀ z : ℂ, ∀ l : L.lattice, Ψ (z + l) = Ψ z := fun z l ↦ by
    have h3 : (∑ j ∈ Finset.Icc 1 n, α j * L.normalizedIteratedDerivZeta (2 * n - 2 * j + 1)
          (z + l)) =
        ∑ j ∈ Finset.Icc 1 n, α j * L.normalizedIteratedDerivZeta (2 * n - 2 * j + 1) z :=
      Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_Icc.mp hj
        rw [L.normalizedIteratedDerivZeta_add_coe (by omega) z l]
    simp only [Ψ, L.normalizedIteratedDerivZeta_add_coe (by omega : 1 ≤ 2 * n) z l,
      L.normalizedIteratedDerivZeta_add_coe (by omega : 1 ≤ 4 * n + 1) z l, h3]
  have hΨ_off : ∀ x ∉ L.lattice, DifferentiableAt ℂ Ψ x := fun x hx ↦
    (((L.analyticAt_normalizedIteratedDerivZeta_of_notMem_lattice (2 * n) hx).differentiableAt).pow
      2).sub (((L.analyticAt_normalizedIteratedDerivZeta_of_notMem_lattice (4 * n + 1)
          hx).differentiableAt).sub ((DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.const_mul
          (L.analyticAt_normalizedIteratedDerivZeta_of_notMem_lattice _ hx).differentiableAt
          _).const_mul 2))
  have hΨ_eq_R : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → Ψ z = R z := fun z hz0 hzr ↦ by
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
    have hH_2n : L.normalizedIteratedDerivZeta (2 * n) z =
        -(1 / z ^ (2 * n + 1)) + L.normalizedIteratedDerivZetaRegular (2 * n) z := by
      rw [L.normalizedIteratedDerivZeta_eq_div_add_regular (by omega) hr_pos_real hr_lat hz0 hzr,
        (show Odd (2 * n - 1) from ⟨n - 1, by omega⟩).neg_one_pow, neg_div]
    have hH_4n1 : L.normalizedIteratedDerivZeta (4 * n + 1) z =
        1 / z ^ (4 * n + 2) + L.normalizedIteratedDerivZetaRegular (4 * n + 1) z := by
      rw [L.normalizedIteratedDerivZeta_eq_div_add_regular (by omega) hr_pos_real hr_lat hz0 hzr,
        (show Even (4 * n + 1 - 1) from ⟨2 * n, by omega⟩).neg_one_pow]
    have hH_sum : (∑ j ∈ Finset.Icc 1 n,
          α j * L.normalizedIteratedDerivZeta (2 * n - 2 * j + 1) z) =
        (∑ j ∈ Finset.Icc 1 n, α j * (1 / z ^ (2 * n - 2 * j + 2))) +
          ∑ j ∈ Finset.Icc 1 n,
            α j * L.normalizedIteratedDerivZetaRegular (2 * n - 2 * j + 1) z := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [L.normalizedIteratedDerivZeta_eq_div_add_regular (by omega) hr_pos_real hr_lat hz0 hzr,
        (show Even (2 * n - 2 * j + 1 - 1) from ⟨n - j, by omega⟩).neg_one_pow,
        show 2 * n - 2 * j + 1 + 1 = 2 * n - 2 * j + 2 by omega, mul_add]
    have hcross : (1 / z ^ (2 * n + 1)) * L.normalizedIteratedDerivZetaRegular (2 * n) z =
        (∑ j ∈ Finset.Icc 1 n, α j * (1 / z ^ (2 * n - 2 * j + 2))) + T z := by
      rw [hT_eq z hzr, htrunc_sum z, mul_add, Finset.mul_sum]; congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [← show (2 * j - 1) + (2 * n - 2 * j + 2) = 2 * n + 1 by omega, pow_add]
        field_simp [hz_ne, pow_ne_zero (2 * n - 2 * j + 2) hz_ne]
      · field_simp [pow_ne_zero (2 * n + 1) hz_ne]
    have hsq_pole : (-(1 / z ^ (2 * n + 1))) ^ 2 = 1 / z ^ (4 * n + 2) := by
      rw [neg_sq, div_pow, one_pow, ← pow_mul, show (2 * n + 1) * 2 = 4 * n + 2 by omega]
    have hsum2 : (∑ j ∈ Finset.Icc 1 n,
          (2 : ℂ) * α j * L.normalizedIteratedDerivZetaRegular (2 * n - 2 * j + 1) z) =
        2 * ∑ j ∈ Finset.Icc 1 n,
          α j * L.normalizedIteratedDerivZetaRegular (2 * n - 2 * j + 1) z := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [Ψ, R, hH_2n, hH_4n1, hH_sum, hsum2]; linear_combination hsq_pole - 2 * hcross
  have hcoeff_zero := (L.eq_const_and_coeff_eq_zero_of_periodic_punctured_eq hr₀_pos hr_lat
    hΨ_per hΨ_off hR_fp hΨ_eq_R).2 (2 * r) (by omega)
  obtain ⟨hconv, hT_coeff, hA4_coeff, hsum_coeff⟩ := L.mertens_rolen_coeff_eval hn hr
  dsimp only [cR] at hcoeff_zero
  rw [hconv, hT_coeff, hA4_coeff, hsum_coeff] at hcoeff_zero
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_two]; linear_combination -hcoeff_zero

/-- **Romik / Mertens–Rolen weight-$(6n + 2)$ recurrence** (binomial form) for lattice Eisenstein
sums ($n \ge 1$). -/
theorem mertens_rolen_six_mul_add_two_G_recurrence (L : PeriodPair) {n : ℕ} (hn : 1 ≤ n) :
    ((6 * n + 1).choose (2 * n) : ℂ) * L.G (6 * n + 2) =
      ∑ j ∈ Finset.Icc 1 n,
        (((2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j + 1).choose (2 * n) : ℕ) : ℂ) *
          L.G (2 * n + 2 * j) * L.G (4 * n - 2 * j + 2) := by
  have hm := L.mertens_rolen_master_G_recurrence hn hn
  rw [show 4 * n + 2 * n + 2 = 6 * n + 2 by omega, show 4 * n + 2 * n + 1 = 6 * n + 1 by omega,
    show 2 * n + 2 * n = 4 * n by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_two] at hm
  linear_combination hm / 3

private lemma romik_binomial_identity {n j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    (((2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j + 1).choose (2 * n) : ℕ) : ℂ) *
        ((6 * n + 1 : ℂ) * ((2 * n).factorial : ℂ) ^ 2) =
      (((6 * n + 1).choose (2 * n) : ℕ) : ℂ) * ((4 * n + 1).factorial : ℂ) *
        (((2 * n).choose (2 * j - 1) : ℂ) / ((6 * n).choose (2 * n + 2 * j - 1) : ℂ)) := by
  rw [Finset.mem_Icc] at hj
  have hne6 : (((6 * n).choose (2 * n + 2 * j - 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  suffices hnat :
      (2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j + 1).choose (2 * n) * (6 * n + 1) *
        ((2 * n).factorial * (2 * n).factorial) * (6 * n).choose (2 * n + 2 * j - 1) =
      (6 * n + 1).choose (2 * n) * (4 * n + 1).factorial * (2 * n).choose (2 * j - 1) by
    have hcast : ((((2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j + 1).choose (2 * n) *
          (6 * n + 1) * ((2 * n).factorial * (2 * n).factorial) *
          (6 * n).choose (2 * n + 2 * j - 1) : ℕ) : ℂ)) =
        (((6 * n + 1).choose (2 * n) * (4 * n + 1).factorial *
          (2 * n).choose (2 * j - 1) : ℕ) : ℂ) := by exact_mod_cast hnat
    push_cast at hcast ⊢; apply mul_right_cancel₀ hne6; field_simp [hne6]; linear_combination hcast
  have f1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * n + 2 * j - 1) (k := 2 * n) (by omega)
  have f2 := Nat.choose_mul_factorial_mul_factorial (n := 4 * n - 2 * j + 1) (k := 2 * n) (by omega)
  have f3 := Nat.choose_mul_factorial_mul_factorial (n := 6 * n) (k := 2 * n + 2 * j - 1) (by omega)
  have f4 := Nat.choose_mul_factorial_mul_factorial (n := 6 * n + 1) (k := 2 * n) (by omega)
  have f5 := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := 2 * j - 1) (by omega)
  rw [show 2 * n + 2 * j - 1 - 2 * n = 2 * j - 1 by omega] at f1
  rw [show 4 * n - 2 * j + 1 - 2 * n = 2 * n - (2 * j - 1) by omega] at f2
  rw [show 6 * n - (2 * n + 2 * j - 1) = 4 * n - 2 * j + 1 by omega] at f3
  rw [show 6 * n + 1 - 2 * n = 4 * n + 1 by omega] at f4
  apply Nat.mul_right_cancel
    (Nat.mul_pos (Nat.factorial_pos (2 * j - 1)) (Nat.factorial_pos (2 * n - (2 * j - 1))))
  calc (2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j + 1).choose (2 * n) * (6 * n + 1) *
        ((2 * n).factorial * (2 * n).factorial) * (6 * n).choose (2 * n + 2 * j - 1) *
        ((2 * j - 1).factorial * (2 * n - (2 * j - 1)).factorial)
      = ((2 * n + 2 * j - 1).choose (2 * n) * (2 * n).factorial * (2 * j - 1).factorial) *
          ((4 * n - 2 * j + 1).choose (2 * n) * (2 * n).factorial *
            (2 * n - (2 * j - 1)).factorial) *
          (6 * n + 1) * (6 * n).choose (2 * n + 2 * j - 1) := by ring
    _ = (6 * n + 1) * ((6 * n).choose (2 * n + 2 * j - 1) *
          (2 * n + 2 * j - 1).factorial * (4 * n - 2 * j + 1).factorial) := by rw [f1, f2]; ring
    _ = (6 * n + 1).factorial := by rw [f3, ← Nat.factorial_succ (6 * n)]
    _ = (6 * n + 1).choose (2 * n) * (4 * n + 1).factorial * ((2 * n).choose (2 * j - 1) *
          (2 * j - 1).factorial * (2 * n - (2 * j - 1)).factorial) := by rw [← f4, f5]; ring
    _ = (6 * n + 1).choose (2 * n) * (4 * n + 1).factorial * (2 * n).choose (2 * j - 1) *
          ((2 * j - 1).factorial * (2 * n - (2 * j - 1)).factorial) := by ring

/-- **Romik's weight-$(6n + 2)$ recurrence** (factorial-choose quotient form) for lattice
Eisenstein sums ($n \ge 1$). -/
theorem romik_six_mul_add_two_G_recurrence (L : PeriodPair) {n : ℕ} (hn : 1 ≤ n) :
    ((6 * n + 1 : ℂ) * ((2 * n).factorial : ℂ) ^ 2) * L.G (6 * n + 2) =
      ((4 * n + 1).factorial : ℂ) * ∑ j ∈ Finset.Icc 1 n,
        (((2 * n).choose (2 * j - 1) : ℂ) / ((6 * n).choose (2 * n + 2 * j - 1) : ℂ)) *
          L.G (2 * n + 2 * j) * L.G (4 * n - 2 * j + 2) := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 * n ≤ 6 * n + 1)).ne')
  calc (((6 * n + 1).choose (2 * n) : ℕ) : ℂ) *
          (((6 * n + 1 : ℂ) * ((2 * n).factorial : ℂ) ^ 2) * L.G (6 * n + 2))
      = (((6 * n + 1 : ℂ) * ((2 * n).factorial : ℂ) ^ 2)) *
          ((((6 * n + 1).choose (2 * n) : ℕ) : ℂ) * L.G (6 * n + 2)) := by ring
    _ = ∑ j ∈ Finset.Icc 1 n,
          ((((2 * n + 2 * j - 1).choose (2 * n) *
              (4 * n - 2 * j + 1).choose (2 * n) : ℕ) : ℂ) *
            ((6 * n + 1 : ℂ) * ((2 * n).factorial : ℂ) ^ 2)) *
            L.G (2 * n + 2 * j) * L.G (4 * n - 2 * j + 2) := by
        rw [L.mertens_rolen_six_mul_add_two_G_recurrence hn, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (((6 * n + 1).choose (2 * n) : ℕ) : ℂ) * (((4 * n + 1).factorial : ℂ) *
          ∑ j ∈ Finset.Icc 1 n,
            (((2 * n).choose (2 * j - 1) : ℂ) / ((6 * n).choose (2 * n + 2 * j - 1) : ℂ)) *
              L.G (2 * n + 2 * j) * L.G (4 * n - 2 * j + 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [romik_binomial_identity hj]; ring

private lemma mertens_rolen_six_mul_lhs_choose {n : ℕ} (hn : 2 ≤ n) :
    (6 * n - 1).choose (2 * n - 2) + 2 * (6 * n - 1).choose (2 * n) =
      (6 * n + 1).choose (2 * n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 6 * (m + 2) - 1 = 6 * m + 11 by omega, show 6 * (m + 2) + 1 = 6 * m + 13 by omega,
    show 2 * (m + 2) - 2 = 2 * m + 2 by omega, show 2 * (m + 2) = 2 * m + 4 by omega]
  have hp1 : (6 * m + 13).choose (2 * m + 4) =
      (6 * m + 12).choose (2 * m + 3) + (6 * m + 12).choose (2 * m + 4) := by
    simpa [Nat.add_assoc] using Nat.choose_succ_succ (6 * m + 12) (2 * m + 3)
  have hp2 : (6 * m + 12).choose (2 * m + 3) =
      (6 * m + 11).choose (2 * m + 2) + (6 * m + 11).choose (2 * m + 3) := by
    simpa [Nat.add_assoc] using Nat.choose_succ_succ (6 * m + 11) (2 * m + 2)
  have hp3 : (6 * m + 12).choose (2 * m + 4) =
      (6 * m + 11).choose (2 * m + 3) + (6 * m + 11).choose (2 * m + 4) := by
    simpa [Nat.add_assoc] using Nat.choose_succ_succ (6 * m + 11) (2 * m + 3)
  have hrel : (6 * m + 11).choose (2 * m + 4) = 2 * (6 * m + 11).choose (2 * m + 3) := by
    have hr := Nat.choose_succ_right_eq (6 * m + 11) (2 * m + 3)
    rw [show 2 * m + 3 + 1 = 2 * m + 4 by omega,
      show 6 * m + 11 - (2 * m + 3) = 2 * (2 * m + 4) by omega] at hr
    exact Nat.mul_right_cancel (by omega : 0 < 2 * m + 4) (by linear_combination hr)
  omega

/-- **Mertens–Rolen weight-$6n$ recurrence** for lattice Eisenstein sums ($n \ge 2$). -/
theorem mertens_rolen_six_mul_G_recurrence (L : PeriodPair) {n : ℕ} (hn : 2 ≤ n) :
    ((6 * n + 1).choose (2 * n) : ℂ) * L.G (6 * n) =
      ∑ j ∈ Finset.Icc 1 n,
        (((2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j - 1).choose (2 * n) +
            2 * (2 * n + 2 * j - 1).choose (2 * n) *
              (4 * n - 2 * j - 1).choose (2 * n - 2) : ℕ) : ℂ) *
          L.G (2 * n + 2 * j) * L.G (4 * n - 2 * j) := by
  have hm := L.mertens_rolen_master_G_recurrence (n := n) (r := n - 1) (by omega) (by omega)
  rw [show 4 * n + 2 * (n - 1) + 1 = 6 * n - 1 by omega,
    show 4 * n + 2 * (n - 1) + 2 = 6 * n by omega,
    show 2 * (n - 1) = 2 * n - 2 by omega, mertens_rolen_six_mul_lhs_choose hn] at hm
  have hsum1 : (∑ j ∈ Finset.Icc 1 (n - 1),
        (((2 * n + 2 * j - 1).choose (2 * n) *
            (2 * n + (2 * n - 2) - 2 * j + 1).choose (2 * n) : ℕ) : ℂ) *
          L.G (2 * n + 2 * j) * L.G (2 * n + (2 * n - 2) - 2 * j + 2)) =
      ∑ j ∈ Finset.Icc 1 n,
        (((2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j - 1).choose (2 * n) : ℕ) : ℂ) *
          L.G (2 * n + 2 * j) * L.G (4 * n - 2 * j) := by
    rw [Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : n - 1 ≤ n))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
      rw [show 2 * n + (2 * n - 2) - 2 * j + 1 = 4 * n - 2 * j - 1 by omega,
        show 2 * n + (2 * n - 2) - 2 * j + 2 = 4 * n - 2 * j by omega]
    · intro j hj hnot; rw [Finset.mem_Icc] at hj hnot
      have hjn : j = n := by omega
      subst hjn
      have hcz : (2 * j + (2 * j - 2) - 2 * j + 1).choose (2 * j) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hcz]; simp
  have hsum2 : (∑ j ∈ Finset.Icc 1 n,
        (((2 * n + 2 * j - 1).choose (2 * n) *
            (2 * n + (2 * n - 2) - 2 * j + 1).choose (2 * n - 2) : ℕ) : ℂ) *
          L.G (2 * n + 2 * j) * L.G (2 * n + (2 * n - 2) - 2 * j + 2)) =
      ∑ j ∈ Finset.Icc 1 n,
        (((2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j - 1).choose (2 * n - 2) : ℕ) : ℂ) *
          L.G (2 * n + 2 * j) * L.G (4 * n - 2 * j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
    rw [show 2 * n + (2 * n - 2) - 2 * j + 1 = 4 * n - 2 * j - 1 by omega,
      show 2 * n + (2 * n - 2) - 2 * j + 2 = 4 * n - 2 * j by omega]
  rw [hsum1, hsum2, Finset.mul_sum, ← Finset.sum_add_distrib] at hm
  rw [hm]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

/-- **Sharpness of $2 \le n$ in Mertens–Rolen's weight-$6n$ recurrence**: on
`UpperHalfPlane.ρ.periodPair`, $G_4 = 0$ and $G_6 \neq 0$, refuting the $n = 1$ identity. -/
theorem mertens_rolen_six_mul_G_one_ne_on_rho :
    UpperHalfPlane.ρ.periodPair.G 4 = 0 ∧ UpperHalfPlane.ρ.periodPair.G 6 ≠ 0 ∧
      ((7 : ℕ).choose 2 : ℂ) * UpperHalfPlane.ρ.periodPair.G 6 ≠
        2 * ((3 : ℕ).choose 2 : ℂ) * ((1 : ℕ).choose 0 : ℂ) *
          UpperHalfPlane.ρ.periodPair.G 4 * UpperHalfPlane.ρ.periodPair.G 2 := by
  have hG4 : UpperHalfPlane.ρ.periodPair.G 4 = 0 := by
    rw [← ModularForm.eisensteinG_eq_G_periodPair (by decide : 3 ≤ 4) UpperHalfPlane.ρ,
      ModularForm.eisensteinG_four_apply, TauCeti.ModularForm.E₄_ρ, mul_zero]
  have hG6 : UpperHalfPlane.ρ.periodPair.G 6 ≠ 0 := by
    rw [← ModularForm.eisensteinG_eq_G_periodPair (by decide : 3 ≤ 6) UpperHalfPlane.ρ,
      ModularForm.eisensteinG_six_apply]
    have hπ0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 6 hπ0)) (by norm_num))
      TauCeti.ModularForm.E₆_ρ_ne_zero
  refine ⟨hG4, hG6, ?_⟩; rw [hG4]; simp only [mul_zero, zero_mul, ne_eq]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by decide : (7 : ℕ).choose 2 ≠ 0)) hG6

/-- **Mertens–Rolen weight-$(6n + 4)$ recurrence** for lattice Eisenstein sums ($n \ge 1$). -/
theorem mertens_rolen_six_mul_add_four_G_recurrence (L : PeriodPair) {n : ℕ} (hn : 1 ≤ n) :
    (((6 * n + 3).choose (2 * n + 2) + 2 * (6 * n + 3).choose (2 * n) : ℕ) : ℂ) *
        L.G (6 * n + 4) =
      ∑ j ∈ Finset.Icc 1 (n + 1),
        (((2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j + 3).choose (2 * n) +
            2 * (2 * n + 2 * j - 1).choose (2 * n) *
              (4 * n - 2 * j + 3).choose (2 * n + 2) : ℕ) : ℂ) *
          L.G (2 * n + 2 * j) * L.G (4 * n - 2 * j + 4) := by
  have hm := L.mertens_rolen_master_G_recurrence (n := n) (r := n + 1) hn (by omega)
  rw [show 4 * n + 2 * (n + 1) + 1 = 6 * n + 3 by omega,
    show 4 * n + 2 * (n + 1) + 2 = 6 * n + 4 by omega,
    show 2 * (n + 1) = 2 * n + 2 by omega] at hm
  have hsum1 : (∑ j ∈ Finset.Icc 1 (n + 1),
        (((2 * n + 2 * j - 1).choose (2 * n) *
            (2 * n + (2 * n + 2) - 2 * j + 1).choose (2 * n) : ℕ) : ℂ) *
          L.G (2 * n + 2 * j) * L.G (2 * n + (2 * n + 2) - 2 * j + 2)) =
      ∑ j ∈ Finset.Icc 1 (n + 1),
        (((2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j + 3).choose (2 * n) : ℕ) : ℂ) *
          L.G (2 * n + 2 * j) * L.G (4 * n - 2 * j + 4) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
    rw [show 2 * n + (2 * n + 2) - 2 * j + 1 = 4 * n - 2 * j + 3 by omega,
      show 2 * n + (2 * n + 2) - 2 * j + 2 = 4 * n - 2 * j + 4 by omega]
  have hsum2 : (∑ j ∈ Finset.Icc 1 n,
        (((2 * n + 2 * j - 1).choose (2 * n) *
            (2 * n + (2 * n + 2) - 2 * j + 1).choose (2 * n + 2) : ℕ) : ℂ) *
          L.G (2 * n + 2 * j) * L.G (2 * n + (2 * n + 2) - 2 * j + 2)) =
      ∑ j ∈ Finset.Icc 1 (n + 1),
        (((2 * n + 2 * j - 1).choose (2 * n) *
            (4 * n - 2 * j + 3).choose (2 * n + 2) : ℕ) : ℂ) *
          L.G (2 * n + 2 * j) * L.G (4 * n - 2 * j + 4) := by
    rw [Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : n ≤ n + 1))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
      rw [show 2 * n + (2 * n + 2) - 2 * j + 1 = 4 * n - 2 * j + 3 by omega,
        show 2 * n + (2 * n + 2) - 2 * j + 2 = 4 * n - 2 * j + 4 by omega]
    · intro j hj hnot; rw [Finset.mem_Icc] at hj hnot
      have hjn : j = n + 1 := by omega
      subst hjn
      have hcz : (2 * n + (2 * n + 2) - 2 * (n + 1) + 1).choose (2 * n + 2) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hcz]; simp
  rw [hsum1, hsum2, Finset.mul_sum, ← Finset.sum_add_distrib] at hm
  rw [hm]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

end PeriodPair

/-! ### 6. Level-One `ModularForm.eisensteinG` Recurrences and Low-Weight Evaluations -/

namespace ModularForm

/-- **Mertens–Rolen master two-parameter recurrence** for level-one Eisenstein series $G_k$
($n, r \ge 1$). -/
theorem mertens_rolen_master_eisensteinG_recurrence {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (τ : ℍ) :
    (((4 * n + 2 * r + 1).choose (2 * r) + 2 * (4 * n + 2 * r + 1).choose (2 * n) : ℕ) : ℂ) *
        eisensteinG (by omega : 3 ≤ 4 * n + 2 * r + 2) τ =
      (∑ j ∈ (Finset.Icc 1 r).attach,
        (((2 * n + 2 * j.val - 1).choose (2 * n) *
            (2 * n + 2 * r - 2 * j.val + 1).choose (2 * n) : ℕ) : ℂ) *
          eisensteinG (by have := Finset.mem_Icc.mp j.property; omega : 3 ≤ 2 * n + 2 * j.val) τ *
          eisensteinG
            (by have := Finset.mem_Icc.mp j.property; omega : 3 ≤
                2 * n + 2 * r - 2 * j.val + 2) τ) +
      2 * ∑ j ∈ (Finset.Icc 1 n).attach,
        (((2 * n + 2 * j.val - 1).choose (2 * n) *
            (2 * n + 2 * r - 2 * j.val + 1).choose (2 * r) : ℕ) : ℂ) *
          eisensteinG (by have := Finset.mem_Icc.mp j.property; omega : 3 ≤ 2 * n + 2 * j.val) τ *
          eisensteinG
            (by have := Finset.mem_Icc.mp j.property; omega : 3 ≤
                2 * n + 2 * r - 2 * j.val + 2) τ := by
  rw [eisensteinG_eq_G_periodPair, τ.periodPair.mertens_rolen_master_G_recurrence hn hr,
    ← Finset.sum_attach (Finset.Icc 1 r), ← Finset.sum_attach (Finset.Icc 1 n)]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair]
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair]

/-- **Romik / Mertens–Rolen weight-$(6n + 2)$ recurrence** (binomial form) for level-one
Eisenstein series $G_k$ ($n \ge 1$). -/
theorem mertens_rolen_six_mul_add_two_eisensteinG_recurrence {n : ℕ} (hn : 1 ≤ n) (τ : ℍ) :
    ((6 * n + 1).choose (2 * n) : ℂ) * eisensteinG (by omega : 3 ≤ 6 * n + 2) τ =
      ∑ j ∈ (Finset.Icc 1 n).attach,
        (((2 * n + 2 * j.val - 1).choose (2 * n) *
            (4 * n - 2 * j.val + 1).choose (2 * n) : ℕ) : ℂ) *
          eisensteinG (by have := Finset.mem_Icc.mp j.property; omega : 3 ≤ 2 * n + 2 * j.val) τ *
          eisensteinG (by have :=
              Finset.mem_Icc.mp j.property; omega : 3 ≤ 4 * n - 2 * j.val + 2) τ := by
  rw [eisensteinG_eq_G_periodPair, τ.periodPair.mertens_rolen_six_mul_add_two_G_recurrence hn,
    ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair]

/-- **Romik's weight-$(6n + 2)$ recurrence** (factorial-choose quotient form) for level-one
Eisenstein series $G_k$ ($n \ge 1$). -/
theorem romik_six_mul_add_two_eisensteinG_recurrence {n : ℕ} (hn : 1 ≤ n) (τ : ℍ) :
    ((6 * n + 1 : ℂ) * ((2 * n).factorial : ℂ) ^ 2) * eisensteinG (by omega : 3 ≤ 6 * n + 2) τ =
      ((4 * n + 1).factorial : ℂ) * ∑ j ∈ (Finset.Icc 1 n).attach,
        (((2 * n).choose (2 * j.val - 1) : ℂ) / ((6 * n).choose (2 * n + 2 * j.val - 1) : ℂ)) *
          eisensteinG (by have := Finset.mem_Icc.mp j.property; omega : 3 ≤ 2 * n + 2 * j.val) τ *
          eisensteinG (by have :=
              Finset.mem_Icc.mp j.property; omega : 3 ≤ 4 * n - 2 * j.val + 2) τ := by
  rw [eisensteinG_eq_G_periodPair, τ.periodPair.romik_six_mul_add_two_G_recurrence hn,
    ← Finset.sum_attach]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair]

/-- **Mertens–Rolen weight-$6n$ recurrence** for level-one Eisenstein series $G_k$ ($n \ge 2$). -/
theorem mertens_rolen_six_mul_eisensteinG_recurrence {n : ℕ} (hn : 2 ≤ n) (τ : ℍ) :
    ((6 * n + 1).choose (2 * n) : ℂ) * eisensteinG (by omega : 3 ≤ 6 * n) τ =
      ∑ j ∈ (Finset.Icc 1 n).attach,
        (((2 * n + 2 * j.val - 1).choose (2 * n) * (4 * n - 2 * j.val - 1).choose (2 * n) +
            2 * (2 * n + 2 * j.val - 1).choose (2 * n) *
              (4 * n - 2 * j.val - 1).choose (2 * n - 2) : ℕ) : ℂ) *
          eisensteinG (by have := Finset.mem_Icc.mp j.property; omega : 3 ≤ 2 * n + 2 * j.val) τ *
          eisensteinG (by have :=
              Finset.mem_Icc.mp j.property; omega : 3 ≤ 4 * n - 2 * j.val) τ := by
  rw [eisensteinG_eq_G_periodPair, τ.periodPair.mertens_rolen_six_mul_G_recurrence hn,
    ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair]

/-- **Mertens–Rolen weight-$(6n + 4)$ recurrence** for level-one Eisenstein series $G_k$
($n \ge 1$). -/
theorem mertens_rolen_six_mul_add_four_eisensteinG_recurrence {n : ℕ} (hn : 1 ≤ n) (τ : ℍ) :
    (((6 * n + 3).choose (2 * n + 2) + 2 * (6 * n + 3).choose (2 * n) : ℕ) : ℂ) *
        eisensteinG (by omega : 3 ≤ 6 * n + 4) τ =
      ∑ j ∈ (Finset.Icc 1 (n + 1)).attach,
        (((2 * n + 2 * j.val - 1).choose (2 * n) * (4 * n - 2 * j.val + 3).choose (2 * n) +
            2 * (2 * n + 2 * j.val - 1).choose (2 * n) *
              (4 * n - 2 * j.val + 3).choose (2 * n + 2) : ℕ) : ℂ) *
          eisensteinG (by have := Finset.mem_Icc.mp j.property; omega : 3 ≤ 2 * n + 2 * j.val) τ *
          eisensteinG (by have :=
              Finset.mem_Icc.mp j.property; omega : 3 ≤ 4 * n - 2 * j.val + 4) τ := by
  rw [eisensteinG_eq_G_periodPair, τ.periodPair.mertens_rolen_six_mul_add_four_G_recurrence hn,
    ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair]

/-- Concrete weight-$8$ evaluation: $G_8(\tau) = \frac{3}{7}\,G_4(\tau)^2$ on $\mathbb{H}$. -/
theorem eisensteinG_eight_apply (τ : ℍ) :
    eisensteinG (by decide : 3 ≤ 8) τ = (3 / 7 : ℂ) * eisensteinG (by decide : 3 ≤ 4) τ ^ 2 := by
  have h := τ.periodPair.mertens_rolen_six_mul_add_two_G_recurrence (n := 1) le_rfl
  rw [show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton] at h; norm_num [Nat.choose] at h
  rw [eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair]; linear_combination h / 21

/-- Concrete weight-$10$ evaluation: $G_{10}(\tau) = \frac{5}{11}\,G_4(\tau)\,G_6(\tau)$ on
$\mathbb{H}$. -/
theorem eisensteinG_ten_apply (τ : ℍ) :
    eisensteinG (by decide : 3 ≤ 10) τ =
      (5 / 11 : ℂ) * eisensteinG (by decide : 3 ≤ 4) τ * eisensteinG (by decide : 3 ≤ 6) τ := by
  have h := τ.periodPair.mertens_rolen_six_mul_add_four_G_recurrence (n := 1) le_rfl
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)] at h
  norm_num [Nat.choose] at h
  rw [eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair]
  linear_combination h / 198

/-- Concrete weight-$12$ evaluation:
$G_{12}(\tau) = \frac{18}{143}\,G_4(\tau)^3 + \frac{25}{143}\,G_6(\tau)^2$ on $\mathbb{H}$. -/
theorem eisensteinG_twelve_apply (τ : ℍ) :
    eisensteinG (by decide : 3 ≤ 12) τ =
      (18 / 143 : ℂ) * eisensteinG (by decide : 3 ≤ 4) τ ^ 3 +
        (25 / 143 : ℂ) * eisensteinG (by decide : 3 ≤ 6) τ ^ 2 := by
  have h12 := τ.periodPair.mertens_rolen_six_mul_G_recurrence (n := 2) le_rfl
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)] at h12
  norm_num [Nat.choose] at h12
  have h8 := eisensteinG_eight_apply τ
  rw [eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair] at h8
  rw [eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair]
  rw [h8] at h12; linear_combination h12 / 715

/-- Concrete weight-$14$ evaluation:
$G_{14}(\tau) = \frac{30}{143}\,G_4(\tau)^2\,G_6(\tau)$ on $\mathbb{H}$. -/
theorem eisensteinG_fourteen_apply (τ : ℍ) :
    eisensteinG (by decide : 3 ≤ 14) τ =
      (30 / 143 : ℂ) * eisensteinG (by decide : 3 ≤ 4) τ ^ 2 *
        eisensteinG (by decide : 3 ≤ 6) τ := by
  have h14 := τ.periodPair.mertens_rolen_six_mul_add_two_G_recurrence (n := 2) (by decide)
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)] at h14
  norm_num [Nat.choose] at h14
  have h8 := eisensteinG_eight_apply τ
  rw [eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair] at h8
  rw [eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair, eisensteinG_eq_G_periodPair]
  rw [h8] at h14; linear_combination h14 / 715

end ModularForm

end
