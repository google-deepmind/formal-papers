module

public import PaperLib.NumberTheory.ModularForms.WeierstrassQuasiPeriod.Basic

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Invariants
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Series
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# Holomorphic $\tau$-Differentiation of Weierstrass Functions and Quasi-Periods

This module develops complex $\tau$-differentiation along `ofComplex` on $\mathbb{H}$ for the
lattice Eisenstein series $G_n(\tau)$, invariants $g_2(\tau), g_3(\tau)$, quasi-period
$\eta_1(\tau)$, Weierstrass functions $\wp_{\Lambda_\tau}(z)$ and $\wp'_{\Lambda_\tau}(z)$, and
the normalized quasi-periodic function $\zeta_1(\tau, z)$:

1. **Eisenstein series and invariant derivatives**: `UpperHalfPlane.dotG`, `UpperHalfPlane.dotG2`,
   `UpperHalfPlane.dotG3`, and `UpperHalfPlane.dotEta1`, together with Ramanujan's differential
   formulas (`UpperHalfPlane.dotG2_eq`, `UpperHalfPlane.dotG2_eq_ramanujan`,
   `UpperHalfPlane.dotG3_eq`, `UpperHalfPlane.dotG3_eq_ramanujan`, `UpperHalfPlane.dotEta1_eq`,
   `UpperHalfPlane.dotEta1_eq_ramanujan`).
2. **Joint $(z, \tau)$-differentiability and mixed partials**: joint $\mathbb{C}$-Fréchet
   differentiability away from $\{(z, \tau) : z \in \mathbb{Z}\tau + \mathbb{Z}\}$, yielding
   `UpperHalfPlane.hasDerivAt_tau_weierstrassP`, `UpperHalfPlane.hasDerivAt_tau_derivWeierstrassP`,
   `UpperHalfPlane.hasDerivAt_tau_zeta1`, and commutativity of $\partial_z$ and $\partial_\tau$
   (`UpperHalfPlane.hasDerivAt_z_dotWeierstrassP`, `UpperHalfPlane.hasDerivAt_z_dotZeta1`).
3. **Shift, parity, and local boundary laws**: parity and $1$-periodicity of
   `UpperHalfPlane.dotWeierstrassP`, `UpperHalfPlane.dotDerivWeierstrassP`, and
   `UpperHalfPlane.dotZeta1`, $\tau$-shift laws (`UpperHalfPlane.dotWeierstrassP_add_tau`,
   `UpperHalfPlane.dotDerivWeierstrassP_add_tau`, `UpperHalfPlane.dotZeta1_add_tau`), and
   `UpperHalfPlane.tendsto_dotZeta1_nhdsWithin_zero`.

## Main declarations

- `UpperHalfPlane.dotG`, `UpperHalfPlane.dotG_def`, `UpperHalfPlane.hasDerivAt_G`,
  `UpperHalfPlane.dotG_eq_tsum`, `UpperHalfPlane.dotG_of_odd`
- `UpperHalfPlane.dotG2`, `UpperHalfPlane.dotG2_def`, `UpperHalfPlane.hasDerivAt_g2`,
  `UpperHalfPlane.dotG2_eq`, `UpperHalfPlane.dotG2_eq_ramanujan`
- `UpperHalfPlane.dotG3`, `UpperHalfPlane.dotG3_def`, `UpperHalfPlane.hasDerivAt_g3`,
  `UpperHalfPlane.dotG3_eq`, `UpperHalfPlane.dotG3_eq_ramanujan`
- `UpperHalfPlane.dotEta1`, `UpperHalfPlane.dotEta1_def`, `UpperHalfPlane.hasDerivAt_eta1`,
  `UpperHalfPlane.dotEta1_eq`, `UpperHalfPlane.dotEta1_eq_ramanujan`
- `UpperHalfPlane.dotWeierstrassP`, `UpperHalfPlane.dotWeierstrassP_def`,
  `UpperHalfPlane.hasDerivAt_tau_weierstrassP`, `UpperHalfPlane.hasDerivAt_z_dotWeierstrassP`,
  `UpperHalfPlane.dotWeierstrassP_neg`, `UpperHalfPlane.dotWeierstrassP_zero`,
  `UpperHalfPlane.dotWeierstrassP_add_one`, `UpperHalfPlane.dotWeierstrassP_add_tau`
- `UpperHalfPlane.dotDerivWeierstrassP`, `UpperHalfPlane.dotDerivWeierstrassP_def`,
  `UpperHalfPlane.hasDerivAt_tau_derivWeierstrassP`,
  `UpperHalfPlane.dotDerivWeierstrassP_neg`, `UpperHalfPlane.dotDerivWeierstrassP_zero`,
  `UpperHalfPlane.dotDerivWeierstrassP_add_one`,
  `UpperHalfPlane.dotDerivWeierstrassP_add_tau`
- `UpperHalfPlane.dotZeta1`, `UpperHalfPlane.dotZeta1_def`,
  `UpperHalfPlane.hasDerivAt_tau_zeta1`, `UpperHalfPlane.hasDerivAt_z_dotZeta1`,
  `UpperHalfPlane.tendsto_dotZeta1_nhdsWithin_zero`, `UpperHalfPlane.dotZeta1_neg`,
  `UpperHalfPlane.dotZeta1_zero`, `UpperHalfPlane.dotZeta1_add_one`,
  `UpperHalfPlane.dotZeta1_add_tau`
- `UpperHalfPlane.isOpen_compl_lattice_prod`, `UpperHalfPlane.differentiableOn_weierstrassP_prod`,
  `UpperHalfPlane.differentiableOn_derivWeierstrassP_prod`,
  `UpperHalfPlane.differentiableOn_zeta1_prod`

## References

* Alexander Polishchuk, *On supercurves of genus 1 with an underlying odd spin structure*,
  arXiv:2403.02424 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter PeriodPair Set Topology
open scoped ComplexConjugate Manifold MatrixGroups Real UpperHalfPlane

namespace UpperHalfPlane

/-! ### Holomorphic $\tau$-Differentiation of $G_n$, $g_2$, $g_3$, and $\eta_1$ -/

/-- Holomorphic $\tau$-derivative of $G_n(\tau) = G_n(\mathbb{Z}\tau + \mathbb{Z})$ along
`ofComplex` at $(\tau : \mathbb{C}) \in \mathbb{H}_{\circ}$. -/
def dotG (n : ℕ) (τ : ℍ) : ℂ :=
  deriv (fun w : ℂ ↦ (ofComplex w).periodPair.G n) τ

/-- Explicit definition of `UpperHalfPlane.dotG`. -/
theorem dotG_def (n : ℕ) (τ : ℍ) :
    τ.dotG n = deriv (fun w : ℂ ↦ (ofComplex w).periodPair.G n) τ :=
  (rfl)

/-- Holomorphic $\tau$-derivative of $g_2(\tau) = g_2(\mathbb{Z}\tau + \mathbb{Z})$. -/
def dotG2 (τ : ℍ) : ℂ :=
  deriv (fun w : ℂ ↦ (ofComplex w).periodPair.g₂) τ

/-- Explicit definition of `UpperHalfPlane.dotG2`. -/
theorem dotG2_def (τ : ℍ) :
    τ.dotG2 = deriv (fun w : ℂ ↦ (ofComplex w).periodPair.g₂) τ :=
  (rfl)

/-- Holomorphic $\tau$-derivative of $g_3(\tau) = g_3(\mathbb{Z}\tau + \mathbb{Z})$. -/
def dotG3 (τ : ℍ) : ℂ :=
  deriv (fun w : ℂ ↦ (ofComplex w).periodPair.g₃) τ

/-- Explicit definition of `UpperHalfPlane.dotG3`. -/
theorem dotG3_def (τ : ℍ) :
    τ.dotG3 = deriv (fun w : ℂ ↦ (ofComplex w).periodPair.g₃) τ :=
  (rfl)

/-- Holomorphic $\tau$-derivative of $\eta_1(\tau) = \eta_{\Lambda_\tau}(1)$. -/
def dotEta1 (τ : ℍ) : ℂ :=
  deriv (fun w : ℂ ↦ (ofComplex w).eta1) τ

/-- Explicit definition of `UpperHalfPlane.dotEta1`. -/
theorem dotEta1_def (τ : ℍ) :
    τ.dotEta1 = deriv (fun w : ℂ ↦ (ofComplex w).eta1) τ :=
  (rfl)

/-- Holomorphic $\tau$-derivative of $\wp_{\Lambda_\tau}(z)$ at fixed $z \in \mathbb{C}$. -/
def dotWeierstrassP (τ : ℍ) (z : ℂ) : ℂ :=
  deriv (fun w : ℂ ↦ ℘[(ofComplex w).periodPair] z) τ

/-- Explicit definition of `UpperHalfPlane.dotWeierstrassP`. -/
theorem dotWeierstrassP_def (τ : ℍ) (z : ℂ) :
    τ.dotWeierstrassP z = deriv (fun w : ℂ ↦ ℘[(ofComplex w).periodPair] z) τ :=
  (rfl)

/-- Holomorphic $\tau$-derivative of $\wp'_{\Lambda_\tau}(z)$ at fixed $z \in \mathbb{C}$. -/
def dotDerivWeierstrassP (τ : ℍ) (z : ℂ) : ℂ :=
  deriv (fun w : ℂ ↦ ℘'[(ofComplex w).periodPair] z) τ

/-- Explicit definition of `UpperHalfPlane.dotDerivWeierstrassP`. -/
theorem dotDerivWeierstrassP_def (τ : ℍ) (z : ℂ) :
    τ.dotDerivWeierstrassP z = deriv (fun w : ℂ ↦ ℘'[(ofComplex w).periodPair] z) τ :=
  (rfl)

/-- Holomorphic $\tau$-derivative of $\zeta_1(\tau, z)$ at fixed $z \in \mathbb{C}$. -/
def dotZeta1 (τ : ℍ) (z : ℂ) : ℂ :=
  deriv (fun w : ℂ ↦ (ofComplex w).zeta1 z) τ

/-- Explicit definition of `UpperHalfPlane.dotZeta1`. -/
theorem dotZeta1_def (τ : ℍ) (z : ℂ) :
    τ.dotZeta1 z = deriv (fun w : ℂ ↦ (ofComplex w).zeta1 z) τ :=
  (rfl)

private lemma exists_ball_tau_lower_bound (τ₀ : ℍ) :
    ∃ δ₀ > 0, ∃ c₀ > 0,
      Metric.ball (τ₀ : ℂ) δ₀ ⊆ {t : ℂ | 0 < t.im} ∧
      ∀ t ∈ Metric.ball (τ₀ : ℂ) δ₀, ∀ y : Fin 2 → ℤ,
        c₀ * ‖y‖ ≤ ‖(y 0 : ℂ) * t + y 1‖ := by
  let δ₀ : ℝ := τ₀.im / 2
  have hδ₀_def : δ₀ = τ₀.im / 2 := rfl
  have hδ₀ : 0 < δ₀ := half_pos τ₀.im_pos
  let A : ℝ := |τ₀.re| + δ₀
  let B : ℝ := τ₀.im / 2
  have hB_def : B = τ₀.im / 2 := rfl
  have hB : 0 < B := half_pos τ₀.im_pos
  set c₀ : ℝ := EisensteinSeries.r ⟨⟨A, B⟩, hB⟩
  have hc₀ : 0 < c₀ := EisensteinSeries.r_pos _
  refine ⟨δ₀, hδ₀, c₀, hc₀, fun t ht ↦ ?_, fun t ht y ↦ ?_⟩
  · have him : |t.im - τ₀.im| < δ₀ :=
      (Complex.abs_im_le_norm (t - τ₀)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using ht)
    have hlt : τ₀.im - δ₀ < t.im := by linarith [(abs_lt.mp him).1]
    change 0 < t.im
    linarith [hδ₀_def]
  · have hre : |t.re - τ₀.re| < δ₀ :=
      (Complex.abs_re_le_norm (t - τ₀)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using ht)
    have him : |t.im - τ₀.im| < δ₀ :=
      (Complex.abs_im_le_norm (t - τ₀)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using ht)
    have htim : B < t.im := by linarith [(abs_lt.mp him).1, hB_def]
    have htre : |t.re| ≤ A := by
      have h1 : |t.re| = |τ₀.re + (t.re - τ₀.re)| := by ring_nf
      rw [h1]
      exact (abs_add_le _ _).trans (by linarith [hre])
    let τ : ℍ := ⟨t, hB.trans htim⟩
    have hstrip : τ ∈ verticalStrip A B := ⟨htre, htim.le⟩
    by_cases hy : y = 0
    · subst hy; simp
    · exact (mul_le_mul_of_nonneg_right
        (EisensteinSeries.r_lower_bound_on_verticalStrip τ hB hstrip) (norm_nonneg y)).trans
        (EisensteinSeries.r_mul_max_le τ hy)

private lemma G_periodPair_eq_tsum (τ : ℍ) (n : ℕ) :
    τ.periodPair.G n = ∑' y : Fin 2 → ℤ, (((y 0 : ℂ) * τ + y 1) ^ n)⁻¹ := by
  let e : (Fin 2 → ℤ) ≃ τ.periodPair.lattice :=
    (finTwoArrowEquiv ℤ).trans τ.periodPair.latticeEquivProd.symm.toEquiv
  rw [PeriodPair.G, ← e.tsum_eq]
  refine tsum_congr fun y ↦ ?_
  simp [e, PeriodPair.latticeEquiv_symm_apply]

private lemma norm_coord_le (y : Fin 2 → ℤ) : ‖(y 0 : ℂ)‖ ≤ ‖y‖ := by
  calc ‖(y 0 : ℂ)‖ = ‖y 0‖ := by rw [Complex.norm_intCast, Int.norm_eq_abs]
    _ ≤ ‖y‖ := norm_le_pi_norm y 0

private lemma one_le_norm_of_ne_zero {y : Fin 2 → ℤ} (hy : y ≠ 0) : (1 : ℝ) ≤ ‖y‖ := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [EisensteinSeries.norm_eq_max_natAbs] at hpos ⊢
  exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < max (y 0).natAbs (y 1).natAbs)

private lemma hasDerivAt_tsum_of_bound {U : Set ℂ} (hU : IsOpen U)
    {φ φ' : (Fin 2 → ℤ) → ℂ → ℂ} {F : ℂ → ℂ}
    (hF : ∀ z ∈ U, HasSum (fun y ↦ φ y z) (F z))
    (hφ : ∀ y, ∀ z ∈ U, HasDerivAt (φ y) (φ' y z) z)
    {C : ℝ} (hC : ∀ᶠ y in cofinite, ∀ z ∈ U, ‖φ' y z‖ ≤ C * ‖y‖ ^ (-3 : ℝ))
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    HasDerivAt F (∑' y : Fin 2 → ℤ, φ' y z₀) z₀ := by
  have hsum_maj : Summable fun y : Fin 2 → ℤ ↦ C * ‖y‖ ^ (-3 : ℝ) :=
    (EisensteinSeries.summable_one_div_norm_rpow (by norm_num)).mul_left C
  have hunif : TendstoUniformlyOn (fun t : Finset (Fin 2 → ℤ) ↦ fun z ↦ ∑ y ∈ t, φ' y z)
      (fun z ↦ ∑' y : Fin 2 → ℤ, φ' y z) atTop U :=
    tendstoUniformlyOn_tsum_of_cofinite_eventually hsum_maj hC
  exact hasDerivAt_of_tendstoUniformlyOn hU hunif
    (Eventually.of_forall fun t z hz ↦ HasDerivAt.fun_sum fun y _ ↦ hφ y z hz)
    (fun z hz ↦ hF z hz) hz₀

private lemma hasDerivAt_G_aux {n : ℕ} (hn : 3 ≤ n) (τ : ℍ) :
    HasDerivAt (fun w : ℂ ↦ (ofComplex w).periodPair.G n)
      (∑' y : Fin 2 → ℤ, -(n : ℂ) * (y 0 : ℂ) * (((y 0 : ℂ) * τ + y 1) ^ (n + 1))⁻¹) τ := by
  obtain ⟨δ₀, hδ₀, c₀, hc₀, hU_sub, hlow⟩ := exists_ball_tau_lower_bound τ
  let φ : (Fin 2 → ℤ) → ℂ → ℂ := fun y t ↦ (((y 0 : ℂ) * t + y 1) ^ n)⁻¹
  let φ' : (Fin 2 → ℤ) → ℂ → ℂ :=
    fun y t ↦ -(n : ℂ) * (y 0 : ℂ) * (((y 0 : ℂ) * t + y 1) ^ (n + 1))⁻¹
  have hF : ∀ t ∈ Metric.ball (τ : ℂ) δ₀,
      HasSum (fun y ↦ φ y t) ((ofComplex t).periodPair.G n) := by
    intro t ht
    have htim : 0 < t.im := hU_sub ht
    rw [ofComplex_apply_of_im_pos htim, G_periodPair_eq_tsum ⟨t, htim⟩ n]
    refine Summable.hasSum <| Summable.of_norm ?_
    refine ((EisensteinSeries.summable_one_div_norm_rpow
      (by exact_mod_cast (by omega : 2 < n) : (2 : ℝ) < n)).mul_left
      (c₀ ^ (-(n : ℝ)))).of_norm_bounded fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    by_cases hy : y = 0
    · subst hy
      simp only [φ, Pi.zero_apply, Int.cast_zero, zero_mul, add_zero, zero_pow (by omega : n ≠ 0),
        inv_zero, norm_zero]
      positivity
    · have hyl : c₀ * ‖y‖ ≤ ‖(y 0 : ℂ) * t + y 1‖ := hlow t ht y
      have hpos : 0 < ‖(y 0 : ℂ) * t + y 1‖ :=
        lt_of_lt_of_le (mul_pos hc₀ (norm_pos_iff.mpr hy)) hyl
      simp only [φ, norm_inv, norm_pow, ← Real.rpow_natCast]
      rw [← Real.rpow_neg hpos.le]
      calc ‖(y 0 : ℂ) * t + y 1‖ ^ (-(n : ℝ))
          ≤ (c₀ * ‖y‖) ^ (-(n : ℝ)) := Real.rpow_le_rpow_of_nonpos
            (mul_pos hc₀ (norm_pos_iff.mpr hy)) hyl (neg_nonpos.mpr (Nat.cast_nonneg n))
        _ = c₀ ^ (-(n : ℝ)) * ‖y‖ ^ (-(n : ℝ)) := Real.mul_rpow hc₀.le (norm_nonneg _)
  have hφ (y : Fin 2 → ℤ) : ∀ t ∈ Metric.ball (τ : ℂ) δ₀, HasDerivAt (φ y) (φ' y t) t := by
    intro t ht
    by_cases hy : y = 0
    · subst hy
      have h0 : φ 0 = 0 := funext fun w ↦ by simp [φ, zero_pow (by omega : n ≠ 0)]
      simp [φ', h0]
    · have hne : (y 0 : ℂ) * t + y 1 ≠ 0 := norm_pos_iff.mp
        (lt_of_lt_of_le (mul_pos hc₀ (norm_pos_iff.mpr hy)) (hlow t ht y))
      have hlin : HasDerivAt (fun w : ℂ ↦ (y 0 : ℂ) * w + y 1) (y 0 : ℂ) t := by
        simpa using ((hasDerivAt_id t).const_mul (y 0 : ℂ)).add_const (y 1 : ℂ)
      refine ((hlin.pow n).inv (pow_ne_zero n hne)).congr_deriv ?_
      simp only [φ', Pi.pow_apply]
      have hpow : ((y 0 : ℂ) * t + y 1) ^ (n - 1) * ((y 0 : ℂ) * t + y 1) ^ (n + 1) =
          ((y 0 : ℂ) * t + y 1) ^ (n * 2) := by
        rw [← pow_add]; congr 1; omega
      field_simp [hne]
      rw [← pow_mul, ← hpow]
      ring
  have hC : ∀ᶠ y in cofinite, ∀ t ∈ Metric.ball (τ : ℂ) δ₀,
      ‖φ' y t‖ ≤ ((n : ℝ) * c₀ ^ (-(n + 1 : ℝ))) * ‖y‖ ^ (-3 : ℝ) := by
    filter_upwards [eventually_cofinite_ne (0 : Fin 2 → ℤ)] with y hy t ht
    have hyl : c₀ * ‖y‖ ≤ ‖(y 0 : ℂ) * t + y 1‖ := hlow t ht y
    have hy1 : (1 : ℝ) ≤ ‖y‖ := one_le_norm_of_ne_zero hy
    have hpos : 0 < c₀ * ‖y‖ := mul_pos hc₀ (by positivity)
    have h1 : ‖(y 0 : ℂ)‖ * ‖(y 0 : ℂ) * t + y 1‖ ^ (-(n + 1 : ℝ)) ≤
        ‖y‖ * (c₀ * ‖y‖) ^ (-(n + 1 : ℝ)) :=
      mul_le_mul (norm_coord_le y)
        (Real.rpow_le_rpow_of_nonpos hpos hyl (by linarith : -(n + 1 : ℝ) ≤ 0))
        (by positivity) (norm_nonneg _)
    have h2 : (n : ℝ) * ‖(y 0 : ℂ)‖ * ‖(y 0 : ℂ) * t + y 1‖ ^ (-(n + 1 : ℝ)) ≤
        (n : ℝ) * ‖y‖ * (c₀ * ‖y‖) ^ (-(n + 1 : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    calc ‖φ' y t‖ = (n : ℝ) * ‖(y 0 : ℂ)‖ * ‖(y 0 : ℂ) * t + y 1‖ ^ (-(n + 1 : ℝ)) := by
          simp only [φ', norm_mul, norm_neg, Complex.norm_natCast, norm_inv, norm_pow]
          rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
          push_cast; ring
      _ ≤ (n : ℝ) * ‖y‖ * (c₀ * ‖y‖) ^ (-(n + 1 : ℝ)) := h2
      _ = (n : ℝ) * c₀ ^ (-(n + 1 : ℝ)) * ‖y‖ ^ (-(n : ℝ)) := by
          rw [Real.mul_rpow hc₀.le (norm_nonneg _),
            show (-(n : ℝ)) = 1 + (-(n + 1 : ℝ)) by ring,
            Real.rpow_add (by positivity), Real.rpow_one]
          ring
      _ ≤ ((n : ℝ) * c₀ ^ (-(n + 1 : ℝ))) * ‖y‖ ^ (-3 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hy1 (by exact_mod_cast (by omega : -(n : ℤ) ≤ -3)))
            (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hc₀.le _))
  exact hasDerivAt_tsum_of_bound Metric.isOpen_ball hF hφ hC (Metric.mem_ball_self hδ₀)

/-- Complex $\tau$-differentiability for $G_n(\mathbb{Z}\tau + \mathbb{Z})$ ($n \ge 3$). -/
theorem hasDerivAt_G {n : ℕ} (hn : 3 ≤ n) (τ : ℍ) :
    HasDerivAt (fun w : ℂ ↦ (ofComplex w).periodPair.G n) (τ.dotG n) τ := by
  have hd := hasDerivAt_G_aux hn τ
  rwa [dotG_def, hd.deriv]

/-- Series formula for `UpperHalfPlane.dotG` ($n \ge 3$). -/
theorem dotG_eq_tsum {n : ℕ} (hn : 3 ≤ n) (τ : ℍ) :
    τ.dotG n = ∑' y : Fin 2 → ℤ,
      -(n : ℂ) * (y 0 : ℂ) * (((y 0 : ℂ) * τ + y 1) ^ (n + 1))⁻¹ :=
  (hasDerivAt_G hn τ).unique (hasDerivAt_G_aux hn τ)

/-- Vanishing of `UpperHalfPlane.dotG` for odd $n$. -/
theorem dotG_of_odd {n : ℕ} (hn : Odd n) (τ : ℍ) : τ.dotG n = 0 := by
  have h0 : (fun w : ℂ ↦ (ofComplex w).periodPair.G n) = 0 :=
    funext fun w ↦ (ofComplex w).periodPair.G_eq_zero_of_odd n hn
  rw [dotG_def, h0]
  simp

private lemma deriv_comp_ofComplex_eq {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) :
    HasDerivAt (f ∘ ofComplex)
      (2 * π * Complex.I * Derivative.normalizedDerivOfComplex f τ) τ := by
  have hd : DifferentiableAt ℂ (f ∘ ofComplex) τ := mdifferentiableAt_iff.mp (hf τ)
  have heq : 2 * π * Complex.I * Derivative.normalizedDerivOfComplex f τ =
      deriv (f ∘ ofComplex) τ := by
    have h2piI : (2 * (π : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [Derivative.normalizedDerivOfComplex, mul_inv_cancel_left₀ h2piI]
  rw [heq]
  exact hd.hasDerivAt

/-- Complex $\tau$-differentiability of $g_2(\mathbb{Z}\tau + \mathbb{Z})$. -/
theorem hasDerivAt_g2 (τ : ℍ) :
    HasDerivAt (fun w : ℂ ↦ (ofComplex w).periodPair.g₂) τ.dotG2 τ := by
  have hfun : (fun w : ℂ ↦ (ofComplex w).periodPair.g₂) =
      fun w ↦ (4 * π ^ 4 / 3) * (ModularForm.E₄ ∘ ofComplex) w := by
    ext w
    exact g₂_periodPair (ofComplex w)
  have hd := (deriv_comp_ofComplex_eq (f := (ModularForm.E₄ : ℍ → ℂ))
    ModularForm.E₄.holo' τ).const_mul (4 * (π : ℂ) ^ 4 / 3)
  rw [← hfun] at hd
  rwa [dotG2_def, hd.deriv]

/-- Relation between `UpperHalfPlane.dotG2` and `Derivative.normalizedDerivOfComplex E₄`. -/
theorem dotG2_eq (τ : ℍ) :
    τ.dotG2 = 2 * π * Complex.I *
      (4 * π ^ 4 / 3 * Derivative.normalizedDerivOfComplex (ModularForm.E₄ : ℍ → ℂ) τ) := by
  have hfun : (fun w : ℂ ↦ (ofComplex w).periodPair.g₂) =
      fun w ↦ (4 * π ^ 4 / 3) * (ModularForm.E₄ ∘ ofComplex) w := by
    ext w
    exact g₂_periodPair (ofComplex w)
  have hd := (deriv_comp_ofComplex_eq (f := (ModularForm.E₄ : ℍ → ℂ))
    ModularForm.E₄.holo' τ).const_mul (4 * (π : ℂ) ^ 4 / 3)
  rw [← hfun] at hd
  rw [(hasDerivAt_g2 τ).unique hd]
  ring

/-- Ramanujan's formula for `UpperHalfPlane.dotG2`:
$\dot{g}_2(\tau) = 2\pi i \cdot \frac{4\pi^4}{9}(E_2(\tau) E_4(\tau) - E_6(\tau))$. -/
theorem dotG2_eq_ramanujan (τ : ℍ) :
    τ.dotG2 = 2 * π * Complex.I *
      (4 * π ^ 4 / 9 * (EisensteinSeries.E2 τ * ModularForm.E₄ τ - ModularForm.E₆ τ)) := by
  rw [dotG2_eq, Derivative.normalizedDerivOfComplex_E₄]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- Complex $\tau$-differentiability of $g_3(\mathbb{Z}\tau + \mathbb{Z})$. -/
theorem hasDerivAt_g3 (τ : ℍ) :
    HasDerivAt (fun w : ℂ ↦ (ofComplex w).periodPair.g₃) τ.dotG3 τ := by
  have hfun : (fun w : ℂ ↦ (ofComplex w).periodPair.g₃) =
      fun w ↦ (8 * π ^ 6 / 27) * (ModularForm.E₆ ∘ ofComplex) w := by
    ext w
    exact g₃_periodPair (ofComplex w)
  have hd := (deriv_comp_ofComplex_eq (f := (ModularForm.E₆ : ℍ → ℂ))
    ModularForm.E₆.holo' τ).const_mul (8 * (π : ℂ) ^ 6 / 27)
  rw [← hfun] at hd
  rwa [dotG3_def, hd.deriv]

/-- Relation between `UpperHalfPlane.dotG3` and `Derivative.normalizedDerivOfComplex E₆`. -/
theorem dotG3_eq (τ : ℍ) :
    τ.dotG3 = 2 * π * Complex.I *
      (8 * π ^ 6 / 27 * Derivative.normalizedDerivOfComplex (ModularForm.E₆ : ℍ → ℂ) τ) := by
  have hfun : (fun w : ℂ ↦ (ofComplex w).periodPair.g₃) =
      fun w ↦ (8 * π ^ 6 / 27) * (ModularForm.E₆ ∘ ofComplex) w := by
    ext w
    exact g₃_periodPair (ofComplex w)
  have hd := (deriv_comp_ofComplex_eq (f := (ModularForm.E₆ : ℍ → ℂ))
    ModularForm.E₆.holo' τ).const_mul (8 * (π : ℂ) ^ 6 / 27)
  rw [← hfun] at hd
  rw [(hasDerivAt_g3 τ).unique hd]
  ring

/-- Ramanujan's formula for `UpperHalfPlane.dotG3`:
$\dot{g}_3(\tau) = 2\pi i \cdot \frac{4\pi^6}{27}(E_2(\tau) E_6(\tau) - E_4(\tau)^2)$. -/
theorem dotG3_eq_ramanujan (τ : ℍ) :
    τ.dotG3 = 2 * π * Complex.I *
      (4 * π ^ 6 / 27 * (EisensteinSeries.E2 τ * ModularForm.E₆ τ - ModularForm.E₄ τ ^ 2)) := by
  rw [dotG3_eq, Derivative.normalizedDerivOfComplex_E₆]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
  ring

/-- Complex $\tau$-differentiability of $\eta_1(\tau) = \eta_{\Lambda_\tau}(1)$. -/
theorem hasDerivAt_eta1 (τ : ℍ) :
    HasDerivAt (fun w : ℂ ↦ (ofComplex w).eta1) τ.dotEta1 τ := by
  have hd : DifferentiableAt ℂ (eta1 ∘ ofComplex) τ :=
    mdifferentiableAt_iff.mp (mdifferentiable_eta1 τ)
  rw [dotEta1_def]
  exact hd.hasDerivAt

/-- Relation between `UpperHalfPlane.dotEta1` and `Derivative.normalizedDerivOfComplex E2`. -/
theorem dotEta1_eq (τ : ℍ) :
    τ.dotEta1 = 2 * π * Complex.I *
      (-(2 * π * Complex.I) ^ 2 / 12 *
        Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ) := by
  have hfun : (fun w : ℂ ↦ (ofComplex w).eta1) =
      fun w ↦ (-(2 * π * Complex.I) ^ 2 / 12) * (EisensteinSeries.E2 ∘ ofComplex) w := by
    ext w
    rw [Function.comp_apply, eta1_eq_E2]
    ring
  have hd := (deriv_comp_ofComplex_eq E2_mdifferentiable τ).const_mul
    (-(2 * π * Complex.I) ^ 2 / 12)
  rw [← hfun] at hd
  rw [(hasDerivAt_eta1 τ).unique hd]
  ring

/-- Ramanujan's formula for `UpperHalfPlane.dotEta1`:
$\dot{\eta}_1(\tau) = 2\pi i \cdot \frac{-(2\pi i)^2}{144}(E_2(\tau)^2 - E_4(\tau))$. -/
theorem dotEta1_eq_ramanujan (τ : ℍ) :
    τ.dotEta1 = 2 * π * Complex.I *
      (-(2 * π * Complex.I) ^ 2 / 144 * (EisensteinSeries.E2 τ ^ 2 - ModularForm.E₄ τ)) := by
  rw [dotEta1_eq, Derivative.normalizedDerivOfComplex_E₂]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul]
  ring

/-! ### Joint $(z, \tau)$-Differentiability, $z$-Derivatives, and Shift Laws -/

private lemma exists_ball_prod_compl_lattice (τ₀ : ℍ) {z₀ : ℂ}
    (hz₀ : z₀ ∉ τ₀.periodPair.lattice) :
    ∃ r > 0, ∃ δ > 0, ∃ c₀ > 0, ∃ R₀ > 0, ∃ S : Finset (Fin 2 → ℤ),
      (0 : Fin 2 → ℤ) ∈ S ∧
      Metric.ball (τ₀ : ℂ) δ ⊆ {t : ℂ | 0 < t.im} ∧
      (∀ p ∈ Metric.ball z₀ r ×ˢ Metric.ball (τ₀ : ℂ) δ,
        p.1 ≠ 0 ∧ (∀ y : Fin 2 → ℤ, p.1 - ((y 0 : ℂ) * p.2 + y 1) ≠ 0) ∧
          (∀ y : Fin 2 → ℤ, c₀ * ‖y‖ ≤ ‖(y 0 : ℂ) * p.2 + y 1‖)) ∧
      (∀ y ∉ S, ∀ p ∈ Metric.ball z₀ r ×ˢ Metric.ball (τ₀ : ℂ) δ,
        ‖p.1‖ < R₀ ∧ 2 * R₀ ≤ c₀ * ‖y‖ ∧
          (c₀ / 2) * ‖y‖ ≤ ‖p.1 - ((y 0 : ℂ) * p.2 + y 1)‖) := by
  obtain ⟨δ₀, hδ₀, c₀, hc₀, hsub, hlow⟩ := exists_ball_tau_lower_bound τ₀
  set R₀ : ℝ := ‖z₀‖ + 1 with hR₀_def
  have hR₀ : 0 < R₀ := by positivity
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * R₀ / c₀)
  obtain ⟨S, h0S, hS_bd, hnotS⟩ : ∃ S : Finset (Fin 2 → ℤ), (0 : Fin 2 → ℤ) ∈ S ∧
      (∀ y ∈ S, |(y 0 : ℝ)| ≤ N) ∧ (∀ y ∉ S, (N : ℝ) < ‖y‖) := by
    let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let S₀ : Finset (Fin 2 → ℤ) := (I ×ˢ I).image (fun p ↦ ![p.1, p.2])
    refine ⟨S₀, ?_, ?_, ?_⟩
    · rw [Finset.mem_image]
      refine ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      dsimp only [I] at hp
      simp only [Matrix.cons_val_zero]
      exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1)
    · intro y hy
      by_contra! hle
      have hmax : max (y 0).natAbs (y 1).natAbs ≤ N := by
        rw [EisensteinSeries.norm_eq_max_natAbs] at hle
        exact_mod_cast hle
      have h0 : -(N : ℤ) ≤ y 0 ∧ y 0 ≤ (N : ℤ) :=
        abs_le.mp (by rw [Int.abs_eq_natAbs]; exact_mod_cast le_trans (le_max_left _ _) hmax)
      have h1 : -(N : ℤ) ≤ y 1 ∧ y 1 ≤ (N : ℤ) :=
        abs_le.mp (by rw [Int.abs_eq_natAbs]; exact_mod_cast le_trans (le_max_right _ _) hmax)
      apply hy
      rw [Finset.mem_image]
      refine ⟨(y 0, y 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h0, Finset.mem_Icc.mpr h1⟩, ?_⟩
      ext i; fin_cases i <;> simp
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  obtain ⟨y_min, _, hy_min⟩ := S.exists_min_image (fun y ↦ ‖z₀ - ((y 0 : ℂ) * τ₀ + y 1)‖) hS_ne
  set d₀ : ℝ := ‖z₀ - ((y_min 0 : ℂ) * τ₀ + y_min 1)‖
  have hd₀ : 0 < d₀ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hz₀ (h ▸
    intCast_mul_add_intCast_mem_lattice_periodPair τ₀ (y_min 0) (y_min 1)))
  have hd₀_le_z₀ : d₀ ≤ ‖z₀‖ := by simpa [d₀] using hy_min 0 h0S
  have hd₀_le : ∀ y ∈ S, d₀ ≤ ‖z₀ - ((y 0 : ℂ) * τ₀ + y 1)‖ := hy_min
  set r : ℝ := min 1 (d₀ / 3)
  set δ : ℝ := min δ₀ (d₀ / (3 * ((N : ℝ) + 1)))
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hnot_est : ∀ y ∉ S, ∀ p ∈ Metric.ball z₀ r ×ˢ Metric.ball (τ₀ : ℂ) δ,
      ‖p.1‖ < R₀ ∧ 2 * R₀ ≤ c₀ * ‖y‖ ∧
        (c₀ / 2) * ‖y‖ ≤ ‖p.1 - ((y 0 : ℂ) * p.2 + y 1)‖ := by
    intro y hy p hp
    rcases hp with ⟨hp1, hp2⟩
    have hp1' : ‖p.1 - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp1
    have hτ2 : p.2 ∈ Metric.ball (τ₀ : ℂ) δ₀ := Metric.ball_subset_ball (min_le_left _ _) hp2
    have hN_lt : (N : ℝ) < ‖y‖ := hnotS y hy
    have h2R : 2 * R₀ ≤ c₀ * ‖y‖ :=
      ((div_lt_iff₀ hc₀).mp (hN_gt.trans hN_lt)).le.trans_eq (mul_comm _ _)
    have h1_bd : ‖p.1‖ < R₀ := by
      have hp1_r : ‖p.1 - z₀‖ < 1 := lt_of_lt_of_le hp1' (min_le_left _ _)
      calc ‖p.1‖ = ‖z₀ + (p.1 - z₀)‖ := by ring_nf
        _ ≤ ‖z₀‖ + ‖p.1 - z₀‖ := norm_add_le _ _
        _ < ‖z₀‖ + 1 := by linarith only [hp1_r]
        _ = R₀ := hR₀_def.symm
    have hω : c₀ * ‖y‖ ≤ ‖(y 0 : ℂ) * p.2 + y 1‖ := hlow p.2 hτ2 y
    have htri := norm_sub_norm_le ((y 0 : ℂ) * p.2 + y 1) p.1
    rw [norm_sub_rev] at htri
    exact ⟨h1_bd, h2R, by linarith only [h1_bd, h2R, hω, htri]⟩
  refine ⟨r, hr, δ, hδ, c₀, hc₀, R₀, hR₀, S, h0S,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hsub, fun p hp ↦ ?_, hnot_est⟩
  have hp1' : ‖p.1 - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp.1
  have hp2' : ‖p.2 - τ₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hp.2
  have hτ2 : p.2 ∈ Metric.ball (τ₀ : ℂ) δ₀ := Metric.ball_subset_ball (min_le_left _ _) hp.2
  have hp1_ne : p.1 ≠ 0 := by
    have h1 : d₀ / 3 ≤ ‖z₀‖ / 3 := by linarith only [hd₀_le_z₀]
    have h2 : ‖p.1 - z₀‖ < d₀ / 3 := lt_of_lt_of_le hp1' (min_le_right _ _)
    have h3 : ‖z₀‖ - ‖p.1 - z₀‖ ≤ ‖p.1‖ := by
      rw [norm_sub_rev p.1 z₀]
      simpa using norm_sub_norm_le z₀ (z₀ - p.1)
    exact norm_pos_iff.mp (by linarith only [h1, h2, h3, hd₀])
  refine ⟨hp1_ne, fun y ↦ ?_, fun y ↦ hlow p.2 hτ2 y⟩
  by_cases hyS : y ∈ S
  · have hy0 : |(y 0 : ℝ)| ≤ N := hS_bd y hyS
    have hdiff : ‖(p.1 - ((y 0 : ℂ) * p.2 + y 1)) - (z₀ - ((y 0 : ℂ) * τ₀ + y 1))‖ <
        2 * d₀ / 3 := by
      have heq : (p.1 - ((y 0 : ℂ) * p.2 + y 1)) - (z₀ - ((y 0 : ℂ) * τ₀ + y 1)) =
          (p.1 - z₀) - (y 0 : ℂ) * (p.2 - τ₀) := by ring
      have h_est : ‖(p.1 - z₀) - (y 0 : ℂ) * (p.2 - τ₀)‖ ≤
          ‖p.1 - z₀‖ + |(y 0 : ℝ)| * ‖p.2 - τ₀‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_intCast]
      have hr_le : ‖p.1 - z₀‖ < d₀ / 3 := lt_of_lt_of_le hp1' (min_le_right _ _)
      have hδ_le : ‖p.2 - τ₀‖ < d₀ / (3 * ((N : ℝ) + 1)) := lt_of_lt_of_le hp2' (min_le_right _ _)
      have hmul : |(y 0 : ℝ)| * ‖p.2 - τ₀‖ ≤ (N : ℝ) * (d₀ / (3 * ((N : ℝ) + 1))) :=
        mul_le_mul hy0 hδ_le.le (norm_nonneg _) (Nat.cast_nonneg N)
      have hfrac : (N : ℝ) * (d₀ / (3 * ((N : ℝ) + 1))) < d₀ / 3 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
        nlinarith [hd₀]
      rw [heq]
      linarith only [h_est, hr_le, hmul, hfrac]
    have hlow_d : d₀ ≤ ‖z₀ - ((y 0 : ℂ) * τ₀ + y 1)‖ := hd₀_le y hyS
    have htri : ‖z₀ - ((y 0 : ℂ) * τ₀ + y 1)‖ -
        ‖(p.1 - ((y 0 : ℂ) * p.2 + y 1)) - (z₀ - ((y 0 : ℂ) * τ₀ + y 1))‖ ≤
        ‖p.1 - ((y 0 : ℂ) * p.2 + y 1)‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (z₀ - ((y 0 : ℂ) * τ₀ + y 1))
        ((z₀ - ((y 0 : ℂ) * τ₀ + y 1)) - (p.1 - ((y 0 : ℂ) * p.2 + y 1)))
    exact norm_pos_iff.mp (by linarith only [hdiff, hlow_d, htri, hd₀])
  · obtain ⟨h1_bd, h2R, hsub⟩ := hnot_est y hyS p hp
    have hyn : y ≠ 0 := fun h ↦ hyS (h ▸ h0S)
    exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (half_pos hc₀) (norm_pos_iff.mpr hyn)) hsub)

private def linProd (a b : ℂ) : ℂ × ℂ →L[ℂ] ℂ :=
  a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ

private lemma linProd_apply (a b : ℂ) (q : ℂ × ℂ) :
    linProd a b q = a * q.1 + b * q.2 := by
  simp [linProd]

private lemma norm_linProd_le (a b : ℂ) : ‖linProd a b‖ ≤ ‖a‖ + ‖b‖ :=
  (norm_add_le _ _).trans (add_le_add
    ((norm_smul _ _).le.trans (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ)))
    ((norm_smul _ _).le.trans (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ))))

private lemma hasFDerivAt_fst_linProd (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ ↦ q.1) (linProd 1 0) p :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun q ↦ by simp [linProd_apply])

private lemma hasFDerivAt_snd_linProd (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ ↦ q.2) (linProd 0 1) p :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun q ↦ by simp [linProd_apply])

private lemma hasFDerivAt_linear_linProd (y : Fin 2 → ℤ) (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ ↦ (y 0 : ℂ) * q.2 + y 1) (linProd 0 (y 0 : ℂ)) p :=
  (((hasFDerivAt_snd_linProd p).const_mul (y 0 : ℂ)).add_const (y 1 : ℂ)).congr_fderiv
    (ContinuousLinearMap.ext fun q ↦ by simp [linProd_apply])

private lemma hasFDerivAt_sub_linear_linProd (y : Fin 2 → ℤ) (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ ↦ q.1 - ((y 0 : ℂ) * q.2 + y 1))
      (linProd 1 (-(y 0 : ℂ))) p :=
  ((hasFDerivAt_fst_linProd p).sub (hasFDerivAt_linear_linProd y p)).congr_fderiv
    (ContinuousLinearMap.ext fun q ↦ by simp [linProd_apply]; ring)

private lemma hasFDerivAt_inv_pow {u : ℂ × ℂ → ℂ} {a b : ℂ} {p : ℂ × ℂ} (k : ℕ) (hk : 1 ≤ k)
    (hu : HasFDerivAt u (linProd a b) p) (hu0 : u p ≠ 0) :
    HasFDerivAt (fun q ↦ 1 / u q ^ k)
      (linProd (-(k : ℂ) / u p ^ (k + 1) * a) (-(k : ℂ) / u p ^ (k + 1) * b)) p := by
  have h := (hasFDerivAt_inv (pow_ne_zero k hu0)).comp p (hu.pow k)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [one_div])).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun q ↦ ?_
  simp only [nsmul_eq_mul, ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    mul_neg, linProd_apply]
  have hpow : u p ^ (k - 1) * u p ^ (k + 1) = (u p ^ k) ^ 2 := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  field_simp [hu0]; rw [← hpow]; ring

private lemma hasFDerivAt_tsum_of_bound {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {φ : (Fin 2 → ℤ) → ℂ × ℂ → ℂ} {F : ℂ × ℂ → ℂ}
    {a b : (Fin 2 → ℤ) → ℂ × ℂ → ℂ}
    (hF : ∀ p ∈ U, HasSum (fun y ↦ φ y p) (F p))
    (hφ : ∀ y, ∀ p ∈ U, HasFDerivAt (φ y) (linProd (a y p) (b y p)) p)
    {C : ℝ} (hCa : ∀ᶠ y in cofinite, ∀ p ∈ U, ‖a y p‖ ≤ C * ‖y‖ ^ (-3 : ℝ))
    (hCb : ∀ᶠ y in cofinite, ∀ p ∈ U, ‖b y p‖ ≤ C * ‖y‖ ^ (-3 : ℝ))
    {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ U) :
    HasFDerivAt F (linProd (∑' y, a y p₀) (∑' y, b y p₀)) p₀ ∧
      Summable (fun y ↦ a y p₀) ∧ Summable (fun y ↦ b y p₀) := by
  let L : (Fin 2 → ℤ) → ℂ × ℂ → (ℂ × ℂ →L[ℂ] ℂ) := fun y p ↦ linProd (a y p) (b y p)
  have hsum_maj : Summable fun y : Fin 2 → ℤ ↦ (2 * C) * ‖y‖ ^ (-3 : ℝ) :=
    (EisensteinSeries.summable_one_div_norm_rpow (by norm_num)).mul_left (2 * C)
  have hC : ∀ᶠ y in cofinite, ∀ p ∈ U, ‖L y p‖ ≤ (2 * C) * ‖y‖ ^ (-3 : ℝ) := by
    filter_upwards [hCa, hCb] with y ha hb p hp
    exact (norm_linProd_le _ _).trans (by linarith [ha p hp, hb p hp])
  have hunif : TendstoUniformlyOn (fun t : Finset (Fin 2 → ℤ) ↦ fun p ↦ ∑ y ∈ t, L y p)
      (fun p ↦ ∑' y : Fin 2 → ℤ, L y p) atTop U :=
    tendstoUniformlyOn_tsum_of_cofinite_eventually hsum_maj hC
  have hd := hasFDerivAt_of_tendstoUniformlyOn hU hunif
    (fun t p hp ↦ HasFDerivAt.fun_sum fun y _ ↦ hφ y p hp) (fun p hp ↦ hF p hp) hp₀
  have hsumC : Summable fun y : Fin 2 → ℤ ↦ C * ‖y‖ ^ (-3 : ℝ) :=
    (EisensteinSeries.summable_one_div_norm_rpow (by norm_num)).mul_left C
  have ha_sum : Summable (fun y ↦ a y p₀) :=
    hsumC.of_norm_bounded_eventually (hCa.mono fun y hy ↦ hy p₀ hp₀)
  have hb_sum : Summable (fun y ↦ b y p₀) :=
    hsumC.of_norm_bounded_eventually (hCb.mono fun y hy ↦ hy p₀ hp₀)
  let Φ₁ : ℂ →L[ℂ] (ℂ × ℂ →L[ℂ] ℂ) :=
    ContinuousLinearMap.smulRightL ℂ ℂ ℂ (ℂ × ℂ) ℂ (ContinuousLinearMap.fst ℂ ℂ ℂ)
  let Φ₂ : ℂ →L[ℂ] (ℂ × ℂ →L[ℂ] ℂ) :=
    ContinuousLinearMap.smulRightL ℂ ℂ ℂ (ℂ × ℂ) ℂ (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hL_sum : HasSum (fun y ↦ L y p₀) (linProd (∑' y, a y p₀) (∑' y, b y p₀)) := by
    convert (Φ₁.hasSum ha_sum.hasSum).add (Φ₂.hasSum hb_sum.hasSum) using 1
    · funext y; refine ContinuousLinearMap.ext fun q ↦ ?_
      simp [L, Φ₁, Φ₂, linProd_apply]; ring
    · refine ContinuousLinearMap.ext fun q ↦ ?_
      simp [Φ₁, Φ₂, linProd_apply]; ring
  rw [hL_sum.tsum_eq] at hd
  exact ⟨hd, ha_sum, hb_sum⟩

private lemma hasDerivAt_fst_of_hasFDerivAt {F : ℂ × ℂ → ℂ} {A B z τ : ℂ}
    (h : HasFDerivAt F (linProd A B) (z, τ)) :
    HasDerivAt (fun w : ℂ ↦ F (w, τ)) A z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have htend : Tendsto (fun h' : ℂ ↦ (z + h', τ)) (𝓝 0) (𝓝 (z, τ)) := by
    simpa using (((continuous_const_add z).prodMk continuous_const).continuousAt
      (x := (0 : ℂ))).tendsto
  exact ((h.isLittleO.comp_tendsto htend).congr_left fun h' ↦ by
    simp [linProd_apply, mul_comm]).trans_isBigO
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h' ↦ by simp))

private lemma hasDerivAt_snd_of_hasFDerivAt {F : ℂ × ℂ → ℂ} {A B z τ : ℂ}
    (h : HasFDerivAt F (linProd A B) (z, τ)) :
    HasDerivAt (fun t : ℂ ↦ F (z, t)) B τ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have htend : Tendsto (fun h' : ℂ ↦ (z, τ + h')) (𝓝 0) (𝓝 (z, τ)) := by
    simpa using ((continuous_const.prodMk (continuous_const_add τ)).continuousAt
      (x := (0 : ℂ))).tendsto
  exact ((h.isLittleO.comp_tendsto htend).congr_left fun h' ↦ by
    simp [linProd_apply, mul_comm]).trans_isBigO
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h' ↦ by simp))

private lemma hasDerivAt_diag_of_hasFDerivAt {F : ℂ × ℂ → ℂ} {A B z τ : ℂ}
    (h : HasFDerivAt F (linProd A B) (z + τ, τ)) :
    HasDerivAt (fun t : ℂ ↦ F (z + t, t)) (A + B) τ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have htend : Tendsto (fun h' : ℂ ↦ (z + (τ + h'), τ + h')) (𝓝 0) (𝓝 (z + τ, τ)) := by
    simpa [add_assoc] using (((continuous_const_add z).comp (continuous_const_add τ)).prodMk
      (continuous_const_add τ)).continuousAt (x := (0 : ℂ)) |>.tendsto
  exact ((h.isLittleO.comp_tendsto htend).congr_left fun h' ↦ by
    simp [Function.comp_apply, linProd_apply]; ring).trans_isBigO
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h' ↦ by
      simp [Function.comp_apply]))

private lemma norm_wpTau_le {z ω : ℂ} {y : Fin 2 → ℤ} {c₀ R₀ : ℝ} (hc₀ : 0 < c₀) (hy : y ≠ 0)
    (hω : c₀ * ‖y‖ ≤ ‖ω‖) (hsub : (c₀ / 2) * ‖y‖ ≤ ‖z - ω‖) (hz : ‖z‖ < R₀)
    (h2R : 2 * R₀ ≤ c₀ * ‖y‖) :
    ‖2 * (y 0 : ℂ) * (1 / (z - ω) ^ 3 + 1 / ω ^ 3)‖ ≤ (112 * R₀ / c₀ ^ 4) * ‖y‖ ^ (-3 : ℝ) := by
  have hω_pos : 0 < ‖ω‖ := lt_of_lt_of_le (mul_pos hc₀ (norm_pos_iff.mpr hy)) hω
  have hω0 : ω ≠ 0 := norm_pos_iff.mp hω_pos
  have hsub0 : z - ω ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (half_pos hc₀) (norm_pos_iff.mpr hy)) hsub)
  have halg : 1 / (z - ω) ^ 3 + 1 / ω ^ 3 =
      z * (3 * ω ^ 2 - 3 * ω * z + z ^ 2) / (ω ^ 3 * (z - ω) ^ 3) := by
    field_simp [hω0, hsub0]; ring
  have hz_le_ω : ‖z‖ ≤ ‖ω‖ := by linarith
  have hnum : ‖3 * ω ^ 2 - 3 * ω * z + z ^ 2‖ ≤ 7 * ‖ω‖ ^ 2 := by
    have hs1 := norm_add_le (3 * ω ^ 2 - 3 * ω * z) (z ^ 2)
    have hs2 := norm_sub_le (3 * ω ^ 2) (3 * ω * z)
    have hbd1 : ‖3 * ω ^ 2‖ ≤ 3 * ‖ω‖ ^ 2 := by simp [norm_pow]
    have hbd2 : ‖3 * ω * z‖ ≤ 3 * ‖ω‖ ^ 2 := by
      simp only [norm_mul, Complex.norm_ofNat]
      calc 3 * ‖ω‖ * ‖z‖ ≤ 3 * ‖ω‖ * ‖ω‖ := by gcongr
        _ = 3 * ‖ω‖ ^ 2 := by ring
    have hbd3 : ‖z ^ 2‖ ≤ ‖ω‖ ^ 2 := by rw [norm_pow]; gcongr
    linarith
  have hR0 : 0 ≤ R₀ := (norm_nonneg z).trans hz.le
  have hsub_pos : 0 < (c₀ / 2) * ‖y‖ := mul_pos (half_pos hc₀) (norm_pos_iff.mpr hy)
  rw [halg]
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_ofNat]
  have hstep1 : 2 * ‖(y 0 : ℂ)‖ *
        (‖z‖ * ‖3 * ω ^ 2 - 3 * ω * z + z ^ 2‖ / (‖ω‖ ^ 3 * ‖z - ω‖ ^ 3)) ≤
      2 * ‖y‖ * (R₀ * (7 * ‖ω‖ ^ 2) / (‖ω‖ ^ 3 * ((c₀ / 2) * ‖y‖) ^ 3)) := by
    gcongr
    exact norm_coord_le y
  have hstep2 : 2 * ‖y‖ * (R₀ * (7 * ‖ω‖ ^ 2) / (‖ω‖ ^ 3 * ((c₀ / 2) * ‖y‖) ^ 3)) =
      112 * R₀ / (c₀ ^ 3 * ‖y‖ ^ 2 * ‖ω‖) := by
    field_simp [hω_pos.ne', hc₀.ne', (norm_pos_iff.mpr hy).ne']; ring
  have hstep3 : 112 * R₀ / (c₀ ^ 3 * ‖y‖ ^ 2 * ‖ω‖) ≤
      112 * R₀ / (c₀ ^ 3 * ‖y‖ ^ 2 * (c₀ * ‖y‖)) := by
    have h112 : 0 ≤ 112 * R₀ := by positivity
    gcongr
  have hstep4 : 112 * R₀ / (c₀ ^ 3 * ‖y‖ ^ 2 * (c₀ * ‖y‖)) =
      (112 * R₀ / c₀ ^ 4) * ‖y‖ ^ (-3 : ℝ) := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
      Real.rpow_natCast]
    field_simp [hc₀.ne', (norm_pos_iff.mpr hy).ne']
  exact ((hstep1.trans_eq hstep2).trans hstep3).trans_eq hstep4

private lemma norm_zetaTau_le {z ω : ℂ} {y : Fin 2 → ℤ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hy : y ≠ 0)
    (hω : c₀ * ‖y‖ ≤ ‖ω‖) (hz : 2 * ‖z‖ ≤ ‖ω‖) :
    ‖(y 0 : ℂ) * (1 / (z - ω) ^ 2 - 1 / ω ^ 2 - 2 * z / ω ^ 3)‖ ≤
      (16 * c₀ ^ (-4 : ℝ) * ‖z‖ ^ 2) * ‖y‖ ^ (-3 : ℝ) := by
  have hω_pos : 0 < ‖ω‖ := lt_of_lt_of_le (mul_pos hc₀ (norm_pos_iff.mpr hy)) hω
  have hω0 : ω ≠ 0 := norm_pos_iff.mp hω_pos
  have hsub_ge : ‖ω‖ / 2 ≤ ‖z - ω‖ := by rw [norm_sub_rev]; linarith [norm_sub_norm_le ω z]
  have hsub0 : z - ω ≠ 0 := norm_pos_iff.mp (by linarith)
  have halg : 1 / (z - ω) ^ 2 - 1 / ω ^ 2 - 2 * z / ω ^ 3 =
      z ^ 2 * (3 * ω - 2 * z) / (ω ^ 3 * (z - ω) ^ 2) := by
    field_simp [hω0, hsub0]; ring
  have hnum : ‖3 * ω - 2 * z‖ ≤ 4 * ‖ω‖ := by
    calc ‖3 * ω - 2 * z‖ ≤ ‖3 * ω‖ + ‖2 * z‖ := norm_sub_le _ _
      _ = 3 * ‖ω‖ + 2 * ‖z‖ := by simp
      _ ≤ 3 * ‖ω‖ + ‖ω‖ := by linarith
      _ = 4 * ‖ω‖ := by ring
  rw [halg]
  simp only [norm_mul, norm_div, norm_pow]
  calc ‖(y 0 : ℂ)‖ * (‖z‖ ^ 2 * ‖3 * ω - 2 * z‖ / (‖ω‖ ^ 3 * ‖z - ω‖ ^ 2))
      ≤ ‖y‖ * (‖z‖ ^ 2 * (4 * ‖ω‖) / (‖ω‖ ^ 3 * (‖ω‖ / 2) ^ 2)) := by
        gcongr; exact norm_coord_le y
    _ = 16 * ‖z‖ ^ 2 * ‖y‖ * ‖ω‖ ^ (-4 : ℝ) := by
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hω_pos.le,
          Real.rpow_natCast]
        field_simp [hω_pos.ne']; ring
    _ ≤ 16 * ‖z‖ ^ 2 * ‖y‖ * (c₀ * ‖y‖) ^ (-4 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ (norm_pos_iff.mpr hy)) hω (by norm_num))
          (by positivity)
    _ = (16 * c₀ ^ (-4 : ℝ) * ‖z‖ ^ 2) * ‖y‖ ^ (-3 : ℝ) := by
        rw [Real.mul_rpow hc₀.le (norm_nonneg _), show (-3 : ℝ) = 1 + (-4 : ℝ) by norm_num,
          Real.rpow_add (norm_pos_iff.mpr hy), Real.rpow_one]
        ring

private lemma hasFDerivAt_weierstrassP_aux (τ₀ : ℍ) {z₀ : ℂ}
    (hz₀ : z₀ ∉ τ₀.periodPair.lattice) :
    HasFDerivAt (fun p : ℂ × ℂ ↦ ℘[(ofComplex p.2).periodPair] p.1)
      (linProd (℘'[τ₀.periodPair] z₀) (τ₀.dotWeierstrassP z₀)) (z₀, τ₀) ∧
    HasSum (fun y : Fin 2 → ℤ ↦ if y = 0 then (0 : ℂ) else 2 * (y 0 : ℂ) *
        (1 / (z₀ - ((y 0 : ℂ) * τ₀ + y 1)) ^ 3 + 1 / ((y 0 : ℂ) * τ₀ + y 1) ^ 3))
      (τ₀.dotWeierstrassP z₀) := by
  obtain ⟨r, hr, δ, hδ, c₀, hc₀, R₀, hR₀, S, h0S, hsub, hU, hnotS⟩ :=
    exists_ball_prod_compl_lattice τ₀ hz₀
  let U := Metric.ball z₀ r ×ˢ Metric.ball (τ₀ : ℂ) δ
  let φ : (Fin 2 → ℤ) → ℂ × ℂ → ℂ := fun y p ↦
    1 / (p.1 - ((y 0 : ℂ) * p.2 + y 1)) ^ 2 - 1 / ((y 0 : ℂ) * p.2 + y 1) ^ 2
  let a : (Fin 2 → ℤ) → ℂ × ℂ → ℂ := fun y p ↦ -2 / (p.1 - ((y 0 : ℂ) * p.2 + y 1)) ^ 3
  let b : (Fin 2 → ℤ) → ℂ × ℂ → ℂ := fun y p ↦ if y = 0 then 0 else 2 * (y 0 : ℂ) *
    (1 / (p.1 - ((y 0 : ℂ) * p.2 + y 1)) ^ 3 + 1 / ((y 0 : ℂ) * p.2 + y 1) ^ 3)
  have hF : ∀ p ∈ U, HasSum (fun y ↦ φ y p) (℘[(ofComplex p.2).periodPair] p.1) := by
    intro p hp; have htim : 0 < p.2.im := hsub hp.2
    rw [ofComplex_apply_of_im_pos htim]
    exact hasSum_weierstrassP_periodPair ⟨p.2, htim⟩ p.1
  have hφ : ∀ y, ∀ p ∈ U, HasFDerivAt (φ y) (linProd (a y p) (b y p)) p := by
    intro y p hp
    obtain ⟨hp1_ne, hp_sub, hp_lat⟩ := hU p hp
    by_cases hy : y = 0
    · subst hy
      have h0 : φ 0 = fun q : ℂ × ℂ ↦ 1 / q.1 ^ 2 := by ext q; simp [φ]
      rw [h0]
      refine (hasFDerivAt_inv_pow 2 (by norm_num)
        (hasFDerivAt_fst_linProd p) hp1_ne).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun q ↦ ?_
      simp [a, b, linProd_apply]
    · have hω0 : (y 0 : ℂ) * p.2 + y 1 ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hc₀ (norm_pos_iff.mpr hy)) (hp_lat y))
      convert (hasFDerivAt_inv_pow 2 (by norm_num) (hasFDerivAt_sub_linear_linProd y p)
          (hp_sub y)).sub
        (hasFDerivAt_inv_pow 2 (by norm_num) (hasFDerivAt_linear_linProd y p) hω0) using 1
      refine ContinuousLinearMap.ext fun q ↦ ?_
      dsimp only [a, b]; rw [ite_eq_right hy]; simp [linProd_apply]; ring
  set C : ℝ := max (16 / c₀ ^ 3) (112 * R₀ / c₀ ^ 4)
  have hCa : ∀ᶠ y in cofinite, ∀ p ∈ U, ‖a y p‖ ≤ C * ‖y‖ ^ (-3 : ℝ) := by
    rw [eventually_cofinite]
    refine S.finite_toSet.subset fun y hy ↦ by_contra fun hyS ↦ hy fun p hp ↦ ?_
    obtain ⟨-, -, hsub_bd⟩ := hnotS y hyS p hp
    have hyn : y ≠ 0 := fun h ↦ hyS (h ▸ h0S)
    have hpos : 0 < (c₀ / 2) * ‖y‖ := mul_pos (half_pos hc₀) (norm_pos_iff.mpr hyn)
    calc ‖a y p‖ = 2 / ‖p.1 - ((y 0 : ℂ) * p.2 + y 1)‖ ^ 3 := by
          simp [a, norm_neg, norm_pow]
      _ ≤ 2 / ((c₀ / 2) * ‖y‖) ^ 3 := by gcongr
      _ = (16 / c₀ ^ 3) * ‖y‖ ^ (-3 : ℝ) := by
          rw [mul_pow, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
            Real.rpow_natCast]; ring
      _ ≤ C * ‖y‖ ^ (-3 : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (norm_nonneg _) _)
  have hCb : ∀ᶠ y in cofinite, ∀ p ∈ U, ‖b y p‖ ≤ C * ‖y‖ ^ (-3 : ℝ) := by
    rw [eventually_cofinite]
    refine S.finite_toSet.subset fun y hy ↦ by_contra fun hyS ↦ hy fun p hp ↦ ?_
    obtain ⟨hz_bd, h2R, hsub_bd⟩ := hnotS y hyS p hp
    have hyn : y ≠ 0 := fun h ↦ hyS (h ▸ h0S)
    simp only [b, hyn, ↓reduceIte]
    exact (norm_wpTau_le hc₀ hyn ((hU p hp).2.2 y) hsub_bd hz_bd h2R).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨hd, -, hb_sum⟩ := hasFDerivAt_tsum_of_bound (Metric.isOpen_ball.prod Metric.isOpen_ball)
    hF hφ hCa hCb (p₀ := (z₀, (τ₀ : ℂ))) ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hδ⟩
  have h℘z : HasDerivAt (fun w ↦ ℘[(ofComplex (τ₀ : ℂ)).periodPair] w)
      (℘'[τ₀.periodPair] z₀) z₀ := by
    have hpz : HasDerivAt ℘[τ₀.periodPair] (℘'[τ₀.periodPair] z₀) z₀ := by
      rw [← τ₀.periodPair.deriv_weierstrassP]
      exact (τ₀.periodPair.differentiableOn_weierstrassP.differentiableAt
        (τ₀.periodPair.isClosed_lattice.isOpen_compl.mem_nhds hz₀)).hasDerivAt
    simpa [ofComplex_apply] using hpz
  have heq1 : ∑' y, a y (z₀, (τ₀ : ℂ)) = ℘'[τ₀.periodPair] z₀ :=
    (hasDerivAt_fst_of_hasFDerivAt hd).unique h℘z
  have heq2 : ∑' y, b y (z₀, (τ₀ : ℂ)) = τ₀.dotWeierstrassP z₀ := by
    rw [dotWeierstrassP_def, (hasDerivAt_snd_of_hasFDerivAt hd).deriv]
  rw [heq1, heq2] at hd
  exact ⟨hd, heq2 ▸ hb_sum.hasSum⟩

private lemma hasFDerivAt_derivWeierstrassP_aux (τ₀ : ℍ) {z₀ : ℂ}
    (hz₀ : z₀ ∉ τ₀.periodPair.lattice) :
    HasFDerivAt (fun p : ℂ × ℂ ↦ ℘'[(ofComplex p.2).periodPair] p.1)
      (linProd (deriv ℘'[τ₀.periodPair] z₀) (τ₀.dotDerivWeierstrassP z₀)) (z₀, τ₀) ∧
    HasSum (fun y : Fin 2 → ℤ ↦ -6 * (y 0 : ℂ) / (z₀ - ((y 0 : ℂ) * τ₀ + y 1)) ^ 4)
      (τ₀.dotDerivWeierstrassP z₀) := by
  obtain ⟨r, hr, δ, hδ, c₀, hc₀, R₀, hR₀, S, h0S, hsub, hU, hnotS⟩ :=
    exists_ball_prod_compl_lattice τ₀ hz₀
  let U := Metric.ball z₀ r ×ˢ Metric.ball (τ₀ : ℂ) δ
  let φ : (Fin 2 → ℤ) → ℂ × ℂ → ℂ := fun y p ↦ -2 / (p.1 - ((y 0 : ℂ) * p.2 + y 1)) ^ 3
  let a : (Fin 2 → ℤ) → ℂ × ℂ → ℂ := fun y p ↦ 6 / (p.1 - ((y 0 : ℂ) * p.2 + y 1)) ^ 4
  let b : (Fin 2 → ℤ) → ℂ × ℂ → ℂ := fun y p ↦ -6 * (y 0 : ℂ) / (p.1 - ((y 0 : ℂ) * p.2 + y 1)) ^ 4
  have hF : ∀ p ∈ U, HasSum (fun y ↦ φ y p) (℘'[(ofComplex p.2).periodPair] p.1) := by
    intro p hp; have htim : 0 < p.2.im := hsub hp.2
    rw [ofComplex_apply_of_im_pos htim]
    let e : (Fin 2 → ℤ) ≃ (⟨p.2, htim⟩ : ℍ).periodPair.lattice :=
      (finTwoArrowEquiv ℤ).trans (⟨p.2, htim⟩ : ℍ).periodPair.latticeEquivProd.symm.toEquiv
    have h := (⟨p.2, htim⟩ : ℍ).periodPair.hasSum_derivWeierstrassP p.1
    rw [← e.hasSum_iff] at h
    exact h.congr_fun fun y ↦ by simp [e, PeriodPair.latticeEquiv_symm_apply, φ]
  have hφ : ∀ y, ∀ p ∈ U, HasFDerivAt (φ y) (linProd (a y p) (b y p)) p := by
    intro y p hp
    have hd := (hasFDerivAt_inv_pow 3 (by norm_num)
      (hasFDerivAt_sub_linear_linProd y p) ((hU p hp).2.1 y)).const_mul (-2 : ℂ)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
      simp [φ]; ring)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q ↦ ?_
    simp [linProd_apply, a, b]; ring
  set C : ℝ := 96 / c₀ ^ 4
  have hCa : ∀ᶠ y in cofinite, ∀ p ∈ U, ‖a y p‖ ≤ C * ‖y‖ ^ (-3 : ℝ) := by
    rw [eventually_cofinite]
    refine S.finite_toSet.subset fun y hy ↦ by_contra fun hyS ↦ hy fun p hp ↦ ?_
    obtain ⟨-, -, hsub_bd⟩ := hnotS y hyS p hp
    have hyn : y ≠ 0 := fun h ↦ hyS (h ▸ h0S)
    have hpos : 0 < (c₀ / 2) * ‖y‖ := mul_pos (half_pos hc₀) (norm_pos_iff.mpr hyn)
    calc ‖a y p‖ = 6 / ‖p.1 - ((y 0 : ℂ) * p.2 + y 1)‖ ^ 4 := by simp [a, norm_pow]
      _ ≤ 6 / ((c₀ / 2) * ‖y‖) ^ 4 := by gcongr
      _ = C * ‖y‖ ^ (-4 : ℝ) := by
          rw [mul_pow, show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
            Real.rpow_natCast]; ring
      _ ≤ C * ‖y‖ ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (one_le_norm_of_ne_zero hyn) (by norm_num))
          (by positivity)
  have hCb : ∀ᶠ y in cofinite, ∀ p ∈ U, ‖b y p‖ ≤ C * ‖y‖ ^ (-3 : ℝ) := by
    rw [eventually_cofinite]
    refine S.finite_toSet.subset fun y hy ↦ by_contra fun hyS ↦ hy fun p hp ↦ ?_
    obtain ⟨-, -, hsub_bd⟩ := hnotS y hyS p hp
    have hyn : y ≠ 0 := fun h ↦ hyS (h ▸ h0S)
    have hpos : 0 < (c₀ / 2) * ‖y‖ := mul_pos (half_pos hc₀) (norm_pos_iff.mpr hyn)
    calc ‖b y p‖ = 6 * ‖(y 0 : ℂ)‖ / ‖p.1 - ((y 0 : ℂ) * p.2 + y 1)‖ ^ 4 := by
          simp [b, norm_neg, norm_pow]
      _ ≤ 6 * ‖y‖ / ((c₀ / 2) * ‖y‖) ^ 4 := by gcongr; exact norm_coord_le y
      _ = C * ‖y‖ ^ (-3 : ℝ) := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
            Real.rpow_natCast]
          dsimp [C]; field_simp [hc₀.ne', (norm_pos_iff.mpr hyn).ne']; ring
  obtain ⟨hd, -, hb_sum⟩ := hasFDerivAt_tsum_of_bound (Metric.isOpen_ball.prod Metric.isOpen_ball)
    hF hφ hCa hCb (p₀ := (z₀, (τ₀ : ℂ))) ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hδ⟩
  have heq1 : ∑' y, a y (z₀, (τ₀ : ℂ)) = deriv ℘'[τ₀.periodPair] z₀ := by
    have hev : (fun w ↦ ℘'[(ofComplex (τ₀ : ℂ)).periodPair] w) = ℘'[τ₀.periodPair] := by
      simp [ofComplex_apply]
    rw [← hev, ← (hasDerivAt_fst_of_hasFDerivAt hd).deriv]
  have heq2 : ∑' y, b y (z₀, (τ₀ : ℂ)) = τ₀.dotDerivWeierstrassP z₀ := by
    rw [dotDerivWeierstrassP_def, (hasDerivAt_snd_of_hasFDerivAt hd).deriv]
  rw [heq1, heq2] at hd
  exact ⟨hd, heq2 ▸ hb_sum.hasSum⟩

private lemma hasFDerivAt_weierstrassZeta_aux (τ₀ : ℍ) {z₀ : ℂ}
    (hz₀ : z₀ ∉ τ₀.periodPair.lattice) :
    ∃ dζ : ℂ, HasFDerivAt (fun p : ℂ × ℂ ↦ (ofComplex p.2).periodPair.weierstrassZeta p.1)
      (linProd (-℘[τ₀.periodPair] z₀) dζ) (z₀, τ₀) ∧
    HasSum (fun y : Fin 2 → ℤ ↦ if y = 0 then (0 : ℂ) else (y 0 : ℂ) *
        (1 / (z₀ - ((y 0 : ℂ) * τ₀ + y 1)) ^ 2 - 1 / ((y 0 : ℂ) * τ₀ + y 1) ^ 2 -
          2 * z₀ / ((y 0 : ℂ) * τ₀ + y 1) ^ 3)) dζ := by
  obtain ⟨r, hr, δ, hδ, c₀, hc₀, R₀, hR₀, S, h0S, hsub, hU, hnotS⟩ :=
    exists_ball_prod_compl_lattice τ₀ hz₀
  let U := Metric.ball z₀ r ×ˢ Metric.ball (τ₀ : ℂ) δ
  let φ : (Fin 2 → ℤ) → ℂ × ℂ → ℂ := fun y p ↦
    1 / (p.1 - ((y 0 : ℂ) * p.2 + y 1)) + 1 / ((y 0 : ℂ) * p.2 + y 1) +
      p.1 / ((y 0 : ℂ) * p.2 + y 1) ^ 2
  let a : (Fin 2 → ℤ) → ℂ × ℂ → ℂ := fun y p ↦ if y = 0 then -(1 / p.1 ^ 2)
    else -(1 / (p.1 - ((y 0 : ℂ) * p.2 + y 1)) ^ 2 - 1 / ((y 0 : ℂ) * p.2 + y 1) ^ 2)
  let b : (Fin 2 → ℤ) → ℂ × ℂ → ℂ := fun y p ↦ if y = 0 then 0 else (y 0 : ℂ) *
    (1 / (p.1 - ((y 0 : ℂ) * p.2 + y 1)) ^ 2 - 1 / ((y 0 : ℂ) * p.2 + y 1) ^ 2 -
      2 * p.1 / ((y 0 : ℂ) * p.2 + y 1) ^ 3)
  have hF : ∀ p ∈ U,
      HasSum (fun y ↦ φ y p) ((ofComplex p.2).periodPair.weierstrassZeta p.1) := by
    intro p hp; have htim : 0 < p.2.im := hsub hp.2
    rw [ofComplex_apply_of_im_pos htim]
    exact hasSum_weierstrassZeta_periodPair ⟨p.2, htim⟩ p.1
  have hφ : ∀ y, ∀ p ∈ U, HasFDerivAt (φ y) (linProd (a y p) (b y p)) p := by
    intro y p hp
    obtain ⟨hp1_ne, hp_sub, hp_lat⟩ := hU p hp
    by_cases hy : y = 0
    · subst hy
      have h0 : φ 0 = fun q : ℂ × ℂ ↦ 1 / q.1 := by ext q; simp [φ]
      rw [h0]
      have hinv : HasFDerivAt (fun q : ℂ × ℂ ↦ 1 / q.1) (linProd (-(p.1 ^ 2)⁻¹) 0) p :=
        ((hasFDerivAt_inv hp1_ne).comp p (hasFDerivAt_fst_linProd p)).congr_of_eventuallyEq
          (Eventually.of_forall fun q ↦ by simp [one_div]) |>.congr_fderiv
          (ContinuousLinearMap.ext fun q ↦ by simp [linProd_apply]; ring)
      refine hinv.congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
      simp [a, b, linProd_apply]
    · have hω0 : (y 0 : ℂ) * p.2 + y 1 ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hc₀ (norm_pos_iff.mpr hy)) (hp_lat y))
      have hd3 := (hasFDerivAt_fst_linProd p).mul
        (hasFDerivAt_inv_pow 2 (by norm_num) (hasFDerivAt_linear_linProd y p) hω0)
      convert ((hasFDerivAt_inv_pow 1 le_rfl (hasFDerivAt_sub_linear_linProd y p) (hp_sub y)).add
        (hasFDerivAt_inv_pow 1 le_rfl (hasFDerivAt_linear_linProd y p) hω0)).add hd3 using 1
      · ext q; simp [φ, div_eq_mul_inv]
      · refine ContinuousLinearMap.ext fun q ↦ ?_
        dsimp only [a, b]
        rw [ite_eq_right hy, ite_eq_right hy]
        simp [linProd_apply]
        field_simp [hω0, hp_sub y]; ring
  set C : ℝ := max (10 * R₀ * c₀ ^ (-3 : ℝ)) (16 * R₀ ^ 2 * c₀ ^ (-4 : ℝ))
  have hCa : ∀ᶠ y in cofinite, ∀ p ∈ U, ‖a y p‖ ≤ C * ‖y‖ ^ (-3 : ℝ) := by
    rw [eventually_cofinite]
    refine S.finite_toSet.subset fun y hy ↦ by_contra fun hyS ↦ hy fun p hp ↦ ?_
    obtain ⟨hz_bd, h2R, -⟩ := hnotS y hyS p hp
    have hyn : y ≠ 0 := fun h ↦ hyS (h ▸ h0S)
    have hω_bd : c₀ * ‖y‖ ≤ ‖(y 0 : ℂ) * p.2 + y 1‖ := (hU p hp).2.2 y
    have hwp := weierstrassP_bound R₀ hR₀ p.1 hz_bd ((y 0 : ℂ) * p.2 + y 1) (h2R.trans hω_bd)
    simp only [a, hyn, ↓reduceIte, norm_neg]
    calc ‖1 / (p.1 - ((y 0 : ℂ) * p.2 + y 1)) ^ 2 - 1 / ((y 0 : ℂ) * p.2 + y 1) ^ 2‖
        ≤ 10 * R₀ * ‖(y 0 : ℂ) * p.2 + y 1‖ ^ (-3 : ℝ) := hwp
      _ ≤ 10 * R₀ * (c₀ * ‖y‖) ^ (-3 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
            (mul_pos hc₀ (norm_pos_iff.mpr hyn)) hω_bd (by norm_num)) (by positivity)
      _ = (10 * R₀ * c₀ ^ (-3 : ℝ)) * ‖y‖ ^ (-3 : ℝ) := by
          rw [Real.mul_rpow hc₀.le (norm_nonneg _)]; ring
      _ ≤ C * ‖y‖ ^ (-3 : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (norm_nonneg _) _)
  have hCb : ∀ᶠ y in cofinite, ∀ p ∈ U, ‖b y p‖ ≤ C * ‖y‖ ^ (-3 : ℝ) := by
    rw [eventually_cofinite]
    refine S.finite_toSet.subset fun y hy ↦ by_contra fun hyS ↦ hy fun p hp ↦ ?_
    obtain ⟨hz_bd, h2R, -⟩ := hnotS y hyS p hp
    have hyn : y ≠ 0 := fun h ↦ hyS (h ▸ h0S)
    simp only [b, hyn, ↓reduceIte]
    have hω_bd := (hU p hp).2.2 y
    have hbd := norm_zetaTau_le (z := p.1) hc₀ hyn hω_bd (by linarith only [hz_bd, h2R, hω_bd])
    have hcoeff : 16 * c₀ ^ (-4 : ℝ) * ‖p.1‖ ^ 2 ≤ C := by
      have hsq : ‖p.1‖ ^ 2 ≤ R₀ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz_bd.le 2
      have h1 : 16 * c₀ ^ (-4 : ℝ) * ‖p.1‖ ^ 2 ≤ 16 * R₀ ^ 2 * c₀ ^ (-4 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hsq
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (Real.rpow_nonneg hc₀.le (-4 : ℝ)))
        linarith only [this]
      exact h1.trans (le_max_right _ _)
    exact hbd.trans (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨hd, -, hb_sum⟩ := hasFDerivAt_tsum_of_bound (Metric.isOpen_ball.prod Metric.isOpen_ball)
    hF hφ hCa hCb (p₀ := (z₀, (τ₀ : ℂ))) ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hδ⟩
  have hζz : HasDerivAt (fun w ↦ (ofComplex (τ₀ : ℂ)).periodPair.weierstrassZeta w)
      (-℘[τ₀.periodPair] z₀) z₀ := by
    simpa [ofComplex_apply] using τ₀.periodPair.hasDerivAt_weierstrassZeta hz₀
  have heq1 : ∑' y, a y (z₀, (τ₀ : ℂ)) = -℘[τ₀.periodPair] z₀ :=
    (hasDerivAt_fst_of_hasFDerivAt hd).unique hζz
  rw [heq1] at hd
  exact ⟨_, hd, hb_sum.hasSum⟩

private lemma hasFDerivAt_zeta1 (τ₀ : ℍ) {z₀ : ℂ} (hz₀ : z₀ ∉ τ₀.periodPair.lattice) :
    HasFDerivAt (fun p : ℂ × ℂ ↦ (ofComplex p.2).zeta1 p.1)
      (linProd (deriv τ₀.zeta1 z₀) (τ₀.dotZeta1 z₀)) (z₀, τ₀) := by
  obtain ⟨dζ, hζ, -⟩ := hasFDerivAt_weierstrassZeta_aux τ₀ hz₀
  have hη : HasFDerivAt (fun p : ℂ × ℂ ↦ (ofComplex p.2).eta1)
      (linProd 0 τ₀.dotEta1) (z₀, τ₀) := by
    have h1 := (hasDerivAt_eta1 τ₀).hasFDerivAt.comp (z₀, (τ₀ : ℂ))
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp [linProd_apply]; ring)
  have hprod := (hζ.sub (hη.mul (hasFDerivAt_fst_linProd (z₀, (τ₀ : ℂ))))).const_mul
    (-2 * π * Complex.I)⁻¹
  have hd : HasFDerivAt (fun p : ℂ × ℂ ↦ (ofComplex p.2).zeta1 p.1)
      (linProd ((-2 * π * Complex.I)⁻¹ * (-℘[τ₀.periodPair] z₀ - τ₀.eta1))
        ((-2 * π * Complex.I)⁻¹ * (dζ - τ₀.dotEta1 * z₀))) (z₀, τ₀) := by
    refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
    · simp only [Pi.sub_apply, Pi.mul_apply]; rw [zeta1_eq_sub_eta1]
    · refine ContinuousLinearMap.ext fun q ↦ ?_
      simp [linProd_apply, ofComplex_apply]
      ring
  have heq1 : (-2 * π * Complex.I)⁻¹ * (-℘[τ₀.periodPair] z₀ - τ₀.eta1) = deriv τ₀.zeta1 z₀ := by
    simpa [ofComplex_apply] using (hasDerivAt_fst_of_hasFDerivAt hd).deriv.symm
  have heq2 : (-2 * π * Complex.I)⁻¹ * (dζ - τ₀.dotEta1 * z₀) = τ₀.dotZeta1 z₀ := by
    rw [dotZeta1_def, (hasDerivAt_snd_of_hasFDerivAt hd).deriv]
  rwa [heq1, heq2] at hd

/-- Complex $\tau$-differentiability of $\wp_{\Lambda_\tau}(z)$ away from the lattice. -/
theorem hasDerivAt_tau_weierstrassP (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    HasDerivAt (fun w : ℂ ↦ ℘[(ofComplex w).periodPair] z) (τ.dotWeierstrassP z) τ :=
  hasDerivAt_snd_of_hasFDerivAt (hasFDerivAt_weierstrassP_aux τ hz).1

/-- Complex $\tau$-differentiability of $\wp'_{\Lambda_\tau}(z)$ away from the lattice. -/
theorem hasDerivAt_tau_derivWeierstrassP (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    HasDerivAt (fun w : ℂ ↦ ℘'[(ofComplex w).periodPair] z) (τ.dotDerivWeierstrassP z) τ :=
  hasDerivAt_snd_of_hasFDerivAt (hasFDerivAt_derivWeierstrassP_aux τ hz).1

/-- Complex $\tau$-differentiability of $\zeta_1(\tau, z)$ away from the lattice. -/
theorem hasDerivAt_tau_zeta1 (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    HasDerivAt (fun w : ℂ ↦ (ofComplex w).zeta1 z) (τ.dotZeta1 z) τ :=
  hasDerivAt_snd_of_hasFDerivAt (hasFDerivAt_zeta1 τ hz)

/-- The universal lattice-complement domain $\{(z, \tau) \in \mathbb{C} \times \mathbb{H} \mid
z \notin \Lambda_\tau\}$ is open in $\mathbb{C} \times \mathbb{C}$. -/
theorem isOpen_compl_lattice_prod :
    IsOpen {p : ℂ × ℂ | 0 < p.2.im ∧ p.1 ∉ (ofComplex p.2).periodPair.lattice} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨z₀, τ₀⟩ ⟨hτ₀, hz₀⟩
  let τ : ℍ := ⟨τ₀, hτ₀⟩
  have hz₀' : z₀ ∉ τ.periodPair.lattice := by
    simpa [τ, ofComplex_apply_of_im_pos hτ₀] using hz₀
  obtain ⟨r, hr, δ, hδ, _, _, _, _, _, _, hsub, hU, _⟩ :=
    exists_ball_prod_compl_lattice τ hz₀'
  refine Filter.mem_of_superset
    ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hδ⟩) ?_
  rintro ⟨z, t⟩ hp
  refine ⟨hsub hp.2, fun hmem ↦ ?_⟩
  have htim : 0 < t.im := hsub hp.2
  rw [ofComplex_apply_of_im_pos htim] at hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hmn
  exact (hU (z, t) hp).2.1 ![m, n] (by simp [← hmn])

/-- Joint complex differentiability of $(z, \tau) \mapsto \wp_{\Lambda_\tau}(z)$ away from
$\{(z, \tau) : z \in \Lambda_\tau\}$. -/
theorem differentiableOn_weierstrassP_prod :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ℘[(ofComplex p.2).periodPair] p.1)
      {p : ℂ × ℂ | 0 < p.2.im ∧ p.1 ∉ (ofComplex p.2).periodPair.lattice} := by
  rintro ⟨z₀, τ₀⟩ ⟨hτ₀, hz₀⟩
  let τ : ℍ := ⟨τ₀, hτ₀⟩
  have hz₀' : z₀ ∉ τ.periodPair.lattice := by
    simpa [τ, ofComplex_apply_of_im_pos hτ₀] using hz₀
  exact (hasFDerivAt_weierstrassP_aux τ hz₀').1.differentiableAt.differentiableWithinAt

/-- Joint complex differentiability of $(z, \tau) \mapsto \wp'_{\Lambda_\tau}(z)$ away from
$\{(z, \tau) : z \in \Lambda_\tau\}$. -/
theorem differentiableOn_derivWeierstrassP_prod :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ℘'[(ofComplex p.2).periodPair] p.1)
      {p : ℂ × ℂ | 0 < p.2.im ∧ p.1 ∉ (ofComplex p.2).periodPair.lattice} := by
  rintro ⟨z₀, τ₀⟩ ⟨hτ₀, hz₀⟩
  let τ : ℍ := ⟨τ₀, hτ₀⟩
  have hz₀' : z₀ ∉ τ.periodPair.lattice := by
    simpa [τ, ofComplex_apply_of_im_pos hτ₀] using hz₀
  exact (hasFDerivAt_derivWeierstrassP_aux τ hz₀').1.differentiableAt.differentiableWithinAt

/-- Joint complex differentiability of $(z, \tau) \mapsto \zeta_1(\tau, z)$ away from
$\{(z, \tau) : z \in \Lambda_\tau\}$. -/
theorem differentiableOn_zeta1_prod :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ (ofComplex p.2).zeta1 p.1)
      {p : ℂ × ℂ | 0 < p.2.im ∧ p.1 ∉ (ofComplex p.2).periodPair.lattice} := by
  rintro ⟨z₀, τ₀⟩ ⟨hτ₀, hz₀⟩
  let τ : ℍ := ⟨τ₀, hτ₀⟩
  have hz₀' : z₀ ∉ τ.periodPair.lattice := by
    simpa [τ, ofComplex_apply_of_im_pos hτ₀] using hz₀
  exact (hasFDerivAt_zeta1 τ hz₀').differentiableAt.differentiableWithinAt

/-- Complex $z$-derivative of `UpperHalfPlane.dotWeierstrassP` away from the lattice:
$\frac{\partial}{\partial z}\dot{\wp}(z, \tau) = \dot{\wp}'(z, \tau)$. -/
theorem hasDerivAt_z_dotWeierstrassP (τ : ℍ) {z₀ : ℂ} (hz₀ : z₀ ∉ τ.periodPair.lattice) :
    HasDerivAt τ.dotWeierstrassP (τ.dotDerivWeierstrassP z₀) z₀ := by
  obtain ⟨r, hr, δ, hδ, c₀, hc₀, R₀, hR₀, S, h0S, hsub, hU, hnotS⟩ :=
    exists_ball_prod_compl_lattice τ hz₀
  let V := Metric.ball z₀ r
  have hmemU : ∀ z ∈ V, (z, (τ : ℂ)) ∈ Metric.ball z₀ r ×ˢ Metric.ball (τ : ℂ) δ :=
    fun z hz ↦ ⟨hz, Metric.mem_ball_self hδ⟩
  let φ : (Fin 2 → ℤ) → ℂ → ℂ := fun y z ↦ if y = 0 then 0 else 2 * (y 0 : ℂ) *
    (1 / (z - ((y 0 : ℂ) * τ + y 1)) ^ 3 + 1 / ((y 0 : ℂ) * τ + y 1) ^ 3)
  let φ' : (Fin 2 → ℤ) → ℂ → ℂ := fun y z ↦ -6 * (y 0 : ℂ) / (z - ((y 0 : ℂ) * τ + y 1)) ^ 4
  have h_tau_series : ∀ z ∈ V, HasSum (fun y ↦ φ y z) (τ.dotWeierstrassP z) := by
    intro z hz
    have hz_not : z ∉ τ.periodPair.lattice := fun h ↦ by
      obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
      simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hmn
      exact (hU (z, τ) (hmemU z hz)).2.1 ![m, n] (by simp [← hmn])
    exact (hasFDerivAt_weierstrassP_aux τ hz_not).2
  have hφ : ∀ y, ∀ z ∈ V, HasDerivAt (φ y) (φ' y z) z := by
    intro y z hz
    by_cases hy : y = 0
    · subst hy; simpa [φ, φ'] using hasDerivAt_const z (0 : ℂ)
    · have hsub0 : z - ((y 0 : ℂ) * τ + y 1) ≠ 0 := (hU (z, τ) (hmemU z hz)).2.1 y
      have hinv := ((hasDerivAt_id z).sub_const ((y 0 : ℂ) * τ + y 1)).pow 3 |>.inv
        (pow_ne_zero 3 hsub0)
      refine ((hinv.add_const (1 / ((y 0 : ℂ) * τ + y 1) ^ 3)).const_mul
        (2 * (y 0 : ℂ))).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by simp [φ, hy, div_eq_mul_inv]) |>.congr_deriv ?_
      simp only [φ', Pi.pow_apply, id_eq, Nat.cast_ofNat]; field_simp [hsub0]; ring
  have hC : ∀ᶠ y in cofinite, ∀ z ∈ V, ‖φ' y z‖ ≤ (96 / c₀ ^ 4) * ‖y‖ ^ (-3 : ℝ) := by
    rw [eventually_cofinite]
    refine S.finite_toSet.subset fun y hy ↦ by_contra fun hyS ↦ hy fun z hz ↦ ?_
    obtain ⟨-, -, hsub_bd⟩ := hnotS y hyS (z, τ) (hmemU z hz)
    have hyn : y ≠ 0 := fun h ↦ hyS (h ▸ h0S)
    have hpos : 0 < (c₀ / 2) * ‖y‖ := mul_pos (half_pos hc₀) (norm_pos_iff.mpr hyn)
    calc ‖φ' y z‖ = 6 * ‖(y 0 : ℂ)‖ / ‖z - ((y 0 : ℂ) * τ + y 1)‖ ^ 4 := by
          simp [φ', norm_neg, norm_pow]
      _ ≤ 6 * ‖y‖ / ((c₀ / 2) * ‖y‖) ^ 4 := by gcongr; exact norm_coord_le y
      _ = (96 / c₀ ^ 4) * ‖y‖ ^ (-3 : ℝ) := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
            Real.rpow_natCast]
          field_simp [hc₀.ne', (norm_pos_iff.mpr hyn).ne']; ring
  have hz_deriv := hasDerivAt_tsum_of_bound Metric.isOpen_ball h_tau_series hφ hC
    (Metric.mem_ball_self hr)
  rw [(hasFDerivAt_derivWeierstrassP_aux τ hz₀).2.tsum_eq] at hz_deriv
  exact hz_deriv

/-- Complex $z$-derivative of `UpperHalfPlane.dotZeta1` away from the lattice:
$\frac{\partial}{\partial z}\dot{\zeta}_1(\tau, z)
  = (2\pi i)^{-1}\bigl(\dot{\wp}(z, \tau) + \dot{\eta}_1(\tau)\bigr)$. -/
theorem hasDerivAt_z_dotZeta1 (τ : ℍ) {z₀ : ℂ} (hz₀ : z₀ ∉ τ.periodPair.lattice) :
    HasDerivAt τ.dotZeta1 ((2 * π * Complex.I)⁻¹ * (τ.dotWeierstrassP z₀ + τ.dotEta1)) z₀ := by
  obtain ⟨r, hr, δ, hδ, c₀, hc₀, R₀, hR₀, S, h0S, hsub, hU, hnotS⟩ :=
    exists_ball_prod_compl_lattice τ hz₀
  let V := Metric.ball z₀ r
  have hmemU : ∀ z ∈ V, (z, (τ : ℂ)) ∈ Metric.ball z₀ r ×ˢ Metric.ball (τ : ℂ) δ :=
    fun z hz ↦ ⟨hz, Metric.mem_ball_self hδ⟩
  let φ : (Fin 2 → ℤ) → ℂ → ℂ := fun y z ↦ if y = 0 then 0 else (y 0 : ℂ) *
    (1 / (z - ((y 0 : ℂ) * τ + y 1)) ^ 2 - 1 / ((y 0 : ℂ) * τ + y 1) ^ 2 -
      2 * z / ((y 0 : ℂ) * τ + y 1) ^ 3)
  let φ' : (Fin 2 → ℤ) → ℂ → ℂ := fun y z ↦ if y = 0 then 0 else -2 * (y 0 : ℂ) *
    (1 / (z - ((y 0 : ℂ) * τ + y 1)) ^ 3 + 1 / ((y 0 : ℂ) * τ + y 1) ^ 3)
  let g : ℂ → ℂ := fun z ↦ ∑' y : Fin 2 → ℤ, φ y z
  have hg_sum : ∀ z ∈ V, HasSum (fun y ↦ φ y z) (g z) := fun z hz ↦ by
    have hz_not : z ∉ τ.periodPair.lattice := fun h ↦ by
      obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
      simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hmn
      exact (hU (z, τ) (hmemU z hz)).2.1 ![m, n] (by simp [← hmn])
    obtain ⟨dζ, -, hsum⟩ := hasFDerivAt_weierstrassZeta_aux τ hz_not
    dsimp only [g, φ]
    rw [hsum.tsum_eq]
    exact hsum
  have hφ : ∀ y, ∀ z ∈ V, HasDerivAt (φ y) (φ' y z) z := by
    intro y z hz
    by_cases hy : y = 0
    · subst hy; simpa [φ, φ'] using hasDerivAt_const z (0 : ℂ)
    · have hsub0 : z - ((y 0 : ℂ) * τ + y 1) ≠ 0 := (hU (z, τ) (hmemU z hz)).2.1 y
      have hω0 : (y 0 : ℂ) * τ + y 1 ≠ 0 := norm_pos_iff.mp
        (lt_of_lt_of_le (mul_pos hc₀ (norm_pos_iff.mpr hy)) ((hU (z, τ) (hmemU z hz)).2.2 y))
      have hinv := ((hasDerivAt_id z).sub_const ((y 0 : ℂ) * τ + y 1)).pow 2 |>.inv
        (pow_ne_zero 2 hsub0)
      have hlin := ((hasDerivAt_id z).const_mul 2).div_const (((y 0 : ℂ) * τ + y 1) ^ 3)
      have hd := ((hinv.sub_const (1 / ((y 0 : ℂ) * τ + y 1) ^ 2)).sub hlin).const_mul (y 0 : ℂ)
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        simp [φ, hy, div_eq_mul_inv])).congr_deriv ?_
      dsimp only [φ']; rw [ite_eq_right hy]
      simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat]
      field_simp [hsub0, hω0]; ring
  have hC : ∀ᶠ y in cofinite, ∀ z ∈ V, ‖φ' y z‖ ≤ (112 * R₀ / c₀ ^ 4) * ‖y‖ ^ (-3 : ℝ) := by
    rw [eventually_cofinite]
    refine S.finite_toSet.subset fun y hy ↦ by_contra fun hyS ↦ hy fun z hz ↦ ?_
    obtain ⟨hz_bd, h2R, hsub_bd⟩ := hnotS y hyS (z, τ) (hmemU z hz)
    have hyn : y ≠ 0 := fun h ↦ hyS (h ▸ h0S)
    simp only [φ', hyn, ↓reduceIte]
    rw [show -2 * (y 0 : ℂ) * (1 / (z - ((y 0 : ℂ) * τ + y 1)) ^ 3 +
        1 / ((y 0 : ℂ) * τ + y 1) ^ 3) = -(2 * (y 0 : ℂ) *
        (1 / (z - ((y 0 : ℂ) * τ + y 1)) ^ 3 + 1 / ((y 0 : ℂ) * τ + y 1) ^ 3)) by ring, norm_neg]
    exact norm_wpTau_le hc₀ hyn ((hU (z, τ) (hmemU z hz)).2.2 y) hsub_bd hz_bd h2R
  have hg_deriv := hasDerivAt_tsum_of_bound Metric.isOpen_ball hg_sum hφ hC
    (Metric.mem_ball_self hr)
  have h_wp_sum := (hasFDerivAt_weierstrassP_aux τ hz₀).2
  have h_wp_neg : ∑' y, φ' y z₀ = -τ.dotWeierstrassP z₀ := by
    have hneg := h_wp_sum.neg
    rw [← hneg.tsum_eq]
    refine tsum_congr fun y ↦ ?_
    by_cases hy : y = 0
    · subst hy; simp [φ']
    · dsimp only [φ']; rw [ite_eq_right hy, ite_eq_right hy]; ring
  rw [h_wp_neg] at hg_deriv
  have hζ_eq : ∀ z ∈ V, τ.dotZeta1 z = (-2 * π * Complex.I)⁻¹ * (g z - τ.dotEta1 * z) := by
    intro z hz
    have hz_not : z ∉ τ.periodPair.lattice := fun h ↦ by
      obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
      simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hmn
      exact (hU (z, τ) (hmemU z hz)).2.1 ![m, n] (by simp [← hmn])
    obtain ⟨dζ, hζ, hdζ⟩ := hasFDerivAt_weierstrassZeta_aux τ hz_not
    have hg_val : g z = dζ := by simpa [g, φ] using hdζ.tsum_eq
    have hη : HasDerivAt (fun w : ℂ ↦ (ofComplex w).eta1) τ.dotEta1 τ := hasDerivAt_eta1 τ
    have hζ_t : HasDerivAt (fun w : ℂ ↦ (ofComplex w).periodPair.weierstrassZeta z) dζ τ :=
      hasDerivAt_snd_of_hasFDerivAt hζ
    have hζ1_t : HasDerivAt (fun w : ℂ ↦ (ofComplex w).zeta1 z)
        ((-2 * π * Complex.I)⁻¹ * (dζ - τ.dotEta1 * z)) τ :=
      ((hζ_t.sub (hη.mul_const z)).const_mul (-2 * π * Complex.I)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ zeta1_eq_sub_eta1 (ofComplex w) z)
    rw [dotZeta1_def, hζ1_t.deriv, hg_val]
  have hV : IsOpen V := Metric.isOpen_ball
  have hfull := ((hg_deriv.sub ((hasDerivAt_id z₀).const_mul τ.dotEta1)).const_mul
    (-2 * π * Complex.I)⁻¹).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hV.mem_nhds (Metric.mem_ball_self hr)) hζ_eq)
  refine hfull.congr_deriv ?_
  simp only [mul_one]; ring

/-- Vanishing of `UpperHalfPlane.dotZeta1` at the origin limit $z \to 0$:
$\lim_{z \to 0} \dot{\zeta}_1(\tau, z) = 0$. -/
theorem tendsto_dotZeta1_nhdsWithin_zero (τ : ℍ) :
    Tendsto τ.dotZeta1 (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨δ₀, hδ₀, c₀, hc₀, hU_sub, hlow⟩ := exists_ball_tau_lower_bound τ
  set r₀ : ℝ := c₀ / 2 with hr₀_def
  have hr₀ : 0 < r₀ := half_pos hc₀
  let C₀ : ℝ := 16 * c₀ ^ (-4 : ℝ) * ∑' y : Fin 2 → ℤ, ‖y‖ ^ (-3 : ℝ)
  have hsum3 : Summable fun y : Fin 2 → ℤ ↦ ‖y‖ ^ (-3 : ℝ) :=
    EisensteinSeries.summable_one_div_norm_rpow (by norm_num)
  have hbd : ∀ z ∈ Metric.ball (0 : ℂ) r₀ \ {0},
      ‖τ.dotZeta1 z‖ ≤ (2 * π)⁻¹ * (C₀ * ‖z‖ ^ 2 + ‖τ.dotEta1‖ * ‖z‖) := by
    intro z ⟨hz_ball, hz_ne⟩
    have hz_lt : ‖z‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
    let φ : (Fin 2 → ℤ) → ℂ → ℂ := fun y t ↦ if y = 0 then 0 else
      1 / (z - ((y 0 : ℂ) * t + y 1)) + 1 / ((y 0 : ℂ) * t + y 1) +
        z / ((y 0 : ℂ) * t + y 1) ^ 2
    let φ' : (Fin 2 → ℤ) → ℂ → ℂ := fun y t ↦ if y = 0 then 0 else (y 0 : ℂ) *
      (1 / (z - ((y 0 : ℂ) * t + y 1)) ^ 2 - 1 / ((y 0 : ℂ) * t + y 1) ^ 2 -
        2 * z / ((y 0 : ℂ) * t + y 1) ^ 3)
    have hF : ∀ t ∈ Metric.ball (τ : ℂ) δ₀,
        HasSum (fun y ↦ φ y t) ((ofComplex t).periodPair.weierstrassZeta z - 1 / z) := by
      intro t ht
      have htim : 0 < t.im := hU_sub ht
      rw [ofComplex_apply_of_im_pos htim]
      have hsum := hasSum_weierstrassZeta_periodPair ⟨t, htim⟩ z
      have h0 : HasSum (fun y : Fin 2 → ℤ ↦ if y = 0 then (1 / z : ℂ) else 0) (1 / z) :=
        hasSum_ite_eq 0 (1 / z)
      refine (hsum.sub h0).congr_fun fun y ↦ ?_
      by_cases hy : y = 0 <;> simp [φ, hy]
    have hφ : ∀ y, ∀ t ∈ Metric.ball (τ : ℂ) δ₀, HasDerivAt (φ y) (φ' y t) t := by
      intro y t ht
      by_cases hy : y = 0
      · subst hy; simpa [φ, φ'] using hasDerivAt_const t (0 : ℂ)
      · have hω_ge : c₀ * ‖y‖ ≤ ‖(y 0 : ℂ) * t + y 1‖ := hlow t ht y
        have h1 : (1 : ℝ) ≤ ‖y‖ := one_le_norm_of_ne_zero hy
        have h1_c : c₀ ≤ c₀ * ‖y‖ := le_mul_of_one_le_right hc₀.le h1
        have hω0 : (y 0 : ℂ) * t + y 1 ≠ 0 :=
          norm_pos_iff.mp (by linarith only [hc₀, h1_c, hω_ge])
        have hsub0 : z - ((y 0 : ℂ) * t + y 1) ≠ 0 := by
          have htri := norm_sub_norm_le ((y 0 : ℂ) * t + y 1) z
          rw [norm_sub_rev] at htri
          exact norm_pos_iff.mp (by linarith only [hc₀, h1_c, hω_ge, hz_lt, hr₀_def, htri])
        have hlin : HasDerivAt (fun w : ℂ ↦ (y 0 : ℂ) * w + y 1) (y 0 : ℂ) t := by
          simpa using ((hasDerivAt_id t).const_mul (y 0 : ℂ)).add_const (y 1 : ℂ)
        have hlin1 : HasDerivAt (fun w : ℂ ↦ z - ((y 0 : ℂ) * w + y 1)) (-(y 0 : ℂ)) t := by
          simpa using hlin.const_sub z
        have hd1 := hlin1.inv hsub0
        have hd2 := hlin.inv hω0
        have hd3 := ((hlin.pow 2).inv (pow_ne_zero 2 hω0)).const_mul z
        refine ((hd1.add hd2).add hd3).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
          simp [φ, hy, div_eq_mul_inv]) |>.congr_deriv ?_
        dsimp only [φ']; rw [ite_eq_right hy]
        simp only [Pi.pow_apply, Nat.cast_ofNat]
        field_simp [hsub0, hω0]; ring
    have hC : ∀ᶠ y in cofinite, ∀ t ∈ Metric.ball (τ : ℂ) δ₀,
        ‖φ' y t‖ ≤ (16 * c₀ ^ (-4 : ℝ) * ‖z‖ ^ 2) * ‖y‖ ^ (-3 : ℝ) := by
      filter_upwards [eventually_cofinite_ne (0 : Fin 2 → ℤ)] with y hy t ht
      simp only [φ', hy, ↓reduceIte]
      have h1 : (1 : ℝ) ≤ ‖y‖ := one_le_norm_of_ne_zero hy
      have h1_c : c₀ ≤ c₀ * ‖y‖ := le_mul_of_one_le_right hc₀.le h1
      have hω := hlow t ht y
      exact norm_zetaTau_le hc₀ hy hω (by linarith only [hz_lt, hr₀_def, h1_c, hω])
    have h_deriv := hasDerivAt_tsum_of_bound Metric.isOpen_ball hF hφ hC (Metric.mem_ball_self hδ₀)
    have h_deriv_ζ : HasDerivAt (fun t ↦ (ofComplex t).periodPair.weierstrassZeta z)
        (∑' y, φ' y τ) τ := by
      simpa [sub_add_cancel] using h_deriv.add_const (1 / z)
    have hdζ1 : τ.dotZeta1 z = (-2 * π * Complex.I)⁻¹ * ((∑' y, φ' y τ) - τ.dotEta1 * z) := by
      have h_all : HasDerivAt (fun w : ℂ ↦ (ofComplex w).zeta1 z)
          ((-2 * π * Complex.I)⁻¹ * ((∑' y, φ' y τ) - τ.dotEta1 * z)) τ :=
        ((h_deriv_ζ.sub ((hasDerivAt_eta1 τ).mul_const z)).const_mul
          (-2 * π * Complex.I)⁻¹).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ zeta1_eq_sub_eta1 (ofComplex w) z)
      rw [dotZeta1_def, h_all.deriv]
    have h_tsum_bd : ‖∑' y, φ' y τ‖ ≤ C₀ * ‖z‖ ^ 2 := by
      have hterm (y : Fin 2 → ℤ) :
          ‖φ' y τ‖ ≤ (16 * c₀ ^ (-4 : ℝ) * ‖z‖ ^ 2) * ‖y‖ ^ (-3 : ℝ) := by
        by_cases hy : y = 0
        · subst hy; simp [φ']
        · simp only [φ', hy, ↓reduceIte]
          have h1 : (1 : ℝ) ≤ ‖y‖ := one_le_norm_of_ne_zero hy
          have h1_c : c₀ ≤ c₀ * ‖y‖ := le_mul_of_one_le_right hc₀.le h1
          have hω := hlow τ (Metric.mem_ball_self hδ₀) y
          exact norm_zetaTau_le hc₀ hy hω (by linarith only [hz_lt, hr₀_def, h1_c, hω])
      have hmaj : Summable fun y : Fin 2 → ℤ ↦ (16 * c₀ ^ (-4 : ℝ) * ‖z‖ ^ 2) * ‖y‖ ^ (-3 : ℝ) :=
        hsum3.mul_left _
      have hnorm_sum : Summable fun y ↦ ‖φ' y τ‖ := Summable.of_norm_bounded hmaj fun y ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hterm y
      calc ‖∑' y, φ' y τ‖ ≤ ∑' y, ‖φ' y τ‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' y, (16 * c₀ ^ (-4 : ℝ) * ‖z‖ ^ 2) * ‖y‖ ^ (-3 : ℝ) :=
            hnorm_sum.tsum_le_tsum hterm hmaj
        _ = C₀ * ‖z‖ ^ 2 := by rw [tsum_mul_left]; dsimp [C₀]; ring
    rw [hdζ1, norm_mul, norm_inv]
    have hnorm : ‖(-2 * (π : ℂ) * Complex.I)‖⁻¹ = (2 * π)⁻¹ := by simp [abs_of_pos Real.pi_pos]
    rw [hnorm]
    gcongr
    exact (norm_sub_le _ _).trans (by rw [norm_mul]; gcongr)
  have hlim : Tendsto (fun z : ℂ ↦ (2 * π)⁻¹ * (C₀ * ‖z‖ ^ 2 + ‖τ.dotEta1‖ * ‖z‖))
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h0 : (2 * π)⁻¹ * (C₀ * ‖(0 : ℂ)‖ ^ 2 + ‖τ.dotEta1‖ * ‖(0 : ℂ)‖) = 0 := by simp
    rw [← h0]
    exact (((continuous_const.mul (continuous_norm.pow 2)).add
      (continuous_const.mul continuous_norm)).const_mul _).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with z hz hzne
  exact hbd z ⟨hz, hzne⟩

/-- Parity of `UpperHalfPlane.dotWeierstrassP`: $\dot{\wp}(-z, \tau) = \dot{\wp}(z, \tau)$. -/
@[simp, grind =]
theorem dotWeierstrassP_neg (τ : ℍ) (z : ℂ) :
    τ.dotWeierstrassP (-z) = τ.dotWeierstrassP z := by
  have h : (fun w : ℂ ↦ ℘[(ofComplex w).periodPair] (-z)) =
      fun w : ℂ ↦ ℘[(ofComplex w).periodPair] z :=
    funext fun w ↦ PeriodPair.weierstrassP_neg _ z
  rw [dotWeierstrassP_def, dotWeierstrassP_def, h]

/-- At $z = 0$, $\dot{\wp}(0, \tau) = 0$. -/
@[simp, grind =]
theorem dotWeierstrassP_zero (τ : ℍ) : τ.dotWeierstrassP 0 = 0 := by
  have h : (fun w : ℂ ↦ ℘[(ofComplex w).periodPair] 0) = 0 :=
    funext fun w ↦ PeriodPair.weierstrassP_zero _
  rw [dotWeierstrassP_def, h]
  simp

/-- Periodicity of `UpperHalfPlane.dotWeierstrassP` under $z \mapsto z + 1$. -/
@[simp, grind =]
theorem dotWeierstrassP_add_one (τ : ℍ) (z : ℂ) :
    τ.dotWeierstrassP (z + 1) = τ.dotWeierstrassP z := by
  have h : (fun w : ℂ ↦ ℘[(ofComplex w).periodPair] (z + 1)) =
      fun w : ℂ ↦ ℘[(ofComplex w).periodPair] z := funext fun w ↦ by
    simpa using (ofComplex w).periodPair.weierstrassP_add_coe z
      ⟨1, (ofComplex w).one_mem_lattice_periodPair⟩
  rw [dotWeierstrassP_def, dotWeierstrassP_def, h]

/-- Quasi-periodicity of `UpperHalfPlane.dotWeierstrassP` under $z \mapsto z + \tau$:
$\dot{\wp}(z + \tau, \tau) = \dot{\wp}(z, \tau) - \wp'_{\Lambda_\tau}(z)$. -/
theorem dotWeierstrassP_add_tau (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    τ.dotWeierstrassP (z + (τ : ℂ)) = τ.dotWeierstrassP z - ℘'[τ.periodPair] z := by
  have hzτ : z + (τ : ℂ) ∉ τ.periodPair.lattice :=
    fun h ↦ hz ((τ.periodPair.lattice.add_mem_iff_left τ.coe_mem_lattice_periodPair).mp h)
  have hdiag := hasDerivAt_diag_of_hasFDerivAt (hasFDerivAt_weierstrassP_aux τ hzτ).1
  have hev : (fun t : ℂ ↦ ℘[(ofComplex t).periodPair] (z + t)) =ᶠ[𝓝 (τ : ℂ)]
      fun t : ℂ ↦ ℘[(ofComplex t).periodPair] z := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with t ht
    have hmem : (ofComplex t : ℂ) ∈ (ofComplex t).periodPair.lattice :=
      (ofComplex t).coe_mem_lattice_periodPair
    have hp := (ofComplex t).periodPair.weierstrassP_add_coe z ⟨ofComplex t, hmem⟩
    simpa [ofComplex_apply_of_im_pos ht] using hp
  have hd_tau := (hasDerivAt_tau_weierstrassP τ hz).congr_of_eventuallyEq hev
  have heq := hdiag.unique hd_tau
  rw [τ.periodPair.derivWeierstrassP_add_coe z ⟨τ, τ.coe_mem_lattice_periodPair⟩] at heq
  linear_combination heq

/-- Parity of `UpperHalfPlane.dotDerivWeierstrassP`:
$\dot{\wp}'(-z, \tau) = -\dot{\wp}'(z, \tau)$. -/
@[simp, grind =]
theorem dotDerivWeierstrassP_neg (τ : ℍ) (z : ℂ) :
    τ.dotDerivWeierstrassP (-z) = -τ.dotDerivWeierstrassP z := by
  have h : (fun w : ℂ ↦ ℘'[(ofComplex w).periodPair] (-z)) =
      -(fun w : ℂ ↦ ℘'[(ofComplex w).periodPair] z) :=
    funext fun w ↦ PeriodPair.derivWeierstrassP_neg _ z
  rw [dotDerivWeierstrassP_def, dotDerivWeierstrassP_def, h, deriv.neg]

/-- At $z = 0$, $\dot{\wp}'(0, \tau) = 0$. -/
@[simp, grind =]
theorem dotDerivWeierstrassP_zero (τ : ℍ) : τ.dotDerivWeierstrassP 0 = 0 := by
  have h : (fun w : ℂ ↦ ℘'[(ofComplex w).periodPair] 0) = 0 :=
    funext fun w ↦ PeriodPair.derivWeierstrassP_zero _
  rw [dotDerivWeierstrassP_def, h]
  simp

/-- Periodicity of `UpperHalfPlane.dotDerivWeierstrassP` under $z \mapsto z + 1$. -/
@[simp, grind =]
theorem dotDerivWeierstrassP_add_one (τ : ℍ) (z : ℂ) :
    τ.dotDerivWeierstrassP (z + 1) = τ.dotDerivWeierstrassP z := by
  have h : (fun w : ℂ ↦ ℘'[(ofComplex w).periodPair] (z + 1)) =
      fun w : ℂ ↦ ℘'[(ofComplex w).periodPair] z := funext fun w ↦ by
    simpa using (ofComplex w).periodPair.derivWeierstrassP_add_coe z
      ⟨1, (ofComplex w).one_mem_lattice_periodPair⟩
  rw [dotDerivWeierstrassP_def, dotDerivWeierstrassP_def, h]

/-- Quasi-periodicity of `UpperHalfPlane.dotDerivWeierstrassP` under $z \mapsto z + \tau$:
$\dot{\wp}'(z + \tau, \tau) = \dot{\wp}'(z, \tau) - \wp''_{\Lambda_\tau}(z)$. -/
theorem dotDerivWeierstrassP_add_tau (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    τ.dotDerivWeierstrassP (z + (τ : ℂ)) = τ.dotDerivWeierstrassP z - deriv ℘'[τ.periodPair] z := by
  have hzτ : z + (τ : ℂ) ∉ τ.periodPair.lattice :=
    fun h ↦ hz ((τ.periodPair.lattice.add_mem_iff_left τ.coe_mem_lattice_periodPair).mp h)
  have hdiag := hasDerivAt_diag_of_hasFDerivAt (hasFDerivAt_derivWeierstrassP_aux τ hzτ).1
  have hev : (fun t : ℂ ↦ ℘'[(ofComplex t).periodPair] (z + t)) =ᶠ[𝓝 (τ : ℂ)]
      fun t : ℂ ↦ ℘'[(ofComplex t).periodPair] z := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with t ht
    have hmem : (ofComplex t : ℂ) ∈ (ofComplex t).periodPair.lattice :=
      (ofComplex t).coe_mem_lattice_periodPair
    have hp := (ofComplex t).periodPair.derivWeierstrassP_add_coe z ⟨ofComplex t, hmem⟩
    simpa [ofComplex_apply_of_im_pos ht] using hp
  have hd_tau := (hasDerivAt_tau_derivWeierstrassP τ hz).congr_of_eventuallyEq hev
  have heq := hdiag.unique hd_tau
  have hper : (fun w ↦ ℘'[τ.periodPair] (w + (τ : ℂ))) = ℘'[τ.periodPair] := funext fun w ↦ by
    simpa using τ.periodPair.derivWeierstrassP_add_coe w ⟨τ, τ.coe_mem_lattice_periodPair⟩
  have hd2 : deriv ℘'[τ.periodPair] (z + (τ : ℂ)) = deriv ℘'[τ.periodPair] z := by
    rw [← deriv_comp_add_const ℘'[τ.periodPair] (τ : ℂ) z, hper]
  rw [hd2] at heq
  linear_combination heq

/-- Parity of `UpperHalfPlane.dotZeta1`: $\dot{\zeta}_1(\tau, -z) = -\dot{\zeta}_1(\tau, z)$. -/
@[simp, grind =]
theorem dotZeta1_neg (τ : ℍ) (z : ℂ) : τ.dotZeta1 (-z) = -τ.dotZeta1 z := by
  have h : (fun w : ℂ ↦ (ofComplex w).zeta1 (-z)) = -(fun w : ℂ ↦ (ofComplex w).zeta1 z) :=
    funext fun w ↦ zeta1_neg (ofComplex w) z
  rw [dotZeta1_def, dotZeta1_def, h, deriv.neg]

/-- At $z = 0$, $\dot{\zeta}_1(\tau, 0) = 0$. -/
@[simp, grind =]
theorem dotZeta1_zero (τ : ℍ) : τ.dotZeta1 0 = 0 := by
  have h : (fun w : ℂ ↦ (ofComplex w).zeta1 0) = 0 :=
    funext fun w ↦ zeta1_zero (ofComplex w)
  rw [dotZeta1_def, h]
  simp

/-- Periodicity of `UpperHalfPlane.dotZeta1` under $z \mapsto z + 1$. -/
@[simp, grind =]
theorem dotZeta1_add_one (τ : ℍ) (z : ℂ) : τ.dotZeta1 (z + 1) = τ.dotZeta1 z := by
  have h : (fun w : ℂ ↦ (ofComplex w).zeta1 (z + 1)) = fun w : ℂ ↦ (ofComplex w).zeta1 z :=
    funext fun w ↦ zeta1_add_one (ofComplex w) z
  rw [dotZeta1_def, dotZeta1_def, h]

/-- Quasi-periodicity of `UpperHalfPlane.dotZeta1` under $z \mapsto z + \tau$:
$\dot{\zeta}_1(\tau, z + \tau) - \dot{\zeta}_1(\tau, z) = -\zeta_1'(\tau, z)$. -/
theorem dotZeta1_add_tau (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    τ.dotZeta1 (z + (τ : ℂ)) - τ.dotZeta1 z = -deriv τ.zeta1 z := by
  have hzτ : z + (τ : ℂ) ∉ τ.periodPair.lattice :=
    fun h ↦ hz ((τ.periodPair.lattice.add_mem_iff_left τ.coe_mem_lattice_periodPair).mp h)
  have hdiag := hasDerivAt_diag_of_hasFDerivAt (hasFDerivAt_zeta1 τ hzτ)
  have hev : (fun t : ℂ ↦ (ofComplex t).zeta1 (z + t)) =ᶠ[𝓝 (τ : ℂ)]
      fun t : ℂ ↦ (ofComplex t).zeta1 z + 1 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with t ht
    have hz := zeta1_add_tau (ofComplex t) z
    simpa [ofComplex_apply_of_im_pos ht] using hz
  have hd_tau := ((hasDerivAt_tau_zeta1 τ hz).add_const (1 : ℂ)).congr_of_eventuallyEq hev
  have heq := hdiag.unique hd_tau
  rw [deriv_zeta1_add_tau] at heq
  linear_combination heq

end UpperHalfPlane

end
