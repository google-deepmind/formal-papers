module

public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula

import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Series

/-!
# Quasi-Periods, Normalized $\zeta_1$, and Laurent Expansions

This module develops the foundational quasi-period and Laurent-series theory for the normalized
period lattice $\Lambda_\tau = \mathbb{Z}\tau + \mathbb{Z}$ ($\tau \in \mathbb{H}$) and general
period pairs $L$:

1. **Quasi-period evaluation**:
   $\eta_1(\tau) := \eta_{\Lambda_\tau}(1) = -(2\pi i)^2 E_2(\tau) / 12$
   via rowwise cotangent summation at $z = 1/2$ (`UpperHalfPlane.quasiPeriod_one_eq_E2`,
   `UpperHalfPlane.eta1_eq_E2`, `UpperHalfPlane.mdifferentiable_eta1`).
2. **Normalized quasi-periodic function**:
   $\zeta_1(\tau, z) := (-2\pi i)^{-1}\bigl(\zeta_{\Lambda_\tau}(z) - \eta_1(\tau)\,z\bigr)$,
   satisfying parity, $1$-periodicity, unit $\tau$-shift
   $\zeta_1(\tau, z + \tau) = \zeta_1(\tau, z) + 1$,
   and $z$-derivative $(2\pi i)^{-1}(\wp_{\Lambda_\tau}(z) + \eta_1(\tau))$ away from
   $\Lambda_\tau$.
3. **Laurent expansions and local remainder bounds**: power series around $z = 0$ for
   $\wp_L(z) - z^{-2}$, $\wp'_L(z) + 2 z^{-3}$, and $\zeta_1(\tau, z) - (-2\pi i)^{-1}(z^{-1} -
   \eta_1(\tau) z)$ with explicit $O(|z|^3)$, $O(|z|^2)$, and $O(|z|)$ remainder bounds.

## Main declarations

- `UpperHalfPlane.eta1`, `UpperHalfPlane.eta1_def`, `UpperHalfPlane.quasiPeriod_one_eq_E2`,
  `UpperHalfPlane.eta1_eq_E2`, `UpperHalfPlane.mdifferentiable_eta1`
- `UpperHalfPlane.zeta1`, `UpperHalfPlane.zeta1_def`, `UpperHalfPlane.zeta1_eq_sub_eta1`,
  `UpperHalfPlane.zeta1_neg`, `UpperHalfPlane.zeta1_zero`, `UpperHalfPlane.zeta1_add_one`,
  `UpperHalfPlane.zeta1_add_tau`, `UpperHalfPlane.hasDerivAt_zeta1`, `UpperHalfPlane.deriv_zeta1`,
  `UpperHalfPlane.differentiableOn_zeta1`, `UpperHalfPlane.deriv_zeta1_add_one`,
  `UpperHalfPlane.deriv_zeta1_add_tau`
- `PeriodPair.hasSum_weierstrassP_sub_inv_sq`,
  `PeriodPair.hasSum_derivWeierstrassP_add_two_div_cube`,
  `PeriodPair.norm_weierstrassZeta_sub_inv_le`, `PeriodPair.norm_weierstrassP_sub_inv_sq_le`,
  `PeriodPair.norm_derivWeierstrassP_add_two_div_cube_le`
- `UpperHalfPlane.hasSum_zeta1_sub_inv`, `UpperHalfPlane.norm_zeta1_sub_inv_le`

## References

* Alexander Polishchuk, *On supercurves of genus 1 with an underlying odd spin structure*,
  arXiv:2403.02424 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter PeriodPair Set Topology
open scoped ComplexConjugate Manifold MatrixGroups Real UpperHalfPlane

namespace UpperHalfPlane

/-! ### Quasi-Period Formula and Normalized $\zeta_1$ -/

/-- The quasi-period $\eta_1(\tau) = \eta_{\Lambda_\tau}(1)$ associated with the period $1$ of the
normalized lattice $\Lambda_\tau = \mathbb{Z}\tau + \mathbb{Z}$. -/
def eta1 (τ : ℍ) : ℂ :=
  τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩

/-- Explicit definition of `UpperHalfPlane.eta1`. -/
theorem eta1_def (τ : ℍ) :
    τ.eta1 = τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ :=
  (rfl)

private lemma cot_pi_sub (w : ℂ) : cot (π - w) = -cot w := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin,
    Complex.cos_pi_sub, Complex.sin_pi_sub, neg_div]

private lemma cot_neg_self (w : ℂ) : cot (-w) = -cot w := by
  simp [Complex.cot_eq_cos_div_sin, div_neg]

private lemma summable_rowSum_mul_coe (τ : ℍ) :
    Summable fun m : ℤ ↦ TauCeti.UpperHalfPlane.rowSum ((m : ℂ) * τ) := by
  set ρ : ℝ := Real.exp (-2 * π * τ.im)
  set C : ℝ := 4 * π ^ 2 / (1 - Real.exp (-2 * π * τ.im)) ^ 2
  have hρ_nonneg : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ_lt : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, τ.im_pos])
  have hC_nonneg : 0 ≤ C := div_nonneg (by positivity) (sq_nonneg _)
  have hpos : Summable fun n : ℕ ↦ TauCeti.UpperHalfPlane.rowSum ((n : ℂ) * τ) := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_geometric_of_lt_one hρ_nonneg hρ_lt).mul_left C).of_norm_bounded fun n ↦ ?_
    have him : τ.im ≤ |((((n + 1 : ℕ) : ℂ)) * (τ : ℂ)).im| := by
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      rw [show ((((n + 1 : ℕ) : ℂ)) * (τ : ℂ)).im = ((n + 1 : ℕ) : ℝ) * τ.im by simp]
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) τ.im_pos.le)]
      exact le_mul_of_one_le_left τ.im_pos.le hn1
    have hbd := TauCeti.UpperHalfPlane.norm_rowSum_le_of_le_abs_im τ.im_pos him
    refine hbd.trans ?_
    have hexp : Real.exp (-2 * π * |((((n + 1 : ℕ) : ℂ)) * (τ : ℂ)).im|) ≤ ρ ^ n := by
      rw [show ((((n + 1 : ℕ) : ℂ)) * (τ : ℂ)).im = ((n + 1 : ℕ) : ℝ) * τ.im by simp]
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) τ.im_pos.le)]
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have hn : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
      have hle : (n : ℝ) * τ.im ≤ ((n + 1 : ℕ) : ℝ) * τ.im :=
        mul_le_mul_of_nonneg_right hn τ.im_pos.le
      nlinarith [Real.pi_pos]
    exact mul_le_mul_of_nonneg_left hexp hC_nonneg
  have hneg : Summable fun n : ℕ ↦
      TauCeti.UpperHalfPlane.rowSum (((-(n : ℤ) : ℤ) : ℂ) * τ) := by
    refine hpos.congr fun n ↦ ?_
    rw [Int.cast_neg, Int.cast_natCast, neg_mul, TauCeti.UpperHalfPlane.rowSum_neg]
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩

private lemma rowSum_mul_coe_eq_e2Summand (τ : ℍ) (m : ℤ) :
    TauCeti.UpperHalfPlane.rowSum ((m : ℂ) * τ) = EisensteinSeries.e2Summand m τ := by
  rw [TauCeti.UpperHalfPlane.rowSum_def, EisensteinSeries.e2Summand]
  refine tsum_congr fun n ↦ ?_
  simp [EisensteinSeries.eisSummand, one_div]

/-- Evaluation of the quasi-period of $1$ on $\mathbb{Z}\tau + \mathbb{Z}$ in terms of the
weight-$2$ Eisenstein series:
$\eta_{\Lambda_\tau}(1) = -(2\pi i)^2 E_2(\tau) / 12$. -/
theorem quasiPeriod_one_eq_E2 (τ : ℍ) :
    τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ =
      -(2 * π * Complex.I) ^ 2 * EisensteinSeries.E2 τ / 12 := by
  have hhalf : (1 : ℂ) / 2 ∉ τ.periodPair.lattice := by
    simpa using τ.periodPair.ω₂_div_two_notMem_lattice
  have hrows := hasSum_weierstrassZeta_periodPair_rows τ hhalf
  have hr_sum := summable_rowSum_mul_coe τ
  let g : ℤ → ℂ := fun m ↦ π * cot (π * ((1 : ℂ) / 2 - m * τ)) + π * cot (π * (m * τ))
  have hg_sum : Summable g := by
    have hsplit : g = (fun m : ℤ ↦ π * cot (π * ((1 : ℂ) / 2 - m * τ)) +
        π * cot (π * (m * τ)) + (1 : ℂ) / 2 * TauCeti.UpperHalfPlane.rowSum ((m : ℂ) * τ)) -
        (fun m : ℤ ↦ (1 : ℂ) / 2 * TauCeti.UpperHalfPlane.rowSum ((m : ℂ) * τ)) := by
      ext m
      simp [g]
    rw [hsplit]
    exact hrows.summable.sub (hr_sum.mul_left _)
  have hg_odd (m : ℤ) : g (-m) = -g m := by
    simp only [g, Int.cast_neg, neg_mul, sub_neg_eq_add, mul_neg, cot_neg_self]
    have harg : (π : ℂ) * ((1 : ℂ) / 2 + (m : ℂ) * τ) =
        π - (π : ℂ) * ((1 : ℂ) / 2 - (m : ℂ) * τ) := by
      ring
    rw [harg, cot_pi_sub]
    ring
  have hg_tsum : ∑' m : ℤ, g m = 0 := by
    refine CharZero.eq_neg_self_iff.mp ?_
    rw [← tsum_neg, ← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr hg_odd
  have hζ_half : τ.periodPair.weierstrassZeta ((1 : ℂ) / 2) =
      (1 : ℂ) / 2 * ∑' m : ℤ, TauCeti.UpperHalfPlane.rowSum ((m : ℂ) * τ) := by
    rw [← hrows.tsum_eq]
    have heq : (fun m : ℤ ↦ π * cot (π * ((1 : ℂ) / 2 - m * τ)) + π * cot (π * (m * τ)) +
        (1 : ℂ) / 2 * TauCeti.UpperHalfPlane.rowSum ((m : ℂ) * τ)) =
        fun m ↦ g m + (1 : ℂ) / 2 * TauCeti.UpperHalfPlane.rowSum ((m : ℂ) * τ) := rfl
    rw [heq, hg_sum.tsum_add (hr_sum.mul_left _), hg_tsum, zero_add, tsum_mul_left]
  have hq : τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ =
      ∑' m : ℤ, TauCeti.UpperHalfPlane.rowSum ((m : ℂ) * τ) := by
    have h2 := τ.periodPair.quasiPeriod_eq_two_mul_weierstrassZeta
      ⟨1, τ.one_mem_lattice_periodPair⟩
    simp only at h2
    rw [h2, hζ_half]
    ring
  have he2_sum : Summable (fun m : ℤ ↦ EisensteinSeries.e2Summand m τ) :=
    hr_sum.congr fun m ↦ rowSum_mul_coe_eq_e2Summand τ m
  have hG2 : ∑' m : ℤ, TauCeti.UpperHalfPlane.rowSum ((m : ℂ) * τ) = EisensteinSeries.G2 τ := by
    rw [EisensteinSeries.G2,
      tsum_eq_of_summable_unconditional (L := SummationFilter.symmetricIcc ℤ) he2_sum]
    exact tsum_congr fun m ↦ rowSum_mul_coe_eq_e2Summand τ m
  rw [hq, hG2]
  have hE2 : EisensteinSeries.E2 τ = (1 / (2 * riemannZeta 2)) * EisensteinSeries.G2 τ := rfl
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hE2, riemannZeta_two, mul_pow, mul_pow, Complex.I_sq]
  field_simp [hpi]
  ring

/-- Quasi-period formula `UpperHalfPlane.eta1` in terms of `EisensteinSeries.E2`. -/
theorem eta1_eq_E2 (τ : ℍ) :
    τ.eta1 = -(2 * π * Complex.I) ^ 2 * EisensteinSeries.E2 τ / 12 :=
  quasiPeriod_one_eq_E2 τ

/-- The quasi-period function $\eta_1 : \mathbb{H} \to \mathbb{C}$ is holomorphic. -/
theorem mdifferentiable_eta1 : MDiff eta1 := by
  have heq : eta1 =
      fun τ : ℍ ↦ (-(2 * π * Complex.I) ^ 2 / 12) * EisensteinSeries.E2 τ := by
    ext τ
    rw [eta1_eq_E2]
    ring
  rw [heq]
  exact mdifferentiable_const.mul E2_mdifferentiable

/-- The normalized quasi-periodic Weierstrass function
$\zeta_1(\tau, z) = (-2\pi i)^{-1}\bigl(\zeta_{\Lambda_\tau}(z) - \eta_1(\tau)\,z\bigr)$. -/
def zeta1 (τ : ℍ) (z : ℂ) : ℂ :=
  (-2 * π * Complex.I)⁻¹ *
    (τ.periodPair.weierstrassZeta z -
      τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ * z)

/-- Explicit definition of `UpperHalfPlane.zeta1`. -/
theorem zeta1_def (τ : ℍ) (z : ℂ) :
    τ.zeta1 z = (-2 * π * Complex.I)⁻¹ *
      (τ.periodPair.weierstrassZeta z -
        τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ * z) :=
  (rfl)

/-- Expression of `UpperHalfPlane.zeta1` in terms of `UpperHalfPlane.eta1`. -/
theorem zeta1_eq_sub_eta1 (τ : ℍ) (z : ℂ) :
    τ.zeta1 z = (-2 * π * Complex.I)⁻¹ * (τ.periodPair.weierstrassZeta z - τ.eta1 * z) :=
  (rfl)

/-- Parity of `UpperHalfPlane.zeta1`: $\zeta_1(\tau, -z) = -\zeta_1(\tau, z)$. -/
@[simp, grind =]
theorem zeta1_neg (τ : ℍ) (z : ℂ) : τ.zeta1 (-z) = -τ.zeta1 z := by
  rw [zeta1_def, zeta1_def, PeriodPair.weierstrassZeta_neg]
  ring

/-- At $z = 0$, $\zeta_1(\tau, 0) = 0$. -/
@[simp, grind =]
theorem zeta1_zero (τ : ℍ) : τ.zeta1 0 = 0 := by
  simp [zeta1_def]

/-- Periodicity of $\zeta_1(\tau, \cdot)$ under translation by $1$:
$\zeta_1(\tau, z + 1) = \zeta_1(\tau, z)$. -/
@[simp, grind =]
theorem zeta1_add_one (τ : ℍ) (z : ℂ) : τ.zeta1 (z + 1) = τ.zeta1 z := by
  rw [zeta1_def, zeta1_def]
  have hζ := τ.periodPair.weierstrassZeta_add_coe z ⟨1, τ.one_mem_lattice_periodPair⟩
  simp only at hζ
  rw [hζ]
  ring

/-- Unit quasi-periodicity of $\zeta_1(\tau, \cdot)$ under translation by $\tau$:
$\zeta_1(\tau, z + \tau) = \zeta_1(\tau, z) + 1$. -/
@[simp, grind =]
theorem zeta1_add_tau (τ : ℍ) (z : ℂ) : τ.zeta1 (z + (τ : ℂ)) = τ.zeta1 z + 1 := by
  rw [zeta1_def, zeta1_def]
  have hζ := τ.periodPair.weierstrassZeta_add_coe z ⟨τ, τ.coe_mem_lattice_periodPair⟩
  simp only at hζ
  have hleg := legendre_relation τ
  have h2piI : (-2 * (π : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [hζ]
  have halg : τ.periodPair.weierstrassZeta z +
      τ.periodPair.quasiPeriod ⟨τ, τ.coe_mem_lattice_periodPair⟩ -
      τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ * (z + (τ : ℂ)) =
      (τ.periodPair.weierstrassZeta z -
        τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ * z) +
        (-2 * π * Complex.I) := by
    linear_combination -hleg
  rw [halg, mul_add, inv_mul_cancel₀ h2piI]

/-- Complex $z$-derivative of $\zeta_1(\tau, z)$ away from the lattice:
$\zeta_1'(\tau, z) = (2\pi i)^{-1}\bigl(\wp_{\Lambda_\tau}(z) + \eta_1(\tau)\bigr)$. -/
theorem hasDerivAt_zeta1 (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    HasDerivAt τ.zeta1 ((2 * π * Complex.I)⁻¹ * (℘[τ.periodPair] z + τ.eta1)) z := by
  have hζ := τ.periodPair.hasDerivAt_weierstrassZeta hz
  have hlin := (hasDerivAt_id z).const_mul τ.eta1
  have hsub := hζ.sub hlin
  have hmul := hsub.const_mul (-2 * π * Complex.I)⁻¹
  refine hmul.congr_deriv ?_
  simp only [mul_one]
  ring

/-- Pointwise `deriv` formula for `UpperHalfPlane.zeta1` away from the lattice. -/
theorem deriv_zeta1 (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    deriv τ.zeta1 z = (2 * π * Complex.I)⁻¹ * (℘[τ.periodPair] z + τ.eta1) :=
  (hasDerivAt_zeta1 τ hz).deriv

/-- Holomorphy of $z \mapsto \zeta_1(\tau, z)$ away from $\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem differentiableOn_zeta1 (τ : ℍ) :
    DifferentiableOn ℂ τ.zeta1 τ.periodPair.latticeᶜ :=
  fun _ hz ↦ (hasDerivAt_zeta1 τ hz).differentiableAt.differentiableWithinAt

/-- Periodicity of `deriv τ.zeta1` under translation by $1$. -/
theorem deriv_zeta1_add_one (τ : ℍ) (z : ℂ) :
    deriv τ.zeta1 (z + 1) = deriv τ.zeta1 z := by
  have hcomp : (fun w ↦ τ.zeta1 (w + 1)) = τ.zeta1 := funext (zeta1_add_one τ)
  rw [← deriv_comp_add_const τ.zeta1 1 z, hcomp]

/-- Periodicity of `deriv τ.zeta1` under translation by $\tau$. -/
theorem deriv_zeta1_add_tau (τ : ℍ) (z : ℂ) :
    deriv τ.zeta1 (z + (τ : ℂ)) = deriv τ.zeta1 z := by
  have hcomp : (fun w ↦ τ.zeta1 (w + (τ : ℂ))) = fun w ↦ τ.zeta1 w + 1 :=
    funext (zeta1_add_tau τ)
  rw [← deriv_comp_add_const τ.zeta1 (τ : ℂ) z, hcomp, deriv_add_const']

end UpperHalfPlane

/-! ### Laurent Expansions and Local Remainder Bounds at $z = 0$ -/

namespace PeriodPair

private lemma exists_bound_G_mul_pow (L : PeriodPair) {r r₂ : ℝ} (hr₂_pos : 0 < r₂)
    (hr₂ : r₂ < r) (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) :
    ∃ M ≥ 0, ∀ n : ℕ, ‖L.G (2 * n + 4)‖ * r₂ ^ (2 * n + 3) ≤ M := by
  have hr₀ : 0 < r := hr₂_pos.trans hr₂
  have hs := (L.hasSum_weierstrassZeta_sub_inv hr₀ hr (z := (r₂ : ℂ))
    (by simpa [abs_of_pos hr₂_pos] using hr₂)).summable
  have ht := hs.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) 1 zero_lt_one
  refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun n ↦ ‖L.G (2 * n + 4)‖ * r₂ ^ (2 * n + 3)), le_trans zero_le_one (le_max_left _ _),
    fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact le_trans (Finset.le_sup' (f := fun n ↦ ‖L.G (2 * n + 4)‖ * r₂ ^ (2 * n + 3))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_right _ _)
  · have hlt := hN n (by omega)
    have hnn : 0 ≤ ‖L.G (2 * n + 4)‖ * r₂ ^ (2 * n + 3) := by positivity
    simp only [Real.dist_eq, norm_zero, sub_zero, norm_neg, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₂_pos, abs_of_nonneg hnn] at hlt
    exact le_trans hlt.le (le_max_left _ _)

private lemma exists_bound_G_mul_pow_le (L : PeriodPair) {r r₁ r₂ : ℝ} (hr₁_nonneg : 0 ≤ r₁)
    (hr₁_lt : r₁ < r₂) (hr₂_lt : r₂ < r) (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) :
    ∃ M ≥ 0, ∀ n j : ℕ, j ≤ 3 →
      ‖L.G (2 * n + 4)‖ * r₁ ^ (2 * n + j) ≤ (M / r₂ ^ (3 - j)) * ((r₁ / r₂) ^ 2) ^ n := by
  have hr₂_pos : 0 < r₂ := hr₁_nonneg.trans_lt hr₁_lt
  obtain ⟨M, hM0, hM⟩ := L.exists_bound_G_mul_pow hr₂_pos hr₂_lt hr
  refine ⟨M, hM0, fun n j hj ↦ ?_⟩
  have hρ0 : 0 ≤ r₁ / r₂ := div_nonneg hr₁_nonneg hr₂_pos.le
  have hρ1 : r₁ / r₂ ≤ 1 := (div_le_one hr₂_pos).mpr hr₁_lt.le
  have hρ_le : (r₁ / r₂) ^ (2 * n + j) ≤ ((r₁ / r₂) ^ 2) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hρ0 hρ1 (by omega)
  have hpow_r₂ : r₂ ^ (2 * n + 3) = r₂ ^ (2 * n + j) * r₂ ^ (3 - j) := by
    rw [← pow_add]
    congr 1
    omega
  have heq : ‖L.G (2 * n + 4)‖ * r₁ ^ (2 * n + j) =
      ((‖L.G (2 * n + 4)‖ * r₂ ^ (2 * n + 3)) / r₂ ^ (3 - j)) * (r₁ / r₂) ^ (2 * n + j) := by
    rw [div_pow, hpow_r₂]
    field_simp [hr₂_pos.ne']
  rw [heq]
  have h1 : (‖L.G (2 * n + 4)‖ * r₂ ^ (2 * n + 3)) / r₂ ^ (3 - j) ≤ M / r₂ ^ (3 - j) :=
    div_le_div_of_nonneg_right (hM n) (pow_nonneg hr₂_pos.le _)
  exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ0 _)).trans
    (mul_le_mul_of_nonneg_left hρ_le (div_nonneg hM0 (pow_nonneg hr₂_pos.le _)))

private lemma summable_nat_mul_geom {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    Summable fun n : ℕ ↦ ((n : ℝ) ^ k) * ρ ^ n := by
  have h := summable_norm_pow_mul_geometric_of_norm_lt_one k (r := ρ)
    (by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1)
  refine h.congr fun n ↦ ?_
  rw [norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg hρ0]

private lemma summable_linear_mul_geom {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (C : ℝ) :
    Summable fun n : ℕ ↦ ((2 * n + 3 : ℝ) * C) * ρ ^ n := by
  have h1 := (summable_nat_mul_geom hρ0 hρ1 1).mul_left (2 * C)
  have h0 := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (3 * C)
  refine (h1.add h0).congr fun n ↦ ?_
  simp only [pow_one]
  ring

private lemma summable_quad_mul_geom {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (C : ℝ) :
    Summable fun n : ℕ ↦ ((2 * n + 3 : ℝ) * (2 * n + 2 : ℝ) * C) * ρ ^ n := by
  have h2 := (summable_nat_mul_geom hρ0 hρ1 2).mul_left (4 * C)
  have h1 := (summable_nat_mul_geom hρ0 hρ1 1).mul_left (10 * C)
  have h0 := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (6 * C)
  refine ((h2.add h1).add h0).congr fun n ↦ ?_
  simp only [pow_one]
  ring

private lemma norm_tsum_pow_le {r₀ : ℝ} {a : ℕ → ℂ} {c : ℕ → ℝ} (hc : Summable c)
    (hbd : ∀ n : ℕ, ‖a n‖ * r₀ ^ (2 * n) ≤ c n) {k : ℕ} {f z : ℂ} (hz : ‖z‖ ≤ r₀)
    (hsum : HasSum (fun n : ℕ ↦ a n * z ^ (2 * n + k)) f) :
    ‖f‖ ≤ (∑' n : ℕ, c n) * ‖z‖ ^ k := by
  have hmaj : Summable fun n : ℕ ↦ c n * ‖z‖ ^ k := hc.mul_right (‖z‖ ^ k)
  have hterm (n : ℕ) : ‖a n * z ^ (2 * n + k)‖ ≤ c n * ‖z‖ ^ k := by
    have hpow : ‖z‖ ^ (2 * n) ≤ r₀ ^ (2 * n) := pow_le_pow_left₀ (norm_nonneg z) hz _
    calc ‖a n * z ^ (2 * n + k)‖ = ‖a n‖ * ‖z‖ ^ (2 * n) * ‖z‖ ^ k := by
          rw [norm_mul, norm_pow, pow_add]; ring
      _ ≤ ‖a n‖ * r₀ ^ (2 * n) * ‖z‖ ^ k := by gcongr
      _ ≤ c n * ‖z‖ ^ k := by gcongr; exact hbd n
  have hnorm_sum : Summable fun n : ℕ ↦ ‖a n * z ^ (2 * n + k)‖ :=
    Summable.of_norm_bounded (g := fun n ↦ c n * ‖z‖ ^ k) hmaj fun n ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hterm n
  have hle := norm_tsum_le_tsum_norm hnorm_sum
  rw [hsum.tsum_eq] at hle
  exact hle.trans ((hnorm_sum.tsum_le_tsum hterm hmaj).trans (le_of_eq tsum_mul_right))

/-- **Laurent expansion of the Weierstrass $\wp$-function** on any open disk $\lvert z \rvert < r$
avoiding nonzero lattice points:
$\wp_L(z) - \frac{1}{z^2} = \sum_{n = 0}^{\infty} (2n + 3)\,G_{2n + 4}(L)\,z^{2n + 2}$. -/
theorem hasSum_weierstrassP_sub_inv_sq (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n : ℕ ↦ ((2 * n + 3 : ℕ) : ℂ) * L.G (2 * n + 4) * z ^ (2 * n + 2))
      (℘[L] z - 1 / z ^ 2) := by
  by_cases hz0 : z = 0
  · subst hz0; simp [hasSum_zero]
  set r₁ : ℝ := (‖z‖ + r) / 2 with hr₁_def
  set r₂ : ℝ := (r₁ + r) / 2 with hr₂_def
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hr₁_pos : 0 < r₁ := by linarith [hr₁_def]
  have hr₁_lt : r₁ < r₂ := by linarith [hz, hr₁_def, hr₂_def]
  have hr₂_lt : r₂ < r := by linarith [hz, hr₁_def, hr₂_def]
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁_lt
  have hz_r₁ : z ∈ Metric.ball (0 : ℂ) r₁ := by
    simpa [Metric.mem_ball, dist_zero_right] using (by linarith [hr₁_def] : ‖z‖ < r₁)
  obtain ⟨M, -, hM⟩ := L.exists_bound_G_mul_pow_le hr₁_pos.le hr₁_lt hr₂_lt hr
  set ρ : ℝ := r₁ / r₂
  have hρ2_0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρ2_1 : ρ ^ 2 < 1 := by
    have hρ0 : 0 ≤ ρ := div_nonneg hr₁_pos.le hr₂_pos.le
    have hρ1 : ρ < 1 := (div_lt_one hr₂_pos).mpr hr₁_lt
    nlinarith
  let F : ℕ → ℂ → ℂ := fun n w ↦ -(L.G (2 * n + 4) * w ^ (2 * n + 3))
  let F' : ℕ → ℂ → ℂ := fun n w ↦ -(((2 * n + 3 : ℕ) : ℂ) * L.G (2 * n + 4) * w ^ (2 * n + 2))
  have hF_deriv : ∀ N : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r₁,
      HasDerivAt (fun x ↦ ∑ n ∈ Finset.range N, F n x) (∑ n ∈ Finset.range N, F' n w) w := by
    intro N w _
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    refine ((hasDerivAt_pow (2 * n + 3) w).const_mul (L.G (2 * n + 4))).neg.congr_deriv ?_
    simp only [F', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      show 2 * n + 3 - 1 = 2 * n + 2 by omega]
    ring
  have hF'_sum : Summable fun n : ℕ ↦ ((2 * n + 3 : ℝ) * (M / r₂ ^ (3 - 2))) * (ρ ^ 2) ^ n :=
    summable_linear_mul_geom hρ2_0 hρ2_1 (M / r₂ ^ (3 - 2))
  have hbd (n : ℕ) {w : ℂ} (hw : ‖w‖ < r₁) :
      ‖F' n w‖ ≤ ((2 * n + 3 : ℝ) * (M / r₂ ^ (3 - 2))) * (ρ ^ 2) ^ n := by
    have hpow : ‖w‖ ^ (2 * n + 2) ≤ r₁ ^ (2 * n + 2) := pow_le_pow_left₀ (norm_nonneg w) hw.le _
    calc ‖F' n w‖ = (2 * n + 3 : ℝ) * (‖L.G (2 * n + 4)‖ * ‖w‖ ^ (2 * n + 2)) := by
          simp only [F', norm_neg, norm_mul, norm_pow, Complex.norm_natCast]
          push_cast; ring
      _ ≤ (2 * n + 3 : ℝ) * (‖L.G (2 * n + 4)‖ * r₁ ^ (2 * n + 2)) := by gcongr
      _ ≤ (2 * n + 3 : ℝ) * ((M / r₂ ^ (3 - 2)) * (ρ ^ 2) ^ n) :=
          mul_le_mul_of_nonneg_left (hM n 2 (by omega)) (by positivity)
      _ = ((2 * n + 3 : ℝ) * (M / r₂ ^ (3 - 2))) * (ρ ^ 2) ^ n := by ring
  have hF'_unif : TendstoUniformlyOn (fun N w ↦ ∑ n ∈ Finset.range N, F' n w)
      (fun w ↦ ∑' n : ℕ, F' n w) atTop (Metric.ball (0 : ℂ) r₁) :=
    tendstoUniformlyOn_tsum_nat hF'_sum fun n w hw ↦
      hbd n (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hF_pt : ∀ w ∈ Metric.ball (0 : ℂ) r₁,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, F n w) atTop (𝓝 (L.weierstrassZeta w - 1 / w)) := by
    intro w hw
    have hwr : ‖w‖ < r := by
      have hwr₁ : ‖w‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hw
      linarith [hr₁_def]
    exact (L.hasSum_weierstrassZeta_sub_inv hr0 hr hwr).tendsto_sum_nat
  have hderiv := hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hF'_unif
    (Eventually.of_forall hF_deriv) hF_pt hz_r₁
  have hz_notMem : z ∉ L.lattice := fun h ↦ by linarith [hr ⟨z, h⟩ hz0]
  have hLHS : HasDerivAt (fun w ↦ L.weierstrassZeta w - 1 / w) (-℘[L] z + 1 / z ^ 2) z := by
    have hd := (L.hasDerivAt_weierstrassZeta hz_notMem).sub
      (by simpa only [one_div] using hasDerivAt_inv hz0)
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp [one_div])
      |>.congr_deriv ?_
    ring
  have hsum_F' : HasSum (fun n : ℕ ↦ F' n z) (∑' n : ℕ, F' n z) :=
    (hF'_sum.of_norm_bounded fun n ↦
      hbd n (by simpa [Metric.mem_ball, dist_zero_right] using hz_r₁)).hasSum
  rw [← hLHS.unique hderiv] at hsum_F'
  convert hsum_F'.neg using 1
  · ext n; simp [F']
  · ring

/-- **Laurent expansion of the derivative $\wp'$ of the Weierstrass $\wp$-function** on any open
disk $\lvert z \rvert < r$ avoiding nonzero lattice points:
$\wp'_L(z) + \frac{2}{z^3} = \sum_{n = 0}^{\infty} (2n + 3)(2n + 2)\,G_{2n + 4}(L)\,z^{2n + 1}$. -/
theorem hasSum_derivWeierstrassP_add_two_div_cube (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n : ℕ ↦ ((2 * n + 3 : ℕ) : ℂ) * ((2 * n + 2 : ℕ) : ℂ) * L.G (2 * n + 4) *
        z ^ (2 * n + 1))
      (℘'[L] z + 2 / z ^ 3) := by
  by_cases hz0 : z = 0
  · subst hz0; simp [hasSum_zero]
  set r₁ : ℝ := (‖z‖ + r) / 2 with hr₁_def
  set r₂ : ℝ := (r₁ + r) / 2 with hr₂_def
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hr₁_pos : 0 < r₁ := by linarith [hr₁_def]
  have hr₁_lt : r₁ < r₂ := by linarith [hz, hr₁_def, hr₂_def]
  have hr₂_lt : r₂ < r := by linarith [hz, hr₁_def, hr₂_def]
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁_lt
  have hz_r₁ : z ∈ Metric.ball (0 : ℂ) r₁ := by
    simpa [Metric.mem_ball, dist_zero_right] using (by linarith [hr₁_def] : ‖z‖ < r₁)
  obtain ⟨M, -, hM⟩ := L.exists_bound_G_mul_pow_le hr₁_pos.le hr₁_lt hr₂_lt hr
  set ρ : ℝ := r₁ / r₂
  have hρ2_0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρ2_1 : ρ ^ 2 < 1 := by
    have hρ0 : 0 ≤ ρ := div_nonneg hr₁_pos.le hr₂_pos.le
    have hρ1 : ρ < 1 := (div_lt_one hr₂_pos).mpr hr₁_lt
    nlinarith
  let Gseq : ℕ → ℂ → ℂ := fun n w ↦ ((2 * n + 3 : ℕ) : ℂ) * L.G (2 * n + 4) * w ^ (2 * n + 2)
  let G' : ℕ → ℂ → ℂ := fun n w ↦
    ((2 * n + 3 : ℕ) : ℂ) * ((2 * n + 2 : ℕ) : ℂ) * L.G (2 * n + 4) * w ^ (2 * n + 1)
  have hG_deriv : ∀ N : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r₁,
      HasDerivAt (fun x ↦ ∑ n ∈ Finset.range N, Gseq n x) (∑ n ∈ Finset.range N, G' n w) w := by
    intro N w _
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    refine ((hasDerivAt_pow (2 * n + 2) w).const_mul
      (((2 * n + 3 : ℕ) : ℂ) * L.G (2 * n + 4))).congr_deriv ?_
    simp only [G', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      show 2 * n + 2 - 1 = 2 * n + 1 by omega]
    ring
  have hG'_sum : Summable fun n : ℕ ↦
      ((2 * n + 3 : ℝ) * (2 * n + 2 : ℝ) * (M / r₂ ^ (3 - 1))) * (ρ ^ 2) ^ n :=
    summable_quad_mul_geom hρ2_0 hρ2_1 (M / r₂ ^ (3 - 1))
  have hbd (n : ℕ) {w : ℂ} (hw : ‖w‖ < r₁) :
      ‖G' n w‖ ≤ ((2 * n + 3 : ℝ) * (2 * n + 2 : ℝ) * (M / r₂ ^ (3 - 1))) * (ρ ^ 2) ^ n := by
    have hpow : ‖w‖ ^ (2 * n + 1) ≤ r₁ ^ (2 * n + 1) := pow_le_pow_left₀ (norm_nonneg w) hw.le _
    calc ‖G' n w‖ = (2 * n + 3 : ℝ) * (2 * n + 2 : ℝ) *
            (‖L.G (2 * n + 4)‖ * ‖w‖ ^ (2 * n + 1)) := by
          simp only [G', norm_mul, norm_pow, Complex.norm_natCast]
          push_cast; ring
      _ ≤ (2 * n + 3 : ℝ) * (2 * n + 2 : ℝ) * (‖L.G (2 * n + 4)‖ * r₁ ^ (2 * n + 1)) := by gcongr
      _ ≤ (2 * n + 3 : ℝ) * (2 * n + 2 : ℝ) * ((M / r₂ ^ (3 - 1)) * (ρ ^ 2) ^ n) :=
          mul_le_mul_of_nonneg_left (hM n 1 (by omega)) (by positivity)
      _ = ((2 * n + 3 : ℝ) * (2 * n + 2 : ℝ) * (M / r₂ ^ (3 - 1))) * (ρ ^ 2) ^ n := by ring
  have hG'_unif : TendstoUniformlyOn (fun N w ↦ ∑ n ∈ Finset.range N, G' n w)
      (fun w ↦ ∑' n : ℕ, G' n w) atTop (Metric.ball (0 : ℂ) r₁) :=
    tendstoUniformlyOn_tsum_nat hG'_sum fun n w hw ↦
      hbd n (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hG_pt : ∀ w ∈ Metric.ball (0 : ℂ) r₁,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, Gseq n w) atTop (𝓝 (℘[L] w - 1 / w ^ 2)) := by
    intro w hw
    have hwr : ‖w‖ < r := by
      have hwr₁ : ‖w‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hw
      linarith [hr₁_def]
    exact (L.hasSum_weierstrassP_sub_inv_sq hr0 hr hwr).tendsto_sum_nat
  have hderiv := hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hG'_unif
    (Eventually.of_forall hG_deriv) hG_pt hz_r₁
  have hz_notMem : z ∉ L.lattice := fun h ↦ by linarith [hr ⟨z, h⟩ hz0]
  have hLHS : HasDerivAt (fun w ↦ ℘[L] w - 1 / w ^ 2) (℘'[L] z + 2 / z ^ 3) z := by
    have h℘ : HasDerivAt ℘[L] (℘'[L] z) z := by
      rw [← L.deriv_weierstrassP]
      exact (L.differentiableOn_weierstrassP.differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hz_notMem)).hasDerivAt
    have hinv : HasDerivAt (fun w : ℂ ↦ 1 / w ^ 2) (-2 / z ^ 3) z := by
      have hd := (hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz0)
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp [one_div])
        |>.congr_deriv ?_
      field_simp [hz0]; ring
    have hsub := h℘.sub hinv
    refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ rfl) |>.congr_deriv ?_
    ring
  have hsum_G' : HasSum (fun n : ℕ ↦ G' n z) (∑' n : ℕ, G' n z) :=
    (hG'_sum.of_norm_bounded fun n ↦
      hbd n (by simpa [Metric.mem_ball, dist_zero_right] using hz_r₁)).hasSum
  simpa only [G'] using (hLHS.unique hderiv).symm ▸ hsum_G'

private lemma exists_bound_G_geom (L : PeriodPair) {r r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) :
    ∃ r₂ M : ℝ, 0 < r₂ ∧ 0 ≤ M ∧ 0 ≤ (r₀ / r₂) ^ 2 ∧ (r₀ / r₂) ^ 2 < 1 ∧
      ∀ n : ℕ, ‖L.G (2 * n + 4)‖ * r₀ ^ (2 * n) ≤ (M / r₂ ^ 3) * ((r₀ / r₂) ^ 2) ^ n := by
  set r₂ : ℝ := (r₀ + r) / 2 with hr₂_def
  have hr₀_lt : r₀ < r₂ := by linarith [hr₂_def]
  have hr₂_lt : r₂ < r := by linarith [hr₂_def]
  have hr₂_pos : 0 < r₂ := hr₀.trans hr₀_lt
  obtain ⟨M, hM0, hM⟩ := L.exists_bound_G_mul_pow_le hr₀.le hr₀_lt hr₂_lt hr
  set ρ : ℝ := r₀ / r₂
  have hρ2_0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρ2_1 : ρ ^ 2 < 1 := by
    have hρ0 : 0 ≤ ρ := div_nonneg hr₀.le hr₂_pos.le
    have hρ1 : ρ < 1 := (div_lt_one hr₂_pos).mpr hr₀_lt
    nlinarith
  exact ⟨r₂, M, hr₂_pos, hM0, hρ2_0, hρ2_1, fun n ↦ by simpa using hM n 0 (by omega)⟩

/-- Local Laurent remainder bound for $\zeta_L$ at $z = 0$: on any disk
$\lvert z \rvert \le r_0 < r$ with $r \le \lvert \omega \rvert$ for $\omega \in L \setminus \{0\}$,
$\lVert \zeta_L(z) - 1 / z \rVert \le C \lVert z \rVert^3$. -/
theorem norm_weierstrassZeta_sub_inv_le (L : PeriodPair) {r r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀r : r₀ < r) (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) :
    ∃ C ≥ 0, ∀ z : ℂ, ‖z‖ ≤ r₀ →
      ‖L.weierstrassZeta z - 1 / z‖ ≤ C * ‖z‖ ^ 3 := by
  obtain ⟨r₂, M, hr₂_pos, hM0, hρ2_0, hρ2_1, hM⟩ := L.exists_bound_G_geom hr₀ hr₀r hr
  let c : ℕ → ℝ := fun n ↦ (M / r₂ ^ 3) * ((r₀ / r₂) ^ 2) ^ n
  have hc : Summable c := (summable_geometric_of_lt_one hρ2_0 hρ2_1).mul_left (M / r₂ ^ 3)
  refine ⟨∑' n : ℕ, c n, tsum_nonneg fun n ↦ mul_nonneg (div_nonneg hM0 (pow_nonneg hr₂_pos.le 3))
    (pow_nonneg hρ2_0 n), fun z hz ↦ norm_tsum_pow_le (a := fun n ↦ -L.G (2 * n + 4))
    hc (fun n ↦ by simpa only [norm_neg] using hM n) hz ?_⟩
  convert L.hasSum_weierstrassZeta_sub_inv (hr₀.trans hr₀r) hr (hz.trans_lt hr₀r) using 1
  ext n; ring

/-- Local Laurent remainder bound for $\wp_L$ at $z = 0$: on any disk $\lvert z \rvert \le r_0 < r$
with $r \le \lvert \omega \rvert$ for $\omega \in L \setminus \{0\}$,
$\lVert \wp_L(z) - 1 / z^2 \rVert \le C \lVert z \rVert^2$. -/
theorem norm_weierstrassP_sub_inv_sq_le (L : PeriodPair) {r r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀r : r₀ < r) (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) :
    ∃ C ≥ 0, ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖℘[L] z - 1 / z ^ 2‖ ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨r₂, M, hr₂_pos, hM0, hρ2_0, hρ2_1, hM⟩ := L.exists_bound_G_geom hr₀ hr₀r hr
  let c : ℕ → ℝ := fun n ↦ ((2 * n + 3 : ℝ) * (M / r₂ ^ 3)) * ((r₀ / r₂) ^ 2) ^ n
  have hc : Summable c := summable_linear_mul_geom hρ2_0 hρ2_1 (M / r₂ ^ 3)
  refine ⟨∑' n : ℕ, c n, tsum_nonneg fun n ↦ mul_nonneg (mul_nonneg (by positivity)
    (div_nonneg hM0 (pow_nonneg hr₂_pos.le 3))) (pow_nonneg hρ2_0 n),
    fun z hz ↦ norm_tsum_pow_le hc (fun n ↦ ?_) hz
    (L.hasSum_weierstrassP_sub_inv_sq (hr₀.trans hr₀r) hr (hz.trans_lt hr₀r))⟩
  have h := mul_le_mul_of_nonneg_left (hM n) (by positivity : 0 ≤ (2 * n + 3 : ℝ))
  simp only [norm_mul, Complex.norm_natCast] at h ⊢
  push_cast
  rw [mul_assoc]
  exact h.trans_eq (by dsimp [c]; ring)

/-- Local Laurent remainder bound for $\wp'_L$ at $z = 0$: on any disk $\lvert z \rvert \le r_0 < r$
with $r \le \lvert \omega \rvert$ for $\omega \in L \setminus \{0\}$,
$\lVert \wp'_L(z) + 2 / z^3 \rVert \le C \lVert z \rVert$. -/
theorem norm_derivWeierstrassP_add_two_div_cube_le (L : PeriodPair) {r r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀r : r₀ < r) (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) :
    ∃ C ≥ 0, ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖℘'[L] z + 2 / z ^ 3‖ ≤ C * ‖z‖ := by
  obtain ⟨r₂, M, hr₂_pos, hM0, hρ2_0, hρ2_1, hM⟩ := L.exists_bound_G_geom hr₀ hr₀r hr
  let c : ℕ → ℝ := fun n ↦ ((2 * n + 3 : ℝ) * (2 * n + 2 : ℝ) * (M / r₂ ^ 3)) * ((r₀ / r₂) ^ 2) ^ n
  have hc : Summable c := summable_quad_mul_geom hρ2_0 hρ2_1 (M / r₂ ^ 3)
  refine ⟨∑' n : ℕ, c n, tsum_nonneg fun n ↦ mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (by positivity)) (div_nonneg hM0 (pow_nonneg hr₂_pos.le 3))) (pow_nonneg hρ2_0 n),
    fun z hz ↦ ?_⟩
  simpa only [pow_one] using norm_tsum_pow_le (k := 1) hc (fun n ↦ by
    have h := mul_le_mul_of_nonneg_left (hM n)
      (by positivity : 0 ≤ (2 * n + 3 : ℝ) * (2 * n + 2 : ℝ))
    simp only [norm_mul, Complex.norm_natCast] at h ⊢
    push_cast
    rw [mul_assoc _ _ (r₀ ^ (2 * n))]
    exact h.trans_eq (by dsimp [c]; ring)) hz
    (L.hasSum_derivWeierstrassP_add_two_div_cube (hr₀.trans hr₀r) hr (hz.trans_lt hr₀r))

end PeriodPair

namespace UpperHalfPlane

/-- Laurent expansion of $\zeta_1(\tau, z)$ on any open disk $\lvert z \rvert < r$ avoiding nonzero
lattice points:
$\zeta_1(\tau, z) - (-2\pi i)^{-1}\bigl(z^{-1} - \eta_1(\tau)\,z\bigr)
  = -(-2\pi i)^{-1} \sum_{n=0}^\infty G_{2n+4}(\Lambda_\tau)\,z^{2n+3}$. -/
theorem hasSum_zeta1_sub_inv (τ : ℍ) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : τ.periodPair.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n : ℕ ↦ -((-2 * π * Complex.I)⁻¹ * (τ.periodPair.G (2 * n + 4) * z ^ (2 * n + 3))))
      (τ.zeta1 z - (-2 * π * Complex.I)⁻¹ * (1 / z - τ.eta1 * z)) := by
  have h := (τ.periodPair.hasSum_weierstrassZeta_sub_inv hr0 hr hz).mul_left (-2 * π * Complex.I)⁻¹
  convert h using 1
  · ext n; ring
  · rw [zeta1_eq_sub_eta1]
    ring

/-- Local Laurent remainder bound for $\zeta_1(\tau, \cdot)$ at $z = 0$: on any disk
$\lvert z \rvert \le r_0 < r$ with $r \le \lvert \omega \rvert$ for $\omega \in \Lambda_\tau
\setminus \{0\}$, $\lVert \zeta_1(\tau, z) - (-2\pi i)^{-1}(z^{-1} - \eta_1(\tau)\,z) \rVert
\le C \lVert z \rVert^3$. -/
theorem norm_zeta1_sub_inv_le (τ : ℍ) {r r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hr : ∀ l : τ.periodPair.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) :
    ∃ C ≥ 0, ∀ z : ℂ, ‖z‖ ≤ r₀ →
      ‖τ.zeta1 z - (-2 * π * Complex.I)⁻¹ * (1 / z - τ.eta1 * z)‖ ≤ C * ‖z‖ ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := τ.periodPair.norm_weierstrassZeta_sub_inv_le hr₀ hr₀r hr
  refine ⟨(2 * π)⁻¹ * C, by positivity, fun z hz ↦ ?_⟩
  have heq : τ.zeta1 z - (-2 * π * Complex.I)⁻¹ * (1 / z - τ.eta1 * z) =
      (-2 * π * Complex.I)⁻¹ * (τ.periodPair.weierstrassZeta z - 1 / z) := by
    rw [zeta1_eq_sub_eta1]
    ring
  rw [heq, norm_mul, norm_inv]
  have hnorm : ‖(-2 * (π : ℂ) * Complex.I)‖⁻¹ = (2 * π)⁻¹ := by
    simp [abs_of_pos Real.pi_pos]
  rw [hnorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC z hz) (by positivity)

end UpperHalfPlane

end
