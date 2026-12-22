module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Dedekind-Eta Modular Inversion and Stolz-Angle $q$-Pochhammer Asymptotics

This module establishes the exact Dedekind-eta modular inversion identity for
$(e^{-z}; e^{-z})_\infty^{-1}$ on the right half-plane $\mathrm{Re}\,z > 0$ using the canonical
infinite $q$-Pochhammer symbol `TauCeti.qPochhammerInf`, together with its Stolz-angle complex
asymptotics as $z \to 0$ inside any sector $|\mathrm{Im}\,z| \le \Delta\,\mathrm{Re}\,z$
($\Delta > 0$) and real-axis specializations as $y \to 0^+$.

## Main declarations

* `QSeries.qPochhammerInf_ofReal`: real-to-complex compatibility
  `((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)` for
  $|q| < 1$.
* `QSeries.inv_qPochhammerInf_cexp_neg_eq`: exact Dedekind-eta modular inversion identity
  $(e^{-z}; e^{-z})_\infty^{-1} = (z / (2\pi))^{1/2} e^{\pi^2 / (6z) - z/24}
  (e^{-4\pi^2 / z}; e^{-4\pi^2 / z})_\infty^{-1}$ on $\mathrm{Re}\,z > 0$.
* `QSeries.neBot_nhdsWithin_stolz`: nontriviality (`NeBot`) of the Stolz-angle filter
  $\mathcal{N}_{S_\Delta}(0)$ for $\Delta > 0$.
* `QSeries.isEquivalent_inv_qPochhammerInf_cexp_neg_mul_stolz`,
  `QSeries.isEquivalent_qPochhammerInf_cexp_neg_mul_stolz`,
  `QSeries.isEquivalent_qPochhammerInf_neg_cexp_neg_mul_stolz`: scaled Stolz-angle asymptotics for
  $(e^{-cz}; e^{-cz})_\infty^{-1}$, $(e^{-cz}; e^{-cz})_\infty$, and $(-e^{-cz}; e^{-cz})_\infty$
  ($c > 0$, $\Delta > 0$).
* `QSeries.isEquivalent_inv_qPochhammerInf_cexp_neg_stolz`,
  `QSeries.isEquivalent_qPochhammerInf_cexp_neg_stolz`,
  `QSeries.isEquivalent_qPochhammerInf_neg_cexp_neg_stolz`: $c = 1$ Stolz-angle convenience forms.
* `QSeries.isEquivalent_inv_qPochhammerInf_exp_neg`,
  `QSeries.isEquivalent_qPochhammerInf_neg_exp_neg`: real-axis $y \to 0^+$ asymptotics for
  $(e^{-y}; e^{-y})_\infty^{-1}$ and $(-e^{-y}; e^{-y})_\infty$.
* `QSeries.qPochhammerInf_neg_half_ne_zero`: concrete nonvanishing witness
  $(-1/2; 1/2)_\infty \ne 0$ over $\mathbb{R}$.
-/

@[expose] public section

namespace QSeries

open Asymptotics Complex Filter
open scoped ModularForm Real Topology

section DedekindEtaAsymptotics

/-- Compatibility of `TauCeti.qPochhammerInf` with the coercion `ℝ → ℂ` for `|q| < 1`. -/
theorem qPochhammerInf_ofReal (a : ℝ) {q : ℝ} (hq : |q| < 1) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  have hqR : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs] using hq
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hq
  have h1 : Tendsto (fun m : ℕ ↦ ((TauCeti.qPochhammer a q m : ℝ) : ℂ)) atTop
      (𝓝 ((TauCeti.qPochhammerInf a q : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hqR a)
  have h2 : Tendsto (fun m : ℕ ↦ ((TauCeti.qPochhammer a q m : ℝ) : ℂ)) atTop
      (𝓝 (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ))) :=
    (TauCeti.tendsto_qPochhammer hqC (a : ℂ)).congr fun m ↦
      (TauCeti.map_qPochhammer Complex.ofRealHom a q m).symm
  exact tendsto_nhds_unique h1 h2

private lemma norm_cexp_neg_lt_one {w : ℂ} (hw : 0 < w.re) : ‖cexp (-w)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]; simpa using hw

private lemma re_div_pos_of_re_pos {w : ℂ} (hw : 0 < w.re) {a : ℝ} (ha : 0 < a) :
    0 < ((a : ℂ) / w).re := by
  rw [div_eq_mul_inv, re_ofReal_mul, Complex.inv_re]
  exact mul_pos ha (div_pos hw (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hw))

private lemma qPochhammerInf_self_eq_tprod_succ {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  rw [TauCeti.qPochhammerInf_def,
    tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1))
      (by simpa [pow_succ] using TauCeti.multipliable_one_sub_pow_mul hq q)]
  simp only [zero_add, pow_one]
  exact congrArg ((1 - q) * ·) (tprod_congr fun n ↦ by ring)

/-- **Dedekind-eta modular inversion identity** for $(e^{-z}; e^{-z})_\infty^{-1}$ on the right
half-plane $\mathrm{Re}\,z > 0$. -/
theorem inv_qPochhammerInf_cexp_neg_eq {z : ℂ} (hz : 0 < z.re) :
    (TauCeti.qPochhammerInf (Complex.exp (-z)) (Complex.exp (-z)))⁻¹ =
      (z / (2 * Real.pi)) ^ ((1 : ℂ) / 2) *
        Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24) *
        (TauCeti.qPochhammerInf (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z))
          (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z)))⁻¹ := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let τ : ℂ := I * z / (2 * π)
  have hτ : 0 < τ.im := by
    have hmul : (I * z / (2 * π : ℂ)).im = z.re / (2 * π) := by
      rw [div_eq_mul_inv, mul_comm (I * z), ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        ← Complex.ofReal_inv, im_ofReal_mul]
      simp [mul_comm, div_eq_mul_inv]
    simpa [τ, hmul] using div_pos hz (mul_pos two_pos Real.pi_pos)
  have h2pi_τ : 2 * π * I * τ = -z := by
    simp only [τ]; field_simp [hpi]; rw [I_sq]
  have h2pi_inv : 2 * π * I * (-1 / τ) = -4 * π ^ 2 / z := by
    have hinv : -1 / τ = 2 * π * I / z := by
      simp only [τ]; field_simp [hpi, I_ne_zero, hz0]; rw [I_sq]
    rw [hinv, show 2 * π * I * (2 * π * I / z) = 4 * π ^ 2 * I ^ 2 / z by ring, I_sq]; ring
  have hq1 : ‖cexp (-z)‖ < 1 := norm_cexp_neg_lt_one hz
  have hq2 : ‖cexp (-4 * (π : ℂ) ^ 2 / z)‖ < 1 := by
    rw [show (-4 * (π : ℂ) ^ 2 / z) = -(((4 * π ^ 2 : ℝ) : ℂ) / z) by push_cast; ring]
    exact norm_cexp_neg_lt_one (re_div_pos_of_re_pos hz (by positivity))
  have hη_τ : η τ = cexp (-z / 24) * TauCeti.qPochhammerInf (cexp (-z)) (cexp (-z)) := by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, h2pi_τ, ← qPochhammerInf_self_eq_tprod_succ hq1]
  have hη_inv : η (-1 / τ) = cexp (-π ^ 2 / (6 * z)) *
      TauCeti.qPochhammerInf (cexp (-4 * π ^ 2 / z)) (cexp (-4 * π ^ 2 / z)) := by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, h2pi_inv,
      ← qPochhammerInf_self_eq_tprod_succ hq2]
    congr 2; ring
  have hsqrt : Complex.sqrt τ = Complex.sqrt I * (z / (2 * π)) ^ ((1 : ℂ) / 2) := by
    have hre : 0 < (z / (2 * π : ℂ)).re := by
      rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        ← Complex.ofReal_inv, re_ofReal_mul]
      exact mul_pos (inv_pos.mpr (mul_pos two_pos Real.pi_pos)) hz
    have harg : I.arg + (z / (2 * π : ℂ)).arg ∈ Set.Ioc (-π) π := by
      have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
      rw [Complex.arg_I]; exact ⟨by linarith, by linarith⟩
    rw [Complex.sqrt, Complex.sqrt, show (2⁻¹ : ℂ) = (1 : ℂ) / 2 by norm_num,
      show τ = I * (z / (2 * π)) by simp only [τ]; ring]
    exact Complex.mul_cpow harg _
  have hS := _root_.ModularForm.eta_comp_eq_csqrt_I_inv hτ
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hS
  have hsqrtI_ne : Complex.sqrt I ≠ 0 := by
    rw [Complex.sqrt, Ne, Complex.cpow_eq_zero_iff]; rintro ⟨hI, -⟩; exact I_ne_zero hI
  simp only [hsqrt, ← mul_assoc, inv_mul_cancel₀ hsqrtI_ne, one_mul, hη_τ, hη_inv] at hS
  have hp2 : TauCeti.qPochhammerInf (cexp (-4 * π ^ 2 / z)) (cexp (-4 * π ^ 2 / z)) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  rw [show cexp (π ^ 2 / (6 * z) - z / 24) = cexp (-z / 24) * (cexp (-π ^ 2 / (6 * z)))⁻¹ by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring]
  apply inv_eq_of_mul_eq_one_right
  calc TauCeti.qPochhammerInf (cexp (-z)) (cexp (-z)) *
        ((z / (2 * π)) ^ ((1 : ℂ) / 2) * (cexp (-z / 24) * (cexp (-π ^ 2 / (6 * z)))⁻¹) *
          (TauCeti.qPochhammerInf (cexp (-4 * π ^ 2 / z)) (cexp (-4 * π ^ 2 / z)))⁻¹)
      = ((z / (2 * π)) ^ ((1 : ℂ) / 2) * cexp (-z / 24) *
          TauCeti.qPochhammerInf (cexp (-z)) (cexp (-z))) *
        (cexp (-π ^ 2 / (6 * z)))⁻¹ *
        (TauCeti.qPochhammerInf (cexp (-4 * π ^ 2 / z)) (cexp (-4 * π ^ 2 / z)))⁻¹ := by ring
    _ = (cexp (-π ^ 2 / (6 * z)) *
          TauCeti.qPochhammerInf (cexp (-4 * π ^ 2 / z)) (cexp (-4 * π ^ 2 / z))) *
        (cexp (-π ^ 2 / (6 * z)))⁻¹ *
        (TauCeti.qPochhammerInf (cexp (-4 * π ^ 2 / z)) (cexp (-4 * π ^ 2 / z)))⁻¹ := by rw [← hS]
    _ = 1 := by
        rw [mul_comm (cexp _) (TauCeti.qPochhammerInf _ _),
          mul_assoc (TauCeti.qPochhammerInf _ _),
          mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one, mul_inv_cancel₀ hp2]

private lemma tendsto_ofReal_nhds_stolz {Δ : ℝ} (hΔ : 0 < Δ) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0)
      (𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨ht, by simp [mul_nonneg hΔ.le ht.le]⟩

/-- The Stolz-angle filter $\mathcal{N}_{S_\Delta}(0)$ is nontrivial (`NeBot`) for $\Delta > 0$. -/
theorem neBot_nhdsWithin_stolz {Δ : ℝ} (hΔ : 0 < Δ) :
    (𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0).NeBot :=
  (tendsto_ofReal_nhds_stolz hΔ).neBot

private lemma tendsto_cexp_neg_inv_stolz {Δ c K : ℝ} (hΔ : 0 < Δ) (hc : 0 < c) (hK : 0 < K) :
    Tendsto (fun z : ℂ ↦ Complex.exp (-K / ((c : ℂ) * z)))
      (𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set C : ℝ := K / (c * (1 + Δ ^ 2))
  have hC : 0 < C := div_pos hK (mul_pos hc (by positivity))
  have hnorm0 : Tendsto (fun z : ℂ ↦ ‖z‖)
      (𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0) (𝓝 0) := by
    simpa using ((continuous_norm (E := ℂ)).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hnorm_tend : Tendsto (fun z : ℂ ↦ ‖z‖)
      (𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnorm0 ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hz
  have hbound : Tendsto (fun z : ℂ ↦ Real.exp (-C * ‖z‖⁻¹))
      (𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0) (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp ((tendsto_inv_nhdsGT_zero.comp hnorm_tend).const_mul_atTop_of_neg
      (neg_neg_of_pos hC))).congr fun _ ↦ rfl
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz_re : 0 < z.re := hz.1
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_re
  have hns : Complex.normSq z ≤ (1 + Δ ^ 2) * z.re ^ 2 := by
    rw [Complex.normSq_apply]
    have him2 : z.im ^ 2 ≤ (Δ * z.re) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (mul_nonneg hΔ.le hz_re.le)]; exact hz.2)
    nlinarith
  have hre : (-K / ((c : ℂ) * z)).re = -(K / c) * (z.re / Complex.normSq z) := by
    rw [div_eq_mul_inv, mul_inv, neg_mul, neg_re, ← Complex.ofReal_inv, ← mul_assoc,
      ← Complex.ofReal_mul, mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.inv_re]
    ring
  rw [Complex.norm_exp, hre, Real.exp_le_exp]
  have hle1 : 1 / ((1 + Δ ^ 2) * z.re) ≤ z.re / Complex.normSq z := by
    rw [div_le_div_iff₀ (mul_pos (by positivity) hz_re) (Complex.normSq_pos.mpr hz0)]; nlinarith
  have hle2 : ‖z‖⁻¹ ≤ z.re⁻¹ := inv_anti₀ hz_re (Complex.re_le_norm z)
  calc -(K / c) * (z.re / Complex.normSq z)
      ≤ -(K / c) * (1 / ((1 + Δ ^ 2) * z.re)) :=
        mul_le_mul_of_nonpos_left hle1 (neg_nonpos.mpr (div_nonneg hK.le hc.le))
    _ = -C * z.re⁻¹ := by simp only [C]; field_simp [hc.ne', hz_re.ne']
    _ ≤ -C * ‖z‖⁻¹ := mul_le_mul_of_nonpos_left hle2 (neg_nonpos.mpr hC.le)

private lemma tendsto_qPochhammerInf_self_one {α : Type*} {l : Filter α} {q : α → ℂ}
    (hq : Tendsto q l (𝓝 0)) :
    Tendsto (fun x ↦ TauCeti.qPochhammerInf (q x) (q x)) l (𝓝 1) := by
  have h1 : Tendsto (fun x ↦ 1 - q x) l (𝓝 1) := by simpa using tendsto_const_nhds.sub hq
  have h2 : Tendsto (fun x ↦ ∏' n : ℕ, (1 - q x ^ (n + 1) * q x)) l (𝓝 1) :=
    TauCeti.tendsto_tprod_one_sub_pow_mul hq (by simpa using hq.mul hq)
  simpa only [TauCeti.qPochhammerInf_def, mul_one] using h1.mul h2

/-- **Stolz-angle asymptotics** for $(e^{-cz}; e^{-cz})_\infty^{-1}$ as $z \to 0$ inside any Stolz
angle $|\mathrm{Im}\,z| \le \Delta\,\mathrm{Re}\,z$ ($\Delta > 0$, $c > 0$). -/
theorem isEquivalent_inv_qPochhammerInf_cexp_neg_mul_stolz {Δ c : ℝ} (hΔ : 0 < Δ) (hc : 0 < c) :
    (fun z : ℂ ↦
      (TauCeti.qPochhammerInf (Complex.exp (-(c : ℂ) * z)) (Complex.exp (-(c : ℂ) * z)))⁻¹)
    ~[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0]
    (fun z : ℂ ↦
      ((c : ℂ) * z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) *
        Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (c : ℂ) * z))) := by
  let l := 𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] (0 : ℂ)
  let q₂ : ℂ → ℂ := fun z ↦ Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / ((c : ℂ) * z))
  let φ : ℂ → ℂ := fun z ↦
    Complex.exp (-((c : ℂ) * z) / 24) * (TauCeti.qPochhammerInf (q₂ z) (q₂ z))⁻¹
  have hq2 : Tendsto q₂ l (𝓝 0) := by
    simpa [q₂, show (-4 * (Real.pi : ℂ) ^ 2) = -((4 * Real.pi ^ 2 : ℝ) : ℂ) by push_cast; ring]
      using tendsto_cexp_neg_inv_stolz hΔ hc (by positivity : 0 < 4 * Real.pi ^ 2)
  have hφ : Tendsto φ l (𝓝 1) := by
    have he1 : Tendsto (fun z : ℂ ↦ Complex.exp (-((c : ℂ) * z) / 24)) l (𝓝 1) := by
      have h0 : Tendsto (fun z : ℂ ↦ -((c : ℂ) * z) / 24) l (𝓝 0) := by
        simpa using (continuous_id.const_mul (-(c : ℂ))).div_const (24 : ℂ)
          |>.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp h0
    have he2 : Tendsto (fun z : ℂ ↦ (TauCeti.qPochhammerInf (q₂ z) (q₂ z))⁻¹) l (𝓝 1) := by
      simpa using (tendsto_qPochhammerInf_self_one hq2).inv₀ one_ne_zero
    simpa [φ] using he1.mul he2
  refine isEquivalent_iff_exists_eq_mul.mpr ⟨φ, hφ, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hcz : 0 < ((c : ℂ) * z).re := by rw [re_ofReal_mul]; exact mul_pos hc hz.1
  have hid := inv_qPochhammerInf_cexp_neg_eq hcz
  simp only [Pi.mul_apply, neg_mul] at hid ⊢
  rw [hid]
  simp only [φ, q₂]
  rw [show (π : ℂ) ^ 2 / (6 * ((c : ℂ) * z)) - (c : ℂ) * z / 24 =
      -((c : ℂ) * z) / 24 + (π : ℂ) ^ 2 / (6 * (c : ℂ) * z) by ring,
    Complex.exp_add, show -(4 * (π : ℂ) ^ 2) / ((c : ℂ) * z) =
      -4 * (π : ℂ) ^ 2 / ((c : ℂ) * z) by ring]
  ring

/-- **Stolz-angle asymptotics** for $(e^{-cz}; e^{-cz})_\infty$ as $z \to 0$ inside any Stolz
angle $|\mathrm{Im}\,z| \le \Delta\,\mathrm{Re}\,z$ ($\Delta > 0$, $c > 0$). -/
theorem isEquivalent_qPochhammerInf_cexp_neg_mul_stolz {Δ c : ℝ} (hΔ : 0 < Δ) (hc : 0 < c) :
    (fun z : ℂ ↦ TauCeti.qPochhammerInf (Complex.exp (-(c : ℂ) * z)) (Complex.exp (-(c : ℂ) * z)))
    ~[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0]
    (fun z : ℂ ↦
      (((c : ℂ) * z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) *
        Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (c : ℂ) * z)))⁻¹) :=
  ((isEquivalent_inv_qPochhammerInf_cexp_neg_mul_stolz hΔ hc).inv).congr'
    (Eventually.of_forall fun _ ↦ by simp) (Eventually.of_forall fun _ ↦ rfl)

/-- **Stolz-angle asymptotics** for $(-e^{-cz}; e^{-cz})_\infty$ as $z \to 0$ inside any Stolz
angle $|\mathrm{Im}\,z| \le \Delta\,\mathrm{Re}\,z$ ($\Delta > 0$, $c > 0$). -/
theorem isEquivalent_qPochhammerInf_neg_cexp_neg_mul_stolz {Δ c : ℝ} (hΔ : 0 < Δ) (hc : 0 < c) :
    (fun z : ℂ ↦
      TauCeti.qPochhammerInf (-Complex.exp (-(c : ℂ) * z)) (Complex.exp (-(c : ℂ) * z)))
    ~[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0]
    (fun z : ℂ ↦
      ((Real.sqrt 2 : ℂ))⁻¹ * Complex.exp ((Real.pi : ℂ) ^ 2 / (12 * (c : ℂ) * z))) := by
  let l := 𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] (0 : ℂ)
  have hprod := (isEquivalent_qPochhammerInf_cexp_neg_mul_stolz hΔ (by positivity : 0 < 2 * c)).mul
    (isEquivalent_inv_qPochhammerInf_cexp_neg_mul_stolz hΔ hc)
  have hlhs : (fun z : ℂ ↦ TauCeti.qPochhammerInf (cexp (-((2 * c : ℝ) : ℂ) * z))
        (cexp (-((2 * c : ℝ) : ℂ) * z)) *
        (TauCeti.qPochhammerInf (cexp (-(c : ℂ) * z)) (cexp (-(c : ℂ) * z)))⁻¹) =ᶠ[l]
      fun z : ℂ ↦ TauCeti.qPochhammerInf (-cexp (-(c : ℂ) * z)) (cexp (-(c : ℂ) * z)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hcz : 0 < ((c : ℂ) * z).re := by rw [re_ofReal_mul]; exact mul_pos hc hz.1
    have hq : ‖cexp (-(c : ℂ) * z)‖ < 1 := by rw [neg_mul]; exact norm_cexp_neg_lt_one hcz
    have hsq : cexp (-(c : ℂ) * z) ^ 2 = cexp (-((2 * c : ℝ) : ℂ) * z) := by
      rw [← exp_natCast_mul]; congr 1; push_cast; ring
    have hne : TauCeti.qPochhammerInf (cexp (-(c : ℂ) * z)) (cexp (-(c : ℂ) * z)) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    rw [← hsq, QCalculus.qPochhammerInf_sq_eq_mul_neg _ hq,
      mul_comm (TauCeti.qPochhammerInf (cexp (-(c : ℂ) * z)) _), mul_inv_cancel_right₀ hne]
  have hrhs : (fun z : ℂ ↦
        ((((2 * c : ℝ) : ℂ) * z / (2 * π)) ^ ((1 : ℂ) / 2) *
          cexp (π ^ 2 / (6 * ((2 * c : ℝ) : ℂ) * z)))⁻¹ *
        (((c : ℂ) * z / (2 * π)) ^ ((1 : ℂ) / 2) * cexp (π ^ 2 / (6 * (c : ℂ) * z)))) =ᶠ[l]
      fun z : ℂ ↦ ((Real.sqrt 2 : ℂ))⁻¹ * cexp (π ^ 2 / (12 * (c : ℂ) * z)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hsqrt2 : ((2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt 2 : ℂ) := by
      rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by norm_num)]
      norm_num [Real.sqrt_eq_rpow]
    have hpow : (((2 * c : ℝ) : ℂ) * z / (2 * π)) ^ ((1 : ℂ) / 2) =
        (Real.sqrt 2 : ℂ) * ((c : ℂ) * z / (2 * π)) ^ ((1 : ℂ) / 2) := by
      rw [show ((2 * c : ℝ) : ℂ) * z / (2 * π) = (2 : ℝ) * ((c : ℂ) * z / (2 * π)) by
          push_cast; ring,
        Complex.ofReal_mul_cpow (by norm_num) _ _, hsqrt2]
    have hcz0 : (c : ℂ) * z ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      rw [re_ofReal_mul, zero_re] at hre; linarith [mul_pos hc hz.1]
    have hbase0 : ((c : ℂ) * z / (2 * π)) ^ ((1 : ℂ) / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, -⟩
      exact div_ne_zero hcz0
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) h
    have hexp : (cexp (π ^ 2 / (6 * ((2 * c : ℝ) : ℂ) * z)))⁻¹ *
        cexp (π ^ 2 / (6 * (c : ℂ) * z)) = cexp (π ^ 2 / (12 * (c : ℂ) * z)) := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; field_simp [hcz0]; ring
    rw [hpow, mul_inv, mul_inv]
    calc _ = (Real.sqrt 2 : ℂ)⁻¹ *
            ((((c : ℂ) * z / (2 * π)) ^ ((1 : ℂ) / 2))⁻¹ *
              ((c : ℂ) * z / (2 * π)) ^ ((1 : ℂ) / 2)) *
            ((cexp (π ^ 2 / (6 * ((2 * c : ℝ) : ℂ) * z)))⁻¹ *
              cexp (π ^ 2 / (6 * (c : ℂ) * z))) := by ring
      _ = (Real.sqrt 2 : ℂ)⁻¹ * cexp (π ^ 2 / (12 * (c : ℂ) * z)) := by
          rw [inv_mul_cancel₀ hbase0, mul_one, hexp]
  exact (hlhs.symm.trans_isEquivalent hprod).trans_eventuallyEq hrhs

/-- **Stolz-angle asymptotics** ($c = 1$ form) for $(e^{-z}; e^{-z})_\infty^{-1}$ as $z \to 0$
inside any Stolz angle $|\mathrm{Im}\,z| \le \Delta\,\mathrm{Re}\,z$ ($\Delta > 0$). -/
theorem isEquivalent_inv_qPochhammerInf_cexp_neg_stolz {Δ : ℝ} (hΔ : 0 < Δ) :
    (fun z : ℂ ↦ (TauCeti.qPochhammerInf (Complex.exp (-z)) (Complex.exp (-z)))⁻¹)
    ~[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0]
    (fun z : ℂ ↦
      (z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) * Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * z))) := by
  simpa using isEquivalent_inv_qPochhammerInf_cexp_neg_mul_stolz hΔ one_pos

/-- **Stolz-angle asymptotics** ($c = 1$ form) for $(e^{-z}; e^{-z})_\infty$ as $z \to 0$
inside any Stolz angle $|\mathrm{Im}\,z| \le \Delta\,\mathrm{Re}\,z$ ($\Delta > 0$). -/
theorem isEquivalent_qPochhammerInf_cexp_neg_stolz {Δ : ℝ} (hΔ : 0 < Δ) :
    (fun z : ℂ ↦ TauCeti.qPochhammerInf (Complex.exp (-z)) (Complex.exp (-z)))
    ~[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0]
    (fun z : ℂ ↦
      ((z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) *
        Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * z)))⁻¹) := by
  simpa using isEquivalent_qPochhammerInf_cexp_neg_mul_stolz hΔ one_pos

/-- **Stolz-angle asymptotics** ($c = 1$ form) for $(-e^{-z}; e^{-z})_\infty$ as $z \to 0$
inside any Stolz angle $|\mathrm{Im}\,z| \le \Delta\,\mathrm{Re}\,z$ ($\Delta > 0$). -/
theorem isEquivalent_qPochhammerInf_neg_cexp_neg_stolz {Δ : ℝ} (hΔ : 0 < Δ) :
    (fun z : ℂ ↦ TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z)))
    ~[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0]
    (fun z : ℂ ↦ ((Real.sqrt 2 : ℂ))⁻¹ * Complex.exp ((Real.pi : ℂ) ^ 2 / (12 * z))) := by
  simpa using isEquivalent_qPochhammerInf_neg_cexp_neg_mul_stolz hΔ one_pos

private lemma real_isEquivalent_of_complex {f g : ℝ → ℝ} {l : Filter ℝ}
    (h : (fun y : ℝ ↦ (f y : ℂ)) ~[l] (fun y : ℝ ↦ (g y : ℂ))) : f ~[l] g := by
  rw [IsEquivalent, isLittleO_iff] at h ⊢
  intro c hc
  filter_upwards [h hc] with y hy
  simpa only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real] using hy

/-- **Real-axis asymptotics** for $(e^{-y}; e^{-y})_\infty^{-1}$ as $y \to 0^+$. -/
theorem isEquivalent_inv_qPochhammerInf_exp_neg :
    (fun y : ℝ ↦ (TauCeti.qPochhammerInf (Real.exp (-y)) (Real.exp (-y)))⁻¹) ~[𝓝[>] (0 : ℝ)]
      (fun y : ℝ ↦ Real.sqrt (y / (2 * Real.pi)) * Real.exp (Real.pi ^ 2 / (6 * y))) := by
  have hC := (isEquivalent_inv_qPochhammerInf_cexp_neg_mul_stolz one_pos one_pos).comp_tendsto
    (tendsto_ofReal_nhds_stolz one_pos)
  refine real_isEquivalent_of_complex ?_
  have hlhs :
      (fun y : ℝ ↦ (((TauCeti.qPochhammerInf (Real.exp (-y)) (Real.exp (-y)) : ℝ)⁻¹ : ℝ) : ℂ)) =ᶠ[
        𝓝[>] 0]
      ((fun z : ℂ ↦ (TauCeti.qPochhammerInf (cexp (-(1 : ℂ) * z)) (cexp (-(1 : ℂ) * z)))⁻¹) ∘
        fun y : ℝ ↦ (y : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hq : |Real.exp (-y)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith [show (0 : ℝ) < y from hy]
    simp only [Function.comp_apply, Complex.ofReal_inv, qPochhammerInf_ofReal _ hq,
      Complex.ofReal_exp, Complex.ofReal_neg, neg_mul, one_mul]
  have hrhs : ((fun z : ℂ ↦ ((1 : ℂ) * z / (2 * π)) ^ ((1 : ℂ) / 2) *
        cexp (π ^ 2 / (6 * (1 : ℂ) * z))) ∘ fun y : ℝ ↦ (y : ℂ)) =ᶠ[𝓝[>] 0]
      fun y : ℝ ↦ ((Real.sqrt (y / (2 * π)) * Real.exp (π ^ 2 / (6 * y)) : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : 0 < y := hy
    have hsqrt : (((1 : ℂ) * (y : ℂ) / (2 * π)) ^ ((1 : ℂ) / 2)) =
        (Real.sqrt (y / (2 * π)) : ℂ) := by
      rw [show (1 : ℂ) * (y : ℂ) / (2 * π) = ((y / (2 * π) : ℝ) : ℂ) by push_cast; ring,
        show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity)]
      norm_num [Real.sqrt_eq_rpow]
    simp only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_exp, hsqrt]
    push_cast; ring_nf
  exact (hlhs.trans_isEquivalent hC).trans_eventuallyEq hrhs

/-- **Real-axis asymptotics** for $(-e^{-y}; e^{-y})_\infty$ as $y \to 0^+$. -/
theorem isEquivalent_qPochhammerInf_neg_exp_neg :
    (fun y : ℝ ↦ TauCeti.qPochhammerInf (-Real.exp (-y)) (Real.exp (-y))) ~[𝓝[>] (0 : ℝ)]
      (fun y : ℝ ↦ (Real.sqrt 2)⁻¹ * Real.exp (Real.pi ^ 2 / (12 * y))) := by
  have hC := (isEquivalent_qPochhammerInf_neg_cexp_neg_mul_stolz one_pos one_pos).comp_tendsto
    (tendsto_ofReal_nhds_stolz one_pos)
  refine real_isEquivalent_of_complex ?_
  have hlhs :
      (fun y : ℝ ↦ ((TauCeti.qPochhammerInf (-Real.exp (-y)) (Real.exp (-y)) : ℝ) : ℂ)) =ᶠ[
        𝓝[>] 0]
      ((fun z : ℂ ↦ TauCeti.qPochhammerInf (-cexp (-(1 : ℂ) * z)) (cexp (-(1 : ℂ) * z))) ∘
        fun y : ℝ ↦ (y : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hq : |Real.exp (-y)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith [show (0 : ℝ) < y from hy]
    simp only [Function.comp_apply, qPochhammerInf_ofReal _ hq, Complex.ofReal_neg,
      Complex.ofReal_exp, neg_mul, one_mul]
  have hrhs : ((fun z : ℂ ↦ (Real.sqrt 2 : ℂ)⁻¹ * cexp (π ^ 2 / (12 * (1 : ℂ) * z))) ∘
        fun y : ℝ ↦ (y : ℂ)) =ᶠ[𝓝[>] 0]
      fun y : ℝ ↦ (((Real.sqrt 2)⁻¹ * Real.exp (π ^ 2 / (12 * y)) : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with y _
    simp [Complex.ofReal_exp]
  exact (hlhs.trans_isEquivalent hC).trans_eventuallyEq hrhs

end DedekindEtaAsymptotics

section Witnesses

/-- Concrete nonvanishing witness: $(-1/2; 1/2)_\infty \ne 0$ over $\mathbb{R}$. -/
theorem qPochhammerInf_neg_half_ne_zero :
    TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 2) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)

end Witnesses

end QSeries
