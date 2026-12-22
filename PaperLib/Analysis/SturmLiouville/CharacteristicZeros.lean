module

public import PaperLib.Analysis.SturmLiouville.NeumannBesselBounds
public import PaperLib.Analysis.SturmLiouville.Spectra
public import PaperLib.Analysis.SturmLiouville.StripAsymptotics
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Characteristic-Zero Approximation and Multiplicity Conservation for NSBF Expansions

High-imaginary zero-free horizontal strips, trigonometric root-disk separation bounds, and
Rouché-based uniform closeness and multiplicity conservation for the characteristic zeros of the
Neumann series of spherical Bessel functions (NSBF) approximations $\varphi_N(\rho, L)$ and
$S_N(\rho, L)$ relative to $\varphi(\rho, L)$ and $S(\rho, L)$ for regular Sturm–Liouville
problems $-y'' + q(x) y = \rho^2 y$ with real-valued $q \in L^2(0, L)$.

## Main declarations

* `SturmLiouville.exists_zero_free_high_im_phiSol`,
  `SturmLiouville.exists_zero_free_high_im_sinSol`: horizontal strip thresholds $B_0 > 0$ and
  truncation orders $N_0$ beyond which $\varphi$, $\varphi_N$, $S$, and $S_N$ never vanish.
* `SturmLiouville.exists_nsbfPhi_zeros_close`, `SturmLiouville.exists_nsbfSin_zeros_close`,
  `SturmLiouville.exists_nsbf_zeros_close`: uniform $\varepsilon$-approximation of all zeros with
  no extraneous roots, conservation of multiplicity on the compact interior disk, and exact
  simple-root bijection on the asymptotic tail.

## References

* Sergei A. Avdonin, Kira V. Khmelnytskaya, Vladislav V. Kravchenko, *Recovery of a potential on
  a quantum star graph from Weyl's matrix*, arXiv:2210.15536 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped Real Topology

namespace SturmLiouville

/-! ### Analyticity and strip convergence helpers -/

private lemma analyticOnNhd_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    AnalyticOnNhd ℂ f univ := fun _ _ ↦
  Complex.analyticAt_iff_eventually_differentiableAt.mpr (Filter.Eventually.of_forall fun w ↦ hf w)

private lemma memLp_rescaled_kernel {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    MemLp (fun u ↦ povznerLevitanKernel q L (L * u)) 2 (volume.restrict (Ioo (-1) 1)) := by
  have hpre : (fun u : ℝ ↦ L * u) ⁻¹' Ioo (-L) L = Ioo (-1) 1 := by
    ext u; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  have hmap : Measure.map (fun u : ℝ ↦ L * u) volume = ENNReal.ofReal |L|⁻¹ • volume := by
    rw [Real.map_volume_mul_left hL.ne', abs_inv]
  have hmp : MeasurePreserving (fun u : ℝ ↦ L * u) (volume.restrict (Ioo (-1) 1))
      (ENNReal.ofReal |L|⁻¹ • volume.restrict (Ioo (-L) L)) := by
    refine ⟨measurable_const.mul measurable_id, ?_⟩
    nth_rw 1 [← hpre]
    rw [← Measure.restrict_map (by fun_prop : Measurable fun u ↦ L * u)
      measurableSet_Ioo, hmap, Measure.restrict_smul]
  exact ((memLp_povznerLevitanKernel_slice hL hq ⟨hL, le_rfl⟩).smul_measure
    ENNReal.ofReal_ne_top).comp_measurePreserving hmp

private lemma tendstoUniformlyOn_strip_mul_nsbfSinPartial {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (B : ℝ) (hB : 0 ≤ B) :
    TendstoUniformlyOn (fun N ρ ↦ ρ * nsbfSinPartial q N ρ L)
      (fun ρ ↦ ρ * sinSol q ρ L) atTop {ρ : ℂ | |ρ.im| ≤ B} := by
  let g : ℝ → ℝ := fun u ↦ povznerLevitanKernel q L (L * u)
  have hg : MemLp g 2 (volume.restrict (Ioo (-1) 1)) := memLp_rescaled_kernel hL hq
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set K : ℝ := L * Real.sqrt 2 * Real.cosh (B * L)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (by simpa only [zero_mul] using (tendsto_legendreOddTail hg).mul_const K) ε hε
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN ρ hρ ↦ ?_⟩
  have hε0 := hN₀ N hN
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (legendreOddTail_nonneg N g) (by positivity))] at hε0
  rw [Complex.dist_eq, ← mul_sub]
  have him : |(ρ * L).im| ≤ |B * L| := by
    rw [show (ρ * (L : ℂ)).im = ρ.im * L by simp, abs_mul, abs_of_pos hL,
      abs_of_nonneg (mul_nonneg hB hL.le)]
    exact mul_le_mul_of_nonneg_right hρ hL.le
  have hbd := norm_mul_sinSol_sub_nsbfSinPartial_le hL hq N ρ ⟨hL, le_rfl⟩
  have h1 : L * legendreOddTail N g * Real.sqrt 2 * Real.cosh (ρ * L).im ≤
      legendreOddTail N g * K := by
    calc L * legendreOddTail N g * Real.sqrt 2 * Real.cosh (ρ * L).im
        = legendreOddTail N g * (L * Real.sqrt 2 * Real.cosh (ρ * L).im) := by ring
      _ ≤ legendreOddTail N g * K := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr him) (by positivity))
            (legendreOddTail_nonneg N g)
  exact (hbd.trans h1).trans_lt hε0

/-! ### High-imaginary zero-free strips -/

private lemma norm_cos_sq_eq (w : ℂ) : ‖cos w‖ ^ 2 = Real.cos w.re ^ 2 + Real.sinh w.im ^ 2 := by
  have hre : (cos w).re = Real.cos w.re * Real.cosh w.im := by
    rw [cos_eq, sub_re, mul_re, show (sin w.re * sinh w.im * I).re = 0 by
        rw [← ofReal_sin, ← ofReal_sinh, ← ofReal_mul, mul_I_re, ofReal_im, neg_zero],
      cos_ofReal_re, cos_ofReal_im, cosh_ofReal_re, cosh_ofReal_im]; ring
  have him : (cos w).im = -(Real.sin w.re * Real.sinh w.im) := by
    rw [cos_eq, sub_im, mul_im,
      show (sin w.re * sinh w.im * I).im = Real.sin w.re * Real.sinh w.im by
        rw [← ofReal_sin, ← ofReal_sinh, ← ofReal_mul, mul_I_im, ofReal_re],
      cos_ofReal_re, cos_ofReal_im, cosh_ofReal_re, cosh_ofReal_im]; ring
  rw [← normSq_eq_norm_sq, normSq_apply, hre, him]
  linear_combination Real.cos w.re ^ 2 * Real.cosh_sq w.im +
    Real.sinh w.im ^ 2 * Real.sin_sq_add_cos_sq w.re

private lemma norm_sin_sq_eq (w : ℂ) : ‖sin w‖ ^ 2 = Real.sin w.re ^ 2 + Real.sinh w.im ^ 2 := by
  have hre : (sin w).re = Real.sin w.re * Real.cosh w.im := by
    rw [sin_eq, add_re, mul_re, show (cos w.re * sinh w.im * I).re = 0 by
        rw [← ofReal_cos, ← ofReal_sinh, ← ofReal_mul, mul_I_re, ofReal_im, neg_zero],
      sin_ofReal_re, sin_ofReal_im, cosh_ofReal_re, cosh_ofReal_im]; ring
  have him : (sin w).im = Real.cos w.re * Real.sinh w.im := by
    rw [sin_eq, add_im, mul_im,
      show (cos w.re * sinh w.im * I).im = Real.cos w.re * Real.sinh w.im by
        rw [← ofReal_cos, ← ofReal_sinh, ← ofReal_mul, mul_I_im, ofReal_re],
      sin_ofReal_re, sin_ofReal_im, cosh_ofReal_re, cosh_ofReal_im]; ring
  rw [← normSq_eq_norm_sq, normSq_apply, hre, him]
  linear_combination Real.sin w.re ^ 2 * Real.cosh_sq w.im +
    Real.sinh w.im ^ 2 * Real.sin_sq_add_cos_sq w.re

private lemma abs_sinh_le_norm_cos (w : ℂ) : |Real.sinh w.im| ≤ ‖cos w‖ :=
  abs_le.mpr (abs_le_of_sq_le_sq'
    (by rw [norm_cos_sq_eq]; linarith [sq_nonneg (Real.cos w.re)]) (norm_nonneg _))

private lemma abs_sinh_le_norm_sin (w : ℂ) : |Real.sinh w.im| ≤ ‖sin w‖ :=
  abs_le.mpr (abs_le_of_sq_le_sq'
    (by rw [norm_sin_sq_eq]; linarith [sq_nonneg (Real.sin w.re)]) (norm_nonneg _))

private lemma abs_sin_re_le_norm_sin (w : ℂ) : |Real.sin w.re| ≤ ‖sin w‖ :=
  abs_le.mpr (abs_le_of_sq_le_sq'
    (by rw [norm_sin_sq_eq]; linarith [sq_nonneg (Real.sinh w.im)]) (norm_nonneg _))

private lemma exp_le_mul_sinh_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    Real.exp t ≤ (8 / 3 : ℝ) * Real.sinh t := by
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ Real.exp 1 ^ 2 := by gcongr
      _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have hneg : Real.exp (-2 * t) ≤ 1 / 4 := by
    calc Real.exp (-2 * t) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
      _ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hexp2
      _ = 1 / 4 := by norm_num
  have hid : Real.sinh t = Real.exp t * (1 - Real.exp (-2 * t)) / 2 := by
    rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add, show t + -2 * t = -t by ring]
  rw [hid]
  nlinarith [Real.exp_pos t]

private lemma cosh_le_mul_abs_sinh_of_one_le {t : ℝ} (ht : 1 ≤ |t|) :
    Real.cosh t ≤ (8 / 3 : ℝ) * |Real.sinh t| := by
  rw [← Real.cosh_abs, Real.abs_sinh]
  have hcosh : Real.cosh |t| ≤ Real.exp |t| := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith [abs_nonneg t] : -|t| ≤ |t|)]
  exact hcosh.trans (exp_le_mul_sinh_of_one_le ht)

private lemma exists_zero_free_high_im_of_bounds {L Mq : ℝ} (hL : 0 < L) (hMq : 0 ≤ Mq)
    {G trig : ℂ → ℂ} {G_N : ℕ → ℂ → ℂ} {tail : ℕ → ℝ}
    (htend : Tendsto tail atTop (nhds 0)) (htail_nn : ∀ N, 0 ≤ tail N)
    (hG_bd : ∀ ρ : ℂ, ρ.im ≠ 0 →
      ‖G ρ - trig (ρ * L)‖ ≤ Mq / Real.sqrt |ρ.im| * Real.exp (|ρ.im| * L))
    (hGN_bd : ∀ N ρ, ‖G ρ - G_N N ρ‖ ≤ tail N * Real.cosh (ρ * L).im)
    (htrig_bd : ∀ w : ℂ, |Real.sinh w.im| ≤ ‖trig w‖) :
    ∃ B₀ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ρ : ℂ, B₀ ≤ |ρ.im| → G ρ ≠ 0 ∧ G_N N ρ ≠ 0 := by
  set B₀ : ℝ := max (1 / L) ((11 * (Mq + 1)) ^ 2)
  have hB₀_pos : 0 < B₀ := lt_max_of_lt_left (div_pos one_pos hL)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend (3 / 32 : ℝ) (by norm_num)
  refine ⟨B₀, hB₀_pos, N₀, fun N hN ρ hρ ↦ ?_⟩
  have hL_im : 1 ≤ |ρ.im| * L := by
    have := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hρ) hL.le
    rwa [div_mul_cancel₀ _ hL.ne'] at this
  have him_ne : ρ.im ≠ 0 := abs_pos.mp (hB₀_pos.trans_le hρ)
  have him_eq : |(ρ * (L : ℂ)).im| = |ρ.im| * L := by
    rw [show (ρ * (L : ℂ)).im = ρ.im * L by simp, abs_mul, abs_of_pos hL]
  have hsinh_pos : 0 < |Real.sinh (ρ * L).im| := by
    rw [abs_pos, ne_eq, Real.sinh_eq_zero, show (ρ * (L : ℂ)).im = ρ.im * L by simp]
    exact mul_ne_zero him_ne hL.ne'
  have hexp_le : Real.exp (|ρ.im| * L) ≤ (8 / 3 : ℝ) * |Real.sinh (ρ * L).im| := by
    rw [← him_eq, Real.abs_sinh]; exact exp_le_mul_sinh_of_one_le (him_eq ▸ hL_im)
  have hcosh_le : Real.cosh (ρ * L).im ≤ (8 / 3 : ℝ) * |Real.sinh (ρ * L).im| :=
    cosh_le_mul_abs_sinh_of_one_le (him_eq ▸ hL_im)
  have hsqrt_ge : 11 * (Mq + 1) ≤ Real.sqrt |ρ.im| := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ 11 * (Mq + 1))] using
      Real.sqrt_le_sqrt ((le_max_right (1 / L) ((11 * (Mq + 1)) ^ 2)).trans hρ)
  have hMq_le : Mq / Real.sqrt |ρ.im| * (8 / 3 : ℝ) ≤ 1 / 4 := by
    have hpos : 0 < Real.sqrt |ρ.im| := Real.sqrt_pos.mpr (hB₀_pos.trans_le hρ)
    have h1 : Mq / Real.sqrt |ρ.im| ≤ 1 / 11 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]; nlinarith
    nlinarith
  have hG_diff : ‖G ρ - trig (ρ * L)‖ ≤ (1 / 4 : ℝ) * ‖trig (ρ * L)‖ := by
    calc ‖G ρ - trig (ρ * L)‖ ≤ Mq / Real.sqrt |ρ.im| * Real.exp (|ρ.im| * L) := hG_bd ρ him_ne
      _ ≤ Mq / Real.sqrt |ρ.im| * ((8 / 3 : ℝ) * |Real.sinh (ρ * L).im|) := by gcongr
      _ = (Mq / Real.sqrt |ρ.im| * (8 / 3 : ℝ)) * |Real.sinh (ρ * L).im| := by ring
      _ ≤ (1 / 4 : ℝ) * ‖trig (ρ * L)‖ :=
          mul_le_mul hMq_le (htrig_bd (ρ * L)) (abs_nonneg _) (by norm_num)
  have hG_ge : (3 / 4 : ℝ) * |Real.sinh (ρ * L).im| ≤ ‖G ρ‖ := by
    have hrev := norm_sub_norm_le (trig (ρ * L)) (G ρ); rw [norm_sub_rev] at hrev
    linarith [htrig_bd (ρ * L)]
  have htail_le : tail N * (8 / 3 : ℝ) ≤ 1 / 4 := by
    have hd := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (htail_nn N)] at hd; linarith
  have hGN_diff : ‖G ρ - G_N N ρ‖ ≤ (1 / 4 : ℝ) * |Real.sinh (ρ * L).im| := by
    calc ‖G ρ - G_N N ρ‖ ≤ tail N * Real.cosh (ρ * L).im := hGN_bd N ρ
      _ ≤ tail N * ((8 / 3 : ℝ) * |Real.sinh (ρ * L).im|) :=
          mul_le_mul_of_nonneg_left hcosh_le (htail_nn N)
      _ = (tail N * (8 / 3 : ℝ)) * |Real.sinh (ρ * L).im| := by ring
      _ ≤ (1 / 4 : ℝ) * |Real.sinh (ρ * L).im| := by gcongr
  have hGN_ge : (1 / 2 : ℝ) * |Real.sinh (ρ * L).im| ≤ ‖G_N N ρ‖ := by
    linarith [norm_sub_norm_le (G ρ) (G_N N ρ)]
  exact ⟨norm_pos_iff.mp (by linarith), norm_pos_iff.mp (by linarith)⟩

private lemma integral_trig_transmutation_L (trig : ℂ → ℂ) {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (ρ : ℂ) :
    (∫ t in (-L)..L, (f t : ℂ) * trig (ρ * t)) =
      (L : ℂ) * ∫ u in (-1 : ℝ)..1, (f (L * u) : ℂ) * trig ((ρ * L) * u) := by
  have h := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ (f t : ℂ) * trig (ρ * t)) hL.ne' (a := (-1 : ℝ)) (b := 1)
  rw [show L * (-1 : ℝ) = -L by ring, show L * (1 : ℝ) = L by ring, Complex.real_smul] at h
  simp_rw [Complex.ofReal_mul, ← mul_assoc] at h
  rw [h, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hL.ne', Complex.ofReal_one, one_mul]

private lemma norm_L_mul_integral_trig_le {g : ℝ → ℝ} {L : ℝ} (hL : 0 < L) {ρ : ℂ}
    {I : ℂ} (hbd : ‖I‖ ≤ Real.sqrt (∫ u in Ioo (-1 : ℝ) 1, (g u) ^ 2) /
      Real.sqrt |(ρ * (L : ℂ)).im| * Real.exp |(ρ * (L : ℂ)).im|) :
    ‖(L : ℂ) * I‖ ≤ (Real.sqrt L * Real.sqrt (∫ u in Ioo (-1 : ℝ) 1, (g u) ^ 2)) /
      Real.sqrt |ρ.im| * Real.exp (|ρ.im| * L) := by
  have him_abs : |(ρ * (L : ℂ)).im| = |ρ.im| * L := by
    rw [show (ρ * (L : ℂ)).im = ρ.im * L by simp, abs_mul, abs_of_pos hL]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
  refine (mul_le_mul_of_nonneg_left hbd hL.le).trans_eq ?_
  rw [him_abs, Real.sqrt_mul (abs_nonneg _)]
  nth_rw 1 [← Real.mul_self_sqrt hL.le]
  field_simp [(Real.sqrt_pos.mpr hL).ne']

/-- High-imaginary zero-free horizontal strip for $\varphi(\rho, L)$ and $\varphi_N(\rho, L)$:
there exist $B_0 > 0$ and $N_0 \in \mathbb{N}$ such that neither $\varphi(\rho, L)$ nor
$\varphi_N(\rho, L)$ vanishes whenever $N \ge N_0$ and $\lvert \mathrm{Im}\,\rho \rvert \ge B_0$.
-/
theorem exists_zero_free_high_im_phiSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    ∃ B₀ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ρ : ℂ, B₀ ≤ |ρ.im| →
      phiSol q ρ L ≠ 0 ∧ nsbfPhiPartial q N ρ L ≠ 0 := by
  let g : ℝ → ℝ := fun u ↦ povznerLevitanKernel q L (L * u)
  have hg : MemLp g 2 (volume.restrict (Ioo (-1) 1)) := memLp_rescaled_kernel hL hq
  refine exists_zero_free_high_im_of_bounds hL
    (Mq := Real.sqrt L * Real.sqrt (∫ u in Ioo (-1 : ℝ) 1, (g u) ^ 2)) (by positivity)
    (G := fun ρ ↦ phiSol q ρ L) (trig := cos) (G_N := fun N ρ ↦ nsbfPhiPartial q N ρ L)
    (tail := fun N ↦ L * legendreEvenTail N g * Real.sqrt 2)
    (by simpa using ((tendsto_legendreEvenTail hg).const_mul L).mul_const (Real.sqrt 2))
    (fun N ↦ mul_nonneg (mul_nonneg hL.le (legendreEvenTail_nonneg N g)) (Real.sqrt_nonneg 2))
    (fun ρ hρ ↦ ?_)
    (fun N ρ ↦ norm_phiSol_sub_nsbfPhiPartial_le hL hq N ρ ⟨hL, le_rfl⟩) abs_sinh_le_norm_cos
  rw [show phiSol q ρ L - cos (ρ * L) =
      (L : ℂ) * ∫ u in (-1 : ℝ)..1, (g u : ℂ) * cos ((ρ * L) * u) by
    rw [phiSol_eq_transmutation hL hq ρ (x := L) ⟨hL.le, le_rfl⟩, add_sub_cancel_left,
      integral_trig_transmutation_L cos hL ρ]]
  exact norm_L_mul_integral_trig_le hL (norm_integral_cos_le_of_im_ne_zero hg
    (by rw [show (ρ * (L : ℂ)).im = ρ.im * L by simp]; exact mul_ne_zero hρ hL.ne'))

/-- High-imaginary zero-free horizontal strip for $S(\rho, L)$ and $S_N(\rho, L)$: there exist
$B_0 > 0$ and $N_0 \in \mathbb{N}$ such that neither $S(\rho, L)$ nor $S_N(\rho, L)$ vanishes
whenever $N \ge N_0$ and $\lvert \mathrm{Im}\,\rho \rvert \ge B_0$. -/
theorem exists_zero_free_high_im_sinSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    ∃ B₀ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ρ : ℂ, B₀ ≤ |ρ.im| →
      sinSol q ρ L ≠ 0 ∧ nsbfSinPartial q N ρ L ≠ 0 := by
  let g : ℝ → ℝ := fun u ↦ povznerLevitanKernel q L (L * u)
  have hg : MemLp g 2 (volume.restrict (Ioo (-1) 1)) := memLp_rescaled_kernel hL hq
  have hG_bd : ∀ ρ : ℂ, ρ.im ≠ 0 → ‖ρ * sinSol q ρ L - sin (ρ * L)‖ ≤
      (Real.sqrt L * Real.sqrt (∫ u in Ioo (-1 : ℝ) 1, (g u) ^ 2)) /
        Real.sqrt |ρ.im| * Real.exp (|ρ.im| * L) := fun ρ hρ ↦ by
    have hmul_int : ρ * ∫ t in (-L)..L,
        (povznerLevitanKernel q L t : ℂ) * ((t : ℂ) * sphericalBesselJ 0 (ρ * t)) =
        (L : ℂ) * ∫ u in (-1 : ℝ)..1, (g u : ℂ) * sin ((ρ * L) * u) := by
      rw [← intervalIntegral.integral_const_mul, ← integral_trig_transmutation_L sin hL ρ]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show ρ * ((povznerLevitanKernel q L t : ℂ) * ((t : ℂ) * sphericalBesselJ 0 (ρ * t))) =
        (povznerLevitanKernel q L t : ℂ) * ((ρ * (t : ℂ)) * sphericalBesselJ 0 (ρ * t)) by ring,
        Complex.mul_sphericalBesselJ_zero_eq_sin]
    rw [show ρ * sinSol q ρ L - sin (ρ * L) =
        (L : ℂ) * ∫ u in (-1 : ℝ)..1, (g u : ℂ) * sin ((ρ * L) * u) by
      rw [sinSol_eq_transmutation hL hq ρ (x := L) ⟨hL.le, le_rfl⟩, mul_add, ← mul_assoc,
        Complex.mul_sphericalBesselJ_zero_eq_sin, hmul_int]; ring]
    exact norm_L_mul_integral_trig_le hL (norm_integral_sin_le_of_im_ne_zero hg
      (by rw [show (ρ * (L : ℂ)).im = ρ.im * L by simp]; exact mul_ne_zero hρ hL.ne'))
  obtain ⟨B₀, hB₀, N₀, hN₀⟩ := exists_zero_free_high_im_of_bounds hL
    (Mq := Real.sqrt L * Real.sqrt (∫ u in Ioo (-1 : ℝ) 1, (g u) ^ 2)) (by positivity)
    (G := fun ρ ↦ ρ * sinSol q ρ L) (trig := sin) (G_N := fun N ρ ↦ ρ * nsbfSinPartial q N ρ L)
    (tail := fun N ↦ L * legendreOddTail N g * Real.sqrt 2)
    (by simpa using ((tendsto_legendreOddTail hg).const_mul L).mul_const (Real.sqrt 2))
    (fun N ↦ mul_nonneg (mul_nonneg hL.le (legendreOddTail_nonneg N g)) (Real.sqrt_nonneg 2))
    hG_bd (fun N ρ ↦ by
      rw [← mul_sub]; exact norm_mul_sinSol_sub_nsbfSinPartial_le hL hq N ρ ⟨hL, le_rfl⟩)
    abs_sinh_le_norm_sin
  exact ⟨B₀, hB₀, N₀, fun N hN ρ hρ ↦
    ⟨right_ne_zero_of_mul (hN₀ N hN ρ hρ).1, right_ne_zero_of_mul (hN₀ N hN ρ hρ).2⟩⟩

/-! ### Trigonometric lower bounds, simple roots, and circle-cutting geometry -/

private lemma norm_sin_ge_of_forall_dist {L r : ℝ} (hL : 0 < L) (hr_pos : 0 < r)
    (hr_pi : r < Real.pi / (4 * L)) {ρ : ℂ}
    (hdist : ∀ k : ℤ, r ≤ dist ρ (((k : ℝ) * Real.pi / L : ℝ) : ℂ)) :
    (5 / 6 : ℝ) * (r * L / Real.sqrt 2) ≤ ‖sin (ρ * L)‖ := by
  set w : ℂ := ρ * L
  have hw_dist : ∀ k : ℤ, r * L ≤ ‖w - (k : ℂ) * Real.pi‖ := fun k ↦ by
    have hk := hdist k; rw [Complex.dist_eq] at hk
    have hmul : w - (k : ℂ) * Real.pi = (L : ℂ) * (ρ - (((k : ℝ) * Real.pi / L : ℝ) : ℂ)) := by
      dsimp [w]; push_cast; field_simp [hL.ne']
    rw [hmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]; nlinarith
  let k : ℤ := ⌊w.re / Real.pi + 1 / 2⌋
  have hre_le : |w.re - (k : ℝ) * Real.pi| ≤ Real.pi / 2 := by
    rw [abs_le]
    have h1 := (le_div_iff₀ Real.pi_pos).mp
      (by dsimp [k]; linarith [Int.floor_le (w.re / Real.pi + 1 / 2)] :
        (k : ℝ) - 1 / 2 ≤ w.re / Real.pi)
    have h2 := (div_le_iff₀ Real.pi_pos).mp
      (by dsimp [k]; linarith [Int.sub_one_lt_floor (w.re / Real.pi + 1 / 2)] :
        w.re / Real.pi ≤ (k : ℝ) + 1 / 2)
    exact ⟨by linarith, by linarith⟩
  have hsq_ge : (r * L) ^ 2 ≤ (w.re - (k : ℝ) * Real.pi) ^ 2 + w.im ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) (hw_dist k) 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h1; simpa [sq] using h1
  set δ : ℝ := r * L / Real.sqrt 2
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_sq : δ ^ 2 = (r * L) ^ 2 / 2 := by dsimp [δ]; rw [div_pow, Real.sq_sqrt zero_le_two]
  have hδ_lt_one : δ < 1 := by
    have hrL : r * L < 1 := by
      have h1 : r * L < Real.pi / 4 :=
        (mul_lt_mul_of_pos_right hr_pi hL).trans_eq (by field_simp [hL.ne'])
      linarith [Real.pi_lt_four]
    have hsq : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one hsq).trans_lt (by simpa using hrL)
  rcases le_or_gt δ |w.im| with him | him
  · have hsinh : |w.im| ≤ |Real.sinh w.im| := by
      rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
    exact (by linarith : (5 / 6 : ℝ) * δ ≤ δ).trans
      (him.trans (hsinh.trans (abs_sinh_le_norm_sin w)))
  · have him_sq : w.im ^ 2 < δ ^ 2 := by
      simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg w.im]) him
    have hre_ge : δ ≤ |w.re - (k : ℝ) * Real.pi| := by
      simpa [abs_of_nonneg hδ_pos.le] using
        sq_le_sq.mp (by linarith : δ ^ 2 ≤ (w.re - (k : ℝ) * Real.pi) ^ 2)
    set t : ℝ := |w.re - (k : ℝ) * Real.pi|
    have hsin_eq : |Real.sin w.re| = Real.sin t := by
      have hshift : Real.sin w.re = (-1 : ℝ) ^ k * Real.sin (w.re - (k : ℝ) * Real.pi) := by
        have h := Real.sin_add_int_mul_pi (w.re - (k : ℝ) * Real.pi) k; rwa [sub_add_cancel] at h
      rw [hshift, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      have hsin_nn : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_mem_Icc ⟨abs_nonneg _, hre_le.trans (by linarith [Real.pi_pos])⟩
      rcases le_total 0 (w.re - (k : ℝ) * Real.pi) with h0 | h0
      · rw [show w.re - (k : ℝ) * Real.pi = t from (abs_of_nonneg h0).symm, abs_of_nonneg hsin_nn]
      · rw [show w.re - (k : ℝ) * Real.pi = -t from by dsimp [t]; rw [abs_of_nonpos h0]; ring,
          Real.sin_neg, abs_neg, abs_of_nonneg hsin_nn]
    have hsin_low : (5 / 6 : ℝ) * δ ≤ Real.sin t := by
      rcases le_or_gt t 1 with ht1 | ht1
      · have hcube := Real.sin_ge_sub_cube (abs_nonneg (w.re - (k : ℝ) * Real.pi))
        have ht_nn : 0 ≤ t := abs_nonneg _
        have ht_sq : t ^ 2 ≤ 1 := by nlinarith
        calc (5 / 6 : ℝ) * δ ≤ (5 / 6 : ℝ) * t := by gcongr
          _ = t * (1 - 1 / 6) := by ring
          _ ≤ t * (1 - t ^ 2 / 6) := mul_le_mul_of_nonneg_left (by linarith) ht_nn
          _ = t - t ^ 3 / 6 := by ring
          _ ≤ Real.sin t := hcube
      · have hmono : Real.sin 1 ≤ Real.sin t := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
          ⟨by linarith [Real.pi_pos], hre_le⟩ ht1.le
        calc (5 / 6 : ℝ) * δ ≤ 5 / 6 := by nlinarith
          _ ≤ Real.sin 1 := by linarith [Real.sin_ge_sub_cube zero_le_one]
          _ ≤ Real.sin t := hmono
    exact hsin_low.trans (hsin_eq ▸ abs_sin_re_le_norm_sin w)

private lemma norm_cos_ge_of_forall_dist {L r : ℝ} (hL : 0 < L) (hr_pos : 0 < r)
    (hr_pi : r < Real.pi / (4 * L)) {ρ : ℂ}
    (hdist : ∀ k : ℤ, r ≤ dist ρ ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ)) :
    (5 / 6 : ℝ) * (r * L / Real.sqrt 2) ≤ ‖cos (ρ * L)‖ := by
  have hrew : cos (ρ * L) = -sin ((ρ - (Real.pi / (2 * L) : ℝ)) * L) := by
    have h := Complex.sin_sub_pi_div_two (ρ * L)
    rw [show ρ * L - (Real.pi : ℂ) / 2 = (ρ - ((Real.pi / (2 * L) : ℝ) : ℂ)) * L by
      push_cast; field_simp [hL.ne']] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  rw [hrew, norm_neg]
  refine norm_sin_ge_of_forall_dist hL hr_pos hr_pi fun k ↦ ?_
  have hd : dist (ρ - ((Real.pi / (2 * L) : ℝ) : ℂ)) (((k : ℝ) * Real.pi / L : ℝ) : ℂ) =
      dist ρ ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) := by
    rw [Complex.dist_eq, Complex.dist_eq]; congr 1; push_cast; ring
  exact hd ▸ hdist k

private lemma pi_div_le_dist_root {L : ℝ} (hL : 0 < L) (c : ℝ) {k₁ k₂ : ℤ} (hne : k₁ ≠ k₂) :
    Real.pi / L ≤ dist ((((k₁ : ℝ) + c) * Real.pi / L : ℝ) : ℂ)
      ((((k₂ : ℝ) + c) * Real.pi / L : ℝ) : ℂ) := by
  rw [Complex.dist_eq]
  have hsub : ((((k₁ : ℝ) + c) * Real.pi / L : ℝ) : ℂ) -
      ((((k₂ : ℝ) + c) * Real.pi / L : ℝ) : ℂ) =
      ((((k₁ : ℝ) - (k₂ : ℝ)) * (Real.pi / L) : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
  have hk : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  nlinarith [div_pos Real.pi_pos hL]

private lemma finsum_analyticOrderNatAt_eq_one_of_unique_simple_root {g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hg : AnalyticOnNhd ℂ g univ) (hz₀ : g z₀ = 0) (hd : deriv g z₀ ≠ 0)
    (huniq : ∀ z ∈ ball z₀ r \ {z₀}, g z ≠ 0) :
    (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt g z) = 1 := by
  have hord1 : analyticOrderAt g z₀ = 1 :=
    (hg z₀ trivial).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz₀ hd
  have hnat1 : analyticOrderNatAt g z₀ = 1 := by simp [analyticOrderNatAt, hord1]
  have hsum : (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt g z) =
      ∑ z ∈ ({z₀} : Finset ℂ), analyticOrderNatAt g z := by
    refine finsum_mem_eq_sum_of_subset _ (fun z hz ↦ ?_)
      (by simp [hr] : (↑({z₀} : Finset ℂ) : Set ℂ) ⊆ ball z₀ r)
    by_contra hne
    exact huniq z ⟨hz.1, Finset.mem_singleton.not.mp hne⟩
      (apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hz.2))
  exact hsum.trans ((Finset.sum_singleton _ _).trans hnat1)

private lemma finsum_analyticOrderNatAt_sin_ball {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hr_pi : r < Real.pi / (4 * L)) (k : ℤ) :
    (∑ᶠ z ∈ ball (((k : ℝ) * Real.pi / L : ℝ) : ℂ) r,
      analyticOrderNatAt (fun ρ ↦ sin (ρ * L)) z) = 1 := by
  set z₀ : ℂ := (((k : ℝ) * Real.pi / L : ℝ) : ℂ)
  have hg : AnalyticOnNhd ℂ (fun ρ ↦ sin (ρ * L)) univ :=
    analyticOnNhd_of_differentiable (Complex.differentiable_sin.comp
      (differentiable_id.mul_const (L : ℂ)))
  have hz₀ : sin (z₀ * L) = 0 := Complex.sin_eq_zero_iff.mpr
    ⟨k, by dsimp [z₀]; push_cast; field_simp [hL.ne']⟩
  have hderiv : deriv (fun ρ : ℂ ↦ sin (ρ * L)) z₀ = cos (z₀ * L) * L :=
    (hasDerivAt_mul_const (L : ℂ)).csin.deriv
  have hd_ne : deriv (fun ρ : ℂ ↦ sin (ρ * L)) z₀ ≠ 0 := by
    rw [hderiv]
    have hcos_ne : cos (z₀ * L) ≠ 0 := by
      rcases Complex.sin_eq_zero_iff_cos_eq.mp hz₀ with hc | hc <;> simp [hc]
    exact mul_ne_zero hcos_ne (Complex.ofReal_ne_zero.mpr hL.ne')
  refine finsum_analyticOrderNatAt_eq_one_of_unique_simple_root hr hg hz₀ hd_ne fun z hz h0 ↦ ?_
  obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp h0
  have hz_eq : z = (((m : ℝ) * Real.pi / L : ℝ) : ℂ) := by
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne')
    rw [hm]; push_cast; field_simp [hL.ne']
  rcases eq_or_ne m k with rfl | hne
  · exact hz.2 hz_eq
  · have hdist_ge := pi_div_le_dist_root hL 0 hne; simp only [add_zero] at hdist_ge
    have hpi_lt : r < Real.pi / L := hr_pi.trans (by
      rw [div_lt_div_iff₀ (by positivity) hL]; nlinarith [Real.pi_pos])
    rw [hz_eq] at hz; linarith [mem_ball.mp hz.1]

private lemma finsum_analyticOrderNatAt_cos_ball {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hr_pi : r < Real.pi / (4 * L)) (k : ℤ) :
    (∑ᶠ z ∈ ball ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) r,
      analyticOrderNatAt (fun ρ ↦ cos (ρ * L)) z) = 1 := by
  set z₀ : ℂ := ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ)
  have hg : AnalyticOnNhd ℂ (fun ρ ↦ cos (ρ * L)) univ :=
    analyticOnNhd_of_differentiable (Complex.differentiable_cos.comp
      (differentiable_id.mul_const (L : ℂ)))
  have hz₀ : cos (z₀ * L) = 0 := Complex.cos_eq_zero_iff.mpr
    ⟨k, by dsimp [z₀]; push_cast; field_simp [hL.ne']⟩
  have hderiv : deriv (fun ρ : ℂ ↦ cos (ρ * L)) z₀ = -sin (z₀ * L) * L :=
    (hasDerivAt_mul_const (L : ℂ)).ccos.deriv
  have hd_ne : deriv (fun ρ : ℂ ↦ cos (ρ * L)) z₀ ≠ 0 := by
    rw [hderiv]
    have hsin_ne : sin (z₀ * L) ≠ 0 := by
      rcases Complex.cos_eq_zero_iff_sin_eq.mp hz₀ with hs | hs <;> simp [hs]
    exact mul_ne_zero (neg_ne_zero.mpr hsin_ne) (Complex.ofReal_ne_zero.mpr hL.ne')
  refine finsum_analyticOrderNatAt_eq_one_of_unique_simple_root hr hg hz₀ hd_ne fun z hz h0 ↦ ?_
  obtain ⟨m, hm⟩ := Complex.cos_eq_zero_iff.mp h0
  have hz_eq : z = ((((m : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) := by
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne')
    rw [hm]; push_cast; field_simp [hL.ne']
  rcases eq_or_ne m k with rfl | hne
  · exact hz.2 hz_eq
  · have hdist_ge := pi_div_le_dist_root hL (1 / 2) hne
    have hpi_lt : r < Real.pi / L := hr_pi.trans (by
      rw [div_lt_div_iff₀ (by positivity) hL]; nlinarith [Real.pi_pos])
    rw [hz_eq] at hz; linarith [mem_ball.mp hz.1]

private lemma disjoint_closedBall_roots {L r : ℝ} (hL : 0 < L) (hr_pi : r < Real.pi / (4 * L))
    (c : ℝ) {k₁ k₂ : ℤ} (hne : k₁ ≠ k₂) :
    Disjoint (closedBall ((((k₁ : ℝ) + c) * Real.pi / L : ℝ) : ℂ) r)
      (closedBall ((((k₂ : ℝ) + c) * Real.pi / L : ℝ) : ℂ) r) := by
  refine Metric.closedBall_disjoint_closedBall ?_
  have h2r : r + r < Real.pi / L := by
    have : Real.pi / (4 * L) + Real.pi / (4 * L) < Real.pi / L := by
      rw [← add_div, div_lt_div_iff₀ (by positivity) hL]; nlinarith [Real.pi_pos]
    linarith
  exact h2r.trans_le (pi_div_le_dist_root hL c hne)

private lemma cut_balls_of_idx {L r : ℝ} (hL : 0 < L) (hr_pi : r < Real.pi / (4 * L))
    {m idx : ℝ} (hgap : (1 / 2 : ℝ) ≤ abs (m - |idx|)) :
    (‖((idx * Real.pi / L : ℝ) : ℂ)‖ < m * Real.pi / L ∧
      closedBall ((idx * Real.pi / L : ℝ) : ℂ) r ⊆ ball 0 (m * Real.pi / L)) ∨
    (m * Real.pi / L < ‖((idx * Real.pi / L : ℝ) : ℂ)‖ ∧
      Disjoint (closedBall ((idx * Real.pi / L : ℝ) : ℂ) r) (closedBall 0 (m * Real.pi / L))) := by
  set R : ℝ := m * Real.pi / L
  set z : ℝ := idx * Real.pi / L
  have hznorm : ‖(z : ℂ)‖ = |z| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have habs : |z| = |idx| * (Real.pi / L) := by
    dsimp [z]; rw [mul_div_assoc, abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
  have hgap' : Real.pi / (2 * L) ≤ abs (R - |z|) := by
    rw [habs, show R - |idx| * (Real.pi / L) = (m - |idx|) * (Real.pi / L) by dsimp [R]; ring,
      abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
    calc Real.pi / (2 * L) = (1 / 2 : ℝ) * (Real.pi / L) := by ring
      _ ≤ abs (m - |idx|) * (Real.pi / L) := by gcongr
  have hr_half : r < Real.pi / (2 * L) := hr_pi.trans (by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos])
  have hgap_pos : 0 < Real.pi / (2 * L) := div_pos Real.pi_pos (mul_pos zero_lt_two hL)
  rcases le_or_gt |z| R with hle | hgt
  · have hsub : Real.pi / (2 * L) ≤ R - |z| := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hgap'
    left
    refine ⟨by rw [hznorm]; linarith, fun w hw ↦ ?_⟩
    rw [mem_ball_zero_iff]
    have hdist := mem_closedBall.mp hw
    calc ‖w‖ ≤ dist w (z : ℂ) + ‖(z : ℂ)‖ := by
          simpa [dist_zero_right] using dist_triangle w (z : ℂ) 0
      _ ≤ r + |z| := by rw [hznorm]; gcongr
      _ < R := by linarith
  · have hsub : Real.pi / (2 * L) ≤ |z| - R := by
      rwa [abs_of_neg (sub_neg.mpr hgt), neg_sub] at hgap'
    right
    refine ⟨by rw [hznorm]; linarith, Metric.closedBall_disjoint_closedBall ?_⟩
    rw [dist_zero_right, hznorm]; linarith

private lemma cut_sin_balls {L r : ℝ} (hL : 0 < L) (hr_pi : r < Real.pi / (4 * L)) (R₀ : ℝ) :
    ∃ R > 0, R₀ ≤ R ∧ ∀ k : ℤ,
      (‖(((k : ℝ) * Real.pi / L : ℝ) : ℂ)‖ < R ∧
        closedBall (((k : ℝ) * Real.pi / L : ℝ) : ℂ) r ⊆ ball 0 R) ∨
      (R < ‖(((k : ℝ) * Real.pi / L : ℝ) : ℂ)‖ ∧
        Disjoint (closedBall (((k : ℝ) * Real.pi / L : ℝ) : ℂ) r) (closedBall 0 R)) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (max R₀ 0 * L / Real.pi)
  refine ⟨((M : ℝ) + 1 / 2) * Real.pi / L, by positivity, ?_, fun k ↦ cut_balls_of_idx hL hr_pi ?_⟩
  · have h1 : max R₀ 0 ≤ (M : ℝ) * Real.pi / L := by
      calc max R₀ 0 = (max R₀ 0 * L / Real.pi) * (Real.pi / L) := by
            field_simp [Real.pi_pos.ne', hL.ne']
        _ ≤ (M : ℝ) * (Real.pi / L) := by gcongr
        _ = (M : ℝ) * Real.pi / L := (mul_div_assoc _ _ _).symm
    exact (le_max_left R₀ 0).trans (h1.trans (by gcongr; linarith))
  · rcases le_or_gt |k| (M : ℤ) with hkM | hkM
    · have hk_le : |(k : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hkM
      exact (by linarith : (1 / 2 : ℝ) ≤ (M : ℝ) + 1 / 2 - |(k : ℝ)|).trans (le_abs_self _)
    · have hk_ge : (M : ℝ) + 1 ≤ |(k : ℝ)| := by
        exact_mod_cast (hkM : (M : ℤ) + 1 ≤ |k|)
      exact (by linarith : (1 / 2 : ℝ) ≤ |(k : ℝ)| - ((M : ℝ) + 1 / 2)).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)

private lemma cut_cos_balls {L r : ℝ} (hL : 0 < L) (hr_pi : r < Real.pi / (4 * L)) (R₀ : ℝ) :
    ∃ R > 0, R₀ ≤ R ∧ ∀ k : ℤ,
      (‖((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ)‖ < R ∧
        closedBall ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) r ⊆ ball 0 R) ∨
      (R < ‖((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ)‖ ∧
        Disjoint (closedBall ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) r) (closedBall 0 R)) := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (max R₀ 1 * L / Real.pi)
  let M : ℕ := M₀ + 1
  have hM_pos : 0 < (M : ℝ) := by positivity
  refine ⟨(M : ℝ) * Real.pi / L, by positivity, ?_, fun k ↦ cut_balls_of_idx hL hr_pi ?_⟩
  · have h1 : max R₀ 1 ≤ (M₀ : ℝ) * Real.pi / L := by
      calc max R₀ 1 = (max R₀ 1 * L / Real.pi) * (Real.pi / L) := by
            field_simp [Real.pi_pos.ne', hL.ne']
        _ ≤ (M₀ : ℝ) * (Real.pi / L) := by gcongr
        _ = (M₀ : ℝ) * Real.pi / L := (mul_div_assoc _ _ _).symm
    exact (le_max_left R₀ 1).trans (h1.trans (by dsimp [M]; gcongr; linarith))
  · have hne : 2 * (M : ℤ) - |2 * k + 1| ≠ 0 := by
      rcases le_or_gt 0 (2 * k + 1) with hk | hk
      · rw [abs_of_nonneg hk]; omega
      · rw [abs_of_neg hk]; omega
    have hn1 : (1 : ℝ) ≤ |((2 * (M : ℤ) - |2 * k + 1| : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne
    have hn_eq : ((2 * (M : ℤ) - |2 * k + 1| : ℤ) : ℝ) = 2 * ((M : ℝ) - |(k : ℝ) + 1 / 2|) := by
      push_cast
      rw [show (2 : ℝ) * (k : ℝ) + 1 = 2 * ((k : ℝ) + 1 / 2) by ring, abs_mul, abs_two]
      ring
    rw [hn_eq, abs_mul, abs_two] at hn1; linarith

/-! ### Shared Rouché and compactness engine -/

private lemma finsum_analyticOrderNatAt_mul_eq {h g : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hh : AnalyticOnNhd ℂ h (closedBall c r)) (hg : AnalyticOnNhd ℂ g (closedBall c r))
    (hh_ne : ∀ z ∈ closedBall c r, h z ≠ 0) (hg_ne : ∃ z ∈ closedBall c r, g z ≠ 0) :
    (∑ᶠ z ∈ ball c r, analyticOrderNatAt (fun w ↦ h w * g w) z) =
      ∑ᶠ z ∈ ball c r, analyticOrderNatAt g z := by
  obtain ⟨w₀, hw₀, hgw₀⟩ := hg_ne
  refine finsum_mem_congr rfl fun z hz ↦ ?_
  have hz_cl : z ∈ closedBall c r := ball_subset_closedBall hz
  have hh_top : analyticOrderAt h z ≠ ⊤ := by
    rw [(hh z hz_cl).analyticOrderAt_eq_zero.mpr (hh_ne z hz_cl)]; simp
  have hg_top : analyticOrderAt g z ≠ ⊤ :=
    hg.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected hw₀ hz_cl
      (by simp [(hg w₀ hw₀).analyticOrderAt_eq_zero.mpr hgw₀])
  have hmul : analyticOrderNatAt (h * g) z = analyticOrderNatAt h z + analyticOrderNatAt g z :=
    analyticOrderNatAt_mul (hh z hz_cl) (hg z hz_cl) hh_top hg_top
  have hhz0 : analyticOrderNatAt h z = 0 := by
    simp [analyticOrderNatAt, (hh z hz_cl).analyticOrderAt_eq_zero.mpr (hh_ne z hz_cl)]
  change analyticOrderNatAt (h * g) z = _; rw [hmul, hhz0, zero_add]

private theorem exists_close_zeros_of_strip_asymptotic
    {f : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {scale trig : ℂ → ℂ} {z_root : ℤ → ℂ} {L ε r_tail B₀ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hr_pos : 0 < r_tail) (hr_two : 2 * r_tail ≤ ε) (hB₀ : 0 < B₀)
    (hf_ana : AnalyticOnNhd ℂ f univ) (hF_ana : ∀ N, AnalyticOnNhd ℂ (F N) univ)
    (hscale_ana : AnalyticOnNhd ℂ scale univ) (hscale_ne : ∀ z : ℂ, z ≠ 0 → scale z ≠ 0)
    (htrig_ana : AnalyticOnNhd ℂ trig univ) (htrig_zero : ∀ k : ℤ, trig (z_root k * L) = 0)
    (hf_nz_im : ∃ N_im : ℕ, ∀ N ≥ N_im, ∀ ρ : ℂ, B₀ ≤ |ρ.im| → f ρ ≠ 0 ∧ F N ρ ≠ 0)
    (hstrip : ∃ C > 0, ∀ ρ : ℂ, |ρ.im| ≤ B₀ + r_tail → C ≤ ‖ρ‖ →
      ‖scale ρ * f ρ - trig (ρ * L)‖ ≤ C / ‖ρ‖)
    (hunif_strip : TendstoUniformlyOn (fun N ρ ↦ scale ρ * F N ρ)
      (fun ρ ↦ scale ρ * f ρ) atTop {ρ : ℂ | |ρ.im| ≤ B₀ + r_tail})
    (hunif_compact : ∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn F f atTop K)
    (htrig_low : ∀ ρ : ℂ, (∀ k : ℤ, r_tail ≤ dist ρ (z_root k)) →
      (5 / 6 : ℝ) * (r_tail * L / Real.sqrt 2) ≤ ‖trig (ρ * L)‖)
    (htrig_roots : ∀ k : ℤ,
      (∑ᶠ z ∈ ball (z_root k) r_tail, analyticOrderNatAt (fun ρ ↦ trig (ρ * L)) z) = 1)
    (hz_im : ∀ k : ℤ, (z_root k).im = 0)
    (hR_cut : ∀ R₀ : ℝ, ∃ R > 0, R₀ ≤ R ∧ ∀ k : ℤ,
      (‖z_root k‖ < R ∧ closedBall (z_root k) r_tail ⊆ ball 0 R) ∨
      (R < ‖z_root k‖ ∧ Disjoint (closedBall (z_root k) r_tail) (closedBall 0 R)))
    (hz_disj : ∀ k₁ k₂ : ℤ, k₁ ≠ k₂ →
      Disjoint (closedBall (z_root k₁) r_tail) (closedBall (z_root k₂) r_tail)) :
    ∃ N₀ : ℕ, ∃ R > 0, ∃ S : Finset ℂ, ∃ r : ℂ → ℝ,
      (∀ z ∈ S, z ∈ ball 0 R ∧ f z = 0 ∧ 0 < r z ∧ r z < ε ∧ closedBall z (r z) ⊆ ball 0 R) ∧
      (∀ z ∈ ball 0 R, f z = 0 → z ∈ S) ∧
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → Disjoint (closedBall z₁ (r z₁)) (closedBall z₂ (r z₂))) ∧
      (∀ k : ℤ, R < ‖z_root k‖ → Disjoint (closedBall (z_root k) r_tail) (closedBall 0 R)) ∧
      ∀ N ≥ N₀,
        (∀ z : ℂ, f z = 0 → ∃ w : ℂ, F N w = 0 ∧ dist w z < ε) ∧
        (∀ w : ℂ, F N w = 0 → ∃ z : ℂ, f z = 0 ∧ dist w z < ε) ∧
        (∀ z ∈ S, (∑ᶠ w ∈ ball z (r z), analyticOrderNatAt (F N) w) = analyticOrderNatAt f z) ∧
        (∀ k : ℤ, R < ‖z_root k‖ →
          (∑ᶠ w ∈ ball (z_root k) r_tail, analyticOrderNatAt (F N) w) = 1 ∧
          (∑ᶠ z ∈ ball (z_root k) r_tail, analyticOrderNatAt f z) = 1) ∧
        (∀ ρ : ℂ, (∀ z ∈ S, ρ ∉ ball z (r z)) →
          (∀ k : ℤ, R < ‖z_root k‖ → ρ ∉ ball (z_root k) r_tail) → f ρ ≠ 0 ∧ F N ρ ≠ 0) := by
  classical
  set c₀ : ℝ := (5 / 6 : ℝ) * (r_tail * L / Real.sqrt 2)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  obtain ⟨N_im, hN_im⟩ := hf_nz_im
  obtain ⟨C, hC_pos, hC_bd⟩ := hstrip
  set R₀ : ℝ := max 1 (max C (4 * C / c₀ + 1))
  obtain ⟨R, hR_pos, hR_ge, hR_dich⟩ := hR_cut R₀
  have hC_div_R : C / R < c₀ / 4 := by
    have h1 : 4 * C / c₀ < R := calc 4 * C / c₀ < 4 * C / c₀ + 1 := by linarith
      _ ≤ max C (4 * C / c₀ + 1) := le_max_right _ _
      _ ≤ R₀ := le_max_right _ _
      _ ≤ R := hR_ge
    rw [div_lt_div_iff₀ hR_pos (by norm_num)]; linarith [(div_lt_iff₀ hc₀).mp h1]
  have hR_ge_C : C ≤ R := ((le_max_left _ _).trans (le_max_right 1 _)).trans hR_ge
  obtain ⟨N_strip, hN_strip⟩ :=
    eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif_strip) (c₀ / 4) (by positivity))
  have hstrip_est : ∀ {N} (_ : N_strip ≤ N) {w : ℂ},
      |w.im| ≤ B₀ + r_tail → R ≤ ‖w‖ → (∀ k : ℤ, r_tail ≤ dist w (z_root k)) →
      ‖trig (w * L) - scale w * f w‖ < ‖trig (w * L)‖ ∧
      ‖trig (w * L) - scale w * F N w‖ < ‖trig (w * L)‖ ∧ f w ≠ 0 ∧ F N w ≠ 0 := by
    intro N hN w him hwR hdist
    have hlow := htrig_low w hdist
    have hC_w : C / ‖w‖ < c₀ / 4 :=
      (div_le_div_of_nonneg_left hC_pos.le hR_pos hwR).trans_lt hC_div_R
    have hbd1 : ‖trig (w * L) - scale w * f w‖ < c₀ / 4 := by
      rw [norm_sub_rev]; exact (hC_bd w him (hR_ge_C.trans hwR)).trans_lt hC_w
    have h2 := hN_strip N hN w him; rw [Complex.dist_eq] at h2
    have htri : ‖trig (w * L) - scale w * F N w‖ ≤
        ‖trig (w * L) - scale w * f w‖ + ‖scale w * f w - scale w * F N w‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (trig (w * L) - scale w * f w) (scale w * f w - scale w * F N w)
    have hbd2 : ‖trig (w * L) - scale w * F N w‖ < c₀ / 2 := by linarith
    have hf_pos : 0 < ‖scale w * f w‖ := by
      linarith [norm_sub_norm_le (trig (w * L)) (scale w * f w)]
    have hF_pos : 0 < ‖scale w * F N w‖ := by
      linarith [norm_sub_norm_le (trig (w * L)) (scale w * F N w)]
    exact ⟨by linarith, by linarith, right_ne_zero_of_mul (norm_pos_iff.mp hf_pos),
      right_ne_zero_of_mul (norm_pos_iff.mp hF_pos)⟩
  have hdist_out : ∀ {ρ : ℂ}, R ≤ ‖ρ‖ →
      (∀ k : ℤ, R < ‖z_root k‖ → ρ ∉ ball (z_root k) r_tail) →
      ∀ k : ℤ, r_tail ≤ dist ρ (z_root k) := fun {ρ} hρR htail_out k ↦ by
    rcases hR_dich k with ⟨_, hsub⟩ | ⟨hkR, _⟩
    · by_contra hlt; push Not at hlt
      linarith [mem_ball_zero_iff.mp (hsub (ball_subset_closedBall hlt))]
    · exact not_lt.mp (htail_out k hkR)
  have hf_sphere_R : ∀ ρ ∈ sphere (0 : ℂ) R, f ρ ≠ 0 := fun ρ hρ ↦ by
    rw [mem_sphere_zero_iff_norm] at hρ
    rcases le_or_gt B₀ |ρ.im| with him | him
    · exact (hN_im N_im le_rfl ρ him).1
    · refine (hstrip_est le_rfl (by linarith) hρ.ge (hdist_out hρ.ge fun k hk hm ↦ ?_)).2.2.1
      exact ((hR_dich k).resolve_left (fun h ↦ by linarith)).2.notMem_of_mem_left
        (ball_subset_closedBall hm) (mem_closedBall_zero_iff.mpr hρ.le)
  obtain ⟨a₀, ha₀, hfa₀⟩ :=
    TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero hR_pos.le hf_sphere_R
  obtain ⟨S, hS_mem, _⟩ :=
    (hf_ana.mono (subset_univ _)).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha₀ hfa₀
  let d_bd : ℝ := if h : S.Nonempty then S.inf' h (fun z ↦ (R - ‖z‖) / 2) else 1
  have hd_bd : 0 < d_bd := by
    dsimp [d_bd]; split_ifs with h
    · exact (Finset.lt_inf'_iff _).mpr fun z hz ↦ by
        linarith [mem_ball_zero_iff.mp ((hS_mem z).mp hz).1]
    · exact zero_lt_one
  let S_pairs := (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)
  let d_sep : ℝ := if h : S_pairs.Nonempty then S_pairs.inf' h (fun p ↦ dist p.1 p.2) / 3 else 1
  have hd_sep : 0 < d_sep := by
    dsimp [d_sep]; split_ifs with h
    · exact div_pos ((Finset.lt_inf'_iff _).mpr fun p hp ↦
        dist_pos.mpr (Finset.mem_filter.mp hp).2) (by norm_num)
    · exact zero_lt_one
  let r_in : ℝ := min (min (ε / 2) r_tail) (min d_bd d_sep)
  have hr_in_pos : 0 < r_in := by dsimp [r_in]; positivity
  have hr_in_lt_ε : r_in < ε :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hr_in_sub : ∀ z ∈ S, closedBall z r_in ⊆ ball 0 R := fun z hz w hw ↦ by
    rw [mem_ball_zero_iff]
    have hzd : dist w z ≤ r_in := mem_closedBall.mp hw
    have hr1 : r_in ≤ d_bd := (min_le_right _ _).trans (min_le_left _ _)
    have hbd : d_bd ≤ (R - ‖z‖) / 2 := by
      dsimp [d_bd]; split_ifs with h
      · exact Finset.inf'_le _ hz
      · exact absurd ⟨z, hz⟩ h
    have hzR := mem_ball_zero_iff.mp ((hS_mem z).mp hz).1
    calc ‖w‖ ≤ dist w z + ‖z‖ := by simpa [dist_zero_right] using dist_triangle w z 0
      _ ≤ r_in + ‖z‖ := by gcongr
      _ < R := by linarith
  have hr_in_disj : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
      Disjoint (closedBall z₁ r_in) (closedBall z₂ r_in) := fun z₁ hz₁ z₂ hz₂ hne ↦ by
    refine Metric.closedBall_disjoint_closedBall ?_
    have hp : (z₁, z₂) ∈ S_pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hne⟩
    have hsep : d_sep ≤ dist z₁ z₂ / 3 := by
      dsimp [d_sep]; split_ifs with h
      · exact div_le_div_of_nonneg_right (Finset.inf'_le _ hp) (by norm_num)
      · exact absurd ⟨(z₁, z₂), hp⟩ h
    have hr1 : r_in ≤ d_sep := (min_le_right _ _).trans (min_le_right _ _)
    linarith [dist_pos.mpr hne]
  let K : Set ℂ := closedBall (0 : ℂ) R \ ⋃ z ∈ S, ball z r_in
  have hK_compact : IsCompact K :=
    (isCompact_closedBall 0 R).diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  have hK_ne_zero : ∀ w ∈ K, f w ≠ 0 := by
    rintro w ⟨hw_cl, hw_not⟩ hw0
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hw_cl) with hw_lt | hw_eq
    · exact hw_not (mem_biUnion ((hS_mem w).mpr ⟨mem_ball_zero_iff.mpr hw_lt, hw0⟩)
        (mem_ball_self hr_in_pos))
    · exact hf_sphere_R w (mem_sphere_zero_iff_norm.mpr hw_eq) hw0
  have hK_nonempty : K.Nonempty := by
    refine ⟨(R : ℂ), mem_closedBall_zero_iff.mpr (by simp [abs_of_pos hR_pos]), ?_⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro z hz hmem
    have hlt := mem_ball_zero_iff.mp (hr_in_sub z hz (ball_subset_closedBall hmem))
    rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at hlt; linarith
  obtain ⟨w₀, hw₀, hw₀_min⟩ := hK_compact.exists_isMinOn hK_nonempty
    (hf_ana.mono (subset_univ _)).continuousOn.norm
  obtain ⟨N_comp, hN_comp⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
    (hunif_compact (closedBall 0 R) (isCompact_closedBall 0 R))) ‖f w₀‖
    (norm_pos_iff.mpr (hK_ne_zero w₀ hw₀)))
  refine ⟨max N_im (max N_strip N_comp), R, hR_pos, S, fun _ ↦ r_in,
    fun z hz ↦ ⟨((hS_mem z).mp hz).1, ((hS_mem z).mp hz).2, hr_in_pos, hr_in_lt_ε,
      hr_in_sub z hz⟩,
    fun z hz hfz ↦ (hS_mem z).mpr ⟨hz, hfz⟩, hr_in_disj,
    fun k hk ↦ ((hR_dich k).resolve_left (fun h ↦ by linarith)).2, fun N hN ↦ ?_⟩
  have hN_im' : N_im ≤ N := (le_max_left _ _).trans hN
  have hN_strip' : N_strip ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_comp' : N_comp ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hsphere_sub_K : ∀ z ∈ S, sphere z r_in ⊆ K := fun z hz w hw ↦ by
    refine ⟨ball_subset_closedBall (hr_in_sub z hz (sphere_subset_closedBall hw)), ?_⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro z' hz'
    rcases eq_or_ne z z' with rfl | hne
    · exact fun hmem ↦ by linarith [mem_sphere.mp hw, mem_ball.mp hmem]
    · exact fun hmem ↦ (hr_in_disj z hz z' hz' hne).notMem_of_mem_left
        (sphere_subset_closedBall hw) (ball_subset_closedBall hmem)
  have h_in_sphere : ∀ z ∈ S, ∀ w ∈ sphere z r_in, ‖f w - F N w‖ < ‖f w‖ := fun z hz w hw ↦ by
    have h1 := hN_comp N hN_comp' w (hsphere_sub_K z hz hw).1
    rw [Complex.dist_eq] at h1; exact h1.trans_le (hw₀_min (hsphere_sub_K z hz hw))
  have hmult_S : ∀ z ∈ S,
      (∑ᶠ w ∈ ball z r_in, analyticOrderNatAt (F N) w) = analyticOrderNatAt f z := fun z hz ↦ by
    have hrouche := TauCeti.rouche (hf_ana.mono (subset_univ _)) ((hF_ana N).mono (subset_univ _))
      (h_in_sphere z hz)
    have huniq_z : (∑ᶠ w ∈ ball z r_in, analyticOrderNatAt f w) = analyticOrderNatAt f z := by
      refine (finsum_mem_eq_sum_of_subset _ (fun w hw ↦ ?_)
        (by simp [hr_in_pos] : (↑({z} : Finset ℂ) : Set ℂ) ⊆ ball z r_in)).trans
        (Finset.sum_singleton _ _)
      by_contra hne
      have hwS : w ∈ S := (hS_mem w).mpr ⟨hr_in_sub z hz (ball_subset_closedBall hw.1),
        apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hw.2)⟩
      exact (hr_in_disj z hz w hwS (Ne.symm (Finset.mem_singleton.not.mp hne))).notMem_of_mem_left
        (ball_subset_closedBall hw.1) (mem_closedBall_self hr_in_pos.le)
    exact hrouche.symm.trans huniq_z
  have htail_ball_est : ∀ k : ℤ, R < ‖z_root k‖ →
      (∀ w ∈ closedBall (z_root k) r_tail, scale w ≠ 0) ∧
      (∀ w ∈ sphere (z_root k) r_tail,
        ‖trig (w * L) - scale w * f w‖ < ‖trig (w * L)‖ ∧
        ‖trig (w * L) - scale w * F N w‖ < ‖trig (w * L)‖ ∧ f w ≠ 0 ∧ F N w ≠ 0) := by
    intro k hk
    have hdisj := ((hR_dich k).resolve_left (fun h ↦ by linarith)).2
    refine ⟨fun w hw ↦ hscale_ne w fun hw0 ↦
        hdisj.notMem_of_mem_left hw (hw0 ▸ mem_closedBall_self hR_pos.le), fun w hw ↦ ?_⟩
    have hwc := sphere_subset_closedBall hw
    have him : |w.im| ≤ B₀ + r_tail := by
      have h1 : |w.im - (z_root k).im| ≤ dist w (z_root k) := by
        rw [Complex.dist_eq]; exact Complex.abs_im_le_norm (w - z_root k)
      rw [hz_im k, sub_zero] at h1; linarith [mem_closedBall.mp hwc]
    have hR_le : R ≤ ‖w‖ := by
      have hnot : w ∉ closedBall (0 : ℂ) R := fun hm ↦ hdisj.notMem_of_mem_left hwc hm
      rw [mem_closedBall_zero_iff, not_le] at hnot; exact hnot.le
    have hdist : ∀ k' : ℤ, r_tail ≤ dist w (z_root k') := fun k' ↦ by
      rcases eq_or_ne k' k with rfl | hne
      · exact (mem_sphere.mp hw).ge
      · by_contra hlt; push Not at hlt
        exact (hz_disj k k' hne.symm).notMem_of_mem_left hwc hlt.le
    exact hstrip_est hN_strip' him hR_le hdist
  have htrig_ana_cl : ∀ k : ℤ,
      AnalyticOnNhd ℂ (fun w ↦ trig (w * L)) (closedBall (z_root k) r_tail) := fun _ w _ ↦
    (htrig_ana (w * L) trivial).comp_of_eq (analyticAt_id.mul analyticAt_const) rfl
  have hf_mul_ana : ∀ k : ℤ,
      AnalyticOnNhd ℂ (fun w ↦ scale w * f w) (closedBall (z_root k) r_tail) := fun _ ↦
    (hscale_ana.mono (subset_univ _)).mul (hf_ana.mono (subset_univ _))
  have hFN_mul_ana : ∀ k : ℤ,
      AnalyticOnNhd ℂ (fun w ↦ scale w * F N w) (closedBall (z_root k) r_tail) := fun _ ↦
    (hscale_ana.mono (subset_univ _)).mul ((hF_ana N).mono (subset_univ _))
  have htail_eq : ∀ k : ℤ, R < ‖z_root k‖ →
      (∑ᶠ w ∈ ball (z_root k) r_tail, analyticOrderNatAt (F N) w) = 1 ∧
      (∑ᶠ z ∈ ball (z_root k) r_tail, analyticOrderNatAt f z) = 1 := fun k hk ↦ by
    obtain ⟨hscale_cl, hsphere⟩ := htail_ball_est k hk
    have hrf := TauCeti.rouche (htrig_ana_cl k) (hf_mul_ana k) fun w hw ↦ (hsphere w hw).1
    have hrFN := TauCeti.rouche (htrig_ana_cl k) (hFN_mul_ana k) fun w hw ↦ (hsphere w hw).2.1
    have hmem_sph : z_root k + (r_tail : ℂ) ∈ sphere (z_root k) r_tail := by
      simp [abs_of_pos hr_pos]
    have hmul_f := finsum_analyticOrderNatAt_mul_eq (hscale_ana.mono (subset_univ _))
      (hf_ana.mono (subset_univ _)) hscale_cl
      ⟨_, sphere_subset_closedBall hmem_sph, (hsphere _ hmem_sph).2.2.1⟩
    have hmul_FN := finsum_analyticOrderNatAt_mul_eq (hscale_ana.mono (subset_univ _))
      ((hF_ana N).mono (subset_univ _)) hscale_cl
      ⟨_, sphere_subset_closedBall hmem_sph, (hsphere _ hmem_sph).2.2.2⟩
    exact ⟨by rw [← hmul_FN, ← hrFN, htrig_roots k], by rw [← hmul_f, ← hrf, htrig_roots k]⟩
  have houtside : ∀ ρ : ℂ, (∀ z ∈ S, ρ ∉ ball z r_in) →
      (∀ k : ℤ, R < ‖z_root k‖ → ρ ∉ ball (z_root k) r_tail) → f ρ ≠ 0 ∧ F N ρ ≠ 0 := by
    intro ρ hS_out htail_out
    rcases le_or_gt B₀ |ρ.im| with him | him
    · exact hN_im N hN_im' ρ him
    · rcases le_or_gt ‖ρ‖ R with hρR | hρR
      · have hρK : ρ ∈ K := ⟨mem_closedBall_zero_iff.mpr hρR, by
          simpa only [mem_iUnion, exists_prop, not_exists, not_and] using hS_out⟩
        refine ⟨hK_ne_zero ρ hρK, fun hF0 ↦ ?_⟩
        have h1 := hN_comp N hN_comp' ρ hρK.1; rw [Complex.dist_eq, hF0, sub_zero] at h1
        have hmin : ‖f w₀‖ ≤ ‖f ρ‖ := hw₀_min hρK
        linarith
      · have h := hstrip_est hN_strip' (by linarith) hρR.le (hdist_out hρR.le htail_out)
        exact ⟨h.2.2.1, h.2.2.2⟩
  have htail_dist : ∀ {k : ℤ} {a b : ℂ},
      a ∈ ball (z_root k) r_tail → b ∈ ball (z_root k) r_tail → dist a b < ε := fun {k _ _} ha hb ↦
    (dist_triangle _ (z_root k) _).trans_lt
      ((add_lt_add (mem_ball.mp ha) (mem_ball'.mp hb)).trans_le (by linarith))
  refine ⟨?_, ?_, hmult_S, htail_eq, houtside⟩
  · intro z hfz
    by_cases hS_in : ∃ z₀ ∈ S, z ∈ ball z₀ r_in
    · rcases hS_in with ⟨z₀, hz₀, hz_ball⟩
      obtain ⟨w, hw_ball, hw0⟩ := (TauCeti.rouche_exists_eq_zero_iff (hf_ana.mono (subset_univ _))
        ((hF_ana N).mono (subset_univ _)) (h_in_sphere z₀ hz₀)).mp
        ⟨z₀, mem_ball_self hr_in_pos, ((hS_mem z₀).mp hz₀).2⟩
      have hz_eq : z = z₀ := by
        by_contra hne
        have hzS : z ∈ S := (hS_mem z).mpr ⟨hr_in_sub z₀ hz₀ (ball_subset_closedBall hz_ball), hfz⟩
        exact (hr_in_disj z₀ hz₀ z hzS (Ne.symm hne)).notMem_of_mem_left
          (ball_subset_closedBall hz_ball) (mem_closedBall_self hr_in_pos.le)
      exact ⟨w, hw0, hz_eq ▸ (mem_ball.mp hw_ball).trans hr_in_lt_ε⟩
    · push Not at hS_in
      by_cases htail_in : ∃ k : ℤ, R < ‖z_root k‖ ∧ z ∈ ball (z_root k) r_tail
      · rcases htail_in with ⟨k, hkR, hz_ball⟩
        obtain ⟨hscale_cl, hsphere⟩ := htail_ball_est k hkR
        obtain ⟨w, hw_ball, hw0⟩ := (TauCeti.rouche_exists_eq_zero_iff (htrig_ana_cl k)
          (hFN_mul_ana k) fun w hw ↦ (hsphere w hw).2.1).mp
          ⟨z_root k, mem_ball_self hr_pos, htrig_zero k⟩
        exact ⟨w, (mul_eq_zero.mp hw0).resolve_left (hscale_cl w (ball_subset_closedBall hw_ball)),
          htail_dist hw_ball hz_ball⟩
      · push Not at htail_in; exact absurd hfz (houtside z hS_in htail_in).1
  · intro w hw0
    by_cases hS_in : ∃ z₀ ∈ S, w ∈ ball z₀ r_in
    · rcases hS_in with ⟨z₀, hz₀, hw_ball⟩
      exact ⟨z₀, ((hS_mem z₀).mp hz₀).2, (mem_ball.mp hw_ball).trans hr_in_lt_ε⟩
    · push Not at hS_in
      by_cases htail_in : ∃ k : ℤ, R < ‖z_root k‖ ∧ w ∈ ball (z_root k) r_tail
      · rcases htail_in with ⟨k, hkR, hw_ball⟩
        obtain ⟨hscale_cl, hsphere⟩ := htail_ball_est k hkR
        obtain ⟨z, hz_ball, hz0⟩ := (TauCeti.rouche_exists_eq_zero_iff (htrig_ana_cl k)
          (hf_mul_ana k) fun z hz ↦ (hsphere z hz).1).mp
          ⟨z_root k, mem_ball_self hr_pos, htrig_zero k⟩
        exact ⟨z, (mul_eq_zero.mp hz0).resolve_left (hscale_cl z (ball_subset_closedBall hz_ball)),
          htail_dist hw_ball hz_ball⟩
      · push Not at htail_in; exact absurd hw0 (houtside w hS_in htail_in).2

/-! ### Public characteristic-zero closeness and multiplicity conservation theorems -/

private lemma r_tail_bounds {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    let r_tail := min (ε / 2) (Real.pi / (8 * L))
    0 < r_tail ∧ 2 * r_tail ≤ ε ∧ r_tail < Real.pi / (4 * L) ∧ r_tail < ε :=
  ⟨by positivity, by linarith [min_le_left (ε / 2) (Real.pi / (8 * L))],
    (min_le_right _ _).trans_lt (by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]),
    (min_le_left _ _).trans_lt (half_lt_self hε)⟩

private lemma exists_nsbfPhi_zeros_close_at {q : ℝ → ℝ} {L ε : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (hε : 0 < ε) :
    let r_tail := min (ε / 2) (Real.pi / (8 * L))
    ∃ N₀ : ℕ, ∃ R > 0, ∃ S : Finset ℂ, ∃ r : ℂ → ℝ,
      (∀ z ∈ S, z ∈ ball 0 R ∧ phiSol q z L = 0 ∧ 0 < r z ∧ r z < ε ∧
        closedBall z (r z) ⊆ ball 0 R) ∧
      (∀ z ∈ ball 0 R, phiSol q z L = 0 → z ∈ S) ∧
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
        Disjoint (closedBall z₁ (r z₁)) (closedBall z₂ (r z₂))) ∧
      (∀ k : ℤ, R < ‖((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ)‖ →
        Disjoint (closedBall ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) r_tail)
          (closedBall 0 R)) ∧
      ∀ N ≥ N₀,
        (∀ z : ℂ, phiSol q z L = 0 → ∃ w : ℂ, nsbfPhiPartial q N w L = 0 ∧ dist w z < ε) ∧
        (∀ w : ℂ, nsbfPhiPartial q N w L = 0 → ∃ z : ℂ, phiSol q z L = 0 ∧ dist w z < ε) ∧
        (∀ z ∈ S, (∑ᶠ w ∈ ball z (r z), analyticOrderNatAt (fun ρ ↦ nsbfPhiPartial q N ρ L) w) =
          analyticOrderNatAt (fun ρ ↦ phiSol q ρ L) z) ∧
        (∀ k : ℤ, R < ‖((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ)‖ →
          (∑ᶠ w ∈ ball ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) r_tail,
            analyticOrderNatAt (fun ρ ↦ nsbfPhiPartial q N ρ L) w) = 1 ∧
          (∑ᶠ z ∈ ball ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) r_tail,
            analyticOrderNatAt (fun ρ ↦ phiSol q ρ L) z) = 1) ∧
        (∀ ρ : ℂ, (∀ z ∈ S, ρ ∉ ball z (r z)) →
          (∀ k : ℤ, R < ‖((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ)‖ →
            ρ ∉ ball ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) r_tail) →
          phiSol q ρ L ≠ 0 ∧ nsbfPhiPartial q N ρ L ≠ 0) := by
  obtain ⟨hr_pos, hr_two, hr_pi, _⟩ := r_tail_bounds hL hε
  obtain ⟨B₀, hB₀, N_im, hN_im⟩ := exists_zero_free_high_im_phiSol hL hq
  obtain ⟨C, hC, hC_bd⟩ := exists_strip_asymptotic_phiSol_sinSol hL hq
    (B := B₀ + min (ε / 2) (Real.pi / (8 * L))) (by linarith)
  exact exists_close_zeros_of_strip_asymptotic
    (f := fun ρ ↦ phiSol q ρ L) (F := fun N ρ ↦ nsbfPhiPartial q N ρ L)
    (scale := fun _ ↦ (1 : ℂ)) (trig := cos)
    (z_root := fun k ↦ ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ))
    hL hε hr_pos hr_two hB₀
    (analyticOnNhd_of_differentiable (differentiable_phiSol hL hq (x := L) ⟨hL.le, le_rfl⟩))
    (fun N ↦ analyticOnNhd_of_differentiable (differentiable_nsbfPhiPartial q N L))
    (analyticOnNhd_of_differentiable (differentiable_const (1 : ℂ))) (fun _ _ ↦ one_ne_zero)
    (analyticOnNhd_of_differentiable Complex.differentiable_cos)
    (fun k ↦ Complex.cos_eq_zero_iff.mpr ⟨k, by push_cast; field_simp [hL.ne']⟩)
    ⟨N_im, hN_im⟩
    ⟨C, hC, fun ρ him hnorm ↦ by
      simpa only [one_mul] using (hC_bd ρ him hnorm L ⟨hL.le, le_rfl⟩).1⟩
    (by simpa only [one_mul] using tendstoUniformlyOn_strip_nsbfPhiPartial hL hq ⟨hL, le_rfl⟩ _)
    (fun K hK ↦ tendstoUniformlyOn_isCompact_nsbfPhiPartial hL hq ⟨hL, le_rfl⟩ hK)
    (fun ρ hdist ↦ norm_cos_ge_of_forall_dist hL hr_pos hr_pi hdist)
    (fun k ↦ finsum_analyticOrderNatAt_cos_ball hL hr_pos hr_pi k) (fun k ↦ by simp)
    (fun R₀ ↦ cut_cos_balls hL hr_pi R₀)
    (fun k₁ k₂ hne ↦ disjoint_closedBall_roots hL hr_pi (1 / 2) hne)

private lemma exists_nsbfSin_zeros_close_at {q : ℝ → ℝ} {L ε : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (hε : 0 < ε) :
    let r_tail := min (ε / 2) (Real.pi / (8 * L))
    ∃ N₀ : ℕ, ∃ R > 0, ∃ S : Finset ℂ, ∃ r : ℂ → ℝ,
      (∀ z ∈ S, z ∈ ball 0 R ∧ sinSol q z L = 0 ∧ 0 < r z ∧ r z < ε ∧
        closedBall z (r z) ⊆ ball 0 R) ∧
      (∀ z ∈ ball 0 R, sinSol q z L = 0 → z ∈ S) ∧
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
        Disjoint (closedBall z₁ (r z₁)) (closedBall z₂ (r z₂))) ∧
      (∀ k : ℤ, R < ‖(((k : ℝ) * Real.pi / L : ℝ) : ℂ)‖ →
        Disjoint (closedBall (((k : ℝ) * Real.pi / L : ℝ) : ℂ) r_tail) (closedBall 0 R)) ∧
      ∀ N ≥ N₀,
        (∀ z : ℂ, sinSol q z L = 0 → ∃ w : ℂ, nsbfSinPartial q N w L = 0 ∧ dist w z < ε) ∧
        (∀ w : ℂ, nsbfSinPartial q N w L = 0 → ∃ z : ℂ, sinSol q z L = 0 ∧ dist w z < ε) ∧
        (∀ z ∈ S, (∑ᶠ w ∈ ball z (r z), analyticOrderNatAt (fun ρ ↦ nsbfSinPartial q N ρ L) w) =
          analyticOrderNatAt (fun ρ ↦ sinSol q ρ L) z) ∧
        (∀ k : ℤ, R < ‖(((k : ℝ) * Real.pi / L : ℝ) : ℂ)‖ →
          (∑ᶠ w ∈ ball (((k : ℝ) * Real.pi / L : ℝ) : ℂ) r_tail,
            analyticOrderNatAt (fun ρ ↦ nsbfSinPartial q N ρ L) w) = 1 ∧
          (∑ᶠ z ∈ ball (((k : ℝ) * Real.pi / L : ℝ) : ℂ) r_tail,
            analyticOrderNatAt (fun ρ ↦ sinSol q ρ L) z) = 1) ∧
        (∀ ρ : ℂ, (∀ z ∈ S, ρ ∉ ball z (r z)) →
          (∀ k : ℤ, R < ‖(((k : ℝ) * Real.pi / L : ℝ) : ℂ)‖ →
            ρ ∉ ball (((k : ℝ) * Real.pi / L : ℝ) : ℂ) r_tail) →
          sinSol q ρ L ≠ 0 ∧ nsbfSinPartial q N ρ L ≠ 0) := by
  obtain ⟨hr_pos, hr_two, hr_pi, _⟩ := r_tail_bounds hL hε
  obtain ⟨B₀, hB₀, N_im, hN_im⟩ := exists_zero_free_high_im_sinSol hL hq
  obtain ⟨C, hC, hC_bd⟩ := exists_strip_asymptotic_phiSol_sinSol hL hq
    (B := B₀ + min (ε / 2) (Real.pi / (8 * L))) (by linarith)
  exact exists_close_zeros_of_strip_asymptotic
    (f := fun ρ ↦ sinSol q ρ L) (F := fun N ρ ↦ nsbfSinPartial q N ρ L)
    (scale := id) (trig := sin) (z_root := fun k ↦ (((k : ℝ) * Real.pi / L : ℝ) : ℂ))
    hL hε hr_pos hr_two hB₀
    (analyticOnNhd_of_differentiable (differentiable_sinSol hL hq (x := L) ⟨hL.le, le_rfl⟩))
    (fun N ↦ analyticOnNhd_of_differentiable (differentiable_nsbfSinPartial q N L))
    (analyticOnNhd_of_differentiable differentiable_id) (fun _ hz ↦ hz)
    (analyticOnNhd_of_differentiable Complex.differentiable_sin)
    (fun k ↦ Complex.sin_eq_zero_iff.mpr ⟨k, by push_cast; field_simp [hL.ne']⟩)
    ⟨N_im, hN_im⟩ ⟨C, hC, fun ρ him hnorm ↦ (hC_bd ρ him hnorm L ⟨hL.le, le_rfl⟩).2⟩
    (tendstoUniformlyOn_strip_mul_nsbfSinPartial hL hq _ (by linarith))
    (fun K hK ↦ tendstoUniformlyOn_isCompact_nsbfSinPartial hL hq ⟨hL, le_rfl⟩ hK)
    (fun ρ hdist ↦ norm_sin_ge_of_forall_dist hL hr_pos hr_pi hdist)
    (fun k ↦ finsum_analyticOrderNatAt_sin_ball hL hr_pos hr_pi k) (fun k ↦ by simp)
    (fun R₀ ↦ cut_sin_balls hL hr_pi R₀)
    (fun k₁ k₂ hne ↦ by simpa only [add_zero] using disjoint_closedBall_roots hL hr_pi 0 hne)

/-- Uniform characteristic-zero closeness and multiplicity conservation for $\varphi_N(\rho, L)$:
for every $\varepsilon > 0$, there exist a truncation threshold $N_0$, a cut radius $R > 0$, an
asymptotic disk radius $r_{\mathrm{tail}} \in (0, \varepsilon)$, a finite set $S$ of interior zeros
of $\varphi(\cdot, L)$ in $B(0, R)$ with pairwise disjoint closed isolating disks
$\overline{B}(z, r(z)) \subseteq B(0, R)$ ($0 < r(z) < \varepsilon$), such that for all
$N \ge N_0$: every zero of $\varphi(\cdot, L)$ lies within $\varepsilon$ of a zero of
$\varphi_N(\cdot, L)$ and conversely, multiplicities agree on each interior disk $B(z, r(z))$,
each asymptotic tail disk $B((k + 1/2)\pi / L, r_{\mathrm{tail}})$ ($\lvert z_k \rvert > R$)
contains exactly one simple zero of both $\varphi(\cdot, L)$ and $\varphi_N(\cdot, L)$, and
neither function vanishes outside these disks. -/
theorem exists_nsbfPhi_zeros_close {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ R > 0, ∃ r_tail > 0, ∃ S : Finset ℂ, ∃ r : ℂ → ℝ,
      r_tail < ε ∧
      (∀ z ∈ S, z ∈ ball 0 R ∧ phiSol q z L = 0 ∧ 0 < r z ∧ r z < ε ∧
        closedBall z (r z) ⊆ ball 0 R) ∧
      (∀ z ∈ ball 0 R, phiSol q z L = 0 → z ∈ S) ∧
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
        Disjoint (closedBall z₁ (r z₁)) (closedBall z₂ (r z₂))) ∧
      (∀ k : ℤ, R < ‖((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ)‖ →
        Disjoint (closedBall ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) r_tail)
          (closedBall 0 R)) ∧
      ∀ N ≥ N₀,
        (∀ z : ℂ, phiSol q z L = 0 → ∃ w : ℂ, nsbfPhiPartial q N w L = 0 ∧ dist w z < ε) ∧
        (∀ w : ℂ, nsbfPhiPartial q N w L = 0 → ∃ z : ℂ, phiSol q z L = 0 ∧ dist w z < ε) ∧
        (∀ z ∈ S, (∑ᶠ w ∈ ball z (r z), analyticOrderNatAt (fun ρ ↦ nsbfPhiPartial q N ρ L) w) =
          analyticOrderNatAt (fun ρ ↦ phiSol q ρ L) z) ∧
        (∀ k : ℤ, R < ‖((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ)‖ →
          (∑ᶠ w ∈ ball ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) r_tail,
            analyticOrderNatAt (fun ρ ↦ nsbfPhiPartial q N ρ L) w) = 1 ∧
          (∑ᶠ z ∈ ball ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) r_tail,
            analyticOrderNatAt (fun ρ ↦ phiSol q ρ L) z) = 1) ∧
        (∀ ρ : ℂ, (∀ z ∈ S, ρ ∉ ball z (r z)) →
          (∀ k : ℤ, R < ‖((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ)‖ →
            ρ ∉ ball ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) r_tail) →
          phiSol q ρ L ≠ 0 ∧ nsbfPhiPartial q N ρ L ≠ 0) := by
  obtain ⟨N₀, R, hR, S, r, hS, hS_all, hS_disj, htail_disj, hN⟩ :=
    exists_nsbfPhi_zeros_close_at hL hq hε
  obtain ⟨hr_pos, _, _, hr_lt⟩ := r_tail_bounds hL hε
  exact ⟨N₀, R, hR, min (ε / 2) (Real.pi / (8 * L)), hr_pos, S, r, hr_lt,
    hS, hS_all, hS_disj, htail_disj, hN⟩

/-- Uniform characteristic-zero closeness and multiplicity conservation for $S_N(\rho, L)$:
for every $\varepsilon > 0$, there exist a truncation threshold $N_0$, a cut radius $R > 0$, an
asymptotic disk radius $r_{\mathrm{tail}} \in (0, \varepsilon)$, a finite set $S$ of interior zeros
of $S(\cdot, L)$ in $B(0, R)$ with pairwise disjoint closed isolating disks
$\overline{B}(z, r(z)) \subseteq B(0, R)$ ($0 < r(z) < \varepsilon$), such that for all
$N \ge N_0$: every zero of $S(\cdot, L)$ lies within $\varepsilon$ of a zero of $S_N(\cdot, L)$
and conversely, multiplicities agree on each interior disk $B(z, r(z))$, each asymptotic tail
disk $B(k \pi / L, r_{\mathrm{tail}})$ ($\lvert k \pi / L \rvert > R$) contains exactly one
simple zero of both $S(\cdot, L)$ and $S_N(\cdot, L)$, and neither function vanishes outside these
disks. -/
theorem exists_nsbfSin_zeros_close {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ R > 0, ∃ r_tail > 0, ∃ S : Finset ℂ, ∃ r : ℂ → ℝ,
      r_tail < ε ∧
      (∀ z ∈ S, z ∈ ball 0 R ∧ sinSol q z L = 0 ∧ 0 < r z ∧ r z < ε ∧
        closedBall z (r z) ⊆ ball 0 R) ∧
      (∀ z ∈ ball 0 R, sinSol q z L = 0 → z ∈ S) ∧
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
        Disjoint (closedBall z₁ (r z₁)) (closedBall z₂ (r z₂))) ∧
      (∀ k : ℤ, R < ‖(((k : ℝ) * Real.pi / L : ℝ) : ℂ)‖ →
        Disjoint (closedBall (((k : ℝ) * Real.pi / L : ℝ) : ℂ) r_tail) (closedBall 0 R)) ∧
      ∀ N ≥ N₀,
        (∀ z : ℂ, sinSol q z L = 0 → ∃ w : ℂ, nsbfSinPartial q N w L = 0 ∧ dist w z < ε) ∧
        (∀ w : ℂ, nsbfSinPartial q N w L = 0 → ∃ z : ℂ, sinSol q z L = 0 ∧ dist w z < ε) ∧
        (∀ z ∈ S, (∑ᶠ w ∈ ball z (r z), analyticOrderNatAt (fun ρ ↦ nsbfSinPartial q N ρ L) w) =
          analyticOrderNatAt (fun ρ ↦ sinSol q ρ L) z) ∧
        (∀ k : ℤ, R < ‖(((k : ℝ) * Real.pi / L : ℝ) : ℂ)‖ →
          (∑ᶠ w ∈ ball (((k : ℝ) * Real.pi / L : ℝ) : ℂ) r_tail,
            analyticOrderNatAt (fun ρ ↦ nsbfSinPartial q N ρ L) w) = 1 ∧
          (∑ᶠ z ∈ ball (((k : ℝ) * Real.pi / L : ℝ) : ℂ) r_tail,
            analyticOrderNatAt (fun ρ ↦ sinSol q ρ L) z) = 1) ∧
        (∀ ρ : ℂ, (∀ z ∈ S, ρ ∉ ball z (r z)) →
          (∀ k : ℤ, R < ‖(((k : ℝ) * Real.pi / L : ℝ) : ℂ)‖ →
            ρ ∉ ball (((k : ℝ) * Real.pi / L : ℝ) : ℂ) r_tail) →
          sinSol q ρ L ≠ 0 ∧ nsbfSinPartial q N ρ L ≠ 0) := by
  obtain ⟨N₀, R, hR, S, r, hS, hS_all, hS_disj, htail_disj, hN⟩ :=
    exists_nsbfSin_zeros_close_at hL hq hε
  obtain ⟨hr_pos, _, _, hr_lt⟩ := r_tail_bounds hL hε
  exact ⟨N₀, R, hR, min (ε / 2) (Real.pi / (8 * L)), hr_pos, S, r, hr_lt,
    hS, hS_all, hS_disj, htail_disj, hN⟩

/-- Simultaneous uniform characteristic-zero closeness and multiplicity conservation for both
$\varphi_N(\rho, L)$ and $S_N(\rho, L)$: for every $\varepsilon > 0$, a single truncation
threshold $N_0 \in \mathbb{N}$ simultaneously delivers $\varepsilon$-closeness, absence of
extraneous zeros, interior multiplicity conservation, and simple asymptotic tail bijection for both
$\varphi_N(\cdot, L)$ and $S_N(\cdot, L)$. -/
theorem exists_nsbf_zeros_close {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ Rφ > 0, ∃ RS > 0, ∃ r_tail > 0,
      ∃ Sφ : Finset ℂ, ∃ rφ : ℂ → ℝ, ∃ SS : Finset ℂ, ∃ rS : ℂ → ℝ,
      r_tail < ε ∧
      (∀ z ∈ Sφ, z ∈ ball 0 Rφ ∧ phiSol q z L = 0 ∧ 0 < rφ z ∧ rφ z < ε ∧
        closedBall z (rφ z) ⊆ ball 0 Rφ) ∧
      (∀ z ∈ ball 0 Rφ, phiSol q z L = 0 → z ∈ Sφ) ∧
      (∀ z₁ ∈ Sφ, ∀ z₂ ∈ Sφ, z₁ ≠ z₂ →
        Disjoint (closedBall z₁ (rφ z₁)) (closedBall z₂ (rφ z₂))) ∧
      (∀ k : ℤ, Rφ < ‖((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ)‖ →
        Disjoint (closedBall ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) r_tail)
          (closedBall 0 Rφ)) ∧
      (∀ z ∈ SS, z ∈ ball 0 RS ∧ sinSol q z L = 0 ∧ 0 < rS z ∧ rS z < ε ∧
        closedBall z (rS z) ⊆ ball 0 RS) ∧
      (∀ z ∈ ball 0 RS, sinSol q z L = 0 → z ∈ SS) ∧
      (∀ z₁ ∈ SS, ∀ z₂ ∈ SS, z₁ ≠ z₂ →
        Disjoint (closedBall z₁ (rS z₁)) (closedBall z₂ (rS z₂))) ∧
      (∀ k : ℤ, RS < ‖(((k : ℝ) * Real.pi / L : ℝ) : ℂ)‖ →
        Disjoint (closedBall (((k : ℝ) * Real.pi / L : ℝ) : ℂ) r_tail) (closedBall 0 RS)) ∧
      ∀ N ≥ N₀,
        ((∀ z : ℂ, phiSol q z L = 0 →
            ∃ w : ℂ, nsbfPhiPartial q N w L = 0 ∧ dist w z < ε) ∧
          (∀ w : ℂ, nsbfPhiPartial q N w L = 0 →
            ∃ z : ℂ, phiSol q z L = 0 ∧ dist w z < ε) ∧
          (∀ z ∈ Sφ,
            (∑ᶠ w ∈ ball z (rφ z), analyticOrderNatAt (fun ρ ↦ nsbfPhiPartial q N ρ L) w) =
              analyticOrderNatAt (fun ρ ↦ phiSol q ρ L) z) ∧
          (∀ k : ℤ, Rφ < ‖((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ)‖ →
            (∑ᶠ w ∈ ball ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) r_tail,
              analyticOrderNatAt (fun ρ ↦ nsbfPhiPartial q N ρ L) w) = 1 ∧
            (∑ᶠ z ∈ ball ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) r_tail,
              analyticOrderNatAt (fun ρ ↦ phiSol q ρ L) z) = 1) ∧
          (∀ ρ : ℂ, (∀ z ∈ Sφ, ρ ∉ ball z (rφ z)) →
            (∀ k : ℤ, Rφ < ‖((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ)‖ →
              ρ ∉ ball ((((k : ℝ) + 1 / 2) * Real.pi / L : ℝ) : ℂ) r_tail) →
            phiSol q ρ L ≠ 0 ∧ nsbfPhiPartial q N ρ L ≠ 0)) ∧
        ((∀ z : ℂ, sinSol q z L = 0 →
            ∃ w : ℂ, nsbfSinPartial q N w L = 0 ∧ dist w z < ε) ∧
          (∀ w : ℂ, nsbfSinPartial q N w L = 0 →
            ∃ z : ℂ, sinSol q z L = 0 ∧ dist w z < ε) ∧
          (∀ z ∈ SS,
            (∑ᶠ w ∈ ball z (rS z), analyticOrderNatAt (fun ρ ↦ nsbfSinPartial q N ρ L) w) =
              analyticOrderNatAt (fun ρ ↦ sinSol q ρ L) z) ∧
          (∀ k : ℤ, RS < ‖(((k : ℝ) * Real.pi / L : ℝ) : ℂ)‖ →
            (∑ᶠ w ∈ ball (((k : ℝ) * Real.pi / L : ℝ) : ℂ) r_tail,
              analyticOrderNatAt (fun ρ ↦ nsbfSinPartial q N ρ L) w) = 1 ∧
            (∑ᶠ z ∈ ball (((k : ℝ) * Real.pi / L : ℝ) : ℂ) r_tail,
              analyticOrderNatAt (fun ρ ↦ sinSol q ρ L) z) = 1) ∧
          (∀ ρ : ℂ, (∀ z ∈ SS, ρ ∉ ball z (rS z)) →
            (∀ k : ℤ, RS < ‖(((k : ℝ) * Real.pi / L : ℝ) : ℂ)‖ →
              ρ ∉ ball (((k : ℝ) * Real.pi / L : ℝ) : ℂ) r_tail) →
            sinSol q ρ L ≠ 0 ∧ nsbfSinPartial q N ρ L ≠ 0)) := by
  obtain ⟨N₁, Rφ, hRφ, Sφ, rφ, hSφ, hSφ_all, hSφ_disj, htailφ_disj, hN₁⟩ :=
    exists_nsbfPhi_zeros_close_at hL hq hε
  obtain ⟨N₂, RS, hRS, SS, rS, hSS, hSS_all, hSS_disj, htailS_disj, hN₂⟩ :=
    exists_nsbfSin_zeros_close_at hL hq hε
  obtain ⟨hr_pos, _, _, hr_lt⟩ := r_tail_bounds hL hε
  exact ⟨max N₁ N₂, Rφ, hRφ, RS, hRS, min (ε / 2) (Real.pi / (8 * L)), hr_pos, Sφ, rφ, SS, rS,
    hr_lt, hSφ, hSφ_all, hSφ_disj, htailφ_disj, hSS, hSS_all, hSS_disj, htailS_disj,
    fun N hN ↦ ⟨hN₁ N ((le_max_left _ _).trans hN), hN₂ N ((le_max_right _ _).trans hN)⟩⟩

end SturmLiouville

end
