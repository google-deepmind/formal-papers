module

public import PaperLib.NumberTheory.LSeries.HeckeFactorAsymptotic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.NumberTheory.HeckeAnalytic.SecB_1
import TauCeti.Analysis.Contour.Residue.Rectangle

/-!
# Mellin–Riesz Gamma Integral and Stationary-Phase Contour Shift

This module defines the Mellin–Riesz Gamma integral
$$I_m(\psi, \sigma, y) := \frac{1}{2\pi} \int_{-\infty}^{\infty}
  \frac{W_\psi(\sigma + i t)\, y^{\sigma + i t}}{P_m(\sigma + i t)}\,\mathrm{d}t$$
attached to a primitive ray class character $\psi$ of an algebraic number field $K$, computes its
residues at nonpositive integer poles $s = -j$ ($0 \le j \le m$), and proves the unified
contour-shift and stationary-phase estimate `PaperLib.NumberField.exists_landauMellinIntegral_bound`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberField.landauMellinIntegral`: the Mellin–Riesz Gamma integral
  $I_m(\psi, \sigma, y)$.

## Main results

* `PaperLib.NumberField.residue_feFactor_mul_cpow_div_rieszDenom`: exact residue of
  $s \mapsto W_\psi(s) y^s / P_m(s)$ at $s = -j$ ($0 \le j \le m$).
* `PaperLib.NumberField.exists_landauMellinIntegral_bound`: unified contour-shift and
  stationary-phase remainder $O\bigl(y^{\frac{1}{2} - \frac{m + 1/2}{d}}\bigr)$ for $y \ge 1$.

## References

* E. Landau, *Über Ideale und Primideale in Idealklassen*, Math. Z. 2 (1918), 52–154.
* E. Landau, *Einführung in die elementare und analytische Theorie der algebraischen Zahlen und
  der Ideale*, 2nd ed., Chelsea Publishing Co., New York, 1949.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, Monografie Matematyczne
  57, PWN, Warsaw, 1974.
* Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, et al.,
  *The distribution of $k$-free ideals in ray class groups*, arXiv:2608.13509 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open CircleMethod Complex Filter HeckeAnalytic MeasureTheory PaperLib.ExponentialSum
  PaperLib.LSeries Real Set Topology
open TauCeti TauCeti.LFunctions

namespace PaperLib.NumberField

open _root_.LSeries (rieszDenom rieszDenom_def rieszDenom_eq_zero_iff norm_rieszDenom_ge_pow_abs_im)

section MellinRieszIntegral

variable {K : Type*} [Field K] [NumberField K]

/-- The **Mellin–Riesz Gamma integral** along $\mathrm{Re}(s) = \sigma$:
$$I_m(\psi, \sigma, y) := \frac{1}{2\pi} \int_{-\infty}^{\infty}
  \frac{W_\psi(\sigma + i t)\, y^{\sigma + i t}}{P_m(\sigma + i t)}\,\mathrm{d}t.$$ -/
noncomputable def landauMellinIntegral (ψ : PrimitiveRayClassCharacter K) (m : ℕ) (σ y : ℝ) :
    ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ *
    ∫ t : ℝ, (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I) *
        (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) /
      rieszDenom m ((σ : ℂ) + (t : ℂ) * I)

/-- Defining equation for `PaperLib.NumberField.landauMellinIntegral`. -/
theorem landauMellinIntegral_def (ψ : PrimitiveRayClassCharacter K) (m : ℕ) (σ y : ℝ) :
    landauMellinIntegral ψ m σ y =
      ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I) *
            (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) /
          rieszDenom m ((σ : ℂ) + (t : ℂ) * I) := by
  rw [landauMellinIntegral]

private lemma rieszDenom_ne_zero_of_re_ne_all {m : ℕ} {s : ℂ} (hs : ∀ j ≤ m, s.re ≠ -(j : ℝ)) :
    rieszDenom m s ≠ 0 := by
  rw [ne_eq, rieszDenom_eq_zero_iff]
  rintro ⟨j, hj, rfl⟩
  exact hs j hj (by simp)

private lemma rieszDenom_differentiable (m : ℕ) : Differentiable ℂ (rieszDenom m) := by
  have hfun : rieszDenom m = fun s ↦ ∏ j ∈ Finset.range (m + 1), (s + (j : ℂ)) := by
    ext s; exact rieszDenom_def m s
  rw [hfun]; fun_prop

private lemma feFactor_mul_cpow_div_rieszDenom_continuous_vert
    (ψ : PrimitiveRayClassCharacter K) (m : ℕ) {σ y : ℝ} (hy : 0 < y) (hσ1 : σ < 1)
    (hσ_ne : ∀ j ≤ m, σ ≠ -(j : ℝ)) :
    Continuous fun t : ℝ ↦
      (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I) *
        (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) /
      rieszDenom m ((σ : ℂ) + (t : ℂ) * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hline : ContinuousAt (fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I) t := by fun_prop
  have hfe : ContinuousAt (rayClassLFunctionData ψ).feFactor s :=
    (analyticAt_rayClassFeFactor_of_re_lt_one ψ (by simpa [s] using hσ1)).continuousAt
  have hpow : ContinuousAt (fun z : ℂ ↦ (y : ℂ) ^ z) s :=
    continuousAt_const_cpow (Complex.ofReal_ne_zero.mpr hy.ne')
  have hden : ContinuousAt (rieszDenom m) s := (rieszDenom_differentiable m).continuous.continuousAt
  have hden_ne : rieszDenom m s ≠ 0 :=
    rieszDenom_ne_zero_of_re_ne_all (fun j hj ↦ by simpa [s] using hσ_ne j hj)
  exact ContinuousAt.comp (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I)
    ((hfe.mul hpow).div hden hden_ne) hline

private lemma rpow_le_rpow_on_Icc {y a b Y₀ : ℝ} (hy1 : 1 ≤ y) (hyY : y ≤ Y₀) :
    y ^ a ≤ max 1 (Y₀ ^ (a - b)) * y ^ b := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy1
  rw [show y ^ a = y ^ (a - b) * y ^ b by rw [← Real.rpow_add hy0, sub_add_cancel]]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hy0.le b)
  rcases le_or_gt (a - b) 0 with hle | hgt
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hy1 hle).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow hy0.le hyY hgt.le).trans (le_max_right _ _)

private lemma integrableOn_Ioi_rpow_le {a q : ℝ} (ha : 0 < a) (hq : q < -1) :
    IntegrableOn (fun t : ℝ ↦ t ^ q) (Set.Ioi a) ∧
      ∫ t in Set.Ioi a, t ^ q ≤ -(a ^ (q + 1)) / (q + 1) := by
  have hq1 : q + 1 < 0 := by linarith
  have hbd : ∀ b : ℝ, a ≤ b → ∫ t in a..b, t ^ q ≤ -(a ^ (q + 1)) / (q + 1) := fun b hb ↦ by
    have hb_pos : 0 < b := lt_of_lt_of_le ha hb
    rw [integral_rpow (Or.inr ⟨hq.ne, fun h0 ↦ by
      rw [Set.uIcc_of_le hb] at h0; linarith [h0.1]⟩)]
    have hb_nn : 0 ≤ b ^ (q + 1) := (Real.rpow_pos_of_pos hb_pos _).le
    rw [← neg_div_neg_eq (b ^ (q + 1) - a ^ (q + 1)) (q + 1),
      ← neg_div_neg_eq (-(a ^ (q + 1))) (q + 1)]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ q) (Set.Ioi a) := by
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
        (-(a ^ (q + 1)) / (q + 1)) a (fun b : ℝ ↦ ?_) tendsto_id ?_
    · by_cases hb : a ≤ id b
      · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Set.Icc a (id b)) :=
          ContinuousOn.rpow continuousOn_id continuousOn_const
            fun t ht ↦ Or.inl (lt_of_lt_of_le ha ht.1).ne'
        exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      · rw [Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hb))]; exact integrableOn_empty
    · filter_upwards [eventually_ge_atTop a] with b hb
      simp only [id_eq]
      have hcongr : ∫ t in a..b, ‖t ^ q‖ = ∫ t in a..b, t ^ q := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hb] at ht
        exact Real.norm_of_nonneg (Real.rpow_nonneg (ha.le.trans ht.1) q)
      rw [hcongr]
      exact hbd b hb
  refine ⟨hint, le_of_tendsto
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hint tendsto_id) ?_⟩
  filter_upwards [eventually_ge_atTop a] with b hb
  simpa using hbd b hb

private lemma integrable_if_rpow_tail {T₀ M c p : ℝ} (hT₀ : 1 ≤ T₀) (hp : p < -1) :
    Integrable (fun t : ℝ ↦ if |t| ≤ T₀ then M else c * |t| ^ p) := by
  have hIcc : IntegrableOn (fun _ : ℝ ↦ M) (Set.Icc (-T₀) T₀) :=
    continuousOn_const.integrableOn_Icc
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀
  have hIoi : IntegrableOn (fun t : ℝ ↦ c * t ^ p) (Set.Ioi T₀) :=
    (integrableOn_Ioi_rpow_le hT₀_pos hp).1.const_mul c
  have hIio : IntegrableOn (fun t : ℝ ↦ c * |t| ^ p) (Set.Iio (-T₀)) := by
    have hcomp : IntegrableOn (fun t : ℝ ↦ c * (-t) ^ p) (Set.Iio (-T₀)) := by
      refine hIoi.comp_neg.mono_set fun t ht ↦ ?_
      change -t ∈ Set.Ioi T₀
      rw [Set.mem_Ioi]; rw [Set.mem_Iio] at ht; linarith
    refine hcomp.congr_fun (fun t ht ↦ ?_) measurableSet_Iio
    rw [Set.mem_Iio] at ht; rw [abs_of_neg (by linarith)]
  have hIoi_abs : IntegrableOn (fun t : ℝ ↦ c * |t| ^ p) (Set.Ioi T₀) :=
    hIoi.congr_fun (fun t ht ↦ by rw [abs_of_pos (lt_trans hT₀_pos ht)]) measurableSet_Ioi
  have htail : IntegrableOn (fun t : ℝ ↦ if |t| ≤ T₀ then M else c * |t| ^ p)
      (Set.Icc (-T₀) T₀)ᶜ := by
    have hcomp_eq : (Set.Icc (-T₀) T₀)ᶜ = Set.Iio (-T₀) ∪ Set.Ioi T₀ := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        not_and, not_le]
      constructor
      · intro h
        by_cases ht : t < -T₀
        · exact Or.inl ht
        · exact Or.inr (h (le_of_not_gt ht))
      · rintro (h | h) h1
        · linarith
        · exact h
    rw [hcomp_eq]
    refine (hIio.congr_fun (fun t ht ↦ ?_) measurableSet_Iio).union
      (hIoi_abs.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi)
    · rw [Set.mem_Iio] at ht
      have hlt : T₀ < |t| := by rw [abs_of_neg (by linarith)]; linarith
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)).symm
    · rw [Set.mem_Ioi] at ht
      have hlt : T₀ < |t| := by rw [abs_of_pos (lt_trans hT₀_pos ht)]; exact ht
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)).symm
  have hIcc_if : IntegrableOn (fun t : ℝ ↦ if |t| ≤ T₀ then M else c * |t| ^ p)
      (Set.Icc (-T₀) T₀) :=
    hIcc.congr_fun
      (fun t ht ↦ (ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr ⟨ht.1, ht.2⟩) h).symm)
      measurableSet_Icc
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-T₀) T₀)]
  exact hIcc_if.union htail

private lemma feFactor_mul_cpow_div_rieszDenom_integrable_and_bound
    (ψ : PrimitiveRayClassCharacter K) (m : ℕ) {σ : ℝ} (hσ1 : σ < 1)
    (hσ_ne : ∀ j ≤ m, σ ≠ -(j : ℝ))
    (hp : (Module.finrank ℚ K : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ) < -1) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {y : ℝ}, 0 < y →
      Integrable (fun t : ℝ ↦
        (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I) *
          (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) /
        rieszDenom m ((σ : ℂ) + (t : ℂ) * I)) ∧
      ‖landauMellinIntegral ψ m σ y‖ ≤ C₀ * y ^ σ := by
  set d := Module.finrank ℚ K
  set p := (d : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ)
  obtain ⟨_, c₂, T₀, _, hc₂, hT₀, hstrip⟩ := exists_feFactor_strip_bounds_rayClass ψ σ σ
  have hcont_Icc : ContinuousOn (fun t : ℝ ↦
      ‖(rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I) /
        rieszDenom m ((σ : ℂ) + (t : ℂ) * I)‖) (Set.Icc (-T₀) T₀) := by
    have h1 := feFactor_mul_cpow_div_rieszDenom_continuous_vert ψ m zero_lt_one hσ1 hσ_ne
    refine h1.norm.continuousOn.congr fun t _ ↦ by simp
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Icc
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨by linarith, by linarith⟩)
  let dom : ℝ → ℝ := fun t ↦ if |t| ≤ T₀ then M else c₂ * |t| ^ p
  have hdom_int : Integrable dom := integrable_if_rpow_tail hT₀ hp
  have hdom_nn : ∀ t : ℝ, 0 ≤ dom t := fun t ↦ by
    dsimp only [dom]; split_ifs
    · exact hM_nn
    · exact mul_nonneg hc₂.le (Real.rpow_nonneg (abs_nonneg t) p)
  let C₀ : ℝ := (2 * π)⁻¹ * ∫ t : ℝ, dom t
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (by positivity) (integral_nonneg hdom_nn)
  refine ⟨C₀, hC₀_nn, fun {y} hy ↦ ?_⟩
  have hpt : ∀ t : ℝ,
      ‖(rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I) *
          (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) /
        rieszDenom m ((σ : ℂ) + (t : ℂ) * I)‖ ≤ y ^ σ * dom t := fun t ↦ by
    have hy_norm : ‖(y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ = y ^ σ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp
    have hsplit : ‖(rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I) *
          (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) /
        rieszDenom m ((σ : ℂ) + (t : ℂ) * I)‖ =
        y ^ σ * ‖(rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I) /
          rieszDenom m ((σ : ℂ) + (t : ℂ) * I)‖ := by
      rw [mul_div_right_comm, norm_mul, hy_norm, mul_comm]
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hy.le σ)
    dsimp only [dom]
    by_cases ht : |t| ≤ T₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      simpa using hM t (abs_le.mp ht)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
      have hT₀_le : T₀ ≤ |t| := le_of_not_ge ht
      have htim_pos : 0 < |t| := lt_of_lt_of_le (zero_lt_one.trans_le hT₀) hT₀_le
      have hfe := (hstrip σ ⟨le_rfl, le_rfl⟩ t hT₀_le).2
      have hden : |t| ^ (m + 1) ≤ ‖rieszDenom m ((σ : ℂ) + (t : ℂ) * I)‖ := by
        simpa using norm_rieszDenom_ge_pow_abs_im m ((σ : ℂ) + (t : ℂ) * I)
      have hden_pos : 0 < |t| ^ (m + 1) := pow_pos htim_pos (m + 1)
      rw [norm_div]
      calc ‖(rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I)‖ /
            ‖rieszDenom m ((σ : ℂ) + (t : ℂ) * I)‖
          ≤ (c₂ * |t| ^ ((d : ℝ) * (1 / 2 - σ))) / |t| ^ (m + 1) :=
            div_le_div₀ (mul_nonneg hc₂.le (Real.rpow_nonneg (abs_nonneg t) _))
              hfe hden_pos hden
        _ = c₂ * |t| ^ p := by
            rw [mul_div_assoc, ← Real.rpow_natCast |t| (m + 1), ← Real.rpow_sub htim_pos]
            simp [p]
  have hint : Integrable (fun t : ℝ ↦
      (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I) *
        (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) /
      rieszDenom m ((σ : ℂ) + (t : ℂ) * I)) := by
    refine (hdom_int.const_mul (y ^ σ)).mono'
      (feFactor_mul_cpow_div_rieszDenom_continuous_vert ψ m hy hσ1 hσ_ne).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    have hnn : 0 ≤ y ^ σ * dom t := mul_nonneg (Real.rpow_nonneg hy.le σ) (hdom_nn t)
    simpa [Real.norm_of_nonneg hnn] using hpt t
  refine ⟨hint, ?_⟩
  rw [landauMellinIntegral_def, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc (2 * π)⁻¹ * ‖∫ t : ℝ, (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I) *
          (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / rieszDenom m ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ (2 * π)⁻¹ * ∫ t : ℝ, ‖(rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I) *
          (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / rieszDenom m ((σ : ℂ) + (t : ℂ) * I)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (2 * π)⁻¹ * ∫ t : ℝ, y ^ σ * dom t :=
        mul_le_mul_of_nonneg_left (integral_mono hint.norm (hdom_int.const_mul (y ^ σ)) hpt)
          (by positivity)
    _ = C₀ * y ^ σ := by
        rw [integral_const_mul]; dsimp only [C₀]; ring

/-- Exact residue of $s \mapsto W_\psi(s) y^s / P_m(s)$ at the simple pole $s = -j$ for
$0 \le j \le m$. -/
theorem residue_feFactor_mul_cpow_div_rieszDenom (ψ : PrimitiveRayClassCharacter K)
    {m j : ℕ} (hj : j ∈ Finset.range (m + 1)) {y : ℝ} (hy : 0 < y) :
    TauCeti.Contour.residue (fun s : ℂ ↦
        (rayClassLFunctionData ψ).feFactor s * (y : ℂ) ^ s / rieszDenom m s) (-(j : ℂ)) =
      ((rayClassLFunctionData ψ).feFactor (-(j : ℂ)) /
        ∏ k ∈ (Finset.range (m + 1)).erase j, (-(j : ℂ) + (k : ℂ))) *
        ((y ^ (-(j : ℝ)) : ℝ) : ℂ) := by
  let P : ℂ → ℂ := fun s ↦ ∏ k ∈ (Finset.range (m + 1)).erase j, (s + (k : ℂ))
  have hP_ne : P (-(j : ℂ)) ≠ 0 := by
    dsimp only [P]
    rw [Finset.prod_ne_zero_iff]
    intro k hk h0
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hre := congrArg Complex.re h0
    simp only [add_re, neg_re, natCast_re, zero_re] at hre
    have : (k : ℕ) = j := by exact_mod_cast (by linarith : (k : ℝ) = (j : ℝ))
    exact hkj this
  have hre_lt : (-(j : ℂ)).re < 1 := by simp; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hfe_an : AnalyticAt ℂ (rayClassLFunctionData ψ).feFactor (-(j : ℂ)) :=
    analyticAt_rayClassFeFactor_of_re_lt_one ψ hre_lt
  have hpow_an : AnalyticAt ℂ (fun s : ℂ ↦ (y : ℂ) ^ s) (-(j : ℂ)) :=
    (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).analyticAt _
  have hP_an : AnalyticAt ℂ P (-(j : ℂ)) := by
    have hdiff : Differentiable ℂ P := by dsimp only [P]; fun_prop
    exact hdiff.analyticAt _
  have hg_an : AnalyticAt ℂ
      (fun s : ℂ ↦ (rayClassLFunctionData ψ).feFactor s * (y : ℂ) ^ s / P s) (-(j : ℂ)) :=
    (hfe_an.mul hpow_an).div hP_an hP_ne
  have hfun_eq : (fun s : ℂ ↦
      (rayClassLFunctionData ψ).feFactor s * (y : ℂ) ^ s / rieszDenom m s) =
      fun s : ℂ ↦ ((rayClassLFunctionData ψ).feFactor s * (y : ℂ) ^ s / P s) /
        (s - (-(j : ℂ))) ^ (0 + 1) := by
    ext s
    have hprod : rieszDenom m s = (s - (-(j : ℂ))) * P s := by
      rw [rieszDenom_def, ← Finset.mul_prod_erase (Finset.range (m + 1)) (fun k ↦ s + (k : ℂ)) hj,
        sub_neg_eq_add]
    rw [hprod, pow_one, div_div, mul_comm (s - (-(j : ℂ))) (P s)]
  rw [hfun_eq, TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_an 0, iteratedDeriv_zero]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one]
  have hpow_eq : (y : ℂ) ^ (-(j : ℂ)) = ((y ^ (-(j : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hy.le]; push_cast; rfl
  rw [hpow_eq]
  change (rayClassLFunctionData ψ).feFactor (-(j : ℂ)) * ((y ^ (-(j : ℝ)) : ℝ) : ℂ) /
      P (-(j : ℂ)) = _
  dsimp only [P]
  ring

private lemma real_log_le_two_sqrt {t : ℝ} (ht : 1 ≤ t) : Real.log t ≤ 2 * t ^ (1 / 2 : ℝ) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h1 : Real.log (t ^ (1 / 2 : ℝ)) ≤ t ^ (1 / 2 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 _)).trans (by linarith)
  rw [Real.log_rpow ht0] at h1
  linarith

private lemma integral_add_tail_split {g : ℝ → ℂ} (hg : Integrable g) {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (h12 : T₁ ≤ T₂) :
    (∫ t : ℝ, g t) - (∫ t in (-T₁)..T₁, g t) =
      (∫ t in Set.Ioi T₂, g t) + (∫ t in T₁..T₂, g t) +
        (∫ t in Set.Ioi T₂, g (-t)) + (∫ t in T₁..T₂, g (-t)) := by
  have hsplit_all : ∫ t : ℝ, g t = (∫ t in Set.Iic (-T₁), g t) + ∫ t in Set.Ioi (-T₁), g t := by
    have h := integral_add_compl (measurableSet_Iic (a := -T₁)) hg
    rw [Set.compl_Iic] at h
    exact h.symm
  have hIoi_split : ∫ t in Set.Ioi (-T₁), g t =
      (∫ t in (-T₁)..T₁, g t) + ∫ t in Set.Ioi T₁, g t := by
    have hunion : Set.Ioi (-T₁) = Set.Ioc (-T₁) T₁ ∪ Set.Ioi T₁ := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor <;> intro h
      · exact le_or_gt t T₁ |>.imp (fun hle ↦ ⟨h, hle⟩) id
      · rcases h with ⟨h1, _⟩ | h1 <;> linarith
    have hdisj : Disjoint (Set.Ioc (-T₁) T₁) (Set.Ioi T₁) := by
      rw [Set.disjoint_left]; intro t ht1 ht2
      rw [Set.mem_Ioc] at ht1; rw [Set.mem_Ioi] at ht2; linarith
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hg.integrableOn hg.integrableOn,
      intervalIntegral.integral_of_le (by linarith)]
  have hsplit_Ioi (h : ℝ → ℂ) (hh : Integrable h) :
      ∫ t in Set.Ioi T₁, h t = (∫ t in T₁..T₂, h t) + ∫ t in Set.Ioi T₂, h t := by
    have hunion : Set.Ioi T₁ = Set.Ioc T₁ T₂ ∪ Set.Ioi T₂ := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor <;> intro hmem
      · exact le_or_gt t T₂ |>.imp (fun hle ↦ ⟨hmem, hle⟩) id
      · rcases hmem with ⟨h1, _⟩ | h1 <;> linarith
    have hdisj : Disjoint (Set.Ioc T₁ T₂) (Set.Ioi T₂) := by
      rw [Set.disjoint_left]; intro t ht1 ht2
      rw [Set.mem_Ioc] at ht1; rw [Set.mem_Ioi] at ht2; linarith
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hh.integrableOn hh.integrableOn,
      intervalIntegral.integral_of_le h12]
  have hIic_eq : ∫ t in Set.Iic (-T₁), g t = ∫ t in Set.Ioi T₁, g (-t) := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_neg_eq_self (fun t ↦ (Set.Iio (-T₁)).indicator g t),
      ← integral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht : T₁ < t
    · have ht' : -t < -T₁ := by linarith
      simp [Set.mem_Ioi.mpr ht, Set.mem_Iio.mpr ht']
    · have ht' : ¬ (-t < -T₁) := by linarith
      simp [ht, ht']
  have hneg_int : Integrable (fun t : ℝ ↦ g (-t)) := hg.comp_neg
  rw [hsplit_all, hIoi_split, hIic_eq, hsplit_Ioi g hg, hsplit_Ioi (fun t ↦ g (-t)) hneg_int]
  ring

private lemma landauSaddlePoint_pos {d : ℕ} (_hd : 1 ≤ d) {A y : ℝ} (hA : 0 < A) (hy : 0 < y) :
    0 < landauSaddlePoint d A y := by
  rw [landauSaddlePoint_def]; positivity

private lemma feFactor_div_rieszDenom_right_tail_bound
    (ψ : PrimitiveRayClassCharacter K) (m : ℕ) {σ T₀ : ℝ}
    (_hT₀ : 1 ≤ T₀) {C_E : ℝ} (hCE : 0 < C_E)
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) {E : ℂ → ℂ} {s₀ : ℝ} (hs₀ : |s₀| = 1)
    (hE_bd : ∀ t : ℝ, T₀ ≤ t → ‖E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)‖ ≤ C_E / t)
    (hE_eq : ∀ t : ℝ, T₀ ≤ t →
      (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
          rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) =
        c₀ * ((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ) : ℝ) *
          (((2 * π) ^ (-(Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
          ((t ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ)) : ℝ) : ℂ) *
          stdExp (s₀ * landauGammaPhase (Module.finrank ℚ K)
            (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t) *
          (1 + E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)))
    (hp : (Module.finrank ℚ K : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ) < -1) :
    ∃ K_R : ℝ, 0 ≤ K_R ∧ ∀ {y : ℝ}, 0 < y →
      Integrable (fun t : ℝ ↦
        (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
          (y : ℂ) ^ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
        rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)) →
      T₀ ≤ 2 * landauSaddlePoint (Module.finrank ℚ K)
        ((rayClassLFunctionData ψ).conductor : ℕ) y →
      ‖∫ t in Set.Ioi (2 * landauSaddlePoint (Module.finrank ℚ K)
          ((rayClassLFunctionData ψ).conductor : ℕ) y),
        (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
          (y : ℂ) ^ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
        rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)‖ ≤
      K_R * (y ^ σ * (landauSaddlePoint (Module.finrank ℚ K)
        ((rayClassLFunctionData ψ).conductor : ℕ) y) ^
        ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ))) := by
  set d := Module.finrank ℚ K
  set Nψ : ℕ := ((rayClassLFunctionData ψ).conductor : ℕ)
  set p := (d : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ)
  have hd1 : 1 ≤ d := Module.finrank_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hNψ_pos : (0 : ℝ) < (Nψ : ℝ) := Nat.cast_pos.mpr (rayClassLFunctionData ψ).conductor.pos
  let A : ℝ := ((Nψ : ℝ) ^ (1 / 2 - σ)) * (2 * π) ^ (-(d : ℝ) * (1 / 2 - σ))
  have hA_nn : 0 ≤ A := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnegp : 0 < -(2 : ℝ) ^ p / p :=
    div_pos_of_neg_of_neg (neg_neg_of_pos (Real.rpow_pos_of_pos two_pos _)) (by linarith)
  let K_R : ℝ := A * (4 / ((d : ℝ) * Real.log 2) * (2 : ℝ) ^ p + C_E * (-(2 : ℝ) ^ p / p))
  refine ⟨K_R, by positivity, fun {y} hy hg_int hT_le ↦ ?_⟩
  set t₀ := landauSaddlePoint d (Nψ : ℝ) y
  have ht₀_pos : 0 < t₀ := landauSaddlePoint_pos hd1 hNψ_pos hy
  let pref : ℂ := c₀ * (A : ℂ) * ((y ^ σ : ℝ) : ℂ)
  have hpref_norm : ‖pref‖ = A * y ^ σ := by
    dsimp only [pref]
    rw [norm_mul, norm_mul, hc₀, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hA_nn, Real.norm_of_nonneg (Real.rpow_nonneg hy.le σ)]
  let main : ℝ → ℂ := fun t ↦
    ((t ^ p : ℝ) : ℂ) * stdExp (s₀ * landauGammaPhase d (Nψ : ℝ) y t)
  let err : ℝ → ℂ := fun t ↦
    ((t ^ p : ℝ) : ℂ) * stdExp (s₀ * landauGammaPhase d (Nψ : ℝ) y t) *
      E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)
  have h_eq : ∀ t ∈ Set.Ioi (2 * t₀),
      (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
        (y : ℂ) ^ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
      rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) = pref * main t + pref * err t := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    have ht_ge : T₀ ≤ t := hT_le.trans ht.le
    rw [mul_div_right_comm, hE_eq t ht_ge]
    have hphase := cpow_mul_stdExp_landauGammaPhase_one (d := d) (σ := σ) (t := t) (s₀ := s₀)
      hNψ_pos hy
    have hA_c : (A : ℂ) = (((Nψ : ℝ) ^ (1 / 2 - σ) : ℝ) : ℂ) *
        (((2 * π) ^ (-(d : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) := by
      dsimp only [A]; push_cast; rfl
    dsimp only [pref, main, err]
    rw [hA_c]
    linear_combination (c₀ * ((Nψ : ℝ) ^ (1 / 2 - σ) : ℝ) *
      ((2 * π) ^ (-(d : ℝ) * (1 / 2 - σ)) : ℝ) * (t ^ p : ℝ) *
      (1 + E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I))) * hphase
  obtain ⟨hmain_int, hmain_bd⟩ :=
    norm_integral_rpow_mul_stdExp_landauGammaPhase_right hd1 hNψ_pos hy hp hs₀
  have hfull_int : IntegrableOn (fun t : ℝ ↦
      (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
        (y : ℂ) ^ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
      rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)) (Set.Ioi (2 * t₀)) :=
    hg_int.integrableOn
  have hpref_main_int : IntegrableOn (fun t ↦ pref * main t) (Set.Ioi (2 * t₀)) :=
    hmain_int.const_mul pref
  have herr_int : IntegrableOn (fun t ↦ pref * err t) (Set.Ioi (2 * t₀)) :=
    (hfull_int.sub hpref_main_int).congr_fun (fun t ht ↦ by
      simp only [Pi.sub_apply]; rw [h_eq t ht]; ring) measurableSet_Ioi
  have hsplit : ∫ t in Set.Ioi (2 * t₀),
        (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
          (y : ℂ) ^ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
        rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) =
      pref * (∫ t in Set.Ioi (2 * t₀), main t) + ∫ t in Set.Ioi (2 * t₀), pref * err t := by
    rw [setIntegral_congr_fun measurableSet_Ioi h_eq,
      integral_add hpref_main_int herr_int, integral_const_mul]
  obtain ⟨hrpow_int, hrpow_le⟩ :=
    integrableOn_Ioi_rpow_le (a := 2 * t₀) (q := p - 1) (by positivity) (by linarith)
  have herr_dom : IntegrableOn (fun t : ℝ ↦ (A * y ^ σ * C_E) * t ^ (p - 1)) (Set.Ioi (2 * t₀)) :=
    hrpow_int.const_mul _
  have herr_le : ‖∫ t in Set.Ioi (2 * t₀), pref * err t‖ ≤
      (A * y ^ σ * C_E) * (-(2 * t₀) ^ p / p) := by
    have hnorm_le : ∀ t ∈ Set.Ioi (2 * t₀), ‖pref * err t‖ ≤ (A * y ^ σ * C_E) * t ^ (p - 1) := by
      intro t ht
      rw [Set.mem_Ioi] at ht
      have ht_pos : 0 < t := lt_trans (by positivity) ht
      have hstd : ‖stdExp (s₀ * landauGammaPhase d (Nψ : ℝ) y t)‖ = 1 := by
        rw [stdExp_def, Complex.norm_exp]; simp
      have hEr := hE_bd t (hT_le.trans ht.le)
      rw [norm_mul, hpref_norm]
      dsimp only [err]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le p),
        hstd, mul_one]
      have hmul : A * y ^ σ * (t ^ p * ‖E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)‖) ≤
          A * y ^ σ * (t ^ p * (C_E / t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEr (Real.rpow_nonneg ht_pos.le p))
          (mul_nonneg hA_nn (Real.rpow_nonneg hy.le σ))
      refine hmul.trans_eq ?_
      rw [div_eq_mul_inv, ← Real.rpow_neg_one t, mul_comm C_E _, ← mul_assoc (t ^ p),
        ← Real.rpow_add ht_pos, sub_eq_add_neg]
      ring
    calc ‖∫ t in Set.Ioi (2 * t₀), pref * err t‖
        ≤ ∫ t in Set.Ioi (2 * t₀), ‖pref * err t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (2 * t₀), (A * y ^ σ * C_E) * t ^ (p - 1) :=
          setIntegral_mono_on herr_int.norm herr_dom measurableSet_Ioi hnorm_le
      _ = (A * y ^ σ * C_E) * ∫ t in Set.Ioi (2 * t₀), t ^ (p - 1) := integral_const_mul _ _
      _ ≤ (A * y ^ σ * C_E) * (-(2 * t₀) ^ p / p) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [sub_add_cancel] using hrpow_le
  have h2t₀ : (2 * t₀) ^ p = (2 : ℝ) ^ p * t₀ ^ p := Real.mul_rpow two_pos.le ht₀_pos.le
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖pref * ∫ t in Set.Ioi (2 * t₀), main t‖ ≤
      A * (4 / ((d : ℝ) * Real.log 2) * (2 : ℝ) ^ p) * (y ^ σ * t₀ ^ p) := by
    rw [norm_mul, hpref_norm]
    calc (A * y ^ σ) * ‖∫ t in Set.Ioi (2 * t₀), main t‖
        ≤ (A * y ^ σ) * (4 / ((d : ℝ) * Real.log 2) * (2 * t₀) ^ p) :=
          mul_le_mul_of_nonneg_left hmain_bd (mul_nonneg hA_nn (Real.rpow_nonneg hy.le σ))
      _ = _ := by rw [h2t₀]; ring
  have h2 : ‖∫ t in Set.Ioi (2 * t₀), pref * err t‖ ≤
      A * (C_E * (-(2 : ℝ) ^ p / p)) * (y ^ σ * t₀ ^ p) :=
    herr_le.trans_eq (by rw [h2t₀]; ring)
  exact (add_le_add h1 h2).trans_eq (by dsimp only [K_R]; ring)

private lemma feFactor_div_rieszDenom_saddle_bound
    (ψ : PrimitiveRayClassCharacter K) (m : ℕ) {σ T₀ : ℝ}
    (hT₀ : 1 ≤ T₀) {C_E : ℝ} (hCE : 0 < C_E)
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) {E : ℂ → ℂ} {s₀ : ℝ} (hs₀ : |s₀| = 1)
    (hE_bd : ∀ t : ℝ, T₀ ≤ t → ‖E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)‖ ≤ C_E / t)
    (hE_eq : ∀ t : ℝ, T₀ ≤ t →
      (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
          rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) =
        c₀ * ((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ) : ℝ) *
          (((2 * π) ^ (-(Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
          ((t ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ)) : ℝ) : ℂ) *
          stdExp (s₀ * landauGammaPhase (Module.finrank ℚ K)
            (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t) *
          (1 + E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)))
    (hp : (Module.finrank ℚ K : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ) < -1) :
    ∃ K_S : ℝ, 0 ≤ K_S ∧ ∀ {y : ℝ}, 0 < y →
      ContinuousOn (fun t : ℝ ↦
        (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
          (y : ℂ) ^ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
        rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I))
        (Set.Icc (landauSaddlePoint (Module.finrank ℚ K)
            ((rayClassLFunctionData ψ).conductor : ℕ) y / 2)
          (2 * landauSaddlePoint (Module.finrank ℚ K)
            ((rayClassLFunctionData ψ).conductor : ℕ) y)) →
      T₀ ≤ landauSaddlePoint (Module.finrank ℚ K)
        ((rayClassLFunctionData ψ).conductor : ℕ) y / 2 →
      ‖∫ t in (landauSaddlePoint (Module.finrank ℚ K)
            ((rayClassLFunctionData ψ).conductor : ℕ) y / 2)..
          (2 * landauSaddlePoint (Module.finrank ℚ K)
            ((rayClassLFunctionData ψ).conductor : ℕ) y),
        (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
          (y : ℂ) ^ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
        rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)‖ ≤
      K_S * (y ^ σ * (landauSaddlePoint (Module.finrank ℚ K)
        ((rayClassLFunctionData ψ).conductor : ℕ) y) ^
        ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ) + 1 / 2)) := by
  set d := Module.finrank ℚ K
  set Nψ : ℕ := ((rayClassLFunctionData ψ).conductor : ℕ)
  set p := (d : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ)
  have hd1 : 1 ≤ d := Module.finrank_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hNψ_pos : (0 : ℝ) < (Nψ : ℝ) := Nat.cast_pos.mpr (rayClassLFunctionData ψ).conductor.pos
  let A : ℝ := ((Nψ : ℝ) ^ (1 / 2 - σ)) * (2 * π) ^ (-(d : ℝ) * (1 / 2 - σ))
  have hA_nn : 0 ≤ A := by positivity
  let K_S : ℝ := A * (16 * Real.sqrt (π / (d : ℝ)) * (2 : ℝ) ^ (-p) +
    (3 / 2 : ℝ) * (2 : ℝ) ^ (1 - p) * C_E)
  refine ⟨K_S, by positivity, fun {y} hy hg_cont hT₁ ↦ ?_⟩
  set t₀ := landauSaddlePoint d (Nψ : ℝ) y
  have ht₀_pos : 0 < t₀ := landauSaddlePoint_pos hd1 hNψ_pos hy
  have ht₀_ge1 : 1 ≤ t₀ := by linarith
  have hhalf_pos : 0 < t₀ / 2 := by positivity
  have hab : t₀ / 2 ≤ 2 * t₀ := by linarith
  let pref : ℂ := c₀ * (A : ℂ) * ((y ^ σ : ℝ) : ℂ)
  have hpref_norm : ‖pref‖ = A * y ^ σ := by
    dsimp only [pref]
    rw [norm_mul, norm_mul, hc₀, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hA_nn, Real.norm_of_nonneg (Real.rpow_nonneg hy.le σ)]
  let main : ℝ → ℂ := fun t ↦
    ((t ^ p : ℝ) : ℂ) * stdExp (s₀ * landauGammaPhase d (Nψ : ℝ) y t)
  let err : ℝ → ℂ := fun t ↦
    ((t ^ p : ℝ) : ℂ) * stdExp (s₀ * landauGammaPhase d (Nψ : ℝ) y t) *
      E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)
  have h_eq : ∀ t ∈ Set.Icc (t₀ / 2) (2 * t₀),
      (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
        (y : ℂ) ^ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
      rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) = pref * main t + pref * err t := by
    intro t ht
    have ht_ge : T₀ ≤ t := hT₁.trans ht.1
    rw [mul_div_right_comm, hE_eq t ht_ge]
    have hphase := cpow_mul_stdExp_landauGammaPhase_one (d := d) (σ := σ) (t := t) (s₀ := s₀)
      hNψ_pos hy
    have hA_c : (A : ℂ) = (((Nψ : ℝ) ^ (1 / 2 - σ) : ℝ) : ℂ) *
        (((2 * π) ^ (-(d : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) := by
      dsimp only [A]; push_cast; rfl
    dsimp only [pref, main, err]
    rw [hA_c]
    linear_combination (c₀ * ((Nψ : ℝ) ^ (1 / 2 - σ) : ℝ) *
      ((2 * π) ^ (-(d : ℝ) * (1 / 2 - σ)) : ℝ) * (t ^ p : ℝ) *
      (1 + E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I))) * hphase
  have hmain_cont : ContinuousOn main (Set.Icc (t₀ / 2) (2 * t₀)) := by
    have hrpow : ContinuousOn (fun t : ℝ ↦ ((t ^ p : ℝ) : ℂ)) (Set.Icc (t₀ / 2) (2 * t₀)) :=
      Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow continuousOn_id continuousOn_const fun t ht ↦
          Or.inl (lt_of_lt_of_le hhalf_pos ht.1).ne')
    have hphase : ContinuousOn (fun t : ℝ ↦ stdExp (s₀ * landauGammaPhase d (Nψ : ℝ) y t))
        (Set.Icc (t₀ / 2) (2 * t₀)) := by
      have harg : ContinuousOn (fun t : ℝ ↦ s₀ * landauGammaPhase d (Nψ : ℝ) y t)
          (Set.Icc (t₀ / 2) (2 * t₀)) := by
        refine continuousOn_const.mul (ContinuousOn.div_const ?_ (2 * π))
        refine (continuousOn_id.mul continuousOn_const).sub ?_
        refine (continuousOn_const.mul continuousOn_id).mul ?_
        exact ContinuousOn.log (continuousOn_id.div_const _) fun t ht ↦
          div_ne_zero (lt_of_lt_of_le hhalf_pos ht.1).ne' (by positivity)
      exact continuous_stdExp.comp_continuousOn harg
    exact hrpow.mul hphase
  have hfull_int : IntervalIntegrable (fun t : ℝ ↦
      (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
        (y : ℂ) ^ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
      rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)) volume (t₀ / 2) (2 * t₀) :=
    (hg_cont.mono (Set.uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  have hpref_main_int : IntervalIntegrable (fun t ↦ pref * main t) volume (t₀ / 2) (2 * t₀) :=
    ((hmain_cont.const_mul pref).mono (Set.uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  have herr_int : IntervalIntegrable (fun t ↦ pref * err t) volume (t₀ / 2) (2 * t₀) :=
    (hfull_int.sub hpref_main_int).congr fun t ht ↦ by
      rw [Set.uIoc_of_le hab] at ht
      rw [h_eq t ⟨ht.1.le, ht.2⟩]; ring
  have hsplit : ∫ t in (t₀ / 2)..(2 * t₀),
        (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
          (y : ℂ) ^ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
        rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) =
      pref * (∫ t in (t₀ / 2)..(2 * t₀), main t) + ∫ t in (t₀ / 2)..(2 * t₀), pref * err t := by
    have hcongr : ∫ t in (t₀ / 2)..(2 * t₀),
          (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
            (y : ℂ) ^ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
          rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) =
        ∫ t in (t₀ / 2)..(2 * t₀), (pref * main t + pref * err t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hab] at ht
        exact h_eq t ht
    rw [hcongr, intervalIntegral.integral_add hpref_main_int herr_int,
      intervalIntegral.integral_const_mul]
  have hmain_bd := norm_integral_rpow_mul_stdExp_landauGammaPhase_saddle hd1 hNψ_pos hy
    (by linarith) (by linarith : p ≤ 0) hs₀
  have hhalf_p : (t₀ / 2) ^ p = (2 : ℝ) ^ (-p) * t₀ ^ p := by
    rw [div_eq_mul_inv, Real.mul_rpow ht₀_pos.le (by positivity), ← Real.rpow_neg_one (2 : ℝ),
      ← Real.rpow_mul two_pos.le, neg_one_mul, mul_comm]
  have herr_le : ‖∫ t in (t₀ / 2)..(2 * t₀), pref * err t‖ ≤
      A * ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 - p) * C_E) * (y ^ σ * t₀ ^ p) := by
    have hbound : ∀ t ∈ Set.uIcc (t₀ / 2) (2 * t₀),
        ‖pref * err t‖ ≤ A * y ^ σ * C_E * (t₀ / 2) ^ (p - 1) := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hhalf_pos ht.1
      have hstd : ‖stdExp (s₀ * landauGammaPhase d (Nψ : ℝ) y t)‖ = 1 := by
        rw [stdExp_def, Complex.norm_exp]; simp
      have hEr := hE_bd t (hT₁.trans ht.1)
      have hrpow_le : t ^ (p - 1) ≤ (t₀ / 2) ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos hhalf_pos ht.1 (by linarith)
      rw [norm_mul, hpref_norm]
      dsimp only [err]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le p),
        hstd, mul_one]
      have h1 : A * y ^ σ * (t ^ p * ‖E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)‖) ≤
          A * y ^ σ * (C_E * t ^ (p - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA_nn (Real.rpow_nonneg hy.le σ))
        have hmul := mul_le_mul_of_nonneg_left hEr (Real.rpow_nonneg ht_pos.le p)
        refine hmul.trans_eq ?_
        rw [div_eq_mul_inv, ← Real.rpow_neg_one t, mul_comm C_E _, ← mul_assoc (t ^ p),
          ← Real.rpow_add ht_pos, sub_eq_add_neg]
        ring
      exact h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le hCE.le)
        (mul_nonneg hA_nn (Real.rpow_nonneg hy.le σ))).trans_eq (by ring))
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      fun t ht ↦ hbound t (Set.uIoc_subset_uIcc ht)
    have hpow_half : (t₀ / 2) ^ (p - 1) = (2 : ℝ) ^ (1 - p) * t₀ ^ (p - 1) := by
      rw [div_eq_mul_inv, Real.mul_rpow ht₀_pos.le (by positivity), ← Real.rpow_neg_one (2 : ℝ),
        ← Real.rpow_mul two_pos.le, neg_one_mul, neg_sub, mul_comm]
    refine hnorm.trans_eq ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * t₀ - t₀ / 2), hpow_half]
    have ht0_split : t₀ ^ (p - 1) * t₀ = t₀ ^ p := by
      nth_rw 2 [← Real.rpow_one t₀]
      rw [← Real.rpow_add ht₀_pos, sub_add_cancel]
    calc A * y ^ σ * C_E * ((2 : ℝ) ^ (1 - p) * t₀ ^ (p - 1)) * (2 * t₀ - t₀ / 2)
        = A * (3 / 2 * (2 : ℝ) ^ (1 - p) * C_E) * (y ^ σ * (t₀ ^ (p - 1) * t₀)) := by ring
      _ = _ := by rw [ht0_split]
  have htp_le : y ^ σ * t₀ ^ p ≤ y ^ σ * t₀ ^ (p + 1 / 2) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht₀_ge1 (by linarith))
      (Real.rpow_nonneg hy.le σ)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖pref * ∫ t in (t₀ / 2)..(2 * t₀), main t‖ ≤
      A * (16 * Real.sqrt (π / (d : ℝ)) * (2 : ℝ) ^ (-p)) * (y ^ σ * t₀ ^ (p + 1 / 2)) := by
    rw [norm_mul, hpref_norm]
    calc (A * y ^ σ) * ‖∫ t in (t₀ / 2)..(2 * t₀), main t‖
        ≤ (A * y ^ σ) * (16 * Real.sqrt (π / (d : ℝ)) * (t₀ / 2) ^ p * t₀ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmain_bd (mul_nonneg hA_nn (Real.rpow_nonneg hy.le σ))
      _ = A * (16 * Real.sqrt (π / (d : ℝ)) * (2 : ℝ) ^ (-p)) *
            (y ^ σ * (t₀ ^ p * t₀ ^ (1 / 2 : ℝ))) := by rw [hhalf_p]; ring
      _ = _ := by rw [← Real.rpow_add ht₀_pos]
  have h2 : ‖∫ t in (t₀ / 2)..(2 * t₀), pref * err t‖ ≤
      A * ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 - p) * C_E) * (y ^ σ * t₀ ^ (p + 1 / 2)) :=
    herr_le.trans (mul_le_mul_of_nonneg_left htp_le (by positivity))
  exact (add_le_add h1 h2).trans_eq (by dsimp only [K_S]; ring)

private lemma feFactor_div_rieszDenom_left_regime_bound
    (ψ : PrimitiveRayClassCharacter K) (m : ℕ) {σ' T₀ : ℝ}
    (hT₀ : 1 ≤ T₀) {C_E : ℝ} (hCE : 0 < C_E)
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) {E : ℂ → ℂ} {s₀ : ℝ} (hs₀ : |s₀| = 1)
    (hE_bd : ∀ t : ℝ, T₀ ≤ t → ‖E ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)‖ ≤ C_E / t)
    (hE_eq : ∀ t : ℝ, T₀ ≤ t →
      (rayClassLFunctionData ψ).feFactor ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
          rieszDenom m ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) =
        c₀ * ((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ') : ℝ) *
          (((2 * π) ^ (-(Module.finrank ℚ K : ℝ) * (1 / 2 - σ')) : ℝ) : ℂ) *
          ((t ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ') - (m + 1 : ℝ)) : ℝ) : ℂ) *
          stdExp (s₀ * landauGammaPhase (Module.finrank ℚ K)
            (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t) *
          (1 + E ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)))
    (hp' : 0 ≤ (Module.finrank ℚ K : ℝ) * (1 / 2 - σ') - (m + 1 : ℝ)) :
    ∃ K_L : ℝ, 0 ≤ K_L ∧ ∀ {y : ℝ}, 0 < y →
      ContinuousOn (fun t : ℝ ↦
        (rayClassLFunctionData ψ).feFactor ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
          (y : ℂ) ^ ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
        rieszDenom m ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I))
        (Set.Icc T₀ (landauSaddlePoint (Module.finrank ℚ K)
          ((rayClassLFunctionData ψ).conductor : ℕ) y / 2)) →
      T₀ ≤ landauSaddlePoint (Module.finrank ℚ K)
        ((rayClassLFunctionData ψ).conductor : ℕ) y / 2 →
      ‖∫ t in T₀..(landauSaddlePoint (Module.finrank ℚ K)
          ((rayClassLFunctionData ψ).conductor : ℕ) y / 2),
        (rayClassLFunctionData ψ).feFactor ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
          (y : ℂ) ^ ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
        rieszDenom m ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)‖ ≤
      K_L * (y ^ σ' *
        ((landauSaddlePoint (Module.finrank ℚ K)
            ((rayClassLFunctionData ψ).conductor : ℕ) y / 2) ^
          ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ') - (m + 1 : ℝ)) +
         (landauSaddlePoint (Module.finrank ℚ K)
            ((rayClassLFunctionData ψ).conductor : ℕ) y / 2) ^ (1 / 2 : ℝ))) := by
  set d := Module.finrank ℚ K
  set Nψ : ℕ := ((rayClassLFunctionData ψ).conductor : ℕ)
  set p' := (d : ℝ) * (1 / 2 - σ') - (m + 1 : ℝ)
  have hd1 : 1 ≤ d := Module.finrank_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hNψ_pos : (0 : ℝ) < (Nψ : ℝ) := Nat.cast_pos.mpr (rayClassLFunctionData ψ).conductor.pos
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀
  let A : ℝ := ((Nψ : ℝ) ^ (1 / 2 - σ')) * (2 * π) ^ (-(d : ℝ) * (1 / 2 - σ'))
  have hA_nn : 0 ≤ A := by positivity
  let C_int : ℝ := if p' = 0 then 2 else p'⁻¹
  have hC_int_nn : 0 ≤ C_int := by
    dsimp only [C_int]; split_ifs
    · positivity
    · exact inv_nonneg.mpr hp'
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K_L : ℝ := A * (4 / ((d : ℝ) * Real.log 2) + C_E * C_int)
  refine ⟨K_L, by positivity, fun {y} hy hg_cont hT₁ ↦ ?_⟩
  set t₀ := landauSaddlePoint d (Nψ : ℝ) y
  set T₁ := t₀ / 2
  have hT₁_ge1 : 1 ≤ T₁ := hT₀.trans hT₁
  have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le hT₁_ge1
  let pref : ℂ := c₀ * (A : ℂ) * ((y ^ σ' : ℝ) : ℂ)
  have hpref_norm : ‖pref‖ = A * y ^ σ' := by
    dsimp only [pref]
    rw [norm_mul, norm_mul, hc₀, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hA_nn, Real.norm_of_nonneg (Real.rpow_nonneg hy.le σ')]
  let main : ℝ → ℂ := fun t ↦
    ((t ^ p' : ℝ) : ℂ) * stdExp (s₀ * landauGammaPhase d (Nψ : ℝ) y t)
  let err : ℝ → ℂ := fun t ↦
    ((t ^ p' : ℝ) : ℂ) * stdExp (s₀ * landauGammaPhase d (Nψ : ℝ) y t) *
      E ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)
  have h_eq : ∀ t ∈ Set.Icc T₀ T₁,
      (rayClassLFunctionData ψ).feFactor ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
        (y : ℂ) ^ ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
      rieszDenom m ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) = pref * main t + pref * err t := by
    intro t ht
    rw [mul_div_right_comm, hE_eq t ht.1]
    have hphase := cpow_mul_stdExp_landauGammaPhase_one (d := d) (σ := σ') (t := t) (s₀ := s₀)
      hNψ_pos hy
    have hA_c : (A : ℂ) = (((Nψ : ℝ) ^ (1 / 2 - σ') : ℝ) : ℂ) *
        (((2 * π) ^ (-(d : ℝ) * (1 / 2 - σ')) : ℝ) : ℂ) := by
      dsimp only [A]; push_cast; rfl
    dsimp only [pref, main, err]
    rw [hA_c]
    linear_combination (c₀ * ((Nψ : ℝ) ^ (1 / 2 - σ') : ℝ) *
      ((2 * π) ^ (-(d : ℝ) * (1 / 2 - σ')) : ℝ) * (t ^ p' : ℝ) *
      (1 + E ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I))) * hphase
  have hmain_cont : ContinuousOn main (Set.Icc T₀ T₁) := by
    have hrpow : ContinuousOn (fun t : ℝ ↦ ((t ^ p' : ℝ) : ℂ)) (Set.Icc T₀ T₁) :=
      Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow continuousOn_id continuousOn_const fun t ht ↦
          Or.inl (lt_of_lt_of_le hT₀_pos ht.1).ne')
    have hphase : ContinuousOn (fun t : ℝ ↦ stdExp (s₀ * landauGammaPhase d (Nψ : ℝ) y t))
        (Set.Icc T₀ T₁) := by
      have harg : ContinuousOn (fun t : ℝ ↦ s₀ * landauGammaPhase d (Nψ : ℝ) y t)
          (Set.Icc T₀ T₁) := by
        refine continuousOn_const.mul (ContinuousOn.div_const ?_ (2 * π))
        refine (continuousOn_id.mul continuousOn_const).sub ?_
        refine (continuousOn_const.mul continuousOn_id).mul ?_
        exact ContinuousOn.log (continuousOn_id.div_const _) fun t ht ↦
          div_ne_zero (lt_of_lt_of_le hT₀_pos ht.1).ne' (by positivity)
      exact continuous_stdExp.comp_continuousOn harg
    exact hrpow.mul hphase
  have hfull_int : IntervalIntegrable (fun t : ℝ ↦
      (rayClassLFunctionData ψ).feFactor ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
        (y : ℂ) ^ ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
      rieszDenom m ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)) volume T₀ T₁ :=
    (hg_cont.mono (Set.uIcc_of_le hT₁ ▸ Subset.rfl)).intervalIntegrable
  have hpref_main_int : IntervalIntegrable (fun t ↦ pref * main t) volume T₀ T₁ :=
    ((hmain_cont.const_mul pref).mono (Set.uIcc_of_le hT₁ ▸ Subset.rfl)).intervalIntegrable
  have herr_int : IntervalIntegrable (fun t ↦ pref * err t) volume T₀ T₁ :=
    (hfull_int.sub hpref_main_int).congr fun t ht ↦ by
      rw [Set.uIoc_of_le hT₁] at ht
      rw [h_eq t ⟨ht.1.le, ht.2⟩]; ring
  have hsplit : ∫ t in T₀..T₁,
        (rayClassLFunctionData ψ).feFactor ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
          (y : ℂ) ^ ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
        rieszDenom m ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) =
      pref * (∫ t in T₀..T₁, main t) + ∫ t in T₀..T₁, pref * err t := by
    have hcongr : ∫ t in T₀..T₁,
          (rayClassLFunctionData ψ).feFactor ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
            (y : ℂ) ^ ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
          rieszDenom m ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) =
        ∫ t in T₀..T₁, (pref * main t + pref * err t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hT₁] at ht
        exact h_eq t ht
    rw [hcongr, intervalIntegral.integral_add hpref_main_int herr_int,
      intervalIntegral.integral_const_mul]
  have hmain_bd := norm_integral_rpow_mul_stdExp_landauGammaPhase_left hd1 hNψ_pos hy
    hT₀ hT₁ le_rfl hp' hs₀
  have herr_int_bound : ∫ t in T₀..T₁, t ^ (p' - 1) ≤ C_int * (T₁ ^ p' + T₁ ^ (1 / 2 : ℝ)) := by
    rcases eq_or_lt_of_le hp' with hp0 | hp_pos
    · dsimp only [C_int]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hp0.symm h, ← hp0, zero_sub]
      have hint_inv : ∫ t in T₀..T₁, t ^ (-1 : ℝ) = Real.log (T₁ / T₀) := by
        simpa [Real.rpow_neg_one] using integral_inv_of_pos hT₀_pos hT₁_pos
      rw [hint_inv, Real.log_div hT₁_pos.ne' hT₀_pos.ne']
      have hlog_T₀ : 0 ≤ Real.log T₀ := Real.log_nonneg hT₀
      have hlog_T₁ := real_log_le_two_sqrt hT₁_ge1
      calc Real.log T₁ - Real.log T₀ ≤ Real.log T₁ := sub_le_self _ hlog_T₀
        _ ≤ 2 * T₁ ^ (1 / 2 : ℝ) := hlog_T₁
        _ ≤ 2 * (T₁ ^ (0 : ℝ) + T₁ ^ (1 / 2 : ℝ)) := by
            gcongr; exact le_add_of_nonneg_left (Real.rpow_nonneg hT₁_pos.le _)
    · dsimp only [C_int]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_pos.ne']
      rw [integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
        rw [Set.uIcc_of_le hT₁] at h0; linarith [h0.1]⟩), sub_add_cancel]
      have h1 : (T₁ ^ p' - T₀ ^ p') / p' ≤ T₁ ^ p' / p' :=
        div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hT₀_pos.le p']) hp_pos.le
      have h2 : T₁ ^ p' / p' = p'⁻¹ * T₁ ^ p' := by rw [div_eq_inv_mul]
      have h3 : 0 ≤ p'⁻¹ * T₁ ^ (1 / 2 : ℝ) :=
        mul_nonneg (inv_nonneg.mpr hp_pos.le) (Real.rpow_nonneg hT₁_pos.le _)
      linarith
  have herr_dom :
      IntervalIntegrable (fun t : ℝ ↦ (A * y ^ σ' * C_E) * t ^ (p' - 1)) volume T₀ T₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT₁]
    exact continuousOn_const.mul (ContinuousOn.rpow continuousOn_id continuousOn_const fun t ht ↦
      Or.inl (lt_of_lt_of_le hT₀_pos ht.1).ne')
  have herr_le : ‖∫ t in T₀..T₁, pref * err t‖ ≤
      A * (C_E * C_int) * (y ^ σ' * (T₁ ^ p' + T₁ ^ (1 / 2 : ℝ))) := by
    have hnorm_le : ∀ t ∈ Set.Icc T₀ T₁, ‖pref * err t‖ ≤ (A * y ^ σ' * C_E) * t ^ (p' - 1) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht.1
      have hstd : ‖stdExp (s₀ * landauGammaPhase d (Nψ : ℝ) y t)‖ = 1 := by
        rw [stdExp_def, Complex.norm_exp]; simp
      have hEr := hE_bd t ht.1
      rw [norm_mul, hpref_norm]
      dsimp only [err]
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le p'), hstd, mul_one]
      have hmul : A * y ^ σ' * (t ^ p' * ‖E ((σ' : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)‖) ≤
          A * y ^ σ' * (C_E * t ^ (p' - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA_nn (Real.rpow_nonneg hy.le σ'))
        have h1 := mul_le_mul_of_nonneg_left hEr (Real.rpow_nonneg ht_pos.le p')
        refine h1.trans_eq ?_
        rw [div_eq_mul_inv, ← Real.rpow_neg_one t, mul_comm C_E _, ← mul_assoc (t ^ p'),
          ← Real.rpow_add ht_pos, sub_eq_add_neg]
        ring
      exact hmul.trans_eq (by ring)
    calc ‖∫ t in T₀..T₁, pref * err t‖
        ≤ ∫ t in T₀..T₁, ‖pref * err t‖ := intervalIntegral.norm_integral_le_integral_norm hT₁
      _ ≤ ∫ t in T₀..T₁, (A * y ^ σ' * C_E) * t ^ (p' - 1) :=
          intervalIntegral.integral_mono_on hT₁ herr_int.norm herr_dom hnorm_le
      _ = (A * y ^ σ' * C_E) * ∫ t in T₀..T₁, t ^ (p' - 1) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (A * y ^ σ' * C_E) * (C_int * (T₁ ^ p' + T₁ ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left herr_int_bound (by positivity)
      _ = _ := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖pref * ∫ t in T₀..T₁, main t‖ ≤
      A * (4 / ((d : ℝ) * Real.log 2)) * (y ^ σ' * (T₁ ^ p' + T₁ ^ (1 / 2 : ℝ))) := by
    rw [norm_mul, hpref_norm]
    have hsum_le : T₁ ^ p' ≤ T₁ ^ p' + T₁ ^ (1 / 2 : ℝ) :=
      le_add_of_nonneg_right (Real.rpow_nonneg hT₁_pos.le _)
    calc (A * y ^ σ') * ‖∫ t in T₀..T₁, main t‖
        ≤ (A * y ^ σ') * (4 / ((d : ℝ) * Real.log 2) * T₁ ^ p') :=
          mul_le_mul_of_nonneg_left hmain_bd (mul_nonneg hA_nn (Real.rpow_nonneg hy.le σ'))
      _ ≤ (A * y ^ σ') * (4 / ((d : ℝ) * Real.log 2) * (T₁ ^ p' + T₁ ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
            (mul_nonneg hA_nn (Real.rpow_nonneg hy.le σ'))
      _ = _ := by ring
  exact (add_le_add h1 herr_le).trans_eq (by dsimp only [K_L]; ring)

private lemma feFactor_div_rieszDenom_horiz_bound
    (ψ : PrimitiveRayClassCharacter K) (m : ℕ) {σ' σ c₂_st T₀_st y : ℝ}
    (hσ'σ : σ' < σ) (hy_pos : 0 < y) (hc₂_st : 0 < c₂_st)
    (hstrip_st : ∀ τ ∈ Set.Icc σ' σ, ∀ t : ℝ, T₀_st ≤ |t| →
      ‖(rayClassLFunctionData ψ).feFactor ((τ : ℂ) + (t : ℂ) * I)‖ ≤
        c₂_st * |t| ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - τ)))
    {T₁ : ℝ} (hT₁_pos : 0 < T₁) (hT₁_st : T₀_st ≤ T₁) (s₀ : ℝ) (hs₀ : |s₀| = 1)
    (hT₁_eq_mul : T₁ = (π * (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^
      (-((Module.finrank ℚ K : ℝ)⁻¹))) * y ^ ((Module.finrank ℚ K : ℝ)⁻¹)) :
    ‖∫ τ in σ'..σ,
        (rayClassLFunctionData ψ).feFactor ((τ : ℂ) + ((s₀ * T₁ : ℝ) : ℂ) * I) *
          (y : ℂ) ^ ((τ : ℂ) + ((s₀ * T₁ : ℝ) : ℂ) * I) /
        rieszDenom m ((τ : ℂ) + ((s₀ * T₁ : ℝ) : ℂ) * I)‖ ≤
      (c₂_st * (σ - σ') * max
        ((π * (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^
          (-((Module.finrank ℚ K : ℝ)⁻¹))) ^
          ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ)))
        ((π * (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^
          (-((Module.finrank ℚ K : ℝ)⁻¹))) ^
          ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ') - (m + 1 : ℝ)))) *
        y ^ (1 / 2 - (m + 1 : ℝ) / (Module.finrank ℚ K : ℝ)) := by
  set d := Module.finrank ℚ K
  set Nψ : ℕ := ((rayClassLFunctionData ψ).conductor : ℕ)
  set p := (d : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ)
  set p' := (d : ℝ) * (1 / 2 - σ') - (m + 1 : ℝ)
  set baseH : ℝ := π * (Nψ : ℝ) ^ (-(d : ℝ)⁻¹)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hNψ_pos : (0 : ℝ) < (Nψ : ℝ) := Nat.cast_pos.mpr (rayClassLFunctionData ψ).conductor.pos
  have hbaseH_pos : 0 < baseH := by positivity
  have hbd_h : ∀ τ ∈ Set.uIcc σ' σ,
      ‖(rayClassLFunctionData ψ).feFactor ((τ : ℂ) + ((s₀ * T₁ : ℝ) : ℂ) * I) *
          (y : ℂ) ^ ((τ : ℂ) + ((s₀ * T₁ : ℝ) : ℂ) * I) /
        rieszDenom m ((τ : ℂ) + ((s₀ * T₁ : ℝ) : ℂ) * I)‖ ≤
        c₂_st * max (baseH ^ p) (baseH ^ p') * y ^ (1 / 2 - (m + 1 : ℝ) / (d : ℝ)) := by
    intro τ hτ
    rw [Set.uIcc_of_le hσ'σ.le] at hτ
    have him_eq : |s₀ * T₁| = T₁ := by rw [abs_mul, hs₀, one_mul, abs_of_pos hT₁_pos]
    have hT₁_st' : T₀_st ≤ |s₀ * T₁| := by rw [him_eq]; exact hT₁_st
    have hfe_bd := hstrip_st τ hτ (s₀ * T₁) hT₁_st'
    rw [him_eq] at hfe_bd
    have hden_ge : T₁ ^ (m + 1) ≤ ‖rieszDenom m ((τ : ℂ) + ((s₀ * T₁ : ℝ) : ℂ) * I)‖ := by
      simpa [him_eq] using norm_rieszDenom_ge_pow_abs_im m ((τ : ℂ) + ((s₀ * T₁ : ℝ) : ℂ) * I)
    have hpow_norm : ‖(y : ℂ) ^ ((τ : ℂ) + ((s₀ * T₁ : ℝ) : ℂ) * I)‖ = y ^ τ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]; simp
    have hden_pos : 0 < T₁ ^ (m + 1) := pow_pos hT₁_pos (m + 1)
    rw [norm_div, norm_mul, hpow_norm]
    have h1 : ‖(rayClassLFunctionData ψ).feFactor ((τ : ℂ) + ((s₀ * T₁ : ℝ) : ℂ) * I)‖ *
          y ^ τ / ‖rieszDenom m ((τ : ℂ) + ((s₀ * T₁ : ℝ) : ℂ) * I)‖ ≤
        (c₂_st * T₁ ^ ((d : ℝ) * (1 / 2 - τ))) * y ^ τ / T₁ ^ (m + 1) :=
      div_le_div₀ (mul_nonneg (mul_nonneg hc₂_st.le (Real.rpow_nonneg hT₁_pos.le _))
        (Real.rpow_nonneg hy_pos.le τ)) (mul_le_mul_of_nonneg_right hfe_bd
        (Real.rpow_nonneg hy_pos.le τ)) hden_pos hden_ge
    set q : ℝ := (d : ℝ) * (1 / 2 - τ) - (m + 1 : ℝ)
    have hq_eq : T₁ ^ ((d : ℝ) * (1 / 2 - τ)) / T₁ ^ (m + 1) = T₁ ^ q := by
      rw [← Real.rpow_natCast T₁ (m + 1), ← Real.rpow_sub hT₁_pos]
      push_cast; rfl
    have h2 : (c₂_st * T₁ ^ ((d : ℝ) * (1 / 2 - τ))) * y ^ τ / T₁ ^ (m + 1) =
        c₂_st * baseH ^ q * y ^ (1 / 2 - (m + 1 : ℝ) / (d : ℝ)) := by
      have hexp : τ + (d : ℝ)⁻¹ * q = 1 / 2 - (m + 1 : ℝ) / (d : ℝ) := by
        dsimp only [q]; field_simp [hd_pos.ne']; ring
      calc (c₂_st * T₁ ^ ((d : ℝ) * (1 / 2 - τ))) * y ^ τ / T₁ ^ (m + 1)
          = c₂_st * (y ^ τ * (T₁ ^ ((d : ℝ) * (1 / 2 - τ)) / T₁ ^ (m + 1))) := by ring
        _ = c₂_st * (y ^ τ * T₁ ^ q) := by rw [hq_eq]
        _ = c₂_st * (y ^ τ * (baseH ^ q * y ^ ((d : ℝ)⁻¹ * q))) := by
              rw [hT₁_eq_mul, Real.mul_rpow hbaseH_pos.le (Real.rpow_nonneg hy_pos.le _),
                ← Real.rpow_mul hy_pos.le]
        _ = c₂_st * baseH ^ q * (y ^ τ * y ^ ((d : ℝ)⁻¹ * q)) := by ring
        _ = c₂_st * baseH ^ q * y ^ (1 / 2 - (m + 1 : ℝ) / (d : ℝ)) := by
              rw [← Real.rpow_add hy_pos, hexp]
    have hq_bounds : p ≤ q ∧ q ≤ p' := by
      dsimp only [p, p', q]; constructor <;> nlinarith [hτ.1, hτ.2]
    have hbase_le : baseH ^ q ≤ max (baseH ^ p) (baseH ^ p') := by
      rcases le_or_gt baseH 1 with hb1 | hb1
      · exact (Real.rpow_le_rpow_of_exponent_ge hbaseH_pos hb1 hq_bounds.1).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_le hb1.le hq_bounds.2).trans (le_max_right _ _)
    refine h1.trans (h2.symm ▸ ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase_le hc₂_st.le)
      (Real.rpow_nonneg hy_pos.le _)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    fun τ hτ ↦ hbd_h τ (Set.uIoc_subset_uIcc hτ)).trans_eq ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hσ'σ.le)]
  ring

/-- **Unified contour-shift and stationary-phase bound for `landauMellinIntegral`**:
for $K$ of degree $d = [K : \mathbb{Q}] \ge 1$, $\psi$ a primitive ray class character of $K$,
$m \in \mathbb{N}$, and $\sigma' < \sigma < 1$ avoiding $\{-(j : \mathbb{R}) \mid 0 \le j \le m\}$
with $p = d(\frac{1}{2} - \sigma) - (m + 1) < -1$ and
$p' = d(\frac{1}{2} - \sigma') - (m + 1) \ge 0$, subtracting the residues at poles in
$(\sigma', \sigma)$ leaves a remainder $O\bigl(y^{\frac{1}{2} - \frac{m + 1/2}{d}}\bigr)$
for all $y \ge 1$. -/
theorem exists_landauMellinIntegral_bound (ψ : PrimitiveRayClassCharacter K) (m : ℕ)
    {σ' σ : ℝ} (hσ'σ : σ' < σ) (hσ1 : σ < 1)
    (hσ_ne : ∀ j ≤ m, σ ≠ -(j : ℝ)) (hσ'_ne : ∀ j ≤ m, σ' ≠ -(j : ℝ))
    (hp : (Module.finrank ℚ K : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ) < -1)
    (hp' : 0 ≤ (Module.finrank ℚ K : ℝ) * (1 / 2 - σ') - (m + 1 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {y : ℝ}, 1 ≤ y →
      ‖landauMellinIntegral ψ m σ y -
          ∑ ρ ∈ ((Finset.range (m + 1)).filter
              (fun j : ℕ ↦ σ' < -(j : ℝ) ∧ -(j : ℝ) < σ)).image (fun j : ℕ ↦ -(j : ℂ)),
            TauCeti.Contour.residue (fun s : ℂ ↦
              (rayClassLFunctionData ψ).feFactor s * (y : ℂ) ^ s / rieszDenom m s) ρ‖ ≤
        C * y ^ (1 / 2 - (m + 1 / 2 : ℝ) / (Module.finrank ℚ K : ℝ)) := by
  set d := Module.finrank ℚ K
  set Nψ : ℕ := ((rayClassLFunctionData ψ).conductor : ℕ)
  set p := (d : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ)
  set p' := (d : ℝ) * (1 / 2 - σ') - (m + 1 : ℝ)
  set e : ℝ := 1 / 2 - (m + 1 / 2 : ℝ) / (d : ℝ)
  have hd1 : 1 ≤ d := Module.finrank_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hNψ_pos : (0 : ℝ) < (Nψ : ℝ) := Nat.cast_pos.mpr (rayClassLFunctionData ψ).conductor.pos
  have hσ'_exp : σ' + 1 / (2 * (d : ℝ)) ≤ e := by
    have h1 : (d : ℝ) * (σ' + 1 / (2 * (d : ℝ))) ≤ (d : ℝ) * e := by
      have hmul_d : (d : ℝ) * (1 / 2 - σ') ≥ (m + 1 : ℝ) := by
        dsimp only [p'] at hp'; linarith only [hp']
      have hinv : (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 := by field_simp [hd_pos.ne']
      have he_d : (d : ℝ) * e = (d : ℝ) / 2 - (m + 1 / 2 : ℝ) := by
        dsimp only [e]; field_simp [hd_pos.ne']
      nlinarith
    exact le_of_mul_le_mul_left h1 hd_pos
  have hσ'_lt_e : σ' < e := by linarith [show 0 < 1 / (2 * (d : ℝ)) by positivity]
  have he_m1 : 1 / 2 - (m + 1 : ℝ) / (d : ℝ) < e := by
    dsimp only [e]
    have hdiv : (m + 1 / 2 : ℝ) / (d : ℝ) < (m + 1 : ℝ) / (d : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hd_pos
    linarith
  let S_nat : Finset ℕ := (Finset.range (m + 1)).filter (fun j ↦ σ' < -(j : ℝ) ∧ -(j : ℝ) < σ)
  let S : Finset ℂ := S_nat.image (fun j : ℕ ↦ -(j : ℂ))
  have hS_inj : Set.InjOn (fun j : ℕ ↦ -(j : ℂ)) S_nat := fun j₁ _ j₂ _ h ↦ by
    have hre := congrArg Complex.re h
    simp only [neg_re, natCast_re] at hre
    exact_mod_cast (by linarith : (j₁ : ℝ) = (j₂ : ℝ))
  obtain ⟨C₀, hC₀_nn, hI_bd⟩ :=
    feFactor_mul_cpow_div_rieszDenom_integrable_and_bound ψ m hσ1 hσ_ne hp
  obtain ⟨T₀_p, hT₀_p, C_p, hC_p, c_p, hc_p, E_p, hE_p_bd, hE_p_eq⟩ :=
    exists_rayClassFeFactor_div_rieszDenom_asymp_pos ψ m σ' σ
  obtain ⟨T₀_n, hT₀_n, C_n, hC_n, c_n, hc_n, E_n, hE_n_bd, hE_n_eq⟩ :=
    exists_rayClassFeFactor_div_rieszDenom_asymp_neg ψ m σ' σ
  obtain ⟨_, c₂_st, T₀_st, _, hc₂_st, hT₀_st, hstrip_st⟩ :=
    exists_feFactor_strip_bounds_rayClass ψ σ' σ
  let T₀ : ℝ := max (max T₀_p T₀_n) T₀_st
  have hT₀_ge1 : 1 ≤ T₀ := le_trans hT₀_p (le_trans (le_max_left _ _) (le_max_left _ _))
  have hT₀_p_le : T₀_p ≤ T₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT₀_n_le : T₀_n ≤ T₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT₀_st_le : T₀_st ≤ T₀ := le_max_right _ _
  let Y₀ : ℝ := max 1 ((Nψ : ℝ) * (T₀ / π) ^ d)
  let resCoeff (j : ℕ) : ℂ := (rayClassLFunctionData ψ).feFactor (-(j : ℂ)) /
    ∏ k ∈ (Finset.range (m + 1)).erase j, (-(j : ℂ) + (k : ℂ))
  let C_small : ℝ := C₀ * max 1 (Y₀ ^ (σ - e)) +
    ∑ j ∈ S_nat, ‖resCoeff j‖ * max 1 (Y₀ ^ (-(j : ℝ) - e))
  have hC_small_nn : 0 ≤ C_small := by
    refine add_nonneg (mul_nonneg hC₀_nn (le_trans zero_le_one (le_max_left _ _))) ?_
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))
  have hcont_σ'_Icc : ContinuousOn (fun t : ℝ ↦
      ‖(rayClassLFunctionData ψ).feFactor ((σ' : ℂ) + (t : ℂ) * I) /
        rieszDenom m ((σ' : ℂ) + (t : ℂ) * I)‖) (Set.Icc (-T₀) T₀) := by
    have h1 := feFactor_mul_cpow_div_rieszDenom_continuous_vert ψ m zero_lt_one
      (lt_trans hσ'σ hσ1) hσ'_ne
    refine h1.norm.continuousOn.congr fun t _ ↦ by simp
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_σ'_Icc
  have hM₀_nn : 0 ≤ M₀ := le_trans (norm_nonneg _) (hM₀ 0 ⟨by linarith, by linarith⟩)
  have hEn_bd_at (τ : ℝ) (hτ : τ ∈ Set.Icc σ' σ) (t : ℝ) (ht : T₀ ≤ t) :
      ‖E_n ((τ : ℂ) + ((-1 * t : ℝ) : ℂ) * I)‖ ≤ C_n / t := by
    simpa [sub_eq_add_neg, neg_mul] using hE_n_bd τ hτ t (hT₀_n_le.trans ht)
  have hEn_eq_at (τ : ℝ) (hτ : τ ∈ Set.Icc σ' σ) (t : ℝ) (ht : T₀ ≤ t) :
      (rayClassLFunctionData ψ).feFactor ((τ : ℂ) + ((-1 * t : ℝ) : ℂ) * I) /
          rieszDenom m ((τ : ℂ) + ((-1 * t : ℝ) : ℂ) * I) =
        c_n * (((Nψ : ℝ) ^ (1 / 2 - τ) : ℝ) : ℂ) *
          (((2 * π) ^ (-(d : ℝ) * (1 / 2 - τ)) : ℝ) : ℂ) *
          ((t ^ ((d : ℝ) * (1 / 2 - τ) - (m + 1 : ℝ)) : ℝ) : ℂ) *
          stdExp (-1 * landauGammaPhase d (Nψ : ℝ) 1 t) *
          (1 + E_n ((τ : ℂ) + ((-1 * t : ℝ) : ℂ) * I)) := by
    dsimp only [d, Nψ]
    simpa [sub_eq_add_neg, neg_mul] using hE_n_eq τ hτ t (hT₀_n_le.trans ht)
  obtain ⟨K_Rp, hK_Rp, hRp_bd⟩ := feFactor_div_rieszDenom_right_tail_bound ψ m hT₀_ge1 hC_p hc_p
    (by norm_num : |(1 : ℝ)| = 1)
    (fun t ht ↦ by simpa using hE_p_bd σ ⟨hσ'σ.le, le_rfl⟩ t (hT₀_p_le.trans ht))
    (fun t ht ↦ by simpa using hE_p_eq σ ⟨hσ'σ.le, le_rfl⟩ t (hT₀_p_le.trans ht)) hp
  obtain ⟨K_Rn, hK_Rn, hRn_bd⟩ := feFactor_div_rieszDenom_right_tail_bound ψ m hT₀_ge1 hC_n hc_n
    (by norm_num : |(-1 : ℝ)| = 1)
    (hEn_bd_at σ ⟨hσ'σ.le, le_rfl⟩) (hEn_eq_at σ ⟨hσ'σ.le, le_rfl⟩) hp
  obtain ⟨K_Sp, hK_Sp, hSp_bd⟩ := feFactor_div_rieszDenom_saddle_bound ψ m hT₀_ge1 hC_p hc_p
    (by norm_num : |(1 : ℝ)| = 1)
    (fun t ht ↦ by simpa using hE_p_bd σ ⟨hσ'σ.le, le_rfl⟩ t (hT₀_p_le.trans ht))
    (fun t ht ↦ by simpa using hE_p_eq σ ⟨hσ'σ.le, le_rfl⟩ t (hT₀_p_le.trans ht)) hp
  obtain ⟨K_Sn, hK_Sn, hSn_bd⟩ := feFactor_div_rieszDenom_saddle_bound ψ m hT₀_ge1 hC_n hc_n
    (by norm_num : |(-1 : ℝ)| = 1)
    (hEn_bd_at σ ⟨hσ'σ.le, le_rfl⟩) (hEn_eq_at σ ⟨hσ'σ.le, le_rfl⟩) hp
  obtain ⟨K_Lp, hK_Lp, hLp_bd⟩ := feFactor_div_rieszDenom_left_regime_bound ψ m hT₀_ge1 hC_p hc_p
    (by norm_num : |(1 : ℝ)| = 1)
    (fun t ht ↦ by simpa using hE_p_bd σ' ⟨le_rfl, hσ'σ.le⟩ t (hT₀_p_le.trans ht))
    (fun t ht ↦ by simpa using hE_p_eq σ' ⟨le_rfl, hσ'σ.le⟩ t (hT₀_p_le.trans ht)) hp'
  obtain ⟨K_Ln, hK_Ln, hLn_bd⟩ := feFactor_div_rieszDenom_left_regime_bound ψ m hT₀_ge1 hC_n hc_n
    (by norm_num : |(-1 : ℝ)| = 1)
    (hEn_bd_at σ' ⟨le_rfl, hσ'σ.le⟩) (hEn_eq_at σ' ⟨le_rfl, hσ'σ.le⟩) hp'
  let baseH : ℝ := π * (Nψ : ℝ) ^ (-(d : ℝ)⁻¹)
  have hbaseH_pos : 0 < baseH := by positivity
  let K_H : ℝ := c₂_st * (σ - σ') * max (baseH ^ p) (baseH ^ p')
  have hK_H_nn : 0 ≤ K_H := by
    have : 0 ≤ max (baseH ^ p) (baseH ^ p') :=
      le_trans (Real.rpow_nonneg hbaseH_pos.le p) (le_max_left _ _)
    exact mul_nonneg (mul_nonneg hc₂_st.le (sub_nonneg.mpr hσ'σ.le)) this
  let q_S : ℝ := (2 * π * (Nψ : ℝ) ^ (-(d : ℝ)⁻¹)) ^ (p + 1 / 2)
  have hq_S_nn : 0 ≤ q_S := Real.rpow_nonneg (by positivity) _
  let q_R : ℝ := (2 * π * (Nψ : ℝ) ^ (-(d : ℝ)⁻¹)) ^ p
  have hq_R_nn : 0 ≤ q_R := Real.rpow_nonneg (by positivity) _
  let q_Lp : ℝ := (π * (Nψ : ℝ) ^ (-(d : ℝ)⁻¹)) ^ p'
  have hq_Lp_nn : 0 ≤ q_Lp := Real.rpow_nonneg (by positivity) _
  let q_Lhalf : ℝ := (π * (Nψ : ℝ) ^ (-(d : ℝ)⁻¹)) ^ (1 / 2 : ℝ)
  have hq_Lhalf_nn : 0 ≤ q_Lhalf := Real.rpow_nonneg (by positivity) _
  let C_large : ℝ := (2 * π)⁻¹ * (
    (K_Rp + K_Rn) * q_R + (K_Sp + K_Sn) * q_S + 2 * K_H +
      2 * T₀ * M₀ + (K_Lp + K_Ln) * (q_Lp + q_Lhalf))
  have hC_large_nn : 0 ≤ C_large := by positivity
  let C_tot : ℝ := max C_small C_large + 1
  refine ⟨C_tot, by positivity, fun {y} hy1 ↦ ?_⟩
  have hy_pos : 0 < y := zero_lt_one.trans_le hy1
  rcases le_or_gt y Y₀ with hyY₀ | hY₀y
  · have hI := (hI_bd hy_pos).2
    have hI_e : ‖landauMellinIntegral ψ m σ y‖ ≤ C₀ * max 1 (Y₀ ^ (σ - e)) * y ^ e :=
      hI.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_on_Icc hy1 hyY₀) hC₀_nn)
    have hS_e : ‖∑ ρ ∈ S, TauCeti.Contour.residue (fun s : ℂ ↦
          (rayClassLFunctionData ψ).feFactor s * (y : ℂ) ^ s / rieszDenom m s) ρ‖ ≤
        (∑ j ∈ S_nat, ‖resCoeff j‖ * max 1 (Y₀ ^ (-(j : ℝ) - e))) * y ^ e := by
      rw [Finset.sum_image hS_inj]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_mem : j ∈ Finset.range (m + 1) := (Finset.mem_filter.mp hj).1
      rw [residue_feFactor_mul_cpow_div_rieszDenom ψ hj_mem hy_pos, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_on_Icc hy1 hyY₀) (norm_nonneg _)
    calc ‖landauMellinIntegral ψ m σ y - ∑ ρ ∈ S, TauCeti.Contour.residue (fun s : ℂ ↦
            (rayClassLFunctionData ψ).feFactor s * (y : ℂ) ^ s / rieszDenom m s) ρ‖
        ≤ ‖landauMellinIntegral ψ m σ y‖ +
            ‖∑ ρ ∈ S, TauCeti.Contour.residue (fun s : ℂ ↦
              (rayClassLFunctionData ψ).feFactor s * (y : ℂ) ^ s / rieszDenom m s) ρ‖ :=
          norm_sub_le _ _
      _ ≤ C_small * y ^ e := (add_le_add hI_e hS_e).trans_eq (by dsimp only [C_small]; ring)
      _ ≤ C_tot * y ^ e :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith only))
            (Real.rpow_nonneg hy_pos.le _)
  · have hy_ge_Y : (Nψ : ℝ) * (T₀ / π) ^ d ≤ y := le_trans (le_max_right _ _) hY₀y.le
    set t₀ := landauSaddlePoint d (Nψ : ℝ) y
    set T₁ := t₀ / 2
    set T₂ := 2 * t₀
    have hT₁_eq : T₁ = π * (y / (Nψ : ℝ)) ^ (d : ℝ)⁻¹ := by
      dsimp only [T₁, t₀]; rw [landauSaddlePoint_def]; ring
    have hT₀_le_T₁ : T₀ ≤ T₁ := by
      rw [hT₁_eq]
      have hdiv : (T₀ / π) ^ d ≤ y / (Nψ : ℝ) :=
        (le_div_iff₀ hNψ_pos).mpr (by linarith only [hy_ge_Y])
      have hpow_le : ((T₀ / π) ^ d) ^ (d : ℝ)⁻¹ ≤ (y / (Nψ : ℝ)) ^ (d : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) hdiv (by positivity)
      rw [← Real.rpow_natCast (T₀ / π) d, ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ hd_pos.ne', Real.rpow_one] at hpow_le
      calc T₀ = π * (T₀ / π) := by field_simp [Real.pi_ne_zero]
        _ ≤ π * (y / (Nψ : ℝ)) ^ (d : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hpow_le Real.pi_pos.le
    have ht₀_pos : 0 < t₀ := landauSaddlePoint_pos hd1 hNψ_pos hy_pos
    have hT₁_ge1 : 1 ≤ T₁ := hT₀_ge1.trans hT₀_le_T₁
    have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le hT₁_ge1
    have hT₁_le_T₂ : T₁ ≤ T₂ := by dsimp only [T₁, T₂]; linarith only [ht₀_pos]
    have ht₀_eq_mul : t₀ = (2 * π * (Nψ : ℝ) ^ (-(d : ℝ)⁻¹)) * y ^ (d : ℝ)⁻¹ := by
      dsimp only [t₀]; rw [landauSaddlePoint_def]
      rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (by positivity),
        Real.inv_rpow hNψ_pos.le, ← Real.rpow_neg hNψ_pos.le]
      ring
    have hT₁_eq_mul : T₁ = baseH * y ^ (d : ℝ)⁻¹ := by
      rw [hT₁_eq, div_eq_mul_inv, Real.mul_rpow hy_pos.le (by positivity),
        Real.inv_rpow hNψ_pos.le, ← Real.rpow_neg hNψ_pos.le]
      dsimp only [baseH]; ring
    have hscale {a b base : ℝ} (hb : 0 ≤ base) :
        ∀ (X : ℝ), X = base * y ^ (d : ℝ)⁻¹ → ∀ (e' : ℝ), a + (d : ℝ)⁻¹ * b = e' →
          y ^ a * X ^ b = base ^ b * y ^ e' := fun _ hX _ he' ↦ by
      rw [hX, Real.mul_rpow hb (Real.rpow_nonneg hy_pos.le _), ← Real.rpow_mul hy_pos.le,
        ← mul_assoc, mul_comm (y ^ a), mul_assoc, ← Real.rpow_add hy_pos, he']
    have hy_t₀_S : y ^ σ * t₀ ^ (p + 1 / 2) = q_S * y ^ e :=
      hscale (by positivity) t₀ ht₀_eq_mul e
        (by dsimp only [p, e]; field_simp [hd_pos.ne']; ring)
    have hy_t₀_R : y ^ σ * t₀ ^ p = q_R * y ^ (1 / 2 - (m + 1 : ℝ) / (d : ℝ)) :=
      hscale (by positivity) t₀ ht₀_eq_mul _
        (by dsimp only [p]; field_simp [hd_pos.ne']; ring)
    have hy_T₁_p' : y ^ σ' * T₁ ^ p' = q_Lp * y ^ (1 / 2 - (m + 1 : ℝ) / (d : ℝ)) :=
      hscale hbaseH_pos.le T₁ hT₁_eq_mul _
        (by dsimp only [p']; field_simp [hd_pos.ne']; ring)
    have hy_T₁_half : y ^ σ' * T₁ ^ (1 / 2 : ℝ) = q_Lhalf * y ^ (σ' + 1 / (2 * (d : ℝ))) :=
      hscale hbaseH_pos.le T₁ hT₁_eq_mul _ (by ring)
    have hym1_le : y ^ (1 / 2 - (m + 1 : ℝ) / (d : ℝ)) ≤ y ^ e :=
      Real.rpow_le_rpow_of_exponent_le hy1 he_m1.le
    have hyσ'_le : y ^ σ' ≤ y ^ e := Real.rpow_le_rpow_of_exponent_le hy1 hσ'_lt_e.le
    have hyσ'half_le : y ^ (σ' + 1 / (2 * (d : ℝ))) ≤ y ^ e :=
      Real.rpow_le_rpow_of_exponent_le hy1 hσ'_exp
    let F : ℂ → ℂ := fun s ↦
      (rayClassLFunctionData ψ).feFactor s * (y : ℂ) ^ s / rieszDenom m s
    let poles : Finset ℂ := (Finset.range (m + 1)).image (fun j : ℕ ↦ -(j : ℂ))
    let U : Set ℂ := {s : ℂ | s.re < 1} \ ((poles \ S : Finset ℂ) : Set ℂ)
    have hrectU : ∀ s : ℂ, σ' ≤ s.re → s.re ≤ σ → s ∈ U := fun s hs1 hs2 ↦ by
      refine ⟨lt_of_le_of_lt hs2 hσ1, ?_⟩
      intro hs_mem
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_image] at hs_mem
      obtain ⟨⟨j, hj, rfl⟩, hj_nS⟩ := hs_mem
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [neg_re, natCast_re] at hs1 hs2
      have hs1' : σ' < -(j : ℝ) := lt_of_le_of_ne hs1 (hσ'_ne j hj_le)
      have hs2' : -(j : ℝ) < σ := lt_of_le_of_ne hs2 (hσ_ne j hj_le).symm
      exact hj_nS (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hs1', hs2'⟩, rfl⟩)
    have hS_rect : ∀ ρ ∈ S, ρ ∈ Set.Ioo σ' σ ×ℂ Set.Ioo (-T₁) T₁ := fun ρ hρ ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hρ
      have hflt := (Finset.mem_filter.mp hj).2
      exact ⟨by simpa using hflt, by simpa using hT₁_pos⟩
    have hF_diff : DifferentiableOn ℂ F (U \ (S : Set ℂ)) := fun s hs ↦ by
      have hsU := hs.1
      have hsnS := hs.2
      have hden_ne : rieszDenom m s ≠ 0 := by
        rw [ne_eq, rieszDenom_eq_zero_iff]
        rintro ⟨j, hj, rfl⟩
        have hj_mem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        have h_in_poles : -(j : ℂ) ∈ poles := Finset.mem_image.mpr ⟨j, hj_mem, rfl⟩
        have h_not_in : -(j : ℂ) ∉ ((poles \ S : Finset ℂ) : Set ℂ) := hsU.2
        rw [Finset.mem_coe, Finset.mem_sdiff] at h_not_in
        exact hsnS (by_contra fun hns ↦ h_not_in ⟨h_in_poles, hns⟩)
      have hfe : DifferentiableAt ℂ (rayClassLFunctionData ψ).feFactor s :=
        (analyticAt_rayClassFeFactor_of_re_lt_one ψ hsU.1).differentiableAt
      have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ (y : ℂ) ^ z) s :=
        differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne')) s
      exact ((hfe.mul hpow).div (rieszDenom_differentiable m s) hden_ne).differentiableWithinAt
    have hrect :
        (∫ t in (-T₁)..T₁, F ((σ : ℂ) + (t : ℂ) * I)) -
            (∫ t in (-T₁)..T₁, F ((σ' : ℂ) + (t : ℂ) * I)) =
          2 * (π : ℂ) * (∑ ρ ∈ S, TauCeti.Contour.residue F ρ) +
            I * (∫ τ in σ'..σ, F ((τ : ℂ) + (-T₁ : ℝ) * I)) -
            I * (∫ τ in σ'..σ, F ((τ : ℂ) + (T₁ : ℝ) * I)) := by
      have h := TauCeti.Contour.intervalIntegral_vertical_eq_uShaped_add_two_pi_mul_sum_residue
        hσ'σ.le (by linarith) hS_rect
        (hF_diff.continuousOn.mono fun s hs ↦ ⟨hrectU s hs.1.1.1 hs.1.1.2, hs.2⟩)
        (hF_diff.mono fun s hs ↦ ⟨hrectU s hs.1.1.1.le hs.1.1.2.le, hs.2⟩)
      rw [div_eq_mul_inv, Complex.inv_I] at h
      linear_combination h
    have hσ_int := (hI_bd hy_pos).1
    have htail_split := integral_add_tail_split hσ_int hT₁_pos.le hT₁_le_T₂
    have hneg_simp (t : ℝ) : F ((σ : ℂ) + (-t : ℂ) * I) = F ((σ : ℂ) + ((-1 * t : ℝ) : ℂ) * I) := by
      congr 2; push_cast; ring
    have hpos_simp (t : ℝ) : F ((σ : ℂ) + (t : ℂ) * I) = F ((σ : ℂ) + ((1 * t : ℝ) : ℂ) * I) := by
      congr 2; push_cast; ring
    have hRp := hRp_bd hy_pos (by simpa [hpos_simp] using hσ_int)
      (by linarith only [hT₀_le_T₁, hT₁_le_T₂])
    have hRn := hRn_bd hy_pos (by simpa [hneg_simp] using hσ_int.comp_neg)
      (by linarith only [hT₀_le_T₁, hT₁_le_T₂])
    have hσ_cont := feFactor_mul_cpow_div_rieszDenom_continuous_vert ψ m hy_pos hσ1 hσ_ne
    have hSp := hSp_bd hy_pos (hσ_cont.comp
      (continuous_const.mul continuous_id : Continuous fun t : ℝ ↦ (1 : ℝ) * t)).continuousOn
      hT₀_le_T₁
    have hSn := hSn_bd hy_pos (hσ_cont.comp
      (continuous_const.mul continuous_id : Continuous fun t : ℝ ↦ (-1 : ℝ) * t)).continuousOn
      hT₀_le_T₁
    have hstrip_ub := fun τ hτ t ht ↦ (hstrip_st τ hτ t ht).2
    have hH_bot : ‖∫ τ in σ'..σ, F ((τ : ℂ) + ((-1 * T₁ : ℝ) : ℂ) * I)‖ ≤
        K_H * y ^ (1 / 2 - (m + 1 : ℝ) / (d : ℝ)) :=
      feFactor_div_rieszDenom_horiz_bound ψ m hσ'σ hy_pos hc₂_st hstrip_ub hT₁_pos
        (hT₀_st_le.trans hT₀_le_T₁) (-1) (by norm_num) hT₁_eq_mul
    have hH_top : ‖∫ τ in σ'..σ, F ((τ : ℂ) + ((1 * T₁ : ℝ) : ℂ) * I)‖ ≤
        K_H * y ^ (1 / 2 - (m + 1 : ℝ) / (d : ℝ)) :=
      feFactor_div_rieszDenom_horiz_bound ψ m hσ'σ hy_pos hc₂_st hstrip_ub hT₁_pos
        (hT₀_st_le.trans hT₀_le_T₁) 1 (by norm_num) hT₁_eq_mul
    have hσ'_cont := feFactor_mul_cpow_div_rieszDenom_continuous_vert ψ m hy_pos
      (lt_trans hσ'σ hσ1) hσ'_ne
    have hσ'_split : ∫ t in (-T₁)..T₁, F ((σ' : ℂ) + (t : ℂ) * I) =
        (∫ t in T₀..T₁, F ((σ' : ℂ) + (-t : ℂ) * I)) +
        (∫ t in (-T₀)..T₀, F ((σ' : ℂ) + (t : ℂ) * I)) +
        (∫ t in T₀..T₁, F ((σ' : ℂ) + (t : ℂ) * I)) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hσ'_cont.intervalIntegrable (μ := volume) (-T₁) (-T₀))
        (hσ'_cont.intervalIntegrable (μ := volume) (-T₀) T₀)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        ((hσ'_cont.intervalIntegrable (μ := volume) (-T₁) (-T₀)).trans
          (hσ'_cont.intervalIntegrable (μ := volume) (-T₀) T₀))
        (hσ'_cont.intervalIntegrable (μ := volume) T₀ T₁)
      rw [← h2, ← h1]; congr 2
      simpa only [Complex.ofReal_neg, neg_mul] using (intervalIntegral.integral_comp_neg
        (a := T₀) (b := T₁) (fun t : ℝ ↦ F ((σ' : ℂ) + (t : ℂ) * I))).symm
    have hσ'_mid : ‖∫ t in (-T₀)..T₀, F ((σ' : ℂ) + (t : ℂ) * I)‖ ≤ 2 * T₀ * M₀ * y ^ σ' := by
      have hbd_mid : ∀ t ∈ Set.uIcc (-T₀) T₀, ‖F ((σ' : ℂ) + (t : ℂ) * I)‖ ≤ M₀ * y ^ σ' := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith : -T₀ ≤ T₀)] at ht
        have hpow : ‖(y : ℂ) ^ ((σ' : ℂ) + (t : ℂ) * I)‖ = y ^ σ' := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]; simp
        dsimp only [F]; rw [mul_div_right_comm, norm_mul, hpow]
        exact mul_le_mul_of_nonneg_right (by simpa using hM₀ t ht) (Real.rpow_nonneg hy_pos.le _)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        fun t ht ↦ hbd_mid t (Set.uIoc_subset_uIcc ht)).trans_eq ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ T₀ - -T₀)]; ring
    have hLp := hLp_bd hy_pos (hσ'_cont.comp
      (continuous_const.mul continuous_id : Continuous fun t : ℝ ↦ (1 : ℝ) * t)).continuousOn
      hT₀_le_T₁
    have hLn := hLn_bd hy_pos (hσ'_cont.comp
      (continuous_const.mul continuous_id : Continuous fun t : ℝ ↦ (-1 : ℝ) * t)).continuousOn
      hT₀_le_T₁
    have hcomb :
        (2 * π : ℂ) * (landauMellinIntegral ψ m σ y - ∑ ρ ∈ S, TauCeti.Contour.residue F ρ) =
        (∫ t in Set.Ioi T₂, F ((σ : ℂ) + (t : ℂ) * I)) +
        (∫ t in T₁..T₂, F ((σ : ℂ) + (t : ℂ) * I)) +
        (∫ t in Set.Ioi T₂, F ((σ : ℂ) + (-t : ℂ) * I)) +
        (∫ t in T₁..T₂, F ((σ : ℂ) + (-t : ℂ) * I)) +
        (∫ t in T₀..T₁, F ((σ' : ℂ) + (-t : ℂ) * I)) +
        (∫ t in (-T₀)..T₀, F ((σ' : ℂ) + (t : ℂ) * I)) +
        (∫ t in T₀..T₁, F ((σ' : ℂ) + (t : ℂ) * I)) +
        I * (∫ τ in σ'..σ, F ((τ : ℂ) + ((-1 * T₁ : ℝ) : ℂ) * I)) -
        I * (∫ τ in σ'..σ, F ((τ : ℂ) + ((1 * T₁ : ℝ) : ℂ) * I)) := by
      have h2pi_ne : (2 * (π : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hlandau : (2 * (π : ℂ)) * landauMellinIntegral ψ m σ y =
          ∫ t : ℝ, F ((σ : ℂ) + (t : ℂ) * I) := by
        rw [landauMellinIntegral_def]; push_cast
        rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul]
      have htail_split' : (∫ t : ℝ, F ((σ : ℂ) + (t : ℂ) * I)) -
            (∫ t in (-T₁)..T₁, F ((σ : ℂ) + (t : ℂ) * I)) =
          (∫ t in Set.Ioi T₂, F ((σ : ℂ) + (t : ℂ) * I)) +
          (∫ t in T₁..T₂, F ((σ : ℂ) + (t : ℂ) * I)) +
          (∫ t in Set.Ioi T₂, F ((σ : ℂ) + (-t : ℂ) * I)) +
          (∫ t in T₁..T₂, F ((σ : ℂ) + (-t : ℂ) * I)) := by
        dsimp only [F]; simpa only [Complex.ofReal_neg] using htail_split
      calc (2 * (π : ℂ)) * (landauMellinIntegral ψ m σ y - ∑ ρ ∈ S, TauCeti.Contour.residue F ρ)
          = (∫ t : ℝ, F ((σ : ℂ) + (t : ℂ) * I)) -
              (2 * (π : ℂ) * ∑ ρ ∈ S, TauCeti.Contour.residue F ρ) := by rw [mul_sub, hlandau]
        _ = ((∫ t : ℝ, F ((σ : ℂ) + (t : ℂ) * I)) -
              (∫ t in (-T₁)..T₁, F ((σ : ℂ) + (t : ℂ) * I))) +
            ((∫ t in (-T₁)..T₁, F ((σ : ℂ) + (t : ℂ) * I)) -
              (∫ t in (-T₁)..T₁, F ((σ' : ℂ) + (t : ℂ) * I)) -
              2 * (π : ℂ) * ∑ ρ ∈ S, TauCeti.Contour.residue F ρ) +
            (∫ t in (-T₁)..T₁, F ((σ' : ℂ) + (t : ℂ) * I)) := by ring
        _ = _ := by
              rw [htail_split', hrect, hσ'_split]
              simp only [neg_mul, one_mul, Complex.ofReal_neg]
              ring
    have hnorm_sum : ‖(2 * (π : ℂ)) * (landauMellinIntegral ψ m σ y -
          ∑ ρ ∈ S, TauCeti.Contour.residue F ρ)‖ ≤
        ((K_Rp + K_Rn) * q_R + (K_Sp + K_Sn) * q_S + 2 * K_H +
          2 * T₀ * M₀ + (K_Lp + K_Ln) * (q_Lp + q_Lhalf)) * y ^ e := by
      rw [hcomb]
      have htri : ∀ a b c d_ e_ f g h i : ℂ,
          ‖a + b + c + d_ + e_ + f + g + h - i‖ ≤
            ‖a‖ + ‖b‖ + ‖c‖ + ‖d_‖ + ‖e_‖ + ‖f‖ + ‖g‖ + ‖h‖ + ‖i‖ := fun a b c d_ e_ f g h i ↦ by
        linarith only [norm_sub_le (a + b + c + d_ + e_ + f + g + h) i,
          norm_add_le (a + b + c + d_ + e_ + f + g) h, norm_add_le (a + b + c + d_ + e_ + f) g,
          norm_add_le (a + b + c + d_ + e_) f, norm_add_le (a + b + c + d_) e_,
          norm_add_le (a + b + c) d_, norm_add_le (a + b) c, norm_add_le a b]
      refine (htri _ _ _ _ _ _ _ _ _).trans ?_
      have hnorm_I_bot :
          ‖I * ∫ τ in σ'..σ, F ((τ : ℂ) + ((-1 * T₁ : ℝ) : ℂ) * I)‖ ≤ K_H * y ^ e := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact hH_bot.trans (mul_le_mul_of_nonneg_left hym1_le hK_H_nn)
      have hnorm_I_top :
          ‖I * ∫ τ in σ'..σ, F ((τ : ℂ) + ((1 * T₁ : ℝ) : ℂ) * I)‖ ≤ K_H * y ^ e := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact hH_top.trans (mul_le_mul_of_nonneg_left hym1_le hK_H_nn)
      have hright_step (K_R : ℝ) (hKR : 0 ≤ K_R) :
          K_R * (y ^ σ * t₀ ^ p) ≤ K_R * q_R * y ^ e := by
        rw [hy_t₀_R, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hym1_le (mul_nonneg hKR hq_R_nn)
      have hleft_step (K_L : ℝ) (hKL : 0 ≤ K_L) :
          K_L * (y ^ σ' * (T₁ ^ p' + T₁ ^ (1 / 2 : ℝ))) ≤ K_L * (q_Lp + q_Lhalf) * y ^ e := by
        rw [mul_add, hy_T₁_p', hy_T₁_half]
        have h1 := mul_le_mul_of_nonneg_left hym1_le hq_Lp_nn
        have h2 := mul_le_mul_of_nonneg_left hyσ'half_le hq_Lhalf_nn
        exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hKL).trans_eq (by ring)
      have hRp' : ‖∫ t in Set.Ioi T₂, F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ K_Rp * q_R * y ^ e :=
        le_trans (by dsimp only [F, T₂, t₀, d, Nψ, p]; simpa only [one_mul] using hRp)
          (hright_step K_Rp hK_Rp)
      have hRn' : ‖∫ t in Set.Ioi T₂, F ((σ : ℂ) + (-t : ℂ) * I)‖ ≤ K_Rn * q_R * y ^ e :=
        le_trans (by
            dsimp only [F, T₂, t₀, d, Nψ, p]
            simpa only [neg_mul, one_mul, Complex.ofReal_neg] using hRn)
          (hright_step K_Rn hK_Rn)
      have hSp' : ‖∫ t in T₁..T₂, F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ K_Sp * q_S * y ^ e :=
        le_of_le_of_eq
          (by dsimp only [F, T₁, T₂, t₀, d, Nψ, p]; simpa only [one_mul] using hSp)
          (by rw [hy_t₀_S, ← mul_assoc])
      have hSn' : ‖∫ t in T₁..T₂, F ((σ : ℂ) + (-t : ℂ) * I)‖ ≤ K_Sn * q_S * y ^ e :=
        le_of_le_of_eq
          (by dsimp only [F, T₁, T₂, t₀, d, Nψ, p]
              simpa only [neg_mul, one_mul, Complex.ofReal_neg] using hSn)
          (by rw [hy_t₀_S, ← mul_assoc])
      have hLp' :
          ‖∫ t in T₀..T₁, F ((σ' : ℂ) + (t : ℂ) * I)‖ ≤ K_Lp * (q_Lp + q_Lhalf) * y ^ e :=
        le_trans (by dsimp only [F, T₁, t₀, d, Nψ, p']; simpa only [one_mul] using hLp)
          (hleft_step K_Lp hK_Lp)
      have hLn' :
          ‖∫ t in T₀..T₁, F ((σ' : ℂ) + (-t : ℂ) * I)‖ ≤ K_Ln * (q_Lp + q_Lhalf) * y ^ e :=
        le_trans (by
            dsimp only [F, T₁, t₀, d, Nψ, p']
            simpa only [neg_mul, one_mul, Complex.ofReal_neg] using hLn)
          (hleft_step K_Ln hK_Ln)
      have hmid' : ‖∫ t in (-T₀)..T₀, F ((σ' : ℂ) + (t : ℂ) * I)‖ ≤ 2 * T₀ * M₀ * y ^ e :=
        hσ'_mid.trans (mul_le_mul_of_nonneg_left hyσ'_le (by positivity))
      exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add (add_le_add hRp' hSp') hRn') hSn') hLn') hmid') hLp')
        hnorm_I_bot) hnorm_I_top).trans_eq (by ring)
    have hnorm_2pi : ‖(2 * (π : ℂ))‖ = 2 * π := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, hnorm_2pi] at hnorm_sum
    have hdiv : ‖landauMellinIntegral ψ m σ y - ∑ ρ ∈ S, TauCeti.Contour.residue F ρ‖ ≤
        C_large * y ^ e := by
      have h1 := (le_inv_mul_iff₀ (by positivity : 0 < 2 * π)).mpr hnorm_sum
      exact h1.trans_eq (by dsimp only [C_large]; ring)
    exact hdiv.trans (mul_le_mul_of_nonneg_right
      ((le_max_right C_small C_large).trans (le_add_of_nonneg_right zero_le_one))
      (Real.rpow_nonneg hy_pos.le _))

end MellinRieszIntegral

end PaperLib.NumberField
