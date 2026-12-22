/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import PaperLib.Dynamics.Complex.HalfPlaneIteration.Pommerenke

import Mathlib.Analysis.Complex.SqrtDeriv
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.Sqrt

/-!
# Finite Shift Implies Positive Hyperbolic Step and Infinite-Shift Witness

Every parabolic holomorphic self-map of the upper half-plane `ℍ = UpperHalfPlane.upperHalfPlaneSet`
of finite shift at `∞` has positive hyperbolic step (with unit-disc counterpart via Cayley
conjugation), while `z ↦ z + Complex.sqrt z` is parabolic at `∞` of infinite shift and positive
hyperbolic step. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `Complex.IsFiniteShiftUHP.isPositiveHyperbolicStepUHP`: every parabolic self-map of `ℍ` of finite
  shift at `∞` has positive hyperbolic step.
- `Complex.IsFiniteShiftDiscAt.isPositiveHyperbolicStepDiscAt`: unit-disc counterpart via Cayley
  conjugation.
- `Complex.isParabolicAtInf_add_sqrt`: `z ↦ z + Complex.sqrt z` is parabolic at `∞`.
- `Complex.isInfiniteShiftUHP_add_sqrt`: `z ↦ z + Complex.sqrt z` has infinite shift at `∞`.
- `Complex.isPositiveHyperbolicStepUHP_add_sqrt`: `z ↦ z + Complex.sqrt z` has positive hyperbolic
  step at `∞`.
- `Complex.exists_isInfiniteShiftUHP_and_isPositiveHyperbolicStepUHP`: existence of a parabolic
  self-map of `ℍ` with both infinite shift and positive hyperbolic step.

## References

- Filippo Bracci, Manuel D. Contreras, and Santiago Díaz-Madrigal,
  *Continuous Semigroups of Holomorphic Self-maps of the Unit Disc*,
  Springer Monographs in Mathematics, Springer, 2020. DOI: `10.1007/978-3-030-36782-4`.
- Paul S. Bourdon and Joel H. Shapiro, *Cyclic phenomena for composition operators*,
  Memoirs of the American Mathematical Society, 1997. DOI: `10.1090/memo/0596`.
- Marco Abate, *Iteration Theory of Holomorphic Maps on Taut Manifolds*,
  Mediterranean Press, Rende, 1989.
* Francisco J. Cruz-Zamorano, *Characterization of finite shift via Herglotz's representation*,
  arXiv:2407.10664 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology UpperHalfPlane
open scoped ComplexConjugate OnePoint

namespace Complex

/-! ### Section 1: Finite Shift Implies Positive Hyperbolic Step -/

section FiniteShiftImpliesPositiveStep

private lemma mul_I_mem_uhp {y : ℝ} (hy : 0 < y) : (y : ℂ) * I ∈ upperHalfPlaneSet := by
  change 0 < ((y : ℂ) * I).im; simpa using hy

private lemma tendsto_div_zero_of_norm_atTop {α : Type*} {l : Filter α} {f : α → ℂ}
    (hf : Tendsto (fun a ↦ ‖f a‖) l atTop) (c : ℂ) : Tendsto (fun a ↦ c / f a) l (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    ((tendsto_const_nhds.div_atTop hf).congr fun a ↦ (norm_div c (f a)).symm)

private lemma differentiableOn_iterate_uhp {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hm : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) :
    ∀ n : ℕ, DifferentiableOn ℂ (f^[n]) upperHalfPlaneSet
  | 0 => differentiableOn_id
  | n + 1 => by
      simpa only [Function.iterate_succ'] using
        hd.comp (differentiableOn_iterate_uhp hd hm n) (hm.iterate n)

private lemma uhpPoincareDist_iterate_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hm : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) {z w : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) :
    ∀ n : ℕ, uhpPoincareDist (f^[n] z) (f^[n] w) ≤ uhpPoincareDist z w
  | 0 => le_rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (uhpPoincareDist_map_le hd hm (hm.iterate n hz) (hm.iterate n hw)).trans
        (uhpPoincareDist_iterate_le hd hm hz hw n)

private lemma uhpPoincareDist_I_mul_le {y : ℝ} (hy1 : 1 ≤ y) {Y : ℝ} (hyY : y ≤ Y) :
    uhpPoincareDist (I * (y : ℂ)) I ≤ Real.arsinh ((Y - 1) / 2) := by
  have hy_mem : I * (y : ℂ) ∈ upperHalfPlaneSet := by
    rw [mul_comm]; exact mul_I_mem_uhp (lt_of_lt_of_le zero_lt_one hy1)
  have hsinh : Real.sinh (uhpPoincareDist (I * (y : ℂ)) I) ≤ (Y - 1) / 2 := by
    rw [sinh_uhpPoincareDist hy_mem (by simp),
      show I * (y : ℂ) - I = I * (((y - 1 : ℝ) : ℂ)) by push_cast; ring,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hy1)]
    have hden : (2 : ℝ) ≤ 2 * Real.sqrt ((I * (y : ℂ)).im * I.im) := by
      rw [show (I * (y : ℂ)).im * I.im = y by simp]
      linarith [show (1 : ℝ) ≤ Real.sqrt y by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy1]
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hy1) zero_lt_two hden).trans
      (div_le_div_of_nonneg_right (by linarith) zero_le_two)
  rwa [← Real.arsinh_sinh (uhpPoincareDist (I * (y : ℂ)) I), Real.arsinh_le_arsinh]

private lemma isLocallyBoundedOn_of_uhpPoincareDist_le {F : ℕ → ℂ → ℂ} {p : ℂ}
    (hp : p ∈ upperHalfPlaneSet) (hmaps : ∀ n : ℕ, MapsTo (F n) upperHalfPlaneSet upperHalfPlaneSet)
    {D : ℝ} (hbd : ∀ n : ℕ, ∀ z ∈ upperHalfPlaneSet,
      uhpPoincareDist (F n z) I ≤ uhpPoincareDist z p + D) :
    TauCeti.IsLocallyBoundedOn F upperHalfPlaneSet := by
  rw [TauCeti.isLocallyBoundedOn_def]; intro K hK hKcpt
  rcases K.eq_empty_or_nonempty with rfl | hne; · exact ⟨1, fun _ _ h ↦ False.elim h⟩
  obtain ⟨R, hR⟩ := hKcpt.isBounded.exists_norm_le
  obtain ⟨y₀, hy₀K, hy₀_min⟩ := hKcpt.exists_isMinOn hne Complex.continuous_im.continuousOn
  have hy₀_pos : 0 < y₀.im := hK hy₀K; have hp_pos : 0 < p.im := hp
  set B : ℝ := (R + ‖p‖) / (2 * Real.sqrt (y₀.im * p.im))
  have hbd_num : 0 ≤ R + ‖p‖ := add_nonneg ((norm_nonneg y₀).trans (hR y₀ hy₀K)) (norm_nonneg p)
  refine ⟨Real.exp (2 * (Real.arsinh B + D)), fun n z hzK ↦ ?_⟩
  have hsinh : Real.sinh (uhpPoincareDist z p) ≤ B := by
    rw [sinh_uhpPoincareDist (hK hzK) hp_pos]
    exact div_le_div₀ hbd_num (by linarith [norm_sub_le z p, hR z hzK]) (by positivity)
      (by gcongr; exact isMinOn_iff.mp hy₀_min z hzK)
  have hle : uhpPoincareDist (F n z) I ≤ Real.arsinh B + D := by
    have hzM : uhpPoincareDist z p ≤ Real.arsinh B := by
      rwa [← Real.arsinh_sinh (uhpPoincareDist z p), Real.arsinh_le_arsinh]
    linarith [hbd n z (hK hzK)]
  have h1 := UpperHalfPlane.dist_coe_le ⟨F n z, hmaps n (hK hzK)⟩ UpperHalfPlane.I
  rw [UpperHalfPlane.coe_mk, UpperHalfPlane.coe_I, UpperHalfPlane.I_im, one_mul,
    Complex.dist_eq, ← two_mul_uhpPoincareDist_eq_dist] at h1
  have hcoe := h1.trans (sub_le_sub_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hle zero_le_two)) 1)
  have htri : ‖F n z‖ ≤ ‖F n z - I‖ + ‖I‖ := by
    simpa [sub_add_cancel] using norm_add_le (F n z - I) I
  rw [Complex.norm_I] at htri; linarith

private lemma tendsto_iterate_norm_atTop {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    Tendsto (fun n : ℕ ↦ ‖f^[n] z‖) atTop atTop := by
  obtain ⟨hp_ne, hinf, _⟩ := isParabolicAtInf_iff.mp hf
  have hdiv := hp_ne.uhpDenjoyWolffPt_spec.2.2.2 hinf {z}
    (singleton_subset_iff.mpr hz) isCompact_singleton
  rw [Filter.tendsto_atTop]; intro M; obtain ⟨N, hN⟩ := hdiv M
  exact eventually_atTop.mpr ⟨N, fun n hn ↦ (hN n hn z rfl).le⟩

private lemma tendsto_abs_re_iterate_atTop {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    Tendsto (fun n : ℕ ↦ |(f^[n] z).re|) atTop atTop := by
  obtain ⟨hp, _⟩ := isFiniteShiftUHP_iff.mp hf
  obtain ⟨Y, _, _, hY⟩ := hf.tendsto_im_iterate hz
  rw [Filter.tendsto_atTop]; intro M
  have hpos_it : ∀ n : ℕ, 0 < (f^[n] z).im := fun n ↦
    (isNonEllipticUHP_iff.mp hp.1).2.1.iterate n hz
  filter_upwards [(tendsto_iterate_norm_atTop hp hz).eventually_ge_atTop (max M 0 + Y)] with n hn
  have htri : ‖f^[n] z‖ ≤ |(f^[n] z).re| + |(f^[n] z).im| := by
    calc ‖f^[n] z‖ = ‖((f^[n] z).re : ℂ) + ((f^[n] z).im : ℂ) * I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖((f^[n] z).re : ℂ)‖ + ‖((f^[n] z).im : ℂ) * I‖ := norm_add_le _ _
      _ = |(f^[n] z).re| + |(f^[n] z).im| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (hpos_it n)] at htri
  linarith [hY n, le_max_left M 0]

private lemma tendsto_iterate_succ_sub_zero {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f)
    (hzs : IsZeroHyperbolicStepUHP f) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    Tendsto (fun n : ℕ ↦ f^[n + 1] z - f^[n] z) atTop (𝓝 0) := by
  obtain ⟨hp, _⟩ := isFiniteShiftUHP_iff.mp hf
  have hm := (isNonEllipticUHP_iff.mp hp.1).2.1
  obtain ⟨Y, _, _, hY⟩ := hf.tendsto_im_iterate hz
  have hd0 : Tendsto (fun n : ℕ ↦ uhpPoincareDist (f^[n + 1] z) (f^[n] z)) atTop (𝓝 0) := by
    have hcont : ContinuousAt Real.artanh 0 :=
      Real.continuousOn_artanh.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
    have hc := hcont.tendsto.comp (hzs.forall_tendsto_zero z hz)
    rw [Real.artanh_zero] at hc
    exact hc.congr fun n ↦ (uhpPoincareDist_def _ _).symm
  have hsinh0 : Tendsto (fun n : ℕ ↦ 2 * Y *
      Real.sinh (uhpPoincareDist (f^[n + 1] z) (f^[n] z))) atTop (𝓝 0) := by
    have hc := (tendsto_const_nhds (x := 2 * Y)).mul
      (Real.continuous_sinh.continuousAt.tendsto.comp hd0)
    rwa [Real.sinh_zero, mul_zero] at hc
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsinh0
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  have hfn := hm.iterate n hz; have hfn1 := hm.iterate (n + 1) hz
  have hfn_pos : 0 < (f^[n] z).im := hfn; have hfn1_pos : 0 < (f^[n + 1] z).im := hfn1
  have hsqrt_le : Real.sqrt ((f^[n + 1] z).im * (f^[n] z).im) ≤ Y := by
    have hmul : (f^[n + 1] z).im * (f^[n] z).im ≤ Y ^ 2 := by
      rw [sq]; exact mul_le_mul (hY (n + 1)) (hY n) hfn_pos.le (hfn1_pos.le.trans (hY (n + 1)))
    exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (hfn_pos.le.trans (hY n)))
  have hden_pos : 0 < 2 * Real.sqrt ((f^[n + 1] z).im * (f^[n] z).im) := by positivity
  rw [show ‖f^[n + 1] z - f^[n] z‖ = 2 * Real.sqrt ((f^[n + 1] z).im * (f^[n] z).im) *
      Real.sinh (uhpPoincareDist (f^[n + 1] z) (f^[n] z)) by
    rw [sinh_uhpPoincareDist hfn1 hfn, mul_div_cancel₀ _ hden_pos.ne']]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le zero_le_two)
    (Real.sinh_nonneg_iff.mpr (uhpPoincareDist_nonneg _ _))

private lemma exists_montel_invariant_limit {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f)
    (hzs : IsZeroHyperbolicStepUHP f) :
    ∃ (Y : ℝ) (h : ℂ → ℂ), 0 < Y ∧ DifferentiableOn ℂ h upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, z.im ≤ (h z).im) ∧
      (∀ k : ℕ, h (f^[k] I) = I * (Y : ℂ)) := by
  have hI : I ∈ upperHalfPlaneSet := by simp
  obtain ⟨hp, _⟩ := isFiniteShiftUHP_iff.mp hf
  obtain ⟨hd, hm, _⟩ := isNonEllipticUHP_iff.mp hp.1
  obtain ⟨Y, hY_pos, hY_lim, hY_le⟩ := hf.tendsto_im_iterate hI
  let F : ℕ → ℂ → ℂ := fun n z ↦ f^[n] z - ((f^[n] I).re : ℂ)
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) upperHalfPlaneSet := fun n ↦
    (differentiableOn_iterate_uhp hd hm n).sub (differentiableOn_const _)
  have hF_im : ∀ n : ℕ, ∀ z ∈ upperHalfPlaneSet, z.im ≤ (F n z).im := fun n z hz ↦ by
    simpa [F] using hp.im_le_im_iterate hz n
  have hF_maps : ∀ n : ℕ, MapsTo (F n) upperHalfPlaneSet upperHalfPlaneSet := fun n z hz ↦
    lt_of_lt_of_le hz (hF_im n z hz)
  have hF_base : ∀ n : ℕ, F n I = I * ((f^[n] I).im : ℂ) := fun n ↦ by
    dsimp [F]; apply Complex.ext <;> simp
  have hF_bd : ∀ n : ℕ, ∀ z ∈ upperHalfPlaneSet,
      uhpPoincareDist (F n z) I ≤ uhpPoincareDist z I + Real.arsinh ((Y - 1) / 2) :=
    fun n z hz ↦ by
      have hy1 : 1 ≤ (f^[n] I).im := by simpa using hp.im_le_im_iterate hI n
      have htri := uhpPoincareDist_triangle (hF_maps n hz) (hF_maps n hI) hI
      have hstep1 : uhpPoincareDist (F n z) (F n I) ≤ uhpPoincareDist z I := by
        dsimp [F]; rw [sub_eq_add_neg, sub_eq_add_neg, ← Complex.ofReal_neg,
          uhpPoincareDist_add_real]; exact uhpPoincareDist_iterate_le hd hm hz hI n
      have hstep2 : uhpPoincareDist (F n I) I ≤ Real.arsinh ((Y - 1) / 2) := by
        rw [hF_base n]; exact uhpPoincareDist_I_mul_le hy1 (hY_le n)
      linarith
  obtain ⟨φ, h, hφ, hh_diff, hh_conv⟩ := TauCeti.montel isOpen_upperHalfPlaneSet hF_diff
    (isLocallyBoundedOn_of_uhpPoincareDist_le hI hF_maps hF_bd)
  have hh_im : ∀ z ∈ upperHalfPlaneSet, z.im ≤ (h z).im := fun z hz ↦
    ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp (hh_conv.tendsto_at hz))
      (Eventually.of_forall fun j ↦ hF_im (φ j) z hz)
  have hh_I : h I = I * (Y : ℂ) := tendsto_nhds_unique (hh_conv.tendsto_at hI)
    (((tendsto_const_nhds (x := I)).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hY_lim.comp hφ.tendsto_atTop))).congr fun j ↦ (hF_base (φ j)).symm)
  have hh_inv : ∀ z ∈ upperHalfPlaneSet, h (f z) = h z := fun z hz ↦ by
    have h2 := (hh_conv.tendsto_at hz).add
      ((tendsto_iterate_succ_sub_zero hf hzs hz).comp hφ.tendsto_atTop)
    rw [add_zero] at h2
    refine tendsto_nhds_unique (hh_conv.tendsto_at (hm hz)) (h2.congr fun j ↦ ?_)
    dsimp [F]; rw [← Function.iterate_succ_apply f (φ j) z]; ring
  refine ⟨Y, h, hY_pos, hh_diff, hh_im, fun k ↦ ?_⟩
  induction k with
  | zero => simpa using hh_I
  | succ k ih => rw [Function.iterate_succ_apply', hh_inv _ (hm.iterate k hI), ih]

private lemma one_le_coeff_of_im_ge_nevanlinna {h : ℂ → ℂ} {α : ℝ} {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hh_im : ∀ z ∈ upperHalfPlaneSet, z.im ≤ (h z).im)
    (hrep : ∀ z ∈ upperHalfPlaneSet,
      h z = (α : ℂ) * z + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂ν + (h I).re) :
    1 ≤ α := by
  have hlim_int := (hasUHPInfNontangentialLimit_integral_nevanlinnaKernel_div_id ν).tendsto_pure_im
  have hnorm_top : Tendsto (fun y : ℝ ↦ ‖(y : ℂ) * I‖) atTop atTop :=
    Filter.tendsto_atTop_mono (fun y : ℝ ↦ (le_abs_self y).trans_eq (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one])) tendsto_id
  have hconst0 := tendsto_div_zero_of_norm_atTop hnorm_top ((h I).re : ℂ)
  have hquot : Tendsto (fun y : ℝ ↦ h ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 (α : ℂ)) := by
    have hsum := ((tendsto_const_nhds (x := (α : ℂ))).add hlim_int).add hconst0
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    dsimp only
    rw [hrep _ (mul_I_mem_uhp hy)]
    field_simp [Complex.ofReal_ne_zero.mpr hy.ne', Complex.I_ne_zero]
  have hre_lim : Tendsto (fun y : ℝ ↦ (h ((y : ℂ) * I) / ((y : ℂ) * I)).re) atTop (𝓝 α) :=
    (Complex.continuous_re.continuousAt.tendsto.comp hquot).congr fun _ ↦ rfl
  refine ge_of_tendsto hre_lim ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
  have him_ge : y ≤ (h ((y : ℂ) * I)).im := by simpa using hh_im _ (mul_I_mem_uhp hy)
  have hre_eq : (h ((y : ℂ) * I) / ((y : ℂ) * I)).re = (h ((y : ℂ) * I)).im / y := by
    rw [Complex.div_re, Complex.normSq_apply, show ((y : ℂ) * I).re = 0 by simp,
      show ((y : ℂ) * I).im = y by simp]
    field_simp [hy.ne']; ring
  rw [hre_eq]
  exact (one_le_div hy).mpr him_ge

private lemma norm_one_add_mul_le (t : ℝ) (z : ℂ) :
    ‖1 + (t : ℂ) * z‖ ≤ 1 + |t| * ‖z‖ := by
  calc ‖1 + (t : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * z‖ := norm_add_le _ _
    _ = 1 + |t| * ‖z‖ := by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma nevanlinna_compl_bound {z : ℂ} {t : ℝ} (him1 : 1 ≤ z.im) (hx2 : 2 ≤ |z.re|)
    (ht : |z.re| / 2 < |t - z.re|) :
    ‖z‖⁻¹ * ‖TauCeti.nevanlinnaKernel z t‖ ≤ 4 := by
  have hz_norm2 : 2 ≤ ‖z‖ := hx2.trans (Complex.abs_re_le_norm z)
  have hz_pos : 0 < ‖z‖ := by linarith
  have htz_re : |t - z.re| ≤ ‖(t : ℂ) - z‖ := by simpa using Complex.abs_re_le_norm ((t : ℂ) - z)
  have htz_im : z.im ≤ ‖(t : ℂ) - z‖ := by
    calc z.im = |((t : ℂ) - z).im| := by simp [abs_of_nonneg (by linarith : 0 ≤ z.im)]
      _ ≤ ‖(t : ℂ) - z‖ := Complex.abs_im_le_norm _
  have htz_pos : 0 < ‖(t : ℂ) - z‖ := lt_of_lt_of_le (by linarith) htz_re
  have ht_le : |t| ≤ 3 * |t - z.re| := by
    linarith [show |t| ≤ |t - z.re| + |z.re| by simpa using abs_add_le (t - z.re) z.re]
  have hnum := norm_one_add_mul_le t z
  rw [TauCeti.nevanlinnaKernel_def, norm_div]
  have h1 : ‖z‖⁻¹ * (‖1 + (t : ℂ) * z‖ / ‖(t : ℂ) - z‖) ≤
      1 / (‖z‖ * ‖(t : ℂ) - z‖) + |t| / ‖(t : ℂ) - z‖ := by
    calc ‖z‖⁻¹ * (‖1 + (t : ℂ) * z‖ / ‖(t : ℂ) - z‖)
        ≤ ‖z‖⁻¹ * ((1 + |t| * ‖z‖) / ‖(t : ℂ) - z‖) := by gcongr
      _ = 1 / (‖z‖ * ‖(t : ℂ) - z‖) + |t| / ‖(t : ℂ) - z‖ := by
          field_simp [hz_pos.ne', htz_pos.ne']
  have hterm1 : 1 / (‖z‖ * ‖(t : ℂ) - z‖) ≤ 1 := div_le_one_of_le₀
    (by calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
          _ ≤ ‖z‖ * ‖(t : ℂ) - z‖ :=
              mul_le_mul (by linarith) (him1.trans htz_im) zero_le_one hz_pos.le) (by positivity)
  have hterm2 : |t| / ‖(t : ℂ) - z‖ ≤ 3 := (div_le_iff₀ htz_pos).mpr (by linarith)
  linarith

private lemma tendsto_integral_compl_ball_zero {z : ℕ → ℂ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (him1 : ∀ k : ℕ, 1 ≤ (z k).im)
    (hx_top : Tendsto (fun k : ℕ ↦ |(z k).re|) atTop atTop) :
    Tendsto (fun k : ℕ ↦ ∫ t in {t : ℝ | |t - (z k).re| ≤ |(z k).re| / 2}ᶜ,
        ‖z k‖⁻¹ * ‖TauCeti.nevanlinnaKernel (z k) t‖ ∂ν) atTop (𝓝 0) := by
  let B : ℕ → Set ℝ := fun k ↦ {t : ℝ | |t - (z k).re| ≤ |(z k).re| / 2}
  let g : ℕ → ℝ → ℝ := fun k t ↦
    (B k)ᶜ.indicator (fun s ↦ ‖z k‖⁻¹ * ‖TauCeti.nevanlinnaKernel (z k) s‖) t
  have hB_meas : ∀ k : ℕ, MeasurableSet (B k) := fun k ↦
    isClosed_le (continuous_id.sub continuous_const).abs continuous_const |>.measurableSet
  have hlim : Tendsto (fun k : ℕ ↦ ∫ t : ℝ, g k t ∂ν) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (4 : ℝ)) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun k ↦
        (((TauCeti.measurable_nevanlinnaKernel (z k)).norm.const_mul _).indicator
          (hB_meas k).compl).aestronglyMeasurable
    · filter_upwards [hx_top.eventually_ge_atTop 2] with k hk
      refine ae_of_all _ fun t ↦ ?_
      change ‖(B k)ᶜ.indicator (fun s ↦ ‖z k‖⁻¹ * ‖TauCeti.nevanlinnaKernel (z k) s‖) t‖ ≤ 4
      by_cases ht : t ∈ (B k)ᶜ
      · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (by positivity)]
        exact nevanlinna_compl_bound (him1 k) hk (not_le.mp ht)
      · rw [Set.indicator_of_notMem ht, norm_zero]; norm_num
    · refine ae_of_all _ fun t ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hx_top.eventually_ge_atTop (max 2 (2 * |t| + (1 + |t|) / ε + 1)))
      refine ⟨N, fun k hk ↦ ?_⟩
      have hxk : max 2 (2 * |t| + (1 + |t|) / ε + 1) ≤ |(z k).re| := hN k hk
      have hxk_gt : 2 * |t| + (1 + |t|) / ε + 1 ≤ |(z k).re| := (le_max_right _ _).trans hxk
      have hzk_ge : |(z k).re| ≤ ‖z k‖ := Complex.abs_re_le_norm (z k)
      have hzk_pos : 0 < ‖z k‖ :=
        lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans (hxk.trans hzk_ge))
      have htz_ge : |(z k).re| - |t| ≤ ‖(t : ℂ) - z k‖ := by
        have h1 : |(z k).re| - |t| ≤ |t - (z k).re| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (z k).re t
        exact h1.trans (by simpa using Complex.abs_re_le_norm ((t : ℂ) - z k))
      have hdiv_nn : 0 ≤ (1 + |t|) / ε := div_nonneg (by positivity) hε.le
      have hsub_pos : 0 < |(z k).re| - |t| := by linarith [abs_nonneg t]
      have htz_pos : 0 < ‖(t : ℂ) - z k‖ := lt_of_lt_of_le hsub_pos htz_ge
      have hnum : ‖1 + (t : ℂ) * z k‖ ≤ ‖z k‖ * (1 + |t|) := by
        have h2 : 2 ≤ |(z k).re| := (le_max_left 2 _).trans hxk
        nlinarith [norm_one_add_mul_le t (z k), hzk_ge]
      have hval_le : ‖z k‖⁻¹ * ‖TauCeti.nevanlinnaKernel (z k) t‖ < ε := by
        rw [TauCeti.nevanlinnaKernel_def, norm_div]
        have hq : ‖z k‖⁻¹ * (‖1 + (t : ℂ) * z k‖ / ‖(t : ℂ) - z k‖) ≤
            (1 + |t|) / (|(z k).re| - |t|) :=
          (by gcongr : ‖z k‖⁻¹ * (‖1 + (t : ℂ) * z k‖ / ‖(t : ℂ) - z k‖) ≤
              ‖z k‖⁻¹ * ((‖z k‖ * (1 + |t|)) / ‖(t : ℂ) - z k‖)).trans
            ((by field_simp [hzk_pos.ne'] :
              ‖z k‖⁻¹ * ((‖z k‖ * (1 + |t|)) / ‖(t : ℂ) - z k‖) =
                (1 + |t|) / ‖(t : ℂ) - z k‖).le.trans
              (div_le_div_of_nonneg_left (by positivity) hsub_pos htz_ge))
        refine hq.trans_lt ((div_lt_iff₀ hsub_pos).mpr ?_)
        have hmul := mul_lt_mul_of_pos_left
          (show (1 + |t|) / ε < |(z k).re| - |t| by linarith [abs_nonneg t]) hε
        rwa [mul_div_cancel₀ _ hε.ne'] at hmul
      rw [Real.dist_eq, sub_zero]; dsimp [g]
      by_cases ht : t ∈ (B k)ᶜ
      · rw [Set.indicator_of_mem ht, abs_of_nonneg (by positivity)]; exact hval_le
      · rw [Set.indicator_of_notMem ht, abs_zero]; exact hε
  rw [integral_zero] at hlim
  exact hlim.congr fun k ↦ integral_indicator (hB_meas k).compl

private lemma sq_integral_le_mul_measureReal (μ : Measure ℝ) [IsFiniteMeasure μ]
    {g : ℝ → ℝ} (hg_nn : ∀ t : ℝ, 0 ≤ g t) (hg_meas : AEStronglyMeasurable g μ)
    {C : ℝ} (hg_bd : ∀ t : ℝ, g t ≤ C) :
    (∫ t : ℝ, g t ∂μ) ^ 2 ≤ (∫ t : ℝ, g t ^ 2 ∂μ) * μ.real univ := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hg_mem : MemLp g (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hg_meas (max C 0) (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (hg_nn t)]; exact (hg_bd t).trans (le_max_left C 0))
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall hg_nn) (Eventually.of_forall fun _ ↦ zero_le_one) hg_mem (memLp_const 1)
  have h_lhs : ∫ t : ℝ, g t * 1 ∂μ = ∫ t : ℝ, g t ∂μ := by simp
  have h_g2 : ∫ t : ℝ, g t ^ (2 : ℝ) ∂μ = ∫ t : ℝ, g t ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun t ↦ Real.rpow_two (g t))
  have h_one2 : ∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μ = μ.real univ := by simp [integral_const]
  rw [h_lhs, h_g2, h_one2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
  have hsq := pow_le_pow_left₀ (integral_nonneg hg_nn) hcs 2
  rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun t ↦ sq_nonneg (g t)),
    Real.sq_sqrt measureReal_nonneg] at hsq

private lemma tendsto_measureReal_abs_ge_zero (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Tendsto (fun R : ℝ ↦ ν.real {t : ℝ | R ≤ |t|}) atTop (𝓝 0) := by
  have hmeas : ∀ R : ℝ, MeasurableSet {s : ℝ | R ≤ |s|} := fun R ↦
    isClosed_le continuous_const continuous_abs |>.measurableSet
  have hlim : Tendsto (fun R : ℝ ↦ ∫ t : ℝ, {s : ℝ | R ≤ |s|}.indicator (1 : ℝ → ℝ) t ∂ν)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun R ↦ (measurable_const.indicator (hmeas R)).aestronglyMeasurable)
      (Eventually.of_forall fun R ↦ ae_of_all _ fun t ↦ ?_) (integrable_const _) ?_
    · by_cases ht : R ≤ |t| <;> simp [ht]
    · refine ae_of_all _ fun t ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop |t|] with R hR
      have hnot : t ∉ {s : ℝ | R ≤ |s|} := fun ht ↦ not_le_of_gt hR ht
      exact (Set.indicator_of_notMem hnot (1 : ℝ → ℝ)).symm
  rw [integral_zero] at hlim
  exact hlim.congr fun R ↦ integral_indicator_one (hmeas R)

private lemma tendsto_integral_ball_zero {z : ℕ → ℂ} {Y : ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν] (him1 : ∀ k : ℕ, 1 ≤ (z k).im)
    (hx_top : Tendsto (fun k : ℕ ↦ |(z k).re|) atTop atTop)
    (hint_le : ∀ k : ℕ, ∫ t : ℝ, (1 + t ^ 2) / Complex.normSq ((t : ℂ) - z k) ∂ν ≤ Y) :
    Tendsto (fun k : ℕ ↦ ∫ t in {t : ℝ | |t - (z k).re| ≤ |(z k).re| / 2},
        ‖z k‖⁻¹ * ‖TauCeti.nevanlinnaKernel (z k) t‖ ∂ν) atTop (𝓝 0) := by
  let B : ℕ → Set ℝ := fun k ↦ {t : ℝ | |t - (z k).re| ≤ |(z k).re| / 2}
  have hB_meas_zero : Tendsto (fun k : ℕ ↦ ν.real (B k)) atTop (𝓝 0) := by
    have htail := (tendsto_measureReal_abs_ge_zero ν).comp
      (hx_top.const_mul_atTop' (by norm_num : (0 : ℝ) < 1 / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
      (fun _ ↦ measureReal_nonneg) fun k ↦ measureReal_mono fun t ht ↦ ?_
    change 1 / 2 * |(z k).re| ≤ |t|
    have h1 : |(z k).re| - |t| ≤ |t - (z k).re| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (z k).re t
    have htB : |t - (z k).re| ≤ |(z k).re| / 2 := ht; linarith
  have hupper : Tendsto (fun k : ℕ ↦ Real.sqrt (2 * Y * ν.real (B k))) atTop (𝓝 0) := by
    have hc := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := 2 * Y)).mul hB_meas_zero)
    rw [mul_zero, Real.sqrt_zero] at hc
    exact hc.congr fun _ ↦ rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun k ↦ integral_nonneg fun _ ↦ by positivity) fun k ↦ ?_
  let μk : Measure ℝ := ν.restrict (B k)
  let g : ℝ → ℝ := fun t ↦ ‖z k‖⁻¹ * ‖TauCeti.nevanlinnaKernel (z k) t‖
  have hzk_ge1 : 1 ≤ ‖z k‖ := (him1 k).trans ((le_abs_self _).trans (Complex.abs_im_le_norm (z k)))
  have hzk_pos : 0 < ‖z k‖ := lt_of_lt_of_le zero_lt_one hzk_ge1
  have hz_uhp : z k ∈ upperHalfPlaneSet := lt_of_lt_of_le zero_lt_one (him1 k)
  set M : ℝ := ‖z k‖⁻¹ * ((‖z k + I‖ + ‖z k - I‖) / (‖z k + I‖ - ‖z k - I‖))
  have hM : ∀ t : ℝ, g t ≤ M := fun t ↦
    mul_le_mul_of_nonneg_left (TauCeti.norm_nevanlinnaKernel_le hz_uhp t) (by positivity)
  have hg_meas : AEStronglyMeasurable g μk :=
    ((TauCeti.measurable_nevanlinnaKernel (z k)).norm.const_mul _).aestronglyMeasurable
  have hcs := sq_integral_le_mul_measureReal μk (fun _ ↦ by positivity) hg_meas hM
  rw [show μk.real univ = ν.real (B k) by simp [μk]] at hcs
  have hg2_le : ∀ t : ℝ, g t ^ 2 ≤ 2 * ((1 + t ^ 2) / Complex.normSq ((t : ℂ) - z k)) := fun t ↦ by
    dsimp [g]
    rw [TauCeti.nevanlinnaKernel_def, norm_div, mul_pow, inv_pow, div_pow,
      Complex.normSq_eq_norm_sq ((t : ℂ) - z k)]
    have hden_pos : 0 < ‖(t : ℂ) - z k‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hz_uhp (by
      calc (z k).im = |((t : ℂ) - z k).im| := by simp [abs_of_nonneg (zero_le_one.trans (him1 k))]
        _ ≤ ‖(t : ℂ) - z k‖ := Complex.abs_im_le_norm _))
    have hnum_le : ‖1 + (t : ℂ) * z k‖ ≤ ‖z k‖ * (1 + |t|) := by
      nlinarith [norm_one_add_mul_le t (z k)]
    have h1t_sq : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    calc (‖z k‖ ^ 2)⁻¹ * (‖1 + (t : ℂ) * z k‖ ^ 2 / ‖(t : ℂ) - z k‖ ^ 2)
        ≤ (‖z k‖ ^ 2)⁻¹ * ((‖z k‖ * (1 + |t|)) ^ 2 / ‖(t : ℂ) - z k‖ ^ 2) := by gcongr
      _ = (1 + |t|) ^ 2 / ‖(t : ℂ) - z k‖ ^ 2 := by
          rw [mul_pow]; field_simp [hzk_pos.ne', hden_pos.ne']
      _ ≤ 2 * ((1 + t ^ 2) / ‖(t : ℂ) - z k‖ ^ 2) :=
          (div_le_div_of_nonneg_right h1t_sq hden_pos.le).trans_eq (by rw [mul_div_assoc])
  have hrhs_int : Integrable (fun t : ℝ ↦ (1 + t ^ 2) / Complex.normSq ((t : ℂ) - z k)) ν := by
    have him_int := (Complex.imCLM.integrable_comp
      (TauCeti.integrable_nevanlinnaKernel hz_uhp ν)).congr (Eventually.of_forall fun t ↦ by
        change Complex.im (TauCeti.nevanlinnaKernel (z k) t) =
          (z k).im * ((1 + t ^ 2) / Complex.normSq ((t : ℂ) - z k))
        rw [TauCeti.nevanlinnaKernel_im, mul_div_assoc])
    have him_ne : (z k).im ≠ 0 := by linarith [him1 k]
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr him_ne) _).mp him_int
  have hg2_int : Integrable (fun t : ℝ ↦ g t ^ 2) μk :=
    Integrable.of_bound (((TauCeti.measurable_nevanlinnaKernel (z k)).norm.const_mul _).pow_const 2
      |>.aestronglyMeasurable) (max M 0 ^ 2) (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (by positivity) ((hM t).trans (le_max_left M 0)) 2)
  have hmono : ∫ t in B k, (1 + t ^ 2) / Complex.normSq ((t : ℂ) - z k) ∂ν ≤
      ∫ t : ℝ, (1 + t ^ 2) / Complex.normSq ((t : ℂ) - z k) ∂ν :=
    setIntegral_le_integral hrhs_int (Eventually.of_forall fun _ ↦
      div_nonneg (by positivity) (Complex.normSq_nonneg _))
  have hint_g2_le : ∫ t : ℝ, g t ^ 2 ∂μk ≤ 2 * Y :=
    (integral_mono_ae hg2_int (hrhs_int.const_mul 2).restrict (Eventually.of_forall hg2_le)).trans
      ((integral_const_mul _ _).le.trans ((mul_le_mul_of_nonneg_left hmono zero_le_two).trans
        (mul_le_mul_of_nonneg_left (hint_le k) zero_le_two)))
  exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_right hint_g2_le measureReal_nonneg))

/-- Every parabolic self-map `f` of `upperHalfPlaneSet` of finite shift at `∞` has positive
hyperbolic step. -/
theorem IsFiniteShiftUHP.isPositiveHyperbolicStepUHP {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f) :
    IsPositiveHyperbolicStepUHP f := by
  obtain ⟨hp, _⟩ := isFiniteShiftUHP_iff.mp hf
  refine hp.zeroHyperbolicStep_or_positiveHyperbolicStep.1.resolve_left fun hzs ↦ ?_
  -- Step 1: extract an `f`-invariant Montel limit `h` with `h (f^[k] I) = I * Y` and write its
  -- Nevanlinna representation with linear slope `α ≥ 1`.
  have hI : I ∈ upperHalfPlaneSet := by simp
  obtain ⟨Y, h, _, hh_diff, hh_im, hh_it⟩ := exists_montel_invariant_limit hf hzs
  obtain ⟨ν, α, hν_fin, hα_nn, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add
    hh_diff (fun z hz ↦ hz.le.trans (hh_im z hz))
  let _ : IsFiniteMeasure ν := hν_fin
  have hα_ge1 : 1 ≤ α := one_le_coeff_of_im_ge_nevanlinna hh_im hrep
  -- Step 2: evaluate `Im h(z_k) = Y` along `z_k = f^[k] I` to bound the Poisson integral uniformly.
  let z : ℕ → ℂ := fun k ↦ f^[k] I
  have hz_uhp : ∀ k : ℕ, z k ∈ upperHalfPlaneSet := fun k ↦
    (isNonEllipticUHP_iff.mp hp.1).2.1.iterate k hI
  have him1 : ∀ k : ℕ, 1 ≤ (z k).im := fun k ↦ by simpa [z] using hp.im_le_im_iterate hI k
  have hx_top := tendsto_abs_re_iterate_atTop hf hI
  have hz_norm_top := tendsto_iterate_norm_atTop hp hI
  have hint_le : ∀ k : ℕ, ∫ t : ℝ, (1 + t ^ 2) / Complex.normSq ((t : ℂ) - z k) ∂ν ≤ Y := fun k ↦ by
    have heval := congrArg Complex.im (hrep (z k) (hz_uhp k))
    rw [hh_it k] at heval
    simp only [I_re, I_im, ofReal_re, ofReal_im, mul_im, add_im, one_mul, zero_mul,
      add_zero, zero_add] at heval
    rw [im_integral_nevanlinnaKernel ν (hz_uhp k), show
      ∫ t : ℝ, (z k).im * (1 + t ^ 2) / Complex.normSq ((t : ℂ) - z k) ∂ν =
        (z k).im * ∫ t : ℝ, (1 + t ^ 2) / Complex.normSq ((t : ℂ) - z k) ∂ν by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_div_assoc _ _ _)] at heval
    have hα_term : 0 ≤ α * (z k).im := mul_nonneg hα_nn (zero_le_one.trans (him1 k))
    have hint_nn : 0 ≤ ∫ t : ℝ, (1 + t ^ 2) / Complex.normSq ((t : ℂ) - z k) ∂ν :=
      integral_nonneg fun _ ↦ div_nonneg (by positivity) (Complex.normSq_nonneg _)
    nlinarith [him1 k, hα_term, hint_nn]
  -- Step 3: split the Nevanlinna integral into `B_k` and `B_kᶜ` to show `h(z_k) / z_k → α`,
  -- contradicting `h(z_k) / z_k = (I * Y) / z_k → 0`.
  have hnorm_int0 : Tendsto (fun k : ℕ ↦
      ∫ t : ℝ, ‖z k‖⁻¹ * ‖TauCeti.nevanlinnaKernel (z k) t‖ ∂ν) atTop (𝓝 0) := by
    have hsum := (tendsto_integral_ball_zero him1 hx_top hint_le).add
      (tendsto_integral_compl_ball_zero (ν := ν) him1 hx_top)
    rw [add_zero] at hsum
    refine hsum.congr fun k ↦ ?_
    have hBm : MeasurableSet {t : ℝ | |t - (z k).re| ≤ |(z k).re| / 2} :=
      isClosed_le (continuous_id.sub continuous_const).abs continuous_const |>.measurableSet
    exact integral_add_compl hBm
      ((TauCeti.integrable_nevanlinnaKernel (hz_uhp k) ν).norm.const_mul ‖z k‖⁻¹)
  have hint_div0 : Tendsto (fun k : ℕ ↦
      (∫ t : ℝ, TauCeti.nevanlinnaKernel (z k) t ∂ν) / z k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_int0
        (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [norm_div]
        exact (div_le_div_of_nonneg_right (norm_integral_le_integral_norm _)
          (norm_nonneg _)).trans_eq (by rw [div_eq_inv_mul, integral_const_mul]))
  have hlim_α : Tendsto (fun k : ℕ ↦ h (z k) / z k) atTop (𝓝 (α : ℂ)) := by
    have hsum := ((tendsto_const_nhds (x := (α : ℂ))).add hint_div0).add
      (tendsto_div_zero_of_norm_atTop (f := z) hz_norm_top ((h I).re : ℂ))
    rw [add_zero, add_zero] at hsum
    refine hsum.congr fun k ↦ ?_
    have hzk_ne : z k ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one
      ((him1 k).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))))
    rw [hrep (z k) (hz_uhp k)]; field_simp [hzk_ne]
  have hlim_0 : Tendsto (fun k : ℕ ↦ h (z k) / z k) atTop (𝓝 0) :=
    (tendsto_div_zero_of_norm_atTop (f := z) hz_norm_top (I * (Y : ℂ))).congr
      fun k ↦ by rw [hh_it k]
  linarith [Complex.ofReal_eq_zero.mp (tendsto_nhds_unique hlim_α hlim_0)]

/-- Every parabolic self-map `g` of `Metric.ball (0 : ℂ) 1` of finite shift at `τ` has positive
hyperbolic step at `τ`. -/
theorem IsFiniteShiftDiscAt.isPositiveHyperbolicStepDiscAt {g : ℂ → ℂ} {τ : ℂ}
    (hg : IsFiniteShiftDiscAt g τ) :
    IsPositiveHyperbolicStepDiscAt g τ := by
  obtain ⟨hp, _⟩ := isFiniteShiftDiscAt_iff.mp hg
  obtain ⟨hd, hm, _, hang⟩ := isParabolicDiscAt_iff.mp hp
  have hτ : ‖τ‖ = 1 := (hasAngularDerivAt_iff.mp hang).1
  rw [isPositiveHyperbolicStepDiscAt_iff_isPositiveHyperbolicStepUHP hτ hd hm]
  exact ((isFiniteShiftDiscAt_iff_isFiniteShiftUHP hτ hd hm).mp hg).isPositiveHyperbolicStepUHP

end FiniteShiftImpliesPositiveStep

/-! ### Section 2: Infinite-Shift Positive-Hyperbolic-Step Witness `z + Complex.sqrt z` -/

section AddSqrtWitness

private lemma mem_slitPlane_of_uhp {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : z ∈ slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (hz : 0 < z.im).ne')

private lemma sqrt_re_pos_of_uhp {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : 0 < (Complex.sqrt z).re :=
  (Complex.sqrt_re_pos_iff z).mpr (mem_slitPlane_of_uhp hz)

private lemma sqrt_im_eq_of_uhp {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    (Complex.sqrt z).im = Real.sqrt ((‖z‖ - z.re) / 2) :=
  Complex.cpow_inv_two_im_eq_sqrt (hz : 0 < z.im).le

private lemma sqrt_re_eq (z : ℂ) : (Complex.sqrt z).re = Real.sqrt ((‖z‖ + z.re) / 2) :=
  Complex.cpow_inv_two_re z

private lemma sqrt_im_pos_of_uhp {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    0 < (Complex.sqrt z).im := by
  rw [sqrt_im_eq_of_uhp hz]; refine Real.sqrt_pos.mpr (div_pos (sub_pos.mpr ?_) zero_lt_two)
  have hsq : z.re ^ 2 < ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have him : 0 < z.im := hz; nlinarith [mul_pos him him]
  exact (le_abs_self z.re).trans_lt
    ((sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by rwa [sq_abs]))

private lemma re_eq_sub_sq_sqrt (z : ℂ) :
    z.re = (Complex.sqrt z).re ^ 2 - (Complex.sqrt z).im ^ 2 := by
  have h := congrArg Complex.re (Complex.sq_sqrt z); rw [sq, mul_re] at h; linarith

private lemma im_eq_two_mul_sqrt (z : ℂ) :
    z.im = 2 * (Complex.sqrt z).re * (Complex.sqrt z).im := by
  have h := congrArg Complex.im (Complex.sq_sqrt z); rw [sq, mul_im] at h; linarith

private lemma norm_sqrt_sq (z : ℂ) : ‖Complex.sqrt z‖ ^ 2 = ‖z‖ := by
  rw [← norm_pow, Complex.sq_sqrt]

private lemma norm_add_sqrt_eq (z : ℂ) : ‖z + Complex.sqrt z‖ =
    Real.sqrt (((Complex.sqrt z).re ^ 2 + (Complex.sqrt z).re + (Complex.sqrt z).im ^ 2) ^ 2 +
      (Complex.sqrt z).im ^ 2) := by
  set u : ℝ := (Complex.sqrt z).re; set v : ℝ := (Complex.sqrt z).im
  have hz_re := re_eq_sub_sq_sqrt z; have hz_im := im_eq_two_mul_sqrt z
  rw [← Real.sqrt_sq (norm_nonneg (z + Complex.sqrt z)), show ‖z + Complex.sqrt z‖ ^ 2 =
      (u ^ 2 + u + v ^ 2) ^ 2 + v ^ 2 by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, add_im, hz_re, hz_im, u, v]; ring]

private lemma mapsTo_add_sqrt_uhp :
    MapsTo (fun z : ℂ ↦ z + Complex.sqrt z) upperHalfPlaneSet upperHalfPlaneSet := fun z hz ↦ by
  change 0 < (z + Complex.sqrt z).im; rw [add_im]; exact add_pos hz (sqrt_im_pos_of_uhp hz)

private lemma sqrt_I_re_im :
    (Complex.sqrt I).re = (Real.sqrt 2)⁻¹ ∧ (Complex.sqrt I).im = (Real.sqrt 2)⁻¹ := by
  rw [sqrt_re_eq, sqrt_im_eq_of_uhp (by simp), Complex.norm_I, Complex.I_re, add_zero, sub_zero,
    one_div, Real.sqrt_inv]; exact ⟨rfl, rfl⟩

private lemma add_sqrt_im_sq_step {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    0 < (Complex.sqrt (z + Complex.sqrt z)).im ^ 2 - (Complex.sqrt z).im ^ 2 ∧
      (Complex.sqrt (z + Complex.sqrt z)).im ^ 2 - (Complex.sqrt z).im ^ 2 ≤
        (Complex.sqrt z).im ^ 2 / (4 * ‖Complex.sqrt z‖ ^ 2) := by
  have hf_uhp : z + Complex.sqrt z ∈ upperHalfPlaneSet := mapsTo_add_sqrt_uhp hz
  set u : ℝ := (Complex.sqrt z).re; set v : ℝ := (Complex.sqrt z).im
  have hu_pos : 0 < u := sqrt_re_pos_of_uhp hz; have hv_pos : 0 < v := sqrt_im_pos_of_uhp hz
  set A : ℝ := u ^ 2 + u + v ^ 2
  have hA_pos : 0 < A := by positivity
  have hre_f : (z + Complex.sqrt z).re = A - 2 * v ^ 2 := by
    rw [add_re, re_eq_sub_sq_sqrt z]; dsimp [u, v, A]; ring
  have him_f_sq : (Complex.sqrt (z + Complex.sqrt z)).im ^ 2 =
      (Real.sqrt (A ^ 2 + v ^ 2) - (A - 2 * v ^ 2)) / 2 := by
    rw [sqrt_im_eq_of_uhp hf_uhp, norm_add_sqrt_eq z, hre_f]
    exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ((by linarith [sq_nonneg v] : A - 2 * v ^ 2 ≤ A)
      |>.trans (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg v])))) zero_le_two)
  have hdiff_eq : (Complex.sqrt (z + Complex.sqrt z)).im ^ 2 - v ^ 2 =
      v ^ 2 / (2 * (Real.sqrt (A ^ 2 + v ^ 2) + A)) := by
    rw [him_f_sq]; have hden_pos : 0 < Real.sqrt (A ^ 2 + v ^ 2) + A := by positivity
    have hsq : Real.sqrt (A ^ 2 + v ^ 2) ^ 2 = A ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hden_pos.ne']; nlinarith
  rw [hdiff_eq]; refine ⟨by positivity, ?_⟩
  have hw_sq : ‖Complex.sqrt z‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [u, v]; ring
  have hA_gt : ‖Complex.sqrt z‖ ^ 2 ≤ A := by rw [hw_sq]; dsimp [A]; linarith
  have hsqrt_ge : A ≤ Real.sqrt (A ^ 2 + v ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg v])
  have hw_pos : 0 < ‖Complex.sqrt z‖ ^ 2 := by rw [hw_sq]; positivity
  exact div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by linarith [hA_gt, hsqrt_ge])

private lemma add_sqrt_re_sq_gt {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    (Complex.sqrt z).re ^ 2 + (Complex.sqrt z).re < (Complex.sqrt (z + Complex.sqrt z)).re ^ 2 := by
  set u : ℝ := (Complex.sqrt z).re; set v : ℝ := (Complex.sqrt z).im
  have hu_pos : 0 < u := sqrt_re_pos_of_uhp hz; have hv_pos : 0 < v := sqrt_im_pos_of_uhp hz
  set A : ℝ := u ^ 2 + u + v ^ 2
  have hA_lt : A < Real.sqrt (A ^ 2 + v ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith [mul_pos hv_pos hv_pos])
  have hre_f : (z + Complex.sqrt z).re = u ^ 2 + u - v ^ 2 := by
    rw [add_re, re_eq_sub_sq_sqrt z]; dsimp [u, v]; ring
  have hre_sq : (Complex.sqrt (z + Complex.sqrt z)).re ^ 2 =
      (Real.sqrt (A ^ 2 + v ^ 2) + (u ^ 2 + u - v ^ 2)) / 2 := by
    rw [sqrt_re_eq, norm_add_sqrt_eq z, hre_f]; refine Real.sq_sqrt (div_nonneg ?_ zero_le_two)
    linarith [show (0 : ℝ) ≤ 2 * (u ^ 2 + u) by positivity,
      show u ^ 2 + u - v ^ 2 + A = 2 * (u ^ 2 + u) by dsimp [A]; ring]
  rw [hre_sq]; dsimp [A] at hA_lt; linarith

private lemma half_lt_inv_sqrt_two : (1 : ℝ) / 2 < (Real.sqrt 2)⁻¹ := by
  rw [one_div, inv_lt_inv₀ zero_lt_two (Real.sqrt_pos.mpr zero_lt_two),
    show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma iterate_add_sqrt_succ_I (n : ℕ) :
    (fun z : ℂ ↦ z + Complex.sqrt z)^[n + 1] I = (fun z : ℂ ↦ z + Complex.sqrt z)^[n] I +
      Complex.sqrt ((fun z : ℂ ↦ z + Complex.sqrt z)^[n] I) :=
  Function.iterate_succ_apply' (fun z : ℂ ↦ z + Complex.sqrt z) n I

private lemma iterate_add_sqrt_re_lower (n : ℕ) : (Real.sqrt 2)⁻¹ + (n : ℝ) / 4 ≤
    (Complex.sqrt ((fun z : ℂ ↦ z + Complex.sqrt z)^[n] I)).re := by
  let f : ℂ → ℂ := fun z ↦ z + Complex.sqrt z
  have hinv_gt_half := half_lt_inv_sqrt_two
  induction n with
  | zero => simp [sqrt_I_re_im.1]
  | succ n ih =>
    have hzn_uhp : f^[n] I ∈ upperHalfPlaneSet := mapsTo_add_sqrt_uhp.iterate n (by simp)
    have hzn1_uhp : f^[n + 1] I ∈ upperHalfPlaneSet := mapsTo_add_sqrt_uhp.iterate (n + 1) (by simp)
    set un : ℝ := (Complex.sqrt (f^[n] I)).re; set un1 : ℝ := (Complex.sqrt (f^[n + 1] I)).re
    have hun_gt : 1 / 2 < un := by linarith [show (0 : ℝ) ≤ (n : ℝ) / 4 by positivity]
    have hstep : un ^ 2 + un < un1 ^ 2 := by
      simpa only [un, un1, f, iterate_add_sqrt_succ_I n] using add_sqrt_re_sq_gt hzn_uhp
    have hlt : un + 1 / 4 < un1 := (sq_lt_sq₀ (by positivity) (sqrt_re_pos_of_uhp hzn1_uhp).le).mp
      ((by nlinarith : (un + 1 / 4) ^ 2 < un ^ 2 + un).trans hstep)
    push_cast; linarith

private lemma sum_range_four_div_sq_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (4 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 4 := by
  induction n with
  | zero => simp
  | succ m _ =>
    have htele : ∀ k : ℕ, (4 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤
        4 / ((k : ℝ) + 1) - 4 / ((k : ℝ) + 2) := fun k ↦ by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [show 4 / ((k : ℝ) + 1) - 4 / ((k : ℝ) + 2) =
          4 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) by field_simp [hk1.ne', hk2.ne']; ring]
      exact div_le_div_of_nonneg_left zero_le_four (mul_pos hk1 hk2) (by nlinarith)
    have hsub : ∑ k ∈ Finset.range (m + 1), (4 / ((k : ℝ) + 1) - 4 / ((k : ℝ) + 2)) =
        4 - 4 / (((m + 1 : ℕ) : ℝ) + 1) := by
      have hlhs : ∑ k ∈ Finset.range (m + 1), (4 / ((k : ℝ) + 1) - 4 / ((k : ℝ) + 2)) =
          ∑ k ∈ Finset.range (m + 1),
            (4 / ((k : ℝ) + 1) - 4 / (((k + 1 : ℕ) : ℝ) + 1)) :=
        Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
      rw [hlhs, Finset.sum_range_sub' (fun k : ℕ ↦ (4 : ℝ) / ((k : ℝ) + 1)) (m + 1)]; norm_num
    exact (Finset.sum_le_sum fun k _ ↦ htele k).trans
      (hsub.le.trans (by linarith [show 0 ≤ 4 / (((m + 1 : ℕ) : ℝ) + 1) by positivity]))

/-- Using the principal branch `Complex.sqrt` on `upperHalfPlaneSet`, `z ↦ z + Complex.sqrt z` is
parabolic with Denjoy–Wolff point at `∞`. -/
theorem isParabolicAtInf_add_sqrt : IsParabolicAtInf (fun z : ℂ ↦ z + Complex.sqrt z) := by
  let f : ℂ → ℂ := fun z ↦ z + Complex.sqrt z
  have hdiff : DifferentiableOn ℂ f upperHalfPlaneSet :=
    differentiableOn_id.add (Complex.differentiableOn_sqrt.mono fun _ hz ↦ mem_slitPlane_of_uhp hz)
  have hnofix : ∀ z ∈ upperHalfPlaneSet, f z ≠ z := fun z hz hfix ↦ by
    have him := congrArg Complex.im hfix; dsimp [f] at him; linarith [sqrt_im_pos_of_uhp hz]
  have hf_ne : IsNonEllipticUHP f := isNonEllipticUHP_iff.mpr ⟨hdiff, mapsTo_add_sqrt_uhp, hnofix⟩
  have hI : I ∈ upperHalfPlaneSet := by simp
  have him_ge1 : ∀ n : ℕ, 1 ≤ (f^[n] I).im := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : (f^[n + 1] I).im = (f^[n] I).im + (Complex.sqrt (f^[n] I)).im := by
        rw [Function.iterate_succ_apply']; rfl
      linarith [sqrt_im_pos_of_uhp (mapsTo_add_sqrt_uhp.iterate n hI)]
  have hinf : uhpDenjoyWolffPt f = ∞ := by
    rcases hf_ne.uhpDenjoyWolffPt_spec.1 with hinf | ⟨t, ht⟩; · exact hinf
    exfalso
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
      ((hf_ne.uhpDenjoyWolffPt_spec.2.2.1 t ht).tendsto_at hI) 1 one_pos)
    have hlt1 : ‖f^[N] I - (t : ℂ)‖ < 1 := by simpa [Complex.dist_eq] using hN N le_rfl
    have him_le : 1 ≤ ‖f^[N] I - (t : ℂ)‖ := (him_ge1 N).trans
      ((by simp [abs_of_nonneg (zero_le_one.trans (him_ge1 N))] :
        (f^[N] I).im = |(f^[N] I - (t : ℂ)).im|).trans_le (Complex.abs_im_le_norm _))
    linarith
  refine isParabolicAtInf_iff.mpr ⟨hf_ne, hinf, fun δ _ ↦ ?_⟩
  have hsqrt_norm : Tendsto (fun z : ℂ ↦ 1 / Real.sqrt ‖z‖)
      (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_norm_uhpInfCone δ))
  have hsqrt_div0 : Tendsto (fun z : ℂ ↦ Complex.sqrt z / z)
      (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hsqrt_norm.congr' ?_)
    filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall fun z hz ↦ hz)] with z hz
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (mem_uhpInfCone_iff.mp hz).1
      ((le_abs_self _).trans (Complex.abs_im_le_norm z))
    rw [norm_div, show ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ by
      rw [← norm_sqrt_sq z, Real.sqrt_sq (norm_nonneg _)]]
    have hsr_pos : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.mpr hz_pos
    conv_rhs => enter [2]; rw [(Real.mul_self_sqrt hz_pos.le).symm]
    field_simp [hsr_pos.ne']
  have hsum := (tendsto_const_nhds (x := (1 : ℂ))).add hsqrt_div0
  rw [add_zero] at hsum
  refine hsum.congr' (eventually_inf_principal.mpr (Eventually.of_forall fun z hz ↦ ?_))
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have : 0 < z.im := (mem_uhpInfCone_iff.mp hz).1; simp [h0] at this
  dsimp [f]; field_simp [hz_ne]

/-- The map `z ↦ z + Complex.sqrt z` has infinite shift at `∞`. -/
theorem isInfiniteShiftUHP_add_sqrt : IsInfiniteShiftUHP (fun z : ℂ ↦ z + Complex.sqrt z) := by
  let f : ℂ → ℂ := fun z ↦ z + Complex.sqrt z
  have hI : I ∈ upperHalfPlaneSet := by simp
  refine isParabolicAtInf_add_sqrt.finiteShift_or_infiniteShift.1.resolve_left fun hfin ↦ ?_
  obtain ⟨B, hB⟩ := hfin.bddAbove_im_iterate hI
  have hv_ge : ∀ n : ℕ, (Real.sqrt 2)⁻¹ ≤ (Complex.sqrt (f^[n] I)).im := fun n ↦ by
    induction n with
    | zero => exact sqrt_I_re_im.2.ge
    | succ n ih =>
      have hzn := mapsTo_add_sqrt_uhp.iterate n hI
      have hzn1 := mapsTo_add_sqrt_uhp.iterate (n + 1) hI
      have hstep : 0 < (Complex.sqrt (f^[n + 1] I)).im ^ 2 - (Complex.sqrt (f^[n] I)).im ^ 2 := by
        simpa only [f, iterate_add_sqrt_succ_I n] using (add_sqrt_im_sq_step hzn).1
      exact ih.trans ((sq_lt_sq₀ (sqrt_im_pos_of_uhp hzn).le (sqrt_im_pos_of_uhp hzn1).le).mp
        (sub_pos.mp hstep)).le
  have hy_ge : ∀ n : ℕ, 1 + (n : ℝ) * (Real.sqrt 2)⁻¹ ≤ (f^[n] I).im := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : (f^[n + 1] I).im = (f^[n] I).im + (Complex.sqrt (f^[n] I)).im := by
        rw [Function.iterate_succ_apply']; rfl
      have hv := hv_ge n; push_cast; linarith
  have hpos_inv : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - 1) / (Real.sqrt 2)⁻¹)
  have hgt : B < 1 + (n : ℝ) * (Real.sqrt 2)⁻¹ := by linarith [(div_lt_iff₀ hpos_inv).mp hn]
  have hle_B : (f^[n] I).im ≤ B := hB ⟨n, rfl⟩
  linarith [hy_ge n]

/-- The map `z ↦ z + Complex.sqrt z` has positive hyperbolic step at `∞`. -/
theorem isPositiveHyperbolicStepUHP_add_sqrt :
    IsPositiveHyperbolicStepUHP (fun z : ℂ ↦ z + Complex.sqrt z) := by
  let f : ℂ → ℂ := fun z ↦ z + Complex.sqrt z
  have hp := isParabolicAtInf_add_sqrt
  have hI : I ∈ upperHalfPlaneSet := by simp
  rw [hp.isPositiveHyperbolicStepUHP_iff_not_tendsto_at hI,
    ← hp.uhpPommerenkeStep_eq_zero_iff_tendsto hI]
  -- Step 1: bound `v_n² = (Im √(f^[n] I))²` inductively by `(1/2) * exp(∑_{k < n} 4/(k + 2)²)`.
  set V : ℝ := Real.sqrt (Real.exp 4 / 2)
  have hV_pos : 0 < V := Real.sqrt_pos.mpr (by positivity)
  have hinv_gt_half := half_lt_inv_sqrt_two
  have hv_sq_prod : ∀ n : ℕ, (Complex.sqrt (f^[n] I)).im ^ 2 ≤
      (1 / 2 : ℝ) * Real.exp (∑ k ∈ Finset.range n, (4 : ℝ) / ((k : ℝ) + 2) ^ 2) := fun n ↦ by
    induction n with
    | zero =>
      rw [Function.iterate_zero, id_eq, sqrt_I_re_im.2, inv_pow,
        Real.sq_sqrt zero_le_two, Finset.sum_range_zero, Real.exp_zero, mul_one, one_div]
    | succ n ih =>
      have hzn := mapsTo_add_sqrt_uhp.iterate n hI
      have hstep : (Complex.sqrt (f^[n + 1] I)).im ^ 2 - (Complex.sqrt (f^[n] I)).im ^ 2 ≤
          (Complex.sqrt (f^[n] I)).im ^ 2 / (4 * ‖Complex.sqrt (f^[n] I)‖ ^ 2) := by
        simpa only [f, iterate_add_sqrt_succ_I n] using (add_sqrt_im_sq_step hzn).2
      have hun_gt : ((n : ℝ) + 2) / 4 < (Complex.sqrt (f^[n] I)).re := by
        linarith [iterate_add_sqrt_re_lower n, hinv_gt_half]
      have hw_gt : (((n : ℝ) + 2) / 4) ^ 2 ≤ ‖Complex.sqrt (f^[n] I)‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (hun_gt.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) 2
      have h4_le : (Complex.sqrt (f^[n] I)).im ^ 2 / (4 * ‖Complex.sqrt (f^[n] I)‖ ^ 2) ≤
          (Complex.sqrt (f^[n] I)).im ^ 2 * (4 / ((n : ℝ) + 2) ^ 2) := by
        have hden : ((n : ℝ) + 2) ^ 2 / 4 ≤ 4 * ‖Complex.sqrt (f^[n] I)‖ ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hw_gt zero_le_four]
        have hpos_n2 : 0 < ((n : ℝ) + 2) ^ 2 := by positivity
        refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden).trans_eq ?_
        field_simp [hpos_n2.ne']
      have hv_next : (Complex.sqrt (f^[n + 1] I)).im ^ 2 ≤
          (Complex.sqrt (f^[n] I)).im ^ 2 * Real.exp (4 / ((n : ℝ) + 2) ^ 2) :=
        (by linarith : (Complex.sqrt (f^[n + 1] I)).im ^ 2 ≤
          (Complex.sqrt (f^[n] I)).im ^ 2 * (1 + 4 / ((n : ℝ) + 2) ^ 2)).trans
          (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (4 / ((n : ℝ) + 2) ^ 2)])
            (sq_nonneg _))
      exact (hv_next.trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)).trans_eq
        (by rw [Finset.sum_range_succ, Real.exp_add, mul_assoc])
  -- Step 2: bound `v_n ≤ V` uniformly and lower-bound the Pommerenke step quotient by `(2 * V)⁻¹`.
  have hv_le_V : ∀ n : ℕ, (Complex.sqrt (f^[n] I)).im ≤ V := fun n ↦ by
    have hzn := mapsTo_add_sqrt_uhp.iterate n hI
    have hsq : (Complex.sqrt (f^[n] I)).im ^ 2 ≤ Real.exp 4 / 2 := (hv_sq_prod n).trans
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sum_range_four_div_sq_le n))
        (by norm_num)).trans_eq (by ring))
    exact (Real.sqrt_sq (sqrt_im_pos_of_uhp hzn).le).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hquot_ge : ∀ n : ℕ,
      (2 * V)⁻¹ ≤ ((f^[n + 1] I).re - (f^[n] I).re) / (f^[n] I).im := fun n ↦ by
    have hzn := mapsTo_add_sqrt_uhp.iterate n hI
    have hu_pos : 0 < (Complex.sqrt (f^[n] I)).re := sqrt_re_pos_of_uhp hzn
    have hv_pos : 0 < (Complex.sqrt (f^[n] I)).im := sqrt_im_pos_of_uhp hzn
    have hdiff_re : (f^[n + 1] I).re - (f^[n] I).re = (Complex.sqrt (f^[n] I)).re := by
      rw [Function.iterate_succ_apply']; dsimp [f]; simp
    have hsimp : (Complex.sqrt (f^[n] I)).re /
        (2 * (Complex.sqrt (f^[n] I)).re * (Complex.sqrt (f^[n] I)).im) =
        (2 * (Complex.sqrt (f^[n] I)).im)⁻¹ := by
      field_simp [hu_pos.ne', hv_pos.ne']
    rw [hdiff_re, im_eq_two_mul_sqrt (f^[n] I), hsimp]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hv_le_V n) zero_le_two)
  exact (lt_of_lt_of_le (inv_pos.mpr (mul_pos zero_lt_two hV_pos))
    (ge_of_tendsto (hp.tendsto_step_quot_uhpPommerenkeStep hI) (Eventually.of_forall hquot_ge))).ne'

/-- There exists a parabolic self-map of `upperHalfPlaneSet` at `∞` having both infinite shift and
positive hyperbolic step. -/
theorem exists_isInfiniteShiftUHP_and_isPositiveHyperbolicStepUHP :
    ∃ f : ℂ → ℂ, IsInfiniteShiftUHP f ∧ IsPositiveHyperbolicStepUHP f :=
  ⟨fun z ↦ z + Complex.sqrt z, isInfiniteShiftUHP_add_sqrt, isPositiveHyperbolicStepUHP_add_sqrt⟩

end AddSqrtWitness

end Complex
