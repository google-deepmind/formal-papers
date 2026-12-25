/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.AmenableCrossedInjectivity
public import PaperLib.Analysis.OperatorAlgebraClassification.HaagerupReduction
public import PaperLib.Analysis.OperatorAlgebraClassification.SemifiniteAFD
public import PaperLib.Analysis.OperatorAlgebraClassification.TomitaModularTheory
public import PaperLib.Analysis.OperatorAlgebraClassification.WepSubspaceExtension

import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence

/-!
# Tomita–Haagerup Reduction Bridge for Injective von Neumann Algebras

This module connects `TomitaModularTheory` to `HaagerupReduction`, `AmenableCrossedInjectivity`,
and `SemifiniteAFD`: given a separable injective von Neumann algebra `N` on `K : Type` with a cyclic
separating unit vector `Ω`, the Haagerup crossed product `N_tilde` and each approximating
subalgebra `N_seq n` are injective, and each `N_seq n` is approximately finite-dimensional.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology
open Filter TopologicalSpace MeasureTheory TauCeti

namespace VonNeumannAlgebra

section TomitaHaagerupBridge

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma tomitaH_spectrum_bounds (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : M.IsCyclicVector Ω) (hΩ_sep : M.commutant.IsCyclicVector Ω)
    {z : ℂ} (hz : z ∈ spectrum ℂ (tomitaH M Ω hΩ_cyc hΩ_sep)) :
    z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 2 :=
  have hsa := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
  ⟨hsa.mem_spectrum_eq_re hz ▸ Complex.ofReal_im _,
    tomitaH_spectrum_subset M Ω hΩ_cyc hΩ_sep
      ((spectrum.algebraMap_mem_iff ℝ).mp (hsa.mem_spectrum_eq_re hz ▸ hz))⟩

private lemma tomitaH_ae_open (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : M.IsCyclicVector Ω) (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    let _ : IsStarNormal (tomitaH M Ω hΩ_cyc hΩ_sep) :=
      (tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep).isStarNormal
    ∀ᶠ z in (tomitaH M Ω hΩ_cyc hΩ_sep).spectralPVM.ae, 0 < z.val.re ∧ z.val.re < 2 := by
  classical
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  have _ : IsStarNormal H := (tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep).isStarNormal
  have hre_m : Measurable (fun z : spectrum ℂ H ↦ z.val.re) :=
    Complex.continuous_re.measurable.comp continuous_subtypeVal.measurable
  let Z0 : Set (spectrum ℂ H) := {z | z.val.re = 0}
  let Z2 : Set (spectrum ℂ H) := {z | z.val.re = 2}
  have hZ0_m : MeasurableSet Z0 := measurableSet_eq_fun hre_m measurable_const
  have hZ2_m : MeasurableSet Z2 := measurableSet_eq_fun hre_m measurable_const
  have hZ0_zero : H.spectralPVM.proj Z0 hZ0_m = 0 := by
    have hmul : H * H.spectralPVM.proj Z0 hZ0_m = 0 := by
      rw [show H * H.spectralPVM.proj Z0 hZ0_m =
            H.borelCalculus (H.spectrumId * BoundedBorelFunction.indicator Z0 hZ0_m 1) by
          rw [map_mul H.borelCalculus, H.borelCalculus_spectrumId, H.borelCalculus_indicator],
        ← map_zero H.borelCalculus]
      congr 1; ext z; by_cases hz : z ∈ Z0
      · have hz0 : z.val = 0 :=
          Complex.ext hz (tomitaH_spectrum_bounds M Ω hΩ_cyc hΩ_sep z.property).1
        simp [hz, hz0]
      · simp [hz]
    ext1 u
    refine tomitaH_injective M Ω hΩ_cyc hΩ_sep ?_
    change H (H.spectralPVM.proj Z0 hZ0_m u) = H (0 : K)
    rw [map_zero]
    exact congr($hmul u)
  have hZ2_zero : H.spectralPVM.proj Z2 hZ2_m = 0 := by
    have hmul : ((2 : ℝ) • (1 : K →L[ℂ] K) - H) * H.spectralPVM.proj Z2 hZ2_m = 0 := by
      rw [show (2 : ℝ) • (1 : K →L[ℂ] K) - H =
            H.borelCalculus ((2 : ℂ) • 1 - H.spectrumId) by
            rw [map_sub H.borelCalculus, map_smul H.borelCalculus, map_one H.borelCalculus,
              H.borelCalculus_spectrumId]; rfl,
          ← H.borelCalculus_indicator hZ2_m, ← map_mul H.borelCalculus,
          ← map_zero H.borelCalculus]
      congr 1; ext z; by_cases hz : z ∈ Z2
      · have hz2 : z.val = 2 :=
          Complex.ext hz (tomitaH_spectrum_bounds M Ω hΩ_cyc hΩ_sep z.property).1
        simp [hz, hz2]
      · simp [hz]
    ext1 u
    refine two_sub_tomitaH_injective M Ω hΩ_cyc hΩ_sep ?_
    change ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (H.spectralPVM.proj Z2 hZ2_m u) =
      ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (0 : K)
    rw [map_zero]
    exact congr($hmul u)
  filter_upwards [(H.spectralPVM.proj_eq_zero_iff_compl_mem_ae Z0 hZ0_m).mp hZ0_zero,
    (H.spectralPVM.proj_eq_zero_iff_compl_mem_ae Z2 hZ2_m).mp hZ2_zero] with z h0 h2
  have ⟨_, hge0, hle2⟩ := tomitaH_spectrum_bounds M Ω hΩ_cyc hΩ_sep z.property
  exact ⟨lt_of_le_of_ne hge0 (Ne.symm h0), lt_of_le_of_ne hle2 h2⟩

private lemma cfc_real_eq_borelCalculus {T : K →L[ℂ] K} (hT : IsSelfAdjoint T)
    (g : ℝ → ℝ) (hg : Continuous g) :
    let _ : IsStarNormal T := hT.isStarNormal
    cfc g T = T.borelCalculus (BoundedBorelFunction.ofContinuousMap
      ⟨fun z : spectrum ℂ T ↦ (g z.val.re : ℂ), by fun_prop⟩) := by
  have _ : IsStarNormal T := hT.isStarNormal
  rw [cfc_real_eq_complex g hT,
    ← T.borelCalculus_ofContinuousMap_domRestrict (fun z : ℂ ↦ (g z.re : ℂ)) (by fun_prop)]
  rfl

lemma tomitaDeltaPow_comm_H (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : M.IsCyclicVector Ω) (hΩ_sep : M.commutant.IsCyclicVector Ω) (t : ℝ) :
    tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t * tomitaH M Ω hΩ_cyc hΩ_sep =
      tomitaH M Ω hΩ_cyc hΩ_sep * tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  have _ : IsStarNormal H := (tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep).isStarNormal
  exact (H.commute_borelCalculus (tomitaDeltaPowSym M Ω hΩ_cyc hΩ_sep t)).symm.eq

private lemma clampedModLog_cont {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Continuous (clampedModLog ε) := by
  have hc : Continuous (fun s : ℝ ↦ max ε (min (2 - ε) s)) := by fun_prop
  refine Real.continuousOn_log.comp_continuous ((continuous_const.sub hc).div hc fun s ↦
    (lt_of_lt_of_le hε0 (le_max_left _ _)).ne') fun s ↦ ?_
  have hlo : 0 < max ε (min (2 - ε) s) := lt_of_lt_of_le hε0 (le_max_left _ _)
  have hhi : max ε (min (2 - ε) s) ≤ 2 - ε := max_le (by linarith) (min_le_left _ _)
  exact (div_pos (by linarith) hlo).ne'

private lemma clampedModLog_two_sub {ε : ℝ} (hε1 : ε < 1) (s : ℝ) :
    clampedModLog ε (2 - s) = -clampedModLog ε s := by
  change Real.log ((2 - max ε (min (2 - ε) (2 - s))) / max ε (min (2 - ε) (2 - s))) =
    -Real.log ((2 - max ε (min (2 - ε) s)) / max ε (min (2 - ε) s))
  let c : ℝ := max ε (min (2 - ε) s)
  have h2c : max ε (min (2 - ε) (2 - s)) = 2 - c := by
    dsimp only [c]
    rcases le_total s ε with hs1 | hs1
    · rw [min_eq_right (by linarith : s ≤ 2 - ε), max_eq_left hs1,
        min_eq_left (by linarith : 2 - ε ≤ 2 - s), max_eq_right (by linarith : ε ≤ 2 - ε)]
    · rcases le_total s (2 - ε) with hs2 | hs2
      · rw [min_eq_right hs2, max_eq_right hs1,
          min_eq_right (by linarith : 2 - s ≤ 2 - ε), max_eq_right (by linarith : ε ≤ 2 - s)]
      · rw [min_eq_left hs2, max_eq_right (by linarith : ε ≤ 2 - ε),
          min_eq_right (by linarith : 2 - s ≤ 2 - ε), max_eq_left (by linarith : 2 - s ≤ ε)]
        ring
  rw [h2c, sub_sub_cancel, ← Real.log_inv, inv_div]

lemma tomitaDeltaPow_mul_cfc_spec (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : M.IsCyclicVector Ω) (hΩ_sep : M.commutant.IsCyclicVector Ω)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (f : ℝ → ℝ) (hf : Continuous f)
    (hsupp : ∀ s : ℝ, f s ≠ 0 → ε ≤ s ∧ s ≤ 2 - ε) (t : ℝ) :
    tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t * cfc f (tomitaH M Ω hΩ_cyc hΩ_sep) =
      NormedSpace.exp ((Complex.I * (t : ℂ)) •
        cfc (clampedModLog ε) (tomitaH M Ω hΩ_cyc hΩ_sep)) *
        cfc f (tomitaH M Ω hΩ_cyc hΩ_sep) := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  have hH_sa : IsSelfAdjoint H := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
  have _ : IsStarNormal H := hH_sa.isStarNormal
  have hcl_cont : Continuous (clampedModLog ε) := clampedModLog_cont hε0 hε1
  let fC : C(spectrum ℂ H, ℂ) := ⟨fun z ↦ (f z.val.re : ℂ), by fun_prop⟩
  let gC : C(spectrum ℂ H, ℂ) := ⟨fun z ↦ (clampedModLog ε z.val.re : ℂ), by fun_prop⟩
  have hf_eq : cfc f H = H.borelCalculus (BoundedBorelFunction.ofContinuousMap fC) :=
    cfc_real_eq_borelCalculus hH_sa f hf
  have hg_eq :
      cfc (clampedModLog ε) H = cfcHom (R := ℂ) hH_sa.isStarNormal gC := by
    rw [cfc_real_eq_borelCalculus hH_sa _ hcl_cont, H.borelCalculus_ofContinuousMap]
  have hexp_eq :
      NormedSpace.exp ((Complex.I * (t : ℂ)) • cfc (clampedModLog ε) H) =
      H.borelCalculus (BoundedBorelFunction.ofContinuousMap
        (NormedSpace.exp ((Complex.I * (t : ℂ)) • gC))) := by
    rw [hg_eq, ← map_smul (cfcHom (R := ℂ) hH_sa.isStarNormal),
      ← NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (cfcHom (R := ℂ) hH_sa.isStarNormal)
        (cfcHom_continuous (R := ℂ) hH_sa.isStarNormal) ((Complex.I * (t : ℂ)) • gC)
        ((NormedSpace.expSeries_radius_eq_top ℂ C(spectrum ℂ H, ℂ)).symm ▸ edist_lt_top _ _),
      H.borelCalculus_ofContinuousMap]
  rw [hf_eq, hexp_eq]
  change H.borelCalculus (tomitaDeltaPowSym M Ω hΩ_cyc hΩ_sep t) *
      H.borelCalculus (BoundedBorelFunction.ofContinuousMap fC) =
    H.borelCalculus (BoundedBorelFunction.ofContinuousMap
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • gC))) *
      H.borelCalculus (BoundedBorelFunction.ofContinuousMap fC)
  rw [← map_mul H.borelCalculus, ← map_mul H.borelCalculus]
  congr 1; ext z
  have hsym_z : tomitaDeltaPowSym M Ω hΩ_cyc hΩ_sep t z =
      Complex.exp (↑(t * Real.log ((2 - z.val.re) / z.val.re)) * Complex.I) :=
    BoundedBorelFunction.ofFunction_apply _ _ _ z
  simp only [mul_apply, BoundedBorelFunction.ofContinuousMap_apply, hsym_z, fC,
    ContinuousMap.coe_mk]
  by_cases hfz : f z.val.re = 0
  · simp [hfz]
  · have ⟨hlo, hhi⟩ := hsupp z.val.re hfz
    have hclamp : max ε (min (2 - ε) z.val.re) = z.val.re := by
      rw [min_eq_right hhi, max_eq_right hlo]
    have heval_cont : Continuous (fun h : C(spectrum ℂ H, ℂ) ↦ h z) :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun f₁ f₂ ↦ by
        simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm (f₁ - f₂) z).continuous
    have heval : (NormedSpace.exp ((Complex.I * (t : ℂ)) • gC)) z =
        Complex.exp ((Complex.I * (t : ℂ)) * gC z) := by
      have hmap := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ)
        (ContinuousMap.evalAlgHom ℂ ℂ z) heval_cont
        ((Complex.I * (t : ℂ)) • gC)
        ((NormedSpace.expSeries_radius_eq_top ℂ C(spectrum ℂ H, ℂ)).symm ▸ edist_lt_top _ _)
      simpa [Complex.exp_eq_exp_ℂ] using hmap
    rw [heval]
    congr 1
    have hg_z : gC z = (Real.log ((2 - max ε (min (2 - ε) z.val.re)) /
        max ε (min (2 - ε) z.val.re)) : ℂ) := rfl
    rw [hg_z, hclamp]
    congr 1
    push_cast; ring

lemma tomitaJ_tomitaDeltaPow (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : M.IsCyclicVector Ω) (hΩ_sep : M.commutant.IsCyclicVector Ω)
    (t : ℝ) (ξ : K) :
    tomitaJ M Ω hΩ_cyc hΩ_sep (tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t ξ) =
      tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t (tomitaJ M Ω hΩ_cyc hΩ_sep ξ) := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  let J := tomitaJ M Ω hΩ_cyc hΩ_sep
  let Δ := tomitaDeltaPow M Ω hΩ_cyc hΩ_sep
  have hH_sa : IsSelfAdjoint H := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
  have _ : IsStarNormal H := hH_sa.isStarNormal
  let ε : ℕ → ℝ := fun n ↦ (2 * (n + 2 : ℝ))⁻¹
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε_lt (n : ℕ) : ε n < 1 := by dsimp only [ε]; rw [inv_lt_one_iff₀]; right; linarith
  let bump : ℕ → ℝ → ℝ := fun n s ↦ max 0 (min 1 ((min s (2 - s) - ε n) / ε n))
  have hbump_cont (n : ℕ) : Continuous (bump n) := by dsimp only [bump]; fun_prop
  have hbump_symm (n : ℕ) (s : ℝ) : bump n (2 - s) = bump n s := by
    dsimp only [bump]; rw [sub_sub_cancel, min_comm (2 - s) s]
  have hbump_bounds (n : ℕ) (s : ℝ) : 0 ≤ bump n s ∧ bump n s ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hbump_supp (n : ℕ) (s : ℝ) (hs : bump n s ≠ 0) : ε n ≤ s ∧ s ≤ 2 - ε n := by
    have hpos : 0 < bump n s := lt_of_le_of_ne (hbump_bounds n s).1 (Ne.symm hs)
    have hpos1 : 0 < (min s (2 - s) - ε n) / ε n := by
      by_contra hle
      push Not at hle
      have h0 : bump n s = 0 := by
        dsimp only [bump]; rw [max_eq_left ((min_le_right _ _).trans hle)]
      linarith
    have hmin_gt : ε n < min s (2 - s) := by
      have hdiv := (div_pos_iff_of_pos_right (hε_pos n)).mp hpos1
      linarith
    exact ⟨(lt_min_iff.mp hmin_gt).1.le, by linarith [(lt_min_iff.mp hmin_gt).2]⟩
  have hconj_bump (n : ℕ) :
      tomitaConjByJ M Ω hΩ_cyc hΩ_sep (cfc (bump n) H) = cfc (bump n) H := by
    ext1 v
    rw [tomitaConjByJ_apply,
      tomitaJ_cfc_H M Ω hΩ_cyc hΩ_sep (bump n) (hbump_cont n).continuousOn,
      tomitaJ_involutive, two_sub_tomitaH_eq_cfc M Ω hΩ_cyc hΩ_sep,
      ← cfc_comp (g := bump n) (f := fun s : ℝ ↦ 2 - s) H]
    exact congrArg (fun T : K →L[ℂ] K ↦ T v) (cfc_congr fun s _ ↦ hbump_symm n s)
  have hconj_log (n : ℕ) :
      tomitaConjByJ M Ω hΩ_cyc hΩ_sep (cfc (clampedModLog (ε n)) H) =
        -cfc (clampedModLog (ε n)) H := by
    have hcl := clampedModLog_cont (hε_pos n) (hε_lt n)
    ext1 v
    rw [tomitaConjByJ_apply, tomitaJ_cfc_H M Ω hΩ_cyc hΩ_sep _ hcl.continuousOn,
      tomitaJ_involutive, two_sub_tomitaH_eq_cfc M Ω hΩ_cyc hΩ_sep,
      ← cfc_comp (g := clampedModLog (ε n)) (f := fun s : ℝ ↦ 2 - s) H,
      ← cfc_neg (clampedModLog (ε n)) H]
    exact congrArg (fun T : K →L[ℂ] K ↦ T v)
      (cfc_congr fun s _ ↦ clampedModLog_two_sub (hε_lt n) s)
  have hJ_n (n : ℕ) : J ((Δ t * cfc (bump n) H) ξ) = (Δ t * cfc (bump n) H) (J ξ) := by
    have hconj_eq :
        tomitaConjByJ M Ω hΩ_cyc hΩ_sep (Δ t * cfc (bump n) H) = Δ t * cfc (bump n) H := by
      rw [tomitaDeltaPow_mul_cfc_spec M Ω hΩ_cyc hΩ_sep (ε n) (hε_pos n) (hε_lt n)
        (bump n) (hbump_cont n) (hbump_supp n) t, map_mul, hconj_bump n]
      congr 1
      have harg : tomitaConjByJ M Ω hΩ_cyc hΩ_sep
          ((Complex.I * (t : ℂ)) • cfc (clampedModLog (ε n)) H) =
          (Complex.I * (t : ℂ)) • cfc (clampedModLog (ε n)) H := by
        rw [tomitaConjByJ_smul_complex, hconj_log n, star_mul, RCLike.star_def,
          Complex.conj_ofReal, Complex.conj_I, smul_neg, ← neg_smul]
        congr 1; ring
      have hmap := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ)
        (tomitaConjByJ M Ω hΩ_cyc hΩ_sep) (tomitaConjByJ_continuous M Ω hΩ_cyc hΩ_sep)
        ((Complex.I * (t : ℂ)) • cfc (clampedModLog (ε n)) H)
        ((NormedSpace.expSeries_radius_eq_top ℝ (K →L[ℂ] K)).symm ▸ edist_lt_top _ _)
      rw [harg] at hmap
      exact hmap
    have h1 := congrArg (fun T : K →L[ℂ] K ↦ T (J ξ)) hconj_eq
    simpa only [tomitaConjByJ_apply, J, tomitaJ_involutive] using h1
  have hbump_tendsto (v : K) : Tendsto (fun n : ℕ ↦ cfc (bump n) H v) atTop (𝓝 v) := by
    let F : ℕ → BoundedBorelFunction (spectrum ℂ H) := fun n ↦
      BoundedBorelFunction.ofContinuousMap ⟨fun z ↦ (bump n z.val.re : ℂ), by fun_prop⟩
    have hlim := H.spectralPVM.tendsto_integral_apply_filter_of_dominated_convergence (M := 1)
      (l := atTop) (F := F) (f := (1 : BoundedBorelFunction (spectrum ℂ H))) v
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ by
        simp only [F, BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.coe_mk,
          Complex.norm_real, Real.norm_of_nonneg (hbump_bounds n z.val.re).1]
        exact (hbump_bounds n z.val.re).2)
      (by
        filter_upwards [H.spectralPVM.ae_diag_of_ae v (tomitaH_ae_open M Ω hΩ_cyc hΩ_sep)] with
          z ⟨h0, h2⟩
        have hm_pos : 0 < min z.val.re (2 - z.val.re) := lt_min h0 (by linarith)
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hm_pos
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        simp only [F, BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.coe_mk, one_apply]
        have h2ε : 2 * ε n ≤ min z.val.re (2 - z.val.re) := by
          dsimp only [ε]
          have h1 : 2 * (2 * ((n : ℝ) + 2))⁻¹ = 1 / ((n : ℝ) + 2) := by field_simp
          rw [h1]
          have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            have hcast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          exact hle.trans hN.le
        have hge1 : 1 ≤ (min z.val.re (2 - z.val.re) - ε n) / ε n := by
          rw [one_le_div (hε_pos n)]; linarith
        have hval : bump n z.val.re = 1 := by
          dsimp only [bump]; rw [min_eq_left hge1, max_eq_right zero_le_one]
        rw [hval, Complex.ofReal_one])
    have hF_eq (n : ℕ) : H.spectralPVM.integral (F n) v = cfc (bump n) H v := by
      rw [H.integral_spectralPVM, cfc_real_eq_borelCalculus hH_sa (bump n) (hbump_cont n)]
    have h1_eq : H.spectralPVM.integral (1 : BoundedBorelFunction (spectrum ℂ H)) v = v := by
      rw [H.integral_spectralPVM, map_one H.borelCalculus]; rfl
    simpa only [hF_eq, h1_eq] using hlim
  have hLHS : Tendsto (fun n : ℕ ↦ J ((Δ t * cfc (bump n) H) ξ)) atTop (𝓝 (J (Δ t ξ))) :=
    (J.continuous.comp (Δ t).continuous).continuousAt.tendsto.comp (hbump_tendsto ξ)
  have hRHS : Tendsto (fun n : ℕ ↦ (Δ t * cfc (bump n) H) (J ξ)) atTop (𝓝 (Δ t (J ξ))) :=
    (Δ t).continuous.continuousAt.tendsto.comp (hbump_tendsto (J ξ))
  exact tendsto_nhds_unique (hLHS.congr hJ_n) hRHS

end TomitaHaagerupBridge

section HaagerupInjectiveAFD

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma isUltraweakNormLimit_vectorFunctional (M : VonNeumannAlgebra K) (ζ : K) :
    IsUltraweakNormLimit (vectorFunctional M ζ) := fun _ _ ↦
  ⟨1, fun _ ↦ ζ, fun _ ↦ ζ, fun x ↦ by
    simp only [vectorFunctional_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, sub_self, norm_zero]
    positivity⟩

/-- Specialization of `haagerup_reduction_of_tomita_data` to any separable injective von Neumann
algebra with a cyclic separating unit vector: the crossed product `crossedVNA` and every
Haagerup subalgebra `haagerupSubalg` are injective, and every `haagerupSubalg` is AFD. -/
theorem haagerup_subalg_injective_and_isAFD [SeparableSpace K]
    (N : VonNeumannAlgebra K) (hN : N.IsInjective) (Ω : K)
    (hΩ_norm : ‖Ω‖ = 1) (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep : N.IsSeparatingVector Ω) :
    let hΩ_sep_comm : N.commutant.IsCyclicVector Ω :=
      N.isSeparatingVector_iff_isCyclicVector_commutant.mp hΩ_sep
    let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm
    have hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1 :=
      fun t ↦
        ⟨by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_mul_neg ..,
         by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_neg_mul ..⟩
    have hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t) :=
      tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep_comm
    let N_tilde := crossedVNA N U_mod hU_unitary hU_star
    let N_seq := haagerupSubalg N U_mod hU_unitary hU_star
    N_tilde.IsInjective ∧
      (∀ n : ℕ, (N_seq n).IsInjective ∧ (N_seq n).IsAFD) := by
  intro hΩ_sep_comm U_mod hU_unitary hU_star N_tilde N_seq
  have hU_zero : U_mod 0 = 1 := tomitaDeltaPow_zero N Ω hΩ_cyc hΩ_sep_comm
  have hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t :=
    tomitaDeltaPow_add N Ω hΩ_cyc hΩ_sep_comm
  have hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v) :=
    tomitaDeltaPow_continuous_apply N Ω hΩ_cyc hΩ_sep_comm
  have hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N :=
    fun t _ hx ↦ tomita_modular_group_mem N Ω hΩ_cyc hΩ_sep_comm t hx
  let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep_comm
  let J_mod := tomitaJ N Ω hΩ_cyc hΩ_sep_comm
  obtain ⟨hHaag_sep, -, -, -, -, -, -, hNseq_le, -, hΩseq_norm, hΩseq_sep,
    hΩseq_tr, hEseq1, -, hEseq_id, -, -⟩ :=
    haagerup_reduction_of_tomita_data N Ω hΩ_norm hΩ_cyc H_mod (fun v ↦ J_mod v) U_mod
      (tomitaH_isSelfAdjoint N Ω hΩ_cyc hΩ_sep_comm)
      (tomitaH_nonneg N Ω hΩ_cyc hΩ_sep_comm)
      (tomitaH_le_two N Ω hΩ_cyc hΩ_sep_comm)
      (fun v hv ↦ tomitaH_injective N Ω hΩ_cyc hΩ_sep_comm (by simpa [map_zero] using hv))
      (fun v hv ↦ two_sub_tomitaH_injective N Ω hΩ_cyc hΩ_sep_comm (by simpa [map_zero] using hv))
      (fun x y ↦ map_add J_mod x y)
      (fun c x ↦ tomitaJ_smul N Ω hΩ_cyc hΩ_sep_comm c x)
      (tomitaJ_inner N Ω hΩ_cyc hΩ_sep_comm)
      (tomitaJ_involutive N Ω hΩ_cyc hΩ_sep_comm)
      (tomitaJ_omega N Ω hΩ_cyc hΩ_sep_comm)
      hU_unitary hU_star hU_zero hU_add hU_cont
      (tomitaDeltaPow_omega N Ω hΩ_cyc hΩ_sep_comm)
      (tomitaJ_tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm)
      (tomitaDeltaPow_comm_H N Ω hΩ_cyc hΩ_sep_comm)
      (fun x hx ↦ tomita_sqrt_mem N Ω hΩ_cyc hΩ_sep_comm hx)
      (fun x hx ↦ ⟨tomitaConjByJ N Ω hΩ_cyc hΩ_sep_comm x,
        tomita_conjugation_mem_commutant N Ω hΩ_cyc hΩ_sep_comm hx, fun _ ↦ rfl⟩)
      hU_N (tomitaDeltaPow_mul_cfc_spec N Ω hΩ_cyc hΩ_sep_comm)
  have _ : SeparableSpace (HaagerupSpace K) := hHaag_sep
  have hN_tilde_inj : N_tilde.IsInjective :=
    hN.crossedVNA U_mod hU_unitary hU_star hU_zero hU_add hU_N
  refine ⟨hN_tilde_inj, fun n ↦ ?_⟩
  obtain ⟨E_tilde⟩ := hN_tilde_inj
  let E_seq := haagerupExpCP N U_mod hU_unitary hU_star hU_zero hU_add hU_cont hU_N n
  let toTopHom : (HaagerupSpace K →L[ℂ] HaagerupSpace K) →⋆ₙₐ[ℂ]
      (⊤ : VonNeumannAlgebra (HaagerupSpace K)) :=
    { toFun := fun T ↦ ⟨T, mem_top⟩
      map_smul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  let toTopCP : (HaagerupSpace K →L[ℂ] HaagerupSpace K) →CP
      (⊤ : VonNeumannAlgebra (HaagerupSpace K)) :=
    CompletelyPositiveMap.ofNonUnitalStarAlgHom toTopHom
  let incl_n : N_seq n →CP (HaagerupSpace K →L[ℂ] HaagerupSpace K) :=
    CompletelyPositiveMap.ofNonUnitalStarAlgHom
      (N_seq n).subtype.toNonUnitalStarAlgHom
  let Φ : (HaagerupSpace K →L[ℂ] HaagerupSpace K) →CP
      (HaagerupSpace K →L[ℂ] HaagerupSpace K) :=
    PaperLib.Analysis.OperatorAlgebraClassification.comp incl_n
      (PaperLib.Analysis.OperatorAlgebraClassification.comp E_seq
        (PaperLib.Analysis.OperatorAlgebraClassification.comp E_tilde.toCompletelyPositiveMap
          toTopCP))
  have hNseq_inj : (N_seq n).IsInjective := by
    refine PaperLib.VonNeumannAlgebra.isInjective_of_ucp_projection Φ
      (fun T ↦ (E_seq (E_tilde (toTopHom T))).property)
      fun b hb ↦ ?_
    change ((E_seq (E_tilde (inclusion (le_top : N_tilde ≤ ⊤) ⟨b, hNseq_le n hb⟩)) : N_seq n) :
      HaagerupSpace K →L[ℂ] HaagerupSpace K) = b
    rw [E_tilde.map_inclusion ⟨b, hNseq_le n hb⟩]
    exact congrArg Subtype.val (hEseq_id n ⟨b, hb⟩)
  let τ : N_seq n →ₚ[ℂ] ℂ := vectorFunctional (N_seq n) (haagerupTraceVec Ω n)
  have hτ_tr : τ.IsTracialState := by
    refine ⟨?_, fun a b ↦ hΩseq_tr n a b⟩
    change ⟪haagerupTraceVec Ω n, (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K)
      (haagerupTraceVec Ω n)⟫_ℂ = 1
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩseq_norm n]
    norm_num
  have hτ_fa : τ.IsFaithful := fun x hx ↦ by
    change ⟪haagerupTraceVec Ω n, (star x.val * x.val) (haagerupTraceVec Ω n)⟫_ℂ = 0 at hx
    have hnorm0 : x.val (haagerupTraceVec Ω n) = 0 := by
      have hadj : ⟪x.val (haagerupTraceVec Ω n), x.val (haagerupTraceVec Ω n)⟫_ℂ = 0 := by
        calc ⟪x.val (haagerupTraceVec Ω n), x.val (haagerupTraceVec Ω n)⟫_ℂ
            = ⟪haagerupTraceVec Ω n, (ContinuousLinearMap.adjoint x.val)
                (x.val (haagerupTraceVec Ω n))⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
          _ = ⟪haagerupTraceVec Ω n, (star x.val * x.val) (haagerupTraceVec Ω n)⟫_ℂ := rfl
          _ = 0 := hx
      exact inner_self_eq_zero.mp hadj
    exact Subtype.ext (isSeparatingVector_iff.mp (hΩseq_sep n) x.property hnorm0)
  exact ⟨hNseq_inj, IsAFD.of_finite_tracial hNseq_inj hτ_tr hτ_fa
    (isUltraweakNormLimit_vectorFunctional (N_seq n) (haagerupTraceVec Ω n))⟩

end HaagerupInjectiveAFD

end VonNeumannAlgebra
