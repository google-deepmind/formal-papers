/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SturmLiouville.Perturbation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Concrete Spectral Witnesses on `(0, π)`

Exact eigenvalues and eigenvalue Fréchet derivatives for the zero-potential Sturm–Liouville
operator `L[0] u = -u''` on `(0, π)` under Dirichlet (`α = β = 0`) and Neumann
(`α = β = π / 2`) boundary conditions, proved via `TauCeti.Wkp` smooth lifting, integration by
parts, `eigenBasis` completeness, and `sturm_oscillation`.

## Main declarations

* `SturmLiouville.dirichlet_eigval_Ioo_pi`: `eigval Real.pi_pos 0 0 0 n = (n + 1) ^ 2`.
* `SturmLiouville.dirichlet_eigvalDeriv_Ioo_pi`: explicit `L²(0, π)` Fréchet derivative of the
  `n`-th Dirichlet eigenvalue at `q = 0`.
* `SturmLiouville.neumann_eigval_Ioo_pi`:
  `eigval Real.pi_pos (Real.pi / 2) (Real.pi / 2) 0 n = n ^ 2`.

## References

* Y. Sh. Ilyasov, N. F. Valeev, *On an inverse spectral problem and a generalized Sturm's nodal
  theorem for nonlinear boundary value problems*, arXiv:1809.00229 (2018) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace

namespace SturmLiouville

private lemma memLp_two_Ioo_pi_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 Real.pi
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable M
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ hM x (Ioo_subset_Icc_self hx))

private lemma exists_smooth_eigenpair_Ioo_pi (α β lam : ℝ) {f f' : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hf' : ContDiff ℝ 1 f')
    (h1 : ∀ x, deriv f x = f' x) (h2 : ∀ x, deriv f' x = -lam * f x)
    (hbc0 : f 0 * Real.cos α + f' 0 * Real.sin α = 0)
    (hbcpi : f Real.pi * Real.cos β + f' Real.pi * Real.sin β = 0)
    (hne : ∃ x ∈ Set.Ioo (0 : ℝ) Real.pi, f x ≠ 0) :
    ∃ U : EnergySpace Real.pi_pos α β,
      energyValL Real.pi_pos α β U ≠ 0 ∧
      (∀ t : Set.Icc (0 : ℝ) Real.pi, energyRepL Real.pi_pos α β U t = f t.val) ∧
      (∀ v : EnergySpace Real.pi_pos α β,
        slBilinForm Real.pi_pos α β 0 U v =
          lam * ⟪energyValL Real.pi_pos α β U, energyValL Real.pi_pos α β v⟫_ℝ) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 Real.pi
  have h0_mem : MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
    memLp_two_Ioo_pi_of_continuous hf.continuous
  have h1_mem : MemLp (deriv f) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
    (memLp_two_Ioo_pi_of_continuous hf'.continuous).ae_eq (Eventually.of_forall fun x ↦ (h1 x).symm)
  have hiter2 : ∀ x, iteratedDeriv 2 f x = -lam * f x := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv f = f' from funext h1, h2 x]
  have h2_mem : MemLp (iteratedDeriv 2 f) 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
    (memLp_two_Ioo_pi_of_continuous (continuous_const.mul hf.continuous)).ae_eq
      (Eventually.of_forall fun x ↦ (hiter2 x).symm)
  obtain ⟨w, hw0, hw1, hw2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn (a := 0) (b := Real.pi)
    (p := (2 : ℝ≥0∞)) hf.contDiffOn h0_mem h1_mem h2_mem
  let u₁ : IntervalH1 0 Real.pi := TauCeti.Wkp.lowerOrder 1 w
  let fC : C(Set.Icc (0 : ℝ) Real.pi, ℝ) :=
    ⟨fun t ↦ f t.val, hf.continuous.comp continuous_subtypeVal⟩
  have hrep_u₁ : TauCeti.W1p.intervalRepresentativeL Real.pi_pos u₁ = fC := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff Real.pi_pos u₁ fC).2
    rw [TauCeti.Wkp.value_lowerOrder_one]
    filter_upwards [hw0, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, ContinuousMap.coe_mk, projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self hxI)]
  have hrep_pt : ∀ t : Set.Icc (0 : ℝ) Real.pi,
      TauCeti.W1p.intervalRepresentativeL Real.pi_pos u₁ t = f t.val := fun t ↦
    congrArg (fun g : C(Set.Icc (0 : ℝ) Real.pi, ℝ) ↦ g t) hrep_u₁
  have hu_mem : u₁ ∈ energySubmodule Real.pi_pos α β := by
    rw [mem_energySubmodule_iff]
    refine ⟨fun hα ↦ ?_, fun hβ ↦ ?_⟩
    · rw [hrep_pt]
      have h0 := hbc0
      rw [hα, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right (by
        have h1sq := Real.sin_sq_add_cos_sq α
        rw [hα, zero_pow two_ne_zero, zero_add] at h1sq
        intro hc; rw [hc, zero_pow two_ne_zero] at h1sq; exact zero_ne_one h1sq)
    · rw [hrep_pt]
      have hpi := hbcpi
      rw [hβ, mul_zero, add_zero] at hpi
      exact (mul_eq_zero.mp hpi).resolve_right (by
        have h1sq := Real.sin_sq_add_cos_sq β
        rw [hβ, zero_pow two_ne_zero, zero_add] at h1sq
        intro hc; rw [hc, zero_pow two_ne_zero] at h1sq; exact zero_ne_one h1sq)
  let U : EnergySpace Real.pi_pos α β := ⟨u₁, hu_mem⟩
  have hU_rep : ∀ t : Set.Icc (0 : ℝ) Real.pi, energyRepL Real.pi_pos α β U t = f t.val :=
    fun t ↦ hrep_pt t
  let dw : IntervalH1 0 Real.pi := TauCeti.Wkp.derivW1pL 0 Real.pi 2 w
  let f'C : C(Set.Icc (0 : ℝ) Real.pi, ℝ) :=
    ⟨fun t ↦ f' t.val, hf'.continuous.comp continuous_subtypeVal⟩
  have hrep_dw : TauCeti.W1p.intervalRepresentativeL Real.pi_pos dw = f'C := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff Real.pi_pos dw f'C).2
    rw [TauCeti.Wkp.value_derivW1pL]
    filter_upwards [hw1, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, h1 x, ContinuousMap.coe_mk, projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self hxI)]
  have hdw_pt : ∀ t : Set.Icc (0 : ℝ) Real.pi,
      TauCeti.W1p.intervalRepresentativeL Real.pi_pos dw t = f' t.val := fun t ↦
    congrArg (fun g : C(Set.Icc (0 : ℝ) Real.pi, ℝ) ↦ g t) hrep_dw
  have hgrad_u₁ : (TauCeti.W1p.gradient u₁ : ℝ → ℝ) =ᵐ[
      MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)] f' :=
    hw1.mono fun x hx ↦ hx.trans (h1 x)
  have hval_u₁ : (TauCeti.W1p.value u₁ : ℝ → ℝ) =ᵐ[
      MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)] f :=
    TauCeti.Wkp.value_lowerOrder_one w ▸ hw0
  have hU_ne : energyValL Real.pi_pos α β U ≠ 0 := by
    obtain ⟨x₀, hx₀, hfx₀⟩ := hne
    intro h0
    rw [energyValL_apply] at h0
    have hval0 : TauCeti.W1p.value u₁ = 0 := h0
    have hae : (TauCeti.W1p.value u₁ : ℝ → ℝ) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)] 0 := by
      rw [hval0]
      exact MeasureTheory.Lp.coeFn_zero ℝ 2
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi))
    have hEq : Set.EqOn (fun t ↦ energyRepL Real.pi_pos α β U
        (projIcc 0 Real.pi Real.pi_pos.le t)) (fun _ ↦ (0 : ℝ)) (Set.Ioo (0 : ℝ) Real.pi) :=
      Measure.eqOn_open_of_ae_eq
        ((TauCeti.W1p.value_ae_eq_intervalRepresentativeL Real.pi_pos u₁).symm.trans hae)
        isOpen_Ioo ((energyRepL Real.pi_pos α β U).continuous.comp continuous_projIcc).continuousOn
        continuousOn_const
    have hzero := hEq hx₀
    dsimp only at hzero
    rw [projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self hx₀), hU_rep] at hzero
    exact hfx₀ hzero
  refine ⟨U, hU_ne, hU_rep, fun v ↦ ?_⟩
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
    Real.pi_pos dw (v : IntervalH1 0 Real.pi)
  have hL : ∫ t in (0 : ℝ)..Real.pi,
        TauCeti.W1p.intervalRepresentativeL Real.pi_pos dw (projIcc 0 Real.pi Real.pi_pos.le t) *
          TauCeti.W1p.gradient (v : IntervalH1 0 Real.pi) t =
      ∫ x in Set.Ioo (0 : ℝ) Real.pi,
        TauCeti.W1p.gradient u₁ x * TauCeti.W1p.gradient (v : IntervalH1 0 Real.pi) x := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hgrad_u₁, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self htI), hdw_pt, ht]
  have hR : ∫ t in (0 : ℝ)..Real.pi, TauCeti.W1p.gradient dw t *
        TauCeti.W1p.intervalRepresentativeL Real.pi_pos (v : IntervalH1 0 Real.pi)
          (projIcc 0 Real.pi Real.pi_pos.le t) =
      -lam * ⟪energyValL Real.pi_pos α β U, energyValL Real.pi_pos α β v⟫_ℝ := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.L2.inner_def, ← MeasureTheory.integral_const_mul,
      energyValL_apply, energyValL_apply]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae w, hw2, hval_u₁,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL Real.pi_pos
        (v : IntervalH1 0 Real.pi)] with t ht1 ht2 hvu hvv
    change TauCeti.W1p.gradient dw t *
        TauCeti.W1p.intervalRepresentativeL Real.pi_pos (v : IntervalH1 0 Real.pi)
          (projIcc 0 Real.pi Real.pi_pos.le t) =
      -lam * ⟪TauCeti.W1p.value u₁ t, TauCeti.W1p.value (v : IntervalH1 0 Real.pi) t⟫_ℝ
    rw [ht1, ht2, hiter2 t, ← hvv, hvu, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  have htr_dw : TauCeti.W1p.intervalTraceL Real.pi_pos dw = (f' 0, f' Real.pi) := by
    rw [TauCeti.W1p.intervalTraceL_apply, hdw_pt, hdw_pt]
  have htr_v : TauCeti.W1p.intervalTraceL Real.pi_pos (v : IntervalH1 0 Real.pi) =
      (energyRepL Real.pi_pos α β v ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩,
       energyRepL Real.pi_pos α β v ⟨Real.pi, right_mem_Icc.2 Real.pi_pos.le⟩) := by
    rw [TauCeti.W1p.intervalTraceL_apply, energyRepL_apply]
  have hpot : (∫ x in Set.Ioo (0 : ℝ) Real.pi, (0 : IntervalL2 0 Real.pi) x *
      TauCeti.W1p.value u₁ x * TauCeti.W1p.value (v : IntervalH1 0 Real.pi) x) = 0 :=
    MeasureTheory.integral_eq_zero_of_ae ((MeasureTheory.Lp.coeFn_zero ℝ 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi))).mono fun x hx ↦ by
        change (0 : IntervalL2 0 Real.pi) x * _ * _ = 0
        rw [hx, Pi.zero_apply, zero_mul, zero_mul])
  have hbp :
      f' Real.pi * energyRepL Real.pi_pos α β v ⟨Real.pi, right_mem_Icc.2 Real.pi_pos.le⟩ -
        f' 0 * energyRepL Real.pi_pos α β v ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ +
        boundaryPairing Real.pi_pos α β U v = 0 := by
    rw [boundaryPairing_apply, ← energyRepL_apply Real.pi_pos α β U,
      ← energyRepL_apply Real.pi_pos α β v, hU_rep, hU_rep]
    have hleft : -(if Real.sin α = 0 then 0 else Real.cos α / Real.sin α *
        f 0 * energyRepL Real.pi_pos α β v ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩) -
        f' 0 * energyRepL Real.pi_pos α β v ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ = 0 := by
      split_ifs with hα
      · have hv0 : energyRepL Real.pi_pos α β v ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ = 0 :=
          (mem_energySubmodule_iff Real.pi_pos α β v.val).mp v.property |>.1 hα
        rw [hv0, mul_zero, sub_zero, neg_zero]
      · have hquot : f' 0 = -(Real.cos α / Real.sin α * f 0) := by
          field_simp [hα]; linarith
        rw [hquot]; ring
    have hright : (if Real.sin β = 0 then 0 else Real.cos β / Real.sin β *
        f Real.pi * energyRepL Real.pi_pos α β v ⟨Real.pi, right_mem_Icc.2 Real.pi_pos.le⟩) +
        f' Real.pi * energyRepL Real.pi_pos α β v ⟨Real.pi, right_mem_Icc.2 Real.pi_pos.le⟩ =
        0 := by
      split_ifs with hβ
      · have hvpi : energyRepL Real.pi_pos α β v ⟨Real.pi, right_mem_Icc.2 Real.pi_pos.le⟩ = 0 :=
          (mem_energySubmodule_iff Real.pi_pos α β v.val).mp v.property |>.2 hβ
        rw [hvpi, mul_zero, add_zero]
      · have hquot : f' Real.pi = -(Real.cos β / Real.sin β * f Real.pi) := by
          field_simp [hβ]; linarith
        rw [hquot]; ring
    dsimp only
    linarith
  rw [slBilinForm_apply_eq_integral_value]
  change (∫ x in Set.Ioo (0 : ℝ) Real.pi,
      TauCeti.W1p.gradient u₁ x * TauCeti.W1p.gradient (v : IntervalH1 0 Real.pi) x) +
    boundaryPairing Real.pi_pos α β U v +
    (∫ x in Set.Ioo (0 : ℝ) Real.pi, (0 : IntervalL2 0 Real.pi) x *
      TauCeti.W1p.value u₁ x * TauCeti.W1p.value (v : IntervalH1 0 Real.pi) x) = _
  rw [hL, hR, htr_dw, htr_v] at hibp
  dsimp only at hibp
  linarith [hibp, hpot, hbp]

private lemma eigval_eq_of_smooth_roots {α β lam : ℝ} {f : ℝ → ℝ} {n : ℕ}
    (U : EnergySpace Real.pi_pos α β)
    (hU_ne : energyValL Real.pi_pos α β U ≠ 0)
    (hU_rep : ∀ t : Set.Icc (0 : ℝ) Real.pi, energyRepL Real.pi_pos α β U t = f t.val)
    (hU_eig : ∀ v : EnergySpace Real.pi_pos α β,
      slBilinForm Real.pi_pos α β 0 U v =
        lam * ⟪energyValL Real.pi_pos α β U, energyValL Real.pi_pos α β v⟫_ℝ)
    (hroots : HasExactRoots f 0 Real.pi n) :
    eigval Real.pi_pos α β 0 n = lam ∧ ∃ c : ℝ, c ≠ 0 ∧ U = c • eigvec Real.pi_pos α β 0 n := by
  have hex_m : ∃ m : ℕ, ⟪energyValL Real.pi_pos α β U, eigenBasis Real.pi_pos α β 0 m⟫_ℝ ≠ 0 := by
    by_contra! hall
    apply hU_ne
    apply (eigenBasis Real.pi_pos α β 0).repr.injective
    ext m
    rw [(eigenBasis Real.pi_pos α β 0).repr_apply_apply _ m, map_zero, real_inner_comm]
    exact hall m
  obtain ⟨m, hm_ne⟩ := hex_m
  have hlam_eq : eigval Real.pi_pos α β 0 m = lam := by
    have h1 := hU_eig (eigvec Real.pi_pos α β 0 m)
    rw [← eigenBasis_apply Real.pi_pos α β 0 m] at h1
    have h2 := slBilinForm_eigvec Real.pi_pos α β 0 m U
    rw [slBilinForm_symm Real.pi_pos α β 0 (eigvec Real.pi_pos α β 0 m) U,
      ← eigenBasis_apply Real.pi_pos α β 0 m] at h2
    have hcomm : ⟪eigenBasis Real.pi_pos α β 0 m, energyValL Real.pi_pos α β U⟫_ℝ =
        ⟪energyValL Real.pi_pos α β U, eigenBasis Real.pi_pos α β 0 m⟫_ℝ :=
      real_inner_comm _ _
    rw [hcomm] at h2
    have hmul : (lam - eigval Real.pi_pos α β 0 m) *
        ⟪energyValL Real.pi_pos α β U, eigenBasis Real.pi_pos α β 0 m⟫_ℝ = 0 := by
      linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hm_ne)).symm
  obtain ⟨c, hc⟩ := eigvec_eq_smul_of_slBilinForm_eq Real.pi_pos α β 0 m U
    (fun v ↦ by rw [hlam_eq]; exact hU_eig v)
  have hc_ne : c ≠ 0 := fun hc0 ↦ hU_ne (by rw [hc, hc0, zero_smul, map_zero])
  have hrep_m : HasExactRoots
      (fun x ↦ energyRepL Real.pi_pos α β (eigvec Real.pi_pos α β 0 m)
        (projIcc 0 Real.pi Real.pi_pos.le x)) 0 Real.pi m :=
    sturm_oscillation Real.pi_pos α β 0 m
  have hrep_f : HasExactRoots f 0 Real.pi m := by
    refine (hrep_m.const_mul hc_ne).congr_of_eqOn fun x hx ↦ ?_
    have hpt : (c • energyRepL Real.pi_pos α β (eigvec Real.pi_pos α β 0 m))
        (projIcc 0 Real.pi Real.pi_pos.le x) = f x := by
      rw [← map_smul, ← hc, projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self hx), hU_rep]
    simpa only [smul_apply, smul_eq_mul] using hpt
  have hmn : m = n := hasExactRoots_unique hrep_f hroots
  subst hmn
  exact ⟨hlam_eq, c, hc_ne, hc⟩

private lemma hasExactRoots_sin_nat_succ (n : ℕ) :
    HasExactRoots (fun x ↦ Real.sin (((n : ℝ) + 1) * x)) 0 Real.pi n := by
  let g : ℕ → ℝ := fun j ↦ (j : ℝ) * Real.pi / ((n : ℝ) + 1)
  have hg_inj : Function.Injective g := fun j₁ j₂ h ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : (j₁ : ℝ) * Real.pi = (j₂ : ℝ) * Real.pi := by
      calc (j₁ : ℝ) * Real.pi = g j₁ * ((n : ℝ) + 1) := by dsimp [g]; field_simp [hn_pos.ne']
        _ = g j₂ * ((n : ℝ) + 1) := by rw [h]
        _ = (j₂ : ℝ) * Real.pi := by dsimp [g]; field_simp [hn_pos.ne']
    exact Nat.cast_injective (mul_right_cancel₀ Real.pi_pos.ne' h1)
  refine ⟨(Finset.Ico 1 (n + 1)).image g, ?_, ?_⟩
  · ext x
    simp only [Finset.coe_image, Finset.coe_Ico, Set.mem_image, Set.mem_Ico,
      Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨j, ⟨hj1, hjn⟩, rfl⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hjn' : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp hjn
      refine ⟨⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_iff₀ hn_pos]
        nlinarith [Real.pi_pos]
      · have harg : ((n : ℝ) + 1) * g j = (j : ℝ) * Real.pi := by
          dsimp [g]; field_simp [hn_pos.ne']
        rw [harg]
        exact Real.sin_nat_mul_pi j
    · rintro ⟨⟨hx0, hxpi⟩, hsin⟩
      rw [Real.sin_eq_zero_iff] at hsin
      obtain ⟨k, hk⟩ := hsin
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hk_pos : (0 : ℝ) < k := by
        have h1 : 0 < (k : ℝ) * Real.pi := by linarith [mul_pos hn_pos hx0]
        exact pos_of_mul_pos_left h1 Real.pi_pos.le
      have hk_lt : (k : ℝ) < (n : ℝ) + 1 := by
        have h1 : (k : ℝ) * Real.pi < ((n : ℝ) + 1) * Real.pi := by
          linarith [mul_lt_mul_of_pos_left hxpi hn_pos]
        exact lt_of_mul_lt_mul_right h1 Real.pi_pos.le
      have hkZ_pos : (0 : ℤ) < k := Int.cast_pos.mp hk_pos
      have hkZ_lt : k < (n : ℤ) + 1 := by exact_mod_cast hk_lt
      refine ⟨k.natAbs, ⟨?_, ?_⟩, ?_⟩
      · omega
      · omega
      · have hk_eq : (k.natAbs : ℝ) = (k : ℝ) := by
          rw [← Int.cast_natCast k.natAbs, Int.natAbs_of_nonneg hkZ_pos.le]
        dsimp [g]
        rw [hk_eq, hk]
        field_simp [hn_pos.ne']
  · rw [Finset.card_image_of_injective _ hg_inj, Nat.card_Ico]
    omega

private lemma hasExactRoots_cos_nat (n : ℕ) :
    HasExactRoots (fun x ↦ Real.cos ((n : ℝ) * x)) 0 Real.pi n := by
  rcases n with _ | k
  · refine ⟨∅, ?_, rfl⟩
    ext x
    simp
  · let g : ℕ → ℝ := fun j ↦ (2 * (j : ℝ) + 1) * Real.pi / (2 * ((k : ℝ) + 1))
    have hg_inj : Function.Injective g := fun j₁ j₂ h ↦ by
      have hk_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
      have h1 : (2 * (j₁ : ℝ) + 1) * Real.pi = (2 * (j₂ : ℝ) + 1) * Real.pi := by
        calc (2 * (j₁ : ℝ) + 1) * Real.pi
            = g j₁ * (2 * ((k : ℝ) + 1)) := by dsimp [g]; field_simp [hk_pos.ne']
          _ = g j₂ * (2 * ((k : ℝ) + 1)) := by rw [h]
          _ = (2 * (j₂ : ℝ) + 1) * Real.pi := by dsimp [g]; field_simp [hk_pos.ne']
      have h2 : (2 * (j₁ : ℝ) + 1) = (2 * (j₂ : ℝ) + 1) :=
        mul_right_cancel₀ Real.pi_pos.ne' h1
      have h3 : (j₁ : ℝ) = (j₂ : ℝ) := by linarith
      exact Nat.cast_injective h3
    refine ⟨(Finset.range (k + 1)).image g, ?_, ?_⟩
    · ext x
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
        Set.mem_ofPred_eq, Set.mem_Ioo, Nat.cast_add, Nat.cast_one]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hk_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
        have hj' : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp hj
        refine ⟨⟨by positivity, ?_⟩, ?_⟩
        · rw [div_lt_iff₀ hk_pos]
          nlinarith [Real.pi_pos]
        · rw [← Real.sin_pi_div_two_sub, Real.sin_eq_zero_iff]
          refine ⟨-(j : ℤ), ?_⟩
          dsimp [g]
          push_cast
          field_simp [hk_pos.ne']
          ring
      · rintro ⟨⟨hx0, hxpi⟩, hcos⟩
        rw [← Real.sin_pi_div_two_sub, Real.sin_eq_zero_iff] at hcos
        obtain ⟨r, hr⟩ := hcos
        let m : ℤ := -r
        have hm : (2 * (m : ℝ) + 1) * Real.pi = 2 * (((k : ℝ) + 1) * x) := by
          have hr' : (r : ℝ) * Real.pi = Real.pi / 2 - ((k : ℝ) + 1) * x := hr
          dsimp [m]
          push_cast
          linarith
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hm_nn : (0 : ℤ) ≤ m := by
          by_contra! hm_neg
          have hm_le : m ≤ -1 := by omega
          have hm_real : (m : ℝ) ≤ -1 := by exact_mod_cast hm_le
          have hneg : (2 * (m : ℝ) + 1) * Real.pi < 0 := by nlinarith [Real.pi_pos]
          linarith [mul_pos hk_pos hx0]
        have hm_lt : m < (k : ℤ) + 1 := by
          by_contra! hm_ge
          have hm_real : (k : ℝ) + 1 ≤ m := by exact_mod_cast hm_ge
          have hge : 2 * (((k : ℝ) + 1) * Real.pi) < (2 * (m : ℝ) + 1) * Real.pi := by
            nlinarith [Real.pi_pos]
          linarith [mul_lt_mul_of_pos_left hxpi hk_pos]
        refine ⟨m.natAbs, ?_, ?_⟩
        · omega
        · have hm_eq : (m.natAbs : ℝ) = (m : ℝ) := by
            rw [← Int.cast_natCast m.natAbs, Int.natAbs_of_nonneg hm_nn]
          dsimp [g]
          rw [hm_eq, hm]
          field_simp [hk_pos.ne']
    · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_range]

private lemma dirichlet_smooth_witness (n : ℕ) :
    ∃ U : EnergySpace Real.pi_pos 0 0,
      energyValL Real.pi_pos 0 0 U ≠ 0 ∧
      (∀ t : Set.Icc (0 : ℝ) Real.pi,
        energyRepL Real.pi_pos 0 0 U t = Real.sin (((n : ℝ) + 1) * t.val)) ∧
      (∀ v : EnergySpace Real.pi_pos 0 0,
        slBilinForm Real.pi_pos 0 0 0 U v =
          ((n : ℝ) + 1) ^ 2 * ⟪energyValL Real.pi_pos 0 0 U, energyValL Real.pi_pos 0 0 v⟫_ℝ) := by
  let a : ℝ := (n : ℝ) + 1
  let f : ℝ → ℝ := fun x ↦ Real.sin (a * x)
  let f' : ℝ → ℝ := fun x ↦ a * Real.cos (a * x)
  have hf : ContDiff ℝ 2 f := (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).of_le le_top
  have hf' : ContDiff ℝ 1 f' :=
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).of_le le_top
  have h1 : ∀ x, deriv f x = f' x := fun x ↦ by
    have hd := (Real.hasDerivAt_sin (a * x)).comp x ((hasDerivAt_id x).const_mul a)
    rw [show Real.cos (a * x) * (a * 1) = f' x by dsimp [f']; ring] at hd
    exact hd.deriv
  have h2 : ∀ x, deriv f' x = -(a ^ 2) * f x := fun x ↦ by
    have hd := ((Real.hasDerivAt_cos (a * x)).comp x ((hasDerivAt_id x).const_mul a)).const_mul a
    rw [show a * (-Real.sin (a * x) * (a * 1)) = -(a ^ 2) * f x by dsimp [f]; ring] at hd
    exact hd.deriv
  have hbc0 : f 0 * Real.cos 0 + f' 0 * Real.sin 0 = 0 := by simp [f]
  have hbcpi : f Real.pi * Real.cos 0 + f' Real.pi * Real.sin 0 = 0 := by
    have hsin : Real.sin (a * Real.pi) = 0 := by
      have harg : a * Real.pi = ((n + 1 : ℕ) : ℝ) * Real.pi := by dsimp [a]; push_cast; ring
      rw [harg]
      exact Real.sin_nat_mul_pi (n + 1)
    simp [f, hsin]
  have hne : ∃ x ∈ Set.Ioo (0 : ℝ) Real.pi, f x ≠ 0 := by
    refine ⟨Real.pi / (2 * a), ⟨by positivity, ?_⟩, ?_⟩
    · have ha1 : (1 : ℝ) ≤ a := by dsimp [a]; linarith
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    · have ha_ne : a ≠ 0 := by positivity
      have harg : a * (Real.pi / (2 * a)) = Real.pi / 2 := by field_simp [ha_ne]
      dsimp [f]
      rw [harg, Real.sin_pi_div_two]
      exact one_ne_zero
  exact exists_smooth_eigenpair_Ioo_pi 0 0 (a ^ 2) hf hf' h1 h2 hbc0 hbcpi hne

/-- **Exact Dirichlet eigenvalues on `(0, π)`**: for zero potential `q = 0` and Dirichlet
boundary conditions `α = β = 0`, the `n`-th eigenvalue (`n ≥ 0`) is `(n + 1) ^ 2`. -/
theorem dirichlet_eigval_Ioo_pi (n : ℕ) :
    eigval Real.pi_pos 0 0 0 n = ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨U, hU_ne, hU_rep, hU_eig⟩ := dirichlet_smooth_witness n
  exact (eigval_eq_of_smooth_roots U hU_ne hU_rep hU_eig (hasExactRoots_sin_nat_succ n)).1

/-- **Exact Dirichlet eigenvalue Fréchet derivatives on `(0, π)`**: for zero potential `q = 0`,
`α = β = 0`, and `n ≥ 0`, the Fréchet derivative `Dλ_n(0)` is
`h ↦ (2 / π) ∫_0^π sin²((n + 1)x) h(x) dx`. -/
theorem dirichlet_eigvalDeriv_Ioo_pi (n : ℕ) (h : IntervalL2 0 Real.pi) :
    eigvalDeriv Real.pi_pos 0 0 0 n h =
      (2 / Real.pi) * ∫ x in Set.Ioo (0 : ℝ) Real.pi, Real.sin (((n : ℝ) + 1) * x) ^ 2 * h x := by
  obtain ⟨U, hU_ne, hU_rep, hU_eig⟩ := dirichlet_smooth_witness n
  obtain ⟨-, c, -, hc⟩ :=
    eigval_eq_of_smooth_roots U hU_ne hU_rep hU_eig (hasExactRoots_sin_nat_succ n)
  have hval_c : energyValL Real.pi_pos 0 0 U = c • eigenBasis Real.pi_pos 0 0 0 n := by
    rw [hc, map_smul, eigenBasis_apply]
  have hnorm_U : ‖energyValL Real.pi_pos 0 0 U‖ ^ 2 = c ^ 2 := by
    rw [hval_c, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      (eigenBasis Real.pi_pos 0 0 0).orthonormal.1 n, one_pow, mul_one]
  have hint_sin : (∫ x in Set.Ioo (0 : ℝ) Real.pi, Real.sin (((n : ℝ) + 1) * x) ^ 2) =
      Real.pi / 2 := by
    let a : ℝ := (n : ℝ) + 1
    let F : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (2 * a * x) / (4 * a)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt F (Real.sin (a * x) ^ 2) x := fun x _ ↦ by
      have ha_ne : a ≠ 0 := by positivity
      have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) x := (hasDerivAt_id x).div_const 2
      have hsin := ((Real.hasDerivAt_sin (2 * a * x)).comp x
        ((hasDerivAt_id x).const_mul (2 * a))).div_const (4 * a)
      rw [show Real.cos (2 * a * x) * (2 * a * 1) / (4 * a) =
        Real.cos (2 * a * x) / 2 by field_simp [ha_ne]; ring] at hsin
      have hcos2 : Real.cos (2 * a * x) = 1 - 2 * Real.sin (a * x) ^ 2 := by
        have hmul : 2 * a * x = 2 * (a * x) := by ring
        rw [hmul, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (a * x)]
      have hsub := h1.sub hsin
      rwa [show (1 / 2 : ℝ) - Real.cos (2 * a * x) / 2 = Real.sin (a * x) ^ 2 by
        rw [hcos2]; ring] at hsub
    have hcont : Continuous (fun x : ℝ ↦ Real.sin (a * x) ^ 2) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 Real.pi)
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hint_eq
    have ha_ne : a ≠ 0 := by positivity
    have hFpi : F Real.pi = Real.pi / 2 := by
      dsimp [F]
      have hsin_pi : Real.sin (2 * a * Real.pi) = 0 := by
        have harg : 2 * a * Real.pi = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
          dsimp [a]; push_cast; ring
        rw [harg]
        exact Real.sin_nat_mul_pi _
      rw [hsin_pi, zero_div, sub_zero]
    have hF0 : F 0 = 0 := by simp [F]
    linarith
  have hc_sq : c ^ 2 = Real.pi / 2 := by
    rw [← hnorm_U, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, energyValL_apply]
    have hint_U : (∫ x in Set.Ioo (0 : ℝ) Real.pi,
        ⟪TauCeti.W1p.value (U : IntervalH1 0 Real.pi) x,
         TauCeti.W1p.value (U : IntervalH1 0 Real.pi) x⟫_ℝ) =
        ∫ x in Set.Ioo (0 : ℝ) Real.pi, Real.sin (((n : ℝ) + 1) * x) ^ 2 := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL Real.pi_pos
        (U : IntervalH1 0 Real.pi), ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [hx, RCLike.inner_apply, RCLike.conj_to_real,
        projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self hxI)]
      change energyRepL Real.pi_pos 0 0 U _ * energyRepL Real.pi_pos 0 0 U _ = _
      rw [hU_rep]
      ring
    exact hint_U.trans hint_sin
  rw [eigvalDeriv_apply]
  have hint_deriv : (∫ x in Set.Ioo (0 : ℝ) Real.pi,
      energyRepL Real.pi_pos 0 0 (eigvec Real.pi_pos 0 0 0 n)
        (projIcc 0 Real.pi Real.pi_pos.le x) ^ 2 * h x) =
      (c ^ 2)⁻¹ * ∫ x in Set.Ioo (0 : ℝ) Real.pi,
        Real.sin (((n : ℝ) + 1) * x) ^ 2 * h x := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hxI
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      rw [hc0, zero_pow two_ne_zero] at hc_sq
      linarith [Real.pi_pos]
    have hpt : Real.sin (((n : ℝ) + 1) * x) =
        c * energyRepL Real.pi_pos 0 0 (eigvec Real.pi_pos 0 0 0 n)
          (projIcc 0 Real.pi Real.pi_pos.le x) := by
      rw [← hU_rep ⟨x, Ioo_subset_Icc_self hxI⟩, hc, map_smul, smul_apply,
        smul_eq_mul, projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self hxI)]
    rw [hpt]
    field_simp [hc_ne]
  rw [hint_deriv, hc_sq, inv_div]

/-- **Exact Neumann eigenvalues on `(0, π)`**: for zero potential `q = 0` and Neumann
boundary conditions `α = β = π / 2`, the `n`-th eigenvalue (`n ≥ 0`) is `n ^ 2`. -/
theorem neumann_eigval_Ioo_pi (n : ℕ) :
    eigval Real.pi_pos (Real.pi / 2) (Real.pi / 2) 0 n = (n : ℝ) ^ 2 := by
  let a : ℝ := (n : ℝ)
  let f : ℝ → ℝ := fun x ↦ Real.cos (a * x)
  let f' : ℝ → ℝ := fun x ↦ -a * Real.sin (a * x)
  have hf : ContDiff ℝ 2 f := (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).of_le le_top
  have hf' : ContDiff ℝ 1 f' :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).of_le le_top
  have h1 : ∀ x, deriv f x = f' x := fun x ↦ by
    have hd := (Real.hasDerivAt_cos (a * x)).comp x ((hasDerivAt_id x).const_mul a)
    rw [show -Real.sin (a * x) * (a * 1) = f' x by dsimp [f']; ring] at hd
    exact hd.deriv
  have h2 : ∀ x, deriv f' x = -(a ^ 2) * f x := fun x ↦ by
    have hd := ((Real.hasDerivAt_sin (a * x)).comp x ((hasDerivAt_id x).const_mul a)).const_mul (-a)
    rw [show -a * (Real.cos (a * x) * (a * 1)) = -(a ^ 2) * f x by dsimp [f]; ring] at hd
    exact hd.deriv
  have hbc0 : f 0 * Real.cos (Real.pi / 2) + f' 0 * Real.sin (Real.pi / 2) = 0 := by
    simp [f', Real.cos_pi_div_two]
  have hbcpi : f Real.pi * Real.cos (Real.pi / 2) + f' Real.pi * Real.sin (Real.pi / 2) = 0 := by
    simp [f', a, Real.cos_pi_div_two, Real.sin_nat_mul_pi]
  have hne : ∃ x ∈ Set.Ioo (0 : ℝ) Real.pi, f x ≠ 0 := by
    refine ⟨Real.pi / (2 * (a + 1)), ⟨by positivity, ?_⟩, ?_⟩
    · have ha1 : (1 : ℝ) ≤ a + 1 := by dsimp [a]; linarith
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    · have ha1_pos : (0 : ℝ) < a + 1 := by positivity
      have hlt : a * (Real.pi / (2 * (a + 1))) < Real.pi / 2 := by
        have hlt1 : a / (a + 1) < 1 := (div_lt_one ha1_pos).mpr (by linarith)
        calc a * (Real.pi / (2 * (a + 1)))
            = (a / (a + 1)) * (Real.pi / 2) := by field_simp [ha1_pos.ne']
          _ < 1 * (Real.pi / 2) := mul_lt_mul_of_pos_right hlt1 (by positivity)
          _ = Real.pi / 2 := one_mul _
      have hnonneg : 0 ≤ a * (Real.pi / (2 * (a + 1))) := by positivity
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne'
  obtain ⟨U, hU_ne, hU_rep, hU_eig⟩ :=
    exists_smooth_eigenpair_Ioo_pi (Real.pi / 2) (Real.pi / 2) (a ^ 2) hf hf' h1 h2 hbc0 hbcpi hne
  exact (eigval_eq_of_smooth_roots U hU_ne hU_rep hU_eig (hasExactRoots_cos_nat n)).1

end SturmLiouville

end
