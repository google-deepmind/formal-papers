/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.FiberOpDisint
public import PaperLib.Analysis.OperatorAlgebraClassification.HaagerupBridge

import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Disintegration of Tomita–Takesaki Modular Group on Fiber Algebras

This module proves that central projections commute with `tomitaH` and `tomitaDeltaPow`, establishes
almost-everywhere preservation of functional calculus, exponentials, and strong operator limits by
`disintOp`, constructs the fiber modular unitary group `fiberDelta (disintOp sk H_mod x)` without
requiring a fiber cyclic vector, and shows that it matches `disintOp sk (U_mod q) x` at rational
times and preserves `fiberAlg sk x`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section DisintOpExtras

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

lemma disintOp_sub (sk : CountableSkeleton H N) (S T : H →L[ℂ] H)
    (hS : ∀ n, S * sk.z n = sk.z n * S) (hT : ∀ n, T * sk.z n = sk.z n * T) :
    ∀ᵐ x ∂skMeasure sk, disintOp sk (S - T) x = disintOp sk S x - disintOp sk T x := by
  have hneg : ∀ n, (-T) * sk.z n = sk.z n * (-T) := fun n ↦ by simp [hT n]
  filter_upwards [disintOp_add sk S (-T) hS hneg, disintOp_smul sk (-1 : ℂ) T hT] with x h1 h2
  rw [sub_eq_add_neg, h1, show -T = (-1 : ℂ) • T by simp, h2]
  simp [sub_eq_add_neg]

lemma ae_norm_sq_disintOp_single_le (sk : CountableSkeleton H N)
    (T : H →L[ℂ] H) (hT : ∀ n, T * sk.z n = sk.z n * T) (m : ℕ) :
    ∀ᵐ x ∂skMeasure sk,
      ‖disintOp sk T x (fiberSpanVec sk x (Finsupp.single m 1))‖ ^ 2 ≤
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (T (sk.v₀ m)) x := by
  let μ := skMeasure sk
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  have hTm_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (T (sk.v₀ m))
  have hpair : ∀ f : ℕ →₀ ℚ × ℚ, ∀ᵐ x ∂μ,
      ‖⟪disintOp sk T x (fiberSpanVec sk x (Finsupp.single m 1)),
          fiberSpanVec sk x (ratToComplexFinsupp f)⟫_ℂ‖ ^ 2 ≤
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ m)) x *
          ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ ^ 2 := by
    intro f
    let rf := ratToComplexFinsupp f
    have hvf_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (skSpanVec sk rf)
    have hlin_Tm : (fun x ↦ ∑ j ∈ rf.support, rf j *
          fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ m)) (sk.v₀ j) x) =ᵐ[μ]
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ m)) (skSpanVec sk rf) := by
      have hrf : skSpanVec sk rf = ∑ j ∈ rf.support, rf j • sk.v₀ j := by
        simp [skSpanVec_def, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [hrf]
      exact fiberDensity_finset_sum_right sk rf.support rf (T (sk.v₀ m))
    have hcs := fiberDensity_norm_sq_le sk.z sk.hz_proj sk.hz_comm hTm_ac hvf_ac
    have hsk_vf := cantorRealDensity_skSpanVec sk rf
    filter_upwards [ae_hasFiberOpMatrix sk T hT, hlin_Tm, hcs, hsk_vf] with x hx hTm hcsx hskV
    have hinner : ⟪disintOp sk T x (fiberSpanVec sk x (Finsupp.single m 1)),
          fiberSpanVec sk x rf⟫_ℂ =
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ m)) (skSpanVec sk rf) x := by
      rw [fiberSpanVec_eq_sum rf, inner_sum]
      simp_rw [inner_smul_right, inner_disintOp_single hx]
      exact hTm
    rw [hinner]
    have hC2 : cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (skSpanVec sk rf) x =
        ‖fiberSpanVec sk x rf‖ ^ 2 := by
      have h2 := congrArg Complex.re hskV
      rw [Complex.ofReal_re] at h2
      have h3 : (gramForm (fiberKernel sk x) rf rf).re = ‖fiberSpanVec sk x rf‖ ^ 2 := by
        change _ = ‖fiberSpanMap sk x rf‖ ^ 2
        exact (norm_sq_fiberSpanMap hx.1 rf).symm
      exact h2.trans h3
    dsimp only [μ] at hC2 ⊢; rw [skMeasure_def] at hC2 ⊢
    rw [hC2] at hcsx
    exact hcsx
  have _ : Countable (ℕ →₀ ℚ × ℚ) := countable_finsupp_rat'
  filter_upwards [ae_all_iff.mpr hpair] with x hx
  set d := disintOp sk T x (fiberSpanVec sk x (Finsupp.single m 1))
  set C := cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ m)) x
  have hall_w : ∀ w : fiberSubspace sk x,
      ‖⟪d, w⟫_ℂ‖ ^ 2 ≤ C * ‖w‖ ^ 2 := fun w ↦ by
    have hclosed : IsClosed
        {w : fiberSubspace sk x | ‖⟪d, w⟫_ℂ‖ ^ 2 ≤ C * ‖w‖ ^ 2} :=
      isClosed_le ((continuous_const.inner continuous_id).norm.pow 2)
        (continuous_const.mul (continuous_norm.pow 2))
    exact DenseRange.induction_on (denseRange_ratFiberSpanVec sk x) w hclosed hx
  have hd_sq := hall_w d
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq (‖d‖ ^ 2)] at hd_sq
  by_cases hd0 : ‖d‖ = 0
  · rw [hd0, sq, mul_zero]
    exact cantorRealDensity_nonneg sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ m)) x
  · have hpos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hd0))
    exact le_of_mul_le_mul_right hd_sq hpos

lemma ae_disintOp_sot_tendsto (sk : CountableSkeleton H N)
    (T : ℕ → H →L[ℂ] H) (L : H →L[ℂ] H)
    (hT_comm : ∀ j n, T j * sk.z n = sk.z n * T j)
    (hL_comm : ∀ n, L * sk.z n = sk.z n * L)
    (B : ℝ) (hT_bd : ∀ j, ‖T j‖ ≤ B)
    (C : ℕ → ℝ) (hC_nn : ∀ m, 0 ≤ C m)
    (hfast : ∀ m j, m ≤ j → ‖(T j - L) (sk.v₀ m)‖ ^ 2 ≤ C m * (1 / 16 : ℝ) ^ j) :
    ∀ᵐ x ∂skMeasure sk, ∀ w : fiberSubspace sk x,
      Tendsto (fun j ↦ disintOp sk (T j) x w) atTop (𝓝 (disintOp sk L x w)) := by
  have hsub_ae : ∀ j, ∀ᵐ x ∂skMeasure sk,
      disintOp sk (T j) x - disintOp sk L x = disintOp sk (T j - L) x := fun j ↦ by
    filter_upwards [disintOp_sub sk (T j) L (hT_comm j) hL_comm] with x hx; exact hx.symm
  have hnorm_ae : ∀ j, ∀ᵐ x ∂skMeasure sk, ‖disintOp sk (T j) x‖ ≤ B := fun j ↦ by
    filter_upwards [disintOp_norm_le_ae sk (T j) (hT_comm j)] with x hx
    exact hx.trans (hT_bd j)
  have hLnorm_ae := disintOp_norm_le_ae sk L hL_comm
  have hsingle : ∀ m, ∀ᵐ x ∂skMeasure sk,
      Tendsto (fun j ↦ disintOp sk (T j) x (fiberSpanVec sk x (Finsupp.single m 1)))
        atTop (𝓝 (disintOp sk L x (fiberSpanVec sk x (Finsupp.single m 1)))) := fun m ↦ by
    let w : ℕ → H := fun j ↦ if m ≤ j then (T j - L) (sk.v₀ m) else 0
    have hw_bd : ∀ j, ‖w j‖ ^ 2 ≤ C m * (1 / 16 : ℝ) ^ j := fun j ↦ by
      dsimp only [w]
      split_ifs with hmj
      · exact hfast m j hmj
      · rw [norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg (hC_nn m) (by positivity)
    have hbc := ae_tendsto_zero_of_summable_cantorRealDensity sk w (C m) (hC_nn m) hw_bd
    have hsq_j := ae_all_iff.mpr fun j ↦
      ae_norm_sq_disintOp_single_le sk (T j - L)
        (fun n ↦ by rw [sub_mul, mul_sub, hT_comm j n, hL_comm n]) m
    have hsub_j := ae_all_iff.mpr hsub_ae
    filter_upwards [hbc, hsq_j, hsub_j] with x hx_bc hx_sq hx_sub
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ᶠ j in atTop,
        ‖disintOp sk (T j) x (fiberSpanVec sk x (Finsupp.single m 1)) -
          disintOp sk L x (fiberSpanVec sk x (Finsupp.single m 1))‖ ^ 2 ≤
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (w j) x := by
      filter_upwards [eventually_ge_atTop m] with j hmj
      have h1 := hx_sq j
      rw [← hx_sub j] at h1
      dsimp only [w]; simp only [hmj, ↓reduceIte]
      simpa using h1
    have hsq_t : Tendsto (fun j ↦
        ‖disintOp sk (T j) x (fiberSpanVec sk x (Finsupp.single m 1)) -
          disintOp sk L x (fiberSpanVec sk x (Finsupp.single m 1))‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx_bc
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hbound
    simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsq_t).congr
      fun j ↦ Real.sqrt_sq (norm_nonneg _)
  filter_upwards [ae_all_iff.mpr hnorm_ae, hLnorm_ae, ae_all_iff.mpr hsingle]
    with x hx_B hx_L hx_m
  have hfin : ∀ f : ℕ →₀ ℂ,
      Tendsto (fun j ↦ disintOp sk (T j) x (fiberSpanVec sk x f))
        atTop (𝓝 (disintOp sk L x (fiberSpanVec sk x f))) := fun f ↦ by
    rw [fiberSpanVec_eq_sum f]
    simp_rw [map_sum, map_smul]
    induction f.support using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
        simp_rw [Finset.sum_insert hm]
        exact (tendsto_const_nhds.smul (hx_m m)).add ih
  intro w
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M_bd : ℝ := max B 0 + ‖L‖ + 1
  have hM_pos : 0 < M_bd := by positivity
  obtain ⟨u, hu_mem, hu⟩ := Metric.mem_closure_iff.mp
    ((denseRange_fiberDenseSubmodule_subtype sk x).closure_eq ▸ Set.mem_univ w)
    (ε / (3 * M_bd)) (by positivity)
  obtain ⟨u₀, rfl⟩ := hu_mem
  obtain ⟨f, hf⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x u₀.property
  have hu_eq : ((fiberDenseSubmodule sk x).subtypeL u₀) = fiberSpanVec sk x f := by
    ext1; exact hf.symm
  rw [hu_eq, dist_eq_norm] at hu
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp (hfin f) (ε / 3) (by positivity)
  refine ⟨J, fun j hj ↦ ?_⟩
  have hTj_bd : ‖disintOp sk (T j) x‖ ≤ B := hx_B j
  have h1 : ‖disintOp sk (T j) x (w - fiberSpanVec sk x f)‖ < ε / 3 := by
    calc ‖disintOp sk (T j) x (w - fiberSpanVec sk x f)‖
        ≤ ‖disintOp sk (T j) x‖ * ‖w - fiberSpanVec sk x f‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_bd * ‖w - fiberSpanVec sk x f‖ := by
          gcongr; exact hTj_bd.trans (by dsimp [M_bd]; linarith [le_max_left B 0, norm_nonneg L])
      _ < M_bd * (ε / (3 * M_bd)) := by gcongr
      _ = ε / 3 := by field_simp
  have h2 : ‖disintOp sk (T j) x (fiberSpanVec sk x f) -
      disintOp sk L x (fiberSpanVec sk x f)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hJ j hj
  have h3 : ‖disintOp sk L x (fiberSpanVec sk x f - w)‖ < ε / 3 := by
    calc ‖disintOp sk L x (fiberSpanVec sk x f - w)‖
        ≤ ‖disintOp sk L x‖ * ‖fiberSpanVec sk x f - w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_bd * ‖w - fiberSpanVec sk x f‖ := by
          rw [norm_sub_rev]
          gcongr; exact hx_L.trans (by dsimp [M_bd]; linarith [le_max_right B 0, norm_nonneg L])
      _ < M_bd * (ε / (3 * M_bd)) := by gcongr
      _ = ε / 3 := by field_simp
  rw [dist_eq_norm]
  calc ‖disintOp sk (T j) x w - disintOp sk L x w‖
      = ‖disintOp sk (T j) x (w - fiberSpanVec sk x f) +
          (disintOp sk (T j) x (fiberSpanVec sk x f) - disintOp sk L x (fiberSpanVec sk x f)) +
          disintOp sk L x (fiberSpanVec sk x f - w)‖ := by
          simp only [map_sub]; congr 1; abel
    _ ≤ ‖disintOp sk (T j) x (w - fiberSpanVec sk x f) +
          (disintOp sk (T j) x (fiberSpanVec sk x f) -
            disintOp sk L x (fiberSpanVec sk x f))‖ +
          ‖disintOp sk L x (fiberSpanVec sk x f - w)‖ := norm_add_le _ _
    _ ≤ ‖disintOp sk (T j) x (w - fiberSpanVec sk x f)‖ +
          ‖disintOp sk (T j) x (fiberSpanVec sk x f) -
            disintOp sk L x (fiberSpanVec sk x f)‖ +
          ‖disintOp sk L x (fiberSpanVec sk x f - w)‖ := by
          gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
    _ = ε := by ring

lemma disintOp_fiberOp (sk : CountableSkeleton H N) (a : ℕ) :
    ∀ᵐ x ∂skMeasure sk, ∃ hgood : GoodFiber sk x,
      disintOp sk (sk.a₀ a) x = fiberOp sk x hgood a := by
  have ha_comm : ∀ n, sk.a₀ a * sk.z n = sk.z n * sk.a₀ a := fun n ↦
    (sk.hz_cent n (sk.a₀ a) (sk.ha₀_mem a)).symm
  filter_upwards [ae_hasFiberOpMatrix sk (sk.a₀ a) ha_comm] with x hx
  refine ⟨hx.1, fiberOp_ext_single fun m n ↦ ?_⟩
  rw [inner_disintOp_single hx m n, fiberOp_apply_single,
    inner_fiberSpanVec_eq_kernel hx.1 (sk.actIdx a m) n]
  rw [fiberKernel_def]
  rw [sk.hactIdx]

lemma disintOp_mem_fiberAlg (sk : CountableSkeleton H N) (T : H →L[ℂ] H) (hT : T ∈ N) :
    ∀ᵐ x ∂skMeasure sk, disintOp sk T x ∈ fiberAlg (sk := sk) x := by
  have hT_comm : ∀ n, T * sk.z n = sk.z n * T := fun n ↦ (sk.hz_cent n T hT).symm
  let c : ℝ := ‖T‖ + 1
  have hc_pos : 0 < c := by positivity
  let S : H →L[ℂ] H := ((c⁻¹ : ℝ) : ℂ) • T
  have hS_mem : S ∈ N := N.smul_mem hT ((c⁻¹ : ℝ) : ℂ)
  have hS_norm : ‖S‖ ≤ 1 := by
    dsimp only [S]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_le_one₀ hc_pos |>.mpr (by dsimp [c]; linarith)
  obtain ⟨idx, hidx_bd, hidx_lim⟩ := sk.ha₀_dense S hS_mem hS_norm
  have hfast_ex : ∀ j : ℕ, ∃ k : ℕ,
      ∀ m ≤ j, ‖(sk.a₀ (idx k) - S) (sk.v₀ m)‖ ^ 2 ≤ (1 / 16 : ℝ) ^ j :=
    fun j ↦ by
    have hev : ∀ m ∈ Finset.range (j + 1), ∀ᶠ k in atTop,
        ‖(sk.a₀ (idx k) - S) (sk.v₀ m)‖ ^ 2 ≤ (1 / 16 : ℝ) ^ j := fun m _ ↦ by
      have ht : Tendsto (fun k ↦ ‖(sk.a₀ (idx k) - S) (sk.v₀ m)‖ ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ ‖sk.a₀ (idx k) (sk.v₀ m) - S (sk.v₀ m)‖)
            atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp (hidx_lim (sk.v₀ m))
        simpa using h1.pow 2
      exact ht.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < (1 / 16 : ℝ) ^ j))
    obtain ⟨k, hk⟩ := ((Finset.eventually_all (Finset.range (j + 1))).mpr hev).exists
    exact ⟨k, fun m hm ↦ hk m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))⟩
  choose r hr using hfast_ex
  have hS_comm : ∀ n, S * sk.z n = sk.z n * S := fun n ↦ (sk.hz_cent n S hS_mem).symm
  have hsot := ae_disintOp_sot_tendsto sk (fun j ↦ sk.a₀ (idx (r j))) S
    (fun j n ↦ (sk.hz_cent n (sk.a₀ _) (sk.ha₀_mem _)).symm) hS_comm 1
    (fun j ↦ hidx_bd (r j)) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun m j hmj ↦ by simpa using hr j m hmj)
  have hfib := ae_all_iff.mpr fun j ↦ disintOp_fiberOp sk (idx (r j))
  have hsmul := disintOp_smul sk (c : ℂ) S hS_comm
  have hcS : (c : ℂ) • S = T := by
    dsimp only [S]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
      Complex.ofReal_one, one_smul]
  rw [hcS] at hsmul
  filter_upwards [ae_goodFiber sk, hsot, hfib, hsmul] with x hgood hx_sot hx_fib hx_sm
  have hmem_j : ∀ j : ℕ,
      disintOp sk (sk.a₀ (idx (r j))) x ∈ fiberAlg (sk := sk) x := fun j ↦ by
    obtain ⟨hg, heq⟩ := hx_fib j
    rw [heq]
    rw [fiberAlg_def]
    simp only [hg, ↓reduceDIte]
    exact subset_adjoin _ ⟨idx (r j), rfl⟩
  have hS_mem_fib : disintOp sk S x ∈ fiberAlg (sk := sk) x := by
    rw [← SetLike.mem_coe, ← (fiberAlg (sk := sk) x).centralizer_centralizer]
    intro z hz
    ext1 v
    have hcomm_j : ∀ j : ℕ, z (disintOp sk (sk.a₀ (idx (r j))) x v) =
        disintOp sk (sk.a₀ (idx (r j))) x (z v) := fun j ↦ by
      have hcz : disintOp sk (sk.a₀ (idx (r j))) x * z =
          z * disintOp sk (sk.a₀ (idx (r j))) x := hz _ (hmem_j j)
      exact (congrArg (fun T : fiberSubspace sk x →L[ℂ] fiberSubspace sk x ↦ T v) hcz).symm
    have hL : Tendsto (fun j ↦ z (disintOp sk (sk.a₀ (idx (r j))) x v)) atTop
        (𝓝 (z (disintOp sk S x v))) :=
      z.continuous.continuousAt.tendsto.comp (hx_sot v)
    have hR : Tendsto (fun j ↦ disintOp sk (sk.a₀ (idx (r j))) x (z v)) atTop
        (𝓝 (disintOp sk S x (z v))) :=
      hx_sot (z v)
    exact tendsto_nhds_unique hL (hR.congr fun j ↦ (hcomm_j j).symm)
  rw [hx_sm]
  exact (fiberAlg (sk := sk) x).smul_mem hS_mem_fib (c : ℂ)

end DisintOpExtras

section FiberModularGroup

open scoped Polynomial

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [SeparableSpace K] {N : VonNeumannAlgebra K}

private lemma disintOp_poly (sk : CountableSkeleton K N) (H_mod : K →L[ℂ] K)
    (hH_comm : ∀ n, H_mod * sk.z n = sk.z n * H_mod) (p : ℝ[X]) :
    ∀ᵐ x ∂skMeasure sk,
      disintOp sk (Polynomial.aeval H_mod (p.map (algebraMap ℝ ℂ))) x =
        Polynomial.aeval (disintOp sk H_mod x) (p.map (algebraMap ℝ ℂ)) := by
  have hpoly_comm : ∀ (q : ℝ[X]) (n : ℕ),
      Polynomial.aeval H_mod (q.map (algebraMap ℝ ℂ)) * sk.z n =
        sk.z n * Polynomial.aeval H_mod (q.map (algebraMap ℝ ℂ)) := fun q n ↦ by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
        simp only [Polynomial.map_add, map_add, add_mul, mul_add, ih₁, ih₂]
    | monomial k a =>
        have hpow_k : (H_mod ^ k) * sk.z n = sk.z n * (H_mod ^ k) := by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, mul_assoc, hH_comm n, ← mul_assoc, ih, mul_assoc]
        simp only [Polynomial.map_monomial, Polynomial.aeval_monomial,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, hpow_k]
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      filter_upwards [ihp, ihq, disintOp_add sk _ _ (hpoly_comm p) (hpoly_comm q)]
        with x hx1 hx2 hx3
      simp only [Polynomial.map_add, map_add] at hx3 ⊢
      rw [hx3, hx1, hx2]
  | monomial n a =>
      have hpow_comm : ∀ k m, (H_mod ^ k) * sk.z m = sk.z m * (H_mod ^ k) := by
        intro k m
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, mul_assoc, hH_comm m, ← mul_assoc, ih, mul_assoc]
      have hpow_ae : ∀ k, ∀ᵐ x ∂skMeasure sk,
          disintOp sk (H_mod ^ k) x = (disintOp sk H_mod x) ^ k := fun k ↦ by
        induction k with
        | zero => simpa using disintOp_one sk
        | succ k ih =>
            filter_upwards [ih, disintOp_mul sk H_mod (H_mod ^ k) hH_comm (hpow_comm k)]
              with x hx1 hx2
            rw [pow_succ, pow_succ, hx2, hx1]
      filter_upwards [hpow_ae n, disintOp_smul sk (a : ℂ) (H_mod ^ n) (hpow_comm n)]
        with x hx1 hx2
      have hmon : Polynomial.aeval H_mod ((Polynomial.monomial n a).map (algebraMap ℝ ℂ)) =
          (a : ℂ) • (H_mod ^ n) := by
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def]; rfl
      have hmonx : Polynomial.aeval (disintOp sk H_mod x)
          ((Polynomial.monomial n a).map (algebraMap ℝ ℂ)) =
          (a : ℂ) • ((disintOp sk H_mod x) ^ n) := by
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def]; rfl
      rw [hmon, hmonx, hx2, hx1]

private lemma spectrum_two_sub_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →L[ℂ] E} {s : ℝ} (hs : s ∈ spectrum ℝ T) :
    ((2 : ℝ) - s) ∈ spectrum ℝ ((2 : ℝ) • (1 : E →L[ℂ] E) - T) := by
  rw [spectrum.mem_iff] at hs ⊢
  intro hunit
  apply hs
  have heq : algebraMap ℝ (E →L[ℂ] E) s - T =
      -(algebraMap ℝ (E →L[ℂ] E) ((2 : ℝ) - s) -
        ((2 : ℝ) • (1 : E →L[ℂ] E) - T)) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_smul]
    abel
  rw [heq]
  exact hunit.neg

private lemma cfc_poly_eq_aeval {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) (q : ℝ[X]) :
    cfc (fun s ↦ q.eval s) T = Polynomial.aeval T (q.map (algebraMap ℝ ℂ)) := by
  have _ : IsSelfAdjoint T := hT
  have h1 : cfc (fun s ↦ q.eval s) T = Polynomial.aeval T q := by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
        have hsum : (fun s ↦ (q₁ + q₂).eval s) = fun s ↦ q₁.eval s + q₂.eval s := by
          ext s; simp
        rw [hsum, cfc_add (f := fun s ↦ q₁.eval s) (g := fun s ↦ q₂.eval s) T
          q₁.continuous.continuousOn q₂.continuous.continuousOn, ih₁, ih₂, map_add]
    | monomial n a =>
        have hm : (fun s ↦ (Polynomial.monomial n a).eval s) = fun s ↦ a * s ^ n := by
          ext s; simp
        have hpow : cfc (fun s : ℝ ↦ s ^ n) T = T ^ n := by
          rw [cfc_pow (f := fun s : ℝ ↦ s) n T continuousOn_id, cfc_id' ℝ T]
        rw [hm, cfc_const_mul (f := fun s : ℝ ↦ s ^ n) a T (by fun_prop), hpow,
          Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [h1]
  exact (Polynomial.aeval_map_algebraMap (R := ℝ) (A := ℂ) (B := E →L[ℂ] E) T q).symm

private lemma cfc_comm_sk_z (sk : CountableSkeleton K N) (H_mod : K →L[ℂ] K)
    (hH_sa : IsSelfAdjoint H_mod) (hH_comm : ∀ n, H_mod * sk.z n = sk.z n * H_mod)
    (g : ℝ → ℝ) (hg : Continuous g) (n : ℕ) :
    cfc g H_mod * sk.z n = sk.z n * cfc g H_mod := by
  have _ : IsStarNormal H_mod := hH_sa.isStarNormal
  have hcomm : Commute (sk.z n) H_mod := (hH_comm n).symm
  have hspec := ((H_mod.forall_commute_borelCalculus_iff (sk.z n)).mpr hcomm
    (BoundedBorelFunction.ofContinuousMap
      ⟨fun z : spectrum ℂ H_mod ↦ (g z.val.re : ℂ), by fun_prop⟩)).eq
  have hbc : cfc g H_mod = H_mod.borelCalculus (BoundedBorelFunction.ofContinuousMap
      ⟨fun z : spectrum ℂ H_mod ↦ (g z.val.re : ℂ), by fun_prop⟩) := by
    rw [cfc_real_eq_complex g hH_sa,
      ← H_mod.borelCalculus_ofContinuousMap_domRestrict
        (fun z : ℂ ↦ (g z.re : ℂ)) (by fun_prop)]
    rfl
  rw [hbc]
  exact hspec.symm

private lemma disintOp_Hmod_bounds (sk : CountableSkeleton K N) (H_mod : K →L[ℂ] K)
    (hH_sa : IsSelfAdjoint H_mod) (hH_nn : 0 ≤ H_mod) (hH_le : H_mod ≤ (2 : ℝ) • 1)
    (hH_comm : ∀ n, H_mod * sk.z n = sk.z n * H_mod) :
    ∀ᵐ x ∂skMeasure sk, IsSelfAdjoint (disintOp sk H_mod x) ∧
      0 ≤ disintOp sk H_mod x ∧ disintOp sk H_mod x ≤ (2 : ℝ) • 1 := by
  have hH_spec : spectrum ℝ H_mod ⊆ Set.Icc (0 : ℝ) 2 := fun s hs ↦
    ⟨spectrum_nonneg_of_nonneg hH_nn hs, by
      have hs2 := spectrum_nonneg_of_nonneg (sub_nonneg.mpr hH_le) (spectrum_two_sub_mem hs)
      linarith⟩
  have hsqrt1_comm := cfc_comm_sk_z sk H_mod hH_sa hH_comm Real.sqrt Real.continuous_sqrt
  have hsqrt2_comm := cfc_comm_sk_z sk H_mod hH_sa hH_comm
    (fun s ↦ Real.sqrt (2 - s)) (by fun_prop)
  have hcfc_sa : ∀ (g : ℝ → ℝ), IsSelfAdjoint (cfc g H_mod) := fun g ↦ by
    rw [IsSelfAdjoint, ← cfc_star g H_mod]; simp only [star_trivial]
  have hsq1 : star (cfc Real.sqrt H_mod) * cfc Real.sqrt H_mod = H_mod := by
    rw [(hcfc_sa Real.sqrt).star_eq,
      ← cfc_mul (f := Real.sqrt) (g := Real.sqrt) H_mod]
    exact cfc_congr (fun s hs ↦ Real.mul_self_sqrt (hH_spec hs).1) |>.trans (cfc_id ℝ H_mod)
  have hsq2 : star (cfc (fun s ↦ Real.sqrt (2 - s)) H_mod) *
        cfc (fun s ↦ Real.sqrt (2 - s)) H_mod = (2 : ℝ) • (1 : K →L[ℂ] K) - H_mod := by
    rw [(hcfc_sa (fun s ↦ Real.sqrt (2 - s))).star_eq,
      ← cfc_mul (f := fun s ↦ Real.sqrt (2 - s)) (g := fun s ↦ Real.sqrt (2 - s))
        H_mod (by fun_prop) (by fun_prop)]
    refine (cfc_congr (f := fun s ↦ Real.sqrt (2 - s) * Real.sqrt (2 - s))
      (g := fun s ↦ 2 - s) fun s hs ↦ ?_).trans ?_
    · exact Real.mul_self_sqrt (by linarith [(hH_spec hs).2])
    · rw [cfc_sub (fun _ : ℝ ↦ (2 : ℝ)) (fun s : ℝ ↦ s) H_mod continuousOn_const
          continuousOn_id,
        cfc_const (2 : ℝ) H_mod hH_sa, cfc_id' ℝ H_mod, Algebra.algebraMap_eq_smul_one]
  filter_upwards [disintOp_star sk H_mod hH_comm,
    disintOp_mul sk (cfc Real.sqrt H_mod) (cfc Real.sqrt H_mod) hsqrt1_comm hsqrt1_comm,
    disintOp_star sk (cfc Real.sqrt H_mod) hsqrt1_comm,
    disintOp_mul sk (cfc (fun s ↦ Real.sqrt (2 - s)) H_mod)
      (cfc (fun s ↦ Real.sqrt (2 - s)) H_mod) hsqrt2_comm hsqrt2_comm,
    disintOp_star sk (cfc (fun s ↦ Real.sqrt (2 - s)) H_mod) hsqrt2_comm,
    disintOp_sub sk ((2 : ℝ) • (1 : K →L[ℂ] K)) H_mod (fun _ ↦ by simp) hH_comm,
    disintOp_smul sk ((2 : ℝ) : ℂ) (1 : K →L[ℂ] K) (fun _ ↦ by simp),
    disintOp_one sk] with x hst hm1 hs1 hm2 hs2 hsub hsm hone
  refine ⟨?_, ?_, ?_⟩
  · rw [IsSelfAdjoint, ← hst, hH_sa.star_eq]
  · have heq : disintOp sk H_mod x =
        star (disintOp sk (cfc Real.sqrt H_mod) x) * disintOp sk (cfc Real.sqrt H_mod) x := by
      calc disintOp sk H_mod x
          = disintOp sk (star (cfc Real.sqrt H_mod) * cfc Real.sqrt H_mod) x := by
            rw [hsq1]
        _ = disintOp sk (cfc Real.sqrt H_mod * cfc Real.sqrt H_mod) x := by
            rw [(hcfc_sa Real.sqrt).star_eq]
        _ = disintOp sk (cfc Real.sqrt H_mod) x * disintOp sk (cfc Real.sqrt H_mod) x := hm1
        _ = star (disintOp sk (cfc Real.sqrt H_mod) x) *
              disintOp sk (cfc Real.sqrt H_mod) x := by
            rw [← hs1, (hcfc_sa Real.sqrt).star_eq]
    rw [heq]; exact star_mul_self_nonneg _
  · rw [← sub_nonneg]
    have h2sub : (2 : ℝ) • (1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) -
          disintOp sk H_mod x =
        star (disintOp sk (cfc (fun s ↦ Real.sqrt (2 - s)) H_mod) x) *
          disintOp sk (cfc (fun s ↦ Real.sqrt (2 - s)) H_mod) x := by
      have htwo : (2 : ℝ) • (1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) -
          disintOp sk H_mod x = disintOp sk ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) x := by
        rw [hsub]
        have h2eq : (2 : ℝ) • (1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) =
            ((2 : ℝ) : ℂ) • (1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) := rfl
        have h2eqK : (2 : ℝ) • (1 : K →L[ℂ] K) =
            ((2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) := rfl
        rw [h2eq, h2eqK, hsm, hone]
      calc (2 : ℝ) • (1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) -
            disintOp sk H_mod x
          = disintOp sk ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) x := htwo
        _ = disintOp sk (cfc (fun s ↦ Real.sqrt (2 - s)) H_mod *
              cfc (fun s ↦ Real.sqrt (2 - s)) H_mod) x := by
            rw [← hsq2, (hcfc_sa (fun s ↦ Real.sqrt (2 - s))).star_eq]
        _ = disintOp sk (cfc (fun s ↦ Real.sqrt (2 - s)) H_mod) x *
              disintOp sk (cfc (fun s ↦ Real.sqrt (2 - s)) H_mod) x := hm2
        _ = _ := by
            rw [← hs2, (hcfc_sa (fun s ↦ Real.sqrt (2 - s))).star_eq]
    rw [h2sub]; exact star_mul_self_nonneg _

lemma disintOp_cfc_real (sk : CountableSkeleton K N) (H_mod : K →L[ℂ] K)
    (hH_sa : IsSelfAdjoint H_mod) (hH_nn : 0 ≤ H_mod) (hH_le : H_mod ≤ (2 : ℝ) • 1)
    (hH_comm : ∀ n, H_mod * sk.z n = sk.z n * H_mod)
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∀ᵐ x ∂skMeasure sk,
      disintOp sk (cfc f H_mod) x = cfc f (disintOp sk H_mod x) := by
  have hcfc_comm := cfc_comm_sk_z sk H_mod hH_sa hH_comm
  have hH_spec : spectrum ℝ H_mod ⊆ Set.Icc (0 : ℝ) 2 := fun s hs ↦
    ⟨spectrum_nonneg_of_nonneg hH_nn hs, by
      have hs2 := spectrum_nonneg_of_nonneg (sub_nonneg.mpr hH_le) (spectrum_two_sub_mem hs)
      linarith⟩
  have hHx_bd := disintOp_Hmod_bounds sk H_mod hH_sa hH_nn hH_le hH_comm
  let I : Set ℝ := Set.Icc 0 2
  have _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let fI : C(I, ℝ) := ⟨fun s ↦ f s.val, hf.comp continuous_subtypeVal⟩
  have hpoly_app : ∀ k : ℕ, ∃ p : ℝ[X],
      ∀ s : ℝ, s ∈ I → |p.eval s - f s| ≤ ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    have hmem : fI ∈ (polynomialFunctions I).topologicalClosure := by
      rw [polynomialFunctions.topologicalClosure I]
      trivial
    obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hmem ((k : ℝ) + 1)⁻¹ (by positivity)
    have hg' : g ∈ (polynomialFunctions I : Set C(I, ℝ)) := hg
    rw [polynomialFunctions_coe] at hg'
    obtain ⟨p, rfl⟩ := hg'
    refine ⟨p, fun s hs ↦ ?_⟩
    have hle : dist (Polynomial.toContinuousMapOnAlgHom I p ⟨s, hs⟩) (fI ⟨s, hs⟩) ≤
        dist (Polynomial.toContinuousMapOnAlgHom I p) fI :=
      ContinuousMap.dist_apply_le_dist _
    simpa [Real.dist_eq, fI] using (hle.trans (dist_comm fI _ ▸ hdist.le))
  choose p hp using hpoly_app
  have hp_poly : ∀ k : ℕ, ∀ᵐ x ∂skMeasure sk,
      disintOp sk (cfc (fun s ↦ (p k).eval s) H_mod) x =
        cfc (fun s ↦ (p k).eval s) (disintOp sk H_mod x) := fun k ↦ by
    filter_upwards [disintOp_poly sk H_mod hH_comm (p k), hHx_bd] with x hpx ⟨hx_sa, _⟩
    have hL := cfc_poly_eq_aeval H_mod hH_sa (p k)
    have hR := cfc_poly_eq_aeval (disintOp sk H_mod x) hx_sa (p k)
    calc disintOp sk (cfc (fun s ↦ (p k).eval s) H_mod) x
        = disintOp sk (Polynomial.aeval H_mod ((p k).map (algebraMap ℝ ℂ))) x :=
          congrArg (fun T ↦ disintOp sk T x) hL
      _ = Polynomial.aeval (disintOp sk H_mod x) ((p k).map (algebraMap ℝ ℂ)) := hpx
      _ = cfc (fun s ↦ (p k).eval s) (disintOp sk H_mod x) := hR.symm
  have hp_norm_ae : ∀ k : ℕ, ∀ᵐ x ∂skMeasure sk,
      ‖disintOp sk (cfc f H_mod - cfc (fun s ↦ (p k).eval s) H_mod) x‖ ≤
        ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    have hdiff_comm : ∀ n, (cfc f H_mod - cfc (fun s ↦ (p k).eval s) H_mod) * sk.z n =
        sk.z n * (cfc f H_mod - cfc (fun s ↦ (p k).eval s) H_mod) := fun n ↦ by
      rw [sub_mul, mul_sub, hcfc_comm f hf n,
        hcfc_comm (fun s ↦ (p k).eval s) (p k).continuous n]
    have hnorm_le :
        ‖cfc f H_mod - cfc (fun s ↦ (p k).eval s) H_mod‖ ≤ ((k : ℝ) + 1)⁻¹ := by
      rw [← cfc_sub f (fun s ↦ (p k).eval s) H_mod hf.continuousOn
        (p k).continuous.continuousOn]
      refine norm_cfc_le (by positivity) fun s hs ↦ ?_
      simpa [abs_sub_comm] using hp k s (hH_spec hs)
    filter_upwards [disintOp_norm_le_ae sk _ hdiff_comm] with x hx
    exact hx.trans hnorm_le
  have hsub_ae : ∀ k : ℕ, ∀ᵐ x ∂skMeasure sk,
      disintOp sk (cfc f H_mod - cfc (fun s ↦ (p k).eval s) H_mod) x =
        disintOp sk (cfc f H_mod) x - disintOp sk (cfc (fun s ↦ (p k).eval s) H_mod) x :=
    fun k ↦ disintOp_sub sk _ _ (hcfc_comm f hf)
      (hcfc_comm (fun s ↦ (p k).eval s) (p k).continuous)
  filter_upwards [hHx_bd, ae_all_iff.mpr hp_poly,
    ae_all_iff.mpr hp_norm_ae, ae_all_iff.mpr hsub_ae]
    with x ⟨hx_sa, hx_nn, hx_le⟩ hx_poly hx_norm hx_sub
  have hx_spec : spectrum ℝ (disintOp sk H_mod x) ⊆ I := fun s hs ↦
    ⟨spectrum_nonneg_of_nonneg hx_nn hs, by
      have hs2 := spectrum_nonneg_of_nonneg (sub_nonneg.mpr hx_le) (spectrum_two_sub_mem hs)
      linarith⟩
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  have hlim0 : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp ht1).const_mul (2 : ℝ)
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim0 fun k ↦ ?_
  have h1_norm : ‖disintOp sk (cfc f H_mod) x -
      disintOp sk (cfc (fun s ↦ (p k).eval s) H_mod) x‖ ≤ ((k : ℝ) + 1)⁻¹ := by
    have hsub := hx_sub k
    have hn := hx_norm k
    rwa [← hsub]
  have h2_norm : ‖cfc (fun s ↦ (p k).eval s) (disintOp sk H_mod x) -
      cfc f (disintOp sk H_mod x)‖ ≤ ((k : ℝ) + 1)⁻¹ := by
    rw [← cfc_sub (fun s ↦ (p k).eval s) f (disintOp sk H_mod x)
      (p k).continuous.continuousOn hf.continuousOn]
    exact norm_cfc_le (by positivity) fun s hs ↦ hp k s (hx_spec hs)
  have htri : ‖disintOp sk (cfc f H_mod) x - cfc f (disintOp sk H_mod x)‖ ≤
      ‖disintOp sk (cfc f H_mod) x - disintOp sk (cfc (fun s ↦ (p k).eval s) H_mod) x‖ +
        ‖cfc (fun s ↦ (p k).eval s) (disintOp sk H_mod x) - cfc f (disintOp sk H_mod x)‖ := by
    rw [← hx_poly k]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith [htri, h1_norm, h2_norm]

lemma disintOp_exp (sk : CountableSkeleton K N) (A : K →L[ℂ] K)
    (hA_comm : ∀ n, A * sk.z n = sk.z n * A) :
    ∀ᵐ x ∂skMeasure sk,
      disintOp sk (NormedSpace.exp A) x = NormedSpace.exp (disintOp sk A x) := by
  have hpow_comm : ∀ k m, (A ^ k) * sk.z m = sk.z m * (A ^ k) := fun k m ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hA_comm m, ← mul_assoc, ih, mul_assoc]
  let S : ℕ → K →L[ℂ] K := fun M ↦
    ∑ k ∈ Finset.range M, ((Nat.factorial k : ℂ)⁻¹) • (A ^ k)
  have hS_comm : ∀ M m, S M * sk.z m = sk.z m * S M := fun M m ↦ by
    dsimp only [S]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, hpow_comm k m]
  have hexp_comm : ∀ m, NormedSpace.exp A * sk.z m = sk.z m * NormedSpace.exp A := fun m ↦ by
    have hL : Continuous (fun T : K →L[ℂ] K ↦ T * sk.z m) :=
      continuous_id.mul continuous_const
    have hR : Continuous (fun T : K →L[ℂ] K ↦ sk.z m * T) :=
      continuous_const.mul continuous_id
    have hlim : Tendsto S atTop (𝓝 (NormedSpace.exp A)) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      simpa only [NormedSpace.expSeries_apply_eq] using
        (NormedSpace.expSeries_summable (𝕂 := ℂ) A).hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique (hL.continuousAt.tendsto.comp hlim)
      ((hR.continuousAt.tendsto.comp hlim).congr fun M ↦ (hS_comm M m).symm)
  have hpow_ae : ∀ k : ℕ, ∀ᵐ x ∂skMeasure sk,
      disintOp sk (A ^ k) x = (disintOp sk A x) ^ k := fun k ↦ by
    induction k with
    | zero => simpa using disintOp_one sk
    | succ k ih =>
        filter_upwards [ih, disintOp_mul sk A (A ^ k) hA_comm (hpow_comm k)] with x hx1 hx2
        rw [pow_succ, pow_succ, hx2, hx1]
  have hS_ae : ∀ M : ℕ, ∀ᵐ x ∂skMeasure sk,
      disintOp sk (S M) x =
        ∑ k ∈ Finset.range M, ((Nat.factorial k : ℂ)⁻¹) • ((disintOp sk A x) ^ k) :=
    fun M ↦ by
    induction M with
    | zero =>
        simp only [S, Finset.range_zero, Finset.sum_empty]
        have h0 := disintOp_smul sk (0 : ℂ) (1 : K →L[ℂ] K) (fun _ ↦ by simp)
        filter_upwards [h0] with x hx; simpa using hx
    | succ M ih =>
        have hterm_comm : ∀ m, (((Nat.factorial M : ℂ)⁻¹) • (A ^ M)) * sk.z m =
            sk.z m * (((Nat.factorial M : ℂ)⁻¹) • (A ^ M)) := fun m ↦ by
          rw [smul_mul_assoc, mul_smul_comm, hpow_comm M m]
        filter_upwards [ih, hpow_ae M,
          disintOp_add sk (S M) (((Nat.factorial M : ℂ)⁻¹) • (A ^ M)) (hS_comm M) hterm_comm,
          disintOp_smul sk ((Nat.factorial M : ℂ)⁻¹) (A ^ M) (hpow_comm M)]
          with x hx_ih hx_pow hx_add hx_sm
        have hSM1 : S (M + 1) = S M + ((Nat.factorial M : ℂ)⁻¹) • (A ^ M) :=
          Finset.sum_range_succ _ M
        rw [hSM1, hx_add, hx_ih, hx_sm, hx_pow, Finset.sum_range_succ]
  have hdiff_norm : ∀ M : ℕ, ∀ᵐ x ∂skMeasure sk,
      ‖disintOp sk (NormedSpace.exp A) x - disintOp sk (S M) x‖ ≤
        ‖NormedSpace.exp A - S M‖ := fun M ↦ by
    have hc : ∀ m, (NormedSpace.exp A - S M) * sk.z m = sk.z m * (NormedSpace.exp A - S M) :=
      fun m ↦ by rw [sub_mul, mul_sub, hexp_comm m, hS_comm M m]
    filter_upwards [disintOp_sub sk (NormedSpace.exp A) (S M) hexp_comm (hS_comm M),
      disintOp_norm_le_ae sk (NormedSpace.exp A - S M) hc] with x hsub hle
    rwa [← hsub]
  filter_upwards [ae_all_iff.mpr hS_ae, ae_all_iff.mpr hdiff_norm] with x hxS hxdiff
  have hlim_global : Tendsto (fun M ↦ ‖NormedSpace.exp A - S M‖) atTop (𝓝 0) := by
    have ht : Tendsto S atTop (𝓝 (NormedSpace.exp A)) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      simpa only [NormedSpace.expSeries_apply_eq] using
        (NormedSpace.expSeries_summable (𝕂 := ℂ) A).hasSum.tendsto_sum_nat
    simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp ht
  have hlim_LHS : Tendsto (fun M ↦ disintOp sk (S M) x) atTop
      (𝓝 (disintOp sk (NormedSpace.exp A) x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_global
      (fun _ ↦ norm_nonneg _) fun M ↦ ?_
    rw [norm_sub_rev]; exact hxdiff M
  have hlim_RHS : Tendsto (fun M ↦ disintOp sk (S M) x) atTop
      (𝓝 (NormedSpace.exp (disintOp sk A x))) := by
    simp_rw [hxS]
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    simpa only [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℂ) (disintOp sk A x)).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hlim_LHS hlim_RHS

section FiberDelta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma cfc_eq_borelCalculus {H₀ : E →L[ℂ] E} (hH₀ : IsSelfAdjoint H₀)
    [IsStarNormal H₀] (g : ℝ → ℝ) (hg : Continuous g) :
    cfc g H₀ = H₀.borelCalculus (BoundedBorelFunction.ofContinuousMap
      ⟨fun z : spectrum ℂ H₀ ↦ (g z.val.re : ℂ), by fun_prop⟩) := by
  rw [cfc_real_eq_complex g hH₀,
    ← H₀.borelCalculus_ofContinuousMap_domRestrict
      (fun z : ℂ ↦ (g z.re : ℂ)) (by fun_prop)]
  rfl

/-- Bounded Borel symbol for the modular unitary group `t ↦ ((2 - H₀) / H₀)^{it}` associated
to a self-adjoint operator `H₀` with `0 ≤ H₀ ≤ 2 • 1`. -/
noncomputable def fiberDeltaSym (H₀ : E →L[ℂ] E) (t : ℝ) :
    BoundedBorelFunction (spectrum ℂ H₀) :=
  let hre : Measurable (fun z : spectrum ℂ H₀ ↦ z.val.re) :=
    Complex.continuous_re.measurable.comp continuous_subtypeVal.measurable
  BoundedBorelFunction.ofFunction
    (fun z ↦ Complex.exp (↑(t * Real.log ((2 - z.val.re) / z.val.re)) * Complex.I))
    (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (Real.measurable_log.comp ((measurable_const.sub hre).div hre)))).mul
      measurable_const))
    ⟨1, zero_le_one, fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le⟩

/-- One-parameter unitary group `fiberDelta H₀ t` generated by `H₀` via Borel calculus. -/
noncomputable def fiberDelta (H₀ : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (t : ℝ) :
    E →L[ℂ] E :=
  let _ : IsStarNormal H₀ := hH₀.isStarNormal
  H₀.borelCalculus (fiberDeltaSym H₀ t)

lemma fiberDelta_zero {H₀ : E →L[ℂ] E} (hH₀ : IsSelfAdjoint H₀) :
    fiberDelta H₀ hH₀ 0 = 1 := by
  let _ : IsStarNormal H₀ := hH₀.isStarNormal
  rw [fiberDelta, ← map_one H₀.borelCalculus]
  refine congrArg H₀.borelCalculus ?_
  ext z; simp [fiberDeltaSym]

lemma fiberDelta_add {H₀ : E →L[ℂ] E} (hH₀ : IsSelfAdjoint H₀) (s t : ℝ) :
    fiberDelta H₀ hH₀ (s + t) = fiberDelta H₀ hH₀ s * fiberDelta H₀ hH₀ t := by
  let _ : IsStarNormal H₀ := hH₀.isStarNormal
  rw [fiberDelta, fiberDelta, fiberDelta, ← map_mul H₀.borelCalculus]
  refine congrArg H₀.borelCalculus ?_
  ext z
  simp only [mul_apply, fiberDeltaSym, BoundedBorelFunction.ofFunction_apply]
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma fiberDelta_star {H₀ : E →L[ℂ] E} (hH₀ : IsSelfAdjoint H₀) (t : ℝ) :
    star (fiberDelta H₀ hH₀ t) = fiberDelta H₀ hH₀ (-t) := by
  let _ : IsStarNormal H₀ := hH₀.isStarNormal
  rw [fiberDelta, fiberDelta, ← map_star H₀.borelCalculus]
  congr 1; ext z
  simp only [BoundedBorelFunction.star_apply, fiberDeltaSym, BoundedBorelFunction.ofFunction_apply]
  rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I, Complex.conj_ofReal]

lemma fiberDelta_unitary {H₀ : E →L[ℂ] E} (hH₀ : IsSelfAdjoint H₀) (t : ℝ) :
    fiberDelta H₀ hH₀ t * star (fiberDelta H₀ hH₀ t) = 1 ∧
      star (fiberDelta H₀ hH₀ t) * fiberDelta H₀ hH₀ t = 1 := by
  rw [fiberDelta_star hH₀, ← fiberDelta_add hH₀, ← fiberDelta_add hH₀,
    add_neg_cancel, neg_add_cancel, fiberDelta_zero]
  exact ⟨rfl, rfl⟩

lemma fiberDelta_continuous_apply {H₀ : E →L[ℂ] E} (hH₀ : IsSelfAdjoint H₀) (v : E) :
    Continuous (fun t : ℝ ↦ fiberDelta H₀ hH₀ t v) := by
  let _ : IsStarNormal H₀ := hH₀.isStarNormal
  rw [continuous_iff_continuousAt]; intro t₀
  have hlim := H₀.spectralPVM.tendsto_integral_apply_filter_of_dominated_convergence (M := 1)
    (l := 𝓝 t₀) (F := fiberDeltaSym H₀) (f := fiberDeltaSym H₀ t₀) v
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
      simp only [fiberDeltaSym, BoundedBorelFunction.ofFunction_apply]
      exact (Complex.norm_exp_ofReal_mul_I _).le)
    (Eventually.of_forall fun z ↦ by
      simp only [fiberDeltaSym, BoundedBorelFunction.ofFunction_apply]
      exact (by fun_prop : Continuous (fun t : ℝ ↦
        Complex.exp (↑(t * Real.log ((2 - z.val.re) / z.val.re)) * Complex.I))).continuousAt)
  change Tendsto (fun t : ℝ ↦ (H₀.borelCalculus (fiberDeltaSym H₀ t)) v)
    (𝓝 t₀) (𝓝 ((H₀.borelCalculus (fiberDeltaSym H₀ t₀)) v))
  simpa only [H₀.integral_spectralPVM] using hlim

private lemma fiberDelta_mul_cfc_spec {H₀ : E →L[ℂ] E} (hH₀ : IsSelfAdjoint H₀)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (f : ℝ → ℝ) (hf : Continuous f)
    (hsupp : ∀ s : ℝ, f s ≠ 0 → ε ≤ s ∧ s ≤ 2 - ε) (t : ℝ) :
    fiberDelta H₀ hH₀ t * cfc f H₀ =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • cfc (clampedModLog ε) H₀) * cfc f H₀ := by
  let _ : IsStarNormal H₀ := hH₀.isStarNormal
  have hcl_cont : Continuous (clampedModLog ε) := by
    have hc : Continuous (fun s : ℝ ↦ max ε (min (2 - ε) s)) := by fun_prop
    refine Real.continuousOn_log.comp_continuous ((continuous_const.sub hc).div hc fun s ↦
      (lt_of_lt_of_le hε0 (le_max_left _ _)).ne') fun s ↦ ?_
    have hlo : 0 < max ε (min (2 - ε) s) := lt_of_lt_of_le hε0 (le_max_left _ _)
    have hhi : max ε (min (2 - ε) s) ≤ 2 - ε := max_le (by linarith) (min_le_left _ _)
    exact (div_pos (by linarith) hlo).ne'
  let fC : C(spectrum ℂ H₀, ℂ) := ⟨fun z ↦ (f z.val.re : ℂ), by fun_prop⟩
  let gC : C(spectrum ℂ H₀, ℂ) := ⟨fun z ↦ (clampedModLog ε z.val.re : ℂ), by fun_prop⟩
  have hf_eq : cfc f H₀ = H₀.borelCalculus (BoundedBorelFunction.ofContinuousMap fC) :=
    cfc_eq_borelCalculus hH₀ f hf
  have hg_eq : cfc (clampedModLog ε) H₀ = cfcHom (R := ℂ) hH₀.isStarNormal gC := by
    rw [cfc_eq_borelCalculus hH₀ _ hcl_cont, H₀.borelCalculus_ofContinuousMap]
  have hball : ((Complex.I * (t : ℂ)) • gC) ∈
      Metric.eball (0 : C(spectrum ℂ H₀, ℂ))
        (NormedSpace.expSeries ℂ C(spectrum ℂ H₀, ℂ)).radius :=
    Metric.mem_eball.mpr
      ((NormedSpace.expSeries_radius_eq_top ℂ
        C(spectrum ℂ H₀, ℂ)).symm ▸ edist_lt_top _ _)
  have hexp_eq :
      NormedSpace.exp ((Complex.I * (t : ℂ)) • cfc (clampedModLog ε) H₀) =
      H₀.borelCalculus (BoundedBorelFunction.ofContinuousMap
        (NormedSpace.exp ((Complex.I * (t : ℂ)) • gC))) := by
    rw [hg_eq, ← map_smul (cfcHom (R := ℂ) hH₀.isStarNormal),
      ← NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (cfcHom (R := ℂ) hH₀.isStarNormal)
        (cfcHom_continuous (R := ℂ) hH₀.isStarNormal) ((Complex.I * (t : ℂ)) • gC) hball,
      H₀.borelCalculus_ofContinuousMap]
  rw [hf_eq, hexp_eq]
  change H₀.borelCalculus (fiberDeltaSym H₀ t) *
      H₀.borelCalculus (BoundedBorelFunction.ofContinuousMap fC) =
    H₀.borelCalculus (BoundedBorelFunction.ofContinuousMap
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • gC))) *
      H₀.borelCalculus (BoundedBorelFunction.ofContinuousMap fC)
  rw [← map_mul H₀.borelCalculus, ← map_mul H₀.borelCalculus]
  congr 1; ext z
  have hsym_z : fiberDeltaSym H₀ t z =
      Complex.exp (↑(t * Real.log ((2 - z.val.re) / z.val.re)) * Complex.I) :=
    BoundedBorelFunction.ofFunction_apply _ _ _ z
  simp only [mul_apply, hsym_z, BoundedBorelFunction.ofContinuousMap_apply,
    fC, ContinuousMap.coe_mk]
  by_cases hfz : f z.val.re = 0
  · simp [hfz]
  · have ⟨hlo, hhi⟩ := hsupp z.val.re hfz
    have hclamp : max ε (min (2 - ε) z.val.re) = z.val.re := by
      rw [min_eq_right hhi, max_eq_right hlo]
    have heval_cont : Continuous (fun h : C(spectrum ℂ H₀, ℂ) ↦ h z) :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun f₁ f₂ ↦ by
        simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm (f₁ - f₂) z).continuous
    have heval : (NormedSpace.exp ((Complex.I * (t : ℂ)) • gC)) z =
        Complex.exp ((Complex.I * (t : ℂ)) * gC z) := by
      have hmap := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ)
        (ContinuousMap.evalAlgHom ℂ ℂ z) heval_cont
        ((Complex.I * (t : ℂ)) • gC) hball
      simpa [Complex.exp_eq_exp_ℂ] using hmap
    rw [heval]
    have hg_z : gC z = (Real.log ((2 - max ε (min (2 - ε) z.val.re)) /
        max ε (min (2 - ε) z.val.re)) : ℂ) := rfl
    rw [hg_z, hclamp]
    exact congrArg (· * (f z.val.re : ℂ)) (congrArg Complex.exp (by push_cast; ring))

end FiberDelta

private noncomputable def modBump (m : ℕ) (s : ℝ) : ℝ :=
  max 0 (min 1 ((min s (2 - s) - (2 * (m + 2 : ℝ))⁻¹) / (2 * (m + 2 : ℝ))⁻¹))

@[continuity, fun_prop]
private lemma modBump_cont (m : ℕ) : Continuous (modBump m) := by
  unfold modBump; fun_prop

private lemma modBump_bounds (m : ℕ) (s : ℝ) : 0 ≤ modBump m s ∧ modBump m s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma modBump_supp (m : ℕ) (s : ℝ) (hs : modBump m s ≠ 0) :
    (2 * (m + 2 : ℝ))⁻¹ ≤ s ∧ s ≤ 2 - (2 * (m + 2 : ℝ))⁻¹ := by
  have hε0 : (0 : ℝ) < (2 * (m + 2 : ℝ))⁻¹ := by positivity
  have hpos : 0 < modBump m s := lt_of_le_of_ne (modBump_bounds m s).1 (Ne.symm hs)
  have hpos1 : 0 < (min s (2 - s) - (2 * (m + 2 : ℝ))⁻¹) / (2 * (m + 2 : ℝ))⁻¹ := by
    by_contra hle; push Not at hle
    have h0 : modBump m s = 0 := by
      dsimp only [modBump]; rw [max_eq_left ((min_le_right _ _).trans hle)]
    linarith
  have hmin_gt : (2 * (m + 2 : ℝ))⁻¹ < min s (2 - s) := by
    rw [lt_div_iff₀ hε0, zero_mul] at hpos1; linarith
  exact ⟨(lt_min_iff.mp hmin_gt).1.le, by linarith [(lt_min_iff.mp hmin_gt).2]⟩

omit [SeparableSpace K] in
private lemma cfc_modBump_eq_borel {H_mod : K →L[ℂ] K} [IsStarNormal H_mod]
    (hH_sa : IsSelfAdjoint H_mod) (m : ℕ) :
    cfc (modBump m) H_mod = H_mod.borelCalculus (BoundedBorelFunction.ofContinuousMap
      ⟨fun z : spectrum ℂ H_mod ↦ (modBump m z.val.re : ℂ), by fun_prop⟩) := by
  rw [cfc_real_eq_complex (modBump m) hH_sa,
    ← H_mod.borelCalculus_ofContinuousMap_domRestrict
      (fun z : ℂ ↦ (modBump m z.re : ℂ)) (by fun_prop)]
  rfl

omit [SeparableSpace K] in
private lemma modBump_hae_open (H_mod : K →L[ℂ] K) [IsStarNormal H_mod]
    (hH_sa : IsSelfAdjoint H_mod)
    (hH_spec : ∀ s ∈ spectrum ℝ H_mod, 0 ≤ s ∧ s ≤ 2)
    (hH_inj : ∀ u : K, H_mod u = 0 → u = 0)
    (hH2_inj : ∀ u : K, ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) u = 0 → u = 0) :
    ∀ᶠ z in H_mod.spectralPVM.ae, 0 < z.val.re ∧ z.val.re < 2 := by
  classical
  have hre_m : Measurable (fun z : spectrum ℂ H_mod ↦ z.val.re) :=
    Complex.continuous_re.measurable.comp continuous_subtypeVal.measurable
  let Z0 : Set (spectrum ℂ H_mod) := {z | z.val.re = 0}
  let Z2 : Set (spectrum ℂ H_mod) := {z | z.val.re = 2}
  have hZ0_m : MeasurableSet Z0 := measurableSet_eq_fun hre_m measurable_const
  have hZ2_m : MeasurableSet Z2 := measurableSet_eq_fun hre_m measurable_const
  have hspec_bd : ∀ z : spectrum ℂ H_mod,
      z.val.im = 0 ∧ 0 ≤ z.val.re ∧ z.val.re ≤ 2 := fun z ↦
    ⟨hH_sa.mem_spectrum_eq_re z.property ▸ Complex.ofReal_im _,
      hH_spec z.val.re
        ((spectrum.algebraMap_mem_iff ℝ).mp (hH_sa.mem_spectrum_eq_re z.property ▸ z.property))⟩
  have hZ0_zero : H_mod.spectralPVM.proj Z0 hZ0_m = 0 := by
    have hmul : H_mod * H_mod.spectralPVM.proj Z0 hZ0_m = 0 := by
      rw [show H_mod * H_mod.spectralPVM.proj Z0 hZ0_m =
            H_mod.borelCalculus (H_mod.spectrumId * BoundedBorelFunction.indicator Z0 hZ0_m 1) by
          rw [map_mul H_mod.borelCalculus, H_mod.borelCalculus_spectrumId,
            H_mod.borelCalculus_indicator], ← map_zero H_mod.borelCalculus]
      refine congrArg H_mod.borelCalculus ?_
      ext z; by_cases hz : z ∈ Z0
      · have hz0 : z.val = 0 := Complex.ext hz (hspec_bd z).1
        simp [hz, hz0]
      · simp [hz]
    ext1 u; refine hH_inj _ (congr($hmul u))
  have hZ2_zero : H_mod.spectralPVM.proj Z2 hZ2_m = 0 := by
    have hmul :
        ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) * H_mod.spectralPVM.proj Z2 hZ2_m = 0 := by
      have hsub_bc : (2 : ℝ) • (1 : K →L[ℂ] K) - H_mod =
          H_mod.borelCalculus ((2 : ℂ) • 1 - H_mod.spectrumId) := by
        rw [map_sub H_mod.borelCalculus, map_smul H_mod.borelCalculus,
          map_one H_mod.borelCalculus, H_mod.borelCalculus_spectrumId]; rfl
      rw [hsub_bc, ← H_mod.borelCalculus_indicator hZ2_m, ← map_mul H_mod.borelCalculus,
          ← map_zero H_mod.borelCalculus]
      refine congrArg H_mod.borelCalculus ?_
      ext z; by_cases hz : z ∈ Z2
      · have hz2 : z.val = 2 := Complex.ext hz (hspec_bd z).1
        simp [hz, hz2]
      · simp [hz]
    ext1 u; refine hH2_inj _ (congr($hmul u))
  filter_upwards [(H_mod.spectralPVM.proj_eq_zero_iff_compl_mem_ae Z0 hZ0_m).mp hZ0_zero,
    (H_mod.spectralPVM.proj_eq_zero_iff_compl_mem_ae Z2 hZ2_m).mp hZ2_zero] with z h0 h2
  exact ⟨lt_of_le_of_ne (hspec_bd z).2.1 (Ne.symm h0),
    lt_of_le_of_ne (hspec_bd z).2.2 h2⟩

omit [SeparableSpace K] in
private lemma modBump_tendsto (H_mod : K →L[ℂ] K) (hH_sa : IsSelfAdjoint H_mod)
    (hH_spec : ∀ s ∈ spectrum ℝ H_mod, 0 ≤ s ∧ s ≤ 2)
    (hH_inj : ∀ u : K, H_mod u = 0 → u = 0)
    (hH2_inj : ∀ u : K, ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) u = 0 → u = 0) (v : K) :
    Tendsto (fun m : ℕ ↦ cfc (modBump m) H_mod v) atTop (𝓝 v) := by
  have _ : IsStarNormal H_mod := hH_sa.isStarNormal
  let F : ℕ → BoundedBorelFunction (spectrum ℂ H_mod) := fun m ↦
    BoundedBorelFunction.ofContinuousMap ⟨fun z ↦ (modBump m z.val.re : ℂ), by fun_prop⟩
  have hae_open := modBump_hae_open H_mod hH_sa hH_spec hH_inj hH2_inj
  have hpt_ae : ∀ᶠ z in H_mod.spectralPVM.ae,
      Tendsto (fun m : ℕ ↦ F m z) atTop
        (𝓝 ((1 : BoundedBorelFunction (spectrum ℂ H_mod)) z)) := by
    filter_upwards [hae_open] with z ⟨h0, h2⟩
    have hm_pos : 0 < min z.val.re (2 - z.val.re) := lt_min h0 (by linarith)
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hm_pos
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with m hm
    simp only [F, BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.coe_mk, one_apply]
    have hε0 : (0 : ℝ) < (2 * (m + 2 : ℝ))⁻¹ := by positivity
    have h2ε : 2 * (2 * (m + 2 : ℝ))⁻¹ ≤ min z.val.re (2 - z.val.re) := by
      have h1 : 2 * (2 * ((m : ℝ) + 2))⁻¹ = 1 / ((m : ℝ) + 2) := by field_simp
      rw [h1]
      have hle : 1 / ((m : ℝ) + 2) ≤ 1 / ((N₀ : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hcast : (N₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      exact hle.trans hN₀.le
    have hge1 : 1 ≤ (min z.val.re (2 - z.val.re) - (2 * (m + 2 : ℝ))⁻¹) /
        (2 * (m + 2 : ℝ))⁻¹ := by
      rw [one_le_div hε0]; linarith
    have hval : modBump m z.val.re = 1 := by
      dsimp only [modBump]; rw [min_eq_left hge1, max_eq_right zero_le_one]
    rw [hval, Complex.ofReal_one]
  have hlim := H_mod.spectralPVM.tendsto_integral_apply_filter_of_dominated_convergence (M := 1)
    (l := atTop) (F := F) (f := (1 : BoundedBorelFunction (spectrum ℂ H_mod))) v
    (Eventually.of_forall fun m ↦ Eventually.of_forall fun z ↦ by
      simp only [F, BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.coe_mk,
        Complex.norm_real, Real.norm_of_nonneg (modBump_bounds m z.val.re).1]
      exact (modBump_bounds m z.val.re).2)
    (H_mod.spectralPVM.ae_diag_of_ae v hpt_ae)
  have hF_eq (m : ℕ) : H_mod.spectralPVM.integral (F m) v = cfc (modBump m) H_mod v := by
    rw [H_mod.integral_spectralPVM, cfc_modBump_eq_borel hH_sa m]
  have h1_eq :
      H_mod.spectralPVM.integral (1 : BoundedBorelFunction (spectrum ℂ H_mod)) v = v := by
    rw [H_mod.integral_spectralPVM, map_one H_mod.borelCalculus]; rfl
  simpa only [h1_eq, hF_eq] using hlim

private lemma ae_fiberDelta_eq_disintOp_aux (sk : CountableSkeleton K N)
    (H_mod : K →L[ℂ] K) (U_mod : ℝ → K →L[ℂ] K)
    (hH_sa : IsSelfAdjoint H_mod) (hH_nn : 0 ≤ H_mod) (hH_le : H_mod ≤ (2 : ℝ) • 1)
    (hH_spec : ∀ s ∈ spectrum ℝ H_mod, 0 ≤ s ∧ s ≤ 2)
    (hH_inj : ∀ u : K, H_mod u = 0 → u = 0)
    (hH2_inj : ∀ u : K, ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) u = 0 → u = 0)
    (hH_comm : ∀ n, H_mod * sk.z n = sk.z n * H_mod)
    (hU_comm : ∀ t n, U_mod t * sk.z n = sk.z n * U_mod t)
    (hU_spec : ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ (f : ℝ → ℝ), Continuous f →
      (∀ s : ℝ, f s ≠ 0 → ε ≤ s ∧ s ≤ 2 - ε) → ∀ t : ℝ,
      U_mod t * cfc f H_mod =
        NormedSpace.exp ((Complex.I * (t : ℂ)) • cfc (clampedModLog ε) H_mod) * cfc f H_mod) :
    ∀ᵐ x ∂skMeasure sk,
      ∃ hx_sa : IsSelfAdjoint (disintOp sk H_mod x),
        ∀ q : ℚ,
          fiberDelta (disintOp sk H_mod x) hx_sa (q : ℝ) = disintOp sk (U_mod (q : ℝ)) x := by
  let ε : ℕ → ℝ := fun m ↦ (2 * (m + 2 : ℝ))⁻¹
  have hε_pos (m : ℕ) : 0 < ε m := by dsimp only [ε]; positivity
  have hε_lt (m : ℕ) : ε m < 1 := by dsimp only [ε]; rw [inv_lt_one_iff₀]; right; linarith
  have hfast_ex : ∀ j : ℕ, ∃ m : ℕ,
      ∀ k ≤ j, ‖(cfc (modBump m) H_mod - 1) (sk.v₀ k)‖ ^ 2 ≤ (1 / 16 : ℝ) ^ j :=
    fun j ↦ by
    have hev : ∀ k ∈ Finset.range (j + 1), ∀ᶠ m in atTop,
        ‖(cfc (modBump m) H_mod - 1) (sk.v₀ k)‖ ^ 2 ≤ (1 / 16 : ℝ) ^ j := fun k _ ↦ by
      have ht : Tendsto (fun m ↦ ‖cfc (modBump m) H_mod (sk.v₀ k) - sk.v₀ k‖ ^ 2)
          atTop (𝓝 0) :=
        by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp
          (modBump_tendsto H_mod hH_sa hH_spec hH_inj hH2_inj (sk.v₀ k))).pow 2
      exact ht.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < (1 / 16 : ℝ) ^ j))
    obtain ⟨m, hm⟩ := ((Finset.eventually_all (Finset.range (j + 1))).mpr hev).exists
    exact ⟨m, fun k hk ↦ hm k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩
  choose M hM using hfast_ex
  have hcfc_comm : ∀ (g : ℝ → ℝ) (hg : Continuous g) (n : ℕ),
      cfc g H_mod * sk.z n = sk.z n * cfc g H_mod := fun g hg n ↦ by
    let _ : IsStarNormal H_mod := hH_sa.isStarNormal
    have hcomm : Commute (sk.z n) H_mod := (hH_comm n).symm
    have hspec := ((H_mod.forall_commute_borelCalculus_iff (sk.z n)).mpr hcomm
      (BoundedBorelFunction.ofContinuousMap
        ⟨fun z : spectrum ℂ H_mod ↦ (g z.val.re : ℂ), by fun_prop⟩)).eq
    rw [cfc_eq_borelCalculus hH_sa g hg]
    exact hspec.symm
  have hcl_cont (m : ℕ) : Continuous (clampedModLog (ε m)) := by
    have hc : Continuous (fun s : ℝ ↦ max (ε m) (min (2 - ε m) s)) := by fun_prop
    refine Real.continuousOn_log.comp_continuous ((continuous_const.sub hc).div hc fun s ↦
      (lt_of_lt_of_le (hε_pos m) (le_max_left _ _)).ne') fun s ↦ ?_
    have hlo : 0 < max (ε m) (min (2 - ε m) s) := lt_of_lt_of_le (hε_pos m) (le_max_left _ _)
    have hhi : max (ε m) (min (2 - ε m) s) ≤ 2 - ε m :=
      max_le (by linarith [hε_lt m]) (min_le_left _ _)
    exact (div_pos (by linarith [hε_pos m, hhi]) hlo).ne'
  have hsot := ae_disintOp_sot_tendsto sk (fun j ↦ cfc (modBump (M j)) H_mod) 1
    (fun j n ↦ hcfc_comm (modBump (M j)) (modBump_cont (M j)) n) (fun _ ↦ by simp) 1
    (fun j ↦ by
      refine norm_cfc_le zero_le_one fun s _ ↦ ?_
      rw [Real.norm_of_nonneg (modBump_bounds (M j) s).1]
      exact (modBump_bounds (M j) s).2)
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun m j hmj ↦ by simpa using hM j m hmj)
  have hHx_sa : ∀ᵐ x ∂skMeasure sk, IsSelfAdjoint (disintOp sk H_mod x) := by
    filter_upwards [disintOp_star sk H_mod hH_comm] with x hx
    rw [IsSelfAdjoint, ← hx, hH_sa.star_eq]
  have hdis_bump : ∀ j, ∀ᵐ x ∂skMeasure sk,
      disintOp sk (cfc (modBump (M j)) H_mod) x = cfc (modBump (M j)) (disintOp sk H_mod x) :=
    fun j ↦ disintOp_cfc_real sk H_mod hH_sa hH_nn hH_le hH_comm _ (modBump_cont (M j))
  have hdis_log : ∀ j, ∀ᵐ x ∂skMeasure sk,
      disintOp sk (cfc (clampedModLog (ε (M j))) H_mod) x =
        cfc (clampedModLog (ε (M j))) (disintOp sk H_mod x) :=
    fun j ↦ disintOp_cfc_real sk H_mod hH_sa hH_nn hH_le hH_comm _ (hcl_cont (M j))
  have hspec_eq : ∀ (q : ℚ) (j : ℕ), ∀ᵐ x ∂skMeasure sk,
      disintOp sk (U_mod (q : ℝ)) x * cfc (modBump (M j)) (disintOp sk H_mod x) =
        NormedSpace.exp ((Complex.I * (q : ℂ)) •
            cfc (clampedModLog (ε (M j))) (disintOp sk H_mod x)) *
          cfc (modBump (M j)) (disintOp sk H_mod x) := by
    intro q j
    let A := (Complex.I * (q : ℂ)) • cfc (clampedModLog (ε (M j))) H_mod
    have hA_comm : ∀ n, A * sk.z n = sk.z n * A := fun n ↦ by
      dsimp only [A]
      rw [smul_mul_assoc, mul_smul_comm, hcfc_comm _ (hcl_cont (M j)) n]
    have hexpA_comm : ∀ n, NormedSpace.exp A * sk.z n = sk.z n * NormedSpace.exp A := fun n ↦ by
      have hL : Continuous (fun T : K →L[ℂ] K ↦ T * sk.z n) :=
        continuous_id.mul continuous_const
      have hR : Continuous (fun T : K →L[ℂ] K ↦ sk.z n * T) :=
        continuous_const.mul continuous_id
      have hpow_comm : ∀ k : ℕ, A ^ k * sk.z n = sk.z n * A ^ k := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, mul_assoc, hA_comm n, ← mul_assoc, ih, mul_assoc]
      have hS_comm : ∀ m,
          (∑ k ∈ Finset.range m, ((Nat.factorial k : ℂ)⁻¹) • (A ^ k)) * sk.z n =
          sk.z n *
            (∑ k ∈ Finset.range m, ((Nat.factorial k : ℂ)⁻¹) • (A ^ k)) := fun m ↦ by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_mul_assoc, mul_smul_comm, hpow_comm k]
      have hlim : Tendsto
          (fun m ↦ ∑ k ∈ Finset.range m, ((Nat.factorial k : ℂ)⁻¹) • (A ^ k))
          atTop (𝓝 (NormedSpace.exp A)) := by
        rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
        simpa only [NormedSpace.expSeries_apply_eq] using
          (NormedSpace.expSeries_summable (𝕂 := ℂ) A).hasSum.tendsto_sum_nat
      exact tendsto_nhds_unique (hL.continuousAt.tendsto.comp hlim)
        ((hR.continuousAt.tendsto.comp hlim).congr fun m ↦ (hS_comm m).symm)
    have hglob : U_mod (q : ℝ) * cfc (modBump (M j)) H_mod =
        NormedSpace.exp A * cfc (modBump (M j)) H_mod :=
      hU_spec (ε (M j)) (hε_pos (M j)) (hε_lt (M j))
        (modBump (M j)) (modBump_cont (M j)) (modBump_supp (M j)) (q : ℝ)
    filter_upwards [disintOp_mul sk (cfc (modBump (M j)) H_mod) (U_mod (q : ℝ))
        (hcfc_comm _ (modBump_cont (M j))) (hU_comm (q : ℝ)),
      disintOp_mul sk (cfc (modBump (M j)) H_mod) (NormedSpace.exp A)
        (hcfc_comm _ (modBump_cont (M j))) hexpA_comm,
      disintOp_exp sk A hA_comm,
      disintOp_smul sk (Complex.I * (q : ℂ)) (cfc (clampedModLog (ε (M j))) H_mod)
        (hcfc_comm _ (hcl_cont (M j))),
      hdis_bump j, hdis_log j] with x hm1 hm2 hexp hsm hb hl
    rw [← hb, ← hm1, hglob, hm2, hexp]
    dsimp only [A]; rw [hsm, hl]
  filter_upwards [hHx_sa, hsot, disintOp_one sk, ae_all_iff.mpr hdis_bump,
    ae_all_iff.mpr fun p : ℚ × ℕ ↦ hspec_eq p.1 p.2]
    with x hx_sa hx_sot hx_one hx_bump hx_spec
  refine ⟨hx_sa, fun q ↦ ?_⟩
  ext1 v
  have hLHS : Tendsto (fun j ↦ (disintOp sk (U_mod (q : ℝ)) x *
      cfc (modBump (M j)) (disintOp sk H_mod x)) v) atTop
      (𝓝 (disintOp sk (U_mod (q : ℝ)) x v)) := by
    have hbv :
        Tendsto (fun j ↦ cfc (modBump (M j)) (disintOp sk H_mod x) v) atTop (𝓝 v) := by
      have h := hx_sot v
      simp_rw [hx_one] at h
      refine h.congr fun j ↦ ?_; rw [hx_bump j]
    exact (disintOp sk (U_mod (q : ℝ)) x).continuous.continuousAt.tendsto.comp hbv
  have hRHS : Tendsto (fun j ↦ (fiberDelta (disintOp sk H_mod x) hx_sa (q : ℝ) *
      cfc (modBump (M j)) (disintOp sk H_mod x)) v) atTop
      (𝓝 (fiberDelta (disintOp sk H_mod x) hx_sa (q : ℝ) v)) := by
    have hbv :
        Tendsto (fun j ↦ cfc (modBump (M j)) (disintOp sk H_mod x) v) atTop (𝓝 v) := by
      have h := hx_sot v
      simp_rw [hx_one] at h
      refine h.congr fun j ↦ ?_; rw [hx_bump j]
    exact (fiberDelta (disintOp sk H_mod x) hx_sa (q : ℝ)).continuous.continuousAt.tendsto.comp
      hbv
  have heq_j : ∀ j : ℕ,
      (disintOp sk (U_mod (q : ℝ)) x * cfc (modBump (M j)) (disintOp sk H_mod x)) v =
      (fiberDelta (disintOp sk H_mod x) hx_sa (q : ℝ) *
        cfc (modBump (M j)) (disintOp sk H_mod x)) v := fun j ↦ by
    have h1 := hx_spec (q, j)
    have h2 := fiberDelta_mul_cfc_spec hx_sa (ε (M j)) (hε_pos (M j)) (hε_lt (M j))
      (modBump (M j)) (modBump_cont (M j)) (modBump_supp (M j)) (q : ℝ)
    exact congrArg (fun T : fiberSubspace sk x →L[ℂ] fiberSubspace sk x ↦ T v)
      (h1.trans h2.symm)
  exact tendsto_nhds_unique (hRHS.congr fun j ↦ (heq_j j).symm) hLHS

lemma ae_fiberDelta_eq_disintOp (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep : N.commutant.IsCyclicVector Ω) :
    let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep
    let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep
    ∀ᵐ x ∂skMeasure sk,
      ∃ hx_sa : IsSelfAdjoint (disintOp sk H_mod x),
        ∀ q : ℚ,
          fiberDelta (disintOp sk H_mod x) hx_sa (q : ℝ) = disintOp sk (U_mod (q : ℝ)) x := by
  intro H_mod U_mod
  exact ae_fiberDelta_eq_disintOp_aux sk H_mod U_mod
    (tomitaH_isSelfAdjoint N Ω hΩ_cyc hΩ_sep)
    (tomitaH_nonneg N Ω hΩ_cyc hΩ_sep)
    (tomitaH_le_two N Ω hΩ_cyc hΩ_sep)
    (fun s hs ↦ tomitaH_spectrum_subset N Ω hΩ_cyc hΩ_sep hs)
    (fun u hu ↦ tomitaH_injective N Ω hΩ_cyc hΩ_sep (by simpa [map_zero] using hu))
    (fun u hu ↦ two_sub_tomitaH_injective N Ω hΩ_cyc hΩ_sep (by simpa [map_zero] using hu))
    (fun n ↦ (central_comm_tomitaH N Ω hΩ_cyc hΩ_sep (sk.hz_mem n)
      (mem_commutant_iff.mpr fun a ha ↦ (sk.hz_cent n a ha).symm)
      (sk.hz_proj n).isSelfAdjoint).symm)
    (fun t n ↦ (central_comm_tomitaDeltaPow N Ω hΩ_cyc hΩ_sep (sk.hz_mem n)
      (mem_commutant_iff.mpr fun a ha ↦ (sk.hz_cent n a ha).symm)
      (sk.hz_proj n).isSelfAdjoint t).symm)
    (tomitaDeltaPow_mul_cfc_spec N Ω hΩ_cyc hΩ_sep)

lemma ae_fiberDelta_conj_mem_fiberAlg (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep : N.commutant.IsCyclicVector Ω) :
    let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep
    ∀ᵐ x ∂skMeasure sk,
      ∃ hx_sa : IsSelfAdjoint (disintOp sk H_mod x),
        ∀ (t : ℝ) (y : fiberSubspace sk x →L[ℂ] fiberSubspace sk x),
          y ∈ fiberAlg (sk := sk) x →
          fiberDelta (disintOp sk H_mod x) hx_sa t * y *
            fiberDelta (disintOp sk H_mod x) hx_sa (-t) ∈ fiberAlg (sk := sk) x := by
  intro H_mod
  let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep
  have hU_comm : ∀ t n, U_mod t * sk.z n = sk.z n * U_mod t := fun t n ↦
    (central_comm_tomitaDeltaPow N Ω hΩ_cyc hΩ_sep (sk.hz_mem n)
      (mem_commutant_iff.mpr fun a ha ↦ (sk.hz_cent n a ha).symm)
      (sk.hz_proj n).isSelfAdjoint t).symm
  have hconj_q_a : ∀ (q : ℚ) (a : ℕ), ∀ᵐ x ∂skMeasure sk,
      disintOp sk (U_mod (q : ℝ)) x * disintOp sk (sk.a₀ a) x *
          disintOp sk (U_mod (-(q : ℝ))) x ∈ fiberAlg (sk := sk) x := fun q a ↦ by
    have ha_comm : ∀ n, sk.a₀ a * sk.z n = sk.z n * sk.a₀ a := fun n ↦
      (sk.hz_cent n (sk.a₀ a) (sk.ha₀_mem a)).symm
    have hUa_comm : ∀ n, (U_mod (q : ℝ) * sk.a₀ a) * sk.z n =
        sk.z n * (U_mod (q : ℝ) * sk.a₀ a) := fun n ↦ by
      rw [mul_assoc, ha_comm n, ← mul_assoc, hU_comm (q : ℝ) n, mul_assoc]
    have hmem_N : U_mod (q : ℝ) * sk.a₀ a * U_mod (-(q : ℝ)) ∈ N :=
      tomita_modular_group_mem N Ω hΩ_cyc hΩ_sep (q : ℝ) (sk.ha₀_mem a)
    filter_upwards [disintOp_mem_fiberAlg sk _ hmem_N,
      disintOp_mul sk (U_mod (-(q : ℝ))) (U_mod (q : ℝ) * sk.a₀ a)
        (hU_comm (-(q : ℝ))) hUa_comm,
      disintOp_mul sk (sk.a₀ a) (U_mod (q : ℝ)) ha_comm (hU_comm (q : ℝ))]
      with x hx_mem hm1 hm2
    rwa [← hm2, ← hm1]
  filter_upwards [ae_goodFiber sk, ae_fiberDelta_eq_disintOp sk Ω hΩ_cyc hΩ_sep,
    ae_all_iff.mpr fun p : ℚ × ℕ ↦ hconj_q_a p.1 p.2,
    ae_all_iff.mpr fun a : ℕ ↦ disintOp_fiberOp sk a]
    with x hgood ⟨hx_sa, hx_q⟩ hx_conj hx_fib
  refine ⟨hx_sa, fun t y hy ↦ ?_⟩
  let Ux := fiberDelta (disintOp sk H_mod x) hx_sa
  have hx_gen_q : ∀ (q : ℚ) (a : ℕ),
      Ux (q : ℝ) * fiberOp sk x hgood a * Ux (-(q : ℝ)) ∈ fiberAlg (sk := sk) x := by
    intro q a
    obtain ⟨hg, hfa⟩ := hx_fib a
    have hq := hx_conj (q, a)
    dsimp only at hq
    have hq1 : disintOp sk (U_mod (q : ℝ)) x = Ux (q : ℝ) := (hx_q q).symm
    have hq2 : disintOp sk (U_mod (-(q : ℝ))) x = Ux (-(q : ℝ)) := by
      have h := (hx_q (-q)).symm
      simpa using h
    rwa [hq1, hq2, hfa] at hq
  have hx_gen_t : ∀ (s : ℝ) (a : ℕ),
      Ux s * fiberOp sk x hgood a * Ux (-s) ∈ fiberAlg (sk := sk) x := fun s a ↦ by
    have hq_ex : ∀ k : ℕ, ∃ q : ℚ, dist (q : ℝ) s < ((k : ℝ) + 1)⁻¹ := fun k ↦ by
      simpa [dist_comm] using Rat.denseRange_cast.exists_dist_lt s
        (inv_pos.mpr (by linarith : (0 : ℝ) < (k : ℝ) + 1))
    choose qseq hq_dist using hq_ex
    have hqseq : Tendsto (fun k : ℕ ↦ (qseq k : ℝ)) atTop (𝓝 s) := by
      refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
      refine ⟨N₀, fun k hk ↦ (hq_dist k).trans ?_⟩
      have h1 : ((k : ℝ) + 1)⁻¹ ≤ 1 / ((N₀ : ℝ) + 1) := by
        rw [one_div]
        exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
      exact h1.trans_lt hN₀
    have hneg_lim : Tendsto (fun k : ℕ ↦ (-(qseq k : ℝ))) atTop (𝓝 (-s)) := hqseq.neg
    have hnorm_U : ∀ r : ℝ, ‖Ux r‖ ≤ 1 := fun r ↦ by
      have hu := (fiberDelta_unitary hx_sa r).2
      have hsq : ‖Ux r‖ * ‖Ux r‖ =
          ‖(1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x)‖ := by
        calc ‖Ux r‖ * ‖Ux r‖ = ‖star (Ux r) * Ux r‖ := CStarRing.norm_star_mul_self.symm
          _ = ‖(1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x)‖ := by rw [hu]
      have h1 : ‖(1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp
      nlinarith [norm_nonneg (Ux r)]
    have hsot_conj : ∀ v : fiberSubspace sk x,
        Tendsto (fun k ↦
            (Ux (qseq k : ℝ) * fiberOp sk x hgood a * Ux (-(qseq k : ℝ))) v) atTop
          (𝓝 ((Ux s * fiberOp sk x hgood a * Ux (-s)) v)) := fun v ↦ by
      have h1 : Tendsto (fun k ↦ fiberOp sk x hgood a (Ux (-(qseq k : ℝ)) v)) atTop
          (𝓝 (fiberOp sk x hgood a (Ux (-s) v))) :=
        (fiberOp sk x hgood a).continuous.continuousAt.tendsto.comp
          ((fiberDelta_continuous_apply hx_sa v).continuousAt.tendsto.comp hneg_lim)
      have h2 : Tendsto (fun k ↦ Ux (qseq k : ℝ) (fiberOp sk x hgood a (Ux (-s) v))) atTop
          (𝓝 (Ux s (fiberOp sk x hgood a (Ux (-s) v)))) :=
        (fiberDelta_continuous_apply hx_sa _).continuousAt.tendsto.comp hqseq
      have h3 : Tendsto (fun k ↦
          ‖Ux (qseq k : ℝ) (fiberOp sk x hgood a (Ux (-(qseq k : ℝ)) v) -
            fiberOp sk x hgood a (Ux (-s) v))‖) atTop (𝓝 0) := by
        have ht : Tendsto (fun k ↦ ‖fiberOp sk x hgood a (Ux (-(qseq k : ℝ)) v) -
            fiberOp sk x hgood a (Ux (-s) v)‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp h1
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        have hle := (Ux (qseq k : ℝ)).le_opNorm
          (fiberOp sk x hgood a (Ux (-(qseq k : ℝ)) v) -
            fiberOp sk x hgood a (Ux (-s) v))
        exact hle.trans (by simpa using mul_le_mul_of_nonneg_right (hnorm_U _) (norm_nonneg _))
      have h3' : Tendsto (fun k ↦
          Ux (qseq k : ℝ) (fiberOp sk x hgood a (Ux (-(qseq k : ℝ)) v)) -
          Ux (qseq k : ℝ) (fiberOp sk x hgood a (Ux (-s) v))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa only [← map_sub] using h3
      have hsum := h3'.add h2
      rw [zero_add] at hsum
      refine hsum.congr fun k ↦ ?_
      simp only [mul_apply_eq_comp, sub_add_cancel]
    rw [← SetLike.mem_coe, ← (fiberAlg (sk := sk) x).centralizer_centralizer]
    intro z hz
    ext1 v
    have hcomm_k : ∀ k : ℕ,
        z ((Ux (qseq k : ℝ) * fiberOp sk x hgood a * Ux (-(qseq k : ℝ))) v) =
        (Ux (qseq k : ℝ) * fiberOp sk x hgood a * Ux (-(qseq k : ℝ))) (z v) := fun k ↦ by
      have hcz : (Ux (qseq k : ℝ) * fiberOp sk x hgood a * Ux (-(qseq k : ℝ))) * z =
          z * (Ux (qseq k : ℝ) * fiberOp sk x hgood a * Ux (-(qseq k : ℝ))) :=
        hz _ (hx_gen_q (qseq k) a)
      exact (congrArg (fun T : fiberSubspace sk x →L[ℂ] fiberSubspace sk x ↦ T v) hcz).symm
    have hlim_eq : z ((Ux s * fiberOp sk x hgood a * Ux (-s)) v) =
        (Ux s * fiberOp sk x hgood a * Ux (-s)) (z v) :=
      tendsto_nhds_unique (z.continuous.continuousAt.tendsto.comp (hsot_conj v))
        ((hsot_conj (z v)).congr fun k ↦ (hcomm_k k).symm)
    exact hlim_eq
  have hinv_l : Ux t * Ux (-t) = 1 := by
    have hu := (fiberDelta_unitary hx_sa t).1
    rwa [fiberDelta_star hx_sa] at hu
  have hinv_r : Ux (-t) * Ux t = 1 := by
    have hu := (fiberDelta_unitary hx_sa t).2
    rwa [fiberDelta_star hx_sa] at hu
  let M_conj : VonNeumannAlgebra (fiberSubspace sk x) :=
    { carrier := {w | Ux t * w * Ux (-t) ∈ fiberAlg (sk := sk) x}
      mul_mem' := fun {a b} ha hb ↦ by
        have hmul : Ux t * (a * b) * Ux (-t) =
            (Ux t * a * Ux (-t)) * (Ux t * b * Ux (-t)) := by
          calc Ux t * (a * b) * Ux (-t)
              = Ux t * a * 1 * b * Ux (-t) := by simp only [mul_one, mul_assoc]
            _ = Ux t * a * (Ux (-t) * Ux t) * b * Ux (-t) := by rw [hinv_r]
            _ = _ := by simp only [mul_assoc]
        change Ux t * (a * b) * Ux (-t) ∈ fiberAlg (sk := sk) x
        rw [hmul]
        exact (fiberAlg (sk := sk) x).mul_mem ha hb
      one_mem' := by
        change Ux t * 1 * Ux (-t) ∈ fiberAlg (sk := sk) x
        rw [mul_one, hinv_l]
        exact (fiberAlg (sk := sk) x).one_mem
      add_mem' := fun {a b} ha hb ↦ by
        change Ux t * (a + b) * Ux (-t) ∈ fiberAlg (sk := sk) x
        rw [mul_add, add_mul]
        exact (fiberAlg (sk := sk) x).add_mem ha hb
      zero_mem' := by
        change Ux t * 0 * Ux (-t) ∈ fiberAlg (sk := sk) x
        simp
      algebraMap_mem' := fun r ↦ by
        change Ux t * algebraMap ℂ _ r * Ux (-t) ∈ fiberAlg (sk := sk) x
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hinv_l,
          ← Algebra.algebraMap_eq_smul_one]
        exact (fiberAlg (sk := sk) x).algebraMap_mem r
      star_mem' := fun {a} ha ↦ by
        change Ux t * star a * Ux (-t) ∈ fiberAlg (sk := sk) x
        have hst : Ux t * star a * Ux (-t) = star (Ux t * a * Ux (-t)) := by
          rw [star_mul, star_mul, fiberDelta_star hx_sa, fiberDelta_star hx_sa, neg_neg,
            mul_assoc]
        rw [hst]
        exact star_mem ha
      centralizer_centralizer' := by
        ext w
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hw
          rw [← SetLike.mem_coe, ← (fiberAlg (sk := sk) x).centralizer_centralizer]
          intro z hz
          have hz_conj : Ux (-t) * z * Ux t ∈
              ({w | Ux t * w * Ux (-t) ∈ fiberAlg (sk := sk) x} :
                Set (fiberSubspace sk x →L[ℂ] fiberSubspace sk x)).centralizer := by
            intro a ha
            have hza : (Ux t * a * Ux (-t)) * z = z * (Ux t * a * Ux (-t)) := hz _ ha
            have h1 : (Ux (-t) * z * Ux t) * a =
                Ux (-t) * (z * (Ux t * a * Ux (-t))) * Ux t := by
              simp only [mul_assoc, hinv_r, mul_one]
            have h2 : Ux (-t) * ((Ux t * a * Ux (-t)) * z) * Ux t =
                a * (Ux (-t) * z * Ux t) := by
              simp only [mul_assoc]
              rw [← mul_assoc (Ux (-t)) (Ux t), hinv_r, one_mul]
            rw [h1, ← hza, h2]
          have hwy : (Ux (-t) * z * Ux t) * w = w * (Ux (-t) * z * Ux t) := hw _ hz_conj
          have h1 : Ux t * ((Ux (-t) * z * Ux t) * w) * Ux (-t) =
              z * (Ux t * w * Ux (-t)) := by
            simp only [mul_assoc]
            rw [← mul_assoc (Ux t) (Ux (-t)), hinv_l, one_mul]
          have h2 : Ux t * (w * (Ux (-t) * z * Ux t)) * Ux (-t) =
              (Ux t * w * Ux (-t)) * z := by
            simp only [mul_assoc, hinv_l, mul_one]
          rw [← h1, hwy, h2]
        · intro hw
          exact Set.subset_centralizer_centralizer hw }
  have hle : fiberAlg (sk := sk) x ≤ M_conj := by
    rw [fiberAlg_def]
    simp only [hgood, ↓reduceDIte]
    rw [adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact hx_gen_t t a
  exact hle hy

end FiberModularGroup

end VonNeumannAlgebra
