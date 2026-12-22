module

public import PaperLib.Analysis.SturmLiouville.FundamentalSolutions

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Terminal Solutions, Spectral Entirety, and Spatial Zero Finiteness

Reflection properties of the right-endpoint Dirichlet fundamental solution $T(\rho, x)$,
entire dependence of Carathéodory fundamental solutions and their derivatives on
$\rho \in \mathbb{C}$, and finiteness of spatial zero sets of nontrivial Carathéodory
solutions on $[0, L]$, proved under standard Lean axioms.

## Main declarations

* `SturmLiouville.isCaratheodorySol_termSol`, `SturmLiouville.termSol_right`,
  `SturmLiouville.termDeriv_right`, `SturmLiouville.termSol_zero_eq_neg_sinSol_right`,
  `SturmLiouville.termSol_neg_rho`, `SturmLiouville.termSol_im_eq_zero_of_sq_im_eq_zero`.
* `SturmLiouville.differentiable_cauchySol`, `SturmLiouville.differentiable_cauchySolDeriv`,
  `SturmLiouville.differentiable_phiSol`, `SturmLiouville.differentiable_sinSol`,
  `SturmLiouville.differentiable_phiDeriv`, `SturmLiouville.differentiable_sinDeriv`,
  `SturmLiouville.differentiable_termSol`, `SturmLiouville.differentiable_termDeriv`,
  `SturmLiouville.differentiable_expSol`, `SturmLiouville.differentiable_expDeriv`.
* `SturmLiouville.finite_zero_set_of_isCaratheodorySol`,
  `SturmLiouville.ae_ne_zero_of_isCaratheodorySol`.

## References

* Sergei A. Avdonin, Kira V. Khmelnytskaya, Vladislav V. Kravchenko, *Recovery of a potential on
  a quantum star graph from Weyl's matrix*, arXiv:2210.15536 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace SturmLiouville

/-! ### Private integration, reflection, and Cauchy derivative helpers -/

private lemma cosh_le_cosh_of_abs_le {a b : ℝ} (h : |a| ≤ |b|) : Real.cosh a ≤ Real.cosh b := by
  have h1 : 0 ≤ (Real.exp |b| - Real.exp |a|) * (1 - Real.exp (-(|a| + |b|))) :=
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have h_exp (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : (Real.exp |b| - Real.exp |a|) * (1 - Real.exp (-(|a| + |b|))) =
      (Real.exp |b| + Real.exp (-|b|)) - (Real.exp |a| + Real.exp (-|a|)) := by
    rw [neg_add, Real.exp_add]
    linear_combination -Real.exp (-|a|) * h_exp |b| + Real.exp (-|b|) * h_exp |a|
  rw [← Real.cosh_abs a, ← Real.cosh_abs b, Real.cosh_eq, Real.cosh_eq]
  linarith

private lemma measurePreserving_sub_left_Ioo {L : ℝ} :
    MeasurePreserving (fun u : ℝ ↦ L - u) (volume.restrict (Ioo 0 L))
      (volume.restrict (Ioo 0 L)) := by
  have hpre : (fun u : ℝ ↦ L - u) ⁻¹' Ioo 0 L = Ioo 0 L := by
    ext u; simp [mem_Ioo]
  have hsub : Measure.map (fun u : ℝ ↦ L - u) volume = volume :=
    (Measure.measurePreserving_sub_left volume L).map_eq
  have hmeas : Measurable (fun u : ℝ ↦ L - u) := measurable_const.sub measurable_id
  have hrm := Measure.restrict_map hmeas (measurableSet_Ioo (a := (0 : ℝ)) (b := L)) (μ := volume)
  refine ⟨hmeas, ?_⟩
  nth_rw 1 [← hpre]
  rw [← hrm, hsub]

private lemma memLp_reflect {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    MemLp (fun u : ℝ ↦ q (L - u)) 2 (volume.restrict (Ioo 0 L)) :=
  hq.comp_measurePreserving measurePreserving_sub_left_Ioo

private lemma integrableOn_Icc_of_memLp_two {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    IntegrableOn q (Icc 0 L) volume := by
  have hfin : Fact (volume (Ioo 0 L) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have h1 : IntegrableOn q (Ioo 0 L) volume := hq.integrable one_le_two
  rwa [integrableOn_Icc_iff_integrableOn_Ioo]

private lemma intervalIntegrable_q {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    IntervalIntegrable q volume a b := by
  have hIcc : IntegrableOn q (Icc 0 L) volume := integrableOn_Icc_of_memLp_two hq
  rw [intervalIntegrable_iff]
  exact hIcc.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb))

private lemma intervalIntegrable_q_complex {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    IntervalIntegrable (fun t ↦ (q t : ℂ)) volume a b := by
  have h := intervalIntegrable_q hq ha hb
  exact ⟨Complex.ofRealCLM.integrable_comp h.1, Complex.ofRealCLM.integrable_comp h.2⟩

private lemma hasSum_real_pow_div_factorial (R : ℝ) :
    HasSum (fun m : ℕ ↦ R ^ m / (m.factorial : ℝ)) (Real.exp R) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) R).congr_fun fun m ↦ ?_
  rfl

private lemma integral_mul_pow_primitive {f : ℝ → ℝ} {L x : ℝ}
    (hf : IntervalIntegrable f volume 0 L) (hx : x ∈ Icc 0 L) (m : ℕ) :
    (∫ t in (0 : ℝ)..x, f t * (∫ u in (0 : ℝ)..t, f u) ^ m) =
      (∫ u in (0 : ℝ)..x, f u) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  let F : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, f u
  induction m generalizing x with
  | zero =>
    simp only [pow_zero, mul_one, zero_add, pow_one, Nat.cast_one, div_one]
  | succ m ih =>
    have hsub_uIcc : uIcc 0 x ⊆ uIcc 0 L :=
      uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx.1 hx.2)
    have hfx : IntervalIntegrable f volume 0 x := hf.mono_set hsub_uIcc
    have hF_ac : AbsolutelyContinuousOnInterval F 0 x :=
      hfx.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have hF_ae : ∀ᵐ t, t ∈ uIoc 0 x → HasDerivAt F (f t) t := by
      filter_upwards [hfx.ae_hasDerivAt_integral] with t ht hmem
      exact ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
    let I_m : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, f u * F u ^ m
    have hint_m : IntervalIntegrable (fun u ↦ f u * F u ^ m) volume 0 x :=
      hfx.mul_continuousOn (hF_ac.continuousOn.pow m)
    have hIm_ac : AbsolutelyContinuousOnInterval I_m 0 x :=
      hint_m.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have hIm_ae : ∀ᵐ t, t ∈ uIoc 0 x → HasDerivAt I_m (f t * F t ^ m) t := by
      filter_upwards [hint_m.ae_hasDerivAt_integral] with t ht hmem
      exact ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
    have hibp := hIm_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hF_ac hIm_ae hF_ae
    have hIm_eq : ∀ t ∈ Icc 0 x, I_m t = F t ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := fun t ht ↦
      ih ⟨ht.1, ht.2.trans hx.2⟩
    have hIm0 : I_m 0 = 0 := by simp [I_m]
    have hF0 : F 0 = 0 := by simp [F]
    have hImx : I_m x = F x ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := hIm_eq x ⟨hx.1, le_rfl⟩
    have hleft : (∫ t in (0 : ℝ)..x, I_m t * f t) =
        (1 / ((m + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..x, f t * F t ^ (m + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.1] at ht
      rw [hIm_eq t ht, pow_succ]; ring
    have hright : (∫ t in (0 : ℝ)..x, (f t * F t ^ m) * F t) =
        ∫ t in (0 : ℝ)..x, f t * F t ^ (m + 1) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [pow_succ]; ring
    rw [hleft, hright, hImx, hIm0, hF0] at hibp
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have h1 : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) + 1 := by
      rw [hcast]; field_simp [hm1]; ring
    have hcomb : (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        (∫ t in (0 : ℝ)..x, f t * F t ^ (m + 1)) =
        F x ^ (m + 2) / ((m + 1 : ℕ) : ℝ) := by
      rw [h1]; linear_combination hibp
    calc ∫ t in (0 : ℝ)..x, f t * F t ^ (m + 1)
        = (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) *
            ((((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
              ∫ t in (0 : ℝ)..x, f t * F t ^ (m + 1)) := by field_simp [hm1, hm2]
      _ = (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * (F x ^ (m + 2) / ((m + 1 : ℕ) : ℝ)) := by
          rw [hcomb]
      _ = F x ^ (m + 2) / ((m + 2 : ℕ) : ℝ) := by field_simp [hm1, hm2]

private lemma isCaratheodorySol_with_sinDeriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    ContinuousOn (sinDeriv q ρ) (Icc 0 L) ∧
      (∀ x ∈ Icc 0 L, sinSol q ρ x = sinSol q ρ 0 + ∫ t in (0 : ℝ)..x, sinDeriv q ρ t) ∧
      (∀ x ∈ Icc 0 L, sinDeriv q ρ x =
        sinDeriv q ρ 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * sinSol q ρ t) := by
  obtain ⟨s', hs'_cont, hs_int, hs'_int⟩ := isCaratheodorySol_sinSol hL hq ρ
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hs'0 : s' 0 = 1 := by
    by_contra hne
    set ε : ℝ := ‖s' 0 - 1‖ / 4
    have hε : 0 < ε := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    rcases Metric.continuousOn_iff.mp hs'_cont 0 h0L ε hε with ⟨δ₁, hδ₁, hδ₁_bound⟩
    have hj_cont : Continuous (fun t : ℝ ↦ sphericalBesselJ 0 (ρ * t)) :=
      (Complex.continuous_sphericalBesselJ 0).comp (by fun_prop)
    rcases Metric.continuous_iff.mp hj_cont 0 ε hε with ⟨δ₂, hδ₂, hδ₂_bound⟩
    have hint_abs : IntervalIntegrable (fun u ↦ |q u|) volume 0 L :=
      (intervalIntegrable_q hq h0L hLL).norm
    have hQ_cont : ContinuousOn (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, |q u|) (Icc 0 L) := by
      rw [← uIcc_of_le hL.le]
      exact (hint_abs.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
    let M_K : ℝ := Real.cosh (|ρ.im| * L)
    let M_S : ℝ := (L * M_K) * Real.exp (L * M_K * ∫ u in (0 : ℝ)..L, |q u|)
    have hM_pos : 0 < M_K * M_S + 1 := by dsimp [M_K, M_S]; positivity
    rcases Metric.continuousOn_iff.mp hQ_cont 0 h0L (ε / (M_K * M_S + 1))
      (div_pos hε hM_pos) with ⟨δ₃, hδ₃, hδ₃_bound⟩
    set x : ℝ := min (L / 2) (min (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2)))
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hxL : x ∈ Icc 0 L := ⟨hx_pos.le, (min_le_left _ _).trans (by linarith)⟩
    have hx1 : x < δ₁ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hx2 : x < δ₂ := (min_le_right _ _).trans_lt
      ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
    have hx3 : x < δ₃ := (min_le_right _ _).trans_lt
      ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith)))
    have hs'_int_x : IntervalIntegrable s' volume 0 x :=
      (hs'_cont.mono (uIcc_subset_Icc h0L hxL)).intervalIntegrable
    have h1 : ‖sinSol q ρ x - (x : ℂ) * s' 0‖ ≤ ε * x := by
      have hsub : sinSol q ρ x - (x : ℂ) * s' 0 = ∫ t in (0 : ℝ)..x, (s' t - s' 0) := by
        rw [hs_int x hxL, sinSol_zero, zero_add,
          intervalIntegral.integral_sub hs'_int_x intervalIntegrable_const,
          intervalIntegral.integral_const, Complex.real_smul, sub_zero, mul_comm]
      have hbound_int : ‖∫ t in (0 : ℝ)..x, (s' t - s' 0)‖ ≤ ε * |x - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        have htIcc : t ∈ Icc 0 x := by
          have h := uIoc_subset_uIcc ht
          rwa [uIcc_of_le hx_pos.le] at h
        have hd : dist t 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg htIcc.1]; exact htIcc.2.trans_lt hx1
        rw [← dist_eq_norm]; exact (hδ₁_bound t ⟨htIcc.1, htIcc.2.trans hxL.2⟩ hd).le
      rw [sub_zero, abs_of_pos hx_pos] at hbound_int
      rwa [hsub]
    have h2 : ‖(x : ℂ) * sphericalBesselJ 0 (ρ * x) - (x : ℂ) * 1‖ ≤ ε * x := by
      have hd : dist x 0 < δ₂ := by rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact hx2
      have hjb := hδ₂_bound x hd
      rw [Complex.ofReal_zero, mul_zero, Complex.sphericalBesselJ_zero_arg, dist_eq_norm] at hjb
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hjb.le hx_pos.le
    have h3 : ‖∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
        (q s : ℂ) * sinSol q ρ s‖ ≤ ε * x := by
      have hd : dist x 0 < δ₃ := by rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact hx3
      have hqb := hδ₃_bound x hxL hd
      simp only [intervalIntegral.integral_same, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (intervalIntegral.integral_nonneg hx_pos.le fun _ _ ↦ abs_nonneg _)] at hqb
      have hg_int : IntervalIntegrable (fun s ↦ (x * (M_K * M_S)) * |q s|) volume 0 x :=
        (hint_abs.mono_set (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hxL.1 hxL.2))).const_mul _
      calc ‖∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
              (q s : ℂ) * sinSol q ρ s‖
          ≤ ∫ s in (0 : ℝ)..x, (x * (M_K * M_S)) * |q s| := by
            refine intervalIntegral.norm_integral_le_of_norm_le hx_pos.le ?_ hg_int
            filter_upwards with s hs
            have hsIcc : s ∈ Icc 0 x := Ioc_subset_Icc_self hs
            have hsL : s ∈ Icc 0 L := ⟨hsIcc.1, hsIcc.2.trans hxL.2⟩
            have hk_x : ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s))‖ ≤ x * M_K := by
              set u : ℝ := (x - s) / x
              have hu : u ∈ Icc (-1 : ℝ) 1 :=
                ⟨by have : 0 ≤ u := div_nonneg (sub_nonneg.mpr hsIcc.2) hx_pos.le; linarith,
                  (div_le_one hx_pos).mpr (sub_le_self x hsIcc.1)⟩
              have hxu : (x : ℂ) * (u : ℂ) = ((x - s : ℝ) : ℂ) := by
                dsimp [u]; push_cast; field_simp [hx_pos.ne']
              have him : |(ρ * x).im| ≤ |(|ρ.im| * L)| := by
                have h1 : (ρ * x).im = ρ.im * x := by simp
                rw [h1, abs_mul, abs_of_pos hx_pos,
                  abs_of_nonneg (mul_nonneg (abs_nonneg _) hL.le)]
                exact mul_le_mul_of_nonneg_left hxL.2 (abs_nonneg _)
              rw [← Complex.ofReal_sub, ← hxu, mul_assoc (x : ℂ), ← mul_assoc ρ, norm_mul,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
              have hb := (Complex.norm_mul_sphericalBesselJ_zero_le_cosh (ρ * x) hu).trans
                (cosh_le_cosh_of_abs_le him)
              exact mul_le_mul_of_nonneg_left hb hx_pos.le
            have hy : ‖sinSol q ρ s‖ ≤ M_S := by
              rw [sinSol_def]
              refine (norm_cauchySol_le hL hq ρ 0 1 hsL).trans ?_
              simp only [norm_zero, norm_one, zero_add, one_mul]
              have hQ_le : (∫ u in (0 : ℝ)..s, |q u|) ≤ ∫ u in (0 : ℝ)..L, |q u| :=
                intervalIntegral.integral_mono_interval le_rfl hsL.1 hsL.2
                  (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint_abs
              have hQ_nn : 0 ≤ ∫ u in (0 : ℝ)..s, |q u| :=
                intervalIntegral.integral_nonneg hsL.1 fun _ _ ↦ abs_nonneg _
              have hA_nn : 0 ≤ L * M_K := by dsimp [M_K]; positivity
              dsimp [M_S, M_K]; gcongr
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hMK_nn : 0 ≤ x * M_K := by dsimp [M_K]; positivity
            calc ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s))‖ * |q s| *
                    ‖sinSol q ρ s‖
                ≤ (x * M_K) * |q s| * M_S := mul_le_mul
                  (mul_le_mul_of_nonneg_right hk_x (abs_nonneg _)) hy (norm_nonneg _)
                  (mul_nonneg hMK_nn (abs_nonneg _))
              _ = (x * (M_K * M_S)) * |q s| := by ring
        _ = x * ((M_K * M_S) * ∫ s in (0 : ℝ)..x, |q s|) := by
            rw [intervalIntegral.integral_const_mul]; ring
        _ ≤ x * ((M_K * M_S + 1) * (ε / (M_K * M_S + 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
            exact mul_le_mul (by linarith) hqb.le
              (intervalIntegral.integral_nonneg hx_pos.le fun _ _ ↦ abs_nonneg _) hM_pos.le
        _ = ε * x := by rw [mul_div_cancel₀ _ hM_pos.ne']; ring
    have hduh := cauchySol_eq_duhamel hL hq ρ 0 1 hxL
    rw [cauchyBase_def, zero_mul, zero_add, one_mul] at hduh
    change sinSol q ρ x =
      (x : ℂ) * sphericalBesselJ 0 (ρ * x) + duhamelStep q ρ (sinSol q ρ) x at hduh
    have hdiff_id : (x : ℂ) * (s' 0 - 1) =
        ((x : ℂ) * s' 0 - sinSol q ρ x) +
          ((x : ℂ) * sphericalBesselJ 0 (ρ * x) - (x : ℂ) * 1) +
          duhamelStep q ρ (sinSol q ρ) x := by
      rw [hduh]; ring
    have hnorm_id : ‖s' 0 - 1‖ * x ≤ 3 * ε * x := by
      have hl : ‖(x : ℂ) * (s' 0 - 1)‖ = ‖s' 0 - 1‖ * x := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos, mul_comm]
      rw [← hl, hdiff_id, duhamelStep_def]
      have h1' : ‖(x : ℂ) * s' 0 - sinSol q ρ x‖ ≤ ε * x := by rwa [norm_sub_rev]
      simp only [Complex.ofReal_sub] at h3 ⊢
      calc ‖((x : ℂ) * s' 0 - sinSol q ρ x) +
              ((x : ℂ) * sphericalBesselJ 0 (ρ * x) - (x : ℂ) * 1) +
              ∫ s in (0 : ℝ)..x, ((x : ℂ) - (s : ℂ)) *
                sphericalBesselJ 0 (ρ * ((x : ℂ) - (s : ℂ))) * (q s : ℂ) * sinSol q ρ s‖
          ≤ ‖((x : ℂ) * s' 0 - sinSol q ρ x) +
              ((x : ℂ) * sphericalBesselJ 0 (ρ * x) - (x : ℂ) * 1)‖ +
              ‖∫ s in (0 : ℝ)..x, ((x : ℂ) - (s : ℂ)) *
                sphericalBesselJ 0 (ρ * ((x : ℂ) - (s : ℂ))) *
                (q s : ℂ) * sinSol q ρ s‖ := norm_add_le _ _
        _ ≤ ‖(x : ℂ) * s' 0 - sinSol q ρ x‖ +
              ‖(x : ℂ) * sphericalBesselJ 0 (ρ * x) - (x : ℂ) * 1‖ +
              ‖∫ s in (0 : ℝ)..x, ((x : ℂ) - (s : ℂ)) *
                sphericalBesselJ 0 (ρ * ((x : ℂ) - (s : ℂ))) *
                (q s : ℂ) * sinSol q ρ s‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ε * x + ε * x + ε * x := add_le_add (add_le_add h1' h2) h3
        _ = 3 * ε * x := by ring
    dsimp [ε] at hnorm_id
    nlinarith [norm_pos_iff.mpr (sub_ne_zero.mpr hne)]
  have heq : EqOn (sinDeriv q ρ) s' (Icc 0 L) := fun x hx ↦ by
    rw [hs'_int x hx, hs'0, sinDeriv_def, cauchySolDeriv_def]
    simp only [sinSol_def]
  refine ⟨hs'_cont.congr heq, ?_, ?_⟩
  · intro x hx
    rw [hs_int x hx]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ (heq (uIcc_subset_Icc h0L hx ht)).symm
  · intro x hx
    rw [heq hx, hs'_int x hx, hs'0, sinDeriv_zero]

private lemma isCaratheodorySol_with_termDeriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    ContinuousOn (termDeriv q L ρ) (Icc 0 L) ∧
      (∀ x ∈ Icc 0 L, termSol q L ρ x = termSol q L ρ 0 + ∫ t in (0 : ℝ)..x, termDeriv q L ρ t) ∧
      (∀ x ∈ Icc 0 L, termDeriv q L ρ x =
        termDeriv q L ρ 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * termSol q L ρ t) := by
  let qR : ℝ → ℝ := fun u ↦ q (L - u)
  have hqR : MemLp qR 2 (volume.restrict (Ioo 0 L)) := memLp_reflect hq
  rcases isCaratheodorySol_with_sinDeriv hL hqR ρ with ⟨hs'_cont, hs_int, hs'_int⟩
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hmap : MapsTo (fun x : ℝ ↦ L - x) (Icc 0 L) (Icc 0 L) := fun x hx ↦
    ⟨sub_nonneg.mpr hx.2, sub_le_self L hx.1⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hs'_cont.comp (continuous_const.sub continuous_id).continuousOn hmap
  · intro x hx
    have hx' : L - x ∈ Icc 0 L := hmap hx
    have hint_L : IntervalIntegrable (sinDeriv qR ρ) volume 0 L :=
      (hs'_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
    have hint_Lx : IntervalIntegrable (sinDeriv qR ρ) volume 0 (L - x) :=
      hint_L.mono_set (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx'.1 hx'.2))
    have hint_sub : IntervalIntegrable (sinDeriv qR ρ) volume (L - x) L :=
      hint_L.mono_set (uIcc_subset_Icc (mem_uIcc_of_le hx'.1 hx'.2) right_mem_uIcc)
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := x) (sinDeriv qR ρ) L
    rw [sub_zero] at hcomp
    have h1 := hs_int L hLL
    have h2 := hs_int (L - x) hx'
    have h3 := intervalIntegral.integral_add_adjacent_intervals hint_Lx hint_sub
    simp only [termSol_def, termDeriv_def, sub_zero]
    rw [hcomp]
    change -sinSol qR ρ (L - x) = -sinSol qR ρ L + ∫ u in (L - x)..L, sinDeriv qR ρ u
    rw [h1, h2, ← h3]; ring
  · intro x hx
    have hx' : L - x ∈ Icc 0 L := hmap hx
    have hs_cont : ContinuousOn (sinSol qR ρ) (Icc 0 L) := continuousOn_cauchySol hL hqR ρ 0 1
    have hode_L : IntervalIntegrable (fun u ↦ ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u) volume 0 L :=
      ((intervalIntegrable_q_complex hqR h0L hLL).sub intervalIntegrable_const).mul_continuousOn
        (hs_cont.mono (by rw [uIcc_of_le hL.le]))
    have hode_Lx : IntervalIntegrable (fun u ↦ ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u)
        volume 0 (L - x) :=
      hode_L.mono_set (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx'.1 hx'.2))
    have hode_sub : IntervalIntegrable (fun u ↦ ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u)
        volume (L - x) L :=
      hode_L.mono_set (uIcc_subset_Icc (mem_uIcc_of_le hx'.1 hx'.2) right_mem_uIcc)
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := x)
      (fun u ↦ ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u) L
    rw [sub_zero] at hcomp
    have hcongr : (∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * termSol q L ρ t) =
        -(∫ u in (L - x)..L, ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u) := by
      rw [← hcomp, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [termSol_def]
      change ((q t : ℂ) - ρ ^ 2) * (-sinSol qR ρ (L - t)) =
        -(((qR (L - t) : ℂ) - ρ ^ 2) * sinSol qR ρ (L - t))
      dsimp only [qR]
      rw [sub_sub_cancel]; ring
    have h1 : sinDeriv qR ρ L =
        sinDeriv qR ρ 0 + ∫ u in (0 : ℝ)..L, ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u :=
      hs'_int L hLL
    have h2 : sinDeriv qR ρ (L - x) =
        sinDeriv qR ρ 0 + ∫ u in (0 : ℝ)..(L - x), ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u :=
      hs'_int (L - x) hx'
    have h3 : (∫ u in (0 : ℝ)..(L - x), ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u) +
        ∫ u in (L - x)..L, ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u =
        ∫ u in (0 : ℝ)..L, ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u :=
      intervalIntegral.integral_add_adjacent_intervals hode_Lx hode_sub
    rw [termDeriv_def, termDeriv_def, sub_zero, hcongr, ← sub_eq_add_neg]
    change sinDeriv qR ρ (L - x) =
      sinDeriv qR ρ L - ∫ u in (L - x)..L, ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u
    linear_combination -h1 + h2 + h3

/-- Right-endpoint boundary value $T(\rho, L) = 0$. -/
@[simp] theorem termSol_right (q : ℝ → ℝ) (L : ℝ) (ρ : ℂ) :
    termSol q L ρ L = 0 := by
  simp [termSol_def]

/-- Right-endpoint derivative $T'(\rho, L) = 1$. -/
@[simp] theorem termDeriv_right (q : ℝ → ℝ) (L : ℝ) (ρ : ℂ) :
    termDeriv q L ρ L = 1 := by
  simp [termDeriv_def]

/-- The right-endpoint fundamental solution $T(\rho, \cdot)$ is a Carathéodory solution of
$-y'' + q(x) y = \rho^2 y$ on $[0, L]$. -/
theorem isCaratheodorySol_termSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    IsCaratheodorySol q L ρ (termSol q L ρ) :=
  ⟨termDeriv q L ρ, isCaratheodorySol_with_termDeriv hL hq ρ⟩

/-- Endpoint reflection symmetry $T(\rho, 0) = -S(\rho, L)$. -/
theorem termSol_zero_eq_neg_sinSol_right {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    termSol q L ρ 0 = -sinSol q ρ L := by
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hs := isCaratheodorySol_with_sinDeriv hL hq ρ
  have ht := isCaratheodorySol_with_termDeriv hL hq ρ
  have hw := wronskian_isCaratheodorySol_const hL hq ρ hs.1 hs.2.1 hs.2.2 ht.1 ht.2.1 ht.2.2 hLL
  simp only [sinSol_zero, sinDeriv_zero, termSol_right, termDeriv_right,
    zero_mul, one_mul, mul_one, mul_zero, zero_sub, sub_zero] at hw
  exact neg_injective (by linear_combination -hw)

/-- Spectral parity $T(-\rho, x) = T(\rho, x)$ on $[0, L]$. -/
theorem termSol_neg_rho {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    termSol q L (-ρ) x = termSol q L ρ x := by
  rw [termSol_def, termSol_def,
    sinSol_neg_rho hL (memLp_reflect hq) ρ ⟨sub_nonneg.mpr hx.2, sub_le_self L hx.1⟩]

/-- Reality of $T(\rho, x)$ when $\rho^2 \in \mathbb{R}$. -/
theorem termSol_im_eq_zero_of_sq_im_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (hρ : (ρ ^ 2).im = 0)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    (termSol q L ρ x).im = 0 := by
  rw [termSol_def, neg_im,
    sinSol_im_eq_zero_of_sq_im_eq_zero hL (memLp_reflect hq) hρ
      ⟨sub_nonneg.mpr hx.2, sub_le_self L hx.1⟩, neg_zero]

/-! ### Part 2: Entire dependence on the spectral parameter $\rho \in \mathbb{C}$ -/

private lemma norm_sub_mul_sphericalBesselJ_zero_le_strip {L x s B : ℝ} (hL : 0 < L)
    (hx : x ∈ Icc 0 L) (hs : s ∈ Icc 0 x) {ρ : ℂ} (hρ : |ρ.im| ≤ B) :
    ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s))‖ ≤ L * Real.cosh (B * L) := by
  have hxs0 : 0 ≤ x - s := sub_nonneg.mpr hs.2
  have hxsL : x - s ≤ L := by linarith [hx.2, hs.1]
  set u : ℝ := (x - s) / L
  have hu : u ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨?_, (div_le_one hL).mpr hxsL⟩
    have : 0 ≤ u := div_nonneg hxs0 hL.le
    linarith
  have hmul : (L : ℂ) * (u : ℂ) = ((x - s : ℝ) : ℂ) := by
    dsimp [u]; push_cast; field_simp [hL.ne']
  have hcast : ((x - s : ℝ) : ℂ) = (x : ℂ) - (s : ℂ) := Complex.ofReal_sub x s
  have hrew : ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((x - s : ℝ) : ℂ)) =
      (L : ℂ) * ((u : ℂ) * sphericalBesselJ 0 ((ρ * L) * u)) := by
    rw [← mul_assoc, hmul, mul_assoc (ρ : ℂ), hmul]
  rw [← hcast, hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
  have hb := Complex.norm_mul_sphericalBesselJ_zero_le_cosh (ρ * L) hu
  have him : |(ρ * L).im| ≤ |B * L| := by
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans hρ
    have h1 : (ρ * L).im = ρ.im * L := by simp
    rw [abs_of_nonneg (mul_nonneg hB_nn hL.le), h1, abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_right hρ hL.le
  exact mul_le_mul_of_nonneg_left (hb.trans (cosh_le_cosh_of_abs_le him)) hL.le

private lemma norm_cauchyPicard_le_strip {q : ℝ → ℝ} {L B : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (a b : ℂ) (m : ℕ)
    {ρ : ℂ} (hρ : |ρ.im| ≤ B) {x : ℝ} (hx : x ∈ Icc 0 L) :
    ‖cauchyPicard q ρ a b m x‖ ≤
      ((‖a‖ + ‖b‖ * L) * Real.cosh (B * L)) *
        (L * Real.cosh (B * L) * ∫ u in (0 : ℝ)..L, |q u|) ^ m / (m.factorial : ℝ) := by
  let C₀ : ℝ := (‖a‖ + ‖b‖ * L) * Real.cosh (B * L)
  let A : ℝ := L * Real.cosh (B * L)
  let Q : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, |q u|
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hint_abs : IntervalIntegrable (fun u ↦ |q u|) volume 0 L :=
    (intervalIntegrable_q hq h0L hLL).norm
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans hρ
  have hQ_le : Q x ≤ Q L :=
    intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint_abs
  have hQ_nn : 0 ≤ Q x := intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ abs_nonneg _
  have hmain : ∀ x ∈ Icc 0 L, ‖cauchyPicard q ρ a b m x‖ ≤
      C₀ * (A * Q x) ^ m / (m.factorial : ℝ) := by
    induction m with
    | zero =>
      intro x hx'
      simp only [cauchyPicard_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [cauchyBase_def]
      set u : ℝ := x / L
      have hu : u ∈ Icc (-1 : ℝ) 1 := ⟨by have : 0 ≤ u := div_nonneg hx'.1 hL.le; linarith,
        (div_le_one hL).mpr hx'.2⟩
      have hLu : (L : ℂ) * (u : ℂ) = (x : ℂ) := by
        dsimp [u]; push_cast; field_simp [hL.ne']
      have him : |(ρ * L).im| ≤ |B * L| := by
        have h1 : (ρ * L).im = ρ.im * L := by simp
        rw [abs_of_nonneg (mul_nonneg hB_nn hL.le), h1, abs_mul, abs_of_pos hL]
        exact mul_le_mul_of_nonneg_right hρ hL.le
      have hcos : ‖cos (ρ * x)‖ ≤ Real.cosh (B * L) := by
        rw [← hLu, ← mul_assoc]
        exact (Complex.norm_cos_mul_le_cosh (ρ * L) hu).trans (cosh_le_cosh_of_abs_le him)
      have hsin : ‖(x : ℂ) * sphericalBesselJ 0 (ρ * x)‖ ≤ L * Real.cosh (B * L) := by
        rw [← hLu, mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
        have hs := Complex.norm_mul_sphericalBesselJ_zero_le_cosh (ρ * L) hu
        rw [mul_assoc ρ] at hs
        exact mul_le_mul_of_nonneg_left (hs.trans (cosh_le_cosh_of_abs_le him)) hL.le
      calc ‖a * cos (ρ * x) + b * (x : ℂ) * sphericalBesselJ 0 (ρ * x)‖
          = ‖a * cos (ρ * x) + b * ((x : ℂ) * sphericalBesselJ 0 (ρ * x))‖ := by ring_nf
        _ ≤ ‖a * cos (ρ * x)‖ + ‖b * ((x : ℂ) * sphericalBesselJ 0 (ρ * x))‖ := norm_add_le _ _
        _ = ‖a‖ * ‖cos (ρ * x)‖ + ‖b‖ * ‖(x : ℂ) * sphericalBesselJ 0 (ρ * x)‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ ‖a‖ * Real.cosh (B * L) + ‖b‖ * (L * Real.cosh (B * L)) := by gcongr
        _ = C₀ := by dsimp [C₀]; ring
    | succ m ih =>
      intro x hx'
      rw [cauchyPicard_succ, duhamelStep_def]
      have hQ_cont : ContinuousOn Q (Icc 0 L) := by
        rw [← uIcc_of_le hL.le]
        exact (hint_abs.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
      have hA_nn : 0 ≤ A := by dsimp [A]; positivity
      have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
      have hnorm_le' : ‖∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
          (q s : ℂ) * cauchyPicard q ρ a b m s‖ ≤
          (A ^ (m + 1) * C₀ / (m.factorial : ℝ)) * ∫ s in (0 : ℝ)..x, |q s| * Q s ^ m := by
        rw [← intervalIntegral.integral_const_mul]
        have hg_int : IntervalIntegrable
            (fun s ↦ (A ^ (m + 1) * C₀ / (m.factorial : ℝ)) * (|q s| * Q s ^ m)) volume 0 x :=
          ((hint_abs.mono_set
            (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx'.1 hx'.2))).mul_continuousOn
            ((hQ_cont.mono (uIcc_subset_Icc h0L hx')).pow m)).const_mul _
        refine intervalIntegral.norm_integral_le_of_norm_le hx'.1 ?_ hg_int
        filter_upwards with s hs
        have hsIcc : s ∈ Icc 0 x := Ioc_subset_Icc_self hs
        have hsL : s ∈ Icc 0 L := ⟨hsIcc.1, hsIcc.2.trans hx'.2⟩
        have hk := norm_sub_mul_sphericalBesselJ_zero_le_strip hL hx' hsIcc hρ
        have hy := ih s hsL
        calc ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
                (q s : ℂ) * cauchyPicard q ρ a b m s‖
            = ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s))‖ *
                ‖(q s : ℂ)‖ * ‖cauchyPicard q ρ a b m s‖ := by simp only [norm_mul]
          _ ≤ A * |q s| * (C₀ * (A * Q s) ^ m / (m.factorial : ℝ)) := by
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) hy
                (norm_nonneg _) (mul_nonneg hA_nn (abs_nonneg _))
          _ = (A ^ (m + 1) * C₀ / (m.factorial : ℝ)) * (|q s| * Q s ^ m) := by
              rw [mul_pow, pow_succ]; ring
      refine hnorm_le'.trans ?_
      rw [integral_mul_pow_primitive hint_abs hx' m]
      have hfac : ((m + 1).factorial : ℝ) = (m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hmul_eq : A ^ (m + 1) * C₀ / (m.factorial : ℝ) * (Q x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) =
          C₀ * (A * Q x) ^ (m + 1) / ((m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        rw [mul_pow]; field_simp [hm1, hmfac]; rw [mul_pow]; ring
      exact le_of_eq hmul_eq
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  calc ‖cauchyPicard q ρ a b m x‖
      ≤ C₀ * (A * Q x) ^ m / (m.factorial : ℝ) := hmain x hx
    _ ≤ C₀ * (A * Q L) ^ m / (m.factorial : ℝ) := by gcongr

private lemma norm_deriv_le_of_differentiable_of_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ρ₀ : ℂ} {M : ℝ} (hM : ∀ z ∈ Metric.closedBall ρ₀ 2, ‖f z‖ ≤ M)
    {ρ : ℂ} (hρ : ρ ∈ Metric.ball ρ₀ 1) :
    ‖deriv f ρ‖ ≤ M := by
  have h1 : ‖deriv f ρ‖ ≤ M / 1 := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hf.diffContOnCl ?_
    intro z hz
    refine hM z ?_
    rw [Metric.mem_closedBall]
    rw [Metric.mem_sphere] at hz
    rw [Metric.mem_ball] at hρ
    calc dist z ρ₀ ≤ dist z ρ + dist ρ ρ₀ := dist_triangle z ρ ρ₀
      _ ≤ 1 + 1 := add_le_add hz.le hρ.le
      _ = 2 := by norm_num
  simpa using h1

private lemma aestronglyMeasurable_deriv_param {f : ℂ → ℝ → ℂ} {μ : Measure ℝ}
    (hf_meas : ∀ z : ℂ, AEStronglyMeasurable (f z) μ)
    (hf_diff : ∀ s : ℝ, Differentiable ℂ (fun z ↦ f z s)) (ρ₀ : ℂ) :
    AEStronglyMeasurable (fun s : ℝ ↦ deriv (fun z ↦ f z s) ρ₀) μ := by
  let step : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let g : ℕ → ℝ → ℂ := fun n s ↦ ((step n : ℂ)⁻¹) * (f (ρ₀ + (step n : ℂ)) s - f ρ₀ s)
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) μ := fun n ↦
    ((hf_meas _).sub (hf_meas ρ₀)).const_mul _
  refine aestronglyMeasurable_of_tendsto_ae atTop hg_meas (Filter.Eventually.of_forall fun s ↦ ?_)
  have hreal : Tendsto step atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun n : ℕ ↦ (step n : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 0).comp hreal
    · refine Filter.Eventually.of_forall fun n h ↦ ?_
      have hpos : (0 : ℝ) < step n := by dsimp [step]; positivity
      exact hpos.ne' (by simpa using congr_arg Complex.re h)
  have hsl := (hf_diff s ρ₀).hasDerivAt.tendsto_slope_zero.comp hlim
  refine hsl.congr fun n ↦ ?_
  dsimp [g, slope, Function.comp]

private lemma abs_im_le_of_mem_closedBall {ρ₀ z : ℂ} (hz : z ∈ Metric.closedBall ρ₀ 2) :
    |z.im| ≤ |ρ₀.im| + 2 := by
  rw [Metric.mem_closedBall, Complex.dist_eq] at hz
  have him : |z.im - ρ₀.im| ≤ 2 :=
    (Complex.abs_im_le_norm (z - ρ₀)).trans hz
  calc |z.im| = |(z.im - ρ₀.im) + ρ₀.im| := by ring_nf
    _ ≤ |z.im - ρ₀.im| + |ρ₀.im| := abs_add_le _ _
    _ ≤ |ρ₀.im| + 2 := by linarith

private lemma continuousOn_duhamelStep_aux {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (z : ℂ) {y : ℝ → ℂ}
    (hy : ContinuousOn y (Icc 0 L)) :
    ContinuousOn (duhamelStep q z y) (Icc 0 L) := by
  have hint_q : IntegrableOn q (Ioc 0 L) volume := by
    have hfin : Fact (volume (Ioo 0 L) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hq.integrable one_le_two
  obtain ⟨M_y, hM_y⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min L s)
  have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc 0 L := fun s ↦
    ⟨le_max_left 0 _, max_le hL.le (min_le_left L s)⟩
  have hclamp_eq : ∀ s ∈ Icc 0 L, clamp s = s := fun s hs ↦ by
    dsimp [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
  let K : ℝ → ℝ → ℂ := fun s t ↦
    if t ≤ clamp s then
      ((clamp s - t : ℝ) : ℂ) * sphericalBesselJ 0 (z * (clamp s - t))
    else 0
  have hker_cont : Continuous (fun p : ℝ × ℝ ↦
      ((clamp p.1 - p.2 : ℝ) : ℂ) * sphericalBesselJ 0 (z * (clamp p.1 - p.2))) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ ((clamp p.1 - p.2 : ℝ) : ℂ)) := by fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ ↦ sphericalBesselJ 0 (z * (clamp p.1 - p.2))) :=
      (Complex.continuous_sphericalBesselJ 0).comp (by fun_prop)
    exact h1.mul h2
  have hK_cont : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2) := by
    refine Continuous.if ?_ hker_cont continuous_const
    intro p hp
    have hsub : p ∈ {r : ℝ × ℝ | r.2 = clamp r.1} :=
      frontier_le_subset_eq continuous_snd (hc.comp continuous_fst) hp
    have hpeq : clamp p.1 = p.2 := hsub.symm
    simp [hpeq]
  obtain ⟨M_k, hM_k⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hker_cont.continuousOn
  have hdom_int : Integrable (fun t ↦ (max M_k 0 * max M_y 0) * |q t|)
      (volume.restrict (Ioc 0 L)) := hint_q.norm.const_mul _
  have hK_int_cont :
      Continuous (fun s : ℝ ↦ ∫ t in Ioc (0 : ℝ) L, K s t * (q t : ℂ) * y t) := by
    refine continuous_of_dominated
      (bound := fun t ↦ (max M_k 0 * max M_y 0) * |q t|) ?_ ?_ hdom_int ?_
    · intro s
      have h1 : Continuous (fun t : ℝ ↦ K s t) :=
        hK_cont.comp (by fun_prop : Continuous fun t ↦ (s, t))
      have h2 : AEStronglyMeasurable (fun t : ℝ ↦ (q t : ℂ)) (volume.restrict (Ioc 0 L)) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hint_q.aestronglyMeasurable
      have h3 : AEStronglyMeasurable y (volume.restrict (Ioc 0 L)) :=
        (hy.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact (h1.aestronglyMeasurable.mul h2).mul h3
    · intro s
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' : t ∈ Icc 0 L := Ioc_subset_Icc_self ht
      dsimp [K]; split_ifs
      · have hk := (hM_k (clamp s, t) ⟨hclamp_mem s, ht'⟩).trans (le_max_left M_k 0)
        have hk' : ‖((clamp s - t : ℝ) : ℂ) * sphericalBesselJ 0 (z * (clamp s - t))‖ ≤
            max M_k 0 := by
          simpa [clamp, hclamp_eq (clamp s) (hclamp_mem s)] using hk
        have hy_t := (hM_y t ht').trans (le_max_left M_y 0)
        calc ‖((clamp s - t : ℝ) : ℂ) * sphericalBesselJ 0 (z * (clamp s - t)) *
                (q t : ℂ) * y t‖
            = ‖((clamp s - t : ℝ) : ℂ) * sphericalBesselJ 0 (z * (clamp s - t))‖ *
                ‖(q t : ℂ)‖ * ‖y t‖ := by simp only [norm_mul]
          _ ≤ max M_k 0 * |q t| * max M_y 0 := by
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (mul_le_mul_of_nonneg_right hk' (abs_nonneg _)) hy_t
                (norm_nonneg _) (mul_nonneg (le_max_right _ _) (abs_nonneg _))
          _ = (max M_k 0 * max M_y 0) * |q t| := by ring
      · simp only [zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (abs_nonneg _)
    · filter_upwards with t
      have h1 : Continuous (fun s : ℝ ↦ K s t) :=
        hK_cont.comp (by fun_prop : Continuous fun s ↦ (s, t))
      exact (h1.mul continuous_const).mul continuous_const
  refine hK_int_cont.continuousOn.congr fun s hs ↦ ?_
  dsimp only
  rw [duhamelStep_def, intervalIntegral.integral_of_le hs.1,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [indicator_apply, mem_Ioc]
  by_cases ht0 : 0 < t
  · by_cases htL : t ≤ L
    · by_cases hts : t ≤ s
      · simp [ht0, hts, htL, K, hclamp_eq s hs]
      · simp [ht0, hts, htL, K, hclamp_eq s hs]
    · have hts : ¬ t ≤ s := fun h ↦ htL (h.trans hs.2)
      simp [ht0, hts, htL]
  · simp [ht0]

private lemma continuousOn_cauchyPicard_aux {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (z a b : ℂ) (m : ℕ) :
    ContinuousOn (cauchyPicard q z a b m) (Icc 0 L) := by
  induction m with
  | zero =>
    have hfun : cauchyPicard q z a b 0 =
        fun s : ℝ ↦ a * cos (z * s) + b * (s : ℂ) * sphericalBesselJ 0 (z * s) := by
      ext s; rw [cauchyPicard_zero, cauchyBase_def]
    rw [hfun]
    have h1 : Continuous (fun s : ℝ ↦ a * cos (z * s)) := by fun_prop
    have h2 : Continuous (fun s : ℝ ↦ b * (s : ℂ) * sphericalBesselJ 0 (z * s)) :=
      (continuous_const.mul Complex.continuous_ofReal).mul
        ((Complex.continuous_sphericalBesselJ 0).comp (by fun_prop))
    exact (h1.add h2).continuousOn
  | succ m ih =>
    exact continuousOn_duhamelStep_aux hL hq z ih

private lemma differentiable_cauchyPicard {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (a b : ℂ) (m : ℕ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Differentiable ℂ (fun ρ ↦ cauchyPicard q ρ a b m x) := by
  induction m generalizing x with
  | zero =>
    have hfun : (fun ρ : ℂ ↦ cauchyPicard q ρ a b 0 x) =
        fun ρ ↦ a * cos (ρ * x) + b * (x : ℂ) * sphericalBesselJ 0 (ρ * x) := by
      ext ρ; rw [cauchyPicard_zero, cauchyBase_def]
    rw [hfun]
    have h1 : Differentiable ℂ (fun ρ : ℂ ↦ a * cos (ρ * x)) :=
      (Complex.differentiable_cos.comp (differentiable_id.mul_const _)).const_mul a
    have h2 : Differentiable ℂ (fun ρ : ℂ ↦ b * (x : ℂ) * sphericalBesselJ 0 (ρ * x)) :=
      ((Complex.differentiable_sphericalBesselJ 0).comp (differentiable_id.mul_const _)).const_mul _
    exact h1.add h2
  | succ m ih =>
    intro ρ₀
    let B : ℝ := |ρ₀.im| + 2
    let M_K : ℝ := L * Real.cosh (B * L)
    let M_Y : ℝ := ((‖a‖ + ‖b‖ * L) * Real.cosh (B * L)) *
      (L * Real.cosh (B * L) * ∫ u in (0 : ℝ)..L, |q u|) ^ m / (m.factorial : ℝ)
    let K : ℂ → ℝ → ℂ := fun z s ↦
      ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (z * ((x - s : ℝ) : ℂ))
    let Y : ℂ → ℝ → ℂ := fun z s ↦
      if s ∈ Icc 0 L then cauchyPicard q z a b m s else 0
    have hK_diff : ∀ s : ℝ, Differentiable ℂ (fun z ↦ K z s) := fun s ↦
      ((Complex.differentiable_sphericalBesselJ 0).comp
        (differentiable_id.mul_const _)).const_mul _
    have hY_diff : ∀ s : ℝ, Differentiable ℂ (fun z ↦ Y z s) := fun s ↦ by
      dsimp [Y]; split_ifs with hs
      · exact ih hs
      · exact differentiable_const 0
    have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
    have hint_q : Integrable (fun s ↦ |q s|) (volume.restrict (Ioc 0 x)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mp
        ((intervalIntegrable_q hq h0L hx).norm)
    have hK_meas : ∀ z : ℂ, AEStronglyMeasurable (K z) (volume.restrict (Ioc 0 x)) := fun z ↦ by
      have hc : Continuous (K z) := by
        dsimp [K]; simp only [Complex.ofReal_sub]
        exact (continuous_const.sub Complex.continuous_ofReal).mul
          ((Complex.continuous_sphericalBesselJ 0).comp
            (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal)))
      exact hc.aestronglyMeasurable
    have hY_meas : ∀ z : ℂ, AEStronglyMeasurable (Y z) (volume.restrict (Ioc 0 x)) := fun z ↦ by
      have hcont_Y : ContinuousOn (cauchyPicard q z a b m) (Ioc 0 x) :=
        (continuousOn_cauchyPicard_aux hL hq z a b m).mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2))
      have hae : Y z =ᵐ[volume.restrict (Ioc 0 x)] cauchyPicard q z a b m := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hsL : s ∈ Icc 0 L := ⟨hs.1.le, hs.2.trans hx.2⟩
        dsimp [Y]; simp only [hsL, ↓reduceIte]
      exact (hcont_Y.aestronglyMeasurable measurableSet_Ioc).congr hae.symm
    let F : ℂ → ℝ → ℂ := fun z s ↦ K z s * (q s : ℂ) * Y z s
    let F' : ℂ → ℝ → ℂ := fun z s ↦
      (deriv (fun w ↦ K w s) z * Y z s + K z s * deriv (fun w ↦ Y w s) z) * (q s : ℂ)
    have hF_meas : ∀ᶠ z in 𝓝 ρ₀, AEStronglyMeasurable (F z) (volume.restrict (Ioc 0 x)) := by
      refine Filter.Eventually.of_forall fun z ↦ ?_
      have hq_meas : AEStronglyMeasurable (fun s : ℝ ↦ (q s : ℂ)) (volume.restrict (Ioc 0 x)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mp
          (intervalIntegrable_q_complex hq h0L hx) |>.aestronglyMeasurable
      exact ((hK_meas z).mul hq_meas).mul (hY_meas z)
    have hF_int : Integrable (F ρ₀) (volume.restrict (Ioc 0 x)) := by
      have hdom : Integrable (fun s ↦ (M_K * M_Y) * |q s|) (volume.restrict (Ioc 0 x)) :=
        hint_q.const_mul (M_K * M_Y)
      refine hdom.mono' hF_meas.self_of_nhds ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsIcc : s ∈ Icc 0 x := Ioc_subset_Icc_self hs
      have hsL : s ∈ Icc 0 L := ⟨hsIcc.1, hsIcc.2.trans hx.2⟩
      have hk : ‖K ρ₀ s‖ ≤ M_K := by
        dsimp [K, M_K, B]
        simpa only [Complex.ofReal_sub] using
          norm_sub_mul_sphericalBesselJ_zero_le_strip hL hx hsIcc
            (abs_im_le_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)))
      have hy := norm_cauchyPicard_le_strip hL hq a b m
        (abs_im_le_of_mem_closedBall
          (Metric.mem_closedBall_self (x := ρ₀) (by norm_num : (0 : ℝ) ≤ 2))) hsL
      dsimp [F, Y]; simp only [hsL, ↓reduceIte]
      have hMK_nn : 0 ≤ M_K := by dsimp [M_K]; positivity
      calc ‖K ρ₀ s * (q s : ℂ) * cauchyPicard q ρ₀ a b m s‖
          = ‖K ρ₀ s‖ * ‖(q s : ℂ)‖ * ‖cauchyPicard q ρ₀ a b m s‖ := by simp only [norm_mul]
        _ ≤ M_K * |q s| * M_Y := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) hy
              (norm_nonneg _) (mul_nonneg hMK_nn (abs_nonneg _))
        _ = (M_K * M_Y) * |q s| := by ring
    have hF'_meas : AEStronglyMeasurable (F' ρ₀) (volume.restrict (Ioc 0 x)) := by
      have hq_meas : AEStronglyMeasurable (fun s : ℝ ↦ (q s : ℂ)) (volume.restrict (Ioc 0 x)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mp
          (intervalIntegrable_q_complex hq h0L hx) |>.aestronglyMeasurable
      have hdK := aestronglyMeasurable_deriv_param hK_meas hK_diff ρ₀
      have hdY := aestronglyMeasurable_deriv_param hY_meas hY_diff ρ₀
      exact ((hdK.mul (hY_meas ρ₀)).add ((hK_meas ρ₀).mul hdY)).mul hq_meas
    have hbound : ∀ᵐ s ∂(volume.restrict (Ioc 0 x)), ∀ z ∈ Metric.ball ρ₀ 1,
        ‖F' z s‖ ≤ (2 * M_K * M_Y) * |q s| := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs z hz
      have hsIcc : s ∈ Icc 0 x := Ioc_subset_Icc_self hs
      have hsL : s ∈ Icc 0 L := ⟨hsIcc.1, hsIcc.2.trans hx.2⟩
      have hz_cl : z ∈ Metric.closedBall ρ₀ 2 := by
        rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hz; linarith
      have hk : ‖K z s‖ ≤ M_K := by
        dsimp [K, M_K, B]
        simpa only [Complex.ofReal_sub] using
          norm_sub_mul_sphericalBesselJ_zero_le_strip hL hx hsIcc
            (abs_im_le_of_mem_closedBall hz_cl)
      have hy : ‖Y z s‖ ≤ M_Y := by
        dsimp [Y]; simp only [hsL, ↓reduceIte]
        exact norm_cauchyPicard_le_strip hL hq a b m (abs_im_le_of_mem_closedBall hz_cl) hsL
      have hdk : ‖deriv (fun w ↦ K w s) z‖ ≤ M_K :=
        norm_deriv_le_of_differentiable_of_bound (hK_diff s) (fun w hw ↦ by
          dsimp [K, M_K, B]
          simpa only [Complex.ofReal_sub] using
            norm_sub_mul_sphericalBesselJ_zero_le_strip hL hx hsIcc
              (abs_im_le_of_mem_closedBall hw)) hz
      have hdy : ‖deriv (fun w ↦ Y w s) z‖ ≤ M_Y :=
        norm_deriv_le_of_differentiable_of_bound (hY_diff s) (fun w hw ↦ by
          dsimp [Y]; simp only [hsL, ↓reduceIte]
          exact norm_cauchyPicard_le_strip hL hq a b m (abs_im_le_of_mem_closedBall hw) hsL) hz
      have hQ_nn : 0 ≤ ∫ u in (0 : ℝ)..L, |q u| :=
        intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
      have hMK_nn : 0 ≤ M_K := by dsimp [M_K]; positivity
      have hMY_nn : 0 ≤ M_Y := by dsimp [M_Y]; positivity
      dsimp [F']
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsum_le : ‖deriv (fun w ↦ K w s) z * Y z s + K z s * deriv (fun w ↦ Y w s) z‖ ≤
          2 * M_K * M_Y := by
        calc ‖deriv (fun w ↦ K w s) z * Y z s + K z s * deriv (fun w ↦ Y w s) z‖
            ≤ ‖deriv (fun w ↦ K w s) z‖ * ‖Y z s‖ + ‖K z s‖ * ‖deriv (fun w ↦ Y w s) z‖ :=
              (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
          _ ≤ M_K * M_Y + M_K * M_Y := add_le_add
              (mul_le_mul hdk hy (norm_nonneg _) hMK_nn)
              (mul_le_mul hk hdy (norm_nonneg _) hMK_nn)
          _ = 2 * M_K * M_Y := by ring
      exact mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
    have hdiff : ∀ᵐ s ∂(volume.restrict (Ioc 0 x)), ∀ z ∈ Metric.ball ρ₀ 1,
        HasDerivAt (fun w ↦ F w s) (F' z s) z := by
      filter_upwards with s z _
      have hd1 := ((hK_diff s z).hasDerivAt.mul (hY_diff s z).hasDerivAt).mul_const (q s : ℂ)
      convert hd1 using 1
      ext w; dsimp [F]; ring
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds ρ₀ zero_lt_one) hF_meas hF_int hF'_meas hbound
      (hint_q.const_mul (2 * M_K * M_Y)) hdiff).2
    have hcongr : (fun z : ℂ ↦ cauchyPicard q z a b (m + 1) x) =
        fun z : ℂ ↦ ∫ s in Ioc 0 x, F z s := by
      ext z
      rw [cauchyPicard_succ, duhamelStep_def, intervalIntegral.integral_of_le hx.1]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hsL : s ∈ Icc 0 L := ⟨hs.1.le, hs.2.trans hx.2⟩
      dsimp [F, K, Y]; simp only [hsL, ↓reduceIte, Complex.ofReal_sub]
    rw [hcongr]
    exact hres.differentiableAt

/-- Entire dependence of `cauchySol q ρ a b x` on the spectral parameter $\rho \in \mathbb{C}$. -/
theorem differentiable_cauchySol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (a b : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Differentiable ℂ (fun ρ ↦ cauchySol q ρ a b x) := by
  intro ρ₀
  let B : ℝ := |ρ₀.im| + 2
  let C₀ : ℝ := (‖a‖ + ‖b‖ * L) * Real.cosh (B * L)
  let R_L : ℝ := L * Real.cosh (B * L) * ∫ u in (0 : ℝ)..L, |q u|
  have hsum : Summable (fun m : ℕ ↦ C₀ * (R_L ^ m / (m.factorial : ℝ))) :=
    ((hasSum_real_pow_div_factorial R_L).mul_left C₀).summable
  have hterm : ∀ m : ℕ, ∀ z ∈ Metric.ball ρ₀ 1,
      ‖cauchyPicard q z a b m x‖ ≤ C₀ * (R_L ^ m / (m.factorial : ℝ)) := by
    intro m z hz
    have hz_cl : z ∈ Metric.closedBall ρ₀ 2 := by
      rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hz; linarith
    simpa [mul_div_assoc] using
      norm_cauchyPicard_le_strip hL hq a b m (abs_im_le_of_mem_closedBall hz_cl) hx
  have hu_finset := tendstoUniformlyOn_tsum hsum hterm
  have hu_nat : TendstoUniformlyOn
      (fun N z ↦ ∑ m ∈ Finset.range N, cauchyPicard q z a b m x)
      (fun z ↦ cauchySol q z a b x) atTop (Metric.ball ρ₀ 1) := by
    rw [Metric.tendstoUniformlyOn_iff] at hu_finset ⊢
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (hu_finset ε hε)
    rw [eventually_atTop]
    obtain ⟨N₀, hN₀⟩ := Finset.exists_nat_subset_range s₀
    refine ⟨N₀, fun N hN z hz ↦ ?_⟩
    simpa [cauchySol_def] using hs₀ (Finset.range N) (hN₀.trans (Finset.range_mono hN)) z hz
  have hdiff_sum : ∀ N : ℕ, DifferentiableOn ℂ
      (fun z ↦ ∑ m ∈ Finset.range N, cauchyPicard q z a b m x) (Metric.ball ρ₀ 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hrew : (fun z ↦ ∑ m ∈ Finset.range (N + 1), cauchyPicard q z a b m x) =
          fun z ↦ (∑ m ∈ Finset.range N, cauchyPicard q z a b m x) +
            cauchyPicard q z a b N x := by
        ext z; exact Finset.sum_range_succ _ N
      rw [hrew]
      exact ih.add (differentiable_cauchyPicard hL hq a b N hx).differentiableOn
  have hdiff_ball : DifferentiableOn ℂ (fun z ↦ cauchySol q z a b x) (Metric.ball ρ₀ 1) :=
    hu_nat.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall hdiff_sum) Metric.isOpen_ball
  exact hdiff_ball.differentiableAt (Metric.ball_mem_nhds ρ₀ zero_lt_one)

/-- Entire dependence of `cauchySolDeriv q ρ a b x` on the spectral parameter
$\rho \in \mathbb{C}$. -/
theorem differentiable_cauchySolDeriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (a b : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Differentiable ℂ (fun ρ ↦ cauchySolDeriv q ρ a b x) := by
  intro ρ₀
  let B : ℝ := |ρ₀.im| + 2
  let M_sol : ℝ := ((‖a‖ + ‖b‖ * L) * Real.cosh (B * L)) *
    Real.exp (L * Real.cosh (B * L) * ∫ u in (0 : ℝ)..L, |q u|)
  let Y : ℂ → ℝ → ℂ := fun z t ↦
    if t ∈ Icc 0 L then cauchySol q z a b t else 0
  have hY_diff : ∀ t : ℝ, Differentiable ℂ (fun z ↦ Y z t) := fun t ↦ by
    dsimp [Y]; split_ifs with ht
    · exact differentiable_cauchySol hL hq a b ht
    · exact differentiable_const 0
  have hY_bound : ∀ z ∈ Metric.closedBall ρ₀ 2, ∀ t ∈ Icc 0 L, ‖Y z t‖ ≤ M_sol := by
    intro z hz t ht
    dsimp [Y]; simp only [ht, ↓reduceIte]
    have him : |(|z.im| * L)| ≤ |B * L| := by
      have hB_nn : 0 ≤ B := by dsimp [B]; positivity
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) hL.le), abs_of_nonneg (mul_nonneg hB_nn hL.le)]
      exact mul_le_mul_of_nonneg_right (abs_im_le_of_mem_closedBall hz) hL.le
    have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
    have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
    have hQ_le : (∫ u in (0 : ℝ)..t, |q u|) ≤ ∫ u in (0 : ℝ)..L, |q u| :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (intervalIntegrable_q hq h0L hLL).norm
    have hQ_nn : 0 ≤ ∫ u in (0 : ℝ)..t, |q u| :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _
    have hcosh_le : Real.cosh (|z.im| * L) ≤ Real.cosh (B * L) := cosh_le_cosh_of_abs_le him
    have hA_nn : 0 ≤ L * Real.cosh (|z.im| * L) := by positivity
    have hB_nn : 0 ≤ L * Real.cosh (B * L) := by positivity
    have hC_nn : 0 ≤ (‖a‖ + ‖b‖ * L) * Real.cosh (|z.im| * L) := by positivity
    refine (norm_cauchySol_le hL hq z a b ht).trans ?_
    dsimp [M_sol]
    gcongr
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hint_q : Integrable (fun t ↦ |q t|) (volume.restrict (Ioc 0 x)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mp
      ((intervalIntegrable_q hq h0L hx).norm)
  have hint_const : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc 0 x)) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hY_meas : ∀ z : ℂ, AEStronglyMeasurable (Y z) (volume.restrict (Ioc 0 x)) := fun z ↦ by
    have hcont : ContinuousOn (cauchySol q z a b) (Ioc 0 x) :=
      (continuousOn_cauchySol hL hq z a b).mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2))
    have hae : Y z =ᵐ[volume.restrict (Ioc 0 x)] cauchySol q z a b := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htL : t ∈ Icc 0 L := ⟨ht.1.le, ht.2.trans hx.2⟩
      dsimp [Y]; simp only [htL, ↓reduceIte]
    exact (hcont.aestronglyMeasurable measurableSet_Ioc).congr hae.symm
  let F : ℂ → ℝ → ℂ := fun z t ↦ ((q t : ℂ) - z ^ 2) * Y z t
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    (-2 * z) * Y z t + ((q t : ℂ) - z ^ 2) * deriv (fun w ↦ Y w t) z
  have hq_meas : AEStronglyMeasurable (fun t : ℝ ↦ (q t : ℂ)) (volume.restrict (Ioc 0 x)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mp
      (intervalIntegrable_q_complex hq h0L hx) |>.aestronglyMeasurable
  have hF_meas : ∀ᶠ z in 𝓝 ρ₀, AEStronglyMeasurable (F z) (volume.restrict (Ioc 0 x)) :=
    Filter.Eventually.of_forall fun z ↦
      (hq_meas.sub aestronglyMeasurable_const).mul (hY_meas z)
  let R₀ : ℝ := ‖ρ₀‖ + 1
  have hF_int : Integrable (F ρ₀) (volume.restrict (Ioc 0 x)) := by
    have hdom : Integrable (fun t ↦ M_sol * |q t| + (M_sol * R₀ ^ 2) * 1)
        (volume.restrict (Ioc 0 x)) :=
      (hint_q.const_mul M_sol).add (hint_const.const_mul _)
    refine hdom.mono' hF_meas.self_of_nhds ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htL : t ∈ Icc 0 L := ⟨ht.1.le, ht.2.trans hx.2⟩
    have hy := hY_bound ρ₀ (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)) t htL
    have hM_nn : 0 ≤ M_sol := by dsimp [M_sol]; positivity
    have hq_sub : ‖(q t : ℂ) - ρ₀ ^ 2‖ ≤ |q t| + R₀ ^ 2 := by
      calc ‖(q t : ℂ) - ρ₀ ^ 2‖ ≤ ‖(q t : ℂ)‖ + ‖ρ₀ ^ 2‖ := norm_sub_le _ _
        _ ≤ |q t| + R₀ ^ 2 := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_pow]
            have : ‖ρ₀‖ ≤ R₀ := by dsimp [R₀]; linarith
            gcongr
    dsimp [F]
    rw [norm_mul]
    calc ‖(q t : ℂ) - ρ₀ ^ 2‖ * ‖Y ρ₀ t‖ ≤ (|q t| + R₀ ^ 2) * M_sol :=
          mul_le_mul hq_sub hy (norm_nonneg _) (by positivity)
      _ = M_sol * |q t| + (M_sol * R₀ ^ 2) * 1 := by ring
  have hF'_meas : AEStronglyMeasurable (F' ρ₀) (volume.restrict (Ioc 0 x)) := by
    have hdY := aestronglyMeasurable_deriv_param hY_meas hY_diff ρ₀
    exact (aestronglyMeasurable_const.mul (hY_meas ρ₀)).add
      ((hq_meas.sub aestronglyMeasurable_const).mul hdY)
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioc 0 x)), ∀ z ∈ Metric.ball ρ₀ 1,
      ‖F' z t‖ ≤ M_sol * |q t| + (M_sol * (2 * R₀ + R₀ ^ 2)) * 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
    have htL : t ∈ Icc 0 L := ⟨ht.1.le, ht.2.trans hx.2⟩
    have hz_norm : ‖z‖ ≤ R₀ := by
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      calc ‖z‖ = ‖(z - ρ₀) + ρ₀‖ := by ring_nf
        _ ≤ ‖z - ρ₀‖ + ‖ρ₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖ρ₀‖ := by linarith
        _ = R₀ := by dsimp [R₀]; ring
    have hz_cl : z ∈ Metric.closedBall ρ₀ 2 := by
      rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hz; linarith
    have hy := hY_bound z hz_cl t htL
    have hdy : ‖deriv (fun w ↦ Y w t) z‖ ≤ M_sol :=
      norm_deriv_le_of_differentiable_of_bound (hY_diff t) (fun w hw ↦ hY_bound w hw t htL) hz
    have hM_nn : 0 ≤ M_sol := by dsimp [M_sol]; positivity
    have hR₀_nn : 0 ≤ R₀ := by dsimp [R₀]; positivity
    have h1 : ‖(-2 * z) * Y z t‖ ≤ 2 * R₀ * M_sol := by
      rw [norm_mul, norm_mul, norm_neg, norm_ofNat]
      have : 2 * ‖z‖ * ‖Y z t‖ ≤ 2 * R₀ * M_sol := by gcongr
      exact this
    have h2 : ‖((q t : ℂ) - z ^ 2) * deriv (fun w ↦ Y w t) z‖ ≤ (|q t| + R₀ ^ 2) * M_sol := by
      rw [norm_mul]
      have hq_sub : ‖(q t : ℂ) - z ^ 2‖ ≤ |q t| + R₀ ^ 2 := by
        calc ‖(q t : ℂ) - z ^ 2‖ ≤ ‖(q t : ℂ)‖ + ‖z ^ 2‖ := norm_sub_le _ _
          _ ≤ |q t| + R₀ ^ 2 := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_pow]; gcongr
      exact mul_le_mul hq_sub hdy (norm_nonneg _) (by positivity)
    dsimp [F']
    calc ‖(-2 * z) * Y z t + ((q t : ℂ) - z ^ 2) * deriv (fun w ↦ Y w t) z‖
        ≤ ‖(-2 * z) * Y z t‖ + ‖((q t : ℂ) - z ^ 2) * deriv (fun w ↦ Y w t) z‖ := norm_add_le _ _
      _ ≤ 2 * R₀ * M_sol + (|q t| + R₀ ^ 2) * M_sol := add_le_add h1 h2
      _ = M_sol * |q t| + (M_sol * (2 * R₀ + R₀ ^ 2)) * 1 := by ring
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioc 0 x)), ∀ z ∈ Metric.ball ρ₀ 1,
      HasDerivAt (fun w ↦ F w t) (F' z t) z := by
    filter_upwards with t z _
    have hsub : HasDerivAt (fun w : ℂ ↦ (q t : ℂ) - w ^ 2) (-2 * z) z := by
      simpa [two_mul, neg_add_rev] using
        ((hasDerivAt_pow 2 z).const_sub (q t : ℂ)).congr_deriv (by ring)
    convert hsub.mul (hY_diff t z).hasDerivAt using 1
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds ρ₀ zero_lt_one) hF_meas hF_int hF'_meas hbound
    ((hint_q.const_mul M_sol).add (hint_const.const_mul _)) hdiff).2
  have hcongr : (fun z : ℂ ↦ cauchySolDeriv q z a b x) =
      fun z : ℂ ↦ b + ∫ t in Ioc 0 x, F z t := by
    ext z
    rw [cauchySolDeriv_def, intervalIntegral.integral_of_le hx.1]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have htL : t ∈ Icc 0 L := ⟨ht.1.le, ht.2.trans hx.2⟩
    dsimp [F, Y]; simp only [htL, ↓reduceIte]
  rw [hcongr]
  exact ((hres.const_add b).differentiableAt)

/-- Entire dependence of $\varphi(\rho, x)$ on $\rho \in \mathbb{C}$. -/
theorem differentiable_phiSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Differentiable ℂ (fun ρ ↦ phiSol q ρ x) :=
  differentiable_cauchySol hL hq 1 0 hx

/-- Entire dependence of $S(\rho, x)$ on $\rho \in \mathbb{C}$. -/
theorem differentiable_sinSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Differentiable ℂ (fun ρ ↦ sinSol q ρ x) :=
  differentiable_cauchySol hL hq 0 1 hx

/-- Entire dependence of $\varphi'(\rho, x)$ on $\rho \in \mathbb{C}$. -/
theorem differentiable_phiDeriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Differentiable ℂ (fun ρ ↦ phiDeriv q ρ x) :=
  differentiable_cauchySolDeriv hL hq 1 0 hx

/-- Entire dependence of $S'(\rho, x)$ on $\rho \in \mathbb{C}$. -/
theorem differentiable_sinDeriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Differentiable ℂ (fun ρ ↦ sinDeriv q ρ x) :=
  differentiable_cauchySolDeriv hL hq 0 1 hx

/-- Entire dependence of $T(\rho, x)$ on $\rho \in \mathbb{C}$. -/
theorem differentiable_termSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Differentiable ℂ (fun ρ ↦ termSol q L ρ x) :=
  (differentiable_sinSol hL (memLp_reflect hq) ⟨sub_nonneg.mpr hx.2, sub_le_self L hx.1⟩).neg

/-- Entire dependence of $T'(\rho, x)$ on $\rho \in \mathbb{C}$. -/
theorem differentiable_termDeriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Differentiable ℂ (fun ρ ↦ termDeriv q L ρ x) :=
  differentiable_sinDeriv hL (memLp_reflect hq) ⟨sub_nonneg.mpr hx.2, sub_le_self L hx.1⟩

/-- Entire dependence of $e(\rho, x)$ on $\rho \in \mathbb{C}$. -/
theorem differentiable_expSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Differentiable ℂ (fun ρ ↦ expSol q ρ x) :=
  (differentiable_phiSol hL hq hx).add
    ((differentiable_id.const_mul I).mul (differentiable_sinSol hL hq hx))

/-- Entire dependence of $e'(\rho, x)$ on $\rho \in \mathbb{C}$. -/
theorem differentiable_expDeriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Differentiable ℂ (fun ρ ↦ expDeriv q ρ x) :=
  (differentiable_phiDeriv hL hq hx).add
    ((differentiable_id.const_mul I).mul (differentiable_sinDeriv hL hq hx))

/-! ### Part 3: Finiteness of spatial zero sets of nontrivial Carathéodory solutions -/

private lemma cauchySol_zero_data (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    cauchySol q ρ 0 0 x = 0 := by
  have hpic : ∀ m : ℕ, ∀ u : ℝ, cauchyPicard q ρ 0 0 m u = 0 := by
    intro m
    induction m with
    | zero => intro u; simp [cauchyPicard_zero, cauchyBase_def]
    | succ m ih => intro u; simp [cauchyPicard_succ, duhamelStep_def, ih]
  simp [cauchySol_def, hpic]

private lemma eq_zero_of_isCaratheodorySol_of_zero_at {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} {y y' : ℝ → ℂ}
    (hy'_cont : ContinuousOn y' (Icc 0 L))
    (hy_int : ∀ x ∈ Icc 0 L, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t)
    (hy'_int : ∀ x ∈ Icc 0 L, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * y t)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 L) (hy0 : y x₀ = 0) (hy'0 : y' x₀ = 0) :
    ∀ x ∈ Icc 0 L, y x = 0 := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hy'_L : IntervalIntegrable y' volume 0 L :=
    (hy'_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
  have hy_cont : ContinuousOn y (Icc 0 L) := by
    refine (continuousOn_const.add ?_).congr fun x hx ↦ hy_int x hx
    rw [← uIcc_of_le hL.le]
    exact (hy'_L.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have hode_L : IntervalIntegrable (fun t ↦ ((q t : ℂ) - ρ ^ 2) * y t) volume 0 L :=
    ((intervalIntegrable_q_complex hq h0L hLL).sub intervalIntegrable_const).mul_continuousOn
      (hy_cont.mono (by rw [uIcc_of_le hL.le]))
  intro x hx
  rcases le_total x₀ x with hle | hge
  · rcases eq_or_lt_of_le hle with rfl | hx₀_lt_x
    · exact hy0
    · have hL₁ : 0 < L - x₀ := sub_pos.mpr (hx₀_lt_x.trans_le hx.2)
      let q₁ : ℝ → ℝ := fun u ↦ q (x₀ + u)
      let y₁ : ℝ → ℂ := fun u ↦ y (x₀ + u)
      let y₁' : ℝ → ℂ := fun u ↦ y' (x₀ + u)
      have hq₁ : MemLp q₁ 2 (volume.restrict (Ioo 0 (L - x₀))) := by
        have hpre : (fun u : ℝ ↦ x₀ + u) ⁻¹' Ioo x₀ L = Ioo 0 (L - x₀) := by
          ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;>
            linarith
        have hmeas : Measurable (fun u : ℝ ↦ x₀ + u) := measurable_const.add measurable_id
        have hmp : MeasurePreserving (fun u : ℝ ↦ x₀ + u)
            (volume.restrict (Ioo 0 (L - x₀))) (volume.restrict (Ioo x₀ L)) := by
          refine ⟨hmeas, ?_⟩
          have hadd := congr_arg (fun μ : Measure ℝ ↦ μ.restrict (Ioo x₀ L))
            (measurePreserving_add_left volume x₀).map_eq
          change (Measure.map (fun u : ℝ ↦ x₀ + u) volume).restrict (Ioo x₀ L) =
            volume.restrict (Ioo x₀ L) at hadd
          rw [Measure.restrict_map hmeas (measurableSet_Ioo (α := ℝ)), hpre] at hadd
          exact hadd
        have hq_sub : MemLp q 2 (volume.restrict (Ioo x₀ L)) :=
          hq.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left hx₀.1) le_rfl)
        exact hq_sub.comp_measurePreserving hmp
      have hmap₁ : MapsTo (fun u : ℝ ↦ x₀ + u) (Icc 0 (L - x₀)) (Icc 0 L) := fun u hu ↦
        ⟨by linarith [hx₀.1, hu.1], by linarith [hu.2]⟩
      have hy₁'_cont : ContinuousOn y₁' (Icc 0 (L - x₀)) :=
        hy'_cont.comp (continuous_const.add continuous_id).continuousOn hmap₁
      have hy₁_int : ∀ u ∈ Icc 0 (L - x₀), y₁ u = y₁ 0 + ∫ t in (0 : ℝ)..u, y₁' t := by
        intro u hu
        have hcomp := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := u) y' x₀
        rw [add_zero] at hcomp
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hy'_L.mono_set (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx₀.1 hx₀.2)))
          (hy'_L.mono_set (uIcc_subset_Icc (mem_uIcc_of_le hx₀.1 hx₀.2)
            (mem_uIcc_of_le (hmap₁ hu).1 (hmap₁ hu).2)))
        have h1 := hy_int (x₀ + u) (hmap₁ hu)
        have h2 := hy_int x₀ hx₀
        dsimp [y₁, y₁']; rw [add_zero, hcomp]
        linear_combination h1 - h2 - hadj
      have hy₁'_int : ∀ u ∈ Icc 0 (L - x₀),
          y₁' u = y₁' 0 + ∫ t in (0 : ℝ)..u, ((q₁ t : ℂ) - ρ ^ 2) * y₁ t := by
        intro u hu
        have hcomp := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := u)
          (fun t ↦ ((q t : ℂ) - ρ ^ 2) * y t) x₀
        rw [add_zero] at hcomp
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hode_L.mono_set (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx₀.1 hx₀.2)))
          (hode_L.mono_set (uIcc_subset_Icc (mem_uIcc_of_le hx₀.1 hx₀.2)
            (mem_uIcc_of_le (hmap₁ hu).1 (hmap₁ hu).2)))
        have h1 := hy'_int (x₀ + u) (hmap₁ hu)
        have h2 := hy'_int x₀ hx₀
        dsimp [y₁, y₁', q₁]; rw [add_zero, hcomp]
        linear_combination h1 - h2 - hadj
      have hx_sub : x - x₀ ∈ Icc 0 (L - x₀) := ⟨sub_nonneg.mpr hle, sub_le_sub_right hx.2 x₀⟩
      have huniq := eq_cauchySol_of_isCaratheodorySol hL₁ hq₁ ρ hy₁'_cont hy₁_int hy₁'_int
        (x - x₀) hx_sub
      have hy₁0 : y₁ 0 = 0 := by simp [y₁, hy0]
      have hy₁'0 : y₁' 0 = 0 := by simp [y₁', hy'0]
      rw [hy₁0, hy₁'0, cauchySol_zero_data] at huniq
      simpa [y₁] using huniq
  · rcases eq_or_lt_of_le hge with rfl | hx_lt_x₀
    · exact hy0
    · have hL₂ : 0 < x₀ := hx.1.trans_lt hx_lt_x₀
      let q₂ : ℝ → ℝ := fun u ↦ q (x₀ - u)
      let y₂ : ℝ → ℂ := fun u ↦ y (x₀ - u)
      let y₂' : ℝ → ℂ := fun u ↦ -y' (x₀ - u)
      have hq₂ : MemLp q₂ 2 (volume.restrict (Ioo 0 x₀)) := by
        have hpre : (fun u : ℝ ↦ x₀ - u) ⁻¹' Ioo 0 x₀ = Ioo 0 x₀ := by
          ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;>
            linarith
        have hmeas : Measurable (fun u : ℝ ↦ x₀ - u) := measurable_const.sub measurable_id
        have hmp : MeasurePreserving (fun u : ℝ ↦ x₀ - u)
            (volume.restrict (Ioo 0 x₀)) (volume.restrict (Ioo 0 x₀)) := by
          refine ⟨hmeas, ?_⟩
          have hsub := congr_arg (fun μ : Measure ℝ ↦ μ.restrict (Ioo 0 x₀))
            (Measure.measurePreserving_sub_left volume x₀).map_eq
          change (Measure.map (fun u : ℝ ↦ x₀ - u) volume).restrict (Ioo 0 x₀) =
            volume.restrict (Ioo 0 x₀) at hsub
          rw [Measure.restrict_map hmeas (measurableSet_Ioo (α := ℝ)), hpre] at hsub
          exact hsub
        have hq_sub : MemLp q 2 (volume.restrict (Ioo 0 x₀)) :=
          hq.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hx₀.2) le_rfl)
        exact hq_sub.comp_measurePreserving hmp
      have hmap₂ : MapsTo (fun u : ℝ ↦ x₀ - u) (Icc 0 x₀) (Icc 0 L) := fun u hu ↦
        ⟨sub_nonneg.mpr hu.2, (sub_le_self x₀ hu.1).trans hx₀.2⟩
      have hy₂'_cont : ContinuousOn y₂' (Icc 0 x₀) :=
        (hy'_cont.comp (continuous_const.sub continuous_id).continuousOn hmap₂).neg
      have hy₂_int : ∀ u ∈ Icc 0 x₀, y₂ u = y₂ 0 + ∫ t in (0 : ℝ)..u, y₂' t := by
        intro u hu
        have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := u) y' x₀
        rw [sub_zero] at hcomp
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hy'_L.mono_set (uIcc_subset_Icc left_mem_uIcc
            (mem_uIcc_of_le (hmap₂ hu).1 (hmap₂ hu).2)))
          (hy'_L.mono_set (uIcc_subset_Icc (mem_uIcc_of_le (hmap₂ hu).1 (hmap₂ hu).2)
            (mem_uIcc_of_le hx₀.1 hx₀.2)))
        have h1 := hy_int x₀ hx₀
        have h2 := hy_int (x₀ - u) (hmap₂ hu)
        dsimp [y₂, y₂']
        rw [sub_zero, intervalIntegral.integral_neg, hcomp]
        linear_combination -h1 + h2 + hadj
      have hy₂'_int : ∀ u ∈ Icc 0 x₀,
          y₂' u = y₂' 0 + ∫ t in (0 : ℝ)..u, ((q₂ t : ℂ) - ρ ^ 2) * y₂ t := by
        intro u hu
        have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := u)
          (fun t ↦ ((q t : ℂ) - ρ ^ 2) * y t) x₀
        rw [sub_zero] at hcomp
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hode_L.mono_set (uIcc_subset_Icc left_mem_uIcc
            (mem_uIcc_of_le (hmap₂ hu).1 (hmap₂ hu).2)))
          (hode_L.mono_set (uIcc_subset_Icc (mem_uIcc_of_le (hmap₂ hu).1 (hmap₂ hu).2)
            (mem_uIcc_of_le hx₀.1 hx₀.2)))
        have h1 := hy'_int x₀ hx₀
        have h2 := hy'_int (x₀ - u) (hmap₂ hu)
        dsimp [y₂, y₂', q₂]
        rw [sub_zero, hcomp]
        linear_combination h1 - h2 - hadj
      have hx_sub : x₀ - x ∈ Icc 0 x₀ := ⟨sub_nonneg.mpr hge, sub_le_self x₀ hx.1⟩
      have huniq := eq_cauchySol_of_isCaratheodorySol hL₂ hq₂ ρ hy₂'_cont hy₂_int hy₂'_int
        (x₀ - x) hx_sub
      have hy₂0 : y₂ 0 = 0 := by simp [y₂, hy0]
      have hy₂'0 : y₂' 0 = 0 := by simp [y₂', hy'0]
      rw [hy₂0, hy₂'0, cauchySol_zero_data] at huniq
      simpa [y₂] using huniq

/-- Finiteness of the spatial zero set $\{x \in [0, L] : y(x) = 0\}$ for every nontrivial
Carathéodory solution $y$ of $-y'' + q(x) y = \rho^2 y$ on $[0, L]$. -/
theorem finite_zero_set_of_isCaratheodorySol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} {y : ℝ → ℂ}
    (hy : IsCaratheodorySol q L ρ y) (hne : ∃ x ∈ Icc 0 L, y x ≠ 0) :
    ({x ∈ Icc 0 L | y x = 0}).Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  rcases hy with ⟨y', hy'_cont, hy_int, hy'_int⟩
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hy'_L : IntervalIntegrable y' volume 0 L :=
    (hy'_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
  have hy_cont : ContinuousOn y (Icc 0 L) := by
    refine (continuousOn_const.add ?_).congr fun x hx ↦ hy_int x hx
    rw [← uIcc_of_le hL.le]
    exact (hy'_L.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  let f := hinf.natEmbedding
  let seq : ℕ → ℝ := fun n ↦ (f n : ℝ)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Icc 0 L := fun n ↦ (f n).property.1
  have hseq_zero : ∀ n : ℕ, y (seq n) = 0 := fun n ↦ (f n).property.2
  have hseq_inj : Function.Injective seq := Subtype.val_injective.comp f.injective
  obtain ⟨x₀, hx₀, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hseq_mem
  let x_k : ℕ → ℝ := seq ∘ φ
  have hxk_mem : ∀ k : ℕ, x_k k ∈ Icc 0 L := fun k ↦ hseq_mem (φ k)
  have hxk_zero : ∀ k : ℕ, y (x_k k) = 0 := fun k ↦ hseq_zero (φ k)
  have hxk_inj : Function.Injective x_k := hseq_inj.comp hφ_mono.injective
  have hy0 : y x₀ = 0 := by
    have ht_within : Tendsto x_k atTop (𝓝[Icc 0 L] x₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
        (Filter.Eventually.of_forall hxk_mem)
    have hy_tend : Tendsto (y ∘ x_k) atTop (𝓝 (y x₀)) :=
      (hy_cont.continuousWithinAt hx₀).tendsto.comp ht_within
    have hzero_tend : Tendsto (y ∘ x_k) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ (hxk_zero k).symm
    exact tendsto_nhds_unique hy_tend hzero_tend
  have hy'0 : y' x₀ = 0 := by
    by_contra hy'0_ne
    have hnorm : 0 < ‖y' x₀‖ := norm_pos_iff.mpr hy'0_ne
    have hc := Metric.continuousOn_iff.mp hy'_cont x₀ hx₀ (‖y' x₀‖ / 2) (half_pos hnorm)
    rcases hc with ⟨δ, hδ, hδ_bound⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_tend δ hδ
    have hne_pair : x_k N ≠ x_k (N + 1) := hxk_inj.ne (by omega)
    have hex_k : ∃ k : ℕ, x_k k ≠ x₀ ∧ dist (x_k k) x₀ < δ := by
      by_cases hN0 : x_k N = x₀
      · refine ⟨N + 1, ?_, hN (N + 1) (by omega)⟩
        rw [← hN0]; exact hne_pair.symm
      · exact ⟨N, hN0, hN N le_rfl⟩
    rcases hex_k with ⟨k, hxk_ne, hxk_dist⟩
    set z : ℝ := x_k k
    have hzL : z ∈ Icc 0 L := hxk_mem k
    have hint_zero : (∫ t in x₀..z, y' t) = 0 := by
      have hadj : (∫ t in (0 : ℝ)..x₀, y' t) + ∫ t in x₀..z, y' t = ∫ t in (0 : ℝ)..z, y' t :=
        intervalIntegral.integral_add_adjacent_intervals
          (hy'_L.mono_set (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx₀.1 hx₀.2)))
          (hy'_L.mono_set (uIcc_subset_Icc (mem_uIcc_of_le hx₀.1 hx₀.2)
            (mem_uIcc_of_le hzL.1 hzL.2)))
      have h1 := hy_int z hzL
      have h2 := hy_int x₀ hx₀
      rw [hxk_zero k] at h1
      rw [hy0] at h2
      linear_combination hadj - h1 + h2
    have hconst_norm : ‖∫ t in x₀..z, y' x₀‖ = ‖y' x₀‖ * |z - x₀| := by
      rw [intervalIntegral.integral_const, Complex.real_smul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_comm]
    have hdiff_norm : ‖∫ t in x₀..z, (y' x₀ - y' t)‖ ≤ (‖y' x₀‖ / 2) * |z - x₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      have ht_uIcc : t ∈ uIcc x₀ z := uIoc_subset_uIcc ht
      have htL : t ∈ Icc 0 L := uIcc_subset_Icc hx₀ hzL ht_uIcc
      have ht_dist : dist t x₀ < δ := by
        rw [Real.dist_eq] at hxk_dist ⊢
        rcases le_total x₀ z with hxz | hzx
        · rw [uIcc_of_le hxz] at ht_uIcc
          rw [abs_of_nonneg (sub_nonneg.mpr ht_uIcc.1)]
          rw [abs_of_nonneg (sub_nonneg.mpr hxz)] at hxk_dist
          linarith [ht_uIcc.2]
        · rw [uIcc_comm, uIcc_of_le hzx] at ht_uIcc
          rw [abs_of_nonpos (sub_nonpos.mpr ht_uIcc.2)]
          rw [abs_of_nonpos (sub_nonpos.mpr hzx)] at hxk_dist
          linarith [ht_uIcc.1]
      rw [← dist_eq_norm, dist_comm]
      exact (hδ_bound t htL ht_dist).le
    have hsub_eq : (∫ t in x₀..z, y' x₀) = ∫ t in x₀..z, (y' x₀ - y' t) := by
      have hz_int : IntervalIntegrable y' volume x₀ z :=
        hy'_L.mono_set (uIcc_subset_Icc (mem_uIcc_of_le hx₀.1 hx₀.2)
          (mem_uIcc_of_le hzL.1 hzL.2))
      rw [intervalIntegral.integral_sub intervalIntegrable_const hz_int, hint_zero, sub_zero]
    have habs_pos : 0 < |z - x₀| := abs_pos.mpr (sub_ne_zero.mpr hxk_ne)
    have hcontra : ‖y' x₀‖ * |z - x₀| ≤ (‖y' x₀‖ / 2) * |z - x₀| := by
      rw [← hconst_norm, hsub_eq]; exact hdiff_norm
    nlinarith
  rcases hne with ⟨x_ne, hx_ne_mem, hx_ne_val⟩
  exact hx_ne_val (eq_zero_of_isCaratheodorySol_of_zero_at hL hq hy'_cont hy_int hy'_int
    hx₀ hy0 hy'0 x_ne hx_ne_mem)

/-- Almost-everywhere nonvanishing on $(0, L)$ of every nontrivial Carathéodory solution. -/
theorem ae_ne_zero_of_isCaratheodorySol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} {y : ℝ → ℂ}
    (hy : IsCaratheodorySol q L ρ y) (hne : ∃ x ∈ Icc 0 L, y x ≠ 0) :
    ∀ᵐ x ∂(volume.restrict (Ioo 0 L)), y x ≠ 0 := by
  have hfin : ({x ∈ Icc 0 L | y x = 0}).Finite :=
    finite_zero_set_of_isCaratheodorySol hL hq hy hne
  have hsub : {x ∈ Ioo 0 L | y x = 0} ⊆ {x ∈ Icc 0 L | y x = 0} := fun x hx ↦
    ⟨Ioo_subset_Icc_self hx.1, hx.2⟩
  have hnull : volume {x ∈ Ioo 0 L | y x = 0} = 0 := (hfin.subset hsub).measure_zero volume
  rw [ae_iff, Measure.restrict_apply']
  · convert hnull using 2
    ext x; simp [and_comm]
  · exact measurableSet_Ioo

end SturmLiouville
