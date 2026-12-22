/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyL2
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition
import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel
import TauCeti.MeasureTheory.Integral.DistRpow

/-!
# Weak-$(1,1)$ and Maximal Bounds for the Lipschitz-Graph Cauchy Integral

This module builds on the uniform $L^2(\mathbb{R})$ bound
`Complex.eLpNorm_lipschitzCauchyOp_le` from `CauchyL2` to establish:

1. **Standard kernel smoothness and continuity**:
   `Complex.lipschitzCauchyOp φ ε f` is continuous on $\mathbb{R}$ for every
   $f \in L^2(\mathbb{R})$ and $\varepsilon > 0$.
2. **Uniform weak-$(1,1)$ bound for `Complex.lipschitzCauchyOp`**:
   via `ContinuousLinearMap.mul_volume_lt_enorm_le_of_norm_sub_le_mul_rpow`.
3. **Cotlar's pointwise inequality** and uniform $L^2(\mathbb{R})$ boundedness for
   the smooth maximal Cauchy operator
   `Complex.lipschitzCauchyMaxOp φ ε₀ f x = ⨆ ε ≥ ε₀, ‖lipschitzCauchyOp φ ε f x‖ₑ`.
4. **Uniform weak-$(1,1)$ bound for `Complex.lipschitzCauchyMaxOp`**:
   via the Calderón–Zygmund decomposition `TauCeti.calderonZygmundCubes`,
   `TauCeti.calderonZygmundGood`, and `TauCeti.calderonZygmundBad`.
-/

@[expose] public section

namespace Complex

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

/-! ### 1. Standard kernel smoothness and continuity of `lipschitzCauchyOp` -/

/-- Standard Calderón–Zygmund smoothness estimate for the smooth Cauchy kernel composed with a
Lipschitz graph, in the second variable. -/
theorem norm_smoothCauchyKernel_lipschitz_sub_right_le {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) {a b c : ℝ} (habc : 2 * |b - c| ≤ |a - c|) :
    ‖smoothCauchyKernel ε (lipschitzGraphPt φ a - lipschitzGraphPt φ b) -
        smoothCauchyKernel ε (lipschitzGraphPt φ a - lipschitzGraphPt φ c)‖ ≤
      6 * (1 + (L₀ : ℝ)) * |b - c| / |a - c| ^ 2 := by
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  have hL₁ : 0 < L₁ := by positivity
  by_cases hac : a = c
  · subst hac
    simp only [sub_self, abs_zero] at habc ⊢
    have hbc : b = a := sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [abs_nonneg (b - a)]))
    subst hbc
    simp
  have hac_pos : 0 < |a - c| := abs_pos.mpr (sub_ne_zero.mpr hac)
  set w₁ : ℂ := lipschitzGraphPt φ a - lipschitzGraphPt φ b
  set w₂ : ℂ := lipschitzGraphPt φ a - lipschitzGraphPt φ c
  have hdiff : w₂ - w₁ = lipschitzGraphPt φ b - lipschitzGraphPt φ c := by
    simp only [w₁, w₂]; ring
  have hdiff_le : ‖w₂ - w₁‖ ≤ L₁ * |b - c| := by
    rw [hdiff]
    exact norm_lipschitzGraphPt_sub_le hφ b c
  have hw₂_ge : |a - c| ≤ ‖w₂‖ := abs_sub_le_norm_lipschitzGraphPt_sub φ a c
  have hw₁_ge : |a - c| / 2 ≤ ‖w₁‖ := by
    have hab : |a - c| / 2 ≤ |a - b| := by
      have htri : |a - c| ≤ |a - b| + |b - c| := by
        simpa [sub_add_sub_cancel] using abs_add_le (a - b) (b - c)
      linarith
    exact hab.trans (abs_sub_le_norm_lipschitzGraphPt_sub φ a b)
  by_cases hcase : 2 * ‖w₂ - w₁‖ ≤ ‖w₂‖
  · rw [norm_sub_rev]
    calc ‖smoothCauchyKernel ε w₂ - smoothCauchyKernel ε w₁‖
        ≤ 6 * ‖w₂ - w₁‖ / ‖w₂‖ ^ 2 := norm_smoothCauchyKernel_sub_le hε hcase
      _ ≤ 6 * (L₁ * |b - c|) / |a - c| ^ 2 := by
          gcongr
      _ = 6 * L₁ * |b - c| / |a - c| ^ 2 := by ring
  · push Not at hcase
    have hlt : |a - c| < 2 * L₁ * |b - c| := by
      calc |a - c| ≤ ‖w₂‖ := hw₂_ge
        _ < 2 * ‖w₂ - w₁‖ := hcase
        _ ≤ 2 * (L₁ * |b - c|) := by linarith
        _ = 2 * L₁ * |b - c| := by ring
    have hw₁_inv : ‖w₁‖⁻¹ ≤ 2 / |a - c| := by
      rw [div_eq_mul_inv]
      have hpos : 0 < |a - c| / 2 := by positivity
      calc ‖w₁‖⁻¹ ≤ (|a - c| / 2)⁻¹ := inv_anti₀ hpos hw₁_ge
        _ = 2 * |a - c|⁻¹ := by field_simp
    have hw₂_inv : ‖w₂‖⁻¹ ≤ 1 / |a - c| := by
      rw [one_div]
      exact inv_anti₀ hac_pos hw₂_ge
    calc ‖smoothCauchyKernel ε w₁ - smoothCauchyKernel ε w₂‖
        ≤ ‖smoothCauchyKernel ε w₁‖ + ‖smoothCauchyKernel ε w₂‖ := norm_sub_le _ _
      _ ≤ ‖w₁‖⁻¹ + ‖w₂‖⁻¹ :=
          add_le_add (norm_smoothCauchyKernel_le_inv ε w₁) (norm_smoothCauchyKernel_le_inv ε w₂)
      _ ≤ 2 / |a - c| + 1 / |a - c| := add_le_add hw₁_inv hw₂_inv
      _ = 3 / |a - c| := by ring
      _ = 3 * |a - c| / |a - c| ^ 2 := by field_simp
      _ ≤ 3 * (2 * L₁ * |b - c|) / |a - c| ^ 2 := by gcongr
      _ = 6 * L₁ * |b - c| / |a - c| ^ 2 := by ring

/-- Standard Calderón–Zygmund smoothness estimate for the smooth Cauchy kernel composed with a
Lipschitz graph, in the first variable. -/
theorem norm_smoothCauchyKernel_lipschitz_sub_left_le {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) {a b c : ℝ} (habc : 2 * |b - c| ≤ |a - c|) :
    ‖smoothCauchyKernel ε (lipschitzGraphPt φ b - lipschitzGraphPt φ a) -
        smoothCauchyKernel ε (lipschitzGraphPt φ c - lipschitzGraphPt φ a)‖ ≤
      6 * (1 + (L₀ : ℝ)) * |b - c| / |a - c| ^ 2 := by
  have h1 : lipschitzGraphPt φ b - lipschitzGraphPt φ a =
      -(lipschitzGraphPt φ a - lipschitzGraphPt φ b) := by ring
  have h2 : lipschitzGraphPt φ c - lipschitzGraphPt φ a =
      -(lipschitzGraphPt φ a - lipschitzGraphPt φ c) := by ring
  rw [h1, h2, smoothCauchyKernel_neg, smoothCauchyKernel_neg, sub_neg_eq_add, neg_add_eq_sub,
    norm_sub_rev]
  exact norm_smoothCauchyKernel_lipschitz_sub_right_le hφ hε habc

/-- Continuity of `Complex.lipschitzCauchyOp φ ε f` for every $f \in L^2(\mathbb{R})$ and
$\varepsilon > 0$. -/
theorem continuous_lipschitzCauchyOp {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    Continuous (lipschitzCauchyOp φ ε f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  change ContinuousAt (fun x ↦ ∫ y : ℝ,
    smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f y) x₀
  set g : ℝ → ℝ := fun y ↦ if |y - x₀| ≤ 2 then ε⁻¹ else 2 / |y - x₀|
  have hg_meas : Measurable g := by
    refine Measurable.ite (measurableSet_le (continuous_abs.comp (continuous_id.sub
      continuous_const)).measurable measurable_const) measurable_const
      (measurable_const.div (continuous_abs.comp (continuous_id.sub continuous_const)).measurable)
  have hg_memLp : MemLp g 2 volume := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hg_meas.aestronglyMeasurable, ENNReal.toReal_ofNat]
    set S : Set ℝ := Metric.closedBall x₀ 2
    have hS : MeasurableSet S := isClosed_closedBall.measurableSet
    rw [← lintegral_add_compl _ hS]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · have hle1 : ∫⁻ y in S, ‖g y‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (ε⁻¹ ^ 2) * volume S := by
        calc ∫⁻ y in S, ‖g y‖ₑ ^ (2 : ℝ)
            ≤ ∫⁻ _ in S, ENNReal.ofReal (ε⁻¹ ^ 2) := by
              refine setLIntegral_mono' hS fun y hy ↦ ?_
              have hdist : |y - x₀| ≤ 2 := by
                simpa [S, Metric.mem_closedBall, Real.dist_eq] using hy
              simp only [g, hdist, ↓reduceIte, Real.eNorm_eq_ofReal (by positivity : 0 ≤ ε⁻¹),
                ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity : 0 ≤ ε⁻¹)]
              exact le_rfl
          _ = ENNReal.ofReal (ε⁻¹ ^ 2) * volume S := setLIntegral_const _ _
      exact hle1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top)
    · have hle2 : ∫⁻ y in Sᶜ, ‖g y‖ₑ ^ (2 : ℝ) ≤
          4 * ∫⁻ y in {y : ℝ | 2 < dist y x₀}, ENNReal.ofReal (dist y x₀ ^ (-2 : ℝ)) := by
        have hSc : Sᶜ = {y : ℝ | 2 < dist y x₀} := by
          ext y; simp [S, Metric.mem_closedBall]
        rw [hSc, ← lintegral_const_mul' 4 _ (by norm_num)]
        refine setLIntegral_mono' (isOpen_lt continuous_const (continuous_id.dist
          continuous_const)).measurableSet fun y hy ↦ ?_
        have hgt : 2 < |y - x₀| := by simpa [Real.dist_eq] using hy
        have hnot : ¬ |y - x₀| ≤ 2 := not_le.mpr hgt
        have hpos : 0 < |y - x₀| := by linarith
        simp only [g, hnot, ↓reduceIte, Real.eNorm_eq_ofReal (by positivity : 0 ≤ 2 / |y - x₀|),
          ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 / |y - x₀|)]
        have hval : (2 / |y - x₀|) ^ 2 = 4 * dist y x₀ ^ (-2 : ℝ) := by
          rw [Real.dist_eq, Real.rpow_neg hpos.le, Real.rpow_two]
          field_simp
          norm_num
        rw [hval, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      have htail : ∫⁻ y in {y : ℝ | 2 < dist y x₀}, ENNReal.ofReal (dist y x₀ ^ (-2 : ℝ)) ≤
          2 * ENNReal.ofReal (2 ^ (1 : ℝ) / (1 - 2 ^ (1 - 2 : ℝ)) * (2 : ℝ) ^ (1 - 2 : ℝ)) := by
        refine TauCeti.setLIntegral_ofReal_dist_rpow_neg_le (A := 2) (n := 1) (s := 2) (R := 2)
          (fun r hr ↦ ?_) (by norm_num) (by norm_num)
        rw [Real.volume_ball, Real.rpow_one, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      exact (hle2.trans (mul_le_mul_right htail 4)).trans_lt (by finiteness)
  have hbound_int : Integrable (fun y : ℝ ↦ g y * ‖f y‖) volume :=
    hg_memLp.integrable_mul hf.norm
  refine MeasureTheory.continuousAt_of_dominated (bound := fun y ↦ g y * ‖f y‖) ?_ ?_ hbound_int ?_
  · exact Filter.Eventually.of_forall fun x ↦
      (integrable_smoothCauchyKernel_lipschitz_mul hφ hε hf x).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hx_lt : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    dsimp only [g]
    split_ifs with hle
    · exact norm_smoothCauchyKernel_le_inv_eps hε _
    · push Not at hle
      have hyx_ge : |y - x₀| / 2 ≤ |y - x| := by
        have htri : |y - x₀| ≤ |y - x| + |x - x₀| := by
          simpa [sub_add_sub_cancel] using abs_add_le (y - x) (x - x₀)
        linarith
      have hpos : 0 < |y - x₀| / 2 := by linarith
      calc ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)‖
          ≤ ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖⁻¹ := norm_smoothCauchyKernel_le_inv _ _
        _ ≤ |y - x|⁻¹ :=
            inv_anti₀ (hpos.trans_le hyx_ge) (abs_sub_le_norm_lipschitzGraphPt_sub φ y x)
        _ ≤ (|y - x₀| / 2)⁻¹ := inv_anti₀ hpos hyx_ge
        _ = 2 / |y - x₀| := by field_simp
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    have hγ : Continuous (lipschitzGraphPt φ) := by
      rw [show lipschitzGraphPt φ = fun t : ℝ ↦ (t : ℂ) + I * (φ t : ℂ) from
        funext (lipschitzGraphPt_def φ)]
      exact Complex.continuous_ofReal.add
        (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous))
    exact (((continuous_smoothCauchyKernel hε).comp (continuous_const.sub hγ)).mul
      continuous_const).continuousAt

/-! ### 2. Uniform weak-$(1,1)$ bound for `lipschitzCauchyOp` -/

/-- Uniform weak-$(1,1)$ constant for `Complex.lipschitzCauchyOp` on an `L₀`-Lipschitz graph. -/
noncomputable def lipschitzCauchyWeak1Const (L₀ : ℝ≥0) : ℝ :=
  2 * (4 * lipschitzCauchyL2Const L₀ ^ 2 + 1) + 96 * (1 + (L₀ : ℝ))

theorem lipschitzCauchyWeak1Const_def (L₀ : ℝ≥0) :
    lipschitzCauchyWeak1Const L₀ =
      2 * (4 * lipschitzCauchyL2Const L₀ ^ 2 + 1) + 96 * (1 + (L₀ : ℝ)) :=
  rfl

theorem lipschitzCauchyWeak1Const_pos (L₀ : ℝ≥0) : 0 < lipschitzCauchyWeak1Const L₀ := by
  rw [lipschitzCauchyWeak1Const_def]
  positivity

theorem lipschitzCauchyWeak1Const_nonneg (L₀ : ℝ≥0) : 0 ≤ lipschitzCauchyWeak1Const L₀ :=
  (lipschitzCauchyWeak1Const_pos L₀).le

private lemma dist_fin1_eq (x y : Fin 1 → ℝ) : dist x y = |x 0 - y 0| := by
  rw [dist_pi_def]
  simp [Real.dist_eq, Finset.univ_unique]

private lemma lipschitzCauchyOp_congr_ae {φ : ℝ → ℝ} {ε : ℝ} {f g : ℝ → ℂ}
    (hfg : f =ᵐ[volume] g) (x : ℝ) :
    lipschitzCauchyOp φ ε f x = lipschitzCauchyOp φ ε g x := by
  simp only [lipschitzCauchyOp_def]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with y hy
  rw [hy]

/-- Uniform weak-$(1,1)$ bound for `Complex.lipschitzCauchyOp φ ε` on $L^2(\mathbb{R})$. -/
theorem mul_volume_lt_enorm_lipschitzCauchyOp_le {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (t : ℝ≥0∞) :
    t * volume {x : ℝ | t < ‖lipschitzCauchyOp φ ε f x‖ₑ} ≤
      ENNReal.ofReal (lipschitzCauchyWeak1Const L₀) * ∫⁻ x, ‖f x‖ₑ := by
  set e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hes : MeasurePreserving e.symm volume volume := he.symm
  set C₂ : ℝ := lipschitzCauchyL2Const L₀
  have hC₂_nn : 0 ≤ C₂ := lipschitzCauchyL2Const_nonneg L₀
  -- Build the continuous linear operator on `Lp ℂ 2 (volume : Measure (Fin 1 → ℝ))`.
  have hmem_pull : ∀ u : Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)),
      MemLp (fun y : ℝ ↦ (u : (Fin 1 → ℝ) → ℂ) (e.symm y)) 2 volume := fun u ↦
    (Lp.memLp u).comp_measurePreserving hes
  have hmem_push : ∀ u : Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)),
      MemLp (fun x : Fin 1 → ℝ ↦
        lipschitzCauchyOp φ ε (fun y ↦ (u : (Fin 1 → ℝ) → ℂ) (e.symm y)) (e x)) 2 volume :=
    fun u ↦ (memLp_two_lipschitzCauchyOp hφ hε (hmem_pull u)).comp_measurePreserving he
  let T_lin : Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)) →ₗ[ℝ]
      Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)) :=
    { toFun := fun u ↦ (hmem_push u).toLp _
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [(hmem_push (u + v)).coeFn_toLp, Lp.coeFn_add ((hmem_push u).toLp _)
          ((hmem_push v).toLp _), (hmem_push u).coeFn_toLp, (hmem_push v).coeFn_toLp]
          with x hx1 hx2 hx3 hx4
        rw [hx1, hx2, Pi.add_apply, hx3, hx4]
        have hadd_ae :
            (fun y : ℝ ↦ ((u + v : Lp ℂ 2 volume) : (Fin 1 → ℝ) → ℂ) (e.symm y)) =ᵐ[volume]
            fun y ↦ (u : (Fin 1 → ℝ) → ℂ) (e.symm y) + (v : (Fin 1 → ℝ) → ℂ) (e.symm y) :=
          hes.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add u v)
        rw [lipschitzCauchyOp_congr_ae hadd_ae (e x)]
        exact lipschitzCauchyOp_add_of_memLp hφ hε (hmem_pull u) (hmem_pull v) (e x)
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [(hmem_push (c • u)).coeFn_toLp, Lp.coeFn_smul c ((hmem_push u).toLp _),
          (hmem_push u).coeFn_toLp] with x hx1 hx2 hx3
        rw [hx1, RingHom.id_apply, hx2, Pi.smul_apply, hx3]
        have hsmul_ae : (fun y : ℝ ↦ ((c • u : Lp ℂ 2 volume) : (Fin 1 → ℝ) → ℂ) (e.symm y))
            =ᵐ[volume] fun y ↦ (c : ℂ) * (u : (Fin 1 → ℝ) → ℂ) (e.symm y) := by
          filter_upwards [hes.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c u)] with y hy
          simpa [Complex.real_smul] using hy
        rw [lipschitzCauchyOp_congr_ae hsmul_ae (e x), lipschitzCauchyOp_const_mul,
          Complex.real_smul] }
  have hT_bd : ∀ u : Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)), ‖T_lin u‖ ≤ C₂ * ‖u‖ := by
    intro u
    have he1 : ‖T_lin u‖ₑ ≤ ENNReal.ofReal C₂ * ‖u‖ₑ := by
      have h1 : ‖T_lin u‖ₑ = eLpNorm (fun x : Fin 1 → ℝ ↦
          lipschitzCauchyOp φ ε (fun y ↦ (u : (Fin 1 → ℝ) → ℂ) (e.symm y)) (e x)) 2 volume := by
        rw [Lp.eNorm_def]
        exact eLpNorm_congr_ae (hmem_push u).coeFn_toLp
      have h2 : eLpNorm (fun x : Fin 1 → ℝ ↦
          lipschitzCauchyOp φ ε (fun y ↦ (u : (Fin 1 → ℝ) → ℂ) (e.symm y)) (e x)) 2 volume =
          eLpNorm (lipschitzCauchyOp φ ε (fun y ↦ (u : (Fin 1 → ℝ) → ℂ) (e.symm y))) 2 volume :=
        eLpNorm_comp_measurePreserving
          (continuous_lipschitzCauchyOp hφ hε (hmem_pull u)).aestronglyMeasurable he
      have h3 : eLpNorm (fun y : ℝ ↦ (u : (Fin 1 → ℝ) → ℂ) (e.symm y)) 2 volume = ‖u‖ₑ := by
        rw [Lp.eNorm_def]
        exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u) hes
      rw [h1, h2, ← h3]
      exact eLpNorm_lipschitzCauchyOp_le hφ hε (hmem_pull u)
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) he1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₂_nn, toReal_eNorm, toReal_eNorm] at hto
  let T : Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)) →L[ℝ] Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)) :=
    T_lin.mkContinuous C₂ hT_bd
  have hT_norm : ‖T‖ₑ ≤ ENNReal.ofReal C₂ := by
    have hle : ‖T‖ ≤ C₂ := LinearMap.mkContinuous_norm_le T_lin hC₂_nn hT_bd
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hle
  -- Define the standard kernel on `Fin 1 → ℝ`.
  let K : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℂ →L[ℝ] ℂ := fun x y ↦
    ContinuousLinearMap.mul ℝ ℂ (smoothCauchyKernel ε (lipschitzGraphPt φ (y 0) -
      lipschitzGraphPt φ (x 0)))
  have hKm : StronglyMeasurable (Function.uncurry K) := by
    have hγ : Continuous (lipschitzGraphPt φ) := by
      rw [show lipschitzGraphPt φ = fun s : ℝ ↦ (s : ℂ) + I * (φ s : ℂ) from
        funext (lipschitzGraphPt_def φ)]
      exact Complex.continuous_ofReal.add
        (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous))
    have hcont : Continuous (Function.uncurry K) :=
      (ContinuousLinearMap.mul ℝ ℂ).continuous.comp <|
        (continuous_smoothCauchyKernel hε).comp <|
          (hγ.comp ((continuous_apply (0 : Fin 1)).comp continuous_snd)).sub
            (hγ.comp ((continuous_apply (0 : Fin 1)).comp continuous_fst))
    exact hcont.stronglyMeasurable
  set Ck : ℝ≥0 := ⟨6 * (1 + (L₀ : ℝ)), by positivity⟩
  have hK : ∀ x y y' : Fin 1 → ℝ, 2 * dist y y' < dist x y' →
      ‖K x y - K x y'‖ ≤ Ck * (dist y y' ^ (1 : ℝ) *
        dist x y' ^ (-(Fintype.card (Fin 1) + (1 : ℝ)))) := by
    intro x y y' hdist
    have hdist' : 2 * |y 0 - y' 0| ≤ |x 0 - y' 0| := by
      simpa only [dist_fin1_eq] using hdist.le
    have hsub : K x y - K x y' = ContinuousLinearMap.mul ℝ ℂ
        (smoothCauchyKernel ε (lipschitzGraphPt φ (y 0) - lipschitzGraphPt φ (x 0)) -
          smoothCauchyKernel ε (lipschitzGraphPt φ (y' 0) - lipschitzGraphPt φ (x 0))) := by
      ext z; simp [K]
    rw [hsub]
    have h1 := (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans
      (norm_smoothCauchyKernel_lipschitz_sub_left_le hφ hε hdist')
    refine h1.trans_eq ?_
    have hCk_val : (Ck : ℝ) = 6 * (1 + (L₀ : ℝ)) := rfl
    rw [hCk_val]
    simp only [Fintype.card_unique, Nat.cast_one, dist_fin1_eq, Real.rpow_one]
    have hexp : -(1 + (1 : ℝ)) = (-2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (abs_nonneg _), Real.rpow_two, div_eq_mul_inv]
    ring
  have hrep : ∀ (b : Lp ℂ 2 (volume : Measure (Fin 1 → ℝ))) (y : Fin 1 → ℝ) (r : ℝ),
      (∀ᵐ x, x ∉ closedBall y r → b x = 0) →
        ∀ᵐ x, x ∉ closedBall y r → T b x = ∫ z, K x z (b z) := by
    intro b _ _ _
    filter_upwards [(hmem_push b).coeFn_toLp] with x hx _
    change ((hmem_push b).toLp _ : (Fin 1 → ℝ) → ℂ) x = _
    rw [hx, lipschitzCauchyOp_def]
    have hcomp := he.symm.integral_comp' (g := fun z : Fin 1 → ℝ ↦ K x z (b z))
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [K, e]
  -- Lift `f` to `F : Lp ℂ 2 (volume : Measure (Fin 1 → ℝ))`.
  have hF_mem : MemLp (fun x : Fin 1 → ℝ ↦ f (e x)) 2 volume := hf.comp_measurePreserving he
  set F : Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)) := hF_mem.toLp _
  have hweak := ContinuousLinearMap.mul_volume_lt_enorm_le_of_norm_sub_le_mul_rpow
    T hKm (C := Ck) (δ := 1) zero_lt_one hK hrep F t
  -- Compare LHS and RHS with the 1D quantities.
  have hT_F_ae : (T F : (Fin 1 → ℝ) → ℂ) =ᵐ[volume]
      fun x : Fin 1 → ℝ ↦ lipschitzCauchyOp φ ε f (e x) := by
    have hF_pull : (fun y : ℝ ↦ (F : (Fin 1 → ℝ) → ℂ) (e.symm y)) =ᵐ[volume] f := by
      filter_upwards [hes.quasiMeasurePreserving.ae_eq_comp hF_mem.coeFn_toLp] with y hy
      simpa [F, e] using hy
    filter_upwards [(hmem_push F).coeFn_toLp] with x hx
    change ((hmem_push F).toLp _ : (Fin 1 → ℝ) → ℂ) x = _
    rw [hx]
    exact lipschitzCauchyOp_congr_ae hF_pull (e x)
  have hlhs : volume {x : ℝ | t < ‖lipschitzCauchyOp φ ε f x‖ₑ} =
      volume {x : Fin 1 → ℝ | t < ‖T F x‖ₑ} := by
    have h1 : volume {x : ℝ | t < ‖lipschitzCauchyOp φ ε f x‖ₑ} =
        volume (e ⁻¹' {x : ℝ | t < ‖lipschitzCauchyOp φ ε f x‖ₑ}) :=
      (he.measure_preimage_emb e.measurableEmbedding _).symm
    rw [h1]
    refine measure_congr ?_
    filter_upwards [hT_F_ae] with x hx
    change t < ‖lipschitzCauchyOp φ ε f (e x)‖ₑ ↔ t < ‖T F x‖ₑ
    rw [hx]
  have hrhs_int : ∫⁻ x : Fin 1 → ℝ, ‖F x‖ₑ = ∫⁻ x : ℝ, ‖f x‖ₑ := by
    calc ∫⁻ x : Fin 1 → ℝ, ‖F x‖ₑ
        = ∫⁻ x : Fin 1 → ℝ, ‖f (e x)‖ₑ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hF_mem.coeFn_toLp] with x hx
          rw [hx]
      _ = ∫⁻ x : ℝ, ‖f x‖ₑ := he.lintegral_comp_emb e.measurableEmbedding (fun x ↦ ‖f x‖ₑ)
  have hconst : (2 : ℝ≥0∞) ^ Fintype.card (Fin 1) * (4 * ‖T‖ₑ ^ 2 + 1) +
        4 * ((Ck : ℝ≥0∞) * ENNReal.ofReal (4 ^ Fintype.card (Fin 1) / (2 ^ (1 : ℝ) - 1))) ≤
      ENNReal.ofReal (lipschitzCauchyWeak1Const L₀) := by
    rw [lipschitzCauchyWeak1Const_def, Fintype.card_unique, pow_one, pow_one, Real.rpow_one]
    have hsub2 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hsub2, div_one]
    have hCk_coe : (Ck : ℝ≥0∞) = ENNReal.ofReal (6 * (1 + (L₀ : ℝ))) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
    rw [hCk_coe]
    have h1 : (2 : ℝ≥0∞) * (4 * ‖T‖ₑ ^ 2 + 1) ≤
        ENNReal.ofReal (2 * (4 * C₂ ^ 2 + 1)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by norm_num),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow hC₂_nn,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
      gcongr
    have h2 : (4 : ℝ≥0∞) * (ENNReal.ofReal (6 * (1 + (L₀ : ℝ))) * ENNReal.ofReal 4) =
        ENNReal.ofReal (96 * (1 + (L₀ : ℝ))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat (n := 4),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [h2, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add_left h1 _
  rw [hlhs]
  calc t * volume {x : Fin 1 → ℝ | t < ‖T F x‖ₑ}
      ≤ _ := hweak
    _ = _ * ∫⁻ x : ℝ, ‖f x‖ₑ := by rw [hrhs_int]
    _ ≤ ENNReal.ofReal (lipschitzCauchyWeak1Const L₀) * ∫⁻ x : ℝ, ‖f x‖ₑ :=
        mul_le_mul_left hconst _

/-! ### 3. Smooth maximal Cauchy operator, Cotlar's inequality, and $L^2(\mathbb{R})$ bound -/

/-- The smooth maximal truncated Cauchy integral on the graph of `φ`, over all truncation scales
$\varepsilon \ge \varepsilon_0$. -/
noncomputable def lipschitzCauchyMaxOp (φ : ℝ → ℝ) (ε₀ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : ε₀ ≤ ε), ‖lipschitzCauchyOp φ ε f x‖ₑ

theorem lipschitzCauchyMaxOp_def (φ : ℝ → ℝ) (ε₀ : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    lipschitzCauchyMaxOp φ ε₀ f x = ⨆ (ε : ℝ) (_ : ε₀ ≤ ε), ‖lipschitzCauchyOp φ ε f x‖ₑ :=
  rfl

@[simp]
theorem lipschitzCauchyMaxOp_zero (φ : ℝ → ℝ) (ε₀ : ℝ) (x : ℝ) :
    lipschitzCauchyMaxOp φ ε₀ (fun _ ↦ 0) x = 0 := by
  simp [lipschitzCauchyMaxOp_def, lipschitzCauchyOp_def]

@[simp]
theorem lipschitzCauchyMaxOp_const_mul (φ : ℝ → ℝ) (ε₀ : ℝ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    lipschitzCauchyMaxOp φ ε₀ (fun y ↦ c * f y) x = ‖c‖ₑ * lipschitzCauchyMaxOp φ ε₀ f x := by
  simp only [lipschitzCauchyMaxOp_def, lipschitzCauchyOp_const_mul, eNorm_mul]
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun ε ↦ ?_
  rw [ENNReal.mul_iSup]

theorem enorm_lipschitzCauchyOp_le_lipschitzCauchyMaxOp (φ : ℝ → ℝ) {ε₀ ε : ℝ} (hε : ε₀ ≤ ε)
    (f : ℝ → ℂ) (x : ℝ) :
    ‖lipschitzCauchyOp φ ε f x‖ₑ ≤ lipschitzCauchyMaxOp φ ε₀ f x := by
  rw [lipschitzCauchyMaxOp_def]
  exact le_iSup₂ (f := fun ε (_ : ε₀ ≤ ε) ↦ ‖lipschitzCauchyOp φ ε f x‖ₑ) ε hε

theorem lipschitzCauchyMaxOp_add_le {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (x : ℝ) :
    lipschitzCauchyMaxOp φ ε₀ (fun y ↦ f y + g y) x ≤
      lipschitzCauchyMaxOp φ ε₀ f x + lipschitzCauchyMaxOp φ ε₀ g x := by
  rw [lipschitzCauchyMaxOp_def]
  refine iSup₂_le fun ε hε ↦ ?_
  rw [lipschitzCauchyOp_add_of_memLp hφ (hε₀.trans_le hε) hf hg x]
  exact (eNorm_add_le _ _).trans
    (add_le_add (enorm_lipschitzCauchyOp_le_lipschitzCauchyMaxOp φ hε f x)
      (enorm_lipschitzCauchyOp_le_lipschitzCauchyMaxOp φ hε g x))

theorem lowerSemicontinuous_lipschitzCauchyMaxOp {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    LowerSemicontinuous (lipschitzCauchyMaxOp φ ε₀ f) := by
  have heq : lipschitzCauchyMaxOp φ ε₀ f =
      fun x ↦ ⨆ (ε : ℝ), ⨆ (_ : ε₀ ≤ ε), ‖lipschitzCauchyOp φ ε f x‖ₑ :=
    funext (lipschitzCauchyMaxOp_def φ ε₀ f)
  rw [heq]
  exact lowerSemicontinuous_iSup fun ε ↦ lowerSemicontinuous_iSup fun hε ↦
    (continuous_eNorm.comp
      (continuous_lipschitzCauchyOp hφ (hε₀.trans_le hε) hf)).lowerSemicontinuous

theorem measurable_lipschitzCauchyMaxOp {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    Measurable (lipschitzCauchyMaxOp φ ε₀ f) :=
  (lowerSemicontinuous_lipschitzCauchyMaxOp hφ hε₀ hf).measurable

/-- **Cotlar's pointwise inequality** for `Complex.lipschitzCauchyMaxOp`:
$T^*_{\varphi, \ge \varepsilon_0} f(x) \le C(L_0)\, M f(x) +
5\, M(T_{\varphi, \varepsilon_0} f)(x)$. -/
theorem lipschitzCauchyMaxOp_le_cotlar {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {f : ℝ → ℂ} (hf : MemLp f 2 volume) (x : ℝ) :
    lipschitzCauchyMaxOp φ ε₀ f x ≤
      ENNReal.ofReal (6 + 8 * (1 + (L₀ : ℝ)) + 25 * lipschitzCauchyWeak1Const L₀) *
          TauCeti.maximalFunction volume f x +
        5 * TauCeti.maximalFunction volume (lipschitzCauchyOp φ ε₀ f) x := by
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  set W₁ : ℝ := lipschitzCauchyWeak1Const L₀
  have hL₁ : 0 < L₁ := by positivity
  have hW₁ : 0 < W₁ := lipschitzCauchyWeak1Const_pos L₀
  set Mf : ℝ≥0∞ := TauCeti.maximalFunction volume f x
  set MTf : ℝ≥0∞ := TauCeti.maximalFunction volume (lipschitzCauchyOp φ ε₀ f) x
  by_cases hMf_top : Mf = ∞
  · rw [hMf_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', top_add]
    exact le_top
  by_cases hMTf_top : MTf = ∞
  · rw [hMTf_top, ENNReal.mul_top (by norm_num), add_top]
    exact le_top
  rw [lipschitzCauchyMaxOp_def]
  refine iSup₂_le fun ε hε₀ε ↦ ?_
  have hε : 0 < ε := hε₀.trans_le hε₀ε
  set B3 : Set ℝ := Metric.ball x (3 * ε)
  set f₁ : ℝ → ℂ := B3.indicator f
  set f₂ : ℝ → ℂ := B3ᶜ.indicator f
  have hB3_meas : MeasurableSet B3 := isOpen_ball.measurableSet
  have hf₁_mem : MemLp f₁ 2 volume := hf.indicator hB3_meas.nullMeasurableSet
  have hf₂_mem : MemLp f₂ 2 volume := hf.indicator hB3_meas.compl.nullMeasurableSet
  have hf_split : f = fun y ↦ f₁ y + f₂ y := by
    ext y; exact congr_fun (Set.indicator_self_add_compl B3 f).symm y
  -- Step 1: L¹ bound on `f₁` and near-part estimate `‖T_ε f₁ x‖ₑ ≤ 6 * Mf`.
  have hf₁_L1 : ∫⁻ y, ‖f₁ y‖ₑ ≤ ENNReal.ofReal (6 * ε) * Mf := by
    have hvol : volume B3 = ENNReal.ofReal (6 * ε) := by
      rw [Real.volume_ball]; congr 1; ring
    calc ∫⁻ y, ‖f₁ y‖ₑ
        = ∫⁻ y in B3, ‖f y‖ₑ := by
          simp_rw [f₁, eNorm_indicator_eq_indicator_eNorm]
          exact lintegral_indicator hB3_meas _
      _ ≤ volume B3 * Mf :=
          TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction
            (hvol ▸ ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal (6 * ε) * Mf := by rw [hvol]
  have hnear : ‖lipschitzCauchyOp φ ε f₁ x‖ₑ ≤ 6 * Mf := by
    rw [lipschitzCauchyOp_def]
    calc ‖∫ y, smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f₁ y‖ₑ
        ≤ ∫⁻ y, ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f₁ y‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y, ENNReal.ofReal ε⁻¹ * ‖f₁ y‖ₑ := by
          refine lintegral_mono fun y ↦ ?_
          rw [eNorm_mul]
          refine mul_le_mul_left ?_ _
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_smoothCauchyKernel_le_inv_eps hε _)
      _ = ENNReal.ofReal ε⁻¹ * ∫⁻ y, ‖f₁ y‖ₑ :=
          lintegral_const_mul'' _ hf₁_mem.aestronglyMeasurable.eNorm
      _ ≤ ENNReal.ofReal ε⁻¹ * (ENNReal.ofReal (6 * ε) * Mf) := mul_le_mul_right hf₁_L1 _
      _ = 6 * Mf := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          have : ε⁻¹ * (6 * ε) = 6 := by field_simp
          rw [this, ENNReal.ofReal_ofNat]
  -- Step 2: Far-part kernel difference `‖T_ε f₂ x - T_ε f₂ z‖ₑ ≤ 8 * L₁ * Mf` on `ball x (ε/2)`.
  have hfar_diff : ∀ z ∈ Metric.ball x (ε / 2),
      ‖lipschitzCauchyOp φ ε f₂ x - lipschitzCauchyOp φ ε f₂ z‖ₑ ≤
        ENNReal.ofReal (8 * L₁) * Mf := by
    intro z hz
    have hzx : |z - x| < ε / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
    have hsub_eq : lipschitzCauchyOp φ ε f₂ x - lipschitzCauchyOp φ ε f₂ z =
        ∫ y, (smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
          smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ z)) * f₂ y := by
      simp only [lipschitzCauchyOp_def]
      rw [← integral_sub (integrable_smoothCauchyKernel_lipschitz_mul hφ hε hf₂_mem x)
        (integrable_smoothCauchyKernel_lipschitz_mul hφ hε hf₂_mem z)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      ring
    rw [hsub_eq]
    have hpt : ∀ y : ℝ,
        ‖(smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
          smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ z)) * f₂ y‖ₑ ≤
        ENNReal.ofReal (3 * L₁ * ε) *
          (∑' k : ℕ, (Metric.ball x (2 ^ (k + 2) * (3 / 2 * ε))).indicator
            (fun _ ↦ ENNReal.ofReal ((2 ^ (k + 1) * (3 / 2 * ε)) ^ (-2 : ℝ))) y) *
          ‖f y‖ₑ := by
      intro y
      by_cases hy : y ∈ B3
      · simp [f₂, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy)]
      · have hyx : 3 * ε ≤ |y - x| := by
          have : ¬ |y - x| < 3 * ε := by simpa [B3, Metric.mem_ball, Real.dist_eq] using hy
          linarith
        have hker' : ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
            smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ z)‖ ≤
            3 * L₁ * ε * dist y x ^ (-2 : ℝ) := by
          rw [norm_sub_rev]
          have h2zx : 2 * |z - x| ≤ |y - x| := by linarith
          have h1 := norm_smoothCauchyKernel_lipschitz_sub_right_le hφ hε h2zx
          have hpos : 0 < |y - x| := by linarith
          calc ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ z) -
                smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)‖
              ≤ 6 * L₁ * |z - x| / |y - x| ^ 2 := h1
            _ ≤ 6 * L₁ * (ε / 2) / |y - x| ^ 2 := by gcongr
            _ = 3 * L₁ * ε * dist y x ^ (-2 : ℝ) := by
                rw [Real.dist_eq, Real.rpow_neg hpos.le, Real.rpow_two]
                field_simp; ring
        rw [eNorm_mul]
        have hf₂_le : ‖f₂ y‖ₑ ≤ ‖f y‖ₑ := by
          simp [f₂, Set.indicator_of_mem (Set.mem_compl hy)]
        have hdyad := TauCeti.ofReal_dist_rpow_neg_le_tsum (c := x) (z := y)
          (r := 3 / 2 * ε) (s := 2) (by positivity) (by norm_num) (by
            rw [Real.dist_eq]; linarith)
        calc ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
              smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ z)‖ₑ * ‖f₂ y‖ₑ
            ≤ ENNReal.ofReal (3 * L₁ * ε * dist y x ^ (-2 : ℝ)) * ‖f y‖ₑ := by
              refine mul_le_mul' ?_ hf₂_le
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal hker'
          _ = ENNReal.ofReal (3 * L₁ * ε) * ENNReal.ofReal (dist y x ^ (-2 : ℝ)) * ‖f y‖ₑ := by
              rw [ENNReal.ofReal_mul (by positivity)]
          _ ≤ _ := by gcongr
    set r : ℝ := 3 / 2 * ε
    have hr : 0 < r := by positivity
    have hsum_bd : ∫⁻ y, (∑' k : ℕ, (Metric.ball x (2 ^ (k + 2) * r)).indicator
        (fun _ ↦ ENNReal.ofReal ((2 ^ (k + 1) * r) ^ (-2 : ℝ))) y) * ‖f y‖ₑ ≤
        ENNReal.ofReal (4 / r) * Mf := by
      have htsum_eq : ∀ y : ℝ,
          (∑' k : ℕ, (Metric.ball x (2 ^ (k + 2) * r)).indicator
            (fun _ ↦ ENNReal.ofReal ((2 ^ (k + 1) * r) ^ (-2 : ℝ))) y) * ‖f y‖ₑ =
          ∑' k : ℕ, (Metric.ball x (2 ^ (k + 2) * r)).indicator
            (fun y ↦ ENNReal.ofReal ((2 ^ (k + 1) * r) ^ (-2 : ℝ)) * ‖f y‖ₑ) y := by
        intro y
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun k ↦ ?_
        by_cases hy : y ∈ Metric.ball x (2 ^ (k + 2) * r) <;> simp [hy]
      simp_rw [htsum_eq]
      have hmeas_k : ∀ k : ℕ, AEMeasurable (fun y : ℝ ↦ (Metric.ball x (2 ^ (k + 2) * r)).indicator
          (fun y ↦ ENNReal.ofReal ((2 ^ (k + 1) * r) ^ (-2 : ℝ)) * ‖f y‖ₑ) y) volume := fun k ↦
        (aemeasurable_const.mul hf.aestronglyMeasurable.eNorm).indicator isOpen_ball.measurableSet
      rw [lintegral_tsum hmeas_k]
      have hterm : ∀ k : ℕ,
          ∫⁻ y, (Metric.ball x (2 ^ (k + 2) * r)).indicator
            (fun y ↦ ENNReal.ofReal ((2 ^ (k + 1) * r) ^ (-2 : ℝ)) * ‖f y‖ₑ) y ≤
          ENNReal.ofReal ((2 / r) * (2⁻¹ : ℝ) ^ k) * Mf := by
        intro k
        rw [lintegral_indicator isOpen_ball.measurableSet,
          lintegral_const_mul'' _ hf.aestronglyMeasurable.eNorm.restrict]
        have hvol : volume (Metric.ball x (2 ^ (k + 2) * r)) =
            ENNReal.ofReal (2 * (2 ^ (k + 2) * r)) := Real.volume_ball _ _
        have hball := TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction
          (μ := volume) (f := f) (x := x) (r := 2 ^ (k + 2) * r)
          (hvol ▸ ENNReal.ofReal_ne_top)
        calc ENNReal.ofReal ((2 ^ (k + 1) * r) ^ (-2 : ℝ)) *
              ∫⁻ y in Metric.ball x (2 ^ (k + 2) * r), ‖f y‖ₑ
            ≤ ENNReal.ofReal ((2 ^ (k + 1) * r) ^ (-2 : ℝ)) *
                (ENNReal.ofReal (2 * (2 ^ (k + 2) * r)) * Mf) := by
              rw [← hvol]; exact mul_le_mul_right hball _
          _ = ENNReal.ofReal ((2 / r) * (2⁻¹ : ℝ) ^ k) * Mf := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              rw [Real.rpow_neg (by positivity), Real.rpow_two, inv_pow]
              field_simp
              ring
      calc ∑' k : ℕ, ∫⁻ y, (Metric.ball x (2 ^ (k + 2) * r)).indicator
              (fun y ↦ ENNReal.ofReal ((2 ^ (k + 1) * r) ^ (-2 : ℝ)) * ‖f y‖ₑ) y
          ≤ ∑' k : ℕ, ENNReal.ofReal ((2 / r) * (2⁻¹ : ℝ) ^ k) * Mf := tsum_le_tsum hterm
        _ = (∑' k : ℕ, ENNReal.ofReal ((2 / r) * (2⁻¹ : ℝ) ^ k)) * Mf :=
            ENNReal.tsum_mul_right
        _ = ENNReal.ofReal (4 / r) * Mf := by
            congr 1
            have hsumm : Summable (fun k : ℕ ↦ (2 / r) * (2⁻¹ : ℝ) ^ k) :=
              (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm, tsum_mul_left,
              tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            congr 1; ring
    calc ‖∫ y, (smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
            smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ z)) * f₂ y‖ₑ
        ≤ ∫⁻ y, ‖(smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
            smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ z)) * f₂ y‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y, ENNReal.ofReal (3 * L₁ * ε) *
            ((∑' k : ℕ, (Metric.ball x (2 ^ (k + 2) * r)).indicator
              (fun _ ↦ ENNReal.ofReal ((2 ^ (k + 1) * r) ^ (-2 : ℝ))) y) * ‖f y‖ₑ) := by
          refine lintegral_mono fun y ↦ ?_
          rw [← mul_assoc]
          exact hpt y
      _ = ENNReal.ofReal (3 * L₁ * ε) *
            ∫⁻ y, (∑' k : ℕ, (Metric.ball x (2 ^ (k + 2) * r)).indicator
              (fun _ ↦ ENNReal.ofReal ((2 ^ (k + 1) * r) ^ (-2 : ℝ))) y) * ‖f y‖ₑ := by
          refine lintegral_const_mul'' _ ?_
          refine AEMeasurable.mul ?_ hf.aestronglyMeasurable.eNorm
          exact (Measurable.tsum fun k ↦
            measurable_const.indicator isOpen_ball.measurableSet).aemeasurable
      _ ≤ ENNReal.ofReal (3 * L₁ * ε) * (ENNReal.ofReal (4 / r) * Mf) :=
          mul_le_mul_right hsum_bd _
      _ = ENNReal.ofReal (8 * L₁) * Mf := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          have : 3 * L₁ * ε * (4 / r) = 8 * L₁ := by
            simp only [r]; field_simp; ring
          rw [this]
  -- Step 3: On `ball x (ε / 2)`, `T_ε f₂ z = T_{ε₀} f₂ z = T_{ε₀} f z - T_{ε₀} f₁ z`.
  have hfar_eq : ∀ z ∈ Metric.ball x (ε / 2),
      lipschitzCauchyOp φ ε f₂ z =
        lipschitzCauchyOp φ ε₀ f z - lipschitzCauchyOp φ ε₀ f₁ z := by
    intro z hz
    have hzx : |z - x| < ε / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
    have hkeq : lipschitzCauchyOp φ ε f₂ z = lipschitzCauchyOp φ ε₀ f₂ z := by
      simp only [lipschitzCauchyOp_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : y ∈ B3
      · simp [f₂, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy)]
      · have hyx : 3 * ε ≤ |y - x| := by
          have : ¬ |y - x| < 3 * ε := by simpa [B3, Metric.mem_ball, Real.dist_eq] using hy
          linarith
        have hyz : 2 * ε ≤ |y - z| := by
          have htri : |y - x| ≤ |y - z| + |z - x| := by
            simpa [sub_add_sub_cancel] using abs_add_le (y - z) (z - x)
          linarith
        have hnorm : 2 * ε ≤ ‖lipschitzGraphPt φ y - lipschitzGraphPt φ z‖ :=
          hyz.trans (abs_sub_le_norm_lipschitzGraphPt_sub φ y z)
        have hnorm0 : 2 * ε₀ ≤ ‖lipschitzGraphPt φ y - lipschitzGraphPt φ z‖ :=
          (by linarith : 2 * ε₀ ≤ 2 * ε).trans hnorm
        rw [smoothCauchyKernel_of_two_mul_le hε hnorm,
          smoothCauchyKernel_of_two_mul_le hε₀ hnorm0]
    rw [hkeq]
    have hadd : lipschitzCauchyOp φ ε₀ f z =
        lipschitzCauchyOp φ ε₀ f₁ z + lipschitzCauchyOp φ ε₀ f₂ z := by
      conv_lhs => rw [hf_split]
      exact lipschitzCauchyOp_add_of_memLp hφ hε₀ hf₁_mem hf₂_mem z
    linear_combination -hadd
  -- Step 4: Chebyshev selection of a good point `z ∈ ball x (ε / 2)`.
  set B : Set ℝ := Metric.ball x (ε / 2)
  have hvolB : volume B = ENNReal.ofReal ε := by
    rw [Real.volume_ball]; congr 1; ring
  have hvolB_pos : 0 < volume B := by rw [hvolB]; exact ENNReal.ofReal_pos.mpr hε
  have hvolB_ne_top : volume B ≠ ∞ := hvolB ▸ ENNReal.ofReal_ne_top
  set S₁ : Set ℝ := {z ∈ B | ENNReal.ofReal (25 * W₁) * Mf < ‖lipschitzCauchyOp φ ε₀ f₁ z‖ₑ}
  set S₂ : Set ℝ := {z ∈ B | 5 * MTf < ‖lipschitzCauchyOp φ ε₀ f z‖ₑ}
  have hS₁ : volume S₁ ≤ ENNReal.ofReal (6 / 25) * volume B := by
    by_cases hMf0 : Mf = 0
    · have hf₁_zero : f₁ =ᵐ[volume] 0 := by
        have hzero : ∫⁻ y, ‖f₁ y‖ₑ = 0 := by
          simpa [hMf0] using hf₁_L1
        have hae := (lintegral_eq_zero_iff' hf₁_mem.aestronglyMeasurable.eNorm).mp hzero
        filter_upwards [hae] with y hy
        simpa using hy
      have hS₁_empty : S₁ = ∅ := by
        ext z
        simp only [S₁, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        intro _
        rw [lipschitzCauchyOp_congr_ae hf₁_zero z]
        simp [lipschitzCauchyOp_def]
      rw [hS₁_empty, measure_empty]
      exact zero_le
    · set t₁ : ℝ≥0∞ := ENNReal.ofReal (25 * W₁) * Mf
      have ht₁_pos : t₁ ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hMf0
      have ht₁_top : t₁ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMf_top
      have hweak := mul_volume_lt_enorm_lipschitzCauchyOp_le hφ hε₀ hf₁_mem t₁
      have hmul_le : t₁ * volume S₁ ≤ t₁ * (ENNReal.ofReal (6 / 25) * volume B) := by
        calc t₁ * volume S₁
            ≤ t₁ * volume {z : ℝ | t₁ < ‖lipschitzCauchyOp φ ε₀ f₁ z‖ₑ} :=
              mul_le_mul_right (measure_mono fun z (hz : z ∈ S₁) ↦ hz.2) t₁
          _ ≤ ENNReal.ofReal W₁ * ∫⁻ y, ‖f₁ y‖ₑ := hweak
          _ ≤ ENNReal.ofReal W₁ * (ENNReal.ofReal (6 * ε) * Mf) := mul_le_mul_right hf₁_L1 _
          _ = t₁ * (ENNReal.ofReal (6 / 25) * volume B) := by
              rw [hvolB]
              simp only [t₁]
              calc ENNReal.ofReal W₁ * (ENNReal.ofReal (6 * ε) * Mf)
                  = (ENNReal.ofReal W₁ * ENNReal.ofReal (6 * ε)) * Mf := by ring
                _ = ENNReal.ofReal (W₁ * (6 * ε)) * Mf := by
                    rw [← ENNReal.ofReal_mul hW₁.le]
                _ = ENNReal.ofReal ((25 * W₁) * ((6 / 25) * ε)) * Mf := by
                    congr 2; ring
                _ = (ENNReal.ofReal (25 * W₁) *
                      (ENNReal.ofReal (6 / 25) * ENNReal.ofReal ε)) * Mf := by
                    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 25 * W₁),
                      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6 / 25)]
                _ = ENNReal.ofReal (25 * W₁) * Mf * (ENNReal.ofReal (6 / 25) * ENNReal.ofReal ε) :=
                    by ring
      exact (ENNReal.mul_le_mul_iff_right ht₁_pos ht₁_top).mp hmul_le
  have hS₂_restrict : (volume.restrict B) S₂ = volume S₂ := by
    rw [Measure.restrict_apply' isOpen_ball.measurableSet,
      Set.inter_eq_left.mpr fun _ (hz : _ ∈ S₂) ↦ hz.1]
  have hS₂ : volume S₂ ≤ ENNReal.ofReal (1 / 5) * volume B := by
    have hB_int : ∫⁻ z in B, ‖lipschitzCauchyOp φ ε₀ f z‖ₑ ≤ volume B * MTf :=
      TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hvolB_ne_top
    by_cases hMTf0 : MTf = 0
    · have hzero : ∫⁻ z in B, ‖lipschitzCauchyOp φ ε₀ f z‖ₑ = 0 := by
        simpa [hMTf0] using hB_int
      have hmeas : Measurable (fun z : ℝ ↦ ‖lipschitzCauchyOp φ ε₀ f z‖ₑ) :=
        (continuous_eNorm.comp (continuous_lipschitzCauchyOp hφ hε₀ hf)).measurable
      have hae := (lintegral_eq_zero_iff hmeas).mp hzero
      have hS₂_null : volume S₂ = 0 := by
        rw [← hS₂_restrict]
        refine measure_mono_null (fun z (hz : z ∈ S₂) ↦ ?_) hae
        simp only [S₂, mem_ofPred_eq, hMTf0, mul_zero] at hz
        exact hz.2.ne'
      rw [hS₂_null]
      exact zero_le
    · set t₂ : ℝ≥0∞ := 5 * MTf
      have ht₂_pos : t₂ ≠ 0 := mul_ne_zero (by norm_num) hMTf0
      have ht₂_top : t₂ ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hMTf_top
      have hmeas : AEMeasurable (fun z : ℝ ↦ ‖lipschitzCauchyOp φ ε₀ f z‖ₑ) (volume.restrict B) :=
        (continuous_eNorm.comp (continuous_lipschitzCauchyOp hφ hε₀ hf)).measurable.aemeasurable
      have hcheb : t₂ * volume S₂ ≤ ∫⁻ z in B, ‖lipschitzCauchyOp φ ε₀ f z‖ₑ := by
        have hsub : S₂ ⊆ {z : ℝ | t₂ ≤ ‖lipschitzCauchyOp φ ε₀ f z‖ₑ} :=
          fun z (hz : z ∈ S₂) ↦ hz.2.le
        calc t₂ * volume S₂
            = t₂ * (volume.restrict B) S₂ := by rw [hS₂_restrict]
          _ ≤ t₂ * (volume.restrict B) {z : ℝ | t₂ ≤ ‖lipschitzCauchyOp φ ε₀ f z‖ₑ} :=
              mul_le_mul_right (measure_mono hsub) t₂
          _ ≤ ∫⁻ z in B, ‖lipschitzCauchyOp φ ε₀ f z‖ₑ := mul_meas_ge_le_lintegral₀ hmeas t₂
      have hmul_le : t₂ * volume S₂ ≤ t₂ * (ENNReal.ofReal (1 / 5) * volume B) := by
        have h5 : (5 : ℝ≥0∞) * ENNReal.ofReal (1 / 5) = 1 := by
          rw [← ENNReal.ofReal_ofNat (n := 5), ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        calc t₂ * volume S₂
            ≤ volume B * MTf := hcheb.trans hB_int
          _ = 1 * (volume B * MTf) := (one_mul _).symm
          _ = (5 * ENNReal.ofReal (1 / 5)) * (volume B * MTf) := by rw [h5]
          _ = t₂ * (ENNReal.ofReal (1 / 5) * volume B) := by simp only [t₂]; ring
      exact (ENNReal.mul_le_mul_iff_right ht₂_pos ht₂_top).mp hmul_le
  have hnonempty : (B \ (S₁ ∪ S₂)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hle : volume B ≤ ENNReal.ofReal (11 / 25) * volume B := by
      calc volume B ≤ volume (S₁ ∪ S₂) := measure_mono hempty
        _ ≤ volume S₁ + volume S₂ := measure_union_le S₁ S₂
        _ ≤ ENNReal.ofReal (6 / 25) * volume B + ENNReal.ofReal (1 / 5) * volume B :=
            add_le_add hS₁ hS₂
        _ = ENNReal.ofReal (11 / 25) * volume B := by
            rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            congr 2; norm_num
    have hlt : ENNReal.ofReal (11 / 25) * volume B < 1 * volume B :=
      (ENNReal.mul_lt_mul_iff_left hvolB_pos.ne' hvolB_ne_top).mpr
        (by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))
    rw [one_mul] at hlt
    exact (hle.trans_lt hlt).false
  obtain ⟨z, hzB, hznot⟩ := hnonempty
  have hz1 : ‖lipschitzCauchyOp φ ε₀ f₁ z‖ₑ ≤ ENNReal.ofReal (25 * W₁) * Mf :=
    not_lt.mp fun hlt ↦ hznot (Or.inl ⟨hzB, hlt⟩)
  have hz2 : ‖lipschitzCauchyOp φ ε₀ f z‖ₑ ≤ 5 * MTf :=
    not_lt.mp fun hlt ↦ hznot (Or.inr ⟨hzB, hlt⟩)
  have hsplit_x : lipschitzCauchyOp φ ε f x =
      lipschitzCauchyOp φ ε f₁ x +
        (lipschitzCauchyOp φ ε f₂ x - lipschitzCauchyOp φ ε f₂ z) +
        (lipschitzCauchyOp φ ε₀ f z - lipschitzCauchyOp φ ε₀ f₁ z) := by
    have hadd : lipschitzCauchyOp φ ε f x =
        lipschitzCauchyOp φ ε f₁ x + lipschitzCauchyOp φ ε f₂ x := by
      conv_lhs => rw [hf_split]
      exact lipschitzCauchyOp_add_of_memLp hφ hε hf₁_mem hf₂_mem x
    rw [← hfar_eq z hzB]
    linear_combination hadd
  calc ‖lipschitzCauchyOp φ ε f x‖ₑ
      = ‖lipschitzCauchyOp φ ε f₁ x +
          (lipschitzCauchyOp φ ε f₂ x - lipschitzCauchyOp φ ε f₂ z) +
          (lipschitzCauchyOp φ ε₀ f z - lipschitzCauchyOp φ ε₀ f₁ z)‖ₑ := by rw [hsplit_x]
    _ ≤ ‖lipschitzCauchyOp φ ε f₁ x‖ₑ +
          ‖lipschitzCauchyOp φ ε f₂ x - lipschitzCauchyOp φ ε f₂ z‖ₑ +
          (‖lipschitzCauchyOp φ ε₀ f z‖ₑ + ‖lipschitzCauchyOp φ ε₀ f₁ z‖ₑ) :=
        (eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) eNorm_sub_le)
    _ ≤ 6 * Mf + ENNReal.ofReal (8 * L₁) * Mf + (5 * MTf + ENNReal.ofReal (25 * W₁) * Mf) :=
        add_le_add (add_le_add hnear (hfar_diff z hzB)) (add_le_add hz2 hz1)
    _ = ENNReal.ofReal (6 + 8 * L₁ + 25 * W₁) * Mf + 5 * MTf := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_ofNat]
        ring

/-- Uniform $L^2(\mathbb{R})$ constant for `Complex.lipschitzCauchyMaxOp` on an `L₀`-Lipschitz
graph. -/
noncomputable def lipschitzCauchyMaxL2Const (L₀ : ℝ≥0) : ℝ :=
  6 * (6 + 8 * (1 + (L₀ : ℝ)) + 25 * lipschitzCauchyWeak1Const L₀ +
    5 * lipschitzCauchyL2Const L₀)

theorem lipschitzCauchyMaxL2Const_def (L₀ : ℝ≥0) :
    lipschitzCauchyMaxL2Const L₀ =
      6 * (6 + 8 * (1 + (L₀ : ℝ)) + 25 * lipschitzCauchyWeak1Const L₀ +
        5 * lipschitzCauchyL2Const L₀) :=
  rfl

theorem lipschitzCauchyMaxL2Const_nonneg (L₀ : ℝ≥0) : 0 ≤ lipschitzCauchyMaxL2Const L₀ := by
  rw [lipschitzCauchyMaxL2Const_def]
  have := lipschitzCauchyWeak1Const_nonneg L₀
  have := lipschitzCauchyL2Const_nonneg L₀
  positivity

private lemma eLpNorm_maximalFunction_real_two_le {F : Type*} [TopologicalSpace F] [ENorm F]
    {g : ℝ → F} (hg : AEMeasurable (fun x ↦ ‖g x‖ₑ) volume) :
    eLpNorm (TauCeti.maximalFunction volume g) 2 volume ≤ 6 * eLpNorm g 2 volume := by
  have h := TauCeti.eLpNorm_maximalFunction_le volume hg (p := 2) (by norm_num) ENNReal.ofNat_ne_top
  refine h.trans (mul_le_mul_left ?_ _)
  rw [ENNReal.toReal_ofNat, Module.finrank_self, TauCeti.maximalFunctionConst_def, pow_one]
  have hval : ENNReal.ofReal (2 * 2 * 2 ^ (2 - 1 : ℝ) / (2 - 1)) * 4 = ENNReal.ofReal 32 := by
    have h2 : (2 : ℝ) ^ (2 - 1 : ℝ) = 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  rw [hval, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity)]
  calc ENNReal.ofReal ((32 : ℝ) ^ (1 / 2 : ℝ))
      ≤ ENNReal.ofReal ((36 : ℝ) ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity))
    _ = 6 := by
        have h36 : (36 : ℝ) ^ (1 / 2 : ℝ) = 6 := by
          rw [← Real.sqrt_eq_rpow]
          have : (36 : ℝ) = 6 ^ 2 := by norm_num
          rw [this, Real.sqrt_sq (by norm_num)]
        rw [h36, ENNReal.ofReal_ofNat]

/-- Uniform $L^2(\mathbb{R})$ bound for `Complex.lipschitzCauchyMaxOp φ ε₀`. -/
theorem eLpNorm_lipschitzCauchyMaxOp_le {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm (lipschitzCauchyMaxOp φ ε₀ f) 2 volume ≤
      ENNReal.ofReal (lipschitzCauchyMaxL2Const L₀) * eLpNorm f 2 volume := by
  set C₁ : ℝ := 6 + 8 * (1 + (L₀ : ℝ)) + 25 * lipschitzCauchyWeak1Const L₀
  have hC₁_nn : 0 ≤ C₁ := by
    have := lipschitzCauchyWeak1Const_nonneg L₀
    positivity
  have hpt : ∀ x : ℝ, ‖lipschitzCauchyMaxOp φ ε₀ f x‖ₑ ≤
      ‖ENNReal.ofReal C₁ * TauCeti.maximalFunction volume f x +
        5 * TauCeti.maximalFunction volume (lipschitzCauchyOp φ ε₀ f) x‖ₑ := fun x ↦ by
    simpa only [eNorm_eq_self] using lipschitzCauchyMaxOp_le_cotlar hφ hε₀ hf x
  have hT_mem := memLp_two_lipschitzCauchyOp hφ hε₀ hf
  have h1 : eLpNorm (fun x ↦ ENNReal.ofReal C₁ * TauCeti.maximalFunction volume f x) 2 volume ≤
      ENNReal.ofReal (6 * C₁) * eLpNorm f 2 volume := by
    have hsc : eLpNorm (fun x ↦ ENNReal.ofReal C₁ * TauCeti.maximalFunction volume f x) 2 volume =
        ENNReal.ofReal C₁ * eLpNorm (TauCeti.maximalFunction volume f) 2 volume := by
      have hmeas : Measurable (TauCeti.maximalFunction volume f) :=
        TauCeti.measurable_maximalFunction volume f
      have hmul_m : AEStronglyMeasurable
          (fun x ↦ ENNReal.ofReal C₁ * TauCeti.maximalFunction volume f x) volume :=
        (measurable_const.mul hmeas).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmul_m,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hmeas.aestronglyMeasurable, ENNReal.toReal_ofNat]
      simp_rw [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      rw [lintegral_const_mul'' _ (hmeas.aemeasurable.pow_const 2),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel (by norm_num), ENNReal.rpow_one]
    rw [hsc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_comm (6 : ℝ≥0∞), mul_assoc]
    exact mul_le_mul_right (eLpNorm_maximalFunction_real_two_le hf.aestronglyMeasurable.eNorm) _
  have h2 : eLpNorm (fun x ↦ 5 * TauCeti.maximalFunction volume (lipschitzCauchyOp φ ε₀ f) x)
      2 volume ≤ ENNReal.ofReal (30 * lipschitzCauchyL2Const L₀) * eLpNorm f 2 volume := by
    have hsc : eLpNorm (fun x ↦ 5 * TauCeti.maximalFunction volume (lipschitzCauchyOp φ ε₀ f) x)
        2 volume = 5 * eLpNorm (TauCeti.maximalFunction volume (lipschitzCauchyOp φ ε₀ f)) 2
        volume := by
      have hmeas : Measurable (TauCeti.maximalFunction volume (lipschitzCauchyOp φ ε₀ f)) :=
        TauCeti.measurable_maximalFunction volume _
      have hmul_m : AEStronglyMeasurable
          (fun x ↦ 5 * TauCeti.maximalFunction volume (lipschitzCauchyOp φ ε₀ f) x) volume :=
        (measurable_const.mul hmeas).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmul_m,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hmeas.aestronglyMeasurable, ENNReal.toReal_ofNat]
      simp_rw [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      rw [lintegral_const_mul'' _ (hmeas.aemeasurable.pow_const 2),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel (by norm_num), ENNReal.rpow_one]
    rw [hsc]
    calc 5 * eLpNorm (TauCeti.maximalFunction volume (lipschitzCauchyOp φ ε₀ f)) 2 volume
        ≤ 5 * (6 * eLpNorm (lipschitzCauchyOp φ ε₀ f) 2 volume) :=
          mul_le_mul_right (eLpNorm_maximalFunction_real_two_le hT_mem.aestronglyMeasurable.eNorm) 5
      _ ≤ 5 * (6 * (ENNReal.ofReal (lipschitzCauchyL2Const L₀) * eLpNorm f 2 volume)) :=
          mul_le_mul_right (mul_le_mul_right (eLpNorm_lipschitzCauchyOp_le hφ hε₀ hf) 6) 5
      _ = ENNReal.ofReal (30 * lipschitzCauchyL2Const L₀) * eLpNorm f 2 volume := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring
  have htri : eLpNorm (fun x ↦ ENNReal.ofReal C₁ * TauCeti.maximalFunction volume f x +
      5 * TauCeti.maximalFunction volume (lipschitzCauchyOp φ ε₀ f) x) 2 volume ≤
      eLpNorm (fun x ↦ ENNReal.ofReal C₁ * TauCeti.maximalFunction volume f x) 2 volume +
      eLpNorm (fun x ↦ 5 * TauCeti.maximalFunction volume (lipschitzCauchyOp φ ε₀ f) x) 2 volume :=
    eLpNorm_add_le one_le_two
  calc eLpNorm (lipschitzCauchyMaxOp φ ε₀ f) 2 volume
      ≤ eLpNorm (fun x ↦ ENNReal.ofReal C₁ * TauCeti.maximalFunction volume f x +
          5 * TauCeti.maximalFunction volume (lipschitzCauchyOp φ ε₀ f) x) 2 volume :=
        eLpNorm_mono_eNorm (measurable_lipschitzCauchyMaxOp hφ hε₀ hf).aestronglyMeasurable hpt
    _ ≤ ENNReal.ofReal (6 * C₁) * eLpNorm f 2 volume +
          ENNReal.ofReal (30 * lipschitzCauchyL2Const L₀) * eLpNorm f 2 volume :=
        htri.trans (add_le_add h1 h2)
    _ = ENNReal.ofReal (lipschitzCauchyMaxL2Const L₀) * eLpNorm f 2 volume := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (by norm_num) (lipschitzCauchyL2Const_nonneg L₀)),
          lipschitzCauchyMaxL2Const_def]
        congr 2; simp only [C₁]; ring

/-! ### 4. Uniform weak-$(1,1)$ bound for `lipschitzCauchyMaxOp` -/

/-- Uniform weak-$(1,1)$ constant for `Complex.lipschitzCauchyMaxOp` on an `L₀`-Lipschitz graph. -/
noncomputable def lipschitzCauchyMaxWeak1Const (L₀ : ℝ≥0) : ℝ :=
  8 * lipschitzCauchyMaxL2Const L₀ ^ 2 + 2 + 24 * (1 + (L₀ : ℝ))

theorem lipschitzCauchyMaxWeak1Const_def (L₀ : ℝ≥0) :
    lipschitzCauchyMaxWeak1Const L₀ =
      8 * lipschitzCauchyMaxL2Const L₀ ^ 2 + 2 + 24 * (1 + (L₀ : ℝ)) :=
  rfl

theorem lipschitzCauchyMaxWeak1Const_nonneg (L₀ : ℝ≥0) :
    0 ≤ lipschitzCauchyMaxWeak1Const L₀ := by
  rw [lipschitzCauchyMaxWeak1Const_def]
  positivity

/-- Uniform weak-$(1,1)$ bound for the smooth maximal truncated Cauchy operator
`Complex.lipschitzCauchyMaxOp φ ε₀` on $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem mul_volume_lt_lipschitzCauchyMaxOp_le {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {f : ℝ → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (t : ℝ≥0∞) :
    t * volume {x : ℝ | t < lipschitzCauchyMaxOp φ ε₀ f x} ≤
      ENNReal.ofReal (lipschitzCauchyMaxWeak1Const L₀) * ∫⁻ x, ‖f x‖ₑ := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rcases eq_or_ne t ∞ with rfl | ht_top
  · simp
  have h2_div : (2 : ℝ≥0∞) * (t / 2) = t := by
    rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  set e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hes : MeasurePreserving e.symm volume volume := he.symm
  set F : (Fin 1 → ℝ) → ℂ := fun x ↦ f (e x)
  have hF1 : Integrable F volume := he.integrable_comp_emb e.measurableEmbedding |>.mpr hf1
  have hF2 : MemLp F 2 volume := hf2.comp_measurePreserving he
  have hF_L1 : ∫⁻ x : Fin 1 → ℝ, ‖F x‖ₑ = ∫⁻ x : ℝ, ‖f x‖ₑ :=
    he.lintegral_comp_emb e.measurableEmbedding (fun x ↦ ‖f x‖ₑ)
  set 𝒬 : Set (ℤ × (Fin 1 → ℤ)) := TauCeti.calderonZygmundCubes (‖F ·‖ₑ) t
  set G : (Fin 1 → ℝ) → ℂ := TauCeti.calderonZygmundGood F t
  set g : ℝ → ℂ := fun y ↦ G (e.symm y)
  set b : ℝ → ℂ := fun y ↦ f y - g y
  set bq : 𝒬 → ℝ → ℂ := fun q y ↦ TauCeti.calderonZygmundBad F q.val (e.symm y)
  have hG2 : MemLp G 2 volume := TauCeti.memLp_two_calderonZygmundGood hF1 ht0 ht_top
  have hg2 : MemLp g 2 volume := hG2.comp_measurePreserving hes
  have hb2 : MemLp b 2 volume := hf2.sub hg2
  have hf_eq : f = fun y ↦ g y + b y := by ext y; simp [b]
  -- Define the exceptional set `Ω` as the union of concentric doubled closed balls around cubes.
  set cQ : ℤ × (Fin 1 → ℤ) → ℝ := fun q ↦ ((q.2 0 : ℝ) + 2⁻¹) * (2 : ℝ) ^ q.1
  set rQ : ℤ × (Fin 1 → ℤ) → ℝ := fun q ↦ (2 : ℝ) ^ q.1 / 2
  set Ω : Set ℝ := ⋃ q ∈ 𝒬, Metric.closedBall (cQ q) (2 * rQ q)
  have hΩ_meas : MeasurableSet Ω :=
    MeasurableSet.biUnion (Set.to_countable 𝒬) fun _ _ ↦ isClosed_closedBall.measurableSet
  -- Splitting the superlevel set into three pieces.
  have hsub : {x : ℝ | t < lipschitzCauchyMaxOp φ ε₀ f x} ⊆
      {x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ g x} ∪ Ω ∪
        ({x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ b x} \ Ω) := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl (Or.inr hxΩ)
    · have hle : lipschitzCauchyMaxOp φ ε₀ f x ≤
          lipschitzCauchyMaxOp φ ε₀ g x + lipschitzCauchyMaxOp φ ε₀ b x := by
        conv_lhs => rw [hf_eq]
        exact lipschitzCauchyMaxOp_add_le hφ hε₀ hg2 hb2 x
      have hlt : t < lipschitzCauchyMaxOp φ ε₀ g x + lipschitzCauchyMaxOp φ ε₀ b x :=
        lt_of_lt_of_le hx hle
      by_cases hg_lt : t / 2 < lipschitzCauchyMaxOp φ ε₀ g x
      · exact Or.inl (Or.inl hg_lt)
      · right
        refine ⟨?_, hxΩ⟩
        by_contra hb_le
        have hsum : lipschitzCauchyMaxOp φ ε₀ g x + lipschitzCauchyMaxOp φ ε₀ b x ≤ t :=
          (add_le_add (not_lt.mp hg_lt) (not_lt.mp hb_le)).trans_eq (ENNReal.add_halves t)
        exact not_le.mpr hlt hsum
  -- Piece 1: Good part via `eLpNorm_lipschitzCauchyMaxOp_le` and Markov's inequality.
  set M₂ : ℝ := lipschitzCauchyMaxL2Const L₀
  have hM₂_nn : 0 ≤ M₂ := lipschitzCauchyMaxL2Const_nonneg L₀
  have hpiece1 : t * volume {x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ g x} ≤
      ENNReal.ofReal (8 * M₂ ^ 2) * ∫⁻ x, ‖f x‖ₑ := by
    have hs0 : t / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨ht0, ENNReal.ofNat_ne_top⟩
    have hs_top : t / 2 ≠ ∞ := ENNReal.div_ne_top ht_top two_ne_zero
    have hcheb : (t / 2) ^ 2 * volume {x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ g x} ≤
        eLpNorm (lipschitzCauchyMaxOp φ ε₀ g) 2 volume ^ 2 := by
      have h1 := mul_meas_ge_le_pow_eLpNorm' (μ := volume) (f := lipschitzCauchyMaxOp φ ε₀ g)
        (p := 2) two_ne_zero ENNReal.ofNat_ne_top (t / 2)
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, eNorm_eq_self] at h1
      calc (t / 2) ^ 2 * volume {x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ g x}
          ≤ (t / 2) ^ 2 * volume {x : ℝ | t / 2 ≤ lipschitzCauchyMaxOp φ ε₀ g x} :=
            mul_le_mul_right (measure_mono (fun _ hx ↦ by
              simp only [Set.mem_ofPred_eq] at hx ⊢; exact le_of_lt hx)) _
        _ ≤ eLpNorm (lipschitzCauchyMaxOp φ ε₀ g) 2 volume ^ 2 := h1
    have hg_sq : eLpNorm g 2 volume ^ 2 ≤ 2 * t * ∫⁻ x, ‖f x‖ₑ := by
      have heq : eLpNorm g 2 volume = eLpNorm G 2 volume :=
        eLpNorm_comp_measurePreserving hG2.aestronglyMeasurable hes
      rw [heq, ← hF_L1]
      simpa only [Fintype.card_unique, pow_one] using
        TauCeti.sq_eLpNorm_calderonZygmundGood_le hF1 ht0
    have hmul : (t / 2) ^ 2 * volume {x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ g x} ≤
        (t / 2) * (ENNReal.ofReal (4 * M₂ ^ 2) * ∫⁻ x, ‖f x‖ₑ) := by
      calc (t / 2) ^ 2 * volume {x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ g x}
          ≤ (ENNReal.ofReal M₂ * eLpNorm g 2 volume) ^ 2 :=
            hcheb.trans (pow_le_pow_left (eLpNorm_lipschitzCauchyMaxOp_le hφ hε₀ hg2) 2)
        _ = ENNReal.ofReal (M₂ ^ 2) * eLpNorm g 2 volume ^ 2 := by
            rw [mul_pow, ← ENNReal.ofReal_pow hM₂_nn]
        _ ≤ ENNReal.ofReal (M₂ ^ 2) * (2 * t * ∫⁻ x, ‖f x‖ₑ) :=
            mul_le_mul_right hg_sq _
        _ = (t / 2) * (ENNReal.ofReal (4 * M₂ ^ 2) * ∫⁻ x, ‖f x‖ₑ) := by
            have h2t : (2 : ℝ≥0∞) * t = 4 * (t / 2) := by
              have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
              rw [h4, mul_assoc, h2_div]
            rw [h2t, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
            ring
    have hdiv : (t / 2) * volume {x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ g x} ≤
        ENNReal.ofReal (4 * M₂ ^ 2) * ∫⁻ x, ‖f x‖ₑ := by
      rw [sq, mul_assoc] at hmul
      exact (ENNReal.mul_le_mul_iff_right hs0 hs_top).mp hmul
    calc t * volume {x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ g x}
        = 2 * ((t / 2) * volume {x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ g x}) := by
          rw [← mul_assoc, h2_div]
      _ ≤ 2 * (ENNReal.ofReal (4 * M₂ ^ 2) * ∫⁻ x, ‖f x‖ₑ) := mul_le_mul_right hdiv 2
      _ = ENNReal.ofReal (8 * M₂ ^ 2) * ∫⁻ x, ‖f x‖ₑ := by
          rw [← mul_assoc, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
          congr 2; ring
  -- Piece 2: Measure of the exceptional set `Ω`.
  have hpiece2 : t * volume Ω ≤ 2 * ∫⁻ x, ‖f x‖ₑ := by
    have hvol_ball : ∀ q : ℤ × (Fin 1 → ℤ),
        volume (Metric.closedBall (cQ q) (2 * rQ q)) = 2 * volume (TauCeti.dyadicCube q.1 q.2) := by
      intro q
      rw [Real.volume_closedBall, TauCeti.volume_dyadicCube]
      simp only [Fintype.card_unique, pow_one, rQ]
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    calc t * volume Ω
        ≤ t * ∑' q : 𝒬, volume (Metric.closedBall (cQ q.val) (2 * rQ q.val)) :=
          mul_le_mul_right (measure_biUnion_le _ (Set.to_countable 𝒬) _) t
      _ = t * ∑' q : 𝒬, 2 * volume (TauCeti.dyadicCube q.val.1 q.val.2) := by
          congr 1; exact tsum_congr fun q ↦ hvol_ball q.val
      _ = 2 * (t * volume (⋃ q ∈ 𝒬, TauCeti.dyadicCube q.1 q.2)) := by
          rw [ENNReal.tsum_mul_left, measure_biUnion (Set.to_countable 𝒬)
            TauCeti.pairwiseDisjoint_calderonZygmundCubes
            fun _ _ ↦ TauCeti.measurableSet_dyadicCube _ _]
          ring
      _ ≤ 2 * ∫⁻ x : Fin 1 → ℝ, ‖F x‖ₑ :=
          mul_le_mul_right (TauCeti.mul_volume_biUnion_calderonZygmundCubes_le.trans
            (setLIntegral_le_lintegral _ _)) 2
      _ = 2 * ∫⁻ x : ℝ, ‖f x‖ₑ := by rw [hF_L1]
  -- Piece 3: Bad part off `Ω`, via `hasSum_toLp_calderonZygmundBad` and kernel cancellation.
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  have hL₁ : 0 < L₁ := by positivity
  have hbad_sum : ∀ (ε : ℝ), ε₀ ≤ ε → ∀ x : ℝ,
      HasSum (fun q : 𝒬 ↦ lipschitzCauchyOp φ ε (bq q) x) (lipschitzCauchyOp φ ε b x) := by
    intro ε hε₀ε x
    have hε : 0 < ε := hε₀.trans_le hε₀ε
    have hsumLp := TauCeti.hasSum_toLp_calderonZygmundBad (p := 2) ENNReal.ofNat_ne_top hF2 hG2
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hsumLp ⊢
    intro η hη
    have hC_pos : 0 < 2 * (Real.sqrt ε)⁻¹ := by positivity
    obtain ⟨S₀, hS₀⟩ := hsumLp (η / (2 * (Real.sqrt ε)⁻¹)) (div_pos hη hC_pos)
    refine ⟨S₀, fun S hS ↦ ?_⟩
    have hdistLp := hS₀ S hS
    rw [dist_eq_norm] at hdistLp ⊢
    have hmem_bq : ∀ q : 𝒬, MemLp (bq q) 2 volume := fun q ↦
      (TauCeti.memLp_calderonZygmundBad hF2 q.val).comp_measurePreserving hes
    rw [← lipschitzCauchyOp_finset_sum_of_memLp hφ hε S bq (fun q _ ↦ hmem_bq q) x,
      ← lipschitzCauchyOp_sub_of_memLp hφ hε (memLp_finsetSum S fun q _ ↦ hmem_bq q) hb2 x]
    have hbd := norm_lipschitzCauchyOp_le_mul_eLpNorm hφ hε
      ((memLp_finsetSum S fun q _ ↦ hmem_bq q).sub hb2) x
    set uS : Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)) :=
      (∑ q ∈ S, (TauCeti.memLp_calderonZygmundBad hF2 q.val).toLp _) - (hF2.sub hG2).toLp (F - G)
    have heq_norm : (eLpNorm ((fun a : ℝ ↦ ∑ i ∈ S, bq i a) - b) 2 volume).toReal = ‖uS‖ := by
      have hae : ((fun a : ℝ ↦ ∑ i ∈ S, bq i a) - b) =ᵐ[volume]
          ((uS : (Fin 1 → ℝ) → ℂ) ∘ e.symm) := by
        have hLp_ae : (uS : (Fin 1 → ℝ) → ℂ) =ᵐ[volume]
            fun z : Fin 1 → ℝ ↦ (∑ q ∈ S, TauCeti.calderonZygmundBad F q.val z) - (F z - G z) := by
          filter_upwards [Lp.coeFn_sub (∑ q ∈ S,
              (TauCeti.memLp_calderonZygmundBad hF2 q.val).toLp _)
              ((hF2.sub hG2).toLp (F - G)),
            Lp.coeFn_finsetSum S fun q : 𝒬 ↦ (TauCeti.memLp_calderonZygmundBad hF2 q.val).toLp _,
            ae_all_iff.mpr fun q : 𝒬 ↦ (TauCeti.memLp_calderonZygmundBad hF2 q.val).coeFn_toLp,
            (hF2.sub hG2).coeFn_toLp] with z hz1 hz2 hz3 hz4
          simp only [uS, Pi.sub_apply, hz1, hz2, Finset.sum_apply, hz3, hz4]
        filter_upwards [hes.quasiMeasurePreserving.ae_eq_comp hLp_ae] with y hy
        dsimp only [Function.comp_apply, Pi.sub_apply] at hy ⊢
        rw [hy]
        simp only [bq, b, g, F, e.apply_symm_apply]
      rw [eLpNorm_congr_ae hae, eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable uS) hes,
        ← Lp.eNorm_def, toReal_eNorm]
    rw [heq_norm] at hbd
    have hbd' : ‖lipschitzCauchyOp φ ε (fun y ↦ (∑ q ∈ S, bq q y) - b y) x‖ ≤
        2 * (Real.sqrt ε)⁻¹ * ‖uS‖ := hbd
    calc ‖lipschitzCauchyOp φ ε (fun y ↦ (∑ q ∈ S, bq q y) - b y) x‖
        ≤ 2 * (Real.sqrt ε)⁻¹ * ‖uS‖ := hbd'
      _ < 2 * (Real.sqrt ε)⁻¹ * (η / (2 * (Real.sqrt ε)⁻¹)) :=
          mul_lt_mul_of_pos_left hdistLp hC_pos
      _ = η := mul_div_cancel₀ η hC_pos.ne'
  have hbq_pt : ∀ (q : 𝒬) (ε : ℝ), ε₀ ≤ ε →
      ∀ x : ℝ, x ∉ Metric.closedBall (cQ q.val) (2 * rQ q.val) →
      ‖lipschitzCauchyOp φ ε (bq q) x‖ₑ ≤
        ENNReal.ofReal (6 * L₁ * rQ q.val / |x - cQ q.val| ^ 2) * ∫⁻ y, ‖bq q y‖ₑ := by
    intro q ε hε₀ε x hx
    have hε : 0 < ε := hε₀.trans_le hε₀ε
    have hx_gt : 2 * rQ q.val < |x - cQ q.val| := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hx
    have hbq_mem : MemLp (bq q) 2 volume :=
      (TauCeti.memLp_calderonZygmundBad hF2 q.val).comp_measurePreserving hes
    have hbq_int : Integrable (bq q) volume :=
      hes.integrable_comp_emb e.symm.measurableEmbedding |>.mpr
        (TauCeti.integrable_calderonZygmundBad hF1 q.val)
    have hbq_mean : ∫ y : ℝ, bq q y = 0 := by
      rw [hes.integral_comp']
      exact TauCeti.integral_calderonZygmundBad F q.val
    have hsub_int : lipschitzCauchyOp φ ε (bq q) x =
        ∫ y : ℝ, (smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
          smoothCauchyKernel ε (lipschitzGraphPt φ (cQ q.val) -
              lipschitzGraphPt φ x)) * bq q y := by
      rw [lipschitzCauchyOp_def]
      have hconst_int : ∫ y : ℝ,
          smoothCauchyKernel ε (lipschitzGraphPt φ (cQ q.val) - lipschitzGraphPt φ x) *
            bq q y = 0 := by
        rw [integral_const_mul, hbq_mean, mul_zero]
      have hint1 : Integrable (fun y : ℝ ↦
          smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * bq q y) volume :=
        integrable_smoothCauchyKernel_lipschitz_mul hφ hε hbq_mem x
      rw [← sub_zero (∫ y, _), ← hconst_int, ← integral_sub hint1 (hbq_int.const_mul _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      ring
    rw [hsub_int]
    calc ‖∫ y : ℝ, (smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
            smoothCauchyKernel ε (lipschitzGraphPt φ (cQ q.val) - lipschitzGraphPt φ x)) * bq q y‖ₑ
        ≤ ∫⁻ y : ℝ, ‖(smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
            smoothCauchyKernel ε (lipschitzGraphPt φ (cQ q.val) -
                lipschitzGraphPt φ x)) * bq q y‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (6 * L₁ * rQ q.val / |x - cQ q.val| ^ 2) * ‖bq q y‖ₑ := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : e.symm y ∈ TauCeti.dyadicCube q.val.1 q.val.2
          · have hy_mem : (q.val.2 0 : ℝ) * (2 : ℝ) ^ q.val.1 ≤ y ∧
                y < ((q.val.2 0 : ℝ) + 1) * (2 : ℝ) ^ q.val.1 := by
              rw [TauCeti.mem_dyadicCube, funext_iff] at hy
              have h0 := hy 0
              rw [TauCeti.dyadicIndex_apply, Int.floor_eq_iff] at h0
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ q.val.1 := by positivity
              have hdiv : (e.symm y) 0 = y := rfl
              rw [hdiv] at h0
              constructor
              · exact (le_div_iff₀ h2pos).mp h0.1
              · exact (div_lt_iff₀ h2pos).mp h0.2
            have hy_dist : |y - cQ q.val| ≤ rQ q.val := by
              rw [abs_le]
              simp only [cQ, rQ]
              constructor <;> linarith
            have h2dist : 2 * |y - cQ q.val| ≤ |x - cQ q.val| := by linarith
            rw [eNorm_mul]
            refine mul_le_mul_left ?_ _
            rw [← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            have hker := norm_smoothCauchyKernel_lipschitz_sub_left_le hφ hε h2dist
            exact hker.trans (by gcongr)
          · simp [bq, TauCeti.calderonZygmundBad_of_notMem hy]
      _ = ENNReal.ofReal (6 * L₁ * rQ q.val / |x - cQ q.val| ^ 2) * ∫⁻ y, ‖bq q y‖ₑ :=
          lintegral_const_mul'' _ hbq_int.aestronglyMeasurable.eNorm
  have hbad_pt : ∀ x ∈ Ωᶜ, lipschitzCauchyMaxOp φ ε₀ b x ≤
      ∑' q : 𝒬, (Metric.closedBall (cQ q.val) (2 * rQ q.val))ᶜ.indicator
        (fun x ↦ ENNReal.ofReal (6 * L₁ * rQ q.val / |x - cQ q.val| ^ 2) * ∫⁻ y, ‖bq q y‖ₑ) x := by
    intro x hxΩ
    rw [lipschitzCauchyMaxOp_def]
    refine iSup₂_le fun ε hε₀ε ↦ ?_
    have hsum_enorm :
        ‖lipschitzCauchyOp φ ε b x‖ₑ ≤ ∑' q : 𝒬, ‖lipschitzCauchyOp φ ε (bq q) x‖ₑ := by
      rw [← (hbad_sum ε hε₀ε x).tsum_eq]
      exact eNorm_tsum_le_tsum_eNorm
    refine hsum_enorm.trans (tsum_le_tsum fun q ↦ ?_)
    have hxq : x ∉ Metric.closedBall (cQ q.val) (2 * rQ q.val) := fun hmem ↦
      hxΩ (Set.mem_biUnion q.property hmem)
    rw [Set.indicator_of_mem hxq]
    exact hbq_pt q ε hε₀ε x hxq
  have hbad_lint : ∫⁻ x in Ωᶜ, lipschitzCauchyMaxOp φ ε₀ b x ≤
      ENNReal.ofReal (12 * L₁) * ∫⁻ x, ‖f x‖ₑ := by
    have hq_tail_exact : ∀ q : 𝒬,
        ∫⁻ x in (Metric.closedBall (cQ q.val) (2 * rQ q.val))ᶜ,
          ENNReal.ofReal (6 * L₁ * rQ q.val / |x - cQ q.val| ^ 2) =
        ENNReal.ofReal (6 * L₁) := by
      intro q
      set c : ℝ := cQ q.val
      set r : ℝ := rQ q.val
      have hr : 0 < r := by simp only [r, rQ]; positivity
      have hsplit : (Metric.closedBall c (2 * r))ᶜ = Ioi (c + 2 * r) ∪ Iio (c - 2 * r) := by
        ext x
        simp only [mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, not_le, mem_union, mem_Ioi,
          mem_Iio, lt_abs, neg_sub]
        constructor
        · rintro (h | h) <;> [left; right] <;> linarith
        · rintro (h | h) <;> [left; right] <;> linarith
      have hdisj : Disjoint (Ioi (c + 2 * r)) (Iio (c - 2 * r)) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ by
          simp only [mem_Ioi, mem_Iio] at h1 h2; linarith
      rw [hsplit, lintegral_union measurableSet_Iio hdisj]
      have hright : ∫⁻ x in Ioi (c + 2 * r), ENNReal.ofReal (6 * L₁ * r / |x - c| ^ 2) =
          ENNReal.ofReal (3 * L₁) := by
        have hcomp := (measurePreserving_add_right volume c).setLIntegral_comp_preimage_emb
          (measurableEmbedding_addRight c)
          (fun x ↦ ENNReal.ofReal (6 * L₁ * r / |x - c| ^ 2)) (Ioi (c + 2 * r))
        have hpre : (fun u : ℝ ↦ u + c) ⁻¹' Ioi (c + 2 * r) = Ioi (2 * r) := by
          ext u; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
        rw [← hcomp, hpre]
        have hcongr : ∀ u ∈ Ioi (2 * r),
            ENNReal.ofReal (6 * L₁ * r / |u + c - c| ^ 2) =
            ENNReal.ofReal (6 * L₁ * r) * ENNReal.ofReal ((u ^ 2)⁻¹) := by
          intro u hu
          rw [add_sub_cancel_right, abs_of_pos (by linarith [mem_Ioi.mp hu]),
            div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
        rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
          lintegral_const_mul'' _ (by fun_prop), lintegral_inv_sq_Ioi (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp; ring
      have hleft : ∫⁻ x in Iio (c - 2 * r), ENNReal.ofReal (6 * L₁ * r / |x - c| ^ 2) =
          ENNReal.ofReal (3 * L₁) := by
        have hmp : MeasurePreserving (fun u : ℝ ↦ c - u) volume volume := by
          have heq : (fun u : ℝ ↦ c - u) = (fun x : ℝ ↦ c + x) ∘ Neg.neg := by
            ext u; simp [sub_eq_add_neg]
          rw [heq]
          exact (measurePreserving_add_left volume c).comp (Measure.measurePreserving_neg volume)
        have hemb : MeasurableEmbedding (fun u : ℝ ↦ c - u) :=
          (Homeomorph.subLeft c).measurableEmbedding
        have hcomp := hmp.setLIntegral_comp_preimage_emb hemb
          (fun x ↦ ENNReal.ofReal (6 * L₁ * r / |x - c| ^ 2)) (Iio (c - 2 * r))
        have hpre : (fun u : ℝ ↦ c - u) ⁻¹' Iio (c - 2 * r) = Ioi (2 * r) := by
          ext u; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
        rw [← hcomp, hpre]
        have hcongr : ∀ u ∈ Ioi (2 * r),
            ENNReal.ofReal (6 * L₁ * r / |c - u - c| ^ 2) =
            ENNReal.ofReal (6 * L₁ * r) * ENNReal.ofReal ((u ^ 2)⁻¹) := by
          intro u hu
          have hsub : c - u - c = -u := by ring
          rw [hsub, abs_neg, abs_of_pos (by linarith [mem_Ioi.mp hu]),
            div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
        rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
          lintegral_const_mul'' _ (by fun_prop), lintegral_inv_sq_Ioi (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp; ring
      rw [hright, hleft, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have hq_norm : ∀ q : 𝒬,
        ∫⁻ y, ‖bq q y‖ₑ ≤ 2 * ∫⁻ z in TauCeti.dyadicCube q.val.1 q.val.2, ‖F z‖ₑ := by
      intro q
      rw [hes.lintegral_comp_emb e.symm.measurableEmbedding
        (fun z ↦ ‖TauCeti.calderonZygmundBad F q.val z‖ₑ)]
      exact TauCeti.lintegral_enorm_calderonZygmundBad_le F q.val
    calc ∫⁻ x in Ωᶜ, lipschitzCauchyMaxOp φ ε₀ b x
        ≤ ∫⁻ x in Ωᶜ, ∑' q : 𝒬, (Metric.closedBall (cQ q.val) (2 * rQ q.val))ᶜ.indicator
            (fun x ↦ ENNReal.ofReal (6 * L₁ * rQ q.val / |x - cQ q.val| ^ 2) * ∫⁻ y, ‖bq q y‖ₑ) x :=
          setLIntegral_mono' hΩ_meas.compl hbad_pt
      _ = ∑' q : 𝒬, ∫⁻ x in Ωᶜ, (Metric.closedBall (cQ q.val) (2 * rQ q.val))ᶜ.indicator
            (fun x ↦ ENNReal.ofReal (6 * L₁ * rQ q.val / |x -
                cQ q.val| ^ 2) * ∫⁻ y, ‖bq q y‖ₑ) x := by
          refine lintegral_tsum fun q ↦ ?_
          exact ((by fun_prop : Measurable fun x : ℝ ↦
            ENNReal.ofReal (6 * L₁ * rQ q.val / |x - cQ q.val| ^ 2) * ∫⁻ y, ‖bq q y‖ₑ).indicator
            isClosed_closedBall.measurableSet.compl).aemeasurable
      _ ≤ ∑' q : 𝒬, ∫⁻ x in (Metric.closedBall (cQ q.val) (2 * rQ q.val))ᶜ,
            ENNReal.ofReal (6 * L₁ * rQ q.val / |x - cQ q.val| ^ 2) * ∫⁻ y, ‖bq q y‖ₑ := by
          refine tsum_le_tsum fun q ↦ ?_
          rw [lintegral_indicator isClosed_closedBall.measurableSet.compl,
            Measure.restrict_restrict isClosed_closedBall.measurableSet.compl]
          exact lintegral_mono_set Set.inter_subset_left
      _ = ∑' q : 𝒬, ENNReal.ofReal (6 * L₁) * ∫⁻ y, ‖bq q y‖ₑ := by
          refine tsum_congr fun q ↦ ?_
          rw [lintegral_mul_const'' _ (by fun_prop), hq_tail_exact q]
      _ ≤ ∑' q : 𝒬, ENNReal.ofReal (6 * L₁) *
            (2 * ∫⁻ z in TauCeti.dyadicCube q.val.1 q.val.2, ‖F z‖ₑ) :=
          tsum_le_tsum fun q ↦ mul_le_mul_right (hq_norm q) _
      _ = ENNReal.ofReal (12 * L₁) *
            ∑' q : 𝒬, ∫⁻ z in TauCeti.dyadicCube q.val.1 q.val.2, ‖F z‖ₑ := by
          have h12 : ∀ q : 𝒬, ENNReal.ofReal (6 * L₁) *
              (2 * ∫⁻ z in TauCeti.dyadicCube q.val.1 q.val.2, ‖F z‖ₑ) =
              ENNReal.ofReal (12 * L₁) * ∫⁻ z in TauCeti.dyadicCube q.val.1 q.val.2, ‖F z‖ₑ := by
            intro q
            rw [← mul_assoc, mul_comm _ (2 : ℝ≥0∞), ← ENNReal.ofReal_ofNat (n := 2),
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 2; ring
          simp_rw [h12]
          exact ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (12 * L₁) * ∫⁻ z in ⋃ q ∈ 𝒬, TauCeti.dyadicCube q.1 q.2, ‖F z‖ₑ := by
          rw [lintegral_biUnion (Set.to_countable 𝒬)
            (fun _ _ ↦ TauCeti.measurableSet_dyadicCube _ _)
            TauCeti.pairwiseDisjoint_calderonZygmundCubes]
      _ ≤ ENNReal.ofReal (12 * L₁) * ∫⁻ z : Fin 1 → ℝ, ‖F z‖ₑ :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _
      _ = ENNReal.ofReal (12 * L₁) * ∫⁻ x : ℝ, ‖f x‖ₑ := by rw [hF_L1]
  have hpiece3 : t * volume ({x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ b x} \ Ω) ≤
      ENNReal.ofReal (24 * L₁) * ∫⁻ x, ‖f x‖ₑ := by
    have hcheb : (t / 2) * volume ({x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ b x} \ Ω) ≤
        ∫⁻ x in Ωᶜ, lipschitzCauchyMaxOp φ ε₀ b x := by
      have hmeas_b : AEMeasurable (lipschitzCauchyMaxOp φ ε₀ b) (volume.restrict Ωᶜ) :=
        (measurable_lipschitzCauchyMaxOp hφ hε₀ hb2).aemeasurable
      have hrest : (volume.restrict Ωᶜ) ({x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ b x} \ Ω) =
          volume ({x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ b x} \ Ω) := by
        rw [Measure.restrict_apply' hΩ_meas.compl, Set.inter_eq_left.mpr fun x
          (hx : x ∈ {y : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ b y} \ Ω) ↦ hx.2]
      calc (t / 2) * volume ({x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ b x} \ Ω)
          = (t / 2) * (volume.restrict Ωᶜ)
              ({x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ b x} \ Ω) := by rw [hrest]
        _ ≤ (t / 2) * (volume.restrict Ωᶜ) {x : ℝ | t / 2 ≤ lipschitzCauchyMaxOp φ ε₀ b x} :=
            mul_le_mul_right (measure_mono (fun _ hx ↦ by
              simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hx ⊢; exact le_of_lt hx.1)) _
        _ ≤ ∫⁻ x in Ωᶜ, lipschitzCauchyMaxOp φ ε₀ b x := mul_meas_ge_le_lintegral₀ hmeas_b (t / 2)
    calc t * volume ({x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ b x} \ Ω)
        = 2 * ((t / 2) * volume ({x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ b x} \ Ω)) := by
          rw [← mul_assoc, h2_div]
      _ ≤ 2 * (ENNReal.ofReal (12 * L₁) * ∫⁻ x, ‖f x‖ₑ) :=
          mul_le_mul_right (hcheb.trans hbad_lint) 2
      _ = ENNReal.ofReal (24 * L₁) * ∫⁻ x, ‖f x‖ₑ := by
          rw [← mul_assoc, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
          congr 2; ring
  -- Combine all three pieces.
  calc t * volume {x : ℝ | t < lipschitzCauchyMaxOp φ ε₀ f x}
      ≤ t * (volume {x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ g x} + volume Ω +
          volume ({x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ b x} \ Ω)) := by
        refine mul_le_mul_right ?_ t
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ = t * volume {x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ g x} + t * volume Ω +
          t * volume ({x : ℝ | t / 2 < lipschitzCauchyMaxOp φ ε₀ b x} \ Ω) := by
        rw [mul_add, mul_add]
    _ ≤ (ENNReal.ofReal (8 * M₂ ^ 2) * ∫⁻ x, ‖f x‖ₑ) + (2 * ∫⁻ x, ‖f x‖ₑ) +
          (ENNReal.ofReal (24 * L₁) * ∫⁻ x, ‖f x‖ₑ) :=
        add_le_add (add_le_add hpiece1 hpiece2) hpiece3
    _ = ENNReal.ofReal (lipschitzCauchyMaxWeak1Const L₀) * ∫⁻ x, ‖f x‖ₑ := by
        rw [lipschitzCauchyMaxWeak1Const_def,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_ofNat]
        ring

end Complex
