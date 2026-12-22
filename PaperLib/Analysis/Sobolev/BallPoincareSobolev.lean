module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.BallSobolev
public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Affine

/-!
# Scale-Invariant Three-Dimensional Ball Poincaré--Sobolev and Interpolation Inequalities

Scale-invariant critical $W^{1,1}(B_r(x_0)) \to L^{3/2}(B_r(x_0))$ and
$H^1(B_r(x_0)) \to L^6(B_r(x_0))$ / $L^3(B_r(x_0))$ Poincaré--Sobolev inequalities on open balls in
$\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), with the $W^{1,2} \times W^{1,2} \to W^{1,1}$ product
rule, $2 \le q \le 6$ ball Gagliardo--Nirenberg interpolation, Lin's multi-scale $L^3$ ball slice
inequality, and positive and negative sharpness witnesses.

## Main declarations
* `TauCeti.W1p.hasWeakFDerivOn_mul_of_w12`, `TauCeti.W1p.mulW11`, `TauCeti.W1p.mulW11_def`,
  `TauCeti.W1p.value_mulW11_ae`, `TauCeti.W1p.gradient_mulW11_ae`, `TauCeti.W1p.mulW11_zero_left`,
  `TauCeti.W1p.mulW11_zero_right`:
  $W^{1,2}(\Omega) \times W^{1,2}(\Omega) \to W^{1,1}(\Omega)$ product rule on open domains.
* `TauCeti.ballW11L32Const`, `TauCeti.ballW11L32Const_def`, `TauCeti.ballW11L32Const_pos`,
  `TauCeti.W1p.memLp_value_three_halves_ball`,
  `TauCeti.W1p.setIntegral_ball_sub_setAverage_rpow_three_halves_two_thirds_le`,
  `TauCeti.W1p.setIntegral_ball_abs_sub_setAverage_rpow_three_halves_le`,
  `TauCeti.W1p.setIntegral_ball_mul_sub_setAverage_rpow_three_halves_le`,
  `TauCeti.W1p.setIntegral_ball_mul_sub_setAverage_rpow_three_halves_le_l2`:
  scale-invariant 3D ball $W^{1,1} \to L^{3/2}$ Poincaré--Sobolev and product oscillation bounds.
* `TauCeti.ballH1PoincareL6Const`, `TauCeti.ballH1PoincareL6Const_def`,
  `TauCeti.ballH1PoincareL6Const_pos`,
  `TauCeti.W1p.setIntegral_ball_sub_setAverage_pow_six_rpow_one_third_le_coords`,
  `TauCeti.W1p.setIntegral_ball_abs_sub_setAverage_pow_six_rpow_one_third_le`,
  `TauCeti.W1p.setIntegral_ball_sub_setAverage_pow_three_le_coords`,
  `TauCeti.W1p.setIntegral_ball_abs_sub_setAverage_pow_three_le`:
  scale-invariant 3D ball $H^1 \to L^6$ and $L^3$ Poincaré--Sobolev inequalities.
* `TauCeti.W1p.setIntegral_ball_norm_rpow_le_gagliardoNirenberg_coords`,
  `TauCeti.W1p.setIntegral_ball_abs_rpow_le_gagliardoNirenberg`,
  `TauCeti.W1p.setIntegral_ball_norm_pow_three_le_of_le_coords`,
  `TauCeti.W1p.setIntegral_ball_abs_pow_three_le_of_le`:
  3D ball Gagliardo--Nirenberg ($2 \le q \le 6$) and Lin's multi-scale $L^3$ ball slice inequality.
* `TauCeti.W1p.exists_ball_w11_pos_oscillation_and_gradient`,
  `TauCeti.W1p.not_exists_ball_w11_l32_without_mean`: positive and negative sharpness witnesses. -/

public section
noncomputable section
open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise Topology
namespace TauCeti
private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

private abbrev SplitR3 := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))

private abbrev Ball3 (x₀ : Vec3) (r : ℝ) : Opens Vec3 := ⟨ball x₀ r, isOpen_ball⟩

/-! ### Section 1: Product Rule $W^{1,2}(\Omega) \times W^{1,2}(\Omega) \to W^{1,1}(\Omega)$ -/
private lemma lintegral_enorm_smul_le {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure α} {f : α → ℝ} {g : α → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x • g x‖ₑ ∂μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  simp_rw [eNorm_smul]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.eNorm
    hg.eNorm).trans_eq ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg]; simp

private lemma memLp_one_smul_of_memLp_two {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure α} {f : α → ℝ} {g : α → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : MemLp (fun x ↦ f x • g x) 1 μ := by
  have hsm : AEStronglyMeasurable (fun x ↦ f x • g x) μ :=
    hf.aestronglyMeasurable.smul hg.aestronglyMeasurable
  rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero, eLpNorm_one_eq_lintegral_eNorm hsm]
  exact (lintegral_enorm_smul_le hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)

private lemma tendsto_eLpNorm_sub_of_tendsto_lp {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ → Lp F p μ}
    {L₀ : Lp F p μ} (hL : Tendsto L atTop (𝓝 L₀)) (f : ℕ → α → F) (f₀ : α → F)
    (hf : ∀ n, L n =ᵐ[μ] f n) (hf₀ : L₀ =ᵐ[μ] f₀) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ f n x - f₀ x) p μ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n ↦ ‖L n - L₀‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hL.sub (tendsto_const_nhds (x := L₀))).norm
  refine (by simpa only [← ofReal_norm, ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal h0 : Tendsto (fun n ↦ ‖L n - L₀‖ₑ) atTop (𝓝 0)).congr fun n ↦ ?_
  rw [Lp.eNorm_def]; refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (L n) L₀, hf n, hf₀] with x hsub hfn h0x
  simp only [hsub, Pi.sub_apply, hfn, h0x]

section ProductRule
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}

private lemma w12_mul_memLp (u v : W1p mu Omega 2) :
    MemLp (fun x ↦ W1p.value u x * W1p.value v x) 1 (mu.restrict Omega) ∧
      MemLp (fun x ↦ W1p.value u x • W1p.gradient v x +
        W1p.value v x • W1p.gradient u x) 1 (mu.restrict Omega) :=
  ⟨by simpa only [smul_eq_mul] using
        memLp_one_smul_of_memLp_two (Lp.memLp (W1p.value u)) (Lp.memLp (W1p.value v)),
    (memLp_one_smul_of_memLp_two (Lp.memLp (W1p.value u)) (Lp.memLp (W1p.gradient v))).add
      (memLp_one_smul_of_memLp_two (Lp.memLp (W1p.value v)) (Lp.memLp (W1p.gradient u)))⟩

variable [FiniteDimensional ℝ E]

/-- **Weak Leibniz rule for $W^{1,2}(\Omega) \times W^{1,2}(\Omega)$.** -/
theorem W1p.hasWeakFDerivOn_mul_of_w12 (u v : W1p mu Omega 2) :
    HasWeakFDerivOn mu Omega (fun x ↦ W1p.value u x * W1p.value v x)
      (fun x ↦ innerSL ℝ (W1p.value u x • W1p.gradient v x +
        W1p.value v x • W1p.gradient u x)) := by
  obtain ⟨huv_mem, hgrad_mem⟩ := w12_mul_memLp u v
  apply hasWeakFDerivOn_iff_forall_isCompact_closure.2; intro V hVc hVcl
  have hVsub : (V : Set E) ⊆ (Omega : Set E) := subset_closure.trans hVcl
  have hVle : V ≤ Omega := SetLike.coe_subset_coe.mp hVsub
  have hrm : mu.restrict (V : Set E) ≤ mu.restrict (Omega : Set E) :=
    Measure.restrict_mono hVsub le_rfl
  have : IsFiniteMeasure (mu.restrict (V : Set E)) := ⟨(Measure.restrict_apply_univ _).trans_lt
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top)⟩
  obtain ⟨a, ha_mem, ha_tendsto⟩ := mem_closure_iff_seq_limit.mp
    (W1p.restrictL_mem_closure_range_ofTestFunctionₗ (U := V) (by simp) hVc hVcl u)
  choose phi hphi using ha_mem; have hv_loc := locallyIntegrableOn_of_locallyIntegrable_restrict
    ((huv_mem.mono_measure hrm).integrable le_rfl).locallyIntegrable
  have hg_loc : ∀ w : E, LocallyIntegrableOn (fun x ↦ innerSL ℝ (W1p.value u x • W1p.gradient v x +
        W1p.value v x • W1p.gradient u x) w) V mu := fun w ↦
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((((hgrad_mem.mono_measure hrm).integrable le_rfl).const_inner w).congr
        (Eventually.of_forall fun _ ↦ by
          simp only [innerSL_apply_apply, real_inner_comm])).locallyIntegrable
  have hchain := fun n ↦ by simpa only [smul_eq_mul] using
    ((W1p.hasWeakFDerivOn v).mono hVle).contDiff_smul_gradient (phi n).contDiff
  have hval_tend := tendsto_eLpNorm_sub_of_tendsto_lp
    (((W1p.value (mu := mu) (Omega := V) (p := 2)).continuous.tendsto _).comp ha_tendsto)
    (fun n x ↦ (phi n : E → ℝ) x) (W1p.value u) (fun n ↦ by
      rw [Function.comp_apply, ← hphi n]
      refine (W1p.value_restrictL_ae hVle _).trans ?_; rw [W1p.value_ofTestFunctionₗ]
      exact (testFunctionLp_apply_ae (mu := mu) 2 (phi n)).filter_mono (ae_mono hrm))
    (W1p.value_restrictL_ae hVle u)
  have hgrad_tend := tendsto_eLpNorm_sub_of_tendsto_lp
    (((W1p.gradient (mu := mu) (Omega := V) (p := 2)).continuous.tendsto _).comp ha_tendsto)
    (fun n x ↦ ∇ (phi n : E → ℝ) x) (W1p.gradient u) (fun n ↦ by
      rw [Function.comp_apply, ← hphi n]
      refine (W1p.gradient_restrictL_ae hVle _).trans ?_; rw [W1p.gradient_ofTestFunctionₗ]
      exact (gradientTestFunctionLp_apply_ae (mu := mu) 2 (phi n)).filter_mono (ae_mono hrm))
    (W1p.gradient_restrictL_ae hVle u)
  have hv_mem2 := (Lp.memLp (W1p.value v)).mono_measure hrm
  have hgv_mem2 := (Lp.memLp (W1p.gradient v)).mono_measure hrm
  have hu_asm := (Lp.aestronglyMeasurable (W1p.value u)).mono_measure hrm
  have hgu_asm := (Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure hrm
  refine hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop) hv_loc hg_loc hchain ?_ ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const hval_tend (Or.inr hv_mem2.eLpNorm_ne_top))
      (fun _ ↦ zero_le) fun n ↦ ?_
    simp_rw [show ∀ x, (phi n : E → ℝ) x * W1p.value v x - W1p.value u x * W1p.value v x =
      ((phi n : E → ℝ) x - W1p.value u x) • W1p.value v x from fun _ ↦ by
        simp only [smul_eq_mul]; ring]
    exact lintegral_enorm_smul_le ((phi n).contDiff.continuous.aestronglyMeasurable.sub hu_asm)
      hv_mem2.aestronglyMeasurable
  · have hlim : Tendsto (fun n ↦
        eLpNorm (fun x ↦ (phi n : E → ℝ) x - W1p.value u x) 2 (mu.restrict V) *
          eLpNorm (W1p.gradient v) 2 (mu.restrict V) +
        eLpNorm (W1p.value v) 2 (mu.restrict V) *
          eLpNorm (fun x ↦ ∇ (phi n : E → ℝ) x - W1p.gradient u x) 2 (mu.restrict V))
        atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.mul_const hval_tend (Or.inr hgv_mem2.eLpNorm_ne_top)).add
        (ENNReal.Tendsto.const_mul hgrad_tend (Or.inr hv_mem2.eLpNorm_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ ?_
    have hpt : ∀ x, ‖innerSL ℝ ((phi n : E → ℝ) x • W1p.gradient v x +
          W1p.value v x • ∇ (phi n : E → ℝ) x) -
        innerSL ℝ (W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x)‖ₑ ≤
      ‖((phi n : E → ℝ) x - W1p.value u x) • W1p.gradient v x‖ₑ +
        ‖W1p.value v x • (∇ (phi n : E → ℝ) x - W1p.gradient u x)‖ₑ := fun x ↦ by
      have hnorm : ‖innerSL ℝ (((phi n : E → ℝ) x • W1p.gradient v x +
            W1p.value v x • ∇ (phi n : E → ℝ) x) -
          (W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x))‖ =
        ‖((phi n : E → ℝ) x - W1p.value u x) • W1p.gradient v x +
          W1p.value v x • (∇ (phi n : E → ℝ) x - W1p.gradient u x)‖ :=
        ((InnerProductSpace.toDual ℝ E).norm_map _).trans
          (congrArg norm (by rw [sub_smul, smul_sub]; abel))
      rw [← map_sub, ← ofReal_norm, hnorm, ofReal_norm]; exact eNorm_add_le _ _
    have h1 := lintegral_enorm_smul_le
      ((phi n).contDiff.continuous.aestronglyMeasurable.sub hu_asm) hgv_mem2.aestronglyMeasurable
    have h2 := lintegral_enorm_smul_le hv_mem2.aestronglyMeasurable
      ((ContDiff.continuous_gradient (phi n).contDiff (by simp)).aestronglyMeasurable.sub hgu_asm)
    exact (lintegral_mono hpt).trans <| (lintegral_add_left'
      (((phi n).contDiff.continuous.aestronglyMeasurable.sub hu_asm).smul
        hgv_mem2.aestronglyMeasurable).eNorm _).trans_le (add_le_add h1 h2)

/-- **Product of two $W^{1,2}(\Omega)$ functions in $W^{1,1}(\Omega)$.** -/
def W1p.mulW11 (u v : W1p mu Omega 2) : W1p mu Omega 1 :=
  let hv := (w12_mul_memLp u v).1; let hg := (w12_mul_memLp u v).2
  W1p.mk (hv.toLp _) (hg.toLp _) <|
    ((W1p.hasWeakFDerivOn_mul_of_w12 u v).congr_ae hv.coeFn_toLp.symm).congr_ae_deriv
      (hg.coeFn_toLp.mono fun _ hx ↦ congrArg (innerSL ℝ) hx.symm)

/-- Defining characterization of `TauCeti.W1p.mulW11` via its value and weak gradient components. -/
lemma W1p.mulW11_def (u v : W1p mu Omega 2) :
    W1p.value (W1p.mulW11 u v) =ᵐ[mu.restrict Omega] (fun x ↦ W1p.value u x * W1p.value v x) ∧
      W1p.gradient (W1p.mulW11 u v) =ᵐ[mu.restrict Omega]
        fun x ↦ W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x :=
  ⟨by dsimp only [W1p.mulW11]; rw [W1p.value_mk]; exact MemLp.coeFn_toLp _,
    by dsimp only [W1p.mulW11]; rw [W1p.gradient_mk]; exact MemLp.coeFn_toLp _⟩

/-- The value of `TauCeti.W1p.mulW11 u v` agrees almost everywhere with `u * v`. -/
theorem W1p.value_mulW11_ae (u v : W1p mu Omega 2) :
    W1p.value (W1p.mulW11 u v) =ᵐ[mu.restrict Omega] fun x ↦ W1p.value u x * W1p.value v x :=
  (W1p.mulW11_def u v).1

/-- The weak gradient of `TauCeti.W1p.mulW11 u v` agrees a.e. with `u • ∇v + v • ∇u`. -/
theorem W1p.gradient_mulW11_ae (u v : W1p mu Omega 2) :
    W1p.gradient (W1p.mulW11 u v) =ᵐ[mu.restrict Omega]
      fun x ↦ W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x :=
  (W1p.mulW11_def u v).2

private lemma eq_zero_of_value_ae_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : W1p mu Omega p}
    (hw : W1p.value w =ᵐ[mu.restrict Omega] 0) : w = 0 :=
  W1p.ext_value <| Lp.ext <| by
    rw [map_zero]
    exact hw.trans (Lp.coeFn_zero ℝ p (mu.restrict Omega)).symm

@[simp, grind =] theorem W1p.mulW11_zero_left (v : W1p mu Omega 2) : W1p.mulW11 0 v = 0 := by
  have h0 : W1p.value (0 : W1p mu Omega 2) = 0 := map_zero _
  refine eq_zero_of_value_ae_zero ?_
  filter_upwards [W1p.value_mulW11_ae (0 : W1p mu Omega 2) v,
    h0 ▸ Lp.coeFn_zero ℝ 2 (mu.restrict Omega)] with x hmul hz
  simp only [hmul, hz, Pi.zero_apply, zero_mul]

@[simp, grind =] theorem W1p.mulW11_zero_right (u : W1p mu Omega 2) : W1p.mulW11 u 0 = 0 := by
  have h0 : W1p.value (0 : W1p mu Omega 2) = 0 := map_zero _
  refine eq_zero_of_value_ae_zero ?_
  filter_upwards [W1p.value_mulW11_ae u (0 : W1p mu Omega 2),
    h0 ▸ Lp.coeFn_zero ℝ 2 (mu.restrict Omega)] with x hmul hz
  simp only [hmul, hz, Pi.zero_apply, mul_zero]
end ProductRule

/-! ### Section 2: Scale-Invariant 3D Ball $W^{1,1} \to L^{3/2}$ Poincaré--Sobolev Inequality -/
private lemma finrank_splitR3 : finrank ℝ SplitR3 = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 2))).finrank_eq,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]

private lemma inv_three_halves_add_inv_finrank_splitR3 :
    (3 / 2 : ℝ≥0∞)⁻¹ + (finrank ℝ SplitR3 : ℝ≥0∞)⁻¹ = (1 : ℝ≥0∞)⁻¹ := by
  rw [finrank_splitR3, ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  simpa [ENNReal.coe_inv, ENNReal.coe_div] using
    congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by norm_num : (2 / 3 : ℝ≥0) + 3⁻¹ = 1⁻¹)

private lemma three_halves_ne_top : (3 / 2 : ℝ≥0∞) ≠ ∞ :=
  ENNReal.div_ne_top (by norm_num) (by norm_num)

private lemma three_halves_ne_zero : (3 / 2 : ℝ≥0∞) ≠ 0 := by simp [ENNReal.div_eq_zero_iff]

private lemma three_halves_toReal : (3 / 2 : ℝ≥0∞).toReal = 3 / 2 := by simp [ENNReal.toReal_div]

private def unitBallW11L32Const : ℝ≥0 :=
  (W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith (Ω := ⟨ball (0 : SplitR3) 1, isOpen_ball⟩)
    (p := 1) (pstar := 3 / 2) (q := 3 / 2) three_halves_ne_top
    inv_three_halves_add_inv_finrank_splitR3
    (isLipschitzDomainWith_ball (0 : SplitR3) zero_lt_one zero_lt_one) isBounded_ball le_rfl).choose

private lemma unitBallW11L32Const_spec (u : W1p volume ⟨ball (0 : SplitR3) 1, isOpen_ball⟩ 1) :
    eLpNorm (W1p.value u) (3 / 2) (volume.restrict (ball (0 : SplitR3) 1)) ≤
      unitBallW11L32Const * ‖u‖ₑ :=
  (W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith (Ω := ⟨ball (0 : SplitR3) 1, isOpen_ball⟩)
    (p := 1) (pstar := 3 / 2) (q := 3 / 2) three_halves_ne_top
    inv_three_halves_add_inv_finrank_splitR3
    (isLipschitzDomainWith_ball (0 : SplitR3) zero_lt_one zero_lt_one) isBounded_ball
    le_rfl).choose_spec u

/-- Universal positive constant for the 3D ball $W^{1,1} \to L^{3/2}$ Poincaré--Sobolev bound. -/
def ballW11L32Const : ℝ := 17 * (unitBallW11L32Const : ℝ) + 1

/-- Defining formula for `TauCeti.ballW11L32Const`. -/
lemma ballW11L32Const_def : ballW11L32Const =
    17 * ((W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith
      (Ω := ⟨ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) 1, isOpen_ball⟩)
      (p := 1) (pstar := 3 / 2) (q := 3 / 2) (ENNReal.div_ne_top (by norm_num) (by norm_num))
      (by rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 2))).finrank_eq,
            Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
            show (1 + 2 : ℕ) = 3 by rfl,
            ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          simpa [ENNReal.coe_inv, ENNReal.coe_div] using
            congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by norm_num : (2 / 3 : ℝ≥0) + 3⁻¹ = 1⁻¹))
      (isLipschitzDomainWith_ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))
        zero_lt_one zero_lt_one) isBounded_ball le_rfl).choose : ℝ) + 1 := (rfl)

/-- Positivity of `TauCeti.ballW11L32Const`. -/
theorem ballW11L32Const_pos : 0 < ballW11L32Const := by rw [ballW11L32Const_def]; positivity

private lemma unitBall_w11_l32 (v : W1p volume (Ball3 0 1) 1) :
    MemLp (W1p.value v) (3 / 2) (volume.restrict (ball (0 : Vec3) 1)) ∧
      (∫ z in ball (0 : Vec3) 1, |W1p.value v z| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
        unitBallW11L32Const * ((∫ z in ball (0 : Vec3) 1, |W1p.value v z|) +
          ∫ z in ball (0 : Vec3) 1, ‖W1p.gradient v z‖) := by
  let e : SplitR3 ≃ₗᵢ[ℝ] Vec3 := (stdOrthonormalBasis ℝ _).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr finrank_splitR3))
  have hpre_ball : e ⁻¹' ball (0 : Vec3) 1 = ball (0 : SplitR3) 1 := by simp [e.preimage_ball]
  have hpre : ((⟨ball (0 : SplitR3) 1, isOpen_ball⟩ : Opens _) : Set _) =
      e.toAffineIsometryEquiv ⁻¹' (Ball3 0 1 : Set _) := hpre_ball.symm
  have hmp : MeasurePreserving e
      (volume.restrict (ball (0 : SplitR3) 1)) (volume.restrict (ball (0 : Vec3) 1)) :=
    hpre_ball ▸ e.measurePreserving.restrict_preimage measurableSet_ball
  set u := W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hpre v
  have heLp_eq : eLpNorm (W1p.value u) (3 / 2) (volume.restrict (ball (0 : SplitR3) 1)) =
      eLpNorm (W1p.value v) (3 / 2) (volume.restrict (ball (0 : Vec3) 1)) :=
    (eLpNorm_congr_ae (W1p.value_compAffineIsometryEquivL_ae _ hpre v)).trans <|
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (W1p.value v)) hmp
  have hle_v : eLpNorm (W1p.value v) (3 / 2) (volume.restrict (ball (0 : Vec3) 1)) ≤
      unitBallW11L32Const * ‖v‖ₑ :=
    (heLp_eq ▸ unitBallW11L32Const_spec u).trans <| mul_le_mul_right ((ofReal_norm u).symm.trans_le
      ((ENNReal.ofReal_le_ofReal (W1p.norm_compAffineIsometryEquivL_le _ _ v)).trans_eq
        (ofReal_norm v))) _
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero three_halves_ne_zero).2
    (hle_v.trans_lt (by finiteness)), ?_⟩
  have hreal : (eLpNorm (W1p.value v) (3 / 2) (volume.restrict (ball (0 : Vec3) 1))).toReal ≤
      unitBallW11L32Const * ‖v‖ := by
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
      ENNReal.toReal_mono (by finiteness) hle_v
  have hv_asm : AEStronglyMeasurable (W1p.value v) (volume.restrict (ball (0 : Vec3) 1)) :=
    Lp.aestronglyMeasurable (W1p.value v)
  have hg_asm : AEStronglyMeasurable (W1p.gradient v) (volume.restrict (ball (0 : Vec3) 1)) :=
    Lp.aestronglyMeasurable (W1p.gradient v)
  have hval_norm : ‖W1p.value v‖ = ∫ z in ball (0 : Vec3) 1, |W1p.value v z| := by
    rw [Lp.norm_def]; change (eLpNorm (W1p.value v) 1 (volume.restrict (ball 0 1))).toReal = _
    rw [eLpNorm_one_eq_lintegral_eNorm hv_asm, ← integral_norm_eq_lintegral_eNorm hv_asm]; simp
  have hgrad_norm : ‖W1p.gradient v‖ = ∫ z in ball (0 : Vec3) 1, ‖W1p.gradient v z‖ := by
    rw [Lp.norm_def]; change (eLpNorm (W1p.gradient v) 1 (volume.restrict (ball 0 1))).toReal = _
    rw [eLpNorm_one_eq_lintegral_eNorm hg_asm, ← integral_norm_eq_lintegral_eNorm hg_asm]
  rw [show (∫ z in ball (0 : Vec3) 1, |W1p.value v z| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) =
      (eLpNorm (W1p.value v) (3 / 2) (volume.restrict (ball (0 : Vec3) 1))).toReal by
    rw [toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal three_halves_ne_zero three_halves_ne_top hv_asm,
      three_halves_toReal]; simp only [Real.norm_eq_abs, inv_div]]
  refine hreal.trans (mul_le_mul_of_nonneg_left ?_ unitBallW11L32Const.coe_nonneg)
  rw [← hval_norm, ← hgrad_norm]; exact W1p.norm_le_norm_value_add_norm_gradient v

private lemma unitBall_w11_poincare_l32 (v : W1p volume (Ball3 0 1) 1) :
    MemLp (W1p.value v) (3 / 2) (volume.restrict (ball (0 : Vec3) 1)) ∧ (∫ z in ball (0 : Vec3) 1,
        |W1p.value v z - ⨍ y in ball (0 : Vec3) 1, W1p.value v y| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
      ballW11L32Const * ∫ z in ball (0 : Vec3) 1, ‖W1p.gradient v z‖ := by
  have : IsFiniteMeasure (volume.restrict (Ball3 0 1 : Set Vec3)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set m : ℝ := ⨍ y in ball (0 : Vec3) 1, W1p.value v y
  set v₀ : W1p volume (Ball3 0 1) 1 := v - W1p.const m
  have hv₀_val : ∀ᵐ z ∂volume.restrict (ball (0 : Vec3) 1), W1p.value v₀ z = W1p.value v z - m := by
    filter_upwards [W1p.value_sub_ae v (W1p.const m),
      Lp.coeFn_const 1 (volume.restrict (Ball3 0 1 : Set Vec3)) m] with z h1 h2
    rw [h1, Pi.sub_apply, W1p.value_const]; exact congrArg (W1p.value v z - ·) h2
  refine ⟨(unitBall_w11_l32 v).1, ?_⟩; have hv₀_est := (unitBall_w11_l32 v₀).2
  have hpoinc : ∫ z in ball (0 : Vec3) 1, |W1p.value v z - m| ≤
      16 * ∫ z in ball (0 : Vec3) 1, ‖W1p.gradient v z‖ := by
    simpa only [finrank_euclideanSpace_fin, show (2 : ℝ) ^ (3 + 1) * 1 = 16 by norm_num] using
      W1p.setIntegral_abs_value_sub_setAverage_le_of_ball_subset (Omega := Ball3 0 1) subset_rfl v
  rw [integral_congr_ae (hv₀_val.mono fun _ hx ↦ congrArg (fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ)) hx),
    integral_congr_ae (hv₀_val.mono fun _ hx ↦ congrArg abs hx),
    show W1p.gradient v₀ = W1p.gradient v by rw [map_sub, W1p.gradient_const, sub_zero]]
    at hv₀_est
  have hg_nn : 0 ≤ ∫ z in ball (0 : Vec3) 1, ‖W1p.gradient v z‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hstep := hv₀_est.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hpoinc _) unitBallW11L32Const.coe_nonneg)
  change _ ≤ (17 * (unitBallW11L32Const : ℝ) + 1) * _; nlinarith [hstep, hg_nn]

private lemma ball_w11_poincare_l32 {x₀ : Vec3} {r : ℝ} (hr : 0 < r)
    (u : W1p volume (Ball3 x₀ r) 1) :
    MemLp (W1p.value u) (3 / 2) (volume.restrict (ball x₀ r)) ∧ (∫ x in ball x₀ r,
        |W1p.value u x - ⨍ y in ball x₀ r, W1p.value u y| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
      ballW11L32Const * ∫ x in ball x₀ r, ‖W1p.gradient u x‖ := by
  let A : Vec3 ≃L[ℝ] Vec3 := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  let Φ : Vec3 → Vec3 := fun z ↦ x₀ + A z
  have hA_clm : (A : Vec3 →L[ℝ] Vec3) = r • ContinuousLinearMap.id ℝ _ := by
    ext z i; simp [A, Units.smul_def]
  have hA_det : LinearMap.det (A : Vec3 →ₗ[ℝ] Vec3) = r ^ 3 := by
    rw [show (A : Vec3 →ₗ[ℝ] _) = r • LinearMap.id by ext z i; simp [A, Units.smul_def],
      LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]
  have himg : Φ '' ball (0 : Vec3) 1 = ball x₀ r :=
    (show Φ '' ball (0 : Vec3) 1 = x₀ +ᵥ r • ball (0 : Vec3) 1 by
      rw [← Set.image_smul, ← Set.image_vadd, Set.image_image]; rfl).trans (affinity_unitBall hr x₀)
  have hfderiv : ∀ z, fderiv ℝ Φ z = r • ContinuousLinearMap.id ℝ _ := fun _ ↦ by
    rw [← hA_clm]; exact (A.hasFDerivAt.const_add x₀).fderiv
  have hint_ball : ∀ g : Vec3 → ℝ,
      ∫ x in ball x₀ r, g x = r ^ 3 * ∫ z in ball (0 : Vec3) 1, g (Φ z) := fun g ↦ by
    rw [← himg]
    change ∫ x in (fun z ↦ x₀ + (A : Vec3 →ₗ[ℝ] Vec3) z) '' ball 0 1, g x = _
    rw [LinearMap.integral_image_affine (A : Vec3 →ₗ[ℝ] Vec3) x₀ g (ball 0 1) volume,
      hA_det, abs_of_pos (pow_pos hr 3)]
    simp only [smul_eq_mul, integral_const_mul, Φ]
    rfl
  have hdiff : DifferentiableOn ℝ Φ (Ball3 0 1 : Set _) :=
    (A.differentiable.const_add x₀).differentiableOn
  have hinj : InjOn Φ (Ball3 0 1 : Set _) := ((add_right_injective x₀).comp A.injective).injOn
  have hmaps : MapsTo Φ (Ball3 0 1 : Set _) (Ball3 x₀ r : Set _) := fun z hz ↦ by
    change Φ z ∈ ball x₀ r; rw [← himg]; exact mem_image_of_mem Φ hz
  have hL : ∀ z ∈ (Ball3 0 1 : Set _), ‖fderiv ℝ Φ z‖ ≤ r := fun z _ ↦ by
    rw [hfderiv z, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le
  have hdet : ∀ z ∈ (Ball3 0 1 : Set _), r ^ 3 ≤ |(fderiv ℝ Φ z).det| := fun z _ ↦ by
    rw [hfderiv z, ← hA_clm]; change r ^ 3 ≤ |LinearMap.det (A : Vec3 →ₗ[ℝ] _)|
    rw [hA_det, abs_of_pos (pow_pos hr 3)]
  set v := W1p.compL Φ ENNReal.one_ne_top hdiff hinj hmaps hL (pow_pos hr 3) hdet u
  obtain ⟨hv_mem, hv_est⟩ := unitBall_w11_poincare_l32 v
  have hval_ae : ∀ᵐ z ∂volume.restrict (ball (0 : Vec3) 1), W1p.value v z = W1p.value u (Φ z) :=
    W1p.value_compL_ae Φ ENNReal.one_ne_top hdiff hinj hmaps hL (pow_pos hr 3) hdet u
  have hgrad_ae : ∀ᵐ z ∂volume.restrict (ball (0 : Vec3) 1),
      W1p.gradient v z = r • W1p.gradient u (Φ z) := by
    filter_upwards [W1p.gradient_compL_ae Φ ENNReal.one_ne_top hdiff hinj hmaps hL (pow_pos hr 3)
      hdet u] with z hz
    rw [hz, hfderiv z, map_smul, ContinuousLinearMap.adjoint_id, smul_apply,
      ContinuousLinearMap.id_apply]
  have hv_asm : AEStronglyMeasurable (W1p.value v) (volume.restrict (ball (0 : Vec3) 1)) :=
    Lp.aestronglyMeasurable (W1p.value v)
  have hu_asm : AEStronglyMeasurable (W1p.value u) (volume.restrict (ball x₀ r)) :=
    Lp.aestronglyMeasurable (W1p.value u)
  have hu_int32 : IntegrableOn (fun x ↦ |W1p.value u x| ^ (3 / 2 : ℝ)) (ball x₀ r) volume := by
    have hiff := A.integrableOn_image_affine_iff x₀
      (fun x ↦ |W1p.value u x| ^ (3 / 2 : ℝ)) (ball 0 1) volume
    rw [show (fun x ↦ x₀ + A x) '' ball 0 1 = ball x₀ r from himg] at hiff
    have hv_int32 : Integrable (fun z ↦ |W1p.value v z| ^ (3 / 2 : ℝ))
        (volume.restrict (ball (0 : Vec3) 1)) := by
      simpa only [Real.norm_eq_abs, three_halves_toReal] using
        (integrable_norm_rpow_iff hv_asm three_halves_ne_zero three_halves_ne_top).2 hv_mem
    exact hiff.2 (hv_int32.congr (hval_ae.mono fun _ hz ↦
      congrArg (fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ)) hz))
  refine ⟨(integrable_norm_rpow_iff hu_asm three_halves_ne_zero three_halves_ne_top).1
    (by simpa only [Real.norm_eq_abs, three_halves_toReal] using hu_int32.integrable), ?_⟩
  have havg : (⨍ y in ball x₀ r, W1p.value u y) = ⨍ z in ball (0 : Vec3) 1, W1p.value v z := by
    rw [setAverage_eq, setAverage_eq, hint_ball, Measure.addHaar_real_ball_of_pos volume x₀ hr,
      finrank_euclideanSpace_fin, ← integral_congr_ae hval_ae]
    simp only [smul_eq_mul, mul_inv]; field_simp [(pow_pos hr 3).ne']
  have hint_osc : ∫ x in ball x₀ r,
        |W1p.value u x - ⨍ y in ball x₀ r, W1p.value u y| ^ (3 / 2 : ℝ) =
      r ^ 3 * ∫ z in ball (0 : Vec3) 1,
        |W1p.value v z - ⨍ y in ball (0 : Vec3) 1, W1p.value v y| ^ (3 / 2 : ℝ) := by
    rw [hint_ball, havg]; congr 1; exact (integral_congr_ae (hval_ae.mono fun _ hz ↦
      congrArg (fun t : ℝ ↦ |t - _| ^ (3 / 2 : ℝ)) hz)).symm
  have hint_grad : ∫ z in ball (0 : Vec3) 1, ‖W1p.gradient v z‖ =
      r⁻¹ ^ 2 * ∫ x in ball x₀ r, ‖W1p.gradient u x‖ := by
    rw [hint_ball, show ∫ z in ball (0 : Vec3) 1, ‖W1p.gradient v z‖ =
        r * ∫ z in ball (0 : Vec3) 1, ‖W1p.gradient u (Φ z)‖ by
      rw [← integral_const_mul]; exact integral_congr_ae (hgrad_ae.mono fun z hz ↦ by
        change ‖W1p.gradient v z‖ = r * ‖W1p.gradient u (Φ z)‖
        rw [hz, norm_smul, Real.norm_of_nonneg hr.le])]; field_simp [hr.ne']
  rw [hint_osc, Real.mul_rpow (pow_nonneg hr.le 3)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_natCast r 3,
    ← Real.rpow_mul hr.le, show (3 : ℕ) * (2 / 3 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left hv_est (sq_nonneg r)).trans_eq ?_
  rw [hint_grad]; field_simp [hr.ne']

/-- **Critical $W^{1,1}(B_r(x_0)) \hookrightarrow L^{3/2}(B_r(x_0))$ membership on 3D balls.** -/
theorem W1p.memLp_value_three_halves_ball {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 1) :
    MemLp (W1p.value u) (3 / 2) (volume.restrict (ball x₀ r)) := (ball_w11_poincare_l32 hr u).1

/-- **Scale-invariant 3D ball $W^{1,1} \to L^{3/2}$ Poincaré--Sobolev inequality (norm form).** -/
theorem W1p.setIntegral_ball_sub_setAverage_rpow_three_halves_two_thirds_le
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 1) :
    (∫ x in ball x₀ r, |W1p.value u x - ⨍ y in ball x₀ r, W1p.value u y| ^ (3 / 2 : ℝ)) ^
        (2 / 3 : ℝ) ≤ ballW11L32Const * ∫ x in ball x₀ r, ‖W1p.gradient u x‖ :=
  (ball_w11_poincare_l32 hr u).2

/-- **Scale-invariant 3D ball $W^{1,1} \to L^{3/2}$ Poincaré--Sobolev inequality (power form).** -/
theorem W1p.setIntegral_ball_abs_sub_setAverage_rpow_three_halves_le
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 1) :
    ∫ x in ball x₀ r, |W1p.value u x - ⨍ y in ball x₀ r, W1p.value u y| ^ (3 / 2 : ℝ) ≤
      ballW11L32Const ^ (3 / 2 : ℝ) * (∫ x in ball x₀ r, ‖W1p.gradient u x‖) ^ (3 / 2 : ℝ) := by
  have hI_nn : 0 ≤ ∫ x in ball x₀ r,
      |W1p.value u x - ⨍ y in ball x₀ r, W1p.value u y| ^ (3 / 2 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _)
    (W1p.setIntegral_ball_sub_setAverage_rpow_three_halves_two_thirds_le hr u)
    (by positivity : (0 : ℝ) ≤ 3 / 2)
  rwa [← Real.rpow_mul hI_nn, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one,
    Real.mul_rpow ballW11L32Const_pos.le (integral_nonneg fun _ ↦ norm_nonneg _)] at hpow

private lemma integrable_abs_value_mul_norm_gradient {x₀ : Vec3} {r : ℝ}
    (u v : W1p volume (Ball3 x₀ r) 2) :
    Integrable (fun x ↦ |W1p.value u x| * ‖W1p.gradient v x‖) (volume.restrict (ball x₀ r)) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hu0 : MemLp (W1p.value u) 2 (volume.restrict (ball x₀ r)) := Lp.memLp (W1p.value u)
  have hv0 : MemLp (W1p.gradient v) 2 (volume.restrict (ball x₀ r)) := Lp.memLp (W1p.gradient v)
  have hu : MemLp (fun x ↦ |W1p.value u x|) 2 (volume.restrict (ball x₀ r)) := by
    simpa only [Real.norm_eq_abs] using hu0.norm
  simpa only [smul_eq_mul] using (memLp_one_smul_of_memLp_two hu hv0.norm).integrable le_rfl

/-- **Product $W^{1,2} \times W^{1,2} \to L^{3/2}$ oscillation estimate on 3D balls.** -/
theorem W1p.setIntegral_ball_mul_sub_setAverage_rpow_three_halves_le
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (u v : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2) :
    ∫ x in ball x₀ r, |W1p.value u x * W1p.value v x -
        ⨍ y in ball x₀ r, W1p.value u y * W1p.value v y| ^ (3 / 2 : ℝ) ≤
      ballW11L32Const ^ (3 / 2 : ℝ) * (∫ x in ball x₀ r,
        (|W1p.value u x| * ‖W1p.gradient v x‖ + |W1p.value v x| * ‖W1p.gradient u x‖)) ^
          (3 / 2 : ℝ) := by
  have : IsFiniteMeasure (volume.restrict (Ball3 x₀ r : Set Vec3)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set w := W1p.mulW11 u v; have hval : (W1p.value w : Vec3 → ℝ) =ᵐ[volume.restrict (ball x₀ r)]
    fun x ↦ W1p.value u x * W1p.value v x := W1p.value_mulW11_ae u v
  have hgrad_le : ∫ x in ball x₀ r, ‖W1p.gradient w x‖ ≤ ∫ x in ball x₀ r,
      (|W1p.value u x| * ‖W1p.gradient v x‖ + |W1p.value v x| * ‖W1p.gradient u x‖) := by
    refine integral_mono_ae (((Lp.memLp (W1p.gradient w)).integrable le_rfl).norm)
      ((integrable_abs_value_mul_norm_gradient u v).add
        (integrable_abs_value_mul_norm_gradient v u)) ?_
    filter_upwards [W1p.gradient_mulW11_ae u v] with x hx; change ‖W1p.gradient w x‖ ≤
      |W1p.value u x| * ‖W1p.gradient v x‖ + |W1p.value v x| * ‖W1p.gradient u x‖
    rw [hx]; refine (norm_add_le _ _).trans ?_; simp only [norm_smul, Real.norm_eq_abs, le_refl]
  rw [← average_congr hval, ← integral_congr_ae (hval.mono fun _ hx ↦
    congrArg (fun t : ℝ ↦ |t - _| ^ (3 / 2 : ℝ)) hx)]
  exact (W1p.setIntegral_ball_abs_sub_setAverage_rpow_three_halves_le hr w).trans <|
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ norm_nonneg _) hgrad_le (by positivity))
      (Real.rpow_nonneg ballW11L32Const_pos.le _)

/-- **Cauchy--Schwarz $L^2$-gradient product oscillation estimate on 3D balls.** -/
theorem W1p.setIntegral_ball_mul_sub_setAverage_rpow_three_halves_le_l2
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (u v : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2) :
    ∫ x in ball x₀ r, |W1p.value u x * W1p.value v x -
        ⨍ y in ball x₀ r, W1p.value u y * W1p.value v y| ^ (3 / 2 : ℝ) ≤
      ballW11L32Const ^ (3 / 2 : ℝ) * ((∫ x in ball x₀ r, (W1p.value u x) ^ 2) ^ (1 / 2 : ℝ) *
          (∫ x in ball x₀ r, ‖W1p.gradient v x‖ ^ 2) ^ (1 / 2 : ℝ) +
        (∫ x in ball x₀ r, (W1p.value v x) ^ 2) ^ (1 / 2 : ℝ) *
          (∫ x in ball x₀ r, ‖W1p.gradient u x‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) := by
  have hcs : ∀ a b : W1p volume (Ball3 x₀ r) 2, ∫ x in ball x₀ r,
      |W1p.value a x| * ‖W1p.gradient b x‖ ≤ (∫ x in ball x₀ r, (W1p.value a x) ^ 2) ^ (1 / 2 : ℝ) *
        (∫ x in ball x₀ r, ‖W1p.gradient b x‖ ^ 2) ^ (1 / 2 : ℝ) := fun a b ↦ by
    have ha_val : MemLp (W1p.value a) 2 (volume.restrict (ball x₀ r)) := Lp.memLp (W1p.value a)
    have hb_grad : MemLp (W1p.gradient b) 2 (volume.restrict (ball x₀ r)) :=
      Lp.memLp (W1p.gradient b)
    have ha : MemLp (fun x ↦ |W1p.value a x|) (ENNReal.ofReal 2) (volume.restrict (ball x₀ r)) := by
      simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using ha_val.norm
    have hb : MemLp (fun x ↦ ‖W1p.gradient b x‖) (ENNReal.ofReal 2)
        (volume.restrict (ball x₀ r)) := by simpa only [ENNReal.ofReal_ofNat] using hb_grad.norm
    simpa only [Real.rpow_two, sq_abs] using integral_mul_le_Lp_mul_Lq_of_nonneg
      Real.HolderConjugate.two_two (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ha hb
  refine (W1p.setIntegral_ball_mul_sub_setAverage_rpow_three_halves_le hr u v).trans <|
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (integral_nonneg fun _ ↦ add_nonneg
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (mul_nonneg (abs_nonneg _) (norm_nonneg _))) ?_
      (by positivity)) (Real.rpow_nonneg ballW11L32Const_pos.le _)
  rw [integral_add (integrable_abs_value_mul_norm_gradient u v)
    (integrable_abs_value_mul_norm_gradient v u)]; exact add_le_add (hcs u v) (hcs v u)

/-! ### Section 3: Scale-Invariant 3D Ball $H^1 \to L^6$ and $L^3$ Poincaré--Sobolev -/
/-- Universal positive constant for the 3D ball $H^1 \to L^6$ and $L^3$ Poincaré--Sobolev bounds. -/
def ballH1PoincareL6Const : ℝ := 257 * IncompressibleNavierStokes.ballH1L6Const

/-- Defining formula for `TauCeti.ballH1PoincareL6Const`. -/
lemma ballH1PoincareL6Const_def :
    ballH1PoincareL6Const = 257 * IncompressibleNavierStokes.ballH1L6Const := (rfl)

/-- Positivity of `TauCeti.ballH1PoincareL6Const`. -/
theorem ballH1PoincareL6Const_pos : 0 < ballH1PoincareL6Const := by
  rw [ballH1PoincareL6Const_def]
  exact mul_pos (by norm_num) IncompressibleNavierStokes.ballH1L6Const_pos

private lemma one_le_ballH1L6Const : (1 : ℝ) ≤ IncompressibleNavierStokes.ballH1L6Const := by
  rw [IncompressibleNavierStokes.ballH1L6Const_def, ← sub_nonneg]; ring_nf; positivity

private lemma one_le_ballH1PoincareL6Const : (1 : ℝ) ≤ ballH1PoincareL6Const := by
  rw [ballH1PoincareL6Const_def]; linarith [one_le_ballH1L6Const]

private lemma setAverage_apply_eq {x₀ : Vec3} {r : ℝ} {w : Vec3 → Vec3}
    (hw : IntegrableOn w (ball x₀ r) volume) (i : Fin 3) :
    (⨍ y in ball x₀ r, w y) i = ⨍ y in ball x₀ r, w y i := by
  rw [setAverage_eq, setAverage_eq]
  change ((volume.real (ball x₀ r))⁻¹ • ∫ y in ball x₀ r, w y) i =
    (volume.real (ball x₀ r))⁻¹ • ∫ y in ball x₀ r, w y i
  rw [PiLp.smul_apply]; congr 1; exact ((EuclideanSpace.proj i).integral_comp_comm hw).symm

private lemma memLp_vec_of_w1p_coords {x₀ : Vec3} {r : ℝ} {w : Vec3 → Vec3}
    (u : Fin 3 → W1p volume (Ball3 x₀ r) 2)
    (hw : ∀ i : Fin 3, W1p.value (u i) =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ w x i) :
    MemLp w 2 (volume.restrict (ball x₀ r)) :=
  memLp_piLp_iff.2 fun i ↦ (Lp.memLp (W1p.value (u i))).ae_eq (hw i)

private lemma setIntegral_sub_setAverage_norm_sq_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} [IsFiniteMeasure (μ.restrict s)] {w : α → Vec3}
    (hw2 : MemLp w 2 (μ.restrict s)) :
    ∫ x in s, ‖w x - ⨍ y in s, w y ∂μ‖ ^ 2 ∂μ ≤ ∫ x in s, ‖w x‖ ^ 2 ∂μ := by
  set m := ⨍ y in s, w y ∂μ; have hw1 : IntegrableOn w s μ := hw2.integrable (by norm_num)
  have hnorm_sq : Integrable (fun x ↦ ‖w x‖ ^ 2) (μ.restrict s) :=
    hw2.integrable_norm_pow two_ne_zero
  have hinner_int : Integrable (fun x ↦ ⟪w x, m⟫_ℝ) (μ.restrict s) := hw1.inner_const m
  have hint_sub : ∫ x in s, ‖w x - m‖ ^ 2 ∂μ =
      (∫ x in s, ‖w x‖ ^ 2 ∂μ) - 2 * (∫ x in s, ⟪w x, m⟫_ℝ ∂μ) + μ.real s * ‖m‖ ^ 2 := by
    simp_rw [norm_sub_sq_real]
    have h1 := integral_add (μ := μ.restrict s) (hnorm_sq.sub (hinner_int.const_mul 2))
      (integrable_const (‖m‖ ^ 2)); simp only [Pi.sub_apply] at h1
    rw [h1, integral_sub hnorm_sq (hinner_int.const_mul 2), integral_const_mul, setIntegral_const,
      smul_eq_mul]
  have hint_inner : ∫ x in s, ⟪w x, m⟫_ℝ ∂μ = μ.real s * ‖m‖ ^ 2 := by
    rw [integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm m (w x)),
      integral_inner hw1 m]
    by_cases h0 : μ.real s = 0
    · have hms : μ s = 0 := ((ENNReal.toReal_eq_zero_iff (μ s)).1 h0).resolve_right
        (by simpa [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict s) univ)
      rw [h0, zero_mul, setIntegral_measure_zero _ hms, inner_zero_right]
    · rw [show ∫ y in s, w y ∂μ = μ.real s • m by
        rw [show m = (μ.real s)⁻¹ • ∫ y in s, w y ∂μ from setAverage_eq _ _ _, smul_smul,
          mul_inv_cancel₀ h0, one_smul], real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hint_sub, hint_inner]
  linarith [mul_nonneg (measureReal_nonneg (μ := μ) (s := s)) (sq_nonneg ‖m‖)]

private lemma integral_norm_rpow_le_holder {α E' : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E'] {μ : Measure α} {w : α → E'} (s α₁ α₂ : ℝ) {p q r₁ r₂ : ℝ}
    (hpq : p.HolderConjugate q) (hs : α₁ + α₂ ≠ 0) (hs_eq : α₁ + α₂ = s)
    (hr₁ : α₁ * p = r₁) (hr₂ : α₂ * q = r₂)
    (hw₁ : Integrable (fun x ↦ ‖w x‖ ^ r₁) μ) (hw₂ : Integrable (fun x ↦ ‖w x‖ ^ r₂) μ) :
    ∫ x, ‖w x‖ ^ s ∂μ ≤ (∫ x, ‖w x‖ ^ r₁ ∂μ) ^ (1 / p) * (∫ x, ‖w x‖ ^ r₂ ∂μ) ^ (1 / q) := by
  have hasm : ∀ {α' p' r' : ℝ}, p' ≠ 0 → α' * p' = r' → Integrable (fun x ↦ ‖w x‖ ^ r') μ →
      AEStronglyMeasurable (fun x ↦ ‖w x‖ ^ α') μ := fun {α' p' r'} hp0 hr' hw' ↦ by
    have hm := (hw'.aestronglyMeasurable.aemeasurable.pow_const (1 / p')).aestronglyMeasurable
    rwa [show (fun x ↦ (‖w x‖ ^ r') ^ (1 / p')) = fun x ↦ ‖w x‖ ^ α' from funext fun x ↦ by
      rw [← Real.rpow_mul (norm_nonneg (w x)), ← hr', mul_assoc, mul_one_div_cancel hp0,
        mul_one]] at hm
  have hf_mem : MemLp (fun x ↦ ‖w x‖ ^ α₁) (ENNReal.ofReal p) μ :=
    (integrable_norm_rpow_iff (hasm hpq.pos.ne' hr₁ hw₁) (ENNReal.ofReal_pos.2 hpq.pos).ne'
      ENNReal.ofReal_ne_top).1
      (by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.toReal_ofReal hpq.nonneg, ← Real.rpow_mul (norm_nonneg _), hr₁] using hw₁)
  have hg_mem : MemLp (fun x ↦ ‖w x‖ ^ α₂) (ENNReal.ofReal q) μ :=
    (integrable_norm_rpow_iff (hasm hpq.symm.pos.ne' hr₂ hw₂)
      (ENNReal.ofReal_pos.2 hpq.symm.pos).ne' ENNReal.ofReal_ne_top).1
      (by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.toReal_ofReal hpq.symm.nonneg, ← Real.rpow_mul (norm_nonneg _), hr₂] using hw₂)
  rw [show (fun x ↦ ‖w x‖ ^ s) = fun x ↦ ‖w x‖ ^ α₁ * ‖w x‖ ^ α₂ from funext fun x ↦ by
      rw [← Real.rpow_add' (norm_nonneg (w x)) hs, hs_eq],
    show (fun x ↦ ‖w x‖ ^ r₁) = fun x ↦ (‖w x‖ ^ α₁) ^ p from funext fun x ↦ by
      rw [← Real.rpow_mul (norm_nonneg (w x)), hr₁],
    show (fun x ↦ ‖w x‖ ^ r₂) = fun x ↦ (‖w x‖ ^ α₂) ^ q from funext fun x ↦ by
      rw [← Real.rpow_mul (norm_nonneg (w x)), hr₂]]
  exact integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hf_mem hg_mem

private lemma scalar_to_vec_w1p {x₀ : Vec3} {r : ℝ} (u : W1p volume (Ball3 x₀ r) 2) :
    let w : Vec3 → Vec3 := fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then W1p.value u x else 0
    let G : Vec3 → Fin 3 → Fin 3 → ℝ := fun x i j ↦ if i = 0 then W1p.gradient u x j else 0
    let uVec : Fin 3 → W1p volume (Ball3 x₀ r) 2 := fun i ↦ if i = 0 then u else 0
    (∀ i, W1p.value (uVec i) =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ w x i) ∧
      (∀ i, W1p.gradient (uVec i) =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ WithLp.toLp 2 (G x i)) ∧
      (∀ x, ‖w x‖ = |W1p.value u x|) ∧
      (∀ x, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2 = ‖W1p.gradient u x‖ ^ 2) ∧
      (∀ x, ‖w x - ⨍ y in ball x₀ r, w y‖ = |W1p.value u x - ⨍ y in ball x₀ r, W1p.value u y|) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  dsimp only
  have hw_ae : ∀ i : Fin 3, W1p.value (if i = 0 then u else 0) =ᵐ[volume.restrict (ball x₀ r)]
      fun x ↦ (WithLp.toLp 2 fun k : Fin 3 ↦ if k = 0 then W1p.value u x else 0) i := fun i ↦ by
    by_cases hi : i = 0; · subst hi; exact EventuallyEq.rfl
    · simp only [hi, ↓reduceIte]; change W1p.value (0 : W1p volume _ 2) =ᵐ[_] 0
      rw [map_zero]; exact Lp.coeFn_zero _ _ _
  have hw1 := (memLp_vec_of_w1p_coords _ hw_ae).integrable (by norm_num)
  refine ⟨hw_ae, fun i ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · by_cases hi : i = 0; · subst hi; exact EventuallyEq.rfl
    · simp only [hi, ↓reduceIte]; change W1p.gradient (0 : W1p volume _ 2) =ᵐ[_] fun _ ↦ 0
      rw [map_zero]; exact Lp.coeFn_zero _ _ _
  · rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  · simp [Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq]
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [setAverage_apply_eq hw1 0, setAverage_apply_eq hw1 1, setAverage_apply_eq hw1 2,
      Real.sqrt_sq_eq_abs]

private lemma value_sub_const_coords_ae {x₀ : Vec3} {r : ℝ}
    [IsFiniteMeasure (volume.restrict (ball x₀ r))] {w : Vec3 → Vec3}
    (u : Fin 3 → W1p volume (Ball3 x₀ r) 2)
    (hw : ∀ i : Fin 3, W1p.value (u i) =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ w x i)
    (m : Vec3) (i : Fin 3) :
    W1p.value (u i - W1p.const (m i)) =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ (w x - m) i := by
  filter_upwards [W1p.value_sub_ae (u i) (W1p.const (m i)), hw i,
    Lp.coeFn_const 2 (volume.restrict (ball x₀ r)) (m i)] with x h1 h2 h3
  rw [h1, Pi.sub_apply, W1p.value_const]; exact congrArg₂ (· - ·) h2 h3

/-- **Scale-invariant 3D ball $H^1 \to L^6$ Poincaré--Sobolev inequality (vector-valued).** -/
theorem W1p.setIntegral_ball_sub_setAverage_pow_six_rpow_one_third_le_coords
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}
    (u : Fin 3 → W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2)
    (hw : ∀ i : Fin 3, W1p.value (u i) =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ w x i)
    (hG : ∀ i : Fin 3,
      W1p.gradient (u i) =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ WithLp.toLp 2 (G x i)) :
    (∫ x in ball x₀ r, ‖w x - ⨍ y in ball x₀ r, w y‖ ^ 6) ^ (1 / 3 : ℝ) ≤
      ballH1PoincareL6Const * ∫ x in ball x₀ r, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hw1 := (memLp_vec_of_w1p_coords u hw).integrable (by norm_num)
  set m := ⨍ y in ball x₀ r, w y; let u₀ : Fin 3 → W1p volume (Ball3 x₀ r) 2 :=
    fun i ↦ u i - W1p.const (m i)
  have hu₀_val := value_sub_const_coords_ae u hw m; have hu₀_grad : ∀ i : Fin 3,
      W1p.gradient (u₀ i) =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ WithLp.toLp 2 (G x i) := fun i ↦
    (show W1p.gradient (u₀ i) = W1p.gradient (u i) by
      simp only [u₀, map_sub, W1p.gradient_const, sub_zero]) ▸ hG i
  have hsob := IncompressibleNavierStokes.setIntegral_ball_pow_six_rpow_one_third_le_of_w1p_coords
    hr u₀ hu₀_val hu₀_grad
  have hpoinc_coord : ∀ i : Fin 3, ∫ x in ball x₀ r, (w x i - m i) ^ 2 ≤
      256 * r ^ 2 * ∫ x in ball x₀ r, ∑ j : Fin 3, G x i j ^ 2 := fun i ↦ by
    have hP := W1p.setIntegral_value_sub_setAverage_sq_le_of_ball_subset
      (Omega := Ball3 x₀ r) subset_rfl (u i)
    have hmi : m i = ⨍ y in ball x₀ r, W1p.value (u i) y :=
      (setAverage_apply_eq hw1 i).trans (average_congr (hw i).symm)
    rw [show ∫ x in ball x₀ r, (W1p.value (u i) x - ⨍ y in ball x₀ r, W1p.value (u i) y) ^ 2 =
          ∫ x in ball x₀ r, (w x i - m i) ^ 2 by
        rw [← hmi]
        exact integral_congr_ae ((hw i).mono fun _ hx ↦ congrArg (fun t : ℝ ↦ (t - m i) ^ 2) hx),
      show ∫ x in ball x₀ r, ‖W1p.gradient (u i) x‖ ^ 2 =
          ∫ x in ball x₀ r, ∑ j : Fin 3, G x i j ^ 2 from
        integral_congr_ae ((hG i).mono fun _ hx ↦ by
          simp only [hx, EuclideanSpace.real_norm_sq_eq]), finrank_euclideanSpace_fin] at hP
    simpa only [show (2 : ℝ) ^ (3 + 1) = 16 by norm_num, mul_pow,
      show (16 : ℝ) ^ 2 = 256 by norm_num] using hP
  have hcoord_int : ∀ i : Fin 3,
      Integrable (fun x ↦ (w x i - m i) ^ 2) (volume.restrict (ball x₀ r)) := fun i ↦ by
    simpa only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply] using
      ((Lp.memLp (W1p.value (u₀ i))).ae_eq (hu₀_val i)).integrable_norm_pow two_ne_zero
  have hg_int : ∀ i : Fin 3,
      Integrable (fun x ↦ ∑ j : Fin 3, G x i j ^ 2) (volume.restrict (ball x₀ r)) := fun i ↦
    ((Lp.memLp (W1p.gradient (u i))).norm.integrable_sq).congr
      ((hG i).mono fun _ hx ↦ by simp only [hx, EuclideanSpace.real_norm_sq_eq])
  have hpoinc : ∫ x in ball x₀ r, ‖w x - m‖ ^ 2 ≤
      256 * r ^ 2 * ∫ x in ball x₀ r, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2 := by
    rw [show ∫ x in ball x₀ r, ‖w x - m‖ ^ 2 = ∑ i : Fin 3, ∫ x in ball x₀ r, (w x i - m i) ^ 2 by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ EuclideanSpace.real_norm_sq_eq _),
      integral_finsetSum Finset.univ fun i _ ↦ hg_int i, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hpoinc_coord i
  have hr_cancel : r⁻¹ ^ 2 * ∫ x in ball x₀ r, ‖w x - m‖ ^ 2 ≤
      256 * ∫ x in ball x₀ r, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2 :=
    (mul_le_mul_of_nonneg_left hpoinc (sq_nonneg r⁻¹)).trans_eq (by field_simp [hr.ne'])
  have hG_nn : 0 ≤ ∫ x in ball x₀ r, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2 :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine hsob.trans ?_; rw [ballH1PoincareL6Const_def]
  nlinarith [IncompressibleNavierStokes.ballH1L6Const_pos, hr_cancel, hG_nn]

/-- **Scale-invariant 3D ball $H^1 \to L^6$ Poincaré--Sobolev inequality (scalar).** -/
theorem W1p.setIntegral_ball_abs_sub_setAverage_pow_six_rpow_one_third_le
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2) :
    (∫ x in ball x₀ r, |W1p.value u x - ⨍ y in ball x₀ r, W1p.value u y| ^ 6) ^ (1 / 3 : ℝ) ≤
      ballH1PoincareL6Const * ∫ x in ball x₀ r, ‖W1p.gradient u x‖ ^ 2 := by
  obtain ⟨hw, hG, _, hgrad, havg⟩ := scalar_to_vec_w1p u; simpa only [havg, hgrad] using
    W1p.setIntegral_ball_sub_setAverage_pow_six_rpow_one_third_le_coords hr _ hw hG

/-- **Scale-invariant 3D ball $L^3$ Poincaré--Sobolev interpolation (vector-valued).** -/
theorem W1p.setIntegral_ball_sub_setAverage_pow_three_le_coords
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}
    (u : Fin 3 → W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2)
    (hw : ∀ i : Fin 3, W1p.value (u i) =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ w x i)
    (hG : ∀ i : Fin 3,
      W1p.gradient (u i) =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ WithLp.toLp 2 (G x i)) :
    ∫ x in ball x₀ r, ‖w x - ⨍ y in ball x₀ r, w y‖ ^ 3 ≤ ballH1PoincareL6Const ^ (3 / 4 : ℝ) *
      (∫ x in ball x₀ r, ‖w x - ⨍ y in ball x₀ r, w y‖ ^ 2) ^ (3 / 4 : ℝ) *
      (∫ x in ball x₀ r, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) ^ (3 / 4 : ℝ) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set m := ⨍ y in ball x₀ r, w y; have hw2 := (memLp_vec_of_w1p_coords u hw).sub (memLp_const m)
  have hw6 := IncompressibleNavierStokes.integrableOn_ball_pow_six_of_w1p_coords hr
    (fun i ↦ u i - W1p.const (m i)) (value_sub_const_coords_ae u hw m)
  have hhold := integral_norm_rpow_le_holder (w := fun x ↦ w x - m) 3 (3 / 2) (3 / 2) (r₁ := 2)
    (r₂ := 6) (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩ :
      Real.HolderConjugate (4 / 3 : ℝ) 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [Real.rpow_ofNat, Pi.sub_apply] using hw2.integrable_norm_pow two_ne_zero)
    (by simpa only [Real.rpow_ofNat] using hw6.integrable)
  simp only [Real.rpow_ofNat, show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num] at hhold
  have h6_nn : 0 ≤ ∫ x in ball x₀ r, ‖w x - m‖ ^ 6 :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 6
  have hG_nn : 0 ≤ ∫ x in ball x₀ r, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2 :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h6_rpow : (∫ x in ball x₀ r, ‖w x - m‖ ^ 6) ^ (1 / 4 : ℝ) ≤
      ballH1PoincareL6Const ^ (3 / 4 : ℝ) *
        (∫ x in ball x₀ r, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) ^ (3 / 4 : ℝ) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg h6_nn _)
      (W1p.setIntegral_ball_sub_setAverage_pow_six_rpow_one_third_le_coords hr u hw hG)
      (by positivity : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul h6_nn, Real.mul_rpow ballH1PoincareL6Const_pos.le hG_nn] at hpow
    simpa only [show (1 / 3 : ℝ) * (3 / 4) = 1 / 4 by norm_num] using hpow
  exact hhold.trans ((mul_le_mul_of_nonneg_left h6_rpow
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)).trans_eq (by ring))

/-- **Scale-invariant 3D ball $L^3$ Poincaré--Sobolev interpolation (scalar).** -/
theorem W1p.setIntegral_ball_abs_sub_setAverage_pow_three_le
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2) :
    ∫ x in ball x₀ r, |W1p.value u x - ⨍ y in ball x₀ r, W1p.value u y| ^ 3 ≤
      ballH1PoincareL6Const ^ (3 / 4 : ℝ) * (∫ x in ball x₀ r,
        (W1p.value u x - ⨍ y in ball x₀ r, W1p.value u y) ^ 2) ^ (3 / 4 : ℝ) *
        (∫ x in ball x₀ r, ‖W1p.gradient u x‖ ^ 2) ^ (3 / 4 : ℝ) := by
  obtain ⟨hw, hG, _, hgrad, havg⟩ := scalar_to_vec_w1p u; simpa only [havg, sq_abs, hgrad] using
    W1p.setIntegral_ball_sub_setAverage_pow_three_le_coords hr _ hw hG

/-! ### Section 4: 3D Ball Gagliardo--Nirenberg (`2 ≤ q ≤ 6`) and Lin's Multi-Scale $L^3$ Slice -/
/-- **Three-dimensional ball Gagliardo--Nirenberg interpolation (`2 ≤ q ≤ 6`, vector-valued).** -/
theorem W1p.setIntegral_ball_norm_rpow_le_gagliardoNirenberg_coords
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r q : ℝ} (hr : 0 < r) (hq : q ∈ Icc (2 : ℝ) 6)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}
    (u : Fin 3 → W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2)
    (hw : ∀ i : Fin 3, W1p.value (u i) =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ w x i)
    (hG : ∀ i : Fin 3,
      W1p.gradient (u i) =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ WithLp.toLp 2 (G x i)) :
    let a : ℝ := 3 * (1 / 2 - 1 / q); ∫ x in ball x₀ r, ‖w x‖ ^ q ≤
      IncompressibleNavierStokes.ballH1L6Const ^ 3 *
        ((∫ x in ball x₀ r, ‖w x‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (q * (1 - a)) *
        ((∫ x in ball x₀ r, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) ^ (1 / 2 : ℝ) +
          r⁻¹ * (∫ x in ball x₀ r, ‖w x‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (q * a) := by
  dsimp only; set C := IncompressibleNavierStokes.ballH1L6Const; set a : ℝ := 3 * (1 / 2 - 1 / q)
  set I2 : ℝ := ∫ x in ball x₀ r, ‖w x‖ ^ 2
  set IG : ℝ := ∫ x in ball x₀ r, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2
  set I6 : ℝ := ∫ x in ball x₀ r, ‖w x‖ ^ 6; set H : ℝ := IG ^ (1 / 2 : ℝ) + r⁻¹ * I2 ^ (1 / 2 : ℝ)
  have hC1 : (1 : ℝ) ≤ C := one_le_ballH1L6Const
  have hC_pos : 0 < C := IncompressibleNavierStokes.ballH1L6Const_pos
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ sq_nonneg _; have hIG_nn : 0 ≤ IG :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hI6_nn : 0 ≤ I6 := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 6
  have hH_nn : 0 ≤ H := add_nonneg (Real.rpow_nonneg hIG_nn _)
    (mul_nonneg (inv_nonneg.2 hr.le) (Real.rpow_nonneg hI2_nn _))
  have hI6_le : I6 ^ (1 / 3 : ℝ) ≤ C * H ^ 2 := by
    refine (IncompressibleNavierStokes.setIntegral_ball_pow_six_rpow_one_third_le_of_w1p_coords
      hr u hw hG).trans (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
    have h1 : (IG ^ (1 / 2 : ℝ)) ^ 2 = IG := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hIG_nn]; norm_num
    have h1' : (I2 ^ (1 / 2 : ℝ)) ^ 2 = I2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hI2_nn]; norm_num
    have hcross : 0 ≤ IG ^ (1 / 2 : ℝ) * (r⁻¹ * I2 ^ (1 / 2 : ℝ)) := by positivity
    change IG + r⁻¹ ^ 2 * I2 ≤ (IG ^ (1 / 2 : ℝ) + r⁻¹ * I2 ^ (1 / 2 : ℝ)) ^ 2
    nlinarith [h1, show (r⁻¹ * I2 ^ (1 / 2 : ℝ)) ^ 2 = r⁻¹ ^ 2 * I2 by rw [mul_pow, h1'], hcross]
  rcases eq_or_lt_of_le hq.1 with rfl | hq2
  · rw [show a = 0 by norm_num [a],
      integral_congr_ae (Eventually.of_forall fun _ ↦ Real.rpow_ofNat _ 2), sub_zero, mul_one,
      mul_zero, Real.rpow_zero, mul_one, ← Real.rpow_mul hI2_nn,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
    nlinarith [one_le_pow₀ hC1 (n := 3), hI2_nn]
  · rcases eq_or_lt_of_le hq.2 with rfl | hq6
    · rw [show a = 1 by norm_num [a],
        integral_congr_ae (Eventually.of_forall fun _ ↦ Real.rpow_ofNat _ 6), sub_self, mul_zero,
        Real.rpow_zero, mul_one, mul_one]
      have hcube := Real.rpow_le_rpow (Real.rpow_nonneg hI6_nn _) hI6_le
        (by positivity : (0 : ℝ) ≤ 3)
      rw [← Real.rpow_mul hI6_nn, show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one,
        Real.mul_rpow hC_pos.le (sq_nonneg H), Real.rpow_ofNat, ← Real.rpow_natCast H 2,
        ← Real.rpow_mul hH_nn] at hcube
      simpa only [Nat.cast_ofNat, show (2 : ℝ) * 3 = 6 by norm_num] using hcube
    · have hq0 : (0 : ℝ) < q := by linarith
      have hpq : Real.HolderConjugate (4 / (6 - q)) (4 / (q - 2)) :=
        Real.holderConjugate_iff.2 ⟨(one_lt_div (by linarith)).2 (by linarith),
          by field_simp [show (6 - q) ≠ 0 by linarith, show (q - 2) ≠ 0 by linarith]; ring⟩
      have hhold := integral_norm_rpow_le_holder (w := w) q ((6 - q) / 2) (3 * (q - 2) / 2)
        (r₁ := 2) (r₂ := 6) hpq (by linarith) (by ring)
        (by field_simp [show (6 - q) ≠ 0 by linarith]; ring)
        (by field_simp [show (q - 2) ≠ 0 by linarith]; ring)
        (by simpa only [Real.rpow_ofNat] using
          (memLp_vec_of_w1p_coords u hw).integrable_norm_pow two_ne_zero)
        (by simpa only [Real.rpow_ofNat] using
          (IncompressibleNavierStokes.integrableOn_ball_pow_six_of_w1p_coords hr u hw).integrable)
      simp only [Real.rpow_ofNat] at hhold
      have hqa_eq : q * a = 3 * (q - 2) / 2 := by simp only [a]; field_simp [hq0.ne']
      have hq1a_eq : q * (1 - a) = (6 - q) / 2 := by simp only [a]; field_simp [hq0.ne']; ring
      have hexp1 : (1 : ℝ) / (4 / (6 - q)) = (1 / 2) * (q * (1 - a)) := by
        rw [hq1a_eq]; field_simp; norm_num
      have hexp2 : (1 : ℝ) / (4 / (q - 2)) = (1 / 3) * (q * a / 2) := by
        rw [hqa_eq]; field_simp; norm_num
      have hI6_pow : I6 ^ ((1 : ℝ) / (4 / (q - 2))) ≤ C ^ 3 * H ^ (q * a) := by
        rw [hexp2, Real.rpow_mul hI6_nn]
        have hstep := Real.rpow_le_rpow (Real.rpow_nonneg hI6_nn _) hI6_le
          (by rw [hqa_eq]; linarith : 0 ≤ q * a / 2)
        rw [Real.mul_rpow hC_pos.le (sq_nonneg H), ← Real.rpow_natCast H 2, ← Real.rpow_mul hH_nn,
          Nat.cast_ofNat, show (2 : ℝ) * (q * a / 2) = q * a by ring] at hstep
        refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hH_nn _))
        rw [← Real.rpow_natCast C 3]
        exact Real.rpow_le_rpow_of_exponent_le hC1 (by rw [hqa_eq]; linarith)
      refine hhold.trans ((mul_le_mul_of_nonneg_left hI6_pow
        (Real.rpow_nonneg hI2_nn _)).trans_eq ?_)
      rw [← Real.rpow_mul hI2_nn, ← hexp1]; ring

/-- **Three-dimensional ball Gagliardo--Nirenberg interpolation (`2 ≤ q ≤ 6`, scalar).** -/
theorem W1p.setIntegral_ball_abs_rpow_le_gagliardoNirenberg
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r q : ℝ} (hr : 0 < r) (hq : q ∈ Icc (2 : ℝ) 6)
    (u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2) :
    let a : ℝ := 3 * (1 / 2 - 1 / q); ∫ x in ball x₀ r, |W1p.value u x| ^ q ≤
      IncompressibleNavierStokes.ballH1L6Const ^ 3 *
        ((∫ x in ball x₀ r, (W1p.value u x) ^ 2) ^ (1 / 2 : ℝ)) ^ (q * (1 - a)) *
        ((∫ x in ball x₀ r, ‖W1p.gradient u x‖ ^ 2) ^ (1 / 2 : ℝ) +
          r⁻¹ * (∫ x in ball x₀ r, (W1p.value u x) ^ 2) ^ (1 / 2 : ℝ)) ^ (q * a) := by
  obtain ⟨hw, hG, hnorm, hgrad, _⟩ := scalar_to_vec_w1p u; simpa only [hnorm, sq_abs, hgrad] using
    W1p.setIntegral_ball_norm_rpow_le_gagliardoNirenberg_coords hr hq _ hw hG

/-- **Lin's multi-scale $L^3$ ball slice inequality (vector-valued).** -/
theorem W1p.setIntegral_ball_norm_pow_three_le_of_le_coords
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}
    (u : Fin 3 → W1p volume ⟨ball x₀ ρ, isOpen_ball⟩ 2)
    (hw : ∀ i : Fin 3, W1p.value (u i) =ᵐ[volume.restrict (ball x₀ ρ)] fun x ↦ w x i)
    (hG : ∀ i : Fin 3,
      W1p.gradient (u i) =ᵐ[volume.restrict (ball x₀ ρ)] fun x ↦ WithLp.toLp 2 (G x i)) :
    ∫ x in ball x₀ r, ‖w x‖ ^ 3 ≤ (4 * ballH1PoincareL6Const ^ (3 / 4 : ℝ)) *
      ((r / ρ) ^ 3 * (∫ x in ball x₀ ρ, ‖w x‖ ^ 3) + (∫ x in ball x₀ ρ, ‖w x‖ ^ 2) ^ (3 / 4 : ℝ) *
        (∫ x in ball x₀ ρ, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) ^ (3 / 4 : ℝ)) := by
  have hρ : 0 < ρ := hr.trans_le hrρ; have hsub : ball x₀ r ⊆ ball x₀ ρ := ball_subset_ball hrρ
  have : IsFiniteMeasure (volume.restrict (ball x₀ ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set m := ⨍ y in ball x₀ ρ, w y; have hw2 := memLp_vec_of_w1p_coords u hw
  have hw3_ρ : IntegrableOn (fun x ↦ ‖w x‖ ^ 3) (ball x₀ ρ) volume := by
    simpa only [Real.rpow_ofNat] using
      IncompressibleNavierStokes.integrableOn_ball_norm_rpow_of_w1p_coords hρ
        (show (3 : ℝ) ∈ Icc 2 6 by norm_num) u hw
  have hosc3_ρ : IntegrableOn (fun x ↦ ‖w x - m‖ ^ 3) (ball x₀ ρ) volume := by
    simpa only [Real.rpow_ofNat] using
      IncompressibleNavierStokes.integrableOn_ball_norm_rpow_of_w1p_coords hρ
        (show (3 : ℝ) ∈ Icc 2 6 by norm_num) (fun i ↦ u i - W1p.const (m i))
        (value_sub_const_coords_ae u hw m)
  have hsplit : ∫ x in ball x₀ r, ‖w x‖ ^ 3 ≤
      4 * (∫ x in ball x₀ r, ‖w x - m‖ ^ 3) + 4 * (volume.real (ball x₀ r) * ‖m‖ ^ 3) := by
    have hmono : ∫ x in ball x₀ r, ‖w x‖ ^ 3 ≤
        ∫ x in ball x₀ r, (4 * ‖w x - m‖ ^ 3 + 4 * ‖m‖ ^ 3) :=
      integral_mono (hw3_ρ.mono_set hsub)
        (((hosc3_ρ.mono_set hsub).const_mul 4).add (integrable_const (4 * ‖m‖ ^ 3))) fun x ↦ by
        have h3 := pow_le_pow_left₀ (norm_nonneg _)
          (by simpa [sub_add_cancel] using norm_add_le (w x - m) m : ‖w x‖ ≤ ‖w x - m‖ + ‖m‖) 3
        nlinarith [h3, norm_nonneg (w x - m), norm_nonneg m, sq_nonneg (‖w x - m‖ - ‖m‖)]
    rw [integral_add ((hosc3_ρ.mono_set hsub).const_mul 4) (integrable_const _),
      integral_const_mul, setIntegral_const, smul_eq_mul] at hmono; linarith
  have havg_bound : volume.real (ball x₀ r) * ‖m‖ ^ 3 ≤
      (r / ρ) ^ 3 * ∫ x in ball x₀ ρ, ‖w x‖ ^ 3 := by
    have hvol_pos : 0 < volume.real (ball x₀ ρ) :=
      ENNReal.toReal_pos (measure_ball_pos volume x₀ hρ).ne' measure_ball_lt_top.ne
    have hvol1_pos : 0 < volume.real (ball (0 : Vec3) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    have hm_le : ‖m‖ ≤ (volume.real (ball x₀ ρ))⁻¹ * ∫ y in ball x₀ ρ, ‖w y‖ := by
      rw [show m = (volume.real (ball x₀ ρ))⁻¹ • ∫ y in ball x₀ ρ, w y from setAverage_eq _ _ _,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvol_pos.le)]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.2 hvol_pos.le)
    have hholder := (IncompressibleNavierStokes.setIntegral_ball_norm_le_rpow hρ
      (by norm_num : (1 : ℝ) ≤ 3) hw2.aestronglyMeasurable
      (by simpa only [Real.rpow_ofNat] using hw3_ρ)).2
    simp only [Real.rpow_ofNat] at hholder; have h3_nn : 0 ≤ ∫ y in ball x₀ ρ, ‖w y‖ ^ 3 :=
      integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
    have hm3 : ‖m‖ ^ 3 ≤ (volume.real (ball x₀ ρ))⁻¹ * ∫ y in ball x₀ ρ, ‖w y‖ ^ 3 := by
      refine (pow_le_pow_left₀ (norm_nonneg m)
        (hm_le.trans (mul_le_mul_of_nonneg_left hholder (inv_nonneg.2 hvol_pos.le))) 3).trans_eq ?_
      rw [mul_pow, mul_pow, show (volume.real (ball x₀ ρ) ^ (1 - 1 / 3 : ℝ)) ^ 3 =
          volume.real (ball x₀ ρ) ^ 2 by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hvol_pos.le]; norm_num,
        show ((∫ y in ball x₀ ρ, ‖w y‖ ^ 3) ^ (1 / 3 : ℝ)) ^ 3 = ∫ y in ball x₀ ρ, ‖w y‖ ^ 3 by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul h3_nn]; norm_num]; field_simp [hvol_pos.ne']
    refine (mul_le_mul_of_nonneg_left hm3 measureReal_nonneg).trans_eq ?_
    rw [← mul_assoc, show volume.real (ball x₀ r) * (volume.real (ball x₀ ρ))⁻¹ = (r / ρ) ^ 3 by
      rw [Measure.addHaar_real_ball_of_pos volume x₀ hr,
        Measure.addHaar_real_ball_of_pos volume x₀ hρ, finrank_euclideanSpace_fin]
      field_simp [hρ.ne', hvol1_pos.ne']]
  have hosc_bound : ∫ x in ball x₀ r, ‖w x - m‖ ^ 3 ≤
      ballH1PoincareL6Const ^ (3 / 4 : ℝ) * ((∫ x in ball x₀ ρ, ‖w x‖ ^ 2) ^ (3 / 4 : ℝ) *
        (∫ x in ball x₀ ρ, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) ^ (3 / 4 : ℝ)) := by
    refine (setIntegral_mono_set hosc3_ρ
      (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3) hsub.eventuallySubset).trans <|
      (W1p.setIntegral_ball_sub_setAverage_pow_three_le_coords hρ u hw hG).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _)
        (setIntegral_sub_setAverage_norm_sq_le hw2) (by positivity))
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _))
      (Real.rpow_nonneg ballH1PoincareL6Const_pos.le _)
  have hC_ge1 : (1 : ℝ) ≤ ballH1PoincareL6Const ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow one_le_ballH1PoincareL6Const (by positivity)
  have hterm1_nn : 0 ≤ (r / ρ) ^ 3 * ∫ x in ball x₀ ρ, ‖w x‖ ^ 3 :=
    mul_nonneg (pow_nonneg (div_nonneg hr.le hρ.le) 3)
      (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3)
  nlinarith [hsplit, havg_bound, hosc_bound, hC_ge1, hterm1_nn]

/-- **Lin's multi-scale $L^3$ ball slice inequality (scalar).** -/
theorem W1p.setIntegral_ball_abs_pow_three_le_of_le
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    (u : W1p volume ⟨ball x₀ ρ, isOpen_ball⟩ 2) :
    ∫ x in ball x₀ r, |W1p.value u x| ^ 3 ≤ (4 * ballH1PoincareL6Const ^ (3 / 4 : ℝ)) *
      ((r / ρ) ^ 3 * (∫ x in ball x₀ ρ, |W1p.value u x| ^ 3) +
        (∫ x in ball x₀ ρ, (W1p.value u x) ^ 2) ^ (3 / 4 : ℝ) *
          (∫ x in ball x₀ ρ, ‖W1p.gradient u x‖ ^ 2) ^ (3 / 4 : ℝ)) := by
  obtain ⟨hw, hG, hnorm, hgrad, _⟩ := scalar_to_vec_w1p u; simpa only [hnorm, sq_abs, hgrad] using
    W1p.setIntegral_ball_norm_pow_three_le_of_le_coords hr hrρ _ hw hG

/-! ### Section 5: Positive Non-Vacuity and Negative Sharpness Witnesses -/
/-- **Positive non-vacuity witness for the 3D ball $W^{1,1} \to L^{3/2}$ Poincaré--Sobolev
inequality.** The coordinate functional $x \mapsto x_0$ on $B_1(0) \subset \mathbb{R}^3$ has
strictly positive $L^{3/2}$-oscillation and $L^1$ gradient norm. -/
theorem W1p.exists_ball_w11_pos_oscillation_and_gradient :
    ∃ u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin 3)) 1, isOpen_ball⟩ 1,
      0 < ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          |W1p.value u x - ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, W1p.value u y| ^
            (3 / 2 : ℝ) ∧
        0 < ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖W1p.gradient u x‖ := by
  let ℓ : StrongDual ℝ Vec3 := EuclideanSpace.proj 0
  obtain ⟨u, hu_val', hu_grad'⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (Omega := Ball3 0 1) (p := 1) isBounded_ball ℓ
  have hu_val : (W1p.value u : Vec3 → ℝ) =ᵐ[volume.restrict (ball 0 1)] ℓ := hu_val'
  have hu_grad : (W1p.gradient u : Vec3 → Vec3) =ᵐ[volume.restrict (ball 0 1)]
      fun _ ↦ (InnerProductSpace.toDual ℝ _).symm ℓ := hu_grad'
  refine ⟨u, ?_, ?_⟩
  · have havg0 : ⨍ y in ball (0 : Vec3) 1, W1p.value u y = 0 := by
      rw [average_congr hu_val, setAverage_eq]
      have hinv := integral_neg_eq_self ((ball (0 : Vec3) 1).indicator ℓ) volume
      rw [show (fun y ↦ (ball (0 : Vec3) 1).indicator ℓ (-y)) =
          fun y ↦ -((ball (0 : Vec3) 1).indicator ℓ y) by
        ext y; by_cases hy : y ∈ ball (0 : Vec3) 1
        · simp [hy, show -y ∈ ball (0 : Vec3) 1 by simpa [mem_ball, dist_zero_right] using hy]
        · simp [hy, show -y ∉ ball (0 : Vec3) 1 by simpa [mem_ball, dist_zero_right] using hy],
        integral_neg, integral_indicator measurableSet_ball] at hinv
      rw [show ∫ y in ball (0 : Vec3) 1, ℓ y = 0 by linarith, smul_zero]
    rw [havg0, show ∫ x in ball (0 : Vec3) 1, |W1p.value u x - 0| ^ (3 / 2 : ℝ) =
        ∫ x in ball (0 : Vec3) 1, |x 0| ^ (3 / 2 : ℝ) from
      integral_congr_ae (hu_val.mono fun x hx ↦ by
        change |W1p.value u x - 0| ^ (3 / 2 : ℝ) = |x 0| ^ (3 / 2 : ℝ); rw [sub_zero, hx]; rfl)]
    have hcont : Continuous (fun x : Vec3 ↦ |x 0| ^ (3 / 2 : ℝ)) :=
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.abs).rpow_const fun _ ↦ Or.inr (by norm_num)
    have hint : IntegrableOn (fun x : Vec3 ↦ |x 0| ^ (3 / 2 : ℝ)) (ball 0 1) volume :=
      (hcont.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Vec3) 1)).mono_set ball_subset_closedBall
    let x₁ : Vec3 := PiLp.single 2 (0 : Fin 3) (1 / 2 : ℝ)
    have hx₁ : x₁ ∈ ball (0 : Vec3) 1 := by
      rw [mem_ball, dist_zero_right, PiLp.norm_single]; norm_num
    have hx₁_pos : 0 < |x₁ 0| ^ (3 / 2 : ℝ) := by
      rw [show x₁ 0 = (1 / 2 : ℝ) by simp [x₁]]; positivity
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint).2 <|
      (IsOpen.measure_pos volume (isOpen_ball.inter (isOpen_lt continuous_const hcont))
        ⟨x₁, hx₁, hx₁_pos⟩).trans_le (measure_mono fun _ hx ↦
          ⟨by simp [Function.mem_support, hx.2.ne'], hx.1⟩)
  · have hdual_ne : (InnerProductSpace.toDual ℝ Vec3).symm ℓ ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (InnerProductSpace.toDual ℝ Vec3) h0
      simp only [LinearIsometryEquiv.apply_symm_apply, map_zero] at h1
      have h_zero : ℓ (EuclideanSpace.single 0 1) = 0 := by simp [h1]
      have h_one : ℓ (EuclideanSpace.single 0 1) = 1 := by simp [ℓ]
      linarith [h_zero, h_one]
    rw [integral_congr_ae (hu_grad.mono fun _ hx ↦ congrArg norm hx),
      setIntegral_const, smul_eq_mul]
    exact mul_pos
      (ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne)
      (norm_pos_iff.2 hdual_ne)

/-- **Negative sharpness witness: mean subtraction is necessary.** On $B_1(0) \subset \mathbb{R}^3$,
the constant function $u \equiv 1$ has vanishing weak gradient and positive $L^{3/2}$ norm. -/
theorem W1p.not_exists_ball_w11_l32_without_mean :
    ¬ ∃ C : ℝ, ∀ u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin 3)) 1, isOpen_ball⟩ 1,
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, |W1p.value u x| ^ (3 / 2 : ℝ)) ^
          (2 / 3 : ℝ) ≤ C * ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖W1p.gradient u x‖ := by
  have : IsFiniteMeasure (volume.restrict (Ball3 0 1 : Set Vec3)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  rintro ⟨C, hC⟩; set u : W1p volume (Ball3 0 1) 1 := W1p.const 1; have hu := hC u
  have hgrad : ∫ x in ball (0 : Vec3) 1, ‖W1p.gradient u x‖ = 0 := by
    rw [W1p.gradient_const]; refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero Vec3 1 (volume.restrict (Ball3 0 1 : Set Vec3))] with x hx
    change ‖(0 : Lp _ 1 _) x‖ = 0; rw [hx, Pi.zero_apply, norm_zero]
  have hval : ∫ x in ball (0 : Vec3) 1, |W1p.value u x| ^ (3 / 2 : ℝ) =
      volume.real (ball (0 : Vec3) 1) := by
    have hae : ∀ᵐ x ∂volume.restrict (ball (0 : Vec3) 1), W1p.value u x = 1 := by
      rw [W1p.value_const]; exact Lp.coeFn_const 1 (volume.restrict (Ball3 0 1 : Set Vec3)) 1
    rw [show ∫ x in ball (0 : Vec3) 1, |W1p.value u x| ^ (3 / 2 : ℝ) =
        ∫ _ in ball (0 : Vec3) 1, (1 : ℝ) from
      integral_congr_ae (hae.mono fun x hx ↦ by
        change |W1p.value u x| ^ (3 / 2 : ℝ) = 1; rw [hx, abs_one, Real.one_rpow]),
      setIntegral_const, smul_eq_mul, mul_one]
  rw [hgrad, mul_zero, hval] at hu; have hvol : 0 < volume.real (ball (0 : Vec3) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  linarith [Real.rpow_pos_of_pos hvol (2 / 3 : ℝ)]
end TauCeti
end
