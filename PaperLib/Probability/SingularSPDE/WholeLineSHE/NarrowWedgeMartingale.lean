module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildToMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshFubini
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift

/-!
# From Narrow-Wedge Mild Itô–Walsh SHE Solutions to Martingale Solutions

Establishes the theorem under standard Lean axioms
`IsNarrowWedgeMildSheSolution.toMartingaleSolution`: every
narrow-wedge ($\delta_0$) mild Itô–Walsh solution of the 1D multiplicative stochastic heat equation
satisfies `IsNarrowWedgeSheMartingaleSolution` (including the $L^2$ Dirac initial trace as
$t \downarrow 0^+$ and positive-time linear and quadratic martingales on $[\varepsilon, T]$).
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal ContDiff

namespace ProbabilityTheory

/-! ### 4. Narrow-Wedge Mild-to-Martingale Theorem -/

section NarrowWedgeMildToMartingale

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private noncomputable def narrowWedgePairedKernel {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (r : Ioc (0 : ℝ) T) (ψ : ℝ → ℝ)
    (z : ℝ × ℝ) (om : Ω) : ℝ :=
  if hz : 0 < z.1 ∧ z.1 < r.val then
    lam * lineHeatPropagator α (r.val -
        z.1) ψ z.2 * Z om ⟨z.1, hz.1, hz.2.le.trans r.property.2⟩ z.2
  else 0

private noncomputable def narrowWedgeTestIntegrand (T lam ε : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (φ : ℝ → ℝ) (z : ℝ × ℝ) (om : Ω) : ℝ :=
  if hz : ε < z.1 ∧ z.1 ≤ T then
    if hpos : 0 < z.1 then lam * φ z.2 * Z om ⟨z.1, hpos, hz.2⟩ z.2 else 0
  else 0

/-- Spatial Walsh Fubini for a narrow-wedge mild SHE solution paired against
$\psi \in C_c(\mathbb{R})$. -/
private lemma narrowWedge_spatial_pairing_ae {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    (hα : 0 < α) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z)
    (r : Ioc (0 : ℝ) T) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    IsLinePredictableWalshIntegrand μ ℱ T (narrowWedgePairedKernel α lam Z r ψ) ∧
      (fun om ↦ lineSpatialPairing (Z om r) ψ - lineSpatialPairing (lineHeatKernel α r.val) ψ) =ᵐ[μ]
        J (narrowWedgePairedKernel α lam Z r ψ) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨R, _, hzero⟩ := exists_support_radius hsupp
  let σ : Measure ℝ := volume.restrict (Icc (-R) R)
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hpred_x : ∀ x : ℝ,
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z r x) :=
    fun x ↦ (hZ.mild_eq r x).1
  have hcont_x := continuous_lineNarrowWedgeMildIntegrand_toLp (lam := lam) hα hZ.measurable
    hZ.growth r hpred_x
  let H : ℝ → ℝ × ℝ → Ω → ℝ := fun x z om ↦ ψ x * lineNarrowWedgeMildIntegrand α lam Z r x z om
  let G : ℝ → Ω → ℝ := fun x om ↦ ψ x * (Z om r x - lineHeatKernel α r.val x)
  have hH_pred : ∀ x : ℝ, IsLinePredictableWalshIntegrand μ ℱ T (H x) := fun x ↦
    (hpred_x x).smul (ψ x)
  have hH_meas : AEStronglyMeasurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ H p.1 p.2.1 p.2.2)
      (σ.prod (posHalfLineSpaceTimeMeasure.prod μ)) := by
    let clampPos : ℝ → Ioc (0 : ℝ) T := fun s ↦
      if hs : s ∈ Ioc (0 : ℝ) T then ⟨s, hs⟩ else r
    have hclamp_m : Measurable clampPos := by
      refine (MeasurableEmbedding.subtypeVal measurableSet_Ioc).measurable_comp_iff.mp ?_
      have heq : (Subtype.val ∘ clampPos) = fun s ↦ if s ∈ Ioc (0 : ℝ) T then s else r.val := by
        ext s; dsimp only [Function.comp_apply, clampPos]; split_ifs <;> rfl
      rw [heq]; exact measurable_id.ite measurableSet_Ioc measurable_const
    have hset : MeasurableSet {p : ℝ × ((ℝ × ℝ) × Ω) | 0 < p.2.1.1 ∧ p.2.1.1 < r.val} :=
      (measurableSet_lt measurable_const (measurable_fst.comp (measurable_fst.comp measurable_snd)))
        |>.inter (measurableSet_lt (measurable_fst.comp (measurable_fst.comp measurable_snd))
          measurable_const)
    have hK : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦
        lineHeatKernel α (r.val - p.2.1.1) (p.1 - p.2.1.2)) :=
      (measurable_lineHeatKernel α).comp
        ((measurable_const.sub (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_fst.sub (measurable_snd.comp (measurable_fst.comp measurable_snd))))
    have hZm : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ Z p.2.2 (clampPos p.2.1.1) p.2.1.2) :=
      (measurable_eval_Ioc_path hZ.measurable).comp
        (((hclamp_m.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd))
    have heq : (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ H p.1 p.2.1 p.2.2) = fun p ↦
        if 0 < p.2.1.1 ∧ p.2.1.1 < r.val then
          ψ p.1 * (lam * lineHeatKernel α (r.val - p.2.1.1) (p.1 - p.2.1.2) *
            Z p.2.2 (clampPos p.2.1.1) p.2.1.2) else 0 := by
      ext p; dsimp only [H]; rw [lineNarrowWedgeMildIntegrand_def]
      by_cases h : 0 < p.2.1.1 ∧ p.2.1.1 < r.val
      · rw [dite_eq_left h, ite_eq_left h]
        have hcl : clampPos p.2.1.1 = ⟨p.2.1.1, h.1, h.2.le.trans r.property.2⟩ := by
          dsimp only [clampPos]; exact dite_eq_left ⟨h.1, h.2.le.trans r.property.2⟩
        rw [hcl]
      · rw [dite_eq_right h, ite_eq_right h, mul_zero]
    rw [heq]
    exact (((hψ.measurable.comp measurable_fst).mul ((measurable_const.mul hK).mul hZm)).ite
      hset measurable_const).aestronglyMeasurable
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (σ.prod μ) := by
    have hZ_m : Measurable (fun p : ℝ × Ω ↦ Z p.2 r p.1) :=
      (measurable_eval_Ioc_path hZ.measurable).comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hK_m : Measurable (fun x : ℝ ↦ lineHeatKernel α r.val x) :=
      (measurable_lineHeatKernel α).comp (measurable_const.prodMk measurable_id)
    exact ((hψ.measurable.comp measurable_fst).mul
      (hZ_m.sub (hK_m.comp measurable_fst))).aestronglyMeasurable
  have hG_eq : ∀ x : ℝ, G x =ᵐ[μ] J (H x) := fun x ↦ by
    obtain ⟨hpx, heqx⟩ := hZ.mild_eq r x
    filter_upwards [heqx, hJ.map_smul (ψ x) _ hpx] with om h1 h2
    dsimp only [G, H]; rw [h1, add_sub_cancel_left]; exact h2.symm
  have hφ_cont : Continuous (fun x : ℝ ↦
      (⟨(hH_pred x).memLp.toLp (Function.uncurry (H x)), (hH_pred x).choose_spec⟩ :
        lineWalshPredictableSubspace μ ℱ T)) := by
    have heq : (fun x : ℝ ↦
        (⟨(hH_pred x).memLp.toLp (Function.uncurry (H x)), (hH_pred x).choose_spec⟩ :
          lineWalshPredictableSubspace μ ℱ T)) =
        fun x ↦ ψ x • (⟨(hpred_x x).memLp.toLp
          (Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z r x)),
          (hpred_x x).choose_spec⟩ : lineWalshPredictableSubspace μ ℱ T) := by
      ext1 x; apply Subtype.ext; apply Lp.ext
      filter_upwards [(hH_pred x).memLp.coeFn_toLp,
        Lp.coeFn_smul (ψ x) ((hpred_x x).memLp.toLp _),
        (hpred_x x).memLp.coeFn_toLp] with p h1 h2 h3
      rw [h1, Submodule.coe_smul, h2, Pi.smul_apply, smul_eq_mul, h3]; rfl
    rw [heq]; exact hψ.smul hcont_x
  have hφ_int : Integrable (fun x : ℝ ↦
      (⟨(hH_pred x).memLp.toLp (Function.uncurry (H x)), (hH_pred x).choose_spec⟩ :
        lineWalshPredictableSubspace μ ℱ T)) σ :=
    hφ_cont.integrableOn_Icc
  obtain ⟨hint_pred, hint_ae⟩ := walsh_fubini_ae hJ hH_pred hH_meas hG_meas hG_eq hφ_int
  have hkern_ae : Function.uncurry (fun z om ↦ ∫ x, H x z om ∂σ) =ᵐ[
      posHalfLineSpaceTimeMeasure.prod μ]
      Function.uncurry (narrowWedgePairedKernel α lam Z r ψ) := by
    filter_upwards with p
    dsimp only [Function.uncurry, H, narrowWedgePairedKernel]
    by_cases h1 : 0 < p.1.1 ∧ p.1.1 < r.val
    · rw [dite_eq_left h1]
      have hcongr : (fun x : ℝ ↦ ψ x * lineNarrowWedgeMildIntegrand α lam Z r x p.1 p.2) = fun x ↦
          (lam * Z p.2 ⟨p.1.1, h1.1, h1.2.le.trans r.property.2⟩ p.1.2) *
            (lineHeatKernel α (r.val - p.1.1) (p.1.2 - x) * ψ x) := by
        ext x; rw [lineNarrowWedgeMildIntegrand_def, dite_eq_left h1,
          show lineHeatKernel α (r.val - p.1.1) (x - p.1.2) =
            lineHeatKernel α (r.val - p.1.1) (p.1.2 - x) by rw [← lineHeatKernel_neg, neg_sub]]
        ring
      rw [hcongr, MeasureTheory.integral_const_mul]
      have hind : ∫ x in Icc (-R) R, lineHeatKernel α (r.val - p.1.1) (p.1.2 - x) * ψ x =
          ∫ x : ℝ, lineHeatKernel α (r.val - p.1.1) (p.1.2 - x) * ψ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [hzero x (lt_of_not_ge fun h ↦ hx (abs_le.mp h)), mul_zero]
      rw [hind, ← lineHeatPropagator_def]; ring
    · rw [dite_eq_right h1]
      simp_rw [lineNarrowWedgeMildIntegrand_def, dite_eq_right h1, mul_zero]
      exact integral_zero _ _
  have hpred_out : IsLinePredictableWalshIntegrand μ ℱ T (narrowWedgePairedKernel α lam Z r ψ) :=
    hint_pred.congr_ae hkern_ae
  refine ⟨hpred_out, ?_⟩
  have hJ_congr := hJ.ae_eq_of_ae_eq hint_pred hpred_out hkern_ae
  filter_upwards [hint_ae, hJ_congr] with om h1 h2
  have hG_om : (∫ x, G x om ∂σ) =
      lineSpatialPairing (Z om r) ψ - lineSpatialPairing (lineHeatKernel α r.val) ψ := by
    dsimp only [G, σ]
    have hfull : (∫ x in Icc (-R) R, ψ x * (Z om r x - lineHeatKernel α r.val x)) =
        ∫ x : ℝ, (Z om r x * ψ x - lineHeatKernel α r.val x * ψ x) := by
      have heq : (fun x : ℝ ↦ ψ x * (Z om r x - lineHeatKernel α r.val x)) =
          fun x ↦ Z om r x * ψ x - lineHeatKernel α r.val x * ψ x := funext fun x ↦ by ring
      rw [heq]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hzero x (lt_of_not_ge fun h ↦ hx (abs_le.mp h)), mul_zero, mul_zero, sub_self]
    have hiZ : Integrable (fun x : ℝ ↦ Z om r x * ψ x) :=
      ((Z om r).continuous.mul hψ).integrable_of_hasCompactSupport hsupp.mul_left
    have hK_c : Continuous (fun x : ℝ ↦ lineHeatKernel α r.val x) :=
      (by fun_prop : Continuous fun x : ℝ ↦ (2 * Real.pi * α * r.val) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(x ^ 2) / (2 * α * r.val))).congr fun x ↦
        (lineHeatKernel_of_pos hα r.property.1 x).symm
    have hiK : Integrable (fun x : ℝ ↦ lineHeatKernel α r.val x * ψ x) :=
      (hK_c.mul hψ).integrable_of_hasCompactSupport hsupp.mul_left
    rw [hfull, integral_sub hiZ hiK, ← lineSpatialPairing_def, ← lineSpatialPairing_def]
  exact hG_om.symm.trans (h1.trans h2)

/-- $L^2$ Dirac initial trace for a narrow-wedge mild SHE solution as $t \downarrow 0^+$. -/
private lemma narrowWedge_init_trace {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    (hα : 0 < α) (hT : 0 < T) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun t : ℝ ↦ if ht : t ∈ Ioc (0 : ℝ) T then
        ∫ om, (lineSpatialPairing (Z om ⟨t, ht⟩) φ - φ 0) ^ 2 ∂μ else 0)
      (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  rcases hZ.growth with ⟨M_Z, hMZ, hbd⟩
  obtain ⟨M₀, hM₀⟩ := hφ.bounded_above_of_compact_support hsupp
  let M_φ : ℝ := max M₀ 0
  have hMφ : ∀ x, |φ x| ≤ M_φ := fun x ↦
    (by simpa [Real.norm_eq_abs] using hM₀ x : |φ x| ≤ M₀).trans (le_max_left _ _)
  have hMφ_nn : 0 ≤ M_φ := le_max_right _ _
  let C_tr : ℝ := 2 * lam ^ 2 * M_φ ^ 2 * M_Z / √(Real.pi * α)
  have hlim_rhs : Tendsto (fun t : ℝ ↦
      2 * (lineSpatialPairing (lineHeatKernel α t) φ - φ 0) ^ 2 + C_tr * √t)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 2 * (lineSpatialPairing (lineHeatKernel α t) φ - φ 0) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have h0 := (tendsto_lineHeatKernel_pairing_zero hα hφ hsupp).sub
        (tendsto_const_nhds (x := φ 0))
      simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
        (h0.pow 2).const_mul 2
    have h2 : Tendsto (fun t : ℝ ↦ C_tr * √t) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ C_tr * √t) := by fun_prop
      simpa only [Real.sqrt_zero, mul_zero] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun t ↦ by
    split_ifs <;> [exact integral_nonneg fun _ ↦ sq_nonneg _; exact le_rfl]) ?_ hlim_rhs
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hT)] with t
    (ht_pos : 0 < t) (ht_lt : t < T)
  have ht : t ∈ Ioc (0 : ℝ) T := ⟨ht_pos, ht_lt.le⟩
  rw [dite_eq_left ht]
  obtain ⟨hp, heq⟩ := narrowWedge_spatial_pairing_ae hα hJ hZ ⟨t, ht⟩ hφ hsupp
  have hcongr : ∫ om, (lineSpatialPairing (Z om ⟨t, ht⟩) φ - φ 0) ^ 2 ∂μ =
      ∫ om, ((lineSpatialPairing (lineHeatKernel α t) φ - φ 0) +
        J (narrowWedgePairedKernel α lam Z ⟨t, ht⟩ φ) om) ^ 2 ∂μ := by
    refine integral_congr_ae (heq.mono fun om hom ↦ ?_)
    dsimp only at hom ⊢; rw [show lineSpatialPairing (Z om ⟨t, ht⟩) φ - φ 0 =
      (lineSpatialPairing (lineHeatKernel α t) φ - φ 0) +
        (lineSpatialPairing (Z om ⟨t, ht⟩) φ - lineSpatialPairing (lineHeatKernel α t) φ) by ring,
      hom]
  rw [hcongr]
  have hJlp : MemLp (J (narrowWedgePairedKernel α lam Z ⟨t, ht⟩ φ)) 2 μ := (hJ.isometry _ hp).1
  have hsplit : ∫ om, ((lineSpatialPairing (lineHeatKernel α t) φ - φ 0) +
        J (narrowWedgePairedKernel α lam Z ⟨t, ht⟩ φ) om) ^ 2 ∂μ ≤
      2 * (lineSpatialPairing (lineHeatKernel α t) φ - φ 0) ^ 2 +
        2 * ∫ om, (J (narrowWedgePairedKernel α lam Z ⟨t, ht⟩ φ) om) ^ 2 ∂μ := by
    have hpt : ∀ om, ((lineSpatialPairing (lineHeatKernel α t) φ - φ 0) +
          J (narrowWedgePairedKernel α lam Z ⟨t, ht⟩ φ) om) ^ 2 ≤
        2 * (lineSpatialPairing (lineHeatKernel α t) φ - φ 0) ^ 2 +
          2 * (J (narrowWedgePairedKernel α lam Z ⟨t, ht⟩ φ) om) ^ 2 := fun om ↦ by
      nlinarith [sq_nonneg ((lineSpatialPairing (lineHeatKernel α t) φ - φ 0) -
        J (narrowWedgePairedKernel α lam Z ⟨t, ht⟩ φ) om)]
    have hiL : Integrable (fun om ↦ ((lineSpatialPairing (lineHeatKernel α t) φ - φ 0) +
        J (narrowWedgePairedKernel α lam Z ⟨t, ht⟩ φ) om) ^ 2) μ :=
      ((memLp_const _).add hJlp).integrable_sq
    have hiR : Integrable (fun om ↦ 2 * (lineSpatialPairing (lineHeatKernel α t) φ - φ 0) ^ 2 +
        2 * (J (narrowWedgePairedKernel α lam Z ⟨t, ht⟩ φ) om) ^ 2) μ :=
      (integrable_const _).add (hJlp.integrable_sq.const_mul 2)
    have hmono := integral_mono hiL hiR hpt
    rw [integral_add (integrable_const _) (hJlp.integrable_sq.const_mul 2), integral_const,
      probReal_univ, one_smul, integral_const_mul] at hmono
    exact hmono
  refine hsplit.trans (add_le_add le_rfl ?_)
  have hiso := (hJ.isometry _ hp).2.2
  rw [hiso, integral_prod (fun zom : (ℝ × ℝ) × Ω ↦
    narrowWedgePairedKernel α lam Z ⟨t, ht⟩ φ zom.1 zom.2 ^ 2) hp.memLp.integrable_sq]
  have hinner : ∀ z : ℝ × ℝ, ∫ om, narrowWedgePairedKernel α lam Z ⟨t, ht⟩ φ z om ^ 2 ∂μ ≤
      if 0 < z.1 ∧ z.1 < t then
        lam ^ 2 * M_φ ^ 2 * M_Z * lineHeatKernel α z.1 z.2 ^ 2
      else 0 := fun z ↦ by
    by_cases hz : 0 < z.1 ∧ z.1 < t
    · have hfn : (fun om ↦ narrowWedgePairedKernel α lam Z ⟨t, ht⟩ φ z om ^ 2) =
          fun om ↦ (lam ^ 2 * lineHeatPropagator α (t - z.1) φ z.2 ^ 2) *
            (Z om ⟨z.1, hz.1, hz.2.le.trans ht.2⟩ z.2) ^ 2 := funext fun om ↦ by
        dsimp only [narrowWedgePairedKernel]; rw [dite_eq_left hz]; ring
      rw [hfn, ite_eq_left hz, integral_const_mul]
      have hP2 : lineHeatPropagator α (t - z.1) φ z.2 ^ 2 ≤ M_φ ^ 2 := by
        rw [← sq_abs (lineHeatPropagator α (t - z.1) φ z.2)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_lineHeatPropagator_le_const hα (sub_pos.mpr hz.2) hφ hMφ z.2) 2
      calc lam ^ 2 * lineHeatPropagator α (t - z.1) φ z.2 ^ 2 *
            ∫ om, (Z om ⟨z.1, hz.1, hz.2.le.trans ht.2⟩ z.2) ^ 2 ∂μ
          ≤ lam ^ 2 * M_φ ^ 2 * (M_Z * lineHeatKernel α z.1 z.2 ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hP2 (sq_nonneg _))
              (hbd ⟨z.1, hz.1, hz.2.le.trans ht.2⟩ z.2).2 (integral_nonneg fun _ ↦ sq_nonneg _)
              (by positivity)
        _ = _ := by ring
    · have hfn : (fun om ↦ narrowWedgePairedKernel α lam Z ⟨t, ht⟩ φ z om ^ 2) = fun _ ↦ 0 :=
        funext fun om ↦ by dsimp only [narrowWedgePairedKernel]; rw [dite_eq_right hz]; ring
      rw [hfn, ite_eq_right hz]; simp
  let Dom : ℝ × ℝ → ℝ := fun z ↦
    if 0 < z.1 ∧ z.1 < t then lam ^ 2 * M_φ ^ 2 * M_Z * lineHeatKernel α z.1 z.2 ^ 2 else 0
  have hDom_m : Measurable Dom :=
    (measurable_const.mul ((measurable_lineHeatKernel α).pow_const 2)).ite
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)) measurable_const
  have hDom_int : Integrable Dom posHalfLineSpaceTimeMeasure := by
    refine ⟨hDom_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnn : ∀ z, ‖Dom z‖ₑ = ENNReal.ofReal (Dom z) := fun z ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by dsimp only [Dom]; split_ifs <;> positivity)]
    simp_rw [hnn]
    rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hDom_m.ennreal_ofReal.aemeasurable]
    have hs_eq : ∀ s : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (Dom (s, y)) =
        (Ioo (0 : ℝ) t).indicator (fun s ↦ ENNReal.ofReal
          (lam ^ 2 * M_φ ^ 2 * M_Z * (2 * √(Real.pi * α * s))⁻¹)) s := fun s ↦ by
      by_cases hs : s ∈ Ioo (0 : ℝ) t
      · have hs' : 0 < s ∧ s < t := hs
        rw [indicator_of_mem hs]
        have h1 : (fun y : ℝ ↦ Dom (s, y)) =
            fun y ↦ (lam ^ 2 * M_φ ^ 2 * M_Z) * lineHeatKernel α s (0 - y) ^ 2 := by
          ext y; dsimp only [Dom]; rw [ite_eq_left hs', zero_sub, lineHeatKernel_neg]
        have hint_y : Integrable (fun y : ℝ ↦ Dom (s, y)) := by
          rw [h1]; exact (integrable_lineHeatKernel_sq hα hs.1 0).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_y (.of_forall fun _ ↦ by
          dsimp only [Dom]; rw [ite_eq_left hs']; positivity), h1,
          MeasureTheory.integral_const_mul, integral_lineHeatKernel_sq hα hs.1 0]
      · have hs' : ¬ (0 < s ∧ s < t) := hs
        rw [indicator_of_notMem hs]
        have h0 : ∀ y : ℝ, Dom (s, y) = 0 := fun y ↦ by dsimp only [Dom]; exact ite_eq_right hs'
        simp [h0]
    simp_rw [hs_eq]
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
    have hint_s : IntegrableOn (fun s : ℝ ↦
        lam ^ 2 * M_φ ^ 2 * M_Z * (2 * √(Real.pi * α * s))⁻¹) (Ioo (0 : ℝ) t) := by
      have heq : (fun s : ℝ ↦ lam ^ 2 * M_φ ^ 2 * M_Z * (2 * √(Real.pi * α * s))⁻¹) =
          fun s ↦ (lam ^ 2 * M_φ ^ 2 * M_Z * (2 * √(Real.pi * α))⁻¹) * (√s)⁻¹ := by
        ext s; rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α), mul_assoc, mul_inv]; ring
      rw [heq]; exact (integrableOn_inv_sqrt ht_pos.le).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  have hDom_val : ∫ z, Dom z ∂posHalfLineSpaceTimeMeasure =
      (lam ^ 2 * M_φ ^ 2 * M_Z / √(Real.pi * α)) * √t := by
    rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hDom_int]
    have houter : ∀ s ∈ Ioi (0 : ℝ), (∫ y : ℝ, Dom (s, y)) =
        (Ioo (0 : ℝ) t).indicator (fun s ↦
          (lam ^ 2 * M_φ ^ 2 * M_Z * (2 * √(Real.pi * α))⁻¹) * (√s)⁻¹) s := fun s hs ↦ by
      by_cases hst : s < t
      · have hmem : s ∈ Ioo (0 : ℝ) t := ⟨hs, hst⟩
        rw [indicator_of_mem hmem]
        have h1 : (fun y : ℝ ↦ Dom (s, y)) =
            fun y ↦ (lam ^ 2 * M_φ ^ 2 * M_Z) * lineHeatKernel α s (0 - y) ^ 2 := by
          ext y; dsimp only [Dom]; rw [ite_eq_left ⟨hs, hst⟩, zero_sub, lineHeatKernel_neg]
        rw [h1, MeasureTheory.integral_const_mul, integral_lineHeatKernel_sq hα hs 0,
          Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α), mul_assoc, mul_inv]; ring
      · have hnmem : s ∉ Ioo (0 : ℝ) t := fun h ↦ hst h.2
        rw [indicator_of_notMem hnmem]
        have h0 : ∀ y : ℝ, Dom (s, y) = 0 := fun y ↦ by
          dsimp only [Dom]; exact ite_eq_right (fun h ↦ hst h.2)
        simp [h0]
    rw [setIntegral_congr_fun measurableSet_Ioi houter, setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right Ioo_subset_Ioi_self, MeasureTheory.integral_const_mul]
    have hsqrt_int : (∫ s in Ioo (0 : ℝ) t, (√s)⁻¹) = 2 * √t := by
      have h1 : (∫ s in Ioo (0 : ℝ) t, (√(t - s))⁻¹) = 2 * √t := integral_Ioo_inv_sqrt_sub ht_pos.le
      rw [← h1, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht_pos.le, ← intervalIntegral.integral_of_le ht_pos.le]
      simpa only [sub_self, sub_zero] using
        (intervalIntegral.integral_comp_sub_left (fun u ↦ (√u)⁻¹) t (a := 0) (b := t)).symm
    rw [hsqrt_int]
    have hne : √(Real.pi * α) ≠ 0 := by positivity
    field_simp [hne]
  have hle_dom : ∫ z, (∫ om, narrowWedgePairedKernel α lam Z ⟨t, ht⟩ φ z om ^ 2 ∂μ)
      ∂posHalfLineSpaceTimeMeasure ≤ ∫ z, Dom z ∂posHalfLineSpaceTimeMeasure :=
    integral_mono hp.memLp.integrable_sq.integral_prod_left hDom_int hinner
  calc 2 * ∫ z, (∫ om, narrowWedgePairedKernel α lam Z ⟨t, ht⟩ φ z om ^ 2 ∂μ)
        ∂posHalfLineSpaceTimeMeasure
      ≤ 2 * ((lam ^ 2 * M_φ ^ 2 * M_Z / √(Real.pi * α)) * √t) := by
        rw [← hDom_val]; exact mul_le_mul_of_nonneg_left hle_dom zero_le_two
    _ = C_tr * √t := by dsimp only [C_tr]; ring

/-- Time-integrated Walsh Fubini for a narrow-wedge mild SHE solution over $(\varepsilon, t)$. -/
private lemma narrowWedge_time_pairing_ae {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam ε : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hε : 0 < ε)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z)
    {t : Ioc (0 : ℝ) T} (hεt : ε < t.val) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) :
    let H_int : ℝ × ℝ → Ω → ℝ := fun z om ↦
      if hz : 0 < z.1 ∧ z.1 < t.val then
        lam * (∫ r in (max ε z.1)..t.val, lineHeatPropagator α (r - z.1) ψ z.2) *
          Z om ⟨z.1, hz.1, hz.2.le.trans t.property.2⟩ z.2
      else 0
    IsLinePredictableWalshIntegrand μ ℱ T H_int ∧
      (fun om ↦ (∫ r in ε..t.val,
          lineSpatialPairing (if hr : r ∈ Ioc (0 : ℝ) T then Z om ⟨r, hr⟩ else 0) ψ) -
        ∫ r in ε..t.val, lineSpatialPairing (lineHeatKernel α r) ψ) =ᵐ[μ] J H_int := by
  intro H_int
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  let σ : Measure ℝ := volume.restrict (Ioo ε t.val)
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let H : ℝ → ℝ × ℝ → Ω → ℝ := fun r z om ↦
    if hr : r ∈ Ioo ε t.val then
      narrowWedgePairedKernel α lam Z ⟨r, hε.trans hr.1, hr.2.le.trans t.property.2⟩ ψ z om
    else 0
  let G : ℝ → Ω → ℝ := fun r om ↦
    if hr : r ∈ Ioo ε t.val then
      lineSpatialPairing (Z om ⟨r, hε.trans hr.1, hr.2.le.trans t.property.2⟩) ψ -
        lineSpatialPairing (lineHeatKernel α r) ψ
    else 0
  have hH_pred : ∀ r : ℝ, IsLinePredictableWalshIntegrand μ ℱ T (H r) := fun r ↦ by
    by_cases hr : r ∈ Ioo ε t.val
    · have heq : H r =
          narrowWedgePairedKernel α lam Z ⟨r, hε.trans hr.1, hr.2.le.trans t.property.2⟩ ψ := by
        ext z om; dsimp only [H]; exact dite_eq_left hr
      rw [heq]
      exact (narrowWedge_spatial_pairing_ae hα hJ hZ ⟨r, hε.trans hr.1, hr.2.le.trans t.property.2⟩
        hψ hsupp).1
    · have heq : H r = 0 := by ext z om; dsimp only [H]; exact dite_eq_right hr
      rw [heq]; exact isLinePredictableWalshIntegrand_zero μ ℱ T
  have hG_eq : ∀ r : ℝ, G r =ᵐ[μ] J (H r) := fun r ↦ by
    by_cases hr : r ∈ Ioo ε t.val
    · have heqH : H r =
          narrowWedgePairedKernel α lam Z ⟨r, hε.trans hr.1, hr.2.le.trans t.property.2⟩ ψ := by
        ext z om; dsimp only [H]; exact dite_eq_left hr
      have heqG : G r = fun om ↦
          lineSpatialPairing (Z om ⟨r, hε.trans hr.1, hr.2.le.trans t.property.2⟩) ψ -
            lineSpatialPairing (lineHeatKernel α r) ψ := by
        ext om; dsimp only [G]; exact dite_eq_left hr
      rw [heqH, heqG]
      exact (narrowWedge_spatial_pairing_ae hα hJ hZ ⟨r, hε.trans hr.1, hr.2.le.trans t.property.2⟩
        hψ hsupp).2
    · have heqH : H r = 0 := by ext z om; dsimp only [H]; exact dite_eq_right hr
      have heqG : G r = 0 := by ext om; dsimp only [G]; exact dite_eq_right hr
      rw [heqH, heqG]; exact hJ.map_zero_ae_eq.symm
  let ψC : C(ℝ, ℝ) := ⟨ψ, hψ⟩
  have hψg : HasSubexpGrowth ψC := hasSubexpGrowth_of_compactSupport hψ hsupp
  let Pψ := lineHeatPropagatorPath α T ψC
  let clampT : ℝ → Icc (0 : ℝ) T := fun s ↦
    ⟨max 0 (min T s), le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hclampT_c : Continuous clampT := by fun_prop
  let clampPos : ℝ → Ioc (0 : ℝ) T := fun s ↦
    if hs : s ∈ Ioc (0 : ℝ) T then ⟨s, hs⟩ else t
  have hclampP_m : Measurable clampPos := by
    refine (MeasurableEmbedding.subtypeVal measurableSet_Ioc).measurable_comp_iff.mp ?_
    have heq : (Subtype.val ∘ clampPos) = fun s ↦ if s ∈ Ioc (0 : ℝ) T then s else t.val := by
      ext s; dsimp only [Function.comp_apply, clampPos]; split_ifs <;> rfl
    rw [heq]; exact measurable_id.ite measurableSet_Ioc measurable_const
  have hH_meas : AEStronglyMeasurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ H p.1 p.2.1 p.2.2)
      (σ.prod (ν.prod μ)) := by
    have hset : MeasurableSet
        {p : ℝ × ((ℝ × ℝ) × Ω) | p.1 ∈ Ioo ε t.val ∧ 0 < p.2.1.1 ∧ p.2.1.1 < p.1} :=
      (measurableSet_Ioo.preimage measurable_fst).inter
        ((measurableSet_lt measurable_const
          (measurable_fst.comp (measurable_fst.comp measurable_snd))).inter
          (measurableSet_lt (measurable_fst.comp (measurable_fst.comp measurable_snd))
            measurable_fst))
    have hP_m : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦
        Pψ (clampT (p.1 - p.2.1.1)) p.2.1.2) :=
      (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
        ((Pψ.continuous.measurable.comp (hclampT_c.measurable.comp
          (measurable_fst.sub (measurable_fst.comp (measurable_fst.comp measurable_snd))))).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_snd)))
    have hZ_m : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ Z p.2.2 (clampPos p.2.1.1) p.2.1.2) :=
      (measurable_eval_Ioc_path hZ.measurable).comp
        (((hclampP_m.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd))
    have heq : (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ H p.1 p.2.1 p.2.2) = fun p ↦
        if p.1 ∈ Ioo ε t.val ∧ 0 < p.2.1.1 ∧ p.2.1.1 < p.1 then
          lam * Pψ (clampT (p.1 - p.2.1.1)) p.2.1.2 * Z p.2.2 (clampPos p.2.1.1) p.2.1.2
        else 0 := by
      ext p; dsimp only [H, narrowWedgePairedKernel]
      by_cases h1 : p.1 ∈ Ioo ε t.val ∧ 0 < p.2.1.1 ∧ p.2.1.1 < p.1
      · rw [ite_eq_left h1, dite_eq_left h1.1, dite_eq_left h1.2]
        have hcl1 : clampT (p.1 - p.2.1.1) = ⟨p.1 - p.2.1.1,
            ⟨(sub_pos.mpr h1.2.2).le, by linarith [h1.1.2, h1.2.1, t.property.2]⟩⟩ := by
          ext; dsimp only [clampT]
          rw [min_eq_right (by linarith [h1.1.2, h1.2.1, t.property.2]),
            max_eq_right (sub_pos.mpr h1.2.2).le]
        have hcl2 : clampPos p.2.1.1 = ⟨p.2.1.1, h1.2.1, h1.2.2.le.trans
            (h1.1.2.le.trans t.property.2)⟩ := by
          dsimp only [clampPos]
          exact dite_eq_left ⟨h1.2.1, h1.2.2.le.trans (h1.1.2.le.trans t.property.2)⟩
        rw [hcl1, hcl2, lineHeatPropagatorPath_of_pos hα hψg (sub_pos.mpr h1.2.2) p.2.1.2]; rfl
      · rw [ite_eq_right h1]
        by_cases hr : p.1 ∈ Ioo ε t.val
        · rw [dite_eq_left hr, dite_eq_right (fun h2 ↦ h1 ⟨hr, h2⟩)]
        · exact dite_eq_right hr
    rw [heq]
    exact (((measurable_const.mul hP_m).mul hZ_m).ite hset measurable_const).aestronglyMeasurable
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (σ.prod μ) := by
    have hset : MeasurableSet {p : ℝ × Ω | p.1 ∈ Ioo ε t.val} :=
      measurableSet_Ioo.preimage measurable_fst
    have hZ_pair : Measurable (fun p : ℝ × Ω ↦ ∫ x : ℝ, Z p.2 (clampPos p.1) x * ψ x) := by
      have hm : Measurable (Function.uncurry fun (p : ℝ × Ω) (x : ℝ) ↦
          Z p.2 (clampPos p.1) x * ψ x) :=
        ((measurable_eval_Ioc_path hZ.measurable).comp
          (((hclampP_m.comp (measurable_fst.comp measurable_fst)).prodMk
            measurable_snd).prodMk (measurable_snd.comp measurable_fst))).mul
          (hψ.measurable.comp measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right.measurable
    have hK_pair : Measurable (fun r : ℝ ↦ ∫ x : ℝ, lineHeatKernel α r x * ψ x) := by
      have hm : Measurable (Function.uncurry fun r x : ℝ ↦ lineHeatKernel α r x * ψ x) :=
        (measurable_lineHeatKernel α).mul (hψ.measurable.comp measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right.measurable
    have heq : Function.uncurry G = fun p : ℝ × Ω ↦
        if p.1 ∈ Ioo ε t.val then
          (∫ x : ℝ, Z p.2 (clampPos p.1) x * ψ x) - ∫ x : ℝ, lineHeatKernel α p.1 x * ψ x
        else 0 := by
      ext p; dsimp only [Function.uncurry, G]
      by_cases hr : p.1 ∈ Ioo ε t.val
      · rw [dite_eq_left hr, ite_eq_left hr, lineSpatialPairing_def, lineSpatialPairing_def]
        have hcl : clampPos p.1 = ⟨p.1, hε.trans hr.1, hr.2.le.trans t.property.2⟩ := by
          dsimp only [clampPos]; exact dite_eq_left ⟨hε.trans hr.1, hr.2.le.trans t.property.2⟩
        rw [hcl]
      · rw [dite_eq_right hr, ite_eq_right hr]
    rw [heq]
    exact ((hZ_pair.sub (hK_pair.comp measurable_fst)).ite
      hset measurable_const).aestronglyMeasurable
  -- Uniform time-independent L²(ν ⊗ μ) dominating function via |P_u ψ| ≤ M_ψ
  rcases hZ.growth with ⟨M_Z, hMZ, hbd⟩
  obtain ⟨M₀, hM₀⟩ := hψ.bounded_above_of_compact_support hsupp
  let M_ψ : ℝ := max M₀ 0
  have hMψ : ∀ x, |ψ x| ≤ M_ψ := fun x ↦
    (by simpa [Real.norm_eq_abs] using hM₀ x : |ψ x| ≤ M₀).trans (le_max_left _ _)
  have hMψ_nn : 0 ≤ M_ψ := le_max_right _ _
  let Dom : (ℝ × ℝ) × Ω → ℝ := fun p ↦
    if hz : p.1.1 ∈ Ioc (0 : ℝ) T then (lam * M_ψ * Z p.2 ⟨p.1.1, hz⟩ p.1.2) ^ 2 else 0
  have hDom_m : Measurable Dom := by
    have hset : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.1 ∈ Ioc (0 : ℝ) T} :=
      measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)
    have hZm : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (clampPos p.1.1) p.1.2) :=
      (measurable_eval_Ioc_path hZ.measurable).comp
        (((hclampP_m.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have heq : Dom = fun p ↦ if p.1.1 ∈ Ioc (0 : ℝ) T then
        (lam * M_ψ * Z p.2 (clampPos p.1.1) p.1.2) ^ 2 else 0 := by
      ext p; dsimp only [Dom]
      by_cases hz : p.1.1 ∈ Ioc (0 : ℝ) T
      · rw [dite_eq_left hz, ite_eq_left hz]
        have hcl : clampPos p.1.1 = ⟨p.1.1, hz⟩ := by dsimp only [clampPos]; exact dite_eq_left hz
        rw [hcl]
      · rw [dite_eq_right hz, ite_eq_right hz]
    rw [heq]; exact ((measurable_const.mul hZm).pow_const 2).ite hset measurable_const
  have hDom_int : Integrable Dom (ν.prod μ) := by
    refine ⟨hDom_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnn : ∀ p, ‖Dom p‖ₑ = ENNReal.ofReal (Dom p) := fun p ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by dsimp only [Dom]; split_ifs <;> positivity)]
    simp_rw [hnn]
    rw [lintegral_prod _ hDom_m.ennreal_ofReal.aemeasurable]
    have hslice : ∀ z : ℝ × ℝ, ∫⁻ om, ENNReal.ofReal (Dom (z, om)) ∂μ ≤
        (Ioc (0 : ℝ) T).indicator (fun _ ↦
          ENNReal.ofReal (lam ^ 2 * M_ψ ^ 2 * M_Z * lineHeatKernel α z.1 z.2 ^ 2)) z.1 := fun z ↦ by
      by_cases hz : z.1 ∈ Ioc (0 : ℝ) T
      · rw [indicator_of_mem hz]
        have hsq : (fun om ↦ Dom (z, om)) = fun om ↦
            (lam ^ 2 * M_ψ ^ 2) * (Z om ⟨z.1, hz⟩ z.2) ^ 2 := by
          ext om; dsimp only [Dom]; rw [dite_eq_left hz]; ring
        have hint : Integrable (fun om ↦ Dom (z, om)) μ := by
          rw [hsq]; exact (hbd ⟨z.1, hz⟩ z.2).1.integrable_sq.const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by
          dsimp only [Dom]; rw [dite_eq_left hz]; positivity), hsq, integral_const_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        calc lam ^ 2 * M_ψ ^ 2 * ∫ om, (Z om ⟨z.1, hz⟩ z.2) ^ 2 ∂μ
            ≤ lam ^ 2 * M_ψ ^ 2 * (M_Z * lineHeatKernel α z.1 z.2 ^ 2) :=
              mul_le_mul_of_nonneg_left (hbd ⟨z.1, hz⟩ z.2).2 (by positivity)
          _ = _ := by ring
      · rw [indicator_of_notMem hz]; dsimp only [Dom]; simp_rw [dite_eq_right hz]; simp
    calc ∫⁻ z, ∫⁻ om, ENNReal.ofReal (Dom (z, om)) ∂μ ∂ν
        ≤ ∫⁻ z, (Ioc (0 : ℝ) T).indicator (fun _ ↦
            ENNReal.ofReal (lam ^ 2 * M_ψ ^ 2 * M_Z * lineHeatKernel α z.1 z.2 ^ 2)) z.1 ∂ν :=
          lintegral_mono hslice
      _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, (Ioc (0 : ℝ) T).indicator (fun _ ↦
            ENNReal.ofReal (lam ^ 2 * M_ψ ^ 2 * M_Z * lineHeatKernel α s y ^ 2)) s := by
          dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod]
          have hme : Measurable (fun z : ℝ × ℝ ↦ (Ioc (0 : ℝ) T).indicator (fun _ ↦
              ENNReal.ofReal (lam ^ 2 * M_ψ ^ 2 * M_Z * lineHeatKernel α z.1 z.2 ^ 2)) z.1) := by
            have heq : (fun z : ℝ × ℝ ↦ (Ioc (0 : ℝ) T).indicator (fun _ ↦
                ENNReal.ofReal (lam ^ 2 * M_ψ ^ 2 * M_Z * lineHeatKernel α z.1 z.2 ^ 2)) z.1) =
                (Ioc (0 : ℝ) T ×ˢ (univ : Set ℝ)).indicator (fun z : ℝ × ℝ ↦
                  ENNReal.ofReal (lam ^ 2 * M_ψ ^ 2 * M_Z * lineHeatKernel α z.1 z.2 ^ 2)) := by
              ext z; by_cases hs : z.1 ∈ Ioc (0 : ℝ) T <;> simp [hs]
            rw [heq]
            exact ((measurable_const.mul
              ((measurable_lineHeatKernel α).pow_const 2)).ennreal_ofReal).indicator
              (measurableSet_Ioc.prod MeasurableSet.univ)
          exact hme.aemeasurable
      _ = ∫⁻ s in Ioc (0 : ℝ) T, ENNReal.ofReal
            (lam ^ 2 * M_ψ ^ 2 * M_Z * (2 * √(Real.pi * α * s))⁻¹) := by
          have hinner : ∀ s : ℝ, (∫⁻ y : ℝ, (Ioc (0 : ℝ) T).indicator (fun _ ↦
                ENNReal.ofReal (lam ^ 2 * M_ψ ^ 2 * M_Z * lineHeatKernel α s y ^ 2)) s) =
              (Ioc (0 : ℝ) T).indicator (fun s ↦
                ENNReal.ofReal (lam ^ 2 * M_ψ ^ 2 * M_Z * (2 * √(Real.pi * α * s))⁻¹)) s := by
            intro s
            by_cases hs : s ∈ Ioc (0 : ℝ) T
            · rw [indicator_of_mem hs]
              have h1 : (fun y : ℝ ↦ lam ^ 2 * M_ψ ^ 2 * M_Z * lineHeatKernel α s y ^ 2) =
                  fun y ↦ (lam ^ 2 * M_ψ ^ 2 * M_Z) * lineHeatKernel α s (0 - y) ^ 2 := by
                ext y; rw [zero_sub, lineHeatKernel_neg]
              have hint_y : Integrable (fun y : ℝ ↦
                  lam ^ 2 * M_ψ ^ 2 * M_Z * lineHeatKernel α s y ^ 2) := by
                rw [h1]; exact (integrable_lineHeatKernel_sq hα hs.1 0).const_mul _
              simp_rw [indicator_of_mem hs]
              rw [← ofReal_integral_eq_lintegral_ofReal hint_y (.of_forall fun _ ↦ by positivity),
                h1, MeasureTheory.integral_const_mul, integral_lineHeatKernel_sq hα hs.1 0]
            · simp [hs]
          simp_rw [hinner]
          rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
      _ < ⊤ := by
          have hint_s : IntegrableOn (fun s : ℝ ↦
              lam ^ 2 * M_ψ ^ 2 * M_Z * (2 * √(Real.pi * α * s))⁻¹) (Ioc (0 : ℝ) T) := by
            rw [integrableOn_Ioc_iff_integrableOn_Ioo]
            have heq : (fun s : ℝ ↦ lam ^ 2 * M_ψ ^ 2 * M_Z * (2 * √(Real.pi * α * s))⁻¹) =
                fun s ↦ (lam ^ 2 * M_ψ ^ 2 * M_Z * (2 * √(Real.pi * α))⁻¹) * (√s)⁻¹ := by
              ext s; rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α), mul_assoc, mul_inv]; ring
            rw [heq]; exact (integrableOn_inv_sqrt hT.le).const_mul _
          rw [← ofReal_integral_eq_lintegral_ofReal hint_s (.of_forall fun _ ↦ by positivity)]
          exact ENNReal.ofReal_lt_top
  have hH_le_Dom : ∀ (r : ℝ) (p : (ℝ × ℝ) × Ω), H r p.1 p.2 ^ 2 ≤ Dom p := fun r p ↦ by
    dsimp only [H, narrowWedgePairedKernel, Dom]
    by_cases hr : r ∈ Ioo ε t.val
    · rw [dite_eq_left hr]
      by_cases hz : 0 < p.1.1 ∧ p.1.1 < r
      · have hzT : p.1.1 ∈ Ioc (0 : ℝ) T := ⟨hz.1, hz.2.le.trans (hr.2.le.trans t.property.2)⟩
        rw [dite_eq_left hz, dite_eq_left hzT, ← sq_abs, ← sq_abs (lam * M_ψ * _)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hMψ_nn]
        have hbdP := abs_lineHeatPropagator_le_const hα (sub_pos.mpr hz.2) hψ hMψ p.1.2
        gcongr
      · rw [dite_eq_right hz, sq, mul_zero]; split_ifs <;> positivity
    · rw [dite_eq_right hr, sq, mul_zero]; split_ifs <;> positivity
  let φ_map : ℝ → lineWalshPredictableSubspace μ ℱ T := fun r ↦
    ⟨(hH_pred r).memLp.toLp (Function.uncurry (H r)), (hH_pred r).choose_spec⟩
  have hφ_contOn : ContinuousOn φ_map (Ioo ε t.val) := by
    intro r₀ hr₀
    rw [Metric.continuousWithinAt_iff]
    have hsq_lim : Tendsto (fun r : ℝ ↦ ∫ p, (H r p.1 p.2 - H r₀ p.1 p.2) ^ 2 ∂(ν.prod μ))
        (𝓝[Ioo ε t.val] r₀) (𝓝 0) := by
      suffices hlim : Tendsto (fun r : ℝ ↦ ∫ p, (H r p.1 p.2 - H r₀ p.1 p.2) ^ 2 ∂(ν.prod μ))
          (𝓝[Ioo ε t.val] r₀) (𝓝 (∫ _ : (ℝ × ℝ) × Ω, (0 : ℝ) ∂(ν.prod μ))) by
        simpa only [integral_zero] using hlim
      refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ 4 * Dom p)
        (Eventually.of_forall fun r ↦
          (((hH_pred r).memLp.sub (hH_pred r₀).memLp).integrable_sq).aestronglyMeasurable)
        (Eventually.of_forall fun r ↦ .of_forall fun p ↦ ?_) (hDom_int.const_mul 4) ?_
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := hH_le_Dom r p
        have h2 := hH_le_Dom r₀ p
        nlinarith [sq_nonneg (H r p.1 p.2 + H r₀ p.1 p.2)]
      · have hne : ∀ᵐ p : (ℝ × ℝ) × Ω ∂(ν.prod μ), p.1.1 ≠ r₀ := by
          have hne_z : ∀ᵐ z : ℝ × ℝ ∂ν, z.1 ≠ r₀ := by
            dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
            exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae
              (compl_mem_ae_iff.mpr (measure_singleton r₀)))
          exact Measure.quasiMeasurePreserving_fst.ae hne_z
        filter_upwards [hne] with p hp
        have hpt_lim : Tendsto (fun r : ℝ ↦ H r p.1 p.2) (𝓝[Ioo ε t.val] r₀)
            (𝓝 (H r₀ p.1 p.2)) := by
          by_cases h1 : 0 < p.1.1 ∧ p.1.1 < r₀
          · have hev : ∀ᶠ r in 𝓝[Ioo ε t.val] r₀,
                H r p.1 p.2 = lam * Pψ (clampT (r - p.1.1)) p.1.2 *
                  Z p.2 ⟨p.1.1, h1.1, h1.2.le.trans (hr₀.2.le.trans t.property.2)⟩ p.1.2 := by
              filter_upwards [self_mem_nhdsWithin,
                nhdsWithin_le_nhds (Ioi_mem_nhds h1.2)] with r hr (hpr : p.1.1 < r)
              dsimp only [H, narrowWedgePairedKernel]
              rw [dite_eq_left hr, dite_eq_left ⟨h1.1, hpr⟩]
              have hcl : clampT (r - p.1.1) = ⟨r - p.1.1,
                  ⟨(sub_pos.mpr hpr).le, by linarith [hr.2, h1.1, t.property.2]⟩⟩ := by
                ext; dsimp only [clampT]
                rw [min_eq_right (by linarith [hr.2, h1.1, t.property.2]),
                  max_eq_right (sub_pos.mpr hpr).le]
              rw [hcl, lineHeatPropagatorPath_of_pos hα hψg (sub_pos.mpr hpr) p.1.2]; rfl
            have hval : H r₀ p.1 p.2 = lam * Pψ (clampT (r₀ - p.1.1)) p.1.2 *
                Z p.2 ⟨p.1.1, h1.1, h1.2.le.trans (hr₀.2.le.trans t.property.2)⟩ p.1.2 := by
              dsimp only [H, narrowWedgePairedKernel]
              rw [dite_eq_left hr₀, dite_eq_left h1]
              have hcl : clampT (r₀ - p.1.1) = ⟨r₀ - p.1.1,
                  ⟨(sub_pos.mpr h1.2).le, by linarith [hr₀.2, h1.1, t.property.2]⟩⟩ := by
                ext; dsimp only [clampT]
                rw [min_eq_right (by linarith [hr₀.2, h1.1, t.property.2]),
                  max_eq_right (sub_pos.mpr h1.2).le]
              rw [hcl, lineHeatPropagatorPath_of_pos hα hψg (sub_pos.mpr h1.2) p.1.2]; rfl
            rw [hval]
            have hc : Continuous (fun r : ℝ ↦ lam * Pψ (clampT (r - p.1.1)) p.1.2 *
                Z p.2 ⟨p.1.1, h1.1, h1.2.le.trans (hr₀.2.le.trans t.property.2)⟩ p.1.2) :=
              (continuous_const.mul (((continuous_eval_const p.1.2).comp Pψ.continuous).comp
                (hclampT_c.comp (continuous_id.sub continuous_const)))).mul continuous_const
            exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
              (hev.mono fun _ h ↦ h.symm)
          · have hzero_ev : ∀ᶠ r in 𝓝[Ioo ε t.val] r₀, H r p.1 p.2 = 0 := by
              by_cases hpos : 0 < p.1.1
              · have hgt : r₀ < p.1.1 :=
                  lt_of_le_of_ne (le_of_not_gt fun hlt ↦ h1 ⟨hpos, hlt⟩) hp.symm
                filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with r (hrlt : r < p.1.1)
                dsimp only [H, narrowWedgePairedKernel]
                split_ifs with hr hz
                · exact absurd hz.2 (not_lt.mpr hrlt.le)
                · rfl
                · rfl
              · filter_upwards with r
                dsimp only [H, narrowWedgePairedKernel]
                split_ifs with hr hz
                · exact absurd hz.1 hpos
                · rfl
                · rfl
            have hval0 : H r₀ p.1 p.2 = 0 := by
              dsimp only [H, narrowWedgePairedKernel]; rw [dite_eq_left hr₀, dite_eq_right h1]
            rw [hval0]
            exact tendsto_const_nhds.congr' (hzero_ev.mono fun _ h ↦ h.symm)
        have hsub := (hpt_lim.sub (tendsto_const_nhds (x := H r₀ p.1 p.2))).pow 2
        simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0)] using hsub
    intro δ₀ hδ₀
    obtain ⟨U, hUo, hrU, hU_bd⟩ := mem_nhdsWithin.mp ((tendsto_nhds.mp hsq_lim) (Iio (δ₀ ^ 2))
      isOpen_Iio (mem_Iio.mpr (pow_pos hδ₀ 2)))
    rcases Metric.isOpen_iff.mp hUo r₀ hrU with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
    have hlt : ∫ p, (H r p.1 p.2 - H r₀ p.1 p.2) ^ 2 ∂(ν.prod μ) < δ₀ ^ 2 :=
      hU_bd ⟨hball hdist, hr⟩
    have hdist_sq : dist (φ_map r) (φ_map r₀) ^ 2 =
        ∫ p, (H r p.1 p.2 - H r₀ p.1 p.2) ^ 2 ∂(ν.prod μ) := by
      rw [Subtype.dist_eq, dist_eq_norm]
      change ‖(hH_pred r).memLp.toLp (Function.uncurry (H r)) -
          (hH_pred r₀).memLp.toLp (Function.uncurry (H r₀))‖ ^ 2 = _
      rw [← MemLp.toLp_sub, lp_norm_sq_eq_integral_sq]
      exact integral_congr_ae (((hH_pred r).memLp.sub (hH_pred r₀).memLp).coeFn_toLp.mono
        fun p hp ↦ by dsimp only; rw [hp]; rfl)
    nlinarith [dist_nonneg (x := φ_map r) (y := φ_map r₀), hdist_sq, hlt]
  have hφ_int : Integrable φ_map σ := by
    refine (integrable_const (√(∫ p, Dom p ∂(ν.prod μ)))).mono'
      (hφ_contOn.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r _
    have hnsq : ‖φ_map r‖ ^ 2 ≤ ∫ p, Dom p ∂(ν.prod μ) := by
      change ‖(hH_pred r).memLp.toLp (Function.uncurry (H r))‖ ^ 2 ≤ _
      have heq : (fun p ↦ ((hH_pred r).memLp.toLp (Function.uncurry (H r)) p) ^ 2) =ᵐ[ν.prod μ]
          fun p ↦ H r p.1 p.2 ^ 2 :=
        (hH_pred r).memLp.coeFn_toLp.mono fun p hp ↦ by dsimp only; rw [hp]; rfl
      rw [lp_norm_sq_eq_integral_sq, integral_congr_ae heq]
      exact integral_mono (hH_pred r).memLp.integrable_sq hDom_int (fun p ↦ hH_le_Dom r p)
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hnsq
  obtain ⟨hint_pred, hint_ae⟩ := walsh_fubini_ae hJ hH_pred hH_meas hG_meas hG_eq hφ_int
  have hkern_ae : Function.uncurry (fun z om ↦ ∫ r, H r z om ∂σ) =ᵐ[ν.prod μ]
      Function.uncurry H_int := by
    filter_upwards with p
    dsimp only [Function.uncurry, H, narrowWedgePairedKernel, H_int, σ]
    by_cases hz : 0 < p.1.1 ∧ p.1.1 < t.val
    · rw [dite_eq_left hz, intervalIntegral.integral_of_le (max_le hεt.le hz.2.le),
        integral_Ioc_eq_integral_Ioo]
      have hcongr : (∫ r in Ioo ε t.val, if hr : r ∈ Ioo ε t.val then
          if hz' : 0 < p.1.1 ∧ p.1.1 < r then
            lam * lineHeatPropagator α (r - p.1.1) ψ p.1.2 *
              Z p.2 ⟨p.1.1, hz'.1, hz'.2.le.trans (hr.2.le.trans t.property.2)⟩ p.1.2
          else 0 else 0) =
          ∫ r in Ioo (max ε p.1.1) t.val, lam * lineHeatPropagator α (r - p.1.1) ψ p.1.2 *
            Z p.2 ⟨p.1.1, hz.1, hz.2.le.trans t.property.2⟩ p.1.2 := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        congr 1 with r
        by_cases hr : r ∈ Ioo (max ε p.1.1) t.val
        · have hr0 : r ∈ Ioo ε t.val := ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩
          have hrp : p.1.1 < r := (le_max_right _ _).trans_lt hr.1
          rw [indicator_of_mem hr0, indicator_of_mem hr, dite_eq_left hr0,
            dite_eq_left ⟨hz.1, hrp⟩]
        · rw [indicator_of_notMem hr]
          by_cases hr0 : r ∈ Ioo ε t.val
          · rw [indicator_of_mem hr0, dite_eq_left hr0,
              dite_eq_right (fun h ↦ hr ⟨max_lt hr0.1 h.2, hr0.2⟩)]
          · rw [indicator_of_notMem hr0]
      rw [hcongr]
      have hfact : (fun r : ℝ ↦ lam * lineHeatPropagator α (r - p.1.1) ψ p.1.2 *
          Z p.2 ⟨p.1.1, hz.1, hz.2.le.trans t.property.2⟩ p.1.2) = fun r ↦
          (lam * Z p.2 ⟨p.1.1, hz.1, hz.2.le.trans t.property.2⟩ p.1.2) *
            lineHeatPropagator α (r - p.1.1) ψ p.1.2 := funext fun r ↦ by ring
      rw [hfact, MeasureTheory.integral_const_mul]; ring
    · rw [dite_eq_right hz]
      have h0 : ∀ r ∈ Ioo ε t.val, (if hr : r ∈ Ioo ε t.val then
          if hz' : 0 < p.1.1 ∧ p.1.1 < r then
            lam * lineHeatPropagator α (r - p.1.1) ψ p.1.2 *
              Z p.2 ⟨p.1.1, hz'.1, hz'.2.le.trans (hr.2.le.trans t.property.2)⟩ p.1.2
          else 0 else 0) = 0 := fun r hr ↦ by
        rw [dite_eq_left hr, dite_eq_right (fun h ↦ hz ⟨h.1, h.2.trans hr.2⟩)]
      rw [setIntegral_congr_fun measurableSet_Ioo h0, integral_zero]
  have hpred_out : IsLinePredictableWalshIntegrand μ ℱ T H_int := hint_pred.congr_ae hkern_ae
  refine ⟨hpred_out, ?_⟩
  have hJ_congr := hJ.ae_eq_of_ae_eq hint_pred hpred_out hkern_ae
  filter_upwards [hint_ae, hJ_congr] with om h1 h2
  have hG_om : (∫ r, G r om ∂σ) =
      (∫ r in ε..t.val,
        lineSpatialPairing (if hr : r ∈ Ioc (0 : ℝ) T then Z om ⟨r, hr⟩ else 0) ψ) -
      ∫ r in ε..t.val, lineSpatialPairing (lineHeatKernel α r) ψ := by
    dsimp only [G, σ]
    obtain ⟨R, _, hzero⟩ := exists_support_radius hsupp
    let ι : Icc ε t.val → Ioc (0 : ℝ) T :=
        fun r ↦ ⟨r.val, hε.trans_le r.property.1, r.property.2.trans t.property.2⟩
    have hι_c : Continuous ι := by fun_prop
    let clampε : ℝ → Icc ε t.val := fun r ↦
      ⟨max ε (min t.val r), le_max_left _ _, max_le hεt.le (min_le_left _ _)⟩
    have hclampε_c : Continuous clampε := by fun_prop
    have hcontZ : Continuous (fun r : Icc ε t.val ↦ lineSpatialPairing (Z om (ι r)) ψ) := by
      have hcomp : IsCompact ((univ : Set (Icc ε t.val)) ×ˢ Icc (-R) R) :=
        isCompact_univ.prod isCompact_Icc
      obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
        ((((Z om).uncurry.continuous.comp (hι_c.prodMap continuous_id)).mul
          (hψ.comp continuous_snd))).continuousOn
      refine continuous_of_dominated
        (bound := (Icc (-R) R).indicator (fun _ ↦ max B 0))
        (fun r ↦ (((Z om (ι r)).continuous.mul hψ).integrable_of_hasCompactSupport
          hsupp.mul_left).aestronglyMeasurable)
        (fun r ↦ .of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          by_cases hx : x ∈ Icc (-R) R
          · rw [indicator_of_mem hx]
            exact (by simpa [Real.norm_eq_abs] using hB (r, x) ⟨mem_univ _, hx⟩ :
              |Z om (ι r) x * ψ x| ≤ B).trans (le_max_left B 0)
          · rw [indicator_of_notMem hx, hzero x (lt_of_not_ge fun h ↦ hx (abs_le.mp h)),
              mul_zero, abs_zero])
        ((integrableOn_const (C := max B 0) (hs := measure_Icc_lt_top.ne)).integrable_indicator
          measurableSet_Icc)
        (.of_forall fun x ↦ (((continuous_eval_const x).comp (Z om).continuous).comp hι_c).mul
          continuous_const)
    have hiZ : IntegrableOn (fun r : ℝ ↦
        lineSpatialPairing (if hr : r ∈ Ioc (0 : ℝ) T then Z om ⟨r, hr⟩ else 0) ψ)
        (Ioo ε t.val) := by
      refine ((hcontZ.comp hclampε_c).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun r hr ↦ ?_) measurableSet_Ioo
      have hrIoc : r ∈ Ioc (0 : ℝ) T := ⟨hε.trans hr.1, hr.2.le.trans t.property.2⟩
      rw [dite_eq_left hrIoc]
      have hcl : ι (clampε r) = ⟨r, hrIoc⟩ := by
        ext; dsimp only [ι, clampε]; rw [min_eq_right hr.2.le, max_eq_right hr.1.le]
      dsimp only [Function.comp_apply]; rw [hcl]
    have hiK : IntegrableOn (fun r : ℝ ↦ lineSpatialPairing (lineHeatKernel α r) ψ)
        (Ioo ε t.val) := by
      have hcontK : Continuous (fun r : Icc ε t.val ↦ Pψ ⟨r.val, (hε.trans_le r.property.1).le,
          r.property.2.trans t.property.2⟩ 0) :=
        ((continuous_eval_const (0 : ℝ)).comp Pψ.continuous).comp (by fun_prop)
      refine ((hcontK.comp hclampε_c).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun r hr ↦ ?_) measurableSet_Ioo
      rw [lineSpatialPairing_lineHeatKernel_eq]
      have hcl : (⟨(clampε r).val, (hε.trans_le (clampε r).property.1).le,
          (clampε r).property.2.trans t.property.2⟩ : Icc (0 : ℝ) T) =
          ⟨r, (hε.trans hr.1).le, hr.2.le.trans t.property.2⟩ := by
        ext; dsimp only [clampε]; rw [min_eq_right hr.2.le, max_eq_right hr.1.le]
      dsimp only [Function.comp_apply]
      rw [hcl]
      exact lineHeatPropagatorPath_of_pos hα hψg
        (t := ⟨r, (hε.trans hr.1).le, hr.2.le.trans t.property.2⟩) (hε.trans hr.1) 0
    rw [intervalIntegral.integral_of_le hεt.le, intervalIntegral.integral_of_le hεt.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_sub hiZ hiK]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hrIoc : r ∈ Ioc (0 : ℝ) T := ⟨hε.trans hr.1, hr.2.le.trans t.property.2⟩
    rw [dite_eq_left hr, dite_eq_left hrIoc]
  exact hG_om.symm.trans (h1.trans h2)

/-- Predictability of `narrowWedgeTestIntegrand`. -/
private lemma narrowWedge_testIntegrand_pred {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α lam ε : ℝ} (hα : 0 < α) (hT : 0 < T) (hε : 0 < ε)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ_m : Measurable Z)
    (hZ_ad : ∀ (s : Ioc (0 : ℝ) T) (x : ℝ),
      ∃ Y : Ω → ℝ, Measurable[ℱ s.val] Y ∧ (fun om ↦ Z om s x) =ᵐ[μ] Y)
    (hZ_growth : ∃ M ≥ (0 : ℝ), ∀ (s : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z om s x) 2 μ ∧ ∫ om, (Z om s x) ^ 2 ∂μ ≤ M * lineHeatKernel α s.val x ^ 2)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    IsLinePredictableWalshIntegrand μ ℱ T (narrowWedgeTestIntegrand T lam ε Z φ) := by
  rcases hZ_growth with ⟨M_Z, hMZ, hbd⟩
  obtain ⟨M₀, hM₀⟩ := hφ.bounded_above_of_compact_support hsupp
  let M_φ : ℝ := max M₀ 0
  have hMφ : ∀ x, |φ x| ≤ M_φ := fun x ↦
    (by simpa [Real.norm_eq_abs] using hM₀ x : |φ x| ≤ M₀).trans (le_max_left _ _)
  have hMφ_nn : 0 ≤ M_φ := le_max_right _ _
  let f : ℝ × ℝ → ℝ := fun z ↦ if ε < z.1 then lam * φ z.2 else 0
  have hf_m : Measurable f :=
    (measurable_const.mul (hφ.measurable.comp measurable_snd)).ite
      (measurableSet_lt measurable_const measurable_fst) measurable_const
  have heq_f : (fun z om ↦ if hz : z.1 ∈ Ioc (0 : ℝ) T then f z * Z om ⟨z.1, hz⟩ z.2 else 0) =
      narrowWedgeTestIntegrand T lam ε Z φ := by
    ext z om; dsimp only [f, narrowWedgeTestIntegrand]
    by_cases h1 : ε < z.1 ∧ z.1 ≤ T
    · have hz : z.1 ∈ Ioc (0 : ℝ) T := ⟨hε.trans h1.1, h1.2⟩
      rw [dite_eq_left hz, dite_eq_left h1, dite_eq_left hz.1, ite_eq_left h1.1]
    · rw [dite_eq_right h1]
      by_cases hz : z.1 ∈ Ioc (0 : ℝ) T
      · rw [dite_eq_left hz, ite_eq_right (fun h ↦ h1 ⟨h, hz.2⟩), zero_mul]
      · exact dite_eq_right hz
  rw [← heq_f]
  refine isLinePredictableWalshIntegrand_of_continuous_Ioc_adapted hZ_ad hf_m ?_
  rw [heq_f]
  let t₀ : Ioc (0 : ℝ) T := ⟨T, hT, le_rfl⟩
  let clampPos : ℝ → Ioc (0 : ℝ) T := fun s ↦ if hs : s ∈ Ioc (0 : ℝ) T then ⟨s, hs⟩ else t₀
  have hclamp_m : Measurable clampPos := by
    refine (MeasurableEmbedding.subtypeVal measurableSet_Ioc).measurable_comp_iff.mp ?_
    have heq : (Subtype.val ∘ clampPos) = fun s ↦ if s ∈ Ioc (0 : ℝ) T then s else T := by
      ext s; dsimp only [Function.comp_apply, clampPos, t₀]; split_ifs <;> rfl
    rw [heq]; exact measurable_id.ite measurableSet_Ioc measurable_const
  have hm : Measurable (Function.uncurry (narrowWedgeTestIntegrand T lam ε Z φ)) := by
    have hset : MeasurableSet {p : (ℝ × ℝ) × Ω | ε < p.1.1 ∧ p.1.1 ≤ T} :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
        (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const)
    have hZm : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (clampPos p.1.1) p.1.2) :=
      (measurable_eval_Ioc_path hZ_m).comp
        (((hclamp_m.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have heq : Function.uncurry (narrowWedgeTestIntegrand T lam ε Z φ) = fun p ↦
        if ε < p.1.1 ∧ p.1.1 ≤ T then lam * φ p.1.2 * Z p.2 (clampPos p.1.1) p.1.2 else 0 := by
      ext p; dsimp only [Function.uncurry, narrowWedgeTestIntegrand]
      by_cases h1 : ε < p.1.1 ∧ p.1.1 ≤ T
      · rw [dite_eq_left h1, dite_eq_left (hε.trans h1.1), ite_eq_left h1]
        have hcl : clampPos p.1.1 = ⟨p.1.1, hε.trans h1.1, h1.2⟩ := by
          dsimp only [clampPos]; exact dite_eq_left ⟨hε.trans h1.1, h1.2⟩
        rw [hcl]
      · rw [dite_eq_right h1, ite_eq_right h1]
    rw [heq]
    exact (((measurable_const.mul (hφ.measurable.comp (measurable_snd.comp measurable_fst))).mul
      hZm).ite hset measurable_const)
  refine memLp_two_iff_integrable_sq hm.aestronglyMeasurable |>.mpr
    ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnn : ∀ p, ‖Function.uncurry (narrowWedgeTestIntegrand T lam ε Z φ) p ^ 2‖ₑ =
      ENNReal.ofReal (narrowWedgeTestIntegrand T lam ε Z φ p.1 p.2 ^ 2) := fun p ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]; rfl
  simp_rw [hnn]
  change ∫⁻ p : (ℝ × ℝ) × Ω,
    ENNReal.ofReal (Function.uncurry (narrowWedgeTestIntegrand T lam ε Z φ) p ^ 2)
      ∂(posHalfLineSpaceTimeMeasure.prod μ) < ⊤
  rw [lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable]
  have hslice : ∀ z : ℝ × ℝ,
      ∫⁻ om, ENNReal.ofReal (narrowWedgeTestIntegrand T lam ε Z φ z om ^ 2) ∂μ ≤
        (Ioc ε T).indicator (fun _ ↦
          ENNReal.ofReal (lam ^ 2 * M_φ ^ 2 * M_Z * lineHeatKernel α z.1 z.2 ^ 2)) z.1 := fun z ↦ by
    by_cases hz : z.1 ∈ Ioc ε T
    · rw [indicator_of_mem hz]
      have hz0 : z.1 ∈ Ioc (0 : ℝ) T := ⟨hε.trans hz.1, hz.2⟩
      have hsq : (fun om ↦ narrowWedgeTestIntegrand T lam ε Z φ z om ^ 2) = fun om ↦
          (lam ^ 2 * φ z.2 ^ 2) * (Z om ⟨z.1, hz0⟩ z.2) ^ 2 := by
        ext om; dsimp only [narrowWedgeTestIntegrand]
        rw [dite_eq_left (show ε < z.1 ∧ z.1 ≤ T from hz),
          dite_eq_left (show 0 < z.1 from hz0.1)]; ring
      have hint : Integrable (fun om ↦ narrowWedgeTestIntegrand T lam ε Z φ z om ^ 2) μ := by
        rw [hsq]; exact (hbd ⟨z.1, hz0⟩ z.2).1.integrable_sq.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
        hsq, integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hφ2 : φ z.2 ^ 2 ≤ M_φ ^ 2 := by
        rw [← sq_abs (φ z.2)]; exact pow_le_pow_left₀ (abs_nonneg _) (hMφ z.2) 2
      calc lam ^ 2 * φ z.2 ^ 2 * ∫ om, (Z om ⟨z.1, hz0⟩ z.2) ^ 2 ∂μ
          ≤ lam ^ 2 * M_φ ^ 2 * (M_Z * lineHeatKernel α z.1 z.2 ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hφ2 (sq_nonneg _))
              (hbd ⟨z.1, hz0⟩ z.2).2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [indicator_of_notMem hz]; dsimp only [narrowWedgeTestIntegrand]
      simp_rw [dite_eq_right (show ¬ (ε < z.1 ∧ z.1 ≤ T) from hz)]; simp
  calc ∫⁻ z, ∫⁻ om, ENNReal.ofReal (narrowWedgeTestIntegrand T lam ε Z φ z om ^ 2) ∂μ
        ∂posHalfLineSpaceTimeMeasure
      ≤ ∫⁻ z, (Ioc ε T).indicator (fun _ ↦
          ENNReal.ofReal (lam ^ 2 * M_φ ^ 2 * M_Z * lineHeatKernel α z.1 z.2 ^ 2)) z.1
          ∂posHalfLineSpaceTimeMeasure := lintegral_mono hslice
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, (Ioc ε T).indicator (fun _ ↦
          ENNReal.ofReal (lam ^ 2 * M_φ ^ 2 * M_Z * lineHeatKernel α s y ^ 2)) s := by
        rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod]
        have hme : Measurable (fun z : ℝ × ℝ ↦ (Ioc ε T).indicator (fun _ ↦
            ENNReal.ofReal (lam ^ 2 * M_φ ^ 2 * M_Z * lineHeatKernel α z.1 z.2 ^ 2)) z.1) := by
          have heq : (fun z : ℝ × ℝ ↦ (Ioc ε T).indicator (fun _ ↦
              ENNReal.ofReal (lam ^ 2 * M_φ ^ 2 * M_Z * lineHeatKernel α z.1 z.2 ^ 2)) z.1) =
              (Ioc ε T ×ˢ (univ : Set ℝ)).indicator (fun z : ℝ × ℝ ↦
                ENNReal.ofReal (lam ^ 2 * M_φ ^ 2 * M_Z * lineHeatKernel α z.1 z.2 ^ 2)) := by
            ext z; by_cases hs : z.1 ∈ Ioc ε T <;> simp [hs]
          rw [heq]
          exact ((measurable_const.mul
            ((measurable_lineHeatKernel α).pow_const 2)).ennreal_ofReal).indicator
            (measurableSet_Ioc.prod MeasurableSet.univ)
        exact hme.aemeasurable
    _ = ∫⁻ s in Ioc ε T, ENNReal.ofReal
          (lam ^ 2 * M_φ ^ 2 * M_Z * (2 * √(Real.pi * α * s))⁻¹) := by
        have hinner : ∀ s : ℝ, (∫⁻ y : ℝ, (Ioc ε T).indicator (fun _ ↦
              ENNReal.ofReal (lam ^ 2 * M_φ ^ 2 * M_Z * lineHeatKernel α s y ^ 2)) s) =
            (Ioc ε T).indicator (fun s ↦
              ENNReal.ofReal (lam ^ 2 * M_φ ^ 2 * M_Z * (2 * √(Real.pi * α * s))⁻¹)) s := by
          intro s
          by_cases hs : s ∈ Ioc ε T
          · rw [indicator_of_mem hs]
            have hs0 : 0 < s := hε.trans hs.1
            have h2 : (fun y : ℝ ↦ lam ^ 2 * M_φ ^ 2 * M_Z * lineHeatKernel α s y ^ 2) =
                fun y ↦ (lam ^ 2 * M_φ ^ 2 * M_Z) * lineHeatKernel α s (0 - y) ^ 2 := by
              ext y; rw [zero_sub, lineHeatKernel_neg]
            have hint_y : Integrable (fun y : ℝ ↦
                lam ^ 2 * M_φ ^ 2 * M_Z * lineHeatKernel α s y ^ 2) := by
              rw [h2]; exact (integrable_lineHeatKernel_sq hα hs0 0).const_mul _
            simp_rw [indicator_of_mem hs]
            rw [← ofReal_integral_eq_lintegral_ofReal hint_y (.of_forall fun _ ↦ by positivity),
              h2, MeasureTheory.integral_const_mul, integral_lineHeatKernel_sq hα hs0 0]
          · simp [hs]
        simp_rw [hinner]
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hε.le))]
    _ < ⊤ := by
        have hle_const : ∀ s ∈ Ioc ε T,
            ENNReal.ofReal (lam ^ 2 * M_φ ^ 2 * M_Z * (2 * √(Real.pi * α * s))⁻¹) ≤
              ENNReal.ofReal (lam ^ 2 * M_φ ^ 2 * M_Z * (2 * √(Real.pi * α * ε))⁻¹) := by
          intro s hs
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact inv_anti₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_left hs.1.le (by positivity))) zero_le_two)
        calc ∫⁻ s in Ioc ε T, ENNReal.ofReal
              (lam ^ 2 * M_φ ^ 2 * M_Z * (2 * √(Real.pi * α * s))⁻¹)
            ≤ ∫⁻ _ in Ioc ε T, ENNReal.ofReal
                (lam ^ 2 * M_φ ^ 2 * M_Z * (2 * √(Real.pi * α * ε))⁻¹) :=
              setLIntegral_mono' measurableSet_Ioc hle_const
          _ = ENNReal.ofReal (lam ^ 2 * M_φ ^ 2 * M_Z * (2 * √(Real.pi * α * ε))⁻¹) *
                volume (Ioc ε T) := setLIntegral_const _ _
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top

omit mΩ in
/-- Quadratic bracket identity for `narrowWedgeTestIntegrand`. -/
private lemma narrowWedge_quad_bracket_eq {T lam ε : ℝ} (hε : 0 < ε)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) {t : ℝ} (hεt : ε ≤ t) (htT : t ≤ T) (om : Ω) :
    (∫ z, (if z.1 ≤ t then narrowWedgeTestIntegrand T lam ε Z φ z om else 0) ^ 2
        ∂posHalfLineSpaceTimeMeasure) =
      lam ^ 2 * ∫ s in ε..t,
        lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
          (fun x ↦ φ x ^ 2) := by
  obtain ⟨R, _, hzero⟩ := exists_support_radius hsupp
  let ι : Icc ε t → Ioc (0 : ℝ) T :=
      fun r ↦ ⟨r.val, hε.trans_le r.property.1, r.property.2.trans htT⟩
  have hι_c : Continuous ι := by fun_prop
  let clampε : ℝ → Icc ε t := fun r ↦
    ⟨max ε (min t r), le_max_left _ _, max_le hεt (min_le_left _ _)⟩
  have hcomp : IsCompact ((univ : Set (Icc ε t)) ×ˢ Icc (-R) R) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    (((continuous_const (y := lam)).mul (hφ.comp continuous_snd)).mul
      ((Z om).uncurry.continuous.comp (hι_c.prodMap continuous_id))).continuousOn
  have hF_meas : Measurable (fun z : ℝ × ℝ ↦
      (if z.1 ≤ t then narrowWedgeTestIntegrand T lam ε Z φ z om else 0) ^ 2) := by
    have hset : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Ioc ε t} :=
      measurableSet_Ioc.preimage measurable_fst
    have hbody : Measurable (fun z : ℝ × ℝ ↦ (lam * φ z.2 * Z om (ι (clampε z.1)) z.2) ^ 2) :=
      (((measurable_const.mul (hφ.measurable.comp measurable_snd)).mul
        ((Z om).uncurry.continuous.measurable.comp
          ((hι_c.comp (by fun_prop : Continuous clampε)).measurable.comp measurable_fst
            |>.prodMk measurable_snd))).pow_const 2)
    have heq : (fun z : ℝ × ℝ ↦
        (if z.1 ≤ t then narrowWedgeTestIntegrand T lam ε Z φ z om else 0) ^ 2) = fun z ↦
        if z.1 ∈ Ioc ε t then (lam * φ z.2 * Z om (ι (clampε z.1)) z.2) ^ 2 else 0 := by
      ext z; dsimp only [narrowWedgeTestIntegrand]
      by_cases hz : z.1 ∈ Ioc ε t
      · have hzT : ε < z.1 ∧ z.1 ≤ T := ⟨hz.1, hz.2.trans htT⟩
        rw [ite_eq_left hz.2, dite_eq_left hzT, dite_eq_left (hε.trans hz.1), ite_eq_left hz]
        have hcl : ι (clampε z.1) = ⟨z.1, hε.trans hz.1, hz.2.trans htT⟩ := by
          ext; dsimp only [ι, clampε]; rw [min_eq_right hz.2, max_eq_right hz.1.le]
        rw [hcl]
      · rw [ite_eq_right hz]
        by_cases hle : z.1 ≤ t
        · rw [ite_eq_left hle, dite_eq_right (fun h ↦ hz ⟨h.1, hle⟩), sq, mul_zero]
        · rw [ite_eq_right hle, sq, mul_zero]
    rw [heq]; exact hbody.ite hset measurable_const
  have hF_int : Integrable (fun z : ℝ × ℝ ↦
      (if z.1 ≤ t then narrowWedgeTestIntegrand T lam ε Z φ z om else 0) ^ 2)
      posHalfLineSpaceTimeMeasure := by
    have hbox_int : Integrable ((Ioc ε t ×ˢ Icc (-R) R).indicator (fun _ : ℝ × ℝ ↦ max B 0 ^ 2))
        posHalfLineSpaceTimeMeasure := by
      refine (integrableOn_const (hs := ?_)).integrable_indicator
        (measurableSet_Ioc.prod measurableSet_Icc)
      rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
        Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hε.le))]
      exact (ENNReal.mul_lt_top measure_Ioc_lt_top measure_Icc_lt_top).ne
    refine hbox_int.mono' hF_meas.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hz : z ∈ Ioc ε t ×ˢ Icc (-R) R
    · rw [indicator_of_mem hz]
      have hzT : ε < z.1 ∧ z.1 ≤ T := ⟨hz.1.1, hz.1.2.trans htT⟩
      dsimp only [narrowWedgeTestIntegrand]
      rw [ite_eq_left hz.1.2, dite_eq_left hzT, dite_eq_left (hε.trans hz.1.1), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have hpt : |lam * φ z.2 * Z om ⟨z.1, hε.trans hz.1.1, hz.1.2.trans htT⟩ z.2| ≤ B := by
        simpa [Real.norm_eq_abs, ι] using hB (⟨z.1, hz.1.1.le, hz.1.2⟩, z.2) ⟨mem_univ _, hz.2⟩
      exact hpt.trans (le_max_left _ _)
    · rw [indicator_of_notMem hz]
      have h0 : (if z.1 ≤ t then narrowWedgeTestIntegrand T lam ε Z φ z om else 0) = 0 := by
        dsimp only [narrowWedgeTestIntegrand]
        by_cases h1 : z.1 ∈ Ioc ε t
        · have hzT : ε < z.1 ∧ z.1 ≤ T := ⟨h1.1, h1.2.trans htT⟩
          have h2 : z.2 ∉ Icc (-R) R := fun h ↦ hz ⟨h1, h⟩
          rw [ite_eq_left h1.2, dite_eq_left hzT, dite_eq_left (hε.trans h1.1),
            hzero z.2 (lt_of_not_ge fun h ↦ h2 (abs_le.mp h)), mul_zero, zero_mul]
        · by_cases hle : z.1 ≤ t
          · rw [ite_eq_left hle, dite_eq_right (fun h ↦ h1 ⟨h.1, hle⟩)]
          · exact ite_eq_right hle
      rw [h0, sq, mul_zero]
  rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hF_int,
    intervalIntegral.integral_of_le hεt, ← MeasureTheory.integral_const_mul]
  have houter : ∀ s ∈ Ioi (0 : ℝ),
      (∫ x : ℝ, (if s ≤ t then narrowWedgeTestIntegrand T lam ε Z φ (s, x) om else 0) ^ 2) =
      (Ioc ε t).indicator (fun s ↦ lam ^ 2 *
        lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
          (fun x ↦ φ x ^ 2)) s := fun s hs ↦ by
    by_cases hsIoc : s ∈ Ioc ε t
    · have hs0 : s ∈ Ioc (0 : ℝ) T := ⟨hs, hsIoc.2.trans htT⟩
      rw [indicator_of_mem hsIoc, dite_eq_left hs0, lineSpatialPairing_def,
        ← MeasureTheory.integral_const_mul]
      congr 1 with x
      dsimp only [narrowWedgeTestIntegrand]
      rw [ite_eq_left hsIoc.2, dite_eq_left ⟨hsIoc.1, hsIoc.2.trans htT⟩,
        dite_eq_left (show 0 < s from hs)]; ring
    · rw [indicator_of_notMem hsIoc]
      have h0 : ∀ x : ℝ,
          (if s ≤ t then narrowWedgeTestIntegrand T lam ε Z φ (s, x) om else 0) = 0 :=
        fun x ↦ by
          dsimp only [narrowWedgeTestIntegrand]
          by_cases hst : s ≤ t
          · rw [ite_eq_left hst, dite_eq_right (fun h ↦ hsIoc ⟨h.1, hst⟩)]
          · exact ite_eq_right hst
      simp [h0]
  rw [setIntegral_congr_fun measurableSet_Ioi houter, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hε.le))]

/-- **Mild-to-Martingale Equivalence (Narrow-Wedge SHE)**: every narrow-wedge ($\delta_0$) mild
Itô–Walsh SHE solution satisfies the narrow-wedge Bertini–Giacomin martingale problem on
$(0, T]$. -/
theorem IsNarrowWedgeMildSheSolution.toMartingaleSolution {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z) :
    IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine ⟨this, hZ.measurable, hZ.adapted, hZ.growth,
    fun φ hφ hsupp ↦ narrowWedge_init_trace hα hT hJ hZ hφ.continuous hsupp,
    fun ε hε φ hφ hsupp ↦ ?_⟩
  have hddφ_c : Continuous (deriv (deriv φ)) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2).continuous
  have hddφ_s : HasCompactSupport (deriv (deriv φ)) := hsupp.deriv.deriv
  have hH_pred : IsLinePredictableWalshIntegrand μ ℱ T (narrowWedgeTestIntegrand T lam ε Z φ) :=
    narrowWedge_testIntegrand_pred hα hT hε.1 hZ.measurable hZ.adapted hZ.growth
      hφ.continuous hsupp
  have hM_ae : ∀ t ∈ Icc ε T, shePosLinearMartingale α ε Z φ t =ᵐ[μ]
      J (fun z om ↦ if z.1 ≤ t then narrowWedgeTestIntegrand T lam ε Z φ z om else 0) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hεt
    · have hzero_M : shePosLinearMartingale α ε Z φ ε = 0 := by
        ext om; rw [shePosLinearMartingale_of_mem _ _ _ _ ⟨hε.1, le_rfl, hε.2.le⟩]; simp
      have hzero_H : (fun z om ↦ if z.1 ≤ ε then
          narrowWedgeTestIntegrand T lam ε Z φ z om else 0) = 0 := by
        ext z om; dsimp only [narrowWedgeTestIntegrand]
        split_ifs with h1 h2 h3
        · linarith [h2.1]
        · rfl
        · rfl
        · rfl
      rw [hzero_M, hzero_H]; exact hJ.map_zero_ae_eq.symm
    · have htIoc : t ∈ Ioc (0 : ℝ) T := ⟨hε.1.trans hεt, ht.2⟩
      have hεIoc : ε ∈ Ioc (0 : ℝ) T := ⟨hε.1, hε.2.le⟩
      obtain ⟨hp_t, heq_t⟩ := narrowWedge_spatial_pairing_ae hα hJ hZ ⟨t, htIoc⟩
        hφ.continuous hsupp
      obtain ⟨hp_ε, heq_ε⟩ := narrowWedge_spatial_pairing_ae hα hJ hZ ⟨ε, hεIoc⟩
        hφ.continuous hsupp
      obtain ⟨hp_int, heq_int⟩ := narrowWedge_time_pairing_ae hα hT hε.1 hJ hZ (t := ⟨t, htIoc⟩)
        hεt hddφ_c hddφ_s
      let K_int : ℝ × ℝ → Ω → ℝ := fun z om ↦
        if hz : 0 < z.1 ∧ z.1 < t then
          lam * (∫ r in (max ε z.1)..t, lineHeatPropagator α (r - z.1) (deriv (deriv φ)) z.2) *
            Z om ⟨z.1, hz.1, hz.2.le.trans ht.2⟩ z.2
        else 0
      let K_comb : ℝ × ℝ → Ω → ℝ := fun z om ↦
        narrowWedgePairedKernel α lam Z ⟨t, htIoc⟩ φ z om -
          narrowWedgePairedKernel α lam Z ⟨ε, hεIoc⟩ φ z om - (α / 2) * K_int z om
      have hp_comb : IsLinePredictableWalshIntegrand μ ℱ T K_comb :=
        (hp_t.sub hp_ε).sub (hp_int.smul (α / 2))
      have hp_rhs : IsLinePredictableWalshIntegrand μ ℱ T
          (fun z om ↦ if z.1 ≤ t then narrowWedgeTestIntegrand T lam ε Z φ z om else 0) :=
        isLinePredictableWalshIntegrand_restrict_Iic t hH_pred
      have hK_ae : Function.uncurry K_comb =ᵐ[posHalfLineSpaceTimeMeasure.prod μ]
          Function.uncurry (fun z om ↦ if z.1 ≤ t then narrowWedgeTestIntegrand T lam ε Z φ z om
            else 0) := by
        have hne : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, z.1 ≠ ε ∧ z.1 ≠ t := by
          have hne1 : ∀ᵐ s : ℝ, s ≠ ε := compl_mem_ae_iff.mpr (measure_singleton ε)
          have hne2 : ∀ᵐ s : ℝ, s ≠ t := compl_mem_ae_iff.mpr (measure_singleton t)
          rw [posHalfLineSpaceTimeMeasure_def]
          exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae (hne1.and hne2))
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hne] with p hp
        dsimp only [Function.uncurry, K_comb, K_int, narrowWedgePairedKernel,
          narrowWedgeTestIntegrand]
        by_cases h1 : 0 < p.1.1 ∧ p.1.1 < ε
        · have h1t : 0 < p.1.1 ∧ p.1.1 < t := ⟨h1.1, h1.2.trans hεt⟩
          rw [dite_eq_left h1t, dite_eq_left h1, dite_eq_left h1t, ite_eq_left h1t.2.le,
            dite_eq_right (fun h ↦ not_lt.mpr h1.2.le h.1), max_eq_left h1.2.le]
          have hduh := lineHeatPropagator_sub_sub_integral_eq_zero hα h1.2 hεt.le hφ hsupp p.1.2
          linear_combination lam * Z p.2 ⟨p.1.1, h1.1, h1.2.le.trans hε.2.le⟩ p.1.2 * hduh
        · by_cases h2 : ε < p.1.1 ∧ p.1.1 < t
          · have h2pos : 0 < p.1.1 ∧ p.1.1 < t := ⟨hε.1.trans h2.1, h2.2⟩
            rw [dite_eq_left h2pos, dite_eq_right (fun h ↦ not_lt.mpr h2.1.le h.2), sub_zero,
              dite_eq_left h2pos, ite_eq_left h2.2.le, dite_eq_left ⟨h2.1, h2.2.le.trans ht.2⟩,
              dite_eq_left h2pos.1, max_eq_right h2.1.le]
            have hsh : (∫ r in p.1.1..t,
                lineHeatPropagator α (r - p.1.1) (deriv (deriv φ)) p.1.2) =
                ∫ u in (0 : ℝ)..(t - p.1.1), lineHeatPropagator α u (deriv (deriv φ)) p.1.2 := by
              simpa only [sub_self] using intervalIntegral.integral_comp_sub_right
                (a := p.1.1) (b := t)
                (fun u ↦ lineHeatPropagator α u (deriv (deriv φ)) p.1.2) p.1.1
            rw [hsh]
            have hduh := lineHeatPropagator_sub_integral_eq hα (sub_pos.mpr h2.2) hφ hsupp p.1.2
            linear_combination lam * Z p.2 ⟨p.1.1, hε.1.trans h2.1, h2.2.le.trans ht.2⟩ p.1.2 * hduh
          · have hnot_t : ¬ (0 < p.1.1 ∧ p.1.1 < t) := by
              intro hlt
              rcases lt_or_gt_of_ne hp.1 with hltε | hgtε
              · exact h1 ⟨hlt.1, hltε⟩
              · exact h2 ⟨hgtε, hlt.2⟩
            have hnot_ε : ¬ (0 < p.1.1 ∧ p.1.1 < ε) := h1
            rw [dite_eq_right hnot_t, dite_eq_right hnot_ε, dite_eq_right hnot_t,
              sub_zero, mul_zero, sub_zero]
            by_cases hle : p.1.1 ≤ t
            · rw [ite_eq_left hle,
                dite_eq_right (fun h ↦ h2 ⟨h.1, lt_of_le_of_ne hle hp.2⟩)]
            · rw [ite_eq_right hle]
      have hdet := det_duhamel_narrowWedge_eq_zero hα hε.1 hεt.le hφ hsupp
      filter_upwards [heq_t, heq_ε, heq_int, hJ.map_sub hp_t hp_ε, hJ.map_smul (α / 2) _ hp_int,
        hJ.map_sub (hp_t.sub hp_ε) (hp_int.smul (α / 2)),
        hJ.ae_eq_of_ae_eq hp_comb hp_rhs hK_ae] with om ht_eq hε_eq hint_eq hsub1 hsm hsub2 hcg
      rw [shePosLinearMartingale_of_mem _ _ _ _ ⟨hε.1, ht.1, ht.2⟩]
      have hstep1 : lineSpatialPairing (Z om ⟨t, htIoc⟩) φ -
            lineSpatialPairing (Z om ⟨ε, hεIoc⟩) φ -
            (α / 2) * ∫ s in ε..t,
              lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
                (deriv (deriv φ)) =
          (lineSpatialPairing (Z om ⟨t, htIoc⟩) φ - lineSpatialPairing (lineHeatKernel α t) φ) -
            (lineSpatialPairing (Z om ⟨ε, hεIoc⟩) φ - lineSpatialPairing (lineHeatKernel α ε) φ) -
            (α / 2) * ((∫ s in ε..t,
              lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
                (deriv (deriv φ))) -
              ∫ s in ε..t, lineSpatialPairing (lineHeatKernel α s) (deriv (deriv φ))) := by
        linarith
      rw [hstep1, ht_eq, hε_eq, hint_eq]
      have h3 : J (narrowWedgePairedKernel α lam Z ⟨t, htIoc⟩ φ) om -
            J (narrowWedgePairedKernel α lam Z ⟨ε, hεIoc⟩ φ) om -
            (α / 2) * J K_int om = J K_comb om := by
        change _ = J ((narrowWedgePairedKernel α lam Z ⟨t, htIoc⟩ φ -
          narrowWedgePairedKernel α lam Z ⟨ε, hεIoc⟩ φ) - (α / 2) • K_int) om
        rw [hsub2]; dsimp only [Pi.sub_apply]; rw [hsub1, hsm]
        dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact h3.trans hcg
  refine ⟨fun t ht ↦
      ((hJ.isometry _ (isLinePredictableWalshIntegrand_restrict_Iic t hH_pred)).1).ae_eq
      (hM_ae t ht).symm,
    ((hJ.isAeMartingaleOn hH_pred).mono hε.1.le le_rfl).congr_ae (fun t ht ↦ (hM_ae t ht).symm),
    ((hJ.quad_isAeMartingaleOn hH_pred).mono hε.1.le le_rfl).congr_ae (fun t ht ↦ ?_)⟩
  filter_upwards [hM_ae t ht] with om hom
  rw [shePosQuadMartingale_of_mem _ _ _ _ _ ⟨hε.1, ht.1, ht.2⟩, hom,
    narrowWedge_quad_bracket_eq hε.1 Z hφ.continuous hsupp ht.1 ht.2 om]

end NarrowWedgeMildToMartingale

end ProbabilityTheory
