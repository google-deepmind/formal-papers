/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.LevyNoise

import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMartingale
import Mathlib.Probability.Independence.Integration

/-!
# White Noise and Walsh Integral Representation for SHE Martingale Solutions

This module constructs an enlarged filtered probability space `(Ω × Ω', μ ⊗ μ', ℱ ⊗ ℱ')` carrying a
causal space-time white noise `W` and its adapted Walsh integral `J` representing every
positive-time SHE martingale solution `IsPosTimeSheMartingale μ ℱ T α lam Z`:

* `exists_lifted_walshIntegral_of_posTimeSheMartingale`: the Bertini–Giacomin / Walsh martingale
  representation theorem (handling both `lam = 0` and `lam ≠ 0` via Lévy's characterization of
  the constructed space-time white noise).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace ProbabilityTheory

section MartingaleRepresentation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {T α lam : ℝ} {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}

private abbrev splitGtT (T : ℝ) (ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if T < z.1 then ψ z else 0

private abbrev splitIocT (T : ℝ) (ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if 0 < z.1 ∧ z.1 ≤ T then ψ z else 0

private lemma memLp_splitGtT {T : ℝ} {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure) :
    MemLp (splitGtT T ψ) 2 posHalfLineSpaceTimeMeasure := by
  have hm : MeasurableSet {z : ℝ × ℝ | T < z.1} :=
    measurableSet_lt measurable_const measurable_fst
  exact (hψ.indicator hm.nullMeasurableSet).ae_eq (.of_forall fun z ↦ by
    dsimp only [splitGtT]; by_cases h : T < z.1 <;> simp [h])

private lemma memLp_splitIocT {T : ℝ} {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure) :
    MemLp (splitIocT T ψ) 2 posHalfLineSpaceTimeMeasure := by
  have hm : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ z.1 ≤ T} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  exact (hψ.indicator hm.nullMeasurableSet).ae_eq (.of_forall fun z ↦ by
    dsimp only [splitIocT]; by_cases h : 0 < z.1 ∧ z.1 ≤ T <;> simp [h])

private abbrev splitDetSub [IsProbabilityMeasure μ] (ℱ : Filtration ℝ mΩ) (T : ℝ)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure) :
    lineWalshPredictableSubspace μ ℱ T :=
  let hpred := isLinePredictableWalshIntegrand_of_det (μ := μ) (ℱ := ℱ) (T := T)
    (memLp_splitIocT hψ) (fun _ hz ↦ ite_eq_right fun h ↦ hz (mem_Ioc.mpr h))
  ⟨hpred.memLp.toLp _, hpred.choose_spec⟩

private lemma splitDetSub_coeFn_ae [IsProbabilityMeasure μ] (ℱ : Filtration ℝ mΩ) (T : ℝ)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure) :
    ((splitDetSub (μ := μ) ℱ T hψ).val : (ℝ × ℝ) × Ω → ℝ) =ᵐ[posHalfLineSpaceTimeMeasure.prod μ]
      fun p ↦ splitIocT T ψ p.1 :=
  (isLinePredictableWalshIntegrand_of_det (μ := μ) (ℱ := ℱ) (T := T)
    (memLp_splitIocT hψ) (fun _ hz ↦ ite_eq_right fun h ↦ hz (mem_Ioc.mpr h))).memLp.coeFn_toLp

private abbrev splitUNZ [IsProbabilityMeasure μ] (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    (hlam : lam ≠ 0) {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure) :
    orthoSubspace hZ :=
  ⟨walshMulBddL2 (memLp_top_posIndNZ (μ := μ) (T := T) hZ.measurable)
      (splitDetSub (μ := μ) ℱ T hψ).val,
    walshMulBddL2_posIndNZ_mem_orthoSubspace hZ hlam (splitDetSub (μ := μ) ℱ T hψ).property⟩

private abbrev splitUZ0 [IsProbabilityMeasure μ] (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure) :
    lineWalshPredictableSubspace μ ℱ T :=
  ⟨walshMulBddL2 (memLp_top_posIndZ0 (μ := μ) (T := T) hZ.measurable)
      (splitDetSub (μ := μ) ℱ T hψ).val,
    walshMulBddL2_posIndZ0_mem_predictable hZ (splitDetSub (μ := μ) ℱ T hψ).property⟩

/-- Identifies the Walsh integral `J` of a split white noise `W = I_o ∘ Mnz + I_w ∘ Mz0` on
predictable integrands and concludes the martingale representation for all $C_c^\infty(\mathbb{R})$
test functions on $[a, b] \subseteq (0, T]$. -/
private lemma walshIntegral_rep_of_split [IsProbabilityMeasure μ]
    {Ω' : Type*} [mΩ' : MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {ℱ' : Filtration ℝ mΩ'}
    {W' : (ℝ × ℝ → ℝ) → Ω' → ℝ} {J' : (ℝ × ℝ → Ω × Ω' → ℝ) → Ω × Ω' → ℝ}
    (hJ' : IsLineWalshIntegralFor (μ.prod μ') (prodFiltration ℱ ℱ') T (fun ψ p ↦ W' ψ p.2) J')
    {W : (ℝ × ℝ → ℝ) → Ω × Ω' → ℝ} {J : (ℝ × ℝ → Ω × Ω' → ℝ) → Ω × Ω' → ℝ}
    (hJ : IsLineWalshIntegralFor (μ.prod μ') (prodFiltration ℱ ℱ') T W J)
    (hlam : lam ≠ 0) (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    (hW_split : ∀ (a b : ℝ) (ha : 0 < a) (_ : a < b) (hb : b ≤ T) (φ : ℝ → ℝ)
      (hφ : MemLp φ 2 (volume : Measure ℝ)),
      let μp := μ.prod μ'
      let ℱp := prodFiltration ℱ ℱ'
      let hZp := hZ.prod_fst (μ' := μ') (ℱ' := ℱ')
      let ψab : ℝ × ℝ → ℝ := fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0
      let hpred := isLinePredictableWalshIntegrand_of_det (μ := μp) (ℱ := ℱp) (T := T)
        (memLp_two_rect_spaceTime (a := a) (b := b) hφ)
        (fun _ hz ↦ ite_eq_right fun h ↦ hz ⟨ha.trans h.1, h.2.trans hb⟩)
      let d : lineWalshPredictableSubspace μp ℱp T := ⟨hpred.memLp.toLp _, hpred.choose_spec⟩
      let uNZ : orthoSubspace hZp :=
        ⟨walshMulBddL2 (memLp_top_posIndNZ (μ := μp) (T := T) hZp.measurable) d.val,
          walshMulBddL2_posIndNZ_mem_orthoSubspace hZp hlam d.property⟩
      let uZ0 : lineWalshPredictableSubspace μp ℱp T :=
        ⟨walshMulBddL2 (memLp_top_posIndZ0 (μ := μp) (T := T) hZp.measurable) d.val,
          walshMulBddL2_posIndZ0_mem_predictable hZp d.property⟩
      W ψab =ᵐ[μp] fun p ↦ (orthoIntegralIsometry hZp uNZ) p + (hJ'.toLpIsometry uZ0) p) :
    ∀ (a b : ℝ) (ha : 0 < a) (_ : a ≤ b) (hb : b ≤ T) (φ : ℝ → ℝ)
      (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ),
      let H : ℝ × ℝ → Ω × Ω' → ℝ := fun z p ↦
        if h : z.1 ∈ Ioc a b then lam * Z p.1 ⟨z.1, ha.trans h.1, h.2.trans hb⟩ z.2 * φ z.2
        else 0
      IsLinePredictableWalshIntegrand (μ.prod μ') (prodFiltration ℱ ℱ') T H ∧
      shePosLinearMartingale α a (fun p : Ω × Ω' ↦ Z p.1) φ b =ᵐ[μ.prod μ'] J H := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  let ν : Measure (ℝ × ℝ) := posHalfLineSpaceTimeMeasure
  let μp : Measure (Ω × Ω') := μ.prod μ'
  let ℱp : Filtration ℝ (mΩ.prod mΩ') := prodFiltration ℱ ℱ'
  let Zp : Ω × Ω' → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun p ↦ Z p.1
  let hZp : IsPosTimeSheMartingale μp ℱp T α lam Zp := hZ.prod_fst (μ' := μ') (ℱ' := ℱ')
  let P := lineWalshPredictableSubspace μp ℱp T
  let I_o := orthoIntegralIsometry hZp
  let I_w := hJ'.toLpIsometry
  let Mnz := walshMulBddL2 (memLp_top_posIndNZ (μ := μp) (T := T) hZp.measurable)
  let Mz0 := walshMulBddL2 (memLp_top_posIndZ0 (μ := μp) (T := T) hZp.measurable)
  let Tnz : P →L[ℝ] orthoSubspace hZp :=
    ContinuousLinearMap.codRestrict (Mnz.comp P.subtypeL) (orthoSubspace hZp)
      (fun u ↦ walshMulBddL2_posIndNZ_mem_orthoSubspace hZp hlam u.property)
  let Tz0 : P →L[ℝ] P :=
    ContinuousLinearMap.codRestrict (Mz0.comp P.subtypeL) P
      (fun u ↦ walshMulBddL2_posIndZ0_mem_predictable hZp u.property)
  let L₁ : P →L[ℝ] Lp ℝ 2 μp := hJ.toLpIsometry.toContinuousLinearMap
  let L₂ : P →L[ℝ] Lp ℝ 2 μp :=
    (I_o.toContinuousLinearMap.comp Tnz) + (I_w.toContinuousLinearMap.comp Tz0)
  have hL_eq : ∀ u : P, L₁ u = L₂ u := by
    let K : Submodule ℝ (Lp ℝ 2 (ν.prod μp)) :=
      { carrier := {x | ∃ hx : x ∈ P, L₁ ⟨x, hx⟩ = L₂ ⟨x, hx⟩}
        zero_mem' := ⟨P.zero_mem, by change L₁ 0 = L₂ 0; rw [map_zero, map_zero]⟩
        add_mem' := fun {x₁ x₂} ⟨hx₁, h1⟩ ⟨hx₂, h2⟩ ↦
          ⟨P.add_mem hx₁ hx₂, by
            change L₁ (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩) = L₂ (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩)
            rw [map_add, map_add, h1, h2]⟩
        smul_mem' := fun c {x} ⟨hx, h1⟩ ↦
          ⟨P.smul_mem c hx, by
            change L₁ (c • ⟨x, hx⟩) = L₂ (c • ⟨x, hx⟩)
            rw [map_smul, map_smul, h1]⟩ }
    have hK_closed : IsClosed (K : Set (Lp ℝ 2 (ν.prod μp))) := by
      have hP_closed : IsClosed (P : Set (Lp ℝ 2 (ν.prod μp))) :=
        Submodule.isClosed_topologicalClosure _
      rw [← isSeqClosed_iff_isClosed]
      intro seq lim hmem htend
      have hlimP : lim ∈ P := hP_closed.mem_of_tendsto htend (.of_forall fun n ↦ (hmem n).1)
      refine ⟨hlimP, ?_⟩
      have hsub_tend : Tendsto (fun n ↦ (⟨seq n, (hmem n).1⟩ : P)) atTop (𝓝 ⟨lim, hlimP⟩) :=
        tendsto_subtype_rng.mpr htend
      exact tendsto_nhds_unique (L₁.continuous.continuousAt.tendsto.comp hsub_tend)
        ((L₂.continuous.continuousAt.tendsto.comp hsub_tend).congr fun n ↦ ((hmem n).2).symm)
    have hP_le : P ≤ K := mem_closed_submodule_of_niceRect hK_closed fun a b ha hab hb φ hφ hsupp
        Y hYm hYinf ↦ by
      have hφ_lp : MemLp φ 2 (volume : Measure ℝ) :=
        hφ.continuous.memLp_of_hasCompactSupport hsupp
      have hpred := isLinePredictableWalshIntegrand_of_rect ha.le hab.le hb hφ_lp hYm hYinf
      have huP : (memLp_two_rect_prod hφ_lp hYinf).toLp
          (fun p : (ℝ × ℝ) × Ω × Ω' ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) ∈ P :=
        hpred.choose_spec
      refine ⟨huP, ?_⟩
      let u : P := ⟨(memLp_two_rect_prod hφ_lp hYinf).toLp _, huP⟩
      let ψab : ℝ × ℝ → ℝ := fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0
      let hdet_pred := isLinePredictableWalshIntegrand_of_det (μ := μp) (ℱ := ℱp) (T := T)
        (memLp_two_rect_spaceTime (a := a) (b := b) hφ_lp)
        (fun _ hz ↦ ite_eq_right fun h ↦ hz ⟨ha.trans h.1, h.2.trans hb⟩)
      let d : P := ⟨hdet_pred.memLp.toLp _, hdet_pred.choose_spec⟩
      let uNZ : orthoSubspace hZp :=
        ⟨Mnz d.val, walshMulBddL2_posIndNZ_mem_orthoSubspace hZp hlam d.property⟩
      let uZ0 : P := ⟨Mz0 d.val, walshMulBddL2_posIndZ0_mem_predictable hZp d.property⟩
      have hd_coe : (d.val : (ℝ × ℝ) × Ω × Ω' → ℝ) =ᵐ[ν.prod μp] fun p ↦ ψab p.1 :=
        hdet_pred.memLp.coeFn_toLp
      have hTnz_eq : Tnz u =
          ⟨walshMulBddL2 (memLp_top_Ioi_mul_spaceTime (μ := μp) a hYinf) uNZ.val,
            walshMulBddL2_Ioi_mul_mem_orthoSubspace hZp hYm hYinf uNZ⟩ := by
        refine Subtype.ext (Lp.ext ?_)
        filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_posIndNZ (μ := μp) (T := T)
            hZp.measurable) u.val,
          (memLp_two_rect_prod (a := a) (b := b) hφ_lp hYinf).coeFn_toLp,
          walshMulBddL2_coeFn_ae (memLp_top_Ioi_mul_spaceTime (μ := μp) a hYinf) uNZ.val,
          walshMulBddL2_coeFn_ae (memLp_top_posIndNZ (μ := μp) (T := T) hZp.measurable) d.val,
          hd_coe] with q h1 h2 h3 h4 h5
        change ((Mnz u.val : Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) q =
          ((walshMulBddL2 _ uNZ.val : Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) q
        rw [h1, show (u.val : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _ from h2, h3, h4, h5]
        dsimp only [ψab]
        by_cases h1q : a < q.1.1 ∧ q.1.1 ≤ b
        · simp only [ite_eq_left h1q, ite_eq_left h1q.1]; ring
        · by_cases haq : a < q.1.1
          · have hnb : ¬ q.1.1 ≤ b := fun hb' ↦ h1q ⟨haq, hb'⟩
            simp [haq, hnb]
          · simp [haq]
      have hIoi_uNZ : (⟨walshMulBddL2 (memLp_top_Ioi_spaceTime (μ := μp) a) uNZ.val,
          walshMulBddL2_Ioi_mem_orthoSubspace hZp a uNZ⟩ : orthoSubspace hZp) = uNZ := by
        refine Subtype.ext (Lp.ext ?_)
        filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Ioi_spaceTime (μ := μp) a) uNZ.val,
          walshMulBddL2_coeFn_ae (memLp_top_posIndNZ (μ := μp) (T := T) hZp.measurable) d.val,
          hd_coe] with q h1 h2 h3
        change ((walshMulBddL2 _ uNZ.val : Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _
        rw [h1, h2, h3]; dsimp only [ψab]; by_cases haq : a < q.1.1 <;> simp [haq]
      have hIo_Tnz : (I_o (Tnz u) : Ω × Ω' → ℝ) =ᵐ[μp] fun p ↦ Y p * (I_o uNZ) p := by
        rw [hTnz_eq, orthoIntegralIsometry_Ioi_mul hZp hYm hYinf uNZ, hIoi_uNZ]
        exact walshMulBddL2_coeFn_ae hYinf (I_o uNZ)
      have hpredZ0 := isLinePredictableWalshIntegrand_curry_coe uZ0
      have hpredZ0_Y := isLinePredictableWalshIntegrand_mul_future_bounded ha.le hYm hYinf hpredZ0
      have hpredZ0_1 := isLinePredictableWalshIntegrand_restrict_Ioi a hpredZ0
      have hTz0_eq : Tz0 u = ⟨hpredZ0_Y.memLp.toLp _, hpredZ0_Y.choose_spec⟩ := by
        refine Subtype.ext (Lp.ext ?_)
        filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_posIndZ0 (μ := μp) (T := T)
            hZp.measurable) u.val,
          (memLp_two_rect_prod (a := a) (b := b) hφ_lp hYinf).coeFn_toLp,
          hpredZ0_Y.memLp.coeFn_toLp,
          walshMulBddL2_coeFn_ae (memLp_top_posIndZ0 (μ := μp) (T := T) hZp.measurable) d.val,
          hd_coe] with q h1 h2 h3 h4 h5
        change ((Mz0 u.val : Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _
        rw [h1, show (u.val : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _ from h2, h3]
        dsimp only [Function.uncurry, Function.curry]
        rw [h4, h5]; dsimp only [ψab]
        by_cases h1q : a < q.1.1 ∧ q.1.1 ≤ b
        · simp only [ite_eq_left h1q, ite_eq_left h1q.1]; ring
        · by_cases haq : a < q.1.1
          · have hnb : ¬ q.1.1 ≤ b := fun hb' ↦ h1q ⟨haq, hb'⟩
            simp [haq, hnb]
          · simp [haq]
      have hZ0_1_eq : uZ0 = ⟨hpredZ0_1.memLp.toLp _, hpredZ0_1.choose_spec⟩ := by
        refine Subtype.ext (Lp.ext ?_)
        filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_posIndZ0 (μ := μp) (T := T)
            hZp.measurable) d.val, hd_coe, hpredZ0_1.memLp.coeFn_toLp] with q h1 h2 h3
        change (uZ0.val : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _
        rw [h3]; dsimp only [Function.uncurry, Function.curry]
        by_cases haq : a < q.1.1
        · rw [ite_eq_left haq]
        · rw [ite_eq_right haq, h1, h2]; simp [ψab, haq]
      have hIw_Tz0 : (I_w (Tz0 u) : Ω × Ω' → ℝ) =ᵐ[μp] fun p ↦ Y p * (I_w uZ0) p := by
        rw [hTz0_eq]
        have hI_uZ0 : (I_w uZ0 : Ω × Ω' → ℝ) =ᵐ[μp]
            J' (fun z om ↦ if a < z.1 then Function.curry (uZ0.val : _) z om else 0) := by
          conv_lhs => rw [hZ0_1_eq]
          exact hJ'.toLpIsometry_coeFn_ae hpredZ0_1.memLp hpredZ0_1.choose_spec
        filter_upwards [hJ'.toLpIsometry_coeFn_ae hpredZ0_Y.memLp hpredZ0_Y.choose_spec,
          hJ'.mul_future_bounded_ae_eq ha.le hYm hYinf hpredZ0, hI_uZ0] with p h1 h2 h3
        rw [h1, h2, h3]
      refine Lp.ext ?_
      filter_upwards [hJ.toLpIsometry_coeFn_ae (H := fun z p ↦
            if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y p else 0) hpred.memLp huP,
        hJ.rect_eq a b ha.le hab.le hb φ hφ_lp Y hYm hYinf,
        hW_split a b ha hab hb φ hφ_lp,
        Lp.coeFn_add (I_o (Tnz u)) (I_w (Tz0 u)), hIo_Tnz, hIw_Tz0]
        with p h1 h2 h3 h4 h5 h6
      have h1' : (hJ.toLpIsometry u : Ω × Ω' → ℝ) p =
          J (fun z p ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y p else 0) p := h1
      change (hJ.toLpIsometry u : Ω × Ω' → ℝ) p = ((I_o (Tnz u) + I_w (Tz0 u) : Lp ℝ 2 μp) :
        Ω × Ω' → ℝ) p
      rw [h1', h2, h3, h4, Pi.add_apply, h5, h6]
      ring
    exact fun u ↦ (hP_le u.property).2
  intro a b ha hab hb φ hφ hsupp
  let g : OrthoGen μp ℱp T α lam Zp :=
    ⟨a, b, ha, hab, hb, φ, hφ, hsupp, fun _ ↦ 1, measurable_const, memLp_const 1⟩
  have hgP : g.toLp hZp ∈ P := orthoGen_mem_predictable hZp g
  let H : ℝ × ℝ → Ω × Ω' → ℝ := fun z p ↦
    if h : z.1 ∈ Ioc a b then lam * Z p.1 ⟨z.1, ha.trans h.1, h.2.trans hb⟩ z.2 * φ z.2 else 0
  have hH_eq : Function.uncurry H = g.fn := by
    ext p; dsimp only [Function.uncurry, H]; rw [OrthoGen.fn_def]; dsimp only [g, Zp]
    by_cases hp : p.1.1 ∈ Ioc a b <;> simp [hp]
  have hH_lp : MemLp (Function.uncurry H) 2 (ν.prod μp) := by rw [hH_eq]; exact g.fnMemLp hZp
  have hH_toLp : hH_lp.toLp (Function.uncurry H) = g.toLp hZp := by
    refine Lp.ext ?_
    filter_upwards [hH_lp.coeFn_toLp, (g.fnMemLp hZp).coeFn_toLp] with p h1 h2
    rw [h1, show (g.toLp hZp) p = g.fn p from h2, hH_eq]
  have hH_pred : IsLinePredictableWalshIntegrand μp ℱp T H := ⟨hH_lp, hH_toLp ▸ hgP⟩
  refine ⟨hH_pred, ?_⟩
  let u : P := ⟨g.toLp hZp, hgP⟩
  have hTnz_u : Tnz u = g.toSub hZp := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_posIndNZ (μ := μp) (T := T) hZp.measurable)
        u.val, (g.fnMemLp hZp).coeFn_toLp] with p h1 h2
    change ((Mnz (g.toLp hZp) : Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) p =
      (g.toLp hZp : (ℝ × ℝ) × Ω × Ω' → ℝ) p
    rw [h1, show (g.toLp hZp) p = g.fn p from h2, posIndNZ_def, OrthoGen.fn_def]
    by_cases hp : p.1.1 ∈ Ioc a b
    · rw [dite_eq_left hp]
      have hpe : posEvalZ T Zp p = Zp p.2 ⟨p.1.1, ha.trans hp.1, hp.2.trans hb⟩ p.1.2 := by
        rw [posEvalZ_def, dite_eq_left ⟨ha.trans hp.1, hp.2.trans hb⟩]
      by_cases hz : posEvalZ T Zp p = 0
      · rw [ite_eq_right (not_not.mpr hz), zero_mul, ← hpe, hz, mul_zero, zero_mul, zero_mul]
      · rw [ite_eq_left hz, one_mul]
    · rw [dite_eq_right hp, mul_zero]
  have hTz0_u : Tz0 u = 0 := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_posIndZ0 (μ := μp) (T := T) hZp.measurable)
        u.val, (g.fnMemLp hZp).coeFn_toLp, Lp.coeFn_zero ℝ 2 (ν.prod μp)] with p h1 h2 h0
    change ((Mz0 (g.toLp hZp) : Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) p =
      ((0 : Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) p
    rw [h1, show (g.toLp hZp) p = g.fn p from h2, h0, Pi.zero_apply, posIndZ0_def, OrthoGen.fn_def]
    by_cases hp : p.1.1 ∈ Ioc a b
    · rw [dite_eq_left hp]
      have hpe : posEvalZ T Zp p = Zp p.2 ⟨p.1.1, ha.trans hp.1, hp.2.trans hb⟩ p.1.2 := by
        rw [posEvalZ_def, dite_eq_left ⟨ha.trans hp.1, hp.2.trans hb⟩]
      by_cases hz : posEvalZ T Zp p = 0
      · rw [ite_eq_left hz, one_mul, ← hpe, hz, mul_zero, zero_mul, zero_mul]
      · rw [ite_eq_right hz, zero_mul]
    · rw [dite_eq_right hp, mul_zero]
  have hLu : hJ.toLpIsometry u = I_o (g.toSub hZp) := by
    have h1 := hL_eq u
    change hJ.toLpIsometry u = I_o (Tnz u) + I_w (Tz0 u) at h1
    rw [h1, hTnz_u, hTz0_u, map_zero, add_zero]
  have hJ_u : (hJ.toLpIsometry u : Ω × Ω' → ℝ) =ᵐ[μp] J H := by
    have hu_eq : u = ⟨hH_lp.toLp (Function.uncurry H), hH_toLp ▸ hgP⟩ := Subtype.ext hH_toLp.symm
    rw [hu_eq]; exact hJ.toLpIsometry_coeFn_ae hH_lp (hH_toLp ▸ hgP)
  filter_upwards [orthoIntegralIsometry_coeFn_gen hZp g, hJ_u] with p h1 h2
  rw [← h2, hLu]; dsimp only [I_o]; rw [h1, OrthoGen.val_def]; dsimp only [g, Zp]; rw [one_mul]

/-- Lévy one-step conditional characteristic function on space-time rectangles `(s, t] × φ`
for the split white noise `W = I_o ∘ Mnz + I_w ∘ Mz0 + W' ∘ 1_{(T, ∞)}`. -/
private lemma splitNoise_rect_condCharFun [IsProbabilityMeasure μ]
    {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {ℱ' : Filtration ℝ mΩ'} {W' : (ℝ × ℝ → ℝ) → Ω' → ℝ}
    (hT : 0 < T) (hlam : lam ≠ 0) (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    (hW' : IsLineSpaceTimeWhiteNoise μ' W') (hW'm : ∀ ψ, Measurable (W' ψ))
    (hcausal' : ∀ t : ℝ, 0 ≤ t → ∀ ψ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → Measurable[ℱ' t] (W' ψ))
    (hind' : ∀ t : ℝ, 0 ≤ t → ∀ ψ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) →
        Indep (MeasurableSpace.comap (W' ψ) inferInstance) (ℱ' t) μ')
    (hWlift : IsLineSpaceTimeWhiteNoise (μ.prod μ') (fun ψ p ↦ W' ψ p.2))
    (hind_lift : ∀ t : ℝ, 0 ≤ t → ∀ ψ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) →
        Indep (MeasurableSpace.comap (fun p : Ω × Ω' ↦ W' ψ p.2) inferInstance)
          (prodFiltration ℱ ℱ' t) (μ.prod μ'))
    {J' : (ℝ × ℝ → Ω × Ω' → ℝ) → Ω × Ω' → ℝ}
    (hJ' : IsLineWalshIntegralFor (μ.prod μ') (prodFiltration ℱ ℱ') T (fun ψ p ↦ W' ψ p.2) J')
    {W : (ℝ × ℝ → ℝ) → Ω × Ω' → ℝ}
    (hW_ae : ∀ {ψ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure),
      W ψ =ᵐ[μ.prod μ'] fun p ↦
        (orthoIntegralIsometry (hZ.prod_fst (μ' := μ') (ℱ' := ℱ'))
          (splitUNZ (hZ.prod_fst (μ' := μ') (ℱ' := ℱ')) hlam hψ)) p +
        (hJ'.toLpIsometry (splitUZ0 (hZ.prod_fst (μ' := μ') (ℱ' := ℱ')) hψ)) p +
        W' (splitGtT T ψ) p.2)
    (hW_lp : ∀ ψ, MemLp (W ψ) 2 (μ.prod μ'))
    (hW_zero : W 0 =ᵐ[μ.prod μ'] 0)
    (hW_add : ∀ ψ₁ ψ₂, MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure →
      MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure → W (ψ₁ + ψ₂) =ᵐ[μ.prod μ'] W ψ₁ + W ψ₂)
    (hW_smul : ∀ (c : ℝ) ψ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      W (c • ψ) =ᵐ[μ.prod μ'] c • W ψ)
    (hW_sq : ∀ ψ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      ∫ p, W ψ p ^ 2 ∂(μ.prod μ') = ∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure)
    (hcausal_W : ∀ t : ℝ, 0 ≤ t → ∀ ψ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → ∃ Y, Measurable[prodFiltration ℱ ℱ' t] Y ∧
        W ψ =ᵐ[μ.prod μ'] Y)
    (hIw_fut_orth : ∀ (v : lineWalshPredictableSubspace (μ.prod μ') (prodFiltration ℱ ℱ') T)
      (Y : Ω × Ω' → ℝ), Measurable[prodFiltration ℱ ℱ' T] Y → MemLp Y ⊤ (μ.prod μ') →
      ∀ (χ : ℝ × ℝ → ℝ), MemLp χ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, z.1 ≤ T → χ z = 0) →
      ∫ p, (Y p * (hJ'.toLpIsometry v) p) * W' χ p.2 ∂(μ.prod μ') = 0) :
    ∀ (s t : ℝ), 0 ≤ s → s ≤ t → ∀ φ : ℝ → ℝ, MemLp φ 2 (volume : Measure ℝ) →
      ∀ (Y : Ω × Ω' → ℂ) (CY : ℝ), Measurable[prodFiltration ℱ ℱ' s] Y → (∀ p, ‖Y p‖ ≤ CY) →
      let ψ : ℝ × ℝ → ℝ := fun z ↦ if s < z.1 ∧ z.1 ≤ t then φ z.2 else 0
      ∫ p, Y p * Complex.exp (Complex.I * (W ψ p : ℂ)) ∂(μ.prod μ') =
        (∫ p, Y p ∂(μ.prod μ')) *
          Complex.exp (-(1 / 2 : ℂ) * ((∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure : ℝ) : ℂ)) := by
  classical
  let μp : Measure (Ω × Ω') := μ.prod μ'
  let ℱp : Filtration ℝ (mΩ.prod mΩ') := prodFiltration ℱ ℱ'
  let Zp : Ω × Ω' → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun p ↦ Z p.1
  let hZp : IsPosTimeSheMartingale μp ℱp T α lam Zp := hZ.prod_fst (μ' := μ') (ℱ' := ℱ')
  let ν : Measure (ℝ × ℝ) := posHalfLineSpaceTimeMeasure
  let P := lineWalshPredictableSubspace μp ℱp T
  let I_o := orthoIntegralIsometry hZp
  let I_w := hJ'.toLpIsometry
  let ψGtT := splitGtT T
  let hψGtT_lp : ∀ {ψ}, MemLp ψ 2 ν → MemLp (ψGtT ψ) 2 ν := fun hψ ↦ memLp_splitGtT hψ
  let ψIocT := splitIocT T
  let detSub : ∀ {ψ : ℝ × ℝ → ℝ}, MemLp ψ 2 ν → P := fun hψ ↦ splitDetSub (μ := μp) ℱp T hψ
  let hdet_coe : ∀ {ψ} (hψ : MemLp ψ 2 ν),
      ((detSub hψ).val : (ℝ × ℝ) × Ω × Ω' → ℝ) =ᵐ[ν.prod μp] fun p ↦ ψIocT ψ p.1 :=
    fun hψ ↦ splitDetSub_coeFn_ae (μ := μp) ℱp T hψ
  let uNZ : ∀ {ψ : ℝ × ℝ → ℝ}, MemLp ψ 2 ν → orthoSubspace hZp := fun hψ ↦ splitUNZ hZp hlam hψ
  let uZ0 : ∀ {ψ : ℝ × ℝ → ℝ}, MemLp ψ 2 ν → P := fun hψ ↦ splitUZ0 hZp hψ
  intro s t hs hst φ hφ Y CY hYm hYbd ψ
  have hψ_lp : MemLp ψ 2 ν := memLp_two_rect_spaceTime hφ
  let σsq : ℝ := ∫ y : ℝ, φ y ^ 2
  have hσsq_nn : 0 ≤ σsq := integral_nonneg fun _ ↦ sq_nonneg _
  have hψ_sq : ∫ z, ψ z ^ 2 ∂ν = (t - s) * σsq := by
    have hrew : (fun z : ℝ × ℝ ↦ ψ z ^ 2) =
        fun z ↦ (Ioc s t).indicator (fun _ ↦ (1 : ℝ)) z.1 * φ z.2 ^ 2 := by
      ext z; dsimp only [ψ]
      by_cases h : z.1 ∈ Ioc s t
      · rw [ite_eq_left (mem_Ioc.mp h), indicator_of_mem h, one_mul]
      · rw [ite_eq_right (fun hc ↦ h (mem_Ioc.mpr hc)), indicator_of_notMem h, zero_mul,
          zero_pow two_ne_zero]
    dsimp only [ν, σsq]
    rw [hrew, posHalfLineSpaceTimeMeasure_def,
      integral_prod_mul (f := (Ioc s t).indicator (fun _ ↦ (1 : ℝ))) (g := fun y ↦ φ y ^ 2),
      integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real_def,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs)),
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hst), smul_eq_mul, mul_one]
  by_cases hσ0 : σsq = 0
  · have hψ_sq0 : ∫ z, ψ z ^ 2 ∂ν = 0 := by rw [hψ_sq, hσ0, mul_zero]
    have hW0 : W ψ =ᵐ[μp] 0 := by
      have h0 : ∫ p, W ψ p ^ 2 ∂μp = 0 := (hW_sq ψ hψ_lp).trans hψ_sq0
      exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (hW_lp ψ).integrable_sq).mp h0).mono fun p hp ↦ sq_eq_zero_iff.mp hp
    have hae : (fun p ↦ Y p * Complex.exp (Complex.I * (W ψ p : ℂ))) =ᵐ[μp] Y := by
      filter_upwards [hW0] with p hp; simp [hp]
    rw [integral_congr_ae hae, hψ_sq0]; simp [μp]
  · have hσ_pos : 0 < √σsq := Real.sqrt_pos.mpr (lt_of_le_of_ne hσsq_nn (Ne.symm hσ0))
    let φ₀ : ℝ → ℝ := fun y ↦ (√σsq)⁻¹ * φ y
    have hφ₀_lp : MemLp φ₀ 2 (volume : Measure ℝ) := hφ.const_mul _
    have hφ₀_sq : ∫ y : ℝ, φ₀ y ^ 2 = 1 := by
      have hrew : (fun y : ℝ ↦ φ₀ y ^ 2) = fun y ↦ ((√σsq)⁻¹ ^ 2) * φ y ^ 2 := by
        ext y; dsimp only [φ₀]; ring
      rw [hrew, integral_const_mul, inv_pow, Real.sq_sqrt hσsq_nn]
      exact inv_mul_cancel₀ hσ0
    let rect : ℝ≥0 → ℝ × ℝ → ℝ := fun r z ↦ if 0 < z.1 ∧ z.1 ≤ (r : ℝ) then φ₀ z.2 else 0
    have hrect_lp : ∀ r : ℝ≥0, MemLp (rect r) 2 ν := fun r ↦ memLp_two_rect_spaceTime hφ₀_lp
    let rT : ℝ≥0 := ⟨T, hT.le⟩
    have hrT_val : (rT : ℝ) = T := rfl
    obtain ⟨B₁, hB₁c, hB₁m, hB₁ae⟩ := exists_continuous_mod_ortho_time hZp (uNZ (hrect_lp rT))
    obtain ⟨B₂, hB₂c, hB₂m, hB₂ae⟩ :=
      exists_continuous_mod_walsh_time hW' hW'm hJ' (uZ0 (hrect_lp rT))
    obtain ⟨X₃, hX₃c, hX₃m, hX₃ae⟩ := exists_continuous_mod_whiteNoise_time hW' hW'm hφ₀_lp
    let B₃ : ℝ≥0 → Ω × Ω' → ℝ := fun r p ↦ X₃ (max r rT) p.2 - X₃ rT p.2
    let B : ℝ≥0 → Ω × Ω' → ℝ := fun r p ↦ B₁ r p + B₂ r p + B₃ r p
    have hBc : ∀ p, Continuous (fun r : ℝ≥0 ↦ B r p) := fun p ↦
      ((hB₁c p).add (hB₂c p)).add (((hX₃c p.2).comp (continuous_id.max continuous_const)).sub
        continuous_const)
    have hBm : ∀ r : ℝ≥0, Measurable (B r) := fun r ↦
      ((hB₁m r).add (hB₂m r)).add (((hX₃m (max r rT)).comp measurable_snd).sub
        ((hX₃m rT).comp measurable_snd))
    -- B r agrees a.e. with W (rect r) for all r : ℝ≥0
    have hB_ae_W : ∀ r : ℝ≥0, B r =ᵐ[μp] W (rect r) := fun r ↦ by
      have hunz_r : (⟨walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μp) (r : ℝ))
            (uNZ (hrect_lp rT)).val,
          walshMulBddL2_Iic_mem_orthoSubspace hZp (r : ℝ) (uNZ (hrect_lp rT))⟩ :
          orthoSubspace hZp) = uNZ (hrect_lp r) := by
        refine Subtype.ext (Lp.ext ?_)
        filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := μp) (r : ℝ))
            (uNZ (hrect_lp rT)).val,
          walshMulBddL2_coeFn_ae (memLp_top_posIndNZ (μ := μp) (T := T) hZp.measurable)
            (detSub (hrect_lp rT)).val,
          walshMulBddL2_coeFn_ae (memLp_top_posIndNZ (μ := μp) (T := T) hZp.measurable)
            (detSub (hrect_lp r)).val,
          hdet_coe (hrect_lp rT), hdet_coe (hrect_lp r)] with q h1 h2 h3 h4 h5
        change ((walshMulBddL2 _ (uNZ (hrect_lp rT)).val : Lp ℝ 2 (ν.prod μp)) :
          (ℝ × ℝ) × Ω × Ω' → ℝ) q = _
        rw [h1]; dsimp only [uNZ]; rw [h2, h3, h4, h5]; dsimp only [ψIocT, rect]; rw [hrT_val]
        by_cases h0 : 0 < q.1.1 <;> by_cases hT' : q.1.1 ≤ T <;>
          by_cases hr' : q.1.1 ≤ (r : ℝ) <;> simp [h0, hT', hr']
      have huz0_r : (⟨walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μp) (r : ℝ))
            (uZ0 (hrect_lp rT)).val,
          walshMulBddL2_Iic_mem_predictable (r : ℝ) (uZ0 (hrect_lp rT))⟩ : P) =
          uZ0 (hrect_lp r) := by
        refine Subtype.ext (Lp.ext ?_)
        filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := μp) (r : ℝ))
            (uZ0 (hrect_lp rT)).val,
          walshMulBddL2_coeFn_ae (memLp_top_posIndZ0 (μ := μp) (T := T) hZp.measurable)
            (detSub (hrect_lp rT)).val,
          walshMulBddL2_coeFn_ae (memLp_top_posIndZ0 (μ := μp) (T := T) hZp.measurable)
            (detSub (hrect_lp r)).val,
          hdet_coe (hrect_lp rT), hdet_coe (hrect_lp r)] with q h1 h2 h3 h4 h5
        change ((walshMulBddL2 _ (uZ0 (hrect_lp rT)).val : Lp ℝ 2 (ν.prod μp)) :
          (ℝ × ℝ) × Ω × Ω' → ℝ) q = _
        rw [h1]; dsimp only [uZ0]; rw [h2, h3, h4, h5]; dsimp only [ψIocT, rect]; rw [hrT_val]
        by_cases h0 : 0 < q.1.1 <;> by_cases hT' : q.1.1 ≤ T <;>
          by_cases hr' : q.1.1 ≤ (r : ℝ) <;> simp [h0, hT', hr']
      have hB3_ae : B₃ r =ᵐ[μp] fun p ↦ W' (ψGtT (rect r)) p.2 := by
        have hqmp := measurePreserving_snd (μ := μ) (ν := μ') |>.quasiMeasurePreserving
        have hW_sub' := hW'.map_sub (hrect_lp (max r rT)) (hrect_lp rT)
        have hW_eq' : W' (rect (max r rT) - rect rT) =ᵐ[μ'] W' (ψGtT (rect r)) :=
          hW'.ae_eq_of_ae_eq ((hrect_lp (max r rT)).sub (hrect_lp rT))
            (hψGtT_lp (hrect_lp r)) (.of_forall fun z ↦ by
              dsimp only [Pi.sub_apply, rect, ψGtT, rT]
              change (if 0 < z.1 ∧ z.1 ≤ max (r : ℝ) T then φ₀ z.2 else 0) -
                  (if 0 < z.1 ∧ z.1 ≤ T then φ₀ z.2 else 0) =
                if T < z.1 then (if 0 < z.1 ∧ z.1 ≤ (r : ℝ) then φ₀ z.2 else 0) else 0
              by_cases hT' : T < z.1
              · have h0 : 0 < z.1 := hT.trans hT'
                have hmax : z.1 ≤ max (r : ℝ) T ↔ z.1 ≤ (r : ℝ) := by
                  simp [le_max_iff, not_le.mpr hT']
                by_cases hr' : z.1 ≤ (r : ℝ) <;>
                  simp [hT', h0, not_le.mpr hT', hmax, hr']
              · have hleT : z.1 ≤ T := not_lt.mp hT'
                by_cases h0 : 0 < z.1
                · simp [hT', h0, hleT, le_max_of_le_right hleT]
                · simp [hT', h0])
        filter_upwards [hqmp.ae_eq_comp (hX₃ae (max r rT)), hqmp.ae_eq_comp (hX₃ae rT),
          hqmp.ae_eq_comp hW_sub', hqmp.ae_eq_comp hW_eq'] with p h1 h2 h3 h4
        dsimp only [Function.comp_apply, Pi.sub_apply] at h1 h2 h3 h4
        dsimp only [B₃]; rw [h1, h2, ← h3]; exact h4
      filter_upwards [hB₁ae r, hB₂ae r, hB3_ae, hW_ae (hrect_lp r)] with p h1 h2 h3 h4
      dsimp only [B]; rw [h1, h2, h3, hunz_r, huz0_r, h4]
    have hBlp : ∀ r : ℝ≥0, MemLp (B r) 2 μp := fun r ↦ (hW_lp (rect r)).ae_eq (hB_ae_W r).symm
    have hB0 : B 0 =ᵐ[μp] 0 := by
      have hr0 : rect 0 = 0 := by
        ext z; dsimp only [rect, NNReal.coe_zero]; exact ite_eq_right fun h ↦ not_le.mpr h.1 h.2
      refine (hB_ae_W 0).trans ?_; rw [hr0]; exact hW_zero
    -- Helper for increments B t' - B s' for s' ≤ t'
    have hinc_ae : ∀ (s' t' : ℝ≥0), s' ≤ t' →
        let rect_st : ℝ × ℝ → ℝ := fun z ↦
          if (s' : ℝ) < z.1 ∧ z.1 ≤ (t' : ℝ) then φ₀ z.2 else 0
        (fun p ↦ B t' p - B s' p) =ᵐ[μp] W rect_st := by
      intro s' t' hst'
      let rect_st : ℝ × ℝ → ℝ := fun z ↦
        if (s' : ℝ) < z.1 ∧ z.1 ≤ (t' : ℝ) then φ₀ z.2 else 0
      have hrect_st_lp : MemLp rect_st 2 ν := memLp_two_rect_spaceTime hφ₀_lp
      have hadd_eq : rect t' = rect s' + rect_st := by
        ext z; dsimp only [Pi.add_apply, rect, rect_st]
        by_cases h1 : 0 < z.1 ∧ z.1 ≤ (s' : ℝ)
        · have h2 : 0 < z.1 ∧ z.1 ≤ (t' : ℝ) := ⟨h1.1, h1.2.trans (NNReal.coe_le_coe.mpr hst')⟩
          rw [ite_eq_left h2, ite_eq_left h1,
            ite_eq_right fun hc ↦ not_lt.mpr h1.2 hc.1, add_zero]
        · by_cases h2 : (s' : ℝ) < z.1 ∧ z.1 ≤ (t' : ℝ)
          · have h3 : 0 < z.1 ∧ z.1 ≤ (t' : ℝ) := ⟨lt_of_le_of_lt s'.coe_nonneg h2.1, h2.2⟩
            rw [ite_eq_left h3, ite_eq_right h1, ite_eq_left h2, zero_add]
          · have h3 : ¬ (0 < z.1 ∧ z.1 ≤ (t' : ℝ)) := fun h ↦
              (le_or_gt z.1 (s' : ℝ)).elim (fun hle ↦ h1 ⟨h.1, hle⟩) (fun hgt ↦ h2 ⟨hgt, h.2⟩)
            rw [ite_eq_right h3, ite_eq_right h1, ite_eq_right h2, add_zero]
      filter_upwards [hB_ae_W t', hB_ae_W s',
        hW_add (rect s') rect_st (hrect_lp s') hrect_st_lp] with p ht' hs' ha
      rw [ht', hs', hadd_eq, ha, Pi.add_apply]; ring
    -- B is a martingale on nnrealAugFiltration ℱp μp
    have hB_ce : ∀ (s' t' : ℝ≥0), s' ≤ t' → μp[B t' | ℱp (s' : ℝ)] =ᵐ[μp] B s' := by
      intro s' t' hst'
      let rect_st : ℝ × ℝ → ℝ := fun z ↦
        if (s' : ℝ) < z.1 ∧ z.1 ≤ (t' : ℝ) then φ₀ z.2 else 0
      have hrect_st_lp : MemLp rect_st 2 ν := memLp_two_rect_spaceTime hφ₀_lp
      obtain ⟨Ys, hYsm, hYsae⟩ := hcausal_W (s' : ℝ) s'.coe_nonneg (rect s') (hrect_lp s')
        (fun z hz ↦ ite_eq_right fun h ↦ not_lt.mpr h.2 hz)
      have hB_Ys : B s' =ᵐ[μp] Ys := (hB_ae_W s').trans hYsae
      refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱp.le (s' : ℝ))
        ((hBlp t').integrable one_le_two)
        (fun _ _ _ ↦ ((hBlp s').integrable one_le_two).integrableOn) (fun A hA _ ↦ ?_)
        (hYsm.stronglyMeasurable.aestronglyMeasurable.congr hB_Ys.symm)).symm
      have hdiff0 : ∫ p in A, (B t' p - B s' p) ∂μp = 0 := by
        rw [setIntegral_congr_ae (ℱp.le (s' : ℝ) A hA)
          ((hinc_ae s' t' hst').trans (hW_ae hrect_st_lp) |>.mono fun _ h _ ↦ h)]
        have hi1 : IntegrableOn (fun p ↦ (I_o (uNZ hrect_st_lp)) p) A μp :=
          ((Lp.memLp _).integrable one_le_two).integrableOn
        have hi2 : IntegrableOn (fun p ↦ (I_w (uZ0 hrect_st_lp)) p) A μp :=
          ((Lp.memLp _).integrable one_le_two).integrableOn
        have hi12 : IntegrableOn
            (fun p ↦ (I_o (uNZ hrect_st_lp)) p + (I_w (uZ0 hrect_st_lp)) p) A μp :=
          hi1.add hi2
        have hi3 : IntegrableOn (fun p : Ω × Ω' ↦ W' (ψGtT rect_st) p.2) A μp :=
          ((hWlift.memLp_two _).integrable one_le_two).integrableOn
        rw [integral_add hi12 hi3, integral_add hi1 hi2]
        have h1 : ∫ p in A, (I_o (uNZ hrect_st_lp)) p ∂μp = 0 := by
          have hu_ioi : uNZ hrect_st_lp =
              ⟨walshMulBddL2 (memLp_top_Ioi_spaceTime (μ := μp) (s' : ℝ)) (uNZ hrect_st_lp).val,
                walshMulBddL2_Ioi_mem_orthoSubspace hZp (s' : ℝ) (uNZ hrect_st_lp)⟩ := by
            refine Subtype.ext (Lp.ext ?_)
            filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Ioi_spaceTime (μ := μp) (s' : ℝ))
                (uNZ hrect_st_lp).val,
              walshMulBddL2_coeFn_ae (memLp_top_posIndNZ (μ := μp) (T := T) hZp.measurable)
                (detSub hrect_st_lp).val, hdet_coe hrect_st_lp] with q h1 h2 h3
            change ((uNZ hrect_st_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _
            rw [h1]; dsimp only [uNZ]; rw [h2, h3]; dsimp only [ψIocT, rect_st]
            by_cases hgt : (s' : ℝ) < q.1.1 <;> simp [hgt]
          rw [hu_ioi, ← setIntegral_condExp (ℱp.le (s' : ℝ))
            ((Lp.memLp _).integrable one_le_two) hA]
          exact setIntegral_eq_zero_of_ae_eq_zero
            ((condExp_orthoIntegralIsometry_Ioi_eq_zero hZp (s' : ℝ) (uNZ hrect_st_lp)).mono
              fun _ h _ ↦ h)
        have h2 : ∫ p in A, (I_w (uZ0 hrect_st_lp)) p ∂μp = 0 := by
          have hpred := isLinePredictableWalshIntegrand_curry_coe (uZ0 hrect_st_lp)
          have hpred_ioi := isLinePredictableWalshIntegrand_restrict_Ioi (s' : ℝ) hpred
          have hu_eq : uZ0 hrect_st_lp = ⟨hpred_ioi.memLp.toLp _, hpred_ioi.choose_spec⟩ := by
            refine Subtype.ext (Lp.ext ?_)
            filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_posIndZ0 (μ := μp) (T := T)
                hZp.measurable) (detSub hrect_st_lp).val,
              hdet_coe hrect_st_lp, hpred_ioi.memLp.coeFn_toLp] with q h1 h2 h3
            change ((uZ0 hrect_st_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _
            rw [h3]; dsimp only [Function.uncurry, Function.curry]
            by_cases hgt : (s' : ℝ) < q.1.1
            · rw [ite_eq_left hgt]
            · rw [ite_eq_right hgt]; dsimp only [uZ0]; rw [h1, h2]; simp [ψIocT, rect_st, hgt]
          rw [hu_eq, setIntegral_congr_ae (ℱp.le (s' : ℝ) A hA)
            ((hJ'.toLpIsometry_coeFn_ae hpred_ioi.memLp hpred_ioi.choose_spec).mono
              fun _ h _ ↦ h)]
          exact hJ'.setIntegral_future_eq_zero s'.coe_nonneg hA hpred_ioi
            (fun _ _ hz ↦ ite_eq_right (not_lt.mpr hz))
        have h3 : ∫ p in A, W' (ψGtT rect_st) p.2 ∂μp = 0 := by
          rw [← integral_indicator (ℱp.le (s' : ℝ) A hA)]
          have hind_A : IndepFun (fun p : Ω × Ω' ↦ W' (ψGtT rect_st) p.2)
              (A.indicator fun _ ↦ (1 : ℝ)) μp :=
            indep_of_indep_of_le_right
              (hind_lift (s' : ℝ) s'.coe_nonneg (ψGtT rect_st) (hψGtT_lp hrect_st_lp)
                fun z hz ↦ by dsimp only [ψGtT, rect_st]; by_cases h : T < z.1 <;>
                  simp [h, not_lt.mpr hz])
              (measurable_const.indicator hA).comap_le
          have hae_ind : A.indicator (fun p : Ω × Ω' ↦ W' (ψGtT rect_st) p.2) =
              fun p ↦ W' (ψGtT rect_st) p.2 * A.indicator (fun _ ↦ (1 : ℝ)) p := by
            ext p; by_cases h : p ∈ A <;> simp [h]
          have hmul := IndepFun.integral_mul_eq_mul_integral hind_A
            ((hW'm _).comp measurable_snd).aestronglyMeasurable
            ((measurable_const.indicator hA).mono (ℱp.le (s' : ℝ)) le_rfl).aestronglyMeasurable
          simp only [Pi.mul_apply] at hmul
          rw [hae_ind, hmul, hWlift.integral_eq_zero _ (hψGtT_lp hrect_st_lp), zero_mul]
        rw [h1, h2, h3]; ring
      rw [integral_sub ((hBlp t').integrable one_le_two).integrableOn
        ((hBlp s').integrable one_le_two).integrableOn] at hdiff0
      linarith
    have hBmart : Martingale B (nnrealAugFiltration ℱp μp) μp :=
      martingale_nnrealAugFiltration_of_isAeMartingale hBm
        (fun r ↦ (hBlp r).integrable one_le_two)
        (fun r ↦ by
          obtain ⟨Y, hYm', hYae⟩ := hcausal_W (r : ℝ) r.coe_nonneg (rect r) (hrect_lp r)
            (fun z hz ↦ ite_eq_right fun h ↦ not_lt.mpr h.2 hz)
          exact ⟨Y, hYm', (hB_ae_W r).trans hYae⟩)
        hB_ce
    -- B^2 - t is a martingale on nnrealAugFiltration ℱp μp
    have hBsq_mart : Martingale (fun r p ↦ B r p ^ 2 - (r : ℝ))
        (nnrealAugFiltration ℱp μp) μp := by
      refine martingale_nnrealAugFiltration_of_isAeMartingale
        (fun r ↦ ((hBm r).pow_const 2).sub measurable_const)
        (fun r ↦ (hBlp r).integrable_sq.sub (integrable_const _))
        (fun r ↦ by
          obtain ⟨Y, hYm', hYae⟩ := hcausal_W (r : ℝ) r.coe_nonneg (rect r) (hrect_lp r)
            (fun z hz ↦ ite_eq_right fun h ↦ not_lt.mpr h.2 hz)
          exact ⟨fun p ↦ Y p ^ 2 - (r : ℝ), (hYm'.pow_const 2).sub measurable_const,
            ((hB_ae_W r).trans hYae).mono fun p hp ↦ by dsimp only; rw [hp]⟩)
        (fun s' t' hst' ↦ ?_)
      obtain ⟨Ys, hYsm, hYsae⟩ := hcausal_W (s' : ℝ) s'.coe_nonneg (rect s') (hrect_lp s')
        (fun z hz ↦ ite_eq_right fun h ↦ not_lt.mpr h.2 hz)
      have hB_Ys : B s' =ᵐ[μp] Ys := (hB_ae_W s').trans hYsae
      refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱp.le (s' : ℝ))
        ((hBlp t').integrable_sq.sub (integrable_const _))
        (fun _ _ _ ↦ ((hBlp s').integrable_sq.sub (integrable_const _)).integrableOn)
        (fun A hA _ ↦ ?_)
        (((hYsm.pow_const 2).sub measurable_const).stronglyMeasurable.aestronglyMeasurable.congr
          (hB_Ys.symm.mono fun p hp ↦ by
            change Ys p ^ 2 - (s' : ℝ) = B s' p ^ 2 - (s' : ℝ); rw [hp]))).symm
      -- First show ∫_A B s' * (B t' - B s') = 0 via condExp_mul_of_stronglyMeasurable_left
      have hcross_Bs : ∫ p in A, B s' p * (B t' p - B s' p) ∂μp = 0 := by
        have hint_prod : Integrable (fun p ↦ Ys p * (B t' p - B s' p)) μp :=
          ((hBlp s').ae_eq hB_Ys).integrable_mul ((hBlp t').sub (hBlp s'))
        have hce_diff : μp[fun p ↦ B t' p - B s' p | ℱp (s' : ℝ)] =ᵐ[μp] 0 := by
          filter_upwards [condExp_sub ((hBlp t').integrable one_le_two)
            ((hBlp s').integrable one_le_two) (ℱp (s' : ℝ)), hB_ce s' t' hst',
            (condExp_congr_ae hB_Ys).trans
              ((condExp_of_stronglyMeasurable (ℱp.le (s' : ℝ)) hYsm.stronglyMeasurable
                (((hBlp s').integrable one_le_two).congr hB_Ys)).eventuallyEq.trans hB_Ys.symm)]
            with p h1 h2 h3
          change μp[B t' - B s' | ℱp (s' : ℝ)] p = 0
          rw [h1, Pi.sub_apply, h2, h3, sub_self]
        have hpull := condExp_mul_of_stronglyMeasurable_left (μ := μp)
          (m := ℱp (s' : ℝ)) hYsm.stronglyMeasurable hint_prod
          (((hBlp t').sub (hBlp s')).integrable one_le_two)
        rw [setIntegral_congr_ae (ℱp.le (s' : ℝ) A hA)
          (g := fun p ↦ Ys p * (B t' p - B s' p)) (hB_Ys.mono fun p hp _ ↦ by rw [hp]),
          ← setIntegral_condExp (ℱp.le (s' : ℝ)) hint_prod hA]
        exact setIntegral_eq_zero_of_ae_eq_zero (by
          filter_upwards [hpull, hce_diff] with p h1 h2 _
          change μp[Ys * fun p ↦ B t' p - B s' p | ℱp (s' : ℝ)] p = 0
          rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero])
      -- Now compute ∫_A (B t' - B s')^2 = μp.real A * (t' - s')
      let rect_st : ℝ × ℝ → ℝ := fun z ↦
        if (s' : ℝ) < z.1 ∧ z.1 ≤ (t' : ℝ) then φ₀ z.2 else 0
      have hrect_st_lp : MemLp rect_st 2 ν := memLp_two_rect_spaceTime hφ₀_lp
      have hinc_sq_A : ∫ p in A, (B t' p - B s' p) ^ 2 ∂μp =
          μp.real A * ((t' : ℝ) - (s' : ℝ)) := by
        have hint1 : IntegrableOn (fun p ↦ (I_o (uNZ hrect_st_lp)) p ^ 2) A μp :=
          (Lp.memLp _).integrable_sq.integrableOn
        have hint2 : IntegrableOn (fun p ↦ (I_w (uZ0 hrect_st_lp)) p ^ 2) A μp :=
          (Lp.memLp _).integrable_sq.integrableOn
        have hint3 : IntegrableOn (fun p ↦ W' (ψGtT rect_st) p.2 ^ 2) A μp :=
          (hWlift.memLp_two _).integrable_sq.integrableOn
        have hint12 : IntegrableOn (fun p ↦ (I_o (uNZ hrect_st_lp)) p *
            (I_w (uZ0 hrect_st_lp)) p) A μp :=
          ((Lp.memLp _).integrable_mul (Lp.memLp _)).integrableOn
        have hint13 : IntegrableOn (fun p ↦ (I_o (uNZ hrect_st_lp)) p *
            W' (ψGtT rect_st) p.2) A μp :=
          ((Lp.memLp _).integrable_mul (hWlift.memLp_two _)).integrableOn
        have hint23 : IntegrableOn (fun p ↦ (I_w (uZ0 hrect_st_lp)) p *
            W' (ψGtT rect_st) p.2) A μp :=
          ((Lp.memLp _).integrable_mul (hWlift.memLp_two _)).integrableOn
        have hexp : (fun p ↦ (B t' p - B s' p) ^ 2) =ᵐ[μp] fun p ↦
            ((I_o (uNZ hrect_st_lp)) p ^ 2 + (I_w (uZ0 hrect_st_lp)) p ^ 2 +
              W' (ψGtT rect_st) p.2 ^ 2) +
              (2 * ((I_o (uNZ hrect_st_lp)) p * (I_w (uZ0 hrect_st_lp)) p) +
               2 * ((I_o (uNZ hrect_st_lp)) p * W' (ψGtT rect_st) p.2) +
               2 * ((I_w (uZ0 hrect_st_lp)) p * W' (ψGtT rect_st) p.2)) := by
          filter_upwards [(hinc_ae s' t' hst').trans (hW_ae hrect_st_lp)] with p hp; rw [hp]; ring
        have hu_ioi : uNZ hrect_st_lp =
            ⟨walshMulBddL2 (memLp_top_Ioi_spaceTime (μ := μp) (s' : ℝ)) (uNZ hrect_st_lp).val,
              walshMulBddL2_Ioi_mem_orthoSubspace hZp (s' : ℝ) (uNZ hrect_st_lp)⟩ := by
          refine Subtype.ext (Lp.ext ?_)
          filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Ioi_spaceTime (μ := μp) (s' : ℝ))
              (uNZ hrect_st_lp).val,
            walshMulBddL2_coeFn_ae (memLp_top_posIndNZ (μ := μp) (T := T) hZp.measurable)
              (detSub hrect_st_lp).val, hdet_coe hrect_st_lp] with q h1 h2 h3
          change ((uNZ hrect_st_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _
          rw [h1]; dsimp only [uNZ]; rw [h2, h3]; dsimp only [ψIocT, rect_st]
          by_cases hgt : (s' : ℝ) < q.1.1 <;> simp [hgt]
        have hv_ioi : uZ0 hrect_st_lp =
            ⟨walshMulBddL2 (memLp_top_Ioi_spaceTime (μ := μp) (s' : ℝ)) (uZ0 hrect_st_lp).val,
              walshMulBddL2_Ioi_mem_predictable (s' : ℝ) (uZ0 hrect_st_lp)⟩ := by
          refine Subtype.ext (Lp.ext ?_)
          filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Ioi_spaceTime (μ := μp) (s' : ℝ))
              (uZ0 hrect_st_lp).val,
            walshMulBddL2_coeFn_ae (memLp_top_posIndZ0 (μ := μp) (T := T) hZp.measurable)
              (detSub hrect_st_lp).val, hdet_coe hrect_st_lp] with q h1 h2 h3
          change ((uZ0 hrect_st_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _
          rw [h1]; dsimp only [uZ0]; rw [h2, h3]; dsimp only [ψIocT, rect_st]
          by_cases hgt : (s' : ℝ) < q.1.1 <;> simp [hgt]
        have hc12 : ∫ p in A, (I_o (uNZ hrect_st_lp)) p * (I_w (uZ0 hrect_st_lp)) p ∂μp = 0 := by
          rw [hu_ioi]
          exact setIntegral_orthoIntegralIsometry_Ioi_mul_walsh_eq_zero hZ hW' hW'm hcausal'
            hind' hJ' hA (uNZ hrect_st_lp) (uZ0 hrect_st_lp)
        have hc13 : ∫ p in A, (I_o (uNZ hrect_st_lp)) p * W' (ψGtT rect_st) p.2 ∂μp = 0 := by
          rw [hu_ioi]
          exact setIntegral_orthoIntegralIsometry_Ioi_mul_whiteNoise_future_eq_zero hZ hT.le
            hW' hW'm hcausal' hind' hA (uNZ hrect_st_lp) (hψGtT_lp hrect_st_lp)
            (fun z hz ↦ ite_eq_right (not_lt.mpr hz))
        have hc23 : ∫ p in A, (I_w (uZ0 hrect_st_lp)) p * W' (ψGtT rect_st) p.2 ∂μp = 0 := by
          by_cases hsT : (s' : ℝ) ≤ T
          · rw [← integral_indicator (ℱp.le (s' : ℝ) A hA)]
            have hae_ind : A.indicator (fun p : Ω × Ω' ↦
                  (I_w (uZ0 hrect_st_lp)) p * W' (ψGtT rect_st) p.2) =
                fun p ↦ (A.indicator (fun _ ↦ (1 : ℝ)) p * (I_w (uZ0 hrect_st_lp)) p) *
                  W' (ψGtT rect_st) p.2 := by
              ext p; by_cases h : p ∈ A <;> simp [h]
            rw [hae_ind]
            exact hIw_fut_orth (uZ0 hrect_st_lp) (A.indicator fun _ ↦ (1 : ℝ))
              ((measurable_const.indicator hA).mono (ℱp.mono hsT) le_rfl)
              (memLp_top_of_bound ((measurable_const.indicator hA).mono (ℱp.le _)
                le_rfl).aestronglyMeasurable 1 (.of_forall fun p ↦ by
                  by_cases h : p ∈ A <;> simp [h]))
              (ψGtT rect_st) (hψGtT_lp hrect_st_lp) (fun z hz ↦ ite_eq_right (not_lt.mpr hz))
          · have huz0_0 : uZ0 hrect_st_lp = 0 := by
              refine Subtype.ext (Lp.ext ?_)
              filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_posIndZ0 (μ := μp) (T := T)
                  hZp.measurable) (detSub hrect_st_lp).val,
                hdet_coe hrect_st_lp, Lp.coeFn_zero ℝ 2 (ν.prod μp)] with q h1 h2 h0
              change ((uZ0 hrect_st_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q =
                ((0 : Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) q
              have h1' : ((uZ0 hrect_st_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q =
                  posIndZ0 T Zp q * ((detSub hrect_st_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q := h1
              rw [h1', h2, h0, Pi.zero_apply]; dsimp only [ψIocT, splitIocT, rect_st]
              by_cases hT' : 0 < q.1.1 ∧ q.1.1 ≤ T
              · simp [hT', not_lt.mpr (hT'.2.trans (not_le.mp hsT).le)]
              · simp [hT']
            rw [huz0_0, map_zero]
            exact setIntegral_eq_zero_of_ae_eq_zero
              ((Lp.coeFn_zero ℝ 2 μp).mono fun p hp _ ↦ by rw [hp, Pi.zero_apply, zero_mul])
        have hd1 : ∫ p in A, (I_o (uNZ hrect_st_lp)) p ^ 2 ∂μp =
            ∫ q : (ℝ × ℝ) × Ω × Ω',
              (if q.2 ∈ A then posIndNZ T Zp q ^ 2 * ψIocT rect_st q.1 ^ 2 else 0)
              ∂(ν.prod μp) := by
          simp only [sq]
          rw [hu_ioi, setIntegral_orthoIntegralIsometry_Ioi_mul hZp hA
            (uNZ hrect_st_lp) (uNZ hrect_st_lp)]
          refine integral_congr_ae ?_
          filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_posIndNZ (μ := μp) (T := T)
              hZp.measurable) (detSub hrect_st_lp).val, hdet_coe hrect_st_lp] with q h1 h2
          have h1' : ((uNZ hrect_st_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q =
              posIndNZ T Zp q * ((detSub hrect_st_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q := h1
          by_cases hA' : q.2 ∈ A
          · by_cases hs' : (s' : ℝ) < q.1.1
            · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hA', hs', and_self, ite_true]
              rw [h1', h2]; ring
            · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hA', hs', false_and, ite_true,
                ite_false]
              dsimp only [ψIocT, splitIocT, rect_st]
              by_cases hT' : 0 < q.1.1 ∧ q.1.1 ≤ T <;> simp [hT', hs']
          · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hA', and_false, ite_false]
        have hd2 : ∫ p in A, (I_w (uZ0 hrect_st_lp)) p ^ 2 ∂μp =
            ∫ q : (ℝ × ℝ) × Ω × Ω',
              (if q.2 ∈ A then posIndZ0 T Zp q ^ 2 * ψIocT rect_st q.1 ^ 2 else 0)
              ∂(ν.prod μp) := by
          rw [hv_ioi]
          have hset := setIntegral_walsh_Ioi_sq hJ' s'.coe_nonneg hA (uZ0 hrect_st_lp)
          exact hset.trans (integral_congr_ae (by
            filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_posIndZ0 (μ := μp) (T := T)
                hZp.measurable) (detSub hrect_st_lp).val, hdet_coe hrect_st_lp] with q h1 h2
            have h1' : ((uZ0 hrect_st_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q =
                posIndZ0 T Zp q * ((detSub hrect_st_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q := h1
            by_cases hA' : q.2 ∈ A
            · by_cases hs' : (s' : ℝ) < q.1.1
              · simp only [hA', hs', and_self, ite_true]; rw [h1', h2]; ring
              · simp only [hA', hs', false_and, ite_true, ite_false]
                dsimp only [ψIocT, splitIocT, rect_st]
                by_cases hT' : 0 < q.1.1 ∧ q.1.1 ≤ T <;> simp [hT', hs']
            · simp only [hA', and_false, ite_false]))
        have hd3 : ∫ p in A, W' (ψGtT rect_st) p.2 ^ 2 ∂μp =
            μp.real A * ∫ z, ψGtT rect_st z ^ 2 ∂ν := by
          rw [← integral_indicator (ℱp.le (s' : ℝ) A hA)]
          have hind_A : IndepFun (fun p : Ω × Ω' ↦ W' (ψGtT rect_st) p.2 ^ 2)
              (A.indicator fun _ ↦ (1 : ℝ)) μp :=
            IndepFun.comp (indep_of_indep_of_le_right
              (hind_lift (s' : ℝ) s'.coe_nonneg (ψGtT rect_st) (hψGtT_lp hrect_st_lp)
                fun z hz ↦ by dsimp only [ψGtT, splitGtT, rect_st]
                              by_cases h : T < z.1 <;> simp [h, not_lt.mpr hz])
              (measurable_const.indicator hA).comap_le) (measurable_id.pow_const 2)
              measurable_id
          have hae_ind : A.indicator (fun p : Ω × Ω' ↦ W' (ψGtT rect_st) p.2 ^ 2) =
              fun p ↦ W' (ψGtT rect_st) p.2 ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) p := by
            ext p; by_cases h : p ∈ A <;> simp [h]
          have hmul := IndepFun.integral_mul_eq_mul_integral hind_A
            (((hW'm _).comp measurable_snd).pow_const 2).aestronglyMeasurable
            ((measurable_const.indicator hA).mono (ℱp.le (s' : ℝ)) le_rfl).aestronglyMeasurable
          simp only [Pi.mul_apply] at hmul
          rw [hae_ind, hmul, integral_indicator (ℱp.le (s' : ℝ) A hA), setIntegral_const,
            smul_eq_mul, mul_one, mul_comm]
          congr 1
          simpa only [sq] using hWlift.integral_mul_eq (ψGtT rect_st) (ψGtT rect_st)
            (hψGtT_lp hrect_st_lp) (hψGtT_lp hrect_st_lp)
        have hI12 : IntegrableOn (fun p ↦ (I_o (uNZ hrect_st_lp)) p ^ 2 +
            (I_w (uZ0 hrect_st_lp)) p ^ 2) A μp := hint1.add hint2
        have hI123 : IntegrableOn (fun p ↦ (I_o (uNZ hrect_st_lp)) p ^ 2 +
            (I_w (uZ0 hrect_st_lp)) p ^ 2 + W' (ψGtT rect_st) p.2 ^ 2) A μp := hI12.add hint3
        have hC12 : IntegrableOn (fun p ↦ 2 * ((I_o (uNZ hrect_st_lp)) p *
            (I_w (uZ0 hrect_st_lp)) p)) A μp := hint12.const_mul 2
        have hC13 : IntegrableOn (fun p ↦ 2 * ((I_o (uNZ hrect_st_lp)) p *
            W' (ψGtT rect_st) p.2)) A μp := hint13.const_mul 2
        have hC23 : IntegrableOn (fun p ↦ 2 * ((I_w (uZ0 hrect_st_lp)) p *
            W' (ψGtT rect_st) p.2)) A μp := hint23.const_mul 2
        have hC123 : IntegrableOn (fun p ↦ 2 * ((I_o (uNZ hrect_st_lp)) p *
            (I_w (uZ0 hrect_st_lp)) p) + 2 * ((I_o (uNZ hrect_st_lp)) p *
            W' (ψGtT rect_st) p.2)) A μp := hC12.add hC13
        have hCall : IntegrableOn (fun p ↦ 2 * ((I_o (uNZ hrect_st_lp)) p *
            (I_w (uZ0 hrect_st_lp)) p) + 2 * ((I_o (uNZ hrect_st_lp)) p *
            W' (ψGtT rect_st) p.2) + 2 * ((I_w (uZ0 hrect_st_lp)) p *
            W' (ψGtT rect_st) p.2)) A μp := hC123.add hC23
        rw [setIntegral_congr_ae (ℱp.le (s' : ℝ) A hA) (hexp.mono fun _ h _ ↦ h),
          integral_add hI123 hCall, integral_add hI12 hint3, integral_add hint1 hint2,
          integral_add hC123 hC23, integral_add hC12 hC13,
          integral_const_mul, integral_const_mul, integral_const_mul,
          hc12, hc13, hc23, hd1, hd2, hd3]
        have hsum12 : (∫ q : (ℝ × ℝ) × Ω × Ω',
              (if q.2 ∈ A then posIndNZ T Zp q ^ 2 * ψIocT rect_st q.1 ^ 2 else 0)
              ∂(ν.prod μp)) +
            (∫ q : (ℝ × ℝ) × Ω × Ω',
              (if q.2 ∈ A then posIndZ0 T Zp q ^ 2 * ψIocT rect_st q.1 ^ 2 else 0)
              ∂(ν.prod μp)) =
            μp.real A * ∫ z, ψIocT rect_st z ^ 2 ∂ν := by
          have hi1 : Integrable (fun q : (ℝ × ℝ) × Ω × Ω' ↦
              if q.2 ∈ A then posIndNZ T Zp q ^ 2 * ψIocT rect_st q.1 ^ 2 else 0)
              (ν.prod μp) := by
            have hbase : Integrable (fun q : (ℝ × ℝ) × Ω × Ω' ↦
                posIndNZ T Zp q ^ 2 * ψIocT rect_st q.1 ^ 2) (ν.prod μp) := by
              refine (Lp.memLp (uNZ hrect_st_lp).val).integrable_sq.congr ?_
              filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_posIndNZ (μ := μp) (T := T)
                  hZp.measurable) (detSub hrect_st_lp).val, hdet_coe hrect_st_lp] with q h1 h2
              have h1' : ((uNZ hrect_st_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q =
                  posIndNZ T Zp q * ((detSub hrect_st_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q := h1
              rw [h1', h2]; ring
            exact (hbase.indicator ((ℱp.le (s' : ℝ) A hA).preimage measurable_snd)).congr
              (.of_forall fun q ↦ by by_cases h : q.2 ∈ A <;> simp [h])
          have hi2 : Integrable (fun q : (ℝ × ℝ) × Ω × Ω' ↦
              if q.2 ∈ A then posIndZ0 T Zp q ^ 2 * ψIocT rect_st q.1 ^ 2 else 0)
              (ν.prod μp) := by
            have hbase : Integrable (fun q : (ℝ × ℝ) × Ω × Ω' ↦
                posIndZ0 T Zp q ^ 2 * ψIocT rect_st q.1 ^ 2) (ν.prod μp) := by
              refine (Lp.memLp (uZ0 hrect_st_lp).val).integrable_sq.congr ?_
              filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_posIndZ0 (μ := μp) (T := T)
                  hZp.measurable) (detSub hrect_st_lp).val, hdet_coe hrect_st_lp] with q h1 h2
              have h1' : ((uZ0 hrect_st_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q =
                  posIndZ0 T Zp q * ((detSub hrect_st_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q := h1
              rw [h1', h2]; ring
            exact (hbase.indicator ((ℱp.le (s' : ℝ) A hA).preimage measurable_snd)).congr
              (.of_forall fun q ↦ by by_cases h : q.2 ∈ A <;> simp [h])
          rw [← integral_add hi1 hi2]
          have hpt : (fun q : (ℝ × ℝ) × Ω × Ω' ↦
                (if q.2 ∈ A then posIndNZ T Zp q ^ 2 * ψIocT rect_st q.1 ^ 2 else 0) +
                (if q.2 ∈ A then posIndZ0 T Zp q ^ 2 * ψIocT rect_st q.1 ^ 2 else 0)) =
              fun q ↦ ψIocT rect_st q.1 ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) q.2 := by
            ext q; rw [posIndNZ_def, posIndZ0_def]
            by_cases hA' : q.2 ∈ A
            · by_cases hz : posEvalZ T Zp q = 0 <;> simp [hA', hz]
            · simp [hA']
          rw [hpt, integral_prod_mul (f := fun z ↦ ψIocT rect_st z ^ 2)
            (g := A.indicator fun _ ↦ (1 : ℝ)), integral_indicator (ℱp.le (s' : ℝ) A hA),
            setIntegral_const, smul_eq_mul, mul_one, mul_comm]
        rw [hsum12]
        have htot_st : (∫ z, ψIocT rect_st z ^ 2 ∂ν) + (∫ z, ψGtT rect_st z ^ 2 ∂ν) =
            (t' : ℝ) - (s' : ℝ) := by
          rw [← integral_add (memLp_splitIocT hrect_st_lp).integrable_sq
            (hψGtT_lp hrect_st_lp).integrable_sq]
          have hpos : ∀ᵐ z ∂ν, 0 < z.1 := by
            dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
            exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
          have hsp : (fun z ↦ ψIocT rect_st z ^ 2 + ψGtT rect_st z ^ 2) =ᵐ[ν]
              fun z ↦ (Ioc (s' : ℝ) (t' : ℝ)).indicator (fun _ ↦ (1 : ℝ)) z.1 * φ₀ z.2 ^ 2 := by
            filter_upwards [hpos] with z hz
            dsimp only [ψIocT, splitIocT, ψGtT, splitGtT, rect_st]
            by_cases hT' : z.1 ≤ T <;> by_cases hI : z.1 ∈ Ioc (s' : ℝ) (t' : ℝ)
            · simp [hz, hT', not_lt.mpr hT', hI, mem_Ioc.mp hI]
            · simp [hz, hT', not_lt.mpr hT', hI, show ¬ ((s' : ℝ) < z.1 ∧ z.1 ≤ (t' : ℝ)) from
                fun hc ↦ hI (mem_Ioc.mpr hc)]
            · simp [hz, hT', not_le.mp hT', hI, mem_Ioc.mp hI]
            · simp [hz, hT', not_le.mp hT', hI, show ¬ ((s' : ℝ) < z.1 ∧ z.1 ≤ (t' : ℝ)) from
                fun hc ↦ hI (mem_Ioc.mpr hc)]
          rw [integral_congr_ae hsp]
          dsimp only [ν]
          rw [posHalfLineSpaceTimeMeasure_def,
            integral_prod_mul (f := (Ioc (s' : ℝ) (t' : ℝ)).indicator (fun _ ↦ (1 : ℝ)))
              (g := fun y ↦ φ₀ y ^ 2), hφ₀_sq, mul_one, integral_indicator measurableSet_Ioc,
            setIntegral_const, Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
            inter_eq_self_of_subset_left
              (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi s'.coe_nonneg)),
            Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst')),
            smul_eq_mul, mul_one]
        rw [← htot_st]; ring
      -- Combine hcross_Bs and hinc_sq_A
      have hdiff_id : ∫ p in A, ((B t' p ^ 2 - (t' : ℝ)) - (B s' p ^ 2 - (s' : ℝ))) ∂μp = 0 := by
        have hrew : (fun p ↦ (B t' p ^ 2 - (t' : ℝ)) - (B s' p ^ 2 - (s' : ℝ))) =
            fun p ↦ ((B t' p - B s' p) ^ 2 + 2 * (B s' p * (B t' p - B s' p))) -
              ((t' : ℝ) - (s' : ℝ)) := by ext p; ring
        have h1 : IntegrableOn (fun p ↦ (B t' p - B s' p) ^ 2) A μp :=
          ((hBlp t').sub (hBlp s')).integrable_sq.integrableOn
        have h2 : IntegrableOn (fun p ↦ 2 * (B s' p * (B t' p - B s' p))) A μp :=
          (((hBlp s').integrable_mul ((hBlp t').sub (hBlp s'))).const_mul 2).integrableOn
        have h12 : IntegrableOn (fun p ↦ (B t' p - B s' p) ^ 2 +
            2 * (B s' p * (B t' p - B s' p))) A μp := h1.add h2
        rw [hrew, integral_sub h12 (integrableOn_const (hs := measure_ne_top _ _)),
          integral_add h1 h2, integral_const_mul, setIntegral_const, smul_eq_mul,
          hinc_sq_A, hcross_Bs]
        ring
      have hBt_sq : IntegrableOn (fun p ↦ B t' p ^ 2 - (t' : ℝ)) A μp :=
        ((hBlp t').integrable_sq.sub (integrable_const _)).integrableOn
      have hBs_sq : IntegrableOn (fun p ↦ B s' p ^ 2 - (s' : ℝ)) A μp :=
        ((hBlp s').integrable_sq.sub (integrable_const _)).integrableOn
      rw [integral_sub hBt_sq hBs_sq] at hdiff_id
      simp only [Pi.sub_apply]
      linarith
    -- Apply condCharFun_of_martingale_and_sq_sub with θ = √σsq
    let sn : ℝ≥0 := ⟨s, hs⟩
    let tn : ℝ≥0 := ⟨t, hs.trans hst⟩
    have hcf := condCharFun_of_martingale_and_sq_sub hBc hB0 hBlp hBmart hBsq_mart
      (show sn ≤ tn from hst) (√σsq) hYm hYbd
    have hWψ_ae : W ψ =ᵐ[μp] fun p ↦ √σsq * (B tn p - B sn p) := by
      let rect_st : ℝ × ℝ → ℝ := fun z ↦ if s < z.1 ∧ z.1 ≤ t then φ₀ z.2 else 0
      have hψ_eq : ψ = √σsq • rect_st := by
        ext z; dsimp only [Pi.smul_apply, smul_eq_mul, ψ, rect_st, φ₀]
        by_cases h : s < z.1 ∧ z.1 ≤ t
        · rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      filter_upwards [hW_smul (√σsq) rect_st (memLp_two_rect_spaceTime hφ₀_lp),
        hinc_ae sn tn hst] with p h1 h2
      have h2' : B tn p - B sn p = W rect_st p := h2
      rw [hψ_eq, h1, Pi.smul_apply, smul_eq_mul, ← h2']
    have hae_int : (fun p ↦ Y p * Complex.exp (Complex.I * (W ψ p : ℂ))) =ᵐ[μp]
        fun p ↦ Y p * Complex.exp (Complex.I * ((√σsq * (B tn p - B sn p) : ℝ) : ℂ)) := by
      filter_upwards [hWψ_ae] with p hp; rw [hp]
    have hsn : (sn : ℝ) = s := rfl
    have htn : (tn : ℝ) = t := rfl
    rw [integral_congr_ae hae_int, hcf, hψ_sq, htn, hsn]
    congr 2; push_cast
    have hsq' : ((√σsq : ℝ) : ℂ) ^ 2 = (σsq : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hσsq_nn]
    rw [hsq']; ring

/-- Nonzero-noise ($\lambda \ne 0$) martingale representation via the orthogonal + auxiliary Walsh
white noise and Lévy's characterization. -/
private theorem exists_lifted_walshIntegral_of_posTimeSheMartingale_nonzero
    (hT : 0 < T) (hlam : lam ≠ 0) (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (μ' : Measure Ω') (_ : IsProbabilityMeasure μ')
      (ℱ' : Filtration ℝ mΩ') (W : (ℝ × ℝ → ℝ) → Ω × Ω' → ℝ)
      (J : (ℝ × ℝ → Ω × Ω' → ℝ) → Ω × Ω' → ℝ),
      IsLineWalshIntegralFor (μ.prod μ') (prodFiltration ℱ ℱ') T W J ∧
      ∀ (a b : ℝ) (ha : 0 < a) (_ : a ≤ b) (hb : b ≤ T) (φ : ℝ → ℝ)
        (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ),
        let H : ℝ × ℝ → Ω × Ω' → ℝ := fun z p ↦
          if h : z.1 ∈ Ioc a b then lam * Z p.1 ⟨z.1, ha.trans h.1, h.2.trans hb⟩ z.2 * φ z.2
          else 0
        IsLinePredictableWalshIntegrand (μ.prod μ') (prodFiltration ℱ ℱ') T H ∧
        shePosLinearMartingale α a (fun p : Ω × Ω' ↦ Z p.1) φ b =ᵐ[μ.prod μ'] J H := by
  classical
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  obtain ⟨Ω', mΩ', μ', hprob', ℱ', W', hW', hW'm, hcausal', hind'⟩ :=
    exists_causal_whiteNoise_allTime
  obtain ⟨hWlift, hcausal_lift, hind_lift, ⟨J', hJ'⟩⟩ :=
    exists_lifted_aux_walshIntegral (μ := μ) (μ' := μ') (ℱ := ℱ) (ℱ' := ℱ') (T := T)
      hW' hW'm hcausal' hind'
  let μp : Measure (Ω × Ω') := μ.prod μ'
  let ℱp : Filtration ℝ (mΩ.prod mΩ') := prodFiltration ℱ ℱ'
  let Zp : Ω × Ω' → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun p ↦ Z p.1
  let hZp : IsPosTimeSheMartingale μp ℱp T α lam Zp := hZ.prod_fst (μ' := μ') (ℱ' := ℱ')
  let ν : Measure (ℝ × ℝ) := posHalfLineSpaceTimeMeasure
  let P := lineWalshPredictableSubspace μp ℱp T
  let I_o := orthoIntegralIsometry hZp
  let I_w := hJ'.toLpIsometry
  let Mnz := walshMulBddL2 (memLp_top_posIndNZ (μ := μp) (T := T) hZp.measurable)
  let Mz0 := walshMulBddL2 (memLp_top_posIndZ0 (μ := μp) (T := T) hZp.measurable)
  -- Split ψ ∈ L^2(ν) into (0, T] and (T, ∞) parts
  let ψGtT := splitGtT T
  have hψGtT_lp : ∀ {ψ}, MemLp ψ 2 ν → MemLp (ψGtT ψ) 2 ν := fun hψ ↦ memLp_splitGtT hψ
  let ψIocT := splitIocT T
  have hψIocT_lp : ∀ {ψ}, MemLp ψ 2 ν → MemLp (ψIocT ψ) 2 ν := fun hψ ↦ memLp_splitIocT hψ
  let detSub : ∀ {ψ : ℝ × ℝ → ℝ}, MemLp ψ 2 ν → P := fun hψ ↦ splitDetSub (μ := μp) ℱp T hψ
  let uNZ : ∀ {ψ : ℝ × ℝ → ℝ}, MemLp ψ 2 ν → orthoSubspace hZp := fun hψ ↦ splitUNZ hZp hlam hψ
  let uZ0 : ∀ {ψ : ℝ × ℝ → ℝ}, MemLp ψ 2 ν → P := fun hψ ↦ splitUZ0 hZp hψ
  -- Measurable white noise candidate W
  let W : (ℝ × ℝ → ℝ) → Ω × Ω' → ℝ := fun ψ ↦
    if hψ : MemLp ψ 2 ν then
      fun p ↦ (Lp.aestronglyMeasurable (I_o (uNZ hψ))).mk _ p +
        (Lp.aestronglyMeasurable (I_w (uZ0 hψ))).mk _ p + W' (ψGtT ψ) p.2
    else 0
  have hWm : ∀ ψ, Measurable (W ψ) := fun ψ ↦ by
    dsimp only [W]
    by_cases hψ : MemLp ψ 2 ν
    · rw [dite_eq_left hψ]
      exact (((Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable).add
        ((Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable)).add
        ((hW'm (ψGtT ψ)).comp measurable_snd)
    · rw [dite_eq_right hψ]; exact measurable_const
  have hW_ae : ∀ {ψ} (hψ : MemLp ψ 2 ν),
      W ψ =ᵐ[μp] fun p ↦ (I_o (uNZ hψ)) p + (I_w (uZ0 hψ)) p + W' (ψGtT ψ) p.2 := fun {ψ} hψ ↦ by
    dsimp only [W]; rw [dite_eq_left hψ]
    filter_upwards [(Lp.aestronglyMeasurable (I_o (uNZ hψ))).ae_eq_mk.symm,
      (Lp.aestronglyMeasurable (I_w (uZ0 hψ))).ae_eq_mk.symm] with p h1 h2
    rw [h1, h2]
  have hW_lp : ∀ ψ, MemLp (W ψ) 2 μp := fun ψ ↦ by
    by_cases hψ : MemLp ψ 2 ν
    · exact (((Lp.memLp (I_o (uNZ hψ))).add (Lp.memLp (I_w (uZ0 hψ)))).add
        (hWlift.memLp_two (ψGtT ψ))).ae_eq (hW_ae hψ).symm
    · dsimp only [W]; rw [dite_eq_right hψ]; exact MemLp.zero
  have hdet_coe : ∀ {ψ} (hψ : MemLp ψ 2 ν),
      ((detSub hψ).val : (ℝ × ℝ) × Ω × Ω' → ℝ) =ᵐ[ν.prod μp] fun p ↦ ψIocT ψ p.1 :=
    fun hψ ↦ splitDetSub_coeFn_ae (μ := μp) ℱp T hψ
  -- Linearity of detSub, uNZ, uZ0, W
  have hdet_zero : detSub (MemLp.zero (p := 2) (μ := ν)) = 0 := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hdet_coe (MemLp.zero (p := 2) (μ := ν)), Lp.coeFn_zero ℝ 2 (ν.prod μp)]
      with p h1 h0
    change ((detSub (MemLp.zero (p := 2) (μ := ν))).val : (ℝ × ℝ) × Ω × Ω' → ℝ) p =
      ((0 : Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) p
    rw [h1, h0]; simp [ψIocT]
  have hdet_add : ∀ {ψ₁ ψ₂} (h₁ : MemLp ψ₁ 2 ν) (h₂ : MemLp ψ₂ 2 ν),
      detSub (h₁.add h₂) = detSub h₁ + detSub h₂ := fun {ψ₁ ψ₂} h₁ h₂ ↦ by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hdet_coe (h₁.add h₂), hdet_coe h₁, hdet_coe h₂,
      Lp.coeFn_add (detSub h₁).val (detSub h₂).val] with p h12 h1 h2 ha
    change ((detSub (h₁.add h₂)).val : (ℝ × ℝ) × Ω × Ω' → ℝ) p =
      (((detSub h₁).val + (detSub h₂).val : Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) p
    rw [h12, ha, Pi.add_apply, h1, h2]; dsimp only [ψIocT, splitIocT]
    by_cases h : 0 < p.1.1 ∧ p.1.1 ≤ T <;> simp [h]
  have hdet_smul : ∀ (c : ℝ) {ψ} (hψ : MemLp ψ 2 ν),
      detSub (hψ.const_smul c) = c • detSub hψ := fun c {ψ} hψ ↦ by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hdet_coe (hψ.const_smul c), hdet_coe hψ,
      Lp.coeFn_smul c (detSub hψ).val] with p hc h1 hs
    change ((detSub (hψ.const_smul c)).val : (ℝ × ℝ) × Ω × Ω' → ℝ) p =
      ((c • (detSub hψ).val : Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) p
    rw [hc, hs, Pi.smul_apply, smul_eq_mul, h1]; dsimp only [ψIocT, splitIocT]
    by_cases h : 0 < p.1.1 ∧ p.1.1 ≤ T <;> simp [h]
  have hW_zero : W 0 =ᵐ[μp] 0 := by
    have h0 : MemLp (0 : ℝ × ℝ → ℝ) 2 ν := MemLp.zero
    have hnz0 : uNZ h0 = 0 := Subtype.ext (by
      change Mnz (detSub h0).val = 0; rw [hdet_zero]; exact map_zero _)
    have hz0 : uZ0 h0 = 0 := Subtype.ext (by
      change Mz0 (detSub h0).val = 0; rw [hdet_zero]; exact map_zero _)
    have hgt0 : ψGtT 0 = 0 := by ext z; dsimp only [ψGtT, splitGtT]; simp
    filter_upwards [hW_ae h0, Lp.coeFn_zero ℝ 2 μp, hWlift.map_zero] with p hp hz hw
    rw [hp, hnz0, hz0, map_zero, map_zero, hgt0, hz, Pi.zero_apply, add_zero, zero_add]
    exact hw
  have hW_add : ∀ ψ₁ ψ₂, MemLp ψ₁ 2 ν → MemLp ψ₂ 2 ν → W (ψ₁ + ψ₂) =ᵐ[μp] W ψ₁ + W ψ₂ := by
    intro ψ₁ ψ₂ h₁ h₂
    have hnz : uNZ (h₁.add h₂) = uNZ h₁ + uNZ h₂ := Subtype.ext (by
      change Mnz (detSub (h₁.add h₂)).val = Mnz (detSub h₁).val + Mnz (detSub h₂).val
      rw [hdet_add h₁ h₂, Submodule.coe_add, map_add])
    have hz0 : uZ0 (h₁.add h₂) = uZ0 h₁ + uZ0 h₂ := Subtype.ext (by
      change Mz0 (detSub (h₁.add h₂)).val = Mz0 (detSub h₁).val + Mz0 (detSub h₂).val
      rw [hdet_add h₁ h₂, Submodule.coe_add, map_add])
    have hgt : ψGtT (ψ₁ + ψ₂) = ψGtT ψ₁ + ψGtT ψ₂ := by
      ext z; simp only [Pi.add_apply, ψGtT, splitGtT]; by_cases h : T < z.1 <;> simp [h]
    filter_upwards [hW_ae (h₁.add h₂), hW_ae h₁, hW_ae h₂,
      Lp.coeFn_add (I_o (uNZ h₁)) (I_o (uNZ h₂)),
      Lp.coeFn_add (I_w (uZ0 h₁)) (I_w (uZ0 h₂)),
      hWlift.map_add (ψGtT ψ₁) (ψGtT ψ₂) (hψGtT_lp h₁) (hψGtT_lp h₂)]
      with p h12 h1 h2 hao haw hgt_ae
    rw [h12, hnz, hz0, map_add, map_add, hao, haw, hgt,
      show W' (ψGtT ψ₁ + ψGtT ψ₂) p.2 = W' (ψGtT ψ₁) p.2 + W' (ψGtT ψ₂) p.2 from hgt_ae]
    simp only [Pi.add_apply, h1, h2]; ring
  have hW_smul : ∀ (c : ℝ) ψ, MemLp ψ 2 ν → W (c • ψ) =ᵐ[μp] c • W ψ := by
    intro c ψ hψ
    have hnz : uNZ (hψ.const_smul c) = c • uNZ hψ := Subtype.ext (by
      change Mnz (detSub (hψ.const_smul c)).val = c • Mnz (detSub hψ).val
      rw [hdet_smul c hψ, Submodule.coe_smul_of_tower, map_smul])
    have hz0 : uZ0 (hψ.const_smul c) = c • uZ0 hψ := Subtype.ext (by
      change Mz0 (detSub (hψ.const_smul c)).val = c • Mz0 (detSub hψ).val
      rw [hdet_smul c hψ, Submodule.coe_smul_of_tower, map_smul])
    have hgt : ψGtT (c • ψ) = c • ψGtT ψ := by
      ext z; simp only [Pi.smul_apply, smul_eq_mul, ψGtT, splitGtT]
      by_cases h : T < z.1 <;> simp [h]
    filter_upwards [hW_ae (hψ.const_smul c), hW_ae hψ,
      Lp.coeFn_smul c (I_o (uNZ hψ)), Lp.coeFn_smul c (I_w (uZ0 hψ)),
      hWlift.map_smul c (ψGtT ψ) (hψGtT_lp hψ)] with p hc h1 hso hsw hgt_ae
    rw [hc, hnz, hz0, map_smul, map_smul, hso, hsw, hgt,
      show W' (c • ψGtT ψ) p.2 = c * W' (ψGtT ψ) p.2 from hgt_ae]
    simp only [Pi.smul_apply, smul_eq_mul, h1]; ring
  -- Helper: every predictable integrand vanishes a.e. for s > T, so I_w v is a.e. ℱp T-measurable
  have hMT_eq : ∀ u ∈ P, walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μp) T) u = u := by
    let MT := walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μp) T)
    let KT : Submodule ℝ (Lp ℝ 2 (ν.prod μp)) := LinearMap.eqLocus MT.toLinearMap LinearMap.id
    have hKT_cl : IsClosed (KT : Set (Lp ℝ 2 (ν.prod μp))) :=
      isClosed_eq MT.continuous continuous_id
    exact mem_closed_submodule_of_niceRect hKT_cl fun a b _ _ hb φ hφ hsupp Y _ hYinf ↦ by
      have hφ_lp : MemLp φ 2 (volume : Measure ℝ) :=
        hφ.continuous.memLp_of_hasCompactSupport hsupp
      refine Lp.ext ?_
      filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := μp) T)
          ((memLp_two_rect_prod (a := a) (b := b) hφ_lp hYinf).toLp _),
        (memLp_two_rect_prod (a := a) (b := b) hφ_lp hYinf).coeFn_toLp] with q h1 h2
      change ((walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μp) T)
          ((memLp_two_rect_prod (a := a) (b := b) hφ_lp hYinf).toLp _) :
          Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) q =
        (((memLp_two_rect_prod (a := a) (b := b) hφ_lp hYinf).toLp _ :
          Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) q
      rw [h1, h2]
      by_cases h : a < q.1.1 ∧ q.1.1 ≤ b
      · rw [ite_eq_left (h.2.trans hb), one_mul]
      · rw [ite_eq_right h, mul_zero]
  have hIw_adapted_T : ∀ v : P, ∃ Y : Ω × Ω' → ℝ, Measurable[ℱp T] Y ∧
      (I_w v : Ω × Ω' → ℝ) =ᵐ[μp] Y := fun v ↦ by
    have hpred := isLinePredictableWalshIntegrand_curry_coe v
    have hpredT := isLinePredictableWalshIntegrand_restrict_Iic T hpred
    obtain ⟨Y, hYm, hYae⟩ := hJ'.adapted_restrict hT.le hpred
    have hv_eq : v = ⟨hpredT.memLp.toLp _, hpredT.choose_spec⟩ := by
      refine Subtype.ext (Lp.ext ?_)
      have hMT := hMT_eq v.val v.property
      filter_upwards [Lp.ext_iff.mp hMT,
        walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := μp) T) v.val,
        hpredT.memLp.coeFn_toLp] with q hq h1 h2
      rw [h2, ← hq, h1]; dsimp only [Function.uncurry, Function.curry]
      by_cases hle : q.1.1 ≤ T <;> simp [hle]
    refine ⟨Y, hYm, ?_⟩
    rw [hv_eq]
    exact (hJ'.toLpIsometry_coeFn_ae hpredT.memLp hpredT.choose_spec).trans hYae
  -- Helper: I_o u has integral 0 and I_w v has integral 0
  have hIo_int0 : ∀ u : orthoSubspace hZp, ∫ p, (I_o u) p ∂μp = 0 := fun u ↦ by
    have hu0 : u = ⟨walshMulBddL2 (memLp_top_Ioi_spaceTime (μ := μp) 0) u.val,
        walshMulBddL2_Ioi_mem_orthoSubspace hZp 0 u⟩ := by
      refine Subtype.ext (Lp.ext ?_)
      have hpos : ∀ᵐ q ∂(ν.prod μp), 0 < q.1.1 := by
        have h1 : ∀ᵐ z ∂ν, 0 < z.1 := by
          dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
          exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
        exact Measure.quasiMeasurePreserving_fst.ae h1
      filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Ioi_spaceTime (μ := μp) 0) u.val, hpos]
        with q hq h0
      change (u.val : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _
      rw [hq, ite_eq_left h0, one_mul]
    rw [hu0, ← integral_condExp (ℱp.le 0)]
    exact integral_eq_zero_of_ae (condExp_orthoIntegralIsometry_Ioi_eq_zero hZp 0 u)
  have hIw_int0 : ∀ v : P, ∫ p, (I_w v) p ∂μp = 0 := fun v ↦ by
    have hpred := isLinePredictableWalshIntegrand_curry_coe v
    have hv_eq : v = ⟨hpred.memLp.toLp _, hpred.choose_spec⟩ := by
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [hpred.memLp.coeFn_toLp] with q hq; rw [hq]; rfl
    rw [hv_eq, integral_congr_ae (hJ'.toLpIsometry_coeFn_ae hpred.memLp hpred.choose_spec)]
    exact (hJ'.isometry _ hpred).2.1
  have hW_int0 : ∀ ψ, MemLp ψ 2 ν → ∫ p, W ψ p ∂μp = 0 := fun ψ hψ ↦ by
    have hi1 : Integrable (fun p ↦ (I_o (uNZ hψ)) p) μp := (Lp.memLp _).integrable one_le_two
    have hi2 : Integrable (fun p ↦ (I_w (uZ0 hψ)) p) μp := (Lp.memLp _).integrable one_le_two
    have hi12 : Integrable (fun p ↦ (I_o (uNZ hψ)) p + (I_w (uZ0 hψ)) p) μp := hi1.add hi2
    have hi3 : Integrable (fun p : Ω × Ω' ↦ W' (ψGtT ψ) p.2) μp :=
      (hWlift.memLp_two (ψGtT ψ)).integrable one_le_two
    rw [integral_congr_ae (hW_ae hψ), integral_add hi12 hi3, integral_add hi1 hi2,
      hIo_int0 (uNZ hψ), hIw_int0 (uZ0 hψ), hWlift.integral_eq_zero (ψGtT ψ) (hψGtT_lp hψ)]
    ring
  -- Cross-term orthogonality of I_w v against W' ψ_fut for ψ_fut vanishing on ≤ T
  have hIw_fut_orth : ∀ (v : P) (Y : Ω × Ω' → ℝ), Measurable[ℱp T] Y → MemLp Y ⊤ μp →
      ∀ (χ : ℝ × ℝ → ℝ), MemLp χ 2 ν → (∀ z : ℝ × ℝ, z.1 ≤ T → χ z = 0) →
      ∫ p, (Y p * (I_w v) p) * W' χ p.2 ∂μp = 0 := by
    intro v Y hYm hYinf χ hχ hχ_fut
    obtain ⟨U, hUm, hUae⟩ := hIw_adapted_T v
    have hYU_lp : MemLp (fun p ↦ Y p * U p) 2 μp := (hYinf.mul (Lp.memLp (I_w v))).ae_eq
      (hUae.mono fun p hp ↦ by change Y p * (I_w v) p = Y p * U p; rw [hp])
    have hind_YU : IndepFun (fun p : Ω × Ω' ↦ W' χ p.2) (fun p ↦ Y p * U p) μp :=
      indep_of_indep_of_le_right (hind_lift T hT.le χ hχ hχ_fut) (hYm.mul hUm).comap_le
    have hae : (fun p : Ω × Ω' ↦ (Y p * (I_w v) p) * W' χ p.2) =ᵐ[μp]
        fun p ↦ W' χ p.2 * (Y p * U p) := by
      filter_upwards [hUae] with p hp; rw [hp]; ring
    have hmul := IndepFun.integral_mul_eq_mul_integral hind_YU
      ((hW'm χ).comp measurable_snd).aestronglyMeasurable
      ((hYm.mul hUm).mono (ℱp.le T) le_rfl).aestronglyMeasurable
    simp only [Pi.mul_apply] at hmul
    rw [integral_congr_ae hae, hmul, hWlift.integral_eq_zero χ hχ, zero_mul]
  -- L^2 isometry of W (diagonal + polarization)
  have hW_sq : ∀ ψ, MemLp ψ 2 ν → ∫ p, W ψ p ^ 2 ∂μp = ∫ z, ψ z ^ 2 ∂ν := by
    intro ψ hψ
    have hint1 : Integrable (fun p ↦ (I_o (uNZ hψ)) p ^ 2) μp := (Lp.memLp _).integrable_sq
    have hint2 : Integrable (fun p ↦ (I_w (uZ0 hψ)) p ^ 2) μp := (Lp.memLp _).integrable_sq
    have hint3 : Integrable (fun p ↦ W' (ψGtT ψ) p.2 ^ 2) μp :=
      (hWlift.memLp_two (ψGtT ψ)).integrable_sq
    have hint12 : Integrable (fun p ↦ (I_o (uNZ hψ)) p * (I_w (uZ0 hψ)) p) μp :=
      (Lp.memLp _).integrable_mul (Lp.memLp _)
    have hint13 : Integrable (fun p ↦ (I_o (uNZ hψ)) p * W' (ψGtT ψ) p.2) μp :=
      (Lp.memLp _).integrable_mul (hWlift.memLp_two _)
    have hint23 : Integrable (fun p ↦ (I_w (uZ0 hψ)) p * W' (ψGtT ψ) p.2) μp :=
      (Lp.memLp _).integrable_mul (hWlift.memLp_two _)
    have hexp : (fun p ↦ W ψ p ^ 2) =ᵐ[μp] fun p ↦
        ((I_o (uNZ hψ)) p ^ 2 + (I_w (uZ0 hψ)) p ^ 2 + W' (ψGtT ψ) p.2 ^ 2) +
          (2 * ((I_o (uNZ hψ)) p * (I_w (uZ0 hψ)) p) +
           2 * ((I_o (uNZ hψ)) p * W' (ψGtT ψ) p.2) +
           2 * ((I_w (uZ0 hψ)) p * W' (ψGtT ψ) p.2)) := by
      filter_upwards [hW_ae hψ] with p hp; rw [hp]; ring
    have hc12 : ∫ p, (I_o (uNZ hψ)) p * (I_w (uZ0 hψ)) p ∂μp = 0 :=
      integral_orthoIntegralIsometry_mul_walsh_eq_zero hZ hW' hW'm hcausal' hind' hJ'
        (uNZ hψ) (uZ0 hψ)
    have hc13 : ∫ p, (I_o (uNZ hψ)) p * W' (ψGtT ψ) p.2 ∂μp = 0 :=
      integral_orthoIntegralIsometry_mul_whiteNoise_future_eq_zero hZ hT.le hW' hW'm hcausal'
        hind' (uNZ hψ) (hψGtT_lp hψ) (fun z hz ↦ ite_eq_right (not_lt.mpr hz))
    have hc23 : ∫ p, (I_w (uZ0 hψ)) p * W' (ψGtT ψ) p.2 ∂μp = 0 := by
      simpa only [one_mul] using hIw_fut_orth (uZ0 hψ) (fun _ ↦ 1) measurable_const
        (memLp_const 1) (ψGtT ψ) (hψGtT_lp hψ) (fun z hz ↦ ite_eq_right (not_lt.mpr hz))
    have hd1 : ∫ p, (I_o (uNZ hψ)) p ^ 2 ∂μp =
        ∫ q : (ℝ × ℝ) × Ω × Ω', posIndNZ T Zp q ^ 2 * ψIocT ψ q.1 ^ 2 ∂(ν.prod μp) := by
      rw [← lp_norm_sq_eq_integral_sq, I_o.norm_map]
      change ‖(uNZ hψ).val‖ ^ 2 = _
      rw [lp_norm_sq_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_posIndNZ (μ := μp) (T := T) hZp.measurable)
        (detSub hψ).val, hdet_coe hψ] with q h1 h2
      dsimp only [uNZ]; rw [h1, h2]; ring
    have hd2 : ∫ p, (I_w (uZ0 hψ)) p ^ 2 ∂μp =
        ∫ q : (ℝ × ℝ) × Ω × Ω', posIndZ0 T Zp q ^ 2 * ψIocT ψ q.1 ^ 2 ∂(ν.prod μp) := by
      rw [← lp_norm_sq_eq_integral_sq, I_w.norm_map]
      change ‖(uZ0 hψ).val‖ ^ 2 = _
      rw [lp_norm_sq_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_posIndZ0 (μ := μp) (T := T) hZp.measurable)
        (detSub hψ).val, hdet_coe hψ] with q h1 h2
      dsimp only [uZ0]; rw [h1, h2]; ring
    have hd3 : ∫ p, W' (ψGtT ψ) p.2 ^ 2 ∂μp = ∫ z, ψGtT ψ z ^ 2 ∂ν := by
      simpa only [sq] using hWlift.integral_mul_eq (ψGtT ψ) (ψGtT ψ) (hψGtT_lp hψ) (hψGtT_lp hψ)
    have hA12 : Integrable (fun p ↦ (I_o (uNZ hψ)) p ^ 2 + (I_w (uZ0 hψ)) p ^ 2) μp :=
      hint1.add hint2
    have hA : Integrable (fun p ↦ (I_o (uNZ hψ)) p ^ 2 + (I_w (uZ0 hψ)) p ^ 2 +
        W' (ψGtT ψ) p.2 ^ 2) μp := hA12.add hint3
    have hB1 : Integrable (fun p ↦ 2 * ((I_o (uNZ hψ)) p * (I_w (uZ0 hψ)) p)) μp :=
      hint12.const_mul 2
    have hB2 : Integrable (fun p ↦ 2 * ((I_o (uNZ hψ)) p * W' (ψGtT ψ) p.2)) μp :=
      hint13.const_mul 2
    have hB3 : Integrable (fun p ↦ 2 * ((I_w (uZ0 hψ)) p * W' (ψGtT ψ) p.2)) μp :=
      hint23.const_mul 2
    have hB12 : Integrable (fun p ↦ 2 * ((I_o (uNZ hψ)) p * (I_w (uZ0 hψ)) p) +
        2 * ((I_o (uNZ hψ)) p * W' (ψGtT ψ) p.2)) μp := hB1.add hB2
    have hB : Integrable (fun p ↦ 2 * ((I_o (uNZ hψ)) p * (I_w (uZ0 hψ)) p) +
        2 * ((I_o (uNZ hψ)) p * W' (ψGtT ψ) p.2) +
        2 * ((I_w (uZ0 hψ)) p * W' (ψGtT ψ) p.2)) μp := hB12.add hB3
    rw [integral_congr_ae hexp, integral_add hA hB, integral_add hA12 hint3,
      integral_add hint1 hint2, integral_add hB12 hB3, integral_add hB1 hB2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hc12, hc13, hc23, hd1, hd2, hd3]
    have hsum12 : (∫ q : (ℝ × ℝ) × Ω × Ω', posIndNZ T Zp q ^ 2 * ψIocT ψ q.1 ^ 2 ∂(ν.prod μp)) +
        (∫ q : (ℝ × ℝ) × Ω × Ω', posIndZ0 T Zp q ^ 2 * ψIocT ψ q.1 ^ 2 ∂(ν.prod μp)) =
        ∫ z, ψIocT ψ z ^ 2 ∂ν := by
      have hi1 : Integrable (fun q : (ℝ × ℝ) × Ω × Ω' ↦
          posIndNZ T Zp q ^ 2 * ψIocT ψ q.1 ^ 2) (ν.prod μp) := by
        refine (Lp.memLp (uNZ hψ).val).integrable_sq.congr ?_
        filter_upwards [walshMulBddL2_coeFn_ae
          (memLp_top_posIndNZ (μ := μp) (T := T) hZp.measurable)
          (detSub hψ).val, hdet_coe hψ] with q h1 h2; dsimp only [uNZ]; rw [h1, h2]; ring
      have hi2 : Integrable (fun q : (ℝ × ℝ) × Ω × Ω' ↦
          posIndZ0 T Zp q ^ 2 * ψIocT ψ q.1 ^ 2) (ν.prod μp) := by
        refine (Lp.memLp (uZ0 hψ).val).integrable_sq.congr ?_
        filter_upwards [walshMulBddL2_coeFn_ae
          (memLp_top_posIndZ0 (μ := μp) (T := T) hZp.measurable)
          (detSub hψ).val, hdet_coe hψ] with q h1 h2; dsimp only [uZ0]; rw [h1, h2]; ring
      rw [← integral_add hi1 hi2]
      have hpt : (fun q : (ℝ × ℝ) × Ω × Ω' ↦
            posIndNZ T Zp q ^ 2 * ψIocT ψ q.1 ^ 2 + posIndZ0 T Zp q ^ 2 * ψIocT ψ q.1 ^ 2) =
          fun q ↦ ψIocT ψ q.1 ^ 2 * (1 : ℝ) := by
        ext q; rw [posIndNZ_def, posIndZ0_def]; by_cases h : posEvalZ T Zp q = 0 <;> simp [h]
      rw [hpt, integral_prod_mul (f := fun z ↦ ψIocT ψ z ^ 2) (g := fun _ : Ω × Ω' ↦ (1 : ℝ)),
        integral_const, probReal_univ, one_smul, mul_one]
    rw [hsum12, ← integral_add (hψIocT_lp hψ).integrable_sq (hψGtT_lp hψ).integrable_sq]
    have hpos : ∀ᵐ z ∂ν, 0 < z.1 := by
      dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    have hsplit : (fun z ↦ ψIocT ψ z ^ 2 + ψGtT ψ z ^ 2) =ᵐ[ν] fun z ↦ ψ z ^ 2 := by
      filter_upwards [hpos] with z hz
      dsimp only [ψIocT, ψGtT]
      by_cases hT' : z.1 ≤ T
      · simp [hz, hT', not_lt.mpr hT']
      · simp [hz, hT', not_le.mp hT']
    rw [integral_congr_ae hsplit]; ring
  have hW_mul : ∀ ψ₁ ψ₂, MemLp ψ₁ 2 ν → MemLp ψ₂ 2 ν →
      ∫ p, W ψ₁ p * W ψ₂ p ∂μp = ∫ z, ψ₁ z * ψ₂ z ∂ν := by
    intro ψ₁ ψ₂ h₁ h₂
    have h12 := hW_sq (ψ₁ + ψ₂) (h₁.add h₂)
    have hsq1 := hW_sq ψ₁ h₁
    have hsq2 := hW_sq ψ₂ h₂
    have haeL : (fun p ↦ W (ψ₁ + ψ₂) p ^ 2) =ᵐ[μp]
        fun p ↦ (W ψ₁ p ^ 2 + W ψ₂ p ^ 2) + 2 * (W ψ₁ p * W ψ₂ p) := by
      filter_upwards [hW_add ψ₁ ψ₂ h₁ h₂] with p hp; rw [hp, Pi.add_apply]; ring
    have haeR : (fun z ↦ (ψ₁ + ψ₂) z ^ 2) =
        fun z ↦ (ψ₁ z ^ 2 + ψ₂ z ^ 2) + 2 * (ψ₁ z * ψ₂ z) := by
      ext z; rw [Pi.add_apply]; ring
    have hL1 : Integrable (fun p ↦ W ψ₁ p ^ 2) μp := (hW_lp ψ₁).integrable_sq
    have hL2 : Integrable (fun p ↦ W ψ₂ p ^ 2) μp := (hW_lp ψ₂).integrable_sq
    have hL12 : Integrable (fun p ↦ W ψ₁ p ^ 2 + W ψ₂ p ^ 2) μp := hL1.add hL2
    have hLm : Integrable (fun p ↦ 2 * (W ψ₁ p * W ψ₂ p)) μp :=
      ((hW_lp ψ₁).integrable_mul (hW_lp ψ₂)).const_mul 2
    have hR1 : Integrable (fun z ↦ ψ₁ z ^ 2) ν := h₁.integrable_sq
    have hR2 : Integrable (fun z ↦ ψ₂ z ^ 2) ν := h₂.integrable_sq
    have hR12 : Integrable (fun z ↦ ψ₁ z ^ 2 + ψ₂ z ^ 2) ν := hR1.add hR2
    have hRm : Integrable (fun z ↦ 2 * (ψ₁ z * ψ₂ z)) ν := (h₁.integrable_mul h₂).const_mul 2
    rw [integral_congr_ae haeL, integral_add hL12 hLm, integral_add hL1 hL2, integral_const_mul,
      haeR, integral_add hR12 hRm, integral_add hR1 hR2, integral_const_mul] at h12
    linarith
  -- Causality of W
  have hcausal_W : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 ν →
      (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → ∃ Y : Ω × Ω' → ℝ, Measurable[ℱp t] Y ∧ W ψ =ᵐ[μp] Y := by
    intro t ht ψ hψ hsupp
    have hunz_eq : uNZ hψ =
        ⟨walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μp) t) (uNZ hψ).val,
          walshMulBddL2_Iic_mem_orthoSubspace hZp t (uNZ hψ)⟩ := by
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := μp) t) (uNZ hψ).val,
        walshMulBddL2_coeFn_ae (memLp_top_posIndNZ (μ := μp) (T := T) hZp.measurable)
          (detSub hψ).val,
        hdet_coe hψ] with q h1 h2 h3
      change ((uNZ hψ).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _
      rw [h1]; dsimp only [uNZ]; rw [h2, h3]; dsimp only [ψIocT]
      by_cases hle : q.1.1 ≤ t
      · simp [hle]
      · simp [hle, hsupp q.1 (not_le.mp hle)]
    obtain ⟨Y₁, hY₁m, hY₁ae⟩ := orthoIntegralIsometry_adapted_Iic hZp t (uNZ hψ)
    have hI1_ae : (I_o (uNZ hψ) : Ω × Ω' → ℝ) =ᵐ[μp] Y₁ := by rw [hunz_eq]; exact hY₁ae
    have hpredZ0 := isLinePredictableWalshIntegrand_curry_coe (uZ0 hψ)
    have hpredZ0_t := isLinePredictableWalshIntegrand_restrict_Iic t hpredZ0
    obtain ⟨Y₂, hY₂m, hY₂ae⟩ := hJ'.adapted_restrict ht hpredZ0
    have huz0_eq : uZ0 hψ = ⟨hpredZ0_t.memLp.toLp _, hpredZ0_t.choose_spec⟩ := by
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_posIndZ0 (μ := μp) (T := T) hZp.measurable)
          (detSub hψ).val, hdet_coe hψ, hpredZ0_t.memLp.coeFn_toLp] with q h1 h2 h3
      change ((uZ0 hψ).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _
      rw [h3]; dsimp only [Function.uncurry, Function.curry]
      by_cases hle : q.1.1 ≤ t
      · rw [ite_eq_left hle]
      · rw [ite_eq_right hle]; dsimp only [uZ0]; rw [h1, h2]
        simp [ψIocT, hsupp q.1 (not_le.mp hle)]
    have hI2_ae : (I_w (uZ0 hψ) : Ω × Ω' → ℝ) =ᵐ[μp] Y₂ := by
      rw [huz0_eq]
      exact (hJ'.toLpIsometry_coeFn_ae hpredZ0_t.memLp hpredZ0_t.choose_spec).trans hY₂ae
    have hY3 : ∃ Y₃ : Ω × Ω' → ℝ, Measurable[ℱp t] Y₃ ∧
        (fun p : Ω × Ω' ↦ W' (ψGtT ψ) p.2) =ᵐ[μp] Y₃ := by
      by_cases htT : t ≤ T
      · have hgt0 : ψGtT ψ = 0 := by
          ext z; dsimp only [ψGtT, splitGtT]
          by_cases h : T < z.1
          · rw [ite_eq_left h, hsupp z (htT.trans_lt h)]; rfl
          · rw [ite_eq_right h]; rfl
        refine ⟨0, measurable_const, ?_⟩
        rw [hgt0]; exact hWlift.map_zero
      · refine ⟨fun p ↦ W' (ψGtT ψ) p.2, hcausal_lift t ht (ψGtT ψ) (hψGtT_lp hψ) fun z hz ↦ ?_,
          EventuallyEq.rfl⟩
        dsimp only [ψGtT, splitGtT]; by_cases h : T < z.1 <;> simp [h, hsupp z hz]
    obtain ⟨Y₃, hY₃m, hY₃ae⟩ := hY3
    refine ⟨fun p ↦ Y₁ p + Y₂ p + Y₃ p, (hY₁m.add hY₂m).add hY₃m, ?_⟩
    filter_upwards [hW_ae hψ, hI1_ae, hI2_ae, hY₃ae] with p hp h1 h2 h3
    rw [hp, h1, h2, h3]
  -- Lévy one-step conditional characteristic function on rectangles (s, t] × φ
  have hrect_cf := splitNoise_rect_condCharFun hT hlam hZ hW' hW'm hcausal' hind' hWlift
    hind_lift hJ' hW_ae hW_lp hW_zero hW_add hW_smul hW_sq hcausal_W hIw_fut_orth
  -- Invoke whiteNoise_and_indep_of_rect_condCharFun!
  obtain ⟨hW_wn, hind_W⟩ := whiteNoise_and_indep_of_rect_condCharFun hWm hW_lp
    (fun ψ hnot ↦ by dsimp only [W]; exact dite_eq_right hnot)
    hW_zero hW_add hW_smul hW_int0 hW_mul hcausal_W hrect_cf
  -- Build Walsh integral J for W
  obtain ⟨J, hJ⟩ := exists_isLineWalshIntegralFor_of_causal (T := T) hW_wn hcausal_W hind_W
  refine ⟨Ω', mΩ', μ', hprob', ℱ', W, J, hJ,
    walshIntegral_rep_of_split hJ' hJ hlam hZ fun a b ha _ hb φ hφ_lp ↦ ?_⟩
  let ψab : ℝ × ℝ → ℝ := fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0
  have hψab_lp : MemLp ψab 2 ν := memLp_two_rect_spaceTime hφ_lp
  have hψab_gtT : ψGtT ψab = 0 := by
    ext z; dsimp only [ψGtT, splitGtT, ψab]
    by_cases hT' : T < z.1
    · rw [ite_eq_left hT', ite_eq_right fun hc ↦ not_lt.mpr (hc.2.trans hb) hT']; rfl
    · rw [ite_eq_right hT']; rfl
  let hpred := isLinePredictableWalshIntegrand_of_det (μ := μp) (ℱ := ℱp) (T := T) hψab_lp
    (fun _ hz ↦ ite_eq_right fun h ↦ hz ⟨ha.trans h.1, h.2.trans hb⟩)
  have hd_eq : detSub hψab_lp = ⟨hpred.memLp.toLp _, hpred.choose_spec⟩ := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hdet_coe hψab_lp, hpred.memLp.coeFn_toLp] with q h1 h2
    change ((detSub hψab_lp).val : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _
    rw [h1, h2]; dsimp only [Function.uncurry, ψIocT, splitIocT, ψab]
    by_cases h : a < q.1.1 ∧ q.1.1 ≤ b
    · rw [ite_eq_left ⟨ha.trans h.1, h.2.trans hb⟩, ite_eq_left h]
    · by_cases h0T : 0 < q.1.1 ∧ q.1.1 ≤ T <;> simp [h, h0T]
  have huNZ_eq : uNZ hψab_lp = ⟨Mnz (hpred.memLp.toLp _),
      walshMulBddL2_posIndNZ_mem_orthoSubspace hZp hlam hpred.choose_spec⟩ :=
    Subtype.ext (congrArg (fun d : P ↦ Mnz d.val) hd_eq)
  have huZ0_eq : uZ0 hψab_lp = ⟨Mz0 (hpred.memLp.toLp _),
      walshMulBddL2_posIndZ0_mem_predictable hZp hpred.choose_spec⟩ :=
    Subtype.ext (congrArg (fun d : P ↦ Mz0 d.val) hd_eq)
  filter_upwards [hW_ae hψab_lp, hWlift.map_zero] with p h1 h0
  rw [h1, hψab_gtT, show W' 0 p.2 = 0 from h0, add_zero, huNZ_eq, huZ0_eq]

/-- **Walsh / Bertini–Giacomin martingale representation**: every positive-time SHE martingale
solution `Z` (for any $\lambda \in \mathbb{R}$, $\alpha > 0$, $T > 0$) lifts to an enlarged
product filtered probability space `(Ω × Ω', μ ⊗ μ', ℱ ⊗ ℱ')` carrying a causal space-time white
noise `W` and its adapted Walsh integral `J` such that every positive-time linear martingale equals
the Walsh integral of $\lambda Z(s, y) \varphi(y) \mathbf{1}_{(a, b]}(s)$. -/
theorem exists_lifted_walshIntegral_of_posTimeSheMartingale
    (hT : 0 < T) (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (μ' : Measure Ω') (_ : IsProbabilityMeasure μ')
      (ℱ' : Filtration ℝ mΩ') (W : (ℝ × ℝ → ℝ) → Ω × Ω' → ℝ)
      (J : (ℝ × ℝ → Ω × Ω' → ℝ) → Ω × Ω' → ℝ),
      IsLineWalshIntegralFor (μ.prod μ') (prodFiltration ℱ ℱ') T W J ∧
      ∀ (a b : ℝ) (ha : 0 < a) (_ : a ≤ b) (hb : b ≤ T) (φ : ℝ → ℝ)
        (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ),
        let H : ℝ × ℝ → Ω × Ω' → ℝ := fun z p ↦
          if h : z.1 ∈ Ioc a b then lam * Z p.1 ⟨z.1, ha.trans h.1, h.2.trans hb⟩ z.2 * φ z.2
          else 0
        IsLinePredictableWalshIntegrand (μ.prod μ') (prodFiltration ℱ ℱ') T H ∧
        shePosLinearMartingale α a (fun p : Ω × Ω' ↦ Z p.1) φ b =ᵐ[μ.prod μ'] J H := by
  by_cases hlam : lam = 0
  · subst hlam
    have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
    obtain ⟨Ω', mΩ', μ', hprob', ℱ', W', hW', hW'm, hcausal', hind'⟩ :=
      exists_causal_whiteNoise_allTime
    obtain ⟨_, _, _, ⟨J', hJ'⟩⟩ :=
      exists_lifted_aux_walshIntegral (μ := μ) (μ' := μ') (ℱ := ℱ) (ℱ' := ℱ') (T := T)
        hW' hW'm hcausal' hind'
    let μp := μ.prod μ'
    let ℱp := prodFiltration ℱ ℱ'
    let hZp := hZ.prod_fst (μ' := μ') (ℱ' := ℱ')
    refine ⟨Ω', mΩ', μ', hprob', ℱ', fun ψ p ↦ W' ψ p.2, J', hJ',
      fun a b ha hab hb φ hφ hsupp ↦ ?_⟩
    let H : ℝ × ℝ → Ω × Ω' → ℝ := fun z p ↦
      if h : z.1 ∈ Ioc a b then 0 * Z p.1 ⟨z.1, ha.trans h.1, h.2.trans hb⟩ z.2 * φ z.2 else 0
    have hH0 : H = 0 := by ext z p; dsimp only [H]; split_ifs <;> simp
    have hH_pred : IsLinePredictableWalshIntegrand μp ℱp T H := by
      rw [hH0]
      exact isLinePredictableWalshIntegrand_of_det (MemLp.zero (p := 2)) (fun _ _ ↦ rfl)
    refine ⟨hH_pred, ?_⟩
    let g : OrthoGen μp ℱp T α 0 (fun p : Ω × Ω' ↦ Z p.1) :=
      ⟨a, b, ha, hab, hb, φ, hφ, hsupp, fun _ ↦ 1, measurable_const, memLp_const 1⟩
    have hg0 : g.toSub hZp = 0 := by
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [(g.fnMemLp hZp).coeFn_toLp,
        Lp.coeFn_zero ℝ 2 (posHalfLineSpaceTimeMeasure.prod μp)] with p h1 h0
      change (g.toLp hZp : (ℝ × ℝ) × Ω × Ω' → ℝ) p =
        ((0 : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) p
      rw [show (g.toLp hZp) p = g.fn p from h1, h0, Pi.zero_apply, OrthoGen.fn_def]
      split_ifs <;> simp
    have hM0 : shePosLinearMartingale α a (fun p : Ω × Ω' ↦ Z p.1) φ b =ᵐ[μp] 0 := by
      filter_upwards [orthoIntegralIsometry_coeFn_gen hZp g, Lp.coeFn_zero ℝ 2 μp] with p h1 h0
      rw [hg0, map_zero, h0, Pi.zero_apply, OrthoGen.val_def] at h1
      dsimp only [g] at h1
      simp only [Pi.zero_apply, one_mul] at h1 ⊢
      exact h1.symm
    have hJ0 : J' H =ᵐ[μp] 0 := by
      rw [hH0]
      exact (hJ'.det_eq 0 MemLp.zero (fun _ _ ↦ rfl)).trans hJ'.whiteNoise.map_zero
    exact hM0.trans hJ0.symm
  · exact exists_lifted_walshIntegral_of_posTimeSheMartingale_nonzero hT hlam hZ

end MartingaleRepresentation


end ProbabilityTheory
