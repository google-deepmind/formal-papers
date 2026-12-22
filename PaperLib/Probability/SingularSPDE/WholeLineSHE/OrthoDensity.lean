/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.OrthoIntegral

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Zero-Set Predictability and Subspace Density for Orthogonal SHE Integrals

This file proves the $L^2(\nu \otimes \mu)$ density and subspace-inclusion theorems linking
`lineWalshPredictableSubspace` and `orthoSubspace`:

* `mem_closed_submodule_of_niceRect`: any closed submodule containing smooth compactly supported
  positive-time rectangles `1_{(a, b]} φ Y` ($0 < a < b \le T$) contains
  `lineWalshPredictableSubspace μ ℱ T`.
* `tendsto_grid_freeze_L2`: unified time-space grid freezing in $L^2(\nu \otimes \mu)$ for
  continuous bounded functions of `Z(s, y)`.
* `walshMulBddL2_posIndNZ_mem_predictable` & `walshMulBddL2_posIndZ0_mem_predictable`:
  multiplication by $\mathbf{1}_{\{Z \ne 0\}}$ and $\mathbf{1}_{\{Z = 0\}}$ preserves
  `lineWalshPredictableSubspace`.
* `walshMulBddL2_posIndNZ_mem_orthoSubspace`: when $\lambda \ne 0$, multiplying any predictable
  Walsh integrand by $\mathbf{1}_{\{Z \ne 0\}}$ lands inside `orthoSubspace hZ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace ProbabilityTheory

section PosZeroSet

variable {Ω : Type*}

/-- Pointwise evaluation of `Z` extended by `0` outside $(0, T]$. -/
def posEvalZ (T : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (p : (ℝ × ℝ) × Ω) : ℝ :=
  if h : p.1.1 ∈ Ioc (0 : ℝ) T then Z p.2 ⟨p.1.1, h⟩ p.1.2 else 0

lemma posEvalZ_def (T : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (p : (ℝ × ℝ) × Ω) :
    posEvalZ T Z p = if h : p.1.1 ∈ Ioc (0 : ℝ) T then Z p.2 ⟨p.1.1, h⟩ p.1.2 else 0 := rfl

/-- Indicator of the nonzero set $\{Z(s, y) \ne 0\}$ on $(0, T] \times \mathbb{R} \times \Omega$. -/
def posIndNZ (T : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (p : (ℝ × ℝ) × Ω) : ℝ :=
  if posEvalZ T Z p ≠ 0 then 1 else 0

lemma posIndNZ_def (T : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (p : (ℝ × ℝ) × Ω) :
    posIndNZ T Z p = if posEvalZ T Z p ≠ 0 then 1 else 0 := rfl

/-- Indicator of the zero set $\{Z(s, y) = 0\}$ on $(0, T] \times \mathbb{R} \times \Omega$. -/
def posIndZ0 (T : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (p : (ℝ × ℝ) × Ω) : ℝ :=
  if posEvalZ T Z p = 0 then 1 else 0

lemma posIndZ0_def (T : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (p : (ℝ × ℝ) × Ω) :
    posIndZ0 T Z p = if posEvalZ T Z p = 0 then 1 else 0 := rfl

@[simp] lemma posIndNZ_add_posIndZ0 (T : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
    (p : (ℝ × ℝ) × Ω) : posIndNZ T Z p + posIndZ0 T Z p = 1 := by
  dsimp only [posIndNZ, posIndZ0]; by_cases h : posEvalZ T Z p = 0 <;> simp [h]

@[simp] lemma posIndNZ_mul_posIndZ0 (T : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
    (p : (ℝ × ℝ) × Ω) : posIndNZ T Z p * posIndZ0 T Z p = 0 := by
  dsimp only [posIndNZ, posIndZ0]; by_cases h : posEvalZ T Z p = 0 <;> simp [h]

end PosZeroSet

section ZeroSetAndDensity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {T α lam : ℝ} {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}

/-- Joint measurability of `posEvalZ T Z` whenever `Z` is measurable. -/
lemma measurable_posEvalZ (hZm : Measurable Z) : Measurable (posEvalZ T Z) := by
  by_cases hT : 0 < T
  · let clamp : ℝ → Ioc (0 : ℝ) T := fun r ↦
      if h : r ∈ Ioc (0 : ℝ) T then ⟨r, h⟩ else ⟨T, hT, le_rfl⟩
    have hclamp_m : Measurable clamp := by
      refine (MeasurableEmbedding.subtypeVal measurableSet_Ioc).measurable_comp_iff.mp ?_
      have hcoe : (Subtype.val ∘ clamp) = fun r ↦ if r ∈ Ioc (0 : ℝ) T then r else T := by
        ext r; dsimp only [Function.comp_apply, clamp]; split_ifs <;> rfl
      rw [hcoe]
      exact measurable_id.ite measurableSet_Ioc measurable_const
    have heval_cont : Continuous (fun q : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × (Ioc (0 : ℝ) T × ℝ) ↦
        q.1 q.2.1 q.2.2) :=
      continuous_eval.comp ((continuous_eval.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
    have hZclamp_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (clamp p.1.1) p.1.2) :=
      heval_cont.measurable.comp ((hZm.comp measurable_snd).prodMk
        ((hclamp_m.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)))
    have heq : posEvalZ T Z = fun p ↦ if p.1.1 ∈ Ioc (0 : ℝ) T then
        Z p.2 (clamp p.1.1) p.1.2 else 0 := by
      ext p; dsimp only [posEvalZ, clamp]
      by_cases h : p.1.1 ∈ Ioc (0 : ℝ) T
      · rw [dite_eq_left h, ite_eq_left h, dite_eq_left h]
      · rw [dite_eq_right h, ite_eq_right h]
    rw [heq]
    exact hZclamp_m.ite (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst))
      measurable_const
  · have heq : posEvalZ T Z = 0 := by
      ext p; dsimp only [posEvalZ]
      exact dite_eq_right fun h ↦ hT (h.1.trans_le h.2)
    rw [heq]; exact measurable_const

/-- `posIndNZ T Z` belongs to $L^\infty(\nu \otimes \mu)$. -/
lemma memLp_top_posIndNZ (hZm : Measurable Z) :
    MemLp (posIndNZ T Z) ⊤ (posHalfLineSpaceTimeMeasure.prod μ) := by
  have hm : MeasurableSet {p : (ℝ × ℝ) × Ω | posEvalZ T Z p ≠ 0} :=
    (measurableSet_eq_fun (measurable_posEvalZ hZm) measurable_const).compl
  exact memLp_top_of_bound (measurable_const.ite hm measurable_const).aestronglyMeasurable 1
    (.of_forall fun p ↦ by dsimp only [posIndNZ]; split_ifs <;> norm_num)

/-- `posIndZ0 T Z` belongs to $L^\infty(\nu \otimes \mu)$. -/
lemma memLp_top_posIndZ0 (hZm : Measurable Z) :
    MemLp (posIndZ0 T Z) ⊤ (posHalfLineSpaceTimeMeasure.prod μ) := by
  have hm : MeasurableSet {p : (ℝ × ℝ) × Ω | posEvalZ T Z p = 0} :=
    measurableSet_eq_fun (measurable_posEvalZ hZm) measurable_const
  exact memLp_top_of_bound (measurable_const.ite hm measurable_const).aestronglyMeasurable 1
    (.of_forall fun p ↦ by dsimp only [posIndZ0]; split_ifs <;> norm_num)

private lemma lp_finset_sum_coeFn_ae {α ι : Type*} [MeasurableSpace α] {ρ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i, MemLp (f i) 2 ρ) :
    ((∑ i ∈ s, (hf i).toLp (f i) : Lp ℝ 2 ρ) : α → ℝ) =ᵐ[ρ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 ρ] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add ((hf i).toLp (f i)) (∑ j ∈ s, (hf j).toLp (f j)),
      (hf i).coeFn_toLp, ih] with x ha h1 h2
    rw [ha, Pi.add_apply, h1, h2, Finset.sum_insert hi]

private lemma lp_double_sum_coeFn_ae {α ι κ : Type*} [MeasurableSpace α] {ρ : Measure α}
    [Fintype ι] [Fintype κ] (f : ι → κ → α → ℝ) (hf : ∀ i j, MemLp (f i j) 2 ρ) :
    ((∑ i : ι, ∑ j : κ, (hf i j).toLp (f i j) : Lp ℝ 2 ρ) : α → ℝ) =ᵐ[ρ]
      fun x ↦ ∑ i : ι, ∑ j : κ, f i j x := by
  classical
  have hinner : ∀ i : ι, ((∑ j : κ, (hf i j).toLp (f i j) : Lp ℝ 2 ρ) : α → ℝ) =ᵐ[ρ]
      fun x ↦ ∑ j : κ, f i j x := fun i ↦ lp_finset_sum_coeFn_ae Finset.univ (f i) (hf i)
  have hind : ∀ s : Finset ι,
      ((∑ i ∈ s, ∑ j : κ, (hf i j).toLp (f i j) : Lp ℝ 2 ρ) : α → ℝ) =ᵐ[ρ]
        fun x ↦ ∑ i ∈ s, ∑ j : κ, f i j x := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 ρ] with x hx
      simpa only [Finset.sum_empty, Pi.zero_apply] using hx
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (∑ j : κ, (hf i j).toLp (f i j))
          (∑ k ∈ s, ∑ j : κ, (hf k j).toLp (f k j)), hinner i, ih] with x ha h1 h2
      rw [ha, Pi.add_apply, h1, h2, Finset.sum_insert hi]
  exact hind Finset.univ

/-- Any closed submodule of $L^2(\nu \otimes \mu)$ containing all smooth compactly supported
positive-time rectangles `1_{(a, b]} φ Y` ($0 < a < b \le T$) contains
`lineWalshPredictableSubspace μ ℱ T`. -/
theorem mem_closed_submodule_of_niceRect [IsProbabilityMeasure μ]
    {L : Submodule ℝ (Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))}
    (hL : IsClosed (L : Set (Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))))
    (hrect : ∀ (a b : ℝ) (_ : 0 < a) (_ : a < b) (_ : b ≤ T) (φ : ℝ → ℝ)
      (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
      (Y : Ω → ℝ) (_ : Measurable[ℱ a] Y) (hYinf : MemLp Y ⊤ μ),
      (memLp_two_rect_prod (hφ.continuous.memLp_of_hasCompactSupport hsupp) hYinf).toLp
        (fun p : (ℝ × ℝ) × Ω ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) ∈ L) :
    lineWalshPredictableSubspace μ ℱ T ≤ L := by
  let ν := posHalfLineSpaceTimeMeasure
  have hpos_L2 : ∀ (a b : ℝ), 0 < a → a < b → b ≤ T → ∀ (φ : ℝ → ℝ)
      (hφ : MemLp φ 2 (volume : Measure ℝ)) (Y : Ω → ℝ),
      Measurable[ℱ a] Y → ∀ (hYinf : MemLp Y ⊤ μ),
      (memLp_two_rect_prod hφ hYinf).toLp
        (fun p : (ℝ × ℝ) × Ω ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) ∈ L := by
    intro a b ha hab hb φ hφ Y hYm hYinf
    change _ ∈ (L : Set (Lp ℝ 2 (ν.prod μ)))
    rw [← hL.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    let MY : ℝ := (eLpNormEssSup Y μ).toReal
    have hY_bd : ∀ᵐ om ∂μ, |Y om| ≤ MY := by
      filter_upwards [ae_le_eLpNormEssSup (f := Y) (μ := μ)] with om hom
      have hfin : eLpNormEssSup Y μ ≠ ⊤ := by
        rw [← eLpNorm_exponent_top hYinf.aestronglyMeasurable]; exact hYinf.eLpNorm_ne_top
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
        ← Real.eNorm_eq_ofReal_abs]
      exact hom
    let C : ℝ := (b - a) * (MY ^ 2 + 1)
    have hC_pos : 0 < C := mul_pos (sub_pos.mpr hab) (by positivity)
    obtain ⟨ψ, hψ_sm, hψ_supp, hψ_dist⟩ :=
      exists_smooth_compactSupport_L2 hφ (show 0 < ε ^ 2 / (4 * C) by positivity)
    have hψ_lp : MemLp ψ 2 (volume : Measure ℝ) :=
      hψ_sm.continuous.memLp_of_hasCompactSupport hψ_supp
    let u := (memLp_two_rect_prod hφ hYinf).toLp
      (fun p : (ℝ × ℝ) × Ω ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0)
    let v := (memLp_two_rect_prod hψ_lp hYinf).toLp
      (fun p : (ℝ × ℝ) × Ω ↦ if a < p.1.1 ∧ p.1.1 ≤ b then ψ p.1.2 * Y p.2 else 0)
    refine ⟨v, hrect a b ha hab hb ψ hψ_sm hψ_supp Y hYm hYinf, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖u - v‖ ^ 2 ≤ ε ^ 2 / 4 := by
      rw [lp_norm_sq_eq_integral_sq]
      have hae : (fun p : (ℝ × ℝ) × Ω ↦ ((u - v) p) ^ 2) =ᵐ[ν.prod μ]
          fun p ↦ (if a < p.1.1 ∧ p.1.1 ≤ b then (φ p.1.2 - ψ p.1.2) ^ 2 else 0) * Y p.2 ^ 2 := by
        filter_upwards [Lp.coeFn_sub u v, (memLp_two_rect_prod hφ hYinf).coeFn_toLp,
          (memLp_two_rect_prod hψ_lp hYinf).coeFn_toLp] with p hs hu hv
        rw [hs, Pi.sub_apply, show u p = _ from hu, show v p = _ from hv]
        by_cases h : a < p.1.1 ∧ p.1.1 ≤ b
        · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]; ring
        · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; ring
      rw [integral_congr_ae hae, integral_prod_mul
        (f := fun z : ℝ × ℝ ↦ if a < z.1 ∧ z.1 ≤ b then (φ z.2 - ψ z.2) ^ 2 else 0)
        (g := fun om : Ω ↦ Y om ^ 2)]
      have hleft : ∫ z : ℝ × ℝ, (if a < z.1 ∧ z.1 ≤ b then (φ z.2 - ψ z.2) ^ 2 else 0) ∂ν =
          (b - a) * ∫ y : ℝ, (ψ y - φ y) ^ 2 := by
        have hrew : (fun z : ℝ × ℝ ↦ if a < z.1 ∧ z.1 ≤ b then (φ z.2 - ψ z.2) ^ 2 else 0) =
            fun z ↦ ((Ioc a b).indicator (fun _ ↦ (1 : ℝ)) z.1) * (ψ z.2 - φ z.2) ^ 2 := by
          ext z; by_cases hz : z.1 ∈ Ioc a b
          · rw [ite_eq_left (mem_Ioc.mp hz), indicator_of_mem hz, one_mul]; ring
          · rw [ite_eq_right (fun h ↦ hz (mem_Ioc.mpr h)), indicator_of_notMem hz, zero_mul]
        dsimp only [ν]; rw [hrew, posHalfLineSpaceTimeMeasure_def, integral_prod_mul
          (f := (Ioc a b).indicator (fun _ ↦ (1 : ℝ))) (g := fun y ↦ (ψ y - φ y) ^ 2),
          integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real_def,
          Measure.restrict_apply measurableSet_Ioc,
          inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)),
          Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul, mul_one]
      have hright : ∫ om, Y om ^ 2 ∂μ ≤ MY ^ 2 + 1 := by
        have hle : ∫ om, Y om ^ 2 ∂μ ≤ ∫ _ : Ω, MY ^ 2 ∂μ :=
          integral_mono_ae (hYinf.mono_exponent le_top).integrable_sq (integrable_const _)
            (hY_bd.mono fun om hom ↦ by
              change Y om ^ 2 ≤ MY ^ 2
              rw [← sq_abs (Y om)]; exact pow_le_pow_left₀ (abs_nonneg _) hom 2)
        rw [integral_const, probReal_univ, one_smul] at hle; linarith
      rw [hleft]
      calc ((b - a) * ∫ y : ℝ, (ψ y - φ y) ^ 2) * ∫ om, Y om ^ 2 ∂μ
          ≤ ((b - a) * (ε ^ 2 / (4 * C))) * (MY ^ 2 + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hψ_dist (sub_nonneg.mpr hab.le)) hright
              (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        _ = ε ^ 2 / 4 := by dsimp only [C]; field_simp [hC_pos.ne']
    nlinarith [norm_nonneg (u - v), hsq]
  have hall_rect : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ T → ∀ (φ : ℝ → ℝ)
      (hφ : MemLp φ 2 (volume : Measure ℝ)) (Y : Ω → ℝ),
      Measurable[ℱ a] Y → ∀ (hYinf : MemLp Y ⊤ μ),
      (memLp_two_rect_prod hφ hYinf).toLp
        (fun p : (ℝ × ℝ) × Ω ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) ∈ L := by
    intro a b ha hab hb φ hφ Y hYm hYinf
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have h0 : (memLp_two_rect_prod hφ hYinf).toLp
          (fun p : (ℝ × ℝ) × Ω ↦ if a < p.1.1 ∧ p.1.1 ≤ a then φ p.1.2 * Y p.2 else 0) = 0 := by
        refine Lp.ext ?_
        filter_upwards [(memLp_two_rect_prod hφ hYinf).coeFn_toLp,
          Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p hp h0
        rw [hp, h0]; exact ite_eq_right fun h ↦ not_lt.mpr h.2 h.1
      rw [h0]; exact L.zero_mem
    rcases eq_or_lt_of_le ha with rfl | hapos
    · change _ ∈ (L : Set (Lp ℝ 2 (ν.prod μ)))
      rw [← hL.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      let K_int : ℝ := (∫ y : ℝ, φ y ^ 2) * (∫ om, Y om ^ 2 ∂μ) + 1
      have hK_pos : 0 < K_int :=
        add_pos_of_nonneg_of_pos (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
          (integral_nonneg fun _ ↦ sq_nonneg _)) zero_lt_one
      let δ : ℝ := min (b / 2) (ε ^ 2 / (4 * K_int))
      have hδ_pos : 0 < δ := lt_min (half_pos hlt) (by positivity)
      have hδ_lt_b : δ < b := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hlt)
      let u := (memLp_two_rect_prod hφ hYinf).toLp
        (fun p : (ℝ × ℝ) × Ω ↦ if 0 < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0)
      let v := (memLp_two_rect_prod hφ hYinf).toLp
        (fun p : (ℝ × ℝ) × Ω ↦ if δ < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0)
      refine ⟨v, hpos_L2 δ b hδ_pos hδ_lt_b hb φ hφ Y
        (hYm.mono (ℱ.mono hδ_pos.le) le_rfl) hYinf, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖u - v‖ ^ 2 ≤ ε ^ 2 / 4 := by
        rw [lp_norm_sq_eq_integral_sq]
        have hae : (fun p : (ℝ × ℝ) × Ω ↦ ((u - v) p) ^ 2) =ᵐ[ν.prod μ]
            fun p ↦ (if 0 < p.1.1 ∧ p.1.1 ≤ δ then φ p.1.2 ^ 2 else 0) * Y p.2 ^ 2 := by
          filter_upwards [Lp.coeFn_sub u v, (memLp_two_rect_prod hφ hYinf).coeFn_toLp,
            (memLp_two_rect_prod hφ hYinf).coeFn_toLp] with p hs hu hv
          rw [hs, Pi.sub_apply, show u p = _ from hu, show v p = _ from hv]
          by_cases h1 : 0 < p.1.1 ∧ p.1.1 ≤ δ
          · rw [ite_eq_left ⟨h1.1, h1.2.trans hδ_lt_b.le⟩,
              ite_eq_right (fun h ↦ not_lt.mpr h1.2 h.1), ite_eq_left h1]; ring
          · by_cases h2 : δ < p.1.1 ∧ p.1.1 ≤ b
            · rw [ite_eq_left ⟨hδ_pos.trans h2.1, h2.2⟩, ite_eq_left h2, ite_eq_right h1]; ring
            · have h3 : ¬ (0 < p.1.1 ∧ p.1.1 ≤ b) := fun h ↦
                (le_or_gt p.1.1 δ).elim (fun hle ↦ h1 ⟨h.1, hle⟩) (fun hgt ↦ h2 ⟨hgt, h.2⟩)
              rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]; ring
        rw [integral_congr_ae hae, integral_prod_mul
          (f := fun z : ℝ × ℝ ↦ if 0 < z.1 ∧ z.1 ≤ δ then φ z.2 ^ 2 else 0)
          (g := fun om : Ω ↦ Y om ^ 2)]
        have hleft : ∫ z : ℝ × ℝ, (if 0 < z.1 ∧ z.1 ≤ δ then φ z.2 ^ 2 else 0) ∂ν =
            δ * ∫ y : ℝ, φ y ^ 2 := by
          have hrew : (fun z : ℝ × ℝ ↦ if 0 < z.1 ∧ z.1 ≤ δ then φ z.2 ^ 2 else 0) =
              fun z ↦ ((Ioc 0 δ).indicator (fun _ ↦ (1 : ℝ)) z.1) * φ z.2 ^ 2 := by
            ext z; by_cases hz : z.1 ∈ Ioc 0 δ
            · rw [ite_eq_left (mem_Ioc.mp hz), indicator_of_mem hz, one_mul]
            · rw [ite_eq_right (fun h ↦ hz (mem_Ioc.mpr h)), indicator_of_notMem hz, zero_mul]
          dsimp only [ν]; rw [hrew, posHalfLineSpaceTimeMeasure_def, integral_prod_mul
            (f := (Ioc 0 δ).indicator (fun _ ↦ (1 : ℝ))) (g := fun y ↦ φ y ^ 2),
            integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real_def,
            Measure.restrict_apply measurableSet_Ioc,
            inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
            Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hδ_pos.le, smul_eq_mul, mul_one]
        rw [hleft, mul_assoc]
        calc δ * ((∫ y : ℝ, φ y ^ 2) * ∫ om, Y om ^ 2 ∂μ)
            ≤ (ε ^ 2 / (4 * K_int)) * K_int :=
              mul_le_mul (min_le_right _ _) (by dsimp only [K_int]; linarith)
                (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
                  (integral_nonneg fun _ ↦ sq_nonneg _)) (by positivity)
          _ = ε ^ 2 / 4 := by field_simp [hK_pos.ne']
      nlinarith [norm_nonneg (u - v), hsq]
    · exact hpos_L2 a b hapos hlt hb φ hφ Y hYm hYinf
  rw [lineWalshPredictableSubspace_def]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hL
  rintro u (⟨ψ, hψ, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hb, hφ, hYm, hYinf, rfl⟩)
  · by_cases hT0 : 0 ≤ T
    · rw [← hL.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨N, c, d, φN, hcd, hφN, hdist⟩ :=
        exists_step_rect_approx_L2 (a := 0) (b := T) le_rfl hT0 hψ hsupp (half_pos hε)
      let fN : Fin N → (ℝ × ℝ) × Ω → ℝ := fun k p ↦
        if c k < p.1.1 ∧ p.1.1 ≤ d k then φN k p.1.2 * (1 : ℝ) else 0
      have hfN_lp : ∀ k : Fin N, MemLp (fN k) 2 (ν.prod μ) := fun k ↦
        memLp_two_rect_prod (hφN k) (memLp_const (1 : ℝ))
      refine ⟨∑ k : Fin N, (hfN_lp k).toLp (fN k), L.sum_mem fun k _ ↦
        hall_rect (c k) (d k) (hcd k).1 (hcd k).2.1 (hcd k).2.2 (φN k) (hφN k)
          (fun _ ↦ 1) measurable_const (memLp_const 1), ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖h_lp.toLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) -
          ∑ k : Fin N, (hfN_lp k).toLp (fN k)‖ ^ 2 ≤ (ε / 2) ^ 2 := by
        rw [lp_norm_sq_eq_integral_sq]
        have hae : (fun p : (ℝ × ℝ) × Ω ↦
            ((h_lp.toLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) -
              ∑ k : Fin N, (hfN_lp k).toLp (fN k)) p) ^ 2) =ᵐ[ν.prod μ]
            fun p ↦ (ψ p.1 - ∑ k : Fin N,
              if c k < p.1.1 ∧ p.1.1 ≤ d k then φN k p.1.2 else 0) ^ 2 * (1 : ℝ) := by
          filter_upwards [Lp.coeFn_sub (h_lp.toLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1))
              (∑ k : Fin N, (hfN_lp k).toLp (fN k)), h_lp.coeFn_toLp,
            lp_finset_sum_coeFn_ae Finset.univ fN hfN_lp] with p hs hu hv
          rw [hs, Pi.sub_apply, hu, hv, mul_one]; simp only [fN, mul_one]
        rw [integral_congr_ae hae,
          integral_prod_mul (f := fun z : ℝ × ℝ ↦ (ψ z - ∑ k : Fin N,
            if c k < z.1 ∧ z.1 ≤ d k then φN k z.2 else 0) ^ 2) (g := fun _ : Ω ↦ (1 : ℝ)),
          integral_const, probReal_univ, one_smul, mul_one]
        exact hdist
      nlinarith [norm_nonneg (h_lp.toLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) -
        ∑ k : Fin N, (hfN_lp k).toLp (fN k)), hsq]
    · have h0 : h_lp.toLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) = 0 := by
        refine Lp.ext ?_
        filter_upwards [h_lp.coeFn_toLp, Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p hp h0
        rw [hp, h0]; exact hsupp p.1 fun h ↦ hT0 (h.1.le.trans h.2)
      rw [h0]; exact L.zero_mem
  · exact hall_rect a b ha hab hb φ hφ Y hYm hYinf

private lemma existsUnique_grid_cell {a b : ℝ} (hab : a < b) (m : ℕ) {s : ℝ} (hs : s ∈ Ioc a b) :
    ∃! k : Fin (m + 1),
      a + (k.val : ℝ) * (b - a) / (m + 1 : ℝ) < s ∧
      s ≤ a + ((k.val + 1 : ℕ) : ℝ) * (b - a) / (m + 1 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsa : 0 < s - a := sub_pos.mpr hs.1
  let u : ℝ := (s - a) * (m + 1 : ℝ) / (b - a)
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ (m + 1 : ℝ) := by
    dsimp only [u]; rw [div_le_iff₀ hba, mul_comm (m + 1 : ℝ)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right hs.2 a) hm_pos.le
  let q : ℕ := ⌈u⌉₊
  have hq_pos : 0 < q := Nat.ceil_pos.mpr hu_pos
  have hq_le : q ≤ m + 1 := Nat.ceil_le.mpr (by exact_mod_cast hu_le)
  let k₀ : Fin (m + 1) := ⟨q - 1, by omega⟩
  have hiff : ∀ k : Fin (m + 1),
      (a + (k.val : ℝ) * (b - a) / (m + 1 : ℝ) < s ∧
        s ≤ a + ((k.val + 1 : ℕ) : ℝ) * (b - a) / (m + 1 : ℝ)) ↔
      (k.val : ℝ) < u ∧ u ≤ ((k.val + 1 : ℕ) : ℝ) := fun k ↦ by
    have h1 : a + (k.val : ℝ) * (b - a) / (m + 1 : ℝ) < s ↔ (k.val : ℝ) < u := by
      dsimp only [u]; rw [lt_div_iff₀ hba, ← lt_sub_iff_add_lt', div_lt_iff₀ hm_pos]
    have h2 : s ≤ a + ((k.val + 1 : ℕ) : ℝ) * (b - a) / (m + 1 : ℝ) ↔
        u ≤ ((k.val + 1 : ℕ) : ℝ) := by
      dsimp only [u]; rw [div_le_iff₀ hba, ← sub_le_iff_le_add', le_div_iff₀ hm_pos]
    exact ⟨fun ⟨hl, hr⟩ ↦ ⟨h1.mp hl, h2.mp hr⟩, fun ⟨hl, hr⟩ ↦ ⟨h1.mpr hl, h2.mpr hr⟩⟩
  refine ⟨k₀, (hiff k₀).mpr ⟨?_, ?_⟩, fun k hk ↦ ?_⟩
  · have hlt : q - 1 < q := Nat.sub_lt hq_pos zero_lt_one
    exact not_le.mp fun h ↦ not_le.mpr hlt (Nat.ceil_le.mpr h)
  · have h1 : q - 1 + 1 = q := Nat.sub_add_cancel hq_pos
    change u ≤ ((q - 1 + 1 : ℕ) : ℝ); rw [h1]; exact Nat.le_ceil u
  · obtain ⟨hl, hr⟩ := (hiff k).mp hk
    have hq_le_k1 : q ≤ k.val + 1 := Nat.ceil_le.mpr hr
    have hk_lt_q : k.val < q := by
      by_contra h; exact not_lt.mpr ((Nat.le_ceil u).trans (by exact_mod_cast not_lt.mp h)) hl
    ext; change k.val = q - 1; omega

/-- Uniform grid point on $[a, b]$ lies at most $b$. -/
lemma grid_pt_le_end {a b : ℝ} (hab : a ≤ b) {m : ℕ} {j : ℕ} (hj : j ≤ m + 1) :
    a + (j : ℝ) * (b - a) / (m + 1 : ℝ) ≤ b := by
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  have hjr : (j : ℝ) ≤ m + 1 := by exact_mod_cast hj
  have h1 : (j : ℝ) * (b - a) / (m + 1 : ℝ) ≤ b - a := by
    rw [div_le_iff₀ hm_pos, mul_comm (b - a)]
    exact mul_le_mul_of_nonneg_right hjr (sub_nonneg.mpr hab)
  linarith

/-- Uniform grid point on $[a, b]$ lies at least $a$. -/
lemma grid_pt_ge_start {a b : ℝ} (hab : a ≤ b) (m j : ℕ) :
    a ≤ a + (j : ℝ) * (b - a) / (m + 1 : ℝ) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h0 : 0 ≤ (j : ℝ) * (b - a) / (m + 1 : ℝ) := by positivity
  linarith

/-- **Unified time-space grid freezing lemma in $L^2(\nu \otimes \mu)$**: freezing `h(Z(s, y))` at
the lower-left corner `(t_k, x_j)` of an `(m+1) × (m+1)` grid converges in $L^2(\nu \otimes \mu)$
to `h(Z(s, y))` against any $L^2$ weight `A * φ * Y`. -/
theorem tendsto_grid_freeze_L2 (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    {a b R : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T) (hR : 0 < R)
    {φ : ℝ → ℝ} (hφ_zero : ∀ y : ℝ, R ≤ |y| → φ y = 0)
    {Y : Ω → ℝ} {h : ℝ → ℝ} (hh_cont : Continuous h) {Mh : ℝ} (hMh : ∀ r, |h r| ≤ Mh)
    {A : (ℝ × ℝ) × Ω → ℝ}
    (hF_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ if p.1.1 ∈ Ioc a b then A p * φ p.1.2 * Y p.2 else 0)
      2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    let t : (m : ℕ) → Fin (m + 2) → ℝ := fun m k ↦ a + (k.val : ℝ) * (b - a) / (m + 1 : ℝ)
    let x : (m : ℕ) → Fin (m + 2) → ℝ := fun m j ↦ -R + (j.val : ℝ) * (2 * R) / (m + 1 : ℝ)
    let ht_mem : ∀ m (k : Fin (m + 1)), t m k.castSucc ∈ Ioc (0 : ℝ) T := fun m k ↦
      ⟨lt_of_lt_of_le ha (grid_pt_ge_start hab.le m k.val),
        (grid_pt_le_end hab.le k.isLt.le).trans hb⟩
    let G : ℕ → (ℝ × ℝ) × Ω → ℝ := fun m p ↦
      ∑ k : Fin (m + 1), ∑ j : Fin (m + 1),
        if p.1.1 ∈ Ioc (t m k.castSucc) (t m k.succ) ∧ p.1.2 ∈ Ioc (x m j.castSucc) (x m j.succ)
        then h (Z p.2 ⟨t m k.castSucc, ht_mem m k⟩ (x m j.castSucc)) *
          (A p * φ p.1.2 * Y p.2)
        else 0
    Tendsto (fun m ↦ ∫ p, (G m p -
        (if p.1.1 ∈ Ioc a b then h (posEvalZ T Z p) * (A p * φ p.1.2 * Y p.2) else 0)) ^ 2
        ∂(posHalfLineSpaceTimeMeasure.prod μ)) atTop (𝓝 0) := by
  intro t x ht_mem G
  let ν := posHalfLineSpaceTimeMeasure
  let F : (ℝ × ℝ) × Ω → ℝ := fun p ↦ if p.1.1 ∈ Ioc a b then A p * φ p.1.2 * Y p.2 else 0
  let targ : (ℝ × ℝ) × Ω → ℝ := fun p ↦
    if p.1.1 ∈ Ioc a b then h (posEvalZ T Z p) * (A p * φ p.1.2 * Y p.2) else 0
  have hMh_nn : 0 ≤ Mh := (abs_nonneg _).trans (hMh 0)
  have hsub_Ioc : ∀ m (k : Fin (m + 1)) {s : ℝ},
      s ∈ Ioc (t m k.castSucc) (t m k.succ) → s ∈ Ioc a b := fun m k _ hs ↦
    ⟨lt_of_le_of_lt (grid_pt_ge_start hab.le m k.val) hs.1,
      hs.2.trans (grid_pt_le_end hab.le k.isLt)⟩
  have hsub_x : ∀ m (j : Fin (m + 1)) {y : ℝ},
      y ∈ Ioc (x m j.castSucc) (x m j.succ) → y ∈ Ioc (-R) R := fun m j _ hy ↦ by
    have h1 := grid_pt_ge_start (a := -R) (b := R) (by linarith) m j.val
    have h2 := grid_pt_le_end (a := -R) (b := R) (by linarith) (j := j.val + 1) j.isLt
    rw [sub_neg_eq_add, ← two_mul] at h1 h2
    exact ⟨lt_of_le_of_lt h1 hy.1, hy.2.trans h2⟩
  have hcell_eq : ∀ (m : ℕ) (p : (ℝ × ℝ) × Ω),
      (p.1.1 ∈ Ioc a b → p.1.2 ∈ Ioc (-R) R →
        ∃ k j : Fin (m + 1),
          p.1.1 ∈ Ioc (t m k.castSucc) (t m k.succ) ∧
          p.1.2 ∈ Ioc (x m j.castSucc) (x m j.succ) ∧
          G m p = h (Z p.2 ⟨t m k.castSucc, ht_mem m k⟩ (x m j.castSucc)) *
            (A p * φ p.1.2 * Y p.2)) ∧
      ((p.1.1 ∉ Ioc a b ∨ p.1.2 ∉ Ioc (-R) R) → G m p = 0 ∧ targ p = 0) := by
    intro m p
    constructor
    · intro hp1 hp2
      obtain ⟨k₀, hk₀, hku⟩ := existsUnique_grid_cell hab m hp1
      obtain ⟨j₀, hj₀, hju⟩ := existsUnique_grid_cell (show -R < R by linarith) m hp2
      have hj₀' : p.1.2 ∈ Ioc (x m j₀.castSucc) (x m j₀.succ) := by
        simpa [x, sub_neg_eq_add, two_mul] using hj₀
      refine ⟨k₀, j₀, hk₀, hj₀', ?_⟩
      dsimp only [G]
      rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ Finset.sum_eq_zero fun j _ ↦
          ite_eq_right fun hc ↦ hne (hku k hc.1)) (fun h ↦ absurd (Finset.mem_univ k₀) h),
        Finset.sum_eq_single j₀ (fun j _ hne ↦
          ite_eq_right fun hc ↦ hne (hju j (by simpa [x, sub_neg_eq_add, two_mul] using hc.2)))
          (fun h ↦ absurd (Finset.mem_univ j₀) h),
        ite_eq_left ⟨hk₀, hj₀'⟩]
    · intro hnot
      have hG0 : G m p = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hc : p.1.1 ∈ Ioc (t m k.castSucc) (t m k.succ) ∧
            p.1.2 ∈ Ioc (x m j.castSucc) (x m j.succ)
        · exact hnot.elim (fun h ↦ absurd (hsub_Ioc m k hc.1) h)
            (fun h ↦ absurd (hsub_x m j hc.2) h)
        · exact ite_eq_right hc
      have htarg0 : targ p = 0 := by
        dsimp only [targ]
        rcases hnot with h1 | h2
        · exact ite_eq_right h1
        · by_cases h1 : p.1.1 ∈ Ioc a b
          · rw [ite_eq_left h1]
            have hge : R ≤ |p.1.2| := by
              rw [mem_Ioc, not_and_or, not_lt, not_le] at h2
              rcases h2 with hle | hgt
              · exact le_trans (by linarith) (neg_le_abs p.1.2)
              · exact le_trans hgt.le (le_abs_self p.1.2)
            rw [hφ_zero p.1.2 hge, mul_zero, zero_mul, mul_zero]
          · exact ite_eq_right h1
      exact ⟨hG0, htarg0⟩
  have hG_aesm : ∀ m, AEStronglyMeasurable (fun p ↦ (G m p - targ p) ^ 2) (ν.prod μ) := by
    intro m
    have htarg_aesm : AEStronglyMeasurable targ (ν.prod μ) := by
      have h1 : targ = fun p ↦ h (posEvalZ T Z p) * F p := by
        ext p; dsimp only [targ, F]; by_cases hp : p.1.1 ∈ Ioc a b <;> simp [hp]
      rw [h1]
      exact (hh_cont.measurable.comp (measurable_posEvalZ hZ.measurable)).aestronglyMeasurable.mul
        hF_lp.aestronglyMeasurable
    have hG_m : AEStronglyMeasurable (G m) (ν.prod μ) := by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hterm_eq : (fun p : (ℝ × ℝ) × Ω ↦
          if p.1.1 ∈ Ioc (t m k.castSucc) (t m k.succ) ∧ p.1.2 ∈ Ioc (x m j.castSucc) (x m j.succ)
          then h (Z p.2 ⟨t m k.castSucc, ht_mem m k⟩ (x m j.castSucc)) * (A p * φ p.1.2 * Y p.2)
          else 0) =
          ({p : (ℝ × ℝ) × Ω | p.1.1 ∈ Ioc (t m k.castSucc) (t m k.succ) ∧
            p.1.2 ∈ Ioc (x m j.castSucc) (x m j.succ)}).indicator
            (fun p ↦ h (Z p.2 ⟨t m k.castSucc, ht_mem m k⟩ (x m j.castSucc)) * F p) := by
        ext p; dsimp only [F]
        by_cases hc : p.1.1 ∈ Ioc (t m k.castSucc) (t m k.succ) ∧
            p.1.2 ∈ Ioc (x m j.castSucc) (x m j.succ)
        · have hmem : p ∈ {p : (ℝ × ℝ) × Ω | p.1.1 ∈ Ioc (t m k.castSucc) (t m k.succ) ∧
            p.1.2 ∈ Ioc (x m j.castSucc) (x m j.succ)} := hc
          rw [ite_eq_left hc, indicator_of_mem hmem, ite_eq_left (hsub_Ioc m k hc.1)]
        · have hmem : p ∉ {p : (ℝ × ℝ) × Ω | p.1.1 ∈ Ioc (t m k.castSucc) (t m k.succ) ∧
            p.1.2 ∈ Ioc (x m j.castSucc) (x m j.succ)} := hc
          rw [ite_eq_right hc, indicator_of_notMem hmem]
      rw [hterm_eq]
      have hset : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.1 ∈ Ioc (t m k.castSucc) (t m k.succ) ∧
          p.1.2 ∈ Ioc (x m j.castSucc) (x m j.succ)} :=
        (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)).inter
          (measurableSet_Ioc.preimage (measurable_snd.comp measurable_fst))
      have hev_m :
          Measurable (fun om : Ω ↦ Z om ⟨t m k.castSucc, ht_mem m k⟩ (x m j.castSucc)) := by
        have h1 : Measurable (fun om : Ω ↦ Z om ⟨t m k.castSucc, ht_mem m k⟩) :=
          (continuous_eval_const (⟨t m k.castSucc, ht_mem m k⟩ : Ioc (0 : ℝ) T)).measurable.comp
            hZ.measurable
        exact (continuous_eval_const (x m j.castSucc)).measurable.comp h1
      exact ((hh_cont.measurable.comp (hev_m.comp measurable_snd)).aestronglyMeasurable.mul
        hF_lp.aestronglyMeasurable).indicator hset
    exact (hG_m.sub htarg_aesm).pow 2
  have hdom_int : Integrable (fun p ↦ (2 * Mh) ^ 2 * F p ^ 2) (ν.prod μ) :=
    hF_lp.integrable_sq.const_mul ((2 * Mh) ^ 2)
  have hbound : ∀ m, ∀ᵐ p ∂(ν.prod μ), ‖(G m p - targ p) ^ 2‖ ≤ (2 * Mh) ^ 2 * F p ^ 2 := by
    intro m; refine .of_forall fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hp : p.1.1 ∈ Ioc a b ∧ p.1.2 ∈ Ioc (-R) R
    · obtain ⟨k, j, _, _, hGeq⟩ := (hcell_eq m p).1 hp.1 hp.2
      rw [hGeq]; dsimp only [targ, F]; rw [ite_eq_left hp.1, ite_eq_left hp.1]
      have hdiff : |h (Z p.2 ⟨t m k.castSucc, ht_mem m k⟩ (x m j.castSucc)) -
          h (posEvalZ T Z p)| ≤ 2 * Mh := by
        have h1 := hMh (Z p.2 ⟨t m k.castSucc, ht_mem m k⟩ (x m j.castSucc))
        have h2 := hMh (posEvalZ T Z p)
        exact (abs_sub _ _).trans (by linarith)
      have hfac : (h (Z p.2 ⟨t m k.castSucc, ht_mem m k⟩ (x m j.castSucc)) *
            (A p * φ p.1.2 * Y p.2) -
          h (posEvalZ T Z p) * (A p * φ p.1.2 * Y p.2)) ^ 2 =
          |h (Z p.2 ⟨t m k.castSucc, ht_mem m k⟩ (x m j.castSucc)) - h (posEvalZ T Z p)| ^ 2 *
            (A p * φ p.1.2 * Y p.2) ^ 2 := by
        rw [sq_abs]; ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hdiff 2) (sq_nonneg _)
    · obtain ⟨hG0, ht0⟩ := (hcell_eq m p).2 (not_and_or.mp hp)
      rw [hG0, ht0, sub_self, zero_pow two_ne_zero]; positivity
  have hlim : ∀ᵐ p ∂(ν.prod μ), Tendsto (fun m ↦ (G m p - targ p) ^ 2) atTop (𝓝 0) := by
    refine .of_forall fun p ↦ ?_
    by_cases hp : p.1.1 ∈ Ioc a b ∧ p.1.2 ∈ Ioc (-R) R
    · have hpIoc : p.1.1 ∈ Ioc (0 : ℝ) T := ⟨ha.trans hp.1.1, hp.1.2.trans hb⟩
      choose k j hk hj hGeq using fun m ↦ (hcell_eq m p).1 hp.1 hp.2
      have ht_tend : Tendsto (fun m ↦ (⟨t m (k m).castSucc, ht_mem m (k m)⟩ : Ioc (0 : ℝ) T))
          atTop (𝓝 ⟨p.1.1, hpIoc⟩) := by
        rw [tendsto_subtype_rng]
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun m ↦ ?_) ((tendsto_const_nhds (x := b - a)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.mpr (hk m).1)]
        have hstep : t m (k m).succ - t m (k m).castSucc = (b - a) / (m + 1 : ℝ) := by
          dsimp only [t, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
        linarith [(hk m).2]
      have hx_tend : Tendsto (fun m ↦ x m (j m).castSucc) atTop (𝓝 p.1.2) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun m ↦ ?_) ((tendsto_const_nhds (x := 2 * R)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.mpr (hj m).1)]
        have hstep : x m (j m).succ - x m (j m).castSucc = (2 * R) / (m + 1 : ℝ) := by
          dsimp only [x, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
        linarith [(hj m).2]
      have hZ_tend : Tendsto
          (fun m ↦ h (Z p.2 ⟨t m (k m).castSucc, ht_mem m (k m)⟩ (x m (j m).castSucc)))
          atTop (𝓝 (h (Z p.2 ⟨p.1.1, hpIoc⟩ p.1.2))) :=
        (hh_cont.comp (Z p.2).uncurry.continuous).continuousAt.tendsto.comp
          (ht_tend.prodMk_nhds hx_tend)
      have hdiff_tend : Tendsto (fun m ↦ (G m p - targ p) ^ 2) atTop
          (𝓝 ((h (Z p.2 ⟨p.1.1, hpIoc⟩ p.1.2) * (A p * φ p.1.2 * Y p.2) - targ p) ^ 2)) := by
        refine ((hZ_tend.mul_const (A p * φ p.1.2 * Y p.2)).sub_const (targ p)).pow 2 |>.congr
          fun m ↦ by rw [hGeq m]
      have hval0 : h (Z p.2 ⟨p.1.1, hpIoc⟩ p.1.2) * (A p * φ p.1.2 * Y p.2) - targ p = 0 := by
        dsimp only [targ, posEvalZ]; rw [ite_eq_left hp.1, dite_eq_left hpIoc, sub_self]
      simpa [hval0] using hdiff_tend
    · exact tendsto_const_nhds.congr fun m ↦ by
        obtain ⟨hG0, ht0⟩ := (hcell_eq m p).2 (not_and_or.mp hp); simp [hG0, ht0]
  have hmain := tendsto_integral_of_dominated_convergence (fun p ↦ (2 * Mh) ^ 2 * F p ^ 2)
    hG_aesm hdom_int hbound hlim
  simpa only [integral_zero, targ, mem_Ioc] using hmain

private lemma mem_closed_posIndNZ_of_hn_approx (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    {M : Submodule ℝ (Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))}
    (hM_closed : IsClosed (M : Set (Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))))
    {F : (ℝ × ℝ) × Ω → ℝ} (hF_lp : MemLp F 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (hhn_mem : ∀ n : ℕ, ∃ h_lp : MemLp (fun p ↦
        (((n : ℝ) ^ 2 * (posEvalZ T Z p) ^ 2) / ((n : ℝ) ^ 2 * (posEvalZ T Z p) ^ 2 + 1)) * F p)
        2 (posHalfLineSpaceTimeMeasure.prod μ), h_lp.toLp _ ∈ M) :
    walshMulBddL2 (memLp_top_posIndNZ (μ := μ) (T := T) hZ.measurable) (hF_lp.toLp F) ∈ M := by
  let ν := posHalfLineSpaceTimeMeasure
  let hn : ℕ → ℝ → ℝ := fun n r ↦ ((n : ℝ) ^ 2 * r ^ 2) / ((n : ℝ) ^ 2 * r ^ 2 + 1)
  have hhn_bd : ∀ n r, 0 ≤ hn n r ∧ hn n r ≤ 1 := fun n r ↦ by
    dsimp only [hn]
    exact ⟨div_nonneg (by positivity) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  choose hhn_lp hhn_M using hhn_mem
  change _ ∈ (M : Set (Lp ℝ 2 (ν.prod μ)))
  rw [← hM_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hnzF_lp : MemLp (fun p ↦ posIndNZ T Z p * F p) 2 (ν.prod μ) :=
    (memLp_top_posIndNZ (μ := μ) (T := T) hZ.measurable).mul hF_lp
  have htend_n : Tendsto (fun n ↦ ∫ p, (hn n (posEvalZ T Z p) * F p -
      posIndNZ T Z p * F p) ^ 2 ∂(ν.prod μ)) atTop (𝓝 0) := by
    have haesm : ∀ n, AEStronglyMeasurable
        (fun p ↦ (hn n (posEvalZ T Z p) * F p - posIndNZ T Z p * F p) ^ 2) (ν.prod μ) :=
      fun n ↦ ((hhn_lp n).aestronglyMeasurable.sub hnzF_lp.aestronglyMeasurable).pow 2
    have hdom : Integrable (fun p ↦ F p ^ 2) (ν.prod μ) := hF_lp.integrable_sq
    have hbd : ∀ n, ∀ᵐ p ∂(ν.prod μ),
        ‖(hn n (posEvalZ T Z p) * F p - posIndNZ T Z p * F p) ^ 2‖ ≤ F p ^ 2 := fun n ↦
      .of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : |hn n (posEvalZ T Z p) - posIndNZ T Z p| ≤ 1 := by
          dsimp only [posIndNZ]
          by_cases h0 : posEvalZ T Z p ≠ 0
          · rw [ite_eq_left h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hhn_bd n _).2)]
            linarith [(hhn_bd n (posEvalZ T Z p)).1]
          · rw [ite_eq_right h0, not_ne_iff.mp h0]; simp [hn]
        calc (hn n (posEvalZ T Z p) * F p - posIndNZ T Z p * F p) ^ 2
            = |hn n (posEvalZ T Z p) - posIndNZ T Z p| ^ 2 * F p ^ 2 := by rw [sq_abs]; ring
          _ ≤ 1 ^ 2 * F p ^ 2 := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) h1 2) (sq_nonneg _)
          _ = F p ^ 2 := by ring
    have hpt : ∀ᵐ p ∂(ν.prod μ), Tendsto (fun n ↦ (hn n (posEvalZ T Z p) * F p -
        posIndNZ T Z p * F p) ^ 2) atTop (𝓝 0) := .of_forall fun p ↦ by
      by_cases h0 : posEvalZ T Z p = 0
      · exact tendsto_const_nhds.congr fun n ↦ by simp [hn, posIndNZ, h0]
      · have hne : posEvalZ T Z p ≠ 0 := h0
        have hr2 : 0 < (posEvalZ T Z p) ^ 2 := sq_pos_of_ne_zero hne
        have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2 * (posEvalZ T Z p) ^ 2 + 1))
            atTop (𝓝 0) := by
          refine tendsto_const_nhds.div_atTop ?_
          have hnsq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
            tendsto_atTop_mono (fun n : ℕ ↦ by
              simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_mul_self n))
              tendsto_natCast_atTop_atTop
          exact (hnsq.atTop_mul_const hr2).atTop_add tendsto_const_nhds
        have h2 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) ^ 2 * (posEvalZ T Z p) ^ 2 + 1)) ^ 2 *
            F p ^ 2) atTop (𝓝 0) := by
          simpa using (h1.pow 2).mul_const (F p ^ 2)
        refine h2.congr fun n ↦ ?_
        dsimp only [hn, posIndNZ]; rw [ite_eq_left hne]
        have hpos : (n : ℝ) ^ 2 * (posEvalZ T Z p) ^ 2 + 1 ≠ 0 := by positivity
        have halg : (n : ℝ) ^ 2 * (posEvalZ T Z p) ^ 2 /
            ((n : ℝ) ^ 2 * (posEvalZ T Z p) ^ 2 + 1) - 1 =
            -(1 / ((n : ℝ) ^ 2 * (posEvalZ T Z p) ^ 2 + 1)) := by field_simp [hpos]; ring
        have : (n : ℝ) ^ 2 * (posEvalZ T Z p) ^ 2 /
              ((n : ℝ) ^ 2 * (posEvalZ T Z p) ^ 2 + 1) * F p - 1 * F p =
            ((n : ℝ) ^ 2 * (posEvalZ T Z p) ^ 2 /
              ((n : ℝ) ^ 2 * (posEvalZ T Z p) ^ 2 + 1) - 1) * F p := by ring
        rw [this, halg]; ring
    simpa using tendsto_integral_of_dominated_convergence (fun p ↦ F p ^ 2) haesm hdom hbd hpt
  obtain ⟨n, hn_close⟩ := (Metric.tendsto_atTop.mp htend_n (ε ^ 2 / 4) (by positivity))
  specialize hn_close n le_rfl
  refine ⟨(hhn_lp n).toLp _, hhn_M n, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖walshMulBddL2 (memLp_top_posIndNZ (μ := μ) (T := T) hZ.measurable) (hF_lp.toLp F) -
      (hhn_lp n).toLp _‖ ^ 2 < ε ^ 2 / 4 := by
    rw [lp_norm_sq_eq_integral_sq]
    have hae : (fun p ↦ ((walshMulBddL2 (memLp_top_posIndNZ (μ := μ) (T := T) hZ.measurable)
        (hF_lp.toLp F) - (hhn_lp n).toLp _) p) ^ 2) =ᵐ[ν.prod μ]
        fun p ↦ (hn n (posEvalZ T Z p) * F p - posIndNZ T Z p * F p) ^ 2 := by
      filter_upwards [Lp.coeFn_sub
          (walshMulBddL2 (memLp_top_posIndNZ (μ := μ) (T := T) hZ.measurable) (hF_lp.toLp F))
          ((hhn_lp n).toLp _),
        walshMulBddL2_coeFn_ae (memLp_top_posIndNZ (μ := μ) (T := T) hZ.measurable) (hF_lp.toLp F),
        hF_lp.coeFn_toLp, (hhn_lp n).coeFn_toLp] with p hs hM h1 h2
      rw [hs, Pi.sub_apply, hM, h1, h2]; ring
    rw [integral_congr_ae hae]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hn_close
    exact hn_close
  nlinarith [norm_nonneg (walshMulBddL2 (memLp_top_posIndNZ (μ := μ) (T := T) hZ.measurable)
    (hF_lp.toLp F) - (hhn_lp n).toLp _), hsq]

/-- Multiplication by $\mathbf{1}_{\{Z \ne 0\}}$ preserves `lineWalshPredictableSubspace`. -/
theorem walshMulBddL2_posIndNZ_mem_predictable (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    {u : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)}
    (hu : u ∈ lineWalshPredictableSubspace μ ℱ T) :
    walshMulBddL2 (memLp_top_posIndNZ (μ := μ) (T := T) hZ.measurable) u ∈
      lineWalshPredictableSubspace μ ℱ T := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  let P := lineWalshPredictableSubspace μ ℱ T
  let Mnz := walshMulBddL2 (memLp_top_posIndNZ (μ := μ) (T := T) hZ.measurable)
  let L : Submodule ℝ (Lp ℝ 2 (ν.prod μ)) := P.comap Mnz.toLinearMap
  have hL_closed : IsClosed (L : Set (Lp ℝ 2 (ν.prod μ))) :=
    (Submodule.isClosed_topologicalClosure _).preimage Mnz.continuous
  suffices hsub : P ≤ L from hsub hu
  refine mem_closed_submodule_of_niceRect hL_closed fun a b ha hab hb φ hφ hsupp Y hYm hYinf ↦ ?_
  let F : (ℝ × ℝ) × Ω → ℝ := fun p ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0
  have hF_lp : MemLp F 2 (ν.prod μ) :=
    memLp_two_rect_prod (hφ.continuous.memLp_of_hasCompactSupport hsupp) hYinf
  obtain ⟨R₀, _, hR₀⟩ := exists_support_radius hsupp
  let R : ℝ := max R₀ 1 + 1
  have hR : 0 < R := by positivity
  have hφ_zero : ∀ y : ℝ, R ≤ |y| → φ y = 0 := fun y hy ↦
    hR₀ y (lt_of_le_of_lt (le_max_left R₀ 1) (by linarith))
  refine mem_closed_posIndNZ_of_hn_approx hZ (Submodule.isClosed_topologicalClosure _) hF_lp
    fun n ↦ ?_
  let hn : ℝ → ℝ := fun r ↦ ((n : ℝ) ^ 2 * r ^ 2) / ((n : ℝ) ^ 2 * r ^ 2 + 1)
  have hhn_bd : ∀ r, 0 ≤ hn r ∧ hn r ≤ 1 := fun r ↦ by
    dsimp only [hn]
    exact ⟨div_nonneg (by positivity) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  have hhn_cont : Continuous hn :=
    Continuous.div (by fun_prop) (by fun_prop) fun r ↦ by positivity
  have hhn_inf : MemLp (fun p : (ℝ × ℝ) × Ω ↦ hn (posEvalZ T Z p)) ⊤ (ν.prod μ) :=
    memLp_top_of_bound (hhn_cont.measurable.comp
      (measurable_posEvalZ hZ.measurable)).aestronglyMeasurable 1
      (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hhn_bd _).1]; exact (hhn_bd _).2)
  have h_lp : MemLp (fun p ↦ hn (posEvalZ T Z p) * F p) 2 (ν.prod μ) := hhn_inf.mul hF_lp
  refine ⟨h_lp, ?_⟩
  have hP_closed : IsClosed (P : Set (Lp ℝ 2 (ν.prod μ))) := Submodule.isClosed_topologicalClosure _
  change _ ∈ (P : Set (Lp ℝ 2 (ν.prod μ)))
  rw [← hP_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have htend := tendsto_grid_freeze_L2 hZ ha hab hb hR hφ_zero (Y := Y) (h := hn)
    hhn_cont (Mh := 1) (fun r ↦ by rw [abs_of_nonneg (hhn_bd r).1]; exact (hhn_bd r).2)
    (A := fun _ ↦ (1 : ℝ)) (by simpa [F] using hF_lp)
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htend (ε ^ 2 / 4) (by positivity))
  specialize hm m le_rfl
  let t : Fin (m + 2) → ℝ := fun k ↦ a + (k.val : ℝ) * (b - a) / (m + 1 : ℝ)
  let x : Fin (m + 2) → ℝ := fun j ↦ -R + (j.val : ℝ) * (2 * R) / (m + 1 : ℝ)
  have ht_mem : ∀ k : Fin (m + 1), t k.castSucc ∈ Ioc (0 : ℝ) T := fun k ↦
    ⟨lt_of_lt_of_le ha (grid_pt_ge_start hab.le m k.val),
        (grid_pt_le_end hab.le k.isLt.le).trans hb⟩
  let cellFn : Fin (m + 1) → Fin (m + 1) → (ℝ × ℝ) × Ω → ℝ := fun k j p ↦
    if p.1.1 ∈ Ioc (t k.castSucc) (t k.succ) ∧ p.1.2 ∈ Ioc (x j.castSucc) (x j.succ)
    then hn (Z p.2 ⟨t k.castSucc, ht_mem k⟩ (x j.castSucc)) * (1 * φ p.1.2 * Y p.2) else 0
  have hcell_mem : ∀ (k j : Fin (m + 1)),
      ∃ (hc_lp : MemLp (cellFn k j) 2 (ν.prod μ)), hc_lp.toLp _ ∈ P := by
    intro k j
    obtain ⟨U, hUm, hUae⟩ := hZ.adapted ⟨t k.castSucc, ht_mem k⟩ (x j.castSucc)
    let W : Ω → ℝ := fun om ↦ hn (U om) * Y om
    have htk_ge : a ≤ t k.castSucc := grid_pt_ge_start hab.le m k.val
    have hWm : Measurable[ℱ (t k.castSucc)] W :=
      (hhn_cont.measurable.comp hUm).mul (hYm.mono (ℱ.mono htk_ge) le_rfl)
    have hWinf : MemLp W ⊤ μ :=
      (memLp_top_of_bound (hhn_cont.measurable.comp
        (hUm.mono (ℱ.le _) le_rfl)).aestronglyMeasurable 1
        (.of_forall fun om ↦ by
          change ‖hn (U om)‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (hhn_bd _).1]; exact (hhn_bd _).2)).mul hYinf
    let ψj : ℝ → ℝ := (Ioc (x j.castSucc) (x j.succ)).indicator φ
    have hψj_lp : MemLp ψj 2 (volume : Measure ℝ) :=
      (hφ.continuous.memLp_of_hasCompactSupport hsupp).indicator measurableSet_Ioc.nullMeasurableSet
    have htk_le : t k.castSucc ≤ t k.succ := by
      dsimp only [t, Fin.val_succ, Fin.val_castSucc]
      have hle : (k.val : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k.val
      linarith [div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hab.le))
        (show (0 : ℝ) ≤ m + 1 by positivity)]
    have htk_T : t k.succ ≤ T := (grid_pt_le_end hab.le k.isLt).trans hb
    have hrect_lp := memLp_two_rect_prod (a := t k.castSucc) (b := t k.succ) hψj_lp hWinf
    have hrect_P : hrect_lp.toLp _ ∈ P := by
      dsimp only [P]; rw [lineWalshPredictableSubspace_def]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr
        ⟨t k.castSucc, t k.succ, ψj, W, hrect_lp, (ht_mem k).1.le, htk_le, htk_T,
          hψj_lp, hWm, hWinf, rfl⟩))
    have hae_eq : (fun p : (ℝ × ℝ) × Ω ↦
          if t k.castSucc < p.1.1 ∧ p.1.1 ≤ t k.succ then ψj p.1.2 * W p.2 else 0) =ᵐ[ν.prod μ]
        cellFn k j := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp hUae] with p hp
      dsimp only [ψj, W, cellFn]
      by_cases h1 : p.1.1 ∈ Ioc (t k.castSucc) (t k.succ)
      · rw [ite_eq_left (mem_Ioc.mp h1)]
        by_cases h2 : p.1.2 ∈ Ioc (x j.castSucc) (x j.succ)
        · rw [ite_eq_left ⟨h1, h2⟩, indicator_of_mem h2,
            show Z p.2 ⟨t k.castSucc, ht_mem k⟩ (x j.castSucc) = U p.2 from hp]; ring
        · rw [ite_eq_right (fun hc ↦ h2 hc.2), indicator_of_notMem h2, zero_mul]
      · rw [ite_eq_right (fun hc ↦ h1 (mem_Ioc.mpr hc)), ite_eq_right (fun hc ↦ h1 hc.1)]
    refine ⟨hrect_lp.ae_eq hae_eq, ?_⟩
    have hto : (hrect_lp.ae_eq hae_eq).toLp _ = hrect_lp.toLp _ := by
      refine Lp.ext ?_
      filter_upwards [(hrect_lp.ae_eq hae_eq).coeFn_toLp, hrect_lp.coeFn_toLp, hae_eq]
        with p h1 h2 h3
      rw [h1, h2, h3]
    rw [hto]; exact hrect_P
  choose hcell_lp hcell_P using hcell_mem
  let sumLp : Lp ℝ 2 (ν.prod μ) :=
    ∑ k : Fin (m + 1), ∑ j : Fin (m + 1), (hcell_lp k j).toLp (cellFn k j)
  refine ⟨sumLp, P.sum_mem fun k _ ↦ P.sum_mem fun j _ ↦ hcell_P k j, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖h_lp.toLp _ - sumLp‖ ^ 2 < ε ^ 2 / 4 := by
    rw [lp_norm_sq_eq_integral_sq]
    have hae : (fun p ↦ ((h_lp.toLp _ - sumLp) p) ^ 2) =ᵐ[ν.prod μ] fun p ↦
        ((∑ k : Fin (m + 1), ∑ j : Fin (m + 1), cellFn k j p) -
        (if p.1.1 ∈ Ioc a b then hn (posEvalZ T Z p) * (1 * φ p.1.2 * Y p.2) else 0)) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (h_lp.toLp _) sumLp, h_lp.coeFn_toLp,
        lp_double_sum_coeFn_ae cellFn hcell_lp] with p hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]; dsimp only [F]
      by_cases hp : p.1.1 ∈ Ioc a b
      · rw [ite_eq_left hp, ite_eq_left (mem_Ioc.mp hp)]; ring
      · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp (mem_Ioc.mpr h))]; ring
    rw [integral_congr_ae hae]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hm
    exact hm
  nlinarith [norm_nonneg (h_lp.toLp _ - sumLp), hsq]

/-- Multiplication by $\mathbf{1}_{\{Z = 0\}}$ preserves `lineWalshPredictableSubspace`. -/
theorem walshMulBddL2_posIndZ0_mem_predictable (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    {u : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)}
    (hu : u ∈ lineWalshPredictableSubspace μ ℱ T) :
    walshMulBddL2 (memLp_top_posIndZ0 (μ := μ) (T := T) hZ.measurable) u ∈
      lineWalshPredictableSubspace μ ℱ T := by
  have heq : walshMulBddL2 (memLp_top_posIndZ0 (μ := μ) (T := T) hZ.measurable) u =
      u - walshMulBddL2 (memLp_top_posIndNZ (μ := μ) (T := T) hZ.measurable) u := by
    refine Lp.ext ?_
    filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_posIndZ0 (μ := μ) (T := T) hZ.measurable) u,
      Lp.coeFn_sub u (walshMulBddL2 (memLp_top_posIndNZ (μ := μ) (T := T) hZ.measurable) u),
      walshMulBddL2_coeFn_ae (memLp_top_posIndNZ (μ := μ) (T := T) hZ.measurable) u]
      with p h0 hs hnz
    rw [h0, hs, Pi.sub_apply, hnz]
    have hsum := posIndNZ_add_posIndZ0 T Z p
    have : posIndZ0 T Z p = 1 - posIndNZ T Z p := by linarith
    rw [this]; ring
  rw [heq]
  exact (lineWalshPredictableSubspace μ ℱ T).sub_mem hu
    (walshMulBddL2_posIndNZ_mem_predictable hZ hu)

/-- **Key subspace inclusion**: when $\lambda \ne 0$, multiplying any predictable Walsh integrand by
$\mathbf{1}_{\{Z \ne 0\}}$ lands inside `orthoSubspace hZ`. -/
theorem walshMulBddL2_posIndNZ_mem_orthoSubspace (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    (hlam : lam ≠ 0) {u : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)}
    (hu : u ∈ lineWalshPredictableSubspace μ ℱ T) :
    walshMulBddL2 (memLp_top_posIndNZ (μ := μ) (T := T) hZ.measurable) u ∈ orthoSubspace hZ := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  let Mnz := walshMulBddL2 (memLp_top_posIndNZ (μ := μ) (T := T) hZ.measurable)
  let L : Submodule ℝ (Lp ℝ 2 (ν.prod μ)) := (orthoSubspace hZ).comap Mnz.toLinearMap
  have hL_closed : IsClosed (L : Set (Lp ℝ 2 (ν.prod μ))) :=
    (Submodule.isClosed_topologicalClosure _).preimage Mnz.continuous
  suffices hsub : lineWalshPredictableSubspace μ ℱ T ≤ L from hsub hu
  refine mem_closed_submodule_of_niceRect hL_closed fun a b ha hab hb φ hφ hsupp Y hYm hYinf ↦ ?_
  let F : (ℝ × ℝ) × Ω → ℝ := fun p ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0
  have hF_lp : MemLp F 2 (ν.prod μ) :=
    memLp_two_rect_prod (hφ.continuous.memLp_of_hasCompactSupport hsupp) hYinf
  obtain ⟨R₀, _, hR₀⟩ := exists_support_radius hsupp
  let R : ℝ := max R₀ 1 + 1
  have hR : 0 < R := by positivity
  have hφ_zero : ∀ y : ℝ, R ≤ |y| → φ y = 0 := fun y hy ↦
    hR₀ y (lt_of_le_of_lt (le_max_left R₀ 1) (by linarith))
  have hZF_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
      if p.1.1 ∈ Ioc a b then (lam * posEvalZ T Z p) * φ p.1.2 * Y p.2 else 0) 2 (ν.prod μ) := by
    let g0 : OrthoGen μ ℱ T α lam Z := ⟨a, b, ha, hab.le, hb, φ, hφ, hsupp, Y, hYm, hYinf⟩
    refine (g0.fnMemLp hZ).ae_eq (.of_forall fun p ↦ ?_)
    rw [OrthoGen.fn_def]
    dsimp only [g0, posEvalZ]
    by_cases hp : p.1.1 ∈ Ioc a b
    · have hpIoc : p.1.1 ∈ Ioc (0 : ℝ) T := ⟨ha.trans hp.1, hp.2.trans hb⟩
      rw [dite_eq_left hp, ite_eq_left hp, dite_eq_left hpIoc]
    · rw [dite_eq_right hp, ite_eq_right hp]
  have hcell_in_ortho : ∀ (c d : ℝ) (hc : 0 < c) (hcd : c ≤ d) (hd : d ≤ T)
      (ψ : ℝ → ℝ) (hψ_lp : MemLp ψ 2 (volume : Measure ℝ))
      (_ : ∀ y : ℝ, R < |y| → ψ y = 0)
      (W : Ω → ℝ) (hWm : Measurable[ℱ c] W) (hWinf : MemLp W ⊤ μ),
      ∃ h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
        if p.1.1 ∈ Ioc c d then lam * posEvalZ T Z p * ψ p.1.2 * W p.2 else 0) 2 (ν.prod μ),
      h_lp.toLp _ ∈ orthoSubspace hZ := by
    intro c d hc hcd hd ψ hψ_lp hψ_supp W hWm hWinf
    obtain ⟨MZ, hMZ_nn, hMZ⟩ := hZ.local_L2 c (R + 1) hc (by linarith)
    let MW : ℝ := (eLpNormEssSup W μ).toReal
    have hW_bd : ∀ᵐ om ∂μ, |W om| ≤ MW := by
      filter_upwards [ae_le_eLpNormEssSup (f := W) (μ := μ)] with om hom
      have hfin : eLpNormEssSup W μ ≠ ⊤ := by
        rw [← eLpNorm_exponent_top hWinf.aestronglyMeasurable]; exact hWinf.eLpNorm_ne_top
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
        ← Real.eNorm_eq_ofReal_abs]
      exact hom
    have hcell_lp : ∀ (χ : ℝ → ℝ), MemLp χ 2 (volume : Measure ℝ) →
        (∀ y : ℝ, R + 1 < |y| → χ y = 0) →
        MemLp (fun p : (ℝ × ℝ) × Ω ↦
          if p.1.1 ∈ Ioc c d then lam * posEvalZ T Z p * χ p.1.2 * W p.2 else 0) 2 (ν.prod μ) := by
      intro χ hχ_lp hχ_zero
      have haesm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × Ω ↦
          if p.1.1 ∈ Ioc c d then lam * posEvalZ T Z p * χ p.1.2 * W p.2 else 0) (ν.prod μ) := by
        have h1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × Ω ↦
            lam * posEvalZ T Z p * χ p.1.2 * W p.2) (ν.prod μ) :=
          (((measurable_const.mul (measurable_posEvalZ hZ.measurable)).aestronglyMeasurable.mul
            (hχ_lp.aestronglyMeasurable.comp_quasiMeasurePreserving
              (Measure.quasiMeasurePreserving_snd.comp
                Measure.quasiMeasurePreserving_fst))).mul
            ((hWm.mono (ℱ.le c) le_rfl).comp measurable_snd).aestronglyMeasurable)
        exact (h1.indicator
          ((measurableSet_Ioc (a := c) (b := d)).preimage
            (measurable_fst.comp measurable_fst))).congr
          (.of_forall fun p ↦ by by_cases hp : p.1.1 ∈ Ioc c d <;> simp [hp])
      have haesm2 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × Ω ↦
          (if p.1.1 ∈ Ioc c d then lam * posEvalZ T Z p * χ p.1.2 * W p.2 else 0) ^ 2) (ν.prod μ) :=
        haesm.pow 2
      refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm2, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ haesm2.eNorm]
      have hinner : ∀ z : ℝ × ℝ, ∫⁻ om, ‖(if z.1 ∈ Ioc c d then
            lam * posEvalZ T Z (z, om) * χ z.2 * W om else 0) ^ 2‖ₑ ∂μ ≤
          (if z.1 ∈ Ioc c d then ENNReal.ofReal (lam ^ 2 * MW ^ 2 * MZ * χ z.2 ^ 2) else 0) := by
        intro z
        by_cases hz1 : z.1 ∈ Ioc c d
        · rw [ite_eq_left hz1]
          by_cases hz2 : |z.2| ≤ R + 1
          · have hzIoc : z.1 ∈ Ioc (0 : ℝ) T := ⟨hc.trans hz1.1, hz1.2.trans hd⟩
            have hbdz := hMZ ⟨z.1, hzIoc⟩ z.2 hz1.1.le hz2
            have hpt : (fun om ↦ ‖(if z.1 ∈ Ioc c d then
                lam * posEvalZ T Z (z, om) * χ z.2 * W om else 0) ^ 2‖ₑ) ≤ᵐ[μ]
                fun om ↦ ENNReal.ofReal ((lam ^ 2 * MW ^ 2 * χ z.2 ^ 2) *
                  (Z om ⟨z.1, hzIoc⟩ z.2) ^ 2) := by
              filter_upwards [hW_bd] with om hom
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ite_eq_left hz1]
              dsimp only [posEvalZ]; rw [dite_eq_left hzIoc]
              refine ENNReal.ofReal_le_ofReal ?_
              have hW2 : W om ^ 2 ≤ MW ^ 2 := by
                rw [← sq_abs (W om)]; exact pow_le_pow_left₀ (abs_nonneg _) hom 2
              calc (lam * Z om ⟨z.1, hzIoc⟩ z.2 * χ z.2 * W om) ^ 2
                  = (lam ^ 2 * χ z.2 ^ 2 * (Z om ⟨z.1, hzIoc⟩ z.2) ^ 2) * W om ^ 2 := by ring
                _ ≤ (lam ^ 2 * χ z.2 ^ 2 * (Z om ⟨z.1, hzIoc⟩ z.2) ^ 2) * MW ^ 2 :=
                    mul_le_mul_of_nonneg_left hW2 (by positivity)
                _ = lam ^ 2 * MW ^ 2 * χ z.2 ^ 2 * (Z om ⟨z.1, hzIoc⟩ z.2) ^ 2 := by ring
            calc ∫⁻ om, ‖(if z.1 ∈ Ioc c d then
                    lam * posEvalZ T Z (z, om) * χ z.2 * W om else 0) ^ 2‖ₑ ∂μ
                ≤ ∫⁻ om, ENNReal.ofReal ((lam ^ 2 * MW ^ 2 * χ z.2 ^ 2) *
                    (Z om ⟨z.1, hzIoc⟩ z.2) ^ 2) ∂μ := lintegral_mono_ae hpt
              _ = ENNReal.ofReal (∫ om, (lam ^ 2 * MW ^ 2 * χ z.2 ^ 2) *
                    (Z om ⟨z.1, hzIoc⟩ z.2) ^ 2 ∂μ) :=
                  (ofReal_integral_eq_lintegral_ofReal (hbdz.1.integrable_sq.const_mul _)
                    (.of_forall fun _ ↦ by positivity)).symm
              _ ≤ ENNReal.ofReal (lam ^ 2 * MW ^ 2 * MZ * χ z.2 ^ 2) := by
                  rw [integral_const_mul]
                  refine ENNReal.ofReal_le_ofReal ?_
                  calc lam ^ 2 * MW ^ 2 * χ z.2 ^ 2 * ∫ om, (Z om ⟨z.1, hzIoc⟩ z.2) ^ 2 ∂μ
                      ≤ lam ^ 2 * MW ^ 2 * χ z.2 ^ 2 * MZ :=
                        mul_le_mul_of_nonneg_left hbdz.2 (by positivity)
                    _ = lam ^ 2 * MW ^ 2 * MZ * χ z.2 ^ 2 := by ring
          · have h0 : χ z.2 = 0 := hχ_zero z.2 (not_le.mp hz2)
            simp [h0]
        · simp [hz1]
      have houter : ∫⁻ z : ℝ × ℝ,
          (if z.1 ∈ Ioc c d then ENNReal.ofReal (lam ^ 2 * MW ^ 2 * MZ * χ z.2 ^ 2) else 0) ∂ν <
          (⊤ : ℝ≥0∞) := by
        have hrew : (fun z : ℝ × ℝ ↦
            if z.1 ∈ Ioc c d then ENNReal.ofReal (lam ^ 2 * MW ^ 2 * MZ * χ z.2 ^ 2) else 0) =
            fun z ↦ (Ioc c d).indicator (fun _ ↦ ENNReal.ofReal (lam ^ 2 * MW ^ 2 * MZ)) z.1 *
              ENNReal.ofReal (χ z.2 ^ 2) := by
          ext z; by_cases hz : z.1 ∈ Ioc c d
          · rw [ite_eq_left hz, indicator_of_mem hz, ENNReal.ofReal_mul (by positivity)]
          · rw [ite_eq_right hz, indicator_of_notMem hz, zero_mul]
        have hχ2 : AEMeasurable (fun y : ℝ ↦ ENNReal.ofReal (χ y ^ 2)) (volume : Measure ℝ) :=
          (hχ_lp.aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal
        dsimp only [ν]; rw [hrew, posHalfLineSpaceTimeMeasure_def,
          lintegral_prod_mul (aemeasurable_const.indicator measurableSet_Ioc) hχ2,
          lintegral_indicator measurableSet_Ioc, setLIntegral_const,
          Measure.restrict_apply measurableSet_Ioc,
          inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hc.le)),
          Real.volume_Ioc]
        have hχ_fin : ∫⁻ y : ℝ, ENNReal.ofReal (χ y ^ 2) < (⊤ : ℝ≥0∞) := by
          have h1 := hχ_lp.integrable_sq.2
          rw [HasFiniteIntegral] at h1
          refine (lintegral_mono fun y ↦ ?_).trans_lt h1
          change ENNReal.ofReal (χ y ^ 2) ≤ ‖χ y ^ 2‖ₑ
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          hχ_fin
      exact (lintegral_mono hinner).trans_lt houter
    have hψ_cell_lp := hcell_lp ψ hψ_lp (fun y hy ↦ hψ_supp y (by linarith))
    refine ⟨hψ_cell_lp, ?_⟩
    have ho_closed : IsClosed (orthoSubspace hZ : Set (Lp ℝ 2 (ν.prod μ))) :=
      Submodule.isClosed_topologicalClosure _
    change _ ∈ (orthoSubspace hZ : Set (Lp ℝ 2 (ν.prod μ)))
    rw [← ho_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hdc_nn : 0 ≤ d - c := sub_nonneg.mpr hcd
    let K_bd : ℝ := lam ^ 2 * MW ^ 2 * MZ * (d - c) + 1
    have hK_pos : 0 < K_bd := by positivity
    obtain ⟨η, hη_sm, hη_supp, hη_zero, hη_dist⟩ :=
      exists_smooth_compactSupport_support_sub_L2 hψ_lp hR.le hψ_supp
        (show 0 < ε ^ 2 / (4 * K_bd) by positivity)
    let gη : OrthoGen μ ℱ T α lam Z := ⟨c, d, hc, hcd, hd, η, hη_sm, hη_supp, W, hWm, hWinf⟩
    refine ⟨gη.toLp hZ, (gη.toSub hZ).property, ?_⟩
    rw [dist_eq_norm]
    have hdiff_lp := hcell_lp (ψ - η)
      (hψ_lp.sub (hη_sm.continuous.memLp_of_hasCompactSupport hη_supp))
      (fun y hy ↦ by simp [Pi.sub_apply, hψ_supp y (by linarith), hη_zero y hy])
    have hdiff_sq : Integrable (fun p : (ℝ × ℝ) × Ω ↦
        (if p.1.1 ∈ Ioc c d then lam * posEvalZ T Z p * (ψ p.1.2 - η p.1.2) * W p.2 else 0) ^ 2)
        (ν.prod μ) := by simpa only [Pi.sub_apply] using hdiff_lp.integrable_sq
    have hsq : ‖hψ_cell_lp.toLp _ - gη.toLp hZ‖ ^ 2 ≤ ε ^ 2 / 4 := by
      rw [lp_norm_sq_eq_integral_sq]
      have hae : (fun p ↦ ((hψ_cell_lp.toLp _ - gη.toLp hZ) p) ^ 2) =ᵐ[ν.prod μ]
          fun p ↦ (if p.1.1 ∈ Ioc c d then
            lam * posEvalZ T Z p * (ψ p.1.2 - η p.1.2) * W p.2 else 0) ^ 2 := by
        filter_upwards [Lp.coeFn_sub (hψ_cell_lp.toLp _) (gη.toLp hZ), hψ_cell_lp.coeFn_toLp,
          (gη.fnMemLp hZ).coeFn_toLp] with p hs h1 h2
        rw [hs, Pi.sub_apply, h1, show (gη.toLp hZ) p = gη.fn p from h2, OrthoGen.fn_def]
        dsimp only [gη, posEvalZ]
        by_cases hp : p.1.1 ∈ Ioc c d
        · have hpIoc : p.1.1 ∈ Ioc (0 : ℝ) T := ⟨hc.trans hp.1, hp.2.trans hd⟩
          rw [ite_eq_left hp, ite_eq_left hp, dite_eq_left hp, dite_eq_left hpIoc]; ring
        · rw [ite_eq_right hp, ite_eq_right hp, dite_eq_right hp]; ring
      rw [integral_congr_ae hae, integral_prod _ hdiff_sq]
      have hinner_le : ∀ z : ℝ × ℝ,
          ∫ om, (if z.1 ∈ Ioc c d then
            lam * posEvalZ T Z (z, om) * (ψ z.2 - η z.2) * W om else 0) ^ 2 ∂μ ≤
          (if z.1 ∈ Ioc c d then lam ^ 2 * MW ^ 2 * MZ * (η z.2 - ψ z.2) ^ 2 else 0) := by
        intro z
        by_cases hz1 : z.1 ∈ Ioc c d
        · rw [ite_eq_left hz1]
          by_cases hz2 : |z.2| ≤ R + 1
          · have hzIoc : z.1 ∈ Ioc (0 : ℝ) T := ⟨hc.trans hz1.1, hz1.2.trans hd⟩
            have hbdz := hMZ ⟨z.1, hzIoc⟩ z.2 hz1.1.le hz2
            have hpt : (fun om ↦ (if z.1 ∈ Ioc c d then
                lam * posEvalZ T Z (z, om) * (ψ z.2 - η z.2) * W om else 0) ^ 2) ≤ᵐ[μ]
                fun om ↦ (lam ^ 2 * MW ^ 2 * (η z.2 - ψ z.2) ^ 2) *
                  (Z om ⟨z.1, hzIoc⟩ z.2) ^ 2 := by
              filter_upwards [hW_bd] with om hom
              rw [ite_eq_left hz1]; dsimp only [posEvalZ]; rw [dite_eq_left hzIoc]
              have hW2 : W om ^ 2 ≤ MW ^ 2 := by
                rw [← sq_abs (W om)]; exact pow_le_pow_left₀ (abs_nonneg _) hom 2
              calc (lam * Z om ⟨z.1, hzIoc⟩ z.2 * (ψ z.2 - η z.2) * W om) ^ 2
                  = (lam ^ 2 * (η z.2 - ψ z.2) ^ 2 * (Z om ⟨z.1, hzIoc⟩ z.2) ^ 2) * W om ^ 2 :=
                    by ring
                _ ≤ (lam ^ 2 * (η z.2 - ψ z.2) ^ 2 * (Z om ⟨z.1, hzIoc⟩ z.2) ^ 2) * MW ^ 2 :=
                    mul_le_mul_of_nonneg_left hW2 (by positivity)
                _ = lam ^ 2 * MW ^ 2 * (η z.2 - ψ z.2) ^ 2 * (Z om ⟨z.1, hzIoc⟩ z.2) ^ 2 := by ring
            have hintL : Integrable (fun om ↦ (if z.1 ∈ Ioc c d then
                lam * posEvalZ T Z (z, om) * (ψ z.2 - η z.2) * W om else 0) ^ 2) μ := by
              refine (hbdz.1.integrable_sq.const_mul (lam ^ 2 * MW ^ 2 * (η z.2 - ψ z.2) ^ 2)).mono'
                ?_ ?_
              · simp_rw [ite_eq_left hz1, posEvalZ_def, dite_eq_left hzIoc]
                have hevz : Measurable (fun om : Ω ↦ Z om ⟨z.1, hzIoc⟩ z.2) :=
                  (continuous_eval_const z.2).measurable.comp
                    ((continuous_eval_const (⟨z.1, hzIoc⟩ : Ioc (0 : ℝ) T)).measurable.comp
                      hZ.measurable)
                exact (((measurable_const.mul hevz).mul measurable_const).mul
                  (hWm.mono (ℱ.le c) le_rfl)).aestronglyMeasurable.pow 2
              · filter_upwards [hpt] with om hom
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hom
            calc ∫ om, (if z.1 ∈ Ioc c d then
                    lam * posEvalZ T Z (z, om) * (ψ z.2 - η z.2) * W om else 0) ^ 2 ∂μ
                ≤ ∫ om, (lam ^ 2 * MW ^ 2 * (η z.2 - ψ z.2) ^ 2) *
                    (Z om ⟨z.1, hzIoc⟩ z.2) ^ 2 ∂μ :=
                  integral_mono_ae hintL (hbdz.1.integrable_sq.const_mul _) hpt
              _ = lam ^ 2 * MW ^ 2 * (η z.2 - ψ z.2) ^ 2 *
                    ∫ om, (Z om ⟨z.1, hzIoc⟩ z.2) ^ 2 ∂μ := integral_const_mul _ _
              _ ≤ lam ^ 2 * MW ^ 2 * MZ * (η z.2 - ψ z.2) ^ 2 := by
                  calc lam ^ 2 * MW ^ 2 * (η z.2 - ψ z.2) ^ 2 *
                          ∫ om, (Z om ⟨z.1, hzIoc⟩ z.2) ^ 2 ∂μ
                      ≤ lam ^ 2 * MW ^ 2 * (η z.2 - ψ z.2) ^ 2 * MZ :=
                        mul_le_mul_of_nonneg_left hbdz.2 (by positivity)
                    _ = lam ^ 2 * MW ^ 2 * MZ * (η z.2 - ψ z.2) ^ 2 := by ring
          · have h0 : ψ z.2 = 0 := hψ_supp z.2 (by linarith [not_le.mp hz2])
            have h1 : η z.2 = 0 := hη_zero z.2 (not_le.mp hz2)
            simp [h0, h1]
        · simp [hz1]
      have hdom_z : Integrable (fun z : ℝ × ℝ ↦
          if z.1 ∈ Ioc c d then lam ^ 2 * MW ^ 2 * MZ * (η z.2 - ψ z.2) ^ 2 else 0) ν := by
        have hrew : (fun z : ℝ × ℝ ↦
            if z.1 ∈ Ioc c d then lam ^ 2 * MW ^ 2 * MZ * (η z.2 - ψ z.2) ^ 2 else 0) =
            fun z ↦ (Ioc c d).indicator (fun _ ↦ lam ^ 2 * MW ^ 2 * MZ) z.1 *
              (η z.2 - ψ z.2) ^ 2 := by
          ext z; by_cases hz : z.1 ∈ Ioc c d <;> simp [hz]
        dsimp only [ν]; rw [hrew, posHalfLineSpaceTimeMeasure_def]
        refine Integrable.mul_prod ?_
          ((hη_sm.continuous.memLp_of_hasCompactSupport hη_supp).sub hψ_lp).integrable_sq
        refine (integrableOn_const (hs := ?_)).integrable_indicator measurableSet_Ioc
        rw [Measure.restrict_apply measurableSet_Ioc,
          inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hc.le)),
          Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top
      have hcalc : ∫ z : ℝ × ℝ, (if z.1 ∈ Ioc c d then
            lam ^ 2 * MW ^ 2 * MZ * (η z.2 - ψ z.2) ^ 2 else 0) ∂ν =
          lam ^ 2 * MW ^ 2 * MZ * (d - c) * ∫ y : ℝ, (η y - ψ y) ^ 2 := by
        have hrew : (fun z : ℝ × ℝ ↦
            if z.1 ∈ Ioc c d then lam ^ 2 * MW ^ 2 * MZ * (η z.2 - ψ z.2) ^ 2 else 0) =
            fun z ↦ (Ioc c d).indicator (fun _ ↦ lam ^ 2 * MW ^ 2 * MZ) z.1 *
              (η z.2 - ψ z.2) ^ 2 := by
          ext z; by_cases hz : z.1 ∈ Ioc c d <;> simp [hz]
        dsimp only [ν]; rw [hrew, posHalfLineSpaceTimeMeasure_def,
          integral_prod_mul (f := (Ioc c d).indicator (fun _ ↦ lam ^ 2 * MW ^ 2 * MZ))
            (g := fun y ↦ (η y - ψ y) ^ 2),
          integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real_def,
          Measure.restrict_apply measurableSet_Ioc,
          inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hc.le)),
          Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd), smul_eq_mul]; ring
      calc ∫ z, ∫ om, (if z.1 ∈ Ioc c d then
              lam * posEvalZ T Z (z, om) * (ψ z.2 - η z.2) * W om else 0) ^ 2 ∂μ ∂ν
          ≤ ∫ z, (if z.1 ∈ Ioc c d then
              lam ^ 2 * MW ^ 2 * MZ * (η z.2 - ψ z.2) ^ 2 else 0) ∂ν :=
            integral_mono hdiff_sq.integral_prod_left hdom_z hinner_le
        _ = lam ^ 2 * MW ^ 2 * MZ * (d - c) * ∫ y : ℝ, (η y - ψ y) ^ 2 := hcalc
        _ ≤ K_bd * (ε ^ 2 / (4 * K_bd)) :=
            mul_le_mul (by dsimp only [K_bd]; linarith) hη_dist
              (integral_nonneg fun _ ↦ sq_nonneg _) hK_pos.le
        _ = ε ^ 2 / 4 := by field_simp [hK_pos.ne']
    nlinarith [norm_nonneg (hψ_cell_lp.toLp _ - gη.toLp hZ), hsq]
  refine mem_closed_posIndNZ_of_hn_approx hZ (Submodule.isClosed_topologicalClosure _) hF_lp
    fun n ↦ ?_
  let gn : ℝ → ℝ := fun r ↦ lam⁻¹ * ((n : ℝ) ^ 2 * r / ((n : ℝ) ^ 2 * r ^ 2 + 1))
  let hn : ℝ → ℝ := fun r ↦ ((n : ℝ) ^ 2 * r ^ 2) / ((n : ℝ) ^ 2 * r ^ 2 + 1)
  have hgn_mul : ∀ r, (lam * r) * gn r = hn r := fun r ↦ by
    dsimp only [gn, hn]; field_simp [hlam]
  have hgn_bd : ∀ r, |gn r| ≤ |lam⁻¹| * (n : ℝ) := fun r ↦ by
    dsimp only [gn]; rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 * r ^ 2 + 1),
      div_le_iff₀ (by positivity), abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 : (n : ℝ) * |r| ≤ (n : ℝ) ^ 2 * r ^ 2 + 1 := by
      nlinarith [sq_nonneg ((n : ℝ) * |r| - 1), sq_abs r, Nat.cast_nonneg (α := ℝ) n]
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]
  have hgn_cont : Continuous gn :=
    continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun r ↦ by positivity)
  have hhn_bd : ∀ r, 0 ≤ hn r ∧ hn r ≤ 1 := fun r ↦ by
    dsimp only [hn]
    exact ⟨div_nonneg (by positivity) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  have hhn_cont : Continuous hn :=
    Continuous.div (by fun_prop) (by fun_prop) fun r ↦ by positivity
  have hhn_inf : MemLp (fun p : (ℝ × ℝ) × Ω ↦ hn (posEvalZ T Z p)) ⊤ (ν.prod μ) :=
    memLp_top_of_bound (hhn_cont.measurable.comp
      (measurable_posEvalZ hZ.measurable)).aestronglyMeasurable 1
      (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hhn_bd _).1]; exact (hhn_bd _).2)
  have h_lp : MemLp (fun p ↦ hn (posEvalZ T Z p) * F p) 2 (ν.prod μ) := hhn_inf.mul hF_lp
  refine ⟨h_lp, ?_⟩
  have ho_closed : IsClosed (orthoSubspace hZ : Set (Lp ℝ 2 (ν.prod μ))) :=
    Submodule.isClosed_topologicalClosure _
  change _ ∈ (orthoSubspace hZ : Set (Lp ℝ 2 (ν.prod μ)))
  rw [← ho_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have htend := tendsto_grid_freeze_L2 hZ ha hab hb hR hφ_zero (Y := Y) (h := gn)
    hgn_cont (Mh := |lam⁻¹| * (n : ℝ)) hgn_bd (A := fun p ↦ lam * posEvalZ T Z p) hZF_lp
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htend (ε ^ 2 / 4) (by positivity))
  specialize hm m le_rfl
  let t : Fin (m + 2) → ℝ := fun k ↦ a + (k.val : ℝ) * (b - a) / (m + 1 : ℝ)
  let x : Fin (m + 2) → ℝ := fun j ↦ -R + (j.val : ℝ) * (2 * R) / (m + 1 : ℝ)
  have ht_mem : ∀ k : Fin (m + 1), t k.castSucc ∈ Ioc (0 : ℝ) T := fun k ↦
    ⟨lt_of_lt_of_le ha (grid_pt_ge_start hab.le m k.val),
        (grid_pt_le_end hab.le k.isLt.le).trans hb⟩
  let cellFn : Fin (m + 1) → Fin (m + 1) → (ℝ × ℝ) × Ω → ℝ := fun k j p ↦
    if p.1.1 ∈ Ioc (t k.castSucc) (t k.succ) ∧ p.1.2 ∈ Ioc (x j.castSucc) (x j.succ)
    then gn (Z p.2 ⟨t k.castSucc, ht_mem k⟩ (x j.castSucc)) *
      ((lam * posEvalZ T Z p) * φ p.1.2 * Y p.2) else 0
  have hcell_mem : ∀ (k j : Fin (m + 1)),
      ∃ (hc_lp : MemLp (cellFn k j) 2 (ν.prod μ)), hc_lp.toLp _ ∈ orthoSubspace hZ := by
    intro k j
    obtain ⟨U, hUm, hUae⟩ := hZ.adapted ⟨t k.castSucc, ht_mem k⟩ (x j.castSucc)
    let W : Ω → ℝ := fun om ↦ gn (U om) * Y om
    have htk_ge : a ≤ t k.castSucc := grid_pt_ge_start hab.le m k.val
    have hWm : Measurable[ℱ (t k.castSucc)] W :=
      (hgn_cont.measurable.comp hUm).mul (hYm.mono (ℱ.mono htk_ge) le_rfl)
    have hWinf : MemLp W ⊤ μ :=
      (memLp_top_of_bound (hgn_cont.measurable.comp
        (hUm.mono (ℱ.le _) le_rfl)).aestronglyMeasurable (|lam⁻¹| * (n : ℝ))
        (.of_forall fun om ↦ by rw [Real.norm_eq_abs]; exact hgn_bd (U om))).mul hYinf
    let ψj : ℝ → ℝ := (Ioc (x j.castSucc) (x j.succ)).indicator φ
    have hψj_lp : MemLp ψj 2 (volume : Measure ℝ) :=
      (hφ.continuous.memLp_of_hasCompactSupport hsupp).indicator measurableSet_Ioc.nullMeasurableSet
    have hψj_supp : ∀ y : ℝ, R < |y| → ψj y = 0 := fun y hy ↦ by
      dsimp only [ψj]
      by_cases hmem : y ∈ Ioc (x j.castSucc) (x j.succ)
      · rw [indicator_of_mem hmem]; exact hφ_zero y hy.le
      · exact indicator_of_notMem hmem φ
    have htk_le : t k.castSucc ≤ t k.succ := by
      dsimp only [t, Fin.val_succ, Fin.val_castSucc]
      have hle : (k.val : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k.val
      linarith [div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hab.le))
        (show (0 : ℝ) ≤ m + 1 by positivity)]
    have htk_T : t k.succ ≤ T := (grid_pt_le_end hab.le k.isLt).trans hb
    obtain ⟨hco_lp, hco_mem⟩ := hcell_in_ortho (t k.castSucc) (t k.succ)
      (ht_mem k).1 htk_le htk_T ψj hψj_lp hψj_supp W hWm hWinf
    have hae_eq : (fun p : (ℝ × ℝ) × Ω ↦
          if p.1.1 ∈ Ioc (t k.castSucc) (t k.succ) then
            lam * posEvalZ T Z p * ψj p.1.2 * W p.2 else 0) =ᵐ[ν.prod μ] cellFn k j := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp hUae] with p hp
      dsimp only [ψj, W, cellFn]
      by_cases h1 : p.1.1 ∈ Ioc (t k.castSucc) (t k.succ)
      · rw [ite_eq_left h1]
        by_cases h2 : p.1.2 ∈ Ioc (x j.castSucc) (x j.succ)
        · rw [ite_eq_left ⟨h1, h2⟩, indicator_of_mem h2,
            show Z p.2 ⟨t k.castSucc, ht_mem k⟩ (x j.castSucc) = U p.2 from hp]; ring
        · rw [ite_eq_right (fun hc ↦ h2 hc.2), indicator_of_notMem h2, mul_zero, zero_mul]
      · rw [ite_eq_right h1, ite_eq_right (fun hc ↦ h1 hc.1)]
    refine ⟨hco_lp.ae_eq hae_eq, ?_⟩
    have hto : (hco_lp.ae_eq hae_eq).toLp _ = hco_lp.toLp _ := by
      refine Lp.ext ?_
      filter_upwards [(hco_lp.ae_eq hae_eq).coeFn_toLp, hco_lp.coeFn_toLp, hae_eq]
        with p h1 h2 h3
      rw [h1, h2, h3]
    rw [hto]; exact hco_mem
  choose hcell_lp hcell_O using hcell_mem
  let sumLp : Lp ℝ 2 (ν.prod μ) :=
    ∑ k : Fin (m + 1), ∑ j : Fin (m + 1), (hcell_lp k j).toLp (cellFn k j)
  refine ⟨sumLp, (orthoSubspace hZ).sum_mem fun k _ ↦
    (orthoSubspace hZ).sum_mem fun j _ ↦ hcell_O k j, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖h_lp.toLp _ - sumLp‖ ^ 2 < ε ^ 2 / 4 := by
    rw [lp_norm_sq_eq_integral_sq]
    have hae : (fun p ↦ ((h_lp.toLp _ - sumLp) p) ^ 2) =ᵐ[ν.prod μ] fun p ↦
        ((∑ k : Fin (m + 1), ∑ j : Fin (m + 1), cellFn k j p) -
        (if p.1.1 ∈ Ioc a b then
          gn (posEvalZ T Z p) * ((lam * posEvalZ T Z p) * φ p.1.2 * Y p.2) else 0)) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (h_lp.toLp _) sumLp, h_lp.coeFn_toLp,
        lp_double_sum_coeFn_ae cellFn hcell_lp] with p hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]; dsimp only [F]
      by_cases hp : p.1.1 ∈ Ioc a b
      · rw [ite_eq_left hp, ite_eq_left (mem_Ioc.mp hp), ← hgn_mul (posEvalZ T Z p)]; ring
      · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp (mem_Ioc.mpr h))]; ring
    rw [integral_congr_ae hae]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hm
    exact hm
  nlinarith [norm_nonneg (h_lp.toLp _ - sumLp), hsq]

end ZeroSetAndDensity

end ProbabilityTheory
