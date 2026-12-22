module

public import PaperLib.Dynamics.Flow.SuspensionMeasure.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Ambrose–Kakutani Ergodicity Transfer for Special Semiflows

Building on `PaperLib.Dynamics.Flow.SuspensionMeasure.Basic`, this module proves the
Ambrose–Kakutani ergodicity transfer theorems for positive-roof special semiflows via
one-dimensional Lebesgue differentiation along vertical fibers and top-crossing base invariance:

- `Dynamics.isErgodicSemigroupAction_specialSemiflow_restrict`: ergodicity of the
  $\mathbb{R}_{\ge 0}$-semigroup action $t \mapsto \Phi_f^t$ on
  $(\mu \times \mathrm{Leb})|_{\Lambda_f}$.
- `Dynamics.isErgodicSemigroupAction_specialSemiflow_suspensionMeasure`: ergodicity of
  $t \mapsto \Phi_f^t$ with respect to the normalized suspension measure
  `MeasureTheory.suspensionMeasure μ f`.
- `Dynamics.isErgodicSemigroupAction_specialSemiflowRestrict`: ergodicity of the subtype
  restriction `Dynamics.specialSemiflowRestrict` on `Dynamics.SpecialPhaseSubtype` equipped with
  $(\mu \times \mathrm{Leb}).\mathrm{comap}\;\mathrm{Subtype.val}$.

## Main declarations

- `Dynamics.isErgodicSemigroupAction_specialSemiflow_restrict`,
  `Dynamics.isErgodicSemigroupAction_specialSemiflow_suspensionMeasure`,
  `Dynamics.isErgodicSemigroupAction_specialSemiflowRestrict`
-/

@[expose] public section

namespace Dynamics

open MeasureTheory Set Filter Topology
open scoped symmDiff ENNReal

section AmbroseKakutaniErgodicity

private lemma volume_inter_Ico_eq_zero_or_sdiff_eq_zero_of_rat {b δ : ℝ} (hb : 0 < b)
    (hδ : 0 < δ) {A : Set ℝ} (hA : MeasurableSet A)
    (h_inv : ∀ q : ℚ, (0 : ℝ) < q → (q : ℝ) < min b δ →
      ((fun s : ℝ ↦ s + (q : ℝ)) ⁻¹' A ∩ Ico 0 (b - (q : ℝ)) : Set ℝ) =ᵐ[volume]
        (A ∩ Ico 0 (b - (q : ℝ)) : Set ℝ)) :
    volume (A ∩ Ico 0 b) = 0 ∨ volume (Ico 0 b \ A) = 0 := by
  let g : ℝ → ℝ := (A ∩ Ico 0 b).indicator 1
  have hg_loc : LocallyIntegrable g volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator (hA.inter measurableSet_Ico)
  have hg_int : ∀ x y : ℝ, IntervalIntegrable g volume x y := fun x y ↦
    intervalIntegrable_iff.mpr <|
      (hg_loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have h_diff : ∀ x : ℝ, 0 ≤ x → x < b → ∀ q : ℚ, (0 : ℝ) < q →
      (q : ℝ) < min (b - x) δ →
      (∫ s in (0 : ℝ)..(x + (q : ℝ)), g s) - (∫ s in (0 : ℝ)..x, g s) =
        ∫ s in (0 : ℝ)..(q : ℝ), g s := by
    intro x hx₀ _ q hq₀ hq_lt
    have hq_min : (q : ℝ) < min b δ :=
      lt_min (by linarith [lt_of_lt_of_le hq_lt (min_le_left _ _)])
        (lt_of_lt_of_le hq_lt (min_le_right _ _))
    rw [sub_eq_iff_eq_add,
      ← intervalIntegral.integral_add_adjacent_intervals (hg_int 0 q) (hg_int q (x + q))]
    congr 1
    have h_shift : ∫ s in (0 : ℝ)..x, g (s + (q : ℝ)) = ∫ s in (q : ℝ)..(x + (q : ℝ)), g s := by
      simp [intervalIntegral.integral_comp_add_right (a := 0) (b := x) g (q : ℝ)]
    rw [← h_shift]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h_inv q hq₀ hq_min] with s hs hs_mem
    rw [uIoc_of_le hx₀] at hs_mem
    have hxq : x + (q : ℝ) < b := by linarith [lt_of_lt_of_le hq_lt (min_le_left _ _)]
    have hs_in : s ∈ Ico 0 (b - (q : ℝ)) := ⟨hs_mem.1.le, by linarith [hs_mem.2]⟩
    have hst_in : s + (q : ℝ) ∈ Ico 0 b := ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
    have hs_in_b : s ∈ Ico 0 b := ⟨hs_mem.1.le, by linarith [hs_mem.2]⟩
    have h_iff : (s + (q : ℝ) ∈ A) ↔ (s ∈ A) := by
      simpa [hs_in] using hs
    by_cases hsA : s ∈ A
    · have hstA : s + (q : ℝ) ∈ A := h_iff.mpr hsA
      simp [g, hsA, hstA, hs_in_b, hst_in]
    · have hstA : s + (q : ℝ) ∉ A := mt h_iff.mp hsA
      simp [g, hsA, hstA]
  have h_ae_deriv := LocallyIntegrable.ae_hasDerivAt_integral hg_loc
  obtain ⟨x₀, hx₀_mem, hx₀⟩ :
      ∃ x₀ ∈ Ioo 0 b, ∀ c : ℝ, HasDerivAt (fun x ↦ ∫ s in c..x, g s) (g x₀) x₀ := by
    by_contra! h_none
    have h_zero : volume (Ioo 0 b) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h_ae_deriv] with x hx hx_oo
      obtain ⟨c, hc⟩ := h_none x hx_oo
      exact hc (hx c)
    simp at h_zero
    linarith
  let lq : Filter ℚ := comap (Rat.cast : ℚ → ℝ) (𝓝[>] (0 : ℝ))
  have hlq_neBot : lq.NeBot := by
    rw [comap_neBot_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    rcases hU with ⟨V, hVo, h0V, hVU⟩
    rcases Metric.isOpen_iff.mp hVo 0 h0V with ⟨η, hη, hB⟩
    rcases exists_rat_btwn hη with ⟨q, hq0, hqη⟩
    refine ⟨q, hVU ⟨hB ?_, hq0⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq0]
    exact hqη
  have h_ae : ∀ᵐ x ∂volume, x ∈ Ioo 0 b → g x = g x₀ := by
    filter_upwards [h_ae_deriv] with x hx hx_mem
    have h1 : Tendsto
        (fun q : ℚ ↦ (q : ℝ)⁻¹ •
          ((∫ s in (0 : ℝ)..(x + (q : ℝ)), g s) - ∫ s in (0 : ℝ)..x, g s))
        lq (𝓝 (g x)) :=
      (hx 0).tendsto_slope_zero_right.comp tendsto_comap
    have h2 : Tendsto
        (fun q : ℚ ↦ (q : ℝ)⁻¹ •
          ((∫ s in (0 : ℝ)..(x₀ + (q : ℝ)), g s) - ∫ s in (0 : ℝ)..x₀, g s))
        lq (𝓝 (g x₀)) :=
      (hx₀ 0).tendsto_slope_zero_right.comp tendsto_comap
    have h_congr :
        (fun q : ℚ ↦ (q : ℝ)⁻¹ •
          ((∫ s in (0 : ℝ)..(x₀ + (q : ℝ)), g s) - ∫ s in (0 : ℝ)..x₀, g s)) =ᶠ[lq]
        (fun q : ℚ ↦ (q : ℝ)⁻¹ •
          ((∫ s in (0 : ℝ)..(x + (q : ℝ)), g s) - ∫ s in (0 : ℝ)..x, g s)) := by
      let r : ℝ := min (min (b - x₀) (b - x)) δ
      have hr : 0 < r :=
        lt_min (lt_min (sub_pos.mpr hx₀_mem.2) (sub_pos.mpr hx_mem.2)) hδ
      have h_mem : (Rat.cast : ℚ → ℝ) ⁻¹' Ioo 0 r ∈ lq :=
        preimage_mem_comap (Ioo_mem_nhdsGT hr)
      filter_upwards [h_mem] with q hq
      have hq₁ : (q : ℝ) < min (b - x₀) δ :=
        lt_min (lt_of_lt_of_le hq.2 ((min_le_left _ _).trans (min_le_left _ _)))
          (lt_of_lt_of_le hq.2 (min_le_right _ _))
      have hq₂ : (q : ℝ) < min (b - x) δ :=
        lt_min (lt_of_lt_of_le hq.2 ((min_le_left _ _).trans (min_le_right _ _)))
          (lt_of_lt_of_le hq.2 (min_le_right _ _))
      rw [h_diff x₀ hx₀_mem.1.le hx₀_mem.2 q hq.1 hq₁,
          h_diff x hx_mem.1.le hx_mem.2 q hq.1 hq₂]
    exact tendsto_nhds_unique h1 (h2.congr' h_congr)
  have h_ne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff, measure_singleton]
  by_cases hx₀A : x₀ ∈ A
  · right
    have hx₀_in : x₀ ∈ A ∩ Ico 0 b := ⟨hx₀A, hx₀_mem.1.le, hx₀_mem.2⟩
    have hx₀_g : g x₀ = 1 := by simp [g, hx₀_in]
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h_ae, h_ne0] with x hx hx0 h_mem
    have hx_oo : x ∈ Ioo 0 b := ⟨lt_of_le_of_ne h_mem.1.1 (Ne.symm hx0), h_mem.1.2⟩
    have hxg := hx hx_oo
    rw [hx₀_g] at hxg
    simp [g, h_mem.2] at hxg
  · left
    have hx₀_g : g x₀ = 0 := by simp [g, hx₀A]
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h_ae, h_ne0] with x hx hx0 h_mem
    have hx_oo : x ∈ Ioo 0 b := ⟨lt_of_le_of_ne h_mem.2.1 (Ne.symm hx0), h_mem.2.2⟩
    have hxg := hx hx_oo
    rw [hx₀_g] at hxg
    simp [g, h_mem.1, h_mem.2] at hxg

private lemma volume_preimage_ne_zero_iff_of_top_crossing {X : Type*} {T : X → X} {f : X → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ y, ε ≤ f y) {A : Set (X × ℝ)} {x : X}
    (hx_dic : volume (Prod.mk x ⁻¹' A) = 0 ∨ volume (Ico 0 (f x) \ Prod.mk x ⁻¹' A) = 0)
    (hTx_dic : volume (Prod.mk (T x) ⁻¹' A) = 0 ∨
      volume (Ico 0 (f (T x)) \ Prod.mk (T x) ⁻¹' A) = 0)
    (hx_eps : volume
      (Prod.mk x ⁻¹' (specialPhaseSpace f ∩ ((specialSemiflow T f ε ⁻¹' A) ∆ A))) = 0) :
    volume (Prod.mk (T x) ⁻¹' A) ≠ 0 ↔ volume (Prod.mk x ⁻¹' A) ≠ 0 := by
  have hf₀ : ∀ y, 0 ≤ f y := fun y ↦ hε.le.trans (hf_lo y)
  have h_cross_phi : ∀ s ∈ Ico (f x - ε) (f x),
      specialSemiflow T f ε (x, s) = (T x, s + (ε - f x)) := by
    intro s hs
    have h_le : birkhoffSum T f 1 x ≤ s + ε := by
      rw [birkhoffSum_one_apply]
      linarith [hs.1]
    have h_lt : s + ε < birkhoffSum T f 2 x := by
      rw [birkhoffSum_succ_apply, birkhoffSum_one_apply, Function.iterate_one]
      linarith [hs.2, hf_lo (T x)]
    rw [specialSemiflow_eq_of_birkhoffSum_bounds T hf₀ h_le h_lt, birkhoffSum_one_apply,
      Function.iterate_one]
    exact Prod.ext rfl (by ring)
  have h_pos_top : volume (Ico (f x - ε) (f x)) ≠ 0 := by simp [hε]
  have h_symm_top :
      volume
        (Ico (f x - ε) (f x) ∩
          (((fun s : ℝ ↦ s + (ε - f x)) ⁻¹' (Prod.mk (T x) ⁻¹' A)) ∆ (Prod.mk x ⁻¹' A))) = 0 := by
    refine measure_mono_null (fun s ⟨hs, hs_sd⟩ ↦ ?_) hx_eps
    refine ⟨⟨by linarith [hs.1, hf_lo x], hs.2⟩, ?_⟩
    simpa only [mem_preimage, mem_symmDiff, h_cross_phi s hs] using hs_sd
  have h_contra : ∀ (U V : Set ℝ),
      volume (Ico (f x - ε) (f x) \ U) = 0 →
      volume V = 0 →
      volume (Ico (f x - ε) (f x) ∩ (U ∆ V)) = 0 → False := by
    intro U V hU hV hUV
    refine h_pos_top (measure_mono_null (fun s hs ↦ ?_)
      (measure_union_null hU (measure_union_null hV hUV)))
    by_cases hsU : s ∈ U
    · by_cases hsV : s ∈ V
      · exact Or.inr (Or.inl hsV)
      · exact Or.inr (Or.inr ⟨hs, Or.inl ⟨hsU, hsV⟩⟩)
    · exact Or.inl ⟨hs, hsU⟩
  constructor
  · intro hTx_pos hx_zero
    have hTx_full : volume (Ico 0 (f (T x)) \ Prod.mk (T x) ⁻¹' A) = 0 :=
      hTx_dic.resolve_left hTx_pos
    have h_shift_null :
        volume
          (Ico (f x - ε) (f x) \ (fun s : ℝ ↦ s + (ε - f x)) ⁻¹' (Prod.mk (T x) ⁻¹' A)) = 0 := by
      have h_eq : (fun s : ℝ ↦ s + (ε - f x)) ⁻¹' (Ico 0 ε \ Prod.mk (T x) ⁻¹' A) =
          Ico (f x - ε) (f x) \ (fun s : ℝ ↦ s + (ε - f x)) ⁻¹' (Prod.mk (T x) ⁻¹' A) := by
        ext s
        simp only [mem_preimage, Set.mem_sdiff, mem_Ico]
        exact and_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩ Iff.rfl
      rw [← h_eq, measure_preimage_add_right]
      exact measure_mono_null (sdiff_le_sdiff_right (Ico_subset_Ico_right (hf_lo (T x)))) hTx_full
    exact h_contra _ _ h_shift_null hx_zero h_symm_top
  · intro hx_pos hTx_zero
    have hx_full : volume (Ico 0 (f x) \ Prod.mk x ⁻¹' A) = 0 :=
      hx_dic.resolve_left hx_pos
    have h_top_null : volume (Ico (f x - ε) (f x) \ Prod.mk x ⁻¹' A) = 0 :=
      measure_mono_null
        (sdiff_le_sdiff_right (Ico_subset_Ico_left (by linarith [hf_lo x]))) hx_full
    have h_shift_A_null :
        volume ((fun s : ℝ ↦ s + (ε - f x)) ⁻¹' (Prod.mk (T x) ⁻¹' A)) = 0 := by
      rwa [measure_preimage_add_right]
    rw [symmDiff_comm] at h_symm_top
    exact h_contra _ _ h_top_null h_shift_A_null h_symm_top

variable {X : Type*} [MeasurableSpace X]

/-- **Ambrose–Kakutani ergodicity transfer** to `(μ.prod volume).restrict (specialPhaseSpace f)`:
if `Ergodic T μ` and `f : X → ℝ` is measurable with `f y ≥ ε > 0` for all `y : X`, then the
`ℝ≥0`-semigroup action `t ↦ specialSemiflow T f t` is ergodic with respect to
`(μ.prod volume).restrict (specialPhaseSpace f)`. -/
theorem isErgodicSemigroupAction_specialSemiflow_restrict {μ : Measure X} {T : X → X}
    (hT : Ergodic T μ) {f : X → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ y, ε ≤ f y) :
    IsErgodicSemigroupAction NNReal
      ((μ.prod volume).restrict (specialPhaseSpace f))
      (fun t : NNReal ↦ specialSemiflow T f (t : ℝ)) := by
  have hf₀ : ∀ y, 0 ≤ f y := fun y ↦ hε.le.trans (hf_lo y)
  have h_sf : MeasurableSet (specialPhaseSpace f) := measurableSet_specialPhaseSpace hf
  set ν := (μ.prod volume).restrict (specialPhaseSpace f)
  rw [isErgodicSemigroupAction_iff]
  intro E hE h_inv
  set A := specialPhaseSpace f ∩ E
  have hA : MeasurableSet A := h_sf.inter hE
  have h_symm_zero : ∀ t : ℝ, 0 ≤ t → t ≤ ε →
      (μ.prod volume) (specialPhaseSpace f ∩ ((specialSemiflow T f t ⁻¹' A) ∆ A)) = 0 := by
    intro t ht _
    let t_nn : NNReal := ⟨t, ht⟩
    have ht_ae : ν ((specialSemiflow T f t ⁻¹' E) ∆ E) = 0 := h_inv t_nn
    rw [Measure.restrict_apply' h_sf, inter_comm] at ht_ae
    have h_eq_set : specialPhaseSpace f ∩ ((specialSemiflow T f t ⁻¹' A) ∆ A) =
        specialPhaseSpace f ∩ ((specialSemiflow T f t ⁻¹' E) ∆ E) := by
      ext p
      simp only [mem_inter_iff, mem_symmDiff, mem_preimage, A]
      by_cases hp : p ∈ specialPhaseSpace f
      · have hp_t : specialSemiflow T f t p ∈ specialPhaseSpace f :=
          specialSemiflow_mem_specialPhaseSpace T hε hf_lo ht hp
        simp [hp, hp_t]
      · simp [hp]
    rwa [h_eq_set]
  have h_rat_ae : ∀ᵐ x ∂μ, ∀ q : ℚ, (0 : ℝ) < q → (q : ℝ) ≤ ε →
      volume (Prod.mk x ⁻¹' (specialPhaseSpace f ∩
        ((specialSemiflow T f (q : ℝ) ⁻¹' A) ∆ A))) = 0 := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (0 : ℝ) < q ∧ (q : ℝ) ≤ ε
    · have h_m : MeasurableSet (specialPhaseSpace f ∩
          ((specialSemiflow T f (q : ℝ) ⁻¹' A) ∆ A)) :=
        h_sf.inter
          ((hA.preimage (measurable_specialSemiflow hT.measurable hf hε hf_lo (q : ℝ))).symmDiff hA)
      have h0 := h_symm_zero (q : ℝ) hq.1.le hq.2
      rw [Measure.prod_apply h_m,
        lintegral_eq_zero_iff (measurable_measure_prodMk_left h_m)] at h0
      filter_upwards [h0] with x hx _ _
      exact hx
    · exact Eventually.of_forall fun _ h1 h2 ↦ absurd ⟨h1, h2⟩ hq
  let B : Set X := {x : X | volume (Prod.mk x ⁻¹' A) ≠ 0}
  have hB_meas : MeasurableSet B :=
    (measurable_measure_prodMk_left hA) (measurableSet_singleton 0).compl
  have h_dichot_ae : ∀ᵐ x ∂μ,
      volume (Prod.mk x ⁻¹' A) = 0 ∨ volume (Ico 0 (f x) \ Prod.mk x ⁻¹' A) = 0 := by
    filter_upwards [h_rat_ae] with x hx
    have h_sub_A : Prod.mk x ⁻¹' A ∩ Ico 0 (f x) = Prod.mk x ⁻¹' A :=
      inter_eq_left.mpr fun s hs ↦ hs.1
    have h_res := volume_inter_Ico_eq_zero_or_sdiff_eq_zero_of_rat (hε.trans_le (hf_lo x)) hε
      (measurable_prodMk_left hA) (A := Prod.mk x ⁻¹' A) fun q hq₀ hq_lt ↦ ?_
    · rwa [h_sub_A] at h_res
    · have hq_le : (q : ℝ) ≤ ε := (lt_of_lt_of_le hq_lt (min_le_right _ _)).le
      have hx_q := hx q hq₀ hq_le
      rw [← measure_symmDiff_eq_zero_iff]
      refine measure_mono_null (fun s hs ↦ ?_) hx_q
      have hs_in : s ∈ Ico 0 (f x - (q : ℝ)) := by
        rcases hs with ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ <;> exact h
      have hs_sf : (x, s) ∈ specialPhaseSpace f := ⟨hs_in.1, by linarith [hs_in.2]⟩
      have h_le : birkhoffSum T f 0 x ≤ s + (q : ℝ) := by
        rw [birkhoffSum_zero_apply]
        linarith [hs_in.1]
      have h_lt : s + (q : ℝ) < birkhoffSum T f 1 x := by
        rw [birkhoffSum_one_apply]
        linarith [hs_in.2]
      have h_phi : specialSemiflow T f (q : ℝ) (x, s) = (x, s + (q : ℝ)) := by
        rw [specialSemiflow_eq_of_birkhoffSum_bounds T hf₀ h_le h_lt, birkhoffSum_zero_apply,
          sub_zero, Function.iterate_zero, id_eq]
      refine ⟨hs_sf, ?_⟩
      simp only [mem_symmDiff, mem_preimage, h_phi]
      rcases hs with ⟨⟨h1, _⟩, h2⟩ | ⟨⟨h1, _⟩, h2⟩
      · exact Or.inl ⟨h1, fun hA_s ↦ h2 ⟨hA_s, hs_in⟩⟩
      · exact Or.inr ⟨h1, fun hA_sq ↦ h2 ⟨hA_sq, hs_in⟩⟩
  have h_eps_ae : ∀ᵐ x ∂μ,
      volume (Prod.mk x ⁻¹' (specialPhaseSpace f ∩
        ((specialSemiflow T f ε ⁻¹' A) ∆ A))) = 0 := by
    have h_m : MeasurableSet (specialPhaseSpace f ∩ ((specialSemiflow T f ε ⁻¹' A) ∆ A)) :=
      h_sf.inter ((measurable_specialSemiflow hT.measurable hf hε hf_lo ε hA).symmDiff hA)
    have h0 := h_symm_zero ε hε.le le_rfl
    rwa [Measure.prod_apply h_m, lintegral_eq_zero_iff (measurable_measure_prodMk_left h_m)] at h0
  have hTx_dichot_ae : ∀ᵐ x ∂μ,
      volume (Prod.mk (T x) ⁻¹' A) = 0 ∨ volume (Ico 0 (f (T x)) \ Prod.mk (T x) ⁻¹' A) = 0 :=
    hT.quasiMeasurePreserving.ae h_dichot_ae
  have hB_inv : (T ⁻¹' B : Set X) =ᵐ[μ] B := by
    filter_upwards [h_dichot_ae, hTx_dichot_ae, h_eps_ae] with x hx_dic hTx_dic hx_eps
    exact volume_preimage_ne_zero_iff_of_top_crossing hε hf_lo hx_dic hTx_dic hx_eps
  rcases hT.toPreErgodic.ae_empty_or_univ hB_meas.nullMeasurableSet hB_inv with hB_empty | hB_univ
  · left
    rw [Measure.restrict_apply hE, inter_comm E (specialPhaseSpace f), Measure.prod_apply hA,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hA)]
    rw [ae_eq_empty] at hB_empty
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hB_empty] with x hx
    exact not_not.mp hx
  · right
    have hAc : MeasurableSet (specialPhaseSpace f \ E) := h_sf.diff hE
    have h_eq_compl : Eᶜ ∩ specialPhaseSpace f = specialPhaseSpace f \ E := by
      ext p
      simp [Set.mem_sdiff, and_comm]
    rw [Measure.restrict_apply hE.compl, h_eq_compl, Measure.prod_apply hAc,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hAc)]
    have hBc : μ Bᶜ = 0 := by rwa [← ae_eq_univ]
    filter_upwards [h_dichot_ae, measure_eq_zero_iff_ae_notMem.mp hBc] with x hx_dic hx_nBc
    have hxB : x ∈ B := not_not.mp hx_nBc
    have h_fib_eq : Prod.mk x ⁻¹' (specialPhaseSpace f \ E) = Ico 0 (f x) \ Prod.mk x ⁻¹' A := by
      ext s
      simp [A, mem_Ico]
    rw [h_fib_eq]
    exact hx_dic.resolve_left hxB

/-- **Ambrose–Kakutani ergodicity transfer** to `MeasureTheory.suspensionMeasure μ f`: if
`Ergodic T μ` and `f : X → ℝ` is measurable with `f y ≥ ε > 0` for all `y : X`, then the
`ℝ≥0`-semigroup action `t ↦ specialSemiflow T f t` is ergodic with respect to
`suspensionMeasure μ f`. -/
theorem isErgodicSemigroupAction_specialSemiflow_suspensionMeasure {μ : Measure X} {T : X → X}
    (hT : Ergodic T μ) {f : X → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ y, ε ≤ f y) :
    IsErgodicSemigroupAction NNReal (suspensionMeasure μ f)
      (fun t : NNReal ↦ specialSemiflow T f (t : ℝ)) := by
  by_cases hf_int : Integrable f μ
  · by_cases h_pos : 0 < ∫ x, f x ∂μ
    · rw [suspensionMeasure_of_integrable_pos μ hf_int h_pos]
      set c := ENNReal.ofReal (∫ x, f x ∂μ)⁻¹
      have hc_ne : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr h_pos)
      have h_erg := isErgodicSemigroupAction_specialSemiflow_restrict hT hf hε hf_lo
      rw [isErgodicSemigroupAction_iff] at h_erg ⊢
      intro E hE h_inv
      have h_inv' : IsAlmostInvariantSemigroupSet NNReal
          ((μ.prod volume).restrict (specialPhaseSpace f))
          (fun t : NNReal ↦ specialSemiflow T f (t : ℝ)) E := by
        intro t
        have ht := h_inv t
        simp only [smul_apply, smul_eq_mul, mul_eq_zero] at ht
        exact ht.resolve_left hc_ne
      rcases h_erg E hE h_inv' with h0 | h0c
      · exact Or.inl (by simp [h0])
      · exact Or.inr (by simp [h0c])
    · rw [suspensionMeasure_of_integral_nonpos μ (not_lt.mp h_pos), isErgodicSemigroupAction_iff]
      exact fun _ _ _ ↦ Or.inl rfl
  · rw [suspensionMeasure_of_not_integrable μ hf_int, isErgodicSemigroupAction_iff]
    exact fun _ _ _ ↦ Or.inl rfl

/-- Ambrose–Kakutani ergodicity transfer to `Dynamics.specialSemiflowRestrict` on
`Dynamics.SpecialPhaseSubtype` equipped with `(μ.prod volume).comap Subtype.val`. -/
theorem isErgodicSemigroupAction_specialSemiflowRestrict {μ : Measure X} {T : X → X}
    (hT : Ergodic T μ) {f : X → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ y, ε ≤ f y) :
    IsErgodicSemigroupAction NNReal
      ((μ.prod volume).comap Subtype.val)
      (fun t : NNReal ↦ specialSemiflowRestrict T hε hf_lo (NNReal.coe_nonneg t)) := by
  have h_sf : MeasurableSet (specialPhaseSpace f) := measurableSet_specialPhaseSpace hf
  have h_emb : MeasurableEmbedding (Subtype.val : SpecialPhaseSubtype f → X × ℝ) :=
    MeasurableEmbedding.subtypeVal h_sf
  have h_erg := isErgodicSemigroupAction_specialSemiflow_restrict hT hf hε hf_lo
  rw [isErgodicSemigroupAction_iff] at h_erg ⊢
  intro s hs h_inv
  have hs_img : MeasurableSet (Subtype.val '' s) := h_emb.measurableSet_image.mpr hs
  have h_sub : Subtype.val '' s ⊆ specialPhaseSpace f := Subtype.coe_image_subset _ s
  have h_inv_img : IsAlmostInvariantSemigroupSet NNReal
      ((μ.prod volume).restrict (specialPhaseSpace f))
      (fun t : NNReal ↦ specialSemiflow T f (t : ℝ)) (Subtype.val '' s) := by
    intro t
    have ht := h_inv t
    rw [h_emb.comap_apply, Set.image_symmDiff Subtype.val_injective,
      image_val_preimage_specialSemiflowRestrict T] at ht
    rw [Measure.restrict_apply' h_sf]
    have h_eq : ((specialSemiflow T f (t : ℝ) ⁻¹' (Subtype.val '' s)) ∆ (Subtype.val '' s)) ∩
          specialPhaseSpace f =
        (specialPhaseSpace f ∩ specialSemiflow T f (t : ℝ) ⁻¹' (Subtype.val '' s)) ∆
          (Subtype.val '' s) := by
      ext p
      simp only [mem_inter_iff, mem_symmDiff]
      by_cases hp : p ∈ specialPhaseSpace f
      · simp [hp]
      · have hps : p ∉ Subtype.val '' s := fun hmem ↦ hp (h_sub hmem)
        simp [hp, hps]
    rwa [h_eq]
  rcases h_erg (Subtype.val '' s) hs_img h_inv_img with h0 | h0c
  · left
    rw [h_emb.comap_apply]
    rw [Measure.restrict_apply hs_img, inter_eq_self_of_subset_left h_sub] at h0
    exact h0
  · right
    rw [h_emb.comap_apply]
    rw [Measure.restrict_apply hs_img.compl] at h0c
    have h_compl_eq : Subtype.val '' sᶜ = (Subtype.val '' s)ᶜ ∩ specialPhaseSpace f := by
      ext p
      refine ⟨?_, ?_⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨fun ⟨q', hq', h_eq⟩ ↦ hq (Subtype.ext h_eq ▸ hq'), q.property⟩
      · rintro ⟨h_not, hp⟩
        exact ⟨⟨p, hp⟩, fun hp_s ↦ h_not ⟨⟨p, hp⟩, hp_s, rfl⟩, rfl⟩
    rwa [h_compl_eq]

end AmbroseKakutaniErgodicity

end Dynamics
