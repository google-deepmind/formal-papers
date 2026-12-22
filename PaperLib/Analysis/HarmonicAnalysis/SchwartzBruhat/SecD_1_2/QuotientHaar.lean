/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.UrysohnsLemma

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Weil's Quotient Integral Formula on `C_c(G)`

Given a locally compact Hausdorff abelian topological group `G`, a closed subgroup `H ≤ G`, and
Haar measures `μG` on `G` and `μH` on `H`, this file constructs the canonical regular Haar measure
`weilQuotientMeasure` on the quotient group `G ⧸ H` satisfying Weil's quotient integral formula
`∫ x : G ⧸ H, (∫ h : H, f (x * h) ∂μH) ∂ν = ∫ g : G, f g ∂μG` for every compactly supported
continuous function `f : G → ℝ` (and `f : G → ℂ`).

## Main declarations

- `MeasureTheory.quotientIntegral`: the orbit-averaged function
  `x ↦ ∫ h : H, f (Quotient.out x * (h : G)) ∂μH` on `G ⧸ H`.
- `MeasureTheory.quotientIntegralCc`: the orbit-averaging map `C_c(G, E) → C_c(G ⧸ H, E)`.
- `MeasureTheory.exists_lift_quotientIntegral_eq`: surjectivity of `quotientIntegral` from
  `C_c(G, ℝ)` onto `C_c(G ⧸ H, ℝ)`, preserving nonnegativity.
- `MeasureTheory.integral_inv_eq_self_of_hasCompactSupport`: inversion invariance of Haar integrals
  of compactly supported continuous functions on locally compact abelian groups.
- `MeasureTheory.integral_nonneg_of_quotientIntegral_nonneg`: positivity of the induced quotient
  functional.
- `MeasureTheory.weilQuotientFunctional`: the positive linear functional on `C_c(G ⧸ H, ℝ)`
  descending `∫ · ∂μG` along `quotientIntegral`.
- `MeasureTheory.weilQuotientMeasure`: the Riesz measure of `weilQuotientFunctional`.
- `MeasureTheory.integral_quotientIntegral_eq_of_hasCompactSupport` and
  `MeasureTheory.integral_quotientIntegral_eq_of_hasCompactSupport_complex`: Weil's quotient
  integral formula for `ℝ`-valued and `ℂ`-valued functions in `C_c(G)`.
- `MeasureTheory.existsUnique_weilQuotientMeasure`: existence and uniqueness among regular
  measures of the Haar measure on `G ⧸ H` satisfying Weil's quotient integral formula.
- `MeasureTheory.weilQuotientMeasure_smul_left` and
  `MeasureTheory.weilQuotientMeasure_smul_right`: scaling laws for `weilQuotientMeasure`.

## Source correspondence

- Weil's quotient integral formula on `C_c(G)` for locally compact abelian groups.
-/

open Set Filter Function TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported

namespace MeasureTheory

@[expose] public section

/-! ### Orbit-averaged function `quotientIntegral` -/

section Basic

variable {G E : Type*} [CommGroup G] [MeasurableSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Subgroup G}

/-- The orbit-averaged function on `G ⧸ H` obtained by integrating `f` along the coset `x * H`
with respect to a measure `μH` on `H`. -/
noncomputable def quotientIntegral (μH : Measure H) (f : G → E) (x : G ⧸ H) : E :=
  ∫ h : H, f (Quotient.out x * (h : G)) ∂μH

lemma quotientIntegral_def (μH : Measure H) (f : G → E) (x : G ⧸ H) :
    quotientIntegral μH f x = ∫ h : H, f (Quotient.out x * (h : G)) ∂μH :=
  rfl

@[simp, grind =]
lemma quotientIntegral_zero (μH : Measure H) (x : G ⧸ H) :
    quotientIntegral μH (0 : G → E) x = 0 := by
  simp [quotientIntegral_def]

@[simp, grind =]
lemma quotientIntegral_smul {𝕜 : Type*} [NormedField 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (μH : Measure H) (c : 𝕜) (f : G → E) (x : G ⧸ H) :
    quotientIntegral μH (c • f) x = c • quotientIntegral μH f x := by
  simpa [quotientIntegral_def] using
    integral_smul (μ := μH) c (fun h : H ↦ f (Quotient.out x * (h : G)))

@[simp]
lemma quotientIntegral_const_mul {L : Type*} [RCLike L] (μH : Measure H) (c : L) (f : G → L)
    (x : G ⧸ H) :
    quotientIntegral μH (fun g ↦ c * f g) x = c * quotientIntegral μH f x := by
  simpa [quotientIntegral_def] using
    integral_const_mul (μ := μH) c (fun h : H ↦ f (Quotient.out x * (h : G)))

lemma quotientIntegral_nonneg (μH : Measure H) {f : G → ℝ} (hf : ∀ g, 0 ≤ f g) (x : G ⧸ H) :
    0 ≤ quotientIntegral μH f x :=
  integral_nonneg fun h ↦ hf (Quotient.out x * (h : G))

lemma quotientIntegral_add (μH : Measure H) {f₁ f₂ : G → E} {x : G ⧸ H}
    (hf₁ : Integrable (fun h : H ↦ f₁ (Quotient.out x * (h : G))) μH)
    (hf₂ : Integrable (fun h : H ↦ f₂ (Quotient.out x * (h : G))) μH) :
    quotientIntegral μH (f₁ + f₂) x = quotientIntegral μH f₁ x + quotientIntegral μH f₂ x := by
  simpa [quotientIntegral_def] using integral_add hf₁ hf₂

lemma quotientIntegral_re (μH : Measure H) {f : G → ℂ} {x : G ⧸ H}
    (hf : Integrable (fun h : H ↦ f (Quotient.out x * (h : G))) μH) :
    (quotientIntegral μH f x).re = quotientIntegral μH (fun g ↦ (f g).re) x := by
  simpa [quotientIntegral_def] using (integral_re hf).symm

lemma quotientIntegral_im (μH : Measure H) {f : G → ℂ} {x : G ⧸ H}
    (hf : Integrable (fun h : H ↦ f (Quotient.out x * (h : G))) μH) :
    (quotientIntegral μH f x).im = quotientIntegral μH (fun g ↦ (f g).im) x := by
  simpa [quotientIntegral_def] using (integral_im hf).symm

section Invariant

variable [MeasurableMul H]

@[simp, grind =]
lemma quotientIntegral_mk (μH : Measure H) [μH.IsMulLeftInvariant] (f : G → E) (g : G) :
    quotientIntegral μH f (g : G ⧸ H) = ∫ h : H, f (g * (h : G)) ∂μH := by
  rw [quotientIntegral_def]
  have hrel : g⁻¹ * Quotient.out (g : G ⧸ H) ∈ H := by
    rw [← QuotientGroup.eq]
    exact (QuotientGroup.out_eq' (g : G ⧸ H)).symm
  let h₀ : H := ⟨g⁻¹ * Quotient.out (g : G ⧸ H), hrel⟩
  have hmul : ∀ h : H, Quotient.out (g : G ⧸ H) * (h : G) = g * ((h₀ * h : H) : G) := by
    intro h
    simp [h₀, mul_assoc]
  simp_rw [hmul]
  exact integral_mul_left_eq_self (fun h : H ↦ f (g * (h : G))) h₀

lemma quotientIntegral_mk_comm (μH : Measure H) [μH.IsMulLeftInvariant] (f : G → E) (g : G) :
    quotientIntegral μH f (g : G ⧸ H) = ∫ h : H, f ((h : G) * g) ∂μH := by
  rw [quotientIntegral_mk]
  congr 1 with h
  rw [mul_comm]

lemma quotientIntegral_mk_inv (μH : Measure H) [MeasurableInv H] [μH.IsMulLeftInvariant]
    [μH.IsInvInvariant] (f : G → E) (g : G) :
    quotientIntegral μH f (g : G ⧸ H) = ∫ h : H, f ((h : G)⁻¹ * g) ∂μH := by
  rw [quotientIntegral_mk_comm]
  simpa using (integral_inv_eq_self (fun h : H ↦ f ((h : G) * g)) μH).symm

lemma quotientIntegral_translate (μH : Measure H) [μH.IsMulLeftInvariant] (f : G → E) (a : G)
    (x : G ⧸ H) :
    quotientIntegral μH (fun y ↦ f (a * y)) x = quotientIntegral μH f ((a : G ⧸ H) * x) := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [← QuotientGroup.mk_mul, quotientIntegral_mk, quotientIntegral_mk]
    simp_rw [mul_assoc]

end Invariant

end Basic

/-! ### Continuity and compact support on `C_c(G, E)` -/

section CompactSupport

variable {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}

/-- The restriction of a translate of a compactly supported function on `G` to a closed subgroup `H`
has compact support in `H`. -/
lemma hasCompactSupport_comp_mul_subtype [Zero E] (hH : IsClosed (H : Set G)) {f : G → E}
    (hf : HasCompactSupport f) (g : G) :
    HasCompactSupport (fun h : H ↦ f (g * (h : G))) := by
  have hcomp : IsCompact (((↑) : H → G) ⁻¹' (g⁻¹ • tsupport f)) :=
    hH.isClosedEmbedding_subtypeVal.isCompact_preimage (hf.smul g⁻¹)
  refine HasCompactSupport.intro' hcomp ?_ fun h hh ↦ ?_
  · exact ((isClosed_tsupport f).smul g⁻¹).preimage continuous_subtypeVal
  · refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hh ?_
    change (h : G) ∈ g⁻¹ • tsupport f
    exact ⟨g * (h : G), hmem, by simp⟩

variable [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E]

/-- Translates of compactly supported continuous functions on `G` are integrable along a closed
subgroup `H` with respect to any locally finite measure `μH` on `H`. -/
lemma integrable_comp_mul_subtype (hH : IsClosed (H : Set G)) (μH : Measure H)
    [IsFiniteMeasureOnCompacts μH] {f : G → E} (hfc : Continuous f) (hfs : HasCompactSupport f)
    (g : G) :
    Integrable (fun h : H ↦ f (g * (h : G))) μH := by
  have hcont : Continuous (fun h : H ↦ f (g * (h : G))) :=
    hfc.comp (continuous_const.mul continuous_subtypeVal)
  exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_comp_mul_subtype hH hfs g)

variable [NormedSpace ℝ E]

/-- The orbit-averaged function `quotientIntegral μH f` has compact support whenever `f : G → E` has
compact support and `H` is closed. -/
theorem hasCompactSupport_quotientIntegral (hH : IsClosed (H : Set G))
    (μH : Measure H) [μH.IsMulLeftInvariant] {f : G → E} (hfs : HasCompactSupport f) :
    HasCompactSupport (quotientIntegral μH f) := by
  have : IsClosed (H : Set G) := hH
  have hK : IsCompact ((QuotientGroup.mk : G → G ⧸ H) '' tsupport f) :=
    hfs.image QuotientGroup.continuous_mk
  refine HasCompactSupport.intro' hK hK.isClosed fun x hx ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [quotientIntegral_mk]
    have hzero : ∀ h : H, f (g * (h : G)) = 0 := by
      intro h
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ?_
      refine ⟨g * (h : G), hmem, ?_⟩
      rw [QuotientGroup.eq]
      simp
    simp [hzero]

variable [LocallyCompactSpace G]

/-- The orbit-averaged function `quotientIntegral μH f` is continuous whenever `f : G → E` is
continuous with compact support and `H` is closed. -/
theorem continuous_quotientIntegral_of_hasCompactSupport (hH : IsClosed (H : Set G))
    (μH : Measure H) [IsFiniteMeasureOnCompacts μH] [μH.IsMulLeftInvariant] {f : G → E}
    (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (quotientIntegral μH f) := by
  rw [← QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
  have hcomp_eq : quotientIntegral μH f ∘ (QuotientGroup.mk : G → G ⧸ H) =
      fun g : G ↦ ∫ h : H, f (g * (h : G)) ∂μH := by
    ext g
    exact quotientIntegral_mk μH f g
  rw [hcomp_eq, continuous_iff_continuousAt]
  intro g₀
  obtain ⟨V, hVc, hVnhds⟩ := exists_compact_mem_nhds g₀
  let K : Set H := ((↑) : H → G) ⁻¹' (V⁻¹ * tsupport f)
  have hKc : IsCompact K :=
    hH.isClosedEmbedding_subtypeVal.isCompact_preimage (hVc.inv.mul hfs)
  have hcontOn : ContinuousOn (fun g : G ↦ ∫ h : H, f (g * (h : G)) ∂μH) V := by
    refine continuousOn_integral_of_compact_support hKc ?_ ?_
    · exact (hfc.comp
        (continuous_fst.mul (continuous_subtypeVal.comp continuous_snd))).continuousOn
    · intro g h hg hh
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hh ?_
      refine ⟨g⁻¹, Set.inv_mem_inv.mpr hg, g * (h : G), hmem, by simp⟩
  exact hcontOn.continuousAt hVnhds

/-- Orbit averaging as a map from `C_c(G, E)` to `C_c(G ⧸ H, E)`. -/
noncomputable def quotientIntegralCc (hH : IsClosed (H : Set G)) (μH : Measure H)
    [IsFiniteMeasureOnCompacts μH] [μH.IsMulLeftInvariant] (f : C_c(G, E)) : C_c(G ⧸ H, E) where
  toFun := quotientIntegral μH f
  continuous_toFun :=
    continuous_quotientIntegral_of_hasCompactSupport hH μH f.continuous f.hasCompactSupport
  hasCompactSupport' := hasCompactSupport_quotientIntegral hH μH f.hasCompactSupport

lemma quotientIntegralCc_def (hH : IsClosed (H : Set G)) (μH : Measure H)
    [IsFiniteMeasureOnCompacts μH] [μH.IsMulLeftInvariant] (f : C_c(G, E)) :
    (quotientIntegralCc hH μH f : G ⧸ H → E) = quotientIntegral μH f :=
  rfl

@[simp, grind =]
lemma quotientIntegralCc_apply (hH : IsClosed (H : Set G)) (μH : Measure H)
    [IsFiniteMeasureOnCompacts μH] [μH.IsMulLeftInvariant] (f : C_c(G, E)) (x : G ⧸ H) :
    quotientIntegralCc hH μH f x = quotientIntegral μH f x :=
  rfl

end CompactSupport

/-! ### Surjectivity of `quotientIntegral` onto `C_c(G ⧸ H, ℝ)` -/

section Surjectivity

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}

/-- Every compactly supported continuous real function on `G ⧸ H` is the orbit average of some
compactly supported continuous real function on `G`, which can be chosen nonnegative whenever the
given function is nonnegative. -/
theorem exists_lift_quotientIntegral_eq (hH : IsClosed (H : Set G)) (μH : Measure H)
    [μH.IsHaarMeasure] (φ : C_c(G ⧸ H, ℝ)) :
    ∃ f : C_c(G, ℝ),
      quotientIntegral μH f = φ ∧ ((∀ x, 0 ≤ φ x) → ∀ g, 0 ≤ f g) := by
  have : IsClosed (H : Set G) := hH
  obtain ⟨L, hLc, hφL⟩ := QuotientGroup.isOpenMap_coe.exists_isCompact_subset_image
    φ.hasCompactSupport (by simp [QuotientGroup.mk_surjective.range_eq])
  obtain ⟨ψ, hψ_one, -, hψ_supp, hψ_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact hLc isClosed_empty (disjoint_empty L)
  have hψ_nonneg : ∀ g : G, 0 ≤ ψ g := fun g ↦ (hψ_Icc g).1
  let q : G ⧸ H → ℝ := quotientIntegral μH ψ
  have hq_cont : Continuous q :=
    continuous_quotientIntegral_of_hasCompactSupport hH μH ψ.continuous hψ_supp
  have hq_nonneg : ∀ x : G ⧸ H, 0 ≤ q x := quotientIntegral_nonneg μH hψ_nonneg
  have hq_pos : ∀ x ∈ tsupport φ, 0 < q x := by
    intro x hx
    obtain ⟨g, hgL, rfl⟩ := hφL hx
    have hcont : Continuous (fun h : H ↦ ψ (g * (h : G))) :=
      ψ.continuous.comp (continuous_const.mul continuous_subtypeVal)
    have hsupp : HasCompactSupport (fun h : H ↦ ψ (g * (h : G))) :=
      hasCompactSupport_comp_mul_subtype hH hψ_supp g
    have hnonneg : (0 : H → ℝ) ≤ fun h : H ↦ ψ (g * (h : G)) := fun h ↦ hψ_nonneg _
    have hne : ψ (g * ((1 : H) : G)) ≠ 0 := by
      simp [hψ_one hgL]
    simpa only [q, quotientIntegral_mk] using
      hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hsupp hnonneg hne
  let fFun : G → ℝ :=
    fun g ↦ (if q (g : G ⧸ H) = 0 then 0 else φ (g : G ⧸ H) / q (g : G ⧸ H)) * ψ g
  have hf_cont : Continuous fFun := by
    let U₁ : Set G := {g | 0 < q (g : G ⧸ H)}
    let U₂ : Set G := {g | (g : G ⧸ H) ∉ tsupport φ}
    have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (hq_cont.comp QuotientGroup.continuous_mk)
    have hU₂ : IsOpen U₂ := (isClosed_tsupport φ).isOpen_compl.preimage QuotientGroup.continuous_mk
    rw [continuous_iff_continuousAt]
    intro g
    by_cases hg : (g : G ⧸ H) ∈ tsupport φ
    · have hgU₁ : g ∈ U₁ := hq_pos _ hg
      have hOn : ContinuousOn fFun U₁ := by
        have heq : EqOn fFun (fun y ↦ φ (y : G ⧸ H) / q (y : G ⧸ H) * ψ y) U₁ := by
          intro y hy
          have hpos : 0 < q (y : G ⧸ H) := hy
          simp only [fFun, hpos.ne', ↓reduceIte]
        refine ContinuousOn.congr ?_ heq
        refine ContinuousOn.mul ?_ ψ.continuous.continuousOn
        exact (φ.continuous.comp QuotientGroup.continuous_mk).continuousOn.div
          (hq_cont.comp QuotientGroup.continuous_mk).continuousOn
          (fun y hy ↦ (show 0 < q (y : G ⧸ H) from hy).ne')
      exact hOn.continuousAt (hU₁.mem_nhds hgU₁)
    · have hgU₂ : g ∈ U₂ := hg
      have hOn : ContinuousOn fFun U₂ := by
        have heq : EqOn fFun 0 U₂ := by
          intro y hy
          have hφy : φ (y : G ⧸ H) = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [fFun, hφy]
        exact continuousOn_const.congr heq
      exact hOn.continuousAt (hU₂.mem_nhds hgU₂)
  have hf_supp : HasCompactSupport fFun := hψ_supp.mul_left
  let f : C_c(G, ℝ) := ⟨⟨fFun, hf_cont⟩, hf_supp⟩
  refine ⟨f, ?_, ?_⟩
  · ext x
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [quotientIntegral_mk]
      have hfactor : ∀ h : H,
          f (g * (h : G)) =
            (if q (g : G ⧸ H) = 0 then 0 else φ (g : G ⧸ H) / q (g : G ⧸ H)) *
              ψ (g * (h : G)) := by
        intro h
        have hmk : ((g * (h : G) : G) : G ⧸ H) = (g : G ⧸ H) := by
          rw [QuotientGroup.eq]
          simp
        simp [f, fFun, hmk]
      simp_rw [hfactor]
      rw [integral_const_mul, ← quotientIntegral_mk μH (⇑ψ) g]
      change (if q (g : G ⧸ H) = 0 then 0 else φ (g : G ⧸ H) / q (g : G ⧸ H)) *
          q (g : G ⧸ H) = φ (g : G ⧸ H)
      by_cases hqg : q (g : G ⧸ H) = 0
      · have hnotmem : (g : G ⧸ H) ∉ tsupport φ := fun hm ↦ (hq_pos _ hm).ne' hqg
        simp [hqg, image_eq_zero_of_notMem_tsupport hnotmem]
      · simp [hqg, div_mul_cancel₀ _ hqg]
  · intro hφ_nonneg g
    refine mul_nonneg ?_ (hψ_nonneg g)
    split_ifs with hqg
    · exact le_rfl
    · exact div_nonneg (hφ_nonneg _) (hq_nonneg _)

/-- Every compactly supported continuous `E`-valued function on `G ⧸ H` is the orbit average of
some compactly supported continuous `E`-valued function on `G`. -/
theorem exists_lift_quotientIntegral_eq_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hH : IsClosed (H : Set G)) (μH : Measure H) [μH.IsHaarMeasure]
    (φ : C_c(G ⧸ H, E)) :
    ∃ f : C_c(G, E), quotientIntegral μH f = φ := by
  have : IsClosed (H : Set G) := hH
  obtain ⟨L, hLc, hφL⟩ := QuotientGroup.isOpenMap_coe.exists_isCompact_subset_image
    φ.hasCompactSupport (by simp [QuotientGroup.mk_surjective.range_eq])
  obtain ⟨ψ, hψ_one, -, hψ_supp, hψ_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact hLc isClosed_empty (disjoint_empty L)
  have hψ_nonneg : ∀ g : G, 0 ≤ ψ g := fun g ↦ (hψ_Icc g).1
  let q : G ⧸ H → ℝ := quotientIntegral μH ψ
  have hq_cont : Continuous q :=
    continuous_quotientIntegral_of_hasCompactSupport hH μH ψ.continuous hψ_supp
  have hq_pos : ∀ x ∈ tsupport φ, 0 < q x := by
    intro x hx
    obtain ⟨g, hgL, rfl⟩ := hφL hx
    have hcont : Continuous (fun h : H ↦ ψ (g * (h : G))) :=
      ψ.continuous.comp (continuous_const.mul continuous_subtypeVal)
    have hsupp : HasCompactSupport (fun h : H ↦ ψ (g * (h : G))) :=
      hasCompactSupport_comp_mul_subtype hH hψ_supp g
    have hnonneg : (0 : H → ℝ) ≤ fun h : H ↦ ψ (g * (h : G)) := fun h ↦ hψ_nonneg _
    have hne : ψ (g * ((1 : H) : G)) ≠ 0 := by
      simp [hψ_one hgL]
    simpa only [q, quotientIntegral_mk] using
      hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hsupp hnonneg hne
  let fFun : G → E :=
    fun g ↦ (ψ g / q (g : G ⧸ H)) • φ (g : G ⧸ H)
  have hf_cont : Continuous fFun := by
    let U₁ : Set G := {g | 0 < q (g : G ⧸ H)}
    let U₂ : Set G := {g | (g : G ⧸ H) ∉ tsupport φ}
    have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (hq_cont.comp QuotientGroup.continuous_mk)
    have hU₂ : IsOpen U₂ := (isClosed_tsupport φ).isOpen_compl.preimage QuotientGroup.continuous_mk
    rw [continuous_iff_continuousAt]
    intro g
    by_cases hg : (g : G ⧸ H) ∈ tsupport φ
    · have hOn : ContinuousOn fFun U₁ :=
        (ψ.continuous.continuousOn.div
          (hq_cont.comp QuotientGroup.continuous_mk).continuousOn
          (fun y hy ↦ (show 0 < q (y : G ⧸ H) from hy).ne')).smul
          (φ.continuous.comp QuotientGroup.continuous_mk).continuousOn
      exact hOn.continuousAt (hU₁.mem_nhds (hq_pos _ hg))
    · have hOn : ContinuousOn fFun U₂ := by
        have heq : EqOn fFun 0 U₂ := by
          intro y hy
          simp [fFun, image_eq_zero_of_notMem_tsupport hy]
        exact continuousOn_const.congr heq
      exact hOn.continuousAt (hU₂.mem_nhds hg)
  have hf_supp : HasCompactSupport fFun := by
    refine HasCompactSupport.intro' hψ_supp (isClosed_tsupport ψ) fun g hg ↦ ?_
    simp [fFun, image_eq_zero_of_notMem_tsupport hg]
  refine ⟨⟨⟨fFun, hf_cont⟩, hf_supp⟩, ?_⟩
  ext x
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [quotientIntegral_mk]
    have hfactor : ∀ h : H,
        fFun (g * (h : G)) = (ψ (g * (h : G)) / q (g : G ⧸ H)) • φ (g : G ⧸ H) := by
      intro h
      have hmk : ((g * (h : G) : G) : G ⧸ H) = (g : G ⧸ H) := by
        rw [QuotientGroup.eq]
        simp
      simp [fFun, hmk]
    change ∫ h : H, fFun (g * (h : G)) ∂μH = φ (g : G ⧸ H)
    simp_rw [hfactor]
    rw [integral_smul_const]
    have hint : ∫ h : H, ψ (g * (h : G)) / q (g : G ⧸ H) ∂μH =
        q (g : G ⧸ H) / q (g : G ⧸ H) := by
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const, ← quotientIntegral_mk μH (⇑ψ) g]
    rw [hint]
    by_cases hqg : q (g : G ⧸ H) = 0
    · have hnotmem : (g : G ⧸ H) ∉ tsupport φ := fun hm ↦ (hq_pos _ hm).ne' hqg
      simp [hqg, image_eq_zero_of_notMem_tsupport hnotmem]
    · simp [div_self hqg]

end Surjectivity

/-! ### Inversion invariance and well-definedness of the quotient functional -/

section Positivity

/-- On a locally compact abelian topological group `H`, any Haar measure is inversion-invariant
when integrating compactly supported continuous real functions. -/
theorem integral_inv_eq_self_of_hasCompactSupport {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsHaarMeasure] {f : H → ℝ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    ∫ h : H, f h⁻¹ ∂μH = ∫ h : H, f h ∂μH := by
  have : IsFiniteMeasureOnCompacts μH.inv := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.inv_apply]
    exact hK.inv.measure_lt_top
  have hc : ∀ g : H → ℝ, Continuous g → HasCompactSupport g →
      ∫ h : H, g h⁻¹ ∂μH = (Measure.haarScalarFactor μH.inv μH : ℝ) * ∫ h : H, g h ∂μH := by
    intro g hgc hgs
    have hmap : ∫ h : H, g h ∂μH.inv = ∫ h : H, g h⁻¹ ∂μH := by
      rw [Measure.inv_def, integral_map measurable_inv.aemeasurable hgc.aestronglyMeasurable]
    rw [← hmap, Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μH.inv μH hgc hgs,
      integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  let c : ℝ := Measure.haarScalarFactor μH.inv μH
  have hc_one : c = 1 := by
    obtain ⟨g, hg_supp, hg_nonneg, hg_one⟩ := exists_continuous_nonneg_pos (1 : H)
    have hint_pos : 0 < ∫ h : H, g h ∂μH :=
      g.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg_supp hg_nonneg hg_one
    have hg_inv_cont : Continuous (fun h : H ↦ g h⁻¹) := g.continuous.comp continuous_inv
    have hg_inv_supp : HasCompactSupport (fun h : H ↦ g h⁻¹) :=
      hg_supp.comp_homeomorph (Homeomorph.inv H)
    have h1 := hc g g.continuous hg_supp
    have h2 := hc (fun h : H ↦ g h⁻¹) hg_inv_cont hg_inv_supp
    simp only [inv_inv] at h2
    rw [h1, ← mul_assoc] at h2
    have hsq : c * c = 1 := by
      nlinarith
    have hc_nonneg : 0 ≤ c := NNReal.coe_nonneg _
    nlinarith
  simpa [c, hc_one] using hc f hfc hfs

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}

/-- If a compactly supported continuous function `f : G → ℝ` has nonnegative orbit average
`quotientIntegral μH f ≥ 0`, then its Haar integral on `G` is nonnegative. -/
theorem integral_nonneg_of_quotientIntegral_nonneg (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] {f : G → ℝ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) (hnonneg : ∀ x : G ⧸ H, 0 ≤ quotientIntegral μH f x) :
    0 ≤ ∫ g : G, f g ∂μG := by
  have : IsClosed (H : Set G) := hH
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  let K : Set (G ⧸ H) := (QuotientGroup.mk : G → G ⧸ H) '' tsupport f
  have hKc : IsCompact K := hfs.image QuotientGroup.continuous_mk
  obtain ⟨η, hη_one, -, hη_supp, hη_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact hKc isClosed_empty (disjoint_empty K)
  obtain ⟨ψ, hψ_eq, hψ_nonneg⟩ :=
    exists_lift_quotientIntegral_eq hH μH ⟨η, hη_supp⟩
  have hψ_ge : ∀ g : G, 0 ≤ ψ g := hψ_nonneg fun x ↦ (hη_Icc x).1
  have hF_supp : HasCompactSupport (fun p : G × H ↦ f p.1 * ψ (p.1 * (p.2 : G))) := by
    let M : Set H := ((↑) : H → G) ⁻¹' ((tsupport f)⁻¹ * tsupport ψ)
    have hMc : IsCompact M :=
      hH.isClosedEmbedding_subtypeVal.isCompact_preimage (hfs.inv.mul ψ.hasCompactSupport)
    refine HasCompactSupport.intro' (hfs.prod hMc)
      ((isClosed_tsupport f).prod (hMc.isClosed)) fun p hp ↦ ?_
    by_cases hp1 : p.1 ∈ tsupport f
    · have hp2 : p.2 ∉ M := fun hm ↦ hp ⟨hp1, hm⟩
      have hψ0 : ψ (p.1 * (p.2 : G)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hp2 ?_
        exact ⟨p.1⁻¹, Set.inv_mem_inv.mpr hp1, p.1 * (p.2 : G), hmem, by simp⟩
      simp [hψ0]
    · simp [image_eq_zero_of_notMem_tsupport hp1]
  have hF_cont : Continuous (fun p : G × H ↦ f p.1 * ψ (p.1 * (p.2 : G))) :=
    (hfc.comp continuous_fst).mul
      (ψ.continuous.comp (continuous_fst.mul (continuous_subtypeVal.comp continuous_snd)))
  have hF2_supp : HasCompactSupport (fun p : G × H ↦ f (p.1 * (p.2 : G)⁻¹) * ψ p.1) := by
    let M : Set H := ((↑) : H → G) ⁻¹' ((tsupport f)⁻¹ * tsupport ψ)
    have hMc : IsCompact M :=
      hH.isClosedEmbedding_subtypeVal.isCompact_preimage (hfs.inv.mul ψ.hasCompactSupport)
    refine HasCompactSupport.intro' (ψ.hasCompactSupport.prod hMc)
      ((isClosed_tsupport ψ).prod hMc.isClosed) fun p hp ↦ ?_
    by_cases hp1 : p.1 ∈ tsupport ψ
    · have hp2 : p.2 ∉ M := fun hm ↦ hp ⟨hp1, hm⟩
      have hf0 : f (p.1 * (p.2 : G)⁻¹) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hp2 ?_
        refine ⟨(p.1 * (p.2 : G)⁻¹)⁻¹, Set.inv_mem_inv.mpr hmem, p.1, hp1, ?_⟩
        change (p.1 * (p.2 : G)⁻¹)⁻¹ * p.1 = (p.2 : G)
        group
      simp [hf0]
    · simp [image_eq_zero_of_notMem_tsupport hp1]
  have hF2_cont : Continuous (fun p : G × H ↦ f (p.1 * (p.2 : G)⁻¹) * ψ p.1) :=
    (hfc.comp (continuous_fst.mul (continuous_subtypeVal.comp continuous_snd).inv)).mul
      (ψ.continuous.comp continuous_fst)
  have hcalc : ∫ g : G, f g ∂μG =
      ∫ g : G, ψ g * quotientIntegral μH f (g : G ⧸ H) ∂μG := by
    calc
      ∫ g : G, f g ∂μG
          = ∫ g : G, f g * quotientIntegral μH ψ (g : G ⧸ H) ∂μG := by
            congr 1 with g
            by_cases hg : g ∈ tsupport f
            · have hq1 : quotientIntegral μH ψ (g : G ⧸ H) = 1 := by
                rw [hψ_eq]
                exact hη_one ⟨g, hg, rfl⟩
              rw [hq1, mul_one]
            · simp [image_eq_zero_of_notMem_tsupport hg]
      _ = ∫ g : G, (∫ h : H, f g * ψ (g * (h : G)) ∂μH) ∂μG := by
            congr 1 with g
            rw [quotientIntegral_mk, integral_const_mul]
      _ = ∫ h : H, (∫ g : G, f g * ψ (g * (h : G)) ∂μG) ∂μH :=
            integral_integral_swap_of_hasCompactSupport hF_cont hF_supp
      _ = ∫ h : H, (∫ g : G, f (g * (h : G)⁻¹) * ψ g ∂μG) ∂μH := by
            congr 1 with h
            simpa [mul_assoc] using
              (integral_mul_right_eq_self (μ := μG)
                (fun g : G ↦ f g * ψ (g * (h : G))) (h : G)⁻¹).symm
      _ = ∫ g : G, (∫ h : H, f (g * (h : G)⁻¹) * ψ g ∂μH) ∂μG :=
            (integral_integral_swap_of_hasCompactSupport hF2_cont hF2_supp).symm
      _ = ∫ g : G, ψ g * (∫ h : H, f (g * (h : G)⁻¹) ∂μH) ∂μG := by
            congr 1 with g
            rw [integral_mul_const, mul_comm]
      _ = ∫ g : G, ψ g * quotientIntegral μH f (g : G ⧸ H) ∂μG := by
            congr 1 with g
            rw [quotientIntegral_mk]
            congr 1
            have hcont : Continuous (fun h : H ↦ f (g * (h : G))) :=
              hfc.comp (continuous_const.mul continuous_subtypeVal)
            have hsupp : HasCompactSupport (fun h : H ↦ f (g * (h : G))) :=
              hasCompactSupport_comp_mul_subtype hH hfs g
            exact integral_inv_eq_self_of_hasCompactSupport μH hcont hsupp
  rw [hcalc]
  exact integral_nonneg fun g ↦ mul_nonneg (hψ_ge g) (hnonneg (g : G ⧸ H))

/-- If a compactly supported continuous function `f : G → ℝ` has vanishing orbit average, then its
Haar integral on `G` is zero. -/
theorem integral_eq_zero_of_quotientIntegral_eq_zero (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] {f : G → ℝ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) (hzero : ∀ x : G ⧸ H, quotientIntegral μH f x = 0) :
    ∫ g : G, f g ∂μG = 0 := by
  have h1 : 0 ≤ ∫ g : G, f g ∂μG :=
    integral_nonneg_of_quotientIntegral_nonneg hH μG μH hfc hfs fun x ↦ (hzero x).ge
  have h2 : 0 ≤ ∫ g : G, (-f) g ∂μG := by
    refine integral_nonneg_of_quotientIntegral_nonneg hH μG μH hfc.neg hfs.neg fun x ↦ ?_
    have hneg : quotientIntegral μH (-f) x = -quotientIntegral μH f x := by
      simpa [quotientIntegral_def] using
        integral_neg (μ := μH) (fun h : H ↦ f (Quotient.out x * (h : G)))
    rw [hneg, hzero x, neg_zero]
  rw [Pi.neg_def, integral_neg] at h2
  linarith

/-- Two compactly supported continuous real functions on `G` with the same orbit average on `G ⧸ H`
have the same Haar integral on `G`. -/
theorem integral_eq_of_quotientIntegral_eq (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] {f₁ f₂ : G → ℝ}
    (hf₁c : Continuous f₁) (hf₁s : HasCompactSupport f₁)
    (hf₂c : Continuous f₂) (hf₂s : HasCompactSupport f₂)
    (heq : quotientIntegral μH f₁ = quotientIntegral μH f₂) :
    ∫ g : G, f₁ g ∂μG = ∫ g : G, f₂ g ∂μG := by
  have hsub : ∫ g : G, (f₁ - f₂) g ∂μG = 0 := by
    refine integral_eq_zero_of_quotientIntegral_eq_zero hH μG μH (hf₁c.sub hf₂c) (hf₁s.sub hf₂s)
      fun x ↦ ?_
    induction x using QuotientGroup.induction_on with
    | H g =>
      have hi₁ := integrable_comp_mul_subtype hH μH hf₁c hf₁s g
      have hi₂ := integrable_comp_mul_subtype hH μH hf₂c hf₂s g
      rw [quotientIntegral_mk]
      change ∫ h : H, (f₁ (g * (h : G)) - f₂ (g * (h : G))) ∂μH = 0
      rw [integral_sub hi₁ hi₂, ← quotientIntegral_mk, ← quotientIntegral_mk, heq, sub_self]
  have hi₁ := hf₁c.integrable_of_hasCompactSupport (μ := μG) hf₁s
  have hi₂ := hf₂c.integrable_of_hasCompactSupport (μ := μG) hf₂s
  have hdiff : ∫ g : G, f₁ g ∂μG - ∫ g : G, f₂ g ∂μG = 0 := by
    simpa [Pi.sub_apply, integral_sub hi₁ hi₂] using hsub
  linarith

end Positivity

/-! ### Weil's quotient Haar measure -/

section WeilFunctional

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}

/-- The positive linear functional on `C_c(G ⧸ H, ℝ)` descending integration against `μG` along
the orbit-averaging map `quotientIntegral μH`. -/
noncomputable def weilQuotientFunctional (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] :
    C_c(G ⧸ H, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun φ ↦ ∫ g : G, (exists_lift_quotientIntegral_eq hH μH φ).choose g ∂μG
      map_add' := fun φ₁ φ₂ ↦ by
        set f₁ := (exists_lift_quotientIntegral_eq hH μH φ₁).choose
        set f₂ := (exists_lift_quotientIntegral_eq hH μH φ₂).choose
        set f₁₂ := (exists_lift_quotientIntegral_eq hH μH (φ₁ + φ₂)).choose
        have hf₁ : quotientIntegral μH (⇑f₁) = ⇑φ₁ :=
          (exists_lift_quotientIntegral_eq hH μH φ₁).choose_spec.1
        have hf₂ : quotientIntegral μH (⇑f₂) = ⇑φ₂ :=
          (exists_lift_quotientIntegral_eq hH μH φ₂).choose_spec.1
        have hf₁₂ : quotientIntegral μH (⇑f₁₂) = ⇑(φ₁ + φ₂) :=
          (exists_lift_quotientIntegral_eq hH μH (φ₁ + φ₂)).choose_spec.1
        have hsum_q : quotientIntegral μH (⇑f₁ + ⇑f₂) = ⇑(φ₁ + φ₂) := by
          ext x
          induction x using QuotientGroup.induction_on with
          | H g =>
            rw [quotientIntegral_mk]
            have hi₁ : Integrable (fun h : H ↦ f₁ (g * (h : G))) μH :=
              integrable_comp_mul_subtype hH μH f₁.continuous f₁.hasCompactSupport g
            have hi₂ : Integrable (fun h : H ↦ f₂ (g * (h : G))) μH :=
              integrable_comp_mul_subtype hH μH f₂.continuous f₂.hasCompactSupport g
            change ∫ h : H, (f₁ (g * (h : G)) + f₂ (g * (h : G))) ∂μH = φ₁ g + φ₂ g
            rw [integral_add hi₁ hi₂, ← quotientIntegral_mk μH (⇑f₁),
              ← quotientIntegral_mk μH (⇑f₂), hf₁, hf₂]
        have heq := integral_eq_of_quotientIntegral_eq hH μG μH (f₁ := ⇑f₁₂) (f₂ := ⇑f₁ + ⇑f₂)
          f₁₂.continuous f₁₂.hasCompactSupport
          (f₁.continuous.add f₂.continuous) (f₁.hasCompactSupport.add f₂.hasCompactSupport)
          (hf₁₂.trans hsum_q.symm)
        rw [heq]
        exact integral_add f₁.integrable f₂.integrable
      map_smul' := fun c φ ↦ by
        set f := (exists_lift_quotientIntegral_eq hH μH φ).choose
        set fc := (exists_lift_quotientIntegral_eq hH μH (c • φ)).choose
        have hf : quotientIntegral μH (⇑f) = ⇑φ :=
          (exists_lift_quotientIntegral_eq hH μH φ).choose_spec.1
        have hfc : quotientIntegral μH (⇑fc) = ⇑(c • φ) :=
          (exists_lift_quotientIntegral_eq hH μH (c • φ)).choose_spec.1
        have hsmul_q : quotientIntegral μH (c • ⇑f) = ⇑(c • φ) := by
          ext x
          rw [quotientIntegral_smul, hf]
          rfl
        have heq := integral_eq_of_quotientIntegral_eq hH μG μH (f₁ := ⇑fc) (f₂ := c • ⇑f)
          fc.continuous fc.hasCompactSupport
          (continuous_const.smul f.continuous) f.hasCompactSupport.smul_left
          (hfc.trans hsmul_q.symm)
        rw [heq]
        simpa [RingHom.id_apply] using integral_smul (μ := μG) c (⇑f) }
    fun φ hφ ↦ by
      have hspec := (exists_lift_quotientIntegral_eq hH μH φ).choose_spec
      exact integral_nonneg (hspec.2 fun x ↦ hφ x)

lemma weilQuotientFunctional_def (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μH.IsHaarMeasure] (φ : C_c(G ⧸ H, ℝ)) :
    weilQuotientFunctional hH μG μH φ =
      ∫ g : G, (exists_lift_quotientIntegral_eq hH μH φ).choose g ∂μG :=
  rfl

@[simp, grind =]
lemma weilQuotientFunctional_quotientIntegralCc (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] (f : C_c(G, ℝ)) :
    weilQuotientFunctional hH μG μH (quotientIntegralCc hH μH f) = ∫ g : G, f g ∂μG := by
  rw [weilQuotientFunctional_def]
  let f₀ := (exists_lift_quotientIntegral_eq hH μH (quotientIntegralCc hH μH f)).choose
  have hf₀ : quotientIntegral μH (⇑f₀) = quotientIntegral μH (⇑f) :=
    (exists_lift_quotientIntegral_eq hH μH (quotientIntegralCc hH μH f)).choose_spec.1
  exact integral_eq_of_quotientIntegral_eq hH μG μH (f₁ := ⇑f₀) (f₂ := ⇑f)
    f₀.continuous f₀.hasCompactSupport f.continuous f.hasCompactSupport hf₀

end WeilFunctional

section WeilMeasure

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

/-- The canonical regular Haar measure on `G ⧸ H` associated to Haar measures `μG` on `G` and `μH`
on a closed subgroup `H ≤ G`, constructed via Riesz–Markov–Kakutani from `weilQuotientFunctional`.
-/
noncomputable def weilQuotientMeasure (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] : Measure (G ⧸ H) :=
  let : IsClosed (H : Set G) := hH
  RealRMK.rieszMeasure (weilQuotientFunctional hH μG μH)

lemma weilQuotientMeasure_def (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μH.IsHaarMeasure] :
    weilQuotientMeasure hH μG μH =
      let : IsClosed (H : Set G) := hH
      RealRMK.rieszMeasure (weilQuotientFunctional hH μG μH) :=
  rfl

/-- The Weil quotient measure is a regular Borel measure on `G ⧸ H`. -/
theorem weilQuotientMeasure_regular (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μH.IsHaarMeasure] :
    (weilQuotientMeasure hH μG μH).Regular := by
  have : IsClosed (H : Set G) := hH
  rw [weilQuotientMeasure_def]
  exact RealRMK.regular_rieszMeasure (weilQuotientFunctional hH μG μH)

/-- **Weil's quotient integral formula on `C_c(G, ℝ)`**: for every compactly supported continuous
function `f : G → ℝ`, integrating `quotientIntegral μH f` against `weilQuotientMeasure` yields
`∫ g, f g ∂μG`. -/
theorem integral_quotientIntegral_eq_of_hasCompactSupport (hH : IsClosed (H : Set G))
    (μG : Measure G) (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] {f : G → ℝ}
    (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ∫ x : G ⧸ H, quotientIntegral μH f x ∂(weilQuotientMeasure hH μG μH) =
      ∫ g : G, f g ∂μG := by
  have : IsClosed (H : Set G) := hH
  let fCc : C_c(G, ℝ) := ⟨⟨f, hfc⟩, hfs⟩
  have h1 := RealRMK.integral_rieszMeasure (weilQuotientFunctional hH μG μH)
    (quotientIntegralCc hH μH fCc)
  simpa [weilQuotientMeasure_def, fCc] using h1

/-- **Weil's quotient integral formula on `C_c(G, ℂ)`**: for every compactly supported continuous
function `f : G → ℂ`, integrating `quotientIntegral μH f` against `weilQuotientMeasure` yields
`∫ g, f g ∂μG`. -/
theorem integral_quotientIntegral_eq_of_hasCompactSupport_complex (hH : IsClosed (H : Set G))
    (μG : Measure G) (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] {f : G → ℂ}
    (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ∫ x : G ⧸ H, quotientIntegral μH f x ∂(weilQuotientMeasure hH μG μH) =
      ∫ g : G, f g ∂μG := by
  have : (weilQuotientMeasure hH μG μH).Regular := weilQuotientMeasure_regular hH μG μH
  have hq_cont : Continuous (quotientIntegral μH f) :=
    continuous_quotientIntegral_of_hasCompactSupport hH μH hfc hfs
  have hq_supp : HasCompactSupport (quotientIntegral μH f) :=
    hasCompactSupport_quotientIntegral hH μH hfs
  have hq_int : Integrable (quotientIntegral μH f) (weilQuotientMeasure hH μG μH) :=
    hq_cont.integrable_of_hasCompactSupport hq_supp
  have hf_int : Integrable f μG := hfc.integrable_of_hasCompactSupport hfs
  have hre_cont : Continuous (fun g : G ↦ (f g).re) := Complex.continuous_re.comp hfc
  have him_cont : Continuous (fun g : G ↦ (f g).im) := Complex.continuous_im.comp hfc
  have hre_supp : HasCompactSupport (fun g : G ↦ (f g).re) :=
    hfs.comp_left Complex.zero_re
  have him_supp : HasCompactSupport (fun g : G ↦ (f g).im) :=
    hfs.comp_left Complex.zero_im
  have hq_re : ∀ x : G ⧸ H, (quotientIntegral μH f x).re =
      quotientIntegral μH (fun g : G ↦ (f g).re) x := fun x ↦
    quotientIntegral_re μH (integrable_comp_mul_subtype hH μH hfc hfs (Quotient.out x))
  have hq_im : ∀ x : G ⧸ H, (quotientIntegral μH f x).im =
      quotientIntegral μH (fun g : G ↦ (f g).im) x := fun x ↦
    quotientIntegral_im μH (integrable_comp_mul_subtype hH μH hfc hfs (Quotient.out x))
  apply Complex.ext
  · have h1 := (integral_re hq_int).symm
    have h2 := (integral_re hf_int).symm
    simp only [RCLike.re_to_complex] at h1 h2
    rw [h1, h2]
    simp_rw [hq_re]
    exact integral_quotientIntegral_eq_of_hasCompactSupport hH μG μH hre_cont hre_supp
  · have h1 := (integral_im hq_int).symm
    have h2 := (integral_im hf_int).symm
    simp only [RCLike.im_to_complex] at h1 h2
    rw [h1, h2]
    simp_rw [hq_im]
    exact integral_quotientIntegral_eq_of_hasCompactSupport hH μG μH him_cont him_supp

/-- The Weil quotient measure on `G ⧸ H` is left translation-invariant. -/
theorem weilQuotientMeasure_isMulLeftInvariant (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] :
    (weilQuotientMeasure hH μG μH).IsMulLeftInvariant := by
  have : IsClosed (H : Set G) := hH
  have : (weilQuotientMeasure hH μG μH).Regular := weilQuotientMeasure_regular hH μG μH
  refine ⟨fun x ↦ ?_⟩
  induction x using QuotientGroup.induction_on with
  | H a =>
    have : (Measure.map ((a : G ⧸ H) * ·) (weilQuotientMeasure hH μG μH)).Regular :=
      Measure.Regular.map (μ := weilQuotientMeasure hH μG μH) (Homeomorph.mulLeft (a : G ⧸ H))
    refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
    obtain ⟨f, hf_eq, -⟩ := exists_lift_quotientIntegral_eq hH μH φ
    have htrans_cont : Continuous (fun g : G ↦ f (a * g)) :=
      f.continuous.comp (continuous_const.mul continuous_id)
    have htrans_supp : HasCompactSupport (fun g : G ↦ f (a * g)) :=
      f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft a)
    calc
      ∫ y : G ⧸ H, φ y ∂(Measure.map ((a : G ⧸ H) * ·) (weilQuotientMeasure hH μG μH))
          = ∫ y : G ⧸ H, φ ((a : G ⧸ H) * y) ∂(weilQuotientMeasure hH μG μH) :=
            integral_map (continuous_const.mul continuous_id).measurable.aemeasurable
              φ.continuous.aestronglyMeasurable
      _ = ∫ y : G ⧸ H, quotientIntegral μH (fun g : G ↦ f (a * g)) y
            ∂(weilQuotientMeasure hH μG μH) := by
            congr 1 with y
            rw [quotientIntegral_translate, hf_eq]
      _ = ∫ g : G, f (a * g) ∂μG :=
            integral_quotientIntegral_eq_of_hasCompactSupport hH μG μH htrans_cont htrans_supp
      _ = ∫ g : G, f g ∂μG := integral_mul_left_eq_self (⇑f) a
      _ = ∫ y : G ⧸ H, quotientIntegral μH (⇑f) y ∂(weilQuotientMeasure hH μG μH) :=
            (integral_quotientIntegral_eq_of_hasCompactSupport hH μG μH (f := ⇑f)
              f.continuous f.hasCompactSupport).symm
      _ = ∫ y : G ⧸ H, φ y ∂(weilQuotientMeasure hH μG μH) := by rw [hf_eq]

/-- The Weil quotient measure on `G ⧸ H` assigns positive measure to every nonempty open set. -/
theorem weilQuotientMeasure_isOpenPosMeasure (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] :
    (weilQuotientMeasure hH μG μH).IsOpenPosMeasure := by
  have : IsClosed (H : Set G) := hH
  have : (weilQuotientMeasure hH μG μH).Regular := weilQuotientMeasure_regular hH μG μH
  refine ⟨fun U hU hUne ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨φ, hφ_one, hφ_zero, hφ_supp, hφ_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton hU.isClosed_compl
      (Set.disjoint_singleton_left.mpr (Set.notMem_compl_iff.mpr hx₀))
  obtain ⟨f, hf_eq, hf_nonneg⟩ := exists_lift_quotientIntegral_eq hH μH ⟨φ, hφ_supp⟩
  have hf_ge : ∀ g : G, 0 ≤ f g := hf_nonneg fun x ↦ (hφ_Icc x).1
  have hfx₀ : quotientIntegral μH (⇑f) x₀ = 1 := by
    rw [hf_eq]
    exact hφ_one (Set.mem_singleton x₀)
  have hf_exists_ne : ∃ g₀ : G, f g₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hf0 : (⇑f : G → ℝ) = 0 := funext hall
    rw [hf0, quotientIntegral_zero] at hfx₀
    exact zero_ne_one hfx₀
  obtain ⟨g₀, hg₀⟩ := hf_exists_ne
  have hint_pos : 0 < ∫ g : G, f g ∂μG :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero f.hasCompactSupport hf_ge hg₀
  intro hUzero
  have hφ_le : ∀ x : G ⧸ H, φ x ≤ U.indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ U
    · simp [hx, (hφ_Icc x).2]
    · simp [hx, hφ_zero hx]
  have hφ_int : Integrable φ (weilQuotientMeasure hH μG μH) :=
    φ.continuous.integrable_of_hasCompactSupport hφ_supp
  have hU_int : Integrable (U.indicator (fun _ ↦ (1 : ℝ))) (weilQuotientMeasure hH μG μH) :=
    (integrableOn_const (by simp [hUzero])).integrable_indicator hU.measurableSet
  have h0 : ∫ x : G ⧸ H, φ x ∂(weilQuotientMeasure hH μG μH) ≤ 0 := by
    calc
      ∫ x : G ⧸ H, φ x ∂(weilQuotientMeasure hH μG μH)
          ≤ ∫ x : G ⧸ H, U.indicator (fun _ ↦ (1 : ℝ)) x ∂(weilQuotientMeasure hH μG μH) :=
            integral_mono hφ_int hU_int hφ_le
      _ = (weilQuotientMeasure hH μG μH).real U := integral_indicator_one hU.measurableSet
      _ = 0 := by simp [measureReal_def, hUzero]
  have heq_int : ∫ x : G ⧸ H, φ x ∂(weilQuotientMeasure hH μG μH) = ∫ g : G, f g ∂μG := by
    have hfun : (⇑φ : G ⧸ H → ℝ) = quotientIntegral μH (⇑f) := hf_eq.symm
    rw [hfun]
    exact integral_quotientIntegral_eq_of_hasCompactSupport hH μG μH (f := ⇑f)
      f.continuous f.hasCompactSupport
  linarith

/-- The Weil quotient measure on `G ⧸ H` is a Haar measure. -/
theorem weilQuotientMeasure_isHaarMeasure (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] :
    (weilQuotientMeasure hH μG μH).IsHaarMeasure :=
  have : (weilQuotientMeasure hH μG μH).Regular := weilQuotientMeasure_regular hH μG μH
  { toIsFiniteMeasureOnCompacts := inferInstance
    toIsMulLeftInvariant := weilQuotientMeasure_isMulLeftInvariant hH μG μH
    toIsOpenPosMeasure := weilQuotientMeasure_isOpenPosMeasure hH μG μH }

/-- Uniqueness of the Weil quotient measure among regular measures satisfying Weil's formula on
`C_c(G, ℝ)`. -/
theorem weilQuotientMeasure_unique (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μH.IsHaarMeasure] (ν : Measure (G ⧸ H)) [ν.Regular]
    (hν : ∀ f : G → ℝ, Continuous f → HasCompactSupport f →
      ∫ x : G ⧸ H, quotientIntegral μH f x ∂ν = ∫ g : G, f g ∂μG) :
    ν = weilQuotientMeasure hH μG μH := by
  have : IsClosed (H : Set G) := hH
  have : (weilQuotientMeasure hH μG μH).Regular := weilQuotientMeasure_regular hH μG μH
  refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
  obtain ⟨f, hf_eq, -⟩ := exists_lift_quotientIntegral_eq hH μH φ
  rw [← hf_eq, hν (⇑f) f.continuous f.hasCompactSupport,
    integral_quotientIntegral_eq_of_hasCompactSupport hH μG μH (f := ⇑f)
      f.continuous f.hasCompactSupport]

/-- Uniqueness of the Weil quotient measure among regular measures satisfying Weil's formula on
`C_c(G, ℂ)`. -/
theorem weilQuotientMeasure_unique_complex (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] (ν : Measure (G ⧸ H)) [ν.Regular]
    (hν : ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
      ∫ x : G ⧸ H, quotientIntegral μH f x ∂ν = ∫ g : G, f g ∂μG) :
    ν = weilQuotientMeasure hH μG μH := by
  refine weilQuotientMeasure_unique hH μG μH ν fun f hfc hfs ↦ ?_
  have hcomp := hν (fun g : G ↦ (f g : ℂ)) (Complex.continuous_ofReal.comp hfc)
    (hfs.comp_left Complex.ofReal_zero)
  have hq_ofReal : ∀ x : G ⧸ H,
      quotientIntegral μH (fun g : G ↦ (f g : ℂ)) x = ((quotientIntegral μH f x : ℝ) : ℂ) := by
    intro x
    simpa [quotientIntegral_def] using
      integral_complex_ofReal (μ := μH) (f := fun h : H ↦ f (Quotient.out x * (h : G)))
  simp_rw [hq_ofReal, integral_complex_ofReal] at hcomp
  exact Complex.ofReal_injective hcomp

/-- **Existence and uniqueness of the Weil quotient Haar measure**: there is a unique regular
measure `ν` on `G ⧸ H` satisfying Weil's quotient integral formula for all `f ∈ C_c(G, ℂ)`, and
this measure is a Haar measure on `G ⧸ H`. -/
theorem existsUnique_weilQuotientMeasure (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] :
    ∃! ν : Measure (G ⧸ H),
      ν.Regular ∧
      ν.IsHaarMeasure ∧
      ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
        ∫ x : G ⧸ H, quotientIntegral μH f x ∂ν = ∫ g : G, f g ∂μG := by
  refine ⟨weilQuotientMeasure hH μG μH,
    ⟨weilQuotientMeasure_regular hH μG μH,
      weilQuotientMeasure_isHaarMeasure hH μG μH,
      fun f hfc hfs ↦
        integral_quotientIntegral_eq_of_hasCompactSupport_complex hH μG μH hfc hfs⟩,
    fun ν ⟨hreg, _, hweil⟩ ↦ ?_⟩
  have : ν.Regular := hreg
  exact weilQuotientMeasure_unique_complex hH μG μH ν hweil

/-- Scaling `μG` by a positive real scalar `c : ℝ≥0` scales `weilQuotientMeasure` by `c`. -/
theorem weilQuotientMeasure_smul_left (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] {c : ℝ≥0} (hc : c ≠ 0) :
    have : (c • μG).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul μG hc
    weilQuotientMeasure hH (c • μG) μH = c • weilQuotientMeasure hH μG μH := by
  have : (c • μG).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul μG hc
  have : (weilQuotientMeasure hH μG μH).Regular := weilQuotientMeasure_regular hH μG μH
  refine (weilQuotientMeasure_unique hH (c • μG) μH (c • weilQuotientMeasure hH μG μH) ?_).symm
  intro f hfc hfs
  rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_quotientIntegral_eq_of_hasCompactSupport hH μG μH hfc hfs]

/-- Scaling `μH` by a positive real scalar `c : ℝ≥0` scales `weilQuotientMeasure` by `c⁻¹`. -/
theorem weilQuotientMeasure_smul_right (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] {c : ℝ≥0} (hc : c ≠ 0) :
    have : (c • μH).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul μH hc
    weilQuotientMeasure hH μG (c • μH) = c⁻¹ • weilQuotientMeasure hH μG μH := by
  have : (c • μH).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul μH hc
  have : (weilQuotientMeasure hH μG μH).Regular := weilQuotientMeasure_regular hH μG μH
  refine (weilQuotientMeasure_unique hH μG (c • μH) (c⁻¹ • weilQuotientMeasure hH μG μH) ?_).symm
  intro f hfc hfs
  have hq : ∀ x : G ⧸ H,
      quotientIntegral (c • μH) f x = (c : ℝ) * quotientIntegral μH f x := by
    intro x
    rw [quotientIntegral_def, quotientIntegral_def, integral_smul_nnreal_measure,
      NNReal.smul_def, smul_eq_mul]
  simp_rw [hq]
  rw [integral_smul_nnreal_measure, integral_const_mul, NNReal.smul_def, smul_eq_mul,
    ← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hc), one_mul]
  exact integral_quotientIntegral_eq_of_hasCompactSupport hH μG μH hfc hfs

end WeilMeasure

end

end MeasureTheory
