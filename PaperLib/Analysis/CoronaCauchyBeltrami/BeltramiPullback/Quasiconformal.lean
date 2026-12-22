module

public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization

/-!
# Analytic Quasiconformal Homeomorphisms and Quasiregular Mappings

This module develops planar absolute continuity on lines (`Complex.IsACLOn`) on closed
axis-parallel rectangles (`Complex.closedComplexRect`), together with analytic Sobolev
($W^{1,2}_{\mathrm{loc}}$ / ACL) `K`-quasiconformal homeomorphisms and `K`-quasiregular mappings
on subsets of `ℂ`.

## Main declarations

- `Complex.closedComplexRect`, `Complex.IsACLOn`, `Complex.isACLOn_of_contDiffOn`,
  `Complex.isACLOn_comp_add_right`, `Complex.isACLOn_comp_left_contDiffOn`,
  `Complex.not_isACLOn_univ_step`: closed axis-parallel planar rectangles, absolute continuity on
  horizontal and vertical line slices, smooth and affine-shift permanence, left composition with
  $C^1$ maps, and a `[Nontrivial]` non-ACL step-function witness.
- `Complex.IsQuasiconformalHomeomorphOn`, `Complex.IsQuasiconformalHomeomorph`,
  `Complex.IsKQuasiregularOn`: analytic Sobolev ($W^{1,2}_{\mathrm{loc}}$ / ACL) `K`-quasiconformal
  homeomorphisms between planar subsets, global quasiconformal homeomorphisms of `ℂ`, and planar
  `K`-quasiregular mappings, together with positive and negative witnesses.

## References

* Sahsene Altinkaya, Masayo Fujimura, Matti Vuorinen, *Hilbert metric and quasiconformal
  mappings*, arXiv:2502.18109 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Set Filter MeasureTheory
open scoped ComplexConjugate

section QuasiconformalAndQuasiregular

/-- Closed axis-parallel planar rectangle `[a₁, b₁] ×_i [a₂, b₂] = {z ∈ ℂ | z.re ∈ [a₁, b₁] ∧
z.im ∈ [a₂, b₂]}`. -/
def closedComplexRect (a₁ b₁ a₂ b₂ : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Icc a₁ b₁ ∧ z.im ∈ Icc a₂ b₂}

/-- Explicit set-builder formula for `Complex.closedComplexRect`. -/
lemma closedComplexRect_def (a₁ b₁ a₂ b₂ : ℝ) :
    closedComplexRect a₁ b₁ a₂ b₂ = {z : ℂ | z.re ∈ Icc a₁ b₁ ∧ z.im ∈ Icc a₂ b₂} := rfl

/-- Membership characterization for `Complex.closedComplexRect`. -/
@[simp, grind =]
lemma mem_closedComplexRect_iff {a₁ b₁ a₂ b₂ : ℝ} {z : ℂ} :
    z ∈ closedComplexRect a₁ b₁ a₂ b₂ ↔ z.re ∈ Icc a₁ b₁ ∧ z.im ∈ Icc a₂ b₂ := Iff.rfl

/-- Every closed axis-parallel planar rectangle `closedComplexRect a₁ b₁ a₂ b₂` is compact. -/
theorem isCompact_closedComplexRect (a₁ b₁ a₂ b₂ : ℝ) :
    IsCompact (closedComplexRect a₁ b₁ a₂ b₂) := by
  have heq : closedComplexRect a₁ b₁ a₂ b₂ =
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
    ext z
    refine ⟨fun hz ↦ ⟨(z.re, z.im), hz, re_add_im z⟩, ?_⟩
    rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨by simpa using hx, by simpa using hy⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image
    ((continuous_ofReal.comp continuous_fst).add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const))

/-- Absolute continuity on lines (`IsACLOn Ω f`) on a planar set `Ω ⊆ ℂ`: for every closed
axis-parallel rectangle `[a₁, b₁] ×_i [a₂, b₂] ⊆ Ω` with `a₁ ≤ b₁` and `a₂ ≤ b₂`,
`x ↦ f(x + i y)` is absolutely continuous on `[a₁, b₁]` for `ℒ¹`-almost every `y ∈ [a₂, b₂]`, and
`y ↦ f(x + i y)` is absolutely continuous on `[a₂, b₂]` for `ℒ¹`-almost every `x ∈ [a₁, b₁]`. -/
def IsACLOn (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ → closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω →
    (∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a₁ b₁) ∧
    (∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
      AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a₂ b₂)

/-- Explicit propositional formula for `Complex.IsACLOn`. -/
lemma isACLOn_def (Ω : Set ℂ) (f : ℂ → ℂ) :
    IsACLOn Ω f =
      (∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ → closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω →
        (∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
          AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a₁ b₁) ∧
        (∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
          AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a₂ b₂)) := rfl

/-- Definitional characterization of `Complex.IsACLOn`. -/
@[grind =]
lemma isACLOn_iff {Ω : Set ℂ} {f : ℂ → ℂ} :
    IsACLOn Ω f ↔
      ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ → closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω →
        (∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
          AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a₁ b₁) ∧
        (∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
          AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a₂ b₂) := Iff.rfl

/-- Domain monotonicity of `IsACLOn`. -/
theorem IsACLOn.mono {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ} (h : IsACLOn Ω₂ f) (hsub : Ω₁ ⊆ Ω₂) :
    IsACLOn Ω₁ f :=
  fun a₁ b₁ a₂ b₂ h1 h2 hrect ↦ h a₁ b₁ a₂ b₂ h1 h2 (hrect.trans hsub)

/-- Congruence of `IsACLOn` under `Set.EqOn` on `Ω`. -/
theorem IsACLOn.congr {Ω : Set ℂ} {f g : ℂ → ℂ} (hf : IsACLOn Ω f) (hfg : Set.EqOn f g Ω) :
    IsACLOn Ω g := by
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  obtain ⟨hx, hy⟩ := hf a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  refine ⟨?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Icc] at hx ⊢
    filter_upwards [hx] with y hy_ac hy_mem
    refine (hy_ac hy_mem).congr fun x hx_mem ↦ hfg (hrect ?_)
    rw [uIcc_of_le ha₁] at hx_mem
    exact ⟨by simpa using hx_mem, by simpa using hy_mem⟩
  · rw [ae_restrict_iff' measurableSet_Icc] at hy ⊢
    filter_upwards [hy] with x hx_ac hx_mem
    refine (hx_ac hx_mem).congr fun y hy_mem ↦ hfg (hrect ?_)
    rw [uIcc_of_le ha₂] at hy_mem
    exact ⟨by simpa using hx_mem, by simpa using hy_mem⟩

/-- Subtracting a constant preserves `IsACLOn`. -/
theorem IsACLOn.sub_const {Ω : Set ℂ} {f : ℂ → ℂ} (hf : IsACLOn Ω f) (c : ℂ) :
    IsACLOn Ω (fun z ↦ f z - c) := by
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  obtain ⟨hx, hy⟩ := hf a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  have hac_c : ∀ p q : ℝ, AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) p q := fun p q ↦
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  exact ⟨by filter_upwards [hx] with y hy_ac using hy_ac.sub (hac_c a₁ b₁),
    by filter_upwards [hy] with x hx_ac using hx_ac.sub (hac_c a₂ b₂)⟩

/-- Every real `C^1` map on `Ω ⊆ ℂ` satisfies `IsACLOn Ω f`. -/
theorem isACLOn_of_contDiffOn {Ω : Set ℂ} {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f Ω) :
    IsACLOn Ω f := by
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  have hslice_x : ∀ y ∈ Icc a₂ b₂,
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a₁ b₁ := by
    intro y hy
    let γ : ℝ → ℂ := fun x ↦ (x : ℂ) + (y : ℂ) * I
    have hγ : ContDiff ℝ 1 γ := (ofRealCLM.contDiff).add contDiff_const
    have hmaps : MapsTo γ (uIcc a₁ b₁) Ω := by
      rw [uIcc_of_le ha₁]
      exact fun x hx ↦ hrect ⟨by simpa [γ] using hx, by simpa [γ] using hy⟩
    exact ((hf.mono hmaps.image_subset).comp hγ.contDiffOn
      (mapsTo_image γ _)).absolutelyContinuousOnInterval
  have hslice_y : ∀ x ∈ Icc a₁ b₁,
      AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a₂ b₂ := by
    intro x hx
    let γ : ℝ → ℂ := fun y ↦ (x : ℂ) + (y : ℂ) * I
    have hγ : ContDiff ℝ 1 γ := contDiff_const.add ((ofRealCLM.contDiff).mul contDiff_const)
    have hmaps : MapsTo γ (uIcc a₂ b₂) Ω := by
      rw [uIcc_of_le ha₂]
      exact fun y hy ↦ hrect ⟨by simpa [γ] using hx, by simpa [γ] using hy⟩
    exact ((hf.mono hmaps.image_subset).comp hγ.contDiffOn
      (mapsTo_image γ _)).absolutelyContinuousOnInterval
  exact ⟨(ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hslice_x),
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hslice_y)⟩

/-- Pre-composing with planar translation `z ↦ z + c` preserves `IsACLOn`. -/
theorem isACLOn_comp_add_right {Ω : Set ℂ} {f : ℂ → ℂ} (hf : IsACLOn Ω f) (c : ℂ) :
    IsACLOn ((fun z ↦ z + c) ⁻¹' Ω) (fun z ↦ f (z + c)) := by
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  have hrect' : closedComplexRect (a₁ + c.re) (b₁ + c.re) (a₂ + c.im) (b₂ + c.im) ⊆ Ω := by
    intro w hw
    have hmem : w - c ∈ closedComplexRect a₁ b₁ a₂ b₂ := by
      obtain ⟨hre, him⟩ := hw
      simp only [mem_closedComplexRect_iff, sub_re, sub_im, mem_Icc] at hre him ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    simpa [sub_add_cancel] using hrect hmem
  obtain ⟨hx, hy⟩ := hf (a₁ + c.re) (b₁ + c.re) (a₂ + c.im) (b₂ + c.im)
    (by linarith) (by linarith) hrect'
  have hmp_y : MeasurePreserving (fun y : ℝ ↦ y + c.im) (volume.restrict (Icc a₂ b₂))
      (volume.restrict (Icc (a₂ + c.im) (b₂ + c.im))) := by
    have hpre : (fun y : ℝ ↦ y + c.im) '' Icc a₂ b₂ = Icc (a₂ + c.im) (b₂ + c.im) := by
      ext u; simp only [mem_image, mem_Icc]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨by linarith, by linarith⟩,
        fun hu ↦ ⟨u - c.im, ⟨by linarith, by linarith⟩, sub_add_cancel u c.im⟩⟩
    rw [← hpre]
    exact (measurePreserving_add_right volume c.im).restrict_image_emb
      (Homeomorph.addRight c.im).measurableEmbedding (Icc a₂ b₂)
  have hmp_x : MeasurePreserving (fun x : ℝ ↦ x + c.re) (volume.restrict (Icc a₁ b₁))
      (volume.restrict (Icc (a₁ + c.re) (b₁ + c.re))) := by
    have hpre : (fun x : ℝ ↦ x + c.re) '' Icc a₁ b₁ = Icc (a₁ + c.re) (b₁ + c.re) := by
      ext u; simp only [mem_image, mem_Icc]
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨by linarith, by linarith⟩,
        fun hu ↦ ⟨u - c.re, ⟨by linarith, by linarith⟩, sub_add_cancel u c.re⟩⟩
    rw [← hpre]
    exact (measurePreserving_add_right volume c.re).restrict_image_emb
      (Homeomorph.addRight c.re).measurableEmbedding (Icc a₁ b₁)
  refine ⟨?_, ?_⟩
  · filter_upwards [hmp_y.quasiMeasurePreserving.ae hx] with y hy_ac
    have heq : (fun x : ℝ ↦ f (((x : ℂ) + (y : ℂ) * I) + c)) =
        fun x : ℝ ↦ f (((1 * x + c.re : ℝ) : ℂ) + ((y + c.im : ℝ) : ℂ) * I) := by
      ext x; congr 1; apply Complex.ext <;> simp
    rw [heq]
    exact AbsolutelyContinuousOnInterval.comp_mul_add (by simpa only [one_mul] using hy_ac :
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + ((y + c.im : ℝ) : ℂ) * I))
        (1 * a₁ + c.re) (1 * b₁ + c.re))
  · filter_upwards [hmp_x.quasiMeasurePreserving.ae hy] with x hx_ac
    have heq : (fun y : ℝ ↦ f (((x : ℂ) + (y : ℂ) * I) + c)) =
        fun y : ℝ ↦ f (((x + c.re : ℝ) : ℂ) + ((1 * y + c.im : ℝ) : ℂ) * I) := by
      ext y; congr 1; apply Complex.ext <;> simp
    rw [heq]
    exact AbsolutelyContinuousOnInterval.comp_mul_add (by simpa only [one_mul] using hx_ac :
      AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f (((x + c.re : ℝ) : ℂ) + (y : ℂ) * I))
        (1 * a₂ + c.im) (1 * b₂ + c.im))

/-- Post-composing a continuous `IsACLOn` map `f : Ω → Ω'` with a real `C^1` map `g` on an open set
`Ω'` preserves `IsACLOn`. -/
theorem isACLOn_comp_left_contDiffOn {Ω Ω' : Set ℂ} {f g : ℂ → ℂ}
    (hf_acl : IsACLOn Ω f) (hf_cont : ContinuousOn f Ω) (hmaps : MapsTo f Ω Ω')
    (hg : ContDiffOn ℝ 1 g Ω') (hΩ' : IsOpen Ω') :
    IsACLOn Ω (g ∘ f) := by
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  let R := closedComplexRect a₁ b₁ a₂ b₂
  have hK_compact : IsCompact (f '' R) :=
    (isCompact_closedComplexRect a₁ b₁ a₂ b₂).image_of_continuousOn (hf_cont.mono hrect)
  have hK_sub : f '' R ⊆ Ω' := image_subset_iff.mpr (hrect.trans hmaps)
  have hloc : LocallyLipschitzOn (f '' R) g := fun w hw ↦ by
    obtain ⟨L, t, ht, hlip⟩ := (hg.contDiffAt (hΩ'.mem_nhds (hK_sub hw))).exists_lipschitzOnWith
    exact ⟨L, t, nhdsWithin_le_nhds ht, hlip⟩
  obtain ⟨L, hLip⟩ := hloc.exists_lipschitzOnWith_of_compact hK_compact
  obtain ⟨hx, hy⟩ := hf_acl a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  refine ⟨?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Icc] at hx ⊢
    filter_upwards [hx] with y hy_ac hy_mem
    refine hLip.comp_absolutelyContinuousOnInterval ?_ (hy_ac hy_mem)
    rw [uIcc_of_le ha₁]
    exact fun x hx_mem ↦
      ⟨(x : ℂ) + (y : ℂ) * I, ⟨by simpa using hx_mem, by simpa using hy_mem⟩, rfl⟩
  · rw [ae_restrict_iff' measurableSet_Icc] at hy ⊢
    filter_upwards [hy] with x hx_ac hx_mem
    refine hLip.comp_absolutelyContinuousOnInterval ?_ (hx_ac hx_mem)
    rw [uIcc_of_le ha₂]
    exact fun y hy_mem ↦
      ⟨(x : ℂ) + (y : ℂ) * I, ⟨by simpa using hx_mem, by simpa using hy_mem⟩, rfl⟩

/-- Negative `[Nontrivial]` witness: the discontinuous real-axis step function on `ℂ` is a.e.
differentiable with zero derivative off `{z | z.re = 0}`, yet fails `IsACLOn Set.univ`. -/
theorem not_isACLOn_univ_step :
    ¬ IsACLOn Set.univ (fun z : ℂ ↦ if z.re ≤ 0 then 0 else 1) := by
  intro hacl
  obtain ⟨hx, _⟩ := hacl (-1) 1 0 1 (by norm_num) (by norm_num) (subset_univ _)
  have hfalse : ∀ᵐ _ : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), False := by
    filter_upwards [hx] with y hy
    have hc : ContinuousOn (fun x : ℝ ↦ if x ≤ 0 then (0 : ℂ) else 1) (Icc (-1) 1) := by
      simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hy.continuousOn
    have hpre := isPreconnected_Icc.image (fun x : ℝ ↦ ((if x ≤ 0 then (0 : ℂ) else 1).re))
      (continuous_re.comp_continuousOn hc)
    have h0 : (0 : ℝ) ∈ (fun x : ℝ ↦ ((if x ≤ 0 then (0 : ℂ) else 1).re)) '' Icc (-1) 1 :=
      ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
    have h1 : (1 : ℝ) ∈ (fun x : ℝ ↦ ((if x ≤ 0 then (0 : ℂ) else 1).re)) '' Icc (-1) 1 :=
      ⟨1, ⟨by norm_num, le_rfl⟩, by norm_num⟩
    have hmem_half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rcases hpre.Icc_subset h0 h1 hmem_half with ⟨x, _, hx_half⟩
    by_cases hle : x ≤ 0 <;> simp only [hle, ↓reduceIte, zero_re, one_re] at hx_half <;>
      norm_num at hx_half
  have hvol : volume.restrict (Icc (0 : ℝ) 1) Set.univ = 0 :=
    measure_mono_null (subset_univ _) (by simpa using ae_iff.mp hfalse)
  rw [Measure.restrict_apply_univ, Real.volume_Icc] at hvol
  norm_num at hvol

/-- A map `f : ℂ → ℂ` is an *analytic `K`-quasiconformal homeomorphism from `Ω` onto `Ω'`* if
`1 ≤ K`, `f` restricts to a homeomorphism `Ω ≃ₜ Ω'`, `f` is absolutely continuous on lines on `Ω`
(`IsACLOn Ω f`), `‖Df‖^2` is locally integrable on `Ω` (so `f ∈ W^{1,2}_loc(Ω)`), `f` is
`ℝ`-differentiable a.e. on `Ω`, `J_f(z) > 0` a.e. on `Ω`, and
`‖∂_{\bar z} f(z)‖ ≤ beltramiEccentricity K * ‖∂_z f(z)‖` a.e. on `Ω`. -/
def IsQuasiconformalHomeomorphOn (K : ℝ) (f : ℂ → ℂ) (Ω Ω' : Set ℂ) : Prop :=
  1 ≤ K ∧
    (∃ e : Ω ≃ₜ Ω', ∀ z : Ω, (e z : ℂ) = f z.val) ∧
    IsACLOn Ω f ∧
    LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume ∧
    (∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z) ∧
    (∀ᵐ z : ℂ ∂volume.restrict Ω, 0 < complexJacobian f z) ∧
    (∀ᵐ z : ℂ ∂volume.restrict Ω,
      ‖planarWirtingerDerivBar f z‖ ≤ beltramiEccentricity K * ‖planarWirtingerDeriv f z‖)

/-- Definitional characterization of `Complex.IsQuasiconformalHomeomorphOn`. -/
@[simp, grind =]
lemma isQuasiconformalHomeomorphOn_iff {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ} :
    IsQuasiconformalHomeomorphOn K f Ω Ω' ↔
      1 ≤ K ∧
        (∃ e : Ω ≃ₜ Ω', ∀ z : Ω, (e z : ℂ) = f z.val) ∧
        IsACLOn Ω f ∧
        LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z) ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω, 0 < complexJacobian f z) ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω,
          ‖planarWirtingerDerivBar f z‖ ≤
            beltramiEccentricity K * ‖planarWirtingerDeriv f z‖) := Iff.rfl

/-- Dilatation lower bound `1 ≤ K` projection for `Complex.IsQuasiconformalHomeomorphOn`. -/
lemma IsQuasiconformalHomeomorphOn.one_le {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (h : IsQuasiconformalHomeomorphOn K f Ω Ω') : 1 ≤ K := h.1

/-- Restricted homeomorphism `Ω ≃ₜ Ω'` witness projection for
`Complex.IsQuasiconformalHomeomorphOn`. -/
lemma IsQuasiconformalHomeomorphOn.exists_homeomorph {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (h : IsQuasiconformalHomeomorphOn K f Ω Ω') :
    ∃ e : Ω ≃ₜ Ω', ∀ z : Ω, (e z : ℂ) = f z.val := h.2.1

/-- Absolute continuity on lines (`IsACLOn Ω f`) projection for
`Complex.IsQuasiconformalHomeomorphOn`. -/
lemma IsQuasiconformalHomeomorphOn.isACLOn {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (h : IsQuasiconformalHomeomorphOn K f Ω Ω') : IsACLOn Ω f := h.2.2.1

/-- Local $L^2$-gradient (`LocallyIntegrableOn`) projection for
`Complex.IsQuasiconformalHomeomorphOn`. -/
lemma IsQuasiconformalHomeomorphOn.locallyIntegrableOn {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (h : IsQuasiconformalHomeomorphOn K f Ω Ω') :
    LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume := h.2.2.2.1

/-- Almost-everywhere `ℝ`-differentiability projection for
`Complex.IsQuasiconformalHomeomorphOn`. -/
lemma IsQuasiconformalHomeomorphOn.ae_differentiableAt {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (h : IsQuasiconformalHomeomorphOn K f Ω Ω') :
    ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z := h.2.2.2.2.1

/-- Almost-everywhere positive Jacobian projection for `Complex.IsQuasiconformalHomeomorphOn`. -/
lemma IsQuasiconformalHomeomorphOn.ae_complexJacobian_pos {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (h : IsQuasiconformalHomeomorphOn K f Ω Ω') :
    ∀ᵐ z : ℂ ∂volume.restrict Ω, 0 < complexJacobian f z := h.2.2.2.2.2.1

/-- Almost-everywhere Beltrami dilatation inequality projection for
`Complex.IsQuasiconformalHomeomorphOn`. -/
lemma IsQuasiconformalHomeomorphOn.ae_norm_planarWirtingerDerivBar_le
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ} (h : IsQuasiconformalHomeomorphOn K f Ω Ω') :
    ∀ᵐ z : ℂ ∂volume.restrict Ω,
      ‖planarWirtingerDerivBar f z‖ ≤ beltramiEccentricity K * ‖planarWirtingerDeriv f z‖ :=
  h.2.2.2.2.2.2

/-- A global planar homeomorphism `ρ : ℂ ≃ₜ ℂ` is *quasiconformal* if it is an analytic
`K`-quasiconformal homeomorphism from `ℂ` onto `ℂ` for some `K ≥ 1`. -/
def IsQuasiconformalHomeomorph (ρ : ℂ ≃ₜ ℂ) : Prop :=
  ∃ K : ℝ, IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ

/-- Definitional characterization of `Complex.IsQuasiconformalHomeomorph`. -/
@[simp, grind =]
lemma isQuasiconformalHomeomorph_iff {ρ : ℂ ≃ₜ ℂ} :
    IsQuasiconformalHomeomorph ρ ↔
      ∃ K : ℝ, IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ := Iff.rfl

/-- A map `f : ℂ → ℂ` is *`K`-quasiregular on `Ω`* if `1 ≤ K`, `f` is continuous on `Ω`, `f` is
absolutely continuous on lines on `Ω` (`IsACLOn Ω f`), `‖Df‖^2` is locally integrable on `Ω`, `f` is
`ℝ`-differentiable a.e. on `Ω`, `J_f(z) ≥ 0` a.e. on `Ω`, and
`‖∂_{\bar z} f(z)‖ ≤ beltramiEccentricity K * ‖∂_z f(z)‖` a.e. on `Ω`. -/
def IsKQuasiregularOn (K : ℝ) (f : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  1 ≤ K ∧
    ContinuousOn f Ω ∧
    IsACLOn Ω f ∧
    LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume ∧
    (∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z) ∧
    (∀ᵐ z : ℂ ∂volume.restrict Ω, 0 ≤ complexJacobian f z) ∧
    (∀ᵐ z : ℂ ∂volume.restrict Ω,
      ‖planarWirtingerDerivBar f z‖ ≤ beltramiEccentricity K * ‖planarWirtingerDeriv f z‖)

/-- Definitional characterization of `Complex.IsKQuasiregularOn`. -/
@[simp, grind =]
lemma isKQuasiregularOn_iff {K : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ} :
    IsKQuasiregularOn K f Ω ↔
      1 ≤ K ∧
        ContinuousOn f Ω ∧
        IsACLOn Ω f ∧
        LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z) ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω, 0 ≤ complexJacobian f z) ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω,
          ‖planarWirtingerDerivBar f z‖ ≤
            beltramiEccentricity K * ‖planarWirtingerDeriv f z‖) := Iff.rfl

/-- Every analytic `K`-quasiconformal homeomorphism from `Ω` onto `Ω'` is `K`-quasiregular on
`Ω`. -/
theorem IsQuasiconformalHomeomorphOn.isKQuasiregularOn {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (h : IsQuasiconformalHomeomorphOn K f Ω Ω') : IsKQuasiregularOn K f Ω := by
  obtain ⟨e, he⟩ := h.exists_homeomorph
  have hcont : ContinuousOn f Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : Ω.domRestrict f = fun z : Ω ↦ (e z : ℂ) := funext fun z ↦ (he z).symm
    rw [hfun]
    exact continuous_subtypeVal.comp e.continuous
  refine ⟨h.one_le, hcont, h.isACLOn, h.locallyIntegrableOn, h.ae_differentiableAt, ?_,
    h.ae_norm_planarWirtingerDerivBar_le⟩
  filter_upwards [h.ae_complexJacobian_pos] with z hz using hz.le

/-- Every complex-differentiable map on an open planar domain `Ω` is `1`-quasiregular on `Ω`. -/
theorem isKQuasiregularOn_one_of_differentiableOn {f : ℂ → ℂ} {Ω : Set ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hΩ : IsOpen Ω) :
    IsKQuasiregularOn 1 f Ω := by
  have hc : ContDiffOn ℝ 1 f Ω := (hf.contDiffOn (n := 1) hΩ).restrict_scalars ℝ
  have hdf_cont : ContinuousOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω := by
    have hdf : ContinuousOn (fderiv ℝ f) Ω := fun z hz ↦
      ((hc.contDiffAt (hΩ.mem_nhds hz)).continuousAt_fderiv one_ne_zero).continuousWithinAt
    exact (continuous_norm.comp_continuousOn hdf).pow 2
  refine ⟨le_rfl, hf.continuousOn, isACLOn_of_contDiffOn hc,
    hdf_cont.locallyIntegrableOn hΩ.measurableSet, ?_, ?_, ?_⟩
  · rw [ae_restrict_iff' hΩ.measurableSet]
    exact Eventually.of_forall fun z hz ↦ (hf.differentiableAt (hΩ.mem_nhds hz)).restrictScalars ℝ
  · rw [ae_restrict_iff' hΩ.measurableSet]
    refine Eventually.of_forall fun z hz ↦ ?_
    rw [complexJacobian_of_differentiableAt (hf.differentiableAt (hΩ.mem_nhds hz))]
    exact sq_nonneg _
  · rw [ae_restrict_iff' hΩ.measurableSet]
    refine Eventually.of_forall fun z hz ↦ ?_
    rw [planarWirtingerDerivBar_of_differentiableAt (hf.differentiableAt (hΩ.mem_nhds hz)),
      beltramiEccentricity_one, norm_zero, zero_mul]

/-- Positive witness: the identity map on `Ω` is a `K`-quasiconformal homeomorphism onto `Ω` for
every `K ≥ 1`. -/
theorem isQuasiconformalHomeomorphOn_id {K : ℝ} (hK : 1 ≤ K) (Ω : Set ℂ) :
    IsQuasiconformalHomeomorphOn K (fun z : ℂ ↦ z) Ω Ω := by
  refine ⟨hK, ⟨Homeomorph.refl Ω, fun _ ↦ rfl⟩, isACLOn_of_contDiffOn contDiffOn_id, ?_,
    Eventually.of_forall fun z ↦ differentiableAt_id,
    Eventually.of_forall fun z ↦ by simp,
    Eventually.of_forall fun z ↦ ?_⟩
  · have hconst : (fun z : ℂ ↦ ‖fderiv ℝ (fun w : ℂ ↦ w) z‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext z
      rw [fderiv_fun_id, ContinuousLinearMap.norm_id, one_pow]
    rw [hconst]
    exact locallyIntegrableOn_const 1
  · rw [planarWirtingerDerivBar_id, planarWirtingerDeriv_id, norm_zero, norm_one, mul_one]
    exact (isBeltramiCoeff_beltramiEccentricity hK).nonneg

/-- Positive witness: `Homeomorph.refl ℂ` is a global quasiconformal homeomorphism. -/
theorem isQuasiconformalHomeomorph_refl : IsQuasiconformalHomeomorph (Homeomorph.refl ℂ) :=
  ⟨1, isQuasiconformalHomeomorphOn_id le_rfl Set.univ⟩

/-- Positive non-holomorphic witness: for `‖c‖ < 1`, `affineBeltramiMap c` is an analytic
`maximalDilatation ‖c‖`-quasiconformal homeomorphism of `ℂ`. -/
theorem isQuasiconformalHomeomorphOn_affineBeltramiMap {c : ℂ} (hc : ‖c‖ < 1) :
    IsQuasiconformalHomeomorphOn (maximalDilatation ‖c‖) (affineBeltramiMap c)
      Set.univ Set.univ := by
  have hk : IsBeltramiCoeff ‖c‖ := ⟨norm_nonneg c, hc⟩
  let e : (Set.univ : Set ℂ) ≃ₜ (Set.univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).trans
      ((affineBeltramiHomeomorph c hc).trans (Homeomorph.Set.univ ℂ).symm)
  have hcont_fderiv : Continuous (fun z : ℂ ↦ ‖fderiv ℝ (affineBeltramiMap c) z‖ ^ 2) :=
    (continuous_norm.comp ((contDiff_affineBeltramiMap c).continuous_fderiv one_ne_zero)).pow 2
  refine ⟨one_le_maximalDilatation hk, ⟨e, fun z ↦ by simp [e]⟩,
    isACLOn_of_contDiffOn (contDiff_affineBeltramiMap c).contDiffOn,
    hcont_fderiv.locallyIntegrable.locallyIntegrableOn _,
    Eventually.of_forall fun z ↦ differentiable_affineBeltramiMap c z,
    Eventually.of_forall fun z ↦ complexJacobian_affineBeltramiMap_pos hc z,
    Eventually.of_forall fun z ↦ ?_⟩
  rw [beltramiEccentricity_maximalDilatation hc,
    planarWirtingerDerivBar_affineBeltramiMap_eq_mul, norm_mul]

/-- Positive non-holomorphic witness: `affineBeltramiHomeomorph c hc` satisfies
`IsQuasiconformalHomeomorph`. -/
theorem isQuasiconformalHomeomorph_affineBeltramiHomeomorph {c : ℂ} (hc : ‖c‖ < 1) :
    IsQuasiconformalHomeomorph (affineBeltramiHomeomorph c hc) := by
  have hcoe : (⇑(affineBeltramiHomeomorph c hc) : ℂ → ℂ) = affineBeltramiMap c :=
    funext (affineBeltramiHomeomorph_apply c hc)
  exact ⟨maximalDilatation ‖c‖, hcoe ▸ isQuasiconformalHomeomorphOn_affineBeltramiMap hc⟩

/-- Positive branched witness: `z ↦ z^2` is `1`-quasiregular on `ℂ`. -/
theorem isKQuasiregularOn_sq : IsKQuasiregularOn 1 (fun z : ℂ ↦ z ^ 2) Set.univ :=
  isKQuasiregularOn_one_of_differentiableOn (differentiable_id.pow 2).differentiableOn isOpen_univ

/-- Negative witness: `conj` fails `IsKQuasiregularOn` on `ℂ` for every `K`. -/
theorem not_isKQuasiregularOn_conj (K : ℝ) : ¬ IsKQuasiregularOn K conj Set.univ := by
  rintro ⟨_, _, _, _, _, hJ, _⟩
  rw [Measure.restrict_univ] at hJ
  have hfalse : ∀ᵐ _ : ℂ ∂volume, False := by
    filter_upwards [hJ] with z hz
    rw [complexJacobian_conj] at hz
    linarith
  exact (Metric.measure_ball_pos volume (0 : ℂ) one_pos).ne'
    (measure_mono_null (Set.subset_univ _) (by simpa using ae_iff.mp hfalse))

/-- Negative witness: `conjCLE.toHomeomorph` fails `IsQuasiconformalHomeomorph`. -/
theorem not_isQuasiconformalHomeomorph_conj :
    ¬ IsQuasiconformalHomeomorph conjCLE.toHomeomorph := by
  rintro ⟨K, hK⟩
  exact not_isKQuasiregularOn_conj K hK.isKQuasiregularOn

/-- Negative witness separating `IsKQuasiregularOn` from `IsQuasiconformalHomeomorphOn`: `z ↦ z^2`
fails `IsQuasiconformalHomeomorphOn` on `ℂ` because `1^2 = (-1)^2`. -/
theorem not_isQuasiconformalHomeomorphOn_sq (K : ℝ) (Ω' : Set ℂ) :
    ¬ IsQuasiconformalHomeomorphOn K (fun z : ℂ ↦ z ^ 2) Set.univ Ω' := by
  rintro ⟨_, ⟨e, he⟩, _⟩
  have h1 : (e ⟨1, trivial⟩ : ℂ) = (e ⟨-1, trivial⟩ : ℂ) := by rw [he, he]; norm_num
  have h2 : (⟨1, trivial⟩ : (Set.univ : Set ℂ)) = ⟨-1, trivial⟩ := e.injective (Subtype.ext h1)
  have h3 : (1 : ℂ) = -1 := congrArg Subtype.val h2
  norm_num at h3

end QuasiconformalAndQuasiregular

end Complex
