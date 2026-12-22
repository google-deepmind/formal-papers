module

public import PaperLib.Probability.BrownianExcursion.Defs
public import PaperLib.Probability.Permuton.OrderFunction
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic
import TauCeti.MeasureTheory.Measure.Real

/-!
# Biased Brownian Separable Permutons and Maazoun's Self-Similar Rescaling Operator

This module constructs the one-parameter family of **biased Brownian separable permuton laws**
`ProbabilityTheory.biasedBrownianSeparablePermutonLaw p` (`p : unitInterval`) and Maazoun's
three-piece piecewise-affine rescaling operator `ProbabilityTheory.maazounTransformLaw p`, proved
under standard Lean axioms:
1. **Giry measurable structure and universal sampling kernel on `Permuton`**:
   `Permuton.instMeasurableSpace`, `Permuton.sampleKernel`, and uniform coordinate marginals.
2. **Deterministic excursion-order construction**: `excursionLeftArgmin` (deterministic trichotomy
   and joint Borel measurability), `excursionSign`, `excursionSignedRel` (continuum total order),
   `biasedBrownianSeparableSample`, and `biasedBrownianSeparablePermutonLaw p` (`p = 0`, `p = 1`,
   and vertical reflection equivariance).
3. **Almost-everywhere measure-preserving bijections and Maazoun's rescaling operator**:
   `IsAEMeasurePreservingBijection`, `maazounTheta0`, `maazounTheta1`, `maazounTheta2`,
   `maazounRescaleMeasure`, `maazoun_1d_marginal`, `isPermuton_maazounRescaleMeasure`,
   `maazounRescalePermuton`, `maazounSourceMeasure`, and `maazounTransformLaw`.

## Main declarations

* `ProbabilityTheory.Permuton.instMeasurableSpace`, `ProbabilityTheory.Permuton.sampleKernel`,
  `ProbabilityTheory.Permuton.map_compProd_sampleKernel_fst`,
  `ProbabilityTheory.Permuton.map_compProd_sampleKernel_snd`.
* `ProbabilityTheory.excursionLeftArgmin`, `ProbabilityTheory.excursionLeftArgmin_trichotomy`,
  `ProbabilityTheory.measurable_excursionLeftArgmin`, `ProbabilityTheory.RatUnitSubinterval`,
  `ProbabilityTheory.excursionSign`, `ProbabilityTheory.excursionSignedRel`,
  `ProbabilityTheory.isAEContinuumTotalOrder_excursionSignedRel`,
  `ProbabilityTheory.biasedBrownianSeparableSample`, `ProbabilityTheory.bernoulliSignMeasure`,
  `ProbabilityTheory.bernoulliSeqMeasure`, `ProbabilityTheory.biasedBrownianSeparablePermutonLaw`,
  `ProbabilityTheory.biasedBrownianSeparablePermutonLaw_zero`,
  `ProbabilityTheory.biasedBrownianSeparablePermutonLaw_one`,
  `ProbabilityTheory.map_reflectSnd_biasedBrownianSeparablePermutonLaw`.
* `ProbabilityTheory.IsAEMeasurePreservingBijection`, `ProbabilityTheory.maazounTheta0`,
  `ProbabilityTheory.maazounTheta1`, `ProbabilityTheory.maazounTheta2`,
  `ProbabilityTheory.maazounRescaleMeasure`, `ProbabilityTheory.maazoun_1d_marginal`,
  `ProbabilityTheory.isPermuton_maazounRescaleMeasure`, `ProbabilityTheory.maazounRescalePermuton`,
  `ProbabilityTheory.maazounSourceMeasure`, `ProbabilityTheory.maazounTransformLaw`.

## References

* Balázs Maga, *On the approximation of permutons*, arXiv:2605.02298 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Measurable Space and Universal Sampling Kernel on `Permuton` -/

namespace Permuton

/-- The Giry measurable structure on `Permuton`, pulled back along `Permuton.toMeasure`. -/
instance instMeasurableSpace : MeasurableSpace Permuton :=
  MeasurableSpace.comap Permuton.toMeasure inferInstance

/-- `Permuton.toMeasure` is measurable with respect to `Permuton.instMeasurableSpace`. -/
@[fun_prop]
theorem measurable_toMeasure : Measurable Permuton.toMeasure := measurable_iff_comap_le.mpr le_rfl

/-- `f : Ω → Permuton` is measurable iff `ω ↦ (f ω).toMeasure` is measurable. -/
theorem measurable_iff {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Permuton} :
    Measurable f ↔ Measurable (fun ω ↦ (f ω).toMeasure) := by
  rw [measurable_iff_comap_le, instMeasurableSpace, MeasurableSpace.comap_comp,
    ← measurable_iff_comap_le]; rfl

/-- Singletons are measurable in `Permuton`. -/
instance instMeasurableSingletonClass : MeasurableSingletonClass Permuton where
  measurableSet_singleton μ := by
    let emb : Permuton → ProbabilityMeasure (ℝ × ℝ) := fun ν ↦ ⟨ν.toMeasure, inferInstance⟩
    have hemb : Measurable emb := measurable_toMeasure.subtype_mk
    have hpre : ({μ} : Set Permuton) = emb ⁻¹' {emb μ} :=
      Set.ext fun _ ↦ ⟨congrArg emb, fun h ↦ Permuton.ext (congrArg Subtype.val h)⟩
    exact hpre ▸ hemb (measurableSet_singleton _)

/-- Coordinate transpose `Permuton.swap` is measurable. -/
@[fun_prop]
theorem measurable_swap : Measurable Permuton.swap := by
  rw [measurable_iff, show (fun ω : Permuton ↦ ω.swap.toMeasure) =
    (fun m : Measure (ℝ × ℝ) ↦ m.map Prod.swap) ∘ toMeasure from funext toMeasure_swap]
  exact (Measure.measurable_map Prod.swap _root_.measurable_swap).comp measurable_toMeasure

/-- Horizontal reflection `Permuton.reflectFst` is measurable. -/
@[fun_prop]
theorem measurable_reflectFst : Measurable Permuton.reflectFst := by
  rw [measurable_iff, show (fun ω : Permuton ↦ ω.reflectFst.toMeasure) =
    (fun m : Measure (ℝ × ℝ) ↦ m.map (fun p ↦ (1 - p.1, p.2))) ∘ toMeasure from
    funext toMeasure_reflectFst]
  exact (Measure.measurable_map _ (by fun_prop)).comp measurable_toMeasure

/-- Vertical reflection `Permuton.reflectSnd` is measurable. -/
@[fun_prop]
theorem measurable_reflectSnd : Measurable Permuton.reflectSnd := by
  rw [measurable_iff, show (fun ω : Permuton ↦ ω.reflectSnd.toMeasure) =
    (fun m : Measure (ℝ × ℝ) ↦ m.map (fun p ↦ (p.1, 1 - p.2))) ∘ toMeasure from
    funext toMeasure_reflectSnd]
  exact (Measure.measurable_map _ (by fun_prop)).comp measurable_toMeasure

/-- Canonical Markov **sampling kernel** `Permuton → ℝ × ℝ` sending `μ` to `μ.toMeasure`. -/
def sampleKernel : Kernel Permuton (ℝ × ℝ) := ⟨Permuton.toMeasure, measurable_toMeasure⟩

/-- Definitional unfolding of `Permuton.sampleKernel`. -/
@[simp, grind =]
theorem sampleKernel_apply (μ : Permuton) : sampleKernel μ = μ.toMeasure := by rfl

/-- `Permuton.sampleKernel` is a Markov kernel. -/
instance instIsMarkovKernelSampleKernel : IsMarkovKernel sampleKernel :=
  ⟨fun μ ↦ μ.instIsProbabilityMeasure⟩

/-- Composition-product of `Measure.dirac μ` with `Permuton.sampleKernel`. -/
@[simp]
theorem dirac_compProd_sampleKernel (μ : Permuton) :
    Measure.dirac μ ⊗ₘ sampleKernel = μ.toMeasure.map (fun z ↦ (μ, z)) := by
  ext s hs; rw [Measure.compProd_apply hs, lintegral_dirac, sampleKernel_apply,
    Measure.map_apply measurable_prodMk_left hs]

/-- First sampled coordinate marginal under `P ⊗ₘ Permuton.sampleKernel` is `unitUniformMeasure`. -/
theorem map_compProd_sampleKernel_fst (P : Measure Permuton) [IsProbabilityMeasure P] :
    (P ⊗ₘ sampleKernel).map (fun q ↦ q.2.1) = unitUniformMeasure := by
  ext s hs; rw [Measure.map_apply (by fun_prop) hs, show (fun q : Permuton × (ℝ × ℝ) ↦ q.2.1) ⁻¹'
    s = Set.univ ×ˢ (Prod.fst ⁻¹' s) by ext; simp,
    Measure.compProd_apply_prod MeasurableSet.univ (hs.preimage measurable_fst)]
  simp_rw [sampleKernel_apply, fun μ : Permuton ↦ show μ.toMeasure (Prod.fst ⁻¹' s) =
    unitUniformMeasure s by rw [← Measure.map_apply measurable_fst hs, ← Measure.fst,
      μ.fst_toMeasure]]; simp

/-- Second sampled coordinate marginal under `P ⊗ₘ Permuton.sampleKernel` is
`unitUniformMeasure`. -/
theorem map_compProd_sampleKernel_snd (P : Measure Permuton) [IsProbabilityMeasure P] :
    (P ⊗ₘ sampleKernel).map (fun q ↦ q.2.2) = unitUniformMeasure := by
  ext s hs; rw [Measure.map_apply (by fun_prop) hs, show (fun q : Permuton × (ℝ × ℝ) ↦ q.2.2) ⁻¹'
    s = Set.univ ×ˢ (Prod.snd ⁻¹' s) by ext; simp,
    Measure.compProd_apply_prod MeasurableSet.univ (hs.preimage measurable_snd)]
  simp_rw [sampleKernel_apply, fun μ : Permuton ↦ show μ.toMeasure (Prod.snd ⁻¹' s) =
    unitUniformMeasure s by rw [← Measure.map_apply measurable_snd hs, ← Measure.snd,
      μ.snd_toMeasure]]; simp

end Permuton

/-! ### 2. Subinterval Leftmost Minimizer, Trichotomy, and Joint Measurability -/

/-- The **leftmost minimizer** of `e : C(unitInterval, ℝ)` on the clamped subinterval `[u', v']`. -/
def excursionLeftArgmin (e : C(unitInterval, ℝ)) (u v : ℝ) : ℝ :=
  let u' : ℝ := (Set.projIcc 0 1 zero_le_one u : ℝ)
  let v' : ℝ := max u' (Set.projIcc 0 1 zero_le_one v : ℝ)
  sInf {t ∈ Set.Icc u' v' | ∀ w ∈ Set.Icc u' v',
    e (Set.projIcc 0 1 zero_le_one t) ≤ e (Set.projIcc 0 1 zero_le_one w)}

/-- Definitional unfolding of `excursionLeftArgmin`. -/
theorem excursionLeftArgmin_def (e : C(unitInterval, ℝ)) (u v : ℝ) :
    excursionLeftArgmin e u v =
      let u' : ℝ := (Set.projIcc 0 1 zero_le_one u : ℝ)
      let v' : ℝ := max u' (Set.projIcc 0 1 zero_le_one v : ℝ)
      sInf {t ∈ Set.Icc u' v' | ∀ w ∈ Set.Icc u' v',
        e (Set.projIcc 0 1 zero_le_one t) ≤ e (Set.projIcc 0 1 zero_le_one w)} := by rfl

private def minimizerSet (e : C(unitInterval, ℝ)) (a b : ℝ) : Set ℝ :=
  {t ∈ Set.Icc a b | ∀ w ∈ Set.Icc a b,
    e (Set.projIcc 0 1 zero_le_one t) ≤ e (Set.projIcc 0 1 zero_le_one w)}

private lemma excursionLeftArgmin_mem_minimizerSet (e : C(unitInterval, ℝ)) (u v : ℝ) :
    excursionLeftArgmin e u v ∈
      minimizerSet e (Set.projIcc 0 1 zero_le_one u : ℝ)
        (max (Set.projIcc 0 1 zero_le_one u : ℝ) (Set.projIcc 0 1 zero_le_one v : ℝ)) := by
  set a := (Set.projIcc 0 1 zero_le_one u : ℝ); set b := max a (Set.projIcc 0 1 zero_le_one v : ℝ)
  have hcl : IsClosed (minimizerSet e a b) := by
    rw [show minimizerSet e a b = Set.Icc a b ∩ ⋂ w ∈ Set.Icc a b,
      {t | e (Set.projIcc 0 1 zero_le_one t) ≤ e (Set.projIcc 0 1 zero_le_one w)} by
      ext; simp [minimizerSet]]
    exact isClosed_Icc.inter (isClosed_biInter fun _ _ ↦
      isClosed_le (e.continuous.comp continuous_projIcc) continuous_const)
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (le_max_left _ _))
    (e.continuous.comp continuous_projIcc).continuousOn
  exact hcl.csInf_mem ⟨t₀, ht₀, fun w hw ↦ isMinOn_iff.mp hmin w hw⟩ ⟨a, fun _ ht ↦ ht.1.1⟩

/-- `excursionLeftArgmin e u v` lies in the clamped interval `[u', v']`. -/
theorem excursionLeftArgmin_mem_clamped (e : C(unitInterval, ℝ)) (u v : ℝ) :
    excursionLeftArgmin e u v ∈ Set.Icc (Set.projIcc 0 1 zero_le_one u : ℝ)
      (max (Set.projIcc 0 1 zero_le_one u : ℝ) (Set.projIcc 0 1 zero_le_one v : ℝ)) :=
  (excursionLeftArgmin_mem_minimizerSet e u v).1

/-- `excursionLeftArgmin e u v` always lies in `[0, 1]`. -/
theorem excursionLeftArgmin_mem_unitInterval (e : C(unitInterval, ℝ)) (u v : ℝ) :
    excursionLeftArgmin e u v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(Set.projIcc 0 1 zero_le_one u).property.1.trans (excursionLeftArgmin_mem_clamped e u v).1,
    (excursionLeftArgmin_mem_clamped e u v).2.trans
      (max_le (Set.projIcc 0 1 zero_le_one u).property.2
          (Set.projIcc 0 1 zero_le_one v).property.2)⟩

/-- `excursionLeftArgmin e u v` achieves the minimum of `e` on `[u', v']`. -/
theorem excursionLeftArgmin_isMin_clamped (e : C(unitInterval, ℝ)) (u v : ℝ) :
    ∀ w ∈ Set.Icc (Set.projIcc 0 1 zero_le_one u : ℝ)
        (max (Set.projIcc 0 1 zero_le_one u : ℝ) (Set.projIcc 0 1 zero_le_one v : ℝ)),
      e (Set.projIcc 0 1 zero_le_one (excursionLeftArgmin e u v)) ≤
        e (Set.projIcc 0 1 zero_le_one w) :=
  (excursionLeftArgmin_mem_minimizerSet e u v).2

private lemma projIcc_coe_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (Set.projIcc 0 1 zero_le_one x : ℝ) = x :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)

/-- On `0 ≤ u ≤ v ≤ 1`, `excursionLeftArgmin e u v ∈ Set.Icc u v`. -/
theorem excursionLeftArgmin_mem_Icc (e : C(unitInterval, ℝ)) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) : excursionLeftArgmin e u v ∈ Set.Icc u v := by
  have hm := excursionLeftArgmin_mem_clamped e u v
  rwa [projIcc_coe_of_mem ⟨hu, huv.trans hv⟩, projIcc_coe_of_mem ⟨hu.trans huv, hv⟩,
    max_eq_right huv] at hm

/-- On `0 ≤ u ≤ v ≤ 1`, `excursionLeftArgmin e u v` achieves the minimum of `e` over `[u, v]`. -/
theorem excursionLeftArgmin_le_on_Icc (e : C(unitInterval, ℝ)) {u v w : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (hw : w ∈ Set.Icc u v) :
    e ⟨excursionLeftArgmin e u v, excursionLeftArgmin_mem_unitInterval e u v⟩ ≤
      e ⟨w, ⟨hu.trans hw.1, hw.2.trans hv⟩⟩ := by
  have hle := excursionLeftArgmin_isMin_clamped e u v w (by
    rwa [projIcc_coe_of_mem ⟨hu, huv.trans hv⟩, projIcc_coe_of_mem ⟨hu.trans huv, hv⟩,
      max_eq_right huv])
  rwa [Set.projIcc_of_mem zero_le_one (excursionLeftArgmin_mem_unitInterval e u v),
    Set.projIcc_of_mem zero_le_one ⟨hu.trans hw.1, hw.2.trans hv⟩] at hle

/-- On `0 ≤ u ≤ v ≤ 1`, `excursionLeftArgmin e u v` precedes every minimizer of `e` on `[u, v]`. -/
theorem excursionLeftArgmin_le_of_isMin_on_Icc (e : C(unitInterval, ℝ)) {u v t : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (ht : t ∈ Set.Icc u v)
    (hmin : ∀ w ∈ Set.Icc u v,
      e (Set.projIcc 0 1 zero_le_one t) ≤ e (Set.projIcc 0 1 zero_le_one w)) :
    excursionLeftArgmin e u v ≤ t := by
  change sInf (minimizerSet e _ _) ≤ t
  rw [projIcc_coe_of_mem ⟨hu, huv.trans hv⟩, projIcc_coe_of_mem ⟨hu.trans huv, hv⟩,
    max_eq_right huv]
  exact csInf_le ⟨u, fun _ h ↦ h.1.1⟩ ⟨ht, hmin⟩

/-- **Deterministic three-point minimizer trichotomy** on `0 ≤ x ≤ y ≤ z ≤ 1`. -/
theorem excursionLeftArgmin_trichotomy (e : C(unitInterval, ℝ)) {x y z : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ 1) :
    excursionLeftArgmin e x z = excursionLeftArgmin e x y ∨
      excursionLeftArgmin e x z = excursionLeftArgmin e y z := by
  have hxz := hxy.trans hyz; have hy0 := hx.trans hxy; have hy1 := hyz.trans hz
  have hmin_Icc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → ∀ w ∈ Set.Icc a b,
      e (Set.projIcc 0 1 zero_le_one (excursionLeftArgmin e a b)) ≤
        e (Set.projIcc 0 1 zero_le_one w) := fun {a b} ha hab hb ↦ by
    have h := excursionLeftArgmin_isMin_clamped e a b
    rwa [projIcc_coe_of_mem ⟨ha, hab.trans hb⟩, projIcc_coe_of_mem ⟨ha.trans hab, hb⟩,
      max_eq_right hab] at h
  have hmxy_mem := excursionLeftArgmin_mem_Icc e hx hxy hy1
  have hmyz_mem := excursionLeftArgmin_mem_Icc e hy0 hyz hz
  have hmxz_mem := excursionLeftArgmin_mem_Icc e hx hxz hz
  have hmxy_min := hmin_Icc hx hxy hy1
  have hmyz_min := hmin_Icc hy0 hyz hz
  have hmxz_min := hmin_Icc hx hxz hz
  rcases le_or_gt (e (Set.projIcc 0 1 zero_le_one (excursionLeftArgmin e x y)))
      (e (Set.projIcc 0 1 zero_le_one (excursionLeftArgmin e y z))) with hle | hgt
  · left
    have h1 := excursionLeftArgmin_le_of_isMin_on_Icc e hx hxz hz ⟨hmxy_mem.1, hmxy_mem.2.trans hyz⟩
      fun w hw ↦ (le_total w y).elim (fun h ↦ hmxy_min w ⟨hw.1, h⟩)
        (fun h ↦ hle.trans (hmyz_min w ⟨h, hw.2⟩))
    exact le_antisymm h1 (excursionLeftArgmin_le_of_isMin_on_Icc e hx hxy hy1
      ⟨hmxz_mem.1, h1.trans hmxy_mem.2⟩ fun w hw ↦ hmxz_min w ⟨hw.1, hw.2.trans hyz⟩)
  · right
    have h1 := excursionLeftArgmin_le_of_isMin_on_Icc e hx hxz hz ⟨hxy.trans hmyz_mem.1, hmyz_mem.2⟩
      fun w hw ↦ (le_total w y).elim (fun h ↦ hgt.le.trans (hmxy_min w ⟨hw.1, h⟩))
        (fun h ↦ hmyz_min w ⟨h, hw.2⟩)
    have hy_le : y ≤ excursionLeftArgmin e x z := by
      by_contra hlt; push Not at hlt
      exact hgt.not_ge ((hmxy_min _ ⟨hmxz_mem.1, hlt.le⟩).trans
        (hmxz_min _ ⟨hxy.trans hmyz_mem.1, hmyz_mem.2⟩))
    exact le_antisymm h1 (excursionLeftArgmin_le_of_isMin_on_Icc e hy0 hyz hz
      ⟨hy_le, hmxz_mem.2⟩ fun w hw ↦ hmxz_min w ⟨hxy.trans hw.1, hw.2⟩)

private def excursionInf (e : C(unitInterval, ℝ)) (a b : ℝ) : ℝ :=
  sInf ((fun t ↦ e (Set.projIcc 0 1 zero_le_one t)) '' Set.Icc a (max a b))

private lemma bddBelow_excursionInf_image (e : C(unitInterval, ℝ)) (a b : ℝ) :
    BddBelow ((fun t ↦ e (Set.projIcc 0 1 zero_le_one t)) '' Set.Icc a (max a b)) :=
  ⟨-‖e‖, by
    rintro _ ⟨w, _, rfl⟩
    have h := e.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one w)
    rw [Real.norm_eq_abs] at h; exact neg_le_of_abs_le h⟩

private lemma exists_mem_Icc_eq_excursionInf (e : C(unitInterval, ℝ)) (a b : ℝ) :
    ∃ t ∈ Set.Icc a (max a b), e (Set.projIcc 0 1 zero_le_one t) = excursionInf e a b := by
  have hne : (Set.Icc a (max a b)).Nonempty := Set.nonempty_Icc.mpr (le_max_left a b)
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (e.continuous.comp continuous_projIcc).continuousOn
  refine ⟨t₀, ht₀, le_antisymm (le_csInf (hne.image _) ?_)
    (csInf_le (bddBelow_excursionInf_image e a b) ⟨t₀, ht₀, rfl⟩)⟩
  rintro _ ⟨w, hw, rfl⟩; exact isMinOn_iff.mp hmin w hw

private lemma excursionInf_le_apply (e : C(unitInterval, ℝ)) {a b t : ℝ}
    (ht : t ∈ Set.Icc a (max a b)) :
    excursionInf e a b ≤ e (Set.projIcc 0 1 zero_le_one t) :=
  csInf_le (bddBelow_excursionInf_image e a b) ⟨t, ht, rfl⟩

private lemma abs_clamp_sub_le {a₁ b₁ a₂ b₂ t : ℝ} (hab₁ : a₁ ≤ b₁) (ht : t ∈ Set.Icc a₂ b₂) :
    |max a₁ (min b₁ t) - t| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rcases lt_or_ge t a₁ with h1 | h1
  · rw [min_eq_right (h1.le.trans hab₁), max_eq_left h1.le, abs_of_nonneg (by linarith)]
    exact ((sub_le_sub_left ht.1 a₁).trans (le_abs_self _)).trans (le_max_left _ _)
  · rcases le_or_gt t b₁ with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; positivity
    · rw [min_eq_left h2.le, max_eq_right hab₁, abs_of_nonpos (by linarith)]
      have hle : -(b₁ - t) ≤ b₂ - b₁ := by linarith [ht.2]
      exact (hle.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))).trans (le_max_right _ _)

private lemma dist_projIcc_le (x y : ℝ) :
    dist (Set.projIcc 0 1 zero_le_one x) (Set.projIcc 0 1 zero_le_one y) ≤ |x - y| := by
  change |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y|; rw [abs_le]
  rcases le_total x 0 with hx0 | hx0 <;> rcases le_total x 1 with hx1 | hx1 <;>
    rcases le_total y 0 with hy0 | hy0 <;> rcases le_total y 1 with hy1 | hy1
  all_goals
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hx0, hx1, hy0, hy1,
      zero_le_one]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma continuous_excursionInf :
    Continuous (fun p : C(unitInterval, ℝ) × ℝ × ℝ ↦ excursionInf p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨e₀, a₀, b₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e₀.continuous) (ε / 2) (half_pos hε)
  refine ⟨min (ε / 4) (δ / 3), lt_min (by positivity) (by positivity), ?_⟩
  rintro ⟨e, a, b⟩ hdist; rw [Prod.dist_eq, max_lt_iff] at hdist
  have he_dist : ‖e - e₀‖ < ε / 4 := by
    simpa [dist_eq_norm] using hdist.1.trans_le (min_le_left _ _)
  have hab_dist := hdist.2.trans_le (min_le_right _ _)
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hab_dist
  obtain ⟨ha_dist, hb_dist⟩ := hab_dist
  have hmax_dist : |max a b - max a₀ b₀| < δ / 3 := by
    rw [abs_lt]
    rcases le_total a b with hab | hab <;> rcases le_total a₀ b₀ with hab₀ | hab₀
    all_goals
      simp only [max_eq_left, max_eq_right, hab, hab₀]
      constructor <;> linarith [abs_lt.mp ha_dist, abs_lt.mp hb_dist]
  have he_pt : ∀ t : ℝ,
      |e (Set.projIcc 0 1 zero_le_one t) - e₀ (Set.projIcc 0 1 zero_le_one t)| ≤ ‖e - e₀‖ :=
    fun t ↦ (e - e₀).norm_coe_le_norm (Set.projIcc 0 1 zero_le_one t)
  rw [Real.dist_eq, abs_lt]; constructor
  · obtain ⟨t, ht, ht_eq⟩ := exists_mem_Icc_eq_excursionInf e a b
    let t₀ := max a₀ (min (max a₀ b₀) t)
    have ht₀_mem : t₀ ∈ Set.Icc a₀ (max a₀ b₀) :=
      ⟨le_max_left _ _, max_le (le_max_left a₀ b₀) (min_le_left _ _)⟩
    have h1 := abs_clamp_sub_le (le_max_left a₀ b₀) ht
    rw [abs_sub_comm a₀ a, abs_sub_comm (max a₀ b₀) (max a b)] at h1
    have hosc : |e₀ (Set.projIcc 0 1 zero_le_one t₀) -
        e₀ (Set.projIcc 0 1 zero_le_one t)| < ε / 2 :=
      Real.dist_eq _ _ ▸ hδ ((dist_projIcc_le t₀ t).trans_lt
        (h1.trans_lt ((max_lt ha_dist hmax_dist).trans (by linarith))))
    linarith [excursionInf_le_apply e₀ ht₀_mem, abs_lt.mp hosc, abs_le.mp (he_pt t), ht_eq]
  · obtain ⟨t₀, ht₀, ht₀_eq⟩ := exists_mem_Icc_eq_excursionInf e₀ a₀ b₀
    let t := max a (min (max a b) t₀)
    have ht_mem : t ∈ Set.Icc a (max a b) :=
      ⟨le_max_left _ _, max_le (le_max_left a b) (min_le_left _ _)⟩
    have hosc : |e₀ (Set.projIcc 0 1 zero_le_one t) -
        e₀ (Set.projIcc 0 1 zero_le_one t₀)| < ε / 2 :=
      Real.dist_eq _ _ ▸ hδ ((dist_projIcc_le t t₀).trans_lt
        ((abs_clamp_sub_le (le_max_left a b) ht₀).trans_lt
          ((max_lt ha_dist hmax_dist).trans (by linarith))))
    linarith [excursionInf_le_apply e ht_mem, abs_lt.mp hosc, abs_le.mp (he_pt t), ht₀_eq]

private lemma excursionLeftArgmin_le_iff (e : C(unitInterval, ℝ)) (u v r : ℝ) :
    excursionLeftArgmin e u v ≤ r ↔
      (Set.projIcc 0 1 zero_le_one u : ℝ) ≤ r ∧
        excursionInf e (Set.projIcc 0 1 zero_le_one u : ℝ)
          (min (max (Set.projIcc 0 1 zero_le_one u : ℝ)
            (Set.projIcc 0 1 zero_le_one v : ℝ)) r) ≤
          excursionInf e (Set.projIcc 0 1 zero_le_one u : ℝ)
            (max (Set.projIcc 0 1 zero_le_one u : ℝ) (Set.projIcc 0 1 zero_le_one v : ℝ)) := by
  set u' : ℝ := (Set.projIcc 0 1 zero_le_one u : ℝ)
  set v' : ℝ := max u' (Set.projIcc 0 1 zero_le_one v : ℝ)
  have huv' : u' ≤ v' := le_max_left _ _
  refine ⟨fun hle ↦ ?_, fun ⟨hu'r, hinf_le⟩ ↦ ?_⟩
  · have hm := excursionLeftArgmin_mem_minimizerSet e u v
    obtain ⟨w₀, hw₀, hw₀_eq⟩ := exists_mem_Icc_eq_excursionInf e u' v'
    rw [max_eq_right huv'] at hw₀
    exact ⟨hm.1.1.trans hle,
      (excursionInf_le_apply e ⟨hm.1.1, (le_min hm.1.2 hle).trans (le_max_right _ _)⟩).trans
        ((hm.2 w₀ hw₀).trans_eq hw₀_eq)⟩
  · obtain ⟨t₀, ht₀, ht₀_eq⟩ := exists_mem_Icc_eq_excursionInf e u' (min v' r)
    rw [max_eq_right (le_min huv' hu'r)] at ht₀
    have ht₀_min : t₀ ∈ minimizerSet e u' v' :=
      ⟨⟨ht₀.1, ht₀.2.trans (min_le_left _ _)⟩, fun w hw ↦
        (ht₀_eq.trans_le hinf_le).trans (excursionInf_le_apply e (by rwa [max_eq_right huv']))⟩
    exact (csInf_le (s := minimizerSet e u' v') ⟨u', fun _ h ↦ h.1.1⟩ ht₀_min).trans
      (ht₀.2.trans (min_le_right _ _))

/-- Joint Borel measurability of `(e, u, v) ↦ excursionLeftArgmin e u v`. -/
@[fun_prop]
theorem measurable_excursionLeftArgmin :
    Measurable (fun p : C(unitInterval, ℝ) × ℝ × ℝ ↦ excursionLeftArgmin p.1 p.2.1 p.2.2) := by
  refine measurable_of_Iic fun r ↦ ?_
  let low : C(unitInterval, ℝ) × ℝ × ℝ → ℝ := fun p ↦ (Set.projIcc 0 1 zero_le_one p.2.1 : ℝ)
  let up : C(unitInterval, ℝ) × ℝ × ℝ → ℝ :=
    fun p ↦ max (low p) (Set.projIcc 0 1 zero_le_one p.2.2 : ℝ)
  have hc_low : Continuous low :=
    continuous_subtypeVal.comp (continuous_projIcc.comp (continuous_fst.comp continuous_snd))
  have hc_up : Continuous up := hc_low.max
    (continuous_subtypeVal.comp (continuous_projIcc.comp (continuous_snd.comp continuous_snd)))
  have hset : (fun p : C(unitInterval, ℝ) × ℝ × ℝ ↦ excursionLeftArgmin p.1 p.2.1 p.2.2) ⁻¹'
      Set.Iic r = {p | low p ≤ r} ∩
        {p | excursionInf p.1 (low p) (min (up p) r) ≤ excursionInf p.1 (low p) (up p)} :=
    Set.ext fun ⟨e, u, v⟩ ↦ excursionLeftArgmin_le_iff e u v r
  rw [hset]
  exact (isClosed_le hc_low continuous_const).measurableSet.inter
    (isClosed_le
      (continuous_excursionInf.comp
        (continuous_fst.prodMk (hc_low.prodMk (hc_up.min continuous_const))))
      (continuous_excursionInf.comp (continuous_fst.prodMk (hc_low.prodMk hc_up)))).measurableSet

/-! ### 3. Rational-Subinterval Sign Assignment and Signed Excursion Continuum Order -/

/-- Countable index type of nontrivial rational subintervals `[p, q] ⊆ [0, 1]` (`0 ≤ p < q ≤ 1`). -/
abbrev RatUnitSubinterval : Type :=
  {pq : ℚ × ℚ // (0 : ℚ) ≤ pq.1 ∧ pq.1 < pq.2 ∧ pq.2 ≤ 1}

@[no_expose] private def ratUnitCode (pq : RatUnitSubinterval) : ℕ := Encodable.encode pq

private lemma ratUnitCode_injective : Function.Injective ratUnitCode :=
  Encodable.encode_injective

private def IsRatArgminCode (e : C(unitInterval, ℝ)) (t : ℝ) (k : ℕ) : Prop :=
  ∃ pq : RatUnitSubinterval,
    ratUnitCode pq = k ∧ excursionLeftArgmin e (pq.val.1 : ℝ) (pq.val.2 : ℝ) = t

private lemma exists_isRatArgminCode_iff (e : C(unitInterval, ℝ)) (t : ℝ) :
    (∃ k : ℕ, IsRatArgminCode e t k) ↔
      ∃ pq : RatUnitSubinterval, excursionLeftArgmin e (pq.val.1 : ℝ) (pq.val.2 : ℝ) = t :=
  ⟨fun ⟨_, pq, _, h⟩ ↦ ⟨pq, h⟩, fun ⟨pq, h⟩ ↦ ⟨ratUnitCode pq, pq, rfl, h⟩⟩

/-- Assign a `Bool` sign to each candidate local-minimum coordinate `t : ℝ` of `e` using `ω`. -/
def excursionSign (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) (t : ℝ) : Bool := by
  classical
  exact if h : ∃ k : ℕ, IsRatArgminCode e t k then ω (Nat.find h + 1) else ω 0

/-- When `t` is not attained on any rational subinterval, `excursionSign e ω t = ω 0`. -/
theorem excursionSign_of_not_exists (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) {t : ℝ}
    (h : ¬ ∃ pq : RatUnitSubinterval, excursionLeftArgmin e (pq.val.1 : ℝ) (pq.val.2 : ℝ) = t) :
    excursionSign e ω t = ω 0 := by
  classical
  have hk : ¬ ∃ k : ℕ, IsRatArgminCode e t k := by rwa [exists_isRatArgminCode_iff]
  simp only [excursionSign, hk, ↓reduceDIte]

/-- Evaluating `excursionSign` on a constant coin sequence `fun _ ↦ b` returns `b`. -/
@[simp]
theorem excursionSign_const (e : C(unitInterval, ℝ)) (b : Bool) (t : ℝ) :
    excursionSign e (fun _ ↦ b) t = b := by classical unfold excursionSign; split_ifs <;> rfl

/-- Negating every coin in `ω` negates `excursionSign e ω t` deterministically at every `t`. -/
@[simp]
theorem excursionSign_not (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) (t : ℝ) :
    excursionSign e (fun k ↦ !(ω k)) t = !(excursionSign e ω t) := by
  classical unfold excursionSign; split_ifs <;> rfl

private lemma measurableSet_excursionLeftArgmin_eq (a b : ℝ) :
    MeasurableSet {p : C(unitInterval, ℝ) × ℝ | excursionLeftArgmin p.1 a b = p.2} :=
  (isClosed_eq continuous_fst continuous_snd).measurableSet.preimage
    ((measurable_excursionLeftArgmin.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_const))).prodMk measurable_snd)

private lemma measurableSet_isRatArgminCode (k : ℕ) :
    MeasurableSet {p : C(unitInterval, ℝ) × ℝ | IsRatArgminCode p.1 p.2 k} := by
  by_cases hpq : ∃ pq : RatUnitSubinterval, ratUnitCode pq = k
  · obtain ⟨pq, rfl⟩ := hpq
    have heq : {p : C(unitInterval, ℝ) × ℝ | IsRatArgminCode p.1 p.2 (ratUnitCode pq)} =
        {p : C(unitInterval, ℝ) × ℝ | excursionLeftArgmin p.1 (pq.val.1 : ℝ) (pq.val.2 : ℝ) =
            p.2} :=
      Set.ext fun ⟨_, _⟩ ↦
        ⟨fun ⟨_, henc, ht⟩ ↦ ratUnitCode_injective henc ▸ ht, fun ht ↦ ⟨pq, rfl, ht⟩⟩
    rw [heq]; exact measurableSet_excursionLeftArgmin_eq (pq.val.1 : ℝ) (pq.val.2 : ℝ)
  · have hemp : {p : C(unitInterval, ℝ) × ℝ | IsRatArgminCode p.1 p.2 k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ⟨_, _⟩ ⟨pq, henc, _⟩ ↦ hpq ⟨pq, henc⟩
    rw [hemp]; exact MeasurableSet.empty

/-- Joint Borel measurability of `(e, ω, t) ↦ excursionSign e ω t`. -/
@[fun_prop]
theorem measurable_excursionSign :
    Measurable (fun q : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ ↦
      excursionSign q.1.1 q.1.2 q.2) := by
  classical
  refine measurable_to_countable' fun b ↦ ?_
  let E : ℕ → Set (C(unitInterval, ℝ) × ℝ) := fun k ↦ {p | IsRatArgminCode p.1 p.2 k}
  have hE : ∀ k : ℕ, MeasurableSet (E k) := measurableSet_isRatArgminCode
  let F : ℕ → Set (C(unitInterval, ℝ) × ℝ) := fun k ↦ E k ∩ ⋂ j < k, (E j)ᶜ
  have hF : ∀ k : ℕ, MeasurableSet (F k) := fun k ↦
    (hE k).inter (MeasurableSet.biInter (Set.finite_lt_nat k).countable fun j _ ↦ (hE j).compl)
  let projET : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ → C(unitInterval, ℝ) × ℝ :=
    fun q ↦ (q.1.1, q.2)
  have hprojET : Measurable projET := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hcoin : ∀ m : ℕ,
      MeasurableSet {q : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ | q.1.2 m = b} := fun m ↦
    (measurableSet_singleton b).preimage
      ((measurable_pi_apply m).comp (measurable_snd.comp measurable_fst))
  have hpre : (fun q : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ ↦
      excursionSign q.1.1 q.1.2 q.2) ⁻¹' {b} =
      (projET ⁻¹' (⋃ k : ℕ, E k)ᶜ ∩ {q | q.1.2 0 = b}) ∪
        ⋃ k : ℕ, (projET ⁻¹' F k ∩ {q | q.1.2 (k + 1) = b}) := by
    ext ⟨⟨e, ω⟩, t⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iUnion, Set.mem_ofPred_eq, projET, F, E]
    unfold excursionSign; split_ifs with hex
    · refine ⟨fun hb ↦ Or.inr ⟨Nat.find hex,
        ⟨Nat.find_spec hex, Set.mem_iInter₂.mpr fun j hj ↦ Nat.find_min hex hj⟩, hb⟩, ?_⟩
      rintro (⟨hin, _⟩ | ⟨k, ⟨hk1, hk2⟩, hb⟩)
      · exact absurd (Set.mem_iUnion.mpr hex) hin
      · rwa [(Nat.find_eq_iff hex).mpr ⟨hk1, fun j hj ↦ Set.mem_iInter₂.mp hk2 j hj⟩]
    · refine ⟨fun hb ↦ Or.inl ⟨fun hun ↦ hex (Set.mem_iUnion.mp hun), hb⟩, ?_⟩
      rintro (⟨_, hb⟩ | ⟨k, ⟨hk1, _⟩, _⟩)
      · exact hb
      · exact absurd ⟨k, hk1⟩ hex
  rw [hpre]
  exact (((MeasurableSet.iUnion hE).compl.preimage hprojET).inter (hcoin 0)).union
    (MeasurableSet.iUnion fun k ↦ ((hF k).preimage hprojET).inter (hcoin (k + 1)))

/-- **Signed excursion binary relation** on `ℝ`. -/
def excursionSignedRel (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) (x y : ℝ) : Prop :=
  if x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 then
    if x < y then excursionSign e ω (excursionLeftArgmin e x y) = false
    else if y < x then excursionSign e ω (excursionLeftArgmin e y x) = true
    else False
  else x < y

/-- Definitional unfolding of `excursionSignedRel`. -/
theorem excursionSignedRel_def (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) (x y : ℝ) :
    excursionSignedRel e ω x y ↔
      if x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 then
        if x < y then excursionSign e ω (excursionLeftArgmin e x y) = false
        else if y < x then excursionSign e ω (excursionLeftArgmin e y x) = true
        else False
      else x < y := by rfl

/-- Joint Borel measurability of `(e, ω, x, y) ↦ excursionSignedRel e ω x y`. -/
theorem measurableSet_excursionSignedRel_uncurry :
    MeasurableSet
      {q : (C(unitInterval, ℝ) × (ℕ → Bool)) × (ℝ × ℝ) |
        excursionSignedRel q.1.1 q.1.2 q.2.1 q.2.2} := by
  let box : Set ((C(unitInterval, ℝ) × (ℕ → Bool)) × (ℝ × ℝ)) :=
    {q | q.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2.2 ∈ Set.Icc (0 : ℝ) 1}
  have hbox : MeasurableSet box :=
    (measurableSet_Icc.prod measurableSet_Icc).preimage measurable_snd
  have hltXY : MeasurableSet
      {q : (C(unitInterval, ℝ) × (ℕ → Bool)) × (ℝ × ℝ) | q.2.1 < q.2.2} :=
    (isOpen_lt continuous_fst continuous_snd).measurableSet.preimage measurable_snd
  have hltYX : MeasurableSet
      {q : (C(unitInterval, ℝ) × (ℕ → Bool)) × (ℝ × ℝ) | q.2.2 < q.2.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet.preimage measurable_snd
  have hsFalse : MeasurableSet {q : (C(unitInterval, ℝ) × (ℕ → Bool)) × (ℝ × ℝ) |
      excursionSign q.1.1 q.1.2 (excursionLeftArgmin q.1.1 q.2.1 q.2.2) = false} :=
    (measurableSet_singleton false).preimage (measurable_excursionSign.comp
      (measurable_fst.prodMk (measurable_excursionLeftArgmin.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
  have hsTrue : MeasurableSet {q : (C(unitInterval, ℝ) × (ℕ → Bool)) × (ℝ × ℝ) |
      excursionSign q.1.1 q.1.2 (excursionLeftArgmin q.1.1 q.2.2 q.2.1) = true} :=
    (measurableSet_singleton true).preimage (measurable_excursionSign.comp
      (measurable_fst.prodMk (measurable_excursionLeftArgmin.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))))))
  have heq : {q : (C(unitInterval, ℝ) × (ℕ → Bool)) × (ℝ × ℝ) |
      excursionSignedRel q.1.1 q.1.2 q.2.1 q.2.2} =
      (box ∩ (({q | q.2.1 < q.2.2} ∩ {q |
          excursionSign q.1.1 q.1.2 (excursionLeftArgmin q.1.1 q.2.1 q.2.2) = false}) ∪
        ({q | q.2.2 < q.2.1} ∩ {q |
          excursionSign q.1.1 q.1.2 (excursionLeftArgmin q.1.1 q.2.2 q.2.1) = true}))) ∪
      (boxᶜ ∩ {q | q.2.1 < q.2.2}) := by
    ext ⟨⟨e, ω⟩, ⟨x, y⟩⟩
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, box,
      excursionSignedRel_def]
    by_cases hmem : x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1
    · rcases lt_trichotomy x y with hxy | rfl | hyx
      · simp only [hmem, hxy, hxy.not_gt, ↓reduceIte, true_and, false_and, or_false,
          not_true_eq_false]
      · simp only [hmem.1, and_self, lt_irrefl, ↓reduceIte, false_and, or_self, and_false]
      · simp only [hmem, hyx, hyx.not_gt, ↓reduceIte, true_and, false_and, false_or, or_false,
          not_true_eq_false]
    · simp only [hmem, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
  rw [heq]
  exact (hbox.inter ((hltXY.inter hsFalse).union (hltYX.inter hsTrue))).union
    (hbox.compl.inter hltXY)

/-- For every fixed `e` and `ω`, `{(x, y) | excursionSignedRel e ω x y}` is Borel measurable. -/
theorem measurableSet_excursionSignedRel (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) :
    MeasurableSet {p : ℝ × ℝ | excursionSignedRel e ω p.1 p.2} :=
  measurableSet_excursionSignedRel_uncurry.preimage
    (show Measurable fun p : ℝ × ℝ ↦ ((e, ω), p) from measurable_const.prodMk (by fun_prop))

private lemma excursionSignedRel_irrefl (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) (x : ℝ) :
    ¬ excursionSignedRel e ω x x := by simp [excursionSignedRel_def]

private lemma excursionSignedRel_total_asym_on_Icc (e : C(unitInterval, ℝ)) (ω : ℕ → Bool)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≠ y) :
    (excursionSignedRel e ω x y ∧ ¬ excursionSignedRel e ω y x) ∨
      (excursionSignedRel e ω y x ∧ ¬ excursionSignedRel e ω x y) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt <;> rw [excursionSignedRel_def, excursionSignedRel_def]
  · simp only [hx, hy, and_self, ↓reduceIte, hlt, hlt.not_gt]
    cases excursionSign e ω (excursionLeftArgmin e x y) <;> simp
  · simp only [hx, hy, and_self, ↓reduceIte, hgt, hgt.not_gt]
    cases excursionSign e ω (excursionLeftArgmin e y x) <;> simp

private lemma not_three_cycle_ordered (e : C(unitInterval, ℝ)) (ω : ℕ → Bool)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 1) :
    ¬ (excursionSignedRel e ω a b ∧ excursionSignedRel e ω b c ∧ excursionSignedRel e ω c a) ∧
      ¬ (excursionSignedRel e ω c b ∧ excursionSignedRel e ω b a ∧ excursionSignedRel e ω a c) := by
  have hac := hab.trans hbc
  have ha_m : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, hac.le.trans hc⟩
  have hb_m : b ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hab.le, hbc.le.trans hc⟩
  have hc_m : c ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hac.le, hc⟩
  have htri := excursionLeftArgmin_trichotomy e ha hab.le hbc.le hc
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩ <;> rw [excursionSignedRel_def] at h1 h2 h3
  · simp only [ha_m, hb_m, hc_m, and_self, ↓reduceIte, hab, hbc, hac, hac.not_gt] at h1 h2 h3
    rcases htri with heq | heq <;> rw [heq] at h3 <;> simp [h1, h2] at h3
  · simp only [ha_m, hb_m, hc_m, and_self, ↓reduceIte, hab, hbc, hac, hab.not_gt, hbc.not_gt]
      at h1 h2 h3
    rcases htri with heq | heq <;> rw [heq] at h3 <;> simp [h1, h2] at h3

private lemma excursionSignedRel_trans_on_Icc (e : C(unitInterval, ℝ)) (ω : ℕ → Bool)
    {x y z : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hxy : excursionSignedRel e ω x y) (hyz : excursionSignedRel e ω y z) :
    excursionSignedRel e ω x z := by
  have hne_xy : x ≠ y := fun h ↦ excursionSignedRel_irrefl e ω x (h ▸ hxy)
  have hne_yz : y ≠ z := fun h ↦ excursionSignedRel_irrefl e ω y (h ▸ hyz)
  have hne_xz : x ≠ z := fun h ↦ by
    subst h; exact (excursionSignedRel_total_asym_on_Icc e ω hx hy hne_xy).elim
      (fun ⟨_, hn⟩ ↦ hn hyz) (fun ⟨_, hn⟩ ↦ hn hxy)
  by_contra hnot_xz
  have hzx := (excursionSignedRel_total_asym_on_Icc e ω hx hz hne_xz).elim
    (fun ⟨h, _⟩ ↦ absurd h hnot_xz) And.left
  rcases lt_or_gt_of_ne hne_xy with h1 | h1 <;> rcases lt_or_gt_of_ne hne_yz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hne_xz with h3 | h3
  · exact (not_three_cycle_ordered e ω hx.1 h1 h2 hz.2).1 ⟨hxy, hyz, hzx⟩
  · linarith
  · exact (not_three_cycle_ordered e ω hx.1 h3 h2 hy.2).2 ⟨hyz, hzx, hxy⟩
  · exact (not_three_cycle_ordered e ω hz.1 h3 h1 hy.2).1 ⟨hzx, hxy, hyz⟩
  · exact (not_three_cycle_ordered e ω hy.1 h1 h3 hz.2).2 ⟨hzx, hxy, hyz⟩
  · exact (not_three_cycle_ordered e ω hy.1 h2 h3 hx.2).1 ⟨hyz, hzx, hxy⟩
  · linarith
  · exact (not_three_cycle_ordered e ω hz.1 h2 h1 hx.2).2 ⟨hxy, hyz, hzx⟩

/-- **Deterministic continuum total-order property** of `excursionSignedRel e ω`. -/
theorem isAEContinuumTotalOrder_excursionSignedRel (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) :
    IsAEContinuumTotalOrder (excursionSignedRel e ω) := by
  have hmem : ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
    have h := Permuton.indep.ae_mem_Icc; rwa [Permuton.indep_def] at h
  rw [isAEContinuumTotalOrder_def]; refine ⟨measurableSet_excursionSignedRel e ω, ?_, ?_⟩
  · have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hne : ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure), p.1 ≠ p.2 := by
      rw [ae_iff, show {p : ℝ × ℝ | ¬ p.1 ≠ p.2} = {p | p.1 = p.2} by ext; simp,
        Measure.prod_apply hmeas]
      refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hmeas).aemeasurable).mpr
        (.of_forall fun x ↦ ?_)
      dsimp only; rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} by ext; simp [eq_comm],
        measure_singleton]; rfl
    filter_upwards [hmem, hne] with p hp hp_ne
    exact excursionSignedRel_total_asym_on_Icc e ω hp.1 hp.2 hp_ne
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem,
      Measure.quasiMeasurePreserving_snd.ae ae_mem_Icc_unitUniformMeasure] with t ht12 ht3
    exact excursionSignedRel_trans_on_Icc e ω ht12.1 ht12.2 ht3

/-! ### 4. Biased Brownian Separable Sample Map and Law -/

/-- Sample permuton induced via `Permuton.ofOrderRel` by `excursionSignedRel e ω`. -/
def biasedBrownianSeparableSample (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) : Permuton :=
  Permuton.ofOrderRel (excursionSignedRel e ω) (isAEContinuumTotalOrder_excursionSignedRel e ω)

/-- Definitional unfolding of `biasedBrownianSeparableSample`. -/
theorem biasedBrownianSeparableSample_def (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) :
    biasedBrownianSeparableSample e ω =
      Permuton.ofOrderRel (excursionSignedRel e ω)
        (isAEContinuumTotalOrder_excursionSignedRel e ω) := by rfl

/-- Underlying measure of `biasedBrownianSeparableSample e ω`. -/
@[simp, grind =]
theorem toMeasure_biasedBrownianSeparableSample (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) :
    (biasedBrownianSeparableSample e ω).toMeasure =
      graphMeasure (orderLevelFun (excursionSignedRel e ω)) := by
  rw [biasedBrownianSeparableSample_def, Permuton.toMeasure_ofOrderRel]

/-- Joint Borel measurability of `(e, ω) ↦ biasedBrownianSeparableSample e ω` into `Permuton`. -/
@[fun_prop]
theorem measurable_biasedBrownianSeparableSample :
    Measurable (fun ew : C(unitInterval, ℝ) × (ℕ → Bool) ↦
      biasedBrownianSeparableSample ew.1 ew.2) := by
  rw [Permuton.measurable_iff]
  have hrel' : MeasurableSet {r : ((C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ) × ℝ |
      excursionSignedRel r.1.1.1 r.1.1.2 r.2 r.1.2} :=
    measurableSet_excursionSignedRel_uncurry.preimage
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hlevel : Measurable (fun q : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ ↦
      orderLevelFun (excursionSignedRel q.1.1 q.1.2) q.2) := by
    simp_rw [orderLevelFun_def, measureReal_def]
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hrel')
  let Ψ : (C(unitInterval, ℝ) × (ℕ → Bool)) × ℝ → ℝ × ℝ :=
    fun q ↦ (q.2, orderLevelFun (excursionSignedRel q.1.1 q.1.2) q.2)
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  rw [show (fun ew : C(unitInterval, ℝ) × (ℕ → Bool) ↦
      (biasedBrownianSeparableSample ew.1 ew.2).toMeasure s) =
      fun ew ↦ unitUniformMeasure (Prod.mk ew ⁻¹' (Ψ ⁻¹' s)) from funext fun ⟨e, ω⟩ ↦ by
    rw [toMeasure_biasedBrownianSeparableSample, graphMeasure_def, Measure.map_apply
      (Measurable.prodMk (by fun_prop)
        (measurable_orderLevelFun (measurableSet_excursionSignedRel e ω))) hs]; rfl]
  exact measurable_measure_prodMk_left (hs.preimage (measurable_snd.prodMk hlevel))

/-- When all signs are `false`, `biasedBrownianSeparableSample e (fun _ ↦ false) = Permuton.id`. -/
@[simp]
theorem biasedBrownianSeparableSample_const_false (e : C(unitInterval, ℝ)) :
    biasedBrownianSeparableSample e (fun _ ↦ false) = Permuton.id := by
  have hrel : excursionSignedRel e (fun _ ↦ false) = ((· < ·) : ℝ → ℝ → Prop) := by
    ext x y; rw [excursionSignedRel_def]; simp only [excursionSign_const]
    by_cases hmem : x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn]
      rcases lt_trichotomy x y with h | rfl | h
      · simp [h]
      · simp
      · simp [h, h.not_gt]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
  apply Permuton.ext
  rw [toMeasure_biasedBrownianSeparableSample, hrel, graphMeasure_orderLevelFun_lt_eq_id]

/-- Negating every coin reflects `biasedBrownianSeparableSample e ω` vertically. -/
theorem biasedBrownianSeparableSample_not (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) :
    biasedBrownianSeparableSample e (fun k ↦ !(ω k)) =
      (biasedBrownianSeparableSample e ω).reflectSnd := by
  let R := excursionSignedRel e ω; let R' := excursionSignedRel e (fun k ↦ !(ω k))
  have hR : IsAEContinuumTotalOrder R := isAEContinuumTotalOrder_excursionSignedRel e ω
  have hmem : ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
    have h := Permuton.indep.ae_mem_Icc; rwa [Permuton.indep_def] at h
  have hae_not : ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure), R' p.1 p.2 ↔ ¬ R p.1 p.2 := by
    filter_upwards [hmem, hR.ae_total_asym] with ⟨x, y⟩ ⟨hx, hy⟩ htot
    have hxy : x ≠ y := by
      rintro rfl; rcases htot with ⟨h, _⟩ | ⟨h, _⟩ <;> exact excursionSignedRel_irrefl e ω x h
    have hrev : R' x y ↔ R y x := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · simp [R', R, excursionSignedRel_def, hx, hy, hlt, hlt.not_gt]
      · simp [R', R, excursionSignedRel_def, hx, hy, hgt, hgt.not_gt]
    rw [hrev]
    exact htot.elim (fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ absurd h h2, fun h ↦ absurd h1 h⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ h2, fun _ ↦ h1⟩)
  have hswap : MeasurePreserving Prod.swap (unitUniformMeasure.prod unitUniformMeasure)
      (unitUniformMeasure.prod unitUniformMeasure) := ⟨measurable_swap, Measure.prod_swap⟩
  have hae_level : orderLevelFun R' =ᵐ[unitUniformMeasure] fun t ↦ 1 - orderLevelFun R t := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hae_not)] with t ht
    have hset_ae : ({x : ℝ | R' x t} : Set ℝ) =ᵐ[unitUniformMeasure] ({x : ℝ | R x t})ᶜ :=
      ht.mono fun _ (hx : R' _ t ↔ ¬ R _ t) ↦ hx
    have hmR : MeasurableSet {x : ℝ | R x t} :=
      hR.measurableSet.preimage (measurable_id.prodMk measurable_const)
    rw [orderLevelFun_def, orderLevelFun_def, measureReal_congr hset_ae, measureReal_compl hmR,
      probReal_univ]
  apply Permuton.ext
  rw [toMeasure_biasedBrownianSeparableSample, Permuton.toMeasure_reflectSnd,
    toMeasure_biasedBrownianSeparableSample, graphMeasure_def, graphMeasure_def,
    Measure.map_map (by fun_prop) (Measurable.prodMk (by fun_prop)
      (measurable_orderLevelFun hR.measurableSet))]
  exact Measure.map_congr (hae_level.mono fun _ ht ↦ Prod.ext rfl ht)

/-- When all signs are `true`, the sample permuton is `Permuton.antiId`. -/
@[simp]
theorem biasedBrownianSeparableSample_const_true (e : C(unitInterval, ℝ)) :
    biasedBrownianSeparableSample e (fun _ ↦ true) = Permuton.antiId := by
  rw [show (fun _ : ℕ ↦ true) = (fun k : ℕ ↦ !((fun _ : ℕ ↦ false) k)) from rfl,
    biasedBrownianSeparableSample_not, biasedBrownianSeparableSample_const_false,
    Permuton.reflectSnd_id]

/-- Bernoulli probability measure `(1 - p) δ_false + p δ_true` on `Bool`. -/
def bernoulliSignMeasure (p : unitInterval) : Measure Bool :=
  ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac false +
    ENNReal.ofReal (p : ℝ) • Measure.dirac true

/-- Definitional unfolding of `bernoulliSignMeasure`. -/
theorem bernoulliSignMeasure_def (p : unitInterval) :
    bernoulliSignMeasure p = ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac false +
      ENNReal.ofReal (p : ℝ) • Measure.dirac true := by rfl

/-- `bernoulliSignMeasure p` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliSignMeasure (p : unitInterval) :
    IsProbabilityMeasure (bernoulliSignMeasure p) := ⟨by
  rw [bernoulliSignMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (unitInterval.one_sub_nonneg p) (unitInterval.nonneg p),
    sub_add_cancel, ENNReal.ofReal_one]⟩

/-- At `p = 0`, `bernoulliSignMeasure 0 = Measure.dirac false`. -/
@[simp]
theorem bernoulliSignMeasure_zero : bernoulliSignMeasure 0 = Measure.dirac false := by
  simp [bernoulliSignMeasure_def]

/-- At `p = 1`, `bernoulliSignMeasure 1 = Measure.dirac true`. -/
@[simp]
theorem bernoulliSignMeasure_one : bernoulliSignMeasure 1 = Measure.dirac true := by
  simp [bernoulliSignMeasure_def]

/-- Pushing `bernoulliSignMeasure p` forward along `Bool.not` yields
`bernoulliSignMeasure (unitInterval.symm p)`. -/
theorem map_not_bernoulliSignMeasure (p : unitInterval) :
    (bernoulliSignMeasure p).map Bool.not = bernoulliSignMeasure (unitInterval.symm p) := by
  have hm : Measurable Bool.not := fun _ _ ↦ trivial
  ext s hs; rw [Measure.map_apply hm hs, bernoulliSignMeasure_def, bernoulliSignMeasure_def,
    unitInterval.coe_symm_eq, sub_sub_cancel, add_apply, add_apply, smul_apply, smul_apply,
    smul_apply, smul_apply, Measure.dirac_apply' _ (hs.preimage hm),
    Measure.dirac_apply' _ (hs.preimage hm), Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;> simp [hf, ht, add_comm]

/-- Countable product law `Measure.infinitePi (fun _ : ℕ ↦ bernoulliSignMeasure p)`. -/
def bernoulliSeqMeasure (p : unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliSignMeasure p)

/-- Definitional unfolding of `bernoulliSeqMeasure`. -/
theorem bernoulliSeqMeasure_def (p : unitInterval) :
    bernoulliSeqMeasure p = Measure.infinitePi (fun _ : ℕ ↦ bernoulliSignMeasure p) := by rfl

/-- `bernoulliSeqMeasure p` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliSeqMeasure (p : unitInterval) :
    IsProbabilityMeasure (bernoulliSeqMeasure p) := by rw [bernoulliSeqMeasure_def]; infer_instance

/-- At `p = 0`, `bernoulliSeqMeasure 0 = Measure.dirac (fun _ ↦ false)`. -/
@[simp] theorem bernoulliSeqMeasure_zero : bernoulliSeqMeasure 0 = Measure.dirac (fun _ ↦ false) :=
  by rw [bernoulliSeqMeasure_def]; simp

/-- At `p = 1`, `bernoulliSeqMeasure 1 = Measure.dirac (fun _ ↦ true)`. -/
@[simp] theorem bernoulliSeqMeasure_one : bernoulliSeqMeasure 1 = Measure.dirac (fun _ ↦ true) :=
  by rw [bernoulliSeqMeasure_def]; simp

/-- Flipping every coin in `bernoulliSeqMeasure p` yields `bernoulliSeqMeasure (symm p)`. -/
theorem map_not_bernoulliSeqMeasure (p : unitInterval) :
    (bernoulliSeqMeasure p).map (fun ω k ↦ !(ω k)) =
      bernoulliSeqMeasure (unitInterval.symm p) := by
  rw [bernoulliSeqMeasure_def, bernoulliSeqMeasure_def]
  exact (Measure.infinitePi_map_pi (f := fun _ : ℕ ↦ Bool.not)
    (fun _ : ℕ ↦ bernoulliSignMeasure p)
    (fun _ _ _ ↦ trivial)).trans (by simp_rw [map_not_bernoulliSignMeasure])

/-- **Biased Brownian separable permuton law** `biasedBrownianSeparablePermutonLaw p`. -/
def biasedBrownianSeparablePermutonLaw (p : unitInterval) : Measure Permuton :=
  (stdBrownianExcursionMeasure.toMeasure.prod (bernoulliSeqMeasure p)).map
    (fun ew ↦ biasedBrownianSeparableSample ew.1 ew.2)

/-- Definitional unfolding of `biasedBrownianSeparablePermutonLaw`. -/
theorem biasedBrownianSeparablePermutonLaw_def (p : unitInterval) :
    biasedBrownianSeparablePermutonLaw p =
      (stdBrownianExcursionMeasure.toMeasure.prod (bernoulliSeqMeasure p)).map
        (fun ew ↦ biasedBrownianSeparableSample ew.1 ew.2) := by rfl

/-- `biasedBrownianSeparablePermutonLaw p` is a probability measure on `Permuton`. -/
instance instIsProbabilityMeasureBiasedBrownianSeparablePermutonLaw (p : unitInterval) :
    IsProbabilityMeasure (biasedBrownianSeparablePermutonLaw p) := ⟨by
  rw [biasedBrownianSeparablePermutonLaw_def,
    Measure.map_apply measurable_biasedBrownianSeparableSample MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- **Vertical reflection symmetry** of `biasedBrownianSeparablePermutonLaw`. -/
theorem map_reflectSnd_biasedBrownianSeparablePermutonLaw (p : unitInterval) :
    (biasedBrownianSeparablePermutonLaw p).map Permuton.reflectSnd =
      biasedBrownianSeparablePermutonLaw (unitInterval.symm p) := by
  have hm_not : Measurable (fun ω : ℕ → Bool ↦ fun k : ℕ ↦ !(ω k)) :=
    Measurable.of_eval fun k ↦ (show Measurable Bool.not from fun _ _ ↦ trivial).comp
      (measurable_pi_apply k)
  rw [biasedBrownianSeparablePermutonLaw_def, biasedBrownianSeparablePermutonLaw_def,
    Measure.map_map Permuton.measurable_reflectSnd measurable_biasedBrownianSeparableSample,
    show (Permuton.reflectSnd ∘ fun ew : C(unitInterval, ℝ) × (ℕ → Bool) ↦
      biasedBrownianSeparableSample ew.1 ew.2) = (fun ew ↦ biasedBrownianSeparableSample ew.1 ew.2)
      ∘ Prod.map _root_.id (fun ω k ↦ !(ω k)) from
      funext fun ⟨e, ω⟩ ↦ (biasedBrownianSeparableSample_not e ω).symm,
    ← Measure.map_map measurable_biasedBrownianSeparableSample (measurable_id.prodMap hm_not),
    ← Measure.map_prod_map _ _ measurable_id hm_not, Measure.map_id, map_not_bernoulliSeqMeasure]

/-- At `p = 0`, `biasedBrownianSeparablePermutonLaw 0` is the Dirac mass at `Permuton.id`. -/
@[simp] theorem biasedBrownianSeparablePermutonLaw_zero :
    biasedBrownianSeparablePermutonLaw 0 = Measure.dirac Permuton.id := by
  rw [biasedBrownianSeparablePermutonLaw_def, bernoulliSeqMeasure_zero, Measure.prod_dirac,
    Measure.map_map measurable_biasedBrownianSeparableSample measurable_prodMk_right,
    show ((fun ew : C(unitInterval, ℝ) × (ℕ → Bool) ↦ biasedBrownianSeparableSample ew.1 ew.2) ∘
      fun e ↦ (e, fun _ : ℕ ↦ false)) = fun _ ↦ Permuton.id from
      funext fun e ↦ biasedBrownianSeparableSample_const_false e,
    Measure.map_const, measure_univ, one_smul]

/-- At `p = 1`, `biasedBrownianSeparablePermutonLaw 1` is the Dirac mass at `Permuton.antiId`. -/
@[simp] theorem biasedBrownianSeparablePermutonLaw_one :
    biasedBrownianSeparablePermutonLaw 1 = Measure.dirac Permuton.antiId := by
  rw [show (1 : unitInterval) = unitInterval.symm 0 by simp,
    ← map_reflectSnd_biasedBrownianSeparablePermutonLaw, biasedBrownianSeparablePermutonLaw_zero,
    Measure.map_dirac' Permuton.measurable_reflectSnd Permuton.id, Permuton.reflectSnd_id]

/-! ### 5. Almost-Everywhere Measure-Preserving Bijections and Maazoun's Rescaling Operator -/

/-- A Borel function `f : ℝ → ℝ` is an **almost-everywhere measure-preserving bijection** on
`[0, 1]` when it preserves `unitUniformMeasure` and is injective outside a Borel null set. -/
def IsAEMeasurePreservingBijection (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ MeasurePreserving f unitUniformMeasure unitUniformMeasure ∧
    ∃ N : Set ℝ, MeasurableSet N ∧ unitUniformMeasure N = 0 ∧ Set.InjOn f (Set.Icc (0 : ℝ) 1 \ N)

/-- Definitional unfolding of `IsAEMeasurePreservingBijection`. -/
theorem isAEMeasurePreservingBijection_def (f : ℝ → ℝ) :
    IsAEMeasurePreservingBijection f ↔
      Measurable f ∧ MeasurePreserving f unitUniformMeasure unitUniformMeasure ∧
        ∃ N : Set ℝ, MeasurableSet N ∧ unitUniformMeasure N = 0 ∧
          Set.InjOn f (Set.Icc (0 : ℝ) 1 \ N) := by rfl

/-- Measurability extracted from `IsAEMeasurePreservingBijection`. -/
theorem IsAEMeasurePreservingBijection.measurable {f : ℝ → ℝ}
    (hf : IsAEMeasurePreservingBijection f) : Measurable f := hf.1

/-- `MeasurePreserving` extracted from `IsAEMeasurePreservingBijection`. -/
theorem IsAEMeasurePreservingBijection.measurePreserving {f : ℝ → ℝ}
    (hf : IsAEMeasurePreservingBijection f) :
    MeasurePreserving f unitUniformMeasure unitUniformMeasure := hf.2.1

/-- Almost-everywhere injectivity witness extracted from `IsAEMeasurePreservingBijection`. -/
theorem IsAEMeasurePreservingBijection.exists_null_injOn {f : ℝ → ℝ}
    (hf : IsAEMeasurePreservingBijection f) :
    ∃ N : Set ℝ, MeasurableSet N ∧ unitUniformMeasure N = 0 ∧
      Set.InjOn f (Set.Icc (0 : ℝ) 1 \ N) := hf.2.2

/-- The identity map `id : ℝ → ℝ` is an almost-everywhere measure-preserving bijection. -/
theorem isAEMeasurePreservingBijection_id : IsAEMeasurePreservingBijection _root_.id :=
  ⟨measurable_id, MeasurePreserving.id unitUniformMeasure,
    ⟨∅, MeasurableSet.empty, measure_empty, injective_id.injOn⟩⟩

/-- Reflection `x ↦ 1 - x` is an almost-everywhere measure-preserving bijection. -/
theorem isAEMeasurePreservingBijection_one_sub :
    IsAEMeasurePreservingBijection (fun x : ℝ ↦ 1 - x) :=
  ⟨by fun_prop, ⟨by fun_prop, Permuton.unitUniformMeasure_map_one_sub⟩,
    ⟨∅, MeasurableSet.empty, measure_empty,
      Function.Injective.injOn fun _ _ (h : 1 - _ = 1 - _) ↦ by linarith⟩⟩

/-- Maazoun's outer split map `θ₀(Δ, (X₀, Y₀), (x, y))`. -/
def maazounTheta0 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Δ 0 * p.1 + (1 - Δ 0) * (if z₀.1 < p.1 then 1 else 0),
    Δ 0 * p.2 + (1 - Δ 0) * (if z₀.2 < p.2 then 1 else 0))

/-- Definitional unfolding of `maazounTheta0`. -/
@[simp, grind =]
theorem maazounTheta0_apply (Δ : Fin 3 → ℝ) (z₀ p : ℝ × ℝ) :
    maazounTheta0 Δ z₀ p =
      (Δ 0 * p.1 + (1 - Δ 0) * (if z₀.1 < p.1 then 1 else 0),
        Δ 0 * p.2 + (1 - Δ 0) * (if z₀.2 < p.2 then 1 else 0)) := by rfl

/-- Maazoun's first interior subsquare affine map `θ₁(Δ, (X₀, Y₀), β, (x, y))`. -/
def maazounTheta1 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Δ 1 * p.1 + Δ 0 * z₀.1, Δ 1 * p.2 + Δ 0 * z₀.2 + Δ 2 * (if β then 1 else 0))

/-- Definitional unfolding of `maazounTheta1`. -/
@[simp, grind =]
theorem maazounTheta1_apply (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) (p : ℝ × ℝ) :
    maazounTheta1 Δ z₀ β p =
      (Δ 1 * p.1 + Δ 0 * z₀.1, Δ 1 * p.2 + Δ 0 * z₀.2 + Δ 2 * (if β then 1 else 0)) := by rfl

/-- Maazoun's second interior subsquare affine map `θ₂(Δ, (X₀, Y₀), β, (x, y))`. -/
def maazounTheta2 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Δ 2 * p.1 + Δ 0 * z₀.1 + Δ 1, Δ 2 * p.2 + Δ 0 * z₀.2 + Δ 1 * (if β then 0 else 1))

/-- Definitional unfolding of `maazounTheta2`. -/
@[simp, grind =]
theorem maazounTheta2_apply (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) (p : ℝ × ℝ) :
    maazounTheta2 Δ z₀ β p =
      (Δ 2 * p.1 + Δ 0 * z₀.1 + Δ 1, Δ 2 * p.2 + Δ 0 * z₀.2 + Δ 1 * (if β then 0 else 1)) := by
  rfl

/-- Composition measurability rule for `maazounTheta0`. -/
@[fun_prop]
theorem Measurable.maazounTheta0 {Ω : Type*} [MeasurableSpace Ω]
    {fΔ : Ω → Fin 3 → ℝ} {fz fp : Ω → ℝ × ℝ}
    (hΔ : Measurable fΔ) (hz : Measurable fz) (hp : Measurable fp) :
    Measurable (fun ω ↦ ProbabilityTheory.maazounTheta0 (fΔ ω) (fz ω) (fp ω)) := by
  have hind1 : Measurable (fun ω ↦ if (fz ω).1 < (fp ω).1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
      measurable_const measurable_const
  have hind2 : Measurable (fun ω ↦ if (fz ω).2 < (fp ω).2 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
      measurable_const measurable_const
  exact Measurable.prodMk
    (Measurable.add (by fun_prop) (Measurable.mul (by fun_prop) hind1))
    (Measurable.add (by fun_prop) (Measurable.mul (by fun_prop) hind2))

/-- Borel measurability of `maazounTheta0 Δ z₀`. -/
@[fun_prop]
theorem measurable_maazounTheta0 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) :
    Measurable (maazounTheta0 Δ z₀) := by fun_prop

/-- Composition measurability rule for `maazounTheta1`. -/
@[fun_prop]
theorem Measurable.maazounTheta1 {Ω : Type*} [MeasurableSpace Ω]
    {fΔ : Ω → Fin 3 → ℝ} {fz : Ω → ℝ × ℝ} {fβ : Ω → Bool} {fp : Ω → ℝ × ℝ}
    (hΔ : Measurable fΔ) (hz : Measurable fz) (hβ : Measurable fβ) (hp : Measurable fp) :
    Measurable (fun ω ↦ ProbabilityTheory.maazounTheta1 (fΔ ω) (fz ω) (fβ ω) (fp ω)) := by
  have hb : Measurable (fun ω ↦ if fβ ω then (1 : ℝ) else 0) :=
    (show Measurable fun β : Bool ↦ if β then (1 : ℝ) else 0 from fun _ _ ↦ trivial).comp hβ
  exact Measurable.prodMk (by fun_prop)
    (Measurable.add (by fun_prop) (Measurable.mul (by fun_prop) hb))

/-- Borel measurability of `maazounTheta1 Δ z₀ β`. -/
@[fun_prop]
theorem measurable_maazounTheta1 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) :
    Measurable (maazounTheta1 Δ z₀ β) := by fun_prop

/-- Composition measurability rule for `maazounTheta2`. -/
@[fun_prop]
theorem Measurable.maazounTheta2 {Ω : Type*} [MeasurableSpace Ω]
    {fΔ : Ω → Fin 3 → ℝ} {fz : Ω → ℝ × ℝ} {fβ : Ω → Bool} {fp : Ω → ℝ × ℝ}
    (hΔ : Measurable fΔ) (hz : Measurable fz) (hβ : Measurable fβ) (hp : Measurable fp) :
    Measurable (fun ω ↦ ProbabilityTheory.maazounTheta2 (fΔ ω) (fz ω) (fβ ω) (fp ω)) := by
  have hb : Measurable (fun ω ↦ if fβ ω then (0 : ℝ) else 1) :=
    (show Measurable fun β : Bool ↦ if β then (0 : ℝ) else 1 from fun _ _ ↦ trivial).comp hβ
  exact Measurable.prodMk (by fun_prop)
    (Measurable.add (by fun_prop) (Measurable.mul (by fun_prop) hb))

/-- Borel measurability of `maazounTheta2 Δ z₀ β`. -/
@[fun_prop]
theorem measurable_maazounTheta2 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) :
    Measurable (maazounTheta2 Δ z₀ β) := by fun_prop

/-- **Maazoun's three-piece rescaled measure** `Δ₀ (θ₀)_* μ₀ + Δ₁ (θ₁)_* μ₁ + Δ₂ (θ₂)_* μ₂`. -/
def maazounRescaleMeasure (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool)
    (μ₀ μ₁ μ₂ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (Δ 0) • μ₀.map (maazounTheta0 Δ z₀) +
    ENNReal.ofReal (Δ 1) • μ₁.map (maazounTheta1 Δ z₀ β) +
    ENNReal.ofReal (Δ 2) • μ₂.map (maazounTheta2 Δ z₀ β)

/-- Definitional unfolding of `maazounRescaleMeasure`. -/
theorem maazounRescaleMeasure_def (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool)
    (μ₀ μ₁ μ₂ : Measure (ℝ × ℝ)) :
    maazounRescaleMeasure Δ z₀ β μ₀ μ₁ μ₂ =
      ENNReal.ofReal (Δ 0) • μ₀.map (maazounTheta0 Δ z₀) +
        ENNReal.ofReal (Δ 1) • μ₁.map (maazounTheta1 Δ z₀ β) +
        ENNReal.ofReal (Δ 2) • μ₂.map (maazounTheta2 Δ z₀ β) := by rfl

private lemma affine_map_Iic_mass {d shift t : ℝ} (hd : 0 ≤ d) :
    (ENNReal.ofReal d • unitUniformMeasure.map (fun x ↦ d * x + shift)) (Set.Iic t) =
      ENNReal.ofReal (max 0 (min (t - shift) d)) := by
  rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) measurableSet_Iic]
  rcases hd.eq_or_lt with rfl | hd_pos
  · simp
  · have hpre : (fun x : ℝ ↦ d * x + shift) ⁻¹' Set.Iic t = Set.Iic ((t - shift) / d) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀ hd_pos]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hpre, ← ofReal_measureReal, measureReal_Iic_unitUniformMeasure, ← ENNReal.ofReal_mul hd]
    congr 1; rw [mul_max_of_nonneg _ _ hd, mul_zero, mul_min_of_nonneg _ _ hd,
      mul_div_cancel₀ _ hd_pos.ne', mul_one]

private lemma split_map_Iic_mass {d₀ u₀ t : ℝ} (hd₀ : 0 ≤ d₀) (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) :
    (ENNReal.ofReal d₀ • unitUniformMeasure.map
      (fun x ↦ d₀ * x + (1 - d₀) * (if u₀ < x then 1 else 0))) (Set.Iic t) =
      ENNReal.ofReal (max 0 (min t (d₀ * u₀)) +
        max 0 (min (t - (d₀ * u₀ + (1 - d₀))) (d₀ * (1 - u₀)))) := by
  have hm : Measurable (fun x : ℝ ↦ d₀ * x + (1 - d₀) * (if u₀ < x then 1 else 0)) :=
    Measurable.add (by fun_prop)
      (measurable_const.mul (Measurable.ite measurableSet_Ioi measurable_const measurable_const))
  rw [smul_apply, smul_eq_mul, Measure.map_apply hm measurableSet_Iic]
  rcases hd₀.eq_or_lt with rfl | hd₀_pos
  · simp
  · let A := (fun x : ℝ ↦ d₀ * x + (1 - d₀) * (if u₀ < x then 1 else 0)) ⁻¹' Set.Iic t
    have hA : MeasurableSet A := measurableSet_Iic.preimage hm
    have hpart : A ∩ Set.Icc (0 : ℝ) 1 = (A ∩ Set.Icc 0 u₀) ∪ (A ∩ Set.Ioc u₀ 1) := by
      rw [← Set.inter_union_distrib_left, Set.Icc_union_Ioc_eq_Icc hu₀.1 hu₀.2]
    have h1 : A ∩ Set.Icc 0 u₀ = Set.Icc 0 (min (t / d₀) u₀) := by
      ext x; simp only [A, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc,
        le_min_iff]
      refine ⟨fun ⟨hx, hx0, hxu⟩ ↦ ?_, fun ⟨hx0, hxt, hxu⟩ ↦ ⟨?_, hx0, hxu⟩⟩
      · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hxu.not_gt, mul_zero, add_zero] at hx
        exact ⟨hx0, (le_div_iff₀ hd₀_pos).mpr (mul_comm d₀ x ▸ hx), hxu⟩
      · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hxu.not_gt, mul_zero, add_zero]
        linarith [(le_div_iff₀ hd₀_pos).mp hxt]
    have h2 : A ∩ Set.Ioc u₀ 1 = Set.Ioc u₀ (min ((t - (1 - d₀)) / d₀) 1) := by
      ext x; simp only [A, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
        le_min_iff]
      refine ⟨fun ⟨hx, hux, hx1⟩ ↦ ?_, fun ⟨hux, hxt, hx1⟩ ↦ ⟨?_, hux, hx1⟩⟩
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hux hnot, mul_one] at hx
        exact ⟨hux, (le_div_iff₀ hd₀_pos).mpr (by linarith), hx1⟩
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hux hnot, mul_one]
        linarith [(le_div_iff₀ hd₀_pos).mp hxt]
    have hv : ∀ r : ℝ, ENNReal.ofReal r = ENNReal.ofReal (max 0 r) := fun r ↦
      (le_or_gt 0 r).elim (fun h ↦ by rw [max_eq_right h])
        (fun h ↦ by rw [ENNReal.ofReal_eq_zero.mpr h.le, max_eq_left h.le, ENNReal.ofReal_zero])
    have hdisj : Disjoint (A ∩ Set.Icc 0 u₀) (A ∩ Set.Ioc u₀ 1) :=
      Set.disjoint_left.mpr fun _ ⟨_, _, a⟩ ⟨_, b, _⟩ ↦ b.not_ge a
    rw [unitUniformMeasure_def, Measure.restrict_apply hA, hpart,
      measure_union hdisj (hA.inter measurableSet_Ioc), h1, h2, Real.volume_Icc, Real.volume_Ioc,
      sub_zero, hv (min (t / d₀) u₀), hv (min ((t - (1 - d₀)) / d₀) 1 - u₀),
      ← ENNReal.ofReal_add (le_max_left 0 _) (le_max_left 0 _), ← ENNReal.ofReal_mul hd₀]
    congr 1
    have hsub : min ((t - (1 - d₀)) / d₀) 1 - u₀ =
        min ((t - (d₀ * u₀ + (1 - d₀))) / d₀) (1 - u₀) := by
      rw [← min_sub_sub_right]; congr 1; field_simp [hd₀_pos.ne']; ring
    rw [mul_add, mul_max_of_nonneg _ _ hd₀, mul_zero, mul_min_of_nonneg _ _ hd₀,
      mul_div_cancel₀ _ hd₀_pos.ne', hsub, mul_max_of_nonneg _ _ hd₀, mul_zero,
      mul_min_of_nonneg _ _ hd₀, mul_div_cancel₀ _ hd₀_pos.ne']

private lemma clamp_telescope {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    max 0 (min t a) + max 0 (min (t - a) (b - a)) = max 0 (min t b) := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [min_eq_left (ht0.trans ha), max_eq_left ht0, min_eq_left (by linarith),
      max_eq_left (by linarith), min_eq_left (ht0.trans (ha.trans hab)), max_eq_left ht0, add_zero]
  · rcases le_or_gt t a with hta | hta
    · rw [min_eq_left hta, max_eq_right ht0.le, min_eq_left (by linarith),
        max_eq_left (by linarith), min_eq_left (hta.trans hab), max_eq_right ht0.le, add_zero]
    · rcases le_or_gt t b with htb | htb
      · rw [min_eq_right hta.le, max_eq_right ha, min_eq_left (by linarith),
          max_eq_right (by linarith), min_eq_left htb, max_eq_right ht0.le]; ring
      · rw [min_eq_right hta.le, max_eq_right ha, min_eq_right (by linarith),
          max_eq_right (sub_nonneg.mpr hab), min_eq_right htb.le, max_eq_right (ha.trans hab)]; ring

/-- **One-dimensional marginal identity** for Maazoun's three-piece split/affine partition of
`[0, 1]`. -/
theorem maazoun_1d_marginal {d₀ d₁ d₂ u₀ : ℝ}
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hsum : d₀ + d₁ + d₂ = 1)
    (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal d₀ • unitUniformMeasure.map
        (fun x ↦ d₀ * x + (1 - d₀) * (if u₀ < x then 1 else 0)) +
      ENNReal.ofReal d₁ • unitUniformMeasure.map (fun x ↦ d₁ * x + d₀ * u₀) +
      ENNReal.ofReal d₂ • unitUniformMeasure.map (fun x ↦ d₂ * x + (d₀ * u₀ + d₁)) =
      unitUniformMeasure := by
  have hm0 : Measurable (fun x : ℝ ↦ d₀ * x + (1 - d₀) * (if u₀ < x then 1 else 0)) :=
    Measurable.add (by fun_prop)
      (measurable_const.mul (Measurable.ite measurableSet_Ioi measurable_const measurable_const))
  let ν := ENNReal.ofReal d₀ • unitUniformMeasure.map
      (fun x ↦ d₀ * x + (1 - d₀) * (if u₀ < x then 1 else 0)) +
    ENNReal.ofReal d₁ • unitUniformMeasure.map (fun x ↦ d₁ * x + d₀ * u₀) +
    ENNReal.ofReal d₂ • unitUniformMeasure.map (fun x ↦ d₂ * x + (d₀ * u₀ + d₁))
  have _ : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, smul_eq_mul, Measure.map_apply hm0 MeasurableSet.univ,
      Measure.map_apply (by fun_prop : Measurable fun x ↦ d₁ * x + d₀ * u₀) MeasurableSet.univ,
      Measure.map_apply (by fun_prop : Measurable fun x ↦ d₂ * x + (d₀ * u₀ + d₁))
        MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hd₀ hd₁, ← ENNReal.ofReal_add (add_nonneg hd₀ hd₁) hd₂, hsum,
      ENNReal.ofReal_one]⟩
  refine Measure.ext_of_Iic ν unitUniformMeasure fun t ↦ ?_
  simp only [ν, add_apply]
  rw [split_map_Iic_mass hd₀ hu₀, affine_map_Iic_mass hd₁, affine_map_Iic_mass hd₂,
    ← ofReal_measureReal, measureReal_Iic_unitUniformMeasure,
    ← ENNReal.ofReal_add (by positivity) (le_max_left 0 _),
    ← ENNReal.ofReal_add (by positivity) (le_max_left 0 _)]
  congr 1; set a := d₀ * u₀; set b := a + d₁; set c := b + d₂
  have ha : 0 ≤ a := mul_nonneg hd₀ hu₀.1
  have hab : a ≤ b := by linarith
  have hbc : b ≤ c := by linarith
  have hc1 : c ≤ 1 := by dsimp [a, b, c]; nlinarith [hu₀.2]
  rw [show a + (1 - d₀) = c by dsimp [a, b, c]; linarith,
    show d₀ * (1 - u₀) = 1 - c by dsimp [a, b, c]; linarith,
    show d₁ = b - a by dsimp [b]; ring, show d₂ = c - b by dsimp [c]; ring,
    show (max 0 (min t a) + max 0 (min (t - c) (1 - c))) +
      max 0 (min (t - a) (b - a)) + max 0 (min (t - b) (c - b)) =
      ((max 0 (min t a) + max 0 (min (t - a) (b - a))) +
        max 0 (min (t - b) (c - b))) + max 0 (min (t - c) (1 - c)) by ring,
    clamp_telescope ha hab, clamp_telescope (ha.trans hab) hbc,
    clamp_telescope ((ha.trans hab).trans hbc) hc1]

private lemma fst_map_prodMap (μ : Permuton) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (μ.toMeasure.map (Prod.map f g)).fst = unitUniformMeasure.map f := by
  rw [Measure.fst, Measure.map_map measurable_fst (hf.prodMap hg)]
  exact (Measure.map_map hf measurable_fst).symm.trans (congrArg (Measure.map f) μ.fst_toMeasure)

private lemma snd_map_prodMap (μ : Permuton) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (μ.toMeasure.map (Prod.map f g)).snd = unitUniformMeasure.map g := by
  rw [Measure.snd, Measure.map_map measurable_snd (hf.prodMap hg)]
  exact (Measure.map_map hg measurable_snd).symm.trans (congrArg (Measure.map g) μ.snd_toMeasure)

/-- **Permuton preservation of `maazounRescaleMeasure`** on the valid simplex/unit-square locus. -/
theorem isPermuton_maazounRescaleMeasure {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (β : Bool) (μ₀ μ₁ μ₂ : Permuton) :
    IsPermuton (maazounRescaleMeasure Δ z₀ β μ₀.toMeasure μ₁.toMeasure μ₂.toMeasure) := by
  have hsum3 : Δ 0 + Δ 1 + Δ 2 = 1 := by simpa [Fin.sum_univ_three] using hΔ_sum
  have hm_eta0 : ∀ u : ℝ,
      Measurable (fun x : ℝ ↦ Δ 0 * x + (1 - Δ 0) * (if u < x then 1 else 0)) := fun u ↦
    Measurable.add (by fun_prop)
      (measurable_const.mul (Measurable.ite measurableSet_Ioi measurable_const measurable_const))
  have hfst : ∀ (a₀ a₁ a₂ : ℝ≥0∞) (m₀ m₁ m₂ : Measure (ℝ × ℝ)),
      (a₀ • m₀ + a₁ • m₁ + a₂ • m₂).fst = a₀ • m₀.fst + a₁ • m₁.fst + a₂ • m₂.fst :=
    fun _ _ _ _ _ _ ↦ by ext s hs; simp [Measure.fst, Measure.map_apply measurable_fst hs]
  have hsnd : ∀ (a₀ a₁ a₂ : ℝ≥0∞) (m₀ m₁ m₂ : Measure (ℝ × ℝ)),
      (a₀ • m₀ + a₁ • m₁ + a₂ • m₂).snd = a₀ • m₀.snd + a₁ • m₁.snd + a₂ • m₂.snd :=
    fun _ _ _ _ _ _ ↦ by ext s hs; simp [Measure.snd, Measure.map_apply measurable_snd hs]
  have hθ0 : maazounTheta0 Δ z₀ = Prod.map
      (fun x ↦ Δ 0 * x + (1 - Δ 0) * (if z₀.1 < x then 1 else 0))
      (fun y ↦ Δ 0 * y + (1 - Δ 0) * (if z₀.2 < y then 1 else 0)) := rfl
  have hθ1 : maazounTheta1 Δ z₀ β = Prod.map (fun x ↦ Δ 1 * x + Δ 0 * z₀.1)
      (fun y ↦ Δ 1 * y + Δ 0 * z₀.2 + Δ 2 * (if β then 1 else 0)) := rfl
  have hθ2 : maazounTheta2 Δ z₀ β = Prod.map (fun x ↦ Δ 2 * x + (Δ 0 * z₀.1 + Δ 1))
      (fun y ↦ Δ 2 * y + Δ 0 * z₀.2 + Δ 1 * (if β then 0 else 1)) :=
    funext fun _ ↦ Prod.ext (by simp [maazounTheta2, add_assoc]) rfl
  rw [isPermuton_iff, maazounRescaleMeasure_def, hfst, hsnd, hθ0, hθ1, hθ2,
    fst_map_prodMap μ₀ (hm_eta0 z₀.1) (hm_eta0 z₀.2),
    fst_map_prodMap μ₁ (by fun_prop) (by fun_prop), fst_map_prodMap μ₂ (by fun_prop) (by fun_prop),
    snd_map_prodMap μ₀ (hm_eta0 z₀.1) (hm_eta0 z₀.2),
    snd_map_prodMap μ₁ (by fun_prop) (by fun_prop), snd_map_prodMap μ₂ (by fun_prop) (by fun_prop)]
  refine ⟨maazoun_1d_marginal (hΔ_nonneg 0) (hΔ_nonneg 1) (hΔ_nonneg 2) hsum3 hz₀.1, ?_⟩
  cases β
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, mul_one,
      show (fun y : ℝ ↦ Δ 2 * y + Δ 0 * z₀.2 + Δ 1) = fun y ↦ Δ 2 * y + (Δ 0 * z₀.2 + Δ 1) from
        funext fun _ ↦ by ring]
    exact maazoun_1d_marginal (hΔ_nonneg 0) (hΔ_nonneg 1) (hΔ_nonneg 2) hsum3 hz₀.2
  · simp only [↓reduceIte, mul_one, mul_zero, add_zero,
      show (fun y : ℝ ↦ Δ 1 * y + Δ 0 * z₀.2 + Δ 2) = fun y ↦ Δ 1 * y + (Δ 0 * z₀.2 + Δ 2) from
        funext fun _ ↦ by ring]
    rw [add_right_comm]
    exact maazoun_1d_marginal (hΔ_nonneg 0) (hΔ_nonneg 2) (hΔ_nonneg 1) (by linarith) hz₀.2

/-- Bundled **Maazoun rescaling operator** on `Permuton`. -/
def maazounRescalePermuton (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool)
    (μ₀ μ₁ μ₂ : Permuton) : Permuton := by
  classical
  exact if h : (∀ i, 0 ≤ Δ i) ∧ ∑ i, Δ i = 1 ∧ z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 then
      ⟨maazounRescaleMeasure Δ z₀ β μ₀.toMeasure μ₁.toMeasure μ₂.toMeasure,
        isPermuton_maazounRescaleMeasure h.1 h.2.1 h.2.2 β μ₀ μ₁ μ₂⟩
    else Permuton.id

/-- On the valid locus, `(maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure` equals
`maazounRescaleMeasure Δ z₀ β μ₀.toMeasure μ₁.toMeasure μ₂.toMeasure`. -/
@[grind =]
theorem toMeasure_maazounRescalePermuton_of_valid {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (β : Bool) (μ₀ μ₁ μ₂ : Permuton) :
    (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure =
      maazounRescaleMeasure Δ z₀ β μ₀.toMeasure μ₁.toMeasure μ₂.toMeasure := by
  classical unfold maazounRescalePermuton; split_ifs with hv
  · rfl
  · exact absurd ⟨hΔ_nonneg, hΔ_sum, hz₀⟩ hv

/-- Off the valid locus, `maazounRescalePermuton` equals `Permuton.id`. -/
theorem maazounRescalePermuton_of_invalid {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (h : ¬ ((∀ i, 0 ≤ Δ i) ∧ ∑ i, Δ i = 1 ∧ z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (β : Bool) (μ₀ μ₁ μ₂ : Permuton) :
    maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂ = Permuton.id := by
  classical simp only [maazounRescalePermuton, h, ↓reduceDIte]

private lemma measurable_permuton_map_family {Ω : Type*} [MeasurableSpace Ω]
    {ν : Ω → Permuton} (hν : Measurable ν) {F : Ω × (ℝ × ℝ) → ℝ × ℝ} (hF : Measurable F) :
    Measurable (fun ω : Ω ↦ (ν ω).toMeasure.map (fun p ↦ F (ω, p))) := by
  let κ : Kernel Ω (ℝ × ℝ) := ⟨fun ω ↦ (ν ω).toMeasure, Permuton.measurable_toMeasure.comp hν⟩
  have _ : IsMarkovKernel κ := ⟨fun ω ↦ (ν ω).instIsProbabilityMeasure⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun ω : Ω ↦ ((ν ω).toMeasure.map (fun p ↦ F (ω, p))) s) =
      fun ω ↦ κ ω (Prod.mk ω ⁻¹' (F ⁻¹' s)) := funext fun ω ↦ by
    have hmF : Measurable (fun p : ℝ × ℝ ↦ F (ω, p)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hmF hs]; rfl
  rw [heq]
  exact Kernel.measurable_kernel_prodMk_left (hs.preimage hF)

private lemma measurable_smul_measure_family {Ω : Type*} [MeasurableSpace Ω]
    {c : Ω → ℝ≥0∞} (hc : Measurable c) {m : Ω → Measure (ℝ × ℝ)} (hm : Measurable m) :
    Measurable (fun ω : Ω ↦ c ω • m ω) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [smul_apply, smul_eq_mul]; exact hc.mul ((Measure.measurable_coe hs).comp hm)

/-- Joint measurability composition rule for `maazounRescalePermuton`. -/
@[fun_prop]
theorem Measurable.maazounRescalePermuton {Ω : Type*} [MeasurableSpace Ω]
    {fΔ : Ω → Fin 3 → ℝ} {fz : Ω → ℝ × ℝ} {fβ : Ω → Bool} {fμ₀ fμ₁ fμ₂ : Ω → Permuton}
    (hΔ : Measurable fΔ) (hz : Measurable fz) (hβ : Measurable fβ)
    (hμ₀ : Measurable fμ₀) (hμ₁ : Measurable fμ₁) (hμ₂ : Measurable fμ₂) :
    Measurable (fun ω ↦
      ProbabilityTheory.maazounRescalePermuton (fΔ ω) (fz ω) (fβ ω) (fμ₀ ω) (fμ₁ ω) (fμ₂ ω)) := by
  classical
  rw [Permuton.measurable_iff]
  let V : Set Ω := {ω | (∀ i, 0 ≤ fΔ ω i) ∧ ∑ i, fΔ ω i = 1 ∧
    fz ω ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1}
  have hV : MeasurableSet V := by
    have h1 : MeasurableSet {ω : Ω | ∀ i : Fin 3, 0 ≤ fΔ ω i} := by
      rw [show {ω : Ω | ∀ i : Fin 3, 0 ≤ fΔ ω i} = ⋂ i : Fin 3, {ω : Ω | 0 ≤ fΔ ω i} by ext; simp]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_Ici.preimage ((measurable_pi_apply i).comp hΔ)
    exact h1.inter (((measurableSet_singleton (1 : ℝ)).preimage
      (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).comp hΔ)).inter
      ((measurableSet_Icc.prod measurableSet_Icc).preimage hz))
  have hm0 := measurable_smul_measure_family
    (c := fun ω ↦ ENNReal.ofReal (fΔ ω 0)) (by fun_prop)
    (measurable_permuton_map_family hμ₀
      (F := fun q : Ω × (ℝ × ℝ) ↦ ProbabilityTheory.maazounTheta0 (fΔ q.1) (fz q.1) q.2)
      (by fun_prop))
  have hm1 := measurable_smul_measure_family
    (c := fun ω ↦ ENNReal.ofReal (fΔ ω 1)) (by fun_prop)
    (measurable_permuton_map_family hμ₁
      (F := fun q : Ω × (ℝ × ℝ) ↦ ProbabilityTheory.maazounTheta1 (fΔ q.1) (fz q.1) (fβ q.1) q.2)
      (by fun_prop))
  have hm2 := measurable_smul_measure_family
    (c := fun ω ↦ ENNReal.ofReal (fΔ ω 2)) (by fun_prop)
    (measurable_permuton_map_family hμ₂
      (F := fun q : Ω × (ℝ × ℝ) ↦ ProbabilityTheory.maazounTheta2 (fΔ q.1) (fz q.1) (fβ q.1) q.2)
      (by fun_prop))
  have hpiece : (fun ω : Ω ↦ (ProbabilityTheory.maazounRescalePermuton (fΔ ω) (fz ω) (fβ ω)
      (fμ₀ ω) (fμ₁ ω) (fμ₂ ω)).toMeasure) =
      V.piecewise (fun ω ↦ maazounRescaleMeasure (fΔ ω) (fz ω) (fβ ω)
        (fμ₀ ω).toMeasure (fμ₁ ω).toMeasure (fμ₂ ω).toMeasure)
        (fun _ ↦ Permuton.id.toMeasure) := funext fun ω ↦ by
    by_cases hω : ω ∈ V
    · rw [Set.piecewise_eq_of_mem _ _ _ hω,
        toMeasure_maazounRescalePermuton_of_valid hω.1 hω.2.1 hω.2.2]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hω, maazounRescalePermuton_of_invalid hω]
  rw [hpiece]
  exact Measurable.piecewise hV ((hm0.add hm1).add hm2) measurable_const

/-! ### 6. Innovation Measure `maazounSourceMeasure` and Operator `maazounTransformLaw` -/

/-- Joint innovation measure `Dirichlet(1/2, 1/2, 1/2) ⊗ (P ⊗ₘ sampleKernel) ⊗ P ⊗ P ⊗
Bernoulli(p)`. -/
def maazounSourceMeasure (p : unitInterval) (P : Measure Permuton) :
    Measure (EuclideanSpace ℝ (Fin 3) ×
      ((Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool)))) :=
  (TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))).prod
    ((P ⊗ₘ Permuton.sampleKernel).prod (P.prod (P.prod (bernoulliSignMeasure p))))

/-- Definitional unfolding of `maazounSourceMeasure`. -/
theorem maazounSourceMeasure_def (p : unitInterval) (P : Measure Permuton) :
    maazounSourceMeasure p P =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))).prod
        ((P ⊗ₘ Permuton.sampleKernel).prod (P.prod (P.prod (bernoulliSignMeasure p)))) := by rfl

/-- `maazounSourceMeasure p P` is a probability measure whenever `P` is a probability measure. -/
instance instIsProbabilityMeasureMaazounSourceMeasure (p : unitInterval) (P : Measure Permuton)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (maazounSourceMeasure p P) := by
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ by norm_num)
  rw [maazounSourceMeasure_def]; infer_instance

/-- **Maazoun's distributional rescaling operator** `maazounTransformLaw p P` on `Permuton` laws. -/
def maazounTransformLaw (p : unitInterval) (P : Measure Permuton) : Measure Permuton :=
  (maazounSourceMeasure p P).map
    (fun s ↦ maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1)

/-- Definitional unfolding of `maazounTransformLaw`. -/
theorem maazounTransformLaw_def (p : unitInterval) (P : Measure Permuton) :
    maazounTransformLaw p P =
      ((TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))).prod
        ((P ⊗ₘ Permuton.sampleKernel).prod (P.prod (P.prod (bernoulliSignMeasure p))))).map
        (fun s ↦ maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1) := by
  rfl

private lemma measurable_maazounSample :
    Measurable (fun s : EuclideanSpace ℝ (Fin 3) ×
        ((Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool))) ↦
      maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1) :=
  Measurable.maazounRescalePermuton
    ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable.comp measurable_fst)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- `maazounTransformLaw p P` is a probability measure whenever `P` is a probability measure. -/
instance instIsProbabilityMeasureMaazounTransformLaw (p : unitInterval) (P : Measure Permuton)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (maazounTransformLaw p P) :=
  ⟨by rw [maazounTransformLaw, Measure.map_apply measurable_maazounSample MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

end ProbabilityTheory
