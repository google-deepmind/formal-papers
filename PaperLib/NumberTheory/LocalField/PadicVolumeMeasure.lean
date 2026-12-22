/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.PadicJacobian

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff

/-!
# Pullback Volume Measures and $q$-Adic Rationality on $p$-Adic Manifolds

Let $K$ be a nonarchimedean local field with valuation ring $\mathcal{O}_K$ and finite residue
field $\kappa_K$ of cardinality $q = \lvert \kappa_K \rvert$. Building on the local change of
variables on $K^n$ from `PaperLib.NumberTheory.LocalField.PadicJacobian`, this module
develops pullback and rationality properties of volume-form measures on $p$-adic analytic
$n$-manifolds under standard Lean axioms:

1. **Pullback volume measures**: `PaperLib.LocalField.AnalyticVolumeMeasure.pullback` pushes
   forward an `AnalyticVolumeMeasure` along an `AnalyticManifoldIso`, preserving the local chart
   integration law for `pullbackTopForm` and total volume
   (`PaperLib.LocalField.AnalyticVolumeMeasure.pullback_measure`,
   `PaperLib.LocalField.AnalyticVolumeMeasure.pullback_measure_univ`,
   `PaperLib.LocalField.AnalyticVolumeMeasure.pullback_measure_real_univ`).
2. **Compact manifold ball partitions and $q$-adic rationality**:
   `PaperLib.LocalField.AnalyticVolumeMeasure.exists_partition_balls` decomposes any compact
   Hausdorff $p$-adic analytic $n$-manifold into finitely many pairwise disjoint clopen chart balls
   on which the volume-form density has constant absolute value, yielding
   `PaperLib.LocalField.AnalyticVolumeMeasure.exists_univ_eq_div_pow`: $\mu_\omega(X) = a / q^b$
   for some $a \in \mathbb{Z}$ and $b \in \mathbb{N}$.

## Main definitions

* `PaperLib.LocalField.AnalyticVolumeMeasure.pullback`: pullback of volume-form measures along
  $p$-adic analytic isomorphisms (`Structomorph (analyticGroupoid K n)`).

## Main results

* `PaperLib.LocalField.AnalyticVolumeMeasure.pullback_measure`,
  `PaperLib.LocalField.AnalyticVolumeMeasure.pullback_measure_univ`,
  `PaperLib.LocalField.AnalyticVolumeMeasure.pullback_measure_real_univ`: chart integration and
  total-volume preservation under pullback.
* `PaperLib.LocalField.AnalyticVolumeMeasure.exists_partition_balls`: finite disjoint clopen
  chart-ball partition of a compact manifold with constant form modulus on each piece.
* `PaperLib.LocalField.AnalyticVolumeMeasure.exists_univ_eq_div_pow`: $q$-adic rationality of the
  total volume of any compact Hausdorff $p$-adic analytic $n$-manifold.

## References

* [S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis: A Systematic Approach to Rigid
  Analytic Geometry*][bosch-guntzer-remmert] (1984), Grundlehren der mathematischen Wissenschaften
  261, Ch. 5, ISBN 3-540-12546-9.
* [J. W. S. Cassels, *Local Fields*][cassels1986local] (1986), London Mathematical Society Student
  Texts, Ch. 2–3, doi:10.1017/cbo9781139171885.
* Patrick Erik Bradley, Ángel Morán Ledezma, *Hearing the Serre invariant of a compact $p$-adic
  analytic manifold*, arXiv:2511.20631 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped ENNReal Manifold NNReal Pointwise WithZero

namespace PaperLib.LocalField

open UnitaryDoubling

universe u v w

/-! ### 1. Local Auxiliary Lemmas -/

section Helpers

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private theorem iUnion_coordBall_zero_neg (n : ℕ) :
    (⋃ k : ℕ, coordBall K n 0 (-k : ℤ)) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ?_
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨k, hk⟩ := TauCeti.exists_mem_scaledIntegerBox hϖ x
  refine ⟨k, fun i ↦ ?_⟩
  have hmem : (ϖ : K) ^ k * x i ∈ 𝒪[K] := TauCeti.mem_scaledIntegerBox.mp hk i
  have hpi : TauCeti.normalizedAbsoluteValue K (ϖ : K) = (Nat.card 𝓀[K] : ℚ≥0)⁻¹ :=
    TauCeti.normalizedAbsoluteValue_irreducible hϖ
  have hmul : TauCeti.normalizedAbsoluteValue K ((ϖ : K) ^ k * x i) ≤ 1 :=
    (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mp hmem
  rw [map_mul, map_pow, hpi, inv_pow,
    inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.mpr Nat.card_pos) k), mul_one] at hmul
  simp only [Pi.zero_apply, sub_zero, mem_valBall_iff_normalizedAbsoluteValue_le,
    neg_neg, zpow_natCast]
  exact hmul

end Helpers

/-! ### 2. Pullback of Volume Measures Under Analytic Isomorphisms -/

section PullbackMeasure

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private theorem measurableSet_image_chart {n : ℕ} {X : Type v}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : OpenPartialHomeomorph X (Fin n → K)) {A : Set X}
    (hA : MeasurableSet A) (hAsub : A ⊆ e.source) :
    MeasurableSet (e '' A) := by
  have himg : e '' A = e.target ∩ e.symm ⁻¹' A := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨e.map_source (hAsub ha), ?_⟩
      rw [mem_preimage, e.left_inv (hAsub ha)]
      exact ha
    · rintro ⟨hz1, hz2⟩
      exact ⟨e.symm z, hz2, e.right_inv hz1⟩
  rw [himg]
  have hcont : Continuous (e.target.domRestrict e.symm) :=
    continuousOn_iff_continuous_domRestrict.mp e.continuousOn_invFun
  have hpre : MeasurableSet ((e.target.domRestrict e.symm) ⁻¹' A) := hcont.measurable hA
  have heq : (Subtype.val : e.target → Fin n → K) '' ((e.target.domRestrict e.symm) ⁻¹' A) =
      e.target ∩ e.symm ⁻¹' A := by
    ext z
    refine ⟨?_, fun ⟨hz1, hz2⟩ ↦ ⟨⟨z, hz1⟩, hz2, rfl⟩⟩
    rintro ⟨⟨w, hw⟩, hmem, h⟩
    dsimp only at hmem h
    subst h
    exact ⟨hw, hmem⟩
  rw [← heq]
  exact (MeasurableEmbedding.subtypeVal e.open_target.measurableSet).measurableSet_image.mpr hpre

private theorem measurableSet_image_chart_symm {n : ℕ} {X : Type v}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : OpenPartialHomeomorph X (Fin n → K)) {B : Set (Fin n → K)}
    (hB : MeasurableSet B) (hBsub : B ⊆ e.target) :
    MeasurableSet (e.symm '' B) := by
  have himg : e.symm '' B = e.source ∩ e ⁻¹' B := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e.map_target (hBsub hz), ?_⟩
      rw [mem_preimage, e.right_inv (hBsub hz)]
      exact hz
    · rintro ⟨hx1, hx2⟩
      exact ⟨e x, hx2, e.left_inv hx1⟩
  rw [himg]
  have hcont : Continuous (e.source.domRestrict e) :=
    continuousOn_iff_continuous_domRestrict.mp e.continuousOn_toFun
  have hpre : MeasurableSet ((e.source.domRestrict e) ⁻¹' B) := hcont.measurable hB
  have heq : (Subtype.val : e.source → X) '' ((e.source.domRestrict e) ⁻¹' B) =
      e.source ∩ e ⁻¹' B := by
    ext x
    refine ⟨?_, fun ⟨hx1, hx2⟩ ↦ ⟨⟨x, hx1⟩, hx2, rfl⟩⟩
    rintro ⟨⟨w, hw⟩, hmem, h⟩
    dsimp only at hmem h
    subst h
    exact ⟨hw, hmem⟩
  rw [← heq]
  exact (MeasurableEmbedding.subtypeVal e.open_source.measurableSet).measurableSet_image.mpr hpre

private theorem measurable_chart_extend {n : ℕ} {X : Type v}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : OpenPartialHomeomorph X (Fin n → K)) [DecidablePred (· ∈ e.source)] :
    Measurable (fun x : X ↦ if x ∈ e.source then e x else (0 : Fin n → K)) := by
  intro s hs
  have hcont : Continuous (e.source.domRestrict e) :=
    continuousOn_iff_continuous_domRestrict.mp e.continuousOn_toFun
  have hmain : MeasurableSet (e.source ∩ e ⁻¹' s) := by
    have heq : (Subtype.val : e.source → X) '' ((e.source.domRestrict e) ⁻¹' s) =
        e.source ∩ e ⁻¹' s := by
      ext x
      refine ⟨?_, fun ⟨hx1, hx2⟩ ↦ ⟨⟨x, hx1⟩, hx2, rfl⟩⟩
      rintro ⟨⟨w, hw⟩, hmem, h⟩
      dsimp only at hmem h
      subst h
      exact ⟨hw, hmem⟩
    rw [← heq]
    exact (MeasurableEmbedding.subtypeVal e.open_source.measurableSet).measurableSet_image.mpr
      (hcont.measurable hs)
  by_cases h0 : (0 : Fin n → K) ∈ s
  · have hpre : (fun x : X ↦ if x ∈ e.source then e x else 0) ⁻¹' s =
        (e.source ∩ e ⁻¹' s) ∪ (e.source)ᶜ := by
      ext x
      by_cases hx : x ∈ e.source <;> simp [hx, h0]
    rw [hpre]
    exact hmain.union e.open_source.measurableSet.compl
  · have hpre : (fun x : X ↦ if x ∈ e.source then e x else 0) ⁻¹' s =
        e.source ∩ e ⁻¹' s := by
      ext x
      by_cases hx : x ∈ e.source <;> simp [hx, h0]
    rw [hpre]
    exact hmain

omit [MeasurableSpace K] [BorelSpace K] in
private theorem pullbackTopForm_coeff_eq_of_mem {n : ℕ} {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → K) X] [ChartedSpace (Fin n → K) Y]
    [HasGroupoid X (analyticGroupoid K n)] [HasGroupoid Y (analyticGroupoid K n)]
    (f : AnalyticManifoldIso K n X Y) (ωY : NowhereVanishingAnalyticForm K n Y)
    {e₁ : OpenPartialHomeomorph X (Fin n → K)} (he₁ : e₁ ∈ atlas (Fin n → K) X)
    {e₂ : OpenPartialHomeomorph Y (Fin n → K)} (he₂ : e₂ ∈ atlas (Fin n → K) Y)
    {z : Fin n → K} (hz : z ∈ e₁.target ∩ e₁.symm ⁻¹' (f.toEquiv ⁻¹' e₂.source)) :
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    (pullbackTopForm f ωY).coeff e₁ z =
      ωY.coeff e₂ ((e₂ ∘ f.toEquiv ∘ e₁.symm) z) *
        (fderiv K (e₂ ∘ f.toEquiv ∘ e₁.symm) z).toMatrix'.det := by
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  rw [pullbackTopForm_coeff f ωY e₁ z]
  dsimp only
  let y : Y := f.toEquiv (e₁.symm z)
  let c := chartAt (Fin n → K) y
  have hc_atlas : c ∈ atlas (Fin n → K) Y := chart_mem_atlas (Fin n → K) y
  have hy_src : y ∈ c.source := mem_chart_source (Fin n → K) y
  let φ₁ : (Fin n → K) → (Fin n → K) := c ∘ f.toEquiv ∘ e₁.symm
  let φ₂ : (Fin n → K) → (Fin n → K) := c.symm ≫ₕ e₂
  have hV_open : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toEquiv ⁻¹' c.source)) :=
    e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target
      (f.continuous_toFun.isOpen_preimage _ c.open_source)
  have hev : (e₂ ∘ f.toEquiv ∘ e₁.symm) =ᶠ[𝓝 z] φ₂ ∘ φ₁ := by
    filter_upwards [hV_open.mem_nhds ⟨hz.1, hy_src⟩] with w hw
    have hw_src : f.toEquiv (e₁.symm w) ∈ c.source := hw.2
    simp only [φ₁, φ₂, Function.comp_apply, trans_apply, c.left_inv hw_src]
  have hφ₁_ana : AnalyticAt K φ₁ z := (isPadicAnalyticOn_iff K n _ _).mp
    (AnalyticManifoldIso.analyticOn_chart f e₁ he₁ c hc_atlas) z ⟨hz.1, hy_src⟩
  have hw_trans : c y ∈ (c.symm ≫ₕ e₂).source := by
    refine ⟨c.map_source hy_src, ?_⟩
    change c.symm (c y) ∈ e₂.source
    rw [c.left_inv hy_src]; exact hz.2
  have hφ₂_ana : AnalyticAt K φ₂ (c y) := (isPadicAnalyticOn_iff K n _ _).mp
    ((mem_analyticGroupoid_iff K).mp (HasGroupoid.compatible hc_atlas he₂)).1 (c y) hw_trans
  have hdet_comp := jacobianDet_comp_of_eventuallyEq hφ₂_ana hφ₁_ana hev
  have hcoc := ωY.cocycle c hc_atlas e₂ he₂ (c y) hw_trans
  have hcy_eq : (c.symm ≫ₕ e₂) (c y) = e₂ y := by simp only [trans_apply, c.left_inv hy_src]
  rw [hdet_comp, hcoc, hcy_eq]
  change (ωY.coeff e₂ (e₂ y) * (fderiv K φ₂ (φ₁ z)).toMatrix'.det) *
      (fderiv K φ₁ z).toMatrix'.det =
    ωY.coeff e₂ (e₂ y) * ((fderiv K φ₂ (φ₁ z)).toMatrix'.det * (fderiv K φ₁ z).toMatrix'.det)
  ring

private theorem pullback_good_ball_of_mem {n : ℕ} {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → K) X] [ChartedSpace (Fin n → K) Y]
    [HasGroupoid Y (analyticGroupoid K n)]
    (f : AnalyticManifoldIso K n X Y) (ωY : NowhereVanishingAnalyticForm K n Y)
    {e₁ : OpenPartialHomeomorph X (Fin n → K)} (he₁ : e₁ ∈ atlas (Fin n → K) X)
    {z₀ : Fin n → K} (hz₀ : z₀ ∈ e₁.target) :
    ∃ (e₂ : OpenPartialHomeomorph Y (Fin n → K)) (m : ℤ),
      e₂ ∈ atlas (Fin n → K) Y ∧
      coordBall K n z₀ m ⊆ e₁.target ∩ e₁.symm ⁻¹' (f.toEquiv ⁻¹' e₂.source) ∧
      InjOn (e₂ ∘ f.toEquiv ∘ e₁.symm) (coordBall K n z₀ m) ∧
      (∀ a ∈ coordBall K n z₀ m, ∀ m' ≥ m,
        (let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
         haarProd K n ((e₂ ∘ f.toEquiv ∘ e₁.symm) '' coordBall K n a m') =
           ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
             (fderiv K (e₂ ∘ f.toEquiv ∘ e₁.symm) a).toMatrix'.det) *
           haarProd K n (coordBall K n a m'))) ∧
      (∀ z ∈ coordBall K n z₀ m,
        TauCeti.normalizedAbsoluteValue K (ωY.coeff e₂ ((e₂ ∘ f.toEquiv ∘ e₁.symm) z)) =
          TauCeti.normalizedAbsoluteValue K (ωY.coeff e₂ ((e₂ ∘ f.toEquiv ∘ e₁.symm) z₀))) ∧
      (∀ z ∈ coordBall K n z₀ m,
        let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
        TauCeti.normalizedAbsoluteValue K
            (fderiv K (e₂ ∘ f.toEquiv ∘ e₁.symm) z).toMatrix'.det =
          TauCeti.normalizedAbsoluteValue K
            (fderiv K (e₂ ∘ f.toEquiv ∘ e₁.symm) z₀).toMatrix'.det) := by
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  let y₀ : Y := f.toEquiv (e₁.symm z₀)
  let e₂ := chartAt (Fin n → K) y₀
  have he₂ : e₂ ∈ atlas (Fin n → K) Y := chart_mem_atlas (Fin n → K) y₀
  have hy₀ : y₀ ∈ e₂.source := mem_chart_source (Fin n → K) y₀
  let dom := e₁.target ∩ e₁.symm ⁻¹' (f.toEquiv ⁻¹' e₂.source)
  have hdom_open : IsOpen dom :=
    e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target
      (f.continuous_toFun.isOpen_preimage _ e₂.open_source)
  let φ : (Fin n → K) → (Fin n → K) := e₂ ∘ f.toEquiv ∘ e₁.symm
  let ψ : (Fin n → K) → (Fin n → K) := e₁ ∘ f.toEquiv.symm ∘ e₂.symm
  have hφ_ana : AnalyticAt K φ z₀ := (isPadicAnalyticOn_iff K n _ _).mp
    (AnalyticManifoldIso.analyticOn_chart f e₁ he₁ e₂ he₂) z₀ ⟨hz₀, hy₀⟩
  have hψ_ana : AnalyticAt K ψ (φ z₀) := by
    refine (isPadicAnalyticOn_iff K n _ _).mp
      (AnalyticManifoldIso.analyticOn_chart_symm f e₂ he₂ e₁ he₁) (e₂ y₀)
      ⟨e₂.map_source hy₀, ?_⟩
    rw [mem_preimage, mem_preimage, e₂.left_inv hy₀]
    change f.toEquiv.symm (f.toEquiv (e₁.symm z₀)) ∈ e₁.source
    rw [Equiv.symm_apply_apply]; exact e₁.map_target hz₀
  have hev : ψ ∘ φ =ᶠ[𝓝 z₀] id := by
    filter_upwards [hdom_open.mem_nhds ⟨hz₀, hy₀⟩] with w hw
    have hw_src : f.toEquiv (e₁.symm w) ∈ e₂.source := hw.2
    simp only [ψ, φ, Function.comp_apply, id_eq, e₂.left_inv hw_src,
      Equiv.symm_apply_apply, e₁.right_inv hw.1]
  have hdet_ne : (fderiv K φ z₀).toMatrix'.det ≠ 0 :=
    jacobianDet_ne_zero_of_leftInverse hψ_ana hφ_ana hev
  obtain ⟨m₁, hinj, hsmall⟩ := analyticAt_smallBall_image K hφ_ana hdet_ne
  have hω_ana : AnalyticAt K (ωY.coeff e₂ ∘ φ) z₀ :=
    (ωY.analyticOn_coeff e₂ he₂ (φ z₀) (e₂.map_source hy₀)).comp hφ_ana
  have hω_ne : ωY.coeff e₂ (φ z₀) ≠ 0 := ωY.coeff_ne_zero e₂ he₂ (φ z₀) (e₂.map_source hy₀)
  obtain ⟨m₂, hm₂⟩ := analyticAt_abs_const_on_coordBall K hω_ana hω_ne
  have hdet_ana : AnalyticAt K (fun z ↦ (fderiv K φ z).toMatrix'.det) z₀ :=
    analyticAt_jacobianDet hφ_ana
  obtain ⟨m₃, hm₃⟩ := analyticAt_abs_const_on_coordBall K hdet_ana hdet_ne
  obtain ⟨m₄, _, hm₄⟩ := exists_coordBall_subset_of_isOpen K hdom_open ⟨hz₀, hy₀⟩ 0
  let m := max (max m₁ m₂) (max m₃ m₄)
  have hm₁_le : m₁ ≤ m := le_trans (le_max_left m₁ m₂) (le_max_left _ _)
  have hm₂_le : m₂ ≤ m := le_trans (le_max_right m₁ m₂) (le_max_left _ _)
  have hm₃_le : m₃ ≤ m := le_trans (le_max_left m₃ m₄) (le_max_right _ _)
  have hm₄_le : m₄ ≤ m := le_trans (le_max_right m₃ m₄) (le_max_right _ _)
  have hsub_m₁ : coordBall K n z₀ m ⊆ coordBall K n z₀ m₁ := fun x hx i ↦
    valBall_antitone hm₁_le (hx i)
  refine ⟨e₂, m, he₂, fun x hx ↦ hm₄ (fun i ↦ valBall_antitone hm₄_le (hx i)),
    hinj.mono hsub_m₁, fun a ha m' hm' ↦ (hsmall a (hsub_m₁ ha) m' (hm₁_le.trans hm')).2,
    fun z hz ↦ hm₂ z (fun i ↦ valBall_antitone hm₂_le (hz i)),
    fun z hz ↦ hm₃ z (fun i ↦ valBall_antitone hm₃_le (hz i))⟩

private theorem pullback_chart_integral_on_good_ball {n : ℕ} {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [ChartedSpace (Fin n → K) X] [ChartedSpace (Fin n → K) Y]
    [HasGroupoid X (analyticGroupoid K n)] [HasGroupoid Y (analyticGroupoid K n)]
    (f : AnalyticManifoldIso K n X Y) {ωY : NowhereVanishingAnalyticForm K n Y}
    (μY : AnalyticVolumeMeasure K ωY)
    {e₁ : OpenPartialHomeomorph X (Fin n → K)} (he₁ : e₁ ∈ atlas (Fin n → K) X)
    {e₂ : OpenPartialHomeomorph Y (Fin n → K)} (he₂ : e₂ ∈ atlas (Fin n → K) Y)
    {z₀ : Fin n → K} {m : ℤ}
    (hdom : coordBall K n z₀ m ⊆ e₁.target ∩ e₁.symm ⁻¹' (f.toEquiv ⁻¹' e₂.source))
    (hscale : ∀ a ∈ coordBall K n z₀ m, ∀ m' ≥ m,
      (let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
       haarProd K n ((e₂ ∘ f.toEquiv ∘ e₁.symm) '' coordBall K n a m') =
         ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
           (fderiv K (e₂ ∘ f.toEquiv ∘ e₁.symm) a).toMatrix'.det) *
         haarProd K n (coordBall K n a m')))
    (hω_const : ∀ z ∈ coordBall K n z₀ m,
      TauCeti.normalizedAbsoluteValue K (ωY.coeff e₂ ((e₂ ∘ f.toEquiv ∘ e₁.symm) z)) =
        TauCeti.normalizedAbsoluteValue K (ωY.coeff e₂ ((e₂ ∘ f.toEquiv ∘ e₁.symm) z₀)))
    (hdet_const : ∀ z ∈ coordBall K n z₀ m,
      let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
      TauCeti.normalizedAbsoluteValue K (fderiv K (e₂ ∘ f.toEquiv ∘ e₁.symm) z).toMatrix'.det =
        TauCeti.normalizedAbsoluteValue K
          (fderiv K (e₂ ∘ f.toEquiv ∘ e₁.symm) z₀).toMatrix'.det)
    {A : Set X} (hA : MeasurableSet A) (hAsub : A ⊆ e₁.symm '' coordBall K n z₀ m) :
    μY.measure (f.toEquiv '' A) =
      ∫⁻ z in e₁ '' A, ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
        ((pullbackTopForm f ωY).coeff e₁ z)) ∂(haarProd K n) := by
  classical
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  have _ : IsFiniteMeasure μY.measure := μY.isFiniteMeasure
  let W := coordBall K n z₀ m
  let V := e₁.symm '' W
  have hW_tgt : W ⊆ e₁.target := hdom.trans inter_subset_left
  have hV_src : V ⊆ e₁.source := fun x ⟨z, hz, hx⟩ ↦ hx ▸ e₁.map_target (hW_tgt hz)
  have hA_src : A ⊆ e₁.source := hAsub.trans hV_src
  let mapFun : X → Fin n → K := fun x ↦ if x ∈ e₁.source then e₁ x else 0
  let μX : Measure X := Measure.map f.toHomeomorph.symm μY.measure
  let ν₁ : Measure (Fin n → K) := (Measure.map mapFun (μX.restrict V)).restrict W
  let ν₂ : Measure (Fin n → K) :=
    ((haarProd K n).withDensity (fun z ↦ ENNReal.ofReal
      (TauCeti.normalizedAbsoluteValue K ((pullbackTopForm f ωY).coeff e₁ z)))).restrict W
  have hν₁_apply : ∀ {B : Set (Fin n → K)}, MeasurableSet B →
      ν₁ B = μY.measure (f.toEquiv '' (e₁.symm '' (B ∩ W))) := fun {B} hB ↦ by
    have hW_meas : MeasurableSet W := (isClopen_coordBall K n z₀ m).isOpen.measurableSet
    rw [Measure.restrict_apply hB,
      Measure.map_apply (measurable_chart_extend K e₁) (hB.inter hW_meas),
      Measure.restrict_apply ((measurable_chart_extend K e₁) (hB.inter hW_meas))]
    have hpre : mapFun ⁻¹' (B ∩ W) ∩ V = e₁.symm '' (B ∩ W) := by
      ext x
      refine ⟨?_, ?_⟩
      · rintro ⟨hx1, hx2⟩
        have hx_src : x ∈ e₁.source := hV_src hx2
        have hmx : mapFun x = e₁ x := ite_eq_left_iff.mpr fun h ↦ absurd hx_src h
        rw [mem_preimage, hmx] at hx1
        exact ⟨e₁ x, hx1, e₁.left_inv hx_src⟩
      · rintro ⟨z, ⟨hzB, hzW⟩, rfl⟩
        have hz_tgt : z ∈ e₁.target := hW_tgt hzW
        have hx_src : e₁.symm z ∈ e₁.source := e₁.map_target hz_tgt
        refine ⟨?_, ⟨z, hzW, rfl⟩⟩
        rw [mem_preimage, show mapFun (e₁.symm z) = e₁ (e₁.symm z) from
          ite_eq_left_iff.mpr fun h ↦ absurd hx_src h, e₁.right_inv hz_tgt]
        exact ⟨hzB, hzW⟩
    rw [hpre]
    have hBW_meas : MeasurableSet (e₁.symm '' (B ∩ W)) :=
      measurableSet_image_chart_symm K e₁ (hB.inter hW_meas) (inter_subset_right.trans hW_tgt)
    rw [Measure.map_apply f.toHomeomorph.continuous_symm.measurable hBW_meas]
    congr 1
    exact (f.toHomeomorph.image_eq_preimage_symm _).symm
  have hν₂_apply : ∀ {B : Set (Fin n → K)}, MeasurableSet B →
      ν₂ B = ∫⁻ z in B ∩ W, ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
        ((pullbackTopForm f ωY).coeff e₁ z)) ∂(haarProd K n) := fun {B} hB ↦ by
    have hW_meas : MeasurableSet W := (isClopen_coordBall K n z₀ m).isOpen.measurableSet
    rw [Measure.restrict_apply hB, withDensity_apply _ (hB.inter hW_meas)]
  have hν_eq_ball : ∀ (b : Fin n → K) (m' : ℤ), coordBall K n b m' ⊆ W →
      ν₁ (coordBall K n b m') = ν₂ (coordBall K n b m') := fun b m' hsub ↦ by
    let B₀ := coordBall K n b m'
    have hB₀_meas : MeasurableSet B₀ := (isClopen_coordBall K n b m').isOpen.measurableSet
    have hB₀_inter : B₀ ∩ W = B₀ := inter_eq_left.mpr hsub
    rw [hν₁_apply hB₀_meas, hν₂_apply hB₀_meas, hB₀_inter]
    let φ := e₂ ∘ f.toEquiv ∘ e₁.symm
    have himg_Y : f.toEquiv '' (e₁.symm '' B₀) = e₂.symm '' (φ '' B₀) := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have hz_src : f.toEquiv (e₁.symm z) ∈ e₂.source := (hdom (hsub hz)).2
        exact ⟨φ z, ⟨z, hz, rfl⟩, e₂.left_inv hz_src⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have hz_src : f.toEquiv (e₁.symm z) ∈ e₂.source := (hdom (hsub hz)).2
        exact ⟨e₁.symm z, ⟨z, hz, rfl⟩, (e₂.left_inv hz_src).symm⟩
    have hB₀_symm_open : IsOpen (e₁.symm '' B₀) := by
      have heq : e₁.symm '' B₀ = e₁.source ∩ e₁ ⁻¹' B₀ := by
        ext x
        refine ⟨?_, ?_⟩
        · rintro ⟨z, hz, rfl⟩
          have hzt : z ∈ e₁.target := hW_tgt (hsub hz)
          refine ⟨e₁.map_target hzt, ?_⟩
          rw [mem_preimage, e₁.right_inv hzt]
          exact hz
        · rintro ⟨hx1, hx2⟩
          exact ⟨e₁ x, hx2, e₁.left_inv hx1⟩
      rw [heq]
      exact e₁.continuousOn_toFun.isOpen_inter_preimage e₁.open_source
        (isClopen_coordBall K n b m').isOpen
    have himg_Y_meas : MeasurableSet (e₂.symm '' (φ '' B₀)) := by
      rw [← himg_Y]
      exact (f.toHomeomorph.isOpen_image.mpr hB₀_symm_open).measurableSet
    have himg_Y_sub : e₂.symm '' (φ '' B₀) ⊆ e₂.source := by
      rintro y ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact e₂.map_target (e₂.map_source (hdom (hsub hz)).2)
    have himg_e₂ : e₂ '' (e₂.symm '' (φ '' B₀)) = φ '' B₀ := by
      ext w
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        have hz_tgt : φ z ∈ e₂.target := e₂.map_source (hdom (hsub hz)).2
        exact ⟨z, hz, (e₂.right_inv hz_tgt).symm⟩
      · rintro ⟨z, hz, rfl⟩
        have hz_tgt : φ z ∈ e₂.target := e₂.map_source (hdom (hsub hz)).2
        exact ⟨e₂.symm (φ z), ⟨φ z, ⟨z, hz, rfl⟩, rfl⟩, e₂.right_inv hz_tgt⟩
    rw [himg_Y, μY.measure_eq_chart_integral e₂ he₂ _ himg_Y_meas himg_Y_sub, himg_e₂]
    have hlhs_congr :
        (∫⁻ w in φ '' B₀, ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K (ωY.coeff e₂ w))
          ∂(haarProd K n)) =
        ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K (ωY.coeff e₂ (φ z₀))) *
          haarProd K n (φ '' B₀) := by
      have heq : Set.EqOn
          (fun w ↦ ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K (ωY.coeff e₂ w)))
          (fun _ ↦ ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K (ωY.coeff e₂ (φ z₀))))
          (φ '' B₀) := by
        rintro w ⟨z, hz, rfl⟩
        dsimp only
        rw [hω_const z (hsub hz)]
      have hphi_meas : MeasurableSet (φ '' B₀) := by
        rw [← himg_e₂]
        exact measurableSet_image_chart K e₂ himg_Y_meas himg_Y_sub
      rw [setLIntegral_congr_fun hphi_meas heq, setLIntegral_const]
    have hhaar_phi : haarProd K n (φ '' B₀) =
        ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K (fderiv K φ z₀).toMatrix'.det) *
          haarProd K n B₀ := by
      by_cases hn : n = 0
      · subst hn
        have hB₀_eq : B₀ = coordBall K 0 z₀ m := by
          ext x
          simp [B₀, mem_coordBall_iff]
        rw [hB₀_eq]
        exact hscale z₀ ((mem_coordBall_iff K).mpr fun _ ↦ by simp) m (le_refl m)
      · have hm_le : m ≤ m' := by
          have hle := measure_mono (μ := haarProd K n) hsub
          rw [haarProd_coordBall, haarProd_coordBall] at hle
          have hpow : ((Nat.card 𝓀[K] : ℝ≥0∞) ^ (-m' : ℤ)) ^ n ≤
              ((Nat.card 𝓀[K] : ℝ≥0∞) ^ (-m : ℤ)) ^ n := hle
          have hbase : (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-m' : ℤ) ≤
              (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-m : ℤ) := by
            by_contra! hgt
            exact absurd (ENNReal.pow_lt_pow_left (Nat.pos_of_ne_zero hn).ne' hgt) hpow.not_gt
          by_contra! hlt
          have hlt' : (-m : ℤ) < -m' := by omega
          have hz_lt : (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-m : ℤ) <
              (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-m' : ℤ) := by
            have hq1_nn : (1 : ℝ≥0) < Nat.card 𝓀[K] := by
              exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
            have hnn : (Nat.card 𝓀[K] : ℝ≥0) ^ (-m : ℤ) <
                (Nat.card 𝓀[K] : ℝ≥0) ^ (-m' : ℤ) :=
              zpow_lt_zpow_right₀ hq1_nn hlt'
            rw [← ENNReal.coe_natCast,
              ← ENNReal.coe_zpow (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
              ← ENNReal.coe_zpow (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
            exact ENNReal.coe_lt_coe.mpr hnn
          exact hlt'.not_ge (by exact_mod_cast absurd hbase hz_lt.not_ge)
        have hsc := hscale b (hsub ((mem_coordBall_iff K).mpr fun _ ↦ by simp)) m' hm_le
        rw [hsc, hdet_const b (hsub ((mem_coordBall_iff K).mpr fun _ ↦ by simp))]
    have hrhs_congr :
        (∫⁻ z in B₀, ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
          ((pullbackTopForm f ωY).coeff e₁ z)) ∂(haarProd K n)) =
        ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K (ωY.coeff e₂ (φ z₀)) : ℝ) *
          (TauCeti.normalizedAbsoluteValue K (fderiv K φ z₀).toMatrix'.det : ℝ)) *
          haarProd K n B₀ := by
      have heq : Set.EqOn
          (fun z ↦ ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
            ((pullbackTopForm f ωY).coeff e₁ z)))
          (fun _ ↦ ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K (ωY.coeff e₂ (φ z₀)) : ℝ) *
            (TauCeti.normalizedAbsoluteValue K (fderiv K φ z₀).toMatrix'.det : ℝ))) B₀ := by
        intro z hz
        dsimp only
        rw [pullbackTopForm_coeff_eq_of_mem K f ωY he₁ he₂ (hdom (hsub hz)), map_mul,
          NNRat.cast_mul, hω_const z (hsub hz), hdet_const z (hsub hz)]
      rw [setLIntegral_congr_fun hB₀_meas heq, setLIntegral_const]
    rw [hlhs_congr, hhaar_phi, hrhs_congr, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hν_eq : ν₁ = ν₂ := by
    refine Measure.ext_of_generateFrom_of_iUnion
      {s : Set (Fin n → K) | ∃ (a : Fin n → K) (m' : ℤ), s = coordBall K n a m'}
      (fun k ↦ coordBall K n 0 (-k : ℤ))
      ((BorelSpace.measurable_eq (α := Fin n → K)).trans (borel_eq_generateFrom_coordBall K n))
      (isPiSystem_coordBall K n) (iUnion_coordBall_zero_neg K n)
      (fun k ↦ ⟨0, -k, rfl⟩) (fun k ↦ ?_) ?_
    · refine ne_of_lt ((measure_mono (subset_univ _)).trans_lt ?_)
      have hW_meas : MeasurableSet W := (isClopen_coordBall K n z₀ m).isOpen.measurableSet
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
        Measure.map_apply (measurable_chart_extend K e₁) hW_meas,
        Measure.restrict_apply ((measurable_chart_extend K e₁) hW_meas)]
      refine (measure_mono (subset_univ _)).trans_lt ?_
      rw [Measure.map_apply f.toHomeomorph.continuous_symm.measurable MeasurableSet.univ,
        preimage_univ]
      exact μY.isFiniteMeasure.measure_univ_lt_top
    · rintro s ⟨a, m', rfl⟩
      rcases coordBall_trichotomy K a z₀ m' m with ⟨_, hsub⟩ | ⟨_, hsub⟩ | hdisj
      · have hs_meas : MeasurableSet (coordBall K n a m') :=
          (isClopen_coordBall K n a m').isOpen.measurableSet
        have hs_inter : coordBall K n a m' ∩ W = W := inter_eq_right.mpr hsub
        rw [hν₁_apply hs_meas, hν₂_apply hs_meas, hs_inter]
        have hW_eq := hν_eq_ball z₀ m Subset.rfl
        have hW_meas : MeasurableSet W := (isClopen_coordBall K n z₀ m).isOpen.measurableSet
        rwa [hν₁_apply hW_meas, hν₂_apply hW_meas, inter_self] at hW_eq
      · exact hν_eq_ball a m' hsub
      · have hs_meas : MeasurableSet (coordBall K n a m') :=
          (isClopen_coordBall K n a m').isOpen.measurableSet
        have hs_inter : coordBall K n a m' ∩ W = ∅ := hdisj.inter_eq
        rw [hν₁_apply hs_meas, hν₂_apply hs_meas, hs_inter]
        simp
  have heA_meas : MeasurableSet (e₁ '' A) := measurableSet_image_chart K e₁ hA hA_src
  have heA_sub : e₁ '' A ⊆ W := by
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨w, hwW, rfl⟩ := hAsub hx
    rwa [e₁.right_inv (hW_tgt hwW)]
  have heval := congrArg (fun μ : Measure (Fin n → K) ↦ μ (e₁ '' A)) hν_eq
  rw [hν₁_apply heA_meas, hν₂_apply heA_meas, inter_eq_left.mpr heA_sub] at heval
  have he₁_roundtrip : e₁.symm '' (e₁ '' A) = A := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      rwa [e₁.left_inv (hA_src ha)]
    · intro hx
      exact ⟨e₁ x, ⟨x, hx, rfl⟩, e₁.left_inv (hA_src hx)⟩
  rwa [he₁_roundtrip] at heval

/-- Pushforward/pullback construction of an `AnalyticVolumeMeasure` for `pullbackTopForm f ωY`
along any $p$-adic analytic isomorphism `f : AnalyticManifoldIso K n X Y`. -/
noncomputable def AnalyticVolumeMeasure.pullback {n : ℕ} {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [ChartedSpace (Fin n → K) X] [ChartedSpace (Fin n → K) Y]
    [HasGroupoid X (analyticGroupoid K n)] [HasGroupoid Y (analyticGroupoid K n)]
    {ωY : NowhereVanishingAnalyticForm K n Y}
    (μY : AnalyticVolumeMeasure K ωY) (f : AnalyticManifoldIso K n X Y) :
    AnalyticVolumeMeasure K (pullbackTopForm f ωY) where
  measure := Measure.map f.toHomeomorph.symm μY.measure
  isFiniteMeasure := by
    have _ : IsFiniteMeasure μY.measure := μY.isFiniteMeasure
    refine ⟨?_⟩
    rw [Measure.map_apply f.toHomeomorph.continuous_symm.measurable MeasurableSet.univ,
      preimage_univ]
    exact μY.isFiniteMeasure.measure_univ_lt_top
  measure_eq_chart_integral e₁ he₁ A hA hAsub := by
    classical
    have _ : IsFiniteMeasure μY.measure := μY.isFiniteMeasure
    rw [Measure.map_apply f.toHomeomorph.continuous_symm.measurable hA,
      show f.toHomeomorph.symm ⁻¹' A = f.toEquiv '' A from
        (f.toHomeomorph.image_eq_preimage_symm A).symm]
    rcases e₁.target.eq_empty_or_nonempty with hemp | hne
    · have hA_emp : A = ∅ := by
        ext x
        simp only [mem_empty_iff_false, iff_false]
        intro hx
        have : e₁ x ∈ e₁.target := e₁.map_source (hAsub hx)
        rw [hemp] at this
        exact this
      subst hA_emp
      simp
    · have hgood : ∀ z : e₁.target,
          ∃ (e₂ : OpenPartialHomeomorph Y (Fin n → K)) (m : ℤ),
          e₂ ∈ atlas (Fin n → K) Y ∧
          coordBall K n z.val m ⊆ e₁.target ∩ e₁.symm ⁻¹' (f.toEquiv ⁻¹' e₂.source) ∧
          InjOn (e₂ ∘ f.toEquiv ∘ e₁.symm) (coordBall K n z.val m) ∧
          (∀ a ∈ coordBall K n z.val m, ∀ m' ≥ m,
            (let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
             haarProd K n ((e₂ ∘ f.toEquiv ∘ e₁.symm) '' coordBall K n a m') =
               ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
                 (fderiv K (e₂ ∘ f.toEquiv ∘ e₁.symm) a).toMatrix'.det) *
               haarProd K n (coordBall K n a m'))) ∧
          (∀ w ∈ coordBall K n z.val m,
            TauCeti.normalizedAbsoluteValue K (ωY.coeff e₂ ((e₂ ∘ f.toEquiv ∘ e₁.symm) w)) =
              TauCeti.normalizedAbsoluteValue K
                (ωY.coeff e₂ ((e₂ ∘ f.toEquiv ∘ e₁.symm) z.val))) ∧
          (∀ w ∈ coordBall K n z.val m,
            let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
            TauCeti.normalizedAbsoluteValue K
                (fderiv K (e₂ ∘ f.toEquiv ∘ e₁.symm) w).toMatrix'.det =
              TauCeti.normalizedAbsoluteValue K
                (fderiv K (e₂ ∘ f.toEquiv ∘ e₁.symm) z.val).toMatrix'.det) :=
        fun z ↦ pullback_good_ball_of_mem K f ωY he₁ z.property
      choose e₂ m he₂ hdom _ hscale hω_const hdet_const using hgood
      have hcover : (⋃ z : e₁.target, coordBall K n z.val (m z)) = e₁.target := by
        refine le_antisymm (iUnion_subset fun z ↦ (hdom z).trans inter_subset_left)
          fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, (mem_coordBall_iff K).mpr fun _ ↦ by simp⟩
      obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
        (fun z : e₁.target ↦ coordBall K n z.val (m z))
        (fun z ↦ (isClopen_coordBall K n z.val (m z)).isOpen)
      rw [hcover] at hTU
      have hTne : T.Nonempty := by
        obtain ⟨z, hz⟩ := hne
        have hmem : z ∈ ⋃ t ∈ T, coordBall K n t.val (m t) := hTU.symm ▸ hz
        obtain ⟨t, ht, _⟩ := mem_iUnion₂.mp hmem
        exact ⟨t, ht⟩
      have _ : Countable T := hTc.to_subtype
      have _ : Nonempty T := hTne.to_subtype
      obtain ⟨u, hu⟩ := exists_surjective_nat T
      let Wseq : ℕ → Set (Fin n → K) := fun k ↦ coordBall K n (u k).val.val (m (u k).val)
      have hW_union : (⋃ k : ℕ, Wseq k) = e₁.target := by
        rw [← hTU]
        refine le_antisymm (iUnion_subset fun k ↦
          subset_biUnion_of_mem (u :=
              fun t : e₁.target ↦ coordBall K n t.val (m t)) (u k).property) ?_
        refine iUnion₂_subset fun t ht ↦ ?_
        obtain ⟨k, hk⟩ := hu ⟨t, ht⟩
        exact subset_iUnion_of_subset k (by simp [Wseq, hk])
      let D : ℕ → Set (Fin n → K) := disjointed Wseq
      have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed Wseq
      have hD_meas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed fun k ↦
        (isClopen_coordBall K n (u k).val.val (m (u k).val)).isOpen.measurableSet
      have hD_union : (⋃ k : ℕ, D k) = e₁.target := by
        rw [iUnion_disjointed, hW_union]
      let Ak : ℕ → Set X := fun k ↦ A ∩ (e₁.symm '' D k)
      have hD_sub : ∀ k, D k ⊆ e₁.target := fun k ↦
        (disjointed_subset Wseq k).trans ((hdom (u k).val).trans inter_subset_left)
      have hAk_meas : ∀ k, MeasurableSet (Ak k) := fun k ↦
        hA.inter (measurableSet_image_chart_symm K e₁ (hD_meas k) (hD_sub k))
      have hAk_sub : ∀ k, Ak k ⊆ e₁.symm '' Wseq k := fun k ↦
        inter_subset_right.trans (image_mono (disjointed_subset Wseq k))
      have hAk_union : (⋃ k : ℕ, Ak k) = A := by
        ext x
        simp only [Ak, mem_iUnion, mem_inter_iff, mem_image]
        refine ⟨by rintro ⟨_, hx, _⟩; exact hx, fun hx ↦ ?_⟩
        have hx_tgt : e₁ x ∈ e₁.target := e₁.map_source (hAsub hx)
        rw [← hD_union, mem_iUnion] at hx_tgt
        obtain ⟨k, hk⟩ := hx_tgt
        exact ⟨k, hx, e₁ x, hk, e₁.left_inv (hAsub hx)⟩
      have hAk_disj : Pairwise (Function.onFun Disjoint Ak) := fun i j hij ↦ by
        rw [Function.onFun, disjoint_left]
        rintro x ⟨_, z₁, hz₁, rfl⟩ ⟨_, z₂, hz₂, heqx⟩
        have hz_eq : z₁ = z₂ := by
          have := congrArg e₁ heqx
          rw [e₁.right_inv (hD_sub j hz₂), e₁.right_inv (hD_sub i hz₁)] at this
          exact this.symm
        subst hz_eq
        exact (hD_disj hij).notMem_of_mem_left hz₁ hz₂
      have hfAk_disj : Pairwise (Function.onFun Disjoint fun k ↦ f.toEquiv '' Ak k) :=
        fun i j hij ↦ (hAk_disj hij).image f.toEquiv.injective.injOn
          (Set.subset_univ _) (Set.subset_univ _)
      have hfAk_meas : ∀ k, MeasurableSet (f.toEquiv '' Ak k) := fun k ↦
        f.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr (hAk_meas k)
      have heAk_eq : ∀ k, e₁ '' Ak k = (e₁ '' A) ∩ D k := fun k ↦ by
        ext z
        refine ⟨?_, ?_⟩
        · rintro ⟨x, ⟨hxA, w, hw, rfl⟩, rfl⟩
          rw [e₁.right_inv (hD_sub k hw)]
          exact ⟨⟨e₁.symm w, hxA, e₁.right_inv (hD_sub k hw)⟩, hw⟩
        · rintro ⟨⟨x, hxA, rfl⟩, hzD⟩
          exact ⟨x, ⟨hxA, e₁ x, hzD, e₁.left_inv (hAsub hxA)⟩, rfl⟩
      have heAk_disj : Pairwise (Function.onFun Disjoint fun k ↦ e₁ '' Ak k) := fun i j hij ↦ by
        rw [Function.onFun, heAk_eq i, heAk_eq j]
        exact (hD_disj hij).mono inter_subset_right inter_subset_right
      have heAk_meas : ∀ k, MeasurableSet (e₁ '' Ak k) := fun k ↦
        measurableSet_image_chart K e₁ (hAk_meas k) ((hAk_sub k).trans
          (fun x ⟨z, hz, hx⟩ ↦ hx ▸ e₁.map_target ((hdom (u k).val hz).1)))
      have heAk_union : (⋃ k : ℕ, e₁ '' Ak k) = e₁ '' A := by
        rw [← image_iUnion, hAk_union]
      rw [← heAk_union, lintegral_iUnion heAk_meas heAk_disj]
      nth_rw 1 [← hAk_union]
      rw [image_iUnion, measure_iUnion hfAk_disj hfAk_meas]
      refine tsum_congr fun k ↦ ?_
      exact pullback_chart_integral_on_good_ball K f μY he₁ (he₂ (u k).val) (hdom (u k).val)
        (hscale (u k).val) (hω_const (u k).val) (hdet_const (u k).val) (hAk_meas k) (hAk_sub k)

/-- Explicit formula for `(μY.pullback K f).measure`. -/
theorem AnalyticVolumeMeasure.pullback_measure {n : ℕ} {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [ChartedSpace (Fin n → K) X] [ChartedSpace (Fin n → K) Y]
    [HasGroupoid X (analyticGroupoid K n)] [HasGroupoid Y (analyticGroupoid K n)]
    {ωY : NowhereVanishingAnalyticForm K n Y}
    (μY : AnalyticVolumeMeasure K ωY) (f : AnalyticManifoldIso K n X Y) :
    (μY.pullback K f).measure = Measure.map f.toHomeomorph.symm μY.measure := by
  unfold AnalyticVolumeMeasure.pullback
  rfl

/-- Pullback of an `AnalyticVolumeMeasure` preserves total volume. -/
@[simp]
theorem AnalyticVolumeMeasure.pullback_measure_univ {n : ℕ} {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [ChartedSpace (Fin n → K) X] [ChartedSpace (Fin n → K) Y]
    [HasGroupoid X (analyticGroupoid K n)] [HasGroupoid Y (analyticGroupoid K n)]
    {ωY : NowhereVanishingAnalyticForm K n Y}
    (μY : AnalyticVolumeMeasure K ωY) (f : AnalyticManifoldIso K n X Y) :
    (μY.pullback K f).measure Set.univ = μY.measure Set.univ := by
  rw [AnalyticVolumeMeasure.pullback_measure,
    Measure.map_apply f.toHomeomorph.continuous_symm.measurable MeasurableSet.univ, preimage_univ]

/-- Pullback of an `AnalyticVolumeMeasure` preserves real-valued total volume. -/
@[simp]
theorem AnalyticVolumeMeasure.pullback_measure_real_univ {n : ℕ} {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [ChartedSpace (Fin n → K) X] [ChartedSpace (Fin n → K) Y]
    [HasGroupoid X (analyticGroupoid K n)] [HasGroupoid Y (analyticGroupoid K n)]
    {ωY : NowhereVanishingAnalyticForm K n Y}
    (μY : AnalyticVolumeMeasure K ωY) (f : AnalyticManifoldIso K n X Y) :
    (μY.pullback K f).measure.real Set.univ = μY.measure.real Set.univ := by
  simp [Measure.real, AnalyticVolumeMeasure.pullback_measure_univ]

end PullbackMeasure

/-! ### 3. Compact Manifold Partition and $q$-Adic Rationality of Total Volume -/

section CompactRationality

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Every compact Hausdorff $p$-adic analytic $n$-manifold `X` with a nowhere vanishing analytic
$n$-form `ω` and associated `AnalyticVolumeMeasure` admits a finite partition into pairwise
disjoint clopen chart balls on each of which `|ω.coeff|_K` is constant. -/
theorem AnalyticVolumeMeasure.exists_partition_balls [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω) :
    ∃ (N : ℕ) (e : Fin N → OpenPartialHomeomorph X (Fin n → K))
      (a : Fin N → Fin n → K) (m c : Fin N → ℤ),
      (∀ k : Fin N, e k ∈ atlas (Fin n → K) X) ∧
      (∀ k : Fin N, coordBall K n (a k) (m k) ⊆ (e k).target) ∧
      Pairwise (Function.onFun Disjoint fun k : Fin N ↦ (e k).symm '' coordBall K n (a k) (m k)) ∧
      (⋃ k : Fin N, (e k).symm '' coordBall K n (a k) (m k)) = Set.univ ∧
      (∀ k : Fin N, ∀ z ∈ coordBall K n (a k) (m k),
        TauCeti.normalizedAbsoluteValue K (ω.coeff (e k) z) =
          (Nat.card 𝓀[K] : ℚ≥0) ^ (-c k)) ∧
      (∀ k : Fin N,
        μω.measure ((e k).symm '' coordBall K n (a k) (m k)) =
          (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(c k + (n : ℤ) * m k))) := by
  classical
  have hpt : ∀ x : X, ∃ m : ℤ,
      coordBall K n (chartAt (Fin n → K) x x) m ⊆ (chartAt (Fin n → K) x).target ∧
      (∀ z ∈ coordBall K n (chartAt (Fin n → K) x x) m,
        TauCeti.normalizedAbsoluteValue K (ω.coeff (chartAt (Fin n → K) x) z) =
          TauCeti.normalizedAbsoluteValue K
            (ω.coeff (chartAt (Fin n → K) x) (chartAt (Fin n → K) x x))) := by
    intro x
    let e := chartAt (Fin n → K) x
    have he := chart_mem_atlas (Fin n → K) x
    have hx := mem_chart_source (Fin n → K) x
    obtain ⟨m₁, _, hm₁⟩ := exists_coordBall_subset_of_isOpen K e.open_target (e.map_source hx) 0
    have hana := ω.analyticOn_coeff e he (e x) (e.map_source hx)
    have hne := ω.coeff_ne_zero e he (e x) (e.map_source hx)
    obtain ⟨m₂, hm₂⟩ := analyticAt_abs_const_on_coordBall K hana hne
    refine ⟨max m₁ m₂, ?_, ?_⟩
    · exact fun z hz ↦ hm₁ (fun i ↦ valBall_antitone (le_max_left m₁ m₂) (hz i))
    · exact fun z hz ↦ hm₂ z (fun i ↦ valBall_antitone (le_max_right m₁ m₂) (hz i))
  choose mx hmx_sub hmx_const using hpt
  let V : X → Set X := fun x ↦
    (chartAt (Fin n → K) x).symm '' coordBall K n (chartAt (Fin n → K) x x) (mx x)
  have hV_open : ∀ x : X, IsOpen (V x) := fun x ↦ by
    let e := chartAt (Fin n → K) x
    have heq : V x = e.source ∩ e ⁻¹' coordBall K n (e x) (mx x) := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz, rfl⟩
        have hzt : z ∈ e.target := hmx_sub x hz
        refine ⟨e.map_target hzt, ?_⟩
        rw [mem_preimage, e.right_inv hzt]
        exact hz
      · rintro ⟨hy1, hy2⟩
        exact ⟨e y, hy2, e.left_inv hy1⟩
    rw [heq]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source
      (isClopen_coordBall K n (e x) (mx x)).isOpen
  have hV_clopen : ∀ x : X, IsClopen (V x) := fun x ↦ by
    refine ⟨IsCompact.isClosed ?_, hV_open x⟩
    let e := chartAt (Fin n → K) x
    exact (isCompact_coordBall K n (e x) (mx x)).image_of_continuousOn
      (e.continuousOn_invFun.mono (hmx_sub x))
  have hcover : Set.univ ⊆ ⋃ x : X, V x := fun y _ ↦ mem_iUnion.mpr ⟨y, by
    refine ⟨chartAt (Fin n → K) y y, (mem_coordBall_iff K).mpr fun _ ↦ by simp, ?_⟩
    exact (chartAt (Fin n → K) y).left_inv (mem_chart_source _ y)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV_open hcover
  let M := s.card
  let xs : Fin M → X := fun i ↦ (s.equivFin.symm i).val
  have hxs_union : (⋃ i : Fin M, V (xs i)) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun y ↦ ?_
    have hy : y ∈ ⋃ x ∈ s, V x := hs (mem_univ y)
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hy
    refine mem_iUnion.mpr ⟨s.equivFin ⟨x, hx⟩, ?_⟩
    simpa [xs] using hxy
  let D : Fin M → Set X := fun i ↦ V (xs i) \ ⋃ j : Fin M, ⋃ (_ : j.val < i.val), V (xs j)
  have hD_disj : Pairwise (Function.onFun Disjoint D) := fun i j hij ↦ by
    rw [Function.onFun, disjoint_left]
    intro y hyi hyj
    rcases lt_trichotomy i.val j.val with hlt | heq | hlt
    · exact hyj.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hlt, hyi.1⟩⟩)
    · exact absurd (Fin.ext heq) hij
    · exact hyi.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hlt, hyj.1⟩⟩)
  have hD_union : (⋃ i : Fin M, D i) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun y ↦ ?_
    have hy : ∃ i : Fin M, y ∈ V (xs i) := mem_iUnion.mp (hxs_union.symm ▸ mem_univ y)
    let S := Finset.univ.filter (fun i : Fin M ↦ y ∈ V (xs i))
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hy
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀, hi₀min⟩ := S.exists_min_image Fin.val hSne
    refine mem_iUnion.mpr ⟨i₀, (Finset.mem_filter.mp hi₀).2, ?_⟩
    intro hy_prev
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hy_prev
    have hj_le := hi₀min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyj⟩)
    omega
  have hD_clopen : ∀ i : Fin M, IsClopen (D i) := fun i ↦ by
    have hU := isClopen_iUnion_of_finite fun j : Fin M ↦
      isClopen_iUnion_of_finite fun _ : j.val < i.val ↦ hV_clopen (xs j)
    exact ⟨(hV_clopen (xs i)).1.sdiff hU.2, (hV_clopen (xs i)).2.sdiff hU.1⟩
  have hD_sub : ∀ i : Fin M, D i ⊆ (chartAt (Fin n → K) (xs i)).source := fun i y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := hy.1
    exact (chartAt (Fin n → K) (xs i)).map_target (hmx_sub (xs i) hz)
  have hU_part : ∀ i : Fin M, ∃ S : Finset ((Fin n → K) × ℤ),
      (∀ p ∈ S, mx (xs i) ≤ p.2) ∧
      (S : Set ((Fin n → K) × ℤ)).PairwiseDisjoint (fun p ↦ coordBall K n p.1 p.2) ∧
      chartAt (Fin n → K) (xs i) '' D i = ⋃ p ∈ S, coordBall K n p.1 p.2 := fun i ↦ by
    let e := chartAt (Fin n → K) (xs i)
    have hUc : IsCompact (e '' D i) :=
      ((hD_clopen i).isClosed.isCompact).image_of_continuousOn
        (e.continuousOn_toFun.mono (hD_sub i))
    have hUo : IsOpen (e '' D i) := by
      have heq : e '' D i = e.target ∩ e.symm ⁻¹' D i := by
        ext z
        refine ⟨?_, ?_⟩
        · rintro ⟨y, hy, rfl⟩
          refine ⟨e.map_source (hD_sub i hy), ?_⟩
          rw [mem_preimage, e.left_inv (hD_sub i hy)]
          exact hy
        · rintro ⟨hz1, hz2⟩
          exact ⟨e.symm z, hz2, e.right_inv hz1⟩
      rw [heq]
      exact e.continuousOn_invFun.isOpen_inter_preimage e.open_target (hD_clopen i).isOpen
    exact exists_finset_coordBall_partition_of_isCompact_isOpen K hUc hUo (mx (xs i))
  choose Si _hSi_ge hSi_disj hSi_union using hU_part
  let idxType := Σ i : Fin M, Si i
  let N := Fintype.card idxType
  let eqv : Fin N ≃ idxType := (Fintype.equivFin idxType).symm
  let e : Fin N → OpenPartialHomeomorph X (Fin n → K) := fun k ↦
    chartAt (Fin n → K) (xs (eqv k).1)
  let a : Fin N → Fin n → K := fun k ↦ (eqv k).2.val.1
  let m : Fin N → ℤ := fun k ↦ (eqv k).2.val.2
  let u : Fin N → Kˣ := fun k ↦
    let x := xs (eqv k).1
    let ex := chartAt (Fin n → K) x
    let hx := mem_chart_source (Fin n → K) x
    Units.mk0 (ω.coeff ex (ex x))
      (ω.coeff_ne_zero ex (chart_mem_atlas _ x) (ex x) (ex.map_source hx))
  let c : Fin N → ℤ := fun k ↦ (TauCeti.normalizedValuation K (u k)).toAdd
  have hk_ball_sub : ∀ k : Fin N,
      coordBall K n (a k) (m k) ⊆
        coordBall K n (chartAt (Fin n → K) (xs (eqv k).1) (xs (eqv k).1))
          (mx (xs (eqv k).1)) := by
    intro k
    let i := (eqv k).1
    let p := (eqv k).2
    have hp_sub : coordBall K n p.val.1 p.val.2 ⊆ chartAt (Fin n → K) (xs i) '' D i := by
      rw [hSi_union i]
      exact subset_biUnion_of_mem (u := fun q : (Fin n → K) × ℤ ↦ coordBall K n q.1 q.2)
        (Finset.mem_coe.mpr p.property)
    intro z hz
    obtain ⟨y, hyD, hyz⟩ := hp_sub hz
    obtain ⟨w, hw, hwy⟩ := hyD.1
    have hw_eq : w = z := by
      have := congrArg (chartAt (Fin n → K) (xs i)) hwy
      rwa [(chartAt (Fin n → K) (xs i)).right_inv (hmx_sub (xs i) hw), hyz] at this
    rwa [← hw_eq]
  have hk_tgt : ∀ k : Fin N, coordBall K n (a k) (m k) ⊆ (e k).target := fun k z hz ↦
    hmx_sub (xs (eqv k).1) (hk_ball_sub k hz)
  have hk_disj :
      Pairwise (Function.onFun Disjoint
        fun k : Fin N ↦ (e k).symm '' coordBall K n (a k) (m k)) := by
    intro k₁ k₂ hk
    have hne : eqv k₁ ≠ eqv k₂ := eqv.injective.ne hk
    by_cases hi : (eqv k₁).1 = (eqv k₂).1
    · let i := (eqv k₁).1
      have hp_ne : (eqv k₁).2.val ≠ (eqv k₂).2.val := fun hp ↦ hne <| by
        rcases h₁ : eqv k₁ with ⟨i₁, p₁⟩
        rcases h₂ : eqv k₂ with ⟨i₂, p₂⟩
        rw [h₁, h₂] at hi hp
        dsimp only at hi hp
        subst hi
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hp))
      have hmem₂ : (eqv k₂).2.val ∈ Si i := by
        rw [show i = (eqv k₂).1 from hi]
        exact (eqv k₂).2.property
      have hdisj_b := hSi_disj i (Finset.mem_coe.mpr (eqv k₁).2.property)
        (Finset.mem_coe.mpr hmem₂) hp_ne
      rw [Function.onFun, disjoint_left]
      rintro y ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heqz⟩
      have hz_eq : z₁ = z₂ := by
        have := congrArg (e k₁) heqz
        have h1 : (e k₁) ((e k₁).symm z₁) = z₁ := (e k₁).right_inv (hk_tgt k₁ hz₁)
        have h2 : (e k₁) ((e k₂).symm z₂) = z₂ := by
          change (chartAt (Fin n → K) (xs (eqv k₁).1))
            ((chartAt (Fin n → K) (xs (eqv k₂).1)).symm z₂) = z₂
          rw [← hi]
          exact (e k₁).right_inv (by
            change z₂ ∈ (chartAt (Fin n → K) (xs (eqv k₁).1)).target
            rw [hi]
            exact hk_tgt k₂ hz₂)
        exact (h2.symm.trans (this.trans h1)).symm
      subst hz_eq
      exact hdisj_b.notMem_of_mem_left hz₁ hz₂
    · have hsub₁ : (e k₁).symm '' coordBall K n (a k₁) (m k₁) ⊆ D (eqv k₁).1 := by
        rintro y ⟨z, hz, rfl⟩
        have hz_im : z ∈ chartAt (Fin n → K) (xs (eqv k₁).1) '' D (eqv k₁).1 := by
          rw [hSi_union (eqv k₁).1]
          exact subset_biUnion_of_mem (u := fun q : (Fin n → K) × ℤ ↦ coordBall K n q.1 q.2)
            (Finset.mem_coe.mpr (eqv k₁).2.property) hz
        obtain ⟨y', hy'D, hy'z⟩ := hz_im
        rwa [← hy'z, (chartAt (Fin n → K) (xs (eqv k₁).1)).left_inv (hD_sub (eqv k₁).1 hy'D)]
      have hsub₂ : (e k₂).symm '' coordBall K n (a k₂) (m k₂) ⊆ D (eqv k₂).1 := by
        rintro y ⟨z, hz, rfl⟩
        have hz_im : z ∈ chartAt (Fin n → K) (xs (eqv k₂).1) '' D (eqv k₂).1 := by
          rw [hSi_union (eqv k₂).1]
          exact subset_biUnion_of_mem (u := fun q : (Fin n → K) × ℤ ↦ coordBall K n q.1 q.2)
            (Finset.mem_coe.mpr (eqv k₂).2.property) hz
        obtain ⟨y', hy'D, hy'z⟩ := hz_im
        rwa [← hy'z, (chartAt (Fin n → K) (xs (eqv k₂).1)).left_inv (hD_sub (eqv k₂).1 hy'D)]
      exact (hD_disj hi).mono hsub₁ hsub₂
  have hk_union : (⋃ k : Fin N, (e k).symm '' coordBall K n (a k) (m k)) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun y ↦ ?_
    have hy : y ∈ ⋃ i : Fin M, D i := hD_union ▸ mem_univ y
    obtain ⟨i, hyD⟩ := mem_iUnion.mp hy
    have heyi : chartAt (Fin n → K) (xs i) y ∈
        ⋃ p ∈ Si i, coordBall K n p.1 p.2 := by
      rw [← hSi_union i]
      exact ⟨y, hyD, rfl⟩
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp heyi
    let k : Fin N := eqv.symm ⟨i, ⟨p, hp⟩⟩
    have hk_eq : eqv k = ⟨i, ⟨p, hp⟩⟩ := eqv.apply_symm_apply _
    refine mem_iUnion.mpr ⟨k, chartAt (Fin n → K) (xs i) y, ?_, ?_⟩
    · dsimp only [a, m]
      rw [hk_eq]
      exact hzp
    · simp only [k, e, Equiv.apply_symm_apply]
      exact (chartAt (Fin n → K) (xs i)).left_inv (hD_sub i hyD)
  have hk_const : ∀ k : Fin N, ∀ z ∈ coordBall K n (a k) (m k),
      TauCeti.normalizedAbsoluteValue K (ω.coeff (e k) z) = (Nat.card 𝓀[K] : ℚ≥0) ^ (-c k) := by
    intro k z hz
    rw [hmx_const (xs (eqv k).1) z (hk_ball_sub k hz)]
    exact TauCeti.normalizedAbsoluteValue_coe (u k)
  refine ⟨N, e, a, m, c, fun k ↦ chart_mem_atlas _ _, hk_tgt, hk_disj, hk_union, hk_const, ?_⟩
  intro k
  let Bk := coordBall K n (a k) (m k)
  have hBk_meas : MeasurableSet Bk := (isClopen_coordBall K n (a k) (m k)).isOpen.measurableSet
  have hEk_meas : MeasurableSet ((e k).symm '' Bk) :=
    measurableSet_image_chart_symm K (e k) hBk_meas (hk_tgt k)
  have hEk_sub : (e k).symm '' Bk ⊆ (e k).source := fun y ⟨z, hz, hy⟩ ↦
    hy ▸ (e k).map_target (hk_tgt k hz)
  have hEk_im : (e k) '' ((e k).symm '' Bk) = Bk := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rwa [(e k).right_inv (hk_tgt k hw)]
    · intro hz
      exact ⟨(e k).symm z, ⟨z, hz, rfl⟩, (e k).right_inv (hk_tgt k hz)⟩
  rw [μω.measure_eq_chart_integral (e k) (chart_mem_atlas _ _) _ hEk_meas hEk_sub, hEk_im]
  have heq : Set.EqOn
      (fun z ↦ ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K (ω.coeff (e k) z)))
      (fun _ ↦ (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-c k)) Bk := by
    intro z hz
    dsimp only
    rw [hk_const k z hz, ennreal_ofReal_nnrat_zpow_residueCard]
  rw [setLIntegral_congr_fun hBk_meas heq, setLIntegral_const, haarProd_coordBall]
  have hq0_nn : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq0_nn, ← ENNReal.coe_zpow hq0_nn,
    ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_zpow hq0_nn]
  congr 1
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hq0_nn]
  congr 1
  ring

/-- For any compact Hausdorff $p$-adic analytic $n$-manifold `X`, nowhere vanishing analytic
$n$-form `ω`, and `AnalyticVolumeMeasure` `μω`, the total volume `μω.measure.real Set.univ` is a
$q$-adic rational `a / q ^ b` where `q = Nat.card 𝓀[K]`. -/
theorem AnalyticVolumeMeasure.exists_univ_eq_div_pow [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω) :
    ∃ (a : ℤ) (b : ℕ), μω.measure.real Set.univ = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b := by
  obtain ⟨N, e, a, m, c, _, h_tgt, h_disj, h_union, _, h_meas⟩ :=
    μω.exists_partition_balls K
  have h_open_meas : ∀ k : Fin N, MeasurableSet ((e k).symm '' coordBall K n (a k) (m k)) :=
    fun k ↦ measurableSet_image_chart_symm K (e k)
      (isClopen_coordBall K n (a k) (m k)).isOpen.measurableSet (h_tgt k)
  have huniv : μω.measure Set.univ =
      ∑ k : Fin N, (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(c k + (n : ℤ) * m k)) := by
    rw [← h_union, measure_iUnion h_disj h_open_meas, tsum_fintype]
    exact Finset.sum_congr rfl fun k _ ↦ h_meas k
  let exp : Fin N → ℤ := fun k ↦ c k + (n : ℤ) * m k
  let b : ℕ := Finset.univ.sup (fun k : Fin N ↦ (exp k).toNat)
  have hb_ge : ∀ k : Fin N, exp k ≤ (b : ℤ) := fun k ↦ by
    have h1 : (exp k).toNat ≤ b := Finset.le_sup (f := fun k : Fin N ↦ (exp k).toNat)
      (Finset.mem_univ k)
    omega
  have hq_pos : (0 : ℝ) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hqtop : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hreal : μω.measure.real Set.univ =
      ∑ k : Fin N, (Nat.card 𝓀[K] : ℝ) ^ (-exp k) := by
    rw [Measure.real, huniv, ENNReal.toReal_sum fun k _ ↦ ENNReal.zpow_ne_top hq0 hqtop _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← ennreal_ofReal_nnrat_zpow_residueCard, ENNReal.toReal_ofReal (by positivity)]
    push_cast
    rfl
  let num : ℕ := ∑ k : Fin N, Nat.card 𝓀[K] ^ ((b : ℤ) - exp k).toNat
  refine ⟨(num : ℤ), b, ?_⟩
  rw [hreal, Int.cast_natCast, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiff : (0 : ℤ) ≤ (b : ℤ) - exp k := sub_nonneg.mpr (hb_ge k)
  have hpow_eq : ((Nat.card 𝓀[K] ^ ((b : ℤ) - exp k).toNat : ℕ) : ℝ) =
      (Nat.card 𝓀[K] : ℝ) ^ ((b : ℤ) - exp k) := by
    rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg hdiff]
  rw [hpow_eq, zpow_sub₀ hq_pos.ne', zpow_natCast,
    div_div_cancel_left₀ (pow_ne_zero b hq_pos.ne'), ← zpow_neg]

end CompactRationality

end PaperLib.LocalField
