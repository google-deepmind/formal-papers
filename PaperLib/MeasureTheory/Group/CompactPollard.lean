module

public import PaperLib.MeasureTheory.Group.MultiTranslate

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous Pollard and Kemperman Inequalities on Compact Connected Abelian Groups

This module establishes the continuous analogue of Pollard's sumset inequality and derives
Kemperman's sumset inequality on compact connected Hausdorff second-countable additive abelian
groups equipped with their normalized Haar probability measure `Measure.addHaarProbMeasure G`.

## Main definitions

- `PaperLib.MeasureTheory.setConvMeasure`: the set-convolution function
  `x ↦ (Measure.addHaarProbMeasure G (B ∩ (fun y ↦ x - y) ⁻¹' A)).toReal`, giving the Haar
  measure of the overlap `B ∩ (x - A)`.

## Main results

- `PaperLib.MeasureTheory.continuous_setConvMeasure`: continuity of `setConvMeasure A B` for
  measurable `A`.
- `PaperLib.MeasureTheory.integral_setConvMeasure`: Tonelli identity
  `∫ x, setConvMeasure A B x ∂μ = (μ A).toReal * (μ B).toReal`.
- `PaperLib.MeasureTheory.setConvMeasure_dyson_eq`: exact Dyson `e`-transform decomposition
  `setConvMeasure A B x = setConvMeasure (A ∪ (e +ᵥ B)) (B ∩ ((-e) +ᵥ A)) x +
    setConvMeasure (A \ (e +ᵥ B)) (B \ ((-e) +ᵥ A)) x`.
- `PaperLib.MeasureTheory.continuous_pollard`: continuous Pollard inequality on connected compact
  abelian groups,
  `r * min 1 ((μ A).toReal + (μ B).toReal - r) ≤ ∫ x, min r (setConvMeasure A B x) ∂μ`.
- `PaperLib.MeasureTheory.integral_max_setConvMeasure_sub_le`: upper tail integral bound for
  `max (setConvMeasure A B x - r) 0`.
- `PaperLib.MeasureTheory.kemperman_sumset_connected`: Kemperman's sumset lower bound
  `min 1 (μ A + μ B) ≤ μ (A + B)` for nonempty compact subsets of a connected compact abelian
  group.

## References

- J. H. B. Kemperman, *On products of sets in a locally compact group*, Fundamenta Mathematicae
  **56** (1964), 51–68, DOI: `10.4064/fm-56-1-51-68`.
- J. M. Pollard, *A generalisation of the theorem of Cauchy and Davenport*, Journal of the London
  Mathematical Society (2) **8** (1974), 460–462, DOI: `10.1112/jlms/s2-8.3.460`.
- J. M. Pollard, *Addition properties of residue classes*, Journal of the London Mathematical
  Society (2) **11** (1975), 147–152, DOI: `10.1112/jlms/s2-11.2.147`.
- T. Tao, *An inverse theorem for an inequality of Kneser*, Proceedings of the Steklov Institute of
  Mathematics **303** (2018), 193–219, DOI: `10.1134/S0081543818080163`.
* Sharang M. Sriramu, Lampros Gavalakis, Ioannis Kontoyiannis, Aaron B. Wagner, *Polarization on
  Bounded Euclidean Spaces and More General Compact Groups*, arXiv:2610.32760 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace PaperLib.MeasureTheory

section SetConvMeasure

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma measure_preimage_sub_const (x : G) (s : Set G) :
    Measure.addHaarProbMeasure G ((fun y ↦ x - y) ⁻¹' s) = Measure.addHaarProbMeasure G s := by
  have hEq : (fun y ↦ x - y) ⁻¹' s = (fun y ↦ -y) ⁻¹' ((fun y ↦ x + y) ⁻¹' s) := by
    ext y
    simp [sub_eq_add_neg]
  rw [hEq, Measure.measure_preimage_neg, measure_preimage_add]

/-- The Haar set-convolution function `(1_A * 1_B)(x) = μ(B ∩ (x - A))` on a compact additive
abelian topological group `G`, valued in `ℝ`. -/
@[expose]
noncomputable def setConvMeasure (A B : Set G) (x : G) : ℝ :=
  (Measure.addHaarProbMeasure G (B ∩ (fun y ↦ x - y) ⁻¹' A)).toReal

/-- `setConvMeasure A B x` is nonnegative. -/
theorem setConvMeasure_nonneg (A B : Set G) (x : G) : 0 ≤ setConvMeasure A B x :=
  ENNReal.toReal_nonneg

/-- `setConvMeasure A B x` is bounded above by the Haar probability of `A`. -/
theorem setConvMeasure_le_left (A B : Set G) (x : G) :
    setConvMeasure A B x ≤ (Measure.addHaarProbMeasure G A).toReal := by
  unfold setConvMeasure
  rw [← measure_preimage_sub_const x A]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_right)

/-- `setConvMeasure A B x` is bounded above by the Haar probability of `B`. -/
theorem setConvMeasure_le_right (A B : Set G) (x : G) :
    setConvMeasure A B x ≤ (Measure.addHaarProbMeasure G B).toReal :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_left)

/-- Commutativity of `setConvMeasure`: `setConvMeasure A B x = setConvMeasure B A x`. -/
theorem setConvMeasure_comm (A B : Set G) (x : G) :
    setConvMeasure A B x = setConvMeasure B A x := by
  unfold setConvMeasure
  congr 1
  rw [← measure_preimage_sub_const x (B ∩ (fun y ↦ x - y) ⁻¹' A)]
  congr 1
  ext y
  simp [and_comm]

/-- Representation of `setConvMeasure A B x` as the Lebesgue integral of the shifted product of
indicator functions. -/
theorem setConvMeasure_eq_lintegral_indicator {A B : Set G}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (x : G) :
    ENNReal.ofReal (setConvMeasure A B x) =
      ∫⁻ y, A.indicator 1 (x - y) * B.indicator 1 y ∂(Measure.addHaarProbMeasure G) := by
  unfold setConvMeasure
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hS : MeasurableSet (B ∩ (fun y ↦ x - y) ⁻¹' A) :=
    hB.inter (hA.preimage (continuous_const.sub continuous_id).measurable)
  rw [← lintegral_indicator_one hS]
  congr 1
  ext y
  by_cases hyB : y ∈ B <;> by_cases hyA : x - y ∈ A <;> simp [hyB, hyA]

/-- Elementary lower bound `μ(A) + μ(B) - 1 ≤ setConvMeasure A B x`. -/
theorem setConvMeasure_ge_add_sub_one {A : Set G} (hA : MeasurableSet A) (B : Set G) (x : G) :
    (Measure.addHaarProbMeasure G A).toReal + (Measure.addHaarProbMeasure G B).toReal - 1 ≤
      setConvMeasure A B x := by
  set μ := Measure.addHaarProbMeasure G
  set S : Set G := (fun y ↦ x - y) ⁻¹' A
  have hS : MeasurableSet S := hA.preimage (continuous_const.sub continuous_id).measurable
  have hμS : μ S = μ A := measure_preimage_sub_const x A
  have hAdd := measure_union_add_inter (μ := μ) B hS
  have hLe : μ (B ∪ S) ≤ 1 := by
    calc
      μ (B ∪ S) ≤ μ univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  have hSum : μ B + μ S ≤ 1 + μ (B ∩ S) := by
    rw [← hAdd]
    gcongr
  have hReal : (μ B + μ S).toReal ≤ (1 + μ (B ∩ S)).toReal :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, measure_ne_top _ _⟩) hSum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top _ _), ENNReal.toReal_one, hμS] at hReal
  unfold setConvMeasure
  linarith

/-- Continuity of `x ↦ setConvMeasure A B x` for any measurable set `A`. -/
theorem continuous_setConvMeasure {A : Set G} (hA : MeasurableSet A) (B : Set G) :
    Continuous (setConvMeasure A B) := by
  set μ := Measure.addHaarProbMeasure G
  rw [continuous_iff_continuousAt]
  intro x₀
  have hsub1 : Tendsto (fun x : G ↦ x - x₀) (𝓝 x₀) (𝓝 0) := by
    simpa [sub_self] using (continuous_sub_right x₀).tendsto x₀
  have hsub2 : Tendsto (fun x : G ↦ x₀ - x) (𝓝 x₀) (𝓝 0) := by
    simpa [sub_self] using (continuous_sub_left x₀).tendsto x₀
  have h1 : Tendsto (fun x : G ↦ (μ (A \ ((x - x₀) +ᵥ A))).toReal) (𝓝 x₀) (𝓝 0) := by
    have ht := (MeasureTheory.tendsto_measure_sdiff_vadd_nhds_zero μ hA.nullMeasurableSet
      (measure_ne_top _ _)).comp hsub1
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  have h2 : Tendsto (fun x : G ↦ (μ (A \ ((x₀ - x) +ᵥ A))).toReal) (𝓝 x₀) (𝓝 0) := by
    have ht := (MeasureTheory.tendsto_measure_sdiff_vadd_nhds_zero μ hA.nullMeasurableSet
      (measure_ne_top _ _)).comp hsub2
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  have hsum : Tendsto
      (fun x : G ↦ (μ (A \ ((x - x₀) +ᵥ A))).toReal + (μ (A \ ((x₀ - x) +ᵥ A))).toReal)
      (𝓝 x₀) (𝓝 0) := by
    simpa using h1.add h2
  have hdist : ∀ x : G,
      |setConvMeasure A B x - setConvMeasure A B x₀| ≤
        (μ (A \ ((x - x₀) +ᵥ A))).toReal + (μ (A \ ((x₀ - x) +ᵥ A))).toReal := by
    intro x
    set Sx : Set G := (fun y ↦ x - y) ⁻¹' A
    set S0 : Set G := (fun y ↦ x₀ - y) ⁻¹' A
    have hDiff1 : Sx \ S0 = (fun y ↦ x - y) ⁻¹' (A \ ((x - x₀) +ᵥ A)) := by
      ext y
      simp only [Sx, S0, Set.mem_sdiff, mem_preimage, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
      · convert h2 using 2; abel
      · convert h2 using 2; abel
    have hDiff2 : S0 \ Sx = (fun y ↦ x₀ - y) ⁻¹' (A \ ((x₀ - x) +ᵥ A)) := by
      ext y
      simp only [Sx, S0, Set.mem_sdiff, mem_preimage, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
      · convert h2 using 2; abel
      · convert h2 using 2; abel
    have hSub1 : μ (B ∩ Sx) ≤ μ (B ∩ S0) + μ (Sx \ S0) := by
      calc
        μ (B ∩ Sx) ≤ μ ((B ∩ S0) ∪ (Sx \ S0)) := by
          apply measure_mono
          intro y ⟨hyB, hyx⟩
          by_cases hy0 : y ∈ S0
          · exact Or.inl ⟨hyB, hy0⟩
          · exact Or.inr ⟨hyx, hy0⟩
        _ ≤ μ (B ∩ S0) + μ (Sx \ S0) := measure_union_le _ _
    have hSub2 : μ (B ∩ S0) ≤ μ (B ∩ Sx) + μ (S0 \ Sx) := by
      calc
        μ (B ∩ S0) ≤ μ ((B ∩ Sx) ∪ (S0 \ Sx)) := by
          apply measure_mono
          intro y ⟨hyB, hy0⟩
          by_cases hyx : y ∈ Sx
          · exact Or.inl ⟨hyB, hyx⟩
          · exact Or.inr ⟨hy0, hyx⟩
        _ ≤ μ (B ∩ Sx) + μ (S0 \ Sx) := measure_union_le _ _
    have hR1 : setConvMeasure A B x - setConvMeasure A B x₀ ≤
        (μ (A \ ((x - x₀) +ᵥ A))).toReal := by
      have hr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hSub1
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hDiff1,
        measure_preimage_sub_const] at hr
      unfold setConvMeasure
      linarith
    have hR2 : setConvMeasure A B x₀ - setConvMeasure A B x ≤
        (μ (A \ ((x₀ - x) +ᵥ A))).toReal := by
      have hr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hSub2
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hDiff2,
        measure_preimage_sub_const] at hr
      unfold setConvMeasure
      linarith
    have hnn1 : 0 ≤ (μ (A \ ((x - x₀) +ᵥ A))).toReal := ENNReal.toReal_nonneg
    have hnn2 : 0 ≤ (μ (A \ ((x₀ - x) +ᵥ A))).toReal := ENNReal.toReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hsum) ε hε] with x hx
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    at hx
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hdist x) hx

/-- Measurability of `setConvMeasure A B` for any measurable set `A`. -/
theorem measurable_setConvMeasure {A : Set G} (hA : MeasurableSet A) (B : Set G) :
    Measurable (setConvMeasure A B) :=
  (continuous_setConvMeasure hA B).measurable

/-- Integrability of `setConvMeasure A B` on the compact probability group `G`. -/
theorem integrable_setConvMeasure {A : Set G} (hA : MeasurableSet A) (B : Set G) :
    Integrable (setConvMeasure A B) (Measure.addHaarProbMeasure G) :=
  (continuous_setConvMeasure hA B).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Tonelli identity for the integral of `setConvMeasure A B`. -/
theorem integral_setConvMeasure [SecondCountableTopology G]
    {A B : Set G} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ x, setConvMeasure A B x ∂(Measure.addHaarProbMeasure G) =
      (Measure.addHaarProbMeasure G A).toReal * (Measure.addHaarProbMeasure G B).toReal := by
  set μ := Measure.addHaarProbMeasure G
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (setConvMeasure_nonneg A B))
    (measurable_setConvMeasure hA B).aestronglyMeasurable]
  have hEq :
      (∫⁻ x, ENNReal.ofReal (setConvMeasure A B x) ∂μ) =
        ∫⁻ x, ∫⁻ y, A.indicator (1 : G → ℝ≥0∞) (x - y) * B.indicator 1 y ∂μ ∂μ := by
    congr 1
    ext x
    exact setConvMeasure_eq_lintegral_indicator hA hB x
  rw [hEq]
  have hMeas :
      Measurable (Function.uncurry fun x y : G ↦
        A.indicator (1 : G → ℝ≥0∞) (x - y) * B.indicator 1 y) := by
    have h1 : Measurable fun p : G × G ↦ A.indicator (1 : G → ℝ≥0∞) (p.1 - p.2) :=
      (measurable_const.indicator hA).comp (continuous_fst.sub continuous_snd).measurable
    have h2 : Measurable fun p : G × G ↦ B.indicator (1 : G → ℝ≥0∞) p.2 :=
      (measurable_const.indicator hB).comp measurable_snd
    exact h1.mul h2
  rw [lintegral_lintegral_swap hMeas.aemeasurable]
  have hInner : ∀ y : G,
      (∫⁻ x, A.indicator (1 : G → ℝ≥0∞) (x - y) * B.indicator 1 y ∂μ) =
        μ A * B.indicator 1 y := by
    intro y
    have hA_sub : Measurable fun x : G ↦ A.indicator (1 : G → ℝ≥0∞) (x - y) :=
      (measurable_const.indicator hA).comp (continuous_id.sub continuous_const).measurable
    rw [lintegral_mul_const _ hA_sub,
      lintegral_sub_right_eq_self (A.indicator (1 : G → ℝ≥0∞)) y, lintegral_indicator_one hA]
  simp_rw [hInner]
  have hB_ind : Measurable fun y : G ↦ B.indicator (1 : G → ℝ≥0∞) y :=
    measurable_const.indicator hB
  rw [lintegral_const_mul _ hB_ind, lintegral_indicator_one hB, ENNReal.toReal_mul]

end SetConvMeasure

/-! ### Continuous Dyson `e`-transform identities -/

section DysonTransform

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Conservation of total Haar measure under the Dyson `e`-transform
`(A, B) ↦ (A ∪ (e +ᵥ B), B ∩ ((-e) +ᵥ A))`. -/
theorem addHaarProbMeasure_dyson_add (A : Set G) {B : Set G} (hB : MeasurableSet B) (e : G) :
    (Measure.addHaarProbMeasure G (A ∪ (e +ᵥ B))).toReal +
      (Measure.addHaarProbMeasure G (B ∩ ((-e) +ᵥ A))).toReal =
      (Measure.addHaarProbMeasure G A).toReal + (Measure.addHaarProbMeasure G B).toReal := by
  set μ := Measure.addHaarProbMeasure G
  have hInter : μ (B ∩ ((-e) +ᵥ A)) = μ (A ∩ (e +ᵥ B)) := by
    rw [← measure_vadd μ e (B ∩ ((-e) +ᵥ A))]
    congr 1
    ext y
    simp only [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg, and_comm]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
    · simpa [add_assoc] using h1
    · simpa [add_assoc] using h1
  have hUnion := measure_union_add_inter (μ := μ) A (hB.const_vadd e)
  rw [measure_vadd] at hUnion
  rw [hInter, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hUnion,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- Measure of the left remainder `A \ (e +ᵥ B)` in the Dyson `e`-transform. -/
theorem addHaarProbMeasure_sdiff_vadd_left (A : Set G) {B : Set G} (hB : MeasurableSet B) (e : G) :
    (Measure.addHaarProbMeasure G (A \ (e +ᵥ B))).toReal =
      (Measure.addHaarProbMeasure G A).toReal -
        (Measure.addHaarProbMeasure G (B ∩ ((-e) +ᵥ A))).toReal := by
  set μ := Measure.addHaarProbMeasure G
  have hInter : μ (B ∩ ((-e) +ᵥ A)) = μ (A ∩ (e +ᵥ B)) := by
    rw [← measure_vadd μ e (B ∩ ((-e) +ᵥ A))]
    congr 1
    ext y
    simp only [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg, and_comm]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
    · simpa [add_assoc] using h1
    · simpa [add_assoc] using h1
  have hSplit := measure_sdiff_add_inter (μ := μ) A (hB.const_vadd e)
  have hReal : (μ (A \ (e +ᵥ B))).toReal + (μ (A ∩ (e +ᵥ B))).toReal = (μ A).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hSplit]
  rw [hInter]
  linarith

/-- Measure of the right remainder `B \ ((-e) +ᵥ A)` in the Dyson `e`-transform. -/
theorem addHaarProbMeasure_sdiff_vadd_right {A : Set G} (hA : MeasurableSet A) (B : Set G) (e : G) :
    (Measure.addHaarProbMeasure G (B \ ((-e) +ᵥ A))).toReal =
      (Measure.addHaarProbMeasure G B).toReal -
        (Measure.addHaarProbMeasure G (B ∩ ((-e) +ᵥ A))).toReal := by
  set μ := Measure.addHaarProbMeasure G
  have hSplit := measure_sdiff_add_inter (μ := μ) B (hA.const_vadd (-e))
  have hReal : (μ (B \ ((-e) +ᵥ A))).toReal + (μ (B ∩ ((-e) +ᵥ A))).toReal = (μ B).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hSplit]
  linarith

/-- Exact Dyson `e`-transform identity for `setConvMeasure`:
`setConvMeasure A B x = setConvMeasure (A ∪ (e +ᵥ B)) (B ∩ ((-e) +ᵥ A)) x +
  setConvMeasure (A \ (e +ᵥ B)) (B \ ((-e) +ᵥ A)) x`. -/
theorem setConvMeasure_dyson_eq {A B : Set G} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (e x : G) :
    setConvMeasure A B x =
      setConvMeasure (A ∪ (e +ᵥ B)) (B ∩ ((-e) +ᵥ A)) x +
        setConvMeasure (A \ (e +ᵥ B)) (B \ ((-e) +ᵥ A)) x := by
  set μ := Measure.addHaarProbMeasure G
  set Ae : Set G := A ∪ (e +ᵥ B)
  set Be : Set G := B ∩ ((-e) +ᵥ A)
  set A₁ : Set G := A \ (e +ᵥ B)
  set B₁ : Set G := B \ ((-e) +ᵥ A)
  set S : Set G → Set G := fun E ↦ (fun y ↦ x - y) ⁻¹' E
  have hS_meas : ∀ {E : Set G}, MeasurableSet E → MeasurableSet (S E) := fun hE ↦
    hE.preimage (continuous_const.sub continuous_id).measurable
  have hB₁_meas : MeasurableSet B₁ := hB.diff (hA.const_vadd (-e))
  have hBe_meas : MeasurableSet Be := hB.inter (hA.const_vadd (-e))
  have hPart1 : B ∩ S A = (Be ∩ S A) ∪ (B₁ ∩ S A) := by
    ext y
    simp only [Be, B₁, mem_inter_iff, mem_union, Set.mem_sdiff]
    tauto
  have hDisj1 : Disjoint (Be ∩ S A) (B₁ ∩ S A) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    exact hy2.1.2 hy1.1.2
  have hPart2 : B₁ ∩ S A = (B₁ ∩ S A₁) ∪ (B₁ ∩ S (A ∩ (e +ᵥ B))) := by
    ext y
    simp only [A₁, S, mem_inter_iff, mem_union, mem_preimage, Set.mem_sdiff]
    tauto
  have hDisj2 : Disjoint (B₁ ∩ S A₁) (B₁ ∩ S (A ∩ (e +ᵥ B))) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    exact hy1.2.2 hy2.2.2
  have hPart3 : Be ∩ S Ae = (Be ∩ S A) ∪ (Be ∩ S ((e +ᵥ B) \ A)) := by
    ext y
    simp only [Ae, S, mem_inter_iff, mem_union, mem_preimage, Set.mem_sdiff]
    tauto
  have hDisj3 : Disjoint (Be ∩ S A) (Be ∩ S ((e +ᵥ B) \ A)) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    exact hy2.2.2 hy1.2
  have hInv : μ (B₁ ∩ S (A ∩ (e +ᵥ B))) = μ (Be ∩ S ((e +ᵥ B) \ A)) := by
    rw [← measure_preimage_sub_const (x - e) (Be ∩ S ((e +ᵥ B) \ A))]
    congr 1
    ext y
    simp only [B₁, Be, S, mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add, neg_neg]
    have h1 : x - (x - e - y) = e + y := by abel
    have h2 : -e + (e + y) = y := by abel
    have h3 : e + (x - e - y) = x - y := by abel
    have h4 : -e + (x - y) = x - e - y := by abel
    rw [h1, h2, h3, h4]
    tauto
  have hμ_eq : μ (B ∩ S A) = μ (Be ∩ S Ae) + μ (B₁ ∩ S A₁) := by
    rw [hPart1, measure_union hDisj1 (hB₁_meas.inter (hS_meas hA)),
      hPart2, measure_union hDisj2 (hB₁_meas.inter (hS_meas (hA.inter (hB.const_vadd e)))),
      hInv, hPart3, measure_union hDisj3 (hBe_meas.inter (hS_meas ((hB.const_vadd e).diff hA)))]
    ac_rfl
  unfold setConvMeasure
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact congrArg ENNReal.toReal hμ_eq

end DysonTransform

/-! ### Continuous Pollard and Kemperman inequalities -/

section ContinuousPollard

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private noncomputable def truncConvInt (A B : Set G) (r : ℝ) : ℝ :=
  ∫ x, min r (setConvMeasure A B x) ∂(Measure.addHaarProbMeasure G)

private lemma integrable_min_setConvMeasure {A : Set G} (hA : MeasurableSet A) (B : Set G)
    (r : ℝ) :
    Integrable (fun x ↦ min r (setConvMeasure A B x)) (Measure.addHaarProbMeasure G) :=
  (continuous_const.min (continuous_setConvMeasure hA B)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma truncConvInt_nonneg {A : Set G} (B : Set G) {r : ℝ} (hr0 : 0 ≤ r) :
    0 ≤ truncConvInt A B r :=
  integral_nonneg fun x ↦ le_min hr0 (setConvMeasure_nonneg A B x)

private lemma truncConvInt_zero (A B : Set G) : truncConvInt A B 0 = 0 := by
  unfold truncConvInt
  have h : (fun x : G ↦ min (0 : ℝ) (setConvMeasure A B x)) = fun _ ↦ 0 := by
    ext x
    exact min_eq_left (setConvMeasure_nonneg A B x)
  rw [h, integral_zero]

private lemma measure_inter_neg_vadd_eq_setConvMeasure_neg (A B : Set G) (e : G) :
    (Measure.addHaarProbMeasure G (B ∩ ((-e) +ᵥ A))).toReal = setConvMeasure A (-B) e := by
  unfold setConvMeasure
  congr 1
  rw [← Measure.measure_preimage_neg (Measure.addHaarProbMeasure G)
    ((-B) ∩ (fun y ↦ e - y) ⁻¹' A)]
  congr 1
  ext y
  simp [mem_vadd_set_iff_neg_vadd_mem, sub_neg_eq_add]

private structure PollardState (A₀ B₀ : Set G) (r₀ : ℝ) where
  A : Set G
  B : Set G
  hA : MeasurableSet A
  hB : MeasurableSet B
  r : ℝ
  C : ℝ
  hr0 : 0 ≤ r
  hrA : r ≤ (Measure.addHaarProbMeasure G A).toReal
  hrB : r ≤ (Measure.addHaarProbMeasure G B).toReal
  hs_le : (Measure.addHaarProbMeasure G A).toReal + (Measure.addHaarProbMeasure G B).toReal - r ≤
    (Measure.addHaarProbMeasure G A₀).toReal + (Measure.addHaarProbMeasure G B₀).toReal - r₀
  hinv : C + r * ((Measure.addHaarProbMeasure G A).toReal +
    (Measure.addHaarProbMeasure G B).toReal - r) =
    r₀ * ((Measure.addHaarProbMeasure G A₀).toReal +
      (Measure.addHaarProbMeasure G B₀).toReal - r₀)
  hbound : C + truncConvInt A B r ≤ truncConvInt A₀ B₀ r₀

private theorem exists_pollardStep [SecondCountableTopology G] [ConnectedSpace G]
    {A₀ B₀ : Set G} {r₀ : ℝ}
    (hs₀_nonneg : 0 ≤ (Measure.addHaarProbMeasure G A₀).toReal +
      (Measure.addHaarProbMeasure G B₀).toReal - r₀)
    (st : PollardState A₀ B₀ r₀) :
    ∃ st' : PollardState A₀ B₀ r₀,
      st'.r ≤ st.r ∧
        (st'.r = 0 ∨
          (st'.r = st.r ∧
            (Measure.addHaarProbMeasure G st'.B).toReal ≤
              ((Measure.addHaarProbMeasure G A₀).toReal +
                (Measure.addHaarProbMeasure G B₀).toReal - r₀) *
                (Measure.addHaarProbMeasure G st.B).toReal) ∨
          st'.r ≤ st.r - st.r ^ 2) := by
  set μ := Measure.addHaarProbMeasure G
  set a := (μ st.A).toReal
  set b := (μ st.B).toReal
  set s := a + b - st.r
  set s₀ := (μ A₀).toReal + (μ B₀).toReal - r₀
  set ψ : G → ℝ := fun e ↦ (μ (st.B ∩ ((-e) +ᵥ st.A))).toReal
  have hψ_eq : ψ = setConvMeasure st.A (-st.B) := by
    ext e
    exact measure_inter_neg_vadd_eq_setConvMeasure_neg st.A st.B e
  have hψ_cont : Continuous ψ := by
    rw [hψ_eq]
    exact continuous_setConvMeasure st.hA (-st.B)
  have hμ_negB : μ (-st.B) = μ st.B := by
    have hpre : -st.B = (fun x : G ↦ -x) ⁻¹' st.B := by ext x; simp
    rw [hpre, Measure.measure_preimage_neg]
  have hψ_int : ∫ e, ψ e ∂μ = a * b := by
    rw [hψ_eq, integral_setConvMeasure st.hA st.hB.neg, hμ_negB]
  rcases isCompact_univ.exists_isMinOn ⟨(0 : G), mem_univ 0⟩ hψ_cont.continuousOn with
    ⟨eMin, -, heMin_on⟩
  rcases isCompact_univ.exists_isMaxOn ⟨(0 : G), mem_univ 0⟩ hψ_cont.continuousOn with
    ⟨eMax, -, heMax_on⟩
  have heMin : ∀ e : G, ψ eMin ≤ ψ e := fun e ↦ heMin_on (mem_univ e)
  have heMax : ∀ e : G, ψ e ≤ ψ eMax := fun e ↦ heMax_on (mem_univ e)
  have hψ_integrable : Integrable ψ μ :=
    hψ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm_le_ab : ψ eMin ≤ a * b := by
    have h := integral_mono (integrable_const (ψ eMin)) hψ_integrable heMin
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      hψ_int] at h
    exact h
  have hab_le_M : a * b ≤ ψ eMax := by
    have h := integral_mono hψ_integrable (integrable_const (ψ eMax)) heMax
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      hψ_int] at h
    exact h
  by_cases h0 : st.r = 0 ∨ (ψ eMin ≤ st.r ∧ st.r ≤ ψ eMax)
  · have hdone : r₀ * s₀ ≤ truncConvInt A₀ B₀ r₀ := by
      rcases h0 with hr_eq | ⟨hlo, hhi⟩
      · have hC : st.C = r₀ * s₀ := by
          have := st.hinv
          rw [hr_eq] at this
          linarith
        have h0_le : 0 ≤ truncConvInt st.A st.B st.r := truncConvInt_nonneg st.B st.hr0
        linarith [st.hbound]
      · have hex : ∃ e : G, ψ e = st.r := by
          have hmem : st.r ∈ Icc (ψ eMin) (ψ eMax) := ⟨hlo, hhi⟩
          have hsub : Icc (ψ eMin) (ψ eMax) ⊆ ψ '' univ :=
            isPreconnected_univ.intermediate_value (mem_univ eMin) (mem_univ eMax)
              hψ_cont.continuousOn
          rcases hsub hmem with ⟨e, -, he⟩
          exact ⟨e, he⟩
        rcases hex with ⟨e, he⟩
        set Ae : Set G := st.A ∪ (e +ᵥ st.B)
        set Be : Set G := st.B ∩ ((-e) +ᵥ st.A)
        have hAe_meas : MeasurableSet Ae := st.hA.union (st.hB.const_vadd e)
        have hBe_meas : MeasurableSet Be := st.hB.inter (st.hA.const_vadd (-e))
        have hBe_eq : (μ Be).toReal = st.r := he
        have hAe_eq : (μ Ae).toReal = s := by
          have hadd := addHaarProbMeasure_dyson_add st.A st.hB e
          linarith
        have hpt : ∀ x : G, setConvMeasure Ae Be x ≤ min st.r (setConvMeasure st.A st.B x) := by
          intro x
          refine le_min ?_ ?_
          · rw [← hBe_eq]
            exact setConvMeasure_le_right Ae Be x
          · rw [setConvMeasure_dyson_eq st.hA st.hB e x]
            linarith [setConvMeasure_nonneg (st.A \ (e +ᵥ st.B)) (st.B \ ((-e) +ᵥ st.A)) x]
        have hint : st.r * s ≤ truncConvInt st.A st.B st.r := by
          have h := integral_mono (integrable_setConvMeasure hAe_meas Be)
            (integrable_min_setConvMeasure st.hA st.B st.r) hpt
          rw [integral_setConvMeasure hAe_meas hBe_meas, hAe_eq, hBe_eq, mul_comm] at h
          exact h
        linarith [st.hinv, st.hbound]
    refine ⟨{
        A := ∅
        B := ∅
        hA := MeasurableSet.empty
        hB := MeasurableSet.empty
        r := 0
        C := r₀ * s₀
        hr0 := le_rfl
        hrA := by simp
        hrB := by simp
        hs_le := by simpa [s₀] using hs₀_nonneg
        hinv := by simp [s₀, μ]
        hbound := by rw [truncConvInt_zero, add_zero]; exact hdone },
      st.hr0, Or.inl rfl⟩
  · push Not at h0
    rcases h0 with ⟨-, hnotmid⟩
    by_cases h1 : st.r < ψ eMin
    · set Ae : Set G := st.A ∪ (eMin +ᵥ st.B)
      set Be : Set G := st.B ∩ ((-eMin) +ᵥ st.A)
      have hAe_meas : MeasurableSet Ae := st.hA.union (st.hB.const_vadd eMin)
      have hBe_meas : MeasurableSet Be := st.hB.inter (st.hA.const_vadd (-eMin))
      have hAdd : (μ Ae).toReal + (μ Be).toReal = a + b :=
        addHaarProbMeasure_dyson_add st.A st.hB eMin
      have hBe_le_b : (μ Be).toReal ≤ b :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_left)
      have hpt : ∀ x : G,
          min st.r (setConvMeasure Ae Be x) ≤ min st.r (setConvMeasure st.A st.B x) := by
        intro x
        apply min_le_min_left
        rw [setConvMeasure_dyson_eq st.hA st.hB eMin x]
        linarith [setConvMeasure_nonneg (st.A \ (eMin +ᵥ st.B)) (st.B \ ((-eMin) +ᵥ st.A)) x]
      have ha_le_s₀ : a ≤ s₀ := by
        have := st.hs_le
        linarith [st.hrB]
      have hBshrink : (μ Be).toReal ≤ s₀ * b :=
        calc
          (μ Be).toReal = ψ eMin := rfl
          _ ≤ a * b := hm_le_ab
          _ ≤ s₀ * b := mul_le_mul_of_nonneg_right ha_le_s₀ ENNReal.toReal_nonneg
      refine ⟨{
          A := Ae
          B := Be
          hA := hAe_meas
          hB := hBe_meas
          r := st.r
          C := st.C
          hr0 := st.hr0
          hrA := by linarith [st.hrA]
          hrB := le_of_lt h1
          hs_le := by
            have := st.hs_le
            linarith
          hinv := by
            have hAdd' : (Measure.addHaarProbMeasure G Ae).toReal +
                (Measure.addHaarProbMeasure G Be).toReal =
                (Measure.addHaarProbMeasure G st.A).toReal +
                  (Measure.addHaarProbMeasure G st.B).toReal := hAdd
            rw [hAdd']
            exact st.hinv
          hbound := by
            have h : truncConvInt Ae Be st.r ≤ truncConvInt st.A st.B st.r :=
              integral_mono (integrable_min_setConvMeasure hAe_meas Be st.r)
                (integrable_min_setConvMeasure st.hA st.B st.r) hpt
            linarith [st.hbound] },
        le_rfl, Or.inr (Or.inl ⟨rfl, hBshrink⟩)⟩
    · have hM_lt_r : ψ eMax < st.r := hnotmid (le_of_not_gt h1)
      set Ae : Set G := st.A ∪ (eMax +ᵥ st.B)
      set Be : Set G := st.B ∩ ((-eMax) +ᵥ st.A)
      set A₁ : Set G := st.A \ (eMax +ᵥ st.B)
      set B₁ : Set G := st.B \ ((-eMax) +ᵥ st.A)
      set M : ℝ := ψ eMax
      have hAe_meas : MeasurableSet Ae := st.hA.union (st.hB.const_vadd eMax)
      have hBe_meas : MeasurableSet Be := st.hB.inter (st.hA.const_vadd (-eMax))
      have hA₁_meas : MeasurableSet A₁ := st.hA.diff (st.hB.const_vadd eMax)
      have hB₁_meas : MeasurableSet B₁ := st.hB.diff (st.hA.const_vadd (-eMax))
      have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
      have hA₁_eq : (μ A₁).toReal = a - M := addHaarProbMeasure_sdiff_vadd_left st.A st.hB eMax
      have hB₁_eq : (μ B₁).toReal = b - M := addHaarProbMeasure_sdiff_vadd_right st.hA st.B eMax
      have hAe_eq : (μ Ae).toReal = a + b - M := by
        have hadd := addHaarProbMeasure_dyson_add st.A st.hB eMax
        linarith
      have hpt : ∀ x : G,
          setConvMeasure Ae Be x + min (st.r - M) (setConvMeasure A₁ B₁ x) ≤
            min st.r (setConvMeasure st.A st.B x) := by
        intro x
        have hu : setConvMeasure Ae Be x ≤ M := setConvMeasure_le_right Ae Be x
        have hEq := setConvMeasure_dyson_eq st.hA st.hB eMax x
        refine le_min ?_ ?_
        · linarith [min_le_left (st.r - M) (setConvMeasure A₁ B₁ x)]
        · linarith [min_le_right (st.r - M) (setConvMeasure A₁ B₁ x)]
      have hint : M * (a + b - M) + truncConvInt A₁ B₁ (st.r - M) ≤
          truncConvInt st.A st.B st.r := by
        have h := integral_mono
          ((integrable_setConvMeasure hAe_meas Be).add
            (integrable_min_setConvMeasure hA₁_meas B₁ (st.r - M)))
          (integrable_min_setConvMeasure st.hA st.B st.r) hpt
        dsimp only [Pi.add_apply] at h
        rw [integral_add (integrable_setConvMeasure hAe_meas Be)
          (integrable_min_setConvMeasure hA₁_meas B₁ (st.r - M)),
          integral_setConvMeasure hAe_meas hBe_meas, hAe_eq] at h
        have hBe_eq : (μ Be).toReal = M := rfl
        rw [hBe_eq, mul_comm] at h
        exact h
      have hr2_le_ab : st.r ^ 2 ≤ a * b := by
        rw [sq]
        exact mul_le_mul st.hrA st.hrB st.hr0 ENNReal.toReal_nonneg
      refine ⟨{
          A := A₁
          B := B₁
          hA := hA₁_meas
          hB := hB₁_meas
          r := st.r - M
          C := st.C + M * (a + b - M)
          hr0 := sub_nonneg.mpr (le_of_lt hM_lt_r)
          hrA := by rw [hA₁_eq]; linarith [st.hrA]
          hrB := by rw [hB₁_eq]; linarith [st.hrB]
          hs_le := by
            rw [hA₁_eq, hB₁_eq]
            linarith [st.hs_le]
          hinv := by
            rw [hA₁_eq, hB₁_eq]
            have hring :
                (st.C + M * (a + b - M)) + (st.r - M) * (a - M + (b - M) - (st.r - M)) =
                  st.C + st.r * (a + b - st.r) := by
              ring
            rw [hring]
            exact st.hinv
          hbound := by linarith [st.hbound] },
        by linarith, Or.inr (Or.inr (by linarith))⟩

/-- **Continuous Pollard theorem on connected compact abelian groups**:
for measurable subsets `A, B` of a compact connected second-countable additive abelian
group `G` with normalized Haar probability measure `μ`, and `0 ≤ r ≤ min (μ A) (μ B)`,
`r * min 1 (μ A + μ B - r) ≤ ∫ x, min r (setConvMeasure A B x) ∂μ`. -/
theorem continuous_pollard [SecondCountableTopology G] [ConnectedSpace G]
    {A B : Set G} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {r : ℝ} (hr0 : 0 ≤ r)
    (hrA : r ≤ (Measure.addHaarProbMeasure G A).toReal)
    (hrB : r ≤ (Measure.addHaarProbMeasure G B).toReal) :
    r * min 1 ((Measure.addHaarProbMeasure G A).toReal +
      (Measure.addHaarProbMeasure G B).toReal - r) ≤
      ∫ x, min r (setConvMeasure A B x) ∂(Measure.addHaarProbMeasure G) := by
  set μ := Measure.addHaarProbMeasure G
  set a := (μ A).toReal
  set b := (μ B).toReal
  set s₀ := a + b - r
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [min_eq_left (setConvMeasure_nonneg A B _)]
  by_cases hs1 : 1 ≤ s₀
  · rw [min_eq_left hs1, mul_one]
    have hpt : ∀ x : G, min r (setConvMeasure A B x) = r := by
      intro x
      exact min_eq_left (by linarith [setConvMeasure_ge_add_sub_one hA B x])
    simp_rw [hpt]
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  push Not at hs1
  rw [min_eq_right (le_of_lt hs1)]
  have hs₀_pos : 0 < s₀ := by linarith
  have hs₀_nonneg : 0 ≤ s₀ := le_of_lt hs₀_pos
  let st₀ : PollardState A B r :=
    { A := A
      B := B
      hA := hA
      hB := hB
      r := r
      C := 0
      hr0 := hr0
      hrA := hrA
      hrB := hrB
      hs_le := le_rfl
      hinv := by ring
      hbound := by rw [zero_add] }
  let step : PollardState A B r → PollardState A B r := fun st ↦
    Classical.choose (exists_pollardStep hs₀_nonneg st)
  let st : ℕ → PollardState A B r := fun k ↦ step^[k] st₀
  have hstep_succ : ∀ k : ℕ, st (k + 1) = step (st k) := fun k ↦
    Function.iterate_succ_apply' step k st₀
  have hprog : ∀ k : ℕ,
      (st (k + 1)).r ≤ (st k).r ∧
        ((st (k + 1)).r = 0 ∨
          ((st (k + 1)).r = (st k).r ∧
            (μ (st (k + 1)).B).toReal ≤ s₀ * (μ (st k).B).toReal) ∨
          (st (k + 1)).r ≤ (st k).r - (st k).r ^ 2) := by
    intro k
    rw [hstep_succ k]
    exact Classical.choose_spec (exists_pollardStep hs₀_nonneg (st k))
  have hanti : Antitone fun k ↦ (st k).r := antitone_nat_of_succ_le fun k ↦ (hprog k).1
  have hbdd : BddBelow (range fun k ↦ (st k).r) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (st k).hr0⟩
  set L : ℝ := ⨅ k, (st k).r
  have hLim : Tendsto (fun k ↦ (st k).r) atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hL_le : ∀ k : ℕ, L ≤ (st k).r := fun k ↦ ciInf_le hbdd k
  have hL_nonneg : 0 ≤ L := le_ciInf fun k ↦ (st k).hr0
  have hL_eq_zero : L = 0 := by
    by_contra hL_ne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
    have hEv : ∀ᶠ k in atTop, (st k).r < L + L ^ 2 :=
      (tendsto_order.mp hLim).2 (L + L ^ 2) (lt_add_of_pos_right L (pow_pos hL_pos 2))
    rw [Filter.eventually_atTop] at hEv
    rcases hEv with ⟨K₀, hK₀⟩
    have hSub1 : ∀ k ≥ K₀, (μ (st (k + 1)).B).toReal ≤ s₀ * (μ (st k).B).toReal := by
      intro k hk
      rcases (hprog k).2 with hzero | ⟨-, hBshrink⟩ | hdrop
      · linarith [hL_le (k + 1)]
      · exact hBshrink
      · have hL2 : L ^ 2 ≤ (st k).r ^ 2 :=
          pow_le_pow_left₀ hL_nonneg (hL_le k) 2
        linarith [hL_le (k + 1), hK₀ k hk]
    have hGeom : ∀ j : ℕ, (μ (st (K₀ + j)).B).toReal ≤ s₀ ^ j * (μ (st K₀).B).toReal := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep := hSub1 (K₀ + j) (Nat.le_add_right K₀ j)
        rw [Nat.add_succ]
        calc
          (μ (st (K₀ + j + 1)).B).toReal ≤ s₀ * (μ (st (K₀ + j)).B).toReal := hstep
          _ ≤ s₀ * (s₀ ^ j * (μ (st K₀).B).toReal) :=
            mul_le_mul_of_nonneg_left ih hs₀_nonneg
          _ = s₀ ^ (j + 1) * (μ (st K₀).B).toReal := by ring
    have hZero : Tendsto (fun j : ℕ ↦ s₀ ^ j * (μ (st K₀).B).toReal) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs₀_nonneg hs1).mul_const
        (μ (st K₀).B).toReal
    have hLe0 : L ≤ 0 := ge_of_tendsto hZero (Filter.Eventually.of_forall fun j ↦
      le_trans (hL_le (K₀ + j)) (le_trans (st (K₀ + j)).hrB (hGeom j)))
    linarith
  rw [hL_eq_zero] at hLim
  have hTend : Tendsto (fun k : ℕ ↦ r * s₀ - (st k).r) atTop (𝓝 (r * s₀)) := by
    simpa using tendsto_const_nhds.sub hLim
  have hLe_k : ∀ k : ℕ, r * s₀ - (st k).r ≤ truncConvInt A B r := by
    intro k
    have hsk_le : (μ (st k).A).toReal + (μ (st k).B).toReal - (st k).r ≤ 1 :=
      le_trans (st k).hs_le (le_of_lt hs1)
    have hmul : (st k).r * ((μ (st k).A).toReal + (μ (st k).B).toReal - (st k).r) ≤ (st k).r := by
      nlinarith [(st k).hr0]
    have hnn : 0 ≤ truncConvInt (st k).A (st k).B (st k).r :=
      truncConvInt_nonneg (st k).B (st k).hr0
    linarith [(st k).hinv, (st k).hbound]
  exact le_of_tendsto hTend (Filter.Eventually.of_forall hLe_k)

/-- Upper tail integral bound for the excess `max (setConvMeasure A B x - r) 0` on a connected
compact abelian group. -/
theorem integral_max_setConvMeasure_sub_le [SecondCountableTopology G] [ConnectedSpace G]
    {A B : Set G} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {r : ℝ} (hr0 : 0 ≤ r) :
    ∫ x, max (setConvMeasure A B x - r) 0 ∂(Measure.addHaarProbMeasure G) ≤
      if r ≤ min (Measure.addHaarProbMeasure G A).toReal (Measure.addHaarProbMeasure G B).toReal
      then (Measure.addHaarProbMeasure G A).toReal * (Measure.addHaarProbMeasure G B).toReal -
        r * min 1 ((Measure.addHaarProbMeasure G A).toReal +
          (Measure.addHaarProbMeasure G B).toReal - r)
      else 0 := by
  set μ := Measure.addHaarProbMeasure G
  split_ifs with hr
  · rcases le_min_iff.mp hr with ⟨hrA, hrB⟩
    have hEq : (fun x : G ↦ max (setConvMeasure A B x - r) 0) =
        fun x ↦ setConvMeasure A B x - min r (setConvMeasure A B x) := by
      ext x
      rcases le_total r (setConvMeasure A B x) with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), min_eq_left h]
      · rw [max_eq_right (sub_nonpos.mpr h), min_eq_right h, sub_self]
    rw [hEq, integral_sub (integrable_setConvMeasure hA B)
      (integrable_min_setConvMeasure hA B r), integral_setConvMeasure hA hB]
    linarith [continuous_pollard hA hB hr0 hrA hrB]
  · have hEq : (fun x : G ↦ max (setConvMeasure A B x - r) 0) = fun _ ↦ 0 := by
      ext x
      apply max_eq_right
      have hle : setConvMeasure A B x ≤ min (μ A).toReal (μ B).toReal :=
        le_min (setConvMeasure_le_left A B x) (setConvMeasure_le_right A B x)
      linarith [not_le.mp hr]
    rw [hEq, integral_zero]

/-- **Kemperman's sumset theorem on connected compact abelian groups**: for nonempty compact
subsets `A, B` of a compact connected Hausdorff second-countable additive abelian group `G`,
`min 1 (μ A + μ B) ≤ μ (A + B)`. -/
theorem kemperman_sumset_connected [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    {A B : Set G} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    min 1 (Measure.addHaarProbMeasure G A + Measure.addHaarProbMeasure G B) ≤
      Measure.addHaarProbMeasure G (A + B) := by
  set μ := Measure.addHaarProbMeasure G
  have hAm : MeasurableSet A := hA.isClosed.measurableSet
  have hBm : MeasurableSet B := hB.isClosed.measurableSet
  have hABm : MeasurableSet (A + B) := (hA.add hB).isClosed.measurableSet
  by_cases ha0 : μ A = 0
  · rcases hAne with ⟨a, ha⟩
    rw [ha0, zero_add]
    calc
      min 1 (μ B) ≤ μ B := min_le_right _ _
      _ = μ (a +ᵥ B) := (measure_vadd μ a B).symm
      _ ≤ μ (A + B) := measure_mono (by
          rintro _ ⟨b, hb, rfl⟩
          dsimp only
          rw [vadd_eq_add]
          exact Set.add_mem_add ha hb)
  by_cases hb0 : μ B = 0
  · rcases hBne with ⟨b, hb⟩
    rw [hb0, add_zero]
    calc
      min 1 (μ A) ≤ μ A := min_le_right _ _
      _ = μ (b +ᵥ A) := (measure_vadd μ b A).symm
      _ ≤ μ (A + B) := measure_mono (by
          rintro _ ⟨a, ha, rfl⟩
          dsimp only
          rw [vadd_eq_add, add_comm b a]
          exact Set.add_mem_add ha hb)
  have ha_pos : 0 < (μ A).toReal := ENNReal.toReal_pos ha0 (measure_ne_top _ _)
  have hb_pos : 0 < (μ B).toReal := ENNReal.toReal_pos hb0 (measure_ne_top _ _)
  have hReal : min 1 ((μ A).toReal + (μ B).toReal) ≤ (μ (A + B)).toReal := by
    apply le_of_forall_pos_le_add
    intro ε hε
    set r : ℝ := min (min (μ A).toReal (μ B).toReal) ε
    have hr_pos : 0 < r := lt_min (lt_min ha_pos hb_pos) hε
    have hrA : r ≤ (μ A).toReal := le_trans (min_le_left _ _) (min_le_left _ _)
    have hrB : r ≤ (μ B).toReal := le_trans (min_le_left _ _) (min_le_right _ _)
    have hrε : r ≤ ε := min_le_right _ _
    have hpt : ∀ x : G, min r (setConvMeasure A B x) ≤ (A + B).indicator (fun _ ↦ r) x := by
      intro x
      by_cases hx : x ∈ A + B
      · simp [hx]
      · have hempty : B ∩ (fun y ↦ x - y) ⁻¹' A = ∅ := by
          ext y
          simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
          intro hyB hyA
          apply hx
          have : x = (x - y) + y := by abel
          rw [this]
          exact Set.add_mem_add hyA hyB
        have hconv0 : setConvMeasure A B x = 0 := by
          simp [setConvMeasure, hempty]
        simp [hx, hconv0, le_of_lt hr_pos]
    have hInt :
        ∫ x, min r (setConvMeasure A B x) ∂μ ≤ r * (μ (A + B)).toReal := by
      have h := integral_mono (integrable_min_setConvMeasure hAm B r)
        ((integrable_const r).indicator hABm) hpt
      rw [integral_indicator_const r hABm, smul_eq_mul, measureReal_def, mul_comm] at h
      exact h
    have hPoll := continuous_pollard hAm hBm (le_of_lt hr_pos) hrA hrB
    have hDiv : min 1 ((μ A).toReal + (μ B).toReal - r) ≤ (μ (A + B)).toReal :=
      le_of_mul_le_mul_left (le_trans hPoll hInt) hr_pos
    have hShift : min 1 ((μ A).toReal + (μ B).toReal) - ε ≤
        min 1 ((μ A).toReal + (μ B).toReal - r) := by
      refine le_min ?_ ?_
      · linarith [min_le_left (1 : ℝ) ((μ A).toReal + (μ B).toReal)]
      · linarith [min_le_right (1 : ℝ) ((μ A).toReal + (μ B).toReal)]
    linarith
  have hOfReal := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_min, ENNReal.ofReal_one,
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    at hOfReal
  exact hOfReal

/-- Non-vacuity check: `continuous_pollard` and `kemperman_sumset_connected` instantiate on the
compact connected circle `AddCircle (1 : ℝ)`. -/
private example :
    let A : Set (AddCircle (1 : ℝ)) := Metric.closedBall 0 (1 / 4)
    min 1 (Measure.addHaarProbMeasure (AddCircle (1 : ℝ)) A +
      Measure.addHaarProbMeasure (AddCircle (1 : ℝ)) A) ≤
      Measure.addHaarProbMeasure (AddCircle (1 : ℝ)) (A + A) := by
  intro A
  have hA : IsCompact A := isCompact_closedBall (0 : AddCircle (1 : ℝ)) (1 / 4)
  have hAne : A.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  exact kemperman_sumset_connected hA hA hAne hAne

end ContinuousPollard

end PaperLib.MeasureTheory
