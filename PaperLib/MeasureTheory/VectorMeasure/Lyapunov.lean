module

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# Lyapunov's Convexity Theorem for Atomless Signed Measures

This module establishes **Lyapunov's Convexity Theorem** for finite tuples of atomless signed
measures on an arbitrary measurable space $(\alpha, \Sigma)$ via Lindenstrauss's (1966) functional
analytic proof combining the Banach–Alaoglu and Krein–Milman theorems in the weak-$*$ dual of
$L^1(\mu_0)$:

1. **Intrinsic and $\mu$-dominated Lyapunov convexity**
   (`MeasureTheory.SignedMeasure.convex_range_of_isAtomless_totalVariation`,
   `MeasureTheory.SignedMeasure.convex_range_of_isAtomless`): for any finite tuple
   $\nu = (\nu_0, \dots, \nu_{d-1})$ of signed measures whose total variations are atomless
   (in particular, whenever $\nu_i \ll \mu$ for a $\sigma$-finite atomless measure $\mu$), the
   vector range
   \[
     \bigl\{(\nu_0(E), \dots, \nu_{d-1}(E)) \in \mathbb{R}^d : E \in \Sigma\bigr\}
   \]
   is convex.
2. **Proportional measurable splitting**
   (`MeasureTheory.SignedMeasure.exists_measurableSet_apply_eq_mul_of_isAtomless`): for every
   $\theta \in [0, 1]$, there exists $E \in \Sigma$ with $\nu_i(E) = \theta \, \nu_i(\alpha)$ for
   all $i$.
3. **Sharpness counterexamples**
   (`MeasureTheory.SignedMeasure.not_convex_range_dirac_real`,
   `MeasureTheory.SignedMeasure.not_convex_range_of_isAtomless_without_sigmaFinite`): showing
   that neither `IsAtomless` nor `SigmaFinite` on a dominating measure $\mu$ can be omitted.

## Main declarations

- `MeasureTheory.SignedMeasure.absolutelyContinuous_toENNRealVectorMeasure_iff`
- `MeasureTheory.SignedMeasure.convex_range_of_isAtomless_totalVariation`
- `MeasureTheory.SignedMeasure.convex_range_of_isAtomless`
- `MeasureTheory.SignedMeasure.convex_range_of_isAtomless_of_null`
- `MeasureTheory.SignedMeasure.exists_measurableSet_apply_eq_mul_of_isAtomless_totalVariation`
- `MeasureTheory.SignedMeasure.exists_measurableSet_apply_eq_mul_of_isAtomless`
- `MeasureTheory.SignedMeasure.exists_measurableSet_apply_eq_mul_of_isAtomless_of_null`
- `MeasureTheory.SignedMeasure.not_convex_range_dirac_real`
- `MeasureTheory.SignedMeasure.not_convex_range_of_isAtomless_without_sigmaFinite`
-/

public section

open Set Filter Function
open scoped ENNReal NNReal Topology

namespace MeasureTheory.SignedMeasure

section AtomlessSumAndAC

private lemma isAtomless_add {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    [IsAtomless μ₁] [IsAtomless μ₂] : IsAtomless (μ₁ + μ₂) where
  exists_lt_lt A hA hpos := by
    rw [add_apply] at hpos
    rcases eq_or_ne (μ₁ A) ∞ with h₁top | h₁fin
    · obtain ⟨B₁, hB₁, hB₁A, hμ₁B₁⟩ :=
        IsAtomless.exists_subset_measure_eq (μ := μ₁) hA (h₁top ▸ le_top : (1 : ℝ≥0∞) ≤ μ₁ A)
      rcases lt_or_eq_of_le (le_top : μ₂ B₁ ≤ ∞) with h₂fin | h₂top
      · refine ⟨B₁, hB₁, hB₁A, ?_, ?_⟩
        · rw [add_apply, hμ₁B₁]
          exact lt_of_lt_of_le zero_lt_one le_self_add
        · rw [add_apply, add_apply, h₁top, top_add, hμ₁B₁]
          exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, h₂fin⟩
      · obtain ⟨B₂, hB₂, hB₂B₁, hμ₂B₂⟩ :=
          IsAtomless.exists_subset_measure_eq (μ := μ₂) hB₁ (h₂top ▸ le_top : (1 : ℝ≥0∞) ≤ μ₂ B₁)
        refine ⟨B₂, hB₂, hB₂B₁.trans hB₁A, ?_, ?_⟩
        · rw [add_apply, hμ₂B₂]
          exact lt_of_lt_of_le zero_lt_one le_add_self
        · rw [add_apply, add_apply, h₁top, top_add, hμ₂B₂]
          exact ENNReal.add_lt_top.mpr
            ⟨((measure_mono hB₂B₁).trans_eq hμ₁B₁).trans_lt ENNReal.one_lt_top, ENNReal.one_lt_top⟩
    · rcases eq_or_ne (μ₂ A) ∞ with h₂top | h₂fin
      · obtain ⟨B₂, hB₂, hB₂A, hμ₂B₂⟩ :=
          IsAtomless.exists_subset_measure_eq (μ := μ₂) hA (h₂top ▸ le_top : (1 : ℝ≥0∞) ≤ μ₂ A)
        refine ⟨B₂, hB₂, hB₂A, ?_, ?_⟩
        · rw [add_apply, hμ₂B₂]
          exact lt_of_lt_of_le zero_lt_one le_add_self
        · rw [add_apply, add_apply, h₂top, add_top, hμ₂B₂]
          exact ENNReal.add_lt_top.mpr
            ⟨(measure_mono hB₂A).trans_lt (lt_top_iff_ne_top.mpr h₁fin), ENNReal.one_lt_top⟩
      · rcases add_pos_iff.mp hpos with h₁pos | h₂pos
        · obtain ⟨B, hB, hBA, hBpos, hBlt⟩ := IsAtomless.exists_lt_lt hA h₁pos
          have h₂Bfin : μ₂ B ≠ ∞ :=
            ((measure_mono hBA).trans_lt (lt_top_iff_ne_top.mpr h₂fin)).ne
          refine ⟨B, hB, hBA, ?_, ?_⟩
          · rw [add_apply]
            exact lt_of_lt_of_le hBpos le_self_add
          · rw [add_apply, add_apply]
            exact ENNReal.add_lt_add_of_lt_of_le h₂Bfin hBlt (measure_mono hBA)
        · obtain ⟨B, hB, hBA, hBpos, hBlt⟩ := IsAtomless.exists_lt_lt hA h₂pos
          have h₁Bfin : μ₁ B ≠ ∞ :=
            ((measure_mono hBA).trans_lt (lt_top_iff_ne_top.mpr h₁fin)).ne
          refine ⟨B, hB, hBA, ?_, ?_⟩
          · rw [add_apply]
            exact lt_of_lt_of_le hBpos le_add_self
          · rw [add_apply, add_apply]
            exact ENNReal.add_lt_add_of_le_of_lt h₁Bfin (measure_mono hBA) hBlt

private lemma isAtomless_finset_sum {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (hμ : ∀ i ∈ s, IsAtomless (μ i)) :
    IsAtomless (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.sum_insert has]
      have ha : IsAtomless (μ a) := hμ a (Finset.mem_insert_self a s)
      have hs : IsAtomless (∑ i ∈ s, μ i) := ih fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi)
      exact isAtomless_add

/-- Characterization of absolute continuity `s ≪ᵥ μ.toENNRealVectorMeasure` for a signed
measure `s` and a measure `μ` in terms of `μ`-null measurable sets. -/
theorem absolutelyContinuous_toENNRealVectorMeasure_iff {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (μ : Measure α) :
    s ≪ᵥ μ.toENNRealVectorMeasure ↔ ∀ E : Set α, MeasurableSet E → μ E = 0 → s E = 0 := by
  refine ⟨fun h E hE hμE ↦ h ?_, fun h ↦ VectorMeasure.AbsolutelyContinuous.mk fun E hE hμE ↦ ?_⟩
  · rwa [Measure.toENNRealVectorMeasure_apply_measurable hE]
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hE] at hμE
    exact h E hE hμE

private lemma isAtomless_totalVariation_of_ac {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [IsAtomless μ] {s : SignedMeasure α}
    (hs : s ≪ᵥ μ.toENNRealVectorMeasure) : IsAtomless s.totalVariation := by
  have hac : s.totalVariation ≪ μ := by
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hs
    exact hs
  exact IsAtomless.of_absolutelyContinuous hac

end AtomlessSumAndAC

section LindenstraussProof

private noncomputable def indLp {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    [IsFiniteMeasure μ₀] {E : Set α} (hE : MeasurableSet E) (c : ℝ := 1) : Lp ℝ 1 μ₀ :=
  indicatorConstLp 1 hE (measure_ne_top μ₀ E) c

private lemma indLp_smul {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    [IsFiniteMeasure μ₀] {E : Set α} (hE : MeasurableSet E) (c : ℝ) :
    indLp μ₀ hE c = c • indLp μ₀ hE 1 := by
  ext1
  simp only [indLp]
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hE) (hμs := measure_ne_top μ₀ E) (c := c),
    Lp.coeFn_smul c (indicatorConstLp 1 hE (measure_ne_top μ₀ E) (1 : ℝ)),
    indicatorConstLp_coeFn (p := 1) (hs := hE) (hμs := measure_ne_top μ₀ E) (c := (1 : ℝ))]
    with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, hx3, smul_eq_mul]
  by_cases hxE : x ∈ E <;> simp [hxE]

private noncomputable def integralWeakDual {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    (u : α → ℝ) (hu : Measurable u) (C : ℝ) (hub : ∀ᵐ x ∂μ₀, |u x| ≤ C) :
    WeakDual ℝ (Lp ℝ 1 μ₀) :=
  let L : Lp ℝ 1 μ₀ →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, u x * f x ∂μ₀
      map_add' := fun f g ↦ by
        have hf : Integrable (fun x ↦ u x * f x) μ₀ :=
          (L1.integrable_coeFn f).bdd_mul hu.aestronglyMeasurable
            (hub.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
        have hg : Integrable (fun x ↦ u x * g x) μ₀ :=
          (L1.integrable_coeFn g).bdd_mul hu.aestronglyMeasurable
            (hub.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
        rw [← integral_add hf hg]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun r f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
  StrongDual.toWeakDual <| LinearMap.mkContinuous L C fun f ↦ by
    change ‖∫ x, u x * f x ∂μ₀‖ ≤ C * ‖f‖
    have h1 : ‖∫ x, u x * f x ∂μ₀‖ ≤ ∫ x, ‖u x * f x‖ ∂μ₀ := norm_integral_le_integral_norm _
    have hfi : Integrable (fun x ↦ C * ‖f x‖) μ₀ := (L1.integrable_coeFn f).norm.const_mul C
    have h2 : ∫ x, ‖u x * f x‖ ∂μ₀ ≤ ∫ x, C * ‖f x‖ ∂μ₀ := by
      refine integral_mono_ae ?_ hfi ?_
      · exact ((L1.integrable_coeFn f).bdd_mul hu.aestronglyMeasurable
          (hub.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)).norm
      · filter_upwards [hub] with x hx
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have h3 : ∫ x, C * ‖f x‖ ∂μ₀ = C * ‖f‖ := by
      rw [integral_const_mul, L1.norm_def,
        integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
    exact h1.trans (h2.trans_eq h3)

private lemma integralWeakDual_apply {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    (u : α → ℝ) (hu : Measurable u) (C : ℝ) (hub : ∀ᵐ x ∂μ₀, |u x| ≤ C)
    (f : Lp ℝ 1 μ₀) :
    integralWeakDual μ₀ u hu C hub f = ∫ x, u x * f x ∂μ₀ := rfl

private lemma integralWeakDual_indLp {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    [IsFiniteMeasure μ₀] (u : α → ℝ) (hu : Measurable u) (C : ℝ)
    (hub : ∀ᵐ x ∂μ₀, |u x| ≤ C) {E : Set α} (hE : MeasurableSet E) :
    integralWeakDual μ₀ u hu C hub (indLp μ₀ hE 1) = ∫ x in E, u x ∂μ₀ := by
  rw [integralWeakDual_apply, ← integral_indicator hE]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hE) (hμs := measure_ne_top μ₀ E)
    (c := (1 : ℝ))] with x hx
  dsimp only [indLp]
  rw [hx]
  by_cases hxE : x ∈ E <;> simp [hxE]

private lemma norm_le_of_mem_indicatorBox {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    [IsFiniteMeasure μ₀] (φ : WeakDual ℝ (Lp ℝ 1 μ₀))
    (hφ : ∀ (E : Set α) (hE : MeasurableSet E),
      0 ≤ φ (indLp μ₀ hE 1) ∧ φ (indLp μ₀ hE 1) ≤ μ₀.real E)
    (f : Lp ℝ 1 μ₀) : |φ f| ≤ ‖f‖ := by
  have hp1 : (1 : ℝ≥0∞) ≠ ∞ := ENNReal.one_ne_top
  refine Lp.induction hp1 (fun g : Lp ℝ 1 μ₀ ↦ |φ g| ≤ ‖g‖) ?_ ?_ ?_ f
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    have hsmul : indicatorConstLp 1 hs hμs.ne c = c • indLp μ₀ hs 1 := indLp_smul μ₀ hs c
    rw [hsmul, map_smul, smul_eq_mul, abs_mul]
    change |c| * |φ (indLp μ₀ hs 1)| ≤ ‖c • indicatorConstLp 1 hs (measure_ne_top μ₀ s) 1‖
    rw [norm_smul, norm_indicatorConstLp one_ne_zero hp1, Real.norm_eq_abs, norm_one, one_mul,
      ENNReal.toReal_one, div_one, Real.rpow_one]
    have hbox := hφ s hs
    rw [abs_of_nonneg hbox.1]
    exact mul_le_mul_of_nonneg_left hbox.2 (abs_nonneg c)
  · intro g₁ g₂ hg₁ hg₂ hdisj ih₁ ih₂
    rw [map_add]
    have hnorm : ‖hg₁.toLp g₁ + hg₂.toLp g₂‖ = ‖hg₁.toLp g₁‖ + ‖hg₂.toLp g₂‖ := by
      rw [L1.norm_def, L1.norm_def, L1.norm_def,
        ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
        ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
        ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      have h_eq12 : ∫ x, ‖(hg₁.toLp g₁ + hg₂.toLp g₂) x‖ ∂μ₀ = ∫ x, ‖g₁ x + g₂ x‖ ∂μ₀ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (hg₁.toLp g₁) (hg₂.toLp g₂),
          hg₁.coeFn_toLp, hg₂.coeFn_toLp] with x hx h1 h2
        rw [hx, Pi.add_apply, h1, h2]
      have h_eq1 : ∫ x, ‖(hg₁.toLp g₁) x‖ ∂μ₀ = ∫ x, ‖g₁ x‖ ∂μ₀ := by
        refine integral_congr_ae ?_
        filter_upwards [hg₁.coeFn_toLp] with x h1
        rw [h1]
      have h_eq2 : ∫ x, ‖(hg₂.toLp g₂) x‖ ∂μ₀ = ∫ x, ‖g₂ x‖ ∂μ₀ := by
        refine integral_congr_ae ?_
        filter_upwards [hg₂.coeFn_toLp] with x h2
        rw [h2]
      rw [h_eq12, h_eq1, h_eq2,
        ← integral_add (hg₁.integrable le_rfl).norm (hg₂.integrable le_rfl).norm]
      refine integral_congr_ae (ae_of_all μ₀ fun x ↦ ?_)
      by_cases hx1 : g₁ x = 0
      · simp [hx1]
      · have hx2 : g₂ x = 0 := by
          by_contra hne
          exact Set.disjoint_left.1 hdisj hx1 hne
        simp [hx2]
    rw [hnorm]
    exact (abs_add_le _ _).trans (add_le_add ih₁ ih₂)
  · exact isClosed_le (WeakDual.toStrongDual φ).continuous.abs continuous_norm

private noncomputable def measureOfIndicatorFunctional {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) [IsFiniteMeasure μ₀] (φ : WeakDual ℝ (Lp ℝ 1 μ₀))
    (hφ : ∀ (E : Set α) (hE : MeasurableSet E),
      0 ≤ φ (indLp μ₀ hE 1) ∧ φ (indLp μ₀ hE 1) ≤ μ₀.real E) :
    Measure α :=
  Measure.ofMeasurable
    (fun E hE ↦ ENNReal.ofReal (φ (indLp μ₀ hE 1)))
    (by simp [indLp])
    (fun E hE hdisj ↦ by
      have hU : MeasurableSet (⋃ n, E n) := MeasurableSet.iUnion hE
      have hnonneg : ∀ n, 0 ≤ φ (indLp μ₀ (hE n) 1) := fun n ↦ (hφ (E n) (hE n)).1
      let part : ℕ → Set α := fun N ↦ ⋃ n ∈ Finset.range N, E n
      have hpart_meas : ∀ N, MeasurableSet (part N) := fun N ↦
        Finset.measurableSet_biUnion (Finset.range N) fun n _ ↦ hE n
      have hpart_ind : ∀ N,
          indLp μ₀ (hpart_meas N) 1 = ∑ n ∈ Finset.range N, indLp μ₀ (hE n) 1 := by
        intro N
        induction N with
        | zero => simp [part, indLp]
        | succ N ih =>
            have hdisj_N : Disjoint (part N) (E N) := by
              rw [Set.disjoint_iUnion_left]
              intro n
              rw [Set.disjoint_iUnion_left]
              intro hn
              exact hdisj (Finset.mem_range.mp hn).ne
            have hpart_succ : part (N + 1) = part N ∪ E N := by
              ext x
              simp only [part, mem_union, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
                le_iff_lt_or_eq]
              constructor
              · rintro ⟨i, hi | rfl, hxi⟩
                · exact Or.inl ⟨i, hi, hxi⟩
                · exact Or.inr hxi
              · rintro (⟨i, hi, hxi⟩ | hxN)
                · exact ⟨i, Or.inl hi, hxi⟩
                · exact ⟨N, Or.inr rfl, hxN⟩
            have h_eq : indLp μ₀ (hpart_meas (N + 1)) 1 =
                indLp μ₀ ((hpart_meas N).union (hE N)) 1 := by
              congr 1
            rw [h_eq, indLp, indicatorConstLp_disjoint_union (hpart_meas N) (hE N)
              (measure_ne_top μ₀ _) (measure_ne_top μ₀ _) hdisj_N 1, ← indLp, ← indLp, ih,
              Finset.sum_range_succ]
      have h_symmDiff_eq : ∀ N, symmDiff (part N) (⋃ n, E n) = ⋃ n ∈ {n | N ≤ n}, E n := by
        intro N
        ext x
        simp only [part, mem_symmDiff, mem_iUnion, Finset.mem_range, mem_ofPred_eq]
        constructor
        · rintro (⟨⟨n, _, hxn⟩, hnot⟩ | ⟨⟨n, hxn⟩, hnot⟩)
          · exact False.elim (hnot ⟨n, hxn⟩)
          · refine ⟨n, ?_, hxn⟩
            by_contra hlt
            exact hnot ⟨n, Nat.lt_of_not_ge hlt, hxn⟩
        · rintro ⟨n, hnN, hxn⟩
          refine Or.inr ⟨⟨n, hxn⟩, ?_⟩
          rintro ⟨m, hmN, hxm⟩
          have hnm : m = n := by
            by_contra hne
            exact Set.disjoint_left.1 (hdisj hne) hxm hxn
          omega
      have h_tendsto_meas :
          Tendsto (fun N ↦ μ₀ (symmDiff (part N) (⋃ n, E n))) atTop (𝓝 0) := by
        simp_rw [h_symmDiff_eq]
        let tail : ℕ → Set α := fun N ↦ ⋃ n ∈ {n | N ≤ n}, E n
        have htail_anti : Antitone tail := fun N M hNM x ↦ by
          simp only [tail, mem_iUnion, mem_ofPred_eq]
          rintro ⟨n, hn, hxn⟩
          exact ⟨n, hNM.trans hn, hxn⟩
        have htail_empty : (⋂ N, tail N) = ∅ := by
          ext x
          simp only [tail, mem_iInter, mem_iUnion, mem_ofPred_eq, mem_empty_iff_false, iff_false,
            not_forall, not_exists]
          by_cases hx : ∃ n, x ∈ E n
          · obtain ⟨n, hxn⟩ := hx
            refine ⟨n + 1, fun m hm hxm ↦ ?_⟩
            have hnm : n = m := by
              by_contra hne
              exact Set.disjoint_left.1 (hdisj hne) hxn hxm
            omega
          · push Not at hx
            exact ⟨0, fun m _ ↦ hx m⟩
        have h_lim := tendsto_measure_iInter_atTop (fun N ↦
          (MeasurableSet.biUnion (to_countable _) fun n _ ↦ hE n).nullMeasurableSet)
          htail_anti ⟨0, measure_ne_top μ₀ _⟩
        rwa [htail_empty, measure_empty] at h_lim
      have h_tendsto_lp : Tendsto (fun N ↦ indLp μ₀ (hpart_meas N) 1)
          atTop (𝓝 (indLp μ₀ hU 1)) :=
        tendsto_indicatorConstLp_set ENNReal.one_ne_top h_tendsto_meas
      have h_tendsto_phi :
          Tendsto (fun N ↦ ∑ n ∈ Finset.range N, φ (indLp μ₀ (hE n) 1))
            atTop (𝓝 (φ (indLp μ₀ hU 1))) := by
        have h_cont : Continuous (WeakDual.toStrongDual φ) := (WeakDual.toStrongDual φ).continuous
        have h_lim := h_cont.continuousAt.tendsto.comp h_tendsto_lp
        refine h_lim.congr fun N ↦ ?_
        change φ (indLp μ₀ (hpart_meas N) 1) = _
        rw [hpart_ind N, map_sum]
      have h_hasSum : HasSum (fun n ↦ φ (indLp μ₀ (hE n) 1)) (φ (indLp μ₀ hU 1)) :=
        hasSum_iff_tendsto_nat_of_nonneg hnonneg _ |>.mpr h_tendsto_phi
      rw [← h_hasSum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnonneg h_hasSum.summable])

private lemma measureOfIndicatorFunctional_apply {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) [IsFiniteMeasure μ₀] (φ : WeakDual ℝ (Lp ℝ 1 μ₀))
    (hφ : ∀ (E : Set α) (hE : MeasurableSet E),
      0 ≤ φ (indLp μ₀ hE 1) ∧ φ (indLp μ₀ hE 1) ≤ μ₀.real E)
    {E : Set α} (hE : MeasurableSet E) :
    measureOfIndicatorFunctional μ₀ φ hφ E = ENNReal.ofReal (φ (indLp μ₀ hE 1)) :=
  Measure.ofMeasurable_apply E hE

private lemma measureOfIndicatorFunctional_le {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) [IsFiniteMeasure μ₀] (φ : WeakDual ℝ (Lp ℝ 1 μ₀))
    (hφ : ∀ (E : Set α) (hE : MeasurableSet E),
      0 ≤ φ (indLp μ₀ hE 1) ∧ φ (indLp μ₀ hE 1) ≤ μ₀.real E) :
    measureOfIndicatorFunctional μ₀ φ hφ ≤ μ₀ := by
  rw [Measure.le_iff]
  intro E hE
  rw [measureOfIndicatorFunctional_apply μ₀ φ hφ hE]
  exact ENNReal.ofReal_le_of_le_toReal (hφ E hE).2

private lemma rnDeriv_le_one_of_le {α : Type*} [MeasurableSpace α] {μ_φ μ₀ : Measure α}
    [IsFiniteMeasure μ₀] (hμ_le : μ_φ ≤ μ₀) : μ_φ.rnDeriv μ₀ ≤ᵐ[μ₀] 1 := by
  have hμ_fin : IsFiniteMeasure μ_φ := isFiniteMeasure_of_le μ₀ hμ_le
  have hμ_ac : μ_φ ≪ μ₀ := Measure.absolutelyContinuous_of_le hμ_le
  let g : α → ℝ≥0∞ := μ_φ.rnDeriv μ₀
  have hg_meas : Measurable g := Measure.measurable_rnDeriv μ_φ μ₀
  by_contra hnot
  have hpos : 0 < μ₀ {x | 1 < g x} := by
    by_contra h0
    have h0' : μ₀ {x | 1 < g x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    exact hnot ((ae_iff.mpr (by simpa [g, not_le] using h0')))
  have hA_meas : MeasurableSet {x | 1 < g x} := measurableSet_lt measurable_const hg_meas
  have h_int_lt : ∫⁻ x in {x | 1 < g x}, (1 : α → ℝ≥0∞) x ∂μ₀ <
      ∫⁻ x in {x | 1 < g x}, g x ∂μ₀ := by
    refine setLIntegral_strict_mono hA_meas hpos.ne' hg_meas ?_ (ae_of_all μ₀ fun x hx ↦ hx)
    change ∫⁻ _ in {x | 1 < g x}, (1 : ℝ≥0∞) ∂μ₀ ≠ ∞
    rw [setLIntegral_one]
    exact measure_ne_top μ₀ _
  have h_int_eq : ∫⁻ x in {x | 1 < g x}, g x ∂μ₀ = μ_φ {x | 1 < g x} :=
    Measure.setLIntegral_rnDeriv hμ_ac _
  have h_one_eq : ∫⁻ x in {x | 1 < g x}, (1 : α → ℝ≥0∞) x ∂μ₀ = μ₀ {x | 1 < g x} :=
    setLIntegral_one _
  rw [h_int_eq, h_one_eq] at h_int_lt
  exact (hμ_le {x | 1 < g x}).not_gt h_int_lt

private lemma eq_integralWeakDual_of_mem_indicatorBox {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) [IsFiniteMeasure μ₀] (φ : WeakDual ℝ (Lp ℝ 1 μ₀))
    (hφ : ∀ (E : Set α) (hE : MeasurableSet E),
      0 ≤ φ (indLp μ₀ hE 1) ∧ φ (indLp μ₀ hE 1) ≤ μ₀.real E) :
    let μ_φ : Measure α := measureOfIndicatorFunctional μ₀ φ hφ
    let g_r : α → ℝ := fun x ↦ (μ_φ.rnDeriv μ₀ x).toReal
    ∃ (hg_r_meas : Measurable g_r) (hg_r_bounds : ∀ᵐ x ∂μ₀, 0 ≤ g_r x ∧ g_r x ≤ 1),
      φ = integralWeakDual μ₀ g_r hg_r_meas 1
        (hg_r_bounds.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) := by
  intro μ_φ g_r
  have hμ_le : μ_φ ≤ μ₀ := measureOfIndicatorFunctional_le μ₀ φ hφ
  have hμ_fin : IsFiniteMeasure μ_φ := isFiniteMeasure_of_le μ₀ hμ_le
  have hμ_ac : μ_φ ≪ μ₀ := Measure.absolutelyContinuous_of_le hμ_le
  have hg_meas : Measurable (μ_φ.rnDeriv μ₀) := Measure.measurable_rnDeriv μ_φ μ₀
  have hg_r_meas : Measurable g_r := ENNReal.measurable_toReal.comp hg_meas
  have hg_le_one : μ_φ.rnDeriv μ₀ ≤ᵐ[μ₀] 1 := rnDeriv_le_one_of_le hμ_le
  have hg_r_bounds : ∀ᵐ x ∂μ₀, 0 ≤ g_r x ∧ g_r x ≤ 1 := by
    filter_upwards [hg_le_one] with x hx
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)⟩
  refine ⟨hg_r_meas, hg_r_bounds, ?_⟩
  let ψ_g := integralWeakDual μ₀ g_r hg_r_meas 1
    (hg_r_bounds.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
  refine DFunLike.ext φ ψ_g fun f ↦ ?_
  have h_ind_eq : ∀ (E : Set α) (hE : MeasurableSet E),
      φ (indLp μ₀ hE 1) = ψ_g (indLp μ₀ hE 1) := by
    intro E hE
    dsimp only [ψ_g]
    rw [integralWeakDual_indLp μ₀ g_r hg_r_meas 1 _ hE]
    have hg_lt_top : ∀ᵐ x ∂μ₀, μ_φ.rnDeriv μ₀ x < ⊤ :=
      hg_le_one.mono fun x hx ↦ hx.trans_lt ENNReal.one_lt_top
    have h_int_toReal : ∫ x in E, g_r x ∂μ₀ = (∫⁻ x in E, μ_φ.rnDeriv μ₀ x ∂μ₀).toReal := by
      dsimp only [g_r]
      exact integral_toReal (μ := μ₀.restrict E) hg_meas.aemeasurable
        (ae_restrict_of_ae hg_lt_top)
    rw [h_int_toReal, Measure.setLIntegral_rnDeriv hμ_ac E,
      measureOfIndicatorFunctional_apply μ₀ φ hφ hE, ENNReal.toReal_ofReal (hφ E hE).1]
  have h_diff_zero : ∀ f : Lp ℝ 1 μ₀, φ f - ψ_g f = 0 := by
    refine Lp.induction ENNReal.one_ne_top (fun f : Lp ℝ 1 μ₀ ↦ φ f - ψ_g f = 0) ?_ ?_ ?_
    · intro c s hs _
      rw [Lp.simpleFunc.coe_indicatorConst]
      change φ (indLp μ₀ hs c) - ψ_g (indLp μ₀ hs c) = 0
      rw [indLp_smul μ₀ hs c, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h_ind_eq s hs,
        sub_self]
    · intro f₁ f₂ _ _ _ ih₁ ih₂
      rw [map_add, map_add, add_sub_add_comm, ih₁, ih₂, add_zero]
    · exact isClosed_eq
        ((WeakDual.toStrongDual φ).continuous.sub (WeakDual.toStrongDual ψ_g).continuous)
        continuous_const
  exact sub_eq_zero.mp (h_diff_zero f)

private lemma indicatorBox_add_mem {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    [IsFiniteMeasure μ₀] {g_r u : α → ℝ} (hg : Measurable g_r) (hu : Measurable u)
    (hg_b : ∀ᵐ x ∂μ₀, 0 ≤ g_r x ∧ g_r x ≤ 1) {C : ℝ} (hu_b : ∀ᵐ x ∂μ₀, |u x| ≤ C)
    (h_sum_b : ∀ᵐ x ∂μ₀, 0 ≤ g_r x + u x ∧ g_r x + u x ≤ 1)
    {φ : WeakDual ℝ (Lp ℝ 1 μ₀)}
    (hφ : φ = integralWeakDual μ₀ g_r hg 1
      (hg_b.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1], hx.2⟩))
    (E : Set α) (hE : MeasurableSet E) :
    let ψ := integralWeakDual μ₀ u hu C hu_b
    0 ≤ (φ + ψ) (indLp μ₀ hE 1) ∧ (φ + ψ) (indLp μ₀ hE 1) ≤ μ₀.real E := by
  intro ψ
  have h_lin : (φ + ψ) (indLp μ₀ hE 1) = φ (indLp μ₀ hE 1) + ψ (indLp μ₀ hE 1) := rfl
  rw [h_lin, hφ]
  dsimp only [ψ]
  rw [integralWeakDual_indLp μ₀ g_r hg 1 _ hE, integralWeakDual_indLp μ₀ u hu C _ hE,
    ← integral_add (Integrable.of_bound hg.aestronglyMeasurable 1
        (hg_b.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)).integrableOn
      (Integrable.of_bound hu.aestronglyMeasurable C
        (hu_b.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hx)).integrableOn]
  refine ⟨integral_nonneg_of_ae (ae_restrict_of_ae (h_sum_b.mono fun x hx ↦ hx.1)), ?_⟩
  have h_rhs : μ₀.real E = ∫ _ in E, (1 : ℝ) ∂μ₀ := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [h_rhs]
  refine integral_mono_ae ?_ (integrable_const (1 : ℝ)).integrableOn
    (ae_restrict_of_ae (h_sum_b.mono fun x hx ↦ hx.2))
  exact (Integrable.of_bound (hg.add hu).aestronglyMeasurable 1
    (h_sum_b.mono fun x hx ↦ by
      rw [Real.norm_eq_abs]
      change |g_r x + u x| ≤ 1
      rw [abs_of_nonneg hx.1]
      exact hx.2)).integrableOn

private lemma ae_zero_or_one_of_extremePoint {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) [IsFiniteMeasure μ₀] [IsAtomless μ₀] {d : ℕ}
    (ν : Fin d → SignedMeasure α) (h_rn : Fin d → Lp ℝ 1 μ₀)
    (h_rn_ae : ∀ i : Fin d, (h_rn i : α → ℝ) =ᵐ[μ₀] (ν i).rnDeriv μ₀)
    {y : Fin d → ℝ} {φ : WeakDual ℝ (Lp ℝ 1 μ₀)}
    (hφ_ext : φ ∈ extremePoints ℝ ({ψ : WeakDual ℝ (Lp ℝ 1 μ₀) |
      ∀ (E : Set α) (hE : MeasurableSet E),
        0 ≤ ψ (indLp μ₀ hE 1) ∧ ψ (indLp μ₀ hE 1) ≤ μ₀.real E} ∩
      (fun ψ i ↦ ψ (h_rn i)) ⁻¹' {y}))
    {g_r : α → ℝ} (hg_r_meas : Measurable g_r)
    (hg_r_bounds : ∀ᵐ x ∂μ₀, 0 ≤ g_r x ∧ g_r x ≤ 1)
    (hφ_eq_ψg : φ = integralWeakDual μ₀ g_r hg_r_meas 1
      (hg_r_bounds.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)) :
    ∀ᵐ x ∂μ₀, g_r x = 0 ∨ g_r x = 1 := by
  classical
  let K : Set (WeakDual ℝ (Lp ℝ 1 μ₀)) :=
    {ψ | ∀ (E : Set α) (hE : MeasurableSet E),
      0 ≤ ψ (indLp μ₀ hE 1) ∧ ψ (indLp μ₀ hE 1) ≤ μ₀.real E}
  let Λ : WeakDual ℝ (Lp ℝ 1 μ₀) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun ψ i ↦ ψ (h_rn i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hΛ_φ : Λ φ = y := hφ_ext.1.2
  by_contra h_ae01
  have h_pos_open : 0 < μ₀ {x | 0 < g_r x ∧ g_r x < 1} := by
    by_contra h0
    have h_ae_not : ∀ᵐ x ∂μ₀, ¬ (0 < g_r x ∧ g_r x < 1) :=
      ae_iff.mpr (by simpa using nonpos_iff_eq_zero.mp (not_lt.mp h0))
    apply h_ae01
    filter_upwards [hg_r_bounds, h_ae_not] with x ⟨hx0, hx1⟩ hnot
    rcases eq_or_lt_of_le hx0 with hx0' | hx0'
    · exact Or.inl hx0'.symm
    · rcases eq_or_lt_of_le hx1 with hx1' | hx1'
      · exact Or.inr hx1'
      · exact (hnot ⟨hx0', hx1'⟩).elim
  let A_seq : ℕ → Set α := fun n ↦
    {x | (1 : ℝ) / (n + 2) ≤ g_r x ∧ g_r x ≤ 1 - (1 : ℝ) / (n + 2)}
  have h_union_eq : {x | 0 < g_r x ∧ g_r x < 1} = ⋃ n : ℕ, A_seq n := by
    ext x
    simp only [A_seq, mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨hx0, hx1⟩ ↦ ?_, fun ⟨n, hn1, hn2⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hx0 (sub_pos.mpr hx1))
      have hn' : (1 : ℝ) / (n + 2) < min (g_r x) (1 - g_r x) :=
        lt_of_le_of_lt (by gcongr; linarith) hn
      exact ⟨n, (lt_min_iff.mp hn').1.le, by linarith [(lt_min_iff.mp hn').2]⟩
    · have hpos_eps : (0 : ℝ) < 1 / (n + 2) := by positivity
      exact ⟨hpos_eps.trans_le hn1, hn2.trans_lt (sub_lt_self 1 hpos_eps)⟩
  obtain ⟨n, hAn_pos⟩ : ∃ n : ℕ, 0 < μ₀ (A_seq n) := by
    by_contra hno
    push Not at hno
    exact h_pos_open.ne' (h_union_eq ▸ measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hno n))
  let ε : ℝ := 1 / (n + 2)
  have hε_pos : 0 < ε := by positivity
  let A : Set α := A_seq n
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const hg_r_meas).inter
      (measurableSet_le hg_r_meas measurable_const)
  have hd_ne0 : ((d : ℝ≥0∞) + 1) ≠ 0 := by positivity
  have hd_netop : ((d : ℝ≥0∞) + 1) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top d, ENNReal.one_ne_top⟩
  have hsum_t : ∑ _j ∈ (Finset.univ : Finset (Fin (d + 1))), μ₀ A / (d + 1) = μ₀ A := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    exact ENNReal.mul_div_cancel hd_ne0 hd_netop
  obtain ⟨B, hB_meas, hB_disj, hB_union, hB_eq⟩ :=
    IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq hA_meas (measure_lt_top μ₀ A)
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin (d + 1))).Nonempty) hsum_t
  have hB_pos : ∀ j : Fin (d + 1), 0 < μ₀ (B j) := fun j ↦
    (hB_eq j (Finset.mem_univ j)) ▸ ENNReal.div_pos hAn_pos.ne' hd_netop
  let T : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun c i ↦ ∑ j : Fin (d + 1), c j * ∫ x in B j, (ν i).rnDeriv μ₀ x ∂μ₀
      map_add' := fun c₁ c₂ ↦ by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by ext i; simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have h_finrank : Module.finrank ℝ (Fin d → ℝ) < Module.finrank ℝ (Fin (d + 1) → ℝ) := by simp
  obtain ⟨c₀, hc₀_ker, hc₀_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt h_finrank)
  let M : ℝ := ‖c₀‖
  have hM_pos : 0 < M := norm_pos_iff.mpr hc₀_ne
  let c : Fin (d + 1) → ℝ := fun j ↦ (ε / M) * c₀ j
  have hc_ne : c ≠ 0 := fun hc0 ↦ hc₀_ne <| funext fun j ↦
    (mul_eq_zero.mp (congr_fun hc0 j)).resolve_left (div_pos hε_pos hM_pos).ne'
  have hc_bound : ∀ j : Fin (d + 1), |c j| ≤ ε := fun j ↦ by
    rw [abs_mul, abs_of_pos (div_pos hε_pos hM_pos), ← Real.norm_eq_abs]
    calc (ε / M) * ‖c₀ j‖ ≤ (ε / M) * M :=
          mul_le_mul_of_nonneg_left (norm_le_pi_norm c₀ j) (div_pos hε_pos hM_pos).le
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  have hTc : T c = 0 := by
    have hc_smul : c = (ε / M) • c₀ := rfl
    rw [hc_smul, map_smul, LinearMap.mem_ker.mp hc₀_ker, smul_zero]
  let u : α → ℝ := fun x ↦ ∑ j : Fin (d + 1), (B j).indicator (fun _ ↦ c j) x
  have hu_meas : Measurable u := Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.indicator (hB_meas j (Finset.mem_univ j))
  have hu_on_B : ∀ j₀ : Fin (d + 1), ∀ x ∈ B j₀, u x = c j₀ := by
    intro j₀ x hxj₀
    dsimp only [u]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have h_other : ∑ j ∈ Finset.univ.erase j₀, (B j).indicator (fun _ ↦ c j) x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [Set.disjoint_right.1
          (hB_disj (Finset.mem_univ j) (Finset.mem_univ j₀) (Finset.mem_erase.mp hj).1) hxj₀]
    simp [hxj₀, h_other]
  have hu_bound : ∀ x : α, |u x| ≤ ε := fun x ↦ by
    by_cases hx : ∃ j₀ : Fin (d + 1), x ∈ B j₀
    · obtain ⟨j₀, hxj₀⟩ := hx
      rw [hu_on_B j₀ x hxj₀]
      exact hc_bound j₀
    · push Not at hx
      have h0 : u x = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hx j]
      rw [h0, abs_zero]
      exact hε_pos.le
  have hu_support_A : ∀ x : α, x ∉ A → u x = 0 := fun x hxA ↦
    Finset.sum_eq_zero fun j _ ↦ by
      have hxBj : x ∉ B j := fun h ↦
        hxA (hB_union ▸ mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_univ j, h⟩⟩)
      simp [hxBj]
  let ψ := integralWeakDual μ₀ u hu_meas ε (ae_of_all μ₀ hu_bound)
  have h_pert_bounds : ∀ᵐ x ∂μ₀, (0 ≤ g_r x + u x ∧ g_r x + u x ≤ 1) ∧
      (0 ≤ g_r x - u x ∧ g_r x - u x ≤ 1) := by
    filter_upwards [hg_r_bounds] with x ⟨hx0, hx1⟩
    by_cases hxA : x ∈ A
    · have hA_x : ε ≤ g_r x ∧ g_r x ≤ 1 - ε := hxA
      have hu_x : -ε ≤ u x ∧ u x ≤ ε := abs_le.mp (hu_bound x)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [hu_support_A x hxA, add_zero, sub_zero]
      exact ⟨⟨hx0, hx1⟩, ⟨hx0, hx1⟩⟩
  have h_add_K : φ + ψ ∈ K := indicatorBox_add_mem μ₀ hg_r_meas hu_meas hg_r_bounds
    (ae_of_all μ₀ hu_bound) (h_pert_bounds.mono fun _ hx ↦ hx.1) hφ_eq_ψg
  have h_sub_K : φ - ψ ∈ K := by
    have h_neg : -ψ = integralWeakDual μ₀ (-u) hu_meas.neg ε
        (ae_of_all μ₀ fun x ↦ by simpa using hu_bound x) := by
      refine DFunLike.ext _ _ fun f ↦ ?_
      change -ψ f = _
      rw [integralWeakDual_apply, integralWeakDual_apply, ← integral_neg]
      refine integral_congr_ae (ae_of_all μ₀ fun x ↦ by simp)
    rw [sub_eq_add_neg, h_neg]
    exact indicatorBox_add_mem μ₀ hg_r_meas hu_meas.neg hg_r_bounds
      (ae_of_all μ₀ fun x ↦ by simpa using hu_bound x)
      (h_pert_bounds.mono fun x hx ↦ by simpa [sub_eq_add_neg] using hx.2) hφ_eq_ψg
  have hΛ_ψ : Λ ψ = 0 := by
    ext i
    change ψ (h_rn i) = 0
    rw [integralWeakDual_apply]
    have h_integrand : (fun x ↦ u x * (h_rn i) x) =ᵐ[μ₀]
        fun x ↦ ∑ j : Fin (d + 1), (B j).indicator (fun _ ↦ c j) x * (ν i).rnDeriv μ₀ x := by
      filter_upwards [h_rn_ae i] with x hx
      dsimp only [u]
      rw [hx, Finset.sum_mul]
    have h_term_int : ∀ j : Fin (d + 1), Integrable
        (fun x ↦ (B j).indicator (fun _ ↦ c j) x * (ν i).rnDeriv μ₀ x) μ₀ := fun j ↦
      (SignedMeasure.integrable_rnDeriv (ν i) μ₀).bdd_mul (c := |c j|)
        (measurable_const.indicator (hB_meas j (Finset.mem_univ j))).aestronglyMeasurable
        (ae_of_all μ₀ fun x ↦ by by_cases hx : x ∈ B j <;> simp [hx, Real.norm_eq_abs])
    have h_sum_int : ∀ s : Finset (Fin (d + 1)),
        Integrable (fun x ↦ ∑ j ∈ s, (B j).indicator (fun _ ↦ c j) x * (ν i).rnDeriv μ₀ x) μ₀ ∧
        ∫ x, ∑ j ∈ s, (B j).indicator (fun _ ↦ c j) x * (ν i).rnDeriv μ₀ x ∂μ₀ =
          ∑ j ∈ s, ∫ x, (B j).indicator (fun _ ↦ c j) x * (ν i).rnDeriv μ₀ x ∂μ₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
          simp_rw [Finset.sum_insert has]
          exact ⟨(h_term_int a).add ih.1,
            (integral_add (h_term_int a) ih.1).trans (congrArg _ ih.2)⟩
    rw [integral_congr_ae h_integrand, (h_sum_int Finset.univ).2]
    have h_term : ∀ j : Fin (d + 1),
        ∫ x, (B j).indicator (fun _ ↦ c j) x * (ν i).rnDeriv μ₀ x ∂μ₀ =
          c j * ∫ x in B j, (ν i).rnDeriv μ₀ x ∂μ₀ := fun j ↦ by
      rw [← integral_const_mul, ← integral_indicator (hB_meas j (Finset.mem_univ j))]
      refine integral_congr_ae (ae_of_all μ₀ fun x ↦ ?_)
      by_cases hx : x ∈ B j <;> simp [hx]
    simp_rw [h_term]
    exact congr_fun hTc i
  have h_add_Ky : φ + ψ ∈ K ∩ ⇑Λ ⁻¹' {y} := ⟨h_add_K, by simp [Λ, hΛ_φ, hΛ_ψ]⟩
  have h_sub_Ky : φ - ψ ∈ K ∩ ⇑Λ ⁻¹' {y} := ⟨h_sub_K, by simp [Λ, hΛ_φ, hΛ_ψ]⟩
  have h_mid : φ ∈ openSegment ℝ (φ + ψ) (φ - ψ) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    refine DFunLike.ext _ φ fun f ↦ ?_
    change (1 / 2 : ℝ) * (φ f + ψ f) + (1 / 2 : ℝ) * (φ f - ψ f) = φ f
    ring
  have hψ_zero : ψ = 0 :=
    add_left_cancel (a := φ) ((hφ_ext.2 h_add_Ky h_sub_Ky h_mid).trans (add_zero φ).symm)
  obtain ⟨j₀, hcj₀⟩ : ∃ j₀ : Fin (d + 1), c j₀ ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hc_ne (funext hno)
  have h_eval_j₀ : ψ (indLp μ₀ (hB_meas j₀ (Finset.mem_univ j₀)) 1) = c j₀ * μ₀.real (B j₀) := by
    rw [integralWeakDual_indLp μ₀ u hu_meas ε _ (hB_meas j₀ (Finset.mem_univ j₀))]
    have h_eq_on : ∫ x in B j₀, u x ∂μ₀ = ∫ _ in B j₀, c j₀ ∂μ₀ :=
      setIntegral_congr_fun (hB_meas j₀ (Finset.mem_univ j₀)) (hu_on_B j₀)
    rw [h_eq_on, setIntegral_const, smul_eq_mul, mul_comm]
  have h_prod_ne : c j₀ * μ₀.real (B j₀) ≠ 0 := by
    refine mul_ne_zero hcj₀ ?_
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨(hB_pos j₀).ne', measure_ne_top μ₀ _⟩
  have h_zero_apply : ψ (indLp μ₀ (hB_meas j₀ (Finset.mem_univ j₀)) 1) = 0 := by
    rw [hψ_zero]
    rfl
  exact h_prod_ne (h_eval_j₀.symm.trans h_zero_apply)

private lemma exists_measurableSet_apply_eq_add_mul_of_isAtomless_totalVariation
    {α : Type*} [MeasurableSpace α] {d : ℕ} (ν : Fin d → SignedMeasure α)
    (hν : ∀ i, IsAtomless (ν i).totalVariation)
    {E₁ E₂ : Set α} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ E : Set α, MeasurableSet E ∧ ∀ i : Fin d, ν i E = a * ν i E₁ + b * ν i E₂ := by
  classical
  let μ₀ : Measure α := Measure.sum fun i : Fin d ↦ (ν i).totalVariation
  have hμ₀_fin : IsFiniteMeasure μ₀ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top (ν i).totalVariation Set.univ
  have hμ₀_atom : IsAtomless μ₀ := by
    dsimp only [μ₀]
    rw [Measure.sum_fintype]
    exact isAtomless_finset_sum Finset.univ _ fun i _ ↦ hν i
  have hν_ac : ∀ i : Fin d, ν i ≪ᵥ μ₀.toENNRealVectorMeasure := by
    intro i
    rw [absolutelyContinuous_toENNRealVectorMeasure_iff]
    intro E hE hμ₀E
    rw [Measure.sum_apply _ hE, tsum_fintype] at hμ₀E
    exact SignedMeasure.null_of_totalVariation_zero (ν i)
      ((Finset.sum_eq_zero_iff.mp hμ₀E) i (Finset.mem_univ i))
  let K : Set (WeakDual ℝ (Lp ℝ 1 μ₀)) :=
    {φ | ∀ (E : Set α) (hE : MeasurableSet E),
      0 ≤ φ (indLp μ₀ hE 1) ∧ φ (indLp μ₀ hE 1) ≤ μ₀.real E}
  have hK_closed : IsClosed K := by
    have h_eq : K = ⋂ (E : Set α) (hE : MeasurableSet E),
        (fun φ : WeakDual ℝ (Lp ℝ 1 μ₀) ↦ φ (indLp μ₀ hE 1)) ⁻¹' Set.Icc 0 (μ₀.real E) := by
      ext φ
      simp [K]
    rw [h_eq]
    exact isClosed_iInter fun E ↦ isClosed_iInter fun hE ↦
      isClosed_Icc.preimage (WeakDual.continuous_eval continuous_id (indLp μ₀ hE 1))
  have hK_sub : K ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
    intro φ hφ
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul, Real.norm_eq_abs]
    exact norm_le_of_mem_indicatorBox μ₀ φ hφ f
  have hK_compact : IsCompact K :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (Lp ℝ 1 μ₀)) 1).of_isClosed_subset
      hK_closed hK_sub
  have hK_convex : Convex ℝ K := by
    intro φ₁ hφ₁ φ₂ hφ₂ r₁ r₂ hr₁ hr₂ hr12 E hE
    have h1 := hφ₁ E hE
    have h2 := hφ₂ E hE
    have h_lin : (r₁ • φ₁ + r₂ • φ₂) (indLp μ₀ hE 1) =
        r₁ * φ₁ (indLp μ₀ hE 1) + r₂ * φ₂ (indLp μ₀ hE 1) := rfl
    rw [h_lin]
    refine ⟨add_nonneg (mul_nonneg hr₁ h1.1) (mul_nonneg hr₂ h2.1), ?_⟩
    calc r₁ * φ₁ (indLp μ₀ hE 1) + r₂ * φ₂ (indLp μ₀ hE 1)
        ≤ r₁ * μ₀.real E + r₂ * μ₀.real E :=
          add_le_add (mul_le_mul_of_nonneg_left h1.2 hr₁) (mul_le_mul_of_nonneg_left h2.2 hr₂)
      _ = (r₁ + r₂) * μ₀.real E := (add_mul r₁ r₂ _).symm
      _ = μ₀.real E := by rw [hr12, one_mul]
  let h_rn : Fin d → Lp ℝ 1 μ₀ := fun i ↦
    (memLp_one_iff_integrable.2 (SignedMeasure.integrable_rnDeriv (ν i) μ₀)).toLp
      ((ν i).rnDeriv μ₀)
  let Λ : WeakDual ℝ (Lp ℝ 1 μ₀) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun φ i ↦ φ (h_rn i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hΛ_cont : Continuous Λ :=
    continuous_pi fun i ↦ WeakDual.continuous_eval continuous_id (h_rn i)
  let φ_set : ∀ E : Set α, MeasurableSet E → WeakDual ℝ (Lp ℝ 1 μ₀) := fun E hE ↦
    integralWeakDual μ₀ (E.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hE) 1
      (ae_of_all μ₀ fun x ↦ by by_cases hx : x ∈ E <;> simp [hx])
  have hφ_set_mem : ∀ (E : Set α) (hE : MeasurableSet E), φ_set E hE ∈ K := by
    intro E hE A hA
    dsimp only [φ_set]
    rw [integralWeakDual_indLp μ₀ _ _ 1 _ hA]
    have hint_eq : ∫ x in A, E.indicator (fun _ ↦ (1 : ℝ)) x ∂μ₀ = μ₀.real (A ∩ E) := by
      rw [← integral_indicator hA]
      have h_ind : A.indicator (E.indicator fun _ ↦ (1 : ℝ)) = (A ∩ E).indicator 1 := by
        ext x
        by_cases hxA : x ∈ A <;> by_cases hxE : x ∈ E <;> simp [hxA, hxE]
      rw [h_ind, integral_indicator_one (hA.inter hE)]
    rw [hint_eq]
    exact ⟨measureReal_nonneg, measureReal_mono inter_subset_left (measure_ne_top μ₀ A)⟩
  have hΛ_φ_set : ∀ (E : Set α) (hE : MeasurableSet E) (i : Fin d), Λ (φ_set E hE) i = ν i E := by
    intro E hE i
    change (φ_set E hE) (h_rn i) = ν i E
    dsimp only [φ_set]
    rw [integralWeakDual_apply]
    have h_eq : ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x * (h_rn i) x ∂μ₀ =
        ∫ x in E, (ν i).rnDeriv μ₀ x ∂μ₀ := by
      rw [← integral_indicator hE]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_one_iff_integrable.2
        (SignedMeasure.integrable_rnDeriv (ν i) μ₀)).coeFn_toLp] with x hx
      rw [hx]
      by_cases hxE : x ∈ E <;> simp [hxE]
    rw [h_eq, ← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv (ν i) μ₀) hE,
      SignedMeasure.withDensityᵥ_rnDeriv_eq (ν i) μ₀ (hν_ac i)]
  let φ₀ : WeakDual ℝ (Lp ℝ 1 μ₀) := a • φ_set E₁ hE₁ + b • φ_set E₂ hE₂
  have hφ₀_mem : φ₀ ∈ K := hK_convex (hφ_set_mem E₁ hE₁) (hφ_set_mem E₂ hE₂) ha hb hab
  let y : Fin d → ℝ := Λ φ₀
  have hy_eq : ∀ i : Fin d, y i = a * ν i E₁ + b * ν i E₂ := fun i ↦ by
    have h_lin : (a • φ_set E₁ hE₁ + b • φ_set E₂ hE₂) (h_rn i) =
        a * (φ_set E₁ hE₁) (h_rn i) + b * (φ_set E₂ hE₂) (h_rn i) := rfl
    change (a • φ_set E₁ hE₁ + b • φ_set E₂ hE₂) (h_rn i) = _
    rw [h_lin]
    exact congrArg₂ (· + ·)
      (congrArg (a * ·) (hΛ_φ_set E₁ hE₁ i)) (congrArg (b * ·) (hΛ_φ_set E₂ hE₂ i))
  have h_lcs : LocallyConvexSpace ℝ (WeakDual ℝ (Lp ℝ 1 μ₀)) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ (Lp ℝ 1 μ₀))))
  obtain ⟨φ, hφ_ext⟩ :=
    (hK_compact.inter_right (isClosed_singleton.preimage hΛ_cont)).extremePoints_nonempty
      ⟨φ₀, hφ₀_mem, rfl⟩
  obtain ⟨hg_r_meas, hg_r_bounds, hφ_eq_ψg⟩ :=
    eq_integralWeakDual_of_mem_indicatorBox μ₀ φ hφ_ext.1.1
  let g_r : α → ℝ := fun x ↦ (measureOfIndicatorFunctional μ₀ φ hφ_ext.1.1 |>.rnDeriv μ₀ x).toReal
  have h_ae01 : ∀ᵐ x ∂μ₀, g_r x = 0 ∨ g_r x = 1 :=
    ae_zero_or_one_of_extremePoint μ₀ ν h_rn
      (fun i ↦ (memLp_one_iff_integrable.2 (SignedMeasure.integrable_rnDeriv (ν i) μ₀)).coeFn_toLp)
      hφ_ext hg_r_meas hg_r_bounds hφ_eq_ψg
  let S : Set α := {x | g_r x = 1}
  have hS : MeasurableSet S := hg_r_meas (measurableSet_singleton 1)
  refine ⟨S, hS, fun i ↦ ?_⟩
  have hy_int : y i = ∫ x, g_r x * (ν i).rnDeriv μ₀ x ∂μ₀ := by
    dsimp only [y]
    rw [← hφ_ext.1.2]
    change φ (h_rn i) = _
    rw [hφ_eq_ψg, integralWeakDual_apply]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_one_iff_integrable.2
      (SignedMeasure.integrable_rnDeriv (ν i) μ₀)).coeFn_toLp] with x hx
    rw [hx]
  rw [← hy_eq i, hy_int]
  have h_ind_eq : ∫ x, g_r x * (ν i).rnDeriv μ₀ x ∂μ₀ = ∫ x in S, (ν i).rnDeriv μ₀ x ∂μ₀ := by
    rw [← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [h_ae01] with x hx
    rcases hx with hx0 | hx1
    · have hnot : x ∉ S := by simp [S, hx0]
      simp [hx0, hnot]
    · have hmem : x ∈ S := hx1
      simp [hx1, hmem]
  rw [h_ind_eq, ← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv (ν i) μ₀) hS,
    SignedMeasure.withDensityᵥ_rnDeriv_eq (ν i) μ₀ (hν_ac i)]

end LindenstraussProof

section MainTheorems

/-- **Lyapunov's Convexity Theorem (intrinsic total-variation form)**: for any finite tuple
$\nu = (\nu_0, \dots, \nu_{d-1})$ of signed measures on an arbitrary measurable space $(\alpha,
\Sigma)$ whose total-variation measures $|\nu_i|$ are atomless, the range
$\{(\nu_0(E), \dots, \nu_{d-1}(E)) : E \in \Sigma\} \subseteq \mathbb{R}^d$ is convex. -/
theorem convex_range_of_isAtomless_totalVariation {α : Type*} [MeasurableSpace α] {d : ℕ}
    (ν : Fin d → SignedMeasure α) (hν : ∀ i, IsAtomless (ν i).totalVariation) :
    Convex ℝ (Set.range fun E : {E : Set α // MeasurableSet E} ↦ fun i : Fin d ↦ ν i E.val) := by
  rw [convex_iff_forall_pos]
  rintro _ ⟨⟨E₁, hE₁⟩, rfl⟩ _ ⟨⟨E₂, hE₂⟩, rfl⟩ a b ha hb hab
  obtain ⟨E, hE, hE_eq⟩ :=
    exists_measurableSet_apply_eq_add_mul_of_isAtomless_totalVariation ν hν hE₁ hE₂ ha.le hb.le hab
  refine ⟨⟨E, hE⟩, ?_⟩
  ext i
  simp [hE_eq i]

/-- **Lyapunov's Convexity Theorem**: for any $\sigma$-finite atomless measure $\mu$ on an
arbitrary measurable space $(\alpha, \Sigma)$ and any finite tuple $\nu = (\nu_0, \dots, \nu_{d-1})$
of signed measures absolutely continuous with respect to $\mu$, the vector range
$\{(\nu_0(E), \dots, \nu_{d-1}(E)) : E \in \Sigma\} \subseteq \mathbb{R}^d$ is convex. -/
theorem convex_range_of_isAtomless {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] [IsAtomless μ] {d : ℕ} (ν : Fin d → SignedMeasure α)
    (hν : ∀ i, ν i ≪ᵥ μ.toENNRealVectorMeasure) :
    Convex ℝ (Set.range fun E : {E : Set α // MeasurableSet E} ↦ fun i : Fin d ↦ ν i E.val) :=
  convex_range_of_isAtomless_totalVariation ν fun i ↦ isAtomless_totalVariation_of_ac (hν i)

/-- **Lyapunov's Convexity Theorem (null-set hypothesis form)**: for any $\sigma$-finite atomless
measure $\mu$ and any finite tuple $\nu = (\nu_0, \dots, \nu_{d-1})$ of signed measures vanishing
on all $\mu$-null measurable sets, the vector range of $\nu$ is convex. -/
theorem convex_range_of_isAtomless_of_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] [IsAtomless μ] {d : ℕ} (ν : Fin d → SignedMeasure α)
    (hν : ∀ i (E : Set α), MeasurableSet E → μ E = 0 → ν i E = 0) :
    Convex ℝ (Set.range fun E : {E : Set α // MeasurableSet E} ↦ fun i : Fin d ↦ ν i E.val) :=
  convex_range_of_isAtomless ν fun i ↦
    (absolutelyContinuous_toENNRealVectorMeasure_iff (ν i) μ).mpr (hν i)

/-- **Proportional measurable splitting (intrinsic form)**: for any finite tuple
$\nu = (\nu_0, \dots, \nu_{d-1})$ of signed measures with atomless total variations and any
$\theta \in [0, 1]$, there exists a measurable set $E$ with $\nu_i(E) = \theta \, \nu_i(\alpha)$
for all $i$. -/
theorem exists_measurableSet_apply_eq_mul_of_isAtomless_totalVariation
    {α : Type*} [MeasurableSpace α] {d : ℕ} (ν : Fin d → SignedMeasure α)
    (hν : ∀ i, IsAtomless (ν i).totalVariation) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ∃ E : Set α, MeasurableSet E ∧ ∀ i : Fin d, ν i E = θ * ν i Set.univ := by
  obtain ⟨E, hE, hE_eq⟩ := exists_measurableSet_apply_eq_add_mul_of_isAtomless_totalVariation ν hν
    MeasurableSet.univ MeasurableSet.empty hθ₀ (sub_nonneg.mpr hθ₁) (add_sub_cancel θ 1)
  refine ⟨E, hE, fun i ↦ ?_⟩
  simpa using hE_eq i

/-- **Proportional measurable splitting**: for any $\sigma$-finite atomless measure $\mu$, any
finite tuple $\nu = (\nu_0, \dots, \nu_{d-1})$ of $\mu$-absolutely continuous signed measures, and
any $\theta \in [0, 1]$, there exists a measurable set $E$ with $\nu_i(E) = \theta \, \nu_i(\alpha)$
for all $i$. -/
theorem exists_measurableSet_apply_eq_mul_of_isAtomless {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [IsAtomless μ] {d : ℕ} (ν : Fin d → SignedMeasure α)
    (hν : ∀ i, ν i ≪ᵥ μ.toENNRealVectorMeasure) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ∃ E : Set α, MeasurableSet E ∧ ∀ i : Fin d, ν i E = θ * ν i Set.univ :=
  exists_measurableSet_apply_eq_mul_of_isAtomless_totalVariation ν
    (fun i ↦ isAtomless_totalVariation_of_ac (hν i)) hθ₀ hθ₁

/-- **Proportional measurable splitting (null-set hypothesis form)**: for any $\sigma$-finite
atomless measure $\mu$, any finite tuple $\nu = (\nu_0, \dots, \nu_{d-1})$ of signed measures
vanishing on $\mu$-null measurable sets, and any $\theta \in [0, 1]$, there exists a measurable set
$E$ with $\nu_i(E) = \theta \, \nu_i(\alpha)$ for all $i$. -/
theorem exists_measurableSet_apply_eq_mul_of_isAtomless_of_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [IsAtomless μ] {d : ℕ} (ν : Fin d → SignedMeasure α)
    (hν : ∀ i (E : Set α), MeasurableSet E → μ E = 0 → ν i E = 0)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ∃ E : Set α, MeasurableSet E ∧ ∀ i : Fin d, ν i E = θ * ν i Set.univ :=
  exists_measurableSet_apply_eq_mul_of_isAtomless ν
    (fun i ↦ (absolutelyContinuous_toENNRealVectorMeasure_iff (ν i) μ).mpr (hν i)) hθ₀ hθ₁

end MainTheorems

section Witnesses

/-- Sharpness counterexample without atomlessness: for the Dirac measure $\delta_0$ on
$\mathbb{R}$, $\delta_0$ is not atomless and its range $\{0, 1\}$ is not convex. -/
theorem not_convex_range_dirac_real :
    let ν : Fin 1 → SignedMeasure ℝ := fun _ ↦ (Measure.dirac (0 : ℝ)).toSignedMeasure
    ¬ IsAtomless (Measure.dirac (0 : ℝ)) ∧
      ¬ Convex ℝ (Set.range fun E : {E : Set ℝ // MeasurableSet E} ↦ fun i : Fin 1 ↦ ν i E.val)
        := by
  intro ν
  refine ⟨not_isAtomless_dirac_real 0, fun hconv ↦ ?_⟩
  have h0 : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈
      (Set.range fun E : {E : Set ℝ // MeasurableSet E} ↦ fun i : Fin 1 ↦ ν i E.val) :=
    ⟨⟨∅, MeasurableSet.empty⟩, by ext i; simp [ν]⟩
  have h1 : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
      (Set.range fun E : {E : Set ℝ // MeasurableSet E} ↦ fun i : Fin 1 ↦ ν i E.val) :=
    ⟨⟨Set.univ, MeasurableSet.univ⟩, by ext i; simp [ν]⟩
  obtain ⟨⟨E, hE⟩, hE_eq⟩ := hconv h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h_val : ν 0 E = 1 / 2 := by
    have h0' := congr_fun hE_eq 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0'
    linarith
  by_cases hx : (0 : ℝ) ∈ E
  · have h_one : ν 0 E = 1 := by
      simp [ν, Measure.toSignedMeasure_apply_measurable hE, hx]
    linarith
  · have h_zero : ν 0 E = 0 := by
      simp [ν, Measure.toSignedMeasure_apply_measurable hE, hx]
    linarith

private def sliceAt (E : Set (ℝ × ℝ)) (y : ℝ) : Set ℝ := {x : ℝ | (x, y) ∈ E}

private def smallSlices (E : Set (ℝ × ℝ)) : Set ℝ :=
  {y : ℝ | (sliceAt E y ∩ Set.Icc (0 : ℝ) 1).Nonempty}

private def coSmallSlices (E : Set (ℝ × ℝ)) : Set ℝ :=
  {y : ℝ | (Set.Icc (0 : ℝ) 1 \ sliceAt E y).Nonempty}

private lemma smallSlices_union_coSmallSlices (E : Set (ℝ × ℝ)) :
    smallSlices E ∪ coSmallSlices E = Set.univ := by
  ext y
  simp only [smallSlices, coSmallSlices, sliceAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  by_cases h0 : (0 : ℝ) ∈ {x : ℝ | (x, y) ∈ E}
  · exact Or.inl ⟨0, h0, Set.left_mem_Icc.mpr zero_le_one⟩
  · exact Or.inr ⟨0, ⟨Set.left_mem_Icc.mpr zero_le_one, h0⟩⟩

private lemma not_countable_small_and_coSmall (E : Set (ℝ × ℝ)) :
    ¬ ((smallSlices E).Countable ∧ (coSmallSlices E).Countable) := by
  rintro ⟨h1, h2⟩
  have huniv : (Set.univ : Set ℝ).Countable := by
    rw [← smallSlices_union_coSmallSlices E]
    exact h1.union h2
  exact Cardinal.not_countable_real huniv

private def sliceMeasurableSet (E : Set (ℝ × ℝ)) : Prop :=
  (∀ y : ℝ, MeasurableSet (sliceAt E y)) ∧
    ((smallSlices E).Countable ∨ (coSmallSlices E).Countable)

private lemma measurable_prod_mk_left_slice (m : MeasurableSpace (ℝ × ℝ))
    (hm : ∀ E, m.MeasurableSet' E ↔ sliceMeasurableSet E) (y : ℝ) :
    @Measurable ℝ (ℝ × ℝ) Real.measurableSpace m (fun x ↦ (x, y)) :=
  fun E hE ↦ ((hm E).mp hE).1 y

private noncomputable def sliceSumMeasure (m : MeasurableSpace (ℝ × ℝ)) : @Measure (ℝ × ℝ) m :=
  Measure.sum (mα := m) fun y : ℝ ↦
    @Measure.map ℝ (ℝ × ℝ) Real.measurableSpace m (fun x ↦ (x, y))
      (volume.restrict (Set.Icc (0 : ℝ) 1))

private lemma sliceSumMeasure_apply (m : MeasurableSpace (ℝ × ℝ))
    (hm : ∀ E, m.MeasurableSet' E ↔ sliceMeasurableSet E)
    {E : Set (ℝ × ℝ)} (hE : m.MeasurableSet' E) :
    sliceSumMeasure m E = ∑' y : ℝ, (volume.restrict (Set.Icc (0 : ℝ) 1)) (sliceAt E y) := by
  dsimp only [sliceSumMeasure]
  rw [Measure.sum_apply (mα := m) _ hE]
  exact tsum_congr fun y ↦
    Measure.map_apply (mβ := m) (measurable_prod_mk_left_slice m hm y) hE

private lemma isAtomless_sliceSumMeasure (m : MeasurableSpace (ℝ × ℝ))
    (hm : ∀ E, m.MeasurableSet' E ↔ sliceMeasurableSet E) :
    @IsAtomless (ℝ × ℝ) m (sliceSumMeasure m) := by
  classical
  let base : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  refine @IsAtomless.mk (ℝ × ℝ) m (sliceSumMeasure m) fun E hE hpos ↦ ?_
  rw [sliceSumMeasure_apply m hm hE] at hpos
  obtain ⟨y₀, hy₀_pos⟩ : ∃ y₀ : ℝ, 0 < base (sliceAt E y₀) := by
    by_contra hno
    push Not at hno
    have h0 : (fun y : ℝ ↦ base (sliceAt E y)) = fun _ ↦ 0 :=
      funext fun y ↦ nonpos_iff_eq_zero.mp (hno y)
    rw [h0, tsum_zero] at hpos
    exact lt_irrefl 0 hpos
  have hbase_atom : IsAtomless base := IsAtomless.restrict measurableSet_Icc
  obtain ⟨B₀, hB₀_meas, hB₀_sub, hB₀_pos, hB₀_lt⟩ :=
    IsAtomless.exists_lt_lt (((hm E).mp hE).1 y₀) hy₀_pos
  let B : Set (ℝ × ℝ) := (B₀ ∩ Set.Icc (0 : ℝ) 1) ×ˢ {y₀}
  have hB_slice : ∀ y : ℝ, sliceAt B y = if y = y₀ then B₀ ∩ Set.Icc (0 : ℝ) 1 else ∅ := by
    intro y
    by_cases hy : y = y₀
    · subst hy
      ext x
      simp only [B, sliceAt, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_inter_iff,
        Set.mem_singleton_iff, ↓reduceIte]
      tauto
    · ext x
      simp [B, sliceAt, hy]
  have hB_meas : m.MeasurableSet' B := by
    refine (hm B).mpr ⟨fun y ↦ ?_, Or.inl ?_⟩
    · rw [hB_slice y]
      split_ifs
      · exact hB₀_meas.inter measurableSet_Icc
      · exact MeasurableSet.empty
    · refine (Set.countable_singleton y₀).mono fun y hy ↦ ?_
      simp only [smallSlices, hB_slice y, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff] at hy
      split_ifs at hy with hy_eq
      · exact hy_eq
      · simp at hy
  have hB_sub : B ⊆ E := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [Set.mem_singleton_iff] at hy
    subst hy
    exact hB₀_sub hx.1
  have hμB_eq : sliceSumMeasure m B = base B₀ := by
    rw [sliceSumMeasure_apply m hm hB_meas]
    have h_tsum : (∑' y : ℝ, base (sliceAt B y)) = base (sliceAt B y₀) := by
      refine tsum_eq_single y₀ fun y hy ↦ ?_
      rw [hB_slice y]
      split_ifs with h
      · exact absurd h hy
      · exact measure_empty
    have hslice_y₀ : sliceAt B y₀ = B₀ ∩ Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [B, sliceAt, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_inter_iff,
        Set.mem_singleton_iff]
      tauto
    rw [h_tsum, hslice_y₀, Measure.restrict_apply (hB₀_meas.inter measurableSet_Icc),
      inter_assoc, inter_self, Measure.restrict_apply hB₀_meas]
  refine ⟨B, hB_meas, hB_sub, hμB_eq ▸ hB₀_pos, ?_⟩
  rw [hμB_eq, sliceSumMeasure_apply m hm hE]
  exact hB₀_lt.trans_le (le_tsum (fun y ↦ base (sliceAt E y)) y₀)

private noncomputable def sliceJumpMeasure (m : MeasurableSpace (ℝ × ℝ))
    (hm : ∀ E, m.MeasurableSet' E ↔ sliceMeasurableSet E) : @Measure (ℝ × ℝ) m := by
  classical
  exact @Measure.ofMeasurable (ℝ × ℝ) m
    (fun E _ ↦ if (smallSlices E).Countable then 0 else 1)
    (by
      have hempty : smallSlices ∅ = ∅ := by ext y; simp [smallSlices, sliceAt]
      simp [hempty])
    (fun f hf hdisj ↦ by
      have h_at_most_one : ∀ n₁ n₂ : ℕ,
          ¬ (smallSlices (f n₁)).Countable → ¬ (smallSlices (f n₂)).Countable → n₁ = n₂ := by
        intro n₁ n₂ h1 h2
        by_contra hne
        have hunion : (coSmallSlices (f n₁) ∪ coSmallSlices (f n₂)).Countable :=
          ((hm (f n₁)).mp (hf n₁)).2.resolve_left h1 |>.union
            (((hm (f n₂)).mp (hf n₂)).2.resolve_left h2)
        obtain ⟨y, hy⟩ : ∃ y : ℝ, y ∉ coSmallSlices (f n₁) ∪ coSmallSlices (f n₂) := by
          by_contra hno
          push Not at hno
          rw [Set.eq_univ_iff_forall.mpr hno] at hunion
          exact Cardinal.not_countable_real hunion
        have h01 : ((0 : ℝ), y) ∈ f n₁ := by
          by_contra hnot
          exact hy (Or.inl ⟨0, Set.left_mem_Icc.mpr zero_le_one, hnot⟩)
        have h02 : ((0 : ℝ), y) ∈ f n₂ := by
          by_contra hnot
          exact hy (Or.inr ⟨0, Set.left_mem_Icc.mpr zero_le_one, hnot⟩)
        exact Set.disjoint_left.1 (hdisj hne) h01 h02
      by_cases hex : ∃ n₀ : ℕ, ¬ (smallSlices (f n₀)).Countable
      · obtain ⟨n₀, hn₀⟩ := hex
        have hco_u : (coSmallSlices (⋃ n, f n)).Countable := by
          refine (((hm (f n₀)).mp (hf n₀)).2.resolve_left hn₀).mono fun y hy ↦ ?_
          simp only [coSmallSlices, sliceAt, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_sdiff,
            Set.mem_iUnion, not_exists] at hy ⊢
          obtain ⟨x, hxI, hxn⟩ := hy
          exact ⟨x, hxI, hxn n₀⟩
        have hnot_u : ¬ (smallSlices (⋃ n, f n)).Countable :=
          fun hsm ↦ not_countable_small_and_coSmall (⋃ n, f n) ⟨hsm, hco_u⟩
        have h_tsum :
            (∑' n : ℕ, if (smallSlices (f n)).Countable then (0 : ℝ≥0∞) else 1) = 1 := by
          refine (tsum_eq_single n₀ fun n hn ↦ ?_).trans (by simp [hn₀])
          have hcn : (smallSlices (f n)).Countable := by
            by_contra hnot_n
            exact hn (h_at_most_one n n₀ hnot_n hn₀)
          simp [hcn]
        rw [h_tsum]
        by_cases h : (smallSlices (⋃ n, f n)).Countable
        · exact absurd h hnot_u
        · simp [h]
      · push Not at hex
        have hsm_u : (smallSlices (⋃ n, f n)).Countable := by
          have hu : smallSlices (⋃ n, f n) = ⋃ n : ℕ, smallSlices (f n) := by
            ext y
            simp only [smallSlices, sliceAt, Set.mem_ofPred_eq, Set.mem_iUnion, Set.Nonempty,
              Set.mem_inter_iff]
            exact ⟨fun ⟨x, ⟨n, hxn⟩, hxI⟩ ↦ ⟨n, x, hxn, hxI⟩,
              fun ⟨n, x, hxn, hxI⟩ ↦ ⟨x, ⟨n, hxn⟩, hxI⟩⟩
          rw [hu]
          exact Set.countable_iUnion hex
        simp [hsm_u, hex])

private lemma sliceJumpMeasure_apply (m : MeasurableSpace (ℝ × ℝ))
    (hm : ∀ E, m.MeasurableSet' E ↔ sliceMeasurableSet E)
    {E : Set (ℝ × ℝ)} (hE : m.MeasurableSet' E) :
    sliceJumpMeasure m hm E =
      @ite ℝ≥0∞ (smallSlices E).Countable (Classical.propDecidable _) 0 1 := by
  classical
  dsimp only [sliceJumpMeasure]
  rw [@Measure.ofMeasurable_apply (ℝ × ℝ) m _ _ _ E hE]

private lemma sliceJumpMeasure_ac (m : MeasurableSpace (ℝ × ℝ))
    (hm : ∀ E, m.MeasurableSet' E ↔ sliceMeasurableSet E)
    (hP_fin : @IsFiniteMeasure (ℝ × ℝ) m (sliceJumpMeasure m hm)) :
    VectorMeasure.AbsolutelyContinuous (m := m)
      (@Measure.toSignedMeasure (ℝ × ℝ) m (sliceJumpMeasure m hm) hP_fin)
      (Measure.toENNRealVectorMeasure (m := m) (sliceSumMeasure m)) := by
  classical
  let base : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  refine VectorMeasure.AbsolutelyContinuous.mk (m := m) fun E hE hμE ↦ ?_
  rw [@Measure.toENNRealVectorMeasure_apply_measurable (ℝ × ℝ) m (sliceSumMeasure m) E hE,
    sliceSumMeasure_apply m hm hE] at hμE
  have h_all_zero : ∀ y : ℝ, base (sliceAt E y) = 0 := fun y ↦
    nonpos_iff_eq_zero.mp ((le_tsum (fun z ↦ base (sliceAt E z)) y).trans_eq hμE)
  have hnot_co : ¬ (coSmallSlices E).Countable := by
    intro hco
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y ∉ coSmallSlices E := by
      by_contra hno
      push Not at hno
      rw [Set.eq_univ_iff_forall.mpr hno] at hco
      exact Cardinal.not_countable_real hco
    have h_sub : Set.Icc (0 : ℝ) 1 ⊆ sliceAt E y := fun x hx ↦ by
      by_contra hnot
      exact hy ⟨x, hx, hnot⟩
    have h1 : (1 : ℝ≥0∞) ≤ base (sliceAt E y) := by
      calc (1 : ℝ≥0∞) = base (Set.Icc (0 : ℝ) 1) := by
            rw [Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc]
            norm_num
        _ ≤ base (sliceAt E y) := measure_mono h_sub
    have h2 : base (sliceAt E y) ≤ 1 := by
      calc base (sliceAt E y) ≤ base Set.univ := measure_mono (subset_univ _)
        _ = 1 := by
            rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
            norm_num
    exact one_ne_zero ((le_antisymm h2 h1).symm.trans (h_all_zero y))
  have hsm : (smallSlices E).Countable := ((hm E).mp hE).2.resolve_right hnot_co
  have hPE : sliceJumpMeasure m hm E = 0 := by
    rw [sliceJumpMeasure_apply m hm hE]
    by_cases h : (smallSlices E).Countable
    · simp [h]
    · exact absurd hsm h
  simp [@Measure.toSignedMeasure_apply_measurable (ℝ × ℝ) m (sliceJumpMeasure m hm) hP_fin E hE,
    measureReal_def, hPE]

/-- Negative sharpness witness showing that `[SigmaFinite μ]` cannot be omitted from
`MeasureTheory.SignedMeasure.convex_range_of_isAtomless`: on $\mathbb{R} \times \mathbb{R}$
equipped with the countable/cocountable-slice $\sigma$-algebra, there exist an atomless measure
$\mu$ and a probability-induced signed measure $\nu_0 \ll \mu$ whose range is $\{0, 1\}$, which is
not convex. -/
theorem not_convex_range_of_isAtomless_without_sigmaFinite :
    ∃ (m : MeasurableSpace (ℝ × ℝ)) (μ : @Measure (ℝ × ℝ) m)
      (ν : Fin 1 → @SignedMeasure (ℝ × ℝ) m),
      @IsAtomless (ℝ × ℝ) m μ ∧
      (∀ i : Fin 1, VectorMeasure.AbsolutelyContinuous (m := m)
        (ν i) (Measure.toENNRealVectorMeasure (m := m) μ)) ∧
      ¬ Convex ℝ (Set.range fun E : {E : Set (ℝ × ℝ) // m.MeasurableSet' E} ↦
        fun i : Fin 1 ↦ ν i E.val) := by
  classical
  let m : MeasurableSpace (ℝ × ℝ) :=
    { MeasurableSet' := sliceMeasurableSet
      measurableSet_empty := by
        refine ⟨fun _ ↦ MeasurableSet.empty, Or.inl ?_⟩
        have hempty : smallSlices ∅ = ∅ := by ext y; simp [smallSlices, sliceAt]
        rw [hempty]
        exact Set.countable_empty
      measurableSet_compl := fun E hE ↦ by
        refine ⟨fun y ↦ (hE.1 y).compl, ?_⟩
        have h1 : smallSlices Eᶜ = coSmallSlices E := by
          ext y
          simp only [smallSlices, coSmallSlices, sliceAt, Set.mem_ofPred_eq, Set.Nonempty,
            Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
          exact ⟨fun ⟨x, hx1, hx2⟩ ↦ ⟨x, hx2, hx1⟩, fun ⟨x, hx1, hx2⟩ ↦ ⟨x, hx2, hx1⟩⟩
        have h2 : coSmallSlices Eᶜ = smallSlices E := by
          ext y
          simp only [smallSlices, coSmallSlices, sliceAt, Set.mem_ofPred_eq, Set.Nonempty,
            Set.mem_sdiff, Set.mem_compl_iff, not_not, Set.mem_inter_iff]
          exact ⟨fun ⟨x, hx1, hx2⟩ ↦ ⟨x, hx2, hx1⟩, fun ⟨x, hx1, hx2⟩ ↦ ⟨x, hx2, hx1⟩⟩
        rw [h1, h2]
        exact hE.2.symm
      measurableSet_iUnion := fun E hE ↦ by
        refine ⟨fun y ↦ ?_, ?_⟩
        · have hslice : sliceAt (⋃ n, E n) y = ⋃ n, sliceAt (E n) y := by ext x; simp [sliceAt]
          rw [hslice]
          exact MeasurableSet.iUnion fun n ↦ (hE n).1 y
        · by_cases hall : ∀ n : ℕ, (smallSlices (E n)).Countable
          · refine Or.inl ?_
            have hu : smallSlices (⋃ n, E n) = ⋃ n : ℕ, smallSlices (E n) := by
              ext y
              simp only [smallSlices, sliceAt, Set.mem_ofPred_eq, Set.mem_iUnion, Set.Nonempty,
                Set.mem_inter_iff]
              exact ⟨fun ⟨x, ⟨n, hxn⟩, hxI⟩ ↦ ⟨n, x, hxn, hxI⟩,
                fun ⟨n, x, hxn, hxI⟩ ↦ ⟨x, ⟨n, hxn⟩, hxI⟩⟩
            rw [hu]
            exact Set.countable_iUnion hall
          · push Not at hall
            obtain ⟨n₀, hn₀⟩ := hall
            refine Or.inr (((hE n₀).2.resolve_left hn₀).mono fun y hy ↦ ?_)
            simp only [coSmallSlices, sliceAt, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_sdiff,
              Set.mem_iUnion, not_exists] at hy ⊢
            obtain ⟨x, hxI, hxn⟩ := hy
            exact ⟨x, hxI, hxn n₀⟩ }
  have hm : ∀ E, m.MeasurableSet' E ↔ sliceMeasurableSet E := fun _ ↦ Iff.rfl
  let P := sliceJumpMeasure m hm
  have hP_fin : @IsFiniteMeasure (ℝ × ℝ) m P := by
    refine @IsFiniteMeasure.mk (ℝ × ℝ) m P ?_
    rw [sliceJumpMeasure_apply m hm (@MeasurableSet.univ (ℝ × ℝ) m)]
    split_ifs <;> simp
  let ν : Fin 1 → @SignedMeasure (ℝ × ℝ) m :=
    fun _ ↦ @Measure.toSignedMeasure (ℝ × ℝ) m P hP_fin
  refine ⟨m, sliceSumMeasure m, ν, isAtomless_sliceSumMeasure m hm,
    fun i ↦ Fin.cases (sliceJumpMeasure_ac m hm hP_fin) (fun j ↦ j.elim0) i, fun hconv ↦ ?_⟩
  have h0_mem : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈
      (Set.range fun E : {E : Set (ℝ × ℝ) // m.MeasurableSet' E} ↦ fun i : Fin 1 ↦ ν i E.val) :=
    ⟨⟨∅, @MeasurableSet.empty (ℝ × ℝ) m⟩, by ext i; simp [ν]⟩
  have h1_mem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
      (Set.range fun E : {E : Set (ℝ × ℝ) // m.MeasurableSet' E} ↦ fun i : Fin 1 ↦ ν i E.val) := by
    refine ⟨⟨Set.univ, @MeasurableSet.univ (ℝ × ℝ) m⟩, ?_⟩
    ext i
    have hco_u : coSmallSlices Set.univ = ∅ := by ext y; simp [coSmallSlices, sliceAt]
    have hnot_sm : ¬ (smallSlices Set.univ).Countable :=
      fun hsm ↦ not_countable_small_and_coSmall Set.univ ⟨hsm, hco_u ▸ Set.countable_empty⟩
    have hPu : P Set.univ = 1 := by
      rw [sliceJumpMeasure_apply m hm (@MeasurableSet.univ (ℝ × ℝ) m)]
      by_cases h : (smallSlices Set.univ).Countable
      · exact absurd h hnot_sm
      · simp [h]
    simp [ν, @Measure.toSignedMeasure_apply_measurable (ℝ × ℝ) m P hP_fin Set.univ
      (@MeasurableSet.univ (ℝ × ℝ) m), measureReal_def, hPu]
  obtain ⟨⟨E, hE⟩, hE_eq⟩ := hconv h0_mem h1_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h_val : ν 0 E = 1 / 2 := by
    have h0' := congr_fun hE_eq 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0'
    linarith
  rw [@Measure.toSignedMeasure_apply_measurable (ℝ × ℝ) m P hP_fin E hE, measureReal_def,
    sliceJumpMeasure_apply m hm hE] at h_val
  split_ifs at h_val <;> norm_num at h_val

end Witnesses

end MeasureTheory.SignedMeasure
