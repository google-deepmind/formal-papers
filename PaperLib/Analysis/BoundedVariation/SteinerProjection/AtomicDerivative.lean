module

public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Ball
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Support
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent
public import TauCeti.Analysis.Distribution.TestFunction.Basic
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.BoundedVariation.PolarDecomposition
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.Analysis.BoundedVariation.VariationMeasure
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# One-Dimensional Finite-Atomic-Derivative Structure and Countable `C¹`-Dense Test Functions

This module supplies two self-contained one-dimensional analytical tools used in Vol'pert's
reduced-boundary slicing theorem
(`PaperLib.Analysis.BoundedVariation.SteinerProjection.VolpertSlicing`):

1. **One-dimensional finite-atomic-derivative structure theorem**
   (`MeasureTheory.reducedBoundary_and_outerNormal_of_atomic_deriv`): if a null-measurable set
   `A ⊆ ℝ` satisfies `∫ t in A, deriv ψ t = ∑ y ∈ S, ψ y * σ y` for all `ψ : 𝓓(⊤, ℝ)` with a
   finite set `S : Finset ℝ` and unit signs `σ y ∈ {-1, +1}`, then `perimeter volume ⊤ A = S.card`,
   `reducedBoundary volume ⊤ A = S`, `outerNormal volume ⊤ A y = σ y` for every `y ∈ S`,
   `A` is almost-everywhere constant (`0` or `1`) on every open interval disjoint from `S`, and the
   one-dimensional precise representative `preciseRepresentative volume (A.indicator 1)` jumps at
   each `y ∈ S` from `1` to `0` if `σ y = 1` and from `0` to `1` if `σ y = -1`, taking value `1/2`
   at `y`.
2. **Countable `C¹`-dense family of compactly supported smooth test functions on `ℝ`**
   (`MeasureTheory.exists_countable_c1_dense_testFunction_real`): a countable family
   `ψs : ι → 𝓓(⊤, ℝ)` (built from rational-coefficient polynomial antiderivatives multiplied by
   smooth cutoffs) that approximates every `φ : 𝓓(⊤, ℝ)` simultaneously in `C⁰` and `C¹` norms on
   a fixed compact interval `[-R, R]`.

## Main declarations

- `MeasureTheory.reducedBoundary_and_outerNormal_of_atomic_deriv`,
- `MeasureTheory.exists_countable_c1_dense_testFunction_real`.

## References

* Youjiang Lin, *The Petty projection inequality for sets of finite perimeter*, arXiv:2102.07103
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory Measure TopologicalSpace TestFunction TauCeti
open scoped ENNReal NNReal Topology RealInnerProductSpace Distributions

namespace MeasureTheory

/-! ### Part 1: One-Dimensional Finite-Atomic-Derivative Structure Theorem -/

section OneDimAtomic

private lemma finsetSum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (S : Finset ι) (m : ι → Measure α) (B : Set α) :
    (∑ i ∈ S, m i) B = ∑ i ∈ S, m i B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma locallyIntegrableOn_indicator_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} (hs : NullMeasurableSet s volume) (Ω : Opens E) :
    LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω volume := by
  have hmeas : AEStronglyMeasurable (s.indicator (1 : E → ℝ)) volume :=
    aestronglyMeasurable_const.indicator₀ hs
  refine (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr fun K _ hK ↦ ?_
  exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne hmeas (M := 1)
    (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])

private lemma totalVariationOn_of_atomic_deriv {A : Set ℝ} (hAm : NullMeasurableSet A volume)
    {S : Finset ℝ} {σ : ℝ → ℝ} (hσ : ∀ y ∈ S, σ y = 1 ∨ σ y = -1)
    (hdist : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ), ∫ t in A, deriv ψ t = ∑ y ∈ S, ψ y * σ y)
    (U : Opens ℝ) :
    totalVariationOn volume U (A.indicator 1) = ((S : Set ℝ) ∩ (U : Set ℝ)).encard := by
  classical
  set SU : Finset ℝ := S.filter fun y ↦ y ∈ (U : Set ℝ)
  have hSU_card : (((S : Set ℝ) ∩ (U : Set ℝ)).encard : ℝ≥0∞) = (SU.card : ℝ≥0∞) := by
    have hcoe : ((SU : Finset ℝ) : Set ℝ) = (S : Set ℝ) ∩ (U : Set ℝ) := by
      ext y; simp [SU]
    rw [← hcoe, Set.encard_coe_eq_coe_finsetCard]
    simp
  rw [hSU_card]
  have hσ_abs (y : ℝ) (hy : y ∈ S) : |σ y| = 1 := by
    rcases hσ y hy with h | h <;> simp [h]
  have hσ_sq (y : ℝ) (hy : y ∈ S) : σ y * σ y = 1 := by
    rcases hσ y hy with h | h <;> norm_num [h]
  have hpair (ψ : 𝓓(U, ℝ)) :
      ∫ t, divergenceCLM ψ t * A.indicator (1 : ℝ → ℝ) t = ∑ y ∈ SU, ψ y * σ y := by
    let ψT : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩
    have hlhs : (∫ t, divergenceCLM ψ t * A.indicator (1 : ℝ → ℝ) t) = ∫ t in A, deriv ψT t := by
      rw [← integral_indicator₀ hAm]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      change divergenceCLM ψ t * A.indicator (1 : ℝ → ℝ) t = A.indicator (deriv ψT) t
      rw [divergenceCLM_apply_eq_deriv]
      by_cases ht : t ∈ A <;> simp [ht, ψT]
    rw [hlhs, hdist ψT]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y hyS hyU ↦ ?_
    have hnotU : y ∉ (U : Set ℝ) := by simpa [SU, hyS] using hyU
    have hzero : ψ y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hnotU (ψ.tsupport_subset hmem)
    change ψ y * σ y = 0
    rw [hzero, zero_mul]
  refine le_antisymm ?_ ?_
  · rw [totalVariationOn_le_iff]
    intro ψ hψ
    rw [hpair ψ]
    have hle : ∑ y ∈ SU, ψ y * σ y ≤ (SU.card : ℝ) := by
      calc ∑ y ∈ SU, ψ y * σ y
          ≤ ∑ y ∈ SU, |ψ y * σ y| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ ≤ ∑ _y ∈ SU, (1 : ℝ) := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
            rw [abs_mul, hσ_abs y hyS, mul_one]
            simpa only [Real.norm_eq_abs] using hψ y
        _ = (SU.card : ℝ) := by simp
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by simp)
  · have hex_r (y : ℝ) (hy : y ∈ SU) :
        ∃ r : ℝ, 0 < r ∧ ball y r ⊆ U ∧ ∀ z ∈ S, z ≠ y → r ≤ |z - y| / 2 := by
      have hyU : y ∈ (U : Set ℝ) := (Finset.mem_filter.mp hy).2
      obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.mp U.isOpen y hyU
      let T : Finset ℝ := S.erase y
      by_cases hT : T.Nonempty
      · let d : ℝ := T.inf' hT (fun z ↦ |z - y| / 2)
        have hd_pos : 0 < d := by
          rw [Finset.lt_inf'_iff]
          intro z hz
          have hne : z ≠ y := (Finset.mem_erase.mp hz).1
          exact half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
        refine ⟨min r₁ d, lt_min hr₁ hd_pos,
          (ball_subset_ball (min_le_left _ _)).trans hr₁U, fun z hzS hzy ↦ ?_⟩
        exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hzy, hzS⟩))
      · refine ⟨r₁, hr₁, hr₁U, fun z hzS hzy ↦ ?_⟩
        exact False.elim (hT ⟨z, Finset.mem_erase.mpr ⟨hzy, hzS⟩⟩)
    choose rad hrad_pos hradU hrad_sep using hex_r
    have hcut (y : ℝ) (hy : y ∈ SU) :
        ∃ χ : 𝓓(U, ℝ), (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧ χ y = 1 ∧
          tsupport χ ⊆ ball y (rad y hy) := by
      obtain ⟨χ, h01, h1, hsupp⟩ := TestFunction.exists_cutoff_tsupport_subset (Ω := U)
        isCompact_singleton
        (isOpen_ball.mem_nhdsSet.mpr (singleton_subset_iff.mpr (mem_ball_self (hrad_pos y hy))))
        (singleton_subset_iff.mpr (hradU y hy (mem_ball_self (hrad_pos y hy))))
      exact ⟨χ, h01, h1.self_of_nhdsSet _ rfl, hsupp⟩
    choose χ hχ01 hχ1 hχsupp using hcut
    let ψ : 𝓓(U, ℝ) := ∑ y ∈ SU.attach, σ y.val • χ y.val y.property
    have hψ_apply (t : ℝ) : ψ t = ∑ y ∈ SU.attach, σ y.val * χ y.val y.property t := by
      have hsum : ∀ (F : Finset {y // y ∈ SU}),
          (∑ y ∈ F, σ y.val • χ y.val y.property : 𝓓(U, ℝ)) t =
            ∑ y ∈ F, σ y.val * χ y.val y.property t := by
        intro F
        induction F using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change (σ a.val • χ a.val a.property) t +
              (∑ y ∈ s, σ y.val • χ y.val y.property : 𝓓(U, ℝ)) t = _
            rw [ih]
            simp
      exact hsum SU.attach
    have hdisj {y₁ y₂ : ℝ} (h₁ : y₁ ∈ SU) (h₂ : y₂ ∈ SU) (hne : y₁ ≠ y₂) :
        Disjoint (ball y₁ (rad y₁ h₁)) (ball y₂ (rad y₂ h₂)) := by
      rw [Set.disjoint_left]
      intro t ht₁ ht₂
      rw [mem_ball, Real.dist_eq] at ht₁ ht₂
      have hsep₁ := hrad_sep y₁ h₁ y₂ (Finset.mem_filter.mp h₂).1 hne.symm
      have hsep₂ := hrad_sep y₂ h₂ y₁ (Finset.mem_filter.mp h₁).1 hne
      have htri : |y₂ - y₁| ≤ |t - y₁| + |t - y₂| := by
        have h := abs_sub_le y₂ t y₁
        rw [abs_sub_comm y₂ t] at h
        linarith
      rw [abs_sub_comm y₁ y₂] at hsep₂
      linarith
    have hψ_norm (t : ℝ) : ‖ψ t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, hψ_apply]
      by_cases hex : ∃ y : {y // y ∈ SU}, t ∈ ball y.val (rad y.val y.property)
      · obtain ⟨y₀, hy₀⟩ := hex
        have hsum_eq : (∑ y ∈ SU.attach, σ y.val * χ y.val y.property t) =
          σ y₀.val * χ y₀.val y₀.property t := by
          refine Finset.sum_eq_single y₀ (fun y _ hy_ne ↦ ?_)
            (fun h ↦ absurd (Finset.mem_attach _ _) h)
          have hnot : t ∉ ball y.val (rad y.val y.property) :=
            Set.disjoint_left.mp (hdisj y₀.property y.property
              (Subtype.coe_ne_coe.mpr hy_ne.symm)) hy₀
          have h0 : χ y.val y.property t = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hχsupp y.val y.property hm)
          rw [h0, mul_zero]
        rw [hsum_eq, abs_mul, hσ_abs y₀.val (Finset.mem_filter.mp y₀.property).1, one_mul,
          abs_of_nonneg (hχ01 y₀.val y₀.property t).1]
        exact (hχ01 y₀.val y₀.property t).2
      · push Not at hex
        have hsum0 : (∑ y ∈ SU.attach, σ y.val * χ y.val y.property t) = 0 :=
          Finset.sum_eq_zero fun y _ ↦ by
            have h0 : χ y.val y.property t = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦ hex y (hχsupp y.val y.property hm)
            rw [h0, mul_zero]
        rw [hsum0, abs_zero]
        exact zero_le_one
    have hψ_at (y : ℝ) (hy : y ∈ SU) : ψ y = σ y := by
      rw [hψ_apply]
      have hmem : (⟨y, hy⟩ : {z // z ∈ SU}) ∈ SU.attach := Finset.mem_attach _ _
      rw [Finset.sum_eq_single ⟨y, hy⟩ (fun z _ hz_ne ↦ ?_) (fun h ↦ absurd hmem h)]
      · rw [hχ1 y hy, mul_one]
      · have hnot : y ∉ ball z.val (rad z.val z.property) :=
          Set.disjoint_left.mp (hdisj hy z.property (fun h ↦ hz_ne (Subtype.ext h.symm)))
            (mem_ball_self (hrad_pos y hy))
        have h0 : χ z.val z.property y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hχsupp z.val z.property hm)
        rw [h0, mul_zero]
    have heval : ∫ t, divergenceCLM ψ t * A.indicator (1 : ℝ → ℝ) t = (SU.card : ℝ) := by
      rw [hpair ψ]
      calc ∑ y ∈ SU, ψ y * σ y
          = ∑ y ∈ SU.attach, ψ y.val * σ y.val := (Finset.sum_attach SU (fun y ↦ ψ y * σ y)).symm
        _ = ∑ _y ∈ SU.attach, (1 : ℝ) :=
            Finset.sum_congr rfl fun y _ ↦ by
              rw [hψ_at y.val y.property, hσ_sq y.val (Finset.mem_filter.mp y.property).1]
        _ = (SU.card : ℝ) := by simp
    have hle := ofReal_integral_le_totalVariationOn (μ := volume) (Ω := U) (u := A.indicator 1)
      ψ hψ_norm
    rw [heval] at hle
    simpa only [ENNReal.ofReal_natCast] using hle

private lemma ae_eq_const_on_Ioo_of_totalVariationOn_eq_zero {A : Set ℝ}
    (hAm : NullMeasurableSet A volume) {a b : ℝ}
    (h0 : totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ (A.indicator 1) = 0) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
      A.indicator (1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ c := by
  let U : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hloc : LocallyIntegrableOn (A.indicator (1 : ℝ → ℝ)) U volume :=
    locallyIntegrableOn_indicator_one hAm U
  have hli : LocallyIntegrable (A.indicator (1 : ℝ → ℝ)) volume :=
    locallyIntegrableOn_univ.mp (locallyIntegrableOn_indicator_one hAm ⊤)
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume hli
  by_cases hA0 : volume (A ∩ Ioo a b) = 0
  · refine ⟨0, Or.inl rfl, ?_⟩
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    have hnull : ∀ᵐ t ∂volume, t ∉ A ∩ Ioo a b :=
      ae_iff.mpr (by rw [← hA0]; congr 1; ext t; simp; tauto)
    filter_upwards [hnull] with t ht htI
    have htA : t ∉ A := fun h ↦ ht ⟨h, htI⟩
    simp [htA]
  · by_cases hAc0 : volume (Aᶜ ∩ Ioo a b) = 0
    · refine ⟨1, Or.inr rfl, ?_⟩
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      have hnull : ∀ᵐ t ∂volume, t ∉ Aᶜ ∩ Ioo a b :=
        ae_iff.mpr (by rw [← hAc0]; congr 1; ext t; simp)
      filter_upwards [hnull] with t ht htI
      have htA : t ∈ A := of_not_not fun h ↦ ht ⟨h, htI⟩
      simp [htA]
    · exfalso
      have hex1 : ∃ t₁ ∈ A ∩ Ioo a b,
          Tendsto (fun r ↦ ⨍ y in closedBall t₁ r, ‖A.indicator (1 : ℝ → ℝ) y - 1‖)
            (𝓝[>] 0) (𝓝 0) := by
        have hne : ((A ∩ Ioo a b) ∩ {t | Tendsto (fun r ↦ ⨍ y in closedBall t r,
            ‖A.indicator (1 : ℝ → ℝ) y - A.indicator 1 t‖) (𝓝[>] 0) (𝓝 0)}).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty] at hemp
          have hsub : A ∩ Ioo a b ⊆ {t | ¬ Tendsto (fun r ↦ ⨍ y in closedBall t r,
              ‖A.indicator (1 : ℝ → ℝ) y - A.indicator 1 t‖) (𝓝[>] 0) (𝓝 0)} := fun t ht hgood ↦
            Set.notMem_empty t (hemp ▸ ⟨ht, hgood⟩)
          exact hA0 (measure_mono_null hsub (ae_iff.mp hleb))
        obtain ⟨t₁, ht₁, hlim₁⟩ := hne
        refine ⟨t₁, ht₁, ?_⟩
        simpa [ht₁.1] using hlim₁
      have hex0 : ∃ t₀ ∈ Aᶜ ∩ Ioo a b,
          Tendsto (fun r ↦ ⨍ y in closedBall t₀ r, ‖A.indicator (1 : ℝ → ℝ) y - 0‖)
            (𝓝[>] 0) (𝓝 0) := by
        have hne : ((Aᶜ ∩ Ioo a b) ∩ {t | Tendsto (fun r ↦ ⨍ y in closedBall t r,
            ‖A.indicator (1 : ℝ → ℝ) y - A.indicator 1 t‖) (𝓝[>] 0) (𝓝 0)}).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty] at hemp
          have hsub : Aᶜ ∩ Ioo a b ⊆ {t | ¬ Tendsto (fun r ↦ ⨍ y in closedBall t r,
              ‖A.indicator (1 : ℝ → ℝ) y - A.indicator 1 t‖) (𝓝[>] 0) (𝓝 0)} := fun t ht hgood ↦
            Set.notMem_empty t (hemp ▸ ⟨ht, hgood⟩)
          exact hAc0 (measure_mono_null hsub (ae_iff.mp hleb))
        obtain ⟨t₀, ht₀, hlim₀⟩ := hne
        refine ⟨t₀, ht₀, ?_⟩
        have hnotA : t₀ ∉ A := ht₀.1
        simpa [hnotA] using hlim₀
      obtain ⟨t₁, ht₁, hlim₁⟩ := hex1
      obtain ⟨t₀, ht₀, hlim₀⟩ := hex0
      rcases le_total t₀ t₁ with hle | hle
      · let x : Fin 2 → ℝ := ![t₀, t₁]
        let v : Fin 2 → ℝ := ![0, 1]
        have hx : Monotone x := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp [x, hle] at hij ⊢
        have hIcc : Icc (x 0) (x (Fin.last 1)) ⊆ (U : Set ℝ) := fun t ⟨htl, htr⟩ ↦
          ⟨lt_of_lt_of_le ht₀.2.1 htl, lt_of_le_of_lt htr ht₁.2.2⟩
        have hv (i : Fin 2) : Tendsto (fun r ↦ ⨍ y in closedBall (x i) r,
            ‖A.indicator (1 : ℝ → ℝ) y - v i‖) (𝓝[>] 0) (𝓝 0) := by
          fin_cases i
          · exact hlim₀
          · exact hlim₁
        have hvar := TauCeti.Real.ofReal_sum_abs_sub_le_totalVariationOn hloc hx hIcc hv
        rw [h0] at hvar
        simp [v] at hvar
      · let x : Fin 2 → ℝ := ![t₁, t₀]
        let v : Fin 2 → ℝ := ![1, 0]
        have hx : Monotone x := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp [x, hle] at hij ⊢
        have hIcc : Icc (x 0) (x (Fin.last 1)) ⊆ (U : Set ℝ) := fun t ⟨htl, htr⟩ ↦
          ⟨lt_of_lt_of_le ht₁.2.1 htl, lt_of_le_of_lt htr ht₀.2.2⟩
        have hv (i : Fin 2) : Tendsto (fun r ↦ ⨍ y in closedBall (x i) r,
            ‖A.indicator (1 : ℝ → ℝ) y - v i‖) (𝓝[>] 0) (𝓝 0) := by
          fin_cases i
          · exact hlim₁
          · exact hlim₀
        have hvar := TauCeti.Real.ofReal_sum_abs_sub_le_totalVariationOn hloc hx hIcc hv
        rw [h0] at hvar
        simp [v] at hvar

/-- **One-dimensional structure theorem from a finite atomic distributional derivative.**
If a null-measurable set `A ⊆ ℝ` satisfies `∫ t in A, deriv ψ t = ∑ y ∈ S, ψ y * σ y` for every
`ψ : 𝓓(⊤, ℝ)` with a finite set `S : Finset ℝ` and unit signs `σ y ∈ {-1, +1}`, then:
1. `perimeter volume ⊤ A = S.card`,
2. `reducedBoundary volume ⊤ A = S`,
3. `outerNormal volume ⊤ A y = σ y` for every `y ∈ S`,
4. on every open interval `Ioo a b` disjoint from `S`, `A.indicator 1` agrees almost everywhere
   with a constant `c ∈ {0, 1}`, and
5. at every `y ∈ S`, the precise representative `preciseRepresentative volume (A.indicator 1)` has
   value `1 / 2` at `y`, left limit `if σ y = 1 then 1 else 0`, and right limit
   `if σ y = 1 then 0 else 1` (in fact constant on one-sided neighborhoods of `y`). -/
theorem reducedBoundary_and_outerNormal_of_atomic_deriv {A : Set ℝ}
    (hAm : NullMeasurableSet A volume) {S : Finset ℝ} {σ : ℝ → ℝ}
    (hσ : ∀ y ∈ S, σ y = 1 ∨ σ y = -1)
    (hdist : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ), ∫ t in A, deriv ψ t = ∑ y ∈ S, ψ y * σ y) :
    perimeter volume ⊤ A = S.card ∧
    reducedBoundary volume ⊤ A = (S : Set ℝ) ∧
    (∀ y ∈ S, outerNormal volume ⊤ A y = σ y) ∧
    (∀ a b : ℝ, Disjoint (Ioo a b) (S : Set ℝ) →
      ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
        A.indicator (1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ c) ∧
    (∀ y ∈ S,
      TauCeti.MeasureTheory.preciseRepresentative volume (A.indicator (1 : ℝ → ℝ)) y = 1 / 2 ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (A.indicator (1 : ℝ → ℝ)))
        (𝓝[<] y) (𝓝 (if σ y = 1 then (1 : ℝ) else 0)) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (A.indicator (1 : ℝ → ℝ)))
        (𝓝[>] y) (𝓝 (if σ y = 1 then (0 : ℝ) else 1))) := by
  classical
  have := (⊤ : Opens ℝ).isOpen.locallyCompactSpace
  have htv := totalVariationOn_of_atomic_deriv hAm hσ hdist
  have hper : perimeter volume ⊤ A = S.card := by
    rw [perimeter_def, htv ⊤]
    simp [Set.encard_coe_eq_coe_finsetCard]
  have hloc : LocallyIntegrableOn (A.indicator (1 : ℝ → ℝ)) (⊤ : Opens ℝ) volume :=
    locallyIntegrableOn_indicator_one hAm ⊤
  have hfin : ∀ K : Set ℝ, IsCompact K → K ⊆ (⊤ : Opens ℝ) →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ totalVariationOn volume U (A.indicator 1) ≠ ∞ :=
    fun _ _ _ ↦ ⟨⊤, subset_univ _, by rw [← perimeter_def, hper]; exact ENNReal.natCast_ne_top _⟩
  let lamS : Measure (⊤ : Opens ℝ) := ∑ y ∈ S, Measure.dirac (⟨y, trivial⟩ : (⊤ : Opens ℝ))
  have hlamS_fin : IsFiniteMeasure lamS := ⟨by
    rw [finsetSum_measure_apply]
    simp [ENNReal.natCast_lt_top]⟩
  have hlam_eq : variationMeasure volume (⊤ : Opens ℝ) (A.indicator 1) = lamS := by
    refine (eq_variationMeasure hloc hfin fun U _ ↦ ?_).symm
    rw [htv U, finsetSum_measure_apply]
    have hmeasU : MeasurableSet (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' (U : Set ℝ)) :=
      U.isOpen.measurableSet.preimage continuous_subtypeVal.measurable
    have hcoe : (((S.filter fun y ↦ y ∈ (U : Set ℝ)) : Finset ℝ) : Set ℝ) =
        (S : Set ℝ) ∩ (U : Set ℝ) := by
      ext y; simp
    rw [← hcoe, Set.encard_coe_eq_coe_finsetCard]
    simp only [Measure.dirac_apply' _ hmeasU, Set.indicator, mem_preimage, Pi.one_apply]
    rw [← Finset.sum_filter (p := fun y ↦ y ∈ (U : Set ℝ))]
    simp
  have hpolar (y : ℝ) (hy : y ∈ S) :
      polarDensity volume (⊤ : Opens ℝ) (A.indicator 1) ⟨y, trivial⟩ = -σ y := by
    let τ : (⊤ : Opens ℝ) → ℝ := fun z ↦ -σ z.val
    have hτloc : LocallyIntegrable τ (variationMeasure volume (⊤ : Opens ℝ) (A.indicator 1)) := by
      rw [hlam_eq]
      have hfin_int : Integrable τ lamS :=
        integrable_finsetSum_measure.mpr fun _ _ ↦ integrable_dirac (by simp)
      exact hfin_int.locallyIntegrable
    have hrep (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
        ∫ t, divergenceCLM ψ t * A.indicator (1 : ℝ → ℝ) t =
          -∫ z : (⊤ : Opens ℝ), ⟪ψ z, τ z⟫
            ∂variationMeasure volume (⊤ : Opens ℝ) (A.indicator 1) := by
      rw [hlam_eq, integral_finsetSum_measure (fun _ _ ↦ integrable_dirac eNorm_lt_top)]
      simp only [integral_dirac, RCLike.inner_apply, conj_trivial, τ, neg_mul,
        Finset.sum_neg_distrib, neg_neg]
      calc ∫ t, divergenceCLM ψ t * A.indicator (1 : ℝ → ℝ) t
          = ∫ t, A.indicator (fun t ↦ deriv ψ t) t :=
            integral_congr_ae (Eventually.of_forall fun t ↦ by
              dsimp only
              rw [divergenceCLM_apply_eq_deriv]; by_cases ht : t ∈ A <;> simp [ht])
        _ = ∫ t in A, deriv ψ t := integral_indicator₀ hAm
        _ = ∑ y ∈ S, ψ y * σ y := hdist ψ
        _ = ∑ y ∈ S, σ y * ψ y := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hae := ae_eq_polarDensity hloc hfin hτloc hrep
    rw [hlam_eq] at hae
    by_contra hne
    have hne' : τ ⟨y, trivial⟩ ≠ polarDensity volume (⊤ : Opens ℝ) (A.indicator 1) ⟨y, trivial⟩ :=
      Ne.symm hne
    have h0 : lamS {⟨y, trivial⟩} = 0 :=
      measure_mono_null (singleton_subset_iff.mpr hne') (ae_iff.mp hae)
    have hge1 : (1 : ℝ≥0∞) ≤ lamS {⟨y, trivial⟩} := by
      have hle : Measure.dirac (⟨y, trivial⟩ : (⊤ : Opens ℝ)) {⟨y, trivial⟩} ≤
          lamS {⟨y, trivial⟩} := by
        rw [finsetSum_measure_apply]
        exact Finset.single_le_sum (f := fun z ↦
          Measure.dirac (⟨z, trivial⟩ : (⊤ : Opens ℝ)) {⟨y, trivial⟩}) (fun _ _ ↦ bot_le) hy
      simpa [Measure.dirac_apply' _ (measurableSet_singleton _)] using hle
    rw [h0] at hge1
    exact one_ne_zero (nonpos_iff_eq_zero.mp hge1)
  have hsep (y : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, z ≠ y → δ < |z - y| := by
    let T := S.erase y
    by_cases hT : T.Nonempty
    · let d := T.inf' hT (fun z ↦ |z - y|)
      have hd : 0 < d := (Finset.lt_inf'_iff hT).mpr fun z hz ↦
        abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hz).1)
      refine ⟨d / 2, half_pos hd, fun z hz hne ↦ ?_⟩
      have hle : d ≤ |z - y| := Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hne, hz⟩)
      linarith
    · exact ⟨1, one_pos, fun z hz hne ↦ False.elim (hT ⟨z, Finset.mem_erase.mpr ⟨hne, hz⟩⟩)⟩
  have hmem_and_normal (y : ℝ) (hy : y ∈ S) :
      y ∈ reducedBoundary volume ⊤ A ∧ outerNormal volume ⊤ A y = σ y := by
    obtain ⟨δ, hδ, hδ_sep⟩ := hsep y
    have havg : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ⨍ z in ((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall y r,
          polarDensity volume (⊤ : Opens ℝ) (A.indicator 1) z
          ∂variationMeasure volume (⊤ : Opens ℝ) (A.indicator 1) = -σ y := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      have hrest : lamS.restrict (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall y r) =
          Measure.dirac (⟨y, trivial⟩ : (⊤ : Opens ℝ)) := by
        have hmeasB : MeasurableSet (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall y r) :=
          isClosed_closedBall.measurableSet.preimage continuous_subtypeVal.measurable
        ext B hB
        rw [Measure.restrict_apply hB, Measure.dirac_apply' _ hB, finsetSum_measure_apply]
        simp only [Measure.dirac_apply' _ (hB.inter hmeasB)]
        rw [Finset.sum_eq_single y]
        · have hyB : (⟨y, trivial⟩ : (⊤ : Opens ℝ)) ∈
              ((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall y r :=
            mem_closedBall_self hr.1.le
          by_cases hmem : (⟨y, trivial⟩ : (⊤ : Opens ℝ)) ∈ B <;> simp [hmem, hyB]
        · intro z hz hne
          have hnot : (⟨z, trivial⟩ : (⊤ : Opens ℝ)) ∉
              ((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall y r := by
            simp only [mem_preimage, mem_closedBall, Real.dist_eq, not_le]
            exact hr.2.trans (hδ_sep z hz hne)
          simp [hnot]
        · intro hnot; exact absurd hy hnot
      have hmeas_ball : lamS (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall y r) = 1 := by
        have h1 := congrArg (fun m : Measure (⊤ : Opens ℝ) ↦ m univ) hrest
        simpa [Measure.restrict_apply_univ] using h1
      rw [hlam_eq, setAverage_eq, hrest, integral_dirac, Measure.real_def, hmeas_ball,
        ENNReal.toReal_one, inv_one, one_smul, hpolar y hy]
    have htend : Tendsto (fun r ↦ ⨍ z in ((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall y r,
        polarDensity volume (⊤ : Opens ℝ) (A.indicator 1) z
        ∂variationMeasure volume (⊤ : Opens ℝ) (A.indicator 1)) (𝓝[>] 0) (𝓝 (-σ y)) :=
      tendsto_const_nhds.congr' (havg.mono fun _ h ↦ h.symm)
    have hnorm : ‖-σ y‖ = 1 := by
      rw [norm_neg, Real.norm_eq_abs]
      rcases hσ y hy with h | h <;> simp [h]
    exact ⟨mem_reducedBoundary.mpr ⟨trivial, -σ y, hnorm, htend⟩,
      by rw [outerNormal_eq_of_tendsto htend, neg_neg]⟩
  have hrb : reducedBoundary volume ⊤ A = (S : Set ℝ) := by
    ext y; constructor
    · intro hy
      by_contra hnot
      obtain ⟨δ, hδ, hδ_sep⟩ := hsep y
      have h0 : variationMeasure volume (⊤ : Opens ℝ) (A.indicator 1)
          (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall y (δ / 2)) = 0 := by
        rw [hlam_eq, finsetSum_measure_apply]
        have hmeasB : MeasurableSet (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall y (δ / 2)) :=
          isClosed_closedBall.measurableSet.preimage continuous_subtypeVal.measurable
        simp only [Measure.dirac_apply' _ hmeasB]
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        have hne : z ≠ y := fun heq ↦ hnot (heq ▸ hz)
        have hnotB : (⟨z, trivial⟩ : (⊤ : Opens ℝ)) ∉
            ((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall y (δ / 2) := by
          simp only [mem_preimage, mem_closedBall, Real.dist_eq, not_le]
          linarith [hδ_sep z hz hne]
        simp [hnotB]
      exact variationMeasure_preimage_closedBall_ne_zero hy (half_pos hδ) h0
    · intro hy; exact (hmem_and_normal y hy).1
  have hconst (a b : ℝ) (hdisj : Disjoint (Ioo a b) (S : Set ℝ)) :
      ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
        A.indicator (1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ c := by
    refine ae_eq_const_on_Ioo_of_totalVariationOn_eq_zero hAm ?_
    rw [htv ⟨Ioo a b, isOpen_Ioo⟩]
    have hemp : (S : Set ℝ) ∩ Ioo a b = ∅ := hdisj.symm.inter_eq
    simp [hemp]
  have hjumps (y : ℝ) (hy : y ∈ S) :
      TauCeti.MeasureTheory.preciseRepresentative volume (A.indicator (1 : ℝ → ℝ)) y = 1 / 2 ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (A.indicator (1 : ℝ → ℝ)))
        (𝓝[<] y) (𝓝 (if σ y = 1 then (1 : ℝ) else 0)) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (A.indicator (1 : ℝ → ℝ)))
        (𝓝[>] y) (𝓝 (if σ y = 1 then (0 : ℝ) else 1)) := by
    obtain ⟨δ, hδ, hδ_sep⟩ := hsep y
    have hdisjL : Disjoint (Ioo (y - δ) y) (S : Set ℝ) := by
      rw [Set.disjoint_left]
      intro z ⟨_, hzr⟩ hzS
      have hlt : δ < |z - y| := hδ_sep z hzS hzr.ne
      rw [abs_of_neg (sub_neg.mpr hzr)] at hlt
      linarith
    have hdisjR : Disjoint (Ioo y (y + δ)) (S : Set ℝ) := by
      rw [Set.disjoint_left]
      intro z ⟨hzl, _⟩ hzS
      have hlt : δ < |z - y| := hδ_sep z hzS hzl.ne'
      rw [abs_of_pos (sub_pos.mpr hzl)] at hlt
      linarith
    obtain ⟨cL, hcL01, hcL_ae⟩ := hconst (y - δ) y hdisjL
    obtain ⟨cR, hcR01, hcR_ae⟩ := hconst y (y + δ) hdisjR
    have hjump_eq : cL - cR = σ y := by
      obtain ⟨ψ, _, hψ1, hψsupp⟩ := TestFunction.exists_cutoff_tsupport_subset
        (Ω := (⊤ : Opens ℝ)) (n := (⊤ : ℕ∞)) isCompact_singleton
        (isOpen_Ioo.mem_nhdsSet.mpr
          (singleton_subset_iff.mpr (show y ∈ Ioo (y - δ) (y + δ) by constructor <;> linarith)))
        (subset_univ _)
      have hψy : ψ y = 1 := hψ1.self_of_nhdsSet _ rfl
      have hψL : ψ (y - δ) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl _ (hψsupp hm).1
      have hψR : ψ (y + δ) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl _ (hψsupp hm).2
      have hrhs : ∑ z ∈ S, ψ z * σ z = σ y := by
        rw [Finset.sum_eq_single y (fun z hz hne ↦ ?_) (fun h ↦ absurd hy h), hψy, one_mul]
        have hnot : z ∉ Ioo (y - δ) (y + δ) := fun ⟨hzl, hzr⟩ ↦ by
          have hlt : δ < |z - y| := hδ_sep z hz hne
          rcases lt_abs.mp hlt with h1 | h2 <;> linarith
        have h0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hψsupp hm)
        rw [h0, zero_mul]
      have hlhs : ∫ t in A, deriv ψ t = cL - cR := by
        have hsupp_deriv : ∀ t, t ∉ Ioo (y - δ) (y + δ) → deriv ψ t = 0 := fun t ht ↦ by
          have h0 : (ψ : ℝ → ℝ) =ᶠ[𝓝 t] 0 :=
            notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ ht (hψsupp hm)
          rw [h0.deriv_eq]; simp
        have hcontd : Continuous (deriv (ψ : ℝ → ℝ)) := ψ.contDiff.continuous_deriv (by simp)
        have hint_full : Integrable (fun t ↦ A.indicator (1 : ℝ → ℝ) t * deriv ψ t) volume := by
          have hmeas : AEStronglyMeasurable
              (fun t ↦ A.indicator (1 : ℝ → ℝ) t * deriv ψ t) volume :=
            (aestronglyMeasurable_const.indicator₀ hAm).mul hcontd.aestronglyMeasurable
          refine (hcontd.integrable_of_hasCompactSupport
            (ψ.hasCompactSupport.deriv)).norm.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
          by_cases ht : t ∈ A <;> simp [ht]
        have h1 : (∫ t in A, deriv ψ t) =
            ∫ t in Ioo (y - δ) (y + δ), A.indicator (1 : ℝ → ℝ) t * deriv ψ t := by
          rw [← integral_indicator₀ hAm,
            ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (y - δ) (y + δ))
              (fun t ht ↦ by simp [hsupp_deriv t ht])]
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          by_cases ht : t ∈ A <;> simp [ht]
        have hsplit : Ioo (y - δ) (y + δ) =ᵐ[volume]
            (Ioo (y - δ) y ∪ Ioo y (y + δ) : Set ℝ) := by
          have hdiff : Ioo (y - δ) (y + δ) \ (Ioo (y - δ) y ∪ Ioo y (y + δ)) = {y} := by
            ext t; simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff]
            constructor
            · rintro ⟨⟨h1, h2⟩, hnot⟩
              push Not at hnot
              have hge : y ≤ t := hnot.1 h1
              by_contra hne
              have hgt : y < t := lt_of_le_of_ne hge (Ne.symm hne)
              linarith [hnot.2 hgt]
            · rintro rfl
              exact ⟨⟨by linarith, by linarith⟩, by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith⟩
          refine ae_eq_set.mpr ⟨by rw [hdiff, Real.volume_singleton], ?_⟩
          have : (Ioo (y - δ) y ∪ Ioo y (y + δ)) \ Ioo (y - δ) (y + δ) = ∅ := by
            rw [Set.sdiff_eq_empty]
            rintro t (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
          rw [this, measure_empty]
        have hdisj_LR : Disjoint (Ioo (y - δ) y) (Ioo y (y + δ)) :=
          Set.disjoint_left.mpr fun t h1 h2 ↦ lt_irrefl _ (h1.2.trans h2.1)
        rw [h1, setIntegral_congr_set hsplit, setIntegral_union hdisj_LR
          measurableSet_Ioo hint_full.integrableOn hint_full.integrableOn]
        have hL_eq : (∫ t in Ioo (y - δ) y, A.indicator (1 : ℝ → ℝ) t * deriv ψ t) = cL := by
          have hcongr : (∫ t in Ioo (y - δ) y, A.indicator (1 : ℝ → ℝ) t * deriv ψ t) =
              ∫ t in Ioo (y - δ) y, cL * deriv ψ t := by
            refine setIntegral_congr_ae measurableSet_Ioo ?_
            filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hcL_ae] with t ht htI
            rw [ht htI]
          rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_deriv_eq_sub_uIoo
              ψ.continuous.continuousOn
              (fun t _ ↦ ψ.contDiff.differentiable (by simp) t)
              (hcontd.intervalIntegrable _ _),
            hψy, hψL, sub_zero, mul_one]
        have hR_eq : (∫ t in Ioo y (y + δ), A.indicator (1 : ℝ → ℝ) t * deriv ψ t) = -cR := by
          have hcongr : (∫ t in Ioo y (y + δ), A.indicator (1 : ℝ → ℝ) t * deriv ψ t) =
              ∫ t in Ioo y (y + δ), cR * deriv ψ t := by
            refine setIntegral_congr_ae measurableSet_Ioo ?_
            filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hcR_ae] with t ht htI
            rw [ht htI]
          rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_deriv_eq_sub_uIoo
              ψ.continuous.continuousOn
              (fun t _ ↦ ψ.contDiff.differentiable (by simp) t)
              (hcontd.intervalIntegrable _ _),
            hψR, hψy, zero_sub, mul_neg_one]
        rw [hL_eq, hR_eq, sub_eq_add_neg]
      exact hlhs.symm.trans ((hdist ψ).trans hrhs)
    have hcLR : cL = (if σ y = 1 then (1 : ℝ) else 0) ∧
        cR = (if σ y = 1 then (0 : ℝ) else 1) := by
      rcases hσ y hy with h1 | hm1
      · simp only [h1, ↓reduceIte]
        rcases hcL01 with rfl | rfl <;> rcases hcR01 with rfl | rfl <;>
          constructor <;> linarith
      · have hne : σ y ≠ 1 := by linarith
        simp only [hne, ↓reduceIte]
        rcases hcL01 with rfl | rfl <;> rcases hcR01 with rfl | rfl <;>
          constructor <;> linarith
    have hli : LocallyIntegrable (A.indicator (1 : ℝ → ℝ)) volume :=
      locallyIntegrableOn_univ.mp (locallyIntegrableOn_indicator_one hAm ⊤)
    have hEqL : EqOn (TauCeti.MeasureTheory.preciseRepresentative volume (A.indicator (1 : ℝ → ℝ)))
        (fun _ ↦ cL) (Ioo (y - δ) y) :=
      TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn isOpen_Ioo
        (hli.locallyIntegrableOn _) hcL_ae continuousOn_const
    have hEqR : EqOn (TauCeti.MeasureTheory.preciseRepresentative volume (A.indicator (1 : ℝ → ℝ)))
        (fun _ ↦ cR) (Ioo y (y + δ)) :=
      TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn isOpen_Ioo
        (hli.locallyIntegrableOn _) hcR_ae continuousOn_const
    have hat_y : TauCeti.MeasureTheory.preciseRepresentative volume (A.indicator (1 : ℝ → ℝ)) y =
        1 / 2 := by
      refine TauCeti.MeasureTheory.preciseRepresentative_eq_of_tendsto ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨hr0, hrδ⟩
      have hB : closedBall y r =ᵐ[volume] (Ioo (y - r) y ∪ Ioo y (y + r) : Set ℝ) := by
        rw [Real.closedBall_eq_Icc]
        have hdiff : Icc (y - r) (y + r) \ (Ioo (y - r) y ∪ Ioo y (y + r)) =
            {y - r, y, y + r} := by
          ext t
          simp only [Set.mem_sdiff, mem_Icc, mem_union, mem_Ioo, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, hnot⟩
            push Not at hnot
            by_cases ht1 : t = y - r
            · exact Or.inl ht1
            · by_cases ht2 : t = y
              · exact Or.inr (Or.inl ht2)
              · right; right
                have hlt1 : y - r < t := lt_of_le_of_ne h1 (Ne.symm ht1)
                have hge : y ≤ t := hnot.1 hlt1
                have hgt : y < t := lt_of_le_of_ne hge (Ne.symm ht2)
                exact le_antisymm h2 (hnot.2 hgt)
          · rintro (rfl | rfl | rfl)
            · exact ⟨⟨le_rfl, by linarith⟩, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith⟩
            · exact ⟨⟨by linarith, by linarith⟩, by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith⟩
            · exact ⟨⟨by linarith, le_rfl⟩, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith⟩
        refine ae_eq_set.mpr ⟨by rw [hdiff]; exact (Set.toFinite _).measure_zero volume, ?_⟩
        have : (Ioo (y - r) y ∪ Ioo y (y + r)) \ Icc (y - r) (y + r) = ∅ := by
          rw [Set.sdiff_eq_empty]
          rintro t (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
        rw [this, measure_empty]
      have hmeas_ball : volume.real (closedBall y r) = 2 * r := by
        rw [Real.closedBall_eq_Icc, Real.volume_real_Icc_of_le (by linarith)]
        ring
      have hdisj_r : Disjoint (Ioo (y - r) y) (Ioo y (y + r)) :=
        Set.disjoint_left.mpr fun t h1 h2 ↦ lt_irrefl _ (h1.2.trans h2.1)
      have hintL : IntegrableOn (A.indicator (1 : ℝ → ℝ)) (Ioo (y - r) y) volume :=
        (hli.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hintR : IntegrableOn (A.indicator (1 : ℝ → ℝ)) (Ioo y (y + r)) volume :=
        (hli.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hint_B : ∫ t in closedBall y r, A.indicator (1 : ℝ → ℝ) t = (cL + cR) * r := by
        rw [setIntegral_congr_set hB, setIntegral_union hdisj_r measurableSet_Ioo hintL hintR]
        have hIL : (∫ t in Ioo (y - r) y, A.indicator (1 : ℝ → ℝ) t) = cL * r := by
          have hsub : Ioo (y - r) y ⊆ Ioo (y - δ) y := Ioo_subset_Ioo_left (by linarith)
          rw [setIntegral_congr_ae measurableSet_Ioo
              ((ae_restrict_iff' measurableSet_Ioo).mp
                (ae_restrict_of_ae_restrict_of_subset hsub hcL_ae)),
            setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
          ring
        have hIR : (∫ t in Ioo y (y + r), A.indicator (1 : ℝ → ℝ) t) = cR * r := by
          have hsub : Ioo y (y + r) ⊆ Ioo y (y + δ) := Ioo_subset_Ioo_right (by linarith)
          rw [setIntegral_congr_ae measurableSet_Ioo
              ((ae_restrict_iff' measurableSet_Ioo).mp
                (ae_restrict_of_ae_restrict_of_subset hsub hcR_ae)),
            setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
          ring
        rw [hIL, hIR]; ring
      have hcLR_sum : cL + cR = 1 := by
        rcases hσ y hy with h1 | hm1
        · rw [hcLR.1, hcLR.2]; simp [h1]
        · have hne : σ y ≠ 1 := by linarith
          rw [hcLR.1, hcLR.2]; simp [hne]
      rw [setAverage_eq, hmeas_ball, hint_B, hcLR_sum, one_mul, smul_eq_mul]
      field_simp [hr0.ne']
    have htendL : Tendsto
        (TauCeti.MeasureTheory.preciseRepresentative volume (A.indicator (1 : ℝ → ℝ)))
        (𝓝[<] y) (𝓝 (if σ y = 1 then (1 : ℝ) else 0)) := by
      rw [← hcLR.1]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (sub_lt_self y hδ)] with t ht
      exact (hEqL ht).symm
    have htendR : Tendsto
        (TauCeti.MeasureTheory.preciseRepresentative volume (A.indicator (1 : ℝ → ℝ)))
        (𝓝[>] y) (𝓝 (if σ y = 1 then (0 : ℝ) else 1)) := by
      rw [← hcLR.2]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right y hδ)] with t ht
      exact (hEqR ht).symm
    exact ⟨hat_y, htendL, htendR⟩
  exact ⟨hper, hrb, fun y hy ↦ (hmem_and_normal y hy).2, hconst, hjumps⟩

end OneDimAtomic

/-! ### Part 2: Countable `C¹`-Dense Test Functions on `ℝ` -/

section CountableDenseTests

private def polyEval (l : List ℚ) (t : ℝ) : ℝ :=
  ∑ i : Fin l.length, (l[i] : ℝ) * t ^ (i : ℕ)

private def polyAntideriv (l : List ℚ) (a t : ℝ) : ℝ :=
  ∑ i : Fin l.length, (l[i] : ℝ) * (t ^ ((i : ℕ) + 1) - a ^ ((i : ℕ) + 1)) / ((i : ℕ) + 1)

private lemma hasDerivAt_polyAntideriv (l : List ℚ) (a t : ℝ) :
    HasDerivAt (polyAntideriv l a) (polyEval l t) t := by
  unfold polyAntideriv polyEval
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ ((i : ℕ) + 1) - a ^ ((i : ℕ) + 1))
      ((((i : ℕ) + 1 : ℕ) : ℝ) * t ^ (i : ℕ)) t := by
    simpa [Nat.add_sub_cancel] using (hasDerivAt_pow ((i : ℕ) + 1) t).sub_const (a ^ ((i : ℕ) + 1))
  have h1 := (hpow.const_mul (l[i] : ℝ)).div_const (((i : ℕ) + 1 : ℝ))
  refine h1.congr_deriv ?_
  have hne : ((i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hne]

private lemma contDiff_polyAntideriv (l : List ℚ) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (polyAntideriv l a) := by
  unfold polyAntideriv
  refine ContDiff.sum fun i _ ↦ ?_
  fun_prop

private lemma polyAntideriv_self (l : List ℚ) (a : ℝ) : polyAntideriv l a a = 0 := by
  simp [polyAntideriv]

private lemma exists_list_rat_near_continuousOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List ℚ, ∀ t ∈ Icc a b, |polyEval l t - f t| < ε := by
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn a b f hf (ε / 2) (half_pos hε)
  let N := P.natDegree + 1
  let M : ℝ := max (max |a| |b|) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let δ : ℝ := ε / (2 * (N : ℝ) * M ^ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hq (i : Fin N) : ∃ q : ℚ, |(q : ℝ) - P.coeff i| < δ := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (P.coeff i) hδ)
    refine ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hq
  let l : List ℚ := List.ofFn q
  refine ⟨l, fun t ht ↦ ?_⟩
  have htM : |t| ≤ M := by
    have habs : |t| ≤ max |a| |b| := by
      rw [abs_le]
      constructor
      · exact neg_le_of_neg_le ((neg_le_abs a).trans (le_max_left _ _) |>.trans'
          (by linarith [ht.1, neg_abs_le a]))
      · exact ht.2.trans ((le_abs_self b).trans (le_max_right _ _))
    exact habs.trans (le_max_left _ _)
  have hpow_le (i : Fin N) : |t ^ (i : ℕ)| ≤ M ^ N := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) htM _).trans
      (pow_le_pow_right₀ hM1 (Nat.le_of_lt i.isLt))
  have hPeval : P.eval t = ∑ i : Fin N, P.coeff i * t ^ (i : ℕ) := by
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have hdiff : |polyEval l t - P.eval t| < ε / 2 := by
    have hpoly : polyEval l t = ∑ i : Fin N, (q i : ℝ) * t ^ (i : ℕ) := by
      unfold polyEval
      refine Finset.sum_equiv (finCongr (List.length_ofFn (f := q))) (fun _ ↦ by simp)
        fun i _ ↦ ?_
      have hget : l[i] = q (finCongr (List.length_ofFn (f := q)) i) := by
        change (List.ofFn q)[i.val]'(i.isLt) = _
        rw [List.getElem_ofFn]
        rfl
      rw [hget]
      rfl
    rw [hpoly, hPeval, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin N, ((q i : ℝ) * t ^ (i : ℕ) - P.coeff i * t ^ (i : ℕ))|
        ≤ ∑ i : Fin N, |(q i : ℝ) * t ^ (i : ℕ) - P.coeff i * t ^ (i : ℕ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin N, |(q i : ℝ) - P.coeff i| * |t ^ (i : ℕ)| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← sub_mul, abs_mul]
      _ < ∑ _i : Fin N, (δ * M ^ N) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
          have h1 : |(q i : ℝ) - P.coeff i| * |t ^ (i : ℕ)| ≤ |(q i : ℝ) - P.coeff i| * M ^ N :=
            mul_le_mul_of_nonneg_left (hpow_le i) (abs_nonneg _)
          exact h1.trans_lt (mul_lt_mul_of_pos_right (hq i) (pow_pos hMpos N))
      _ = ε / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
          have hne1 : (N : ℝ) ≠ 0 := hNpos.ne'
          have hne2 : M ^ N ≠ 0 := (pow_pos hMpos N).ne'
          field_simp [hne1, hne2]
  have hP' : |P.eval t - f t| < ε / 2 := by
    have h := hP t ht
    simpa [abs_sub_comm] using h
  calc |polyEval l t - f t| = |(polyEval l t - P.eval t) + (P.eval t - f t)| := by ring_nf
    _ ≤ |polyEval l t - P.eval t| + |P.eval t - f t| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff hP'
    _ = ε := add_halves ε

/-- **Countable `C¹`-dense family of compactly supported smooth test functions on `ℝ`.**
There exists a countable family `ψs : ι → 𝓓(⊤, ℝ)` such that every `φ : 𝓓(⊤, ℝ)` is supported
in some compact interval `[-R, R]` (`0 < R`) and can be approximated arbitrarily closely in both
the `C⁰` and `C¹` sup norms by elements `ψs i` also supported in `[-R, R]`. -/
theorem exists_countable_c1_dense_testFunction_real :
    ∃ (ι : Type) (_ : Countable ι) (ψs : ι → 𝓓((⊤ : Opens ℝ), ℝ)),
      ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Icc (-R) R ∧
        ∀ ε > 0, ∃ i : ι,
          tsupport (ψs i) ⊆ Icc (-R) R ∧
          (∀ t, |ψs i t - φ t| ≤ ε) ∧
          (∀ t, |deriv (ψs i) t - deriv φ t| ≤ ε) := by
  have hcut (n : ℕ) : ∃ χ : 𝓓((⊤ : Opens ℝ), ℝ), (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (-(n : ℝ)) n, χ t = 1) ∧ tsupport χ ⊆ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) := by
    have hsub : Icc (-(n : ℝ)) (n : ℝ) ⊆ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨χ, h01, h1, hsupp⟩ := TestFunction.exists_cutoff_tsupport_subset
      (Ω := (⊤ : Opens ℝ)) isCompact_Icc (isOpen_Ioo.mem_nhdsSet.mpr hsub) (subset_univ _)
    exact ⟨χ, h01, fun t ht ↦ h1.self_of_nhdsSet _ ht, hsupp⟩
  choose χ hχ01 hχ1 hχsupp using hcut
  let ψs : ℕ × List ℚ → 𝓓((⊤ : Opens ℝ), ℝ) := fun ⟨n, l⟩ ↦
    ⟨fun t ↦ χ n t * polyAntideriv l (-(n : ℝ) - 1) t,
      (χ n).contDiff.mul (contDiff_polyAntideriv l _),
      (χ n).hasCompactSupport.mul_right,
      subset_univ _⟩
  refine ⟨ℕ × List ℚ, inferInstance, ψs, fun φ ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt (max R₀ 1)
  have hφ_supp : tsupport φ ⊆ Ioo (-(n : ℝ)) (n : ℝ) := fun t ht ↦ by
    have hle : |t| ≤ R₀ := by simpa [mem_closedBall, Real.dist_eq] using hR₀ ht
    have hlt : |t| < (n : ℝ) := hle.trans_lt ((le_max_left R₀ 1).trans_lt hn)
    exact abs_lt.mp hlt
  refine ⟨(n : ℝ) + 1, by positivity,
    fun t ht ↦ ⟨by linarith [(hφ_supp ht).1], by linarith [(hφ_supp ht).2]⟩, fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := ((χ n).hasCompactSupport.deriv).exists_bound_of_continuous
    ((χ n).contDiff.continuous_deriv (by simp))
  let B : ℝ := (max M 0 + 1) * (2 * (n : ℝ) + 2) + 1
  have hBpos : 0 < B := by positivity
  let a : ℝ := -(n : ℝ) - 1
  let b : ℝ := (n : ℝ) + 1
  obtain ⟨l, hl⟩ := exists_list_rat_near_continuousOn
    ((φ.contDiff.continuous_deriv (by simp)).continuousOn) (div_pos hε hBpos)
  have hQ_sub (s : ℝ) (hs : s ∈ Icc a b) :
      |polyAntideriv l a s - φ s| ≤ (ε / B) * (2 * (n : ℝ) + 2) := by
    have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have := hφ_supp hm; dsimp [a] at *; linarith [this.1]
    have hftc : polyAntideriv l a s - φ s = ∫ u in a..s, (polyEval l u - deriv φ u) := by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ polyAntideriv l a u - φ u) :=
        (contDiff_polyAntideriv l a).sub φ.contDiff
      have h1 := intervalIntegral.integral_deriv_eq_sub_uIoo
        (f := fun u ↦ polyAntideriv l a u - φ u)
        hcd.continuous.continuousOn
        (fun u _ ↦ hcd.differentiable (by simp) u)
        ((hcd.continuous_deriv (by simp)).intervalIntegrable a s)
      have hderiv_eq (u : ℝ) :
          deriv (fun x ↦ polyAntideriv l a x - φ x) u = polyEval l u - deriv φ u :=
        ((hasDerivAt_polyAntideriv l a u).sub
          (φ.contDiff.differentiable (by simp) u).hasDerivAt).deriv
      simp_rw [hderiv_eq, polyAntideriv_self, hφa, sub_self, sub_zero] at h1
      exact h1.symm
    rw [hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := s)
      (C := ε / B) fun u hu ↦ by
        rw [uIoc_of_le hs.1] at hu
        rw [Real.norm_eq_abs]
        exact (hl u ⟨le_of_lt hu.1, hu.2.trans hs.2⟩).le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (by dsimp [a, b] at hs ⊢; linarith [hs.2])
      (div_nonneg hε.le hBpos.le))
  have hsupp_nl : tsupport (ψs (n, l) : ℝ → ℝ) ⊆ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    have h1 : tsupport (fun t ↦ χ n t * polyAntideriv l a t) ⊆ tsupport (χ n : ℝ → ℝ) :=
      tsupport_mul_subset_left
    exact h1.trans ((hχsupp n).trans (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  refine ⟨(n, l), hsupp_nl, ?_, ?_⟩
  · intro t
    by_cases htI : t ∈ Icc a b
    · have hpt : ψs (n, l) t - φ t = χ n t * (polyAntideriv l a t - φ t) := by
        change χ n t * polyAntideriv l a t - φ t = χ n t * (polyAntideriv l a t - φ t)
        by_cases ht_supp : t ∈ Icc (-(n : ℝ)) n
        · rw [hχ1 n t ht_supp]; ring
        · have hφ0 : φ t = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ ht_supp (Ioo_subset_Icc_self (hφ_supp hm))
          rw [hφ0, sub_zero, sub_zero]
      rw [hpt, abs_mul, abs_of_nonneg (hχ01 n t).1]
      calc χ n t * |polyAntideriv l a t - φ t|
          ≤ 1 * ((ε / B) * (2 * (n : ℝ) + 2)) :=
            mul_le_mul (hχ01 n t).2 (hQ_sub t htI) (abs_nonneg _) zero_le_one
        _ ≤ ε := by
            rw [one_mul, div_mul_eq_mul_div, div_le_iff₀ hBpos]
            have hM0 : 0 ≤ max M 0 := le_max_right M 0
            have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
            have hleB : 2 * (n : ℝ) + 2 ≤ B := by
              dsimp only [B]
              nlinarith
            exact mul_le_mul_of_nonneg_left hleB hε.le
    · have hψ0 : ψs (n, l) t = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦
          htI (by have := hsupp_nl hm; dsimp [a, b]; constructor <;> linarith [this.1, this.2])
      have hφ0 : φ t = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ htI ⟨by linarith [(hφ_supp hm).1],
          by linarith [(hφ_supp hm).2]⟩
      rw [hψ0, hφ0, sub_self, abs_zero]
      exact hε.le
  · intro t
    have hderiv_ψ : deriv (ψs (n, l)) t =
        deriv (χ n) t * polyAntideriv l a t + χ n t * polyEval l t := by
      have hd := ((χ n).contDiff.differentiable (by simp) t).hasDerivAt.mul
        (hasDerivAt_polyAntideriv l a t)
      exact hd.deriv
    by_cases htI : t ∈ Icc a b
    · have hpt : deriv (ψs (n, l)) t - deriv φ t =
          deriv (χ n) t * (polyAntideriv l a t - φ t) + χ n t * (polyEval l t - deriv φ t) := by
        rw [hderiv_ψ]
        by_cases ht_supp : t ∈ Ioo (-(n : ℝ)) n
        · have hχ_ev : (χ n : ℝ → ℝ) =ᶠ[𝓝 t] fun _ ↦ 1 :=
            Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_supp) fun s hs ↦
              hχ1 n s (Ioo_subset_Icc_self hs)
          have hχd0 : deriv (χ n) t = 0 := by rw [hχ_ev.deriv_eq]; simp
          rw [hχd0, hχ1 n t (Ioo_subset_Icc_self ht_supp)]; ring
        · have hφ_ev : (φ : ℝ → ℝ) =ᶠ[𝓝 t] 0 :=
            notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ ht_supp (hφ_supp hm)
          have hφ0 : φ t = 0 := hφ_ev.eq_of_nhds
          have hφd0 : deriv φ t = 0 := by rw [hφ_ev.deriv_eq]; simp
          rw [hφ0, hφd0]; ring
      rw [hpt]
      have hMd : |deriv (χ n) t| ≤ max M 0 := by
        simpa [Real.norm_eq_abs] using (hM t).trans (le_max_left M 0)
      calc |deriv (χ n) t * (polyAntideriv l a t - φ t) + χ n t * (polyEval l t - deriv φ t)|
          ≤ |deriv (χ n) t| * |polyAntideriv l a t - φ t| + |χ n t| * |polyEval l t - deriv φ t| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ max M 0 * ((ε / B) * (2 * (n : ℝ) + 2)) + 1 * (ε / B) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hMd (hQ_sub t htI) (abs_nonneg _) (le_max_right M 0)
            · rw [abs_of_nonneg (hχ01 n t).1]
              exact mul_le_mul (hχ01 n t).2 (hl t htI).le (abs_nonneg _) zero_le_one
        _ ≤ ε := by
            have hle : max M 0 * ((ε / B) * (2 * (n : ℝ) + 2)) + 1 * (ε / B) ≤
                ((max M 0 + 1) * (2 * (n : ℝ) + 2) + 1) * (ε / B) := by
              have hεB : 0 ≤ ε / B := div_nonneg hε.le hBpos.le
              have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
              nlinarith
            exact hle.trans_eq (by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hBpos.ne'])
    · have hψ_ev : (ψs (n, l) : ℝ → ℝ) =ᶠ[𝓝 t] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hm ↦
          htI (by have := hsupp_nl hm; dsimp [a, b]; constructor <;> linarith [this.1, this.2])
      have hφ_ev : (φ : ℝ → ℝ) =ᶠ[𝓝 t] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hm ↦
          htI ⟨by linarith [(hφ_supp hm).1], by linarith [(hφ_supp hm).2]⟩
      rw [hψ_ev.deriv_eq, hφ_ev.deriv_eq]; simp [hε.le]

end CountableDenseTests

end MeasureTheory
