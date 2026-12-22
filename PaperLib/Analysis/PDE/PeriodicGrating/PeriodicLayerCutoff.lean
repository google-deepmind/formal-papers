module

public import PaperLib.Analysis.PDE.PeriodicGrating.PeriodicLayerSpace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Periodic Layer Cell Divergence Theorem and Target-Value Cutoff Approximation

Divergence theorem, uniform boundary collar estimates, and target-value cutoff regularization on
the periodic grating layer strip `layerStrip f g` and single-period cell `layerCell f g Λ`:

1. `PeriodicGrating.integral_layerPeriodic_div_eq_zero`: divergence identity on `layerCell f g Λ`
   for globally `C¹` vector fields `(F₀, F₁)` with `Λ`-periodic horizontal component `F₀`
   vanishing outside `layerStrip f g`.
2. `PeriodicGrating.exists_layerPeriodic_collar_norm_lt`: uniform collar bound for continuous
   `Λ`-periodic functions on `closure (layerStrip f g)` vanishing on `frontier (layerStrip f g)`.
3. `PeriodicGrating.layerAmplitudeWeight` and `PeriodicGrating.layerTargetCutoff`: smooth
   amplitude cutoff weight `η_δ(|w|²)` and collar-vanishing target-value truncation inside
   `layerStrip f g`, converging to its `LayerPeriodicH10` limit via mollification
   (`PeriodicGrating.ofContDiffLayerCell_layerTargetCutoff_mem`).
4. `PeriodicGrating.exists_mem_layerCell_ne_zero` and
   `PeriodicGrating.setIntegral_layerCell_norm_sq_pos_of_ne_zero`: positivity of the `L²` cell
   norm for nontrivial periodic continuous functions on `layerStrip f g`.

Foundational results proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng, *Near-field reconstruction of periodic structures
  with superimposed illumination*, arXiv:2404.07763 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicGrating

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace Real Topology

/-! ### 1. Cell Divergence Identity and Uniform Collar Bounds -/

private def planarCoordCLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private def planarToProdEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma planarToProdEquiv_symm_apply (q : ℝ × ℝ) :
    planarToProdEquiv.symm q = Elasticity.planarRealVecMk q.1 q.2 := by
  apply Elasticity.euclideanRealFinTwo_ext <;> rfl

private lemma measurePreserving_planarToProdEquiv_symm :
    MeasurePreserving planarToProdEquiv.symm (volume.prod volume) volume := by
  have h1 : MeasurePreserving planarToProdEquiv volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  exact h1.symm planarToProdEquiv

private lemma periodic_planar_int_mul {Λ : ℝ} {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hw_per : ∀ p : EuclideanSpace ℝ (Fin 2),
      w (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = w p)
    (x y : ℝ) (k : ℤ) :
    w (Elasticity.planarRealVecMk (x + (k : ℝ) * Λ) y) = w (Elasticity.planarRealVecMk x y) := by
  have hw_nat : ∀ (x₀ y₀ : ℝ) (n : ℕ),
      w (Elasticity.planarRealVecMk (x₀ + (n : ℝ) * Λ) y₀) =
        w (Elasticity.planarRealVecMk x₀ y₀) := fun x₀ y₀ n ↦ by
    induction n with
    | zero => simp
    | succ m hm =>
      have hp := hw_per (Elasticity.planarRealVecMk (x₀ + (m : ℝ) * Λ) y₀)
      simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
        at hp
      have hex : x₀ + ((m + 1 : ℕ) : ℝ) * Λ = x₀ + (m : ℝ) * Λ + Λ := by push_cast; ring
      rw [hex, hp, hm]
  cases k with
  | ofNat n => simpa using hw_nat x y n
  | negSucc n =>
    have h := hw_nat (x + ((-(n + 1 : ℤ) : ℝ)) * Λ) y (n + 1)
    have hex : x + ((-(n + 1 : ℤ) : ℝ)) * Λ + ((n + 1 : ℕ) : ℝ) * Λ = x := by push_cast; ring
    rw [hex] at h
    simpa using h.symm

private lemma hasDerivAt_vert_slice {F : EuclideanSpace ℝ (Fin 2) → ℂ} (hF : ContDiff ℝ 1 F)
    (x y : ℝ) :
    HasDerivAt (fun s ↦ F (Elasticity.planarRealVecMk x s))
      (Elasticity.planarPartial 1 F (Elasticity.planarRealVecMk x y)) y := by
  have hlin : (fun s : ℝ ↦ Elasticity.planarRealVecMk x s) =
      fun s : ℝ ↦ Elasticity.planarRealVecMk x 0 + s • Elasticity.planarBasis 1 := by
    ext s i; fin_cases i <;> simp [Elasticity.planarBasis_apply]
  have hcurve : HasDerivAt (fun s : ℝ ↦ Elasticity.planarRealVecMk x s)
      (Elasticity.planarBasis 1) y := by
    rw [hlin]
    simpa using ((hasDerivAt_id y).smul_const (Elasticity.planarBasis 1)).const_add
      (Elasticity.planarRealVecMk x 0)
  exact (hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y hcurve

private lemma hasDerivAt_horiz_slice {F : EuclideanSpace ℝ (Fin 2) → ℂ} (hF : ContDiff ℝ 1 F)
    (x y : ℝ) :
    HasDerivAt (fun s ↦ F (Elasticity.planarRealVecMk s y))
      (Elasticity.planarPartial 0 F (Elasticity.planarRealVecMk x y)) x := by
  have hlin : (fun s : ℝ ↦ Elasticity.planarRealVecMk s y) =
      fun s : ℝ ↦ Elasticity.planarRealVecMk 0 y + s • Elasticity.planarBasis 0 := by
    ext s i; fin_cases i <;> simp [Elasticity.planarBasis_apply]
  have hcurve : HasDerivAt (fun s : ℝ ↦ Elasticity.planarRealVecMk s y)
      (Elasticity.planarBasis 0) x := by
    rw [hlin]
    simpa using ((hasDerivAt_id x).smul_const (Elasticity.planarBasis 0)).const_add
      (Elasticity.planarRealVecMk 0 y)
  exact (hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x hcurve

private lemma continuous_planarSlice_vert (x : ℝ) :
    Continuous (fun s : ℝ ↦ Elasticity.planarRealVecMk x s) := by
  have hlin : (fun s : ℝ ↦ Elasticity.planarRealVecMk x s) =
      fun s : ℝ ↦ Elasticity.planarRealVecMk x 0 + s • Elasticity.planarBasis 1 := by
    ext s i; fin_cases i <;> simp [Elasticity.planarBasis_apply]
  rw [hlin]; fun_prop

private lemma continuous_planarSlice_horiz (y : ℝ) :
    Continuous (fun s : ℝ ↦ Elasticity.planarRealVecMk s y) := by
  have hlin : (fun s : ℝ ↦ Elasticity.planarRealVecMk s y) =
      fun s : ℝ ↦ Elasticity.planarRealVecMk 0 y + s • Elasticity.planarBasis 0 := by
    ext s i; fin_cases i <;> simp [Elasticity.planarBasis_apply]
  rw [hlin]; fun_prop

private lemma layerCell_slice_integral_eq {F₀ : Type*} [NormedAddCommGroup F₀]
    [NormedSpace ℝ F₀] {f g : ℝ → ℝ} (Λ : ℝ) (F : EuclideanSpace ℝ (Fin 2) → F₀) (x : ℝ) :
    (∫ y : ℝ, (layerCell f g Λ).indicator F (planarToProdEquiv.symm (x, y))) =
      (Ioo 0 Λ).indicator
        (fun x ↦ ∫ y in Ioo (f x) (g x), F (Elasticity.planarRealVecMk x y)) x := by
  by_cases hx : x ∈ Ioo 0 Λ
  · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Ioo]
    congr 1; ext y; rw [planarToProdEquiv_symm_apply]
    by_cases hy : y ∈ Ioo (f x) (g x)
    · have hmem : Elasticity.planarRealVecMk x y ∈ layerCell f g Λ :=
        (mem_layerCell_iff f g Λ _).mpr ⟨by simp [hx.1], by simp [hx.2], by simp [hy.1],
          by simp [hy.2]⟩
      rw [indicator_of_mem hmem, indicator_of_mem hy]
    · have hnmem : Elasticity.planarRealVecMk x y ∉ layerCell f g Λ := fun h ↦ by
        rw [mem_layerCell_iff] at h
        simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
          at h
        exact hy ⟨h.2.2.1, h.2.2.2⟩
      rw [indicator_of_notMem hnmem, indicator_of_notMem hy]
  · rw [indicator_of_notMem hx]
    simp only [planarToProdEquiv_symm_apply]
    have hzero : ∀ y : ℝ, (layerCell f g Λ).indicator F (Elasticity.planarRealVecMk x y) = 0 :=
      fun y ↦ indicator_of_notMem (fun h ↦ by
        rw [mem_layerCell_iff] at h
        simp only [Elasticity.planarRealVecMk_zero_apply] at h
        exact hx ⟨h.1, h.2.1⟩) F
    simp [hzero]

private lemma setIntegral_layerCell_eq_iterated {F₀ : Type*} [NormedAddCommGroup F₀]
    [NormedSpace ℝ F₀] {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → F₀} (hInt : IntegrableOn F (layerCell f g Λ) volume) :
    ∫ p in layerCell f g Λ, F p =
      ∫ x in Ioo 0 Λ, ∫ y in Ioo (f x) (g x), F (Elasticity.planarRealVecMk x y) := by
  have hmCell : MeasurableSet (layerCell f g Λ) := (isOpen_layerCell hf hg Λ).measurableSet
  have hcomp : Integrable (fun z : ℝ × ℝ ↦ (layerCell f g Λ).indicator F
      (planarToProdEquiv.symm z)) (volume.prod volume) :=
    (measurePreserving_planarToProdEquiv_symm.integrable_comp_emb
      planarToProdEquiv.symm.measurableEmbedding).mpr ((integrable_indicator_iff hmCell).mpr hInt)
  rw [← integral_indicator hmCell, ← measurePreserving_planarToProdEquiv_symm.integral_comp
      planarToProdEquiv.symm.measurableEmbedding, integral_prod _ hcomp]
  simp_rw [layerCell_slice_integral_eq]
  exact integral_indicator measurableSet_Ioo

/-- Divergence theorem on the single-period layer cell `layerCell f g Λ` for globally `C¹` vector
fields `(F₀, F₁)` whose horizontal component `F₀` is `Λ`-periodic in `x` and which vanish outside
`layerStrip f g`. -/
theorem integral_layerPeriodic_div_eq_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Λ : ℝ} (hΛ : 0 < Λ) {F₀ F₁ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hF₀ : ContDiff ℝ 1 F₀) (hF₁ : ContDiff ℝ 1 F₁)
    (hF₀_per : ∀ p : EuclideanSpace ℝ (Fin 2),
      F₀ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = F₀ p)
    (hsupp : ∀ p : EuclideanSpace ℝ (Fin 2), p ∉ layerStrip f g → F₀ p = 0 ∧ F₁ p = 0) :
    ∫ p in layerCell f g Λ,
      (Elasticity.planarPartial 0 F₀ p + Elasticity.planarPartial 1 F₁ p) = 0 := by
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := 0) (b := Λ)).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := 0) (b := Λ)).exists_bound_of_continuousOn hg.continuousOn
  set M : ℝ := |Mf| + |Mg| + 1
  have hout : ∀ x ∈ Icc 0 Λ, ∀ y : ℝ, |y| ≥ M →
      Elasticity.planarRealVecMk x y ∉ layerStrip f g := by
    intro x hx y hy hmem
    have hfx : |f x| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf x hx
    have hgx : |g x| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg x hx
    have hf_lo : -|Mf| ≤ f x := by linarith [(abs_le.mp (hfx.trans (le_abs_self Mf))).1]
    have hg_hi : g x ≤ |Mg| := by linarith [(abs_le.mp (hgx.trans (le_abs_self Mg))).2]
    rw [mem_layerStrip_iff] at hmem
    simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply] at hmem
    have habs : |y| < M := abs_lt.mpr
      ⟨by change -(|Mf| + |Mg| + 1) < y; linarith [hmem.1, hf_lo, abs_nonneg Mf, abs_nonneg Mg],
       by change y < |Mf| + |Mg| + 1; linarith [hmem.2, hg_hi, abs_nonneg Mf, abs_nonneg Mg]⟩
    linarith
  have hd0_c : Continuous (Elasticity.planarPartial 0 F₀) :=
    (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis 0)).continuous.comp
      (hF₀.continuous_fderiv one_ne_zero)
  have hd1_c : Continuous (Elasticity.planarPartial 1 F₁) :=
    (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis 1)).continuous.comp
      (hF₁.continuous_fderiv one_ne_zero)
  have hzero_out : ∀ p : EuclideanSpace ℝ (Fin 2), p ∉ closure (layerStrip f g) →
      Elasticity.planarPartial 0 F₀ p = 0 ∧ Elasticity.planarPartial 1 F₁ p = 0 := fun p hp ↦ by
    have hev₀ : F₀ =ᶠ[𝓝 p] 0 :=
      Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hp) fun q hq ↦
        (hsupp q fun hqs ↦ hq (subset_closure hqs)).1
    have hev₁ : F₁ =ᶠ[𝓝 p] 0 :=
      Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hp) fun q hq ↦
        (hsupp q fun hqs ↦ hq (subset_closure hqs)).2
    exact ⟨by rw [Elasticity.planarPartial_congr_nhds 0 hev₀, Elasticity.planarPartial_zero],
      by rw [Elasticity.planarPartial_congr_nhds 1 hev₁, Elasticity.planarPartial_zero]⟩
  have hcl_sub : closure (layerStrip f g) ⊆ {p | f (p 0) ≤ p 1 ∧ p 1 ≤ g (p 0)} :=
    closure_minimal (fun p hp ↦ by rw [mem_layerStrip_iff] at hp; exact ⟨hp.1.le, hp.2.le⟩)
      ((isClosed_le (hf.comp (planarCoordCLM 0).continuous) (planarCoordCLM 1).continuous).inter
        (isClosed_le (planarCoordCLM 1).continuous (hg.comp (planarCoordCLM 0).continuous)))
  have hcl_eq_strip_bdry : ∀ x : ℝ,
      Elasticity.planarRealVecMk x (f x) ∉ layerStrip f g ∧
      Elasticity.planarRealVecMk x (g x) ∉ layerStrip f g := fun x ↦ by
    simp [mem_layerStrip_iff]
  have hb := (isBounded_layerCell hf hg Λ).isCompact_closure
  have hint0 : IntegrableOn (Elasticity.planarPartial 0 F₀) (layerCell f g Λ) volume :=
    hd0_c.continuousOn.integrableOn_compact hb |>.mono_set subset_closure
  have hint1 : IntegrableOn (Elasticity.planarPartial 1 F₁) (layerCell f g Λ) volume :=
    hd1_c.continuousOn.integrableOn_compact hb |>.mono_set subset_closure
  rw [integral_add hint0 hint1,
    setIntegral_layerCell_eq_iterated hf hg Λ hint0,
    setIntegral_layerCell_eq_iterated hf hg Λ hint1]
  have hint1_zero : ∫ x in Ioo 0 Λ,
      ∫ y in Ioo (f x) (g x),
        Elasticity.planarPartial 1 F₁ (Elasticity.planarRealVecMk x y) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    rcases lt_or_ge (f x) (g x) with hlt | hge
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hasDerivAt_vert_slice hF₁ x y)
        ((hd1_c.comp (continuous_planarSlice_vert x)).intervalIntegrable _ _),
        (hsupp _ (hcl_eq_strip_bdry x).2).2, (hsupp _ (hcl_eq_strip_bdry x).1).2, sub_self]
    · rw [Ioo_eq_empty (not_lt.mpr hge), setIntegral_empty]
  have hint0_zero : ∫ x in Ioo 0 Λ,
      ∫ y in Ioo (f x) (g x),
        Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y) = 0 := by
    have hext_slice : ∀ x ∈ Ioo 0 Λ,
        (∫ y in Ioo (f x) (g x), Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y)) =
          ∫ y in Ioo (-M) M, Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y) := by
      intro x hx
      have hsub : Ioo (f x) (g x) ⊆ Ioo (-M) M := fun y hy ↦ by
        by_contra hnot
        have hm : |y| ≥ M := by
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot
          rcases hnot with h1 | h2
          · exact le_abs.mpr (Or.inr (by linarith))
          · exact le_abs.mpr (Or.inl h2)
        exact hout x ⟨hx.1.le, hx.2.le⟩ y hm
          ((mem_layerStrip_iff f g _).mpr ⟨by simpa using hy.1, by simpa using hy.2⟩)
      have hae : ∀ᵐ y ∂volume.restrict (Ioo (-M) M), y ∉ Ioo (f x) (g x) →
          Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y) = 0 := by
        have hae_ne : ∀ᵐ y ∂volume, y ≠ f x ∧ y ≠ g x := by
          rw [ae_iff]
          have hsub_null : {a : ℝ | ¬(a ≠ f x ∧ a ≠ g x)} ⊆ {f x, g x} := fun a ha ↦ by
            by_contra h; exact ha ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩
          exact measure_mono_null hsub_null
            (((Set.finite_singleton (g x)).insert (f x)).countable.measure_zero volume)
        filter_upwards [ae_restrict_of_ae hae_ne] with y hne hy_not
        refine (hzero_out _ fun hp_cl ↦ ?_).1
        have hle := hcl_sub hp_cl
        change f x ≤ y ∧ y ≤ g x at hle
        exact hy_not ⟨lt_of_le_of_ne hle.1 hne.1.symm, lt_of_le_of_ne hle.2 hne.2⟩
      let h_slice : ℝ → ℂ := fun y ↦
        Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y)
      have hcongr : ∫ y in Ioo (-M) M, h_slice y =
          ∫ y in Ioo (-M) M, (Ioo (f x) (g x)).indicator h_slice y :=
        integral_congr_ae (hae.mono fun y hy ↦ by
          by_cases h : y ∈ Ioo (f x) (g x)
          · rw [indicator_of_mem h]
          · rw [indicator_of_notMem h]; exact hy h)
      symm
      rw [hcongr, setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub]
    rw [setIntegral_congr_fun measurableSet_Ioo hext_slice]
    have hxy_cont : Continuous (fun z : ℝ × ℝ ↦
        Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk z.1 z.2)) := by
      have hv : Continuous (fun z : ℝ × ℝ ↦ Elasticity.planarRealVecMk z.1 z.2) := by
        have heq : (fun z : ℝ × ℝ ↦ Elasticity.planarRealVecMk z.1 z.2) =
            fun z : ℝ × ℝ ↦ z.1 • Elasticity.planarBasis 0 + z.2 • Elasticity.planarBasis 1 := by
          ext z i; fin_cases i <;> simp [Elasticity.planarBasis_apply]
        rw [heq]; fun_prop
      exact hd0_c.comp hv
    have hswap : (∫ x in Ioo 0 Λ, ∫ y in Ioo (-M) M,
        Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y)) =
        ∫ y in Ioo (-M) M, ∫ x in Ioo 0 Λ,
          Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y) := by
      refine integral_integral_swap ?_
      rw [Measure.prod_restrict]
      exact hxy_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) |>.mono_set
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [hswap]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hΛ.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_horiz_slice hF₀ x y)
      ((hd0_c.comp (continuous_planarSlice_horiz y)).intervalIntegrable _ _)]
    have hper := hF₀_per (Elasticity.planarRealVecMk 0 y)
    simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply,
      zero_add] at hper
    rw [hper, sub_self]
  rw [hint0_zero, hint1_zero, add_zero]

private lemma mem_frontier_layerStrip_profiles {f g : ℝ → ℝ} (hfg : ∀ x, f x < g x) (x : ℝ) :
    Elasticity.planarRealVecMk x (f x) ∈ frontier (layerStrip f g) ∧
    Elasticity.planarRealVecMk x (g x) ∈ frontier (layerStrip f g) := by
  have hnot : Elasticity.planarRealVecMk x (f x) ∉ interior (layerStrip f g) ∧
      Elasticity.planarRealVecMk x (g x) ∉ interior (layerStrip f g) :=
    ⟨fun h ↦ (by simp [mem_layerStrip_iff] :
      Elasticity.planarRealVecMk x (f x) ∉ layerStrip f g) (interior_subset h),
     fun h ↦ (by simp [mem_layerStrip_iff] :
      Elasticity.planarRealVecMk x (g x) ∉ layerStrip f g) (interior_subset h)⟩
  refine ⟨⟨Metric.mem_closure_iff.mpr fun r hr ↦ ?_, hnot.1⟩,
    ⟨Metric.mem_closure_iff.mpr fun r hr ↦ ?_, hnot.2⟩⟩
  · set t := min (r / 2) ((g x - f x) / 2)
    have ht : 0 < t := lt_min (half_pos hr) (half_pos (sub_pos.mpr (hfg x)))
    refine ⟨Elasticity.planarRealVecMk x (f x + t), (mem_layerStrip_iff f g _).mpr ?_, ?_⟩
    · simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
      exact ⟨by linarith, by linarith [min_le_right (r / 2) ((g x - f x) / 2)]⟩
    · rw [dist_eq_norm]
      have hdiff : Elasticity.planarRealVecMk x (f x) - Elasticity.planarRealVecMk x (f x + t) =
          Elasticity.planarRealVecMk 0 (-t) := by
        apply Elasticity.euclideanRealFinTwo_ext <;> simp
      rw [hdiff, ← Real.sqrt_sq (norm_nonneg _), Elasticity.norm_sq_planarRealVecMk,
        show (0 : ℝ) ^ 2 + (-t) ^ 2 = t ^ 2 by ring, Real.sqrt_sq ht.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
  · set t := min (r / 2) ((g x - f x) / 2)
    have ht : 0 < t := lt_min (half_pos hr) (half_pos (sub_pos.mpr (hfg x)))
    refine ⟨Elasticity.planarRealVecMk x (g x - t), (mem_layerStrip_iff f g _).mpr ?_, ?_⟩
    · simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
      exact ⟨by linarith [min_le_right (r / 2) ((g x - f x) / 2)], by linarith⟩
    · rw [dist_eq_norm]
      have hdiff : Elasticity.planarRealVecMk x (g x) - Elasticity.planarRealVecMk x (g x - t) =
          Elasticity.planarRealVecMk 0 t := by
        apply Elasticity.euclideanRealFinTwo_ext <;> simp
      rw [hdiff, ← Real.sqrt_sq (norm_nonneg _), Elasticity.norm_sq_planarRealVecMk,
        show (0 : ℝ) ^ 2 + t ^ 2 = t ^ 2 by ring, Real.sqrt_sq ht.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)

/-- Uniform boundary collar bound on `layerStrip f g`: any continuous `Λ`-periodic function on
`closure (layerStrip f g)` vanishing on `frontier (layerStrip f g)` is bounded by `ε` in a
uniform vertical collar neighborhood of `{y = f(x)} ∪ {y = g(x)}`. -/
theorem exists_layerPeriodic_collar_norm_lt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Λ : ℝ} (hf_per : f.Periodic Λ) (hg_per : g.Periodic Λ) (hΛ : 0 < Λ) (hfg : ∀ x, f x < g x)
    {w : EuclideanSpace ℝ (Fin 2) → ℂ} (hw_cont : ContinuousOn w (closure (layerStrip f g)))
    (hw_bdry : ∀ p ∈ frontier (layerStrip f g), w p = 0)
    (hw_per : ∀ p : EuclideanSpace ℝ (Fin 2),
      w (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = w p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ layerStrip f g,
      (p 1 ≤ f (p 0) + δ ∨ g (p 0) - δ ≤ p 1) → ‖w p‖ < ε := by
  have hw_int := periodic_planar_int_mul hw_per
  have hbdry_mem := mem_frontier_layerStrip_profiles hfg
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Icc 0 Λ ∧ f (p 0) ≤ p 1 ∧ p 1 ≤ g (p 0)}
  have hK_cl : K ⊆ closure (layerStrip f g) := fun p hp ↦ by
    rcases hp.2.1.eq_or_lt with hfeq | hflt
    · rw [← Elasticity.planarRealVecMk_eta p, ← hfeq]; exact (hbdry_mem (p 0)).1.1
    · rcases hp.2.2.eq_or_lt with hgeq | hglt
      · rw [← Elasticity.planarRealVecMk_eta p, hgeq]; exact (hbdry_mem (p 0)).2.1
      · exact subset_closure ((mem_layerStrip_iff f g p).mpr ⟨hflt, hglt⟩)
  have hK_closed : IsClosed K :=
    (isClosed_Icc.preimage (planarCoordCLM 0).continuous).inter
      ((isClosed_le (hf.comp (planarCoordCLM 0).continuous) (planarCoordCLM 1).continuous).inter
        (isClosed_le (planarCoordCLM 1).continuous (hg.comp (planarCoordCLM 0).continuous)))
  have hK_bdd : IsBounded K := by
    obtain ⟨Mf, hMf⟩ :=
      (isCompact_Icc (a := 0) (b := Λ)).exists_bound_of_continuousOn hf.continuousOn
    obtain ⟨Mg, hMg⟩ :=
      (isCompact_Icc (a := 0) (b := Λ)).exists_bound_of_continuousOn hg.continuousOn
    set B : ℝ := Λ + |Mf| + |Mg| + 1
    have hB : 0 ≤ B := by positivity
    refine isBounded_iff_forall_norm_le.mpr ⟨B, fun p hp ↦ ?_⟩
    have hfx : |f (p 0)| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf (p 0) hp.1
    have hgx : |g (p 0)| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg (p 0) hp.1
    have hp0 : |p 0| ≤ Λ := abs_le.mpr ⟨by linarith [hp.1.1], hp.1.2⟩
    have hp1 : |p 1| ≤ |Mf| + |Mg| := abs_le.mpr
      ⟨by linarith [(abs_le.mp (hfx.trans (le_abs_self Mf))).1, hp.2.1, abs_nonneg Mf,
          abs_nonneg Mg],
       by linarith [(abs_le.mp (hgx.trans (le_abs_self Mg))).2, hp.2.2, abs_nonneg Mf,
          abs_nonneg Mg]⟩
    rw [← Elasticity.planarRealVecMk_eta p]
    refine (sq_le_sq₀ (norm_nonneg _) hB).mp ?_
    rw [Elasticity.norm_sq_planarRealVecMk]
    nlinarith [sq_abs (p 0), sq_abs (p 1), abs_nonneg (p 0), abs_nonneg (p 1)]
  have huc :=
    (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd).uniformContinuousOn_of_continuous
      (hw_cont.mono hK_cl)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  refine ⟨δ / 2, half_pos hδ_pos, fun p hp hcol ↦ ?_⟩
  rw [mem_layerStrip_iff] at hp
  let k : ℤ := ⌊p 0 / Λ⌋
  let x₀ : ℝ := p 0 - (k : ℝ) * Λ
  have hx₀_Icc : x₀ ∈ Icc 0 Λ :=
    ⟨by have := (le_div_iff₀ hΛ).mp (Int.floor_le (p 0 / Λ)); dsimp [x₀]; linarith,
     by have := (div_lt_iff₀ hΛ).mp (Int.lt_floor_add_one (p 0 / Λ)); dsimp [x₀]; linarith⟩
  have hfx₀ : f x₀ = f (p 0) := by
    have := hf_per.int_mul k x₀; rw [sub_add_cancel] at this; exact this.symm
  have hgx₀ : g x₀ = g (p 0) := by
    have := hg_per.int_mul k x₀; rw [sub_add_cancel] at this; exact this.symm
  let q : EuclideanSpace ℝ (Fin 2) := Elasticity.planarRealVecMk x₀ (p 1)
  have hqK : q ∈ K := ⟨hx₀_Icc, by simp [q, hfx₀, hp.1.le], by simp [q, hgx₀, hp.2.le]⟩
  have hwq : w q = w p := by
    have := hw_int x₀ (p 1) k
    simp only [x₀, sub_add_cancel, Elasticity.planarRealVecMk_eta] at this
    exact this.symm
  rw [← hwq]
  rcases hcol with hbot | htop
  · let b : EuclideanSpace ℝ (Fin 2) := Elasticity.planarRealVecMk x₀ (f x₀)
    have hbK : b ∈ K := ⟨hx₀_Icc, by simp [b], by simp [b, (hfg x₀).le]⟩
    have hwb : w b = 0 := hw_bdry b (hbdry_mem x₀).1
    have hdist : dist q b < δ := by
      rw [dist_eq_norm]
      have hdiff : q - b = Elasticity.planarRealVecMk 0 (p 1 - f x₀) := by
        apply Elasticity.euclideanRealFinTwo_ext <;> simp [q, b]
      have hpos : 0 < p 1 - f x₀ := by rw [hfx₀]; linarith [hp.1]
      rw [hdiff, ← Real.sqrt_sq (norm_nonneg _), Elasticity.norm_sq_planarRealVecMk,
        show (0 : ℝ) ^ 2 + (p 1 - f x₀) ^ 2 = (p 1 - f x₀) ^ 2 by ring, Real.sqrt_sq hpos.le,
        hfx₀]
      linarith
    simpa [hwb, dist_zero_right] using hδ q hqK b hbK hdist
  · let b : EuclideanSpace ℝ (Fin 2) := Elasticity.planarRealVecMk x₀ (g x₀)
    have hbK : b ∈ K := ⟨hx₀_Icc, by simp [b, (hfg x₀).le], by simp [b]⟩
    have hwb : w b = 0 := hw_bdry b (hbdry_mem x₀).2
    have hdist : dist q b < δ := by
      rw [dist_eq_norm]
      have hdiff : q - b = Elasticity.planarRealVecMk 0 (p 1 - g x₀) := by
        apply Elasticity.euclideanRealFinTwo_ext <;> simp [q, b]
      have hpos : 0 < g x₀ - p 1 := by rw [hgx₀]; linarith [hp.2]
      rw [hdiff, ← Real.sqrt_sq (norm_nonneg _), Elasticity.norm_sq_planarRealVecMk,
        show (0 : ℝ) ^ 2 + (p 1 - g x₀) ^ 2 = (g x₀ - p 1) ^ 2 by ring, Real.sqrt_sq hpos.le,
        hgx₀]
      linarith
    simpa [hwb, dist_zero_right] using hδ q hqK b hbK hdist

/-! ### 2. Smooth Target-Value Cutoff Weight and Layer Truncation -/

/-- Smooth target-value cutoff weight `η_δ(t) = smoothTransition((t - δ²) / (3 δ²))`, vanishing
for `t ≤ δ²` and equal to `1` for `t ≥ 4 δ²`. -/
def layerAmplitudeWeight (δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - δ ^ 2) / (3 * δ ^ 2))

/-- Unapplied definitional equality for `layerAmplitudeWeight`. -/
theorem layerAmplitudeWeight_def (δ : ℝ) :
    layerAmplitudeWeight δ = fun t ↦ Real.smoothTransition ((t - δ ^ 2) / (3 * δ ^ 2)) := by
  rfl

@[simp, grind =]
theorem layerAmplitudeWeight_apply (δ t : ℝ) :
    layerAmplitudeWeight δ t = Real.smoothTransition ((t - δ ^ 2) / (3 * δ ^ 2)) := by
  rfl

/-- Nonnegativity of `layerAmplitudeWeight`. -/
theorem layerAmplitudeWeight_nonneg (δ t : ℝ) : 0 ≤ layerAmplitudeWeight δ t :=
  Real.smoothTransition.nonneg _

/-- Upper bound `layerAmplitudeWeight δ t ≤ 1`. -/
theorem layerAmplitudeWeight_le_one (δ t : ℝ) : layerAmplitudeWeight δ t ≤ 1 :=
  Real.smoothTransition.le_one _

/-- Vanishing of `layerAmplitudeWeight δ t` when `t ≤ δ²`. -/
theorem layerAmplitudeWeight_eq_zero {δ t : ℝ} (_hδ : 0 < δ) (ht : t ≤ δ ^ 2) :
    layerAmplitudeWeight δ t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity))

/-- Saturation `layerAmplitudeWeight δ t = 1` when `4 δ² ≤ t`. -/
theorem layerAmplitudeWeight_eq_one {δ t : ℝ} (hδ : 0 < δ) (ht : 4 * δ ^ 2 ≤ t) :
    layerAmplitudeWeight δ t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by positivity)]; linarith

/-- Smoothness (`C^∞`) of `layerAmplitudeWeight δ`. -/
theorem layerAmplitudeWeight_contDiff (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (layerAmplitudeWeight δ) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_id.sub contDiff_const).div_const (3 * δ ^ 2))

/-- Monotonicity of `n ↦ layerAmplitudeWeight (1 / (n + 1)) t` for `0 ≤ t`. -/
theorem layerAmplitudeWeight_mono_inv {t : ℝ} (ht : 0 ≤ t) :
    Monotone (fun n : ℕ ↦ layerAmplitudeWeight (1 / ((n : ℝ) + 1)) t) := by
  intro m n hmn
  refine Real.smoothTransition.monotone ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  have hsq : ((m : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hm_ne : (1 / ((m : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
  have hn_ne : (1 / ((n : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
  have h1 : (t - (1 / ((m : ℝ) + 1)) ^ 2) / (3 * (1 / ((m : ℝ) + 1)) ^ 2) =
      t * ((m : ℝ) + 1) ^ 2 / 3 - 1 / 3 := by field_simp [hm_ne]
  have h2 : (t - (1 / ((n : ℝ) + 1)) ^ 2) / (3 * (1 / ((n : ℝ) + 1)) ^ 2) =
      t * ((n : ℝ) + 1) ^ 2 / 3 - 1 / 3 := by field_simp [hn_ne]
  rw [h1, h2]
  nlinarith

/-- Pointwise convergence `layerAmplitudeWeight (1 / (n + 1)) t → 1` for `0 < t`. -/
theorem layerAmplitudeWeight_tendsto_one {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ layerAmplitudeWeight (1 / ((n : ℝ) + 1)) t) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / Real.sqrt t)
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hdiv : 2 / ((n : ℝ) + 1) < Real.sqrt t := by
    have h2 : 2 / Real.sqrt t < (n : ℝ) + 1 := hN.trans_le (by linarith)
    rw [div_lt_iff₀ hsqt] at h2
    exact (div_lt_iff₀ hn1).mpr (by linarith)
  have h4 : 4 * (1 / ((n : ℝ) + 1)) ^ 2 ≤ t := by
    have hsq : (2 / ((n : ℝ) + 1)) ^ 2 ≤ (Real.sqrt t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv.le 2
    rw [Real.sq_sqrt ht.le] at hsq
    calc 4 * (1 / ((n : ℝ) + 1)) ^ 2 = (2 / ((n : ℝ) + 1)) ^ 2 := by ring
      _ ≤ t := hsq
  exact (layerAmplitudeWeight_eq_one (by positivity) h4).symm

/-- Derivative formula for `layerAmplitudeWeight δ`. -/
theorem hasDerivAt_layerAmplitudeWeight (δ t : ℝ) :
    HasDerivAt (layerAmplitudeWeight δ)
      (deriv Real.smoothTransition ((t - δ ^ 2) / (3 * δ ^ 2)) * (3 * δ ^ 2)⁻¹) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s - δ ^ 2) / (3 * δ ^ 2)) (3 * δ ^ 2)⁻¹ t := by
    refine (((hasDerivAt_id t).sub_const (δ ^ 2)).div_const (3 * δ ^ 2)).congr_deriv ?_
    rw [one_div]
  exact hlin.smoothTransition

/-- Nonnegativity of `deriv (layerAmplitudeWeight δ) t`. -/
theorem deriv_layerAmplitudeWeight_nonneg (δ t : ℝ) :
    0 ≤ deriv (layerAmplitudeWeight δ) t := by
  rw [(hasDerivAt_layerAmplitudeWeight δ t).deriv]
  exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity)

/-- Vanishing of `deriv (layerAmplitudeWeight δ) t` when `t < δ²`. -/
theorem deriv_layerAmplitudeWeight_eq_zero_of_lt {δ t : ℝ} (hδ : 0 < δ) (ht : t < δ ^ 2) :
    deriv (layerAmplitudeWeight δ) t = 0 := by
  rw [(hasDerivAt_layerAmplitudeWeight δ t).deriv,
    Real.smoothTransition.deriv_of_nonpos
      (div_neg_of_neg_of_pos (sub_neg.mpr ht) (by positivity)).le,
    zero_mul]

/-- Vanishing of `deriv (layerAmplitudeWeight δ) t` when `4 δ² < t`. -/
theorem deriv_layerAmplitudeWeight_eq_zero_of_gt {δ t : ℝ} (hδ : 0 < δ) (ht : 4 * δ ^ 2 < t) :
    deriv (layerAmplitudeWeight δ) t = 0 := by
  rw [(hasDerivAt_layerAmplitudeWeight δ t).deriv]
  have h1 : 1 < (t - δ ^ 2) / (3 * δ ^ 2) := (one_lt_div (by positivity)).mpr (by linarith)
  rw [Real.smoothTransition.deriv_of_one_le h1.le, zero_mul]

/-- Target-value truncation `η_δ(|w|²) w` on `layerStrip f g`, extended by `0` outside
`layerStrip f g`. -/
def layerTargetCutoff (f g : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin 2) → ℂ) (δ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (layerStrip f g).indicator (fun q ↦ (layerAmplitudeWeight δ (‖w q‖ ^ 2) : ℂ) * w q) p

/-- Unapplied definitional equality for `layerTargetCutoff`. -/
theorem layerTargetCutoff_def (f g : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin 2) → ℂ) (δ : ℝ) :
    layerTargetCutoff f g w δ =
      (layerStrip f g).indicator (fun q ↦ (layerAmplitudeWeight δ (‖w q‖ ^ 2) : ℂ) * w q) := by
  rfl

@[simp]
theorem layerTargetCutoff_of_mem {f g : ℝ → ℝ} (w : EuclideanSpace ℝ (Fin 2) → ℂ) (δ : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ layerStrip f g) :
    layerTargetCutoff f g w δ p = (layerAmplitudeWeight δ (‖w p‖ ^ 2) : ℂ) * w p :=
  indicator_of_mem hp _

@[simp]
theorem layerTargetCutoff_of_notMem {f g : ℝ → ℝ} (w : EuclideanSpace ℝ (Fin 2) → ℂ) (δ : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ layerStrip f g) :
    layerTargetCutoff f g w δ p = 0 :=
  indicator_of_notMem hp _

/-- Horizontal `Λ`-periodicity of `layerTargetCutoff` for `Λ`-periodic profiles and fields. -/
theorem layerTargetCutoff_periodic {f g : ℝ → ℝ} {Λ : ℝ} (hf_per : f.Periodic Λ)
    (hg_per : g.Periodic Λ) {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hw_per : ∀ p : EuclideanSpace ℝ (Fin 2),
      w (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = w p)
    (δ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    layerTargetCutoff f g w δ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
      layerTargetCutoff f g w δ p := by
  have hmem : Elasticity.planarRealVecMk (p 0 + Λ) (p 1) ∈ layerStrip f g ↔ p ∈ layerStrip f g := by
    simp only [mem_layerStrip_iff, Elasticity.planarRealVecMk_zero_apply,
      Elasticity.planarRealVecMk_one_apply, hf_per (p 0), hg_per (p 0)]
  by_cases hp : p ∈ layerStrip f g
  · rw [layerTargetCutoff_of_mem _ _ (hmem.mpr hp), layerTargetCutoff_of_mem _ _ hp, hw_per p]
  · rw [layerTargetCutoff_of_notMem _ _ (mt hmem.mp hp), layerTargetCutoff_of_notMem _ _ hp]

private lemma uniformContinuous_of_periodic {f : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ) (hf : Continuous f)
    (hf_per : f.Periodic Λ) : UniformContinuous f := by
  have huc := isCompact_Icc (a := -Λ) (b := 2 * Λ) |>.uniformContinuousOn_of_continuous
    hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  refine ⟨min δ Λ, lt_min hδ_pos hΛ, fun x y hxy ↦ ?_⟩
  let k : ℤ := ⌊x / Λ⌋
  let x₀ : ℝ := x - (k : ℝ) * Λ
  let y₀ : ℝ := y - (k : ℝ) * Λ
  have hx₀_ge : 0 ≤ x₀ := by
    have := (le_div_iff₀ hΛ).mp (Int.floor_le (x / Λ)); dsimp [x₀]; linarith
  have hx₀_lt : x₀ < Λ := by
    have := (div_lt_iff₀ hΛ).mp (Int.lt_floor_add_one (x / Λ)); dsimp [x₀]; linarith
  have hxy_d : |x₀ - y₀| < min δ Λ := by
    have heq : x₀ - y₀ = x - y := by dsimp [x₀, y₀]; ring
    simpa [Real.dist_eq, heq] using hxy
  have hx₀_Icc : x₀ ∈ Icc (-Λ) (2 * Λ) := ⟨by linarith, by linarith⟩
  have hy₀_Icc : y₀ ∈ Icc (-Λ) (2 * Λ) := by
    have h1 := (abs_lt.mp (hxy_d.trans_le (min_le_right δ Λ))).1
    have h2 := (abs_lt.mp (hxy_d.trans_le (min_le_right δ Λ))).2
    exact ⟨by linarith, by linarith⟩
  have hfx : f x₀ = f x := by
    have := hf_per.int_mul k x₀; rw [sub_add_cancel] at this; exact this.symm
  have hfy : f y₀ = f y := by
    have := hf_per.int_mul k y₀; rw [sub_add_cancel] at this; exact this.symm
  rw [← hfx, ← hfy]
  exact hδ x₀ hx₀_Icc y₀ hy₀_Icc (hxy_d.trans_le (min_le_left δ Λ))

/-- Collar vanishing of `layerTargetCutoff`: for every `δ > 0`, `layerTargetCutoff f g w δ`
vanishes identically in a uniform collar neighborhood of `∂(layerStrip f g)`. -/
theorem layerTargetCutoff_collar_eq_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Λ : ℝ} (hf_per : f.Periodic Λ) (hg_per : g.Periodic Λ) (hΛ : 0 < Λ) (hfg : ∀ x, f x < g x)
    {w : EuclideanSpace ℝ (Fin 2) → ℂ} (hw_cont : ContinuousOn w (closure (layerStrip f g)))
    (hw_bdry : ∀ p ∈ frontier (layerStrip f g), w p = 0)
    (hw_per : ∀ p : EuclideanSpace ℝ (Fin 2),
      w (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = w p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ > 0, ∀ p : EuclideanSpace ℝ (Fin 2),
      (p 1 ≤ f (p 0) + δ₀ ∨ g (p 0) - δ₀ ≤ p 1) → layerTargetCutoff f g w δ p = 0 := by
  obtain ⟨δ₀, hδ₀_pos, hcol⟩ :=
    exists_layerPeriodic_collar_norm_lt hf hg hf_per hg_per hΛ hfg hw_cont hw_bdry hw_per hδ
  refine ⟨δ₀, hδ₀_pos, fun p hp ↦ ?_⟩
  by_cases hs : p ∈ layerStrip f g
  · have hlt := hcol p hs hp
    have hsq : ‖w p‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
    rw [layerTargetCutoff_of_mem _ _ hs, layerAmplitudeWeight_eq_zero hδ hsq,
      Complex.ofReal_zero, zero_mul]
  · exact layerTargetCutoff_of_notMem _ _ hs

/-- Global `C²` regularity of `layerTargetCutoff` when `w` is `C²` on `layerStrip f g`, continuous
up to `closure (layerStrip f g)`, periodic, and zero on `frontier (layerStrip f g)`. -/
theorem layerTargetCutoff_contDiff {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Λ : ℝ} (hf_per : f.Periodic Λ) (hg_per : g.Periodic Λ) (hΛ : 0 < Λ) (hfg : ∀ x, f x < g x)
    {w : EuclideanSpace ℝ (Fin 2) → ℂ} (hw_c2 : ContDiffOn ℝ 2 w (layerStrip f g))
    (hw_cont : ContinuousOn w (closure (layerStrip f g)))
    (hw_bdry : ∀ p ∈ frontier (layerStrip f g), w p = 0)
    (hw_per : ∀ p : EuclideanSpace ℝ (Fin 2),
      w (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = w p)
    {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 2 (layerTargetCutoff f g w δ) := by
  obtain ⟨δ₀, hδ₀_pos, hcol⟩ :=
    layerTargetCutoff_collar_eq_zero hf hg hf_per hg_per hΛ hfg hw_cont hw_bdry hw_per hδ
  have hprod_c2 : ContDiffOn ℝ 2
      (fun p ↦ (layerAmplitudeWeight δ (‖w p‖ ^ 2) : ℂ) * w p) (layerStrip f g) := by
    have hnsq : ContDiffOn ℝ 2 (fun p ↦ (w p).re ^ 2 + (w p).im ^ 2) (layerStrip f g) :=
      ((Complex.reCLM.contDiff.comp_contDiffOn hw_c2).pow 2).add
        ((Complex.imCLM.contDiff.comp_contDiffOn hw_c2).pow 2)
    have hnsq' : ContDiffOn ℝ 2 (fun p ↦ ‖w p‖ ^ 2) (layerStrip f g) := by
      convert hnsq using 1; ext p; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have heta : ContDiffOn ℝ 2 (fun p ↦ layerAmplitudeWeight δ (‖w p‖ ^ 2)) (layerStrip f g) :=
      ((layerAmplitudeWeight_contDiff δ).of_le (by simp)).comp_contDiffOn hnsq'
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn heta).mul hw_c2
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ layerStrip f g
  · have hev : layerTargetCutoff f g w δ =ᶠ[𝓝 p]
        fun q ↦ (layerAmplitudeWeight δ (‖w q‖ ^ 2) : ℂ) * w q :=
      Filter.eventually_of_mem ((isOpen_layerStrip hf hg).mem_nhds hp) fun q hq ↦
        layerTargetCutoff_of_mem _ _ hq
    exact (hprod_c2.contDiffAt ((isOpen_layerStrip hf hg).mem_nhds hp)).congr_of_eventuallyEq hev
  · let U_out : Set (EuclideanSpace ℝ (Fin 2)) :=
      {q | q 1 < f (q 0) + δ₀ ∨ g (q 0) - δ₀ < q 1}
    have hU_open : IsOpen U_out :=
      (isOpen_lt (planarCoordCLM 1).continuous
        ((hf.comp (planarCoordCLM 0).continuous).add continuous_const)).union
        (isOpen_lt ((hg.comp (planarCoordCLM 0).continuous).sub continuous_const)
          (planarCoordCLM 1).continuous)
    have hpU : p ∈ U_out := by
      simp only [mem_layerStrip_iff, not_and, not_lt] at hp
      by_cases h1 : p 1 ≤ f (p 0)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith [hp (lt_of_not_ge h1)])
    have hev : layerTargetCutoff f g w δ =ᶠ[𝓝 p] 0 :=
      Filter.eventually_of_mem (hU_open.mem_nhds hpU) fun q hq ↦
        hcol q (hq.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le))
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-! ### 3. Mollification Membership in `LayerPeriodicH10` and Cell Positivity -/

private lemma mollify_layerTargetCutoff_smoothCutoff {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) {Λ : ℝ} (hf_per : f.Periodic Λ) (hg_per : g.Periodic Λ)
    (hΛ : 0 < Λ) (hfg : ∀ x, f x < g x) {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hw_cont : ContinuousOn w (closure (layerStrip f g)))
    (hw_bdry : ∀ p ∈ frontier (layerStrip f g), w p = 0)
    (hw_per : ∀ p : EuclideanSpace ℝ (Fin 2),
      w (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = w p)
    {δ : ℝ} (hδ : 0 < δ) (hu_cont : Continuous (layerTargetCutoff f g w δ)) :
    ∃ r₀ > 0, ∀ ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)), ρ.rOut ≤ r₀ →
      IsLayerPeriodicSmoothCutoff f g Λ
        (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] layerTargetCutoff f g w δ) := by
  obtain ⟨δ₀, hδ₀_pos, hcol⟩ :=
    layerTargetCutoff_collar_eq_zero hf hg hf_per hg_per hΛ hfg hw_cont hw_bdry hw_per hδ
  have huc_f := uniformContinuous_of_periodic hΛ hf hf_per
  have huc_g := uniformContinuous_of_periodic hΛ hg hg_per
  rw [Metric.uniformContinuous_iff] at huc_f huc_g
  obtain ⟨rf, hrf_pos, hrf⟩ := huc_f (δ₀ / 4) (by positivity)
  obtain ⟨rg, hrg_pos, hrg⟩ := huc_g (δ₀ / 4) (by positivity)
  refine ⟨min (min rf rg) (δ₀ / 4), lt_min (lt_min hrf_pos hrg_pos) (by positivity),
    fun ρ hρ ↦ ?_⟩
  rw [isLayerPeriodicSmoothCutoff_iff]
  refine ⟨ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    ρ.contDiff_normed hu_cont.locallyIntegrable, fun p ↦ ?_, ⟨δ₀ / 4, by positivity, fun p hp ↦ ?_⟩⟩
  · simp only [convolution_def]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hdiff : Elasticity.planarRealVecMk (p 0 + Λ) (p 1) - y =
        Elasticity.planarRealVecMk ((p - y) 0 + Λ) ((p - y) 1) := by
      apply Elasticity.euclideanRealFinTwo_ext <;> simp; ring
    rw [hdiff, layerTargetCutoff_periodic hf_per hg_per hw_per δ (p - y)]
  · have hzero : ∀ q ∈ Metric.ball p ρ.rOut,
        layerTargetCutoff f g w δ q = layerTargetCutoff f g w δ p := fun q hq ↦ by
      have hqp_norm : ‖q - p‖ < ρ.rOut := by simpa [dist_eq_norm] using hq
      have h0_lt : |q 0 - p 0| < min rf rg := by
        have h1 : |q 0 - p 0| ≤ ‖q - p‖ := by simpa using PiLp.norm_apply_le (q - p) 0
        exact h1.trans_lt (hqp_norm.trans_le (hρ.trans (min_le_left _ _)))
      have h1_lt : |q 1 - p 1| < δ₀ / 4 := by
        have h1 : |q 1 - p 1| ≤ ‖q - p‖ := by simpa using PiLp.norm_apply_le (q - p) 1
        exact h1.trans_lt (hqp_norm.trans_le (hρ.trans (min_le_right _ _)))
      have hfq : |f (q 0) - f (p 0)| < δ₀ / 4 := by
        rw [← Real.dist_eq]; exact hrf (h0_lt.trans_le (min_le_left _ _))
      have hgq : |g (q 0) - g (p 0)| < δ₀ / 4 := by
        rw [← Real.dist_eq]; exact hrg (h0_lt.trans_le (min_le_right _ _))
      have hp0 : layerTargetCutoff f g w δ p = 0 := hcol p (hp.elim
        (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith)))
      rw [hp0]
      rcases hp with hbot | htop
      · refine hcol q (Or.inl ?_); linarith [(abs_lt.mp hfq).1, (abs_lt.mp h1_lt).2]
      · refine hcol q (Or.inr ?_); linarith [(abs_lt.mp hgq).2, (abs_lt.mp h1_lt).1]
    rw [ρ.normed_convolution_eq_right hzero]
    exact hcol p (hp.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith)))

/-- Every target-value cutoff `layerTargetCutoff f g w δ` belongs to `LayerPeriodicH10` via its
`C¹` restriction `ofContDiffLayerCell`. -/
theorem ofContDiffLayerCell_layerTargetCutoff_mem {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) {Λ : ℝ} (hf_per : f.Periodic Λ) (hg_per : g.Periodic Λ)
    (hΛ : 0 < Λ) (hfg : ∀ x, f x < g x) {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hw_c2 : ContDiffOn ℝ 2 w (layerStrip f g))
    (hw_cont : ContinuousOn w (closure (layerStrip f g)))
    (hw_bdry : ∀ p ∈ frontier (layerStrip f g), w p = 0)
    (hw_per : ∀ p : EuclideanSpace ℝ (Fin 2),
      w (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = w p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ h1 : ContDiff ℝ 1 (layerTargetCutoff f g w δ),
      ofContDiffLayerCell hf hg Λ h1 ∈ layerPeriodicH10Submodule hf hg Λ := by
  have hu_c2 :=
    layerTargetCutoff_contDiff hf hg hf_per hg_per hΛ hfg hw_c2 hw_cont hw_bdry hw_per hδ
  have hu_c1 : ContDiff ℝ 1 (layerTargetCutoff f g w δ) := hu_c2.of_le one_le_two
  refine ⟨hu_c1, ?_⟩
  obtain ⟨r₀, hr₀_pos, hmoll⟩ := mollify_layerTargetCutoff_smoothCutoff hf hg hf_per hg_per hΛ hfg
    hw_cont hw_bdry hw_per hδ hu_c1.continuous
  let u := layerTargetCutoff f g w δ
  have hu_weak : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) u
      (fderiv ℝ u) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hu_c1.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ hu_c1.differentiable one_ne_zero x)
  have hcell_bdd := isBounded_layerCell hf hg Λ
  obtain ⟨R, hR_pos, hR_ball⟩ := hcell_bdd.subset_ball_lt 0 0
  have hK_cpt : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + 1)) :=
    isCompact_closedBall 0 (R + 1)
  have huc_u := hK_cpt.uniformContinuousOn_of_continuous hu_c1.continuous.continuousOn
  have huc_du := hK_cpt.uniformContinuousOn_of_continuous
    (hu_c1.continuous_fderiv one_ne_zero).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_u huc_du
  have hlim : Tendsto
      (fun n : ℕ ↦
        let rn := min (r₀ / 2) (1 / ((n : ℝ) + 2))
        let ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
          ⟨rn / 2, rn, by positivity, half_lt_self (by positivity)⟩
        (ofLayerPeriodicSmoothCutoff hf hg Λ (hmoll ρ (min_le_left _ _ |>.trans (by linarith))) :
          MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ)))
      atTop (𝓝 (ofContDiffLayerCell hf hg Λ hu_c1)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set C_vol : ℝ := volume.real (layerCell f g Λ) + 1
    have hC_vol : 0 < C_vol := by positivity
    set ε' : ℝ := ε / (2 * Real.sqrt (3 * C_vol))
    have hε' : 0 < ε' := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc_u ε' hε'
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := huc_du ε' hε'
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min 1 (min δ₁ δ₂))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    set rn : ℝ := min (r₀ / 2) (1 / ((n : ℝ) + 2))
    have hrn_pos : 0 < rn := lt_min (half_pos hr₀_pos) (by positivity)
    let ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
      ⟨rn / 2, rn, half_pos hrn_pos, half_lt_self hrn_pos⟩
    have hrn_lt : rn < min 1 (min δ₁ δ₂) := by
      have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : 1 / ((n : ℝ) + 2) < min 1 (min δ₁ δ₂) := by
        have hm : 0 < min 1 (min δ₁ δ₂) := lt_min one_pos (lt_min hδ₁_pos hδ₂_pos)
        have hgt : 1 / min 1 (min δ₁ δ₂) < (n : ℝ) + 2 := hN.trans_le (by linarith)
        rw [div_lt_iff₀ hm] at hgt
        exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
      exact (min_le_right _ _).trans_lt h1
    have hrn_le1 : rn ≤ 1 := hrn_lt.le.trans (min_le_left _ _)
    have hrn_le_δ1 : rn ≤ δ₁ := hrn_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrn_le_δ2 : rn ≤ δ₂ := hrn_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    let φn := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
    have hφn_cut : IsLayerPeriodicSmoothCutoff f g Λ φn :=
      hmoll ρ (min_le_left _ _ |>.trans (by linarith))
    have hφn_c1 : ContDiff ℝ 1 φn := (isLayerPeriodicSmoothCutoff_iff.mp hφn_cut).1.of_le (by simp)
    have hfd_φn : ∀ x : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ φn x =
          (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ u) x :=
      fun x ↦ by
        have hflip : φn = u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ.normed volume := by
          dsimp only [φn]; rw [convolution_flip]
        have hfd := hu_weak.fderiv_convolution_right hu_c1.continuous.locallyIntegrable
          (hu_c1.continuous_fderiv one_ne_zero).locallyIntegrable (ρ.normed volume)
          ρ.contDiff_normed ρ.hasCompactSupport_normed x fun _ _ ↦ trivial
        rw [hflip, hfd, convolution_flip]
    have hdiff_pt : ∀ p ∈ layerCell f g Λ,
        ‖φn p - u p‖ ≤ ε' ∧ ‖fderiv ℝ φn p - fderiv ℝ u p‖ ≤ ε' := fun p hp ↦ by
      have hpR : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + 1) := by
        have := hR_ball hp; rw [Metric.mem_ball, dist_zero_right] at this
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hball_in : ∀ q ∈ Metric.ball p ρ.rOut,
          q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + 1) := fun q hq ↦ by
        rw [Metric.mem_ball] at hq
        rw [Metric.mem_closedBall, dist_zero_right]
        have hp_n : ‖p‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR_ball hp
        exact le_of_lt <| calc ‖q‖ = ‖(q - p) + p‖ := by rw [sub_add_cancel]
          _ ≤ ‖q - p‖ + ‖p‖ := norm_add_le (q - p) p
          _ = dist q p + ‖p‖ := by rw [dist_eq_norm]
          _ < ρ.rOut + R := by linarith
          _ ≤ 1 + R := by linarith [show ρ.rOut = rn from rfl]
          _ = R + 1 := by ring
      have hd1 : dist (φn p) (u p) ≤ ε' :=
        ρ.dist_normed_convolution_le hu_c1.continuous.aestronglyMeasurable
          fun q hq ↦ (hδ₁ q (hball_in q hq) p hpR
            ((Metric.mem_ball.mp hq).trans_le hrn_le_δ1)).le
      have hd2 : dist (fderiv ℝ φn p) (fderiv ℝ u p) ≤ ε' := by
        rw [hfd_φn p]
        exact ρ.dist_normed_convolution_le
          (hu_c1.continuous_fderiv one_ne_zero).aestronglyMeasurable
          fun q hq ↦ (hδ₂ q (hball_in q hq) p hpR
            ((Metric.mem_ball.mp hq).trans_le hrn_le_δ2)).le
      exact ⟨by simpa [dist_eq_norm] using hd1, by simpa [dist_eq_norm] using hd2⟩
    have hgrad_le : ∀ p ∈ layerCell f g Λ,
        ‖∇ (fun q ↦ (φn q - u q).re) p‖ ^ 2 ≤ ε' ^ 2 ∧
        ‖∇ (fun q ↦ (φn q - u q).im) p‖ ^ 2 ≤ ε' ^ 2 := fun p hp ↦ by
      have hd_sub := (hdiff_pt p hp).2
      have hd_re : fderiv ℝ (fun q ↦ (φn q - u q).re) p =
          Complex.reCLM.comp (fderiv ℝ (φn - u) p) :=
        (Complex.reCLM.hasFDerivAt.comp p
          ((hφn_c1.sub hu_c1).differentiable one_ne_zero p).hasFDerivAt).fderiv
      have hd_im : fderiv ℝ (fun q ↦ (φn q - u q).im) p =
          Complex.imCLM.comp (fderiv ℝ (φn - u) p) :=
        (Complex.imCLM.hasFDerivAt.comp p
          ((hφn_c1.sub hu_c1).differentiable one_ne_zero p).hasFDerivAt).fderiv
      have hfd_sub : fderiv ℝ (φn - u) p = fderiv ℝ φn p - fderiv ℝ u p :=
        fderiv_sub (hφn_c1.differentiable one_ne_zero p) (hu_c1.differentiable one_ne_zero p)
      have hn_re : ‖∇ (fun q ↦ (φn q - u q).re) p‖ ≤ ε' := by
        rw [gradient, LinearIsometryEquiv.norm_map, hd_re, hfd_sub]
        calc ‖Complex.reCLM.comp (fderiv ℝ φn p - fderiv ℝ u p)‖
            ≤ ‖Complex.reCLM‖ * ‖fderiv ℝ φn p - fderiv ℝ u p‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * ε' := mul_le_mul Complex.reCLM_norm.le hd_sub (norm_nonneg _) zero_le_one
          _ = ε' := one_mul ε'
      have hn_im : ‖∇ (fun q ↦ (φn q - u q).im) p‖ ≤ ε' := by
        rw [gradient, LinearIsometryEquiv.norm_map, hd_im, hfd_sub]
        calc ‖Complex.imCLM.comp (fderiv ℝ φn p - fderiv ℝ u p)‖
            ≤ ‖Complex.imCLM‖ * ‖fderiv ℝ φn p - fderiv ℝ u p‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * ε' := mul_le_mul Complex.imCLM_norm.le hd_sub (norm_nonneg _) zero_le_one
          _ = ε' := one_mul ε'
      exact ⟨pow_le_pow_left₀ (norm_nonneg _) hn_re 2, pow_le_pow_left₀ (norm_nonneg _) hn_im 2⟩
    have hnorm_sq : ‖(ofLayerPeriodicSmoothCutoff hf hg Λ hφn_cut :
          MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ)) -
        ofContDiffLayerCell hf hg Λ hu_c1‖ ^ 2 ≤ 3 * C_vol * ε' ^ 2 := by
      rw [coe_ofLayerPeriodicSmoothCutoff, ← ofContDiffLayerCell_sub,
        norm_sq_ofContDiffLayerCell_eq hf hg Λ (hφn_c1.sub hu_c1)]
      have hfin : volume (layerCell f g Λ) < ⊤ := hcell_bdd.measure_lt_top
      have hc_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ε' ^ 2)
          (layerCell f g Λ) volume := integrableOn_const (hs := hfin.ne)
      have hb_c := hcell_bdd.isCompact_closure
      have hi0 : IntegrableOn (fun p ↦ ‖(φn - u) p‖ ^ 2) (layerCell f g Λ) volume :=
        ((hφn_c1.sub hu_c1).continuous.norm.pow 2).continuousOn.integrableOn_compact hb_c
          |>.mono_set subset_closure
      have hi1 : IntegrableOn (fun p ↦ ‖∇ (fun q ↦ (φn q - u q).re) p‖ ^ 2)
          (layerCell f g Λ) volume :=
        (((Complex.reCLM.contDiff.comp (hφn_c1.sub hu_c1)).continuous_gradient
          one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact hb_c |>.mono_set
          subset_closure
      have hi2 : IntegrableOn (fun p ↦ ‖∇ (fun q ↦ (φn q - u q).im) p‖ ^ 2)
          (layerCell f g Λ) volume :=
        (((Complex.imCLM.contDiff.comp (hφn_c1.sub hu_c1)).continuous_gradient
          one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact hb_c |>.mono_set
          subset_closure
      have hm_c := (isOpen_layerCell hf hg Λ).measurableSet
      have h0 : ∫ p in layerCell f g Λ, ‖(φn - u) p‖ ^ 2 ≤ C_vol * ε' ^ 2 := by
        have hle := setIntegral_mono_on hi0 hc_int hm_c fun p hp ↦
          pow_le_pow_left₀ (norm_nonneg _) (hdiff_pt p hp).1 2
        rw [setIntegral_const, smul_eq_mul] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      have h1 : ∫ p in layerCell f g Λ, ‖∇ (fun q ↦ (φn q - u q).re) p‖ ^ 2 ≤ C_vol * ε' ^ 2 := by
        have hle := setIntegral_mono_on hi1 hc_int hm_c fun p hp ↦ (hgrad_le p hp).1
        rw [setIntegral_const, smul_eq_mul] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      have h2 : ∫ p in layerCell f g Λ, ‖∇ (fun q ↦ (φn q - u q).im) p‖ ^ 2 ≤ C_vol * ε' ^ 2 := by
        have hle := setIntegral_mono_on hi2 hc_int hm_c fun p hp ↦ (hgrad_le p hp).2
        rw [setIntegral_const, smul_eq_mul] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      dsimp only [u] at h0 h1 h2
      simp only [Pi.sub_apply] at h0 h1 h2
      linarith
    have hsqrt : Real.sqrt (3 * C_vol * ε' ^ 2) = ε / 2 := by
      have hpos : 0 < Real.sqrt (3 * C_vol) := Real.sqrt_pos.mpr (by positivity)
      rw [mul_comm (3 * C_vol) (ε' ^ 2), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε'.le]
      simp only [ε']; field_simp [hpos.ne']
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt hnorm_sq).trans_lt (by rw [hsqrt]; linarith)
  exact (isClosed_layerPeriodicH10Submodule hf hg Λ).mem_of_tendsto hlim
    (Eventually.of_forall fun n ↦ (ofLayerPeriodicSmoothCutoff hf hg Λ _).property)

/-- Every continuous `Λ`-periodic function on `layerStrip f g` that is nonzero somewhere in
`layerStrip f g` is nonzero at some point of the single-period cell `layerCell f g Λ`. -/
theorem exists_mem_layerCell_ne_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Λ : ℝ} (hΛ : 0 < Λ) (hf_per : f.Periodic Λ) (hg_per : g.Periodic Λ)
    {w : EuclideanSpace ℝ (Fin 2) → ℂ} (hw_cont : ContinuousOn w (layerStrip f g))
    (hw_per : ∀ p : EuclideanSpace ℝ (Fin 2),
      w (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = w p)
    (hne : ∃ p ∈ layerStrip f g, w p ≠ 0) :
    ∃ p₀ ∈ layerCell f g Λ, w p₀ ≠ 0 := by
  have hw_int := periodic_planar_int_mul hw_per
  obtain ⟨p₁, hp₁_strip, hp₁_ne⟩ := hne
  let k : ℤ := ⌊p₁ 0 / Λ⌋
  let x₀ : ℝ := p₁ 0 - (k : ℝ) * Λ
  have hx₀_ge : 0 ≤ x₀ := by
    have := (le_div_iff₀ hΛ).mp (Int.floor_le (p₁ 0 / Λ)); dsimp [x₀]; linarith
  have hx₀_lt : x₀ < Λ := by
    have := (div_lt_iff₀ hΛ).mp (Int.lt_floor_add_one (p₁ 0 / Λ)); dsimp [x₀]; linarith
  let q : EuclideanSpace ℝ (Fin 2) := Elasticity.planarRealVecMk x₀ (p₁ 1)
  have hfx₀ : f x₀ = f (p₁ 0) := by
    have := hf_per.int_mul k x₀; rw [sub_add_cancel] at this; exact this.symm
  have hgx₀ : g x₀ = g (p₁ 0) := by
    have := hg_per.int_mul k x₀; rw [sub_add_cancel] at this; exact this.symm
  have hq_strip : q ∈ layerStrip f g := by
    rw [mem_layerStrip_iff] at hp₁_strip ⊢
    simp only [q, Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply,
      hfx₀, hgx₀]
    exact hp₁_strip
  have hwq : w q = w p₁ := by
    have := hw_int x₀ (p₁ 1) k
    simp only [x₀, sub_add_cancel, Elasticity.planarRealVecMk_eta] at this
    exact this.symm
  have hw_open : IsOpen {p ∈ layerStrip f g | w p ≠ 0} := by
    rw [isOpen_iff_mem_nhds]
    rintro r ⟨hr_st, hr_ne⟩
    have hc : ContinuousAt w r := hw_cont.continuousAt ((isOpen_layerStrip hf hg).mem_nhds hr_st)
    exact (Filter.inter_mem ((isOpen_layerStrip hf hg).mem_nhds hr_st)
      (hc.preimage_mem_nhds (isOpen_ne.mem_nhds hr_ne)))
  obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hw_open q ⟨hq_strip, by rw [hwq]; exact hp₁_ne⟩
  set δ := min (r / 2) ((Λ - x₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hx₀_lt))
  let p₀ := Elasticity.planarRealVecMk (x₀ + δ) (p₁ 1)
  have hp₀_ball : p₀ ∈ Metric.ball q r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : p₀ - q = Elasticity.planarRealVecMk δ 0 := by
      apply Elasticity.euclideanRealFinTwo_ext <;> simp [p₀, q]
    rw [hdiff, ← Real.sqrt_sq (norm_nonneg _), Elasticity.norm_sq_planarRealVecMk,
      show δ ^ 2 + (0 : ℝ) ^ 2 = δ ^ 2 by ring, Real.sqrt_sq hδ_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  obtain ⟨hp₀_strip, hp₀_ne⟩ := hr hp₀_ball
  rw [mem_layerStrip_iff] at hp₀_strip
  refine ⟨p₀, (mem_layerCell_iff f g Λ p₀).mpr ⟨?_, ?_, hp₀_strip.1, hp₀_strip.2⟩, hp₀_ne⟩
  · simp only [p₀, Elasticity.planarRealVecMk_zero_apply]; linarith
  · simp only [p₀, Elasticity.planarRealVecMk_zero_apply]
    linarith [min_le_right (r / 2) ((Λ - x₀) / 2)]

/-- Strict positivity of `∫ p in layerCell f g Λ, ‖w p‖²` whenever `w` is continuous on
`layerCell f g Λ` and nonzero at some point of `layerCell f g Λ`. -/
theorem setIntegral_layerCell_norm_sq_pos_of_ne_zero {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (Λ : ℝ) {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hw_cont : ContinuousOn w (layerCell f g Λ))
    (hInt : IntegrableOn (fun p ↦ ‖w p‖ ^ 2) (layerCell f g Λ) volume)
    (hne : ∃ p₀ ∈ layerCell f g Λ, w p₀ ≠ 0) :
    0 < ∫ p in layerCell f g Λ, ‖w p‖ ^ 2 := by
  obtain ⟨p₀, hp₀_cell, hp₀_ne⟩ := hne
  have hcw : ContinuousAt w p₀ :=
    hw_cont.continuousAt ((isOpen_layerCell hf hg Λ).mem_nhds hp₀_cell)
  have hpos_p : 0 < ‖w p₀‖ ^ 2 / 2 := by positivity
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_layerCell hf hg Λ) p₀ hp₀_cell
  obtain ⟨s, hs_pos, hs⟩ := Metric.continuousAt_iff.mp hcw (‖w p₀‖ / 2) (by positivity)
  set ρ := min r s
  have hρ_pos : 0 < ρ := lt_min hr_pos hs_pos
  have hball_sub : Metric.ball p₀ ρ ⊆ layerCell f g Λ :=
    (Metric.ball_subset_ball (min_le_left r s)).trans hr_sub
  have hball_val : ∀ p ∈ Metric.ball p₀ ρ, (‖w p₀‖ / 2) ^ 2 ≤ ‖w p‖ ^ 2 := fun p hp ↦ by
    have hd : dist (w p) (w p₀) < ‖w p₀‖ / 2 := hs ((min_le_right r s).trans_lt' hp)
    have hnorm_ge : ‖w p₀‖ / 2 ≤ ‖w p‖ := by
      have h1 := norm_sub_norm_le (w p₀) (w p)
      rw [← dist_eq_norm, dist_comm] at h1
      linarith
    exact pow_le_pow_left₀ (by positivity) hnorm_ge 2
  have hmeas_ball : volume (Metric.ball p₀ ρ) ≠ 0 :=
    (Metric.measure_ball_pos volume p₀ hρ_pos).ne'
  have hfin_ball : volume (Metric.ball p₀ ρ) < ⊤ := measure_ball_lt_top
  have hball_pos : 0 < ∫ p in Metric.ball p₀ ρ, (‖w p₀‖ / 2) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos hmeas_ball hfin_ball.ne) (by positivity)
  have hle_ball : ∫ p in Metric.ball p₀ ρ, (‖w p₀‖ / 2) ^ 2 ≤
      ∫ p in Metric.ball p₀ ρ, ‖w p‖ ^ 2 :=
    setIntegral_mono_on (integrableOn_const (hs := hfin_ball.ne)) (hInt.mono_set hball_sub)
      measurableSet_ball hball_val
  have hle_cell : ∫ p in Metric.ball p₀ ρ, ‖w p‖ ^ 2 ≤ ∫ p in layerCell f g Λ, ‖w p‖ ^ 2 :=
    setIntegral_mono_set hInt (Eventually.of_forall fun _ ↦ sq_nonneg _) hball_sub.eventuallySubset
  linarith

end PeriodicGrating

end
