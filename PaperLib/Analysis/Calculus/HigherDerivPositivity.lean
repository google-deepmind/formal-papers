/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Higher-Derivative Positivity and 1D Parametric Interval Leibniz Theory

One-dimensional higher-derivative analytic infrastructure built on
`TauCeti.Analysis.Calculus.ParametricIntegral`, proved under standard Lean axioms:

1. **1D iterated Leibniz differentiation under parametric interval integrals**: bridges `TauCeti`
   parametric integral differentiation (`contDiffOn_integral_of_continuous_jets`,
   `iteratedFDeriv_integral_of_continuous_jets`, `contDiff_intervalIntegral`,
   `iteratedFDeriv_intervalIntegral`, `hasDerivAt_intervalIntegral_of_contDiffOn`) to 1D
   `iteratedDeriv`, with specializations to `t ↦ ∫ x in a..b, G x ^ t` and `w x * G x ^ t`.
2. **Third- and fourth-derivative concavity positivity and unimodality**: under `f a = f b = 0`,
   `0 < f' a`, and either `f''' < 0` on `(a, b)` or `0 ≤ f'' a` with `f'''' < 0` on `(a, b)`, `f'`
   (resp. `f''`) is strictly concave on `[a, b]`, `f'` vanishes at a unique `τ ∈ (a, b)` with
   `f' b < 0`, `f` is `StrictMonoOn` on `[a, τ]` and `StrictAntiOn` on `[τ, b]`, `τ` is the strict
   global maximizer on `[a, b]`, and `0 < f t` on `(a, b)`.

## Main declarations

* `contDiffOn_intervalIntegral_of_continuousOn`, `contDiff_intervalIntegral_of_continuousOn`,
  `iteratedDeriv_intervalIntegral_of_continuousOn`, `iteratedDeriv_intervalIntegral_of_le`,
  `contDiff_intervalIntegral_of_le`, `hasDerivAt_intervalIntegral_of_contDiffOn`,
  `iteratedDeriv_const_rpow`, `contDiff_intervalIntegral_mul_rpow`,
  `iteratedDeriv_intervalIntegral_mul_rpow`, `contDiff_intervalIntegral_rpow`,
  `iteratedDeriv_intervalIntegral_rpow`, `hasDerivAt_intervalIntegral_rpow`,
  `deriv_intervalIntegral_rpow`.
* `strictConcaveOn_derivWithin_Icc_of_iteratedDeriv_three_neg`,
  `strictConcaveOn_deriv_Icc_of_iteratedDeriv_three_neg`,
  `existsUnique_deriv_eq_zero_Ioo_of_iteratedDeriv_three_neg`,
  `strictMonoOn_Icc_of_iteratedDeriv_three_neg`, `strictAntiOn_Icc_of_iteratedDeriv_three_neg`,
  `isMaxOn_Icc_of_iteratedDeriv_three_neg`, `derivWithin_right_neg_of_iteratedDeriv_three_neg`,
  `deriv_right_neg_of_iteratedDeriv_three_neg`, `pos_on_Ioo_of_iteratedDerivWithin_three_neg`,
  `pos_on_Ioo_of_iteratedDeriv_three_neg`, `unimodal_of_contDiff_three_neg`.
* `strictConcaveOn_iteratedDerivWithin_two_Icc_of_iteratedDeriv_four_neg`,
  `strictConcaveOn_iteratedDeriv_two_Icc_of_iteratedDeriv_four_neg`,
  `pos_on_Ioo_of_iteratedDerivWithin_four_neg`,
  `existsUnique_deriv_eq_zero_Ioo_of_iteratedDeriv_four_neg`,
  `strictMonoOn_Icc_of_iteratedDeriv_four_neg`, `strictAntiOn_Icc_of_iteratedDeriv_four_neg`,
  `isMaxOn_Icc_of_iteratedDeriv_four_neg`, `deriv_right_neg_of_iteratedDeriv_four_neg`,
  `pos_on_Ioo_of_iteratedDeriv_four_neg`, `unimodal_of_contDiff_four_neg`.

## References

* J. Dieudonné, *Foundations of Modern Analysis*, Academic Press / Elsevier, 1969,
  DOI `10.1016/s0079-8169(08)x6009-x`, ISBN `9780122155505`.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993,
  DOI `10.1007/978-3-662-02888-9`.
* I. J. Schoenberg, *The Elementary Cases of Landau's Problem of Inequalities Between
  Derivatives*, The American Mathematical Monthly 80 (1973), 121–158,
  DOI `10.1080/00029890.1973.11993247`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### 1. 1D Iterated Leibniz Differentiation Under Parametric Interval Integrals -/

section ParametricIntervalLeibniz

private lemma intervalIntegral_eq_comap_uIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (φ : ℝ → E) :
    (∫ x in a..b, φ x) = ∫ y : [[a, b]], φ y ∂(Measure.comap Subtype.val volume) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← Set.uIcc_of_le hab, integral_subtype_comap measurableSet_uIcc]

private lemma isFiniteMeasure_comap_uIcc (a b : ℝ) :
    IsFiniteMeasure (Measure.comap ((↑) : [[a, b]] → ℝ) volume) := ⟨by
  rw [Measure.comap_apply _ Subtype.val_injective (fun _ h ↦ measurableSet_uIcc.subtype_image h)
    _ MeasurableSet.univ, Subtype.coe_image_univ]
  exact isCompact_uIcc.measure_lt_top⟩

private lemma contDiffOn_and_iteratedDeriv_uIcc_of_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) {s : Set ℝ}
    (hs : IsOpen s) {F : ℝ → ℝ → E} (hF : ∀ x ∈ [[a, b]], ContDiffOn ℝ ∞ (fun t ↦ F t x) s)
    (hjets : ∀ k : ℕ, ContinuousOn
      (fun p : [[a, b]] × ℝ ↦ iteratedDeriv k (fun t ↦ F t p.1) p.2) (univ ×ˢ s)) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ x in a..b, F t x) s ∧ ∀ k : ℕ, ∀ t ∈ s,
      iteratedDeriv k (fun u ↦ ∫ x in a..b, F u x) t =
        ∫ x in a..b, iteratedDeriv k (fun u ↦ F u x) t := by
  have hcomp : CompactSpace [[a, b]] := isCompact_iff_compactSpace.mp isCompact_uIcc
  let μ : Measure [[a, b]] := Measure.comap Subtype.val volume
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_comap_uIcc a b
  let f : [[a, b]] → ℝ → E := fun y t ↦ F t y
  have hf_smooth : ∀ y : [[a, b]], ContDiffOn ℝ ∞ (f y) s := fun y ↦ hF y y.property
  have hf_jets : ∀ k : ℕ, ContinuousOn
      (fun p : [[a, b]] × ℝ ↦ iteratedFDeriv ℝ k (f p.1) p.2) (univ ×ˢ s) := fun k ↦ by
    have heq : (fun p : [[a, b]] × ℝ ↦ iteratedFDeriv ℝ k (f p.1) p.2) =
        (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E) ∘
          (fun p : [[a, b]] × ℝ ↦ iteratedDeriv k (fun t ↦ F t p.1) p.2) := by
      ext p; simp [f, iteratedFDeriv_eq_equiv_comp]
    exact heq ▸ (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).continuous.comp_continuousOn
      (hjets k)
  refine ⟨(TauCeti.contDiffOn_integral_of_continuous_jets (μ := μ) hs hf_smooth hf_jets).congr
    fun t _ ↦ intervalIntegral_eq_comap_uIcc hab (F t), fun k t ht ↦ ?_⟩
  have hid := TauCeti.iteratedFDeriv_integral_of_continuous_jets (μ := μ) hs hf_smooth hf_jets k ht
  have heq : (fun u ↦ ∫ x in a..b, F u x) = fun u ↦ ∫ y : [[a, b]], f y u ∂μ :=
    funext fun u ↦ intervalIntegral_eq_comap_uIcc hab (F u)
  have hcomm : (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm
        (∫ y : [[a, b]], iteratedFDeriv ℝ k (f y) t ∂μ) =
      ∫ y : [[a, b]], (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm
        (iteratedFDeriv ℝ k (f y) t) ∂μ :=
    ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm.toContinuousLinearEquiv
      |>.integral_comp_comm _).symm
  rw [heq, iteratedDeriv_eq_equiv_comp, Function.comp_apply, hid, hcomm,
    intervalIntegral_eq_comap_uIcc hab]
  rfl

private lemma swap_uIcc_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {s : Set ℝ} {F : ℝ → ℝ → E}
    (hjets : ∀ k : ℕ, ContinuousOn
      (fun p : [[a, b]] × ℝ ↦ iteratedDeriv k (fun t ↦ F t p.1) p.2) (univ ×ˢ s)) :
    ∀ k : ℕ, ContinuousOn
      (fun p : [[b, a]] × ℝ ↦ iteratedDeriv k (fun t ↦ F t p.1) p.2) (univ ×ˢ s) := fun k ↦
  (hjets k).comp (((continuous_subtypeVal.subtype_mk fun y : [[b, a]] ↦
    Set.uIcc_comm b a ▸ y.property).prodMap continuous_id).continuousOn) fun _ hp ↦ ⟨mem_univ _,
      hp.2⟩

/-- **Smoothness of a parametric interval integral from slice smoothness and jointly continuous
jets.** -/
theorem contDiffOn_intervalIntegral_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {s : Set ℝ} (hs : IsOpen s)
    {F : ℝ → ℝ → E} (hF : ∀ x ∈ [[a, b]], ContDiffOn ℝ ∞ (fun t ↦ F t x) s)
    (hjets : ∀ k : ℕ, ContinuousOn
      (fun p : [[a, b]] × ℝ ↦ iteratedDeriv k (fun t ↦ F t p.1) p.2) (univ ×ˢ s)) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ x in a..b, F t x) s := by
  rcases le_total a b with hab | hba
  · exact (contDiffOn_and_iteratedDeriv_uIcc_of_le hab hs hF hjets).1
  · exact (show (fun t ↦ ∫ x in a..b, F t x) = fun t ↦ -∫ x in b..a, F t x from
      funext fun _ ↦ intervalIntegral.integral_symm b a) ▸
      (contDiffOn_and_iteratedDeriv_uIcc_of_le hba hs (fun x hx ↦ hF x (Set.uIcc_comm b a ▸ hx))
        (swap_uIcc_jets hjets)).1.neg

/-- **Iterated Leibniz differentiation under a parametric interval integral.** -/
theorem iteratedDeriv_intervalIntegral_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {s : Set ℝ} (hs : IsOpen s)
    {F : ℝ → ℝ → E} (hF : ∀ x ∈ [[a, b]], ContDiffOn ℝ ∞ (fun t ↦ F t x) s)
    (hjets : ∀ k : ℕ, ContinuousOn
      (fun p : [[a, b]] × ℝ ↦ iteratedDeriv k (fun t ↦ F t p.1) p.2) (univ ×ˢ s))
    (k : ℕ) {t : ℝ} (ht : t ∈ s) :
    iteratedDeriv k (fun u ↦ ∫ x in a..b, F u x) t =
      ∫ x in a..b, iteratedDeriv k (fun u ↦ F u x) t := by
  rcases le_total a b with hab | hba
  · exact (contDiffOn_and_iteratedDeriv_uIcc_of_le hab hs hF hjets).2 k t ht
  · rw [show (fun u ↦ ∫ x in a..b, F u x) = fun u ↦ -∫ x in b..a, F u x from
      funext fun _ ↦ intervalIntegral.integral_symm b a, iteratedDeriv_fun_neg,
      (contDiffOn_and_iteratedDeriv_uIcc_of_le hba hs (fun x hx ↦ hF x (Set.uIcc_comm b a ▸ hx))
        (swap_uIcc_jets hjets)).2 k t ht, ← intervalIntegral.integral_symm]

/-- Global `ContDiff ℝ ∞` version of `contDiffOn_intervalIntegral_of_continuousOn`. -/
theorem contDiff_intervalIntegral_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {F : ℝ → ℝ → E}
    (hF : ∀ x ∈ [[a, b]], ContDiff ℝ ∞ (fun t ↦ F t x))
    (hjets : ∀ k : ℕ, Continuous
      (fun p : [[a, b]] × ℝ ↦ iteratedDeriv k (fun t ↦ F t p.1) p.2)) :
    ContDiff ℝ ∞ (fun t ↦ ∫ x in a..b, F t x) :=
  contDiffOn_univ.mp <| contDiffOn_intervalIntegral_of_continuousOn isOpen_univ
    (fun x hx ↦ (hF x hx).contDiffOn) (fun k ↦ (hjets k).continuousOn)

private lemma aesm_iteratedFDeriv_of_iteratedDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} {a b : ℝ}
    {u : ℝ → ℝ → E} {N : ℕ}
    (hm : ∀ k ≤ N, ∀ t : ℝ, AEStronglyMeasurable (fun s ↦ iteratedDeriv k (u s) t)
      (μ.restrict (Ι a b))) :
    ∀ j ≤ N, ∀ t' : ℝ, AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ j (u s) t')
      (μ.restrict (Ι a b)) := fun j hj t' ↦ by
  simpa [iteratedFDeriv_eq_equiv_comp] using
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) E).continuous.comp_aestronglyMeasurable
      (hm j hj t')

private lemma ae_norm_iteratedFDeriv_le_of_iteratedDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} {a b : ℝ}
    {u : ℝ → ℝ → E} {N : ℕ} {bound : ℕ → ℝ → ℝ}
    (hub : ∀ k ≤ N, ∀ᵐ s ∂μ.restrict (Ι a b), ∀ t : ℝ,
      ‖iteratedDeriv k (u s) t‖ ≤ bound k s) :
    ∀ j ≤ N, ∀ᵐ s ∂μ.restrict (Ι a b), ∀ t' : ℝ,
      ‖iteratedFDeriv ℝ j (u s) t'‖ ≤ bound j s := fun j hj ↦
  (hub j hj).mono fun s hs t' ↦ by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hs t'

/-- **Finite-order iterated Leibniz differentiation under an interval integral**, wrapping
`TauCeti.iteratedFDeriv_intervalIntegral` for 1D `iteratedDeriv`. -/
theorem iteratedDeriv_intervalIntegral_of_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure ℝ} {a b : ℝ} {u : ℝ → ℝ → E} {N : ℕ}
    (hu : ∀ᵐ s ∂μ.restrict (Ι a b), ContDiff ℝ N (u s))
    (hmeas : ∀ k ≤ N, ∀ t : ℝ,
      AEStronglyMeasurable (fun s ↦ iteratedDeriv k (u s) t) (μ.restrict (Ι a b)))
    {bound : ℕ → ℝ → ℝ} (hb : ∀ k ≤ N, IntervalIntegrable (bound k) μ a b)
    (hub : ∀ k ≤ N, ∀ᵐ s ∂μ.restrict (Ι a b), ∀ t : ℝ,
      ‖iteratedDeriv k (u s) t‖ ≤ bound k s)
    {k : ℕ} (hk : k ≤ N) (t : ℝ) :
    iteratedDeriv k (fun t' ↦ ∫ s in a..b, u s t' ∂μ) t =
      ∫ s in a..b, iteratedDeriv k (u s) t ∂μ := by
  have hid := congrFun (TauCeti.iteratedFDeriv_intervalIntegral hu
    (aesm_iteratedFDeriv_of_iteratedDeriv hmeas) hb
    (ae_norm_iteratedFDeriv_le_of_iteratedDeriv hub) hk) t
  rw [iteratedDeriv_eq_equiv_comp, Function.comp_apply, hid]
  exact (((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm.toLinearIsometry
    |>.intervalIntegral_comp_comm _).trans (by simp)).symm

/-- **Finite-order smoothness under an interval integral**, wrapping
`TauCeti.contDiff_intervalIntegral` for 1D `iteratedDeriv`. -/
theorem contDiff_intervalIntegral_of_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure ℝ} {a b : ℝ} {u : ℝ → ℝ → E} {N : ℕ}
    (hu : ∀ᵐ s ∂μ.restrict (Ι a b), ContDiff ℝ N (u s))
    (hmeas : ∀ k ≤ N, ∀ t : ℝ,
      AEStronglyMeasurable (fun s ↦ iteratedDeriv k (u s) t) (μ.restrict (Ι a b)))
    {bound : ℕ → ℝ → ℝ} (hb : ∀ k ≤ N, IntervalIntegrable (bound k) μ a b)
    (hub : ∀ k ≤ N, ∀ᵐ s ∂μ.restrict (Ι a b), ∀ t : ℝ,
      ‖iteratedDeriv k (u s) t‖ ≤ bound k s) :
    ContDiff ℝ N (fun t ↦ ∫ s in a..b, u s t ∂μ) :=
  TauCeti.contDiff_intervalIntegral hu (aesm_iteratedFDeriv_of_iteratedDeriv hmeas) hb
    (ae_norm_iteratedFDeriv_le_of_iteratedDeriv hub)

/-- **First-order $C^1$ Leibniz rule under an interval integral**, wrapping
`TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn` with explicit 1D partial derivatives. -/
theorem hasDerivAt_intervalIntegral_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ × ℝ → E} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U)
    {t₀ a b : ℝ} (hsub : {t₀} ×ˢ [[a, b]] ⊆ U) :
    IntervalIntegrable (fun x ↦ deriv (fun t ↦ G (t, x)) t₀) volume a b ∧
      HasDerivAt (fun t ↦ ∫ x in a..b, G (t, x))
        (∫ x in a..b, deriv (fun t ↦ G (t, x)) t₀) t₀ := by
  obtain ⟨hint, hderiv⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU hG hsub
  have heq : ∀ x ∈ [[a, b]], fderiv ℝ G (t₀, x) (1, 0) = deriv (fun t ↦ G (t, x)) t₀ :=
    fun x hx ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ (t, x)) (1, 0) t₀ :=
        (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x)
      have hdiff := (hG.differentiableOn one_ne_zero (t₀, x)
        (hsub ⟨mem_singleton t₀, hx⟩)).differentiableAt
        (hU.mem_nhds (hsub ⟨mem_singleton t₀, hx⟩))
      exact (hdiff.hasFDerivAt.comp_hasDerivAt t₀ hline).deriv.symm
  refine ⟨(intervalIntegrable_congr fun x hx ↦ heq x (Set.uIoc_subset_uIcc hx)).mp hint, ?_⟩
  rwa [intervalIntegral.integral_congr fun x hx ↦ heq x hx] at hderiv

/-! #### Exponential-Power Parametric Integrals -/

/-- Exact `n`-th derivative of `s ↦ a ^ s` for `0 < a`: `a ^ t * Real.log a ^ n`. -/
theorem iteratedDeriv_const_rpow {a : ℝ} (ha : 0 < a) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ a ^ s) t = a ^ t * Real.log a ^ n := by
  rw [show (fun s : ℝ ↦ a ^ s) = fun s : ℝ ↦ Real.exp (Real.log a * s) from
    funext (Real.rpow_def_of_pos ha), iteratedDeriv_exp_const_mul]
  dsimp only; rw [← Real.rpow_def_of_pos ha, mul_comm]

private lemma contDiff_mul_const_rpow {w a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ w * a ^ t) :=
  (show (fun t : ℝ ↦ w * a ^ t) = fun t ↦ w * Real.exp (Real.log a * t) from
    funext fun t ↦ by rw [Real.rpow_def_of_pos ha]) ▸
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma continuous_jets_mul_rpow {a b : ℝ} {w G : ℝ → ℝ}
    (hw : ContinuousOn w [[a, b]]) (hG : ContinuousOn G [[a, b]])
    (hpos : ∀ x ∈ [[a, b]], 0 < G x) (k : ℕ) :
    Continuous (fun p : [[a, b]] × ℝ ↦ iteratedDeriv k (fun t ↦ w p.1 * G p.1 ^ t) p.2) := by
  have heq : (fun p : [[a, b]] × ℝ ↦ iteratedDeriv k (fun t ↦ w p.1 * G p.1 ^ t) p.2) =
      fun p ↦ w p.1 * (G p.1 ^ p.2 * Real.log (G p.1) ^ k) := funext fun p ↦ by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_rpow (hpos p.1.val p.1.property)]
  have hGc : Continuous (fun p : [[a, b]] × ℝ ↦ G (p.1 : ℝ)) :=
    hG.comp_continuous (continuous_subtypeVal.comp continuous_fst) fun p ↦ p.1.property
  have hGne : ∀ p : [[a, b]] × ℝ, G (p.1 : ℝ) ≠ 0 := fun p ↦ (hpos p.1.val p.1.property).ne'
  rw [heq]
  exact (hw.comp_continuous (continuous_subtypeVal.comp continuous_fst) fun p ↦ p.1.property).mul
    ((hGc.rpow continuous_snd fun p ↦ Or.inl (hGne p)).mul ((hGc.log hGne).pow k))

/-- Smoothness of `t ↦ ∫ x in a..b, w x * G x ^ t` for continuous `w` and `0 < G` on `[[a, b]]`. -/
theorem contDiff_intervalIntegral_mul_rpow {a b : ℝ} {w G : ℝ → ℝ}
    (hw : ContinuousOn w [[a, b]]) (hG : ContinuousOn G [[a, b]])
    (hpos : ∀ x ∈ [[a, b]], 0 < G x) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ ∫ x in a..b, w x * G x ^ t) :=
  contDiff_intervalIntegral_of_continuousOn
    (fun x hx ↦ contDiff_mul_const_rpow (hpos x hx)) (continuous_jets_mul_rpow hw hG hpos)

/-- Iterated differentiation under weighted exponential-power interval integrals. -/
theorem iteratedDeriv_intervalIntegral_mul_rpow {a b : ℝ} {w G : ℝ → ℝ}
    (hw : ContinuousOn w [[a, b]]) (hG : ContinuousOn G [[a, b]])
    (hpos : ∀ x ∈ [[a, b]], 0 < G x) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ ∫ x in a..b, w x * G x ^ s) t =
      ∫ x in a..b, w x * (G x ^ t * Real.log (G x) ^ n) := by
  rw [iteratedDeriv_intervalIntegral_of_continuousOn isOpen_univ (F := fun s x ↦ w x * G x ^ s)
    (fun x hx ↦ (contDiff_mul_const_rpow (hpos x hx)).contDiffOn)
    (fun k ↦ (continuous_jets_mul_rpow hw hG hpos k).continuousOn) n (mem_univ t)]
  exact intervalIntegral.integral_congr fun x hx ↦ by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_rpow (hpos x hx)]

/-- Smoothness of `t ↦ ∫ x in a..b, G x ^ t` for continuous `0 < G` on `[[a, b]]`. -/
theorem contDiff_intervalIntegral_rpow {a b : ℝ} {G : ℝ → ℝ}
    (hG : ContinuousOn G [[a, b]]) (hpos : ∀ x ∈ [[a, b]], 0 < G x) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ ∫ x in a..b, G x ^ t) := by
  simpa using contDiff_intervalIntegral_mul_rpow (w := fun _ ↦ 1) continuousOn_const hG hpos

/-- Exact `n`-th derivative of `t ↦ ∫ x in a..b, G x ^ t` under the integral sign. -/
theorem iteratedDeriv_intervalIntegral_rpow {a b : ℝ} {G : ℝ → ℝ}
    (hG : ContinuousOn G [[a, b]]) (hpos : ∀ x ∈ [[a, b]], 0 < G x) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ ∫ x in a..b, G x ^ s) t =
      ∫ x in a..b, G x ^ t * Real.log (G x) ^ n := by
  simpa using iteratedDeriv_intervalIntegral_mul_rpow (w := fun _ ↦ 1)
    continuousOn_const hG hpos n t

/-- `HasDerivAt` specialization for `t ↦ ∫ x in a..b, G x ^ t`. -/
theorem hasDerivAt_intervalIntegral_rpow {a b : ℝ} {G : ℝ → ℝ}
    (hG : ContinuousOn G [[a, b]]) (hpos : ∀ x ∈ [[a, b]], 0 < G x) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ x in a..b, G x ^ s)
      (∫ x in a..b, G x ^ t * Real.log (G x)) t := by
  have hd := ((contDiff_intervalIntegral_rpow hG hpos).differentiable (by simp) t).hasDerivAt
  have heq : deriv (fun s : ℝ ↦ ∫ x in a..b, G x ^ s) t =
      ∫ x in a..b, G x ^ t * Real.log (G x) := by
    simpa [iteratedDeriv_one, pow_one] using iteratedDeriv_intervalIntegral_rpow hG hpos 1 t
  rwa [heq] at hd

/-- First derivative formula for `t ↦ ∫ x in a..b, G x ^ t`. -/
theorem deriv_intervalIntegral_rpow {a b : ℝ} {G : ℝ → ℝ}
    (hG : ContinuousOn G [[a, b]]) (hpos : ∀ x ∈ [[a, b]], 0 < G x) (t : ℝ) :
    deriv (fun s : ℝ ↦ ∫ x in a..b, G x ^ s) t = ∫ x in a..b, G x ^ t * Real.log (G x) :=
  (hasDerivAt_intervalIntegral_rpow hG hpos t).deriv

end ParametricIntervalLeibniz

/-! ### 2. Third- and Fourth-Derivative Concavity Positivity & Unimodality Criteria -/

section HigherDerivPositivityCriteria

private lemma iteratedDerivWithin_Icc_eq_of_isOpen {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {s : Set ℝ} (hs : IsOpen s) (hsub : Icc a b ⊆ s) {m n : ℕ} (hmn : n ≤ m)
    (hf : ContDiffOn ℝ m f s) {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDerivWithin n f (Icc a b) t = iteratedDeriv n f t :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (((hf t (hsub ht)).contDiffAt (hs.mem_nhds (hsub ht))).of_le (by exact_mod_cast hmn)) ht

private lemma derivWithin_Icc_eq_of_isOpen {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) {s : Set ℝ}
    (hs : IsOpen s) (hsub : Icc a b ⊆ s) {m : ℕ} (hm : 1 ≤ m) (hf : ContDiffOn ℝ m f s)
    {t : ℝ} (ht : t ∈ Icc a b) : derivWithin f (Icc a b) t = deriv f t := by
  simpa only [iteratedDerivWithin_one, iteratedDeriv_one] using
    iteratedDerivWithin_Icc_eq_of_isOpen hab hs hsub hm hf ht

private lemma derivWithin_Icc_pos_left {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd'a : 0 < deriv f a) : 0 < derivWithin f (Icc a b) a := by
  rwa [(differentiableAt_of_deriv_ne_zero hd'a.ne').hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hab a (left_mem_Icc.mpr hab.le))]

private lemma strictConcaveOn_iteratedDerivWithin_of_deriv2_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {k : ℕ} (hf : ContDiffOn ℝ (k + 2 : ℕ) f (Icc a b))
    (hneg : ∀ t ∈ Ioo a b, iteratedDeriv (k + 2) f t < 0) :
    StrictConcaveOn ℝ (Icc a b) (iteratedDerivWithin k f (Icc a b)) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc a b)
    (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.le_add_right k 2)
      (uniqueDiffOn_Icc hab)) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hev : iteratedDerivWithin k f (Icc a b) =ᶠ[𝓝 t] iteratedDeriv k f :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun y hy ↦
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        (((hf y (Ioo_subset_Icc_self hy)).contDiffAt (Icc_mem_nhds hy.1 hy.2)).of_le
          (by exact_mod_cast Nat.le_add_right k 2)) (Ioo_subset_Icc_self hy)
  have h2 : deriv^[2] (iteratedDerivWithin k f (Icc a b)) t = iteratedDeriv (k + 2) f t := by
    change deriv (deriv (iteratedDerivWithin k f (Icc a b))) t = iteratedDeriv (k + 2) f t
    rw [hev.deriv.deriv_eq, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
  exact h2.symm ▸ hneg t ht

private lemma deriv_pos_of_strictConcave_root_left {a b τ t : ℝ} {g : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Icc a b) g) (hτ : τ ∈ Ioo a b) (h0 : g τ = 0)
    (hga : 0 < g a) (ht : t ∈ Ico a τ) : 0 < g t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact hga
  · have hden : 0 < τ - a := sub_pos.mpr hτ.1
    have hα : 0 < (τ - t) / (τ - a) := div_pos (sub_pos.mpr ht.2) hden
    have hβ : 0 < (t - a) / (τ - a) := div_pos (sub_pos.mpr hat) hden
    have hc := hconc.2 ⟨le_rfl, (hτ.1.trans hτ.2).le⟩ ⟨hτ.1.le, hτ.2.le⟩ hτ.1.ne hα hβ
      (by field_simp [hden.ne']; ring)
    rw [show ((τ - t) / (τ - a)) • a + ((t - a) / (τ - a)) • τ = t by
      simp only [smul_eq_mul]; field_simp [hden.ne']; ring, h0] at hc
    simp only [smul_eq_mul, mul_zero, add_zero] at hc
    exact (mul_pos hα hga).trans hc

private lemma neg_right_of_strictConcave_nonneg_left {a b c t : ℝ} {g : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Icc a b) g) (hca : a < c) (hcb : c ≤ b)
    (hga : 0 ≤ g a) (hgc : g c ≤ 0) (ht : t ∈ Ioc c b) : g t < 0 := by
  have hden : 0 < t - a := by linarith [hca, ht.1]
  have hα : 0 < (t - c) / (t - a) := div_pos (sub_pos.mpr ht.1) hden
  have hβ : 0 < (c - a) / (t - a) := div_pos (sub_pos.mpr hca) hden
  have hc := hconc.2 ⟨le_rfl, hca.le.trans hcb⟩ ⟨(hca.trans ht.1).le, ht.2⟩
    (by linarith [hca, ht.1]) hα hβ (by field_simp [hden.ne']; ring)
  rw [show ((t - c) / (t - a)) • a + ((c - a) / (t - a)) • t = c by
    simp only [smul_eq_mul]; field_simp [hden.ne']; ring] at hc
  simp only [smul_eq_mul] at hc
  have h1nonneg : 0 ≤ (t - c) / (t - a) * g a := mul_nonneg hα.le hga
  exact neg_of_mul_neg_right (by linarith) hβ.le

private lemma hasDerivAt_iteratedDerivWithin_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {m k : ℕ} (hkm : k < m) (hf : ContDiffOn ℝ m f (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (iteratedDerivWithin k f (Icc a b))
      (iteratedDerivWithin (k + 1) f (Icc a b) t) t := by
  rw [iteratedDerivWithin_succ]
  exact ((hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hkm)
    (uniqueDiffOn_Icc hab) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

private lemma exists_derivWithin_Icc_eq_zero {f : ℝ → ℝ} {a b : ℝ} {m : ℕ} (hm : 0 < m)
    (hab : a < b) (hf : ContDiffOn ℝ m f (Icc a b)) (hfa : f a = 0) (hfb : f b = 0) :
    ∃ τ ∈ Ioo a b, derivWithin f (Icc a b) τ = 0 :=
  exists_hasDerivAt_eq_zero hab hf.continuousOn (hfa.trans hfb.symm) fun t ht ↦ by
    simpa only [iteratedDerivWithin_zero, zero_add, iteratedDerivWithin_one] using
      hasDerivAt_iteratedDerivWithin_Icc hab hm hf ht

private lemma unimodal_of_sign_change {f : ℝ → ℝ} {a τ b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfa : f a = 0) (hfb : f b = 0) (hτ : τ ∈ Ioo a b)
    (hpos : ∀ t ∈ Ico a τ, 0 < derivWithin f (Icc a b) t)
    (hneg : ∀ t ∈ Ioc τ b, derivWithin f (Icc a b) t < 0) :
    StrictMonoOn f (Icc a τ) ∧ StrictAntiOn f (Icc τ b) ∧ IsMaxOn f (Icc a b) τ ∧
      (∀ t ∈ Icc a b, t ≠ τ → f t < f τ) ∧ derivWithin f (Icc a b) b < 0 ∧
      ∀ t ∈ Ioo a b, 0 < f t := by
  have hmono : StrictMonoOn f (Icc a τ) :=
    strictMonoOn_of_deriv_pos (convex_Icc a τ) (hf.mono (Icc_subset_Icc_right hτ.2.le))
      fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans hτ.2))]
        exact hpos t ⟨ht.1.le, ht.2⟩
  have hanti : StrictAntiOn f (Icc τ b) :=
    strictAntiOn_of_deriv_neg (convex_Icc τ b) (hf.mono (Icc_subset_Icc_left hτ.1.le))
      fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds (hτ.1.trans ht.1) ht.2)]
        exact hneg t ⟨ht.1, ht.2.le⟩
  have hlt : ∀ t ∈ Icc a b, t ≠ τ → f t < f τ := fun t ht hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨ht.1, hlt.le⟩ ⟨hτ.1.le, le_rfl⟩ hlt
    · exact hanti ⟨le_rfl, hτ.2.le⟩ ⟨hgt.le, ht.2⟩ hgt
  refine ⟨hmono, hanti, fun t ht ↦ ?_, hlt, hneg b ⟨hτ.2, le_rfl⟩, fun t ht ↦ ?_⟩
  · rcases eq_or_ne t τ with rfl | hne <;> [exact le_rfl; exact (hlt t ht hne).le]
  · rcases le_or_gt t τ with hle | hgt
    · exact hfa ▸ hmono ⟨le_rfl, hτ.1.le⟩ ⟨ht.1.le, hle⟩ ht.1
    · exact hfb ▸ hanti ⟨hgt.le, ht.2.le⟩ ⟨hτ.2.le, le_rfl⟩ ht.2

private lemma unimodal_master {f : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOn f (Icc a b))
    (hfa : f a = 0) (hfb : f b = 0) (hroot : ∃ τ ∈ Ioo a b, derivWithin f (Icc a b) τ = 0)
    (hsign : ∀ {τ}, τ ∈ Ioo a b → derivWithin f (Icc a b) τ = 0 →
      (∀ t ∈ Ico a τ, 0 < derivWithin f (Icc a b) t) ∧
        ∀ t ∈ Ioc τ b, derivWithin f (Icc a b) t < 0) :
    (∀ t ∈ Ioo a b, 0 < f t) ∧ derivWithin f (Icc a b) b < 0 ∧
      (∃! τ : ℝ, τ ∈ Ioo a b ∧ deriv f τ = 0) ∧
      ∀ τ ∈ Ioo a b, deriv f τ = 0 →
        StrictMonoOn f (Icc a τ) ∧ StrictAntiOn f (Icc τ b) ∧ IsMaxOn f (Icc a b) τ ∧
          ∀ t ∈ Icc a b, t ≠ τ → f t < f τ := by
  obtain ⟨τ₀, hτ₀, h0⟩ := hroot
  obtain ⟨hp₀, hn₀⟩ := hsign hτ₀ h0
  have pkg₀ := unimodal_of_sign_change hcont hfa hfb hτ₀ hp₀ hn₀
  refine ⟨pkg₀.2.2.2.2.2, pkg₀.2.2.2.2.1, ⟨τ₀, ⟨hτ₀, ?_⟩, fun y ⟨hy, hy0⟩ ↦ ?_⟩,
    fun τ hτ hτ0 ↦ ?_⟩
  · rwa [← derivWithin_of_mem_nhds (Icc_mem_nhds hτ₀.1 hτ₀.2)]
  · have hy0' : derivWithin f (Icc a b) y = 0 := by
      rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
    rcases lt_trichotomy y τ₀ with hlt | rfl | hgt
    · exact absurd hy0' (hp₀ y ⟨hy.1.le, hlt⟩).ne'
    · rfl
    · exact absurd hy0' (hn₀ y ⟨hgt, hy.2.le⟩).ne
  · have hτ0' : derivWithin f (Icc a b) τ = 0 := by
      rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2)]
    obtain ⟨hp, hn⟩ := hsign hτ hτ0'
    have pkg := unimodal_of_sign_change hcont hfa hfb hτ hp hn
    exact ⟨pkg.1, pkg.2.1, pkg.2.2.1, pkg.2.2.2.1⟩

/-! #### Third-Derivative Concavity Criterion -/

/-- Under `iteratedDeriv 3 f < 0` on `(a, b)`, `derivWithin f (Icc a b)` is strictly concave on
`[a, b]`. -/
theorem strictConcaveOn_derivWithin_Icc_of_iteratedDeriv_three_neg {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 3 f (Icc a b))
    (h3 : ∀ t ∈ Ioo a b, iteratedDeriv 3 f t < 0) :
    StrictConcaveOn ℝ (Icc a b) (derivWithin f (Icc a b)) := by
  simpa only [iteratedDerivWithin_one] using
    strictConcaveOn_iteratedDerivWithin_of_deriv2_neg (k := 1) hab hf h3

/-- Strict concavity of `deriv f` on `[a, b]` for `C^3` functions on an open superset `s`. -/
theorem strictConcaveOn_deriv_Icc_of_iteratedDeriv_three_neg {f : ℝ → ℝ} {a b : ℝ} {s : Set ℝ}
    (hab : a < b) (hs : IsOpen s) (hsub : Icc a b ⊆ s) (hf : ContDiffOn ℝ 3 f s)
    (h3 : ∀ t ∈ Ioo a b, iteratedDeriv 3 f t < 0) : StrictConcaveOn ℝ (Icc a b) (deriv f) :=
  (strictConcaveOn_derivWithin_Icc_of_iteratedDeriv_three_neg hab (hf.mono hsub) h3).congr
    fun _ ht ↦ derivWithin_Icc_eq_of_isOpen hab hs hsub (by norm_num) hf ht

private lemma three_neg_within_master {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 3 f (Icc a b)) (hfa : f a = 0) (hfb : f b = 0)
    (hd'a : 0 < derivWithin f (Icc a b) a) (h3 : ∀ t ∈ Ioo a b, iteratedDeriv 3 f t < 0) :
    (∀ t ∈ Ioo a b, 0 < f t) ∧ derivWithin f (Icc a b) b < 0 ∧
      (∃! τ : ℝ, τ ∈ Ioo a b ∧ deriv f τ = 0) ∧
      ∀ τ ∈ Ioo a b, deriv f τ = 0 →
        StrictMonoOn f (Icc a τ) ∧ StrictAntiOn f (Icc τ b) ∧ IsMaxOn f (Icc a b) τ ∧
          ∀ t ∈ Icc a b, t ≠ τ → f t < f τ :=
  let hconc := strictConcaveOn_derivWithin_Icc_of_iteratedDeriv_three_neg hab hf h3
  unimodal_master hf.continuousOn hfa hfb
    (exists_derivWithin_Icc_eq_zero (m := 3) (by omega) hab hf hfa hfb) fun hτ h0 ↦
      ⟨fun t ht ↦ deriv_pos_of_strictConcave_root_left hconc hτ h0 hd'a ht,
       fun t ht ↦ neg_right_of_strictConcave_nonneg_left hconc hτ.1 hτ.2.le hd'a.le h0.le ht⟩

section ThreeNeg
variable {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContDiffOn ℝ 3 f (Icc a b))
  (hfa : f a = 0) (hfb : f b = 0) (hd'a : 0 < deriv f a)
  (h3 : ∀ t ∈ Ioo a b, iteratedDeriv 3 f t < 0)
include hab hf hfa hfb hd'a h3

/-- Unique interior critical point `τ ∈ (a, b)` of `deriv f` under third-derivative concavity. -/
theorem existsUnique_deriv_eq_zero_Ioo_of_iteratedDeriv_three_neg :
    ∃! τ : ℝ, τ ∈ Ioo a b ∧ deriv f τ = 0 :=
  (three_neg_within_master hab hf hfa hfb (derivWithin_Icc_pos_left hab hd'a) h3).2.2.1

/-- Strict monotonicity on `[a, τ]` at the unique interior critical point `τ`. -/
theorem strictMonoOn_Icc_of_iteratedDeriv_three_neg {τ : ℝ} (hτ : τ ∈ Ioo a b)
    (h0 : deriv f τ = 0) : StrictMonoOn f (Icc a τ) :=
  ((three_neg_within_master hab hf hfa hfb (derivWithin_Icc_pos_left hab hd'a) h3).2.2.2
    τ hτ h0).1

/-- Strict antitonicity on `[τ, b]` at the unique interior critical point `τ`. -/
theorem strictAntiOn_Icc_of_iteratedDeriv_three_neg {τ : ℝ} (hτ : τ ∈ Ioo a b)
    (h0 : deriv f τ = 0) : StrictAntiOn f (Icc τ b) :=
  ((three_neg_within_master hab hf hfa hfb (derivWithin_Icc_pos_left hab hd'a) h3).2.2.2
    τ hτ h0).2.1

/-- Strict global maximizer characterization on `[a, b]` in the third-derivative criterion. -/
theorem isMaxOn_Icc_of_iteratedDeriv_three_neg {τ : ℝ} (hτ : τ ∈ Ioo a b) (h0 : deriv f τ = 0) :
    IsMaxOn f (Icc a b) τ ∧ ∀ t ∈ Icc a b, t ≠ τ → f t < f τ :=
  ((three_neg_within_master hab hf hfa hfb (derivWithin_Icc_pos_left hab hd'a) h3).2.2.2
    τ hτ h0).2.2

/-- Strict negativity of `derivWithin f (Icc a b) b` in the third-derivative criterion. -/
theorem derivWithin_right_neg_of_iteratedDeriv_three_neg : derivWithin f (Icc a b) b < 0 :=
  (three_neg_within_master hab hf hfa hfb (derivWithin_Icc_pos_left hab hd'a) h3).2.1

/-- **Third-derivative concavity positivity**: `0 < f t` on `(a, b)`. -/
theorem pos_on_Ioo_of_iteratedDeriv_three_neg : ∀ t ∈ Ioo a b, 0 < f t :=
  (three_neg_within_master hab hf hfa hfb (derivWithin_Icc_pos_left hab hd'a) h3).1

end ThreeNeg

/-- **Third-derivative concavity positivity (within-interval `Icc` form)**. -/
theorem pos_on_Ioo_of_iteratedDerivWithin_three_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 3 f (Icc a b)) (hfa : f a = 0) (hfb : f b = 0)
    (hd'a : 0 < derivWithin f (Icc a b) a) (h3 : ∀ t ∈ Ioo a b, iteratedDeriv 3 f t < 0) :
    ∀ t ∈ Ioo a b, 0 < f t :=
  (three_neg_within_master hab hf hfa hfb hd'a h3).1

/-- Strict negativity `deriv f b < 0` for `C^3` functions on an open superset `s`. -/
theorem deriv_right_neg_of_iteratedDeriv_three_neg {f : ℝ → ℝ} {a b : ℝ} {s : Set ℝ}
    (hab : a < b) (hs : IsOpen s) (hsub : Icc a b ⊆ s) (hf : ContDiffOn ℝ 3 f s)
    (hfa : f a = 0) (hfb : f b = 0) (hd'a : 0 < deriv f a)
    (h3 : ∀ t ∈ Ioo a b, iteratedDeriv 3 f t < 0) : deriv f b < 0 := by
  have hb := derivWithin_right_neg_of_iteratedDeriv_three_neg hab (hf.mono hsub) hfa hfb hd'a h3
  rwa [derivWithin_Icc_eq_of_isOpen hab hs hsub (by norm_num) hf (right_mem_Icc.mpr hab.le)] at hb

/-- Global `ContDiff ℝ 3` third-derivative positivity and complete unimodality package. -/
theorem unimodal_of_contDiff_three_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContDiff ℝ 3 f)
    (hfa : f a = 0) (hfb : f b = 0) (hd'a : 0 < deriv f a)
    (h3 : ∀ t ∈ Ioo a b, iteratedDeriv 3 f t < 0) :
    (∀ t ∈ Ioo a b, 0 < f t) ∧ StrictConcaveOn ℝ (Icc a b) (deriv f) ∧ deriv f b < 0 ∧
      (∃! τ : ℝ, τ ∈ Ioo a b ∧ deriv f τ = 0) ∧
      ∀ τ ∈ Ioo a b, deriv f τ = 0 →
        StrictMonoOn f (Icc a τ) ∧ StrictAntiOn f (Icc τ b) ∧ IsMaxOn f (Icc a b) τ ∧
          ∀ t ∈ Icc a b, t ≠ τ → f t < f τ :=
  let h := three_neg_within_master hab hf.contDiffOn hfa hfb
    (derivWithin_Icc_pos_left hab hd'a) h3
  ⟨h.1, strictConcaveOn_deriv_Icc_of_iteratedDeriv_three_neg hab isOpen_univ (subset_univ _)
      hf.contDiffOn h3,
    deriv_right_neg_of_iteratedDeriv_three_neg hab isOpen_univ (subset_univ _) hf.contDiffOn
      hfa hfb hd'a h3,
    h.2.2.1, h.2.2.2⟩

/-! #### Fourth-Derivative Concavity Criterion -/

/-- Under `iteratedDeriv 4 f < 0` on `(a, b)`, `iteratedDerivWithin 2 f (Icc a b)` is strictly
concave on `[a, b]`. -/
theorem strictConcaveOn_iteratedDerivWithin_two_Icc_of_iteratedDeriv_four_neg {f : ℝ → ℝ}
    {a b : ℝ} (hab : a < b) (hf : ContDiffOn ℝ 4 f (Icc a b))
    (h4 : ∀ t ∈ Ioo a b, iteratedDeriv 4 f t < 0) :
    StrictConcaveOn ℝ (Icc a b) (iteratedDerivWithin 2 f (Icc a b)) :=
  strictConcaveOn_iteratedDerivWithin_of_deriv2_neg (k := 2) hab hf h4

/-- Strict concavity of `iteratedDeriv 2 f` on `[a, b]` for `C^4` functions on an open superset
`s`. -/
theorem strictConcaveOn_iteratedDeriv_two_Icc_of_iteratedDeriv_four_neg {f : ℝ → ℝ}
    {a b : ℝ} {s : Set ℝ} (hab : a < b) (hs : IsOpen s) (hsub : Icc a b ⊆ s)
    (hf : ContDiffOn ℝ 4 f s) (h4 : ∀ t ∈ Ioo a b, iteratedDeriv 4 f t < 0) :
    StrictConcaveOn ℝ (Icc a b) (iteratedDeriv 2 f) :=
  (strictConcaveOn_iteratedDerivWithin_two_Icc_of_iteratedDeriv_four_neg hab
    (hf.mono hsub) h4).congr fun _ ht ↦
      iteratedDerivWithin_Icc_eq_of_isOpen hab hs hsub (by norm_num) hf ht

private lemma derivWithin_neg_right_four_neg {f : ℝ → ℝ} {a b c t : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 4 f (Icc a b)) (hd'a : 0 < derivWithin f (Icc a b) a)
    (hd''a : 0 ≤ iteratedDerivWithin 2 f (Icc a b) a)
    (h4 : ∀ s ∈ Ioo a b, iteratedDeriv 4 f s < 0) (hc : c ∈ Ioc a b)
    (hgc : derivWithin f (Icc a b) c ≤ 0) (ht : t ∈ Ioc c b) :
    derivWithin f (Icc a b) t < 0 := by
  have hconc2 := strictConcaveOn_iteratedDerivWithin_two_Icc_of_iteratedDeriv_four_neg hab hf h4
  let g₁ := iteratedDerivWithin 1 f (Icc a b)
  let g₂ := iteratedDerivWithin 2 f (Icc a b)
  have hg1c : g₁ c ≤ 0 := by simpa only [g₁, iteratedDerivWithin_one] using hgc
  have hg1a : 0 < g₁ a := by simpa only [g₁, iteratedDerivWithin_one] using hd'a
  have hcont1 : ContinuousOn g₁ (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hab)
  have hdiff : ∀ {u v : ℝ}, a ≤ u → v ≤ b → ∀ s ∈ Ioo u v, HasDerivAt g₁ (g₂ s) s :=
    fun hu hv s hs ↦
      hasDerivAt_iteratedDerivWithin_Icc hab (m := 4) (k := 1) (by omega) hf
        ⟨hu.trans_lt hs.1, hs.2.trans_le hv⟩
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope g₁ g₂ hc.1
    (hcont1.mono (Icc_subset_Icc_right hc.2)) (hdiff le_rfl hc.2)
  have hξ_neg : g₂ ξ < 0 :=
    hξ_eq ▸ div_neg_of_neg_of_pos (sub_neg.mpr (hg1c.trans_lt hg1a)) (sub_pos.mpr hc.1)
  obtain ⟨s, hs, hs_eq⟩ := exists_hasDerivAt_eq_slope g₁ g₂ ht.1
    (hcont1.mono (Icc_subset_Icc hc.1.le ht.2)) (hdiff hc.1.le ht.2)
  have hs_neg : g₂ s < 0 := neg_right_of_strictConcave_nonneg_left hconc2 hξ.1
    (hξ.2.le.trans hc.2) hd''a hξ_neg.le ⟨hξ.2.trans hs.1, hs.2.le.trans ht.2⟩
  have hmul : g₁ t - g₁ c = g₂ s * (t - c) := by
    rw [hs_eq, div_mul_cancel₀ _ (sub_pos.mpr ht.1).ne']
  have hlt : g₁ t < g₁ c := sub_neg.mp (hmul ▸ mul_neg_of_neg_of_pos hs_neg (sub_pos.mpr ht.1))
  simpa only [g₁, iteratedDerivWithin_one] using hlt.trans_le hg1c

private lemma four_neg_within_master {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 4 f (Icc a b)) (hfa : f a = 0) (hfb : f b = 0)
    (hd'a : 0 < derivWithin f (Icc a b) a) (hd''a : 0 ≤ iteratedDerivWithin 2 f (Icc a b) a)
    (h4 : ∀ t ∈ Ioo a b, iteratedDeriv 4 f t < 0) :
    (∀ t ∈ Ioo a b, 0 < f t) ∧ derivWithin f (Icc a b) b < 0 ∧
      (∃! τ : ℝ, τ ∈ Ioo a b ∧ deriv f τ = 0) ∧
      ∀ τ ∈ Ioo a b, deriv f τ = 0 →
        StrictMonoOn f (Icc a τ) ∧ StrictAntiOn f (Icc τ b) ∧ IsMaxOn f (Icc a b) τ ∧
          ∀ t ∈ Icc a b, t ≠ τ → f t < f τ :=
  unimodal_master hf.continuousOn hfa hfb
    (exists_derivWithin_Icc_eq_zero (m := 4) (by omega) hab hf hfa hfb) fun hτ h0 ↦ by
      refine ⟨fun t ht ↦ ?_, fun t ht ↦
        derivWithin_neg_right_four_neg hab hf hd'a hd''a h4 ⟨hτ.1, hτ.2.le⟩ h0.le ht⟩
      rcases eq_or_lt_of_le ht.1 with rfl | hat
      · exact hd'a
      · by_contra hle
        exact (derivWithin_neg_right_four_neg hab hf hd'a hd''a h4
          ⟨hat, ht.2.le.trans hτ.2.le⟩ (not_lt.mp hle) ⟨ht.2, hτ.2.le⟩).ne h0

/-- **Fourth-derivative concavity positivity (within-interval `Icc` form)**. -/
theorem pos_on_Ioo_of_iteratedDerivWithin_four_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 4 f (Icc a b)) (hfa : f a = 0) (hfb : f b = 0)
    (hd'a : 0 < derivWithin f (Icc a b) a) (hd''a : 0 ≤ iteratedDerivWithin 2 f (Icc a b) a)
    (h4 : ∀ t ∈ Ioo a b, iteratedDeriv 4 f t < 0) : ∀ t ∈ Ioo a b, 0 < f t :=
  (four_neg_within_master hab hf hfa hfb hd'a hd''a h4).1

private lemma iteratedDerivWithin_two_left_nonneg {f : ℝ → ℝ} {a b : ℝ} {s : Set ℝ}
    (hab : a < b) (hs : IsOpen s) (hsub : Icc a b ⊆ s) (hf : ContDiffOn ℝ 4 f s)
    (hd''a : 0 ≤ iteratedDeriv 2 f a) : 0 ≤ iteratedDerivWithin 2 f (Icc a b) a := by
  rwa [iteratedDerivWithin_Icc_eq_of_isOpen hab hs hsub (by norm_num) hf (left_mem_Icc.mpr hab.le)]

section FourNeg
variable {f : ℝ → ℝ} {a b : ℝ} {s : Set ℝ} (hab : a < b) (hs : IsOpen s) (hsub : Icc a b ⊆ s)
  (hf : ContDiffOn ℝ 4 f s) (hfa : f a = 0) (hfb : f b = 0) (hd'a : 0 < deriv f a)
  (hd''a : 0 ≤ iteratedDeriv 2 f a) (h4 : ∀ t ∈ Ioo a b, iteratedDeriv 4 f t < 0)
include hab hs hsub hf hfa hfb hd'a hd''a h4

/-- Unique interior critical point of `deriv f` on `(a, b)` for `C^4` functions on an open
superset `s`. -/
theorem existsUnique_deriv_eq_zero_Ioo_of_iteratedDeriv_four_neg :
    ∃! τ : ℝ, τ ∈ Ioo a b ∧ deriv f τ = 0 :=
  (four_neg_within_master hab (hf.mono hsub) hfa hfb (derivWithin_Icc_pos_left hab hd'a)
    (iteratedDerivWithin_two_left_nonneg hab hs hsub hf hd''a) h4).2.2.1

/-- Strict monotonicity on `[a, τ]` for `C^4` functions on an open superset `s`. -/
theorem strictMonoOn_Icc_of_iteratedDeriv_four_neg {τ : ℝ} (hτ : τ ∈ Ioo a b)
    (h0 : deriv f τ = 0) : StrictMonoOn f (Icc a τ) :=
  ((four_neg_within_master hab (hf.mono hsub) hfa hfb (derivWithin_Icc_pos_left hab hd'a)
    (iteratedDerivWithin_two_left_nonneg hab hs hsub hf hd''a) h4).2.2.2 τ hτ h0).1

/-- Strict antitonicity on `[τ, b]` for `C^4` functions on an open superset `s`. -/
theorem strictAntiOn_Icc_of_iteratedDeriv_four_neg {τ : ℝ} (hτ : τ ∈ Ioo a b)
    (h0 : deriv f τ = 0) : StrictAntiOn f (Icc τ b) :=
  ((four_neg_within_master hab (hf.mono hsub) hfa hfb (derivWithin_Icc_pos_left hab hd'a)
    (iteratedDerivWithin_two_left_nonneg hab hs hsub hf hd''a) h4).2.2.2 τ hτ h0).2.1

/-- Strict global maximizer characterization on `[a, b]` for `C^4` functions on `s`. -/
theorem isMaxOn_Icc_of_iteratedDeriv_four_neg {τ : ℝ} (hτ : τ ∈ Ioo a b)
    (h0 : deriv f τ = 0) : IsMaxOn f (Icc a b) τ ∧ ∀ t ∈ Icc a b, t ≠ τ → f t < f τ :=
  ((four_neg_within_master hab (hf.mono hsub) hfa hfb (derivWithin_Icc_pos_left hab hd'a)
    (iteratedDerivWithin_two_left_nonneg hab hs hsub hf hd''a) h4).2.2.2 τ hτ h0).2.2

/-- Strict negativity `deriv f b < 0` for `C^4` functions on an open superset `s`. -/
theorem deriv_right_neg_of_iteratedDeriv_four_neg : deriv f b < 0 := by
  have hb := (four_neg_within_master hab (hf.mono hsub) hfa hfb
    (derivWithin_Icc_pos_left hab hd'a)
    (iteratedDerivWithin_two_left_nonneg hab hs hsub hf hd''a) h4).2.1
  rwa [derivWithin_Icc_eq_of_isOpen hab hs hsub (by norm_num) hf (right_mem_Icc.mpr hab.le)] at hb

/-- **Fourth-derivative concavity positivity** for `C^4` functions on `s ⊇ [a, b]`. -/
theorem pos_on_Ioo_of_iteratedDeriv_four_neg : ∀ t ∈ Ioo a b, 0 < f t :=
  pos_on_Ioo_of_iteratedDerivWithin_four_neg hab (hf.mono hsub) hfa hfb
    (derivWithin_Icc_pos_left hab hd'a)
    (iteratedDerivWithin_two_left_nonneg hab hs hsub hf hd''a) h4

end FourNeg

/-- Global `ContDiff ℝ 4` fourth-derivative positivity and complete unimodality package. -/
theorem unimodal_of_contDiff_four_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContDiff ℝ 4 f)
    (hfa : f a = 0) (hfb : f b = 0) (hd'a : 0 < deriv f a) (hd''a : 0 ≤ iteratedDeriv 2 f a)
    (h4 : ∀ t ∈ Ioo a b, iteratedDeriv 4 f t < 0) :
    (∀ t ∈ Ioo a b, 0 < f t) ∧ StrictConcaveOn ℝ (Icc a b) (iteratedDeriv 2 f) ∧
      deriv f b < 0 ∧ (∃! τ : ℝ, τ ∈ Ioo a b ∧ deriv f τ = 0) ∧
      ∀ τ ∈ Ioo a b, deriv f τ = 0 →
        StrictMonoOn f (Icc a τ) ∧ StrictAntiOn f (Icc τ b) ∧ IsMaxOn f (Icc a b) τ ∧
          ∀ t ∈ Icc a b, t ≠ τ → f t < f τ :=
  let h := four_neg_within_master hab hf.contDiffOn hfa hfb
    (derivWithin_Icc_pos_left hab hd'a)
    (iteratedDerivWithin_two_left_nonneg hab isOpen_univ (subset_univ _) hf.contDiffOn hd''a) h4
  ⟨h.1, strictConcaveOn_iteratedDeriv_two_Icc_of_iteratedDeriv_four_neg hab isOpen_univ
      (subset_univ _) hf.contDiffOn h4,
    deriv_right_neg_of_iteratedDeriv_four_neg hab isOpen_univ (subset_univ _) hf.contDiffOn
      hfa hfb hd'a hd''a h4,
    h.2.2.1, h.2.2.2⟩

end HigherDerivPositivityCriteria

/-! ### 3. Non-Vacuity Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma deriv_poly4_eq (a₁ a₂ a₃ a₄ : ℝ) :
    deriv (fun t : ℝ ↦ a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4) =
      fun t : ℝ ↦ a₁ + 2 * a₂ * t + 3 * a₃ * t ^ 2 + 4 * a₄ * t ^ 3 := funext fun t ↦
  (((((hasDerivAt_id t).const_mul a₁).fun_add ((hasDerivAt_pow 2 t).const_mul a₂)).fun_add
    ((hasDerivAt_pow 3 t).const_mul a₃)).fun_add
    ((hasDerivAt_pow 4 t).const_mul a₄) |>.congr_deriv (by ring)).deriv

private lemma iteratedDeriv_two_poly4_eq (a₁ a₂ a₃ a₄ : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4) =
      fun t : ℝ ↦ 2 * a₂ + 6 * a₃ * t + 12 * a₄ * t ^ 2 := funext fun t ↦ by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_poly4_eq]
  exact (((((hasDerivAt_const t a₁).fun_add ((hasDerivAt_id t).const_mul (2 * a₂))).fun_add
    ((hasDerivAt_pow 2 t).const_mul (3 * a₃))).fun_add
    ((hasDerivAt_pow 3 t).const_mul (4 * a₄))).congr_deriv (by ring)).deriv

private lemma iteratedDeriv_three_poly4_eq (a₁ a₂ a₃ a₄ : ℝ) :
    iteratedDeriv 3 (fun t : ℝ ↦ a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4) =
      fun t : ℝ ↦ 6 * a₃ + 24 * a₄ * t := funext fun t ↦ by
  rw [iteratedDeriv_succ, iteratedDeriv_two_poly4_eq]
  exact (((hasDerivAt_const t (2 * a₂)).fun_add ((hasDerivAt_id t).const_mul (6 * a₃))).fun_add
    ((hasDerivAt_pow 2 t).const_mul (12 * a₄)) |>.congr_deriv (by ring)).deriv

private lemma iteratedDeriv_four_poly4_eq (a₁ a₂ a₃ a₄ t : ℝ) :
    iteratedDeriv 4 (fun s : ℝ ↦ a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3 + a₄ * s ^ 4) t = 24 * a₄ := by
  rw [iteratedDeriv_succ, iteratedDeriv_three_poly4_eq]
  exact (((hasDerivAt_const t (6 * a₃)).fun_add
    ((hasDerivAt_id t).const_mul (24 * a₄))).congr_deriv (by ring)).deriv

/-- Non-vacuity witness for `iteratedDeriv_intervalIntegral_rpow`: differentiating
`t ↦ ∫ x in (0 : ℝ)..1, (Real.exp x) ^ t` at `t = 0` yields `1 / 2`. -/
private theorem iteratedDeriv_intervalIntegral_exp_witness :
    iteratedDeriv 1 (fun t : ℝ ↦ ∫ x in (0 : ℝ)..1, (Real.exp x) ^ t) 0 = 1 / 2 := by
  have hlog : ∀ x : ℝ, (Real.exp x) ^ (0 : ℝ) * Real.log (Real.exp x) ^ 1 = x := fun x ↦ by
    simp [Real.rpow_zero, Real.log_exp]
  rw [iteratedDeriv_intervalIntegral_rpow (a := (0 : ℝ)) (b := 1)
      Real.continuous_exp.continuousOn (fun x _ ↦ Real.exp_pos x) 1 0,
    intervalIntegral.integral_congr (g := fun x ↦ x) fun x _ ↦ hlog x,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x ^ 2 / 2)
      (f' := fun x : ℝ ↦ x)
      (fun x _ ↦ ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring))
      (continuous_id.intervalIntegrable 0 1)]
  norm_num

/-- Non-vacuity witness for third-derivative positivity and unimodality: `2 * t - t ^ 2 - t ^ 3` on
`[0, 1]` satisfies `unimodal_of_contDiff_three_neg`. -/
private theorem pos_on_Ioo_three_witness :
    (∀ t ∈ Ioo (0 : ℝ) 1, 0 < 2 * t - t ^ 2 - t ^ 3) ∧
      deriv (fun t : ℝ ↦ 2 * t - t ^ 2 - t ^ 3) 1 < 0 ∧
      ∃! τ : ℝ, τ ∈ Ioo (0 : ℝ) 1 ∧ deriv (fun t : ℝ ↦ 2 * t - t ^ 2 - t ^ 3) τ = 0 := by
  let f : ℝ → ℝ := fun t ↦ 2 * t + (-1) * t ^ 2 + (-1) * t ^ 3 + 0 * t ^ 4
  have hfeq : f = fun t : ℝ ↦ 2 * t - t ^ 2 - t ^ 3 := funext fun t ↦ by ring
  have hu := unimodal_of_contDiff_three_neg (f := f) (a := (0 : ℝ)) (b := 1) zero_lt_one
    (by fun_prop) (by norm_num [f]) (by norm_num [f]) (by rw [deriv_poly4_eq]; norm_num)
    (fun t _ ↦ by rw [iteratedDeriv_three_poly4_eq]; norm_num)
  rw [hfeq] at hu; exact ⟨hu.1, hu.2.2.1, hu.2.2.2.1⟩

/-- Non-vacuity witness for fourth-derivative positivity and unimodality with borderline equality
`iteratedDeriv 2 f 0 = 0`: `t - t ^ 4` on `[0, 1]` satisfies `unimodal_of_contDiff_four_neg`. -/
private theorem pos_on_Ioo_four_witness :
    (∀ t ∈ Ioo (0 : ℝ) 1, 0 < t - t ^ 4) ∧ deriv (fun t : ℝ ↦ t - t ^ 4) 1 < 0 ∧
      ∃! τ : ℝ, τ ∈ Ioo (0 : ℝ) 1 ∧ deriv (fun t : ℝ ↦ t - t ^ 4) τ = 0 := by
  let f : ℝ → ℝ := fun t ↦ 1 * t + 0 * t ^ 2 + 0 * t ^ 3 + (-1) * t ^ 4
  have hfeq : f = fun t : ℝ ↦ t - t ^ 4 := funext fun t ↦ by ring
  have hu := unimodal_of_contDiff_four_neg (f := f) (a := (0 : ℝ)) (b := 1) zero_lt_one
    (by fun_prop) (by norm_num [f]) (by norm_num [f]) (by rw [deriv_poly4_eq]; norm_num)
    (by rw [iteratedDeriv_two_poly4_eq]; norm_num)
    (fun t _ ↦ by rw [iteratedDeriv_four_poly4_eq]; norm_num)
  rw [hfeq] at hu; exact ⟨hu.1, hu.2.2.1, hu.2.2.2.1⟩

/-- Sharpness counterexample showing positivity fails in the third-derivative criterion if
`0 < deriv f a` is dropped: `f t = -t * (1 - t) ^ 2` on `[0, 1]`. -/
private theorem not_pos_on_Ioo_without_deriv_pos_witness :
    ∃ f : ℝ → ℝ, ContDiff ℝ 3 f ∧ f 0 = 0 ∧ f 1 = 0 ∧ deriv f 0 ≤ 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, iteratedDeriv 3 f t < 0) ∧ ∃ t ∈ Ioo (0 : ℝ) 1, f t < 0 :=
  ⟨fun t ↦ (-1) * t + 2 * t ^ 2 + (-1) * t ^ 3 + 0 * t ^ 4, by fun_prop, by norm_num,
    by norm_num, by rw [deriv_poly4_eq]; norm_num,
    fun t _ ↦ by rw [iteratedDeriv_three_poly4_eq]; norm_num, 1 / 2, by norm_num, by norm_num⟩

/-- Sharpness counterexample showing positivity fails in the third-derivative criterion if
`iteratedDeriv 3 f < 0` is dropped: `f t = t * (t - 1) * (t - 1 / 2)` on `[0, 1]`. -/
private theorem not_pos_on_Ioo_without_iteratedDeriv_three_neg_witness :
    ∃ f : ℝ → ℝ, ContDiff ℝ 3 f ∧ f 0 = 0 ∧ f 1 = 0 ∧ 0 < deriv f 0 ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, f t < 0 :=
  ⟨fun t ↦ (1 / 2) * t + (-3 / 2) * t ^ 2 + 1 * t ^ 3 + 0 * t ^ 4, by fun_prop, by norm_num,
    by norm_num, by rw [deriv_poly4_eq]; norm_num, 3 / 4, by norm_num, by norm_num⟩

/-- Sharpness counterexample showing positivity fails in the fourth-derivative criterion if
`0 ≤ iteratedDeriv 2 f a` is dropped: `f t = t - 10 * t ^ 2 + 10 * t ^ 3 - t ^ 4` on `[0, 1]`. -/
private theorem not_pos_on_Ioo_without_iteratedDeriv_two_nonneg_witness :
    ∃ f : ℝ → ℝ, ContDiff ℝ 4 f ∧ f 0 = 0 ∧ f 1 = 0 ∧ 0 < deriv f 0 ∧
      iteratedDeriv 2 f 0 < 0 ∧ (∀ t ∈ Ioo (0 : ℝ) 1, iteratedDeriv 4 f t < 0) ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, f t < 0 :=
  ⟨fun t ↦ 1 * t + (-10) * t ^ 2 + 10 * t ^ 3 + (-1) * t ^ 4, by fun_prop, by norm_num,
    by norm_num, by rw [deriv_poly4_eq]; norm_num, by rw [iteratedDeriv_two_poly4_eq]; norm_num,
    fun t _ ↦ by rw [iteratedDeriv_four_poly4_eq]; norm_num, 1 / 2, by norm_num, by norm_num⟩

end Witnesses

end

end
