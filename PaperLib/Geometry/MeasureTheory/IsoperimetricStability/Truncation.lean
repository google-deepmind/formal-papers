/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Convex
public import TauCeti.Analysis.BoundedVariation.Isoperimetric.Basic
public import TauCeti.Analysis.BoundedVariation.Isoperimetric.Frontier
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.PowerGrowth
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.Probability.Quantile

/-!
# Concavity Deficit, Level-Cut Perimeter, Cube Truncation, and Median BV-Poincaré Bounds

Quantitative subadditive concavity bounds, smooth-transition level-cut perimeter inequalities,
coordinate-median cube truncation bounds, and bounded-smooth median Poincaré inequalities for sets
of finite perimeter in `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`).

## Main declarations

* `PaperLib.Geometry.MeasureTheory.two_sub_two_rpow_pos`,
  `PaperLib.Geometry.MeasureTheory.inv_natCast_le_two_sub_two_rpow`,
  `PaperLib.Geometry.MeasureTheory.one_div_two_sub_two_rpow_le_natCast`: positivity and `1 / n`
  lower bound for `2 - 2 ^ (((n : ℝ) - 1) / n)`.
* `PaperLib.Geometry.MeasureTheory.two_sub_two_rpow_mul_rpow_le`: concavity deficit inequality on
  `[0, 1 / 2]`.
* `PaperLib.Geometry.MeasureTheory.exists_integrable_perimeter_sublevel_add_superlevel_le`:
  smooth-transition cut-perimeter inequality along almost every level of a smooth function.
* `PaperLib.Geometry.MeasureTheory.exists_cube_truncation`: coordinate-median cube truncation of
  small-deficit sets.
* `PaperLib.Geometry.MeasureTheory.exists_median_setIntegral_abs_sub_le`,
  `PaperLib.Geometry.MeasureTheory.exists_median_setIntegral_abs_sub_le_of_isBounded`:
  bounded-smooth median BV-Poincaré inequalities on sets of finite positive volume and finite
  perimeter.

## References

* Vincenzo Amato, Luca Barbato, *On the stability of the annulus for the torsion of multiply
  connected domains*, arXiv:2506.07592 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter _root_.MeasureTheory Metric Module Set TauCeti TopologicalSpace TestFunction
open scoped ENNReal NNReal Topology ContDiff Distributions RealInnerProductSpace

namespace PaperLib.Geometry.MeasureTheory

/-! ### 1. Subadditivity concavity deficit and positive-gap bounds -/

section ConcavityDeficit

/-- For `2 ≤ n`, the subadditivity gap `2 - 2 ^ (((n : ℝ) - 1) / n)` is strictly positive. -/
theorem two_sub_two_rpow_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlt := Real.rpow_lt_rpow_of_exponent_lt one_lt_two ((div_lt_one hn0).2 (sub_one_lt _))
  rw [Real.rpow_one] at hlt; linarith

/-- For `2 ≤ n`, the subadditivity gap satisfies `(n : ℝ)⁻¹ ≤ 2 - 2 ^ (((n : ℝ) - 1) / n)`. -/
theorem inv_natCast_le_two_sub_two_rpow {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ)⁻¹ ≤ 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : (2 : ℝ) / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set x : ℝ := Real.log 2 / n
  have h1x : 0 < 1 + x := add_pos zero_lt_one (div_pos (by linarith) hn0)
  have hrpow : (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) = 2 * Real.exp (-x) := by
    have hsplit : ((n : ℝ) - 1) / (n : ℝ) = 1 + -(n : ℝ)⁻¹ := by field_simp [hn0.ne']; ring
    rw [hsplit, Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_def_of_pos zero_lt_two]
    congr 2; simp [x, div_eq_mul_inv]
  have halg : 2 * (1 - (1 + x)⁻¹) - (n : ℝ)⁻¹ =
      ((2 * (n : ℝ) - 1) * Real.log 2 - n) / ((n : ℝ) * (n + Real.log 2)) := by
    have hden2 : (n : ℝ) + Real.log 2 ≠ 0 := by linarith
    simp only [x]; field_simp [hn0.ne', h1x.ne', hden2]; ring
  have hrat : (n : ℝ)⁻¹ ≤ 2 * (1 - (1 + x)⁻¹) := sub_nonneg.1
    (halg ▸ div_nonneg (by nlinarith) (mul_nonneg hn0.le (by linarith)))
  have hexp := (Real.exp_neg x).trans_le (inv_anti₀ h1x (by linarith [Real.add_one_le_exp x]))
  rw [hrpow]; linarith

/-- For `2 ≤ n`, `1 / (2 - 2 ^ (((n : ℝ) - 1) / n)) ≤ n`. -/
theorem one_div_two_sub_two_rpow_le_natCast {n : ℕ} (hn : 2 ≤ n) :
    1 / (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ≤ (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  simpa only [one_div, inv_inv] using inv_anti₀ (inv_pos.2 hn0) (inv_natCast_le_two_sub_two_rpow hn)

/-- **Subadditivity concavity deficit inequality.** For `2 ≤ n` and `v ∈ [0, 1 / 2]`, with
isoperimetric exponent `θ = ((n : ℝ) - 1) / n`, `(2 - 2 ^ θ) * v ^ θ ≤ (1 - v) ^ θ + v ^ θ - 1`. -/
theorem two_sub_two_rpow_mul_rpow_le {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) (1 / 2)) :
    (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) * v ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      (1 - v) ^ (((n : ℝ) - 1) / (n : ℝ)) + v ^ (((n : ℝ) - 1) / (n : ℝ)) - 1 := by
  set θ : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hn0.le
  have hθ1 : θ ≤ 1 := (div_le_one hn0).2 (by linarith)
  have hb : 0 ≤ 2 * v := by linarith [hv.1]
  have hconc := (Real.concaveOn_rpow hθ0 hθ1).2 (mem_Ici.2 zero_le_one)
    (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)) (by linarith [hv.2] : 0 ≤ 1 - 2 * v) hb (by ring)
  have hcomb : (1 - 2 * v) • (1 : ℝ) + (2 * v) • (1 / 2 : ℝ) = 1 - v := by
    simp only [smul_eq_mul]; ring
  dsimp only at hconc; rw [hcomb, Real.one_rpow] at hconc; simp only [smul_eq_mul, mul_one] at hconc
  have h2v : 2 * v ≤ (2 : ℝ) ^ θ * v ^ θ := (Real.rpow_one (2 * v)).symm.trans_le
    ((Real.rpow_le_rpow_of_exponent_ge' hb (by linarith [hv.2]) hθ0 hθ1).trans_eq
      (Real.mul_rpow zero_le_two hv.1))
  have h2θ1 : 0 ≤ (2 : ℝ) ^ θ - 1 := by
    have := Real.rpow_le_rpow zero_le_one one_le_two hθ0; rw [Real.one_rpow] at this; linarith
  have hhalf : (2 : ℝ) ^ θ * (1 / 2 : ℝ) ^ θ = 1 := by
    rw [← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
  have hv_term : (2 * v) * (((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ θ) ≤ ((2 : ℝ) ^ θ - 1) * v ^ θ :=
    (mul_le_mul_of_nonneg_right h2v (mul_nonneg h2θ1 (Real.rpow_nonneg (by norm_num) θ))).trans_eq
      (by linear_combination ((2 : ℝ) ^ θ - 1) * v ^ θ * hhalf)
  have hsum : 1 ≤ (1 - v) ^ θ + ((2 : ℝ) ^ θ - 1) * v ^ θ :=
    (by linear_combination -(2 * v) * hhalf : (1 : ℝ) =
      ((1 - 2 * v) + (2 * v) * (1 / 2 : ℝ) ^ θ) +
        (2 * v) * (((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ θ)).trans_le (add_le_add hconc hv_term)
  linarith

end ConcavityDeficit

/-! ### 2. Smooth-transition sublevel and superlevel cut-perimeter inequality -/

section LevelCutPerimeter

private lemma measureReal_sublevel_add_superlevel {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : NullMeasurableSet s μ) (hμs : μ s < ⊤) {f : α → ℝ} (hf : Measurable f)
    (t : ℝ) : μ.real (s ∩ {x | f x ≤ t}) + μ.real (s ∩ {x | t < f x}) = μ.real s := by
  have hunion : (s ∩ {x | f x ≤ t}) ∪ (s ∩ {x | t < f x}) = s := by
    ext x; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hxs ↦ (le_or_gt (f x) t).imp (fun h ↦ ⟨hxs, h⟩) (fun h ↦ ⟨hxs, h⟩)⟩
  have hdisj := disjoint_left.2 fun x (hx₁ : x ∈ s ∩ {x | f x ≤ t}) (hx₂ : x ∈ s ∩ {x | t < f x}) ↦
    (not_lt_of_ge (show f x ≤ t from hx₁.2)) hx₂.2
  rw [← measureReal_union₀ (hs.inter (measurableSet_lt measurable_const hf).nullMeasurableSet)
    hdisj.aedisjoint ((measure_mono inter_subset_left).trans_lt hμs).ne
    ((measure_mono inter_subset_left).trans_lt hμs).ne, hunion]

section SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def levelCutKernel (g : E → ℝ) (k : ℕ) (t : ℝ) (x : E) : ℝ :=
  2 * (((k : ℝ) + 1) * deriv Real.smoothTransition (((k : ℝ) + 1) * (g x - t))) * ‖fderiv ℝ g x‖

private lemma levelCutKernel_nonneg (g : E → ℝ) (k : ℕ) (t : ℝ) (x : E) :
    0 ≤ levelCutKernel g k t x :=
  mul_nonneg (mul_nonneg zero_le_two
    (mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg)) (norm_nonneg _)

private lemma continuous_levelCutKernel_uncurry {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    Continuous (fun p : ℝ × E ↦ levelCutKernel g k p.1 p.2) := by
  unfold levelCutKernel
  have hd := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  exact (continuous_const.mul (continuous_const.mul (hd.comp
    (continuous_const.mul ((hg.continuous.comp continuous_snd).sub continuous_fst))))).mul
    (((hg.continuous_fderiv (by simp)).norm).comp continuous_snd)

private lemma exists_smooth_level_interpolation [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (t : ℝ) {φ ψ : 𝓓((⊤ : Opens E), E)} (hφ : ∀ x, ‖φ x‖ ≤ 1)
    (hψ : ∀ x, ‖ψ x‖ ≤ 1) (k : ℕ) :
    let β : E → ℝ := fun x ↦ Real.smoothTransition (((k : ℝ) + 1) * (g x - t))
    ∃ Θ : 𝓓((⊤ : Opens E), E), (∀ x, ‖Θ x‖ ≤ 1) ∧
      ∀ x, (1 - β x) * divergenceCLM φ x + β x * divergenceCLM ψ x ≤
        divergenceCLM Θ x + levelCutKernel g k t x := by
  intro β
  have hg_top : ContDiff ℝ (⊤ : ℕ∞) g := hg
  have hβ_sm : ContDiff ℝ (⊤ : ℕ∞) β :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (hg_top.sub contDiff_const))
  set χ : 𝓓((⊤ : Opens E), E) := ψ - φ
  let Θ : 𝓓((⊤ : Opens E), E) := φ + smulLeftCLM (⊤ : Opens E) E ⊤ β χ
  refine ⟨Θ, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hΘx : Θ x = (1 - β x) • φ x + β x • ψ x := by
      simp only [Θ, _root_.add_apply, smulLeftCLM_apply hβ_sm]
      change φ x + β x • (ψ x - φ x) = (1 - β x) • φ x + β x • ψ x; module
    rw [hΘx, ← mem_closedBall_zero_iff]
    exact convex_closedBall (0 : E) 1 (mem_closedBall_zero_iff.2 (hφ x))
      (mem_closedBall_zero_iff.2 (hψ x)) (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg _) (sub_add_cancel 1 (β x))
  · have hg' := (hg.differentiable (by simp) x).hasFDerivAt
    have haff : HasFDerivAt (fun y ↦ ((k : ℝ) + 1) * (g y - t))
        (((k : ℝ) + 1) • fderiv ℝ g x) x := by
      simpa using (hg'.sub_const t).const_mul ((k : ℝ) + 1)
    have hβd : HasFDerivAt β
        (deriv Real.smoothTransition (((k : ℝ) + 1) * (g x - t)) • (((k : ℝ) + 1) • fderiv ℝ g x))
        x := haff.smoothTransition
    have hdiv : divergenceCLM Θ x = (1 - β x) * divergenceCLM φ x + β x * divergenceCLM ψ x +
        fderiv ℝ β x (ψ x - φ x) := by
      simp only [Θ, map_add, _root_.add_apply]
      rw [divergenceCLM_apply (smulLeftCLM (⊤ : Opens E) E ⊤ β χ), smulLeftCLM_apply hβ_sm]
      change divergenceCLM φ x + LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ β y • χ y) x : E →ₗ[ℝ] E) =
        _
      rw [trace_fderiv_smul hβd.differentiableAt (χ.contDiff.differentiable (by simp) x),
        ← divergenceCLM_apply]
      simp only [χ, map_sub, _root_.sub_apply]; ring
    have hw0 : 0 ≤ ((k : ℝ) + 1) * deriv Real.smoothTransition (((k : ℝ) + 1) * (g x - t)) :=
      mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg
    have herr : |fderiv ℝ β x (ψ x - φ x)| ≤ levelCutKernel g k t x := by
      rw [hβd.fderiv, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        mul_comm (deriv _ _) ((k : ℝ) + 1), abs_mul, abs_of_nonneg hw0]
      unfold levelCutKernel
      have hop : |fderiv ℝ g x (ψ x - φ x)| ≤ ‖fderiv ℝ g x‖ * 2 :=
        (Real.norm_eq_abs _).symm.trans_le (((fderiv ℝ g x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
            ((add_le_add (hψ x) (hφ x)).trans_eq (by norm_num))) (norm_nonneg _)))
      exact (mul_le_mul_of_nonneg_left hop hw0).trans_eq (by ring)
    linarith [neg_abs_le (fderiv ℝ β x (ψ x - φ x))]

end SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrableOn_levelCutKernel {s : Set E} {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hint : IntegrableOn (fun x ↦ ‖fderiv ℝ g x‖) s volume) (k : ℕ) (t : ℝ) :
    IntegrableOn (levelCutKernel g k t) s volume := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hcont : Continuous (levelCutKernel g k t) :=
    (continuous_levelCutKernel_uncurry hg k).comp (continuous_const.prodMk continuous_id)
  refine (hint.const_mul (2 * (((k : ℝ) + 1) * L))).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (levelCutKernel_nonneg g k t x)]
  have hd := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    (hL (((k : ℝ) + 1) * (g x - t))))
  unfold levelCutKernel
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd (by positivity)) zero_le_two) (norm_nonneg _)).trans_eq (by ring)

private lemma perimeter_setOf_le_add_perimeter_setOf_gt_le {s : Set E}
    (hs : NullMeasurableSet s volume) (hPs : perimeter volume ⊤ s < ⊤) {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (hint : IntegrableOn (fun x ↦ ‖fderiv ℝ g x‖) s volume) (t : ℝ) :
    perimeter volume ⊤ (s ∩ {x | g x ≤ t}) + perimeter volume ⊤ (s ∩ {x | t < g x}) ≤
      perimeter volume ⊤ s +
        liminf (fun k : ℕ ↦ ENNReal.ofReal (∫ x in s, levelCutKernel g k t x)) atTop := by
  have hmeas_le : MeasurableSet {x | g x ≤ t} :=
    measurableSet_le hg.continuous.measurable measurable_const
  have hmeas_gt : MeasurableSet {x | t < g x} :=
    measurableSet_lt measurable_const hg.continuous.measurable
  rw [perimeter_eq_iSup (hs.inter hmeas_le.nullMeasurableSet),
    perimeter_eq_iSup (hs.inter hmeas_gt.nullMeasurableSet)]
  simp only [iSup_subtype']
  have : Nonempty {φ : 𝓓((⊤ : Opens E), E) // ∀ x, ‖φ x‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  refine ENNReal.iSup_add_iSup_le fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ ?_
  wlog hφ0 : 0 ≤ ∫ x in s ∩ {x | g x ≤ t}, divergenceCLM φ x generalizing φ with Hφ
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hφ0), zero_add]; simpa using Hφ 0 (by simp) (by simp)
  wlog hψ0 : 0 ≤ ∫ x in s ∩ {x | t < g x}, divergenceCLM ψ x generalizing ψ with Hψ
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hψ0), add_zero]; simpa using Hψ 0 (by simp) (by simp)
  rw [← ENNReal.ofReal_add hφ0 hψ0]
  let β : ℕ → E → ℝ := fun k x ↦ Real.smoothTransition (((k : ℝ) + 1) * (g x - t))
  have hβ_cont (k : ℕ) : Continuous (β k) :=
    Real.smoothTransition.continuous.comp
      (continuous_const.mul (hg.continuous.sub continuous_const))
  have hα_cont (k : ℕ) : Continuous (fun x ↦ 1 - β k x) := continuous_const.sub (hβ_cont k)
  have hint_test (ζ : 𝓓((⊤ : Opens E), ℝ)) : Integrable (ζ : E → ℝ) volume :=
    ζ.continuous.integrable_of_hasCompactSupport ζ.hasCompactSupport
  have hstep (k : ℕ) :
      ∫ x in s, ((1 - β k x) * divergenceCLM φ x + β k x * divergenceCLM ψ x) ≤
        (perimeter volume ⊤ s).toReal + ∫ x in s, levelCutKernel g k t x := by
    obtain ⟨Θ, hΘ_norm, hdiv_pt⟩ := exists_smooth_level_interpolation hg t hφ hψ k
    have hpair : ENNReal.ofReal (∫ x in s, divergenceCLM Θ x) ≤ perimeter volume ⊤ s := by
      rw [perimeter_eq_iSup hs]
      exact le_iSup₂_of_le (f := fun (ζ : 𝓓((⊤ : Opens E), E)) (hζ : ∀ x, ‖ζ x‖ ≤ 1) ↦
        ENNReal.ofReal (∫ x in s, divergenceCLM ζ x)) Θ hΘ_norm le_rfl
    have hpair_real : ∫ x in s, divergenceCLM Θ x ≤ (perimeter volume ⊤ s).toReal := by
      rcases le_total 0 (∫ x in s, divergenceCLM Θ x) with h0 | h0
      · exact (ENNReal.ofReal_le_iff_le_toReal hPs.ne).1 hpair
      · exact h0.trans ENNReal.toReal_nonneg
    have h1 := (hint_test (divergenceCLM φ)).bdd_mul (hα_cont k).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
        exact sub_le_self _ (Real.smoothTransition.nonneg _))
    have h2 := (hint_test (divergenceCLM ψ)).bdd_mul (hβ_cont k).aestronglyMeasurable
      (.of_forall fun x ↦ Real.smoothTransition.abs_le_one _)
    have hker_k := integrableOn_levelCutKernel hg hint k t
    exact (setIntegral_mono (h1.add h2).integrableOn
      ((hint_test (divergenceCLM Θ)).integrableOn.add hker_k) hdiv_pt).trans
      ((integral_add (hint_test (divergenceCLM Θ)).integrableOn hker_k).trans_le (by gcongr))
  set target : E → ℝ := fun x ↦
    {x | g x ≤ t}.indicator (divergenceCLM φ) x + {x | t < g x}.indicator (divergenceCLM ψ) x
  have hlim : Tendsto (fun k : ℕ ↦
      ∫ x in s, ((1 - β k x) * divergenceCLM φ x + β k x * divergenceCLM ψ x))
      atTop (𝓝 (∫ x in s, target x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |divergenceCLM φ x| + |divergenceCLM ψ x|)
      (fun k ↦ (((hα_cont k).mul (divergenceCLM φ).continuous).add
        ((hβ_cont k).mul (divergenceCLM ψ).continuous)).aestronglyMeasurable)
      (((hint_test (divergenceCLM φ)).abs.add (hint_test (divergenceCLM ψ)).abs).integrableOn)
      (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
        exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (Real.smoothTransition.nonneg _))
      · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
    · rcases le_or_gt (g x) t with hxt | hxt
      · refine tendsto_const_nhds.congr fun k ↦ ?_
        have hβ0 : β k x = 0 := Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hxt))
        simp [hβ0, target, hxt, not_lt.2 hxt]
      · have hlin := Tendsto.atTop_mul_const (sub_pos.2 hxt)
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        exact tendsto_const_nhds.congr' ((hlin.eventually_ge_atTop 1).mono fun k hk ↦ by
          simp [β, target, hxt, not_le.2 hxt, Real.smoothTransition.one_of_one_le hk])
  have hsplit : ∫ x in s, target x = (∫ x in s ∩ {x | g x ≤ t}, divergenceCLM φ x) +
      ∫ x in s ∩ {x | t < g x}, divergenceCLM ψ x := by
    simp only [target]
    rw [integral_add ((hint_test _).indicator hmeas_le).integrableOn
      ((hint_test _).indicator hmeas_gt).integrableOn,
      setIntegral_indicator hmeas_le, setIntegral_indicator hmeas_gt]
  rw [← hsplit]
  have hev_le (k : ℕ) := (ENNReal.ofReal_le_ofReal (hstep k)).trans_eq
    (by rw [ENNReal.ofReal_add ENNReal.toReal_nonneg
          (setIntegral_nonneg_of_ae_restrict (.of_forall fun x ↦ levelCutKernel_nonneg g k t x)),
        ENNReal.ofReal_toReal hPs.ne])
  exact (ENNReal.tendsto_ofReal hlim).liminf_eq.symm.trans_le
    ((liminf_le_liminf (.of_forall hev_le)).trans_eq
      (Monotone.map_limsInf_of_continuousAt
        (F := atTop.map fun k : ℕ ↦ ENNReal.ofReal (∫ x in s, levelCutKernel g k t x))
        (f := fun x : ℝ≥0∞ ↦ perimeter volume ⊤ s + x) (fun _ _ h ↦ add_le_add_right h _)
        (continuous_const_add (perimeter volume ⊤ s)).continuousAt
        (by isBoundedDefault) (by isBoundedDefault)).symm)

/-- **Smooth-transition sublevel and superlevel cut-perimeter inequality.** Let `s ⊆ E` be a
null-measurable set with `perimeter volume ⊤ s < ⊤`, and let `g : E → ℝ` be smooth
(`ContDiff ℝ ∞ g`) with `IntegrableOn (fun x ↦ ‖fderiv ℝ g x‖) s volume`. Then there exists a
measurable nonnegative `m : ℝ → ℝ` with `Integrable m volume` and
`∫ t, m t ≤ 2 * ∫ x in s, ‖fderiv ℝ g x‖` such that for almost every `t : ℝ`, both
`s ∩ {x | g x ≤ t}` and `s ∩ {x | t < g x}` have finite perimeter and
`(P(s ∩ {g ≤ t})).toReal + (P(s ∩ {t < g})).toReal ≤ (P(s)).toReal + m t`. -/
theorem exists_integrable_perimeter_sublevel_add_superlevel_le {s : Set E}
    (hs : NullMeasurableSet s volume) (hPs : perimeter volume ⊤ s < ⊤)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hint : IntegrableOn (fun x ↦ ‖fderiv ℝ g x‖) s volume) :
    ∃ m : ℝ → ℝ, Measurable m ∧ (∀ t, 0 ≤ m t) ∧ Integrable m volume ∧
      ∫ t, m t ≤ 2 * ∫ x in s, ‖fderiv ℝ g x‖ ∧
      ∀ᵐ t : ℝ, perimeter volume ⊤ (s ∩ {x | g x ≤ t}) < ⊤ ∧
        perimeter volume ⊤ (s ∩ {x | t < g x}) < ⊤ ∧
        (perimeter volume ⊤ (s ∩ {x | g x ≤ t})).toReal +
          (perimeter volume ⊤ (s ∩ {x | t < g x})).toReal ≤
          (perimeter volume ⊤ s).toReal + m t := by
  set s' : Set E := toMeasurable volume s
  have hs_ae : s =ᵐ[volume] s' := hs.toMeasurable_ae_eq.symm
  let F : ℕ → ℝ → ℝ≥0∞ := fun k t ↦ ∫⁻ x in s', ENNReal.ofReal (levelCutKernel g k t x)
  have hF_eq (k : ℕ) (t : ℝ) : ENNReal.ofReal (∫ x in s, levelCutKernel g k t x) = F k t := by
    rw [setIntegral_congr_set hs_ae,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_levelCutKernel hg
        (hint.congr_set_ae hs_ae.symm) k t) (.of_forall fun x ↦ levelCutKernel_nonneg g k t x)]
  have hjoint_meas (k : ℕ) :
      Measurable (fun p : ℝ × E ↦ ENNReal.ofReal (levelCutKernel g k p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (continuous_levelCutKernel_uncurry hg k).measurable
  have hF_meas (k : ℕ) : Measurable (F k) := (hjoint_meas k).lintegral_prod_right'
  have hF_lintegral (k : ℕ) : ∫⁻ t, F k t = 2 * ∫⁻ x in s, ENNReal.ofReal ‖fderiv ℝ g x‖ := by
    dsimp only [F]
    rw [lintegral_lintegral_swap (hjoint_meas k).aemeasurable,
      Measure.restrict_congr_set hs_ae.symm]
    have hslice (x : E) : (∫⁻ t : ℝ, ENNReal.ofReal (levelCutKernel g k t x)) =
        2 * ENNReal.ofReal ‖fderiv ℝ g x‖ := by
      have hc : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hrew (t : ℝ) : ENNReal.ofReal (levelCutKernel g k t x) =
          (2 * ENNReal.ofReal ‖fderiv ℝ g x‖) * ENNReal.ofReal
            (((k : ℝ) + 1) * deriv Real.smoothTransition (((k : ℝ) + 1) * (g x - t))) := by
        unfold levelCutKernel
        rw [ENNReal.ofReal_mul (mul_nonneg zero_le_two
          (mul_nonneg hc.le Real.smoothTransition.monotone.deriv_nonneg)),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        ring
      simp_rw [hrew]
      have hd_meas := ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).measurable
      have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (((k : ℝ) + 1) *
          deriv Real.smoothTransition (((k : ℝ) + 1) * (g x - t)))) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul
          (hd_meas.comp (measurable_const.mul (measurable_const.sub measurable_id))))
      rw [lintegral_const_mul (2 * ENNReal.ofReal ‖fderiv ℝ g x‖) hm,
        Real.smoothTransition.lintegral_ofReal_mul_deriv _ hc, mul_one]
    simp_rw [hslice]
    exact lintegral_const_mul (2 : ℝ≥0∞)
      (ENNReal.measurable_ofReal.comp ((hg.continuous_fderiv (by simp)).norm).measurable)
  let M : ℝ → ℝ≥0∞ := fun t ↦ liminf (fun k : ℕ ↦ F k t) atTop
  have hM_meas : Measurable M := Measurable.liminf hF_meas
  have hgrad_fin : ∫⁻ x in s, ENNReal.ofReal ‖fderiv ℝ g x‖ < ⊤ :=
    (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ norm_nonneg _)).symm ▸
      ENNReal.ofReal_lt_top
  have hM_lint : ∫⁻ t, M t ≤ 2 * ∫⁻ x in s, ENNReal.ofReal ‖fderiv ℝ g x‖ :=
    (lintegral_liminf_le hF_meas).trans_eq (by simp_rw [hF_lintegral]; exact liminf_const _)
  have hM_lt_top : ∫⁻ t, M t < ⊤ :=
    hM_lint.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hgrad_fin)
  let m : ℝ → ℝ := fun t ↦ (M t).toReal
  have hm_int : Integrable m volume :=
    integrable_toReal_of_lintegral_ne_top hM_meas.aemeasurable hM_lt_top.ne
  have hm_bound : ∫ t, m t ≤ 2 * ∫ x in s, ‖fderiv ℝ g x‖ := by
    have hlhs : ENNReal.ofReal (∫ t, m t) = ∫⁻ t, M t :=
      (ofReal_integral_eq_lintegral_ofReal hm_int (.of_forall fun _ ↦ ENNReal.toReal_nonneg)).trans
        (lintegral_congr_ae ((ae_lt_top hM_meas hM_lt_top.ne).mono fun _ ht ↦
          ENNReal.ofReal_toReal ht.ne))
    have hrhs : ENNReal.ofReal (2 * ∫ x in s, ‖fderiv ℝ g x‖) =
        2 * ∫⁻ x in s, ENNReal.ofReal ‖fderiv ℝ g x‖ := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ norm_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two
      (setIntegral_nonneg_of_ae_restrict (.of_forall fun _ ↦ norm_nonneg _)))).1
      (hlhs ▸ hrhs ▸ hM_lint)
  refine ⟨m, hM_meas.ennreal_toReal, fun _ ↦ ENNReal.toReal_nonneg, hm_int, hm_bound, ?_⟩
  filter_upwards [ae_lt_top hM_meas hM_lt_top.ne] with t ht_fin
  have hcut := perimeter_setOf_le_add_perimeter_setOf_gt_le hs hPs hg hint t
  simp_rw [hF_eq] at hcut
  have hrhs_fin : perimeter volume ⊤ s + M t < ⊤ := ENNReal.add_lt_top.2 ⟨hPs, ht_fin⟩
  have hlt1 := (le_self_add.trans hcut).trans_lt hrhs_fin
  have hlt2 := (le_add_self.trans hcut).trans_lt hrhs_fin
  refine ⟨hlt1, hlt2, ?_⟩
  rw [← ENNReal.toReal_add hlt1.ne hlt2.ne, ← ENNReal.toReal_add hPs.ne ht_fin.ne]
  exact ENNReal.toReal_mono hrhs_fin.ne hcut

end LevelCutPerimeter

/-! ### 3. Coordinate-median cube truncation -/

section CubeTruncation

private lemma mul_rpow_volume_real_le_perimeter_toReal {n : ℕ} (hn : 2 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : NullMeasurableSet A volume)
    (hA_lt : volume A < ⊤) (hPA : perimeter volume ⊤ A < ⊤) :
    (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ (n : ℝ)⁻¹ *
        volume.real A ^ (((n : ℝ) - 1) / (n : ℝ)) ≤ (perimeter volume ⊤ A).toReal := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rcases eq_or_ne (volume A) 0 with h0 | h0
  · have hθ_pos : (0 : ℝ) < ((n : ℝ) - 1) / (n : ℝ) := div_pos (by linarith) hn0
    have hr0 : volume.real A = 0 := by simp [measureReal_def, h0]
    rw [hr0, Real.zero_rpow hθ_pos.ne', mul_zero]; exact ENNReal.toReal_nonneg
  · have h := hA.mul_volume_real_rpow_mul_le_perimeter_toReal hA_lt.ne h0 hPA.ne
    have hθ_eq : 1 - (n : ℝ)⁻¹ = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn0.ne']
    rwa [finrank_euclideanSpace_fin, hθ_eq] at h

private lemma quantile_half_measureReal_lt_gt_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : Set α} (hA : NullMeasurableSet A μ) (hA_pos : 0 < μ A) (hA_lt : μ A < ⊤)
    {f : α → ℝ} (hf : Measurable f) :
    let q : ℝ := (((μ A)⁻¹ • μ.restrict A).map f).quantile (1 / 2)
    μ.real {x ∈ A | f x < q} ≤ μ.real A / 2 ∧ μ.real {x ∈ A | q < f x} ≤ μ.real A / 2 ∧
      ∀ {a b : ℝ}, (∀ x ∈ A, f x ∈ Icc a b) → q ∈ Icc a b := by
  intro q
  set ν : Measure ℝ := ((μ A)⁻¹ • μ.restrict A).map f
  have : IsProbabilityMeasure ((μ A)⁻¹ • μ.restrict A) :=
    ⟨by simp [ENNReal.inv_mul_cancel hA_pos.ne' hA_lt.ne]⟩
  have : IsProbabilityMeasure ν := inferInstance
  have hV_pos : 0 < μ.real A := ENNReal.toReal_pos hA_pos.ne' hA_lt.ne
  have hlt_bound : μ.real {x ∈ A | f x < q} ≤ μ.real A / 2 := by
    have hlt := ν.measureReal_Iio_quantile_le (t := 1 / 2) (by norm_num)
    rw [measureReal_def, Measure.map_apply hf measurableSet_Iio, smul_apply,
      Measure.restrict_apply (measurableSet_Iio.preimage hf), smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
      show f ⁻¹' Iio q ∩ A = {x ∈ A | f x < q} by ext x; simp [and_comm]] at hlt
    have hmul := mul_le_mul_of_nonneg_left hlt hV_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul] at hmul; linarith
  have hgt_bound : μ.real {x ∈ A | q < f x} ≤ μ.real A / 2 := by
    have hcdf := ν.le_cdf_quantile (t := 1 / 2) (by norm_num)
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.map_apply hf measurableSet_Iic,
      smul_apply, Measure.restrict_apply (measurableSet_Iic.preimage hf), smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
      show f ⁻¹' Iic q ∩ A = A ∩ {x | f x ≤ q} by ext x; simp [and_comm]] at hcdf
    have hmul := mul_le_mul_of_nonneg_left hcdf hV_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul] at hmul
    have hsum := measureReal_sublevel_add_superlevel hA hA_lt hf q
    rw [show A ∩ {x | q < f x} = {x ∈ A | q < f x} from rfl] at hsum; linarith
  exact ⟨hlt_bound, hgt_bound, fun hab ↦ ordConnected_Icc.quantile_mem
    ((ae_map_iff hf.aemeasurable measurableSet_Icc).2
      (Measure.ae_smul_measure ((ae_restrict_mem₀ hA).mono hab) _)) (by norm_num) (by norm_num)⟩

private lemma min_volume_real_sublevel_superlevel_le {n : ℕ} (hn : 2 ≤ n)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : NullMeasurableSet F volume)
    (hF_pos : 0 < volume F) (hF_lt : volume F < ⊤) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Measurable g) {t m_t : ℝ} (hP_sub : perimeter volume ⊤ (F ∩ {x | g x ≤ t}) < ⊤)
    (hP_sup : perimeter volume ⊤ (F ∩ {x | t < g x}) < ⊤)
    (hP_cut : (perimeter volume ⊤ (F ∩ {x | g x ≤ t})).toReal +
        (perimeter volume ⊤ (F ∩ {x | t < g x})).toReal ≤ (perimeter volume ⊤ F).toReal + m_t) :
    let ω_n := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let V := volume.real F
    let δ_F := (perimeter volume ⊤ F).toReal /
      ((n : ℝ) * ω_n ^ (n : ℝ)⁻¹ * V ^ (((n : ℝ) - 1) / (n : ℝ))) - 1
    let θ := ((n : ℝ) - 1) / (n : ℝ)
    let w_t := min (volume.real (F ∩ {x | g x ≤ t})) (volume.real (F ∩ {x | t < g x}))
    (n : ℝ) * ω_n ^ (n : ℝ)⁻¹ * V ^ θ * ((2 - (2 : ℝ) ^ θ) * (w_t / V) ^ θ) ≤
        (n : ℝ) * ω_n ^ (n : ℝ)⁻¹ * V ^ θ * max 0 δ_F + m_t ∧
      w_t ≤ (1 / (2 - (2 : ℝ) ^ θ)) *
        (V * max 0 δ_F + (1 / ((n : ℝ) * ω_n ^ (n : ℝ)⁻¹)) * V ^ (n : ℝ)⁻¹ * m_t) := by
  intro ω_n V δ_F θ w_t
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne'
    measure_ball_lt_top.ne
  have hV_pos : 0 < V := ENNReal.toReal_pos hF_pos.ne' hF_lt.ne
  set γ : ℝ := 2 - (2 : ℝ) ^ θ
  have hγ_pos : 0 < γ := two_sub_two_rpow_pos hn
  set C_iso : ℝ := (n : ℝ) * ω_n ^ (n : ℝ)⁻¹
  have hC_pos : 0 < C_iso := mul_pos hn0 (Real.rpow_pos_of_pos hω_pos _)
  have hprod_V : V ^ (n : ℝ)⁻¹ * V ^ θ = V := by
    rw [← Real.rpow_add hV_pos]
    have : (n : ℝ)⁻¹ + θ = 1 := by simp only [θ]; field_simp [hn0.ne']; ring
    rw [this, Real.rpow_one]
  set s₁ : Set (EuclideanSpace ℝ (Fin n)) := F ∩ {x | g x ≤ t}
  set s₂ : Set (EuclideanSpace ℝ (Fin n)) := F ∩ {x | t < g x}
  have hiso₁ := mul_rpow_volume_real_le_perimeter_toReal hn
    (hF.inter (measurableSet_le hg measurable_const).nullMeasurableSet)
    ((measure_mono inter_subset_left).trans_lt hF_lt) hP_sub
  have hiso₂ := mul_rpow_volume_real_le_perimeter_toReal hn
    (hF.inter (measurableSet_lt measurable_const hg).nullMeasurableSet)
    ((measure_mono inter_subset_left).trans_lt hF_lt) hP_sup
  have hsum_V : volume.real s₁ + volume.real s₂ = V :=
    measureReal_sublevel_add_superlevel hF hF_lt hg t
  set v : ℝ := w_t / V
  have hv_mem : v ∈ Icc (0 : ℝ) (1 / 2) := ⟨div_nonneg
    (le_min measureReal_nonneg measureReal_nonneg) hV_pos.le, (div_le_iff₀ hV_pos).2
      (by linarith [show w_t ≤ volume.real s₁ from min_le_left _ _,
        show w_t ≤ volume.real s₂ from min_le_right _ _])⟩
  have hsum_rpow : (1 - v) ^ θ + v ^ θ =
      (volume.real s₁ / V) ^ θ + (volume.real s₂ / V) ^ θ := by
    rcases le_total (volume.real s₁) (volume.real s₂) with hle | hle
    · have hw_eq : w_t = volume.real s₁ := min_eq_left hle
      have h1v : 1 - v = volume.real s₂ / V := by
        dsimp only [v]; rw [hw_eq]; field_simp [hV_pos.ne']; linarith
      rw [h1v, add_comm]; simp [v, hw_eq]
    · have hw_eq : w_t = volume.real s₂ := min_eq_right hle
      have h1v : 1 - v = volume.real s₁ / V := by
        dsimp only [v]; rw [hw_eq]; field_simp [hV_pos.ne']; linarith
      rw [h1v]; simp [v, hw_eq]
  have hconc := two_sub_two_rpow_mul_rpow_le hn hv_mem
  have hCV_pos : 0 < C_iso * V ^ θ := mul_pos hC_pos (Real.rpow_pos_of_pos hV_pos θ)
  have hPF_le : (perimeter volume ⊤ F).toReal ≤ C_iso * V ^ θ * (1 + max 0 δ_F) := by
    have hPF_eq : (perimeter volume ⊤ F).toReal = C_iso * V ^ θ * (1 + δ_F) := by
      dsimp only [δ_F, C_iso]; field_simp [hCV_pos.ne']; ring
    exact hPF_eq.trans_le (mul_le_mul_of_nonneg_left (add_le_add_right (le_max_right 0 δ_F) 1)
      hCV_pos.le)
  have hscale : C_iso * V ^ θ * ((volume.real s₁ / V) ^ θ + (volume.real s₂ / V) ^ θ) =
      C_iso * volume.real s₁ ^ θ + C_iso * volume.real s₂ ^ θ := by
    rw [Real.div_rpow measureReal_nonneg hV_pos.le, Real.div_rpow measureReal_nonneg hV_pos.le]
    field_simp [(Real.rpow_pos_of_pos hV_pos θ).ne']
  have hrpow_ineq : C_iso * V ^ θ * (γ * v ^ θ) ≤ C_iso * V ^ θ * max 0 δ_F + m_t := by
    have h2 := mul_le_mul_of_nonneg_left (hsum_rpow ▸ hconc) hCV_pos.le
    linarith [(add_le_add hiso₁ hiso₂).trans hP_cut]
  refine ⟨hrpow_ineq, ?_⟩
  have hv_le : v ≤ v ^ θ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hv_mem.1
      (hv_mem.2.trans (by norm_num)) (div_nonneg (by linarith) hn0.le)
      ((div_le_one hn0).2 (by linarith))
  have hineq_v := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_le hγ_pos.le)
    hCV_pos.le).trans hrpow_ineq
  have hmul_inv := mul_le_mul_of_nonneg_left hineq_v
    (div_nonneg (Real.rpow_nonneg hV_pos.le (n : ℝ)⁻¹) (mul_pos hC_pos hγ_pos).le)
  have hlhs_simp : (V ^ (n : ℝ)⁻¹ / (C_iso * γ)) * (C_iso * V ^ θ * (γ * v)) = w_t := by
    dsimp only [v]
    have hrewrite : (V ^ (n : ℝ)⁻¹ / (C_iso * γ)) * (C_iso * V ^ θ * (γ * (w_t / V))) =
        ((V ^ (n : ℝ)⁻¹ * V ^ θ) * (C_iso * γ) * w_t) / ((C_iso * γ) * V) := by
      field_simp [hC_pos.ne', hγ_pos.ne', hV_pos.ne']
    rw [hrewrite, hprod_V]; field_simp [hC_pos.ne', hγ_pos.ne', hV_pos.ne']
  have hrhs_simp : (V ^ (n : ℝ)⁻¹ / (C_iso * γ)) * (C_iso * V ^ θ * max 0 δ_F + m_t) =
      (1 / γ) * (V * max 0 δ_F + (1 / C_iso) * V ^ (n : ℝ)⁻¹ * m_t) := by
    have hrew : (V ^ (n : ℝ)⁻¹ / (C_iso * γ)) * (C_iso * V ^ θ * max 0 δ_F + m_t) =
        (C_iso * (V ^ (n : ℝ)⁻¹ * V ^ θ) * max 0 δ_F + V ^ (n : ℝ)⁻¹ * m_t) /
          (C_iso * γ) := by ring
    rw [hrew, hprod_V]; field_simp [hC_pos.ne', hγ_pos.ne']
  rwa [hlhs_simp, hrhs_simp] at hmul_inv

private lemma integral_levelCutKernel_hyperplane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} (hs : NullMeasurableSet s volume) (hs_lt : volume s < ⊤) {e : E} (he : ‖e‖ = 1)
    (k : ℕ) (r : ℝ) :
    ∫ x in s, levelCutKernel (fun x ↦ ⟪e, x⟫) k r x =
      2 * ∫ τ : ℝ, (((k : ℝ) + 1) * deriv Real.smoothTransition (((k : ℝ) + 1) * (τ - r))) •
        volume.real {y : (ℝ ∙ e)ᗮ | (y : E) + τ • e ∈ toMeasurable volume s} := by
  set s' : Set E := toMeasurable volume s
  have hs'_meas : MeasurableSet s' := measurableSet_toMeasurable volume s
  have hs_ae : s =ᵐ[volume] s' := hs.toMeasurable_ae_eq.symm
  let σ : ℝ → ℝ := fun τ ↦ volume.real {y : (ℝ ∙ e)ᗮ | (y : E) + τ • e ∈ s'}
  have hσ_nn (τ : ℝ) : 0 ≤ σ τ := measureReal_nonneg
  have hσE_meas := measurable_volume_hyperplaneSection e he hs'_meas
  have hσE_lint : (∫⁻ τ : ℝ, volume {y : (ℝ ∙ e)ᗮ | (y : E) + τ • e ∈ s'}) = volume s := by
    rw [← volume_eq_lintegral_volume_hyperplaneSection e he hs'_meas.nullMeasurableSet,
      measure_congr hs_ae.symm]
  have hσ_int : Integrable σ volume :=
    integrable_toReal_of_lintegral_ne_top hσE_meas.aemeasurable (hσE_lint.trans_lt hs_lt).ne
  let g : E → ℝ := fun x ↦ ⟪e, x⟫
  have hg_eq : g = innerSL ℝ e := by ext x; rfl
  have hg_smooth : ContDiff ℝ ∞ g := hg_eq ▸ (innerSL ℝ e).contDiff
  have hg_norm (x : E) : ‖fderiv ℝ g x‖ = 1 := by
    rw [hg_eq, ContinuousLinearMap.fderiv, innerSL_apply_norm, he]
  have hg_int : IntegrableOn (fun x ↦ ‖fderiv ℝ g x‖) s volume := by
    simp_rw [hg_norm]; exact integrableOn_const hs_lt.ne
  have hc : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let w : ℝ → ℝ := fun τ ↦ ((k : ℝ) + 1) * deriv Real.smoothTransition (((k : ℝ) + 1) * (τ - r))
  have hw_nn (τ : ℝ) : 0 ≤ w τ := mul_nonneg hc.le Real.smoothTransition.monotone.deriv_nonneg
  have hint_w : Integrable (fun τ : ℝ ↦ w τ * σ τ) volume :=
    Real.smoothTransition.integrable_mul_deriv_mul_sub_smul hc hσ_int.integrableOn
  have hker_pt (x : E) : levelCutKernel g k r x = 2 * w ⟪e, x⟫ := by
    unfold levelCutKernel; rw [hg_norm x, mul_one]
  have hker_meas : Measurable (fun x : E ↦ ENNReal.ofReal (levelCutKernel g k r x)) :=
    ENNReal.measurable_ofReal.comp (((continuous_levelCutKernel_uncurry hg_smooth k).comp
      (continuous_const.prodMk continuous_id)).measurable)
  have hprod_meas : Measurable (Function.uncurry fun (y : (ℝ ∙ e)ᗮ) (τ : ℝ) ↦
      s'.indicator (fun x ↦ ENNReal.ofReal (levelCutKernel g k r x)) ((y : E) + τ • e)) :=
    (hker_meas.indicator hs'_meas).comp
      ((continuous_subtypeVal.comp continuous_fst).add
        (continuous_snd.smul continuous_const)).measurable
  have hlhs_enn : ENNReal.ofReal (∫ x in s, levelCutKernel g k r x) =
      ∫⁻ τ : ℝ, ENNReal.ofReal (2 * w τ * σ τ) := by
    rw [setIntegral_congr_set hs_ae,
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_levelCutKernel hg_smooth (hg_int.congr_set_ae hs_ae.symm) k r)
        (.of_forall fun x ↦ levelCutKernel_nonneg g k r x),
      ← lintegral_indicator hs'_meas,
      lintegral_eq_lintegral_lintegral_line e he (hker_meas.indicator hs'_meas).aemeasurable,
      lintegral_lintegral_swap hprod_meas.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_lt_top hσE_meas (hσE_lint.trans_lt hs_lt).ne] with τ hτ
    let Sτ : Set (ℝ ∙ e)ᗮ := {y | (y : E) + τ • e ∈ s'}
    have hSτ_meas : MeasurableSet Sτ :=
      hs'_meas.preimage (continuous_subtypeVal.add continuous_const).measurable
    have hline (y : (ℝ ∙ e)ᗮ) :
        s'.indicator (fun x ↦ ENNReal.ofReal (levelCutKernel g k r x)) ((y : E) + τ • e) =
          Sτ.indicator (fun _ ↦ ENNReal.ofReal (2 * w τ)) y := by
      by_cases hy : (y : E) + τ • e ∈ s'
      · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ Sτ from hy), hker_pt,
          inner_add_smul e he]
      · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ Sτ from hy)]
    simp_rw [hline]
    rw [lintegral_indicator_const hSτ_meas, ENNReal.ofReal_mul (mul_nonneg zero_le_two (hw_nn τ)),
      ofReal_measureReal hτ.ne]
  have hint2 : Integrable (fun τ : ℝ ↦ 2 * w τ * σ τ) volume := by
    simpa only [mul_assoc] using hint_w.const_mul 2
  have hrhs_enn := ofReal_integral_eq_lintegral_ofReal hint2
    (.of_forall fun τ ↦ mul_nonneg (mul_nonneg zero_le_two (hw_nn τ)) (hσ_nn τ))
  have heq_int : ∫ x in s, levelCutKernel g k r x = ∫ τ : ℝ, 2 * w τ * σ τ := by
    rw [← ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict
      (.of_forall fun x ↦ levelCutKernel_nonneg g k r x)), hlhs_enn, ← hrhs_enn,
      ENNReal.toReal_ofReal
        (integral_nonneg fun τ ↦ mul_nonneg (mul_nonneg zero_le_two (hw_nn τ)) (hσ_nn τ))]
  have hsmul (τ : ℝ) : 2 * w τ * σ τ = 2 * (w τ • σ τ) := by simp [smul_eq_mul, mul_assoc]
  rw [heq_int]; simp_rw [hsmul]; exact integral_const_mul (2 : ℝ) (fun τ ↦ w τ • σ τ)

private lemma exists_hyperplane_slice_deriv_and_cut {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} (hs : NullMeasurableSet s volume) (hs_lt : volume s < ⊤)
    (hPs : perimeter volume ⊤ s < ⊤) {e : E} (he : ‖e‖ = 1) :
    ∃ σ : ℝ → ℝ, (∀ r, 0 ≤ σ r) ∧
      (∀ᵐ r : ℝ, HasDerivAt (fun τ ↦ volume.real {x ∈ s | τ < ⟪e, x⟫}) (-σ r) r) ∧
      ∀ᵐ r : ℝ, perimeter volume ⊤ (s ∩ {x | ⟪e, x⟫ ≤ r}) < ⊤ ∧
        perimeter volume ⊤ (s ∩ {x | r < ⟪e, x⟫}) < ⊤ ∧
        (perimeter volume ⊤ (s ∩ {x | ⟪e, x⟫ ≤ r})).toReal +
          (perimeter volume ⊤ (s ∩ {x | r < ⟪e, x⟫})).toReal ≤
          (perimeter volume ⊤ s).toReal + 2 * σ r := by
  set s' : Set E := toMeasurable volume s
  have hs'_meas : MeasurableSet s' := measurableSet_toMeasurable volume s
  have hs_ae : s =ᵐ[volume] s' := hs.toMeasurable_ae_eq.symm
  let σ : ℝ → ℝ := fun r ↦ volume.real {y : (ℝ ∙ e)ᗮ | (y : E) + r • e ∈ s'}
  have hσ_nn (r : ℝ) : 0 ≤ σ r := measureReal_nonneg
  have hσE_meas := measurable_volume_hyperplaneSection e he hs'_meas
  have hσE_lint : (∫⁻ r : ℝ, volume {y : (ℝ ∙ e)ᗮ | (y : E) + r • e ∈ s'}) = volume s := by
    rw [← volume_eq_lintegral_volume_hyperplaneSection e he hs'_meas.nullMeasurableSet,
      measure_congr hs_ae.symm]
  have hσ_int : Integrable σ volume :=
    integrable_toReal_of_lintegral_ne_top hσE_meas.aemeasurable (hσE_lint.trans_lt hs_lt).ne
  let U : ℝ → ℝ := fun r ↦ volume.real {x ∈ s | r < ⟪e, x⟫}
  have hU_prim (r : ℝ) : U r = (∫ τ in Ioi (0 : ℝ), σ τ) - ∫ τ in (0 : ℝ)..r, σ τ := by
    have hae_r : ({x ∈ s | r < ⟪e, x⟫} : Set E) =ᵐ[volume] {x ∈ s' | r < ⟪e, x⟫} :=
      show (s ∩ {x : E | r < ⟪e, x⟫} : Set E) =ᵐ[volume] s' ∩ {x : E | r < ⟪e, x⟫} from
        hs_ae.inter EventuallyEqSet.rfl
    have hvol_r : volume {x ∈ s' | r < ⟪e, x⟫} =
        ∫⁻ τ in Ioi r, volume {y : (ℝ ∙ e)ᗮ | (y : E) + τ • e ∈ s'} :=
      volume_sep_inner_mem_eq_setLIntegral e he hs'_meas.nullMeasurableSet measurableSet_Ioi
    have hofReal : ENNReal.ofReal (∫ τ in Ioi r, σ τ) = volume {x ∈ s | r < ⟪e, x⟫} := by
      rw [ofReal_integral_eq_lintegral_ofReal hσ_int.integrableOn (.of_forall hσ_nn),
        measure_congr hae_r, hvol_r]
      exact lintegral_congr_ae ((ae_lt_top hσE_meas ((setLIntegral_le_lintegral _ _).trans_lt
        (hσE_lint.trans_lt hs_lt)).ne).mono fun _ hτ ↦ ENNReal.ofReal_toReal hτ.ne)
    have hUr : U r = ∫ τ in Ioi r, σ τ := by
      dsimp only [U]
      rw [measureReal_def, ← hofReal,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun τ _ ↦ hσ_nn τ)]
    rw [hUr]
    rcases le_total 0 r with hr | hr
    · rw [intervalIntegral.integral_of_le hr]
      have hsplit := setIntegral_union (Ioc_disjoint_Ioi (a := 0) (b := r) le_rfl)
        measurableSet_Ioi (hσ_int.integrableOn (s := Ioc 0 r)) (hσ_int.integrableOn (s := Ioi r))
      rw [Ioc_union_Ioi_eq_Ioi hr] at hsplit; linarith
    · rw [intervalIntegral.integral_of_ge hr]
      have hsplit := setIntegral_union (Ioc_disjoint_Ioi (a := r) (b := 0) le_rfl)
        measurableSet_Ioi (hσ_int.integrableOn (s := Ioc r 0)) (hσ_int.integrableOn (s := Ioi 0))
      rw [Ioc_union_Ioi_eq_Ioi hr] at hsplit; linarith
  have hae_derivU : ∀ᵐ r : ℝ, HasDerivAt U (-σ r) r :=
    (LocallyIntegrable.ae_hasDerivAt_integral hσ_int.locallyIntegrable).mono fun r hr ↦ by
      simpa [funext hU_prim] using (hr 0).const_sub (∫ τ in Ioi (0 : ℝ), σ τ)
  let g : E → ℝ := fun x ↦ ⟪e, x⟫
  have hg_eq : g = innerSL ℝ e := by ext x; rfl
  have hg_smooth : ContDiff ℝ ∞ g := hg_eq ▸ (innerSL ℝ e).contDiff
  have hg_int : IntegrableOn (fun x ↦ ‖fderiv ℝ g x‖) s volume := by
    have hg_norm (x : E) : ‖fderiv ℝ g x‖ = 1 := by
      rw [hg_eq, ContinuousLinearMap.fderiv, innerSL_apply_norm, he]
    simp_rw [hg_norm]; exact integrableOn_const hs_lt.ne
  refine ⟨σ, hσ_nn, hae_derivU, ?_⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume
    hσ_int.locallyIntegrable] with r hr_leb
  have hlim_ker : Tendsto (fun k : ℕ ↦ ∫ x in s, levelCutKernel g k r x) atTop (𝓝 (2 * σ r)) := by
    have hrew : (fun k : ℕ ↦ ∫ x in s, levelCutKernel g k r x) = fun k : ℕ ↦
        2 * ∫ τ : ℝ, (((k : ℝ) + 1) * deriv Real.smoothTransition (((k : ℝ) + 1) * (τ - r))) •
          σ τ := by
      ext k; exact integral_levelCutKernel_hyperplane hs hs_lt he k r
    rw [hrew]
    exact (((Real.smoothTransition.tendsto_integral_mul_deriv_mul_sub_smul
      (hσ_int.integrableAtFilter (𝓝 r)) hr_leb).comp
        (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))).const_mul 2)
  have hcut := perimeter_setOf_le_add_perimeter_setOf_gt_le hs hPs hg_smooth hg_int r
  dsimp only [g] at hcut; rw [(ENNReal.tendsto_ofReal hlim_ker).liminf_eq] at hcut
  have hrhs_fin : perimeter volume ⊤ s + ENNReal.ofReal (2 * σ r) < ⊤ :=
    ENNReal.add_lt_top.2 ⟨hPs, ENNReal.ofReal_lt_top⟩
  have hlt1 := (le_self_add.trans hcut).trans_lt hrhs_fin
  have hlt2 := (le_add_self.trans hcut).trans_lt hrhs_fin
  refine ⟨hlt1, hlt2, ?_⟩
  have hreal := ENNReal.toReal_mono hrhs_fin.ne hcut
  rwa [ENNReal.toReal_add hlt1.ne hlt2.ne, ENNReal.toReal_add hPs.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg zero_le_two (hσ_nn r))] at hreal

private lemma volume_real_sep_inner_gt_le {n : ℕ} (hn : 2 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : NullMeasurableSet s volume)
    (hvol : volume s = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hPs : perimeter volume ⊤ s < ⊤) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {a : ℝ}
    (ha : volume.real {x ∈ s | a < ⟪e, x⟫} ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / 2) :
    volume.real {x ∈ s | a + 4 / (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) < ⟪e, x⟫} ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        (2 * ((perimeter volume ⊤ s).toReal /
            ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) - 1) /
          (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set ω_n : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hball_pos := Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos hball_pos.ne' measure_ball_lt_top.ne
  have hs_pos : 0 < volume s := hvol ▸ hball_pos
  have hs_lt : volume s < ⊤ := hvol.trans_lt measure_ball_lt_top
  have hs_real : volume.real s = ω_n := by simp [ω_n, measureReal_def, hvol]
  set θ : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hθ_pos : 0 < θ := div_pos (by linarith) hn0
  have hθ_eq : 1 - (n : ℝ)⁻¹ = θ := by simp only [θ]; field_simp [hn0.ne']
  have hprod_ω : ω_n ^ (n : ℝ)⁻¹ * ω_n ^ θ = ω_n := by
    rw [← Real.rpow_add hω_pos]
    have : (n : ℝ)⁻¹ + θ = 1 := by simp only [θ]; field_simp [hn0.ne']; ring
    rw [this, Real.rpow_one]
  set γ : ℝ := 2 - (2 : ℝ) ^ θ
  have hγ_pos : 0 < γ := two_sub_two_rpow_pos hn
  set T : ℝ := 4 / γ
  have hT_pos : 0 < T := div_pos (by norm_num) hγ_pos
  set δ : ℝ := (perimeter volume ⊤ s).toReal / ((n : ℝ) * ω_n) - 1
  have hδ_nonneg : 0 ≤ δ := sub_nonneg.2 ((one_le_div (mul_pos hn0 hω_pos)).2 (by
    have hiso := mul_rpow_volume_real_le_perimeter_toReal hn hs hs_lt hPs
    rwa [hs_real, mul_assoc, hprod_ω] at hiso))
  let U : ℝ → ℝ := fun r ↦ volume.real {x ∈ s | r < ⟪e, x⟫}
  let u : ℝ → ℝ := fun t ↦ U (a + t) / ω_n
  suffices hmain : u T ^ θ ≤ 2 * δ / γ by
    have huT_nn : 0 ≤ u T := div_nonneg measureReal_nonneg hω_pos.le
    exact (div_le_iff₀' hω_pos).1 ((Real.rpow_rpow_inv huT_nn hθ_pos.ne').symm.trans_le
      ((Real.rpow_le_rpow (Real.rpow_nonneg huT_nn θ) hmain (inv_nonneg.2 hθ_pos.le)).trans_eq
        (by simp [θ, inv_div])))
  by_contra hlt; replace hlt : 2 * δ / γ < u T ^ θ := not_le.1 hlt
  obtain ⟨σ, _, hae_derivU, hae_cut⟩ := exists_hyperplane_slice_deriv_and_cut hs hs_lt hPs he
  let m : ℝ → ℝ := fun ρ ↦ u (T - ρ)
  have hu_anti : Antitone u := fun t₁ t₂ ht ↦ div_le_div_of_nonneg_right
    (measureReal_mono (fun x (hx : x ∈ {x ∈ s | a + t₂ < ⟪e, x⟫}) ↦
      ⟨hx.1, (add_le_add_right ht a).trans_lt hx.2⟩)
      ((measure_mono fun x (hx : x ∈ {x ∈ s | a + t₁ < ⟪e, x⟫}) ↦ hx.1).trans_lt hs_lt).ne)
    hω_pos.le
  have hm_mono : MonotoneOn m (Icc 0 T) := fun _ _ _ _ hρ ↦ hu_anti (by linarith)
  have hm0 : 0 ≤ m 0 := div_nonneg measureReal_nonneg hω_pos.le
  have hm0_eq : m 0 = u T := by simp [m]
  have hmT_le : m T ≤ 1 / 2 := by
    have hmT_eq : m T = U a / ω_n := by simp [m, u]
    rw [hmT_eq, div_le_iff₀ hω_pos]; linarith [show U a ≤ ω_n / 2 from ha]
  have huT_pos : 0 < u T := by
    by_contra hnp
    rw [le_antisymm (not_lt.1 hnp) (div_nonneg measureReal_nonneg hω_pos.le),
      Real.zero_rpow hθ_pos.ne'] at hlt
    exact (div_nonneg (mul_nonneg zero_le_two hδ_nonneg) hγ_pos.le).not_gt hlt
  have hm_pos : ∀ ρ ∈ Ioo 0 T, 0 < m ρ := fun ρ hρ ↦
    (hm0_eq ▸ huT_pos).trans_le (hm_mono ⟨le_rfl, hT_pos.le⟩ ⟨hρ.1.le, hρ.2.le⟩ hρ.1.le)
  set K : ℝ := 4 / ((n : ℝ) * γ)
  have hK_pos : 0 < K := div_pos (by norm_num) (mul_pos hn0 hγ_pos)
  have hmp_aff := volume.measurePreserving_sub_left (a + T)
  have hae_m : ∀ᵐ ρ : ℝ, ρ ∈ Ioo 0 T → m ρ ^ (1 - (n : ℝ)⁻¹) ≤ K * deriv m ρ := by
    filter_upwards [hmp_aff.quasiMeasurePreserving.ae hae_derivU,
      hmp_aff.quasiMeasurePreserving.ae hae_cut] with ρ hderivU ⟨hPs₁_lt, hPs₂_lt, hcut⟩ hρ
    set r : ℝ := (a + T) - ρ
    have hm_deriv : deriv m ρ = σ r / ω_n := by
      have hsub : HasDerivAt (fun z : ℝ ↦ (a + T) - z) (-1) ρ := by
        simpa using (hasDerivAt_id ρ).const_sub (a + T)
      have hU' : HasDerivAt (fun z : ℝ ↦ U ((a + T) - z)) (-σ r * -1) ρ :=
        HasDerivAt.comp ρ (show HasDerivAt U (-σ r) ((a + T) - ρ) from hderivU) hsub
      have hm_fun : m = fun z : ℝ ↦ U ((a + T) - z) / ω_n := by
        ext z; dsimp only [m, u]; congr 2; ring
      rw [hm_fun, (hU'.div_const ω_n).deriv]; ring
    have hm_le_half := (hm_mono ⟨hρ.1.le, hρ.2.le⟩ ⟨hT_pos.le, le_rfl⟩ hρ.2.le).trans hmT_le
    have hm_gt : 2 * δ / γ < m ρ ^ θ := hlt.trans_le
      (hm0_eq ▸ Real.rpow_le_rpow hm0 (hm_mono ⟨le_rfl, hT_pos.le⟩ ⟨hρ.1.le, hρ.2.le⟩ hρ.1.le)
        hθ_pos.le)
    have hvol_s₂ : volume.real (s ∩ {x | r < ⟪e, x⟫}) = ω_n * m ρ := by
      have hr_eq : a + (T - ρ) = r := by ring
      change U r = ω_n * (U (a + (T - ρ)) / ω_n); rw [hr_eq, mul_div_cancel₀ _ hω_pos.ne']
    have hvol_sum : volume.real (s ∩ {x | ⟪e, x⟫ ≤ r}) +
        volume.real (s ∩ {x | r < ⟪e, x⟫}) = ω_n :=
      (measureReal_sublevel_add_superlevel hs hs_lt (innerSL ℝ e).continuous.measurable r).trans
        hs_real
    have hmin_eq : min (volume.real (s ∩ {x | ⟪e, x⟫ ≤ r})) (volume.real (s ∩ {x | r < ⟪e, x⟫})) =
        ω_n * m ρ := by
      rw [hvol_s₂]; exact min_eq_right (by nlinarith)
    have hrpow := (min_volume_real_sublevel_superlevel_le hn hs hs_pos hs_lt
      (g := fun x ↦ ⟪e, x⟫) (innerSL ℝ e).continuous.measurable hPs₁_lt hPs₂_lt hcut).1
    rw [hs_real, mul_assoc ((n : ℝ)) _ _, hprod_ω, hmin_eq, mul_div_cancel_left₀ _ hω_pos.ne',
      max_eq_right hδ_nonneg] at hrpow
    have hineq2 : (n : ℝ) * ω_n * γ * m ρ ^ θ ≤ 4 * σ r := by
      linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀' hγ_pos).1 hm_gt) (mul_pos hn0 hω_pos)]
    rw [hθ_eq, hm_deriv]; simp only [K]
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos (mul_pos hn0 hγ_pos) hω_pos)]; linarith
  have hgrow := mul_le_mul_rpow_of_rpow_one_sub_le_mul_deriv hT_pos.le hm_mono hm0 hm_pos hK_pos.le
    hae_m
  have hKT : (n : ℝ)⁻¹ * T = K := by simp only [T, K]; field_simp [hn0.ne', hγ_pos.ne']
  rw [hKT] at hgrow
  have h1_le : 1 ≤ m T ^ (n : ℝ)⁻¹ := le_of_mul_le_mul_left (by simpa using hgrow) hK_pos
  exact (((Real.rpow_le_rpow (div_nonneg measureReal_nonneg hω_pos.le) hmT_le (inv_nonneg.2 hn0.le)
    ).trans_lt ((Real.rpow_lt_rpow (by norm_num) (by norm_num) (inv_pos.2 hn0)).trans_eq
      (Real.one_rpow _))).not_ge) h1_le

/-- **Coordinate-median cube truncation.** Let `s` be a null-measurable subset of
`EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) with `volume s = volume (Metric.ball 0 1)`
(`ω_n := volume.real (Metric.ball 0 1)`), finite perimeter `perimeter volume ⊤ s < ⊤`, and
isoperimetric deficit `δ := (perimeter volume ⊤ s).toReal / (n * ω_n) - 1` satisfying
`2 * δ ≤ 2 - 2 ^ (((n : ℝ) - 1) / n)`. With `T := 4 / (2 - 2 ^ (((n : ℝ) - 1) / n))`, there exists
a center `m : EuclideanSpace ℝ (Fin n)` (the vector of coordinate medians of `s`) such that for
`Q := {x | ∀ i, |x i - m i| ≤ T}` and `s₀ := s ∩ Q`:
1. `s₀ ⊆ s`, `NullMeasurableSet s₀ volume`, `Bornology.IsBounded s₀`, and
   `∀ x ∈ s₀, ‖x - m‖ ≤ √n * T`;
2. `perimeter volume ⊤ s₀ ≤ perimeter volume ⊤ s`;
3. `volume.real (s \ s₀) ≤ 2 * n * ω_n * (2 * δ / (2 - 2 ^ (((n : ℝ) - 1) / n))) ^ (n / (n - 1))`,
   and consequently `volume.real (s \ s₀) ≤ 4 * n * ω_n * δ / (2 - 2 ^ (((n : ℝ) - 1) / n))`. -/
theorem exists_cube_truncation {n : ℕ} (hn : 2 ≤ n) {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : NullMeasurableSet s volume)
    (hvol : volume s = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hPs : perimeter volume ⊤ s < ⊤)
    (hδ : 2 * ((perimeter volume ⊤ s).toReal /
        ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) - 1) ≤
      2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) :
    let ω_n := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let δ := (perimeter volume ⊤ s).toReal / ((n : ℝ) * ω_n) - 1
    let γ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
    let T := 4 / γ
    ∃ m : EuclideanSpace ℝ (Fin n),
      let Q : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, |x i - m i| ≤ T}
      let s₀ : Set (EuclideanSpace ℝ (Fin n)) := s ∩ Q
      s₀ ⊆ s ∧ NullMeasurableSet s₀ volume ∧ Bornology.IsBounded s₀ ∧
        (∀ x ∈ s₀, ‖x - m‖ ≤ Real.sqrt n * T) ∧
        perimeter volume ⊤ s₀ ≤ perimeter volume ⊤ s ∧
        volume.real (s \ s₀) ≤ 2 * (n : ℝ) * ω_n * (2 * δ / γ) ^ ((n : ℝ) / ((n : ℝ) - 1)) ∧
        volume.real (s \ s₀) ≤ 4 * (n : ℝ) * ω_n * δ / γ := by
  intro ω_n δ γ T
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hball_pos := Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos hball_pos.ne' measure_ball_lt_top.ne
  have hs_pos : 0 < volume s := hvol ▸ hball_pos
  have hs_lt : volume s < ⊤ := hvol.trans_lt measure_ball_lt_top
  have hs_real : volume.real s = ω_n := by simp [ω_n, measureReal_def, hvol]
  have hγ_pos : 0 < γ := two_sub_two_rpow_pos hn
  have hT_pos : 0 < T := div_pos (by norm_num) hγ_pos
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he_norm (i : Fin n) : ‖e i‖ = 1 := by simp [e]
  have he_inner (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ⟪e i, x⟫ = x i := by
    simp [e, EuclideanSpace.inner_single_left]
  let m : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
    (((volume s)⁻¹ • volume.restrict s).map (fun x : EuclideanSpace ℝ (Fin n) ↦ x i)).quantile
      (1 / 2)
  have hm_med (i : Fin n) :
      volume.real {x ∈ s | x i < m i} ≤ ω_n / 2 ∧ volume.real {x ∈ s | m i < x i} ≤ ω_n / 2 := by
    have hq := quantile_half_measureReal_lt_gt_le hs hs_pos hs_lt
      (EuclideanSpace.proj i).continuous.measurable
    rw [hs_real] at hq; exact ⟨hq.1, hq.2.1⟩
  let Q : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, |x i - m i| ≤ T}
  let s₀ : Set (EuclideanSpace ℝ (Fin n)) := s ∩ Q
  let g_dual : Fin n ⊕ Fin n → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    Sum.elim (fun i ↦ innerSL ℝ (e i)) (fun i ↦ -innerSL ℝ (e i))
  let c_dual : Fin n ⊕ Fin n → ℝ := Sum.elim (fun i ↦ m i + T) (fun i ↦ T - m i)
  have hQ_eq : Q = ⋂ k ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)),
      {x : EuclideanSpace ℝ (Fin n) | g_dual k x ≤ c_dual k} := by
    ext x
    simp only [Q, mem_ofPred_eq, mem_iInter, Finset.mem_univ, forall_true_left, Sum.forall,
      g_dual, c_dual, Sum.elim_inl, Sum.elim_inr, innerSL_apply_apply, neg_apply, he_inner,
      abs_sub_le_iff]
    exact ⟨fun h ↦ ⟨fun i ↦ by linarith [(h i).1], fun i ↦ by linarith [(h i).2]⟩,
      fun h i ↦ ⟨by linarith [h.1 i], by linarith [h.2 i]⟩⟩
  have hQ_meas : MeasurableSet Q := hQ_eq ▸ Finset.univ.measurableSet_biInter fun k _ ↦
    measurableSet_le (g_dual k).continuous.measurable measurable_const
  have hP_le : perimeter volume ⊤ s₀ ≤ perimeter volume ⊤ s := by
    dsimp only [s₀]; rw [hQ_eq]
    exact perimeter_inter_biInter_halfSpace_le g_dual c_dual Finset.univ hs hs_lt.ne
  have hnorm_sub : ∀ x ∈ s₀, ‖x - m‖ ≤ Real.sqrt n * T := fun x hx ↦ by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg n) hT_pos.le)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by simp : (∑ _i : Fin n, T ^ 2) = _)
    rw [PiLp.sub_apply, Real.norm_eq_abs]; nlinarith [hx.2 i, abs_nonneg (x i - m i), hT_pos]
  have hs₀_bdd : Bornology.IsBounded s₀ := isBounded_iff_forall_norm_le.2
    ⟨Real.sqrt n * T + ‖m‖, fun x hx ↦ (by abel_nf : ‖x‖ = ‖(x - m) + m‖).trans_le
      ((norm_add_le _ _).trans (add_le_add_left (hnorm_sub x hx) _))⟩
  have hupper_tail (i : Fin n) : volume.real {x ∈ s | m i + T < x i} ≤
      ω_n * (2 * δ / γ) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
    simpa only [he_inner] using volume_real_sep_inner_gt_le hn hs hvol hPs (he_norm i)
      (a := m i) (by simpa only [he_inner] using (hm_med i).2)
  have hlower_tail (i : Fin n) : volume.real {x ∈ s | x i < m i - T} ≤
      ω_n * (2 * δ / γ) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
    have h := volume_real_sep_inner_gt_le hn hs hvol hPs (by rw [norm_neg, he_norm] : ‖-e i‖ = 1)
      (a := -m i) (by simpa only [inner_neg_left, he_inner, neg_lt_neg_iff] using (hm_med i).1)
    have hset : {x ∈ s | -m i + T < ⟪-e i, x⟫} = {x ∈ s | x i < m i - T} := by
      ext x; simp only [mem_ofPred_eq, inner_neg_left, he_inner]
      exact ⟨fun ⟨hxs, hxi⟩ ↦ ⟨hxs, by linarith⟩, fun ⟨hxs, hxi⟩ ↦ ⟨hxs, by linarith⟩⟩
    exact hset ▸ h
  have hcover : s \ s₀ ⊆ ⋃ i : Fin n, ({x ∈ s | m i + T < x i} ∪ {x ∈ s | x i < m i - T}) := by
    intro x hx
    have hxQ : ¬ ∀ i : Fin n, |x i - m i| ≤ T := fun h ↦ hx.2 ⟨hx.1, h⟩
    push Not at hxQ; obtain ⟨i, hi⟩ := hxQ; refine mem_iUnion.2 ⟨i, ?_⟩
    rcases lt_or_ge (x i - m i) 0 with hneg | hpos
    · rw [abs_of_neg hneg] at hi; exact Or.inr ⟨hx.1, by linarith⟩
    · rw [abs_of_nonneg hpos] at hi; exact Or.inl ⟨hx.1, by linarith⟩
  have htail_bound :
      volume.real (s \ s₀) ≤ 2 * (n : ℝ) * ω_n * (2 * δ / γ) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
    have hsub_all : (⋃ i : Fin n, ({x ∈ s | m i + T < x i} ∪ {x ∈ s | x i < m i - T})) ⊆ s := by
      refine iUnion_subset fun i x hx ↦ ?_
      rcases hx with hx | hx <;> exact hx.1
    exact (measureReal_mono hcover ((measure_mono hsub_all).trans_lt hs_lt).ne).trans
      ((measureReal_iUnion_fintype_le _).trans
        ((Finset.sum_le_sum fun _ _ ↦ measureReal_union_le _ _).trans
          ((Finset.sum_le_sum fun i _ ↦ add_le_add (hupper_tail i) (hlower_tail i)).trans_eq
            (by simp; ring))))
  have hδ_nonneg : 0 ≤ δ := by
    have hiso := mul_rpow_volume_real_le_perimeter_toReal hn hs hs_lt hPs
    have hprod : ω_n ^ (n : ℝ)⁻¹ * ω_n ^ (((n : ℝ) - 1) / (n : ℝ)) = ω_n := by
      rw [← Real.rpow_add hω_pos]
      have : (n : ℝ)⁻¹ + ((n : ℝ) - 1) / (n : ℝ) = 1 := by field_simp [hn0.ne']; ring
      rw [this, Real.rpow_one]
    rw [hs_real, mul_assoc, hprod] at hiso
    exact sub_nonneg.2 ((one_le_div (mul_pos hn0 hω_pos)).2 hiso)
  have hlin_bound : volume.real (s \ s₀) ≤ 4 * (n : ℝ) * ω_n * δ / γ := by
    have hrpow_le : (2 * δ / γ) ^ ((n : ℝ) / ((n : ℝ) - 1)) ≤ 2 * δ / γ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg (mul_nonneg zero_le_two hδ_nonneg) hγ_pos.le) ((div_le_one hγ_pos).2 hδ)
        zero_le_one ((one_le_div hn1).2 (by linarith))
    exact htail_bound.trans ((mul_le_mul_of_nonneg_left hrpow_le (by positivity)).trans_eq
      (by ring))
  exact ⟨m, inter_subset_left, hs.inter hQ_meas.nullMeasurableSet, hs₀_bdd, hnorm_sub, hP_le,
    htail_bound, hlin_bound⟩

end CubeTruncation

/-! ### 4. Bounded-smooth median BV-Poincaré inequality -/

section MedianPoincare

private lemma lintegral_ofReal_abs_sub_eq_setLIntegral_min {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : Set α} (hF : NullMeasurableSet F μ) (hF_lt : μ F < ⊤) {g : α → ℝ}
    (hg : Measurable g) {M c : ℝ} (hc : c ∈ Icc (-M) M) (hgM : ∀ x ∈ F, |g x| ≤ M)
    (hmed_lt : μ.real {x ∈ F | g x < c} ≤ μ.real F / 2)
    (hmed_gt : μ.real {x ∈ F | c < g x} ≤ μ.real F / 2) :
    ∫⁻ x in F, ENNReal.ofReal |g x - c| ∂μ =
      ∫⁻ t in Ico (-M) M,
        ENNReal.ofReal (min (μ.real (F ∩ {x | g x ≤ t})) (μ.real (F ∩ {x | t < g x}))) := by
  let w : ℝ → ℝ := fun t ↦ min (μ.real (F ∩ {x | g x ≤ t})) (μ.real (F ∩ {x | t < g x}))
  have : IsFiniteMeasure (μ.restrict F) := ⟨by rw [Measure.restrict_apply_univ]; exact hF_lt⟩
  have hlayer {f₁ f₂ : α → ℝ} {a b : ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
      (hin : ∀ t ∈ Ico a b, (μ.restrict F) {x | f₁ x ≤ t ∧ t < f₂ x} = ENNReal.ofReal (w t))
      (hout : ∀ t ∉ Ico a b, ({x | f₁ x ≤ t ∧ t < f₂ x} ∩ F : Set α) = ∅) :
      ∫⁻ x in F, ENNReal.ofReal (f₂ x - f₁ x) ∂μ = ∫⁻ t in Ico a b, ENNReal.ofReal (w t) := by
    rw [lintegral_ofReal_sub_eq_lintegral_measure (μ.restrict F) hf₁.aemeasurable hf₂.aemeasurable,
      ← lintegral_indicator measurableSet_Ico]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Ico a b
    · rw [indicator_of_mem ht, hin t ht]
    · have hm : MeasurableSet {x : α | f₁ x ≤ t ∧ t < f₂ x} :=
        (show {x : α | f₁ x ≤ t ∧ t < f₂ x} = {x | f₁ x ≤ t} ∩ {x | t < f₂ x} from rfl) ▸
          (measurableSet_le hf₁ measurable_const).inter (measurableSet_lt measurable_const hf₂)
      rw [indicator_of_notMem ht, Measure.restrict_apply hm, hout t ht, measure_empty]
  have hpos := hlayer (f₁ := fun _ ↦ c) (f₂ := g) (a := c) (b := M) measurable_const hg
    (fun t ht ↦ by
      have hle_half := (measureReal_mono (fun x (hx : x ∈ F ∩ {x | t < g x}) ↦
        (⟨hx.1, ht.1.trans_lt hx.2⟩ : x ∈ {x ∈ F | c < g x}))
        ((measure_mono fun x (hx : x ∈ {x ∈ F | c < g x}) ↦ hx.1).trans_lt hF_lt).ne).trans hmed_gt
      have hsum := measureReal_sublevel_add_superlevel hF hF_lt hg t
      rw [show {x | c ≤ t ∧ t < g x} = {x | t < g x} by ext x; simp [ht.1],
        Measure.restrict_apply (measurableSet_lt measurable_const hg), inter_comm,
        show w t = μ.real (F ∩ {x | t < g x}) from min_eq_right (by linarith),
        ofReal_measureReal ((measure_mono inter_subset_left).trans_lt hF_lt).ne])
    (fun t ht ↦ eq_empty_of_forall_notMem fun x hx ↦
      (not_and_or.1 (mem_Ico.not.1 ht)).elim (fun h ↦ by linarith [not_le.1 h, hx.1.1])
        (fun h ↦ by linarith [not_lt.1 h, hx.1.2, (abs_le.1 (hgM x hx.2)).2]))
  have hneg := hlayer (f₁ := g) (f₂ := fun _ ↦ c) (a := -M) (b := c) hg measurable_const
    (fun t ht ↦ by
      have hle_half := (measureReal_mono (fun x (hx : x ∈ F ∩ {x | g x ≤ t}) ↦
        (⟨hx.1, lt_of_le_of_lt hx.2 ht.2⟩ : x ∈ {x ∈ F | g x < c}))
        ((measure_mono fun x (hx : x ∈ {x ∈ F | g x < c}) ↦ hx.1).trans_lt hF_lt).ne).trans hmed_lt
      have hsum := measureReal_sublevel_add_superlevel hF hF_lt hg t
      rw [show {x | g x ≤ t ∧ t < c} = {x | g x ≤ t} by ext x; simp [ht.2],
        Measure.restrict_apply (measurableSet_le hg measurable_const), inter_comm,
        show w t = μ.real (F ∩ {x | g x ≤ t}) from min_eq_left (by linarith),
        ofReal_measureReal ((measure_mono inter_subset_left).trans_lt hF_lt).ne])
    (fun t ht ↦ eq_empty_of_forall_notMem fun x hx ↦
      (not_and_or.1 (mem_Ico.not.1 ht)).elim
        (fun h ↦ by linarith [not_le.1 h, hx.1.1, (abs_le.1 (hgM x hx.2)).1])
        (fun h ↦ by linarith [not_lt.1 h, hx.1.2]))
  have hpt (x : α) :
      ENNReal.ofReal |g x - c| = ENNReal.ofReal (g x - c) + ENNReal.ofReal (c - g x) := by
    rcases le_total c (g x) with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h), ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h),
        ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add]
  simp_rw [hpt]
  have hm_gc : Measurable (fun x : α ↦ ENNReal.ofReal (g x - c)) :=
    ENNReal.measurable_ofReal.comp (hg.sub measurable_const)
  rw [lintegral_add_left hm_gc, hpos, hneg, add_comm, ← Ico_union_Ico_eq_Ico hc.1 hc.2,
    lintegral_union measurableSet_Ico Ico_disjoint_Ico_same]

/-- **Bounded-smooth median BV-Poincaré inequality.** Let `F` be a null-measurable subset of
`EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) with `0 < volume F`, `volume F < ⊤`, and
`perimeter volume ⊤ F < ⊤`. Write `V := volume.real F`, `ω_n := volume.real (Metric.ball 0 1)`, and
`δ_F := (perimeter volume ⊤ F).toReal / (n * ω_n ^ (1 / n) * V ^ ((n - 1) / n)) - 1`.
For every smooth `g : EuclideanSpace ℝ (Fin n) → ℝ` (`ContDiff ℝ ∞ g`) with
`IntegrableOn (fun x ↦ ‖fderiv ℝ g x‖) F volume` satisfying `∀ x ∈ F, |g x| ≤ M` (`0 ≤ M`), there
exists a median level `c ∈ Set.Icc (-M) M` such that
`∫ x in F, |g x - c| ≤ (1 / (2 - 2 ^ ((n - 1) / n))) *
  (2 * M * V * max 0 δ_F + (2 / (n * ω_n ^ (1 / n))) * V ^ (1 / n) * ∫ x in F, ‖fderiv ℝ g x‖)`. -/
theorem exists_median_setIntegral_abs_sub_le {n : ℕ} (hn : 2 ≤ n)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : NullMeasurableSet F volume)
    (hF_pos : 0 < volume F) (hF_lt : volume F < ⊤) (hPF : perimeter volume ⊤ F < ⊤)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) {M : ℝ} (hM : 0 ≤ M)
    (hgM : ∀ x ∈ F, |g x| ≤ M) (hint : IntegrableOn (fun x ↦ ‖fderiv ℝ g x‖) F volume) :
    let ω_n := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let V := volume.real F
    let δ_F := (perimeter volume ⊤ F).toReal /
      ((n : ℝ) * ω_n ^ (n : ℝ)⁻¹ * V ^ (((n : ℝ) - 1) / (n : ℝ))) - 1
    ∃ c ∈ Icc (-M) M,
      ∫ x in F, |g x - c| ≤
        (1 / (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))) *
          (2 * M * V * max 0 δ_F +
            (2 / ((n : ℝ) * ω_n ^ (n : ℝ)⁻¹)) * V ^ (n : ℝ)⁻¹ * ∫ x in F, ‖fderiv ℝ g x‖) := by
  intro ω_n V δ_F
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne'
    measure_ball_lt_top.ne
  have hV_pos : 0 < V := ENNReal.toReal_pos hF_pos.ne' hF_lt.ne
  set γ : ℝ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
  have hγ_pos : 0 < γ := two_sub_two_rpow_pos hn
  set C_iso : ℝ := (n : ℝ) * ω_n ^ (n : ℝ)⁻¹
  have hC_pos : 0 < C_iso := mul_pos hn0 (Real.rpow_pos_of_pos hω_pos _)
  have hg_meas : Measurable g := hg.continuous.measurable
  let c : ℝ := (((volume F)⁻¹ • volume.restrict F).map g).quantile (1 / 2)
  obtain ⟨hmed_lt, hmed_gt, hmed_mem⟩ := quantile_half_measureReal_lt_gt_le hF hF_pos hF_lt hg_meas
  have hc_mem : c ∈ Icc (-M) M := hmed_mem fun x hx ↦ abs_le.1 (hgM x hx)
  obtain ⟨m, _, hm_nn, hm_int, hm_bound, hae_cut⟩ :=
    exists_integrable_perimeter_sublevel_add_superlevel_le hF hPF hg hint
  let w : ℝ → ℝ := fun t ↦
    min (volume.real (F ∩ {x | g x ≤ t})) (volume.real (F ∩ {x | t < g x}))
  have hae_w : ∀ᵐ t : ℝ,
      w t ≤ (1 / γ) * (V * max 0 δ_F + (1 / C_iso) * V ^ (n : ℝ)⁻¹ * m t) :=
    hae_cut.mono fun _ ⟨hP_sub, hP_sup, hP_cut⟩ ↦
      (min_volume_real_sublevel_superlevel_le hn hF hF_pos hF_lt hg_meas hP_sub hP_sup hP_cut).2
  have habs_lint :=
    lintegral_ofReal_abs_sub_eq_setLIntegral_min hF hF_lt hg_meas hc_mem hgM hmed_lt hmed_gt
  set C₀ : ℝ := (1 / γ) * V * max 0 δ_F
  set C₁ : ℝ := (1 / γ) * (1 / C_iso) * V ^ (n : ℝ)⁻¹
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hm_grad_nn : 0 ≤ ∫ x in F, ‖fderiv ℝ g x‖ :=
    setIntegral_nonneg_of_ae_restrict (.of_forall fun _ ↦ norm_nonneg _)
  have hlint_le : ∫⁻ t in Ico (-M) M, ENNReal.ofReal (w t) ≤
      ENNReal.ofReal (2 * M * C₀ + C₁ * (2 * ∫ x in F, ‖fderiv ℝ g x‖)) := by
    have hae_enn : ∀ᵐ t : ℝ ∂(volume.restrict (Ico (-M) M)),
        ENNReal.ofReal (w t) ≤ ENNReal.ofReal C₀ + ENNReal.ofReal (C₁ * m t) :=
      (ae_restrict_of_ae hae_w).mono fun t ht ↦ by
        have hrew : (1 / γ) * (V * max 0 δ_F + (1 / C_iso) * V ^ (n : ℝ)⁻¹ * m t) =
            C₀ + C₁ * m t := by dsimp only [C₀, C₁]; ring
        rw [← ENNReal.ofReal_add hC₀_nn (mul_nonneg hC₁_nn (hm_nn t)), ← hrew]
        exact ENNReal.ofReal_le_ofReal ht
    calc
      ∫⁻ t in Ico (-M) M, ENNReal.ofReal (w t)
        ≤ (∫⁻ _ in Ico (-M) M, ENNReal.ofReal C₀) +
            ∫⁻ t in Ico (-M) M, ENNReal.ofReal (C₁ * m t) :=
          (lintegral_mono_ae hae_enn).trans_eq
            (lintegral_add_left (measurable_const : Measurable fun _ : ℝ ↦ ENNReal.ofReal C₀) _)
      _ ≤ ENNReal.ofReal C₀ * volume (Ico (-M) M) + ∫⁻ t, ENNReal.ofReal (C₁ * m t) := by
          rw [setLIntegral_const]; exact add_le_add le_rfl (setLIntegral_le_lintegral _ _)
      _ = ENNReal.ofReal (2 * M * C₀) + ENNReal.ofReal (C₁ * ∫ t, m t) := by
          rw [Real.volume_Ico, show M - -M = 2 * M by ring, ← ENNReal.ofReal_mul hC₀_nn,
            mul_comm C₀ (2 * M), ← ofReal_integral_eq_lintegral_ofReal (hm_int.const_mul C₁)
              (.of_forall fun t ↦ mul_nonneg hC₁_nn (hm_nn t)), integral_const_mul]
      _ ≤ ENNReal.ofReal (2 * M * C₀ + C₁ * (2 * ∫ x in F, ‖fderiv ℝ g x‖)) :=
          (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hm_bound hC₁_nn))).trans_eq
            (ENNReal.ofReal_add (mul_nonneg (mul_nonneg zero_le_two hM) hC₀_nn)
              (mul_nonneg hC₁_nn (mul_nonneg zero_le_two hm_grad_nn))).symm
  have hg_int_F : IntegrableOn (fun x ↦ |g x - c|) F volume :=
    (integrableOn_const hF_lt.ne (C := 2 * M)).mono'
      (hg.continuous.sub continuous_const).abs.aestronglyMeasurable
      ((ae_restrict_mem₀ hF).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
        have hgx := abs_le.1 (hgM x hx)
        exact ⟨by linarith [hc_mem.2], by linarith [hc_mem.1]⟩)
  have hreal_le : ∫ x in F, |g x - c| ≤ 2 * M * C₀ + C₁ * (2 * ∫ x in F, ‖fderiv ℝ g x‖) :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hM) hC₀_nn)
      (mul_nonneg hC₁_nn (mul_nonneg zero_le_two hm_grad_nn)))).1
      ((ofReal_integral_eq_lintegral_ofReal hg_int_F (.of_forall fun _ ↦ abs_nonneg _)).trans_le
        (habs_lint ▸ hlint_le))
  exact ⟨c, hc_mem, hreal_le.trans_eq (by dsimp only [C₀, C₁, C_iso, γ]; ring)⟩

/-- **Bounded-smooth median BV-Poincaré inequality on bounded sets.** Specialization of
`exists_median_setIntegral_abs_sub_le` when `Bornology.IsBounded F`, where gradient integrability on
`F` holds automatically for every smooth function `g`. -/
theorem exists_median_setIntegral_abs_sub_le_of_isBounded {n : ℕ} (hn : 2 ≤ n)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : NullMeasurableSet F volume)
    (hFb : Bornology.IsBounded F) (hF_pos : 0 < volume F) (hPF : perimeter volume ⊤ F < ⊤)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) {M : ℝ} (hM : 0 ≤ M)
    (hgM : ∀ x ∈ F, |g x| ≤ M) :
    let ω_n := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let V := volume.real F
    let δ_F := (perimeter volume ⊤ F).toReal /
      ((n : ℝ) * ω_n ^ (n : ℝ)⁻¹ * V ^ (((n : ℝ) - 1) / (n : ℝ))) - 1
    ∃ c ∈ Icc (-M) M,
      ∫ x in F, |g x - c| ≤
        (1 / (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))) *
          (2 * M * V * max 0 δ_F +
            (2 / ((n : ℝ) * ω_n ^ (n : ℝ)⁻¹)) * V ^ (n : ℝ)⁻¹ * ∫ x in F, ‖fderiv ℝ g x‖) :=
  exists_median_setIntegral_abs_sub_le hn hF hF_pos hFb.measure_lt_top hPF hg hM hgM
    ((((hg.continuous_fderiv (by simp)).norm).continuousOn.integrableOn_compact
      hFb.isCompact_closure).mono_set subset_closure)

end MedianPoincare

end PaperLib.Geometry.MeasureTheory
