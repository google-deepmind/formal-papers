module

public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.PatchBoundedness
public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.SmoothConsistency

import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Local.Approximation
import TauCeti.Analysis.Sobolev.Wkp.Mollification
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev `W^{r+2, ∞}` Consistency and Sharpness Witnesses for Cartesian PPR Gradient Recovery

Establishes optimal `O(h^{r+1})` consistency of arbitrary-degree `r ≥ 1` Cartesian
Polynomial-Preserving Recovery (`cartesianPPR`) on aspect-ratio-bounded `d`-dimensional
hyperrectangle meshes for `W^{r+2, ∞}(Ω)` functions in every dimension `d ≥ 1` via inward
homothety contraction and interior mollification limits, together with non-vacuity and polynomial
sharpness witnesses on `(0, 1)^2` under standard Lean axioms.

## Main declarations

* `W^{r+2, ∞}` consistency estimate: `FiniteElement.exists_cartesianPPR_wkpTop_consistency_const`.
* Non-vacuity & sharpness witnesses:
  `FiniteElement.exists_cartesianPPR_consistency_cubic_witness`,
  `FiniteElement.exists_cartesianPPR_exact_quadratic_zero_error_witness`.

## References

* Ferhat Sindy, Annalisa Buffa, Marco Picasso, *A Recovery-Based Error Indicator for Finite
  Difference Methods*, arXiv:2601.11308 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace FiniteElement

/-! ### 1. Private `L^2` Triangle Helpers -/

section WkpTopHelpers

private lemma eLpNorm_two_toReal_le_of_ae_bound {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    (s : Opens (EuclideanSpace ℝ (Fin d)))
    (hs : volume (s : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin d) → G} (hf : AEStronglyMeasurable f (volume.restrict (s : Set _)))
    {B : ℝ} (hB_nn : 0 ≤ B) (hbd : ∀ᵐ x ∂volume.restrict (s : Set _), ‖f x‖ ≤ B) :
    (eLpNorm f 2 (volume.restrict (s : Set _))).toReal ≤
      √(volume.real (s : Set (EuclideanSpace ℝ (Fin d)))) * B := by
  let μ := volume.restrict (s : Set (EuclideanSpace ℝ (Fin d)))
  have hμ : μ Set.univ = ENNReal.ofReal (volume.real (s : Set (EuclideanSpace ℝ (Fin d)))) := by
    simp [μ, measureReal_def, ENNReal.ofReal_toReal hs]
  have hto := ENNReal.toReal_mono (by
    rw [hμ]; exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) (eLpNorm_le_of_ae_bound (p := 2) hf hbd)
  rw [hμ, ENNReal.toReal_ofNat, ENNReal.toReal_mul,
    ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg measureReal_nonneg _), ENNReal.toReal_ofReal hB_nn]
    at hto
  rwa [Real.sqrt_eq_rpow, one_div]

private lemma eLpNorm_two_toReal_sub_le {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → G}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (f - g) 2 μ).toReal ≤ (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (MeasureTheory.eLpNorm_sub_le (p := 2) (μ := μ) (f := f) (g := g) (by norm_num))
  rwa [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at h

private lemma eLpNorm_two_toReal_add_le {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → G}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (f + g) 2 μ).toReal ≤ (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (MeasureTheory.eLpNorm_add_le (p := 2) (μ := μ) (f := f) (g := g) (by norm_num))
  rwa [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at h

end WkpTopHelpers

/-! ### 2. Sobolev `W^{r+2, ∞}(Ω)` Consistency (`d ≥ 1`) -/

section SobolevWkpTopConsistency

private lemma homothety_box_props {d : ℕ} {a b : Fin d → ℝ} (hd : 0 < d) (hab : ∀ k, a k < b k)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let xc : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k ↦ (a k + b k) / 2)
    let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ θ • x + (1 - θ) • xc
    let a' : Fin d → ℝ := fun k ↦ xc k + ((1 + θ) / 2) * (a k - xc k)
    let b' : Fin d → ℝ := fun k ↦ xc k + ((1 + θ) / 2) * (b k - xc k)
    let U : Opens (EuclideanSpace ℝ (Fin d)) := openBox a' b'
    let _k0 : Fin d := ⟨0, hd⟩
    let δ : ℝ := ((1 - θ) / 2) *
      ((Finset.univ : Finset (Fin d)).inf' ⟨_k0, Finset.mem_univ _⟩ fun k ↦ (b k - a k) / 2)
    (∀ k, a' k < b' k) ∧ 0 < δ ∧ U ≤ openBox a b ∧
    MapsTo H (closure (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) (U : Set _) ∧
    (∀ z ∈ (U : Set _),
      Metric.closedBall z (δ / 2) ⊆ (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) := by
  intro xc H a' b' U _k0 δ
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hinf_pos : 0 < ((Finset.univ : Finset (Fin d)).inf' Finset.univ_nonempty
      fun k ↦ (b k - a k) / 2) :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ half_pos (sub_pos.mpr (hab k))
  have hδ_pos : 0 < δ := mul_pos (half_pos (sub_pos.mpr hθ1)) hinf_pos
  refine ⟨fun k ↦ by dsimp only [a', b']; nlinarith [hab k, hθ0], hδ_pos, fun z hz ↦ ?_,
    fun x hx ↦ ?_, fun z hz w hw ↦ ?_⟩
  · rw [mem_openBox_iff]; intro k
    have hzk := mem_openBox_iff.mp hz k; dsimp only [a', b', xc] at hzk
    exact ⟨by nlinarith [hzk.1, hab k], by nlinarith [hzk.2, hab k]⟩
  · rw [closure_openBox hab] at hx; rw [SetLike.mem_coe, mem_openBox_iff]; intro k
    have hxk := hx k; dsimp only [H, a', b', xc]
    change (a k + b k) / 2 + ((1 + θ) / 2) * (a k - (a k + b k) / 2) <
      θ * x k + (1 - θ) * ((a k + b k) / 2) ∧
      θ * x k + (1 - θ) * ((a k + b k) / 2) <
        (a k + b k) / 2 + ((1 + θ) / 2) * (b k - (a k + b k) / 2)
    exact ⟨by nlinarith [hxk.1, hθ1, hab k], by nlinarith [hxk.2, hθ1, hab k]⟩
  · rw [SetLike.mem_coe, mem_openBox_iff]; intro k
    have hzk := mem_openBox_iff.mp hz k; dsimp only [a', b', xc] at hzk
    have hinf_le : δ ≤ ((1 - θ) / 2) * ((b k - a k) / 2) :=
      mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ k)) (by linarith)
    have hwk := abs_le.mp ((Real.norm_eq_abs ((w - z) k) ▸ PiLp.norm_apply_le (w - z) k).trans
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw : ‖w - z‖ ≤ δ / 2))
    have ha'_eq : (a k + b k) / 2 + ((1 + θ) / 2) * (a k - (a k + b k) / 2) =
        a k + ((1 - θ) / 2) * ((b k - a k) / 2) := by ring
    have hb'_eq : (a k + b k) / 2 + ((1 + θ) / 2) * (b k - (a k + b k) / 2) =
        b k - ((1 - θ) / 2) * ((b k - a k) / 2) := by ring
    rw [ha'_eq, hb'_eq] at hzk
    have hwz : (w - z) k = w k - z k := rfl
    rw [hwz] at hwk
    exact ⟨by linarith [hzk.1, hwk.1, hinf_le], by linarith [hzk.2, hwk.2, hinf_le]⟩

private lemma eLpNorm_comp_homothety_le {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    (Q : Opens (EuclideanSpace ℝ (Fin d))) {θ : ℝ} (hθ0 : 0 < θ)
    (xc : EuclideanSpace ℝ (Fin d))
    (hmaps : MapsTo (fun x ↦ θ • x + (1 - θ) • xc) (Q : Set _) (Q : Set _))
    {g : EuclideanSpace ℝ (Fin d) → G} (hg : AEStronglyMeasurable g (volume.restrict (Q : Set _))) :
    eLpNorm (fun x ↦ g (θ • x + (1 - θ) • xc)) 2 (volume.restrict (Q : Set _)) ≤
      ENNReal.ofReal (θ ^ (-(d : ℝ) / 2)) * eLpNorm g 2 (volume.restrict (Q : Set _)) := by
  let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ θ • x + (1 - θ) • xc
  let gQ : EuclideanSpace ℝ (Fin d) → G := (Q : Set _).indicator g
  calc eLpNorm (fun x ↦ g (H x)) 2 (volume.restrict (Q : Set _))
      = eLpNorm (fun x ↦ gQ (H x)) 2 (volume.restrict (Q : Set _)) :=
        eLpNorm_congr_ae ((ae_restrict_mem Q.isOpen.measurableSet).mono fun x hx ↦
          (Set.indicator_of_mem (hmaps hx) g).symm)
    _ ≤ eLpNorm (fun x ↦ gQ (H x)) 2 volume := eLpNorm_restrict_le _ _ _ _
    _ = eLpNorm (fun x ↦ gQ ((θ⁻¹)⁻¹ • x)) 2 volume := by
        rw [show (fun x ↦ gQ (H x)) = (fun x ↦ gQ ((θ⁻¹)⁻¹ • x)) ∘
            (fun x ↦ x + (θ⁻¹) • ((1 - θ) • xc)) from by
          ext x; simp [H, smul_add, smul_smul, hθ0.ne']]
        refine eLpNorm_comp_measurePreserving ?_ (measurePreserving_add_right volume _)
        have hqsm : MeasureTheory.QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ θ • x)
            volume volume := ⟨(measurable_const_smul θ).aemeasurable, by
          rw [Measure.map_addHaar_smul volume hθ0.ne']
          exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
        simpa [inv_inv, Function.comp_def] using
          ((aestronglyMeasurable_indicator_iff Q.isOpen.measurableSet).mpr
            hg).comp_quasiMeasurePreserving hqsm
    _ = ENNReal.ofReal (|θ⁻¹| ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) /
          (2 : ℝ≥0∞).toReal)) * eLpNorm gQ 2 volume :=
        Measure.eLpNorm_comp_inv_smul volume gQ (inv_ne_zero hθ0.ne') 2
    _ = ENNReal.ofReal (θ ^ (-(d : ℝ) / 2)) * eLpNorm g 2 (volume.restrict (Q : Set _)) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict Q.isOpen.measurableSet.nullMeasurableSet]
        congr 2; rw [finrank_euclideanSpace_fin, ENNReal.toReal_ofNat, abs_of_pos (inv_pos.mpr hθ0),
          Real.inv_rpow hθ0.le, ← Real.rpow_neg hθ0.le]; congr 1; ring

private lemma eLpNorm_smooth_homothety_sub_tendsto {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {Q : Opens (EuclideanSpace ℝ (Fin d))}
    (xc : EuclideanSpace ℝ (Fin d))
    (hQ_comp : IsCompact (closure (Q : Set (EuclideanSpace ℝ (Fin d)))))
    (w : EuclideanSpace ℝ (Fin d) → G) (hw : Continuous w) :
    Filter.Tendsto (fun θ : ℝ ↦
        (eLpNorm (fun x ↦ θ • w (θ • x + (1 - θ) • xc) - w x) 2
          (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d))))).toReal)
      (nhds 1) (nhds 0) := by
  have hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closure (Q : Set _), ‖w x‖ ≤ M := by
    by_cases hne : (closure (Q : Set (EuclideanSpace ℝ (Fin d)))).Nonempty
    · obtain ⟨x₀, -, hx₀⟩ := hQ_comp.exists_isMaxOn hne hw.norm.continuousOn
      exact ⟨‖w x₀‖, norm_nonneg _, fun _ hx ↦ hx₀ hx⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, le_rfl, fun _ hx ↦ by simp [hne] at hx⟩
  obtain ⟨M, hM_nn, hM⟩ := hbound
  have huc : UniformContinuousOn w (Metric.thickening 1 (closure (Q : Set _))) :=
    (hQ_comp.isBounded.thickening (δ := 1)).isCompact_closure.uniformContinuousOn_of_continuous
      hw.continuousOn |>.mono subset_closure
  have hR_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ closure (Q : Set _), ‖x - xc‖ ≤ R := by
    by_cases hne : (closure (Q : Set (EuclideanSpace ℝ (Fin d)))).Nonempty
    · obtain ⟨x₀, -, hx₀⟩ := hQ_comp.exists_isMaxOn hne
        (by fun_prop : Continuous fun x ↦ ‖x - xc‖).continuousOn
      exact ⟨‖x₀ - xc‖, norm_nonneg _, fun _ hx ↦ hx₀ hx⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, le_rfl, fun _ hx ↦ by simp [hne] at hx⟩
  obtain ⟨R, hR_nn, hR⟩ := hR_bdd
  have hvol_ne_top : volume (Q : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hQ_comp.measure_lt_top).ne
  rw [Metric.tendsto_nhds]; intro ε hε
  let V : ℝ := √(volume.real (Q : Set (EuclideanSpace ℝ (Fin d))))
  let ε₁ : ℝ := ε / (2 * (V + 1))
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε₁ / 2) (half_pos hε₁)
  let η : ℝ := min 1 (min (min (ε₁ / (2 * (M + ε₁ / 2 + 1))) (1 / (R + 1))) (δ / (R + 1)))
  have hη_pos : 0 < η := lt_min one_pos (lt_min (lt_min (div_pos hε₁ (by positivity))
    (div_pos one_pos (by positivity))) (div_pos hδ_pos (by positivity)))
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hη_pos] with θ hθ
  have hθ_dist : |θ - 1| < η := by simpa [Real.dist_eq] using hθ
  have hpt : ∀ x ∈ (Q : Set (EuclideanSpace ℝ (Fin d))),
      ‖θ • w (θ • x + (1 - θ) • xc) - w x‖ ≤ ε₁ := fun x hx ↦ by
    have hx_cl : x ∈ closure (Q : Set _) := subset_closure hx
    let y : EuclideanSpace ℝ (Fin d) := θ • x + (1 - θ) • xc
    have hyx : y - x = (θ - 1) • (x - xc) := by dsimp only [y]; module
    have hdist_yx : dist y x < min 1 δ := by
      rw [dist_eq_norm, hyx, norm_smul, Real.norm_eq_abs]
      have h1 : |θ - 1| * ‖x - xc‖ ≤ |θ - 1| * R :=
        mul_le_mul_of_nonneg_left (hR x hx_cl) (abs_nonneg _)
      have h_lt1 : |θ - 1| * R < 1 :=
        (mul_lt_mul' (hθ_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _) |>.trans
          (min_le_right _ _))).le (lt_add_one R) hR_nn (by positivity)).trans_eq (by field_simp)
      have h_ltδ : |θ - 1| * R < δ :=
        (mul_lt_mul' (hθ_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
          (lt_add_one R) hR_nn (by positivity)).trans_eq (by field_simp)
      exact lt_min (h1.trans_lt h_lt1) (h1.trans_lt h_ltδ)
    have hdw : ‖w y - w x‖ < ε₁ / 2 := by
      simpa [dist_eq_norm] using huc_δ y (Metric.mem_thickening_iff.mpr
        ⟨x, hx_cl, hdist_yx.trans_le (min_le_left _ _)⟩) x
        (Metric.self_subset_thickening one_pos _ hx_cl) (hdist_yx.trans_le (min_le_right _ _))
    have hwy_le : ‖w y‖ ≤ M + ε₁ / 2 := by
      have htri : ‖w y‖ ≤ ‖w y - w x‖ + ‖w x‖ := by
        simpa [sub_add_cancel] using norm_add_le (w y - w x) (w x)
      linarith [hdw, hM x hx_cl]
    have hsm : ‖(θ - 1) • w y‖ ≤ ε₁ / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hlt := hθ_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _) |>.trans
        (min_le_left _ _))
      calc |θ - 1| * ‖w y‖
          ≤ |θ - 1| * (M + ε₁ / 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [hwy_le]) (abs_nonneg _)
        _ ≤ (ε₁ / (2 * (M + ε₁ / 2 + 1))) * (M + ε₁ / 2 + 1) :=
            mul_le_mul_of_nonneg_right hlt.le (by positivity)
        _ = ε₁ / 2 := by field_simp
    rw [show θ • w (θ • x + (1 - θ) • xc) - w x = (θ - 1) • w y + (w y - w x) from by
      dsimp only [y]; module]
    exact (norm_add_le _ _).trans ((add_le_add hsm hdw.le).trans_eq (add_halves ε₁))
  have hto := eLpNorm_two_toReal_le_of_ae_bound Q hvol_ne_top
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      θ • w (θ • x + (1 - θ) • xc) - w x).aestronglyMeasurable hε₁.le
    (ae_restrict_of_forall_mem Q.isOpen.measurableSet hpt)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  calc (eLpNorm (fun x ↦ θ • w (θ • x + (1 - θ) • xc) - w x) 2 (volume.restrict (Q : Set _))).toReal
      ≤ V * ε₁ := hto
    _ = ε / 2 * (V / (V + 1)) := by dsimp only [ε₁]; field_simp
    _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith))
        (by positivity)
    _ < ε := by linarith

private lemma smoothField_gradient_ofExponentLE {d : ℕ} (Q : Opens (EuclideanSpace ℝ (Fin d)))
    (_hQ_fin : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (u₁_top : TauCeti.W1p volume Q ⊤) :
    TauCeti.Wkp.smoothField φ (TauCeti.W1p.gradient u₁_top) =
      TauCeti.Wkp.smoothField φ
        (TauCeti.W1p.gradient (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top u₁_top)) := by
  rw [TauCeti.Wkp.smoothField_def, TauCeti.Wkp.smoothField_def,
    TauCeti.W1p.coeFn_gradient_ofExponentLE]

private lemma eLpNorm_smul_homothety_le {d : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Q : Opens (EuclideanSpace ℝ (Fin d))) {θ : ℝ} (hθ0 : 0 < θ) (xc : EuclideanSpace ℝ (Fin d))
    (hmaps : MapsTo (fun x ↦ θ • x + (1 - θ) • xc) (Q : Set _) (Q : Set _))
    {f : EuclideanSpace ℝ (Fin d) → G} (hf : AEStronglyMeasurable f (volume.restrict (Q : Set _))) :
    eLpNorm (fun x ↦ θ • f (θ • x + (1 - θ) • xc)) 2 (volume.restrict (Q : Set _)) ≤
      ENNReal.ofReal (θ * θ ^ (-(d : ℝ) / 2)) * eLpNorm f 2 (volume.restrict (Q : Set _)) := by
  have h1 : eLpNorm (fun x ↦ θ • f (θ • x + (1 - θ) • xc)) 2 (volume.restrict (Q : Set _)) =
      ENNReal.ofReal θ * eLpNorm (fun x ↦ f (θ • x + (1 - θ) • xc)) 2
        (volume.restrict (Q : Set _)) := by
    have hsm := eLpNorm_const_smul θ (fun x ↦ f (θ • x + (1 - θ) • xc)) 2
      (volume.restrict (Q : Set _))
    rw [show (fun x ↦ θ • f (θ • x + (1 - θ) • xc)) =
        θ • (fun x ↦ f (θ • x + (1 - θ) • xc)) from rfl, hsm]
    simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hθ0.le]
  rw [ENNReal.ofReal_mul hθ0.le, mul_assoc]
  exact h1.le.trans (mul_le_mul_of_nonneg_left (eLpNorm_comp_homothety_le Q hθ0 xc hmaps hf)
    bot_le)

private lemma eLpNorm_add3_toReal_le {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {t1 t2 t3 : EuclideanSpace ℝ (Fin d) → G}
    (f : EuclideanSpace ℝ (Fin d) → G)
    (ht1 : MemLp t1 2 μ) (ht2 : MemLp t2 2 μ) (ht3 : MemLp t3 2 μ)
    (hf : ∀ x, f x = (t1 x + t2 x) + t3 x) :
    (eLpNorm f 2 μ).toReal ≤
      (eLpNorm t1 2 μ).toReal + (eLpNorm t2 2 μ).toReal + (eLpNorm t3 2 μ).toReal := by
  rw [show f = (t1 + t2) + t3 from funext hf]
  have h12 := eLpNorm_two_toReal_add_le ht1 ht2
  have h123 := eLpNorm_two_toReal_add_le (ht1.add ht2) ht3
  linarith

private lemma eLpNorm_homothety_sub_bound {d : ℕ} (Q : Opens (EuclideanSpace ℝ (Fin d)))
    (xc : EuclideanSpace ℝ (Fin d)) {θ B : ℝ} (hθ_half : (1 / 2 : ℝ) ≤ θ) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hmaps : MapsTo (fun x ↦ θ • x + (1 - θ) • xc) (Q : Set _) (Q : Set _))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : AEStronglyMeasurable f (volume.restrict (Q : Set _)))
    (hf_fin : eLpNorm f 2 (volume.restrict (Q : Set _)) ≠ ⊤)
    (hf_bd : (eLpNorm f 2 (volume.restrict (Q : Set _))).toReal < B) :
    MemLp (fun x ↦ θ • f (θ • x + (1 - θ) • xc)) 2 (volume.restrict (Q : Set _)) ∧
    (eLpNorm (fun x ↦ θ • f (θ • x + (1 - θ) • xc)) 2 (volume.restrict (Q : Set _))).toReal ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * B := by
  have hle := eLpNorm_smul_homothety_le Q hθ0 xc hmaps hf
  have hmem : MemLp (fun x ↦ θ • f (θ • x + (1 - θ) • xc)) 2 (volume.restrict (Q : Set _)) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr <|
      hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_fin.lt_top)
  refine ⟨hmem, ?_⟩
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_fin) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hθ0.le (Real.rpow_nonneg hθ0.le _))]
    at hto
  have hinv : θ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hθ0 (by norm_num : (0 : ℝ) < 2)]; linarith [hθ_half]
  have h2 : θ ^ (-(d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hθ0.le, ← Real.inv_rpow hθ0.le]
    exact Real.rpow_le_rpow (by positivity) hinv (by positivity)
  exact hto.trans (mul_le_mul ((mul_le_mul hθ1.le h2 (Real.rpow_nonneg hθ0.le _)
    zero_le_one).trans_eq (one_mul _)) hf_bd.le ENNReal.toReal_nonneg (by positivity))

private lemma homothety_smoothField_step_aux {d : ℕ} (Q : Opens (EuclideanSpace ℝ (Fin d)))
    (_hQ_fin : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))))
    (xc : EuclideanSpace ℝ (Fin d)) {θ ε : ℝ} (hθ_half : (1 / 2 : ℝ) ≤ θ) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hε : 0 < ε)
    (hmaps : MapsTo (fun x ↦ θ • x + (1 - θ) • xc) (Q : Set _) (Q : Set _))
    (g_grad : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Q : Set _)))
    (g_top : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Q : Set _)))
    (hg_ae : (g_grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Q : Set _)] g_top)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hw_cont : Continuous w)
    (hw_mem : MemLp w 2 (volume.restrict (Q : Set _)))
    (hw_bd : ∀ x, ‖w x‖ ≤ ‖g_top‖)
    (hψ_bound : (eLpNorm (fun z ↦ w z - (g_top : _ → _) z) 2
      (volume.restrict (Q : Set _))).toReal < ε / (3 * (1 + (2 : ℝ) ^ ((d : ℝ) / 2))))
    (hm_bound : (eLpNorm (fun x ↦ θ • w (θ • x + (1 - θ) • xc) - w x) 2
      (volume.restrict (Q : Set _))).toReal < ε / 3) :
    (eLpNorm (fun x ↦ (g_grad : _ → _) x - θ • (g_top : _ → _) (θ • x + (1 - θ) • xc))
      2 (volume.restrict (Q : Set _))).toReal < ε := by
  let C_d : ℝ := 1 + (2 : ℝ) ^ ((d : ℝ) / 2)
  have hCd_pos : 0 < C_d := by positivity
  let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ θ • x + (1 - θ) • xc
  have hH_cont : Continuous H := (continuous_const_smul θ).add continuous_const
  have hw_ae_top : (fun x ↦ w x - (g_top : _ → _) x) =ᵐ[volume.restrict (Q : Set _)]
      fun x ↦ w x - g_grad x :=
    hg_ae.mono fun x hx ↦ by dsimp only; rw [hx]
  have ht1_mem : MemLp (fun x ↦ (g_grad : _ → _) x - w x) 2 (volume.restrict (Q : Set _)) :=
    (Lp.memLp g_grad).sub hw_mem
  have ht2_mem : MemLp (fun x ↦ w x - θ • w (H x)) 2 (volume.restrict (Q : Set _)) := by
    have hwH_cont : Continuous (fun x ↦ θ • w (H x)) :=
      (continuous_const_smul θ).comp (hw_cont.comp hH_cont)
    refine hw_mem.sub (MemLp.of_bound hwH_cont.aestronglyMeasurable (θ * ‖g_top‖)
      (.of_forall fun z ↦ ?_))
    rw [norm_smul, Real.norm_of_nonneg hθ0.le]
    exact mul_le_mul_of_nonneg_left (hw_bd _) hθ0.le
  have ht3_fin : eLpNorm (fun z ↦ w z - (g_top : _ → _) z) 2 (volume.restrict (Q : Set _)) ≠ ⊤ := by
    rw [eLpNorm_congr_ae hw_ae_top]; exact (hw_mem.sub (Lp.memLp g_grad)).eLpNorm_ne_top
  obtain ⟨ht3_mem, ht3_bd⟩ := eLpNorm_homothety_sub_bound Q xc hθ_half hθ0 hθ1 hmaps
    (fun z ↦ w z - (g_top : _ → _) z)
    (hw_cont.aestronglyMeasurable.sub (Lp.aestronglyMeasurable g_top)) ht3_fin hψ_bound
  have ht1_bd : (eLpNorm (fun x ↦ (g_grad : _ → _) x - w x) 2
      (volume.restrict (Q : Set _))).toReal < ε / (3 * C_d) := by
    have heq : eLpNorm (fun x ↦ (g_grad : _ → _) x - w x) 2 (volume.restrict (Q : Set _)) =
        eLpNorm (fun z ↦ w z - (g_top : _ → _) z) 2 (volume.restrict (Q : Set _)) := by
      rw [eLpNorm_congr_ae hw_ae_top]
      exact eLpNorm_congr_norm_ae ht1_mem.aestronglyMeasurable
        (hw_mem.sub (Lp.memLp g_grad)).aestronglyMeasurable (.of_forall fun z ↦ norm_sub_rev _ _)
    rw [heq]; exact hψ_bound
  have ht2_bd : (eLpNorm (fun x ↦ w x - θ • w (H x)) 2 (volume.restrict (Q : Set _))).toReal <
      ε / 3 := by
    have haesm_neg : AEStronglyMeasurable (fun x ↦ θ • w (H x) - w x)
        (volume.restrict (Q : Set _)) :=
      (((continuous_const_smul θ).comp (hw_cont.comp hH_cont)).sub hw_cont).aestronglyMeasurable
    have heq : eLpNorm (fun x ↦ w x - θ • w (H x)) 2 (volume.restrict (Q : Set _)) =
        eLpNorm (fun x ↦ θ • w (H x) - w x) 2 (volume.restrict (Q : Set _)) :=
      eLpNorm_congr_norm_ae ht2_mem.aestronglyMeasurable haesm_neg
        (.of_forall fun z ↦ norm_sub_rev _ _)
    rw [heq]; exact hm_bound
  have htri_all := eLpNorm_add3_toReal_le
    (fun x ↦ (g_grad : _ → _) x - θ • (g_top : _ → _) (θ • x + (1 - θ) • xc))
    ht1_mem ht2_mem ht3_mem fun x ↦ by
      change (g_grad : _ → _) x - θ • (g_top : _ → _) (H x) =
        ((g_grad : _ → _) x - w x) + (w x - θ • w (H x)) + θ • (w (H x) - (g_top : _ → _) (H x))
      rw [smul_sub]; abel
  have ht3_bd' : (eLpNorm (fun x ↦ θ • (w (θ • x + (1 - θ) • xc) -
      (g_top : _ → _) (θ • x + (1 - θ) • xc))) 2 (volume.restrict (Q : Set _))).toReal ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * (ε / (3 * C_d)) := ht3_bd
  have h12 : ε / (3 * C_d) + ε / 3 + (2 : ℝ) ^ ((d : ℝ) / 2) * (ε / (3 * C_d)) = 2 * ε / 3 := by
    dsimp only [C_d]; field_simp [hCd_pos.ne']; ring
  linarith [htri_all, ht1_bd, ht2_bd, ht3_bd', h12]

private lemma homothety_smoothField_step {d : ℕ} (Q : Opens (EuclideanSpace ℝ (Fin d)))
    (hQ_fin : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))))
    (xc : EuclideanSpace ℝ (Fin d)) (u₁_top : TauCeti.W1p volume Q ⊤)
    (ψ₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {θ ε : ℝ} (hε : 0 < ε) (hθ_half : (1 / 2 : ℝ) ≤ θ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hmaps : MapsTo (fun x ↦ θ • x + (1 - θ) • xc) (Q : Set _) (Q : Set _))
    (hψ_bound : (eLpNorm (fun z ↦ TauCeti.Wkp.smoothField ψ₀
      (TauCeti.W1p.gradient (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top u₁_top)) z -
      (TauCeti.W1p.gradient u₁_top : _ → _) z) 2 (volume.restrict (Q : Set _))).toReal <
      ε / (3 * (1 + (2 : ℝ) ^ ((d : ℝ) / 2))))
    (hm_bound : (eLpNorm (fun x ↦ θ • TauCeti.Wkp.smoothField ψ₀
        (TauCeti.W1p.gradient (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top u₁_top))
          (θ • x + (1 - θ) • xc) -
        TauCeti.Wkp.smoothField ψ₀
          (TauCeti.W1p.gradient (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top u₁_top)) x) 2
      (volume.restrict (Q : Set _))).toReal < ε / 3) :
    (eLpNorm (fun x ↦
      (TauCeti.W1p.gradient (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top u₁_top) : _ → _) x -
      θ • (TauCeti.W1p.gradient u₁_top : _ → _) (θ • x + (1 - θ) • xc))
      2 (volume.restrict (Q : Set _))).toReal < ε := by
  let g_grad := TauCeti.W1p.gradient (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top u₁_top)
  let w := TauCeti.Wkp.smoothField ψ₀ g_grad
  have hw_cont : Continuous w := (TauCeti.Wkp.contDiff_smoothField ψ₀ _).continuous
  have hw_sm_eq : w = TauCeti.Wkp.smoothField ψ₀ (TauCeti.W1p.gradient u₁_top) :=
    (smoothField_gradient_ofExponentLE Q hQ_fin ψ₀ u₁_top).symm
  have hw_bd : ∀ x, ‖w x‖ ≤ ‖TauCeti.W1p.gradient u₁_top‖ := fun x ↦ by
    rw [hw_sm_eq]; exact TauCeti.Wkp.norm_smoothField_top_le ψ₀ _ x
  have hw_mem : MemLp w 2 (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) :=
    MemLp.of_bound hw_cont.aestronglyMeasurable _ (.of_forall hw_bd)
  exact homothety_smoothField_step_aux Q hQ_fin xc hθ_half hθ0 hθ1 hε hmaps g_grad
    (TauCeti.W1p.gradient u₁_top)
    (Filter.EventuallyEq.of_eq
      (TauCeti.W1p.coeFn_gradient_ofExponentLE (p := 2) (q := ⊤) le_top u₁_top))
    w hw_cont hw_mem hw_bd hψ_bound hm_bound

private lemma tendsto_eLpNorm_smoothField_sub_top {d : ℕ}
    (Q : Opens (EuclideanSpace ℝ (Fin d)))
    (_hQ_fin : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))))
    {φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d))}
    (hφ : Filter.Tendsto (fun n ↦ (φ n).rOut) Filter.atTop (nhds 0))
    (u₁_top : TauCeti.W1p volume Q ⊤) :
    let u₁ : TauCeti.W1p volume Q 2 := TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top u₁_top
    Filter.Tendsto (fun n ↦
      (eLpNorm (fun z ↦ TauCeti.Wkp.smoothField (φ n) (TauCeti.W1p.gradient u₁) z -
        (TauCeti.W1p.gradient u₁_top : _ → _) z) 2 (volume.restrict (Q : Set _))).toReal)
      Filter.atTop (nhds 0) := by
  intro u₁
  have h1 : Filter.Tendsto (fun n ↦ eLpNorm
      (fun z ↦ TauCeti.Wkp.smoothField (φ n) (TauCeti.W1p.gradient u₁) z -
        (TauCeti.W1p.gradient u₁_top : _ → _) z) 2 (volume.restrict (Q : Set _)))
      Filter.atTop (nhds 0) := by
    have hcoe : (TauCeti.W1p.gradient u₁ : _ → _) = TauCeti.W1p.gradient u₁_top :=
      TauCeti.W1p.coeFn_gradient_ofExponentLE (p := 2) (q := ⊤) le_top u₁_top
    refine (TauCeti.Wkp.tendsto_eLpNorm_smoothField_sub (p := (2 : ℝ≥0∞)) (Omega := Q)
      (mu := volume) (by norm_num) hφ (TauCeti.W1p.gradient u₁)).congr fun n ↦ ?_
    change eLpNorm (fun z ↦ TauCeti.Wkp.smoothField (φ n) (TauCeti.W1p.gradient u₁) z -
        (TauCeti.W1p.gradient u₁ : _ → _) z) 2 (volume.restrict (Q : Set _)) = _
    rw [hcoe]
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1

private lemma homothety_smoothField_tendsto {d : ℕ}
    (Q : Opens (EuclideanSpace ℝ (Fin d)))
    (hQ_fin : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))))
    (hQ_comp : IsCompact (closure (Q : Set (EuclideanSpace ℝ (Fin d)))))
    (xc : EuclideanSpace ℝ (Fin d)) {θ_seq : ℕ → ℝ}
    (hθ_tendsto : Filter.Tendsto θ_seq Filter.atTop (nhds 1))
    (hθ_bounds : ∀ m : ℕ, (1 / 2 : ℝ) ≤ θ_seq m ∧ 0 < θ_seq m ∧ θ_seq m < 1)
    (hmaps_seq : ∀ m : ℕ, MapsTo (fun x ↦ θ_seq m • x + (1 - θ_seq m) • xc) (Q : Set _) (Q : Set _))
    (u₁_top : TauCeti.W1p volume Q ⊤) :
    let u₁ : TauCeti.W1p volume Q 2 := TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top u₁_top
    let g_grad := TauCeti.W1p.gradient u₁
    Filter.Tendsto (fun m : ℕ ↦
      (eLpNorm (fun x ↦ g_grad x - θ_seq m •
        (TauCeti.W1p.gradient u₁_top : _ → _) (θ_seq m • x + (1 - θ_seq m) • xc))
        2 (volume.restrict (Q : Set _))).toReal) Filter.atTop (nhds 0) := by
  intro u₁ g_grad
  rw [Metric.tendsto_nhds]; intro ε hε
  let ψ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ContDiffBump.shrinking zero_lt_one
  have hψ_real := tendsto_eLpNorm_smoothField_sub_top Q hQ_fin
    (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) u₁_top
  let C_d : ℝ := 1 + (2 : ℝ) ^ ((d : ℝ) / 2)
  have hCd_pos : 0 < C_d := by positivity
  obtain ⟨n₀, hn₀⟩ := ((Metric.tendsto_nhds.mp hψ_real) (ε / (3 * C_d)) (by positivity)).exists
  have hψ_bound : (eLpNorm (fun z ↦ TauCeti.Wkp.smoothField (ψ n₀) (TauCeti.W1p.gradient u₁) z -
      (TauCeti.W1p.gradient u₁_top : _ → _) z) 2 (volume.restrict (Q : Set _))).toReal <
      ε / (3 * C_d) := by
    simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hn₀
  let w := TauCeti.Wkp.smoothField (ψ n₀) (TauCeti.W1p.gradient u₁)
  have hw_cont : Continuous w := (TauCeti.Wkp.contDiff_smoothField (ψ n₀) _).continuous
  filter_upwards [(Metric.tendsto_nhds.mp
    ((eLpNorm_smooth_homothety_sub_tendsto xc hQ_comp w hw_cont).comp hθ_tendsto))
    (ε / 3) (by positivity)] with m hm
  have hm_bound : (eLpNorm (fun x ↦ θ_seq m • w (θ_seq m • x + (1 - θ_seq m) • xc) - w x) 2
      (volume.restrict (Q : Set _))).toReal < ε / 3 := by
    simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hm
  obtain ⟨hθ_half, hθ0, hθ1⟩ := hθ_bounds m
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact homothety_smoothField_step Q hQ_fin xc u₁_top (ψ n₀) hε hθ_half hθ0 hθ1
    (hmaps_seq m) hψ_bound hm_bound

private lemma ae_gradient_smoothField_homothety {d r : ℕ}
    (Q : Opens (EuclideanSpace ℝ (Fin d)))
    (hQ_bd : Bornology.IsBounded (Q : Set (EuclideanSpace ℝ (Fin d))))
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (xc : EuclideanSpace ℝ (Fin d)) {θ : ℝ}
    (u : TauCeti.Wkp volume Q ⊤ (r + 2))
    (hmaps_Q : MapsTo (fun x ↦ θ • x + (1 - θ) • xc)
      (Q : Set (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d))))
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (hφ_ball : ∀ z ∈ (U : Set (EuclideanSpace ℝ (Fin d))),
      Metric.closedBall z φ.rOut ⊆ (Q : Set (EuclideanSpace ℝ (Fin d))))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg_eq : ∀ x, g x =
      TauCeti.Wkp.smoothField φ (TauCeti.Wkp.value (r + 2) u) (θ • x + (1 - θ) • xc))
    (hg_cd : ContDiff ℝ (1 : ℕ) g) :
    (TauCeti.Wkp.iteratedGradient 0 (contDiffToWkp Q hQ_bd 1 g hg_cd) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ θ • TauCeti.Wkp.smoothField φ
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder (r + 1) u)) (θ • x + (1 - θ) • xc) := by
  let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ θ • x + (1 - θ) • xc
  let u₁_top : TauCeti.W1p volume Q ⊤ := TauCeti.Wkp.firstOrder (r + 1) u
  let u₁_wkp : TauCeti.Wkp volume Q ⊤ 1 := u₁_top
  have hval_eq : TauCeti.Wkp.smoothField φ (TauCeti.Wkp.value (r + 2) u) =
      TauCeti.Wkp.smoothField φ (TauCeti.Wkp.value 1 u₁_wkp) := by
    rw [← TauCeti.Wkp.value_firstOrder (r + 1) u, TauCeti.Wkp.value_one]
  filter_upwards [iteratedGradient_zero_contDiffToWkp_ae Q hQ_bd g hg_cd,
    ae_restrict_mem Q.isOpen.measurableSet] with x hx_ae hxQ
  rw [hx_ae]
  have hs_diff : DifferentiableAt ℝ
      (TauCeti.Wkp.smoothField φ (TauCeti.Wkp.value (r + 2) u)) (H x) :=
    ((TauCeti.Wkp.contDiff_smoothField φ _).differentiable (by simp)).differentiableAt
  have hH_cd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ θ • z + (1 - θ) • xc)
      (θ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    ((hasFDerivAt_id x (𝕜 := ℝ)).const_smul θ).add_const ((1 - θ) • xc)
  have hcomp := hs_diff.hasFDerivAt.comp x hH_cd
  have hgrad_fd : ∇ g x =
      θ • ∇ (TauCeti.Wkp.smoothField φ (TauCeti.Wkp.value (r + 2) u)) (H x) := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    ext v; rw [map_smul, toDual_gradient, toDual_gradient]
    have hfn_eq : g = TauCeti.Wkp.smoothField φ (TauCeti.Wkp.value (r + 2) u) ∘ H :=
      funext hg_eq
    rw [hfn_eq, hcomp.fderiv]; simp [smul_apply]
  rw [hgrad_fd, hval_eq,
    TauCeti.Wkp.gradient_smoothField u₁_wkp φ (H x) (hφ_ball (H x) (hmaps_Q hxQ))]
  have h0 := TauCeti.Wkp.iteratedGradient_zero u₁_wkp
  exact congrArg (fun F ↦ θ • TauCeti.Wkp.smoothField φ F (H x)) h0

private lemma eLpNorm_moll_homothety_le {d : ℕ} (Q : Opens (EuclideanSpace ℝ (Fin d)))
    (xc : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ0 : 0 < θ)
    (hmaps_QQ : MapsTo (fun x ↦ θ • x + (1 - θ) • xc) (Q : Set _) (Q : Set _))
    (G_top : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Q : Set _)))
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hw_cont : Continuous w)
    (hm_fin : eLpNorm (fun z ↦ w z - (G_top : _ → _) z) 2 (volume.restrict (Q : Set _)) ≠ ⊤)
    (psi_grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hpsi_ae : psi_grad =ᵐ[volume.restrict (Q : Set _)]
      fun x ↦ θ • (w (θ • x + (1 - θ) • xc) - (G_top : _ → _) (θ • x + (1 - θ) • xc))) :
    (eLpNorm psi_grad 2 (volume.restrict (Q : Set _))).toReal ≤
      (θ * θ ^ (-(d : ℝ) / 2)) *
        (eLpNorm (fun z ↦ w z - (G_top : _ → _) z) 2 (volume.restrict (Q : Set _))).toReal := by
  have h1 : eLpNorm psi_grad 2 (volume.restrict (Q : Set _)) =
      eLpNorm (fun x ↦ θ • (w (θ • x + (1 - θ) • xc) - (G_top : _ → _) (θ • x + (1 - θ) • xc)))
        2 (volume.restrict (Q : Set _)) := eLpNorm_congr_ae hpsi_ae
  have h2 := eLpNorm_smul_homothety_le (f := fun z ↦ w z - (G_top : _ → _) z) Q hθ0 xc hmaps_QQ
    (hw_cont.aestronglyMeasurable.sub (Lp.aestronglyMeasurable G_top))
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm_fin) (h1.le.trans h2)
  rwa [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg hθ0.le (Real.rpow_nonneg hθ0.le _))] at hto

private lemma wkpTop_homothety_moll_grad_conv {d r : ℕ} (Q : Opens (EuclideanSpace ℝ (Fin d)))
    (hQ_fin : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))))
    (hQ_bd : Bornology.IsBounded (Q : Set (EuclideanSpace ℝ (Fin d))))
    (U : Opens (EuclideanSpace ℝ (Fin d))) (hU_le : U ≤ Q)
    (xc : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ0 : 0 < θ) (_hθ1 : θ < 1)
    (u : TauCeti.Wkp volume Q ⊤ (r + 2))
    (hmaps_Q : MapsTo (fun x ↦ θ • x + (1 - θ) • xc)
      (Q : Set (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d))))
    (φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (hφ_tendsto : Filter.Tendsto (fun n ↦ (φ n).rOut) Filter.atTop (nhds 0))
    (hφ_ball : ∀ n, ∀ z ∈ (U : Set (EuclideanSpace ℝ (Fin d))),
      Metric.closedBall z (φ n).rOut ⊆ (Q : Set (EuclideanSpace ℝ (Fin d))))
    (g_fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hg_fn_eq : ∀ n x, g_fn n x =
      TauCeti.Wkp.smoothField (φ n) (TauCeti.Wkp.value (r + 2) u) (θ • x + (1 - θ) • xc))
    (hg_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (g_fn n)) :
    let u₁_top : TauCeti.W1p volume Q ⊤ := TauCeti.Wkp.firstOrder (r + 1) u
    let W_field : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ θ • (TauCeti.W1p.gradient u₁_top : _ → _) (θ • x + (1 - θ) • xc)
    Filter.Tendsto (fun n ↦
      (eLpNorm (fun x ↦ (TauCeti.Wkp.iteratedGradient 0 (contDiffToWkp Q hQ_bd 1
          (g_fn n) ((hg_cd n).of_le (by simp))) : _ → _) x - W_field x)
        2 (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d))))).toReal)
      Filter.atTop (nhds 0) := by
  intro u₁_top W_field
  let u₁ : TauCeti.W1p volume Q 2 := TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top u₁_top
  let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ θ • x + (1 - θ) • xc
  have hmaps_QQ : MapsTo H (Q : Set (EuclideanSpace ℝ (Fin d)))
      (Q : Set (EuclideanSpace ℝ (Fin d))) := fun x hx ↦ hU_le (hmaps_Q hx)
  have hsub_tend := tendsto_eLpNorm_smoothField_sub_top Q hQ_fin hφ_tendsto u₁_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hsub_tend.const_mul (θ * θ ^ (-(d : ℝ) / 2)))
    (fun _ ↦ ENNReal.toReal_nonneg) fun n ↦ ?_
  have hsm_grad := smoothField_gradient_ofExponentLE Q hQ_fin (φ n) u₁_top
  have hgrad_n := ae_gradient_smoothField_homothety Q hQ_bd U xc u hmaps_Q (φ n) (hφ_ball n)
    (g_fn n) (hg_fn_eq n) ((hg_cd n).of_le (by simp))
  have hpsi_ae : (fun x ↦ (TauCeti.Wkp.iteratedGradient 0 (contDiffToWkp Q hQ_bd 1 (g_fn n)
        ((hg_cd n).of_le (by simp))) : _ → _) x - W_field x) =ᵐ[volume.restrict (Q : Set _)]
      fun x ↦ θ • (TauCeti.Wkp.smoothField (φ n) (TauCeti.W1p.gradient u₁) (H x) -
        (TauCeti.W1p.gradient u₁_top : _ → _) (H x)) :=
    hgrad_n.mono fun x hx ↦ by
      have h1 : (TauCeti.Wkp.iteratedGradient 0 (contDiffToWkp Q hQ_bd 1 (g_fn n)
          ((hg_cd n).of_le (by simp))) : _ → _) x =
          θ • TauCeti.Wkp.smoothField (φ n) (TauCeti.W1p.gradient u₁) (H x) :=
        hx.trans (by rw [hsm_grad])
      change (TauCeti.Wkp.iteratedGradient 0 (contDiffToWkp Q hQ_bd 1 (g_fn n)
        ((hg_cd n).of_le (by simp))) : _ → _) x -
        θ • (TauCeti.W1p.gradient u₁_top : _ → _) (H x) =
        θ • (TauCeti.Wkp.smoothField (φ n) (TauCeti.W1p.gradient u₁) (H x) -
          (TauCeti.W1p.gradient u₁_top : _ → _) (H x))
      rw [h1, smul_sub]
  have hw_mem : MemLp (TauCeti.Wkp.smoothField (φ n) (TauCeti.W1p.gradient u₁)) 2
      (volume.restrict (Q : Set _)) :=
    MemLp.of_bound (TauCeti.Wkp.contDiff_smoothField (φ n) _).continuous.aestronglyMeasurable
      ‖TauCeti.W1p.gradient u₁_top‖ (.of_forall fun z ↦ by
        rw [← hsm_grad]; exact TauCeti.Wkp.norm_smoothField_top_le (φ n) _ z)
  have hm_fin : eLpNorm (fun z ↦ TauCeti.Wkp.smoothField (φ n) (TauCeti.W1p.gradient u₁) z -
        (TauCeti.W1p.gradient u₁_top : _ → _) z) 2 (volume.restrict (Q : Set _)) ≠ ⊤ := by
    have hcoe : (TauCeti.W1p.gradient u₁ : _ → _) = TauCeti.W1p.gradient u₁_top :=
      TauCeti.W1p.coeFn_gradient_ofExponentLE (p := 2) (q := ⊤) le_top u₁_top
    rw [← hcoe]
    exact (hw_mem.sub (Lp.memLp (TauCeti.W1p.gradient u₁))).eLpNorm_ne_top
  exact eLpNorm_moll_homothety_le Q xc hθ0 hmaps_QQ (TauCeti.W1p.gradient u₁_top)
    (TauCeti.Wkp.smoothField (φ n) (TauCeti.W1p.gradient u₁))
    (TauCeti.Wkp.contDiff_smoothField (φ n) _).continuous hm_fin _ hpsi_ae

private lemma wkpTop_homothety_moll_bd {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    {a b : Fin d → ℝ} {M : Fin d → ℕ} (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k)
    {C : ℝ} (hsmooth : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContDiff ℝ (r + 2 : ℕ) g)
      {B : ℝ}, 0 ≤ B → (∀ x ∈ closure (openBox a b : Set (EuclideanSpace ℝ (Fin d))),
        ‖iteratedFDeriv ℝ (r + 2) g x‖ ≤ B) →
      ‖TauCeti.Wkp.iteratedGradient 0 (contDiffToWkp (openBox a b) (isBounded_openBox a b) 1 g
          (hg.of_le (by exact_mod_cast Nat.le_add_left 1 (r + 1)))) -
        cartesianPPRToLpLM a b M r hab hM2 hr (fun ν ↦ g (cartesianNode a b M r ν))‖ ≤
        C * ((∏ k, (b k - a k)) ^ ((1 : ℝ) / 2)) * (cartesianMeshSize a b M) ^ (r + 1) * B)
    (u : TauCeti.Wkp volume (openBox a b) ⊤ (r + 2)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContinuousOn f (closure (openBox a b : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : (TauCeti.Wkp.value (r + 2) u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))] f)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let Q := openBox a b
    let xc : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k ↦ (a k + b k) / 2)
    let u₁_top : TauCeti.W1p volume Q ⊤ := TauCeti.Wkp.firstOrder (r + 1) u
    let _instQ : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (volume_openBox_ne_top a b).lt_top⟩
    let g_grad := TauCeti.W1p.gradient (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top u₁_top)
    let RHS : ℝ := C * ((∏ k, (b k - a k)) ^ ((1 : ℝ) / 2)) *
      (cartesianMeshSize a b M) ^ (r + 1) * ‖TauCeti.Wkp.iteratedGradient (r + 1) u‖
    ‖g_grad - cartesianPPRToLpLM a b M r hab hM2 hr
        (fun ν ↦ f (θ • cartesianNode a b M r ν + (1 - θ) • xc))‖ ≤
      RHS + (eLpNorm (fun x ↦ g_grad x - θ •
        (TauCeti.W1p.gradient u₁_top : _ → _) (θ • x + (1 - θ) • xc))
        2 (volume.restrict (Q : Set _))).toReal := by
  dsimp only
  let Q := openBox a b
  let xc : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k ↦ (a k + b k) / 2)
  let u₁_top : TauCeti.W1p volume Q ⊤ := TauCeti.Wkp.firstOrder (r + 1) u
  have hQ_fin : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_openBox_ne_top a b).lt_top⟩
  let u₁ := TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top u₁_top
  let g_grad := TauCeti.W1p.gradient u₁
  let pprLM := cartesianPPRToLpLM a b M r hab hM2 hr
  let RHS : ℝ := C * ((∏ k, (b k - a k)) ^ ((1 : ℝ) / 2)) *
    (cartesianMeshSize a b M) ^ (r + 1) * ‖TauCeti.Wkp.iteratedGradient (r + 1) u‖
  let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ θ • x + (1 - θ) • xc
  obtain ⟨_, hδ_pos, hU_le, hmaps_cl, hball⟩ := homothety_box_props hd hab hθ0 hθ1
  let U : Opens (EuclideanSpace ℝ (Fin d)) := openBox
    (fun k ↦ xc k + ((1 + θ) / 2) * (a k - xc k)) (fun k ↦ xc k + ((1 + θ) / 2) * (b k - xc k))
  have hmaps_Q : MapsTo H (Q : Set (EuclideanSpace ℝ (Fin d)))
      (U : Set (EuclideanSpace ℝ (Fin d))) := fun x hx ↦ hmaps_cl (subset_closure hx)
  have hmaps_QQ : MapsTo H (Q : Set (EuclideanSpace ℝ (Fin d)))
      (Q : Set (EuclideanSpace ℝ (Fin d))) := fun x hx ↦ hU_le (hmaps_Q hx)
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ContDiffBump.shrinking (half_pos hδ_pos)
  have hφ_tendsto :=
    ContDiffBump.tendsto_rOut_shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) (half_pos hδ_pos)
  have hφ_ball : ∀ n, ∀ z ∈ (U : Set (EuclideanSpace ℝ (Fin d))),
      Metric.closedBall z (φ n).rOut ⊆ (Q : Set (EuclideanSpace ℝ (Fin d))) :=
    fun n z hz ↦ (Metric.closedBall_subset_closedBall (by
      rw [ContDiffBump.rOut_shrinking]; exact div_le_self (half_pos hδ_pos).le (by linarith))).trans
      (hball z hz)
  let g_fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
    TauCeti.Wkp.smoothField (φ n) (TauCeti.Wkp.value (r + 2) u) (H x)
  have hg_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (g_fn n) := fun n ↦
    (TauCeti.Wkp.contDiff_smoothField (φ n) _).comp
      ((θ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).contDiff.add contDiff_const)
  have hsmooth_n : ∀ n, ‖TauCeti.Wkp.iteratedGradient 0 (contDiffToWkp Q (isBounded_openBox a b) 1
      (g_fn n) ((hg_cd n).of_le (by simp))) - pprLM (fun ν ↦ g_fn n (cartesianNode a b M r ν))‖ ≤
      RHS := fun n ↦ hsmooth (g_fn n) ((hg_cd n).of_le (by simp)) (norm_nonneg _) fun x hx ↦ by
    let g_tr : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      TauCeti.Wkp.smoothField (φ n) (TauCeti.Wkp.value (r + 2) u) (y + (1 - θ) • xc)
    rw [show g_fn n = fun z ↦ g_tr (θ • z) from rfl,
      TauCeti.norm_iteratedFDeriv_comp_const_smul g_tr θ x (r + 2)]
    dsimp only [g_tr]; rw [iteratedFDeriv_comp_add_right, Real.norm_of_nonneg hθ0.le]
    rw [show θ • x + (1 - θ) • xc = H x from rfl, ← TauCeti.norm_iteratedGradientChain]
    exact (mul_le_mul_of_nonneg_left
      (TauCeti.Wkp.norm_iteratedGradientChain_smoothField_value_top_le (r + 1) u (φ n) (H x)
        (hφ_ball n (H x) (hmaps_cl hx)))
      (pow_nonneg hθ0.le _)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hθ0.le hθ1.le))
  let W_field : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ θ • (TauCeti.W1p.gradient u₁_top : _ → _) (H x)
  have hgrad_conv := wkpTop_homothety_moll_grad_conv Q hQ_fin (isBounded_openBox a b) U hU_le xc
    hθ0 hθ1 u hmaps_Q φ hφ_tendsto hφ_ball g_fn (fun _ _ ↦ rfl) hg_cd
  have hnod_conv : Filter.Tendsto (fun n ↦ pprLM (fun ν ↦ g_fn n (cartesianNode a b M r ν)))
      Filter.atTop (nhds (pprLM (fun ν ↦ f (H (cartesianNode a b M r ν))))) := by
    refine pprLM.continuous_of_finiteDimensional.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun ν ↦ ?_)
    have hHν := hmaps_cl (cartesianNode_mem_closure_openBox hab M r ν)
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨η, hη, hcont_η⟩ := Metric.continuousAt_iff.mp (hf.continuousAt
      (Filter.mem_of_superset (U.isOpen.mem_nhds hHν)
        ((SetLike.coe_subset_coe.mpr hU_le).trans subset_closure))) (ε / 2) (half_pos hε)
    filter_upwards [hφ_tendsto.eventually (gt_mem_nhds hη)] with n hn
    exact (TauCeti.Wkp.dist_smoothField_le (φ n) hu
      (Metric.ball_subset_closedBall.trans (hφ_ball n _ hHν))
      fun y hy ↦ (hcont_η ((Metric.mem_ball.mp hy).trans hn)).le).trans_lt (half_lt_self hε)
  have hW_mem : MemLp W_field 2 (volume.restrict (Q : Set _)) := by
    have hcoe : (TauCeti.W1p.gradient u₁ : _ → _) = TauCeti.W1p.gradient u₁_top :=
      TauCeti.W1p.coeFn_gradient_ofExponentLE (p := 2) (q := ⊤) le_top u₁_top
    have htop : eLpNorm (TauCeti.W1p.gradient u₁_top) 2 (volume.restrict (Q : Set _)) < ⊤ := by
      rw [← hcoe]
      exact (Lp.memLp (TauCeti.W1p.gradient u₁)).eLpNorm_lt_top
    exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr <|
      (eLpNorm_smul_homothety_le Q hθ0 xc hmaps_QQ
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u₁_top))).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htop)
  have h_tri_n : ∀ n, ‖g_grad - pprLM (fun ν ↦ f (H (cartesianNode a b M r ν)))‖ ≤
      (eLpNorm (fun x ↦ g_grad x - W_field x) 2 (volume.restrict (Q : Set _))).toReal +
      (eLpNorm (fun x ↦ (TauCeti.Wkp.iteratedGradient 0 (contDiffToWkp Q (isBounded_openBox a b)
          1 (g_fn n) ((hg_cd n).of_le (by simp))) : _ → _) x - W_field x)
        2 (volume.restrict (Q : Set _))).toReal + RHS +
      ‖pprLM (fun ν ↦ g_fn n (cartesianNode a b M r ν)) -
        pprLM (fun ν ↦ f (H (cartesianNode a b M r ν)))‖ := fun n ↦ by
    let gn_grad := TauCeti.Wkp.iteratedGradient 0
      (contDiffToWkp Q (isBounded_openBox a b) 1 (g_fn n) ((hg_cd n).of_le (by simp)))
    have h1 : ‖g_grad - pprLM (fun ν ↦ f (H (cartesianNode a b M r ν)))‖ ≤ ‖g_grad - gn_grad‖ +
        ‖gn_grad - pprLM (fun ν ↦ g_fn n (cartesianNode a b M r ν))‖ +
        ‖pprLM (fun ν ↦ g_fn n (cartesianNode a b M r ν)) -
          pprLM (fun ν ↦ f (H (cartesianNode a b M r ν)))‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ gn_grad _).trans
        (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub gn_grad _ _) _) |>.trans_eq (by ring)
    have h_gn_sub : ‖g_grad - gn_grad‖ ≤
        (eLpNorm (fun x ↦ g_grad x - W_field x) 2 (volume.restrict (Q : Set _))).toReal +
        (eLpNorm (fun x ↦ (gn_grad : _ → _) x - W_field x)
          2 (volume.restrict (Q : Set _))).toReal := by
      have hae : (fun x ↦ (g_grad - gn_grad : _ → _) x) =ᵐ[volume.restrict (Q : Set _)]
          (fun x ↦ g_grad x - W_field x) - (fun x ↦ (gn_grad : _ → _) x - W_field x) := by
        filter_upwards [Lp.coeFn_sub g_grad gn_grad] with x hx
        rw [hx, Pi.sub_apply, Pi.sub_apply]; abel
      rw [Lp.norm_def, eLpNorm_congr_ae hae]
      exact eLpNorm_two_toReal_sub_le ((Lp.memLp g_grad).sub hW_mem) ((Lp.memLp gn_grad).sub hW_mem)
    linarith [hsmooth_n n, h_gn_sub]
  have h_rhs_tend : Filter.Tendsto (fun n ↦
      (eLpNorm (fun x ↦ g_grad x - W_field x) 2 (volume.restrict (Q : Set _))).toReal +
      (eLpNorm (fun x ↦ (TauCeti.Wkp.iteratedGradient 0 (contDiffToWkp Q (isBounded_openBox a b)
          1 (g_fn n) ((hg_cd n).of_le (by simp))) : _ → _) x - W_field x)
        2 (volume.restrict (Q : Set _))).toReal + RHS +
      ‖pprLM (fun ν ↦ g_fn n (cartesianNode a b M r ν)) -
        pprLM (fun ν ↦ f (H (cartesianNode a b M r ν)))‖) Filter.atTop
      (nhds ((eLpNorm (fun x ↦ g_grad x - W_field x) 2 (volume.restrict (Q : Set _))).toReal +
        0 + RHS + 0)) := by
    have hppr_zero : Filter.Tendsto (fun n ↦
        ‖pprLM (fun ν ↦ g_fn n (cartesianNode a b M r ν)) -
          pprLM (fun ν ↦ f (H (cartesianNode a b M r ν)))‖) Filter.atTop (nhds 0) := by
      simpa [dist_eq_norm] using
        hnod_conv.dist (tendsto_const_nhds (x := pprLM (fun ν ↦ f (H (cartesianNode a b M r ν)))))
    exact ((tendsto_const_nhds.add hgrad_conv).add tendsto_const_nhds).add hppr_zero
  have hle_lim := le_of_tendsto_of_tendsto tendsto_const_nhds h_rhs_tend
    (Filter.Eventually.of_forall h_tri_n)
  dsimp only [W_field, H] at hle_lim; linarith

/-- Optimal `O(h^{r+1})` consistency of Cartesian degree-`r` PPR gradient recovery in
`W^{r+2, ∞}(Ω)` across all ambient dimensions `d ≥ 1` on aspect-ratio-bounded hyperrectangle
meshes. -/
theorem exists_cartesianPPR_wkpTop_consistency_const {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ {a b : Fin d → ℝ} {M : Fin d → ℕ} (hab : ∀ k, a k < b k)
      (hM2 : ∀ k, 2 ≤ M k),
      HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (u : TauCeti.Wkp volume (openBox a b) ⊤ (r + 2))
        (f : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn f (closure (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) →
        (TauCeti.Wkp.value (r + 2) u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))] f →
        let _instQ : IsFiniteMeasure
            (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact (volume_openBox_ne_top a b).lt_top⟩
        ‖TauCeti.W1p.gradient
            (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top
              (TauCeti.Wkp.firstOrder (r + 1) u)) -
          cartesianPPRToLpLM a b M r hab hM2 hr
            (fun ν ↦ f (cartesianNode a b M r ν))‖ ≤
          C * ((∏ k, (b k - a k)) ^ ((1 : ℝ) / 2)) *
            (cartesianMeshSize a b M) ^ (r + 1) *
            ‖TauCeti.Wkp.iteratedGradient (r + 1) u‖ := by
  obtain ⟨C, hC_pos, hsmooth⟩ := exists_cartesianPPR_smooth_consistency_const hd hr hγ1
  refine ⟨C, hC_pos, fun {a b M} hab hM2 hγ u f hf hu ↦ ?_⟩
  let Q := openBox a b
  have hQ_fin : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_openBox_ne_top a b).lt_top⟩
  let u₁_top : TauCeti.W1p volume Q ⊤ := TauCeti.Wkp.firstOrder (r + 1) u
  let g_grad := TauCeti.W1p.gradient (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top u₁_top)
  let RHS : ℝ := C * ((∏ k, (b k - a k)) ^ ((1 : ℝ) / 2)) *
    (cartesianMeshSize a b M) ^ (r + 1) * ‖TauCeti.Wkp.iteratedGradient (r + 1) u‖
  let xc : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k ↦ (a k + b k) / 2)
  let θ_seq : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 3)
  have hθ_tendsto : Filter.Tendsto θ_seq Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 3)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [θ_seq] using tendsto_const_nhds.sub h0
  have hθ_bounds : ∀ m : ℕ, (1 / 2 : ℝ) ≤ θ_seq m ∧ 0 < θ_seq m ∧ θ_seq m < 1 := fun m ↦ by
    have h1 : (1 / ((m : ℝ) + 3)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith : (2 : ℝ) ≤ (m : ℝ) + 3)
    have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 3) := one_div_pos.mpr (by positivity)
    exact ⟨by dsimp [θ_seq]; linarith, by dsimp [θ_seq]; linarith, by dsimp [θ_seq]; linarith⟩
  have hmaps_seq : ∀ m : ℕ,
      MapsTo (fun x ↦ θ_seq m • x + (1 - θ_seq m) • xc) (Q : Set _) (Q : Set _) := fun m x hx ↦
    (homothety_box_props hd hab (hθ_bounds m).2.1 (hθ_bounds m).2.2).2.2.1
      ((homothety_box_props hd hab (hθ_bounds m).2.1 (hθ_bounds m).2.2).2.2.2.1
        (subset_closure hx))
  have hmoll_bd : ∀ m : ℕ,
      ‖g_grad - cartesianPPRToLpLM a b M r hab hM2 hr
          (fun ν ↦ f (θ_seq m • cartesianNode a b M r ν + (1 - θ_seq m) • xc))‖ ≤
        RHS + (eLpNorm (fun x ↦ g_grad x - θ_seq m •
          (TauCeti.W1p.gradient u₁_top : _ → _) (θ_seq m • x + (1 - θ_seq m) • xc))
          2 (volume.restrict (Q : Set _))).toReal := fun m ↦
    wkpTop_homothety_moll_bd hd hr hab hM2 (hsmooth hab hM2 hγ) u f hf hu
      (hθ_bounds m).2.1 (hθ_bounds m).2.2
  have hL2_θ_tend := homothety_smoothField_tendsto Q hQ_fin
    (isBounded_openBox a b).isCompact_closure xc hθ_tendsto hθ_bounds hmaps_seq u₁_top
  have hppr_m_tend : Filter.Tendsto (fun m : ℕ ↦
      cartesianPPRToLpLM a b M r hab hM2 hr
        (fun ν ↦ f (θ_seq m • cartesianNode a b M r ν + (1 - θ_seq m) • xc)))
      Filter.atTop (nhds (cartesianPPRToLpLM a b M r hab hM2 hr
        (fun ν ↦ f (cartesianNode a b M r ν)))) := by
    refine (cartesianPPRToLpLM a b M r hab hM2 hr).continuous_of_finiteDimensional.continuousAt
      |>.tendsto.comp (tendsto_pi_nhds.mpr fun ν ↦ ?_)
    have hν_cl := cartesianNode_mem_closure_openBox hab M r ν
    have hH_tend : Filter.Tendsto (fun m : ℕ ↦
        θ_seq m • cartesianNode a b M r ν + (1 - θ_seq m) • xc)
        Filter.atTop (nhds (cartesianNode a b M r ν)) := by
      have h1 := (hθ_tendsto.smul_const (cartesianNode a b M r ν)).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_tendsto).smul_const xc)
      simpa using h1
    have hmem_within : ∀ᶠ m in Filter.atTop,
        θ_seq m • cartesianNode a b M r ν + (1 - θ_seq m) • xc ∈ closure (Q : Set _) :=
      Filter.Eventually.of_forall fun m ↦ by
        have hprops := homothety_box_props hd hab (hθ_bounds m).2.1 (hθ_bounds m).2.2
        exact closure_mono (SetLike.coe_subset_coe.mpr hprops.2.2.1)
          (subset_closure (hprops.2.2.2.1 hν_cl))
    exact (hf.continuousWithinAt hν_cl).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hH_tend, hmem_within⟩)
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hppr_m_tend).norm
    (by simpa [RHS, g_grad, add_zero] using (tendsto_const_nhds (x := RHS)).add hL2_θ_tend)
    (Filter.Eventually.of_forall hmoll_bd)

end SobolevWkpTopConsistency

/-! ### 3. Non-Vacuity & Sharpness Witnesses -/

section Witnesses

private lemma eq_zero_on_open_of_ae_zero_rec {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (U : Opens (EuclideanSpace ℝ (Fin d))) {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : Continuous f) (hae : ∀ᵐ x ∂volume.restrict (U : Set _), f x = 0) :
    ∀ x ∈ U, f x = 0 := fun x hx ↦ by
  by_contra hfx
  have hpos := (U.isOpen.inter (isOpen_compl_singleton.preimage hf)).measure_pos volume ⟨x, hx, hfx⟩
  have h0 := ae_iff.mp hae; rw [Measure.restrict_apply' U.isOpen.measurableSet, inter_comm] at h0
  exact hpos.ne' h0

private lemma contDiff_cubic_x0 :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 3) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 3

private lemma contDiff_quad_2d :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x 0) ^ 2 + x 0 * x 1 + (x 1) ^ 2) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  exact ((p0.contDiff.pow 2).add (p0.contDiff.mul p1.contDiff)).add (p1.contDiff.pow 2)

private lemma hasBoundedAspectRatio_uniform_2d {K : ℕ} (hK : 1 ≤ K) :
    HasBoundedAspectRatio (fun _ : Fin 2 ↦ (0 : ℝ))
      (fun k ↦ ((1 : Fin 2 → ℝ) k - (0 : Fin 2 → ℝ) k) / ((![K, K] : Fin 2 → ℕ) k : ℝ)) 1 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [show (fun k : Fin 2 ↦
      ((1 : Fin 2 → ℝ) k - (0 : Fin 2 → ℝ) k) / ((![K, K] : Fin 2 → ℕ) k : ℝ)) =
      fun _ ↦ 1 / (K : ℝ) from funext fun k ↦ by fin_cases k <;> simp, hasBoundedAspectRatio_iff]
  refine ⟨zero_lt_one, fun _ ↦ one_div_pos.mpr hK_pos, fun k ↦ ?_⟩
  rw [boxMeshSize_def]; simp only [Finset.univ_nonempty, ↓reduceDIte, sub_zero, one_mul]
  exact Finset.sup'_le _ _ fun _ _ ↦ le_rfl

private lemma fderiv_quad_2d (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 + x 0 * x 1 + (x 1) ^ 2) y =
      (2 * y 0 + y 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (y 0 + 2 * y 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (p0 z) ^ 2) ((2 * p0 y) • p0) y := by
    simpa [two_mul, nsmul_eq_mul, mul_comm] using p0.hasFDerivAt.pow 2
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (p1 z) ^ 2) ((2 * p1 y) • p1) y := by
    simpa [two_mul, nsmul_eq_mul, mul_comm] using p1.hasFDerivAt.pow 2
  have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (p0 z) ^ 2 + p0 z * p1 z + (p1 z) ^ 2)
      ((2 * p0 y) • p0 + (p0 y • p1 + p1 y • p0) + (2 * p1 y) • p1) y :=
    (h0.add (p0.hasFDerivAt.mul p1.hasFDerivAt)).add h1
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 + x 0 * x 1 + (x 1) ^ 2) =
      fun z ↦ (p0 z) ^ 2 + p0 z * p1 z + (p1 z) ^ 2 := rfl
  rw [hfun, hsum.fderiv]
  ext v; simp [p0, p1]; ring

private lemma iteratedFDeriv_three_quad_2d (x : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 3 (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (z 0) ^ 2 + z 0 * z 1 + (z 1) ^ 2) x = 0 := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (2 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.proj (0 : Fin 2)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      2 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight (EuclideanSpace.proj (1 : Fin 2))
  have hL0_eq : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (z 0) ^ 2 + z 0 * z 1 + (z 1) ^ 2) = L0 := by
    ext y v; rw [fderiv_quad_2d y]; simp [L0, two_mul]
  have hfd2 : fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (z 0) ^ 2 + z 0 * z 1 + (z 1) ^ 2)) = fun _ ↦ (L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) := by
    rw [hL0_eq]; ext y v w; rw [L0.fderiv]
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, hfd2,
    iteratedFDeriv_const_of_ne one_ne_zero, Pi.zero_apply, norm_zero]

private lemma lp_coeFn_zero_euclideanSpace_2 (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    ((0 : Lp (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))] 0 :=
  Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))

private lemma cartesianMeshSize_uniform_2d {K : ℕ} (_hK : 1 ≤ K) :
    cartesianMeshSize (0 : Fin 2 → ℝ) 1 ![K, K] = 1 / (K : ℝ) := by
  rw [cartesianMeshSize_def, boxMeshSize_def]
  simp only [Finset.univ_nonempty, ↓reduceDIte, Pi.zero_apply, sub_zero]
  refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by fin_cases k <;> simp) ?_
  have h0 : (1 : ℝ) / (K : ℝ) = ((1 : Fin 2 → ℝ) 0 - 0) / ((![K, K] : Fin 2 → ℕ) 0 : ℝ) := by
    simp
  rw [h0]
  exact Finset.le_sup' (fun k : Fin 2 ↦ (1 : Fin 2 → ℝ) k / ((![K, K] : Fin 2 → ℕ) k : ℝ))
    (Finset.mem_univ (0 : Fin 2)) |>.trans_eq' (by simp)

/-- Non-vacuity and sharpness witness on `(0, 1)^2` for `r = 1` on uniform `K × K` meshes
(`K ≥ 2`): `g(x) = x₀^3 ∉ P_2`, the `K = 2` recovery error is strictly positive, and the error
decays at the optimal `O(K^{-2})` rate. -/
theorem exists_cartesianPPR_consistency_cubic_witness :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 3
    g ∉ totalDegreePolySubmodule 2 2 ∧
    (∃ (hab₂ : ∀ k : Fin 2, (0 : Fin 2 → ℝ) k < (1 : Fin 2 → ℝ) k)
       (hM₂ : ∀ k : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) k)
       (hg₁ : ContDiff ℝ (1 : ℕ) g),
      0 < ‖TauCeti.Wkp.iteratedGradient 0
          (contDiffToWkp (openBox (0 : Fin 2 → ℝ) 1) (isBounded_openBox 0 1) 1 g hg₁) -
        cartesianPPRToLpLM (0 : Fin 2 → ℝ) 1 ![2, 2] 1 hab₂ hM₂ le_rfl
          (fun ν ↦ g (cartesianNode (0 : Fin 2 → ℝ) 1 ![2, 2] 1 ν))‖) ∧
    (∃ C > 0, ∀ (K : ℕ) (_hK : 2 ≤ K)
        (hab : ∀ k : Fin 2, (0 : Fin 2 → ℝ) k < (1 : Fin 2 → ℝ) k)
        (hM : ∀ k : Fin 2, 2 ≤ (![K, K] : Fin 2 → ℕ) k)
        (hg₁ : ContDiff ℝ (1 : ℕ) g),
      ‖TauCeti.Wkp.iteratedGradient 0
          (contDiffToWkp (openBox (0 : Fin 2 → ℝ) 1) (isBounded_openBox 0 1) 1 g hg₁) -
        cartesianPPRToLpLM (0 : Fin 2 → ℝ) 1 ![K, K] 1 hab hM le_rfl
          (fun ν ↦ g (cartesianNode (0 : Fin 2 → ℝ) 1 ![K, K] 1 ν))‖ ≤
        C * ((1 : ℝ) / (K : ℝ)) ^ 2) := by
  intro g
  have hnot : g ∉ totalDegreePolySubmodule 2 2 := fun hg_mem ↦ by
    obtain ⟨hab₂, hM₂, hne⟩ := exists_cartesianPPR_not_exact_cubic_witness
    exact hne (cartesianPPR_interp_eq_gradient hab₂ hM₂ le_rfl hg_mem
      (by rw [closure_openBox hab₂]; exact fun _ ↦ ⟨le_rfl, zero_le_one⟩))
  refine ⟨hnot, ?_, ?_⟩
  · obtain ⟨hab₂, hM₂, hne⟩ := exists_cartesianPPR_not_exact_cubic_witness
    refine ⟨hab₂, hM₂, contDiff_cubic_x0.of_le (by simp), norm_pos_iff.mpr fun h0 ↦ ?_⟩
    let Q₀ := openBox (0 : Fin 2 → ℝ) 1
    let u₁ := contDiffToWkp Q₀ (isBounded_openBox 0 1) 1 g (contDiff_cubic_x0.of_le (by simp))
    let ppr := cartesianPPRToLpLM (0 : Fin 2 → ℝ) 1 ![2, 2] 1 hab₂ hM₂ le_rfl
      (fun ν ↦ g (cartesianNode (0 : Fin 2 → ℝ) 1 ![2, 2] 1 ν))
    have h0' : TauCeti.Wkp.iteratedGradient 0 u₁ - ppr = 0 := h0
    have htf : tensorLagrangeFun (0 : Fin 2 → ℝ) 1 ![2, 2] 1
          (fun ν ↦ g (cartesianNode (0 : Fin 2 → ℝ) 1 ![2, 2] 1 ν)) =
        tensorLagrangeInterp (0 : Fin 2 → ℝ) 1 ![2, 2] 1 g :=
      funext fun y ↦ (tensorLagrangeInterp_apply _ _ _ _ g y).symm
    have hae : (fun x ↦ ∇ g x - cartesianPPR (0 : Fin 2 → ℝ) 1 ![2, 2] 1 hab₂ hM₂ le_rfl
        (tensorLagrangeInterp (0 : Fin 2 → ℝ) 1 ![2, 2] 1 g) x)
          =ᵐ[volume.restrict (Q₀ : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.iteratedGradient 0 u₁) ppr,
        iteratedGradient_zero_contDiffToWkp_ae Q₀ (isBounded_openBox 0 1) g _,
        coeFn_cartesianPPRToLpLM_ae hab₂ hM₂ le_rfl
          (fun ν ↦ g (cartesianNode (0 : Fin 2 → ℝ) 1 ![2, 2] 1 ν)),
        lp_coeFn_zero_euclideanSpace_2 Q₀] with x hsub h1 h2 hzero
      have h_eq : ((TauCeti.Wkp.iteratedGradient 0 u₁ - ppr :
          Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Q₀ : Set _))) x) = 0 := by
        rw [h0', hzero, Pi.zero_apply]
      rw [hsub, Pi.sub_apply, h1, h2, htf] at h_eq
      exact h_eq
    have hcont_diff : Continuous (fun x ↦ ∇ g x -
        cartesianPPR (0 : Fin 2 → ℝ) 1 ![2, 2] 1 hab₂ hM₂ le_rfl
          (tensorLagrangeInterp (0 : Fin 2 → ℝ) 1 ![2, 2] 1 g) x) := by
      have hgr_eq : ∇ g = fun x ↦
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
            ((3 * (x 0) ^ 2) • EuclideanSpace.proj (0 : Fin 2)) := by
        ext x; refine congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v _) ?_
        apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
        ext v; rw [toDual_gradient, LinearIsometryEquiv.apply_symm_apply]
        have h0 : HasFDerivAt g ((3 * (x 0) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
          simpa [g, nsmul_eq_mul, mul_comm] using
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).pow 3
        rw [h0.fderiv]
      rw [hgr_eq]
      exact ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2)).smul
          continuous_const)).sub (continuous_cartesianPPR hab₂ hM₂ le_rfl _)
    have hzero_open := eq_zero_on_open_of_ae_zero_rec Q₀ hcont_diff hae
    have hseq : Filter.Tendsto (fun n : ℕ ↦
        WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ) / ((n : ℝ) + 2))) Filter.atTop (nhds 0) := by
      refine (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).continuousAt (x := 0) |>.tendsto.comp ?_
      rw [tendsto_pi_nhds]; intro _
      exact (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (2 : ℝ)))).inv_tendsto_atTop.congr fun n ↦ (one_div _).symm
    have hev_zero : ∀ n : ℕ, ∇ g (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ) / ((n : ℝ) + 2))) -
        cartesianPPR (0 : Fin 2 → ℝ) 1 ![2, 2] 1 hab₂ hM₂ le_rfl
          (tensorLagrangeInterp (0 : Fin 2 → ℝ) 1 ![2, 2] 1 g)
          (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ) / ((n : ℝ) + 2))) = 0 := fun n ↦
      hzero_open _ (mem_openBox_iff.mpr fun k ↦ by
        have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        exact ⟨one_div_pos.mpr hp, (div_lt_one hp).mpr (by linarith)⟩)
    exact hne (sub_eq_zero.mp (tendsto_nhds_unique ((hcont_diff.continuousAt (x := 0)).tendsto.comp
      hseq) (tendsto_const_nhds.congr fun n ↦ (hev_zero n).symm))).symm
  · obtain ⟨C₀, hC₀_pos, hsm⟩ := exists_cartesianPPR_smooth_consistency_const
      (d := 2) (r := 1) (γ := 1) (by omega) le_rfl le_rfl
    have h01 : openBox (0 : Fin 2 → ℝ) 1 =
        openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ 1) := by congr 1
    obtain ⟨x₀, _, hx₀⟩ := (isBounded_openBox 0 1).isCompact_closure.exists_isMaxOn
      ⟨0, by rw [h01, closure_openBox (fun _ ↦ zero_lt_one)]; exact fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
      ((contDiff_cubic_x0.continuous_iteratedFDeriv (m := 3) (by simp)).norm.continuousOn)
    let B : ℝ := ‖iteratedFDeriv ℝ 3 g x₀‖ + 1
    refine ⟨C₀ * B, mul_pos hC₀_pos (by positivity), fun K _hK hab hM hg₁ ↦ ?_⟩
    have h1 := hsm hab hM (hasBoundedAspectRatio_uniform_2d (by omega)) g
      (contDiff_cubic_x0.of_le (by simp)) (by positivity : 0 ≤ B) fun x hx ↦
        (hx₀ hx).trans (by dsimp [B]; linarith)
    have hvol1 : (∏ k : Fin 2, ((1 : Fin 2 → ℝ) k - (0 : Fin 2 → ℝ) k)) ^ ((1 : ℝ) / 2) = 1 := by
      simp
    have hu_eq : contDiffToWkp (openBox (0 : Fin 2 → ℝ) 1) (isBounded_openBox 0 1) 1 g hg₁ =
        contDiffToWkp (openBox (0 : Fin 2 → ℝ) 1) (isBounded_openBox 0 1) 1 g
          (contDiff_cubic_x0.of_le (by simp)) :=
      TauCeti.Wkp.ext 1 (Lp.ext ((value_contDiffToWkp_ae _ _ 1 g _).trans
        (value_contDiffToWkp_ae _ _ 1 g _).symm))
    rw [hu_eq]
    calc ‖TauCeti.Wkp.iteratedGradient 0
            (contDiffToWkp (openBox (0 : Fin 2 → ℝ) 1) (isBounded_openBox 0 1) 1 g
              (contDiff_cubic_x0.of_le (by simp))) -
          cartesianPPRToLpLM (0 : Fin 2 → ℝ) 1 ![K, K] 1 hab hM le_rfl
            (fun ν ↦ g (cartesianNode (0 : Fin 2 → ℝ) 1 ![K, K] 1 ν))‖
        ≤ C₀ * ((∏ k : Fin 2, ((1 : Fin 2 → ℝ) k - (0 : Fin 2 → ℝ) k)) ^ ((1 : ℝ) / 2)) *
            (cartesianMeshSize (0 : Fin 2 → ℝ) 1 ![K, K]) ^ (1 + 1) * B := h1
      _ = C₀ * B * ((1 : ℝ) / (K : ℝ)) ^ 2 := by
          rw [hvol1, cartesianMeshSize_uniform_2d (by omega)]; ring

/-- Exactness witness on `(0, 1)^2` for `r = 1`, `M = ![3, 3]`: for `q(x) = x₀^2 + x₀ x₁ + x₁^2
∈ P_2`, the recovery error vanishes identically in both `H^3` and `W^{3, ∞}` while
`‖G_h(I_h^1 q)‖_{L^2} > 0`. -/
theorem exists_cartesianPPR_exact_quadratic_zero_error_witness :
    let a : Fin 2 → ℝ := 0
    let b : Fin 2 → ℝ := 1
    let M : Fin 2 → ℕ := ![3, 3]
    let hab : ∀ k : Fin 2, a k < b k := fun _ ↦ zero_lt_one
    let hM : ∀ k : Fin 2, 2 ≤ M k := fun k ↦ by fin_cases k <;> decide
    let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + x 0 * x 1 + (x 1) ^ 2
    ∃ (u2 : TauCeti.Wkp volume (openBox a b) 2 3)
      (utop : TauCeti.Wkp volume (openBox a b) ⊤ 3),
      (TauCeti.Wkp.value 3 u2 : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (openBox a b : Set _)] q ∧
      (TauCeti.Wkp.value 3 utop : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (openBox a b : Set _)] q ∧
      sobolevSeminorm (openBox a b) 3 3 le_rfl u2 = 0 ∧
      TauCeti.Wkp.iteratedGradient 2 utop = 0 ∧
      ‖TauCeti.Wkp.iteratedGradient 0 (lowerOrderN (openBox a b) (by omega : 1 ≤ 3) u2) -
        cartesianPPRToLpLM a b M 1 hab hM le_rfl
          (fun ν ↦ q (cartesianNode a b M 1 ν))‖ = 0 ∧
      (let _instQ : IsFiniteMeasure
          (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (volume_openBox_ne_top a b).lt_top⟩
       ‖TauCeti.W1p.gradient
           (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top (TauCeti.Wkp.firstOrder 2 utop)) -
         cartesianPPRToLpLM a b M 1 hab hM le_rfl
           (fun ν ↦ q (cartesianNode a b M 1 ν))‖ = 0) ∧
      0 < ‖cartesianPPRToLpLM a b M 1 hab hM le_rfl
          (fun ν ↦ q (cartesianNode a b M 1 ν))‖ := by
  intro a b M hab hM q
  let Q := openBox a b
  have hq_mem : q ∈ totalDegreePolySubmodule 2 2 := by
    rw [show q = monomialFun ![2, 0] + (monomialFun ![1, 1] + monomialFun ![0, 2]) from by
      ext x; simp [q, monomialFun_def, Fin.prod_univ_two]; ring]
    exact Submodule.add_mem _ (monomialFun_mem_totalDegreePolySubmodule (by decide))
      (Submodule.add_mem _ (monomialFun_mem_totalDegreePolySubmodule (by decide))
        (monomialFun_mem_totalDegreePolySubmodule (by decide)))
  let q_c : coordPolySubmodule (fun _ : Fin 2 ↦ 2) :=
    ⟨q, totalDegreePolySubmodule_le_coordPolySubmodule (fun _ ↦ le_rfl) hq_mem⟩
  let u2 : TauCeti.Wkp volume Q 2 3 := polyToWkp Q (isBounded_openBox a b) 3 q_c
  obtain ⟨utop, hutop_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (p := (⊤ : ℝ≥0∞)) (mu := volume) (Omega := Q) 3 isOpen_univ
    (contDiff_quad_2d.of_le (by simp)).contDiffOn
    (isBounded_openBox a b).isCompact_closure subset_closure (subset_univ _)
  have hu2_ae := value_polyToWkp_ae Q (isBounded_openBox a b) 3 q_c
  have h3_ae : iteratedFDeriv ℝ 3 q =ᵐ[volume.restrict (Q : Set _)] 0 :=
    .of_forall iteratedFDeriv_three_quad_2d
  have hu2_sem : sobolevSeminorm Q 3 3 le_rfl u2 = 0 := by
    rw [sobolevSeminorm_of_contDiffOn Q 3 3 le_rfl u2
      (contDiff_quad_2d.of_le (by simp)).contDiffOn hu2_ae, lpNorm_congr_ae h3_ae]
    simp [lpNorm]
  have hutop_grad : TauCeti.Wkp.iteratedGradient 2 utop = 0 := by
    rw [← norm_eq_zero, TauCeti.Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn 2 utop
      ((contDiff_quad_2d.of_le (by simp)).contDiffOn) hutop_ae, lpNorm_congr_ae h3_ae]
    simp [lpNorm]
  have hppr_u2 : ‖TauCeti.Wkp.iteratedGradient 0 (lowerOrderN Q (by omega : 1 ≤ 3) u2) -
      cartesianPPRToLpLM a b M 1 hab hM le_rfl (fun ν ↦ q (cartesianNode a b M 1 ν))‖ = 0 := by
    rw [cartesianPPRToLpLM_interp_eq_iteratedGradient hab hM le_rfl hq_mem _
      (by rw [value_lowerOrderN Q (by omega : 1 ≤ 3) u2]; exact hu2_ae), sub_self, norm_zero]
  have hppr_utop :
      let _instQ : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin 2)))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (volume_openBox_ne_top a b).lt_top⟩
      ‖TauCeti.W1p.gradient
          (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top (TauCeti.Wkp.firstOrder 2 utop)) -
        cartesianPPRToLpLM a b M 1 hab hM le_rfl (fun ν ↦ q (cartesianNode a b M 1 ν))‖ = 0 := by
    let _instQ : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (volume_openBox_ne_top a b).lt_top⟩
    let w1 : TauCeti.Wkp volume Q 2 1 :=
      TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top (TauCeti.Wkp.firstOrder 2 utop)
    have hw1_ae : (TauCeti.Wkp.value 1 w1 : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (Q : Set _)] q := by
      have hcoe : (TauCeti.W1p.value w1 : _ → _) =
          TauCeti.W1p.value (TauCeti.Wkp.firstOrder 2 utop) :=
        TauCeti.W1p.coeFn_value_ofExponentLE (p := 2) (q := ⊤) le_top
          (TauCeti.Wkp.firstOrder 2 utop)
      rw [TauCeti.Wkp.value_one, hcoe, TauCeti.Wkp.value_firstOrder 2 utop]
      exact hutop_ae
    change ‖TauCeti.W1p.gradient w1 -
      cartesianPPRToLpLM a b M 1 hab hM le_rfl (fun ν ↦ q (cartesianNode a b M 1 ν))‖ = 0
    rw [← TauCeti.Wkp.iteratedGradient_zero w1,
      cartesianPPRToLpLM_interp_eq_iteratedGradient hab hM le_rfl hq_mem w1 hw1_ae,
      sub_self, norm_zero]
  have hpos_ppr : 0 < ‖cartesianPPRToLpLM a b M 1 hab hM le_rfl
      (fun ν ↦ q (cartesianNode a b M 1 ν))‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hae : ∀ᵐ x ∂volume.restrict (Q : Set _),
        cartesianPPR a b M 1 hab hM le_rfl
          (tensorLagrangeFun a b M 1 (fun ν ↦ q (cartesianNode a b M 1 ν))) x = 0 := by
      filter_upwards [coeFn_cartesianPPRToLpLM_ae hab hM le_rfl
          (fun ν ↦ q (cartesianNode a b M 1 ν)),
        lp_coeFn_zero_euclideanSpace_2 Q] with x hx hz
      rw [← hx, h0, hz, Pi.zero_apply]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    have hx₀ : x₀ ∈ Q := mem_openBox_iff.mpr fun k ↦ by fin_cases k <;> norm_num [x₀, a, b]
    have hzero := eq_zero_on_open_of_ae_zero_rec Q (continuous_cartesianPPR hab hM le_rfl _)
      hae x₀ hx₀
    have htf : tensorLagrangeFun a b M 1 (fun ν ↦ q (cartesianNode a b M 1 ν)) =
        tensorLagrangeInterp a b M 1 q :=
      funext fun y ↦ (tensorLagrangeInterp_apply _ _ _ _ q y).symm
    rw [htf, cartesianPPR_interp_eq_gradient hab hM le_rfl hq_mem (subset_closure hx₀)] at hzero
    let v₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    have hgrad0 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (∇ q x₀) = 0 := by
      rw [hzero, map_zero]
    have hev : fderiv ℝ q x₀ v₀ = 0 := by
      have := congrArg (fun l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ l v₀) hgrad0
      rwa [toDual_gradient, zero_apply] at this
    rw [fderiv_quad_2d x₀] at hev
    simp [x₀, v₀] at hev; norm_num at hev
  exact ⟨u2, utop, hu2_ae, hutop_ae, hu2_sem, hutop_grad, hppr_u2, hppr_utop, hpos_ppr⟩

end Witnesses

end FiniteElement
end
