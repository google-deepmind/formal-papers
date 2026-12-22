module

public import PaperLib.MeasureTheory.Function.SymmetricRearrangement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.MeasureTheory.Function.RieszRearrangement
import PaperLib.MeasureTheory.Function.RieszRearrangement1D
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Ball
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Basic

/-!
# Equality Cases in the Euclidean Riesz Rearrangement Inequality

Characterization of equality (Lieb–Loss Theorem 3.9 for sets) in the Euclidean Riesz
rearrangement inequality on `ℝ` and on any nontrivial finite-dimensional real inner product space
`E` equipped with Lebesgue measure (`volume`), for strictly radially decreasing kernels:

$$\int_A \int_B g(x - y)\,dy\,dx = \int_{A^*} \int_{B^*} g(x - y)\,dy\,dx < \infty$$

holds for positive-finite-measure null-measurable sets `A, B` and a radial strictly antitone
kernel `g(x) = φ(‖x‖)` (`StrictAntiOn φ (Ici 0)`) if and only if `A` and `B` agree almost
everywhere with translates `(· + c) '' A^*` and `(· + c) '' B^*` of their symmetrized balls by a
**common** center `c`.

1. **Translate-of-ball identities**: Translating `symmetrizedBall volume A` by `c` yields
   `Metric.ball c r` (and `Ioo (c - (volume A).toReal / 2) (c + (volume A).toReal / 2)` on `ℝ`).
2. **One-dimensional equality (`ℝ`)**: Layer-cake decomposition onto superlevel balls `(-R, R)`
   forces equality at a dense set of radii, hence at `R = a + b`, trapping essential endpoints.
3. **General-dimension equality (`E`)**: Orthogonal slicing reduces to 1D equality with shift `c_e`
   per direction; centering along an orthonormal basis yields negation symmetry, forcing `c'_e = 0`.
4. **Bochner integral form and witnesses**: `integral_indicator_riesz_eq_iff`, integrable-kernel
   specialization, and witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `MeasureTheory.image_add_ball_zero`, `MeasureTheory.image_add_symmetrizedBall_eq_ball`,
  `MeasureTheory.symmetrizedBall_real_eq_Ioo`,
  `MeasureTheory.image_add_symmetrizedBall_real_eq_Ioo`,
  `MeasureTheory.eball_half_real_eq_symmetrizedBall`,
  `MeasureTheory.lintegral_indicator_riesz_1d_eq_iff`,
  `MeasureTheory.lintegral_indicator_riesz_eq_iff`,
  `MeasureTheory.lintegral_indicator_riesz_ball_eq_iff`,
  `MeasureTheory.integral_indicator_riesz_eq_iff`,
  `MeasureTheory.integral_indicator_riesz_eq_iff_of_integrable`,
  `MeasureTheory.exists_lintegral_indicator_riesz_fin2_eq_witness`,
  `MeasureTheory.exists_lintegral_indicator_riesz_fin2_strict_shifted`,
  `MeasureTheory.exists_lintegral_indicator_riesz_fin2_flat_kernel_counterexample`.

## References

* Xavier Cabre, Gyula Csató, Albert Mas, *Existence and symmetry of periodic nonlocal-CMC
  surfaces via variational methods*, arXiv:2210.15590 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
namespace MeasureTheory
open Filter Metric Set TauCeti Topology
open scoped ENNReal Pointwise RealInnerProductSpace symmDiff

/-! ### Translate-of-Ball and Symmetrized-Ball Identities -/
section BallTranslations

/-- Translating a centered open ball `Metric.ball 0 r` by `+ c` yields `Metric.ball c r`. -/
theorem image_add_ball_zero {E : Type*} [NormedAddCommGroup E] (c : E) (r : ℝ) :
    (fun x : E ↦ x + c) '' Metric.ball (0 : E) r = Metric.ball c r := by
  ext y; refine ⟨fun ⟨x, hx, hx'⟩ ↦ ?_, fun hy ↦ ⟨y - c, ?_, sub_add_cancel y c⟩⟩
  · rw [← hx']; simpa [Metric.mem_ball, dist_eq_norm] using hx
  · simpa [Metric.mem_ball, dist_eq_norm] using hy

/-- When `μ (Metric.ball 0 r) = μ A`, translating `symmetrizedBall μ A` by `+ c` yields
`Metric.ball c r`. -/
theorem image_add_symmetrizedBall_eq_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {A : Set E} {c : E} {r : ℝ}
    (hr : μ (Metric.ball (0 : E) r) = μ A) :
    (fun x ↦ x + c) '' symmetrizedBall μ A = Metric.ball c r := by
  rw [symmetrizedBall_eq_ball_of_measure_ball_eq μ hr, image_add_ball_zero]

/-- On `ℝ`, any finite-measure set `A` has `symmetrizedBall volume A = Ioo (-a) a` with
`a = (volume A).toReal / 2`. -/
theorem symmetrizedBall_real_eq_Ioo {A : Set ℝ} (hAfin : volume A ≠ ∞) :
    symmetrizedBall volume A = Ioo (-((volume A).toReal / 2)) ((volume A).toReal / 2) := by
  have hball : volume (Metric.ball (0 : ℝ) ((volume A).toReal / 2)) = volume A := by
    rw [Real.volume_ball, mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal hAfin]
  rw [symmetrizedBall_eq_ball_of_measure_ball_eq volume hball, Real.ball_eq_Ioo, zero_sub, zero_add]

/-- On `ℝ`, translating `symmetrizedBall volume A` by `+ c` for finite-measure `A` gives
`Ioo (c - (volume A).toReal / 2) (c + (volume A).toReal / 2)`. -/
theorem image_add_symmetrizedBall_real_eq_Ioo {A : Set ℝ} (hAfin : volume A ≠ ∞) (c : ℝ) :
    (fun x : ℝ ↦ x + c) '' symmetrizedBall volume A =
      Ioo (c - (volume A).toReal / 2) (c + (volume A).toReal / 2) := by
  have hball : volume (Metric.ball (0 : ℝ) ((volume A).toReal / 2)) = volume A := by
    rw [Real.volume_ball, mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal hAfin]
  rw [image_add_symmetrizedBall_eq_ball volume hball, Real.ball_eq_Ioo]

/-- On `ℝ`, the extended ball `Metric.eball (0 : ℝ) (volume A / 2)` coincides with
`symmetrizedBall volume A` for every `A : Set ℝ`. -/
theorem eball_half_real_eq_symmetrizedBall (A : Set ℝ) :
    Metric.eball (0 : ℝ) (volume A / 2) = symmetrizedBall volume A := by
  rcases eq_or_ne (volume A) ∞ with htop | hfin
  · rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top, Metric.eball_top,
      symmetrizedBall_eq_univ_of_measure_eq_top volume htop]
  · rw [symmetrizedBall_real_eq_Ioo hfin,
      show volume A / 2 = ENNReal.ofReal ((volume A).toReal / 2) by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hfin],
      Metric.eball_ofReal, Real.ball_eq_Ioo, zero_sub, zero_add]

end BallTranslations

/-! ### Common Kernel Measurability, Superlevel Balls, and Layer-Cake Helpers -/

section Helpers

private lemma measurable_radial_of_antitoneOn {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {φ : ℝ → ℝ≥0∞}
    (hφ : AntitoneOn φ (Ici 0)) {g : E → ℝ≥0∞} (hg : ∀ x, g x = φ ‖x‖) :
    Measurable g := by
  have hanti : Antitone (fun r : ℝ ↦ φ (max r 0)) := fun _ _ hr ↦
    hφ (le_max_right _ _) (le_max_right _ _) (max_le_max hr le_rfl)
  rw [show g = fun x : E ↦ φ (max ‖x‖ 0) from
    funext fun x ↦ by rw [hg x, max_eq_left (norm_nonneg x)]]
  exact hanti.measurable.comp measurable_norm

private lemma setLIntegral_setLIntegral_eq_riesz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {A B K : Set E} (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume) :
    (∫⁻ x in A, ∫⁻ y in B, K.indicator (1 : E → ℝ≥0∞) (x - y)) =
      ∫⁻ x : E, ∫⁻ y : E, A.indicator 1 x * K.indicator 1 (x - y) * B.indicator 1 y := by
  rw [← lintegral_indicator₀ hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp only [indicator_of_mem hx, Pi.one_apply, one_mul, ← lintegral_indicator₀ hB]
    exact lintegral_congr fun y ↦ by by_cases hy : y ∈ B <;> simp [hy]
  · simp [hx]

private lemma setLIntegral_setLIntegral_indicator_congr_ae {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (X Y : Set E) {K₁ K₂ : Set E} (hK : K₁ =ᵐ[volume] K₂) :
    (∫⁻ x : E, ∫⁻ y : E,
        X.indicator (1 : E → ℝ≥0∞) x * K₁.indicator 1 (x - y) * Y.indicator 1 y) =
      ∫⁻ x : E, ∫⁻ y : E, X.indicator 1 x * K₂.indicator 1 (x - y) * Y.indicator 1 y := by
  refine lintegral_congr_ae (.of_forall fun x ↦ lintegral_congr_ae ?_)
  filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure E)
    x).quasiMeasurePreserving.preimage_ae_eq hK] with y hy
  simp only [Set.mem_preimage] at hy
  by_cases hmem : x - y ∈ K₁ <;> [simp [hmem, hy.mp hmem]; simp [hmem, mt hy.mpr hmem]]

private lemma setLIntegral_setLIntegral_eq_layerCake {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {A B : Set E} {g : E → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x in A, ∫⁻ y in B, g (x - y)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in A, ∫⁻ y in B,
        ({z : E | ENNReal.ofReal t < g z}).indicator (1 : E → ℝ≥0∞) (x - y) := by
  have hlayer : ∀ a : ℝ≥0∞, a =
      ∫⁻ t in Ioi (0 : ℝ), ({u : ℝ | ENNReal.ofReal u < a}).indicator 1 t := fun a ↦ by
    have hm := measurableSet_lt ENNReal.measurable_ofReal (measurable_const (a := a))
    rw [lintegral_indicator_one hm, Measure.restrict_apply hm]
    rcases eq_or_ne a ∞ with rfl | ha
    · rw [show {u : ℝ | ENNReal.ofReal u < ∞} ∩ Ioi 0 = Ioi 0 by ext; simp, Real.volume_Ioi]
    · rw [show {u : ℝ | ENNReal.ofReal u < a} ∩ Ioi (0 : ℝ) = Ioo 0 a.toReal by
        ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le ha).1 h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le ha).2 h2, h1⟩⟩,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]
  let S : Set ((E × E) × ℝ) := {q | ENNReal.ofReal q.2 < g (q.1.1 - q.1.2)}
  let F : (E × E) × ℝ → ℝ≥0∞ := S.indicator (1 : (E × E) × ℝ → ℝ≥0∞)
  have hFm : Measurable F := measurable_const.indicator
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      (hg.comp ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))))
  have hpt : ∀ p : E × E, g (p.1 - p.2) = ∫⁻ t in Ioi (0 : ℝ), F (p, t) := fun p ↦ by
    conv_lhs => rw [hlayer (g (p.1 - p.2))]
    exact lintegral_congr fun t ↦ by
      by_cases h : ENNReal.ofReal t < g (p.1 - p.2) <;> simp [F, S, h]
  rw [← lintegral_prod (fun p : E × E ↦ g (p.1 - p.2))
      (hg.comp (measurable_fst.sub measurable_snd)).aemeasurable,
    lintegral_congr hpt, lintegral_lintegral_swap (f := fun p t ↦ F (p, t)) hFm.aemeasurable]
  exact lintegral_congr fun t ↦ (lintegral_prod (fun p : E × E ↦ F (p, t))
    (hFm.comp (measurable_id.prodMk measurable_const)).aemeasurable).trans
    (lintegral_congr fun x ↦ lintegral_congr fun y ↦ by
      by_cases h : ENNReal.ofReal t < g (x - y) <;> simp [F, S, h])

private lemma superlevel_radial_ae_eq_ball_or_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] {φ : ℝ → ℝ≥0∞} (hφ : AntitoneOn φ (Ici 0)) {g : E → ℝ≥0∞}
    (hg : ∀ x, g x = φ ‖x‖) (t : ℝ) :
    let U := {z : E | ENNReal.ofReal t < g z}
    (U = univ) ∨ (∃ R : ℝ, 0 ≤ R ∧ U =ᵐ[volume] ball (0 : E) R) := by
  intro U; let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal t < φ r}
  by_cases hS_empty : S = ∅
  · exact Or.inr ⟨0, le_rfl, by
      rw [ball_zero, show U = ∅ from eq_empty_iff_forall_notMem.2 fun x hx ↦ by
        have : ‖x‖ ∈ S := ⟨norm_nonneg x, hg x ▸ hx⟩; simp [hS_empty] at this]⟩
  · by_cases hS_bdd : BddAbove S
    · obtain ⟨r₀, hr₀⟩ := ne_empty_iff_nonempty.1 hS_empty; let R := sSup S
      have hsub2 : U ⊆ closedBall (0 : E) R := fun x hx ↦
        mem_closedBall_zero_iff.2 (le_csSup hS_bdd ⟨norm_nonneg x, hg x ▸ hx⟩)
      refine Or.inr ⟨R, hr₀.1.trans (le_csSup hS_bdd hr₀), (ae_eq_of_subset_of_measure_ge
        (fun x hx ↦ let ⟨r, hrS, hxr⟩ :=
          exists_lt_of_lt_csSup ⟨r₀, hr₀⟩ (mem_ball_zero_iff.1 hx)
          (hrS.2.trans_le (hφ (norm_nonneg x) hrS.1 hxr.le)).trans_eq (hg x).symm)
        ((measure_mono hsub2).trans_eq (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 R))
        measurableSet_ball.nullMeasurableSet ((measure_mono hsub2).trans_lt (by
          rw [Measure.addHaar_closedBall_eq_addHaar_ball]; exact measure_ball_lt_top)).ne).symm⟩
    · refine Or.inl (eq_univ_iff_forall.2 fun x ↦ ?_)
      obtain ⟨r, hrS, hxr⟩ := (not_bddAbove_iff.1 hS_bdd) ‖x‖
      exact hrS.2.trans_le (by rw [hg x]; exact hφ (norm_nonneg x) hrS.1 hxr.le)

private lemma setLIntegral_setLIntegral_radial_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] {A B : Set E} (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) {φ : ℝ → ℝ≥0∞} (hφ : AntitoneOn φ (Ici 0))
    {g : E → ℝ≥0∞} (hg : ∀ x, g x = φ ‖x‖) :
    (∫⁻ x in A, ∫⁻ y in B, g (x - y)) ≤
      ∫⁻ x in symmetrizedBall volume A, ∫⁻ y in symmetrizedBall volume B, g (x - y) := by
  have hg_m := measurable_radial_of_antitoneOn hφ hg
  rw [setLIntegral_setLIntegral_eq_layerCake hg_m, setLIntegral_setLIntegral_eq_layerCake hg_m]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  rw [setLIntegral_setLIntegral_eq_riesz hA hB,
    setLIntegral_setLIntegral_eq_riesz (measurableSet_symmetrizedBall volume A).nullMeasurableSet
      (measurableSet_symmetrizedBall volume B).nullMeasurableSet]
  have hle := lintegral_indicator_riesz_le_symmetrizedBall hA
    (measurableSet_lt (measurable_const (a := ENNReal.ofReal t)) hg_m).nullMeasurableSet hB
  rcases superlevel_radial_ae_eq_ball_or_univ hφ hg t with hU_univ | ⟨R, _, hU_ball⟩
  · have hUs : symmetrizedBall volume {z : E | ENNReal.ofReal t < g z} = univ := by
      rw [hU_univ, symmetrizedBall_eq_univ_of_measure_eq_top volume
        (measure_univ_of_isAddLeftInvariant volume)]
    rw [hUs] at hle; simpa only [hU_univ] using hle
  · exact hle.trans_eq (setLIntegral_setLIntegral_indicator_congr_ae _ _
      ((symmetrizedBall_eq_ball_of_measure_ball_eq volume
        (measure_congr hU_ball).symm) ▸ hU_ball.symm))

private lemma preimage_add_neg_image_add {E : Type*} [AddCommGroup E] (S : Set E) (v : E) :
    (fun x ↦ x + v) '' S = (fun x ↦ x + (-v)) ⁻¹' S := by
  ext x; simp only [mem_image, mem_preimage, ← sub_eq_add_neg]
  exact ⟨fun ⟨u, hu, hux⟩ ↦ by rwa [← hux, add_sub_cancel_right],
    fun hx ↦ ⟨x - v, hx, sub_add_cancel x v⟩⟩

private lemma nullMeasurableSet_image_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : NullMeasurableSet S volume) (v : E) :
    NullMeasurableSet ((fun x ↦ x + v) '' S) volume :=
  preimage_add_neg_image_add S v ▸
    hS.preimage (measurePreserving_add_right (volume : Measure E) (-v)).quasiMeasurePreserving

private lemma volume_image_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : NullMeasurableSet S volume) (v : E) :
    volume ((fun x ↦ x + v) '' S) = volume S :=
  preimage_add_neg_image_add S v ▸
    (measurePreserving_add_right (volume : Measure E) (-v)).measure_preimage hS

private lemma setLIntegral_setLIntegral_image_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {A B : Set E} (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    (g : E → ℝ≥0∞) (v : E) :
    (∫⁻ x in (fun x ↦ x + v) '' A, ∫⁻ y in (fun x ↦ x + v) '' B, g (x - y)) =
      ∫⁻ x in A, ∫⁻ y in B, g (x - y) := by
  rw [← lintegral_indicator₀ (nullMeasurableSet_image_add hA v), ← lintegral_indicator₀ hA]
  simp_rw [← lintegral_indicator₀ (nullMeasurableSet_image_add hB v),
    ← lintegral_indicator₀ hB]
  rw [← lintegral_add_right_eq_self (fun x ↦ ((fun x ↦ x + v) '' A).indicator
    (fun x ↦ ∫⁻ y : E, ((fun x ↦ x + v) '' B).indicator (fun y ↦ g (x - y)) y) x) v]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem (s := (fun x ↦ x + v) '' A) ⟨x, hx, rfl⟩, indicator_of_mem hx]
    dsimp only
    rw [← lintegral_add_right_eq_self
      (fun y ↦ ((fun x ↦ x + v) '' B).indicator (fun y ↦ g (x + v - y)) y) v]
    exact lintegral_congr fun y ↦ by by_cases hy : y ∈ B <;> simp [hy]
  · simp [hx]

private lemma setLIntegral_setLIntegral_radial_eq_of_ae_eq_translate {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {A B : Set E} {g : E → ℝ≥0∞} {c : E}
    (hAc : A =ᵐ[volume] (fun x ↦ x + c) '' symmetrizedBall volume A)
    (hBc : B =ᵐ[volume] (fun x ↦ x + c) '' symmetrizedBall volume B) :
    (∫⁻ x in A, ∫⁻ y in B, g (x - y)) =
      ∫⁻ x in symmetrizedBall volume A, ∫⁻ y in symmetrizedBall volume B, g (x - y) := by
  rw [Measure.restrict_congr_set hAc, Measure.restrict_congr_set hBc]
  exact setLIntegral_setLIntegral_image_add
    (measurableSet_symmetrizedBall volume A).nullMeasurableSet
    (measurableSet_symmetrizedBall volume B).nullMeasurableSet g c

end Helpers

/-! ### One-Dimensional Equality Characterization on `ℝ` -/

section Real1D

private lemma Ioo_symm_ae_eq_center_unique {c₁ c₂ a : ℝ} (ha : 0 < a)
    (h : (Ioo (c₁ - a) (c₁ + a) : Set ℝ) =ᵐ[volume] Ioo (c₂ - a) (c₂ + a)) :
    c₁ = c₂ := by
  have hlt : ∀ u v : ℝ, (Ioo (u - a) (u + a) : Set ℝ) =ᵐ[volume] Ioo (v - a) (v + a) →
      u < v → False := fun u v huv hlt ↦ by
    have hsub : Ioo (u - a) (min (u + a) (v - a)) ⊆
        Ioo (u - a) (u + a) \ Ioo (v - a) (v + a) := fun x hx ↦
      ⟨⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩, fun hx2 ↦
        (hx.2.trans_le (min_le_right _ _)).not_gt hx2.1⟩
    exact (Real.volume_Ioo ▸ ENNReal.ofReal_pos.2 (sub_pos.2 (lt_min (by linarith)
      (by linarith)))).ne'
      (le_antisymm ((measure_mono hsub).trans_eq (ae_subset.1 huv.subset)) zero_le)
  rcases lt_trichotomy c₁ c₂ with h1 | rfl | h2
  · exact (hlt c₁ c₂ h h1).elim
  · rfl
  · exact (hlt c₂ c₁ h.symm h2).elim

private lemma ae_inter_Icc_of_ae_abs_sub_lt {S : Set ℝ} (hS : MeasurableSet S)
    {z R : ℝ} (hz : ∀ᵐ x ∂(volume.restrict S), |x - z| < R) :
    S =ᵐ[volume] S ∩ Icc (z - R) (z + R) := by
  refine ae_eq_set.2 ⟨measure_mono_null (fun x ⟨hxS, hxnot⟩ ↦ ?_)
    (ae_iff.1 ((ae_restrict_iff' hS).1 hz)),
    by rw [sdiff_eq_empty.2 inter_subset_left, measure_empty]⟩
  simp only [mem_inter_iff, hxS, true_and, mem_Icc, not_and, not_le] at hxnot
  intro hx; have := abs_lt.1 (hx hxS)
  by_cases h1 : z - R ≤ x
  · exact (hxnot h1).not_ge (by linarith)
  · linarith

private lemma ess_bounds_real {S : Set ℝ} {L U : ℝ} (hSsub : S ⊆ Icc L U)
    (hS0 : 0 < volume S) :
    ∃ m M : ℝ, m < M ∧ (volume S).toReal ≤ M - m ∧ S =ᵐ[volume] (S ∩ Icc m M) ∧
      (∀ ε > 0, 0 < volume (S ∩ Ico m (m + ε))) ∧
      (∀ ε > 0, 0 < volume (S ∩ Ioc (M - ε) M)) := by
  let SL : Set ℝ := {t : ℝ | volume (S ∩ Iio t) = 0}
  let SU : Set ℝ := {t : ℝ | volume (S ∩ Ioi t) = 0}
  have hL : L ∈ SL := by
    rw [mem_ofPred_eq, show S ∩ Iio L = ∅ from
      eq_empty_iff_forall_notMem.2 fun x ⟨hxS, hxL⟩ ↦ (hSsub hxS).1.not_gt hxL, measure_empty]
  have hSL_bdd : BddAbove SL := ⟨U + 1, fun t ht ↦ by
    by_contra hlt; push Not at hlt
    exact hS0.ne' (le_antisymm ((measure_mono (show S ⊆ S ∩ Iio t from fun x hxS ↦ ⟨hxS,
      (hSsub hxS).2.trans_lt (by linarith)⟩)).trans_eq ht) zero_le)⟩
  have hU : U ∈ SU := by
    rw [mem_ofPred_eq, show S ∩ Ioi U = ∅ from
      eq_empty_iff_forall_notMem.2 fun x ⟨hxS, hxU⟩ ↦ (hSsub hxS).2.not_gt hxU, measure_empty]
  have hSU_bdd : BddBelow SU := ⟨L - 1, fun t ht ↦ by
    by_contra hlt; push Not at hlt
    exact hS0.ne' (le_antisymm ((measure_mono (show S ⊆ S ∩ Ioi t from fun x hxS ↦ ⟨hxS,
      lt_of_lt_of_le (by linarith) (hSsub hxS).1⟩)).trans_eq ht) zero_le)⟩
  let m := sSup SL; let M := sInf SU; let iv : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hiv : ∀ n, 0 < iv n := fun n ↦ inv_pos.2 (by positivity)
  have hm_null : volume (S ∩ Iio m) = 0 := by
    rw [show S ∩ Iio m = ⋃ n : ℕ, S ∩ Iio (m - iv n) by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_iUnion]
      exact ⟨fun ⟨hx, h⟩ ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
          ⟨n, hx, by rw [one_div] at hn; dsimp only [iv]; linarith⟩,
        fun ⟨n, hx, h⟩ ↦ ⟨hx, h.trans (sub_lt_self m (hiv n))⟩⟩]
    exact measure_iUnion_null fun n ↦
      let ⟨_, ht, htm⟩ := exists_lt_of_lt_csSup ⟨L, hL⟩ (sub_lt_self m (hiv n))
      measure_mono_null (inter_subset_inter_right S (Iio_subset_Iio htm.le)) ht
  have hM_null : volume (S ∩ Ioi M) = 0 := by
    rw [show S ∩ Ioi M = ⋃ n : ℕ, S ∩ Ioi (M + iv n) by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_iUnion]
      exact ⟨fun ⟨hx, h⟩ ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
          ⟨n, hx, by rw [one_div] at hn; dsimp only [iv]; linarith⟩,
        fun ⟨n, hx, h⟩ ↦ ⟨hx, (lt_add_of_pos_right M (hiv n)).trans h⟩⟩]
    exact measure_iUnion_null fun n ↦
      let ⟨_, ht, hMt⟩ := exists_lt_of_csInf_lt ⟨U, hU⟩ (lt_add_of_pos_right M (hiv n))
      measure_mono_null (inter_subset_inter_right S (Ioi_subset_Ioi hMt.le)) ht
  have hS_ae : S =ᵐ[volume] S ∩ Icc m M := ae_eq_set.2
    ⟨measure_mono_null (fun x ⟨hxS, hnot⟩ ↦ by
        simp only [mem_inter_iff, hxS, true_and, mem_Icc, not_and, not_le] at hnot
        exact (lt_or_ge x m).elim
          (fun h ↦ Or.inl ⟨hxS, h⟩) (fun h ↦ Or.inr ⟨hxS, hnot h⟩))
      (measure_union_null hm_null hM_null),
      by rw [sdiff_eq_empty.2 inter_subset_left, measure_empty]⟩
  have hvol_le : volume S ≤ ENNReal.ofReal (M - m) :=
    measure_congr hS_ae ▸ (measure_mono inter_subset_right).trans_eq Real.volume_Icc
  have hmM_lt : m < M := by
    by_contra hle; push Not at hle
    exact hS0.ne' (le_antisymm
      (hvol_le.trans (by rw [ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 hle)])) zero_le)
  refine ⟨m, M, hmM_lt, by
      rw [← ENNReal.toReal_ofReal (sub_nonneg.2 hmM_lt.le)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le, hS_ae,
    fun ε hε ↦ by
      by_contra h0; push Not at h0
      exact (le_csSup hSL_bdd (measure_mono_null (fun x ⟨hxS, hx⟩ ↦ (lt_or_ge x m).elim
        (fun hxm ↦ Or.inl ⟨hxS, hxm⟩) (fun hmx ↦ Or.inr ⟨hxS, hmx, hx⟩))
        (measure_union_null hm_null (le_antisymm h0 zero_le)))).not_gt (lt_add_of_pos_right m hε),
    fun ε hε ↦ by
      by_contra h0; push Not at h0
      exact (csInf_le hSU_bdd (measure_mono_null (fun x ⟨hxS, hx⟩ ↦ (lt_or_ge M x).elim
        (fun hMx ↦ Or.inl ⟨hxS, hMx⟩) (fun hxM ↦ Or.inr ⟨hxS, hx, hxM⟩))
        (measure_union_null hM_null (le_antisymm h0 zero_le)))).not_gt (sub_lt_self M hε)⟩

private lemma ae_Ioo_of_ae_abs_sub_le {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : 0 < volume A) (hAfin : volume A ≠ ∞) (hB0 : 0 < volume B) (hBfin : volume B ≠ ∞)
    (hbound : ∀ᵐ p ∂((volume.restrict A).prod (volume.restrict B)),
      |p.1 - p.2| < (volume A).toReal / 2 + (volume B).toReal / 2) :
    ∃ c : ℝ, A =ᵐ[volume] Ioo (c - (volume A).toReal / 2) (c + (volume A).toReal / 2) ∧
      B =ᵐ[volume] Ioo (c - (volume B).toReal / 2) (c + (volume B).toReal / 2) := by
  let a := (volume A).toReal / 2; let b := (volume B).toReal / 2
  have : (ae (volume.restrict B)).NeBot := ae_neBot.mpr (by simp [hB0.ne'])
  obtain ⟨y₀, hy₀⟩ := (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hbound)).exists
  have : (ae (volume.restrict A)).NeBot := ae_neBot.mpr (by simp [hA0.ne'])
  obtain ⟨x₀, hx₀⟩ := (Measure.ae_ae_of_ae_prod hbound).exists
  let A' := A ∩ Icc (y₀ - (a + b)) (y₀ + (a + b))
  let B' := B ∩ Icc (x₀ - (a + b)) (x₀ + (a + b))
  have hAA' := ae_inter_Icc_of_ae_abs_sub_lt hA hy₀
  have hBB' := ae_inter_Icc_of_ae_abs_sub_lt hB (hx₀.mono fun y hy ↦ by rwa [abs_sub_comm])
  have hbound' : ∀ᵐ p ∂((volume.restrict A').prod (volume.restrict B')),
      |p.1 - p.2| < a + b := by
    rwa [Measure.restrict_congr_set hAA'.symm, Measure.restrict_congr_set hBB'.symm]
  have hA'vol := measure_congr hAA'.symm; have hB'vol := measure_congr hBB'.symm
  obtain ⟨mA, MA, _, hlenA, hA'cc, hmA_pos, hMA_pos⟩ :=
    ess_bounds_real (inter_subset_right : A' ⊆ _) (hA'vol ▸ hA0)
  obtain ⟨mB, MB, _, hlenB, hB'cc, hmB_pos, hMB_pos⟩ :=
    ess_bounds_real (inter_subset_right : B' ⊆ _) (hB'vol ▸ hB0)
  rw [hA'vol] at hlenA; rw [hB'vol] at hlenB
  have hgap : ∀ {SA SB : Set ℝ}, SA ⊆ A' → SB ⊆ B' → 0 < volume SA → 0 < volume SB →
      Disjoint (SA ×ˢ SB) {p : ℝ × ℝ | |p.1 - p.2| < a + b} → False :=
    fun {SA SB} hSAsub hSBsub hSA_pos hSB_pos hdisj ↦ by
      have hprod_pos : 0 < ((volume.restrict A').prod (volume.restrict B')) (SA ×ˢ SB) := by
        rw [Measure.prod_prod, Measure.restrict_apply' (hA.inter measurableSet_Icc),
          Measure.restrict_apply' (hB.inter measurableSet_Icc),
          inter_eq_left.2 hSAsub, inter_eq_left.2 hSBsub]
        exact ENNReal.mul_pos hSA_pos.ne' hSB_pos.ne'
      exact hprod_pos.ne' (measure_mono_null (fun _ hp ↦ hdisj.notMem_of_mem_left hp)
        (ae_iff.1 hbound'))
  have hMA_mB : MA - mB ≤ a + b := by
    by_contra hgt; push Not at hgt; let ε := (MA - mB - (a + b)) / 3
    refine hgap inter_subset_left inter_subset_left
      (hMA_pos ε (by dsimp only [ε]; linarith)) (hmB_pos ε (by dsimp only [ε]; linarith))
      (disjoint_left.2 fun ⟨_, _⟩ ⟨hx, hy⟩ hxy ↦ ?_)
    rw [mem_ofPred_eq] at hxy; dsimp only [ε] at hx hy; linarith [hx.2.1, hy.2.2, (abs_lt.1 hxy).2]
  have hMB_mA : MB - mA ≤ a + b := by
    by_contra hgt; push Not at hgt; let ε := (MB - mA - (a + b)) / 3
    refine hgap inter_subset_left inter_subset_left
      (hmA_pos ε (by dsimp only [ε]; linarith)) (hMB_pos ε (by dsimp only [ε]; linarith))
      (disjoint_left.2 fun ⟨_, _⟩ ⟨hx, hy⟩ hxy ↦ ?_)
    rw [mem_ofPred_eq] at hxy; dsimp only [ε] at hx hy; linarith [hx.2.2, hy.2.1, (abs_lt.1 hxy).1]
  have hA_len : MA - mA = 2 * a := by dsimp only [a, b] at hMA_mB hMB_mA hlenA hlenB ⊢; linarith
  have hB_len : MB - mB = 2 * b := by
    dsimp only [a, b] at hMA_mB hMB_mA hlenA hlenB hA_len ⊢; linarith
  let c := (mA + MA) / 2
  have hfin_Ioo : ∀ {S S' : Set ℝ} {m M r : ℝ}, MeasurableSet S' → S =ᵐ[volume] S' →
      S' =ᵐ[volume] S' ∩ Icc m M → volume S = ENNReal.ofReal (2 * r) →
      m = c - r → M = c + r → S =ᵐ[volume] Ioo (c - r) (c + r) :=
    fun {S S' m M r} hS'm hSS' hS'cc hSvol hm_eq hM_eq ↦ by
      have hge : volume (Icc (c - r) (c + r)) ≤ volume (S' ∩ Icc m M) := by
        rw [← measure_congr hS'cc, ← measure_congr hSS', hSvol, Real.volume_Icc,
          show c + r - (c - r) = 2 * r by ring]
      exact hSS'.trans (hS'cc.trans ((ae_eq_of_subset_of_measure_ge
        (hm_eq ▸ hM_eq ▸ (inter_subset_right : S' ∩ Icc m M ⊆ _)) hge
        (hS'm.inter measurableSet_Icc).nullMeasurableSet
        (Real.volume_Icc ▸ ENNReal.ofReal_ne_top)).trans Ioo_ae_eq_Icc.symm))
  refine ⟨c,
    hfin_Ioo (hA.inter measurableSet_Icc) hAA' hA'cc
      (by rw [show 2 * ((volume A).toReal / 2) = (volume A).toReal by ring,
        ENNReal.ofReal_toReal hAfin])
      (by dsimp only [c, a] at hA_len ⊢; linarith) (by dsimp only [c, a] at hA_len ⊢; linarith),
    hfin_Ioo (hB.inter measurableSet_Icc) hBB' hB'cc
      (by rw [show 2 * ((volume B).toReal / 2) = (volume B).toReal by ring,
        ENNReal.ofReal_toReal hBfin])
      (by dsimp only [c, a, b] at hMA_mB hMB_mA hA_len hB_len ⊢; linarith)
      (by dsimp only [c, a, b] at hMA_mB hMB_mA hA_len hB_len ⊢; linarith)⟩

/-- **One-dimensional equality characterization in the Riesz rearrangement inequality**:
for null-measurable sets `A, B ⊆ ℝ` of positive finite Lebesgue measure and a radial strictly
antitone kernel `g x = φ |x|` (`StrictAntiOn φ (Ici 0)`) with finite rearranged integral,
$$\int_A \int_B g(x - y)\,dy\,dx = \int_{A^*} \int_{B^*} g(x - y)\,dy\,dx$$
holds if and only if `A` and `B` agree almost everywhere with open intervals
`(c - |A|/2, c + |A|/2)` and `(c - |B|/2, c + |B|/2)` sharing a **common** center `c : ℝ`. -/
theorem lintegral_indicator_riesz_1d_eq_iff {A B : Set ℝ}
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    (hA0 : 0 < volume A) (hAfin : volume A ≠ ∞)
    (hB0 : 0 < volume B) (hBfin : volume B ≠ ∞)
    {φ : ℝ → ℝ≥0∞} (hφ : StrictAntiOn φ (Ici 0)) {g : ℝ → ℝ≥0∞}
    (hg : ∀ x : ℝ, g x = φ |x|)
    (hfin : ∫⁻ x in symmetrizedBall volume A, ∫⁻ y in symmetrizedBall volume B,
      g (x - y) < ⊤) :
    (∫⁻ x in A, ∫⁻ y in B, g (x - y) =
      ∫⁻ x in symmetrizedBall volume A, ∫⁻ y in symmetrizedBall volume B, g (x - y)) ↔
    ∃ c : ℝ,
      A =ᵐ[volume] Ioo (c - (volume A).toReal / 2) (c + (volume A).toReal / 2) ∧
      B =ᵐ[volume] Ioo (c - (volume B).toReal / 2) (c + (volume B).toReal / 2) := by
  constructor
  · intro heq
    let sA := symmetrizedBall volume A; let sB := symmetrizedBall volume B
    have hg_eq : ∀ x : ℝ, g x = φ ‖x‖ := fun x ↦ by rw [Real.norm_eq_abs, hg x]
    have hg_m := measurable_radial_of_antitoneOn hφ.antitoneOn hg_eq
    have hAs_m := (measurableSet_symmetrizedBall volume A).nullMeasurableSet (μ := volume)
    have hBs_m := (measurableSet_symmetrizedBall volume B).nullMeasurableSet (μ := volume)
    let E_ball : Set ℝ → Set ℝ → ℝ → ℝ≥0∞ := fun X Y R ↦
      ∫⁻ x in X, ∫⁻ y in Y, (ball (0 : ℝ) R).indicator (1 : ℝ → ℝ≥0∞) (x - y)
    have hE_le : ∀ R : ℝ, E_ball A B R ≤ E_ball sA sB R := fun R ↦ by
      dsimp only [E_ball, sA, sB]
      rw [setLIntegral_setLIntegral_eq_riesz hA hB, setLIntegral_setLIntegral_eq_riesz hAs_m hBs_m,
        ← eball_half_real_eq_symmetrizedBall A, ← eball_half_real_eq_symmetrizedBall B]
      have h1d := @lintegral_indicator_riesz_1d A (ball (0 : ℝ) R) B
        hA measurableSet_ball.nullMeasurableSet hB
      rcases le_or_gt R 0 with hR | hR
      · simp [ball_eq_empty.2 hR]
      · have hball : eball (0 : ℝ) (volume (ball (0 : ℝ) R) / 2) = ball (0 : ℝ) R := by
          rw [Real.volume_ball, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
            ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top, eball_ofReal]
        rwa [hball] at h1d
    have hcongr_ball :
        ∀ (t R : ℝ) (hU : {z : ℝ | ENNReal.ofReal t < g z} =ᵐ[volume] ball 0 R)
          (X Y : Set ℝ), NullMeasurableSet X volume → NullMeasurableSet Y volume →
          (∫⁻ x in X, ∫⁻ y in Y,
            ({z : ℝ | ENNReal.ofReal t < g z}).indicator (1 : ℝ → ℝ≥0∞) (x - y)) =
            E_ball X Y R := fun _ _ hU X Y hXm hYm ↦ by
      dsimp only [E_ball]
      rw [setLIntegral_setLIntegral_eq_riesz hXm hYm, setLIntegral_setLIntegral_eq_riesz hXm hYm]
      exact setLIntegral_setLIntegral_indicator_congr_ae X Y hU
    let f₁ : ℝ → ℝ≥0∞ := fun t ↦
      ∫⁻ x in A, ∫⁻ y in B, ({z : ℝ | ENNReal.ofReal t < g z}).indicator 1 (x - y)
    let f₂ : ℝ → ℝ≥0∞ := fun t ↦
      ∫⁻ x in sA, ∫⁻ y in sB, ({z : ℝ | ENNReal.ofReal t < g z}).indicator 1 (x - y)
    have hf_le : ∀ t : ℝ, f₁ t ≤ f₂ t := fun t ↦ by
      rcases superlevel_radial_ae_eq_ball_or_univ hφ.antitoneOn hg_eq t with hU | ⟨R, _, hU⟩
      · simp only [f₁, f₂, hU, indicator_univ, Pi.one_apply, Measure.restrict_apply_univ,
          lintegral_const, mul_comm, sA, sB, measure_symmetrizedBall]; exact le_rfl
      · dsimp only [f₁, f₂]
        rw [hcongr_ball _ R hU _ _ hA hB, hcongr_ball _ R hU _ _ hAs_m hBs_m]; exact hE_le R
    have hf₂_anti : Antitone f₂ := fun _ _ ht ↦
      lintegral_mono fun _ ↦ lintegral_mono fun _ ↦ indicator_le_indicator_of_subset
        (fun _ hz ↦ (ENNReal.ofReal_le_ofReal ht).trans_lt hz) (fun _ ↦ zero_le) _
    have hlayer_eq : (∫⁻ t in Ioi (0 : ℝ), f₁ t) = ∫⁻ t in Ioi (0 : ℝ), f₂ t := by
      rw [← setLIntegral_setLIntegral_eq_layerCake hg_m,
        ← setLIntegral_setLIntegral_eq_layerCake hg_m, heq]
    have hae_eq : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), f₁ t = f₂ t :=
      ae_eq_of_ae_le_of_lintegral_le (.of_forall hf_le)
        (hlayer_eq ▸ (by rw [← setLIntegral_setLIntegral_eq_layerCake hg_m]; exact hfin.ne))
        hf₂_anti.measurable.aemeasurable hlayer_eq.ge
    have hdense : ∀ R₁ R₂ : ℝ, 0 < R₁ → R₁ < R₂ →
        ∃ R ∈ Icc R₁ R₂, E_ball A B R = E_ball sA sB R := by
      intro R₁ R₂ hR₁ hR₁₂
      have hφ_lt : φ R₂ < φ R₁ := hφ hR₁.le (hR₁.le.trans hR₁₂.le) hR₁₂
      have hφ_fin : φ R₂ < ∞ := hφ_lt.trans_le le_top
      let u := (φ R₂).toReal; let v := if φ R₁ = ∞ then u + 1 else (φ R₁).toReal
      have huv : u < v := by
        dsimp only [u, v]; split_ifs with htop
        · exact lt_add_one _
        · exact (ENNReal.toReal_lt_toReal hφ_fin.ne htop).2 hφ_lt
      have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
      have hIoo_pos : 0 < volume.restrict (Ioi (0 : ℝ)) (Ioo u v) := by
        rw [Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.2 (show Ioo u v ⊆ Ioi (0 : ℝ) from fun _ ht ↦ hu0.trans_lt ht.1),
          Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
      obtain ⟨t, ht, hft⟩ : ∃ t ∈ Ioo u v, f₁ t = f₂ t := by
        by_contra hnone; push Not at hnone
        exact hIoo_pos.ne' (measure_mono_null (fun t ht ↦ hnone t ht) (ae_iff.1 hae_eq))
      have hφR₂_lt : φ R₂ < ENNReal.ofReal t :=
        ENNReal.ofReal_toReal hφ_fin.ne ▸
          (ENNReal.ofReal_lt_ofReal_iff (hu0.trans_lt ht.1)).2 ht.1
      have ht_lt_φR₁ : ENNReal.ofReal t < φ R₁ := by
        dsimp only [v] at ht; split_ifs at ht with htop
        · rw [htop]; exact ENNReal.ofReal_lt_top
        · exact ENNReal.ofReal_toReal htop ▸
            (ENNReal.ofReal_lt_ofReal_iff (hu0.trans_lt (ht.1.trans ht.2))).2 ht.2
      rcases superlevel_radial_ae_eq_ball_or_univ hφ.antitoneOn hg_eq t with hU | ⟨R, _, hU⟩
      · exfalso; have hmem : R₂ ∈ {z : ℝ | ENNReal.ofReal t < g z} := by rw [hU]; trivial
        rw [mem_ofPred_eq, hg, abs_of_nonneg (hR₁.le.trans hR₁₂.le)] at hmem
        exact hφR₂_lt.not_gt hmem
      · have hR₁_le : R₁ ≤ R := by
          by_contra hlt; push Not at hlt
          exact (Real.volume_Ioo ▸ ENNReal.ofReal_pos.2 (sub_pos.2 (max_lt hlt hR₁))).ne'
            (le_antisymm ((measure_mono (show Ioo (max R 0) R₁ ⊆
              {z : ℝ | ENNReal.ofReal t < g z} \ ball 0 R from fun z hz ↦ ⟨by
                have hz0 : 0 ≤ z := (le_max_right R 0).trans hz.1.le
                rw [mem_ofPred_eq, hg, abs_of_nonneg hz0]
                exact ht_lt_φR₁.trans_le (hφ.antitoneOn hz0 hR₁.le hz.2.le),
                fun hzb ↦ ((le_max_left R 0).trans_lt hz.1).not_gt (lt_of_le_of_lt (le_abs_self z)
                  (by simpa [mem_ball_zero_iff] using hzb))⟩)).trans_eq
              (ae_subset.1 hU.subset)) zero_le)
        have hR_le : R ≤ R₂ := by
          by_contra hgt; push Not at hgt
          exact (Real.volume_Ioo ▸ ENNReal.ofReal_pos.2 (sub_pos.2 hgt)).ne'
            (le_antisymm ((measure_mono (show Ioo R₂ R ⊆
              ball (0 : ℝ) R \ {z : ℝ | ENNReal.ofReal t < g z} from fun z hz ↦
                have hz0 : 0 ≤ z := (hR₁.le.trans hR₁₂.le).trans hz.1.le
                ⟨by simpa [mem_ball_zero_iff, abs_of_nonneg hz0] using hz.2, fun hzg ↦ by
                  rw [mem_ofPred_eq, hg, abs_of_nonneg hz0] at hzg
                  exact (hzg.trans_le (hφ.antitoneOn (hR₁.le.trans hR₁₂.le) hz0 hz.1.le))
                    |>.not_gt hφR₂_lt⟩)).trans_eq (ae_subset.1 hU.symm.subset)) zero_le)
        dsimp only [f₁, f₂] at hft
        rw [hcongr_ball _ R hU _ _ hA hB, hcongr_ball _ R hU _ _ hAs_m hBs_m] at hft
        exact ⟨R, ⟨hR₁_le, hR_le⟩, hft⟩
    let a := (volume A).toReal / 2; let b := (volume B).toReal / 2
    have ha_pos : 0 < a := half_pos (ENNReal.toReal_pos hA0.ne' hAfin)
    have hb_pos : 0 < b := half_pos (ENNReal.toReal_pos hB0.ne' hBfin)
    let R₀ : ℝ := a + b
    have hR₀_rhs : E_ball sA sB R₀ = volume A * volume B := by
      dsimp only [E_ball, sA, sB]
      rw [symmetrizedBall_real_eq_Ioo hAfin, symmetrizedBall_real_eq_Ioo hBfin,
        setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
          setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ indicator_of_mem (by
            rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; dsimp only [R₀, a, b]
            exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) 1]
      simp [mul_comm, Real.volume_Ioo, sub_neg_eq_add, add_halves,
        ENNReal.ofReal_toReal hAfin, ENNReal.ofReal_toReal hBfin]
    have hE_R₀_ge : E_ball sA sB R₀ ≤ E_ball A B R₀ := by
      let ψ : ℝ → ℝ≥0∞ :=
        fun δ ↦ ENNReal.ofReal (2 * a - δ) * ENNReal.ofReal (2 * b - δ)
      have hlow : ∀ δ ∈ Ioo 0 (min a b), ψ δ ≤ E_ball A B R₀ :=
        fun δ ⟨hδ0, hδm⟩ ↦ by
        obtain ⟨R, hR_mem, hRE⟩ := hdense (R₀ - δ) R₀
          (by linarith [min_le_left a b, min_le_right a b]) (sub_lt_self R₀ hδ0)
        let Ia := Ioo (-a + δ / 2) (a - δ / 2); let Ib := Ioo (-b + δ / 2) (b - δ / 2)
        have hIoo_le : ψ δ ≤ E_ball sA sB R := by
          dsimp only [ψ, E_ball, sA, sB]
          rw [symmetrizedBall_real_eq_Ioo hAfin, symmetrizedBall_real_eq_Ioo hBfin]
          calc ENNReal.ofReal (2 * a - δ) * ENNReal.ofReal (2 * b - δ)
              = ∫⁻ _ in Ia, ∫⁻ _ in Ib, (1 : ℝ≥0∞) := by
                simp [mul_comm, Ia, Ib, Real.volume_Ioo,
                  show a - δ / 2 - (-a + δ / 2) = 2 * a - δ by ring,
                  show b - δ / 2 - (-b + δ / 2) = 2 * b - δ by ring]
            _ = ∫⁻ x in Ia, ∫⁻ y in Ib, (ball (0 : ℝ) R).indicator 1 (x - y) :=
                setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
                  setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ (indicator_of_mem (by
                    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
                    exact ⟨by linarith [hx.1, hy.2, hR_mem.1],
                      by linarith [hx.2, hy.1, hR_mem.1]⟩) 1).symm
            _ ≤ _ := lintegral_mono_set
                (show Ia ⊆ Ioo (-a) a from
                  fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) |>.trans
                (lintegral_mono fun _ ↦ lintegral_mono_set (show Ib ⊆ Ioo (-b) b from
                  fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩))
        exact hIoo_le.trans (hRE.symm.trans_le (lintegral_mono fun _ ↦
          lintegral_mono fun _ ↦ indicator_le_indicator_of_subset
            (ball_subset_ball hR_mem.2) (fun _ ↦ zero_le) _))
      have hψ_le : ψ 0 ≤ E_ball A B R₀ := by
        by_contra hlt; push Not at hlt
        have hc : ∀ r : ℝ, Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (r - δ))
            (𝓝 0) (𝓝 (ENNReal.ofReal (r - 0))) := fun _ ↦
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (continuousAt_const.sub continuousAt_id)
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((ENNReal.Tendsto.mul (hc (2 * a))
          (Or.inr ENNReal.ofReal_ne_top) (hc (2 * b))
          (Or.inr ENNReal.ofReal_ne_top)).eventually (eventually_gt_nhds hlt))
        let δ := min (ε / 2) (min a b / 2)
        have hδ_in : δ ∈ ball (0 : ℝ) ε := by
          rw [mem_ball_zero_iff, Real.norm_of_nonneg (le_min (by positivity)
            (by positivity [lt_min ha_pos hb_pos]))]
          exact (min_le_left _ _).trans_lt (half_lt_self hε)
        exact (hlow δ ⟨lt_min (half_pos hε) (half_pos (lt_min ha_pos hb_pos)),
          (min_le_right _ _).trans_lt (half_lt_self (lt_min ha_pos hb_pos))⟩).not_gt
          (hball hδ_in)
      rwa [show ψ 0 = E_ball sA sB R₀ by
        simp only [ψ, sub_zero, hR₀_rhs, show 2 * a = (volume A).toReal by dsimp only [a]; ring,
          show 2 * b = (volume B).toReal by dsimp only [b]; ring,
          ENNReal.ofReal_toReal hAfin, ENNReal.ofReal_toReal hBfin]] at hψ_le
    obtain ⟨A₀, -, hA₀m, hA₀eq⟩ := hA.exists_measurable_subset_ae_eq
    obtain ⟨B₀, -, hB₀m, hB₀eq⟩ := hB.exists_measurable_subset_ae_eq
    let μ₀ : Measure (ℝ × ℝ) := (volume.restrict A₀).prod (volume.restrict B₀)
    have hμ₀_univ : μ₀ univ = volume A * volume B := by
      rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
        Measure.restrict_apply_univ, measure_congr hA₀eq, measure_congr hB₀eq]
    have hprod_eq :
        (∫⁻ p : ℝ × ℝ, (ball (0 : ℝ) R₀).indicator 1 (p.1 - p.2) ∂μ₀) =
          ∫⁻ _ : ℝ × ℝ, (1 : ℝ≥0∞) ∂μ₀ := by
      rw [lintegral_prod (f := fun p : ℝ × ℝ ↦ (ball (0 : ℝ) R₀).indicator 1 (p.1 - p.2))
        ((measurable_const.indicator measurableSet_ball).comp
          (measurable_fst.sub measurable_snd)).aemeasurable]
      change E_ball A₀ B₀ R₀ = _
      rw [show E_ball A₀ B₀ R₀ = E_ball A B R₀ by
          dsimp only [E_ball]
          rw [Measure.restrict_congr_set hA₀eq, Measure.restrict_congr_set hB₀eq],
        le_antisymm (hE_le R₀) hE_R₀_ge, hR₀_rhs, lintegral_const, hμ₀_univ, one_mul]
    have hae_ind : (fun p : ℝ × ℝ ↦ (ball (0 : ℝ) R₀).indicator
        (1 : ℝ → ℝ≥0∞) (p.1 - p.2)) =ᵐ[μ₀] fun _ ↦ 1 :=
      ae_eq_of_ae_le_of_lintegral_le (.of_forall fun p : ℝ × ℝ ↦
          (indicator_le_self _ (1 : ℝ → ℝ≥0∞) (p.1 - p.2)).trans_eq (Pi.one_apply _))
        (by rw [hprod_eq, lintegral_const, hμ₀_univ, one_mul]
            exact ENNReal.mul_ne_top hAfin hBfin)
        aemeasurable_const hprod_eq.ge
    have hbound :
        ∀ᵐ p ∂μ₀, |p.1 - p.2| < (volume A₀).toReal / 2 + (volume B₀).toReal / 2 := by
      rw [measure_congr hA₀eq, measure_congr hB₀eq]
      refine hae_ind.mono fun p hp ↦ ?_
      by_cases hmem : p.1 - p.2 ∈ ball (0 : ℝ) R₀
      · simpa [mem_ball_zero_iff, Real.norm_eq_abs] using hmem
      · exfalso; simp [hmem] at hp
    obtain ⟨c, hAc, hBc⟩ := ae_Ioo_of_ae_abs_sub_le hA₀m hB₀m
      (measure_congr hA₀eq ▸ hA0) (measure_congr hA₀eq ▸ hAfin)
      (measure_congr hB₀eq ▸ hB0) (measure_congr hB₀eq ▸ hBfin) hbound
    rw [measure_congr hA₀eq] at hAc; rw [measure_congr hB₀eq] at hBc
    exact ⟨c, hA₀eq.symm.trans hAc, hB₀eq.symm.trans hBc⟩
  · rintro ⟨c, hAc, hBc⟩
    rw [← image_add_symmetrizedBall_real_eq_Ioo hAfin c] at hAc
    rw [← image_add_symmetrizedBall_real_eq_Ioo hBfin c] at hBc
    exact setLIntegral_setLIntegral_radial_eq_of_ae_eq_translate hAc hBc

end Real1D

/-! ### General-Dimension Equality Characterization on Inner Product Spaces -/

section GeneralDim

private lemma lintegral_indicator_riesz_eq_steiner_of_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] {A B : Set E} (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) {φ : ℝ → ℝ≥0∞} (hφ : AntitoneOn φ (Ici 0))
    {g : E → ℝ≥0∞} (hg : ∀ x, g x = φ ‖x‖)
    (heq : (∫⁻ x in A, ∫⁻ y in B, g (x - y)) =
      ∫⁻ x in symmetrizedBall volume A, ∫⁻ y in symmetrizedBall volume B, g (x - y))
    (e : E) (he : ‖e‖ = 1) :
    (∫⁻ x in A, ∫⁻ y in B, g (x - y)) =
      ∫⁻ x in steinerSymmetrization e he A,
        ∫⁻ y in steinerSymmetrization e he B, g (x - y) := by
  have hg_m := measurable_radial_of_antitoneOn hφ hg
  have hSeA := nullMeasurableSet_steinerSymmetrization e he hA
  have hSeB := nullMeasurableSet_steinerSymmetrization e he hB
  refine le_antisymm ?_ ((le_trans (by
      simpa only [symmetrizedBall_def, volume_steinerSymmetrization e he hA,
        volume_steinerSymmetrization e he hB] using
        setLIntegral_setLIntegral_radial_le hSeA hSeB hφ hg) heq.symm.le))
  rw [setLIntegral_setLIntegral_eq_layerCake hg_m, setLIntegral_setLIntegral_eq_layerCake hg_m]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  rw [setLIntegral_setLIntegral_eq_riesz hA hB, setLIntegral_setLIntegral_eq_riesz hSeA hSeB]
  rcases superlevel_radial_ae_eq_ball_or_univ hφ hg t with hU_univ | ⟨R, _, hU_ball⟩
  · rw [hU_univ]
    simp_rw [← setLIntegral_setLIntegral_eq_riesz hA hB,
      ← setLIntegral_setLIntegral_eq_riesz hSeA hSeB]
    simp [mul_comm, volume_steinerSymmetrization e he hA, volume_steinerSymmetrization e he hB]
  · rw [setLIntegral_setLIntegral_indicator_congr_ae A B hU_ball,
      setLIntegral_setLIntegral_indicator_congr_ae _ _ hU_ball]
    have hst := lintegral_indicator_riesz_le_steinerSymmetrization e he
      hA measurableSet_ball.nullMeasurableSet hB (B := ball (0 : E) R)
    rwa [steinerSymmetrization_ball_zero e he R] at hst

private lemma measurable_add_smul_line {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace P] (e : E) {u : P → (ℝ ∙ e)ᗮ} {v : P → ℝ}
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun q ↦ (u q : E) + v q • e) :=
  (continuous_subtypeVal.measurable.comp hu).add (hv.smul_const e)

private lemma slice_lintegral_eq_and_aemeasurable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (e : E) (he : ‖e‖ = 1) {X Y : Set E} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    {g : E → ℝ≥0∞} (hg_m : Measurable g) :
    (∫⁻ x in X, ∫⁻ y in Y, g (x - y)) =
      ∫⁻ p : (ℝ ∙ e)ᗮ × (ℝ ∙ e)ᗮ,
        (∫⁻ t in {t : ℝ | (p.1 : E) + t • e ∈ X},
          ∫⁻ s in {s : ℝ | (p.2 : E) + s • e ∈ Y},
            g (((p.1 - p.2 : (ℝ ∙ e)ᗮ) : E) + (t - s) • e)) ∂(volume.prod volume) ∧
    AEMeasurable (fun p : (ℝ ∙ e)ᗮ × (ℝ ∙ e)ᗮ ↦
      ∫⁻ t in {t : ℝ | (p.1 : E) + t • e ∈ X},
        ∫⁻ s in {s : ℝ | (p.2 : E) + s • e ∈ Y},
          g (((p.1 - p.2 : (ℝ ∙ e)ᗮ) : E) + (t - s) • e)) (volume.prod volume) := by
  have hint_ind : ∀ {Z : Set E}, MeasurableSet Z →
      ∀ (y : (ℝ ∙ e)ᗮ) (f : ℝ → ℝ≥0∞),
      (∫⁻ t in {t : ℝ | (y : E) + t • e ∈ Z}, f t) =
        ∫⁻ t : ℝ, Z.indicator 1 ((y : E) + t • e) * f t := fun {Z} hZ y f ↦ by
    have hmZ : MeasurableSet ((fun t : ℝ ↦ (y : E) + t • e) ⁻¹' Z) :=
      hZ.preimage (measurable_const.add (measurable_id.smul_const e))
    change (∫⁻ t in (fun t : ℝ ↦ (y : E) + t • e) ⁻¹' Z, f t) = _
    rw [← lintegral_indicator hmZ]
    exact lintegral_congr fun t ↦ by by_cases ht : (y : E) + t • e ∈ Z <;> simp [ht]
  let F : ((ℝ ∙ e)ᗮ × (ℝ ∙ e)ᗮ) × (ℝ × ℝ) → ℝ≥0∞ := fun q ↦
    X.indicator (1 : E → ℝ≥0∞) ((q.1.1 : E) + q.2.1 • e) *
      (Y.indicator 1 ((q.1.2 : E) + q.2.2 • e) *
        g (((q.1.1 - q.1.2 : (ℝ ∙ e)ᗮ) : E) + (q.2.1 - q.2.2) • e))
  have hm : Measurable F :=
    ((measurable_const.indicator hX).comp (measurable_add_smul_line e
      (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd))).mul
      (((measurable_const.indicator hY).comp (measurable_add_smul_line e
        (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))).mul
        (hg_m.comp (measurable_add_smul_line e
          ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))
          ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))))
  have hae : AEMeasurable (fun p : (ℝ ∙ e)ᗮ × (ℝ ∙ e)ᗮ ↦
      ∫⁻ t in {t : ℝ | (p.1 : E) + t • e ∈ X},
        ∫⁻ s in {s : ℝ | (p.2 : E) + s • e ∈ Y},
          g (((p.1 - p.2 : (ℝ ∙ e)ᗮ) : E) + (t - s) • e)) (volume.prod volume) :=
    (Measurable.lintegral_prod_right' (ν := (volume.prod volume : Measure (ℝ × ℝ)))
      hm).aemeasurable.congr (.of_forall fun p ↦ Eq.symm <| by
        dsimp only
        rw [lintegral_prod (fun r : ℝ × ℝ ↦ F (p, r))
          (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable, hint_ind hX]
        exact lintegral_congr fun t ↦ by
          rw [hint_ind hY]; by_cases ht : (p.1 : E) + t • e ∈ X <;> simp [F, ht])
  refine ⟨?_, hae⟩
  have hlhs : (∫⁻ x in X, ∫⁻ y in Y, g (x - y)) =
      ∫⁻ x : E, ∫⁻ y : E, X.indicator 1 x * (Y.indicator 1 y * g (x - y)) := by
    rw [← lintegral_indicator hX]; exact lintegral_congr fun x ↦ by
      by_cases hx : x ∈ X
      · simp only [indicator_of_mem hx, Pi.one_apply, one_mul, ← lintegral_indicator hY]
        exact lintegral_congr fun y ↦ by by_cases hy : y ∈ Y <;> simp [hy]
      · simp [hx]
  have hm_xy : Measurable fun p : E × E ↦
      X.indicator (1 : E → ℝ≥0∞) p.1 * (Y.indicator 1 p.2 * g (p.1 - p.2)) :=
    ((measurable_const.indicator hX).comp measurable_fst).mul
      (((measurable_const.indicator hY).comp measurable_snd).mul
        (hg_m.comp (measurable_fst.sub measurable_snd)))
  rw [hlhs, lintegral_eq_lintegral_lintegral_line e he
    (Measurable.lintegral_prod_right' hm_xy).aemeasurable, lintegral_prod _ hae]
  refine lintegral_congr fun y₁ ↦ ?_
  have hinner : ∀ t : ℝ,
      (∫⁻ y : E, X.indicator (1 : E → ℝ≥0∞) ((y₁ : E) + t • e) *
          (Y.indicator 1 y * g (((y₁ : E) + t • e) - y))) =
        ∫⁻ y₂ : (ℝ ∙ e)ᗮ, ∫⁻ s : ℝ, F ((y₁, y₂), (t, s)) := fun t ↦
    (lintegral_eq_lintegral_lintegral_line e he
      (hm_xy.comp (measurable_const.prodMk measurable_id)).aemeasurable).trans
      (lintegral_congr fun y₂ ↦ lintegral_congr fun s ↦ by
        dsimp only [F, Function.comp_apply, id_eq]
        rw [show ((y₁ : E) + t • e) - ((y₂ : E) + s • e) =
            ((y₁ - y₂ : (ℝ ∙ e)ᗮ) : E) + (t - s) • e by
          rw [Submodule.coe_sub, sub_smul]; abel])
  simp_rw [hinner]
  rw [lintegral_lintegral_swap (Measurable.lintegral_prod_right'
    (hm.comp ((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).aemeasurable]
  refine lintegral_congr fun y₂ ↦ ?_
  rw [hint_ind hX]; refine lintegral_congr fun t ↦ ?_
  rw [hint_ind hY]; by_cases ht : (y₁ : E) + t • e ∈ X <;> simp [F, ht]

private lemma exists_smul_shift_ae_eq_steinerSymmetrization {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {A B : Set E} (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    (hA0 : 0 < volume A) (hAfin : volume A ≠ ∞) (hB0 : 0 < volume B) (hBfin : volume B ≠ ∞)
    {φ : ℝ → ℝ≥0∞} (hφ : StrictAntiOn φ (Ici 0))
    {g : E → ℝ≥0∞} (hg : ∀ x, g x = φ ‖x‖)
    (hfin : ∫⁻ x in symmetrizedBall volume A,
      ∫⁻ y in symmetrizedBall volume B, g (x - y) < ∞)
    (heq : (∫⁻ x in A, ∫⁻ y in B, g (x - y)) =
      ∫⁻ x in symmetrizedBall volume A, ∫⁻ y in symmetrizedBall volume B, g (x - y))
    (e : E) (he : ‖e‖ = 1) :
    ∃ c : ℝ,
      A =ᵐ[volume] (fun x ↦ x + c • e) '' steinerSymmetrization e he A ∧
      B =ᵐ[volume] (fun x ↦ x + c • e) '' steinerSymmetrization e he B := by
  have hSe_eq := lintegral_indicator_riesz_eq_steiner_of_eq hA hB hφ.antitoneOn hg heq e he
  have hSe_fin : (∫⁻ x in steinerSymmetrization e he A,
      ∫⁻ y in steinerSymmetrization e he B, g (x - y)) < ∞ := hSe_eq ▸ heq ▸ hfin
  obtain ⟨A₀, -, hA₀m, hA₀eq⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨B₀, -, hB₀m, hB₀eq⟩ := hB.exists_measurable_subset_ae_eq
  have hSeA₀ := steinerSymmetrization_ae_eq e he hA₀eq
  have hSeB₀ := steinerSymmetrization_ae_eq e he hB₀eq
  have hA₀vol := measure_congr hA₀eq; have hB₀vol := measure_congr hB₀eq
  rw [Measure.restrict_congr_set hA₀eq.symm, Measure.restrict_congr_set hB₀eq.symm,
    Measure.restrict_congr_set hSeA₀.symm, Measure.restrict_congr_set hSeB₀.symm] at hSe_eq
  rw [Measure.restrict_congr_set hSeA₀.symm, Measure.restrict_congr_set hSeB₀.symm] at hSe_fin
  have hg_m := measurable_radial_of_antitoneOn hφ.antitoneOn hg
  let Asec : (ℝ ∙ e)ᗮ → Set ℝ := fun y₁ ↦ {t : ℝ | (y₁ : E) + t • e ∈ A₀}
  let Bsec : (ℝ ∙ e)ᗮ → Set ℝ := fun y₂ ↦ {s : ℝ | (y₂ : E) + s • e ∈ B₀}
  let J₁ : (ℝ ∙ e)ᗮ → (ℝ ∙ e)ᗮ → ℝ≥0∞ := fun y₁ y₂ ↦
    ∫⁻ t in Asec y₁, ∫⁻ s in Bsec y₂,
      g (((y₁ - y₂ : (ℝ ∙ e)ᗮ) : E) + (t - s) • e)
  let J₂ : (ℝ ∙ e)ᗮ → (ℝ ∙ e)ᗮ → ℝ≥0∞ := fun y₁ y₂ ↦
    ∫⁻ t in symmetrizedBall volume (Asec y₁), ∫⁻ s in symmetrizedBall volume (Bsec y₂),
      g (((y₁ - y₂ : (ℝ ∙ e)ᗮ) : E) + (t - s) • e)
  obtain ⟨hI₁, _⟩ := slice_lintegral_eq_and_aemeasurable e he hA₀m hB₀m hg_m
  obtain ⟨hI₂, hJ₂_m⟩ := slice_lintegral_eq_and_aemeasurable e he
    (measurableSet_steinerSymmetrization e he hA₀m)
    (measurableSet_steinerSymmetrization e he hB₀m) hg_m
  have hsec_s : ∀ (X : Set E) (y : (ℝ ∙ e)ᗮ),
      {t : ℝ | (y : E) + t • e ∈ steinerSymmetrization e he X} =
        symmetrizedBall volume {t : ℝ | (y : E) + t • e ∈ X} := fun _ _ ↦ by
    rw [lineSection_steinerSymmetrization, eball_half_real_eq_symmetrizedBall]
  simp_rw [hsec_s A₀, hsec_s B₀] at hI₂ hJ₂_m
  have hψ_anti : ∀ y₁ y₂ : (ℝ ∙ e)ᗮ,
      StrictAntiOn (fun r : ℝ ↦ φ √(‖y₁ - y₂‖ ^ 2 + r ^ 2)) (Ici 0) :=
    fun y₁ y₂ r₁ hr₁ r₂ _ hlt ↦ hφ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_lt_sqrt (by positivity)
        (by nlinarith [sq_lt_sq' (by linarith [mem_Ici.1 hr₁]) hlt]))
  have hJ_radial : ∀ (y₁ y₂ : (ℝ ∙ e)ᗮ) (u : ℝ),
      g (((y₁ - y₂ : (ℝ ∙ e)ᗮ) : E) + u • e) =
        φ √(‖y₁ - y₂‖ ^ 2 + |u| ^ 2) := fun _ _ _ ↦ by
    rw [hg, ← Real.sqrt_sq (norm_nonneg _), norm_add_smul_sq e he, sq_abs]
  have hsec_m : ∀ {X : Set E}, MeasurableSet X → ∀ y : (ℝ ∙ e)ᗮ,
      NullMeasurableSet {t : ℝ | (y : E) + t • e ∈ X} volume := fun hX _ ↦
    (hX.preimage (continuous_const.add (continuous_id.smul continuous_const)).measurable)
      |>.nullMeasurableSet
  have hJ_le : ∀ p : (ℝ ∙ e)ᗮ × (ℝ ∙ e)ᗮ, J₁ p.1 p.2 ≤ J₂ p.1 p.2 :=
    fun p ↦ by
      dsimp only [J₁, J₂]; simp_rw [hJ_radial p.1 p.2]
      exact setLIntegral_setLIntegral_radial_le (hsec_m hA₀m p.1) (hsec_m hB₀m p.2)
        (hψ_anti p.1 p.2).antitoneOn (fun _ ↦ by rw [Real.norm_eq_abs])
  have hprod_eq :
      (∫⁻ p : (ℝ ∙ e)ᗮ × (ℝ ∙ e)ᗮ, J₁ p.1 p.2 ∂(volume.prod volume)) =
        ∫⁻ p : (ℝ ∙ e)ᗮ × (ℝ ∙ e)ᗮ, J₂ p.1 p.2 ∂(volume.prod volume) :=
    hI₁.symm.trans (hSe_eq.trans hI₂)
  have hG : ∀ᵐ p : (ℝ ∙ e)ᗮ × (ℝ ∙ e)ᗮ ∂(volume.prod volume),
      J₁ p.1 p.2 = J₂ p.1 p.2 ∧ J₂ p.1 p.2 < ∞ :=
    (ae_eq_of_ae_le_of_lintegral_le (.of_forall hJ_le) (hprod_eq ▸ (hI₂ ▸ hSe_fin).ne)
      hJ₂_m hprod_eq.ge).and (ae_lt_top' hJ₂_m (hI₂ ▸ hSe_fin).ne)
  have hP_ex : ∀ {X : Set E} {P : (ℝ ∙ e)ᗮ → Prop}, NullMeasurableSet X volume →
      0 < volume X → volume X ≠ ∞ → (∀ᵐ y : (ℝ ∙ e)ᗮ, P y) →
      ∃ y : (ℝ ∙ e)ᗮ, (0 < volume {t : ℝ | (y : E) + t • e ∈ X} ∧
        volume {t : ℝ | (y : E) + t • e ∈ X} ≠ ∞) ∧ P y :=
    fun {X P} hXm hX0 hXfin hP ↦ by
      by_contra hnone; push Not at hnone
      refine hX0.ne' ?_; rw [volume_eq_lintegral_volume_lineSection e he hXm,
        (lintegral_eq_zero_iff' (aemeasurable_volume_lineSection e he hXm)).2 ?_]
      filter_upwards [ae_volume_lineSection_lt_top e he hXm hXfin, hP] with y hyfin hyP
      by_contra hne0; exact hnone y ⟨pos_iff_ne_zero.2 hne0, hyfin.ne⟩ hyP
  obtain ⟨y₁₀, hy₁₀_PA, hy₁₀_Q⟩ := hP_ex hA₀m.nullMeasurableSet (hA₀vol ▸ hA0)
    (hA₀vol ▸ hAfin) (Measure.ae_ae_of_ae_prod hG)
  obtain ⟨y₂₀, hy₂₀_PB, hy₂₀_G, hy₂₀_Q⟩ :=
    hP_ex hB₀m.nullMeasurableSet (hB₀vol ▸ hB0) (hB₀vol ▸ hBfin)
      (hy₁₀_Q.and (Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hG)))
  obtain ⟨c, hAc₀, hBc₀⟩ := (lintegral_indicator_riesz_1d_eq_iff (hsec_m hA₀m y₁₀)
    (hsec_m hB₀m y₂₀) hy₁₀_PA.1 hy₁₀_PA.2 hy₂₀_PB.1 hy₂₀_PB.2
    (hψ_anti y₁₀ y₂₀) (hJ_radial y₁₀ y₂₀) hy₂₀_G.2).1 hy₂₀_G.1
  have hsec_ae : ∀ {S : Set ℝ}, NullMeasurableSet S volume → volume S ≠ ∞ →
      (volume S ≠ 0 → ∃ c' : ℝ, S =ᵐ[volume] Ioo (c' - (volume S).toReal / 2)
          (c' + (volume S).toReal / 2) ∧ c' = c) →
      S =ᵐ[volume] (fun t ↦ t + c) '' symmetrizedBall volume S :=
    fun {S} hSm hSfin hpos ↦ by
      by_cases hS0 : volume S = 0
      · rw [show symmetrizedBall volume S = ∅ by rw [symmetrizedBall_def, hS0]; ext; simp,
          image_empty]; exact ae_eq_empty.2 hS0
      · obtain ⟨c', hSc', rfl⟩ := hpos hS0
        rwa [image_add_symmetrizedBall_real_eq_Ioo hSfin c']
  have hA_sec_ae : ∀ᵐ y₁ : (ℝ ∙ e)ᗮ,
      Asec y₁ =ᵐ[volume] (fun t ↦ t + c) '' symmetrizedBall volume (Asec y₁) := by
    filter_upwards [ae_volume_lineSection_lt_top e he hA₀m.nullMeasurableSet
      (hA₀vol ▸ hAfin), hy₂₀_Q] with y₁ hyfin hyG
    refine hsec_ae (hsec_m hA₀m y₁) hyfin.ne fun hy0 ↦ ?_
    obtain ⟨c₁, hAc₁, hBc₁⟩ := (lintegral_indicator_riesz_1d_eq_iff (hsec_m hA₀m y₁)
      (hsec_m hB₀m y₂₀) (pos_iff_ne_zero.2 hy0) hyfin.ne hy₂₀_PB.1 hy₂₀_PB.2
      (hψ_anti y₁ y₂₀) (hJ_radial y₁ y₂₀) hyG.2).1 hyG.1
    exact ⟨c₁, hAc₁, Ioo_symm_ae_eq_center_unique
      (half_pos (ENNReal.toReal_pos hy₂₀_PB.1.ne' hy₂₀_PB.2)) (hBc₁.symm.trans hBc₀)⟩
  have hB_sec_ae : ∀ᵐ y₂ : (ℝ ∙ e)ᗮ,
      Bsec y₂ =ᵐ[volume] (fun s ↦ s + c) '' symmetrizedBall volume (Bsec y₂) := by
    filter_upwards [ae_volume_lineSection_lt_top e he hB₀m.nullMeasurableSet
      (hB₀vol ▸ hBfin), hy₁₀_Q] with y₂ hyfin hyG
    refine hsec_ae (hsec_m hB₀m y₂) hyfin.ne fun hy0 ↦ ?_
    obtain ⟨c₂, hAc₂, hBc₂⟩ :=
      (lintegral_indicator_riesz_1d_eq_iff (hsec_m hA₀m y₁₀) (hsec_m hB₀m y₂)
        hy₁₀_PA.1 hy₁₀_PA.2 (pos_iff_ne_zero.2 hy0) hyfin.ne
        (hψ_anti y₁₀ y₂) (hJ_radial y₁₀ y₂) hyG.2).1 hyG.1
    exact ⟨c₂, hBc₂, Ioo_symm_ae_eq_center_unique
      (half_pos (ENNReal.toReal_pos hy₁₀_PA.1.ne' hy₁₀_PA.2)) (hAc₂.symm.trans hAc₀)⟩
  have hglue : ∀ (X : Set E), NullMeasurableSet X volume →
      (∀ᵐ y : (ℝ ∙ e)ᗮ, {t : ℝ | (y : E) + t • e ∈ X} =ᵐ[volume]
        (fun t ↦ t + c) '' symmetrizedBall volume {t : ℝ | (y : E) + t • e ∈ X}) →
      X =ᵐ[volume] (fun x ↦ x + c • e) '' steinerSymmetrization e he X :=
    fun X hXm hsec ↦ by
      refine measure_symmDiff_eq_zero_iff.1 ((volume_eq_zero_iff_ae_volume_lineSection_eq_zero
        e he (hXm.symmDiff (nullMeasurableSet_image_add
          (nullMeasurableSet_steinerSymmetrization e he hXm) (c • e)))).2 ?_)
      filter_upwards [hsec] with y hy
      have hsecY : {t : ℝ | (y : E) + t • e ∈
            (fun x ↦ x + c • e) '' steinerSymmetrization e he X} =
          (fun t ↦ t + c) '' symmetrizedBall volume {t : ℝ | (y : E) + t • e ∈ X} := by
        ext t; rw [preimage_add_neg_image_add, mem_ofPred_eq, mem_preimage,
          show (y : E) + t • e + (-(c • e)) = (y : E) + (t - c) • e by rw [sub_smul]; abel,
          mem_steinerSymmetrization, eball_half_real_eq_symmetrizedBall]
        exact ⟨fun ht ↦ ⟨t - c, ht, sub_add_cancel t c⟩,
          fun ⟨_, hu, hut⟩ ↦ by rwa [← hut, add_sub_cancel_right]⟩
      rwa [show {t : ℝ | (y : E) + t • e ∈
            X ∆ ((fun x ↦ x + c • e) '' steinerSymmetrization e he X)} =
          {t : ℝ | (y : E) + t • e ∈ X} ∆
            {t : ℝ | (y : E) + t • e ∈
              (fun x ↦ x + c • e) '' steinerSymmetrization e he X} from rfl,
        hsecY, measure_symmDiff_eq_zero_iff]
  have him_ae : ∀ {X₁ X₂ : Set E}, X₁ =ᵐ[volume] X₂ →
      (fun x ↦ x + c • e) '' X₁ =ᵐ[volume] (fun x ↦ x + c • e) '' X₂ :=
    fun {X₁ X₂} hX ↦ preimage_add_neg_image_add X₁ (c • e) ▸
      preimage_add_neg_image_add X₂ (c • e) ▸
      (measurePreserving_add_right (volume : Measure E)
        (-(c • e))).quasiMeasurePreserving.preimage_ae_eq hX
  exact ⟨c,
    hA₀eq.symm.trans ((hglue A₀ hA₀m.nullMeasurableSet hA_sec_ae).trans (him_ae hSeA₀)),
    hB₀eq.symm.trans ((hglue B₀ hB₀m.nullMeasurableSet hB_sec_ae).trans (him_ae hSeB₀))⟩

private lemma exists_neg_preimage_ae_eq_translate_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {A B : Set E}
    (hdir : ∀ (e : E) (he : ‖e‖ = 1), ∃ c : ℝ,
      A =ᵐ[volume] (fun x ↦ x + c • e) '' steinerSymmetrization e he A ∧
      B =ᵐ[volume] (fun x ↦ x + c • e) '' steinerSymmetrization e he B) :
    ∃ c₀ : E,
      Neg.neg ⁻¹' ((fun x ↦ x + (-c₀)) '' A) =ᵐ[volume] (fun x ↦ x + (-c₀)) '' A ∧
      Neg.neg ⁻¹' ((fun x ↦ x + (-c₀)) '' B) =ᵐ[volume] (fun x ↦ x + (-c₀)) '' B := by
  let b := stdOrthonormalBasis ℝ E
  have hb_norm : ∀ i, ‖b i‖ = 1 := fun i ↦ b.orthonormal.1 i
  choose c hc using fun i ↦ hdir (b i) (hb_norm i)
  let c₀ : E := ∑ i, c i • b i
  have hsingle : ∀ (X : Set E), (∀ i, X =ᵐ[volume]
        (fun x ↦ x + c i • b i) '' steinerSymmetrization (b i) (hb_norm i) X) →
      Neg.neg ⁻¹' ((fun x ↦ x + (-c₀)) '' X) =ᵐ[volume] (fun x ↦ x + (-c₀)) '' X :=
    fun X hXc ↦ by
      let X' : Set E := (fun x ↦ x + (-c₀)) '' X
      have hrefl : ∀ i, (ℝ ∙ b i)ᗮ.reflection ⁻¹' X' =ᵐ[volume] X' := fun i ↦ by
        let Si := steinerSymmetrization (b i) (hb_norm i) X; let vi : E := (-c₀) + c i • b i
        have hvi : ⟪b i, vi⟫ = 0 := by
          simp only [vi, c₀, inner_add_right, inner_neg_right, inner_sum, inner_smul_right]
          rw [Finset.sum_eq_single i
            (fun _ _ hji ↦ by rw [b.orthonormal.2 hji.symm, mul_zero])
            (fun hi ↦ absurd (Finset.mem_univ i) hi),
            real_inner_self_eq_norm_sq, hb_norm i, one_pow, mul_one, neg_add_cancel]
        have hX'i : X' =ᵐ[volume] (fun x ↦ x + (-vi)) ⁻¹' Si := by
          have h2 := (measurePreserving_add_right (volume : Measure E) c₀).quasiMeasurePreserving
            |>.preimage_ae_eq (show X =ᵐ[volume] (fun x ↦ x + (-(c i • b i))) ⁻¹' Si by
              simpa only [preimage_add_neg_image_add] using hXc i)
          rw [show X' = (fun x ↦ x + c₀) ⁻¹' X by simp [X']]
          exact h2.trans (EventuallyEqSet.of_eq (by
            ext x; simp only [mem_preimage, vi, neg_add, neg_neg, add_assoc]))
        have hρ_pre : (ℝ ∙ b i)ᗮ.reflection ⁻¹' ((fun x ↦ x + (-vi)) ⁻¹' Si) =
            (fun x ↦ x + (-vi)) ⁻¹' Si := by
          ext x
          have hρvi : (ℝ ∙ b i)ᗮ.reflection vi = vi := by
            rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
              hb_norm i, hvi]; simp
          simp only [mem_preimage, ← show (ℝ ∙ b i)ᗮ.reflection (x + (-vi)) =
            (ℝ ∙ b i)ᗮ.reflection x + (-vi) by rw [map_add, map_neg, hρvi]]
          exact ⟨fun h ↦ (preimage_reflection_steinerSymmetrization _ (hb_norm i) X).subset h,
            fun h ↦ (preimage_reflection_steinerSymmetrization _ (hb_norm i) X).superset h⟩
        exact ((ℝ ∙ b i)ᗮ.reflection.measurePreserving.quasiMeasurePreserving.preimage_ae_eq
          hX'i).trans (by rw [hρ_pre]; exact hX'i.symm)
      let T : Finset (Fin (Module.finrank ℝ E)) → (E → E) :=
        fun s x ↦ x - (2 : ℝ) • ∑ i ∈ s, ⟪b i, x⟫ • b i
      have hT_mp : ∀ s : Finset (Fin (Module.finrank ℝ E)),
          MeasurePreserving (T s) volume volume ∧ (T s) ⁻¹' X' =ᵐ[volume] X' := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => exact ⟨by convert MeasurePreserving.id volume; ext x; simp [T], by simp [T]⟩
        | @insert i s his ih =>
          have hcomp : T (insert i s) = (ℝ ∙ b i)ᗮ.reflection ∘ T s := by
            ext x
            have hinner : ⟪b i, T s x⟫ = ⟪b i, x⟫ := by
              simp only [T, inner_sub_right, inner_smul_right, inner_sum]
              rw [Finset.sum_eq_zero fun j hj ↦ by
                rw [b.orthonormal.2 (ne_of_mem_of_not_mem hj his).symm, mul_zero]]; ring
            rw [Function.comp_apply, Submodule.reflection_orthogonal_apply,
              Submodule.reflection_singleton_apply, hb_norm i, hinner]
            simp only [T, Finset.sum_insert his, smul_add]; module
          rw [hcomp]; exact ⟨(ℝ ∙ b i)ᗮ.reflection.measurePreserving.comp ih.1,
            (ih.1.quasiMeasurePreserving.preimage_ae_eq (hrefl i)).trans ih.2⟩
      have hTuniv : T Finset.univ = Neg.neg := by ext x; simp only [T, b.sum_repr' x]; module
      change Neg.neg ⁻¹' X' =ᵐ[volume] X'; rw [← hTuniv]; exact (hT_mp Finset.univ).2
  exact ⟨c₀, hsingle A (fun i ↦ (hc i).1), hsingle B (fun i ↦ (hc i).2)⟩

private lemma ae_eq_of_translate_ae_eq_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : NullMeasurableSet S volume) (hS0 : 0 < volume S) (hSfin : volume S ≠ ∞)
    {v : E} (hv : (fun x ↦ x + v) '' S =ᵐ[volume] S) : v = 0 := by
  by_contra hv0; have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have htend : Tendsto (fun m : ℕ ↦ volume (S ∩ ball (0 : E) m)) atTop
      (𝓝 (volume (⋃ m : ℕ, S ∩ ball (0 : E) m))) :=
    tendsto_measure_iUnion_atTop fun _ _ hmn ↦
      inter_subset_inter_right S (ball_subset_ball (Nat.cast_le.2 hmn))
  rw [← show S = ⋃ n : ℕ, S ∩ ball (0 : E) n by
    ext x; simp only [mem_iUnion, mem_inter_iff, mem_ball_zero_iff]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt ‖x‖; ⟨n, hx, hn⟩,
      fun ⟨_, hx, _⟩ ↦ hx⟩] at htend
  obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds (ENNReal.half_lt_self hS0.ne' hSfin))).exists
  let R : ℝ := N; obtain ⟨k, hk⟩ := exists_nat_gt (2 * R / ‖v‖)
  have hk_norm : 2 * R < ‖(k : ℝ) • v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)]; exact (div_lt_iff₀ hv_pos).1 hk
  have hiter : ∀ m : ℕ, (fun x ↦ x + (m : ℝ) • v) '' S =ᵐ[volume] S := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [show ((fun x ↦ x + ((m + 1 : ℕ) : ℝ) • v) '' S) =
          (fun x ↦ x + (-v)) ⁻¹' ((fun x ↦ x + (m : ℝ) • v) '' S) by
        ext x; simp only [mem_image, mem_preimage, Nat.cast_succ, add_smul, one_smul]
        exact ⟨fun ⟨u, hu, hux⟩ ↦ ⟨u, hu, by rw [← hux]; abel⟩,
          fun ⟨u, hu, hux⟩ ↦ ⟨u, hu, by
            have := congr_arg (· + v) hux; simpa [add_assoc] using this⟩⟩]
      exact ((measurePreserving_add_right (volume : Measure E) (-v)).quasiMeasurePreserving
        |>.preimage_ae_eq ihm).trans (by rwa [← preimage_add_neg_image_add])
  let U₁ := S ∩ ball (0 : E) R; let U₂ := (fun x ↦ x + (k : ℝ) • v) '' U₁
  have hdisj : Disjoint U₁ U₂ :=
    disjoint_left.2 fun _ ⟨_, hxR1⟩ ⟨u, ⟨_, huR⟩, hux⟩ ↦ by
      rw [mem_ball_zero_iff] at hxR1 huR; dsimp only at hux
      have htri : ‖(k : ℝ) • v‖ ≤ ‖u + (k : ℝ) • v‖ + ‖u‖ :=
        (norm_sub_le (u + (k : ℝ) • v) u).trans_eq' (congrArg norm (by abel))
      rw [hux] at htri; linarith
  have hU₂_le : volume (U₁ ∪ U₂) ≤ volume S := by
    refine (measure_mono (show U₁ ∪ U₂ ⊆
        S ∪ (((fun x ↦ x + (k : ℝ) • v) '' S) \ S) from by
      rintro x (⟨hxS, _⟩ | ⟨u, ⟨huS, _⟩, rfl⟩)
      · exact Or.inl hxS
      · exact by_cases Or.inl fun hmem ↦ Or.inr ⟨⟨u, huS, rfl⟩, hmem⟩)).trans
      ((measure_union_le _ _).trans (by rw [ae_subset.1 (hiter k).subset, add_zero]))
  have hU₁U₂ := measure_union₀ (nullMeasurableSet_image_add
    (hS.inter measurableSet_ball.nullMeasurableSet) ((k : ℝ) • v)) hdisj.aedisjoint
  rw [show volume U₂ = volume U₁ by simp [U₂]] at hU₁U₂
  exact ((ENNReal.add_halves (volume S)) ▸ ENNReal.add_lt_add hN hN).not_ge
    (hU₁U₂.symm.trans_le hU₂_le)

private lemma steinerSymmetrization_ae_eq_of_neg_preimage_ae_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {A : Set E} (hA : NullMeasurableSet A volume) (hA0 : 0 < volume A)
    (hAfin : volume A ≠ ∞) (hneg : Neg.neg ⁻¹' A =ᵐ[volume] A) (e : E) (he : ‖e‖ = 1)
    {c : ℝ} (hc : A =ᵐ[volume] (fun x ↦ x + c • e) '' steinerSymmetrization e he A) :
    steinerSymmetrization e he A =ᵐ[volume] A := by
  let S := steinerSymmetrization e he A
  have hSm := nullMeasurableSet_steinerSymmetrization e he hA
  have hS_neg : Neg.neg ⁻¹' S =ᵐ[volume] S := by
    rw [show Neg.neg ⁻¹' S = steinerSymmetrization e he (Neg.neg ⁻¹' A) by
      ext x; simp only [mem_preimage, S, mem_steinerSymmetrization_iff, inner_neg_right,
        mem_eball, edist_zero_right, eNorm_neg]
      rw [show {t : ℝ | -x + t • e ∈ A} =
            Neg.neg ⁻¹' {t : ℝ | x + t • e ∈ Neg.neg ⁻¹' A} by
          ext t; simp [show -x + t • e = -(x + (-t) • e) by module],
        (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage_emb
          (Homeomorph.neg ℝ).measurableEmbedding _]; rfl]
    exact steinerSymmetrization_ae_eq e he hneg
  have hc_pre : A =ᵐ[volume] (fun x ↦ x + (-(c • e))) ⁻¹' S :=
    preimage_add_neg_image_add S (c • e) ▸ hc
  have hneg_c : Neg.neg ⁻¹' A =ᵐ[volume] (fun x ↦ x + c • e) ⁻¹' S := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
      |>.preimage_ae_eq hc_pre
    rw [show Neg.neg ⁻¹' ((fun x ↦ x + (-(c • e))) ⁻¹' S) =
      (fun x ↦ x + c • e) ⁻¹' (Neg.neg ⁻¹' S) by
        ext x; simp [show -x + -(c • e) = -(x + c • e) by module]] at hmp
    exact hmp.trans ((measurePreserving_add_right (volume : Measure E) (c • e))
      |>.quasiMeasurePreserving.preimage_ae_eq hS_neg)
  have hshift : (fun x ↦ x + (2 * c) • e) '' S =ᵐ[volume] S := by
    have hmp := (measurePreserving_add_right (volume : Measure E) (-(c • e)))
      |>.quasiMeasurePreserving.preimage_ae_eq (hc_pre.symm.trans (hneg.symm.trans hneg_c))
    rw [show (fun x ↦ x + (-(c • e))) ⁻¹' ((fun x ↦ x + (-(c • e))) ⁻¹' S) =
        (fun x ↦ x + (-((2 * c) • e))) ⁻¹' S by
          ext x; simp [show x + -(c • e) + -(c • e) = x + -((2 * c) • e) by module],
      show (fun x ↦ x + (-(c • e))) ⁻¹' ((fun x ↦ x + c • e) ⁻¹' S) = S by
        ext x; simp] at hmp
    simpa only [preimage_add_neg_image_add] using hmp
  have hv0 := ae_eq_of_translate_ae_eq_self hSm (by rwa [volume_steinerSymmetrization e he hA])
    (by rwa [volume_steinerSymmetrization e he hA]) hshift
  have hc0 : c = 0 := (smul_eq_zero.1 hv0).elim (fun h ↦ by linarith) fun he0 ↦ by
    simp [he0] at he
  simpa [hc0] using hc.symm

/-- **General-dimension equality characterization in the Riesz rearrangement inequality**:
for null-measurable sets `A, B ⊆ E` of positive finite Lebesgue measure in a nontrivial
finite-dimensional real inner product space `E`, and a radial strictly antitone kernel
`g x = φ ‖x‖` (`StrictAntiOn φ (Ici 0)`) with finite rearranged integral,
$$\int_A \int_B g(x - y)\,dy\,dx = \int_{A^*} \int_{B^*} g(x - y)\,dy\,dx$$
holds if and only if `A` and `B` agree almost everywhere with translates
`(· + c) '' symmetrizedBall volume A` and `(· + c) '' symmetrizedBall volume B` sharing a
**common** center `c : E`. -/
theorem lintegral_indicator_riesz_eq_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] {A B : Set E} (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) (hA0 : 0 < volume A) (hAfin : volume A ≠ ∞)
    (hB0 : 0 < volume B) (hBfin : volume B ≠ ∞) {φ : ℝ → ℝ≥0∞}
    (hφ : StrictAntiOn φ (Ici 0)) {g : E → ℝ≥0∞} (hg : ∀ x : E, g x = φ ‖x‖)
    (hfin : ∫⁻ x in symmetrizedBall volume A, ∫⁻ y in symmetrizedBall volume B,
      g (x - y) < ⊤) :
    (∫⁻ x in A, ∫⁻ y in B, g (x - y) =
      ∫⁻ x in symmetrizedBall volume A, ∫⁻ y in symmetrizedBall volume B, g (x - y)) ↔
    ∃ c : E,
      A =ᵐ[volume] (fun x ↦ x + c) '' symmetrizedBall volume A ∧
      B =ᵐ[volume] (fun x ↦ x + c) '' symmetrizedBall volume B := by
  refine ⟨fun heq ↦ ?_,
    fun ⟨_, hAc, hBc⟩ ↦ setLIntegral_setLIntegral_radial_eq_of_ae_eq_translate hAc hBc⟩
  obtain ⟨c₀, hA'_neg, hB'_neg⟩ := exists_neg_preimage_ae_eq_translate_pair fun e he ↦
    exists_smul_shift_ae_eq_steinerSymmetrization hA hB hA0 hAfin hB0 hBfin hφ hg hfin heq e he
  let A' : Set E := (fun x ↦ x + (-c₀)) '' A; let B' : Set E := (fun x ↦ x + (-c₀)) '' B
  have hA'm := nullMeasurableSet_image_add hA (-c₀)
  have hB'm := nullMeasurableSet_image_add hB (-c₀)
  have hA'vol : volume A' = volume A := volume_image_add hA (-c₀)
  have hB'vol : volume B' = volume B := volume_image_add hB (-c₀)
  have hsA' : symmetrizedBall volume A' = symmetrizedBall volume A := by
    simp only [symmetrizedBall_def, hA'vol]
  have hsB' : symmetrizedBall volume B' = symmetrizedBall volume B := by
    simp only [symmetrizedBall_def, hB'vol]
  have hdir' : ∀ (e : E) (he : ‖e‖ = 1), steinerSymmetrization e he A' =ᵐ[volume] A' ∧
      steinerSymmetrization e he B' =ᵐ[volume] B' := fun e he ↦ by
    obtain ⟨c', hAc', hBc'⟩ := exists_smul_shift_ae_eq_steinerSymmetrization hA'm hB'm
      (hA'vol ▸ hA0) (hA'vol ▸ hAfin) (hB'vol ▸ hB0) (hB'vol ▸ hBfin) hφ hg
      (by rwa [hsA', hsB'])
      (by rw [setLIntegral_setLIntegral_image_add hA hB g (-c₀), hsA', hsB', heq]) e he
    exact ⟨steinerSymmetrization_ae_eq_of_neg_preimage_ae_eq hA'm (hA'vol ▸ hA0)
        (hA'vol ▸ hAfin) hA'_neg e he hAc',
      steinerSymmetrization_ae_eq_of_neg_preimage_ae_eq hB'm (hB'vol ▸ hB0)
        (hB'vol ▸ hBfin) hB'_neg e he hBc'⟩
  obtain ⟨rA, _, hrA⟩ := exists_ae_eq_ball_of_forall_steinerSymmetrization_ae_eq hA'm
    (hA'vol ▸ hAfin) (fun e he ↦ (hdir' e he).1)
  obtain ⟨rB, _, hrB⟩ := exists_ae_eq_ball_of_forall_steinerSymmetrization_ae_eq hB'm
    (hB'vol ▸ hBfin) (fun e he ↦ (hdir' e he).2)
  have htr : ∀ {X Y : Set E},
      ((fun x ↦ x + (-c₀)) '' X) =ᵐ[volume] Y → X =ᵐ[volume] (fun x ↦ x + c₀) '' Y :=
    fun {X Y} hXY ↦ by
      rw [preimage_add_neg_image_add] at hXY
      have h2 := (measurePreserving_add_right (volume : Measure E) (-c₀)).quasiMeasurePreserving
        |>.preimage_ae_eq hXY
      rwa [show (fun x ↦ x + (-c₀)) ⁻¹' ((fun x ↦ x + (- -c₀)) ⁻¹' X) = X by
        ext; simp, ← preimage_add_neg_image_add] at h2
  exact ⟨c₀, htr ((symmetrizedBall_eq_ball_of_measure_ball_eq volume
      ((measure_congr hrA).symm.trans hA'vol)).symm ▸ hrA),
    htr ((symmetrizedBall_eq_ball_of_measure_ball_eq volume
      ((measure_congr hrB).symm.trans hB'vol)).symm ▸ hrB)⟩

/-- **Centered-ball formulation of equality in the Riesz rearrangement inequality**: when
`volume (Metric.ball 0 rA) = volume A` and `volume (Metric.ball 0 rB) = volume B`, equality with
a radial strictly antitone kernel holds if and only if `A =ᵐ Metric.ball c rA` and
`B =ᵐ Metric.ball c rB` for a **common** center `c : E`. -/
theorem lintegral_indicator_riesz_ball_eq_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] {A B : Set E} (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) (hA0 : 0 < volume A) (hAfin : volume A ≠ ∞)
    (hB0 : 0 < volume B) (hBfin : volume B ≠ ∞) {rA rB : ℝ}
    (hrA : volume (ball (0 : E) rA) = volume A) (hrB : volume (ball (0 : E) rB) = volume B)
    {φ : ℝ → ℝ≥0∞} (hφ : StrictAntiOn φ (Ici 0)) {g : E → ℝ≥0∞}
    (hg : ∀ x : E, g x = φ ‖x‖)
    (hfin : ∫⁻ x in ball (0 : E) rA, ∫⁻ y in ball (0 : E) rB, g (x - y) < ⊤) :
    (∫⁻ x in A, ∫⁻ y in B, g (x - y) =
      ∫⁻ x in ball (0 : E) rA, ∫⁻ y in ball (0 : E) rB, g (x - y)) ↔
    ∃ c : E, A =ᵐ[volume] ball c rA ∧ B =ᵐ[volume] ball c rB := by
  rw [← symmetrizedBall_eq_ball_of_measure_ball_eq volume hrA,
    ← symmetrizedBall_eq_ball_of_measure_ball_eq volume hrB] at hfin ⊢
  refine (lintegral_indicator_riesz_eq_iff hA hB hA0 hAfin hB0 hBfin hφ hg hfin).trans ?_
  simp only [image_add_symmetrizedBall_eq_ball volume hrA,
    image_add_symmetrizedBall_eq_ball volume hrB]

end GeneralDim

/-! ### Bochner (`ℝ`-Valued) Equality Characterization -/

section Bochner

private lemma measurable_real_radial_of_antitoneOn {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Ici 0))
    {g : E → ℝ} (hg : ∀ x, g x = φ ‖x‖) : Measurable g := by
  have hanti : Antitone fun r : ℝ ↦ φ (max r 0) := fun _ _ hr ↦
    hφ (le_max_right _ _) (le_max_right _ _) (max_le_max hr le_rfl)
  rw [show g = fun x : E ↦ φ (max ‖x‖ 0) from
    funext fun x ↦ by rw [hg x, max_eq_left (norm_nonneg x)]]
  exact hanti.measurable.comp measurable_norm

private lemma integrableOn_sub_iff_lintegral_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {X Y : Set E} {g : E → ℝ} (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) :
    IntegrableOn (fun p : E × E ↦ g (p.1 - p.2)) (X ×ˢ Y) (volume.prod volume) ↔
      (∫⁻ x in X, ∫⁻ y in Y, ENNReal.ofReal (g (x - y))) < ∞ := by
  have hm := hg_m.comp (measurable_fst.sub measurable_snd)
  have hlint : (∫⁻ p : E × E, ENNReal.ofReal (g (p.1 - p.2))
        ∂((volume.restrict X).prod (volume.restrict Y))) =
      ∫⁻ x in X, ∫⁻ y in Y, ENNReal.ofReal (g (x - y)) :=
    lintegral_prod _ (ENNReal.measurable_ofReal.comp hm).aemeasurable
  rw [IntegrableOn, ← Measure.prod_restrict]
  refine ⟨fun h ↦ hlint ▸ (hasFiniteIntegral_iff_ofReal (.of_forall fun p : E × E ↦
    hg_nn (p.1 - p.2))).mp h.hasFiniteIntegral, fun h ↦ ⟨hm.aestronglyMeasurable, ?_⟩⟩
  rwa [hasFiniteIntegral_iff_ofReal (.of_forall fun p : E × E ↦ hg_nn (p.1 - p.2)), hlint]

private lemma integral_sub_eq_toReal_lintegral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {X Y : Set E} {g : E → ℝ} (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hint : IntegrableOn (fun p : E × E ↦ g (p.1 - p.2)) (X ×ˢ Y) (volume.prod volume)) :
    (∫ x in X, ∫ y in Y, g (x - y)) =
      (∫⁻ x in X, ∫⁻ y in Y, ENNReal.ofReal (g (x - y))).toReal := by
  have hint' : Integrable (fun p : E × E ↦ g (p.1 - p.2))
      ((volume.restrict X).prod (volume.restrict Y)) := by
    simpa only [IntegrableOn, ← Measure.prod_restrict] using hint
  rw [← integral_prod _ hint',
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun p : E × E ↦ hg_nn (p.1 - p.2))
      (hg_m.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable,
    lintegral_prod (fun p : E × E ↦ ENNReal.ofReal (g (p.1 - p.2)))
      (ENNReal.measurable_ofReal.comp (hg_m.comp (measurable_fst.sub measurable_snd))).aemeasurable]

/-- **Bochner (`ℝ`-valued) equality characterization in the Riesz rearrangement inequality**:
for null-measurable sets `A, B ⊆ E` of positive finite Lebesgue measure in a nontrivial
finite-dimensional real inner product space `E`, and a nonnegative radial strictly antitone
kernel `g x = φ ‖x‖` (`StrictAntiOn φ (Ici 0)`) integrable on `A* ×ˢ B*`,
$$\int_A \int_B g(x - y)\,dy\,dx = \int_{A^*} \int_{B^*} g(x - y)\,dy\,dx$$
holds if and only if `A` and `B` agree almost everywhere with translates
`(· + c) '' symmetrizedBall volume A` and `(· + c) '' symmetrizedBall volume B` sharing a
**common** center `c : E`. -/
theorem integral_indicator_riesz_eq_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] {A B : Set E} (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) (hA0 : 0 < volume A) (hAfin : volume A ≠ ∞)
    (hB0 : 0 < volume B) (hBfin : volume B ≠ ∞) {φ : ℝ → ℝ}
    (hφ : StrictAntiOn φ (Ici 0)) (hφ_nn : ∀ r ∈ Ici (0 : ℝ), 0 ≤ φ r)
    {g : E → ℝ} (hg : ∀ x : E, g x = φ ‖x‖)
    (hint_rearr : IntegrableOn (fun p : E × E ↦ g (p.1 - p.2))
      (symmetrizedBall volume A ×ˢ symmetrizedBall volume B) (volume.prod volume)) :
    (∫ x in A, ∫ y in B, g (x - y)) =
      (∫ x in symmetrizedBall volume A, ∫ y in symmetrizedBall volume B, g (x - y)) ↔
    ∃ c : E,
      A =ᵐ[volume] (fun x ↦ x + c) '' symmetrizedBall volume A ∧
      B =ᵐ[volume] (fun x ↦ x + c) '' symmetrizedBall volume B := by
  have hg_nn : ∀ x : E, 0 ≤ g x := fun x ↦ by rw [hg]; exact hφ_nn ‖x‖ (norm_nonneg x)
  have hg_m := measurable_real_radial_of_antitoneOn hφ.antitoneOn hg
  let φ' : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (φ r)
  let g' : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)
  have hφ' : StrictAntiOn φ' (Ici 0) := fun _ hr₁ r₂ hr₂ hlt ↦
    (ENNReal.ofReal_lt_ofReal_iff ((hφ_nn r₂ hr₂).trans_lt (hφ hr₁ hr₂ hlt))).2
      (hφ hr₁ hr₂ hlt)
  have hg' : ∀ x : E, g' x = φ' ‖x‖ := fun x ↦ by simp only [g', φ', hg]
  have hfin' : (∫⁻ x in symmetrizedBall volume A,
      ∫⁻ y in symmetrizedBall volume B, g' (x - y)) < ∞ :=
    (integrableOn_sub_iff_lintegral_lt_top hg_m hg_nn).1 hint_rearr
  have hfin_AB := (setLIntegral_setLIntegral_radial_le hA hB hφ'.antitoneOn hg').trans_lt hfin'
  rw [integral_sub_eq_toReal_lintegral hg_m hg_nn
      ((integrableOn_sub_iff_lintegral_lt_top hg_m hg_nn).2 hfin_AB),
    integral_sub_eq_toReal_lintegral hg_m hg_nn hint_rearr,
    ENNReal.toReal_eq_toReal_iff' hfin_AB.ne hfin'.ne]
  exact lintegral_indicator_riesz_eq_iff hA hB hA0 hAfin hB0 hBfin hφ' hg' hfin'

/-- **Integrable-kernel specialization of Bochner equality in the Riesz inequality**: when
`g : E → ℝ` is nonnegative, radial, strictly antitone, and `Integrable g volume`, the
product integrability on `A* ×ˢ B*` holds automatically for finite-measure `A, B`. -/
theorem integral_indicator_riesz_eq_iff_of_integrable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] {A B : Set E} (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) (hA0 : 0 < volume A) (hAfin : volume A ≠ ∞)
    (hB0 : 0 < volume B) (hBfin : volume B ≠ ∞) {φ : ℝ → ℝ}
    (hφ : StrictAntiOn φ (Ici 0)) (hφ_nn : ∀ r ∈ Ici (0 : ℝ), 0 ≤ φ r)
    {g : E → ℝ} (hg : ∀ x : E, g x = φ ‖x‖) (hg_int : Integrable g volume) :
    (∫ x in A, ∫ y in B, g (x - y)) =
      (∫ x in symmetrizedBall volume A, ∫ y in symmetrizedBall volume B, g (x - y)) ↔
    ∃ c : E,
      A =ᵐ[volume] (fun x ↦ x + c) '' symmetrizedBall volume A ∧
      B =ᵐ[volume] (fun x ↦ x + c) '' symmetrizedBall volume B := by
  have hg_nn : ∀ x : E, 0 ≤ g x := fun x ↦ by rw [hg]; exact hφ_nn ‖x‖ (norm_nonneg x)
  have hle : (∫⁻ x in symmetrizedBall volume A, ∫⁻ y in symmetrizedBall volume B,
        ENNReal.ofReal (g (x - y))) ≤ volume A * ∫⁻ z : E, ENNReal.ofReal (g z) :=
    (lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _).trans_eq (by
      simp_rw [lintegral_sub_left_eq_self (fun z ↦ ENNReal.ofReal (g z)),
        setLIntegral_const, mul_comm, measure_symmetrizedBall])
  exact integral_indicator_riesz_eq_iff hA hB hA0 hAfin hB0 hBfin hφ hφ_nn hg
    ((integrableOn_sub_iff_lintegral_lt_top (measurable_real_radial_of_antitoneOn hφ.antitoneOn hg)
      hg_nn).2 (hle.trans_lt (ENNReal.mul_lt_top hAfin.lt_top
      ((hasFiniteIntegral_iff_ofReal (.of_forall hg_nn)).mp hg_int.hasFiniteIntegral))))

end Bochner

/-! ### Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def strictKernelFin2 : ℝ → ℝ≥0∞ :=
  fun r ↦ ENNReal.ofReal ((1 + r ^ 2)⁻¹)

private lemma strictAntiOn_strictKernelFin2 : StrictAntiOn strictKernelFin2 (Ici 0) :=
  fun _ hr₁ _ hr₂ hlt ↦ (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 (by positivity))).2
    (inv_strictAnti₀ (by positivity) (by nlinarith [mem_Ici.1 hr₁, mem_Ici.1 hr₂]))

private lemma lintegral_ball_strictKernelFin2_lt_top :
    ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, strictKernelFin2 ‖x - y‖ < ⊤ := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  exact ((setLIntegral_mono' measurableSet_ball fun x _ ↦ setLIntegral_mono' measurableSet_ball
      fun y _ ↦ ENNReal.ofReal_le_one.2
        (inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x - y‖]))).trans_eq
    (by simp : (∫⁻ _ in B, ∫⁻ _ in B, (1 : ℝ≥0∞)) = volume B * volume B)).trans_lt
    (ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top)

private lemma ball_one_eq_of_ae_eq (u v : EuclideanSpace ℝ (Fin 2))
    (huv : ball u 1 =ᵐ[volume] ball v 1) : u = v := by
  by_contra huv_ne
  have hpos : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv_ne)
  let δ := min (1 / 2) (‖u - v‖ / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos hpos)
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  let p : EuclideanSpace ℝ (Fin 2) := u + ((1 - δ / 2) / ‖u - v‖) • (u - v)
  refine ((isOpen_ball.sdiff isClosed_closedBall).measure_pos volume ⟨p, ?_, ?_⟩).ne'
    (le_antisymm ((measure_mono (sdiff_subset_sdiff_right
      ball_subset_closedBall)).trans_eq (ae_subset.1 huv.subset)) zero_le)
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (div_nonneg (by linarith) hpos.le), div_mul_cancel₀ _ hpos.ne']; linarith
  · rw [mem_closedBall, dist_eq_norm, show p - v = (1 + (1 - δ / 2) / ‖u - v‖) • (u - v) by
        dsimp only [p]; module, norm_smul, Real.norm_of_nonneg (add_nonneg zero_le_one
        (div_nonneg (by linarith) hpos.le)), add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    linarith [min_le_right (1 / 2) (‖u - v‖ / 2)]

private lemma shifted_balls_no_common_center {c : EuclideanSpace ℝ (Fin 2)} (hc : ‖c‖ = 1) :
    ¬ ∃ c₀ : EuclideanSpace ℝ (Fin 2),
      ball c 1 =ᵐ[volume] (fun x ↦ x + c₀) '' symmetrizedBall volume (ball c 1) ∧
      ball 0 1 =ᵐ[volume] (fun x ↦ x + c₀) ''
        symmetrizedBall volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rintro ⟨c₀, hAc₀, hBc₀⟩
  rw [symmetrizedBall_eq_ball_of_measure_ball_eq volume
      (Measure.addHaar_ball_center volume c 1).symm, image_add_ball_zero] at hAc₀
  rw [symmetrizedBall_eq_ball_of_measure_ball_eq volume rfl, image_add_ball_zero] at hBc₀
  rw [ball_one_eq_of_ae_eq c c₀ hAc₀, ← ball_one_eq_of_ae_eq 0 c₀ hBc₀, norm_zero] at hc
  norm_num at hc

/-- **Non-vacuity equality witness on `EuclideanSpace ℝ (Fin 2)`**: concentric unit balls
`A = B = ball 0 1` with the strictly radially decreasing kernel
`g x = ENNReal.ofReal ((1 + ‖x‖²)⁻¹)` achieve positive finite equality. -/
theorem exists_lintegral_indicator_riesz_fin2_eq_witness :
    ∃ (A B : Set (EuclideanSpace ℝ (Fin 2))) (φ : ℝ → ℝ≥0∞)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞),
      NullMeasurableSet A volume ∧ NullMeasurableSet B volume ∧
      0 < volume A ∧ volume A ≠ ∞ ∧ 0 < volume B ∧ volume B ≠ ∞ ∧
      StrictAntiOn φ (Ici 0) ∧ (∀ x, g x = φ ‖x‖) ∧
      0 < (∫⁻ x in A, ∫⁻ y in B, g (x - y)) ∧
      (∫⁻ x in symmetrizedBall volume A,
        ∫⁻ y in symmetrizedBall volume B, g (x - y) < ⊤) ∧
      (∫⁻ x in A, ∫⁻ y in B, g (x - y)) =
        ∫⁻ x in symmetrizedBall volume A, ∫⁻ y in symmetrizedBall volume B, g (x - y) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  have hBs : symmetrizedBall volume B = B := symmetrizedBall_eq_ball_of_measure_ball_eq volume rfl
  exact ⟨B, B, strictKernelFin2, fun x ↦ strictKernelFin2 ‖x‖,
    measurableSet_ball.nullMeasurableSet, measurableSet_ball.nullMeasurableSet,
    measure_ball_pos volume 0 one_pos, measure_ball_lt_top.ne, measure_ball_pos volume 0 one_pos,
    measure_ball_lt_top.ne, strictAntiOn_strictKernelFin2, fun _ ↦ rfl, lt_of_lt_of_le
      (ENNReal.mul_pos (ENNReal.mul_pos (measure_ball_pos volume 0 one_pos).ne'
        (measure_ball_pos volume 0 one_pos).ne').ne' (by norm_num [strictKernelFin2]))
      ((show volume B * volume B * strictKernelFin2 2 =
          ∫⁻ x in B, ∫⁻ y in B, strictKernelFin2 2 by simp; ring).trans_le
        (setLIntegral_mono' measurableSet_ball fun x hx ↦
          setLIntegral_mono' measurableSet_ball fun y hy ↦ by
            rw [mem_ball_zero_iff] at hx hy; exact strictAntiOn_strictKernelFin2.antitoneOn
              (norm_nonneg _) (by norm_num) ((norm_sub_le x y).trans (by linarith)))),
    by simpa [hBs] using lintegral_ball_strictKernelFin2_lt_top, by rw [hBs]⟩

/-- **Strict-inequality witness on `EuclideanSpace ℝ (Fin 2)`**: for a shifted unit ball
`A = ball c 1` (`‖c‖ = 1`) and `B = ball 0 1` with the strictly radially decreasing kernel
`g x = ENNReal.ofReal ((1 + ‖x‖²)⁻¹)`, `A` and `B` are balls of different centers, so strict
inequality `<` holds. -/
theorem exists_lintegral_indicator_riesz_fin2_strict_shifted :
    ∃ (A B : Set (EuclideanSpace ℝ (Fin 2))) (φ : ℝ → ℝ≥0∞)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞),
      NullMeasurableSet A volume ∧ NullMeasurableSet B volume ∧
      0 < volume A ∧ volume A ≠ ∞ ∧ 0 < volume B ∧ volume B ≠ ∞ ∧
      StrictAntiOn φ (Ici 0) ∧ (∀ x, g x = φ ‖x‖) ∧
      (∫⁻ x in A, ∫⁻ y in B, g (x - y)) <
        ∫⁻ x in symmetrizedBall volume A, ∫⁻ y in symmetrizedBall volume B, g (x - y) := by
  obtain ⟨c, hc⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) zero_le_one
  have hAs : symmetrizedBall volume (ball c 1) = ball 0 1 :=
    symmetrizedBall_eq_ball_of_measure_ball_eq volume (Measure.addHaar_ball_center volume c 1).symm
  have hBs : symmetrizedBall volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = ball 0 1 :=
    symmetrizedBall_eq_ball_of_measure_ball_eq volume rfl
  refine ⟨ball c 1, ball 0 1, strictKernelFin2, fun x ↦ strictKernelFin2 ‖x‖,
    measurableSet_ball.nullMeasurableSet, measurableSet_ball.nullMeasurableSet,
    measure_ball_pos volume c one_pos, measure_ball_lt_top.ne, measure_ball_pos volume 0 one_pos,
    measure_ball_lt_top.ne, strictAntiOn_strictKernelFin2, fun _ ↦ rfl, lt_of_le_of_ne
      (setLIntegral_setLIntegral_radial_le measurableSet_ball.nullMeasurableSet
        measurableSet_ball.nullMeasurableSet strictAntiOn_strictKernelFin2.antitoneOn
        fun _ ↦ rfl) fun heq ↦ shifted_balls_no_common_center hc
      ((lintegral_indicator_riesz_eq_iff measurableSet_ball.nullMeasurableSet
        measurableSet_ball.nullMeasurableSet (measure_ball_pos volume c one_pos)
        measure_ball_lt_top.ne (measure_ball_pos volume 0 one_pos) measure_ball_lt_top.ne
        strictAntiOn_strictKernelFin2 (fun _ ↦ rfl)
        (by rw [hAs, hBs]; exact lintegral_ball_strictKernelFin2_lt_top)).1 heq)⟩

/-- **Sharpness witness on `EuclideanSpace ℝ (Fin 2)` (necessity of strict radial decrease)**:
if `φ` is only radially nonincreasing (`AntitoneOn φ (Ici 0)`) and flat on `[0, 5]`, then
shifted balls `A = ball c 1` (`‖c‖ = 1`) and `B = ball 0 1` still attain finite equality
without sharing a common center. -/
theorem exists_lintegral_indicator_riesz_fin2_flat_kernel_counterexample :
    ∃ (A B : Set (EuclideanSpace ℝ (Fin 2))) (φ : ℝ → ℝ≥0∞)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞),
      NullMeasurableSet A volume ∧ NullMeasurableSet B volume ∧
      0 < volume A ∧ volume A ≠ ∞ ∧ 0 < volume B ∧ volume B ≠ ∞ ∧
      AntitoneOn φ (Ici 0) ∧ (∀ x, g x = φ ‖x‖) ∧
      (∫⁻ x in symmetrizedBall volume A,
        ∫⁻ y in symmetrizedBall volume B, g (x - y) < ⊤) ∧
      (∫⁻ x in A, ∫⁻ y in B, g (x - y)) =
        ∫⁻ x in symmetrizedBall volume A, ∫⁻ y in symmetrizedBall volume B, g (x - y) ∧
      ¬ ∃ c₀ : EuclideanSpace ℝ (Fin 2),
        A =ᵐ[volume] (fun x ↦ x + c₀) '' symmetrizedBall volume A ∧
        B =ᵐ[volume] (fun x ↦ x + c₀) '' symmetrizedBall volume B := by
  obtain ⟨c, hc⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) zero_le_one
  let B : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  let φ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal ((1 + max (r - 5) 0 ^ 2)⁻¹)
  have hAs : symmetrizedBall volume (ball c 1) = B :=
    symmetrizedBall_eq_ball_of_measure_ball_eq volume (Measure.addHaar_ball_center volume c 1).symm
  have hBs : symmetrizedBall volume B = B := symmetrizedBall_eq_ball_of_measure_ball_eq volume rfl
  have hflat : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ 1 →
      (∫⁻ x in ball u 1, ∫⁻ y in B, φ ‖x - y‖) = volume B * volume B := fun u hu ↦
    (show (∫⁻ x in ball u 1, ∫⁻ y in B, φ ‖x - y‖) =
        ∫⁻ _ in ball u 1, ∫⁻ _ in B, (1 : ℝ≥0∞) from
      setLIntegral_congr_fun measurableSet_ball fun x hx ↦
        setLIntegral_congr_fun measurableSet_ball fun y hy ↦ by
          rw [mem_ball, dist_eq_norm] at hx; rw [mem_ball_zero_iff] at hy
          have hn : ‖x - y‖ ≤ 5 := (norm_add_le (x - u) (u - y)).trans_eq'
            (congrArg norm (by abel)) |>.trans (by linarith [norm_sub_le u y])
          simp [φ, show max (‖x - y‖ - 5) 0 = 0 from max_eq_right (sub_nonpos.2 hn)]).trans
      (by simp [B, Measure.addHaar_ball_center volume u 1])
  have hI_BB : (∫⁻ x in symmetrizedBall volume (ball c 1),
      ∫⁻ y in symmetrizedBall volume B, φ ‖x - y‖) = volume B * volume B := by
    rw [hAs, hBs]; exact hflat 0 (by simp)
  exact ⟨ball c 1, B, φ, fun x ↦ φ ‖x‖,
    measurableSet_ball.nullMeasurableSet, measurableSet_ball.nullMeasurableSet,
    measure_ball_pos volume c one_pos, measure_ball_lt_top.ne, measure_ball_pos volume 0 one_pos,
    measure_ball_lt_top.ne, fun r₁ _ r₂ _ hle ↦ ENNReal.ofReal_le_ofReal
      (inv_anti₀ (by positivity) (by
        have hm := max_le_max (sub_le_sub_right hle 5) (le_refl (0 : ℝ))
        nlinarith [le_max_right (r₁ - 5) 0, le_max_right (r₂ - 5) 0])),
    fun _ ↦ rfl, hI_BB ▸ ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top,
    (hflat c hc.le).trans hI_BB.symm, shifted_balls_no_common_center hc⟩

end Witnesses

end MeasureTheory
