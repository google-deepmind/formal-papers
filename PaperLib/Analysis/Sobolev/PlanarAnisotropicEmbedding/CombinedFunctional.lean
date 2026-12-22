module

public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.LpEmbedding
public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.Scaling
public import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
public import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
public import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
public import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Spatial Translations and Combined-Power Energy Functional for KP-II

Spatial translation covariance, weak vanishing under escaping shifts, and $C^1$ Fr\'echet
differentiability and anisotropic scaling of the combined-power KP-II energy functional on
`PlanarKPEnergy` (cf. Willem, *Minimax Theorems*, Chapter 7).

## Main declarations

* `PlanarKP.translate_add`, `PlanarKP.translate_sub`, `PlanarKP.translate_neg_translate`,
  `PlanarKP.translate_translate_neg`, `PlanarKP.inner_translate_left`,
  `PlanarKP.inner_val_translate_translate`, `PlanarKP.inner_val_translate_left`,
  `PlanarKP.norm_val_translate`, `PlanarKP.homoInner_translate`,
  `PlanarKP.homoInner_translate_left`, `PlanarKP.homoNormSq_translate`,
  `PlanarKP.integral_comp_translate_val`, `PlanarKP.integral_abs_rpow_translate`,
  `PlanarKP.continuous_translate_left`, `PlanarKP.tendsto_toWeakSpace_translate_zero`:
  spatial translation invariance and weak vanishing under escaping shifts.
* `PlanarKP.kpCombinedNonlin`, `PlanarKP.kpCombinedPotential`, `PlanarKP.kpCombinedFunctional`,
  `PlanarKP.kpCombinedFunctional_translate`, `PlanarKP.hasDerivAt_kpCombinedPotential`,
  `PlanarKP.hasFDerivAt_kpCombinedFunctional`, `PlanarKP.fderiv_kpCombinedFunctional_apply`,
  `PlanarKP.contDiff_kpCombinedFunctional`, `PlanarKP.hasDerivAt_kpCombinedFunctional_kpScale`,
  `PlanarKP.deriv_kpCombinedFunctional_kpScale`: combined-power KP-II energy functional, $C^1$
  regularity for `2 < q ≤ p < 6`, and anisotropic scaling derivative.

## References

* Claudianor O. Alves, Rui Ding, Chao Ji, *Existence and multiplicity of normalized solutions
  for the generalized Kadomtsev-Petviashvili equation in $\mathbb{R}^2$*, arXiv:2506.04967
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PlanarKP

open Filter MeasureTheory Metric Set TauCeti TauCeti.PlanarKPEnergy Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-! ### Section 1: Spatial Translation Properties and Weak Vanishing -/

section TranslationAPI

/-- Group composition law for spatial translation:
`translate (z₁ + z₂) u = translate z₁ (translate z₂ u)`. -/
theorem translate_add (z₁ z₂ : E₂) (u : PlanarKPEnergy) :
    translate (z₁ + z₂) u = translate z₁ (translate z₂ u) := by
  refine ext_val (Lp.ext ?_)
  filter_upwards [translate_val_ae (z₁ + z₂) u, translate_val_ae z₁ (translate z₂ u),
    (measurePreserving_sub_right (volume : Measure E₂) z₁).quasiMeasurePreserving.ae_eq_comp
      (translate_val_ae z₂ u)] with w h1 h2 h3
  simp only [Function.comp_apply] at h3; rw [h1, h2, h3, sub_add_eq_sub_sub]

/-- Subtraction composition law for spatial translation:
`translate (z₁ - z₂) u = translate z₁ (translate (-z₂) u)`. -/
theorem translate_sub (z₁ z₂ : E₂) (u : PlanarKPEnergy) :
    translate (z₁ - z₂) u = translate z₁ (translate (-z₂) u) := by
  rw [sub_eq_add_neg, translate_add]

/-- Negation cancellation for spatial translation: `translate (-z) (translate z u) = u`. -/
theorem translate_neg_translate (z : E₂) (u : PlanarKPEnergy) :
    translate (-z) (translate z u) = u := by
  rw [← translate_add, neg_add_cancel, translate_zero]

/-- Cancellation of `translate z (translate (-z) u) = u`. -/
theorem translate_translate_neg (z : E₂) (u : PlanarKPEnergy) :
    translate z (translate (-z) u) = u := by
  rw [← translate_add, add_neg_cancel, translate_zero]

attribute [local simp] translate_neg_translate translate_translate_neg

/-- Adjoint identity for spatial translation in the `PlanarKPEnergy` inner product:
`⟪translate z u, v⟫_ℝ = ⟪u, translate (-z) v⟫_ℝ`. -/
theorem inner_translate_left (z : E₂) (u v : PlanarKPEnergy) :
    ⟪translate z u, v⟫_ℝ = ⟪u, translate (-z) v⟫_ℝ := by
  rw [← inner_translate_translate (-z) (translate z u) v, translate_neg_translate]

private lemma inner_lp_comp_sub_right {f g f' g' : Lp ℝ 2 (volume : Measure E₂)} (z : E₂)
    (hf : (f' : E₂ → ℝ) =ᵐ[volume] fun w ↦ f (w - z))
    (hg : (g' : E₂ → ℝ) =ᵐ[volume] fun w ↦ g (w - z)) : ⟪f', g'⟫_ℝ = ⟪f, g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have hae : (fun w ↦ ⟪f' w, g' w⟫_ℝ) =ᵐ[volume] fun w ↦ ⟪f (w - z), g (w - z)⟫_ℝ :=
    hf.mp (hg.mono fun w hgw hfw ↦ by dsimp only; rw [hfw, hgw])
  rw [integral_congr_ae hae]
  exact (measurePreserving_sub_right (volume : Measure E₂) z).integral_comp'
    (f := MeasurableEquiv.subRight z) (fun w ↦ ⟪f w, g w⟫_ℝ)

/-- Spatial translation preserves the `L²` inner product of `val` components. -/
theorem inner_val_translate_translate (z : E₂) (u v : PlanarKPEnergy) :
    ⟪(translate z u).val, (translate z v).val⟫_ℝ = ⟪u.val, v.val⟫_ℝ :=
  inner_lp_comp_sub_right z (translate_val_ae z u) (translate_val_ae z v)

/-- Adjoint identity for `val` inner products under spatial translation. -/
theorem inner_val_translate_left (z : E₂) (u v : PlanarKPEnergy) :
    ⟪(translate z u).val, v.val⟫_ℝ = ⟪u.val, (translate (-z) v).val⟫_ℝ := by
  rw [← inner_val_translate_translate (-z) (translate z u) v, translate_neg_translate]

/-- Spatial translation preserves the `L²` norm of the `val` component. -/
theorem norm_val_translate (z : E₂) (u : PlanarKPEnergy) : ‖(translate z u).val‖ = ‖u.val‖ := by
  refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (norm_nonneg _)
  all_goals
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_val_translate_translate]

/-- Spatial translation preserves the homogeneous bilinear form `homoInner`. -/
theorem homoInner_translate (z : E₂) (u v : PlanarKPEnergy) :
    homoInner (translate z u) (translate z v) = homoInner u v := by
  rw [homoInner_def, homoInner_def,
    inner_lp_comp_sub_right z (translate_dx_ae z u) (translate_dx_ae z v),
    inner_lp_comp_sub_right z (translate_antiderivDy_ae z u) (translate_antiderivDy_ae z v)]

/-- Adjoint identity for `homoInner` under spatial translation. -/
theorem homoInner_translate_left (z : E₂) (u v : PlanarKPEnergy) :
    homoInner (translate z u) v = homoInner u (translate (-z) v) := by
  rw [← homoInner_translate (-z) (translate z u) v, translate_neg_translate]

/-- Spatial translation preserves the homogeneous seminorm squared `homoNormSq`. -/
theorem homoNormSq_translate (z : E₂) (u : PlanarKPEnergy) :
    homoNormSq (translate z u) = homoNormSq u := by
  rw [← homoInner_self, homoInner_translate, homoInner_self]

/-- Spatial translation preserves `∫ w, F (u.val w)` for any `F : ℝ → ℝ`. -/
theorem integral_comp_translate_val (F : ℝ → ℝ) (z : E₂) (u : PlanarKPEnergy) :
    ∫ w : E₂, F ((translate z u).val w) = ∫ w : E₂, F (u.val w) := by
  have hae : (fun w : E₂ ↦ F ((translate z u).val w)) =ᵐ[volume] fun w ↦ F (u.val (w - z)) :=
    (translate_val_ae z u).mono fun w hw ↦ by dsimp only; rw [hw]
  rw [integral_congr_ae hae]
  exact (measurePreserving_sub_right (volume : Measure E₂) z).integral_comp'
    (f := MeasurableEquiv.subRight z) (fun w ↦ F (u.val w))

/-- Spatial translation preserves `∫ w, |u.val w| ^ q` for every exponent `q : ℝ`. -/
theorem integral_abs_rpow_translate (q : ℝ) (z : E₂) (u : PlanarKPEnergy) :
    ∫ w : E₂, |(translate z u).val w| ^ q = ∫ w : E₂, |u.val w| ^ q :=
  integral_comp_translate_val (fun t ↦ |t| ^ q) z u

private lemma lp_translate_eq {f ft : Lp ℝ 2 (volume : Measure E₂)} {z : E₂}
    (hft : (ft : E₂ → ℝ) =ᵐ[volume] fun w ↦ f (w - z)) :
    ft = Measure.translateLp (volume : Measure E₂) 2 (-z) f := by
  refine Lp.ext ?_
  filter_upwards [hft, Measure.coeFn_translateLp (mu := (volume : Measure E₂)) (-z) f] with w h1 h2
  simpa [Function.comp_apply, sub_eq_add_neg] using h1.trans h2.symm

/-- Continuity of `z ↦ translate z u` for every fixed `u : PlanarKPEnergy`. -/
theorem continuous_translate_left (u : PlanarKPEnergy) :
    Continuous (fun z : E₂ ↦ translate z u) := by
  have hc : ∀ (f : Lp ℝ 2 (volume : Measure E₂)) (F : E₂ → Lp ℝ 2 (volume : Measure E₂)),
      (∀ z : E₂, (F z : E₂ → ℝ) =ᵐ[volume] fun w ↦ f (w - z)) → Continuous F :=
    fun f F hF ↦ (show F = fun z ↦ Measure.translateLp (volume : Measure E₂) 2 (-z) f from
      funext fun z ↦ lp_translate_eq (hF z)) ▸
      (Measure.continuous_translateLp (by norm_num) f).comp continuous_neg
  have hval := hc u.val (fun z ↦ (translate z u).val) (fun z ↦ translate_val_ae z u)
  have hdx := hc u.dx (fun z ↦ (translate z u).dx) (fun z ↦ translate_dx_ae z u)
  have hdy := hc u.antiderivDy (fun z ↦ (translate z u).antiderivDy)
    (fun z ↦ translate_antiderivDy_ae z u)
  rw [continuous_iff_continuousAt]; intro z₀; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsum : ContinuousAt (fun z : E₂ ↦ ‖(translate z u).val - (translate z₀ u).val‖ ^ 2 +
      ‖(translate z u).dx - (translate z₀ u).dx‖ ^ 2 +
      ‖(translate z u).antiderivDy - (translate z₀ u).antiderivDy‖ ^ 2) z₀ :=
    ((((hval.sub continuous_const).norm.pow 2).add
      ((hdx.sub continuous_const).norm.pow 2)).add
      ((hdy.sub continuous_const).norm.pow 2)).continuousAt
  have h0 : Tendsto (fun z : E₂ ↦ ‖translate z u - translate z₀ u‖ ^ 2) (𝓝 z₀) (𝓝 0) := by
    have ht := hsum.tendsto
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at ht
    exact ht.congr fun z ↦ by
      rw [norm_sq_eq (translate z u - translate z₀ u), val_sub, dx_sub, antiderivDy_sub]
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp h0

private lemma inner_lp_compact_translate_eq_zero {f g : Lp ℝ 2 (volume : Measure E₂)}
    {F G : E₂ → ℝ} (hF : (f : E₂ → ℝ) =ᵐ[volume] F) (hG : (g : E₂ → ℝ) =ᵐ[volume] G)
    {R₁ R₂ : ℝ} (hR₁ : ∀ w : E₂, R₁ < ‖w‖ → F w = 0)
    (hR₂ : ∀ w : E₂, R₂ < ‖w‖ → G w = 0) {z : E₂} (hz : R₁ + R₂ < ‖z‖)
    {gt : Lp ℝ 2 (volume : Measure E₂)} (hgt : (gt : E₂ → ℝ) =ᵐ[volume] fun w ↦ g (w - z)) :
    ⟪f, gt⟫_ℝ = 0 := by
  rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
  have hGa : (fun w ↦ g (w - z)) =ᵐ[volume] fun w ↦ G (w - z) :=
    (measurePreserving_sub_right (volume : Measure E₂) z).quasiMeasurePreserving.ae_eq_comp hG
  filter_upwards [hF, hgt, hGa] with w hw1 hw2 hw3
  rw [hw1, hw2, hw3, Pi.zero_apply]
  by_cases hw1s : R₁ < ‖w‖
  · rw [hR₁ w hw1s, inner_zero_left]
  · push Not at hw1s
    have htri : ‖z‖ ≤ ‖w‖ + ‖w - z‖ := by simpa [norm_sub_rev] using norm_add_le w (z - w)
    rw [hR₂ (w - z) (by linarith), inner_zero_right]

private lemma fderiv_eq_zero_of_out_ball {g : E₂ → ℝ} {R : ℝ}
    (hR : tsupport g ⊆ closedBall (0 : E₂) R) {w : E₂} (hw : R < ‖w‖) :
    ∀ᶠ y in 𝓝 w, fderiv ℝ g y = 0 := by
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
    (show w ∈ (closedBall (0 : E₂) R)ᶜ by simpa [mem_closedBall_zero_iff] using hw)] with y hy
  have hy_sub : ∀ᶠ x in 𝓝 y, g x = 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with x hx
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hR hm)
  simpa using Filter.EventuallyEq.fderiv_eq hy_sub

/-- Weak vanishing under escaping shifts: whenever `‖z n‖ → ∞`, `translate (z n) v ⇀ 0`
weakly in `PlanarKPEnergy` for every `v : PlanarKPEnergy`. -/
theorem tendsto_toWeakSpace_translate_zero {z : ℕ → E₂}
    (hz : Tendsto (fun n ↦ ‖z n‖) atTop atTop) (v : PlanarKPEnergy) :
    Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (translate (z n) v)) atTop
      (𝓝 (toWeakSpace ℝ PlanarKPEnergy 0)) := by
  refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ ?_
  set u := (InnerProductSpace.toDual ℝ PlanarKPEnergy).symm f
  have hf_eq : ∀ w : PlanarKPEnergy, f w = ⟪u, w⟫_ℝ := fun w ↦ by
    have h := DFunLike.congr_fun ((InnerProductSpace.toDual ℝ PlanarKPEnergy).apply_symm_apply f) w
    rw [InnerProductSpace.toDual_apply_apply] at h; exact h.symm
  simp_rw [hf_eq, inner_zero_right]; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨g₁, hg₁, hc₁, hu_lt⟩ :=
    exists_ofCompactSupport_norm_sub_lt u (by positivity : 0 < ε / (2 * (‖v‖ + 1)))
  let u₀ := ofCompactSupport hg₁ hc₁
  obtain ⟨g₂, hg₂, hc₂, hv_lt⟩ :=
    exists_ofCompactSupport_norm_sub_lt v (by positivity : 0 < ε / (2 * (‖u₀‖ + 1)))
  let v₀ := ofCompactSupport hg₂ hc₂
  obtain ⟨R₁, hR₁⟩ := hc₁.isCompact.isBounded.subset_closedBall (0 : E₂)
  obtain ⟨R₂, hR₂⟩ := hc₂.isCompact.isBounded.subset_closedBall (0 : E₂)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hz (R₁ + R₂ + 1))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hzn : R₁ + R₂ < ‖z n‖ := by linarith [hN n hn]
  have hvan : ∀ {g : E₂ → ℝ} {R : ℝ}, tsupport g ⊆ closedBall (0 : E₂) R →
      (∀ w : E₂, R < ‖w‖ → fderiv ℝ g w e₀ = 0) ∧
      (∀ w : E₂, R < ‖w‖ → fderiv ℝ (fun y ↦ fderiv ℝ g y e₀) w e₀ = 0) ∧
      (∀ w : E₂, R < ‖w‖ → fderiv ℝ g w e₁ = 0) := fun {g R} hR ↦
    ⟨fun w hw ↦ by simp [(fderiv_eq_zero_of_out_ball hR hw).self_of_nhds],
     fun w hw ↦ by
       have hfd : (fun y ↦ fderiv ℝ g y e₀) =ᶠ[𝓝 w] 0 :=
         (fderiv_eq_zero_of_out_ball hR hw).mono fun y hy ↦ by simp [hy]
       simp [hfd.fderiv_eq],
     fun w hw ↦ by simp [(fderiv_eq_zero_of_out_ball hR hw).self_of_nhds]⟩
  have horth : ⟪u₀, translate (z n) v₀⟫_ℝ = 0 := by
    rw [inner_def]; obtain ⟨hv1, hdx1, hdy1⟩ := hvan hR₁; obtain ⟨hv2, hdx2, hdy2⟩ := hvan hR₂
    rw [inner_lp_compact_translate_eq_zero (ofCompactSupport_val_ae hg₁ hc₁)
        (ofCompactSupport_val_ae hg₂ hc₂) hv1 hv2 hzn (translate_val_ae (z n) v₀),
      inner_lp_compact_translate_eq_zero (ofCompactSupport_dx_ae hg₁ hc₁)
        (ofCompactSupport_dx_ae hg₂ hc₂) hdx1 hdx2 hzn (translate_dx_ae (z n) v₀),
      inner_lp_compact_translate_eq_zero (ofCompactSupport_antiderivDy_ae hg₁ hc₁)
        (ofCompactSupport_antiderivDy_ae hg₂ hc₂) hdy1 hdy2 hzn (translate_antiderivDy_ae (z n) v₀)]
    ring
  have hsplit : ⟪u, translate (z n) v⟫_ℝ =
      ⟪u - u₀, translate (z n) v⟫_ℝ + ⟪u₀, translate (z n) (v - v₀)⟫_ℝ := by
    rw [inner_sub_left, map_sub, inner_sub_right, horth]; ring
  rw [Real.dist_eq, sub_zero, hsplit]
  have h1 : |⟪u - u₀, translate (z n) v⟫_ℝ| ≤ ‖u - u₀‖ * ‖v‖ := by
    simpa [norm_translate] using abs_real_inner_le_norm (u - u₀) (translate (z n) v)
  have h2 : |⟪u₀, translate (z n) (v - v₀)⟫_ℝ| ≤ ‖u₀‖ * ‖v - v₀‖ :=
    (abs_real_inner_le_norm u₀ (translate (z n) (v - v₀))).trans_eq (by rw [norm_translate])
  have hb1 : ‖u - u₀‖ * ‖v‖ < ε / 2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_right hu_lt (by positivity)).trans_eq (by field_simp))
  have hb2 : ‖u₀‖ * ‖v - v₀‖ < ε / 2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hv_lt (by positivity)).trans_eq (by field_simp))
  exact (abs_add_le _ _).trans_lt (by linarith)

end TranslationAPI

/-! ### Section 2: Combined-Power KP-II Functional, $C^1$ Derivative, and Scaling Formula -/

section CombinedFunctional

/-- Combined-power KP-II nonlinearity `c₁ |t| ^ (q - 2) t + c₂ |t| ^ (p - 2) t`. -/
def kpCombinedNonlin (c₁ c₂ q p : ℝ) (t : ℝ) : ℝ :=
  c₁ * |t| ^ (q - 2) * t + c₂ * |t| ^ (p - 2) * t

/-- Definitional unfolding lemma for `kpCombinedNonlin`. -/
theorem kpCombinedNonlin_def (c₁ c₂ q p t : ℝ) :
    kpCombinedNonlin c₁ c₂ q p t = c₁ * |t| ^ (q - 2) * t + c₂ * |t| ^ (p - 2) * t := by rfl

/-- `kpCombinedNonlin` vanishes at `0`. -/
@[simp] theorem kpCombinedNonlin_zero (c₁ c₂ q p : ℝ) :
    kpCombinedNonlin c₁ c₂ q p 0 = 0 := by simp [kpCombinedNonlin_def]

/-- Combined-power KP-II potential `(c₁ / q) |t| ^ q + (c₂ / p) |t| ^ p`. -/
def kpCombinedPotential (c₁ c₂ q p : ℝ) (t : ℝ) : ℝ :=
  (c₁ / q) * |t| ^ q + (c₂ / p) * |t| ^ p

/-- Definitional unfolding lemma for `kpCombinedPotential`. -/
theorem kpCombinedPotential_def (c₁ c₂ q p t : ℝ) :
    kpCombinedPotential c₁ c₂ q p t = (c₁ / q) * |t| ^ q + (c₂ / p) * |t| ^ p := by rfl

/-- `kpCombinedPotential` vanishes at `0` when `q ≠ 0` and `p ≠ 0`. -/
@[simp] theorem kpCombinedPotential_zero (c₁ c₂ : ℝ) {q p : ℝ} (hq : q ≠ 0) (hp : p ≠ 0) :
    kpCombinedPotential c₁ c₂ q p 0 = 0 := by
  simp [kpCombinedPotential_def, Real.zero_rpow hq, Real.zero_rpow hp]

/-- Combined-power KP-II energy functional
`J(u) = (1 / 2) homoNormSq u - ∫ z, kpCombinedPotential c₁ c₂ q p (u.val z)`. -/
def kpCombinedFunctional (c₁ c₂ q p : ℝ) (u : PlanarKPEnergy) : ℝ :=
  (1 / 2 : ℝ) * homoNormSq u - ∫ z : E₂, kpCombinedPotential c₁ c₂ q p (u.val z)

/-- Definitional unfolding lemma for `kpCombinedFunctional`. -/
theorem kpCombinedFunctional_def (c₁ c₂ q p : ℝ) (u : PlanarKPEnergy) :
    kpCombinedFunctional c₁ c₂ q p u =
      (1 / 2 : ℝ) * homoNormSq u - ∫ z : E₂, kpCombinedPotential c₁ c₂ q p (u.val z) := by rfl

/-- `kpCombinedFunctional` vanishes at `0`. -/
@[simp] theorem kpCombinedFunctional_zero (c₁ c₂ q p : ℝ) :
    kpCombinedFunctional c₁ c₂ q p 0 = 0 := by
  rw [kpCombinedFunctional_def, homoNormSq_zero, mul_zero, zero_sub]
  refine neg_eq_zero.mpr (integral_eq_zero_of_ae ?_)
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E₂)] with z hz
  rw [val_zero, hz, Pi.zero_apply]
  by_cases hq : q = 0 <;> by_cases hp : p = 0 <;> simp [kpCombinedPotential_def, hq, hp]

/-- Translation invariance of `kpCombinedFunctional`. -/
theorem kpCombinedFunctional_translate (c₁ c₂ q p : ℝ) (z : E₂) (u : PlanarKPEnergy) :
    kpCombinedFunctional c₁ c₂ q p (translate z u) = kpCombinedFunctional c₁ c₂ q p u := by
  rw [kpCombinedFunctional_def, kpCombinedFunctional_def, homoNormSq_translate,
    integral_comp_translate_val (kpCombinedPotential c₁ c₂ q p) z u]

private lemma abs_rpow_sub_two_mul {r : ℝ} (hr : r ≠ 1) (t : ℝ) :
    |(|t| ^ (r - 2) * t)| = |t| ^ (r - 1) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow (sub_ne_zero.mpr hr)]
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_add_one (abs_pos.mpr ht).ne']; congr 1; ring

private lemma abs_rpow_sub_two_mul_le (r t : ℝ) : |(|t| ^ (r - 2) * t)| ≤ |t| ^ (r - 1) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [abs_zero, mul_zero]; positivity
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_add_one (abs_pos.mpr ht).ne']; exact le_of_eq (by congr 1; ring)

private lemma signedRpow_self_mul {r : ℝ} (hr : 2 < r) (t : ℝ) :
    |t| ^ (r - 2) * t * t = |t| ^ r := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow (by linarith : r ≠ 0)]
  · rw [mul_assoc, ← sq, ← sq_abs, ← Real.rpow_natCast |t| 2, ← Real.rpow_add (abs_pos.mpr ht)]
    congr 1; push_cast; ring

/-- Growth bound for `kpCombinedNonlin`. -/
theorem kpCombinedNonlin_abs_le (c₁ c₂ q p t : ℝ) :
    |kpCombinedNonlin c₁ c₂ q p t| ≤ max |c₁| |c₂| * (|t| ^ (q - 1) + |t| ^ (p - 1)) := by
  rw [kpCombinedNonlin_def]
  calc |c₁ * |t| ^ (q - 2) * t + c₂ * |t| ^ (p - 2) * t|
      ≤ |c₁| * |(|t| ^ (q - 2) * t)| + |c₂| * |(|t| ^ (p - 2) * t)| := by
        simpa [mul_assoc, abs_mul] using
          abs_add_le (c₁ * (|t| ^ (q - 2) * t)) (c₂ * (|t| ^ (p - 2) * t))
    _ ≤ |c₁| * |t| ^ (q - 1) + |c₂| * |t| ^ (p - 1) := by
        gcongr; exacts [abs_rpow_sub_two_mul_le q t, abs_rpow_sub_two_mul_le p t]
    _ ≤ max |c₁| |c₂| * (|t| ^ (q - 1) + |t| ^ (p - 1)) := by
        rw [mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) _))

/-- Growth bound for `kpCombinedNonlin` with nonnegative coefficients `0 ≤ c₁`, `0 ≤ c₂`. -/
theorem kpCombinedNonlin_abs_le_nonneg {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (q p t : ℝ) :
    |kpCombinedNonlin c₁ c₂ q p t| ≤ c₁ * |t| ^ (q - 1) + c₂ * |t| ^ (p - 1) := by
  rw [kpCombinedNonlin_def]
  calc |c₁ * |t| ^ (q - 2) * t + c₂ * |t| ^ (p - 2) * t|
      ≤ c₁ * |(|t| ^ (q - 2) * t)| + c₂ * |(|t| ^ (p - 2) * t)| := by
        simpa [mul_assoc, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂] using
          abs_add_le (c₁ * (|t| ^ (q - 2) * t)) (c₂ * (|t| ^ (p - 2) * t))
    _ ≤ c₁ * |t| ^ (q - 1) + c₂ * |t| ^ (p - 1) := by
        gcongr; exacts [abs_rpow_sub_two_mul_le q t, abs_rpow_sub_two_mul_le p t]

private lemma hasDerivAt_inv_mul_abs_rpow {r : ℝ} (hr : 1 < r) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 / r) * |x| ^ r) (|t| ^ (r - 2) * t) t := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hrp := (Real.hasDerivAt_rpow_const (p := r) (Or.inl (neg_pos.mpr ht).ne')).comp t
      (hasDerivAt_id t).neg
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 / r) * (-x) ^ r) (|t| ^ (r - 2) * t) t := by
      refine (hrp.const_mul (1 / r)).congr_deriv ?_
      have hpow : |t| ^ (r - 1) = |t| ^ (r - 2) * |t| := by
        rw [← Real.rpow_add_one (abs_pos.mpr ht.ne).ne']; congr 1; ring
      rw [← abs_of_neg ht, hpow,
        show (1 / r) * (r * (|t| ^ (r - 2) * |t|) * -1) = |t| ^ (r - 2) * -|t| by
          field_simp [hr0], abs_of_neg ht, neg_neg]
    exact h1.congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds ht) fun x hx ↦ by dsimp only; rw [abs_of_neg hx])
  · simp only [abs_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun x : ℝ ↦ (1 / r) * |x| ^ (r - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 (r - 1) (Or.inr (by linarith))).tendsto.comp
        (by simpa [abs_zero] using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto)
      rw [Real.zero_rpow (by linarith)] at hc
      simpa using (tendsto_const_nhds (x := 1 / r)).mul (hc.mono_left nhdsWithin_le_nhds)
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [zero_add, sub_zero, smul_eq_mul, abs_zero,
      Real.zero_rpow (zero_lt_one.trans hr).ne', mul_zero, Real.norm_eq_abs, one_div]
    rw [abs_mul, abs_mul, abs_inv, abs_inv, abs_of_pos (zero_lt_one.trans hr),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_comm |x|⁻¹, mul_assoc,
      ← Real.rpow_neg_one |x|, ← Real.rpow_add (abs_pos.mpr hx), sub_eq_add_neg, add_comm r (-1)]
  · refine (((Real.hasDerivAt_rpow_const (p := r)
      (Or.inl ht.ne')).const_mul (1 / r)).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds ht) fun x hx ↦ by dsimp only; rw [abs_of_pos hx])
    have hpow : t ^ (r - 1) = t ^ (r - 2) * t := by
      rw [← Real.rpow_add_one ht.ne']; congr 1; ring
    rw [abs_of_pos ht, hpow]; field_simp [hr0]

/-- `kpCombinedPotential` has derivative `kpCombinedNonlin` everywhere when `1 < q` and `1 < p`. -/
theorem hasDerivAt_kpCombinedPotential {c₁ c₂ q p : ℝ} (hq : 1 < q) (hp : 1 < p) (t : ℝ) :
    HasDerivAt (kpCombinedPotential c₁ c₂ q p) (kpCombinedNonlin c₁ c₂ q p t) t := by
  refine (((hasDerivAt_inv_mul_abs_rpow hq t).const_mul c₁).add
    ((hasDerivAt_inv_mul_abs_rpow hp t).const_mul c₂)).congr_of_eventuallyEq
    (.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · dsimp only [Pi.add_apply]; rw [kpCombinedPotential_def]; ring
  · simp only [kpCombinedNonlin_def]; ring

private lemma continuous_rpow_sub_two_mul {r : ℝ} (hr : 1 < r) :
    Continuous (fun t : ℝ ↦ |t| ^ (r - 2) * t) := by
  rw [continuous_iff_continuousAt]; intro t
  rcases le_or_gt 2 r with hr2 | hr2
  · exact ((continuous_abs.rpow_const (fun _ ↦ Or.inr (sub_nonneg.mpr hr2))).mul
      continuous_id).continuousAt
  · by_cases ht0 : t = 0
    · subst ht0
      change Tendsto (fun x : ℝ ↦ |x| ^ (r - 2) * x) (𝓝 0) (𝓝 (|0| ^ (r - 2) * 0))
      rw [mul_zero, tendsto_zero_iff_norm_tendsto_zero]
      have hc := (Real.continuousAt_rpow_const 0 (r - 1) (Or.inr (by linarith))).tendsto.comp
        (by simpa [abs_zero] using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto)
      rw [Real.zero_rpow (by linarith : r - 1 ≠ 0)] at hc
      exact hc.congr fun x ↦ by
        rw [Function.comp_apply, Real.norm_eq_abs, abs_rpow_sub_two_mul hr.ne']
    · exact (continuous_abs.continuousAt.rpow_const (Or.inl (abs_pos.mpr ht0).ne')).mul
        continuousAt_id

/-- Continuity of `kpCombinedNonlin c₁ c₂ q p` for `1 < q` and `1 < p`. -/
theorem continuous_kpCombinedNonlin {c₁ c₂ q p : ℝ} (hq : 1 < q) (hp : 1 < p) :
    Continuous (kpCombinedNonlin c₁ c₂ q p) := by
  rw [show kpCombinedNonlin c₁ c₂ q p =
      fun t ↦ c₁ * (|t| ^ (q - 2) * t) + c₂ * (|t| ^ (p - 2) * t) from
    funext fun t ↦ by simp only [kpCombinedNonlin_def, mul_assoc]]
  exact (continuous_const.mul (continuous_rpow_sub_two_mul hq)).add
    (continuous_const.mul (continuous_rpow_sub_two_mul hp))

private lemma hasDerivAt_rpow_sub_two_mul {r : ℝ} (hr : 2 < r) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ (r - 2) * x) ((r - 1) * |t| ^ (r - 2)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hrp : HasDerivAt (fun x : ℝ ↦ (-x) ^ (r - 1))
        (((r - 1) * (-t) ^ ((r - 1) - 1)) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl (neg_pos.mpr ht).ne')).comp t
        (hasDerivAt_id t).neg
    refine (hrp.neg.congr_deriv (by rw [← abs_of_neg ht]; ring_nf)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds ht) fun x hx ↦ ?_)
    dsimp only; have hmx : x = -(-x) := (neg_neg x).symm
    rw [abs_of_neg hx]; nth_rw 2 [hmx]
    rw [mul_neg, ← Real.rpow_add_one (neg_pos.mpr hx).ne']; simp only [Pi.neg_apply]; ring_nf
  · simp only [abs_zero, Real.zero_rpow (by linarith : r - 2 ≠ 0), mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hc := (Real.continuousAt_rpow_const 0 (r - 2) (Or.inr (by linarith))).tendsto.comp
      (by simpa [abs_zero] using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto)
    rw [Real.zero_rpow (by linarith)] at hc
    refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Function.comp_apply, zero_add, smul_eq_mul, abs_zero, mul_zero, sub_zero,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_comm |x|⁻¹, mul_assoc,
      mul_inv_cancel₀ (abs_pos.mpr hx).ne', mul_one]
  · refine ((Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := r - 1)).congr_deriv
      (by rw [abs_of_pos ht]; ring_nf)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds ht) fun x hx ↦ by
        dsimp only; rw [abs_of_pos hx, ← Real.rpow_add_one hx.ne']; ring_nf)

private lemma abs_signed_rpow_sub_le {r : ℝ} (hr : 2 < r) (a b : ℝ) :
    |(|a| ^ (r - 2) * a - |b| ^ (r - 2) * b)| ≤ (r - 1) * (|a| + |b|) ^ (r - 2) * |a - b| := by
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ ↦ |x| ^ (r - 2) * x) (f' := fun x : ℝ ↦ (r - 1) * |x| ^ (r - 2))
    (s := Icc (min a b) (max a b)) (C := (r - 1) * (|a| + |b|) ^ (r - 2))
    (fun x _ ↦ (hasDerivAt_rpow_sub_two_mul hr x).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))]
      have hxmax : |x| ≤ |a| + |b| := (abs_le.mpr ⟨(le_min
        (neg_le.mp (le_max_of_le_left (neg_le_abs a)))
        (neg_le.mp (le_max_of_le_right (neg_le_abs b)))).trans hx.1,
        hx.2.trans (max_le (le_max_of_le_left (le_abs_self a))
          (le_max_of_le_right (le_abs_self b)))⟩).trans
        (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hxmax (by linarith))
        (by linarith))
    (convex_Icc _ _) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  simpa only [Real.norm_eq_abs, mul_assoc] using hm

private lemma abs_potential_taylor_sub_le {r : ℝ} (hr : 2 < r) (a h : ℝ) :
    |(1 / r) * |a + h| ^ r - (1 / r) * |a| ^ r - (|a| ^ (r - 2) * a) * h| ≤
      (r - 1) * (2 * (|a| + |h|)) ^ (r - 2) * |h| ^ 2 := by
  let φ : ℝ → ℝ := fun x ↦ (1 / r) * |x| ^ r - (|a| ^ (r - 2) * a) * x
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun x ↦ |x| ^ (r - 2) * x - |a| ^ (r - 2) * a)
    (s := Icc (min a (a + h)) (max a (a + h)))
    (C := (r - 1) * (2 * (|a| + |h|)) ^ (r - 2) * |h|)
    (fun x _ ↦ (((hasDerivAt_inv_mul_abs_rpow (by linarith) x).sub
      ((hasDerivAt_id x).const_mul (|a| ^ (r - 2) * a))).congr_deriv (by ring)).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [Real.norm_eq_abs]
      have hxa : |x - a| ≤ |h| := by
        rcases le_or_gt 0 h with hh | hh
        · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hx
          rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg hh]; linarith [hx.2]
        · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hx
          rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_neg hh]; linarith [hx.1]
      have hx_le : |x| + |a| ≤ 2 * (|a| + |h|) := by
        have htri : |x| ≤ |a| + |x - a| := by simpa [add_sub_cancel] using abs_add_le a (x - a)
        linarith [abs_nonneg a, abs_nonneg h]
      calc |(|x| ^ (r - 2) * x - |a| ^ (r - 2) * a)|
          ≤ (r - 1) * (|x| + |a|) ^ (r - 2) * |x - a| := abs_signed_rpow_sub_le hr x a
        _ ≤ (r - 1) * (2 * (|a| + |h|)) ^ (r - 2) * |h| :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
              (add_nonneg (abs_nonneg _) (abs_nonneg _)) hx_le (by linarith)) (by linarith))
              hxa (abs_nonneg _) (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)))
    (convex_Icc _ _) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  rw [Real.norm_eq_abs, show φ (a + h) - φ a =
      (1 / r) * |a + h| ^ r - (1 / r) * |a| ^ r - (|a| ^ (r - 2) * a) * h from by dsimp [φ]; ring,
    Real.norm_eq_abs, show a + h - a = h by ring] at hm
  simpa only [mul_assoc, sq] using hm

private lemma memLp_rpow_const_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r s : ℝ} (hs : 0 < s) (hr : 0 < r) {g : α → ℝ} (hg : MemLp g (ENNReal.ofReal r) μ) :
    MemLp (fun x ↦ |g x| ^ s) (ENNReal.ofReal (r / s)) μ := by
  have hexp : 0 < r / s := div_pos hr hs
  refine (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_ne_zero_iff.2 hexp)
    ENNReal.ofReal_ne_top ((continuous_id.rpow_const fun _ ↦
      Or.inr hs.le).comp_aestronglyMeasurable hg.abs.aestronglyMeasurable)).2 ?_
  have heq : (fun x ↦ ‖id (|g| x) ^ s‖ₑ ^ (r / s)) = fun x ↦ ‖g x‖ₑ ^ r := funext fun x ↦ by
    change ‖|g x| ^ s‖ₑ ^ (r / s) = _
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le, ← ENNReal.rpow_mul,
      mul_div_cancel₀ _ hs.ne', ← Real.eNorm_eq_ofReal_abs]
  rw [ENNReal.toReal_ofReal hexp.le, heq]
  simpa [ENNReal.toReal_ofReal hr.le] using
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_ne_zero_iff.2 hr)
      ENNReal.ofReal_ne_top hg.eLpNorm_lt_top

private lemma integral_rpow_add_sub_two_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : ℝ} (hr : 2 < r) {a b c d : α → ℝ} (ha : MemLp a (ENNReal.ofReal r) μ)
    (hb : MemLp b (ENNReal.ofReal r) μ) (hc : MemLp c (ENNReal.ofReal r) μ)
    (hd : MemLp d (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ (|a x| + |b x|) ^ (r - 2) * (|c x| * |d x|)) μ ∧
      ∫ x, (|a x| + |b x|) ^ (r - 2) * (|c x| * |d x|) ∂μ ≤
        (∫ x, (|a x| + |b x|) ^ r ∂μ) ^ ((r - 2) / r) *
          (∫ x, |c x| ^ r ∂μ) ^ (1 / r) * (∫ x, |d x| ^ r ∂μ) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r - 2 := by linarith
  have hq_pos : 0 < r / 2 := by linarith
  have hdiv2 : r / (r / 2) = 2 := by field_simp [hr0.ne']
  have hpq1 : (r / (r - 2)).HolderConjugate (r / 2) := by
    rw [Real.holderConjugate_iff]
    exact ⟨by rw [lt_div_iff₀ hr2]; linarith, by field_simp [hr0.ne', hr2.ne']; ring⟩
  have hmem_ab : MemLp (fun x ↦ (|a x| + |b x|) ^ (r - 2)) (ENNReal.ofReal (r / (r - 2))) μ :=
    (memLp_rpow_const_of_memLp hr2 hr0 (ha.abs.add hb.abs)).ae_eq (.of_forall fun x ↦ by
      dsimp only; rw [Pi.add_apply, Pi.abs_apply, Pi.abs_apply,
        abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))])
  have hmc_r2 : MemLp (fun x ↦ |c x| ^ (r / 2)) 2 μ := by
    simpa [hdiv2, ENNReal.ofReal_ofNat] using memLp_rpow_const_of_memLp hq_pos hr0 hc
  have hmd_r2 : MemLp (fun x ↦ |d x| ^ (r / 2)) 2 μ := by
    simpa [hdiv2, ENNReal.ofReal_ofNat] using memLp_rpow_const_of_memLp hq_pos hr0 hd
  have hcd_mem : MemLp (fun x ↦ |c x| * |d x|) (ENNReal.ofReal (r / 2)) μ := by
    refine (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_ne_zero_iff.2 hq_pos)
      ENNReal.ofReal_ne_top (hc.abs.aestronglyMeasurable.mul hd.abs.aestronglyMeasurable)).2 ?_
    simp only [Pi.mul_apply, Pi.abs_apply, ENNReal.toReal_ofReal hq_pos.le]
    rw [show (fun x ↦ ‖|c x| * |d x|‖ₑ ^ (r / 2)) = fun x ↦ ‖|c x| ^ (r / 2) * |d x| ^ (r / 2)‖ₑ
      from funext fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
          abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg (abs_nonneg _) _)),
          ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hq_pos.le]]
    exact (hmc_r2.integrable_mul hmd_r2).hasFiniteIntegral
  have : ENNReal.HolderTriple (ENNReal.ofReal (r / (r - 2))) (ENNReal.ofReal (r / 2)) 1 := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (div_pos hr0 hr2), ← ENNReal.ofReal_inv_of_pos hq_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity), inv_one,
      show (r / (r - 2))⁻¹ + (r / 2)⁻¹ = 1 by field_simp [hr0.ne']; ring, ENNReal.ofReal_one]⟩
  have hint_prod := memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hmem_ab hcd_mem)
  have hholder1 := integral_mul_le_Lp_mul_Lq_of_nonneg hpq1
    (.of_forall fun _ ↦ Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _)
    (.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) hmem_ab hcd_mem
  have hholder2 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (by simpa [ENNReal.ofReal_ofNat] using hmc_r2)
    (by simpa [ENNReal.ofReal_ofNat] using hmd_r2)
  rw [show (fun x ↦ ((|a x| + |b x|) ^ (r - 2)) ^ (r / (r - 2))) = fun x ↦ (|a x| + |b x|) ^ r
    from funext fun x ↦ by
      rw [← Real.rpow_mul (add_nonneg (abs_nonneg _) (abs_nonneg _)), mul_div_cancel₀ _ hr2.ne'],
    show (fun x ↦ (|c x| * |d x|) ^ (r / 2)) = fun x ↦ |c x| ^ (r / 2) * |d x| ^ (r / 2)
    from funext fun x ↦ Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at hholder1
  rw [show (fun x ↦ (|c x| ^ (r / 2)) ^ (2 : ℝ)) = fun x ↦ |c x| ^ r from funext fun x ↦ by
      rw [← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ two_ne_zero],
    show (fun x ↦ (|d x| ^ (r / 2)) ^ (2 : ℝ)) = fun x ↦ |d x| ^ r from funext fun x ↦ by
      rw [← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ two_ne_zero]] at hholder2
  have hpow_r2 := Real.rpow_le_rpow (integral_nonneg fun x ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    hholder2 (by positivity : 0 ≤ 1 / (r / 2))
  rw [Real.mul_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    show (1 / (2 : ℝ)) * (1 / (r / 2)) = 1 / r by field_simp [hr0.ne']] at hpow_r2
  rw [show 1 / (r / (r - 2)) = (r - 2) / r by rw [one_div, inv_div],
    one_div (r / 2), inv_div] at hholder1
  refine ⟨hint_prod, hholder1.trans ?_⟩
  calc (∫ x, (|a x| + |b x|) ^ r ∂μ) ^ ((r - 2) / r) *
        (∫ x, |c x| ^ (r / 2) * |d x| ^ (r / 2) ∂μ) ^ (2 / r)
      ≤ (∫ x, (|a x| + |b x|) ^ r ∂μ) ^ ((r - 2) / r) *
          ((∫ x, |c x| ^ r ∂μ) ^ (1 / r) * (∫ x, |d x| ^ r ∂μ) ^ (1 / r)) := by
        gcongr; simpa [one_div, inv_div] using hpow_r2
    _ = _ := by ring

end CombinedFunctional
end PlanarKP

namespace MeasureTheory
open scoped ENNReal

/-- Integrability and Hölder pairing estimate for `|f x| ^ (r - 2) * f x * g x` on `L^r(μ)`. -/
theorem integrable_signed_rpow_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {r : ℝ}
    (hr : 2 < r) {f g : α → ℝ} (hf : MemLp f (ENNReal.ofReal r) μ)
    (hg : MemLp g (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ |f x| ^ (r - 2) * f x * g x) μ ∧
      |∫ x, |f x| ^ (r - 2) * f x * g x ∂μ| ≤
        (∫ x, |f x| ^ r ∂μ) ^ ((r - 1) / r) * (∫ x, |g x| ^ r ∂μ) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hint_prod, hbd⟩ := PlanarKP.integral_rpow_add_sub_two_mul_le hr hf
    (MemLp.zero : MemLp (0 : α → ℝ) (ENNReal.ofReal r) μ) hf hg
  simp only [Pi.zero_apply, abs_zero, add_zero] at hint_prod hbd
  have heq : (fun x ↦ |(|f x| ^ (r - 2) * f x * g x)|) =
      fun x ↦ |f x| ^ (r - 2) * (|f x| * |g x|) := funext fun x ↦ by
    rw [abs_mul, PlanarKP.abs_rpow_sub_two_mul (by linarith)]
    rcases eq_or_lt_of_le (abs_nonneg (f x)) with h0 | hpos
    · simp [← h0, Real.zero_rpow (by linarith : r - 1 ≠ 0)]
    · rw [← mul_assoc, ← Real.rpow_add_one hpos.ne', show r - 2 + 1 = r - 1 by ring]
  have hint : Integrable (fun x ↦ |f x| ^ (r - 2) * f x * g x) μ :=
    hint_prod.mono' (((PlanarKP.continuous_rpow_sub_two_mul
      (by linarith)).comp_aestronglyMeasurable
      hf.aestronglyMeasurable).mul hg.aestronglyMeasurable) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (congrFun heq x).le)
  refine ⟨hint, abs_integral_le_integral_abs.trans (by
    rw [heq]; refine hbd.trans_eq ?_
    rw [← Real.rpow_add' (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (by rw [← add_div]; exact (div_pos (by linarith) hr0).ne')]; congr 1; ring_nf)⟩

/-- Difference estimate for signed-power integrals `|f₁| ^ (r - 2) * f₁ - |f₂| ^ (r - 2) * f₂`
paired against `g ∈ L^r(μ)`. -/
theorem integral_signed_rpow_diff_le_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : ℝ} (hr : 2 < r) {f₁ f₂ g : α → ℝ} (hf₁ : MemLp f₁ (ENNReal.ofReal r) μ)
    (hf₂ : MemLp f₂ (ENNReal.ofReal r) μ) (hg : MemLp g (ENNReal.ofReal r) μ) :
    |(∫ x, |f₁ x| ^ (r - 2) * f₁ x * g x ∂μ) - (∫ x, |f₂ x| ^ (r - 2) * f₂ x * g x ∂μ)| ≤
      (r - 1) * (∫ x, (|f₁ x| + |f₂ x|) ^ r ∂μ) ^ ((r - 2) / r) *
        (∫ x, |f₁ x - f₂ x| ^ r ∂μ) ^ (1 / r) * (∫ x, |g x| ^ r ∂μ) ^ (1 / r) := by
  have hint1 := (integrable_signed_rpow_mul hr hf₁ hg).1
  have hint2 := (integrable_signed_rpow_mul hr hf₂ hg).1
  obtain ⟨hint_prod, hbd⟩ := PlanarKP.integral_rpow_add_sub_two_mul_le hr
    hf₁ hf₂ (hf₁.sub hf₂) hg
  simp only [Pi.sub_apply] at hint_prod hbd; rw [← integral_sub hint1 hint2]
  calc |∫ x, (|f₁ x| ^ (r - 2) * f₁ x * g x - |f₂ x| ^ (r - 2) * f₂ x * g x) ∂μ|
      ≤ ∫ x, |(|f₁ x| ^ (r - 2) * f₁ x * g x - |f₂ x| ^ (r - 2) * f₂ x * g x)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (r - 1) * ((|f₁ x| + |f₂ x|) ^ (r - 2) * (|f₁ x - f₂ x| * |g x|)) ∂μ := by
        refine integral_mono (hint1.sub hint2).abs (hint_prod.const_mul (r - 1)) fun x ↦ ?_
        dsimp only; rw [← sub_mul, abs_mul]
        calc |(|f₁ x| ^ (r - 2) * f₁ x - |f₂ x| ^ (r - 2) * f₂ x)| * |g x|
            ≤ ((r - 1) * (|f₁ x| + |f₂ x|) ^ (r - 2) * |f₁ x - f₂ x|) * |g x| :=
              mul_le_mul_of_nonneg_right
                (PlanarKP.abs_signed_rpow_sub_le hr _ _) (abs_nonneg _)
          _ = (r - 1) * ((|f₁ x| + |f₂ x|) ^ (r - 2) * (|f₁ x - f₂ x| * |g x|)) := by ring
    _ = (r - 1) * ∫ x, (|f₁ x| + |f₂ x|) ^ (r - 2) * (|f₁ x - f₂ x| * |g x|) ∂μ :=
        integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbd (by linarith)).trans_eq (by ring)

end MeasureTheory

namespace PlanarKP
open Filter MeasureTheory Metric Set TauCeti TauCeti.PlanarKPEnergy Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
section CombinedFunctional

/-- `L^r` norm embedding constant `(∫ |v.val| ^ r) ^ (1 / r) ≤ K * ‖v‖` on `PlanarKPEnergy`
for `2 < r < 6`. -/
theorem rpow_int_bound_of_norm {r : ℝ} (hr2 : 2 < r) (hr6 : r < 6) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : PlanarKPEnergy, (∫ z : E₂, |v.val z| ^ r) ^ (1 / r) ≤ K * ‖v‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_abs_rpow_le_of_two_le_le_six hr2.le hr6.le
  refine ⟨C ^ (1 / r), Real.rpow_pos_of_pos hC0 _, fun v ↦ ?_⟩
  have hpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (hC v).2 (by positivity : 0 ≤ 1 / r)
  rw [Real.mul_rpow hC0.le (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg v), mul_one_div_cancel (by linarith : r ≠ 0),
    Real.rpow_one] at hpow
  exact hpow

/-- Operator norm bound for pairing `|u.val| ^ (r - 2) * u.val` against `v.val` in `PlanarKPEnergy`.
-/
theorem integral_signed_rpow_mul_le_norm {r Kr : ℝ} (hr2 : 2 < r) (hr6 : r < 6)
    (hKr0 : 0 < Kr) (hKr : ∀ v : PlanarKPEnergy, (∫ z : E₂, |v.val z| ^ r) ^ (1 / r) ≤ Kr * ‖v‖)
    (u v : PlanarKPEnergy) :
    |∫ z : E₂, |u.val z| ^ (r - 2) * u.val z * v.val z| ≤ Kr ^ r * ‖u‖ ^ (r - 1) * ‖v‖ := by
  have hbd := (integrable_signed_rpow_mul hr2 (memLp_val_of_two_le_le_six hr2.le hr6.le u)
    (memLp_val_of_two_le_le_six hr2.le hr6.le v)).2
  have hu_pow : (∫ z : E₂, |u.val z| ^ r) ^ ((r - 1) / r) ≤ (Kr * ‖u‖) ^ (r - 1) := by
    rw [show (∫ z : E₂, |u.val z| ^ r) ^ ((r - 1) / r) =
        ((∫ z : E₂, |u.val z| ^ r) ^ (1 / r)) ^ (r - 1) by
      rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_eq_div]]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) _) (hKr u) (by linarith)
  have hKr_p : Kr ^ (r - 1) * Kr = Kr ^ r := by rw [← Real.rpow_add_one hKr0.ne']; congr 1; ring
  refine hbd.trans ((mul_le_mul hu_pow (hKr v) (Real.rpow_nonneg (integral_nonneg fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) _) _) (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow hKr0.le (norm_nonneg u)]; calc
    Kr ^ (r - 1) * ‖u‖ ^ (r - 1) * (Kr * ‖v‖) = (Kr ^ (r - 1) * Kr) * ‖u‖ ^ (r - 1) * ‖v‖ := by ring
    _ = _ := by rw [hKr_p]

private noncomputable def kpPowDerivCLM {r : ℝ} (hr2 : 2 < r) (hr6 : r < 6) (K : ℝ) (hK0 : 0 < K)
    (hK : ∀ v : PlanarKPEnergy, (∫ z : E₂, |v.val z| ^ r) ^ (1 / r) ≤ K * ‖v‖)
    (u : PlanarKPEnergy) : PlanarKPEnergy →L[ℝ] ℝ :=
  ({ toFun := fun v ↦ ∫ z : E₂, |u.val z| ^ (r - 2) * u.val z * v.val z
     map_add' := fun v₁ v₂ ↦ by
       have h1 := (integrable_signed_rpow_mul hr2 (memLp_val_of_two_le_le_six hr2.le hr6.le u)
         (memLp_val_of_two_le_le_six hr2.le hr6.le v₁)).1
       have h2 := (integrable_signed_rpow_mul hr2 (memLp_val_of_two_le_le_six hr2.le hr6.le u)
         (memLp_val_of_two_le_le_six hr2.le hr6.le v₂)).1
       have hae : (fun z : E₂ ↦ |u.val z| ^ (r - 2) * u.val z * (v₁ + v₂).val z) =ᵐ[volume]
           fun z : E₂ ↦ |u.val z| ^ (r - 2) * u.val z * v₁.val z +
             |u.val z| ^ (r - 2) * u.val z * v₂.val z :=
         (Lp.coeFn_add v₁.val v₂.val).mono fun z hz ↦ by
           dsimp only; rw [val_add, hz, Pi.add_apply]; ring
       rw [integral_congr_ae hae, integral_add h1 h2]
     map_smul' := fun s v ↦ by
       have hae : (fun z : E₂ ↦ |u.val z| ^ (r - 2) * u.val z * (s • v).val z) =ᵐ[volume]
           fun z : E₂ ↦ s * (|u.val z| ^ (r - 2) * u.val z * v.val z) :=
         (Lp.coeFn_smul s v.val).mono fun z hz ↦ by
           dsimp only; rw [val_smul, hz, Pi.smul_apply, smul_eq_mul]; ring
       rw [RingHom.id_apply, smul_eq_mul, integral_congr_ae hae, integral_const_mul] } :
    PlanarKPEnergy →ₗ[ℝ] ℝ).mkContinuous (K ^ r * ‖u‖ ^ (r - 1))
    (integral_signed_rpow_mul_le_norm hr2 hr6 hK0 hK u)

/-- Minkowski `L^r` bound for `(|u.val| + |v.val|) ^ r` raised to `(r - 2) / r` on
`PlanarKPEnergy`. -/
theorem integral_rpow_sum_rpow_le {r Kr : ℝ} (hr2 : 2 < r) (hr6 : r < 6) (hKr0 : 0 < Kr)
    (hKr : ∀ v : PlanarKPEnergy, (∫ z : E₂, |v.val z| ^ r) ^ (1 / r) ≤ Kr * ‖v‖)
    (u v : PlanarKPEnergy) :
    (∫ z : E₂, (|u.val z| + |v.val z|) ^ r) ^ ((r - 2) / r) ≤
      (2 * Kr) ^ (r - 2) * (‖u‖ + ‖v‖) ^ (r - 2) := by
  have hr0 : 0 < r := by linarith
  let fu : E₂ → ℝ := fun z ↦ |u.val z|
  let fv : E₂ → ℝ := fun z ↦ |v.val z|
  have hmem_u : MemLp fu (ENNReal.ofReal r) volume :=
    (memLp_val_of_two_le_le_six hr2.le hr6.le u).abs
  have hmem_v : MemLp fv (ENNReal.ofReal r) volume :=
    (memLp_val_of_two_le_le_six hr2.le hr6.le v).abs
  have hsum : MemLp (fu + fv) (ENNReal.ofReal r) volume := hmem_u.add hmem_v
  have hle_e := eLpNorm_add_le (f := fu) (g := fv) (p := ENNReal.ofReal r) (μ := volume)
    (ENNReal.one_le_ofReal.mpr (by linarith))
  have h_eLp_eq : ∀ w : PlanarKPEnergy,
      (eLpNorm (fun z ↦ |w.val z|) (ENNReal.ofReal r) volume).toReal =
        (∫ z : E₂, |w.val z| ^ r) ^ (1 / r) := fun w ↦ by
    have hw : MemLp (fun z ↦ |w.val z|) (ENNReal.ofReal r) volume :=
      (memLp_val_of_two_le_le_six hr2.le hr6.le w).abs
    rw [hw.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.2 hr0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le, one_div, ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
    simp [Real.norm_eq_abs]
  have h_sum_eq : (eLpNorm (fu + fv) (ENNReal.ofReal r) volume).toReal =
      (∫ z : E₂, (|u.val z| + |v.val z|) ^ r) ^ (1 / r) := by
    rw [hsum.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.2 hr0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le, one_div, ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
    simp_rw [Pi.add_apply, Real.norm_eq_abs]
    congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [fu, fv]; rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  have hle1 : (∫ z : E₂, (|u.val z| + |v.val z|) ^ r) ^ (1 / r) ≤ 2 * Kr * (‖u‖ + ‖v‖) := by
    rw [← h_sum_eq]
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hmem_u.eLpNorm_lt_top.ne, hmem_v.eLpNorm_lt_top.ne⟩) hle_e
    rw [ENNReal.toReal_add hmem_u.eLpNorm_lt_top.ne hmem_v.eLpNorm_lt_top.ne,
      h_eLp_eq u, h_eLp_eq v] at htr
    nlinarith [hKr u, hKr v, mul_nonneg hKr0.le (add_nonneg (norm_nonneg u) (norm_nonneg v))]
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦
    Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _) _) hle1 (by linarith : 0 ≤ r - 2)
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (add_nonneg (abs_nonneg _)
    (abs_nonneg _)) _), one_div_mul_eq_div, Real.mul_rpow (by positivity)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hpow
  exact hpow

private lemma hasFDerivAt_and_contDiff_kpPowTerm {r : ℝ} (hr2 : 2 < r) (hr6 : r < 6) :
    ContDiff ℝ 1 (fun u : PlanarKPEnergy ↦ (1 / r) * ∫ z : E₂, |u.val z| ^ r) ∧
      ∀ u : PlanarKPEnergy, HasFDerivAt (fun w : PlanarKPEnergy ↦ (1 / r) * ∫ z : E₂, |w.val z| ^ r)
        (kpPowDerivCLM hr2 hr6 (rpow_int_bound_of_norm hr2 hr6).choose
          (rpow_int_bound_of_norm hr2 hr6).choose_spec.1
          (rpow_int_bound_of_norm hr2 hr6).choose_spec.2 u) u := by
  set Kr := (rpow_int_bound_of_norm hr2 hr6).choose
  have hKr0 : 0 < Kr := (rpow_int_bound_of_norm hr2 hr6).choose_spec.1
  have hKr := (rpow_int_bound_of_norm hr2 hr6).choose_spec.2
  have hKr_nn : 0 ≤ Kr := hKr0.le
  have hfderiv : ∀ u : PlanarKPEnergy,
      HasFDerivAt (fun w : PlanarKPEnergy ↦ (1 / r) * ∫ z : E₂, |w.val z| ^ r)
        (kpPowDerivCLM hr2 hr6 Kr hKr0 hKr u) u := fun u ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    let C := (r - 1) * (2 : ℝ) ^ (r - 2) * (2 * Kr) ^ (r - 2) * Kr ^ 2 * (2 * ‖u‖ + 2) ^ (r - 2)
    have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
      (by positivity)) (Real.rpow_nonneg (by linarith) _)) (sq_nonneg _))
      (Real.rpow_nonneg (by positivity) _)
    have hbd_all : ∀ᶠ h in 𝓝 (0 : PlanarKPEnergy),
        ‖(1 / r) * (∫ z : E₂, |(u + h).val z| ^ r) -
            (1 / r) * (∫ z : E₂, |u.val z| ^ r) - kpPowDerivCLM hr2 hr6 Kr hKr0 hKr u h‖ ≤
          C * ‖h‖ ^ 2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : PlanarKPEnergy) zero_lt_one] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hu_mem := memLp_val_of_two_le_le_six hr2.le hr6.le u
      have hh_mem := memLp_val_of_two_le_le_six hr2.le hr6.le h
      obtain ⟨hint_prod, hbd_prod⟩ :=
        integral_rpow_add_sub_two_mul_le hr2 hu_mem hh_mem hh_mem hh_mem
      have hi : ∀ v : PlanarKPEnergy, Integrable (fun z : E₂ ↦ (1 / r) * |v.val z| ^ r) volume :=
        fun v ↦ ((exists_integral_abs_rpow_le_of_two_le_le_six hr2.le hr6.le).choose_spec.2
          v).1.const_mul (1 / r)
      have hsub1 : Integrable (fun z : E₂ ↦ (1 / r) * |(u + h).val z| ^ r -
          (1 / r) * |u.val z| ^ r) volume := (hi (u + h)).sub (hi u)
      have h3 := (integrable_signed_rpow_mul hr2 hu_mem hh_mem).1
      have heq_int : (1 / r) * (∫ z : E₂, |(u + h).val z| ^ r) -
            (1 / r) * (∫ z : E₂, |u.val z| ^ r) - kpPowDerivCLM hr2 hr6 Kr hKr0 hKr u h =
          ∫ z : E₂, ((1 / r) * |(u + h).val z| ^ r - (1 / r) * |u.val z| ^ r -
            (|u.val z| ^ (r - 2) * u.val z) * h.val z) := by
        change (1 / r) * (∫ z : E₂, |(u + h).val z| ^ r) -
            (1 / r) * (∫ z : E₂, |u.val z| ^ r) -
            (∫ z : E₂, |u.val z| ^ (r - 2) * u.val z * h.val z) = _
        rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hi (u + h)) (hi u),
          ← integral_sub hsub1 h3]
      have hsum_bd : (∫ z : E₂, (|u.val z| + |h.val z|) ^ r) ^ ((r - 2) / r) ≤
          (2 * Kr) ^ (r - 2) * (2 * ‖u‖ + 2) ^ (r - 2) :=
        (integral_rpow_sum_rpow_le hr2 hr6 hKr0 hKr u h).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (by linarith [norm_nonneg u]) (by linarith)) (Real.rpow_nonneg (by linarith) _))
      have hh_nn : 0 ≤ (∫ z : E₂, |h.val z| ^ r) ^ (1 / r) :=
        Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
      rw [Real.norm_eq_abs, heq_int]
      calc |∫ z : E₂, _| ≤ ∫ z : E₂, |_| := abs_integral_le_integral_abs
        _ ≤ ∫ z : E₂, (r - 1) * (2 : ℝ) ^ (r - 2) * ((|u.val z| + |h.val z|) ^ (r - 2) *
              (|h.val z| * |h.val z|)) :=
            integral_mono_ae (hsub1.sub h3).abs
              (hint_prod.const_mul ((r - 1) * (2 : ℝ) ^ (r - 2)))
              ((Lp.coeFn_add u.val h.val).mono fun z hadd ↦ by
                dsimp only; rw [Pi.sub_apply, val_add, hadd, Pi.add_apply]
                refine (abs_potential_taylor_sub_le hr2 (u.val z) (h.val z)).trans_eq ?_
                rw [Real.mul_rpow zero_le_two (add_nonneg (abs_nonneg _) (abs_nonneg _)), sq]; ring)
        _ = (r - 1) * (2 : ℝ) ^ (r - 2) *
              ∫ z : E₂, (|u.val z| + |h.val z|) ^ (r - 2) * (|h.val z| * |h.val z|) :=
            integral_const_mul _ _
        _ ≤ (r - 1) * (2 : ℝ) ^ (r - 2) *
              (((2 * Kr) ^ (r - 2) * (2 * ‖u‖ + 2) ^ (r - 2)) * (Kr * ‖h‖) * (Kr * ‖h‖)) :=
            mul_le_mul_of_nonneg_left (hbd_prod.trans (mul_le_mul (mul_le_mul hsum_bd
              ((hKr h).trans_eq rfl) hh_nn (mul_nonneg (Real.rpow_nonneg (by linarith) _)
              (Real.rpow_nonneg (by positivity) _))) ((hKr h).trans_eq rfl) hh_nn
              (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
              (Real.rpow_nonneg (by positivity) _)) (mul_nonneg hKr_nn (norm_nonneg _)))))
              (mul_nonneg (by linarith) (by positivity))
        _ = C * ‖h‖ ^ 2 := by dsimp only [C]; ring
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [hbd_all, Metric.ball_mem_nhds (0 : PlanarKPEnergy)
      (div_pos hc (add_pos_of_nonneg_of_pos hC0 one_pos))] with h hh hball
    rw [Metric.mem_ball, dist_zero_right] at hball
    have hmul : C * ‖h‖ ≤ c := (mul_le_mul_of_nonneg_left hball.le hC0).trans
      ((mul_le_mul_of_nonneg_right (by linarith) (div_pos hc (add_pos_of_nonneg_of_pos hC0
        one_pos)).le).trans_eq (mul_div_cancel₀ _ (by linarith)))
    exact hh.trans ((by ring : C * ‖h‖ ^ 2 = (C * ‖h‖) * ‖h‖) ▸
      mul_le_mul_of_nonneg_right hmul (norm_nonneg _))
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr
    ⟨kpPowDerivCLM hr2 hr6 Kr hKr0 hKr, ?_, hfderiv⟩, hfderiv⟩
  rw [Metric.continuous_iff]; intro u₀ ε hε
  let L : ℝ := (r - 1) * (2 * Kr) ^ (r - 2) * Kr ^ 2 * (2 * ‖u₀‖ + 1) ^ (r - 2)
  have hL0 : 0 < L := mul_pos (mul_pos (mul_pos (by linarith)
    (Real.rpow_pos_of_pos (by linarith) _)) (sq_pos_of_pos hKr0))
    (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨min 1 (ε / (2 * L)), lt_min one_pos (by positivity), fun {u} hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu1 : ‖u - u₀‖ ≤ 1 := (hu.trans_le (min_le_left _ _)).le
  have hnorm_diff : ‖kpPowDerivCLM hr2 hr6 Kr hKr0 hKr u -
      kpPowDerivCLM hr2 hr6 Kr hKr0 hKr u₀‖ ≤ L * ‖u - u₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL0.le (norm_nonneg _)) fun v ↦ ?_
    rw [sub_apply]; change |(∫ z : E₂, |u.val z| ^ (r - 2) * u.val z * v.val z) -
      (∫ z : E₂, |u₀.val z| ^ (r - 2) * u₀.val z * v.val z)| ≤ L * ‖u - u₀‖ * ‖v‖
    have hdiff := integral_signed_rpow_diff_le_of_memLp hr2
      (memLp_val_of_two_le_le_six hr2.le hr6.le u)
      (memLp_val_of_two_le_le_six hr2.le hr6.le u₀) (memLp_val_of_two_le_le_six hr2.le hr6.le v)
    have hsum_bd : (∫ z : E₂, (|u.val z| + |u₀.val z|) ^ r) ^ ((r - 2) / r) ≤
        (2 * Kr) ^ (r - 2) * (2 * ‖u₀‖ + 1) ^ (r - 2) :=
      (integral_rpow_sum_rpow_le hr2 hr6 hKr0 hKr u u₀).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (by have := norm_add_le (u - u₀) u₀; simp only [sub_add_cancel] at this; linarith)
          (by linarith)) (Real.rpow_nonneg (by linarith) _))
    have hdiff_ae : (∫ z : E₂, |u.val z - u₀.val z| ^ r) ^ (1 / r) ≤ Kr * ‖u - u₀‖ := by
      have heq : (fun z : E₂ ↦ |u.val z - u₀.val z| ^ r) =ᵐ[volume]
          fun z ↦ |(u - u₀).val z| ^ r := (Lp.coeFn_sub u.val u₀.val).mono fun z hz ↦ by
        dsimp only; rw [val_sub, hz, Pi.sub_apply]
      rw [integral_congr_ae heq]; exact (hKr (u - u₀)).trans_eq rfl
    refine hdiff.trans ((mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsum_bd (by linarith))
      hdiff_ae (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      (mul_nonneg (by linarith) (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (by positivity) _)))) ((hKr v).trans_eq rfl)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      (mul_nonneg (mul_nonneg (by linarith) (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (by positivity) _))) (mul_nonneg hKr_nn (norm_nonneg _)))).trans_eq ?_)
    dsimp only [L]; ring
  exact hnorm_diff.trans_lt ((mul_lt_mul_of_pos_left (hu.trans_le (min_le_right _ _)) hL0).trans_eq
    (by field_simp [hL0.ne']) |>.trans (half_lt_self hε))

/-- Integrability and integral expansion for `kpCombinedPotential c₁ c₂ q p (u.val ·)` when
`2 < q ≤ p < 6`. -/
theorem integrable_kpCombinedPotential {c₁ c₂ q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (u : PlanarKPEnergy) :
    Integrable (fun z : E₂ ↦ kpCombinedPotential c₁ c₂ q p (u.val z)) volume ∧
      ∫ z : E₂, kpCombinedPotential c₁ c₂ q p (u.val z) =
        (c₁ / q) * (∫ z : E₂, |u.val z| ^ q) + (c₂ / p) * (∫ z : E₂, |u.val z| ^ p) := by
  have hq_int := ((exists_integral_abs_rpow_le_of_two_le_le_six hq.le
    (hqp.trans hp.le)).choose_spec.2 u).1
  have hp_int := ((exists_integral_abs_rpow_le_of_two_le_le_six (hq.trans_le hqp).le
    hp.le).choose_spec.2 u).1
  refine ⟨(hq_int.const_mul (c₁ / q)).add (hp_int.const_mul (c₂ / p)), ?_⟩
  simp only [kpCombinedPotential_def]
  rw [integral_add (hq_int.const_mul (c₁ / q)) (hp_int.const_mul (c₂ / p)),
    integral_const_mul, integral_const_mul]

/-- Integral decomposition for `kpCombinedNonlin c₁ c₂ q p (u.val ·) * v.val ·` when
`2 < q ≤ p < 6`. -/
theorem kpCombinedNonlin_integral_eq (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (u v : PlanarKPEnergy) :
    ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (u.val z) * v.val z =
      c₁ * (∫ z : E₂, |u.val z| ^ (q - 2) * u.val z * v.val z) +
        c₂ * (∫ z : E₂, |u.val z| ^ (p - 2) * u.val z * v.val z) := by
  have h1 := (integrable_signed_rpow_mul hq (memLp_val_of_two_le_le_six hq.le (hqp.trans hp.le) u)
    (memLp_val_of_two_le_le_six hq.le (hqp.trans hp.le) v)).1
  have h2 := (integrable_signed_rpow_mul (hq.trans_le hqp)
    (memLp_val_of_two_le_le_six (hq.trans_le hqp).le hp.le u)
    (memLp_val_of_two_le_le_six (hq.trans_le hqp).le hp.le v)).1
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul c₁) (h2.const_mul c₂)]
  exact integral_congr_ae (.of_forall fun z ↦ by simp only [kpCombinedNonlin_def]; ring)

private lemma kpCombinedFunctional_eq_decomp (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) :
    kpCombinedFunctional c₁ c₂ q p = fun u : PlanarKPEnergy ↦
      ((1 / 2 : ℝ) * ‖dxCLM u‖ ^ 2 + (1 / 2 : ℝ) * ‖antiderivDyCLM u‖ ^ 2) -
      (c₁ * ((1 / q) * ∫ z : E₂, |u.val z| ^ q) +
        c₂ * ((1 / p) * ∫ z : E₂, |u.val z| ^ p)) := funext fun u ↦ by
  rw [kpCombinedFunctional_def, (integrable_kpCombinedPotential hq hqp hp u).2,
    homoNormSq_def, dxCLM_apply, antiderivDyCLM_apply]; ring

private lemma hasFDerivAt_half_norm_sq_comp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : PlanarKPEnergy →L[ℝ] H) (u : PlanarKPEnergy) :
    HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * ‖T x‖ ^ 2)
      ((InnerProductSpace.toDual ℝ H (T u) : H →L[ℝ] ℝ).comp T) u := by
  have hconst := (T.hasFDerivAt (x := u).norm_sq).const_mul (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) • (2 • (innerSL ℝ (T u)).comp T) =
      (InnerProductSpace.toDual ℝ H (T u) : H →L[ℝ] ℝ).comp T := by
    ext h; simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply]; ring
  rwa [heq] at hconst

private lemma hasFDerivAt_kpCombinedFunctional_explicit (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q)
    (hqp : q ≤ p) (hp : p < 6) (u : PlanarKPEnergy) :
    ∃ f' : PlanarKPEnergy →L[ℝ] ℝ,
      HasFDerivAt (kpCombinedFunctional c₁ c₂ q p) f' u ∧
      ∀ v : PlanarKPEnergy, f' v =
        homoInner u v - ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (u.val z) * v.val z := by
  obtain ⟨_, hFq⟩ := hasFDerivAt_and_contDiff_kpPowTerm hq (hqp.trans_lt hp)
  obtain ⟨_, hFp⟩ := hasFDerivAt_and_contDiff_kpPowTerm (hq.trans_le hqp) hp
  refine ⟨_, (((hasFDerivAt_half_norm_sq_comp dxCLM u).add
    (hasFDerivAt_half_norm_sq_comp antiderivDyCLM u)).sub
    (((hFq u).const_mul c₁).add ((hFp u).const_mul c₂))).congr_of_eventuallyEq
    (.of_forall fun w ↦ by
      simp only [Pi.sub_apply, Pi.add_apply]; rw [kpCombinedFunctional_eq_decomp c₁ c₂ hq hqp hp]),
    fun v ↦ ?_⟩
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, dxCLM_apply, antiderivDyCLM_apply, homoInner_def]
  change (⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ) -
      (c₁ * (∫ z : E₂, |u.val z| ^ (q - 2) * u.val z * v.val z) +
        c₂ * (∫ z : E₂, |u.val z| ^ (p - 2) * u.val z * v.val z)) = _
  rw [← kpCombinedNonlin_integral_eq c₁ c₂ hq hqp hp u v]

/-- Fr\'echet differentiability of `kpCombinedFunctional c₁ c₂ q p` for `2 < q ≤ p < 6`. -/
theorem hasFDerivAt_kpCombinedFunctional (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (u : PlanarKPEnergy) :
    HasFDerivAt (kpCombinedFunctional c₁ c₂ q p)
      (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) u) u :=
  (hasFDerivAt_kpCombinedFunctional_explicit c₁ c₂ hq hqp hp
    u).choose_spec.1.differentiableAt.hasFDerivAt

/-- Explicit evaluation formula for `fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) u v`. -/
theorem fderiv_kpCombinedFunctional_apply (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (u v : PlanarKPEnergy) :
    fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) u v =
      homoInner u v - ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (u.val z) * v.val z := by
  obtain ⟨f', hf', heval⟩ := hasFDerivAt_kpCombinedFunctional_explicit c₁ c₂ hq hqp hp u
  rw [hf'.fderiv, heval v]

/-- `kpCombinedFunctional c₁ c₂ q p` is $C^1$ (`ContDiff ℝ 1`) on `PlanarKPEnergy` for
`2 < q ≤ p < 6`. -/
theorem contDiff_kpCombinedFunctional (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) : ContDiff ℝ 1 (kpCombinedFunctional c₁ c₂ q p) := by
  rw [kpCombinedFunctional_eq_decomp c₁ c₂ hq hqp hp]
  exact ((contDiff_const.mul (((contDiff_norm_sq ℝ).comp dxCLM.contDiff).of_le le_top)).add
    (contDiff_const.mul (((contDiff_norm_sq ℝ).comp antiderivDyCLM.contDiff).of_le le_top))).sub
    ((contDiff_const.mul (hasFDerivAt_and_contDiff_kpPowTerm hq (hqp.trans_lt hp)).1).add
    (contDiff_const.mul (hasFDerivAt_and_contDiff_kpPowTerm (hq.trans_le hqp) hp).1))

/-- Explicit derivative of `t ↦ kpCombinedFunctional c₁ c₂ q p (kpScale u t)`. -/
theorem hasDerivAt_kpCombinedFunctional_kpScale (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (u : PlanarKPEnergy) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ kpCombinedFunctional c₁ c₂ q p (kpScale u s))
      ((2 / 3 : ℝ) * homoNormSq (kpScale u t) -
        c₁ * ((q - 2) / q) * (∫ z : E₂, |(kpScale u t).val z| ^ q) -
        c₂ * ((p - 2) / p) * (∫ z : E₂, |(kpScale u t).val z| ^ p)) t := by
  rw [show (fun s : ℝ ↦ kpCombinedFunctional c₁ c₂ q p (kpScale u s)) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * homoNormSq u * Real.exp (4 / 3 * s) -
        (c₁ / q) * (∫ z : E₂, |u.val z| ^ q) * Real.exp ((q - 2) * s) -
        (c₂ / p) * (∫ z : E₂, |u.val z| ^ p) * Real.exp ((p - 2) * s) from funext fun s ↦ by
    rw [kpCombinedFunctional_def, (integrable_kpCombinedPotential hq hqp hp (kpScale u s)).2,
      homoNormSq_kpScale, integral_abs_rpow_kpScale hq.le (hqp.trans hp.le) u s,
      integral_abs_rpow_kpScale (hq.trans_le hqp).le hp.le u s]; ring]
  have hd_exp : ∀ a : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t :=
    fun a ↦ (((Real.hasDerivAt_exp (a * t)).comp t ((hasDerivAt_id t).const_mul
      a)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  convert (((hd_exp (4 / 3)).const_mul ((1 / 2 : ℝ) * homoNormSq u)).sub
    ((hd_exp (q - 2)).const_mul ((c₁ / q) * (∫ z : E₂, |u.val z| ^ q)))).sub
    ((hd_exp (p - 2)).const_mul ((c₂ / p) * (∫ z : E₂, |u.val z| ^ p))) using 1
  rw [homoNormSq_kpScale, integral_abs_rpow_kpScale hq.le (hqp.trans hp.le) u t,
    integral_abs_rpow_kpScale (hq.trans_le hqp).le hp.le u t]
  have hq0 : q ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith
  field_simp [hq0, hp0]; ring

/-- Formula for `deriv (fun t ↦ kpCombinedFunctional c₁ c₂ q p (kpScale u t)) t`. -/
theorem deriv_kpCombinedFunctional_kpScale (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (u : PlanarKPEnergy) (t : ℝ) :
    deriv (fun s : ℝ ↦ kpCombinedFunctional c₁ c₂ q p (kpScale u s)) t =
      (2 / 3 : ℝ) * homoNormSq (kpScale u t) -
        c₁ * ((q - 2) / q) * (∫ z : E₂, |(kpScale u t).val z| ^ q) -
        c₂ * ((p - 2) / p) * (∫ z : E₂, |(kpScale u t).val z| ^ p) :=
  (hasDerivAt_kpCombinedFunctional_kpScale c₁ c₂ hq hqp hp u t).deriv

end CombinedFunctional

end PlanarKP
