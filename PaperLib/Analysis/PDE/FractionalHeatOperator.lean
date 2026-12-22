module

public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian
public import PaperLib.Analysis.PDE.FractionalHeatKernel
public import PaperLib.Analysis.PDE.ParabolicHolderBounds

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Analytical Properties of the Fractional Heat Master Operator

For a finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E` and
fractional order `s ∈ (0, 1)`, this module establishes the pointwise singular-integral analysis,
linearity, strong past maximum principle, quantitative smooth cutoff bounds, and stationary
reduction to `TauCeti.RealFracSobolev.fracLaplacianPointwise` for `FractionalHeat.masterOperator`
under standard Lean axioms:

1. **Symmetrized representation, slice integrability, and spatial Cauchy principal value**:
   joint Bochner integrability of the symmetrized difference kernel on `E × (-∞, p.2)`, a.e.
   spatial slice integrability and outer `τ`-integrability, equality of `masterOperator s u p`
   with the joint symmetrized integral, and spatial principal value convergence as `ε → 0⁺`.
2. **Linearity and constant shifts**:
   unconditional scalar homogeneity, negation, and constant-shift invariance, together with
   additivity and subtractivity on `IsLocalParabolicHolder α U ∩ MemSlowlyIncreasing s`.
3. **Past maximum nonnegativity and strong maximum principle**:
   unconditional nonnegativity at a global past maximum, nonpositivity at a global past minimum,
   and a.e. / open-set constancy on `E × (-∞, p.2)` when `masterOperator s u p = 0`.
4. **Quantitative `C^{2, 1}` cutoff bound and smooth space-time bump**:
   explicit constant `cutoffBoundFactor n s > 0` bounding `|masterOperator s η p|` in terms of
   global bounds on `|η|`, `|∂_t η|`, and `‖D_x^2 η‖`, paired with existence of a canonical smooth
   compactly supported space-time bump function on the unit parabolic cylinder.
5. **Stationary reduction to the elliptic fractional Laplacian**:
   inclusion of stationary `L_s(E)` profiles into `MemSlowlyIncreasing s` and exact pointwise
   equality `masterOperator s (fun q ↦ g q.1) p = fracLaplacianPointwise s g p.1`.

## Main declarations

* `FractionalHeat.integrableOn_symm_masterKernel`,
  `FractionalHeat.ae_integrable_masterOperator_slice`,
  `FractionalHeat.integral_masterOperator_slice_eq_symm`,
  `FractionalHeat.integrableOn_masterOperator_slices`,
  `FractionalHeat.masterOperator_eq_symm_integral`,
  `FractionalHeat.tendsto_spatial_pv_masterOperator`.
* `FractionalHeat.masterOperator_smul`, `FractionalHeat.masterOperator_neg`,
  `FractionalHeat.masterOperator_add_const`, `FractionalHeat.masterOperator_sub_const`,
  `FractionalHeat.masterOperator_add`, `FractionalHeat.masterOperator_sub`.
* `FractionalHeat.masterOperator_nonneg_of_past_max`,
  `FractionalHeat.masterOperator_nonpos_of_past_min`,
  `FractionalHeat.ae_eq_on_past_of_masterOperator_eq_zero`,
  `FractionalHeat.eq_on_past_of_masterOperator_eq_zero`.
* `FractionalHeat.cutoffBoundFactor`, `FractionalHeat.cutoffBoundFactor_pos`,
  `FractionalHeat.abs_masterOperator_cutoff_le`,
  `FractionalHeat.exists_smooth_spacetime_cutoff`.
* `FractionalHeat.memSlowlyIncreasing_of_memWeightedLs`,
  `FractionalHeat.masterOperator_timeIndependent_eq_fracLaplacianPointwise`.

## References

* Wenxiong Chen, Lingwei Ma, *Gibbons' conjecture for entire solutions of master equations*,
  arXiv:2304.07888 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FractionalHeat

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### Internal Analytic and Measure-Theoretic Helpers -/

section Helpers

private def subLeftHomeomorph (t : ℝ) : ℝ ≃ₜ ℝ :=
  (Homeomorph.neg ℝ).trans (Homeomorph.addRight t)

private theorem subLeftHomeomorph_apply (t τ : ℝ) : subLeftHomeomorph t τ = t - τ := by
  change -τ + t = t - τ; ring

private theorem measurePreserving_subLeftHomeomorph (t : ℝ) :
    MeasurePreserving (subLeftHomeomorph t) volume volume :=
  (measurePreserving_add_right volume t).comp (Measure.measurePreserving_neg volume)

private theorem setIntegral_subLeft_Iio (t a : ℝ) (f : ℝ → ℝ) :
    (∫ τ in Set.Iio (t - a), f (t - τ)) = ∫ δ in Set.Ioi a, f δ := by
  let φ := subLeftHomeomorph t
  have hpre : φ ⁻¹' Set.Ioi a = Set.Iio (t - a) := by
    ext τ; simp only [mem_preimage, φ, subLeftHomeomorph_apply, mem_Ioi, mem_Iio]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmp : MeasurePreserving φ (volume.restrict (Set.Iio (t - a)))
      (volume.restrict (Set.Ioi a)) :=
    hpre ▸ (measurePreserving_subLeftHomeomorph t).restrict_preimage measurableSet_Ioi
  rw [← hmp.integral_comp φ.measurableEmbedding f]
  exact setIntegral_congr_fun measurableSet_Iio fun τ _ ↦
    congrArg f (subLeftHomeomorph_apply t τ).symm

private theorem setIntegral_subLeft_Ico (t L : ℝ) (f : ℝ → ℝ) :
    (∫ τ in Set.Ico (t - L) t, f (t - τ)) = ∫ δ in Set.Ioc 0 L, f δ := by
  let φ := subLeftHomeomorph t
  have hpre : φ ⁻¹' Set.Ioc 0 L = Set.Ico (t - L) t := by
    ext τ; simp only [mem_preimage, φ, subLeftHomeomorph_apply, mem_Ioc, mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving φ (volume.restrict (Set.Ico (t - L) t))
      (volume.restrict (Set.Ioc 0 L)) :=
    hpre ▸ (measurePreserving_subLeftHomeomorph t).restrict_preimage measurableSet_Ioc
  rw [← hmp.integral_comp φ.measurableEmbedding f]
  exact setIntegral_congr_fun measurableSet_Ico fun τ _ ↦
    congrArg f (subLeftHomeomorph_apply t τ).symm

private theorem setLIntegral_subLeft_Iio (t : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ τ in Set.Iio t, f (t - τ)) = ∫⁻ δ in Set.Ioi 0, f δ := by
  let φ := subLeftHomeomorph t
  have hpre : φ ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio t := by
    ext τ; simp [φ, subLeftHomeomorph_apply, sub_pos]
  have hmp : MeasurePreserving φ (volume.restrict (Set.Iio t))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hpre ▸ (measurePreserving_subLeftHomeomorph t).restrict_preimage measurableSet_Ioi
  rw [← hmp.lintegral_comp_emb φ.measurableEmbedding f]
  exact setLIntegral_congr_fun measurableSet_Iio fun τ _ ↦
    congrArg f (subLeftHomeomorph_apply t τ).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuousOn_masterKernel_past (s : ℝ) (t : ℝ) :
    ContinuousOn (fun q : E × ℝ ↦ masterKernel s (t - q.2) q.1) (Set.univ ×ˢ Set.Iio t) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) / 2 + 1 + s
  rw [funext fun q : E × ℝ ↦ masterKernel_apply s (t - q.2) q.1]
  refine ContinuousOn.div ?_
    ((continuous_const.sub continuous_snd).continuousOn.rpow_const
      fun q hq ↦ Or.inl (sub_pos.mpr hq.2).ne')
    (fun q hq ↦ (Real.rpow_pos_of_pos (sub_pos.mpr hq.2) α).ne')
  exact Real.continuous_exp.comp_continuousOn (ContinuousOn.div
    (continuous_fst.norm.pow 2).neg.continuousOn
    (continuous_const.mul (continuous_const.sub continuous_snd)).continuousOn
    fun q hq ↦ by have := sub_pos.mpr hq.2; positivity)

private theorem prod_restrict_univ_left (T : Set ℝ) :
    ((volume : Measure E).prod (volume.restrict T)) =
      (volume : Measure (E × ℝ)).restrict (Set.univ ×ˢ T) := by
  have hprod : (volume : Measure (E × ℝ)) = (volume : Measure E).prod (volume : Measure ℝ) := rfl
  rw [hprod, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem aestronglyMeasurable_comp_add_fst {u : E × ℝ → ℝ}
    (hu : AEStronglyMeasurable u volume) (x₀ : E) :
    AEStronglyMeasurable (fun q : E × ℝ ↦ u (x₀ + q.1, q.2)) volume :=
  hu.comp_quasiMeasurePreserving
    ((measurePreserving_add_left volume x₀).prod
      (MeasurePreserving.id volume)).quasiMeasurePreserving

private theorem aestronglyMeasurable_comp_sub_fst {u : E × ℝ → ℝ}
    (hu : AEStronglyMeasurable u volume) (x₀ : E) :
    AEStronglyMeasurable (fun q : E × ℝ ↦ u (x₀ - q.1, q.2)) volume := by
  have hmp_x : MeasurePreserving (fun z : E ↦ x₀ - z) volume volume := by
    rw [funext (sub_eq_add_neg x₀)]
    exact (measurePreserving_add_left volume x₀).comp (Measure.measurePreserving_neg volume)
  exact hu.comp_quasiMeasurePreserving
    (hmp_x.prod (MeasurePreserving.id volume)).quasiMeasurePreserving

private theorem aestronglyMeasurable_symm_masterKernel (s : ℝ) {u : E × ℝ → ℝ}
    (hu : AEStronglyMeasurable u volume) (p : E × ℝ) :
    AEStronglyMeasurable
      (fun q : E × ℝ ↦
        ((2 * u p - u (p.1 + q.1, q.2) - u (p.1 - q.1, q.2)) / 2) *
          masterKernel s (p.2 - q.2) q.1)
      (volume.restrict (Set.univ ×ˢ Set.Iio p.2)) := by
  have hdiff0 : AEStronglyMeasurable
      (fun q : E × ℝ ↦ (1 / 2 : ℝ) • (2 * u p - u (p.1 + q.1, q.2) - u (p.1 - q.1, q.2)))
      volume :=
    (((aestronglyMeasurable_const.sub (aestronglyMeasurable_comp_add_fst hu p.1)).sub
      (aestronglyMeasurable_comp_sub_fst hu p.1)).const_smul (1 / 2 : ℝ))
  have hdiff : AEStronglyMeasurable
      (fun q : E × ℝ ↦ (2 * u p - u (p.1 + q.1, q.2) - u (p.1 - q.1, q.2)) / 2) volume :=
    hdiff0.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  exact hdiff.restrict.mul ((continuousOn_masterKernel_past s p.2).aestronglyMeasurable
    (MeasurableSet.univ.prod measurableSet_Iio))

private theorem integrableOn_sub_rpow_Ico {γ : ℝ} (hγ : -1 < γ) (t : ℝ) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ γ) (Set.Ico (t - L) t) volume := by
  have hint_Ioc : IntegrableOn (fun δ : ℝ ↦ δ ^ γ) (Set.Ioc 0 L) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hγ)
  let φ := subLeftHomeomorph t
  have hpre : φ ⁻¹' Set.Ioc 0 L = Set.Ico (t - L) t := by
    ext τ; simp only [mem_preimage, φ, subLeftHomeomorph_apply, mem_Ioc, mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hcomp :=
    ((measurePreserving_subLeftHomeomorph t).integrableOn_comp_preimage φ.measurableEmbedding).mpr
      hint_Ioc
  rw [hpre] at hcomp
  exact hcomp.congr_fun (fun τ _ ↦ congrArg (· ^ γ) (subLeftHomeomorph_apply t τ))
    measurableSet_Ico

private theorem integrableOn_rpow_add_norm_rpow_masterKernel_Ico (s : ℝ) {β : ℝ} (hsβ : s < β)
    (hβ₀ : 0 < β) (t : ℝ) {L : ℝ} (hL : 0 < L) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    IntegrableOn
      (fun q : E × ℝ ↦ (C₁ * (t - q.2) ^ β + C₂ * ‖q.1‖ ^ (2 * β)) *
        masterKernel s (t - q.2) q.1)
      (Set.univ ×ˢ Set.Ico (t - L) t) volume := by
  set S : Set (E × ℝ) := Set.univ ×ˢ Set.Ico (t - L) t
  set G : E × ℝ → ℝ := fun q ↦
    (C₁ * (t - q.2) ^ β + C₂ * ‖q.1‖ ^ (2 * β)) * masterKernel s (t - q.2) q.1
  have hmS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ico
  have hcont : ContinuousOn G S :=
    ((continuousOn_const.mul ((continuous_const.sub continuous_snd).continuousOn.rpow_const
        fun _ _ ↦ Or.inr hβ₀.le)).add
      (continuousOn_const.mul
        ((continuous_fst.norm.rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn))).mul
      ((continuousOn_masterKernel_past s t).mono (prod_mono Subset.rfl Ico_subset_Iio_self))
  have hmeas : AEStronglyMeasurable G (volume.restrict S) := hcont.aestronglyMeasurable hmS
  have hnn : 0 ≤ᵐ[volume.restrict S] G :=
    (ae_restrict_iff' hmS).mpr (Filter.Eventually.of_forall fun q hq ↦ by
      have hδ : 0 < t - q.2 := sub_pos.mpr hq.2.2
      exact mul_nonneg (by positivity) (masterKernel_nonneg hδ.le q.1))
  refine ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
  have haemeas : AEMeasurable (fun q ↦ ENNReal.ofReal (G q)) (volume.restrict S) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hmeas.aemeasurable
  have hprod : (volume : Measure (E × ℝ)) = (volume : Measure E).prod (volume : Measure ℝ) := rfl
  rw [hprod, setLIntegral_prod_symm _ haemeas]; simp only [Measure.restrict_univ]
  set K₀ : ℝ := C₁ * (4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) +
    C₂ * ∫ w : E, ‖w‖ ^ (2 * β) * masterKernel s 1 w
  have hK₀_nn : 0 ≤ K₀ := add_nonneg (by positivity) (mul_nonneg hC₂ (integral_nonneg fun w ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg w) _) (masterKernel_nonneg zero_le_one w)))
  have hslice : ∀ τ ∈ Set.Ico (t - L) t,
      (∫⁻ z : E, ENNReal.ofReal (G (z, τ))) = ENNReal.ofReal (K₀ * (t - τ) ^ (β - 1 - s)) := by
    intro τ hτ
    have hδ : 0 < t - τ := sub_pos.mpr hτ.2
    have h1 := (integrable_masterKernel (E := E) s hδ).const_mul (C₁ * (t - τ) ^ β)
    have h2 := (integrable_norm_rpow_mul_masterKernel (E := E) s
      (by positivity : (0 : ℝ) ≤ 2 * β) hδ).const_mul C₂
    have hrew : (fun z : E ↦ G (z, τ)) = fun z : E ↦
        C₁ * (t - τ) ^ β * masterKernel s (t - τ) z +
          C₂ * (‖z‖ ^ (2 * β) * masterKernel s (t - τ) z) := by ext z; simp only [G]; ring
    have hG_int : Integrable (fun z : E ↦ G (z, τ)) volume := hrew ▸ h1.add h2
    have hG_nn : 0 ≤ᵐ[volume] fun z : E ↦ G (z, τ) :=
      Filter.Eventually.of_forall fun z ↦ mul_nonneg (by positivity) (masterKernel_nonneg hδ.le z)
    rw [← ofReal_integral_eq_lintegral_ofReal hG_int hG_nn]
    congr 1
    rw [hrew, integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_masterKernel s hδ,
      integral_norm_rpow_mul_masterKernel s (by positivity : (0 : ℝ) ≤ 2 * β) hδ,
      show 2 * β / 2 - 1 - s = β - 1 - s by ring]
    have hpow1 : (t - τ) ^ β * (t - τ) ^ (-(1 + s)) = (t - τ) ^ (β - 1 - s) := by
      rw [← Real.rpow_add hδ]; congr 1; ring
    calc C₁ * (t - τ) ^ β *
          ((4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * (t - τ) ^ (-(1 + s))) +
        C₂ * ((t - τ) ^ (β - 1 - s) * ∫ w : E, ‖w‖ ^ (2 * β) * masterKernel s 1 w)
        = C₁ * (4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            ((t - τ) ^ β * (t - τ) ^ (-(1 + s))) +
          C₂ * (∫ w : E, ‖w‖ ^ (2 * β) * masterKernel s 1 w) * (t - τ) ^ (β - 1 - s) := by ring
      _ = K₀ * (t - τ) ^ (β - 1 - s) := by rw [hpow1]; simp only [K₀]; ring
  rw [setLIntegral_congr_fun measurableSet_Ico hslice]
  have htime := (integrableOn_sub_rpow_Ico (by linarith : -1 < β - 1 - s) t hL).const_mul K₀
  have htime_nn : 0 ≤ᵐ[volume.restrict (Set.Ico (t - L) t)]
      fun τ : ℝ ↦ K₀ * (t - τ) ^ (β - 1 - s) :=
    (ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall fun τ hτ ↦
      mul_nonneg hK₀_nn (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _))
  exact (hasFiniteIntegral_iff_ofReal htime_nn).mp htime.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem abs_second_diff_le_of_iteratedFDeriv_two_le {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ y : E, ‖iteratedFDeriv ℝ 2 φ y‖ ≤ M) (x z : E) :
    |φ (x + z) + φ (x - z) - 2 * φ x| ≤ 2 * M * ‖z‖ ^ 2 := by
  let g : ℝ → ℝ := fun θ ↦ φ (x + θ • z) + φ (x - θ • z) - 2 * φ x
  let g' : ℝ → ℝ := fun θ ↦ (fderiv ℝ φ (x + θ • z) - fderiv ℝ φ (x - θ • z)) z
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hfd_diff : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp)
  have hdiff : ∀ θ : ℝ, HasDerivAt g (g' θ) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • z) z θ := by
      simpa using ((hasDerivAt_id θ).smul_const z).const_add x
    have h2 : HasDerivAt (fun s : ℝ ↦ x - s • z) (-z) θ := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_id θ).smul_const z).neg.const_add x
    have hf1 := hφ_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt θ h1
    have hf2 : HasDerivAt (fun s : ℝ ↦ φ (x - s • z)) (-(fderiv ℝ φ (x - θ • z) z)) θ := by
      simpa [Function.comp_def, map_neg] using
        hφ_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt θ h2
    simpa [g, g', sub_eq_add_neg] using (hf1.add hf2).sub_const (2 * φ x)
  have hseg : ∀ y ∈ univ, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ M := fun y _ ↦ by
    have hn : ‖iteratedFDeriv ℝ 1 (fderiv ℝ φ) y‖ = ‖iteratedFDeriv ℝ 2 φ y‖ :=
      norm_iteratedFDeriv_fderiv
    rw [norm_iteratedFDeriv_one] at hn; exact hn ▸ hbdd y
  have hbd : ∀ θ ∈ Icc (0 : ℝ) 1, ‖g' θ‖ ≤ 2 * M * ‖z‖ ^ 2 := fun θ hθ ↦ by
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hfd_diff.differentiableAt) hseg (mem_univ (x - θ • z)) (mem_univ (x + θ • z))
    have hdist : ‖(x + θ • z) - (x - θ • z)‖ ≤ 2 * ‖z‖ := by
      have heq : (x + θ • z) - (x - θ • z) = (2 * θ) • z := by
        calc (x + θ • z) - (x - θ • z) = θ • z + θ • z := by abel
          _ = (2 * θ) • z := by rw [← add_smul]; ring_nf
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [hθ.1])]
      nlinarith [hθ.2, norm_nonneg z]
    calc ‖g' θ‖ ≤ ‖fderiv ℝ φ (x + θ • z) - fderiv ℝ φ (x - θ • z)‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm _ z
      _ ≤ (M * (2 * ‖z‖)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right
            (hmv.trans (mul_le_mul_of_nonneg_left hdist hM)) (norm_nonneg z)
      _ = 2 * M * ‖z‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun θ _ ↦ (hdiff θ).hasDerivWithinAt) hbd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]; ring
  simpa [hg0, g, Real.norm_eq_abs] using hmvt

end Helpers

/-! ### Symmetrized Representation, Slice Integrability, and Spatial Principal Value -/

section SymmetrizedRepresentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Joint symmetrized integrability**: if `0 < s < 1`, `s < α`, `u` is locally parabolically
Hölder of order `α` on `U` and belongs to `MemSlowlyIncreasing s`, then at every `p ∈ U` the
symmetrized difference integrand against `masterKernel` is jointly Bochner integrable on
`E × (-∞, p.2)`. -/
theorem integrableOn_symm_masterKernel {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {U : Set (E × ℝ)} {u : E × ℝ → ℝ} (hu_loc : ParabolicHolder.IsLocalParabolicHolder α U u)
    (hu_slow : MemSlowlyIncreasing s u) {p : E × ℝ} (hp : p ∈ U) :
    IntegrableOn
      (fun q : E × ℝ ↦
        ((2 * u p - u (p.1 + q.1, q.2) - u (p.1 - q.1, q.2)) / 2) *
          masterKernel s (p.2 - q.2) q.1)
      (Set.univ ×ˢ Set.Iio p.2) volume := by
  obtain ⟨r, hr, C, hC₀, _, ht, hxx⟩ := hu_loc.exists_backward_cylinder_bounds hp
  set β : ℝ := min α 1
  have hsβ : s < β := lt_min hα hs₁
  have hβ₀ : 0 < β := hs₀.trans hsβ
  set Qloc : Set (E × ℝ) := Metric.ball (0 : E) r ×ˢ Set.Ico (p.2 - r ^ 2) p.2
  set Qext : Set (E × ℝ) :=
    (Set.univ ×ˢ Set.Iio p.2) \ (Metric.ball (0 : E) r ×ˢ Set.Icc (p.2 - r ^ 2) p.2)
  have hm_loc : MeasurableSet Qloc := measurableSet_ball.prod measurableSet_Ico
  have hm_ext : MeasurableSet Qext :=
    (MeasurableSet.univ.prod measurableSet_Iio).diff (measurableSet_ball.prod measurableSet_Icc)
  have hmeas_past := aestronglyMeasurable_symm_masterKernel s
    hu_slow.locallyIntegrable.aestronglyMeasurable p
  have hint_loc : IntegrableOn
      (fun q : E × ℝ ↦
        ((2 * u p - u (p.1 + q.1, q.2) - u (p.1 - q.1, q.2)) / 2) *
          masterKernel s (p.2 - q.2) q.1)
      Qloc volume := by
    have hdom := (integrableOn_rpow_add_norm_rpow_masterKernel_Ico (E := E) s hsβ hβ₀ p.2
      (sq_pos_of_pos hr) hC₀ (by positivity : 0 ≤ C / 2)).mono_set
      (prod_mono (subset_univ (Metric.ball (0 : E) r)) Subset.rfl)
    refine hdom.mono'
      (hmeas_past.mono_set (prod_mono (subset_univ (Metric.ball (0 : E) r)) Ico_subset_Iio_self))
      ((ae_restrict_iff' hm_loc).mpr (Filter.Eventually.of_forall fun q hq ↦ ?_))
    have hz : ‖q.1‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hq.1
    have hτ_Icc : q.2 ∈ Set.Icc (p.2 - r ^ 2) p.2 := ⟨hq.2.1, hq.2.2.le⟩
    have hδ : 0 < p.2 - q.2 := sub_pos.mpr hq.2.2
    have h1 := ht p.1 (Metric.mem_ball_self hr) q.2 hτ_Icc
    have h2 := hxx q.1 hz q.2 hτ_Icc
    rw [Real.norm_eq_abs, Prod.mk.eta] at h1
    rw [Real.norm_eq_abs, two_smul, ← two_mul] at h2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (masterKernel_pos hδ q.1)]
    refine mul_le_mul_of_nonneg_right ?_ (masterKernel_nonneg hδ.le q.1)
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, div_le_iff₀ two_pos, abs_le]
    obtain ⟨h1l, h1u⟩ := abs_le.mp h1
    obtain ⟨h2l, h2u⟩ := abs_le.mp h2
    exact ⟨by linarith, by linarith⟩
  set Qext_p : Set (E × ℝ) :=
    (Set.univ ×ˢ Set.Iio p.2) \ (Metric.ball p.1 r ×ˢ Set.Icc (p.2 - r ^ 2) p.2)
  have hext_u := hu_slow.integrableOn_exterior_cylinder hs₀ p hr
  have hint_const : IntegrableOn
      (fun q : E × ℝ ↦ u p * masterKernel s (p.2 - q.2) q.1) Qext volume :=
    ((MemSlowlyIncreasing.const hs₀ (u p)).integrableOn_exterior_cylinder
      hs₀ ((0 : E), p.2) hr).congr_fun
      (fun q _ ↦ by dsimp only; rw [zero_sub, masterKernel_neg]) hm_ext
  have hint_pos : IntegrableOn
      (fun q : E × ℝ ↦ u (p.1 + q.1, q.2) * masterKernel s (p.2 - q.2) q.1) Qext volume := by
    let Φpos : E × ℝ ≃ₜ E × ℝ := (Homeomorph.addLeft p.1).prodCongr (Homeomorph.refl ℝ)
    have hmp : MeasurePreserving Φpos volume volume :=
      (measurePreserving_add_left volume p.1).prod (MeasurePreserving.id volume)
    have hpre : Φpos ⁻¹' Qext_p = Qext := by
      ext q; change (p.1 + q.1, q.2) ∈ Qext_p ↔ q ∈ Qext
      simp [Qext_p, Qext, Metric.mem_ball, dist_eq_norm]
    have hcomp := hpre ▸ (hmp.integrableOn_comp_preimage Φpos.measurableEmbedding).mpr hext_u
    exact hcomp.congr_fun (fun q _ ↦ by
      change u (p.1 + q.1, q.2) * masterKernel s (p.2 - q.2) (p.1 - (p.1 + q.1)) = _
      rw [sub_add_cancel_left, masterKernel_neg]) hm_ext
  have hint_neg : IntegrableOn
      (fun q : E × ℝ ↦ u (p.1 - q.1, q.2) * masterKernel s (p.2 - q.2) q.1) Qext volume := by
    let φx : E ≃ₜ E := (Homeomorph.neg E).trans (Homeomorph.addLeft p.1)
    let Φneg : E × ℝ ≃ₜ E × ℝ := φx.prodCongr (Homeomorph.refl ℝ)
    have hφx : ∀ z : E, φx z = p.1 - z := fun z ↦ (sub_eq_add_neg p.1 z).symm
    have hmp : MeasurePreserving Φneg volume volume :=
      ((measurePreserving_add_left volume p.1).comp
        (Measure.measurePreserving_neg volume)).prod (MeasurePreserving.id volume)
    have hpre : Φneg ⁻¹' Qext_p = Qext := by
      ext q; change (φx q.1, q.2) ∈ Qext_p ↔ q ∈ Qext
      simp [hφx, Qext_p, Qext, Metric.mem_ball, dist_eq_norm]
    have hcomp := hpre ▸ (hmp.integrableOn_comp_preimage Φneg.measurableEmbedding).mpr hext_u
    exact hcomp.congr_fun (fun q _ ↦ by
      change u (φx q.1, q.2) * masterKernel s (p.2 - q.2) (p.1 - φx q.1) = _
      rw [hφx, sub_sub_cancel]) hm_ext
  have hint_ext : IntegrableOn
      (fun q : E × ℝ ↦
        ((2 * u p - u (p.1 + q.1, q.2) - u (p.1 - q.1, q.2)) / 2) *
          masterKernel s (p.2 - q.2) q.1)
      Qext volume :=
    ((hint_const.sub (hint_pos.const_mul (1 / 2))).sub (hint_neg.const_mul (1 / 2))).congr_fun
      (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) hm_ext
  refine (hint_loc.union hint_ext).mono_set fun q hq ↦ ?_
  by_cases hcyl : q ∈ Metric.ball (0 : E) r ×ˢ Set.Icc (p.2 - r ^ 2) p.2
  · exact Or.inl ⟨hcyl.1, ⟨hcyl.2.1, hq.2⟩⟩
  · exact Or.inr ⟨hq, hcyl⟩

/-- **Almost-everywhere spatial slice integrability**: for `s > 0`, if `u` is locally
parabolically Hölder on `U` and belongs to `MemSlowlyIncreasing s`, then for almost every
`τ < p.2` (`p ∈ U`) the spatial slice
`y ↦ (u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y)` is Bochner integrable on `E`. -/
theorem ae_integrable_masterOperator_slice {s α : ℝ} (hs₀ : 0 < s)
    {U : Set (E × ℝ)} {u : E × ℝ → ℝ} (hu_loc : ParabolicHolder.IsLocalParabolicHolder α U u)
    (hu_slow : MemSlowlyIncreasing s u) {p : E × ℝ} (hp : p ∈ U) :
    ∀ᵐ τ ∂(volume.restrict (Set.Iio p.2)),
      Integrable (fun y : E ↦ (u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y)) volume := by
  obtain ⟨_, hloc⟩ := ParabolicHolder.isLocalParabolicHolder_iff.mp hu_loc
  obtain ⟨R, hR, a, ha, b, hb, -, -, hQ⟩ := hloc p hp
  have hQ_cont : ContinuousOn u (Metric.ball p.1 R ×ˢ Set.Icc a b) := hQ.continuousOn_ball_Icc
  obtain ⟨r₀, hr₀, C, _, hbdd, -, -⟩ := hu_loc.exists_backward_cylinder_bounds hp
  let r : ℝ := min r₀ (min R (Real.sqrt (p.2 - a)))
  have hr : 0 < r := lt_min hr₀ (lt_min hR (Real.sqrt_pos.mpr (sub_pos.mpr ha)))
  have hr_r₀ : r ≤ r₀ := min_le_left _ _
  have hr_R : r ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have hr_sq_le : r ^ 2 ≤ p.2 - a :=
    (pow_le_pow_left₀ hr.le ((min_le_right _ _).trans (min_le_right _ _)) 2).trans_eq
      (Real.sq_sqrt (sub_pos.mpr ha).le)
  set Ext : Set (E × ℝ) :=
    (Set.univ ×ˢ Set.Iio p.2) \ (Metric.ball p.1 r ×ˢ Set.Icc (p.2 - r ^ 2) p.2)
  have hmExt : MeasurableSet Ext :=
    (MeasurableSet.univ.prod measurableSet_Iio).diff (measurableSet_ball.prod measurableSet_Icc)
  set F : E × ℝ → ℝ := fun q ↦ (u p - u q) * masterKernel s (p.2 - q.2) (p.1 - q.1)
  have hF_ind : Integrable (Ext.indicator F) ((volume : Measure E).prod (volume : Measure ℝ)) :=
    (integrable_indicator_iff hmExt).mpr
      (((MemSlowlyIncreasing.const hs₀ (u p)).sub hu_slow).integrableOn_exterior_cylinder
        hs₀ p hr)
  have hae_ne : ∀ᵐ τ ∂(volume : Measure ℝ), τ ≠ p.2 - r ^ 2 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae (hF_ind.prod_left_ae.and hae_ne),
    self_mem_ae_restrict measurableSet_Iio] with τ ⟨hτ_ext, hτ_ne⟩ hτ_lt
  rcases lt_or_gt_of_ne hτ_ne with hτ_far | hτ_near
  · refine hτ_ext.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    have hmem : (y, τ) ∈ Ext := ⟨⟨trivial, hτ_lt⟩, fun hcyl ↦ by linarith [hcyl.2.1]⟩
    exact Set.indicator_of_mem hmem F
  · have hδ : 0 < p.2 - τ := sub_pos.mpr hτ_lt
    rw [← integrableOn_univ, ← union_compl_self (Metric.ball p.1 r)]
    refine IntegrableOn.union ?_ ?_
    · have hk : Integrable (fun y : E ↦ masterKernel s (p.2 - τ) (p.1 - y)) volume := by
        have hmp : MeasurePreserving (fun y : E ↦ p.1 - y) volume volume := by
          rw [funext (sub_eq_add_neg p.1)]
          exact (measurePreserving_add_left volume p.1).comp
            (Measure.measurePreserving_neg volume)
        exact hmp.integrable_comp_of_integrable (integrable_masterKernel s hδ)
      have hcont_ball : ContinuousOn (fun y : E ↦ F (y, τ)) (Metric.ball p.1 r) :=
        (continuousOn_const.sub (hQ_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun y hy ↦ ⟨Metric.ball_subset_ball hr_R hy, ⟨by linarith, hτ_lt.le.trans hb⟩⟩)).mul
          ((continuous_masterKernel s (p.2 - τ)).comp
            (continuous_const.sub continuous_id)).continuousOn
      refine ((hk.const_mul (|u p| + C)).integrableOn).mono'
        (hcont_ball.aestronglyMeasurable measurableSet_ball)
        ((ae_restrict_iff' measurableSet_ball).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_))
      have hsq : r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hr.le hr_r₀ 2
      have hub : |u (y, τ)| ≤ C := by
        simpa [Real.norm_eq_abs] using
          hbdd y (Metric.ball_subset_ball hr_r₀ hy) τ ⟨by linarith, hτ_lt.le⟩
      change ‖(u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y)‖ ≤
        (|u p| + C) * masterKernel s (p.2 - τ) (p.1 - y)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (masterKernel_pos hδ (p.1 - y))]
      exact mul_le_mul_of_nonneg_right (by linarith [abs_sub (u p) (u (y, τ))])
        (masterKernel_nonneg hδ.le _)
    · refine hτ_ext.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_ball.compl
      have hmem : (y, τ) ∈ Ext := ⟨⟨trivial, hτ_lt⟩, fun hcyl ↦ hy hcyl.1⟩
      exact Set.indicator_of_mem hmem F

/-- **Spatial slice symmetrization**: whenever a spatial slice
`y ↦ (u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y)` is Bochner integrable on `E`, its
integral equals the symmetric second-difference integral over `z ∈ E`. -/
theorem integral_masterOperator_slice_eq_symm (s : ℝ) {u : E × ℝ → ℝ} (p : E × ℝ) {τ : ℝ}
    (hint : Integrable (fun y : E ↦ (u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y))
      volume) :
    (∫ y : E, (u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y)) =
      ∫ z : E,
        ((2 * u p - u (p.1 + z, τ) - u (p.1 - z, τ)) / 2) * masterKernel s (p.2 - τ) z := by
  set f : E → ℝ := fun y ↦ (u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y)
  have hpt : ∀ z : E, ((2 * u p - u (p.1 + z, τ) - u (p.1 - z, τ)) / 2) *
      masterKernel s (p.2 - τ) z = (1 / 2 : ℝ) * f (p.1 + z) + (1 / 2 : ℝ) * f (p.1 - z) := by
    intro z; simp only [f, sub_add_cancel_left, masterKernel_neg, sub_sub_cancel]; ring
  simp_rw [hpt]
  rw [integral_add ((hint.comp_add_left p.1).const_mul _) ((hint.comp_sub_left p.1).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_add_left_eq_self (μ := (volume : Measure E)) f p.1,
    integral_sub_left_eq_self f volume p.1]
  ring

/-- **Outer `τ`-slice integrability**: for `0 < s < 1`, `s < α`,
`u ∈ IsLocalParabolicHolder α U ∩ MemSlowlyIncreasing s`, and `p ∈ U`, the spatial slice integral
function `τ ↦ ∫ y : E, (u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y)` is Bochner
integrable on `(-∞, p.2)`. -/
theorem integrableOn_masterOperator_slices {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {U : Set (E × ℝ)} {u : E × ℝ → ℝ} (hu_loc : ParabolicHolder.IsLocalParabolicHolder α U u)
    (hu_slow : MemSlowlyIncreasing s u) {p : E × ℝ} (hp : p ∈ U) :
    IntegrableOn
      (fun τ : ℝ ↦ ∫ y : E, (u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y))
      (Set.Iio p.2) volume := by
  have hjoint := integrableOn_symm_masterKernel hs₀ hs₁ hα hu_loc hu_slow hp
  rw [IntegrableOn, ← prod_restrict_univ_left] at hjoint
  refine hjoint.integral_prod_right.congr ?_
  filter_upwards [ae_integrable_masterOperator_slice hs₀ hu_loc hu_slow hp] with τ hτ
  exact (integral_masterOperator_slice_eq_symm s p hτ).symm

/-- **Symmetrized joint integral representation of `masterOperator`**: for `0 < s < 1`, `s < α`,
`u ∈ IsLocalParabolicHolder α U ∩ MemSlowlyIncreasing s`, and `p ∈ U`, `masterOperator s u p`
equals `masterConst (Module.finrank ℝ E) s` times the joint Bochner integral of the symmetrized
difference kernel over `E × (-∞, p.2)`. -/
theorem masterOperator_eq_symm_integral {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {U : Set (E × ℝ)} {u : E × ℝ → ℝ} (hu_loc : ParabolicHolder.IsLocalParabolicHolder α U u)
    (hu_slow : MemSlowlyIncreasing s u) {p : E × ℝ} (hp : p ∈ U) :
    masterOperator s u p =
      masterConst (Module.finrank ℝ E) s *
        ∫ q : E × ℝ in Set.univ ×ˢ Set.Iio p.2,
          ((2 * u p - u (p.1 + q.1, q.2) - u (p.1 - q.1, q.2)) / 2) *
            masterKernel s (p.2 - q.2) q.1 := by
  rw [masterOperator_apply]; congr 1
  have hprod : Integrable
      (fun q : E × ℝ ↦
        ((2 * u p - u (p.1 + q.1, q.2) - u (p.1 - q.1, q.2)) / 2) *
          masterKernel s (p.2 - q.2) q.1)
      ((volume : Measure E).prod (volume.restrict (Set.Iio p.2))) := by
    rw [prod_restrict_univ_left]
    exact integrableOn_symm_masterKernel hs₀ hs₁ hα hu_loc hu_slow hp
  have hfub := integral_prod_symm _ hprod
  rw [prod_restrict_univ_left] at hfub; rw [hfub]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_masterOperator_slice hs₀ hu_loc hu_slow hp] with τ hτ
  exact integral_masterOperator_slice_eq_symm s p hτ

/-- **Spatial Cauchy principal value convergence**: over a nontrivial space `E`, for `0 < s < 1`,
`s < α`, `u ∈ IsLocalParabolicHolder α U ∩ MemSlowlyIncreasing s`, and `p ∈ U`, the spatial
principal value integrals over `(Metric.ball p.1 ε)ᶜ` converge to `masterOperator s u p` as
`ε → 0⁺`. -/
theorem tendsto_spatial_pv_masterOperator [Nontrivial E] {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hα : s < α) {U : Set (E × ℝ)} {u : E × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α U u)
    (hu_slow : MemSlowlyIncreasing s u) {p : E × ℝ} (hp : p ∈ U) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        masterConst (Module.finrank ℝ E) s *
          ∫ τ in Set.Iio p.2, ∫ y in (Metric.ball p.1 ε)ᶜ,
            (u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (masterOperator s u p)) := by
  set Fsymm : E × ℝ → ℝ := fun q ↦
    ((2 * u p - u (p.1 + q.1, q.2) - u (p.1 - q.1, q.2)) / 2) *
      masterKernel s (p.2 - q.2) q.1
  have hjoint : IntegrableOn Fsymm (Set.univ ×ˢ Set.Iio p.2) volume :=
    integrableOn_symm_masterKernel hs₀ hs₁ hα hu_loc hu_slow hp
  rw [masterOperator_eq_symm_integral hs₀ hs₁ hα hu_loc hu_slow hp]
  refine Filter.Tendsto.const_mul _ ?_
  have htrunc_eq : ∀ ε : ℝ,
      (∫ τ in Set.Iio p.2, ∫ y in (Metric.ball p.1 ε)ᶜ,
        (u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y)) =
      ∫ q in Set.univ ×ˢ Set.Iio p.2,
        ((Metric.ball (0 : E) ε)ᶜ ×ˢ Set.univ).indicator Fsymm q := fun ε ↦ by
    have hind_joint : Integrable
        (((Metric.ball (0 : E) ε)ᶜ ×ˢ (Set.univ : Set ℝ)).indicator Fsymm)
        ((volume : Measure E).prod (volume.restrict (Set.Iio p.2))) := by
      rw [prod_restrict_univ_left]
      exact hjoint.indicator (measurableSet_ball.compl.prod MeasurableSet.univ)
    have hfub := integral_prod_symm _ hind_joint
    rw [prod_restrict_univ_left] at hfub; rw [hfub]
    refine integral_congr_ae ?_
    filter_upwards [ae_integrable_masterOperator_slice hs₀ hu_loc hu_slow hp] with τ hτ
    set f : E → ℝ := fun y ↦ (u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y)
    have hf_ind : Integrable ((Metric.ball p.1 ε)ᶜ.indicator f) volume :=
      hτ.indicator measurableSet_ball.compl
    have hpt : ∀ z : E,
        ((Metric.ball (0 : E) ε)ᶜ ×ˢ (Set.univ : Set ℝ)).indicator Fsymm (z, τ) =
          (1 / 2 : ℝ) * (Metric.ball p.1 ε)ᶜ.indicator f (p.1 + z) +
          (1 / 2 : ℝ) * (Metric.ball p.1 ε)ᶜ.indicator f (p.1 - z) := fun z ↦ by
      by_cases hz : z ∈ (Metric.ball (0 : E) ε)ᶜ
      · have hz_pos : p.1 + z ∈ (Metric.ball p.1 ε)ᶜ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hz_neg : p.1 - z ∈ (Metric.ball p.1 ε)ᶜ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hmem : (z, τ) ∈ (Metric.ball (0 : E) ε)ᶜ ×ˢ (Set.univ : Set ℝ) := ⟨hz, trivial⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hz_pos, Set.indicator_of_mem hz_neg]
        simp only [Fsymm, f, sub_add_cancel_left, masterKernel_neg, sub_sub_cancel]; ring
      · have hz_pos : p.1 + z ∉ (Metric.ball p.1 ε)ᶜ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hz_neg : p.1 - z ∉ (Metric.ball p.1 ε)ᶜ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hmem : (z, τ) ∉ (Metric.ball (0 : E) ε)ᶜ ×ˢ (Set.univ : Set ℝ) := fun h ↦ hz h.1
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hz_pos,
          Set.indicator_of_notMem hz_neg]; ring
    simp_rw [hpt]
    rw [← integral_indicator measurableSet_ball.compl,
      integral_add ((hf_ind.comp_add_left p.1).const_mul _)
        ((hf_ind.comp_sub_left p.1).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add_left_eq_self (μ := (volume : Measure E)) _ p.1,
      integral_sub_left_eq_self _ volume p.1]
    ring
  simp_rw [htrunc_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun q ↦ ‖Fsymm q‖)
    (Filter.Eventually.of_forall fun ε ↦
      hjoint.aestronglyMeasurable.indicator (measurableSet_ball.compl.prod MeasurableSet.univ))
    (Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun q ↦
      norm_indicator_le_norm_self _ q) hjoint.norm ?_
  have hz_ne : ∀ᵐ q : E × ℝ ∂(volume.restrict (Set.univ ×ˢ Set.Iio p.2)), q.1 ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff, show {q : E × ℝ | ¬ q.1 ≠ 0} = ({0} : Set E) ×ˢ (Set.univ : Set ℝ) by ext q; simp]
    have hprod : (volume : Measure (E × ℝ)) = (volume : Measure E).prod (volume : Measure ℝ) :=
      rfl
    rw [hprod, Measure.prod_prod, measure_singleton (0 : E), zero_mul]
  filter_upwards [hz_ne] with q hq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hq)] with ε hε
  have hmem : q ∈ (Metric.ball (0 : E) ε)ᶜ ×ˢ (Set.univ : Set ℝ) :=
    ⟨by simp [Metric.mem_ball, dist_zero_right, hε.2.le], trivial⟩
  exact (Set.indicator_of_mem hmem Fsymm).symm

end SymmetrizedRepresentation

/-! ### Linearity and Constant-Shift Invariance -/

section Linearity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unconditional scalar homogeneity of `masterOperator s`. -/
theorem masterOperator_smul (s c : ℝ) (u : E × ℝ → ℝ) (p : E × ℝ) :
    masterOperator s (c • u) p = c * masterOperator s u p := by
  rw [masterOperator_apply, masterOperator_apply]
  have hinner : ∀ τ : ℝ,
      (∫ y : E, ((c • u) p - (c • u) (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y)) =
        c * ∫ y : E, (u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y) := fun τ ↦ by
    rw [show (fun y : E ↦ ((c • u) p - (c • u) (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y)) =
        fun y : E ↦ c * ((u p - u (y, τ)) * masterKernel s (p.2 - τ) (p.1 - y)) by
          ext y; simp only [Pi.smul_apply, smul_eq_mul]; ring,
      integral_const_mul]
  simp_rw [hinner]; rw [integral_const_mul]; ring

/-- Unconditional negation law for `masterOperator s`. -/
@[simp]
theorem masterOperator_neg (s : ℝ) (u : E × ℝ → ℝ) (p : E × ℝ) :
    masterOperator s (-u) p = -masterOperator s u p := by
  rw [show (-u : E × ℝ → ℝ) = (-1 : ℝ) • u by ext q; simp, masterOperator_smul, neg_one_mul]

/-- Unconditional invariance of `masterOperator s` under adding a constant. -/
@[simp]
theorem masterOperator_add_const (s : ℝ) (u : E × ℝ → ℝ) (c : ℝ) (p : E × ℝ) :
    masterOperator s (fun q ↦ u q + c) p = masterOperator s u p := by
  simp only [masterOperator_apply, add_sub_add_right_eq_sub]

/-- Unconditional invariance of `masterOperator s` under subtracting a constant. -/
@[simp]
theorem masterOperator_sub_const (s : ℝ) (u : E × ℝ → ℝ) (c : ℝ) (p : E × ℝ) :
    masterOperator s (fun q ↦ u q - c) p = masterOperator s u p := by
  simp only [masterOperator_apply, sub_sub_sub_cancel_right]

/-- Additivity of `masterOperator s` at `p ∈ U` for functions in
`IsLocalParabolicHolder α U ∩ MemSlowlyIncreasing s` (`0 < s < 1`, `s < α`). -/
theorem masterOperator_add {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {U : Set (E × ℝ)} {u v : E × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α U u)
    (hu_slow : MemSlowlyIncreasing s u)
    (hv_loc : ParabolicHolder.IsLocalParabolicHolder α U v)
    (hv_slow : MemSlowlyIncreasing s v) {p : E × ℝ} (hp : p ∈ U) :
    masterOperator s (u + v) p = masterOperator s u p + masterOperator s v p := by
  rw [masterOperator_eq_symm_integral hs₀ hs₁ hα (hu_loc.add hv_loc) (hu_slow.add hv_slow) hp,
    masterOperator_eq_symm_integral hs₀ hs₁ hα hu_loc hu_slow hp,
    masterOperator_eq_symm_integral hs₀ hs₁ hα hv_loc hv_slow hp, ← mul_add]
  congr 1
  rw [← integral_add (integrableOn_symm_masterKernel hs₀ hs₁ hα hu_loc hu_slow hp)
    (integrableOn_symm_masterKernel hs₀ hs₁ hα hv_loc hv_slow hp)]
  exact setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Iio) fun q _ ↦ by
    simp only [Pi.add_apply]; ring

/-- Subtractivity of `masterOperator s` at `p ∈ U` for functions in
`IsLocalParabolicHolder α U ∩ MemSlowlyIncreasing s` (`0 < s < 1`, `s < α`). -/
theorem masterOperator_sub {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {U : Set (E × ℝ)} {u v : E × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α U u)
    (hu_slow : MemSlowlyIncreasing s u)
    (hv_loc : ParabolicHolder.IsLocalParabolicHolder α U v)
    (hv_slow : MemSlowlyIncreasing s v) {p : E × ℝ} (hp : p ∈ U) :
    masterOperator s (u - v) p = masterOperator s u p - masterOperator s v p := by
  rw [sub_eq_add_neg, masterOperator_add hs₀ hs₁ hα hu_loc hu_slow hv_loc.neg hv_slow.neg hp,
    masterOperator_neg, sub_eq_add_neg]

end Linearity

/-! ### Global Past Maximum Positivity and Strong Maximum Principle -/

section MaximumPrinciple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unconditional nonnegativity of `masterOperator s u p` when `u` attains a global past maximum
at `p`. -/
theorem masterOperator_nonneg_of_past_max (s : ℝ) {u : E × ℝ → ℝ} {p : E × ℝ}
    (hmax : ∀ y : E, ∀ τ < p.2, u (y, τ) ≤ u p) :
    0 ≤ masterOperator s u p := by
  rw [masterOperator_apply]
  refine mul_nonneg (masterConst_nonneg _ _) (setIntegral_nonneg measurableSet_Iio fun τ hτ ↦ ?_)
  exact integral_nonneg fun y ↦
    mul_nonneg (sub_nonneg.mpr (hmax y τ hτ)) (masterKernel_nonneg (sub_pos.mpr hτ).le _)

/-- Unconditional nonpositivity of `masterOperator s u p` when `u` attains a global past minimum
at `p`. -/
theorem masterOperator_nonpos_of_past_min (s : ℝ) {u : E × ℝ → ℝ} {p : E × ℝ}
    (hmin : ∀ y : E, ∀ τ < p.2, u p ≤ u (y, τ)) :
    masterOperator s u p ≤ 0 := by
  have hnn := masterOperator_nonneg_of_past_max (u := -u) s fun y τ hτ ↦ neg_le_neg (hmin y τ hτ)
  rw [masterOperator_neg] at hnn; linarith

/-- **Strong past maximum principle (a.e. form)**: if `0 < s < 1`, `s < α`,
`u ∈ IsLocalParabolicHolder α U ∩ MemSlowlyIncreasing s`, `p ∈ U`, `u (y, τ) ≤ u p` for all
`y ∈ E` and `τ < p.2`, and `masterOperator s u p = 0`, then `u` equals `u p` almost everywhere on
`E × (-∞, p.2)`. -/
theorem ae_eq_on_past_of_masterOperator_eq_zero {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hα : s < α) {U : Set (E × ℝ)} {u : E × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α U u)
    (hu_slow : MemSlowlyIncreasing s u) {p : E × ℝ} (hp : p ∈ U)
    (hmax : ∀ y : E, ∀ τ < p.2, u (y, τ) ≤ u p)
    (hzero : masterOperator s u p = 0) :
    u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Iio p.2)] (fun _ ↦ u p) := by
  set S : Set (E × ℝ) := Set.univ ×ˢ Set.Iio p.2
  have hmS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Iio
  set Fsymm : E × ℝ → ℝ := fun q ↦
    ((2 * u p - u (p.1 + q.1, q.2) - u (p.1 - q.1, q.2)) / 2) *
      masterKernel s (p.2 - q.2) q.1
  have hint : IntegrableOn Fsymm S volume :=
    integrableOn_symm_masterKernel hs₀ hs₁ hα hu_loc hu_slow hp
  have hrep := masterOperator_eq_symm_integral hs₀ hs₁ hα hu_loc hu_slow hp
  rw [hzero] at hrep
  have hint_zero : ∫ q in S, Fsymm q = 0 :=
    (mul_eq_zero.mp hrep.symm).resolve_left (masterConst_pos _ hs₀ hs₁).ne'
  have hnn : 0 ≤ᵐ[volume.restrict S] Fsymm :=
    (ae_restrict_iff' hmS).mpr (Filter.Eventually.of_forall fun q hq ↦
      mul_nonneg (by linarith [hmax (p.1 + q.1) q.2 hq.2, hmax (p.1 - q.1) q.2 hq.2])
        (masterKernel_nonneg (sub_pos.mpr hq.2).le q.1))
  have hae_symm : Fsymm =ᵐ[volume.restrict S] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hint_zero
  have hae_shift : (fun q : E × ℝ ↦ u (p.1 + q.1, q.2)) =ᵐ[volume.restrict S] (fun _ ↦ u p) := by
    filter_upwards [hae_symm, self_mem_ae_restrict hmS] with q hq0 hqS
    have hnum_zero := (mul_eq_zero.mp hq0).resolve_right
      (masterKernel_pos (sub_pos.mpr hqS.2) q.1).ne'
    linarith [hmax (p.1 + q.1) q.2 hqS.2, hmax (p.1 - q.1) q.2 hqS.2]
  let Φ : E × ℝ ≃ₜ E × ℝ := (Homeomorph.subRight p.1).prodCongr (Homeomorph.refl ℝ)
  have hpre : Φ ⁻¹' S = S := by ext q; simp [Φ, S]
  have hmp : MeasurePreserving Φ (volume.restrict S) (volume.restrict S) :=
    hpre ▸ ((measurePreserving_sub_right volume p.1).prod
      (MeasurePreserving.id volume)).restrict_preimage hmS
  have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp hae_shift
  rwa [show ((fun q : E × ℝ ↦ u (p.1 + q.1, q.2)) ∘ Φ) = u by ext q; simp [Φ],
    show ((fun _ : E × ℝ ↦ u p) ∘ Φ) = fun _ ↦ u p from rfl] at hcomp

/-- **Strong past maximum principle (pointwise open-set form)**: under the hypotheses of
`ae_eq_on_past_of_masterOperator_eq_zero`, if `V ⊆ E × (-∞, p.2)` is open and `u` is continuous on
`V`, then `u q = u p` for every `q ∈ V`. -/
theorem eq_on_past_of_masterOperator_eq_zero {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hα : s < α) {U V : Set (E × ℝ)} {u : E × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α U u)
    (hu_slow : MemSlowlyIncreasing s u) {p : E × ℝ} (hp : p ∈ U)
    (hmax : ∀ y : E, ∀ τ < p.2, u (y, τ) ≤ u p)
    (hzero : masterOperator s u p = 0)
    (hV_sub : V ⊆ Set.univ ×ˢ Set.Iio p.2) (hV_open : IsOpen V) (hu_cont : ContinuousOn u V) :
    ∀ q ∈ V, u q = u p := by
  have hae := ae_eq_on_past_of_masterOperator_eq_zero hs₀ hs₁ hα hu_loc hu_slow hp hmax hzero
  intro q₀ hq₀
  by_contra hne
  obtain ⟨δ₁, hδ₁, hball_V⟩ := Metric.isOpen_iff.mp hV_open q₀ hq₀
  obtain ⟨δ₂, hδ₂, hball_u⟩ := Metric.continuousAt_iff.mp
    (hu_cont.continuousAt (hV_open.mem_nhds hq₀)) _ (half_pos (dist_pos.mpr hne))
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hae_ball : u =ᵐ[volume.restrict (Metric.ball q₀ δ)] (fun _ ↦ u p) :=
    ae_restrict_of_ae_restrict_of_subset
      ((Metric.ball_subset_ball (min_le_left _ _)).trans (hball_V.trans hV_sub)) hae
  have hdisj : Metric.ball q₀ δ ⊆ {q : E × ℝ | u q ≠ u p} := fun q hq heq ↦ by
    have hlt := hball_u (Metric.ball_subset_ball (min_le_right _ _) hq)
    rw [heq, dist_comm] at hlt; linarith [dist_pos.mpr hne]
  have h0 : (volume.restrict (Metric.ball q₀ δ)) {q : E × ℝ | u q ≠ u p} = 0 := ae_iff.mp hae_ball
  rw [Measure.restrict_apply' measurableSet_ball, inter_eq_right.mpr hdisj] at h0
  exact (Metric.measure_ball_pos volume q₀ hδ).ne' h0

end MaximumPrinciple

/-! ### Quantitative Smooth Cutoff Estimate and Canonical Space-Time Bump -/

section CutoffBounds

/-- Explicit dimension- and `s`-dependent constant controlling `|masterOperator s η p|` for smooth
cutoffs `η` in spatial dimension `n`. -/
def cutoffBoundFactor (n : ℕ) (s : ℝ) : ℝ :=
  (2 / s + (1 + 8 * (2 : ℝ) ^ ((n : ℝ) / 2)) / (1 - s)) / |Real.Gamma (-s)|

theorem cutoffBoundFactor_def :
    cutoffBoundFactor = fun (n : ℕ) (s : ℝ) ↦
      (2 / s + (1 + 8 * (2 : ℝ) ^ ((n : ℝ) / 2)) / (1 - s)) / |Real.Gamma (-s)| := by rfl

@[simp, grind =]
theorem cutoffBoundFactor_apply (n : ℕ) (s : ℝ) :
    cutoffBoundFactor n s =
      (2 / s + (1 + 8 * (2 : ℝ) ^ ((n : ℝ) / 2)) / (1 - s)) / |Real.Gamma (-s)| := by rfl

/-- Strict positivity of `cutoffBoundFactor n s` for `n : ℕ` and `s ∈ (0, 1)`. -/
theorem cutoffBoundFactor_pos (n : ℕ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < cutoffBoundFactor n s := by
  rw [cutoffBoundFactor_apply]
  have hrec : Real.Gamma (1 - s) = -s * Real.Gamma (-s) := by
    simpa [sub_eq_add_neg, add_comm] using Real.Gamma_add_one (neg_ne_zero.mpr hs₀.ne')
  have hg_pos : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)
  have habs_pos : 0 < |Real.Gamma (-s)| :=
    abs_pos.mpr fun h0 ↦ by rw [h0, mul_zero] at hrec; linarith
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  positivity

section CutoffSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integral_norm_sq_mul_masterKernel_le (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ z : E, ‖z‖ ^ 2 * masterKernel s δ z ≤
      8 * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * δ ^ (-s) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := n / 2 + 1 + s
  have h2δ : 0 < 2 * δ := by positivity
  have hint_lhs : Integrable (fun z : E ↦ ‖z‖ ^ 2 * masterKernel s δ z) volume := by
    simpa [Real.rpow_two] using integrable_norm_rpow_mul_masterKernel (E := E) s zero_le_two hδ
  have hint_rhs := (integrable_masterKernel (E := E) s h2δ).const_mul (8 * δ * (2 : ℝ) ^ α)
  have hpt : ∀ z : E, ‖z‖ ^ 2 * masterKernel s δ z ≤
      (8 * δ * (2 : ℝ) ^ α) * masterKernel s (2 * δ) z := fun z ↦ by
    set u : ℝ := ‖z‖ ^ 2 / (8 * δ)
    have hz_sq : ‖z‖ ^ 2 = 8 * δ * u := by simp only [u]; field_simp [hδ.ne']
    have hexp_split : Real.exp (-‖z‖ ^ 2 / (4 * δ)) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; simp only [u]; ring
    have hue : u * Real.exp (-u) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
      linarith [Real.add_one_le_exp u]
    have hnum : ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / (4 * δ)) ≤
        8 * δ * Real.exp (-‖z‖ ^ 2 / (4 * (2 * δ))) := by
      calc ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / (4 * δ))
          = 8 * δ * (u * Real.exp (-u)) * Real.exp (-u) := by rw [hexp_split, hz_sq]; ring
        _ ≤ 8 * δ * 1 * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hue (by positivity))
              (Real.exp_nonneg _)
        _ = 8 * δ * Real.exp (-‖z‖ ^ 2 / (4 * (2 * δ))) := by
            rw [mul_one]; congr 2; simp only [u]; ring
    rw [masterKernel_apply, masterKernel_apply]
    have hδ_pos : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
    have h2_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
    calc ‖z‖ ^ 2 * (Real.exp (-‖z‖ ^ 2 / (4 * δ)) / δ ^ α)
        = (‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / (4 * δ))) / δ ^ α := by ring
      _ ≤ (8 * δ * Real.exp (-‖z‖ ^ 2 / (4 * (2 * δ)))) / δ ^ α :=
          div_le_div_of_nonneg_right hnum hδ_pos.le
      _ = (8 * δ * (2 : ℝ) ^ α) * (Real.exp (-‖z‖ ^ 2 / (4 * (2 * δ))) / (2 * δ) ^ α) := by
          rw [Real.mul_rpow zero_le_two hδ.le]; field_simp [hδ_pos.ne', h2_pos.ne']
  calc (∫ z : E, ‖z‖ ^ 2 * masterKernel s δ z)
      ≤ ∫ z : E, (8 * δ * (2 : ℝ) ^ α) * masterKernel s (2 * δ) z :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (8 * δ * (2 : ℝ) ^ α) * ((4 * Real.pi) ^ (n / 2) * (2 * δ) ^ (-(1 + s))) := by
        rw [integral_const_mul, integral_masterKernel s h2δ]
    _ = 8 * (2 : ℝ) ^ (n / 2) * (4 * Real.pi) ^ (n / 2) * δ ^ (-s) := by
        rw [Real.mul_rpow zero_le_two hδ.le]
        have h2_cancel : (2 : ℝ) ^ α * (2 : ℝ) ^ (-(1 + s)) = (2 : ℝ) ^ (n / 2) := by
          rw [← Real.rpow_add two_pos]; congr 1; simp only [α]; ring
        have hδ_cancel : δ * δ ^ (-(1 + s)) = δ ^ (-s) := by
          calc δ * δ ^ (-(1 + s)) = δ ^ (1 : ℝ) * δ ^ (-(1 + s)) := by rw [Real.rpow_one]
            _ = δ ^ (-s) := by rw [← Real.rpow_add hδ]; congr 1; ring
        calc 8 * δ * (2 : ℝ) ^ α * ((4 * Real.pi) ^ (n / 2) * ((2 : ℝ) ^ (-(1 + s)) *
              δ ^ (-(1 + s))))
            = 8 * ((2 : ℝ) ^ α * (2 : ℝ) ^ (-(1 + s))) * (4 * Real.pi) ^ (n / 2) *
                (δ * δ ^ (-(1 + s))) := by ring
          _ = 8 * (2 : ℝ) ^ (n / 2) * (4 * Real.pi) ^ (n / 2) * δ ^ (-s) := by
              rw [h2_cancel, hδ_cancel]

/-- **Quantitative `C^{2, 1}` cutoff bound**: for `s ∈ (0, 1)` and any smooth function
`η : E × ℝ → ℝ` supported inside `Metric.ball 0 1 ×ˢ Set.Ioo (-1) 1` with global bounds
`|η| ≤ M₀`, `|∂_t η| ≤ Mt`, and `‖D_x^2 η‖ ≤ Mxx`, one has
`|masterOperator s η p| ≤ cutoffBoundFactor (Module.finrank ℝ E) s * (M₀ + Mt + Mxx)` at every
point `p ∈ E × ℝ`. -/
theorem abs_masterOperator_cutoff_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {η : E × ℝ → ℝ}
    (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_supp : Function.support η ⊆ Metric.ball (0 : E) 1 ×ˢ Set.Ioo (-1) 1)
    {M₀ Mt Mxx : ℝ} (hM₀ : 0 ≤ M₀) (hMt : 0 ≤ Mt) (hMxx : 0 ≤ Mxx)
    (hb₀ : ∀ q : E × ℝ, |η q| ≤ M₀)
    (hbt : ∀ q : E × ℝ, |deriv (fun τ ↦ η (q.1, τ)) q.2| ≤ Mt)
    (hbxx : ∀ q : E × ℝ, ‖iteratedFDeriv ℝ 2 (fun y ↦ η (y, q.2)) q.1‖ ≤ Mxx)
    (p : E × ℝ) :
    |masterOperator s η p| ≤
      cutoffBoundFactor (Module.finrank ℝ E) s * (M₀ + Mt + Mxx) := by
  set n : ℕ := Module.finrank ℝ E
  have hη_loc : ParabolicHolder.IsLocalParabolicHolder 1 Set.univ η :=
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one hη_smooth
  have hη_slow : MemSlowlyIncreasing s η :=
    MemSlowlyIncreasing.of_hasCompactSupport hη_smooth.continuous
      (HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall (0 : E) 1).prod isCompact_Icc)
        (hη_supp.trans (prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self)))
  set Fsymm : E × ℝ → ℝ := fun q ↦
    ((2 * η p - η (p.1 + q.1, q.2) - η (p.1 - q.1, q.2)) / 2) *
      masterKernel s (p.2 - q.2) q.1
  have hjoint : IntegrableOn Fsymm (Set.univ ×ˢ Set.Iio p.2) volume :=
    integrableOn_symm_masterKernel hs₀ hs₁ hs₁ hη_loc hη_slow (mem_univ p)
  have hjoint_abs : IntegrableOn (fun q ↦ |Fsymm q|) (Set.univ ×ˢ Set.Iio p.2) volume :=
    hjoint.norm
  rw [masterOperator_eq_symm_integral hs₀ hs₁ hs₁ hη_loc hη_slow (mem_univ p),
    abs_mul, abs_of_nonneg (masterConst_nonneg n s)]
  set Afar : Set (E × ℝ) := Set.univ ×ˢ Set.Iio (p.2 - 1)
  set Anear : Set (E × ℝ) := Set.univ ×ˢ Set.Ico (p.2 - 1) p.2
  have hm_far : MeasurableSet Afar := MeasurableSet.univ.prod measurableSet_Iio
  have hm_near : MeasurableSet Anear := MeasurableSet.univ.prod measurableSet_Ico
  have hpart : Afar ∪ Anear = Set.univ ×ˢ Set.Iio p.2 := by
    ext q; simp only [Afar, Anear, mem_union, mem_prod, mem_univ, true_and, mem_Iio, mem_Ico]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) And.right,
      fun h ↦ (lt_or_ge q.2 (p.2 - 1)).imp id fun hge ↦ ⟨hge, h⟩⟩
  have hdisj : Disjoint Afar Anear :=
    Set.disjoint_left.mpr fun q h1 h2 ↦ not_lt_of_ge h2.2.1 h1.2
  have hsplit_int : ∫ q in Set.univ ×ˢ Set.Iio p.2, |Fsymm q| =
      (∫ q in Afar, |Fsymm q|) + (∫ q in Anear, |Fsymm q|) := by
    rw [← hpart]
    exact setIntegral_union hdisj hm_near
      (hjoint_abs.mono_set (hpart ▸ subset_union_left))
      (hjoint_abs.mono_set (hpart ▸ subset_union_right))
  have habs2 : |(2 : ℝ)| = 2 := by norm_num
  have hfar_le : ∫ q in Afar, |Fsymm q| ≤
      2 * M₀ * (4 * Real.pi) ^ ((n : ℝ) / 2) / s := by
    have hk_far : IntegrableOn (fun q : E × ℝ ↦ masterKernel s (p.2 - q.2) q.1) Afar volume := by
      have h0 := (MemSlowlyIncreasing.const hs₀ (1 : ℝ)).integrableOn_Iio_sub_sq
        hs₀ ((0 : E), p.2) zero_lt_one
      rw [one_pow] at h0
      exact h0.congr_fun
        (fun q _ ↦ by dsimp only; rw [one_mul, zero_sub, masterKernel_neg]) hm_far
    have hmono : ∫ q in Afar, |Fsymm q| ≤
        ∫ q in Afar, (2 * M₀) * masterKernel s (p.2 - q.2) q.1 := by
      refine setIntegral_mono_on (hjoint_abs.mono_set (hpart ▸ subset_union_left))
        (hk_far.const_mul (2 * M₀)) hm_far fun q hq ↦ ?_
      have hq2 : q.2 < p.2 - 1 := hq.2
      have hδ : 0 < p.2 - q.2 := by linarith
      dsimp only [Fsymm]
      rw [abs_mul, abs_of_pos (masterKernel_pos hδ q.1)]
      refine mul_le_mul_of_nonneg_right ?_ (masterKernel_nonneg hδ.le q.1)
      rw [abs_div, habs2, div_le_iff₀ two_pos, abs_le]
      obtain ⟨h1l, h1u⟩ := abs_le.mp (hb₀ p)
      obtain ⟨h2l, h2u⟩ := abs_le.mp (hb₀ (p.1 + q.1, q.2))
      obtain ⟨h3l, h3u⟩ := abs_le.mp (hb₀ (p.1 - q.1, q.2))
      exact ⟨by linarith, by linarith⟩
    have hk_prod : Integrable (fun q : E × ℝ ↦ masterKernel s (p.2 - q.2) q.1)
        ((volume : Measure E).prod (volume.restrict (Set.Iio (p.2 - 1)))) := by
      rwa [prod_restrict_univ_left]
    have hfub := integral_prod_symm _ hk_prod
    rw [prod_restrict_univ_left] at hfub
    have heval_k : ∫ q in Afar, masterKernel s (p.2 - q.2) q.1 =
        (4 * Real.pi) ^ ((n : ℝ) / 2) / s := by
      rw [show Afar = Set.univ ×ˢ Set.Iio (p.2 - 1) from rfl, hfub,
        setIntegral_congr_fun measurableSet_Iio fun τ hτ ↦
          integral_masterKernel s (by linarith [mem_Iio.mp hτ]),
        integral_const_mul, setIntegral_subLeft_Iio p.2 1 (fun δ : ℝ ↦ δ ^ (-(1 + s))),
        integral_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1) zero_lt_one, Real.one_rpow]
      field_simp [hs₀.ne']; ring
    calc ∫ q in Afar, |Fsymm q|
        ≤ ∫ q in Afar, (2 * M₀) * masterKernel s (p.2 - q.2) q.1 := hmono
      _ = (2 * M₀) * ∫ q in Afar, masterKernel s (p.2 - q.2) q.1 := integral_const_mul _ _
      _ = 2 * M₀ * (4 * Real.pi) ^ ((n : ℝ) / 2) / s := by rw [heval_k]; ring
  have hnear_le : ∫ q in Anear, |Fsymm q| ≤
      (Mt + 8 * (2 : ℝ) ^ ((n : ℝ) / 2) * Mxx) * (4 * Real.pi) ^ ((n : ℝ) / 2) / (1 - s) := by
    have hdom_near : IntegrableOn
        (fun q : E × ℝ ↦ (Mt * (p.2 - q.2) + Mxx * ‖q.1‖ ^ 2) * masterKernel s (p.2 - q.2) q.1)
        Anear volume :=
      (integrableOn_rpow_add_norm_rpow_masterKernel_Ico (E := E) s hs₁ zero_lt_one
        p.2 zero_lt_one hMt hMxx).congr_fun
        (fun q _ ↦ by dsimp only; rw [Real.rpow_one, mul_one, Real.rpow_two]) hm_near
    have hmono_near : ∫ q in Anear, |Fsymm q| ≤
        ∫ q in Anear, (Mt * (p.2 - q.2) + Mxx * ‖q.1‖ ^ 2) *
          masterKernel s (p.2 - q.2) q.1 := by
      refine setIntegral_mono_on (hjoint_abs.mono_set (hpart ▸ subset_union_right))
        hdom_near hm_near fun q hq ↦ ?_
      have hδ : 0 < p.2 - q.2 := sub_pos.mpr hq.2.2
      dsimp only [Fsymm]
      rw [abs_mul, abs_of_pos (masterKernel_pos hδ q.1)]
      refine mul_le_mul_of_nonneg_right ?_ (masterKernel_nonneg hδ.le q.1)
      have ht_diff : Differentiable ℝ (fun τ : ℝ ↦ η (p.1, τ)) :=
        (hη_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      have ht_mvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun τ _ ↦ ht_diff.differentiableAt)
        (fun τ _ ↦ by simpa [Real.norm_eq_abs] using hbt (p.1, τ))
        (mem_univ q.2) (mem_univ p.2)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ, Prod.mk.eta] at ht_mvt
      have hx_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ η (y, q.2)) :=
        hη_smooth.comp (contDiff_id.prodMk contDiff_const)
      have hxx_est := abs_second_diff_le_of_iteratedFDeriv_two_le hx_smooth hMxx
        (fun y ↦ hbxx (y, q.2)) p.1 q.1
      rw [abs_div, habs2, div_le_iff₀ two_pos, abs_le]
      obtain ⟨htl, htu⟩ := abs_le.mp ht_mvt
      obtain ⟨hxxl, hxxu⟩ := abs_le.mp hxx_est
      exact ⟨by linarith, by linarith⟩
    have hdom_prod : Integrable
        (fun q : E × ℝ ↦ (Mt * (p.2 - q.2) + Mxx * ‖q.1‖ ^ 2) * masterKernel s (p.2 - q.2) q.1)
        ((volume : Measure E).prod (volume.restrict (Set.Ico (p.2 - 1) p.2))) := by
      rwa [prod_restrict_univ_left]
    have hfub_near := integral_prod_symm _ hdom_prod
    rw [prod_restrict_univ_left] at hfub_near
    have hslice_le : ∀ τ ∈ Set.Ico (p.2 - 1) p.2,
        (∫ z : E, (Mt * (p.2 - τ) + Mxx * ‖z‖ ^ 2) * masterKernel s (p.2 - τ) z) ≤
          ((Mt + 8 * (2 : ℝ) ^ ((n : ℝ) / 2) * Mxx) * (4 * Real.pi) ^ ((n : ℝ) / 2)) *
            (p.2 - τ) ^ (-s) := fun τ hτ ↦ by
      have hδ : 0 < p.2 - τ := sub_pos.mpr hτ.2
      have hi1 := (integrable_masterKernel (E := E) s hδ).const_mul (Mt * (p.2 - τ))
      have hi2 :
          Integrable (fun z : E ↦ Mxx * (‖z‖ ^ 2 * masterKernel s (p.2 - τ) z)) volume := by
        have h2 : Integrable (fun z : E ↦ ‖z‖ ^ 2 * masterKernel s (p.2 - τ) z) volume := by
          simpa [Real.rpow_two] using
            integrable_norm_rpow_mul_masterKernel (E := E) s zero_le_two hδ
        exact h2.const_mul Mxx
      rw [show (fun z : E ↦ (Mt * (p.2 - τ) + Mxx * ‖z‖ ^ 2) * masterKernel s (p.2 - τ) z) =
          fun z : E ↦ Mt * (p.2 - τ) * masterKernel s (p.2 - τ) z +
            Mxx * (‖z‖ ^ 2 * masterKernel s (p.2 - τ) z) by ext z; ring,
        integral_add hi1 hi2, integral_const_mul, integral_const_mul,
        integral_masterKernel s hδ]
      have hδ_pow : (p.2 - τ) * (p.2 - τ) ^ (-(1 + s)) = (p.2 - τ) ^ (-s) := by
        calc (p.2 - τ) * (p.2 - τ) ^ (-(1 + s))
            = (p.2 - τ) ^ (1 : ℝ) * (p.2 - τ) ^ (-(1 + s)) := by rw [Real.rpow_one]
          _ = (p.2 - τ) ^ (-s) := by rw [← Real.rpow_add hδ]; congr 1; ring
      have hterm1 : Mt * (p.2 - τ) * ((4 * Real.pi) ^ ((n : ℝ) / 2) * (p.2 - τ) ^ (-(1 + s))) =
          Mt * (4 * Real.pi) ^ ((n : ℝ) / 2) * (p.2 - τ) ^ (-s) := by
        calc Mt * (p.2 - τ) * ((4 * Real.pi) ^ ((n : ℝ) / 2) * (p.2 - τ) ^ (-(1 + s)))
            = Mt * (4 * Real.pi) ^ ((n : ℝ) / 2) * ((p.2 - τ) * (p.2 - τ) ^ (-(1 + s))) := by ring
          _ = Mt * (4 * Real.pi) ^ ((n : ℝ) / 2) * (p.2 - τ) ^ (-s) := by rw [hδ_pow]
      linarith [mul_le_mul_of_nonneg_left
        (integral_norm_sq_mul_masterKernel_le (E := E) s hδ) hMxx]
    have htime_eval : ∫ τ in Set.Ico (p.2 - 1) p.2, (p.2 - τ) ^ (-s) = 1 / (1 - s) := by
      rw [setIntegral_subLeft_Ico p.2 1 (fun δ : ℝ ↦ δ ^ (-s)),
        ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith : -1 < -s)),
        Real.one_rpow, Real.zero_rpow (by linarith : -s + 1 ≠ 0), sub_zero]
      congr 1; ring
    calc ∫ q in Anear, |Fsymm q|
        ≤ ∫ τ in Set.Ico (p.2 - 1) p.2,
            ∫ z : E, (Mt * (p.2 - τ) + Mxx * ‖z‖ ^ 2) * masterKernel s (p.2 - τ) z :=
          hmono_near.trans_eq hfub_near
      _ ≤ ∫ τ in Set.Ico (p.2 - 1) p.2,
            ((Mt + 8 * (2 : ℝ) ^ ((n : ℝ) / 2) * Mxx) * (4 * Real.pi) ^ ((n : ℝ) / 2)) *
              (p.2 - τ) ^ (-s) :=
          setIntegral_mono_on hdom_prod.integral_prod_right
            ((integrableOn_sub_rpow_Ico (by linarith) p.2 zero_lt_one).const_mul _)
            measurableSet_Ico hslice_le
      _ = (Mt + 8 * (2 : ℝ) ^ ((n : ℝ) / 2) * Mxx) * (4 * Real.pi) ^ ((n : ℝ) / 2) / (1 - s) := by
          rw [integral_const_mul, htime_eval]; ring
  have h4pi_pos : 0 < (4 * Real.pi) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hrec : Real.Gamma (1 - s) = -s * Real.Gamma (-s) := by
    simpa [sub_eq_add_neg, add_comm] using Real.Gamma_add_one (neg_ne_zero.mpr hs₀.ne')
  have hg_pos : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)
  have habs_g_pos : 0 < |Real.Gamma (-s)| :=
    abs_pos.mpr fun h0 ↦ by rw [h0, mul_zero] at hrec; linarith
  calc masterConst n s * |∫ q in Set.univ ×ˢ Set.Iio p.2, Fsymm q|
      ≤ masterConst n s * ((∫ q in Afar, |Fsymm q|) + (∫ q in Anear, |Fsymm q|)) := by
        rw [← hsplit_int]
        exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (masterConst_nonneg n s)
    _ ≤ masterConst n s *
          (2 * M₀ * (4 * Real.pi) ^ ((n : ℝ) / 2) / s +
            (Mt + 8 * (2 : ℝ) ^ ((n : ℝ) / 2) * Mxx) *
              (4 * Real.pi) ^ ((n : ℝ) / 2) / (1 - s)) :=
        mul_le_mul_of_nonneg_left (add_le_add hfar_le hnear_le) (masterConst_nonneg n s)
    _ = (2 * M₀ / s + (Mt + 8 * (2 : ℝ) ^ ((n : ℝ) / 2) * Mxx) / (1 - s)) /
          |Real.Gamma (-s)| := by
        rw [masterConst_apply]
        have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs₁).ne'
        field_simp [h4pi_pos.ne', hs₀.ne', h1s_ne, habs_g_pos.ne']
    _ ≤ cutoffBoundFactor n s * (M₀ + Mt + Mxx) := by
        rw [cutoffBoundFactor_apply, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ habs_g_pos.le
        have h1s_pos : 0 < 1 - s := sub_pos.mpr hs₁
        have h2n_pos : 0 < (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
        have h1 : 2 * M₀ / s ≤ (2 / s) * (M₀ + Mt + Mxx) := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hs₀.le
        have h2 : (Mt + 8 * (2 : ℝ) ^ ((n : ℝ) / 2) * Mxx) / (1 - s) ≤
            ((1 + 8 * (2 : ℝ) ^ ((n : ℝ) / 2)) / (1 - s)) * (M₀ + Mt + Mxx) := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith) h1s_pos.le
        linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- Existence of a canonical smooth compactly supported space-time bump function `η : E × ℝ → ℝ`
taking values in `[0, 1]`, equal to `1` on `Metric.ball 0 (1 / 2) ×ˢ Set.Ioo (-1 / 2) (1 / 2)`,
and supported inside `Metric.ball 0 1 ×ˢ Set.Ioo (-1) 1`. -/
theorem exists_smooth_spacetime_cutoff :
    ∃ η : E × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧
      HasCompactSupport η ∧
      tsupport η ⊆ Metric.ball (0 : E) 1 ×ˢ Set.Ioo (-1) 1 ∧
      (∀ q, η q ∈ Set.Icc 0 1) ∧
      (∀ q ∈ Metric.ball (0 : E) (1 / 2) ×ˢ Set.Ioo (-1 / 2) (1 / 2), η q = 1) := by
  let χE : ContDiffBump (0 : E) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let χT : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let η : E × ℝ → ℝ := fun q ↦ χE q.1 * χT q.2
  set K : Set (E × ℝ) := Metric.closedBall (0 : E) (3 / 4) ×ˢ Set.Icc (-3 / 4) (3 / 4)
  have hsupp_K : Function.support η ⊆ K := fun q hq ↦ by
    rw [Function.mem_support] at hq
    refine ⟨?_, ?_⟩
    · by_contra hx; rw [Metric.mem_closedBall, not_le] at hx
      exact hq (by simp [η, χE.zero_of_le_dist hx.le])
    · by_contra ht
      have hdist : (3 / 4 : ℝ) ≤ dist q.2 0 := by
        rw [Real.dist_eq, sub_zero]; by_contra hlt; rw [not_le, abs_lt] at hlt
        exact ht ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
      exact hq (by simp [η, χT.zero_of_le_dist hdist])
  have htsupp_K : tsupport η ⊆ K :=
    closure_minimal hsupp_K (isClosed_closedBall.prod isClosed_Icc)
  have hK_sub : K ⊆ Metric.ball (0 : E) 1 ×ˢ Set.Ioo (-1) 1 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by norm_num)),
      ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  refine ⟨η, (χE.contDiff.comp contDiff_fst).mul (χT.contDiff.comp contDiff_snd),
    ((isCompact_closedBall (0 : E) (3 / 4)).prod isCompact_Icc).of_isClosed_subset
      (isClosed_tsupport η) htsupp_K,
    htsupp_K.trans hK_sub, fun q ↦ ⟨mul_nonneg χE.nonneg χT.nonneg, ?_⟩, ?_⟩
  · simpa using mul_le_mul χE.le_one χT.le_one χT.nonneg zero_le_one
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht_cb : t ∈ Metric.closedBall (0 : ℝ) (1 / 2) := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [η, χE.one_of_mem_closedBall (Metric.ball_subset_closedBall hx),
      χT.one_of_mem_closedBall ht_cb]

end CutoffSpace

end CutoffBounds

/-! ### Time-Independent Reduction to `TauCeti.RealFracSobolev.fracLaplacianPointwise` -/

section StationaryReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integrableOn_inv_one_add_rpow_Ioi {α : ℝ} (hα : 1 < α) :
    IntegrableOn (fun δ : ℝ ↦ 1 / (1 + δ ^ α)) (Set.Ioi 0) volume := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  have hcont : ContinuousOn (fun δ : ℝ ↦ 1 / (1 + δ ^ α)) (Set.Ioi 0) :=
    continuousOn_const.div
      (continuousOn_const.add (continuousOn_id.rpow_const fun δ hδ ↦ Or.inl (mem_Ioi.mp hδ).ne'))
      fun δ hδ ↦ by have := Real.rpow_nonneg (mem_Ioi.mp hδ).le α; linarith
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun δ hδ ↦ ?_))
    have hp : 0 ≤ δ ^ α := Real.rpow_nonneg hδ.1.le α
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one (by linarith))]
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  · refine (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun δ hδ ↦ ?_))
    have hδ_pos : 0 < δ := zero_lt_one.trans (mem_Ioi.mp hδ)
    have hp : 0 < δ ^ α := Real.rpow_pos_of_pos hδ_pos α
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one (by linarith))]
    exact (div_le_div_of_nonneg_left zero_le_one hp (by linarith)).trans_eq
      (by rw [one_div, Real.rpow_neg hδ_pos.le])

/-- Every stationary profile `p ↦ g p.1` associated to `g ∈ MemWeightedLs s` (`s > 0`) belongs to
`MemSlowlyIncreasing s`. -/
theorem memSlowlyIncreasing_of_memWeightedLs {s : ℝ} (hs : 0 < s) {g : E → ℝ}
    (hg : TauCeti.RealFracSobolev.MemWeightedLs s g) :
    MemSlowlyIncreasing s (fun p : E × ℝ ↦ g p.1) := by
  have hg_loc : LocallyIntegrable g volume := hg.locallyIntegrable hs
  have hloc_prod : LocallyIntegrable (fun p : E × ℝ ↦ g p.1) volume := by
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    set Kx : Set E := Prod.fst '' K
    set Kt : Set ℝ := Prod.snd '' K
    have hprod_int : IntegrableOn (fun p : E × ℝ ↦ g p.1 * (1 : ℝ)) (Kx ×ˢ Kt)
        ((volume : Measure E).prod (volume : Measure ℝ)) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact (locallyIntegrable_iff.mp hg_loc Kx (hK.image continuous_fst)).mul_prod
        (integrableOn_const (hK.image continuous_snd).measure_lt_top.ne)
    exact (hprod_int.mono_set fun p hp ↦ ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩).congr_fun
      (fun p _ ↦ mul_one (g p.1)) hK.isClosed.measurableSet
  rw [memSlowlyIncreasing_iff_lintegral]
  refine ⟨hloc_prod, fun t ↦ ?_⟩
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := n / 2 + 1 + s
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  have hα_gt1 : 1 < α := by simp only [α]; linarith
  set I₀ : ℝ := ∫ δ in Set.Ioi (0 : ℝ), 1 / (1 + δ ^ α)
  have hI₀_int : IntegrableOn (fun δ : ℝ ↦ 1 / (1 + δ ^ α)) (Set.Ioi 0) volume :=
    integrableOn_inv_one_add_rpow_Ioi hα_gt1
  have hI₀_nn : 0 ≤ I₀ :=
    setIntegral_nonneg measurableSet_Ioi fun δ hδ ↦
      div_nonneg zero_le_one (add_nonneg zero_le_one (Real.rpow_nonneg (mem_Ioi.mp hδ).le α))
  set C_tail : ℝ := 2 * 4 ^ (n / 2 + s) * Real.Gamma (n / 2 + s)
  have hC_tail_nn : 0 ≤ C_tail :=
    mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (by norm_num) _))
      (Real.Gamma_pos_of_pos (by linarith)).le
  set K_const : ℝ := max (2 * I₀) C_tail
  have hK_nn : 0 ≤ K_const := le_trans (mul_nonneg zero_le_two hI₀_nn) (le_max_left _ _)
  have haemeas_gx : AEMeasurable (fun x : E ↦ ENNReal.ofReal |g x|) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg.aestronglyMeasurable.norm.aemeasurable
  have hmeas_kern : Measurable
      (fun p : ℝ × E ↦ ENNReal.ofReal
        (Real.exp (-‖p.2‖ ^ 2 / (4 * (t - p.1))) / (1 + (t - p.1) ^ α))) :=
    ENNReal.measurable_ofReal.comp <|
      (Real.continuous_exp.measurable.comp
        ((continuous_snd.norm.pow 2).neg.measurable.div
          (measurable_const.mul (measurable_const.sub measurable_fst)))).div
        (measurable_const.add ((measurable_const.sub measurable_fst).pow_const α))
  have hswap :
      (∫⁻ τ in Set.Iio t, ∫⁻ x : E,
        ENNReal.ofReal (|g x| * Real.exp (-‖x‖ ^ 2 / (4 * (t - τ))) / (1 + (t - τ) ^ α))) =
      ∫⁻ x : E, ENNReal.ofReal |g x| *
        ∫⁻ τ in Set.Iio t,
          ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / (4 * (t - τ))) / (1 + (t - τ) ^ α)) := by
    rw [setLIntegral_congr_fun measurableSet_Iio fun τ _ ↦ lintegral_congr fun x ↦ by
        rw [mul_div_assoc, ENNReal.ofReal_mul (abs_nonneg _)],
      lintegral_lintegral_swap (haemeas_gx.comp_snd.mul hmeas_kern.aemeasurable)]
    exact lintegral_congr fun x ↦ lintegral_const_mul'' _
      (hmeas_kern.comp (measurable_id.prodMk measurable_const)).aemeasurable
  rw [hswap]
  have hinner_le : ∀ x : E,
      (∫⁻ τ in Set.Iio t,
        ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / (4 * (t - τ))) / (1 + (t - τ) ^ α))) ≤
      ENNReal.ofReal (K_const / (1 + ‖x‖ ^ (n + 2 * s))) := fun x ↦ by
    rw [setLIntegral_subLeft_Iio t
      (fun δ : ℝ ↦ ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / (4 * δ)) / (1 + δ ^ α)))]
    have hn2s_pos : 0 < n + 2 * s := by linarith
    by_cases hx : ‖x‖ ≤ 1
    · have hle1 : (∫⁻ δ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / (4 * δ)) / (1 + δ ^ α))) ≤
          ENNReal.ofReal I₀ := by
        rw [ofReal_integral_eq_lintegral_ofReal hI₀_int
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun δ hδ ↦
            div_nonneg zero_le_one
              (add_nonneg zero_le_one (Real.rpow_nonneg (mem_Ioi.mp hδ).le α))))]
        refine lintegral_mono_ae ?_
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with δ hδ
        have hδ_pos : 0 < δ := mem_Ioi.mp hδ
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
          (add_nonneg zero_le_one (Real.rpow_nonneg hδ_pos.le α)))
      refine hle1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hpow_le : ‖x‖ ^ (n + 2 * s) ≤ 1 := Real.rpow_le_one (norm_nonneg x) hx hn2s_pos.le
      have hpow_nn : 0 ≤ ‖x‖ ^ (n + 2 * s) := Real.rpow_nonneg (norm_nonneg x) _
      rw [le_div_iff₀ (by linarith)]
      exact (by nlinarith : I₀ * (1 + ‖x‖ ^ (n + 2 * s)) ≤ 2 * I₀).trans (le_max_left _ _)
    · push Not at hx
      have hx_ne : x ≠ 0 := by rintro rfl; norm_num at hx
      have hle2 : (∫⁻ δ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / (4 * δ)) / (1 + δ ^ α))) ≤
          ENNReal.ofReal (∫ δ in Set.Ioi (0 : ℝ), masterKernel s δ x) := by
        rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_masterKernel_Ioi hs hx_ne)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun δ hδ ↦
            masterKernel_nonneg (mem_Ioi.mp hδ).le x))]
        refine lintegral_mono_ae ?_
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with δ hδ
        rw [masterKernel_apply]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (Real.exp_nonneg _)
          (Real.rpow_pos_of_pos (mem_Ioi.mp hδ) α) (by linarith))
      refine hle2.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [integral_Ioi_masterKernel hs hx_ne]
      have h1_le_pow : 1 ≤ ‖x‖ ^ (n + 2 * s) := Real.one_le_rpow hx.le hn2s_pos.le
      have hpow_pos : 0 < ‖x‖ ^ (n + 2 * s) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx_ne) _
      calc 4 ^ (n / 2 + s) * Real.Gamma (n / 2 + s) / ‖x‖ ^ (n + 2 * s)
          = C_tail / (2 * ‖x‖ ^ (n + 2 * s)) := by simp only [C_tail]; ring
        _ ≤ C_tail / (1 + ‖x‖ ^ (n + 2 * s)) :=
            div_le_div_of_nonneg_left hC_tail_nn (by linarith) (by linarith)
        _ ≤ K_const / (1 + ‖x‖ ^ (n + 2 * s)) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by linarith)
  have hw_fin : (∫⁻ x : E,
      ENNReal.ofReal (K_const * (|g x| / (1 + ‖x‖ ^ (n + 2 * s))))) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦
      mul_nonneg hK_nn (div_nonneg (abs_nonneg _)
        (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg x) _))))).mp
      (hg.abs.integrable_weighted.const_mul K_const).2
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hw_fin
  calc ENNReal.ofReal |g x| *
        ∫⁻ τ in Set.Iio t,
          ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / (4 * (t - τ))) / (1 + (t - τ) ^ α))
      ≤ ENNReal.ofReal |g x| * ENNReal.ofReal (K_const / (1 + ‖x‖ ^ (n + 2 * s))) := by
        gcongr; exact hinner_le x
    _ = ENNReal.ofReal (K_const * (|g x| / (1 + ‖x‖ ^ (n + 2 * s)))) := by
        rw [← ENNReal.ofReal_mul (abs_nonneg _)]; congr 1; ring

/-- **Stationary reduction to the elliptic fractional Laplacian**: over a nontrivial space `E`, if
`0 < s < 1`, `s < α`, `p ↦ g p.1` is locally parabolically Hölder of order `α` on `U`, and
`g ∈ MemWeightedLs s`, then at every `p ∈ U` the fractional heat operator `masterOperator s` of
`q ↦ g q.1` equals `TauCeti.RealFracSobolev.fracLaplacianPointwise s g p.1`. -/
theorem masterOperator_timeIndependent_eq_fracLaplacianPointwise [Nontrivial E]
    {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {U : Set (E × ℝ)} {g : E → ℝ}
    (hg_loc : ParabolicHolder.IsLocalParabolicHolder α U (fun p ↦ g p.1))
    (hg_tail : TauCeti.RealFracSobolev.MemWeightedLs s g)
    {p : E × ℝ} (hp : p ∈ U) :
    masterOperator s (fun q ↦ g q.1) p =
      TauCeti.RealFracSobolev.fracLaplacianPointwise s g p.1 := by
  have hg_slow : MemSlowlyIncreasing s (fun q : E × ℝ ↦ g q.1) :=
    memSlowlyIncreasing_of_memWeightedLs hs₀ hg_tail
  have hprod : Integrable
      (fun q : E × ℝ ↦
        ((2 * g p.1 - g (p.1 + q.1) - g (p.1 - q.1)) / 2) *
          masterKernel s (p.2 - q.2) q.1)
      ((volume : Measure E).prod (volume.restrict (Set.Iio p.2))) := by
    rw [prod_restrict_univ_left]
    exact integrableOn_symm_masterKernel hs₀ hs₁ hα hg_loc hg_slow hp
  rw [masterOperator_eq_symm_integral hs₀ hs₁ hα hg_loc hg_slow hp]
  have hfub := integral_prod _ hprod
  rw [prod_restrict_univ_left] at hfub; dsimp only at hfub
  rw [hfub, ← integral_const_mul, TauCeti.RealFracSobolev.fracLaplacianPointwise_def,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  have hz_ne : ∀ᵐ z : E ∂volume, z ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hz_ne] with z hz
  have htime_eq : (∫ τ in Set.Iio p.2, masterKernel s (p.2 - τ) z) =
      ∫ δ in Set.Ioi (0 : ℝ), masterKernel s δ z := by
    simpa only [sub_zero] using
      setIntegral_subLeft_Iio p.2 0 (fun δ : ℝ ↦ masterKernel s δ z)
  change masterConst (Module.finrank ℝ E) s *
      ∫ τ in Set.Iio p.2,
        ((2 * g p.1 - g (p.1 + z) - g (p.1 - z)) / 2) * masterKernel s (p.2 - τ) z =
    -(MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) / 2) *
      ((g (p.1 + z) + g (p.1 - z) - 2 * g p.1) /
        ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
  rw [integral_const_mul, htime_eq]
  calc masterConst (Module.finrank ℝ E) s *
        ((2 * g p.1 - g (p.1 + z) - g (p.1 - z)) / 2 *
          ∫ δ in Set.Ioi (0 : ℝ), masterKernel s δ z)
      = ((2 * g p.1 - g (p.1 + z) - g (p.1 - z)) / 2) *
          (masterConst (Module.finrank ℝ E) s *
            ∫ δ in Set.Ioi (0 : ℝ), masterKernel s δ z) := by ring
    _ = ((2 * g p.1 - g (p.1 + z) - g (p.1 - z)) / 2) *
          (MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) /
            ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
          rw [masterConst_mul_integral_Ioi_masterKernel hs₀ hs₁ hz]
    _ = -(MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) / 2) *
          ((g (p.1 + z) + g (p.1 - z) - 2 * g p.1) /
            ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by ring

end StationaryReduction

end FractionalHeat
