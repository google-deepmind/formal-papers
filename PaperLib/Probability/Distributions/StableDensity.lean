module

public import PaperLib.Probability.Distributions.MultivariateStable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import PaperLib.MeasureTheory.Function.ValleePoussin
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.Fourier.Continuous

/-!
# Nolan Subspace Absolute Continuity and Spectral Density Criteria for Stable Laws

This module develops Nolan's (2010) subspace concentration, Fourier-inversion density existence,
and spectral Gram determinant non-singularity criteria for multivariate $\alpha$-stable
distributions `ProbabilityTheory.multivariateStableMeasure α Γ` ($\alpha \in (0, 2)$) on a
finite-dimensional real inner product space $E$:

1. **Subspace concentration**: whenever a spectral measure $\Gamma$ concentrates on a linear
   subspace $V \subseteq E$ (`Γ ((V : Set E)ᶜ) = 0`), `multivariateStableMeasure α Γ` also
   concentrates on $V$, its projection along `V.starProjection` agrees with the identity almost
   everywhere, and its subspace restriction `comap Subtype.val` equals the orthogonal-projection
   pushforward `map V.orthogonalProjectionOnto`.
2. **Characteristic-function integrability and absolute continuity on $V$**: when $\Gamma$ is
   non-degenerate along every nonzero direction of $V$ (`∀ u ∈ V, u ≠ 0 → 0 < ∫ |⟪u, s⟫|^α dΓ`),
   the spherical minimum bound `c * ‖u‖^α ≤ ∫ |⟪u, s⟫|^α dΓ` yields integrability of the
   characteristic function of `map V.orthogonalProjectionOnto` (and, when `Γ (Vᶜ) = 0`, of
   `comap Subtype.val`), hence Fourier-inversion continuous densities and absolute continuity
   with respect to every additive Haar measure on $V$.
3. **Unconditional support-span theorem, full-space criteria, and Gram determinants**: for every
   finite spectral measure $\Gamma$, `multivariateStableMeasure α Γ` concentrates on
   $V = \mathrm{span}(\mathrm{supp}\,\Gamma)$ and is absolutely continuous on $V$. Full-space
   absolute continuity holds whenever $\mathrm{span}(\mathrm{supp}\,\Gamma) = E$, or for an
   atomic spectral measure whose weighted Gram matrix `ProbabilityTheory.spectralGramMatrix` has
   nonzero determinant, or when a frame's inner-product Gram matrix has nonzero determinant.
4. **Sharpness and non-vacuity witnesses**: absolute continuity holds for symmetric Dirac spectral
   measures in dimensions $1$ and $2$, fails on ambient space whenever $\Gamma$ concentrates on a
   proper subspace $V \neq E$, and in particular fails for `Γ = 0` in nontrivial dimension.

## Main declarations

* `ProbabilityTheory.multivariateStableMeasure_compl_submodule_eq_zero`,
  `ProbabilityTheory.ae_mem_submodule_multivariateStableMeasure`,
  `ProbabilityTheory.comap_subtype_eq_map_orthogonalProjection_stable`.
* `ProbabilityTheory.integrable_charFun_proj_multivariateStableMeasure`,
  `ProbabilityTheory.integrable_charFun_comap_multivariateStableMeasure`,
  `ProbabilityTheory.map_orthogonalProjection_multivariateStableMeasure_absolutelyContinuous`,
  `ProbabilityTheory.comap_subtype_multivariateStableMeasure_absolutelyContinuous`,
  `ProbabilityTheory.exists_continuous_density_comap_multivariateStableMeasure`.
* `ProbabilityTheory.multivariateStableMeasure_compl_span_support_eq_zero`,
  `ProbabilityTheory.comap_subtype_span_support_stable_absolutelyContinuous`,
  `ProbabilityTheory.multivariateStableMeasure_absolutelyContinuous`,
  `ProbabilityTheory.multivariateStableMeasure_absolutelyContinuous_of_span_support`,
  `ProbabilityTheory.comap_subtype_multivariateStableMeasure_absolutelyContinuous_of_atomic_span`,
  `ProbabilityTheory.spectralGramMatrix`,
  `ProbabilityTheory.multivariateStableMeasure_absolutelyContinuous_of_gramDet`,
  `ProbabilityTheory.multivariateStableMeasure_absolutelyContinuous_of_innerGramDet`.
* `ProbabilityTheory.not_multivariateStableMeasure_absolutelyContinuous_of_ne_top`,
  `ProbabilityTheory.multivariateStableMeasure_symmDirac_real`,
  `ProbabilityTheory.multivariateStableMeasure_symmDirac_two_dim`,
  `ProbabilityTheory.multivariateStableMeasure_axis_dirac_two_dim`,
  `ProbabilityTheory.not_multivariateStableMeasure_zero_absolutelyContinuous`.

## References

* Stefano Favaro, Sandra Fortini, Stefano Peluchetti, *Large-width asymptotics for ReLU neural
  networks with $\alpha$-Stable initializations*, arXiv:2206.08065 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Matrix NNReal Real Topology

namespace ProbabilityTheory

/-! ### Subspace concentration of `multivariateStableMeasure` -/

section SubspaceConcentration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma multivariateStableExponent_eq_zero_of_ae_inner_eq_zero {α : ℝ} (hα : 0 < α)
    {Γ : Measure E} {u : E} (hu : ∀ᵐ s ∂Γ, ⟪u, s⟫_ℝ = 0) :
    multivariateStableExponent α Γ u = 0 := by
  rw [multivariateStableExponent_def]
  split_ifs with hα1
  · have hint : ∀ᵐ s ∂Γ, ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) *
        (1 + Complex.I * (2 / Real.pi : ℂ) * (Real.sign ⟪u, s⟫_ℝ : ℂ) *
          (Real.log |⟪u, s⟫_ℝ| : ℂ)) = 0 := by
      filter_upwards [hu] with s hs
      simp [hs]
    rw [integral_eq_zero_of_ae hint, neg_zero]
  · have hint : ∀ᵐ s ∂Γ, ((|⟪u, s⟫_ℝ| ^ α : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ⟪u, s⟫_ℝ : ℂ) *
          (Real.tan (Real.pi * α / 2) : ℂ)) = 0 := by
      filter_upwards [hu] with s hs
      simp [hs, Real.zero_rpow hα.ne']
    rw [integral_eq_zero_of_ae hint, neg_zero]

/-- If a spectral measure `Γ` concentrates on a subspace `V` (`Γ (Vᶜ) = 0`), then for every
`α ∈ (0, 2)` the multivariate stable measure `multivariateStableMeasure α Γ` also assigns zero
mass to `Vᶜ`. -/
theorem multivariateStableMeasure_compl_submodule_eq_zero {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (V : Submodule ℝ E)
    (hΓV : Γ ((V : Set E)ᶜ) = 0) :
    multivariateStableMeasure α Γ ((V : Set E)ᶜ) = 0 := by
  let μ := multivariateStableMeasure α Γ
  have hΓ_ae : ∀ᵐ s ∂Γ, s ∈ V := by
    rw [ae_iff]
    convert hΓV using 2
  have hw_ae : ∀ w : E, w ∈ Vᗮ → ∀ᵐ x ∂μ, ⟪x, w⟫_ℝ = 0 := by
    intro w hw
    let f : E → ℝ := fun x ↦ ⟪x, w⟫_ℝ
    have hf_cont : Continuous f := continuous_id.inner continuous_const
    let ν : Measure ℝ := μ.map f
    have : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hf_cont.measurable.aemeasurable).mpr inferInstance
    have hcf : charFun ν = charFun (Measure.dirac (0 : ℝ)) := by
      ext t
      have haesm : AEStronglyMeasurable
          (fun y : ℝ ↦ Complex.exp ((⟪y, t⟫_ℝ : ℂ) * Complex.I)) ν :=
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)).aestronglyMeasurable
      rw [charFun_apply, integral_map hf_cont.measurable.aemeasurable haesm]
      have hinner : (fun x : E ↦ Complex.exp ((⟪f x, t⟫_ℝ : ℂ) * Complex.I)) = fun x ↦
          Complex.exp ((⟪x, t • w⟫_ℝ : ℂ) * Complex.I) := by
        ext x
        simp only [f, RCLike.inner_apply, conj_trivial, real_inner_smul_right, mul_comm]
      rw [hinner, ← charFun_apply, charFun_multivariateStableMeasure hα hΓ (t • w)]
      have htw_ae : ∀ᵐ s ∂Γ, ⟪t • w, s⟫_ℝ = 0 := by
        filter_upwards [hΓ_ae] with s hs
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal V (t • w)).mp (Vᗮ.smul_mem t hw) s hs
      rw [multivariateStableExponent_eq_zero_of_ae_inner_eq_zero hα.1 htw_ae, Complex.exp_zero,
        charFun_dirac]
      simp
    have hν : ν = Measure.dirac (0 : ℝ) := Measure.ext_of_charFun hcf
    have hnull : μ {x : E | ⟪x, w⟫_ℝ ≠ 0} = 0 := by
      have hpre : f ⁻¹' ({0} : Set ℝ)ᶜ = {x : E | ⟪x, w⟫_ℝ ≠ 0} := rfl
      rw [← hpre, ← Measure.map_apply hf_cont.measurable (measurableSet_singleton 0).compl]
      change ν ({0} : Set ℝ)ᶜ = 0
      rw [hν, Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton 0).compl]
      simp
    rwa [ae_iff]
  let b := stdOrthonormalBasis ℝ (↥Vᗮ)
  have hbasis_ae : ∀ᵐ x ∂μ, ∀ i, ⟪x, (b i : E)⟫_ℝ = 0 :=
    ae_all_iff.mpr fun i ↦ hw_ae (b i : E) (b i).property
  have hx_mem : ∀ᵐ x ∂μ, x ∈ V := by
    filter_upwards [hbasis_ae] with x hx
    let z : ↥Vᗮ := Vᗮ.orthogonalProjectionOnto x
    have hz_sum : (z : E) = ∑ i, ⟪(b i : E), (z : E)⟫_ℝ • (b i : E) := by
      have hrepr := (b.sum_repr' z).symm
      have hcoe := congrArg (Subtype.val : ↥Vᗮ → E) hrepr
      simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_inner] using hcoe
    have hxz : ⟪x, (z : E)⟫_ℝ = 0 := by
      rw [hz_sum, inner_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [real_inner_smul_right, hx i, mul_zero]
    have hz_proj : ⟪x - Vᗮ.starProjection x, (z : E)⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero x (z : E) z.property
    have hzz : ⟪(z : E), (z : E)⟫_ℝ = 0 := by
      have hsub : ⟪x, (z : E)⟫_ℝ - ⟪Vᗮ.starProjection x, (z : E)⟫_ℝ = 0 := by
        simpa [inner_sub_left] using hz_proj
      have hval : (z : E) = Vᗮ.starProjection x :=
        Vᗮ.coe_orthogonalProjectionOnto_apply x
      rw [hval] at hxz hsub
      rw [hval]
      linarith [hxz, hsub]
    have hz0 : Vᗮ.starProjection x = 0 := by
      have hzE : (z : E) = 0 := inner_self_eq_zero.mp hzz
      rwa [Vᗮ.coe_orthogonalProjectionOnto_apply x] at hzE
    have hsum : V.starProjection x + Vᗮ.starProjection x = x :=
      Submodule.starProjection_add_starProjection_orthogonal x
    rw [hz0, add_zero] at hsum
    rw [← hsum]
    exact Submodule.starProjection_apply_mem V x
  exact ae_iff.mp hx_mem

/-- If `Γ ((V : Set E)ᶜ) = 0`, then `multivariateStableMeasure α Γ`-almost every point belongs
to `V`. -/
theorem ae_mem_submodule_multivariateStableMeasure {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (V : Submodule ℝ E)
    (hΓV : Γ ((V : Set E)ᶜ) = 0) :
    ∀ᵐ x ∂(multivariateStableMeasure α Γ), x ∈ V := by
  rw [ae_iff]
  convert multivariateStableMeasure_compl_submodule_eq_zero hα hΓ V hΓV using 2

/-- If `Γ ((V : Set E)ᶜ) = 0`, then `V.starProjection x = x` almost everywhere under
`multivariateStableMeasure α Γ`. -/
theorem starProjection_ae_eq_self_multivariateStableMeasure {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (V : Submodule ℝ E)
    (hΓV : Γ ((V : Set E)ᶜ) = 0) :
    ∀ᵐ x ∂(multivariateStableMeasure α Γ), V.starProjection x = x := by
  filter_upwards [ae_mem_submodule_multivariateStableMeasure hα hΓ V hΓV] with x hx
  exact Submodule.starProjection_eq_self_iff.mpr hx

/-- When `Γ ((V : Set E)ᶜ) = 0`, the subspace restriction `(multivariateStableMeasure α Γ).comap
Subtype.val` coincides with the orthogonal projection pushforward `(multivariateStableMeasure α
Γ).map V.orthogonalProjectionOnto`. -/
theorem comap_subtype_eq_map_orthogonalProjection_stable {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (V : Submodule ℝ E)
    (hΓV : Γ ((V : Set E)ᶜ) = 0) :
    (multivariateStableMeasure α Γ).comap (Subtype.val : V → E) =
      (multivariateStableMeasure α Γ).map V.orthogonalProjectionOnto := by
  let μ := multivariateStableMeasure α Γ
  have hclosed : IsClosed (V : Set E) := Submodule.isClosed_of_finiteDimensional V
  have hemb : MeasurableEmbedding (Subtype.val : V → E) :=
    MeasurableEmbedding.subtypeVal hclosed.measurableSet
  have hae : ∀ᵐ x ∂μ, x ∈ V := ae_mem_submodule_multivariateStableMeasure hα hΓ V hΓV
  have hproj_ae : (fun x : E ↦ (V.orthogonalProjectionOnto x : E)) =ᵐ[μ] id := by
    filter_upwards [hae] with x hx
    change (V.orthogonalProjectionOnto x : E) = x
    rw [V.coe_orthogonalProjectionOnto_apply x]
    exact Submodule.starProjection_eq_self_iff.mpr hx
  have hmap_eq : ((μ.map V.orthogonalProjectionOnto).map (Subtype.val : V → E)) =
      (μ.comap (Subtype.val : V → E)).map (Subtype.val : V → E) := by
    rw [Measure.map_map hemb.measurable V.orthogonalProjectionOnto.continuous.measurable]
    change μ.map (fun x : E ↦ (V.orthogonalProjectionOnto x : E)) = _
    rw [Measure.map_congr hproj_ae, Measure.map_id, hemb.map_comap, Subtype.range_coe_subtype]
    exact (Measure.restrict_eq_self_of_ae_mem hae).symm
  have hcomap := congrArg (Measure.comap (Subtype.val : V → E)) hmap_eq
  rw [hemb.comap_map, hemb.comap_map] at hcomap
  exact hcomap.symm

/-- When `Γ ((V : Set E)ᶜ) = 0`, `(multivariateStableMeasure α Γ).comap Subtype.val` is a
probability measure on `V`. -/
theorem isProbabilityMeasure_comap_subtype_multivariateStableMeasure {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (V : Submodule ℝ E)
    (hΓV : Γ ((V : Set E)ᶜ) = 0) :
    IsProbabilityMeasure ((multivariateStableMeasure α Γ).comap (Subtype.val : V → E)) := by
  rw [comap_subtype_eq_map_orthogonalProjection_stable hα hΓ V hΓV]
  exact (Measure.isProbabilityMeasure_map_iff
    V.orthogonalProjectionOnto.continuous.measurable.aemeasurable).mpr inferInstance

end SubspaceConcentration

/-! ### Characteristic-function integrability and Fourier inversion on subspaces -/

section SubspaceDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- For `α > 0` and a spectral measure `Γ`, `u ↦ ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ` is continuous on `E`. -/
@[fun_prop]
theorem continuous_integral_abs_inner_rpow {α : ℝ} (hα : 0 < α) {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) :
    Continuous (fun u : E ↦ ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ) := by
  have hfun : (fun u : E ↦ ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ) =
      fun u ↦ -(multivariateStableExponent α Γ u).re := by
    ext u
    rw [multivariateStableExponent_re hα hΓ u, neg_neg]
  rw [hfun]
  exact (Complex.continuous_re.comp (continuous_multivariateStableExponent hα hΓ)).neg

/-- If `u ↦ ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ` is strictly positive on nonzero vectors of a finite-dimensional
subspace `V`, then it satisfies a uniform coercive bound `c * ‖u‖ ^ α ≤ ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ`
on `V` for some `c > 0`. -/
theorem exists_pos_mul_norm_rpow_le_integral_abs_inner {α : ℝ} (hα : 0 < α) {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) (V : Submodule ℝ E)
    (hnondeg : ∀ u ∈ V, u ≠ 0 → 0 < ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ V, c * ‖u‖ ^ α ≤ ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · refine ⟨1, one_pos, fun u hu ↦ ?_⟩
    have hu0 : u = 0 := by
      have : (⟨u, hu⟩ : V) = 0 := Subsingleton.elim _ _
      exact congrArg Subtype.val this
    subst hu0
    simp [Real.zero_rpow hα.ne']
  · let f : V → ℝ := fun v ↦ ∫ s, |⟪(v : E), s⟫_ℝ| ^ α ∂Γ
    have hf_cont : Continuous f :=
      (continuous_integral_abs_inner_rpow hα hΓ).comp continuous_subtypeVal
    obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : V)
    have hne : (Metric.sphere (0 : V) 1).Nonempty := by
      refine ⟨‖v₀‖⁻¹ • v₀, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
    obtain ⟨v_min, hv_min_mem, hv_min⟩ :=
      (isCompact_sphere (0 : V) 1).exists_isMinOn hne hf_cont.continuousOn
    have hv_norm : ‖v_min‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv_min_mem
    have hv_ne : (v_min : E) ≠ 0 := by
      intro h0
      have hv0 : v_min = 0 := Subtype.ext h0
      rw [hv0, norm_zero] at hv_norm
      norm_num at hv_norm
    have hc_pos : 0 < f v_min := hnondeg (v_min : E) v_min.property hv_ne
    refine ⟨f v_min, hc_pos, fun u hu ↦ ?_⟩
    by_cases hu0 : u = 0
    · subst hu0
      simp [Real.zero_rpow hα.ne']
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let uV : V := ⟨u, hu⟩
      let w : V := ‖u‖⁻¹ • uV
      have hw_sphere : w ∈ Metric.sphere (0 : V) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        change ‖‖u‖⁻¹ • uV‖ = 1
        rw [norm_smul, norm_inv, norm_norm]
        have huV : ‖uV‖ = ‖u‖ := rfl
        rw [huV, inv_mul_cancel₀ hu_pos.ne']
      have hmin_le : f v_min ≤ f w := hv_min hw_sphere
      have hscale : f w = ‖u‖⁻¹ ^ α * ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ := by
        have hpw : (fun s : E ↦ |⟪(w : E), s⟫_ℝ| ^ α) =
            fun s ↦ ‖u‖⁻¹ ^ α * |⟪u, s⟫_ℝ| ^ α := by
          ext s
          have hw_coe : (w : E) = ‖u‖⁻¹ • u := rfl
          rw [hw_coe, real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hu_pos),
            Real.mul_rpow (inv_pos.mpr hu_pos).le (abs_nonneg _)]
        simp only [f]
        rw [hpw, integral_const_mul]
      rw [hscale] at hmin_le
      have hmul := mul_le_mul_of_nonneg_left hmin_le (Real.rpow_nonneg hu_pos.le α)
      have hrpow_inv : ‖u‖ ^ α * ‖u‖⁻¹ ^ α = 1 := by
        rw [← Real.mul_rpow hu_pos.le (inv_nonneg.mpr hu_pos.le), mul_inv_cancel₀ hu_pos.ne',
          Real.one_rpow]
      calc f v_min * ‖u‖ ^ α
          = ‖u‖ ^ α * f v_min := mul_comm _ _
        _ ≤ ‖u‖ ^ α * (‖u‖⁻¹ ^ α * ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ) := hmul
        _ = (‖u‖ ^ α * ‖u‖⁻¹ ^ α) * ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ := by ring
        _ = ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ := by rw [hrpow_inv, one_mul]

/-- Characteristic function of the orthogonal projection of `multivariateStableMeasure α Γ` onto
any subspace `V : Submodule ℝ E`. -/
theorem charFun_map_proj_multivariateStableMeasure {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (V : Submodule ℝ E) (v : V) :
    charFun ((multivariateStableMeasure α Γ).map V.orthogonalProjectionOnto) v =
      Complex.exp (multivariateStableExponent α Γ (v : E)) := by
  have haesm : AEStronglyMeasurable (fun y : V ↦ Complex.exp ((⟪y, v⟫_ℝ : ℂ) * Complex.I))
      ((multivariateStableMeasure α Γ).map V.orthogonalProjectionOnto) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  rw [charFun_apply,
    integral_map V.orthogonalProjectionOnto.continuous.measurable.aemeasurable haesm]
  have hinner : (fun x : E ↦
      Complex.exp ((⟪V.orthogonalProjectionOnto x, v⟫_ℝ : ℂ) * Complex.I)) =
      fun x ↦ Complex.exp ((⟪x, (v : E)⟫_ℝ : ℂ) * Complex.I) := by
    ext x
    have hproj : ⟪V.orthogonalProjectionOnto x, v⟫_ℝ = ⟪x, (v : E)⟫_ℝ := by
      rw [Submodule.coe_inner, V.coe_orthogonalProjectionOnto_apply x]
      have hz : ⟪x - V.starProjection x, (v : E)⟫_ℝ = 0 :=
        Submodule.starProjection_inner_eq_zero x (v : E) v.property
      rw [inner_sub_left] at hz
      linarith
    rw [hproj]
  rw [hinner, ← charFun_apply, charFun_multivariateStableMeasure hα hΓ (v : E)]

/-- Characteristic function of the subspace restriction `(multivariateStableMeasure α Γ).comap
Subtype.val` when `Γ ((V : Set E)ᶜ) = 0`. -/
theorem charFun_comap_subtype_multivariateStableMeasure {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (V : Submodule ℝ E)
    (hΓV : Γ ((V : Set E)ᶜ) = 0) (v : V) :
    charFun ((multivariateStableMeasure α Γ).comap (Subtype.val : V → E)) v =
      Complex.exp (multivariateStableExponent α Γ (v : E)) := by
  rw [comap_subtype_eq_map_orthogonalProjection_stable hα hΓ V hΓV]
  exact charFun_map_proj_multivariateStableMeasure hα hΓ V v

/-- If `Γ` is non-degenerate along all nonzero directions of `V`, then the characteristic function
of `(multivariateStableMeasure α Γ).map V.orthogonalProjectionOnto` is integrable on `V`. -/
theorem integrable_charFun_proj_multivariateStableMeasure {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (V : Submodule ℝ E)
    (hnondeg : ∀ u ∈ V, u ≠ 0 → 0 < ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ) :
    Integrable (charFun ((multivariateStableMeasure α Γ).map V.orthogonalProjectionOnto))
      (volume : Measure V) := by
  obtain ⟨c, hc_pos, hc_le⟩ :=
    exists_pos_mul_norm_rpow_le_integral_abs_inner hα.1 hΓ V hnondeg
  have hdom : Integrable (fun v : V ↦ Real.exp (-c * ‖v‖ ^ α)) (volume : Measure V) :=
    MeasureTheory.integrable_exp_neg_rpow_norm hc_pos hα.1
  have hcont : Continuous
      (charFun ((multivariateStableMeasure α Γ).map V.orthogonalProjectionOnto)) :=
    MeasureTheory.continuous_charFun
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [charFun_map_proj_multivariateStableMeasure hα hΓ V v, Complex.norm_exp,
    multivariateStableExponent_re hα.1 hΓ (v : E)]
  refine Real.exp_le_exp.mpr ?_
  have hnorm_v : ‖(v : E)‖ = ‖v‖ := rfl
  have hv_le := hc_le (v : E) v.property
  rw [hnorm_v] at hv_le
  linarith

/-- If `Γ ((V : Set E)ᶜ) = 0` and `Γ` is non-degenerate along all nonzero directions of `V`, then
the characteristic function of `(multivariateStableMeasure α Γ).comap Subtype.val` is integrable
on `V`. -/
theorem integrable_charFun_comap_multivariateStableMeasure {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (V : Submodule ℝ E)
    (hΓV : Γ ((V : Set E)ᶜ) = 0)
    (hnondeg : ∀ u ∈ V, u ≠ 0 → 0 < ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ) :
    Integrable (charFun ((multivariateStableMeasure α Γ).comap (Subtype.val : V → E)))
      (volume : Measure V) := by
  rw [comap_subtype_eq_map_orthogonalProjection_stable hα hΓ V hΓV]
  exact integrable_charFun_proj_multivariateStableMeasure hα hΓ V hnondeg

/-- If `Γ` is non-degenerate along all nonzero directions of `V`, then the orthogonal projection
`(multivariateStableMeasure α Γ).map V.orthogonalProjectionOnto` is absolutely continuous with
respect to any additive Haar measure `μV` on `V`. -/
theorem map_orthogonalProjection_multivariateStableMeasure_absolutelyContinuous {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (V : Submodule ℝ E)
    (hnondeg : ∀ u ∈ V, u ≠ 0 → 0 < ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ)
    (μV : Measure V) [μV.IsAddHaarMeasure] :
    (multivariateStableMeasure α Γ).map V.orthogonalProjectionOnto ≪ μV := by
  let μ_proj := (multivariateStableMeasure α Γ).map V.orthogonalProjectionOnto
  have : IsProbabilityMeasure μ_proj :=
    (Measure.isProbabilityMeasure_map_iff
      V.orthogonalProjectionOnto.continuous.measurable.aemeasurable).mpr inferInstance
  have hint := integrable_charFun_proj_multivariateStableMeasure hα hΓ V hnondeg
  have hdens : μ_proj = (volume : Measure V).withDensity fun x ↦
      ENNReal.ofReal (𝓕⁻ (fun v ↦ charFun μ_proj ((-2 * Real.pi) • v)) x).re :=
    Measure.eq_withDensity_re_fourierInv_charFun hint
  have hac_vol : μ_proj ≪ (volume : Measure V) := by
    rw [hdens]
    exact withDensity_absolutelyContinuous _ _
  have hvol_haar : (volume : Measure V) ≪ μV :=
    Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure V) μV
  exact hac_vol.trans hvol_haar

/-- **Nolan's subspace absolute continuity theorem**: if `Γ ((V : Set E)ᶜ) = 0` and `Γ` is
non-degenerate along every nonzero direction of `V`, then the restriction
`(multivariateStableMeasure α Γ).comap Subtype.val` to `V` is absolutely continuous with respect
to every additive Haar measure `μV` on `V`. -/
theorem comap_subtype_multivariateStableMeasure_absolutelyContinuous {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (V : Submodule ℝ E)
    (hΓV : Γ ((V : Set E)ᶜ) = 0)
    (hnondeg : ∀ u ∈ V, u ≠ 0 → 0 < ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ)
    (μV : Measure V) [μV.IsAddHaarMeasure] :
    (multivariateStableMeasure α Γ).comap (Subtype.val : V → E) ≪ μV := by
  rw [comap_subtype_eq_map_orthogonalProjection_stable hα hΓ V hΓV]
  exact map_orthogonalProjection_multivariateStableMeasure_absolutelyContinuous
    hα hΓ V hnondeg μV

/-- Existence of a continuous nonnegative Lebesgue density on `V` for
`(multivariateStableMeasure α Γ).comap Subtype.val` under Nolan's non-degeneracy hypotheses. -/
theorem exists_continuous_density_comap_multivariateStableMeasure {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (V : Submodule ℝ E)
    (hΓV : Γ ((V : Set E)ᶜ) = 0)
    (hnondeg : ∀ u ∈ V, u ≠ 0 → 0 < ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ) :
    ∃ p : V → ℝ, Continuous p ∧ (∀ x, 0 ≤ p x) ∧
      (multivariateStableMeasure α Γ).comap (Subtype.val : V → E) =
        (volume : Measure V).withDensity fun x ↦ ENNReal.ofReal (p x) := by
  have := isProbabilityMeasure_comap_subtype_multivariateStableMeasure hα hΓ V hΓV
  have hint := integrable_charFun_comap_multivariateStableMeasure hα hΓ V hΓV hnondeg
  have hF_int : Integrable
      (fun v : V ↦ charFun ((multivariateStableMeasure α Γ).comap (Subtype.val : V → E))
        ((-2 * Real.pi) • v))
      (volume : Measure V) :=
    hint.comp_smul (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  let g : V → ℝ := fun x ↦
    (𝓕⁻ (fun v : V ↦ charFun ((multivariateStableMeasure α Γ).comap (Subtype.val : V → E))
      ((-2 * Real.pi) • v)) x).re
  have hg_cont : Continuous g := Complex.continuous_re.comp hF_int.continuous_fourierInv
  refine ⟨fun x ↦ max (g x) 0, hg_cont.max continuous_const, fun x ↦ le_max_right _ _, ?_⟩
  rw [Measure.eq_withDensity_re_fourierInv_charFun hint]
  congr 1
  ext x
  dsimp only [g]
  by_cases hx : 0 ≤ (𝓕⁻ (fun v : V ↦
      charFun ((multivariateStableMeasure α Γ).comap (Subtype.val : V → E))
        ((-2 * Real.pi) • v)) x).re
  · rw [max_eq_left hx]
  · rw [max_eq_right (le_of_not_ge hx), ENNReal.ofReal_zero,
      ENNReal.ofReal_of_nonpos (le_of_not_ge hx)]

end SubspaceDensity

/-! ### Support-span theorem, full-space absolute continuity, and Gram determinants -/

section SpectralCriteria

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private lemma integrable_abs_inner_rpow_of_spectral {α : ℝ} (hα : 0 < α) {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) (u : E) :
    Integrable (fun s : E ↦ |⟪u, s⟫_ℝ| ^ α) Γ := by
  have := hΓ.isFiniteMeasure
  have hcont : Continuous (fun s : E ↦ |⟪u, s⟫_ℝ| ^ α) :=
    (continuous_abs.comp (continuous_const.inner continuous_id)).rpow_const fun _ ↦ Or.inr hα.le
  refine (integrable_const (‖u‖ ^ α)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [hΓ.ae_norm_eq_one] with s hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (by simpa [hs] using abs_real_inner_le_norm u s) hα.le

omit [FiniteDimensional ℝ E] in
private lemma nondeg_on_span_support {α : ℝ} (hα : 0 < α) {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) :
    ∀ u ∈ Submodule.span ℝ Γ.support, u ≠ 0 → 0 < ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ := by
  intro u hu hu0
  have hnn : 0 ≤ ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ :=
    integral_nonneg fun s ↦ Real.rpow_nonneg (abs_nonneg _) α
  refine lt_of_le_of_ne hnn fun heq ↦ hu0 ?_
  have hint := integrable_abs_inner_rpow_of_spectral hα hΓ u
  have hae0 : (fun s : E ↦ |⟪u, s⟫_ℝ| ^ α) =ᵐ[Γ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) α) hint).mp heq.symm
  have hcont : Continuous (fun s : E ↦ |⟪u, s⟫_ℝ| ^ α) :=
    (continuous_abs.comp (continuous_const.inner continuous_id)).rpow_const fun _ ↦ Or.inr hα.le
  have hopen : IsOpen {s : E | |⟪u, s⟫_ℝ| ^ α ≠ 0} := isOpen_ne.preimage hcont
  have hnull : Γ {s : E | |⟪u, s⟫_ℝ| ^ α ≠ 0} = 0 := ae_iff.mp hae0
  have hsupp_zero : ∀ s ∈ Γ.support, ⟪u, s⟫_ℝ = 0 := by
    intro s hs
    by_contra hne
    have hpow_ne : |⟪u, s⟫_ℝ| ^ α ≠ 0 :=
      (Real.rpow_pos_of_pos (abs_pos.mpr hne) α).ne'
    have hpos : 0 < Γ {y : E | |⟪u, y⟫_ℝ| ^ α ≠ 0} :=
      (Measure.mem_support_iff_forall s).mp hs _ (hopen.mem_nhds hpow_ne)
    exact hpos.ne' hnull
  have hu_orth : u ∈ (Submodule.span ℝ Γ.support)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro s hs
    rw [real_inner_comm]
    induction hs using Submodule.span_induction with
    | mem t ht => exact hsupp_zero t ht
    | zero => exact inner_zero_right u
    | add _ _ _ _ ih1 ih2 => rw [inner_add_right, ih1, ih2, add_zero]
    | smul r _ _ ih => rw [real_inner_smul_right, ih, mul_zero]
  have huu : ⟪u, u⟫_ℝ = 0 := (Submodule.mem_orthogonal _ u).mp hu_orth u hu
  exact inner_self_eq_zero.mp huu

/-- Every multivariate $\alpha$-stable measure concentrates on `Submodule.span ℝ Γ.support`. -/
theorem multivariateStableMeasure_compl_span_support_eq_zero {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    multivariateStableMeasure α Γ ((Submodule.span ℝ Γ.support : Set E)ᶜ) = 0 := by
  refine multivariateStableMeasure_compl_submodule_eq_zero hα hΓ (Submodule.span ℝ Γ.support) ?_
  exact measure_mono_null (Set.compl_subset_compl.mpr Submodule.subset_span)
    Measure.measure_compl_support

/-- **Unconditional subspace density theorem**: for every `α ∈ (0, 2)` and every spectral measure
`Γ` on `E`, the restriction of `multivariateStableMeasure α Γ` to `Submodule.span ℝ Γ.support`
is absolutely continuous with respect to every additive Haar measure on that span. -/
theorem comap_subtype_span_support_stable_absolutelyContinuous {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (μV : Measure ↥(Submodule.span ℝ Γ.support)) [μV.IsAddHaarMeasure] :
    (multivariateStableMeasure α Γ).comap
        (Subtype.val : ↥(Submodule.span ℝ Γ.support) → E) ≪ μV := by
  refine comap_subtype_multivariateStableMeasure_absolutelyContinuous hα hΓ
    (Submodule.span ℝ Γ.support) ?_ (nondeg_on_span_support hα.1 hΓ) μV
  exact measure_mono_null (Set.compl_subset_compl.mpr Submodule.subset_span)
    Measure.measure_compl_support

/-- When `Γ` is non-degenerate in every nonzero direction of `E`, the characteristic function of
`multivariateStableMeasure α Γ` is integrable on `E`. -/
theorem integrable_charFun_multivariateStableMeasure {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (hnondeg : ∀ u : E, u ≠ 0 → 0 < ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ) :
    Integrable (charFun (multivariateStableMeasure α Γ)) (volume : Measure E) := by
  obtain ⟨c, hc_pos, hc_le⟩ :=
    exists_pos_mul_norm_rpow_le_integral_abs_inner hα.1 hΓ ⊤ fun u _ hu ↦ hnondeg u hu
  have hdom : Integrable (fun u : E ↦ Real.exp (-c * ‖u‖ ^ α)) (volume : Measure E) :=
    MeasureTheory.integrable_exp_neg_rpow_norm hc_pos hα.1
  have hcont : Continuous (charFun (multivariateStableMeasure α Γ)) :=
    MeasureTheory.continuous_charFun
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  rw [charFun_multivariateStableMeasure hα hΓ u, Complex.norm_exp,
    multivariateStableExponent_re hα.1 hΓ u]
  exact Real.exp_le_exp.mpr (by linarith [hc_le u Submodule.mem_top])

/-- **Full-space absolute continuity criterion**: if `Γ` is non-degenerate along every nonzero
direction of `E`, then `multivariateStableMeasure α Γ` is absolutely continuous with respect to
every additive Haar measure `μE` on `E`. -/
theorem multivariateStableMeasure_absolutelyContinuous {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (hnondeg : ∀ u : E, u ≠ 0 → 0 < ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ)
    (μE : Measure E) [μE.IsAddHaarMeasure] :
    multivariateStableMeasure α Γ ≪ μE := by
  have hint := integrable_charFun_multivariateStableMeasure hα hΓ hnondeg
  have hdens : multivariateStableMeasure α Γ = (volume : Measure E).withDensity fun x ↦
      ENNReal.ofReal (𝓕⁻ (fun v ↦ charFun (multivariateStableMeasure α Γ)
        ((-2 * Real.pi) • v)) x).re :=
    Measure.eq_withDensity_re_fourierInv_charFun hint
  have hac_vol : multivariateStableMeasure α Γ ≪ (volume : Measure E) := by
    rw [hdens]
    exact withDensity_absolutelyContinuous _ _
  exact hac_vol.trans (Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure E) μE)

/-- Existence of a continuous nonnegative Lebesgue density on `E` for
`multivariateStableMeasure α Γ` whenever `Γ` is non-degenerate in every nonzero direction. -/
theorem exists_continuous_density_multivariateStableMeasure {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (hnondeg : ∀ u : E, u ≠ 0 → 0 < ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ) :
    ∃ p : E → ℝ, Continuous p ∧ (∀ x, 0 ≤ p x) ∧
      multivariateStableMeasure α Γ =
        (volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (p x) := by
  have hint := integrable_charFun_multivariateStableMeasure hα hΓ hnondeg
  have hF_int : Integrable
      (fun v : E ↦ charFun (multivariateStableMeasure α Γ) ((-2 * Real.pi) • v))
      (volume : Measure E) :=
    hint.comp_smul (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  let g : E → ℝ := fun x ↦
    (𝓕⁻ (fun v : E ↦ charFun (multivariateStableMeasure α Γ) ((-2 * Real.pi) • v)) x).re
  have hg_cont : Continuous g := Complex.continuous_re.comp hF_int.continuous_fourierInv
  refine ⟨fun x ↦ max (g x) 0, hg_cont.max continuous_const, fun x ↦ le_max_right _ _, ?_⟩
  rw [Measure.eq_withDensity_re_fourierInv_charFun hint]
  congr 1
  ext x
  dsimp only [g]
  by_cases hx : 0 ≤
      (𝓕⁻ (fun v : E ↦ charFun (multivariateStableMeasure α Γ) ((-2 * Real.pi) • v)) x).re
  · rw [max_eq_left hx]
  · rw [max_eq_right (le_of_not_ge hx), ENNReal.ofReal_zero,
      ENNReal.ofReal_of_nonpos (le_of_not_ge hx)]

/-- If the support of `Γ` spans `E`, then `multivariateStableMeasure α Γ` is absolutely continuous
with respect to every additive Haar measure `μE` on `E`. -/
theorem multivariateStableMeasure_absolutelyContinuous_of_span_support {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (hspan : Submodule.span ℝ Γ.support = ⊤)
    (μE : Measure E) [μE.IsAddHaarMeasure] :
    multivariateStableMeasure α Γ ≪ μE := by
  refine multivariateStableMeasure_absolutelyContinuous hα hΓ (fun u hu ↦ ?_) μE
  exact nondeg_on_span_support hα.1 hΓ u (hspan ▸ Submodule.mem_top) hu

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A finite nonnegative linear combination of Dirac masses at unit vectors is a spectral
measure. -/
theorem isAmbientSpectralMeasure_sum_dirac {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0) (v : ι → E)
    (hv : ∀ i ∈ s, ‖v i‖ = 1) :
    IsAmbientSpectralMeasure (∑ i ∈ s, (c i : ℝ≥0∞) • Measure.dirac (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact isAmbientSpectralMeasure_zero
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      have hsub : ∀ i ∈ s', ‖v i‖ = 1 := fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
      exact (isAmbientSpectralMeasure_dirac (hv a (Finset.mem_insert_self a s'))).smul (c a)
        |>.add (ih hsub)

private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma integrable_sum_dirac {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0) (v : ι → E)
    (f : E → ℝ) :
    Integrable f (∑ i ∈ s, (c i : ℝ≥0∞) • Measure.dirac (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      have ha_int : Integrable f ((c a : ℝ≥0∞) • Measure.dirac (v a)) :=
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
      exact ha_int.add_measure ih

private lemma integral_sum_dirac {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0) (v : ι → E)
    (f : E → ℝ) :
    ∫ x, f x ∂(∑ i ∈ s, (c i : ℝ≥0∞) • Measure.dirac (v i)) =
      ∑ i ∈ s, (c i : ℝ) * f (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      have ha_int : Integrable f ((c a : ℝ≥0∞) • Measure.dirac (v a)) :=
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
      have hs_int : Integrable f (∑ i ∈ s', (c i : ℝ≥0∞) • Measure.dirac (v i)) :=
        integrable_sum_dirac s' c v f
      rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure ha_int hs_int, ih,
        integral_smul_measure, ENNReal.coe_toReal, integral_dirac, smul_eq_mul]

/-- **Atomic spectral span criterion**: for an atomic spectral measure `Γ = ∑ i ∈ s, c i • δ_{v i}`
with positive weights `c i > 0` on unit vectors `‖v i‖ = 1` (`i ∈ s`), `multivariateStableMeasure
α Γ` concentrates on `V = Submodule.span ℝ (v '' s)` and its restriction to `V` is absolutely
continuous with respect to every additive Haar measure `μV` on `V`. -/
theorem comap_subtype_multivariateStableMeasure_absolutelyContinuous_of_atomic_span
    {ι : Type*} {α : ℝ} (hα : α ∈ Set.Ioo 0 2) (s : Finset ι) (c : ι → ℝ≥0) (v : ι → E)
    (hc : ∀ i ∈ s, 0 < c i) (hv : ∀ i ∈ s, ‖v i‖ = 1)
    (μV : Measure ↥(Submodule.span ℝ (v '' (s : Set ι)))) [μV.IsAddHaarMeasure] :
    let Γ : Measure E := ∑ i ∈ s, (c i : ℝ≥0∞) • Measure.dirac (v i)
    let V : Submodule ℝ E := Submodule.span ℝ (v '' (s : Set ι))
    Γ ((V : Set E)ᶜ) = 0 ∧
      (multivariateStableMeasure α Γ) ((V : Set E)ᶜ) = 0 ∧
      (multivariateStableMeasure α Γ).comap (Subtype.val : V → E) ≪ μV := by
  intro Γ V
  have hΓ : IsAmbientSpectralMeasure Γ := isAmbientSpectralMeasure_sum_dirac s c v hv
  have hV_closed : IsClosed (V : Set E) := Submodule.isClosed_of_finiteDimensional V
  have hΓV : Γ ((V : Set E)ᶜ) = 0 := by
    dsimp only [Γ]
    rw [finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hmem : v i ∈ (V : Set E) := Submodule.subset_span ⟨i, hi, rfl⟩
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' (v i) hV_closed.measurableSet.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), mul_zero]
  have hnondeg : ∀ u ∈ V, u ≠ 0 → 0 < ∫ x, |⟪u, x⟫_ℝ| ^ α ∂Γ := by
    intro u hu hu0
    have hnn : 0 ≤ ∫ x, |⟪u, x⟫_ℝ| ^ α ∂Γ :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) α
    refine lt_of_le_of_ne hnn fun heq ↦ hu0 ?_
    have hsum_eq : ∑ i ∈ s, (c i : ℝ) * |⟪u, v i⟫_ℝ| ^ α = 0 := by
      dsimp only [Γ] at heq
      rw [integral_sum_dirac] at heq
      exact heq.symm
    have hterm_nn : ∀ i ∈ s, 0 ≤ (c i : ℝ) * |⟪u, v i⟫_ℝ| ^ α := fun i _ ↦
      mul_nonneg (c i).coe_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    have hterm_zero : ∀ i ∈ s, (c i : ℝ) * |⟪u, v i⟫_ℝ| ^ α = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_eq
    have hinner_zero : ∀ i ∈ s, ⟪u, v i⟫_ℝ = 0 := by
      intro i hi
      rcases mul_eq_zero.mp (hterm_zero i hi) with hc0 | hrpow0
      · exact absurd hc0 (NNReal.coe_pos.mpr (hc i hi)).ne'
      · by_contra hne
        exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) α).ne' hrpow0
    have hu_orth : u ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [real_inner_comm]
      induction hy using Submodule.span_induction with
      | mem _ hmem =>
          rcases hmem with ⟨i, hi, rfl⟩
          exact hinner_zero i hi
      | zero => exact inner_zero_right u
      | add _ _ _ _ ih1 ih2 => rw [inner_add_right, ih1, ih2, add_zero]
      | smul r _ _ ih => rw [real_inner_smul_right, ih, mul_zero]
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ u).mp hu_orth u hu)
  exact ⟨hΓV, multivariateStableMeasure_compl_submodule_eq_zero hα hΓ V hΓV,
    comap_subtype_multivariateStableMeasure_absolutelyContinuous hα hΓ V hΓV hnondeg μV⟩

end SpectralCriteria

/-- The weighted spectral Gram matrix `∑ i, c i * ⟪b j, v i⟫_ℝ * ⟪b k, v i⟫_ℝ` of a finite
system of directions `v : ι → E` with weights `c : ι → ℝ` relative to an orthonormal basis
`b : OrthonormalBasis κ ℝ E`. -/
def spectralGramMatrix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ ι : Type*} [Fintype κ] [Fintype ι] (b : OrthonormalBasis κ ℝ E) (c : ι → ℝ)
    (v : ι → E) : Matrix κ κ ℝ :=
  Matrix.of fun j k ↦ ∑ i, c i * ⟪b j, v i⟫_ℝ * ⟪b k, v i⟫_ℝ

/-- Defining equation for `ProbabilityTheory.spectralGramMatrix`. -/
theorem spectralGramMatrix_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ ι : Type*} [Fintype κ] [Fintype ι] (b : OrthonormalBasis κ ℝ E) (c : ι → ℝ)
    (v : ι → E) :
    spectralGramMatrix b c v =
      Matrix.of fun j k ↦ ∑ i, c i * ⟪b j, v i⟫_ℝ * ⟪b k, v i⟫_ℝ := by
  rw [spectralGramMatrix]

/-- Entrywise formula for `ProbabilityTheory.spectralGramMatrix`. -/
@[simp]
theorem spectralGramMatrix_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ ι : Type*} [Fintype κ] [Fintype ι] (b : OrthonormalBasis κ ℝ E) (c : ι → ℝ)
    (v : ι → E) (j k : κ) :
    spectralGramMatrix b c v j k = ∑ i, c i * ⟪b j, v i⟫_ℝ * ⟪b k, v i⟫_ℝ := by
  rw [spectralGramMatrix_def, Matrix.of_apply]

/-- `spectralGramMatrix b c v` is symmetric (Hermitian). -/
theorem spectralGramMatrix_isHermitian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ ι : Type*} [Fintype κ] [Fintype ι] (b : OrthonormalBasis κ ℝ E) (c : ι → ℝ)
    (v : ι → E) :
    (spectralGramMatrix b c v).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, spectralGramMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Quadratic form identity for `spectralGramMatrix b c v`: for every coordinate vector `x : κ → ℝ`,
`x ⬝ᵥ (spectralGramMatrix b c v) *ᵥ x = ∑ i, c i * ⟪∑ j, x j • b j, v i⟫_ℝ ^ 2`. -/
theorem spectralGramMatrix_dotProduct_mulVec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {κ ι : Type*} [Fintype κ] [Fintype ι]
    (b : OrthonormalBasis κ ℝ E) (c : ι → ℝ) (v : ι → E) (x : κ → ℝ) :
    x ⬝ᵥ (spectralGramMatrix b c v) *ᵥ x = ∑ i, c i * ⟪∑ j, x j • b j, v i⟫_ℝ ^ 2 := by
  have hquad : ∀ i : ι, ⟪∑ j, x j • b j, v i⟫_ℝ ^ 2 =
      ∑ j, ∑ k, x j * (⟪b j, v i⟫_ℝ * ⟪b k, v i⟫_ℝ) * x k := by
    intro i
    rw [sum_inner]
    simp_rw [real_inner_smul_left, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  calc x ⬝ᵥ (spectralGramMatrix b c v) *ᵥ x
      = ∑ j, x j * ∑ k, (∑ i, c i * ⟪b j, v i⟫_ℝ * ⟪b k, v i⟫_ℝ) * x k := by
          simp only [dotProduct, Matrix.mulVec, spectralGramMatrix_apply]
    _ = ∑ j, ∑ k, ∑ i, c i * (x j * (⟪b j, v i⟫_ℝ * ⟪b k, v i⟫_ℝ) * x k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ j, ∑ i, ∑ k, c i * (x j * (⟪b j, v i⟫_ℝ * ⟪b k, v i⟫_ℝ) * x k) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, c i * (x j * (⟪b j, v i⟫_ℝ * ⟪b k, v i⟫_ℝ) * x k) := Finset.sum_comm
    _ = ∑ i, c i * ∑ j, ∑ k, x j * (⟪b j, v i⟫_ℝ * ⟪b k, v i⟫_ℝ) * x k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ i, c i * ⟪∑ j, x j • b j, v i⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hquad i]

/-- For nonnegative weights `c`, `spectralGramMatrix b c v` is positive semidefinite. -/
theorem spectralGramMatrix_posSemidef {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ ι : Type*} [Fintype κ] [Fintype ι] (b : OrthonormalBasis κ ℝ E) {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (v : ι → E) :
    (spectralGramMatrix b c v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (spectralGramMatrix_isHermitian b c v)
    fun x ↦ ?_
  rw [star_trivial, spectralGramMatrix_dotProduct_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)

/-- For nonnegative weights `c`, `spectralGramMatrix b c v` is positive definite if and only if
its determinant is nonzero. -/
theorem spectralGramMatrix_posDef_iff_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (b : OrthonormalBasis κ ℝ E) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (v : ι → E) :
    (spectralGramMatrix b c v).PosDef ↔ (spectralGramMatrix b c v).det ≠ 0 := by
  have hpsd := spectralGramMatrix_posSemidef b hc v
  constructor
  · intro hpd
    exact hpd.det_pos.ne'
  · intro hdet
    rw [hpsd.posDef_iff_mulVec_injective]
    intro x y hxy
    by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hmul : (spectralGramMatrix b c v) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x - y, hsub, hmul⟩)

section SpectralCriteria

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Spectral Gram determinant criterion (Nolan 2010)**: if an atomic spectral measure
`Γ = ∑ i, (c i : ℝ≥0∞) • Measure.dirac (v i)` on unit vectors `‖v i‖ = 1` has
`(spectralGramMatrix b (fun i ↦ (c i : ℝ)) v).det ≠ 0`, then `multivariateStableMeasure α Γ`
is absolutely continuous with respect to every additive Haar measure `μE` on `E`. -/
theorem multivariateStableMeasure_absolutelyContinuous_of_gramDet {κ ι : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] (b : OrthonormalBasis κ ℝ E) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (c : ι → ℝ≥0) (v : ι → E) (hv : ∀ i, ‖v i‖ = 1)
    (hdet : (spectralGramMatrix b (fun i ↦ (c i : ℝ)) v).det ≠ 0)
    (μE : Measure E) [μE.IsAddHaarMeasure] :
    multivariateStableMeasure α (∑ i, (c i : ℝ≥0∞) • Measure.dirac (v i)) ≪ μE := by
  let Γ : Measure E := ∑ i, (c i : ℝ≥0∞) • Measure.dirac (v i)
  have hΓ : IsAmbientSpectralMeasure Γ :=
    isAmbientSpectralMeasure_sum_dirac Finset.univ c v fun i _ ↦ hv i
  have hpd : (spectralGramMatrix b (fun i ↦ (c i : ℝ)) v).PosDef :=
    (spectralGramMatrix_posDef_iff_det_ne_zero b (fun i ↦ (c i).coe_nonneg) v).mpr hdet
  refine multivariateStableMeasure_absolutelyContinuous hα hΓ (fun u hu ↦ ?_) μE
  let x : κ → ℝ := fun j ↦ ⟪b j, u⟫_ℝ
  have hx_sum : ∑ j, x j • b j = u := b.sum_repr' u
  have hx0 : x ≠ 0 := by
    intro hx0
    apply hu
    rw [← hx_sum]
    simp [hx0]
  have hpos := hpd.dotProduct_mulVec_pos hx0
  rw [star_trivial, spectralGramMatrix_dotProduct_mulVec, hx_sum] at hpos
  have hsum_pos : 0 < ∑ i, (c i : ℝ) * ⟪u, v i⟫_ℝ ^ 2 := hpos
  have hex : ∃ i₀ : ι, 0 < (c i₀ : ℝ) * ⟪u, v i₀⟫_ℝ ^ 2 := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ i, (c i : ℝ) * ⟪u, v i⟫_ℝ ^ 2 ≤ 0 := Finset.sum_nonpos fun i _ ↦ hnone i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hc_pos : 0 < (c i₀ : ℝ) := by
    by_contra hle
    have hc0 : (c i₀ : ℝ) = 0 := le_antisymm (not_lt.mp hle) (c i₀).coe_nonneg
    rw [hc0, zero_mul] at hi₀
    exact lt_irrefl 0 hi₀
  have hinner_ne : ⟪u, v i₀⟫_ℝ ≠ 0 := by
    intro h0
    rw [h0, sq, mul_zero, mul_zero] at hi₀
    exact lt_irrefl 0 hi₀
  have hterm_pos : 0 < (c i₀ : ℝ) * |⟪u, v i₀⟫_ℝ| ^ α :=
    mul_pos hc_pos (Real.rpow_pos_of_pos (abs_pos.mpr hinner_ne) α)
  rw [integral_sum_dirac]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (c i).coe_nonneg (Real.rpow_nonneg (abs_nonneg _) _))
    ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩

/-- **Inner-product Gram determinant criterion**: for a `dim E`-tuple of unit vectors `v : κ → E`
with positive weights `c i > 0` whose inner-product Gram matrix `(Matrix.of fun j k ↦ ⟪v j, v k⟫_ℝ)`
has nonzero determinant, `multivariateStableMeasure α (∑ i, (c i : ℝ≥0∞) • Measure.dirac (v i))`
is absolutely continuous with respect to every additive Haar measure `μE` on `E`. -/
theorem multivariateStableMeasure_absolutelyContinuous_of_innerGramDet {κ : Type*}
    [Fintype κ] [DecidableEq κ] (hcard : Fintype.card κ = Module.finrank ℝ E) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (c : κ → ℝ≥0) (hc : ∀ i, 0 < c i) (v : κ → E) (hv : ∀ i, ‖v i‖ = 1)
    (hdet : (Matrix.of fun j k : κ ↦ ⟪v j, v k⟫_ℝ).det ≠ 0)
    (μE : Measure E) [μE.IsAddHaarMeasure] :
    multivariateStableMeasure α (∑ i, (c i : ℝ≥0∞) • Measure.dirac (v i)) ≪ μE := by
  let Γ : Measure E := ∑ i, (c i : ℝ≥0∞) • Measure.dirac (v i)
  have hΓ : IsAmbientSpectralMeasure Γ :=
    isAmbientSpectralMeasure_sum_dirac Finset.univ c v fun i _ ↦ hv i
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    rcases isEmpty_or_nonempty κ with hemp | hne
    · have hdim : Module.finrank ℝ E = 0 := by rw [← hcard, Fintype.card_eq_zero]
      have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim
      ext x
      simp [Subsingleton.elim x 0]
    · have hlin : LinearIndependent ℝ v := by
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have hmul : (Matrix.of fun j k : κ ↦ ⟪v j, v k⟫_ℝ) *ᵥ a = 0 := by
          ext j
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
          calc ∑ k, ⟪v j, v k⟫_ℝ * a k
              = ∑ k, a k * ⟪v j, v k⟫_ℝ := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
            _ = ⟪v j, ∑ k, a k • v k⟫_ℝ := by simp [inner_sum, real_inner_smul_right]
            _ = 0 := by rw [ha, inner_zero_right]
        intro i
        by_contra hi
        exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨a, fun h0 ↦ hi (congrFun h0 i), hmul⟩)
      exact hlin.span_eq_top_of_card_eq_finrank hcard
  refine multivariateStableMeasure_absolutelyContinuous hα hΓ (fun u hu ↦ ?_) μE
  have hnn : 0 ≤ ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ :=
    integral_nonneg fun s ↦ Real.rpow_nonneg (abs_nonneg _) α
  refine lt_of_le_of_ne hnn fun heq ↦ hu ?_
  have hsum_eq : ∑ i : κ, (c i : ℝ) * |⟪u, v i⟫_ℝ| ^ α = 0 := by
    dsimp only [Γ] at heq
    rw [integral_sum_dirac] at heq
    exact heq.symm
  have hterm_zero : ∀ i : κ, (c i : ℝ) * |⟪u, v i⟫_ℝ| ^ α = 0 := fun i ↦
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (c i).coe_nonneg (Real.rpow_nonneg (abs_nonneg _) _)).mp hsum_eq) i
      (Finset.mem_univ i)
  have hinner_zero : ∀ i : κ, ⟪u, v i⟫_ℝ = 0 := by
    intro i
    rcases mul_eq_zero.mp (hterm_zero i) with hc0 | hrpow0
    · exact absurd hc0 (NNReal.coe_pos.mpr (hc i)).ne'
    · by_contra hne
      exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) α).ne' hrpow0
  have hu_orth : u ∈ (⊤ : Submodule ℝ E)ᗮ := by
    rw [← hspan, Submodule.mem_orthogonal]
    intro y hy
    rw [real_inner_comm]
    induction hy using Submodule.span_induction with
    | mem _ hmem =>
        rcases hmem with ⟨i, rfl⟩
        exact hinner_zero i
    | zero => exact inner_zero_right u
    | add _ _ _ _ ih1 ih2 => rw [inner_add_right, ih1, ih2, add_zero]
    | smul r _ _ ih => rw [real_inner_smul_right, ih, mul_zero]
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ u).mp hu_orth u Submodule.mem_top)

end SpectralCriteria

/-! ### Proper-subspace obstruction, 1D/2D witnesses, and sharpness -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Proper-subspace obstruction**: if `Γ` concentrates on a proper subspace `V ≠ ⊤`, then
`multivariateStableMeasure α Γ` is not absolutely continuous with respect to any additive Haar
measure `μE` on `E`. -/
theorem not_multivariateStableMeasure_absolutelyContinuous_of_ne_top {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) {V : Submodule ℝ E}
    (hV : V ≠ ⊤) (hΓV : Γ ((V : Set E)ᶜ) = 0) (μE : Measure E) [μE.IsAddHaarMeasure] :
    ¬ (multivariateStableMeasure α Γ ≪ μE) := by
  intro hac
  have hhaar : μE (V : Set E) = 0 := Measure.addHaar_submodule μE V hV
  have hstable : multivariateStableMeasure α Γ (V : Set E) = 0 := hac hhaar
  have hcompl : multivariateStableMeasure α Γ ((V : Set E)ᶜ) = 0 :=
    multivariateStableMeasure_compl_submodule_eq_zero hα hΓ V hΓV
  have huniv : multivariateStableMeasure α Γ Set.univ = 0 := by
    have hclosed : IsClosed (V : Set E) := Submodule.isClosed_of_finiteDimensional V
    have hmeas : MeasurableSet (V : Set E) := hclosed.measurableSet
    calc multivariateStableMeasure α Γ Set.univ
        = multivariateStableMeasure α Γ (V : Set E) +
            multivariateStableMeasure α Γ ((V : Set E)ᶜ) := by
          rw [← measure_add_measure_compl hmeas]
      _ = 0 := by rw [hstable, hcompl, add_zero]
  rw [measure_univ] at huniv
  exact one_ne_zero huniv

/-- Sharpness witness in nontrivial finite dimension: for `Γ = 0`, `multivariateStableMeasure α 0`
equals `Measure.dirac 0` and is not absolutely continuous with respect to any additive Haar
measure `μE` on `E`. -/
theorem not_multivariateStableMeasure_zero_absolutelyContinuous [Nontrivial E] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (μE : Measure E) [μE.IsAddHaarMeasure] :
    ¬ (multivariateStableMeasure α (0 : Measure E) ≪ μE) := by
  refine not_multivariateStableMeasure_absolutelyContinuous_of_ne_top hα
    isAmbientSpectralMeasure_zero (V := ⊥) bot_ne_top ?_ μE
  simp

/-- Non-vacuity witness in dimension `1`: the symmetric Dirac stable measure at `± e₀` on
`EuclideanSpace ℝ (Fin 1)` is absolutely continuous with respect to Lebesgue measure. -/
theorem multivariateStableMeasure_symmDirac_real {α : ℝ} (hα : α ∈ Set.Ioo 0 2) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    multivariateStableMeasure α (Measure.dirac e₀ + Measure.dirac (-e₀)) ≪
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  intro e₀
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  let c : Fin 2 → ℝ≥0 := fun _ ↦ 1
  let v : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e₀, -e₀]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have hv : ∀ i : Fin 2, ‖v i‖ = 1 := by
    intro i
    fin_cases i
    · simpa [v] using he₀_norm
    · simpa [v, norm_neg] using he₀_norm
  have hΓ_eq : Measure.dirac e₀ + Measure.dirac (-e₀) =
      ∑ i : Fin 2, (c i : ℝ≥0∞) • Measure.dirac (v i) := by
    rw [Fin.sum_univ_two]
    simp [c, v]
  have hdet : (spectralGramMatrix b (fun i ↦ (c i : ℝ)) v).det ≠ 0 := by
    have hb : ∀ j : Fin 1, b j = e₀ := fun j ↦ by
      fin_cases j
      simp [b, EuclideanSpace.basisFun_apply, e₀]
    have hmat : spectralGramMatrix b (fun i ↦ (c i : ℝ)) v = Matrix.of fun _ _ ↦ (2 : ℝ) := by
      ext j k
      simp only [spectralGramMatrix_apply, Fin.sum_univ_two, c, NNReal.coe_one, one_mul,
        Matrix.of_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have he0 : ⟪e₀, e₀⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, he₀_norm]
        norm_num
      rw [hb j, hb k, inner_neg_right, he0]
      norm_num
    rw [hmat, Matrix.det_fin_one]
    norm_num
  rw [hΓ_eq]
  exact multivariateStableMeasure_absolutelyContinuous_of_gramDet b hα c v hv hdet volume

/-- Non-vacuity witness in dimension `2`: the symmetric coordinate-axis spectral measure on
`EuclideanSpace ℝ (Fin 2)` has positive-definite spectral Gram matrix and is absolutely continuous
with respect to two-dimensional Lebesgue measure. -/
theorem multivariateStableMeasure_symmDirac_two_dim {α : ℝ} (hα : α ∈ Set.Ioo 0 2) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    multivariateStableMeasure α
        (Measure.dirac e₀ + Measure.dirac (-e₀) + (Measure.dirac e₁ + Measure.dirac (-e₁))) ≪
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  intro e₀ e₁
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let c : Fin 4 → ℝ≥0 := fun _ ↦ 1
  let v : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀, e₁, -e₁]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.single, PiLp.norm_single]
  have hv : ∀ i : Fin 4, ‖v i‖ = 1 := by
    intro i
    fin_cases i
    · simpa [v] using he₀_norm
    · simpa [v, norm_neg] using he₀_norm
    · simpa [v] using he₁_norm
    · simpa [v, norm_neg] using he₁_norm
  have hΓ_eq :
      Measure.dirac e₀ + Measure.dirac (-e₀) + (Measure.dirac e₁ + Measure.dirac (-e₁)) =
        ∑ i : Fin 4, (c i : ℝ≥0∞) • Measure.dirac (v i) := by
    rw [Fin.sum_univ_four]
    simp [c, v, add_assoc]
  have hb0 : b 0 = e₀ := by simp [b, EuclideanSpace.basisFun_apply, e₀]
  have hb1 : b 1 = e₁ := by simp [b, EuclideanSpace.basisFun_apply, e₁]
  have hb : ∀ j : Fin 2, b j = if j = 0 then e₀ else e₁ := fun j ↦ by
    fin_cases j
    · simpa using hb0
    · simpa using hb1
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by
    simpa [hb0, hb1] using b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, h01]
  have hmat : spectralGramMatrix b (fun i ↦ (c i : ℝ)) v =
      Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) := by
    ext j k
    rw [spectralGramMatrix_apply, Fin.sum_univ_four, hb j, hb k]
    fin_cases j <;> fin_cases k
    · simp [c, v, inner_neg_right, he₀_norm, h01]; norm_num
    · simp [c, v, inner_neg_right, h01, h10]
    · simp [c, v, inner_neg_right, h01, h10]
    · simp [c, v, inner_neg_right, he₁_norm, h10]; norm_num
  have hdet : (spectralGramMatrix b (fun i ↦ (c i : ℝ)) v).det ≠ 0 := by
    rw [hmat, Matrix.det_diagonal]
    norm_num
  rw [hΓ_eq]
  exact multivariateStableMeasure_absolutelyContinuous_of_gramDet b hα c v hv hdet volume

/-- Subspace concentration witness in dimension `2`: the symmetric Dirac measure supported on
`± e₀` concentrates on the 1-dimensional axis `V = ℝ ∙ e₀` (`Vᶜ` has measure `0`), is
absolutely continuous with respect to `1`-dimensional Lebesgue/Haar measure on `V`, and is not
absolutely continuous with respect to `2`-dimensional Lebesgue measure on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem multivariateStableMeasure_axis_dirac_two_dim {α : ℝ} (hα : α ∈ Set.Ioo 0 2) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let Γ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac e₀ + Measure.dirac (-e₀)
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
    (multivariateStableMeasure α Γ) ((V : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
      (multivariateStableMeasure α Γ).comap (Subtype.val : V → EuclideanSpace ℝ (Fin 2)) ≪
        (volume : Measure V) ∧
      ¬ (multivariateStableMeasure α Γ ≪ (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
  intro e₀ Γ V
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have hΓ : IsAmbientSpectralMeasure Γ :=
    (isSymmetricAmbientSpectralMeasure_dirac_add_neg he₀_norm).isAmbientSpectralMeasure
  have hV_closed : IsClosed (V : Set (EuclideanSpace ℝ (Fin 2))) :=
    Submodule.isClosed_of_finiteDimensional V
  have hΓV : Γ ((V : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 := by
    have hm0 : e₀ ∈ (V : Set (EuclideanSpace ℝ (Fin 2))) := Submodule.mem_span_singleton_self e₀
    have hm1 : -e₀ ∈ (V : Set (EuclideanSpace ℝ (Fin 2))) := V.neg_mem hm0
    simp only [Γ, add_apply,
      Measure.dirac_apply' _ hV_closed.measurableSet.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm0),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm1), add_zero]
  have hnondeg : ∀ u ∈ V, u ≠ 0 → 0 < ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ := by
    intro u hu hu0
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have ht : t ≠ 0 := by
      rintro rfl
      exact hu0 (zero_smul ℝ e₀)
    have he₀_sq : ⟪e₀, e₀⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, he₀_norm]; norm_num
    have h_int : ∫ s, |⟪t • e₀, s⟫_ℝ| ^ α ∂Γ = 2 * |t| ^ α := by
      have ha_int : Integrable (fun s : EuclideanSpace ℝ (Fin 2) ↦ |⟪t • e₀, s⟫_ℝ| ^ α)
          (Measure.dirac e₀) := integrable_dirac eNorm_lt_top
      have hb_int : Integrable (fun s : EuclideanSpace ℝ (Fin 2) ↦ |⟪t • e₀, s⟫_ℝ| ^ α)
          (Measure.dirac (-e₀)) := integrable_dirac eNorm_lt_top
      simp only [Γ]
      rw [integral_add_measure ha_int hb_int, integral_dirac, integral_dirac,
        inner_neg_right, abs_neg, real_inner_smul_left, he₀_sq, mul_one, two_mul]
    rw [h_int]
    exact mul_pos two_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht) α)
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₁_mem : e₁ ∈ V := htop ▸ Submodule.mem_top
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp he₁_mem
    have hcoord := congrFun (congrArg WithLp.ofLp ht) 1
    simp [e₀, e₁, EuclideanSpace.single] at hcoord
  refine ⟨multivariateStableMeasure_compl_submodule_eq_zero hα hΓ V hΓV,
    comap_subtype_multivariateStableMeasure_absolutelyContinuous hα hΓ V hΓV hnondeg volume,
    not_multivariateStableMeasure_absolutelyContinuous_of_ne_top hα hΓ hV_ne_top hΓV volume⟩

end Witnesses

end ProbabilityTheory
