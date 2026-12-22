module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# Scalar Riesz–Markov–Kakutani Isometry and `L¹` Density Embedding

On a compact Hausdorff space `K` equipped with its Borel `σ`-algebra and any `RCLike` scalar field
`𝕜` (`ℝ` or `ℂ`), `TauCeti` defines the normed `𝕜`-module
`MeasureTheory.VectorMeasure.regularSubmodule K 𝕜` of `𝕜`-valued Borel measures of regular
variation (with total-variation norm `‖μ‖ = |μ|(K)`) together with the contractive injective
integration map `MeasureTheory.VectorMeasure.regularSubmodule.toDual K 𝕜` into
`StrongDual 𝕜 C(K, 𝕜)`.

This module proves that `toDual K 𝕜` is an isometric surjection and packages the resulting scalar
Riesz–Markov–Kakutani linear isometric equivalence
`PaperLib.MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv K 𝕜`, deduces Banach-space
completeness of `regularSubmodule K 𝕜`, constructs the isometric `L¹(μ)` density embedding
`PaperLib.MeasureTheory.Lp.toRegularSubmodule 𝕜 μ` for any finite regular Borel measure `μ`, and
establishes atomless non-surjectivity results (including `[0, 1]` with Lebesgue measure)
alongside surjectivity for counting measure on finite discrete spaces.

## Main declarations (in `PaperLib.MeasureTheory`)

* `VectorMeasure.regularSubmodule.norm_toDual`:
  `‖toDual K 𝕜 μ‖ = ‖μ‖` for every `μ : regularSubmodule K 𝕜`.
* `VectorMeasure.regularSubmodule.toDual_surjective`:
  surjectivity of `toDual K 𝕜 : regularSubmodule K 𝕜 →L[𝕜] StrongDual 𝕜 C(K, 𝕜)`.
* `VectorMeasure.regularSubmodule.rieszIsometryEquiv`:
  the `𝕜`-linear isometric equivalence `regularSubmodule K 𝕜 ≃ₗᵢ[𝕜] StrongDual 𝕜 C(K, 𝕜)`.
* `VectorMeasure.regularSubmodule.completeSpace`:
  completeness of `regularSubmodule K 𝕜` on a compact Hausdorff Borel space.
* `Lp.toRegularSubmodule`:
  the `𝕜`-linear isometric density embedding `Lp 𝕜 1 μ →ₗᵢ[𝕜] regularSubmodule K 𝕜` sending `f`
  to `μ.withDensityᵥ f` for a finite regular Borel measure `μ`.
* `VectorMeasure.regularSubmodule.dirac_notMem_range_toRegularSubmodule`,
  `VectorMeasure.regularSubmodule.dirac_notMem_range_toRegularSubmodule_unitInterval`,
  `Lp.not_surjective_toRegularSubmodule_unitInterval`,
  `Lp.toRegularSubmodule_count_surjective`:
  singularity of Dirac point masses against `L¹(μ)` for atomless `μ` (specialized to
  `unitInterval`) and contrasting surjectivity on finite discrete spaces.

## References

* Tomasz Kania, Grzegorz Lewicki, *Finite-codimensional subspaces of Daugavet spaces: projection
  constants and minimal projections*, arXiv:2604.10771 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal unitInterval

namespace PaperLib.MeasureTheory.VectorMeasure.regularSubmodule

open _root_.MeasureTheory.VectorMeasure.regularSubmodule

section RieszMarkovKakutani

variable {K 𝕜 : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] [RCLike 𝕜]

private def clipUnit (w : 𝕜) : 𝕜 := ((max 1 ‖w‖)⁻¹ : ℝ) • w

private lemma continuous_clipUnit : Continuous (clipUnit (𝕜 := 𝕜)) :=
  ((continuous_const.max continuous_norm).inv₀ fun _ ↦ by positivity).smul continuous_id

private lemma norm_clipUnit_le_one (w : 𝕜) : ‖clipUnit w‖ ≤ 1 := by
  rw [clipUnit, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (le_max_left _ _)))]
  by_cases hw : ‖w‖ ≤ 1
  · rw [max_eq_left hw, inv_one, one_mul]
    exact hw
  · push Not at hw
    rw [max_eq_right hw.le, inv_mul_cancel₀ (zero_lt_one.trans hw).ne']

private lemma norm_clipUnit_sub_le {w z : 𝕜} (hz : ‖z‖ = 1) :
    ‖clipUnit w - z‖ ≤ 2 * ‖w - z‖ := by
  have h1 : ‖clipUnit w - w‖ ≤ ‖w - z‖ := by
    by_cases hw : ‖w‖ ≤ 1
    · simp [clipUnit, max_eq_left hw]
    · push Not at hw
      have hsub : clipUnit w - w = (‖w‖⁻¹ - 1 : ℝ) • w := by
        simp [clipUnit, max_eq_right hw.le, sub_smul]
      rw [hsub, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hw.le))]
      have hpos : 0 < ‖w‖ := zero_lt_one.trans hw
      have hmul : -(‖w‖⁻¹ - 1) * ‖w‖ = ‖w‖ - 1 := by
        field_simp [hpos.ne']
        ring
      rw [hmul, ← hz]
      exact (abs_le.mp (abs_norm_sub_norm_le w z)).2
  calc ‖clipUnit w - z‖ = ‖(clipUnit w - w) + (w - z)‖ := congrArg norm (by abel)
    _ ≤ ‖clipUnit w - w‖ + ‖w - z‖ := norm_add_le _ _
    _ ≤ ‖w - z‖ + ‖w - z‖ := add_le_add h1 le_rfl
    _ = 2 * ‖w - z‖ := by ring

private lemma exists_continuous_norm_le_one_integral_sub_lt (ρ : Measure K) [IsFiniteMeasure ρ]
    [ρ.WeaklyRegular] {u : K → 𝕜} (hu : AEStronglyMeasurable u ρ)
    (hu1 : ∀ᵐ x ∂ρ, ‖u x‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(K, 𝕜), (∀ x, ‖f x‖ ≤ 1) ∧ ∫ x, ‖f x - star (u x)‖ ∂ρ < ε := by
  have hu_int : Integrable (fun x ↦ star (u x)) ρ :=
    Integrable.of_bound (continuous_star.comp_aestronglyMeasurable hu) 1
      (hu1.mono fun x hx ↦ by simp [hx])
  set uLp : Lp 𝕜 1 ρ := hu_int.toL1 (fun x ↦ star (u x))
  have hdense := ContinuousMap.toLp_denseRange (α := K) (p := 1) 𝕜 ρ 𝕜 ENNReal.one_ne_top
  obtain ⟨_, ⟨f₀, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp
    (hdense.closure_range ▸ Set.mem_univ uLp) (ε / 2) (half_pos hε)
  have hf₀_int : ∫ x, ‖f₀ x - star (u x)‖ ∂ρ < ε / 2 := by
    have hnorm : ‖ContinuousMap.toLp 1 ρ 𝕜 f₀ - uLp‖ = ∫ x, ‖f₀ x - star (u x)‖ ∂ρ := by
      rw [L1.norm_eq_integral_norm]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 1 ρ 𝕜 f₀) uLp,
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := 𝕜) ρ f₀, hu_int.coeFn_toL1]
        with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3]
    rw [dist_comm, dist_eq_norm] at hy_dist
    exact hnorm ▸ hy_dist
  let f : C(K, 𝕜) := ⟨fun x ↦ clipUnit (f₀ x), continuous_clipUnit.comp f₀.continuous⟩
  refine ⟨f, fun x ↦ norm_clipUnit_le_one (f₀ x), ?_⟩
  calc ∫ x, ‖f x - star (u x)‖ ∂ρ
      ≤ ∫ x, 2 * ‖f₀ x - star (u x)‖ ∂ρ :=
        integral_mono_ae ((f.integrable ρ).sub hu_int).norm
          (((f₀.integrable ρ).sub hu_int).norm.const_mul 2) <|
            hu1.mono fun x hx ↦ norm_clipUnit_sub_le (by simpa using hx)
    _ = 2 * ∫ x, ‖f₀ x - star (u x)‖ ∂ρ := MeasureTheory.integral_const_mul _ _
    _ < 2 * (ε / 2) := by linarith
    _ = ε := by ring

/-- On a compact Hausdorff space `K`, the operator norm of the integration functional
`toDual K 𝕜 μ` on `C(K, 𝕜)` equals the total-variation norm `‖μ‖ = |μ|(K)`. -/
theorem norm_toDual (μ : VectorMeasure.regularSubmodule K 𝕜) :
    ‖VectorMeasure.regularSubmodule.toDual K 𝕜 μ‖ = ‖μ‖ := by
  refine le_antisymm (norm_toDual_le μ) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ν : VectorMeasure K 𝕜 := (μ : VectorMeasure K 𝕜)
  set ρ : Measure K := ν.variation
  set u : K → 𝕜 := VectorMeasure.scalarRNDeriv ν ρ
  have hu_ae : ∀ᵐ x ∂ρ, ‖u x‖ = 1 := VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one ν
  have hu_int : Integrable u ρ := VectorMeasure.integrable_scalarRNDeriv ν ρ
  have hdens : ρ.withDensityᵥ u = ν :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv ν ρ Measure.AbsolutelyContinuous.rfl
  obtain ⟨f, hf1, hfε⟩ := exists_continuous_norm_le_one_integral_sub_lt ρ
    hu_int.aestronglyMeasurable hu_ae hε
  have hf_norm : ‖f‖ ≤ 1 := (ContinuousMap.norm_le f zero_le_one).mpr hf1
  have hμf : toDual K 𝕜 μ f = ∫ x, f x * u x ∂ρ := by
    rw [toDual_apply]
    change ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; ν] = ∫ x, f x * u x ∂ρ
    rw [← hdens]
    exact VectorMeasure.integral_mul_withDensityᵥ hu_int
  have h1 : ∫ x, star (u x) * u x ∂ρ = (ρ.real Set.univ : 𝕜) := by
    have h_eq : (fun x ↦ star (u x) * u x) =ᵐ[ρ] fun _ ↦ (1 : 𝕜) :=
      hu_ae.mono fun x hx ↦ by
        dsimp only
        rw [RCLike.star_def, RCLike.conj_mul, hx, RCLike.ofReal_one, one_pow]
    rw [MeasureTheory.integral_congr_ae h_eq, MeasureTheory.integral_const,
      RCLike.real_smul_eq_coe_mul, mul_one]
  have hint_fu : Integrable (fun x ↦ f x * u x) ρ :=
    hu_int.bdd_mul f.continuous.aestronglyMeasurable (ae_of_all _ hf1)
  have hint_uu : Integrable (fun x ↦ star (u x) * u x) ρ :=
    Integrable.of_bound ((continuous_star.comp_aestronglyMeasurable
      hu_int.aestronglyMeasurable).mul hu_int.aestronglyMeasurable) 1
      (hu_ae.mono fun x hx ↦ by simp [hx])
  have hdiff : ‖toDual K 𝕜 μ f - (ρ.real Set.univ : 𝕜)‖ < ε := by
    rw [hμf, ← h1, ← MeasureTheory.integral_sub hint_fu hint_uu]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
    refine (integral_mono_ae (hint_fu.sub hint_uu).norm ((f.integrable ρ).sub
      (Integrable.of_bound (continuous_star.comp_aestronglyMeasurable hu_int.aestronglyMeasurable)
        1 (hu_ae.mono fun x hx ↦ by simp [hx]))).norm (hu_ae.mono fun x hx ↦ ?_)).trans_lt hfε
    dsimp only [Pi.sub_apply]
    rw [← sub_mul, norm_mul, hx, mul_one]
  have htri : ρ.real Set.univ - ‖toDual K 𝕜 μ f‖ ≤
      ‖toDual K 𝕜 μ f - (ρ.real Set.univ : 𝕜)‖ := by
    have hsub := norm_sub_norm_le (ρ.real Set.univ : 𝕜) (toDual K 𝕜 μ f)
    rwa [RCLike.norm_ofReal, abs_of_nonneg measureReal_nonneg, norm_sub_rev] at hsub
  have hle_op : ‖toDual K 𝕜 μ f‖ ≤ ‖toDual K 𝕜 μ‖ :=
    ((toDual K 𝕜 μ).le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _) hf_norm)
  change ρ.real Set.univ ≤ ‖toDual K 𝕜 μ‖ + ε
  linarith

/-- On a compact Hausdorff space `K`, the integration map `toDual K 𝕜` is an isometry. -/
theorem toDual_isometry : Isometry (VectorMeasure.regularSubmodule.toDual K 𝕜) :=
  AddMonoidHomClass.isometry_of_norm _ norm_toDual

private def partCc (π : 𝕜 →L[ℝ] ℝ) (Λ : StrongDual 𝕜 C(K, 𝕜)) : C_c(K, ℝ) →ₗ[ℝ] ℝ where
  toFun f := π (Λ (f.toContinuousMap.realToRCLike 𝕜))
  map_add' f g := by
    have hmap : (f + g).toContinuousMap.realToRCLike 𝕜 =
        f.toContinuousMap.realToRCLike 𝕜 + g.toContinuousMap.realToRCLike 𝕜 := by
      ext x
      simp
    change π (Λ ((f + g).toContinuousMap.realToRCLike 𝕜)) = _
    rw [hmap, _root_.map_add, _root_.map_add]
  map_smul' r f := by
    have hmap : (r • f).toContinuousMap.realToRCLike 𝕜 =
        (r : 𝕜) • f.toContinuousMap.realToRCLike 𝕜 := by
      ext x
      simp [RCLike.real_smul_eq_coe_mul]
    have hsmul (z : 𝕜) : (r : 𝕜) • z = r • z := by
      rw [smul_eq_mul, ← RCLike.real_smul_eq_coe_mul]
    change π (Λ ((r • f).toContinuousMap.realToRCLike 𝕜)) = _
    rw [hmap, _root_.map_smul, hsmul, _root_.map_smul]
    rfl

omit [T2Space K] [MeasurableSpace K] [BorelSpace K] in
private lemma orderBounded_partCc (π : 𝕜 →L[ℝ] ℝ) (hπ : ‖π‖ ≤ 1) (Λ : StrongDual 𝕜 C(K, 𝕜))
    (f : C_c(K, ℝ)) : BddAbove (partCc π Λ '' Icc 0 f) := by
  refine ⟨‖Λ‖ * ‖f.toContinuousMap‖, ?_⟩
  rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
  have hnorm : ‖g.toContinuousMap.realToRCLike 𝕜‖ ≤ ‖f.toContinuousMap‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ by
      simpa [RCLike.norm_ofReal, abs_of_nonneg (hg0 x)] using
        (hgf x).trans ((le_abs_self _).trans (f.toContinuousMap.norm_coe_le_norm x))
  calc partCc π Λ g ≤ ‖partCc π Λ g‖ := le_abs_self _
    _ ≤ ‖π‖ * ‖Λ (g.toContinuousMap.realToRCLike 𝕜)‖ := π.le_opNorm _
    _ ≤ 1 * (‖Λ‖ * ‖f.toContinuousMap‖) :=
      mul_le_mul hπ ((Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
        (norm_nonneg _) zero_le_one
    _ = ‖Λ‖ * ‖f.toContinuousMap‖ := one_mul _

private def signedPart (π : 𝕜 →L[ℝ] ℝ) (hπ : ‖π‖ ≤ 1) (Λ : StrongDual 𝕜 C(K, 𝕜)) :
    SignedMeasure K :=
  let P := RealRMK.rieszMeasure (TauCeti.RealRMK.posPart (partCc π Λ) (orderBounded_partCc π hπ Λ))
  let N := RealRMK.rieszMeasure (TauCeti.RealRMK.negPart (partCc π Λ) (orderBounded_partCc π hπ Λ))
  P.withDensityᵥ (fun _ ↦ (1 : ℝ)) - N.withDensityᵥ (fun _ ↦ (1 : ℝ))

private lemma regular_variation_signedPart (π : 𝕜 →L[ℝ] ℝ) (hπ : ‖π‖ ≤ 1)
    (Λ : StrongDual 𝕜 C(K, 𝕜)) : (signedPart π hπ Λ).variation.Regular := by
  let P := RealRMK.rieszMeasure (TauCeti.RealRMK.posPart (partCc π Λ) (orderBounded_partCc π hπ Λ))
  let N := RealRMK.rieszMeasure (TauCeti.RealRMK.negPart (partCc π Λ) (orderBounded_partCc π hπ Λ))
  have hle : (signedPart π hπ Λ).variation ≤ P + N := by
    refine VectorMeasure.variation_sub_le.trans_eq ?_
    rw [Measure.variation_withDensityᵥ_one, Measure.variation_withDensityᵥ_one]
  exact (Measure.absolutelyContinuous_of_le hle).regular

private lemma integral_signedPart (π : 𝕜 →L[ℝ] ℝ) (hπ : ‖π‖ ≤ 1) (Λ : StrongDual 𝕜 C(K, 𝕜))
    (g : C(K, ℝ)) :
    ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; signedPart π hπ Λ] =
      π (Λ (g.realToRCLike 𝕜)) := by
  let P := RealRMK.rieszMeasure (TauCeti.RealRMK.posPart (partCc π Λ) (orderBounded_partCc π hπ Λ))
  let N := RealRMK.rieszMeasure (TauCeti.RealRMK.negPart (partCc π Λ) (orderBounded_partCc π hπ Λ))
  have hsub := VectorMeasure.integral_sub_vectorMeasure (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := g) (μ := P.withDensityᵥ (fun _ ↦ (1 : ℝ))) (ν := N.withDensityᵥ (fun _ ↦ (1 : ℝ)))
    (by rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ_one]; exact g.integrable _)
    (by rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ_one]; exact g.integrable _)
  change ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ;
    P.withDensityᵥ (fun _ ↦ (1 : ℝ)) - N.withDensityᵥ (fun _ ↦ (1 : ℝ))] = _
  rw [hsub, VectorMeasure.integral_mul_withDensityᵥ_one,
    VectorMeasure.integral_mul_withDensityᵥ_one]
  exact TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart
    (orderBounded_partCc π hπ Λ) (CompactlySupportedContinuousMap.continuousMapEquiv g)

/-- **Scalar Riesz–Markov–Kakutani surjectivity**: on a compact Hausdorff space `K`, every
continuous `𝕜`-linear functional on `C(K, 𝕜)` is integration against a `𝕜`-valued Borel measure
of regular variation. -/
theorem toDual_surjective :
    Function.Surjective (VectorMeasure.regularSubmodule.toDual K 𝕜) := by
  intro Λ
  have hre_norm : ‖(RCLike.reCLM : 𝕜 →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
      (one_mul ‖z‖).symm ▸ RCLike.norm_re_le_norm z
  have him_norm : ‖(RCLike.imCLM : 𝕜 →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
      (one_mul ‖z‖).symm ▸ RCLike.norm_im_le_norm z
  let σre := signedPart RCLike.reCLM hre_norm Λ
  let σim := signedPart RCLike.imCLM him_norm Λ
  let μ : VectorMeasure K 𝕜 :=
    VectorMeasure.scalarMeasureOfReal σre +
      (RCLike.I : 𝕜) • VectorMeasure.scalarMeasureOfReal σim
  have hμ_reg : μ.variation.Regular := by
    have hr1 : (VectorMeasure.scalarMeasureOfReal σre : VectorMeasure K 𝕜).variation.Regular := by
      rw [VectorMeasure.variation_scalarMeasureOfReal]
      exact regular_variation_signedPart _ _ Λ
    have hr2 : (VectorMeasure.scalarMeasureOfReal σim : VectorMeasure K 𝕜).variation.Regular := by
      rw [VectorMeasure.variation_scalarMeasureOfReal]
      exact regular_variation_signedPart _ _ Λ
    exact VectorMeasure.regular_variation_add
  refine ⟨⟨μ, VectorMeasure.mem_regularSubmodule.mpr hμ_reg⟩, ?_⟩
  ext f
  let u : C(K, ℝ) := ⟨fun x ↦ RCLike.re (f x), RCLike.continuous_re.comp f.continuous⟩
  let v : C(K, ℝ) := ⟨fun x ↦ RCLike.im (f x), RCLike.continuous_im.comp f.continuous⟩
  have hf_eq : f = u.realToRCLike 𝕜 + (RCLike.I : 𝕜) • v.realToRCLike 𝕜 := by
    ext x
    simp [u, v, mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]
  have heval (g : C(K, ℝ)) :
      toDual K 𝕜 ⟨μ, VectorMeasure.mem_regularSubmodule.mpr hμ_reg⟩ (g.realToRCLike 𝕜) =
        Λ (g.realToRCLike 𝕜) := by
    rw [toDual_apply]
    have hg_re : σre.Integrable (fun x ↦ g x) := g.integrable _
    have hg_im : σim.Integrable (fun x ↦ g x) := g.integrable _
    have hint1 : (VectorMeasure.scalarMeasureOfReal σre : VectorMeasure K 𝕜).Integrable
        (fun x ↦ (g x : 𝕜)) :=
      VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr hg_re.ofReal
    have hint2 : ((RCLike.I : 𝕜) • VectorMeasure.scalarMeasureOfReal σim :
        VectorMeasure K 𝕜).Integrable (fun x ↦ (g x : 𝕜)) := by
      rw [VectorMeasure.Integrable, VectorMeasure.variation_smul,
        VectorMeasure.variation_scalarMeasureOfReal]
      exact hg_im.ofReal.smul_measure ENNReal.coe_ne_top
    change ∫ᵛ x, (g x : 𝕜) ∂[ContinuousLinearMap.mul ℝ 𝕜;
      VectorMeasure.scalarMeasureOfReal σre +
        (RCLike.I : 𝕜) • VectorMeasure.scalarMeasureOfReal σim] = _
    rw [VectorMeasure.integral_add_vectorMeasure hint1 hint2,
      VectorMeasure.integral_smul_vectorMeasure_mul,
      VectorMeasure.integral_ofReal_scalarMeasureOfReal,
      VectorMeasure.integral_ofReal_scalarMeasureOfReal,
      integral_signedPart, integral_signedPart]
    change (RCLike.re (Λ (g.realToRCLike 𝕜)) : 𝕜) +
      (RCLike.I : 𝕜) * (RCLike.im (Λ (g.realToRCLike 𝕜)) : 𝕜) = _
    rw [mul_comm (RCLike.I : 𝕜)]
    exact RCLike.re_add_im _
  rw [hf_eq, _root_.map_add, _root_.map_smul, _root_.map_add, _root_.map_smul, heval u, heval v]

variable (K 𝕜) in
/-- **Scalar Riesz–Markov–Kakutani linear isometric equivalence**: on a compact Hausdorff space `K`
over an `RCLike` scalar field `𝕜`, integration of continuous functions defines a `𝕜`-linear
isometric isomorphism `M(K) ≃ₗᵢ[𝕜] StrongDual 𝕜 C(K, 𝕜)` from scalar Borel measures of regular
variation to the continuous dual of `C(K, 𝕜)`. -/
@[expose]
def rieszIsometryEquiv :
    VectorMeasure.regularSubmodule K 𝕜 ≃ₗᵢ[𝕜] StrongDual 𝕜 C(K, 𝕜) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (VectorMeasure.regularSubmodule.toDual K 𝕜).toLinearMap
      norm_map' := norm_toDual }
    toDual_surjective

/-- Unfolding characterization of `rieszIsometryEquiv` via `LinearIsometryEquiv.ofSurjective`. -/
theorem rieszIsometryEquiv_def :
    rieszIsometryEquiv K 𝕜 =
      LinearIsometryEquiv.ofSurjective
        { toLinearMap := (VectorMeasure.regularSubmodule.toDual K 𝕜).toLinearMap
          norm_map' := norm_toDual }
        toDual_surjective := by
  rfl

@[simp]
theorem coe_rieszIsometryEquiv :
    (rieszIsometryEquiv K 𝕜 : VectorMeasure.regularSubmodule K 𝕜 → StrongDual 𝕜 C(K, 𝕜)) =
      VectorMeasure.regularSubmodule.toDual K 𝕜 :=
  LinearIsometryEquiv.coe_ofSurjective _ _

/-- Pointwise evaluation of `rieszIsometryEquiv` as integration against
`(μ : VectorMeasure K 𝕜)`. -/
@[grind =]
theorem rieszIsometryEquiv_apply (μ : VectorMeasure.regularSubmodule K 𝕜) (f : C(K, 𝕜)) :
    rieszIsometryEquiv K 𝕜 μ f =
      ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; (μ : VectorMeasure K 𝕜)] :=
  toDual_apply μ f

/-- `rieszIsometryEquiv` sends the unit Dirac measure `δₓ` to evaluation
`ContinuousMap.evalCLM 𝕜 x`. -/
@[grind =]
theorem rieszIsometryEquiv_dirac (x : K) :
    rieszIsometryEquiv K 𝕜 (VectorMeasure.regularSubmodule.dirac x) =
      ContinuousMap.evalCLM 𝕜 x := by
  simp

@[simp, grind =]
theorem toDual_rieszIsometryEquiv_symm (Λ : StrongDual 𝕜 C(K, 𝕜)) :
    VectorMeasure.regularSubmodule.toDual K 𝕜 ((rieszIsometryEquiv K 𝕜).symm Λ) = Λ := by
  rw [← coe_rieszIsometryEquiv, LinearIsometryEquiv.apply_symm_apply]

@[simp, grind =]
theorem rieszIsometryEquiv_symm_toDual (μ : VectorMeasure.regularSubmodule K 𝕜) :
    (rieszIsometryEquiv K 𝕜).symm (VectorMeasure.regularSubmodule.toDual K 𝕜 μ) = μ := by
  rw [← coe_rieszIsometryEquiv, LinearIsometryEquiv.symm_apply_apply]

/-- Every continuous linear functional `Λ` on `C(K, 𝕜)` integrates `f` against its representing
measure `(rieszIsometryEquiv K 𝕜).symm Λ`. -/
@[simp, grind =]
theorem integral_rieszIsometryEquiv_symm (Λ : StrongDual 𝕜 C(K, 𝕜)) (f : C(K, 𝕜)) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜;
      ((rieszIsometryEquiv K 𝕜).symm Λ : VectorMeasure K 𝕜)] = Λ f := by
  rw [← toDual_apply, toDual_rieszIsometryEquiv_symm]

/-- The inverse Riesz isomorphism sends evaluation at `x` to the unit Dirac measure `δₓ`. -/
@[simp, grind =]
theorem rieszIsometryEquiv_symm_evalCLM (x : K) :
    (rieszIsometryEquiv K 𝕜).symm (ContinuousMap.evalCLM 𝕜 x) =
      VectorMeasure.regularSubmodule.dirac x := by
  rw [← toDual_dirac, rieszIsometryEquiv_symm_toDual]

/-- The total variation on `K` of the representing measure of `Λ : StrongDual 𝕜 C(K, 𝕜)` equals
the operator norm `‖Λ‖`. -/
@[simp, grind =]
theorem variation_rieszIsometryEquiv_symm_real_univ (Λ : StrongDual 𝕜 C(K, 𝕜)) :
    (((rieszIsometryEquiv K 𝕜).symm Λ : VectorMeasure K 𝕜).variation).real Set.univ = ‖Λ‖ := by
  rw [← norm_def, LinearIsometryEquiv.norm_map]

/-- On a compact Hausdorff Borel space `K`, the normed space `VectorMeasure.regularSubmodule K 𝕜`
of `𝕜`-valued Borel measures of regular variation is a Banach space. -/
theorem completeSpace : CompleteSpace (VectorMeasure.regularSubmodule K 𝕜) :=
  (rieszIsometryEquiv K 𝕜).toIsometryEquiv.completeSpace

end RieszMarkovKakutani

end PaperLib.MeasureTheory.VectorMeasure.regularSubmodule

namespace PaperLib.MeasureTheory.Lp

section IntegralWithDensityLp

variable {K 𝕜 : Type*} [MeasurableSpace K] [RCLike 𝕜] {μ : Measure K}

theorem integral_mul_withDensityᵥ_lp (f : Lp 𝕜 1 μ) (g : K → 𝕜) :
    ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ 𝕜; μ.withDensityᵥ f] = ∫ x, g x * f x ∂μ :=
  VectorMeasure.integral_mul_withDensityᵥ (L1.integrable_coeFn f)

end IntegralWithDensityLp

section DensityEmbedding

variable (𝕜 : Type*) [RCLike 𝕜] {K : Type*} [TopologicalSpace K] [R1Space K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular]

/-- Isometric `𝕜`-linear density embedding `Lp 𝕜 1 μ →ₗᵢ[𝕜] VectorMeasure.regularSubmodule K 𝕜`
sending `f ∈ L¹(μ)` to the `𝕜`-valued measure `μ.withDensityᵥ f` of regular variation. -/
def toRegularSubmodule : Lp 𝕜 1 μ →ₗᵢ[𝕜] VectorMeasure.regularSubmodule K 𝕜 where
  toFun f := ⟨μ.withDensityᵥ f,
    VectorMeasure.mem_regularSubmodule.mpr
      (Measure.variation_withDensityᵥ_absolutelyContinuous μ f).regular⟩
  map_add' f₁ f₂ := Subtype.ext <|
    (WithDensityᵥEq.congr_ae (Lp.coeFn_add f₁ f₂)).trans
      (withDensityᵥ_add (L1.integrable_coeFn f₁) (L1.integrable_coeFn f₂))
  map_smul' c f := Subtype.ext <|
    (WithDensityᵥEq.congr_ae (Lp.coeFn_smul c f)).trans
      (withDensityᵥ_smul f c)
  norm_map' f := by
    rw [VectorMeasure.regularSubmodule.norm_def]
    change (μ.withDensityᵥ (f : K → 𝕜)).variation.real Set.univ = ‖f‖
    rw [Measure.variation_withDensityᵥ (L1.integrable_coeFn f), measureReal_def,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]

variable {𝕜 μ}

/-- Unfolding characterization of `PaperLib.MeasureTheory.Lp.toRegularSubmodule` on elements of
`L¹(μ)`. -/
theorem toRegularSubmodule_def (f : Lp 𝕜 1 μ) :
    toRegularSubmodule 𝕜 μ f = ⟨μ.withDensityᵥ f,
      VectorMeasure.mem_regularSubmodule.mpr
        (Measure.variation_withDensityᵥ_absolutelyContinuous μ f).regular⟩ := by
  rfl

@[simp, grind =]
theorem coe_toRegularSubmodule_apply (f : Lp 𝕜 1 μ) :
    ((toRegularSubmodule 𝕜 μ f : VectorMeasure.regularSubmodule K 𝕜) : VectorMeasure K 𝕜) =
      μ.withDensityᵥ f := by
  rfl

/-- On any Borel set `s`, `toRegularSubmodule 𝕜 μ f` evaluates to the set integral
`∫ x in s, f x ∂μ`. -/
@[grind =]
theorem toRegularSubmodule_apply_set (f : Lp 𝕜 1 μ) {s : Set K} (hs : MeasurableSet s) :
    ((toRegularSubmodule 𝕜 μ f : VectorMeasure.regularSubmodule K 𝕜) : VectorMeasure K 𝕜) s =
      ∫ x in s, f x ∂μ := by
  rw [coe_toRegularSubmodule_apply, withDensityᵥ_apply (L1.integrable_coeFn f) hs]

/-- The total-variation measure of `toRegularSubmodule 𝕜 μ f` is `μ.withDensity (‖f ·‖ₑ)`. -/
theorem variation_toRegularSubmodule (f : Lp 𝕜 1 μ) :
    ((toRegularSubmodule 𝕜 μ f : VectorMeasure.regularSubmodule K 𝕜) :
      VectorMeasure K 𝕜).variation = μ.withDensity fun x ↦ ‖f x‖ₑ :=
  Measure.variation_withDensityᵥ (L1.integrable_coeFn f)

/-- The image of `L¹(μ)` under `toRegularSubmodule 𝕜 μ` is a closed `𝕜`-linear subspace of
`VectorMeasure.regularSubmodule K 𝕜`. -/
theorem isClosed_range_toRegularSubmodule :
    IsClosed (Set.range (toRegularSubmodule 𝕜 μ)) :=
  (toRegularSubmodule 𝕜 μ).isometry.isClosedEmbedding.isClosed_range

/-- Integrating `g ∈ C(K, 𝕜)` against `toRegularSubmodule 𝕜 μ f` via `toDual K 𝕜` computes the
Bochner integral `∫ x, g x * f x ∂μ`. -/
@[grind =]
theorem toDual_toRegularSubmodule_apply [CompactSpace K] (f : Lp 𝕜 1 μ) (g : C(K, 𝕜)) :
    VectorMeasure.regularSubmodule.toDual K 𝕜 (toRegularSubmodule 𝕜 μ f) g =
      ∫ x, g x * f x ∂μ := by
  simp [integral_mul_withDensityᵥ_lp]

/-- The density embedding of the constant-`1` continuous function has total-variation norm
`μ.real Set.univ`. -/
theorem norm_toRegularSubmodule_toLp_one [CompactSpace K] :
    ‖toRegularSubmodule 𝕜 μ (ContinuousMap.toLp 1 μ 𝕜 (1 : C(K, 𝕜)))‖ = μ.real Set.univ := by
  rw [(toRegularSubmodule 𝕜 μ).norm_map, L1.norm_eq_integral_norm]
  have hae :
      (fun x : K ↦ ‖(ContinuousMap.toLp 1 μ 𝕜 (1 : C(K, 𝕜)) : K → 𝕜) x‖) =ᵐ[μ]
        fun _ ↦ (1 : ℝ) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := 𝕜) μ (1 : C(K, 𝕜))] with x hx
    rw [hx, one_apply, norm_one]
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const, smul_eq_mul, mul_one]

end DensityEmbedding

section DensityEmbeddingT2

variable {𝕜 K : Type*} [RCLike 𝕜] [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ] [μ.Regular]

/-- Integrating `g ∈ C(K, 𝕜)` against `toRegularSubmodule 𝕜 μ f` via `rieszIsometryEquiv K 𝕜`
computes the Bochner integral `∫ x, g x * f x ∂μ`. -/
@[grind =]
theorem rieszIsometryEquiv_toRegularSubmodule_apply (f : Lp 𝕜 1 μ) (g : C(K, 𝕜)) :
    PaperLib.MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv K 𝕜
        (toRegularSubmodule 𝕜 μ f) g =
      ∫ x, g x * f x ∂μ := by
  simp [integral_mul_withDensityᵥ_lp]

/-- The Riesz functional associated with the constant-`1` density in `L¹(μ)` is integration
against `μ`. -/
theorem rieszIsometryEquiv_toRegularSubmodule_toLp_one_apply (g : C(K, 𝕜)) :
    PaperLib.MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv K 𝕜
        (toRegularSubmodule 𝕜 μ (ContinuousMap.toLp 1 μ 𝕜 (1 : C(K, 𝕜)))) g =
      ∫ x, g x ∂μ := by
  rw [rieszIsometryEquiv_toRegularSubmodule_apply]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := 𝕜) μ (1 : C(K, 𝕜))] with x hx
  rw [hx, one_apply, mul_one]

end DensityEmbeddingT2

end PaperLib.MeasureTheory.Lp

section Examples

namespace PaperLib.MeasureTheory.VectorMeasure.regularSubmodule

open _root_.MeasureTheory.VectorMeasure.regularSubmodule

variable {K 𝕜 : Type*} [TopologicalSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] [RCLike 𝕜]

/-- When `μ` assigns measure zero to singletons (`[NullSingletonClass μ]`), no unit Dirac point
mass `dirac x` lies in the range of the `L¹(μ)` density embedding `Lp.toRegularSubmodule 𝕜 μ`. -/
theorem dirac_notMem_range_toRegularSubmodule {μ : Measure K} [IsFiniteMeasure μ] [μ.Regular]
    [NullSingletonClass μ] (x : K) :
    dirac x ∉ Set.range (PaperLib.MeasureTheory.Lp.toRegularSubmodule 𝕜 μ) := by
  rintro ⟨f, hf⟩
  have hval := congrArg
    (fun ν : _root_.MeasureTheory.VectorMeasure.regularSubmodule K 𝕜 ↦ (ν : VectorMeasure K 𝕜) {x})
    hf
  rw [PaperLib.MeasureTheory.Lp.toRegularSubmodule_apply_set f (measurableSet_singleton x),
    Measure.restrict_singleton', integral_zero_measure, coe_dirac,
    VectorMeasure.dirac_apply_of_mem (measurableSet_singleton x) (mem_singleton x)] at hval
  exact zero_ne_one hval

/-- On the compact unit interval `I = Set.Icc (0 : ℝ) 1` equipped with Lebesgue `volume`, no unit
Dirac measure `dirac x` lies in the range of `Lp.toRegularSubmodule 𝕜 volume`. -/
theorem dirac_notMem_range_toRegularSubmodule_unitInterval (x : unitInterval) :
    (dirac x : _root_.MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜) ∉
      Set.range (PaperLib.MeasureTheory.Lp.toRegularSubmodule 𝕜 (volume : Measure unitInterval)) :=
  dirac_notMem_range_toRegularSubmodule x

end PaperLib.MeasureTheory.VectorMeasure.regularSubmodule

namespace PaperLib.MeasureTheory.Lp

/-- When `K` is nonempty and `μ` is atomless on singletons (`[NullSingletonClass μ]`), the
isometric `L¹(μ)` density embedding `toRegularSubmodule 𝕜 μ` is not surjective. -/
theorem not_surjective_toRegularSubmodule {K 𝕜 : Type*} [TopologicalSpace K] [T2Space K]
    [Nonempty K] [MeasurableSpace K] [BorelSpace K] [RCLike 𝕜] {μ : Measure K}
    [IsFiniteMeasure μ] [μ.Regular] [NullSingletonClass μ] :
    ¬ Function.Surjective (toRegularSubmodule 𝕜 μ) := by
  intro hsurj
  obtain ⟨x⟩ := ‹Nonempty K›
  exact PaperLib.MeasureTheory.VectorMeasure.regularSubmodule.dirac_notMem_range_toRegularSubmodule
    x (hsurj _)

/-- On `unitInterval` (`Set.Icc (0 : ℝ) 1`) with Lebesgue `volume`, the isometric `L¹(volume)`
embedding `toRegularSubmodule 𝕜 volume` is strictly non-surjective: `L¹([0, 1]) ⊊ M([0, 1])`. -/
theorem not_surjective_toRegularSubmodule_unitInterval (𝕜 : Type*) [RCLike 𝕜] :
    ¬ Function.Surjective
      (toRegularSubmodule 𝕜 (volume : Measure unitInterval)) :=
  not_surjective_toRegularSubmodule

/-- On `unitInterval`, embedding the unit constant density in `L¹(volume)` produces a regular
measure of total-variation norm `1` whose Riesz functional on `C(I, 𝕜)` is Lebesgue integration
`g ↦ ∫ x : I, g x`. -/
theorem rieszIsometryEquiv_toRegularSubmodule_one_unitInterval (𝕜 : Type*) [RCLike 𝕜] :
    let u₁ : Lp 𝕜 1 (volume : Measure unitInterval) :=
      ContinuousMap.toLp 1 (volume : Measure unitInterval) 𝕜 (1 : C(unitInterval, 𝕜))
    ‖toRegularSubmodule 𝕜 (volume : Measure unitInterval) u₁‖ = 1 ∧
      ∀ g : C(unitInterval, 𝕜),
        PaperLib.MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv unitInterval 𝕜
          (toRegularSubmodule 𝕜 (volume : Measure unitInterval) u₁) g =
            ∫ x : unitInterval, g x := by
  dsimp only
  exact ⟨by rw [norm_toRegularSubmodule_toLp_one, probReal_univ],
    rieszIsometryEquiv_toRegularSubmodule_toLp_one_apply⟩

/-- Sharpness of `[NullSingletonClass μ]`: on a finite discrete space `K` with counting measure
`Measure.count`, the density embedding `toRegularSubmodule 𝕜 Measure.count` is surjective onto
`VectorMeasure.regularSubmodule K 𝕜`. -/
theorem toRegularSubmodule_count_surjective {K 𝕜 : Type*} [Finite K] [TopologicalSpace K]
    [DiscreteTopology K] [MeasurableSpace K] [BorelSpace K] [RCLike 𝕜] :
    Function.Surjective (toRegularSubmodule 𝕜 (Measure.count : Measure K)) := by
  cases nonempty_fintype K
  intro μ
  have hmem : MemLp (fun x : K ↦ (μ : VectorMeasure K 𝕜) {x}) 1 (Measure.count : Measure K) :=
    MemLp.of_discrete
  refine ⟨hmem.toLp _, Subtype.ext ?_⟩
  rw [coe_toRegularSubmodule_apply, WithDensityᵥEq.congr_ae hmem.coeFn_toLp]
  ext s hs
  classical
  rw [withDensityᵥ_apply (hmem.integrable le_rfl) hs]
  have hs_eq : s = ↑(s.toFinset) := (Set.coe_toFinset s).symm
  nth_rw 1 [hs_eq]
  rw [setIntegral_finset _ (hmem.integrable le_rfl).integrableOn]
  have hsum :
      ∑ x ∈ s.toFinset, (Measure.count : Measure K).real {x} • (μ : VectorMeasure K 𝕜) {x} =
        ∑ x ∈ s.toFinset, (μ : VectorMeasure K 𝕜) {x} := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [hsum]
  have hd : (s.toFinset : Set K).PairwiseDisjoint (fun x : K ↦ ({x} : Set K)) :=
    fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
  have hm : ∀ x ∈ s.toFinset, MeasurableSet ({x} : Set K) :=
    fun x _ ↦ measurableSet_singleton x
  have hbi : (⋃ x ∈ s.toFinset, ({x} : Set K)) = s := by
    ext x
    simp
  rw [← (μ : VectorMeasure K 𝕜).of_biUnion_finset hd hm, hbi]

end PaperLib.MeasureTheory.Lp

end Examples
