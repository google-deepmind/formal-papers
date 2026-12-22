module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Complex Riesz–Markov–Kakutani Isometry, Weak-* Domination, and Lebesgue Decomposition

On a compact Hausdorff space `X`, integration against regular complex Borel measures
(`VectorMeasure.regularSubmodule X ℂ`) defines a `ℂ`-linear isometric isomorphism onto
`StrongDual ℂ C(X, ℂ)`. This module establishes the total-variation, Radon–Nikodym, weak-*
domination, and Lebesgue decomposition API for `StrongDual ℂ C(X, ℂ)`.

## Main declarations

* `MeasureTheory.ComplexRadon.toDualLinearIsometryEquiv`
* `MeasureTheory.ComplexRadon.totalVariationMeasure`
* `MeasureTheory.ComplexRadon.rnPhase`
* `MeasureTheory.ComplexRadon.ofDensity`
* `MeasureTheory.ComplexRadon.totalVariationMeasure_le_of_mem_closure`
* `MeasureTheory.ComplexRadon.acPart`, `MeasureTheory.ComplexRadon.singPart`,
  `MeasureTheory.ComplexRadon.acDensity`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal

namespace MeasureTheory

namespace ComplexRadon

section RieszMarkovKakutani

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

private def clipUnit (w : ℂ) : ℂ := ((max 1 ‖w‖)⁻¹ : ℝ) • w

private lemma continuous_clipUnit : Continuous clipUnit :=
  ((continuous_const.max continuous_norm).inv₀ fun _ ↦ by positivity).smul continuous_id

private lemma norm_clipUnit_le_one (w : ℂ) : ‖clipUnit w‖ ≤ 1 := by
  rw [clipUnit, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)))]
  by_cases hw : ‖w‖ ≤ 1
  · rw [max_eq_left hw, inv_one, one_mul]; exact hw
  · push Not at hw
    rw [max_eq_right hw.le, inv_mul_cancel₀ (ne_of_gt (lt_trans zero_lt_one hw))]

private lemma norm_clipUnit_sub_le {w z : ℂ} (hz : ‖z‖ = 1) :
    ‖clipUnit w - z‖ ≤ 2 * ‖w - z‖ := by
  have h1 : ‖clipUnit w - w‖ ≤ ‖w - z‖ := by
    by_cases hw : ‖w‖ ≤ 1
    · simp [clipUnit, max_eq_left hw]
    · push Not at hw
      have hsub : clipUnit w - w = (‖w‖⁻¹ - 1 : ℝ) • w := by
        simp [clipUnit, max_eq_right hw.le, sub_smul]
      rw [hsub, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hw.le))]
      have hpos : 0 < ‖w‖ := lt_trans zero_lt_one hw
      have hmul : -(‖w‖⁻¹ - 1) * ‖w‖ = ‖w‖ - 1 := by field_simp [hpos.ne']; ring
      rw [hmul, ← hz]
      exact (abs_le.mp (abs_norm_sub_norm_le w z)).2
  calc ‖clipUnit w - z‖ = ‖(clipUnit w - w) + (w - z)‖ := by ring_nf
    _ ≤ ‖clipUnit w - w‖ + ‖w - z‖ := norm_add_le _ _
    _ ≤ ‖w - z‖ + ‖w - z‖ := add_le_add h1 le_rfl
    _ = 2 * ‖w - z‖ := by ring

private lemma exists_continuous_norm_le_one_integral_sub_lt (ρ : Measure X) [IsFiniteMeasure ρ]
    [ρ.WeaklyRegular] {u : X → ℂ} (hu : AEStronglyMeasurable u ρ)
    (hu1 : ∀ᵐ x ∂ρ, ‖u x‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(X, ℂ), (∀ x, ‖f x‖ ≤ 1) ∧ ∫ x, ‖f x - star (u x)‖ ∂ρ < ε := by
  have hu_int : Integrable (fun x ↦ star (u x)) ρ :=
    Integrable.of_bound (continuous_star.comp_aestronglyMeasurable hu) 1
      (hu1.mono fun x hx ↦ by simp [hx])
  set uLp : Lp ℂ 1 ρ := hu_int.toL1 (fun x ↦ star (u x))
  have hdense := ContinuousMap.toLp_denseRange (E := ℂ) (α := X) (p := 1) (μ := ρ) (𝕜 := ℂ)
    ENNReal.one_ne_top
  obtain ⟨_, ⟨f₀, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp
    (hdense.closure_range ▸ Set.mem_univ uLp) (ε / 2) (half_pos hε)
  have hf₀_int : ∫ x, ‖f₀ x - star (u x)‖ ∂ρ < ε / 2 := by
    have hnorm : ‖ContinuousMap.toLp 1 ρ ℂ f₀ - uLp‖ = ∫ x, ‖f₀ x - star (u x)‖ ∂ρ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 1 ρ ℂ f₀) uLp,
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) ρ f₀, hu_int.coeFn_toL1]
        with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3]
    rw [dist_comm, dist_eq_norm] at hy_dist
    exact hnorm ▸ hy_dist
  let f : C(X, ℂ) := ⟨fun x ↦ clipUnit (f₀ x), continuous_clipUnit.comp f₀.continuous⟩
  refine ⟨f, fun x ↦ norm_clipUnit_le_one (f₀ x), ?_⟩
  calc ∫ x, ‖f x - star (u x)‖ ∂ρ
      ≤ ∫ x, 2 * ‖f₀ x - star (u x)‖ ∂ρ :=
        integral_mono_ae ((f.integrable ρ).sub hu_int).norm
          (((f₀.integrable ρ).sub hu_int).norm.const_mul 2) <|
            hu1.mono fun x hx ↦ norm_clipUnit_sub_le (by simpa using hx)
    _ = 2 * ∫ x, ‖f₀ x - star (u x)‖ ∂ρ := integral_const_mul _ _
    _ < 2 * (ε / 2) := by linarith
    _ = ε := by ring

private lemma norm_toDual_eq_norm (μ : VectorMeasure.regularSubmodule X ℂ) :
    ‖VectorMeasure.regularSubmodule.toDual X ℂ μ‖ = ‖μ‖ := by
  refine le_antisymm (VectorMeasure.regularSubmodule.norm_toDual_le μ) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ν : ComplexMeasure X := (μ : ComplexMeasure X)
  set ρ : Measure X := ν.variation
  set u : X → ℂ := VectorMeasure.scalarRNDeriv ν ρ
  have hu_ae : ∀ᵐ x ∂ρ, ‖u x‖ = 1 := VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one ν
  have hu_int : Integrable u ρ := VectorMeasure.integrable_scalarRNDeriv ν ρ
  have hdens : ρ.withDensityᵥ u = ν :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv ν ρ Measure.AbsolutelyContinuous.rfl
  obtain ⟨f, hf1, hfε⟩ := exists_continuous_norm_le_one_integral_sub_lt ρ
    hu_int.aestronglyMeasurable hu_ae hε
  have hf_norm : ‖f‖ ≤ 1 := (ContinuousMap.norm_le f zero_le_one).mpr hf1
  have hμf : VectorMeasure.regularSubmodule.toDual X ℂ μ f = ∫ x, f x * u x ∂ρ := by
    rw [VectorMeasure.regularSubmodule.toDual_apply]
    change ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν] = ∫ x, f x * u x ∂ρ
    rw [← hdens]
    exact VectorMeasure.integral_mul_withDensityᵥ hu_int
  have h1 : ∫ x, star (u x) * u x ∂ρ = (ρ.real Set.univ : ℂ) := by
    have h_eq : (fun x ↦ star (u x) * u x) =ᵐ[ρ] fun _ ↦ (1 : ℂ) :=
      hu_ae.mono fun x hx ↦ by dsimp only; rw [Complex.star_def, Complex.conj_mul', hx]; norm_num
    rw [integral_congr_ae h_eq, integral_const, Complex.real_smul, mul_one]
  have hint_fu : Integrable (fun x ↦ f x * u x) ρ :=
    hu_int.bdd_mul f.continuous.aestronglyMeasurable (ae_of_all _ hf1)
  have hint_uu : Integrable (fun x ↦ star (u x) * u x) ρ :=
    Integrable.of_bound ((continuous_star.comp_aestronglyMeasurable
      hu_int.aestronglyMeasurable).mul hu_int.aestronglyMeasurable) 1
      (hu_ae.mono fun x hx ↦ by simp [hx])
  have hdiff : ‖VectorMeasure.regularSubmodule.toDual X ℂ μ f - (ρ.real Set.univ : ℂ)‖ < ε := by
    rw [hμf, ← h1, ← integral_sub hint_fu hint_uu]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    refine (integral_mono_ae (hint_fu.sub hint_uu).norm ((f.integrable ρ).sub
      (Integrable.of_bound (continuous_star.comp_aestronglyMeasurable hu_int.aestronglyMeasurable)
        1 (hu_ae.mono fun x hx ↦ by simp [hx]))).norm (hu_ae.mono fun x hx ↦ ?_)).trans_lt hfε
    dsimp only [Pi.sub_apply]; rw [← sub_mul, norm_mul, hx, mul_one]
  have htri : ρ.real Set.univ - ‖VectorMeasure.regularSubmodule.toDual X ℂ μ f‖ ≤
      ‖VectorMeasure.regularSubmodule.toDual X ℂ μ f - (ρ.real Set.univ : ℂ)‖ := by
    have := norm_sub_norm_le (ρ.real Set.univ : ℂ) (VectorMeasure.regularSubmodule.toDual X ℂ μ f)
    rwa [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_sub_rev] at this
  have hle_op : ‖VectorMeasure.regularSubmodule.toDual X ℂ μ f‖ ≤
      ‖VectorMeasure.regularSubmodule.toDual X ℂ μ‖ :=
    ((VectorMeasure.regularSubmodule.toDual X ℂ μ).le_opNorm f).trans
      (mul_le_of_le_one_right (norm_nonneg _) hf_norm)
  change ρ.real Set.univ ≤ ‖VectorMeasure.regularSubmodule.toDual X ℂ μ‖ + ε
  linarith

private def partCc (π : ℂ →L[ℝ] ℝ) (Λ : StrongDual ℂ C(X, ℂ)) : C_c(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := π (Λ (f.toContinuousMap.realToRCLike ℂ))
  map_add' f g := by
    have hmap : (f + g).toContinuousMap.realToRCLike ℂ =
        f.toContinuousMap.realToRCLike ℂ + g.toContinuousMap.realToRCLike ℂ := by ext x; simp
    change π (Λ ((f + g).toContinuousMap.realToRCLike ℂ)) = _
    rw [hmap, map_add, map_add]
  map_smul' r f := by
    have hmap : (r • f).toContinuousMap.realToRCLike ℂ =
        (r : ℂ) • f.toContinuousMap.realToRCLike ℂ := by ext x; simp
    change π (Λ ((r • f).toContinuousMap.realToRCLike ℂ)) = _
    rw [hmap, map_smul, show (r : ℂ) • Λ (f.toContinuousMap.realToRCLike ℂ) =
      r • Λ (f.toContinuousMap.realToRCLike ℂ) from rfl, map_smul]
    rfl

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private lemma orderBounded_partCc (π : ℂ →L[ℝ] ℝ) (hπ : ‖π‖ ≤ 1) (Λ : StrongDual ℂ C(X, ℂ))
    (f : C_c(X, ℝ)) : BddAbove (partCc π Λ '' Icc 0 f) := by
  refine ⟨‖Λ‖ * ‖f.toContinuousMap‖, ?_⟩
  rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
  have hnorm : ‖g.toContinuousMap.realToRCLike ℂ‖ ≤ ‖f.toContinuousMap‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ by
      simpa [Real.norm_of_nonneg (hg0 x)] using (hgf x).trans ((le_abs_self _).trans
        (f.toContinuousMap.norm_coe_le_norm x))
  calc partCc π Λ g ≤ ‖partCc π Λ g‖ := le_abs_self _
    _ ≤ ‖π‖ * ‖Λ (g.toContinuousMap.realToRCLike ℂ)‖ := π.le_opNorm _
    _ ≤ 1 * (‖Λ‖ * ‖f.toContinuousMap‖) :=
      mul_le_mul hπ ((Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
        (norm_nonneg _) zero_le_one
    _ = ‖Λ‖ * ‖f.toContinuousMap‖ := one_mul _

private def signedPart (π : ℂ →L[ℝ] ℝ) (hπ : ‖π‖ ≤ 1) (Λ : StrongDual ℂ C(X, ℂ)) :
    SignedMeasure X :=
  let P := RealRMK.rieszMeasure (TauCeti.RealRMK.posPart (partCc π Λ) (orderBounded_partCc π hπ Λ))
  let N := RealRMK.rieszMeasure (TauCeti.RealRMK.negPart (partCc π Λ) (orderBounded_partCc π hπ Λ))
  P.withDensityᵥ (fun _ ↦ (1 : ℝ)) - N.withDensityᵥ (fun _ ↦ (1 : ℝ))

private lemma regular_variation_signedPart (π : ℂ →L[ℝ] ℝ) (hπ : ‖π‖ ≤ 1)
    (Λ : StrongDual ℂ C(X, ℂ)) : (signedPart π hπ Λ).variation.Regular := by
  let P := RealRMK.rieszMeasure (TauCeti.RealRMK.posPart (partCc π Λ) (orderBounded_partCc π hπ Λ))
  let N := RealRMK.rieszMeasure (TauCeti.RealRMK.negPart (partCc π Λ) (orderBounded_partCc π hπ Λ))
  have hle : (signedPart π hπ Λ).variation ≤ P + N := by
    refine VectorMeasure.variation_sub_le.trans_eq ?_
    rw [Measure.variation_withDensityᵥ_one, Measure.variation_withDensityᵥ_one]
  exact (Measure.absolutelyContinuous_of_le hle).regular

private lemma integral_signedPart (π : ℂ →L[ℝ] ℝ) (hπ : ‖π‖ ≤ 1) (Λ : StrongDual ℂ C(X, ℂ))
    (g : C(X, ℝ)) :
    ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; signedPart π hπ Λ] =
      π (Λ (g.realToRCLike ℂ)) := by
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

private lemma toDual_surjective :
    Function.Surjective (VectorMeasure.regularSubmodule.toDual X ℂ) := by
  intro Λ
  have hre_norm : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
      (one_mul ‖z‖).symm ▸ Complex.abs_re_le_norm z
  have him_norm : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
      (one_mul ‖z‖).symm ▸ Complex.abs_im_le_norm z
  let σre := signedPart Complex.reCLM hre_norm Λ
  let σim := signedPart Complex.imCLM him_norm Λ
  let μ : ComplexMeasure X :=
    VectorMeasure.scalarMeasureOfReal σre +
      (Complex.I : ℂ) • VectorMeasure.scalarMeasureOfReal σim
  have hμ_reg : μ.variation.Regular := by
    have hr1 : (VectorMeasure.scalarMeasureOfReal σre : ComplexMeasure X).variation.Regular := by
      rw [VectorMeasure.variation_scalarMeasureOfReal]
      exact regular_variation_signedPart _ _ Λ
    have hr2 : (VectorMeasure.scalarMeasureOfReal σim : ComplexMeasure X).variation.Regular := by
      rw [VectorMeasure.variation_scalarMeasureOfReal]
      exact regular_variation_signedPart _ _ Λ
    exact VectorMeasure.regular_variation_add
  refine ⟨⟨μ, VectorMeasure.mem_regularSubmodule.mpr hμ_reg⟩, ?_⟩
  ext f
  let u : C(X, ℝ) := ⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩
  let v : C(X, ℝ) := ⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩
  have hf_eq : f = u.realToRCLike ℂ + (Complex.I : ℂ) • v.realToRCLike ℂ := by
    ext x; simp [u, v, mul_comm Complex.I, Complex.re_add_im]
  have heval : ∀ g : C(X, ℝ),
      VectorMeasure.regularSubmodule.toDual X ℂ ⟨μ, VectorMeasure.mem_regularSubmodule.mpr hμ_reg⟩
        (g.realToRCLike ℂ) = Λ (g.realToRCLike ℂ) := by
    intro g
    rw [VectorMeasure.regularSubmodule.toDual_apply]
    have hg_int (σ : SignedMeasure X) [IsFiniteMeasure σ.variation] :
        σ.Integrable (fun x ↦ g x) := g.integrable _
    have : IsFiniteMeasure σre.variation := VectorMeasure.isFiniteMeasure_variation _
    have : IsFiniteMeasure σim.variation := VectorMeasure.isFiniteMeasure_variation _
    have hint1 : (VectorMeasure.scalarMeasureOfReal σre : ComplexMeasure X).Integrable
        (fun x ↦ (g x : ℂ)) :=
      VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr (hg_int σre).ofReal
    have hint2 : ((Complex.I : ℂ) • VectorMeasure.scalarMeasureOfReal σim :
        ComplexMeasure X).Integrable (fun x ↦ (g x : ℂ)) := by
      rw [VectorMeasure.Integrable, VectorMeasure.variation_smul,
        VectorMeasure.variation_scalarMeasureOfReal]
      exact (hg_int σim).ofReal.smul_measure ENNReal.coe_ne_top
    have hofReal (σ : SignedMeasure X) [IsFiniteMeasure σ.variation] :
        ∫ᵛ x, (g x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.scalarMeasureOfReal σ] =
          (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; σ] : ℝ) := by
      have hre := VectorMeasure.re_integral_ofReal (μ := VectorMeasure.scalarMeasureOfReal σ)
        (𝕜 := ℂ) (f := g) (VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr (hg_int σ))
      have him := VectorMeasure.im_integral_ofReal (μ := VectorMeasure.scalarMeasureOfReal σ)
        (𝕜 := ℂ) (f := g) (VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr (hg_int σ))
      exact Complex.ext (by simpa using hre) (by simpa using him)
    change ∫ᵛ x, (g x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
      VectorMeasure.scalarMeasureOfReal σre +
      (Complex.I : ℂ) • VectorMeasure.scalarMeasureOfReal σim] = _
    rw [VectorMeasure.integral_add_vectorMeasure hint1 hint2,
      VectorMeasure.integral_smul_vectorMeasure_mul, hofReal σre, hofReal σim,
      integral_signedPart, integral_signedPart]
    change ↑(Λ (g.realToRCLike ℂ)).re + Complex.I * ↑(Λ (g.realToRCLike ℂ)).im = _
    rw [mul_comm Complex.I]
    exact Complex.re_add_im _
  rw [hf_eq, map_add, map_smul, map_add, map_smul, heval u, heval v]

/-- **Complex Riesz–Markov–Kakutani isometric isomorphism**: on a compact Hausdorff space `X`,
integration defines a `ℂ`-linear isometric equivalence between regular complex Borel measures
`VectorMeasure.regularSubmodule X ℂ` and `StrongDual ℂ C(X, ℂ)`. -/
def toDualLinearIsometryEquiv :
    VectorMeasure.regularSubmodule X ℂ ≃ₗᵢ[ℂ] StrongDual ℂ C(X, ℂ) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (VectorMeasure.regularSubmodule.toDual X ℂ).toLinearMap
      norm_map' := norm_toDual_eq_norm }
    toDual_surjective

theorem toDualLinearIsometryEquiv_apply (μ : VectorMeasure.regularSubmodule X ℂ) (f : C(X, ℂ)) :
    toDualLinearIsometryEquiv μ f =
      ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; (μ : ComplexMeasure X)] :=
  VectorMeasure.regularSubmodule.toDual_apply μ f

/-- The finite regular total-variation Borel measure `|μ|` associated to a bounded linear
functional `μ : StrongDual ℂ C(X, ℂ)`. -/
@[expose] def totalVariationMeasure (μ : StrongDual ℂ C(X, ℂ)) : Measure X :=
  ((toDualLinearIsometryEquiv.symm μ : VectorMeasure.regularSubmodule X ℂ) :
    ComplexMeasure X).variation

/-- The total-variation Borel measure `|μ|` of a bounded linear functional is finite. -/
instance isFiniteMeasure_totalVariationMeasure (μ : StrongDual ℂ C(X, ℂ)) :
    IsFiniteMeasure (totalVariationMeasure μ) :=
  VectorMeasure.isFiniteMeasure_variation _

/-- The total-variation Borel measure `|μ|` of a bounded linear functional is regular. -/
instance regular_totalVariationMeasure (μ : StrongDual ℂ C(X, ℂ)) :
    (totalVariationMeasure μ).Regular :=
  VectorMeasure.mem_regularSubmodule.mp (toDualLinearIsometryEquiv.symm μ).property

/-- The operator norm of `μ : StrongDual ℂ C(X, ℂ)` equals the total mass `|μ|(X)`. -/
theorem real_totalVariationMeasure_univ (μ : StrongDual ℂ C(X, ℂ)) :
    (totalVariationMeasure μ).real Set.univ = ‖μ‖ := by
  have h1 : ‖(toDualLinearIsometryEquiv (X := X)).symm μ‖ = ‖μ‖ :=
    (toDualLinearIsometryEquiv (X := X)).symm.norm_map μ
  rwa [VectorMeasure.regularSubmodule.norm_def] at h1

/-- The polar Radon–Nikodym phase `u : X → ℂ` of `μ` relative to `|μ|`, measurable everywhere,
satisfying `‖u x‖ = 1` `|μ|`-a.e. and `μ f = ∫ x, f x * u x ∂|μ|`. -/
@[expose] def rnPhase (μ : StrongDual ℂ C(X, ℂ)) : X → ℂ :=
  VectorMeasure.scalarRNDeriv
    ((toDualLinearIsometryEquiv.symm μ : VectorMeasure.regularSubmodule X ℂ) : ComplexMeasure X)
    (totalVariationMeasure μ)

@[fun_prop]
theorem measurable_rnPhase (μ : StrongDual ℂ C(X, ℂ)) : Measurable (rnPhase μ) :=
  VectorMeasure.measurable_scalarRNDeriv _ _

theorem integrable_rnPhase (μ : StrongDual ℂ C(X, ℂ)) :
    Integrable (rnPhase μ) (totalVariationMeasure μ) :=
  VectorMeasure.integrable_scalarRNDeriv _ _

/-- The polar Radon–Nikodym phase `rnPhase μ` has unit modulus `|μ|`-almost everywhere. -/
theorem ae_norm_rnPhase_eq_one (μ : StrongDual ℂ C(X, ℂ)) :
    ∀ᵐ x ∂(totalVariationMeasure μ), ‖rnPhase μ x‖ = 1 :=
  VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one _

/-- Polar representation `μ f = ∫ f · rnPhase μ ∂|μ|` for every `f ∈ C(X, ℂ)`. -/
theorem apply_eq_integral_rnPhase (μ : StrongDual ℂ C(X, ℂ)) (f : C(X, ℂ)) :
    μ f = ∫ x, f x * rnPhase μ x ∂(totalVariationMeasure μ) := by
  have hsymm := toDualLinearIsometryEquiv.apply_symm_apply μ
  have hdens : (totalVariationMeasure μ).withDensityᵥ (rnPhase μ) =
      ((toDualLinearIsometryEquiv.symm μ : VectorMeasure.regularSubmodule X ℂ) :
        ComplexMeasure X) :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv _ _ Measure.AbsolutelyContinuous.rfl
  calc μ f = toDualLinearIsometryEquiv (toDualLinearIsometryEquiv.symm μ) f := by rw [hsymm]
    _ = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ;
          (totalVariationMeasure μ).withDensityᵥ (rnPhase μ)] := by
      rw [toDualLinearIsometryEquiv_apply, hdens]
    _ = ∫ x, f x * rnPhase μ x ∂(totalVariationMeasure μ) :=
      VectorMeasure.integral_mul_withDensityᵥ (integrable_rnPhase μ)

/-- Pointwise bound `‖μ f‖ ≤ ∫ ‖f‖ ∂|μ|` for `f ∈ C(X, ℂ)`. -/
theorem norm_apply_le_integral_norm (μ : StrongDual ℂ C(X, ℂ)) (f : C(X, ℂ)) :
    ‖μ f‖ ≤ ∫ x, ‖f x‖ ∂(totalVariationMeasure μ) := by
  rw [apply_eq_integral_rnPhase]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  filter_upwards [ae_norm_rnPhase_eq_one μ] with x hx
  rw [norm_mul, hx, mul_one]

/-- Construct a `StrongDual ℂ C(X, ℂ)` from a positive measure `ρ` and an `L¹(ρ)` density `h`. -/
@[expose] def ofDensity (ρ : Measure X) (h : X → ℂ) (hh : Integrable h ρ) :
    StrongDual ℂ C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun f := ∫ x, f x * h x ∂ρ
      map_add' f g := by
        simp_rw [add_apply, add_mul]
        exact integral_add (hh.bdd_mul f.continuous.aestronglyMeasurable
          (ae_of_all _ f.norm_coe_le_norm))
          (hh.bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm))
      map_smul' c f := by
        simp only [smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
          RingHom.id_apply] }
    (∫ x, ‖h x‖ ∂ρ) fun f ↦ by
      calc ‖∫ x, f x * h x ∂ρ‖ ≤ ∫ x, ‖f x * h x‖ ∂ρ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖f‖ * ‖h x‖ ∂ρ := by
          refine integral_mono_ae
            (hh.bdd_mul f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)).norm
            (hh.norm.const_mul ‖f‖) (ae_of_all _ fun x ↦ ?_)
          dsimp only; rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)
        _ = (∫ x, ‖h x‖ ∂ρ) * ‖f‖ := by rw [integral_const_mul, mul_comm]

omit [T2Space X] in
@[simp, grind =]
theorem ofDensity_apply (ρ : Measure X) {h : X → ℂ} (hh : Integrable h ρ) (f : C(X, ℂ)) :
    ofDensity ρ h hh f = ∫ x, f x * h x ∂ρ :=
  rfl

/-- Total-variation measure of `ofDensity ρ h hh` equals `ρ.withDensity (‖h ·‖ₑ)`. -/
theorem totalVariationMeasure_ofDensity_eq (ρ : Measure X) [IsFiniteMeasure ρ] [ρ.Regular]
    {h : X → ℂ} (hh : Integrable h ρ) :
    totalVariationMeasure (ofDensity ρ h hh) = ρ.withDensity (fun x ↦ ‖h x‖ₑ) := by
  let ν : ComplexMeasure X := ρ.withDensityᵥ h
  have : IsFiniteMeasure (ρ.withDensity fun x ↦ ‖h x‖ₑ) := isFiniteMeasure_withDensity hh.2.ne
  have hreg : ν ∈ VectorMeasure.regularSubmodule X ℂ := by
    rw [VectorMeasure.mem_regularSubmodule, Measure.variation_withDensityᵥ hh]
    exact (withDensity_absolutelyContinuous ρ _).regular
  have hdual : VectorMeasure.regularSubmodule.toDual X ℂ ⟨ν, hreg⟩ = ofDensity ρ h hh := by
    ext f
    rw [VectorMeasure.regularSubmodule.toDual_apply]
    exact VectorMeasure.integral_mul_withDensityᵥ hh
  have hsymm : toDualLinearIsometryEquiv.symm (ofDensity ρ h hh) = ⟨ν, hreg⟩ :=
    (toDualLinearIsometryEquiv (X := X)).injective (ContinuousLinearMap.ext fun f ↦ by
      rw [(toDualLinearIsometryEquiv (X := X)).apply_symm_apply, toDualLinearIsometryEquiv_apply,
        ← VectorMeasure.regularSubmodule.toDual_apply]
      exact (DFunLike.congr_fun hdual f).symm)
  rw [totalVariationMeasure, hsymm]
  exact Measure.variation_withDensityᵥ hh

/-- The operator norm of `ofDensity ρ h hh` equals the `L¹(ρ)` norm `∫ ‖h‖ ∂ρ`. -/
theorem norm_ofDensity_eq (ρ : Measure X) [IsFiniteMeasure ρ] [ρ.Regular]
    {h : X → ℂ} (hh : Integrable h ρ) :
    ‖ofDensity ρ h hh‖ = ∫ x, ‖h x‖ ∂ρ := by
  have : IsFiniteMeasure (ρ.withDensity fun x ↦ ‖h x‖ₑ) := isFiniteMeasure_withDensity hh.2.ne
  rw [← real_totalVariationMeasure_univ, totalVariationMeasure_ofDensity_eq ρ hh,
    measureReal_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_norm_eq_lintegral_eNorm hh, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
      norm_nonneg _)]

private lemma measure_le_of_forall_integral_continuous_le (α β : Measure X)
    [IsFiniteMeasure α] [α.Regular] [IsFiniteMeasure β] [β.Regular]
    (h : ∀ g : C(X, ℝ), (∀ x, 0 ≤ g x) → ∫ x, g x ∂α ≤ ∫ x, g x ∂β) :
    α ≤ β := by
  have hcompact : ∀ K : Set X, IsCompact K → α K ≤ β K := by
    intro K hK
    have hopen : ∀ U : Set X, IsOpen U → K ⊆ U → α K ≤ β U := by
      intro U hU hKU
      obtain ⟨g, hgU, hgK, hgrange⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
        hK.isClosed (disjoint_compl_left_iff_subset.mpr hKU)
      have h1 : α.real K ≤ ∫ x, g x ∂α := by
        rw [← setIntegral_one_eq_measureReal]
        exact (setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top α K).ne))
          (g.integrable α).integrableOn hK.isClosed.measurableSet
          fun x hx ↦ (hgK hx).ge).trans
          (setIntegral_le_integral (g.integrable α) (ae_of_all _ fun x ↦ (hgrange x).1))
      have h2 : ∫ x, g x ∂β ≤ β.real U := by
        rw [← setIntegral_one_eq_measureReal, ← integral_indicator hU.measurableSet]
        refine integral_mono (g.integrable β)
          ((integrableOn_const (C := (1 : ℝ))
            (hs := (measure_lt_top β U).ne)).integrable_indicator hU.measurableSet) fun x ↦ ?_
        by_cases hx : x ∈ U
        · simp [hx, (hgrange x).2]
        · simp [hx, hgU hx]
      rw [← ofReal_measureReal (μ := α) (s := K), ← ofReal_measureReal (μ := β) (s := U)]
      exact ENNReal.ofReal_le_ofReal (h1.trans ((h g fun x ↦ (hgrange x).1).trans h2))
    rw [Set.measure_eq_iInf_isOpen K β]
    exact le_iInf fun U ↦ le_iInf fun hKU ↦ le_iInf fun hU ↦ hopen U hU hKU
  intro s
  rw [← measure_toMeasurable (μ := β) s]
  refine (measure_mono (subset_toMeasurable β s)).trans ?_
  rw [(measurableSet_toMeasurable β s).measure_eq_iSup_isCompact (μ := α)]
  exact iSup_le fun K ↦ iSup_le fun hKs ↦ iSup_le fun hK ↦ (hcompact K hK).trans (measure_mono hKs)

/-- If `‖μ f‖ ≤ ∫ ‖f‖ dρ` for every continuous function `f : C(X, ℂ)`, then `|μ| ≤ ρ`. -/
theorem totalVariationMeasure_le_of_forall_norm_le (μ : StrongDual ℂ C(X, ℂ))
    (ρ : Measure X) [IsFiniteMeasure ρ] [ρ.Regular]
    (h : ∀ f : C(X, ℂ), ‖μ f‖ ≤ ∫ x, ‖f x‖ ∂ρ) :
    totalVariationMeasure μ ≤ ρ := by
  refine measure_le_of_forall_integral_continuous_le _ _ fun g hg ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hg_pos : ∀ x, ‖g x‖ = g x := fun x ↦ Real.norm_of_nonneg (hg x)
  obtain ⟨G, hGpos, hGbound⟩ : ∃ G : ℝ, 0 < G ∧ ∀ x, g x ≤ G := by
    refine ⟨‖g‖ + 1, by positivity, fun x ↦ ?_⟩
    have hgx : g x ≤ ‖g‖ :=
      (le_abs_self (g x)).trans (Real.norm_eq_abs (g x) ▸ g.norm_coe_le_norm x)
    linarith
  obtain ⟨f, hf1, hfε⟩ := exists_continuous_norm_le_one_integral_sub_lt (totalVariationMeasure μ)
    (measurable_rnPhase μ).aestronglyMeasurable (ae_norm_rnPhase_eq_one μ) (div_pos hε hGpos)
  let gf : C(X, ℂ) := ⟨fun x ↦ (g x : ℂ) * f x,
    (Complex.continuous_ofReal.comp g.continuous).mul f.continuous⟩
  have h1 : ‖μ gf‖ ≤ ∫ x, g x ∂ρ := by
    refine (h gf).trans (integral_mono ((gf.integrable ρ).norm) (g.integrable ρ) fun x ↦ ?_)
    change ‖(g x : ℂ) * f x‖ ≤ g x
    rw [norm_mul, Complex.norm_real, hg_pos x]
    exact mul_le_of_le_one_right (hg x) (hf1 x)
  have h2 : ∫ x, g x ∂(totalVariationMeasure μ) - ‖μ gf‖ ≤
      ‖μ gf - (∫ x, g x ∂(totalVariationMeasure μ) : ℂ)‖ := by
    have := norm_sub_norm_le (∫ x, g x ∂(totalVariationMeasure μ) : ℂ) (μ gf)
    rw [integral_complex_ofReal] at this ⊢
    rwa [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hg), norm_sub_rev] at this
  have h3 : ‖μ gf - (∫ x, g x ∂(totalVariationMeasure μ) : ℂ)‖ < ε := by
    have hRHS : (∫ x, g x ∂(totalVariationMeasure μ) : ℂ) =
        ∫ x, (g x : ℂ) * (star (rnPhase μ x) * rnPhase μ x) ∂(totalVariationMeasure μ) := by
      have hae :
          (fun x ↦ (g x : ℂ) * (star (rnPhase μ x) * rnPhase μ x)) =ᵐ[totalVariationMeasure μ]
            fun x ↦ (g x : ℂ) :=
        (ae_norm_rnPhase_eq_one μ).mono fun x hx ↦ by
          dsimp only; rw [Complex.star_def, Complex.conj_mul', hx]; norm_num
      rw [integral_congr_ae hae, integral_complex_ofReal]
    have hint1 : Integrable (fun x ↦ gf x * rnPhase μ x) (totalVariationMeasure μ) :=
      (integrable_rnPhase μ).bdd_mul gf.continuous.aestronglyMeasurable
        (ae_of_all _ gf.norm_coe_le_norm)
    have hint2 : Integrable (fun x ↦ (g x : ℂ) * (star (rnPhase μ x) * rnPhase μ x))
        (totalVariationMeasure μ) :=
      Integrable.of_bound ((Complex.continuous_ofReal.comp g.continuous).aestronglyMeasurable.mul
        ((continuous_star.measurable.comp (measurable_rnPhase μ)).aestronglyMeasurable.mul
          (measurable_rnPhase μ).aestronglyMeasurable)) ‖g‖
        ((ae_norm_rnPhase_eq_one μ).mono fun x hx ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, hx, mul_one,
            mul_one]
          exact g.norm_coe_le_norm x)
    rw [apply_eq_integral_rnPhase μ gf, hRHS, ← integral_sub hint1 hint2]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hint_rhs : Integrable (fun x ↦ G * ‖f x - star (rnPhase μ x)‖)
        (totalVariationMeasure μ) :=
      (((f.integrable _).sub (Integrable.of_bound
        (continuous_star.measurable.comp (measurable_rnPhase μ)).aestronglyMeasurable 1
        ((ae_norm_rnPhase_eq_one μ).mono fun x hx ↦ by simp [hx]))).norm).const_mul G
    have hle_int := integral_mono_ae (hint1.sub hint2).norm hint_rhs <|
      (ae_norm_rnPhase_eq_one μ).mono fun x hx ↦ by
        have hfac : gf x * rnPhase μ x -
            (g x : ℂ) * (star (rnPhase μ x) * rnPhase μ x) =
            (g x : ℂ) * (f x - star (rnPhase μ x)) * rnPhase μ x := by
          change (g x : ℂ) * f x * rnPhase μ x - _ = _; ring
        dsimp only [Pi.sub_apply]
        rw [hfac, norm_mul, norm_mul, hx, mul_one, Complex.norm_real, hg_pos x]
        exact mul_le_mul_of_nonneg_right (hGbound x) (norm_nonneg _)
    calc ∫ x, ‖gf x * rnPhase μ x -
          (g x : ℂ) * (star (rnPhase μ x) * rnPhase μ x)‖ ∂(totalVariationMeasure μ)
        ≤ G * ∫ x, ‖f x - star (rnPhase μ x)‖ ∂(totalVariationMeasure μ) := by
          simpa [integral_const_mul] using hle_int
      _ < G * (ε / G) := mul_lt_mul_of_pos_left hfε hGpos
      _ = ε := mul_div_cancel₀ ε hGpos.ne'
  linarith

/-- **Weak-* domination of total variation**: if `ν` lies in the weak-* closure of a set `S`
whose elements are uniformly dominated in variation by a regular finite measure `ρ`, then
`|ν| ≤ ρ`. -/
theorem totalVariationMeasure_le_of_mem_closure {S : Set (WeakDual ℂ C(X, ℂ))}
    (ρ : Measure X) [IsFiniteMeasure ρ] [ρ.Regular]
    (hS : ∀ σ ∈ S, totalVariationMeasure (WeakDual.toStrongDual σ) ≤ ρ)
    {ν : WeakDual ℂ C(X, ℂ)} (hν : ν ∈ closure S) :
    totalVariationMeasure (WeakDual.toStrongDual ν) ≤ ρ := by
  refine totalVariationMeasure_le_of_forall_norm_le _ ρ fun f ↦ ?_
  have hclosed : IsClosed {ψ : WeakDual ℂ C(X, ℂ) | ‖ψ f‖ ≤ ∫ x, ‖f x‖ ∂ρ} :=
    isClosed_le (WeakDual.continuous_eval continuous_id f).norm continuous_const
  refine closure_minimal (fun σ hσ ↦ ?_) hclosed hν
  exact (norm_apply_le_integral_norm (WeakDual.toStrongDual σ) f).trans
    (integral_mono_measure (hS σ hσ) (ae_of_all _ fun _ ↦ norm_nonneg _) (f.integrable ρ).norm)

private lemma ac_le_totalVariation (μ : StrongDual ℂ C(X, ℂ)) (m : Measure X) [IsFiniteMeasure m] :
    m.withDensity ((totalVariationMeasure μ).rnDeriv m) ≤ totalVariationMeasure μ := by
  conv_rhs => rw [← Measure.rnDeriv_add_singularPart (totalVariationMeasure μ) m]
  exact Measure.le_add_right le_rfl

private lemma sing_le_totalVariation (μ : StrongDual ℂ C(X, ℂ)) (m : Measure X)
    [IsFiniteMeasure m] : (totalVariationMeasure μ).singularPart m ≤ totalVariationMeasure μ := by
  conv_rhs => rw [← Measure.rnDeriv_add_singularPart (totalVariationMeasure μ) m]
  exact Measure.le_add_left le_rfl

/-- The absolutely continuous part of `μ` with respect to `m`. -/
def acPart (μ : StrongDual ℂ C(X, ℂ)) (m : Measure X) [IsFiniteMeasure m] : StrongDual ℂ C(X, ℂ) :=
  have : IsFiniteMeasure (m.withDensity ((totalVariationMeasure μ).rnDeriv m)) :=
    isFiniteMeasure_of_le _ (ac_le_totalVariation μ m)
  ofDensity (m.withDensity ((totalVariationMeasure μ).rnDeriv m)) (rnPhase μ)
    ((integrable_rnPhase μ).mono_measure (ac_le_totalVariation μ m))

/-- The singular part of `μ` with respect to `m`. -/
def singPart (μ : StrongDual ℂ C(X, ℂ)) (m : Measure X) [IsFiniteMeasure m] :
    StrongDual ℂ C(X, ℂ) :=
  have : IsFiniteMeasure ((totalVariationMeasure μ).singularPart m) :=
    isFiniteMeasure_of_le _ (sing_le_totalVariation μ m)
  ofDensity ((totalVariationMeasure μ).singularPart m) (rnPhase μ)
    ((integrable_rnPhase μ).mono_measure (sing_le_totalVariation μ m))

/-- The `L¹(m)` Radon–Nikodym density representing `acPart μ m`. -/
@[expose] def acDensity (μ : StrongDual ℂ C(X, ℂ)) (m : Measure X) : X → ℂ :=
  fun x ↦ (((totalVariationMeasure μ).rnDeriv m x).toReal : ℂ) * rnPhase μ x

/-- Lebesgue decomposition of a bounded linear functional: `acPart μ m + singPart μ m = μ`. -/
theorem acPart_add_singPart (μ : StrongDual ℂ C(X, ℂ)) (m : Measure X) [IsFiniteMeasure m] :
    acPart μ m + singPart μ m = μ := by
  ext f
  have hle_ac := ac_le_totalVariation μ m
  have hle_s := sing_le_totalVariation μ m
  have : IsFiniteMeasure (m.withDensity ((totalVariationMeasure μ).rnDeriv m)) :=
    isFiniteMeasure_of_le _ hle_ac
  have : IsFiniteMeasure ((totalVariationMeasure μ).singularPart m) :=
    isFiniteMeasure_of_le _ hle_s
  have hint : Integrable (fun x ↦ f x * rnPhase μ x) (totalVariationMeasure μ) :=
    (integrable_rnPhase μ).bdd_mul f.continuous.aestronglyMeasurable
      (ae_of_all _ f.norm_coe_le_norm)
  rw [add_apply, acPart, singPart, ofDensity_apply, ofDensity_apply,
    ← integral_add_measure (hint.mono_measure hle_ac) (hint.mono_measure hle_s),
    Measure.rnDeriv_add_singularPart, apply_eq_integral_rnPhase]

/-- The total-variation measure of `acPart μ m` is absolutely continuous with respect to `m`. -/
theorem totalVariationMeasure_acPart_absolutelyContinuous (μ : StrongDual ℂ C(X, ℂ))
    (m : Measure X) [IsFiniteMeasure m] : totalVariationMeasure (acPart μ m) ≪ m := by
  have hle := ac_le_totalVariation μ m
  have : IsFiniteMeasure (m.withDensity ((totalVariationMeasure μ).rnDeriv m)) :=
    isFiniteMeasure_of_le _ hle
  have : (m.withDensity ((totalVariationMeasure μ).rnDeriv m)).Regular :=
    (Measure.absolutelyContinuous_of_le hle).regular
  rw [acPart, totalVariationMeasure_ofDensity_eq]
  exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous m _)

/-- The total-variation measure of `singPart μ m` is mutually singular with respect to `m`. -/
theorem totalVariationMeasure_singPart_mutuallySingular (μ : StrongDual ℂ C(X, ℂ))
    (m : Measure X) [IsFiniteMeasure m] : totalVariationMeasure (singPart μ m) ⟂ₘ m := by
  have hle := sing_le_totalVariation μ m
  have : IsFiniteMeasure ((totalVariationMeasure μ).singularPart m) :=
    isFiniteMeasure_of_le _ hle
  have : ((totalVariationMeasure μ).singularPart m).Regular :=
    (Measure.absolutelyContinuous_of_le hle).regular
  rw [singPart, totalVariationMeasure_ofDensity_eq]
  exact (Measure.mutuallySingular_singularPart _ m).mono_ac
    (withDensity_absolutelyContinuous _ _) Measure.AbsolutelyContinuous.rfl

/-- Norm additivity in the Lebesgue decomposition of a bounded linear functional:
`‖acPart μ m‖ + ‖singPart μ m‖ = ‖μ‖`. -/
theorem norm_acPart_add_norm_singPart (μ : StrongDual ℂ C(X, ℂ)) (m : Measure X)
    [IsFiniteMeasure m] : ‖acPart μ m‖ + ‖singPart μ m‖ = ‖μ‖ := by
  set ρ := totalVariationMeasure μ
  set ρ_ac := m.withDensity (ρ.rnDeriv m)
  set ρ_s := ρ.singularPart m
  have hle_ac := ac_le_totalVariation μ m
  have hle_s := sing_le_totalVariation μ m
  have : IsFiniteMeasure ρ_ac := isFiniteMeasure_of_le _ hle_ac
  have : IsFiniteMeasure ρ_s := isFiniteMeasure_of_le _ hle_s
  have : ρ_ac.Regular := (Measure.absolutelyContinuous_of_le hle_ac).regular
  have : ρ_s.Regular := (Measure.absolutelyContinuous_of_le hle_s).regular
  have hnorm (ν : Measure X) [IsFiniteMeasure ν] [ν.Regular] (hle : ν ≤ ρ) :
      ‖ofDensity ν (rnPhase μ) ((integrable_rnPhase μ).mono_measure hle)‖ = ν.real Set.univ := by
    have hae : ∀ᵐ x ∂ν, ‖rnPhase μ x‖ = 1 :=
      (Measure.ae_le_iff_absolutelyContinuous.mpr (Measure.absolutelyContinuous_of_le hle))
        (ae_norm_rnPhase_eq_one μ)
    rw [norm_ofDensity_eq]
    calc ∫ x, ‖rnPhase μ x‖ ∂ν = ∫ _ : X, (1 : ℝ) ∂ν := integral_congr_ae hae
      _ = ν.real Set.univ := by simp
  rw [acPart, singPart, hnorm ρ_ac hle_ac, hnorm ρ_s hle_s, ← real_totalVariationMeasure_univ,
    measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top ρ_ac Set.univ) (measure_ne_top ρ_s Set.univ),
    ← add_apply, Measure.rnDeriv_add_singularPart ρ m]

/-- The Radon–Nikodym density `acDensity μ m` is integrable with respect to `m`. -/
theorem integrable_acDensity (μ : StrongDual ℂ C(X, ℂ)) (m : Measure X) [IsFiniteMeasure m] :
    Integrable (acDensity μ m) m := by
  set ρ := totalVariationMeasure μ
  have hm : MeasurableSet {x | ‖rnPhase μ x‖ ≠ 1} :=
    (measurable_rnPhase μ).norm (measurableSet_singleton 1).compl
  have hnull : ∫⁻ x in {x | ‖rnPhase μ x‖ ≠ 1}, ρ.rnDeriv m x ∂m = 0 := by
    rw [← withDensity_apply _ hm]
    exact ae_iff.mp ((Measure.absolutelyContinuous_of_le (ac_le_totalVariation μ m)).ae_le
      (ae_norm_rnPhase_eq_one μ))
  have hae_zero : ∀ᵐ x ∂m, x ∈ {x | ‖rnPhase μ x‖ ≠ 1} → ρ.rnDeriv m x = 0 :=
    (setLIntegral_eq_zero_iff hm (Measure.measurable_rnDeriv ρ m)).mp hnull
  have hm_dens : AEStronglyMeasurable (acDensity μ m) m :=
    ((Complex.continuous_ofReal.measurable.comp
      (Measure.measurable_rnDeriv ρ m).ennreal_toReal).mul
        (measurable_rnPhase μ)).aestronglyMeasurable
  refine (Measure.integrable_toReal_rnDeriv (μ := ρ) (ν := m)).mono' hm_dens
    (hae_zero.mono fun x hx ↦ ?_)
  rw [acDensity, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  by_cases h1 : ‖rnPhase μ x‖ = 1
  · rw [h1, mul_one]
  · rw [hx h1]; simp

/-- Integral representation of `acPart μ m` against `m` via `acDensity μ m`. -/
theorem acPart_apply_eq_integral (μ : StrongDual ℂ C(X, ℂ)) (m : Measure X) [IsFiniteMeasure m]
    (f : C(X, ℂ)) : acPart μ m f = ∫ x, f x * acDensity μ m x ∂m := by
  have : IsFiniteMeasure (m.withDensity ((totalVariationMeasure μ).rnDeriv m)) :=
    isFiniteMeasure_of_le _ (ac_le_totalVariation μ m)
  rw [acPart, ofDensity_apply, integral_withDensity_eq_integral_toReal_smul₀
    (Measure.measurable_rnDeriv _ m).aemeasurable (Measure.rnDeriv_lt_top _ m)]
  congr 1; ext x; rw [Complex.real_smul, acDensity]; ring

end RieszMarkovKakutani

end ComplexRadon

end MeasureTheory
