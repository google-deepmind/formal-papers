module

public import PaperLib.Probability.StochasticProcess.FbmSobolevDensity
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Fractional Brownian Motion: Paley–Wiener Embedding and Cameron–Martin Space

For Hurst parameter `0 < H < 1 / 2`, this module builds the Gaussian reproducing kernel Hilbert
space and intrinsic Cameron–Martin Hilbert space for fractional Brownian motion on `[0, 1]` on top
of the fractional Sobolev realization `FbmSobolevSpace H hH0 hH1` and Bardina–Jolis indicator-span
density (`FbmSobolevSpace.dense_indicatorSpan`):

1. **Paley–Wiener isometric embedding (`fbmPaleyWiener`)**: for any fractional Brownian motion
   `hX : IsFractionalBrownianMotion H X P`, constructs the real-linear isometry
   `fbmPaleyWiener hH0 hH1 hX : FbmSobolevSpace H hH0 hH1 →ₗᵢ[ℝ] Lp ℝ 2 P` sending
   `1_{[0, t]} ↦ X_t`, evaluates it on interval indicators and dyadic step functions, proves
   zero mean, exact covariance, joint centered Gaussianity with finite coordinate sums, centered
   Gaussian law `N(0, ‖u‖²)`, and identifies its range with the closed linear span of
   `{X_t : t ∈ [0, 1]}` in `L²(P)`.
2. **Intrinsic Cameron–Martin space (`FbmIntrinsicCM`) and isomorphism (`fbmCMIso`)**: defines
   the continuous `H`-Hölder Cameron–Martin path `fbmCMPath u : C(Set.Icc (0 : ℝ≥0) 1, ℝ)` via
   `t ↦ ⟪u, 1_{[0, t]}⟫_ℝ`, equips its range `FbmIntrinsicCM H hH0 hH1` with its complete real
   Hilbert space structure, constructs the canonical isometric isomorphism `fbmCMIso`, and
   characterizes membership and inner products via the closed `L²(P)` Gaussian span of `X`.

## Main declarations

* `ProbabilityTheory.IsFractionalBrownianMotion.memLp_two`,
  `ProbabilityTheory.fbmPaleyWiener`, `ProbabilityTheory.fbmPaleyWiener_indicator`,
  `ProbabilityTheory.fbmPaleyWiener_indicator_ae`,
  `ProbabilityTheory.fbmPaleyWiener_indicatorIoc_ae`,
  `ProbabilityTheory.fbmPaleyWiener_dyadicStep_ae`,
  `ProbabilityTheory.integral_fbmPaleyWiener`,
  `ProbabilityTheory.inner_fbmPaleyWiener`,
  `ProbabilityTheory.integral_fbmPaleyWiener_mul`,
  `ProbabilityTheory.integral_fbmPaleyWiener_mul_eval`,
  `ProbabilityTheory.hasLaw_add_fbmPaleyWiener_sum`,
  `ProbabilityTheory.hasLaw_fbmPaleyWiener`,
  `ProbabilityTheory.range_fbmPaleyWiener_eq_closedSpan`.
* `ProbabilityTheory.fbmCMPath`, `ProbabilityTheory.fbmCMPath_apply`,
  `ProbabilityTheory.fbmCMPath_zero`, `ProbabilityTheory.fbmCMPath_holder`,
  `ProbabilityTheory.fbmCMPath_injective`, `ProbabilityTheory.fbmCMPath_eq_integral`,
  `ProbabilityTheory.FbmIntrinsicCM`, `ProbabilityTheory.fbmCMIso`,
  `ProbabilityTheory.mem_fbmIntrinsicCM_iff_exists_closedSpan`,
  `ProbabilityTheory.FbmIntrinsicCM.inner_eq_L2_inner`.

## References

* Horatio Boedihardjo, Xi Geng, *On the lack of Gaussian tail for rough line integrals along
  fractional Brownian paths*, arXiv:2206.12161 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

/-! ### Private measure-theoretic and Gaussian helpers -/

section PrivateHelpers

private abbrev UnitIcc : Type := Set.Icc (0 : ℝ≥0) 1

private lemma isProbMap {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α} (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma coeFn_finset_sum_lp {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ι) (f : ι → Lp ℝ 2 P) :
    (⇑(∑ i ∈ s, f i) : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ i ∈ s, (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω; simpa using hω
  | @insert i s hi ih =>
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with ω hadd hsum
    simp only [Finset.sum_insert hi, Pi.add_apply, hadd, hsum]

private lemma hasLaw_gaussianReal_of_tendsto_Lp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z_seq : ℕ → Ω → ℝ} {Z_lp : Lp ℝ 2 P}
    (hG : ∀ n, HasGaussianLaw (Z_seq n) P) (hmean : ∀ n, ∫ ω, Z_seq n ω ∂P = 0)
    (htend : Tendsto (fun n ↦ ((hG n).memLp_two).toLp (Z_seq n)) atTop (𝓝 Z_lp)) :
    HasLaw (⇑Z_lp) (gaussianReal 0 (‖Z_lp‖ ^ 2).toNNReal) P := by
  have hZ_aemeas : AEMeasurable (⇑Z_lp) P := (Lp.aestronglyMeasurable Z_lp).aemeasurable
  have := isProbMap hZ_aemeas
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  have hae_sub : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Z_seq (φ k) ω) atTop (𝓝 (⇑Z_lp ω)) := by
    filter_upwards [hφ_ae, ae_all_iff.mpr fun n ↦ MemLp.coeFn_toLp ((hG n).memLp_two)]
      with ω hω hcoe
    exact hω.congr fun k ↦ hcoe (φ k)
  have hvar_eq (n : ℕ) : Var[Z_seq n; P] = ‖((hG n).memLp_two).toLp (Z_seq n)‖ ^ 2 := by
    rw [variance_eq_integral (hG n).aemeasurable, hmean n, ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    exact integral_congr_ae
      ((MemLp.coeFn_toLp ((hG n).memLp_two)).mono fun ω hω ↦ by simp [hω, sq])
  have hvar_lim : Tendsto (fun k ↦ Var[Z_seq (φ k); P]) atTop (𝓝 (‖Z_lp‖ ^ 2)) := by
    simp_rw [hvar_eq]; exact ((htend.comp hφ_mono.tendsto_atTop).norm).pow 2
  refine ⟨hZ_aemeas, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  have hchar_seq (k : ℕ) :
      charFun (P.map (Z_seq (φ k))) u =
        Complex.exp (-(Var[Z_seq (φ k); P] : ℂ) * (u : ℂ) ^ 2 / 2) := by
    have hlaw : P.map (Z_seq (φ k)) = gaussianReal 0 (Var[Z_seq (φ k); P]).toNNReal := by
      have h := (hG (φ k)).map_eq_gaussianReal
      rwa [hmean (φ k)] at h
    rw [hlaw, charFun_gaussianReal, show (((Var[Z_seq (φ k); P]).toNNReal : ℝ≥0) : ℂ) =
      (Var[Z_seq (φ k); P] : ℂ) by exact_mod_cast Real.coe_toNNReal _ (variance_nonneg _ _)]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]; congr 1; ring
  have hchar_rhs : Tendsto (fun k ↦ charFun (P.map (Z_seq (φ k))) u) atTop
      (𝓝 (charFun (gaussianReal 0 (‖Z_lp‖ ^ 2).toNNReal) u)) := by
    simp_rw [hchar_seq]; rw [charFun_gaussianReal,
      show (((‖Z_lp‖ ^ 2).toNNReal : ℝ≥0) : ℂ) = (‖Z_lp‖ ^ 2 : ℂ) by
        exact_mod_cast Real.coe_toNNReal _ (sq_nonneg _),
      show Complex.exp ((u : ℂ) * (0 : ℝ) * Complex.I - (‖Z_lp‖ ^ 2 : ℂ) * (u : ℂ) ^ 2 / 2) =
        Complex.exp (-((‖Z_lp‖ ^ 2 : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2) by congr 1; push_cast; ring]
    exact ((by fun_prop : Continuous fun r : ℝ ↦
      Complex.exp (-(r : ℂ) * (u : ℂ) ^ 2 / 2)).tendsto (‖Z_lp‖ ^ 2)).comp hvar_lim
  have hchar_lhs : Tendsto (fun k ↦ charFun (P.map (Z_seq (φ k))) u) atTop
      (𝓝 (charFun (P.map (⇑Z_lp)) u)) := by
    have hc : Continuous (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) := by fun_prop
    simp_rw [charFun_apply_real, integral_map (hG _).aemeasurable hc.aestronglyMeasurable,
      integral_map hZ_aemeas hc.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hc.measurable.comp_aemeasurable (hG (φ k)).aemeasurable).aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [show (u : ℂ) * (Z_seq (φ k) ω : ℂ) * Complex.I =
            ((u * Z_seq (φ k) ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
      (hae_sub.mono fun ω hω ↦ (hc.tendsto _).comp hω)
  exact tendsto_nhds_unique hchar_lhs hchar_rhs

end PrivateHelpers

/-! ### 1. Paley–Wiener isometric embedding -/

section PaleyWiener

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- Every coordinate `X t` of a fractional Brownian motion lies in `L²(P)`. -/
theorem IsFractionalBrownianMotion.memLp_two (hX : IsFractionalBrownianMotion H X P) (t : ℝ≥0) :
    MemLp (X t) 2 P :=
  (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

private lemma inner_toLp_eval (hX : IsFractionalBrownianMotion H X P) (s t : ℝ≥0) :
    ⟪(hX.memLp_two s).toLp (X s), (hX.memLp_two t).toLp (X t)⟫_ℝ = fbmCov H s t := by
  rw [L2.inner_def, ← hX.covariance_eval s t, covariance]
  simp only [hX.integral_eval s, hX.integral_eval t, sub_zero, RCLike.inner_apply, conj_trivial]
  refine integral_congr_ae ?_
  filter_upwards [(hX.memLp_two s).coeFn_toLp, (hX.memLp_two t).coeFn_toLp] with ω hs ht
  rw [hs, ht, mul_comm]

private def indicatorSpan (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    Submodule ℝ (FbmSobolevSpace H hH0 hH1) :=
  Submodule.span ℝ
    (Set.range fun t : UnitIcc ↦ FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2)

private lemma denseRange_indicatorSpan_subtypeL (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    DenseRange (indicatorSpan hH0 hH1).subtypeL := by
  intro u
  have hmem : u ∈ ((indicatorSpan hH0 hH1).topologicalClosure : Set _) := by
    rw [indicatorSpan, FbmSobolevSpace.dense_indicatorSpan hH0 hH1]
    trivial
  have hrange : Set.range (indicatorSpan hH0 hH1).subtypeL = (indicatorSpan hH0 hH1 : Set _) := by
    ext x
    simp
  rw [hrange, ← Submodule.topologicalClosure_coe]
  exact hmem

private lemma norm_linearCombination_toLp_eq (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (c : UnitIcc →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ (fun t : UnitIcc ↦ (hX.memLp_two t.val).toLp (X t.val)) c‖ =
      ‖Finsupp.linearCombination ℝ
        (fun t : UnitIcc ↦ FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2) c‖ := by
  have hsq :
      ‖Finsupp.linearCombination ℝ (fun t : UnitIcc ↦ (hX.memLp_two t.val).toLp (X t.val)) c‖ ^ 2 =
        ‖Finsupp.linearCombination ℝ
          (fun t : UnitIcc ↦ FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2) c‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, Finsupp.linearCombination_apply, Finsupp.sum,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [inner_toLp_eval hX, FbmSobolevSpace.inner_indicator_indicator]
  nlinarith [norm_nonneg
    (Finsupp.linearCombination ℝ (fun t : UnitIcc ↦ (hX.memLp_two t.val).toLp (X t.val)) c),
    norm_nonneg (Finsupp.linearCombination ℝ
      (fun t : UnitIcc ↦ FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2) c)]

private def fbmPaleyWienerOnSpan (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) : indicatorSpan hH0 hH1 →ₗᵢ[ℝ] Lp ℝ 2 P :=
  let φ : UnitIcc → FbmSobolevSpace H hH0 hH1 :=
    fun t ↦ FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2
  let ψ : UnitIcc → Lp ℝ 2 P := fun t ↦ (hX.memLp_two t.val).toLp (X t.val)
  let huniq : ∀ c₁ c₂ : UnitIcc →₀ ℝ,
      Finsupp.linearCombination ℝ φ c₁ = Finsupp.linearCombination ℝ φ c₂ →
      Finsupp.linearCombination ℝ ψ c₁ = Finsupp.linearCombination ℝ ψ c₂ := fun c₁ c₂ h ↦ by
    have h0 : ‖Finsupp.linearCombination ℝ ψ (c₁ - c₂)‖ = 0 := by
      rw [norm_linearCombination_toLp_eq hH0 hH1 hX, map_sub, h, sub_self, norm_zero]
    exact sub_eq_zero.mp (by rwa [← map_sub, ← norm_eq_zero])
  let chooseC (x : indicatorSpan hH0 hH1) : UnitIcc →₀ ℝ :=
    (Finsupp.mem_span_range_iff_exists_finsupp.mp x.property).choose
  have hchooseC (x : indicatorSpan hH0 hH1) : Finsupp.linearCombination ℝ φ (chooseC x) = x.val :=
    (Finsupp.mem_span_range_iff_exists_finsupp.mp x.property).choose_spec
  { toFun := fun x ↦ Finsupp.linearCombination ℝ ψ (chooseC x)
    map_add' := fun x y ↦ by
      rw [← map_add]
      exact huniq _ _ (by rw [hchooseC, map_add, hchooseC, hchooseC]; rfl)
    map_smul' := fun r x ↦ by
      simp only [RingHom.id_apply, ← map_smul]
      exact huniq _ _ (by rw [hchooseC, map_smul, hchooseC]; rfl)
    norm_map' := fun x ↦ by
      change ‖Finsupp.linearCombination ℝ ψ (chooseC x)‖ = ‖(x : _)‖
      rw [norm_linearCombination_toLp_eq hH0 hH1 hX, hchooseC]; rfl }

private lemma fbmPaleyWienerOnSpan_indicator (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (t : UnitIcc) :
    fbmPaleyWienerOnSpan hH0 hH1 hX
      ⟨FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2, Submodule.subset_span ⟨t, rfl⟩⟩ =
      (hX.memLp_two t.val).toLp (X t.val) := by
  let φ : UnitIcc → FbmSobolevSpace H hH0 hH1 :=
    fun s ↦ FbmSobolevSpace.indicator hH0 hH1 s.val s.property.2
  let ψ : UnitIcc → Lp ℝ 2 P := fun s ↦ (hX.memLp_two s.val).toLp (X s.val)
  have hspec := (Finsupp.mem_span_range_iff_exists_finsupp.mp
    (Submodule.subset_span (R := ℝ) ⟨t, rfl⟩ : φ t ∈ indicatorSpan hH0 hH1)).choose_spec
  let c := (Finsupp.mem_span_range_iff_exists_finsupp.mp
    (Submodule.subset_span (R := ℝ) ⟨t, rfl⟩ : φ t ∈ indicatorSpan hH0 hH1)).choose
  have h0 : ‖Finsupp.linearCombination ℝ ψ (c - Finsupp.single t 1)‖ = 0 := by
    rw [norm_linearCombination_toLp_eq hH0 hH1 hX, map_sub, Finsupp.linearCombination_single,
      one_smul]
    change ‖Finsupp.linearCombination ℝ φ c - φ t‖ = 0
    rw [Finsupp.linearCombination_apply, hspec, sub_self, norm_zero]
  have heq : Finsupp.linearCombination ℝ ψ c = Finsupp.linearCombination ℝ ψ (Finsupp.single t 1) :=
    sub_eq_zero.mp (by rwa [← map_sub, ← norm_eq_zero])
  simpa [fbmPaleyWienerOnSpan, ψ, Finsupp.linearCombination_single, one_smul] using heq

private def fbmPaleyWienerCLM (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) :
    FbmSobolevSpace H hH0 hH1 →L[ℝ] Lp ℝ 2 P :=
  (fbmPaleyWienerOnSpan hH0 hH1 hX).toContinuousLinearMap.extend (indicatorSpan hH0 hH1).subtypeL

/-- **Paley–Wiener isometric embedding** for fractional Brownian motion with Hurst parameter
`0 < H < 1 / 2`: the unique real-linear isometry `FbmSobolevSpace H hH0 hH1 →ₗᵢ[ℝ] Lp ℝ 2 P`
mapping each interval indicator `1_{[0, t]}` (`0 ≤ t ≤ 1`) to `X t` in `L²(P)`. -/
def fbmPaleyWiener (hH0 : 0 < H) (hH1 : H < 1 / 2) (hX : IsFractionalBrownianMotion H X P) :
    FbmSobolevSpace H hH0 hH1 →ₗᵢ[ℝ] Lp ℝ 2 P where
  toLinearMap := (fbmPaleyWienerCLM hH0 hH1 hX).toLinearMap
  norm_map' u := by
    have hd := denseRange_indicatorSpan_subtypeL hH0 hH1
    have hu : IsUniformInducing (indicatorSpan hH0 hH1).subtypeL := ⟨rfl⟩
    refine hd.induction_on u (isClosed_eq
      (continuous_norm.comp (fbmPaleyWienerCLM hH0 hH1 hX).continuous) continuous_norm) fun x ↦ ?_
    change ‖fbmPaleyWienerCLM hH0 hH1 hX ((indicatorSpan hH0 hH1).subtypeL x)‖ = ‖(x : _)‖
    rw [fbmPaleyWienerCLM,
      (fbmPaleyWienerOnSpan hH0 hH1 hX).toContinuousLinearMap.extend_eq hd hu x]
    exact (fbmPaleyWienerOnSpan hH0 hH1 hX).norm_map x

/-- On each interval indicator `1_{[0, t]}` (`t ≤ 1`), `fbmPaleyWiener` recovers `(X t)` in `L²(P)`.
-/
@[simp]
theorem fbmPaleyWiener_indicator (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (t : ℝ≥0) (ht : t ≤ 1) :
    fbmPaleyWiener hH0 hH1 hX (FbmSobolevSpace.indicator hH0 hH1 t ht) =
      (hX.memLp_two t).toLp (X t) := by
  have hd := denseRange_indicatorSpan_subtypeL hH0 hH1
  have hu : IsUniformInducing (indicatorSpan hH0 hH1).subtypeL := ⟨rfl⟩
  let x : indicatorSpan hH0 hH1 :=
    ⟨FbmSobolevSpace.indicator hH0 hH1 t ht, Submodule.subset_span ⟨⟨t, ⟨zero_le, ht⟩⟩, rfl⟩⟩
  change fbmPaleyWienerCLM hH0 hH1 hX ((indicatorSpan hH0 hH1).subtypeL x) = _
  rw [fbmPaleyWienerCLM,
    (fbmPaleyWienerOnSpan hH0 hH1 hX).toContinuousLinearMap.extend_eq hd hu x]
  exact fbmPaleyWienerOnSpan_indicator hH0 hH1 hX ⟨t, ⟨zero_le, ht⟩⟩

/-- Almost-everywhere evaluation of `fbmPaleyWiener` on `indicator hH0 hH1 t ht`. -/
theorem fbmPaleyWiener_indicator_ae (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (t : ℝ≥0) (ht : t ≤ 1) :
    (fbmPaleyWiener hH0 hH1 hX (FbmSobolevSpace.indicator hH0 hH1 t ht) : Ω → ℝ) =ᵐ[P] X t := by
  rw [fbmPaleyWiener_indicator hH0 hH1 hX t ht]
  exact (hX.memLp_two t).coeFn_toLp

/-- Almost-everywhere evaluation of `fbmPaleyWiener` on a half-open interval indicator
`1_{(a, b]}` (`0 ≤ a ≤ b ≤ 1`) equals the increment `X b - X a`. -/
theorem fbmPaleyWiener_indicatorIoc_ae (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (fbmPaleyWiener hH0 hH1 hX (FbmSobolevSpace.indicatorIoc hH0 hH1 ha hab hb) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ X ⟨b, ha.trans hab⟩ ω - X ⟨a, ha⟩ ω := by
  let sa : ℝ≥0 := ⟨a, ha⟩
  let sb : ℝ≥0 := ⟨b, ha.trans hab⟩
  have hsa : sa ≤ 1 := NNReal.coe_le_one.mp (hab.trans hb)
  have hsb : sb ≤ 1 := NNReal.coe_le_one.mp hb
  have hsub :
      FbmSobolevSpace.indicator hH0 hH1 sb hsb - FbmSobolevSpace.indicator hH0 hH1 sa hsa =
        FbmSobolevSpace.indicatorIoc hH0 hH1 ha hab hb :=
    FbmSobolevSpace.indicator_sub_eq_indicatorIoc hH0 hH1 hsa hsb (NNReal.coe_le_coe.mp hab)
  rw [← hsub, map_sub]
  filter_upwards [Lp.coeFn_sub
      (fbmPaleyWiener hH0 hH1 hX (FbmSobolevSpace.indicator hH0 hH1 sb hsb))
      (fbmPaleyWiener hH0 hH1 hX (FbmSobolevSpace.indicator hH0 hH1 sa hsa)),
    fbmPaleyWiener_indicator_ae hH0 hH1 hX sb hsb,
    fbmPaleyWiener_indicator_ae hH0 hH1 hX sa hsa] with ω h1 h2 h3
  change (fbmPaleyWiener hH0 hH1 hX (FbmSobolevSpace.indicator hH0 hH1 sb hsb) -
      fbmPaleyWiener hH0 hH1 hX (FbmSobolevSpace.indicator hH0 hH1 sa hsa) : Lp ℝ 2 P) ω =
    X sb ω - X sa ω
  rw [h1, Pi.sub_apply, h2, h3]

/-- Almost-everywhere evaluation of `fbmPaleyWiener` on a dyadic step function `dyadicStep m c`
equals the finite weighted sum of dyadic increments of `X`. -/
theorem fbmPaleyWiener_dyadicStep_ae (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (m : ℕ) (c : Fin (2 ^ m) → ℝ) :
    (fbmPaleyWiener hH0 hH1 hX (FbmSobolevSpace.dyadicStep hH0 hH1 m c) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ ∑ k : Fin (2 ^ m), c k *
        (X ⟨((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m, by positivity⟩ ω -
          X ⟨(k : ℝ) / (2 : ℝ) ^ m, by positivity⟩ ω) := by
  rw [FbmSobolevSpace.dyadicStep_def, map_sum]
  have hterm (k : Fin (2 ^ m)) :
      (fbmPaleyWiener hH0 hH1 hX
        (c k • FbmSobolevSpace.indicatorIoc hH0 hH1 (a := (k : ℝ) / (2 : ℝ) ^ m)
          (b := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) (by positivity)
          (by gcongr; exact_mod_cast Nat.le_succ k)
          (by rw [div_le_one (by positivity)]; exact_mod_cast k.isLt)) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ c k * (X ⟨((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m, by positivity⟩ ω -
        X ⟨(k : ℝ) / (2 : ℝ) ^ m, by positivity⟩ ω) := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (c k)
        (fbmPaleyWiener hH0 hH1 hX (FbmSobolevSpace.indicatorIoc hH0 hH1
          (a := (k : ℝ) / (2 : ℝ) ^ m) (b := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) (by positivity)
          (by gcongr; exact_mod_cast Nat.le_succ k)
          (by rw [div_le_one (by positivity)]; exact_mod_cast k.isLt))),
      fbmPaleyWiener_indicatorIoc_ae hH0 hH1 hX (a := (k : ℝ) / (2 : ℝ) ^ m)
        (b := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) (by positivity)
        (by gcongr; exact_mod_cast Nat.le_succ k)
        (by rw [div_le_one (by positivity)]; exact_mod_cast k.isLt)] with ω hsmul hind
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hind]
  filter_upwards [coeFn_finset_sum_lp (Finset.univ : Finset (Fin (2 ^ m))) _,
    ae_all_iff.mpr hterm] with ω hsum hterms
  rw [hsum]; exact Finset.sum_congr rfl fun k _ ↦ hterms k

/-- Every Paley–Wiener stochastic integral `fbmPaleyWiener hH0 hH1 hX u` has expectation `0`. -/
theorem integral_fbmPaleyWiener (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (u : FbmSobolevSpace H hH0 hH1) :
    ∫ ω, (fbmPaleyWiener hH0 hH1 hX u) ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let oneLp : Lp ℝ 2 P := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P univ) (1 : ℝ)
  have hint_eq (f : Lp ℝ 2 P) : ∫ ω, f ω ∂P = ⟪oneLp, f⟫_ℝ := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top P univ) f,
      Measure.restrict_univ]
  have hcont : Continuous (fun v : FbmSobolevSpace H hH0 hH1 ↦
      ∫ ω, (fbmPaleyWiener hH0 hH1 hX v) ω ∂P) := by
    simp_rw [hint_eq]
    exact continuous_const.inner (fbmPaleyWiener hH0 hH1 hX).continuous
  refine (denseRange_indicatorSpan_subtypeL hH0 hH1).induction_on u
    (isClosed_eq hcont continuous_const) fun x ↦ ?_
  change ∫ ω, (fbmPaleyWiener hH0 hH1 hX x.val) ω ∂P = 0
  refine Submodule.span_induction (p := fun v _ ↦ ∫ ω, (fbmPaleyWiener hH0 hH1 hX v) ω ∂P = 0)
    ?_ ?_ ?_ ?_ x.property
  · rintro _ ⟨t, rfl⟩
    rw [integral_congr_ae (fbmPaleyWiener_indicator_ae hH0 hH1 hX t.val t.property.2),
      hX.integral_eval t.val]
  · rw [map_zero, integral_congr_ae (Lp.coeFn_zero ℝ 2 P)]; simp
  · intro v w _ _ hv hw
    rw [map_add, integral_congr_ae (Lp.coeFn_add _ _)]
    simp only [Pi.add_apply]
    rw [integral_add ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
      hv, hw, add_zero]
  · intro c v _ hv
    rw [map_smul, integral_congr_ae (Lp.coeFn_smul _ _)]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hv, mul_zero]

/-- `fbmPaleyWiener` preserves inner products:
`⟪fbmPaleyWiener hH0 hH1 hX u, fbmPaleyWiener hH0 hH1 hX v⟫_ℝ = ⟪u, v⟫_ℝ`. -/
theorem inner_fbmPaleyWiener (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (u v : FbmSobolevSpace H hH0 hH1) :
    ⟪fbmPaleyWiener hH0 hH1 hX u, fbmPaleyWiener hH0 hH1 hX v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (fbmPaleyWiener hH0 hH1 hX).inner_map_map u v

/-- Expectation of the product of two Paley–Wiener integrals equals their `FbmSobolevSpace`
inner product. -/
theorem integral_fbmPaleyWiener_mul (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (u v : FbmSobolevSpace H hH0 hH1) :
    ∫ ω, (fbmPaleyWiener hH0 hH1 hX u) ω * (fbmPaleyWiener hH0 hH1 hX v) ω ∂P = ⟪u, v⟫_ℝ := by
  rw [← inner_fbmPaleyWiener hH0 hH1 hX u v, L2.inner_def]
  simp_rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Covariance between `fbmPaleyWiener hH0 hH1 hX u` and `X t` (`t ≤ 1`) equals
`⟪u, FbmSobolevSpace.indicator hH0 hH1 t ht⟫_ℝ`. -/
theorem integral_fbmPaleyWiener_mul_eval (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (u : FbmSobolevSpace H hH0 hH1)
    (t : ℝ≥0) (ht : t ≤ 1) :
    ∫ ω, (fbmPaleyWiener hH0 hH1 hX u) ω * X t ω ∂P =
      ⟪u, FbmSobolevSpace.indicator hH0 hH1 t ht⟫_ℝ := by
  rw [← integral_fbmPaleyWiener_mul hH0 hH1 hX u (FbmSobolevSpace.indicator hH0 hH1 t ht)]
  refine integral_congr_ae ?_
  filter_upwards [fbmPaleyWiener_indicator_ae hH0 hH1 hX t ht] with ω hω
  rw [hω]

private lemma exists_indicatorSpan_seq_tendsto (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (u : FbmSobolevSpace H hH0 hH1) :
    ∃ (c : ℕ → UnitIcc →₀ ℝ),
      Tendsto (fun n ↦ Finsupp.linearCombination ℝ
        (fun t : UnitIcc ↦ FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2) (c n))
        atTop (𝓝 u) := by
  have hex (n : ℕ) : ∃ c : UnitIcc →₀ ℝ,
      ‖u - Finsupp.linearCombination ℝ
        (fun t : UnitIcc ↦ FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2) c‖ <
        1 / ((n : ℝ) + 1) := by
    obtain ⟨v, hv_mem, huv⟩ :=
      FbmSobolevSpace.exists_mem_indicatorSpan_norm_sub_lt hH0 hH1 u (ε := 1 / ((n : ℝ) + 1))
        (by positivity)
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv_mem
    exact ⟨c, by rwa [Finsupp.linearCombination_apply, hc]⟩
  choose c hc using hex
  refine ⟨c, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  refine (hc n).trans ?_
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 / ε < (n : ℝ) + 1 := hN.trans_le (by linarith)
  exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp hn1 |>.trans_eq (mul_comm _ _))

/-- **Joint Gaussianity of Paley–Wiener integrals and finite coordinate sums**: for every
`u : FbmSobolevSpace H hH0 hH1`, finite index set `I ⊆ [0, 1]`, weights `w : I → ℝ`, and scalars
`a, b : ℝ`, the linear combination
`a * fbmPaleyWiener hH0 hH1 hX u + b * ∑ i : I, w i * X i.val.val` has centered Gaussian law with
variance equal to its second moment. -/
theorem hasLaw_add_fbmPaleyWiener_sum (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (u : FbmSobolevSpace H hH0 hH1)
    (I : Finset (Set.Icc (0 : ℝ≥0) 1)) (w : I → ℝ) (a b : ℝ) :
    HasLaw (fun ω ↦ a * (fbmPaleyWiener hH0 hH1 hX u) ω + b * ∑ i : I, w i * X i.val.val ω)
      (gaussianReal 0
        (∫ ω, (a * (fbmPaleyWiener hH0 hH1 hX u) ω +
          b * ∑ i : I, w i * X i.val.val ω) ^ 2 ∂P).toNNReal) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : Ω → ℝ := fbmPaleyWiener hH0 hH1 hX u
  let S : Ω → ℝ := fun ω ↦ ∑ i : I, w i * X i.val.val ω
  obtain ⟨c, hc_tend⟩ := exists_indicatorSpan_seq_tendsto hH0 hH1 u
  let S_lp : Lp ℝ 2 P := ∑ i : I, w i • (hX.memLp_two i.val.val).toLp (X i.val.val)
  have hS_ae : (S_lp : Ω → ℝ) =ᵐ[P] S := by
    have hterm (i : I) :
        ((w i • (hX.memLp_two i.val.val).toLp (X i.val.val) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
          fun ω ↦ w i * X i.val.val ω := by
      filter_upwards [Lp.coeFn_smul (w i) ((hX.memLp_two i.val.val).toLp (X i.val.val)),
        (hX.memLp_two i.val.val).coeFn_toLp] with ω h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [coeFn_finset_sum_lp (Finset.univ : Finset I) _,
      ae_all_iff.mpr hterm] with ω h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun i _ ↦ h2 i
  let Z_lp : Lp ℝ 2 P := a • fbmPaleyWiener hH0 hH1 hX u + b • S_lp
  have hZ_coe : (Z_lp : Ω → ℝ) =ᵐ[P] fun ω ↦ a * Z ω + b * S ω := by
    filter_upwards [Lp.coeFn_add (a • fbmPaleyWiener hH0 hH1 hX u) (b • S_lp),
      Lp.coeFn_smul a (fbmPaleyWiener hH0 hH1 hX u), Lp.coeFn_smul b S_lp, hS_ae]
      with ω h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4]
  let Z_seq : ℕ → Ω → ℝ := fun n ω ↦
    a * (∑ t ∈ (c n).support, c n t * X t.val ω) + b * S ω
  have hZ_gauss (n : ℕ) : HasGaussianLaw (Z_seq n) P := by
    classical
    let K : Finset ℝ≥0 := (c n).support.image Subtype.val ∪ I.image Subtype.val
    let L : (K → ℝ) →L[ℝ] ℝ :=
      (a • ∑ t ∈ (c n).support.attach, c n t.val • ContinuousLinearMap.proj (R := ℝ)
        (⟨t.val.val, Finset.mem_union_left _ (Finset.mem_image_of_mem _ t.property)⟩ : K)) +
      (b • ∑ i : I, w i • ContinuousLinearMap.proj (R := ℝ)
        (⟨i.val.val, Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.property)⟩ : K))
    have heq : Z_seq n = L ∘ (fun ω ↦ K.restrict (X · ω)) := by
      ext ω
      simp only [Z_seq, S, Function.comp_apply, L, add_apply, smul_apply, sum_apply,
        ContinuousLinearMap.proj_apply, Finset.restrict_def, smul_eq_mul]
      congr 2
      exact (Finset.sum_attach (c n).support (fun t ↦ c n t * X t.val ω)).symm
    rw [heq]
    exact (hX.isGaussianProcess.hasGaussianLaw K).map L
  have hZ_mean (n : ℕ) : ∫ ω, Z_seq n ω ∂P = 0 := by
    have h1 : Integrable (fun ω ↦ ∑ t ∈ (c n).support, c n t * X t.val ω) P :=
      integrable_finsetSum _ fun t _ ↦ (hX.integrable_eval t.val).const_mul _
    have h2 : Integrable S P :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hX.integrable_eval i.val.val).const_mul _
    have hm1 : ∫ ω, (∑ t ∈ (c n).support, c n t * X t.val ω) ∂P = 0 := by
      rw [integral_finsetSum _ fun t _ ↦ (hX.integrable_eval t.val).const_mul _]
      exact Finset.sum_eq_zero fun t _ ↦ by rw [integral_const_mul, hX.integral_eval, mul_zero]
    have hm2 : ∫ ω, S ω ∂P = 0 := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ (hX.integrable_eval i.val.val).const_mul _]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hX.integral_eval, mul_zero]
    dsimp only [Z_seq]
    rw [integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul, integral_const_mul,
      hm1, hm2]; ring
  have hZ_toLp (n : ℕ) : ((hZ_gauss n).memLp_two).toLp (Z_seq n) =
      a • fbmPaleyWiener hH0 hH1 hX (Finsupp.linearCombination ℝ
        (fun t : UnitIcc ↦ FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2) (c n)) +
      b • S_lp := by
    apply Lp.ext
    have hpw : (fbmPaleyWiener hH0 hH1 hX (Finsupp.linearCombination ℝ
        (fun t : UnitIcc ↦ FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2) (c n)) :
        Ω → ℝ) =ᵐ[P]
        fun ω ↦ ∑ t ∈ (c n).support, c n t * X t.val ω := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      have hterm (t : UnitIcc) :
          ((fbmPaleyWiener hH0 hH1 hX
            (c n t • FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2) :
              Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
            fun ω ↦ c n t * X t.val ω := by
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul (c n t)
            (fbmPaleyWiener hH0 hH1 hX (FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2)),
          fbmPaleyWiener_indicator_ae hH0 hH1 hX t.val t.property.2] with ω h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      filter_upwards [coeFn_finset_sum_lp (c n).support _,
        (Finset.eventually_all (c n).support).mpr fun t _ ↦ hterm t] with ω h1 h2
      rw [h1]; exact Finset.sum_congr rfl fun t ht ↦ h2 t ht
    filter_upwards [((hZ_gauss n).memLp_two).coeFn_toLp,
      Lp.coeFn_add (a • fbmPaleyWiener hH0 hH1 hX _) (b • S_lp),
      Lp.coeFn_smul a (fbmPaleyWiener hH0 hH1 hX _), Lp.coeFn_smul b S_lp, hpw, hS_ae]
      with ω h1 h2 h3 h4 h5 h6
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4, Pi.smul_apply, smul_eq_mul,
      h5, h6]
  have hZ_tend : Tendsto (fun n ↦ ((hZ_gauss n).memLp_two).toLp (Z_seq n)) atTop (𝓝 Z_lp) := by
    simp_rw [hZ_toLp]
    exact ((((fbmPaleyWiener hH0 hH1 hX).continuous.tendsto u).comp hc_tend).const_smul a).add
      tendsto_const_nhds
  have hlaw_lp := hasLaw_gaussianReal_of_tendsto_Lp hZ_gauss hZ_mean hZ_tend
  rw [show ‖Z_lp‖ ^ 2 = ∫ ω, (a * Z ω + b * S ω) ^ 2 ∂P by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hZ_coe.mono fun ω hω ↦ by simp [hω, sq])] at hlaw_lp
  exact hlaw_lp.congr hZ_coe.symm

/-- **Gaussian law of Paley–Wiener integrals**: for every `u : FbmSobolevSpace H hH0 hH1`,
`fbmPaleyWiener hH0 hH1 hX u` has centered Gaussian law `N(0, ‖u‖²)`. -/
theorem hasLaw_fbmPaleyWiener (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (u : FbmSobolevSpace H hH0 hH1) :
    HasLaw (fbmPaleyWiener hH0 hH1 hX u) (gaussianReal 0 ⟨‖u‖ ^ 2, sq_nonneg _⟩) P := by
  have h := hasLaw_add_fbmPaleyWiener_sum hH0 hH1 hX u ∅ (fun _ ↦ 0) 1 0
  have hv : ∫ ω, (1 * (fbmPaleyWiener hH0 hH1 hX u) ω + 0 * ∑ i : (∅ : Finset UnitIcc),
      (0 : ℝ) * X i.val.val ω) ^ 2 ∂P = ‖u‖ ^ 2 := by
    simp only [one_mul, zero_mul, add_zero]
    rw [show (fun ω ↦ ((fbmPaleyWiener hH0 hH1 hX u) ω) ^ 2) =
        fun ω ↦ (fbmPaleyWiener hH0 hH1 hX u) ω * (fbmPaleyWiener hH0 hH1 hX u) ω by
      ext ω; ring, integral_fbmPaleyWiener_mul, real_inner_self_eq_norm_sq]
  have hnn : (‖u‖ ^ 2).toNNReal = ⟨‖u‖ ^ 2, sq_nonneg _⟩ :=
    NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))
  rw [hv, hnn] at h
  simpa using h

/-- The range of `fbmPaleyWiener hH0 hH1 hX` in `L²(P)` equals the topological closure of the
linear span of `{X t : t ∈ [0, 1]}`. -/
theorem range_fbmPaleyWiener_eq_closedSpan (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) :
    LinearMap.range (fbmPaleyWiener hH0 hH1 hX).toLinearMap =
      (Submodule.span ℝ (Set.range fun t : Set.Icc (0 : ℝ≥0) 1 ↦
        (hX.memLp_two t.val).toLp (X t.val))).topologicalClosure := by
  let S : Submodule ℝ (Lp ℝ 2 P) :=
    Submodule.span ℝ (Set.range fun t : UnitIcc ↦ (hX.memLp_two t.val).toLp (X t.val))
  refine le_antisymm ?_ ?_
  · rintro y ⟨u, rfl⟩
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨v, hv_mem, huv⟩ := FbmSobolevSpace.exists_mem_indicatorSpan_norm_sub_lt hH0 hH1 u hε
    refine ⟨fbmPaleyWiener hH0 hH1 hX v, ?_, ?_⟩
    · refine Submodule.span_induction (p := fun w _ ↦ fbmPaleyWiener hH0 hH1 hX w ∈ S)
        ?_ ?_ ?_ ?_ hv_mem
      · rintro _ ⟨t, rfl⟩
        rw [fbmPaleyWiener_indicator]
        exact Submodule.subset_span ⟨t, rfl⟩
      · rw [map_zero]; exact S.zero_mem
      · intro w₁ w₂ _ _ h₁ h₂; rw [map_add]; exact S.add_mem h₁ h₂
      · intro c w _ hw; rw [map_smul]; exact S.smul_mem c hw
    · rw [dist_eq_norm]
      change ‖fbmPaleyWiener hH0 hH1 hX u - fbmPaleyWiener hH0 hH1 hX v‖ < ε
      rw [← map_sub, (fbmPaleyWiener hH0 hH1 hX).norm_map]
      exact huv
  · refine Submodule.topologicalClosure_minimal S (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2,
        fbmPaleyWiener_indicator hH0 hH1 hX t.val t.property.2⟩
    · have hrange : (LinearMap.range (fbmPaleyWiener hH0 hH1 hX).toLinearMap : Set (Lp ℝ 2 P)) =
          Set.range (fbmPaleyWiener hH0 hH1 hX) := rfl
      rw [hrange]
      exact (fbmPaleyWiener hH0 hH1 hX).isometry.isUniformInducing.isComplete_range.isClosed

end PaleyWiener

/-! ### 2. Intrinsic Cameron–Martin space and canonical isomorphism -/

section IntrinsicCM

variable {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}

private lemma fbmCMPath_holder_raw (u : FbmSobolevSpace H hH0 hH1) (s t : UnitIcc) :
    |⟪u, FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2⟫_ℝ -
        ⟪u, FbmSobolevSpace.indicator hH0 hH1 s.val s.property.2⟫_ℝ| ≤
      ‖u‖ * |(t.val : ℝ) - (s.val : ℝ)| ^ H := by
  rw [← inner_sub_right]
  refine (abs_real_inner_le_norm u _).trans_eq ?_
  congr 1
  have hsq := FbmSobolevSpace.norm_sq_indicator_sub hH0 hH1 s.val t.val s.property.2 t.property.2
  have hpow : |(t.val : ℝ) - (s.val : ℝ)| ^ (2 * H) = (|(t.val : ℝ) - (s.val : ℝ)| ^ H) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_comm H 2]
  rw [hpow] at hsq
  nlinarith [norm_nonneg (FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2 -
      FbmSobolevSpace.indicator hH0 hH1 s.val s.property.2),
    Real.rpow_nonneg (abs_nonneg ((t.val : ℝ) - (s.val : ℝ))) H]

/-- The **Cameron–Martin path** associated with `u : FbmSobolevSpace H hH0 hH1`: the continuous
`H`-Hölder path `t ↦ ⟪u, 1_{[0, t]}⟫_ℝ` on `Set.Icc (0 : ℝ≥0) 1`. -/
def fbmCMPath (u : FbmSobolevSpace H hH0 hH1) : C(Set.Icc (0 : ℝ≥0) 1, ℝ) where
  toFun t := ⟪u, FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2⟫_ℝ
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro s ε hε
    refine ⟨(ε / (‖u‖ + 1)) ^ (1 / H), by positivity, fun t ht ↦ ?_⟩
    rw [Real.dist_eq]
    have hdist : |(t.val : ℝ) - (s.val : ℝ)| < (ε / (‖u‖ + 1)) ^ (1 / H) := by
      simpa [Subtype.dist_eq, NNReal.dist_eq, Real.dist_eq] using ht
    have hrpow : |(t.val : ℝ) - (s.val : ℝ)| ^ H < ε / (‖u‖ + 1) := by
      have h1 := Real.rpow_lt_rpow (abs_nonneg _) hdist hH0
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hH0.ne', Real.rpow_one] at h1
    calc |⟪u, FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2⟫_ℝ -
            ⟪u, FbmSobolevSpace.indicator hH0 hH1 s.val s.property.2⟫_ℝ|
        ≤ ‖u‖ * |(t.val : ℝ) - (s.val : ℝ)| ^ H := fbmCMPath_holder_raw u s t
      _ ≤ ‖u‖ * (ε / (‖u‖ + 1)) := mul_le_mul_of_nonneg_left hrpow.le (norm_nonneg u)
      _ < (‖u‖ + 1) * (ε / (‖u‖ + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)

/-- Pointwise evaluation formula for `fbmCMPath`. -/
@[simp]
theorem fbmCMPath_apply (u : FbmSobolevSpace H hH0 hH1) (t : Set.Icc (0 : ℝ≥0) 1) :
    fbmCMPath u t = ⟪u, FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2⟫_ℝ := by rfl

/-- Every Cameron–Martin path vanishes at `t = 0`. -/
theorem fbmCMPath_zero (u : FbmSobolevSpace H hH0 hH1) :
    fbmCMPath u ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 0 := by
  rw [fbmCMPath_apply, FbmSobolevSpace.indicator_zero, inner_zero_right]

/-- `fbmCMPath` sends `0` to the zero continuous path. -/
@[simp]
theorem fbmCMPath_map_zero : fbmCMPath (0 : FbmSobolevSpace H hH0 hH1) = 0 := by
  ext t; simp [fbmCMPath_apply]

/-- `fbmCMPath` is additive. -/
@[simp]
theorem fbmCMPath_add (u v : FbmSobolevSpace H hH0 hH1) :
    fbmCMPath (u + v) = fbmCMPath u + fbmCMPath v := by
  ext t; simp [fbmCMPath_apply, inner_add_left]

/-- `fbmCMPath` commutes with negation. -/
@[simp]
theorem fbmCMPath_neg (u : FbmSobolevSpace H hH0 hH1) :
    fbmCMPath (-u) = -fbmCMPath u := by
  ext t; simp [fbmCMPath_apply]

/-- `fbmCMPath` commutes with subtraction. -/
@[simp]
theorem fbmCMPath_sub (u v : FbmSobolevSpace H hH0 hH1) :
    fbmCMPath (u - v) = fbmCMPath u - fbmCMPath v := by
  ext t; simp [fbmCMPath_apply, inner_sub_left]

/-- `fbmCMPath` commutes with real scalar multiplication. -/
@[simp]
theorem fbmCMPath_smul (c : ℝ) (u : FbmSobolevSpace H hH0 hH1) :
    fbmCMPath (c • u) = c • fbmCMPath u := by
  ext t; simp [fbmCMPath_apply, real_inner_smul_left]

/-- **Hölder regularity of Cameron–Martin paths**: every `fbmCMPath u` is `H`-Hölder on `[0, 1]`
with Hölder constant `‖u‖`. -/
theorem fbmCMPath_holder (u : FbmSobolevSpace H hH0 hH1) (s t : Set.Icc (0 : ℝ≥0) 1) :
    |fbmCMPath u t - fbmCMPath u s| ≤ ‖u‖ * |(t.val : ℝ) - (s.val : ℝ)| ^ H :=
  fbmCMPath_holder_raw u s t

/-- `fbmCMPath` is injective (by density of the indicator span in `FbmSobolevSpace`). -/
theorem fbmCMPath_injective :
    Function.Injective (fbmCMPath (H := H) (hH0 := hH0) (hH1 := hH1)) := by
  intro u v huv
  have horth_ind (t : UnitIcc) :
      ⟪u - v, FbmSobolevSpace.indicator hH0 hH1 t.val t.property.2⟫_ℝ = 0 := by
    rw [inner_sub_left, ← fbmCMPath_apply u t, ← fbmCMPath_apply v t, huv, sub_self]
  have horth_all (w : FbmSobolevSpace H hH0 hH1) : ⟪u - v, w⟫_ℝ = 0 := by
    refine (denseRange_indicatorSpan_subtypeL hH0 hH1).induction_on w
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun x ↦ ?_
    change ⟪u - v, x.val⟫_ℝ = 0
    refine Submodule.span_induction (p := fun z _ ↦ ⟪u - v, z⟫_ℝ = 0) ?_ ?_ ?_ ?_ x.property
    · rintro _ ⟨t, rfl⟩; exact horth_ind t
    · exact inner_zero_right _
    · intro z₁ z₂ _ _ h₁ h₂; rw [inner_add_right, h₁, h₂, add_zero]
    · intro c z _ hz; rw [real_inner_smul_right, hz, mul_zero]
  have hnorm0 : ‖u - v‖ ^ 2 = 0 := by rw [← real_inner_self_eq_norm_sq, horth_all]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- Covariance integral representation of `fbmCMPath u`:
`fbmCMPath u t = ∫ ω, (fbmPaleyWiener hH0 hH1 hX u) ω * X t.val ω ∂P`. -/
theorem fbmCMPath_eq_integral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (u : FbmSobolevSpace H hH0 hH1) (t : Set.Icc (0 : ℝ≥0) 1) :
    fbmCMPath u t = ∫ ω, (fbmPaleyWiener hH0 hH1 hX u) ω * X t.val ω ∂P := by
  rw [fbmCMPath_apply, integral_fbmPaleyWiener_mul_eval]

/-- The **intrinsic Cameron–Martin Hilbert space** of fractional Brownian motion on `[0, 1]`
for Hurst parameter `0 < H < 1 / 2`, consisting of all continuous paths `h ∈ C([0, 1], ℝ)` of the
form `fbmCMPath u` for a (unique) `u : FbmSobolevSpace H hH0 hH1`. -/
@[ext]
structure FbmIntrinsicCM (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1 / 2) where
  /-- The underlying continuous path on `Set.Icc (0 : ℝ≥0) 1`. -/
  toFun : C(Set.Icc (0 : ℝ≥0) 1, ℝ)
  /-- Existence of a fractional Sobolev preimage generating `toFun`. -/
  exists_preimage : ∃ u : FbmSobolevSpace H hH0 hH1, fbmCMPath u = toFun

namespace FbmIntrinsicCM

/-- The projection `FbmIntrinsicCM.toFun` is injective. -/
theorem toFun_injective :
    Function.Injective (toFun (H := H) (hH0 := hH0) (hH1 := hH1)) :=
  fun _ _ h ↦ FbmIntrinsicCM.ext h

/-- The unique preimage in `FbmSobolevSpace H hH0 hH1` of an intrinsic Cameron–Martin path. -/
def preimage (h : FbmIntrinsicCM H hH0 hH1) : FbmSobolevSpace H hH0 hH1 :=
  h.exists_preimage.choose

/-- `fbmCMPath` of `h.preimage` recovers `h.toFun`. -/
@[simp]
theorem fbmCMPath_preimage (h : FbmIntrinsicCM H hH0 hH1) :
    fbmCMPath h.preimage = h.toFun :=
  h.exists_preimage.choose_spec

/-- `FbmIntrinsicCM.preimage` is injective. -/
theorem preimage_injective :
    Function.Injective (preimage (H := H) (hH0 := hH0) (hH1 := hH1)) := fun h₁ h₂ heq ↦
  FbmIntrinsicCM.ext <| by rw [← fbmCMPath_preimage h₁, ← fbmCMPath_preimage h₂, heq]

/-- Coercion of an intrinsic Cameron–Martin path to a function `Set.Icc (0 : ℝ≥0) 1 → ℝ`. -/
instance instCoeFun : CoeFun (FbmIntrinsicCM H hH0 hH1) (fun _ ↦ Set.Icc (0 : ℝ≥0) 1 → ℝ) where
  coe h t := h.toFun t

/-- Evaluation of the coercion `h t` equals `h.toFun t`. -/
@[simp]
theorem coe_apply (h : FbmIntrinsicCM H hH0 hH1) (t : Set.Icc (0 : ℝ≥0) 1) :
    h t = h.toFun t := by rfl

/-- Zero element of `FbmIntrinsicCM H hH0 hH1`. -/
instance instZero : Zero (FbmIntrinsicCM H hH0 hH1) where
  zero := ⟨0, ⟨0, fbmCMPath_map_zero⟩⟩

/-- Addition on `FbmIntrinsicCM H hH0 hH1`. -/
instance instAdd : Add (FbmIntrinsicCM H hH0 hH1) where
  add h₁ h₂ := ⟨h₁.toFun + h₂.toFun,
    ⟨h₁.preimage + h₂.preimage, by rw [fbmCMPath_add, fbmCMPath_preimage, fbmCMPath_preimage]⟩⟩

/-- Negation on `FbmIntrinsicCM H hH0 hH1`. -/
instance instNeg : Neg (FbmIntrinsicCM H hH0 hH1) where
  neg h := ⟨-h.toFun, ⟨-h.preimage, by rw [fbmCMPath_neg, fbmCMPath_preimage]⟩⟩

/-- Subtraction on `FbmIntrinsicCM H hH0 hH1`. -/
instance instSub : Sub (FbmIntrinsicCM H hH0 hH1) where
  sub h₁ h₂ := ⟨h₁.toFun - h₂.toFun,
    ⟨h₁.preimage - h₂.preimage, by rw [fbmCMPath_sub, fbmCMPath_preimage, fbmCMPath_preimage]⟩⟩

/-- Real scalar multiplication on `FbmIntrinsicCM H hH0 hH1`. -/
instance instSMulReal : SMul ℝ (FbmIntrinsicCM H hH0 hH1) where
  smul c h := ⟨c • h.toFun, ⟨c • h.preimage, by rw [fbmCMPath_smul, fbmCMPath_preimage]⟩⟩

/-- Natural scalar multiplication on `FbmIntrinsicCM H hH0 hH1`. -/
instance instSMulNat : SMul ℕ (FbmIntrinsicCM H hH0 hH1) where
  smul n h := ⟨n • h.toFun,
    ⟨(n : ℝ) • h.preimage, by
      rw [fbmCMPath_smul, fbmCMPath_preimage, Nat.cast_smul_eq_nsmul]⟩⟩

/-- Integer scalar multiplication on `FbmIntrinsicCM H hH0 hH1`. -/
instance instSMulInt : SMul ℤ (FbmIntrinsicCM H hH0 hH1) where
  smul n h := ⟨n • h.toFun,
    ⟨(n : ℝ) • h.preimage, by
      rw [fbmCMPath_smul, fbmCMPath_preimage, Int.cast_smul_eq_zsmul]⟩⟩

@[simp] theorem toFun_zero : (0 : FbmIntrinsicCM H hH0 hH1).toFun = 0 := by rfl

@[simp] theorem toFun_add (h₁ h₂ : FbmIntrinsicCM H hH0 hH1) :
    (h₁ + h₂).toFun = h₁.toFun + h₂.toFun := by rfl

@[simp] theorem toFun_neg (h : FbmIntrinsicCM H hH0 hH1) : (-h).toFun = -h.toFun := by rfl

@[simp] theorem toFun_sub (h₁ h₂ : FbmIntrinsicCM H hH0 hH1) :
    (h₁ - h₂).toFun = h₁.toFun - h₂.toFun := by rfl

@[simp] theorem toFun_smul (c : ℝ) (h : FbmIntrinsicCM H hH0 hH1) :
    (c • h).toFun = c • h.toFun := by rfl

@[simp] theorem preimage_zero : (0 : FbmIntrinsicCM H hH0 hH1).preimage = 0 :=
  fbmCMPath_injective (by simp)

@[simp] theorem preimage_add (h₁ h₂ : FbmIntrinsicCM H hH0 hH1) :
    (h₁ + h₂).preimage = h₁.preimage + h₂.preimage :=
  fbmCMPath_injective (by simp)

@[simp] theorem preimage_neg (h : FbmIntrinsicCM H hH0 hH1) :
    (-h).preimage = -h.preimage :=
  fbmCMPath_injective (by simp)

@[simp] theorem preimage_sub (h₁ h₂ : FbmIntrinsicCM H hH0 hH1) :
    (h₁ - h₂).preimage = h₁.preimage - h₂.preimage :=
  fbmCMPath_injective (by simp)

@[simp] theorem preimage_smul (c : ℝ) (h : FbmIntrinsicCM H hH0 hH1) :
    (c • h).preimage = c • h.preimage :=
  fbmCMPath_injective (by simp)

/-- Additive commutative group structure on `FbmIntrinsicCM H hH0 hH1`. -/
instance instAddCommGroup : AddCommGroup (FbmIntrinsicCM H hH0 hH1) :=
  fast_instance% toFun_injective.addCommGroup _ toFun_zero toFun_add toFun_neg toFun_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `FbmIntrinsicCM H hH0 hH1`. -/
instance instModuleReal : Module ℝ (FbmIntrinsicCM H hH0 hH1) :=
  fast_instance% toFun_injective.module ℝ
    { toFun := toFun, map_zero' := toFun_zero, map_add' := toFun_add } toFun_smul

/-- Inner product core on `FbmIntrinsicCM H hH0 hH1`, transported from `FbmSobolevSpace`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (FbmIntrinsicCM H hH0 hH1) where
  inner h₁ h₂ := ⟪h₁.preimage, h₂.preimage⟫_ℝ
  conj_inner_symm h₁ h₂ := by simp only [conj_trivial, real_inner_comm]
  re_inner_nonneg h := by simp only [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite h hh := preimage_injective <| by
    rw [preimage_zero]; exact inner_self_eq_zero.mp hh
  add_left h₁ h₂ h₃ := by simp only [preimage_add, inner_add_left]
  smul_left h₁ h₂ c := by simp only [preimage_smul, real_inner_smul_left, conj_trivial]

/-- Normed additive commutative group structure on `FbmIntrinsicCM H hH0 hH1`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (FbmIntrinsicCM H hH0 hH1) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Real inner product space structure on `FbmIntrinsicCM H hH0 hH1`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (FbmIntrinsicCM H hH0 hH1) :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

/-- Explicit formula for the inner product on `FbmIntrinsicCM H hH0 hH1`. -/
theorem inner_def (h₁ h₂ : FbmIntrinsicCM H hH0 hH1) :
    ⟪h₁, h₂⟫_ℝ = ⟪h₁.preimage, h₂.preimage⟫_ℝ := by rfl

/-- The norm of `h : FbmIntrinsicCM H hH0 hH1` equals the norm of `h.preimage`. -/
@[simp]
theorem norm_eq_norm_preimage (h : FbmIntrinsicCM H hH0 hH1) : ‖h‖ = ‖h.preimage‖ := by
  have hsq : ‖h‖ ^ 2 = ‖h.preimage‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_def, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg h, norm_nonneg h.preimage]

end FbmIntrinsicCM

/-- **Canonical isometric isomorphism** between the fractional Brownian Sobolev space
`FbmSobolevSpace H hH0 hH1` and the intrinsic Cameron–Martin space `FbmIntrinsicCM H hH0 hH1`,
sending `u ↦ fbmCMPath u`. -/
def fbmCMIso (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    FbmSobolevSpace H hH0 hH1 ≃ₗᵢ[ℝ] FbmIntrinsicCM H hH0 hH1 where
  toFun u := ⟨fbmCMPath u, ⟨u, rfl⟩⟩
  invFun h := h.preimage
  left_inv u := fbmCMPath_injective (FbmIntrinsicCM.fbmCMPath_preimage ⟨fbmCMPath u, ⟨u, rfl⟩⟩)
  right_inv h := FbmIntrinsicCM.ext (FbmIntrinsicCM.fbmCMPath_preimage h)
  map_add' u v := FbmIntrinsicCM.ext (fbmCMPath_add u v)
  map_smul' c u := FbmIntrinsicCM.ext (fbmCMPath_smul c u)
  norm_map' u := by
    rw [FbmIntrinsicCM.norm_eq_norm_preimage]
    congr 1
    exact fbmCMPath_injective (FbmIntrinsicCM.fbmCMPath_preimage ⟨fbmCMPath u, ⟨u, rfl⟩⟩)

/-- The underlying continuous path of `fbmCMIso hH0 hH1 u` is `fbmCMPath u`. -/
@[simp]
theorem fbmCMIso_toFun (hH0 : 0 < H) (hH1 : H < 1 / 2) (u : FbmSobolevSpace H hH0 hH1) :
    (fbmCMIso hH0 hH1 u).toFun = fbmCMPath u := by rfl

/-- The inverse of `fbmCMIso` sends `h : FbmIntrinsicCM H hH0 hH1` to `h.preimage`. -/
@[simp]
theorem fbmCMIso_symm_apply (hH0 : 0 < H) (hH1 : H < 1 / 2) (h : FbmIntrinsicCM H hH0 hH1) :
    (fbmCMIso hH0 hH1).symm h = h.preimage := by rfl

namespace FbmIntrinsicCM

/-- `FbmIntrinsicCM H hH0 hH1` is a complete real Hilbert space. -/
instance instCompleteSpace : CompleteSpace (FbmIntrinsicCM H hH0 hH1) := by
  refine Metric.complete_of_cauchySeq_tendsto fun h hh ↦ ?_
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    ((fbmCMIso hH0 hH1).symm.isometry.uniformContinuous.comp_cauchySeq hh)
  refine ⟨fbmCMIso hH0 hH1 u, ?_⟩
  have h1 := ((fbmCMIso hH0 hH1).continuous.tendsto u).comp hu
  exact h1.congr fun n ↦ (fbmCMIso hH0 hH1).apply_symm_apply (h n)

/-- `FbmIntrinsicCM H hH0 hH1` is nontrivial for every `0 < H < 1 / 2`. -/
instance instNontrivial : Nontrivial (FbmIntrinsicCM H hH0 hH1) :=
  (fbmCMIso hH0 hH1).injective.nontrivial

end FbmIntrinsicCM

/-- **Gaussian-span characterization of `FbmIntrinsicCM`**: a continuous path `h` on `[0, 1]`
belongs to `FbmIntrinsicCM H hH0 hH1` if and only if there exists `Z` in the closed `L²(P)` linear
span of `{X t : t ∈ [0, 1]}` satisfying `h t = ∫ ω, Z ω * X t.val ω ∂P` for every `t ∈ [0, 1]`. -/
theorem mem_fbmIntrinsicCM_iff_exists_closedSpan {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (h : C(Set.Icc (0 : ℝ≥0) 1, ℝ)) :
    (∃ g : FbmIntrinsicCM H hH0 hH1, g.toFun = h) ↔
      ∃ Z ∈ (Submodule.span ℝ
          (Set.range fun t : Set.Icc (0 : ℝ≥0) 1 ↦
            (hX.memLp_two t.val).toLp (X t.val))).topologicalClosure,
        ∀ t : Set.Icc (0 : ℝ≥0) 1, h t = ∫ ω, Z ω * X t.val ω ∂P := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fbmPaleyWiener hH0 hH1 hX g.preimage, ?_, fun t ↦ ?_⟩
    · rw [← range_fbmPaleyWiener_eq_closedSpan hH0 hH1 hX]
      exact ⟨g.preimage, rfl⟩
    · rw [← g.fbmCMPath_preimage, fbmCMPath_eq_integral hX]
  · rintro ⟨Z, hZ_mem, hZ_eq⟩
    rw [← range_fbmPaleyWiener_eq_closedSpan hH0 hH1 hX] at hZ_mem
    obtain ⟨u, rfl⟩ := hZ_mem
    simp only [LinearIsometry.coe_toLinearMap] at hZ_eq
    have hpath : fbmCMPath u = h := by
      ext t; rw [fbmCMPath_eq_integral hX, ← hZ_eq t]
    exact ⟨fbmCMIso hH0 hH1 u, hpath⟩

/-- The intrinsic Cameron–Martin inner product agrees with the `L²(P)` inner product of the
representing Gaussian variables in the closed span of `{X t : t ∈ [0, 1]}`. -/
theorem FbmIntrinsicCM.inner_eq_L2_inner {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (h₁ h₂ : FbmIntrinsicCM H hH0 hH1) {Z₁ Z₂ : Lp ℝ 2 P}
    (hZ₁_mem : Z₁ ∈ (Submodule.span ℝ
      (Set.range fun t : Set.Icc (0 : ℝ≥0) 1 ↦
        (hX.memLp_two t.val).toLp (X t.val))).topologicalClosure)
    (hZ₂_mem : Z₂ ∈ (Submodule.span ℝ
      (Set.range fun t : Set.Icc (0 : ℝ≥0) 1 ↦
        (hX.memLp_two t.val).toLp (X t.val))).topologicalClosure)
    (hZ₁ : ∀ t : Set.Icc (0 : ℝ≥0) 1, h₁ t = ∫ ω, Z₁ ω * X t.val ω ∂P)
    (hZ₂ : ∀ t : Set.Icc (0 : ℝ≥0) 1, h₂ t = ∫ ω, Z₂ ω * X t.val ω ∂P) :
    ⟪h₁, h₂⟫_ℝ = ⟪Z₁, Z₂⟫_ℝ := by
  rw [← range_fbmPaleyWiener_eq_closedSpan hH0 hH1 hX] at hZ₁_mem hZ₂_mem
  obtain ⟨u₁, rfl⟩ := hZ₁_mem
  obtain ⟨u₂, rfl⟩ := hZ₂_mem
  simp only [LinearIsometry.coe_toLinearMap] at hZ₁ hZ₂ ⊢
  have hu₁ : u₁ = h₁.preimage := fbmCMPath_injective <| by
    ext t; rw [fbmCMPath_eq_integral hX, ← hZ₁ t, FbmIntrinsicCM.fbmCMPath_preimage]
  have hu₂ : u₂ = h₂.preimage := fbmCMPath_injective <| by
    ext t; rw [fbmCMPath_eq_integral hX, ← hZ₂ t, FbmIntrinsicCM.fbmCMPath_preimage]
  rw [FbmIntrinsicCM.inner_def, ← hu₁, ← hu₂, inner_fbmPaleyWiener]

end IntrinsicCM

end ProbabilityTheory
