module

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Real Spectral Measures, Projections, and Functional Calculus over `RCLike 𝕜`

For a bounded self-adjoint operator `A : H →L[𝕜] H` on a complete Hilbert space `H` over
`RCLike 𝕜`, this module constructs the real Borel spectral diagonal measures
`spectralDiagMeasure`, Borel spectral projections `spectralProj`, conjugation invariance and
invariant-subspace restriction identities, and uniqueness and spectral integral representations for
both the real and complex continuous functional calculi.

## Main declarations

- Real spectral diagonal measures (`ContinuousLinearMap`): `spectralDiagMeasure`,
  `spectralDiagMeasure_def`, `isFiniteMeasure_spectralDiagMeasure`, `spectralDiagMeasure_univ`,
  `spectralDiagMeasure_real_univ`, `spectralDiagMeasure_zero`, `spectralDiagMeasure_eq_zero_iff`,
  `spectralDiagMeasure_Icc_compl`, `spectralDiagMeasure_spectrum_compl`,
  `re_inner_pow_eq_integral_spectralDiagMeasure`, `inner_pow_eq_integral_spectralDiagMeasure`,
  `realSpectralPVM_diag_conj`.
- Borel spectral projections and restrictions (`ContinuousLinearMap`): `spectralProj`,
  `toLp_ofReal_spectralProj_apply`, `enorm_sq_spectralProj_apply`, `norm_spectralProj_apply_sq`,
  `isSelfAdjoint_spectralProj`, `spectralProj_univ`, `spectralProj_empty`, `spectralProj_inter`,
  `spectralProj_idem`, `spectralProj_compl`, `commute_spectralProj`,
  `spectralDiagMeasure_spectralProj`, `spectralDiagMeasure_smul`,
  `ker_sub_smul_eq_range_spectralProj_singleton`, `isSelfAdjoint_restrict`,
  `spectralDiagMeasure_restrict`.
- Continuous functional calculus (`ContinuousLinearMap`): `spectralDiagMeasure_spectrum_compl'`,
  `spectral_cfcHom_unique`, `spectral_cfcHom_unique_of_bound`, `norm_cfcHom_real`,
  `re_inner_cfcHom_eq_integral_spectralDiagMeasure`, `re_inner_cfc_eq_integral_spectralDiagMeasure`,
  `spectral_cfc_eigenvalue`, `spectral_cfcHom_complex_unique`,
  `inner_cfc_complex_eq_integral_spectralDiagMeasure`, `spectral_cfc_complex_eigenvalue`.

## References

* Iryna Karpenko, Olesia Zavarzina, *Linear Expand-Contract Plasticity of Ellipsoids Revisited*,
  arXiv:2204.06300 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal Polynomial

/-! ### Private complexification conjugation and moment-uniqueness helpers -/

private def conjL2 (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    WithLp 2 (TauCeti.Complexification X) →L⋆[ℂ] WithLp 2 (TauCeti.Complexification X) :=
  LinearMap.mkContinuous
    { toFun z := WithLp.toLp 2 (TauCeti.Complexification.conj X z.ofLp)
      map_add' _ _ := by apply WithLp.ofLp_injective 2; simp
      map_smul' _ _ := by apply WithLp.ofLp_injective 2; simp }
    1 fun z ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp [WithLp.complexification_norm_sq_eq]

private lemma norm_conjL2 (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (z : WithLp 2 (TauCeti.Complexification X)) : ‖conjL2 X z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
    WithLp.complexification_norm_sq_eq]
  simp [conjL2, LinearMap.mkContinuous_apply]

private lemma conjL2_conjL2 (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (z : WithLp 2 (TauCeti.Complexification X)) : conjL2 X (conjL2 X z) = z := by
  apply WithLp.ofLp_injective 2; simp [conjL2, LinearMap.mkContinuous_apply]

private lemma conjL2_toLp_ofReal (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x : X) :
    conjL2 X (WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal x) := by
  apply WithLp.ofLp_injective 2; simp [conjL2, LinearMap.mkContinuous_apply]

private lemma inner_conjL2_conjL2 (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (u v : WithLp 2 (TauCeti.Complexification X)) :
    ⟪conjL2 X u, conjL2 X v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  apply Complex.ext <;> simp [conjL2, LinearMap.mkContinuous_apply, real_inner_comm]; ring

private lemma conjL2_complexifyL2 {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (T : X →L[ℝ] X) (z : WithLp 2 (TauCeti.Complexification X)) :
    conjL2 X (T.complexifyL2 z) = T.complexifyL2 (conjL2 X z) := by
  apply WithLp.ofLp_injective 2; ext <;> simp [conjL2, LinearMap.mkContinuous_apply]

private lemma conjL2_complexifyL2_pow {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (T : X →L[ℝ] X) (n : ℕ) (z : WithLp 2 (TauCeti.Complexification X)) :
    conjL2 X ((T.complexifyL2 ^ n) z) = (T.complexifyL2 ^ n) (conjL2 X z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ']
    exact (conjL2_complexifyL2 T _).trans (congrArg T.complexifyL2 (ih z))

private lemma eq_toLp_ofReal_of_conjL2_eq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {z : WithLp 2 (TauCeti.Complexification X)} (h : conjL2 X z = z) :
    z = WithLp.toLp 2 (TauCeti.Complexification.ofReal z.ofLp.re) := by
  have him : -z.ofLp.im = z.ofLp.im := by
    simpa [conjL2, LinearMap.mkContinuous_apply] using congrArg (fun w ↦ w.ofLp.im) h
  have him0 : z.ofLp.im = 0 :=
    (smul_eq_zero.1 ((two_smul ℝ _).trans (add_eq_zero_iff_neg_eq'.2 him))).resolve_left two_ne_zero
  apply WithLp.ofLp_injective 2; ext <;> simp [him0]

private lemma toLp_ofReal_inj {X : Type*} [Zero X] :
    Function.Injective (fun x : X ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) :=
  fun _ _ h ↦ by simpa using congrArg (fun w ↦ w.ofLp.re) h

private lemma toLp_ofReal_add {X : Type*} [NormedAddCommGroup X] (x y : X) :
    WithLp.toLp 2 (TauCeti.Complexification.ofReal (x + y)) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal x) +
        WithLp.toLp 2 (TauCeti.Complexification.ofReal y) := by
  apply WithLp.ofLp_injective 2; ext <;> simp

private lemma integral_pow_realSpectralPVM_diag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    (ξ : E) (k : ℕ) :
    ∫ t : ℝ, t ^ k ∂((T.realSpectralPVM hT).diag ξ) = (⟪ξ, (T ^ k) ξ⟫_ℂ).re := by
  have := hT.isStarNormal
  have hκ : Measurable (fun w : spectrum ℂ T ↦ (w : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtypeVal
  have hcont_pow : Continuous (fun t : ℝ ↦ (t : ℂ) ^ k) := by fun_prop
  have hC : ∫ t : ℝ, (t : ℂ) ^ k ∂((T.realSpectralPVM hT).diag ξ) = ⟪ξ, (T ^ k) ξ⟫_ℂ := by
    rw [T.realSpectralPVM_diag hT ξ, integral_map hκ.aemeasurable hcont_pow.aestronglyMeasurable]
    have hcongr : (fun w : spectrum ℂ T ↦ ((w : ℂ).re : ℂ) ^ k) =
        fun w : spectrum ℂ T ↦ (w : ℂ) ^ k := by ext w; rw [← hT.mem_spectrum_eq_re w.property]
    rw [hcongr, T.integral_diagMeasure_eq_inner_cfc ξ (fun w : ℂ ↦ w ^ k)
      (continuousOn_id.pow k), cfc_pow_id (R := ℂ) T k]
  have hint : Integrable (fun t : ℝ ↦ (t : ℂ) ^ k) ((T.realSpectralPVM hT).diag ξ) := by
    rw [T.realSpectralPVM_diag hT ξ,
      integrable_map_measure hcont_pow.aestronglyMeasurable hκ.aemeasurable]
    exact (hcont_pow.comp (Complex.continuous_re.comp continuous_subtypeVal))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre := Complex.reCLM.integral_comp_comm hint
  rw [hC] at hre
  simpa only [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re] using hre

private lemma realSpectralPVM_diag_compl_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    {C : ℝ} (hC : ‖T‖ ≤ C) (ξ : E) : ((T.realSpectralPVM hT).diag ξ) (Icc (-C) C)ᶜ = 0 := by
  have := hT.isStarNormal
  have hκ : Measurable (fun w : spectrum ℂ T ↦ (w : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtypeVal
  rw [T.realSpectralPVM_diag hT ξ, Measure.map_apply hκ measurableSet_Icc.compl]
  have hempty : (fun w : spectrum ℂ T ↦ (w : ℂ).re) ⁻¹' (Icc (-C) C)ᶜ = ∅ := by
    ext w; simp only [mem_preimage, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false, not_not]
    by_cases hE : Nontrivial E
    · exact abs_le.mp ((Complex.abs_re_le_norm (w : ℂ)).trans
        ((spectrum.norm_le_norm_of_mem w.property).trans hC))
    · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
      exact False.elim (by simpa [spectrum.of_subsingleton] using w.property)
  rw [hempty, measure_empty]

private lemma integrable_eval_of_measure_Icc_compl {μ : Measure ℝ} [IsFiniteMeasure μ]
    {M : ℝ} (hμ : μ (Icc (-M) M)ᶜ = 0) (p : ℝ[X]) : Integrable (fun t ↦ p.eval t) μ := by
  let g : C(Icc (-M) M, ℝ) := p.toContinuousMapOn (Icc (-M) M)
  refine Integrable.mono' (integrable_const ‖g‖) p.continuous.aestronglyMeasurable ?_
  filter_upwards [ae_iff.mpr hμ] with t ht
  exact (g.norm_coe_le_norm ⟨t, ht⟩ : ‖p.eval t‖ ≤ ‖g‖)

private lemma measure_eq_of_forall_integral_pow_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {M : ℝ} (hμ : μ (Icc (-M) M)ᶜ = 0) (hν : ν (Icc (-M) M)ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ t : ℝ, t ^ k ∂μ = ∫ t : ℝ, t ^ k ∂ν) : μ = ν := by
  have hpoly (p : ℝ[X]) : ∫ t : ℝ, p.eval t ∂μ = ∫ t : ℝ, p.eval t ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add]
      rw [integral_add (integrable_eval_of_measure_Icc_compl hμ p)
          (integrable_eval_of_measure_Icc_compl hμ q),
        integral_add (integrable_eval_of_measure_Icc_compl hν p)
          (integrable_eval_of_measure_Icc_compl hν q), hp, hq]
    | monomial n a =>
      simp only [Polynomial.eval_monomial]; rw [integral_const_mul, integral_const_mul, hmom n]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ eq_of_forall_dist_le fun ε hε ↦ ?_
  let K : ℝ := max (μ.real univ) (ν.real univ) + 1
  have hK : 0 < K := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M f f.continuous.continuousOn
    (ε / (2 * K)) (div_pos hε (by positivity))
  have hbound (η : Measure ℝ) [IsFiniteMeasure η] (hη : η (Icc (-M) M)ᶜ = 0)
      (hfη : Integrable f η) (hηK : η.real univ < K) :
      |∫ t, p.eval t ∂η - ∫ t, f t ∂η| ≤ ε / 2 := by
    rw [← integral_sub (integrable_eval_of_measure_Icc_compl hη p) hfη]
    have hnorm : ∀ᵐ t ∂η, ‖p.eval t - f t‖ ≤ ε / (2 * K) := by
      filter_upwards [ae_iff.mpr hη] with t ht; exact (hp t ht).le
    exact (norm_integral_le_of_norm_le_const (μ := η) hnorm).trans
      ((mul_le_mul_of_nonneg_left hηK.le (div_pos hε (by positivity)).le).trans_eq
        (by field_simp [hK.ne']))
  have hfμ : Integrable f μ := Integrable.of_bound
    f.continuous.aestronglyMeasurable ‖f‖ (Eventually.of_forall f.norm_coe_le_norm)
  have hfν : Integrable f ν := Integrable.of_bound
    f.continuous.aestronglyMeasurable ‖f‖ (Eventually.of_forall f.norm_coe_le_norm)
  rw [Real.dist_eq]
  have heq : ∫ t, f t ∂μ - ∫ t, f t ∂ν =
      (∫ t, f t ∂μ - ∫ t, p.eval t ∂μ) + (∫ t, p.eval t ∂ν - ∫ t, f t ∂ν) := by
    rw [hpoly p]; ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm (∫ t, f t ∂μ)]
  exact (add_le_add
    (hbound μ hμ hfμ (lt_add_of_le_of_pos (le_max_left _ _) one_pos))
    (hbound ν hν hfν (lt_add_of_le_of_pos (le_max_right _ _) one_pos))).trans_eq (add_halves ε)

private lemma realSpectralPVM_diag_conjL2 {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {T : X →L[ℝ] X} (hT : IsSelfAdjoint T)
    (z : WithLp 2 (TauCeti.Complexification X)) :
    (T.complexifyL2.realSpectralPVM
        (ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.2 hT)).diag (conjL2 X z) =
      (T.complexifyL2.realSpectralPVM
        (ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.2 hT)).diag z := by
  have hT_ℂ := ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.2 hT
  refine measure_eq_of_forall_integral_pow_eq (M := ‖T.complexifyL2‖)
    (realSpectralPVM_diag_compl_Icc hT_ℂ le_rfl _) (realSpectralPVM_diag_compl_Icc hT_ℂ le_rfl _)
    fun k ↦ ?_
  rw [integral_pow_realSpectralPVM_diag hT_ℂ (conjL2 X z) k,
    integral_pow_realSpectralPVM_diag hT_ℂ z k, ← conjL2_complexifyL2_pow, inner_conjL2_conjL2]
  simp [real_inner_comm]

private lemma realSpectralPVM_proj_conjL2 {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {T : X →L[ℝ] X} (hT : IsSelfAdjoint T)
    (B : Set ℝ) (hB : MeasurableSet B) (z : WithLp 2 (TauCeti.Complexification X)) :
    (T.complexifyL2.realSpectralPVM
        (ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.2 hT)).proj B hB (conjL2 X z) =
      conjL2 X ((T.complexifyL2.realSpectralPVM
        (ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.2 hT)).proj B hB z) := by
  have hT_ℂ := ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.2 hT
  let P := T.complexifyL2.realSpectralPVM hT_ℂ
  let Q := P.proj B hB
  let Q' : WithLp 2 (TauCeti.Complexification X) →L[ℂ] WithLp 2 (TauCeti.Complexification X) :=
    LinearMap.mkContinuous
      { toFun u := conjL2 X (Q (conjL2 X u))
        map_add' _ _ := by simp
        map_smul' _ _ := by simp } 1 fun u ↦ by
      change ‖conjL2 X (Q (conjL2 X u))‖ ≤ 1 * ‖u‖
      rw [one_mul, norm_conjL2]
      exact (P.norm_proj_apply_le B hB (conjL2 X u)).trans (norm_conjL2 X u).le
  have hQ' : Q' = Q := by
    refine ContinuousLinearMap.eq_of_diagonal Q' Q fun u ↦ ?_
    have hu := inner_conjL2_conjL2 X (conjL2 X u) (Q (conjL2 X u))
    rw [conjL2_conjL2] at hu
    change ⟪u, conjL2 X (Q (conjL2 X u))⟫_ℂ = ⟪u, Q u⟫_ℂ
    rw [hu, P.inner_proj B hB (conjL2 X u), Complex.star_def, Complex.conj_ofReal,
      realSpectralPVM_diag_conjL2 hT u, P.inner_proj B hB u]
  exact (by simpa [Q', conjL2_conjL2] using (congrArg (fun f ↦ f (conjL2 X z)) hQ').symm :
    Q (conjL2 X z) = conjL2 X (Q z))

namespace ContinuousLinearMap

/-! ### Spectral diagonal measure and projections over `RCLike 𝕜`
-/

section RCLikeSpectral

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The real Borel spectral diagonal measure of a bounded self-adjoint operator `A : H →L[𝕜] H`
at `ψ : H`, defined via realification and `L²`-complexification. -/
def spectralDiagMeasure (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) : Measure ℝ :=
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  let hA_ℂ : IsSelfAdjoint (A.restrictScalars ℝ).complexifyL2 :=
    isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA)
  ((A.restrictScalars ℝ).complexifyL2.realSpectralPVM hA_ℂ).diag
    (WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ))

/-- Unfolding formula for `spectralDiagMeasure` in terms of `realSpectralPVM`. -/
theorem spectralDiagMeasure_def (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    spectralDiagMeasure A hA ψ =
      ((A.restrictScalars ℝ).complexifyL2.realSpectralPVM
        (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA))).diag
        (WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ)) := (rfl)

/-- Every real spectral diagonal measure `spectralDiagMeasure A hA ψ` is finite. -/
instance isFiniteMeasure_spectralDiagMeasure (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    IsFiniteMeasure (spectralDiagMeasure A hA ψ) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H; rw [spectralDiagMeasure_def]; infer_instance

/-- The total extended mass of `spectralDiagMeasure A hA ψ` is `‖ψ‖ₑ ^ 2`. -/
@[simp] theorem spectralDiagMeasure_univ (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    spectralDiagMeasure A hA ψ Set.univ = ‖ψ‖ₑ ^ 2 := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  rw [spectralDiagMeasure_def, TauCeti.ProjValMeasure.diag_univ,
    ← ofReal_norm, ← ofReal_norm, WithLp.complexification_norm_toLp_ofReal]

/-- The total real mass of `spectralDiagMeasure A hA ψ` is `‖ψ‖ ^ 2`. -/
@[simp] theorem spectralDiagMeasure_real_univ (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    (spectralDiagMeasure A hA ψ).real Set.univ = ‖ψ‖ ^ 2 := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  rw [spectralDiagMeasure_def, TauCeti.ProjValMeasure.diag_real_univ,
    WithLp.complexification_norm_toLp_ofReal]

/-- The spectral diagonal measure at `0` vanishes. -/
@[simp] theorem spectralDiagMeasure_zero (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    spectralDiagMeasure A hA 0 = 0 := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  rw [spectralDiagMeasure_def, TauCeti.Complexification.ofReal_zero, WithLp.toLp_zero,
    TauCeti.ProjValMeasure.diag_zero]

/-- `spectralDiagMeasure A hA ψ = 0` holds if and only if `ψ = 0`. -/
@[simp] theorem spectralDiagMeasure_eq_zero_iff (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    spectralDiagMeasure A hA ψ = 0 ↔ ψ = 0 := by
  rw [← Measure.measure_univ_eq_zero, spectralDiagMeasure_univ, pow_eq_zero_iff two_ne_zero,
    eNorm_eq_zero]

/-- `spectralDiagMeasure A hA ψ` vanishes outside `[-‖A‖, ‖A‖]`. -/
theorem spectralDiagMeasure_Icc_compl (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    spectralDiagMeasure A hA ψ (Icc (-‖A‖) ‖A‖)ᶜ = 0 := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  have hnorm : ‖(A.restrictScalars ℝ).complexifyL2‖ ≤ ‖A‖ := by
    rw [norm_complexifyL2, norm_restrictScalars]
  rw [spectralDiagMeasure_def]
  exact realSpectralPVM_diag_compl_Icc
    (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA)) hnorm _

/-- `spectralDiagMeasure A hA ψ` vanishes outside `spectrum ℝ (A.restrictScalars ℝ)`. -/
theorem spectralDiagMeasure_spectrum_compl (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    spectralDiagMeasure A hA ψ (spectrum ℝ (A.restrictScalars ℝ))ᶜ = 0 := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  have hA_ℝ : IsSelfAdjoint (A.restrictScalars ℝ) := isSelfAdjoint_restrictScalars_iff.2 hA
  let T_ℂ := (A.restrictScalars ℝ).complexifyL2
  have hA_ℂ : IsSelfAdjoint T_ℂ := isSelfAdjoint_complexifyL2_iff.2 hA_ℝ
  have := hA_ℂ.isStarNormal
  have hκ : Measurable (fun z : spectrum ℂ T_ℂ ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtypeVal
  have hclosed : IsClosed (spectrum ℝ (A.restrictScalars ℝ)) := by
    rw [← spectrum_complexifyL2 hA_ℝ]
    exact (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) _).isClosed
  rw [spectralDiagMeasure_def, T_ℂ.realSpectralPVM_diag hA_ℂ]
  dsimp only
  rw [Measure.map_apply hκ hclosed.measurableSet.compl]
  have hempty : (fun z : spectrum ℂ T_ℂ ↦ (z : ℂ).re) ⁻¹'
      (spectrum ℝ (A.restrictScalars ℝ))ᶜ = ∅ := by
    ext ⟨z, hz⟩
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    rw [← spectrum_complexifyL2 hA_ℝ]; exact hA_ℂ.spectrumRestricts.apply_mem hz
  rw [hempty, measure_empty]

/-- Real part of `⟪ψ, (A ^ n) ψ⟫_𝕜` equals the `n`-th moment of `spectralDiagMeasure A hA ψ`. -/
theorem re_inner_pow_eq_integral_spectralDiagMeasure (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    (ψ : H) (n : ℕ) :
    RCLike.re ⟪ψ, (A ^ n) ψ⟫_𝕜 = ∫ t : ℝ, t ^ n ∂(spectralDiagMeasure A hA ψ) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  have hA_ℝ : IsSelfAdjoint (A.restrictScalars ℝ) := isSelfAdjoint_restrictScalars_iff.2 hA
  have hA_ℂ : IsSelfAdjoint (A.restrictScalars ℝ).complexifyL2 :=
    isSelfAdjoint_complexifyL2_iff.2 hA_ℝ
  rw [spectralDiagMeasure_def, integral_pow_realSpectralPVM_diag hA_ℂ]
  have hpow : (A.restrictScalars ℝ).complexifyL2 ^ n =
      ((A ^ n).restrictScalars ℝ).complexifyL2 := by
    induction n with
    | zero => exact complexifyL2_id.symm
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, mul_def, ← complexifyL2_comp]
      congr 1
  rw [hpow, complexifyL2_toLp_ofReal, WithLp.complexification_re_inner]
  simp [real_inner_eq_re_inner 𝕜]

/-- Full `𝕜`-valued quadratic form `⟪ψ, (A ^ n) ψ⟫_𝕜` as the real `n`-th moment of
`spectralDiagMeasure A hA ψ`. -/
theorem inner_pow_eq_integral_spectralDiagMeasure (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    (ψ : H) (n : ℕ) :
    ⟪ψ, (A ^ n) ψ⟫_𝕜 = ((∫ t : ℝ, t ^ n ∂(spectralDiagMeasure A hA ψ) : ℝ) : 𝕜) := by
  rw [← re_inner_pow_eq_integral_spectralDiagMeasure A hA ψ n]
  exact (RCLike.conj_eq_iff_re.mp ((inner_conj_symm _ _).trans ((hA.pow n).isSymmetric ψ ψ))).symm

/-- The spectral projection of a bounded self-adjoint operator `A : H →L[𝕜] H` onto a measurable
set `B ⊆ ℝ`, obtained by descending the real PVM of the complexification. -/
def spectralProj (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (B : Set ℝ)
    (hB : MeasurableSet B) : H →L[𝕜] H :=
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  let hA_ℝ : IsSelfAdjoint (A.restrictScalars ℝ) := isSelfAdjoint_restrictScalars_iff.2 hA
  let hA_ℂ : IsSelfAdjoint (A.restrictScalars ℝ).complexifyL2 :=
    isSelfAdjoint_complexifyL2_iff.2 hA_ℝ
  let Q := ((A.restrictScalars ℝ).complexifyL2.realSpectralPVM hA_ℂ).proj B hB
  let ι : H → WithLp 2 (TauCeti.Complexification H) :=
    fun ψ ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ)
  have hQ_real (ψ : H) : ι (Q (ι ψ)).ofLp.re = Q (ι ψ) :=
    (eq_toLp_ofReal_of_conjL2_eq
      (by rw [← realSpectralPVM_proj_conjL2 hA_ℝ B hB, conjL2_toLp_ofReal])).symm
  LinearMap.mkContinuous
    { toFun ψ := (Q (ι ψ)).ofLp.re
      map_add' ψ φ := by
        have h1 : Q (ι (ψ + φ)) = Q (ι ψ) + Q (ι φ) := by
          dsimp only [ι]; rw [toLp_ofReal_add, map_add]
        have h2 := congrArg (fun w : WithLp 2 (TauCeti.Complexification H) ↦ w.ofLp.re) h1
        rw [WithLp.ofLp_add, TauCeti.Complexification.add_re] at h2; exact h2
      map_smul' c ψ := by
        let M_c : H →L[ℝ] H := (c • ContinuousLinearMap.id 𝕜 H).restrictScalars ℝ
        have hcomm_ℝ : M_c.comp (A.restrictScalars ℝ) = (A.restrictScalars ℝ).comp M_c := by
          ext x; simp [M_c]
        have hcomm_ℂ : Commute M_c.complexifyL2 (A.restrictScalars ℝ).complexifyL2 := by
          rw [Commute, SemiconjBy, mul_def, mul_def, ← complexifyL2_comp, ← complexifyL2_comp,
            hcomm_ℝ]
        have hcomm_Q : Commute M_c.complexifyL2 Q := by
          have := hA_ℂ.isStarNormal; dsimp only [Q]; rw [realSpectralPVM_proj]
          exact ((A.restrictScalars ℝ).complexifyL2.forall_commute_spectralPVM_proj_iff
            M_c.complexifyL2).2 hcomm_ℂ _ _
        have h1 : Q (ι (c • ψ)) = Q (M_c.complexifyL2 (ι ψ)) := by
          congr 1; rw [complexifyL2_toLp_ofReal]; simp [M_c, ι]
        have h2 : Q (M_c.complexifyL2 (ι ψ)) = M_c.complexifyL2 (Q (ι ψ)) :=
          (DFunLike.congr_fun hcomm_Q.eq (ι ψ)).symm
        have h3 : M_c.complexifyL2 (Q (ι ψ)) = ι (c • (Q (ι ψ)).ofLp.re) := by
          rw [← hQ_real ψ, complexifyL2_toLp_ofReal]; simp [M_c, ι]
        rw [RingHom.id_apply]
        exact (congrArg (fun w : WithLp 2 (TauCeti.Complexification H) ↦ w.ofLp.re)
          (h1.trans (h2.trans h3))).trans (by simp [ι]) }
    1 fun ψ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hqr := hQ_real ψ; dsimp only [ι] at hqr
      rw [one_mul, ← WithLp.complexification_norm_toLp_ofReal, hqr]
      exact ((TauCeti.ProjValMeasure.norm_proj_apply_le _ B hB (ι ψ)).trans
        (WithLp.complexification_norm_toLp_ofReal ψ).le)

/-- Lifting `spectralProj A hA B hB ψ` into `WithLp 2 (TauCeti.Complexification H)` coincides with
applying the complexified real spectral PVM projection. -/
theorem toLp_ofReal_spectralProj_apply (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (B : Set ℝ)
    (hB : MeasurableSet B) (ψ : H) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    WithLp.toLp 2 (TauCeti.Complexification.ofReal (spectralProj A hA B hB ψ)) =
      ((A.restrictScalars ℝ).complexifyL2.realSpectralPVM
        (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA))).proj B hB
        (WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ)) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  have hA_ℝ : IsSelfAdjoint (A.restrictScalars ℝ) := isSelfAdjoint_restrictScalars_iff.2 hA
  exact (eq_toLp_ofReal_of_conjL2_eq
    (by rw [← realSpectralPVM_proj_conjL2 hA_ℝ B hB, conjL2_toLp_ofReal])).symm

/-- Extended squared norm of `spectralProj A hA B hB ψ` equals `(spectralDiagMeasure A hA ψ) B`. -/
theorem enorm_sq_spectralProj_apply (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (B : Set ℝ)
    (hB : MeasurableSet B) (ψ : H) :
    ‖spectralProj A hA B hB ψ‖ₑ ^ 2 = spectralDiagMeasure A hA ψ B := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  rw [← ofReal_norm, ← WithLp.complexification_norm_toLp_ofReal, ofReal_norm,
    toLp_ofReal_spectralProj_apply, spectralDiagMeasure_def,
    TauCeti.ProjValMeasure.enorm_sq_proj_apply]

/-- Squared norm of `spectralProj A hA B hB ψ` equals `(spectralDiagMeasure A hA ψ).real B`. -/
theorem norm_spectralProj_apply_sq (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (B : Set ℝ)
    (hB : MeasurableSet B) (ψ : H) :
    ‖spectralProj A hA B hB ψ‖ ^ 2 = (spectralDiagMeasure A hA ψ).real B := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  rw [← WithLp.complexification_norm_toLp_ofReal, toLp_ofReal_spectralProj_apply,
    TauCeti.ProjValMeasure.norm_sq_proj_apply, spectralDiagMeasure_def]; rfl

/-- Every Borel spectral projection `spectralProj A hA B hB` is self-adjoint. -/
theorem isSelfAdjoint_spectralProj (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (B : Set ℝ)
    (hB : MeasurableSet B) : IsSelfAdjoint (spectralProj A hA B hB) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  rw [← isSelfAdjoint_restrictScalars_iff, isSelfAdjoint_iff_isSymmetric]; intro u v
  change ⟪spectralProj A hA B hB u, v⟫_ℝ = ⟪u, spectralProj A hA B hB v⟫_ℝ
  have h := (((A.restrictScalars ℝ).complexifyL2.realSpectralPVM
    (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA))).isSelfAdjoint_proj
    B hB).isSymmetric (WithLp.toLp 2 (TauCeti.Complexification.ofReal u))
    (WithLp.toLp 2 (TauCeti.Complexification.ofReal v))
  simp only [ContinuousLinearMap.coe_coe] at h
  have hre := congrArg Complex.re h
  rw [← toLp_ofReal_spectralProj_apply A hA B hB u,
    ← toLp_ofReal_spectralProj_apply A hA B hB v,
    WithLp.complexification_re_inner, WithLp.complexification_re_inner] at hre
  simpa only [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im,
    inner_zero_left, inner_zero_right, add_zero] using hre

/-- Spectral projection onto `Set.univ` is the identity operator. -/
@[simp] theorem spectralProj_univ (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    spectralProj A hA Set.univ MeasurableSet.univ = ContinuousLinearMap.id 𝕜 H := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H; ext ψ; apply toLp_ofReal_inj; dsimp only
  rw [toLp_ofReal_spectralProj_apply, TauCeti.ProjValMeasure.proj_univ]; rfl

/-- Spectral projection onto `∅` is `0`. -/
@[simp] theorem spectralProj_empty (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    spectralProj A hA ∅ MeasurableSet.empty = 0 := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H; ext ψ; apply toLp_ofReal_inj; dsimp only
  rw [toLp_ofReal_spectralProj_apply, TauCeti.ProjValMeasure.proj_empty]; simp

/-- Spectral projections satisfy the multiplicative intersection law. -/
theorem spectralProj_inter (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (B₁ B₂ : Set ℝ)
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    spectralProj A hA B₁ hB₁ * spectralProj A hA B₂ hB₂ =
      spectralProj A hA (B₁ ∩ B₂) (hB₁.inter hB₂) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H; ext ψ; apply toLp_ofReal_inj; dsimp only
  change WithLp.toLp 2 (TauCeti.Complexification.ofReal
      (spectralProj A hA B₁ hB₁ (spectralProj A hA B₂ hB₂ ψ))) = _
  rw [toLp_ofReal_spectralProj_apply A hA B₁ hB₁, toLp_ofReal_spectralProj_apply A hA B₂ hB₂,
    ← mul_apply_eq_comp, TauCeti.ProjValMeasure.proj_inter,
    ← toLp_ofReal_spectralProj_apply A hA (B₁ ∩ B₂) (hB₁.inter hB₂)]

/-- Every spectral projection is idempotent. -/
@[simp] theorem spectralProj_idem (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (B : Set ℝ)
    (hB : MeasurableSet B) :
    spectralProj A hA B hB * spectralProj A hA B hB = spectralProj A hA B hB := by
  rw [spectralProj_inter A hA B B hB hB]; congr 1; exact Set.inter_self B

/-- Spectral projection onto `Bᶜ` equals `id - spectralProj A hA B hB`. -/
@[simp] theorem spectralProj_compl (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (B : Set ℝ)
    (hB : MeasurableSet B) :
    spectralProj A hA Bᶜ hB.compl = ContinuousLinearMap.id 𝕜 H - spectralProj A hA B hB := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H; ext ψ; apply toLp_ofReal_inj; dsimp only
  rw [toLp_ofReal_spectralProj_apply A hA Bᶜ hB.compl ψ, TauCeti.ProjValMeasure.proj_compl _ B hB,
    sub_apply, ContinuousLinearMap.id_apply, ← toLp_ofReal_spectralProj_apply A hA B hB ψ]
  apply WithLp.ofLp_injective 2; ext <;> simp

/-- Every Borel spectral projection of `A` commutes with `A`. -/
theorem commute_spectralProj (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (B : Set ℝ)
    (hB : MeasurableSet B) : Commute (spectralProj A hA B hB) A := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  have hA_ℝ : IsSelfAdjoint (A.restrictScalars ℝ) := isSelfAdjoint_restrictScalars_iff.2 hA
  have hA_ℂ : IsSelfAdjoint (A.restrictScalars ℝ).complexifyL2 :=
    isSelfAdjoint_complexifyL2_iff.2 hA_ℝ
  have := hA_ℂ.isStarNormal
  have hcomm_ℂ : Commute (((A.restrictScalars ℝ).complexifyL2.realSpectralPVM hA_ℂ).proj B hB)
      (A.restrictScalars ℝ).complexifyL2 := by
    rw [realSpectralPVM_proj]
    exact (((A.restrictScalars ℝ).complexifyL2.forall_commute_spectralPVM_proj_iff _).2
      (Commute.refl _) _ _).symm
  ext ψ; apply toLp_ofReal_inj; dsimp only
  change WithLp.toLp 2 (TauCeti.Complexification.ofReal (spectralProj A hA B hB (A ψ))) =
    WithLp.toLp 2 (TauCeti.Complexification.ofReal (A (spectralProj A hA B hB ψ)))
  have hL : WithLp.toLp 2 (TauCeti.Complexification.ofReal (A ψ)) =
      (A.restrictScalars ℝ).complexifyL2 (WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ)) := by
    rw [complexifyL2_toLp_ofReal]; rfl
  have hR : WithLp.toLp 2 (TauCeti.Complexification.ofReal (A (spectralProj A hA B hB ψ))) =
      (A.restrictScalars ℝ).complexifyL2
        (WithLp.toLp 2 (TauCeti.Complexification.ofReal (spectralProj A hA B hB ψ))) := by
    rw [complexifyL2_toLp_ofReal]; rfl
  rw [toLp_ofReal_spectralProj_apply, hL, hR, toLp_ofReal_spectralProj_apply]
  exact DFunLike.congr_fun hcomm_ℂ.eq _

/-- Spectral diagonal measure of `spectralProj A hA U hU ψ` equals
`(spectralDiagMeasure A hA ψ).restrict U`. -/
@[simp] theorem spectralDiagMeasure_spectralProj (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    {U : Set ℝ} (hU : MeasurableSet U) (ψ : H) :
    spectralDiagMeasure A hA (spectralProj A hA U hU ψ) =
      (spectralDiagMeasure A hA ψ).restrict U := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  rw [spectralDiagMeasure_def, spectralDiagMeasure_def, toLp_ofReal_spectralProj_apply,
    TauCeti.ProjValMeasure.diag_proj]

/-- Quadratic homogeneity of `spectralDiagMeasure`:
`spectralDiagMeasure A hA (c • ψ) = (‖c‖ₑ ^ 2) • spectralDiagMeasure A hA ψ`. -/
theorem spectralDiagMeasure_smul (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (c : 𝕜) (ψ : H) :
    spectralDiagMeasure A hA (c • ψ) = (‖c‖ₑ ^ 2) • spectralDiagMeasure A hA ψ := by
  ext B hB
  rw [← enorm_sq_spectralProj_apply A hA B hB (c • ψ), map_smul, eNorm_smul, mul_pow,
    enorm_sq_spectralProj_apply A hA B hB ψ, smul_apply, smul_eq_mul]

/-- The eigenspace `(A - μ • id).ker` equals the range of the singleton spectral projection at
`μ`. -/
theorem ker_sub_smul_eq_range_spectralProj_singleton (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    (μ : ℝ) :
    (A - (μ : 𝕜) • ContinuousLinearMap.id 𝕜 H).ker =
      (spectralProj A hA {μ} (measurableSet_singleton μ)).range := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  have hA_ℝ : IsSelfAdjoint (A.restrictScalars ℝ) := isSelfAdjoint_restrictScalars_iff.2 hA
  have hA_ℂ : IsSelfAdjoint (A.restrictScalars ℝ).complexifyL2 :=
    isSelfAdjoint_complexifyL2_iff.2 hA_ℝ
  ext ψ
  have hker_ℂ := (A.restrictScalars ℝ).complexifyL2.ker_sub_smul_eq_range_realSpectralPVM_singleton
    hA_ℂ μ
  have hmem_ℂ : WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ) ∈
      ((A.restrictScalars ℝ).complexifyL2 -
        (μ : ℂ) • ContinuousLinearMap.id ℂ (WithLp 2 (TauCeti.Complexification H))).ker ↔
      (A - (μ : 𝕜) • ContinuousLinearMap.id 𝕜 H) ψ = 0 := by
    change ((A.restrictScalars ℝ).complexifyL2 -
        (μ : ℂ) • ContinuousLinearMap.id ℂ (WithLp 2 (TauCeti.Complexification H)))
      (WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ)) = 0 ↔
      (A - (μ : 𝕜) • ContinuousLinearMap.id 𝕜 H) ψ = 0
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    have hsmul : (μ : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ) =
        WithLp.toLp 2 (TauCeti.Complexification.ofReal ((μ : 𝕜) • ψ)) := by
      apply WithLp.ofLp_injective 2; ext <;> simp
    rw [hsmul, complexifyL2_toLp_ofReal]
    exact ⟨fun h ↦ toLp_ofReal_inj h, fun h ↦ by
      simpa using congrArg (fun x ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) h⟩
  have hrng_ℂ : WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ) ∈
      ((A.restrictScalars ℝ).complexifyL2.realSpectralPVM hA_ℂ |>.proj {μ}
        (measurableSet_singleton μ)).range ↔
      ψ ∈ (spectralProj A hA {μ} (measurableSet_singleton μ)).range := by
    rw [TauCeti.ProjValMeasure.mem_range_proj_iff _ (measurableSet_singleton μ),
      ← toLp_ofReal_spectralProj_apply A hA {μ} (measurableSet_singleton μ)]
    refine ⟨fun h ↦ ⟨ψ, toLp_ofReal_inj h⟩, ?_⟩
    rintro ⟨φ, rfl⟩
    have hid := DFunLike.congr_fun (spectralProj_idem A hA {μ} (measurableSet_singleton μ)) φ
    rw [mul_apply_eq_comp] at hid
    simpa using congrArg (fun x ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) hid
  exact (hmem_ℂ.symm.trans (SetLike.ext_iff.1 hker_ℂ _)).trans hrng_ℂ

/-- Coordinatewise conjugation on `WithLp 2 (TauCeti.Complexification X)` preserves the real
spectral diagonal measure of the complexification of a real self-adjoint operator. -/
theorem realSpectralPVM_diag_conj {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {T : X →L[ℝ] X} (hT : IsSelfAdjoint T)
    (z : WithLp 2 (TauCeti.Complexification X)) :
    (T.complexifyL2.realSpectralPVM (isSelfAdjoint_complexifyL2_iff.2 hT)).diag
        (WithLp.toLp 2 (TauCeti.Complexification.conj X z.ofLp)) =
      (T.complexifyL2.realSpectralPVM (isSelfAdjoint_complexifyL2_iff.2 hT)).diag z :=
  realSpectralPVM_diag_conjL2 hT z

/-- Restricting a bounded self-adjoint operator `A` to a closed `A`-invariant subspace yields a
self-adjoint operator. -/
theorem isSelfAdjoint_restrict (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    {U : Submodule 𝕜 H} [CompleteSpace U] (hU : ∀ x ∈ U, A x ∈ U) :
    IsSelfAdjoint (A.restrict hU) := by
  have hU' : ∀ x ∈ U, adjoint A x ∈ U := by simpa [hA.adjoint_eq] using hU
  rw [isSelfAdjoint_iff', adjoint_restrict hU hU']; ext x; simp [hA.adjoint_eq]

/-- Restricting a bounded self-adjoint operator `A` to a closed `A`-invariant subspace `U`
preserves the spectral diagonal measure of every `ψ : U`. -/
theorem spectralDiagMeasure_restrict (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    {U : Submodule 𝕜 H} [CompleteSpace U] (hU : ∀ x ∈ U, A x ∈ U) (ψ : U) :
    spectralDiagMeasure (A.restrict hU) (isSelfAdjoint_restrict A hA hU) ψ =
      spectralDiagMeasure A hA (ψ : H) := by
  have hnorm : ‖A.restrict hU‖ ≤ ‖A‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ A.le_opNorm (x : H)
  have hIcc₁ : spectralDiagMeasure (A.restrict hU) (isSelfAdjoint_restrict A hA hU) ψ
      (Icc (-‖A‖) ‖A‖)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (Icc_subset_Icc (neg_le_neg hnorm) hnorm))
      (spectralDiagMeasure_Icc_compl _ _ ψ)
  refine measure_eq_of_forall_integral_pow_eq hIcc₁ (spectralDiagMeasure_Icc_compl A hA (ψ : H))
    fun k ↦ ?_
  have hpow (x : U) : (((A.restrict hU) ^ k) x : H) = (A ^ k) (x : H) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change ((A.restrict hU ((A.restrict hU ^ k) x) : U) : H) = A ((A ^ k) (x : H))
      rw [coe_restrict_apply, ih]
  rw [← re_inner_pow_eq_integral_spectralDiagMeasure,
    ← re_inner_pow_eq_integral_spectralDiagMeasure, Submodule.coe_inner, hpow]

end RCLikeSpectral

/-! ### Continuous functional calculus bridges and uniqueness -/

section ContinuousFunctionalCalculus

open scoped ContinuousFunctionalCalculus

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- Under a compatible `ℝ`-algebra structure on `H →L[𝕜] H`, `spectralDiagMeasure A hA ψ`
vanishes outside `spectrum ℝ A`. -/
theorem spectralDiagMeasure_spectrum_compl' (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    spectralDiagMeasure A hA ψ (spectrum ℝ A)ᶜ = 0 := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  rw [← spectrum_restrictScalars A]; exact spectralDiagMeasure_spectrum_compl A hA ψ

/-- Uniqueness of the continuous real functional calculus `C(spectrum ℝ A, ℝ) →ₐ[ℝ] (H →L[𝕜] H)`. -/
theorem spectral_cfcHom_unique (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    (φ : C(spectrum ℝ A, ℝ) →ₐ[ℝ] (H →L[𝕜] H)) (hφ : Continuous φ)
    (hid : φ ((ContinuousMap.id ℝ).restrict (spectrum ℝ A)) = A) :
    φ = (cfcHom (R := ℝ) hA).toAlgHom := by
  have hX : φ (Polynomial.toContinuousMapOnAlgHom (spectrum ℝ A) Polynomial.X) =
      (cfcHom (R := ℝ) hA).toAlgHom
        (Polynomial.toContinuousMapOnAlgHom (spectrum ℝ A) Polynomial.X) := by
    have hcomp : Polynomial.toContinuousMapOnAlgHom (spectrum ℝ A) Polynomial.X =
        (ContinuousMap.id ℝ).restrict (spectrum ℝ A) := by ext x; simp
    rw [hcomp, hid, StarAlgHom.coe_toAlgHom, cfcHom_id]
  exact ContinuousMap.algHom_ext_map_X hφ (cfcHom_continuous hA) hX

/-- Uniqueness of the real continuous functional calculus assuming boundedness instead of
continuity. -/
theorem spectral_cfcHom_unique_of_bound (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    (φ : C(spectrum ℝ A, ℝ) →ₐ[ℝ] (H →L[𝕜] H)) (hbd : ∃ C : ℝ, ∀ f, ‖φ f‖ ≤ C * ‖f‖)
    (hid : φ ((ContinuousMap.id ℝ).restrict (spectrum ℝ A)) = A) :
    φ = (cfcHom (R := ℝ) hA).toAlgHom := by
  obtain ⟨C, hC⟩ := hbd
  exact spectral_cfcHom_unique A hA φ
    (AddMonoidHomClass.continuous_of_bound φ.toAddMonoidHom C hC) hid

/-- The real continuous functional calculus `cfcHom (R := ℝ) hA` is isometric. -/
theorem norm_cfcHom_real (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (f : C(spectrum ℝ A, ℝ)) :
    ‖cfcHom (R := ℝ) hA f‖ = ‖f‖ := by
  have : IsScalarTower ℝ ℝ (H →L[𝕜] H) := inferInstance
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  have hA_ℝ : IsSelfAdjoint (A.restrictScalars ℝ) := isSelfAdjoint_restrictScalars_iff.2 hA
  let g : ℝ → ℝ := Function.extend Subtype.val f 0
  have hgf (x : spectrum ℝ A) : g x = f x := Subtype.val_injective.extend_apply f 0 x
  have hg : ContinuousOn g (spectrum ℝ A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr fun x ↦ (hgf x).symm
  have hsp : spectrum ℝ (A.restrictScalars ℝ) = spectrum ℝ A := spectrum_restrictScalars A
  have hg_ℝ : ContinuousOn g (spectrum ℝ (A.restrictScalars ℝ)) := by rwa [hsp]
  have hcfc_res : (cfc g A).restrictScalars ℝ = cfc g (A.restrictScalars ℝ) :=
    restrictScalars_cfc g A
  rw [cfcHom_eq_cfc_extend 0 hA, ← norm_restrictScalars (𝕜' := ℝ), hcfc_res,
    cfc_apply g (A.restrictScalars ℝ) hA_ℝ hg_ℝ, norm_cfcHom (ha := hA_ℝ)]
  apply le_antisymm
  · refine ContinuousMap.norm_le _ (norm_nonneg f) |>.2 fun x ↦ ?_
    rw [ContinuousMap.coe_mk, Set.domRestrict_apply, hgf ⟨x.val, hsp ▸ x.property⟩]
    exact f.norm_coe_le_norm _
  · refine ContinuousMap.norm_le _ (norm_nonneg _) |>.2 fun x ↦ ?_
    have hx : x.val ∈ spectrum ℝ (A.restrictScalars ℝ) := hsp.symm ▸ x.property
    simpa only [ContinuousMap.coe_mk, Set.domRestrict_apply, hgf x] using
      ContinuousMap.norm_coe_le_norm
        ({ toFun := (spectrum ℝ (A.restrictScalars ℝ)).domRestrict g,
           continuous_toFun := continuousOn_iff_continuous_domRestrict.mp hg_ℝ } :
          C(spectrum ℝ (A.restrictScalars ℝ), ℝ))
        ⟨x.val, hx⟩

/-- Spectral integral representation for `cfcHom (R := ℝ) hA`. -/
theorem re_inner_cfcHom_eq_integral_spectralDiagMeasure (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    (f : C(spectrum ℝ A, ℝ)) (ψ : H) :
    RCLike.re ⟪ψ, cfcHom (R := ℝ) hA f ψ⟫_𝕜 =
      ∫ x : ℝ, Function.extend Subtype.val f 0 x ∂(spectralDiagMeasure A hA ψ) := by
  let μ := spectralDiagMeasure A hA ψ
  have hsupp : μ (spectrum ℝ A)ᶜ = 0 := spectralDiagMeasure_spectrum_compl' A hA ψ
  have hcomp : IsCompact (spectrum ℝ A) :=
    ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) A
  have hint (g : C(spectrum ℝ A, ℝ)) : Integrable (Function.extend Subtype.val g 0) μ := by
    have hcont : ContinuousOn (Function.extend Subtype.val g 0) (spectrum ℝ A) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact g.continuous.congr fun x ↦ (Subtype.val_injective.extend_apply g 0 x).symm
    have hion := hcont.integrableOn_compact hcomp (μ := μ)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)] at hion
  let φ₁ : C(spectrum ℝ A, ℝ) → ℝ := fun g ↦ RCLike.re ⟪ψ, cfcHom (R := ℝ) hA g ψ⟫_𝕜
  let φ₂ : C(spectrum ℝ A, ℝ) → ℝ := fun g ↦ ∫ x : ℝ, Function.extend Subtype.val g 0 x ∂μ
  have hφ₁ : Continuous φ₁ := RCLike.reCLM.continuous.comp
    (continuous_const.inner ((ContinuousLinearMap.apply 𝕜 H ψ).continuous.comp
      (cfcHom_continuous hA)))
  have hφ₂ : Continuous φ₂ := by
    let K : NNReal := ⟨μ.real univ, measureReal_nonneg⟩
    refine (LipschitzWith.of_dist_le_mul (K := K) fun g₁ g₂ ↦ ?_).continuous
    dsimp only [φ₂]
    have hnorm : ∀ᵐ x ∂μ, ‖Function.extend Subtype.val g₁ 0 x -
        Function.extend Subtype.val g₂ 0 x‖ ≤ dist g₁ g₂ := by
      filter_upwards [ae_iff.mpr hsupp] with x hx
      rw [Subtype.val_injective.extend_apply g₁ 0 ⟨x, hx⟩,
        Subtype.val_injective.extend_apply g₂ 0 ⟨x, hx⟩, dist_eq_norm]
      exact (g₁ - g₂).norm_coe_le_norm ⟨x, hx⟩
    rw [Real.dist_eq, ← integral_sub (hint g₁) (hint g₂), ← Real.norm_eq_abs, mul_comm]
    exact norm_integral_le_of_norm_le_const hnorm
  have hsub : (polynomialFunctions (spectrum ℝ A) : Set C(spectrum ℝ A, ℝ)) ⊆
      {g | φ₁ g = φ₂ g} := by
    rw [polynomialFunctions_coe]; rintro _ ⟨p, rfl⟩
    change φ₁ (p.toContinuousMapOn (spectrum ℝ A)) = φ₂ (p.toContinuousMapOn (spectrum ℝ A))
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hadd : (p + q).toContinuousMapOn (spectrum ℝ A) =
          p.toContinuousMapOn (spectrum ℝ A) + q.toContinuousMapOn (spectrum ℝ A) := by ext; simp
      rw [hadd]
      simp only [φ₁, φ₂, map_add, add_apply, inner_add_right] at hp hq ⊢
      have hae : (fun x ↦ Function.extend Subtype.val
          (p.toContinuousMapOn (spectrum ℝ A) + q.toContinuousMapOn (spectrum ℝ A)) 0 x) =ᵐ[μ]
          fun x ↦ Function.extend Subtype.val (p.toContinuousMapOn (spectrum ℝ A)) 0 x +
            Function.extend Subtype.val (q.toContinuousMapOn (spectrum ℝ A)) 0 x := by
        filter_upwards [ae_iff.mpr hsupp] with x hx
        have h1 := Subtype.val_injective.extend_apply
          (p.toContinuousMapOn (spectrum ℝ A)) 0 ⟨x, hx⟩
        have h2 := Subtype.val_injective.extend_apply
          (q.toContinuousMapOn (spectrum ℝ A)) 0 ⟨x, hx⟩
        have h12 := Subtype.val_injective.extend_apply
          (p.toContinuousMapOn (spectrum ℝ A) + q.toContinuousMapOn (spectrum ℝ A)) 0 ⟨x, hx⟩
        simpa [h1, h2] using h12
      rw [integral_congr_ae hae, integral_add (hint _) (hint _), hp, hq]
    | monomial k a =>
      have hpow : (Polynomial.monomial k a).toContinuousMapOn (spectrum ℝ A) =
          a • ((ContinuousMap.id ℝ).restrict (spectrum ℝ A)) ^ k := by ext x; simp
      rw [hpow]
      simp only [φ₁, φ₂, map_smul, map_pow, cfcHom_id, ← IsScalarTower.algebraMap_smul 𝕜 a,
        smul_apply, RCLike.algebraMap_eq_ofReal, inner_smul_right, RCLike.re_ofReal_mul]
      have hae : (fun x : ℝ ↦ Function.extend Subtype.val
          (a • ((ContinuousMap.id ℝ).restrict (spectrum ℝ A)) ^ k) 0 x) =ᵐ[μ]
          fun x ↦ a * x ^ k := by
        filter_upwards [ae_iff.mpr hsupp] with x hx
        simpa using Subtype.val_injective.extend_apply
          (a • ((ContinuousMap.id ℝ).restrict (spectrum ℝ A)) ^ k) 0 ⟨x, hx⟩
      rw [integral_congr_ae hae, integral_const_mul,
        re_inner_pow_eq_integral_spectralDiagMeasure A hA ψ k]
  have hdense : closure (polynomialFunctions (spectrum ℝ A) : Set C(spectrum ℝ A, ℝ)) =
      Set.univ := by
    rw [← Subalgebra.topologicalClosure_coe, polynomialFunctions.topologicalClosure]; rfl
  exact (hdense ▸ closure_minimal hsub (isClosed_eq hφ₁ hφ₂)) (Set.mem_univ f)

/-- Spectral integral formula for `cfc f A` when `f : ℝ → ℝ` is continuous on `spectrum ℝ A`. -/
theorem re_inner_cfc_eq_integral_spectralDiagMeasure (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ A)) (ψ : H) :
    RCLike.re ⟪ψ, cfc f A ψ⟫_𝕜 = ∫ x : ℝ, f x ∂(spectralDiagMeasure A hA ψ) := by
  rw [cfc_apply f A hA hf, re_inner_cfcHom_eq_integral_spectralDiagMeasure]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (spectralDiagMeasure_spectrum_compl' A hA ψ)] with x hx
  exact Subtype.val_injective.extend_apply
    (⟨_, hf.domRestrict⟩ : C(spectrum ℝ A, ℝ)) 0 ⟨x, hx⟩

/-- Action of the real continuous functional calculus `cfc f A` on an eigenvector of `A`. -/
theorem spectral_cfc_eigenvalue (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ A)) {ψ : H} {r : ℝ} (hψ : A ψ = (r : 𝕜) • ψ) :
    cfc f A ψ = (f r : 𝕜) • ψ := by
  by_cases h0 : ψ = 0
  · simp [h0]
  have hr : r ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff, isUnit_iff_bijective]
    intro hbij; apply h0; apply hbij.1
    rw [map_zero, sub_apply, Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_smul 𝕜 r,
      smul_apply, one_apply_eq_self, RCLike.algebraMap_eq_ofReal, hψ, sub_self]
  have hhom (g : C(spectrum ℝ A, ℝ)) : cfcHom (R := ℝ) hA g ψ = (g ⟨r, hr⟩ : 𝕜) • ψ := by
    let φ₁ : C(spectrum ℝ A, ℝ) → H := fun g ↦ cfcHom (R := ℝ) hA g ψ
    let φ₂ : C(spectrum ℝ A, ℝ) → H := fun g ↦ (g ⟨r, hr⟩ : 𝕜) • ψ
    have hφ₁ : Continuous φ₁ :=
      (ContinuousLinearMap.apply 𝕜 H ψ).continuous.comp (cfcHom_continuous hA)
    have hφ₂ : Continuous φ₂ :=
      (RCLike.continuous_ofReal.comp
        (continuous_eval_const (⟨r, hr⟩ : spectrum ℝ A))).smul continuous_const
    have hsub : (polynomialFunctions (spectrum ℝ A) : Set C(spectrum ℝ A, ℝ)) ⊆
        {g | φ₁ g = φ₂ g} := by
      rw [polynomialFunctions_coe]; rintro _ ⟨p, rfl⟩
      change φ₁ (p.toContinuousMapOn (spectrum ℝ A)) = φ₂ (p.toContinuousMapOn (spectrum ℝ A))
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        have hadd : (p + q).toContinuousMapOn (spectrum ℝ A) =
            p.toContinuousMapOn (spectrum ℝ A) + q.toContinuousMapOn (spectrum ℝ A) := by ext; simp
        rw [hadd]
        simp only [φ₁, φ₂, map_add, add_apply, add_apply, add_smul] at hp hq ⊢
        rw [hp, hq]
      | monomial k a =>
        have hpow_ψ : (A ^ k) ψ = ((r ^ k : ℝ) : 𝕜) • ψ := by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ']
            change A ((A ^ k) ψ) = ((r ^ (k + 1) : ℝ) : 𝕜) • ψ
            rw [ih, map_smul, hψ, smul_comm, smul_smul, pow_succ', RCLike.ofReal_mul]
        have hpow : (Polynomial.monomial k a).toContinuousMapOn (spectrum ℝ A) =
            a • ((ContinuousMap.id ℝ).restrict (spectrum ℝ A)) ^ k := by ext x; simp
        rw [hpow]
        simp only [φ₁, φ₂, map_smul, map_pow, cfcHom_id, ← IsScalarTower.algebraMap_smul 𝕜 a,
          smul_apply, RCLike.algebraMap_eq_ofReal, hpow_ψ, smul_smul, smul_apply,
          pow_apply, ContinuousMap.restrict_apply, ContinuousMap.id_apply,
          smul_eq_mul, RCLike.ofReal_mul]
    have hdense : closure (polynomialFunctions (spectrum ℝ A) : Set C(spectrum ℝ A, ℝ)) =
        Set.univ := by
      rw [← Subalgebra.topologicalClosure_coe, polynomialFunctions.topologicalClosure]; rfl
    exact (hdense ▸ closure_minimal hsub (isClosed_eq hφ₁ hφ₂)) (Set.mem_univ g)
  rw [cfc_apply f A hA hf]; exact hhom ⟨_, hf.domRestrict⟩

end ContinuousFunctionalCalculus

section ComplexContinuousFunctionalCalculus

open scoped ContinuousFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma mapsTo_ofReal_spectrum (A : H →L[ℂ] H) :
    MapsTo Complex.ofReal (spectrum ℝ A) (spectrum ℂ A) := fun _ hr ↦
  (spectrum.algebraMap_mem_iff ℂ (a := A)).mpr hr

omit [CompleteSpace H] in
private lemma continuousOn_re_comp_ofReal (A : H →L[ℂ] H) {f : ℂ → ℂ}
    (hf : ContinuousOn f (spectrum ℂ A)) :
    ContinuousOn (fun x : ℝ ↦ (f x).re) (spectrum ℝ A) :=
  Complex.continuous_re.continuousOn.comp
    (hf.comp Complex.continuous_ofReal.continuousOn (mapsTo_ofReal_spectrum A))
    (mapsTo_univ _ _)

omit [CompleteSpace H] in
private lemma continuousOn_im_comp_ofReal (A : H →L[ℂ] H) {f : ℂ → ℂ}
    (hf : ContinuousOn f (spectrum ℂ A)) :
    ContinuousOn (fun x : ℝ ↦ (f x).im) (spectrum ℝ A) :=
  Complex.continuous_im.continuousOn.comp
    (hf.comp Complex.continuous_ofReal.continuousOn (mapsTo_ofReal_spectrum A))
    (mapsTo_univ _ _)

/-- Uniqueness of the complex continuous functional calculus
`C(spectrum ℂ A, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)`. -/
theorem spectral_cfcHom_complex_unique (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (φ : C(spectrum ℂ A, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (hφ : Continuous φ)
    (hid : φ ((ContinuousMap.id ℂ).restrict (spectrum ℂ A)) = A) :
    φ = cfcHom (R := ℂ) hA.isStarNormal := by
  have hX : φ (Polynomial.toContinuousMapOnAlgHom (spectrum ℂ A) Polynomial.X) =
      cfcHom (R := ℂ) hA.isStarNormal
        (Polynomial.toContinuousMapOnAlgHom (spectrum ℂ A) Polynomial.X) := by
    have hcomp : Polynomial.toContinuousMapOnAlgHom (spectrum ℂ A) Polynomial.X =
        (ContinuousMap.id ℂ).restrict (spectrum ℂ A) := by ext x; simp
    rw [hcomp, hid, cfcHom_id]
  exact ContinuousMap.starAlgHom_ext_map_X hφ (cfcHom_continuous hA.isStarNormal) hX

private lemma cfc_complex_split (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) {f : ℂ → ℂ}
    (hf : ContinuousOn f (spectrum ℂ A)) :
    cfc f A = cfc (fun x : ℝ ↦ (f x).re) A + Complex.I • cfc (fun x : ℝ ↦ (f x).im) A := by
  let f_re : ℝ → ℝ := fun x ↦ (f x).re
  let f_im : ℝ → ℝ := fun x ↦ (f x).im
  have hf_re : ContinuousOn f_re (spectrum ℝ A) := continuousOn_re_comp_ofReal A hf
  have hf_im : ContinuousOn f_im (spectrum ℝ A) := continuousOn_im_comp_ofReal A hf
  have hre_mem : MapsTo Complex.re (spectrum ℂ A) (spectrum ℝ A) := by
    intro z hz
    have hzeq : (z.re : ℂ) = z := (hA.mem_spectrum_eq_re hz).symm
    exact (spectrum.algebraMap_mem_iff ℂ (a := A)).mp
      (show (z.re : ℂ) ∈ spectrum ℂ A by rwa [hzeq])
  have hc1 : ContinuousOn (fun x : ℂ ↦ (f_re x.re : ℂ)) (spectrum ℂ A) :=
    Complex.continuous_ofReal.continuousOn.comp
      (hf_re.comp Complex.continuous_re.continuousOn hre_mem) (mapsTo_univ _ _)
  have hc2 : ContinuousOn (fun x : ℂ ↦ (f_im x.re : ℂ)) (spectrum ℂ A) :=
    Complex.continuous_ofReal.continuousOn.comp
      (hf_im.comp Complex.continuous_re.continuousOn hre_mem) (mapsTo_univ _ _)
  have hc3 : ContinuousOn (fun x : ℂ ↦ Complex.I • (f_im x.re : ℂ)) (spectrum ℂ A) :=
    (continuousOn_const (c := Complex.I)).smul hc2
  rw [cfc_real_eq_complex (a := A) f_re hA, cfc_real_eq_complex (a := A) f_im hA,
    ← cfc_smul Complex.I (fun x : ℂ ↦ (f_im x.re : ℂ)) A hc2,
    ← cfc_add (a := A) (fun x : ℂ ↦ (f_re x.re : ℂ))
      (fun x : ℂ ↦ Complex.I • (f_im x.re : ℂ)) hc1 hc3]
  refine cfc_congr fun z hz ↦ ?_
  have hzre : (z.re : ℂ) = z := (hA.mem_spectrum_eq_re hz).symm
  apply Complex.ext <;> simp [f_re, f_im, hzre]

/-- Spectral integral representation for complex `cfc f A`. -/
theorem inner_cfc_complex_eq_integral_spectralDiagMeasure (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    {f : ℂ → ℂ} (hf : ContinuousOn f (spectrum ℂ A)) (ψ : H) :
    ⟪ψ, cfc f A ψ⟫_ℂ = ∫ x : ℝ, f (x : ℂ) ∂(spectralDiagMeasure A hA ψ) := by
  let f_re : ℝ → ℝ := fun x ↦ (f x).re
  let f_im : ℝ → ℝ := fun x ↦ (f x).im
  have hf_re : ContinuousOn f_re (spectrum ℝ A) := continuousOn_re_comp_ofReal A hf
  have hf_im : ContinuousOn f_im (spectrum ℝ A) := continuousOn_im_comp_ofReal A hf
  have hre_self :
      ⟪ψ, cfc f_re A ψ⟫_ℂ = ((∫ x : ℝ, f_re x ∂(spectralDiagMeasure A hA ψ) : ℝ) : ℂ) := by
    rw [← re_inner_cfc_eq_integral_spectralDiagMeasure A hA hf_re ψ]
    exact (RCLike.conj_eq_iff_re.mp
      ((inner_conj_symm _ _).trans ((IsSelfAdjoint.cfc (f := f_re) (a := A)).isSymmetric ψ ψ))).symm
  have him_self :
      ⟪ψ, cfc f_im A ψ⟫_ℂ = ((∫ x : ℝ, f_im x ∂(spectralDiagMeasure A hA ψ) : ℝ) : ℂ) := by
    rw [← re_inner_cfc_eq_integral_spectralDiagMeasure A hA hf_im ψ]
    exact (RCLike.conj_eq_iff_re.mp
      ((inner_conj_symm _ _).trans ((IsSelfAdjoint.cfc (f := f_im) (a := A)).isSymmetric ψ ψ))).symm
  rw [cfc_complex_split A hA hf, add_apply, smul_apply, inner_add_right, inner_smul_right,
    hre_self, him_self]
  have hint_re : Integrable f_re (spectralDiagMeasure A hA ψ) := by
    have hion := hf_re.integrableOn_compact
      (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) A)
      (μ := spectralDiagMeasure A hA ψ)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (spectralDiagMeasure_spectrum_compl' A hA ψ))] at hion
  have hint_im : Integrable f_im (spectralDiagMeasure A hA ψ) := by
    have hion := hf_im.integrableOn_compact
      (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) A)
      (μ := spectralDiagMeasure A hA ψ)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (spectralDiagMeasure_spectrum_compl' A hA ψ))] at hion
  have h_eq : (fun x : ℝ ↦ f (x : ℂ)) =
      fun x : ℝ ↦ (f_re x : ℂ) + (f_im x : ℂ) * Complex.I := by
    ext x; exact (Complex.re_add_im (f (x : ℂ))).symm
  have h1 : Integrable (fun x : ℝ ↦ (f_re x : ℂ)) (spectralDiagMeasure A hA ψ) :=
    Complex.ofRealCLM.integrable_comp hint_re
  have h2 : Integrable (fun x : ℝ ↦ (f_im x : ℂ) * Complex.I) (spectralDiagMeasure A hA ψ) :=
    (Complex.ofRealCLM.integrable_comp hint_im).mul_const Complex.I
  have hi1 : ∫ x : ℝ, (f_re x : ℂ) ∂(spectralDiagMeasure A hA ψ) =
      ((∫ x : ℝ, f_re x ∂(spectralDiagMeasure A hA ψ) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_re
  have hi2 : ∫ x : ℝ, (f_im x : ℂ) ∂(spectralDiagMeasure A hA ψ) =
      ((∫ x : ℝ, f_im x ∂(spectralDiagMeasure A hA ψ) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_im
  rw [h_eq, integral_add h1 h2, integral_mul_const, hi1, hi2]
  ring

/-- Action of the complex continuous functional calculus `cfc f A` on an eigenvector of `A` with
real eigenvalue. -/
theorem spectral_cfc_complex_eigenvalue (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) {f : ℂ → ℂ}
    (hf : ContinuousOn f (spectrum ℂ A)) {ψ : H} {r : ℝ} (hψ : A ψ = (r : ℂ) • ψ) :
    cfc f A ψ = f (r : ℂ) • ψ := by
  let f_re : ℝ → ℝ := fun x ↦ (f x).re
  let f_im : ℝ → ℝ := fun x ↦ (f x).im
  have hf_re : ContinuousOn f_re (spectrum ℝ A) := continuousOn_re_comp_ofReal A hf
  have hf_im : ContinuousOn f_im (spectrum ℝ A) := continuousOn_im_comp_ofReal A hf
  rw [cfc_complex_split A hA hf, add_apply, smul_apply,
    spectral_cfc_eigenvalue A hA hf_re hψ, spectral_cfc_eigenvalue A hA hf_im hψ,
    smul_smul, ← add_smul]
  congr 1; simp [f_re, f_im, mul_comm Complex.I]

end ComplexContinuousFunctionalCalculus

end ContinuousLinearMap
