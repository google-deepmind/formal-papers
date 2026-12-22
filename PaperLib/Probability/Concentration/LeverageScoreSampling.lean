module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.LiebConcavity
public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Topology.Instances.Matrix

/-!
# Matrix Chernoff Inequalities and Leverage-Score Subspace Embeddings

For Hermitian PSD matrices over `RCLike 𝕜` ($\mathbb{R}$ or $\mathbb{C}$), this module proves
Matrix Chernoff MGF/Lieb bounds, eigenvalue tails (`θ ≥ 0` tilt, Bennett-rate, power, `δ ^ 2 / 3`,
`δ ^ 2 / 2`), leverage-score sketching (`leverageScore`, `leverageScorePMF`, `rowSubsampleSketch`),
polar orthonormalization, `(1 ± ε)` subspace embeddings, Ritz residuals, and `Fin 2` witnesses.

## Main declarations
- `Matrix.exp_smul_le_one_add_of_posSemidef_le`, `Matrix.integral_exp_mem_Icc_of_norm_le`,
  `Matrix.posDef_integral_exp_of_norm_le`, `Matrix.integral_re_trace_exp_add_le_cfc_log`,
  `Matrix.integral_re_trace_exp_add_sum_le`, `Matrix.cfc_log_integral_exp_smul_le_of_posSemidef_le`,
  `Matrix.integral_re_trace_exp_smul_sum_le_of_posSemidef_le`, `Matrix.isHermitian_sum_of_nonneg`,
  `Real.exp_neg_mul_bennettRate_eq_rpow`, `Real.exp_neg_mul_bennettRate_neg_eq_rpow`
- `Matrix.probReal_maxEigenvalue_sum_ge_le_exp_of_nonneg`,
  `Matrix.probReal_maxEigenvalue_sum_ge_le_exp_bennettRate`,
  `Matrix.probReal_maxEigenvalue_sum_ge_le_rpow`,
  `Matrix.probReal_maxEigenvalue_sum_ge_le_exp_div_three`,
  `Matrix.probReal_minEigenvalue_sum_le_exp_of_nonneg`,
  `Matrix.probReal_minEigenvalue_sum_le_exp_bennettRate`,
  `Matrix.probReal_minEigenvalue_sum_le_rpow`, `Matrix.probReal_minEigenvalue_sum_le_exp_div_two`,
  `Matrix.probReal_minEigenvalue_sum_le_exp_div_three`
- `Matrix.leverageScore`, `Matrix.sum_leverageScore_eq_re_trace`,
  `Matrix.sum_leverageScore_eq_card`, `Matrix.leverageScore_le_one`, `Matrix.leverageScorePMF`,
  `Matrix.leverageScoreProductMeasure`, `Matrix.rowSubsampleSketch`,
  `Matrix.conjTranspose_rowSubsampleSketch_mul_self`, `Matrix.leverageScore_rankOne_le_card_div`,
  `Matrix.sum_integral_leverageScore_rankOne_eq_one`,
  `Matrix.exists_orthonormal_range_eq_of_injective`,
  `Matrix.probReal_leverageScore_subspaceEmbedding_orthonormal`,
  `Matrix.probReal_leverageScore_subspaceEmbedding`,
  `Matrix.probReal_leverageScore_subspaceEmbedding_of_ge_log`,
  `Matrix.subspaceEmbedding_residual_norm_sq_bounds`, `Matrix.leverageScore_witness_fin_two`,
  `Matrix.leverageScore_subspaceEmbedding_witness_fin_two`,
  `Matrix.probReal_leverageScore_exists_kernel_witness_fin_two`

## References

* Francesco Hrobat, Yuji Nakatsukasa, *Solving a sequence of eigenvalue problems using snapshot
  and row subsampling*, arXiv:2610.19326 (2026) (source licensed under CC BY 4.0).
-/
public section
noncomputable section
open MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal
namespace Matrix
/-! ### 1. Matrix Chernoff MGF Bound and Iterated Lieb Concavity over `RCLike` -/
section SpectralHelpers
private lemma isHermitian_finsetSum {𝕜 d ι : Type*} [RCLike 𝕜] {s : Finset ι}
    {f : ι → Matrix d d 𝕜} (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian :=
  Finset.sum_induction f IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂) isHermitian_zero hf

private lemma posSemidef_finsetSum {𝕜 d ι : Type*} [RCLike 𝕜] {s : Finset ι}
    {f : ι → Matrix d d 𝕜} (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef :=
  Finset.sum_induction f PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero hf

private lemma isHermitian_smul_real {𝕜 d : Type*} [RCLike 𝕜] {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

private lemma convex_Icc_matrix {𝕜 d : Type*} [RCLike 𝕜] (A B : Matrix d d 𝕜) :
    Convex ℝ (Set.Icc A B) := fun X hX Y hY a c ha hc hac ↦
  ⟨Matrix.le_iff.mpr ((show a • (X - A) + c • (Y - A) = a • X + c • Y - A by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac, one_smul]) ▸
      ((Matrix.le_iff.mp hX.1).smul ha).add ((Matrix.le_iff.mp hY.1).smul hc)),
   Matrix.le_iff.mpr ((show a • (B - X) + c • (B - Y) = B - (a • X + c • Y) by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac, one_smul]) ▸
      ((Matrix.le_iff.mp hX.2).smul ha).add ((Matrix.le_iff.mp hY.2).smul hc))⟩

private lemma continuous_re_trace_local {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] :
    Continuous (fun M : Matrix d d 𝕜 ↦ RCLike.re M.trace) :=
  RCLike.continuous_re.comp (show Continuous fun M : Matrix d d 𝕜 ↦ ∑ i : d, M i i by fun_prop)
variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
private lemma abs_mem_spectrum_le_norm_local {X : Matrix d d 𝕜} (hX : X.IsHermitian) {x : ℝ}
    (hx : x ∈ spectrum ℝ X) : |x| ≤ ‖X‖ := by
  rw [hX.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  rw [hX.l2_opNorm_eq_norm_eigenvalues]; exact norm_le_pi_norm hX.eigenvalues i

private lemma continuous_exp_local : Continuous (exp : Matrix d d 𝕜 → Matrix d d 𝕜) := by
  let +nondep : NormedAlgebra ℚ (Matrix d d 𝕜) := .restrictScalars ℚ ℝ (Matrix d d 𝕜)
  exact NormedSpace.exp_continuous

private lemma norm_exp_le_of_isHermitian_local {A : Matrix d d 𝕜} (hA : A.IsHermitian) {r : ℝ}
    (hAr : ‖A‖ ≤ r) : ‖exp A‖ ≤ Real.exp r := by
  rw [← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  exact Real.exp_le_exp.mpr
    ((le_abs_self x).trans ((abs_mem_spectrum_le_norm_local hA hx).trans hAr))

private lemma exp_mem_Icc_of_norm_le_local {A : Matrix d d 𝕜} (hA : A.IsHermitian) {b : ℝ}
    (hAb : ‖A‖ ≤ b) : exp A ∈ Set.Icc (Real.exp (-b) • (1 : Matrix d d 𝕜)) (Real.exp b • 1) := by
  have hf := A.finite_real_spectrum; rw [← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint]
  have hc (c : ℝ) : c • (1 : Matrix d d 𝕜) = cfc (fun _ : ℝ ↦ c) A := by
    rw [cfc_const c A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  exact ⟨hc _ ▸ cfc_mono (fun x hx ↦ Real.exp_le_exp.mpr
      (abs_le.mp ((abs_mem_spectrum_le_norm_local hA hx).trans hAb)).1)
      (hf.continuousOn _) (hf.continuousOn _),
    hc _ ▸ cfc_mono (fun x hx ↦ Real.exp_le_exp.mpr
      (abs_le.mp ((abs_mem_spectrum_le_norm_local hA hx).trans hAb)).2)
      (hf.continuousOn _) (hf.continuousOn _)⟩

private lemma IsHermitian.eigenvalues_le_of_le_smul_one_local {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) {t : ℝ} (hle : A ≤ t • (1 : Matrix d d 𝕜)) (i : d) :
    hA.eigenvalues i ≤ t := by
  have hi := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (hA.eigenvectorBasis i)
  rw [EuclideanSpace.inner_eq_star_dotProduct, hA.eigenvectorBasis.norm_eq_one i,
    dotProduct_comm] at hi
  have h1 : RCLike.re (star (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp) = 1 := by
    simpa only [one_pow, RCLike.ofReal_one, RCLike.one_re] using congrArg RCLike.re hi
  simpa only [sub_mulVec, smul_mulVec, one_mulVec, hA.mulVec_eigenvectorBasis i, dotProduct_sub,
    dotProduct_smul, map_sub, RCLike.smul_re, h1, mul_one, sub_nonneg] using
    (Matrix.le_iff.mp hle).re_dotProduct_nonneg (hA.eigenvectorBasis i).ofLp

private lemma norm_le_of_posSemidef_le {X : Matrix d d 𝕜} (hX0 : 0 ≤ X) {R : ℝ} (hR : 0 ≤ R)
    (hXR : X ≤ R • (1 : Matrix d d 𝕜)) : ‖X‖ ≤ R := by
  have hpsd : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hX0
  rw [hpsd.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun i ↦
    (Real.norm_of_nonneg (hpsd.eigenvalues_nonneg i)).trans_le
      (hpsd.isHermitian.eigenvalues_le_of_le_smul_one_local hXR i)

/-- **Matrix Chernoff scalar-to-operator MGF lemma** for `0 ≤ X ≤ R • 1` (`0 < R`). -/
theorem exp_smul_le_one_add_of_posSemidef_le {X : Matrix d d 𝕜} (hX0 : 0 ≤ X) {R : ℝ} (hR : 0 < R)
    (hXR : X ≤ R • (1 : Matrix d d 𝕜)) (θ : ℝ) :
    exp (θ • X) ≤ 1 + ((Real.exp (θ * R) - 1) / R) • X := by
  have hpsd : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hX0
  have hH := hpsd.isHermitian; set c : ℝ := (Real.exp (θ * R) - 1) / R
  have hf := X.finite_real_spectrum
  rw [← CFC.real_exp_eq_normedSpace_exp (isHermitian_smul_real hH θ).isSelfAdjoint,
    ← cfc_comp_smul θ Real.exp X Real.continuous_exp.continuousOn hH.isSelfAdjoint,
    show (1 : Matrix d d 𝕜) + c • X = cfc (fun x : ℝ ↦ 1 + c * x) X by
      rw [cfc_add X (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ c * x) (hf.continuousOn _)
        (hf.continuousOn _), cfc_const (1 : ℝ) X, map_one, cfc_const_mul c _ X (hf.continuousOn _),
        cfc_id' ℝ X hH.isSelfAdjoint]]
  refine cfc_mono (fun x hx ↦ ?_) (hf.continuousOn _) (hf.continuousOn _)
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  have hch := exp_mul_le_one_add_mul_exp_sub_one ⟨div_nonneg (hpsd.eigenvalues_nonneg i) hR.le,
    (div_le_one hR).mpr (hH.eigenvalues_le_of_le_smul_one_local hXR i)⟩ (θ * R)
  rwa [show (θ * R) * (hH.eigenvalues i / R) = θ * hH.eigenvalues i by field_simp [hR.ne'],
    show (hH.eigenvalues i / R) * (Real.exp (θ * R) - 1) = c * hH.eigenvalues i by
      simp only [c]; ring] at hch
end SpectralHelpers

section ComplexLieb
private lemma aemeasurable_finsetSum_local {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Finite d]
    [MeasurableSpace Ω] {μ : Measure Ω} {Z : ι → Ω → Matrix d d 𝕜}
    (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [Finset.sum_insert ha]; exact (hZm a).add ih

private lemma isHermitian_integral_local {𝕜 d Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Matrix d d 𝕜} (hf_int : Integrable f μ)
    (hf_h : ∀ᵐ ω ∂μ, (f ω).IsHermitian) : (∫ ω, f ω ∂μ).IsHermitian := by
  let T : Matrix d d 𝕜 →L[ℝ] Matrix d d 𝕜 :=
    { toFun := conjTranspose, map_add' := conjTranspose_add
      map_smul' := fun c M ↦ by simp [conjTranspose_smul]
      cont := continuous_matrix fun i j ↦ continuous_star.comp (continuous_id.matrix_elem j i) }
  change T (∫ ω, f ω ∂μ) = ∫ ω, f ω ∂μ; exact (T.integral_comp_comm hf_int).symm.trans
    (integral_congr_ae hf_h)

private lemma integral_mono_loewner_ae_local {𝕜 d Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → Matrix d d 𝕜} (hf : Integrable f μ)
    (hg : Integrable g μ) (hfg : ∀ᵐ ω ∂μ, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hg hf]
  have hpsd : ∀ᵐ ω ∂μ, (g ω - f ω).PosSemidef := hfg.mono fun _ ↦ Matrix.le_iff.mp
  have hH : (∫ ω, (g ω - f ω) ∂μ).IsHermitian :=
    isHermitian_integral_local (hg.sub hf) (hpsd.mono fun _ h ↦ h.1)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self v⟩
  let L : Matrix d d 𝕜 →L[ℝ] ℝ :=
    { toFun := fun M ↦ RCLike.re (star v ⬝ᵥ M *ᵥ v)
      map_add' := fun _ _ ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [smul_mulVec, dotProduct_smul, RCLike.smul_re]
      cont := by fun_prop }
  change 0 ≤ L (∫ ω, (g - f) ω ∂μ); rw [(L.integral_comp_comm (hg.sub hf)).symm]
  exact integral_nonneg_of_ae (hpsd.mono fun _ h ↦ h.re_dotProduct_nonneg v)

private lemma norm_sum_le_ae_local {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {Z : ι → Ω → Matrix d d 𝕜} {b : ℝ} (s : Finset ι)
    (hZb : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) : ∀ᵐ ω ∂μ, ‖∑ i ∈ s, Z i ω‖ ≤ (s.card : ℝ) * b :=
  ((ae_ball_iff s.countable_toSet).mpr hZb).mono fun ω hω ↦
    (norm_sum_le s fun i ↦ Z i ω).trans ((Finset.sum_le_sum fun i hi ↦ hω i hi).trans (by simp))
variable {𝕜 d Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private lemma integrable_exp_local {Z : Ω → Matrix d d 𝕜} (hZm : AEMeasurable Z μ)
    (hZh : ∀ᵐ ω ∂μ, (Z ω).IsHermitian) {b : ℝ} (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ b) :
    Integrable (fun ω ↦ exp (Z ω)) μ :=
  Integrable.of_bound
    ((continuous_exp_local (𝕜 := 𝕜) (d := d)).measurable.comp_aemeasurable hZm).aestronglyMeasurable
    (Real.exp b) (hZh.and hZb |>.mono fun _ ⟨hh, hb⟩ ↦ norm_exp_le_of_isHermitian_local hh hb)

private lemma integrable_re_trace_exp_add_local {H : Matrix d d 𝕜} (hH : H.IsHermitian)
    {Y : Ω → Matrix d d 𝕜} (hYm : AEMeasurable Y μ) (hYh : ∀ᵐ ω ∂μ, (Y ω).IsHermitian) {r : ℝ}
    (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ r) : Integrable (fun ω ↦ RCLike.re (exp (H + Y ω)).trace) μ := by
  have hc : Continuous fun M : Matrix d d 𝕜 ↦ RCLike.re (exp (H + M)).trace :=
    (continuous_re_trace_local (𝕜 := 𝕜) (d := d)).comp
      ((continuous_exp_local (𝕜 := 𝕜) (d := d)).comp (continuous_const.add continuous_id))
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hYm).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (‖H‖ + r)) (hYh.and hYb |>.mono fun ω ⟨hh, hb⟩ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (RCLike.abs_re_le_norm _).trans ((norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_exp_le_of_isHermitian_local (hH.add hh)
      ((norm_add_le H (Y ω)).trans (add_le_add_right hb ‖H‖))) (Nat.cast_nonneg _)))

/-- `∫ ω, exp (Z ω) ∂μ` lies in `[exp (-b) • 1, exp b • 1]` for bounded Hermitian `Z`. -/
theorem integral_exp_mem_Icc_of_norm_le {Z : Ω → Matrix d d 𝕜} (hZm : AEMeasurable Z μ)
    (hZh : ∀ᵐ ω ∂μ, (Z ω).IsHermitian) {b : ℝ} (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ b) :
    (∫ ω, exp (Z ω) ∂μ) ∈ Set.Icc (Real.exp (-b) • (1 : Matrix d d 𝕜)) (Real.exp b • 1) :=
  (convex_Icc_matrix _ _).integral_mem isClosed_Icc
    (hZh.and hZb |>.mono fun _ ⟨hh, hb⟩ ↦ exp_mem_Icc_of_norm_le_local hh hb)
    (integrable_exp_local hZm hZh hZb)

/-- `∫ ω, exp (Z ω) ∂μ` is `PosDef` for bounded Hermitian `Z`. -/
theorem posDef_integral_exp_of_norm_le {Z : Ω → Matrix d d 𝕜} (hZm : AEMeasurable Z μ)
    (hZh : ∀ᵐ ω ∂μ, (Z ω).IsHermitian) {b : ℝ} (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ b) :
    (∫ ω, exp (Z ω) ∂μ).PosDef := by
  simpa only [add_sub_cancel] using (PosDef.one.smul (Real.exp_pos (-b))).add_posSemidef
    (Matrix.le_iff.mp (integral_exp_mem_Icc_of_norm_le hZm hZh hZb).1)

/-- **Probabilistic Lieb concavity inequality (Jensen form)** over any `RCLike` field `𝕜`. -/
theorem integral_re_trace_exp_add_le_cfc_log {H : Matrix d d 𝕜} (hH : H.IsHermitian)
    {Z : Ω → Matrix d d 𝕜} (hZm : AEMeasurable Z μ) (hZh : ∀ᵐ ω ∂μ, (Z ω).IsHermitian) {b : ℝ}
    (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ b) : ∫ ω, RCLike.re (exp (H + Z ω)).trace ∂μ ≤
      RCLike.re (exp (H + cfc Real.log (∫ ω, exp (Z ω) ∂μ))).trace := by
  set S : Set (Matrix d d 𝕜) := Set.Icc (Real.exp (-b) • 1) (Real.exp b • 1)
  have hS : S ⊆ {X : Matrix d d 𝕜 | X.PosDef} := fun X hX ↦ by
    change X.PosDef; simpa only [add_sub_cancel] using
      (PosDef.one.smul (Real.exp_pos (-b))).add_posSemidef (Matrix.le_iff.mp hX.1)
  set g : Matrix d d 𝕜 → ℝ := fun X ↦ RCLike.re (exp (H + cfc Real.log X)).trace
  have hgf : (fun ω ↦ RCLike.re (exp (H + Z ω)).trace) =ᵐ[μ] (g ∘ fun ω ↦ exp (Z ω)) :=
    hZh.mono fun _ hh ↦ by simp only [g, Function.comp_apply, hh.cfc_log_exp]
  have hgc : ContinuousOn g S := (continuous_re_trace_local (𝕜 := 𝕜) (d := d)).comp_continuousOn
    ((continuous_exp_local (𝕜 := 𝕜) (d := d)).comp_continuousOn (continuousOn_const.add
      ((contDiffOn_cfc_log (n := d) (𝕜 := 𝕜) (k := 0)).continuousOn.mono hS)))
  rw [integral_congr_ae hgf]
  exact ((concaveOn_re_trace_exp_add_cfc_log hH).subset hS
    (convex_Icc_matrix _ _)).le_map_integral hgc isClosed_Icc
    (hZh.and hZb |>.mono fun _ ⟨hh, hb⟩ ↦ exp_mem_Icc_of_norm_le_local hh hb)
    (integrable_exp_local hZm hZh hZb)
    ((integrable_re_trace_exp_add_local hH hZm hZh hZb).congr hgf)

/-- **Iterated Lieb concavity inequality (master MGF bound over `RCLike`)**. -/
theorem integral_re_trace_exp_add_sum_le {ι : Type*} {Z : ι → Ω → Matrix d d 𝕜}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ}
    (hZ_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian) (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {H : Matrix d d 𝕜} (hH : H.IsHermitian) :
    ∫ ω, RCLike.re (exp (H + ∑ i ∈ s, Z i ω)).trace ∂μ ≤
      RCLike.re (exp (H + ∑ i ∈ s, cfc Real.log (∫ ω, exp (Z i ω) ∂μ))).trace := by
  classical
  induction s using Finset.induction generalizing H with
  | empty => simp
  | @insert a s' ha ih =>
    have hZa_h := hZ_herm a (Finset.mem_insert_self a s')
    have hZa_b := hZ_bdd a (Finset.mem_insert_self a s')
    have hZh' i hi := hZ_herm i (Finset.mem_insert_of_mem hi)
    have hZb' i hi := hZ_bdd i (Finset.mem_insert_of_mem hi)
    set Y : Ω → Matrix d d 𝕜 := fun ω ↦ ∑ i ∈ s', Z i ω
    have hYm := aemeasurable_finsetSum_local hZ_meas s'
    have hYh : ∀ᵐ ω ∂μ, (Y ω).IsHermitian :=
      ((ae_ball_iff s'.countable_toSet).mpr hZh').mono fun _ ↦ isHermitian_finsetSum
    have hYb := norm_sum_le_ae_local s' hZb'
    have hpm := (show IndepFun Y (Z a) μ by
      simpa only [show (∑ j ∈ s', Z j) = Y from funext fun ω ↦ Finset.sum_apply ω s' Z] using
        hZ_ind.indepFun_finsetSum_of_notMem₀ hZ_meas ha).map_prod_eq_prod_map_map hYm (hZ_meas a)
    set F : Matrix d d 𝕜 × Matrix d d 𝕜 → ℝ := fun p ↦ RCLike.re (exp (H + p.2 + p.1)).trace
    have hFc : Continuous F := (continuous_re_trace_local (𝕜 := 𝕜) (d := d)).comp
      ((continuous_exp_local (𝕜 := 𝕜) (d := d)).comp
        ((continuous_const.add continuous_snd).add continuous_fst))
    have hFp : Integrable F ((μ.map Y).prod (μ.map (Z a))) := by
      rw [← hpm, integrable_map_measure hFc.aestronglyMeasurable (hYm.prodMk (hZ_meas a))]
      change Integrable (fun ω ↦ F (Y ω, Z a ω)) μ
      simp_rw [show ∀ ω, F (Y ω, Z a ω) = RCLike.re (exp (H + (Z a ω + Y ω))).trace from
        fun _ ↦ by dsimp only [F]; rw [add_assoc]]
      exact integrable_re_trace_exp_add_local hH ((hZ_meas a).add hYm)
        (hZa_h.and hYh |>.mono fun _ ⟨h1, h2⟩ ↦ h1.add h2) (r := b + (s'.card : ℝ) * b)
        (hZa_b.and hYb |>.mono fun ω ⟨h1, h2⟩ ↦ by linarith [norm_add_le (Z a ω) (Y ω)])
    have hinner (y : Matrix d d 𝕜) :
        ∫ z, F (y, z) ∂(μ.map (Z a)) = ∫ ω₂, RCLike.re (exp ((H + y) + Z a ω₂)).trace ∂μ := by
      have hc : Continuous fun z ↦ F (y, z) := hFc.comp (continuous_const.prodMk continuous_id)
      rw [integral_map (hZ_meas a) hc.aestronglyMeasurable]
      congr 1; ext ω₂; simp only [F, add_assoc, add_comm (Z a ω₂) y]
    set La : Matrix d d 𝕜 := cfc Real.log (∫ ω, exp (Z a ω) ∂μ)
    have hLa : La.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
    have hlhs : Integrable (fun ω₁ ↦ ∫ ω₂, RCLike.re (exp ((H + Y ω₁) + Z a ω₂)).trace ∂μ) μ := by
      have hy := hFp.integral_prod_left
      rw [integrable_map_measure hy.aestronglyMeasurable hYm] at hy
      exact hy.congr (Filter.Eventually.of_forall fun ω₁ ↦ hinner (Y ω₁))
    have heq : ∫ ω, RCLike.re (exp (H + ∑ i ∈ insert a s', Z i ω)).trace ∂μ =
        ∫ ω₁, (∫ ω₂, RCLike.re (exp ((H + Y ω₁) + Z a ω₂)).trace ∂μ) ∂μ := by
      rw [show (fun ω ↦ RCLike.re (exp (H + ∑ i ∈ insert a s', Z i ω)).trace) =
          fun ω ↦ F (Y ω, Z a ω) by ext ω; simp only [F, Y, Finset.sum_insert ha, add_assoc],
        ← integral_map (hYm.prodMk (hZ_meas a)) hFc.aestronglyMeasurable, hpm,
        integral_prod F hFp, integral_map hYm hFp.integral_prod_left.aestronglyMeasurable]
      congr 1; ext ω₁; exact hinner (Y ω₁)
    rw [heq, Finset.sum_insert ha, ← add_assoc]
    refine (integral_mono_ae hlhs
      (integrable_re_trace_exp_add_local (hH.add hLa) hYm hYh hYb) ?_).trans
      (ih hZh' hZb' (hH.add hLa))
    filter_upwards [hYh] with ω₁ hY₁
    have hstep := integral_re_trace_exp_add_le_cfc_log (hH.add hY₁) (hZ_meas a) hZa_h hZa_b
    simpa only [La, Y, add_assoc, add_comm (∑ i ∈ s', Z i ω₁) La] using hstep
end ComplexLieb
/-! ### 2. Matrix Chernoff Upper and Lower Eigenvalue Tails -/
section MatrixChernoff
/-- Every finite sum of Loewner-nonnegative matrices is Hermitian. -/
theorem isHermitian_sum_of_nonneg {𝕜 d ι Ω : Type*} [RCLike 𝕜] {X : ι → Ω → Matrix d d 𝕜}
    {s : Finset ι} (hX_nonneg : ∀ k ∈ s, ∀ ω, 0 ≤ X k ω) (ω : Ω) : (∑ k ∈ s, X k ω).IsHermitian :=
  isHermitian_finsetSum fun k hk ↦ (Matrix.nonneg_iff_posSemidef.mp (hX_nonneg k hk ω)).isHermitian

/-- Equivalence between Bennett-rate exponent and upper-tail power form for `0 ≤ δ`. -/
theorem _root_.Real.exp_neg_mul_bennettRate_eq_rpow (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.exp (-a * bennettRate δ) = (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ a := by
  have h1d : 0 < 1 + δ := by linarith
  rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos δ) (Real.rpow_pos_of_pos h1d _)),
    Real.log_div (Real.exp_pos δ).ne' (Real.rpow_pos_of_pos h1d _).ne', Real.log_exp,
    Real.log_rpow h1d, bennettRate_def]; congr 1; ring

/-- Equivalence between Bennett-rate exponent and lower-tail power form for `δ < 1`. -/
theorem _root_.Real.exp_neg_mul_bennettRate_neg_eq_rpow (a : ℝ) {δ : ℝ} (hδ : δ < 1) :
    Real.exp (-a * bennettRate (-δ)) = (Real.exp (-δ) / (1 - δ) ^ (1 - δ)) ^ a := by
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ
  rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos (-δ)) (Real.rpow_pos_of_pos h1d _)),
    Real.log_div (Real.exp_pos (-δ)).ne' (Real.rpow_pos_of_pos h1d _).ne', Real.log_exp,
    Real.log_rpow h1d, bennettRate_def, show 1 + -δ = 1 - δ from (sub_eq_add_neg 1 δ).symm]
  congr 1; ring
variable {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- **Matrix Chernoff single-summand cumulant bound** for `0 ≤ Z ≤ R • 1` a.e. (`0 < R`). -/
theorem cfc_log_integral_exp_smul_le_of_posSemidef_le {Z : Ω → Matrix d d 𝕜}
    (hZ_meas : AEMeasurable Z μ) {R : ℝ} (hR : 0 < R) (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω)
    (hZ_le : ∀ᵐ ω ∂μ, Z ω ≤ R • (1 : Matrix d d 𝕜)) (θ : ℝ) :
    cfc Real.log (∫ ω, exp (θ • Z ω) ∂μ) ≤ ((Real.exp (θ * R) - 1) / R) • ∫ ω, Z ω ∂μ := by
  set c : ℝ := (Real.exp (θ * R) - 1) / R; have hWm := hZ_meas.const_smul θ
  have hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ R :=
    hZ_nonneg.and hZ_le |>.mono fun _ ⟨h0, hle⟩ ↦ norm_le_of_posSemidef_le h0 hR.le hle
  have hWh : ∀ᵐ ω ∂μ, (θ • Z ω).IsHermitian :=
    hZ_nonneg.mono fun _ h0 ↦ isHermitian_smul_real (Matrix.nonneg_iff_posSemidef.mp h0).1 θ
  have hWb : ∀ᵐ ω ∂μ, ‖θ • Z ω‖ ≤ |θ| * R := hZb.mono fun ω hb ↦ (norm_smul_le θ (Z ω)).trans
    (by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg θ))
  have hZi : Integrable Z μ := Integrable.of_bound hZ_meas.aestronglyMeasurable R hZb
  have hcZi : Integrable (fun ω ↦ c • Z ω) μ := hZi.smul c
  have hint : ∫ ω, exp (θ • Z ω) ∂μ ≤ 1 + c • ∫ ω, Z ω ∂μ :=
    (integral_mono_loewner_ae_local (f := fun ω ↦ exp (θ • Z ω)) (g := fun ω ↦ 1 + c • Z ω)
      (integrable_exp_local hWm hWh hWb) ((integrable_const _).add hcZi)
      (hZ_nonneg.and hZ_le |>.mono fun _ ⟨h0, hle⟩ ↦
        exp_smul_le_one_add_of_posSemidef_le h0 hR hle θ)).trans_eq (by
      rw [integral_add (integrable_const (1 : Matrix d d 𝕜)) hcZi, integral_const,
        probReal_univ, one_smul, integral_smul])
  have hcZh : (c • ∫ ω, Z ω ∂μ).IsHermitian := isHermitian_smul_real
    (isHermitian_integral_local hZi (hZ_nonneg.mono fun _ h0 ↦
      (Matrix.nonneg_iff_posSemidef.mp h0).isHermitian)) c
  exact (cfc_log_le_cfc_log_of_le (posDef_integral_exp_of_norm_le hWm hWh hWb)
    (hint.trans (one_add_le_exp_of_isHermitian hcZh))).trans_eq hcZh.cfc_log_exp

/-- **Matrix Chernoff master MGF bound** for independent random PSD matrices `0 ≤ X k ≤ R • 1`. -/
theorem integral_re_trace_exp_smul_sum_le_of_posSemidef_le {X : ι → Ω → Matrix d d 𝕜}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ k, AEMeasurable (X k) μ) {s : Finset ι} {R : ℝ}
    (hR : 0 < R) (hX_nonneg : ∀ k ∈ s, ∀ᵐ ω ∂μ, 0 ≤ X k ω)
    (hX_le : ∀ k ∈ s, ∀ᵐ ω ∂μ, X k ω ≤ R • (1 : Matrix d d 𝕜)) (θ : ℝ) :
    ∫ ω, RCLike.re (exp (θ • ∑ k ∈ s, X k ω)).trace ∂μ ≤
      RCLike.re (exp (((Real.exp (θ * R) - 1) / R) • ∑ k ∈ s, ∫ ω, X k ω ∂μ)).trace := by
  set W : ι → Ω → Matrix d d 𝕜 := fun k ω ↦ θ • X k ω
  have hWh k (hk : k ∈ s) : ∀ᵐ ω ∂μ, (W k ω).IsHermitian := (hX_nonneg k hk).mono fun _ h0 ↦
    isHermitian_smul_real (Matrix.nonneg_iff_posSemidef.mp h0).isHermitian θ
  have hWb k (hk : k ∈ s) : ∀ᵐ ω ∂μ, ‖W k ω‖ ≤ |θ| * R :=
    (hX_nonneg k hk).and (hX_le k hk) |>.mono fun ω ⟨h0, hle⟩ ↦ (norm_smul_le θ (X k ω)).trans
      (by rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_le_of_posSemidef_le h0 hR.le hle) (abs_nonneg θ))
  have hm := integral_re_trace_exp_add_sum_le (Z := W)
    (show iIndepFun W μ from hX_ind.comp (fun _ M ↦ θ • M) (fun _ ↦ measurable_const_smul θ))
    (fun k ↦ (hX_meas k).const_smul θ) hWh hWb isHermitian_zero
  simp only [zero_add] at hm
  have hsum_le : ∑ k ∈ s, cfc Real.log (∫ ω, exp (W k ω) ∂μ) ≤
      ((Real.exp (θ * R) - 1) / R) • ∑ k ∈ s, ∫ ω, X k ω ∂μ :=
    (Finset.sum_le_sum fun k hk ↦ cfc_log_integral_exp_smul_le_of_posSemidef_le (hX_meas k) hR
      (hX_nonneg k hk) (hX_le k hk) θ).trans_eq Finset.smul_sum.symm
  have hsum_h : (∑ k ∈ s, cfc Real.log (∫ ω, exp (W k ω) ∂μ)).IsHermitian :=
    isHermitian_finsetSum fun _ _ ↦ isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  simpa only [W, ← Finset.smul_sum] using hm.trans (re_trace_exp_le_of_le hsum_h hsum_le)

private lemma re_trace_exp_smul_eq_sum {A : Matrix d d 𝕜} (hA : A.IsHermitian) (θ : ℝ) :
    RCLike.re (exp (θ • A)).trace = ∑ i : d, Real.exp (θ * hA.eigenvalues i) := by
  rw [← CFC.real_exp_eq_normedSpace_exp (isHermitian_smul_real hA θ).isSelfAdjoint,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc,
    map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _

private lemma re_trace_exp_smul_one (a : ℝ) :
    RCLike.re (exp (a • (1 : Matrix d d 𝕜))).trace = (Fintype.card d : ℝ) * Real.exp a := by
  rcases isEmpty_or_nonempty d with hd | hd
  · simp [Matrix.trace]
  · rw [re_trace_exp_smul_eq_sum isHermitian_one a]
    have heig (i : d) : (isHermitian_one : (1 : Matrix d d 𝕜).IsHermitian).eigenvalues i = 1 :=
      le_antisymm
        ((isHermitian_one.eigenvalues_le_maxEigenvalue i).trans_eq IsHermitian.maxEigenvalue_one)
        (IsHermitian.minEigenvalue_one.symm.le.trans
          (isHermitian_one.minEigenvalue_le_eigenvalues i))
    simp only [heig, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
section TailBounds
variable {X : ι → Ω → Matrix d d 𝕜} {s : Finset ι} {R : ℝ}
private lemma sum_integral_nonneg_of_nonneg (hX_meas : ∀ k, AEMeasurable (X k) μ) (hR : 0 < R)
    (hX_nonneg : ∀ k ∈ s, ∀ ω, 0 ≤ X k ω)
    (hX_le : ∀ k ∈ s, ∀ᵐ ω ∂μ, X k ω ≤ R • (1 : Matrix d d 𝕜)) : 0 ≤ ∑ k ∈ s, ∫ ω, X k ω ∂μ := by
  refine Matrix.nonneg_iff_posSemidef.mpr (posSemidef_finsetSum fun k hk ↦ ?_)
  have hXk_int : Integrable (X k) μ := Integrable.of_bound (hX_meas k).aestronglyMeasurable R
    ((hX_le k hk).mono fun ω ↦ norm_le_of_posSemidef_le (hX_nonneg k hk ω) hR.le)
  exact Matrix.nonneg_iff_posSemidef.mp (by
    simpa only [integral_const, smul_zero] using integral_mono_loewner_ae_local
      (integrable_const (0 : Matrix d d 𝕜)) hXk_int (Filter.Eventually.of_forall (hX_nonneg k hk)))

private lemma probReal_sum_eigenvalue_tilt_le (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ k, AEMeasurable (X k) μ) {m θ u : ℝ} (hR : 0 < R)
    (hX_nonneg : ∀ k ∈ s, ∀ ω, 0 ≤ X k ω) (hX_le : ∀ k ∈ s, ∀ᵐ ω ∂μ, X k ω ≤ R • (1 : Matrix d d 𝕜))
    (hμ : ((Real.exp (θ * R) - 1) / R) • ∑ k ∈ s, ∫ ω, X k ω ∂μ ≤
      (((Real.exp (θ * R) - 1) / R) * m) • (1 : Matrix d d 𝕜)) {E : Set Ω}
    (hsub : E ⊆ {ω | Real.exp (θ * u) ≤ RCLike.re (exp (θ • ∑ k ∈ s, X k ω)).trace}) :
    μ.real E ≤ (Fintype.card d : ℝ) * Real.exp (-θ * u + ((Real.exp (θ * R) - 1) / R) * m) := by
  set Y : Ω → Matrix d d 𝕜 := fun ω ↦ ∑ k ∈ s, X k ω
  have hXh k (hk : k ∈ s) : ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ R :=
    (hX_le k hk).mono fun ω ↦ norm_le_of_posSemidef_le (hX_nonneg k hk ω) hR.le
  have hYb : ∀ᵐ ω ∂μ, ‖θ • Y ω‖ ≤ |θ| * ((s.card : ℝ) * R) := (norm_sum_le_ae_local s hXh).mono
    fun ω hω ↦ (norm_smul_le θ (Y ω)).trans
      (by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg θ))
  have hint : Integrable (fun ω ↦ RCLike.re (exp (θ • Y ω)).trace) μ := by
    simpa only [zero_add] using integrable_re_trace_exp_add_local (Y := fun ω ↦ θ • Y ω)
      isHermitian_zero ((aemeasurable_finsetSum_local hX_meas s).const_smul θ)
      (Filter.Eventually.of_forall fun ω ↦
        isHermitian_smul_real (isHermitian_sum_of_nonneg hX_nonneg ω) θ) hYb
  have hmk : Real.exp (θ * u) * μ.real E ≤ ∫ ω, RCLike.re (exp (θ • Y ω)).trace ∂μ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω ↦ by
        rw [re_trace_exp_smul_eq_sum (isHermitian_sum_of_nonneg hX_nonneg ω) θ]
        exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) hint _)
  have hMh := (Matrix.nonneg_iff_posSemidef.mp
    (sum_integral_nonneg_of_nonneg hX_meas hR hX_nonneg hX_le)).isHermitian
  have htr : RCLike.re (exp (((Real.exp (θ * R) - 1) / R) • ∑ k ∈ s, ∫ ω, X k ω ∂μ)).trace ≤
      (Fintype.card d : ℝ) * Real.exp (((Real.exp (θ * R) - 1) / R) * m) :=
    re_trace_exp_smul_one (𝕜 := 𝕜) (d := d) _ ▸
      re_trace_exp_le_of_le (isHermitian_smul_real hMh _) hμ
  exact ((le_inv_mul_iff₀ (Real.exp_pos _)).mpr
    ((hmk.trans (integral_re_trace_exp_smul_sum_le_of_posSemidef_le hX_ind hX_meas hR
      (fun k hk ↦ Filter.Eventually.of_forall (hX_nonneg k hk)) hX_le θ)).trans htr)).trans_eq
    (by rw [← Real.exp_neg, neg_mul, mul_left_comm, ← Real.exp_add])
variable [Nonempty d]
/-- **Parametric Matrix Chernoff upper-tail inequality (`0 ≤ θ`)**. -/
theorem probReal_maxEigenvalue_sum_ge_le_exp_of_nonneg (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ k, AEMeasurable (X k) μ) {μ_max θ t : ℝ} (hR : 0 < R)
    (hX_nonneg : ∀ k ∈ s, ∀ ω, 0 ≤ X k ω) (hX_le : ∀ k ∈ s, ∀ᵐ ω ∂μ, X k ω ≤ R • (1 : Matrix d d 𝕜))
    (hμ : ∑ k ∈ s, ∫ ω, X k ω ∂μ ≤ μ_max • (1 : Matrix d d 𝕜)) (hθ : 0 ≤ θ) :
    μ.real {ω | t ≤ (isHermitian_sum_of_nonneg hX_nonneg ω).maxEigenvalue} ≤
      (Fintype.card d : ℝ) * Real.exp (-θ * t + ((Real.exp (θ * R) - 1) / R) * μ_max) := by
  have hc := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hθ hR.le))) hR.le
  refine probReal_sum_eigenvalue_tilt_le hX_ind hX_meas hR hX_nonneg hX_le
    (by rw [Matrix.le_iff, mul_smul, ← smul_sub]; exact (Matrix.le_iff.mp hμ).smul hc) fun ω hω ↦ ?_
  set hH := isHermitian_sum_of_nonneg hX_nonneg ω
  obtain ⟨i₀, hi₀⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [Set.mem_ofPred_eq, re_trace_exp_smul_eq_sum hH θ]
  exact (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hi₀.symm ▸ Set.mem_ofPred_eq.mp hω) hθ)).trans
    (Finset.single_le_sum (f := fun i : d ↦ Real.exp (θ * hH.eigenvalues i))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))

/-- **Matrix Chernoff upper tail (Bennett-rate form)** for `0 ≤ δ`. -/
theorem probReal_maxEigenvalue_sum_ge_le_exp_bennettRate (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ k, AEMeasurable (X k) μ) {μ_max δ : ℝ} (hR : 0 < R)
    (hX_nonneg : ∀ k ∈ s, ∀ ω, 0 ≤ X k ω) (hX_le : ∀ k ∈ s, ∀ᵐ ω ∂μ, X k ω ≤ R • (1 : Matrix d d 𝕜))
    (hμ : ∑ k ∈ s, ∫ ω, X k ω ∂μ ≤ μ_max • (1 : Matrix d d 𝕜)) (hδ : 0 ≤ δ) :
    μ.real {ω | (1 + δ) * μ_max ≤ (isHermitian_sum_of_nonneg hX_nonneg ω).maxEigenvalue} ≤
      (Fintype.card d : ℝ) * Real.exp (-(μ_max / R) * bennettRate δ) := by
  set θ : ℝ := Real.log (1 + δ) / R
  refine (probReal_maxEigenvalue_sum_ge_le_exp_of_nonneg (θ := θ) (t := (1 + δ) * μ_max)
    hX_ind hX_meas hR hX_nonneg hX_le hμ
    (div_nonneg (Real.log_nonneg (by linarith)) hR.le)).trans_eq ?_
  congr 2; rw [show θ * R = Real.log (1 + δ) by simp only [θ]; field_simp [hR.ne'],
    Real.exp_log (by linarith : 0 < 1 + δ)]; simp only [θ, bennettRate_def]; ring

/-- **Matrix Chernoff upper tail (classical power form)** for `0 ≤ δ`. -/
theorem probReal_maxEigenvalue_sum_ge_le_rpow (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ k, AEMeasurable (X k) μ) {μ_max δ : ℝ} (hR : 0 < R)
    (hX_nonneg : ∀ k ∈ s, ∀ ω, 0 ≤ X k ω) (hX_le : ∀ k ∈ s, ∀ᵐ ω ∂μ, X k ω ≤ R • (1 : Matrix d d 𝕜))
    (hμ : ∑ k ∈ s, ∫ ω, X k ω ∂μ ≤ μ_max • (1 : Matrix d d 𝕜)) (hδ : 0 ≤ δ) :
    μ.real {ω | (1 + δ) * μ_max ≤ (isHermitian_sum_of_nonneg hX_nonneg ω).maxEigenvalue} ≤
      (Fintype.card d : ℝ) * (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ (μ_max / R) :=
  Real.exp_neg_mul_bennettRate_eq_rpow (μ_max / R) hδ ▸
    probReal_maxEigenvalue_sum_ge_le_exp_bennettRate hX_ind hX_meas hR hX_nonneg hX_le hμ hδ

/-- **Matrix Chernoff upper tail (quadratic `δ ^ 2 / 3` form for `δ ∈ [0, 1]`)**. -/
theorem probReal_maxEigenvalue_sum_ge_le_exp_div_three (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ k, AEMeasurable (X k) μ) {μ_max δ : ℝ} (hR : 0 < R)
    (hX_nonneg : ∀ k ∈ s, ∀ ω, 0 ≤ X k ω) (hX_le : ∀ k ∈ s, ∀ᵐ ω ∂μ, X k ω ≤ R • (1 : Matrix d d 𝕜))
    (hμ : ∑ k ∈ s, ∫ ω, X k ω ∂μ ≤ μ_max • (1 : Matrix d d 𝕜)) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | (1 + δ) * μ_max ≤ (isHermitian_sum_of_nonneg hX_nonneg ω).maxEigenvalue} ≤
      (Fintype.card d : ℝ) * Real.exp (-δ ^ 2 * μ_max / (3 * R)) := by
  have hμ_nn : 0 ≤ μ_max := by
    obtain ⟨i⟩ := ‹Nonempty d›; have hZ : (0 : Matrix d d 𝕜).IsHermitian := isHermitian_zero
    have he := hZ.eigenvalues_le_of_le_smul_one_local
      ((sum_integral_nonneg_of_nonneg hX_meas hR hX_nonneg hX_le).trans hμ) i
    linarith [show hZ.eigenvalues i = 0 from congrFun (hZ.eigenvalues_eq_zero_iff.mpr rfl) i]
  have hrate : δ ^ 2 / 3 ≤ bennettRate δ :=
    (div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by linarith)).trans
      (bernstein_rate_le_bennettRate hδ0)
  have hm := mul_le_mul_of_nonneg_left hrate (div_nonneg hμ_nn hR.le)
  refine (probReal_maxEigenvalue_sum_ge_le_exp_bennettRate hX_ind hX_meas hR hX_nonneg hX_le
    hμ hδ0).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  linarith [show -(μ_max / R) * bennettRate δ = -(μ_max / R * bennettRate δ) by ring,
    show -δ ^ 2 * μ_max / (3 * R) = -(μ_max / R * (δ ^ 2 / 3)) by ring]

/-- **Parametric Matrix Chernoff lower-tail inequality (`0 ≤ θ`)**. -/
theorem probReal_minEigenvalue_sum_le_exp_of_nonneg (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ k, AEMeasurable (X k) μ) {μ_min θ t : ℝ} (hR : 0 < R)
    (hX_nonneg : ∀ k ∈ s, ∀ ω, 0 ≤ X k ω) (hX_le : ∀ k ∈ s, ∀ᵐ ω ∂μ, X k ω ≤ R • (1 : Matrix d d 𝕜))
    (hμ : μ_min • (1 : Matrix d d 𝕜) ≤ ∑ k ∈ s, ∫ ω, X k ω ∂μ) (hθ : 0 ≤ θ) :
    μ.real {ω | (isHermitian_sum_of_nonneg hX_nonneg ω).minEigenvalue ≤ t} ≤
      (Fintype.card d : ℝ) * Real.exp (θ * t + ((Real.exp (-θ * R) - 1) / R) * μ_min) := by
  set c : ℝ := (Real.exp (-θ * R) - 1) / R
  have hc : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hR.le
  simpa only [neg_neg] using probReal_sum_eigenvalue_tilt_le (θ := -θ) (m := μ_min) (u := t)
    hX_ind hX_meas hR hX_nonneg hX_le (by
      rw [Matrix.le_iff, mul_smul, show c • (μ_min • (1 : Matrix d d 𝕜)) -
        c • ∑ k ∈ s, ∫ ω, X k ω ∂μ = (-c) • ((∑ k ∈ s, ∫ ω, X k ω ∂μ) - μ_min • 1) by
          rw [neg_smul, smul_sub]; abel]
      exact (Matrix.le_iff.mp hμ).smul (neg_nonneg.mpr hc)) fun ω hω ↦ by
    set hH := isHermitian_sum_of_nonneg hX_nonneg ω
    obtain ⟨i₀, hi₀⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    rw [Set.mem_ofPred_eq, re_trace_exp_smul_eq_sum hH (-θ)]
    exact (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (hi₀.symm ▸ Set.mem_ofPred_eq.mp hω) (neg_nonpos.mpr hθ))).trans
      (Finset.single_le_sum (f := fun i : d ↦ Real.exp (-θ * hH.eigenvalues i))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))

/-- **Matrix Chernoff lower tail (Bennett-rate form)** for `δ ∈ [0, 1)`. -/
theorem probReal_minEigenvalue_sum_le_exp_bennettRate (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ k, AEMeasurable (X k) μ) {μ_min δ : ℝ} (hR : 0 < R)
    (hX_nonneg : ∀ k ∈ s, ∀ ω, 0 ≤ X k ω) (hX_le : ∀ k ∈ s, ∀ᵐ ω ∂μ, X k ω ≤ R • (1 : Matrix d d 𝕜))
    (hμ : μ_min • (1 : Matrix d d 𝕜) ≤ ∑ k ∈ s, ∫ ω, X k ω ∂μ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    μ.real {ω | (isHermitian_sum_of_nonneg hX_nonneg ω).minEigenvalue ≤ (1 - δ) * μ_min} ≤
      (Fintype.card d : ℝ) * Real.exp (-(μ_min / R) * bennettRate (-δ)) := by
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1; set θ : ℝ := -Real.log (1 - δ) / R
  refine (probReal_minEigenvalue_sum_le_exp_of_nonneg (θ := θ) (t := (1 - δ) * μ_min)
    hX_ind hX_meas hR hX_nonneg hX_le hμ
    (div_nonneg (neg_nonneg.mpr (Real.log_nonpos h1d.le (by linarith))) hR.le)).trans_eq ?_
  congr 2; rw [show -θ * R = Real.log (1 - δ) by simp only [θ]; field_simp [hR.ne'],
    Real.exp_log h1d]
  simp only [θ, bennettRate_def, show 1 + -δ = 1 - δ from (sub_eq_add_neg 1 δ).symm]; ring

/-- **Matrix Chernoff lower tail (classical power form)** for `δ ∈ [0, 1)`. -/
theorem probReal_minEigenvalue_sum_le_rpow (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ k, AEMeasurable (X k) μ) {μ_min δ : ℝ} (hR : 0 < R)
    (hX_nonneg : ∀ k ∈ s, ∀ ω, 0 ≤ X k ω) (hX_le : ∀ k ∈ s, ∀ᵐ ω ∂μ, X k ω ≤ R • (1 : Matrix d d 𝕜))
    (hμ : μ_min • (1 : Matrix d d 𝕜) ≤ ∑ k ∈ s, ∫ ω, X k ω ∂μ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    μ.real {ω | (isHermitian_sum_of_nonneg hX_nonneg ω).minEigenvalue ≤ (1 - δ) * μ_min} ≤
      (Fintype.card d : ℝ) * (Real.exp (-δ) / (1 - δ) ^ (1 - δ)) ^ (μ_min / R) :=
  Real.exp_neg_mul_bennettRate_neg_eq_rpow (μ_min / R) hδ1 ▸
    probReal_minEigenvalue_sum_le_exp_bennettRate hX_ind hX_meas hR hX_nonneg hX_le hμ hδ0 hδ1

/-- **Matrix Chernoff lower tail (quadratic `δ ^ 2 / 2` form for `δ ∈ [0, 1)`, `0 ≤ μ_min`)**. -/
theorem probReal_minEigenvalue_sum_le_exp_div_two (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ k, AEMeasurable (X k) μ) {μ_min δ : ℝ} (hR : 0 < R) (hμ_nn : 0 ≤ μ_min)
    (hX_nonneg : ∀ k ∈ s, ∀ ω, 0 ≤ X k ω) (hX_le : ∀ k ∈ s, ∀ᵐ ω ∂μ, X k ω ≤ R • (1 : Matrix d d 𝕜))
    (hμ : μ_min • (1 : Matrix d d 𝕜) ≤ ∑ k ∈ s, ∫ ω, X k ω ∂μ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    μ.real {ω | (isHermitian_sum_of_nonneg hX_nonneg ω).minEigenvalue ≤ (1 - δ) * μ_min} ≤
      (Fintype.card d : ℝ) * Real.exp (-δ ^ 2 * μ_min / (2 * R)) := by
  refine (probReal_minEigenvalue_sum_le_exp_bennettRate hX_ind hX_meas hR hX_nonneg hX_le
    hμ hδ0 hδ1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  have hm := mul_le_mul_of_nonneg_left (sq_div_two_le_bennettRate_neg hδ0 hδ1)
    (div_nonneg hμ_nn hR.le)
  linarith [show -(μ_min / R) * bennettRate (-δ) = -(μ_min / R * bennettRate (-δ)) by ring,
    show -δ ^ 2 * μ_min / (2 * R) = -(μ_min / R * (δ ^ 2 / 2)) by ring]

/-- **Matrix Chernoff lower tail (quadratic `δ ^ 2 / 3` form for `δ ∈ [0, 1)`, `0 ≤ μ_min`)**. -/
theorem probReal_minEigenvalue_sum_le_exp_div_three (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ k, AEMeasurable (X k) μ) {μ_min δ : ℝ} (hR : 0 < R) (hμ_nn : 0 ≤ μ_min)
    (hX_nonneg : ∀ k ∈ s, ∀ ω, 0 ≤ X k ω) (hX_le : ∀ k ∈ s, ∀ᵐ ω ∂μ, X k ω ≤ R • (1 : Matrix d d 𝕜))
    (hμ : μ_min • (1 : Matrix d d 𝕜) ≤ ∑ k ∈ s, ∫ ω, X k ω ∂μ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    μ.real {ω | (isHermitian_sum_of_nonneg hX_nonneg ω).minEigenvalue ≤ (1 - δ) * μ_min} ≤
      (Fintype.card d : ℝ) * Real.exp (-δ ^ 2 * μ_min / (3 * R)) := by
  refine (probReal_minEigenvalue_sum_le_exp_div_two hX_ind hX_meas hR hμ_nn hX_nonneg hX_le
    hμ hδ0 hδ1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  have hd : δ ^ 2 * μ_min / (3 * R) ≤ δ ^ 2 * μ_min / (2 * R) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith [show -(δ ^ 2 * μ_min / (2 * R)) = -δ ^ 2 * μ_min / (2 * R) by ring,
    show -(δ ^ 2 * μ_min / (3 * R)) = -δ ^ 2 * μ_min / (3 * R) by ring]
end TailBounds
end MatrixChernoff
/-! ### 3. Leverage Scores and Row-Subsampling Sketching Matrices -/
section LeverageScores
variable {𝕜 n r : Type*} [RCLike 𝕜]
/-- The `i`-th **row leverage score** `∑ j, ‖Q i j‖ ^ 2` of a matrix `Q : Matrix n r 𝕜`. -/
def leverageScore [Fintype r] (Q : Matrix n r 𝕜) (i : n) : ℝ := ∑ j : r, ‖Q i j‖ ^ 2

lemma leverageScore_def [Fintype r] (Q : Matrix n r 𝕜) (i : n) :
    leverageScore Q i = ∑ j : r, ‖Q i j‖ ^ 2 := by rfl

lemma leverageScore_nonneg [Fintype r] (Q : Matrix n r 𝕜) (i : n) :
    0 ≤ leverageScore Q i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =] lemma leverageScore_zero [Fintype r] (i : n) :
    leverageScore (0 : Matrix n r 𝕜) i = 0 := by simp [leverageScore]

@[simp, grind =] lemma leverageScore_one [Fintype n] [DecidableEq n] (i : n) :
    leverageScore (1 : Matrix n n 𝕜) i = 1 := by simp [leverageScore, Matrix.one_apply, apply_ite]

lemma leverageScore_eq_zero_iff [Fintype r] (Q : Matrix n r 𝕜) (i : n) :
    leverageScore Q i = 0 ↔ ∀ j : r, Q i j = 0 := by
  rw [leverageScore, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]; simp

/-- The sum of all row leverage scores of `Q` equals `Re tr (Qᴴ * Q)` (squared Frobenius norm). -/
theorem sum_leverageScore_eq_re_trace [Fintype n] [Fintype r] (Q : Matrix n r 𝕜) :
    ∑ i : n, leverageScore Q i = RCLike.re (Qᴴ * Q).trace := by
  simp only [leverageScore, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
    map_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- For `Q : Matrix n r 𝕜` with `Qᴴ * Q = 1`, the leverage scores sum to `Fintype.card r`. -/
theorem sum_leverageScore_eq_card [Fintype n] [Fintype r] [DecidableEq r] {Q : Matrix n r 𝕜}
    (hQ : Qᴴ * Q = 1) : ∑ i : n, leverageScore Q i = (Fintype.card r : ℝ) := by
  rw [sum_leverageScore_eq_re_trace, hQ, trace_one, RCLike.natCast_re]

/-- For `Q : Matrix n r 𝕜` with orthonormal columns (`Qᴴ * Q = 1`), `leverageScore Q i ≤ 1`. -/
theorem leverageScore_le_one [Fintype n] [Fintype r] [DecidableEq r] {Q : Matrix n r 𝕜}
    (hQ : Qᴴ * Q = 1) (i : n) : leverageScore Q i ≤ 1 := by
  classical
  set P : Matrix n n 𝕜 := Q * Qᴴ
  have hPh : P.IsHermitian := by rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  have hPi : P * P = P := by
    rw [show P * P = Q * (Qᴴ * Q) * Qᴴ by simp only [P, Matrix.mul_assoc], hQ, Matrix.mul_one]
  have hpsd : ((1 : Matrix n n 𝕜) - P).PosSemidef := by
    rw [show (1 : Matrix n n 𝕜) - P = ((1 : Matrix n n 𝕜) - P)ᴴ * ((1 : Matrix n n 𝕜) - P) by
      rw [conjTranspose_sub, conjTranspose_one, hPh.eq, sub_mul, mul_sub, mul_sub,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPi]; abel]
    exact posSemidef_conjTranspose_mul_self _
  have hq := hpsd.re_dotProduct_nonneg (Pi.single i (1 : 𝕜))
  have h1 : star (Pi.single i (1 : 𝕜)) ⬝ᵥ ((1 : Matrix n n 𝕜) - P) *ᵥ Pi.single i (1 : 𝕜) =
      1 - P i i := by simp [dotProduct, mulVec, Pi.single_apply, Matrix.one_apply]
  have hPii : RCLike.re (P i i) = leverageScore Q i := by
    simp only [P, Matrix.mul_apply, conjTranspose_apply, map_sum, leverageScore]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rwa [h1, map_sub, RCLike.one_re, hPii, sub_nonneg] at hq
section LeveragePMF
variable [Fintype n] [Fintype r] [DecidableEq r] [Nonempty r] {Q : Matrix n r 𝕜}
/-- **Leverage-score sampling PMF** `p_i = leverageScore Q i / Fintype.card r` (`Qᴴ * Q = 1`). -/
def leverageScorePMF (hQ : Qᴴ * Q = 1) : PMF n :=
  PMF.ofFintype (fun i : n ↦ ENNReal.ofReal (leverageScore Q i / (Fintype.card r : ℝ))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      div_nonneg (leverageScore_nonneg Q i) (Nat.cast_nonneg _)), ← Finset.sum_div,
      sum_leverageScore_eq_card hQ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ENNReal.ofReal_one])

@[simp, grind =] lemma leverageScorePMF_apply (hQ : Qᴴ * Q = 1) (i : n) :
    leverageScorePMF hQ i = ENNReal.ofReal (leverageScore Q i / (Fintype.card r : ℝ)) := by
  simp [leverageScorePMF]

lemma leverageScorePMF_toReal (hQ : Qᴴ * Q = 1) (i : n) :
    (leverageScorePMF hQ i).toReal = leverageScore Q i / (Fintype.card r : ℝ) := by
  rw [leverageScorePMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (leverageScore_nonneg Q i) (Nat.cast_nonneg _))]

/-- The i.i.d. product probability measure on `Fin s → n` with marginal `leverageScorePMF hQ`. -/
def leverageScoreProductMeasure [MeasurableSpace n] (hQ : Qᴴ * Q = 1) (s : ℕ) :
    Measure (Fin s → n) := Measure.pi fun _ : Fin s ↦ (leverageScorePMF hQ).toMeasure

lemma leverageScoreProductMeasure_def [MeasurableSpace n] (hQ : Qᴴ * Q = 1) (s : ℕ) :
    leverageScoreProductMeasure hQ s =
      Measure.pi fun _ : Fin s ↦ (leverageScorePMF hQ).toMeasure := by rfl

/-- Product of `leverageScorePMF` marginals is a probability measure. -/
instance leverageScoreProductMeasure_isProbabilityMeasure [MeasurableSpace n] (hQ : Qᴴ * Q = 1)
    (s : ℕ) : IsProbabilityMeasure (leverageScoreProductMeasure hQ s) := by
  unfold leverageScoreProductMeasure; infer_instance
end LeveragePMF
/-- **Row-subsampling sketching matrix** `S : Matrix (Fin s) n 𝕜`. -/
def rowSubsampleSketch [DecidableEq n] {s : ℕ} (p : n → ℝ) (idx : Fin s → n) : Matrix (Fin s) n 𝕜 :=
  Matrix.of fun t i ↦ if i = idx t then (((1 / Real.sqrt ((s : ℝ) * p (idx t))) : ℝ) : 𝕜) else 0

lemma rowSubsampleSketch_def [DecidableEq n] {s : ℕ} (p : n → ℝ) (idx : Fin s → n) :
    rowSubsampleSketch (𝕜 := 𝕜) p idx = Matrix.of fun t i ↦
      if i = idx t then (((1 / Real.sqrt ((s : ℝ) * p (idx t))) : ℝ) : 𝕜) else 0 := by rfl

@[simp, grind =] lemma rowSubsampleSketch_apply [DecidableEq n] {s : ℕ} (p : n → ℝ)
    (idx : Fin s → n) (t : Fin s) (i : n) : rowSubsampleSketch (𝕜 := 𝕜) p idx t i =
      if i = idx t then (((1 / Real.sqrt ((s : ℝ) * p (idx t))) : ℝ) : 𝕜) else 0 := by rfl

/-- **Exact rank-one Gram decomposition** of `S * Q` for `p ≥ 0`. -/
theorem conjTranspose_rowSubsampleSketch_mul_self [Fintype n] [DecidableEq n] {s : ℕ} {p : n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (idx : Fin s → n) (Q : Matrix n r 𝕜) :
    (rowSubsampleSketch (𝕜 := 𝕜) p idx * Q)ᴴ * (rowSubsampleSketch (𝕜 := 𝕜) p idx * Q) =
      ∑ t : Fin s, (((s : ℝ) * p (idx t))⁻¹ : ℝ) •
        Matrix.vecMulVec (star (Q (idx t))) (Q (idx t)) := by
  ext a b
  have hm (t : Fin s) (c : r) : (rowSubsampleSketch (𝕜 := 𝕜) p idx * Q) t c =
      (((1 / Real.sqrt ((s : ℝ) * p (idx t))) : ℝ) : 𝕜) * Q (idx t) c := by
    simp [Matrix.mul_apply, rowSubsampleSketch_apply]
  rw [Matrix.sum_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, conjTranspose_apply, hm, hm,
    star_mul', RCLike.star_def, RCLike.conj_ofReal]
  have hsq : (1 / Real.sqrt ((s : ℝ) * p (idx t))) ^ 2 = ((s : ℝ) * p (idx t))⁻¹ := by
    rw [one_div, inv_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg s) (hp (idx t)))]
  rw [show ((1 / Real.sqrt ((s : ℝ) * p (idx t)) : ℝ) : 𝕜) * (starRingEnd 𝕜) (Q (idx t) a) *
      (((1 / Real.sqrt ((s : ℝ) * p (idx t)) : ℝ) : 𝕜) * Q (idx t) b) =
      ((((1 / Real.sqrt ((s : ℝ) * p (idx t))) ^ 2 : ℝ) : 𝕜)) *
        ((starRingEnd 𝕜) (Q (idx t) a) * Q (idx t) b) by push_cast; ring, hsq]

private lemma star_dotProduct_vecMulVec_star [Fintype r] (v x : r → 𝕜) :
    star x ⬝ᵥ Matrix.vecMulVec (star v) v *ᵥ x = star (v ⬝ᵥ x) * (v ⬝ᵥ x) := by
  simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma posSemidef_vecMulVec_star [Finite r] (v : r → 𝕜) :
    (Matrix.vecMulVec (star v) v).PosSemidef := by
  let _ : Fintype r := Fintype.ofFinite r
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext; simp [Matrix.vecMulVec_apply, mul_comm])
    fun x ↦ ?_
  rw [star_dotProduct_vecMulVec_star, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
    RCLike.nonneg_iff]; exact ⟨by rw [RCLike.ofReal_re]; exact sq_nonneg _, by simp⟩

/-- **Exact rank-one spectral bound for leverage-score summands**: `0 ≤ X_i ≤ (card r / s) • 1`. -/
theorem leverageScore_rankOne_le_card_div [Fintype n] [Fintype r] [DecidableEq r] [Nonempty r]
    {Q : Matrix n r 𝕜} (hQ : Qᴴ * Q = 1) {s : ℕ} (hs : 0 < s) (i : n) :
    0 ≤ (((s : ℝ) * (leverageScorePMF hQ i).toReal)⁻¹ : ℝ) • Matrix.vecMulVec (star (Q i)) (Q i) ∧
    (((s : ℝ) * (leverageScorePMF hQ i).toReal)⁻¹ : ℝ) • Matrix.vecMulVec (star (Q i)) (Q i) ≤
      ((Fintype.card r : ℝ) / (s : ℝ)) • (1 : Matrix r r 𝕜) := by
  set p := (leverageScorePMF hQ i).toReal; set c : ℝ := ((s : ℝ) * p)⁻¹
  have hp_nn : 0 ≤ p := by
    simp only [p, leverageScorePMF_toReal]
    exact div_nonneg (leverageScore_nonneg Q i) (Nat.cast_nonneg _)
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg s) hp_nn)
  refine ⟨Matrix.nonneg_iff_posSemidef.mpr ((posSemidef_vecMulVec_star (Q i)).smul hc_nn), ?_⟩
  set R : ℝ := (Fintype.card r : ℝ) / (s : ℝ); rw [Matrix.le_iff]
  have hH : (R • (1 : Matrix r r 𝕜) - c • Matrix.vecMulVec (star (Q i)) (Q i)).IsHermitian :=
    (isHermitian_smul_real isHermitian_one R).sub
      (isHermitian_smul_real (posSemidef_vecMulVec_star (Q i)).isHermitian c)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self x⟩
  have hq1 : RCLike.re (star x ⬝ᵥ (1 : Matrix r r 𝕜) *ᵥ x) = ∑ j : r, ‖x j‖ ^ 2 := by
    simp only [one_mulVec, dotProduct, Pi.star_apply, map_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hq2 : RCLike.re (star x ⬝ᵥ Matrix.vecMulVec (star (Q i)) (Q i) *ᵥ x) = ‖Q i ⬝ᵥ x‖ ^ 2 := by
    rw [star_dotProduct_vecMulVec_star, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  have hcs : ‖Q i ⬝ᵥ x‖ ^ 2 ≤ leverageScore Q i * ∑ j : r, ‖x j‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le Finset.univ fun j ↦ Q i j * x j).trans_eq
      (by simp [norm_mul])) 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖Q i j‖) (fun j ↦ ‖x j‖))
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, map_sub, RCLike.smul_re,
    hq1, hq2, sub_nonneg]
  by_cases hlev : leverageScore Q i = 0
  · rw [le_antisymm (by simpa [hlev] using hcs) (sq_nonneg _), mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hcp : c * leverageScore Q i = R := by
      simp only [c, p, R, leverageScorePMF_toReal]
      field_simp [Nat.cast_ne_zero.mpr hs.ne', Nat.cast_ne_zero.mpr Fintype.card_ne_zero, hlev]
    exact (mul_le_mul_of_nonneg_left hcs hc_nn).trans_eq (by rw [← mul_assoc, hcp])

/-- **Unbiasedness of leverage-score rank-one summands**: `∑ t : Fin s, ∫ ω, X_t(ω) = 1`. -/
theorem sum_integral_leverageScore_rankOne_eq_one [Fintype n] [Fintype r] [DecidableEq r]
    [MeasurableSpace n] [DiscreteMeasurableSpace n] [Nonempty r] {Q : Matrix n r 𝕜}
    (hQ : Qᴴ * Q = 1) {s : ℕ} (hs : 0 < s) :
    let p : n → ℝ := fun i ↦ (leverageScorePMF hQ i).toReal
    ∑ t : Fin s, ∫ ω, (((s : ℝ) * p (ω t))⁻¹ : ℝ) • Matrix.vecMulVec (star (Q (ω t))) (Q (ω t))
      ∂(leverageScoreProductMeasure hQ s) = (1 : Matrix r r 𝕜) := by
  intro p
  let g : n → Matrix r r 𝕜 := fun i ↦ (((s : ℝ) * p i)⁻¹ : ℝ) • Matrix.vecMulVec (star (Q i)) (Q i)
  have hsingle (t : Fin s) : ∫ ω, g (ω t) ∂(leverageScoreProductMeasure hQ s) =
      ((s : ℝ)⁻¹ : ℝ) • (1 : Matrix r r 𝕜) := by
    have hmp := measurePreserving_eval (fun _ : Fin s ↦ (leverageScorePMF hQ).toMeasure) t
    rw [show ∫ ω, g (ω t) ∂(leverageScoreProductMeasure hQ s) =
        ∫ i, g i ∂(leverageScorePMF hQ).toMeasure by
      rw [← hmp.map_eq, leverageScoreProductMeasure_def]
      exact (integral_map (measurable_pi_apply t).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable).symm, PMF.integral_eq_sum]
    have hterm (i : n) : p i • g i = ((s : ℝ)⁻¹ : ℝ) • Matrix.vecMulVec (star (Q i)) (Q i) := by
      by_cases hpi : p i = 0
      · simp only [p, leverageScorePMF_toReal, div_eq_zero_iff] at hpi
        have hlev := hpi.resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        ext a b; simp [g, Matrix.vecMulVec_apply, (leverageScore_eq_zero_iff Q i).mp hlev a]
      · simp only [g, smul_smul, show p i * ((s : ℝ) * p i)⁻¹ = (s : ℝ)⁻¹ by
          rw [mul_inv, ← mul_assoc, mul_comm (p i), mul_assoc, mul_inv_cancel₀ hpi, mul_one]]
    simp_rw [show ∀ i : n, (leverageScorePMF hQ i).toReal = p i from fun _ ↦ rfl, hterm,
      ← Finset.smul_sum]; congr 1; rw [← hQ]; ext a b; rw [Matrix.sum_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Matrix.vecMulVec_apply, Pi.star_apply, conjTranspose_apply]
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  simp_rw [show ∀ (t : Fin s) (ω : Fin s → n),
    (((s : ℝ) * p (ω t))⁻¹ : ℝ) • Matrix.vecMulVec (star (Q (ω t))) (Q (ω t)) = g (ω t)
    from fun _ _ ↦ rfl, hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hs0, one_smul]
end LeverageScores
/-! ### 4. Leverage-Score Subspace Embedding, Sample Complexity, and Residual Estimation -/
section SubspaceEmbedding
/-- **Polar orthonormalization**: every full-column-rank `Z : Matrix n r 𝕜` admits `Q` with
`Qᴴ * Q = 1` and `LinearMap.range Z.toEuclideanLin = LinearMap.range Q.toEuclideanLin`. -/
theorem exists_orthonormal_range_eq_of_injective {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n]
    [Fintype r] [DecidableEq r] {Z : Matrix n r 𝕜} (hZ : Function.Injective Z.toEuclideanLin) :
    ∃ Q : Matrix n r 𝕜, Qᴴ * Q = 1 ∧
      LinearMap.range Z.toEuclideanLin = LinearMap.range Q.toEuclideanLin := by
  classical
  set G : Matrix r r 𝕜 := Zᴴ * Z
  have hG_pd : G.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_conjTranspose_mul_self Z) fun x hx ↦ ?_
    let v : EuclideanSpace 𝕜 r := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun hv0 ↦ hx (by simpa [v] using congrArg WithLp.ofLp hv0)
    have hZv : Z.toEuclideanLin v ≠ 0 := fun h0 ↦ hv (hZ (h0.trans (map_zero _).symm))
    have h1 := Z.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n 𝕜) v
    rw [Matrix.mul_one, show (1 : Matrix n n 𝕜).toEuclideanLin (Z.toEuclideanLin v) =
        Z.toEuclideanLin v by simp [toEuclideanLin], inner_self_eq_norm_sq_to_K,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    rw [show star x ⬝ᵥ G *ᵥ x = ((‖Z.toEuclideanLin v‖ ^ 2 : ℝ) : 𝕜) by
      simpa only [toEuclideanLin, toLpLin_apply, G, RCLike.ofReal_pow] using h1.symm,
      RCLike.pos_iff]
    exact ⟨by rw [RCLike.ofReal_re]; exact sq_pos_of_pos (norm_pos_iff.mpr hZv), by simp⟩
  set H : Matrix r r 𝕜 := CFC.sqrt G
  have hHh : H.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
  have hHsq : H * H = G := CFC.sqrt_mul_sqrt_self G hG_pd.posSemidef.nonneg
  have hGd : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG_pd.isUnit
  rw [← hHsq, det_mul] at hGd; have hHd := isUnit_of_mul_isUnit_left hGd
  have hIl : H⁻¹ * H = 1 := nonsing_inv_mul H hHd; have hIr : H * H⁻¹ = 1 := mul_nonsing_inv H hHd
  have hIh : H⁻¹.IsHermitian := by rw [IsHermitian, conjTranspose_nonsing_inv, hHh.eq]
  refine ⟨Z * H⁻¹, ?_, ?_⟩
  · rw [conjTranspose_mul, hIh.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ Z,
      show Zᴴ * Z = G from rfl, ← hHsq, ← Matrix.mul_assoc H⁻¹ (H * H), ← Matrix.mul_assoc H⁻¹ H H,
      hIl, Matrix.one_mul, hIr]
  · ext y; simp only [LinearMap.mem_range]; refine ⟨fun ⟨x, hx⟩ ↦ ⟨H.toEuclideanLin x, ?_⟩,
      fun ⟨x, hx⟩ ↦ ⟨H⁻¹.toEuclideanLin x, by rw [← hx]; simp [toEuclideanLin, toLpLin_mul_same]⟩⟩
    rw [← hx, show (Z * H⁻¹).toEuclideanLin (H.toEuclideanLin x) =
      ((Z * H⁻¹) * H).toEuclideanLin x by simp [toEuclideanLin, toLpLin_mul_same],
      Matrix.mul_assoc, hIl, Matrix.mul_one]
variable {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
/-- **Leverage-score subspace embedding theorem (orthonormal-basis form)**. -/
theorem probReal_leverageScore_subspaceEmbedding_orthonormal
    [MeasurableSpace n] [DiscreteMeasurableSpace n] [Nonempty r] {Q : Matrix n r 𝕜}
    (hQ : Qᴴ * Q = 1) {s : ℕ} (hs : 0 < s) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let p : n → ℝ := fun i ↦ (leverageScorePMF hQ i).toReal
    1 - 2 * (Fintype.card r : ℝ) * Real.exp (-(s : ℝ) * ε ^ 2 / (3 * (Fintype.card r : ℝ))) ≤
      (leverageScoreProductMeasure hQ s).real
        {ω : Fin s → n | ∀ y ∈ LinearMap.range Q.toEuclideanLin,
          (1 - ε) * ‖y‖ ^ 2 ≤ ‖(rowSubsampleSketch (𝕜 := 𝕜) p ω).toEuclideanLin y‖ ^ 2 ∧
          ‖(rowSubsampleSketch (𝕜 := 𝕜) p ω).toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2} := by
  intro p
  have hp_nn (i : n) : 0 ≤ p i := by
    change 0 ≤ (leverageScorePMF hQ i).toReal; rw [leverageScorePMF_toReal]
    exact div_nonneg (leverageScore_nonneg Q i) (Nat.cast_nonneg _)
  set μ := leverageScoreProductMeasure hQ s
  set X : Fin s → (Fin s → n) → Matrix r r 𝕜 := fun t ω ↦
    (((s : ℝ) * p (ω t))⁻¹ : ℝ) • Matrix.vecMulVec (star (Q (ω t))) (Q (ω t))
  have hX_ind : iIndepFun X μ :=
    (iIndepFun_pi (X := fun _ : Fin s ↦ (id : n → n)) (fun _ ↦ aemeasurable_id)).comp
      (fun _ i ↦ (((s : ℝ) * p i)⁻¹ : ℝ) • Matrix.vecMulVec (star (Q i)) (Q i))
      (fun _ ↦ measurable_of_finite _)
  have hX_meas (t : Fin s) : AEMeasurable (X t) μ := (measurable_of_finite (X t)).aemeasurable
  have hnn : ∀ t ∈ (Finset.univ : Finset (Fin s)), ∀ ω, 0 ≤ X t ω :=
    fun _ _ ω ↦ (leverageScore_rankOne_le_card_div hQ hs (ω _)).1
  set R : ℝ := (Fintype.card r : ℝ) / (s : ℝ)
  have hR : 0 < R := div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hs)
  have hX_le (t : Fin s) : ∀ᵐ ω ∂μ, X t ω ≤ R • (1 : Matrix r r 𝕜) :=
    Filter.Eventually.of_forall fun ω ↦ (leverageScore_rankOne_le_card_div hQ hs (ω t)).2
  have hmean : ∑ t : Fin s, ∫ ω, X t ω ∂μ = (1 : Matrix r r 𝕜) :=
    sum_integral_leverageScore_rankOne_eq_one hQ hs
  have hup := probReal_maxEigenvalue_sum_ge_le_exp_div_three hX_ind hX_meas hR
    (s := Finset.univ) (μ_max := 1) (δ := ε) hnn (fun t _ ↦ hX_le t)
    (by rw [hmean, one_smul]) hε0.le hε1.le
  have hlo := probReal_minEigenvalue_sum_le_exp_div_three hX_ind hX_meas hR zero_le_one
    (s := Finset.univ) (μ_min := 1) (δ := ε) hnn (fun t _ ↦ hX_le t)
    (by rw [hmean, one_smul]) hε0.le hε1
  have hexp : -ε ^ 2 * 1 / (3 * R) = -(s : ℝ) * ε ^ 2 / (3 * (Fintype.card r : ℝ)) := by
    simp only [R]
    field_simp [Nat.cast_ne_zero.mpr hs.ne', Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  rw [hexp] at hup hlo; simp only [mul_one] at hup hlo
  set E : Set (Fin s → n) := {ω | ∀ y ∈ LinearMap.range Q.toEuclideanLin,
    (1 - ε) * ‖y‖ ^ 2 ≤ ‖(rowSubsampleSketch (𝕜 := 𝕜) p ω).toEuclideanLin y‖ ^ 2 ∧
    ‖(rowSubsampleSketch (𝕜 := 𝕜) p ω).toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2}
  have hcompl : Eᶜ ⊆ {ω | 1 + ε ≤ (isHermitian_sum_of_nonneg hnn ω).maxEigenvalue} ∪
      {ω | (isHermitian_sum_of_nonneg hnn ω).minEigenvalue ≤ 1 - ε} := fun ω hω ↦ by
    by_contra hnot; rw [Set.mem_union, not_or] at hnot; apply hω; rintro _ ⟨x, rfl⟩
    have hQx : ‖Q.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 := Q.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n 𝕜) x
      simp only [Matrix.mul_one, toEuclideanLin, toLpLin_one, LinearMap.id_apply, hQ,
        inner_self_eq_norm_sq_to_K] at h1; exact_mod_cast h1
    have hSQx : ‖(rowSubsampleSketch (𝕜 := 𝕜) p ω).toEuclideanLin (Q.toEuclideanLin x)‖ ^ 2 =
        RCLike.re ⟪x, (∑ t : Fin s, X t ω).toEuclideanLin x⟫_𝕜 := by
      have h1 := (rowSubsampleSketch (𝕜 := 𝕜) p ω * Q).inner_toEuclideanLin_toEuclideanLin
        (1 : Matrix (Fin s) (Fin s) 𝕜) x
      rw [Matrix.mul_one, show (1 : Matrix (Fin s) (Fin s) 𝕜).toEuclideanLin = LinearMap.id by
        ext; simp [toEuclideanLin], LinearMap.id_apply,
        conjTranspose_rowSubsampleSketch_mul_self hp_nn ω Q, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow] at h1
      rw [show (rowSubsampleSketch (𝕜 := 𝕜) p ω).toEuclideanLin (Q.toEuclideanLin x) =
        (rowSubsampleSketch (𝕜 := 𝕜) p ω * Q).toEuclideanLin x by
          simp [toEuclideanLin, toLpLin_mul_same]]
      simpa only [RCLike.ofReal_re] using congrArg RCLike.re h1
    set hH := isHermitian_sum_of_nonneg hnn ω; rw [hQx, hSQx]
    exact ⟨(mul_le_mul_of_nonneg_right (not_le.mp hnot.2).le (sq_nonneg ‖x‖)).trans
        (hH.minEigenvalue_mul_norm_sq_le_re_inner x),
      (hH.re_inner_le_maxEigenvalue_mul_norm_sq x).trans
        (mul_le_mul_of_nonneg_right (not_le.mp hnot.1).le (sq_nonneg ‖x‖))⟩
  have hbad := (measureReal_mono hcompl).trans ((measureReal_union_le _ _).trans
    (add_le_add hup hlo))
  rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hbad; linarith
section SubspaceCorollaries
variable {m : Type*} [Fintype m] [DecidableEq m] [MeasurableSpace n] [DiscreteMeasurableSpace n]
  [Nonempty r] {Q : Matrix n r 𝕜} {Z : Matrix n m 𝕜}
/-- **Leverage-score subspace embedding theorem for a matrix `Z`**. -/
theorem probReal_leverageScore_subspaceEmbedding (hQ : Qᴴ * Q = 1)
    (hZQ : LinearMap.range Z.toEuclideanLin ≤ LinearMap.range Q.toEuclideanLin)
    {s : ℕ} (hs : 0 < s) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let p : n → ℝ := fun i ↦ (leverageScorePMF hQ i).toReal
    1 - 2 * (Fintype.card r : ℝ) * Real.exp (-(s : ℝ) * ε ^ 2 / (3 * (Fintype.card r : ℝ))) ≤
      (leverageScoreProductMeasure hQ s).real {ω : Fin s → n | ∀ x : EuclideanSpace 𝕜 m,
        (1 - ε) * ‖Z.toEuclideanLin x‖ ^ 2 ≤
          ‖(rowSubsampleSketch (𝕜 := 𝕜) p ω * Z).toEuclideanLin x‖ ^ 2 ∧
        ‖(rowSubsampleSketch (𝕜 := 𝕜) p ω * Z).toEuclideanLin x‖ ^ 2 ≤
          (1 + ε) * ‖Z.toEuclideanLin x‖ ^ 2} := by
  intro p
  refine (probReal_leverageScore_subspaceEmbedding_orthonormal hQ hs hε0 hε1).trans
    (measureReal_mono fun ω hω x ↦ ?_)
  rw [show (rowSubsampleSketch (𝕜 := 𝕜) p ω * Z).toEuclideanLin x =
    (rowSubsampleSketch (𝕜 := 𝕜) p ω).toEuclideanLin (Z.toEuclideanLin x) by
      simp [toEuclideanLin, toLpLin_mul_same]]; exact hω (Z.toEuclideanLin x) (hZQ ⟨x, rfl⟩)

/-- **Sample-complexity corollary for leverage-score subspace embeddings**. -/
theorem probReal_leverageScore_subspaceEmbedding_of_ge_log (hQ : Qᴴ * Q = 1)
    (hZQ : LinearMap.range Z.toEuclideanLin ≤ LinearMap.range Q.toEuclideanLin)
    {s : ℕ} (hs : 0 < s) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hs_log : 3 * ε⁻¹ ^ 2 * (Fintype.card r : ℝ) * Real.log (2 * (Fintype.card r : ℝ) / δ) ≤ s) :
    let p : n → ℝ := fun i ↦ (leverageScorePMF hQ i).toReal
    1 - δ ≤ (leverageScoreProductMeasure hQ s).real {ω : Fin s → n | ∀ x : EuclideanSpace 𝕜 m,
      (1 - ε) * ‖Z.toEuclideanLin x‖ ^ 2 ≤
        ‖(rowSubsampleSketch (𝕜 := 𝕜) p ω * Z).toEuclideanLin x‖ ^ 2 ∧
      ‖(rowSubsampleSketch (𝕜 := 𝕜) p ω * Z).toEuclideanLin x‖ ^ 2 ≤
        (1 + ε) * ‖Z.toEuclideanLin x‖ ^ 2} := by
  intro p; have hr : (0 : ℝ) < Fintype.card r := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (2 * (Fintype.card r : ℝ) / δ) ≤
      (s : ℝ) * ε ^ 2 / (3 * (Fintype.card r : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right hs_log
      (div_nonneg (sq_nonneg ε) (by positivity : (0 : ℝ) ≤ 3 * (Fintype.card r : ℝ)))
    rw [show 3 * ε⁻¹ ^ 2 * (Fintype.card r : ℝ) * Real.log (2 * (Fintype.card r : ℝ) / δ) *
      (ε ^ 2 / (3 * (Fintype.card r : ℝ))) = Real.log (2 * (Fintype.card r : ℝ) / δ) by
        field_simp [hε0.ne', hr.ne']] at hm; exact hm.trans_eq (by ring)
  have hexp : Real.exp (-(s : ℝ) * ε ^ 2 / (3 * (Fintype.card r : ℝ))) ≤
      δ / (2 * (Fintype.card r : ℝ)) := by
    rw [show -(s : ℝ) * ε ^ 2 / (3 * (Fintype.card r : ℝ)) =
      -((s : ℝ) * ε ^ 2 / (3 * (Fintype.card r : ℝ))) by ring]
    exact (Real.exp_le_exp.mpr (neg_le_neg hlog)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
  have hfail := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 2 * Fintype.card r)
  rw [show 2 * (Fintype.card r : ℝ) * (δ / (2 * (Fintype.card r : ℝ))) = δ by
    field_simp [hr.ne']] at hfail
  exact (sub_le_sub_left hfail 1).trans
    (probReal_leverageScore_subspaceEmbedding hQ hZQ hs hε0 hε1)
end SubspaceCorollaries
/-- **Deterministic residual norm-preservation corollary** for Ritz pairs `(μ, y)`. -/
theorem subspaceEmbedding_residual_norm_sq_bounds {s : Type*} [Fintype s]
    {S : Matrix s n 𝕜} {A : Matrix n n 𝕜} {X : Matrix n r 𝕜} {ε : ℝ}
    (hS : ∀ v ∈ LinearMap.range X.toEuclideanLin ⊔ LinearMap.range (A * X).toEuclideanLin,
      (1 - ε) * ‖v‖ ^ 2 ≤ ‖S.toEuclideanLin v‖ ^ 2 ∧ ‖S.toEuclideanLin v‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2)
    (μ : 𝕜) (y : EuclideanSpace 𝕜 r) :
    let x := X.toEuclideanLin y
    (1 - ε) * ‖A.toEuclideanLin x - μ • x‖ ^ 2 ≤
      ‖S.toEuclideanLin (A.toEuclideanLin x - μ • x)‖ ^ 2 ∧
    ‖S.toEuclideanLin (A.toEuclideanLin x - μ • x)‖ ^ 2 ≤
      (1 + ε) * ‖A.toEuclideanLin x - μ • x‖ ^ 2 := by
  intro x
  exact hS (A.toEuclideanLin x - μ • x) (Submodule.sub_mem _
    (Submodule.mem_sup_right ⟨y, by simp [x, toEuclideanLin, toLpLin_mul_same]⟩)
    (Submodule.mem_sup_left ⟨μ • y, by simp [x]⟩))
end SubspaceEmbedding
/-! ### 5. Concrete `Fin 2` Positive and Negative Witnesses -/
section Witnesses
variable {𝕜 : Type*} [RCLike 𝕜]
/-- Positive `Fin 2` witness for leverage scores and sampling weights of `I_2`. -/
theorem leverageScore_witness_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    let hQ : Qᴴ * Q = 1 := by rw [conjTranspose_one, Matrix.one_mul]
    (∀ i : Fin 2, leverageScore Q i = 1) ∧ (∑ i : Fin 2, leverageScore Q i = 2) ∧
      (∀ i : Fin 2, (leverageScorePMF hQ i).toReal = 1 / 2) := by
  intro Q hQ; refine ⟨fun i ↦ leverageScore_one i, by simp [Q], fun i ↦ ?_⟩
  rw [leverageScorePMF_toReal, leverageScore_one]; norm_num

/-- Positive `Fin 2` witness for leverage-score subspace embedding on `I_2` (`s = 48`). -/
theorem leverageScore_subspaceEmbedding_witness_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    let hQ : Qᴴ * Q = 1 := by rw [conjTranspose_one, Matrix.one_mul]
    let p : Fin 2 → ℝ := fun i ↦ (leverageScorePMF hQ i).toReal
    let b : ℝ := 1 - 2 * (Fintype.card (Fin 2) : ℝ) *
      Real.exp (-(48 : ℕ) * (1 / 2 : ℝ) ^ 2 / (3 * (Fintype.card (Fin 2) : ℝ)))
    0 < b ∧ b ≤ (leverageScoreProductMeasure hQ 48).real
      {ω : Fin 48 → Fin 2 | ∀ x : EuclideanSpace 𝕜 (Fin 2),
        (1 - (1 / 2 : ℝ)) * ‖Q.toEuclideanLin x‖ ^ 2 ≤
          ‖(rowSubsampleSketch (𝕜 := 𝕜) p ω * Q).toEuclideanLin x‖ ^ 2 ∧
        ‖(rowSubsampleSketch (𝕜 := 𝕜) p ω * Q).toEuclideanLin x‖ ^ 2 ≤
          (1 + (1 / 2 : ℝ)) * ‖Q.toEuclideanLin x‖ ^ 2} := by
  intro Q hQ p b
  refine ⟨?_, probReal_leverageScore_subspaceEmbedding hQ le_rfl (by omega)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)⟩
  dsimp only [b]
  rw [show -(48 : ℕ) * (1 / 2 : ℝ) ^ 2 / (3 * (Fintype.card (Fin 2) : ℝ)) = -2 by norm_num,
    Fintype.card_fin, Nat.cast_ofNat]
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have he2 : (4 : ℝ) < Real.exp 2 := by
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]; nlinarith
  linarith [show Real.exp (-2) < 1 / 4 by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) he2]

/-- Negative `Fin 2` witness: for `Z = I_2` and `s : ℕ`, `ℙ[∃ x ≠ 0, S Z x = 0] ≥ (1 / 2) ^ s`. -/
theorem probReal_leverageScore_exists_kernel_witness_fin_two (s : ℕ) :
    let Z : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    let hZ : Zᴴ * Z = 1 := by rw [conjTranspose_one, Matrix.one_mul]
    let p : Fin 2 → ℝ := fun i ↦ (leverageScorePMF hZ i).toReal
    0 < (1 / 2 : ℝ) ^ s ∧ (1 / 2 : ℝ) ^ s ≤ (leverageScoreProductMeasure hZ s).real
      {ω : Fin s → Fin 2 | ∃ x : EuclideanSpace 𝕜 (Fin 2), x ≠ 0 ∧
        (rowSubsampleSketch (𝕜 := 𝕜) p ω * Z).toEuclideanLin x = 0} := by
  intro Z hZ p; refine ⟨by positivity, ?_⟩; let ω₀ : Fin s → Fin 2 := fun _ ↦ 0
  have hmem : ω₀ ∈ {ω : Fin s → Fin 2 | ∃ x : EuclideanSpace 𝕜 (Fin 2), x ≠ 0 ∧
      (rowSubsampleSketch (𝕜 := 𝕜) p ω * Z).toEuclideanLin x = 0} :=
    ⟨EuclideanSpace.single (1 : Fin 2) (1 : 𝕜), fun h0 ↦ by
      simpa [EuclideanSpace.single] using congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v.ofLp 1) h0,
      by ext t; simp [Z, toEuclideanLin, toLpLin_apply, rowSubsampleSketch_apply, ω₀,
           EuclideanSpace.single]⟩
  have hsing : (leverageScoreProductMeasure hZ s).real {ω₀} = (1 / 2 : ℝ) ^ s := by
    rw [Measure.real, leverageScoreProductMeasure_def, Measure.pi_singleton]
    have he (t : Fin s) : (leverageScorePMF hZ).toMeasure {ω₀ t} = ENNReal.ofReal (1 / 2) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), leverageScorePMF_apply,
        leverageScore_one]; norm_num
    simp_rw [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact hsing.symm.le.trans (measureReal_mono (Set.singleton_subset_iff.mpr hmem))
end Witnesses
end Matrix
