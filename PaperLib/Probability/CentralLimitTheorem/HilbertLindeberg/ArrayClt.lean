module

public import PaperLib.Probability.CentralLimitTheorem.HilbertLindeberg.Condition
public import PaperLib.Probability.Distributions.HilbertGaussian

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration

/-!
# Hilbert-Space Triangular-Array Lindeberg Central Limit Theorem

In an infinite-dimensional separable real Hilbert space `H`, finite-dimensional Gaussian convergence
of coordinate projections along a `HilbertBasis` combined with convergence of row second-moment
traces `∑ m < k n, 𝔼‖X_{n,m}‖²` to `C.operatorTrace` closes the tightness gap and yields weak
convergence of row sums `∑ m ∈ Finset.range (k n), X n m ω` to
`ProbabilityTheory.hilbertGaussian 0 C`.

## Main declarations

* `ProbabilityTheory.tendstoInDistribution_hilbertGaussian_of_lindeberg`: triangular-array
  Hilbert-space Lindeberg central limit theorem under `ProbabilityTheory.IsHilbertLindebergArray`
  and row second-moment trace convergence.
* `ProbabilityTheory.tendstoInDistribution_of_hasLaw_hilbertGaussian_of_lindeberg`: `HasLaw` form
  for any target random variable `Z` distributed as `hilbertGaussian 0 C`.
* `ProbabilityTheory.tendstoInDistribution_hilbertGaussian_of_norm_lindeberg`: specialization
  under the norm Lindeberg tail condition.
* `ProbabilityTheory.tendstoInDistribution_norm_sq_hilbertGaussian`: continuous mapping corollary
  for squared norms `‖∑ m ∈ Finset.range (k n), X n m ω‖ ^ 2`.

## References

* Bruno Ebner, Daniel Hlubinka, *A goodness-of-fit test for the Zeta distribution with unknown
  parameter*, arXiv:2512.24128 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set BoundedContinuousFunction
open scoped ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace MatrixOrder

namespace ProbabilityTheory

section HilbertArrayClt

private lemma nullMeasurableSet_abs_inner_gt {H Ω₀ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {Z : Ω₀ → H} (hZ : AEStronglyMeasurable Z μ) (v : H) (ε : ℝ) :
    NullMeasurableSet {ω | ε < |⟪Z ω, v⟫_ℝ|} μ := by
  have hcont : Continuous fun x : H ↦ |⟪x, v⟫_ℝ| := by fun_prop
  exact (hcont.comp_aestronglyMeasurable hZ).aemeasurable.nullMeasurable measurableSet_Ioi

private lemma memLp_inner_const {H Ω₀ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω₀] {μ : Measure Ω₀} {Z : Ω₀ → H}
    (hZ : MemLp Z 2 μ) (v : H) : MemLp (fun ω ↦ ⟪Z ω, v⟫_ℝ) 2 μ := by
  have hrew : (fun ω ↦ ⟪Z ω, v⟫_ℝ) = ⇑(innerSL ℝ v) ∘ Z := by
    ext ω; exact real_inner_comm v (Z ω)
  rw [hrew]; exact (innerSL ℝ v).comp_memLp' hZ

private lemma abs_integral_sub_integral_le_lipschitz_sqrt {H Ω₀ : Type*} [NormedAddCommGroup H]
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {U V : Ω₀ → H} {f : H → ℝ}
    {C_f : ℝ} {L : ℝ≥0} (hU : MemLp U 2 P₀) (hV : MemLp V 2 P₀)
    (hf_bdd : ∀ x y : H, dist (f x) (f y) ≤ C_f) (hf_lip : LipschitzWith L f) :
    |∫ ω, f (U ω) ∂P₀ - ∫ ω, f (V ω) ∂P₀| ≤ (L : ℝ) * √(∫ ω, ‖U ω - V ω‖ ^ 2 ∂P₀) := by
  have hint_comp {W : Ω₀ → H} (hW : AEStronglyMeasurable W P₀) :
      Integrable (fun ω ↦ f (W ω)) P₀ :=
    Integrable.of_bound (hf_lip.continuous.comp_aestronglyMeasurable hW) (|f 0| + C_f)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        linarith [Real.dist_eq (f (W ω)) (f 0) ▸ hf_bdd (W ω) 0,
          abs_sub_abs_le_abs_sub (f (W ω)) (f 0)])
  have h_diff_int : Integrable (fun ω ↦ ‖U ω - V ω‖) P₀ := (hU.sub hV).norm.integrable one_le_two
  have h_sq_int : Integrable (fun ω ↦ ‖U ω - V ω‖ ^ 2) P₀ :=
    (memLp_two_iff_integrable_sq_norm (hU.sub hV).aestronglyMeasurable).mp (hU.sub hV)
  have hcs : ∫ ω, ‖U ω - V ω‖ ∂P₀ ≤ √(∫ ω, ‖U ω - V ω‖ ^ 2 ∂P₀) := by
    let E : ℝ := ∫ ω, ‖U ω - V ω‖ ∂P₀
    have h_var_nn : 0 ≤ ∫ ω, (‖U ω - V ω‖ - E) ^ 2 ∂P₀ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ ω, (‖U ω - V ω‖ - E) ^ 2 ∂P₀ = (∫ ω, ‖U ω - V ω‖ ^ 2 ∂P₀) - E ^ 2 := by
      have h1 : Integrable (fun ω ↦ ‖U ω - V ω‖ ^ 2 - 2 * E * ‖U ω - V ω‖) P₀ :=
        h_sq_int.sub (h_diff_int.const_mul (2 * E))
      rw [show (fun ω ↦ (‖U ω - V ω‖ - E) ^ 2) =
          fun ω ↦ ‖U ω - V ω‖ ^ 2 - 2 * E * ‖U ω - V ω‖ + E ^ 2 by ext; ring,
        integral_add h1 (integrable_const _), integral_sub h_sq_int (h_diff_int.const_mul _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      change (∫ ω, ‖U ω - V ω‖ ^ 2 ∂P₀) - 2 * E * E + E ^ 2 = _; ring
    rw [hexp] at h_var_nn; exact Real.le_sqrt_of_sq_le (by linarith)
  calc
    |∫ ω, f (U ω) ∂P₀ - ∫ ω, f (V ω) ∂P₀|
        = ‖∫ ω, (f (U ω) - f (V ω)) ∂P₀‖ := by
      rw [← integral_sub (hint_comp hU.aestronglyMeasurable) (hint_comp hV.aestronglyMeasurable),
        Real.norm_eq_abs]
    _ ≤ ∫ ω, ‖f (U ω) - f (V ω)‖ ∂P₀ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (L : ℝ) * ‖U ω - V ω‖ ∂P₀ := by
      refine integral_mono
        ((hint_comp hU.aestronglyMeasurable).sub (hint_comp hV.aestronglyMeasurable)).norm
        (h_diff_int.const_mul (L : ℝ)) fun ω ↦ ?_
      rw [Real.norm_eq_abs, ← Real.dist_eq, ← dist_eq_norm]; exact hf_lip.dist_le_mul (U ω) (V ω)
    _ = (L : ℝ) * ∫ ω, ‖U ω - V ω‖ ∂P₀ := integral_const_mul _ _
    _ ≤ (L : ℝ) * √(∫ ω, ‖U ω - V ω‖ ^ 2 ∂P₀) := mul_le_mul_of_nonneg_left hcs L.coe_nonneg

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma norm_sub_basisProj_sq (b : HilbertBasis ι ℝ H) (F : Finset ι) (x : H) :
    ‖x - ∑ i ∈ F, ⟪x, b i⟫_ℝ • b i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ F, ⟪x, b i⟫_ℝ ^ 2 := by
  let P : H := ∑ i ∈ F, ⟪x, b i⟫_ℝ • b i
  let Q : H := x - P
  have horth_j : ∀ j ∈ F, ⟪Q, b j⟫_ℝ = 0 := fun j hj ↦ by
    simp only [Q, P, inner_sub_left, sum_inner, inner_smul_left, RCLike.conj_to_real]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [b.orthonormal.2 hij])
      (fun h ↦ (h hj).elim)]
    simp [b.orthonormal.1 j]
  have horth : ⟪P, Q⟫_ℝ = 0 := by
    simp only [P, sum_inner, inner_smul_left, RCLike.conj_to_real]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have hq : ⟪b i, Q⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth_j i hi
      rw [hq, mul_zero]
  have hP_sq : ‖P‖ ^ 2 = ∑ i ∈ F, ⟪x, b i⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [P, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [b.orthonormal.2 hji.symm])
      (fun hnot ↦ (hnot hi).elim)]
    simp [b.orthonormal.1 i, sq]
  have hpyth := @norm_add_sq_real H _ _ P Q
  rw [show P + Q = x by simp [Q], horth, hP_sq] at hpyth; linarith

omit [SecondCountableTopology H] in
private lemma integral_norm_sq_sum_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {k₀ : ℕ} {Y : ℕ → Ω₀ → H} (hLp : ∀ m < k₀, MemLp (Y m) 2 P₀)
    (hindep : iIndepFun ((Finset.range k₀).restrict Y) P₀)
    (hmean : ∀ m < k₀, ∫ ω, Y m ω ∂P₀ = 0) :
    ∫ ω, ‖∑ m ∈ Finset.range k₀, Y m ω‖ ^ 2 ∂P₀ =
      ∑ m ∈ Finset.range k₀, ∫ ω, ‖Y m ω‖ ^ 2 ∂P₀ := by
  have hint_pair : ∀ m ∈ Finset.range k₀, ∀ m' ∈ Finset.range k₀,
      Integrable (fun ω ↦ ⟪Y m ω, Y m' ω⟫_ℝ) P₀ := fun m hm m' hm' ↦ by
    have hm_lp := hLp m (Finset.mem_range.mp hm)
    have hm'_lp := hLp m' (Finset.mem_range.mp hm')
    exact (hm_lp.norm.integrable_mul hm'_lp.norm).mono'
      (continuous_inner.comp_aestronglyMeasurable₂ hm_lp.aestronglyMeasurable
        hm'_lp.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs, Pi.mul_apply,
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
          abs_real_inner_le_norm (Y m ω) (Y m' ω))
  have hpt (ω : Ω₀) : ‖∑ m ∈ Finset.range k₀, Y m ω‖ ^ 2 =
      ∑ m ∈ Finset.range k₀, ∑ m' ∈ Finset.range k₀, ⟪Y m ω, Y m' ω⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun m _ ↦ inner_sum _ _ _
  simp_rw [hpt]
  rw [integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun m' hm' ↦ hint_pair m hm m' hm']
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_finsetSum _ fun m' hm' ↦ hint_pair m hm m' hm',
    Finset.sum_eq_single m (fun m' hm' hmm' ↦ ?_) (fun hnot ↦ (hnot hm).elim)]
  · exact integral_congr_ae (.of_forall fun ω ↦ real_inner_self_eq_norm_sq (Y m ω))
  · have hind : IndepFun (Y m) (Y m') P₀ :=
      hindep.indepFun (show (⟨m, hm⟩ : Finset.range k₀) ≠ ⟨m', hm'⟩ from fun h ↦
        hmm' (congrArg Subtype.val h).symm)
    rw [show (fun ω ↦ ⟪Y m ω, Y m' ω⟫_ℝ) = fun ω ↦ innerSL ℝ (Y m ω) (Y m' ω) from rfl,
      hind.integral_bilin ((hLp m (Finset.mem_range.mp hm)).integrable one_le_two)
        ((hLp m' (Finset.mem_range.mp hm')).integrable one_le_two) (innerSL ℝ),
      innerSL_apply_apply, hmean m (Finset.mem_range.mp hm), inner_zero_left]

omit [SecondCountableTopology H] in
private lemma integral_inner_sum_sq_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {k₀ : ℕ} {Y : ℕ → Ω₀ → H} (v : H)
    (hLp : ∀ m < k₀, MemLp (Y m) 2 P₀) (hindep : iIndepFun ((Finset.range k₀).restrict Y) P₀)
    (hmean : ∀ m < k₀, ∫ ω, Y m ω ∂P₀ = 0) :
    ∫ ω, ⟪∑ m ∈ Finset.range k₀, Y m ω, v⟫_ℝ ^ 2 ∂P₀ =
      ∑ m ∈ Finset.range k₀, ∫ ω, ⟪Y m ω, v⟫_ℝ ^ 2 ∂P₀ := by
  let Z : ℕ → Ω₀ → ℝ := fun m ω ↦ ⟪Y m ω, v⟫_ℝ
  have hZ_lp : ∀ m < k₀, MemLp (Z m) 2 P₀ := fun m hm ↦ memLp_inner_const (hLp m hm) v
  have hZ_indep : iIndepFun ((Finset.range k₀).restrict Z) P₀ :=
    hindep.comp (fun _ x ↦ ⟪x, v⟫_ℝ) fun _ ↦ (continuous_id.inner continuous_const).measurable
  have hZ_mean : ∀ m < k₀, ∫ ω, Z m ω ∂P₀ = 0 := fun m hm ↦ by
    have hrew : ∀ ω, Z m ω = (innerSL ℝ v) (Y m ω) := fun ω ↦ real_inner_comm v (Y m ω)
    simp_rw [hrew]
    rw [(innerSL ℝ v).integral_comp_comm ((hLp m hm).integrable one_le_two), hmean m hm, map_zero]
  simpa only [sum_inner, Real.norm_eq_abs, sq_abs] using
    integral_norm_sq_sum_eq hZ_lp hZ_indep hZ_mean

private lemma integral_norm_sub_basisProj_sq_hilbertGaussian (b : HilbertBasis ι ℝ H)
    {C : H →L[ℝ] H} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (F : Finset ι) :
    ∫ z : H, ‖z - ∑ i ∈ F, ⟪z, b i⟫_ℝ • b i‖ ^ 2 ∂(hilbertGaussian (0 : H) C) =
      C.operatorTrace - ∑ i ∈ F, ⟪C (b i), b i⟫_ℝ := by
  let μ : Measure H := hilbertGaussian (0 : H) C
  have hμ_lp : MemLp (id : H → H) 2 μ := IsGaussian.memLp_two_id (μ := μ)
  have hμ_trace : ∫ z : H, ‖z‖ ^ 2 ∂μ = C.operatorTrace := by
    have hcov_eq : centeredCovarianceOperator μ = C :=
      centeredCovarianceOperator_hilbertGaussian (0 : H) hC_pos hC_tc
    have hmean_eq : ∫ x : H, x ∂μ = 0 := integral_hilbertGaussian (0 : H) C
    have htr := (operatorTrace_centeredCovarianceOperator (μ := μ) hμ_lp).symm
    simpa only [hcov_eq, hmean_eq, id_eq, sub_zero] using htr
  simp_rw [norm_sub_basisProj_sq b F]
  have hnorm_sq_int : Integrable (fun z : H ↦ ‖z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hμ_lp.aestronglyMeasurable).mp hμ_lp
  have hcoord_sq_int (i : ι) : Integrable (fun z : H ↦ ⟪z, b i⟫_ℝ ^ 2) μ :=
    (memLp_inner_const hμ_lp (b i)).integrable_sq
  rw [integral_sub hnorm_sq_int (integrable_finsetSum F fun i _ ↦ hcoord_sq_int i),
    hμ_trace, integral_finsetSum F fun i _ ↦ hcoord_sq_int i]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← centeredCovarianceOperator_hilbertGaussian (0 : H) hC_pos hC_tc,
    inner_centeredCovarianceOperator_eq_integral hμ_lp, integral_id_hilbertGaussian (0 : H) C]
  simp_rw [sub_zero, sq]

private lemma tendstoInDistribution_basisProjCLM_sum {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {b : HilbertBasis ι ℝ H} {X : (n : ℕ) → ℕ → Ω n → H} {k : ℕ → ℕ} {C : H →L[ℝ] H}
    (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ m < k n, ∫ ω, X n m ω ∂P n = 0) (hlind : IsHilbertLindebergArray b X k P)
    (hcov : ∀ i j : ι, Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω, ⟪X n m ω, b i⟫_ℝ * ⟪X n m ω, b j⟫_ℝ ∂P n) atTop (𝓝 ⟪C (b i), b j⟫_ℝ))
    (F : Finset ι) :
    TendstoInDistribution (fun n ω ↦ ∑ i ∈ F, ⟪∑ m ∈ Finset.range (k n), X n m ω, b i⟫_ℝ • b i)
      atTop (fun z : H ↦ ∑ i ∈ F, ⟪z, b i⟫_ℝ • b i) P (hilbertGaussian 0 C) := by
  classical
  let π : H →L[ℝ] EuclideanSpace ℝ F :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : F ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : F ↦ innerSL ℝ (b i.val))
  let ι_F : EuclideanSpace ℝ F →L[ℝ] H :=
    ∑ i : F, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (b i.val)
  have hπ_apply (x : H) (i : F) : π x i = ⟪x, b i.val⟫_ℝ := by simp [π, real_inner_comm]
  have hι_apply (v : EuclideanSpace ℝ F) : ι_F v = ∑ i : F, v i • b i.val := by
    simp [ι_F, sum_apply]
  have hι_π (x : H) : ι_F (π x) = ∑ i ∈ F, ⟪x, b i⟫_ℝ • b i := by
    rw [hι_apply]
    simpa only [hπ_apply] using Finset.sum_coe_sort F (fun i ↦ ⟪x, b i⟫_ℝ • b i)
  let S_F : Matrix F F ℝ := Matrix.of fun i j ↦ ⟪C (b i.val), b j.val⟫_ℝ
  have hS_F : S_F.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
    · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, S_F, Matrix.of_apply]
      rw [real_inner_comm (b i.val) (C (b j.val))]
      exact (hC_pos.isSymmetric (b i.val) (b j.val)).symm
    · have hquad : star v ⬝ᵥ S_F.mulVec v =
          ⟪C (∑ i : F, v i • b i.val), ∑ j : F, v j • b j.val⟫_ℝ := by
        simp only [star_trivial, dotProduct, map_sum, map_smul, sum_inner, inner_sum,
          real_inner_smul_left, real_inner_smul_right, Matrix.mulVec, S_F, Matrix.of_apply,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hquad]; simpa using hC_pos.re_inner_nonneg_left (∑ i : F, v i • b i.val)
  have hmap_eq : (hilbertGaussian (0 : H) C).map π = multivariateGaussian 0 S_F := by
    apply Measure.ext_of_charFun; ext u
    have hinner_π (z : H) : ⟪π z, u⟫_ℝ = ⟪z, ι_F u⟫_ℝ := by
      rw [PiLp.inner_apply, hι_apply, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial, hπ_apply, real_inner_smul_right]
    have hC_quad : ⟪C (ι_F u), ι_F u⟫_ℝ = u.ofLp ⬝ᵥ S_F.mulVec u.ofLp := by
      rw [hι_apply, map_sum, sum_inner, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_smul, inner_sum, real_inner_smul_left, real_inner_smul_right, Matrix.mulVec,
        dotProduct, S_F, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [charFun_apply, integral_map π.measurable.aemeasurable (by fun_prop)]
    simp_rw [hinner_π]
    rw [← charFun_apply, charFun_hilbertGaussian 0 hC_pos hC_tc, inner_zero_right,
      Complex.ofReal_zero, zero_mul, zero_sub, charFun_multivariateGaussian hS_F, inner_zero_right,
      Complex.ofReal_zero, zero_mul, zero_sub, hC_quad]
  let X_F : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ F := fun n m ω ↦ π (X n m ω)
  have hX_F_lp : ∀ n, ∀ m < k n, MemLp (X_F n m) 2 (P n) := fun n m hm ↦
    π.comp_memLp' (hlind.memLp n hm)
  have hX_F_indep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X_F n)) (P n) := fun n ↦
    (hindep n).comp (fun _ ↦ π) fun _ ↦ π.measurable
  have hX_F_mean : ∀ n, ∀ m < k n, ∫ ω, X_F n m ω ∂P n = 0 := fun n m hm ↦ by
    change ∫ ω, π (X n m ω) ∂P n = 0
    rw [π.integral_comp_comm ((hlind.memLp n hm).integrable one_le_two), hmean n m hm, map_zero]
  have hX_F_lind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω in {ω | ε < ‖X_F n m ω‖}, ‖X_F n m ω‖ ^ 2 ∂P n) atTop (𝓝 0) := by
    intro ε hε
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simp [X_F, EuclideanSpace.norm_sq_eq]
    · let δ : ℝ := ε / √(F.card : ℝ)
      have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
      have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hFpos)
      have hdom : Tendsto (fun n ↦ (F.card : ℝ) * ∑ i ∈ F, ∑ m ∈ Finset.range (k n),
          ∫ ω in {ω | δ < |⟪X n m ω, b i⟫_ℝ|}, ⟪X n m ω, b i⟫_ℝ ^ 2 ∂P n) atTop (𝓝 0) := by
        simpa using (tendsto_finsetSum F fun i _ ↦
          hlind.tendsto_sum_setIntegral i hδ).const_mul (F.card : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun n ↦ ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hmk : m < k n := Finset.mem_range.mp hm
      have hXF_sq : Integrable (fun ω ↦ ‖X_F n m ω‖ ^ 2) (P n) :=
        (memLp_two_iff_integrable_sq_norm (hX_F_lp n m hmk).aestronglyMeasurable).mp
          (hX_F_lp n m hmk)
      have hcoord_sq (i : ι) : Integrable (fun ω ↦ ⟪X n m ω, b i⟫_ℝ ^ 2) (P n) :=
        (hlind.memLp_inner i n hmk).integrable_sq
      have hnorm_sum (ω : Ω n) : ‖X_F n m ω‖ ^ 2 = ∑ i ∈ F, ⟪X n m ω, b i⟫_ℝ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp only [X_F, hπ_apply]
        exact Finset.sum_coe_sort F (fun i ↦ ⟪X n m ω, b i⟫_ℝ ^ 2)
      have hpt (ω : Ω n) :
          {ω' | ε < ‖X_F n m ω'‖}.indicator (fun ω' ↦ ‖X_F n m ω'‖ ^ 2) ω ≤
            (F.card : ℝ) * ∑ i ∈ F,
              {ω' | δ < |⟪X n m ω', b i⟫_ℝ|}.indicator (fun ω' ↦ ⟪X n m ω', b i⟫_ℝ ^ 2) ω := by
        by_cases hω : ε < ‖X_F n m ω‖
        · rw [Set.indicator_of_mem hω]
          have hsq_lt : ε ^ 2 < ∑ i ∈ F, ⟪X n m ω, b i⟫_ℝ ^ 2 :=
            (hnorm_sum ω) ▸ pow_lt_pow_left₀ hω hε.le two_ne_zero
          obtain ⟨i₀, hi₀, hi₀_max⟩ :=
            Finset.exists_max_image F (fun i ↦ ⟪X n m ω, b i⟫_ℝ ^ 2) hFne
          have hle_max : ∑ i ∈ F, ⟪X n m ω, b i⟫_ℝ ^ 2 ≤
              (F.card : ℝ) * ⟪X n m ω, b i₀⟫_ℝ ^ 2 := by
            simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul F (fun i ↦ ⟪X n m ω, b i⟫_ℝ ^ 2)
              (⟪X n m ω, b i₀⟫_ℝ ^ 2) (fun i hi ↦ hi₀_max i hi)
          have hδ_lt : δ < |⟪X n m ω, b i₀⟫_ℝ| := by
            have hlt_sq : δ ^ 2 < |⟪X n m ω, b i₀⟫_ℝ| ^ 2 := by
              rw [sq_abs, show δ ^ 2 = ε ^ 2 / (F.card : ℝ) by
                dsimp only [δ]; rw [div_pow, Real.sq_sqrt hFpos.le]]
              exact (div_lt_iff₀' hFpos).mpr (hsq_lt.trans_le hle_max)
            exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) hlt_sq
          have hsingle := Finset.single_le_sum (f := fun i ↦
              {ω' | δ < |⟪X n m ω', b i⟫_ℝ|}.indicator (fun ω' ↦ ⟪X n m ω', b i⟫_ℝ ^ 2) ω)
            (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) hi₀
          rw [Set.indicator_of_mem hδ_lt] at hsingle
          exact (hnorm_sum ω ▸ hle_max).trans (mul_le_mul_of_nonneg_left hsingle hFpos.le)
        · rw [Set.indicator_of_notMem hω]
          exact mul_nonneg hFpos.le
            (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
      have hmeas_norm : NullMeasurableSet {ω | ε < ‖X_F n m ω‖} (P n) :=
        (continuous_norm.measurable.comp_aemeasurable
          (hX_F_lp n m hmk).aemeasurable).nullMeasurable measurableSet_Ioi
      have hint_rhs : Integrable (fun ω ↦ (F.card : ℝ) * ∑ i ∈ F,
          {ω' | δ < |⟪X n m ω', b i⟫_ℝ|}.indicator (fun ω' ↦ ⟪X n m ω', b i⟫_ℝ ^ 2) ω)
          (P n) :=
        (integrable_finsetSum F fun i _ ↦ (hcoord_sq i).integrableOn.integrable_indicator₀
          (nullMeasurableSet_abs_inner_gt (hlind.memLp n hmk).aestronglyMeasurable (b i)
            δ)).const_mul _
      rw [← integral_indicator₀ hmeas_norm]
      refine (integral_mono (hXF_sq.integrableOn.integrable_indicator₀ hmeas_norm)
        hint_rhs hpt).trans_eq ?_
      rw [integral_const_mul, integral_finsetSum F fun i _ ↦
        (hcoord_sq i).integrableOn.integrable_indicator₀
          (nullMeasurableSet_abs_inner_gt (hlind.memLp n hmk).aestronglyMeasurable (b i) δ),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_indicator₀
          (nullMeasurableSet_abs_inner_gt (hlind.memLp n hmk).aestronglyMeasurable (b i) δ)]
  have hmv := tendstoInDistribution_sum_multivariateGaussian_of_lindeberg hS_F hX_F_lp hX_F_indep
    hX_F_mean hX_F_lind (fun a c ↦ by simpa [X_F, hπ_apply, S_F] using hcov a.val c.val)
    (HasLaw.id (μ := multivariateGaussian 0 S_F))
  have hlim_eq : ((hilbertGaussian (0 : H) C).map π).toProbabilityMeasure =
      ((multivariateGaussian 0 S_F).map id).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (hmap_eq.trans Measure.map_id.symm)
  have hmv_map : TendstoInDistribution (fun n ω ↦ ∑ m ∈ Finset.range (k n), X_F n m ω)
      atTop π P (hilbertGaussian 0 C) :=
    ⟨hmv.forall_aemeasurable, π.measurable.aemeasurable, hlim_eq ▸ hmv.tendsto⟩
  refine (hmv_map.continuous_comp ι_F.continuous).congr
    (fun _ ↦ ae_of_all _ fun _ ↦ by simp only [Function.comp_apply, X_F, ← map_sum, hι_π])
    (ae_of_all _ fun _ ↦ by simp only [Function.comp_apply, hι_π])

/-- **Hilbert-space triangular-array Lindeberg central limit theorem**: if `X` is a row-wise
mutually independent, centered triangular array in a separable real Hilbert space `H` satisfying
`ProbabilityTheory.IsHilbertLindebergArray b X k P`, whose coordinatewise second-moment sums
converge to `⟪C (b i), b j⟫_ℝ` for a positive trace-class operator `C : H →L[ℝ] H`, and whose
total row second moments `∑ m < k n, ∫ ω, ‖X n m ω‖ ^ 2 ∂P n` converge to `C.operatorTrace`,
then `∑ m ∈ Finset.range (k n), X n m ω` converges in distribution to `hilbertGaussian 0 C`. -/
theorem tendstoInDistribution_hilbertGaussian_of_lindeberg
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {b : HilbertBasis ι ℝ H} {X : (n : ℕ) → ℕ → Ω n → H} {k : ℕ → ℕ}
    {C : H →L[ℝ] H} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ m < k n, ∫ ω, X n m ω ∂P n = 0)
    (hlind : IsHilbertLindebergArray b X k P)
    (hcov : ∀ i j : ι, Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω, ⟪X n m ω, b i⟫_ℝ * ⟪X n m ω, b j⟫_ℝ ∂P n) atTop (𝓝 ⟪C (b i), b j⟫_ℝ))
    (htrace : Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω, ‖X n m ω‖ ^ 2 ∂P n) atTop (𝓝 C.operatorTrace)) :
    TendstoInDistribution (fun n ω ↦ ∑ m ∈ Finset.range (k n), X n m ω)
      atTop (id : H → H) P (hilbertGaussian 0 C) := by
  let S : (n : ℕ) → Ω n → H := fun n ω ↦ ∑ m ∈ Finset.range (k n), X n m ω
  have hS_lp (n : ℕ) : MemLp (S n) 2 (P n) :=
    memLp_finsetSum (Finset.range (k n)) fun m hm ↦ hlind.memLp n (Finset.mem_range.mp hm)
  let μ : Measure H := hilbertGaussian 0 C
  have hμ_lp : MemLp (id : H → H) 2 μ := IsGaussian.memLp_two_id (μ := μ)
  have hC_sum : Summable fun i : ι ↦ ⟪C (b i), b i⟫_ℝ :=
    .of_norm <| (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hC_tc b).congr
      fun i ↦ by rw [real_inner_comm (b i)]
  have hC_tsum : (∑' i : ι, ⟪C (b i), b i⟫_ℝ) = C.operatorTrace := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hC_tc b]
    exact tsum_congr fun i ↦ real_inner_comm (b i) (C (b i))
  have hhasSum : HasSum (fun i : ι ↦ ⟪C (b i), b i⟫_ℝ) C.operatorTrace := hC_tsum ▸ hC_sum.hasSum
  rw [HasSum, SummationFilter.unconditional_filter] at hhasSum
  refine ⟨fun n ↦ (hS_lp n).aemeasurable, aemeasurable_id,
    tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro f ⟨C_f, hf_bdd⟩ ⟨L, hf_lip⟩
  simp only [Measure.map_id, Measure.coe_toProbabilityMeasure]
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := (ε / (4 * ((L : ℝ) + 1))) ^ 2
  have hδ : 0 < δ := by positivity
  have hL_sqrt : (L : ℝ) * √δ < ε / 4 := by
    rw [Real.sqrt_sq (by positivity : 0 ≤ ε / (4 * ((L : ℝ) + 1)))]
    calc (L : ℝ) * (ε / (4 * ((L : ℝ) + 1)))
        < ((L : ℝ) + 1) * (ε / (4 * ((L : ℝ) + 1))) := by gcongr; linarith
      _ = ε / 4 := by field_simp
  have htail_lim : Tendsto (fun F : Finset ι ↦ C.operatorTrace - ∑ i ∈ F, ⟪C (b i), b i⟫_ℝ)
      atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := C.operatorTrace)).sub hhasSum
  obtain ⟨F, hF_lt⟩ := (htail_lim.eventually (gt_mem_nhds (half_pos hδ))).exists
  let P_F : H →L[ℝ] H := ∑ i ∈ F, (innerSL ℝ (b i)).smulRight (b i)
  have hPF_apply (x : H) : P_F x = ∑ i ∈ F, ⟪x, b i⟫_ℝ • b i := by
    simp [P_F, sum_apply, real_inner_comm]
  have hrem_μ : ∫ z : H, ‖z - P_F z‖ ^ 2 ∂μ = C.operatorTrace - ∑ i ∈ F, ⟪C (b i), b i⟫_ℝ := by
    simpa only [hPF_apply] using integral_norm_sub_basisProj_sq_hilbertGaussian b hC_pos hC_tc F
  have hproj_dist := tendstoInDistribution_basisProjCLM_sum hC_pos hC_tc hindep hmean hlind hcov F
  have hproj_int : Tendsto (fun n ↦ ∫ ω, f (P_F (S n ω)) ∂P n) atTop
      (𝓝 (∫ z, f (P_F z) ∂μ)) := by
    have hrew_n (n : ℕ) : (fun ω ↦ ∑ i ∈ F, ⟪∑ m ∈ Finset.range (k n), X n m ω, b i⟫_ℝ • b i) =
        fun ω ↦ P_F (S n ω) := funext fun ω ↦ (hPF_apply (S n ω)).symm
    have hrew_μ : (fun z : H ↦ ∑ i ∈ F, ⟪z, b i⟫_ℝ • b i) = fun z ↦ P_F z :=
      funext fun z ↦ (hPF_apply z).symm
    have ht := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hproj_dist.tendsto) f
      ⟨C_f, hf_bdd⟩ ⟨L, hf_lip⟩
    simp only [hrew_n, hrew_μ, Measure.coe_toProbabilityMeasure] at ht
    have hμ_map : ∫ x, f x ∂(μ.map fun z ↦ P_F z) = ∫ z, f (P_F z) ∂μ :=
      integral_map P_F.measurable.aemeasurable hf_lip.continuous.aestronglyMeasurable
    rw [hμ_map] at ht
    refine ht.congr' (.of_forall fun n ↦ ?_)
    exact integral_map (P_F.measurable.comp_aemeasurable (hS_lp n).aemeasurable)
      hf_lip.continuous.aestronglyMeasurable
  have hSn_rem_lim : Tendsto (fun n ↦ ∫ ω, ‖S n ω - P_F (S n ω)‖ ^ 2 ∂P n) atTop
      (𝓝 (C.operatorTrace - ∑ i ∈ F, ⟪C (b i), b i⟫_ℝ)) := by
    have hrem_eq (n : ℕ) : ∫ ω, ‖S n ω - P_F (S n ω)‖ ^ 2 ∂P n =
        (∑ m ∈ Finset.range (k n), ∫ ω, ‖X n m ω‖ ^ 2 ∂P n) -
          ∑ i ∈ F, ∑ m ∈ Finset.range (k n), ∫ ω, ⟪X n m ω, b i⟫_ℝ ^ 2 ∂P n := by
      simp_rw [hPF_apply, norm_sub_basisProj_sq b F]
      have hSn_sq : Integrable (fun ω ↦ ‖S n ω‖ ^ 2) (P n) :=
        (memLp_two_iff_integrable_sq_norm (hS_lp n).aestronglyMeasurable).mp (hS_lp n)
      have hcoord_sq (i : ι) : Integrable (fun ω ↦ ⟪S n ω, b i⟫_ℝ ^ 2) (P n) :=
        (memLp_inner_const (hS_lp n) (b i)).integrable_sq
      rw [integral_sub hSn_sq (integrable_finsetSum F fun i _ ↦ hcoord_sq i),
        integral_finsetSum F fun i _ ↦ hcoord_sq i,
        integral_norm_sq_sum_eq (fun m hm ↦ hlind.memLp n hm) (hindep n) (hmean n)]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact integral_inner_sum_sq_eq (b i) (fun m hm ↦ hlind.memLp n hm) (hindep n) (hmean n)
    simp_rw [hrem_eq]
    refine htrace.sub (tendsto_finsetSum F fun i _ ↦ ?_)
    simpa only [sq] using hcov i i
  have hterm3 : |∫ z, f (P_F z) ∂μ - ∫ z, f z ∂μ| < ε / 4 := by
    have hle := abs_integral_sub_integral_le_lipschitz_sqrt (P_F.comp_memLp' hμ_lp) hμ_lp
      hf_bdd hf_lip
    change |∫ z, f (P_F z) ∂μ - ∫ z, f z ∂μ| ≤ (L : ℝ) * √(∫ z, ‖P_F z - z‖ ^ 2 ∂μ) at hle
    have hrev : ∫ z : H, ‖P_F z - z‖ ^ 2 ∂μ = ∫ z : H, ‖z - P_F z‖ ^ 2 ∂μ :=
      integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev])
    rw [hrev, hrem_μ] at hle
    exact hle.trans_lt ((mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hF_lt.le.trans (half_le_self hδ.le))) L.coe_nonneg).trans_lt hL_sqrt)
  filter_upwards [hSn_rem_lim.eventually (gt_mem_nhds (hF_lt.trans (half_lt_self hδ))),
    (Metric.tendsto_nhds.mp hproj_int) (ε / 4) (by positivity)] with n hn_rem hn_proj
  have hterm1 : |∫ ω, f (S n ω) ∂P n - ∫ ω, f (P_F (S n ω)) ∂P n| < ε / 4 :=
    (abs_integral_sub_integral_le_lipschitz_sqrt (hS_lp n) (P_F.comp_memLp' (hS_lp n)) hf_bdd
      hf_lip).trans_lt ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn_rem.le)
        L.coe_nonneg).trans_lt hL_sqrt)
  rw [integral_map (hS_lp n).aemeasurable hf_lip.continuous.aestronglyMeasurable]
  simp only [Real.dist_eq] at hn_proj ⊢
  have htri1 := abs_sub_le (∫ ω, f (S n ω) ∂P n) (∫ ω, f (P_F (S n ω)) ∂P n) (∫ z, f z ∂μ)
  have htri2 := abs_sub_le (∫ ω, f (P_F (S n ω)) ∂P n) (∫ z, f (P_F z) ∂μ) (∫ z, f z ∂μ)
  linarith

/-- **`HasLaw` form of the Hilbert-space triangular-array Lindeberg central limit theorem**: if
`Z : Ω' → H` has law `hilbertGaussian 0 C`, then under the hypotheses of
`ProbabilityTheory.tendstoInDistribution_hilbertGaussian_of_lindeberg`, the row sums
`∑ m ∈ Finset.range (k n), X n m ω` converge in distribution to `Z`. -/
theorem tendstoInDistribution_of_hasLaw_hilbertGaussian_of_lindeberg
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {b : HilbertBasis ι ℝ H} {X : (n : ℕ) → ℕ → Ω n → H} {k : ℕ → ℕ}
    {C : H →L[ℝ] H} {Z : Ω' → H} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ m < k n, ∫ ω, X n m ω ∂P n = 0) (hlind : IsHilbertLindebergArray b X k P)
    (hcov : ∀ i j : ι, Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω, ⟪X n m ω, b i⟫_ℝ * ⟪X n m ω, b j⟫_ℝ ∂P n) atTop (𝓝 ⟪C (b i), b j⟫_ℝ))
    (htrace : Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω, ‖X n m ω‖ ^ 2 ∂P n) atTop (𝓝 C.operatorTrace))
    (hZ : HasLaw Z (hilbertGaussian 0 C) P') :
    TendstoInDistribution (fun n ω ↦ ∑ m ∈ Finset.range (k n), X n m ω) atTop Z P P' := by
  have hclt := tendstoInDistribution_hilbertGaussian_of_lindeberg hC_pos hC_tc hindep hmean hlind
    hcov htrace
  refine ⟨hclt.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have hpm : ((hilbertGaussian (0 : H) C).map id).toProbabilityMeasure =
      (P'.map Z).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_id.trans hZ.map_eq.symm)
  exact hpm ▸ hclt.tendsto

/-- **Norm-Lindeberg Hilbert-space central limit theorem**: under the norm Lindeberg condition
`∑ m < k n, ∫ in {ω | ε < ‖X n m ω‖}, ‖X n m ω‖ ^ 2 ∂P n → 0`, together with row-wise
independence, zero means, `L²` integrability, coordinatewise covariance convergence, and total
variance convergence to `C.operatorTrace`, the row sums converge in distribution to
`hilbertGaussian 0 C`. -/
theorem tendstoInDistribution_hilbertGaussian_of_norm_lindeberg
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {b : HilbertBasis ι ℝ H} {X : (n : ℕ) → ℕ → Ω n → H} {k : ℕ → ℕ}
    {C : H →L[ℝ] H} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hLp : ∀ n, ∀ m < k n, MemLp (X n m) 2 (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ m < k n, ∫ ω, X n m ω ∂P n = 0)
    (hlind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
        ∫ ω in {ω | ε < ‖X n m ω‖}, ‖X n m ω‖ ^ 2 ∂P n) atTop (𝓝 0))
    (hcov : ∀ i j : ι, Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω, ⟪X n m ω, b i⟫_ℝ * ⟪X n m ω, b j⟫_ℝ ∂P n) atTop (𝓝 ⟪C (b i), b j⟫_ℝ))
    (htrace : Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω, ‖X n m ω‖ ^ 2 ∂P n) atTop (𝓝 C.operatorTrace)) :
    TendstoInDistribution (fun n ω ↦ ∑ m ∈ Finset.range (k n), X n m ω)
      atTop (id : H → H) P (hilbertGaussian 0 C) :=
  tendstoInDistribution_hilbertGaussian_of_lindeberg hC_pos hC_tc hindep hmean
    (isHilbertLindebergArray_of_norm b hLp hlind) hcov htrace

/-- **Continuous mapping corollary for squared norms**: under the hypotheses of
`ProbabilityTheory.tendstoInDistribution_hilbertGaussian_of_lindeberg`, the squared norms
`‖∑ m ∈ Finset.range (k n), X n m ω‖ ^ 2` converge in distribution to `z ↦ ‖z‖ ^ 2` under
`hilbertGaussian 0 C`. -/
theorem tendstoInDistribution_norm_sq_hilbertGaussian
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {b : HilbertBasis ι ℝ H} {X : (n : ℕ) → ℕ → Ω n → H} {k : ℕ → ℕ}
    {C : H →L[ℝ] H} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ m < k n, ∫ ω, X n m ω ∂P n = 0) (hlind : IsHilbertLindebergArray b X k P)
    (hcov : ∀ i j : ι, Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω, ⟪X n m ω, b i⟫_ℝ * ⟪X n m ω, b j⟫_ℝ ∂P n) atTop (𝓝 ⟪C (b i), b j⟫_ℝ))
    (htrace : Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω, ‖X n m ω‖ ^ 2 ∂P n) atTop (𝓝 C.operatorTrace)) :
    TendstoInDistribution (fun n ω ↦ ‖∑ m ∈ Finset.range (k n), X n m ω‖ ^ 2)
      atTop (fun z : H ↦ ‖z‖ ^ 2) P (hilbertGaussian 0 C) :=
  (tendstoInDistribution_hilbertGaussian_of_lindeberg hC_pos hC_tc hindep hmean hlind
    hcov htrace).continuous_comp (continuous_norm.pow 2)

end HilbertArrayClt

end ProbabilityTheory
