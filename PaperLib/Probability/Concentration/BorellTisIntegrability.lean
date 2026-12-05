module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.Bases

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Borell–TIS Inequality for Gaussian Processes

This module proves the Borell–TIS (Borell–Tsirelson–Ibragimov–Sudakov) concentration inequality
for suprema of real-valued Gaussian processes under standard Lean axioms (Adler & Taylor, *Random
Fields and Geometry*, 2009, Theorem 2.1.1):

1. **Finite-index Borell–TIS**: for a nonempty finite family `X : ι → Ω → ℝ` with joint Gaussian
   law (`HasGaussianLaw (fun ω i ↦ X i ω) P`, in particular `IsGaussianProcess X P`) and
   `Var[X i; P] ≤ σ ^ 2` (`0 ≤ σ`), `ω ↦ ⨆ i, X i ω` is integrable and satisfies upper and lower
   Gaussian tail bounds with variance proxy `σ ^ 2`.
2. **Countable-index Borell–TIS**: for a countable nonempty index type `ι` and Gaussian process
   `Q : ι → Ω → ℝ` whose sample paths are `P`-almost surely bounded above with
   `Var[Q i; P] ≤ σ ^ 2`, monotone exhaustion combined with median lower-tail concentration proves
   `Integrable (fun ω ↦ ⨆ i, Q i ω) P` and closed (`≤`) and strict (`<`) upper-tail bounds.
3. **Separable continuous Borell–TIS**: for a Gaussian process `Q : D → Ω → ℝ` on a nonempty
   separable space `D` with `P`-almost surely continuous bounded-above paths, reducing along
   `TopologicalSpace.denseSeq D` establishes integrability and Borell–TIS tail bounds for
   `sSup (Set.range (Q · ω))`.
4. **Two-coordinate standard Gaussian witness**: `ProbabilityTheory.borellTis_twoCoord_witness`
   verifies `X i z = z i` on `EuclideanSpace ℝ (Fin 2)` under `stdGaussian` with exact mean
   maximum `1 / √π` and Borell–TIS tail `exp (-ε ^ 2 / 2)`.

## Main declarations

* `ProbabilityTheory.integrable_iSup_of_hasGaussianLaw`,
  `ProbabilityTheory.measureReal_iSup_sub_integral_ge_le_of_hasGaussianLaw`,
  `ProbabilityTheory.measureReal_integral_sub_iSup_ge_le_of_hasGaussianLaw`.
* `ProbabilityTheory.integrable_iSup_of_isGaussianProcess_of_finite`,
  `ProbabilityTheory.measureReal_iSup_sub_integral_ge_le_of_isGaussianProcess_of_finite`.
* `ProbabilityTheory.integrable_iSup_of_isGaussianProcess_of_countable`,
  `ProbabilityTheory.measureReal_iSup_sub_integral_gt_le_of_isGaussianProcess`,
  `ProbabilityTheory.measureReal_iSup_sub_integral_ge_le_of_isGaussianProcess`.
* `ProbabilityTheory.integrable_sSup_image_of_isGaussianProcess_of_continuous`,
  `ProbabilityTheory.measureReal_sSup_image_gt_le_of_isGaussianProcess_of_continuous`,
  `ProbabilityTheory.measureReal_sSup_image_ge_le_of_isGaussianProcess_of_continuous`.
* `ProbabilityTheory.borellTis_twoCoord_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Finite-Index Borell–TIS Inequality -/

section FiniteBorellTis

private lemma iSup_eq_finset_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) :
    ⨆ i, z i = Finset.univ.sup' Finset.univ_nonempty z :=
  le_antisymm
    (ciSup_le fun i ↦ Finset.le_sup' z (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦ le_ciSup (Set.finite_range z).bddAbove i)

private lemma lipschitzWith_iSup_of_forall {E ι : Type*} [PseudoMetricSpace E]
    [Finite ι] [Nonempty ι] {K : ℝ≥0} {g : ι → E → ℝ} (hg : ∀ i, LipschitzWith K (g i)) :
    LipschitzWith K (fun z ↦ ⨆ i, g i z) := by
  cases nonempty_fintype ι
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  have hle (u v : E) : (⨆ i, g i u) - (⨆ i, g i v) ≤ (K : ℝ) * dist u v := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ g i u)
    rw [iSup_eq_finset_sup', hi₀]
    calc g i₀ u - ⨆ i, g i v
        ≤ g i₀ u - g i₀ v :=
          sub_le_sub_left (le_ciSup (Set.finite_range (fun i ↦ g i v)).bddAbove i₀) _
      _ ≤ dist (g i₀ u) (g i₀ v) := by rw [Real.dist_eq]; exact le_abs_self _
      _ ≤ (K : ℝ) * dist u v := (hg i₀).dist_le_mul u v
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hle z w, by rw [dist_comm]; exact hle w z⟩

private lemma hasGaussianLaw_map_toLp_eq_multivariateGaussian {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X P) :
    P.map X = multivariateGaussian (∫ ω, X ω ∂P) (TauCeti.covMatrix (P.map X)) := by
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hS : (TauCeti.covMatrix (P.map X)).PosSemidef :=
    TauCeti.posSemidef_covMatrix (P.map X) IsGaussian.memLp_two_id
  have hmean : ∫ x, x ∂(P.map X) = ∫ ω, X ω ∂P :=
    integral_map hX.aemeasurable aestronglyMeasurable_id
  apply IsGaussian.ext
  · simp only [id_eq, hmean, integral_id_multivariateGaussian]
  · ext u w
    rw [TauCeti.covarianceBilin_eq_covMatrix (P.map X) IsGaussian.memLp_two_id u w,
      covarianceBilin_multivariateGaussian hS]
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

private lemma lipschitzWith_iSup_add_sqrt_cov {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {σ : ℝ} (hσ : 0 ≤ σ) (hdiag : ∀ i, S i i ≤ σ ^ 2) :
    LipschitzWith ⟨σ, hσ⟩
      (fun z : EuclideanSpace ℝ ι ↦
        ⨆ i, m i + (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z) i) := by
  refine lipschitzWith_iSup_of_forall fun i ↦ LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  let A : Matrix ι ι ℝ := CFC.sqrt S
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let e : EuclideanSpace ℝ ι := EuclideanSpace.basisFun ι ℝ i
  have hT_self : IsSelfAdjoint T := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  have hTe_norm_sq : ‖T e‖ ^ 2 = S i i := by
    calc ‖T e‖ ^ 2 = ⟪T e, T e⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪e, ContinuousLinearMap.adjoint T (T e)⟫ :=
          (ContinuousLinearMap.adjoint_inner_right T e (T e)).symm
      _ = ⟪e, (Matrix.toEuclideanCLM (𝕜 := ℝ) (A * A)) e⟫ := by
          rw [hT_self.adjoint_eq, show T (T e) = (T * T) e from rfl, ← map_mul]
      _ = e.ofLp ⬝ᵥ S.mulVec e.ofLp := by
          rw [show A * A = S from CFC.sqrt_mul_sqrt_self S hS.nonneg, Matrix.inner_toEuclideanCLM]
      _ = S i i := by simp [e]
  have hTe_le : ‖T e‖ ≤ σ := by
    have hsq : ‖T e‖ ^ 2 ≤ σ ^ 2 := hTe_norm_sq.le.trans (hdiag i)
    nlinarith [norm_nonneg (T e)]
  have hdiff : (m i + (T z) i) - (m i + (T w) i) = ⟪T e, z - w⟫ := by
    calc (m i + (T z) i) - (m i + (T w) i)
        = (T (z - w)) i := by simp [map_sub]
      _ = ⟪e, T (z - w)⟫ := by simp [e, PiLp.inner_apply]
      _ = ⟪ContinuousLinearMap.adjoint T e, z - w⟫ :=
          (ContinuousLinearMap.adjoint_inner_left T (z - w) e).symm
      _ = ⟪T e, z - w⟫ := by rw [hT_self.adjoint_eq]
  rw [Real.dist_eq, hdiff, dist_eq_norm]
  exact (abs_real_inner_le_norm (T e) (z - w)).trans
    (mul_le_mul_of_nonneg_right hTe_le (norm_nonneg _))

private lemma borellTis_finite_transport {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ i, Var[X i; P] ≤ σ ^ 2) :
    ∃ f : EuclideanSpace ℝ ι → ℝ,
      LipschitzWith ⟨σ, hσ⟩ f ∧
      Integrable (fun ω ↦ ⨆ i, X i ω) P ∧
      P.map (fun ω ↦ ⨆ i, X i ω) = (stdGaussian (EuclideanSpace ℝ ι)).map f ∧
      ∫ ω, (⨆ i, X i ω) ∂P = ∫ z, f z ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Y : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)
  have hY : HasGaussianLaw Y P := hX.toLp_pi 2
  have : IsGaussian (P.map Y) := hY.isGaussian_map
  let m : EuclideanSpace ℝ ι := ∫ ω, Y ω ∂P
  let S : Matrix ι ι ℝ := TauCeti.covMatrix (P.map Y)
  have hS : S.PosSemidef := TauCeti.posSemidef_covMatrix (P.map Y) IsGaussian.memLp_two_id
  have hdiag (i : ι) : S i i ≤ σ ^ 2 := by
    have hXi : AEMeasurable (X i) P :=
      (PiLp.continuous_apply 2 _ i).measurable.comp_aemeasurable hY.aemeasurable
    rw [show S i i = cov[fun x : EuclideanSpace ℝ ι ↦ x i, fun x ↦ x i; P.map Y] from
        TauCeti.covMatrix_apply _ i i,
      covariance_map (PiLp.continuous_apply 2 _ i).aestronglyMeasurable
        (PiLp.continuous_apply 2 _ i).aestronglyMeasurable hY.aemeasurable]
    change cov[X i, X i; P] ≤ σ ^ 2
    rw [covariance_self hXi]
    exact hvar i
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⨆ i, x i
  have hg_cont : Continuous g := by
    have heq : g = fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) :=
      funext fun x ↦ iSup_eq_finset_sup' x
    rw [heq]
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ PiLp.continuous_apply 2 _ i
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let f : EuclideanSpace ℝ ι → ℝ := fun z ↦ ⨆ i, m i + (T z) i
  have hf_lip : LipschitzWith ⟨σ, hσ⟩ f := lipschitzWith_iSup_add_sqrt_cov m hS hσ hdiag
  have hmapY : P.map Y = (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ m + T z) := by
    rw [hasGaussianLaw_map_toLp_eq_multivariateGaussian hY]; rfl
  have hmap_sup : P.map (fun ω ↦ ⨆ i, X i ω) = (stdGaussian (EuclideanSpace ℝ ι)).map f := by
    have h2 : f = g ∘ (fun z ↦ m + T z) := funext fun z ↦ by simp [f, g, PiLp.add_apply]
    calc P.map (fun ω ↦ ⨆ i, X i ω) = (P.map Y).map g :=
          (AEMeasurable.map_map_of_aemeasurable hg_cont.aemeasurable hY.aemeasurable).symm
      _ = ((stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ m + T z)).map g := by rw [hmapY]
      _ = (stdGaussian (EuclideanSpace ℝ ι)).map f := by
          rw [Measure.map_map hg_cont.measurable (by fun_prop : Measurable (fun z ↦ m + T z)),
            ← h2]
  have hf_int : Integrable f (stdGaussian (EuclideanSpace ℝ ι)) :=
    (logSobolevInequality_stdGaussian (EuclideanSpace ℝ ι)).integrable_of_lipschitzWith
      (C := 1) hf_lip
  have hsup_meas : AEMeasurable (fun ω ↦ ⨆ i, X i ω) P :=
    hg_cont.measurable.comp_aemeasurable hY.aemeasurable
  have hsup_int : Integrable (fun ω ↦ ⨆ i, X i ω) P := by
    rw [← Function.id_comp (fun ω ↦ ⨆ i, X i ω),
      ← integrable_map_measure aestronglyMeasurable_id hsup_meas, hmap_sup,
      integrable_map_measure aestronglyMeasurable_id hf_lip.continuous.measurable.aemeasurable]
    exact hf_int
  have hmean : ∫ ω, (⨆ i, X i ω) ∂P = ∫ z, f z ∂stdGaussian (EuclideanSpace ℝ ι) := by
    calc ∫ ω, (⨆ i, X i ω) ∂P
        = ∫ y, y ∂(P.map (fun ω ↦ ⨆ i, X i ω)) :=
          (integral_map hsup_meas aestronglyMeasurable_id).symm
      _ = ∫ y, y ∂((stdGaussian (EuclideanSpace ℝ ι)).map f) := by rw [hmap_sup]
      _ = ∫ z, f z ∂stdGaussian (EuclideanSpace ℝ ι) :=
          integral_map hf_lip.continuous.measurable.aemeasurable aestronglyMeasurable_id
  exact ⟨f, hf_lip, hsup_int, hmap_sup, hmean⟩

/-- **Finite Borell–TIS integrability (`HasGaussianLaw`)**: for any nonempty finite family
`X : ι → Ω → ℝ` with joint Gaussian law `HasGaussianLaw (fun ω i ↦ X i ω) P`, the pointwise
maximum `ω ↦ ⨆ i, X i ω` is `P`-integrable. -/
theorem integrable_iSup_of_hasGaussianLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] [Nonempty ι] {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) :
    Integrable (fun ω ↦ ⨆ i, X i ω) P := by
  cases nonempty_fintype ι
  classical
  let σ : ℝ := √(Finset.univ.sup' Finset.univ_nonempty fun i ↦ Var[X i; P])
  have hvar (i : ι) : Var[X i; P] ≤ σ ^ 2 := by
    have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ Var[X j; P] :=
      (variance_nonneg (X i) P).trans (Finset.le_sup' (fun j ↦ Var[X j; P]) (Finset.mem_univ i))
    rw [Real.sq_sqrt hnn]
    exact Finset.le_sup' (fun j ↦ Var[X j; P]) (Finset.mem_univ i)
  obtain ⟨_, _, hsup_int, _, _⟩ := borellTis_finite_transport hX (Real.sqrt_nonneg _) hvar
  exact hsup_int

/-- **Finite Borell–TIS upper-tail inequality (`HasGaussianLaw`)**: if `ι` is finite and nonempty,
`HasGaussianLaw (fun ω i ↦ X i ω) P`, `0 ≤ σ`, and `Var[X i; P] ≤ σ ^ 2` for every `i`, then for
every `0 ≤ ε`,
`P.real {ω | (∫ ω', ⨆ i, X i ω' ∂P) + ε ≤ ⨆ i, X i ω} ≤ exp (-ε ^ 2 / (2 * σ ^ 2))`. -/
theorem measureReal_iSup_sub_integral_ge_le_of_hasGaussianLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] [Nonempty ι] {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ i, Var[X i; P] ≤ σ ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | (∫ ω', ⨆ i, X i ω' ∂P) + ε ≤ ⨆ i, X i ω} ≤
      Real.exp (-ε ^ 2 / (2 * σ ^ 2)) := by
  cases nonempty_fintype ι
  classical
  obtain ⟨f, hf_lip, hsup_int, hmap_sup, hmean⟩ := borellTis_finite_transport hX hσ hvar
  let m : ℝ := ∫ ω', ⨆ i, X i ω' ∂P
  have hfset : {z | ε ≤ f z - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)} =
      f ⁻¹' Set.Ici (m + ε) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, m, hmean]
    constructor <;> intro h <;> linarith
  have hmeas_eq : P.real {ω | m + ε ≤ ⨆ i, X i ω} =
      (stdGaussian (EuclideanSpace ℝ ι)).real
        {z | ε ≤ f z - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)} := by
    rw [show {ω | m + ε ≤ ⨆ i, X i ω} = (fun ω ↦ ⨆ i, X i ω) ⁻¹' Set.Ici (m + ε) from rfl,
      hfset, ← map_measureReal_apply_of_aemeasurable hsup_int.aemeasurable measurableSet_Ici,
      hmap_sup, map_measureReal_apply_of_aemeasurable hf_lip.continuous.measurable.aemeasurable
        measurableSet_Ici]
  rw [hmeas_eq]
  exact measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hf_lip hε

/-- **Finite Borell–TIS lower-tail inequality (`HasGaussianLaw`)**: under the hypotheses of
`measureReal_iSup_sub_integral_ge_le_of_hasGaussianLaw`, for every `0 ≤ ε`,
`P.real {ω | ⨆ i, X i ω ≤ (∫ ω', ⨆ i, X i ω' ∂P) - ε} ≤ exp (-ε ^ 2 / (2 * σ ^ 2))`. -/
theorem measureReal_integral_sub_iSup_ge_le_of_hasGaussianLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] [Nonempty ι] {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ i, Var[X i; P] ≤ σ ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ⨆ i, X i ω ≤ (∫ ω', ⨆ i, X i ω' ∂P) - ε} ≤
      Real.exp (-ε ^ 2 / (2 * σ ^ 2)) := by
  cases nonempty_fintype ι
  classical
  obtain ⟨f, hf_lip, hsup_int, hmap_sup, hmean⟩ := borellTis_finite_transport hX hσ hvar
  let m : ℝ := ∫ ω', ⨆ i, X i ω' ∂P
  have hf_neg : LipschitzWith ⟨σ, hσ⟩ (-f) := LipschitzWith.of_dist_le_mul fun z w ↦ by
    simpa [Real.dist_eq, abs_sub_comm] using hf_lip.dist_le_mul z w
  have hfset : {z | ε ≤ (-f) z - ∫ y, (-f) y ∂stdGaussian (EuclideanSpace ℝ ι)} =
      f ⁻¹' Set.Iic (m - ε) := by
    ext z
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg, sub_neg_eq_add,
      Set.mem_preimage, Set.mem_Iic, m, hmean]
    constructor <;> intro h <;> linarith
  have hmeas_eq : P.real {ω | ⨆ i, X i ω ≤ m - ε} =
      (stdGaussian (EuclideanSpace ℝ ι)).real
        {z | ε ≤ (-f) z - ∫ y, (-f) y ∂stdGaussian (EuclideanSpace ℝ ι)} := by
    rw [show {ω | ⨆ i, X i ω ≤ m - ε} = (fun ω ↦ ⨆ i, X i ω) ⁻¹' Set.Iic (m - ε) from rfl,
      hfset, ← map_measureReal_apply_of_aemeasurable hsup_int.aemeasurable measurableSet_Iic,
      hmap_sup, map_measureReal_apply_of_aemeasurable hf_lip.continuous.measurable.aemeasurable
        measurableSet_Iic]
  rw [hmeas_eq]
  exact measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hf_neg hε

private lemma hasGaussianLaw_of_isGaussianProcess_of_finite {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] {P : Measure Ω} {X : ι → Ω → ℝ} (hX : IsGaussianProcess X P) :
    HasGaussianLaw (fun ω i ↦ X i ω) P := by
  cases nonempty_fintype ι
  let L : (↥(Finset.univ : Finset ι) → ℝ) →L[ℝ] (ι → ℝ) :=
    { toFun := fun g i ↦ g ⟨i, Finset.mem_univ i⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun i ↦ continuous_apply _ }
  exact (hX.hasGaussianLaw Finset.univ).map L

/-- **Finite Borell–TIS integrability (`IsGaussianProcess`)**: for any nonempty finite index type
`ι` and real Gaussian process `X : ι → Ω → ℝ`, `ω ↦ ⨆ i, X i ω` is `P`-integrable. -/
theorem integrable_iSup_of_isGaussianProcess_of_finite {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] [Nonempty ι] {P : Measure Ω} {X : ι → Ω → ℝ} (hX : IsGaussianProcess X P) :
    Integrable (fun ω ↦ ⨆ i, X i ω) P :=
  integrable_iSup_of_hasGaussianLaw (hasGaussianLaw_of_isGaussianProcess_of_finite hX)

/-- **Finite Borell–TIS upper-tail inequality (`IsGaussianProcess`)**: if `ι` is finite and
nonempty, `IsGaussianProcess X P`, `0 ≤ σ`, and `Var[X i; P] ≤ σ ^ 2` for every `i`, then for
every `0 ≤ ε`,
`P.real {ω | (∫ ω', ⨆ i, X i ω' ∂P) + ε ≤ ⨆ i, X i ω} ≤ exp (-ε ^ 2 / (2 * σ ^ 2))`. -/
theorem measureReal_iSup_sub_integral_ge_le_of_isGaussianProcess_of_finite {Ω ι : Type*}
    [MeasurableSpace Ω] [Finite ι] [Nonempty ι] {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ i, Var[X i; P] ≤ σ ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | (∫ ω', ⨆ i, X i ω' ∂P) + ε ≤ ⨆ i, X i ω} ≤
      Real.exp (-ε ^ 2 / (2 * σ ^ 2)) :=
  measureReal_iSup_sub_integral_ge_le_of_hasGaussianLaw
    (hasGaussianLaw_of_isGaussianProcess_of_finite hX) hσ hvar hε

end FiniteBorellTis

/-! ### 2. Countable-Index Borell–TIS Inequality -/

section CountableBorellTis

private lemma measureReal_inter_ae_eq_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set Ω} {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    P.real (s ∩ {ω | p ω}) = P.real s := by
  rw [measureReal_def, measureReal_def,
    measure_congr (MeasureTheory.inter_ae_eq_left_of_ae_eq_univ
      (MeasureTheory.ae_eq_univ.mpr (ae_iff.mp hp)))]

private lemma exists_finset_exhaustion {ι : Type*} [Countable ι] [Nonempty ι] :
    ∃ F : ℕ → Finset ι, (∀ n, (F n).Nonempty) ∧ Monotone F ∧ (∀ i : ι, ∃ n, i ∈ F n) ∧
      ∃ i₀ : ι, ∀ n, i₀ ∈ F n := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let F : ℕ → Finset ι := fun n ↦ (Finset.range (n + 1)).image e
  refine ⟨F, fun n ↦ ⟨e 0, Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.zero_lt_succ n))⟩,
    fun m n hmn ↦ Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hmn)),
    fun i ↦ ?_, ⟨e 0, fun n ↦
      Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.zero_lt_succ n))⟩⟩
  obtain ⟨k, rfl⟩ := he i
  exact ⟨k, Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self k))⟩

private lemma tendsto_finset_iSup_of_bddAbove {ι : Type*} [Nonempty ι] {F : ℕ → Finset ι}
    (hF_ne : ∀ n, (F n).Nonempty) (hF_mono : Monotone F) (hF_cov : ∀ i : ι, ∃ n, i ∈ F n)
    {f : ι → ℝ} (hf : BddAbove (Set.range f)) :
    Tendsto (fun n ↦ ⨆ j : F n, f j.1) atTop (𝓝 (⨆ i, f i)) := by
  let M : ℕ → ℝ := fun n ↦ ⨆ j : F n, f j.1
  have hmono : Monotone M := fun m n hmn ↦ by
    have : Nonempty (F m) := (hF_ne m).to_subtype
    exact ciSup_le fun j ↦
      le_ciSup (Set.finite_range (fun k : F n ↦ f k.1)).bddAbove ⟨j.1, hF_mono hmn j.2⟩
  have hbdd : BddAbove (Set.range M) := ⟨⨆ i, f i, by
    rintro _ ⟨n, rfl⟩
    have : Nonempty (F n) := (hF_ne n).to_subtype
    exact ciSup_le fun j ↦ le_ciSup hf j.1⟩
  have heq : ⨆ n, M n = ⨆ i, f i := by
    refine le_antisymm (ciSup_le fun n ↦ ?_) (ciSup_le fun i ↦ ?_)
    · have : Nonempty (F n) := (hF_ne n).to_subtype
      exact ciSup_le fun j ↦ le_ciSup hf j.1
    · obtain ⟨n, hn⟩ := hF_cov i
      exact le_trans (le_ciSup (Set.finite_range (fun k : F n ↦ f k.1)).bddAbove ⟨i, hn⟩)
        (le_ciSup hbdd n)
  rw [← heq]
  exact tendsto_atTop_ciSup hmono hbdd

private lemma countable_borellTis_exhaustion {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] [Nonempty ι] {P : Measure Ω} {Q : ι → Ω → ℝ} (hQ : IsGaussianProcess Q P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range (Q · ω))) {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ i, Var[Q i; P] ≤ σ ^ 2) :
    Integrable (fun ω ↦ ⨆ i, Q i ω) P ∧
    ∃ F : ℕ → Finset ι, (∀ n, (F n).Nonempty) ∧ Monotone F ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ j : F n, Q j.1 ω) atTop (𝓝 (⨆ i, Q i ω))) := by
  have : IsProbabilityMeasure P := hQ.isProbabilityMeasure
  obtain ⟨F, hF_ne, hF_mono, hF_cov, i₀, hi₀⟩ := exists_finset_exhaustion (ι := ι)
  let M : ℕ → Ω → ℝ := fun n ω ↦ ⨆ j : F n, Q j.1 ω
  have hM_int (n : ℕ) : Integrable (M n) P := by
    have : Nonempty (F n) := (hF_ne n).to_subtype
    exact integrable_iSup_of_hasGaussianLaw (hQ.hasGaussianLaw (F n))
  have hM_mono (m n : ℕ) (hmn : m ≤ n) (ω : Ω) : M m ω ≤ M n ω := by
    have : Nonempty (F m) := (hF_ne m).to_subtype
    exact ciSup_le fun j ↦
      le_ciSup (Set.finite_range (fun k : F n ↦ Q k.1 ω)).bddAbove ⟨j.1, hF_mono hmn j.2⟩
  have hM_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (⨆ i, Q i ω)) := by
    filter_upwards [hbdd] with ω hω
    exact tendsto_finset_iSup_of_bddAbove hF_ne hF_mono hF_cov hω
  have hS_aem : AEStronglyMeasurable (fun ω ↦ ⨆ i, Q i ω) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hM_int n).aestronglyMeasurable) hM_tend
  have hS_le : ∀ n, ∀ᵐ ω ∂P, M n ω ≤ ⨆ i, Q i ω := fun n ↦ by
    have : Nonempty (F n) := (hF_ne n).to_subtype
    filter_upwards [hbdd] with ω hω
    exact ciSup_le fun j ↦ le_ciSup hω j.1
  have hcov_univ : (⋃ k : ℕ, {ω : Ω | ⨆ i, Q i ω ≤ (k : ℝ)}) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact exists_nat_ge (⨆ i, Q i ω)
  have htend_prob : Tendsto (fun k : ℕ ↦ P {ω | ⨆ i, Q i ω ≤ (k : ℝ)}) atTop (𝓝 1) := by
    have hmon : Monotone (fun k : ℕ ↦ {ω : Ω | ⨆ i, Q i ω ≤ (k : ℝ)}) :=
      fun a b hab ω (hω : ⨆ i, Q i ω ≤ a) ↦ le_trans hω (Nat.cast_le.mpr hab)
    have ht := MeasureTheory.tendsto_measure_iUnion_atTop (μ := P) hmon
    rwa [hcov_univ, measure_univ] at ht
  obtain ⟨k₀, hk₀⟩ := ((tendsto_order.1 htend_prob).1 (1 / 2 : ℝ≥0∞) (by norm_num)).exists
  let Mmed : ℝ := k₀
  have hmed_prob : (1 / 2 : ℝ) ≤ P.real {ω | ⨆ i, Q i ω ≤ Mmed} := by
    rw [measureReal_def, show (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0∞)).toReal by norm_num]
    exact ENNReal.toReal_mono (measure_ne_top P _) hk₀.le
  let σ' : ℝ := max σ 1
  have hσ'_pos : 0 < σ' := lt_of_lt_of_le zero_lt_one (le_max_right σ 1)
  have hvar' (i : ι) : Var[Q i; P] ≤ σ' ^ 2 :=
    (hvar i).trans (pow_le_pow_left₀ hσ (le_max_left σ 1) 2)
  let t₀ : ℝ := σ' * √(2 * Real.log 4)
  have ht₀_nn : 0 ≤ t₀ := mul_nonneg hσ'_pos.le (Real.sqrt_nonneg _)
  have hexp_t₀ : Real.exp (-t₀ ^ 2 / (2 * σ' ^ 2)) = 1 / 4 := by
    have hlog4 : 0 ≤ 2 * Real.log 4 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hdiv : -t₀ ^ 2 / (2 * σ' ^ 2) = -Real.log 4 := by
      rw [mul_pow, Real.sq_sqrt hlog4]; field_simp [hσ'_pos.ne']
    rw [hdiv, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have hmean_upper (n : ℕ) : ∫ ω, M n ω ∂P ≤ Mmed + t₀ := by
    have : Nonempty (F n) := (hF_ne n).to_subtype
    have hlower := measureReal_integral_sub_iSup_ge_le_of_hasGaussianLaw
      (hQ.hasGaussianLaw (F n)) hσ'_pos.le (fun j ↦ hvar' j.1) ht₀_nn
    change P.real {ω | M n ω ≤ (∫ ω', M n ω' ∂P) - t₀} ≤
      Real.exp (-t₀ ^ 2 / (2 * σ' ^ 2)) at hlower
    rw [hexp_t₀] at hlower
    have hMn_med : (1 / 2 : ℝ) ≤ P.real {ω | M n ω ≤ Mmed} := by
      refine hmed_prob.trans ?_
      rw [← measureReal_inter_ae_eq_left hbdd]
      refine measureReal_mono ?_
      rintro ω ⟨(hω1 : ⨆ i, Q i ω ≤ Mmed), (hω2 : BddAbove (Set.range (Q · ω)))⟩
      exact le_trans (ciSup_le fun (j : F n) ↦ le_ciSup hω2 j.1) hω1
    by_contra! hgt
    have hsub : {ω | M n ω ≤ Mmed} ⊆ {ω | M n ω ≤ (∫ ω', M n ω' ∂P) - t₀} :=
      fun ω (hω : M n ω ≤ Mmed) ↦ le_trans hω (by linarith)
    have hbad := hMn_med.trans ((measureReal_mono hsub).trans hlower)
    norm_num at hbad
  let Qi₀_int : Integrable (Q i₀) P := (hQ.hasGaussianLaw_eval i₀).integrable
  let G : ℕ → Ω → ℝ := fun n ω ↦ M n ω - Q i₀ ω
  have hG_nn (n : ℕ) (ω : Ω) : 0 ≤ G n ω := by
    have : Nonempty (F n) := (hF_ne n).to_subtype
    exact sub_nonneg.mpr
      (le_ciSup (Set.finite_range (fun k : F n ↦ Q k.1 ω)).bddAbove ⟨i₀, hi₀ n⟩)
  let B : ℝ := max (Mmed + t₀ - ∫ ω, Q i₀ ω ∂P) 0
  have hG_lint (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (G n ω) ∂P ≤ ENNReal.ofReal B := by
    have hGi : Integrable (G n) P := (hM_int n).sub Qi₀_int
    rw [← ofReal_integral_eq_lintegral_ofReal hGi (.of_forall (hG_nn n))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_sub (hM_int n) Qi₀_int]
    exact (sub_le_sub_right (hmean_upper n) _).trans (le_max_left _ _)
  have hlim_lint : ∫⁻ ω, ENNReal.ofReal ((⨆ i, Q i ω) - Q i₀ ω) ∂P ≤ ENNReal.ofReal B := by
    have ht := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable ((hM_int n).sub Qi₀_int).aemeasurable)
      (.of_forall fun ω m n hmn ↦
        ENNReal.ofReal_le_ofReal (sub_le_sub_right (hM_mono m n hmn ω) _))
      (by
        filter_upwards [hM_tend] with ω hω
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hω.sub_const _))
    exact le_of_tendsto ht (Eventually.of_forall hG_lint)
  have hdiff_nn : ∀ᵐ ω ∂P, 0 ≤ (⨆ i, Q i ω) - Q i₀ ω := by
    filter_upwards [hS_le 0] with ω hω
    have h0 := hG_nn 0 ω
    dsimp only [G] at h0
    linarith
  have hdiff_int : Integrable (fun ω ↦ (⨆ i, Q i ω) - Q i₀ ω) P := by
    have hne : ∫⁻ ω, ENNReal.ofReal ((⨆ i, Q i ω) - Q i₀ ω) ∂P ≠ ⊤ :=
      (hlim_lint.trans_lt ENNReal.ofReal_lt_top).ne
    refine (integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (hS_aem.sub Qi₀_int.aestronglyMeasurable).aemeasurable) hne).congr ?_
    filter_upwards [hdiff_nn] with ω hω
    exact ENNReal.toReal_ofReal hω
  have hS_int : Integrable (fun ω ↦ ⨆ i, Q i ω) P := by
    rw [show (fun ω ↦ ⨆ i, Q i ω) = fun ω ↦ ((⨆ i, Q i ω) - Q i₀ ω) + Q i₀ ω from
      funext fun ω ↦ by ring]
    exact hdiff_int.add Qi₀_int
  exact ⟨hS_int, F, hF_ne, hF_mono, hM_tend⟩

/-- **Countable Borell–TIS integrability**: if `ι` is countable and nonempty, `Q : ι → Ω → ℝ` is
a Gaussian process whose paths are `P`-almost surely bounded above with uniformly bounded variance
`Var[Q i; P] ≤ σ ^ 2` (`0 ≤ σ`), then `ω ↦ ⨆ i, Q i ω` is `P`-integrable. -/
theorem integrable_iSup_of_isGaussianProcess_of_countable {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] [Nonempty ι] {P : Measure Ω} {Q : ι → Ω → ℝ} (hQ : IsGaussianProcess Q P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range (Q · ω))) {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ i, Var[Q i; P] ≤ σ ^ 2) :
    Integrable (fun ω ↦ ⨆ i, Q i ω) P :=
  (countable_borellTis_exhaustion hQ hbdd hσ hvar).1

/-- **Countable Borell–TIS strict upper-tail inequality**: under the hypotheses of
`integrable_iSup_of_isGaussianProcess_of_countable`, for every `0 ≤ ε`,
`P.real {ω | (∫ ω', ⨆ i, Q i ω' ∂P) + ε < ⨆ i, Q i ω} ≤ exp (-ε ^ 2 / (2 * σ ^ 2))`. -/
theorem measureReal_iSup_sub_integral_gt_le_of_isGaussianProcess {Ω ι : Type*}
    [MeasurableSpace Ω] [Countable ι] [Nonempty ι] {P : Measure Ω} {Q : ι → Ω → ℝ}
    (hQ : IsGaussianProcess Q P) (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range (Q · ω)))
    {σ : ℝ} (hσ : 0 ≤ σ) (hvar : ∀ i, Var[Q i; P] ≤ σ ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | (∫ ω', ⨆ i, Q i ω' ∂P) + ε < ⨆ i, Q i ω} ≤
      Real.exp (-ε ^ 2 / (2 * σ ^ 2)) := by
  have : IsProbabilityMeasure P := hQ.isProbabilityMeasure
  obtain ⟨hS_int, F, hF_ne, hF_mono, hM_tend⟩ := countable_borellTis_exhaustion hQ hbdd hσ hvar
  let M : ℕ → Ω → ℝ := fun n ω ↦ ⨆ j : F n, Q j.1 ω
  let m : ℝ := ∫ ω', ⨆ i, Q i ω' ∂P
  let A : ℕ → Set Ω := fun n ↦ {ω | m + ε < M n ω}
  have hA_mono : Monotone A := fun a b hab ω hω ↦ by
    have : Nonempty (F a) := (hF_ne a).to_subtype
    exact lt_of_lt_of_le hω (show M a ω ≤ M b ω from ciSup_le fun (j : F a) ↦
      le_ciSup (Set.finite_range (fun k : F b ↦ Q k.1 ω)).bddAbove ⟨j.1, hF_mono hab j.2⟩)
  have hsub_ae : ({ω | m + ε < ⨆ i, Q i ω} ∩
      {ω | Tendsto (fun n ↦ M n ω) atTop (𝓝 (⨆ i, Q i ω))}) ⊆ ⋃ n, A n := by
    rintro ω ⟨hgt, htend⟩
    obtain ⟨n, hn⟩ := ((tendsto_order.1 htend).1 (m + ε) hgt).exists
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hA_bound (n : ℕ) : P.real (A n) ≤ Real.exp (-ε ^ 2 / (2 * σ ^ 2)) := by
    have : Nonempty (F n) := (hF_ne n).to_subtype
    have hfin := measureReal_iSup_sub_integral_ge_le_of_hasGaussianLaw
      (hQ.hasGaussianLaw (F n)) hσ (fun j ↦ hvar j.1) hε
    change P.real {ω | (∫ ω', M n ω' ∂P) + ε ≤ M n ω} ≤ Real.exp (-ε ^ 2 / (2 * σ ^ 2)) at hfin
    have hMn_int : Integrable (M n) P :=
      integrable_iSup_of_hasGaussianLaw (hQ.hasGaussianLaw (F n))
    have hmn : ∫ ω', M n ω' ∂P ≤ m := by
      refine integral_mono_ae hMn_int hS_int ?_
      filter_upwards [hbdd] with ω hω
      exact ciSup_le fun (j : F n) ↦ le_ciSup hω j.1
    refine (measureReal_mono ?_).trans hfin
    intro ω (hω : m + ε < M n ω)
    exact le_of_lt (lt_of_le_of_lt (add_le_add_left hmn ε) hω)
  have hUnion_real : P.real (⋃ n, A n) ≤ Real.exp (-ε ^ 2 / (2 * σ ^ 2)) := by
    have ht_real : Tendsto (fun n ↦ P.real (A n)) atTop (𝓝 (P.real (⋃ n, A n))) :=
      (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
        (MeasureTheory.tendsto_measure_iUnion_atTop (μ := P) hA_mono)
    exact le_of_tendsto ht_real (Eventually.of_forall hA_bound)
  calc P.real {ω | m + ε < ⨆ i, Q i ω}
      = P.real ({ω | m + ε < ⨆ i, Q i ω} ∩
          {ω | Tendsto (fun n ↦ M n ω) atTop (𝓝 (⨆ i, Q i ω))}) :=
        (measureReal_inter_ae_eq_left hM_tend).symm
    _ ≤ P.real (⋃ n, A n) := measureReal_mono hsub_ae
    _ ≤ Real.exp (-ε ^ 2 / (2 * σ ^ 2)) := hUnion_real

/-- **Countable Borell–TIS upper-tail inequality**: under the hypotheses of
`integrable_iSup_of_isGaussianProcess_of_countable`, for every `0 ≤ ε`,
`P.real {ω | (∫ ω', ⨆ i, Q i ω' ∂P) + ε ≤ ⨆ i, Q i ω} ≤ exp (-ε ^ 2 / (2 * σ ^ 2))`. -/
theorem measureReal_iSup_sub_integral_ge_le_of_isGaussianProcess {Ω ι : Type*}
    [MeasurableSpace Ω] [Countable ι] [Nonempty ι] {P : Measure Ω} {Q : ι → Ω → ℝ}
    (hQ : IsGaussianProcess Q P) (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range (Q · ω)))
    {σ : ℝ} (hσ : 0 ≤ σ) (hvar : ∀ i, Var[Q i; P] ≤ σ ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | (∫ ω', ⨆ i, Q i ω' ∂P) + ε ≤ ⨆ i, Q i ω} ≤
      Real.exp (-ε ^ 2 / (2 * σ ^ 2)) := by
  have : IsProbabilityMeasure P := hQ.isProbabilityMeasure
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp only [add_zero]; exact (measureReal_le_one (μ := P)).trans (by norm_num)
  let r : ℕ → ℝ := fun k ↦ ε - ε / ((k : ℝ) + 2)
  have hr_pos (k : ℕ) : 0 ≤ r k := by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    linarith [div_le_self hε_pos.le hk, show r k = ε - ε / ((k : ℝ) + 2) from rfl]
  have hr_lt (k : ℕ) : r k < ε := by
    have : 0 < ε / ((k : ℝ) + 2) := div_pos hε_pos (by positivity)
    linarith [show r k = ε - ε / ((k : ℝ) + 2) from rfl]
  have hr_tend : Tendsto r atTop (𝓝 ε) := by
    have hinv : Tendsto (fun k : ℕ ↦ ε / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub hinv
  have hexp_tend : Tendsto (fun k ↦ Real.exp (-(r k) ^ 2 / (2 * σ ^ 2))) atTop
      (𝓝 (Real.exp (-ε ^ 2 / (2 * σ ^ 2)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (((hr_tend.pow 2).neg).div_const _)
  refine ge_of_tendsto hexp_tend (Eventually.of_forall fun k ↦ ?_)
  have hsub : {ω | (∫ ω', ⨆ i, Q i ω' ∂P) + ε ≤ ⨆ i, Q i ω} ⊆
      {ω | (∫ ω', ⨆ i, Q i ω' ∂P) + r k < ⨆ i, Q i ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; linarith [hr_lt k]
  exact (measureReal_mono hsub).trans
    (measureReal_iSup_sub_integral_gt_le_of_isGaussianProcess hQ hbdd hσ hvar (hr_pos k))

end CountableBorellTis

/-! ### 3. Separable Continuous Borell–TIS Inequality -/

section SeparableContinuousBorellTis

private lemma iSup_eq_iSup_denseSeq {D : Type*} [TopologicalSpace D]
    [TopologicalSpace.SeparableSpace D] [Nonempty D] {f : D → ℝ} (hf : Continuous f)
    (hbdd : BddAbove (Set.range f)) :
    ⨆ t, f t = ⨆ n : ℕ, f (TopologicalSpace.denseSeq D n) := by
  let d := TopologicalSpace.denseSeq D
  have hbdd_d : BddAbove (Set.range fun n : ℕ ↦ f (d n)) :=
    hbdd.mono (Set.range_comp_subset_range d f)
  refine le_antisymm (ciSup_le fun t ↦ ?_) (ciSup_le fun n ↦ le_ciSup hbdd (d n))
  let S : ℝ := ⨆ n : ℕ, f (d n)
  have hsub : Set.range d ⊆ f ⁻¹' Set.Iic S := by
    rintro _ ⟨n, rfl⟩; exact le_ciSup hbdd_d n
  have huniv : Set.univ ⊆ f ⁻¹' Set.Iic S := by
    rw [← (TopologicalSpace.denseRange_denseSeq D).closure_range]
    exact (isClosed_Iic.preimage hf).closure_subset_iff.mpr hsub
  exact huniv (Set.mem_univ t)

private lemma denseSeq_reduction {Ω D : Type*} [MeasurableSpace Ω] [TopologicalSpace D]
    [TopologicalSpace.SeparableSpace D] [Nonempty D] {P : Measure Ω} {Q : D → Ω → ℝ}
    (hQ : IsGaussianProcess Q P)
    (hcont : ∀ᵐ ω ∂P, Continuous (Q · ω) ∧ BddAbove (Set.range (Q · ω))) :
    let d := TopologicalSpace.denseSeq D
    let Q' : ℕ → Ω → ℝ := fun n ω ↦ Q (d n) ω
    IsGaussianProcess Q' P ∧
      (∀ᵐ ω ∂P, BddAbove (Set.range (Q' · ω))) ∧
      ((fun ω ↦ sSup (Set.range (Q · ω))) =ᵐ[P] fun ω ↦ ⨆ n : ℕ, Q' n ω) := by
  let d := TopologicalSpace.denseSeq D
  refine ⟨hQ.comp_right d, ?_, ?_⟩
  · filter_upwards [hcont] with ω ⟨_, hω⟩
    exact hω.mono (Set.range_comp_subset_range d (Q · ω))
  · filter_upwards [hcont] with ω ⟨hc, hb⟩
    exact iSup_eq_iSup_denseSeq hc hb

/-- **Separable continuous Borell–TIS integrability**: if `D` is a nonempty separable
topological space and `Q : D → Ω → ℝ` is a Gaussian process whose paths are `P`-almost surely
continuous and bounded above with `Var[Q t; P] ≤ σ ^ 2` (`0 ≤ σ`), then
`ω ↦ sSup (Set.range (Q · ω))` is `P`-integrable. -/
theorem integrable_sSup_image_of_isGaussianProcess_of_continuous {Ω D : Type*}
    [MeasurableSpace Ω] [TopologicalSpace D] [TopologicalSpace.SeparableSpace D] [Nonempty D]
    {P : Measure Ω} {Q : D → Ω → ℝ} (hQ : IsGaussianProcess Q P)
    (hcont : ∀ᵐ ω ∂P, Continuous (Q · ω) ∧ BddAbove (Set.range (Q · ω)))
    {σ : ℝ} (hσ : 0 ≤ σ) (hvar : ∀ t, Var[Q t; P] ≤ σ ^ 2) :
    Integrable (fun ω ↦ sSup (Set.range (Q · ω))) P := by
  obtain ⟨hQ', hbdd', hae⟩ := denseSeq_reduction hQ hcont
  exact (integrable_iSup_of_isGaussianProcess_of_countable hQ' hbdd' hσ
    fun n ↦ hvar (TopologicalSpace.denseSeq D n)).congr hae.symm

/-- **Separable continuous Borell–TIS strict upper-tail inequality**: under the hypotheses of
`integrable_sSup_image_of_isGaussianProcess_of_continuous`, for every `0 ≤ ε`,
`P.real {ω | (∫ ω', sSup (Set.range (Q · ω')) ∂P) + ε < sSup (Set.range (Q · ω))} ≤`
`exp (-ε ^ 2 / (2 * σ ^ 2))`. -/
theorem measureReal_sSup_image_gt_le_of_isGaussianProcess_of_continuous {Ω D : Type*}
    [MeasurableSpace Ω] [TopologicalSpace D] [TopologicalSpace.SeparableSpace D] [Nonempty D]
    {P : Measure Ω} {Q : D → Ω → ℝ} (hQ : IsGaussianProcess Q P)
    (hcont : ∀ᵐ ω ∂P, Continuous (Q · ω) ∧ BddAbove (Set.range (Q · ω)))
    {σ : ℝ} (hσ : 0 ≤ σ) (hvar : ∀ t, Var[Q t; P] ≤ σ ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | (∫ ω', sSup (Set.range (Q · ω')) ∂P) + ε < sSup (Set.range (Q · ω))} ≤
      Real.exp (-ε ^ 2 / (2 * σ ^ 2)) := by
  obtain ⟨hQ', hbdd', hae⟩ := denseSeq_reduction hQ hcont
  have hmean := integral_congr_ae hae
  have hset_ae : {ω | (∫ ω', sSup (Set.range (Q · ω')) ∂P) + ε < sSup (Set.range (Q · ω))} =ᵐ[P]
      ({ω | (∫ ω', ⨆ n : ℕ, Q (TopologicalSpace.denseSeq D n) ω' ∂P) + ε <
        ⨆ n : ℕ, Q (TopologicalSpace.denseSeq D n) ω} : Set Ω) := by
    rw [hmean]; filter_upwards [hae] with ω hω
    simp only [hω]
  rw [measureReal_def, measure_congr hset_ae, ← measureReal_def]
  exact measureReal_iSup_sub_integral_gt_le_of_isGaussianProcess hQ' hbdd' hσ
    (fun n ↦ hvar (TopologicalSpace.denseSeq D n)) hε

/-- **Separable continuous Borell–TIS closed upper-tail inequality**: under the hypotheses of
`integrable_sSup_image_of_isGaussianProcess_of_continuous`, for every `0 ≤ ε`,
`P.real {ω | (∫ ω', sSup (Set.range (Q · ω')) ∂P) + ε ≤ sSup (Set.range (Q · ω))} ≤`
`exp (-ε ^ 2 / (2 * σ ^ 2))`. -/
theorem measureReal_sSup_image_ge_le_of_isGaussianProcess_of_continuous {Ω D : Type*}
    [MeasurableSpace Ω] [TopologicalSpace D] [TopologicalSpace.SeparableSpace D] [Nonempty D]
    {P : Measure Ω} {Q : D → Ω → ℝ} (hQ : IsGaussianProcess Q P)
    (hcont : ∀ᵐ ω ∂P, Continuous (Q · ω) ∧ BddAbove (Set.range (Q · ω)))
    {σ : ℝ} (hσ : 0 ≤ σ) (hvar : ∀ t, Var[Q t; P] ≤ σ ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | (∫ ω', sSup (Set.range (Q · ω')) ∂P) + ε ≤ sSup (Set.range (Q · ω))} ≤
      Real.exp (-ε ^ 2 / (2 * σ ^ 2)) := by
  obtain ⟨hQ', hbdd', hae⟩ := denseSeq_reduction hQ hcont
  have hmean := integral_congr_ae hae
  have hset_ae : {ω | (∫ ω', sSup (Set.range (Q · ω')) ∂P) + ε ≤ sSup (Set.range (Q · ω))} =ᵐ[P]
      ({ω | (∫ ω', ⨆ n : ℕ, Q (TopologicalSpace.denseSeq D n) ω' ∂P) + ε ≤
        ⨆ n : ℕ, Q (TopologicalSpace.denseSeq D n) ω} : Set Ω) := by
    rw [hmean]; filter_upwards [hae] with ω hω
    simp only [hω]
  rw [measureReal_def, measure_congr hset_ae, ← measureReal_def]
  exact measureReal_iSup_sub_integral_ge_le_of_isGaussianProcess hQ' hbdd' hσ
    (fun n ↦ hvar (TopologicalSpace.denseSeq D n)) hε

end SeparableContinuousBorellTis

/-! ### 4. Two-Coordinate Standard Gaussian Witness -/

section Witness

/-- **Two-coordinate standard Gaussian witness for Borell–TIS**: for coordinate evaluation
`X i z = z i` on `EuclideanSpace ℝ (Fin 2)` under `μ = stdGaussian (EuclideanSpace ℝ (Fin 2))`,
`X` is a Gaussian process with unit coordinate variances `Var[X i; μ] = 1`, exact expected
maximum `∫ z, ⨆ i, z i ∂μ = 1 / √π`, and Borell–TIS tail `exp (-ε ^ 2 / 2)` for all `0 ≤ ε`. -/
theorem borellTis_twoCoord_witness :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i z ↦ z i
    IsGaussianProcess X μ ∧
      (∀ i : Fin 2, Var[X i; μ] = 1) ∧
      (∫ z, ⨆ i : Fin 2, X i z ∂μ = 1 / √Real.pi) ∧
      (∀ {ε : ℝ}, 0 ≤ ε →
        μ.real {z | 1 / √Real.pi + ε ≤ ⨆ i : Fin 2, X i z} ≤ Real.exp (-ε ^ 2 / 2)) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i z ↦ z i
  have hgp : IsGaussianProcess X μ := {
    hasGaussianLaw := fun I ↦ by
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (I → ℝ) :=
        { toFun := fun z i ↦ z i.1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.1 }
      exact (IsGaussian.hasGaussianLaw_id (μ := μ)).map L }
  have hvar (i : Fin 2) : Var[X i; μ] = 1 := by
    rw [show μ = multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) from
        multivariateGaussian_zero_one.symm,
      variance_eval_multivariateGaussian Matrix.PosSemidef.one i]
    simp
  have hint_coord (i : Fin 2) : ∫ z, X i z ∂μ = 0 := by
    rw [show μ = multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) from
      multivariateGaussian_zero_one.symm]
    exact TauCeti.Probability.integral_eval_multivariateGaussian 0 1 i
  have hint_diff : ∫ z, |X 0 z - X 1 z| ∂μ = 2 / √Real.pi := by
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.proj 0 - EuclideanSpace.proj 1
    have hL_norm_sq : ‖L‖ ^ 2 = 2 := by
      let u : EuclideanSpace ℝ (Fin 2) :=
        EuclideanSpace.basisFun (Fin 2) ℝ 0 - EuclideanSpace.basisFun (Fin 2) ℝ 1
      have hL_eq : L = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) u := by
        ext z; simp [L, u, PiLp.inner_apply]
      have hu_norm_sq : ‖u‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [u]; norm_num
      rw [hL_eq, LinearIsometryEquiv.norm_map, hu_norm_sq]
    have hmap : μ.map L = gaussianReal 0 2 := by
      rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
        variance_dual_stdGaussian, hL_norm_sq]
      norm_num
    have hlaw : ∫ z, |L z| ∂μ = ∫ y, |y| ∂gaussianReal 0 2 := by
      rw [← hmap, integral_map L.continuous.measurable.aemeasurable
        continuous_abs.aestronglyMeasurable]
    calc ∫ z, |X 0 z - X 1 z| ∂μ = ∫ z, |L z| ∂μ := rfl
      _ = ∫ y, |y| ∂gaussianReal 0 2 := hlaw
      _ = √(2 * (2 : ℝ≥0) / Real.pi) := TauCeti.Probability.integral_abs_gaussianReal 2
      _ = 2 / √Real.pi := by
        rw [show (2 : ℝ) * ((2 : ℝ≥0) : ℝ) / Real.pi = 2 ^ 2 / Real.pi by norm_num,
          Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hexp_sup : ∫ z, ⨆ i : Fin 2, X i z ∂μ = 1 / √Real.pi := by
    have hpt (z : EuclideanSpace ℝ (Fin 2)) :
        ⨆ i : Fin 2, X i z = (X 0 z + X 1 z) / 2 + |X 0 z - X 1 z| / 2 := by
      rw [iSup_eq_finset_sup']
      have hmax : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ X i z) =
          max (X 0 z) (X 1 z) := by
        refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
          (max_le (Finset.le_sup' (fun i : Fin 2 ↦ X i z) (Finset.mem_univ 0))
            (Finset.le_sup' (fun i : Fin 2 ↦ X i z) (Finset.mem_univ 1)))
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      rw [hmax, max_def]
      split_ifs with h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
    have hi0 : Integrable (X 0) μ := (hgp.hasGaussianLaw_eval 0).integrable
    have hi1 : Integrable (X 1) μ := (hgp.hasGaussianLaw_eval 1).integrable
    calc ∫ z, ⨆ i : Fin 2, X i z ∂μ
        = ∫ z, (X 0 z + X 1 z) / 2 + |X 0 z - X 1 z| / 2 ∂μ := integral_congr_ae (.of_forall hpt)
      _ = ∫ z, (X 0 z + X 1 z) / 2 ∂μ + ∫ z, |X 0 z - X 1 z| / 2 ∂μ :=
          integral_add ((hi0.add hi1).div_const 2) ((hi0.sub hi1).abs.div_const 2)
      _ = ((∫ z, X 0 z ∂μ) + (∫ z, X 1 z ∂μ)) / 2 + (∫ z, |X 0 z - X 1 z| ∂μ) / 2 := by
          rw [integral_div, integral_div, integral_add hi0 hi1]
      _ = 1 / √Real.pi := by rw [hint_coord 0, hint_coord 1, hint_diff]; ring
  refine ⟨hgp, hvar, hexp_sup, fun {ε} hε ↦ ?_⟩
  have hbt := measureReal_iSup_sub_integral_ge_le_of_isGaussianProcess_of_finite
    hgp zero_le_one (fun i ↦ by rw [hvar i]; norm_num) hε
  simpa [hexp_sup] using hbt

end Witness

end ProbabilityTheory
