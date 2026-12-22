module

public import PaperLib.Probability.RandomMatrix.DeterministicEquivalent
public import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

import PaperLib.Probability.RandomMatrix.DeterministicEquivalentStability
import PaperLib.Probability.RandomMatrix.GaussianResolventConcentration
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.ResolventTransform
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.MarchenkoPastur.Basic

/-!
# Deterministic Equivalent Pillar for Sample Covariance Resolvents

Deterministic-equivalent convergence theorem for sample covariance resolvents with general user
correlation matrices (Hoydis--ten Brink--Debbah 2013, Theorem 1; Wagner--Couillet--Debbah--Slock
2012, Theorem 1), together with base-case, Marchenko--Pastur matching, and zero-noise sharpness
theorems, all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.ProbabilityTheory.hoydis_tenBrink_debbah_detEquiv_tendsto`: almost-sure convergence of
  the normalized trace difference
  `M_n⁻¹ tr(Q_n ((M_n⁻¹ ∑_i h_{n,i} h_{n,i}ᴴ + S_n + σ² I)⁻¹ - T_n)) → 0`.
* `PaperLib.ProbabilityTheory.hoydis_detEquiv_base_case_zero_cov`: unconditional zero-covariance
  base case showing that when `R n i = 0`, the deterministic-equivalent fixed point vanishes and the
  almost-sure convergence holds identically.
* `PaperLib.ProbabilityTheory.detEquivFixedPoint_marchenkoPastur_two_eq_one`: exact isotropic
  Marchenko--Pastur specialization `K = M`, `R i = 2 I`, `S = 0`, `σ² = 1` matching normalized trace
  `1 / 2` to `(1 / 2) * Re(resolventTransform (marchenkoPastur 1) (-1 / 2))`.
* `PaperLib.ProbabilityTheory.hoydis_detEquiv_sharpness_zero_noise`: sharpness counterexample
  showing that dropping `0 < σSq` produces singular resolvents when `R = 0, S = 0` and non-existence
  of any nonnegative fixed point even when `R = I > 0`.

## References

* J. Hoydis, S. ten Brink, and M. Debbah, *Massive MIMO in the UL/DL of Cellular Networks: How Many
  Antennas Do We Need?*, IEEE J. Select. Areas Commun. 31(2) (2013), 160--171, Theorem 1.
* S. Wagner, R. Couillet, M. Debbah, and D. T. M. Slock, *Large System Analysis of Linear
  Precoding in Correlated MISO Broadcast Channels Under Limited Feedback*, IEEE Trans. Inf. Theory
  58(7) (2012), 4509--4537, Theorem 1.
* Z. D. Bai and J. W. Silverstein, *No eigenvalues outside the support of the limiting spectral
  distribution of large-dimensional sample covariance matrices*, Ann. Probab. 26(1) (1998),
  316--345, Lemma 2.7.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Deterministic-Equivalent Expectation Approximation and Proof of Main Theorem -/

private lemma ofReal_smul_eq_real_smul_priv {M : ℕ} (c : ℝ) (A : Matrix (Fin M) (Fin M) ℂ) :
    (c : ℂ) • A = c • A := by
  ext i j; simp [Complex.real_smul]

private lemma posSemidef_erase_vecMulVec_priv {M K : ℕ} (i : Fin K) (v : Fin K → Fin M → ℂ) :
    ((((1 / (M : ℝ) : ℝ) : ℂ) • ∑ j ∈ Finset.univ.erase i,
        Matrix.vecMulVec (v j) (star (v j)))).PosSemidef := by
  rw [ofReal_smul_eq_real_smul_priv]
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun j _ ↦ Matrix.posSemidef_vecMulVec_self_star (v j)

private lemma sampleCov_erase_add_self_comm_priv {M K : ℕ} (S : Matrix (Fin M) (Fin M) ℂ)
    (σSq : ℝ) (i : Fin K) (v : Fin K → Fin M → ℂ) :
    ((((1 / (M : ℝ) : ℝ) : ℂ) • ∑ j ∈ Finset.univ.erase i,
        Matrix.vecMulVec (v j) (star (v j))) + S +
      ((1 / (M : ℝ) : ℝ) : ℂ) • Matrix.vecMulVec (v i) (star (v i)) + (σSq : ℂ) • 1) =
      sampleCovMatrix v + S + (σSq : ℂ) • 1 := by
  have h := sampleCovMatrix_eq_leaveOneOut_add S σSq i v
  rw [h]; abel

private lemma norm_normalized_trace_mul_le_of_opNorm {M : ℕ}
    {C_A C_B : ℝ} {A B : Matrix (Fin M) (Fin M) ℂ}
    (hA : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ C_A)
    (hB : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ C_B) :
    ‖((1 / (M : ℝ) : ℝ) : ℂ) * (A * B).trace‖ ≤ max C_A 0 * max C_B 0 := by
  open scoped Matrix.Norms.L2Operator in
  have hnorm : ‖((Fintype.card (Fin M) : ℕ) : ℂ)⁻¹ * (A * B).trace‖ ≤ ‖A * B‖ :=
    Matrix.norm_normalized_trace_le_l2_opNorm (A * B)
  have hcoe : ((1 / (M : ℝ) : ℝ) : ℂ) = ((Fintype.card (Fin M) : ℕ) : ℂ)⁻¹ := by
    simp [Fintype.card_fin, one_div]
  rw [hcoe]
  refine hnorm.trans ?_
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_mul]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hA.trans (le_max_left _ _)) (hB.trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _))

private lemma measurable_matrix_mul_const_left {α : Type*} [MeasurableSpace α] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) ℂ) {f : α → Matrix (Fin M) (Fin M) ℂ} (hf : Measurable f) :
    Measurable (fun x ↦ W * f x) := by
  refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_pi_apply c).comp ((measurable_pi_apply k).comp hf)).const_mul (W r k)

private lemma measurable_matrix_mul_const_right {α : Type*} [MeasurableSpace α] {M : ℕ}
    {f : α → Matrix (Fin M) (Fin M) ℂ} (hf : Measurable f) (W : Matrix (Fin M) (Fin M) ℂ) :
    Measurable (fun x ↦ f x * W) := by
  refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_pi_apply k).comp ((measurable_pi_apply r).comp hf)).mul_const (W k c)

private lemma measurable_matrix_sub_priv {α : Type*} [MeasurableSpace α] {M : ℕ}
    {f g : α → Matrix (Fin M) (Fin M) ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x - g x) := by
  refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
  exact ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp hf)).sub
    ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp hg))

private lemma measurable_matrix_trace {α : Type*} [MeasurableSpace α] {M : ℕ}
    {f : α → Matrix (Fin M) (Fin M) ℂ} (hf : Measurable f) :
    Measurable (fun x ↦ (f x).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hf)

private lemma measurable_quadForm_priv {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {v : Ω → Fin M → ℂ} {C : Ω → Matrix (Fin M) (Fin M) ℂ}
    (hv : Measurable v) (hC : Measurable C) :
    Measurable (fun ω ↦ star (v ω) ⬝ᵥ (C ω *ᵥ v ω)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def]
  refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
  refine (Complex.continuous_conj.measurable.comp ((measurable_pi_apply a).comp hv)).mul ?_
  exact Finset.measurable_sum Finset.univ fun b _ ↦
    (((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hC)).mul
      ((measurable_pi_apply b).comp hv))

private lemma indepFun_eval_leaveOneOutCovResolvent_priv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M K : ℕ} (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ)
    {h : Fin K → Ω → Fin M → ℂ} (hMeas : ∀ i, Measurable (h i))
    (hIndep : iIndepFun (fun i ω ↦ h i ω) P) (i : Fin K) :
    IndepFun (h i) (fun ω ↦ leaveOneOutCovResolvent S σSq i (fun j ↦ h j ω)) P := by
  let ψ : ({j : Fin K // j ∈ Finset.univ.erase i} → Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ :=
    fun g ↦ ((((1 / (M : ℝ) : ℝ) : ℂ) • ∑ j : {j : Fin K // j ∈ Finset.univ.erase i},
      Matrix.vecMulVec (g j) (star (g j))) + S +
      (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹
  have hψ_meas : Measurable ψ := by
    have hinv : Measurable (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A⁻¹) := by
      have heq : (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A⁻¹) = fun A ↦ (A.det)⁻¹ • A.adjugate := by
        funext A; rw [Matrix.inv_def, Ring.inverse_eq_inv]
      rw [heq]
      refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      have hdet : Measurable (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A.det) := by
        simp_rw [Matrix.det_apply]
        exact Finset.measurable_sum Finset.univ fun σ _ ↦
          (Finset.measurable_prod Finset.univ fun k _ ↦
            (measurable_pi_apply k).comp (measurable_pi_apply (σ k))).const_smul _
      have hadj : Measurable (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A.adjugate r c) :=
        ((continuous_apply c).comp
          ((continuous_apply r).comp (continuous_id.matrix_adjugate))).measurable
      exact (measurable_inv.comp hdet).mul hadj
    have hsum : Measurable (fun g : {j : Fin K // j ∈ Finset.univ.erase i} → Fin M → ℂ ↦
        ∑ j : {j : Fin K // j ∈ Finset.univ.erase i}, Matrix.vecMulVec (g j) (star (g j))) := by
      refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def]
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      have h1 : Measurable (fun g : {j : Fin K // j ∈ Finset.univ.erase i} → Fin M → ℂ ↦
          g j r) := (measurable_pi_apply r).comp (measurable_pi_apply j)
      have h2 : Measurable (fun g : {j : Fin K // j ∈ Finset.univ.erase i} → Fin M → ℂ ↦
          (starRingEnd ℂ) (g j c)) :=
        Complex.continuous_conj.measurable.comp
          ((measurable_pi_apply c).comp (measurable_pi_apply j))
      exact h1.mul h2
    have hshift : Measurable (fun g : {j : Fin K // j ∈ Finset.univ.erase i} → Fin M → ℂ ↦
        (((1 / (M : ℝ) : ℝ) : ℂ) • ∑ j : {j : Fin K // j ∈ Finset.univ.erase i},
          Matrix.vecMulVec (g j) (star (g j))) + S +
        (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
      refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact (((measurable_pi_apply c).comp ((measurable_pi_apply r).comp hsum)).const_mul _
        |>.add_const _).add_const _
    exact hinv.comp hshift
  have hfin := hIndep.indepFun_finset {i} (Finset.univ.erase i)
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i Finset.univ)) hMeas
  have hcomp := hfin.comp
    (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : {j // j ∈ ({i} : Finset _)}))
    hψ_meas
  have hL : ((fun (x : {j // j ∈ ({i} : Finset (Fin K))} → Fin M → ℂ) ↦
        x ⟨i, Finset.mem_singleton_self i⟩) ∘
      fun ω j ↦ h j.val ω) = h i := rfl
  have hR : (ψ ∘ fun ω (j : {j : Fin K // j ∈ Finset.univ.erase i}) ↦ h j.val ω) =
      fun ω ↦ leaveOneOutCovResolvent S σSq i (fun j ↦ h j ω) := by
    funext ω
    dsimp only [Function.comp_apply, ψ]
    have hsum_eq : ∑ j : {j : Fin K // j ∈ Finset.univ.erase i},
          Matrix.vecMulVec (h j.val ω) (star (h j.val ω)) =
        ∑ j ∈ Finset.univ.erase i, Matrix.vecMulVec (h j ω) (star (h j ω)) :=
      Finset.sum_coe_sort (Finset.univ.erase i) (fun j ↦ Matrix.vecMulVec (h j ω) (star (h j ω)))
    rw [hsum_eq]
    rfl
  rwa [hL, hR] at hcomp

private lemma norm_trace_mul_leaveOneOut_sub_sampleCovResolvent_le {M K : ℕ}
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef) {σSq : ℝ} (hσ : 0 < σSq)
    (i : Fin K) (v : Fin K → Fin M → ℂ) (W : Matrix (Fin M) (Fin M) ℂ) :
    ‖(W * (leaveOneOutCovResolvent S σSq i v - sampleCovResolvent S σSq v)).trace‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W‖ * σSq⁻¹ := by
  have hbase := norm_trace_mul_inv_sub_rankOne_le
    ((posSemidef_erase_vecMulVec_priv i v).add hS)
    hσ (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ)) (v i) W
  have hS_eq := sampleCov_erase_add_self_comm_priv S σSq i v
  have hneg : (W * (leaveOneOutCovResolvent S σSq i v - sampleCovResolvent S σSq v)).trace =
      -(W * (sampleCovResolvent S σSq v - leaveOneOutCovResolvent S σSq i v)).trace := by
    rw [← Matrix.trace_neg, ← Matrix.mul_neg]
    congr 2; abel
  rw [hneg, norm_neg]
  have hsc : sampleCovResolvent S σSq v = (sampleCovMatrix v + S + (σSq : ℂ) • 1)⁻¹ := rfl
  have hloo : leaveOneOutCovResolvent S σSq i v =
      ((((1 / (M : ℝ) : ℝ) : ℂ) • ∑ j ∈ Finset.univ.erase i,
        Matrix.vecMulVec (v j) (star (v j))) + S + (σSq : ℂ) • 1)⁻¹ := rfl
  rw [hsc, hloo]
  simpa only [hS_eq] using hbase

private lemma norm_normalized_trace_sampleCovResolvent_sub_replace_le {M K : ℕ}
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef) {σSq C_W : ℝ} (hσ : 0 < σSq)
    (W : Matrix (Fin M) (Fin M) ℂ) (hW : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W‖ ≤ C_W)
    (i : Fin K) (x x' : Fin K → Fin M → ℂ) (hxx' : ∀ l, l ≠ i → x l = x' l) :
    ‖((1 / (M : ℝ) : ℝ) : ℂ) * (W * sampleCovResolvent S σSq x).trace -
        ((1 / (M : ℝ) : ℝ) : ℂ) * (W * sampleCovResolvent S σSq x').trace‖ ≤
      2 * max C_W 0 * σSq⁻¹ / (M : ℝ) := by
  have herase : ∑ l ∈ Finset.univ.erase i, Matrix.vecMulVec (x l) (star (x l)) =
      ∑ l ∈ Finset.univ.erase i, Matrix.vecMulVec (x' l) (star (x' l)) :=
    Finset.sum_congr rfl fun l hl ↦ by rw [hxx' l (Finset.ne_of_mem_erase hl)]
  have hdiff := norm_trace_mul_inv_sub_rankOne_replace_le
    ((posSemidef_erase_vecMulVec_priv i x).add hS)
    hσ (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ)) (x i) (x' i) W
  have h1 := sampleCov_erase_add_self_comm_priv S σSq i x
  have h2 := sampleCov_erase_add_self_comm_priv S σSq i x'
  rw [← herase] at h2
  rw [h1, h2] at hdiff
  rw [← mul_sub, ← Matrix.trace_sub, ← Matrix.mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have htr_le : ‖(W * (sampleCovResolvent S σSq x - sampleCovResolvent S σSq x')).trace‖ ≤
      2 * max C_W 0 * σSq⁻¹ := by
    refine hdiff.trans ?_
    have hWn := hW.trans (le_max_left C_W 0)
    have hinv_nn : 0 ≤ σSq⁻¹ := inv_nonneg.mpr hσ.le
    nlinarith
  calc (1 / (M : ℝ)) *
        ‖(W * (sampleCovResolvent S σSq x - sampleCovResolvent S σSq x')).trace‖
      ≤ (1 / (M : ℝ)) * (2 * max C_W 0 * σSq⁻¹) := mul_le_mul_of_nonneg_left htr_le (by positivity)
    _ = 2 * max C_W 0 * σSq⁻¹ / (M : ℝ) := by ring

private lemma norm_integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf_m : AEStronglyMeasurable f P)
    (hg_m : AEStronglyMeasurable g P) (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P)
    (hg : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) P ∧
      ∫ ω, ‖f ω‖ * ‖g ω‖ ∂P ≤
        Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P) := by
  have hfg_int : Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) P := by
    refine ((hf.add hg).const_mul (1 / 2 : ℝ)).mono'
      (hf_m.norm.mul hg_m.norm) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h2 := two_mul_le_add_sq ‖f ω‖ ‖g ω‖
    dsimp only [Pi.add_apply]
    linarith
  refine ⟨hfg_int, ?_⟩
  set A : ℝ := ∫ ω, ‖f ω‖ ^ 2 ∂P
  set B : ℝ := ∫ ω, ‖g ω‖ ^ 2 ∂P
  set I : ℝ := ∫ ω, ‖f ω‖ * ‖g ω‖ ∂P
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * I + B := fun t ↦ by
    have hnn : 0 ≤ ∫ ω, (t * ‖f ω‖ - ‖g ω‖) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (t * ‖f ω‖ - ‖g ω‖) ^ 2) =
        fun ω ↦ (t ^ 2 * ‖f ω‖ ^ 2 - (2 * t) * (‖f ω‖ * ‖g ω‖)) + ‖g ω‖ ^ 2 := by
      funext ω; ring
    have h1 : Integrable (fun ω ↦ t ^ 2 * ‖f ω‖ ^ 2 - (2 * t) * (‖f ω‖ * ‖g ω‖)) P :=
      (hf.const_mul _).sub (hfg_int.const_mul _)
    rw [hexp, integral_add h1 hg, integral_sub (hf.const_mul _) (hfg_int.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    dsimp only [A, B, I] at hnn ⊢
    linarith
  have hsq : I ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have h0 : I ≤ 0 := by
        have hq := fun t : ℝ ↦ hquad t
        simp_rw [hA0, mul_zero, zero_sub] at hq
        by_contra hI_pos
        push Not at hI_pos
        have := hq ((B + 1) / (2 * I))
        have hcancel : -(2 * ((B + 1) / (2 * I)) * I) + B = -1 := by field_simp; ring
        linarith
      have hI0 : I = 0 := le_antisymm h0 hI_nn
      rw [hI0, hA0]; norm_num
    · have hq := hquad (I / A)
      have hmul := mul_le_mul_of_nonneg_left hq hA_nn
      have hid : A * ((I / A) ^ 2 * A - 2 * (I / A) * I + B) = A * B - I ^ 2 := by
        field_simp; ring
      rw [mul_zero, hid] at hmul
      linarith
  calc I ≤ Real.sqrt (A * B) := Real.le_sqrt_of_sq_le hsq
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA_nn B

private lemma l2_leaveOneOut_quadForm_sub_expected_trace_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K : ℕ} (hM : 1 ≤ M) {C_ratio C_R σSq : ℝ}
    (hRatio : (K : ℝ) / (M : ℝ) ≤ C_ratio)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hR_psd : ∀ i, (R i).PosSemidef)
    (hR_norm : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R i)‖ ≤ C_R)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS_psd : S.PosSemidef) (hσ : 0 < σSq)
    {h : Fin K → Ω → Fin M → ℂ} (hMeas : ∀ i, Measurable (h i))
    (hLaw : ∀ i, HasLaw (h i) (properComplexGaussianMeasure 0 (R i)) P)
    (hIndep : iIndepFun (fun i ω ↦ h i ω) P)
    (eTilde : Fin K → ℝ)
    (heTilde : ∀ i, eTilde i =
      ∫ ω, (1 / (M : ℝ)) * (R i * sampleCovResolvent S σSq (fun j ↦ h j ω)).trace.re ∂P)
    (i : Fin K) :
    let qHat : Ω → ℂ := fun ω ↦ ((1 / (M : ℝ) : ℝ) : ℂ) *
      (star (h i ω) ⬝ᵥ (leaveOneOutCovResolvent S σSq i (fun j ↦ h j ω) *ᵥ h i ω))
    Integrable (fun ω ↦ ‖(eTilde i : ℂ) - qHat ω‖ ^ 2) P ∧
      ∫ ω, ‖(eTilde i : ℂ) - qHat ω‖ ^ 2 ∂P ≤
        (21 + 6 * max C_ratio 0) * (max C_R 0) ^ 2 * (σSq⁻¹) ^ 2 / (M : ℝ) := by
  intro qHat
  have hv_meas : Measurable (fun ω (j : Fin K) ↦ h j ω) := measurable_pi_iff.mpr hMeas
  let g_i : (Fin K → Fin M → ℂ) → ℂ :=
    fun v ↦ ((1 / (M : ℝ) : ℝ) : ℂ) * (R i * sampleCovResolvent S σSq v).trace
  have hg_meas : Measurable g_i :=
    (measurable_matrix_trace (measurable_matrix_mul_const_left (R i)
      (measurable_sampleCovResolvent M K S σSq))).const_mul _
  have hg_bound : ∀ v, ‖g_i v‖ ≤ max C_R 0 * σSq⁻¹ := fun v ↦
    (norm_normalized_trace_mul_le_of_opNorm (hR_norm i)
      (opNorm_sampleCovResolvent_le hS_psd hσ v)).trans_eq
      (by rw [max_eq_left (inv_nonneg.mpr hσ.le)])
  have hg_int : Integrable (fun ω ↦ g_i (fun j ↦ h j ω)) P :=
    Integrable.of_bound (hg_meas.comp hv_meas).aestronglyMeasurable (max C_R 0 * σSq⁻¹)
      (Eventually.of_forall fun ω ↦ hg_bound _)
  have hg_lp : MemLp (fun ω ↦ g_i (fun j ↦ h j ω)) 2 P :=
    MemLp.of_bound (hg_meas.comp hv_meas).aestronglyMeasurable (max C_R 0 * σSq⁻¹)
      (Eventually.of_forall fun ω ↦ hg_bound _)
  have he_eq_complex : (eTilde i : ℂ) = ∫ ω, g_i (fun j ↦ h j ω) ∂P := by
    have him : (∫ ω, g_i (fun j ↦ h j ω) ∂P).im = 0 := by
      have him_comm : (∫ ω, g_i (fun j ↦ h j ω) ∂P).im =
          ∫ ω, (g_i (fun j ↦ h j ω)).im ∂P := by
        simpa using (Complex.imCLM.integral_comp_comm hg_int).symm
      rw [him_comm]
      have hzero : (fun ω ↦ (g_i (fun j ↦ h j ω)).im) = fun _ ↦ 0 := funext fun ω ↦ by
        simp only [g_i, Complex.im_ofReal_mul]
        rw [im_trace_mul_eq_zero_of_posSemidef (hR_psd i)
          (sampleCovResolvent_posDef hS_psd hσ _).posSemidef, mul_zero]
      rw [hzero, integral_zero]
    have hre_comm : (∫ ω, g_i (fun j ↦ h j ω) ∂P).re =
        ∫ ω, (1 / (M : ℝ)) * (R i * sampleCovResolvent S σSq (fun j ↦ h j ω)).trace.re ∂P := by
      simpa [g_i, Complex.re_ofReal_mul] using (Complex.reCLM.integral_comp_comm hg_int).symm
    exact Complex.ext
      (by rw [Complex.ofReal_re, hre_comm, heTilde i]) (by rw [Complex.ofReal_im, him])
  let A_i : Ω → Matrix (Fin M) (Fin M) ℂ :=
    fun ω ↦ leaveOneOutCovResolvent S σSq i (fun j ↦ h j ω)
  have hA_meas : Measurable A_i := (measurable_leaveOneOutCovResolvent M K S σSq i).comp hv_meas
  have hA_norm : ∀ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A_i ω)‖ ≤ σSq⁻¹ := fun ω ↦
    opNorm_leaveOneOutCovResolvent_le hS_psd hσ i _
  have hA_indep : IndepFun (h i) A_i P :=
    indepFun_eval_leaveOneOutCovResolvent_priv S σSq hMeas hIndep i
  let d1 : Ω → ℂ := fun ω ↦ qHat ω - ((1 / (M : ℝ) : ℝ) : ℂ) * (A_i ω * R i).trace
  let d2 : Ω → ℂ := fun ω ↦ ((1 / (M : ℝ) : ℝ) : ℂ) * (R i * (A_i ω -
    sampleCovResolvent S σSq (fun j ↦ h j ω))).trace
  let d3 : Ω → ℂ := fun ω ↦ g_i (fun j ↦ h j ω) - (eTilde i : ℂ)
  obtain ⟨hd1_int, hd1_le⟩ :=
    integral_norm_quadForm_sub_trace_sq_le_indep_properComplexGaussian
      hM (hR_psd i) (hR_norm i) hA_meas hA_norm (hLaw i) hA_indep
  have hd1_le' : ∫ ω, ‖d1 ω‖ ^ 2 ∂P ≤ 6 * (max C_R 0) ^ 2 * (σSq⁻¹) ^ 2 / (M : ℝ) := by
    simpa only [d1, A_i, qHat, max_eq_left (inv_nonneg.mpr hσ.le)] using hd1_le
  have hd2_meas : Measurable d2 :=
    (measurable_matrix_trace (measurable_matrix_mul_const_left (R i)
      (measurable_matrix_sub_priv hA_meas
        ((measurable_sampleCovResolvent M K S σSq).comp hv_meas)))).const_mul _
  have hd2_bound : ∀ ω, ‖d2 ω‖ ≤ max C_R 0 * σSq⁻¹ / (M : ℝ) := fun ω ↦ by
    have htr := norm_trace_mul_leaveOneOut_sub_sampleCovResolvent_le
      hS_psd hσ i (fun j ↦ h j ω) (R i)
    have htr' : ‖(R i * (A_i ω - sampleCovResolvent S σSq (fun j ↦ h j ω))).trace‖ ≤
        max C_R 0 * σSq⁻¹ :=
      htr.trans (mul_le_mul_of_nonneg_right ((hR_norm i).trans (le_max_left _ _))
        (inv_nonneg.mpr hσ.le))
    dsimp only [d2]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (1 / (M : ℝ)) * ‖(R i * (A_i ω - sampleCovResolvent S σSq (fun j ↦ h j ω))).trace‖
        ≤ (1 / (M : ℝ)) * (max C_R 0 * σSq⁻¹) := mul_le_mul_of_nonneg_left htr' (by positivity)
      _ = max C_R 0 * σSq⁻¹ / (M : ℝ) := by ring
  have hd2_int : Integrable (fun ω ↦ ‖d2 ω‖ ^ 2) P :=
    Integrable.of_bound (hd2_meas.norm.pow_const 2).aestronglyMeasurable
      ((max C_R 0 * σSq⁻¹ / (M : ℝ)) ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hd2_bound ω) 2)
  have hd2_le : ∫ ω, ‖d2 ω‖ ^ 2 ∂P ≤ (max C_R 0) ^ 2 * (σSq⁻¹) ^ 2 / (M : ℝ) := by
    have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    calc ∫ ω, ‖d2 ω‖ ^ 2 ∂P
        ≤ ∫ _ω, (max C_R 0 * σSq⁻¹ / (M : ℝ)) ^ 2 ∂P :=
          integral_mono hd2_int (integrable_const _) fun ω ↦
            pow_le_pow_left₀ (norm_nonneg _) (hd2_bound ω) 2
      _ = (max C_R 0) ^ 2 * (σSq⁻¹) ^ 2 / ((M : ℝ) ^ 2) := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
      _ ≤ (max C_R 0) ^ 2 * (σSq⁻¹) ^ 2 / (M : ℝ) := by
          gcongr; exact le_self_pow₀ hM_ge1 (by norm_num)
  have hd3_int : Integrable (fun ω ↦ ‖d3 ω‖ ^ 2) P := by
    refine ((hg_lp.sub (memLp_const _)).integrable_norm_pow (by norm_num)).congr
      (Eventually.of_forall fun ω ↦ rfl)
  have hd3_le : ∫ ω, ‖d3 ω‖ ^ 2 ∂P ≤
      2 * max C_ratio 0 * (max C_R 0) ^ 2 * (σSq⁻¹) ^ 2 / (M : ℝ) := by
    have hvar := integral_norm_sub_mean_sq_le_of_bounded_differences
      (fun j ↦ (hMeas j).aemeasurable) hIndep hg_meas hg_lp (by positivity)
      (fun j x x' hxx' ↦ norm_normalized_trace_sampleCovResolvent_sub_replace_le
        hS_psd hσ (R i) (hR_norm i) j x x' hxx')
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
    have hK_le : (K : ℝ) ≤ max C_ratio 0 * (M : ℝ) :=
      (div_le_iff₀ hM_pos).mp (hRatio.trans (le_max_left _ _))
    calc ∫ ω, ‖d3 ω‖ ^ 2 ∂P
        = ∫ ω, ‖g_i (fun j ↦ h j ω) - ∫ ω', g_i (fun j ↦ h j ω') ∂P‖ ^ 2 ∂P := by
          simp only [d3, he_eq_complex]
      _ ≤ (K : ℝ) * (2 * max C_R 0 * σSq⁻¹ / (M : ℝ)) ^ 2 / 2 := hvar
      _ ≤ (max C_ratio 0 * (M : ℝ)) * (2 * max C_R 0 * σSq⁻¹ / (M : ℝ)) ^ 2 / 2 := by gcongr
      _ = 2 * max C_ratio 0 * (max C_R 0) ^ 2 * (σSq⁻¹) ^ 2 / (M : ℝ) := by field_simp
  have hsum_eq : ∀ ω, (eTilde i : ℂ) - qHat ω = -(d1 ω + d2 ω + d3 ω) := fun ω ↦ by
    dsimp only [d1, d2, d3, g_i, A_i, qHat]
    rw [Matrix.trace_mul_comm (leaveOneOutCovResolvent S σSq i (fun j ↦ h j ω)) (R i),
      Matrix.mul_sub, Matrix.trace_sub, mul_sub]
    ring
  have hpt : ∀ ω, ‖(eTilde i : ℂ) - qHat ω‖ ^ 2 ≤
      3 * ‖d1 ω‖ ^ 2 + 3 * ‖d2 ω‖ ^ 2 + 3 * ‖d3 ω‖ ^ 2 := fun ω ↦ by
    rw [hsum_eq ω, norm_neg]
    have htri : ‖d1 ω + d2 ω + d3 ω‖ ≤ ‖d1 ω‖ + ‖d2 ω‖ + ‖d3 ω‖ := by
      linarith [norm_add_le (d1 ω + d2 ω) (d3 ω), norm_add_le (d1 ω) (d2 ω)]
    have hsq1 : ‖d1 ω + d2 ω + d3 ω‖ ^ 2 ≤ (‖d1 ω‖ + ‖d2 ω‖ + ‖d3 ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖d1 ω‖ - ‖d2 ω‖), sq_nonneg (‖d2 ω‖ - ‖d3 ω‖),
      sq_nonneg (‖d1 ω‖ - ‖d3 ω‖)]
  have hdiff_meas : AEStronglyMeasurable (fun ω ↦ ‖(eTilde i : ℂ) - qHat ω‖ ^ 2) P :=
    ((measurable_const.sub
      ((measurable_quadForm_priv (hMeas i) hA_meas).const_mul _)).norm.pow_const
      2).aestronglyMeasurable
  have hd1_int' : Integrable (fun ω ↦ ‖d1 ω‖ ^ 2) P := by
    simpa only [d1, A_i, qHat] using hd1_int
  have hdom_int : Integrable (fun ω ↦ 3 * ‖d1 ω‖ ^ 2 + 3 * ‖d2 ω‖ ^ 2 + 3 * ‖d3 ω‖ ^ 2) P :=
    ((hd1_int'.const_mul 3).add (hd2_int.const_mul 3)).add (hd3_int.const_mul 3)
  have hdiff_int : Integrable (fun ω ↦ ‖(eTilde i : ℂ) - qHat ω‖ ^ 2) P :=
    hdom_int.mono' hdiff_meas (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hdiff_int, ?_⟩
  calc ∫ ω, ‖(eTilde i : ℂ) - qHat ω‖ ^ 2 ∂P
      ≤ ∫ ω, (3 * ‖d1 ω‖ ^ 2 + 3 * ‖d2 ω‖ ^ 2 + 3 * ‖d3 ω‖ ^ 2) ∂P :=
        integral_mono hdiff_int hdom_int hpt
    _ = 3 * ∫ ω, ‖d1 ω‖ ^ 2 ∂P + 3 * ∫ ω, ‖d2 ω‖ ^ 2 ∂P + 3 * ∫ ω, ‖d3 ω‖ ^ 2 ∂P := by
        rw [integral_add (f := fun ω ↦ 3 * ‖d1 ω‖ ^ 2 + 3 * ‖d2 ω‖ ^ 2)
            ((hd1_int'.const_mul 3).add (hd2_int.const_mul 3)) (hd3_int.const_mul 3),
          integral_add (f := fun ω ↦ 3 * ‖d1 ω‖ ^ 2) (hd1_int'.const_mul 3) (hd2_int.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ 3 * (6 * (max C_R 0) ^ 2 * (σSq⁻¹) ^ 2 / (M : ℝ)) +
          3 * ((max C_R 0) ^ 2 * (σSq⁻¹) ^ 2 / (M : ℝ)) +
          3 * (2 * max C_ratio 0 * (max C_R 0) ^ 2 * (σSq⁻¹) ^ 2 / (M : ℝ)) := by linarith
    _ = (21 + 6 * max C_ratio 0) * (max C_R 0) ^ 2 * (σSq⁻¹) ^ 2 / (M : ℝ) := by ring

private lemma trace_mul_vecMulVec_eq_dotProduct_priv {M : ℕ}
    (A : Matrix (Fin M) (Fin M) ℂ) (u v : Fin M → ℂ) :
    (A * Matrix.vecMulVec u (star v)).trace = star v ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

private lemma integral_quadForm_mul_eq_trace_priv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} {C_A : ℝ} {R M_WT : Matrix (Fin M) (Fin M) ℂ} (hR_psd : R.PosSemidef)
    {B : Ω → Matrix (Fin M) (Fin M) ℂ} {v : Ω → Fin M → ℂ}
    (hA_meas : Measurable (fun ω ↦ B ω * M_WT))
    (hA_norm : ∀ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (B ω * M_WT)‖ ≤ C_A)
    (hLaw : HasLaw v (properComplexGaussianMeasure 0 R) P)
    (hA_indep : IndepFun v (fun ω ↦ B ω * M_WT) P) :
    ∫ ω, ((1 / (M : ℝ) : ℝ) : ℂ) * (star (v ω) ⬝ᵥ ((B ω * M_WT) *ᵥ v ω)) ∂P =
      ∫ ω, ((1 / (M : ℝ) : ℝ) : ℂ) * (M_WT * R * B ω).trace ∂P := by
  have hq := integral_quadForm_indep_properComplexGaussian
    hR_psd hA_meas hA_norm hLaw hA_indep
  have heq1 : ∫ ω, ((1 / (M : ℝ) : ℝ) : ℂ) * (star (v ω) ⬝ᵥ ((B ω * M_WT) *ᵥ v ω)) ∂P =
      ((1 / (M : ℝ) : ℝ) : ℂ) * ∫ ω, star (v ω) ⬝ᵥ ((B ω * M_WT) *ᵥ v ω) ∂P :=
    integral_const_mul _ _
  have heq2 : ∫ ω, ((1 / (M : ℝ) : ℝ) : ℂ) * (M_WT * R * B ω).trace ∂P =
      ((1 / (M : ℝ) : ℝ) : ℂ) * ∫ ω, ((B ω * M_WT) * R).trace ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    exact congrArg (((1 / (M : ℝ) : ℝ) : ℂ) * ·)
      (by rw [Matrix.trace_mul_comm (M_WT * R) (B ω), Matrix.mul_assoc])
  rw [heq1, heq2, hq]

private lemma term_integral_bound_priv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K : ℕ} (hM : 1 ≤ M) {C_ratio C_R C_W σSq : ℝ}
    (hRatio : (K : ℝ) / (M : ℝ) ≤ C_ratio)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hR_psd : ∀ i, (R i).PosSemidef)
    (hR_norm : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R i)‖ ≤ C_R)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS_psd : S.PosSemidef) (hσ : 0 < σSq)
    (W : Matrix (Fin M) (Fin M) ℂ) (hW_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W‖ ≤ C_W)
    {h : Fin K → Ω → Fin M → ℂ} (hMeas : ∀ i, Measurable (h i))
    (hLaw : ∀ i, HasLaw (h i) (properComplexGaussianMeasure 0 (R i)) P)
    (hIndep : iIndepFun (fun i ω ↦ h i ω) P)
    (eTilde : Fin K → ℝ) (heTilde_nn : ∀ i, 0 ≤ eTilde i)
    (heTilde_eq : ∀ i, eTilde i =
      ∫ ω, (1 / (M : ℝ)) * (R i * sampleCovResolvent S σSq (fun j ↦ h j ω)).trace.re ∂P)
    (i : Fin K) :
    let T_det := detEquivResolvent R S σSq eTilde
    let term_i : Ω → ℂ := fun ω ↦
      ((1 / (M : ℝ) : ℝ) : ℂ) *
        (W * T_det * Matrix.vecMulVec (h i ω) (star (h i ω)) *
          sampleCovResolvent S σSq (fun j ↦ h j ω)).trace -
      ((1 / (1 + eTilde i) : ℝ) : ℂ) * (((1 / (M : ℝ) : ℝ) : ℂ) *
        (W * T_det * R i * sampleCovResolvent S σSq (fun j ↦ h j ω)).trace)
    Integrable term_i P ∧
      ‖∫ ω, term_i ω ∂P‖ ≤ max C_W 0 * max C_R 0 *
        ((σSq⁻¹) ^ 2 + max C_R 0 * (σSq⁻¹) ^ 3 * Real.sqrt (14 * (21 + 6 * max C_ratio 0))) /
        Real.sqrt (M : ℝ) := by
  intro T_det term_i
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hsqrt_le : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
    calc Real.sqrt (M : ℝ) ≤ Real.sqrt ((M : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (le_self_pow₀ hM_ge1 (by norm_num))
      _ = (M : ℝ) := Real.sqrt_sq hM_pos.le
  have hv_meas : Measurable (fun ω (j : Fin K) ↦ h j ω) := measurable_pi_iff.mpr hMeas
  have hT_det_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) T_det‖ ≤ σSq⁻¹ :=
    detEquivResolvent_opNorm_le hR_psd hS_psd hσ heTilde_nn
  let B_i : Ω → Matrix (Fin M) (Fin M) ℂ :=
    fun ω ↦ leaveOneOutCovResolvent S σSq i (fun j ↦ h j ω)
  have hB_meas : Measurable B_i := (measurable_leaveOneOutCovResolvent M K S σSq i).comp hv_meas
  have hB_norm : ∀ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (B_i ω)‖ ≤ σSq⁻¹ := fun ω ↦
    opNorm_leaveOneOutCovResolvent_le hS_psd hσ i _
  have hB_indep : IndepFun (h i) B_i P :=
    indepFun_eval_leaveOneOutCovResolvent_priv S σSq hMeas hIndep i
  let A_i : Ω → Matrix (Fin M) (Fin M) ℂ := fun ω ↦ B_i ω * (W * T_det)
  have hA_meas : Measurable A_i := measurable_matrix_mul_const_right hB_meas (W * T_det)
  have hA_norm : ∀ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A_i ω)‖ ≤ max C_W 0 * (σSq⁻¹) ^ 2 :=
    fun ω ↦ by
      dsimp only [A_i]; rw [map_mul, map_mul]
      have hWT : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W * Matrix.toEuclideanCLM (𝕜 := ℂ) T_det‖ ≤
          max C_W 0 * σSq⁻¹ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hW_norm.trans (le_max_left _ _)) hT_det_norm
          (norm_nonneg _) (le_max_right _ _))
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hB_norm ω) hWT (norm_nonneg _) (inv_nonneg.mpr hσ.le))).trans_eq (by ring)
  have hA_indep : IndepFun (h i) A_i P :=
    hB_indep.comp measurable_id (measurable_matrix_mul_const_right measurable_id (W * T_det))
  let qHat : Ω → ℂ := fun ω ↦ ((1 / (M : ℝ) : ℝ) : ℂ) * (star (h i ω) ⬝ᵥ (B_i ω *ᵥ h i ω))
  let α_i : Ω → ℂ := fun ω ↦ ((1 / (M : ℝ) : ℝ) : ℂ) * (star (h i ω) ⬝ᵥ (A_i ω *ᵥ h i ω))
  have hpush : ∀ ω, ((1 / (M : ℝ) : ℝ) : ℂ) *
        (W * T_det * Matrix.vecMulVec (h i ω) (star (h i ω)) *
          sampleCovResolvent S σSq (fun j ↦ h j ω)).trace =
      α_i ω / (1 + qHat ω) := fun ω ↦ by
    let P_i : Matrix (Fin M) (Fin M) ℂ :=
      (((1 / (M : ℝ) : ℝ) : ℂ) • ∑ j ∈ Finset.univ.erase i,
        Matrix.vecMulVec (h j ω) (star (h j ω))) + S + (σSq : ℂ) • 1
    have hPi_pd : P_i.PosDef :=
      posDef_add_ofReal_smul_one ((posSemidef_erase_vecMulVec_priv i _).add hS_psd) hσ
    have hpt_id := vecMulVec_mul_inv_add_smul_vecMulVec_posDef hPi_pd
      (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ)) (h i ω)
    have hS_eq := sampleCovMatrix_eq_leaveOneOut_add S σSq i (fun j ↦ h j ω)
    have hmul_eq : W * T_det * Matrix.vecMulVec (h i ω) (star (h i ω)) *
          sampleCovResolvent S σSq (fun j ↦ h j ω) =
        (1 + qHat ω)⁻¹ • (W * T_det * Matrix.vecMulVec (h i ω) (star (h i ω)) * B_i ω) := by
      have hres_eq : sampleCovResolvent S σSq (fun j ↦ h j ω) =
          (P_i + ((1 / (M : ℝ) : ℝ) : ℂ) • Matrix.vecMulVec (h i ω) (star (h i ω)))⁻¹ :=
        congrArg (·⁻¹) hS_eq
      rw [hres_eq, Matrix.mul_assoc (W * T_det), hpt_id, Matrix.mul_smul, ← Matrix.mul_assoc]
      rfl
    have htr_star : (W * T_det * Matrix.vecMulVec (h i ω) (star (h i ω)) * B_i ω).trace =
        star (h i ω) ⬝ᵥ (A_i ω *ᵥ h i ω) := by
      rw [Matrix.trace_mul_comm (W * T_det * Matrix.vecMulVec (h i ω) (star (h i ω))) (B_i ω),
        ← Matrix.mul_assoc]
      exact trace_mul_vecMulVec_eq_dotProduct_priv (A_i ω) (h i ω) (h i ω)
    rw [hmul_eq, Matrix.trace_smul, smul_eq_mul, htr_star, div_eq_mul_inv]
    dsimp only [α_i]; ring
  have hden_ge1 : ∀ ω, 1 ≤ ‖1 + qHat ω‖ := fun ω ↦ by
    have hPi_pd : ((((1 / (M : ℝ) : ℝ) : ℂ) • ∑ j ∈ Finset.univ.erase i,
        Matrix.vecMulVec (h j ω) (star (h j ω))) + S + (σSq : ℂ) • 1).PosDef :=
      posDef_add_ofReal_smul_one ((posSemidef_erase_vecMulVec_priv i _).add hS_psd) hσ
    have hB_eq : B_i ω = ((((1 / (M : ℝ) : ℝ) : ℂ) • ∑ j ∈ Finset.univ.erase i,
        Matrix.vecMulVec (h j ω) (star (h j ω))) + S + (σSq : ℂ) • 1)⁻¹ := rfl
    dsimp only [qHat]
    rw [hB_eq]
    exact norm_one_add_mul_dotProduct_inv_posDef_ge_one hPi_pd
      (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ)) (h i ω)
  have hα_meas : Measurable α_i := (measurable_quadForm_priv (hMeas i) hA_meas).const_mul _
  have hq_meas : Measurable qHat := (measurable_quadForm_priv (hMeas i) hB_meas).const_mul _
  have hα_int : Integrable α_i P :=
    (integrable_quadForm_of_opNorm_le_properComplexGaussian hA_meas hA_norm (hLaw i)).const_mul _
  have hfirst_int : Integrable (fun ω ↦ α_i ω / (1 + qHat ω)) P := by
    refine hα_int.norm.mono' (hα_meas.div (measurable_const.add hq_meas)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (hden_ge1 ω)
  let snd_i : Ω → ℂ := fun ω ↦ ((1 / (1 + eTilde i) : ℝ) : ℂ) *
    (((1 / (M : ℝ) : ℝ) : ℂ) *
      (W * T_det * R i * sampleCovResolvent S σSq (fun j ↦ h j ω)).trace)
  have hsnd_meas : Measurable snd_i :=
    ((measurable_matrix_trace (measurable_matrix_mul_const_left (W * T_det * R i)
      ((measurable_sampleCovResolvent M K S σSq).comp hv_meas))).const_mul _).const_mul _
  have hWTR_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W * T_det * R i)‖ ≤
      max C_W 0 * σSq⁻¹ * max C_R 0 := by
    rw [map_mul, map_mul]
    have hWT : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W * Matrix.toEuclideanCLM (𝕜 := ℂ) T_det‖ ≤
        max C_W 0 * σSq⁻¹ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hW_norm.trans (le_max_left _ _)) hT_det_norm (norm_nonneg _) (le_max_right _ _))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hWT ((hR_norm i).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
  have hsnd_bound : ∀ ω, ‖snd_i ω‖ ≤ max C_W 0 * max C_R 0 * (σSq⁻¹) ^ 2 := fun ω ↦ by
    have h1e : (1 : ℝ) ≤ 1 + eTilde i := by linarith [heTilde_nn i]
    dsimp only [snd_i]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htr := norm_normalized_trace_mul_le_of_opNorm hWTR_norm
      (opNorm_sampleCovResolvent_le hS_psd hσ (fun j ↦ h j ω))
    rw [max_eq_left (by positivity : 0 ≤ max C_W 0 * σSq⁻¹ * max C_R 0),
      max_eq_left (inv_nonneg.mpr hσ.le)] at htr
    calc (1 / (1 + eTilde i)) *
          ‖((1 / (M : ℝ) : ℝ) : ℂ) *
            (W * T_det * R i * sampleCovResolvent S σSq (fun j ↦ h j ω)).trace‖
        ≤ 1 * (max C_W 0 * σSq⁻¹ * max C_R 0 * σSq⁻¹) :=
          mul_le_mul ((div_le_one (by positivity)).mpr h1e) htr (norm_nonneg _) zero_le_one
      _ = max C_W 0 * max C_R 0 * (σSq⁻¹) ^ 2 := by ring
  have hsnd_int : Integrable snd_i P :=
    Integrable.of_bound hsnd_meas.aestronglyMeasurable
      (max C_W 0 * max C_R 0 * (σSq⁻¹) ^ 2) (Eventually.of_forall hsnd_bound)
  have hterm_eq : term_i = fun ω ↦ α_i ω / (1 + qHat ω) - snd_i ω :=
    funext fun ω ↦ by dsimp only [term_i, snd_i]; rw [hpush ω]
  have hterm_int : Integrable term_i P := by rw [hterm_eq]; exact hfirst_int.sub hsnd_int
  refine ⟨hterm_int, ?_⟩
  let T1_fn : Ω → ℂ := fun ω ↦
    α_i ω * (((eTilde i : ℂ) - qHat ω) / ((1 + qHat ω) * (1 + (eTilde i : ℂ))))
  let T3_fn : Ω → ℂ := fun ω ↦ ((1 / (1 + eTilde i) : ℝ) : ℂ) * (((1 / (M : ℝ) : ℝ) : ℂ) *
    ((W * T_det * R i) * (B_i ω - sampleCovResolvent S σSq (fun j ↦ h j ω))).trace)
  have h1e_ne : (1 : ℂ) + (eTilde i : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [heTilde_nn i])
  have h1q_ne : ∀ ω, 1 + qHat ω ≠ 0 := fun ω ↦ by
    intro h0; have := hden_ge1 ω; rw [h0, norm_zero] at this; linarith
  obtain ⟨hα2_int, hα2_le⟩ := integral_norm_quadForm_sq_le_indep_properComplexGaussian
    hM (hR_psd i) (hR_norm i) hA_meas hA_norm (hLaw i) hA_indep
  have hα2_le' : ∫ ω, ‖α_i ω‖ ^ 2 ∂P ≤ 14 * (max C_R 0) ^ 2 * (max C_W 0 * (σSq⁻¹) ^ 2) ^ 2 := by
    simpa only [α_i, max_eq_left (by positivity : 0 ≤ max C_W 0 * (σSq⁻¹) ^ 2)] using hα2_le
  obtain ⟨hqdiff_int, hqdiff_le⟩ := l2_leaveOneOut_quadForm_sub_expected_trace_le
    hM hRatio hR_psd hR_norm hS_psd hσ hMeas hLaw hIndep eTilde heTilde_eq i
  have hT1_cs := norm_integral_mul_le_sqrt_mul_sqrt hα_meas.aestronglyMeasurable
    (measurable_const.sub hq_meas).aestronglyMeasurable hα2_int hqdiff_int
  have hT1_meas : Measurable T1_fn :=
    hα_meas.mul ((measurable_const.sub hq_meas).div ((measurable_const.add hq_meas).mul
      measurable_const))
  have hT1_pt : ∀ ω, ‖T1_fn ω‖ ≤ ‖α_i ω‖ * ‖(eTilde i : ℂ) - qHat ω‖ := fun ω ↦ by
    dsimp only [T1_fn]
    rw [norm_mul, norm_div]
    have h1e_norm : 1 ≤ ‖(1 : ℂ) + (eTilde i : ℂ)‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [heTilde_nn i])]
      linarith [heTilde_nn i]
    have hden : 1 ≤ ‖(1 + qHat ω) * ((1 : ℂ) + (eTilde i : ℂ))‖ := by
      rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le (hden_ge1 ω) h1e_norm
    exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) hden) (norm_nonneg _)
  have hT1_int : Integrable T1_fn P :=
    hT1_cs.1.mono' hT1_meas.aestronglyMeasurable (Eventually.of_forall hT1_pt)
  have hT1_le : ‖∫ ω, T1_fn ω ∂P‖ ≤ max C_W 0 * (max C_R 0) ^ 2 * (σSq⁻¹) ^ 3 *
      Real.sqrt (14 * (21 + 6 * max C_ratio 0)) / Real.sqrt (M : ℝ) := by
    have h2 := ((norm_integral_le_integral_norm T1_fn).trans
      (integral_mono hT1_int.norm hT1_cs.1 hT1_pt)).trans hT1_cs.2
    have hs1 : Real.sqrt (∫ ω, ‖α_i ω‖ ^ 2 ∂P) ≤
        max C_R 0 * (max C_W 0 * (σSq⁻¹) ^ 2) * Real.sqrt 14 := by
      calc Real.sqrt (∫ ω, ‖α_i ω‖ ^ 2 ∂P)
          ≤ Real.sqrt (14 * (max C_R 0) ^ 2 * (max C_W 0 * (σSq⁻¹) ^ 2) ^ 2) :=
            Real.sqrt_le_sqrt hα2_le'
        _ = Real.sqrt (((max C_R 0 * (max C_W 0 * (σSq⁻¹) ^ 2)) ^ 2) * 14) := by congr 1; ring
        _ = max C_R 0 * (max C_W 0 * (σSq⁻¹) ^ 2) * Real.sqrt 14 := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hs2 : Real.sqrt (∫ ω, ‖(eTilde i : ℂ) - qHat ω‖ ^ 2 ∂P) ≤
        max C_R 0 * σSq⁻¹ * Real.sqrt (21 + 6 * max C_ratio 0) / Real.sqrt (M : ℝ) := by
      calc Real.sqrt (∫ ω, ‖(eTilde i : ℂ) - qHat ω‖ ^ 2 ∂P)
          ≤ Real.sqrt ((21 + 6 * max C_ratio 0) * (max C_R 0) ^ 2 * (σSq⁻¹) ^ 2 / (M : ℝ)) :=
            Real.sqrt_le_sqrt hqdiff_le
        _ = Real.sqrt (((max C_R 0 * σSq⁻¹) ^ 2 * (21 + 6 * max C_ratio 0)) / (M : ℝ)) := by
            congr 1; ring
        _ = max C_R 0 * σSq⁻¹ * Real.sqrt (21 + 6 * max C_ratio 0) / Real.sqrt (M : ℝ) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq (by positivity)]
    have hsqrt_prod : Real.sqrt 14 * Real.sqrt (21 + 6 * max C_ratio 0) =
        Real.sqrt (14 * (21 + 6 * max C_ratio 0)) := (Real.sqrt_mul (by norm_num) _).symm
    refine (h2.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))).trans_eq ?_
    rw [← hsqrt_prod]; ring
  have hT3_meas : Measurable T3_fn :=
    ((measurable_matrix_trace (measurable_matrix_mul_const_left (W * T_det * R i)
      (measurable_matrix_sub_priv hB_meas
        ((measurable_sampleCovResolvent M K S σSq).comp hv_meas)))).const_mul _).const_mul _
  have hT3_pt : ∀ ω, ‖T3_fn ω‖ ≤ max C_W 0 * max C_R 0 * (σSq⁻¹) ^ 2 / (M : ℝ) := fun ω ↦ by
    have hbase := norm_trace_mul_leaveOneOut_sub_sampleCovResolvent_le
      hS_psd hσ i (fun j ↦ h j ω) (W * T_det * R i)
    have htr : ‖((W * T_det * R i) * (B_i ω - sampleCovResolvent S σSq (fun j ↦ h j ω))).trace‖ ≤
        max C_W 0 * max C_R 0 * (σSq⁻¹) ^ 2 :=
      hbase.trans (by
        have hinv_nn : 0 ≤ σSq⁻¹ := inv_nonneg.mpr hσ.le
        exact (mul_le_mul_of_nonneg_right hWTR_norm hinv_nn).trans_eq (by ring))
    have h1e : (1 : ℝ) ≤ 1 + eTilde i := by linarith [heTilde_nn i]
    dsimp only [T3_fn]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc (1 / (1 + eTilde i)) * ((1 / (M : ℝ)) *
          ‖((W * T_det * R i) * (B_i ω - sampleCovResolvent S σSq (fun j ↦ h j ω))).trace‖)
        ≤ 1 * ((1 / (M : ℝ)) * (max C_W 0 * max C_R 0 * (σSq⁻¹) ^ 2)) :=
          mul_le_mul ((div_le_one (by positivity)).mpr h1e)
            (mul_le_mul_of_nonneg_left htr (by positivity)) (by positivity) zero_le_one
      _ = max C_W 0 * max C_R 0 * (σSq⁻¹) ^ 2 / (M : ℝ) := by ring
  have hT3_int : Integrable T3_fn P :=
    Integrable.of_bound hT3_meas.aestronglyMeasurable
      (max C_W 0 * max C_R 0 * (σSq⁻¹) ^ 2 / (M : ℝ)) (Eventually.of_forall hT3_pt)
  have hT3_le : ‖∫ ω, T3_fn ω ∂P‖ ≤ max C_W 0 * max C_R 0 * (σSq⁻¹) ^ 2 / Real.sqrt (M : ℝ) := by
    calc ‖∫ ω, T3_fn ω ∂P‖
        ≤ ∫ ω, ‖T3_fn ω‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, max C_W 0 * max C_R 0 * (σSq⁻¹) ^ 2 / (M : ℝ) ∂P :=
          integral_mono hT3_int.norm (integrable_const _) hT3_pt
      _ = max C_W 0 * max C_R 0 * (σSq⁻¹) ^ 2 / (M : ℝ) := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ max C_W 0 * max C_R 0 * (σSq⁻¹) ^ 2 / Real.sqrt (M : ℝ) := by gcongr
  have hT2_zero : ∫ ω, α_i ω ∂P =
      ∫ ω, ((1 / (M : ℝ) : ℝ) : ℂ) * (W * T_det * R i * B_i ω).trace ∂P :=
    integral_quadForm_mul_eq_trace_priv (hR_psd i) hA_meas hA_norm (hLaw i) hA_indep
  have hterm_decomp : ∫ ω, term_i ω ∂P = (∫ ω, T1_fn ω ∂P) + (∫ ω, T3_fn ω ∂P) := by
    have hsub : ∀ ω, term_i ω - T1_fn ω - T3_fn ω =
        ((1 / (1 + eTilde i) : ℝ) : ℂ) *
          (α_i ω - ((1 / (M : ℝ) : ℝ) : ℂ) * (W * T_det * R i * B_i ω).trace) := fun ω ↦ by
      rw [hterm_eq]; dsimp only [T1_fn, T3_fn, snd_i]
      have h1e_coe : ((1 / (1 + eTilde i) : ℝ) : ℂ) = (1 + (eTilde i : ℂ))⁻¹ := by
        push_cast; rw [one_div]
      have hq := h1q_ne ω
      rw [h1e_coe, Matrix.mul_sub, Matrix.trace_sub, mul_sub]
      field_simp [hq, h1e_ne]; ring
    have htrB_int : Integrable
        (fun ω ↦ ((1 / (M : ℝ) : ℝ) : ℂ) * (W * T_det * R i * B_i ω).trace) P := by
      have hm : Measurable (fun ω ↦ ((1 / (M : ℝ) : ℝ) : ℂ) *
          (W * T_det * R i * B_i ω).trace) :=
        (measurable_matrix_trace (measurable_matrix_mul_const_left (W * T_det * R i)
          hB_meas)).const_mul _
      refine Integrable.of_bound hm.aestronglyMeasurable
        (max C_W 0 * max C_R 0 * (σSq⁻¹) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
      have htr := norm_normalized_trace_mul_le_of_opNorm hWTR_norm (hB_norm ω)
      rw [max_eq_left (by positivity : 0 ≤ max C_W 0 * σSq⁻¹ * max C_R 0),
        max_eq_left (inv_nonneg.mpr hσ.le)] at htr
      exact htr.trans_eq (by ring)
    have hdiff_int : ∫ ω, (term_i ω - T1_fn ω - T3_fn ω) ∂P =
        ((1 / (1 + eTilde i) : ℝ) : ℂ) * ((∫ ω, α_i ω ∂P) -
          ∫ ω, ((1 / (M : ℝ) : ℝ) : ℂ) * (W * T_det * R i * B_i ω).trace ∂P) := by
      simp_rw [hsub]; rw [integral_const_mul, integral_sub hα_int htrB_int]
    rw [hT2_zero, sub_self, mul_zero] at hdiff_int
    have hlin : ∫ ω, (term_i ω - T1_fn ω - T3_fn ω) ∂P =
        (∫ ω, term_i ω ∂P) - (∫ ω, T1_fn ω ∂P) - (∫ ω, T3_fn ω ∂P) := by
      rw [integral_sub (f := fun ω ↦ term_i ω - T1_fn ω) (hterm_int.sub hT1_int) hT3_int,
        integral_sub (f := term_i) (g := T1_fn) hterm_int hT1_int]
    rw [hlin] at hdiff_int
    linear_combination hdiff_int
  rw [hterm_decomp]
  calc ‖(∫ ω, T1_fn ω ∂P) + (∫ ω, T3_fn ω ∂P)‖
      ≤ ‖∫ ω, T1_fn ω ∂P‖ + ‖∫ ω, T3_fn ω ∂P‖ := norm_add_le _ _
    _ ≤ max C_W 0 * (max C_R 0) ^ 2 * (σSq⁻¹) ^ 3 *
          Real.sqrt (14 * (21 + 6 * max C_ratio 0)) / Real.sqrt (M : ℝ) +
        max C_W 0 * max C_R 0 * (σSq⁻¹) ^ 2 / Real.sqrt (M : ℝ) := add_le_add hT1_le hT3_le
    _ = max C_W 0 * max C_R 0 *
          ((σSq⁻¹) ^ 2 + max C_R 0 * (σSq⁻¹) ^ 3 * Real.sqrt (14 * (21 + 6 * max C_ratio 0))) /
          Real.sqrt (M : ℝ) := by ring

private lemma norm_integral_normalized_trace_sub_detEquiv_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K : ℕ} (hM : 1 ≤ M) {C_ratio C_R C_W σSq : ℝ}
    (hRatio : (K : ℝ) / (M : ℝ) ≤ C_ratio)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hR_psd : ∀ i, (R i).PosSemidef)
    (hR_norm : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R i)‖ ≤ C_R)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS_psd : S.PosSemidef) (hσ : 0 < σSq)
    (W : Matrix (Fin M) (Fin M) ℂ) (hW_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W‖ ≤ C_W)
    {h : Fin K → Ω → Fin M → ℂ} (hMeas : ∀ i, Measurable (h i))
    (hLaw : ∀ i, HasLaw (h i) (properComplexGaussianMeasure 0 (R i)) P)
    (hIndep : iIndepFun (fun i ω ↦ h i ω) P)
    (eTilde : Fin K → ℝ)
    (heTilde_nn : ∀ i, 0 ≤ eTilde i)
    (heTilde_eq : ∀ i, eTilde i =
      ∫ ω, (1 / (M : ℝ)) * (R i * sampleCovResolvent S σSq (fun j ↦ h j ω)).trace.re ∂P) :
    ‖∫ ω, ((1 / (M : ℝ) : ℝ) : ℂ) * (W * (detEquivResolvent R S σSq eTilde -
        sampleCovResolvent S σSq (fun j ↦ h j ω))).trace ∂P‖ ≤
      max C_ratio 0 * max C_W 0 * max C_R 0 *
        ((σSq⁻¹) ^ 2 + max C_R 0 * (σSq⁻¹) ^ 3 * Real.sqrt (14 * (21 + 6 * max C_ratio 0))) /
        Real.sqrt (M : ℝ) := by
  by_cases hK : K = 0
  · subst hK
    have hzero : ∀ ω, detEquivResolvent R S σSq eTilde -
        sampleCovResolvent S σSq (fun j ↦ h j ω) = 0 := fun ω ↦ by
      have hsub : (fun j : Fin 0 ↦ h j ω) = 0 := funext fun j ↦ Fin.elim0 j
      rw [detEquivResolvent_def, detEquivResolventInv_def, hsub, sampleCovResolvent_zero]
      simp
    simp_rw [hzero, Matrix.mul_zero, Matrix.trace_zero, mul_zero, integral_zero, norm_zero]
    positivity
  · let T_det : Matrix (Fin M) (Fin M) ℂ := detEquivResolvent R S σSq eTilde
    have hT_det_unit : IsUnit (detEquivResolventInv R S σSq eTilde) :=
      (detEquivResolventInv_posDef hR_psd hS_psd hσ heTilde_nn).isUnit
    have hres_id : ∀ ω, T_det - sampleCovResolvent S σSq (fun j ↦ h j ω) =
        T_det * (sampleCovMatrix (fun j ↦ h j ω) + S + (σSq : ℂ) • 1 -
          detEquivResolventInv R S σSq eTilde) * sampleCovResolvent S σSq (fun j ↦ h j ω) :=
      fun ω ↦ by
        have hS_unit : IsUnit (sampleCovMatrix (fun j ↦ h j ω) + S + (σSq : ℂ) • 1) :=
          isUnit_add_ofReal_smul_one ((sampleCovMatrix_posSemidef _).add hS_psd) hσ
        dsimp only [T_det]
        rw [detEquivResolvent_def]
        change (detEquivResolventInv R S σSq eTilde)⁻¹ -
            (sampleCovMatrix (fun j ↦ h j ω) + S + (σSq : ℂ) • 1)⁻¹ =
          (detEquivResolventInv R S σSq eTilde)⁻¹ *
              (sampleCovMatrix (fun j ↦ h j ω) + S + (σSq : ℂ) • 1 -
                detEquivResolventInv R S σSq eTilde) *
            (sampleCovMatrix (fun j ↦ h j ω) + S + (σSq : ℂ) • 1)⁻¹
        rw [Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_assoc _ _ (sampleCovMatrix (fun j ↦ h j ω) + S + (σSq : ℂ) • 1)⁻¹,
          Matrix.mul_nonsing_inv _ (hS_unit.map Matrix.detMonoidHom), Matrix.mul_one,
          Matrix.nonsing_inv_mul _ (hT_det_unit.map Matrix.detMonoidHom), Matrix.one_mul]
    let term : Fin K → Ω → ℂ := fun i ω ↦
      ((1 / (M : ℝ) : ℝ) : ℂ) *
        (W * T_det * Matrix.vecMulVec (h i ω) (star (h i ω)) *
          sampleCovResolvent S σSq (fun j ↦ h j ω)).trace -
      ((1 / (1 + eTilde i) : ℝ) : ℂ) * (((1 / (M : ℝ) : ℝ) : ℂ) *
        (W * T_det * R i * sampleCovResolvent S σSq (fun j ↦ h j ω)).trace)
    have hsplit_pt : ∀ ω, ((1 / (M : ℝ) : ℝ) : ℂ) *
          (W * (T_det - sampleCovResolvent S σSq (fun j ↦ h j ω))).trace =
        ((1 / (M : ℝ) : ℝ) : ℂ) * ∑ i : Fin K, term i ω := fun ω ↦ by
      have hdiff_mat : sampleCovMatrix (fun j ↦ h j ω) + S + (σSq : ℂ) • 1 -
          detEquivResolventInv R S σSq eTilde =
          ((1 / (M : ℝ) : ℝ) : ℂ) • ∑ i : Fin K,
            (Matrix.vecMulVec (h i ω) (star (h i ω)) -
              (((1 / (1 + eTilde i) : ℝ) : ℂ) • R i)) := by
        have hcov : sampleCovMatrix (fun j ↦ h j ω) = ((1 / (M : ℝ) : ℝ) : ℂ) •
            ∑ i : Fin K, Matrix.vecMulVec (h i ω) (star (h i ω)) := rfl
        rw [hcov, detEquivResolventInv_def, Finset.sum_sub_distrib, smul_sub]
        abel
      rw [hres_id ω, hdiff_mat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]
      congr 1
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [term, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_sub]
      congr 1
      · simp only [Matrix.mul_assoc]
      · simp only [Matrix.mul_assoc]; ring
    have hterm_bound := fun i : Fin K ↦ term_integral_bound_priv hM hRatio hR_psd hR_norm hS_psd
      hσ W hW_norm hMeas hLaw hIndep eTilde heTilde_nn heTilde_eq i
    have hsplit_pt' : ∀ ω, ((1 / (M : ℝ) : ℝ) : ℂ) *
          (W * (detEquivResolvent R S σSq eTilde -
            sampleCovResolvent S σSq (fun j ↦ h j ω))).trace =
        ((1 / (M : ℝ) : ℝ) : ℂ) * ∑ i : Fin K, term i ω := hsplit_pt
    simp_rw [hsplit_pt']
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hterm_bound i).1,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (1 / (M : ℝ)) * ‖∑ i : Fin K, ∫ ω, term i ω ∂P‖
        ≤ (1 / (M : ℝ)) * ∑ i : Fin K, ‖∫ ω, term i ω ∂P‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (M : ℝ)) * ∑ _i : Fin K, (max C_W 0 * max C_R 0 *
            ((σSq⁻¹) ^ 2 + max C_R 0 * (σSq⁻¹) ^ 3 * Real.sqrt (14 * (21 + 6 * max C_ratio 0))) /
            Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hterm_bound i).2) (by positivity)
      _ = ((K : ℝ) / (M : ℝ)) * (max C_W 0 * max C_R 0 *
            ((σSq⁻¹) ^ 2 + max C_R 0 * (σSq⁻¹) ^ 3 * Real.sqrt (14 * (21 + 6 * max C_ratio 0))) /
            Real.sqrt (M : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ max C_ratio 0 * (max C_W 0 * max C_R 0 *
            ((σSq⁻¹) ^ 2 + max C_R 0 * (σSq⁻¹) ^ 3 * Real.sqrt (14 * (21 + 6 * max C_ratio 0))) /
            Real.sqrt (M : ℝ)) := by
          gcongr
          exact hRatio.trans (le_max_left _ _)
      _ = max C_ratio 0 * max C_W 0 * max C_R 0 *
            ((σSq⁻¹) ^ 2 + max C_R 0 * (σSq⁻¹) ^ 3 * Real.sqrt (14 * (21 + 6 * max C_ratio 0))) /
            Real.sqrt (M : ℝ) := by ring

/-- **Deterministic equivalent for correlated sample covariance resolvents**
(J. Hoydis, S. ten Brink, and M. Debbah, *Massive MIMO in the UL/DL of Cellular Networks: How Many
Antennas Do We Need?*, IEEE J. Select. Areas Commun., vol. 31, no. 2, pp. 160--171, Feb. 2013,
Theorem 1; S. Wagner, R. Couillet, M. Debbah, and D. T. M. Slock, *Large System Analysis of Linear
Precoding in Correlated MISO Broadcast Channels Under Limited Feedback*, IEEE Trans. Inf. Theory,
vol. 58, no. 7, pp. 4509--4537, July 2012, Theorem 1).

For independent zero-mean proper complex Gaussian vectors `h n i ~ CN(0, R n i)` with uniformly
bounded spectral norms `‖R n i‖ ≤ C_R` and `‖Q n‖ ≤ C_Q`, bounded aspect ratios
`K n / M n ≤ C_ratio`, positive noise regularization `0 < σSq`, PSD shifts `S n` (no uniform
norm bound on `S n` needed), and `∑_n (M n)^{-2} < ∞`, the
normalized resolvent trace `M_n⁻¹ tr(Q_n ((M_n⁻¹ ∑_i h_{n,i} h_{n,i}ᴴ + S_n + σ² I)⁻¹ - T_n))`
converges almost surely to `0`, where `T_n = detEquivResolvent (R n) (S n) σSq e_n` is evaluated
at the unique nonnegative fixed point `e_n = detEquivFixedPoint (R n) (S n) σSq`. -/
theorem hoydis_tenBrink_debbah_detEquiv_tendsto.{u}
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M K : ℕ → ℕ) (hM_pos : ∀ n, 1 ≤ M n) (hM_sum : Summable (fun n ↦ ((M n : ℝ) ^ 2)⁻¹))
    {σSq C_ratio C_R C_Q : ℝ} (hσ : 0 < σSq)
    (hRatio : ∀ n, (K n : ℝ) / (M n : ℝ) ≤ C_ratio)
    (R : ∀ n, Fin (K n) → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (hR_psd : ∀ n i, (R n i).PosSemidef)
    (hR_norm : ∀ n i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R n i)‖ ≤ C_R)
    (S : ∀ n, Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (hS_psd : ∀ n, (S n).PosSemidef)
    (Q : ∀ n, Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (hQ_norm : ∀ n, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q n)‖ ≤ C_Q)
    (h : ∀ n, Fin (K n) → Ω → Fin (M n) → ℂ)
    (hLaw : ∀ n i, HasLaw (h n i) (properComplexGaussianMeasure 0 (R n i)) P)
    (hIndep : ∀ n, iIndepFun (fun i ω ↦ h n i ω) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ((1 / (M n : ℝ) : ℝ) : ℂ) *
          (Q n * ((((1 / (M n : ℝ) : ℝ) : ℂ) •
            ∑ i : Fin (K n), Matrix.vecMulVec (h n i ω) (star (h n i ω))) +
            S n + (σSq : ℂ) • (1 : Matrix (Fin (M n)) (Fin (M n)) ℂ))⁻¹).trace -
        ((1 / (M n : ℝ) : ℝ) : ℂ) *
          (Q n * detEquivResolvent (R n) (S n) σSq
            (detEquivFixedPoint (R n) (S n) σSq)).trace)
      atTop (nhds 0) := by
  let h' : ∀ n, Fin (K n) → Ω → Fin (M n) → ℂ := fun n i ↦ (hLaw n i).aemeasurable.mk (h n i)
  have hh'_meas : ∀ n i, Measurable (h' n i) := fun n i ↦ (hLaw n i).aemeasurable.measurable_mk
  have hh'_ae : ∀ n i, h n i =ᵐ[P] h' n i := fun n i ↦ (hLaw n i).aemeasurable.ae_eq_mk
  have hh'_ae_all : ∀ᵐ ω ∂P, ∀ n, ∀ i : Fin (K n), h n i ω = h' n i ω := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; exact hh'_ae n
  have hLaw' : ∀ n i, HasLaw (h' n i) (properComplexGaussianMeasure 0 (R n i)) P :=
    fun n i ↦ (hLaw n i).congr (hh'_ae n i).symm
  have hIndep' : ∀ n, iIndepFun (fun i ω ↦ h' n i ω) P :=
    fun n ↦ (iIndepFun_congr (fun i ↦ hh'_ae n i)).mp (hIndep n)
  let g_Q : ∀ n, (Fin (K n) → Fin (M n) → ℂ) → ℂ := fun n v ↦
    ((1 / (M n : ℝ) : ℝ) : ℂ) * (Q n * sampleCovResolvent (S n) σSq v).trace
  have hgQ_meas : ∀ n, Measurable (g_Q n) := fun n ↦
    (measurable_matrix_trace (measurable_matrix_mul_const_left (Q n)
      (measurable_sampleCovResolvent (M n) (K n) (S n) σSq))).const_mul _
  have hgQ_int : ∀ n, Integrable (fun ω ↦ g_Q n (fun i ↦ h' n i ω)) P := fun n ↦
    Integrable.of_bound
      ((hgQ_meas n).comp (measurable_pi_iff.mpr (hh'_meas n))).aestronglyMeasurable
      (max C_Q 0 * σSq⁻¹)
      (Eventually.of_forall fun ω ↦
        (norm_normalized_trace_mul_le_of_opNorm (hQ_norm n)
          (opNorm_sampleCovResolvent_le (hS_psd n) hσ _)).trans_eq
          (by rw [max_eq_left (inv_nonneg.mpr hσ.le)]))
  have hae_conc := ae_tendsto_complex_sub_mean_of_bounded_differences
    M K hM_pos hM_sum hRatio (fun n i ↦ (hh'_meas n i).aemeasurable) hIndep'
    hgQ_meas hgQ_int fun n i x x' hxx' ↦
      norm_normalized_trace_sampleCovResolvent_sub_replace_le (hS_psd n) hσ
        (Q n) (hQ_norm n) i x x' hxx'
  let eTilde : ∀ n, Fin (K n) → ℝ := fun n i ↦
    ∫ ω, (1 / (M n : ℝ)) * (R n i * sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω)).trace.re ∂P
  have heTilde_bounds : ∀ n i, 0 ≤ eTilde n i ∧ eTilde n i ≤ max C_R 0 * σSq⁻¹ := fun n i ↦ by
    have hres_int : Integrable (fun ω ↦
        (1 / (M n : ℝ)) *
          (R n i * sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω)).trace.re) P := by
      have hm : Measurable (fun ω ↦ (1 / (M n : ℝ)) *
          (R n i * sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω)).trace.re) :=
        (Complex.continuous_re.measurable.comp (measurable_matrix_trace
          (measurable_matrix_mul_const_left (R n i)
            ((measurable_sampleCovResolvent (M n) (K n) (S n) σSq).comp
              (measurable_pi_iff.mpr (hh'_meas n)))))).const_mul _
      refine Integrable.of_bound hm.aestronglyMeasurable (max C_R 0 * σSq⁻¹)
        (Eventually.of_forall fun ω ↦ ?_)
      have hbd := norm_normalized_trace_mul_le_of_opNorm (hR_norm n i)
        (opNorm_sampleCovResolvent_le (hS_psd n) hσ (fun j ↦ h' n j ω))
      rw [max_eq_left (inv_nonneg.mpr hσ.le)] at hbd
      calc ‖(1 / (M n : ℝ)) *
            (R n i * sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω)).trace.re‖
          = ‖(((1 / (M n : ℝ) : ℝ) : ℂ) *
              (R n i * sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω)).trace).re‖ := by
            simp
        _ ≤ ‖((1 / (M n : ℝ) : ℝ) : ℂ) *
              (R n i * sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω)).trace‖ :=
            Complex.abs_re_le_norm _
        _ ≤ max C_R 0 * σSq⁻¹ := hbd
    refine ⟨integral_nonneg fun ω ↦ mul_nonneg (by positivity)
      (re_trace_mul_nonneg_of_posSemidef (hR_psd n i)
        (sampleCovResolvent_posDef (hS_psd n) hσ _).posSemidef), ?_⟩
    calc eTilde n i
        ≤ ∫ _ω, max C_R 0 * σSq⁻¹ ∂P := integral_mono hres_int (integrable_const _) fun ω ↦ by
          have hbd := norm_normalized_trace_mul_le_of_opNorm (hR_norm n i)
            (opNorm_sampleCovResolvent_le (hS_psd n) hσ (fun j ↦ h' n j ω))
          rw [max_eq_left (inv_nonneg.mpr hσ.le)] at hbd
          have hre : (1 / (M n : ℝ)) *
                (R n i * sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω)).trace.re ≤
              ‖((1 / (M n : ℝ) : ℝ) : ℂ) *
                (R n i * sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω)).trace‖ := by
            rw [← Complex.re_ofReal_mul]
            exact Complex.re_le_norm _
          exact hre.trans hbd
      _ = max C_R 0 * σSq⁻¹ := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  let K_det : ℝ := max C_ratio 0 * max C_R 0 *
    ((σSq⁻¹) ^ 2 + max C_R 0 * (σSq⁻¹) ^ 3 * Real.sqrt (14 * (21 + 6 * max C_ratio 0)))
  have hM_inv_tendsto : Tendsto (fun n ↦ (Real.sqrt (M n : ℝ))⁻¹) atTop (nhds 0) := by
    have hsq_inv : Tendsto (fun n ↦ ((M n : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
      hM_sum.tendsto_atTop_zero
    have hsqrt0 : Tendsto Real.sqrt (nhds 0) (nhds 0) := by
      simpa using Real.continuous_sqrt.tendsto 0
    have hsqrt4 : Tendsto (fun n ↦ Real.sqrt (Real.sqrt (((M n : ℝ) ^ 2)⁻¹))) atTop (nhds 0) :=
      hsqrt0.comp (hsqrt0.comp hsq_inv)
    refine hsqrt4.congr fun n ↦ ?_
    rw [Real.sqrt_inv, Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_inv]
  let ε : ℕ → ℝ := fun n ↦ max C_R 0 * K_det / Real.sqrt (M n : ℝ)
  have hε_nn : ∀ n, 0 ≤ ε n := fun n ↦ by positivity
  have hε_tendsto : Tendsto ε atTop (nhds 0) := by
    simpa [ε, div_eq_mul_inv] using
      (tendsto_const_nhds (x := max C_R 0 * K_det)).mul hM_inv_tendsto
  have hε_ev : ∀ᶠ n in atTop, ε n ≤ 1 / 2 :=
    (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hε_tendsto (1 / 2) (by norm_num))).mono
      fun n hn ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nn n)] at hn; linarith
  have hdet_exp_tendsto : Tendsto (fun n ↦ (∫ ω, g_Q n (fun i ↦ h' n i ω) ∂P) -
      ((1 / (M n : ℝ) : ℝ) : ℂ) *
        (Q n * detEquivResolvent (R n) (S n) σSq
          (detEquivFixedPoint (R n) (S n) σSq)).trace) atTop (nhds 0) := by
    let err1 : ℕ → ℝ := fun n ↦ max C_Q 0 * K_det / Real.sqrt (M n : ℝ)
    let err2 : ℕ → ℝ := fun n ↦
      max C_Q 0 * (σSq⁻¹) ^ 2 * ((K n : ℝ) / (M n : ℝ)) * max C_R 0 *
        ((ε n / (1 - ε n)) * (1 + max C_R 0 * σSq⁻¹))
    have herr1_tendsto : Tendsto err1 atTop (nhds 0) := by
      simpa [err1, div_eq_mul_inv] using
        (tendsto_const_nhds (x := max C_Q 0 * K_det)).mul hM_inv_tendsto
    have herr2_tendsto : Tendsto err2 atTop (nhds 0) := by
      have hmaj : ∀ᶠ n in atTop, ‖(ε n / (1 - ε n)) * (1 + max C_R 0 * σSq⁻¹)‖ ≤
          2 * (1 + max C_R 0 * σSq⁻¹) * ε n :=
        hε_ev.mono fun n hn ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (hε_nn n) (by linarith)) (by positivity))]
          have hdiv : ε n / (1 - ε n) ≤ 2 * ε n := by
            rw [div_le_iff₀ (by linarith)]; nlinarith [hε_nn n]
          exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_eq (by ring)
      have hε_factor : Tendsto (fun n ↦ (ε n / (1 - ε n)) * (1 + max C_R 0 * σSq⁻¹))
          atTop (nhds 0) := by
        refine squeeze_zero_norm' hmaj ?_
        simpa using (tendsto_const_nhds (x := 2 * (1 + max C_R 0 * σSq⁻¹))).mul hε_tendsto
      have hbdd : ∀ᶠ n in atTop,
          ‖err2 n‖ ≤ (max C_Q 0 * (σSq⁻¹) ^ 2 * max C_ratio 0 * max C_R 0) *
            ((ε n / (1 - ε n)) * (1 + max C_R 0 * σSq⁻¹)) :=
        hε_ev.mono fun n hn ↦ by
          have hK_nn : 0 ≤ (K n : ℝ) / (M n : ℝ) := by positivity
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (mul_nonneg (le_max_right _ _) (sq_nonneg _)) hK_nn) (le_max_right _ _))
            (mul_nonneg (div_nonneg (hε_nn n) (by linarith)) (by positivity)))]
          have heps_nn : 0 ≤ (ε n / (1 - ε n)) * (1 + max C_R 0 * σSq⁻¹) :=
            mul_nonneg (div_nonneg (hε_nn n) (by linarith)) (by positivity)
          have hrat : (K n : ℝ) / (M n : ℝ) ≤ max C_ratio 0 := (hRatio n).trans (le_max_left _ _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by positivity))
              (le_max_right _ _))
            heps_nn
      refine squeeze_zero_norm' hbdd ?_
      simpa only [mul_zero] using (tendsto_const_nhds
        (x := max C_Q 0 * (σSq⁻¹) ^ 2 * max C_ratio 0 * max C_R 0)).mul hε_factor
    refine squeeze_zero_norm' ?_ (by simpa only [add_zero] using herr1_tendsto.add herr2_tendsto)
    refine hε_ev.mono fun n hn ↦ ?_
    have hsplit : (∫ ω, g_Q n (fun i ↦ h' n i ω) ∂P) -
        ((1 / (M n : ℝ) : ℝ) : ℂ) *
          (Q n * detEquivResolvent (R n) (S n) σSq
            (detEquivFixedPoint (R n) (S n) σSq)).trace =
        -(∫ ω, ((1 / (M n : ℝ) : ℝ) : ℂ) *
          (Q n * (detEquivResolvent (R n) (S n) σSq (eTilde n) -
            sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω))).trace ∂P) +
        ((1 / (M n : ℝ) : ℝ) : ℂ) *
          (Q n * (detEquivResolvent (R n) (S n) σSq (eTilde n) -
            detEquivResolvent (R n) (S n) σSq
              (detEquivFixedPoint (R n) (S n) σSq))).trace := by
      have hint_det : ∫ ω, ((1 / (M n : ℝ) : ℝ) : ℂ) *
            (Q n * (detEquivResolvent (R n) (S n) σSq (eTilde n) -
              sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω))).trace ∂P =
          ((1 / (M n : ℝ) : ℝ) : ℂ) *
            (Q n * detEquivResolvent (R n) (S n) σSq (eTilde n)).trace -
          ∫ ω, g_Q n (fun i ↦ h' n i ω) ∂P := by
        have hconst : Integrable (fun _ : Ω ↦ ((1 / (M n : ℝ) : ℝ) : ℂ) *
            (Q n * detEquivResolvent (R n) (S n) σSq (eTilde n)).trace) P := integrable_const _
        simp_rw [Matrix.mul_sub, Matrix.trace_sub, mul_sub]
        rw [integral_sub hconst (hgQ_int n), integral_const, probReal_univ, one_smul]
      rw [hint_det, Matrix.mul_sub, Matrix.trace_sub, mul_sub]; ring
    have h1 := norm_integral_normalized_trace_sub_detEquiv_le (hM_pos n) (hRatio n)
      (hR_psd n) (hR_norm n) (hS_psd n) hσ (Q n) (hQ_norm n) (hh'_meas n) (hLaw' n) (hIndep' n)
      (eTilde n) (fun i ↦ (heTilde_bounds n i).1) (fun _ ↦ rfl)
    have hmap_le : ∀ k : Fin (K n),
        |eTilde n k - detEquivFixedPointMap (R n) (S n) σSq (eTilde n) k| ≤ ε n := fun k ↦ by
      have hk_exp := norm_integral_normalized_trace_sub_detEquiv_le (hM_pos n) (hRatio n)
        (hR_psd n) (hR_norm n) (hS_psd n) hσ (R n k) (hR_norm n k) (hh'_meas n) (hLaw' n)
        (hIndep' n) (eTilde n) (fun i ↦ (heTilde_bounds n i).1) (fun _ ↦ rfl)
      have hre_eq : eTilde n k - detEquivFixedPointMap (R n) (S n) σSq (eTilde n) k =
          -(∫ ω, ((1 / (M n : ℝ) : ℝ) : ℂ) *
            (R n k * (detEquivResolvent (R n) (S n) σSq (eTilde n) -
              sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω))).trace ∂P).re := by
        have hR_int : Integrable (fun ω ↦ ((1 / (M n : ℝ) : ℝ) : ℂ) *
            (R n k * (detEquivResolvent (R n) (S n) σSq (eTilde n) -
              sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω))).trace) P := by
          have hm : Measurable (fun ω ↦ ((1 / (M n : ℝ) : ℝ) : ℂ) *
              (R n k * (detEquivResolvent (R n) (S n) σSq (eTilde n) -
                sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω))).trace) :=
            (measurable_matrix_trace (measurable_matrix_mul_const_left (R n k)
              (measurable_matrix_sub_priv measurable_const
                ((measurable_sampleCovResolvent (M n) (K n) (S n) σSq).comp
                  (measurable_pi_iff.mpr (hh'_meas n)))))).const_mul _
          refine Integrable.of_bound hm.aestronglyMeasurable (2 * max C_R 0 * σSq⁻¹)
            (Eventually.of_forall fun ω ↦ ?_)
          have hsub : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
                (detEquivResolvent (R n) (S n) σSq (eTilde n) -
                  sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω))‖ ≤ 2 * σSq⁻¹ := by
            rw [map_sub]
            exact (norm_sub_le _ _).trans (by
              linarith [detEquivResolvent_opNorm_le (hR_psd n) (hS_psd n) hσ
                  (fun i ↦ (heTilde_bounds n i).1),
                opNorm_sampleCovResolvent_le (hS_psd n) hσ (fun j ↦ h' n j ω)])
          have hbd := norm_normalized_trace_mul_le_of_opNorm (hR_norm n k) hsub
          rw [max_eq_left (by positivity : 0 ≤ 2 * σSq⁻¹)] at hbd
          exact hbd.trans_eq (by ring)
        have hcomm : (∫ ω, ((1 / (M n : ℝ) : ℝ) : ℂ) *
              (R n k * (detEquivResolvent (R n) (S n) σSq (eTilde n) -
                sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω))).trace ∂P).re =
            ∫ ω, (((1 / (M n : ℝ) : ℝ) : ℂ) *
              (R n k * (detEquivResolvent (R n) (S n) σSq (eTilde n) -
                sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω))).trace).re ∂P := by
          simpa using (Complex.reCLM.integral_comp_comm hR_int).symm
        rw [hcomm, detEquivFixedPointMap_def]
        have hconst : Integrable (fun _ : Ω ↦ (1 / (M n : ℝ)) *
            (R n k * detEquivResolvent (R n) (S n) σSq (eTilde n)).trace.re) P :=
          integrable_const _
        have hres_int : Integrable (fun ω ↦ (1 / (M n : ℝ)) *
            (R n k * sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω)).trace.re) P := by
          have hm : Measurable (fun ω ↦ (1 / (M n : ℝ)) *
              (R n k * sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω)).trace.re) :=
            (Complex.continuous_re.measurable.comp (measurable_matrix_trace
              (measurable_matrix_mul_const_left (R n k)
                ((measurable_sampleCovResolvent (M n) (K n) (S n) σSq).comp
                  (measurable_pi_iff.mpr (hh'_meas n)))))).const_mul _
          refine Integrable.of_bound hm.aestronglyMeasurable (max C_R 0 * σSq⁻¹)
            (Eventually.of_forall fun ω ↦ ?_)
          have hbd := norm_normalized_trace_mul_le_of_opNorm (hR_norm n k)
            (opNorm_sampleCovResolvent_le (hS_psd n) hσ (fun j ↦ h' n j ω))
          rw [max_eq_left (inv_nonneg.mpr hσ.le)] at hbd
          have hre : ‖(1 / (M n : ℝ)) *
                (R n k * sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω)).trace.re‖ ≤
              ‖((1 / (M n : ℝ) : ℝ) : ℂ) *
                (R n k * sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω)).trace‖ := by
            have hceq : (1 / (M n : ℝ)) *
                (R n k * sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω)).trace.re =
                (((1 / (M n : ℝ) : ℝ) : ℂ) *
                  (R n k * sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω)).trace).re := by
              simp
            rw [hceq]
            exact Complex.abs_re_le_norm _
          exact hre.trans hbd
        have hrew : (fun ω ↦ (((1 / (M n : ℝ) : ℝ) : ℂ) *
              (R n k * (detEquivResolvent (R n) (S n) σSq (eTilde n) -
                sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω))).trace).re) =
            fun ω ↦ (1 / (M n : ℝ)) *
                (R n k * detEquivResolvent (R n) (S n) σSq (eTilde n)).trace.re -
              (1 / (M n : ℝ)) *
                (R n k * sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω)).trace.re := by
          funext ω
          simp only [Matrix.trace_sub, mul_sub, Complex.sub_re, Complex.re_ofReal_mul]
        rw [hrew, integral_sub hconst hres_int, integral_const, probReal_univ, smul_eq_mul, one_mul]
        dsimp only [eTilde]; ring
      rw [hre_eq, abs_neg]
      refine (Complex.abs_re_le_norm _).trans (hk_exp.trans_eq ?_)
      dsimp only [ε, K_det]; ring
    have hfp_dist : ∀ k : Fin (K n), |eTilde n k - detEquivFixedPoint (R n) (S n) σSq k| ≤
        (ε n / (1 - ε n)) * (1 + max C_R 0 * σSq⁻¹) := fun k ↦
      detEquivFixedPoint_dist_le (hM_pos n) (hR_psd n) (hS_psd n) hσ
        (fun i ↦ (heTilde_bounds n i).1) (fun i ↦ (heTilde_bounds n i).2)
        (fun i ↦ detEquivFixedPoint_le_of_opNorm_le (hM_pos n) (hR_psd n) (hR_norm n)
          (hS_psd n) hσ i)
        (hε_nn n) (by linarith) hmap_le k
    have h2 := norm_normalized_trace_mul_detEquivResolvent_sub_le (hM_pos n) (hR_psd n)
      (hR_norm n) (hS_psd n) hσ
      (fun i ↦ (heTilde_bounds n i).1)
      (detEquivFixedPoint_nonneg (hM_pos n) (hR_psd n) (hS_psd n) hσ)
      (mul_nonneg (div_nonneg (hε_nn n) (by linarith)) (by positivity))
      hfp_dist (Q := Q n)
    have h2' : ‖((1 / (M n : ℝ) : ℝ) : ℂ) *
          (Q n * (detEquivResolvent (R n) (S n) σSq (eTilde n) -
            detEquivResolvent (R n) (S n) σSq
              (detEquivFixedPoint (R n) (S n) σSq))).trace‖ ≤ err2 n := by
      have hQn : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q n)‖ ≤ max C_Q 0 :=
        (hQ_norm n).trans (le_max_left _ _)
      have heps_nn : 0 ≤ (ε n / (1 - ε n)) * (1 + max C_R 0 * σSq⁻¹) :=
        mul_nonneg (div_nonneg (hε_nn n) (by linarith)) (by positivity)
      exact h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hQn (by positivity))
            (by positivity))
          (le_max_right _ _))
        heps_nn)
    have h1' : ‖-(∫ ω, ((1 / (M n : ℝ) : ℝ) : ℂ) *
          (Q n * (detEquivResolvent (R n) (S n) σSq (eTilde n) -
            sampleCovResolvent (S n) σSq (fun j ↦ h' n j ω))).trace ∂P)‖ ≤ err1 n := by
      rw [norm_neg]; exact h1.trans_eq (by dsimp only [err1, K_det]; ring)
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add h1' h2')
  filter_upwards [hh'_ae_all, hae_conc] with ω hω_eq hω_conc
  have hsum := hω_conc.add hdet_exp_tendsto
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  simp_rw [hω_eq n]
  dsimp only [g_Q]
  change ((1 / (M n : ℝ) : ℝ) : ℂ) *
      (Q n * ((((1 / (M n : ℝ) : ℝ) : ℂ) •
          ∑ i : Fin (K n), Matrix.vecMulVec (h' n i ω) (star (h' n i ω))) +
        S n + (σSq : ℂ) • 1)⁻¹).trace -
      ∫ ω', g_Q n (fun i ↦ h' n i ω') ∂P +
      (∫ ω', g_Q n (fun i ↦ h' n i ω') ∂P -
        ((1 / (M n : ℝ) : ℝ) : ℂ) *
          (Q n * detEquivResolvent (R n) (S n) σSq
            (detEquivFixedPoint (R n) (S n) σSq)).trace) = _
  ring

/-! ### 2. Base Cases and Sharpness Counterexamples (Standard Lean Axioms) -/

/-- Unconditional zero-covariance base case of `hoydis_tenBrink_debbah_detEquiv_tendsto` under
standard Lean axioms: when `R n i = 0` for all `n` and `i`, the unique nonnegative fixed point
vanishes, `h n i = 0` almost surely, and the random resolvent agrees identically with the
deterministic equivalent almost surely. -/
theorem hoydis_detEquiv_base_case_zero_cov.{u}
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    (M K : ℕ → ℕ) (hM_pos : ∀ n, 1 ≤ M n)
    {σSq : ℝ} (hσ : 0 < σSq)
    (R : ∀ n, Fin (K n) → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (hR_zero : ∀ n i, R n i = 0)
    (S : ∀ n, Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (hS_psd : ∀ n, (S n).PosSemidef)
    (Q : ∀ n, Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (h : ∀ n, Fin (K n) → Ω → Fin (M n) → ℂ)
    (hLaw : ∀ n i, HasLaw (h n i) (properComplexGaussianMeasure 0 (R n i)) P) :
    (∀ n, detEquivFixedPoint (R n) (S n) σSq = 0) ∧
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ((1 / (M n : ℝ) : ℝ) : ℂ) *
          (Q n * ((((1 / (M n : ℝ) : ℝ) : ℂ) •
            ∑ i : Fin (K n), Matrix.vecMulVec (h n i ω) (star (h n i ω))) +
            S n + (σSq : ℂ) • (1 : Matrix (Fin (M n)) (Fin (M n)) ℂ))⁻¹).trace -
        ((1 / (M n : ℝ) : ℝ) : ℂ) *
          (Q n * detEquivResolvent (R n) (S n) σSq
            (detEquivFixedPoint (R n) (S n) σSq)).trace)
      atTop (nhds 0) := by
  have hfp_zero : ∀ n, detEquivFixedPoint (R n) (S n) σSq = 0 := by
    intro n
    have hR_psd : ∀ i, (R n i).PosSemidef := fun i ↦ by
      rw [hR_zero n i]; exact Matrix.PosSemidef.zero
    symm
    refine detEquivFixedPoint_unique (hM_pos n) hR_psd (hS_psd n) hσ (fun _ ↦ le_rfl) fun i ↦ ?_
    simp [detEquivFixedPointMap_def, hR_zero n i]
  have hae_single : ∀ n, ∀ i : Fin (K n), ∀ᵐ ω ∂P, h n i ω = 0 := by
    intro n i
    have hlaw0 := hLaw n i
    rw [hR_zero n i, properComplexGaussianMeasure_zero] at hlaw0
    have hnull : P (h n i ⁻¹' ({0} : Set (Fin (M n) → ℂ))ᶜ) = 0 := by
      have hmeas : MeasurableSet (({0} : Set (Fin (M n) → ℂ))ᶜ) :=
        (measurableSet_singleton 0).compl
      have hmap := Measure.map_apply_of_aemeasurable hlaw0.aemeasurable hmeas
      rw [hlaw0.map_eq, Measure.dirac_apply' _ hmeas] at hmap
      simpa using hmap.symm
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
    simpa using hω
  have hae_all : ∀ᵐ ω ∂P, ∀ n, ∀ i : Fin (K n), h n i ω = 0 := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    exact hae_single n
  refine ⟨hfp_zero, ?_⟩
  filter_upwards [hae_all] with ω hω
  have hseq : (fun n ↦ ((1 / (M n : ℝ) : ℝ) : ℂ) *
        (Q n * ((((1 / (M n : ℝ) : ℝ) : ℂ) •
          ∑ i : Fin (K n), Matrix.vecMulVec (h n i ω) (star (h n i ω))) +
          S n + (σSq : ℂ) • (1 : Matrix (Fin (M n)) (Fin (M n)) ℂ))⁻¹).trace -
      ((1 / (M n : ℝ) : ℝ) : ℂ) *
        (Q n * detEquivResolvent (R n) (S n) σSq
          (detEquivFixedPoint (R n) (S n) σSq)).trace) = fun _ ↦ 0 := by
    funext n
    have hsum_h : (∑ i : Fin (K n), Matrix.vecMulVec (h n i ω) (star (h n i ω))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hω n i]
      ext a b
      simp [Matrix.vecMulVec]
    have hdet_eq : detEquivResolvent (R n) (S n) σSq (detEquivFixedPoint (R n) (S n) σSq) =
        (S n + (σSq : ℂ) • (1 : Matrix (Fin (M n)) (Fin (M n)) ℂ))⁻¹ := by
      rw [detEquivResolvent_def, detEquivResolventInv_def]
      have hsum_R : (∑ i : Fin (K n),
          (((1 / (1 + detEquivFixedPoint (R n) (S n) σSq i) : ℝ) : ℂ) • R n i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ by rw [hR_zero n i, smul_zero]
      rw [hsum_R, smul_zero, zero_add]
    rw [hsum_h, smul_zero, zero_add, hdet_eq, sub_self]
  rw [hseq]
  exact tendsto_const_nhds

/-- Exact Marchenko--Pastur specialization under standard Lean axioms: for `M ≥ 1`, `K = M`,
`R i = 2 I`, `S = 0`, and `σ² = 1`, the unique deterministic-equivalent fixed point is
identically `1`, the deterministic-equivalent resolvent is `(1 / 2) I`, and its normalized real
trace `1 / 2` matches `(1 / 2) * Re(resolventTransform (marchenkoPastur 1) (-1 / 2))`. -/
theorem detEquivFixedPoint_marchenkoPastur_two_eq_one {M : ℕ} (hM : 1 ≤ M) :
    let R : Fin M → Matrix (Fin M) (Fin M) ℂ := fun _ ↦ (2 : ℂ) • 1
    detEquivFixedPoint R 0 1 = (fun _ ↦ 1) ∧
    detEquivResolvent R 0 1 (detEquivFixedPoint R 0 1) = ((1 / 2 : ℝ) : ℂ) • 1 ∧
    (1 / (M : ℝ)) * (detEquivResolvent R 0 1 (detEquivFixedPoint R 0 1)).trace.re =
      (1 / 2) * (MeasureTheory.resolventTransform (marchenkoPastur 1) (-(1 / 2 : ℂ))).re := by
  intro R
  have hR_psd : ∀ i : Fin M, (R i).PosSemidef := fun i ↦ by
    have h : (2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
        (2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
      ext r c; simp [Complex.real_smul]
    rw [show R i = (2 : ℂ) • 1 from rfl, h]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  have hinv_one : detEquivResolventInv R 0 1 (fun _ ↦ 1) = (2 : ℂ) • 1 := by
    rw [detEquivResolventInv_def]
    have hterm : (((1 / (1 + (1 : ℝ)) : ℝ) : ℂ) • ((2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) =
        (1 : Matrix (Fin M) (Fin M) ℂ) := by
      rw [smul_smul]; norm_num
    have hsum : (∑ _i : Fin M, (((1 / (1 + (1 : ℝ)) : ℝ) : ℂ) • ((2 : ℂ) •
        (1 : Matrix (Fin M) (Fin M) ℂ)))) = (M : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
      simp_rw [hterm]; ext r c; simp
    simp only [R, add_zero]
    rw [hsum, smul_smul]
    have hcancel : (((1 / (M : ℝ) : ℝ) : ℂ) * (M : ℂ)) = 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      have : (1 / (M : ℝ)) * (M : ℝ) = 1 := by field_simp
      rw [this, Complex.ofReal_one]
    rw [hcancel, one_smul, Complex.ofReal_one, one_smul, ← two_smul ℂ]
  have hres_one : detEquivResolvent R 0 1 (fun _ ↦ 1) = ((1 / 2 : ℝ) : ℂ) • 1 := by
    rw [detEquivResolvent_def, hinv_one]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    have h1 : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
    rw [h1, one_smul]
  have hfp : detEquivFixedPoint R 0 1 = fun _ ↦ 1 := by
    symm
    refine detEquivFixedPoint_unique hM hR_psd Matrix.PosSemidef.zero zero_lt_one
      (fun _ ↦ zero_le_one) fun i ↦ ?_
    rw [detEquivFixedPointMap_def, hres_one]
    simp only [R, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    have h1 : ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by norm_num
    rw [h1, one_smul, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
    field_simp
  have hres_fp : detEquivResolvent R 0 1 (detEquivFixedPoint R 0 1) = ((1 / 2 : ℝ) : ℂ) • 1 := by
    rw [hfp, hres_one]
  have hmp_val : MeasureTheory.resolventTransform (marchenkoPastur 1) (-(1 / 2 : ℂ)) = 1 := by
    have hnotmem : -(1 / 2 : ℂ) ∉ ((↑) : ℝ → ℂ) '' (marchenkoPastur 1).support := by
      rintro ⟨x, hx, hxeq⟩
      rw [support_marchenkoPastur_one] at hx
      have hre := congrArg Complex.re hxeq
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re] at hre
      linarith [hx.1]
    set m : ℂ := MeasureTheory.resolventTransform (marchenkoPastur 1) (-(1 / 2 : ℂ))
    have hquad := resolventTransform_marchenkoPastur_quadratic_eq_zero (y := 1) hnotmem
    have hfac : (m - 1) * (m + 2) = 0 := by
      have hq : (-(1 / 2 : ℂ)) * (m * m) + (-(1 / 2 : ℂ)) * m + 1 = 0 := by
        simpa [m] using hquad
      linear_combination -2 * hq
    have hm_re_pos : 0 < m.re := by
      have hint : Integrable (resolvent (R := ℝ) (-(1 / 2 : ℂ))) (marchenkoPastur 1) :=
        integrable_resolvent (by simpa using hnotmem)
      have hre_eq : m.re = ∫ x : ℝ, (x + 1 / 2)⁻¹ ∂marchenkoPastur 1 := by
        have h1 : m.re = ∫ x : ℝ, (resolvent (R := ℝ) (-(1 / 2 : ℂ)) x).re ∂marchenkoPastur 1 := by
          simpa [m, MeasureTheory.resolventTransform_apply] using
            (Complex.reCLM.integral_comp_comm hint).symm
        rw [h1]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        have hres_x : resolvent (R := ℝ) (-(1 / 2 : ℂ)) x = (((x + 1 / 2)⁻¹ : ℝ) : ℂ) := by
          simp [resolvent, Ring.inverse_eq_inv', sub_neg_eq_add]
        dsimp only; rw [hres_x, Complex.ofReal_re]
      rw [hre_eq]
      have hlb : ∀ᵐ x ∂marchenkoPastur 1, (2 / 9 : ℝ) ≤ (x + 1 / 2)⁻¹ := by
        filter_upwards [ae_mem_Icc_zero_marchenkoPastur 1] with x hx
        have h1 : (0 : ℝ) ≤ x := hx.1
        have h2 : x ≤ 4 := by
          have := hx.2
          norm_num at this
          exact this
        have hpos : 0 < x + 1 / 2 := by linarith
        have hle : x + 1 / 2 ≤ 9 / 2 := by linarith
        have hinv := inv_anti₀ hpos hle
        linarith
      have hmono := integral_mono_ae (integrable_const (2 / 9 : ℝ))
        (by
          have := hint.re
          refine this.congr (Filter.Eventually.of_forall fun x ↦ ?_)
          have hres_x : resolvent (R := ℝ) (-(1 / 2 : ℂ)) x = (((x + 1 / 2)⁻¹ : ℝ) : ℂ) := by
            simp [resolvent, Ring.inverse_eq_inv', sub_neg_eq_add]
          dsimp only; rw [hres_x]; exact Complex.ofReal_re _)
        hlb
      have hconst : ∫ _x : ℝ, (2 / 9 : ℝ) ∂marchenkoPastur 1 = 2 / 9 := by simp
      linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hre := congrArg Complex.re h2
      simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
      linarith
  refine ⟨hfp, hres_fp, ?_⟩
  rw [hres_fp, hmp_val, Complex.one_re, mul_one, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, Complex.re_ofReal_mul, Complex.natCast_re]
  field_simp

/-- Hypothesis-sharpness counterexample under standard Lean axioms when the noise regularization
hypothesis `0 < σSq` is dropped (`σSq = 0`):
1. When `R = 0` and `S = 0` (`M ≥ 1`), `detEquivResolventInv R 0 0 e = 0` is singular
   (determinant `0`, not positive definite) for every `e`.
2. Even with strictly positive definite `R = fun _ ↦ 1` (`M = K = 1`, `S = 0`), the fixed-point
   equation `e = detEquivFixedPointMap R 0 0 e` has no nonnegative solution (in fact no real
   solution at all, as it reduces to `e 0 = 1 + e 0`). -/
theorem hoydis_detEquiv_sharpness_zero_noise {M K : ℕ} (hM : 1 ≤ M) :
    (∀ e : Fin K → ℝ,
      detEquivResolventInv (fun _ : Fin K ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) 0 0 e = 0 ∧
      (detEquivResolventInv (fun _ : Fin K ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) 0 0 e).det = 0) ∧
    ¬ ∃ e : Fin 1 → ℝ, (∀ i, 0 ≤ e i) ∧
      ∀ i, e i = detEquivFixedPointMap
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 e i := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine ⟨fun e ↦ ?_, ?_⟩
  · have hzero :
        detEquivResolventInv (fun _ : Fin K ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) 0 0 e = 0 := by
      simp [detEquivResolventInv_def]
    exact ⟨hzero, by rw [hzero, Matrix.det_zero]⟩
  · rintro ⟨e, he_nonneg, he_fp⟩
    have h0 := he_fp 0
    have hinv_eq : detEquivResolventInv (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 e =
        (((1 / (1 + e 0) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      simp [detEquivResolventInv_def]
    have hres_eq : detEquivResolvent (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 e =
        (((1 + e 0 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      rw [detEquivResolvent_def, hinv_eq]
      have hpos : 0 < 1 + e 0 := by linarith [he_nonneg 0]
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
        one_div_mul_cancel hpos.ne', Complex.ofReal_one, one_smul]
    rw [detEquivFixedPointMap_def, hres_eq] at h0
    simp only [Nat.cast_one, div_one, one_mul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, mul_one, Complex.ofReal_re] at h0
    linarith

end PaperLib.ProbabilityTheory
