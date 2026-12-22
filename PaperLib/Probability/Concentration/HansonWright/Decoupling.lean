module

public import PaperLib.Probability.Concentration.HansonWright.Basic

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Basic
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Law
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Moments
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Bourgain Selector Decoupling and the Hanson–Wright Inequality

Bourgain selector decoupling for off-diagonal quadratic forms and the resulting two-sided
sub-gamma MGF and tail inequalities for sub-Gaussian, Gaussian, and Rademacher quadratic forms:

1. **Bourgain selector decoupling**: averaging over random index subsets `Λ : Finset n` reduces
   the off-diagonal quadratic-form MGF to a decoupled bilinear MGF on `P.prod P`
   (`ProbabilityTheory.mgf_quadFormOffDiag_le_decoupled`), yielding a two-sided sub-gamma MGF
   bound with parameters `(16 * K ^ 2 * ∑∑ A.offDiagPart i j ^ 2, 4 * K * ‖A‖₊)`.
2. **Hanson–Wright inequalities**: combining the diagonal squared-variable MGF bound with
   off-diagonal decoupling yields the master sub-gamma MGF bound, the sub-gamma Bernstein tail,
   the Rudelson–Vershynin two-regime `min`-exponent tail, and sharpened Gaussian and Rademacher
   specializations.

## Main declarations

* `ProbabilityTheory.mgf_quadFormOffDiag_le_decoupled`,
  `ProbabilityTheory.iIndepFun.hasTwoSidedSubGammaMGF_quadForm_offDiagPart`.
* `ProbabilityTheory.iIndepFun.hasTwoSidedSubGammaMGF_quadForm_sub_integral`,
  `ProbabilityTheory.iIndepFun.measureReal_abs_quadForm_sub_integral_ge_le`,
  `ProbabilityTheory.iIndepFun.measureReal_abs_quadForm_sub_integral_ge_le_of_hasSubgaussianMGF`.
* `ProbabilityTheory.hasTwoSidedSubGammaMGF_quadForm_sub_trace_gaussian`,
  `ProbabilityTheory.measureReal_abs_quadForm_sub_trace_ge_le_gaussian`,
  `ProbabilityTheory.hasTwoSidedSubGammaMGF_quadForm_sub_trace_rademacher`,
  `ProbabilityTheory.measureReal_abs_quadForm_sub_trace_ge_le_rademacher`,
  `ProbabilityTheory.hasTwoSidedSubGammaMGF_quadForm_sub_trace_rademacher_sharp`,
  `ProbabilityTheory.measureReal_abs_quadForm_sub_trace_ge_le_rademacher_sharp`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {Ω n : Type*}

private lemma sum_sq_nonneg [Fintype n] (A : Matrix n n ℝ) : 0 ≤ ∑ i : n, ∑ j : n, A i j ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma ofReal_integral_exp [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (f ω)) P) :
    ENNReal.ofReal (∫ ω, Real.exp (f ω) ∂P) = ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P :=
  ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma integrable_and_integral_exp_of_lintegral_le [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hm : AEMeasurable (fun ω ↦ Real.exp (f ω)) P)
    (hle : ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P ≤ ENNReal.ofReal C) :
    Integrable (fun ω ↦ Real.exp (f ω)) P ∧ ∫ ω, Real.exp (f ω) ∂P ≤ C := by
  have hint : Integrable (fun ω ↦ Real.exp (f ω)) P := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hle.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hC).mp (ofReal_integral_exp hint ▸ hle)⟩

/-! ### 1. Bourgain selector decoupling and off-diagonal sub-gamma MGF bound -/

section BourgainDecoupling

private lemma sum_ite_mem_compl [Fintype n] [DecidableEq n] (Λ : Finset n) (f : n → n → ℝ) :
    ∑ i : n, ∑ j : n, (if i ∈ Λ ∧ j ∈ Λᶜ then f i j else 0) = ∑ i ∈ Λ, ∑ j ∈ Λᶜ, f i j := by
  simp_rw [show ∀ i, ∑ j : n, (if i ∈ Λ ∧ j ∈ Λᶜ then f i j else 0) =
      if i ∈ Λ then ∑ j ∈ Λᶜ, f i j else 0 from fun i ↦ by
    by_cases hi : i ∈ Λ
    · simp only [hi, true_and, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
    · simp [hi], Finset.sum_ite_mem, Finset.univ_inter]

private lemma four_mul_sum_selector_finset_eq_card [Fintype n] [DecidableEq n] {i j : n}
    (hij : i ≠ j) :
    4 * (∑ Λ : Finset n, if i ∈ Λ ∧ j ∈ Λᶜ then (1 : ℝ) else 0) =
      (Fintype.card (Finset n) : ℝ) := by
  let flip (k : n) : Finset n ≃ Finset n :=
    ⟨(symmDiff · {k}), (symmDiff · {k}), fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hfl (p q : Finset n → Prop) [DecidablePred p] [DecidablePred q] (k : n)
      (h : ∀ Λ, p (flip k Λ) ↔ q Λ) :
      (∑ Λ : Finset n, if p Λ then (1 : ℝ) else 0) = ∑ Λ : Finset n, if q Λ then 1 else 0 := by
    rw [← Equiv.sum_comp (flip k)]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [h]
  have hff := hfl (fun Λ ↦ i ∉ Λ ∧ j ∉ Λ) (fun Λ ↦ i ∈ Λ ∧ j ∉ Λ) i
    fun _ ↦ by simp [flip, Finset.mem_symmDiff, hij.symm]
  have htt := hfl (fun Λ ↦ i ∈ Λ ∧ j ∈ Λ) (fun Λ ↦ i ∈ Λ ∧ j ∉ Λ) j
    fun _ ↦ by simp [flip, Finset.mem_symmDiff, hij]
  have hft := (hfl (fun Λ ↦ i ∉ Λ ∧ j ∈ Λ) (fun Λ ↦ i ∉ Λ ∧ j ∉ Λ) j
    fun _ ↦ by simp [flip, Finset.mem_symmDiff, hij]).trans hff
  simp only [Finset.mem_compl]
  calc 4 * (∑ Λ : Finset n, if i ∈ Λ ∧ j ∉ Λ then (1 : ℝ) else 0)
      = ∑ Λ : Finset n, ((if i ∈ Λ ∧ j ∉ Λ then (1 : ℝ) else 0) + (if i ∉ Λ ∧ j ∉ Λ then 1 else 0) +
          (if i ∈ Λ ∧ j ∈ Λ then 1 else 0) + (if i ∉ Λ ∧ j ∈ Λ then 1 else 0)) := by
        simp_rw [Finset.sum_add_distrib]; rw [hff, htt, hft]; ring
    _ = (Fintype.card (Finset n) : ℝ) := by
        rw [show (Fintype.card (Finset n) : ℝ) = ∑ _Λ : Finset n, (1 : ℝ) by simp]
        exact Finset.sum_congr rfl fun Λ _ ↦ by
          by_cases hi : i ∈ Λ <;> by_cases hj : j ∈ Λ <;> simp [hi, hj]

private lemma exp_quadForm_offDiagPart_le_avg [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X : n → Ω → ℝ) (t : ℝ) (ω : Ω) :
    Real.exp (t * quadForm A.offDiagPart X ω) ≤ (Fintype.card (Finset n) : ℝ)⁻¹ *
      ∑ Λ : Finset n, Real.exp (4 * t * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * X i ω * X j ω) := by
  have havg : quadForm A.offDiagPart X ω = (Fintype.card (Finset n) : ℝ)⁻¹ *
      ∑ Λ : Finset n, 4 * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * X i ω * X j ω := by
    have hc : (0 : ℝ) < (Fintype.card (Finset n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [eq_inv_mul_iff_mul_eq₀ hc.ne', quadForm_def, Finset.mul_sum,
      show (∑ Λ : Finset n, 4 * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * X i ω * X j ω) = ∑ Λ : Finset n,
          ∑ i : n, ∑ j : n, 4 * (if i ∈ Λ ∧ j ∈ Λᶜ then A i j * X i ω * X j ω else 0)
        from Finset.sum_congr rfl fun Λ _ ↦ by
          rw [← sum_ite_mem_compl Λ (fun i j ↦ A i j * X i ω * X j ω), Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.offDiagPart_apply_of_ne A hij, ← four_mul_sum_selector_finset_eq_card hij,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun Λ _ ↦ by by_cases h : i ∈ Λ ∧ j ∈ Λᶜ <;> simp [h]
  rw [havg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hj := convexOn_exp.map_sum_le (t := (Finset.univ : Finset (Finset n)))
    (w := fun _ ↦ (Fintype.card (Finset n) : ℝ)⁻¹)
    (p := fun Λ ↦ 4 * t * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * X i ω * X j ω) (fun _ _ ↦ by positivity)
    (by simp) (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  exact (le_of_eq (congrArg Real.exp (Finset.sum_congr rfl fun _ _ ↦ by ring))).trans hj

private lemma l2_opNorm_blockRestrict_le [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (Λ : Finset n) : ‖Matrix.of (fun i j : n ↦ if i ∈ Λ ∧ j ∈ Λᶜ then A i j else 0)‖ ≤ ‖A‖ := by
  let d (S : Finset n) : Matrix n n ℝ := Matrix.diagonal fun i : n ↦ if i ∈ S then 1 else 0
  have hd (S : Finset n) : ‖d S‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _; split_ifs <;> norm_num
  rw [show Matrix.of (fun i j : n ↦ if i ∈ Λ ∧ j ∈ Λᶜ then A i j else 0) = d Λ * A * d Λᶜ by
    ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, d, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
      Finset.sum_ite_eq']; by_cases hi : i ∈ Λ <;> by_cases hj : j ∈ Λᶜ <;> simp [hi, hj]]
  refine ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans ?_
  calc (‖d Λ‖ * ‖A‖) * ‖d Λᶜ‖ ≤ (1 * ‖A‖) * 1 := by gcongr; exacts [hd Λ, hd Λᶜ]
    _ = ‖A‖ := by ring

private lemma mgf_linear_subgaussian [MeasurableSpace Ω] {P : Measure Ω} {X : n → Ω → ℝ} {K : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) K P) (s : Finset n) (a : n → ℝ) :
    Integrable (fun ω ↦ Real.exp (∑ i ∈ s, a i * X i ω)) P ∧
      ∫ ω, Real.exp (∑ i ∈ s, a i * X i ω) ∂P ≤ Real.exp ((K : ℝ) / 2 * ∑ i ∈ s, a i ^ 2) := by
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun
    (hindep.comp (fun i x ↦ a i * x) fun _ ↦ by fun_prop) (s := s)
    (fun i _ ↦ (hX i).const_mul (a i))
  refine ⟨by simpa [one_mul] using hsum.integrable_exp_mul 1, ?_⟩
  have hmgf := hsum.mgf_le 1; simp only [mgf, one_mul, one_pow, mul_one, NNReal.coe_sum] at hmgf
  refine hmgf.trans_eq (congrArg Real.exp ?_)
  rw [show ∑ i ∈ s, ((⟨a i ^ 2, sq_nonneg (a i)⟩ * K : ℝ≥0) : ℝ) = (∑ i ∈ s, a i ^ 2) * (K : ℝ)
    by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ rfl]; ring

private lemma lintegral_gaussian_quadForm_psd [Fintype n] [DecidableEq n] (B : Matrix n n ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hB : 2 * s * ‖B‖ ^ 2 < 1) :
    ∫⁻ g : n → ℝ, ENNReal.ofReal (Real.exp (s * ∑ i : n, (∑ j : n, B i j * g j) ^ 2))
        ∂(Measure.pi fun _ : n ↦ gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp (s * (∑ i : n, ∑ j : n, B i j ^ 2) / (1 - 2 * s * ‖B‖ ^ 2))) := by
  set γn : Measure (n → ℝ) := Measure.pi fun _ : n ↦ gaussianReal 0 1; set M := Bᵀ * B
  have hM_psd : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  have hM_herm := hM_psd.isHermitian
  have hM_eig_le (k : n) : hM_herm.eigenvalues k ≤ ‖B‖ ^ 2 := by
    have h1 := norm_le_pi_norm hM_herm.eigenvalues k
    rwa [← hM_herm.l2_opNorm_eq_norm_eigenvalues, show ‖M‖ = ‖B‖ ^ 2 by
      simpa [M, sq, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose_mul_self B, Real.norm_eq_abs,
      abs_of_nonneg (hM_psd.eigenvalues_nonneg k)] at h1
  have hM_lt (k : n) : 2 * s * hM_herm.eigenvalues k < 1 := by nlinarith [hM_eig_le k]
  have hstd : stdGaussian (EuclideanSpace ℝ n) = γn.map (WithLp.toLp 2) := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun n ℝ)]
    congr 1; funext g; ext i; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hquad_eq (g : n → ℝ) : ∑ i : n, (∑ j : n, B i j * g j) ^ 2 =
      inner ℝ (WithLp.toLp 2 g) (M.toEuclideanLin (WithLp.toLp 2 g)) := by
    simp only [M, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (n → ℝ) → EuclideanSpace ℝ n) := by fun_prop
  have hint_std : Integrable (fun x : EuclideanSpace ℝ n ↦
      Real.exp (s * inner ℝ x (M.toEuclideanLin x))) (γn.map (WithLp.toLp 2)) :=
    hstd ▸ (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff
      hM_herm s).mpr hM_lt
  rw [← ofReal_integral_exp (by simp_rw [hquad_eq]; exact (integrable_map_measure
    hint_std.aestronglyMeasurable hmeas_toLp.aemeasurable).mp hint_std)]
  refine ENNReal.ofReal_le_ofReal ?_
  have htr : ∑ k : n, hM_herm.eigenvalues k = ∑ i : n, ∑ j : n, B i j ^ 2 := by
    have h1 := hM_herm.trace_eq_sum_eigenvalues; simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [← h1]; simp only [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      sq]; exact Finset.sum_comm
  calc ∫ g : n → ℝ, Real.exp (s * ∑ i : n, (∑ j : n, B i j * g j) ^ 2) ∂γn
      = ∏ k : n, (1 - 2 * s * hM_herm.eigenvalues k) ^ (-1 / 2 : ℝ) := by
        simp_rw [hquad_eq]
        rw [← TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hM_herm hM_lt, mgf, hstd,
          integral_map hmeas_toLp.aemeasurable (by fun_prop)]
    _ = Real.exp (∑ k : n, (1 / 2 : ℝ) * (-Real.log (1 - 2 * s * hM_herm.eigenvalues k))) := by
        rw [Real.exp_sum]; refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [Real.rpow_def_of_pos (sub_pos.mpr (hM_lt k))]; congr 1; ring
    _ ≤ Real.exp (∑ k : n, (1 / 2 : ℝ) * (2 * s * hM_herm.eigenvalues k / (1 - 2 * s * ‖B‖ ^ 2))) :=
        Real.exp_le_exp.mpr (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (by
          have hu := hM_lt k; have h1 := Real.one_sub_inv_le_log_of_pos (sub_pos.mpr hu)
          have h2 : (1 - 2 * s * hM_herm.eigenvalues k)⁻¹ - 1 =
              2 * s * hM_herm.eigenvalues k / (1 - 2 * s * hM_herm.eigenvalues k) := by
            field_simp [sub_ne_zero.mpr hu.ne']; ring
          have h3 : -Real.log (1 - 2 * s * hM_herm.eigenvalues k) ≤
              (1 - 2 * s * hM_herm.eigenvalues k)⁻¹ - 1 := by linarith only [h1]
          rw [h2] at h3
          exact h3.trans (div_le_div_of_nonneg_left
            (mul_nonneg (by positivity) (hM_psd.eigenvalues_nonneg k)) (by linarith)
            (by nlinarith [hM_eig_le k]))) (by positivity))
    _ = Real.exp (s * (∑ i : n, ∑ j : n, B i j ^ 2) / (1 - 2 * s * ‖B‖ ^ 2)) := by
        congr 1; rw [← htr, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma lintegral_linear_gaussian [Fintype n] (c : n → ℝ) :
    ENNReal.ofReal (Real.exp ((∑ j : n, c j ^ 2) / 2)) =
      ∫⁻ g : n → ℝ, ENNReal.ofReal (Real.exp (∑ j : n, c j * g j))
        ∂(Measure.pi fun _ : n ↦ gaussianReal 0 1) := by
  set γn : Measure (n → ℝ) := Measure.pi fun _ : n ↦ gaussianReal 0 1
  have hind : iIndepFun (fun (j : n) (g : n → ℝ) ↦ g j) γn :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  rw [← ofReal_integral_exp (mgf_linear_subgaussian hind (fun j ↦
    hasSubgaussianMGF_of_hasLaw_gaussianReal ⟨(measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval _ j).map_eq⟩) Finset.univ c).1]; congr 1
  have hcomp : iIndepFun (fun (j : n) (g : n → ℝ) ↦ c j * g j) γn :=
    hind.comp (fun j u ↦ c j * u) fun _ ↦ by fun_prop
  rw [show ∫ g : n → ℝ, Real.exp (∑ j : n, c j * g j) ∂γn =
      mgf (fun g : n → ℝ ↦ ∑ j : n, c j * g j) γn 1 by simp [mgf],
    hcomp.mgf_sum_of_aemeasurable (fun j _ ↦ ((measurable_pi_apply j).const_mul _).aemeasurable),
    Finset.sum_div, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mgf_const_mul, ← mgf_id_map (measurable_pi_apply j).aemeasurable,
    (measurePreserving_eval _ j).map_eq, mgf_id_gaussianReal]; simp [mul_one, mul_comm]

section DecouplingMain

variable [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω}

private lemma decoupled_exp_bound {X : n → Ω → ℝ} {K : ℝ≥0} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) K P) (A : Matrix n n ℝ) (Λ : Finset n) {t : ℝ}
    (ht : 4 * (K : ℝ) * ‖A‖ * |t| < 1) :
    Integrable (fun p : Ω × Ω ↦
        Real.exp (4 * t * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * X i p.1 * X j p.2)) (P.prod P) ∧
      ∫ p : Ω × Ω, Real.exp (4 * t * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * X i p.1 * X j p.2) ∂(P.prod P) ≤
        Real.exp (8 * (K : ℝ) ^ 2 * (∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j ^ 2) * t ^ 2 /
          (1 - 4 * (K : ℝ) * ‖A‖ * |t|)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set B : Matrix n n ℝ := Matrix.of fun i j ↦ if i ∈ Λ ∧ j ∈ Λᶜ then A i j else 0
  set γn : Measure (n → ℝ) := Measure.pi fun _ : n ↦ gaussianReal 0 1
  have hB_le : 4 * (K : ℝ) * ‖B‖ * |t| ≤ 4 * (K : ℝ) * ‖A‖ * |t| := by
    have := l2_opNorm_blockRestrict_le A Λ; gcongr
  have hB_sq : (4 * (K : ℝ) * ‖B‖ * |t|) ^ 2 = 2 * (8 * (K : ℝ) ^ 2 * t ^ 2) * ‖B‖ ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
  simp_rw [show ∀ u v : n → ℝ, ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * u i * v j =
      ∑ i : n, ∑ j : n, B i j * u i * v j from fun u v ↦ by
    simpa [B, ite_mul] using (sum_ite_mem_compl Λ (fun i j ↦ A i j * u i * v j)).symm,
    show ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j ^ 2 = ∑ i : n, ∑ j : n, B i j ^ 2 by
      simpa [B, apply_ite (· ^ 2)] using (sum_ite_mem_compl Λ (fun i j ↦ A i j ^ 2)).symm]
  have hmeas_prod : AEMeasurable
      (fun p : Ω × Ω ↦ Real.exp (4 * t * ∑ i : n, ∑ j : n, B i j * X i p.1 * X j p.2))
      (P.prod P) := ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      (((hX i).aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).const_mul (B i j)).mul
      ((hX j).aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).const_mul _).exp
  refine integrable_and_integral_exp_of_lintegral_le (Real.exp_nonneg _) hmeas_prod ?_
  rw [lintegral_prod _ hmeas_prod.ennreal_ofReal]
  have hinner (ω₁ : Ω) :
      ∫⁻ ω₂, ENNReal.ofReal (Real.exp (4 * t * ∑ i : n, ∑ j : n, B i j * X i ω₁ * X j ω₂)) ∂P ≤
        ∫⁻ g : n → ℝ, ENNReal.ofReal (Real.exp
          (∑ i : n, (4 * t * √(K : ℝ) * ∑ j : n, B i j * g j) * X i ω₁)) ∂γn := by
    simp_rw [show ∀ ω₂, 4 * t * ∑ i : n, ∑ j : n, B i j * X i ω₁ * X j ω₂ =
        ∑ j : n, (4 * t * ∑ i : n, B i j * X i ω₁) * X j ω₂ from fun ω₂ ↦ by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hmgf := mgf_linear_subgaussian hindep hX Finset.univ (fun j ↦ 4 * t * ∑ i, B i j * X i ω₁)
    set c : n → ℝ := fun j ↦ 4 * t * √(K : ℝ) * ∑ i : n, B i j * X i ω₁
    rw [← ofReal_integral_exp hmgf.1]
    refine (ENNReal.ofReal_le_ofReal (hmgf.2.trans_eq (congrArg Real.exp (show
        (K : ℝ) / 2 * ∑ j : n, (4 * t * ∑ i : n, B i j * X i ω₁) ^ 2 = (∑ j : n, c j ^ 2) / 2 by
      rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [c, mul_pow, Real.sq_sqrt K.coe_nonneg]; ring)))).trans ?_
    rw [lintegral_linear_gaussian c]; refine le_of_eq (lintegral_congr fun g ↦ ?_); congr 2
    simp only [c]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  calc ∫⁻ ω₁, ∫⁻ ω₂, ENNReal.ofReal
          (Real.exp (4 * t * ∑ i : n, ∑ j : n, B i j * X i ω₁ * X j ω₂)) ∂P ∂P
      ≤ ∫⁻ g : n → ℝ, ∫⁻ ω₁, ENNReal.ofReal (Real.exp
          (∑ i : n, (4 * t * √(K : ℝ) * ∑ j : n, B i j * g j) * X i ω₁)) ∂P ∂γn :=
        (lintegral_mono hinner).trans_eq (lintegral_lintegral_swap
          (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
            (show Measurable fun p : Ω × (n → ℝ) ↦
              4 * t * √(K : ℝ) * ∑ j : n, B i j * p.2 j by fun_prop).aemeasurable.mul
            ((hX i).aemeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst)).exp.ennreal_ofReal)
    _ ≤ ∫⁻ g : n → ℝ, ENNReal.ofReal (Real.exp
          (8 * (K : ℝ) ^ 2 * t ^ 2 * ∑ i : n, (∑ j : n, B i j * g j) ^ 2)) ∂γn :=
        lintegral_mono fun g ↦ by
          have hmgf := mgf_linear_subgaussian hindep hX Finset.univ
            (fun i ↦ 4 * t * √(K : ℝ) * ∑ j : n, B i j * g j)
          rw [← ofReal_integral_exp hmgf.1]
          exact ENNReal.ofReal_le_ofReal (hmgf.2.trans_eq (congrArg Real.exp (by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
              simp only [mul_pow, Real.sq_sqrt K.coe_nonneg]; ring)))
    _ ≤ ENNReal.ofReal (Real.exp (8 * (K : ℝ) ^ 2 * t ^ 2 * (∑ i : n, ∑ j : n, B i j ^ 2) /
          (1 - 2 * (8 * (K : ℝ) ^ 2 * t ^ 2) * ‖B‖ ^ 2))) :=
        lintegral_gaussian_quadForm_psd B (by positivity)
          (by nlinarith [show 0 ≤ 4 * (K : ℝ) * ‖B‖ * |t| by positivity])
    _ ≤ ENNReal.ofReal (Real.exp (8 * (K : ℝ) ^ 2 * (∑ i : n, ∑ j : n, B i j ^ 2) * t ^ 2 /
          (1 - 4 * (K : ℝ) * ‖A‖ * |t|))) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        rw [show 8 * (K : ℝ) ^ 2 * t ^ 2 * (∑ i : n, ∑ j : n, B i j ^ 2) =
            8 * (K : ℝ) ^ 2 * (∑ i : n, ∑ j : n, B i j ^ 2) * t ^ 2 by ring]
        exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by positivity) (sum_sq_nonneg B))
          (sq_nonneg t)) (by linarith)
          (by nlinarith [show 0 ≤ 4 * (K : ℝ) * ‖B‖ * |t| by positivity])))

private lemma selector_coupled_eq_decoupled {X : n → Ω → ℝ} {K : ℝ≥0} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) K P) (A : Matrix n n ℝ) (Λ : Finset n) {t : ℝ}
    (ht : 4 * (K : ℝ) * ‖A‖ * |t| < 1) :
    Integrable (fun ω ↦ Real.exp (4 * t * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * X i ω * X j ω)) P ∧
      ∫ ω, Real.exp (4 * t * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * X i ω * X j ω) ∂P =
        ∫ p : Ω × Ω, Real.exp (4 * t * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * X i p.1 * X j p.2)
          ∂(P.prod P) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure; let Λ' : Finset n := Λᶜ
  have hm (S : Finset n) : AEMeasurable (fun ω (i : S) ↦ X i.val ω) P :=
    AEMeasurable.of_eval fun i ↦ (hX i.val).aemeasurable
  let φ : (Λ → ℝ) × (Λ' → ℝ) → ℝ :=
    fun uv ↦ Real.exp (4 * t * ∑ i : Λ, ∑ j : Λ', A i.val j.val * uv.1 i * uv.2 j)
  have hid : IdentDistrib (φ ∘ fun ω ↦ (fun i : Λ ↦ X i.val ω, fun j : Λ' ↦ X j.val ω))
      (φ ∘ fun p : Ω × Ω ↦ (fun i : Λ ↦ X i.val p.1, fun j : Λ' ↦ X j.val p.2)) P (P.prod P) :=
    IdentDistrib.comp ⟨(hm Λ).prodMk (hm Λ'),
      ((hm Λ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        ((hm Λ').comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd), by
      rw [(hindep.indepFun_finset₀ Λ Λ' disjoint_compl_right
        fun i ↦ (hX i).aemeasurable).map_prod_eq_prod_map_map (hm Λ) (hm Λ'),
        Measure.map_prod_map_of_aemeasurable _ _ (hm Λ) (hm Λ')]; rfl⟩
      (show Measurable φ by fun_prop)
  have hsum (u v : n → ℝ) : φ (fun i : Λ ↦ u i.val, fun j : Λ' ↦ v j.val) =
      Real.exp (4 * t * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * u i * v j) := by
    change Real.exp (4 * t * ∑ i : Λ, ∑ j : Λ', A i.val j.val * u i.val * v j.val) = _
    congr 2; rw [Finset.sum_coe_sort Λ (fun i ↦ ∑ j : Λ', A i j.val * u i * v j.val)]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_coe_sort Λ' fun j ↦ A i j * u i * v j
  rw [show (φ ∘ fun ω ↦ (fun i : Λ ↦ X i.val ω, fun j : Λ' ↦ X j.val ω)) = _ from
      funext fun ω ↦ hsum (X · ω) (X · ω),
    show (φ ∘ fun p : Ω × Ω ↦ (fun i : Λ ↦ X i.val p.1, fun j : Λ' ↦ X j.val p.2)) = _ from
      funext fun p ↦ hsum (X · p.1) (X · p.2)] at hid
  exact ⟨hid.integrable_iff.mpr (decoupled_exp_bound hindep hX A Λ ht).1, hid.integral_eq⟩

private lemma integrable_exp_quadForm_offDiagPart {X : n → Ω → ℝ} {K : ℝ≥0} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) K P) (A : Matrix n n ℝ) {t : ℝ}
    (ht : 4 * (K : ℝ) * ‖A‖ * |t| < 1) :
    Integrable (fun ω ↦ Real.exp (t * quadForm A.offDiagPart X ω)) P := by
  have hmeas : AEMeasurable (fun ω ↦ Real.exp (t * quadForm A.offDiagPart X ω)) P := by
    simp_rw [quadForm_def]
    exact ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        ((hX i).aemeasurable.const_mul (A.offDiagPart i j)).mul (hX j).aemeasurable).const_mul
      t).exp
  exact Integrable.mono' ((integrable_finsetSum Finset.univ fun Λ _ ↦
      (selector_coupled_eq_decoupled hindep hX A Λ ht).1).const_mul _)
    hmeas.aestronglyMeasurable
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                           exact exp_quadForm_offDiagPart_le_avg A X t ω)

/-- **Bourgain selector decoupling**: for mutually independent `K`-sub-Gaussian coordinates and
`4 * K * ‖A‖ * |t| < 1`, there exists `Λ : Finset n` bounding `mgf (quadForm A.offDiagPart X) P t`
by the decoupled bilinear MGF on `P.prod P`. -/
theorem mgf_quadFormOffDiag_le_decoupled {X : n → Ω → ℝ} {K : ℝ≥0} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) K P) (A : Matrix n n ℝ) {t : ℝ}
    (ht : 4 * (K : ℝ) * ‖A‖ * |t| < 1) :
    ∃ Λ : Finset n, mgf (quadForm A.offDiagPart X) P t ≤
      ∫ p : Ω × Ω, Real.exp (4 * t * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * X i p.1 * X j p.2)
        ∂(P.prod P) := by
  have hc : (0 : ℝ) < (Fintype.card (Finset n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hint_Λ (Λ : Finset n) := (selector_coupled_eq_decoupled hindep hX A Λ ht).1
  have havg_le : mgf (quadForm A.offDiagPart X) P t ≤ (Fintype.card (Finset n) : ℝ)⁻¹ *
      ∑ Λ : Finset n, ∫ p : Ω × Ω,
        Real.exp (4 * t * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * X i p.1 * X j p.2) ∂(P.prod P) :=
    (integral_mono (integrable_exp_quadForm_offDiagPart hindep hX A ht)
      ((integrable_finsetSum Finset.univ fun Λ _ ↦ hint_Λ Λ).const_mul _)
      (exp_quadForm_offDiagPart_le_avg A X t)).trans_eq (by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun Λ _ ↦ hint_Λ Λ]
        congr 1; exact Finset.sum_congr rfl fun Λ _ ↦
          (selector_coupled_eq_decoupled hindep hX A Λ ht).2)
  obtain ⟨Λ₀, _, hΛ₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset n))
    (fun Λ ↦ ∫ p : Ω × Ω, Real.exp (4 * t * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * X i p.1 * X j p.2)
      ∂(P.prod P)) Finset.univ_nonempty
  refine ⟨Λ₀, havg_le.trans ((mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun Λ _ ↦ hΛ₀ Λ (Finset.mem_univ Λ)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])) (by positivity)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]))⟩

/-- **Sub-gamma MGF bound for the off-diagonal quadratic form** with parameters
`(16 * K ^ 2 * ∑∑ A.offDiagPart i j ^ 2, 4 * K * ‖A‖₊)`. -/
theorem iIndepFun.hasTwoSidedSubGammaMGF_quadForm_offDiagPart {X : n → Ω → ℝ} {K : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) K P) (A : Matrix n n ℝ) :
    HasTwoSidedSubGammaMGF (quadForm A.offDiagPart X)
      (16 * K ^ 2 * Real.toNNReal (∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2))
      (4 * K * ‖A‖₊) P := by
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have hnorm : ((4 * K * ‖A‖₊ : ℝ≥0) : ℝ) = 4 * (K : ℝ) * ‖A‖ := by push_cast; rfl
  refine ⟨fun t hct ↦ integrable_exp_quadForm_offDiagPart hindep hX A (by rwa [hnorm] at hct),
    fun t hct ↦ ?_⟩
  have ht : 4 * (K : ℝ) * ‖A‖ * |t| < 1 := by rwa [hnorm] at hct
  obtain ⟨Λ, hΛ⟩ := mgf_quadFormOffDiag_le_decoupled hindep hX A ht
  refine hΛ.trans ((decoupled_exp_bound hindep hX A Λ ht).2.trans (Real.exp_le_exp.mpr ?_))
  have hsub : ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j ^ 2 ≤ ∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2 := by
    rw [← sum_ite_mem_compl Λ (fun i j ↦ A i j ^ 2)]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with h
    · rw [Matrix.offDiagPart_apply_of_ne A (ne_of_mem_of_not_mem h.1 (Finset.mem_compl.mp h.2))]
    · exact sq_nonneg _
  have hden : (0 : ℝ) < 1 - 4 * (K : ℝ) * ‖A‖ * |t| := sub_pos.mpr ht
  rw [hnorm]; push_cast; rw [Real.coe_toNNReal _ (sum_sq_nonneg A.offDiagPart),
    show (16 : ℝ) * (K : ℝ) ^ 2 * (∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2) * t ^ 2 /
        (2 * (1 - 4 * (K : ℝ) * ‖A‖ * |t|)) =
      8 * (K : ℝ) ^ 2 * (∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2) * t ^ 2 /
        (1 - 4 * (K : ℝ) * ‖A‖ * |t|) by field_simp [hden.ne']; ring]
  gcongr

end DecouplingMain

end BourgainDecoupling

/-! ### 2. General sub-Gaussian, Gaussian, and Rademacher Hanson–Wright inequalities -/

section HansonWright

private lemma sum_sq_pos_of_ne_zero [Fintype n] {A : Matrix n n ℝ} (hA : A ≠ 0) :
    0 < ∑ i : n, ∑ j : n, A i j ^ 2 := by
  by_contra hle; push Not at hle; apply hA; ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _).mp (le_antisymm hle (sum_sq_nonneg A)) i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h1 j
    (Finset.mem_univ j))

private lemma exp_neg_bernstein_le_exp_neg_min {a b v c t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : b ≤ a) (hv : 0 < v) (hc : 0 < c) (ht : 0 ≤ t) :
    Real.exp (-t ^ 2 / (2 * (a * v + b * c * t))) ≤
      Real.exp (-(1 / (4 * a) : ℝ) * min (t ^ 2 / v) (t / c)) := by
  refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_mul, neg_le_neg_iff]
  rcases le_total (b * c * t) (a * v) with hcv | hvc
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      ((le_of_eq (show (1 / (4 * a) : ℝ) * (t ^ 2 / v) = t ^ 2 / (4 * (a * v)) by ring)).trans
        (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)))
  · have ht_pos : 0 < t := by
      by_contra hle; push Not at hle; nlinarith [mul_pos ha hv, mul_pos hb hc]
    have hct : 0 < c * t := mul_pos hc ht_pos
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
      ((le_of_eq (show (1 / (4 * a) : ℝ) * (t / c) = t ^ 2 / (4 * (a * c * t)) by field_simp)).trans
        (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by nlinarith)))

variable [MeasurableSpace Ω] {P : Measure Ω}

private lemma hasTwoSidedSubGammaMGF_add_dependent {Y Z : Ω → ℝ} {v₁ v₂ c : ℝ≥0}
    (hY : HasTwoSidedSubGammaMGF Y v₁ c P) (hZ : HasTwoSidedSubGammaMGF Z v₂ c P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ Y ω + Z ω) (2 * (v₁ + v₂)) (2 * c) P := by
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have h2t {t : ℝ} (ht : ((2 * c : ℝ≥0) : ℝ) * |t| < 1) : (c : ℝ) * |2 * t| < 1 := by
    rw [abs_mul, abs_of_pos two_pos]; push_cast at ht; linarith
  have hmem (W : Ω → ℝ) (v : ℝ≥0) (hW : HasTwoSidedSubGammaMGF W v c P) {t : ℝ}
      (hct : ((2 * c : ℝ≥0) : ℝ) * |t| < 1) : MemLp (fun ω ↦ Real.exp (t * W ω)) 2 P := by
    rw [memLp_two_iff_integrable_sq ((hW.right.aemeasurable.const_mul t).exp.aestronglyMeasurable)]
    simpa [← Real.exp_natCast_mul, mul_assoc] using hW.integrable_exp_mul (h2t hct)
  refine ⟨fun t hct ↦ by
      have hmul : Integrable (fun ω ↦ Real.exp (t * Y ω) * Real.exp (t * Z ω)) P :=
        (hmem Y v₁ hY hct).integrable_mul (hmem Z v₂ hZ hct)
      simpa only [mul_add, Real.exp_add] using hmul, fun t hct ↦ ?_⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two
    (.of_forall fun _ ↦ (Real.exp_pos _).le) (.of_forall fun _ ↦ (Real.exp_pos _).le)
    (by simpa using hmem Y v₁ hY hct) (by simpa using hmem Z v₂ hZ hct)
  simp_rw [show ∀ (W : Ω → ℝ) (ω : Ω), Real.exp (t * W ω) ^ (2 : ℝ) = Real.exp (2 * t * W ω)
    from fun W ω ↦ by rw [← Real.exp_mul]; congr 1; ring] at hcs
  have hden : (0 : ℝ) < 1 - ((2 * c : ℝ≥0) : ℝ) * |t| := sub_pos.mpr hct
  refine (show mgf (fun ω ↦ Y ω + Z ω) P t ≤ mgf Y P (2 * t) ^ (1 / 2 : ℝ) *
      mgf Z P (2 * t) ^ (1 / 2 : ℝ) by simpa only [mgf, mul_add, Real.exp_add] using hcs).trans
    ((mul_le_mul (Real.rpow_le_rpow mgf_nonneg (hY.mgf_le (h2t hct)) (by positivity))
      (Real.rpow_le_rpow mgf_nonneg (hZ.mgf_le (h2t hct)) (by positivity))
      (Real.rpow_nonneg mgf_nonneg _) (Real.rpow_nonneg (Real.exp_nonneg _) _)).trans_eq ?_)
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
    show (c : ℝ) * |2 * t| = ((2 * c : ℝ≥0) : ℝ) * |t| by
      rw [abs_mul, abs_of_pos two_pos]; push_cast; ring]
  congr 1; push_cast at hden ⊢; field_simp [hden.ne']

variable [Fintype n] [DecidableEq n]

private lemma hasTwoSidedSubGammaMGF_quadForm_of_diag_bound {X : n → Ω → ℝ} {K v₀ v₁ c₀ : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) K P) (μ : n → ℝ)
    (hdiag : ∀ i, HasTwoSidedSubGammaMGF (fun ω ↦ X i ω ^ 2 - μ i) v₀ c₀ P)
    (hc : c₀ ≤ 4 * K) (hv₀ : v₀ ≤ v₁) (hv_off : 16 * K ^ 2 ≤ v₁) (A : Matrix n n ℝ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ quadForm A X ω - ∑ i : n, A i i * μ i)
      (2 * v₁ * Real.toNNReal (∑ i : n, ∑ j : n, A i j ^ 2)) (8 * K * ‖A‖₊) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [show (fun ω ↦ quadForm A X ω - ∑ i : n, A i i * μ i) =
      fun ω ↦ (∑ i : n, A i i * (X i ω ^ 2 - μ i)) + quadForm A.offDiagPart X ω from
    funext fun ω ↦ by
      rw [quadForm_eq_diag_add_offDiag, ← sub_add_eq_add_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hdiag_sum := HasTwoSidedSubGammaMGF.sum_of_iIndepFun
    (hindep.comp (fun i x ↦ A i i * (x ^ 2 - μ i)) fun _ ↦ by fun_prop) (s := Finset.univ)
    (fun i _ ↦ (hdiag i).const_mul (A i i))
  refine (hasTwoSidedSubGammaMGF_add_dependent (hdiag_sum.mono le_rfl (Finset.sup_le fun i _ ↦ by
      rw [mul_comm (‖A i i‖₊) c₀]
      have : ‖A i i‖₊ ≤ ‖A‖₊ := by exact_mod_cast Matrix.abs_diag_le_l2_opNorm A i
      gcongr))
    (hindep.hasTwoSidedSubGammaMGF_quadForm_offDiagPart hX A)).mono ?_ (le_of_eq (by ring))
  change ((2 * ((∑ i : n, ‖A i i‖₊ ^ 2 * v₀) +
      16 * K ^ 2 * Real.toNNReal (∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2)) : ℝ≥0) : ℝ) ≤
    ((2 * v₁ * Real.toNNReal (∑ i : n, ∑ j : n, A i j ^ 2) : ℝ≥0) : ℝ)
  have hv₀' : (v₀ : ℝ) ≤ v₁ := hv₀
  have hv_off' : 16 * (K : ℝ) ^ 2 ≤ v₁ := by exact_mod_cast hv_off
  push_cast; rw [Real.coe_toNNReal _ (sum_sq_nonneg A.offDiagPart),
    Real.coe_toNNReal _ (sum_sq_nonneg A)]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_mul, ← Matrix.sum_diag_sq_add_sum_offDiagPart_sq A]
  nlinarith [show 0 ≤ ∑ i : n, A i i ^ 2 from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
    sum_sq_nonneg A.offDiagPart]

/-- **Master sub-gamma MGF bound for Hanson–Wright**: for mutually independent `K`-sub-Gaussian
random variables `X : n → Ω → ℝ` and any matrix `A : Matrix n n ℝ`, `quadForm A X - ∫ quadForm A X`
has a two-sided sub-gamma MGF with parameters `(512 * K ^ 2 * ∑∑ A i j ^ 2, 8 * K * ‖A‖₊)`. -/
theorem iIndepFun.hasTwoSidedSubGammaMGF_quadForm_sub_integral {X : n → Ω → ℝ} {K : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) K P) (A : Matrix n n ℝ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ quadForm A X ω - ∫ ω', quadForm A X ω' ∂P)
      (512 * K ^ 2 * Real.toNNReal (∑ i : n, ∑ j : n, A i j ^ 2)) (8 * K * ‖A‖₊) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [integral_quadForm_eq_sum_diag A hindep (fun i ↦ (hX i).integrable)
    (fun i ↦ ((hX i).memLp 2).integrable_sq) (fun i ↦ (hX i).integral_eq_zero)]
  exact (hasTwoSidedSubGammaMGF_quadForm_of_diag_bound hindep hX (fun i ↦ ∫ ω', X i ω' ^ 2 ∂P)
    (fun i ↦ hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF (hX i))
    le_rfl le_rfl (by change (16 * (K : ℝ) ^ 2 : ℝ) ≤ 256 * (K : ℝ) ^ 2; nlinarith) A).mono
    (le_of_eq (by ring)) le_rfl

/-- **General sub-Gaussian Hanson–Wright inequality (sub-gamma Bernstein form)** for all `A` and
`t ≥ 0`. -/
theorem iIndepFun.measureReal_abs_quadForm_sub_integral_ge_le {X : n → Ω → ℝ} {K : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) K P) (A : Matrix n n ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂P|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (512 * (K : ℝ) ^ 2 * (∑ i : n, ∑ j : n, A i j ^ 2) +
        8 * (K : ℝ) * ‖A‖ * t))) :=
  ((hindep.hasTwoSidedSubGammaMGF_quadForm_sub_integral hX A).measureReal_abs_ge_le ht).trans_eq
    (by congr 2; push_cast; rw [Real.coe_toNNReal _ (sum_sq_nonneg A)])

/-- **General sub-Gaussian Hanson–Wright inequality (Rudelson–Vershynin 2013, Theorem 1.1)**:
for mutually independent `K`-sub-Gaussian variables (`0 < K`) and any nonzero matrix `A ≠ 0`,
`P.real {ω | t ≤ |quadForm A X ω - ∫ quadForm A X ∂P|}` satisfies the two-regime `min`-exponent
tail bound with universal constant `1 / 2048`. -/
theorem iIndepFun.measureReal_abs_quadForm_sub_integral_ge_le_of_hasSubgaussianMGF {X : n → Ω → ℝ}
    {K : ℝ≥0} (hindep : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) K P) (hK : 0 < (K : ℝ))
    {A : Matrix n n ℝ} (hA : A ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂P|} ≤
      2 * Real.exp (-(1 / 2048 : ℝ) *
        min (t ^ 2 / ((K : ℝ) ^ 2 * ∑ i : n, ∑ j : n, A i j ^ 2)) (t / ((K : ℝ) * ‖A‖))) := by
  have := norm_pos_iff.mpr hA; have := sum_sq_pos_of_ne_zero hA
  refine (hindep.measureReal_abs_quadForm_sub_integral_ge_le hX A ht).trans
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  simpa only [mul_assoc, show (4 * 512 : ℝ) = 2048 by norm_num] using
    exp_neg_bernstein_le_exp_neg_min (a := 512) (b := 8) (v := (K : ℝ) ^ 2 * ∑ i, ∑ j, A i j ^ 2)
      (c := (K : ℝ) * ‖A‖) (by norm_num) (by norm_num) (by norm_num) (by positivity)
      (by positivity) ht

/-- **Sub-gamma MGF bound for Gaussian quadratic forms**: combining the exact `(2, 2)` $\chi^2_1$
diagonal bound with Bourgain off-diagonal decoupling yields `(32 * ∑∑ A i j ^ 2, 8 * ‖A‖₊)`. -/
theorem hasTwoSidedSubGammaMGF_quadForm_sub_trace_gaussian {Z : n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (A : Matrix n n ℝ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ quadForm A Z ω - A.trace)
      (32 * Real.toNNReal (∑ i : n, ∑ j : n, A i j ^ 2)) (8 * ‖A‖₊) P := by
  rw [show A.trace = ∑ i : n, A i i * (1 : ℝ) by simp [Matrix.trace, Matrix.diag]]
  exact (hasTwoSidedSubGammaMGF_quadForm_of_diag_bound hindep
    (fun i ↦ hasSubgaussianMGF_of_hasLaw_gaussianReal (hZ i)) (fun _ ↦ 1)
    (fun i ↦ hasTwoSidedSubGammaMGF_sq_sub_one_gaussianReal (hZ i))
    (by norm_num) (by norm_num : (2 : ℝ≥0) ≤ 16) (by norm_num) A).mono
    (le_of_eq (by norm_num)) (le_of_eq (by ring))

/-- **Gaussian Hanson–Wright inequality**: for mutually independent `gaussianReal 0 1` variables
`Z : n → Ω → ℝ`, any matrix `A : Matrix n n ℝ`, and every `t ≥ 0`. -/
theorem measureReal_abs_quadForm_sub_trace_ge_le_gaussian {Z : n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (A : Matrix n n ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadForm A Z ω - A.trace|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (32 * (∑ i : n, ∑ j : n, A i j ^ 2) + 8 * ‖A‖ * t))) :=
  ((hasTwoSidedSubGammaMGF_quadForm_sub_trace_gaussian hindep hZ A).measureReal_abs_ge_le
    ht).trans_eq (by congr 2; push_cast; rw [Real.coe_toNNReal _ (sum_sq_nonneg A)])

private lemma ae_quadForm_sub_trace_eq_offDiag_rademacher {ε : n → Ω → ℝ}
    (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) (A : Matrix n n ℝ) :
    (fun ω ↦ quadForm A ε ω - A.trace) =ᵐ[P] quadForm A.offDiagPart ε := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hε i).map_eq]
    with ω hω
  rw [quadForm_eq_diag_add_offDiag A ε ω, show ∑ i : n, A i i * ε i ω ^ 2 = A.trace by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_congr rfl fun i _ ↦ by rcases hω i with h | h <;> simp [h]]; ring

/-- **Sub-gamma MGF bound for Rademacher quadratic forms**: since `ε i ^ 2 = 1` almost surely, the
diagonal cancels `A.trace`, giving `(16 * ∑∑ A.offDiagPart i j ^ 2, 4 * ‖A.offDiagPart‖₊)`. -/
theorem hasTwoSidedSubGammaMGF_quadForm_sub_trace_rademacher {ε : n → Ω → ℝ}
    (hindep : iIndepFun ε P) (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (A : Matrix n n ℝ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ quadForm A ε ω - A.trace)
      (16 * Real.toNNReal (∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2)) (4 * ‖A.offDiagPart‖₊) P := by
  have hcongr : quadForm A.offDiagPart.offDiagPart ε =ᵐ[P] fun ω ↦ quadForm A ε ω - A.trace := by
    rw [Matrix.offDiagPart_offDiagPart]
    exact (ae_quadForm_sub_trace_eq_offDiag_rademacher hε A).symm
  simpa [Matrix.offDiagPart_offDiagPart] using
    (hindep.hasTwoSidedSubGammaMGF_quadForm_offDiagPart
      (fun i ↦ hasSubgaussianMGF_of_hasLaw_rademacherMeasure (hε i)) A.offDiagPart).congr hcongr

/-- **Rademacher Hanson–Wright inequality**: for mutually independent Rademacher variables
`ε : n → Ω → ℝ`, any matrix `A : Matrix n n ℝ`, and every `t ≥ 0`. -/
theorem measureReal_abs_quadForm_sub_trace_ge_le_rademacher {ε : n → Ω → ℝ}
    (hindep : iIndepFun ε P) (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadForm A ε ω - A.trace|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (16 * (∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2) +
        4 * ‖A.offDiagPart‖ * t))) :=
  ((hasTwoSidedSubGammaMGF_quadForm_sub_trace_rademacher hindep hε A).measureReal_abs_ge_le
    ht).trans_eq (by congr 2; push_cast; rw [Real.coe_toNNReal _ (sum_sq_nonneg A.offDiagPart)])

private lemma neg_half_log_one_sub_sub_half_le {u : ℝ} (hu : |u| < 1) :
    -(1 / 2 : ℝ) * Real.log (1 - u) - u / 2 ≤ u ^ 2 / (4 * (1 - |u|)) := by
  have h1a : 0 < 1 - |u| := sub_pos.mpr hu
  have hstep : ∀ x : ℝ, 0 ≤ x → x < 1 → -Real.log (1 - x) - x ≤ x ^ 2 / (2 * (1 - x)) := by
    intro x hx hx1
    have hmono : MonotoneOn (fun t : ℝ ↦ t ^ 2 / (2 * (1 - t)) + t + Real.log (1 - t))
        (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
      · intro t ht; have ht1 : (1 - t) ≠ 0 := by linarith [ht.2]
        exact (((continuousAt_id.pow 2).div (continuousAt_const.mul (continuousAt_const.sub
          continuousAt_id)) (mul_ne_zero two_ne_zero ht1)).add continuousAt_id).add
          ((continuousAt_const.sub continuousAt_id).log ht1) |>.continuousWithinAt
      · intro t ht; rw [interior_Ico] at ht; have ht1 : (1 - t) ≠ 0 := by linarith [ht.2]
        exact (((differentiableAt_id.pow 2).div (differentiableAt_const (2 : ℝ) |>.mul
          (differentiableAt_const (1 : ℝ) |>.sub differentiableAt_id))
          (mul_ne_zero two_ne_zero ht1)).add differentiableAt_id).add
          ((differentiableAt_const (1 : ℝ) |>.sub differentiableAt_id).log ht1)
          |>.differentiableWithinAt
      · intro t ht; rw [interior_Ico] at ht; have ht1 : (1 - t) ≠ 0 := by linarith [ht.2]
        have hderiv : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * (1 - s)) + s + Real.log (1 - s))
            (((2 * t ^ (2 - 1) * (2 * (1 - t)) - t ^ 2 * (2 * (0 - 1))) / (2 * (1 - t)) ^ 2) +
              1 + (0 - 1) / (1 - t)) t :=
          (((hasDerivAt_pow 2 t).div ((hasDerivAt_const t (1 : ℝ) |>.sub
              (hasDerivAt_id t)).const_mul 2) (mul_ne_zero two_ne_zero ht1)).add
              (hasDerivAt_id t)).add
            ((hasDerivAt_const t (1 : ℝ) |>.sub (hasDerivAt_id t)).log ht1)
        rw [hderiv.deriv, show ((2 * t ^ (2 - 1) * (2 * (1 - t)) - t ^ 2 * (2 * (0 - 1))) /
            (2 * (1 - t)) ^ 2) + 1 + (0 - 1) / (1 - t) = t ^ 2 / (2 * (1 - t) ^ 2) by
          field_simp [ht1]; ring]; positivity
    have h0 := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx, hx1⟩ hx
    simp only [zero_pow two_ne_zero, zero_div, add_zero, sub_zero, Real.log_one] at h0; linarith
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0]
    have h1 := hstep u hu0 (by linarith [(abs_lt.mp hu).2])
    have h1u : 1 - u ≠ 0 := by linarith [(abs_lt.mp hu).2]
    have hdiv : u ^ 2 / (4 * (1 - u)) = (u ^ 2 / (2 * (1 - u))) / 2 := by
      field_simp [h1u]; ring
    linarith
  · set w : ℝ := -u
    have hw0 : 0 ≤ w := neg_nonneg.mpr hu0
    have hw1 : w < 1 := by linarith [(abs_lt.mp hu).1]
    have hlog : -Real.log (1 + w) + w ≤ w ^ 2 / 2 := by
      have hmono : MonotoneOn (fun t : ℝ ↦ t ^ 2 / 2 - t + Real.log (1 + t)) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · intro t ht; have ht1 : (1 + t) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
          exact (((continuousAt_id.pow 2).div_const 2).sub continuousAt_id).add
            ((continuousAt_const.add continuousAt_id).log ht1) |>.continuousWithinAt
        · intro t ht; rw [interior_Ici] at ht
          have ht1 : (1 + t) ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
          exact (((differentiableAt_id.pow 2).div_const 2).sub differentiableAt_id).add
            ((differentiableAt_const (1 : ℝ) |>.add differentiableAt_id).log ht1)
            |>.differentiableWithinAt
        · intro t ht; rw [interior_Ici] at ht
          have ht1 : (1 + t) ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
          have hderiv : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - s + Real.log (1 + s))
              ((2 * t ^ (2 - 1) / 2) - 1 + (0 + 1) / (1 + t)) t :=
            (((hasDerivAt_pow 2 t).div_const 2).sub (hasDerivAt_id t)).add
              ((hasDerivAt_const t (1 : ℝ) |>.add (hasDerivAt_id t)).log ht1)
          rw [hderiv.deriv, show (2 * t ^ (2 - 1) / 2) - 1 + (0 + 1) / (1 + t) = t ^ 2 / (1 + t) by
            field_simp [ht1]; ring]
          have : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
          positivity
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw0) hw0
      simp only [zero_pow two_ne_zero, zero_div, sub_zero, add_zero, Real.log_one] at h0; linarith
    have hdiv : w ^ 2 / 4 ≤ w ^ 2 / (4 * (1 - w)) :=
      div_le_div_of_nonneg_left (sq_nonneg w) (by linarith) (by linarith)
    rw [abs_of_nonpos hu0, show 1 - u = 1 + w by dsimp [w]; ring, show u ^ 2 = w ^ 2 by
      dsimp [w]; ring]
    linarith

private lemma lintegral_rademacher_le_gaussian_quadForm_fin {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ)
    (hS : S.IsHermitian) (hdiag : ∀ i, S i i = 0) (t : ℝ) :
    ∫⁻ x : Fin k → ℝ, ENNReal.ofReal (Real.exp (t * ∑ i, ∑ j, S i j * x i * x j))
        ∂(Measure.pi fun _ : Fin k ↦ TauCeti.Probability.rademacherMeasure) ≤
      ∫⁻ g : Fin k → ℝ, ENNReal.ofReal (Real.exp (t * ∑ i, ∑ j, S i j * g i * g j))
        ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) := by
  let μ (j : ℕ) : Measure (Fin k → ℝ) :=
    Measure.pi fun i : Fin k ↦
      if (i : ℕ) < j then gaussianReal 0 1 else TauCeti.Probability.rademacherMeasure
  have hμ0 : μ 0 = Measure.pi fun _ : Fin k ↦ TauCeti.Probability.rademacherMeasure := by simp [μ]
  have hμk : μ k = Measure.pi fun _ : Fin k ↦ gaussianReal 0 1 := by
    dsimp only [μ]; congr 1; funext i; simp [i.isLt]
  suffices hstep : ∀ j < k,
      ∫⁻ x : Fin k → ℝ, ENNReal.ofReal (Real.exp (t * ∑ i, ∑ l, S i l * x i * x l)) ∂(μ j) ≤
        ∫⁻ x : Fin k → ℝ, ENNReal.ofReal (Real.exp (t * ∑ i, ∑ l, S i l * x i * x l))
          ∂(μ (j + 1)) by
    have hind : ∀ j ≤ k,
        ∫⁻ x : Fin k → ℝ, ENNReal.ofReal (Real.exp (t * ∑ i, ∑ l, S i l * x i * x l)) ∂(μ 0) ≤
          ∫⁻ x : Fin k → ℝ, ENNReal.ofReal (Real.exp (t * ∑ i, ∑ l, S i l * x i * x l))
            ∂(μ j) := by
      intro j hj; induction j with
      | zero => exact le_rfl
      | succ j ih => exact (ih (Nat.le_of_succ_le hj)).trans (hstep j (Nat.lt_of_succ_le hj))
    simpa only [hμ0, hμk] using hind k le_rfl
  intro j hj
  let r : Fin k := ⟨j, hj⟩
  let ν₁ (i : Fin k) : Measure ℝ :=
    if (i : ℕ) < j then gaussianReal 0 1 else TauCeti.Probability.rademacherMeasure
  let ν₂ (i : Fin k) : Measure ℝ :=
    if (i : ℕ) < j + 1 then gaussianReal 0 1 else TauCeti.Probability.rademacherMeasure
  have hν_eq : (fun i : {i : Fin k // i ≠ r} ↦ ν₁ i.val) =
      fun i : {i : Fin k // i ≠ r} ↦ ν₂ i.val := by
    funext ⟨i, hi⟩; have hne : (i : ℕ) ≠ j := fun h ↦ hi (Fin.ext h); dsimp only [ν₁, ν₂]
    by_cases hlt : (i : ℕ) < j
    · have hlt' : (i : ℕ) < j + 1 := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ ((i : ℕ) < j + 1) := by omega
      simp [hlt, hlt']
  let F : (Fin k → ℝ) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (Real.exp (t * ∑ i, ∑ l, S i l * x i * x l))
  have hF_meas : Measurable F := by fun_prop
  have hrewrite (ν : Fin k → Measure ℝ) [∀ i, SigmaFinite (ν i)] :
      ∫⁻ x, F x ∂(Measure.pi ν) =
        ∫⁻ y : {i : Fin k // i ≠ r} → ℝ,
          ∫⁻ u : ℝ, F ((MeasurableEquiv.piSplitAt r (fun _ : Fin k ↦ ℝ)).symm (u, y)) ∂(ν r)
            ∂(Measure.pi fun i : {i : Fin k // i ≠ r} ↦ ν i.val) := by
    have hmp := TauCeti.measurePreserving_piSplitAt ν r
    let e := MeasurableEquiv.piSplitAt r (fun _ : Fin k ↦ ℝ)
    have h1 : ∫⁻ p, F (e.symm p) ∂((ν r).prod
        (Measure.pi fun i : {i : Fin k // i ≠ r} ↦ ν i.val)) = ∫⁻ x, F x ∂(Measure.pi ν) := by
      simpa only [e, MeasurableEquiv.symm_apply_apply] using
        (hmp.lintegral_comp (f := fun p ↦ F (e.symm p)) (hF_meas.comp e.symm.measurable)).symm
    rw [← h1]
    exact lintegral_prod_symm (fun p ↦ F (e.symm p))
      (hF_meas.comp e.symm.measurable).aemeasurable
  change ∫⁻ x, F x ∂(Measure.pi ν₁) ≤ ∫⁻ x, F x ∂(Measure.pi ν₂)
  rw [hrewrite ν₁, hrewrite ν₂, hν_eq, show ν₁ r = TauCeti.Probability.rademacherMeasure by
    simp [ν₁, r], show ν₂ r = gaussianReal 0 1 by simp [ν₂, r]]
  refine lintegral_mono fun y ↦ ?_
  let z : Fin k → ℝ := (MeasurableEquiv.piSplitAt r (fun _ : Fin k ↦ ℝ)).symm (0, y)
  let c : ℝ := ∑ i, ∑ l, S i l * z i * z l
  let a : ℝ := 2 * ∑ i, S r i * z i
  have hS_sym : ∀ i l, S i l = S l i := fun i l ↦ by
    have := congr_fun (congr_fun hS.eq l) i; simpa [Matrix.conjTranspose_apply] using this
  have hquad_lin (u : ℝ) :
      ∑ i, ∑ l, S i l * (MeasurableEquiv.piSplitAt r (fun _ : Fin k ↦ ℝ)).symm (u, y) i *
          (MeasurableEquiv.piSplitAt r (fun _ : Fin k ↦ ℝ)).symm (u, y) l = c + a * u := by
    have hpt (i : Fin k) :
        (MeasurableEquiv.piSplitAt r (fun _ : Fin k ↦ ℝ)).symm (u, y) i =
          z i + if i = r then u else 0 := by
      by_cases hi : i = r
      · subst hi; simp [z]
      · simp [z, hi]
    have hzr : z r = 0 := by simp [z]
    simp_rw [hpt]
    have hterm (i l : Fin k) :
        S i l * (z i + if i = r then u else 0) * (z l + if l = r then u else 0) =
          S i l * z i * z l + (if i = r then S r l * z l * u else 0) +
          (if l = r then S i r * z i * u else 0) +
          (if i = r ∧ l = r then S r r * u * u else 0) := by
      by_cases hi : i = r <;> by_cases hl : l = r
      · subst hi hl; simp [hzr]
      · subst hi; simp [hzr, hl]; ring
      · subst hl; simp [hzr, hi]
      · simp [hi, hl]
    simp_rw [hterm, Finset.sum_add_distrib, hdiag r, zero_mul, ite_self, Finset.sum_const_zero,
      add_zero]
    have h1 : (∑ i : Fin k, ∑ l : Fin k, if i = r then S r l * z l * u else 0) =
        (∑ l : Fin k, S r l * z l) * u := by
      rw [Finset.sum_eq_single r (fun i _ hi ↦ by simp [hi]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [Finset.sum_mul]
    have h2 : (∑ i : Fin k, ∑ l : Fin k, if l = r then S i r * z i * u else 0) =
        (∑ i : Fin k, S r i * z i) * u := by
      rw [Finset.sum_comm, Finset.sum_eq_single r (fun l _ hl ↦ by simp [hl])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, ← Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hS_sym r i]
    rw [h1, h2]; dsimp only [c, a]; ring
  have hF_eq (u : ℝ) : F ((MeasurableEquiv.piSplitAt r (fun _ : Fin k ↦ ℝ)).symm (u, y)) =
      ENNReal.ofReal (Real.exp (t * c)) * ENNReal.ofReal (Real.exp ((t * a) * u)) := by
    dsimp only [F]; rw [hquad_lin u, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hmeas_u : Measurable (fun u : ℝ ↦ ENNReal.ofReal (Real.exp ((t * a) * u))) := by fun_prop
  simp_rw [hF_eq]
  rw [lintegral_const_mul _ hmeas_u, lintegral_const_mul _ hmeas_u]
  refine mul_le_mul_right ?_ _
  have hrad_sub : HasSubgaussianMGF (id : ℝ → ℝ) 1 TauCeti.Probability.rademacherMeasure :=
    hasSubgaussianMGF_of_hasLaw_rademacherMeasure ⟨aemeasurable_id, Measure.map_id⟩
  have hrad : ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((t * a) * u))
        ∂TauCeti.Probability.rademacherMeasure ≤ ENNReal.ofReal (Real.exp ((t * a) ^ 2 / 2)) := by
    have hint : Integrable (fun u : ℝ ↦ Real.exp ((t * a) * u))
        TauCeti.Probability.rademacherMeasure := hrad_sub.integrable_exp_mul (t * a)
    rw [← ofReal_integral_exp hint]
    exact ENNReal.ofReal_le_ofReal (by simpa [mgf] using hrad_sub.mgf_le (t * a))
  have hgau : ENNReal.ofReal (Real.exp ((t * a) ^ 2 / 2)) =
      ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((t * a) * u)) ∂(gaussianReal 0 1) := by
    rw [← ofReal_integral_exp (integrable_exp_mul_gaussianReal (t * a))]; congr 1
    simpa [mgf] using (congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (t * a)).symm
  exact hrad.trans_eq hgau

private lemma hasSubGammaMGF_quadForm_sub_trace_rademacher_sharp_right_fin {k : ℕ}
    {ε : Fin k → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    HasSubGammaMGF (fun ω ↦ quadForm A ε ω - A.trace)
      (2 * Real.toNNReal (∑ i : Fin k, ∑ j : Fin k, A.offDiagPart i j ^ 2))
      (2 * ‖A.offDiagPart‖₊) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let S : Matrix (Fin k) (Fin k) ℝ := (1 / 2 : ℝ) • (A.offDiagPart + A.offDiagPartᵀ)
  have hS_herm : S.IsHermitian := by
    ext i j; simp only [S, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; ring
  have hS_diag (i : Fin k) : S i i = 0 := by simp [S]
  have hS_tr : S.trace = 0 := by simp [Matrix.trace, Matrix.diag, hS_diag]
  have hS_frob : ∑ i : Fin k, ∑ j : Fin k, S i j ^ 2 ≤
      ∑ i : Fin k, ∑ j : Fin k, A.offDiagPart i j ^ 2 := by
    calc ∑ i : Fin k, ∑ j : Fin k, S i j ^ 2
        ≤ ∑ i : Fin k, ∑ j : Fin k, (A.offDiagPart i j ^ 2 + A.offDiagPart j i ^ 2) / 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            simp only [S, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
            nlinarith [sq_nonneg (A.offDiagPart i j - A.offDiagPart j i)]
      _ = ∑ i : Fin k, ∑ j : Fin k, A.offDiagPart i j ^ 2 := by
          simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
          rw [Finset.sum_comm (f := fun i j ↦ A.offDiagPart j i ^ 2)]; ring
  have hS_norm : ‖S‖ ≤ ‖A.offDiagPart‖ := by
    have htrans : ‖A.offDiagPartᵀ‖ = ‖A.offDiagPart‖ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose A.offDiagPart
    calc ‖S‖ = (1 / 2 : ℝ) * ‖A.offDiagPart + A.offDiagPartᵀ‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (‖A.offDiagPart‖ + ‖A.offDiagPartᵀ‖) := by gcongr; exact norm_add_le _ _
      _ = ‖A.offDiagPart‖ := by rw [htrans]; ring
  have hquad_S (x : Fin k → ℝ) :
      ∑ i, ∑ j, A.offDiagPart i j * x i * x j = ∑ i, ∑ j, S i j * x i * x j := by
    have hswap : ∑ i : Fin k, ∑ j : Fin k, A.offDiagPart j i * x i * x j =
        ∑ i : Fin k, ∑ j : Fin k, A.offDiagPart i j * x i * x j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    calc ∑ i, ∑ j, A.offDiagPart i j * x i * x j
        = (1 / 2 : ℝ) * ((∑ i, ∑ j, A.offDiagPart i j * x i * x j) +
            (∑ i, ∑ j, A.offDiagPart j i * x i * x j)) := by rw [hswap]; ring
      _ = ∑ i, ∑ j, S i j * x i * x j := by
          simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [S, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
          ring
  have hae : (fun ω ↦ quadForm A ε ω - A.trace) =ᵐ[P]
      fun ω ↦ ∑ i, ∑ j, S i j * ε i ω * ε j ω :=
    (ae_quadForm_sub_trace_eq_offDiag_rademacher hε A).mono fun ω hω ↦ by
      rw [hω, quadForm_def, hquad_S]
  have hmap : P.map (fun ω i ↦ ε i ω) =
      Measure.pi fun _ : Fin k ↦ TauCeti.Probability.rademacherMeasure := by
    rw [hindep.map_fun_eq_pi_map fun i ↦ (hε i).aemeasurable]
    congr 1; funext i; exact (hε i).map_eq
  have hS_eig_sq :
      ∑ i : Fin k, hS_herm.eigenvalues i ^ 2 = ∑ i : Fin k, ∑ j : Fin k, S i j ^ 2 := by
    have htr_sq : (S * S).trace = ∑ i : Fin k, ∑ j : Fin k, S i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hji := congr_fun (congr_fun hS_herm.eq j) i
      simp only [Matrix.conjTranspose_apply, star_trivial] at hji; rw [← hji, sq]
    rw [← htr_sq]
    let U : Matrix (Fin k) (Fin k) ℝ := (hS_herm.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
    let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hS_herm.eigenvalues)
    have hS_eq : S = U * D * star U := by
      simpa [U, D, Unitary.conjStarAlgAut_apply] using hS_herm.spectral_theorem
    have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hS_herm.eigenvectorUnitary
    have hS2_eq : S * S = U * (D * D) * star U := by
      calc S * S = (U * D * star U) * (U * D * star U) := by rw [hS_eq]
        _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * star U := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hS2_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
    simp [D, Matrix.trace, Matrix.diag, sq]
  have hmain : ∀ t : ℝ, 0 ≤ t → ((2 * ‖A.offDiagPart‖₊ : ℝ≥0) : ℝ) * t < 1 →
      Integrable (fun ω ↦ Real.exp (t * ∑ i, ∑ j, S i j * ε i ω * ε j ω)) P ∧
        mgf (fun ω ↦ ∑ i, ∑ j, S i j * ε i ω * ε j ω) P t ≤
          Real.exp (((2 * Real.toNNReal (∑ i, ∑ j, A.offDiagPart i j ^ 2) : ℝ≥0) : ℝ) * t ^ 2 /
            (2 * (1 - ((2 * ‖A.offDiagPart‖₊ : ℝ≥0) : ℝ) * t))) := by
    intro t ht hct
    have hct_S : 2 * ‖S‖ * t < 1 := by
      have : 2 * ‖A.offDiagPart‖ * t < 1 := by simpa using hct
      nlinarith
    have heig_le (i : Fin k) : |hS_herm.eigenvalues i| ≤ ‖S‖ := by
      have h1 := norm_le_pi_norm hS_herm.eigenvalues i
      rwa [← hS_herm.l2_opNorm_eq_norm_eigenvalues, Real.norm_eq_abs] at h1
    have heig_lt (i : Fin k) : 2 * t * hS_herm.eigenvalues i < 1 := by
      have h1 : |2 * t * hS_herm.eigenvalues i| < 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg ht]
        nlinarith [heig_le i]
      exact (abs_lt.mp h1).2
    have hmeas_ε : AEMeasurable (fun ω i ↦ ε i ω) P :=
      AEMeasurable.of_eval fun i ↦ (hε i).aemeasurable
    have hmeas_exp : AEMeasurable (fun ω ↦ Real.exp (t * ∑ i, ∑ j, S i j * ε i ω * ε j ω)) P :=
      (show Measurable (fun x : Fin k → ℝ ↦ Real.exp (t * ∑ i, ∑ j, S i j * x i * x j)) by
        fun_prop).comp_aemeasurable hmeas_ε
    have hquad_inner (g : Fin k → ℝ) :
        ∑ i, ∑ j, S i j * g i * g j =
          inner ℝ (WithLp.toLp 2 g) (S.toEuclideanLin (WithLp.toLp 2 g)) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    set γn : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
    have hstd : stdGaussian (EuclideanSpace ℝ (Fin k)) = γn.map (WithLp.toLp 2) := by
      rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun (Fin k) ℝ)]
      congr 1; funext g; ext i; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
    have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) := by
      fun_prop
    have hint_std : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦
        Real.exp (t * inner ℝ x (S.toEuclideanLin x))) (γn.map (WithLp.toLp 2)) :=
      hstd ▸ (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff
        hS_herm t).mpr heig_lt
    have hgau_eq :
        ∫⁻ g : Fin k → ℝ, ENNReal.ofReal (Real.exp (t * ∑ i, ∑ j, S i j * g i * g j)) ∂γn =
          ENNReal.ofReal (∏ i : Fin k, (1 - 2 * t * hS_herm.eigenvalues i) ^ (-1 / 2 : ℝ)) := by
      rw [← ofReal_integral_exp (by
        simp_rw [hquad_inner]
        exact (integrable_map_measure hint_std.aestronglyMeasurable hmeas_toLp.aemeasurable).mp
          hint_std)]
      congr 1; simp_rw [hquad_inner]
      rw [← TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hS_herm heig_lt, mgf, hstd,
        integral_map hmeas_toLp.aemeasurable (by fun_prop)]
    have hprod_le :
        ∏ i : Fin k, (1 - 2 * t * hS_herm.eigenvalues i) ^ (-1 / 2 : ℝ) ≤
          Real.exp (((2 * Real.toNNReal (∑ i, ∑ j, A.offDiagPart i j ^ 2) : ℝ≥0) : ℝ) * t ^ 2 /
            (2 * (1 - ((2 * ‖A.offDiagPart‖₊ : ℝ≥0) : ℝ) * t))) := by
      have hsum_eig_zero : ∑ i : Fin k, hS_herm.eigenvalues i = 0 := by
        have h1 := hS_herm.trace_eq_sum_eigenvalues
        simp only [RCLike.ofReal_real_eq_id, id_eq] at h1; rw [← h1, hS_tr]
      calc ∏ i : Fin k, (1 - 2 * t * hS_herm.eigenvalues i) ^ (-1 / 2 : ℝ)
          = Real.exp (∑ i : Fin k,
              -(1 / 2 : ℝ) * Real.log (1 - 2 * t * hS_herm.eigenvalues i)) := by
            rw [Real.exp_sum]; refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [Real.rpow_def_of_pos (sub_pos.mpr (heig_lt i))]; congr 1; ring
        _ = Real.exp (∑ i : Fin k,
              (-(1 / 2 : ℝ) * Real.log (1 - 2 * t * hS_herm.eigenvalues i) -
                (2 * t * hS_herm.eigenvalues i) / 2)) := by
            congr 1; rw [Finset.sum_sub_distrib, show ∑ i : Fin k,
                (2 * t * hS_herm.eigenvalues i) / 2 = t * ∑ i : Fin k, hS_herm.eigenvalues i by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
              hsum_eig_zero, mul_zero, sub_zero]
        _ ≤ Real.exp (∑ i : Fin k,
              (2 * t * hS_herm.eigenvalues i) ^ 2 / (4 * (1 - 2 * ‖S‖ * t))) := by
            refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun i _ ↦ ?_)
            have habs_u : |2 * t * hS_herm.eigenvalues i| ≤ 2 * ‖S‖ * t := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg ht]
              nlinarith [heig_le i]
            exact (neg_half_log_one_sub_sub_half_le (habs_u.trans_lt hct_S)).trans
              (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith))
        _ = Real.exp ((2 * ∑ i : Fin k, ∑ j : Fin k, S i j ^ 2) * t ^ 2 /
              (2 * (1 - 2 * ‖S‖ * t))) := by
            congr 1; rw [← Finset.sum_div, ← hS_eig_sq,
              show ∑ i : Fin k, (2 * t * hS_herm.eigenvalues i) ^ 2 =
                4 * t ^ 2 * ∑ i : Fin k, hS_herm.eigenvalues i ^ 2 by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
            have hden : 1 - 2 * ‖S‖ * t ≠ 0 := by linarith
            field_simp [hden]
        _ ≤ Real.exp (((2 * Real.toNNReal (∑ i, ∑ j, A.offDiagPart i j ^ 2) : ℝ≥0) : ℝ) *
              t ^ 2 / (2 * (1 - ((2 * ‖A.offDiagPart‖₊ : ℝ≥0) : ℝ) * t))) := by
            refine Real.exp_le_exp.mpr ?_; push_cast
            rw [Real.coe_toNNReal _ (sum_sq_nonneg A.offDiagPart)]
            have hnum : (2 * ∑ i : Fin k, ∑ j : Fin k, S i j ^ 2) * t ^ 2 ≤
                (2 * ∑ i : Fin k, ∑ j : Fin k, A.offDiagPart i j ^ 2) * t ^ 2 := by gcongr
            have hden_pos : 0 < 2 * (1 - 2 * ‖A.offDiagPart‖ * t) := by
              have : 2 * ‖A.offDiagPart‖ * t < 1 := by simpa using hct
              linarith
            exact (div_le_div_of_nonneg_right hnum (by linarith)).trans
              (div_le_div_of_nonneg_left (by positivity) hden_pos (by nlinarith))
    have hmeas_F : Measurable
        (fun x : Fin k → ℝ ↦ ENNReal.ofReal (Real.exp (t * ∑ i, ∑ j, S i j * x i * x j))) := by
      fun_prop
    exact integrable_and_integral_exp_of_lintegral_le (Real.exp_pos _).le hmeas_exp (by
      calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ i, ∑ j, S i j * ε i ω * ε j ω)) ∂P
          = ∫⁻ x : Fin k → ℝ, ENNReal.ofReal (Real.exp (t * ∑ i, ∑ j, S i j * x i * x j))
              ∂(P.map (fun ω i ↦ ε i ω)) := (lintegral_map' hmeas_F.aemeasurable hmeas_ε).symm
        _ ≤ ∫⁻ g : Fin k → ℝ, ENNReal.ofReal (Real.exp (t * ∑ i, ∑ j, S i j * g i * g j)) ∂γn := by
            rw [hmap]; exact lintegral_rademacher_le_gaussian_quadForm_fin S hS_herm hS_diag t
        _ = ENNReal.ofReal (∏ i : Fin k, (1 - 2 * t * hS_herm.eigenvalues i) ^ (-1 / 2 : ℝ)) :=
            hgau_eq
        _ ≤ _ := ENNReal.ofReal_le_ofReal hprod_le)
  have hS_sg : HasSubGammaMGF (fun ω ↦ ∑ i, ∑ j, S i j * ε i ω * ε j ω)
      (2 * Real.toNNReal (∑ i : Fin k, ∑ j : Fin k, A.offDiagPart i j ^ 2))
      (2 * ‖A.offDiagPart‖₊) P :=
    hasSubGammaMGF_iff.mpr ⟨fun t ht hct ↦ (hmain t ht hct).1, fun t ht hct ↦ (hmain t ht hct).2⟩
  exact hS_sg.congr hae.symm

/-- **Sharp sub-gamma MGF bound for Rademacher quadratic forms**: coordinatewise
Rademacher-to-Gaussian comparison followed by exact Gaussian quadratic-form MGF evaluation yields
parameters `(2 * ∑∑ A.offDiagPart i j ^ 2, 2 * ‖A.offDiagPart‖₊)` for every real matrix `A`. -/
theorem hasTwoSidedSubGammaMGF_quadForm_sub_trace_rademacher_sharp {ε : n → Ω → ℝ}
    (hindep : iIndepFun ε P) (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (A : Matrix n n ℝ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ quadForm A ε ω - A.trace)
      (2 * Real.toNNReal (∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2)) (2 * ‖A.offDiagPart‖₊) P := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let B : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℝ := A.submatrix e.symm e.symm
  let ε' : Fin (Fintype.card n) → Ω → ℝ := fun i ↦ ε (e.symm i)
  have hind' : iIndepFun ε' P := hindep.precomp e.symm.injective
  have hε' (i : Fin (Fintype.card n)) : HasLaw (ε' i) TauCeti.Probability.rademacherMeasure P :=
    hε (e.symm i)
  have hquad_eq : (fun ω ↦ quadForm A ε ω - A.trace) = fun ω ↦ quadForm B ε' ω - B.trace := by
    funext ω; congr 1
    · rw [quadForm_def, quadForm_def]
      exact (Equiv.sum_comp e.symm _).symm.trans (Finset.sum_congr rfl fun i _ ↦
        (Equiv.sum_comp e.symm _).symm)
    · simp only [Matrix.trace, Matrix.diag, B, Matrix.submatrix_apply]
      exact (Equiv.sum_comp e.symm _).symm
  have hoff_B : B.offDiagPart = A.offDiagPart.submatrix e.symm e.symm := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [B, hij, e.symm.injective.ne hij]
  have hfrob : ∑ i : Fin (Fintype.card n), ∑ j : Fin (Fintype.card n), B.offDiagPart i j ^ 2 =
      ∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2 := by
    simp only [hoff_B, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e.symm (fun i ↦ ∑ j : Fin (Fintype.card n),
      A.offDiagPart i (e.symm j) ^ 2)).trans (Finset.sum_congr rfl fun i _ ↦
        Equiv.sum_comp e.symm (fun j ↦ A.offDiagPart i j ^ 2))
  have hnorm : ‖B.offDiagPart‖₊ = ‖A.offDiagPart‖₊ := by
    apply NNReal.coe_injective
    change ‖B.offDiagPart‖ = ‖A.offDiagPart‖
    let iso : EuclideanSpace ℝ (Fin (Fintype.card n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ n :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
    have hvec (x : EuclideanSpace ℝ (Fin (Fintype.card n))) :
        B.offDiagPart.toEuclideanLin x = iso.symm (A.offDiagPart.toEuclideanLin (iso x)) := by
      ext i
      have h1 : (iso.symm (A.offDiagPart.toEuclideanLin (iso x))).ofLp i =
          (A.offDiagPart.toEuclideanLin (iso x)).ofLp (e.symm i) := by
        simp [iso, LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
      have h2 (j : n) : (iso x).ofLp j = x.ofLp (e j) := by
        simp [iso, LinearIsometryEquiv.piLpCongrLeft_apply]
      rw [h1]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hoff_B, Matrix.submatrix_apply,
        h2]
      calc ∑ j : Fin (Fintype.card n), A.offDiagPart (e.symm i) (e.symm j) * x.ofLp j
          = ∑ j : Fin (Fintype.card n),
              A.offDiagPart (e.symm i) (e.symm j) * x.ofLp (e (e.symm j)) :=
            Finset.sum_congr rfl fun _ _ ↦ by simp
        _ = ∑ j : n, A.offDiagPart (e.symm i) j * x.ofLp (e j) :=
            Equiv.sum_comp e.symm (fun j ↦ A.offDiagPart (e.symm i) j * x.ofLp (e j))
    have hvec_symm (y : EuclideanSpace ℝ n) :
        A.offDiagPart.toEuclideanLin y = iso (B.offDiagPart.toEuclideanLin (iso.symm y)) := by
      have h := congr_arg iso (hvec (iso.symm y))
      simpa using h.symm
    have hnorm_B : ‖B.offDiagPart‖ = ‖B.offDiagPart.toEuclideanLin.toContinuousLinearMap‖ := rfl
    have hnorm_A : ‖A.offDiagPart‖ = ‖A.offDiagPart.toEuclideanLin.toContinuousLinearMap‖ := rfl
    rw [hnorm_B, hnorm_A]
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
        change ‖B.offDiagPart.toEuclideanLin x‖ ≤ _
        rw [hvec x, iso.symm.norm_map, ← iso.norm_map x]
        exact A.offDiagPart.toEuclideanLin.toContinuousLinearMap.le_opNorm (iso x))
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
        change ‖A.offDiagPart.toEuclideanLin y‖ ≤ _
        rw [hvec_symm y, iso.norm_map, ← iso.symm.norm_map y]
        exact B.offDiagPart.toEuclideanLin.toContinuousLinearMap.le_opNorm (iso.symm y))
  rw [hquad_eq, ← hfrob, ← hnorm, hasTwoSidedSubGammaMGF_iff]
  refine ⟨hasSubGammaMGF_quadForm_sub_trace_rademacher_sharp_right_fin hind' hε' B, ?_⟩
  have hneg := hasSubGammaMGF_quadForm_sub_trace_rademacher_sharp_right_fin hind' hε' (-B)
  have hoff : (-B).offDiagPart = -B.offDiagPart := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hsq : ∑ i, ∑ j, (-B).offDiagPart i j ^ 2 = ∑ i, ∑ j, B.offDiagPart i j ^ 2 := by
    rw [hoff]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp
  have hnn : ‖(-B).offDiagPart‖₊ = ‖B.offDiagPart‖₊ := by rw [hoff, nnNorm_neg]
  have hfun : (fun ω ↦ quadForm (-B) ε' ω - (-B).trace) =
      -(fun ω ↦ quadForm B ε' ω - B.trace) := by
    funext ω; simp only [Pi.neg_apply, quadForm_def, Matrix.neg_apply, Matrix.trace_neg,
      neg_mul, Finset.sum_neg_distrib]; ring
  rw [hsq, hnn, hfun] at hneg
  exact hneg

/-- **Sharp Rademacher Hanson–Wright inequality**: for mutually independent Rademacher variables
`ε : n → Ω → ℝ`, any matrix `A : Matrix n n ℝ`, and every `t ≥ 0`, with denominator
`4 * ∑∑ A.offDiagPart i j ^ 2 + 4 * ‖A.offDiagPart‖ * t`. -/
theorem measureReal_abs_quadForm_sub_trace_ge_le_rademacher_sharp {ε : n → Ω → ℝ}
    (hindep : iIndepFun ε P) (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadForm A ε ω - A.trace|} ≤
      2 * Real.exp (-t ^ 2 / (4 * (∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2) +
        4 * ‖A.offDiagPart‖ * t)) :=
  ((hasTwoSidedSubGammaMGF_quadForm_sub_trace_rademacher_sharp hindep hε A).measureReal_abs_ge_le
    ht).trans_eq (by
      congr 2; push_cast; rw [Real.coe_toNNReal _ (sum_sq_nonneg A.offDiagPart)]; ring)

end HansonWright

end ProbabilityTheory
