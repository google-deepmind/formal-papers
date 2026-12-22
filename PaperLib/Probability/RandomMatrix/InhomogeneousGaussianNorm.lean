module

public import PaperLib.Probability.RandomMatrix.InhomogeneousGaussianConcentration

import PaperLib.Probability.Concentration.SubWeibullBernstein
import PaperLib.Probability.RandomMatrix.EvenWalkComparison
import PaperLib.Probability.RandomMatrix.GoeMoments
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# The Bandeira--van Handel Expected Spectral Norm Bound for Inhomogeneous Gaussian Matrices

This module proves the sharp nonasymptotic expected spectral norm bound of A. S. Bandeira and
R. van Handel (*Ann. Probab.* **44**(4) (2016), 2479--2506, Theorem 1.1) for inhomogeneous
symmetric Gaussian random matrices $X_{i,j} = b_{i,j} g_{\{i,j\}}$ under standard Lean axioms,
derives explicit specialization and upper-tail deviation inequalities on both the canonical product
space `Sym2 ι → ℝ` and arbitrary probability spaces `(Ω, P)` (including zero-diagonal ensembles
with independent strict-upper-triangular Gaussian entries), and proves hypothesis sharpness of
matrix symmetry `B.IsSymm`.

## Main results

* `ProbabilityTheory.bandeira_vanHandel_opNorm_le`: Theorem 1.1 of Bandeira and van Handel (2016),
  bounding `𝔼[‖symmGaussianMatrix B‖]` for symmetric `B` and `0 < ε ≤ 1 / 2`.
* `ProbabilityTheory.bandeira_vanHandel_opNorm_le_half`: explicit specialization at `ε = 1 / 2`.
* `ProbabilityTheory.bandeira_vanHandel_opNorm_tail_le`,
  `ProbabilityTheory.bandeira_vanHandel_opNorm_tail_le_of_le`,
  `ProbabilityTheory.bandeira_vanHandel_opNorm_tail_le_half`: sub-Gaussian upper tail bounds above
  the Bandeira--van Handel threshold on `symmGaussianMeasure`.
* `ProbabilityTheory.bandeira_vanHandel_integral_opNorm_le_of_hasLaw`,
  `ProbabilityTheory.bandeira_vanHandel_opNorm_tail_of_hasLaw`,
  `ProbabilityTheory.bandeira_vanHandel_opNorm_tail_of_strictUpper`: expectation and tail transfers
  to arbitrary probability spaces `(Ω, P)`.
* `ProbabilityTheory.counterexample_bandeira_vanHandel_without_isSymm`: hypothesis-sharpness
  theorem refuting the Bandeira--van Handel inequality when `B.IsSymm` is omitted.

## References

* A. S. Bandeira and R. van Handel, *Sharp nonasymptotic bounds on the norm of random matrices
  with independent entries*, *Ann. Probab.* **44**(4) (2016), 2479--2506, Theorem 1.1 and
  Corollary 3.9.
* Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, arXiv:2604.25535 (2026) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Nat NNReal Sym2

namespace ProbabilityTheory

/-! ### 1. Bandeira--van Handel Expected Spectral Norm Bound -/

section BandeiraVanHandelProof

private lemma integral_opNorm_symmetrizedGaussianMatrix_pow_le_sharp (M p : ℕ) (hp : 1 ≤ p) :
    ∫ W, ‖symmetrizedGaussianMatrix W‖ ^ (2 * p) ∂(stdGaussianMatrix M M) ≤
      (2 * Real.sqrt M + 2 * Real.sqrt 2 * Real.sqrt p) ^ (2 * p) := by
  set μ := stdGaussianMatrix M M
  let Z : Matrix (Fin M) (Fin M) ℝ → ℝ :=
    fun W ↦ max (‖symmetrizedGaussianMatrix W‖ - 2 * Real.sqrt M) 0
  have hZ_nn (W : Matrix (Fin M) (Fin M) ℝ) : 0 ≤ Z W := le_max_right _ _
  have hZ_cont : Continuous Z :=
    ((continuous_norm.comp continuous_symmetrizedGaussianMatrix).sub continuous_const).max
      continuous_const
  have hZ_subW : HasSubWeibullTail Z μ 2 2 2 := by
    rw [hasSubWeibullTail_iff_measureReal]
    refine ⟨zero_lt_two, zero_lt_two, zero_lt_two, fun t ht ↦ ?_⟩
    have hexp_eq : -(t / 2) ^ (2 : ℝ) = -t ^ 2 / 4 := by
      rw [Real.rpow_two, div_pow]; ring
    rw [hexp_eq]
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
      exact (measureReal_le_one (μ := μ)).trans one_le_two
    · have hset : {W : Matrix (Fin M) (Fin M) ℝ | t ≤ |Z W|} =
          {W | 2 * Real.sqrt M + t ≤ ‖symmetrizedGaussianMatrix W‖} := by
        ext W
        simp only [Set.mem_ofPred_eq, abs_of_nonneg (hZ_nn W), Z, le_max_iff]
        constructor
        · rintro (h | h) <;> linarith
        · intro h; exact Or.inl (by linarith)
      rw [hset]
      exact measureReal_opNorm_symmetrizedGaussianMatrix_ge_le M ht_pos.le
  have h2p_pos : (0 : ℝ) < ((2 * p : ℕ) : ℝ) := by positivity
  have hZ_int_pow : Integrable (fun W ↦ (Z W) ^ (2 * p)) μ := by
    simpa only [abs_of_nonneg (hZ_nn _)] using
      hZ_subW.integrable_abs_pow hZ_cont.measurable.aemeasurable (2 * p)
  have hZ_mom : ∫ W, (Z W) ^ (2 * p) ∂μ ≤ (2 * Real.sqrt 2 * Real.sqrt p) ^ (2 * p) := by
    have hraw := hZ_subW.integral_abs_rpow_le hZ_cont.measurable.aemeasurable h2p_pos
    have hlhs : (fun W ↦ |Z W| ^ ((2 * p : ℕ) : ℝ)) = fun W ↦ (Z W) ^ (2 * p) :=
      funext fun W ↦ by rw [Real.rpow_natCast, abs_of_nonneg (hZ_nn W)]
    rw [hlhs, Real.rpow_natCast, show ((2 * p : ℕ) : ℝ) / 2 = (p : ℝ) by push_cast; ring,
      Real.Gamma_nat_eq_factorial] at hraw
    have hfac : (p ! : ℝ) ≤ (p : ℝ) ^ p := by exact_mod_cast Nat.factorial_le_pow p
    have h2_le : (2 : ℝ) * (2 : ℝ) ^ (2 * p) ≤ (8 : ℝ) ^ p := by
      have h2le2 : (2 : ℝ) ≤ (2 : ℝ) ^ p :=
        (by norm_num : (2 : ℝ) ≤ 2 ^ 1).trans (pow_le_pow_right₀ one_le_two hp)
      rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
        show (8 : ℝ) ^ p = (2 : ℝ) ^ p * (4 : ℝ) ^ p by rw [← mul_pow]; norm_num]
      exact mul_le_mul_of_nonneg_right h2le2 (by positivity)
    have hrhs : (2 * Real.sqrt 2 * Real.sqrt p) ^ (2 * p) = (8 : ℝ) ^ p * (p : ℝ) ^ p := by
      rw [mul_pow, mul_pow, pow_mul, pow_mul, pow_mul,
        show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt zero_le_two,
        Real.sq_sqrt (Nat.cast_nonneg p), ← mul_pow, show (4 : ℝ) * 2 = 8 by norm_num]
    exact hraw.trans ((mul_le_mul h2_le hfac (Nat.cast_nonneg _) (by positivity)).trans_eq
      hrhs.symm)
  let q : ℝ≥0∞ := (2 * p : ℕ)
  have hq0 : q ≠ 0 := by simp [q]; omega
  have hq_top : q ≠ ∞ := ENNReal.natCast_ne_top _
  have hq1 : 1 ≤ q := by dsimp only [q]; exact_mod_cast (show 1 ≤ 2 * p by omega)
  have hq_toReal : q.toReal = ((2 * p : ℕ) : ℝ) := ENNReal.toReal_natCast (2 * p)
  have hZ_memLp : MemLp Z q μ := by
    rw [← integrable_norm_rpow_iff hZ_cont.aestronglyMeasurable hq0 hq_top, hq_toReal]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hZ_nn _), Real.rpow_natCast] using hZ_int_pow
  let f : Matrix (Fin M) (Fin M) ℝ → ℝ := fun W ↦ ‖symmetrizedGaussianMatrix W‖
  let g : Matrix (Fin M) (Fin M) ℝ → ℝ := fun _ ↦ 2 * Real.sqrt M
  have hf_cont : Continuous f := continuous_norm.comp continuous_symmetrizedGaussianMatrix
  have hf_le (W : Matrix (Fin M) (Fin M) ℝ) : f W ≤ g W + Z W := by
    simp only [f, g, Z]; linarith [le_max_left (‖symmetrizedGaussianMatrix W‖ - 2 * Real.sqrt M) 0]
  have hlp_f_le : lpNorm f q μ ≤ lpNorm (g + Z) q μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    have hadd_memLp : MemLp (g + Z) q μ := (memLp_const (2 * Real.sqrt M)).add hZ_memLp
    refine ENNReal.toReal_mono hadd_memLp.eLpNorm_ne_top
      (eLpNorm_mono_real hf_cont.aestronglyMeasurable fun W ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hf_le W
  have hlp_add : lpNorm (g + Z) q μ ≤ lpNorm g q μ + lpNorm Z q μ :=
    lpNorm_add_le (memLp_const (2 * Real.sqrt M)) hq1
  have hlp_g : lpNorm g q μ = 2 * Real.sqrt M := by
    simp [g, lpNorm_const' hq0 hq_top, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt M)]
  have hlp_Z : lpNorm Z q μ ≤ 2 * Real.sqrt 2 * Real.sqrt p := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hq0 hq_top hZ_cont.aestronglyMeasurable, hq_toReal]
    have heq : (∫ W, ‖Z W‖ ^ ((2 * p : ℕ) : ℝ) ∂μ) = ∫ W, (Z W) ^ (2 * p) ∂μ :=
      integral_congr_ae (ae_of_all _ fun W ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn W), Real.rpow_natCast])
    rw [heq]
    calc (∫ W, (Z W) ^ (2 * p) ∂μ) ^ (((2 * p : ℕ) : ℝ))⁻¹
        ≤ ((2 * Real.sqrt 2 * Real.sqrt p) ^ (2 * p)) ^ (((2 * p : ℕ) : ℝ))⁻¹ :=
          Real.rpow_le_rpow (integral_nonneg fun W ↦ pow_nonneg (hZ_nn W) _) hZ_mom (by positivity)
      _ = 2 * Real.sqrt 2 * Real.sqrt p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_inv_cancel₀ h2p_pos.ne', Real.rpow_one]
  have hlp_f : lpNorm f q μ ≤ 2 * Real.sqrt M + 2 * Real.sqrt 2 * Real.sqrt p := by linarith
  have hlp_f_eq : (lpNorm f q μ) ^ (2 * p) = ∫ W, ‖symmetrizedGaussianMatrix W‖ ^ (2 * p) ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hq0 hq_top hf_cont.aestronglyMeasurable, hq_toReal]
    have heq :
        (∫ W, ‖f W‖ ^ ((2 * p : ℕ) : ℝ) ∂μ) = ∫ W, ‖symmetrizedGaussianMatrix W‖ ^ (2 * p) ∂μ :=
      integral_congr_ae (ae_of_all _ fun W ↦ by
        dsimp only [f]
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.rpow_natCast])
    rw [heq, ← Real.rpow_natCast,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _),
      inv_mul_cancel₀ h2p_pos.ne', Real.rpow_one]
  rw [← hlp_f_eq]
  exact pow_le_pow_left₀ lpNorm_nonneg hlp_f (2 * p)

private lemma integrable_opNorm_symmGaussianMatrix_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (r : ℕ) :
    Integrable (fun g ↦ ‖symmGaussianMatrix B g‖ ^ r) (symmGaussianMeasure ι) := by
  let μ := symmGaussianMeasure ι
  let m : ℝ := ∫ g', ‖symmGaussianMatrix B g'‖ ∂μ
  let f : (Sym2 ι → ℝ) → ℝ := fun g ↦ ‖symmGaussianMatrix B g‖
  have hf_meas : AEStronglyMeasurable f μ :=
    (continuous_norm.comp (continuous_symmGaussianMatrix B)).aestronglyMeasurable
  let Kσ : ℝ≥0 := 2 * ⟨inhomogeneousMaxEntry B, inhomogeneousMaxEntry_nonneg B⟩ ^ 2
  have hsub : HasSubgaussianMGF (fun g ↦ f g - m) Kσ μ :=
    hasSubgaussianMGF_opNorm_symmGaussianMatrix_sub_integral B
  have hmem_sub : MemLp (fun g ↦ f g - m) (r : ℝ≥0∞) μ :=
    hsub.hasTwoSidedSubGammaMGF.memLp (r : ℝ≥0)
  have hmem_f : MemLp f (r : ℝ≥0∞) μ := by
    have heq : f = (fun g ↦ f g - m) + fun _ ↦ m := by
      ext g; simp
    rw [heq]
    exact hmem_sub.add (memLp_const m)
  simpa only [f, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hmem_f.integrable_norm_pow'

private lemma iIndepFun_symmetrizedGaussianMatrix_sym2Lift_fin (M : ℕ) :
    iIndepFun
      (fun (e : Sym2 (Fin M)) W ↦ (isSymm_symmetrizedGaussianMatrix W).sym2Lift e)
      (stdGaussianMatrix M M) :=
  (iIndepFun_symmetrizedGaussianMatrix_sym2 M).congr fun _ ↦ ae_of_all _ fun _ ↦ by
    simp [Matrix.IsSymm.sym2Lift_def]

private lemma integrable_symmetrizedGaussianMatrix_sym2Lift_pow (M : ℕ) (e : Sym2 (Fin M))
    (k : ℕ) :
    Integrable (fun W : Matrix (Fin M) (Fin M) ℝ ↦
      ((isSymm_symmetrizedGaussianMatrix W).sym2Lift e) ^ k)
      (stdGaussianMatrix M M) := by
  refine Sym2.ind (fun a b ↦ ?_) e
  have heq : (fun W : Matrix (Fin M) (Fin M) ℝ ↦
      ((isSymm_symmetrizedGaussianMatrix W).sym2Lift s(a, b)) ^ k) =
      (fun x : ℝ ↦ x ^ k) ∘ (fun W ↦ symmetrizedGaussianMatrix W a b) :=
    funext fun W ↦ by rw [(isSymm_symmetrizedGaussianMatrix W).sym2Lift_mk a b]; rfl
  rw [heq]
  have hm : Measurable (fun W : Matrix (Fin M) (Fin M) ℝ ↦ symmetrizedGaussianMatrix W a b) :=
    Matrix.measurable_apply.comp measurable_symmetrizedGaussianMatrix
  rw [← integrable_map_measure (continuous_pow k).aestronglyMeasurable hm.aemeasurable,
    map_symmetrizedGaussianMatrix_apply M a b]
  have hmem : MemLp (id : ℝ → ℝ) k (gaussianReal 0 (if a = b then 2 else 1)) :=
    memLp_id_gaussianReal (k : ℝ≥0)
  exact (hmem.integrable_norm_pow').mono'
    (continuous_pow k).aestronglyMeasurable (ae_of_all _ fun x ↦ by simp [norm_pow])

private lemma integrable_symmGaussianMatrix_sym2Lift_pow {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (e : Sym2 (Fin n)) (k : ℕ) :
    Integrable (fun g : Sym2 (Fin n) → ℝ ↦
      ((isSymm_symmGaussianMatrix hB g).sym2Lift e) ^ k)
      (symmGaussianMeasure (Fin n)) := by
  refine Sym2.ind (fun a b ↦ ?_) e
  have heq : (fun g : Sym2 (Fin n) → ℝ ↦
      ((isSymm_symmGaussianMatrix hB g).sym2Lift s(a, b)) ^ k) =
      fun g ↦ (symmGaussianMatrix B g a b) ^ k :=
    funext fun g ↦ by rw [(isSymm_symmGaussianMatrix hB g).sym2Lift_mk a b]
  rw [heq]
  have hm : Measurable (fun g : Sym2 (Fin n) → ℝ ↦ (symmGaussianMatrix B g a b) ^ k) :=
    (continuous_pow k).measurable.comp
      (Matrix.measurable_apply.comp (continuous_symmGaussianMatrix B).measurable)
  refine (integrable_opNorm_symmGaussianMatrix_pow B k).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have hle : |symmGaussianMatrix B g a b| ≤ ‖symmGaussianMatrix B g‖ := by
    simpa only [Real.norm_eq_abs] using
      Matrix.norm_apply_le_l2_opNorm (symmGaussianMatrix B g) a b
  exact pow_le_pow_left₀ (abs_nonneg _) hle k

private lemma integral_symmGaussianMatrix_sym2Lift_pow_odd {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (e : Sym2 (Fin n)) (k : ℕ) :
    ∫ g : Sym2 (Fin n) → ℝ, ((isSymm_symmGaussianMatrix hB g).sym2Lift e) ^ (2 * k + 1)
      ∂symmGaussianMeasure (Fin n) = 0 := by
  refine Sym2.ind (fun a b ↦ ?_) e
  have heq : (fun g : Sym2 (Fin n) → ℝ ↦
      ((isSymm_symmGaussianMatrix hB g).sym2Lift s(a, b)) ^ (2 * k + 1)) =
      (fun x : ℝ ↦ x ^ (2 * k + 1)) ∘ (fun g ↦ symmGaussianMatrix B g a b) :=
    funext fun g ↦ by rw [(isSymm_symmGaussianMatrix hB g).sym2Lift_mk a b]; rfl
  rw [heq]
  have hlaw := hasLaw_symmGaussianMatrix_apply B a b
  have hint := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ (2 * k + 1))
    (continuous_pow (2 * k + 1)).aestronglyMeasurable
  rw [hint]
  have hcm := centralMoment_id_two_mul_add_one_gaussianReal 0 ⟨(B a b) ^ 2, sq_nonneg _⟩ k
  have hmean : ∫ y : ℝ, y ∂gaussianReal 0 ⟨(B a b) ^ 2, sq_nonneg _⟩ = 0 :=
    integral_id_gaussianReal
  have hcm_eq : centralMoment id (2 * k + 1) (gaussianReal 0 ⟨(B a b) ^ 2, sq_nonneg _⟩) =
      ∫ x : ℝ, x ^ (2 * k + 1) ∂gaussianReal 0 ⟨(B a b) ^ 2, sq_nonneg _⟩ := by
    change ∫ x : ℝ, (id x - ∫ y : ℝ, id y ∂gaussianReal 0 ⟨(B a b) ^ 2, sq_nonneg _⟩) ^
        (2 * k + 1) ∂gaussianReal 0 ⟨(B a b) ^ 2, sq_nonneg _⟩ =
      ∫ x : ℝ, x ^ (2 * k + 1) ∂gaussianReal 0 ⟨(B a b) ^ 2, sq_nonneg _⟩
    simp_rw [id_eq, hmean, sub_zero]
  exact hcm_eq ▸ hcm

private lemma integral_symmGaussianMatrix_sym2Lift_pow_two_mul {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (e : Sym2 (Fin n)) (k : ℕ) :
    ∫ g : Sym2 (Fin n) → ℝ, ((isSymm_symmGaussianMatrix hB g).sym2Lift e) ^ (2 * k)
      ∂symmGaussianMeasure (Fin n) =
      (Sym2.lift ⟨fun i j ↦ (B i j) ^ 2, fun i j ↦ by
        dsimp only; rw [hB.apply j i]⟩ e) ^ k * ((2 * k - 1).doubleFactorial : ℝ) := by
  refine Sym2.ind (fun a b ↦ ?_) e
  have heq : (fun g : Sym2 (Fin n) → ℝ ↦
      ((isSymm_symmGaussianMatrix hB g).sym2Lift s(a, b)) ^ (2 * k)) =
      (fun x : ℝ ↦ x ^ (2 * k)) ∘ (fun g ↦ symmGaussianMatrix B g a b) :=
    funext fun g ↦ by rw [(isSymm_symmGaussianMatrix hB g).sym2Lift_mk a b]; rfl
  rw [heq, Sym2.lift_mk]
  have hlaw := hasLaw_symmGaussianMatrix_apply B a b
  have hint := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ (2 * k))
    (continuous_pow (2 * k)).aestronglyMeasurable
  rw [hint]
  have hval := integral_sub_pow_two_mul_gaussianReal 0 ⟨(B a b) ^ 2, sq_nonneg _⟩ k
  simp only [sub_zero] at hval
  exact hval

private lemma integral_symmetrizedGaussianMatrix_trace_pow_two_mul_le_sharp (M p : ℕ)
    (hp : 1 ≤ p) :
    ∫ W, ((symmetrizedGaussianMatrix W) ^ (2 * p)).trace ∂(stdGaussianMatrix M M) ≤
      (M : ℝ) * (2 * Real.sqrt M + 2 * Real.sqrt 2 * Real.sqrt p) ^ (2 * p) := by
  have htr_int : Integrable (fun W : Matrix (Fin M) (Fin M) ℝ ↦
      ((symmetrizedGaussianMatrix W) ^ (2 * p)).trace) (stdGaussianMatrix M M) := by
    have hr : 1 ≤ 2 * p := by omega
    simp_rw [Matrix.trace_pow_eq_sum_walks_prod_edgeMult hr (isSymm_symmetrizedGaussianMatrix _)]
    refine integrable_finsetSum Finset.univ fun u _ ↦ ?_
    have hind' : iIndepFun
        (fun (e : Sym2 (Fin M)) W ↦
          ((isSymm_symmetrizedGaussianMatrix W).sym2Lift e) ^ Matrix.walkEdgeMult u e)
        (stdGaussianMatrix M M) :=
      (iIndepFun_symmetrizedGaussianMatrix_sym2Lift_fin M).comp
        (fun e x ↦ x ^ Matrix.walkEdgeMult u e) fun _ ↦ (continuous_pow _).measurable
    have hmeas' (e : Sym2 (Fin M)) :
        AEMeasurable (fun W : Matrix (Fin M) (Fin M) ℝ ↦
          ((isSymm_symmetrizedGaussianMatrix W).sym2Lift e) ^ Matrix.walkEdgeMult u e)
          (stdGaussianMatrix M M) := by
      refine Sym2.ind (fun a b ↦ ?_) e
      have heq : (fun W : Matrix (Fin M) (Fin M) ℝ ↦
          ((isSymm_symmetrizedGaussianMatrix W).sym2Lift s(a, b)) ^
            Matrix.walkEdgeMult u s(a, b)) =
          fun W ↦ (symmetrizedGaussianMatrix W a b) ^ Matrix.walkEdgeMult u s(a, b) :=
        funext fun W ↦ by rw [(isSymm_symmetrizedGaussianMatrix W).sym2Lift_mk a b]
      rw [heq]
      exact ((continuous_pow _).measurable.comp
        (Matrix.measurable_apply.comp measurable_symmetrizedGaussianMatrix)).aemeasurable
    let S := Matrix.walkEdgeFinset u
    suffices Integrable (∏ e ∈ S, fun W : Matrix (Fin M) (Fin M) ℝ ↦
        ((isSymm_symmetrizedGaussianMatrix W).sym2Lift e) ^ Matrix.walkEdgeMult u e)
        (stdGaussianMatrix M M) by
      simpa only [Finset.prod_fn] using this
    induction S using Finset.cons_induction with
    | empty => simpa only [Finset.prod_empty, Pi.one_def] using integrable_const (1 : ℝ)
    | cons e s he ih =>
      rw [Finset.prod_cons]
      exact (hind'.indepFun_finsetProd_of_notMem₀ hmeas' he).symm.integrable_mul
        (integrable_symmetrizedGaussianMatrix_sym2Lift_pow M e (Matrix.walkEdgeMult u e)) ih
  have hnorm_int : Integrable (fun W : Matrix (Fin M) (Fin M) ℝ ↦
      ‖symmetrizedGaussianMatrix W‖ ^ (2 * p)) (stdGaussianMatrix M M) :=
    htr_int.mono'
      (((continuous_pow (2 * p)).comp (continuous_norm.comp
        continuous_symmetrizedGaussianMatrix)).aestronglyMeasurable)
      (ae_of_all _ fun W ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact Matrix.opNorm_pow_two_mul_le_trace (isSymm_symmetrizedGaussianMatrix W) hp)
  calc ∫ W, ((symmetrizedGaussianMatrix W) ^ (2 * p)).trace ∂(stdGaussianMatrix M M)
      ≤ ∫ W, (M : ℝ) * ‖symmetrizedGaussianMatrix W‖ ^ (2 * p) ∂(stdGaussianMatrix M M) :=
        integral_mono htr_int (hnorm_int.const_mul (M : ℝ)) fun W ↦
          Matrix.trace_pow_two_mul_le_card_mul_opNorm_pow (isSymm_symmetrizedGaussianMatrix W) p
    _ = (M : ℝ) * ∫ W, ‖symmetrizedGaussianMatrix W‖ ^ (2 * p) ∂(stdGaussianMatrix M M) :=
        integral_const_mul _ _
    _ ≤ (M : ℝ) * (2 * Real.sqrt M + 2 * Real.sqrt 2 * Real.sqrt p) ^ (2 * p) :=
        mul_le_mul_of_nonneg_left
          (integral_opNorm_symmetrizedGaussianMatrix_pow_le_sharp M p hp) (Nat.cast_nonneg M)

private lemma integral_opNorm_symmGaussianMatrix_fin_le {n : ℕ} (hn : 2 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure (Fin n) ≤
      (1 + ε) * (2 * inhomogeneousRowStd B +
        (6 / Real.sqrt (Real.log (1 + ε))) * inhomogeneousMaxEntry B *
          Real.sqrt (Real.log (n : ℝ))) := by
  set σ : ℝ := inhomogeneousRowStd B
  set K : ℝ := inhomogeneousMaxEntry B
  by_cases hK0 : K = 0
  · have hB0 : B = 0 := inhomogeneousMaxEntry_eq_zero_iff.mp hK0
    rw [hB0]
    simp only [symmGaussianMatrix_zero_left, norm_zero, integral_zero]
    have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    have hlog_n_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hσ_nn : 0 ≤ σ := inhomogeneousRowStd_nonneg B
    have hK_nn : 0 ≤ K := inhomogeneousMaxEntry_nonneg B
    positivity
  have hK_pos : 0 < K := lt_of_le_of_ne (inhomogeneousMaxEntry_nonneg B) (Ne.symm hK0)
  have hσ_ge_K : K ≤ σ := inhomogeneousMaxEntry_le_inhomogeneousRowStd B
  have hσ_pos : 0 < σ := hK_pos.trans_le hσ_ge_K
  have h1ε_gt_one : 1 < 1 + ε := by linarith
  have h1ε_le_two : 1 + ε ≤ 2 := by linarith
  have hlog_ε_pos : 0 < Real.log (1 + ε) := Real.log_pos h1ε_gt_one
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_n_ge : Real.log (1 + ε) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith) (h1ε_le_two.trans hn_ge2)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := hlog_ε_pos.trans_le hlog_n_ge
  let pArg : ℝ := Real.log (n : ℝ) / (2 * Real.log (1 + ε))
  have hpArg_ge : (1 / 2 : ℝ) ≤ pArg := by
    dsimp only [pArg]
    rw [le_div_iff₀ (by positivity)]
    linarith
  let p : ℕ := ⌈pArg⌉₊
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hp_real_pos : (0 : ℝ) < (2 * p : ℕ) := by positivity
  have hp_le_two_pArg : (p : ℝ) ≤ 2 * pArg := by
    by_cases hp1 : pArg ≤ 1
    · have hceil_le : p ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hp1)
      have hp_le1 : (p : ℝ) ≤ 1 := by exact_mod_cast hceil_le
      linarith [hpArg_ge]
    · push Not at hp1
      have hlt : (p : ℝ) < pArg + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ pArg)
      linarith [hp1]
  have hp_le_log : (p : ℝ) ≤ Real.log (n : ℝ) / Real.log (1 + ε) := by
    have hEq : 2 * pArg = Real.log (n : ℝ) / Real.log (1 + ε) := by
      dsimp only [pArg]; ring
    linarith
  have hsqrt_p : Real.sqrt (p : ℝ) ≤
      Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (Real.log (1 + ε)) := by
    rw [← Real.sqrt_div hlog_n_pos.le]
    exact Real.sqrt_le_sqrt hp_le_log
  have hn_rpow : (n : ℝ) ^ (1 / ((2 * p : ℕ) : ℝ)) ≤ 1 + ε := by
    have hexp_le : Real.log (n : ℝ) * (1 / ((2 * p : ℕ) : ℝ)) ≤ Real.log (1 + ε) := by
      have hp_ge : pArg ≤ (p : ℝ) := Nat.le_ceil pArg
      have hmul : Real.log (n : ℝ) ≤ (2 * (p : ℝ)) * Real.log (1 + ε) := by
        dsimp only [pArg] at hp_ge
        rw [div_le_iff₀ (by positivity)] at hp_ge
        linarith
      rw [mul_one_div, div_le_iff₀ hp_real_pos, show ((2 * p : ℕ) : ℝ) = 2 * (p : ℝ) by
        push_cast; ring]
      nlinarith
    calc (n : ℝ) ^ (1 / ((2 * p : ℕ) : ℝ))
        = Real.exp (Real.log (n : ℝ) * (1 / ((2 * p : ℕ) : ℝ))) := Real.rpow_def_of_pos hn_pos _
      _ ≤ Real.exp (Real.log (1 + ε)) := Real.exp_le_exp.mpr hexp_le
      _ = 1 + ε := Real.exp_log (by linarith)
  have hσK_ge_one : 1 ≤ σ ^ 2 / K ^ 2 := by
    rw [one_le_div (pow_pos hK_pos 2)]
    exact pow_le_pow_left₀ hK_pos.le hσ_ge_K 2
  let M : ℕ := ⌈σ ^ 2 / K ^ 2⌉₊ + p
  have hpM : p + 1 ≤ M := by
    have hceil_pos : 1 ≤ ⌈σ ^ 2 / K ^ 2⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_lower : σ ^ 2 / K ^ 2 ≤ (M : ℝ) - (p : ℝ) := by
    have hMcast : (M : ℝ) = (⌈σ ^ 2 / K ^ 2⌉₊ : ℝ) + (p : ℝ) := by simp only [M]; push_cast; rfl
    linarith [Nat.le_ceil (σ ^ 2 / K ^ 2)]
  have hM_upper : (M : ℝ) ≤ (σ / K) ^ 2 + 2 * (p : ℝ) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hceil_lt := Nat.ceil_lt_add_one (div_nonneg (sq_nonneg σ) (sq_nonneg K))
    have hMcast : (M : ℝ) = (⌈σ ^ 2 / K ^ 2⌉₊ : ℝ) + (p : ℝ) := by simp only [M]; push_cast; rfl
    rw [div_pow]
    linarith
  have hsqrt_M : Real.sqrt (M : ℝ) ≤ σ / K + Real.sqrt 2 * Real.sqrt (p : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq : (σ / K + Real.sqrt 2 * Real.sqrt (p : ℝ)) ^ 2 =
        (σ / K) ^ 2 + 2 * (σ / K) * (Real.sqrt 2 * Real.sqrt (p : ℝ)) + 2 * (p : ℝ) := by
      rw [add_sq, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg p)]
    have hcross : 0 ≤ 2 * (σ / K) * (Real.sqrt 2 * Real.sqrt (p : ℝ)) := by positivity
    linarith
  have hr : 1 ≤ 2 * p := by omega
  have hX_symm (g : Sym2 (Fin n) → ℝ) : (symmGaussianMatrix B g).IsSymm :=
    isSymm_symmGaussianMatrix hB g
  have hX_ind : iIndepFun (fun (e : Sym2 (Fin n)) g ↦ (hX_symm g).sym2Lift e)
      (symmGaussianMeasure (Fin n)) := by
    have hind0 := iIndepFun_eval_symmGaussianMeasure (Fin n)
    refine (hind0.comp (fun e x ↦
        Sym2.lift ⟨fun i j ↦ B i j, fun i j ↦ hB.apply j i⟩ e * x) fun _ ↦ by
        fun_prop).congr fun e ↦ ae_of_all _ fun g ↦ ?_
    refine Sym2.ind (fun i j ↦ ?_) e
    simp [(hX_symm g).sym2Lift_mk i j]
  have hX_meas (e : Sym2 (Fin n)) :
      AEMeasurable (fun g : Sym2 (Fin n) → ℝ ↦ (hX_symm g).sym2Lift e)
        (symmGaussianMeasure (Fin n)) := by
    refine Sym2.ind (fun a b ↦ ?_) e
    have heq : (fun g : Sym2 (Fin n) → ℝ ↦ (hX_symm g).sym2Lift s(a, b)) =
        fun g ↦ symmGaussianMatrix B g a b :=
      funext fun g ↦ by rw [(hX_symm g).sym2Lift_mk a b]
    rw [heq]
    exact (Matrix.measurable_apply.comp (continuous_symmGaussianMatrix B).measurable).aemeasurable
  have hX_walk := integral_trace_pow_eq_sum_walks hr hX_symm hX_ind hX_meas
    (fun e k _ ↦ integrable_symmGaussianMatrix_sym2Lift_pow hB e k)
  have hG_meas (e : Sym2 (Fin M)) :
      AEMeasurable (fun W : Matrix (Fin M) (Fin M) ℝ ↦
        (isSymm_symmetrizedGaussianMatrix W).sym2Lift e) (stdGaussianMatrix M M) := by
    refine Sym2.ind (fun a b ↦ ?_) e
    have heq : (fun W : Matrix (Fin M) (Fin M) ℝ ↦
        (isSymm_symmetrizedGaussianMatrix W).sym2Lift s(a, b)) =
        fun W ↦ symmetrizedGaussianMatrix W a b :=
      funext fun W ↦ (isSymm_symmetrizedGaussianMatrix W).sym2Lift_mk a b
    rw [heq]
    exact (Matrix.measurable_apply.comp measurable_symmetrizedGaussianMatrix).aemeasurable
  have hG_walk := integral_trace_pow_eq_sum_walks hr isSymm_symmetrizedGaussianMatrix
    (iIndepFun_symmetrizedGaussianMatrix_sym2Lift_fin M) hG_meas
    (fun e k _ ↦ integrable_symmetrizedGaussianMatrix_sym2Lift_pow M e k)
  let v : Fin n → Fin n → ℝ := fun i j ↦ (B i j) ^ 2
  have hv_nn (i j : Fin n) : 0 ≤ v i j := sq_nonneg _
  have hv_symm (i j : Fin n) : v i j = v j i := by simp only [v, hB.apply j i]
  have hrow (i : Fin n) : ∑ j : Fin n, v i j ≤ σ ^ 2 := sum_sq_le_inhomogeneousRowStd_sq B i
  have hv_le (i j : Fin n) : v i j ≤ K ^ 2 := by
    simpa only [v, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_inhomogeneousMaxEntry B i j) 2
  let c : ℕ → ℝ := fun k ↦ ((2 * k - 1).doubleFactorial : ℝ)
  have hc_nn (k : ℕ) : 0 ≤ c k := Nat.cast_nonneg _
  let mKernel : Sym2 (Fin n) → ℕ → ℝ := fun e r ↦
    ∫ g, ((hX_symm g).sym2Lift e) ^ r ∂(symmGaussianMeasure (Fin n))
  let gKernel : Sym2 (Fin M) → ℕ → ℝ := fun e r ↦
    ∫ W, ((isSymm_symmetrizedGaussianMatrix W).sym2Lift e) ^ r ∂(stdGaussianMatrix M M)
  have hm_odd (e : Sym2 (Fin n)) (k : ℕ) : mKernel e (2 * k + 1) = 0 :=
    integral_symmGaussianMatrix_sym2Lift_pow_odd hB e k
  have hg_odd (e : Sym2 (Fin M)) (k : ℕ) : gKernel e (2 * k + 1) = 0 :=
    Sym2.ind (fun a b ↦ by
      have heq : (fun W : Matrix (Fin M) (Fin M) ℝ ↦
          ((isSymm_symmetrizedGaussianMatrix W).sym2Lift s(a, b)) ^ (2 * k + 1)) =
          fun W ↦ (symmetrizedGaussianMatrix W a b) ^ (2 * k + 1) :=
        funext fun W ↦ by rw [(isSymm_symmetrizedGaussianMatrix W).sym2Lift_mk a b]
      change ∫ W, _ ∂(stdGaussianMatrix M M) = 0
      rw [heq]; exact integral_symmetrizedGaussianMatrix_pow_odd_eq_zero M a b k) e
  have hm_even (e : Sym2 (Fin n)) (k : ℕ) (hk : 1 ≤ k) :
      0 ≤ mKernel e (2 * k) ∧
        mKernel e (2 * k) ≤ c k * Sym2.lift ⟨v, hv_symm⟩ e * K ^ (2 * k - 2) := by
    refine ⟨integral_nonneg fun _ ↦ (even_two_mul k).pow_nonneg _, ?_⟩
    dsimp only [mKernel]
    rw [integral_symmGaussianMatrix_sym2Lift_pow_two_mul hB e k]
    have hve_nn : 0 ≤ Sym2.lift ⟨v, hv_symm⟩ e :=
      Sym2.ind (fun a b ↦ by simpa only [Sym2.lift_mk] using hv_nn a b) e
    have hve_le : Sym2.lift ⟨v, hv_symm⟩ e ≤ K ^ 2 :=
      Sym2.ind (fun a b ↦ by simpa only [Sym2.lift_mk] using hv_le a b) e
    set ve : ℝ := Sym2.lift ⟨v, hv_symm⟩ e
    have hpow_le : ve ^ (k - 1) ≤ (K ^ 2) ^ (k - 1) :=
      pow_le_pow_left₀ hve_nn hve_le (k - 1)
    have hk_eq : k = (k - 1) + 1 := by omega
    have hpow_eq : ve ^ k = ve * ve ^ (k - 1) := by
      conv_lhs => rw [hk_eq, pow_succ']
    have hK_eq : (K ^ 2) ^ (k - 1) = K ^ (2 * k - 2) := by
      rw [← pow_mul, show 2 * (k - 1) = 2 * k - 2 by omega]
    calc ve ^ k * c k = c k * ve * ve ^ (k - 1) := by rw [hpow_eq]; ring
      _ ≤ c k * ve * (K ^ 2) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (hc_nn k) hve_nn)
      _ = c k * ve * K ^ (2 * k - 2) := by rw [hK_eq]
  have hg_even (e : Sym2 (Fin M)) (k : ℕ) (_ : 1 ≤ k) : c k ≤ gKernel e (2 * k) :=
    Sym2.ind (fun a b ↦ by
      have heq : (fun W : Matrix (Fin M) (Fin M) ℝ ↦
          ((isSymm_symmetrizedGaussianMatrix W).sym2Lift s(a, b)) ^ (2 * k)) =
          fun W ↦ (symmetrizedGaussianMatrix W a b) ^ (2 * k) :=
        funext fun W ↦ by rw [(isSymm_symmetrizedGaussianMatrix W).sym2Lift_mk a b]
      change c k ≤ ∫ W, _ ∂(stdGaussianMatrix M M)
      rw [heq]; exact doubleFactorial_le_integral_symmetrizedGaussianMatrix_pow_two_mul M a b k) e
  have hcomp := sum_walk_prod_le_div_card_mul_sum_walk_prod (n := n) (M := M) (p := p)
    (m := mKernel) (g := gKernel) hp hpM hv_nn hv_symm (sq_nonneg σ) hK_pos hrow hv_le hM_lower
    hc_nn hm_odd hg_odd hm_even hg_even
  have hconst_le : K * (2 * Real.sqrt (M : ℝ) + 2 * Real.sqrt 2 * Real.sqrt (p : ℝ)) ≤
      2 * σ + 6 * K * Real.sqrt (p : ℝ) := by
    have h42 : 4 * Real.sqrt 2 ≤ 6 := by
      have hsq : (4 * Real.sqrt 2) ^ 2 ≤ (6 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]
        norm_num
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    have h1 : 2 * Real.sqrt (M : ℝ) + 2 * Real.sqrt 2 * Real.sqrt (p : ℝ) ≤
        2 * (σ / K) + 6 * Real.sqrt (p : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right h42 (Real.sqrt_nonneg (p : ℝ))
      linarith
    calc K * (2 * Real.sqrt (M : ℝ) + 2 * Real.sqrt 2 * Real.sqrt (p : ℝ))
        ≤ K * (2 * (σ / K) + 6 * Real.sqrt (p : ℝ)) := mul_le_mul_of_nonneg_left h1 hK_pos.le
      _ = 2 * σ + 6 * K * Real.sqrt (p : ℝ) := by field_simp [hK_pos.ne']
  have htr_le : ∫ g, ((symmGaussianMatrix B g) ^ (2 * p)).trace ∂symmGaussianMeasure (Fin n) ≤
      (n : ℝ) * (2 * σ + 6 * K * Real.sqrt (p : ℝ)) ^ (2 * p) := by
    calc ∫ g, ((symmGaussianMatrix B g) ^ (2 * p)).trace ∂symmGaussianMeasure (Fin n)
        ≤ (n : ℝ) * K ^ (2 * p) / (M : ℝ) *
            ∫ W, ((symmetrizedGaussianMatrix W) ^ (2 * p)).trace ∂(stdGaussianMatrix M M) := by
          rw [hX_walk, hG_walk]; exact hcomp
      _ ≤ (n : ℝ) * K ^ (2 * p) / (M : ℝ) *
            ((M : ℝ) *
              (2 * Real.sqrt (M : ℝ) + 2 * Real.sqrt 2 * Real.sqrt (p : ℝ)) ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left
            (integral_symmetrizedGaussianMatrix_trace_pow_two_mul_le_sharp M p hp) (by positivity)
      _ = (n : ℝ) *
            (K * (2 * Real.sqrt (M : ℝ) + 2 * Real.sqrt 2 * Real.sqrt (p : ℝ))) ^ (2 * p) := by
          rw [mul_pow]; field_simp [hM_pos.ne']
      _ ≤ (n : ℝ) * (2 * σ + 6 * K * Real.sqrt (p : ℝ)) ^ (2 * p) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hconst_le (2 * p))
            (Nat.cast_nonneg n)
  have hnorm_int1 : Integrable (fun g ↦ ‖symmGaussianMatrix B g‖)
      (symmGaussianMeasure (Fin n)) :=
    integrable_opNorm_symmGaussianMatrix B
  have hnorm_int2p : Integrable (fun g ↦ ‖symmGaussianMatrix B g‖ ^ (2 * p))
      (symmGaussianMeasure (Fin n)) :=
    integrable_opNorm_symmGaussianMatrix_pow B (2 * p)
  have htr_int : Integrable (fun g ↦ ((symmGaussianMatrix B g) ^ (2 * p)).trace)
      (symmGaussianMeasure (Fin n)) := by
    have htr_mat_cont : Continuous (Matrix.trace : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
      change Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ ∑ i : Fin n, A i i
      fun_prop
    have htr_cont : Continuous (fun g : Sym2 (Fin n) → ℝ ↦
        ((symmGaussianMatrix B g) ^ (2 * p)).trace) :=
      htr_mat_cont.comp ((continuous_pow (2 * p)).comp (continuous_symmGaussianMatrix B))
    refine (hnorm_int2p.const_mul (n : ℝ)).mono' htr_cont.aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    have htr_nn : 0 ≤ ((symmGaussianMatrix B g) ^ (2 * p)).trace := by
      have hH := Matrix.isHermitian_iff_isSymm.mpr (hX_symm g)
      rw [hH.trace_pow_eq_sum_eigenvalues_pow (2 * p)]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      exact Finset.sum_nonneg fun j _ ↦ (even_two_mul p).pow_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg htr_nn]
    exact Matrix.trace_pow_two_mul_le_card_mul_opNorm_pow (hX_symm g) p
  have hjensen : (∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure (Fin n)) ^ (2 * p) ≤
      ∫ g, ‖symmGaussianMatrix B g‖ ^ (2 * p) ∂symmGaussianMeasure (Fin n) :=
    (convexOn_pow (2 * p)).map_integral_le (continuous_pow (2 * p)).continuousOn isClosed_Ici
      (ae_of_all _ fun g ↦ norm_nonneg (symmGaussianMatrix B g)) hnorm_int1 hnorm_int2p
  have hpow_le : (∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure (Fin n)) ^ (2 * p) ≤
      (n : ℝ) * (2 * σ + 6 * K * Real.sqrt (p : ℝ)) ^ (2 * p) :=
    hjensen.trans ((integral_mono hnorm_int2p htr_int fun g ↦
      Matrix.opNorm_pow_two_mul_le_trace (hX_symm g) hp).trans htr_le)
  have hnn_int : 0 ≤ ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure (Fin n) :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hbase_nn : 0 ≤ 2 * σ + 6 * K * Real.sqrt (p : ℝ) := by positivity
  have hrpow_le : ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure (Fin n) ≤
      (n : ℝ) ^ (1 / ((2 * p : ℕ) : ℝ)) * (2 * σ + 6 * K * Real.sqrt (p : ℝ)) := by
    calc ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure (Fin n)
        = ((∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure (Fin n)) ^ (2 * p)) ^
            (1 / ((2 * p : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnn_int, mul_one_div_cancel hp_real_pos.ne',
            Real.rpow_one]
      _ ≤ ((n : ℝ) * (2 * σ + 6 * K * Real.sqrt (p : ℝ)) ^ (2 * p)) ^
            (1 / ((2 * p : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hnn_int _) hpow_le (by positivity)
      _ = (n : ℝ) ^ (1 / ((2 * p : ℕ) : ℝ)) *
            ((2 * σ + 6 * K * Real.sqrt (p : ℝ)) ^ (2 * p)) ^ (1 / ((2 * p : ℕ) : ℝ)) :=
          Real.mul_rpow hn_pos.le (pow_nonneg hbase_nn _)
      _ = (n : ℝ) ^ (1 / ((2 * p : ℕ) : ℝ)) * (2 * σ + 6 * K * Real.sqrt (p : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, mul_one_div_cancel hp_real_pos.ne',
            Real.rpow_one]
  calc ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure (Fin n)
      ≤ (n : ℝ) ^ (1 / ((2 * p : ℕ) : ℝ)) * (2 * σ + 6 * K * Real.sqrt (p : ℝ)) := hrpow_le
    _ ≤ (1 + ε) * (2 * σ + 6 * K * Real.sqrt (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hn_rpow hbase_nn
    _ ≤ (1 + ε) * (2 * σ + 6 * K *
          (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (Real.log (1 + ε)))) := by gcongr
    _ = (1 + ε) * (2 * σ +
          (6 / Real.sqrt (Real.log (1 + ε))) * K * Real.sqrt (Real.log (n : ℝ))) := by ring

private lemma l2_opNorm_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix β β ℝ) (e : α ≃ β) :
    ‖A.submatrix e e‖ = ‖A‖ := by
  let U : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hact (x : EuclideanSpace ℝ α) :
      Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) (A.submatrix e e) x =
        U.symm (Matrix.toEuclideanCLM (n := β) (𝕜 := ℝ) A (U x)) := by
    ext i
    have hL : (Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) (A.submatrix e e) x) i =
        ∑ j : α, A (e i) (e j) * x.ofLp j := rfl
    have hR : (U.symm (Matrix.toEuclideanCLM (n := β) (𝕜 := ℝ) A (U x))) i =
        ∑ j : β, A (e i) j * x.ofLp (e.symm j) := by
      simp [U, LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.piCongrLeft'_apply, Matrix.mulVec, dotProduct]
    have hsum : (∑ j : α, A (e i) (e j) * x.ofLp j) =
        ∑ j : β, A (e i) j * x.ofLp (e.symm j) := by
      have h0 : (∑ j : α, A (e i) (e j) * x.ofLp j) =
          ∑ j : α, A (e i) (e j) * x.ofLp (e.symm (e j)) :=
        Finset.sum_congr rfl fun j _ ↦ by simp
      exact h0.trans (e.sum_comp fun j ↦ A (e i) j * x.ofLp (e.symm j))
    exact hL.trans (hsum.trans hR.symm)
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [hact x, U.symm.norm_map, ← U.norm_map x]
    exact ContinuousLinearMap.le_opNorm _ _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have hy : Matrix.toEuclideanCLM (n := β) (𝕜 := ℝ) A y =
        U (Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) (A.submatrix e e) (U.symm y)) := by
      rw [hact (U.symm y), U.apply_symm_apply, U.apply_symm_apply]
    rw [hy, U.norm_map, ← U.symm.norm_map y]
    exact ContinuousLinearMap.le_opNorm _ _

private lemma inhomogeneousRowStd_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix β β ℝ) (e : α ≃ β) :
    inhomogeneousRowStd (B.submatrix e e) = inhomogeneousRowStd B := by
  rw [inhomogeneousRowStd_def, inhomogeneousRowStd_def]
  congr 2
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
  · have hsum : (∑ j : α, (⟨((B.submatrix e e) i j) ^ 2, sq_nonneg _⟩ : ℝ≥0)) =
        ∑ j' : β, (⟨(B (e i) j') ^ 2, sq_nonneg _⟩ : ℝ≥0) := by
      simpa only [Matrix.submatrix_apply] using
        e.sum_comp fun j' ↦ (⟨(B (e i) j') ^ 2, sq_nonneg _⟩ : ℝ≥0)
    exact hsum ▸
      Finset.le_sup (f := fun k : β ↦ ∑ j' : β, (⟨(B k j') ^ 2, sq_nonneg _⟩ : ℝ≥0))
        (Finset.mem_univ (e i))
  · have hsum : (∑ j' : β, (⟨(B j j') ^ 2, sq_nonneg _⟩ : ℝ≥0)) =
        ∑ i : α, (⟨((B.submatrix e e) (e.symm j) i) ^ 2, sq_nonneg _⟩ : ℝ≥0) := by
      simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using
        (e.sum_comp fun j' ↦ (⟨(B j j') ^ 2, sq_nonneg _⟩ : ℝ≥0)).symm
    exact hsum ▸
      Finset.le_sup (f := fun k : α ↦ ∑ i : α, (⟨((B.submatrix e e) k i) ^ 2, sq_nonneg _⟩ : ℝ≥0))
        (Finset.mem_univ (e.symm j))

private lemma inhomogeneousMaxEntry_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix β β ℝ) (e : α ≃ β) :
    inhomogeneousMaxEntry (B.submatrix e e) = inhomogeneousMaxEntry B := by
  rw [inhomogeneousMaxEntry_def, inhomogeneousMaxEntry_def]
  congr 1
  refine le_antisymm (Finset.sup_le fun p _ ↦ ?_) (Finset.sup_le fun p _ ↦ ?_)
  · exact Finset.le_sup (f := fun q : β × β ↦ (⟨|B q.1 q.2|, abs_nonneg _⟩ : ℝ≥0))
      (Finset.mem_univ (e p.1, e p.2))
  · have hle : (⟨|B.submatrix e e (e.symm p.1) (e.symm p.2)|, abs_nonneg _⟩ : ℝ≥0) ≤
        Finset.univ.sup fun q : α × α ↦ (⟨|B.submatrix e e q.1 q.2|, abs_nonneg _⟩ : ℝ≥0) :=
      Finset.le_sup (f := fun q : α × α ↦ (⟨|B.submatrix e e q.1 q.2|, abs_nonneg _⟩ : ℝ≥0))
        (Finset.mem_univ (e.symm p.1, e.symm p.2))
    have hpt : (⟨|B.submatrix e e (e.symm p.1) (e.symm p.2)|, abs_nonneg _⟩ : ℝ≥0) =
        ⟨|B p.1 p.2|, abs_nonneg _⟩ :=
      NNReal.eq (by simp [Matrix.submatrix_apply])
    exact hpt ▸ hle

private def sym2EquivCongr {α β : Type*} (e : α ≃ β) : Sym2 α ≃ Sym2 β where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv x := by rw [Sym2.map_map, e.symm_comp_self, Sym2.map_id, id_eq]
  right_inv y := by rw [Sym2.map_map, e.self_comp_symm, Sym2.map_id, id_eq]

private lemma sym2EquivCongr_mk {α β : Type*} (e : α ≃ β) (a b : α) :
    sym2EquivCongr e s(a, b) = s(e a, e b) :=
  rfl

private lemma integral_opNorm_symmGaussianMatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (B : Matrix β β ℝ) (e : α ≃ β) :
    ∫ g, ‖symmGaussianMatrix (B.submatrix e e) g‖ ∂symmGaussianMeasure α =
      ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure β := by
  let Φ : (Sym2 β → ℝ) ≃ᵐ (Sym2 α → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Sym2 β ↦ ℝ) (sym2EquivCongr e)).symm
  have hmp_fwd : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Sym2 β ↦ ℝ) (sym2EquivCongr e))
      (symmGaussianMeasure α) (symmGaussianMeasure β) := by
    simpa [symmGaussianMeasure_def] using
      measurePreserving_piCongrLeft (fun _ : Sym2 β ↦ gaussianReal 0 1) (sym2EquivCongr e)
  have hmp : MeasurePreserving Φ (symmGaussianMeasure β) (symmGaussianMeasure α) :=
    hmp_fwd.symm _
  have heq : ∀ g : Sym2 β → ℝ, ‖symmGaussianMatrix (B.submatrix e e) (Φ g)‖ =
      ‖symmGaussianMatrix B g‖ := fun g ↦ by
    have hmat : symmGaussianMatrix (B.submatrix e e) (Φ g) =
        (symmGaussianMatrix B g).submatrix e e := by
      ext i j
      have hΦ : Φ g s(i, j) = g s(e i, e j) := by
        change (Equiv.piCongrLeft (fun _ : Sym2 β ↦ ℝ) (sym2EquivCongr e)).symm g s(i, j) =
          g s(e i, e j)
        rw [Equiv.piCongrLeft_symm_apply, sym2EquivCongr_mk]
      simp [hΦ]
    rw [hmat, l2_opNorm_submatrix_equiv]
  calc ∫ g, ‖symmGaussianMatrix (B.submatrix e e) g‖ ∂symmGaussianMeasure α
      = ∫ g, ‖symmGaussianMatrix (B.submatrix e e) (Φ g)‖ ∂symmGaussianMeasure β :=
        (hmp.integral_comp' fun g ↦ ‖symmGaussianMatrix (B.submatrix e e) g‖).symm
    _ = ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure β := by simp_rw [heq]

end BandeiraVanHandelProof

/-- **Bandeira--van Handel expected spectral norm bound for inhomogeneous symmetric Gaussian
matrices** (A. S. Bandeira and R. van Handel, "Sharp nonasymptotic bounds on the norm of random
matrices with independent entries", *The Annals of Probability* **44**(4) (2016), 2479--2506,
Theorem 1.1).

For every finite index type `ι`, every symmetric deterministic amplitude matrix `B : Matrix ι ι ℝ`,
and every precision parameter `ε ∈ (0, 1 / 2]`, the expected Euclidean spectral norm of
`symmGaussianMatrix B` under `symmGaussianMeasure ι` satisfies
`𝔼[‖X‖] ≤ (1 + ε) * (2 * σ + (6 / √(log (1 + ε))) * σ_* * √(log |ι|))`,
where `σ = inhomogeneousRowStd B` and `σ_* = inhomogeneousMaxEntry B`. -/
theorem bandeira_vanHandel_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure ι ≤
      (1 + ε) * (2 * inhomogeneousRowStd B +
        (6 / Real.sqrt (Real.log (1 + ε))) * inhomogeneousMaxEntry B *
          Real.sqrt (Real.log (Fintype.card ι : ℝ))) := by
  by_cases hcard : Fintype.card ι ≤ 1
  · exact integral_opNorm_symmGaussianMatrix_le_of_card_le_one hcard B hε₀
  · push Not at hcard
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let B' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := B.submatrix e.symm e.symm
    have hB' : B'.IsSymm := hB.submatrix e.symm
    have hsub : B'.submatrix e e = B := by
      ext i j; simp [B']
    have hint_eq : ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure ι =
        ∫ g, ‖symmGaussianMatrix B' g‖ ∂symmGaussianMeasure (Fin (Fintype.card ι)) := by
      rw [← hsub]
      exact integral_opNorm_symmGaussianMatrix_equiv B' e
    have hrow_eq : inhomogeneousRowStd B' = inhomogeneousRowStd B := by
      rw [← hsub]
      exact (inhomogeneousRowStd_submatrix_equiv B' e).symm
    have hmax_eq : inhomogeneousMaxEntry B' = inhomogeneousMaxEntry B := by
      rw [← hsub]
      exact (inhomogeneousMaxEntry_submatrix_equiv B' e).symm
    rw [hint_eq, ← hrow_eq, ← hmax_eq]
    exact integral_opNorm_symmGaussianMatrix_fin_le hcard hB' hε₀ hε₁

/-! ### 2. Expectation, Tail, and Law-Transfer Corollaries -/

/-- Explicit `ε = 1 / 2` specialization of `bandeira_vanHandel_opNorm_le`: for any symmetric
`B : Matrix ι ι ℝ`,
`𝔼[‖X‖] ≤ 3 * σ + (9 / √(log (3 / 2))) * σ_* * √(log |ι|)`. -/
theorem bandeira_vanHandel_opNorm_le_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure ι ≤
      3 * inhomogeneousRowStd B +
        (9 / Real.sqrt (Real.log (3 / 2))) * inhomogeneousMaxEntry B *
          Real.sqrt (Real.log (Fintype.card ι : ℝ)) := by
  have h := bandeira_vanHandel_opNorm_le hB (ε := 1 / 2) (by norm_num) le_rfl
  refine h.trans_eq ?_
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
  ring

/-- **Nonasymptotic upper tail bound for inhomogeneous symmetric Gaussian matrices.** Combining
`bandeira_vanHandel_opNorm_le` with `measureReal_opNorm_symmGaussianMatrix_ge_integral_add_le`,
for every symmetric `B : Matrix ι ι ℝ`, `ε ∈ (0, 1 / 2]`, and `s ≥ 0`,
`ℙ(‖X‖ ≥ T_ε(B) + s) ≤ exp (-s² / (4 * inhomogeneousMaxEntry B ^ 2))`. -/
theorem bandeira_vanHandel_opNorm_tail_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    {s : ℝ} (hs : 0 ≤ s) :
    (symmGaussianMeasure ι).real
        {g | (1 + ε) * (2 * inhomogeneousRowStd B +
            (6 / Real.sqrt (Real.log (1 + ε))) * inhomogeneousMaxEntry B *
              Real.sqrt (Real.log (Fintype.card ι : ℝ))) + s ≤
          ‖symmGaussianMatrix B g‖} ≤
      Real.exp (-s ^ 2 / (4 * inhomogeneousMaxEntry B ^ 2)) := by
  have hmean := bandeira_vanHandel_opNorm_le hB hε₀ hε₁
  refine (measureReal_mono fun g hg ↦ ?_).trans
    (measureReal_opNorm_symmGaussianMatrix_ge_integral_add_le B hs)
  simp only [mem_ofPred_eq] at hg ⊢
  linarith

/-- Flexible-threshold variant of `bandeira_vanHandel_opNorm_tail_le` for any upper bound `T`
dominating the Bandeira--van Handel expectation bound. -/
theorem bandeira_vanHandel_opNorm_tail_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    {T : ℝ}
    (hT : (1 + ε) * (2 * inhomogeneousRowStd B +
        (6 / Real.sqrt (Real.log (1 + ε))) * inhomogeneousMaxEntry B *
          Real.sqrt (Real.log (Fintype.card ι : ℝ))) ≤ T)
    {s : ℝ} (hs : 0 ≤ s) :
    (symmGaussianMeasure ι).real {g | T + s ≤ ‖symmGaussianMatrix B g‖} ≤
      Real.exp (-s ^ 2 / (4 * inhomogeneousMaxEntry B ^ 2)) := by
  refine (measureReal_mono fun g hg ↦ ?_).trans
    (bandeira_vanHandel_opNorm_tail_le hB hε₀ hε₁ hs)
  simp only [mem_ofPred_eq] at hg ⊢
  linarith

/-- Explicit `ε = 1 / 2` upper tail bound for `symmGaussianMatrix B` under
`symmGaussianMeasure ι`. -/
theorem bandeira_vanHandel_opNorm_tail_le_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) {s : ℝ} (hs : 0 ≤ s) :
    (symmGaussianMeasure ι).real
        {g | 3 * inhomogeneousRowStd B +
            (9 / Real.sqrt (Real.log (3 / 2))) * inhomogeneousMaxEntry B *
              Real.sqrt (Real.log (Fintype.card ι : ℝ)) + s ≤
          ‖symmGaussianMatrix B g‖} ≤
      Real.exp (-s ^ 2 / (4 * inhomogeneousMaxEntry B ^ 2)) := by
  refine bandeira_vanHandel_opNorm_tail_le_of_le hB (ε := 1 / 2) (by norm_num) le_rfl ?_ hs
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
  exact le_of_eq (by ring)

/-- **Law-invariant Bandeira--van Handel expectation bound.** On any measurable space `(Ω, P)`, if
`W : Ω → Matrix ι ι ℝ` has law `(symmGaussianMeasure ι).map (symmGaussianMatrix B)` for a symmetric
matrix `B`, then `𝔼_P[‖W‖]` obeys the Bandeira--van Handel bound for all `ε ∈ (0, 1 / 2]`. -/
theorem bandeira_vanHandel_integral_opNorm_le_of_hasLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    {W : Ω → Matrix ι ι ℝ} (hW : HasLaw W ((symmGaussianMeasure ι).map (symmGaussianMatrix B)) P)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    ∫ ω, ‖W ω‖ ∂P ≤
      (1 + ε) * (2 * inhomogeneousRowStd B +
        (6 / Real.sqrt (Real.log (1 + ε))) * inhomogeneousMaxEntry B *
          Real.sqrt (Real.log (Fintype.card ι : ℝ))) := by
  rw [integral_opNorm_eq_of_hasLaw_symmGaussianMatrix hW]
  exact bandeira_vanHandel_opNorm_le hB hε₀ hε₁

/-- **Law-invariant Bandeira--van Handel upper tail bound.** On any measurable space `(Ω, P)`, if
`W : Ω → Matrix ι ι ℝ` has law `(symmGaussianMeasure ι).map (symmGaussianMatrix B)` for a symmetric
matrix `B`, then for every `ε ∈ (0, 1 / 2]`, threshold `T` dominating the Bandeira--van Handel
expectation bound, and `s ≥ 0`,
`P.real {ω | T + s ≤ ‖W ω‖} ≤ exp (-s² / (4 * inhomogeneousMaxEntry B ^ 2))`. -/
theorem bandeira_vanHandel_opNorm_tail_of_hasLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    {W : Ω → Matrix ι ι ℝ} (hW : HasLaw W ((symmGaussianMeasure ι).map (symmGaussianMatrix B)) P)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) {T : ℝ}
    (hT : (1 + ε) * (2 * inhomogeneousRowStd B +
        (6 / Real.sqrt (Real.log (1 + ε))) * inhomogeneousMaxEntry B *
          Real.sqrt (Real.log (Fintype.card ι : ℝ))) ≤ T)
    {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | T + s ≤ ‖W ω‖} ≤
      Real.exp (-s ^ 2 / (4 * inhomogeneousMaxEntry B ^ 2)) := by
  have hm : MeasurableSet {M : Matrix ι ι ℝ | T + s ≤ ‖M‖} :=
    measurableSet_Ici.preimage continuous_norm.measurable
  have hG : HasLaw (symmGaussianMatrix B) ((symmGaussianMeasure ι).map (symmGaussianMatrix B))
      (symmGaussianMeasure ι) :=
    hasLaw_map (measurable_symmGaussianMatrix B).aemeasurable
  rw [hW.measureReal_eq (p := fun M : Matrix ι ι ℝ ↦ T + s ≤ ‖M‖) hm,
    ← hG.measureReal_eq (p := fun M : Matrix ι ι ℝ ↦ T + s ≤ ‖M‖) hm]
  exact bandeira_vanHandel_opNorm_tail_le_of_le hB hε₀ hε₁ hT hs

/-- **Bandeira--van Handel tail bound for zero-diagonal upper-triangular Gaussian matrices.**
For any measurable space `(Ω, P)`, finite linearly ordered index type `ι`, symmetric zero-diagonal
amplitude matrix `B : Matrix ι ι ℝ`, and symmetric zero-diagonal random matrix
`W : Ω → Matrix ι ι ℝ` with mutually independent strict-upper-triangular entries
`W ω i j ~ N(0, B_{i,j}²)` (`i < j`),
`P.real {ω | T + s ≤ ‖W ω‖} ≤ exp (-s² / (4 * inhomogeneousMaxEntry B ^ 2))`. -/
theorem bandeira_vanHandel_opNorm_tail_of_strictUpper {ι : Type*} [Fintype ι] [LinearOrder ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Matrix ι ι ℝ} (hB_symm : B.IsSymm) (hB_diag : ∀ i, B i i = 0)
    {W : Ω → Matrix ι ι ℝ} (hW_symm : ∀ ω, (W ω).IsSymm) (hW_diag : ∀ ω i, W ω i i = 0)
    (hindep : iIndepFun (fun (p : {p : ι × ι // p.1 < p.2}) ω ↦ W ω p.val.1 p.val.2) P)
    (hlaw : ∀ p : {p : ι × ι // p.1 < p.2},
      HasLaw (fun ω ↦ W ω p.val.1 p.val.2)
          (gaussianReal 0 ⟨(B p.val.1 p.val.2) ^ 2, sq_nonneg _⟩) P)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) {T : ℝ}
    (hT : (1 + ε) * (2 * inhomogeneousRowStd B +
        (6 / Real.sqrt (Real.log (1 + ε))) * inhomogeneousMaxEntry B *
          Real.sqrt (Real.log (Fintype.card ι : ℝ))) ≤ T)
    {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | T + s ≤ ‖W ω‖} ≤
      Real.exp (-s ^ 2 / (4 * inhomogeneousMaxEntry B ^ 2)) :=
  bandeira_vanHandel_opNorm_tail_of_hasLaw hB_symm
    (hasLaw_symmGaussianMatrix_of_strictUpper hB_symm hB_diag hW_symm hW_diag hindep hlaw)
    hε₀ hε₁ hT hs

/-! ### 3. Hypothesis Sharpness of Matrix Symmetry Under Standard Lean Axioms -/

section SymmetrySharpness

private def firstColAmplitude (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ j ↦ if j.val = 0 then 1 else 0

private lemma inhomogeneousRowStd_firstColAmplitude {n : ℕ} (hn : 1 ≤ n) :
    inhomogeneousRowStd (firstColAmplitude n) = 1 := by
  let j₀ : Fin n := ⟨0, hn⟩
  have hrow (i : Fin n) : ∑ j : Fin n, (firstColAmplitude n i j) ^ 2 = 1 := by
    rw [Finset.sum_eq_single j₀]
    · simp [firstColAmplitude, j₀]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [firstColAmplitude, hj0]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  refine le_antisymm ?_ ?_
  · simpa using inhomogeneousRowStd_le_sqrt (B := firstColAmplitude n) (M := 1) fun i ↦
      (hrow i).le
  · have h1 : (1 : ℝ) ≤ inhomogeneousRowStd (firstColAmplitude n) ^ 2 :=
      (hrow j₀).symm.trans_le (sum_sq_le_inhomogeneousRowStd_sq (firstColAmplitude n) j₀)
    nlinarith [inhomogeneousRowStd_nonneg (firstColAmplitude n)]

private lemma inhomogeneousMaxEntry_firstColAmplitude {n : ℕ} (hn : 1 ≤ n) :
    inhomogeneousMaxEntry (firstColAmplitude n) = 1 := by
  let j₀ : Fin n := ⟨0, hn⟩
  refine le_antisymm ?_ ?_
  · refine inhomogeneousMaxEntry_le zero_le_one fun i j ↦ ?_
    by_cases hj : j.val = 0 <;> simp [firstColAmplitude, hj]
  · have h1 := abs_apply_le_inhomogeneousMaxEntry (firstColAmplitude n) j₀ j₀
    have hval : |firstColAmplitude n j₀ j₀| = 1 := by simp [firstColAmplitude, j₀]
    rwa [hval] at h1

private lemma sum_abs_col_zero_le_sqrt_mul_opNorm {n : ℕ} (hn : 1 ≤ n)
    (g : Sym2 (Fin n) → ℝ) :
    ∑ i : Fin n, |g s(i, ⟨0, hn⟩)| ≤
      Real.sqrt (n : ℝ) * ‖symmGaussianMatrix (firstColAmplitude n) g‖ := by
  let j₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j₀ (1 : ℝ))
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      rw [Finset.sum_eq_single j₀]
      · simp [e₀]
      · intro j _ hj; simp [e₀, Pi.single_eq_of_ne hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
    nlinarith [norm_nonneg e₀]
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (symmGaussianMatrix (firstColAmplitude n) g)
  have hTe₀_sq : ∑ i : Fin n, (g s(i, j₀)) ^ 2 = ‖T e₀‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have happly : (T e₀).ofLp i = g s(i, j₀) := by
      change ((symmGaussianMatrix (firstColAmplitude n) g).mulVec (Pi.single j₀ 1)) i = g s(i, j₀)
      rw [Matrix.mulVec_single_one]
      simp [Matrix.col_apply, firstColAmplitude, j₀]
    rw [happly, Real.norm_eq_abs, sq_abs]
  have hTe₀_le : ‖T e₀‖ ≤ ‖symmGaussianMatrix (firstColAmplitude n) g‖ := by
    calc ‖T e₀‖ ≤ ‖T‖ * ‖e₀‖ := T.le_opNorm e₀
      _ = ‖symmGaussianMatrix (firstColAmplitude n) g‖ := by
        rw [he₀_norm, mul_one, Matrix.l2_opNorm_toEuclideanCLM]
  have hcs : (∑ i : Fin n, |g s(i, j₀)|) ^ 2 ≤
      (Real.sqrt (n : ℝ) * ‖symmGaussianMatrix (firstColAmplitude n) g‖) ^ 2 := by
    calc (∑ i : Fin n, |g s(i, j₀)|) ^ 2
        = (∑ i : Fin n, |g s(i, j₀)| * 1) ^ 2 := by simp
      _ ≤ (∑ i : Fin n, |g s(i, j₀)| ^ 2) * ∑ _i : Fin n, (1 : ℝ) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n ↦ |g s(i, j₀)|) (fun _ ↦ 1)
      _ = (n : ℝ) * ∑ i : Fin n, (g s(i, j₀)) ^ 2 := by simp [sq_abs, mul_comm]
      _ = (n : ℝ) * ‖T e₀‖ ^ 2 := by rw [hTe₀_sq]
      _ ≤ (n : ℝ) * ‖symmGaussianMatrix (firstColAmplitude n) g‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hTe₀_le 2) (Nat.cast_nonneg n)
      _ = (Real.sqrt (n : ℝ) * ‖symmGaussianMatrix (firstColAmplitude n) g‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hcs

private lemma integral_sum_abs_col_zero {n : ℕ} (hn : 1 ≤ n) :
    ∫ g, (∑ i : Fin n, |g s(i, ⟨0, hn⟩)|) ∂symmGaussianMeasure (Fin n) =
      (n : ℝ) * Real.sqrt (2 / Real.pi) := by
  let j₀ : Fin n := ⟨0, hn⟩
  have hcoord : ∀ i : Fin n,
      Integrable (fun g : Sym2 (Fin n) → ℝ ↦ |g s(i, j₀)|) (symmGaussianMeasure (Fin n)) ∧
        ∫ g, |g s(i, j₀)| ∂symmGaussianMeasure (Fin n) = Real.sqrt (2 / Real.pi) := fun i ↦ by
    have hlaw := hasLaw_eval_symmGaussianMeasure (ι := Fin n) s(i, j₀)
    refine ⟨hlaw.integrable_fun_comp (integrable_abs_gaussianReal 0 1), ?_⟩
    have heq : ∫ g, |g s(i, j₀)| ∂symmGaussianMeasure (Fin n) =
        ∫ x : ℝ, |x| ∂gaussianReal 0 1 :=
      hlaw.integral_comp (f := fun x : ℝ ↦ |x|) continuous_abs.aestronglyMeasurable
    rw [heq, integral_abs_gaussianReal 1, NNReal.coe_one, mul_one]
  have hfin : ∀ s : Finset (Fin n),
      Integrable (fun g : Sym2 (Fin n) → ℝ ↦ ∑ i ∈ s, |g s(i, j₀)|)
          (symmGaussianMeasure (Fin n)) ∧
        ∫ g, (∑ i ∈ s, |g s(i, j₀)|) ∂symmGaussianMeasure (Fin n) =
          (s.card : ℝ) * Real.sqrt (2 / Real.pi) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      refine ⟨(hcoord a).1.add ih.1, ?_⟩
      rw [integral_add (hcoord a).1 ih.1, (hcoord a).2, ih.2, Finset.card_insert_of_notMem hat]
      push_cast
      ring
  simpa using (hfin Finset.univ).2

/-- **Necessity of matrix symmetry `B.IsSymm` in `bandeira_vanHandel_opNorm_le`.** When `B.IsSymm`
is omitted, the Bandeira--van Handel bound fails: for every `ε > 0`, there exist `n ≥ 2` and an
asymmetric matrix `B : Matrix (Fin n) (Fin n) ℝ` with `inhomogeneousRowStd B = 1` and
`inhomogeneousMaxEntry B = 1` whose expected spectral norm strictly exceeds
`(1 + ε) * (2 * inhomogeneousRowStd B + (6 / √(log (1 + ε))) * inhomogeneousMaxEntry B * √(log n))`
(because `𝔼[‖X‖]` grows at rate `Ω(√n)` along a concentrated column while row sums remain `1`). -/
theorem counterexample_bandeira_vanHandel_without_isSymm {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      2 ≤ n ∧ ¬ B.IsSymm ∧ inhomogeneousRowStd B = 1 ∧ inhomogeneousMaxEntry B = 1 ∧
        (1 + ε) * (2 * inhomogeneousRowStd B +
            (6 / Real.sqrt (Real.log (1 + ε))) * inhomogeneousMaxEntry B *
              Real.sqrt (Real.log (Fintype.card (Fin n) : ℝ))) <
          ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure (Fin n) := by
  let A : ℝ := 2 * (1 + ε)
  let D : ℝ := (1 + ε) * (6 / Real.sqrt (Real.log (1 + ε)))
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let m : ℕ := max 2 ⌈2 * A + 4 * D + 2⌉₊
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_real : 2 * A + 4 * D + 2 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈2 * A + 4 * D + 2⌉₊)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  let n : ℕ := m ^ 4
  have hn2 : 2 ≤ n := by
    calc 2 ≤ m := hm2
      _ = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn1 : 1 ≤ n := by omega
  let B : Matrix (Fin n) (Fin n) ℝ := firstColAmplitude n
  have hnot_symm : ¬ B.IsSymm := fun hsym ↦ by
    have h01 := hsym.apply ⟨0, hn1⟩ ⟨1, hn2⟩
    simp [B, firstColAmplitude] at h01
  refine ⟨n, B, hn2, hnot_symm, inhomogeneousRowStd_firstColAmplitude hn1,
    inhomogeneousMaxEntry_firstColAmplitude hn1, ?_⟩
  rw [inhomogeneousRowStd_firstColAmplitude hn1, inhomogeneousMaxEntry_firstColAmplitude hn1,
    Fintype.card_fin]
  have hsqrt_n : Real.sqrt (n : ℝ) = (m : ℝ) ^ 2 := by
    have hn_cast : (n : ℝ) = ((m : ℝ) ^ 2) ^ 2 := by
      dsimp [n]; push_cast; ring
    rw [hn_cast, Real.sqrt_sq (sq_nonneg _)]
  have hlog_le : Real.sqrt (Real.log (n : ℝ)) ≤ 2 * (m : ℝ) := by
    have hn_cast : (n : ℝ) = (m : ℝ) ^ 4 := by dsimp [n]; push_cast; rfl
    have hlog_m : Real.log (m : ℝ) ≤ (m : ℝ) :=
      (Real.log_le_sub_one_of_pos hm_pos).trans (by linarith)
    have hsq : Real.log (n : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by
      rw [hn_cast, Real.log_pow]
      push_cast
      nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hrhs_le : (1 + ε) * (2 * 1 + (6 / Real.sqrt (Real.log (1 + ε))) * 1 *
      Real.sqrt (Real.log (n : ℝ))) ≤ A + 2 * D * (m : ℝ) := by
    have hrew : (1 + ε) * (2 * 1 + (6 / Real.sqrt (Real.log (1 + ε))) * 1 *
        Real.sqrt (Real.log (n : ℝ))) = A + D * Real.sqrt (Real.log (n : ℝ)) := by
      dsimp [A, D]; ring
    rw [hrew]
    nlinarith
  have hsum_int : Integrable (fun g : Sym2 (Fin n) → ℝ ↦ ∑ i : Fin n, |g s(i, ⟨0, hn1⟩)|)
      (symmGaussianMeasure (Fin n)) := by
    have hfin : ∀ s : Finset (Fin n),
        Integrable (fun g : Sym2 (Fin n) → ℝ ↦ ∑ i ∈ s, |g s(i, ⟨0, hn1⟩)|)
          (symmGaussianMeasure (Fin n)) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a t hat ih =>
        simp_rw [Finset.sum_insert hat]
        exact ((hasLaw_eval_symmGaussianMeasure s(a, ⟨0, hn1⟩)).integrable_fun_comp
          (integrable_abs_gaussianReal 0 1)).add ih
    exact hfin Finset.univ
  have hint_mono : (n : ℝ) * Real.sqrt (2 / Real.pi) ≤
      Real.sqrt (n : ℝ) * ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure (Fin n) := by
    rw [← integral_sum_abs_col_zero hn1, ← integral_const_mul]
    exact integral_mono hsum_int
      ((integrable_opNorm_symmGaussianMatrix B).const_mul (Real.sqrt (n : ℝ)))
      (sum_abs_col_zero_le_sqrt_mul_opNorm hn1)
  have hint_lower : (1 / 2 : ℝ) * (m : ℝ) ^ 2 ≤
      ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure (Fin n) := by
    have hn_eq : (n : ℝ) = (m : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
      dsimp [n]; push_cast; ring
    rw [hsqrt_n, hn_eq] at hint_mono
    have hdiv : Real.sqrt (2 / Real.pi) * (m : ℝ) ^ 2 ≤
        ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure (Fin n) := by
      have hm2_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
      nlinarith
    have hhalf_le : (1 / 2 : ℝ) ≤ Real.sqrt (2 / Real.pi) := by
      have hsq : ((1 / 2 : ℝ) ^ 2) ≤ 2 / Real.pi := by
        rw [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num, div_le_div_iff₀ (by norm_num) Real.pi_pos]
        linarith [Real.pi_le_four]
      exact (Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by positivity)).symm.trans_le
        (Real.sqrt_le_sqrt hsq)
    exact (mul_le_mul_of_nonneg_right hhalf_le (sq_nonneg _)).trans hdiv
  have hstrict : A + 2 * D * (m : ℝ) < (1 / 2 : ℝ) * (m : ℝ) ^ 2 := by
    nlinarith
  exact (hrhs_le.trans_lt hstrict).trans_le hint_lower

end SymmetrySharpness

end ProbabilityTheory

end
