module

public import PaperLib.Analysis.Matrix.EffectiveRank
public import TauCeti.Probability.Distributions.Wishart.Inverse.Basic
public import TauCeti.Probability.Distributions.Wishart.Moments

/-!
# Wishart Trace-of-Square Identity and Operator-Norm Second-Moment Bounds

Under standard Lean axioms, exact second-moment trace identity
$\mathbb{E}[\mathrm{tr}(W^2)] = \nu\,\mathrm{tr}(S)^2 + \nu(\nu + 1)\,\mathrm{tr}(S^2)$
(Letac–Massam 2004 / Muirhead) and Euclidean operator-norm first and second moment bounds for
nonsingular Wishart and inverse-Wishart random matrices.

## Main declarations

* `ProbabilityTheory.integral_trace_sq_nonsingularWishartMeasure`: exact identity
  $\mathbb{E}[\mathrm{tr}(W^2)] = n\,\mathrm{tr}(S)^2 + n(n+1)\,\mathrm{tr}(S^2)$ for
  $W \sim \mathcal{W}_p(n, S)$ ($S > 0$, $n > p - 1$).
* `ProbabilityTheory.integrable_l2_opNorm_nonsingularWishartMeasure`,
  `ProbabilityTheory.integral_l2_opNorm_nonsingularWishartMeasure_le`:
  $\mathbb{E}[\|W\|_2] \le n\,\mathrm{tr}(S)$.
* `ProbabilityTheory.integrable_l2_opNorm_sq_nonsingularWishartMeasure`,
  `ProbabilityTheory.integral_l2_opNorm_sq_nonsingularWishartMeasure_le`:
  $\mathbb{E}[\|W\|_2^2] \le n(n + 2)\,\mathrm{tr}(S)^2$.
* `ProbabilityTheory.integral_l2_opNorm_inv_inverseWishartMeasure_le`,
  `ProbabilityTheory.integral_l2_opNorm_inv_sq_inverseWishartMeasure_le`:
  inverse-Wishart specializations for $\Sigma^{-1}$ under $\Sigma \sim \mathcal{W}_p^{-1}(n, S)$.

## References

* Austin Brown, *Geometric ergodicity of Gibbs samplers for Bayesian error-in-variable
  regression*, arXiv:2209.08301 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set TauCeti TauCeti.Probability
open scoped BigOperators Matrix.Norms.L2Operator

namespace ProbabilityTheory

section WishartSecondMoments

variable {p : ℕ} {n : ℝ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hn : (p : ℝ) - 1 < n)

include hS hn

/-- Entrywise second moment `∫ W, (W i j) ^ 2 ∂nonsingularWishartMeasure n S` from entrywise
mean and variance. -/
private lemma integral_coe_apply_sq_nonsingularWishartMeasure (i j : Fin p) :
    ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        ((W : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 ∂nonsingularWishartMeasure n S =
      n * (S i i * S j j + S i j * S j i) + (n * S i j) ^ 2 := by
  have := isProbabilityMeasure_nonsingularWishartMeasure hS hn
  have hmem :
      MemLp (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (W : Matrix (Fin p) (Fin p) ℝ) i j) 2 (nonsingularWishartMeasure n S) :=
    memLp_coe_apply_nonsingularWishartMeasure S n i j 2
  have hint1 :
      Integrable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (W : Matrix (Fin p) (Fin p) ℝ) i j) (nonsingularWishartMeasure n S) :=
    hmem.integrable one_le_two
  have hint2 :
      Integrable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((W : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2) (nonsingularWishartMeasure n S) := by
    simpa only [pow_two] using (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hvar := variance_eq_integral hmem.aestronglyMeasurable.aemeasurable
  have hcov :
      Var[fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (W : Matrix (Fin p) (Fin p) ℝ) i j; nonsingularWishartMeasure n S] =
      n * (S i i * S j j + S i j * S j i) := by
    simpa only [covariance_self hmem.aestronglyMeasurable.aemeasurable] using
      covariance_coe_apply_nonsingularWishartMeasure hS hn i j i j
  have hmean := integral_coe_apply_nonsingularWishartMeasure hS hn i j
  rw [hmean, hcov] at hvar
  have hsub :
      ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        ((W : Matrix (Fin p) (Fin p) ℝ) i j - n * S i j) ^ 2 ∂nonsingularWishartMeasure n S =
      ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        ((W : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 ∂nonsingularWishartMeasure n S -
          (n * S i j) ^ 2 := by
    have hfun :
        (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          ((W : Matrix (Fin p) (Fin p) ℝ) i j - n * S i j) ^ 2) =
        fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          (((W : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 -
            (2 * (n * S i j)) * (W : Matrix (Fin p) (Fin p) ℝ) i j) + (n * S i j) ^ 2 := by
      ext W; ring
    have hint12 :
        Integrable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          ((W : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 -
            (2 * (n * S i j)) * (W : Matrix (Fin p) (Fin p) ℝ) i j)
          (nonsingularWishartMeasure n S) :=
      hint2.sub (hint1.const_mul (2 * (n * S i j)))
    rw [hfun, integral_add hint12 (integrable_const ((n * S i j) ^ 2)),
      integral_sub hint2 (hint1.const_mul (2 * (n * S i j))), integral_const_mul, hmean,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  linarith

/-- **Letac–Massam / Muirhead exact trace-of-square expectation for a nonsingular Wishart matrix**:
`∫ W, ((W : Matrix (Fin p) (Fin p) ℝ) * (W : Matrix (Fin p) (Fin p) ℝ)).trace
  ∂nonsingularWishartMeasure n S = n * S.trace ^ 2 + n * (n + 1) * (S * S).trace`. -/
theorem integral_trace_sq_nonsingularWishartMeasure :
    ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        ((W : Matrix (Fin p) (Fin p) ℝ) * (W : Matrix (Fin p) (Fin p) ℝ)).trace
          ∂nonsingularWishartMeasure n S =
      n * S.trace ^ 2 + n * (n + 1) * (S * S).trace := by
  have := isProbabilityMeasure_nonsingularWishartMeasure hS hn
  have hint :
      ∀ i j : Fin p,
        Integrable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          ((W : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2) (nonsingularWishartMeasure n S) :=
    fun i j ↦ by
      have hmem := memLp_coe_apply_nonsingularWishartMeasure S n i j 2
      exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have htr_eq :
      ∀ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        ((W : Matrix (Fin p) (Fin p) ℝ) * (W : Matrix (Fin p) (Fin p) ℝ)).trace =
      ∑ i : Fin p, ∑ j : Fin p, ((W : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 := fun W ↦ by
    have hsym : (W : Matrix (Fin p) (Fin p) ℝ)ᵀ = (W : Matrix (Fin p) (Fin p) ℝ) :=
      (W.prop : IsSelfAdjoint (W : Matrix (Fin p) (Fin p) ℝ))
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : (W : Matrix (Fin p) (Fin p) ℝ) j i = (W : Matrix (Fin p) (Fin p) ℝ) i j :=
      (congrFun (congrFun hsym j) i).symm
    rw [hij, sq]
  simp_rw [htr_eq]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  have hsum_in :
      ∀ i : Fin p,
        ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ∑ j : Fin p, ((W : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 ∂nonsingularWishartMeasure n S =
        ∑ j : Fin p, (n * (S i i * S j j + S i j * S j i) + (n * S i j) ^ 2) := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hint i j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_coe_apply_sq_nonsingularWishartMeasure hS hn i j
  simp_rw [hsum_in]
  have hSS : (S * S).trace = ∑ i : Fin p, ∑ j : Fin p, S i j * S j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hStr : S.trace ^ 2 = ∑ i : Fin p, ∑ j : Fin p, S i i * S j j := by
    simp only [Matrix.trace, Matrix.diag_apply, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hSsym : ∀ i j : Fin p, S j i = S i j := fun i j ↦
    (congrFun (congrFun hS.isHermitian.eq j) i).symm
  have hsq_sum : ∑ i : Fin p, ∑ j : Fin p, S i j ^ 2 =
      ∑ i : Fin p, ∑ j : Fin p, S i j * S j i := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hSsym i j, sq]
  have hrhs :
      (∑ i : Fin p, ∑ j : Fin p, (n * (S i i * S j j + S i j * S j i) + (n * S i j) ^ 2)) =
        n * (∑ i : Fin p, ∑ j : Fin p, S i i * S j j) +
          n * (n + 1) * (∑ i : Fin p, ∑ j : Fin p, S i j * S j i) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_pow, mul_add, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [hsq_sum]
    ring
  rw [hrhs, ← hStr, ← hSS]

/-- The Euclidean operator norm `‖(W : Matrix (Fin p) (Fin p) ℝ)‖` is integrable under
`nonsingularWishartMeasure`. -/
theorem integrable_l2_opNorm_nonsingularWishartMeasure :
    Integrable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ‖(W : Matrix (Fin p) (Fin p) ℝ)‖) (nonsingularWishartMeasure n S) := by
  have := isProbabilityMeasure_nonsingularWishartMeasure hS hn
  let oneSym : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    ⟨1, IsSelfAdjoint.one (Matrix (Fin p) (Fin p) ℝ)⟩
  have htr_int :
      Integrable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (W : Matrix (Fin p) (Fin p) ℝ).trace) (nonsingularWishartMeasure n S) := by
    simpa only [oneSym, Submodule.coe_mk, one_mul] using
      (memLp_trace_mul_nonsingularWishartMeasure oneSym S n 1).integrable le_rfl
  refine htr_int.mono' (Continuous.aestronglyMeasurable
    (continuous_norm.comp continuous_subtypeVal)) ?_
  filter_upwards [ae_posDef_nonsingularWishartMeasure n S] with W hW
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hW.posSemidef.l2_opNorm_le_trace

/-- **Wishart operator-norm first moment upper bound**:
`∫ W, ‖(W : Matrix (Fin p) (Fin p) ℝ)‖ ∂nonsingularWishartMeasure n S ≤ n * S.trace`. -/
theorem integral_l2_opNorm_nonsingularWishartMeasure_le :
    ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        ‖(W : Matrix (Fin p) (Fin p) ℝ)‖ ∂nonsingularWishartMeasure n S ≤ n * S.trace := by
  have := isProbabilityMeasure_nonsingularWishartMeasure hS hn
  let oneSym : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    ⟨1, IsSelfAdjoint.one (Matrix (Fin p) (Fin p) ℝ)⟩
  have htr_int :
      Integrable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (W : Matrix (Fin p) (Fin p) ℝ).trace) (nonsingularWishartMeasure n S) := by
    simpa only [oneSym, Submodule.coe_mk, one_mul] using
      (memLp_trace_mul_nonsingularWishartMeasure oneSym S n 1).integrable le_rfl
  have hle :
      (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ‖(W : Matrix (Fin p) (Fin p) ℝ)‖) ≤ᵐ[nonsingularWishartMeasure n S]
      fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (W : Matrix (Fin p) (Fin p) ℝ).trace := by
    filter_upwards [ae_posDef_nonsingularWishartMeasure n S] with W hW
    exact hW.posSemidef.l2_opNorm_le_trace
  have hint :
      ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        (W : Matrix (Fin p) (Fin p) ℝ).trace ∂nonsingularWishartMeasure n S = n * S.trace := by
    simpa only [oneSym, Submodule.coe_mk, one_mul] using
      integral_trace_mul_nonsingularWishartMeasure hS hn oneSym
  exact (integral_mono_ae (integrable_l2_opNorm_nonsingularWishartMeasure hS hn) htr_int
    hle).trans_eq hint

/-- The squared Euclidean operator norm `‖(W : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2` is integrable
under `nonsingularWishartMeasure`. -/
theorem integrable_l2_opNorm_sq_nonsingularWishartMeasure :
    Integrable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ‖(W : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2) (nonsingularWishartMeasure n S) := by
  have := isProbabilityMeasure_nonsingularWishartMeasure hS hn
  have htr_int :
      Integrable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((W : Matrix (Fin p) (Fin p) ℝ) * (W : Matrix (Fin p) (Fin p) ℝ)).trace)
        (nonsingularWishartMeasure n S) := by
    have hsym :
        ∀ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ((W : Matrix (Fin p) (Fin p) ℝ) * (W : Matrix (Fin p) (Fin p) ℝ)).trace =
        ∑ i : Fin p, ∑ j : Fin p, ((W : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 := fun W ↦ by
      have hW : (W : Matrix (Fin p) (Fin p) ℝ)ᵀ = (W : Matrix (Fin p) (Fin p) ℝ) := W.prop
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : (W : Matrix (Fin p) (Fin p) ℝ) j i = (W : Matrix (Fin p) (Fin p) ℝ) i j :=
        (congrFun (congrFun hW j) i).symm
      rw [hij, sq]
    simp_rw [hsym]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    have hmem := memLp_coe_apply_nonsingularWishartMeasure S n i j 2
    exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  refine htr_int.mono'
    (((continuous_norm.comp continuous_subtypeVal).pow 2).aestronglyMeasurable) ?_
  filter_upwards [ae_posDef_nonsingularWishartMeasure n S] with W hW
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hW.posSemidef.l2_opNorm_sq_le_trace_sq

/-- **Wishart operator-norm second moment upper bound**:
`∫ W, ‖(W : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2 ∂nonsingularWishartMeasure n S ≤
  n * (n + 2) * S.trace ^ 2`. -/
theorem integral_l2_opNorm_sq_nonsingularWishartMeasure_le :
    ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        ‖(W : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2 ∂nonsingularWishartMeasure n S ≤
      n * (n + 2) * S.trace ^ 2 := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hzero :
        (fun W : selfAdjoint.submodule ℝ (Matrix (Fin 0) (Fin 0) ℝ) ↦
          ‖(W : Matrix (Fin 0) (Fin 0) ℝ)‖ ^ 2) = 0 := by
      ext W
      simp [Subsingleton.elim (W : Matrix (Fin 0) (Fin 0) ℝ) 0]
    simp [hzero]
  have htr_int :
      Integrable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((W : Matrix (Fin p) (Fin p) ℝ) * (W : Matrix (Fin p) (Fin p) ℝ)).trace)
        (nonsingularWishartMeasure n S) := by
    have hsym :
        ∀ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ((W : Matrix (Fin p) (Fin p) ℝ) * (W : Matrix (Fin p) (Fin p) ℝ)).trace =
        ∑ i : Fin p, ∑ j : Fin p, ((W : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 := fun W ↦ by
      have hW : (W : Matrix (Fin p) (Fin p) ℝ)ᵀ = (W : Matrix (Fin p) (Fin p) ℝ) := W.prop
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : (W : Matrix (Fin p) (Fin p) ℝ) j i = (W : Matrix (Fin p) (Fin p) ℝ) i j :=
        (congrFun (congrFun hW j) i).symm
      rw [hij, sq]
    simp_rw [hsym]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    have hmem := memLp_coe_apply_nonsingularWishartMeasure S n i j 2
    exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hle :
      (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ‖(W : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2) ≤ᵐ[nonsingularWishartMeasure n S]
      fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((W : Matrix (Fin p) (Fin p) ℝ) * (W : Matrix (Fin p) (Fin p) ℝ)).trace := by
    filter_upwards [ae_posDef_nonsingularWishartMeasure n S] with W hW
    exact hW.posSemidef.l2_opNorm_sq_le_trace_sq
  have hbound1 := (integral_mono_ae (integrable_l2_opNorm_sq_nonsingularWishartMeasure hS hn)
    htr_int hle).trans_eq (integral_trace_sq_nonsingularWishartMeasure hS hn)
  have hSS_le : (S * S).trace ≤ S.trace ^ 2 := by
    calc (S * S).trace ≤ ‖S‖ * S.trace := hS.posSemidef.trace_sq_le_l2_opNorm_mul_trace
      _ ≤ S.trace * S.trace := mul_le_mul_of_nonneg_right hS.posSemidef.l2_opNorm_le_trace
          hS.posSemidef.trace_nonneg
      _ = S.trace ^ 2 := (sq _).symm
  have hn_nn : 0 ≤ n := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
    linarith
  have hnn_mul : 0 ≤ n * (n + 1) := mul_nonneg hn_nn (by linarith)
  calc
    ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        ‖(W : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2 ∂nonsingularWishartMeasure n S
        ≤ n * S.trace ^ 2 + n * (n + 1) * (S * S).trace := hbound1
    _ ≤ n * S.trace ^ 2 + n * (n + 1) * S.trace ^ 2 := by gcongr
    _ = n * (n + 2) * S.trace ^ 2 := by ring

/-- **Inverse-Wishart inverse operator-norm first moment upper bound**:
for `Σ ~ inverseWishartMeasure n S`,
`∫ Σ, ‖(Σ : Matrix (Fin p) (Fin p) ℝ)⁻¹‖ ∂inverseWishartMeasure n S ≤ n * S⁻¹.trace`. -/
theorem integral_l2_opNorm_inv_inverseWishartMeasure_le :
    Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ‖(B : Matrix (Fin p) (Fin p) ℝ)⁻¹‖) (inverseWishartMeasure n S) ∧
      ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        ‖(B : Matrix (Fin p) (Fin p) ℝ)⁻¹‖ ∂inverseWishartMeasure n S ≤ n * S⁻¹.trace := by
  have hinv_eq :
      (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ‖((symmetricInv W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
          Matrix (Fin p) (Fin p) ℝ)⁻¹‖) =ᵐ[nonsingularWishartMeasure n S⁻¹]
        fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          ‖(W : Matrix (Fin p) (Fin p) ℝ)‖ := by
    filter_upwards [ae_posDef_nonsingularWishartMeasure n S⁻¹] with W hW
    simp only [coe_symmetricInv,
      Matrix.nonsing_inv_nonsing_inv (W : Matrix (Fin p) (Fin p) ℝ)
        (isUnit_iff_ne_zero.mpr hW.det_pos.ne')]
  have hmeas :
      Measurable fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ‖(B : Matrix (Fin p) (Fin p) ℝ)⁻¹‖ :=
    continuous_norm.measurable.comp (measurable_matrix_inv.comp measurable_subtypeVal)
  have hint_W := integrable_l2_opNorm_nonsingularWishartMeasure hS.inv hn
  have hint_B :
      Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ‖(B : Matrix (Fin p) (Fin p) ℝ)⁻¹‖) (inverseWishartMeasure n S) := by
    rw [inverseWishartMeasure_def]
    exact (integrable_map_measure hmeas.aestronglyMeasurable
      measurable_symmetricInv.aemeasurable).mpr (hint_W.congr hinv_eq.symm)
  refine ⟨hint_B, ?_⟩
  rw [inverseWishartMeasure_def, integral_map measurable_symmetricInv.aemeasurable
    hmeas.aestronglyMeasurable, integral_congr_ae hinv_eq]
  exact integral_l2_opNorm_nonsingularWishartMeasure_le hS.inv hn

/-- **Inverse-Wishart inverse operator-norm second moment upper bound**:
for `Σ ~ inverseWishartMeasure n S`,
`∫ Σ, ‖(Σ : Matrix (Fin p) (Fin p) ℝ)⁻¹‖ ^ 2 ∂inverseWishartMeasure n S ≤
  n * (n + 2) * S⁻¹.trace ^ 2`. -/
theorem integral_l2_opNorm_inv_sq_inverseWishartMeasure_le :
    Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ‖(B : Matrix (Fin p) (Fin p) ℝ)⁻¹‖ ^ 2) (inverseWishartMeasure n S) ∧
      ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        ‖(B : Matrix (Fin p) (Fin p) ℝ)⁻¹‖ ^ 2 ∂inverseWishartMeasure n S ≤
          n * (n + 2) * S⁻¹.trace ^ 2 := by
  have hinv_eq :
      (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ‖((symmetricInv W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
          Matrix (Fin p) (Fin p) ℝ)⁻¹‖ ^ 2) =ᵐ[nonsingularWishartMeasure n S⁻¹]
        fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          ‖(W : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2 := by
    filter_upwards [ae_posDef_nonsingularWishartMeasure n S⁻¹] with W hW
    simp only [coe_symmetricInv,
      Matrix.nonsing_inv_nonsing_inv (W : Matrix (Fin p) (Fin p) ℝ)
        (isUnit_iff_ne_zero.mpr hW.det_pos.ne')]
  have hmeas :
      Measurable fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ‖(B : Matrix (Fin p) (Fin p) ℝ)⁻¹‖ ^ 2 :=
    (continuous_norm.measurable.comp (measurable_matrix_inv.comp measurable_subtypeVal)).pow_const
      2
  have hint_W := integrable_l2_opNorm_sq_nonsingularWishartMeasure hS.inv hn
  have hint_B :
      Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ‖(B : Matrix (Fin p) (Fin p) ℝ)⁻¹‖ ^ 2) (inverseWishartMeasure n S) := by
    rw [inverseWishartMeasure_def]
    exact (integrable_map_measure hmeas.aestronglyMeasurable
      measurable_symmetricInv.aemeasurable).mpr (hint_W.congr hinv_eq.symm)
  refine ⟨hint_B, ?_⟩
  rw [inverseWishartMeasure_def, integral_map measurable_symmetricInv.aemeasurable
    hmeas.aestronglyMeasurable, integral_congr_ae hinv_eq]
  exact integral_l2_opNorm_sq_nonsingularWishartMeasure_le hS.inv hn

end WishartSecondMoments

end ProbabilityTheory
